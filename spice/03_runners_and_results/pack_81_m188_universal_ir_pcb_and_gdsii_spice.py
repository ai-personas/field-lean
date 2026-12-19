"""
pack_81_m188_universal_ir_pcb_and_gdsii_spice.py

Executes COTS & Open-PDK `Sky130A` `ngspice-39` Pack 81 (`B188_01`..`B188_10`) for
FieldLean Module 188's Universal Compositional Monoidal Hardware IR & Dual PCB-Gerber +
`Sky130A` CMOS Binary `GDSII` Foundry Compiler (`v1.88.0`, Theorems `T188.1-T188.50`),
strictly audits `100% PHYSICAL_COTS` compliance (zero `B/E/G/H/F/S/W/K` behavioral,
controlled-source, ideal-switch, or coupled-inductor cards; pure physical `V, I, R, L,
C, D, Q, M` devices across all hierarchical `.subckt` expansions), and cross-verifies
live `ngspice-39` measurements against independent `scipy.linalg` MNA & `expm` models.
"""

from __future__ import annotations
import shutil
import subprocess
import tempfile
import argparse
import json
import math
import re
import sys
from pathlib import Path
from typing import Any, Callable

import numpy as np
import scipy.linalg as la


# ==============================================================================
# 1. Hierarchical PHYSICAL_COTS Netlist & `.subckt` Expansion Auditor
# ==============================================================================

ALLOWLIST_DEVICE_PREFIXES: set[str] = {"V", "I", "R", "L", "C", "D", "Q", "M", "X"}
FORBIDDEN_CARD_PREFIXES: set[str] = {"B", "E", "G", "H", "F", "S", "W", "K"}
PRIMITIVE_DEVICE_PREFIXES: set[str] = {"V", "I", "R", "L", "C", "D", "Q", "M"}


def _logical_spice_lines(raw_text: str) -> list[tuple[int, str]]:
    """
    Parses raw SPICE netlist text into `(start_lineno, logical_line)` pairs outside
    `.control ... .endc`, skipping line 1 (SPICE title card), blank lines, and `*`
    comments, while folding `+` continuation cards onto the preceding card.
    """
    in_control = False
    logical: list[tuple[int, str]] = []
    for lineno, raw in enumerate(raw_text.splitlines(), start=1):
        s = raw.strip()
        if lineno == 1 or not s or s.startswith("*"):
            continue
        low = s.lower()
        if low.startswith(".control"):
            in_control = True
            continue
        if low.startswith(".endc"):
            in_control = False
            continue
        if in_control:
            continue
        if s.startswith("+"):
            cont = s[1:].strip()
            if logical and cont:
                prev_ln, prev_txt = logical[-1]
                logical[-1] = (prev_ln, f"{prev_txt} {cont}")
            continue
        for sep in (" ;", "\t;", " $", "\t$"):
            pos = s.find(sep)
            if pos > 0:
                s = s[:pos].strip()
        if s:
            logical.append((lineno, s))
    return logical


def _extract_x_subckt_and_mult(card: str) -> tuple[str, int]:
    """
    Extracts `(subckt_name_lower, mult)` from an `X...` subcircuit instance card:
    `Xname n1 n2 ... subckt_name [params:] [param1=val1 ...]`
    """
    tokens = card.split()
    assert len(tokens) >= 2, f"Malformed X subcircuit card: {card}"
    positional: list[str] = []
    mult = 1
    in_params = False
    for tok in tokens[1:]:
        low = tok.lower()
        if low in ("params:", "param:"):
            in_params = True
            continue
        if "=" in tok or in_params:
            in_params = True
            k, _, v = tok.partition("=")
            if k.strip().lower() == "m":
                try:
                    mult = max(1, int(float(v.strip().strip("{}"))))
                except ValueError:
                    mult = 1
            continue
        positional.append(tok)
    assert len(positional) >= 1, f"Missing subcircuit template name on X card: {card}"
    return positional[-1].lower(), mult


def audit_physical_cots_netlist_text(netlist_text: str, source_name: str = "<memory>") -> dict[str, Any]:
    """
    Audits SPICE netlist text for 100% `PHYSICAL_COTS` compliance, recursively expanding
    all `.subckt ... .ends` instances (`X...`) to count every primitive `V, I, R, L, C, D, Q, M`
    device and raising `AssertionError` if any `B, E, G, H, F, S, W, K` card appears.
    """
    logical = _logical_spice_lines(netlist_text)
    subckt_defs: dict[str, list[tuple[int, str]]] = {}
    subckt_stack: list[str] = []
    top_cards: list[tuple[int, str]] = []

    for lineno, card in logical:
        low = card.lower()
        if low.startswith(".subckt"):
            parts = card.split()
            assert len(parts) >= 2, f"Malformed .subckt on {source_name}:{lineno}: {card}"
            sname = parts[1].lower()
            subckt_defs[sname] = []
            subckt_stack.append(sname)
            continue
        if low.startswith(".ends"):
            assert subckt_stack, f"Unmatched .ends on {source_name}:{lineno}: {card}"
            subckt_stack.pop()
            continue
        if card.startswith("."):
            continue

        lead = card[0].upper()
        assert lead not in FORBIDDEN_CARD_PREFIXES, (
            f"Forbidden behavioral/controlled/switch/coupled SPICE card '{lead}' "
            f"on {source_name}:{lineno}: {card}"
        )
        assert lead in ALLOWLIST_DEVICE_PREFIXES, (
            f"Disallowed non-COTS SPICE card '{lead}' on {source_name}:{lineno}: {card}"
        )
        if subckt_stack:
            subckt_defs[subckt_stack[-1]].append((lineno, card))
        else:
            top_cards.append((lineno, card))

    assert not subckt_stack, f"Unclosed .subckt {subckt_stack} in {source_name}"

    by_type: dict[str, int] = {}
    x_instance_count = 0

    def expand_cards(cards: list[tuple[int, str]], call_stack: tuple[str, ...], scale: int = 1) -> None:
        nonlocal x_instance_count
        for lineno, card in cards:
            lead = card[0].upper()
            if lead == "X":
                x_instance_count += scale
                sub_name, mult = _extract_x_subckt_and_mult(card)
                assert sub_name not in call_stack, (
                    f"Cyclic .subckt recursion {' -> '.join(call_stack + (sub_name,))} in {source_name}:{lineno}"
                )
                assert sub_name in subckt_defs, (
                    f"Undefined .subckt '{sub_name}' instantiated on {source_name}:{lineno}: {card}"
                )
                expand_cards(subckt_defs[sub_name], call_stack + (sub_name,), scale * mult)
            else:
                assert lead in PRIMITIVE_DEVICE_PREFIXES
                by_type[lead] = by_type.get(lead, 0) + scale

    expand_cards(top_cards, ())
    total_primitives = sum(by_type.values())
    assert total_primitives > 0, f"No physical COTS primitive devices found in {source_name}"

    return {
        "netlist": source_name,
        "status": "PASS",
        "scrutiny_tier": "PHYSICAL_COTS",
        "cots_device_count": total_primitives,
        "primitive_device_count": total_primitives,
        "cots_device_breakdown": by_type,
        "top_level_card_count": len(top_cards),
        "x_subckt_instance_count": x_instance_count,
        "subckt_definition_count": len(subckt_defs),
        "behavioral_beghf_count": 0,
        "forbidden_beghfswk_count": 0,
    }


def audit_physical_cots_netlist(cir_path: Path) -> dict[str, Any]:
    """
    Audits `cir_path` (resolving local `.include` files if present), verifying zero
    `B, E, G, H, F, S, W, K` cards and counting all expanded physical `V, I, R, L, C, D, Q, M` devices.
    """
    raw = cir_path.read_text(encoding="utf-8")
    combined_lines: list[str] = []
    for idx, ln in enumerate(raw.splitlines()):
        s = ln.strip()
        if idx > 0 and s.lower().startswith(".include"):
            parts = s.split(maxsplit=1)
            if len(parts) == 2:
                inc_rel = parts[1].strip().strip('"').strip("'")
                inc_path = (cir_path.parent / inc_rel).resolve()
                if inc_path.is_file():
                    inc_lines = inc_path.read_text(encoding="utf-8").splitlines()
                    combined_lines.extend(inc_lines[1:] if inc_lines else [])
                    continue
        combined_lines.append(ln)
    return audit_physical_cots_netlist_text("\n".join(combined_lines), source_name=cir_path.name)


def classify_cir_scrutiny(cir_path: Path) -> str:
    """Backward-compatible FieldLean SPICE scrutiny classifier."""
    for _lineno, card in _logical_spice_lines(cir_path.read_text(encoding="utf-8")):
        if card.startswith("."):
            continue
        lead = card[0].upper()
        if lead == "B":
            return "BEHAVIORAL_EMULATION"
        if lead in {"E", "G", "H", "F", "S", "W", "K"}:
            return "HYBRID_ANALOG"
    return "PHYSICAL_COTS"


def assert_zero_behavioral_cards(cpath: Path) -> tuple[int, dict[str, int]]:
    """Backward-compatible `(cots_device_count, cots_device_breakdown)` wrapper."""
    rep = audit_physical_cots_netlist(cpath)
    return int(rep["cots_device_count"]), dict(rep["cots_device_breakdown"])


def parse_results(stdout: str) -> dict[str, float]:
    """Parses `RESULT_<NAME> = <FLOAT>` lines emitted by ngspice `.control` blocks."""
    out: dict[str, float] = {}
    for ln in stdout.splitlines():
        m = re.match(r"^\s*(RESULT_[A-Za-z0-9_]+)\s*=\s*([-+0-9.eE]+)\s*$", ln.strip())
        if m:
            out[m.group(1)] = float(m.group(2))
    return out


def build_pack_summary_entry(
    cpath: Path,
    metrics: dict[str, float],
    mna_cross_verification: dict[str, float] | None = None,
) -> dict[str, Any]:
    """Constructs a Pack 81 JSON summary entry matching FieldLean summary schema."""
    rep = audit_physical_cots_netlist(cpath)
    entry: dict[str, Any] = {
        "status": "PASS",
        "scrutiny_tier": "PHYSICAL_COTS",
        "cots_device_count": rep["cots_device_count"],
        "cots_device_breakdown": rep["cots_device_breakdown"],
        "x_subckt_instance_count": rep["x_subckt_instance_count"],
        "behavioral_beghf_count": 0,
        "metrics": metrics,
    }
    if mna_cross_verification is not None:
        entry["mna_cross_verification"] = mna_cross_verification
    return entry


# ==============================================================================
# 2. Pure `scipy.linalg` AC/DC MNA `(G + j*omega*C) V = I` & Switched-Cap Engines
# ==============================================================================


class ComplexMNACircuit:
    """
    Pure `numpy` / `scipy.linalg` Modified Nodal Analysis (MNA) solver assembling
    `(G + j*omega*C + Y_dyn(omega)) x = b` with independent voltage sources, ideal
    transformers, and VCVS/VCCS linear stamps.
    """

    def __init__(self) -> None:
        self._node_idx: dict[str, int] = {}
        self._resistors: list[tuple[str, str, float]] = []
        self._capacitors: list[tuple[str, str, float]] = []
        self._inductors: list[tuple[str, str, float]] = []
        self._impedances: list[tuple[str, str, Callable[[float], complex]]] = []
        self._vccs: list[tuple[str, str, str, str, complex]] = []
        self._isources: list[tuple[str, str, complex]] = []
        self._vsources: list[tuple[str, str, str, complex]] = []
        self._transformers: list[tuple[str, str, str, str, str, float]] = []
        self._vcvs: list[tuple[str, str, str, str, str, complex]] = []

    @staticmethod
    def _is_gnd(node: str | int) -> bool:
        return str(node).strip().lower() in {"0", "gnd"}

    def _reg_node(self, node: str | int) -> None:
        if not self._is_gnd(node):
            key = str(node).strip()
            if key not in self._node_idx:
                self._node_idx[key] = len(self._node_idx)

    def node_id(self, node: str | int) -> int:
        if self._is_gnd(node):
            return -1
        return self._node_idx[str(node).strip()]

    def add_R(self, n1: str | int, n2: str | int, r_ohm: float) -> None:
        assert r_ohm > 0.0
        self._reg_node(n1)
        self._reg_node(n2)
        self._resistors.append((str(n1).strip(), str(n2).strip(), float(r_ohm)))

    def add_C(self, n1: str | int, n2: str | int, c_farad: float) -> None:
        assert c_farad >= 0.0
        self._reg_node(n1)
        self._reg_node(n2)
        self._capacitors.append((str(n1).strip(), str(n2).strip(), float(c_farad)))

    def add_L(self, n1: str | int, n2: str | int, l_henry: float) -> None:
        assert l_henry > 0.0
        self._reg_node(n1)
        self._reg_node(n2)
        self._inductors.append((str(n1).strip(), str(n2).strip(), float(l_henry)))

    def add_RL_series(self, n1: str | int, n2: str | int, r_ohm: float, l_henry: float) -> None:
        assert r_ohm > 0.0 and l_henry >= 0.0
        rv, lv = float(r_ohm), float(l_henry)
        self.add_Z(n1, n2, lambda omega, r=rv, l=lv: complex(r, omega * l))

    def add_Z(self, n1: str | int, n2: str | int, z_fn: Callable[[float], complex]) -> None:
        self._reg_node(n1)
        self._reg_node(n2)
        self._impedances.append((str(n1).strip(), str(n2).strip(), z_fn))

    def add_VCCS(
        self,
        io_pos: str | int,
        io_neg: str | int,
        vc_pos: str | int,
        vc_neg: str | int,
        gm_s: complex,
    ) -> None:
        for nd in (io_pos, io_neg, vc_pos, vc_neg):
            self._reg_node(nd)
        self._vccs.append(
            (
                str(io_pos).strip(),
                str(io_neg).strip(),
                str(vc_pos).strip(),
                str(vc_neg).strip(),
                complex(gm_s),
            )
        )

    def add_VCVS(
        self,
        name: str,
        out_pos: str | int,
        out_neg: str | int,
        ctrl_pos: str | int,
        ctrl_neg: str | int,
        gain: complex,
    ) -> None:
        for nd in (out_pos, out_neg, ctrl_pos, ctrl_neg):
            self._reg_node(nd)
        self._vcvs.append(
            (
                name,
                str(out_pos).strip(),
                str(out_neg).strip(),
                str(ctrl_pos).strip(),
                str(ctrl_neg).strip(),
                complex(gain),
            )
        )

    def add_I(self, n_from: str | int, n_to: str | int, i_amp: complex) -> None:
        self._reg_node(n_from)
        self._reg_node(n_to)
        self._isources.append((str(n_from).strip(), str(n_to).strip(), complex(i_amp)))

    def add_V(self, name: str, n_pos: str | int, n_neg: str | int, v_volt: complex) -> None:
        self._reg_node(n_pos)
        self._reg_node(n_neg)
        self._vsources.append((name, str(n_pos).strip(), str(n_neg).strip(), complex(v_volt)))

    def add_ideal_transformer(
        self,
        name: str,
        pri_pos: str | int,
        pri_neg: str | int,
        sec_pos: str | int,
        sec_neg: str | int,
        turns_ratio_n: float,
    ) -> None:
        assert turns_ratio_n != 0.0
        for nd in (pri_pos, pri_neg, sec_pos, sec_neg):
            self._reg_node(nd)
        self._transformers.append(
            (
                name,
                str(pri_pos).strip(),
                str(pri_neg).strip(),
                str(sec_pos).strip(),
                str(sec_neg).strip(),
                float(turns_ratio_n),
            )
        )

    def assemble_gc_matrices(self) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Explicitly builds `(G_mat, C_mat, rhs)` for pure `(G + j*omega*C) x = rhs` systems."""
        assert not self._inductors and not self._impedances
        n_nodes = len(self._node_idx)
        n_vsrc = len(self._vsources)
        n_xfmr = len(self._transformers)
        n_vcvs = len(self._vcvs)
        dim = n_nodes + n_vsrc + n_xfmr + n_vcvs
        g_mat = np.zeros((dim, dim), dtype=np.complex128)
        c_mat = np.zeros((dim, dim), dtype=np.complex128)
        rhs = np.zeros(dim, dtype=np.complex128)

        def stamp_mat(target: np.ndarray, n1: str, n2: str, val: complex) -> None:
            i1, i2 = self.node_id(n1), self.node_id(n2)
            if i1 >= 0:
                target[i1, i1] += val
            if i2 >= 0:
                target[i2, i2] += val
            if i1 >= 0 and i2 >= 0:
                target[i1, i2] -= val
                target[i2, i1] -= val

        for n1, n2, r_val in self._resistors:
            stamp_mat(g_mat, n1, n2, 1.0 / r_val)
        for n1, n2, c_val in self._capacitors:
            if c_val != 0.0:
                stamp_mat(c_mat, n1, n2, c_val)
        for io_p, io_n, vc_p, vc_n, gm in self._vccs:
            rp, rn = self.node_id(io_p), self.node_id(io_n)
            cp, cn = self.node_id(vc_p), self.node_id(vc_n)
            if rp >= 0 and cp >= 0:
                g_mat[rp, cp] += gm
            if rp >= 0 and cn >= 0:
                g_mat[rp, cn] -= gm
            if rn >= 0 and cp >= 0:
                g_mat[rn, cp] -= gm
            if rn >= 0 and cn >= 0:
                g_mat[rn, cn] += gm
        for n_from, n_to, i_val in self._isources:
            i_f, i_t = self.node_id(n_from), self.node_id(n_to)
            if i_f >= 0:
                rhs[i_f] -= i_val
            if i_t >= 0:
                rhs[i_t] += i_val
        for k, (_name, n_pos, n_neg, v_val) in enumerate(self._vsources):
            row = n_nodes + k
            ip, im = self.node_id(n_pos), self.node_id(n_neg)
            if ip >= 0:
                g_mat[ip, row] += 1.0
                g_mat[row, ip] += 1.0
            if im >= 0:
                g_mat[im, row] -= 1.0
                g_mat[row, im] -= 1.0
            rhs[row] = v_val
        for k, (_name, pp, pn, sp, sn, n_turns) in enumerate(self._transformers):
            row = n_nodes + n_vsrc + k
            ipp, ipn = self.node_id(pp), self.node_id(pn)
            isp, isn = self.node_id(sp), self.node_id(sn)
            if ipp >= 0:
                g_mat[ipp, row] += 1.0
                g_mat[row, ipp] += 1.0
            if ipn >= 0:
                g_mat[ipn, row] -= 1.0
                g_mat[row, ipn] -= 1.0
            if isp >= 0:
                g_mat[isp, row] -= n_turns
                g_mat[row, isp] -= n_turns
            if isn >= 0:
                g_mat[isn, row] += n_turns
                g_mat[row, isn] += n_turns
        for k, (_name, op, on, cp, cn, gain) in enumerate(self._vcvs):
            row = n_nodes + n_vsrc + n_xfmr + k
            iop, ion = self.node_id(op), self.node_id(on)
            icp, icn = self.node_id(cp), self.node_id(cn)
            if iop >= 0:
                g_mat[iop, row] += 1.0
                g_mat[row, iop] += 1.0
            if ion >= 0:
                g_mat[ion, row] -= 1.0
                g_mat[row, ion] -= 1.0
            if icp >= 0:
                g_mat[row, icp] -= gain
            if icn >= 0:
                g_mat[row, icn] += gain
        return g_mat, c_mat, rhs

    def solve(self, freq_hz: float = 0.0) -> tuple[dict[str, complex], dict[str, complex]]:
        n_nodes = len(self._node_idx)
        n_vsrc = len(self._vsources)
        n_xfmr = len(self._transformers)
        n_vcvs = len(self._vcvs)
        omega = 2.0 * math.pi * float(freq_hz)
        jw = 1j * omega

        if not self._inductors and not self._impedances:
            g_mat, c_mat, rhs = self.assemble_gc_matrices()
            mat = g_mat + jw * c_mat
        else:
            dim = n_nodes + n_vsrc + n_xfmr + n_vcvs
            mat = np.zeros((dim, dim), dtype=np.complex128)
            rhs = np.zeros(dim, dtype=np.complex128)

            def stamp_y(n1: str, n2: str, y_val: complex) -> None:
                i1, i2 = self.node_id(n1), self.node_id(n2)
                if i1 >= 0:
                    mat[i1, i1] += y_val
                if i2 >= 0:
                    mat[i2, i2] += y_val
                if i1 >= 0 and i2 >= 0:
                    mat[i1, i2] -= y_val
                    mat[i2, i1] -= y_val

            for n1, n2, r_val in self._resistors:
                stamp_y(n1, n2, 1.0 / r_val)
            for n1, n2, c_val in self._capacitors:
                if omega != 0.0 and c_val != 0.0:
                    stamp_y(n1, n2, jw * c_val)
            for n1, n2, l_val in self._inductors:
                if omega == 0.0:
                    raise ValueError("Pure lossless inductor at DC requires series DCR")
                stamp_y(n1, n2, 1.0 / (jw * l_val))
            for n1, n2, z_fn in self._impedances:
                stamp_y(n1, n2, 1.0 / z_fn(omega))
            for io_p, io_n, vc_p, vc_n, gm in self._vccs:
                rp, rn = self.node_id(io_p), self.node_id(io_n)
                cp, cn = self.node_id(vc_p), self.node_id(vc_n)
                if rp >= 0 and cp >= 0:
                    mat[rp, cp] += gm
                if rp >= 0 and cn >= 0:
                    mat[rp, cn] -= gm
                if rn >= 0 and cp >= 0:
                    mat[rn, cp] -= gm
                if rn >= 0 and cn >= 0:
                    mat[rn, cn] += gm
            for n_from, n_to, i_val in self._isources:
                i_f, i_t = self.node_id(n_from), self.node_id(n_to)
                if i_f >= 0:
                    rhs[i_f] -= i_val
                if i_t >= 0:
                    rhs[i_t] += i_val
            for k, (_name, n_pos, n_neg, v_val) in enumerate(self._vsources):
                row = n_nodes + k
                ip, im = self.node_id(n_pos), self.node_id(n_neg)
                if ip >= 0:
                    mat[ip, row] += 1.0
                    mat[row, ip] += 1.0
                if im >= 0:
                    mat[im, row] -= 1.0
                    mat[row, im] -= 1.0
                rhs[row] = v_val
            for k, (_name, pp, pn, sp, sn, n_turns) in enumerate(self._transformers):
                row = n_nodes + n_vsrc + k
                ipp, ipn = self.node_id(pp), self.node_id(pn)
                isp, isn = self.node_id(sp), self.node_id(sn)
                if ipp >= 0:
                    mat[ipp, row] += 1.0
                    mat[row, ipp] += 1.0
                if ipn >= 0:
                    mat[ipn, row] -= 1.0
                    mat[row, ipn] -= 1.0
                if isp >= 0:
                    mat[isp, row] -= n_turns
                    mat[row, isp] -= n_turns
                if isn >= 0:
                    mat[isn, row] += n_turns
                    mat[row, isn] += n_turns
            for k, (_name, op, on, cp, cn, gain) in enumerate(self._vcvs):
                row = n_nodes + n_vsrc + n_xfmr + k
                iop, ion = self.node_id(op), self.node_id(on)
                icp, icn = self.node_id(cp), self.node_id(cn)
                if iop >= 0:
                    mat[iop, row] += 1.0
                    mat[row, iop] += 1.0
                if ion >= 0:
                    mat[ion, row] -= 1.0
                    mat[row, ion] -= 1.0
                if icp >= 0:
                    mat[row, icp] -= gain
                if icn >= 0:
                    mat[row, icn] += gain

        sol = la.solve(mat, rhs)
        v_map: dict[str, complex] = {"0": 0.0j}
        for name, idx in self._node_idx.items():
            v_map[name] = complex(sol[idx])
        i_delivered: dict[str, complex] = {}
        for k, (name, _np, _nn, _vv) in enumerate(self._vsources):
            i_delivered[name] = complex(-sol[n_nodes + k])
        for k, (name, _op, _on, _cp, _cn, _g) in enumerate(self._vcvs):
            i_delivered[name] = complex(-sol[n_nodes + n_vsrc + n_xfmr + k])
        return v_map, i_delivered


# ==============================================================================
# 3. Ten Independent Pack 81 MNA & State-Space Solvers (`mna_ref_b188_01..10`)
# ==============================================================================


def mna_ref_b188_01() -> dict[str, float]:
    """
    B188_01 (`Parts A & B`, Theorems T188.1-T188.6):
      - Schur-complement / Black closed-loop traced feedback `G_fwd / (1 + G_fwd * beta)`
        verified via block matrix solve and Schur complement elimination,
      - Tow-Thomas / KHN state-variable biquad complex AC MNA `(G + j*omega*C) V = I`
        at `f_0 = 15.915494 kHz` (`R_freq = 10 kΩ, C = 1 nF`), `Q = 5.0` (`R_Q = 50 kΩ`),
        solving simultaneous `LP`, `BP`, and `Notch` responses.
    """
    g_fwd = 1.0e4
    beta = 0.20
    u_in = 1.0
    m_loop = np.array([[1.0, beta], [-g_fwd, 1.0]], dtype=np.float64)
    sol_loop = la.solve(m_loop, np.array([u_in, 0.0], dtype=np.float64))
    y_mna = float(sol_loop[1] / u_in)
    schur_s = 1.0 - (-g_fwd) * (1.0 / 1.0) * beta
    y_schur = float((g_fwd * u_in) / schur_s)
    y_black_closed_form = g_fwd / (1.0 + g_fwd * beta)

    assert abs(y_mna - y_black_closed_form) < 1.0e-14
    assert abs(y_schur - y_black_closed_form) < 1.0e-14

    c_int = 1.0e-9
    r_freq = 10.0e3
    q_target = 5.0
    w0 = 1.0 / (r_freq * c_int)
    f0_hz = w0 / (2.0 * math.pi)  # 15,915.494309189535 Hz
    r_sum = 10.0e3
    a_ol = 1.0e8

    def build_biquad_mna() -> ComplexMNACircuit:
        ckt = ComplexMNACircuit()
        ckt.add_V("VIN", "vin", "0", 1.0)
        ckt.add_R("vin", "ns_hp", r_sum)
        ckt.add_R("v_bp_neg", "ns_hp", q_target * r_sum)
        ckt.add_R("v_lp_neg", "ns_hp", r_sum)
        ckt.add_R("ns_hp", "v_hp_neg", r_sum)
        ckt.add_VCVS("EOP_HP_SUM", "v_hp_neg", "0", "0", "ns_hp", a_ol)

        ckt.add_R("v_hp_neg", "ns_inv_hp", r_sum)
        ckt.add_R("ns_inv_hp", "v_hp", r_sum)
        ckt.add_VCVS("EOP_HP_INV", "v_hp", "0", "0", "ns_inv_hp", a_ol)

        ckt.add_R("v_hp", "ns_int1", r_freq)
        ckt.add_C("ns_int1", "v_bp_neg", c_int)
        ckt.add_VCVS("EOP_INT1", "v_bp_neg", "0", "0", "ns_int1", a_ol)

        ckt.add_R("v_bp_neg", "ns_int2", r_freq)
        ckt.add_C("ns_int2", "v_lp", c_int)
        ckt.add_VCVS("EOP_INT2", "v_lp", "0", "0", "ns_int2", a_ol)

        ckt.add_R("v_lp", "ns_inv_lp", r_sum)
        ckt.add_R("ns_inv_lp", "v_lp_neg", r_sum)
        ckt.add_VCVS("EOP_LP_INV", "v_lp_neg", "0", "0", "ns_inv_lp", a_ol)

        ckt.add_R("v_bp_neg", "ns_bp_out", q_target * r_sum)
        ckt.add_R("ns_bp_out", "v_bp_unity", r_sum)
        ckt.add_VCVS("EOP_BP_OUT", "v_bp_unity", "0", "0", "ns_bp_out", a_ol)

        ckt.add_R("v_hp", "ns_notch", r_sum)
        ckt.add_R("v_lp", "ns_notch", r_sum)
        ckt.add_R("ns_notch", "v_notch", r_sum)
        ckt.add_VCVS("EOP_NOTCH", "v_notch", "0", "0", "ns_notch", a_ol)
        return ckt

    ckt_bq = build_biquad_mna()
    _g_mat, _c_mat, _rhs = ckt_bq.assemble_gc_matrices()

    v_dc, _ = ckt_bq.solve(freq_hz=1.0)
    v_f0, _ = ckt_bq.solve(freq_hz=f0_hz)
    bw_hz = f0_hz / q_target
    f_lo = f0_hz * (math.sqrt(1.0 + 1.0 / (4.0 * q_target * q_target)) - 1.0 / (2.0 * q_target))
    f_hi = f0_hz * (math.sqrt(1.0 + 1.0 / (4.0 * q_target * q_target)) + 1.0 / (2.0 * q_target))
    v_flo, _ = ckt_bq.solve(freq_hz=f_lo)
    v_fhi, _ = ckt_bq.solve(freq_hz=f_hi)

    lp_dc_gain = float(abs(v_dc["v_lp"]))
    lp_f0_gain = float(abs(v_f0["v_lp"]))
    bp_f0_unity_gain = float(abs(v_f0["v_bp_unity"]))
    bp_f0_raw_gain = float(abs(v_f0["v_bp_neg"]))
    notch_f0_mag = float(abs(v_f0["v_notch"]))
    notch_f0_db = 20.0 * math.log10(notch_f0_mag + 1.0e-18)
    bp_flo_gain = float(abs(v_flo["v_bp_unity"]))
    bp_fhi_gain = float(abs(v_fhi["v_bp_unity"]))

    assert abs(f0_hz - 15915.494309189535) < 1.0e-6
    assert abs(lp_dc_gain - 1.0) < 1.0e-5
    assert abs(lp_f0_gain - 5.0) < 1.0e-4
    assert abs(bp_f0_unity_gain - 1.0) < 1.0e-5
    assert abs(bp_f0_raw_gain - 5.0) < 1.0e-4
    assert notch_f0_mag < 1.0e-6
    assert abs(bp_flo_gain - (1.0 / math.sqrt(2.0))) < 1.0e-4
    assert abs(bp_fhi_gain - (1.0 / math.sqrt(2.0))) < 1.0e-4
    assert abs((f_hi - f_lo) - bw_hz) < 1.0e-9

    return {
        "black_feedback_closed_loop_gain": y_mna,
        "black_feedback_schur_gain": y_schur,
        "biquad_f0_hz": float(f0_hz),
        "biquad_q_factor": float(q_target),
        "biquad_bw_3db_hz": float(bw_hz),
        "biquad_lp_dc_gain": lp_dc_gain,
        "biquad_lp_f0_q_peak": lp_f0_gain,
        "biquad_bp_f0_unity_gain": bp_f0_unity_gain,
        "biquad_bp_f0_state_gain": bp_f0_raw_gain,
        "biquad_notch_f0_mag": notch_f0_mag,
        "biquad_notch_f0_db": float(notch_f0_db),
    }


def mna_ref_b188_02() -> dict[str, float]:
    """
    B188_02 (`Part B`, Theorems T188.9-T188.10):
      - Martin-Sedra 4-switch stray-insensitive switched-capacitor discrete two-phase
        (`phi_1`, `phi_2`) charge-conservation matrix solver (`f_clk = 1 MHz, C_S = 10 pF ->
        R_eq = 100.000 kΩ` invariant to `C_p1 = 3.5 pF, C_p2 = 2.5 pF` vs. naive 2-switch
        `-20%` error),
      - Continuous-time `Gm-C` filter complex AC MNA (`g_m = 100 uS, C = 1 nF -> f_c = 15.9155 kHz`).
    """
    f_clk = 1.0e6
    c_s = 10.0e-12
    c_int = 100.0e-12
    v_in = 1.0
    pf = 1.0e12  # scale charge-conservation row to pF/pC for O(1) matrix conditioning

    def solve_martin_sedra_sc_cycle_mna(cp1_bot: float, cp2_top: float) -> tuple[float, float]:
        # Unknowns: [v_bot2, v_sum2, v_out2, q_in_bot_pc]^T solving full 2-plate + op-amp virtual-ground system
        cs_pf, cint_pf = pf * c_s, pf * c_int
        cp1_pf, cp2_pf = pf * cp1_bot, pf * cp2_top
        m_sc = np.array(
            [
                [1.0, 0.0, 0.0, 0.0],
                [0.0, 1.0, 0.0, 0.0],
                [-cs_pf, cs_pf + cp2_pf + cint_pf, -cint_pf, 0.0],
                [cs_pf + cp1_pf, -cs_pf, 0.0, -1.0],
            ],
            dtype=np.float64,
        )
        rhs_sc = np.array([v_in, 0.0, 0.0, 0.0], dtype=np.float64)
        sol = la.solve(m_sc, rhs_sc)
        v_sum2, v_out2 = float(sol[1]), float(sol[2])
        dq_int = c_int * (v_sum2 - v_out2)
        i_avg = dq_int * f_clk
        r_eq = v_in / i_avg
        return dq_int, r_eq

    def solve_naive_2switch_sc_cycle_mna(cp2_top: float) -> float:
        cs_pf, cint_pf, cp2_pf = pf * c_s, pf * c_int, pf * cp2_top
        m_naive = np.array(
            [
                [1.0, 0.0],
                [cs_pf + cp2_pf + cint_pf, -cint_pf],
            ],
            dtype=np.float64,
        )
        rhs_naive = np.array([0.0, -(cs_pf + cp2_pf) * v_in], dtype=np.float64)
        sol = la.solve(m_naive, rhs_naive)
        dq_int = c_int * (float(sol[1]) - float(sol[0]))
        return v_in / (dq_int * f_clk)

    dq_ideal, req_ideal_ohm = solve_martin_sedra_sc_cycle_mna(0.0, 0.0)
    dq_stray, req_stray_ohm = solve_martin_sedra_sc_cycle_mna(3.5e-12, 2.5e-12)
    req_naive_stray_ohm = solve_naive_2switch_sc_cycle_mna(2.5e-12)
    stray_shift_ohm = abs(req_stray_ohm - req_ideal_ohm)

    assert abs(req_ideal_ohm - 100.0e3) < 1.0e-2
    assert abs(req_stray_ohm - 100.0e3) < 1.0e-2
    assert stray_shift_ohm < 1.0e-3
    assert abs(req_naive_stray_ohm - 80.0e3) < 1.0e-2

    gm_val = 100.0e-6
    c_gmc = 1.0e-9
    fc_gmc_hz = gm_val / (2.0 * math.pi * c_gmc)

    def solve_gmc_mna(gm_s: float, c_f: float, freq_hz: float) -> complex:
        ckt = ComplexMNACircuit()
        ckt.add_V("VIN", "vin", "0", 1.0)
        ckt.add_VCCS("0", "vout", "vin", "vout", gm_s)
        ckt.add_C("vout", "0", c_f)
        v_s, _ = ckt.solve(freq_hz=freq_hz)
        return v_s["vout"]

    h_gmc_dc = float(abs(solve_gmc_mna(gm_val, c_gmc, 0.01)))
    v_gmc_fc = solve_gmc_mna(gm_val, c_gmc, fc_gmc_hz)
    h_gmc_fc = float(abs(v_gmc_fc))
    phase_gmc_fc_deg = float(math.degrees(math.atan2(v_gmc_fc.imag, v_gmc_fc.real)))
    h_gmc_scaled_fc = float(abs(solve_gmc_mna(0.5 * gm_val, 0.5 * c_gmc, fc_gmc_hz)))

    assert abs(h_gmc_dc - 1.0) < 1.0e-10
    assert abs(h_gmc_fc - (1.0 / math.sqrt(2.0))) < 1.0e-12
    assert abs(phase_gmc_fc_deg - (-45.0)) < 1.0e-10
    assert abs(h_gmc_scaled_fc - h_gmc_fc) < 1.0e-14

    return {
        "sc_martin_sedra_req_no_stray_ohm": req_ideal_ohm,
        "sc_martin_sedra_req_with_stray_ohm": req_stray_ohm,
        "sc_martin_sedra_stray_shift_ohm": stray_shift_ohm,
        "sc_martin_sedra_charge_per_cycle_pc": float(1.0e12 * max(dq_ideal, dq_stray)),
        "sc_naive_2switch_req_with_stray_ohm": req_naive_stray_ohm,
        "gmc_cutoff_fc_hz": float(fc_gmc_hz),
        "gmc_dc_gain": h_gmc_dc,
        "gmc_gain_at_fc": h_gmc_fc,
        "gmc_phase_at_fc_deg": phase_gmc_fc_deg,
    }


def mna_ref_b188_03() -> dict[str, float]:
    """
    B188_03 (`Part C`, Theorems T188.12-T188.14):
      - Vorperian canonical PWM Buck converter (`V_in = 48 V, D = 0.25 -> V_out = 12.000 V`)
        via averaged canonical transformer MNA + piecewise `scipy.linalg.expm` periodic steady-state,
      - 3-phase `120°` balanced inverter Clarke `(alpha, beta, 0)` & star-load neutral MNA (`v_a+v_b+v_c = 0`),
      - Bidirectional Dual-Active-Bridge (`DAB`) power transfer `P(d) = (n V_1 V_2 / (f_s L_lk)) * d * (1 - 2|d|)`
        peaking at `d = ±0.25` verified via piecewise `expm` anti-periodic BVP solve.
    """
    v_in_buck = 48.0
    duty_buck = 0.25
    r_load_buck = 6.0
    l_buck = 100.0e-6
    c_buck = 47.0e-6
    f_sw_buck = 100.0e3
    t_sw_buck = 1.0 / f_sw_buck

    ckt_buck_avg = ComplexMNACircuit()
    ckt_buck_avg.add_V("VIN", "nin", "0", v_in_buck)
    ckt_buck_avg.add_ideal_transformer("XPWM_VORP", "nin", "0", "nsw_avg", "0", 1.0 / duty_buck)
    ckt_buck_avg.add_R("nsw_avg", "0", r_load_buck)
    vb_avg, ib_avg = ckt_buck_avg.solve()
    vout_buck_avg = float(vb_avg["nsw_avg"].real)
    iin_buck_avg = float(ib_avg["VIN"].real)

    a_lc = np.array([[0.0, -1.0 / l_buck], [1.0 / c_buck, -1.0 / (r_load_buck * c_buck)]], dtype=np.float64)
    b_lc = np.array([v_in_buck / l_buck, 0.0], dtype=np.float64)
    aug_on = np.zeros((3, 3), dtype=np.float64)
    aug_on[:2, :2] = a_lc
    aug_on[:2, 2] = b_lc
    aug_off = np.zeros((3, 3), dtype=np.float64)
    aug_off[:2, :2] = a_lc

    phi_on_aug = la.expm(aug_on * (duty_buck * t_sw_buck))
    phi_off_aug = la.expm(aug_off * ((1.0 - duty_buck) * t_sw_buck))
    phi_cycle = phi_off_aug @ phi_on_aug
    x0_periodic = la.solve(np.eye(2) - phi_cycle[:2, :2], phi_cycle[:2, 2])

    n_sub = 200
    n_on = int(round(duty_buck * n_sub))
    n_off = n_sub - n_on
    dt_u = t_sw_buck / n_sub
    step_on = la.expm(aug_on * dt_u)
    step_off = la.expm(aug_off * dt_u)
    z_b = np.array([x0_periodic[0], x0_periodic[1], 1.0], dtype=np.float64)
    vc_samples: list[float] = []
    for _ in range(n_on):
        vc_samples.append(float(z_b[1]))
        z_b = step_on @ z_b
    for _ in range(n_off):
        vc_samples.append(float(z_b[1]))
        z_b = step_off @ z_b
    vout_buck_expm_mean = float(np.mean(vc_samples))

    assert abs(vout_buck_avg - 12.0) < 1.0e-12
    assert abs(iin_buck_avg - 0.50) < 1.0e-12
    assert abs(vout_buck_expm_mean - 12.0) < 1.0e-3

    v_pk_3ph = 200.0
    ang_b = -2.0 * math.pi / 3.0
    ang_c = +2.0 * math.pi / 3.0
    va_ph = complex(v_pk_3ph, 0.0)
    vb_ph = complex(v_pk_3ph * math.cos(ang_b), v_pk_3ph * math.sin(ang_b))
    vc_ph = complex(v_pk_3ph * math.cos(ang_c), v_pk_3ph * math.sin(ang_c))

    ckt_3ph = ComplexMNACircuit()
    ckt_3ph.add_V("VA", "na", "0", va_ph)
    ckt_3ph.add_V("VB", "nb", "0", vb_ph)
    ckt_3ph.add_V("VC", "nc", "0", vc_ph)
    ckt_3ph.add_R("na", "n_star", 10.0)
    ckt_3ph.add_R("nb", "n_star", 10.0)
    ckt_3ph.add_R("nc", "n_star", 10.0)
    ckt_3ph.add_R("n_star", "0", 0.1)
    v3_sol, _ = ckt_3ph.solve(freq_hz=50.0)
    i_neutral_3ph_a = float(abs(v3_sol["n_star"] / 0.1))

    thetas = np.linspace(0.0, 2.0 * math.pi, 60, endpoint=False)
    va_t = v_pk_3ph * np.cos(thetas)
    vb_t = v_pk_3ph * np.cos(thetas - 2.0 * math.pi / 3.0)
    vc_t = v_pk_3ph * np.cos(thetas + 2.0 * math.pi / 3.0)
    max_zero_seq_sum_v = float(np.max(np.abs(va_t + vb_t + vc_t)))
    v_alpha = (2.0 / 3.0) * (va_t - 0.5 * vb_t - 0.5 * vc_t)
    v_beta = (2.0 / 3.0) * ((math.sqrt(3.0) / 2.0) * (vb_t - vc_t))
    clarke_radius_err = float(np.max(np.abs((v_alpha * v_alpha + v_beta * v_beta) - v_pk_3ph * v_pk_3ph)))

    assert i_neutral_3ph_a < 1.0e-13
    assert max_zero_seq_sum_v < 1.0e-12
    assert clarke_radius_err < 1.0e-9

    n_dab = 1.0
    v1_dab = 400.0
    v2_dab = 400.0
    fs_dab = 100.0e3
    l_lk = 50.0e-6

    def dab_power_closed_form(d_shift: float) -> float:
        return ((n_dab * v1_dab * v2_dab) / (fs_dab * l_lk)) * d_shift * (1.0 - 2.0 * abs(d_shift))

    def dab_power_piecewise_expm(d_shift: float) -> float:
        if d_shift == 0.0:
            return 0.0
        sgn = 1.0 if d_shift > 0.0 else -1.0
        da = abs(d_shift)
        ts_half = 0.5 / fs_dab
        t1 = da / fs_dab
        t2 = ts_half - t1
        # On [0, T_s/2] with V_pri(t) == +V_1:
        #   d > 0: V_sec = -V_2 on [0, t1] (v_L = V1 + n*V2) and +V_2 on [t1, T_s/2] (v_L = V1 - n*V2).
        #   d < 0: V_sec = +V_2 on [0, t2] (v_L = V1 - n*V2) and -V_2 on [t2, T_s/2] (v_L = V1 + n*V2) -> wait:
        #          when secondary leads primary by |d|*T_s, secondary switches +V2 -> -V2 at t = T_s/2 - t1 = t2!
        #          Wait: when V_sec = -V_2 on [t2, T_s/2], v_L = V1 + n*V2 > 0, which INCREASES i_L? Let's check!
        #          If V_sec leads V_pri by phi: V_pri = +V_1 on [0, T_s/2], while V_sec = +V_2 on [0, t2] and -V_2 on [t2, T_s/2],
        #          so at t=0 i(0) > 0 and at t=T_s/2 i(T_s/2) = -i(0) < 0 -> wait: if v_L = V1 + n*V2 > 0 on [t2, T_s/2],
        #          then i(T_s/2) > i(t2), so i0 + (V1+nV2)*t1/L = -i0 => i0 < 0! Hence average current on [0, T_s/2] is NEGATIVE!
        slope_a = (v1_dab + n_dab * v2_dab) / l_lk if sgn > 0 else (v1_dab - n_dab * v2_dab) / l_lk
        slope_b = (v1_dab - n_dab * v2_dab) / l_lk if sgn > 0 else (v1_dab + n_dab * v2_dab) / l_lk
        dt_a = t1 if sgn > 0 else t2
        dt_b = t2 if sgn > 0 else t1

        phi_a = la.expm(np.array([[0.0, slope_a], [0.0, 0.0]], dtype=np.float64) * dt_a)
        phi_b = la.expm(np.array([[0.0, slope_b], [0.0, 0.0]], dtype=np.float64) * dt_b)
        phi_half = phi_b @ phi_a
        i0 = float(la.solve(np.array([[phi_half[0, 0] + 1.0]]), np.array([-phi_half[0, 1]]))[0])
        i1 = float((phi_a @ np.array([i0, 1.0]))[0])
        i_end = float((phi_b @ np.array([i1, 1.0]))[0])
        q_half = 0.5 * (i0 + i1) * dt_a + 0.5 * (i1 + i_end) * dt_b
        return float(v1_dab * q_half / ts_half)

    p_dab_pos25 = dab_power_closed_form(+0.25)
    p_dab_neg25 = dab_power_closed_form(-0.25)
    p_dab_pos125 = dab_power_closed_form(+0.125)

    for d_test in (-0.25, -0.125, 0.0, +0.125, +0.25):
        assert abs(dab_power_closed_form(d_test) - dab_power_piecewise_expm(d_test)) < 1.0e-9
    assert abs(p_dab_pos25 - 4000.0) < 1.0e-10
    assert abs(p_dab_neg25 - (-4000.0)) < 1.0e-10
    assert p_dab_pos25 > p_dab_pos125 > 0.0

    return {
        "buck_vorperian_vout_avg_v": vout_buck_avg,
        "buck_vorperian_vout_expm_v": vout_buck_expm_mean,
        "three_phase_clarke_max_sum_v": max_zero_seq_sum_v,
        "three_phase_star_neutral_current_a": i_neutral_3ph_a,
        "dab_pmax_d_pos0p25_w": float(p_dab_pos25),
        "dab_pmin_d_neg0p25_w": float(p_dab_neg25),
        "dab_p_d_pos0p125_w": float(p_dab_pos125),
    }


def mna_ref_b188_04() -> dict[str, float]:
    """
    B188_04 (`Part D`, Theorems T188.16-T188.19):
      - Complementary static CMOS `NAND2` (4 states) & Shannon `MUX2` (8 states) switch-conductance MNA,
      - Synchronous dual-`DFF` Mod-4 & 2-bit Gray-code sequence + setup/hold timing closure,
      - `4-bit` binary-weighted SAR CDAC charge-redistribution matrix solver (`(code / 16) * V_ref`).
    """
    v_dd = 1.8
    r_on_p = 500.0
    r_on_n = 350.0
    r_off = 1.0e9

    def solve_cmos_nand2_mna(a_bit: int, b_bit: int) -> tuple[float, float]:
        rp_a = r_on_p if a_bit == 0 else r_off
        rp_b = r_on_p if b_bit == 0 else r_off
        rn_a = r_on_n if a_bit == 1 else r_off
        rn_b = r_on_n if b_bit == 1 else r_off
        ckt = ComplexMNACircuit()
        ckt.add_V("VDD", "vdd", "0", v_dd)
        ckt.add_R("vdd", "y", rp_a)
        ckt.add_R("vdd", "y", rp_b)
        ckt.add_R("y", "nmid", rn_a)
        ckt.add_R("nmid", "0", rn_b)
        v_s, i_s = ckt.solve()
        return float(v_s["y"].real), float(abs(i_s["VDD"].real))

    max_nand2_rail_err_v = 0.0
    max_nand2_static_idd_na = 0.0
    for a_b in (0, 1):
        for b_b in (0, 1):
            vy, idd = solve_cmos_nand2_mna(a_b, b_b)
            expected_v = v_dd if not (a_b == 1 and b_b == 1) else 0.0
            max_nand2_rail_err_v = max(max_nand2_rail_err_v, abs(vy - expected_v))
            max_nand2_static_idd_na = max(max_nand2_static_idd_na, 1.0e9 * idd)

    max_mux2_rail_err_v = 0.0
    for s_b in (0, 1):
        for i0_b in (0, 1):
            for i1_b in (0, 1):
                ckt_m = ComplexMNACircuit()
                ckt_m.add_V("VI0", "ni0", "0", v_dd if i0_b else 0.0)
                ckt_m.add_V("VI1", "ni1", "0", v_dd if i1_b else 0.0)
                ckt_m.add_R("ni0", "ymux", 250.0 if s_b == 0 else r_off)
                ckt_m.add_R("ni1", "ymux", 250.0 if s_b == 1 else r_off)
                vm, _ = ckt_m.solve()
                v_exp = (v_dd if i1_b else 0.0) if s_b == 1 else (v_dd if i0_b else 0.0)
                max_mux2_rail_err_v = max(max_mux2_rail_err_v, abs(float(vm["ymux"].real) - v_exp))

    assert max_nand2_rail_err_v < 3.0e-6
    assert max_nand2_static_idd_na < 5.0
    assert max_mux2_rail_err_v < 1.0e-6

    q1, q0 = 0, 0
    gray_seq: list[int] = []
    for _ in range(5):
        gray_seq.append((q1 << 1) | q0)
        q1, q0 = q0, 1 - q1
    assert gray_seq == [0, 1, 3, 2, 0]
    for idx in range(4):
        assert (gray_seq[idx] ^ gray_seq[idx + 1]) in (1, 2)

    b1, b0 = 0, 0
    mod4_seq: list[int] = []
    for _ in range(5):
        mod4_seq.append((b1 << 1) | b0)
        b1, b0 = b1 ^ b0, 1 - b0
    assert mod4_seq == [0, 1, 2, 3, 0]

    v_ref = 1.60
    c_unit_ff = 100.0  # fF scale for O(1) linear system conditioning
    c_weights_ff = np.array([8.0, 4.0, 2.0, 1.0], dtype=np.float64) * c_unit_ff
    c_dummy_ff = 1.0 * c_unit_ff

    def solve_cdac_top_plate_mna(code_4bit: int) -> float:
        bits = np.array([(code_4bit >> (3 - k)) & 1 for k in range(4)], dtype=np.float64)
        c_total_ff = float(np.sum(c_weights_ff) + c_dummy_ff)
        q_rhs_fc = float(np.sum(c_weights_ff * (bits * v_ref)))
        return float(la.solve(np.array([[c_total_ff]]), np.array([q_rhs_fc]))[0])

    max_cdac_err_v = 0.0
    for code in range(16):
        v_dac = solve_cdac_top_plate_mna(code)
        max_cdac_err_v = max(max_cdac_err_v, abs(v_dac - (code / 16.0) * v_ref))

    v_in_sample = 1.05
    sar_code = 0
    for bit_pos in (3, 2, 1, 0):
        trial = sar_code | (1 << bit_pos)
        if solve_cdac_top_plate_mna(trial) <= v_in_sample:
            sar_code = trial
    v_cdac_code10 = solve_cdac_top_plate_mna(sar_code)

    assert max_cdac_err_v < 1.0e-15
    assert sar_code == 10
    assert abs(v_cdac_code10 - 1.0) < 1.0e-15

    return {
        "cmos_nand2_max_rail_err_v": max_nand2_rail_err_v,
        "cmos_nand2_max_static_idd_na": max_nand2_static_idd_na,
        "cmos_mux2_max_rail_err_v": max_mux2_rail_err_v,
        "dff_gray_cycle_closure_ok": 1.0,
        "sar_4bit_cdac_max_linearity_err_v": max_cdac_err_v,
        "sar_4bit_code_for_1p05v": float(sar_code),
        "sar_4bit_vdac_code10_v": v_cdac_code10,
    }


def mna_ref_b188_05() -> dict[str, float]:
    """
    B188_05 (`Part E`, Theorems T188.21, T188.23 & T188.24):
      Multi-segment Manhattan `H-V` channel `RC` + 2-layer `sigma`-braid crossover complex MNA
      proving Zobel/trace pre-absorption yields exact `Z_in = 100.000000 Ω`, passband gain `0.500000`,
      and zero crossover DC short between crossing lanes.
    """
    r0 = 100.0
    r_seg_h = 1.2
    r_via = 0.4
    r_seg_v = 1.2
    r_route_tot = r_seg_h + r_via + r_seg_v + r_via  # 3.20 Ω
    c_seg_gnd = 25.0e-15
    c_cross_overlap = 12.0e-15

    def build_2lane_hv_sigma_braid_mna(preabsorb: bool, drive_lane_a_only: bool = False) -> ComplexMNACircuit:
        r_pad = (r0 - r_route_tot) if preabsorb else r0
        ckt = ComplexMNACircuit()
        ckt.add_V("VA", "nsa", "0", 2.0)
        ckt.add_R("nsa", "a_in", r0)
        ckt.add_V("VB", "nsb", "0", 0.0 if drive_lane_a_only else -2.0)
        ckt.add_R("nsb", "b_in", r0)

        def add_hv_routed_branch(tag: str, n_start: str, n_end: str) -> None:
            ckt.add_R(n_start, f"{tag}_p", r_pad)
            ckt.add_R(f"{tag}_p", f"{tag}_h", r_seg_h)
            ckt.add_C(f"{tag}_h", "0", c_seg_gnd)
            ckt.add_R(f"{tag}_h", f"{tag}_v1", r_via)
            ckt.add_R(f"{tag}_v1", f"{tag}_v", r_seg_v)
            ckt.add_C(f"{tag}_v", "0", c_seg_gnd)
            ckt.add_R(f"{tag}_v", n_end, r_via)

        for lane in ("a", "b"):
            add_hv_routed_branch(f"{lane}_sl", f"{lane}_in", f"{lane}_mid")
            add_hv_routed_branch(f"{lane}_sr", f"{lane}_mid", f"{lane}_out")
            add_hv_routed_branch(f"{lane}_sb", f"{lane}_in", f"{lane}_out")
            add_hv_routed_branch(f"{lane}_sh", f"{lane}_mid", "0")
            add_hv_routed_branch(f"{lane}_ld", f"{lane}_out", "0")

        ckt.add_C("a_sb_v", "b_sb_v", c_cross_overlap)
        return ckt

    ckt_pre = build_2lane_hv_sigma_braid_mna(preabsorb=True, drive_lane_a_only=False)
    ckt_raw = build_2lane_hv_sigma_braid_mna(preabsorb=False, drive_lane_a_only=False)
    ckt_iso = build_2lane_hv_sigma_braid_mna(preabsorb=True, drive_lane_a_only=True)

    vp_dc, ip_dc = ckt_pre.solve(freq_hz=0.0)
    vr_dc, ir_dc = ckt_raw.solve(freq_hz=0.0)
    vi_dc, _ = ckt_iso.solve(freq_hz=0.0)
    vp_10m, ip_10m = ckt_pre.solve(freq_hz=10.0e6)
    vi_10m, _ = ckt_iso.solve(freq_hz=10.0e6)

    zin_pre_dc = float((vp_dc["a_in"] / ip_dc["VA"]).real)
    zin_raw_dc = float((vr_dc["a_in"] / ir_dc["VA"]).real)
    gain_pre_dc = float((vp_dc["a_out"] / vp_dc["a_in"]).real)
    gain_pre_10mhz = float(abs(vp_10m["a_out"] / vp_10m["a_in"]))
    zin_pre_10mhz = float(abs(vp_10m["a_in"] / ip_10m["VA"]))
    crossover_dc_leak_v = float(abs(vi_dc["b_out"].real))
    crossover_10mhz_xtalk_db = 20.0 * math.log10(float(abs(vi_10m["b_out"] / vi_10m["a_in"])) + 1.0e-18)

    assert abs(zin_pre_dc - 100.0) < 1.0e-8
    assert abs(zin_raw_dc - 103.2) < 1.0e-8
    assert abs(gain_pre_dc - 0.5) < 1.0e-9
    assert abs(gain_pre_10mhz - 0.5) < 1.0e-4
    assert abs(zin_pre_10mhz - 100.0) < 0.05
    assert crossover_dc_leak_v < 1.0e-9
    assert crossover_10mhz_xtalk_db < -80.0

    return {
        "hv_channel_preabsorbed_zin_dc_ohm": zin_pre_dc,
        "hv_channel_uncomp_zin_dc_ohm": zin_raw_dc,
        "hv_channel_preabsorbed_gain_dc": gain_pre_dc,
        "hv_channel_preabsorbed_gain_10mhz": gain_pre_10mhz,
        "hv_channel_preabsorbed_zin_10mhz_ohm": zin_pre_10mhz,
        "sigma_braid_crossover_dc_leak_v": crossover_dc_leak_v,
        "sigma_braid_crossover_10mhz_xtalk_db": float(crossover_10mhz_xtalk_db),
    }


def mna_ref_b188_06() -> dict[str, float]:
    """
    B188_06 (`Part F`, Theorems T188.27-T188.30):
      - `4`-finger `A-B-B-A` oxide-gradient cancellation (`0.0` linear mismatch vs. `A-A-B-B`),
      - Standard vs. regulated gain-boosted cascode small-signal MNA exact matrix solve
        `R_out = r_o1 + r_o2 + (1 + A_aux) g_m2 r_o1 r_o2`,
      - Brokaw / Kuijk first-order zero-TCR CMOS bandgap `V_BG = V_BE + (R_2/R_1) V_T ln(N)`,
      - Well-tap ring `PNPN` latchup resistance threshold MNA (`I_inj * R_tap < V_be_on`).
    """
    cox0 = 8.6e-3
    g_ox = 0.015
    finger_x = np.array([0.0, 1.0, 2.0, 3.0], dtype=np.float64)
    k_finger = cox0 * (1.0 + g_ox * finger_x)
    mismatch_abba = float(abs((k_finger[0] + k_finger[3]) - (k_finger[1] + k_finger[2])))
    mismatch_aabb_pct = float(
        100.0 * abs((k_finger[0] + k_finger[1]) - (k_finger[2] + k_finger[3])) / (0.5 * np.sum(k_finger))
    )

    assert mismatch_abba == 0.0
    assert mismatch_aabb_pct > 2.8

    gm1, ro1 = 2.0e-3, 25.0e3
    gm2, ro2 = 2.0e-3, 25.0e3
    a_aux = 40.0

    def solve_cascode_rout_and_av_mna(aux_gain: float) -> tuple[float, float]:
        ckt_r = ComplexMNACircuit()
        i_test = 1.0e-6
        ckt_r.add_I("0", "v_out", i_test)
        ckt_r.add_R("v_x", "0", ro1)
        ckt_r.add_R("v_out", "v_x", ro2)
        ckt_r.add_VCVS("EAUX", "v_g2", "0", "0", "v_x", aux_gain)
        ckt_r.add_VCCS("v_out", "v_x", "v_g2", "v_x", gm2)
        vr, _ = ckt_r.solve()
        r_out = float(vr["v_out"].real / i_test)

        ckt_g = ComplexMNACircuit()
        ckt_g.add_V("VIN", "v_in", "0", 1.0e-3)
        ckt_g.add_VCCS("v_x", "0", "v_in", "0", gm1)
        ckt_g.add_R("v_x", "0", ro1)
        ckt_g.add_R("v_out", "v_x", ro2)
        ckt_g.add_VCVS("EAUX", "v_g2", "0", "0", "v_x", aux_gain)
        ckt_g.add_VCCS("v_out", "v_x", "v_g2", "v_x", gm2)
        vg, _ = ckt_g.solve()
        av_mag = float(abs(vg["v_out"].real / 1.0e-3))
        return r_out, av_mag

    rout_std_ohm, _av_std = solve_cascode_rout_and_av_mna(0.0)
    rout_boost_ohm, av_boost = solve_cascode_rout_and_av_mna(a_aux)
    rout_boost_closed = ro1 + ro2 + (1.0 + a_aux) * gm2 * ro1 * ro2
    av_boost_closed = (gm1 * ro1) * (1.0 + (1.0 + a_aux) * gm2 * ro2)

    assert abs(rout_std_ohm - 1.30e6) < 1.0e-6
    assert abs(rout_boost_ohm - rout_boost_closed) < 1.0e-4
    assert abs(rout_boost_ohm - 51.30e6) < 1.0e-4
    assert abs(av_boost - av_boost_closed) < 1.0e-6
    assert av_boost > 1.0e5

    k_over_q = 8.617333262e-5
    t0_k = 300.0
    n_emit = 8.0
    vbe0 = 0.650
    kappa_ctat = 1.60e-3
    r2_over_r1 = kappa_ctat / (k_over_q * math.log(n_emit))

    def vbg_at_temp(temp_k: float) -> float:
        vbe_t = vbe0 - kappa_ctat * (temp_k - t0_k)
        vt_t = k_over_q * temp_k
        return vbe_t + r2_over_r1 * vt_t * math.log(n_emit)

    vbg_300k = vbg_at_temp(300.0)
    tcr_dv_dt = (vbg_at_temp(301.0) - vbg_at_temp(299.0)) / 2.0

    assert abs(vbg_300k - 1.130) < 1.0e-12
    assert abs(tcr_dv_dt) < 1.0e-15

    i_inj = 5.0e-3
    v_be_on = 0.65
    r_tap_ring = 25.0
    r_untapped_well = 220.0

    ckt_lu = ComplexMNACircuit()
    ckt_lu.add_I("0", "pwell_tapped", i_inj)
    ckt_lu.add_R("pwell_tapped", "0", r_tap_ring)
    ckt_lu.add_I("0", "pwell_sparse", i_inj)
    ckt_lu.add_R("pwell_sparse", "0", r_untapped_well)
    vlu, _ = ckt_lu.solve()
    v_pwell_tapped = float(vlu["pwell_tapped"].real)
    v_pwell_sparse = float(vlu["pwell_sparse"].real)

    assert v_pwell_tapped < v_be_on
    assert v_pwell_sparse > v_be_on

    return {
        "abba_4finger_oxide_mismatch": mismatch_abba,
        "aabb_4finger_oxide_mismatch_pct": mismatch_aabb_pct,
        "cascode_standard_rout_mohm": float(1.0e-6 * rout_std_ohm),
        "cascode_gain_boosted_rout_mohm": float(1.0e-6 * rout_boost_ohm),
        "cascode_gain_boosted_av": av_boost,
        "bandgap_r2_over_r1_opt": float(r2_over_r1),
        "bandgap_vbg_300k_v": float(vbg_300k),
        "bandgap_first_order_tcr_v_per_k": float(tcr_dv_dt),
        "latchup_tapped_pwell_drop_v": v_pwell_tapped,
        "latchup_untapped_pwell_drop_v": v_pwell_sparse,
    }


def mna_ref_b188_07() -> dict[str, float]:
    """
    B188_07 (`Part G`, Theorems T188.31-T188.35):
      - `Sky130` `xhrpoly` contact-head pre-compensated `25.0 kΩ` resistor MNA (`R_body + 2 R_head = 25.0 kΩ`),
      - `4x4` unit-`MiM` (`cap_mim_m3`) area + perimeter-fringe exact `1 : 4` capacitive divider
        ratio `0.200000` vs. single-plate fringe error,
      - Plasma-etch antenna reverse-diode tie-down clamp (`< 5.5 V` vs. `25.0 V` unprotected oxide breakdown),
      - `16`-cut parallel via array + EM-sized `met3` power-strap IR-drop MNA.
    """
    r_sheet_poly = 2000.0
    w_poly_um = 1.0
    r_head = 350.0
    r_target_poly = 25.0e3
    l_comp_um = (w_poly_um * (r_target_poly - 2.0 * r_head)) / r_sheet_poly
    l_naive_um = (w_poly_um * r_target_poly) / r_sheet_poly

    def solve_xhrpoly_mna(length_um: float) -> float:
        ckt = ComplexMNACircuit()
        ckt.add_V("VTEST", "np", "0", 1.0)
        ckt.add_R("np", "nb1", r_head)
        ckt.add_R("nb1", "nb2", r_sheet_poly * (length_um / w_poly_um))
        ckt.add_R("nb2", "0", r_head)
        _, it = ckt.solve()
        return float((1.0 / it["VTEST"]).real)

    r_xhrpoly_comp_ohm = solve_xhrpoly_mna(l_comp_um)
    r_xhrpoly_naive_ohm = solve_xhrpoly_mna(l_naive_um)

    assert abs(r_xhrpoly_comp_ohm - 25.0e3) < 1.0e-9
    assert abs(r_xhrpoly_naive_ohm - 25.7e3) < 1.0e-9

    c_area_ff_um2 = 2.0e-15
    c_perim_ff_um = 0.19e-15
    w_u, l_u = 4.0, 4.0
    c_unit_mim = c_area_ff_um2 * (w_u * l_u) + c_perim_ff_um * (2.0 * w_u + 2.0 * l_u)

    ckt_mim_unit = ComplexMNACircuit()
    ckt_mim_unit.add_V("VAC", "vin", "0", 1.0)
    for _ in range(4):
        ckt_mim_unit.add_C("vin", "vdiv", c_unit_mim)
    for _ in range(16):
        ckt_mim_unit.add_C("vdiv", "0", c_unit_mim)
    vm_u, _ = ckt_mim_unit.solve(freq_hz=100.0e3)
    div_ratio_unit_mim = float(abs(vm_u["vdiv"]))

    c_top_naive = c_area_ff_um2 * (4.0 * 4.0) + c_perim_ff_um * (2.0 * 4.0 + 2.0 * 4.0)
    c_bot_naive = c_area_ff_um2 * (4.0 * 16.0) + c_perim_ff_um * (2.0 * 4.0 + 2.0 * 16.0)
    ckt_mim_naive = ComplexMNACircuit()
    ckt_mim_naive.add_V("VAC", "vin", "0", 1.0)
    ckt_mim_naive.add_C("vin", "vdiv", c_top_naive)
    ckt_mim_naive.add_C("vdiv", "0", c_bot_naive)
    vm_n, _ = ckt_mim_naive.solve(freq_hz=100.0e3)
    div_ratio_naive_mim = float(abs(vm_n["vdiv"]))

    assert abs(div_ratio_unit_mim - 0.20000) < 1.0e-15
    assert abs(div_ratio_naive_mim - 0.20000) > 3.0e-3

    i_plasma = 250.0e-6
    r_ox_equiv = 100.0e3
    v_antenna_unprotected = i_plasma * r_ox_equiv
    v_bv = 4.60
    vt_z = 0.035
    is_z = 1.0e-12
    v_node = 5.45
    for _ in range(30):
        exp_arg = min(80.0, (v_node - v_bv) / vt_z)
        i_d = is_z * math.exp(exp_arg)
        g_d = i_d / vt_z
        f_val = (v_node / r_ox_equiv) + i_d - i_plasma
        df_val = (1.0 / r_ox_equiv) + g_d
        dv = float(la.solve(np.array([[df_val]]), np.array([f_val]))[0])
        v_node -= dv
        if abs(dv) < 1.0e-13:
            break
    v_antenna_clamped = float(v_node)

    assert v_antenna_unprotected > 20.0
    assert v_antenna_clamped < 5.5

    i_rail = 8.0e-3
    n_cuts = 16
    r_cut_single = 4.5
    r_sq_met3 = 0.047
    len_strap_um = 120.0
    w_strap_um = 6.0
    r_strap = r_sq_met3 * (len_strap_um / w_strap_um)

    ckt_em = ComplexMNACircuit()
    ckt_em.add_V("VPAD", "vpad", "0", 1.80)
    ckt_em.add_R("vpad", "nvia_top", r_strap)
    for k in range(n_cuts):
        ckt_em.add_R("nvia_top", f"ncut_{k}", 0.5 * r_cut_single)
        ckt_em.add_R(f"ncut_{k}", "vcore", 0.5 * r_cut_single)
    ckt_em.add_I("vcore", "0", i_rail)
    vem, _ = ckt_em.solve()

    ir_drop_strap_via_mv = float(1.0e3 * (1.80 - vem["vcore"].real))
    i_per_cut_ma = float(1.0e3 * (vem["nvia_top"].real - vem["vcore"].real) / r_cut_single)

    assert abs(i_per_cut_ma - 0.50) < 1.0e-12
    assert ir_drop_strap_via_mv < 12.0

    return {
        "xhrpoly_head_comp_length_um": float(l_comp_um),
        "xhrpoly_head_comp_res_ohm": r_xhrpoly_comp_ohm,
        "xhrpoly_naive_res_ohm": r_xhrpoly_naive_ohm,
        "mim_4x4_unit_array_1to4_div_ratio": div_ratio_unit_mim,
        "mim_naive_single_plate_1to4_div_ratio": div_ratio_naive_mim,
        "antenna_unprotected_oxide_v": float(v_antenna_unprotected),
        "antenna_diode_clamped_v": v_antenna_clamped,
        "via16_per_cut_current_ma": i_per_cut_ma,
        "via16_met3_strap_ir_drop_mv": ir_drop_strap_via_mv,
    }


def mna_ref_b188_08() -> dict[str, float]:
    """
    B188_08 (`Part H`, Theorems T188.37-T188.38):
      - `Sky130` post-PEX `li1`/`met1` sheet-`R` (`620 Ω`) & parallel-plate/fringe-`C` (`0.85 pF`)
        pre-absorbed active/RC filter AC MNA (`f_c` error `< 0.05%` vs. uncompensated `> 5%`),
      - Standard-cell row `unithd` `decap_12` transient rail-droop state-space MNA (`scipy.linalg.expm`).
    """
    fc_target_hz = 1.0e6
    r_target = 10.0e3
    c_target = 1.0 / (2.0 * math.pi * fc_target_hz * r_target)
    r_head_pair = 2.0 * 350.0  # 2 * R_head (licon/li1 poly contact heads = 700 Ω)
    r_pex_wire = 18.0          # extracted met1/met2 interconnect sheet-R + vias (18 Ω)
    c_pex_wire = 0.85e-12      # extracted met1/met2 parallel-plate + sidewall fringe C (0.85 pF)
    n_pi_segs = 4

    def build_sky130_post_pex_filter(preabsorb: bool) -> ComplexMNACircuit:
        r_poly = (r_target - r_head_pair - r_pex_wire) if preabsorb else r_target
        c_mim = (c_target - c_pex_wire) if preabsorb else c_target
        ckt = ComplexMNACircuit()
        ckt.add_V("VIN", "vin", "0", 1.0)
        ckt.add_R("vin", "nh1", 0.5 * r_head_pair)
        ckt.add_R("nh1", "nh2", r_poly)
        ckt.add_R("nh2", "n_poly_out", 0.5 * r_head_pair)
        r_seg = r_pex_wire / n_pi_segs
        c_seg = c_pex_wire / n_pi_segs
        prev = "n_poly_out"
        for k in range(n_pi_segs):
            nxt = f"npex_{k + 1}"
            ckt.add_C(prev, "0", 0.5 * c_seg)
            ckt.add_R(prev, nxt, r_seg)
            ckt.add_C(nxt, "0", 0.5 * c_seg)
            prev = nxt
        ckt.add_C(prev, "0", c_mim)
        ckt.add_VCVS("EBUF_OUT", "vout", "0", prev, "0", 1.0)
        return ckt

    def find_3db_cutoff_hz(ckt: ComplexMNACircuit) -> float:
        target_mag = 1.0 / math.sqrt(2.0)
        f_lo, f_hi = 500.0e3, 1.5e6
        for _ in range(50):
            f_mid = 0.5 * (f_lo + f_hi)
            vm, _ = ckt.solve(freq_hz=f_mid)
            if abs(vm["vout"]) > target_mag:
                f_lo = f_mid
            else:
                f_hi = f_mid
        return 0.5 * (f_lo + f_hi)

    fc_preabsorbed_hz = find_3db_cutoff_hz(build_sky130_post_pex_filter(preabsorb=True))
    fc_uncomp_hz = find_3db_cutoff_hz(build_sky130_post_pex_filter(preabsorb=False))
    fc_err_pre_pct = 100.0 * abs(fc_preabsorbed_hz - fc_target_hz) / fc_target_hz
    fc_err_uncomp_pct = 100.0 * abs(fc_uncomp_hz - fc_target_hz) / fc_target_hz

    assert fc_err_pre_pct < 0.05
    assert fc_err_uncomp_pct > 5.0

    # 2. Sky130 `unithd` Row `decap_12` Transient Rail-Droop State-Space `scipy.linalg.expm` (T188.38)
    v_dd = 1.80
    r_rail = 2.5
    l_rail = 1.2e-9
    i_burst = 40.0e-3

    def simulate_row_droop_expm(c_decap: float, r_esr_decap: float) -> float:
        a_aug = np.array(
            [
                [-(r_rail + r_esr_decap) / l_rail, -1.0 / l_rail, (r_esr_decap * i_burst) / l_rail],
                [1.0 / c_decap, 0.0, -i_burst / c_decap],
                [0.0, 0.0, 0.0],
            ],
            dtype=np.float64,
        )
        dt = 5.0e-12
        phi = la.expm(a_aug * dt)
        z = np.array([0.0, 0.0, 1.0], dtype=np.float64)
        max_droop_v = 0.0
        for _ in range(100):  # 500 ps clock-edge switching burst
            z = phi @ z
            i_l, dvc = float(z[0]), float(z[1])
            v_row = v_dd + dvc + r_esr_decap * (i_l - i_burst)
            max_droop_v = max(max_droop_v, v_dd - v_row)
        return 1.0e3 * max_droop_v

    droop_bare_row_mv = simulate_row_droop_expm(c_decap=1.5e-12, r_esr_decap=0.20)
    droop_decap_row_mv = simulate_row_droop_expm(c_decap=500.0e-12, r_esr_decap=0.25)

    assert droop_bare_row_mv > 350.0
    assert droop_decap_row_mv < 55.0

    return {
        "sky130_pex_filter_target_fc_hz": float(fc_target_hz),
        "sky130_pex_filter_preabsorbed_fc_hz": float(fc_preabsorbed_hz),
        "sky130_pex_filter_uncomp_fc_hz": float(fc_uncomp_hz),
        "sky130_pex_filter_preabsorbed_err_pct": float(fc_err_pre_pct),
        "sky130_pex_filter_uncomp_err_pct": float(fc_err_uncomp_pct),
        "unithd_row_bare_droop_mv": float(droop_bare_row_mv),
        "unithd_row_decap12_droop_mv": float(droop_decap_row_mv),
    }


def mna_ref_b188_09() -> dict[str, float]:
    """
    B188_09 (`Part I`, Theorems T188.42 & T188.44):
      - Package `2.5 nH` bondwire (`2` parallel VDD bondwires = `1.25 nH` + `0.12 nH` PCB `1 uF`
        MLCC ESL -> `~430 MHz` chip-package anti-resonance against `100 pF` on-die decap) AC MNA:
        undamped impedance spike (`> 80 Ω`) vs. `R_damp`-damped flat PDN impedance (`< 6 Ω`),
      - Kelvin package sense-pin MNA eliminating `I_load * R_bond` ground bounce (`0.0 V` error).
    """
    l_bond_single = 2.5e-9
    r_bond_single = 0.080
    c_die = 100.0e-12
    c_pcb_mlcc = 1.0e-6
    l_pcb_esl = 0.12e-9
    r_pcb_esr = 0.015

    # Two parallel 2.5 nH VDD bondwires (T188.42 Part 4: L_bond_eq = 1.25 nH, L_loop = 1.37 nH -> f_ar ~ 430 MHz)
    l_loop_eq = 0.5 * l_bond_single + l_pcb_esl  # 1.37 nH
    z_char = math.sqrt(l_loop_eq / c_die)  # 3.70135 Ω optimal MOS-channel R_damp

    def build_chip_pkg_pcb_pdn(r_damp_die: float) -> ComplexMNACircuit:
        ckt = ComplexMNACircuit()
        # Regulated PCB VRM source AC-grounded through 1 uF MLCC decoupling capacitor
        ckt.add_V("VVRM", "nvrm", "0", 0.0)
        ckt.add_RL_series("nvrm", "npcb_pad", 0.005, 0.2e-9)
        ckt.add_RL_series("npcb_pad", "nmlcc", r_pcb_esr, l_pcb_esl)
        ckt.add_C("nmlcc", "0", c_pcb_mlcc)
        # Dual parallel 2.5 nH package bondwires from PCB pad to on-die VDD core rail
        ckt.add_RL_series("npcb_pad", "vdd_die", r_bond_single, l_bond_single)
        ckt.add_RL_series("npcb_pad", "vdd_die", r_bond_single, l_bond_single)
        # On-die 100 pF decap with controlled damping resistance r_damp_die
        ckt.add_R("vdd_die", "ndecap", r_damp_die)
        ckt.add_C("ndecap", "0", c_die)
        ckt.add_I("0", "vdd_die", 1.0)
        return ckt

    ckt_undamped = build_chip_pkg_pcb_pdn(r_damp_die=0.020)
    ckt_damped = build_chip_pkg_pcb_pdn(r_damp_die=z_char)

    freqs = np.linspace(250.0e6, 600.0e6, 351)
    z_undamped_peak = 0.0
    f_undamped_peak_mhz = 0.0
    z_damped_peak = 0.0
    for f_hz in freqs:
        vu, _ = ckt_undamped.solve(freq_hz=float(f_hz))
        vd, _ = ckt_damped.solve(freq_hz=float(f_hz))
        zu = float(abs(vu["vdd_die"]))
        zd = float(abs(vd["vdd_die"]))
        if zu > z_undamped_peak:
            z_undamped_peak = zu
            f_undamped_peak_mhz = 1.0e-6 * float(f_hz)
        if zd > z_damped_peak:
            z_damped_peak = zd

    assert 415.0 <= f_undamped_peak_mhz <= 445.0
    assert z_undamped_peak > 80.0
    assert z_damped_peak < 5.5

    # 2. Kelvin Package Sense-Pin MNA Eliminating `I_load * R_bond` Ground Bounce (T188.44)
    v_bg_ideal = 1.130
    i_core_load = 0.150  # 150 mA digital/MAC core switching current
    r_bond_pwr = 0.120
    r_bond_gnd = 0.120
    r_bond_sense = 0.150

    ckt_k = ComplexMNACircuit()
    ckt_k.add_V("VPCB_VDD", "pcb_vdd", "0", 1.80)
    ckt_k.add_R("pcb_vdd", "vdd_core", r_bond_pwr)
    ckt_k.add_R("vss_core", "0", r_bond_gnd)
    ckt_k.add_I("vdd_core", "vss_core", i_core_load)
    # On-die precision 1.130 V bandgap referenced to local on-die `vss_core`
    ckt_k.add_V("VBG_DIE", "vref_die", "vss_core", v_bg_ideal)
    # Dedicated Kelvin package sense bondwires (`VREF_SENSE`, `VSS_SENSE`) into high-Z external ADC
    ckt_k.add_R("vref_die", "pin_vref_sense", r_bond_sense)
    ckt_k.add_R("vss_core", "pin_vss_sense", r_bond_sense)
    # High-Z instrumentation load (`10 GΩ`) vs zero-current ideal sense
    ckt_k.add_R("pin_vref_sense", "pin_vss_sense", 1.0e10)
    vk, _ = ckt_k.solve()

    v_non_kelvin_pcb = float(vk["pin_vref_sense"].real)  # wrt PCB GND ("0") -> corrupted by I_core * R_bond_gnd
    v_kelvin_diff = float((vk["pin_vref_sense"] - vk["pin_vss_sense"]).real)
    non_kelvin_bounce_err_mv = 1.0e3 * abs(v_non_kelvin_pcb - v_bg_ideal)
    kelvin_bounce_err_mv = 1.0e3 * abs(v_kelvin_diff - v_bg_ideal)

    assert abs(non_kelvin_bounce_err_mv - 18.0) < 1.0e-5
    assert kelvin_bounce_err_mv < 1.0e-7

    return {
        "pkg_pdn_antiresonance_peak_mhz": float(f_undamped_peak_mhz),
        "pkg_pdn_undamped_peak_ohm": float(z_undamped_peak),
        "pkg_pdn_damped_peak_ohm": float(z_damped_peak),
        "pkg_pdn_optimal_rdamp_ohm": float(z_char),
        "kelvin_pkg_non_kelvin_err_mv": float(non_kelvin_bounce_err_mv),
        "kelvin_pkg_differential_sense_v": v_kelvin_diff,
        "kelvin_pkg_differential_err_mv": float(kelvin_bounce_err_mv),
    }


def mna_ref_b188_10() -> dict[str, float]:
    """
    B188_10 (`Part J` Capstone, Theorems T188.5, T188.46-T188.50):
      Dual-Foundry Post-Extraction Behavioral Equivalence:
        - Backend 1: `3.3 V` Discrete COTS PCB (`R0_pcb = 100 Ω`, copper `R_cu = 0.85 Ω`,
          SMD ESR `0.15 Ω`, pad `C_pad = 12 pF` pre-absorbed) 2-stage Zobel Bridged-T
          (`1/2 * 2/3 = 1/3`) + `100 kHz` active filter MNA,
        - Backend 2: `1.8 V` `Sky130A` CMOS GDSII (`R0_gds = 5.0 kΩ`, `xhrpoly` `2*R_head = 700 Ω`
          + `li1`/`met1` `150 Ω`, `MiM` fringe `0.85 pF` pre-absorbed) 2-stage Zobel Bridged-T
          (`1/2 * 2/3 = 1/3`) + `100 kHz` active filter MNA,
        verifying `max |H_pcb_norm(j*omega) - H_gds_norm(j*omega)| < 1e-12` (ideal active buffers)
        and `< 0.25%` under finite transistor open-loop gains (`A_ol_pcb = 2500`, `A_ol_gds = 900`).
    """
    fc_hz = 100.0e3
    v_stim_pcb = 3.30
    v_stim_gds = 1.80

    # Backend 1 (PCB): R0 = 100 Ω, stage gains (1/2, 2/3) -> H_dc = 1/3, active RC pole at 100 kHz
    r0_pcb = 100.0
    r_par_pcb = 0.85 + 0.15  # R_cu + r_cots = 1.00 Ω
    r_lpf_pcb = 1.0e3
    c_lpf_pcb = 1.0 / (2.0 * math.pi * fc_hz * r_lpf_pcb)  # 1.59154943 nF
    c_pad_pcb = 12.0e-12

    # Backend 2 (Sky130A GDSII): R0 = 5.0 kΩ, stage gains (1/2, 2/3) -> H_dc = 1/3, active RC pole at 100 kHz
    r0_gds = 5.0e3
    r_par_gds = 2.0 * 350.0 + 150.0  # 2 * R_head + R_li1_met1 = 850.0 Ω
    r_lpf_gds = 25.0e3
    c_lpf_gds = 1.0 / (2.0 * math.pi * fc_hz * r_lpf_gds)  # 63.661977 pF
    c_pex_gds = 0.85e-12

    def build_dual_backend_chain(
        v_stim: float,
        r0: float,
        r_par: float,
        r_lpf_tot: float,
        c_lpf_tot: float,
        c_par: float,
        a_ol_amp: float | None,
    ) -> ComplexMNACircuit:
        ckt = ComplexMNACircuit()
        ckt.add_V("VSTIM", "vin", "0", v_stim)

        def add_pex_res(n1: str, n2: str, tag: str, r_target: float) -> None:
            r_body = r_target - r_par
            ckt.add_R(n1, f"{tag}_int", r_body)
            ckt.add_R(f"{tag}_int", n2, r_par)

        # Stage 1 Bridged-T: g1 = 1/2 -> z1 = R0, z2 = R0
        add_pex_res("vin", "m1", "s1_l", r0)
        add_pex_res("m1", "n1", "s1_r", r0)
        add_pex_res("vin", "n1", "s1_b", r0)
        add_pex_res("m1", "0", "s1_sh", r0)

        # Stage 2 Bridged-T: g2 = 2/3 -> z1 = 0.5 * R0, z2 = 2.0 * R0
        add_pex_res("n1", "m2", "s2_l", r0)
        add_pex_res("m2", "n2", "s2_r", r0)
        add_pex_res("n1", "n2", "s2_b", 0.5 * r0)
        add_pex_res("m2", "0", "s2_sh", 2.0 * r0)
        add_pex_res("n2", "0", "s2_ld", r0)

        # Buffer + pre-absorbed 1st-order 100 kHz LPF stage (`n2 -> nbuf -> vout`)
        if a_ol_amp is None:
            ckt.add_VCVS("EBUF1", "nbuf", "0", "n2", "0", 1.0)
        else:
            # Finite-A_ol unity follower: V_out = A_ol * (V_in - V_out) => V_out / V_in = A_ol / (1 + A_ol)
            ckt.add_VCVS("EBUF1", "nbuf", "0", "n2", "nbuf", a_ol_amp)

        add_pex_res("nbuf", "nfilt", "lpf_r", r_lpf_tot)
        ckt.add_C("nfilt", "0", c_lpf_tot - c_par)
        ckt.add_C("nfilt", "0", c_par)

        if a_ol_amp is None:
            ckt.add_VCVS("EBUF2", "vout", "0", "nfilt", "0", 1.0)
        else:
            ckt.add_VCVS("EBUF2", "vout", "0", "nfilt", "vout", a_ol_amp)
        return ckt

    ckt_pcb_ideal = build_dual_backend_chain(
        v_stim_pcb, r0_pcb, r_par_pcb, r_lpf_pcb, c_lpf_pcb, c_pad_pcb, a_ol_amp=None
    )
    ckt_gds_ideal = build_dual_backend_chain(
        v_stim_gds, r0_gds, r_par_gds, r_lpf_gds, c_lpf_gds, c_pex_gds, a_ol_amp=None
    )
    ckt_pcb_real = build_dual_backend_chain(
        v_stim_pcb, r0_pcb, r_par_pcb, r_lpf_pcb, c_lpf_pcb, c_pad_pcb, a_ol_amp=2500.0
    )
    ckt_gds_real = build_dual_backend_chain(
        v_stim_gds, r0_gds, r_par_gds, r_lpf_gds, c_lpf_gds, c_pex_gds, a_ol_amp=900.0
    )

    freqs = np.logspace(1.0, 7.0, 40)
    max_ideal_diff = 0.0
    max_transistor_rel_diff_pct = 0.0
    zin_pcb_dc = 0.0
    zin_gds_dc = 0.0

    vp0, ip0 = ckt_pcb_ideal.solve(freq_hz=0.0)
    vg0, ig0 = ckt_gds_ideal.solve(freq_hz=0.0)
    zin_pcb_dc = float((vp0["vin"] / ip0["VSTIM"]).real)
    zin_gds_dc = float((vg0["vin"] / ig0["VSTIM"]).real)
    h_dc_ideal = 1.0 / 3.0

    for f_hz in freqs:
        vpi, _ = ckt_pcb_ideal.solve(freq_hz=float(f_hz))
        vgi, _ = ckt_gds_ideal.solve(freq_hz=float(f_hz))
        h_pcb_i = vpi["vout"] / v_stim_pcb
        h_gds_i = vgi["vout"] / v_stim_gds
        max_ideal_diff = max(max_ideal_diff, float(abs(h_pcb_i - h_gds_i)))

        vpr, _ = ckt_pcb_real.solve(freq_hz=float(f_hz))
        vgr, _ = ckt_gds_real.solve(freq_hz=float(f_hz))
        h_pcb_r = vpr["vout"] / v_stim_pcb
        h_gds_r = vgr["vout"] / v_stim_gds
        # Normalized to DC reference transfer (1/3) so percentage is full-scale transfer error:
        rel_pct = 100.0 * float(abs(h_pcb_r - h_gds_r)) / h_dc_ideal
        max_transistor_rel_diff_pct = max(max_transistor_rel_diff_pct, rel_pct)

    assert abs(zin_pcb_dc - 100.0) < 1.0e-11
    assert abs(zin_gds_dc - 5000.0) < 1.0e-9
    assert max_ideal_diff < 1.0e-12
    assert max_transistor_rel_diff_pct < 0.25

    return {
        "dual_pcb_3v3_zin_dc_ohm": zin_pcb_dc,
        "dual_sky130_1v8_zin_dc_ohm": zin_gds_dc,
        "dual_pcb_3v3_dc_vout_v": float(vp0["vout"].real),
        "dual_sky130_1v8_dc_vout_v": float(vg0["vout"].real),
        "dual_ideal_max_norm_transfer_diff": float(max_ideal_diff),
        "dual_transistor_max_rel_diff_pct": float(max_transistor_rel_diff_pct),
    }


ALL_MNA_REFERENCE_SOLVERS: dict[str, Callable[[], dict[str, float]]] = {
    "B188_01": mna_ref_b188_01,
    "B188_02": mna_ref_b188_02,
    "B188_03": mna_ref_b188_03,
    "B188_04": mna_ref_b188_04,
    "B188_05": mna_ref_b188_05,
    "B188_06": mna_ref_b188_06,
    "B188_07": mna_ref_b188_07,
    "B188_08": mna_ref_b188_08,
    "B188_09": mna_ref_b188_09,
    "B188_10": mna_ref_b188_10,
}


def run_all_pack_81_mna_references() -> dict[str, dict[str, float]]:
    """Executes all 10 independent `scipy.linalg` MNA & state-space reference solvers."""
    return {bench_id: solver() for bench_id, solver in ALL_MNA_REFERENCE_SOLVERS.items()}


def run_selftest() -> dict[str, dict[str, float]]:
    """
    Self-tests:
      1. Hierarchical `.subckt` `PHYSICAL_COTS` device expansion (`R, L, C, D, Q, M, V, I, X`)
         and strict rejection of every forbidden card prefix `B, E, G, H, F, S, W, K`.
      2. `parse_results` extraction contract.
      3. All 10 `mna_ref_b188_01`..`mna_ref_b188_10` `scipy.linalg` reference models.
    """
    valid_hier_netlist = """Pack 81 Hierarchical COTS + Sky130 Subcircuit Self-Test
.subckt sky130_inv a y vdd vss
MP1 y a vdd vdd pmos_1v8 w=2u l=0.15u
MN1 y a vss vss nmos_1v8 w=1u l=0.15u
.ends sky130_inv
.subckt sky130_buf a z vdd vss
X1 a mid vdd vss sky130_inv
X2 mid z vdd vss sky130_inv
Rload z vss 10k
Cdec vdd vss 10p
.ends sky130_buf
VDD vdd 0 1.8
VIN in 0 1.8
XBUF in out vdd 0 sky130_buf m=2
DANT in 0 ant_diode
QBG out in 0 pnp_sub
LWIRE vdd vpad 2.5n
IBIAS vdd out 10u
.control
op
print RESULT_OK = 1.0
.endc
.end
"""
    rep = audit_physical_cots_netlist_text(valid_hier_netlist, source_name="selftest_valid.cir")
    assert rep["scrutiny_tier"] == "PHYSICAL_COTS"
    # XBUF (m=2) expands to 2*(2*2 M + 1 R + 1 C) = 8 M + 2 R + 2 C; plus top-level 2 V + 1 D + 1 Q + 1 L + 1 I = 18 primitives
    assert rep["cots_device_count"] == 18
    assert rep["cots_device_breakdown"] == {"M": 8, "R": 2, "C": 2, "V": 2, "D": 1, "Q": 1, "L": 1, "I": 1}

    for bad_prefix, card_body in (
        ("B", "B1 n1 0 V=2*V(in)"),
        ("E", "E1 n1 0 in 0 10.0"),
        ("G", "G1 n1 0 in 0 1e-3"),
        ("H", "H1 n1 0 VIN 100.0"),
        ("F", "F1 n1 0 VIN 2.0"),
        ("S", "S1 n1 0 in 0 sw_mod"),
        ("W", "W1 n1 0 VIN isw_mod"),
        ("K", "K1 L1 L2 0.99"),
    ):
        bad_net = f"Title\nV1 in 0 1.0\n{card_body}\n.end\n"
        rejected = False
        try:
            audit_physical_cots_netlist_text(bad_net, source_name=f"bad_{bad_prefix}.cir")
        except AssertionError:
            rejected = True
        assert rejected, f"Auditor failed to reject forbidden '{bad_prefix}' card!"

        # Also verify rejection when hidden inside an uninstantiated `.subckt`!
        bad_sub = f"Title\n.subckt hidden a b\n{card_body}\n.ends\nV1 in 0 1.0\nR1 in 0 1k\n.end\n"
        rejected_sub = False
        try:
            audit_physical_cots_netlist_text(bad_sub, source_name=f"bad_sub_{bad_prefix}.cir")
        except AssertionError:
            rejected_sub = True
        assert rejected_sub, f"Auditor failed to reject forbidden '{bad_prefix}' inside .subckt!"

    parsed = parse_results("  RESULT_B188_01_Q = 5.000000\nRESULT_B188_10_DIFF = 1.2e-14\n")
    assert parsed == {"RESULT_B188_01_Q": 5.0, "RESULT_B188_10_DIFF": 1.2e-14}

    refs = run_all_pack_81_mna_references()
    assert len(refs) == 10
    _ = json.dumps(refs)
    return refs



HERE = Path(__file__).resolve().parent
PACK_DIR = HERE / "pack_81_m188_universal_ir_pcb_and_gdsii"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_81_m188_universal_ir_pcb_and_gdsii"


def run_ngspice_netlist(cir_path: Path) -> dict[str, float]:
    """Executes `ngspice -b` on `cir_path` and returns parsed `RESULT_*` metrics."""
    ngspice_bin = shutil.which("ngspice")
    assert ngspice_bin is not None, "ngspice binary not found in PATH"
    proc = subprocess.run(
        [ngspice_bin, "-b", str(cir_path)],
        capture_output=True,
        text=True,
        check=False,
        timeout=90,
    )
    combined = proc.stdout + "\n" + proc.stderr
    assert proc.returncode == 0, (
        f"ngspice failed on {cir_path.name} (rc={proc.returncode}):\n{combined[-1500:]}"
    )
    metrics = parse_results(combined)
    assert len(metrics) > 0, f"No RESULT_* metrics emitted by {cir_path.name}"
    return metrics


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="FieldLean Pack 81 (Module 188 v1.88.0) PHYSICAL_COTS ngspice-39 + scipy.linalg MNA Runner"
    )
    parser.add_argument(
        "--summary-out",
        type=Path,
        default=Path(tempfile.gettempdir()) / "pack_81_summary.json",
        help="Output path for pack_81_summary.json",
    )
    args = parser.parse_args(argv)

    assert PACK_DIR.is_dir(), f"Pack 81 netlist directory not found: {PACK_DIR}"
    cir_files = sorted(PACK_DIR.glob("B188_*.cir"))
    assert len(cir_files) == 10, f"Expected 10 Pack 81 netlists, found {len(cir_files)}"

    mna_refs = run_selftest()
    assert len(mna_refs) == 10

    summary: dict[str, Any] = {}
    total_prim_devices = 0
    agg_breakdown: dict[str, int] = {}

    for cpath in cir_files:
        bench_id = "_".join(cpath.name.split("_")[:2])  # B188_01 .. B188_10
        metrics = run_ngspice_netlist(cpath)
        entry = build_pack_summary_entry(
            cpath=cpath,
            metrics=metrics,
            mna_cross_verification=mna_refs[bench_id],
        )
        summary[cpath.name] = entry
        total_prim_devices += entry["cots_device_count"]
        for k, v in entry["cots_device_breakdown"].items():
            agg_breakdown[k] = agg_breakdown.get(k, 0) + v

    nnames = [c.name for c in cir_files]

    # B188_01: Traced Feedback Schur/Black Loop + Tow-Thomas Universal Biquad
    m01 = summary[nnames[0]]["metrics"]
    assert m01["RESULT_B188_01_BLACK_ERR_PCT"] < 0.05
    assert abs(m01["RESULT_B188_01_LP_DC_GAIN"] - 1.0) < 0.01
    assert abs(m01["RESULT_B188_01_BP_CENTER_FREQ_HZ"] - 15915.0) < 50.0
    assert abs(m01["RESULT_B188_01_Q_SELECTIVITY"] - 5.0) < 0.05
    assert m01["RESULT_B188_01_NOTCH_DEPTH_F0_DB"] < -60.0

    # B188_02: Martin-Sedra Parasitic-Insensitive Switched-Cap + Sky130 Gm-C Scaling
    m02 = summary[nnames[1]]["metrics"]
    assert m02["RESULT_B188_02_SC_FC_ERR_PCT"] < 3.5
    assert m02["RESULT_B188_02_SC_NAIVE_2SW_STRAY_ERR_PCT"] > 15.0
    assert abs(m02["RESULT_B188_02_GMC_PDK_DRIFT_PCT"]) < 1.0e-6

    # B188_03: Multi-Rail Power Tree + Canonical PWM Buck + 3-Phase Clarke + DAB
    m03 = summary[nnames[2]]["metrics"]
    assert abs(m03["RESULT_B188_03_BUCK_VOUT_AVG_V"] - 12.0) < 0.25
    assert abs(m03["RESULT_B188_03_CLARKE_NEUTRAL_SUM_MAX_MV"]) < 50.0
    assert m03["RESULT_B188_03_DAB_POWER_D025_W"] > 50.0
    assert abs(m03["RESULT_B188_03_DAB_POWER_D000_W"]) < 0.5

    # B188_04: Static CMOS NAND2/MUX2 + Synchronous 2-Bit Gray FSM + 4-Bit SAR CDAC
    m04 = summary[nnames[3]]["metrics"]
    assert m04["RESULT_B188_04_NAND2_VOH_MIN_V"] > 1.795
    assert m04["RESULT_B188_04_NAND2_VOL_MV"] < 5.0
    assert m04["RESULT_B188_04_MUX2_VOH_MIN_V"] > 1.795
    assert m04["RESULT_B188_04_MUX2_VOL_MAX_MV"] < 5.0
    assert m04["RESULT_B188_04_STATIC_IDD_NA"] < 10.0
    assert m04["RESULT_B188_04_CDAC_CODE11_ERR_MV"] < 1.0

    # B188_05: Left-Edge Manhattan Channel Interconnect + Zobel Pre-Absorption + Braid Crossover
    m05 = summary[nnames[4]]["metrics"]
    assert abs(m05["RESULT_B188_05_ZIN_DC_OHM"] - 100.0) < 1.0e-3
    assert abs(m05["RESULT_B188_05_ZIN_10MHZ_OHM"] - 100.0) < 1.0e-2
    assert m05["RESULT_B188_05_S11_10MHZ_DB"] < -50.0
    assert abs(m05["RESULT_B188_05_GAIN_DC_PREABSORBED"] - 0.5) < 1.0e-4
    assert abs(m05["RESULT_B188_05_SIGMA_CROSS_ISHORT_A"]) < 1.0e-15
    assert m05["RESULT_B188_05_XTALK_ISO_MIN_100MHZ_DB"] > 60.0

    # B188_06: CMOS A-B-B-A Multi-Finger + Gain-Boosted Cascode + Zero-TCR Bandgap + Well-Tap Latchup
    m06 = summary[nnames[5]]["metrics"]
    assert m06["RESULT_B188_06_ABBA_SUPPRESSION_X"] > 100.0
    assert m06["RESULT_B188_06_BOOST_VS_CASCODE_X"] > 100.0
    assert abs(m06["RESULT_B188_06_BANDGAP_VBG_27C_V"] - 1.205) < 0.01
    assert m06["RESULT_B188_06_LATCHUP_TAP15_VBE_PEAK_V"] < 0.30
    assert m06["RESULT_B188_06_LATCHUP_TAP15_POST_IDD_MA"] < 1.0e-4
    assert m06["RESULT_B188_06_LATCHUP_UNTAPPED_POST_IDD_MA"] > 10.0

    # B188_07: Sky130 xhrpoly Head-Compensation + 4x4 Unit-MiM + Antenna Diode + 16-Via Strap
    m07 = summary[nnames[6]]["metrics"]
    assert m07["RESULT_B188_07_XHRPOLY_COMP_ERR_PCT"] < 1.0e-6
    assert m07["RESULT_B188_07_XHRPOLY_NAIVE_ERR_PCT"] > 2.5
    assert m07["RESULT_B188_07_MIM_TILED_ERR_PPM"] < 10.0
    assert m07["RESULT_B188_07_ANTENNA_LEAK_1V8_PA"] < 1.0
    assert m07["RESULT_B188_07_ANTENNA_CLAMP_VMAX_V"] < 5.5
    assert m07["RESULT_B188_07_STRAP_16VIA_DROP_MV"] < 2.0

    # B188_08: Sky130 Post-PEX Metal Pre-Absorbed Filter + unithd Decap Row + ESD Clamp
    m08 = summary[nnames[7]]["metrics"]
    assert m08["RESULT_B188_08_PEX_PREABS_FC_ERR_PCT"] < 0.05
    assert m08["RESULT_B188_08_PEX_NAIVE_FC_ERR_PCT"] > 5.0
    assert m08["RESULT_B188_08_DECAP_DROOP_SUPPRESSION_X"] > 4.0
    assert m08["RESULT_B188_08_ESD_GATE_CLAMP_V"] < 5.5

    # B188_09: Package Bondwire PDN Resonance Damping + Kelvin Sense Bondwires
    m09 = summary[nnames[8]]["metrics"]
    assert m09["RESULT_B188_09_PDN_DAMPED_ZPEAK_OHM"] < 1.8
    assert m09["RESULT_B188_09_PDN_RESONANCE_SUPP_DB"] > 18.0
    assert m09["RESULT_B188_09_SHARED_VREF_ERR_LSB"] > 20.0
    assert m09["RESULT_B188_09_KELVIN_SENSE_ERR_LSB"] < 0.05

    # B188_10: Grand Dual-Foundry PCB (3.3V) vs Sky130A Post-PEX (1.8V) Behavioral Equivalence
    m10 = summary[nnames[9]]["metrics"]
    assert m10["RESULT_B188_10_DC_DUAL_MISMATCH_PCT"] < 0.25
    assert m10["RESULT_B188_10_ZOBEL_AC_MISMATCH_PCT"] < 0.25
    assert m10["RESULT_B188_10_BIQUAD_PB_MISMATCH_PCT"] < 0.25
    assert m10["RESULT_B188_10_BIQUAD_F0_MISMATCH_PCT"] < 0.25
    assert m10["RESULT_B188_10_MVM_DUAL_MISMATCH_PCT"] < 0.25
    assert abs(m10["RESULT_B188_10_CMP_LATCH_BIT_PCB"] - 1.0) < 1.0e-6
    assert abs(m10["RESULT_B188_10_CMP_LATCH_BIT_SKY130"] - 1.0) < 1.0e-6

    out_payload = {
        "pack": "Pack 81 (Module 188 v1.88.0)",
        "status": "10/10 PASS",
        "scrutiny_tier": "100% PHYSICAL_COTS",
        "forbidden_behavioral_cards": 0,
        "total_expanded_physical_devices": total_prim_devices,
        "aggregate_device_breakdown": agg_breakdown,
        "benchmarks": summary,
    }
    args.summary_out.write_text(json.dumps(out_payload, indent=2) + "\n")
    print(
        f"PACK 81 (MODULE 188 v1.88.0) NGSPICE-39 + SCIPY.LINALG MNA: 10/10 PASS | "
        f"100% PHYSICAL_COTS | {total_prim_devices} expanded physical devices {agg_breakdown} | "
        f"0 B/E/G/H/F/S/W/K cards"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
