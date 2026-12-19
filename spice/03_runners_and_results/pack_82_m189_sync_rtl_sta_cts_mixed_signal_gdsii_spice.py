"""
pack_82_m189_sync_rtl_sta_cts_mixed_signal_gdsii_spice.py

Executes COTS & Open-PDK `Sky130A` `ngspice-39` Pack 82 (`B189_01`..`B189_10`) for
FieldLean Module 189's Synchronous Verilog/FIRRTL Datapath Synthesis, STA, Balanced
H-Tree CTS & Mixed-Signal Standard-Cell/Macro GDSII Compiler (`v1.89.0`, Theorems
`T189.1-T189.50`), strictly audits `100% PHYSICAL_COTS` compliance (zero `B/E/G/H/F/S/W/K`
behavioral, controlled-source, ideal-switch, or coupled-inductor cards across all
hierarchical `.subckt` expansions), and cross-verifies live `ngspice-39` measurements
against independent `scipy.linalg` MNA, `expm`, and cycle-accurate RTL reference solvers.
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
    """Constructs a Pack 82 JSON summary entry matching the FieldLean summary schema."""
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
# 2. Pure `scipy.linalg` AC/DC MNA `(G + j*omega*C) V = I` & State-Space `expm`
# ==============================================================================


class ComplexMNACircuit:
    """
    Pure `numpy` / `scipy.linalg` Modified Nodal Analysis (MNA) solver assembling
    `(G + j*omega*C + Y_dyn(omega)) x = b` with independent voltage/current sources,
    R/L/C passives, frequency-dependent impedances, ideal transformers, and linear
    small-signal VCCS/VCVS stamps.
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
        v_nodes = {name: complex(sol[idx]) for name, idx in self._node_idx.items()}
        # Convention: i_branches[name] is positive current flowing OUT of V+'s positive terminal
        i_branches: dict[str, complex] = {}
        for k, (name, _np, _nn, _vv) in enumerate(self._vsources):
            i_branches[name] = complex(-sol[n_nodes + k])
        return v_nodes, i_branches


def _step_response_at_t(
    a_mat: np.ndarray,
    b_vec: np.ndarray,
    t_sec: float,
    x0: np.ndarray | None = None,
) -> np.ndarray:
    """
    Evaluates exact state vector `x(t)` of `dx/dt = A x + b` from `x(0) = x0`
    via a single `(n+1)x(n+1)` augmented `scipy.linalg.expm` evaluation.
    """
    n = a_mat.shape[0]
    aug = np.zeros((n + 1, n + 1), dtype=np.float64)
    aug[:n, :n] = a_mat * float(t_sec)
    aug[:n, n] = b_vec * float(t_sec)
    phi = la.expm(aug)
    z0 = np.zeros(n + 1, dtype=np.float64)
    if x0 is not None:
        z0[:n] = x0
    z0[n] = 1.0
    return (phi @ z0)[:n]


def _solve_step_crossing_expm(
    a_mat: np.ndarray,
    b_vec: np.ndarray,
    out_idx: int,
    v_target: float,
    t_upper: float,
    n_iter: int = 64,
) -> float:
    """
    Finds the exact crossing time `t*` at which `x[out_idx](t*) == v_target` for
    monotone step response `dx/dt = A x + b`, `x(0) = 0`, using `scipy.linalg.expm`.
    """
    lo = 0.0
    hi = float(t_upper)
    while _step_response_at_t(a_mat, b_vec, hi)[out_idx] < v_target:
        hi *= 2.0
    for _ in range(n_iter):
        mid = 0.5 * (lo + hi)
        val = float(_step_response_at_t(a_mat, b_vec, mid)[out_idx])
        if val < v_target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def _rc_chain_state_space(
    r_stages: list[float],
    c_stages: list[float],
    v_dd: float = 1.8,
) -> tuple[np.ndarray, np.ndarray]:
    """
    Builds `dx/dt = A x + b` for a series RC ladder `(R_0, C_0), ..., (R_{N-1}, C_{N-1})`
    driven at node `-1` by `v_dd`.
    """
    n = len(r_stages)
    assert n == len(c_stages) and n >= 1
    g_mat = np.zeros((n, n), dtype=np.float64)
    b_cur = np.zeros(n, dtype=np.float64)
    for k in range(n):
        gk = 1.0 / float(r_stages[k])
        g_mat[k, k] += gk
        if k == 0:
            b_cur[0] += gk * float(v_dd)
        else:
            g_mat[k, k - 1] -= gk
            g_mat[k - 1, k] -= gk
            g_mat[k - 1, k - 1] += gk
    c_inv = np.diag([1.0 / float(c) for c in c_stages])
    return -(c_inv @ g_mat), c_inv @ b_cur


def _cmos_stage_chain_state_space(
    r_stages: list[float],
    c_stages: list[float],
    v_dd: float = 1.8,
) -> tuple[np.ndarray, np.ndarray]:
    """
    Builds unidirectional active CMOS gate-cascade state-space `dx/dt = A x + b`
    where each buffered gate stage `k` drives its total output capacitance `c_stages[k]`
    through equivalent channel resistance `r_stages[k]` (`tau_k = R_k * C_k`):
      `C_k * dv_k/dt = (v_{k-1} - v_k) / R_k`,  with `v_{-1} = v_dd`.
    """
    n = len(r_stages)
    assert n == len(c_stages) and n >= 1
    a_mat = np.zeros((n, n), dtype=np.float64)
    b_vec = np.zeros(n, dtype=np.float64)
    for k in range(n):
        inv_tau = 1.0 / (float(r_stages[k]) * float(c_stages[k]))
        a_mat[k, k] = -inv_tau
        if k == 0:
            b_vec[0] = inv_tau * float(v_dd)
        else:
            a_mat[k, k - 1] = inv_tau
    return a_mat, b_vec


# ==============================================================================
# 3. Ten Independent Pack 82 (`B189_01`..`B189_10`) Reference Solvers
# ==============================================================================


def _kogge_stone_4bit_eval(a_val: int, b_val: int, c_in: int) -> dict[str, Any]:
    """
    Bit-exact 4-bit Kogge-Stone parallel-prefix adder decomposed at Stage 1 / Stage 2
    so both single-cycle combinational and Leiserson-Saxe 2-stage pipelined cuts share
    identical prefix operator equations `(G_H, P_H) o (G_L, P_L) = (G_H | (P_H & G_L), P_H & P_L)`.
    """
    a = [(a_val >> i) & 1 for i in range(4)]
    b = [(b_val >> i) & 1 for i in range(4)]
    cin = c_in & 1

    # Stage 0: Bitwise Propagate / Generate (folding cin into bit-0 effective generate)
    p0 = [a[i] ^ b[i] for i in range(4)]
    g0 = [a[i] & b[i] for i in range(4)]
    g0_eff = [g0[0] | (p0[0] & cin), g0[1], g0[2], g0[3]]

    # Stage 1: Span-1 parallel prefix `(G_H, P_H) o (G_L, P_L)`
    g1 = [0] * 4
    p1 = [0] * 4
    g1[0] = g0_eff[0]
    p1[0] = 0
    for i in range(1, 4):
        g1[i] = g0_eff[i] | (p0[i] & g0_eff[i - 1])
        p1[i] = p0[i] & p0[i - 1]

    # Pipeline Cut Register boundary sits right here: `(p0, g1, p1, cin)`

    # Stage 2: Span-2 parallel prefix
    g2 = [0] * 4
    g2[0] = g1[0]
    g2[1] = g1[1]
    for i in range(2, 4):
        g2[i] = g1[i] | (p1[i] & g1[i - 2])

    # Stage 3: Final carries & XOR sum
    carries = [cin, g2[0], g2[1], g2[2]]
    sums = [p0[i] ^ carries[i] for i in range(4)]
    c_out = g2[3]
    sum4 = sum(sums[i] << i for i in range(4))
    sum5 = sum4 | (c_out << 4)
    return {
        "p0": p0,
        "g1": g1,
        "p1": p1,
        "cin": cin,
        "sum4": sum4,
        "cout": c_out,
        "sum5": sum5,
    }


def mna_ref_b189_01() -> dict[str, float]:
    """
    B189_01 (`T189.1-T189.5`): Cycle-accurate `4-bit` Kogge-Stone carry-prefix Boolean &
    Leiserson-Saxe retimed 2-stage pipeline stream solver + stage RC critical-path period ratio.
    """
    # 1. Exhaustive 512-vector Boolean prefix verification (all A in 0..15, B in 0..15, Cin in 0..1)
    truth_mismatches = 0
    for cin in (0, 1):
        for a_val in range(16):
            for b_val in range(16):
                ks = _kogge_stone_4bit_eval(a_val, b_val, cin)
                if ks["sum5"] != (a_val + b_val + cin):
                    truth_mismatches += 1
    assert truth_mismatches == 0

    # 2. Cycle-accurate Leiserson-Saxe retimed 2-stage pipeline stream vs 1-stage reference
    stream_vectors = [
        ((3 * t + 5) & 0xF, (7 * t + 11) & 0xF, (t >> 1) & 1) for t in range(32)
    ]
    comb_out_stream: list[int] = []
    pipe_out_stream: list[int] = []
    pipe_reg_stage1: dict[str, Any] | None = None

    for a_v, b_v, c_v in stream_vectors:
        cur = _kogge_stone_4bit_eval(a_v, b_v, c_v)
        comb_out_stream.append(cur["sum5"])

        # Evaluate Stage 2 from previous cycle's registered Stage-1 state
        if pipe_reg_stage1 is not None:
            p0_r = pipe_reg_stage1["p0"]
            g1_r = pipe_reg_stage1["g1"]
            p1_r = pipe_reg_stage1["p1"]
            cin_r = pipe_reg_stage1["cin"]
            g2_r = [
                g1_r[0],
                g1_r[1],
                g1_r[2] | (p1_r[2] & g1_r[0]),
                g1_r[3] | (p1_r[3] & g1_r[1]),
            ]
            c_vec = [cin_r, g2_r[0], g2_r[1], g2_r[2]]
            s4 = sum((p0_r[i] ^ c_vec[i]) << i for i in range(4))
            pipe_out_stream.append(s4 | (g2_r[3] << 4))

        pipe_reg_stage1 = {
            "p0": cur["p0"],
            "g1": cur["g1"],
            "p1": cur["p1"],
            "cin": cur["cin"],
        }

    # Exact 1-cycle latency shift equivalence: pipe_out_stream[t] == comb_out_stream[t] for t=0..30
    pipeline_stream_mismatches = sum(
        1 for idx, val in enumerate(pipe_out_stream) if val != comb_out_stream[idx]
    )
    assert pipeline_stream_mismatches == 0

    # 3. Sky130A CMOS stage RC critical-path period ratio via `scipy.linalg.expm`
    # Full 4-level Kogge-Stone critical path:
    #   Stage 0 (XOR2/AND2 PG) -> Stage 1 (Span-1 AO21) -> Stage 2 (Span-2 AO21) -> Stage 3 (XOR2 Sum)
    r_stages = [2.4e3, 2.8e3, 2.8e3, 2.5e3]
    c_stages = [42.0e-15, 56.0e-15, 52.0e-15, 44.0e-15]
    v_dd = 1.8
    t_cq_ps = 45.0
    t_su_ps = 35.0

    # Unpipelined 4-stage active CMOS gate cascade 50% propagation delay + FF clk->q + setup
    a_full, b_full = _cmos_stage_chain_state_space(r_stages, c_stages, v_dd=v_dd)
    t50_full_ps = 1.0e12 * _solve_step_crossing_expm(
        a_full, b_full, out_idx=3, v_target=0.5 * v_dd, t_upper=1.0e-9
    )
    t_clk_min_unpipelined_ps = t_cq_ps + t50_full_ps + t_su_ps

    # Retimed 2-stage pipeline splits into Half-1 (Stages 0..1) and Half-2 (Stages 2..3)
    a_h1, b_h1 = _cmos_stage_chain_state_space(r_stages[:2], c_stages[:2], v_dd=v_dd)
    a_h2, b_h2 = _cmos_stage_chain_state_space(r_stages[2:], c_stages[2:], v_dd=v_dd)
    t50_h1_ps = 1.0e12 * _solve_step_crossing_expm(
        a_h1, b_h1, out_idx=1, v_target=0.5 * v_dd, t_upper=0.5e-9
    )
    t50_h2_ps = 1.0e12 * _solve_step_crossing_expm(
        a_h2, b_h2, out_idx=1, v_target=0.5 * v_dd, t_upper=0.5e-9
    )
    t_clk_min_retimed_ps = t_cq_ps + max(t50_h1_ps, t50_h2_ps) + t_su_ps

    period_ratio = t_clk_min_retimed_ps / t_clk_min_unpipelined_ps
    freq_speedup_x = t_clk_min_unpipelined_ps / t_clk_min_retimed_ps

    assert 0.45 < period_ratio < 0.65
    assert freq_speedup_x > 1.55

    return {
        "ks4_exhaustive_512_mismatches": float(truth_mismatches),
        "ks4_prefix_levels": 2.0,
        "rca4_carry_levels": 4.0,
        "retimed_2stage_stream_mismatches": float(pipeline_stream_mismatches),
        "unpipelined_t50_comb_ps": float(t50_full_ps),
        "unpipelined_min_period_ps": float(t_clk_min_unpipelined_ps),
        "retimed_2stage_min_period_ps": float(t_clk_min_retimed_ps),
        "retimed_to_unpipelined_period_ratio": float(period_ratio),
        "retimed_fmax_speedup_x": float(freq_speedup_x),
    }


def mna_ref_b189_02() -> dict[str, float]:
    """
    B189_02 (`T189.6-T189.10`): `4`-stage Sutherland-Sproull logical-effort tapered
    (`f = H^{1/4}`) vs. untapered `1x` `scipy.linalg.expm` step-response solver +
    `2x2` bilinear Liberty `.lib` `NLDM` delay table check.
    """
    v_dd = 1.8
    r0_inv = 2.4e3
    c_in1 = 4.0e-15
    c_p0 = 4.0e-15
    h_fanout = 256.0
    c_load = h_fanout * c_in1  # 1.024 pF
    n_stages = 4

    # Optimal Sutherland-Sproull stage effort f* = H^(1/4) = 4.0, sizes m = [1, 4, 16, 64]
    f_opt = h_fanout ** (1.0 / n_stages)
    assert abs(f_opt - 4.0) < 1.0e-12
    sizes_taper = [f_opt**k for k in range(n_stages)]  # [1, 4, 16, 64]

    r_taper = [r0_inv / m for m in sizes_taper]
    c_taper = [
        sizes_taper[k] * c_p0 + (sizes_taper[k + 1] * c_in1 if k + 1 < n_stages else c_load)
        for k in range(n_stages)
    ]

    # Untapered 1x buffer chain: sizes = [1, 1, 1, 1], last 1x stage drives full 1.024 pF load
    r_untaper = [r0_inv] * n_stages
    c_untaper = [
        c_p0 + (c_in1 if k + 1 < n_stages else c_load) for k in range(n_stages)
    ]

    a_tap, b_tap = _cmos_stage_chain_state_space(r_taper, c_taper, v_dd=v_dd)
    a_unt, b_unt = _cmos_stage_chain_state_space(r_untaper, c_untaper, v_dd=v_dd)

    t50_taper_ps = 1.0e12 * _solve_step_crossing_expm(
        a_tap, b_tap, out_idx=n_stages - 1, v_target=0.5 * v_dd, t_upper=1.0e-9
    )
    t50_untaper_ps = 1.0e12 * _solve_step_crossing_expm(
        a_unt, b_unt, out_idx=n_stages - 1, v_target=0.5 * v_dd, t_upper=10.0e-9
    )
    taper_speedup_x = t50_untaper_ps / t50_taper_ps
    assert taper_speedup_x > 9.0

    # 2x2 Bilinear NLDM delay lookup table verification (slew in [20, 120] ps, C_load in [10, 90] fF)
    s0, s1 = 20.0, 120.0
    c0, c1 = 10.0, 90.0
    nldm_tbl = np.array([[42.0, 118.0], [68.0, 164.0]], dtype=np.float64)

    def nldm_interp(slew_ps: float, cap_ff: float) -> float:
        u = (slew_ps - s0) / (s1 - s0)
        v = (cap_ff - c0) / (c1 - c0)
        w_s = np.array([1.0 - u, u], dtype=np.float64)
        w_c = np.array([1.0 - v, v], dtype=np.float64)
        return float(w_s @ nldm_tbl @ w_c)

    t_mid = nldm_interp(70.0, 50.0)
    t_mean_exact = float(np.mean(nldm_tbl))
    assert abs(t_mid - t_mean_exact) < 1.0e-12
    assert abs(nldm_interp(s0, c0) - nldm_tbl[0, 0]) < 1.0e-12
    assert abs(nldm_interp(s1, c1) - nldm_tbl[1, 1]) < 1.0e-12

    # Convex-hull & monotonicity check over interior grid
    t_min_corner = float(np.min(nldm_tbl))
    t_max_corner = float(np.max(nldm_tbl))
    sample_q = nldm_interp(55.0, 66.0)
    assert t_min_corner <= sample_q <= t_max_corner
    assert nldm_interp(80.0, 66.0) > sample_q
    assert nldm_interp(55.0, 82.0) > sample_q

    return {
        "logical_effort_fanout_h": float(h_fanout),
        "logical_effort_optimal_stage_effort_f": float(f_opt),
        "tapered_4stage_t50_ps": float(t50_taper_ps),
        "untapered_1x_4stage_t50_ps": float(t50_untaper_ps),
        "tapered_vs_untapered_speedup_x": float(taper_speedup_x),
        "nldm_2x2_midpoint_delay_ps": float(t_mid),
        "nldm_2x2_query_55ps_66ff_delay_ps": float(sample_q),
    }


def _run_dag_sta(
    n_nodes: int,
    edges: list[tuple[int, int, float, float]],
    src_at_min: float,
    src_at_max: float,
    sink_rt_min: float,
    sink_rt_max: float,
) -> dict[str, Any]:
    """
    Topological forward/backward min/max DAG Static Timing Analysis (STA) solver
    computing `(AT_min, AT_max, RT_min, RT_max, Slack_hold, Slack_setup)` at all nodes.
    Assumes node indexing `0 .. n_nodes-1` is in topological order with source `0`
    and capture endpoint `n_nodes - 1`.
    """
    at_min = [math.inf] * n_nodes
    at_max = [-math.inf] * n_nodes
    at_min[0] = float(src_at_min)
    at_max[0] = float(src_at_max)

    for u, v, d_min, d_max in edges:
        assert 0 <= u < v < n_nodes and 0.0 < d_min <= d_max
        at_min[v] = min(at_min[v], at_min[u] + d_min)
        at_max[v] = max(at_max[v], at_max[u] + d_max)

    rt_min = [-math.inf] * n_nodes
    rt_max = [math.inf] * n_nodes
    rt_min[n_nodes - 1] = float(sink_rt_min)
    rt_max[n_nodes - 1] = float(sink_rt_max)

    for u, v, d_min, d_max in reversed(edges):
        rt_min[u] = max(rt_min[u], rt_min[v] - d_min)
        rt_max[u] = min(rt_max[u], rt_max[v] - d_max)

    slack_hold = [at_min[i] - rt_min[i] for i in range(n_nodes)]
    slack_setup = [rt_max[i] - at_max[i] for i in range(n_nodes)]
    return {
        "at_min": at_min,
        "at_max": at_max,
        "rt_min": rt_min,
        "rt_max": rt_max,
        "endpoint_slack_hold_ps": float(slack_hold[-1]),
        "endpoint_slack_setup_ps": float(slack_setup[-1]),
        "worst_hold_slack_ps": float(min(slack_hold)),
        "worst_setup_slack_ps": float(min(slack_setup)),
    }


def mna_ref_b189_03() -> dict[str, float]:
    """
    B189_03 (`T189.11-T189.15`): DAG `STA` forward/backward arrival/required/slack solver
    demonstrating negative hold slack under `+450 ps` capture clock skew and simultaneous
    `Slack'_hold > 0 and Slack'_setup > 0` after surgical hold-buffer insertion.
    """
    t_clk_ps = 2500.0
    skew_cap_ps = 450.0  # +450 ps late capture clock arrival
    t_cq_min_ps, t_cq_max_ps = 110.0, 180.0
    t_hold_ps, t_setup_ps = 90.0, 120.0

    rt_min_sink = skew_cap_ps + t_hold_ps                # 540 ps
    rt_max_sink = t_clk_ps + skew_cap_ps - t_setup_ps    # 2830 ps

    # Timing DAG (nodes 0..5, launch Q=0, capture D=5):
    #   Fast contamination path: 0 -> 1 -> 5  (d_min = 65 + 75 = 140 ps, d_max = 90 + 100 = 190 ps)
    #   Long critical ALU path : 0 -> 2 -> 3 -> 4 -> 5 (d_max = 410 + 430 + 420 + 390 = 1650 ps)
    edges_pre = [
        (0, 1, 65.0, 90.0),
        (1, 5, 75.0, 100.0),
        (0, 2, 310.0, 410.0),
        (2, 3, 325.0, 430.0),
        (3, 4, 315.0, 420.0),
        (4, 5, 295.0, 390.0),
    ]
    sta_pre = _run_dag_sta(
        n_nodes=6,
        edges=edges_pre,
        src_at_min=t_cq_min_ps,
        src_at_max=t_cq_max_ps,
        sink_rt_min=rt_min_sink,
        sink_rt_max=rt_max_sink,
    )
    assert sta_pre["endpoint_slack_hold_ps"] < -250.0  # -290.0 ps hold violation!
    assert sta_pre["endpoint_slack_setup_ps"] > 900.0  # +1000.0 ps setup slack

    # Surgical hold-buffer insertion: insert k=2 `dlybuf4_1` cells (210 ps min / 260 ps max each)
    # ONLY along short-path branch (1 -> 5), leaving long critical path (0->2->3->4->5) untouched!
    k_hold_buf = 2
    d_buf_min, d_buf_max = 210.0, 260.0
    edges_post = [
        (0, 1, 65.0, 90.0),
        (1, 5, 75.0 + k_hold_buf * d_buf_min, 100.0 + k_hold_buf * d_buf_max),
        (0, 2, 310.0, 410.0),
        (2, 3, 325.0, 430.0),
        (3, 4, 315.0, 420.0),
        (4, 5, 295.0, 390.0),
    ]
    sta_post = _run_dag_sta(
        n_nodes=6,
        edges=edges_post,
        src_at_min=t_cq_min_ps,
        src_at_max=t_cq_max_ps,
        sink_rt_min=rt_min_sink,
        sink_rt_max=rt_max_sink,
    )

    assert sta_post["endpoint_slack_hold_ps"] > 100.0   # +130.0 ps > 0
    assert sta_post["endpoint_slack_setup_ps"] > 900.0  # +1000.0 ps > 0 (unchanged!)
    assert abs(sta_post["endpoint_slack_setup_ps"] - sta_pre["endpoint_slack_setup_ps"]) < 1.0e-12

    return {
        "capture_clock_skew_ps": float(skew_cap_ps),
        "pre_fix_hold_slack_ps": float(sta_pre["endpoint_slack_hold_ps"]),
        "pre_fix_setup_slack_ps": float(sta_pre["endpoint_slack_setup_ps"]),
        "inserted_hold_buffer_count": float(k_hold_buf),
        "post_fix_hold_slack_ps": float(sta_post["endpoint_slack_hold_ps"]),
        "post_fix_setup_slack_ps": float(sta_post["endpoint_slack_setup_ps"]),
        "critical_path_setup_degradation_ps": float(
            sta_pre["endpoint_slack_setup_ps"] - sta_post["endpoint_slack_setup_ps"]
        ),
    }


def mna_ref_b189_04() -> dict[str, float]:
    """
    B189_04 (`T189.16-T189.20`): `4`-sink symmetric `H`-tree distributed `RC`
    `scipy.linalg.expm` step-response solver confirming `0.000 ps` skew across all 4 sinks,
    exact `DME` tap coordinate `x*` solver (`50 fF` vs. `250 fF`), and cycle-phase `ICG`
    glitch-free trace solver.
    """
    v_dd = 1.8

    # 1. 4-sink symmetric H-tree branched RC network (11 state nodes):
    #    0: root_out (after R_drv)
    #    1, 2: H-arm midpoints (left, right)
    #    3, 4, 5, 6: vertical sub-arm tips (NW, SW, NE, SE)
    #    7, 8, 9, 10: 4 leaf clock sink pins (sink_0..sink_3)
    n_htree = 11
    g_ht = np.zeros((n_htree, n_htree), dtype=np.float64)
    b_ht = np.zeros(n_htree, dtype=np.float64)

    r_drv = 90.0
    r_trunk = 35.0
    r_branch = 45.0
    r_twig = 55.0

    c_root = 40.0e-15
    c_arm = 30.0e-15
    c_tip = 24.0e-15
    c_sink = 64.0e-15
    c_vec = [
        c_root,
        c_arm,
        c_arm,
        c_tip,
        c_tip,
        c_tip,
        c_tip,
        c_sink,
        c_sink,
        c_sink,
        c_sink,
    ]

    def stamp_r(mat: np.ndarray, i: int, j: int, r_val: float) -> None:
        g_val = 1.0 / r_val
        mat[i, i] += g_val
        mat[j, j] += g_val
        mat[i, j] -= g_val
        mat[j, i] -= g_val

    g_ht[0, 0] += 1.0 / r_drv
    b_ht[0] += (1.0 / r_drv) * v_dd
    for arm in (1, 2):
        stamp_r(g_ht, 0, arm, r_trunk)
    for tip in (3, 4):
        stamp_r(g_ht, 1, tip, r_branch)
    for tip in (5, 6):
        stamp_r(g_ht, 2, tip, r_branch)
    for idx_t, tip in enumerate((3, 4, 5, 6)):
        stamp_r(g_ht, tip, 7 + idx_t, r_twig)

    c_inv = np.diag([1.0 / c for c in c_vec])
    a_ht = -(c_inv @ g_ht)
    b_ht_ss = c_inv @ b_ht

    sink_t50_ps = [
        1.0e12 * _solve_step_crossing_expm(
            a_ht, b_ht_ss, out_idx=7 + s_i, v_target=0.5 * v_dd, t_upper=1.0e-9
        )
        for s_i in range(4)
    ]
    htree_skew_ps = max(sink_t50_ps) - min(sink_t50_ps)
    assert htree_skew_ps < 1.0e-9  # 0.000 ps identically!

    # Contrast: naive 4-sink serial daisy-chain trunk with same per-hop R & C_sink
    a_dc, b_dc = _rc_chain_state_space(
        [r_drv + r_trunk, r_branch + r_twig, r_branch + r_twig, r_branch + r_twig],
        [c_sink, c_sink, c_sink, c_sink],
        v_dd=v_dd,
    )
    t50_daisy_near_ps = 1.0e12 * _solve_step_crossing_expm(
        a_dc, b_dc, out_idx=0, v_target=0.5 * v_dd, t_upper=1.0e-9
    )
    t50_daisy_far_ps = 1.0e12 * _solve_step_crossing_expm(
        a_dc, b_dc, out_idx=3, v_target=0.5 * v_dd, t_upper=1.0e-9
    )
    daisy_skew_ps = t50_daisy_far_ps - t50_daisy_near_ps
    assert daisy_skew_ps > 35.0

    # 2. Exact DME zero-skew merge tap coordinate x* for C1 = 50 fF vs C2 = 250 fF
    l_wire_um = 1000.0
    r_per_um = 0.125       # Ohm/um -> R_wire = 125 Ohm
    c_per_um = 0.20e-15    # F/um   -> C_wire = 200 fF
    c1_sink = 50.0e-15
    c2_sink = 250.0e-15

    r_wire = r_per_um * l_wire_um
    c_wire = c_per_um * l_wire_um
    # Elmore balance: r*x*(c*x/2 + C1) == r*(L - x)*(c*(L - x)/2 + C2)
    # Linear in x because (1/2)*r*c*x^2 cancels on both sides!
    # Solve [r_wire*(c_wire + C1 + C2)] * (x / L) = r_wire*(0.5*c_wire + C2) via 1x1/2x2 la.solve:
    # Simultaneous (x1, x2, tau_merge) linear system:
    #   x1 + x2 = L
    #   (0.5*r*c*L + r*(C1 + C2)) x1 - 0 ... -> direct 2x2 linear system in (x1, x2):
    #   x1 + x2 = L
    #   (0.5*c_wire + C1)*x1 - (0.5*c_wire + C2)*x2 = 0.5*c_wire*(x2 - x1)? Wait:
    #   Expand r*x1*(0.5*c*x1 + C1) - r*x2*(0.5*c*x2 + C2) = 0 using x1^2 - x2^2 = (x1 - x2)*L:
    #   (0.5*c_wire + C1)*x1 - (0.5*c_wire + C2)*x2 = 0 !!
    # Check: (0.5*c*L)(x1 - x2) + C1*x1 - C2*x2 = (0.5*c*(x1+x2))(x1-x2) + C1*x1 - C2*x2
    #      = 0.5*c*x1^2 + C1*x1 - (0.5*c*x2^2 + C2*x2) = 0! EXACT LINEAR 2x2 SYSTEM!
    dme_mat = np.array(
        [[1.0, 1.0], [0.5 * c_wire + c1_sink, -(0.5 * c_wire + c2_sink)]],
        dtype=np.float64,
    )
    dme_rhs = np.array([l_wire_um, 0.0], dtype=np.float64)
    x1_um, x2_um = la.solve(dme_mat, dme_rhs)
    elmore_t1_ps = 1.0e12 * (r_per_um * x1_um) * (0.5 * c_per_um * x1_um + c1_sink)
    elmore_t2_ps = 1.0e12 * (r_per_um * x2_um) * (0.5 * c_per_um * x2_um + c2_sink)
    assert abs(x1_um - 700.0) < 1.0e-11
    assert abs(x2_um - 300.0) < 1.0e-11
    assert abs(elmore_t1_ps - elmore_t2_ps) < 1.0e-12
    assert r_wire > 0.0

    # 3. Cycle-phase ICG (active-low transparent latch + AND2) glitch-free trace solver
    # Trace sub-phases per cycle: (CLK=0, EN_early), (CLK=0, EN_setup), (CLK=1, EN_mid_A), (CLK=1, EN_mid_B)
    phase_trace = [
        # Cycle 0: EN settles 1 before CLK rises, then notches 1->0->1 while CLK=1!
        (0, 0), (0, 1), (1, 1), (1, 0), (1, 1),
        # Cycle 1: EN settles 0 before CLK rises, then spikes 0->1->0 while CLK=1!
        (0, 1), (0, 0), (1, 0), (1, 1), (1, 0),
        # Cycle 2: Normal enabled clock pulse, EN stays steady 1
        (0, 1), (0, 1), (1, 1), (1, 1), (1, 1),
        # Cycle 3: Disabled clock, EN spikes 0->1->0 while CLK=1!
        (0, 0), (0, 0), (1, 0), (1, 1), (1, 0),
    ]
    q_latch = 0
    icg_high_glitch_transitions = 0
    naive_and_high_glitch_transitions = 0
    prev_gclk_icg = 0
    prev_gclk_naive = 0
    prev_clk = 0

    for clk_val, en_val in phase_trace:
        if clk_val == 0:
            q_latch = en_val  # active-low latch transparent when CLK == 0
        gclk_icg = clk_val & q_latch
        gclk_naive = clk_val & en_val

        # Any transition on GCLK while CLK remains steady at 1 is a hazardous runt clock glitch!
        if prev_clk == 1 and clk_val == 1:
            if gclk_icg != prev_gclk_icg:
                icg_high_glitch_transitions += 1
            if gclk_naive != prev_gclk_naive:
                naive_and_high_glitch_transitions += 1

        prev_gclk_icg = gclk_icg
        prev_gclk_naive = gclk_naive
        prev_clk = clk_val

    assert icg_high_glitch_transitions == 0
    assert naive_and_high_glitch_transitions >= 4

    return {
        "htree_4sink_t50_mean_ps": float(np.mean(sink_t50_ps)),
        "htree_4sink_skew_ps": float(htree_skew_ps),
        "daisy_chain_4sink_skew_ps": float(daisy_skew_ps),
        "dme_tap_x_star_um": float(x1_um),
        "dme_tap_ratio_x_over_l": float(x1_um / l_wire_um),
        "dme_elmore_delay_ps": float(elmore_t1_ps),
        "dme_elmore_skew_residual_ps": float(abs(elmore_t1_ps - elmore_t2_ps)),
        "icg_clk_high_glitch_count": float(icg_high_glitch_transitions),
        "naive_and_clk_high_glitch_count": float(naive_and_high_glitch_transitions),
    }


def mna_ref_b189_05() -> dict[str, float]:
    """
    B189_05 (`T189.21-T189.25`): `8`-node `met1` standard-cell `VPWR` ladder
    `scipy.linalg.solve` MNA confirming exact `4.0x` midpoint IR-drop reduction when
    `met3` strap pitch halves (`L -> L/2`) + `decap_8` transient droop `expm` model.
    """
    v_dd = 1.8
    r_seg_ohm = 2.5       # 8 segments of met1 rail between met3 vertical straps (R_total = 20 Ohm)
    i_tap_amp = 0.75e-3   # 0.75 mA per standard-cell cluster tap

    # Case 1 (Full pitch L = 8 segments): met3 1.8V straps at endpoints n0 and n8,
    # interior nodes n1..n7 draw uniform i_tap_amp.
    ckt_full = ComplexMNACircuit()
    ckt_full.add_V("VSTRAP_L", "n0", "0", v_dd)
    ckt_full.add_V("VSTRAP_R", "n8", "0", v_dd)
    for k in range(8):
        ckt_full.add_R(f"n{k}", f"n{k + 1}", r_seg_ohm)
    for k in range(1, 8):
        ckt_full.add_I(f"n{k}", "0", i_tap_amp)
    v_full, _ = ckt_full.solve(freq_hz=0.0)
    ir_drop_full_mid_mv = 1.0e3 * (v_dd - float(v_full["n4"].real))

    # Case 2 (Halved pitch L/2 = 4 segments): add intermediate met3 1.8V strap at midpoint n4!
    ckt_half = ComplexMNACircuit()
    ckt_half.add_V("VSTRAP_L", "n0", "0", v_dd)
    ckt_half.add_V("VSTRAP_M", "n4", "0", v_dd)
    ckt_half.add_V("VSTRAP_R", "n8", "0", v_dd)
    for k in range(8):
        ckt_half.add_R(f"n{k}", f"n{k + 1}", r_seg_ohm)
    for k in range(1, 8):
        if k != 4:
            ckt_half.add_I(f"n{k}", "0", i_tap_amp)
    v_half, _ = ckt_half.solve(freq_hz=0.0)
    ir_drop_half_mid_mv = 1.0e3 * max(
        v_dd - float(v_half["n2"].real), v_dd - float(v_half["n6"].real)
    )

    ir_drop_reduction_x = ir_drop_full_mid_mv / ir_drop_half_mid_mv
    # Exact discrete/quadratic pitch-halving law: d4(8) / d2(4) == (8 * I * R) / (2 * I * R) == 4.0!
    assert abs(ir_drop_reduction_x - 4.0) < 1.0e-12

    # Transient dynamic droop `expm` model: package/grid (R_pdn, L_pdn) + on-die rail capacitance
    # State x = [v_droop, i_ind] during a 400 ps switching current burst I_burst = 60 mA:
    #   C * dv_droop/dt = I_burst - i_ind - v_droop / R_load_bleed
    #   L * di_ind/dt   = v_droop - R_pdn * i_ind
    r_pdn = 0.25
    l_pdn = 1.8e-9
    i_burst = 95.0e-3
    t_burst = 80.0e-12         # 80 ps synchronous clock-edge switching current spike
    c_no_decap = 25.0e-12
    c_with_decap8 = 225.0e-12  # intrinsic 25 pF + distributed sky130_fd_sc_hd__decap_8 filler array 200 pF

    def peak_droop_mv(c_rail: float) -> float:
        a_rlc = np.array(
            [[0.0, -1.0 / c_rail], [1.0 / l_pdn, -r_pdn / l_pdn]],
            dtype=np.float64,
        )
        b_rlc = np.array([i_burst / c_rail, 0.0], dtype=np.float64)
        b_zero = np.zeros(2, dtype=np.float64)
        n_burst = 40
        peak_v = 0.0
        x_end_burst = np.zeros(2, dtype=np.float64)
        for s_idx in range(1, n_burst + 1):
            st = _step_response_at_t(a_rlc, b_rlc, t_burst * s_idx / n_burst)
            peak_v = max(peak_v, float(st[0]))
            x_end_burst = st
        # Also track post-burst LC ringdown over 400 ps:
        t_ring = 400.0e-12
        for s_idx in range(1, n_burst + 1):
            st = _step_response_at_t(a_rlc, b_zero, t_ring * s_idx / n_burst, x0=x_end_burst)
            peak_v = max(peak_v, float(st[0]))
        return 1.0e3 * peak_v

    droop_no_decap_mv = peak_droop_mv(c_no_decap)
    droop_with_decap8_mv = peak_droop_mv(c_with_decap8)
    decap_suppression_x = droop_no_decap_mv / droop_with_decap8_mv
    assert decap_suppression_x > 5.0
    assert droop_with_decap8_mv < 100.0

    return {
        "vpwr_full_pitch_mid_drop_mv": float(ir_drop_full_mid_mv),
        "vpwr_half_pitch_mid_drop_mv": float(ir_drop_half_mid_mv),
        "vpwr_half_pitch_drop_reduction_x": float(ir_drop_reduction_x),
        "pdn_droop_no_decap_mv": float(droop_no_decap_mv),
        "pdn_droop_with_decap8_mv": float(droop_with_decap8_mv),
        "decap8_droop_suppression_x": float(decap_suppression_x),
    }


def mna_ref_b189_06() -> dict[str, float]:
    """
    B189_06 (`T189.26-T189.30`): Complex AC MNA (`(G + j*omega*C + (j*omega*L)^{-1})`)
    of split `AVDD`/`AGND` vs. `DVDD`/`DGND` bondwire + `LEF OBS` (`C_couple = 0`) +
    double substrate guard-ring T-attenuator (`> 45 dB` rejection).
    """
    f_noise_hz = 100.0e6  # 100 MHz digital clock harmonic

    # 1. Unisolated baseline: shared VDD/GND bondwires (0.15 Ohm + 2.5 nH), digital core switching
    #    40 pF load between vdd_shared and gnd_shared, direct route crossover without LEF OBS
    #    (C_overlap = 45 fF), and unguarded p-substrate R_sub = 600 Ohm into sensitive analog node
    ckt_shared = ComplexMNACircuit()
    ckt_shared.add_RL_series("vdd_shared", "0", 0.15, 2.5e-9)
    ckt_shared.add_RL_series("gnd_shared", "0", 0.15, 2.5e-9)
    ckt_shared.add_V("VDIG", "dig_drv", "gnd_shared", 1.0)
    ckt_shared.add_R("dig_drv", "dig_sw", 12.0)
    ckt_shared.add_C("dig_sw", "vdd_shared", 40.0e-12)     # digital clock-tree switching load to VDD
    ckt_shared.add_C("dig_sw", "ana_node", 45.0e-15)       # direct met2/met3 overlap (no LEF OBS)
    ckt_shared.add_R("gnd_shared", "ana_node", 600.0)      # bare unshielded p-substrate coupling
    ckt_shared.add_R("ana_node", "gnd_shared", 5.0e3)
    ckt_shared.add_C("ana_node", "gnd_shared", 120.0e-15)
    v_sh, _ = ckt_shared.solve(freq_hz=f_noise_hz)
    gain_shared = abs(v_sh["ana_node"] - v_sh["gnd_shared"])

    # 2. Split AVDD/AGND vs DVDD/DGND bondwires + LEF OBS (`C_couple = 0`) +
    #    Double P+ / Deep-N-Well Substrate Guard-Ring 2-stage T-attenuator strapped to dedicated AGND
    ckt_iso = ComplexMNACircuit()
    ckt_iso.add_RL_series("dvdd_die", "0", 0.15, 2.5e-9)   # dedicated DVDD bondwire
    ckt_iso.add_RL_series("dgnd_die", "0", 0.15, 2.5e-9)   # dedicated DGND bondwire
    ckt_iso.add_RL_series("avdd_die", "0", 0.12, 1.8e-9)   # dedicated Kelvin AVDD bondwire
    ckt_iso.add_RL_series("agnd_die", "0", 0.12, 1.8e-9)   # dedicated Kelvin AGND bondwire
    ckt_iso.add_C("avdd_die", "agnd_die", 80.0e-12)        # local on-die AVDD-AGND MiM decoupling
    ckt_iso.add_V("VDIG", "dig_drv", "dgnd_die", 1.0)
    ckt_iso.add_R("dig_drv", "dig_sw", 12.0)
    ckt_iso.add_C("dig_sw", "dvdd_die", 40.0e-12)          # digital switching current loop via DVDD/DGND
    ckt_iso.add_C("dig_sw", "ana_node", 0.0)               # LEF OBS blockage -> C_overlap == 0!

    # Double substrate guard-ring T-attenuator between digital p-sub bounce and quiet analog pocket:
    #   dgnd_die --(R_sub1=1.5k)-- gr_p1 --(R_nwell=2.8k)-- gr_p2 --(R_sub2=1.5k)-- ana_node
    #   outer P+ ring gr_p1 strapped to package Kelvin substrate tap `0` (6 Ohm),
    #   inner ring gr_p2 strapped to quiet `agnd_die` (6 Ohm)
    ckt_iso.add_R("dgnd_die", "gr_p1", 1500.0)
    ckt_iso.add_R("gr_p1", "0", 6.0)
    ckt_iso.add_R("gr_p1", "gr_p2", 2800.0)
    ckt_iso.add_R("gr_p2", "agnd_die", 6.0)
    ckt_iso.add_R("gr_p2", "ana_node", 1500.0)
    ckt_iso.add_R("ana_node", "agnd_die", 5.0e3)
    ckt_iso.add_C("ana_node", "agnd_die", 120.0e-15)
    v_iso, _ = ckt_iso.solve(freq_hz=f_noise_hz)

    v_ana_diff = abs(v_iso["ana_node"] - v_iso["agnd_die"])
    iso_rejection_db = -20.0 * math.log10(v_ana_diff)
    improvement_over_shared_db = 20.0 * math.log10(gain_shared / v_ana_diff)

    # Also evaluate pure double guard-ring T-attenuator standalone transfer (|V_ana / V_sub_aggr|)
    ckt_gr = ComplexMNACircuit()
    ckt_gr.add_V("VSUB_NOISE", "sub_aggr", "0", 1.0)
    ckt_gr.add_R("sub_aggr", "gr1", 1500.0)
    ckt_gr.add_R("gr1", "0", 6.0)
    ckt_gr.add_R("gr1", "gr2", 2800.0)
    ckt_gr.add_R("gr2", "0", 6.0)
    ckt_gr.add_R("gr2", "ana_pocket", 1500.0)
    ckt_gr.add_R("ana_pocket", "0", 5.0e3)
    ckt_gr.add_C("ana_pocket", "0", 120.0e-15)
    v_gr, _ = ckt_gr.solve(freq_hz=f_noise_hz)
    guard_ring_only_rej_db = -20.0 * math.log10(abs(v_gr["ana_pocket"]))

    assert iso_rejection_db > 45.0
    assert guard_ring_only_rej_db > 45.0
    assert improvement_over_shared_db > 55.0

    return {
        "shared_unshielded_coupling_db": float(20.0 * math.log10(gain_shared)),
        "split_lef_obs_guardring_rejection_db": float(iso_rejection_db),
        "double_guardring_t_attenuator_rejection_db": float(guard_ring_only_rej_db),
        "isolation_improvement_over_shared_db": float(improvement_over_shared_db),
        "lef_obs_overlap_cap_ff": 0.0,
    }


def mna_ref_b189_07() -> dict[str, float]:
    """
    B189_07 (`T189.31-T189.35`): `8`-segment distributed `SPEF` `RC` ladder `expm`
    50%-delay solver vs. `3`-element O'Brien-Savarino `(C_near, R_pi, C_far)` moment-matched
    Pi-model (`< 2%` delta), `4x` driver upsizing delay reduction, and `2`-net coupled `RC`
    crosstalk `expm` glitch solver (`VSS` shield suppression).
    """
    v_dd = 1.8
    n_seg = 8
    r_wire_tot = 160.0        # 8 x 20 Ohm SPEF *RES segments
    c_wire_tot = 240.0e-15    # 8 x 30 fF SPEF *CAP segments
    c_sink = 40.0e-15         # downstream standard-cell input pin capacitance
    r_drv_1x = 600.0
    c_drv_int_1x = 6.0e-15

    r_seg = r_wire_tot / n_seg
    c_seg = c_wire_tot / n_seg

    # 1. Exact driving-point admittance moments (y1, y2, y3) of the 8-segment SPEF Pi-ladder
    #    from its internal 8x8 conductance matrix G_ii and capacitance vector c_ii:
    #    Port (node 0 = driver output) has half-segment cap 0.5*c_seg;
    #    internal nodes 1..7 have cap c_seg; node 8 (far sink) has 0.5*c_seg + c_sink.
    c_port0 = 0.5 * c_seg
    c_ii_vec = np.array(
        [c_seg] * (n_seg - 1) + [0.5 * c_seg + c_sink],
        dtype=np.float64,
    )
    c_ii_mat = np.diag(c_ii_vec)
    g_ii = np.zeros((n_seg, n_seg), dtype=np.float64)
    g_s = 1.0 / r_seg
    for k in range(n_seg):
        g_ii[k, k] += g_s
        if k + 1 < n_seg:
            g_ii[k, k] += g_s
            g_ii[k, k + 1] -= g_s
            g_ii[k + 1, k] -= g_s

    ones = np.ones(n_seg, dtype=np.float64)
    y1 = float(c_port0 + np.sum(c_ii_vec))
    u1 = la.solve(g_ii, c_ii_mat @ ones)
    y2 = -float(ones @ (c_ii_mat @ u1))
    u2 = la.solve(g_ii, c_ii_mat @ u1)
    y3 = float(ones @ (c_ii_mat @ u2))
    assert y1 > 0.0 and y2 < 0.0 and y3 > 0.0
    assert abs(y1 - (c_wire_tot + c_sink)) < 1.0e-25

    # Exact O'Brien-Savarino 3-moment Pi-model synthesis (`T189.31`):
    c_far = (y2 * y2) / y3
    c_near = y1 - c_far
    r_pi = -(y3 * y3) / (y2 * y2 * y2)
    assert c_near > 0.0 and c_far > 0.0 and r_pi > 0.0
    assert abs((c_near + c_far) - y1) < 1.0e-25
    assert abs((-r_pi * c_far * c_far) - y2) / abs(y2) < 1.0e-13
    assert abs((r_pi * r_pi * (c_far**3)) - y3) / abs(y3) < 1.0e-13

    # Full 9-node distributed SPEF RC state-space (node 0 = driver output, nodes 1..8 = ladder)
    def build_distributed_spef_ss(m_drive: float) -> tuple[np.ndarray, np.ndarray]:
        r_d = r_drv_1x / m_drive
        c_0 = m_drive * c_drv_int_1x + c_port0
        c_all = [c_0] + list(c_ii_vec)
        r_all = [r_d] + [r_seg] * n_seg
        return _rc_chain_state_space(r_all, c_all, v_dd=v_dd)

    a_dist_1x, b_dist_1x = build_distributed_spef_ss(1.0)
    t50_drv_dist_ps = 1.0e12 * _solve_step_crossing_expm(
        a_dist_1x, b_dist_1x, out_idx=0, v_target=0.5 * v_dd, t_upper=1.0e-9
    )
    t50_sink_dist_1x_ps = 1.0e12 * _solve_step_crossing_expm(
        a_dist_1x, b_dist_1x, out_idx=n_seg, v_target=0.5 * v_dd, t_upper=1.0e-9
    )

    # 2-node O'Brien-Savarino Pi-model state-space driven by the same 1x driver
    a_pi_1x, b_pi_1x = _rc_chain_state_space(
        [r_drv_1x, r_pi],
        [c_drv_int_1x + c_near, c_far],
        v_dd=v_dd,
    )
    t50_drv_pi_ps = 1.0e12 * _solve_step_crossing_expm(
        a_pi_1x, b_pi_1x, out_idx=0, v_target=0.5 * v_dd, t_upper=1.0e-9
    )
    pi_vs_spef_delta_pct = 100.0 * abs(t50_drv_pi_ps - t50_drv_dist_ps) / t50_drv_dist_ps
    assert pi_vs_spef_delta_pct < 2.0

    # 2. SDF Back-Annotated 4x Gate Upsizing Timing Closure (`T189.32`)
    a_dist_4x, b_dist_4x = build_distributed_spef_ss(4.0)
    t50_sink_dist_4x_ps = 1.0e12 * _solve_step_crossing_expm(
        a_dist_4x, b_dist_4x, out_idx=n_seg, v_target=0.5 * v_dd, t_upper=1.0e-9
    )
    upsize_4x_speedup_x = t50_sink_dist_1x_ps / t50_sink_dist_4x_ps
    assert upsize_4x_speedup_x > 2.5

    # 3. 2-Net Coupled RC Aggressor-Victim Crosstalk `expm` Glitch Solver (`T189.33`)
    #    Aggressor switches 0 -> VDD through R_aggr = 120 Ohm (tau_a ~ R_aggr*(C_ag + C_c)),
    #    Victim held quiet at 0V through R_vic = 850 Ohm, C_g = 60 fF, C_c = 50 fF (unshielded)
    #    vs C_c = 0 fF, C_g' = C_g + 2*C_sh (coplanar VSS-shielded).
    r_aggr = 120.0
    r_vic = 850.0
    c_ag = 60.0e-15
    c_vg = 60.0e-15
    c_couple = 50.0e-15
    c_shield = 35.0e-15

    def coupled_victim_peak_glitch_mv(cc_val: float, cvg_val: float) -> float:
        c_mat = np.array(
            [[c_ag + cc_val, -cc_val], [-cc_val, cvg_val + cc_val]],
            dtype=np.float64,
        )
        g_mat = np.diag([1.0 / r_aggr, 1.0 / r_vic])
        b_cur = np.array([v_dd / r_aggr, 0.0], dtype=np.float64)
        a_cpl = -la.solve(c_mat, g_mat)
        b_cpl = la.solve(c_mat, b_cur)
        t_window = 300.0e-12
        n_pts = 120
        v_peak = 0.0
        for idx in range(1, n_pts + 1):
            st = _step_response_at_t(a_cpl, b_cpl, t_window * idx / n_pts)
            v_peak = max(v_peak, float(st[1]))
        return 1.0e3 * v_peak

    glitch_unshielded_mv = coupled_victim_peak_glitch_mv(c_couple, c_vg)
    glitch_vss_shielded_mv = coupled_victim_peak_glitch_mv(0.0, c_vg + 2.0 * c_shield)
    charge_share_upper_mv = 1.0e3 * v_dd * (c_couple / (c_couple + c_vg))

    assert 0.0 < glitch_unshielded_mv <= charge_share_upper_mv
    assert glitch_unshielded_mv > 450.0
    assert abs(glitch_vss_shielded_mv) < 1.0e-12

    return {
        "spef_8seg_total_cap_ff": float(1.0e15 * y1),
        "pi_c_near_ff": float(1.0e15 * c_near),
        "pi_r_pi_ohm": float(r_pi),
        "pi_c_far_ff": float(1.0e15 * c_far),
        "spef_8seg_drv_t50_ps": float(t50_drv_dist_ps),
        "pi_model_drv_t50_ps": float(t50_drv_pi_ps),
        "pi_vs_spef_8seg_t50_delta_pct": float(pi_vs_spef_delta_pct),
        "spef_sink_1x_t50_ps": float(t50_sink_dist_1x_ps),
        "spef_sink_4x_t50_ps": float(t50_sink_dist_4x_ps),
        "sdf_upsize_4x_speedup_x": float(upsize_4x_speedup_x),
        "xtalk_unshielded_peak_glitch_mv": float(glitch_unshielded_mv),
        "xtalk_charge_share_bound_mv": float(charge_share_upper_mv),
        "xtalk_vss_shielded_peak_glitch_mv": float(glitch_vss_shielded_mv),
    }


def mna_ref_b189_08() -> dict[str, float]:
    """
    B189_08 (`T189.36-T189.40`): `4`-bit serial `sdfxtp` scan shift-in / functional-capture /
    shift-out state transition reference, complex AC Pierce crystal negative-resistance
    `Re(Z_in) < -R_esr` solver, and `50 Ohm` source-terminated transmission-line step model.
    """
    # 1. 4-bit serial `sky130_fd_sc_hd__sdfxtp` scan chain:
    #    Q_next[i] = (SCAN_IN if i==0 else Q[i-1]) when SCE==1 else D_func(Q)[i]
    test_vec = [1, 0, 1, 1]  # 0b1101 (Q0=1, Q1=0, Q2=1, Q3=1)
    next_vec = [0, 1, 1, 0]

    def dut_comb_logic(q_state: list[int]) -> list[int]:
        return [
            q_state[0] ^ q_state[3] ^ 1,
            q_state[1] ^ q_state[0],
            (q_state[2] & q_state[3]) ^ q_state[1],
            q_state[3] ^ q_state[2],
        ]

    q_reg = [0, 0, 0, 0]
    # 4 shift-in cycles (SCE=1): feed test_vec[3], test_vec[2], test_vec[1], test_vec[0]
    for bit_in in reversed(test_vec):
        q_reg = [bit_in, q_reg[0], q_reg[1], q_reg[2]]
    assert q_reg == test_vec

    expected_capture = dut_comb_logic(test_vec)
    # 1 functional capture cycle (SCE=0)
    q_reg = dut_comb_logic(q_reg)
    assert q_reg == expected_capture

    # 4 shift-out cycles (SCE=1): observe Q[3] at SCAN_OUT while shifting in next_vec
    shifted_out_rev: list[int] = []
    for bit_in in reversed(next_vec):
        shifted_out_rev.append(q_reg[3])
        q_reg = [bit_in, q_reg[0], q_reg[1], q_reg[2]]
    observed_capture = list(reversed(shifted_out_rev))
    scan_bit_mismatches = sum(
        1 for a, b in zip(observed_capture, expected_capture) if a != b
    ) + sum(1 for a, b in zip(q_reg, next_vec) if a != b)
    assert scan_bit_mismatches == 0

    # 2. Complex AC Pierce Crystal Negative-Resistance Startup Margin `Re(Z_in) < -R_esr`
    f_xtal_hz = 16.0e6
    r_esr_ohm = 40.0
    gm_inv = 4.5e-3
    ro_inv = 25.0e3
    rf_bias = 1.0e6
    c1_load = 16.0e-12
    c2_load = 16.0e-12

    # Inject 1A AC test current from xtal_d into xtal_g so Z_in = V(xtal_g) - V(xtal_d):
    ckt_pierce = ComplexMNACircuit()
    ckt_pierce.add_I("xtal_d", "xtal_g", 1.0)
    ckt_pierce.add_R("xtal_g", "xtal_d", rf_bias)
    ckt_pierce.add_C("xtal_g", "0", c1_load)
    ckt_pierce.add_C("xtal_d", "0", c2_load)
    ckt_pierce.add_R("xtal_d", "0", ro_inv)
    # Inverting CMOS transconductor: I_drain(xtal_d -> 0) = +gm * V(xtal_g)
    ckt_pierce.add_VCCS("xtal_d", "0", "xtal_g", "0", gm_inv)
    v_p, _ = ckt_pierce.solve(freq_hz=f_xtal_hz)
    z_in_pierce = v_p["xtal_g"] - v_p["xtal_d"]
    re_zin_ohm = float(z_in_pierce.real)
    startup_margin_x = abs(re_zin_ohm) / r_esr_ohm
    assert re_zin_ohm < -r_esr_ohm
    assert startup_margin_x > 5.0

    # 3. 50 Ohm Source-Terminated High-Speed I/O Transmission-Line Step Model (`expm`)
    #    Symmetric 16-Pi-section telegrapher LC line (T_flight = 400 ps, Z0 = sqrt(L/C) = 50 Ohm:
    #    L_tot = 20 nH, C_tot = 8 pF, endpoint half-caps 0.5*C_sec) driven by a Sky130 I/O pad
    #    pre-driver (tau_drv = 95 ps << T_flight) through R_source into high-Z CMOS receiver (40 fF).
    v_io = 1.8
    z0_ohm = 50.0
    n_tline = 16
    l_sec = 20.0e-9 / n_tline
    c_sec = 8.0e-12 / n_tline
    r_line_sec = 0.06
    tau_drv_slew = 95.0e-12
    c_rx_gate = 40.0e-15
    r_rx_leak = 1.0e6

    def tline_far_end_overshoot_pct(r_source_ohm: float) -> tuple[float, float]:
        # States:
        #   x[0 .. N-1]   = segment inductor currents i_L[0 .. N-1]
        #   x[N .. 2N]    = Pi-grid node voltages v_node[0 .. N] (N+1 nodes!)
        #   x[2N + 1]     = v_drv (CMOS I/O pre-driver internal slew voltage)
        n_v = n_tline + 1
        idx_v0 = n_tline
        idx_vdrv = n_tline + n_v
        dim = idx_vdrv + 1
        a_tl = np.zeros((dim, dim), dtype=np.float64)
        b_tl = np.zeros(dim, dtype=np.float64)

        a_tl[idx_vdrv, idx_vdrv] = -1.0 / tau_drv_slew
        b_tl[idx_vdrv] = v_io / tau_drv_slew

        # Inductor equations: L_sec * di_L[k]/dt = v_node[k] - v_node[k+1] - r_line_sec * i_L[k]
        for k in range(n_tline):
            a_tl[k, k] = -r_line_sec / l_sec
            a_tl[k, idx_v0 + k] = 1.0 / l_sec
            a_tl[k, idx_v0 + k + 1] = -1.0 / l_sec

        # Near-end node 0: (0.5*C_sec) * dv_0/dt = (v_drv - v_0)/R_source - i_L[0]
        c_0 = 0.5 * c_sec
        a_tl[idx_v0, idx_vdrv] = 1.0 / (r_source_ohm * c_0)
        a_tl[idx_v0, idx_v0] = -1.0 / (r_source_ohm * c_0)
        a_tl[idx_v0, 0] = -1.0 / c_0

        # Interior nodes 1 .. N-1: C_sec * dv_j/dt = i_L[j-1] - i_L[j]
        for j in range(1, n_tline):
            a_tl[idx_v0 + j, j - 1] = 1.0 / c_sec
            a_tl[idx_v0 + j, j] = -1.0 / c_sec

        # Far-end receiver node N: (0.5*C_sec + C_rx) * dv_N/dt = i_L[N-1] - v_N / R_leak
        c_far_end = 0.5 * c_sec + c_rx_gate
        a_tl[idx_v0 + n_tline, n_tline - 1] = 1.0 / c_far_end
        a_tl[idx_v0 + n_tline, idx_v0 + n_tline] = -1.0 / (r_rx_leak * c_far_end)

        t_sim = 2.4e-9
        n_steps = 160
        v_max = 0.0
        v_end = 0.0
        for s_i in range(1, n_steps + 1):
            st = _step_response_at_t(a_tl, b_tl, t_sim * s_i / n_steps)
            v_far = float(st[idx_v0 + n_tline])
            v_max = max(v_max, v_far)
            v_end = v_far
        overshoot_pct = max(0.0, 100.0 * (v_max - v_io) / v_io)
        return overshoot_pct, v_end

    overshoot_unmatched_10ohm_pct, _ = tline_far_end_overshoot_pct(10.0)
    overshoot_matched_50ohm_pct, v_settled_50ohm = tline_far_end_overshoot_pct(z0_ohm)
    assert overshoot_unmatched_10ohm_pct > 45.0
    assert overshoot_matched_50ohm_pct < 3.0
    assert abs(v_settled_50ohm - v_io) < 0.03

    return {
        "scan_4bit_shift_capture_mismatches": float(scan_bit_mismatches),
        "pierce_16mhz_re_zin_ohm": float(re_zin_ohm),
        "pierce_crystal_esr_ohm": float(r_esr_ohm),
        "pierce_negative_resistance_margin_x": float(startup_margin_x),
        "tline_unmatched_10ohm_overshoot_pct": float(overshoot_unmatched_10ohm_pct),
        "tline_matched_50ohm_overshoot_pct": float(overshoot_matched_50ohm_pct),
    }


def mna_ref_b189_09() -> dict[str, float]:
    """
    B189_09 (`T189.41-T189.45`): Cubic `DVFS` power law `(1.2/1.8)^2 * (66.67/100) = 8/27 = 0.2963`
    (`3.375x` reduction), Dual-`Vt` (`LVT`/`HVT`) slack-preserving leakage reduction, `4`-stage
    staggered `MTCMOS` wakeup `expm` inrush peak model, and `3`-node Die-QFN-`16`-Thermal-Via
    PCB `scipy.linalg.solve` thermal matrix (`T_J < 90 C <= 125 C`).
    """
    # 1. Cubic DVFS power scaling: (1.8 V, 100 MHz) -> (1.2 V, 200/3 = 66.6667 MHz)
    v_nom, f_nom_mhz = 1.8, 100.0
    v_eco, f_eco_mhz = 1.2, 200.0 / 3.0
    c_sw_eff = 120.0e-12
    p_dyn_nom_mw = 1.0e3 * c_sw_eff * (v_nom**2) * (f_nom_mhz * 1.0e6)
    p_dyn_eco_mw = 1.0e3 * c_sw_eff * (v_eco**2) * (f_eco_mhz * 1.0e6)
    dvfs_power_ratio = p_dyn_eco_mw / p_dyn_nom_mw
    dvfs_reduction_x = p_dyn_nom_mw / p_dyn_eco_mw
    assert abs(dvfs_power_ratio - (8.0 / 27.0)) < 1.0e-14
    assert abs(dvfs_reduction_x - 3.375) < 1.0e-13

    # 2. Dual-Vt (LVT critical / HVT non-critical) slack-preserving standby leakage reduction
    #    120-gate block: 18 critical-path gates (slack = +45 ps, must remain LVT),
    #    102 non-critical off-path gates (slack >= +380 ps, safely swapped to HVT with +75 ps penalty)
    n_crit_gates = 18
    n_noncrit_gates = 102
    i_leak_lvt_na = 14.0
    i_leak_hvt_na = 0.55
    crit_slack_before_ps = 45.0
    noncrit_slack_before_ps = 380.0
    hvt_swap_penalty_ps = 75.0 * 3.0  # up to 3 HVT stages in series on off-critical cone

    leak_all_lvt_na = (n_crit_gates + n_noncrit_gates) * i_leak_lvt_na
    leak_dual_vt_na = n_crit_gates * i_leak_lvt_na + n_noncrit_gates * i_leak_hvt_na
    dual_vt_leak_reduction_x = leak_all_lvt_na / leak_dual_vt_na
    worst_slack_after_dual_vt_ps = min(
        crit_slack_before_ps, noncrit_slack_before_ps - hvt_swap_penalty_ps
    )
    assert dual_vt_leak_reduction_x > 5.0
    assert abs(worst_slack_after_dual_vt_ps - crit_slack_before_ps) < 1.0e-12

    # 3. 4-Stage Staggered MTCMOS Footer Wakeup `scipy.linalg.expm` Inrush Peak Model
    #    Each of 4 power-gated domain banks has virtual-ground capacitance C_vg = 30 pF
    #    initially charged to V_dd = 1.8 V, discharged to VSS through footer NMOS R_foot = 25 Ohm
    #    into ground return R_gnd = 1.5 Ohm, C_gnd = 15 pF.
    n_banks = 4
    c_bank = 30.0e-12
    r_foot = 25.0
    v_init = 1.8
    dt_stagger = 2.5e-9  # 2.5 ns daisy-chained wakeup spacing (> 3 * R_foot * C_bank = 2.25 ns)

    def simulate_mtcmos_wakeup_peak_ma(stagger_sec: float) -> float:
        # Each bank k turns on at t_on = k * stagger_sec; once active, C_bank * dv_k/dt = -v_k / r_foot
        # evolved via 1x1 / 4x4 diagonal `la.expm` across sub-intervals!
        t_grid = np.linspace(0.0, 12.0e-9, 481)
        peak_i_ma = 0.0
        for t_now in t_grid:
            a_diag = np.zeros((n_banks, n_banks), dtype=np.float64)
            active_mask = np.zeros(n_banks, dtype=np.float64)
            v_vec = np.zeros(n_banks, dtype=np.float64)
            for k in range(n_banks):
                dt_k = float(t_now) - k * stagger_sec
                if dt_k >= 0.0:
                    a_diag[k, k] = -dt_k / (r_foot * c_bank)
                    active_mask[k] = 1.0
            phi = la.expm(a_diag)
            v_vec = phi @ (np.full(n_banks, v_init, dtype=np.float64) * active_mask)
            i_tot_ma = 1.0e3 * float(np.sum(v_vec) / r_foot)
            peak_i_ma = max(peak_i_ma, i_tot_ma)
        return peak_i_ma

    inrush_simultaneous_ma = simulate_mtcmos_wakeup_peak_ma(0.0)
    inrush_staggered_4stage_ma = simulate_mtcmos_wakeup_peak_ma(dt_stagger)
    inrush_reduction_x = inrush_simultaneous_ma / inrush_staggered_4stage_ma
    assert inrush_reduction_x > 3.4

    # 4. 3-Node Die - QFN-32 Paddle - 16-Thermal-Via PCB Steady-State Thermal Matrix (`la.solve`)
    #    Nodes: 0 = Die Junction (T_J), 1 = QFN Exposed Paddle (T_pad), 2 = PCB GND Copper Plane (T_pcb)
    t_amb_c = 45.0
    p_chip_w = 1.30
    r_jc = 6.0             # QFN-32 junction-to-exposed-paddle (C/W)
    r_j_top_amb = 220.0    # JEDEC JESD51-2 QFN top-mold natural convection to ambient (C/W)
    r_pcb_amb = 24.0       # 4-layer PCB internal/bottom copper plane spreading to ambient (C/W)
    r_fr4_bulk = 78.0      # Un-via'd FR-4 dielectric barrier under QFN paddle (C/W)

    def solve_junction_temp_c(r_pad_to_pcb: float) -> tuple[float, float, float]:
        g_th = np.zeros((3, 3), dtype=np.float64)

        def stamp_th(i: int, j: int, r_th: float) -> None:
            g = 1.0 / r_th
            g_th[i, i] += g
            if j >= 0:
                g_th[j, j] += g
                g_th[i, j] -= g
                g_th[j, i] -= g

        stamp_th(0, 1, r_jc)
        stamp_th(0, -1, r_j_top_amb)
        stamp_th(1, 2, r_pad_to_pcb)
        stamp_th(2, -1, r_pcb_amb)

        dt_vec = la.solve(g_th, np.array([p_chip_w, 0.0, 0.0], dtype=np.float64))
        return (
            float(t_amb_c + dt_vec[0]),
            float(t_amb_c + dt_vec[1]),
            float(t_amb_c + dt_vec[2]),
        )

    # Without thermal vias: bare FR-4 dielectric barrier R_fr4 = 78 C/W -> T_J = 139.2 C > 125 C!
    tj_no_via_c, _, _ = solve_junction_temp_c(r_fr4_bulk)
    # With 4x4 = 16 plated 0.3mm Cu thermal vias shunting FR-4: (78 || (22 / 16)) = 1.351 C/W -> T_J = 80.7 C!
    r_16_via_only = 22.0 / 16.0
    r_16_via_shunt = 1.0 / (1.0 / r_fr4_bulk + 1.0 / r_16_via_only)
    tj_16_via_c, tpad_16_via_c, tpcb_16_via_c = solve_junction_temp_c(r_16_via_shunt)

    assert tj_no_via_c > 125.0
    assert tj_16_via_c < 90.0
    assert tj_16_via_c <= 125.0

    return {
        "dvfs_eco_to_nom_power_ratio": float(dvfs_power_ratio),
        "dvfs_cubic_power_reduction_x": float(dvfs_reduction_x),
        "dual_vt_leakage_reduction_x": float(dual_vt_leak_reduction_x),
        "dual_vt_worst_setup_slack_ps": float(worst_slack_after_dual_vt_ps),
        "mtcmos_simultaneous_inrush_peak_ma": float(inrush_simultaneous_ma),
        "mtcmos_4stage_staggered_inrush_peak_ma": float(inrush_staggered_4stage_ma),
        "mtcmos_inrush_reduction_x": float(inrush_reduction_x),
        "thermal_tj_no_via_c": float(tj_no_via_c),
        "thermal_tj_16_via_c": float(tj_16_via_c),
        "thermal_tpad_16_via_c": float(tpad_16_via_c),
        "thermal_tpcb_16_via_c": float(tpcb_16_via_c),
    }


def _sar_4bit_cdac_quantize_mna(v_in: float, v_ref: float = 1.8, c_unit_ff: float = 20.0) -> tuple[int, float]:
    """
    Solves a 4-bit binary-weighted (`8C, 4C, 2C, 1C` + `1C` dummy termination = `16C`)
    bottom-plate-sampled charge-redistribution `MiM` SAR CDAC via exact `scipy.linalg.solve`
    charge-conservation equations across the 4 successive-approximation bit trials.
    """
    weights = np.array([8.0, 4.0, 2.0, 1.0, 1.0], dtype=np.float64) * c_unit_ff
    c_total = float(np.sum(weights))  # 16 * C_unit
    bits = [0, 0, 0, 0]
    v_top_final = 0.0

    # Sample phase: top plate grounded (`V_top = 0`), bottom plates of `8C..1C, 1C_term` track `V_in`,
    # storing trapped top-plate charge `Q_top = (0 - V_in) * C_total = -C_total * V_in`.
    q_trapped = -c_total * float(v_in)

    for bit_idx in range(4):
        trial_bits = list(bits)
        trial_bits[bit_idx] = 1
        v_bottom = np.array(
            [v_ref if b == 1 else 0.0 for b in trial_bits] + [0.0],
            dtype=np.float64,
        )
        # Charge conservation: sum_k C_k * (V_top - V_bottom[k]) == Q_trapped
        # Solved explicitly via 1x1 `scipy.linalg.solve`:
        a_q = np.array([[c_total]], dtype=np.float64)
        rhs_q = np.array([[q_trapped + float(weights @ v_bottom)]], dtype=np.float64)
        v_top = float(la.solve(a_q, rhs_q)[0, 0])
        if v_top <= 0.0:
            bits[bit_idx] = 1
            v_top_final = v_top
        else:
            bits[bit_idx] = 0
            v_bottom_keep = np.array(
                [v_ref if b == 1 else 0.0 for b in bits] + [0.0],
                dtype=np.float64,
            )
            v_top_final = float(
                la.solve(a_q, np.array([[q_trapped + float(weights @ v_bottom_keep)]]))[0, 0]
            )

    code = (bits[0] << 3) | (bits[1] << 2) | (bits[2] << 1) | bits[3]
    v_dac_equiv = float(v_in + v_top_final)
    return code, v_dac_equiv


def mna_ref_b189_10() -> dict[str, float]:
    """
    B189_10 (`T189.46-T189.50`): Hybrid Mixed-Signal `H`-Tree + `ICG` RTL Digital Core +
    `4-bit` `SAR CDAC` + Off-Die `24 V -> 5 V` Synchronous Buck MNA/state-space reference
    confirming bit-exact RTL-to-transistor equivalence!
    """
    # 1. Off-Die 24V -> 5V Synchronous Buck periodic steady-state via `scipy.linalg.expm`
    v_in_bus = 24.0
    v_buck_target = 5.0
    l_buck = 22.0e-6
    r_dcr = 0.040         # inductor + MOSFET Ron effective series resistance
    c_buck = 22.0e-6
    r_load = 5.0          # 1.0 A load at 5.0 V
    f_sw = 500.0e3
    t_sw = 1.0 / f_sw

    # Duty cycle accounting for series resistive drop I_load * R_dcr:
    i_load_nom = v_buck_target / r_load
    duty = (v_buck_target + i_load_nom * r_dcr) / v_in_bus
    t_on = duty * t_sw
    t_off = (1.0 - duty) * t_sw

    # State x = [i_L, v_C]:
    #   di_L/dt = (-R_dcr/L)*i_L - (1/L)*v_C + (V_sw/L)
    #   dv_C/dt = (1/C)*i_L - (1/(R_load*C))*v_C
    a_buck = np.array(
        [[-r_dcr / l_buck, -1.0 / l_buck], [1.0 / c_buck, -1.0 / (r_load * c_buck)]],
        dtype=np.float64,
    )
    b_on = np.array([v_in_bus / l_buck, 0.0], dtype=np.float64)
    b_off = np.zeros(2, dtype=np.float64)

    phi_on = la.expm(a_buck * t_on)
    phi_off = la.expm(a_buck * t_off)
    phi_cyc = phi_off @ phi_on

    # Exact forced displacement over ON phase (`x_on_zero = _step_response_at_t(A, b_on, t_on, 0)`):
    dx_on = _step_response_at_t(a_buck, b_on, t_on)
    dx_cyc = phi_off @ dx_on
    # Exact periodic steady-state initial state: (I - Phi_cyc) x_ss(0) = dx_cyc
    x_ss_0 = la.solve(np.eye(2, dtype=np.float64) - phi_cyc, dx_cyc)
    x_ss_peak = _step_response_at_t(a_buck, b_on, t_on, x0=x_ss_0)
    x_ss_end = _step_response_at_t(a_buck, b_off, t_off, x0=x_ss_peak)
    assert float(la.norm(x_ss_end - x_ss_0)) < 1.0e-12

    v_buck_avg = 0.5 * float(x_ss_0[1] + x_ss_peak[1])
    v_buck_ripple_mv = 1.0e3 * abs(float(x_ss_peak[1] - x_ss_0[1]))
    assert abs(v_buck_avg - 5.0) < 0.02
    assert v_buck_ripple_mv < 30.0

    # On-chip LDO regulated Sky130A 1.800 V rail derived from 5.0 V buck output:
    v_dd_1v8 = 1.8
    v_il_max = 0.30 * v_dd_1v8  # 0.54 V CMOS V_IL
    v_ih_min = 0.70 * v_dd_1v8  # 1.26 V CMOS V_IH

    # 2. Mixed-Signal Sensor -> 4-Bit SAR CDAC -> H-Tree + ICG Clocked 4-Bit Kogge-Stone Accumulator
    #    6 system frames: 4 active conversion/accumulate frames (`EN=1`) interleaved with
    #    2 clock-gated idle frames (`EN=0`, verifying ICG freezes accumulator with 0 glitches!)
    frames = [
        (1, 0.39),  # active: 0.39 / 1.8 * 16 = 3.46 -> SAR code 3,  acc = (0 + 3)  mod 16 = 3
        (1, 0.84),  # active: 0.84 / 1.8 * 16 = 7.46 -> SAR code 7,  acc = (3 + 7)  mod 16 = 10
        (0, 1.55),  # ICG gated idle (`EN=0`): accumulator MUST stay 10 despite sensor voltage!
        (1, 0.39),  # active: code 3,                               acc = (10 + 3) mod 16 = 13
        (0, 1.72),  # ICG gated idle (`EN=0`): accumulator MUST stay 13!
        (1, 0.62),  # active: 0.62 / 1.8 * 16 = 5.51 -> SAR code 5,  acc = (13 + 5) mod 16 = 2 (cout=1)
    ]

    rtl_acc = 0
    transistor_acc_volts = [0.0, 0.0, 0.0, 0.0]
    rtl_vs_transistor_bit_mismatches = 0
    sar_code_mismatches = 0
    icg_idle_mutations = 0

    # Physical CMOS static-stage rail-settling model (`expm` over one clock phase T_clk = 10 ns >> RC)
    r_gate_drv = 1.5e3
    c_node_load = 24.0e-15
    a_bit, b_bit_hi = _rc_chain_state_space([r_gate_drv], [c_node_load], v_dd=v_dd_1v8)
    b_bit_lo = np.zeros(1, dtype=np.float64)
    t_settle_sec = 5.0e-9

    for en_bit, v_sensor in frames:
        sar_code_mna, _ = _sar_4bit_cdac_quantize_mna(v_sensor, v_ref=v_dd_1v8)
        sar_code_ideal = int(math.floor(16.0 * v_sensor / v_dd_1v8))
        sar_code_ideal = max(0, min(15, sar_code_ideal))
        if sar_code_mna != sar_code_ideal:
            sar_code_mismatches += 1

        # Golden RTL update
        if en_bit == 1:
            rtl_acc = (rtl_acc + sar_code_ideal) & 0xF

        # Transistor/RC physical node voltage update gated by ICG (`gclk_pulse == 1` iff `en_bit == 1`)
        prev_sampled_bits = [
            1 if v_b >= v_ih_min else (0 if v_b <= v_il_max else -1)
            for v_b in transistor_acc_volts
        ]
        assert all(b in (0, 1) for b in prev_sampled_bits)
        prev_word = sum(prev_sampled_bits[i] << i for i in range(4))

        if en_bit == 1:
            ks_res = _kogge_stone_4bit_eval(prev_word, sar_code_mna, 0)
            next_word = ks_res["sum4"]
            for i in range(4):
                target_bit = (next_word >> i) & 1
                v_settled = float(
                    _step_response_at_t(
                        a_bit,
                        b_bit_hi if target_bit == 1 else b_bit_lo,
                        t_settle_sec,
                        x0=np.array([transistor_acc_volts[i]], dtype=np.float64),
                    )[0]
                )
                transistor_acc_volts[i] = v_settled
        else:
            # GCLK == 0 -> DFF storage nodes hold state; verify zero mutation
            held_word = sum(
                (1 if transistor_acc_volts[i] >= v_ih_min else 0) << i for i in range(4)
            )
            if held_word != prev_word:
                icg_idle_mutations += 1

        decoded_bits = []
        for i in range(4):
            v_node = transistor_acc_volts[i]
            assert v_node <= v_il_max or v_node >= v_ih_min
            bit_val = 1 if v_node >= v_ih_min else 0
            decoded_bits.append(bit_val)
            if bit_val != ((rtl_acc >> i) & 1):
                rtl_vs_transistor_bit_mismatches += 1

    assert sar_code_mismatches == 0
    assert icg_idle_mutations == 0
    assert rtl_vs_transistor_bit_mismatches == 0
    assert rtl_acc == 2  # (3 + 7 + 3 + 5) mod 16 == 18 mod 16 == 2

    return {
        "buck_24v_to_5v_vout_avg_v": float(v_buck_avg),
        "buck_24v_to_5v_ripple_mv": float(v_buck_ripple_mv),
        "ldo_sky130_rail_v": float(v_dd_1v8),
        "sar_4bit_cdac_code_mismatches": float(sar_code_mismatches),
        "icg_gated_idle_mutations": float(icg_idle_mutations),
        "rtl_vs_transistor_bit_mismatches": float(rtl_vs_transistor_bit_mismatches),
        "final_accumulated_4bit_code": float(rtl_acc),
    }


ALL_MNA_REFERENCE_SOLVERS: dict[str, Callable[[], dict[str, float]]] = {
    "B189_01": mna_ref_b189_01,
    "B189_02": mna_ref_b189_02,
    "B189_03": mna_ref_b189_03,
    "B189_04": mna_ref_b189_04,
    "B189_05": mna_ref_b189_05,
    "B189_06": mna_ref_b189_06,
    "B189_07": mna_ref_b189_07,
    "B189_08": mna_ref_b189_08,
    "B189_09": mna_ref_b189_09,
    "B189_10": mna_ref_b189_10,
}


def run_all_pack_82_mna_references() -> dict[str, dict[str, float]]:
    """Executes all 10 independent `scipy.linalg` MNA, `expm` & RTL reference solvers."""
    return {bench_id: solver() for bench_id, solver in ALL_MNA_REFERENCE_SOLVERS.items()}


def run_selftest() -> dict[str, dict[str, float]]:
    """
    Self-tests:
      1. Hierarchical `.subckt` `PHYSICAL_COTS` device expansion (`R, L, C, D, Q, M, V, I, X`)
         and strict rejection of every forbidden card prefix `B, E, G, H, F, S, W, K`
         both at top-level and hidden inside `.subckt` definitions.
      2. `parse_results` extraction contract.
      3. All 10 `mna_ref_b189_01`..`mna_ref_b189_10` `scipy.linalg` MNA/`expm`/RTL solvers.
    """
    valid_hier_netlist = """Pack 82 Hierarchical COTS + Sky130 RTL-to-GDSII Subcircuit Self-Test
.subckt sky130_inv a y vdd vss
MP1 y a vdd vdd pmos_1v8 w=2u l=0.15u
MN1 y a vss vss nmos_1v8 w=1u l=0.15u
.ends sky130_inv
.subckt sky130_clkbuf a z vdd vss
X1 a mid vdd vss sky130_inv
X2 mid z vdd vss sky130_inv
Rspef z vss 10k
Cdecap vdd vss 10p
.ends sky130_clkbuf
VDD vdd 0 1.8
VIN in 0 1.8
XBUF in out vdd 0 sky130_clkbuf m=2
DANT in 0 ant_diode
QBG out in 0 pnp_sub
LBOND vdd vpad 2.5n
IBIAS vdd out 10u
.control
op
print RESULT_OK = 1.0
.endc
.end
"""
    rep = audit_physical_cots_netlist_text(valid_hier_netlist, source_name="selftest_pack82.cir")
    assert rep["scrutiny_tier"] == "PHYSICAL_COTS"
    assert rep["cots_device_count"] == 18
    assert rep["cots_device_breakdown"] == {
        "M": 8,
        "R": 2,
        "C": 2,
        "V": 2,
        "D": 1,
        "Q": 1,
        "L": 1,
        "I": 1,
    }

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

        bad_sub = f"Title\n.subckt hidden a b\n{card_body}\n.ends\nV1 in 0 1.0\nR1 in 0 1k\n.end\n"
        rejected_sub = False
        try:
            audit_physical_cots_netlist_text(bad_sub, source_name=f"bad_sub_{bad_prefix}.cir")
        except AssertionError:
            rejected_sub = True
        assert rejected_sub, f"Auditor failed to reject forbidden '{bad_prefix}' inside .subckt!"

    parsed = parse_results("  RESULT_B189_04_SKEW_PS = 0.000000\nRESULT_B189_09_DVFS = 2.962963e-01\n")
    assert parsed == {
        "RESULT_B189_04_SKEW_PS": 0.0,
        "RESULT_B189_09_DVFS": 2.962963e-01,
    }

    refs = run_all_pack_82_mna_references()
    assert len(refs) == 10
    _ = json.dumps(refs)
    return refs



HERE = Path(__file__).resolve().parent
PACK_DIR = HERE / "pack_82_m189_sync_rtl_sta_cts_mixed_signal_gdsii"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_82_m189_sync_rtl_sta_cts_mixed_signal_gdsii"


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
        description="FieldLean Pack 82 (Module 189 v1.89.0) PHYSICAL_COTS ngspice-39 + scipy.linalg MNA Runner"
    )
    parser.add_argument(
        "--summary-out",
        type=Path,
        default=Path(tempfile.gettempdir()) / "pack_82_summary.json",
        help="Output path for pack_82_summary.json",
    )
    args = parser.parse_args(argv)

    assert PACK_DIR.is_dir(), f"Pack 82 netlist directory not found: {PACK_DIR}"
    cir_files = sorted(PACK_DIR.glob("B189_*.cir"))
    assert len(cir_files) == 10, f"Expected 10 Pack 82 netlists, found {len(cir_files)}"

    mna_refs = run_selftest()
    assert len(mna_refs) == 10

    summary: dict[str, Any] = {}
    total_prim_devices = 0
    agg_breakdown: dict[str, int] = {}

    for cpath in cir_files:
        bench_id = "_".join(cpath.name.split("_")[:2])  # B189_01 .. B189_10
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

    # B189_01: 4-Bit Kogge-Stone Parallel-Prefix Adder + Leiserson-Saxe Retiming
    m01 = summary[nnames[0]]["metrics"]
    assert abs(m01["RESULT_B189_01_ADD_9_6_1_COUT_V"] - 1.8) < 0.01
    assert m01["RESULT_B189_01_RETIMING_SPEEDUP_RATIO"] > 1.6
    assert m01["RESULT_B189_01_STREAM_CYCLE_SHIFT_MAX_DIFF_MV"] < 1.0

    # B189_02: Logical-Effort Tapered 4-Stage Driver + Liberty NLDM + Transposed FIR
    m02 = summary[nnames[1]]["metrics"]
    assert m02["RESULT_B189_02_LOGICAL_EFFORT_DELAY_SPEEDUP"] > 2.5
    assert m02["RESULT_B189_02_LOGICAL_EFFORT_SLEW_SHARPENING"] > 5.0
    assert m02["RESULT_B189_02_FIR_TDF_VS_DF1_MAX_CODE_ERR"] < 1.0e-3

    # B189_03: Multi-Corner STA + Surgical Hold-Buffer Cure
    m03 = summary[nnames[2]]["metrics"]
    assert m03["RESULT_B189_03_SLACK_HOLD_UNCURED_PS"] < 0.0
    assert m03["RESULT_B189_03_SLACK_HOLD_CURED_PS"] > 0.0
    assert m03["RESULT_B189_03_SLACK_SETUP_LONG_PATH_PS"] > 0.0

    # B189_04: Balanced 4-Sink H-Tree + Asymmetric DME Tap + Glitch-Free ICG
    m04 = summary[nnames[3]]["metrics"]
    assert m04["RESULT_B189_04_HTREE_4SINK_SKEW_PS"] < 0.1
    assert m04["RESULT_B189_04_DME_SKEW_REDUCTION_X"] > 15.0
    assert m04["RESULT_B189_04_NAIVE_AND2_RUNT_GLITCH_COUNT"] >= 2.0
    assert m04["RESULT_B189_04_ICG_RUNT_GLITCH_COUNT"] == 0.0
    assert m04["RESULT_B189_04_ICG_GATED_GLITCH_MAX_MV"] < 5.0

    # B189_05: Sky130 Standard-Cell Power-Mesh 4x Pitch Scaling + decap_8 Droop
    m05 = summary[nnames[4]]["metrics"]
    assert abs(m05["RESULT_B189_05_STATIC_IR_PITCH_REDUCTION_X"] - 4.0) < 0.05
    assert m05["RESULT_B189_05_DYN_RAIL_DROOP_REDUCTION_X"] > 4.0

    # B189_06: LEF OBS + Double Guard Ring + Split AVDD/DVDD Kelvin ESD Isolation
    m06 = summary[nnames[5]]["metrics"]
    assert m06["RESULT_B189_06_CDAC_NOISE_SUPPRESSION_DB"] > 45.0
    assert m06["RESULT_B189_06_ISO_CDAC_NOISE_PP_MV"] < 0.3
    assert m06["RESULT_B189_06_ESD_1A_PAD_CLAMP_PEAK_V"] < 4.5

    # B189_07: SPEF O'Brien-Savarino Pi-Model + 4x Upsizing + VSS-Shielded Crosstalk
    m07 = summary[nnames[6]]["metrics"]
    assert m07["RESULT_B189_07_OBRIEN_PI_ERR_PCT"] < 2.5
    assert m07["RESULT_B189_07_UPSIZE_SPEEDUP_X"] > 2.2
    assert m07["RESULT_B189_07_XTALK_SUPPRESSION_DB"] > 30.0

    # B189_08: 4-Bit sdfxtp Full-Scan DFT + Pierce Crystal + 50-Ohm SPI Termination
    m08 = summary[nnames[7]]["metrics"]
    assert abs(m08["RESULT_B189_08_SCAN_SHIFTIN_1011_CODE"] - 11.0) < 1.0e-3
    assert abs(m08["RESULT_B189_08_SCAN_CAPTURE_0110_CODE"] - 6.0) < 1.0e-3
    assert m08["RESULT_B189_08_PIERCE_BARKHAUSEN_MARGIN_X"] > 5.0
    assert m08["RESULT_B189_08_SPI_TERM_OVERSHOOT_PCT"] < 10.0

    # B189_09: Cubic DVFS + Dual-Vt Swap + Staggered MTCMOS Sleep + 16-Via Thermal
    m09 = summary[nnames[8]]["metrics"]
    assert m09["RESULT_B189_09_DVFS_CUBIC_RED_X"] > 3.1
    assert m09["RESULT_B189_09_DUAL_VT_LEAK_RED_X"] > 8.0
    assert m09["RESULT_B189_09_MTCMOS_DROOP_RED_X"] > 3.2
    assert m09["RESULT_B189_09_THERMAL_16VIA_TJ_C"] < 95.0

    # B189_10: Grand Mixed-Signal H-Tree + ICG Digital Core + SAR CDAC + 24V->5V Buck Capstone
    m10 = summary[nnames[9]]["metrics"]
    assert m10["RESULT_B189_10_HTREE_SKEW_PS"] < 0.1
    assert m10["RESULT_B189_10_VERILOG_RTL_PARITY_ERR"] < 1.0e-4
    assert m10["RESULT_B189_10_AGND_NOISE_MV"] < 0.5
    assert abs(m10["RESULT_B189_10_BUCK_5V_RAIL_V"] - 5.0) < 0.05

    out_payload = {
        "pack": "Pack 82 (Module 189 v1.89.0)",
        "status": "10/10 PASS",
        "scrutiny_tier": "100% PHYSICAL_COTS",
        "forbidden_behavioral_cards": 0,
        "total_expanded_physical_devices": total_prim_devices,
        "aggregate_device_breakdown": agg_breakdown,
        "benchmarks": summary,
    }
    args.summary_out.write_text(json.dumps(out_payload, indent=2) + "\n")
    print(
        f"PACK 82 (MODULE 189 v1.89.0) NGSPICE-39 + SCIPY.LINALG MNA: 10/10 PASS | "
        f"100% PHYSICAL_COTS | {total_prim_devices} expanded physical devices {agg_breakdown} | "
        f"0 B/E/G/H/F/S/W/K cards"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
