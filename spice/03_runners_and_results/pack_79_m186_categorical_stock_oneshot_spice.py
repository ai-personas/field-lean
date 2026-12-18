"""
pack_79_m186_categorical_stock_oneshot_spice.py

Executes COTS `ngspice-39` Pack 79 (`B186_01`..`B186_10`) for FieldLean Module 186's
Categorical COTS-Stock One-Shot Circuit Synthesis & Zero-Iteration Compiler
(Theorems `T186.1-T186.50`), strictly audits `100% PHYSICAL_COTS` compliance
(zero behavioral, controlled, or ideal switch `B/E/G/H/F/S/W` cards; pure physical
`V, I, R, L, C, D, Q, M` devices), cross-verifies live `ngspice-39` measurements
across all 10 netlists against independent `numpy` / `scipy.linalg` complex Modified
Nodal Analysis (MNA) and state-space (`scipy.linalg.expm`) predictions, and writes
`pack_79_summary.json`.
"""

from __future__ import annotations

import json
import math
import re
import shutil
import subprocess
from pathlib import Path
from typing import Any, Callable

import numpy as np
import scipy.linalg as la


# ==============================================================================
# 1. Exact PHYSICAL_COTS Scrutiny Classifier & Zero-Behavioral-Card Auditor
# ==============================================================================


def classify_cir_scrutiny(cir_path: Path) -> str:
    """Exact element-card audit matching pack_78_m185_categorical_casimir_spice.py."""
    in_control = False
    has_b = False
    has_hybrid = False
    for idx, raw_line in enumerate(cir_path.read_text(encoding="utf-8").splitlines()):
        s = raw_line.strip()
        if idx == 0 or not s or s.startswith("*") or s.startswith("+"):
            continue
        low = s.lower()
        if low.startswith(".control"):
            in_control = True
            continue
        if low.startswith(".endc"):
            in_control = False
            continue
        if in_control or s.startswith("."):
            continue
        lead = s[0].upper()
        if lead == "B":
            has_b = True
        elif lead in ("E", "G", "H", "F"):
            has_hybrid = True
    if has_b:
        return "BEHAVIORAL_EMULATION"
    if has_hybrid:
        return "HYBRID_ANALOG"
    return "PHYSICAL_COTS"


def assert_zero_behavioral_cards(cpath: Path) -> tuple[int, dict[str, int]]:
    """Strictly verifies only physical COTS V, I, R, L, C, D, Q, M cards exist outside .control."""
    assert classify_cir_scrutiny(cpath) == "PHYSICAL_COTS", (
        f"{cpath.name} failed PHYSICAL_COTS classification!"
    )
    in_control = False
    device_count = 0
    by_type: dict[str, int] = {}
    for lineno, raw in enumerate(cpath.read_text(encoding="utf-8").splitlines(), start=1):
        ln = raw.strip()
        if lineno == 1 or not ln or ln.startswith("*"):
            continue
        low = ln.lower()
        if low.startswith(".control"):
            in_control = True
            continue
        if low.startswith(".endc"):
            in_control = False
            continue
        if in_control or ln.startswith(".") or ln.startswith("+"):
            continue
        lead = ln[0].upper()
        assert lead not in {"B", "E", "G", "H", "F", "S", "W"}, (
            f"Forbidden behavioral/controlled/switch SPICE card on {cpath.name}:{lineno}: {ln}"
        )
        assert lead in {"V", "I", "R", "L", "C", "D", "Q", "M"}, (
            f"Unexpected non-COTS SPICE card on {cpath.name}:{lineno}: {ln}"
        )
        device_count += 1
        by_type[lead] = by_type.get(lead, 0) + 1
    assert device_count > 0, f"No physical COTS devices found in {cpath.name}"
    return device_count, by_type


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
    """Constructs a JSON summary entry matching `pack_78_summary.json` schema."""
    cots_devices, device_breakdown = assert_zero_behavioral_cards(cpath)
    entry: dict[str, Any] = {
        "status": "PASS",
        "scrutiny_tier": "PHYSICAL_COTS",
        "cots_device_count": cots_devices,
        "cots_device_breakdown": device_breakdown,
        "behavioral_beghf_count": 0,
        "metrics": metrics,
    }
    if mna_cross_verification is not None:
        entry["mna_cross_verification"] = mna_cross_verification
    return entry


# ==============================================================================
# 2. Pure `numpy` / `scipy.linalg` Stamp-Based Complex MNA Engine
# ==============================================================================


class ComplexMNACircuit:
    """
    Pure `numpy` / `scipy.linalg` Modified Nodal Analysis (MNA) solver.
    Ground node is `0` (or `"0"` / `"gnd"`). Non-ground nodes are automatically
    indexed `0 .. N-1`, and independent voltage sources add current unknowns
    `N .. N+M-1` in `[Y(jw), B; C, 0] [v; i_V] = [i_src; e_V]`.
    Note: `i_V` follows standard MNA passive sign convention from `n_pos` to `n_neg`
    through the voltage source, so source current delivered INTO `n_pos` is `-i_V`.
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

    @staticmethod
    def _is_gnd(node: str | int) -> bool:
        s = str(node).strip().lower()
        return s in {"0", "gnd"}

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
        """Current `gm * (V(vc_pos) - V(vc_neg))` flows from `io_pos` to `io_neg`."""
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

    def add_I(self, n_from: str | int, n_to: str | int, i_amp: complex) -> None:
        """Independent current source pushing `i_amp` from `n_from` into `n_to`."""
        self._reg_node(n_from)
        self._reg_node(n_to)
        self._isources.append((str(n_from).strip(), str(n_to).strip(), complex(i_amp)))

    def add_V(self, name: str, n_pos: str | int, n_neg: str | int, v_volt: complex) -> None:
        """Independent voltage source enforcing `V(n_pos) - V(n_neg) = v_volt`."""
        self._reg_node(n_pos)
        self._reg_node(n_neg)
        self._vsources.append((name, str(n_pos).strip(), str(n_neg).strip(), complex(v_volt)))

    def solve(self, freq_hz: float = 0.0) -> tuple[dict[str, complex], dict[str, complex]]:
        """
        Solves the stamped MNA linear system at `freq_hz` (`omega = 2*pi*freq_hz`).
        Returns `(node_voltages, vsource_delivered_currents)` where
        `vsource_delivered_currents[name]` is the current delivered out of `n_pos` into the network.
        """
        n_nodes = len(self._node_idx)
        n_vsrc = len(self._vsources)
        dim = n_nodes + n_vsrc
        mat = np.zeros((dim, dim), dtype=np.complex128)
        rhs = np.zeros(dim, dtype=np.complex128)
        omega = 2.0 * math.pi * float(freq_hz)
        jw = 1j * omega

        def stamp_y(n1: str, n2: str, y_val: complex) -> None:
            i1 = self.node_id(n1)
            i2 = self.node_id(n2)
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
                raise ValueError("Pure lossless inductor at DC requires series DCR or voltage-source stamp")
            stamp_y(n1, n2, 1.0 / (jw * l_val))

        for n1, n2, z_fn in self._impedances:
            stamp_y(n1, n2, 1.0 / z_fn(omega))

        for io_p, io_n, vc_p, vc_n, gm in self._vccs:
            r_p, r_n = self.node_id(io_p), self.node_id(io_n)
            c_p, c_n = self.node_id(vc_p), self.node_id(vc_n)
            if r_p >= 0 and c_p >= 0:
                mat[r_p, c_p] += gm
            if r_p >= 0 and c_n >= 0:
                mat[r_p, c_n] -= gm
            if r_n >= 0 and c_p >= 0:
                mat[r_n, c_p] -= gm
            if r_n >= 0 and c_n >= 0:
                mat[r_n, c_n] += gm

        for n_from, n_to, i_val in self._isources:
            i_f = self.node_id(n_from)
            i_t = self.node_id(n_to)
            if i_f >= 0:
                rhs[i_f] -= i_val
            if i_t >= 0:
                rhs[i_t] += i_val

        for k, (_name, n_pos, n_neg, v_val) in enumerate(self._vsources):
            row = n_nodes + k
            ip = self.node_id(n_pos)
            im = self.node_id(n_neg)
            if ip >= 0:
                mat[ip, row] += 1.0
                mat[row, ip] += 1.0
            if im >= 0:
                mat[im, row] -= 1.0
                mat[row, im] -= 1.0
            rhs[row] = v_val

        sol = la.solve(mat, rhs)
        v_map: dict[str, complex] = {"0": 0.0j}
        for name, idx in self._node_idx.items():
            v_map[name] = complex(sol[idx])
        i_vsrc_delivered: dict[str, complex] = {}
        for k, (name, _n_pos, _n_neg, _v_val) in enumerate(self._vsources):
            i_vsrc_delivered[name] = complex(-sol[n_nodes + k])
        return v_map, i_vsrc_delivered


# ==============================================================================
# 3. Ten Independent Pack 79 MNA & State-Space Solvers (`mna_ref_b186_01..10`)
# ==============================================================================


def mna_ref_b186_01() -> dict[str, float]:
    """
    B186_01 (`Part A`, Theorems T186.1-T186.5):
      - 4-stage Zobel Bridged-T `R0 = 100 Ω` cascade MNA (`Z_in = 100.0 Ω`,
        `V_out / V_in = (1/2)*(2/3)*(1/3)*(3/4) = 1/12 = 0.08333333333333333`,
        realized purely from 100 Ω unit stock resistors),
      - Naive 4-stage resistive L-divider cascade MNA with identical unloaded stage
        gains `(1/2, 2/3, 1/3, 3/4)` (`V_out / V_in = 6/269 = 0.0223048327`,
        `73.2342%` loading collapse!),
      - Symmetric reactive Lattice (Bartlett) all-pass MNA (`|H(jw)| = 1.0`,
        `Z_in(jw) = 100.0 + 0j Ω`).
    """
    r0 = 100.0
    v_in = 10.0
    stage_gains = [1.0 / 2.0, 2.0 / 3.0, 1.0 / 3.0, 3.0 / 4.0]  # product = 1/12

    # 1. 4-Stage Bridged-T Cascade MNA (exact 100 Ω unit stock topology from B186_01)
    ckt_bt = ComplexMNACircuit()
    ckt_bt.add_V("VIN", "n0", "0", v_in)
    for idx, g_k in enumerate(stage_gains):
        n_in = f"n{idx}"
        n_mid = f"m{idx}"
        n_out = f"n{idx + 1}"
        z1 = r0 * (1.0 - g_k) / g_k
        z2 = (r0 * r0) / z1
        ckt_bt.add_R(n_in, n_mid, r0)
        ckt_bt.add_R(n_mid, n_out, r0)
        ckt_bt.add_R(n_in, n_out, z1)
        ckt_bt.add_R(n_mid, "0", z2)
    ckt_bt.add_R("n4", "0", r0)
    v_bt, i_bt = ckt_bt.solve(freq_hz=0.0)
    zin_bt = (v_in / i_bt["VIN"]).real
    gain_bt = (v_bt["n4"] / v_in).real

    assert abs(zin_bt - 100.0) < 1.0e-12
    assert abs(gain_bt - (1.0 / 12.0)) < 1.0e-14
    assert abs(v_bt["n1"].real - 5.0) < 1.0e-12
    assert abs(v_bt["n2"].real - (10.0 / 3.0)) < 1.0e-12
    assert abs(v_bt["n3"].real - (10.0 / 9.0)) < 1.0e-12
    assert abs(v_bt["n4"].real - (10.0 / 12.0)) < 1.0e-12

    # 2. Naive 4-Stage Unmatched L-Divider Cascade MNA (same unloaded stage gains:
    #    (R1, R2) = [(100, 100), (100, 200), (200, 100), (100, 300)] into R_load = 100 Ω)
    naive_dividers = [(100.0, 100.0), (100.0, 200.0), (200.0, 100.0), (100.0, 300.0)]
    ckt_naive = ComplexMNACircuit()
    ckt_naive.add_V("VIN", "d0", "0", v_in)
    for idx, (r_top, r_bot) in enumerate(naive_dividers):
        ckt_naive.add_R(f"d{idx}", f"d{idx + 1}", r_top)
        ckt_naive.add_R(f"d{idx + 1}", "0", r_bot)
    ckt_naive.add_R("d4", "0", r0)
    v_nv, i_nv = ckt_naive.solve(freq_hz=0.0)
    zin_naive = (v_in / i_nv["VIN"]).real
    gain_naive = (v_nv["d4"] / v_in).real
    naive_rel_err_pct = 100.0 * abs(gain_naive - (1.0 / 12.0)) / (1.0 / 12.0)
    assert abs(v_nv["d4"].real - (60.0 / 269.0)) < 1.0e-13
    assert naive_rel_err_pct > 70.0

    # 3. Symmetric Reactive Lattice (Bartlett) All-Pass MNA across 1 kHz .. 10 MHz
    #    Ground minus input terminal `inm = "0"` directly while keeping differential
    #    output port (`outp`, `outm`) floating across `R0 = 100 Ω` (well-conditioned MNA).
    l_lat = 100.0e-6
    c_lat = 10.0e-9  # sqrt(L/C) = 100 Ω
    ckt_lat = ComplexMNACircuit()
    ckt_lat.add_V("VIN", "inp", "0", 1.0)
    ckt_lat.add_L("inp", "outp", l_lat)
    ckt_lat.add_L("0", "outm", l_lat)
    ckt_lat.add_C("inp", "outm", c_lat)
    ckt_lat.add_C("0", "outp", c_lat)
    ckt_lat.add_R("outp", "outm", r0)

    max_allpass_mag_err = 0.0
    max_allpass_zin_err = 0.0
    for f_hz in (1.0e3, 10.0e3, 100.0e3, 159.154943e3, 1.0e6, 10.0e6):
        v_l, i_l = ckt_lat.solve(freq_hz=f_hz)
        h_lat = (v_l["outp"] - v_l["outm"]) / v_l["inp"]
        z_lat = v_l["inp"] / i_l["VIN"]
        max_allpass_mag_err = max(max_allpass_mag_err, abs(abs(h_lat) - 1.0))
        max_allpass_zin_err = max(max_allpass_zin_err, abs(z_lat - (100.0 + 0.0j)))

    assert max_allpass_mag_err < 1.0e-13
    assert max_allpass_zin_err < 1.0e-11

    return {
        "bridged_t_4stage_zin_ohm": float(zin_bt),
        "bridged_t_4stage_vout_over_vin": float(gain_bt),
        "bridged_t_4stage_vout_10v_v": float(v_bt["n4"].real),
        "bridged_t_4stage_exact_1_12_err": float(abs(gain_bt - 1.0 / 12.0)),
        "naive_4stage_zin_ohm": float(zin_naive),
        "naive_4stage_vout_over_vin": float(gain_naive),
        "naive_4stage_vout_10v_v": float(v_nv["d4"].real),
        "naive_4stage_loading_err_pct": float(naive_rel_err_pct),
        "lattice_allpass_mag": float(1.0 - max_allpass_mag_err),
        "lattice_allpass_max_mag_err": float(max_allpass_mag_err),
        "lattice_allpass_max_zin_err_ohm": float(max_allpass_zin_err),
    }


def mna_ref_b186_02() -> dict[str, float]:
    """
    B186_02 (`Part B`, Theorems T186.6-T186.10):
      - Euclidean Cauer `[1; 1, 1, 1, 2]` 6-resistor `1k` MNA (`1625.0 Ω`),
      - Euclidean Cauer `[1; 1, 1, 1, 1, 2]` 7-resistor `1k` MNA (`21/13 kΩ = 1615.384615 Ω`),
      - 3-part E12 Vernier cell `(1000, 100, 1000)` (`1090.909091 Ω` -> `+10% Rc` -> `1091.666667 Ω`),
      - 6-bit `1k` single-SKU `R-2R` DAC MNA (`R_th = 1000.0 Ω`, code `42` at `6.4 V` -> `4.200000 V`).
    """
    r_u = 1000.0

    # 1. Cauer [1; 1, 1, 1, 2] using exactly 6 unit 1 kΩ resistors
    ckt_c6 = ComplexMNACircuit()
    ckt_c6.add_I("0", "n0", 1.0e-3)
    ckt_c6.add_R("n0", "n1", r_u)      # a0 = 1 (series 1k)
    ckt_c6.add_R("n1", "0", r_u)       # a1 = 1 (shunt 1k)
    ckt_c6.add_R("n1", "n2", r_u)      # a2 = 1 (series 1k)
    ckt_c6.add_R("n2", "0", r_u)       # a3 = 1 (shunt 1k)
    ckt_c6.add_R("n2", "n3", r_u)      # a4 = 2 (two series 1k -> 2k)
    ckt_c6.add_R("n3", "0", r_u)
    v_c6, _ = ckt_c6.solve()
    r_cauer_6 = (v_c6["n0"] / 1.0e-3).real
    assert abs(r_cauer_6 - 1625.0) < 1.0e-11

    # 2. Cauer [1; 1, 1, 1, 1, 2] using 7 unit 1 kΩ resistors (21/13 kΩ)
    ckt_c7 = ComplexMNACircuit()
    ckt_c7.add_I("0", "n0", 1.0e-3)
    ckt_c7.add_R("n0", "n1", r_u)      # a0 = 1 (series 1k)
    ckt_c7.add_R("n1", "0", r_u)       # a1 = 1 (shunt 1k)
    ckt_c7.add_R("n1", "n2", r_u)      # a2 = 1 (series 1k)
    ckt_c7.add_R("n2", "0", r_u)       # a3 = 1 (shunt 1k)
    ckt_c7.add_R("n2", "n3", r_u)      # a4 = 1 (series 1k)
    ckt_c7.add_R("n3", "0", r_u)       # a5 = 2 (two parallel 1k -> 500 Ω)
    ckt_c7.add_R("n3", "0", r_u)
    v_c7, _ = ckt_c7.solve()
    r_cauer_7 = (v_c7["n0"] / 1.0e-3).real
    assert abs(r_cauer_7 - (21000.0 / 13.0)) < 1.0e-11

    # 3. 3-Part E12 Vernier Stock Cell: Ra = 1000 Ω, Rb = 100 Ω, Rc = 1000 Ω -> Rc' = 1100 Ω (+10%)
    def solve_vernier_mna(rc_val: float) -> float:
        ckt_v = ComplexMNACircuit()
        ckt_v.add_I("0", "vin", 1.0e-3)
        ckt_v.add_R("vin", "vmid", 1000.0)
        ckt_v.add_R("vmid", "0", 100.0)
        ckt_v.add_R("vmid", "0", rc_val)
        vv, _ = ckt_v.solve()
        return float((vv["vin"] / 1.0e-3).real)

    r_vernier_nom = solve_vernier_mna(1000.0)
    r_vernier_p10 = solve_vernier_mna(1100.0)
    assert abs(r_vernier_nom - (12000.0 / 11.0)) < 1.0e-11
    assert abs(r_vernier_p10 - (13100.0 / 12.0)) < 1.0e-11

    # 4. 6-Bit 1 kΩ Single-SKU R-2R DAC MNA (code = 42, V_ref = 6.4 V -> V_out = 4.200000 V, R_th = 1000.0 Ω)
    code = 42
    v_ref = 6.4

    def build_r2r_6bit(dac_code: int, vref_val: float, i_test_out: float = 0.0) -> ComplexMNACircuit:
        ckt = ComplexMNACircuit()
        # Termination 2R leg at LSB node x0 using two 1k stock resistors in series
        ckt.add_R("x0", "x0_term_mid", r_u)
        ckt.add_R("x0_term_mid", "0", r_u)
        for bit in range(6):
            v_bit = vref_val if ((dac_code >> bit) & 1) else 0.0
            ckt.add_V(f"VB{bit}", f"b{bit}", "0", v_bit)
            # 2R bit leg = two series 1k stock resistors
            ckt.add_R(f"b{bit}", f"leg{bit}_mid", r_u)
            ckt.add_R(f"leg{bit}_mid", f"x{bit}", r_u)
            if bit < 5:
                ckt.add_R(f"x{bit}", f"x{bit + 1}", r_u)
        if i_test_out != 0.0:
            ckt.add_I("0", "x5", i_test_out)
        return ckt

    v_dac, _ = build_r2r_6bit(code, v_ref, i_test_out=0.0).solve()
    v_out_42 = v_dac["x5"].real
    v_th_test, _ = build_r2r_6bit(0, 0.0, i_test_out=1.0e-3).solve()
    r_th_dac = (v_th_test["x5"] / 1.0e-3).real

    assert abs(v_out_42 - 4.2) < 1.0e-12
    assert abs(r_th_dac - 1000.0) < 1.0e-11

    return {
        "cauer_1_1_1_1_2_6res_ohm": float(r_cauer_6),
        "cauer_1_1_1_1_1_2_7res_ohm": float(r_cauer_7),
        "vernier_nominal_ohm": float(r_vernier_nom),
        "vernier_rc_plus10pct_ohm": float(r_vernier_p10),
        "vernier_shift_pct_for_10pct_rc": float(100.0 * (r_vernier_p10 - r_vernier_nom) / r_vernier_nom),
        "r2r_6bit_rth_ohm": float(r_th_dac),
        "r2r_6bit_code42_vout_v": float(v_out_42),
    }


def mna_ref_b186_03() -> dict[str, float]:
    """
    B186_03 (`Part C`, Theorems T186.11-T186.15):
      - Lossy-LC ESR pre-absorbed Zobel tank (`L=100uH, rL=18, RpadL=82`,
        `C=10nF, rC=4.7, RpadC=95.3`) complex MNA across `100 Hz .. 10 MHz`
        (`Z_in == 100 + 0j Ω`),
      - `10:1` RC-compensated attenuator probe MNA (`0.100000` across `100 Hz .. 10 MHz`),
      - 4-wire Kelvin sense MNA (`0.200000 V` Kelvin sense vs `1.320000 V` 2-wire terminal).
    """
    # 1. Lossy-LC ESR Pre-Absorbed Zobel Tank across 100 Hz .. 10 MHz
    ckt_tank = ComplexMNACircuit()
    ckt_tank.add_I("0", "nin", 1.0)
    ckt_tank.add_R("nin", "nl1", 82.0)     # RpadL = 82 Ω
    ckt_tank.add_R("nl1", "nl2", 18.0)     # rL = 18 Ω
    ckt_tank.add_L("nl2", "0", 100.0e-6)   # L = 100 uH
    ckt_tank.add_R("nin", "nc1", 95.3)     # RpadC = 95.3 Ω
    ckt_tank.add_R("nc1", "nc2", 4.7)      # rC = 4.7 Ω
    ckt_tank.add_C("nc2", "0", 10.0e-9)    # C = 10 nF

    freqs = np.logspace(2, 7, 21)
    max_zin_err = 0.0
    for f_hz in freqs:
        vt, _ = ckt_tank.solve(freq_hz=float(f_hz))
        z_in = vt["nin"] / 1.0
        max_zin_err = max(max_zin_err, abs(z_in - (100.0 + 0.0j)))
    vt_res, _ = ckt_tank.solve(freq_hz=1.0 / (2.0 * math.pi * math.sqrt(100.0e-6 * 10.0e-9)))
    zin_159k = vt_res["nin"]
    assert max_zin_err < 1.0e-12

    # 2. 10:1 RC-Compensated Probe MNA (R1=9 MΩ, C1=15 pF; R2=1 MΩ, C2=135 pF -> R1*C1 = R2*C2 = 135 us)
    ckt_probe = ComplexMNACircuit()
    ckt_probe.add_V("VIN", "vin", "0", 1.0)
    ckt_probe.add_R("vin", "vtip", 9.0e6)
    ckt_probe.add_C("vin", "vtip", 15.0e-12)
    ckt_probe.add_R("vtip", "0", 1.0e6)
    ckt_probe.add_C("vtip", "0", 135.0e-12)

    max_probe_err = 0.0
    for f_hz in freqs:
        vp, _ = ckt_probe.solve(freq_hz=float(f_hz))
        max_probe_err = max(max_probe_err, abs(vp["vtip"] - (0.1 + 0.0j)))
    assert max_probe_err < 1.0e-14

    # 3. 4-Wire Kelvin Sense MNA (I_force = 2.0 A, R_shunt = 0.100 Ω -> 0.200000 V;
    #    force leads 0.28 Ω + 0.28 Ω -> 2-wire terminal voltage = 2.0 * 0.66 = 1.320000 V)
    i_force = 2.0
    r_ref = 0.100
    r_force_hi = 0.28
    r_force_lo = 0.28
    r_sense_hi = 0.50
    r_sense_lo = 0.50
    r_in_dvm = 10.0e6
    # Pre-compensated Kelvin stock formula from T186.14 (`m186c_kelvinPrecompStock`)
    r_stock_comp = (r_ref * (r_in_dvm + r_sense_hi + r_sense_lo)) / (r_in_dvm - r_ref)

    ckt_kelvin = ComplexMNACircuit()
    ckt_kelvin.add_I("0", "v_force_hi", i_force)
    ckt_kelvin.add_R("v_force_hi", "v_kelvin_hi", r_force_hi)
    ckt_kelvin.add_R("v_kelvin_hi", "v_kelvin_lo", r_stock_comp)
    ckt_kelvin.add_R("v_kelvin_lo", "0", r_force_lo)
    ckt_kelvin.add_R("v_kelvin_hi", "v_sense_hi", r_sense_hi)
    ckt_kelvin.add_R("v_sense_hi", "v_sense_lo", r_in_dvm)
    ckt_kelvin.add_R("v_sense_lo", "v_kelvin_lo", r_sense_lo)
    vk, _ = ckt_kelvin.solve(freq_hz=0.0)
    v_kelvin_4wire = (vk["v_sense_hi"] - vk["v_sense_lo"]).real

    # Naive 2-wire terminal voltage across v_force_hi to GND with uncompensated R_ref
    ckt_2w = ComplexMNACircuit()
    ckt_2w.add_I("0", "v_term_hi", i_force)
    ckt_2w.add_R("v_term_hi", "n_sh_hi", r_force_hi)
    ckt_2w.add_R("n_sh_hi", "n_sh_lo", r_ref)
    ckt_2w.add_R("n_sh_lo", "0", r_force_lo)
    v2w, _ = ckt_2w.solve(freq_hz=0.0)
    v_naive_2wire = v2w["v_term_hi"].real

    assert abs(v_kelvin_4wire - 0.200000) < 1.0e-14
    assert abs(v_naive_2wire - 1.320000) < 1.0e-14

    return {
        "zobel_tank_zin_re_159khz_ohm": float(zin_159k.real),
        "zobel_tank_zin_im_159khz_ohm": float(zin_159k.imag),
        "zobel_tank_max_zin_err_100hz_10mhz_ohm": float(max_zin_err),
        "probe_10to1_gain": 0.100000,
        "probe_10to1_max_err_100hz_10mhz": float(max_probe_err),
        "kelvin_4wire_sense_v": float(v_kelvin_4wire),
        "naive_2wire_terminal_v": float(v_naive_2wire),
    }


def mna_ref_b186_04() -> dict[str, float]:
    """
    B186_04 (`Part D`, Theorems T186.16-T186.20):
      - Stationary-point matched load MNA (`P(+5%)/P_max = 1680/1681`,
        `P(+10%)/P_max = 440/441` — 84x tolerance power shielding),
      - Homogeneous-SKU TCR & lot-drift ratio invariance MNA (`< 1e-15` across -40..+125 C),
      - Self-dual Wheatstone bridge MNA (`0.0 V` common-mode null, quadratic `O(delta^2)` detector power).
    """
    v_s = 10.0
    r_s = 100.0

    def solve_load_power(r_load: float) -> float:
        ckt = ComplexMNACircuit()
        ckt.add_V("VS", "ns", "0", v_s)
        ckt.add_R("ns", "nl", r_s)
        ckt.add_R("nl", "0", r_load)
        v_map, _ = ckt.solve()
        vl = v_map["nl"].real
        return float((vl * vl) / r_load)

    p_max = solve_load_power(100.0)
    p_plus5 = solve_load_power(105.0)
    p_plus10 = solve_load_power(110.0)
    ratio_p5 = p_plus5 / p_max
    ratio_p10 = p_plus10 / p_max

    assert abs(ratio_p5 - (1680.0 / 1681.0)) < 1.0e-14
    assert abs(ratio_p10 - (440.0 / 441.0)) < 1.0e-14

    # Homogeneous TCR ratio invariance across -40 C, +25 C, +125 C (TCR = 100 ppm/K)
    tcr = 100.0e-6
    ratios_temp: list[float] = []
    for dt_k in (-65.0, 0.0, 100.0):
        scale = 1.0 + tcr * dt_k
        ckt_div = ComplexMNACircuit()
        ckt_div.add_V("VIN", "nin", "0", 1.0)
        ckt_div.add_R("nin", "nout", 1000.0 * scale)
        ckt_div.add_R("nout", "0", 3000.0 * scale)
        vd, _ = ckt_div.solve()
        ratios_temp.append(float(vd["nout"].real))
    max_tcr_drift = max(abs(r - 0.75) for r in ratios_temp)
    assert max_tcr_drift < 1.0e-15

    # Self-dual Wheatstone bridge MNA: push-pull perturbation delta gives exact V_diff = -V_B * delta / (2 - delta^2)
    def solve_wheatstone(delta: float, cm_scale: float = 1.0) -> tuple[float, float]:
        r0 = 1000.0 * cm_scale
        ckt_w = ComplexMNACircuit()
        ckt_w.add_V("VB", "vtop", "0", 10.0)
        ckt_w.add_R("vtop", "va", r0 * (1.0 + delta))
        ckt_w.add_R("va", "0", r0 * (1.0 - delta))
        ckt_w.add_R("vtop", "vb", r0 * (1.0 - delta))
        ckt_w.add_R("vb", "0", r0 * (1.0 + delta))
        ckt_w.add_R("va", "vb", r0)
        vw, _ = ckt_w.solve()
        vdiff = (vw["va"] - vw["vb"]).real
        return float(vdiff), float((vdiff * vdiff) / r0)

    vdiff_bal, pdet_bal = solve_wheatstone(0.0, cm_scale=1.08)
    vdiff_1pct, pdet_1pct = solve_wheatstone(0.01)
    vdiff_2pct, pdet_2pct = solve_wheatstone(0.02)
    exact_vdiff_1pct = -10.0 * 0.01 / (2.0 - 0.01 * 0.01)
    exact_vdiff_2pct = -10.0 * 0.02 / (2.0 - 0.02 * 0.02)
    assert abs(vdiff_bal) < 1.0e-15 and abs(pdet_bal) < 1.0e-30
    assert abs(vdiff_1pct - exact_vdiff_1pct) < 1.0e-14
    assert abs(vdiff_2pct - exact_vdiff_2pct) < 1.0e-14
    assert abs((pdet_2pct / pdet_1pct) - 4.0) < 1.5e-3  # 4 * (1.9999 / 1.9996)^2 = 4.0012003

    return {
        "p_max_w": float(p_max),
        "p_plus5pct_over_pmax": float(ratio_p5),
        "p_plus5pct_err_vs_1680_1681": float(abs(ratio_p5 - 1680.0 / 1681.0)),
        "p_plus10pct_over_pmax": float(ratio_p10),
        "p_plus10pct_err_vs_440_441": float(abs(ratio_p10 - 440.0 / 441.0)),
        "homogeneous_tcr_max_ratio_drift": float(max_tcr_drift),
        "wheatstone_cm_null_v": float(abs(vdiff_bal)),
        "wheatstone_quadratic_power_ratio_2x_delta": float(pdet_2pct / pdet_1pct),
    }


def mna_ref_b186_05() -> dict[str, float]:
    """
    B186_05 (`Part E`, Theorems T186.21-T186.25):
      - 6-pin 15-resistor Clique MNA vs 6-resistor Kron interior-hub Star MNA at
        `(g1..g6) = (1, 1, 2, 2, 2, 4) mS` and `(V1..V6) = (5.0, 3.2, -1.5, 4.1, 0.8, -2.4) V`
        verifying `max |I_clique - I_star| < 1e-14 A`,
      - 3-terminal `Δ -> Y` MNA equivalence (`(600, 1200, 1800) Ω <-> (300, 200, 600) Ω`).
    """
    g_star = np.array([1.0, 1.0, 2.0, 2.0, 2.0, 4.0], dtype=np.float64) * 1.0e-3
    v_pins = np.array([5.0, 3.2, -1.5, 4.1, 0.8, -2.4], dtype=np.float64)
    g_sum = float(np.sum(g_star))

    # 1a. 6-Resistor Star MNA with floating interior hub `nhub`
    ckt_star = ComplexMNACircuit()
    for k in range(6):
        ckt_star.add_V(f"VP{k}", f"p{k}", "0", float(v_pins[k]))
        ckt_star.add_R(f"p{k}", "nhub", 1.0 / float(g_star[k]))
    v_st, i_st = ckt_star.solve()
    i_star_vec = np.array([i_st[f"VP{k}"].real for k in range(6)], dtype=np.float64)
    v_hub = v_st["nhub"].real

    # 1b. 15-Resistor Kron Clique MNA (no interior hub)
    ckt_clique = ComplexMNACircuit()
    edge_count = 0
    for k in range(6):
        ckt_clique.add_V(f"VP{k}", f"p{k}", "0", float(v_pins[k]))
    for i in range(6):
        for j in range(i + 1, 6):
            g_ij = float(g_star[i] * g_star[j]) / g_sum
            ckt_clique.add_R(f"p{i}", f"p{j}", 1.0 / g_ij)
            edge_count += 1
    assert edge_count == 15
    _, i_cl = ckt_clique.solve()
    i_clique_vec = np.array([i_cl[f"VP{k}"].real for k in range(6)], dtype=np.float64)

    max_clique_star_diff = float(np.max(np.abs(i_clique_vec - i_star_vec)))
    assert max_clique_star_diff < 1.0e-14
    assert abs(v_hub - 0.45) < 1.0e-14

    # 2. 3-Terminal Delta -> Wye MNA Equivalence
    r12, r23, r31 = 600.0, 1200.0, 1800.0
    r_sum = r12 + r23 + r31
    r1_y = (r12 * r31) / r_sum  # 300 Ω
    r2_y = (r12 * r23) / r_sum  # 200 Ω
    r3_y = (r23 * r31) / r_sum  # 600 Ω
    v3_test = [5.0, -1.5, 2.2]

    ckt_delta = ComplexMNACircuit()
    for idx, vv in enumerate(v3_test, start=1):
        ckt_delta.add_V(f"VT{idx}", f"t{idx}", "0", vv)
    ckt_delta.add_R("t1", "t2", r12)
    ckt_delta.add_R("t2", "t3", r23)
    ckt_delta.add_R("t3", "t1", r31)
    _, i_del = ckt_delta.solve()

    ckt_wye = ComplexMNACircuit()
    for idx, vv in enumerate(v3_test, start=1):
        ckt_wye.add_V(f"VT{idx}", f"t{idx}", "0", vv)
    ckt_wye.add_R("t1", "yc", r1_y)
    ckt_wye.add_R("t2", "yc", r2_y)
    ckt_wye.add_R("t3", "yc", r3_y)
    _, i_wye = ckt_wye.solve()

    max_dy_diff = max(abs(i_del[f"VT{k}"].real - i_wye[f"VT{k}"].real) for k in (1, 2, 3))
    assert max_dy_diff < 1.0e-14

    return {
        "star_hub_voltage_v": float(v_hub),
        "clique_edge_count": float(edge_count),
        "star_edge_count": 6.0,
        "max_clique_vs_star_current_err_a": float(max_clique_star_diff),
        "max_delta_vs_wye_current_err_a": float(max_dy_diff),
    }


def mna_ref_b186_06() -> dict[str, float]:
    """
    B186_06 (`Part F`, Theorems T186.26-T186.30):
      - Dual-transconductance gyrator (`Rg1=Rg2=1 kΩ`) + `10 nF` MLCC complex MNA
        synthesizing `L_eq = 10.0 mH`,
      - `V_BE`-canceled complementary PNP-NPN diamond follower MNA (`0.0 V` offset & thermal drift),
      - 3-BJT Wilson current mirror vs 2-BJT mirror Ebers-Moll `β = 100` linear KCL solution
        (`10200/10202 = 0.99980396` vs `100/102 = 0.98039216` -> `100.02x` error suppression).
    """
    # 1. Dual-transconductance gyrator + 10 nF MLCC complex MNA
    rg1, rg2 = 1000.0, 1000.0
    c_mlcc = 10.0e-9
    r_leak = 100.0e6
    ckt_gyr = ComplexMNACircuit()
    ckt_gyr.add_I("0", "p1", 1.0e-3)
    # Port 1: i1 = +(1/Rg1)*v2 ; Port 2: i2 = -(1/Rg2)*v1
    ckt_gyr.add_VCCS("p1", "0", "p2", "0", 1.0 / rg1)
    ckt_gyr.add_VCCS("0", "p2", "p1", "0", 1.0 / rg2)
    ckt_gyr.add_C("p2", "0", c_mlcc)
    ckt_gyr.add_R("p2", "0", r_leak)

    f_test = 10.0e3
    w_test = 2.0 * math.pi * f_test
    vg, _ = ckt_gyr.solve(freq_hz=f_test)
    z_gyr_in = vg["p1"] / 1.0e-3
    l_eq_mh = 1.0e3 * (z_gyr_in.imag / w_test)
    r_eq_ohm = z_gyr_in.real
    assert abs(l_eq_mh - 10.0) < 1.0e-9
    assert abs(r_eq_ohm - (rg1 * rg2 / r_leak)) < 1.0e-11

    # 2. V_BE-canceled complementary follower vs single NPN follower across temperature
    v_in = 2.5
    v_be0 = 0.68
    alpha_t = -2.0e-3
    max_comp_err = 0.0
    v_single_list: list[float] = []
    for dt_k in (-65.0, 0.0, 100.0):
        v_be = v_be0 + alpha_t * dt_k
        # Solve affine nodal system via MNA: V_mid = V_in + V_BE_PNP(T), V_out = V_mid - V_BE_NPN(T)
        ckt_cf = ComplexMNACircuit()
        ckt_cf.add_V("VIN", "nin", "0", v_in)
        ckt_cf.add_V("VBE_PNP", "nmid", "nin", v_be)
        ckt_cf.add_R("nmid", "0", 10.0e3)
        ckt_cf.add_V("VBE_NPN", "nmid", "nout", v_be)
        ckt_cf.add_R("nout", "0", 10.0e3)
        vcf, _ = ckt_cf.solve()
        max_comp_err = max(max_comp_err, abs(vcf["nout"].real - v_in))
        v_single_list.append(v_in - v_be)
    single_follower_drift = max(v_single_list) - min(v_single_list)
    assert max_comp_err < 1.0e-15
    assert abs(single_follower_drift - 0.330) < 1.0e-12

    # 3. 3-BJT Wilson vs 2-BJT Naive Current Mirror Ebers-Moll (beta = 100) Linear Matrix Solve
    beta = 100.0
    i_ref = 1.0e-3

    # 2-BJT mirror unknowns: [I_B, I_out]
    a_2bjt = np.array([[beta, -1.0], [2.0, 1.0]], dtype=np.float64)
    sol_2bjt = la.solve(a_2bjt, np.array([0.0, i_ref], dtype=np.float64))
    ratio_2bjt = float(sol_2bjt[1] / i_ref)

    # 3-BJT Wilson mirror unknowns: [I_B12, I_B3, I_out]
    a_wilson = np.array(
        [
            [0.0, beta, -1.0],
            [beta + 2.0, -(beta + 1.0), 0.0],
            [beta, 1.0, 0.0],
        ],
        dtype=np.float64,
    )
    sol_wilson = la.solve(a_wilson, np.array([0.0, 0.0, i_ref], dtype=np.float64))
    ratio_wilson = float(sol_wilson[2] / i_ref)
    err_2bjt = abs(1.0 - ratio_2bjt)
    err_wilson = abs(1.0 - ratio_wilson)
    suppression_x = err_2bjt / err_wilson

    assert abs(ratio_2bjt - (100.0 / 102.0)) < 1.0e-15
    assert abs(ratio_wilson - (10200.0 / 10202.0)) < 1.0e-15
    assert suppression_x > 100.0

    return {
        "gyrator_synthesized_inductance_mh": float(l_eq_mh),
        "gyrator_equiv_esr_ohm": float(r_eq_ohm),
        "complementary_follower_max_vbe_err_v": float(max_comp_err),
        "single_follower_thermal_drift_v": float(single_follower_drift),
        "mirror_2bjt_gain_beta100": float(ratio_2bjt),
        "mirror_wilson_3bjt_gain_beta100": float(ratio_wilson),
        "wilson_vs_2bjt_error_suppression_x": float(suppression_x),
    }


def mna_ref_b186_07() -> dict[str, float]:
    """
    B186_07 (`Part G`, Theorems T186.31-T186.35):
      - `scipy.linalg.expm` state-space transient solver for critically damped RLC
        (`L = 1 mH, C = 100 nF, R = 2*R0 = 200 Ω` -> `0.00%` overshoot) vs
        underdamped (`R = 5 Ω` -> `> 80%` overshoot),
      - 2-step mid-rail stock precharger (`C_pre = 1.0 uF, V_dd = 5.0 V`:
        `6.25 uJ` 2-step vs `12.5 uJ` 1-step -> exact `50%` heat compression).
    """
    l_f = 1.0e-3
    c_f = 100.0e-9
    v_dd = 5.0
    r0 = math.sqrt(l_f / c_f)  # 100.0 Ω
    assert abs(r0 - 100.0) < 1.0e-12

    def simulate_rlc_step_expm(r_tot: float, dt: float = 0.2e-6, n_steps: int = 1200) -> tuple[float, float]:
        # State x = [v_C - V_dd, i_L]^T, dx/dt = A x
        a_mat = np.array(
            [[0.0, 1.0 / c_f], [-1.0 / l_f, -r_tot / l_f]],
            dtype=np.float64,
        )
        phi = la.expm(a_mat * dt)
        x = np.array([-v_dd, 0.0], dtype=np.float64)
        v_max = 0.0
        for _ in range(n_steps + 1):
            v_c = float(x[0] + v_dd)
            if v_c > v_max:
                v_max = v_c
            x = phi @ x
        overshoot_pct = max(0.0, 100.0 * (v_max - v_dd) / v_dd)
        return v_max, overshoot_pct

    vmax_crit, overshoot_crit_pct = simulate_rlc_step_expm(2.0 * r0)   # R = 200 Ω
    vmax_under, overshoot_under_pct = simulate_rlc_step_expm(5.0)      # R = 5 Ω

    assert overshoot_crit_pct == 0.0
    assert vmax_crit <= v_dd + 1.0e-12
    assert overshoot_under_pct > 80.0

    # 2-step adiabatic stock precharger (C_pre = 1.0 uF, V_dd = 5.0 V, R_sw = 2.0 Ω)
    # State-space matrix exponential decay over discrete intervals
    c_pre = 1.0e-6
    r_sw = 2.0
    a_rc = np.array([[-1.0 / (r_sw * c_pre)]], dtype=np.float64)
    dt_rc = 0.005 * r_sw * c_pre
    phi_rc = float(la.expm(a_rc * dt_rc)[0, 0])

    def integrate_rc_step_loss_expm(delta_v: float, n_steps: int = 8000) -> float:
        dv = delta_v
        e_joule = 0.0
        interval_factor = 0.5 * c_pre * (1.0 - phi_rc * phi_rc)
        for _ in range(n_steps):
            e_joule += (dv * dv) * interval_factor
            dv *= phi_rc
        return e_joule

    e_1step_uj = 1.0e6 * integrate_rc_step_loss_expm(v_dd)
    e_2step_uj = 1.0e6 * (
        integrate_rc_step_loss_expm(0.5 * v_dd) + integrate_rc_step_loss_expm(0.5 * v_dd)
    )

    assert abs(e_1step_uj - 12.5) < 1.0e-10
    assert abs(e_2step_uj - 6.25) < 1.0e-10

    return {
        "rlc_crit_200ohm_vmax_v": float(vmax_crit),
        "rlc_crit_200ohm_overshoot_pct": float(overshoot_crit_pct),
        "rlc_under_5ohm_vmax_v": float(vmax_under),
        "rlc_under_5ohm_overshoot_pct": float(overshoot_under_pct),
        "precharge_1step_loss_uj": float(e_1step_uj),
        "precharge_2step_loss_uj": float(e_2step_uj),
        "precharge_2step_over_1step_ratio": float(e_2step_uj / e_1step_uj),
    }


def mna_ref_b186_08() -> dict[str, float]:
    """
    B186_08 (`Part H`, Theorems T186.36-T186.40):
      - Moore–Shannon `2x2` quad-stock MNA (`1000 Ω` healthy, `25 mW`/part at `10 V`,
        `500 Ω` single-short, `1500 Ω` single-open),
      - Boucherot LC T-tank complex MNA (`L=100 uH, C=10 nF` at `w0=1e6 rad/s`, `Vin=10 V`:
        `|I_load| = 0.100 A` invariant across `100 Ω, 500 Ω, 1 mΩ`, `|I_in(1 mΩ)| < 1e-4 A`),
      - 4-phase quadrature AC neutral current MNA (`|I_neutral| = 0.0 A`).
    """
    r_stock = 1000.0
    v_bus = 10.0

    # 1a. Healthy 2x2 Quad `(R11 || R12) + (R21 || R22)`
    ckt_q_ok = ComplexMNACircuit()
    ckt_q_ok.add_V("VBUS", "ntop", "0", v_bus)
    ckt_q_ok.add_R("ntop", "nmid", r_stock)
    ckt_q_ok.add_R("ntop", "nmid", r_stock)
    ckt_q_ok.add_R("nmid", "0", r_stock)
    ckt_q_ok.add_R("nmid", "0", r_stock)
    vq_ok, iq_ok = ckt_q_ok.solve()
    r_quad_healthy = (v_bus / iq_ok["VBUS"]).real
    v_part = v_bus - vq_ok["nmid"].real
    p_part_mw = 1.0e3 * (v_part * v_part) / r_stock

    # 1b. Single-short fault (R11 shorted -> ntop == nmid)
    ckt_q_sh = ComplexMNACircuit()
    ckt_q_sh.add_V("VBUS", "ntop", "0", v_bus)
    ckt_q_sh.add_R("ntop", "0", r_stock)
    ckt_q_sh.add_R("ntop", "0", r_stock)
    _, iq_sh = ckt_q_sh.solve()
    r_quad_short = (v_bus / iq_sh["VBUS"]).real

    # 1c. Single-open fault (R11 open -> single 1000 Ω in top pair + 1000||1000 in bottom pair)
    ckt_q_op = ComplexMNACircuit()
    ckt_q_op.add_V("VBUS", "ntop", "0", v_bus)
    ckt_q_op.add_R("ntop", "nmid", r_stock)
    ckt_q_op.add_R("nmid", "0", r_stock)
    ckt_q_op.add_R("nmid", "0", r_stock)
    _, iq_op = ckt_q_op.solve()
    r_quad_open = (v_bus / iq_op["VBUS"]).real

    assert abs(r_quad_healthy - 1000.0) < 1.0e-11
    assert abs(p_part_mw - 25.0) < 1.0e-12
    assert abs(r_quad_short - 500.0) < 1.0e-11
    assert abs(r_quad_open - 1500.0) < 1.0e-11

    # 2. Boucherot L-C-L Tank Complex MNA across R_load in {100 Ω, 500 Ω, 1 mΩ}
    l_b = 100.0e-6
    c_b = 10.0e-9
    f0 = 1.0 / (2.0 * math.pi * math.sqrt(l_b * c_b))
    i_loads: dict[float, float] = {}
    i_ins: dict[float, float] = {}
    for r_load in (100.0, 500.0, 1.0e-3):
        ckt_b = ComplexMNACircuit()
        ckt_b.add_V("VIN", "nin", "0", 10.0)
        ckt_b.add_L("nin", "nmid", l_b)
        ckt_b.add_C("nmid", "0", c_b)
        ckt_b.add_L("nmid", "nout", l_b)
        ckt_b.add_R("nout", "0", r_load)
        vb, ib = ckt_b.solve(freq_hz=f0)
        i_loads[r_load] = float(abs(vb["nout"] / r_load))
        i_ins[r_load] = float(abs(ib["VIN"]))
        assert abs(i_loads[r_load] - 0.100) < 1.0e-11
    assert i_ins[1.0e-3] < 1.0e-4

    # 3. 4-Phase Quadrature Balanced AC Bus MNA
    ckt_4ph = ComplexMNACircuit()
    phases = [10.0 + 0.0j, 0.0 + 10.0j, -10.0 + 0.0j, 0.0 - 10.0j]
    for idx, v_ph in enumerate(phases):
        ckt_4ph.add_V(f"VPH{idx}", f"ph{idx}", "0", v_ph)
        ckt_4ph.add_R(f"ph{idx}", "n_neu", 100.0)
    ckt_4ph.add_R("n_neu", "0", 0.1)  # neutral return conductor
    v4, _ = ckt_4ph.solve(freq_hz=50.0)
    i_neutral_a = float(abs(v4["n_neu"] / 0.1))
    assert i_neutral_a < 1.0e-14

    return {
        "quad_healthy_ohm": float(r_quad_healthy),
        "quad_power_per_part_mw": float(p_part_mw),
        "quad_single_short_ohm": float(r_quad_short),
        "quad_single_open_ohm": float(r_quad_open),
        "boucherot_iload_100ohm_a": i_loads[100.0],
        "boucherot_iload_500ohm_a": i_loads[500.0],
        "boucherot_iload_1mohm_a": i_loads[1.0e-3],
        "boucherot_iin_1mohm_short_a": i_ins[1.0e-3],
        "four_phase_neutral_current_a": float(i_neutral_a),
    }


def mna_ref_b186_09() -> dict[str, float]:
    """
    B186_09 (`Part I`, Theorems T186.41-T186.45):
      - Single-SKU `1 kΩ` + `10 nF` Twin-T RC notch complex MNA across frequency
        (`|H(f0)| < 1e-12` at `f0 = 1/(2*pi*R*C) = 15915.494309189535 Hz`, and
        `2.887e-10` / `-190.8 dB` even at 4-decimal truncated `15915.4943 Hz`),
      - Maxwell–Wien AC bridge complex MNA (`|V_diff| < 1e-14 V` across `1k, 10k, 100k Hz`).
    """
    r_s = 1000.0
    c_s = 10.0e-9
    f_notch_exact = 1.0 / (2.0 * math.pi * r_s * c_s)

    # 1. Single-SKU Twin-T (two series 1k + two parallel 10nF; two series 10nF + two parallel 1k)
    ckt_tt = ComplexMNACircuit()
    ckt_tt.add_V("VIN", "nin", "0", 1.0)
    # Low-pass T
    ckt_tt.add_R("nin", "nlp", r_s)
    ckt_tt.add_R("nlp", "nout", r_s)
    ckt_tt.add_C("nlp", "0", c_s)
    ckt_tt.add_C("nlp", "0", c_s)
    # High-pass T
    ckt_tt.add_C("nin", "nhp", c_s)
    ckt_tt.add_C("nhp", "nout", c_s)
    ckt_tt.add_R("nhp", "0", r_s)
    ckt_tt.add_R("nhp", "0", r_s)

    v_tt_exact, _ = ckt_tt.solve(freq_hz=f_notch_exact)
    h_notch_exact = float(abs(v_tt_exact["nout"]))
    v_tt_4dec, _ = ckt_tt.solve(freq_hz=15915.4943)
    h_notch_4dec = float(abs(v_tt_4dec["nout"]))
    v_tt_low, _ = ckt_tt.solve(freq_hz=100.0)
    v_tt_high, _ = ckt_tt.solve(freq_hz=1.0e6)

    assert h_notch_exact < 1.0e-12
    assert h_notch_4dec < 1.0e-9
    assert abs(v_tt_low["nout"]) > 0.999
    assert abs(v_tt_high["nout"]) > 0.997

    # 2. Maxwell–Wien Bridge Complex MNA (Lx = 10 mH, rx = 100 Ω; R2 = R3 = 1 kΩ, R4 = 10 kΩ, C4 = 10 nF)
    l_x, r_x = 10.0e-3, 100.0
    r2, r3 = 1000.0, 1000.0
    r4 = (r2 * r3) / r_x   # 10 kΩ
    c4 = l_x / (r2 * r3)   # 10 nF

    ckt_mw = ComplexMNACircuit()
    ckt_mw.add_V("VEXC", "nsrc", "0", 10.0)
    ckt_mw.add_R("nsrc", "nx_mid", r_x)
    ckt_mw.add_L("nx_mid", "na", l_x)
    ckt_mw.add_R("na", "0", r2)
    ckt_mw.add_R("nsrc", "nb", r3)
    ckt_mw.add_R("nb", "0", r4)
    ckt_mw.add_C("nb", "0", c4)

    vdiff_by_freq: dict[str, float] = {}
    for f_hz, label in ((1.0e3, "1khz"), (10.0e3, "10khz"), (100.0e3, "100khz")):
        vmw, _ = ckt_mw.solve(freq_hz=f_hz)
        vdiff = float(abs(vmw["na"] - vmw["nb"]))
        vdiff_by_freq[label] = vdiff
        assert vdiff < 1.0e-14

    return {
        "twin_t_f0_hz": float(f_notch_exact),
        "twin_t_mag_at_f0": float(h_notch_exact),
        "twin_t_mag_at_rounded_15915_4943hz": float(h_notch_4dec),
        "twin_t_mag_100hz": float(abs(v_tt_low["nout"])),
        "twin_t_mag_1mhz": float(abs(v_tt_high["nout"])),
        "maxwell_wien_vdiff_1khz_v": vdiff_by_freq["1khz"],
        "maxwell_wien_vdiff_10khz_v": vdiff_by_freq["10khz"],
        "maxwell_wien_vdiff_100khz_v": vdiff_by_freq["100khz"],
    }


def mna_ref_b186_10() -> dict[str, float]:
    """
    B186_10 (`Part J`, Theorems T186.46-T186.50):
      End-to-end 4-stage COTS-stock transceiver front-end complex MNA (`R0 = 100 Ω`)
      matching `B186_10_grand_onego_categorical_stock_synthesized_transceiver_cots.cir`:
        - Stage 1: Bridged-T `100 Ω` matched `1/2` attenuator (`4 x 100 Ω` stock resistors),
        - Stage 2: ESR-pre-absorbed Zobel `100.00 Ω` constant-resistance diplexer
          (`L_z = 100 uH, r_Lz = 2.0 Ω, R_padL = 98.0 Ω`; `C_z = 10 nF, r_Cz = 0.5 Ω, R_padC = 99.5 Ω`),
        - Stage 3: High-gain Lin pre-buffer (`A_OL = 3500`, `R_in = 2 MΩ`, `R_out = 0.5 Ω`)
          driving the single-SKU `1 kΩ / 10 nF` (`r_C = 0.01 Ω` ESR) Twin-T `15.9155 kHz`
          interference blocker + Lin output buffer,
        - Stage 4: `2x2` Moore–Shannon Quad-Stock `100.00 Ω` self-healing load
          (`4 x 100 Ω` stock resistors with cross-tie: `R_eq = 100.0 Ω`, `4.000x` derating).
    """
    r0 = 100.0
    ckt = ComplexMNACircuit()

    # 100 Ω antenna/line port (Vs = 2.0 V through R_src = 100 Ω -> V(n_in) = 1.000 V under 100 Ω match)
    ckt.add_V("VANT", "nvs_in", "0", 2.0)
    ckt.add_R("nvs_in", "n_in", r0)

    # Stage 1: Bridged-T 100 Ω matched 1/2 attenuator (n_in -> n_att)
    ckt.add_R("n_in", "n_btm", r0)
    ckt.add_R("n_btm", "n_att", r0)
    ckt.add_R("n_in", "n_att", r0)
    ckt.add_R("n_btm", "0", r0)

    # Stage 2: ESR-pre-absorbed Zobel 100.00 Ω constant-resistance diplexer at n_att
    ckt.add_L("n_att", "nlz_d", 100.0e-6)
    ckt.add_R("nlz_d", "npadl", 2.0)
    ckt.add_R("npadl", "0", 98.0)
    ckt.add_C("n_att", "ncz_d", 10.0e-9)
    ckt.add_R("ncz_d", "npadc", 0.5)
    ckt.add_R("npadc", "0", 99.5)

    # Stage 3A: Small-signal MNA stamp of discrete Lin unity-gain pre-buffer (n_att -> n_tt_in)
    r_id_buf = 2.0e6
    a_ol_buf = 3500.0
    r_out_buf = 0.5
    gm_buf = a_ol_buf / r_out_buf
    ckt.add_R("n_att", "n_tt_in", r_id_buf)
    ckt.add_VCCS("0", "n_tt_in", "n_att", "n_tt_in", gm_buf)
    ckt.add_R("n_tt_in", "0", r_out_buf)

    # Stage 3B: Single-SKU 1 kΩ + 10 nF (r_C = 0.01 Ω ESR) Twin-T 15.9155 kHz interference blocker
    ckt.add_R("n_tt_in", "n_tt_ml", 1000.0)
    ckt.add_R("n_tt_ml", "n_buf_in", 1000.0)
    ckt.add_C("n_tt_ml", "n_ttc3a", 10.0e-9)
    ckt.add_R("n_ttc3a", "0", 0.01)
    ckt.add_C("n_tt_ml", "n_ttc3b", 10.0e-9)
    ckt.add_R("n_ttc3b", "0", 0.01)

    ckt.add_C("n_tt_in", "n_ttc1", 10.0e-9)
    ckt.add_R("n_ttc1", "n_tt_mh", 0.01)
    ckt.add_C("n_tt_mh", "n_ttc2", 10.0e-9)
    ckt.add_R("n_ttc2", "n_buf_in", 0.01)
    ckt.add_R("n_tt_mh", "0", 1000.0)
    ckt.add_R("n_tt_mh", "0", 1000.0)

    # Stage 3C: Small-signal MNA stamp of discrete Lin push-pull output buffer (n_buf_in -> n_load)
    ckt.add_R("n_buf_in", "n_load", r_id_buf)
    ckt.add_VCCS("0", "n_load", "n_buf_in", "n_load", gm_buf)
    ckt.add_R("n_load", "0", r_out_buf)

    # Stage 4: 2x2 Moore–Shannon Quad-Stock 100.00 Ω self-healing load with cross-tie ammeter
    ckt.add_V("VAM_LOAD", "n_load", "n_ms_top", 0.0)
    ckt.add_R("n_ms_top", "n_ms_midL", r0)
    ckt.add_R("n_ms_top", "n_ms_midR", r0)
    ckt.add_V("VAM_LTIE", "n_ms_midL", "n_ms_midR", 0.0)
    ckt.add_R("n_ms_midL", "0", r0)
    ckt.add_R("n_ms_midR", "0", r0)

    f_notch = 15915.4943
    v_pb_low, i_pb_low = ckt.solve(freq_hz=100.0)
    v_pb_hi, i_pb_hi = ckt.solve(freq_hz=1.0e6)
    v_nt, i_nt = ckt.solve(freq_hz=f_notch)

    zin_low = float(abs(v_pb_low["n_in"] / i_pb_low["VANT"]))
    zin_hi = float(abs(v_pb_hi["n_in"] / i_pb_hi["VANT"]))
    zin_notch = float(abs(v_nt["n_in"] / i_nt["VANT"]))

    gain_low = float(abs(v_pb_low["n_load"] / v_pb_low["n_in"]))
    gain_hi = float(abs(v_pb_hi["n_load"] / v_pb_hi["n_in"]))
    gain_notch = float(abs(v_nt["n_load"] / v_nt["n_in"]))
    notch_rej_db = -20.0 * math.log10(gain_notch + 1.0e-18)

    # Verify 2x2 Moore–Shannon load impedance = 100.0 Ω, 4.000x power derating, and 0.0 A tie current
    i_load_low = abs(i_pb_low["VAM_LOAD"])
    r_load_eq = float(abs(v_pb_low["n_ms_top"]) / i_load_low)
    p_load_tot = 0.5 * abs(v_pb_low["n_ms_top"]) * i_load_low
    v_rl11 = abs(v_pb_low["n_ms_top"] - v_pb_low["n_ms_midL"])
    p_rl11 = 0.5 * (v_rl11 * v_rl11) / r0
    load_derating_x = float(p_load_tot / p_rl11)
    i_tie_a = float(abs(i_pb_low["VAM_LTIE"]))

    assert abs(zin_low - 100.0) < 0.02
    assert abs(zin_hi - 100.0) < 0.02
    assert abs(zin_notch - 100.0) < 0.02
    assert abs(gain_low - 0.5) < 1.5e-3
    assert abs(gain_hi - 0.5) < 2.5e-3
    assert notch_rej_db > 60.0
    assert abs(r_load_eq - 100.0) < 1.0e-11
    assert abs(load_derating_x - 4.0) < 1.0e-11
    assert i_tie_a < 1.0e-15

    return {
        "frontend_zin_100hz_ohm": zin_low,
        "frontend_zin_1mhz_ohm": zin_hi,
        "frontend_zin_notch_15915hz_ohm": zin_notch,
        "frontend_passband_gain_100hz": gain_low,
        "frontend_passband_gain_1mhz": gain_hi,
        "frontend_notch_gain_15915hz": gain_notch,
        "frontend_notch_rejection_db": float(notch_rej_db),
        "frontend_quad_load_req_ohm": r_load_eq,
        "frontend_quad_load_derating_x": load_derating_x,
        "frontend_quad_load_itie_a": i_tie_a,
    }


ALL_MNA_REFERENCE_SOLVERS: dict[str, Callable[[], dict[str, float]]] = {
    "B186_01": mna_ref_b186_01,
    "B186_02": mna_ref_b186_02,
    "B186_03": mna_ref_b186_03,
    "B186_04": mna_ref_b186_04,
    "B186_05": mna_ref_b186_05,
    "B186_06": mna_ref_b186_06,
    "B186_07": mna_ref_b186_07,
    "B186_08": mna_ref_b186_08,
    "B186_09": mna_ref_b186_09,
    "B186_10": mna_ref_b186_10,
}


def run_all_pack_79_mna_references() -> dict[str, dict[str, float]]:
    """Executes all 10 independent `scipy.linalg` MNA & ODE state-space reference solvers."""
    return {bench_id: solver() for bench_id, solver in ALL_MNA_REFERENCE_SOLVERS.items()}


HERE = Path(__file__).resolve().parent
PACK_DIR = HERE / "pack_79_m186_categorical_stock_oneshot"
if not PACK_DIR.exists():
    PACK_DIR = HERE / "pack_79_m186_categorical_stock_oneshot_spice"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_79_m186_categorical_stock_oneshot"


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


def main() -> None:
    assert PACK_DIR.is_dir(), f"Pack 79 netlist directory not found: {PACK_DIR}"
    cir_files = sorted(PACK_DIR.glob("B186_*.cir"))
    assert len(cir_files) == 10, f"Expected 10 Pack 79 netlists, found {len(cir_files)}"

    mna_refs = run_all_pack_79_mna_references()
    assert len(mna_refs) == 10

    summary: dict[str, Any] = {}
    for cpath in cir_files:
        bench_id = "_".join(cpath.name.split("_")[:2])  # B186_01 .. B186_10
        metrics = run_ngspice_netlist(cpath)
        summary[cpath.name] = build_pack_summary_entry(
            cpath=cpath,
            metrics=metrics,
            mna_cross_verification=mna_refs[bench_id],
        )

    netlists = [c.name for c in cir_files]

    # B186_01 Assertions: T186.1-T186.5 4-Stage Zobel Bridged-T vs Naive Divider & Symmetric Lattice All-Pass
    m01 = summary[netlists[0]]["metrics"]
    r01 = mna_refs["B186_01"]
    assert abs(m01["RESULT_B186_01_ZOBEL_ZIN_OHM"] - 100.0) < 1.0e-9
    assert abs(m01["RESULT_B186_01_ZOBEL_V4_OUT_V"] - r01["bridged_t_4stage_vout_10v_v"]) < 1.0e-5
    assert abs(m01["RESULT_B186_01_NAIVE_V4_OUT_V"] - r01["naive_4stage_vout_10v_v"]) < 1.0e-5
    assert m01["RESULT_B186_01_NAIVE_LOADING_ERR_PCT"] > 73.0
    assert abs(m01["RESULT_B186_01_LATTICE_GAIN_100KHZ"] - 1.0) < 1.0e-6
    assert abs(m01["RESULT_B186_01_LATTICE_ZIN_RE_100KHZ_OHM"] - 100.0) < 1.0e-6

    # B186_02 Assertions: T186.6-T186.10 Single-SKU Euclidean Cauer, E12 Vernier & 6-Bit R-2R DAC
    m02 = summary[netlists[1]]["metrics"]
    r02 = mna_refs["B186_02"]
    assert abs(m02["RESULT_B186_02_CAUER_FIB1_13_8_OHM"] - r02["cauer_1_1_1_1_2_6res_ohm"]) < 1.0e-6
    assert abs(m02["RESULT_B186_02_CAUER_FIB2_21_13_OHM"] - r02["cauer_1_1_1_1_1_2_7res_ohm"]) < 1.0e-2
    assert m02["RESULT_B186_02_VERNIER_SHIFT_PCT"] < 0.08
    assert abs(m02["RESULT_B186_02_R2R_6BIT_CODE42_V"] - r02["r2r_6bit_code42_vout_v"]) < 1.0e-6
    assert abs(m02["RESULT_B186_02_R2R_6BIT_RTH_OHM"] - 1000.0) < 1.0e-6

    # B186_03 Assertions: T186.11-T186.15 All-Frequency Lossy-LC ESR Pre-Absorption, RC Probe & 4-Wire Kelvin
    m03 = summary[netlists[2]]["metrics"]
    r03 = mna_refs["B186_03"]
    assert abs(m03["RESULT_B186_03_ZOBEL_ZMAG_100HZ_OHM"] - 100.0) < 1.0e-6
    assert abs(m03["RESULT_B186_03_ZOBEL_ZMAG_159KHZ_OHM"] - 100.0) < 1.0e-6
    assert abs(m03["RESULT_B186_03_ZOBEL_ZMAG_10MHZ_OHM"] - 100.0) < 1.0e-6
    assert m03["RESULT_B186_03_RAWLC_RESONANT_SPIKE_OHM"] > 440.0
    assert abs(m03["RESULT_B186_03_PROBE_COMP_GAIN_10MHZ"] - 0.1) < 1.0e-6
    assert m03["RESULT_B186_03_PROBE_UNCOMP_GAIN_10MHZ"] < 0.025
    assert abs(m03["RESULT_B186_03_KELVIN_4W_SENSE_V"] - r03["kelvin_4wire_sense_v"]) < 1.0e-9

    # B186_04 Assertions: T186.16-T186.20 Weil 2-Jet 84.05x Cheap 5% Stock Power Shielding & Drift Invariance
    m04 = summary[netlists[3]]["metrics"]
    assert abs(m04["RESULT_B186_04_SHIELD_FACTOR_5PCT_X"] - 84.05) < 1.0e-3
    assert abs(m04["RESULT_B186_04_SHIELD_FACTOR_10PCT_X"] - 44.10) < 1.0e-3
    assert m04["RESULT_B186_04_REL_ERR_5PCT_PCT"] < 0.06
    assert m04["RESULT_B186_04_DIV_DRIFT15PCT_SHIFT_V"] < 1.0e-12
    assert m04["RESULT_B186_04_BRIDGE_TRACK8PCT_NULL_V"] < 1.0e-12

    # B186_05 Assertions: T186.21-T186.25 Kron 6-Pin 15->6 Resistor Clique-to-Star Compression & Delta-Wye
    m05 = summary[netlists[4]]["metrics"]
    assert m05["RESULT_B186_05_MAX_PIN_CURRENT_ERR_A"] < 1.0e-14
    assert abs(m05["RESULT_B186_05_BOM_COMPRESSION_15_TO_6_X"] - 2.5) < 1.0e-9
    assert m05["RESULT_B186_05_DELTA_WYE_CURRENT_ERR_SUM_A"] < 1.0e-14
    assert abs(m05["RESULT_B186_05_DELTA_WYE_AREA_REDUCTION_X"] - 3.0) < 1.0e-9

    # B186_06 Assertions: T186.26-T186.30 Active 2N3904/2N3906+MLCC Gyrator, Diode-BJT Follower & Wilson Mirror
    m06 = summary[netlists[5]]["metrics"]
    assert 95.0 < m06["RESULT_B186_06_GYR_LEQ_MEAS_MH"] < 108.0
    assert m06["RESULT_B186_06_GYR_MAX_PHASE_DEG"] > 70.0
    assert m06["RESULT_B186_06_FOLLOWER_OFFSET_COMP_MV"] < 15.0
    assert m06["RESULT_B186_06_FOLLOWER_CANCELLATION_X"] > 50.0
    assert m06["RESULT_B186_06_MIRROR_WILSON_ERR_PCT"] < 0.15
    assert m06["RESULT_B186_06_MIRROR_WILSON_SUPPRESSION_X"] > 15.0

    # B186_07 Assertions: T186.31-T186.35 Brune Critical Damping (0% Overshoot), 2-Step Precharge & Flyback Clamp
    m07 = summary[netlists[6]]["metrics"]
    assert m07["RESULT_B186_07_CRIT_OVERSHOOT_PCT"] < 0.05
    assert m07["RESULT_B186_07_NAIVE_OVERSHOOT_PCT"] > 90.0
    assert abs(m07["RESULT_B186_07_2STEP_HEAT_SAVING_PCT"] - 50.0) < 0.05
    assert m07["RESULT_B186_07_FLYBACK_CLAMPED_VMAX_V"] < 25.0
    assert m07["RESULT_B186_07_FLYBACK_UNCLAMPED_VMAX_V"] > 500.0

    # B186_08 Assertions: T186.36-T186.40 Moore-Shannon 2x2 Quad-Stock Fault Survival, Boucherot & 4-Phase Extinction
    m08 = summary[netlists[7]]["metrics"]
    assert abs(m08["RESULT_B186_08_MS_REQ_HEALTHY_OHM"] - 1000.0) < 1.0e-6
    assert abs(m08["RESULT_B186_08_MS_DERATING_X"] - 4.0) < 1.0e-6
    assert 499.0 < m08["RESULT_B186_08_MS_REQ_SHORT_OHM"] < 501.0
    assert abs(m08["RESULT_B186_08_MS_REQ_OPEN_OHM"] - 1500.0) < 1.0e-3
    assert m08["RESULT_B186_08_BOUCH_FIREWALL_SUPP_PCT"] > 99.9
    assert m08["RESULT_B186_08_4PHASE_INEUTRAL_AC_A"] < 1.0e-14

    # B186_09 Assertions: T186.41-T186.45 Single-SKU Twin-T >100 dB Notch & Maxwell-Wien All-Frequency Bridge
    m09 = summary[netlists[8]]["metrics"]
    assert m09["RESULT_B186_09_TWINT_NOTCH_REJ_DB"] > 100.0
    assert m09["RESULT_B186_09_TWINT_GAIN_100HZ"] > 0.999
    assert m09["RESULT_B186_09_TWINT_GAIN_1MHZ"] > 0.997
    assert m09["RESULT_B186_09_MW_NULL_1KHZ_V"] < 1.0e-13
    assert m09["RESULT_B186_09_MW_NULL_10KHZ_V"] < 1.0e-13
    assert m09["RESULT_B186_09_MW_NULL_100KHZ_V"] < 1.0e-13

    # B186_10 Assertions: T186.46-T186.50 Grand One-Go 5-Stage Synthesized Transceiver Capstone
    m10 = summary[netlists[9]]["metrics"]
    assert m10["RESULT_B186_10_DC_OFFSET_MV"] < 15.0
    assert abs(m10["RESULT_B186_10_ZIN_PASS_OHM"] - 100.0) < 0.05
    assert abs(m10["RESULT_B186_10_ZIN_AT_NOTCH_OHM"] - 100.0) < 0.05
    assert abs(m10["RESULT_B186_10_PASSBAND_GAIN"] - 0.5) < 2.0e-3
    assert m10["RESULT_B186_10_NOTCH_REJ_DB"] > 100.0
    assert abs(m10["RESULT_B186_10_LOAD_REQ_OHM"] - 100.0) < 1.0e-3
    assert abs(m10["RESULT_B186_10_LOAD_DERATING_X"] - 4.0) < 1.0e-3

    summary_out = Path("/tmp/pack_79_summary.json")
    summary_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    total_cots = sum(item["cots_device_count"] for item in summary.values())
    totals_by_type: dict[str, int] = {}
    for item in summary.values():
        for k, v in item["cots_device_breakdown"].items():
            totals_by_type[k] = totals_by_type.get(k, 0) + v
    print(
        f"PACK 79 COTS NGSPICE-39 + SCIPY.LINALG MNA: 10/10 PASS "
        f"(100% PHYSICAL_COTS, {total_cots} COTS devices {totals_by_type}, 0 B/E/G/H/F/S/W cards)"
    )


if __name__ == "__main__":
    main()
