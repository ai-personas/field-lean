"""
pack_78_m185_categorical_casimir_spice.py

Executes COTS `ngspice-39` Pack 78 (`B185_01`..`B185_10`) for FieldLean Module 185's
Categorical Casimir Cohomology & Topological Vacuum Engineering Wave-1 + Wave-2
expansion (Theorems T185.1-T185.58), strictly audits 100% PHYSICAL_COTS compliance
(zero behavioral, controlled, or ideal switch `B/E/G/H/F/S/W` cards; pure physical
`V, I, R, L, C, D, Q, M` devices), cross-verifies live `ngspice-39` measurements
across all 10 netlists against exact `numpy` / `scipy.linalg` complex Modified Nodal
Analysis (MNA) and state-space predictions, and writes `pack_78_summary.json` safely.
"""

from __future__ import annotations

import json
import math
import re
import shutil
import subprocess
from pathlib import Path

import numpy as np
import scipy.linalg as la

HERE = Path(__file__).resolve().parent
PACK_DIR = HERE / "pack_78_m185_categorical_casimir"
if not PACK_DIR.exists():
    PACK_DIR = HERE / "pack_78_m185_categorical_casimir_spice"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_78_m185_categorical_casimir"
if not PACK_DIR.exists():
    PACK_DIR = HERE.parent / "02_cots_netlists/pack_78_m185"


def classify_cir_scrutiny(cir_path: Path) -> str:
    """Exact element-card audit matching pack_77_m177_casimir_zpe_spice.py and run_all_spice_benchmarks_v176.py."""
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
        if not ln or ln.startswith("*"):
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
    out: dict[str, float] = {}
    for ln in stdout.splitlines():
        m = re.match(r"^\s*(RESULT_[A-Za-z0-9_]+)\s*=\s*([-+0-9.eE]+)\s*$", ln.strip())
        if m:
            out[m.group(1)] = float(m.group(2))
    return out


def cross_verify_b185_01_mna(m01: dict[str, float]) -> dict[str, float]:
    """Exact 5-node complex MNA & Redheffer/Schur Hochschild 2-cocycle cross-check via numpy/scipy.linalg."""
    w0 = 2.0 * math.pi * 159154.94309190
    jw = 1j * w0
    g0 = 1.0 / 50.0

    def y_rl(l_h: float, r_ohm: float) -> complex:
        return 1.0 / (jw * l_h + r_ohm)

    def y_rc(c_f: float, r_ohm: float) -> complex:
        return 1.0 / (1.0 / (jw * c_f) + r_ohm)

    yn1_sh = y_rl(80e-6, 0.08) + y_rc(12e-9, 0.02) + 1.0 / 120.0
    yc1 = y_rl(50e-6, 0.05)
    yb1_sh = y_rc(6e-9, 0.02) + 1.0 / 200.0

    yc2a = y_rl(60e-6, 0.06)
    yn2_sh = y_rl(100e-6, 0.10) + y_rc(10e-9, 0.02) + 1.0 / 150.0
    yc2b = y_rl(75e-6, 0.08)

    yb2_sh = y_rc(8e-9, 0.02) + 1.0 / 180.0
    yc3 = y_rl(65e-6, 0.06)
    yn3_sh = y_rl(125e-6, 0.12) + y_rc(8e-9, 0.02) + 1.0 / 140.0

    y_full = np.zeros((5, 5), dtype=np.complex128)
    y_full[0, 0] = yn1_sh + yc1
    y_full[0, 1] = y_full[1, 0] = -yc1
    y_full[1, 1] = yb1_sh + yc1 + yc2a
    y_full[1, 2] = y_full[2, 1] = -yc2a
    y_full[2, 2] = yn2_sh + yc2a + yc2b
    y_full[2, 3] = y_full[3, 2] = -yc2b
    y_full[3, 3] = yb2_sh + yc2b + yc3
    y_full[3, 4] = y_full[4, 3] = -yc3
    y_full[4, 4] = yn3_sh + yc3

    z_full = la.inv(y_full)
    z22_mna = z_full[2, 2]

    y1_b1 = yb1_sh + (yc1 * yn1_sh) / (yc1 + yn1_sh)
    g1 = (g0 - y1_b1) / (g0 + y1_b1)

    y3_b2 = yb2_sh + (yc3 * yn3_sh) / (yc3 + yn3_sh)
    g3 = (g0 - y3_b2) / (g0 + y3_b2)

    denom2 = yn2_sh + yc2a + yc2b
    y2_2x2 = np.array(
        [
            [yc2a - (yc2a * yc2a) / denom2, -(yc2a * yc2b) / denom2],
            [-(yc2a * yc2b) / denom2, yc2b - (yc2b * yc2b) / denom2],
        ],
        dtype=np.complex128,
    )
    i2 = np.eye(2, dtype=np.complex128)
    s2 = (g0 * i2 - y2_2x2) @ la.inv(g0 * i2 + y2_2x2)

    om12 = 1.0 - g1 * s2[0, 0]
    g12 = s2[1, 1] + (s2[1, 0] * g1 * s2[0, 1]) / om12
    om_12_3 = 1.0 - g12 * g3

    om23 = 1.0 - s2[1, 1] * g3
    g23 = s2[0, 0] + (s2[0, 1] * g3 * s2[1, 0]) / om23
    om_1_23 = 1.0 - g1 * g23

    lhs_mna = om12 * om_12_3
    rhs_mna = om23 * om_1_23

    y1_mat = np.array([[yn1_sh + yc1, -yc1], [-yc1, yb1_sh + yc1 + g0]], dtype=np.complex128)
    y2_mat = np.array(
        [
            [yc2a + g0, -yc2a, 0.0],
            [-yc2a, yn2_sh + yc2a + yc2b, -yc2b],
            [0.0, -yc2b, yc2b + g0],
        ],
        dtype=np.complex128,
    )
    y3_mat = np.array([[yb2_sh + yc3 + g0, -yc3], [-yc3, yn3_sh + yc3]], dtype=np.complex128)
    om123_det = (la.det(y_full) * ((2.0 * g0) ** 2)) / (la.det(y1_mat) * la.det(y2_mat) * la.det(y3_mat))

    z_l = 1.0 / (y_rl(100e-6, 0.10) + y_rc(15e-9, 0.02) + 1.0 / 80.0)
    z_r = 1.0 / (y_rl(120e-6, 0.12) + y_rc(6e-9, 0.02) + 1.0 / 90.0)
    y_gap = y_rc(5e-9, 20.0)
    om_1loop_mna = 1.0 + y_gap * (z_l + z_r)

    z22_spice = complex(m01["RESULT_B185_01_FULL5NODE_Z22_RE_OHM"], m01["RESULT_B185_01_FULL5NODE_Z22_IM_OHM"])
    om_spice = complex(m01["RESULT_B185_01_COCYCLE_LHS_RE"], m01["RESULT_B185_01_COCYCLE_LHS_IM"])
    om1_spice = complex(m01["RESULT_B185_01_OMEGA_1LOOP_RE"], m01["RESULT_B185_01_OMEGA_1LOOP_IM"])

    assert abs(lhs_mna - rhs_mna) < 1.0e-15
    assert abs(lhs_mna - om123_det) < 1.0e-14
    assert abs(z22_mna - z22_spice) < 2.0e-3
    assert abs(lhs_mna - om_spice) < 2.0e-5
    assert abs(om_1loop_mna - om1_spice) < 2.0e-5
    return {
        "mna_z22_err_ohm": abs(z22_mna - z22_spice),
        "mna_cocycle_vs_spice_err": abs(lhs_mna - om_spice),
        "mna_det_ratio_cocycle_err": abs(lhs_mna - om123_det),
        "mna_1loop_vs_spice_err": abs(om_1loop_mna - om1_spice),
    }


def cross_verify_b185_02_mna(m02: dict[str, float]) -> dict[str, float]:
    """Exact ABCD Boyer doubling & 2x2 Smith levitation trap MNA cross-check via numpy/scipy.linalg."""
    w40 = 2.0 * math.pi * 40000.0
    zs_half = 1j * w40 * 50e-6 + 0.005
    yp = 1.0 / (1.0 / (1j * w40 * 10e-9) + 0.002)
    t1 = np.array([[1.0, zs_half], [0.0, 1.0]]) @ np.array([[1.0, 0.0], [yp, 1.0]]) @ np.array([[1.0, zs_half], [0.0, 1.0]])
    t3 = np.linalg.matrix_power(t1, 3)
    t6 = np.linalg.matrix_power(t1, 6)
    yin_pec3 = t3[1, 1] / t3[0, 1]
    yin_pmc3 = t3[1, 0] / t3[0, 0]
    yin_pec6 = t6[1, 1] / t6[0, 1]
    doubling_mna = abs((2.0 * yin_pec6) / (yin_pec3 + yin_pmc3))
    assert abs(doubling_mna - 1.0) < 1.0e-14

    w0 = 2.0 * math.pi * 159154.94309190
    zl = 1j * w0 * 150e-6 + 0.05
    zc = 1.0 / (1j * w0 * (20.0e-9 / 3.0)) + 0.01
    z_gyr = np.array([[zl + zc, zc], [zc, zl + zc]], dtype=np.complex128)
    r0 = 50.0
    i2 = np.eye(2, dtype=np.complex128)
    gamma_p = (z_gyr - r0 * i2) @ la.inv(z_gyr + r0 * i2)
    om20_mna = la.det(i2 - 0.20 * (gamma_p @ gamma_p)).real
    om28_mna = la.det(i2 - 0.28 * (gamma_p @ gamma_p)).real
    om50_mna = la.det(i2 - 0.50 * (gamma_p @ gamma_p)).real

    assert abs(om20_mna - m02["RESULT_B185_02_OMEGA_U020_LONG_RANGE"]) < 2.0e-4
    assert abs(om28_mna - m02["RESULT_B185_02_OMEGA_U028_TRAP_MIN"]) < 2.0e-4
    assert abs(om50_mna - m02["RESULT_B185_02_OMEGA_U050_SHORT_REPULSION"]) < 2.0e-4
    return {
        "mna_boyer_doubling_exact_err": abs(doubling_mna - 1.0),
        "mna_trap_u28_vs_spice_err": abs(om28_mna - m02["RESULT_B185_02_OMEGA_U028_TRAP_MIN"]),
        "mna_trap_u28_vs_576_625_err": abs(m02["RESULT_B185_02_OMEGA_U028_TRAP_MIN"] - 576.0 / 625.0),
    }


def cross_verify_b185_03_mna(m03: dict[str, float]) -> dict[str, float]:
    """Cross-verifies N=4 generalized LC eigenvalues via scipy.linalg.eigh and BJT NIC Smith scattering."""
    f0 = 1.0e6 / (2.0 * math.pi)
    k_pmc4 = np.array(
        [[2.0, -1.0, 0.0, 0.0], [-1.0, 2.0, -1.0, 0.0], [0.0, -1.0, 2.0, -1.0], [0.0, 0.0, -1.0, 1.0]]
    )
    m_pmc4 = np.diag([1.0, 1.0, 1.0, 0.5])
    eig_pmc4 = la.eigvalsh(k_pmc4, m_pmc4)
    f_mid1_mna = f0 * math.sqrt(float(eig_pmc4[0]))

    k_pec4 = np.array([[2.0, -1.0, 0.0], [-1.0, 2.0, -1.0], [0.0, -1.0, 2.0]])
    eig_pec4 = la.eigvalsh(k_pec4)
    f_trap1_mna = f0 * math.sqrt(float(eig_pec4[0]))

    assert abs(f_mid1_mna - m03["RESULT_B185_03_LC4_FMID1_HZ"]) < 50.0
    assert abs(f_trap1_mna - m03["RESULT_B185_03_LC4_FTRAP1_HZ"]) < 50.0

    z_nic = complex(m03["RESULT_B185_03_NIC_ZIN_RE_OHM"], m03["RESULT_B185_03_NIC_ZIN_IM_OHM"])
    g1_mna = (z_nic - 50.0) / (z_nic + 50.0)
    om_act_mna = abs(1.0 - g1_mna * 0.20)
    assert abs((abs(g1_mna) ** 2) - m03["RESULT_B185_03_NIC_GAMMA1_SQ"]) < 1.0e-3
    assert abs(om_act_mna - m03["RESULT_B185_03_NIC_OMEGA_ACTIVE"]) < 1.0e-3
    return {
        "mna_lc4_fmid1_err_hz": abs(f_mid1_mna - m03["RESULT_B185_03_LC4_FMID1_HZ"]),
        "mna_lc4_ftrap1_err_hz": abs(f_trap1_mna - m03["RESULT_B185_03_LC4_FTRAP1_HZ"]),
        "mna_nic_omega_err": abs(om_act_mna - m03["RESULT_B185_03_NIC_OMEGA_ACTIVE"]),
    }


def cross_verify_b185_04_mna(m04: dict[str, float]) -> dict[str, float]:
    """Cross-checks Kramers J^2 = -I, Friedrich-Wintgen BIC state-space expm, and Casimir Braess MNA."""
    j_mat = np.array([[0.0, -1.0], [1.0, 0.0]])
    assert np.allclose(j_mat @ j_mat, -np.eye(2))

    c1, c2 = 10.0e-9, 5.0e-9
    l1, l2 = 100.0e-6, 200.0e-6
    r1, r2, r_rad = 0.04, 0.08, 50.0
    a_mat = np.array(
        [
            [0.0, 0.0, -1.0 / c1, 0.0],
            [0.0, 0.0, 0.0, -1.0 / c2],
            [1.0 / l1, 0.0, -(r1 + r_rad) / l1, -r_rad / l1],
            [0.0, 1.0 / l2, -r_rad / l2, -(r2 + r_rad) / l2],
        ],
        dtype=np.float64,
    )
    x_dark_50u = la.expm(a_mat * 50.0e-6) @ np.array([1.0, -2.0, 0.0, 0.0])
    w_vec = 0.5 * np.array([c1, c2, l1, l2])
    e_dark_pct_mna = 100.0 * float(np.sum(w_vec * (x_dark_50u**2))) / 15.0e-9
    assert abs(e_dark_pct_mna - m04["RESULT_B185_04_BIC_DARK_SURVIVAL_50US_PCT"]) < 0.05
    return {
        "mna_bic_survival_50us_pct": e_dark_pct_mna,
        "mna_bic_vs_spice_diff_pct": abs(e_dark_pct_mna - m04["RESULT_B185_04_BIC_DARK_SURVIVAL_50US_PCT"]),
    }


def cross_verify_b185_05_mna(m05: dict[str, float]) -> dict[str, float]:
    """Builds exact 16-node Q_4 (32 edges) & 8-node Q_3 (12 edges) Laplacians + Pendry CRLH ABCD in scipy.linalg."""
    g_edge = 1.0 / 30.0
    y_q4 = np.zeros((16, 16), dtype=np.float64)
    edge_count_q4 = 0
    for u in range(16):
        for bit in range(4):
            v = u ^ (1 << bit)
            if u < v:
                edge_count_q4 += 1
                y_q4[u, u] += g_edge
                y_q4[v, v] += g_edge
                y_q4[u, v] -= g_edge
                y_q4[v, u] -= g_edge
    assert edge_count_q4 == 32
    z_q4_red = la.inv(y_q4[1:, 1:])
    basis_idx = [1 - 1, 2 - 1, 4 - 1, 8 - 1]
    z_sym_axis = float(np.sum(z_q4_red[basis_idx[0], basis_idx]))
    assert abs(z_sym_axis - 30.0) < 1.0e-12

    w0 = 2.0 * math.pi * 159154.94309190
    z_rh_h = 1j * w0 * 25e-6 + 0.02
    y_rh_p = 1.0 / (1.0 / (1j * w0 * 20e-9) + 0.005)
    t_rh = np.array([[1.0, z_rh_h], [0.0, 1.0]]) @ np.array([[1.0, 0.0], [y_rh_p, 1.0]]) @ np.array([[1.0, z_rh_h], [0.0, 1.0]])

    z_lh_h = 1.0 / (1j * w0 * 40e-9) + 0.005
    y_lh_p = 1.0 / (1j * w0 * 50e-6 + 0.02)
    t_lh = np.array([[1.0, z_lh_h], [0.0, 1.0]]) @ np.array([[1.0, 0.0], [y_lh_p, 1.0]]) @ np.array([[1.0, z_lh_h], [0.0, 1.0]])

    t_tot = t_rh @ t_rh @ t_lh @ t_lh
    h_sl_mna = 1.0 / (t_tot[0, 0] + t_tot[0, 1] / 50.0)
    assert abs(abs(h_sl_mna) - m05["RESULT_B185_05_SUPERLENS_AMP_RATIO"]) < 2.0e-4
    return {
        "q4_verified_edges": float(edge_count_q4),
        "mna_superlens_amp_err": abs(abs(h_sl_mna) - m05["RESULT_B185_05_SUPERLENS_AMP_RATIO"]),
    }


def cross_verify_b185_06_mna(m06: dict[str, float]) -> dict[str, float]:
    """Cross-verifies Hermitian 2x2 dimer MNA, M=4 Hadamard dark-vault tetrapod hub voltage, and 300.15K Nyquist bound."""
    w0 = 2.0 * math.pi * 159154.94309190
    y_tank_sh = 1.0 / (1j * w0 * 100e-6 + 0.05) + 1j * w0 * 9.0e-9 + 1.0 / 1000.0
    y_cc = 1j * w0 * 1.0e-9
    y_hm_u = np.array([[y_tank_sh + y_cc, -y_cc], [-y_cc, y_tank_sh + y_cc]], dtype=np.complex128)
    y_hm_p = np.array([[y_tank_sh + y_cc, -y_cc], [-y_cc, y_tank_sh + y_cc + 1j * w0 * 50.0e-12]], dtype=np.complex128)
    z11_u = la.inv(y_hm_u)[0, 0]
    z11_p = la.inv(y_hm_p)[0, 0]
    dz_hm_mna = abs(z11_p - z11_u)
    assert abs(abs(z11_u) - m06["RESULT_B185_06_HERM_Z0_OHM"]) < 0.05
    assert abs(dz_hm_mna - m06["RESULT_B185_06_HERM_DZ_50PF_OHM"]) < 0.05

    c_pods = np.array([10.0005e-9, 9.9995e-9, 10.0005e-9, 9.9995e-9])
    y_pods = 1.0 / (1.0 / (1j * w0 * c_pods) + 0.02)
    y_hub_tot = np.sum(y_pods) + 1.0 / 50.0
    v_d1 = 5.0 * np.array([1.0, -1.0, 1.0, -1.0])
    vhub_d1_mv_mna = 1000.0 * abs(np.sum(y_pods * v_d1) / y_hub_tot)
    assert abs(vhub_d1_mv_mna - m06["RESULT_B185_06_TETRAPOD_DARK_VHUB_MAX_MV"]) < 1.0e-3
    return {
        "mna_herm_dz_err_ohm": abs(dz_hm_mna - m06["RESULT_B185_06_HERM_DZ_50PF_OHM"]),
        "mna_tetrapod_dark_vhub_err_mv": abs(vhub_d1_mv_mna - m06["RESULT_B185_06_TETRAPOD_DARK_VHUB_MAX_MV"]),
    }


def cross_verify_b185_07_mna(m07: dict[str, float]) -> dict[str, float]:
    """Exact 4-port Borromean polarization cavity & 3x3 Weinstein-Aronszajn 1-to-2 port duality MNA cross-check."""
    w0 = 2.0 * math.pi * 159154.94309190
    jw = 1j * w0
    r0 = 50.0
    i2 = np.eye(2, dtype=np.complex128)

    # Arm A: 2-port L-C-L (H_L <-> V_R) and C-L-C (V_L <-> H_R) 90-deg T-gyrator inverters
    zl_inv = jw * 50.0e-6 + 0.05
    zc_inv = 1.0 / (jw * 20.0e-9) + 0.01
    z_lcl = np.array([[zl_inv + zc_inv, zc_inv], [zc_inv, zl_inv + zc_inv]], dtype=np.complex128)
    s_lcl = (z_lcl - r0 * i2) @ la.inv(z_lcl + r0 * i2)

    z_clc = np.array([[zc_inv + zl_inv, zl_inv], [zl_inv, zc_inv + zl_inv]], dtype=np.complex128)
    s_clc = (z_clc - r0 * i2) @ la.inv(z_clc + r0 * i2)

    r1_mat = np.diag([400.0 / 500.0, 0.0]).astype(np.complex128)
    r3_mat = np.diag([0.0, 400.0 / 500.0]).astype(np.complex128)
    rl2_mat = np.diag([s_lcl[0, 0], s_clc[0, 0]])
    rr2_mat = np.diag([s_clc[1, 1], s_lcl[1, 1]])
    tlr_mat = np.array([[0.0, s_lcl[0, 1]], [s_clc[0, 1], 0.0]], dtype=np.complex128)
    trl_mat = np.array([[0.0, s_clc[1, 0]], [s_lcl[1, 0], 0.0]], dtype=np.complex128)

    om12_mna = la.det(i2 - r1_mat @ rl2_mat)
    om23_mna = la.det(i2 - rr2_mat @ r3_mat)
    om13_mna = la.det(i2 - r1_mat @ r3_mat)
    reff_23 = rl2_mat + tlr_mat @ r3_mat @ la.inv(i2 - rr2_mat @ r3_mat) @ trl_mat
    om123_gyr_mna = (om23_mna * la.det(i2 - r1_mat @ reff_23)).real

    r23_brg_h = ((450.0 + 0.02) - 50.0) / ((450.0 + 0.02) + 50.0)
    om123_brg_mna = 1.0 - 0.80 * r23_brg_h

    assert abs(abs(om12_mna - 1.0) - m07["RESULT_B185_07_PAIR12_DEV"]) < 1.0e-6
    assert abs(abs(om23_mna - 1.0) - m07["RESULT_B185_07_PAIR23_DEV"]) < 1.0e-6
    assert abs(abs(om13_mna - 1.0) - m07["RESULT_B185_07_PAIR13_DEV"]) < 1.0e-15
    assert abs(om123_gyr_mna - m07["RESULT_B185_07_OMEGA123_GYRATOR_RE"]) < 1.0e-4
    assert abs(om123_brg_mna - m07["RESULT_B185_07_OMEGA123_BRIDGE_RE"]) < 1.0e-5

    # Arm B: Exact 3x3 complex MNA Weinstein-Aronszajn 1-to-2 port duality 1 - u*v == det(I_2 - v*u)
    def y_rl(l_h: float, r_ohm: float) -> complex:
        return 1.0 / (jw * l_h + r_ohm)

    def y_rc(c_f: float, r_ohm: float) -> complex:
        return 1.0 / (1.0 / (jw * c_f) + r_ohm)

    y0_sh = y_rl(80e-6, 0.08) + y_rc(12e-9, 0.02) + 1.0 / 110.0
    yc1 = y_rl(55e-6, 0.05)
    yc2 = 1.0 / (1.0 / (jw * 9.0e-9) + 0.02 + 15.0)
    y1_sh = y_rl(100e-6, 0.10) + y_rc(10e-9, 0.02) + 1.0 / 95.0
    y2_sh = y_rl(140e-6, 0.14) + y_rc(7e-9, 0.02) + 1.0 / 130.0

    y00 = y0_sh + yc1 + yc2
    y11 = y1_sh + yc1
    y22 = y2_sh + yc2
    u_row = np.array([[yc1 / y00, yc2 / y00]], dtype=np.complex128)
    v_col = np.array([[yc1 / y11], [yc2 / y22]], dtype=np.complex128)

    wa_1x1 = 1.0 - (u_row @ v_col)[0, 0]
    wa_2x2 = la.det(i2 - (v_col @ u_row))
    y_wa_3x3 = np.array([[y00, -yc1, -yc2], [-yc1, y11, 0.0], [-yc2, 0.0, y22]], dtype=np.complex128)
    wa_mna_det = la.det(y_wa_3x3) / (y00 * y11 * y22)
    wa_spice = complex(m07["RESULT_B185_07_WA_OMEGA_RE"], m07["RESULT_B185_07_WA_OMEGA_IM"])

    assert abs(wa_1x1 - wa_2x2) < 1.0e-15
    assert abs(wa_1x1 - wa_mna_det) < 1.0e-15
    assert abs(wa_1x1 - wa_spice) < 2.0e-5
    return {
        "mna_borromean_gyr_err": abs(om123_gyr_mna - m07["RESULT_B185_07_OMEGA123_GYRATOR_RE"]),
        "mna_borromean_bridge_err": abs(om123_brg_mna - m07["RESULT_B185_07_OMEGA123_BRIDGE_RE"]),
        "mna_weinstein_aronszajn_duality_err": abs(wa_1x1 - wa_2x2),
        "mna_wa_vs_spice_err": abs(wa_1x1 - wa_spice),
    }


def cross_verify_b185_08_mna(m08: dict[str, float]) -> dict[str, float]:
    """Exact 8x8 2-stage chiral double-well MNA & Pendry near-field radiative heat channel MNA cross-check."""
    w0 = 2.0 * math.pi * 159154.94309190
    jw = 1j * w0
    i2 = np.eye(2, dtype=np.complex128)

    # Arm A: 8-node MNA of the 2-stage cascaded passive chiral L-C-L T-gyrator + resistor bridge
    y_p = np.zeros((8, 8), dtype=np.complex128)

    def add_br(a: int, b: int, z_val: complex) -> None:
        y_val = 1.0 / z_val
        y_p[a, a] += y_val
        if b >= 0:
            y_p[b, b] += y_val
            y_p[a, b] -= y_val
            y_p[b, a] -= y_val

    add_br(0, 2, jw * 10.0e-6 + 0.50)
    add_br(1, 3, jw * 10.0e-6 + 0.50)
    add_br(2, 4, jw * 220.0e-6 + 0.80)
    add_br(3, 4, jw * 220.0e-6 + 0.80)
    add_br(4, -1, 1.0 / (jw * 11.5e-9) + 0.20)
    add_br(2, 3, 4000.0)
    add_br(2, 5, jw * 150.0e-6 + 0.60)
    add_br(3, 6, jw * 150.0e-6 + 0.60)
    add_br(5, 7, jw * 180.0e-6 + 0.60)
    add_br(6, 7, jw * 180.0e-6 + 0.60)
    add_br(7, -1, 1.0 / (jw * 11.5e-9) + 0.20)
    add_br(5, 6, 4000.0)

    z_plate = la.inv(y_p)[:2, :2]
    assert np.all(la.eigvals(z_plate).real > 0.0), "2-stage chiral plate must be strictly passive!"

    def om_dw(c_gap_f: float) -> float:
        yg = 1.0 / (1.0 / (jw * c_gap_f) + 0.02)
        return float(abs(la.det(i2 + (2.0 * yg) * z_plate)))

    om_w1_mna = om_dw(3.525e-9)
    om_bar_mna = om_dw(6.750e-9)
    om_w2_mna = om_dw(10.950e-9)
    assert abs(om_w1_mna - m08["RESULT_B185_08_DW_OMEGA_WELL1_U235"]) < 1.0e-4
    assert abs(om_bar_mna - m08["RESULT_B185_08_DW_OMEGA_BARRIER_U450"]) < 1.0e-4
    assert abs(om_w2_mna - m08["RESULT_B185_08_DW_OMEGA_WELL2_U730"]) < 1.0e-4

    # Arm B: Pendry Near-Field Radiative Heat Channel MNA
    z_tank = 10.0 + jw * 100.0e-6 + 1.0 / (jw * 20.0e-9)
    r_ev = (z_tank + 50.0j) / (z_tank - 50.0j)
    q_opt = 1.0 / math.sqrt(101.0)
    assert abs(abs(r_ev) - m08["RESULT_B185_08_PENDRY_R_EV_MAG"]) < 1.0e-3
    assert abs((q_opt**2) * (r_ev * np.conj(r_ev)).real - 1.0) < 1.0e-12

    y_sh_op = 1.0 / (1.0 / (jw * 16.380054e-9) + 0.005) + 1.0 / 100.0e6
    y_gp_op = 1.0 / (1.0 / (jw * 4.020352e-9) + 0.005)
    z_arm = 10.0 + jw * 100.0e-6 + 1.0 / (jw * 20.0e-9)
    y_mna_op = np.array(
        [[1.0 / z_arm + y_sh_op + y_gp_op, -y_gp_op], [-y_gp_op, 1.0 / z_arm + y_sh_op + y_gp_op]],
        dtype=np.complex128,
    )
    v_g12 = la.solve(y_mna_op, np.array([2.0 / z_arm, 0.0], dtype=np.complex128))
    i_load2 = v_g12[1] / z_arm
    tev_opt_mna = float(abs(10.0 * i_load2) ** 2)
    assert abs(tev_opt_mna - m08["RESULT_B185_08_TEV_QOPT_MATCH"]) < 1.0e-4
    return {
        "mna_dw_well1_err": abs(om_w1_mna - m08["RESULT_B185_08_DW_OMEGA_WELL1_U235"]),
        "mna_dw_barrier_err": abs(om_bar_mna - m08["RESULT_B185_08_DW_OMEGA_BARRIER_U450"]),
        "mna_dw_well2_err": abs(om_w2_mna - m08["RESULT_B185_08_DW_OMEGA_WELL2_U730"]),
        "mna_pendry_tev_opt_err": abs(tev_opt_mna - m08["RESULT_B185_08_TEV_QOPT_MATCH"]),
    }


def cross_verify_b185_09_mna(m09: dict[str, float]) -> dict[str, float]:
    """Exact 7x7 SSH topological/trivial dimer MNA & 16x16 8D octonionic 4-plane Hurwitz MNA cross-check."""
    w0 = 2.0 * math.pi * 159154.94309190
    jw = 1j * w0

    def solve_ssh_mna(c_intra: float, c_inter: float) -> tuple[float, np.ndarray]:
        y_m = np.zeros((7, 7), dtype=np.complex128)  # node 0: nport, nodes 1..6: SSH tanks
        g_50 = 1.0 / 50.0
        y_m[0, 0] = g_50 + g_50
        y_m[0, 1] = y_m[1, 0] = -g_50
        y_m[1, 1] += g_50

        y_ind = 1.0 / (jw * 25.0e-6 + 0.03)

        def y_cap(c_val: float) -> complex:
            return 1.0 / (1.0 / (jw * c_val) + 0.01)

        for k in range(1, 7):
            c_sh = (40.0e-9 - c_intra) if k in (1, 6) else 15.0e-9
            y_m[k, k] += y_ind + y_cap(c_sh) + 1.0 / 1500.0
        for k in (1, 3, 5):
            yc = y_cap(c_intra)
            y_m[k, k] += yc
            y_m[k + 1, k + 1] += yc
            y_m[k, k + 1] -= yc
            y_m[k + 1, k] -= yc
        for k in (2, 4):
            yc = y_cap(c_inter)
            y_m[k, k] += yc
            y_m[k + 1, k + 1] += yc
            y_m[k, k + 1] -= yc
            y_m[k + 1, k] -= yc
        y_m[6, 6] += g_50
        rhs = np.zeros(7, dtype=np.complex128)
        rhs[0] = 2.0 * g_50
        v_sol = la.solve(y_m, rhs)
        return float(abs(v_sol[0] - 1.0)), np.abs(v_sol[1:])

    s11_top_mna, v_top_mna = solve_ssh_mna(5.0e-9, 20.0e-9)
    s11_trv_mna, _ = solve_ssh_mna(20.0e-9, 5.0e-9)
    assert abs(s11_top_mna - m09["RESULT_B185_09_SSH_S11_TOPO"]) < 1.0e-4
    assert abs(s11_trv_mna - m09["RESULT_B185_09_SSH_S11_TRIV"]) < 1.0e-4
    assert abs((v_top_mna[0] / v_top_mna[2]) - m09["RESULT_B185_09_SSH_TOPO_DECAY_13_X"]) < 1.0e-3

    # Arm B: 24-node MNA of the 8-mode 4-plane Octonionic Hurwitz gyrator mesh (8 ports + 8 midpoints + 8 octonion nodes)
    y_oct = np.zeros((24, 24), dtype=np.complex128)
    g_50 = 1.0 / 50.0
    yl_gyr = 1.0 / (jw * 50.0e-6 + 0.05)
    yc_gyr = 1.0 / (1.0 / (jw * 20.0e-9) + 0.01)

    for k in range(8):
        y_oct[16 + k, 16 + k] += 1.0 / 30.0 + jw * 5.0e-12
    ties = [(0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 0), (7, 1)]
    for a, b in ties:
        g_t = 1.0 / 1200.0
        y_oct[16 + a, 16 + a] += g_t
        y_oct[16 + b, 16 + b] += g_t
        y_oct[16 + a, 16 + b] -= g_t
        y_oct[16 + b, 16 + a] -= g_t

    partner = [1, 0, 3, 2, 5, 4, 7, 6]
    rhs_oct = np.zeros(24, dtype=np.complex128)
    for k in range(8):
        p_idx, m_idx, o_idx = k, 8 + k, 16 + partner[k]
        y_oct[p_idx, p_idx] += g_50 + yl_gyr
        y_oct[p_idx, m_idx] -= yl_gyr
        y_oct[m_idx, p_idx] -= yl_gyr
        y_oct[m_idx, m_idx] += 2.0 * yl_gyr + yc_gyr
        y_oct[m_idx, o_idx] -= yl_gyr
        y_oct[o_idx, m_idx] -= yl_gyr
        y_oct[o_idx, o_idx] += yl_gyr
        rhs_oct[p_idx] = 2.0 * g_50

    v_oct = la.solve(y_oct, rhs_oct)
    g_oct_min_mna = float(np.min((v_oct[:8] - 1.0).real))
    assert abs(g_oct_min_mna - m09["RESULT_B185_09_OCT_GAMMA_MIN_ALL8_RE"]) < 1.0e-4
    return {
        "mna_ssh_s11_topo_err": abs(s11_top_mna - m09["RESULT_B185_09_SSH_S11_TOPO"]),
        "mna_ssh_s11_triv_err": abs(s11_trv_mna - m09["RESULT_B185_09_SSH_S11_TRIV"]),
        "mna_octonion_gamma_min_err": abs(g_oct_min_mna - m09["RESULT_B185_09_OCT_GAMMA_MIN_ALL8_RE"]),
    }


def cross_verify_b185_10_mna(m10: dict[str, float]) -> dict[str, float]:
    """Exact 4x4 EP4 golden-ratio Jordan MNA, 2x2 EP2 MNA, and 3x3 PT-symmetric one-way cloak MNA cross-check."""
    w0 = 2.0 * math.pi * 159154.94309190
    jw = 1j * w0

    # Verify exact ideal 4x4 golden-ratio EP4 Jordan coalescence in scipy.linalg
    b1_gold = math.sqrt(math.sqrt(5.0) - 2.0)
    b2_gold = math.sqrt(5.0) - 1.0
    h_ep4 = np.array(
        [[-1j, b1_gold, 0.0, 0.0], [b1_gold, -1j, b2_gold, 0.0], [0.0, b2_gold, 1j, b1_gold], [0.0, 0.0, b1_gold, 1j]],
        dtype=np.complex128,
    )
    assert float(np.max(np.abs(la.eigvals(h_ep4)))) < 1.0e-3

    # Arm A MNA using small-signal BJT cell admittance Y_BJT(Rdeg=785)
    y_bjt_785 = complex(m10["RESULT_B185_10_YBJT785_RE_S"], m10["RESULT_B185_10_YBJT785_IM_S"])
    y_ind = 1.0 / (jw * 100.0e-6 + 0.05)
    dy_10pf = jw * 10.0e-12

    y_hm_u = y_ind + jw * 10.0e-9 + 1.0 / 1000.0
    dz_hm_mna = float(abs(1.0 / (y_hm_u + dy_10pf) - 1.0 / y_hm_u))

    yc_e2 = jw * 1.0e-9
    ye2_1 = y_ind + jw * 8.97735e-9 + y_bjt_785 + yc_e2
    ye2_2 = y_ind + jw * 9.000e-9 + 1.0 / 873.78 + yc_e2
    y_ep2_u = np.array([[ye2_1, -yc_e2], [-yc_e2, ye2_2]], dtype=np.complex128)
    y_ep2_p = y_ep2_u.copy()
    y_ep2_p[1, 1] += dy_10pf
    dz_ep2_mna = float(abs(la.inv(y_ep2_p)[0, 0] - la.inv(y_ep2_u)[0, 0]))

    yc_12 = jw * 0.48587e-9
    yc_23 = jw * 1.23607e-9
    y_ep4_u = np.array(
        [
            [y_ind + jw * 9.49148e-9 + y_bjt_785 + yc_12, -yc_12, 0.0, 0.0],
            [-yc_12, y_ind + jw * 8.25541e-9 + y_bjt_785 + yc_12 + yc_23, -yc_23, 0.0],
            [0.0, -yc_23, y_ind + jw * 8.27806e-9 + 1.0 / 873.78 + yc_23 + yc_12, -yc_12],
            [0.0, 0.0, -yc_12, y_ind + jw * 9.51413e-9 + 1.0 / 873.78 + yc_12],
        ],
        dtype=np.complex128,
    )
    y_ep4_p = y_ep4_u.copy()
    y_ep4_p[3, 3] += dy_10pf
    dz_ep4_mna = float(abs(la.inv(y_ep4_p)[0, 0] - la.inv(y_ep4_u)[0, 0]))

    assert abs(dz_hm_mna - m10["RESULT_B185_10_DZ_HERM_10PF_OHM"]) < 1.0e-3
    assert abs(dz_ep2_mna - m10["RESULT_B185_10_DZ_EP2_10PF_OHM"]) / m10["RESULT_B185_10_DZ_EP2_10PF_OHM"] < 2.0e-3
    assert abs(dz_ep4_mna - m10["RESULT_B185_10_DZ_EP4_10PF_OHM"]) / m10["RESULT_B185_10_DZ_EP4_10PF_OHM"] < 5.0e-3

    # Arm B: 3x3 MNA of Unidirectional PT-Symmetric One-Way Cloak
    y_bjt_102 = complex(m10["RESULT_B185_10_YBJT102_RE_S"], m10["RESULT_B185_10_YBJT102_IM_S"])
    g_50 = 1.0 / 50.0
    g_loss = 1.0 / 135.02
    yl_inv = 1.0 / (jw * 36.488e-6 + 0.04)
    yc_inv = 1.0 / (1.0 / (jw * 27.406e-9) + 0.01)
    y_ow = np.array(
        [
            [g_50 + g_loss + yl_inv, -yl_inv, 0.0],
            [-yl_inv, 2.0 * yl_inv + yc_inv, -yl_inv],
            [0.0, -yl_inv, g_50 + y_bjt_102 + yl_inv],
        ],
        dtype=np.complex128,
    )
    v_fwd = la.solve(y_ow, np.array([2.0 * g_50, 0.0, 0.0], dtype=np.complex128))
    v_rev = la.solve(y_ow, np.array([0.0, 0.0, 2.0 * g_50], dtype=np.complex128))
    s11_mna = float(abs(v_fwd[0] - 1.0))
    s22_mna = float(abs(v_rev[2] - 1.0))
    assert abs(s11_mna - m10["RESULT_B185_10_PT_ONEWAY_S11_REFL"]) < 1.0e-4
    assert abs(s22_mna - m10["RESULT_B185_10_PT_ONEWAY_S22_INVIS"]) < 1.0e-4
    return {
        "mna_ep2_dz_rel_err": abs(dz_ep2_mna - m10["RESULT_B185_10_DZ_EP2_10PF_OHM"]) / m10["RESULT_B185_10_DZ_EP2_10PF_OHM"],
        "mna_ep4_dz_rel_err": abs(dz_ep4_mna - m10["RESULT_B185_10_DZ_EP4_10PF_OHM"]) / m10["RESULT_B185_10_DZ_EP4_10PF_OHM"],
        "mna_pt_oneway_s11_err": abs(s11_mna - m10["RESULT_B185_10_PT_ONEWAY_S11_REFL"]),
        "mna_pt_oneway_s22_err": abs(s22_mna - m10["RESULT_B185_10_PT_ONEWAY_S22_INVIS"]),
    }


def main() -> None:
    netlists = [
        "B185_01_hochschild_3cavity_cocycle_zobel_cloak_and_cut_vertex_firewall_cots.cir",
        "B185_02_boyer_doubling_gyrator_shielding_and_smith_levitation_trap_cots.cir",
        "B185_03_discrete_minus_one_twelfth_dispersion_and_bjt_inic_active_casimir_cots.cir",
        "B185_04_kramers_4wire_disorder_cloak_bic_dark_mode_and_casimir_braess_cots.cir",
        "B185_05_4d_tesseract_16node_mesh_and_pendry_crlh_superlens_teleport_cots.cir",
        "B185_06_bjt_pt_ep2_hyper_sensor_dark_vault_tetrapod_and_varactor_fresnel_cots.cir",
        "B185_07_borromean_3body_faraday_cavity_and_weinstein_aronszajn_duality_cots.cir",
        "B185_08_bistable_double_well_smith_memory_and_pendry_nearfield_heat_max_cots.cir",
        "B185_09_ssh_topological_edge_zero_mode_and_8d_octonion_4plane_mesh_cots.cir",
        "B185_10_ep4_4tank_bjt_quartic_hyper_sensor_and_pt_oneway_cloak_cots.cir",
    ]
    summary: dict[str, dict] = {}
    for cname in netlists:
        cpath = PACK_DIR / cname
        cots_devices, device_breakdown = assert_zero_behavioral_cards(cpath)
        res = subprocess.run(
            [shutil.which("ngspice") or "/usr/bin/ngspice", "-b", str(cpath)],
            capture_output=True,
            text=True,
            check=True,
        )
        metrics = parse_results(res.stdout)
        assert metrics, f"No RESULT_* metrics parsed from {cname}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        summary[cname] = {
            "status": "PASS",
            "scrutiny_tier": "PHYSICAL_COTS",
            "cots_device_count": cots_devices,
            "cots_device_breakdown": device_breakdown,
            "behavioral_beghf_count": 0,
            "metrics": metrics,
        }

    # B185_01 Assertions: T185.1-T185.5 Hochschild 3-Cavity 2-Cocycle, Zobel Cloak & Cut-Vertex Firewall
    m01 = summary[netlists[0]]["metrics"]
    assert m01["RESULT_B185_01_COCYCLE_PARITY_ERR"] < 1.0e-12, f"m01={m01}"
    assert 0.50 < m01["RESULT_B185_01_COCYCLE_MAG"] < 0.85, f"m01={m01}"
    assert m01["RESULT_B185_01_ZOBEL_S11_MAX"] < 0.002, f"m01={m01}"
    assert m01["RESULT_B185_01_ZOBEL_REFL_SHIFT_MAX"] < 0.002, f"m01={m01}"
    assert 49.85 <= m01["RESULT_B185_01_ZOBEL_ZIN_MIN_OHM"] <= m01["RESULT_B185_01_ZOBEL_ZIN_MAX_OHM"] <= 50.15
    assert m01["RESULT_B185_01_CUT_XTALK_DB"] < -120.0, f"m01={m01}"
    assert m01["RESULT_B185_01_BRIDGED_XTALK_DB"] > -15.0, f"m01={m01}"
    assert abs(m01["RESULT_B185_01_OMEGA_CUT"] - 1.0) < 1.0e-12, f"m01={m01}"
    assert m01["RESULT_B185_01_OMEGA_1LOOP_FORMULA_ERR"] < 1.0e-12, f"m01={m01}"
    summary[netlists[0]]["mna_cross_verification"] = cross_verify_b185_01_mna(m01)

    # B185_02 Assertions: T185.6, T185.10, T185.11, T185.13, T185.32 Boyer Doubling & Smith Levitation Trap
    m02 = summary[netlists[1]]["metrics"]
    assert 81500.0 < m02["RESULT_B185_02_F_BOYER3_1_HZ"] < 83200.0
    assert 158000.0 < m02["RESULT_B185_02_F_PEC3_1_HZ"] < 160500.0
    assert m02["RESULT_B185_02_BOYER_ODD_MATCH_MAX_ERR_PCT"] < 0.25
    assert m02["RESULT_B185_02_PEC3_EVEN_MATCH_ERR_PCT"] < 0.25
    assert abs(m02["RESULT_B185_02_BOYER_DOUBLING_RATIO_40KHZ"] - 1.0) < 1.0e-5
    assert abs(m02["RESULT_B185_02_GYR_R_MAG"] - 0.80) < 0.005
    assert abs(m02["RESULT_B185_02_GYR_G_MAG"] - 0.60) < 0.005
    assert abs(m02["RESULT_B185_02_OMEGA_U028_TRAP_MIN"] - (576.0 / 625.0)) < 0.002
    assert m02["RESULT_B185_02_OMEGA_U028_TRAP_MIN"] < m02["RESULT_B185_02_OMEGA_U020_LONG_RANGE"]
    assert m02["RESULT_B185_02_OMEGA_U020_LONG_RANGE"] < m02["RESULT_B185_02_OMEGA_U050_SHORT_REPULSION"]
    assert m02["RESULT_B185_02_OMEGA_U028_OPPOSITE_CHIRAL"] < 0.55
    assert m02["RESULT_B185_02_MAG_REVERSAL_INVARIANCE_ERR"] < 1.0e-6
    summary[netlists[1]]["mna_cross_verification"] = cross_verify_b185_02_mna(m02)

    # B185_03 Assertions: T185.7, T185.8, T185.12 Discrete -1/12 Dispersion & Active BJT Linvill NIC
    m03 = summary[netlists[2]]["metrics"]
    assert abs(m03["RESULT_B185_03_N4_SMID_NORM"] - 21.0) < 1.0e-9
    assert abs(m03["RESULT_B185_03_N4_STRAP_NORM"] - 22.0) < 1.0e-9
    assert m03["RESULT_B185_03_ERR_MINUS_ONE_TWELFTH"] < 1.0e-12
    assert m03["RESULT_B185_03_ERR_PLUS_ONE_SIXTH"] < 1.0e-12
    assert m03["RESULT_B185_03_ERR_MINUS_ONE_FOURTH"] < 1.0e-12
    assert 0.49 < m03["RESULT_B185_03_LC4_BOYER_RATIO"] < 0.53
    assert -27.5 < m03["RESULT_B185_03_NIC_ZIN_RE_OHM"] < -22.5
    assert m03["RESULT_B185_03_NIC_GAMMA1_SQ"] > 4.0
    assert m03["RESULT_B185_03_NIC_ONE_MINUS_GAMMA1_SQ"] < 0.0
    assert m03["RESULT_B185_03_NIC_OMEGA_ACTIVE"] > 1.40
    assert m03["RESULT_B185_03_PASS_ONE_MINUS_GAMMA1_SQ"] > 0.0
    assert m03["RESULT_B185_03_PASS_OMEGA"] < 1.0
    summary[netlists[2]]["mna_cross_verification"] = cross_verify_b185_03_mna(m03)

    # B185_04 Assertions: T185.15, T185.18, T185.20, T185.31 Kramers 4-Wire, Bott-Duffin, BIC & Braess
    m04 = summary[netlists[3]]["metrics"]
    assert m04["RESULT_B185_04_KRAMERS_S11"] < m04["RESULT_B185_04_BOSON_S11"]
    assert m04["RESULT_B185_04_KRAMERS_REFL_SUPPRESSION_X"] > 1.50
    assert m04["RESULT_B185_04_KRAMERS_TX_PWR_PCT"] > m04["RESULT_B185_04_BOSON_TX_PWR_PCT"] + 25.0
    assert m04["RESULT_B185_04_BOTT_DUFFIN_S11_MAX"] < 0.003
    assert m04["RESULT_B185_04_BOTT_DUFFIN_ICLOAK_MAX_A"] < 5.0e-5
    assert m04["RESULT_B185_04_BIC_DARK_SURVIVAL_50US_PCT"] > 95.0
    assert m04["RESULT_B185_04_BIC_VS_BRIGHT_ENERGY_RATIO_X"] > 50.0
    assert m04["RESULT_B185_04_BIC_TO_BRIGHT_Q_RATIO_X"] > 50.0
    assert m04["RESULT_B185_04_BIC_VPORT_LEAK_PK_V"] < 1.0e-6
    assert m04["RESULT_B185_04_BRAESS_S11_WITH_LINK"] < m04["RESULT_B185_04_BRAESS_S11_NO_LINK"]
    assert m04["RESULT_B185_04_BRAESS_VPLATE_WITH_LINK_V"] < m04["RESULT_B185_04_BRAESS_VPLATE_NO_LINK_V"]
    assert m04["RESULT_B185_04_BRAESS_COUPLING_WEAKENING_X"] > 4.0
    summary[netlists[3]]["mna_cross_verification"] = cross_verify_b185_04_mna(m04)

    # B185_05 Assertions: T185.16, T185.19, T185.21, T185.33 4D Tesseract, Firewall & Pendry Superlens
    m05 = summary[netlists[4]]["metrics"]
    assert m05["RESULT_B185_05_Q4_GAMMA_MIN_RE"] > 0.20
    assert m05["RESULT_B185_05_Q3_GAMMA_X_RE"] > 0.20
    assert m05["RESULT_B185_05_Q3_GAMMA_Y_RE"] > 0.20
    assert m05["RESULT_B185_05_Q3_GAMMA_Z_STICTION_RE"] < -0.20
    assert m05["RESULT_B185_05_FIREWALL_SHORT_BUS_PCT"] < 0.50
    assert m05["RESULT_B185_05_SUPERLENS_AMP_RATIO"] > 0.985
    assert m05["RESULT_B185_05_SUPERLENS_PHASE_LAG_DEG"] < 2.0
    assert m05["RESULT_B185_05_UNLENSED_PHASE_LAG_DEG"] > 90.0
    summary[netlists[4]]["mna_cross_verification"] = cross_verify_b185_05_mna(m05)

    # B185_06 Assertions: T185.23-T185.30, T185.34, T185.35 BJT PT-EP2, Tetrapod & Varactor Fresnel
    m06 = summary[netlists[5]]["metrics"]
    assert m06["RESULT_B185_06_EP2_SUSCEPTIBILITY_BOOST_X"] > 20.0
    assert 400.0 < m06["RESULT_B185_06_NOISE_300K_HERM_NV_RMS"] < 700.0
    assert m06["RESULT_B185_06_PETERMANN_NOISE_RATIO_X"] > 5.0
    assert m06["RESULT_B185_06_TETRAPOD_DARK_VHUB_MAX_MV"] < 1.0
    assert m06["RESULT_B185_06_TETRAPOD_DARK_LEAK_PCT"] < 0.02
    assert m06["RESULT_B185_06_TETRAPOD_DARK_PHUB_MAX_NW"] < 10.0
    assert m06["RESULT_B185_06_TETRAPOD_BRIGHT_VHUB_V"] > 4.0
    assert m06["RESULT_B185_06_VARACTOR_R_WMINUS"] > m06["RESULT_B185_06_VARACTOR_R_W0"] > m06["RESULT_B185_06_VARACTOR_R_WPLUS"]
    assert m06["RESULT_B185_06_VARACTOR_FLAT_RECOIL_PROXY"] > 0.50
    summary[netlists[5]]["mna_cross_verification"] = cross_verify_b185_06_mna(m06)

    # B185_07 Assertions: T185.37, T185.38, T185.58 Borromean 3-Body Faraday Cavity & Weinstein-Aronszajn Duality
    m07 = summary[netlists[6]]["metrics"]
    assert m07["RESULT_B185_07_PAIR12_DEV"] < 0.005, f"m07={m07}"
    assert m07["RESULT_B185_07_PAIR23_DEV"] < 0.005, f"m07={m07}"
    assert m07["RESULT_B185_07_PAIR13_DEV"] < 0.005, f"m07={m07}"
    assert m07["RESULT_B185_07_MAX_PAIR_DEV"] < 0.005, f"m07={m07}"
    assert m07["RESULT_B185_07_OMEGA123_BRIDGE_RE"] < 0.80, f"m07={m07}"
    assert m07["RESULT_B185_07_OMEGA123_BRIDGE_DEV"] > 0.20, f"m07={m07}"
    assert m07["RESULT_B185_07_OMEGA123_GYRATOR_RE"] > 1.20, f"m07={m07}"
    assert m07["RESULT_B185_07_OMEGA123_GYRATOR_DEV"] > 0.20, f"m07={m07}"
    assert m07["RESULT_B185_07_WA_UV_VS_DET2_ERR"] < 1.0e-12, f"m07={m07}"
    assert m07["RESULT_B185_07_WA_1PORT_VS_2PORT_ERR"] < 1.0e-12, f"m07={m07}"
    assert m07["RESULT_B185_07_WA_1PORT_VS_UV_ERR"] < 1.0e-12, f"m07={m07}"
    summary[netlists[6]]["mna_cross_verification"] = cross_verify_b185_07_mna(m07)

    # B185_08 Assertions: T185.39, T185.43, T185.48, T185.55 Bistable Double-Well Smith Memory & Pendry Heat Bound
    m08 = summary[netlists[7]]["metrics"]
    assert m08["RESULT_B185_08_DW_OMEGA_WELL1_U235"] < m08["RESULT_B185_08_DW_OMEGA_U005"], f"m08={m08}"
    assert m08["RESULT_B185_08_DW_OMEGA_WELL1_U235"] < m08["RESULT_B185_08_DW_OMEGA_BARRIER_U450"], f"m08={m08}"
    assert m08["RESULT_B185_08_DW_OMEGA_WELL2_U730"] < m08["RESULT_B185_08_DW_OMEGA_BARRIER_U450"], f"m08={m08}"
    assert m08["RESULT_B185_08_DW_OMEGA_WELL2_U730"] < m08["RESULT_B185_08_DW_OMEGA_U100"], f"m08={m08}"
    assert m08["RESULT_B185_08_DW_BARRIER_OVER_WELL1_X"] > 3.0, f"m08={m08}"
    assert m08["RESULT_B185_08_DW_BARRIER_OVER_WELL2_X"] > 3.0, f"m08={m08}"
    assert m08["RESULT_B185_08_DW_FULL2PLATE_PARITY_ERR"] < 1.0e-12, f"m08={m08}"
    assert m08["RESULT_B185_08_PENDRY_R_EV_MAG"] > 3.0, f"m08={m08}"
    assert abs(m08["RESULT_B185_08_PENDRY_MATCH_Q2_R1_CONJR2"] - 1.0) < 1.0e-6, f"m08={m08}"
    assert m08["RESULT_B185_08_TEV_QOPT_MATCH"] > 0.995, f"m08={m08}"
    assert 0.0 < m08["RESULT_B185_08_TEV_SPOT_MIN"] <= m08["RESULT_B185_08_TEV_SPOT_MAX"] <= 1.0000, f"m08={m08}"
    assert 0.0 < m08["RESULT_B185_08_TEV_SPECTRUM_OPT_MIN"] <= m08["RESULT_B185_08_TEV_SPECTRUM_GLOBAL_MAX"] <= 1.0000, f"m08={m08}"
    summary[netlists[7]]["mna_cross_verification"] = cross_verify_b185_08_mna(m08)

    # B185_09 Assertions: T185.49, T185.50, T185.51 SSH Topological Edge Mode & 8D Octonionic 4-Plane Mesh
    m09 = summary[netlists[8]]["metrics"]
    assert m09["RESULT_B185_09_SSH_S11_TOPO"] > 0.85, f"m09={m09}"
    assert m09["RESULT_B185_09_SSH_S11_TRIV"] < 0.15, f"m09={m09}"
    assert m09["RESULT_B185_09_SSH_REFL_CONTRAST_X"] > 20.0, f"m09={m09}"
    assert 3.80 < m09["RESULT_B185_09_SSH_TOPO_DECAY_13_X"] < 4.20, f"m09={m09}"
    assert 3.80 < m09["RESULT_B185_09_SSH_TOPO_DECAY_35_X"] < 4.20, f"m09={m09}"
    assert m09["RESULT_B185_09_SSH_TOPO_DECAY_15_X"] > 14.0, f"m09={m09}"
    assert m09["RESULT_B185_09_SSH_TRIV_RATIO_15_X"] < 1.0, f"m09={m09}"
    for k in range(1, 9):
        assert m09[f"RESULT_B185_09_OCT_GAMMA{k}_RE"] > 0.20, f"m09={m09}"
    assert m09["RESULT_B185_09_OCT_GAMMA_MIN_ALL8_RE"] > 0.20, f"m09={m09}"
    assert m09["RESULT_B185_09_ODD7_DEAD_AXIS_RE"] < -0.20, f"m09={m09}"
    summary[netlists[8]]["mna_cross_verification"] = cross_verify_b185_09_mna(m09)

    # B185_10 Assertions: T185.46, T185.47, T185.52, T185.53 4-Tank BJT EP4 Hyper-Sensor & PT One-Way Cloak
    m10 = summary[netlists[9]]["metrics"]
    assert m10["RESULT_B185_10_DZ_HERM_10PF_OHM"] < m10["RESULT_B185_10_DZ_EP2_10PF_OHM"], f"m10={m10}"
    assert m10["RESULT_B185_10_DZ_EP2_10PF_OHM"] < m10["RESULT_B185_10_DZ_EP4_10PF_OHM"], f"m10={m10}"
    assert m10["RESULT_B185_10_BOOST_EP2_VS_HERM_X"] > 50.0, f"m10={m10}"
    assert m10["RESULT_B185_10_BOOST_EP4_VS_EP2_X"] > 10.0, f"m10={m10}"
    assert m10["RESULT_B185_10_PT_ONEWAY_S22_INVIS"] < 0.05, f"m10={m10}"
    assert m10["RESULT_B185_10_PT_ONEWAY_S11_REFL"] > 0.50, f"m10={m10}"
    assert m10["RESULT_B185_10_PT_ONEWAY_CONTRAST_X"] > 10.0, f"m10={m10}"
    assert m10["RESULT_B185_10_PT_ONEWAY_RECIP_TX_ERR"] < 1.0e-10, f"m10={m10}"
    summary[netlists[9]]["mna_cross_verification"] = cross_verify_b185_10_mna(m10)

    if str(HERE).startswith("/dev/shm/") or str(HERE).startswith("/working_dir/"):
        summary_out = HERE / "pack_78_summary.json"
    elif PACK_DIR.name.endswith("_spice"):
        summary_out = PACK_DIR / "pack_78_summary.json"
    else:
        summary_out = Path("/tmp/pack_78_summary.json")

    summary_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    total_cots = sum(item["cots_device_count"] for item in summary.values())
    print(
        f"PACK 78 COTS NGSPICE-39: 10/10 PASS (100% PHYSICAL_COTS, {total_cots} COTS devices, 0 B/E/G/H/F/S/W cards)"
    )


if __name__ == "__main__":
    main()
