#!/usr/bin/env python3
"""
Pack 66 (B176_01 - B176_06) Reproducible 100% PHYSICAL_COTS SPICE + SciPy Verification Suite
Module_176: Non-Ordered Field Harmonic Oscillation & Ambient-Coupled Power Harvesting
Simulators: ngspice-39 (-b batch transient) + scipy (DOP853 ODE & exact complex MNA cross-verification)
"""

from __future__ import annotations

import argparse
import json
import math
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import solve as scipy_solve

_trapezoid = getattr(np, "trapezoid", getattr(np, "trapz", None))

WORKDIR = Path(__file__).resolve().parent
PACK_NAME = "pack_66_m176_nonordered_self_sustaining_oscillation_and_harvesters"

CIR_FILES = [
    "nonordered_osc_01_rc_extinction_vs_lc_quadrature_tank.cir",
    "nonordered_osc_02_pt_symmetric_bjt_wireless_dimer.cir",
    "nonordered_osc_03_self_starting_bjt_harvester_open_vs_closed.cir",
    "nonordered_osc_04_inductorless_bjt_gyrator_quadrature_ring.cir",
    "nonordered_osc_05_high_q_conjugate_rectenna_26x_boost.cir",
    "nonordered_osc_06_varactor_2omega_parametric_harvester.cir",
]


def classify_cir_scrutiny(cir_path: Path) -> dict:
    """Direct SPICE element-card audit ensuring 0 B/E/G/H/F behavioral or controlled cards."""
    text = cir_path.read_text(encoding="utf-8")
    in_control = False
    has_b = False
    has_hybrid = False
    element_counts: dict[str, int] = {}
    forbidden_cards: list[tuple[int, str]] = []

    for idx, raw_line in enumerate(text.splitlines()):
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
        element_counts[lead] = element_counts.get(lead, 0) + 1
        if lead == "B":
            has_b = True
            forbidden_cards.append((idx + 1, s))
        elif lead in ("E", "G", "H", "F"):
            has_hybrid = True
            forbidden_cards.append((idx + 1, s))

    if has_b:
        cls = "BEHAVIORAL_EMULATION"
    elif has_hybrid:
        cls = "HYBRID_ANALOG"
    else:
        cls = "PHYSICAL_COTS"

    return {
        "file": cir_path.name,
        "classification": cls,
        "is_physical_cots": cls == "PHYSICAL_COTS",
        "element_counts": element_counts,
        "non_cots_cards": forbidden_cards,
    }


def resolve_cir_dir(explicit_dir: Path | None, workdir: Path) -> Path:
    if explicit_dir is not None and all((explicit_dir / f).exists() for f in CIR_FILES):
        return explicit_dir.resolve()
    candidates = [
        workdir,
        workdir.parent / "netlists",
        WORKDIR,
        WORKDIR.parent / "netlists",
    ]
    for cand in candidates:
        if all((cand / f).exists() for f in CIR_FILES):
            return cand.resolve()
    raise FileNotFoundError(
        f"Could not locate all 6 Pack 66 .cir files in {[str(c) for c in candidates]}"
    )


def run_ngspice_in_tmp(cir_src: Path, dat_name: str) -> tuple[float, np.ndarray, list[np.ndarray]]:
    with tempfile.TemporaryDirectory(prefix="m176_ng_") as tmpd:
        tmp_p = Path(tmpd)
        local_cir = tmp_p / cir_src.name
        shutil.copy2(cir_src, local_cir)
        t0 = time.perf_counter()
        proc = subprocess.run(
            ["ngspice", "-b", local_cir.name],
            cwd=str(tmp_p),
            capture_output=True,
            text=True,
            check=False,
        )
        elapsed = time.perf_counter() - t0
        combined_out = proc.stdout + "\n" + proc.stderr
        if proc.returncode != 0 or "tran simulation(s) aborted" in combined_out:
            raise RuntimeError(
                f"ngspice-39 failed on {cir_src.name} (rc={proc.returncode}):\n{combined_out[-1200:]}"
            )
        raw = np.loadtxt(tmp_p / dat_name)
        t = raw[:, 0].copy()
        sigs = [raw[:, 2 * k + 1].copy() for k in range(raw.shape[1] // 2)]
        return elapsed, t, sigs


def verify_b176_01(cir_dir: Path) -> dict:
    cir = cir_dir / CIR_FILES[0]
    audit = classify_cir_scrutiny(cir)
    rt, t, sigs = run_ngspice_in_tmp(cir, "b176_01.dat")
    v_rc, v_rc_esr, v_lc, v_lc_esr, i_lc = sigs

    c_val = 1.0e-6
    l_val = 1.0e-3
    r_rc_tot = 50.0
    r_lc_tot = 0.010

    v_cap_rc = v_rc - v_rc_esr
    i_rc = v_rc / 49.95
    e_rc = 0.5 * c_val * v_cap_rc**2
    q_heat_rc = float(_trapezoid(r_rc_tot * i_rc**2, t))

    v_cap_lc = v_lc - v_lc_esr
    e_lc = 0.5 * c_val * v_cap_lc**2 + 0.5 * l_val * i_lc**2
    q_heat_lc = float(_trapezoid(r_lc_tot * i_lc**2, t))

    # SciPy DOP853 cross-check of the linear damped LC quadrature tank
    def lc_rhs(_t: float, y: np.ndarray) -> list[float]:
        vc, il = y
        return [-il / c_val, (vc - r_lc_tot * il) / l_val]

    sol = solve_ivp(lc_rhs, [0.0, 1.0e-3], [2.0, 0.0], method="DOP853", rtol=1e-12, atol=1e-14)
    e_lc_dop_end = float(0.5 * c_val * sol.y[0, -1] ** 2 + 0.5 * l_val * sol.y[1, -1] ** 2)

    # Measure V-I quadrature angle over exact 5 LC periods (T0 = 2*pi*sqrt(L*C) = 198.6918 us -> 5*T0 = 993.4588 us)
    t_5p = 5.0 * 2.0 * math.pi * math.sqrt(l_val * c_val)
    w5 = t <= t_5p
    tw = t[w5]
    dur5 = float(tw[-1] - tw[0])
    vc_rms = math.sqrt(float(_trapezoid(v_cap_lc[w5] ** 2, tw) / dur5))
    il_rms = math.sqrt(float(_trapezoid(i_lc[w5] ** 2, tw) / dur5))
    vi_corr = float(_trapezoid(v_cap_lc[w5] * i_lc[w5], tw) / dur5) / (vc_rms * il_rms)
    quad_angle_deg = math.degrees(math.acos(np.clip(vi_corr, -1.0, 1.0)))

    e_rc_end = float(e_rc[-1])
    e_lc_0 = float(e_lc[0])
    e_lc_end = float(e_lc[-1])
    lc_retention = e_lc_end / e_lc_0
    lc_closure_err = abs((e_lc_0 - e_lc_end) - q_heat_lc) / e_lc_0
    dop_parity_err = abs(e_lc_end - e_lc_dop_end) / e_lc_dop_end
    rc_monotone = bool(np.max(np.diff(e_rc)) <= 1e-18)

    passed = (
        audit["is_physical_cots"]
        and rc_monotone
        and e_rc_end < 1e-20
        and lc_retention > 0.985
        and abs(quad_angle_deg - 90.0) < 0.2
        and lc_closure_err < 1e-4
        and dop_parity_err < 1e-4
    )

    return {
        "id": "B176_01",
        "netlist": cir.name,
        "classification": audit["classification"],
        "modules": ["M176"],
        "theorem_name": (
            "1D Ordered-Field RC Exponential Extinction vs. 2D Complex/Symplectic High-Q LC 90-Deg Quadrature "
            "Conservation (nofOsc_p01_rcEnergy_strict_step_decay, nofOsc_p03_cayleyOrbit_tankEnergy_conservation)"
        ),
        "theoretical_value": (
            "RC: monotone decay E(1ms) = 2uJ * exp(-40) = 8.5e-24 J (zero oscillation); "
            "LC (Q=3162): 90.00 deg V-I quadrature, E(1ms) = 1.9801 uJ (99.00% retained)"
        ),
        "spice_measured": (
            f"RC: E_end={e_rc_end:.2e} J (monotone={rc_monotone}, Q_heat={q_heat_rc*1e6:.4f} uJ) | "
            f"LC: E_end={e_lc_end*1e6:.4f} uJ ({lc_retention*100:.2f}% retained, DOP853={e_lc_dop_end*1e6:.4f} uJ), "
            f"V-I phase={quad_angle_deg:.3f} deg"
        ),
        "rel_error_or_drift": f"{dop_parity_err:.3e}",
        "bench_tier": "Tier 1 ($3 COTS 1uF Film Cap + 50 Ohm Resistor vs 1mH High-Q Litz Toroid LC Tank)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "rc_initial_energy_uJ": round(float(e_rc[0]) * 1e6, 6),
            "rc_final_energy_J": e_rc_end,
            "rc_heat_dissipated_uJ": round(q_heat_rc * 1e6, 6),
            "rc_strictly_monotone_decay": rc_monotone,
            "lc_initial_energy_uJ": round(e_lc_0 * 1e6, 6),
            "lc_final_energy_spice_uJ": round(e_lc_end * 1e6, 6),
            "lc_final_energy_dop853_uJ": round(e_lc_dop_end * 1e6, 6),
            "lc_retention_fraction": round(lc_retention, 6),
            "lc_vi_quadrature_angle_deg": round(quad_angle_deg, 4),
            "lc_first_law_closure_rel_err": lc_closure_err,
            "spice_vs_dop853_rel_err": dop_parity_err,
            "scrutiny_audit": audit,
        },
    }


def verify_b176_02(cir_dir: Path) -> dict:
    cir = cir_dir / CIR_FILES[1]
    audit = classify_cir_scrutiny(cir)
    rt, t, sigs = run_ngspice_in_tmp(cir, "b176_02.dat")
    v_c1, v_c2, v_s2, i_l1, i_l2, i_vcc = sigs

    dur = float(t[-1] - t[0])
    v1_tank = v_c1 - v_c2
    v2_tank = v_s2
    r_load = 680.0

    v1_pk = float(np.max(np.abs(v1_tank)))
    v2_pk = float(np.max(np.abs(v2_tank)))
    p_load = float(_trapezoid(v2_tank**2 / r_load, t) / dur)
    p_dc_in = float(_trapezoid(3.3 * (-i_vcc), t) / dur)

    # Modal tank energy balance E1 vs E2 (unbroken PT-symmetry hallmark: |V1| ~ |V2|)
    e1_avg = float(_trapezoid(0.5 * 10e-9 * v1_tank**2 + 0.5 * 100e-6 * i_l1**2, t) / dur)
    e2_avg = float(_trapezoid(0.5 * 10e-9 * v2_tank**2 + 0.5 * 100e-6 * i_l2**2, t) / dur)
    modal_amp_ratio = v2_pk / max(v1_pk, 1e-18)

    # Check unbroken PT coupling condition kappa > gamma:
    # f0 = 159.155 kHz, Z0 = sqrt(100u/10n) = 100 Ohm; k = 0.25 > Z0 / R_load = 100 / 680 = 0.1471!
    zc = np.where(np.diff(np.signbit(v2_tank - np.mean(v2_tank))))[0]
    f_osc = ((len(zc) - 1) / 2.0) / float(t[zc[-1]] - t[zc[0]]) if len(zc) > 4 else 0.0
    # Unbroken PT normal-mode frequency prediction: f0 / sqrt(1 +- k) ~ 142.35 kHz or 183.78 kHz
    f0 = 1.0 / (2.0 * math.pi * math.sqrt(100e-6 * 10e-9))
    f_pt_low = f0 / math.sqrt(1.0 + 0.25)
    f_pt_high = f0 / math.sqrt(1.0 - 0.25)
    pt_freq_rel_err = min(abs(f_osc - f_pt_low) / f_pt_low, abs(f_osc - f_pt_high) / f_pt_high)

    passed = (
        audit["is_physical_cots"]
        and "K" in audit["element_counts"]
        and p_load > 2.0e-3
        and 0.75 < modal_amp_ratio < 1.35
        and pt_freq_rel_err < 0.08
        and p_dc_in > p_load
    )

    return {
        "id": "B176_02",
        "netlist": cir.name,
        "classification": audit["classification"],
        "modules": ["M176"],
        "theorem_name": (
            "Unbroken PT-Symmetric Inductively Coupled 2N3904 Wireless Harvester Dimer "
            "(nofOsc_p04_unbroken_equal_modal_tank_energy, nofOsc_p04_unbroken_positive_power_delivery_plus)"
        ),
        "theoretical_value": (
            "k = 0.25 > Z0/R_load = 0.147 => Unbroken PT steady oscillation near f_PT = 142.4/183.8 kHz, "
            "|V2|/|V1| ~ 1.0, continuous P_load > 2 mW across air-core link"
        ),
        "spice_measured": (
            f"V1_pk={v1_pk:.4f} V, V2_pk={v2_pk:.4f} V (|V2|/|V1|={modal_amp_ratio:.3f}), "
            f"f_osc={f_osc/1e3:.2f} kHz, P_load={p_load*1e3:.4f} mW (P_amb_DC={p_dc_in*1e3:.2f} mW)"
        ),
        "rel_error_or_drift": f"{abs(modal_amp_ratio - 1.0):.3e}",
        "bench_tier": "Tier 1 ($5 COTS 2x 100uH Air-Core Coils K=0.25 + 2x 2N3904 Active Tank + 680 Ohm Load)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "coupling_K12": 0.25,
            "v1_pk_V": round(v1_pk, 6),
            "v2_pk_V": round(v2_pk, 6),
            "modal_amplitude_ratio_v2_over_v1": round(modal_amp_ratio, 6),
            "avg_tank1_energy_nJ": round(e1_avg * 1e9, 4),
            "avg_tank2_energy_nJ": round(e2_avg * 1e9, 4),
            "osc_freq_kHz": round(f_osc / 1e3, 4),
            "pt_eigenfreq_rel_diff": round(pt_freq_rel_err, 6),
            "wireless_load_power_mW": round(p_load * 1e3, 6),
            "ambient_dc_input_power_mW": round(p_dc_in * 1e3, 6),
            "scrutiny_audit": audit,
        },
    }


def verify_b176_03(cir_dir: Path) -> dict:
    cir = cir_dir / CIR_FILES[2]
    audit = classify_cir_scrutiny(cir)
    rt, t, sigs = run_ngspice_in_tmp(cir, "b176_03.dat")
    v_ta1, v_ta2, v_load_a, i_vamb, v_res_b, v_tb1, v_tb2, v_load_b = sigs

    r_load = 2200.0
    c_tank = 10e-9
    c_res = 220e-9
    e_seed = 0.5 * c_tank * (1.0e-3) ** 2  # 5.0e-15 J (5.0 fJ)
    e_res_0 = 0.5 * c_res * (3.3) ** 2  # 1.1979e-6 J (1,197.9 nJ)
    e_box_0 = e_res_0 + e_seed

    va_tank = v_ta1 - v_ta2
    vb_tank = v_tb1 - v_tb2
    w_load_open = float(_trapezoid(v_load_a**2 / r_load, t))
    w_amb_in = float(_trapezoid(3.3 * (-i_vamb), t))
    w_load_closed = float(_trapezoid(v_load_b**2 / r_load, t))
    e_res_end = float(0.5 * c_res * v_res_b[-1] ** 2)

    late = t >= 1.2e-3
    open_vtank_late_pk = float(np.max(np.abs(va_tank[late])))
    open_vload_late_dc = float(np.mean(v_load_a[late]))
    closed_vtank_late_pk = float(np.max(np.abs(vb_tank[late])))
    closed_vload_end = float(v_load_b[-1])
    seed_amplification = w_load_open / e_seed

    # Monotonic reservoir depletion check on C_res (allow tiny 1e-6 V numerical ripple at most)
    max_dv_res = float(np.max(np.diff(v_res_b)))
    strict_closed_bound = w_load_closed < (e_box_0 - e_res_end)

    passed = (
        audit["is_physical_cots"]
        and open_vtank_late_pk > 2.0
        and open_vload_late_dc > 0.8
        and seed_amplification > 1.0e5
        and w_amb_in > w_load_open
        and max_dv_res <= 1e-5
        and v_res_b[-1] < 1.2
        and closed_vtank_late_pk < 100e-6
        and abs(closed_vload_end) < 1e-3
        and w_load_closed > 1e-9
        and strict_closed_bound
    )

    return {
        "id": "B176_03",
        "netlist": cir.name,
        "classification": audit["classification"],
        "modules": ["M176"],
        "theorem_name": (
            "Self-Starting 2N3904 Harvester Open Ambient Overtake vs. Sealed Closed-Reservoir Exhaustion "
            "(nofOsc_p08_open_limit_cycle_seed_energy_overtake_and_amplification_ratio, "
            "nofOsc_p08_closed_box_harvested_energy_ceiling)"
        ),
        "theoretical_value": (
            "Open (1 mV / 5 fJ seed): self-starts to steady DC harvest W_load >> 100x E_seed (< W_amb); "
            "Closed (Cres=220nF @ 3.3V, 0 external sources): V_res depletes monotonically, oscillation dies, "
            "W_load < E_box(0) = 1197.9 nJ"
        ),
        "spice_measured": (
            f"Open: V_load={open_vload_late_dc:.3f} V DC, W_load={w_load_open*1e6:.3f} uJ "
            f"({seed_amplification:.2e}x E_seed, W_amb={w_amb_in*1e6:.2f} uJ) | "
            f"Closed: V_res 3.300->{v_res_b[-1]:.3f} V, late V_tank={closed_vtank_late_pk*1e6:.2f} uV (dead), "
            f"W_load={w_load_closed*1e9:.2f} nJ < E_drained={(e_box_0-e_res_end)*1e9:.1f} nJ < E_box0={e_box_0*1e9:.1f} nJ"
        ),
        "rel_error_or_drift": f"{w_load_closed / e_box_0:.3e}",
        "bench_tier": "Tier 1 ($6 COTS Twin 2N3904 Cross-Coupled Tank + 1N4148 Rectifier: 3.3V Supply vs 220nF Cap)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "seed_energy_fJ": round(e_seed * 1e15, 6),
            "open_ambient": {
                "late_vtank_pk_V": round(open_vtank_late_pk, 6),
                "late_vload_dc_V": round(open_vload_late_dc, 6),
                "cumulative_w_load_uJ": round(w_load_open * 1e6, 6),
                "cumulative_w_amb_uJ": round(w_amb_in * 1e6, 6),
                "seed_energy_amplification_ratio": seed_amplification,
            },
            "closed_reservoir": {
                "initial_box_energy_nJ": round(e_box_0 * 1e9, 4),
                "final_reservoir_energy_nJ": round(e_res_end * 1e9, 4),
                "vres_start_V": round(float(v_res_b[0]), 6),
                "vres_end_V": round(float(v_res_b[-1]), 6),
                "max_positive_dvres_V": max_dv_res,
                "late_vtank_pk_uV": round(closed_vtank_late_pk * 1e6, 6),
                "final_vload_mV": round(closed_vload_end * 1e3, 6),
                "cumulative_w_load_nJ": round(w_load_closed * 1e9, 6),
                "strictly_below_initial_box_energy": strict_closed_bound,
            },
            "scrutiny_audit": audit,
        },
    }


def verify_b176_04(cir_dir: Path) -> dict:
    cir = cir_dir / CIR_FILES[3]
    audit = classify_cir_scrutiny(cir)
    n_inductors = audit["element_counts"].get("L", 0) + audit["element_counts"].get("K", 0)
    rt, t, sigs = run_ngspice_in_tmp(cir, "b176_04.dat")
    v1p, v1n, v2p, v2n, vo1p, vo1n, vo2p, vo2n = sigs

    dur = float(t[-1] - t[0])
    v1 = v1p - v1n
    v2 = v2p - v2n
    vo1 = vo1p - vo1n
    vo2 = vo2p - vo2n

    # Differential load across each phase (2 x 1.0 kOhm single-ended = 2.0 kOhm differential equivalent)
    r_diff = 2000.0
    p1 = v1**2 / r_diff
    p2 = v2**2 / r_diff
    p2phi = p1 + p2

    v1_pk = float(np.max(np.abs(v1)))
    v2_pk = float(np.max(np.abs(v2)))
    v1_ac = v1 - float(_trapezoid(v1, t) / dur)
    v2_ac = v2 - float(_trapezoid(v2, t) / dur)
    v1_rms = math.sqrt(float(_trapezoid(v1_ac**2, t) / dur))
    v2_rms = math.sqrt(float(_trapezoid(v2_ac**2, t) / dur))
    corr = float(_trapezoid(v1_ac * v2_ac, t) / dur) / (v1_rms * v2_rms)
    phase_deg = math.degrees(math.acos(np.clip(corr, -1.0, 1.0)))

    p1_min = float(np.min(p1))
    p1_mean = float(_trapezoid(p1, t) / dur)
    p2phi_min = float(np.min(p2phi))
    p2phi_max = float(np.max(p2phi))
    p2phi_mean = float(_trapezoid(p2phi, t) / dur)
    min_to_max_2phi = p2phi_min / p2phi_max

    zc = np.where(np.diff(np.signbit(v1_ac)))[0]
    f_osc = ((len(zc) - 1) / 2.0) / float(t[zc[-1]] - t[zc[0]]) if len(zc) > 4 else 0.0

    passed = (
        audit["is_physical_cots"]
        and n_inductors == 0
        and v1_pk > 0.5
        and abs(v1_pk - v2_pk) / v1_pk < 0.02
        and abs(phase_deg - 90.0) < 1.5
        and p1_min / p1_mean < 1e-4
        and min_to_max_2phi > 0.80
        and float(np.max(np.abs(vo1))) > 0.4
        and float(np.max(np.abs(vo2))) > 0.4
    )

    return {
        "id": "B176_04",
        "netlist": cir.name,
        "classification": audit["classification"],
        "modules": ["M176"],
        "theorem_name": (
            "Inductorless (0-L) 2N3904/2N3906 Chiral Capacitive-Gyrator Quadrature Ring & Non-Zero "
            "Polyphase Power vs. Single-Phase Dropout (nofOsc_p07_twoPhase_constant_zero_ripple_power, "
            "nofOsc_p07_singlePhase_quarter_wave_dropout_contrast)"
        ),
        "theoretical_value": (
            "0 inductors (L_eff = C / gm^2); 90.00 deg quadrature V_C1, V_C2; "
            "single-phase P_1phi drops to 0 twice/cycle while two-phase P_2phi > 0 everywhere"
        ),
        "spice_measured": (
            f"0 L cards, f_osc={f_osc/1e3:.2f} kHz, V1_pk={v1_pk:.4f} V, V2_pk={v2_pk:.4f} V, "
            f"phase={phase_deg:.3f} deg; P_1phi_min={p1_min*1e9:.3f} nW (0.000% of mean), "
            f"P_2phi=[{p2phi_min*1e3:.4f}, {p2phi_max*1e3:.4f}] mW (min/max={min_to_max_2phi:.4f} > 0)"
        ),
        "rel_error_or_drift": f"{abs(phase_deg - 90.0) / 90.0:.3e}",
        "bench_tier": "Tier 1 ($4 COTS Inductorless 8x 2N3904 + 4x 2N3906 Gyrator-C Ring on 10nF Film Caps)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "inductor_and_k_card_count": n_inductors,
            "osc_freq_kHz": round(f_osc / 1e3, 4),
            "v1_pk_V": round(v1_pk, 6),
            "v2_pk_V": round(v2_pk, 6),
            "pnp_buffer_v1_pk_V": round(float(np.max(np.abs(vo1))), 6),
            "pnp_buffer_v2_pk_V": round(float(np.max(np.abs(vo2))), 6),
            "quadrature_phase_deg": round(phase_deg, 4),
            "single_phase_min_power_nW": round(p1_min * 1e9, 6),
            "single_phase_mean_power_mW": round(p1_mean * 1e3, 6),
            "two_phase_min_power_mW": round(p2phi_min * 1e3, 6),
            "two_phase_max_power_mW": round(p2phi_max * 1e3, 6),
            "two_phase_mean_power_mW": round(p2phi_mean * 1e3, 6),
            "two_phase_min_over_max_ratio": round(min_to_max_2phi, 6),
            "scrutiny_audit": audit,
        },
    }


def verify_b176_05(cir_dir: Path) -> dict:
    cir = cir_dir / CIR_FILES[4]
    audit = classify_cir_scrutiny(cir)
    rt, t, sigs = run_ngspice_in_tmp(cir, "b176_05.dat")
    v_la, v_lb, v_lc, v_dcu, v_dcm = sigs

    dur = float(t[-1] - t[0])
    p_unmatched = float(_trapezoid(v_la**2 / 5.0, t) / dur)
    p_conj = float(_trapezoid(v_lb**2 / 5.0, t) / dur)
    p_best_real = float(_trapezoid(v_lc**2 / 50.2494, t) / dur)
    boost_ac = p_conj / p_unmatched
    boost_over_best_real = p_conj / p_best_real

    vdc_unmatched = float(np.mean(v_dcu))
    vdc_conj = float(np.mean(v_dcm))
    pdc_unmatched = float(_trapezoid(v_dcu**2 / 20.0, t) / dur)
    pdc_conj = float(_trapezoid(v_dcm**2 / 20.0, t) / dur)

    # Exact complex MNA verification via scipy.linalg.solve with identical COTS ESR/DCR parasitics
    w = 2.0 * math.pi * 1.0e6
    zs_cots = 5.0 + 0.01 - 1j / (w * 3.1831e-9)
    zm_cots = 0.05 + 1j * w * 7.9577e-6
    i_a_mna = scipy_solve(np.array([[zs_cots + 5.0]], dtype=np.complex128), np.array([1.0 + 0.0j]))[0]
    i_b_mna = scipy_solve(
        np.array([[zs_cots + zm_cots + 5.0]], dtype=np.complex128), np.array([1.0 + 0.0j])
    )[0]
    p_a_mna = 0.5 * float(abs(i_a_mna) ** 2) * 5.0
    p_b_mna = 0.5 * float(abs(i_b_mna) ** 2) * 5.0
    boost_mna = p_b_mna / p_a_mna
    lean_ideal_boost = 26.0  # 1 + Q_s^2 / 4 = 1 + 100 / 4 = 26.0
    rel_cots_vs_ideal = abs(boost_ac - lean_ideal_boost) / lean_ideal_boost
    spice_vs_mna_rel_err = abs(boost_ac - boost_mna) / boost_mna

    passed = (
        audit["is_physical_cots"]
        and 25.35 <= boost_ac <= 26.05
        and rel_cots_vs_ideal < 0.025
        and spice_vs_mna_rel_err < 1e-3
        and p_conj > 5.0 * p_best_real
        and vdc_conj > 4.5 * max(vdc_unmatched, 1e-6)
        and pdc_conj > 20.0 * max(pdc_unmatched, 1e-9)
    )

    return {
        "id": "B176_05",
        "netlist": cir.name,
        "classification": audit["classification"],
        "modules": ["M176"],
        "theorem_name": (
            "1 MHz High-Q (Q_s = 10) Complex-Conjugate Harvester 26x Power Multiplication & 1N4148 Rectenna Tap "
            "(nofOsc_p09_equal_resistance_real_match_multiplication_factor, "
            "nofOsc_p10_b05_high_q10_resistive_vs_conjugate_26x_boost)"
        ),
        "theoretical_value": (
            "Ideal lossless boost 1 + Q_s^2/4 = 26.000x (25.693x with COTS Lm DCR=0.05 Ohm & Cs ESR=0.01 Ohm); "
            "beats optimal real resistor (50.25 Ohm) by > 5.3x"
        ),
        "spice_measured": (
            f"P_unmatched={p_unmatched*1e3:.4f} mW vs P_conj={p_conj*1e3:.4f} mW -> "
            f"Boost={boost_ac:.4f}x (MNA={boost_mna:.4f}x, {rel_cots_vs_ideal*100:.2f}% from ideal 26x; "
            f"P_best_real={p_best_real*1e3:.4f} mW); 1N4148 DC: {vdc_unmatched*1e3:.1f} mV -> {vdc_conj:.3f} V "
            f"({pdc_conj/max(pdc_unmatched,1e-12):.1f}x DC power)"
        ),
        "rel_error_or_drift": f"{spice_vs_mna_rel_err:.3e}",
        "bench_tier": "Tier 1 ($3 COTS 1 MHz Piezo/Antenna Source + 7.96uH Air Coil + 5 Ohm Load & 2x 1N4148)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "source_Q_s": 10.0,
            "p_unmatched_5ohm_mW": round(p_unmatched * 1e3, 6),
            "p_best_real_50p25ohm_mW": round(p_best_real * 1e3, 6),
            "p_conjugate_match_mW": round(p_conj * 1e3, 6),
            "ac_power_boost_spice": round(boost_ac, 6),
            "ac_power_boost_scipy_mna": round(boost_mna, 6),
            "lean_ideal_lossless_boost": lean_ideal_boost,
            "cots_vs_ideal_26x_rel_diff": round(rel_cots_vs_ideal, 6),
            "boost_over_best_pure_real_load": round(boost_over_best_real, 6),
            "rectenna_1n4148_dc_unmatched_V": round(vdc_unmatched, 6),
            "rectenna_1n4148_dc_conj_matched_V": round(vdc_conj, 6),
            "rectenna_1n4148_dc_power_boost": round(pdc_conj / max(pdc_unmatched, 1e-15), 4),
            "scrutiny_audit": audit,
        },
    }


def verify_b176_06(cir_dir: Path) -> dict:
    cir = cir_dir / CIR_FILES[5]
    audit = classify_cir_scrutiny(cir)
    rt, t, sigs = run_ngspice_in_tmp(cir, "b176_06.dat")
    v_super, v_sub, _, _ = sigs

    f_pump = 3.42e6
    f_subharm_target = 0.5 * f_pump  # 1.710000 MHz
    r_load = 15000.0

    early = t <= 2.5e-6
    late = t >= 45.0e-6
    tl = t[late]
    dur_l = float(tl[-1] - tl[0])

    super_early_pk = float(np.max(np.abs(v_super[early])))
    super_late_pk = float(np.max(np.abs(v_super[late])))
    sub_early_pk = float(np.max(np.abs(v_sub[early])))
    sub_late_pk = float(np.max(np.abs(v_sub[late])))

    p_load_super = float(_trapezoid(v_super[late] ** 2 / r_load, tl) / dur_l)
    p_load_sub = float(_trapezoid(v_sub[late] ** 2 / r_load, tl) / dur_l)

    vl = v_super[late]
    zc = np.where(np.diff(np.signbit(vl)))[0]
    tzc = [float(tl[i] - vl[i] * (tl[i + 1] - tl[i]) / (vl[i + 1] - vl[i])) for i in zc]
    f_meas = ((len(tzc) - 1) / 2.0) / (tzc[-1] - tzc[0]) if len(tzc) > 4 else 0.0
    subharm_freq_rel_err = abs(f_meas - f_subharm_target) / f_subharm_target

    passed = (
        audit["is_physical_cots"]
        and "D" in audit["element_counts"]
        and super_late_pk > 2.5
        and super_late_pk > 100.0 * super_early_pk
        and p_load_super > 200e-6
        and subharm_freq_rel_err < 1e-3
        and sub_late_pk < 10e-6
        and p_load_sub < 1e-12
    )

    return {
        "id": "B176_06",
        "netlist": cir.name,
        "classification": audit["classification"],
        "modules": ["M176"],
        "theorem_name": (
            "Balanced Dual-Varactor (DVAR) 2*f0 Parametric Subharmonic f0 Harvester Threshold & Power Generation "
            "(nofOsc_p06_active_power_generation_iff_pump_exceeds_loss, "
            "nofOsc_p10_b06_parametric_phase_conjugate_generator_master)"
        ),
        "theoretical_value": (
            "Balanced DVAR bridge cancels 2*f0 feedthrough; V_pump=1.85V (> threshold) self-starts "
            "exact f0 = f_pump/2 = 1.710 MHz subharmonic generation; V_pump=0.25V (< threshold) decays to 0"
        ),
        "spice_measured": (
            f"Super (V_p=1.85V): V_pk {super_early_pk*1e3:.1f} mV -> {super_late_pk:.4f} V at "
            f"f_0={f_meas/1e6:.6f} MHz (f_pump/2=1.710000 MHz), P_load={p_load_super*1e6:.2f} uW | "
            f"Sub (V_p=0.25V): V_pk {sub_early_pk*1e3:.1f} mV -> {sub_late_pk*1e6:.4f} uV (P_load={p_load_sub:.2e} W)"
        ),
        "rel_error_or_drift": f"{subharm_freq_rel_err:.3e}",
        "bench_tier": "Tier 2 ($4 COTS 2x 1SV149/BB135 Hyperabrupt Varactor Bridge + 100uH RF Coil + 15k Load)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 2: Intermediate RF / Active / Precision Bench",
        "metrics": {
            "f_pump_MHz": 3.42,
            "f_subharmonic_target_MHz": 1.71,
            "f_subharmonic_measured_MHz": round(f_meas / 1e6, 6),
            "subharmonic_freq_rel_err": subharm_freq_rel_err,
            "super_threshold": {
                "vpump_V": 1.85,
                "early_pk_mV": round(super_early_pk * 1e3, 4),
                "late_pk_V": round(super_late_pk, 6),
                "harvested_load_power_uW": round(p_load_super * 1e6, 4),
            },
            "sub_threshold": {
                "vpump_V": 0.25,
                "early_pk_mV": round(sub_early_pk * 1e3, 4),
                "late_pk_uV": round(sub_late_pk * 1e6, 6),
                "harvested_load_power_W": p_load_sub,
            },
            "scrutiny_audit": audit,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Pack 66 (Module_176) 6-Netlist 100% PHYSICAL_COTS ngspice-39 verification suite"
    )
    parser.add_argument(
        "--workdir",
        type=Path,
        default=WORKDIR,
        help="Output directory for nonordered_oscillation_harvesters_spice_results.json (default: script directory)",
    )
    parser.add_argument(
        "--cir-dir",
        type=Path,
        default=None,
        help="Directory containing nonordered_osc_01..nonordered_osc_06 .cir files (auto-detected if omitted)",
    )
    args = parser.parse_args()
    workdir = args.workdir.resolve()
    workdir.mkdir(parents=True, exist_ok=True)
    cir_dir = resolve_cir_dir(args.cir_dir, workdir)

    t_wall0 = time.perf_counter()
    results = [
        verify_b176_01(cir_dir),
        verify_b176_02(cir_dir),
        verify_b176_03(cir_dir),
        verify_b176_04(cir_dir),
        verify_b176_05(cir_dir),
        verify_b176_06(cir_dir),
    ]
    wall_s = round(time.perf_counter() - t_wall0, 3)

    passed_count = sum(1 for r in results if r["status"] == "PASS")
    failed_count = len(results) - passed_count

    scrutiny_counts = {"PHYSICAL_COTS": 0, "HYBRID_ANALOG": 0, "BEHAVIORAL_EMULATION": 0}
    tier_counts: dict[str, int] = {}
    for r in results:
        scrutiny_counts[r["classification"]] = scrutiny_counts.get(r["classification"], 0) + 1
        tn = r["bench_tier_normalized"]
        tier_counts[tn] = tier_counts.get(tn, 0) + 1

    payload = {
        "release": "v2.0.12",
        "simulator": "** ngspice-39 : Circuit level simulation program (+ scipy DOP853 & exact complex MNA)",
        "total_packs": 1,
        "total_netlists": 6,
        "total_benchmarks": 6,
        "passed": passed_count,
        "failed": failed_count,
        "m_modules_covered": 1,
        "m_modules_total": 1,
        "wall_time_s": wall_s,
        "scrutiny_counts_pack66": scrutiny_counts,
        "bench_tier_counts": tier_counts,
        "packs": [
            {
                "pack": PACK_NAME,
                "modules": "M176",
                "domain": (
                    "Non-Ordered Field Harmonic Oscillation, PT-Symmetric Wireless Dimer, "
                    "Inductorless Chiral Gyrator-C Ring, Open/Closed Thermodynamics, High-Q Conjugate "
                    "Rectenna & Dual-Varactor 2*f0 Parametric Harvester"
                ),
                "cir_count": 6,
                "scrutiny_counts": scrutiny_counts,
                "passed": passed_count,
                "total": len(results),
                "elapsed_s": wall_s,
            }
        ],
        "benchmarks": results,
    }

    out_json = workdir / "nonordered_oscillation_harvesters_spice_results.json"
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(
        f"Pack 66 (M176) Verification Complete: {passed_count}/{len(results)} PASS "
        f"| PHYSICAL_COTS={scrutiny_counts['PHYSICAL_COTS']}/6 | wall={wall_s:.2f}s"
    )
    for r in results:
        print(f"  [{r['status']}] {r['id']} ({r['classification']}): {r['spice_measured']}")
    if failed_count > 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
