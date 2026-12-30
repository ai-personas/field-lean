#!/usr/bin/env python3
"""
Pack 64 (B174_01 - B174_04) Reproducible SPICE + DOP853 Verification Suite
Module_174: Parametric Self-Start Threshold (m > 2/Q) vs. Closed Self-Pump Back-Action Dichotomy
Simulator: ngspice-39 + scipy.integrate.solve_ivp(..., method='DOP853', rtol=1e-12, atol=1e-14)
"""

import argparse
import json
import subprocess
import time
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import lambertw

_trapezoid = getattr(np, "trapezoid", getattr(np, "trapz", None))

WORKDIR = Path(__file__).resolve().parent
PACK_NAME = "pack_64_m174_parametric_threshold_vs_back_action_dichotomy"

# Shared circuit constants
L_TANK = 10e-3  # 10 mH
R_COIL = 2.0  # 2 Ohm
C0 = 1e-6  # 1 uF
S0 = 1.0 / C0  # 1e6 F^-1
W0 = 1.0 / np.sqrt(L_TANK * C0)  # 10000 rad/s
F0 = W0 / (2.0 * np.pi)  # 1591.5494 Hz
T0 = 1.0 / F0  # 628.3185 us
Q0 = W0 * L_TANK / R_COIL  # 50.0
M_TH = 2.0 / Q0  # 0.04
C_FILT = 10e-6  # 10 uF
R_LOAD = 2200.0  # 2.2 kOhm
GAMMA3 = 0.002  # Cubic varactor stiffening (V^-2)


def run_ngspice(cir_name: str, workdir: Path) -> float:
    cir_path = workdir / cir_name
    log_path = workdir / (cir_path.stem + ".log")
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["ngspice", "-b", str(cir_path)],
        cwd=str(workdir),
        capture_output=True,
        text=True,
        check=False,
    )
    elapsed = time.perf_counter() - t0
    log_path.write_text(proc.stdout + "\n" + proc.stderr)
    if proc.returncode != 0:
        raise RuntimeError(f"ngspice failed on {cir_name} (rc={proc.returncode})")
    return elapsed


def load_wrdata(dat_name: str, workdir: Path) -> dict[str, np.ndarray]:
    path = workdir / dat_name
    with path.open("r") as f:
        header = f.readline().strip().split()
    arr = np.loadtxt(path, skiprows=1)
    return {name: arr[:, i] for i, name in enumerate(header)}


def verify_b174_01(workdir: Path) -> dict:
    rt = run_ngspice("b174_01.cir", workdir)
    d = load_wrdata("b174_01.dat", workdir)
    t = d["time"]
    vc0 = d["v(n_c0in)"] - d["v(n_mod)"]
    vdc = d["v(n_dcp)"] - d["v(n_dcn)"]

    init_pk = float(np.max(np.abs(vc0[t < 0.002])))
    late_mask = t >= 0.13
    late_vc0_pk = float(np.max(np.abs(vc0[late_mask])))
    late_vdc_avg = float(np.mean(vdc[late_mask]))
    max_vdc = float(np.max(np.abs(vdc)))
    decay_ratio = late_vc0_pk / init_pk

    passed = (late_vc0_pk < 10e-6) and (abs(late_vdc_avg) < 1e-6) and (max_vdc < 1e-6)
    return {
        "id": "B174_01",
        "classification": "HYBRID_ANALOG",
        "modules": ["M174"],
        "theorem_name": "Sub-Threshold Ambient Parametric Pump Exponential Decay (m = 0.02 < 2/Q = 0.04; parPmp_parametric_self_start_threshold_iff)",
        "theoretical_value": "m = 0.02 < 2/Q0 = 0.04 => gamma = -50 s^-1, V_C0 decays to < 10 uV, V_load ~ 0 V",
        "spice_measured": f"V_C0_pk(late)={late_vc0_pk*1e6:.3f} uV (from {init_pk*1e3:.2f} mV seed, decay={decay_ratio:.2e}), V_load={late_vdc_avg*1e9:.4f} nV",
        "rel_error_or_drift": f"{decay_ratio:.3e}",
        "bench_tier": "Tier 1 ($8 COTS 10mH Inductor + 1uF Film/Varactor + 4x 1N4148 Bridge + 2.2k Load)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "m": 0.02,
            "m_threshold": M_TH,
            "seed_v_mV": round(init_pk * 1e3, 6),
            "late_vc0_pk_uV": round(late_vc0_pk * 1e6, 6),
            "late_vdc_avg_nV": round(late_vdc_avg * 1e9, 6),
            "max_vdc_uV": round(max_vdc * 1e6, 6),
            "decay_ratio": decay_ratio,
        },
    }


def verify_b174_02(workdir: Path) -> dict:
    rt = run_ngspice("b174_02.cir", workdir)
    d = load_wrdata("b174_02.dat", workdir)
    t = d["time"]
    vc0 = d["v(n_c0in)"] - d["v(n_mod)"]
    vmod = d["v(n_mod)"]
    vtank = d["v(n_tank)"]
    vdc = d["v(n_loadp)"] - d["v(n_dcn)"]
    iL = d["i(L1)"]
    ic0 = d["i(V_c0)"]
    ibr = d["i(V_br)"]
    idc = d["i(V_dc)"]

    # Measure over exact 20 tank periods in deep steady state (t >= 0.47 s)
    t_start = 0.47
    t_end = t_start + 20.0 * T0
    w = (t >= t_start) & (t <= t_end)
    tw = t[w]
    dur = float(tw[-1] - tw[0])

    vc0_pk = float(np.max(np.abs(vc0[w])))
    vdc_avg = float(np.mean(vdc[w]))
    vdc_ripple = float(np.ptp(vdc[w]))

    # Mechanical pull power P_mech = <0.5 * C0 * V_C0^2 * d/dt(m*sin(2*w0*t))>
    p_mech_analytic = float(
        _trapezoid(0.5 * C0 * vc0[w] ** 2 * (2.0 * W0 * 0.15 * np.cos(2.0 * W0 * tw)), tw) / dur
    )
    p_mech_elec = float(_trapezoid(-vmod[w] * ic0[w], tw) / dur)
    p_load = float(_trapezoid(vdc[w] ** 2 / R_LOAD, tw) / dur)
    p_coil = float(_trapezoid(R_COIL * iL[w] ** 2, tw) / dur)
    p_diodes = float(_trapezoid(vtank[w] * ibr[w] - vdc[w] * idc[w], tw) / dur)
    p_diss = p_load + p_coil + p_diodes

    rel_closure = abs(p_mech_analytic - p_diss) / p_mech_analytic
    rel_closure_elec = abs(p_mech_elec - p_diss) / p_mech_elec

    passed = (vdc_avg > 1.5) and (p_load > 1.0e-3) and (rel_closure < 2e-3)
    return {
        "id": "B174_02",
        "classification": "HYBRID_ANALOG",
        "modules": ["M174"],
        "theorem_name": "Super-Threshold Ambient Pump + Cubic Varactor Limit Cycle & Mechanical-Electrical Energy Closure (m = 0.15 > 2/Q = 0.04)",
        "theoretical_value": "Self-start from 1 mV seed to steady DC output; P_mech = P_load + P_coil + P_diodes (0% deficit)",
        "spice_measured": (
            f"V_load={vdc_avg:.4f} V (ripple {vdc_ripple*1e3:.1f} mV), V_C0_pk={vc0_pk:.4f} V, "
            f"P_mech={p_mech_analytic*1e3:.4f} mW vs P_sum={p_diss*1e3:.4f} mW "
            f"(P_load={p_load*1e3:.4f}, P_coil={p_coil*1e3:.4f}, P_diodes={p_diodes*1e3:.4f} mW)"
        ),
        "rel_error_or_drift": f"{rel_closure:.3e}",
        "bench_tier": "Tier 1 ($8 COTS 10mH Inductor + 1uF Film/Varactor + 4x 1N4148 Bridge + 2.2k Load)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "m": 0.15,
            "gamma3_V_inv2": GAMMA3,
            "vc0_pk_V": round(vc0_pk, 6),
            "vdc_avg_V": round(vdc_avg, 6),
            "vdc_ripple_mV": round(vdc_ripple * 1e3, 4),
            "p_mech_analytic_mW": round(p_mech_analytic * 1e3, 6),
            "p_mech_elec_mW": round(p_mech_elec * 1e3, 6),
            "p_load_mW": round(p_load * 1e3, 6),
            "p_coil_mW": round(p_coil * 1e3, 6),
            "p_diodes_mW": round(p_diodes * 1e3, 6),
            "p_diss_total_mW": round(p_diss * 1e3, 6),
            "rel_energy_closure_err": rel_closure,
            "rel_energy_closure_elec_err": rel_closure_elec,
        },
    }


def verify_b174_03(workdir: Path) -> dict:
    rt = run_ngspice("b174_03.cir", workdir)
    d = load_wrdata("b174_03.dat", workdir)
    t = d["time"]
    vc0_a = d["v(n_tanka)"] - d["v(n_moda)"]
    vdc_a = d["v(n_dcpa)"] - d["v(n_dcna)"]
    vc0_b = d["v(n_tankb)"] - d["v(n_modb)"]
    vdc_b = d["v(n_dcpb)"] - d["v(n_dcnb)"]

    w = t >= 0.22
    vc0_a_pk = float(np.max(np.abs(vc0_a[w])))
    vdc_a_avg = float(np.mean(vdc_a[w]))
    vc0_b_pk = float(np.max(np.abs(vc0_b[w])))
    vdc_b_avg = float(np.mean(vdc_b[w]))
    p_load_b = float(np.mean(vdc_b[w] ** 2 / R_LOAD))
    amp_ratio = vc0_b_pk / max(vc0_a_pk, 1e-18)

    passed = (vc0_a_pk < 10e-6) and (abs(vdc_a_avg) < 1e-6) and (vc0_b_pk > 1.0) and (vdc_b_avg > 0.2)
    return {
        "id": "B174_03",
        "classification": "HYBRID_ANALOG",
        "modules": ["M174"],
        "theorem_name": "Mathieu Parametric Threshold Boundary Sweep (m = 0.03 vs m = 0.08 across 2/Q_eff = 0.04; parPmp_parametric_self_start_threshold_iff)",
        "theoretical_value": "Sharp bifurcation at 2/Q_eff = 0.04: m=0.03 decays to uV (V_dc~0); m=0.08 self-starts to V_dc > 0.2 V",
        "spice_measured": (
            f"m=0.03: V_C0_pk={vc0_a_pk*1e6:.3f} uV, V_load={vdc_a_avg*1e9:.4f} nV | "
            f"m=0.08: V_C0_pk={vc0_b_pk:.4f} V, V_load={vdc_b_avg:.4f} V (P_load={p_load_b*1e3:.4f} mW, ratio={amp_ratio:.2e}x)"
        ),
        "rel_error_or_drift": f"{1.0 / amp_ratio:.3e}",
        "bench_tier": "Tier 1 ($8 COTS Dual-Channel Parametric Tank + 4x 1N4148 Bridge Sweep)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "m_sub": 0.03,
            "m_super": 0.08,
            "m_threshold": M_TH,
            "sub_vc0_pk_uV": round(vc0_a_pk * 1e6, 6),
            "sub_vdc_avg_nV": round(vdc_a_avg * 1e9, 6),
            "super_vc0_pk_V": round(vc0_b_pk, 6),
            "super_vdc_avg_V": round(vdc_b_avg, 6),
            "super_p_load_mW": round(p_load_b * 1e3, 6),
            "amplitude_separation_ratio": amp_ratio,
        },
    }


def run_b174_04_dop853() -> dict:
    """High-precision DOP853 cross-check of the closed self-pumped electromechanical box."""
    e0 = 20e-6
    m0 = 0.15
    alpha = 1.0
    K = 2.0 * e0 / (m0 ** 2)  # 1.77777778e-3 N/m (== C_m in analog)
    wm = 2.0 * W0  # 20000 rad/s
    M = K / (wm ** 2)  # 4.44444444e-12 kg
    Qm = 1000.0
    bm = M * wm / Qm

    # Exact 1N4148 DC parameters at TNOM=27C (300.15 K)
    Is = 2.52e-9
    Rs = 0.568
    N_d = 1.752
    Vt = 1.380649e-23 * 300.15 / 1.602176634e-19
    nVt = N_d * Vt
    a_d = 2.0 * Rs
    b_d = 2.0 * nVt

    def two_diode_current(v_diff: float) -> float:
        if v_diff < -0.5:
            return -Is
        u = (v_diff + a_d * Is) / b_d
        if u > 500.0:
            return (v_diff - b_d * np.log(v_diff / (a_d * Is))) / a_d
        z = (a_d * Is / b_d) * np.exp(u)
        w_val = float(np.real(lambertw(z)))
        return (b_d / a_d) * w_val - Is

    def rhs(t: float, y: np.ndarray) -> list[float]:
        iL, vc0, vdc, x, vx = y
        v_cap = vc0 * (1.0 + alpha * x) + GAMMA3 * (vc0 ** 3)
        ip = two_diode_current(v_cap - vdc)
        in_ = two_diode_current(-v_cap - vdc)
        i_br_ac = ip - in_
        i_br_dc = ip + in_
        diL = (-R_COIL * iL - v_cap) / L_TANK
        dvc0 = (iL - i_br_ac) / C0
        dvdc = (i_br_dc - vdc / R_LOAD) / C_FILT
        Fx = -0.5 * C0 * alpha * (vc0 ** 2)
        dvx = (Fx - bm * vx - K * x) / M
        return [diL, dvc0, dvdc, vx, dvx]

    t0 = time.perf_counter()
    sol = solve_ivp(
        rhs,
        [0.0, 0.35],
        [0.0, 1e-3, 0.0, m0, 0.0],
        method="DOP853",
        rtol=1e-12,
        atol=1e-14,
        max_step=25e-6,
    )
    elapsed = time.perf_counter() - t0
    iL, vc0, vdc, x, vx = sol.y
    H_elec = 0.5 * L_TANK * iL**2 + 0.5 * C0 * (1.0 + alpha * x) * vc0**2 + 0.25 * C0 * GAMMA3 * vc0**4 + 0.5 * C_FILT * vdc**2
    H_mod = 0.5 * K * x**2 + 0.5 * M * vx**2
    H_tot = H_elec + H_mod
    dH = np.diff(H_tot)

    return {
        "runtime_s": round(elapsed, 3),
        "steps": int(len(sol.t)),
        "H_tot_0_uJ": float(H_tot[0] * 1e6),
        "H_tot_end_uJ": float(H_tot[-1] * 1e6),
        "peak_vc0_V": float(np.max(np.abs(vc0))),
        "peak_vdc_V": float(np.max(vdc)),
        "final_vc0_uV": float(np.max(np.abs(vc0[sol.t >= 0.33])) * 1e6),
        "final_vdc_uV": float(vdc[-1] * 1e6),
        "max_dH_rel": float(np.max(dH) / H_tot[0]),
        "energy_drained_pct": float((1.0 - H_tot[-1] / H_tot[0]) * 100.0),
    }


def verify_b174_04(workdir: Path) -> dict:
    rt_spice = run_ngspice("b174_04.cir", workdir)
    d = load_wrdata("b174_04.dat", workdir)
    t = d["time"]
    vc0 = d["v(n_c0in)"] - d["v(n_mod)"]
    vdc = d["v(n_dcp)"] - d["v(n_dcn)"]
    iL = d["i(L1)"]
    xm = d["v(n_xm)"]
    im = d["i(L_m)"]

    Cm = 1.77777778e-3
    Lm = 1.40625e-6
    H_elec = 0.5 * L_TANK * iL**2 + 0.5 * C0 * (1.0 + xm) * vc0**2 + 0.25 * C0 * GAMMA3 * vc0**4 + 0.5 * C_FILT * vdc**2
    H_mod = 0.5 * Cm * xm**2 + 0.5 * Lm * im**2
    H_tot = H_elec + H_mod
    dH = np.diff(H_tot)

    h0_uJ = float(H_tot[0] * 1e6)
    hend_uJ = float(H_tot[-1] * 1e6)
    pk_vc0 = float(np.max(np.abs(vc0)))
    pk_vdc = float(np.max(vdc))
    fin_vc0_uV = float(np.max(np.abs(vc0[t >= 0.33])) * 1e6)
    fin_vdc_uV = float(vdc[-1] * 1e6)
    max_dH_rel = float(np.max(dH) / H_tot[0])
    drained_pct = float((1.0 - H_tot[-1] / H_tot[0]) * 100.0)

    dop = run_b174_04_dop853()
    vc0_parity_err = abs(pk_vc0 - dop["peak_vc0_V"]) / dop["peak_vc0_V"]
    vdc_parity_err = abs(pk_vdc - dop["peak_vdc_V"]) / dop["peak_vdc_V"]

    passed = (
        abs(h0_uJ - 20.0) < 0.01
        and hend_uJ < 0.005
        and fin_vdc_uV < 1.0
        and fin_vc0_uV < 1.0
        and max_dH_rel < 1e-6
        and dop["max_dH_rel"] < 1e-12
        and vc0_parity_err < 0.01
    )
    return {
        "id": "B174_04",
        "classification": "HYBRID_ANALOG",
        "modules": ["M174"],
        "theorem_name": "Closed Self-Pumped Coupled Electromechanical Box Exact Back-Action Drain (F_x = -0.5*S0*alpha*q^2; ngspice-39 + DOP853)",
        "theoretical_value": "d/dt(H_elec + H_mod) <= 0 monotonically from E0=20 uJ to 0 uJ; steady V_load = 0 V, P_load = 0 W",
        "spice_measured": (
            f"ngspice: H_tot {h0_uJ:.4f}->{hend_uJ:.6f} uJ ({drained_pct:.4f}% drained), peak V_C0={pk_vc0:.4f} V, "
            f"final V_load={fin_vdc_uV:.4f} uV, max(dH)/H0={max_dH_rel:.2e} | "
            f"DOP853: peak V_C0={dop['peak_vc0_V']:.4f} V (parity {vc0_parity_err*100:.2f}%), "
            f"H_tot_end={dop['H_tot_end_uJ']:.6f} uJ, max(dH)/H0={dop['max_dH_rel']:.2e}"
        ),
        "rel_error_or_drift": f"{vc0_parity_err:.3e}",
        "bench_tier": "Tier 2 (Coupled 2*w0 Mechanical/MEMS Resonator + COTS RLC Tank & 4x 1N4148 Bridge)",
        "runtime_s": round(rt_spice + dop["runtime_s"], 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 2: Intermediate RF / Active / Precision Bench",
        "metrics": {
            "ngspice": {
                "runtime_s": round(rt_spice, 3),
                "H_tot_0_uJ": round(h0_uJ, 6),
                "H_tot_end_uJ": round(hend_uJ, 6),
                "peak_vc0_V": round(pk_vc0, 6),
                "peak_vdc_V": round(pk_vdc, 6),
                "final_vc0_uV": round(fin_vc0_uV, 6),
                "final_vdc_uV": round(fin_vdc_uV, 6),
                "max_dH_rel": max_dH_rel,
                "energy_drained_pct": round(drained_pct, 6),
            },
            "dop853": dop,
            "ngspice_vs_dop853_vc0_peak_rel_err": vc0_parity_err,
            "ngspice_vs_dop853_vdc_peak_rel_err": vdc_parity_err,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Pack 64 (Module_174) SPICE + DOP853 verification suite"
    )
    parser.add_argument(
        "--workdir",
        type=Path,
        default=WORKDIR,
        help="Directory containing b174_01.cir .. b174_04.cir (default: script directory)",
    )
    args = parser.parse_args()
    workdir = args.workdir.resolve()

    t_wall0 = time.perf_counter()
    results = [
        verify_b174_01(workdir),
        verify_b174_02(workdir),
        verify_b174_03(workdir),
        verify_b174_04(workdir),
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
        "release": "v2.0.11",
        "simulator": "** ngspice-39 : Circuit level simulation program (+ scipy DOP853 rtol=1e-12, atol=1e-14)",
        "total_packs": 1,
        "total_netlists": 4,
        "total_benchmarks": 4,
        "passed": passed_count,
        "failed": failed_count,
        "m_modules_covered": 1,
        "m_modules_total": 1,
        "wall_time_s": wall_s,
        "scrutiny_counts_pack64": scrutiny_counts,
        "bench_tier_counts": tier_counts,
        "packs": [
            {
                "pack": PACK_NAME,
                "modules": "M174",
                "domain": "Parametric Self-Start Threshold (m > 2/Q) vs. Closed Self-Pump Back-Action Dichotomy",
                "cir_count": 4,
                "scrutiny_counts": scrutiny_counts,
                "passed": passed_count,
                "total": len(results),
                "elapsed_s": wall_s,
            }
        ],
        "benchmarks": results,
    }

    out_json = workdir / "parametric_self_start_spice_results.json"
    out_json.write_text(json.dumps(payload, indent=2) + "\n")

    print(f"Pack 64 (M174) Verification Complete: {passed_count}/{len(results)} PASS (wall={wall_s:.2f}s)")
    for r in results:
        print(f"  [{r['status']}] {r['id']}: {r['spice_measured']}")
    if failed_count > 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
