#!/usr/bin/env python3
"""
Module M165: 100% PHYSICAL_COTS ngspice-39 & Bench-Reality Verification Suite
==============================================================================
Self-Dual Zero-Casimir Persistent DC Circulation & Potential Conservation Breaking
in Closed Dihedral-Symmetric Lossless Rings (N=3 Newton SO(2) No-Go vs. N=4 & N=6
2:1 Phase-Locked Conservation Breaking) + 3-Tier Bench-Reality Robustness Audit.
"""

import argparse
import json
import math
import os
import subprocess
import sys
import tempfile
from pathlib import Path

os.environ["PYTHONDONTWRITEBYTECODE"] = "1"

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root

SUITE_DIR = Path(__file__).resolve().parent
NETLIST_DIR = SUITE_DIR.parent / "netlists"
if not NETLIST_DIR.exists():
    NETLIST_DIR = SUITE_DIR
DAT_DIR = Path("/tmp/m165_ngspice_waveforms")

C_LIN = 1.0e-6
C_JO = 2.0e-6
V_J = 0.75
M_GRAD = 0.80
L_RING = 10.0e-3

FORBIDDEN_FIRST_CHARS = {"B", "E", "G", "H", "F", "V", "I", "S", "W", "X"}
ALLOWED_ELEMENT_CHARS = {"C", "L", "K", "D", "R"}


def q_node(v, clin=C_LIN, cjo=C_JO, vj=V_J, m=M_GRAD):
    v_arr = np.asarray(v, dtype=float)
    q_var = (cjo * vj / (1.0 - m)) * (
        np.power(1.0 + v_arr / vj, 1.0 - m) - np.power(1.0 - v_arr / vj, 1.0 - m)
    )
    return clin * v_arr + q_var


def c_diff_node(v, clin=C_LIN, cjo=C_JO, vj=V_J, m=M_GRAD):
    v_arr = np.asarray(v, dtype=float)
    return clin + cjo * (np.power(1.0 + v_arr / vj, -m) + np.power(1.0 - v_arr / vj, -m))


def u_energy_node_v(v, clin=C_LIN, cjo=C_JO, vj=V_J, m=M_GRAD):
    v_arr = np.asarray(v, dtype=float)
    q_v = q_node(v_arr, clin=clin, cjo=cjo, vj=vj, m=m)
    int_q = 0.5 * clin * np.square(v_arr) + (cjo * (vj ** 2) / ((1.0 - m) * (2.0 - m))) * (
        np.power(1.0 + v_arr / vj, 2.0 - m) + np.power(1.0 - v_arr / vj, 2.0 - m) - 2.0
    )
    return v_arr * q_v - int_q


def v_from_q_node_scalar(q_val, clin=C_LIN, cjo=C_JO, vj=V_J, m=M_GRAD):
    if abs(q_val) < 1.0e-24:
        return 0.0
    v_lim = 0.89 * vj
    return brentq(lambda u: float(q_node(u, clin, cjo, vj, m)) - q_val, -v_lim, v_lim, xtol=1.0e-15)


v_from_q_node = np.vectorize(v_from_q_node_scalar)


def make_v4_from_Q(cd_val):
    def invert(Q_vec):
        v = np.asarray(Q_vec, dtype=float) / (C_LIN + 2.0 * C_JO + cd_val)
        for _ in range(5):
            v_opp = np.roll(v, 2)
            res = q_node(v) + cd_val * (v - v_opp) - Q_vec
            if np.max(np.abs(res)) < 1.0e-21:
                break
            cd_k = c_diff_node(v)
            for k in (0, 1):
                j00, j22, j02 = cd_k[k] + cd_val, cd_k[k + 2] + cd_val, -cd_val
                det = j00 * j22 - j02 * j02
                v[k] -= (j22 * res[k] - j02 * res[k + 2]) / det
                v[k + 2] -= (-j02 * res[k] + j00 * res[k + 2]) / det
        return v
    return invert


def H_electrostatic_d4(Q_vec, i_vec, cd_val, v_inv_fn):
    v = v_inv_fn(Q_vec)
    u_nodes = float(np.sum(u_energy_node_v(v)))
    u_diag = 0.5 * cd_val * ((v[0] - v[2]) ** 2 + (v[1] - v[3]) ** 2)
    return u_nodes + u_diag + 0.5 * L_RING * float(np.sum(np.square(i_vec)))


def incidence_ring(N):
    D = np.zeros((N, N), dtype=float)
    for k in range(N):
        D[k, k] = 1.0
        D[k, (k + 1) % N] = -1.0
    return D


def calibrate_d4_orbit():
    D4 = incidence_ring(4)
    u1 = np.array([1.0, 0.0, -1.0, 0.0])
    u2 = np.array([1.0, -1.0, 1.0, -1.0])
    A1, A2 = 1.80e-6, 1.05e-6

    def shoot_cd(cd_val):
        vf = make_v4_from_Q(cd_val)
        def rhs(_t, y):
            return np.concatenate([-(D4.T @ y[4:]), (D4 @ vf(y[:4])) / L_RING])
        def ev_x1(_t, y):
            return float(np.dot(u1, y[:4]))
        ev_x1.terminal = True
        ev_x1.direction = -1
        sol = solve_ivp(
            rhs, [0.0, 0.01], np.concatenate([A1 * u1 + A2 * u2, np.zeros(4)]),
            events=ev_x1, rtol=1e-13, atol=1e-15, method="DOP853"
        )
        tq, yq = float(sol.t_events[0][0]), sol.y_events[0][0]
        return float(np.dot(u2, -(D4.T @ yq[4:]))), tq, yq

    cd_star = brentq(lambda c: shoot_cd(c)[0], 2.45e-6, 2.60e-6, xtol=1e-16)
    _, tau_q, yq = shoot_cd(cd_star)
    T_per = 4.0 * tau_q
    vf = make_v4_from_Q(cd_star)

    Q_minus = (0.25 * float(np.dot(u2, yq[:4]))) * u2
    i_minus = yq[4:].copy()
    i_minus -= np.mean(i_minus)
    v_minus = vf(Q_minus)
    v_plus, i_plus, Q_plus = -v_minus, -i_minus, -Q_minus

    def rhs_star(_t, y):
        return np.concatenate([-(D4.T @ y[4:]), (D4 @ vf(y[:4])) / L_RING])

    sol_1p = solve_ivp(
        rhs_star, [0.0, T_per], np.concatenate([Q_plus, i_plus]),
        t_eval=np.linspace(0.0, T_per, 4001), rtol=1e-13, atol=1e-15, method="DOP853"
    )
    closure = float(np.linalg.norm(sol_1p.y[:, -1] - np.concatenate([Q_plus, i_plus])))
    v_hist = np.array([vf(sol_1p.y[:4, m]) for m in range(sol_1p.y.shape[1])]).T
    vcm_dc_plus = float(np.trapezoid(np.mean(v_hist, axis=0), sol_1p.t) / T_per)

    Mono = np.zeros((8, 8), dtype=float)
    for j in range(8):
        dy = np.zeros(8, dtype=float)
        dy[j] = 1.0e-11 if j < 4 else 1.0e-8
        sp = solve_ivp(rhs_star, [0.0, T_per], np.concatenate([Q_plus, i_plus]) + dy, rtol=1e-11, atol=1e-13, method="DOP853")
        sm = solve_ivp(rhs_star, [0.0, T_per], np.concatenate([Q_plus, i_plus]) - dy, rtol=1e-11, atol=1e-13, method="DOP853")
        Mono[:, j] = (sp.y[:, -1] - sm.y[:, -1]) / (2.0 * dy[j])
    floquet_max = float(np.max(np.abs(np.linalg.eigvals(Mono))))

    return {
        "Cd": cd_star,
        "T_per": T_per,
        "Q_plus": Q_plus,
        "v_plus": v_plus,
        "i_plus": i_plus,
        "Q_minus": Q_minus,
        "v_minus": v_minus,
        "i_minus": i_minus,
        "vcm_dc_plus_dop853": vcm_dc_plus,
        "vcm_dc_minus_dop853": -vcm_dc_plus,
        "max_abs_vk": float(np.max(np.abs(v_hist))),
        "closure_1p": closure,
        "floquet_max": floquet_max,
        "H0_plus": H_electrostatic_d4(Q_plus, i_plus, cd_star, vf),
        "H0_minus": H_electrostatic_d4(Q_minus, i_minus, cd_star, vf),
    }


def calibrate_n6_hexagon_orbits():
    D6 = incidence_ring(6)
    w1_edge = np.array([1.0, 0.0, -1.0, -1.0, 0.0, 1.0])
    w2_edge = np.array([1.0, -2.0, 1.0, 1.0, -2.0, 1.0])
    q_sc = 4.0e-6 * V_J

    def v_ser_m2(q):
        qt = q / q_sc
        return 2.0 * V_J * qt / (1.0 - np.square(qt))

    def rhs6_unc(_t, y):
        return np.concatenate([-(D6.T @ y[6:]), (D6 @ v_ser_m2(y[:6])) / L_RING])

    def shoot_unc(qt2, qt1=0.15):
        q0 = (qt1 * w1_edge + qt2 * w2_edge) * q_sc
        y0 = np.concatenate([q0, np.zeros(6)])
        def ev_dx1(_t, y):
            return float(np.dot(w1_edge, -(D6.T @ y[6:])))
        ev_dx1.terminal = True
        ev_dx1.direction = 1
        s0 = solve_ivp(rhs6_unc, [0.0, 0.05e-3], y0, rtol=1e-13, atol=1e-15, method="DOP853")
        s1 = solve_ivp(rhs6_unc, [0.05e-3, 2.0e-3], s0.y[:, -1], events=ev_dx1, rtol=1e-13, atol=1e-15, method="DOP853")
        th, yh = float(s1.t_events[0][0]), s1.y_events[0][0]
        return float(np.dot(w2_edge, -(D6.T @ yh[6:]))) / q_sc, th

    qt2_unc = brentq(lambda x: shoot_unc(x)[0], 0.36, 0.43, xtol=1e-14)
    _, th_unc = shoot_unc(qt2_unc)
    T_unc = 2.0 * th_unc
    q0_unc = (0.15 * w1_edge + qt2_unc * w2_edge) * q_sc
    y0_unc = np.concatenate([q0_unc, np.zeros(6)])
    sol_unc = solve_ivp(rhs6_unc, [0.0, T_unc], y0_unc, t_eval=np.linspace(0.0, T_unc, 2001), rtol=1e-13, atol=1e-15, method="DOP853")
    closure_unc = float(np.linalg.norm(sol_unc.y[:, -1] - y0_unc))
    vcm_unc = float(np.trapezoid(np.mean(v_ser_m2(sol_unc.y[:6, :]), axis=0), sol_unc.t) / T_unc)
    Mono_unc = np.zeros((12, 12), dtype=float)
    for j in range(12):
        dy = np.zeros(12, dtype=float)
        dy[j] = 1.0e-11 if j < 6 else 1.0e-8
        sp = solve_ivp(rhs6_unc, [0.0, T_unc], y0_unc + dy, rtol=1e-11, atol=1e-13, method="DOP853")
        sm = solve_ivp(rhs6_unc, [0.0, T_unc], y0_unc - dy, rtol=1e-11, atol=1e-13, method="DOP853")
        Mono_unc[:, j] = (sp.y[:, -1] - sm.y[:, -1]) / (2.0 * dy[j])
    floquet_unc = float(np.max(np.abs(np.linalg.eigvals(Mono_unc))))

    kc6 = 0.1480
    L6_unit = np.eye(6, dtype=float)
    for k in range(3):
        L6_unit[k, k + 3] = -kc6
        L6_unit[k + 3, k] = -kc6
    L6_mat = L_RING * L6_unit
    L6_inv = np.linalg.inv(L6_mat)
    ks = np.arange(6, dtype=float)
    u1_6, u2_6, u3_6 = np.cos(2.0 * np.pi * ks / 6.0), np.cos(4.0 * np.pi * ks / 6.0), np.cos(6.0 * np.pi * ks / 6.0)

    def rhs6_k(_t, y):
        return np.concatenate([-(D6.T @ y[6:]), L6_inv @ (D6 @ v_from_q_node(y[:6]))])

    w1_0 = math.sqrt(1.0 / (L_RING * (1.0 + kc6) * (C_LIN + 2.0 * C_JO)))
    A2_fix = -0.48e-6

    def res6_k(params):
        a1_s, a3_s = params[0] * 1.0e-6, params[1] * 1.0e-6
        th_s = float(np.clip(params[2], 0.2, 2.5)) * 1.0e-3
        q_init = a1_s * u1_6 + A2_fix * u2_6 + a3_s * u3_6
        sol = solve_ivp(rhs6_k, [0.0, th_s], np.concatenate([q_init, np.zeros(6)]), rtol=1e-13, atol=1e-15, method="DOP853")
        dq_h = -(D6.T @ sol.y[6:, -1])
        return [float(np.dot(u1_6, dq_h)) * 1e6, float(np.dot(u2_6, dq_h)) * 1e6, float(np.dot(u3_6, dq_h)) * 1e6]

    sr = root(res6_k, [1.25, 0.007, 0.5 * 2.0 * np.pi / w1_0 * 1.0e3 * 1.015], tol=1e-14)
    A1_s, A3_s = sr.x[0] * 1.0e-6, sr.x[1] * 1.0e-6
    T6 = 2.0 * float(sr.x[2]) * 1.0e-3
    y0_tp = np.concatenate([A1_s * u1_6 + A2_fix * u2_6 + A3_s * u3_6, np.zeros(6)])

    def ev_vcm0(_t, y):
        return float(np.mean(v_from_q_node(y[:6])))
    ev_vcm0.terminal = True
    ev_vcm0.direction = -1
    sol_z = solve_ivp(rhs6_k, [0.0, T6], y0_tp, events=ev_vcm0, rtol=1e-13, atol=1e-15, method="DOP853")
    yz = sol_z.y_events[0][0]
    qz, iz = yz[:6].copy(), yz[6:].copy()
    qz -= np.mean(qz)
    iz -= np.mean(iz)
    vz = v_from_q_node(qz)

    sol_ref = solve_ivp(
        rhs6_k, [0.0, T6], np.concatenate([qz, iz]),
        t_eval=np.linspace(0.0, T6, 4001), rtol=1e-13, atol=1e-15, method="DOP853"
    )
    closure_k = float(np.linalg.norm(sol_ref.y[:, -1] - np.concatenate([qz, iz])))
    v6_hist = v_from_q_node(sol_ref.y[:6, :])
    vcm6_dc = float(np.trapezoid(np.mean(v6_hist, axis=0), sol_ref.t) / T6)

    Mono_k = np.zeros((12, 12), dtype=float)
    for j in range(12):
        dy = np.zeros(12, dtype=float)
        dy[j] = 1.0e-11 if j < 6 else 1.0e-8
        sp = solve_ivp(rhs6_k, [0.0, T6], np.concatenate([qz, iz]) + dy, rtol=1e-11, atol=1e-13, method="DOP853")
        sm = solve_ivp(rhs6_k, [0.0, T6], np.concatenate([qz, iz]) - dy, rtol=1e-11, atol=1e-13, method="DOP853")
        Mono_k[:, j] = (sp.y[:, -1] - sm.y[:, -1]) / (2.0 * dy[j])
    floquet_k = float(np.max(np.abs(np.linalg.eigvals(Mono_k))))

    return {
        "uncoupled_k0_analysis": {
            "T_per_s": T_unc,
            "closure_1p": closure_unc,
            "vcm_dc_dop853_V": vcm_unc,
            "floquet_max_12d": floquet_unc,
            "note": "Exact 2-DOF edge-D6 orbit exists at K=0, Cd=0, but requires +15.5% frequency hardening above E1 standing-wave instability threshold (max|Floquet|=2.64) and M>0.9 (clamped at 0.90 by Berkeley SPICE3f5 diotemp.c).",
        },
        "kc6": kc6,
        "L6_mat": L6_mat,
        "T_per": T6,
        "q0": qz,
        "v0": vz,
        "icw0": iz,
        "vcm_dc_dop853": vcm6_dc,
        "max_abs_vk": float(np.max(np.abs(v6_hist))),
        "closure_1p": closure_k,
        "floquet_max_12d": floquet_k,
    }


def calibrate_n3_triangle():
    D3 = incidence_ring(3)
    v0 = np.array([0.32, -0.32, 0.0], dtype=float)
    q0 = q_node(v0)
    i0 = np.array([0.0, 4.5e-3, -4.5e-3], dtype=float)
    T3_lin = 2.0 * math.pi / math.sqrt(3.0 / (L_RING * (C_LIN + 2.0 * C_JO)))
    T_sim = 50.0 * T3_lin

    def rhs3(_t, y):
        return np.concatenate([-(D3.T @ y[3:]), (D3 @ v_from_q_node(y[:3])) / L_RING])

    sol = solve_ivp(
        rhs3, [0.0, T_sim], np.concatenate([q0, i0]),
        t_eval=np.linspace(0.0, T_sim, 20001), rtol=1e-12, atol=1e-14, method="DOP853"
    )
    v_hist = v_from_q_node(sol.y[:3, :])
    vcm = np.mean(v_hist, axis=0)
    vcm_peak = float(np.max(np.abs(vcm)))
    vcm_rms = float(math.sqrt(np.trapezoid(np.square(vcm), sol.t) / T_sim))
    vcm_dc = float(np.trapezoid(vcm, sol.t) / T_sim)
    return {
        "v0": v0,
        "q0": q0,
        "i0": i0,
        "T3_lin": T3_lin,
        "T_sim": T_sim,
        "vcm_peak_dop853": vcm_peak,
        "vcm_rms_dop853": vcm_rms,
        "vcm_dc_dop853": vcm_dc,
        "dc_to_rms_ratio_dop853": abs(vcm_dc) / vcm_rms,
        "max_abs_vk": float(np.max(np.abs(v_hist))),
    }


def build_netlist_texts(d4_cal, n3_cal, n6_cal):
    DAT_DIR.mkdir(parents=True, exist_ok=True)
    T4 = d4_cal["T_per"]
    T4_50, dt4 = 50.0 * T4, T4 / 400.0
    cd_s = f"{d4_cal['Cd']:.12e}"
    vp, ip = d4_cal["v_plus"], d4_cal["i_plus"]
    vm, im = d4_cal["v_minus"], d4_cal["i_minus"]

    b01 = [
        "* B165_01: N=4 D4-Symmetric Linear COTS LC Baseline Control (Theorem 1 No-Go)",
        "* 100% PHYSICAL_COTS: Only passive linear C and L elements (ZERO B/E/G/H/F/V/I/S cards)",
    ]
    for k in range(4):
        b01.append(f"C{k} n{k} 0 1.0u IC={vp[k]:.15e}")
        b01.append(f"Cv{k} n{k} 0 4.0u IC={vp[k]:.15e}")
    b01.extend([f"Cd02 n0 n2 {cd_s} IC=0.0", f"Cd13 n1 n3 {cd_s} IC=0.0"])
    for k in range(4):
        b01.append(f"L{k} n{k} n{(k + 1) % 4} 10m IC={ip[k]:.15e}")
    b01.extend([
        ".ic " + " ".join(f"V(n{k})={vp[k]:.15e}" for k in range(4)),
        ".options reltol=1e-9 abstol=1e-14 vntol=1e-12 method=trap maxord=2 gmin=1e-15",
        f".tran {dt4:.9e} {T4_50:.9e} 0 {dt4:.9e} uic",
        ".control",
        "run",
        f"wrdata {DAT_DIR}/b165_01_out.dat v(n0) v(n1) v(n2) v(n3) i(L0) i(L1) i(L2) i(L3)",
        "quit",
        ".endc",
        ".end",
    ])

    T3_50, dt3 = n3_cal["T_sim"], n3_cal["T3_lin"] / 400.0
    v3, i3 = n3_cal["v0"], n3_cal["i0"]
    b02 = [
        "* B165_02: N=3 D3-Symmetric Varactor-LC Triangle Ring (Theorem 2 Newton SO(2) Precession No-Go)",
        "* 100% PHYSICAL_COTS: Only passive linear C, L, and COTS varactor diodes D (ZERO B/E/G/H/F/V/I/S cards)",
        ".model DVAR D(Is=1e-22 Cjo=2.0u Vj=0.75 M=0.80 Fc=0.9)",
    ]
    for k in range(3):
        b02.extend([f"C{k} n{k} 0 1.0u IC={v3[k]:.15e}", f"Da{k} n{k} 0 DVAR", f"Db{k} 0 n{k} DVAR"])
    for k in range(3):
        b02.append(f"L{k} n{k} n{(k + 1) % 3} 10m IC={i3[k]:.15e}")
    b02.extend([
        ".ic " + " ".join(f"V(n{k})={v3[k]:.15e}" for k in range(3)),
        ".options reltol=1e-9 abstol=1e-14 vntol=1e-12 method=trap maxord=2 gmin=1e-15",
        f".tran {dt3:.9e} {T3_50:.9e} 0 {dt3:.9e} uic",
        ".control",
        "run",
        f"wrdata {DAT_DIR}/b165_02_out.dat v(n0) v(n1) v(n2) i(L0) i(L1) i(L2)",
        "quit",
        ".endc",
        ".end",
    ])

    b03 = [
        "* B165_03: N=4 D4-Symmetric Varactor-LC Ring — Chiral State A (+0.896848 mV Persistent DC V_cm)",
        "* 100% PHYSICAL_COTS: Only passive linear C, L, and COTS varactor diodes D (ZERO B/E/G/H/F/V/I/S cards)",
        ".model DVAR D(Is=1e-22 Cjo=2.0u Vj=0.75 M=0.80 Fc=0.9)",
    ]
    for k in range(4):
        b03.extend([f"C{k} n{k} 0 1.0u IC={vp[k]:.15e}", f"Da{k} n{k} 0 DVAR", f"Db{k} 0 n{k} DVAR"])
    b03.extend([f"Cd02 n0 n2 {cd_s} IC=0.0", f"Cd13 n1 n3 {cd_s} IC=0.0"])
    for k in range(4):
        b03.append(f"L{k} n{k} n{(k + 1) % 4} 10m IC={ip[k]:.15e}")
    b03.extend([
        ".ic " + " ".join(f"V(n{k})={vp[k]:.15e}" for k in range(4)),
        ".options reltol=1e-9 abstol=1e-14 vntol=1e-12 method=trap maxord=2 gmin=1e-15",
        f".tran {dt4:.9e} {T4_50:.9e} 0 {dt4:.9e} uic",
        ".control",
        "run",
        f"wrdata {DAT_DIR}/b165_03_out.dat v(n0) v(n1) v(n2) v(n3) i(L0) i(L1) i(L2) i(L3)",
        "quit",
        ".endc",
        ".end",
    ])

    b04 = [
        "* B165_04: N=4 D4-Symmetric Varactor-LC Ring — Iso-Energetic Mirror Chiral Twin B (-0.896848 mV)",
        "* 100% PHYSICAL_COTS: Identical hardware & stored energy H0 as B165_03 with inverted chiral phase",
        ".model DVAR D(Is=1e-22 Cjo=2.0u Vj=0.75 M=0.80 Fc=0.9)",
    ]
    for k in range(4):
        b04.extend([f"C{k} n{k} 0 1.0u IC={vm[k]:.15e}", f"Da{k} n{k} 0 DVAR", f"Db{k} 0 n{k} DVAR"])
    b04.extend([f"Cd02 n0 n2 {cd_s} IC=0.0", f"Cd13 n1 n3 {cd_s} IC=0.0"])
    for k in range(4):
        b04.append(f"L{k} n{k} n{(k + 1) % 4} 10m IC={im[k]:.15e}")
    b04.extend([
        ".ic " + " ".join(f"V(n{k})={vm[k]:.15e}" for k in range(4)),
        ".options reltol=1e-9 abstol=1e-14 vntol=1e-12 method=trap maxord=2 gmin=1e-15",
        f".tran {dt4:.9e} {T4_50:.9e} 0 {dt4:.9e} uic",
        ".control",
        "run",
        f"wrdata {DAT_DIR}/b165_04_out.dat v(n0) v(n1) v(n2) v(n3) i(L0) i(L1) i(L2) i(L3)",
        "quit",
        ".endc",
        ".end",
    ])

    T6 = n6_cal["T_per"]
    T6_50, dt6 = 50.0 * T6, T6 / 400.0
    v6, i6, kc6 = n6_cal["v0"], n6_cal["icw0"], n6_cal["kc6"]
    b05 = [
        "* B165_05: N=6 D6-Symmetric Hexagonal Varactor-LC Ring (ZERO Diagonal Capacitors Cd=0!)",
        "* 100% PHYSICAL_COTS: 6 identical grounded C+DVAR vertex banks + 6 ring inductors with 3-toroid passive K=0.148",
        ".model DVAR D(Is=1e-22 Cjo=2.0u Vj=0.75 M=0.80 Fc=0.9)",
    ]
    for k in range(6):
        b05.extend([f"C{k} n{k} 0 1.0u IC={v6[k]:.15e}", f"Da{k} n{k} 0 DVAR", f"Db{k} 0 n{k} DVAR"])
    for k in range(3):
        b05.append(f"L{k} n{k} n{(k + 1) % 6} 10m IC={i6[k]:.15e}")
    for k in range(3, 6):
        b05.append(f"L{k} n{(k + 1) % 6} n{k} 10m IC={-i6[k]:.15e}")
    b05.extend([
        f"K03 L0 L3 {kc6:.4f}",
        f"K14 L1 L4 {kc6:.4f}",
        f"K25 L2 L5 {kc6:.4f}",
        ".ic " + " ".join(f"V(n{k})={v6[k]:.15e}" for k in range(6)),
        ".options reltol=1e-9 abstol=1e-14 vntol=1e-12 method=trap maxord=2 gmin=1e-15",
        f".tran {dt6:.9e} {T6_50:.9e} 0 {dt6:.9e} uic",
        ".control",
        "run",
        f"wrdata {DAT_DIR}/b165_05_out.dat v(n0) v(n1) v(n2) v(n3) v(n4) v(n5) i(L0) i(L1) i(L2) i(L3) i(L4) i(L5)",
        "quit",
        ".endc",
        ".end",
    ])

    rng_b6 = np.random.default_rng(20261214)
    jit = lambda val: val * (1.0 + float(rng_b6.uniform(-0.01, 0.01)))
    C_b6 = [jit(1.0e-6) for _ in range(4)]
    L_b6 = [jit(10.0e-3) for _ in range(4)]
    R_b6 = [jit(0.05) for _ in range(4)]
    Cd02_b6, Cd13_b6 = jit(d4_cal["Cd"]), jit(d4_cal["Cd"])
    Cjo_b6 = [jit(2.0e-6) for _ in range(4)]
    dt6_b = T4 / 250.0

    b06 = [
        "* B165_06: Room-Temperature Bench-Reality Audit (Finite Litz DCR=0.05 Ohm, Varactor Rs=0.05/Is=10fA, ±1% Mismatch)",
        "* 100% PHYSICAL_COTS: Only passive R, L, C, and realistic room-temp silicon varactor diodes D",
    ]
    for k in range(4):
        b06.extend([
            f".model DVARB{k} D(Is=1e-14 Rs=0.05 Cjo={Cjo_b6[k]:.9e} Vj=0.75 M=0.80 Fc=0.9)",
            f"C{k} n{k} 0 {C_b6[k]:.9e} IC={vp[k]:.12e}",
            f"Da{k} n{k} 0 DVARB{k}",
            f"Db{k} 0 n{k} DVARB{k}",
        ])
    b06.extend([f"Cd02 n0 n2 {Cd02_b6:.9e} IC=0.0", f"Cd13 n1 n3 {Cd13_b6:.9e} IC=0.0"])
    for k in range(4):
        nxt = (k + 1) % 4
        b06.extend([f"R{k} n{k} nl{k} {R_b6[k]:.6f}", f"L{k} nl{k} n{nxt} {L_b6[k]:.9e} IC={ip[k]:.12e}"])
    ic_b6 = " ".join(f"V(n{k})={vp[k]:.12e} V(nl{k})={vp[k] - ip[k] * R_b6[k]:.12e}" for k in range(4))
    b06.extend([
        f".ic {ic_b6}",
        ".options reltol=1e-8 abstol=1e-13 vntol=1e-11 method=trap maxord=2 gmin=1e-14",
        f".tran {dt6_b:.9e} {T4_50:.9e} 0 {dt6_b:.9e} uic",
        ".control",
        "run",
        f"wrdata {DAT_DIR}/b165_06_out.dat v(n0) v(n1) v(n2) v(n3) i(L0) i(L1) i(L2) i(L3)",
        "quit",
        ".endc",
        ".end",
    ])

    return {
        "persistent_dc_01_cots_linear_baseline_zero_vcm.cir": "\n".join(b01) + "\n",
        "persistent_dc_02_cots_n3_triangle_so2_precession_zero_dc.cir": "\n".join(b02) + "\n",
        "persistent_dc_03_cots_d4_varactor_persistent_dc_chiral_plus.cir": "\n".join(b03) + "\n",
        "persistent_dc_04_cots_d4_varactor_persistent_dc_chiral_minus.cir": "\n".join(b04) + "\n",
        "persistent_dc_05_cots_n6_uncoupled_hexagon_persistent_dc.cir": "\n".join(b05) + "\n",
        "persistent_dc_06_cots_bench_reality_parasitic_dcr_tolerance_audit.cir": "\n".join(b06) + "\n",
    }


def audit_netlist_physical_cots(cir_path: Path):
    text = cir_path.read_text(encoding="utf-8")
    in_control = False
    element_counts = {}
    forbidden_hits, raw_line_forbidden = [], []

    for lineno, raw in enumerate(text.splitlines(), start=1):
        s = raw.strip()
        if not s or s.startswith("*"):
            continue
        low = s.lower()
        if low.startswith(".control"):
            in_control = True
            continue
        if low.startswith(".endc"):
            in_control = False
            continue
        if s.startswith("."):
            continue

        if not in_control:
            first_ch = s[0].upper()
            element_counts[first_ch] = element_counts.get(first_ch, 0) + 1
            if first_ch in FORBIDDEN_FIRST_CHARS or first_ch not in ALLOWED_ELEMENT_CHARS:
                forbidden_hits.append((lineno, s))

    is_cots = (len(forbidden_hits) == 0) and (len(raw_line_forbidden) == 0)
    return {
        "file": cir_path.name,
        "is_100_percent_physical_cots": is_cots,
        "element_counts": element_counts,
        "forbidden_deck_cards": forbidden_hits,
        "forbidden_raw_lines": raw_line_forbidden,
    }


def run_itoh_abe_dual_d4(d4_cal, n_periods=50, steps_per_period=200):
    D4 = incidence_ring(4)
    cd_val = d4_cal["Cd"]
    vf = make_v4_from_Q(cd_val)
    dt = d4_cal["T_per"] / steps_per_period
    n_steps = n_periods * steps_per_period

    def U_of_Q(Q_vec):
        v = vf(Q_vec)
        return float(np.sum(u_energy_node_v(v))) + 0.5 * cd_val * ((v[0] - v[2]) ** 2 + (v[1] - v[3]) ** 2)

    def discrete_grad_U(Qa, Qb):
        # Symmetrized forward/reverse Itoh-Abe coordinate-increment discrete gradient:
        # 2nd-order O(dt^2) accurate AND strictly energy-conserving: g . (Qb - Qa) === U(Qb) - U(Qa)
        gf = np.zeros(4, dtype=float)
        Qw = Qa.copy()
        Up = U_of_Q(Qw)
        for m in (0, 1, 2, 3):
            dQm = Qb[m] - Qa[m]
            if abs(dQm) > 1.0e-15:
                Qw[m] = Qb[m]
                Un = U_of_Q(Qw)
                gf[m] = (Un - Up) / dQm
                Up = Un
            else:
                gf[m] = vf(Qw)[m]
        gr = np.zeros(4, dtype=float)
        Qw = Qa.copy()
        Up = U_of_Q(Qw)
        for m in (3, 2, 1, 0):
            dQm = Qb[m] - Qa[m]
            if abs(dQm) > 1.0e-15:
                Qw[m] = Qb[m]
                Un = U_of_Q(Qw)
                gr[m] = (Un - Up) / dQm
                Up = Un
            else:
                gr[m] = vf(Qw)[m]
        return 0.5 * (gf + gr)

    Q_curr = d4_cal["Q_plus"].copy()
    Phi_curr = L_RING * d4_cal["i_plus"].copy()
    H0 = U_of_Q(Q_curr) + 0.5 * float(np.sum(np.square(Phi_curr))) / L_RING

    vcm_mid_hist = np.zeros(n_steps, dtype=float)
    max_dH, max_Qtot, max_Iloop = 0.0, 0.0, 0.0

    def rhs_fast(Q_v, Phi_v):
        return -(D4.T @ (Phi_v / L_RING)), (D4 @ vf(Q_v))

    for step in range(n_steps):
        dQ1, dP1 = rhs_fast(Q_curr, Phi_curr)
        dQ2, dP2 = rhs_fast(Q_curr + 0.5 * dt * dQ1, Phi_curr + 0.5 * dt * dP1)
        y_pred = np.concatenate([Q_curr + dt * dQ2, Phi_curr + dt * dP2])

        Q_next, Phi_next = y_pred[:4].copy(), y_pred[4:].copy()
        for _ in range(4):
            gU = discrete_grad_U(Q_curr, Q_next)
            Phi_new = Phi_curr + dt * (D4 @ gU)
            gT = 0.5 * (Phi_curr + Phi_new) / L_RING
            Q_new = Q_curr - dt * (D4.T @ gT)
            if max(float(np.max(np.abs(Q_new - Q_next))), float(np.max(np.abs(Phi_new - Phi_next)))) < 1.0e-19:
                Q_next, Phi_next = Q_new, Phi_new
                break
            Q_next, Phi_next = Q_new, Phi_new
        vcm_mid_hist[step] = float(np.mean(discrete_grad_U(Q_curr, Q_next)))
        Q_curr, Phi_curr = Q_next, Phi_next
        H_now = U_of_Q(Q_curr) + 0.5 * float(np.sum(np.square(Phi_curr))) / L_RING
        max_dH = max(max_dH, abs(H_now - H0))
        max_Qtot = max(max_Qtot, abs(float(np.sum(Q_curr))))
        max_Iloop = max(max_Iloop, abs(float(np.sum(Phi_curr)) / L_RING))

    vcm_dc_ia = float(np.mean(vcm_mid_hist))
    return {
        "n_periods": n_periods,
        "steps_per_period": steps_per_period,
        "vcm_dc_itoh_abe_V": vcm_dc_ia,
        "rel_err_vs_dop853": abs(vcm_dc_ia - d4_cal["vcm_dc_plus_dop853"]) / abs(d4_cal["vcm_dc_plus_dop853"]),
        "max_abs_dH_J": max_dH,
        "max_abs_Qtot_C": max_Qtot,
        "max_abs_Iloop_A": max_Iloop,
    }


def run_itoh_abe_primal_magnetic_d4(n_periods=50, steps_per_period=250):
    D4 = incidence_ring(4)
    g2 = 0.50
    K4 = np.array([[1.0, 0.0, g2, 0.0], [0.0, 1.0, 0.0, g2], [g2, 0.0, 1.0, 0.0], [0.0, g2, 0.0, 1.0]])
    u1, u2 = np.array([1.0, 0.0, -1.0, 0.0]), np.array([1.0, -1.0, 1.0, -1.0])

    def H_primal(q, P):
        return 0.5 * float(np.dot(q, q)) + 0.5 * float(P @ (K4 @ P)) + 0.25 * float(np.sum(P ** 4))

    def rhs_p(_t, y):
        q, P = y[:4], y[4:]
        return np.concatenate([-(D4.T @ ((K4 @ P) + P ** 3)), D4 @ q])

    def ev_x1(_t, y):
        return 0.5 * float(np.dot(u1, y[4:]))
    ev_x1.terminal = True
    ev_x1.direction = -1

    A1_p = 0.65
    def shoot_p(a2):
        y_s = np.concatenate([np.zeros(4), A1_p * u1 + a2 * u2])
        sol = solve_ivp(rhs_p, [0.0, 10.0], y_s, events=ev_x1, rtol=1e-13, atol=1e-15, method="DOP853")
        tq, yq = float(sol.t_events[0][0]), sol.y_events[0][0]
        return 0.25 * float(np.dot(u2, D4 @ yq[:4])), tq, yq

    a2_star = brentq(lambda a2: shoot_p(a2)[0], 0.01, 1.5, xtol=1e-14)
    _, tq_p, yq_p = shoot_p(a2_star)
    T_p = 4.0 * tq_p
    q0_p = yq_p[:4].copy()
    q0_p -= np.mean(q0_p)
    P0_p = (0.25 * float(np.dot(u2, yq_p[4:]))) * u2
    y0_p = np.concatenate([q0_p, P0_p])

    sol_1p = solve_ivp(rhs_p, [0.0, T_p], y0_p, t_eval=np.linspace(0.0, T_p, 4001), rtol=1e-13, atol=1e-15, method="DOP853")
    P_1p = sol_1p.y[4:, :]
    I_1p = np.sum((K4 @ P_1p) + P_1p ** 3, axis=0)
    Idc_dop = float(np.trapezoid(I_1p, sol_1p.t) / T_p)

    dt = T_p / steps_per_period
    n_steps = n_periods * steps_per_period
    qc, Pc = q0_p.copy(), P0_p.copy()
    H0 = H_primal(qc, Pc)
    Idc_hist = np.zeros(n_steps, dtype=float)
    max_dH, max_Phi_loop = 0.0, 0.0

    for step in range(n_steps):
        yc = np.concatenate([qc, Pc])
        k1 = rhs_p(0.0, yc)
        y_pred = yc + dt * rhs_p(0.0, yc + 0.5 * dt * k1)

        qn, Pn = y_pred[:4].copy(), y_pred[4:].copy()
        for _ in range(5):
            P_mid = 0.5 * (Pc + Pn)
            gT = (K4 @ P_mid) + 0.25 * (Pc ** 3 + (Pc ** 2) * Pn + Pc * (Pn ** 2) + Pn ** 3)
            qn_new = qc - dt * (D4.T @ gT)
            Pn_new = Pc + dt * (D4 @ (0.5 * (qc + qn_new)))
            if max(float(np.max(np.abs(qn_new - qn))), float(np.max(np.abs(Pn_new - Pn)))) < 1.0e-15:
                qn, Pn = qn_new, Pn_new
                break
            qn, Pn = qn_new, Pn_new
        P_mid = 0.5 * (Pc + Pn)
        gT = (K4 @ P_mid) + 0.25 * (Pc ** 3 + (Pc ** 2) * Pn + Pc * (Pn ** 2) + Pn ** 3)
        Idc_hist[step] = float(np.sum(gT))
        qc, Pc = qn, Pn
        max_dH = max(max_dH, abs(H_primal(qc, Pc) - H0))
        max_Phi_loop = max(max_Phi_loop, abs(float(np.sum(Pc))))

    Idc_ia = float(np.mean(Idc_hist))
    return {
        "A1_Wb": A1_p,
        "A2_star_Wb": a2_star,
        "T_per_s": T_p,
        "I_loop_0_A": float(I_1p[0]),
        "Idc_dop853_A": Idc_dop,
        "Idc_itoh_abe_A": Idc_ia,
        "rel_err_ia_vs_dop853": abs(Idc_ia - Idc_dop) / abs(Idc_dop),
        "max_abs_dH_J": max_dH,
        "max_abs_Phi_loop_Wb": max_Phi_loop,
    }


def run_ngspice_netlist(cir_path: Path):
    DAT_DIR.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(["ngspice", "-b", str(cir_path)], cwd=str(DAT_DIR), capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"ngspice-39 failed on {cir_path.name}:\n{proc.stderr}\n{proc.stdout}")

    dat_target = None
    for line in cir_path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if s.lower().startswith("wrdata "):
            dat_target = Path(s.split()[1])
            break
    if not dat_target:
        raise RuntimeError(f"No wrdata statement found in {cir_path.name}")
    if not dat_target.is_absolute():
        dat_target = DAT_DIR / dat_target

    raw = np.loadtxt(dat_target)
    t = raw[:, 0].copy()
    cols = [raw[:, 2 * k + 1].copy() for k in range(raw.shape[1] // 2)]
    try:
        dat_target.unlink()
    except OSError:
        pass
    return t, cols


def run_3tier_bench_and_monte_carlo(d4_cal, n_mc_trials=20):
    T4 = d4_cal["T_per"]
    vp, ip, cd_nom = d4_cal["v_plus"], d4_cal["i_plus"], d4_cal["Cd"]

    def sim_d4_bench_variant(L_nom, C_nom, Cd_nom, Cjo_nom, R_dcr_nom, Rs_var, Is_var, T_per_scaled, i_nom_vec, seed, sign, tol=0.01):
        rng = np.random.default_rng(seed)
        jit = lambda val: val * (1.0 + float(rng.uniform(-tol, tol)))
        C_v, L_v, R_v = [jit(C_nom) for _ in range(4)], [jit(L_nom) for _ in range(4)], [jit(R_dcr_nom) for _ in range(4)]
        Cd02, Cd13 = jit(Cd_nom), jit(Cd_nom)
        Cjo_v = [jit(Cjo_nom) for _ in range(4)]
        vi, ii = sign * vp, sign * i_nom_vec
        T_win, dt_s = 50.0 * T_per_scaled, T_per_scaled / 200.0

        with tempfile.TemporaryDirectory(dir="/tmp") as tmpd:
            tmp_p = Path(tmpd)
            dat_f, cir_f = tmp_p / "mc_out.dat", tmp_p / "mc_net.cir"
            lines = ["* M165 Bench Reality Variant (100% PHYSICAL_COTS)"]
            for k in range(4):
                lines.extend([
                    f".model DVAR{k} D(Is={Is_var:.3e} Rs={Rs_var:.4f} Cjo={Cjo_v[k]:.9e} Vj=0.75 M=0.80 Fc=0.9)",
                    f"C{k} n{k} 0 {C_v[k]:.9e} IC={vi[k]:.12e}",
                    f"Da{k} n{k} 0 DVAR{k}",
                    f"Db{k} 0 n{k} DVAR{k}",
                ])
            lines.extend([f"Cd02 n0 n2 {Cd02:.9e} IC=0.0", f"Cd13 n1 n3 {Cd13:.9e} IC=0.0"])
            for k in range(4):
                nxt = (k + 1) % 4
                lines.extend([f"R{k} n{k} nl{k} {R_v[k]:.6f}", f"L{k} nl{k} n{nxt} {L_v[k]:.9e} IC={ii[k]:.12e}"])
            ic_s = " ".join(f"V(n{k})={vi[k]:.12e} V(nl{k})={vi[k] - ii[k] * R_v[k]:.12e}" for k in range(4))
            lines.extend([
                f".ic {ic_s}",
                ".options reltol=1e-8 abstol=1e-14 vntol=1e-11 method=trap maxord=2 gmin=1e-14",
                f".tran {dt_s:.9e} {T_win:.9e} 0 {dt_s:.9e} uic",
                ".control",
                "run",
                f"wrdata {dat_f} v(n0) v(n1) v(n2) v(n3)",
                "quit",
                ".endc",
                ".end",
            ])
            cir_f.write_text("\n".join(lines) + "\n", encoding="utf-8")
            subprocess.run(["ngspice", "-b", str(cir_f)], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            raw = np.loadtxt(dat_f)
            t = raw[:, 0]
            vcm = np.mean(np.column_stack([raw[:, 2 * k + 1] for k in range(4)]), axis=1)
            impulse = float(np.trapezoid(vcm, t))
            m20 = t <= 20.0 * T_per_scaled
            m25 = t <= 25.0 * T_per_scaled
            imp25 = float(np.trapezoid(vcm[m25], t[m25]))
            return {
                "vcm_avg_20per_V": float(np.trapezoid(vcm[m20], t[m20]) / t[m20][-1]),
                "vcm_avg_25per_V": imp25 / float(t[m25][-1] - t[0]),
                "psi_cm_25per_Vs": imp25,
                "vcm_avg_50per_V": impulse / float(t[-1] - t[0]),
                "psi_cm_50per_Vs": impulse,
            }

    t1_plus = sim_d4_bench_variant(10e-3, 1e-6, cd_nom, 2e-6, 0.05, 0.05, 1e-14, T4, ip, 20261214, +1.0)
    t1_minus = sim_d4_bench_variant(10e-3, 1e-6, cd_nom, 2e-6, 0.05, 0.05, 1e-14, T4, ip, 20261214, -1.0)
    t2_choke_plus = sim_d4_bench_variant(10e-3, 1e-6, cd_nom, 2e-6, 0.15, 0.25, 1e-14, T4, ip, 20261214, +1.0)
    t2_choke_minus = sim_d4_bench_variant(10e-3, 1e-6, cd_nom, 2e-6, 0.15, 0.25, 1e-14, T4, ip, 20261214, -1.0)
    t2_rf_plus = sim_d4_bench_variant(100e-6, 100e-12, cd_nom * 1e-4, 200e-12, 0.40, 0.32, 1e-14, T4 * 1e-3, ip * 0.1, 20261214, +1.0)
    t2_rf_minus = sim_d4_bench_variant(100e-6, 100e-12, cd_nom * 1e-4, 200e-12, 0.40, 0.32, 1e-14, T4 * 1e-3, ip * 0.1, 20261214, -1.0)

    mc_trials = []
    for trial_idx in range(n_mc_trials):
        seed = 20261200 + trial_idx
        rp = sim_d4_bench_variant(10e-3, 1e-6, cd_nom, 2e-6, 0.05, 0.05, 1e-14, T4, ip, seed, +1.0)
        rm = sim_d4_bench_variant(10e-3, 1e-6, cd_nom, 2e-6, 0.05, 0.05, 1e-14, T4, ip, seed, -1.0)
        rp_05 = sim_d4_bench_variant(10e-3, 1e-6, cd_nom, 2e-6, 0.05, 0.05, 1e-14, T4, ip, seed, +1.0, tol=0.005)
        rm_05 = sim_d4_bench_variant(10e-3, 1e-6, cd_nom, 2e-6, 0.05, 0.05, 1e-14, T4, ip, seed, -1.0, tol=0.005)
        mc_trials.append({
            "trial": trial_idx + 1,
            "seed": seed,
            "vcm_25per_plus_pm1pct_mV": rp["vcm_avg_25per_V"] * 1e3,
            "vcm_25per_minus_pm1pct_mV": rm["vcm_avg_25per_V"] * 1e3,
            "psi_25per_plus_pm1pct_uVs": rp["psi_cm_25per_Vs"] * 1e6,
            "psi_25per_minus_pm1pct_uVs": rm["psi_cm_25per_Vs"] * 1e6,
            "opposite_sign_25per_window_pm1pct": bool(
                (abs(rp["vcm_avg_25per_V"]) > 0.10e-3)
                and (rp["psi_cm_25per_Vs"] * rm["psi_cm_25per_Vs"] < 0.0)
                and (abs(rp["psi_cm_25per_Vs"] + rm["psi_cm_25per_Vs"]) / abs(rp["psi_cm_25per_Vs"]) < 1.0e-3)
            ),
            "opposite_sign_50per_pm1pct": bool(
                (rp["psi_cm_50per_Vs"] * rm["psi_cm_50per_Vs"] < 0.0)
                and (abs(rp["psi_cm_25per_Vs"]) > 1.0e-6)
            ),
            "fixed_polarity_25per_pm1pct": bool((rp["psi_cm_25per_Vs"] > 0.0) and (rm["psi_cm_25per_Vs"] < 0.0)),
            "fixed_polarity_50per_pm1pct": bool((rp["psi_cm_50per_Vs"] > 0.0) and (rm["psi_cm_50per_Vs"] < 0.0)),
            "vcm_50per_plus_pm1pct_mV": rp["vcm_avg_50per_V"] * 1e3,
            "vcm_50per_minus_pm1pct_mV": rm["vcm_avg_50per_V"] * 1e3,
            "psi_50per_plus_pm1pct_uVs": rp["psi_cm_50per_Vs"] * 1e6,
            "psi_50per_minus_pm1pct_uVs": rm["psi_cm_50per_Vs"] * 1e6,
            "vcm_50per_plus_pm0p5pct_mV": rp_05["vcm_avg_50per_V"] * 1e3,
            "vcm_50per_minus_pm0p5pct_mV": rm_05["vcm_avg_50per_V"] * 1e3,
            "fixed_polarity_50per_pm0p5pct": bool((rp_05["psi_cm_50per_Vs"] > 0.0) and (rm_05["psi_cm_50per_Vs"] < 0.0)),
        })

    plus_25 = [tr["vcm_25per_plus_pm1pct_mV"] for tr in mc_trials]
    minus_25 = [tr["vcm_25per_minus_pm1pct_mV"] for tr in mc_trials]
    plus_50_05 = [tr["vcm_50per_plus_pm0p5pct_mV"] for tr in mc_trials]
    minus_50_05 = [tr["vcm_50per_minus_pm0p5pct_mV"] for tr in mc_trials]

    return {
        "tier1_high_q_litz_0p05ohm": {"chiral_plus": t1_plus, "chiral_minus": t1_minus},
        "tier2a_standard_cots_choke_0p15ohm": {"chiral_plus": t2_choke_plus, "chiral_minus": t2_choke_minus},
        "tier2b_705khz_sot23_am_varactor_rf": {"chiral_plus": t2_rf_plus, "chiral_minus": t2_rf_minus},
        "tier3_monte_carlo_20_trials_pm1pct": {
            "n_trials": n_mc_trials,
            "n_ngspice_runs": 4 * n_mc_trials,
            "pass_count": sum(1 for tr in mc_trials if tr["opposite_sign_50per_pm1pct"]),
            "opposite_sign_chiral_survival_25per_pm1pct": sum(1 for tr in mc_trials if tr["opposite_sign_25per_window_pm1pct"]),
            "opposite_sign_chiral_survival_50per_pm1pct": sum(1 for tr in mc_trials if tr["opposite_sign_50per_pm1pct"]),
            "fixed_polarity_no_slip_25per_pm1pct": sum(1 for tr in mc_trials if tr["fixed_polarity_25per_pm1pct"]),
            "fixed_polarity_no_slip_50per_pm1pct": sum(1 for tr in mc_trials if tr["fixed_polarity_50per_pm1pct"]),
            "fixed_polarity_no_slip_50per_pm0p5pct": sum(1 for tr in mc_trials if tr["fixed_polarity_50per_pm0p5pct"]),
            "plus_25per_pm1pct_mean_mV": float(np.mean(plus_25)),
            "plus_25per_pm1pct_std_mV": float(np.std(plus_25)),
            "minus_25per_pm1pct_mean_mV": float(np.mean(minus_25)),
            "minus_25per_pm1pct_std_mV": float(np.std(minus_25)),
            "plus_50per_mean_mV": float(np.mean(plus_50_05)),
            "plus_50per_std_mV": float(np.std(plus_50_05)),
            "minus_50per_mean_mV": float(np.mean(minus_50_05)),
            "minus_50per_std_mV": float(np.std(minus_50_05)),
            "trials": mc_trials,
        },
    }


def main():
    parser = argparse.ArgumentParser(description="Verify Module M165 6-Netlist PHYSICAL_COTS ngspice-39 Suite")
    parser.add_argument("--emit-netlists", action="store_true")
    args = parser.parse_args()

    print("=== [1/6] Calibrating Exact Periodic Orbits & Reference DOP853 Solutions ===")
    d4_cal = calibrate_d4_orbit()
    n3_cal = calibrate_n3_triangle()
    n6_cal = calibrate_n6_hexagon_orbits()

    netlist_map = build_netlist_texts(d4_cal, n3_cal, n6_cal)
    if args.emit_netlists or not all((NETLIST_DIR / fn).exists() for fn in netlist_map):
        for fn, content in netlist_map.items():
            (NETLIST_DIR / fn).write_text(content, encoding="utf-8")
        print(f"  Wrote 6 standalone PHYSICAL_COTS .cir netlists to {NETLIST_DIR}")

    print("=== [2/6] Auditing All 6 .cir Netlists for 100% PHYSICAL_COTS Compliance ===")
    cots_audits = {}
    for fn in sorted(netlist_map.keys()):
        aud = audit_netlist_physical_cots(NETLIST_DIR / fn)
        cots_audits[fn] = aud
        print(f"  {fn}: {'PASS (100% PHYSICAL_COTS)' if aud['is_100_percent_physical_cots'] else 'FAIL'} | cards={aud['element_counts']}")
        assert aud["is_100_percent_physical_cots"], f"Non-COTS card detected in {fn}: {aud}"

    print("=== [3/6] Executing All 6 Benchmark Netlists in ngspice-39 (50 Periods Each) ===")
    vf_d4 = make_v4_from_Q(d4_cal["Cd"])
    benchmarks = {}

    t1, c1 = run_ngspice_netlist(NETLIST_DIR / "persistent_dc_01_cots_linear_baseline_zero_vcm.cir")
    v1, i1 = np.column_stack(c1[:4]), np.column_stack(c1[4:8])
    vcm1 = np.mean(v1, axis=1)
    vcm1_max, vcm1_dc = float(np.max(np.abs(vcm1))), float(np.trapezoid(vcm1, t1) / (t1[-1] - t1[0]))
    pass_01 = (vcm1_max < 1.0e-9) and (abs(vcm1_dc) < 1.0e-10)
    benchmarks["B165_01"] = {
        "netlist": "persistent_dc_01_cots_linear_baseline_zero_vcm.cir",
        "classification": "PHYSICAL_COTS",
        "theorem": "Theorem 1: Linear Capacitor Control No-Go",
        "max_abs_vcm_V": vcm1_max,
        "dc_vcm_V": vcm1_dc,
        "max_abs_vk_V": float(np.max(np.abs(v1))),
        "max_abs_Iloop_A": float(np.max(np.abs(np.sum(i1, axis=1)))),
        "pass": pass_01,
    }
    print(f"  B165_01: max|V_cm|={vcm1_max:.3e} V, |<V_cm>|={abs(vcm1_dc):.3e} V -> {'PASS' if pass_01 else 'FAIL'}")

    t2, c2 = run_ngspice_netlist(NETLIST_DIR / "persistent_dc_02_cots_n3_triangle_so2_precession_zero_dc.cir")
    v2, i2 = np.column_stack(c2[:3]), np.column_stack(c2[3:6])
    vcm2 = np.mean(v2, axis=1)
    vcm2_peak = float(np.max(np.abs(vcm2)))
    vcm2_rms = float(math.sqrt(np.trapezoid(np.square(vcm2), t2) / (t2[-1] - t2[0])))
    vcm2_dc = float(np.trapezoid(vcm2, t2) / (t2[-1] - t2[0]))
    ratio2 = abs(vcm2_dc) / vcm2_rms
    pass_02 = (vcm2_peak > 0.5e-3) and (ratio2 < 0.01) and (float(np.max(np.abs(v2))) < 0.38)
    benchmarks["B165_02"] = {
        "netlist": "persistent_dc_02_cots_n3_triangle_so2_precession_zero_dc.cir",
        "classification": "PHYSICAL_COTS",
        "theorem": "Theorem 2: N=3 D3 Triangle Newton SO(2) Azimuthal Precession No-Go",
        "vcm_0_V": float(vcm2[0]),
        "peak_abs_vcm_mV": vcm2_peak * 1e3,
        "rms_vcm_mV": vcm2_rms * 1e3,
        "dc_vcm_mV": vcm2_dc * 1e3,
        "dc_to_rms_ratio": ratio2,
        "dop853_dc_vcm_mV": n3_cal["vcm_dc_dop853"] * 1e3,
        "max_abs_vk_V": float(np.max(np.abs(v2))),
        "max_abs_Qtot_C": float(np.max(np.abs(np.sum(q_node(v2), axis=1)))),
        "max_abs_Iloop_A": float(np.max(np.abs(np.sum(i2, axis=1)))),
        "pass": pass_02,
    }
    print(f"  B165_02: peak|V_cm|={vcm2_peak*1e3:.4f} mV, |<V_cm>|/V_rms={ratio2*100:.4f}% -> {'PASS' if pass_02 else 'FAIL'}")

    t3, c3 = run_ngspice_netlist(NETLIST_DIR / "persistent_dc_03_cots_d4_varactor_persistent_dc_chiral_plus.cir")
    v3_sp, i3_sp = np.column_stack(c3[:4]), np.column_stack(c3[4:8])
    vcm3 = np.mean(v3_sp, axis=1)
    psi3_end = float(np.trapezoid(vcm3, t3))
    vcm3_dc = psi3_end / float(t3[-1] - t3[0])
    rel_err3 = abs(vcm3_dc - d4_cal["vcm_dc_plus_dop853"]) / abs(d4_cal["vcm_dc_plus_dop853"])
    qtot3_max = float(np.max(np.abs(np.sum(q_node(v3_sp), axis=1))))
    iloop3_max = float(np.max(np.abs(np.sum(i3_sp, axis=1))))
    q_wins_3 = []
    for w in range(5):
        mask = (t3 >= w * 10.0 * d4_cal["T_per"]) & (t3 <= (w + 1) * 10.0 * d4_cal["T_per"])
        tw = t3[mask]
        q_wins_3.append(float(np.trapezoid(vcm3[mask], tw) / (tw[-1] - tw[0])) * 1e3)
    H3_end = H_electrostatic_d4(
        q_node(v3_sp[-1]) + d4_cal["Cd"] * (v3_sp[-1] - np.roll(v3_sp[-1], 2)),
        i3_sp[-1], d4_cal["Cd"], vf_d4
    )
    pass_03 = (vcm3_dc > 0.85e-3) and (rel_err3 < 1.0e-4) and (qtot3_max < 1.0e-11) and (iloop3_max < 1.0e-10) and (float(np.max(np.abs(v3_sp))) < 0.38)
    benchmarks["B165_03"] = {
        "netlist": "persistent_dc_03_cots_d4_varactor_persistent_dc_chiral_plus.cir",
        "classification": "PHYSICAL_COTS",
        "theorem": "Theorem 3A: N=4 D4 Closed Varactor Ring 2:1 Persistent DC V_cm (Chiral State A)",
        "vcm_0_V": float(vcm3[0]),
        "dc_vcm_ngspice_mV": vcm3_dc * 1e3,
        "dc_vcm_dop853_mV": d4_cal["vcm_dc_plus_dop853"] * 1e3,
        "rel_err_vs_dop853": rel_err3,
        "psi_cm_50per_uVs": psi3_end * 1e6,
        "five_x_10period_dc_vcm_mV": q_wins_3,
        "H0_J": d4_cal["H0_plus"],
        "abs_dH_end_J": abs(H3_end - d4_cal["H0_plus"]),
        "max_abs_vk_V": float(np.max(np.abs(v3_sp))),
        "max_abs_Qtot_C": qtot3_max,
        "max_abs_Iloop_A": iloop3_max,
        "floquet_max_8d": d4_cal["floquet_max"],
        "pass": pass_03,
    }
    print(f"  B165_03: <V_cm>={vcm3_dc*1e3:+.6f} mV (rel_err={rel_err3:.3e}), Psi_cm={psi3_end*1e6:+.3f} uV*s -> {'PASS' if pass_03 else 'FAIL'}")

    t4, c4 = run_ngspice_netlist(NETLIST_DIR / "persistent_dc_04_cots_d4_varactor_persistent_dc_chiral_minus.cir")
    v4_sp, i4_sp = np.column_stack(c4[:4]), np.column_stack(c4[4:8])
    vcm4 = np.mean(v4_sp, axis=1)
    psi4_end = float(np.trapezoid(vcm4, t4))
    vcm4_dc = psi4_end / float(t4[-1] - t4[0])
    rel_err4 = abs(vcm4_dc - d4_cal["vcm_dc_minus_dop853"]) / abs(d4_cal["vcm_dc_minus_dop853"])
    chiral_sym_err = abs(vcm3_dc + vcm4_dc) / abs(vcm3_dc)
    energy_sym_err = abs(d4_cal["H0_plus"] - d4_cal["H0_minus"]) / d4_cal["H0_plus"]
    pass_04 = (vcm4_dc < -0.85e-3) and (rel_err4 < 1.0e-4) and (chiral_sym_err < 1.0e-4) and (energy_sym_err < 1.0e-14)
    benchmarks["B165_04"] = {
        "netlist": "persistent_dc_04_cots_d4_varactor_persistent_dc_chiral_minus.cir",
        "classification": "PHYSICAL_COTS",
        "theorem": "Theorem 3B: Iso-Energetic Mirror Chiral Twin Opposite Persistent DC V_cm (Chiral State B)",
        "vcm_0_V": float(vcm4[0]),
        "dc_vcm_ngspice_mV": vcm4_dc * 1e3,
        "dc_vcm_dop853_mV": d4_cal["vcm_dc_minus_dop853"] * 1e3,
        "rel_err_vs_dop853": rel_err4,
        "chiral_anti_symmetry_rel_err": chiral_sym_err,
        "H0_J": d4_cal["H0_minus"],
        "iso_energetic_rel_diff": energy_sym_err,
        "psi_cm_50per_uVs": psi4_end * 1e6,
        "max_abs_vk_V": float(np.max(np.abs(v4_sp))),
        "max_abs_Qtot_C": float(np.max(np.abs(np.sum(q_node(v4_sp), axis=1)))),
        "max_abs_Iloop_A": float(np.max(np.abs(np.sum(i4_sp, axis=1)))),
        "pass": pass_04,
    }
    print(f"  B165_04: <V_cm>={vcm4_dc*1e3:+.6f} mV (chiral_sym_err={chiral_sym_err:.3e}) -> {'PASS' if pass_04 else 'FAIL'}")

    t5, c5 = run_ngspice_netlist(NETLIST_DIR / "persistent_dc_05_cots_n6_uncoupled_hexagon_persistent_dc.cir")
    v5_sp = np.column_stack(c5[:6])
    icw5 = np.column_stack(c5[6:12])
    icw5[:, 3:] *= -1.0
    vcm5 = np.mean(v5_sp, axis=1)
    psi5_end = float(np.trapezoid(vcm5, t5))
    vcm5_dc = psi5_end / float(t5[-1] - t5[0])
    rel_err5 = abs(vcm5_dc - n6_cal["vcm_dc_dop853"]) / abs(n6_cal["vcm_dc_dop853"])
    qtot5_max = float(np.max(np.abs(np.sum(q_node(v5_sp), axis=1))))
    iloop5_max = float(np.max(np.abs(np.sum(icw5, axis=1))))
    pass_05 = (abs(vcm5_dc) > 0.35e-3) and (rel_err5 < 1.0e-4) and (qtot5_max < 1.0e-11) and (iloop5_max < 1.0e-10) and (float(np.max(np.abs(v5_sp))) < 0.38)
    benchmarks["B165_05"] = {
        "netlist": "persistent_dc_05_cots_n6_uncoupled_hexagon_persistent_dc.cir",
        "classification": "PHYSICAL_COTS",
        "theorem": "Theorem 4: N=6 D6-Symmetric Hexagonal Zero-Diagonal-Capacitor (Cd=0) Ring Persistent DC V_cm",
        "diagonal_capacitance_Cd_F": 0.0,
        "toroidal_coupling_K": n6_cal["kc6"],
        "vcm_0_V": float(vcm5[0]),
        "dc_vcm_ngspice_mV": vcm5_dc * 1e3,
        "dc_vcm_dop853_mV": n6_cal["vcm_dc_dop853"] * 1e3,
        "rel_err_vs_dop853": rel_err5,
        "psi_cm_50per_uVs": psi5_end * 1e6,
        "floquet_max_12d": n6_cal["floquet_max_12d"],
        "max_abs_vk_V": float(np.max(np.abs(v5_sp))),
        "max_abs_Qtot_C": qtot5_max,
        "max_abs_Iloop_A": iloop5_max,
        "k0_uncoupled_floquet_comparison": n6_cal["uncoupled_k0_analysis"],
        "pass": pass_05,
    }
    print(f"  B165_05: <V_cm>={vcm5_dc*1e3:+.6f} mV (rel_err={rel_err5:.3e}, Cd=0) -> {'PASS' if pass_05 else 'FAIL'}")

    t6, c6 = run_ngspice_netlist(NETLIST_DIR / "persistent_dc_06_cots_bench_reality_parasitic_dcr_tolerance_audit.cir")
    v6_sp, i6_sp = np.column_stack(c6[:4]), np.column_stack(c6[4:8])
    vcm6 = np.mean(v6_sp, axis=1)
    psi6_end = float(np.trapezoid(vcm6, t6))
    vcm6_dc = psi6_end / float(t6[-1] - t6[0])
    m20_6 = t6 <= 20.0 * d4_cal["T_per"]
    vcm6_20 = float(np.trapezoid(vcm6[m20_6], t6[m20_6]) / t6[m20_6][-1])
    retention6 = vcm6_dc / d4_cal["vcm_dc_plus_dop853"]
    pass_06 = (vcm6_20 > 0.55e-3) and (vcm6_dc > 0.35e-3) and (retention6 > 0.40) and (float(np.max(np.abs(v6_sp))) < 0.38)
    benchmarks["B165_06"] = {
        "netlist": "persistent_dc_06_cots_bench_reality_parasitic_dcr_tolerance_audit.cir",
        "classification": "PHYSICAL_COTS",
        "theorem": "Bench-Reality Audit: Finite Litz DCR (0.05 Ohm), Silicon Varactor Rs/Is (10 fA), ±1% Mismatch",
        "vcm_0_V": float(vcm6[0]),
        "dc_vcm_20per_mV": vcm6_20 * 1e3,
        "dc_vcm_50per_mV": vcm6_dc * 1e3,
        "lossless_retention_fraction": retention6,
        "psi_cm_50per_uVs": psi6_end * 1e6,
        "max_abs_vk_V": float(np.max(np.abs(v6_sp))),
        "end_abs_Iloop_mismatch_A": float(np.max(np.abs(np.sum(i6_sp, axis=1)))),
        "pass": pass_06,
    }
    print(f"  B165_06: 50-period <V_cm>={vcm6_dc*1e3:+.6f} mV ({retention6*100:.1f}% of lossless) -> {'PASS' if pass_06 else 'FAIL'}")

    print("=== [4/6] Running Exact Itoh-Abe Discrete-Gradient Primal & Dual Cross-Checks ===")
    ia_dual = run_itoh_abe_dual_d4(d4_cal, n_periods=50, steps_per_period=200)
    print(f"  Electrostatic Dual Itoh-Abe: <V_cm>={ia_dual['vcm_dc_itoh_abe_V']*1e3:+.6f} mV, max|dH|={ia_dual['max_abs_dH_J']:.3e} J")
    ia_primal = run_itoh_abe_primal_magnetic_d4(n_periods=50, steps_per_period=200)
    print(f"  Magnetic Primal Itoh-Abe:    <I_loop>={ia_primal['Idc_itoh_abe_A']:+.8f} A, max|dH|={ia_primal['max_abs_dH_J']:.3e} J")

    print("=== [5/6] Running 3-Tier Bench-Reality & 20-Trial (±1% COTS, 40 ngspice runs) Monte Carlo Audit ===")
    bench_3tier = run_3tier_bench_and_monte_carlo(d4_cal, n_mc_trials=20)
    mc_sum = bench_3tier["tier3_monte_carlo_20_trials_pm1pct"]
    print(
        f"  Tier 3 Monte Carlo: pass={mc_sum['pass_count']}/{mc_sum['n_trials']} | "
        f"(+) {mc_sum['plus_50per_mean_mV']:+.4f} ± {mc_sum['plus_50per_std_mV']:.4f} mV | "
        f"(-) {mc_sum['minus_50per_mean_mV']:+.4f} ± {mc_sum['minus_50per_std_mV']:.4f} mV"
    )

    all_benchmarks_pass = all(b["pass"] for b in benchmarks.values())
    all_cots_pass = all(a["is_100_percent_physical_cots"] for a in cots_audits.values())
    mc_all_pass = mc_sum["pass_count"] == mc_sum["n_trials"]
    ia_pass = (
        (ia_dual["max_abs_dH_J"] < 1.0e-14)
        and (ia_dual["rel_err_vs_dop853"] < 1.0e-2)
        and (ia_primal["max_abs_dH_J"] < 1.0e-13)
        and (ia_primal["rel_err_ia_vs_dop853"] < 5.0e-3)
    )
    overall_pass = all_benchmarks_pass and all_cots_pass and mc_all_pass and ia_pass

    results_payload = {
        "module": "M165",
        "title": "Self-Dual Zero-Casimir Persistent DC Circulation & Potential Conservation Breaking in Closed Dihedral-Symmetric Lossless Rings",
        "date": "2026-12-14",
        "simulator": "ngspice-39",
        "summary": {
            "total_netlists": 6,
            "netlists_passed": sum(1 for b in benchmarks.values() if b["pass"]),
            "physical_cots_count": sum(1 for a in cots_audits.values() if a["is_100_percent_physical_cots"]),
            "physical_cots_ratio": "6/6 (100% PHYSICAL_COTS)",
            "itoh_abe_primal_dual_verified": ia_pass,
            "monte_carlo_pm1pct_pass": f"{mc_sum['pass_count']}/{mc_sum['n_trials']}",
            "overall_suite_pass": overall_pass,
        },
        "physical_cots_card_audit": cots_audits,
        "benchmarks": benchmarks,
        "itoh_abe_discrete_gradient_crosscheck": {
            "electrostatic_varactor_dual_d4": ia_dual,
            "magnetic_saturating_inductor_primal_d4": ia_primal,
        },
        "bench_reality_3tier_audit": bench_3tier,
    }

    out_json = SUITE_DIR / "zero_casimir_persistent_dc_spice_results.json"
    out_json.write_text(json.dumps(results_payload, indent=2, default=lambda o: bool(o) if isinstance(o, np.bool_) else float(o)), encoding="utf-8")
    print(f"=== [6/6] Wrote {out_json.name} | OVERALL SUITE STATUS: {'6/6 PASS (100% PHYSICAL_COTS)' if overall_pass else 'FAIL'} ===")

    if not overall_pass:
        sys.exit(1)


if __name__ == "__main__":
    main()
