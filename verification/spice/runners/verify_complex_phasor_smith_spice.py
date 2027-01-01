#!/usr/bin/env python3
"""
Pack 65 (B175_01 - B175_04) Reproducible 100% PHYSICAL_COTS SPICE + Complex MNA Verification Suite
Module_175: Constructive Non-Ordered Field (NonOrderedField K), Complex Extension (ComplexExt F),
            Sesquilinear Hermitian Tellegen-Poynting Cohomology, Zobel/Boucherot Immittance &
            50-Ohm Cayley Smith-Chart Scattering Unitarity
Simulators: ngspice-39 (.ac frequency-domain + .tran time-domain) +
            scipy.linalg.solve / numpy exact complex Modified Nodal Analysis (MNA)
"""

from __future__ import annotations

import argparse
import json
import math
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np
from scipy.linalg import solve as scipy_solve

_trapezoid = getattr(np, "trapezoid", getattr(np, "trapz", None))

WORKDIR = Path(__file__).resolve().parent
PACK_NAME = "pack_65_m175_complex_field_phasor_smith_poynting"

# Canonical angular frequencies (chosen so COTS R, L, C values are exact decimals)
W_RF = 1.0e6  # 10^6 rad/s -> f0 = 159,154.94309189535 Hz (B175_01 & B175_03)
F_RF = W_RF / (2.0 * math.pi)
T_RF = 1.0 / F_RF

W_ZOBEL_WITNESS = 4.0e6  # 4*10^6 rad/s -> fw = 636,619.7723675814 Hz (Lean Thm 10.4 witness)
F_ZOBEL_WITNESS = W_ZOBEL_WITNESS / (2.0 * math.pi)

W_NET = 1.0e4  # 10^4 rad/s -> fn = 1,591.5494309189535 Hz (B175_04 3-node network)
F_NET = W_NET / (2.0 * math.pi)
T_NET = 1.0 / F_NET

# Calibrated COTS 2N3906 + 2N3904 Current-Inversion INIC trimpot & NP0 peaking trimmer at 159.155 kHz
INIC_RE2_OHM = 1035.40278842
INIC_CPEAK_PF = 6.53398615


def classify_cir_scrutiny(cir_text: str) -> dict:
    """Direct SPICE element-card audit matching run_all_spice_benchmarks scrutiny rules."""
    in_control = False
    has_b = False
    has_hybrid = False
    element_counts: dict[str, int] = {}
    forbidden_cards: list[tuple[int, str]] = []

    for idx, raw_line in enumerate(cir_text.splitlines()):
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
        "classification": cls,
        "is_physical_cots": cls == "PHYSICAL_COTS",
        "element_counts": element_counts,
        "non_cots_cards": forbidden_cards,
    }


def build_netlists() -> dict[str, str]:
    """Generate the 4 standalone 100% PHYSICAL_COTS .cir netlists for Pack 65 (M175)."""
    # -------------------------------------------------------------------------
    # B175_01: 50-Ohm RF Smith-Chart Wheatstone Reflection Bridge (5 Regimes)
    # 100% PHYSICAL_COTS: V, R, L, C, and real 2N3906/2N3904 silicon BJTs only!
    # -------------------------------------------------------------------------
    b175_01 = f"""* B175_01: 50-Ohm RF Smith-Chart Reflection Bridge Across 5 Terminations (100% PHYSICAL_COTS)
* Verifies nofFld_smith_one_sub_normSq_gamma_master_identity & nofFld_bench_50ohm_rf_smith_chart_five_regimes
.options method=trap reltol=1e-4

* Standard COTS Gummel-Poon BJT models (ON Semi / Fairchild 2N3904 & 2N3906)
.model Q2N3904 NPN(IS=6.734f XTI=3 EG=1.11 VAF=74.03 BF=416.4 NE=1.259 ISE=6.734f IKF=66.78m XTB=1.5 BR=.7371 NC=2 ISC=0 IKR=0 RC=1 CJC=3.638p MJC=.3085 VJC=.75 FC=.5 CJE=4.493p MJE=.2593 VJE=.75 TR=239.5n TF=301.2p ITF=.4 VTF=4 XTF=2 RB=10)
.model Q2N3906 PNP(IS=1.41f XTI=3 EG=1.11 VAF=18.7 BF=180.7 NE=1.5 ISE=0 IKF=80m XTB=1.5 BR=4.977 NC=2 ISC=0 IKR=0 RC=2.5 CJC=9.728p MJC=.5776 VJC=.75 FC=.5 CJE=8.063p MJE=.3677 VJE=.75 TR=33.42n TF=179.3p ITF=.4 VTF=4 XTF=6 RB=10)

* Small-signal 4 mV peak transient sine keeps 2-BJT Linvill/Larky INIC strictly in linear active regime;
* AC=2.0 V phasor sets incident reference wave a = V(n_ref) = 1.000000 V ∠ 0 deg.
Vsrc n_src 0 DC 0 AC 2.0 0 SIN(0 0.004 {F_RF:.12f} 0 0)
Rref1 n_src n_ref 50
Rref2 n_ref 0 50

* Arm 1: Matched termination Z_1 = 50 Ohm -> Gamma = 0 + j0, |Gamma|^2 = 0.0000
Rs1 n_src n_p1 50
RL1 n_p1 0 50

* Arm 2: Lossless inductive termination Z_2 = +j50 Ohm (L = 50 uH at w0 = 10^6 rad/s) -> Gamma = +j1, |Gamma|^2 = 1.0000
Rs2 n_src n_p2 50
LL2 n_p2 0 50u

* Arm 3: Lossy resistive mismatch Z_3 = 150 Ohm (3:1 VSWR) -> Gamma = 0.5 + j0, |Gamma|^2 = 0.2500
Rs3 n_src n_p3 50
RL3 n_p3 0 150

* Arm 4: Complex reactive mismatch Z_4 = 50 + j100 Ohm (50 Ohm + 100 uH) -> Gamma = 0.5 + j0.5, |Gamma|^2 = 0.5000
Rs4 n_src n_p4 50
RL4 n_p4 n_p4_mid 50
LL4 n_p4_mid 0 100u

* Arm 5: Active Negative-R INIC Z_5 = -25 Ohm via COTS 2N3906 + 2N3904 Current-Inversion NIC -> Gamma = -3, |Gamma|^2 = 9.0000
VCC n_vcc 0 DC 15
VEE n_vee 0 DC -15
Rs5 n_src n_p5 50
Cin5 n_p5 n_e1 47u
Ree1 n_vcc n_e1 2.5k
Rb1 0 n_b1 150
Rc1 n_c1 n_vee 220
Q1 n_c1 n_b1 n_e1 Q2N3906
Q2 n_b1 n_c1 n_e2 Q2N3904
Re2 n_e2 n_vee {INIC_RE2_OHM:.8f}
Cpeak n_e2 n_vee {INIC_CPEAK_PF:.8f}p

.control
ac lin 1 {F_RF:.12f} {F_RF:.12f}
wrdata b175_01_ac.dat v(n_ref) v(n_p1) v(n_p2) v(n_p3) v(n_p4) v(n_p5)
tran 0.02u 125.66370614359172u 87.96459430051421u 0.02u
wrdata b175_01_tr.dat v(n_ref) v(n_p1) v(n_p2) v(n_p3) v(n_p4) v(n_p5)
quit
.endc
.end
"""

    # -------------------------------------------------------------------------
    # B175_02: COTS All-Frequency Zobel RL || RC Constant-Resistance Twin
    # R = 50 Ohm, L = 25 uH, C = 10 nF (L/C = 2500 = R^2), 100 Hz to 100 MHz
    # -------------------------------------------------------------------------
    b175_02 = f"""* B175_02: COTS All-Frequency Zobel RL || RC Twin (R=50, L=25uH, C=10nF, L/C=R^2=2500)
* Verifies nofFld_imm_rl_rc_constant_resistance_zobel_twin & nofFld_bench_zobel_and_boucherot_ac_witness
.options method=trap reltol=1e-6 abstol=1e-12 vntol=1e-9

* Sub-circuit A: Wideband 6-decade AC sweep (100 Hz to 100 MHz) & pulse step response
* Driven by 50 V AC phasor (matches Lean Thm 10.4 V_src = 50 V) and 0->50 V 1ns step in .tran
Vin n_in 0 DC 0 AC 50.0 0 PULSE(0 50.0 50n 1n 1n 10u 20u)
Vmeas_in n_in n_z 0
R_rl n_z n_rl_mid 50
L_rl n_rl_mid 0 25u
Vmeas_rc n_z n_rc_in 0
R_rc n_rc_in n_rc_mid 50
C_rc n_rc_mid 0 10n

* Sub-circuit B: 50-Ohm Wheatstone Return-Loss Bridge testing |S11| = |Gamma| across 100 Hz - 100 MHz
Vb n_bsrc 0 DC 0 AC 2.0 0
Rb_ref1 n_bsrc n_bref 50
Rb_ref2 n_bref 0 50
Rb_s n_bsrc n_bport 50
R_brl n_bport n_brl_mid 50
L_brl n_brl_mid 0 25u
R_brc n_bport n_brc_mid 50
C_brc n_brc_mid 0 10n

.control
ac dec 50 100 100Meg
wrdata b175_02_ac_sweep.dat v(n_z) i(Vmeas_in) i(L_rl) i(Vmeas_rc) v(n_bref) v(n_bport)
ac lin 1 {F_ZOBEL_WITNESS:.12f} {F_ZOBEL_WITNESS:.12f}
wrdata b175_02_ac_witness.dat v(n_z) i(Vmeas_in) i(L_rl) i(Vmeas_rc)
tran 2n 3.0u 0 2n
wrdata b175_02_tr.dat v(n_z) i(Vmeas_in) i(L_rl) i(Vmeas_rc)
quit
.endc
.end
"""

    # -------------------------------------------------------------------------
    # B175_03: Resonant Boucherot LCL Constant-Current Immittance Gyrator
    # L1 = L2 = 50 uH, C = 20 nF, f0 = 159.154943 kHz (X = 50 Ohm), V_in = 10 V
    # -------------------------------------------------------------------------
    b175_03 = f"""* B175_03: Resonant Boucherot LCL Constant-Current Immittance Gyrator (X=50 Ohm at 159.155 kHz)
* Verifies nofFld_imm_boucherot_lcl_complex_gyrator & nofFld_imm_boucherot_lcl_witness_and_passivity
.options method=trap reltol=1e-6 abstol=1e-12 vntol=1e-9

* 10 V AC / 10 V peak sinusoidal input at f0 = 10^6 / (2*pi) = 159154.94309189535 Hz
Vin n_in 0 DC 0 AC 10.0 0 SIN(0 10.0 {F_RF:.12f} 0 0)

* Channel 1: Dead-Short Load (R_load1 = 1 mOhm) -> |I_load| = 0.200000 A, Z_in = 2.500 MOhm
V_in1 n_in n_in1 0
L1_a n_in1 n_mid1 50u
Cp_1 n_mid1 0 20n
L2_a n_mid1 n_out1 50u
V_ld1 n_out1 n_ld1 0
R_ld1 n_ld1 0 1m

* Channel 2: Matched Resistive Load (R_load2 = 50 Ohm) -> |I_load| = 0.200000 A, Z_in = 50.000 Ohm
V_in2 n_in n_in2 0
L1_b n_in2 n_mid2 50u
Cp_2 n_mid2 0 20n
L2_b n_mid2 n_out2 50u
V_ld2 n_out2 n_ld2 0
R_ld2 n_ld2 0 50

* Channel 3: Complex Reactive Load (Z_load3 = 50 + j100 Ohm: 50 Ohm + 100 uH) -> |I_load| = 0.200000 A, Z_in = 10 - j20 Ohm
V_in3 n_in n_in3 0
L1_c n_in3 n_mid3 50u
Cp_3 n_mid3 0 20n
L2_c n_mid3 n_out3 50u
V_ld3 n_out3 n_ld3 0
R_ld3 n_ld3 n_ld3_mid 50
L_ld3 n_ld3_mid 0 100u

.control
ac lin 1 {F_RF:.12f} {F_RF:.12f}
wrdata b175_03_ac.dat v(n_in) i(V_in1) i(V_ld1) i(V_in2) i(V_ld2) i(V_in3) i(V_ld3)
tran 0.05u 251.32741228718345u 188.49555921538757u 0.05u
wrdata b175_03_tr.dat v(n_in) i(V_ld2) i(V_ld3) i(V_in2) i(V_in3)
quit
.endc
.end
"""

    # -------------------------------------------------------------------------
    # B175_04: 3-Node, 4-Branch AC Phasor Network (Sesquilinear Tellegen & Poynting)
    # V_src = 10 V_rms, Z_12 = 2+j2, Z_A = 1-j3, Z_B = 1.6+j1.2 at w0 = 10^4 rad/s
    # -------------------------------------------------------------------------
    v_pk_rms10 = 10.0 * math.sqrt(2.0)
    c_a_farad = 1.0 / (3.0 * W_NET)  # 33.333333333333336 uF -> -1/(w0*C_A) = -3.000000 Ohm
    t_stop_04 = 25.0 * T_NET
    t_start_04 = 15.0 * T_NET  # Exact 10-period steady-state window [15*T, 25*T]
    dt_04 = T_NET / 400.0
    b175_04 = f"""* B175_04: 3-Node, 4-Branch AC Phasor Network (Complex KCL/KVL, Sesquilinear Tellegen & Poynting)
* Verifies nofFld_phasor_sesquilinear_tellegen_orthogonality, nofFld_phasor_complex_poynting_network_balance,
* and nofFld_bench_three_branch_complex_phasor_tellegen_poynting_master_witness
.options method=trap reltol=1e-6 abstol=1e-12 vntol=1e-9

* Branch e_01 (Node 0 -> Node 1): V_src holds Phi_1 = 10 + j0 V_rms (14.1421356237 V_pk in .tran)
* Ammeter Vm_01 oriented from n_src_p to n1 measures current I_01 flowing from Node 0 -> Node 1!
Vsrc n_src_p 0 DC 0 AC 10.0 0 SIN(0 {v_pk_rms10:.15f} {F_NET:.12f} 0 0)
Vm_01 n_src_p n1 0

* Branch e_12 (Node 1 -> Node 2): Z_12 = 2 + j2 Ohm (R_12 = 2.0 Ohm, L_12 = 200 uH at w0 = 10^4 rad/s)
Vm_12 n1 n12_in 0
R12 n12_in n12_mid 2.0
L12 n12_mid n2 200u

* Branch e_A (Node 2 -> Node 0): Z_A = 1 - j3 Ohm (R_A = 1.0 Ohm, C_A = 33.333333333333336 uF)
Vm_A n2 nA_in 0
RA nA_in nA_mid 1.0
CA nA_mid 0 {c_a_farad:.15e}

* Branch e_B (Node 2 -> Node 0): Z_B = 1.6 + j1.2 Ohm (R_B = 1.6 Ohm, L_B = 120 uH)
Vm_B n2 nB_in 0
RB nB_in nB_mid 1.6
LB nB_mid 0 120u

.control
ac lin 1 {F_NET:.12f} {F_NET:.12f}
wrdata b175_04_ac.dat v(n1) v(n2) i(Vm_01) i(Vm_12) i(Vm_A) i(Vm_B)
tran {dt_04:.12e} {t_stop_04:.12e} {t_start_04:.12e} {dt_04:.12e}
wrdata b175_04_tr.dat v(n1) v(n2) i(Vm_01) i(Vm_12) i(Vm_A) i(Vm_B)
quit
.endc
.end
"""

    return {
        "b175_01.cir": b175_01,
        "b175_02.cir": b175_02,
        "b175_03.cir": b175_03,
        "b175_04.cir": b175_04,
    }


def run_ngspice(cir_path: Path, cwd: Path) -> float:
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["ngspice", "-b", str(cir_path)],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        check=False,
    )
    elapsed = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"ngspice-39 failed on {cir_path.name} (rc={proc.returncode}):\n"
            f"{proc.stdout}\n{proc.stderr}"
        )
    return elapsed


def parse_ac_wrdata(dat_path: Path) -> tuple[np.ndarray, list[np.ndarray]]:
    """Parse ngspice .ac wrdata file where each signal occupies 3 columns (freq, re, im)."""
    raw = np.loadtxt(dat_path)
    if raw.ndim == 1:
        raw = raw[None, :]
    n_sigs = raw.shape[1] // 3
    freqs = raw[:, 0]
    sigs = [raw[:, 3 * k + 1] + 1j * raw[:, 3 * k + 2] for k in range(n_sigs)]
    return freqs, sigs


def parse_tran_wrdata(dat_path: Path) -> tuple[np.ndarray, list[np.ndarray]]:
    """Parse ngspice .tran wrdata file where each signal occupies 2 columns (time, val)."""
    raw = np.loadtxt(dat_path)
    t = raw[:, 0]
    sigs = [raw[:, 2 * k + 1] for k in range(raw.shape[1] // 2)]
    return t, sigs


def solve_mna_b175_01() -> list[complex]:
    """Exact complex MNA solution via scipy.linalg.solve for all 5 bridge terminations."""
    z0 = 50.0 + 0.0j
    loads = [
        50.0 + 0.0j,
        1j * W_RF * 50e-6,
        150.0 + 0.0j,
        50.0 + 1j * W_RF * 100e-6,
        -25.0 + 0.0j,
    ]
    gammas: list[complex] = []
    for zl in loads:
        # 3-node Wheatstone bridge MNA: unknowns [V_src, V_ref, V_port, I_vsrc]
        y_l = 1.0 / zl
        g0 = 1.0 / z0
        A = np.array(
            [
                [2.0 * g0, -g0, -g0, 1.0],
                [-g0, 2.0 * g0, 0.0, 0.0],
                [-g0, 0.0, g0 + y_l, 0.0],
                [1.0, 0.0, 0.0, 0.0],
            ],
            dtype=np.complex128,
        )
        rhs = np.array([0.0, 0.0, 0.0, 2.0 + 0.0j], dtype=np.complex128)
        sol = scipy_solve(A, rhs)
        v_ref, v_port = sol[1], sol[2]
        gammas.append((v_port - v_ref) / v_ref)
    return gammas


def verify_b175_01(cir_path: Path, dat_dir: Path, audit: dict) -> dict:
    rt = run_ngspice(cir_path, dat_dir)
    _, ac_sigs = parse_ac_wrdata(dat_dir / "b175_01_ac.dat")
    v_ref = ac_sigs[0][0]
    v_ports = [ac_sigs[k][0] for k in range(1, 6)]
    gammas_spice = [(vp - v_ref) / v_ref for vp in v_ports]
    gammas_mna = solve_mna_b175_01()

    t_tr01, tr_sigs = parse_tran_wrdata(dat_dir / "b175_01_tr.dat")
    dur01 = float(t_tr01[-1] - t_tr01[0])
    vref_mean = float(_trapezoid(tr_sigs[0], t_tr01) / dur01)
    vref_tr = tr_sigs[0] - vref_mean
    vref_ms = float(_trapezoid(vref_tr**2, t_tr01) / dur01)
    tran_gamma_sq = []
    for k in range(1, 6):
        raw_refl = tr_sigs[k] - tr_sigs[0]
        refl_mean = float(_trapezoid(raw_refl, t_tr01) / dur01)
        vrefl = raw_refl - refl_mean
        tran_gamma_sq.append(float((_trapezoid(vrefl**2, t_tr01) / dur01) / vref_ms))

    # Inverse Cayley reconstruction on Regime 4 (Z = 50 + j100) and Regime 5 (Z = -25)
    g4 = gammas_spice[3]
    z4_cayley = 50.0 * (1.0 + g4) / (1.0 - g4)
    g5 = gammas_spice[4]
    z5_cayley = 50.0 * (1.0 + g5) / (1.0 - g5)

    max_ac_vs_mna_err = float(
        max(abs(gs - gm) for gs, gm in zip(gammas_spice, gammas_mna))
    )
    g_sq = [float(abs(g) ** 2) for g in gammas_spice]

    passed = (
        audit["is_physical_cots"]
        and max_ac_vs_mna_err < 1e-6
        and abs(g_sq[0] - 0.0) < 1e-12
        and abs(g_sq[1] - 1.0) < 1e-9
        and abs(g_sq[2] - 0.25) < 1e-10
        and abs(gammas_spice[3] - (0.5 + 0.5j)) < 1e-9
        and abs(g_sq[3] - 0.5) < 1e-9
        and abs(z4_cayley - (50.0 + 100.0j)) < 1e-7
        and abs(g_sq[4] - 9.0) < 1e-4
        and abs(tran_gamma_sq[4] - 9.0) < 1e-2
    )

    labels = ["50R_match", "j50_ind", "150R_3to1", "50+j100_react", "-25R_2BJT_INIC"]
    regimes_detail = {}
    for idx, lbl in enumerate(labels):
        gs = gammas_spice[idx]
        gm = gammas_mna[idx]
        regimes_detail[lbl] = {
            "gamma_spice_re": round(float(gs.real), 8),
            "gamma_spice_im": round(float(gs.imag), 8),
            "normSq_gamma_spice_ac": round(g_sq[idx], 8),
            "normSq_gamma_spice_tran": round(tran_gamma_sq[idx], 6),
            "normSq_gamma_scipy_mna": round(float(abs(gm) ** 2), 8),
            "abs_err_vs_mna": float(abs(gs - gm)),
        }

    return {
        "id": "B175_01",
        "classification": audit["classification"],
        "modules": ["M175"],
        "theorem_name": (
            "50-Ohm RF Smith-Chart Reflection Bridge Across 5 Passive/Lossless/Active Regimes "
            "(nofFld_smith_one_sub_normSq_gamma_master_identity, nofFld_bench_50ohm_rf_smith_chart_five_regimes)"
        ),
        "theoretical_value": (
            "|Gamma|^2 = [0, 1, 0.25, 0.5 (Gamma=0.5+j0.5), 9.0 (Z=-25 Ohm NIC)]; "
            "Inverse Cayley Z0*(1+G)/(1-G) = 50+j100 Ohm"
        ),
        "spice_measured": (
            f"|Gamma|^2(AC)=[{g_sq[0]:.4f}, {g_sq[1]:.4f}, {g_sq[2]:.4f}, {g_sq[3]:.4f} "
            f"(G={g4.real:.4f}{g4.imag:+.4f}j, Z_inv={z4_cayley.real:.3f}{z4_cayley.imag:+.3f}j), "
            f"{g_sq[4]:.4f} (2N3906+2N3904 INIC Z={z5_cayley.real:.4f} Ohm, tran |G|^2={tran_gamma_sq[4]:.4f})]"
        ),
        "rel_error_or_drift": f"{max_ac_vs_mna_err:.3e}",
        "bench_tier": "Tier 2 (50-Ohm RF Wheatstone Directional Bridge + 2N3906/2N3904 Linvill/Larky INIC)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 2: Intermediate RF / Active / Precision Bench",
        "metrics": {
            "freq_Hz": F_RF,
            "max_ac_vs_scipy_mna_abs_err": max_ac_vs_mna_err,
            "cayley_recovered_Z4_ohm": [round(float(z4_cayley.real), 6), round(float(z4_cayley.imag), 6)],
            "cayley_recovered_Z5_inic_ohm": [round(float(z5_cayley.real), 6), round(float(z5_cayley.imag), 6)],
            "regimes": regimes_detail,
            "scrutiny_audit": audit,
        },
    }


def solve_mna_b175_02(freqs: np.ndarray) -> np.ndarray:
    """Exact complex MNA input impedance Z_in(f) across all sweep frequencies."""
    r = 50.0
    l = 25e-6
    c = 10e-9
    z_out = np.zeros(len(freqs), dtype=np.complex128)
    for idx, f in enumerate(freqs):
        w = 2.0 * math.pi * float(f)
        # Nodes: n1 (port), n2 (between R_rl and L_rl), n3 (between R_rc and C_rc), I_vin
        g = 1.0 / r
        yl = 1.0 / (1j * w * l)
        yc = 1j * w * c
        A = np.array(
            [
                [2.0 * g, -g, -g, 1.0],
                [-g, g + yl, 0.0, 0.0],
                [-g, 0.0, g + yc, 0.0],
                [1.0, 0.0, 0.0, 0.0],
            ],
            dtype=np.complex128,
        )
        sol = scipy_solve(A, np.array([0.0, 0.0, 0.0, 50.0 + 0.0j], dtype=np.complex128))
        i_in = -sol[3]
        z_out[idx] = sol[0] / i_in
    return z_out


def verify_b175_02(cir_path: Path, dat_dir: Path, audit: dict) -> dict:
    rt = run_ngspice(cir_path, dat_dir)
    freqs, sweep_sigs = parse_ac_wrdata(dat_dir / "b175_02_ac_sweep.dat")
    v_z, i_in, _, _, v_bref, v_bport = sweep_sigs
    z_in_spice = v_z / i_in
    phase_deg = np.degrees(np.angle(z_in_spice))
    gamma_bridge = (v_bport - v_bref) / v_bref

    z_in_mna = solve_mna_b175_02(freqs)
    max_z_err_ohm = float(np.max(np.abs(z_in_spice - 50.0)))
    max_phase_deg = float(np.max(np.abs(phase_deg)))
    max_s11_mag = float(np.max(np.abs(gamma_bridge)))
    max_mna_diff = float(np.max(np.abs(z_in_spice - z_in_mna)))

    # Witness point at w = 4e6 rad/s (Z_RL = 50 + j100, Z_RC = 50 - j25, V_src = 50 V)
    _, wit_sigs = parse_ac_wrdata(dat_dir / "b175_02_ac_witness.dat")
    vw, i_tot_w, i_rl_w, i_rc_w = [s[0] for s in wit_sigs]
    s_rl = vw * np.conj(i_rl_w)
    s_rc = vw * np.conj(i_rc_w)
    s_tot = vw * np.conj(i_tot_w)

    # Time-domain 50V step flatness check after 1 ns rise completes (t in [60 ns, 3 us])
    t_tr, tr_sigs = parse_tran_wrdata(dat_dir / "b175_02_tr.dat")
    vz_tr, iin_tr, irl_tr, irc_tr = tr_sigs
    flat_mask = t_tr >= 60e-9
    r_step_tr = vz_tr[flat_mask] / iin_tr[flat_mask]
    max_step_r_rel_err = float(np.max(np.abs(r_step_tr - 50.0)) / 50.0)

    passed = (
        audit["is_physical_cots"]
        and len(freqs) >= 300
        and max_z_err_ohm < 1e-9
        and max_phase_deg < 1e-9
        and max_s11_mag < 1e-11
        and max_mna_diff < 1e-10
        and abs(s_rl - (10.0 + 20.0j)) < 1e-8
        and abs(s_rc - (40.0 - 20.0j)) < 1e-8
        and abs(s_tot - (50.0 + 0.0j)) < 1e-8
        and max_step_r_rel_err < 1e-4
    )

    return {
        "id": "B175_02",
        "classification": audit["classification"],
        "modules": ["M175"],
        "theorem_name": (
            "All-Frequency Zobel Constant-Resistance RL || RC Twin (L/C = R^2 = 2500, 100 Hz - 100 MHz; "
            "nofFld_imm_rl_rc_constant_resistance_zobel_twin, nofFld_bench_zobel_and_boucherot_ac_witness)"
        ),
        "theoretical_value": (
            "Z_in(f) = 50.000 Ohm ∠ 0.000 deg across 100 Hz - 100 MHz (|Gamma|=0); "
            "at 636.62 kHz (50 V): S_RL=10+j20 VA, S_RC=40-j20 VA, S_in=50+j0 W"
        ),
        "spice_measured": (
            f"100 Hz-100 MHz ({len(freqs)} pts): |Z_in|=50.000000±{max_z_err_ohm:.2e} Ohm, "
            f"max|∠Z_in|={max_phase_deg:.2e} deg, max|S11|={max_s11_mag:.2e}; "
            f"S_RL={s_rl.real:.3f}{s_rl.imag:+.3f}j, S_RC={s_rc.real:.3f}{s_rc.imag:+.3f}j VA; "
            f"step R_in(t)=50±{max_step_r_rel_err*50:.2e} Ohm"
        ),
        "rel_error_or_drift": f"{max_z_err_ohm / 50.0:.3e}",
        "bench_tier": "Tier 1 ($2 COTS 2x 50-Ohm 0.1% Thin-Film + 25 uH RF Inductor + 10 nF C0G/NP0 Cap)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "freq_min_Hz": float(freqs[0]),
            "freq_max_Hz": float(freqs[-1]),
            "n_freq_points": int(len(freqs)),
            "max_abs_Zin_err_ohm": max_z_err_ohm,
            "max_abs_phase_deg": max_phase_deg,
            "max_abs_S11_bridge": max_s11_mag,
            "max_spice_vs_scipy_mna_ohm": max_mna_diff,
            "witness_636kHz_50V": {
                "S_RL_VA": [round(float(s_rl.real), 6), round(float(s_rl.imag), 6)],
                "S_RC_VA": [round(float(s_rc.real), 6), round(float(s_rc.imag), 6)],
                "S_total_VA": [round(float(s_tot.real), 6), round(float(s_tot.imag), 6)],
            },
            "step_response_max_rel_R_err": max_step_r_rel_err,
            "irl_end_A": round(float(irl_tr[-1]), 6),
            "irc_peak_A": round(float(np.max(irc_tr)), 6),
            "scrutiny_audit": audit,
        },
    }


def solve_mna_b175_03() -> list[tuple[complex, complex]]:
    """Exact complex MNA solution for the Boucherot LCL T-network across all 3 loads."""
    zl1 = 1j * W_RF * 50e-6
    zl2 = 1j * W_RF * 50e-6
    yc = 1j * W_RF * 20e-9
    loads = [1e-3 + 0.0j, 50.0 + 0.0j, 50.0 + 1j * W_RF * 100e-6]
    out: list[tuple[complex, complex]] = []
    for z_ld in loads:
        y1 = 1.0 / zl1
        y2 = 1.0 / zl2
        yld = 1.0 / z_ld
        # Unknowns: [V_in, V_mid, V_out, I_vin]
        A = np.array(
            [
                [y1, -y1, 0.0, 1.0],
                [-y1, y1 + yc + y2, -y2, 0.0],
                [0.0, -y2, y2 + yld, 0.0],
                [1.0, 0.0, 0.0, 0.0],
            ],
            dtype=np.complex128,
        )
        sol = scipy_solve(A, np.array([0.0, 0.0, 0.0, 10.0 + 0.0j], dtype=np.complex128))
        i_in = -sol[3]
        i_load = sol[2] * yld
        z_in = sol[0] / i_in
        out.append((i_load, z_in))
    return out


def verify_b175_03(cir_path: Path, dat_dir: Path, audit: dict) -> dict:
    rt = run_ngspice(cir_path, dat_dir)
    _, ac_sigs = parse_ac_wrdata(dat_dir / "b175_03_ac.dat")
    v_in = ac_sigs[0][0]
    i_in1, i_ld1, i_in2, i_ld2, i_in3, i_ld3 = [ac_sigs[k][0] for k in range(1, 7)]
    z_in1, z_in2, z_in3 = v_in / i_in1, v_in / i_in2, v_in / i_in3

    mna_res = solve_mna_b175_03()
    target_iload = -1j * (10.0 / 50.0)  # -j 0.200000 A (|I_load| = 0.200000 A ∠ -90 deg)

    i_loads = [i_ld1, i_ld2, i_ld3]
    z_ins = [z_in1, z_in2, z_in3]
    max_iload_err = float(max(abs(il - target_iload) for il in i_loads))
    rel_iload_err = max_iload_err / abs(target_iload)
    max_mna_iload_diff = float(max(abs(il - mr[0]) for il, mr in zip(i_loads, mna_res)))

    # Time-domain steady-state peak load currents for matched (50R) and reactive (50+j100R) channels
    t_tr03, tr_sigs = parse_tran_wrdata(dat_dir / "b175_03_tr.dat")
    _, ild2_tr, ild3_tr, _, _ = tr_sigs
    dur03 = float(t_tr03[-1] - t_tr03[0])
    m2 = float(_trapezoid(ild2_tr, t_tr03) / dur03)
    m3 = float(_trapezoid(ild3_tr, t_tr03) / dur03)
    ild2_pk_tr = float(math.sqrt(2.0 * float(_trapezoid((ild2_tr - m2) ** 2, t_tr03) / dur03)))
    ild3_pk_tr = float(math.sqrt(2.0 * float(_trapezoid((ild3_tr - m3) ** 2, t_tr03) / dur03)))

    passed = (
        audit["is_physical_cots"]
        and rel_iload_err < 1e-10
        and max_mna_iload_diff < 1e-12
        and abs(z_in1 - 2.5e6) / 2.5e6 < 1e-9
        and abs(z_in2 - 50.0) / 50.0 < 1e-10
        and abs(z_in3 - (10.0 - 20.0j)) / abs(10.0 - 20.0j) < 1e-10
        and abs(ild2_pk_tr - 0.2) < 5e-4
        and abs(ild3_pk_tr - 0.2) < 5e-4
    )

    return {
        "id": "B175_03",
        "classification": audit["classification"],
        "modules": ["M175"],
        "theorem_name": (
            "Resonant Boucherot LCL Constant-Current Immittance Gyrator (X = 50 Ohm at 159.155 kHz; "
            "nofFld_imm_boucherot_lcl_complex_gyrator, nofFld_imm_boucherot_lcl_witness_and_passivity)"
        ),
        "theoretical_value": (
            "I_load = -j*(V_in/50) = 0.2000 A ∠ -90 deg invariant across 1 mOhm, 50 Ohm, 50+j100 Ohm; "
            "Z_in = 2500 / Z_load = [2.500 MOhm, 50.000 Ohm, 10 - j20 Ohm]"
        ),
        "spice_measured": (
            f"|I_load|(AC)=[{abs(i_ld1):.6f}, {abs(i_ld2):.6f}, {abs(i_ld3):.6f}] A "
            f"(∠=[{np.degrees(np.angle(i_ld1)):.3f}, {np.degrees(np.angle(i_ld2)):.3f}, "
            f"{np.degrees(np.angle(i_ld3)):.3f}] deg, tran pk=[{ild2_pk_tr:.5f}, {ild3_pk_tr:.5f}] A); "
            f"Z_in=[{z_in1.real/1e6:.4f} MOhm, {z_in2.real:.4f} Ohm, {z_in3.real:.4f}{z_in3.imag:+.4f}j Ohm]"
        ),
        "rel_error_or_drift": f"{rel_iload_err:.3e}",
        "bench_tier": "Tier 1 ($3 COTS 2x 50 uH Ferrite-Pot/Air Inductors + 20 nF C0G Cap + 3 Load Banks)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "freq_Hz": F_RF,
            "characteristic_X_ohm": 50.0,
            "load_short_1mOhm": {
                "I_load_A": [round(float(i_ld1.real), 9), round(float(i_ld1.imag), 9)],
                "Z_in_ohm": [round(float(z_in1.real), 4), round(float(z_in1.imag), 6)],
            },
            "load_matched_50Ohm": {
                "I_load_A": [round(float(i_ld2.real), 9), round(float(i_ld2.imag), 9)],
                "I_load_tran_pk_A": round(ild2_pk_tr, 6),
                "Z_in_ohm": [round(float(z_in2.real), 6), round(float(z_in2.imag), 9)],
            },
            "load_reactive_50_plus_j100Ohm": {
                "I_load_A": [round(float(i_ld3.real), 9), round(float(i_ld3.imag), 9)],
                "I_load_tran_pk_A": round(ild3_pk_tr, 6),
                "Z_in_ohm": [round(float(z_in3.real), 6), round(float(z_in3.imag), 6)],
            },
            "max_rel_iload_spread": rel_iload_err,
            "max_spice_vs_scipy_mna_A": max_mna_iload_diff,
            "scrutiny_audit": audit,
        },
    }


def solve_mna_b175_04() -> dict[str, complex]:
    """Exact complex MNA solution for the 3-node, 4-branch AC phasor network."""
    z12 = 2.0 + 2.0j
    za = 1.0 - 3.0j
    zb = 1.6 + 1.2j
    y12, ya, yb = 1.0 / z12, 1.0 / za, 1.0 / zb
    # Unknowns: [Phi_1, Phi_2, I_vsrc_mna] where Vsrc keeps Phi_1 = 10 + j0
    A = np.array(
        [
            [y12, -y12, 1.0],
            [-y12, y12 + ya + yb, 0.0],
            [1.0, 0.0, 0.0],
        ],
        dtype=np.complex128,
    )
    sol = scipy_solve(A, np.array([0.0, 0.0, 10.0 + 0.0j], dtype=np.complex128))
    phi1, phi2 = sol[0], sol[1]
    i01 = -sol[2]  # Current entering node 1 from source (0 -> 1)
    i12 = (phi1 - phi2) * y12
    ia = phi2 * ya
    ib = phi2 * yb
    return {"Phi_1": phi1, "Phi_2": phi2, "I_01": i01, "I_12": i12, "I_A": ia, "I_B": ib}


def verify_b175_04(cir_path: Path, dat_dir: Path, audit: dict) -> dict:
    rt = run_ngspice(cir_path, dat_dir)
    _, ac_sigs = parse_ac_wrdata(dat_dir / "b175_04_ac.dat")
    phi1, phi2, i01, i12, ia, ib = [ac_sigs[k][0] for k in range(6)]
    phi0 = 0.0 + 0.0j

    # Oriented graph G (V=3 nodes {0,1,2}, E=4 branches {e_01: 0->1, e_12: 1->2, e_A: 2->0, e_B: 2->0})
    v01 = phi0 - phi1
    v12 = phi1 - phi2
    v20 = phi2 - phi0

    # Nodal complex divergences & conjugate-current KCL invariance (Thm 7.7 & 7.8)
    div_v0 = i01 - ia - ib
    div_v1 = i12 - i01
    div_v2 = ia + ib - i12
    max_kcl_res = float(max(abs(div_v0), abs(div_v1), abs(div_v2)))

    div_conj_v0 = np.conj(i01) - np.conj(ia) - np.conj(ib)
    div_conj_v1 = np.conj(i12) - np.conj(i01)
    div_conj_v2 = np.conj(ia) + np.conj(ib) - np.conj(i12)
    max_conj_kcl_res = float(max(abs(div_conj_v0), abs(div_conj_v1), abs(div_conj_v2)))

    # Complex KVL loop residual
    kvl_loop_res = float(abs(v01 + v12 + v20))

    # Sesquilinear Hermitian Tellegen sum: sum_{e=1}^4 V_e * conj(I_e) (Thm 7.11)
    s01 = v01 * np.conj(i01)
    s12 = v12 * np.conj(i12)
    sa = v20 * np.conj(ia)
    sb = v20 * np.conj(ib)
    tellegen_sum = s01 + s12 + sa + sb
    tellegen_conj_sum = (
        i01 * np.conj(v01) + i12 * np.conj(v12) + ia * np.conj(v20) + ib * np.conj(v20)
    )
    tellegen_abs = float(abs(tellegen_sum))

    # Delivered Complex Poynting Power S_in = Phi_1 * conj(I_01) = S_12 + S_A + S_B (Thm 7.16 & 7.17)
    s_in = phi1 * np.conj(i01)
    s_passive = s12 + sa + sb
    poynting_balance_err = float(abs(s_in - s_passive))

    # Time-domain steady-state integration over exact 10 periods [15*T, 25*T]
    t_tr, tr_sigs = parse_tran_wrdata(dat_dir / "b175_04_tr.dat")
    v1_tr, _, i01_tr, i12_tr, ia_tr, ib_tr = tr_sigs
    dur = float(t_tr[-1] - t_tr[0])
    p_in_tran = float(_trapezoid(v1_tr * i01_tr, t_tr) / dur)
    p_joule_tran = float(
        _trapezoid(2.0 * i12_tr**2 + 1.0 * ia_tr**2 + 1.6 * ib_tr**2, t_tr) / dur
    )

    mna = solve_mna_b175_04()
    max_mna_err = float(
        max(
            abs(phi2 - mna["Phi_2"]),
            abs(i01 - mna["I_01"]),
            abs(i12 - mna["I_12"]),
            abs(ia - mna["I_A"]),
            abs(ib - mna["I_B"]),
        )
    )

    passed = (
        audit["is_physical_cots"]
        and max_kcl_res < 1e-13
        and max_conj_kcl_res < 1e-13
        and kvl_loop_res < 1e-13
        and tellegen_abs < 1e-13
        and abs(tellegen_conj_sum) < 1e-13
        and poynting_balance_err < 1e-13
        and abs(s_in - (20.0 + 10.0j)) < 1e-9
        and abs(s12 - (10.0 + 10.0j)) < 1e-9
        and abs(sa - (2.0 - 6.0j)) < 1e-9
        and abs(sb - (8.0 + 6.0j)) < 1e-9
        and abs(p_in_tran - 20.0) < 5e-3
        and abs(p_joule_tran - 20.0) < 5e-3
        and max_mna_err < 1e-10
    )

    return {
        "id": "B175_04",
        "classification": audit["classification"],
        "modules": ["M175"],
        "theorem_name": (
            "3-Node, 4-Branch AC Phasor Network Sesquilinear Tellegen & Complex Poynting Balance "
            "(nofFld_phasor_sesquilinear_tellegen_orthogonality, nofFld_phasor_complex_poynting_network_balance)"
        ),
        "theoretical_value": (
            "Phi_2 = 4-j2 V, I_12 = 2-j1 A, I_A = 1+j1 A, I_B = 1-j2 A; "
            "|sum V_e*conj(I_e)| = 0; S_in = 20.000 W + j10.000 VAR (S_12=10+j10, S_A=2-j6, S_B=8+j6)"
        ),
        "spice_measured": (
            f"Phi_2={phi2.real:.4f}{phi2.imag:+.4f}j V, I=[{i12.real:.3f}{i12.imag:+.3f}j, "
            f"{ia.real:.3f}{ia.imag:+.3f}j, {ib.real:.3f}{ib.imag:+.3f}j] A; "
            f"|sum V_e I_e*|={tellegen_abs:.2e} VA, S_in={s_in.real:.4f}{s_in.imag:+.4f}j VA "
            f"(tran <P_in>={p_in_tran:.4f} W, <P_Joule>={p_joule_tran:.4f} W)"
        ),
        "rel_error_or_drift": f"{tellegen_abs:.3e}",
        "bench_tier": "Tier 1 ($4 COTS 3-Resistor / 2-Inductor / 1-Film-Cap 1.59 kHz AC Phasor Network)",
        "runtime_s": round(rt, 3),
        "status": "PASS" if passed else "FAIL",
        "pack": PACK_NAME,
        "bench_tier_normalized": "Tier 1: Direct COTS Benchtop (DMM / Scope / FuncGen / VNA)",
        "metrics": {
            "freq_Hz": F_NET,
            "Phi_2_V": [round(float(phi2.real), 9), round(float(phi2.imag), 9)],
            "I_01_A": [round(float(i01.real), 9), round(float(i01.imag), 9)],
            "I_12_A": [round(float(i12.real), 9), round(float(i12.imag), 9)],
            "I_A_A": [round(float(ia.real), 9), round(float(ia.imag), 9)],
            "I_B_A": [round(float(ib.real), 9), round(float(ib.imag), 9)],
            "max_kcl_residual_A": max_kcl_res,
            "max_conj_kcl_residual_A": max_conj_kcl_res,
            "kvl_loop_residual_V": kvl_loop_res,
            "sesquilinear_tellegen_residual_VA": tellegen_abs,
            "conjugate_tellegen_residual_VA": float(abs(tellegen_conj_sum)),
            "S_in_VA": [round(float(s_in.real), 9), round(float(s_in.imag), 9)],
            "S_12_VA": [round(float(s12.real), 9), round(float(s12.imag), 9)],
            "S_A_VA": [round(float(sa.real), 9), round(float(sa.imag), 9)],
            "S_B_VA": [round(float(sb.real), 9), round(float(sb.imag), 9)],
            "poynting_port_vs_branches_err_VA": poynting_balance_err,
            "tran_avg_P_in_W": round(p_in_tran, 6),
            "tran_avg_P_joule_W": round(p_joule_tran, 6),
            "max_spice_vs_scipy_mna_err": max_mna_err,
            "scrutiny_audit": audit,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Pack 65 (Module_175) 100% PHYSICAL_COTS SPICE + Complex MNA verification suite"
    )
    parser.add_argument(
        "--workdir",
        type=Path,
        default=WORKDIR,
        help="Output directory for complex_phasor_smith_spice_results.json (default: script directory)",
    )
    parser.add_argument(
        "--emit-cir-dir",
        type=Path,
        default=None,
        help="Optional directory to also write standalone b175_01.cir .. b175_04.cir netlists",
    )
    args = parser.parse_args()
    workdir = args.workdir.resolve()
    workdir.mkdir(parents=True, exist_ok=True)

    t_wall0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="m175_spice_") as tmpd:
        tmp_dir = Path(tmpd)
        netlists = build_netlists()
        audits: dict[str, dict] = {}
        cir_paths: dict[str, Path] = {}
        for name, text in netlists.items():
            p = tmp_dir / name
            p.write_text(text, encoding="utf-8")
            cir_paths[name] = p
            audits[name] = classify_cir_scrutiny(text)
            if args.emit_cir_dir is not None:
                args.emit_cir_dir.resolve().mkdir(parents=True, exist_ok=True)
                # Write portable relative-path wrdata version when exporting standalone .cir files
                (args.emit_cir_dir.resolve() / name).write_text(text, encoding="utf-8")

        results = [
            verify_b175_01(cir_paths["b175_01.cir"], tmp_dir, audits["b175_01.cir"]),
            verify_b175_02(cir_paths["b175_02.cir"], tmp_dir, audits["b175_02.cir"]),
            verify_b175_03(cir_paths["b175_03.cir"], tmp_dir, audits["b175_03.cir"]),
            verify_b175_04(cir_paths["b175_04.cir"], tmp_dir, audits["b175_04.cir"]),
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
        "simulator": "** ngspice-39 : Circuit level simulation program (+ scipy.linalg.solve exact complex MNA)",
        "total_packs": 1,
        "total_netlists": 4,
        "total_benchmarks": 4,
        "passed": passed_count,
        "failed": failed_count,
        "m_modules_covered": 1,
        "m_modules_total": 1,
        "wall_time_s": wall_s,
        "scrutiny_counts_pack65": scrutiny_counts,
        "bench_tier_counts": tier_counts,
        "packs": [
            {
                "pack": PACK_NAME,
                "modules": "M175",
                "domain": (
                    "Constructive NonOrderedField & ComplexExt AC Phasor Tellegen-Poynting Cohomology, "
                    "Zobel/Boucherot Immittance & 50-Ohm Cayley Smith-Chart Scattering"
                ),
                "cir_count": 4,
                "scrutiny_counts": scrutiny_counts,
                "passed": passed_count,
                "total": len(results),
                "elapsed_s": wall_s,
            }
        ],
        "benchmarks": results,
    }

    out_json = workdir / "complex_phasor_smith_spice_results.json"
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(
        f"Pack 65 (M175) Verification Complete: {passed_count}/{len(results)} PASS "
        f"| PHYSICAL_COTS={scrutiny_counts['PHYSICAL_COTS']}/4 | wall={wall_s:.2f}s"
    )
    for r in results:
        print(f"  [{r['status']}] {r['id']} ({r['classification']}): {r['spice_measured']}")
    if failed_count > 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
