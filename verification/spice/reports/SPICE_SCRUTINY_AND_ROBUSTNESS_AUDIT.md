# FieldLean v2.0.10 (Packs 01–42 Baseline Cohort: 224 Netlists) — SPICE Peer-Scrutiny & Non-Ideal Robustness Audit

  - **Total Netlists Audited**: 224 .cir netlists across 42 packs (100% of [spice_benchmarks_v152_224netlists.zip](https://drive.google.com/file/d/1P72C8PkLTTr2NQxwSq93-1lEjCXSVNfr/view?usp=drivesdk))
  - **Nominal ngspice-39 Pass Rate**: 224/224 (100.0%)
  - **Architectural Scrutiny Classification (Direct .cir Element-Card Audit)**:

      - **PHYSICAL_COTS** (strictly passive/semiconductor/switch R, L, C, K, D, Q, M, S, X, V, I primitives — zero B-sources and zero ideal controlled sources): **139/224** (62.1%) — up from 80/160 in Packs 01–26 (+59 pure COTS hardware netlists in Wave 11!)
      - **HYBRID_ANALOG** (uses linear ideal controlled sources E, G, H, F for op-amp macros, gyrators, coupled-mode analogs, or port sensing): **22/224** (9.8%) — up from 17/160 in Packs 01–26 (+5 linear op-amp/buffer netlists in M147 and B150_03)
      - **BEHAVIORAL_EMULATION** (uses SPICE B-source arbitrary algebraic/ODE expressions to emulate multiphysics, quantum/cryogenic, or stochastic rate equations): **63/224** (28.1%) — **0 B-sources added across all 64 Wave-11 netlists!**

## 1. Epistemic Boundary (Surviving Peer Review)

To prevent conflating mathematical consistency with physical hardware validation, every netlist in this 224-netlist baseline cohort (and across all 465/465 netlists of the FieldLean v2.0.10 85-pack suite) is explicitly classified:

1.  **PHYSICAL_COTS** netlists test genuine SPICE semiconductor/passive circuit physics (e.g., 1N4148 diode BICs, TL072 NGD chains, switched-capacitor charge-sharing balancers, RLC/coupled-inductor converters) and can be built directly on a breadboard/PCB.
2.  **HYBRID_ANALOG** netlists model linearized active networks (e.g., op-amp NICs, gyrators, non-Hermitian asymmetric ladders) where real-world bandwidth, slew rate, and supply rails bound the operating window.
3.  **BEHAVIORAL_EMULATION** netlists (B-sources) serve as independent numerical ODE cross-checks of Lean 4 algebraic theorems (e.g., M42 memcapacitor cycle, M134 multiphysics energy ledgers, M135 Schnakenberg rate equations, M109–M120 quantum/cryogenic analogs); they are **not** physical hardware demonstrations.

## 2. Live ngspice-39 Non-Ideal Hardware Stress Tests (ESR, Tolerance, Leakage & ADC Noise)

### A. Module 133 (M133) Monte Carlo ESR & Tolerance Stress Test (10 trials/tier)

| **Circuit** | **Ideal (**ngspice-39**)** | **Realistic COTS (**0.4 Ω ESR, ±1%**)** | **Cheap Breadboard (**1.0 Ω ESR, ±5%**)** | **Hardware Verdict** |
| :-: | :-: | :-: | :-: | :-: |
| **9:1 1N4148 Diode BIC** (t=200 μs) | 90.00% (V_port=0.37 mV) | 80.42–80.63% (V_port=7.11 mV) | 66.84–68.82% (V_port=32.84 mV) | **Robust** (V_port ≪ 600 mV turn-on) |
| **Ohmic Zeno** (5 Ω → 10 kΩ, t=500 μs) | 0.00% → 97.75% | 0.00% → 14.12–16.73% (±5%) | 0.00% → 2.05–3.53% | **ESR-Sensitive** (needs <0.2 Ω toroids or 1 mH coils) |
| **2-Stage TL072 NGD** (3 MHz GBW) | +185.0 μs | +185.0 μs (±1%) | +180.0–190.0 μs (±5%) | **Highly Robust** |

### B. Module 136 (M136) Settling, Leakage & ADC Quantization Stress Test (C1=4mF, C2=2mF, C3=6mF, Ron12=50mΩ, Ron23=85mΩ, τ_max=127.5 μs)

| **Regime** | **Condition** | **C1 Error** | **C3 Error** | **V_inf Error** | **Engineering Takeaway** |
| :-: | :-: | :-: | :-: | :-: | :-: |
| **Switch Settling** | 3τ (0.383 ms) | 0.449% | 23.747% | 1.405 mV | Under-settled; avoid < 7τ |
| **Switch Settling** | 7τ (0.893 ms) | 0.003% | 0.369% | 0.001 mV | Production threshold (<0.4%) |
| **Switch Settling** | 10τ (1.275 ms) | 0.000% | 0.018% | 0.000 mV | Machine-precision settling |
| **Cell Leakage (**10τ**)** | 10 kΩ/cell | 0.106% | 0.135% | 0.625 mV | Negligible for healthy supercaps/cells |
| **Cell Leakage (**10τ**)** | 1 kΩ/cell | 1.050% | 1.199% | 6.243 mV | Severely degraded cell regime |
| **ADC MC (**ΔV=1.60 V**, 500 trials)** | 12-bit / 16-bit (5V FS) | 0.71% / 0.04% p95 | 1.20% / 0.09% p95 | 2.38 mV / 0.13 mV | 12-bit MCU ADC works cleanly |
| **ADC MC (**ΔV=0.20 V**, 500 trials)** | 10-bit / 16-bit (5V FS) | 28.57% / 0.37% p95 | 55.56% / 0.73% p95 | fail / 0.13 mV | Small-ΔV requires 16-bit BMS ADC (LTC6811/BQ76952) |

### **C. Wave 11 (M137-M152) Non-Ideal DCR, Tolerance, Quantization & Parasitic Envelopes**

  - **M137 (Pack 27, 4/4 PHYSICAL_COTS)**: 4-sample single-Hall SMES coil reconstruction achieves 0.006% L3 error at 10-tau dwell and 0.37% under 1 mOhm LN2 cryo-Cu DCR (0.28% p95 under 16-bit 20 A ADC quantization), degrading to 15.01% on 50 mOhm room-temp COTS chokes.
  - **M139 (Pack 29, 4/4 PHYSICAL_COTS)**: 4-tap projective Mobius Pt100 RTD cross-ratio recovers 138.5000 Ohm within 0.023 mOhm despite 50-Ohm asymmetric cable resistance (42 + 8 Ohm), 10 kOhm shunt leakage, 25% supply droop, and 150 mV ADC offset (outperforming 2-wire 173.64 Ohm, 3-wire 157.64 Ohm, and 3-tap affine +8.90 Ohm bias).
  - **M141 & M146 (Packs 31 & 36, 8/8 PHYSICAL_COTS)**: Bridged-T absorptive notch maintains |S11| <= 1.12e-8 and -76.5 dB notch depth under 0.15 Ohm toroid DCR with quadratic |S11|^2 = O(delta^2) tolerance scaling; lumped-Pi Wilkinson maintains 81.47 dB isolation under 0.15 Ohm DCR (89.34 dB ideal; 92.06 dB on sqrt(2)-free 4:1 splitter).
  - **M143, M144, M145, M148, M149, M150, M151, M152 (Packs 33-35, 38-42)**: Boucherot LCL/LCC EV wireless CC/CV tanks exhibit 0.31%-1.10% median Precision-COTS drift; 4-cell wrap-around ring deadbeat balancer suppresses +/-5% checkerboard capacitance mismatch quadratically to 0.200% residual free energy in 1 cycle; R_horiz = R + R_sw/2 absorbs 200-Ohm CMOS switches to 0.46% Precision-COTS drift while 4-MSB thermometer coding rescues 8-bit +1% MSB DNL from -1.269 LSB to -0.154 LSB; tri-state Boost eliminates RHP-zero step-up dip (0.00 mV vs -2.380 V sag) up to 95% of D_free reserve; and 180-deg midpoint busbar transposition cuts 1 kHz proximity copper loss by 73.3% (84.34 W down to 22.50 W).

## 3. Pack-by-Pack Scrutiny Classification Summary (All 42 Packs)

| **Pack** | **Total** | **PHYSICAL_COTS** | **HYBRID_ANALOG** | **BEHAVIORAL_EMULATION** |
| :-: | :-: | :-: | :-: | :-: |
| pack_01 | 7 | 7 | 0 | 0 |
| pack_02 | 7 | 4 | 0 | 3 |
| pack_03 | 7 | 3 | 0 | 4 |
| pack_04 | 7 | 1 | 1 | 5 |
| pack_05 | 7 | 4 | 0 | 3 |
| pack_06 | 6 | 3 | 0 | 3 |
| pack_07 | 6 | 4 | 0 | 2 |
| pack_08 | 6 | 5 | 0 | 1 |
| pack_09 | 6 | 3 | 1 | 2 |
| pack_10 | 7 | 5 | 2 | 0 |
| pack_11 | 5 | 4 | 0 | 1 |
| pack_12 | 5 | 3 | 0 | 2 |
| pack_13 | 6 | 5 | 0 | 1 |
| pack_14 | 6 | 2 | 2 | 2 |
| pack_15 | 4 | 3 | 0 | 1 |
| pack_16 | 4 | 0 | 0 | 4 |
| pack_17 | 4 | 3 | 0 | 1 |
| pack_18 | 6 | 4 | 1 | 1 |
| pack_19 | 3 | 2 | 1 | 0 |
| pack_20 | 3 | 1 | 2 | 0 |
| pack_21_m133_dissipative_zeno_bic_ngd | 6 | 4 | 0 | 2 |
| pack_22_m134_emergent_energy_dichotomy | 6 | 1 | 0 | 5 |
| pack_23_m135_aperture_current_inversion | 6 | 0 | 0 | 6 |
| pack_24_m109_m120_quantum_symplectic_braiding | 12 | 1 | 7 | 4 |
| pack_25_m121_m132_industrial_magnetics | 12 | 2 | 0 | 10 |
| pack_26_m136_charge_sharing_braid_hankel | 6 | 6 | 0 | 0 |
| pack_27_m137_flux_sharing_braid_hankel_smes | 4 | 4 | 0 | 0 |
| pack_28_m138_polarity_inverting_signed_braid | 4 | 4 | 0 | 0 |
| pack_29_m139_projective_mobius_cross_ratio | 4 | 4 | 0 | 0 |
| pack_30_m140_inductorless_rc_overshoot_dichotomy | 4 | 4 | 0 | 0 |
| pack_31_m141_absorptive_reflectionless_notch | 4 | 4 | 0 | 0 |
| pack_32_m142_dickson_cockcroft_hierarchy | 4 | 4 | 0 | 0 |
| pack_33_m143_boucherot_lcc_cc_cv | 4 | 4 | 0 | 0 |
| pack_34_m144_polyphase_rc_image_rejection | 4 | 4 | 0 | 0 |
| pack_35_m145_four_cell_ring_deadbeat | 4 | 4 | 0 | 0 |
| pack_36_m146_wilkinson_selective_dissipation | 4 | 4 | 0 | 0 |
| pack_37_m147_miller_gic_gbw_compensation | 4 | 0 | 4 | 0 |
| pack_38_m148_r2r_switch_matching_dnl | 4 | 4 | 0 | 0 |
| pack_39_m149_boost_rhpz_tristate_cure | 4 | 4 | 0 | 0 |
| pack_40_m150_kinetic_proofreading_circuit | 4 | 3 | 1 | 0 |
| pack_41_m151_parallel_busbar_current_reversal | 4 | 4 | 0 | 0 |
| pack_42_m152_wave11_end_to_end_synthesis | 4 | 4 | 0 | 0 |

## 4. Complete 224-Netlist Direct .cir Audit Ledger

| **#** | **Pack** | **Netlist File** | **Scrutiny Class** | **Netlist Header** |
| :-: | :-: | :-: | :-: | :-: |
| 1 | pack_01 | m04_tellegen_orthogonality.cir | PHYSICAL_COTS | M04: Tellegen Orthogonality (4-node, 6-branch K4 RLC/Source Network) |
| 2 | pack_01 | m05_passive_lyapunov_decay.cir | PHYSICAL_COTS | M05: Passive Lyapunov Energy Decay in Unforced Multi-Branch RLC Network |
| 3 | pack_01 | m06_two_cap_ideal_singularity.cir | PHYSICAL_COTS | M06: Ideal Two-Capacitor Direct Short Singularity (R=0, L=0) |
| 4 | pack_01 | m06_two_cap_paradox_rlc.cir | PHYSICAL_COTS | M06: Physical Two-Capacitor Paradox Equalization (RLC) |
| 5 | pack_01 | m06_two_cap_superconducting_lc.cir | PHYSICAL_COTS | M06: Superconducting Lossless Two-Capacitor LC Oscillation (200 cycles) |
| 6 | pack_01 | m07_lc_tank_trap_vs_gear_drift.cir | PHYSICAL_COTS | M07: Lossless LC Tank Numerical Energy Drift (Trap vs Gear, 2000 cycles, coarse step) |
| 7 | pack_01 | m07_rc_step_conservation.cir | PHYSICAL_COTS | M07: RC Step Charging Energy Conservation |
| 8 | pack_02 | m08_shockley_diode_passivity.cir | PHYSICAL_COTS | Module M08: Shockley Diode Strict Passivity & Zero-Bias Equilibrium |
| 9 | pack_02 | m09_nonlinear_ferroelectric_bregman.cir | BEHAVIORAL_EMULATION | Module M09: Nonlinear Ferroelectric Cubic Capacitor Bregman Dissipation Gap |
| 10 | pack_02 | m09_nonlinear_lc_trap_vs_gear_drift.cir | PHYSICAL_COTS | Module M09: Lossless Nonlinear LC Tank - SPICE Trap vs Gear Energy Drift (500 cycles) |
| 11 | pack_02 | m11_saturating_inductor_flux.cir | BEHAVIORAL_EMULATION | Module M11: Saturating Nonlinear Inductor Flux & Magnetic Energy Accounting |
| 12 | pack_02 | m12_two_inductor_flux_paradox.cir | PHYSICAL_COTS | Module M12: Dual Two-Inductor Flux-Sharing Paradox |
| 13 | pack_02 | m14_coupled_transformer_reciprocity.cir | PHYSICAL_COTS | Module M14: Coupled 2-Winding Transformer Reciprocity, Passivity & Power Conservation |
| 14 | pack_02 | m15_hysteresis_bh_loop_loss.cir | BEHAVIORAL_EMULATION | Module M15: Hysteretic Saturating Magnetic Core B-H Loop Dissipation |
| 15 | pack_03 | m17_telegrapher_coax_delay.cir | PHYSICAL_COTS | M17: Telegrapher Coaxial Transmission Line Delay & Matched Load |
| 16 | pack_03 | m18_bertotti_core_loss.cir | PHYSICAL_COTS | M18: 3-Channel Bertotti Core Loss Model (Hysteresis + Eddy-Current + Excess) |
| 17 | pack_03 | m19_ekv_mosfet_passivity.cir | PHYSICAL_COTS | M19: SPICE NMOS (LEVEL=1) 3-Terminal Power Balance & Passivity Sweep |
| 18 | pack_03 | m19_strukov_memristor_pinched.cir | BEHAVIORAL_EMULATION | M19: Behavioral Chua-Strukov Memristor Pinched Hysteresis Loop |
| 19 | pack_03 | m21_electrothermal_ntc_selfheat.cir | BEHAVIORAL_EMULATION | M21: Coupled Electro-Thermal NTC Self-Heating Network |
| 20 | pack_03 | m22_yee_2d_lc_mesh_wave.cir | BEHAVIORAL_EMULATION | M22: 2D 4x4 LC Maxwell-Yee Lumped Lattice with Absorbing Boundary Resistors |
| 21 | pack_03 | m23_gouy_stodola_exergy_decay.cir | BEHAVIORAL_EMULATION | M23: Gouy-Stodola Exergy Destruction in Coupled Electro-Thermal Network |
| 22 | pack_04 | m24_dc_squid_interference.cir | BEHAVIORAL_EMULATION | M24: 2-Junction DC-SQUID Quantum Interference Netlist |
| 23 | pack_04 | m24_rcsj_josephson_junction.cir | BEHAVIORAL_EMULATION | M24: Behavioral RCSJ Josephson Junction (Subcritical vs Supercritical Bias) |
| 24 | pack_04 | m25_mems_pull_in_g0_over_3.cir | BEHAVIORAL_EMULATION | M25: Coupled Electromechanical Parallel-Plate MEMS Pull-In (x_PI = g0/3) |
| 25 | pack_04 | m27_jacobi_max_power_reciprocity.cir | PHYSICAL_COTS | M27: Jacobi Maximum Power Transfer & Rayleigh-Carson 2-Port Reciprocity |
| 26 | pack_04 | m29_seebeck_peltier_kelvin_onsager.cir | BEHAVIORAL_EMULATION | M29: Coupled Thermoelectric Cooler - Kelvin-Onsager Relation & Clausius Entropy |
| 27 | pack_04 | m32_battery_edlc_equalization.cir | BEHAVIORAL_EMULATION | M32: Two Randles / Butler-Volmer Battery Cells Equalizing (4.2V and 3.6V) |
| 28 | pack_04 | m33_chiral_hall_circulator.cir | HYBRID_ANALOG | M33: 3-Port Skew-Symmetric Chiral Hall Gyrator Circulator |
| 29 | pack_05 | m37_foster_reactance_slope.cir | PHYSICAL_COTS | M37: Foster Reactance Slope Theorem (2-Section Lossless LC Foster-I Network) |
| 30 | pack_05 | m39_johnson_nyquist_noise.cir | PHYSICAL_COTS | M39: Johnson-Nyquist Thermal Noise & Equipartition Theorem |
| 31 | pack_05 | m40_kron_reduction_triangle.cir | PHYSICAL_COTS | M40: Kron Reduction (Schur Complement Y-Delta Equivalence) & Effective Resistance Triangle |
| 32 | pack_05 | m42_helmholtz_memcapacitor_passive.cir | BEHAVIORAL_EMULATION | M42: Contrast Netlist - Helmholtz-Integrable Passive Memcapacitor |
| 33 | pack_05 | m42_naive_memcapacitor_perpetual_motion.cir | BEHAVIORAL_EMULATION | M42: Flagship SPICE Counterexample - Naive Memcapacitor Perpetual Motion |
| 34 | pack_05 | m43_heaviside_distortionless_line.cir | PHYSICAL_COTS | M43: Heaviside Distortionless Transmission Line (10-section RLGC ladder) |
| 35 | pack_05 | m44_clarke_park_3phase_power.cir | BEHAVIORAL_EMULATION | M44: Clarke-Park Balanced 3-Phase Instantaneous Power Theorem |
| 36 | pack_06 | m49_deadbeat_2step_precharger.cir | BEHAVIORAL_EMULATION | M49: 2-Step Deadbeat Hot-Plug RC Precharger vs Direct 1-Step Precharge |
| 37 | pack_06 | m50_zcs_shuttle_battery_equalizer.cir | PHYSICAL_COTS | M50: Switched-Inductor ZCS Battery Shuttle Equalizer vs Resistive Bleed Equalization |
| 38 | pack_06 | m51_zero_backfeed_harvester_bridge.cir | BEHAVIORAL_EMULATION | M51: Active Zero-Backfeed Cross-Coupled MOSFET Harvester Bridge Rectifier |
| 39 | pack_06 | m52_foldback_efuse_thermal.cir | BEHAVIORAL_EMULATION | M52: Autonomous Thermal-Foldback MOSFET eFuse |
| 40 | pack_06 | m53_woodbury_fault_tomography.cir | PHYSICAL_COTS | M53: Rank-1 Woodbury Fault Tomography on a 5-Node Resistive Ladder |
| 41 | pack_06 | m54_3winding_zero_ripple_choke.cir | PHYSICAL_COTS | M54: Coupled 3-Winding Zero-Ripple Magnetic Choke vs Uncoupled Inductor |
| 42 | pack_07 | m55_modal_emi_neutralizer.cir | PHYSICAL_COTS | M55: Modal EMI Neutralizer (Asymmetric Parasitic Capacitance Trimming) |
| 43 | pack_07 | m56_zobel_cpl_bus_stabilizer.cir | BEHAVIORAL_EMULATION | M56: Zobel CPL DC Bus Stabilizer |
| 44 | pack_07 | m57_fibonacci_charge_pump.cir | PHYSICAL_COTS | M57: Switched-Capacitor 2x (Fibonacci F3/F2) Charge Pump |
| 45 | pack_07 | m58_star_full_duplex_hybrid.cir | PHYSICAL_COTS | M58: Magnet-Free Skewed Electrical Balance Duplexer (Star/Wheatstone Hybrid) |
| 46 | pack_07 | m59_palindromic_chopper_cds.cir | BEHAVIORAL_EMULATION | M59: Palindromic [+1, -2, +1] Chopper CDS Readout |
| 47 | pack_07 | m60_gan_zvs_deadtime.cir | PHYSICAL_COTS | M60: Half-Bridge GaN ZVS Dead-Time Transition |
| 48 | pack_08 | m62_npath_cmos_circulator.cir | PHYSICAL_COTS | M62: 4-Path Quadrature Switched-Capacitor N-Path CMOS Circulator |
| 49 | pack_08 | m65_tapered_lc_tsunami_boost.cir | PHYSICAL_COTS | M65: Unswitched Grounded Tapered 4-Stage LC Ladder ("LC Tsunami" Voltage Boost) |
| 50 | pack_08 | m66_pt_symmetric_wireless_power.cir | BEHAVIORAL_EMULATION | M66: PT-Symmetric Wireless Power Transfer (Coupled Resonators) |
| 51 | pack_08 | m67_linvill_nonfoster_nic.cir | PHYSICAL_COTS | M67: Cross-Coupled Linvill Non-Foster Negative Impedance Converter (NIC) |
| 52 | pack_08 | m68_crlh_pendry_superlens.cir | PHYSICAL_COTS | M68: Cascaded Balanced CRLH Pendry Superlens Transmission Line |
| 53 | pack_08 | m70_circuit_antilaser_cpa.cir | PHYSICAL_COTS | M70: 2-Port Circuit Anti-Laser / Coherent Perfect Absorber (CPA) |
| 54 | pack_09 | m74_topolectric_ssh_zero_mode.cir | PHYSICAL_COTS | M74: 10-Cell Dimerized LC Su-Schrieffer-Heeger (SSH) Topolectric Chain |
| 55 | pack_09 | m78_4d_tesseract_hypercube.cir | PHYSICAL_COTS | M78: 16-Node (Z_2)^4 4D Tesseract Hypercube Resistor & LC Network |
| 56 | pack_09 | m80_kramers_spinor_waveguide.cir | HYBRID_ANALOG | M80: 2-Channel Synthetic Kramers (Theta_F^2 = -I_4) Gyrator-Coupled Lossless Waveguide |
| 57 | pack_09 | m83_fitzhugh_nagumo_axon_soliton.cir | BEHAVIORAL_EMULATION | M83: 8-Node Active FitzHugh-Nagumo Axon Transmission Line |
| 58 | pack_09 | m85_faraday_corotation_homopolar.cir | BEHAVIORAL_EMULATION | M85: Coupled Electromechanical Faraday Corotation Homopolar Generator |
| 59 | pack_09 | m90_piezo_energy_harvester.cir | PHYSICAL_COTS | M90: Coupled Piezoelectric BVD Transducer + Full-Wave 1N4148 Diode Bridge Harvester |
| 60 | pack_10 | m101_bruton_fdnr_nullor.cir | HYBRID_ANALOG | Module M101: Active Inductorless Bruton FDNR (Antoniou GIC Nullor Model) |
| 61 | pack_10 | m103_sierpinski_fractal_rg.cir | PHYSICAL_COTS | Module M103: Sierpinski Gasket Fractal Decimation Renormalization Group (RG) |
| 62 | pack_10 | m104_bott_duffin_transformerless.cir | PHYSICAL_COTS | Module M104: Transformerless Bott-Duffin Synthesis of Biquadratic PR Impedance |
| 63 | pack_10 | m106_kagome_flatband_caging.cir | HYBRID_ANALOG | Module M106: Aharonov-Bohm / pi-Flux Diamond LC Rhombic Flatband Cage |
| 64 | pack_10 | m97_electrical_braess_paradox.cir | PHYSICAL_COTS | Module M97: Electrical Braess's Paradox in a Nonlinear Wheatstone Bridge |
| 65 | pack_10 | m98_foster_resistance_sum_rule.cir | PHYSICAL_COTS | Module M98: Foster's First Theorem (Topological Effective Resistance Sum Rule) |
| 66 | pack_10 | s27_piezo_bvd_quartz_resonator.cir | PHYSICAL_COTS | Simulator Track S27: Butterworth-Van Dyke (BVD) Quartz Crystal Resonator |
| 67 | pack_11 | m10_nonlinear_multinode_shockley.cir | PHYSICAL_COTS | M10: 3-Node Nonlinear RC + 1N4148 Shockley Diode Bridge Network |
| 68 | pack_11 | m13_dual_nonlinear_rlc_diode.cir | PHYSICAL_COTS | M13: Unified Dual-Nonlinear RLC + 1N4148 Diode Network |
| 69 | pack_11 | m20_grand_electrodynamic_decay.cir | PHYSICAL_COTS | M20: Grand Electrodynamic Decay (Passive Multi-Loop RLC + Coupled Transformer + Diode) |
| 70 | pack_11 | m26_coupled_electromechanical_thermal.cir | BEHAVIORAL_EMULATION | M26: Coupled Voice-Coil Electromechanical + Electro-Thermal RC Network |
| 71 | pack_11 | m28_third_law_thermal_fourier_arrow.cir | PHYSICAL_COTS | M28: Third-Law Positivity & Thermal Fourier Arrow of Time (3-Node Thermal RC) |
| 72 | pack_12 | m30_3d_yee_cube_cohomology.cir | BEHAVIORAL_EMULATION | M30: 2x2x2 3D LC Yee Cell Lattice & Discrete Cohomology (d^2 = 0, Poynting Balance) |
| 73 | pack_12 | m31_coenergy_50_50_varactor.cir | BEHAVIORAL_EMULATION | M31: Electromechanical Co-Energy 50%/50% Partition (Voltage-Driven Linear-Gap Actuator / V |
| 74 | pack_12 | m34_incremental_l2_contraction.cir | PHYSICAL_COTS | M34: Incremental L2 Trajectory Contraction in Forced Nonlinear RC + 1N4148 Diode Circuits |
| 75 | pack_12 | m35_quarter_wave_impedance_inverter.cir | PHYSICAL_COTS | M35: Quarter-Wave Impedance Inverter & Fresnel Reflection (Lumped 50-Ohm Line at 10 MHz) |
| 76 | pack_12 | m36_forced_exergy_barbalat.cir | PHYSICAL_COTS | M36: Forced Gouy-Stodola Exergy Balance & Barbalat Dissipation Exhaustion |
| 77 | pack_13 | m38_manley_rowe_param_upconverter.cir | PHYSICAL_COTS | M38: Manley-Rowe Parametric Upconverter (Lossless Nonlinear Varactor Diode) |
| 78 | pack_13 | m41_photovoltaic_mppt_uniqueness.cir | PHYSICAL_COTS | M41: Photovoltaic Single-Diode Cell MPPT Uniqueness & Dark Zero-Harvesting |
| 79 | pack_13 | m45_adiabatic_n_step_staircase.cir | PHYSICAL_COTS | M45: Adiabatic N-Step Staircase Charging (1-Step vs 4-Step Uniform vs 4-Step Non-Uniform) |
| 80 | pack_13 | m46_abcd_symplectic_bragg_stopband.cir | PHYSICAL_COTS | M46: Symplectic ABCD Reciprocity & 4-Cell Periodic LC Bragg Stopband |
| 81 | pack_13 | m47_waveguide_dispersion_meissner.cir | PHYSICAL_COTS | M47: Waveguide Dispersion & London-Meissner Evanescent Decay |
| 82 | pack_13 | m48_omni_physical_master_balance.cir | BEHAVIORAL_EMULATION | M48: Omni-Physical Master Balance (Coupled Electro-Thermal Multi-Domain Network) |
| 83 | pack_14 | m61_pisi_direct_antenna_modulation.cir | PHYSICAL_COTS | M61: Polarity-Inverting Switched-Inductor (PISI) Direct Antenna Modulation vs. LTI AM |
| 84 | pack_14 | m63_nighttime_radiative_cold_sky_teg.cir | BEHAVIORAL_EMULATION | M63: Nighttime Radiative Cold-Sky Thermoelectric Generator (TEG) |
| 85 | pack_14 | m64_cold_damping_subambient_noise.cir | HYBRID_ANALOG | M64: Active Capacitive-Feedback Cold-Damped Resonator (Sub-Ambient Noise Temperature) |
| 86 | pack_14 | m69_passive_walsh_hadamard_correlator.cir | PHYSICAL_COTS | M69: Zero-Quiescent-Power Passive Switched-Capacitor 4-Chip Walsh-Hadamard Correlator |
| 87 | pack_14 | m71_piezo_shunt_negative_mass_cloak.cir | HYBRID_ANALOG | M71: Resonant RL-Shunted Piezoelectric Negative-Mass Acoustic/Vibration Cloak |
| 88 | pack_14 | m72_analog_ising_maxcut_machine.cir | BEHAVIORAL_EMULATION | M72: 4-Spin Bistable Analog Ising Max-Cut Machine (4-Cycle Ring C4, Max-Cut = 4/4) |
| 89 | pack_15 | m73_electrodynamic_space_tether.cir | PHYSICAL_COTS | M73: Orbital Electrodynamic Space Tether (Harvester vs. Lorentz Reboost Modes) |
| 90 | pack_15 | m75_discrete_time_crystal_2t_subharmonic.cir | PHYSICAL_COTS | M75: Discrete Time Crystal / Parametrically Pumped 2T Subharmonic Oscillator |
| 91 | pack_15 | m76_parametric_squeezing_dce_line.cir | BEHAVIORAL_EMULATION | M76: Degenerate Parametric Amplifier & Quadrature Squeezing (DCE Line) |
| 92 | pack_15 | m77_ballistic_lc_fredkin_reversible.cir | PHYSICAL_COTS | M77: Ballistic LC Fredkin Controlled-Swap Reversible Gate |
| 93 | pack_16 | m79_biharmonic_superconducting_diode.cir | BEHAVIORAL_EMULATION | M79: Biharmonic Superconducting Diode Effect (Non-Reciprocal Josephson Junction) |
| 94 | pack_16 | m81_nonabelian_wilczek_zee_tripod.cir | BEHAVIORAL_EMULATION | M81: Non-Abelian Wilczek-Zee Geometric Holonomy in a Degenerate 3-Resonator Tripod |
| 95 | pack_16 | m82_spacetime_fresnel_drag_echo.cir | BEHAVIORAL_EMULATION | M82: Spacetime Fresnel Drag & Time-Reversal Echo at a Temporal Impedance Boundary |
| 96 | pack_16 | m84_grand_unified_28domain_network.cir | BEHAVIORAL_EMULATION | M84: Grand Unified Multi-Domain Network (RLC + Nonlinear Diode + Transformer + Electro-The |
| 97 | pack_17 | m86_hygroelectric_airgen_proton_gradient.cir | PHYSICAL_COTS | M86: Hygroelectric Air-Gen Proton-Gradient Membrane Equivalent Circuit |
| 98 | pack_17 | m87_faraday_homopolar_3case_paradox.cir | BEHAVIORAL_EMULATION | M87: Faraday Homopolar Generator 3-Case Paradox Verification |
| 99 | pack_17 | m88_brillouin_thermal_diode_mim_rectenna.cir | PHYSICAL_COTS | M88: Brillouin Thermal Diode & Two-Temperature MIM/Schottky Rectenna |
| 100 | pack_17 | m89_bennet_parametric_varicap_doubler.cir | PHYSICAL_COTS | M89: Bennet Parametric Variable-Capacitance Electrostatic Doubler |
| 101 | pack_18 | m91_sshi_piezo_power_multiplier.cir | PHYSICAL_COTS | M91: Parallel-SSHI Piezoelectric Harvester vs Standard Full-Bridge Rectifier |
| 102 | pack_18 | m92_overcoupled_reactive_efficiency_trap.cir | PHYSICAL_COTS | M92: Overcoupled Reactive Efficiency Trap (Breaking the 50% Jacobi Myth) |
| 103 | pack_18 | m93_multijunction_spectral_splitting.cir | HYBRID_ANALOG | M93: Multi-Junction Spectral Splitting (2-Junction Tandem vs 1-Junction PV) |
| 104 | pack_18 | m94_teng_displacement_vq_cycle.cir | BEHAVIORAL_EMULATION | M94: Triboelectric Nanogenerator (TENG) V-Q Maximized Switching Cycle |
| 105 | pack_18 | m95_osmotic_red_capmix_blue_energy.cir | PHYSICAL_COTS | M95: Osmotic Reverse Electrodialysis (RED) / CapMix Blue Energy Harvester |
| 106 | pack_18 | m96_14realm_perpetual_motion_dichotomy.cir | PHYSICAL_COTS | M96: 14-Realm Perpetual Motion Dichotomy (First & Second Law Conservation Audit) |
| 107 | pack_19 | m100_calderon_dtn_electrical_cloak.cir | PHYSICAL_COTS | M100: Calderon DtN Electrical Cloak on 2D Resistive Boundary-Measurement Grid |
| 108 | pack_19 | m102_nonhermitian_skin_funnel.cir | HYBRID_ANALOG | M102: Non-Hermitian Skin Effect (NHSE) 6-Node Asymmetric 1D Funnel |
| 109 | pack_19 | m99_self_dual_constant_resistance_bridge.cir | PHYSICAL_COTS | M99: Self-Dual Planar RLC Constant-Resistance Bridge |
| 110 | pack_20 | m105_hodge_harmonic_hole_mode.cir | PHYSICAL_COTS | Module M105: Discrete Hodge Harmonic Mode on a 2D Simplicial Annulus (b_1 = 1) |
| 111 | pack_20 | m107_signed_negative_resistance_stability.cir | HYBRID_ANALOG | Module M107: Signed Negative-Resistance Stability & Sherman-Morrison Amplification |
| 112 | pack_20 | m108_frontier_topology_master_synthesis.cir | HYBRID_ANALOG | Module M108: Frontier Topology Master Synthesis (M99 + M98 + M101 Cascade) |
| 113 | pack_21_m133_dissipative_zeno_bic_ngd | b133_01_single_resonator_decay_vs_linear_bic.cir | PHYSICAL_COTS | B133_01: Single-Resonator Mandatory Decay No-Go vs Symmetric 1:1 50-Ohm BIC |
| 114 | pack_21_m133_dissipative_zeno_bic_ngd | b133_02_nonlinear_1n4148_diode_9to1_bic_trapping.cir | PHYSICAL_COTS | B133_02: Nonlinear 1N4148 Shockley Diode + Resistor Load-Cloaked 9:1 Asymmetric BIC |
| 115 | pack_21_m133_dissipative_zeno_bic_ngd | b133_03_ohmic_zeno_inverse_dissipation_sweep.cir | PHYSICAL_COTS | B133_03: Ohmic Zeno Inverse-Dissipation Survival Paradox on 20%-Detuned LC Pair |
| 116 | pack_21_m133_dissipative_zeno_bic_ngd | b133_04_fano_eit_50ohm_nanovna_q_divergence.cir | PHYSICAL_COTS | B133_04: 50-Ohm 2-Port NanoVNA Quasi-BIC Fano-EIT Transparency & Inverse-Square Q Divergen |
| 117 | pack_21_m133_dissipative_zeno_bic_ngd | b133_05_passive_rc_ngd_attenuation_nogo.cir | BEHAVIORAL_EMULATION | B133_05: Passive RC Lead-Lag Negative Group Delay & Mandatory 1/6 Attenuation No-Go |
| 118 | pack_21_m133_dissipative_zeno_bic_ngd | b133_06_active_tl072_unity_gain_ngd_time_advance.cir | BEHAVIORAL_EMULATION | B133_06: 2-Stage TL072 Dual Op-Amp Unity-Gain Negative Group Delay (-200 us Time-Advance!) |
| 119 | pack_22_m134_emergent_energy_dichotomy | b134_01_reciprocal_vs_odd_curl_closed_cycle.cir | BEHAVIORAL_EMULATION | B134_01: Emergent Force-Curl Closed-Cycle Work Dichotomy (Theorems E.1-E.4) |
| 120 | pack_22_m134_emergent_energy_dichotomy | b134_02_switched_reluctance_parametric_flux_gain.cir | BEHAVIORAL_EMULATION | B134_02: Switched-Reluctance Parametric Flux Gain & Mechanical Shaft Ledger (Theorem E.5) |
| 121 | pack_22_m134_emergent_energy_dichotomy | b134_03_single_bath_vs_radiative_three_state_diode.cir | BEHAVIORAL_EMULATION | B134_03: Microscopic 3-State Asymmetric Diode Ring (Single Bath vs Non-Equilibrium Sky/Noi |
| 122 | pack_22_m134_emergent_energy_dichotomy | b134_04_endothermic_over100pct_enthalpy_diurnal_cell.cir | BEHAVIORAL_EMULATION | B134_04: Endothermic Positive-Entropy Cell (>100% Isothermal Enthalpy + Diurnal Cycle, The |
| 123 | pack_22_m134_emergent_energy_dichotomy | b134_05_flyback_10x_watt_compression_and_va_illusion.cir | PHYSICAL_COTS | B134_05: Flyback Watt Compression & Resonant LC Reactive VA Illusion (Theorem E.10) |
| 124 | pack_22_m134_emergent_energy_dichotomy | b134_06_casimir_and_szilard_reset_erasure_ledger.cir | BEHAVIORAL_EMULATION | B134_06: Casimir One-Shot Extraction vs Plasma Reset & Szilard-Landauer Information Ledger |
| 125 | pack_23_m135_aperture_current_inversion | b135_01_aperture_sweep_polarity_inversion_and_stall.cir | BEHAVIORAL_EMULATION | B135_01: Uniform-Aperture DC Current Polarity Inversion & Stall at lam=2 (Theorems N.1, N. |
| 126 | pack_23_m135_aperture_current_inversion | b135_02_hidden_phonon_photon_vortex_at_zero_terminal_stall.cir | BEHAVIORAL_EMULATION | B135_02: Hidden Counter-Flowing Phonon-Photon Vortex at Exact Zero-Current Stall lam* = 2. |
| 127 | pack_23_m135_aperture_current_inversion | b135_03_achromatic_selectivity_broken_equilibrium_nogo.cir | BEHAVIORAL_EMULATION | B135_03: Achromatic Selectivity Emergent Zero Current Despite 2:1 Temperature Disequilibri |
| 128 | pack_23_m135_aperture_current_inversion | b135_04_pairwise_degeneracy_no_reversal_control.cir | BEHAVIORAL_EMULATION | B135_04: Pairwise Two-Level Degeneracy Forbids Uniform-Aperture Current Reversal (Theorem |
| 129 | pack_23_m135_aperture_current_inversion | b135_05_pure_quadratic_lambda_squared_on_linear_null_line.cir | BEHAVIORAL_EMULATION | B135_05: Purely Quadratic lam^2 DC Rectification on First-Order Linear-Response Null Line |
| 130 | pack_23_m135_aperture_current_inversion | b135_06_dual_positive_to_negative_polarity_inversion.cir | BEHAVIORAL_EMULATION | B135_06: Dual Positive-to-Negative (+ -> -) Uniform-Aperture Polarity Inversion at lam*=0. |
| 131 | pack_24_m109_m120_quantum_symplectic_braiding | b109_fluxonium_array_kerr_dilution.cir | BEHAVIORAL_EMULATION | B109: Fluxonium N-Junction Superinductor Array 1/N^2 Kerr Dilution & Z_char > R_Q (Module |
| 132 | pack_24_m109_m120_quantum_symplectic_braiding | b110_zero_pi_four_node_mode_decoupling.cir | HYBRID_ANALOG | B110: Symmetric 4-Node 0-Pi Superconducting Ring Normal-Mode Orthogonal Decoupling (Module |
| 133 | pack_24_m109_m120_quantum_symplectic_braiding | b111_cooper_pair_rhombus_kite_screening.cir | BEHAVIORAL_EMULATION | B111: Cooper-Pair Rhombus & Inductive KITE Half-Flux First-Harmonic Cancellation (Module 1 |
| 134 | pack_24_m109_m120_quantum_symplectic_braiding | b112_gkp_gyrator_toric_commutativity.cir | BEHAVIORAL_EMULATION | B112: Lossless Tellegen Gyrator Cyclotron Splitting & Kitaev Toric 4-Plaquette Syndrome Co |
| 135 | pack_24_m109_m120_quantum_symplectic_braiding | b113_spanning_tree_cutset_capacitance_posdef.cir | BEHAVIORAL_EMULATION | B113: Spanning-Tree Cutset Capacitance Matrix SPD & Irrotational Flux-Drive Gauge (Module |
| 136 | pack_24_m109_m120_quantum_symplectic_braiding | b114_sp2n_bogoliubov_jtwpa_caves_gain.cir | HYBRID_ANALOG | B114: Symplectic Sp(2N) / SU(1,1) 2-Mode Bogoliubov JTWPA & Caves Noise Floor Identity (Mo |
| 137 | pack_24_m109_m120_quantum_symplectic_braiding | b115_bbq_epr_intrinsic_purcell_notch.cir | PHYSICAL_COTS | B115: Multi-Port Foster Pole-Residue EPR Sum Rule & Intrinsic LC Purcell Notch Filter (Mod |
| 138 | pack_24_m109_m120_quantum_symplectic_braiding | b116_sliwa_abdo_three_port_circulator.cir | HYBRID_ANALOG | B116: Sliwa/Abdo Non-Reciprocal 3-Port Cayley Gyrator Circulator vs Reciprocal Obstacle (M |
| 139 | pack_24_m109_m120_quantum_symplectic_braiding | b117_majorana_y_junction_ivanov_braid.cir | HYBRID_ANALOG | B117: Majorana Y-Junction Analog Quadrature State-Variable Ivanov Braid Circuit (Module 11 |
| 140 | pack_24_m109_m120_quantum_symplectic_braiding | b118_quaternion_q8_dirac_4pi_belt_switchboard.cir | HYBRID_ANALOG | B118: Quaternion Q8 & Dirac 4-Pi Belt-Trick 4-Rail Spinor Switchboard Circuit (Module 118) |
| 141 | pack_24_m109_m120_quantum_symplectic_braiding | b119_fibonacci_golden_ratio_braid_gate.cir | HYBRID_ANALOG | B119: Fibonacci Golden-Ratio F-Matrix Involutory Reflection & Non-Abelian Braid Gate (Modu |
| 142 | pack_24_m109_m120_quantum_symplectic_braiding | b120_purcell_circulator_jtwpa_readout_chain.cir | HYBRID_ANALOG | B120: Cascaded Purcell Notch + Cayley Circulator + JTWPA Readout Chain & Fibonacci Ladder |
| 143 | pack_25_m121_m132_industrial_magnetics | b121_inductrack_halbach_speed_ld_growth.cir | BEHAVIORAL_EMULATION | B121: Passive Halbach Inductrack Speed-Growing L/D & High-Speed Drag Reduction (Module 121 |
| 144 | pack_25_m121_m132_industrial_magnetics | b122_mallinson_halbach_fourfold_flux_concentration.cir | BEHAVIORAL_EMULATION | B122: Mallinson-Halbach 4x One-Sided Flux Concentration & Switchable PM Clamp (Module 122) |
| 145 | pack_25_m121_m132_industrial_magnetics | b123_inverse_coupled_vrm_ninefold_fom.cir | BEHAVIORAL_EMULATION | B123: 2-Phase Interleaved Inverse-Coupled VRM 9.000x Ripple/Transient FOM (Module 123) |
| 146 | pack_25_m121_m132_industrial_magnetics | b124_cuk_three_winding_dual_zero_ripple.cir | PHYSICAL_COTS | B124: Slobodan Cuk 3-Winding Coupled Inductor Simultaneous Dual-Zero Ripple (Module 124) |
| 147 | pack_25_m121_m132_industrial_magnetics | b125_psps_interleaving_eddy_loss_collapse.cir | BEHAVIORAL_EMULATION | B125: High-Frequency Dowell MMF Ladder & P-S-P-S Interleaving Proximity-Loss Collapse (Mod |
| 148 | pack_25_m121_m132_industrial_magnetics | b126_coaxial_magnetic_gear_cvt_power_split.cir | BEHAVIORAL_EMULATION | B126: Contactless Flux-Modulated Coaxial Magnetic Gear CVT & Overload Slip-Clutch (Module |
| 149 | pack_25_m121_m132_industrial_magnetics | b127_reverse_pm_prebiased_fourfold_energy_inductor.cir | BEHAVIORAL_EMULATION | B127: Reverse-PM Pre-Biased Saturating Core Inductor — 2x Current & 4x Stored Energy (Modu |
| 150 | pack_25_m121_m132_industrial_magnetics | b128_gomory_bilayer_dc_magnetic_cloak.cir | PHYSICAL_COTS | B128: Gomory Superconductor-Ferromagnet Bilayer Exact DC Magnetic Cloak (Module 128) |
| 151 | pack_25_m121_m132_industrial_magnetics | b129_ferrite_free_isolator_and_spinning_hall.cir | BEHAVIORAL_EMULATION | B129: Ferrite-Free Magnetic Gyrator-Transformer Isolator & 4-Phase Spinning-Current Hall B |
| 152 | pack_25_m121_m132_industrial_magnetics | b130_saf_zero_hall_skyrmion_and_wiegand_pulse.cir | BEHAVIORAL_EMULATION | B130: SAF Bilayer Zero-Hall-Angle Skyrmion Thiele Solver & Speed-Independent Wiegand Pulse |
| 153 | pack_25_m121_m132_industrial_magnetics | b131_epm_zero_standby_clamp_and_amr_cop.cir | BEHAVIORAL_EMULATION | B131: Dual-Coercivity Electro-Permanent Magnet (EPM) Zero-Standby Clamp & AMR Carnot COP ( |
| 154 | pack_25_m121_m132_industrial_magnetics | b132_twelve_realm_industrial_magnetics_master.cir | BEHAVIORAL_EMULATION | B132: Twelve-Realm Industrial Magnetics Master Synthesis — Power VRM Triad + Drift-Immune |
| 155 | pack_26_m136_charge_sharing_braid_hankel | b136_01_raw_two_node_ron_invariant_charge_heat.cir | PHYSICAL_COTS | B136_01: Raw Two-Node Shared Potential & Lagrange Joule Heat Invariance (100:1 Ron Sweep) |
| 156 | pack_26_m136_charge_sharing_braid_hankel | b136_02_one_step_spectral_collapse_contraction.cir | PHYSICAL_COTS | B136_02: One-Step Spectral Collapse of Free Electrostatic Energy (m = 1..5) |
| 157 | pack_26_m136_charge_sharing_braid_hankel | b136_03_all_horizon_greedy_heat_dominance.cir | PHYSICAL_COTS | B136_03: All-Horizon Greedy Energy Commutator (Schedule A vs Schedule B, Asymmetric Ron) |
| 158 | pack_26_m136_charge_sharing_braid_hankel | b136_04_dissipative_artin_braid_voltage_anomaly.cir | PHYSICAL_COTS | B136_04: Dissipative Artin Braid 3-Node Voltage Anomaly Recurrence (m=1->3 and m=2->4) |
| 159 | pack_26_m136_charge_sharing_braid_hankel | b136_05_artin_braid_iso_dissipative_cone.cir | PHYSICAL_COTS | B136_05: Exact Rational Iso-Heat Cone (C=6m,2m,1m; V0=4.50,3.50,2.00 -> H12_0 = H23_0 = 0. |
| 160 | pack_26_m136_charge_sharing_braid_hankel | b136_06_single_pin_four_sample_hankel_bms.cir | PHYSICAL_COTS | B136_06: Single-Pin 4-Sample Blind Capacitance & 2x2 Hankel Equilibrium Predictor vs Long- |
| 161 | pack\\\_27\\\_m137\\\_flux\\\_sharing\\\_braid\\\_hankel\\\_smes | b137\\\_01\\\_raw\\\_two\\\_coil\\\_rsw\\\_invariant\\\_flux\\\_loss.cir | PHYSICAL\\\_COTS | Pack 27 M137 Benchmark 01: Raw Two-Coil Shared Current & R\\\_sw-Invariant Magnetic Impulse Loss |
| 162 | pack\\\_27\\\_m137\\\_flux\\\_sharing\\\_braid\\\_hankel\\\_smes | b137\\\_02\\\_one\\\_step\\\_spectral\\\_collapse\\\_and\\\_greedy\\\_commutator.cir | PHYSICAL\\\_COTS | Pack 27 M137 Benchmark 02: One-Step Magnetic Spectral Collapse (kappa\\\_L = 0.5) & All-Horizon Greedy Commutator |
| 163 | pack\\\_27\\\_m137\\\_flux\\\_sharing\\\_braid\\\_hankel\\\_smes | b137\\\_03\\\_dissipative\\\_magnetic\\\_braid\\\_and\\\_621\\\_iso\\\_loss\\\_cone.cir | PHYSICAL\\\_COTS | Pack 27 M137 Benchmark 03: Dissipative Magnetic Artin Braid Recurrence & 6:2:1 Iso-Loss Cone |
| 164 | pack\\\_27\\\_m137\\\_flux\\\_sharing\\\_braid\\\_hankel\\\_smes | b137\\\_04\\\_single\\\_hall\\\_four\\\_sample\\\_hankel\\\_smes\\\_diagnostics.cir | PHYSICAL\\\_COTS | Pack 27 M137 Benchmark 04: Single-Hall-Sensor 4-Sample Blind Inductance & 2x2 Hankel SMES Predictor |
| 165 | pack\\\_28\\\_m138\\\_polarity\\\_inverting\\\_signed\\\_braid | b138\\\_01\\\_equal\\\_cap\\\_hbridge\\\_annihilation\\\_vs\\\_survival.cir | PHYSICAL\\\_COTS | B138\\\_01: Polarity-Inverting 4-Switch H-Bridge 100% Equal-Cap Same-Polarity Annihilation vs Survival |
| 166 | pack\\\_28\\\_m138\\\_polarity\\\_inverting\\\_signed\\\_braid | b138\\\_02\\\_signed\\\_tree\\\_gauge\\\_spectral\\\_collapse.cir | PHYSICAL\\\_COTS | B138\\\_02: 3-Capacitor Signed-Tree Gauge Charge Conservation & One-Step Spectral Collapse |
| 167 | pack\\\_28\\\_m138\\\_polarity\\\_inverting\\\_signed\\\_braid | b138\\\_03\\\_frustrated\\\_signed\\\_triangle\\\_extinction.cir | PHYSICAL\\\_COTS | B138\\\_03: Frustrated 3-Capacitor Signed Triangle Complete Charge & Energy Extinction to 0V |
| 168 | pack\\\_28\\\_m138\\\_polarity\\\_inverting\\\_signed\\\_braid | b138\\\_04\\\_mixed\\\_braid\\\_all\\\_horizon\\\_greedy\\\_dominance.cir | PHYSICAL\\\_COTS | B138\\\_04: All-Horizon Mixed Signed-Braid Greedy Dominance & Two-Step Artin Braid Anomaly |
| 169 | pack\\\_29\\\_m139\\\_projective\\\_mobius\\\_cross\\\_ratio | b139\\\_01\\\_loaded\\\_cable\\\_mobius\\\_transfer\\\_and\\\_determinant.cir | PHYSICAL\\\_COTS | B139\\\_01: Emergent Loaded-Cable Projective Mobius Transfer & Open Asymptote |
| 170 | pack\\\_29\\\_m139\\\_projective\\\_mobius\\\_cross\\\_ratio | b139\\\_02\\\_four\\\_tap\\\_cross\\\_ratio\\\_parasitic\\\_droop\\\_invariance.cir | PHYSICAL\\\_COTS | B139\\\_02: Four-Tap Cross-Ratio Complete Invariance Across 50-Ohm Cable, 25% Droop & 150mV Offset |
| 171 | pack\\\_29\\\_m139\\\_projective\\\_mobius\\\_cross\\\_ratio | b139\\\_03\\\_open\\\_short\\\_ref\\\_four\\\_state\\\_mux\\\_pt100\\\_sweep.cir | PHYSICAL\\\_COTS | B139\\\_03: Open / Short / Single-Ref 4-State Mux Pt100 Temperature Sweep (0C, 100C, 250C) |
| 172 | pack\\\_29\\\_m139\\\_projective\\\_mobius\\\_cross\\\_ratio | b139\\\_04\\\_two\\\_wire\\\_three\\\_wire\\\_three\\\_tap\\\_vs\\\_four\\\_tap\\\_mobius.cir | PHYSICAL\\\_COTS | B139\\\_04: Error Showdown (2-Wire vs 3-Wire vs 3-Tap Affine vs 4-Tap Geometric Mobius) |
| 173 | pack\\\_30\\\_m140\\\_inductorless\\\_rc\\\_overshoot\\\_dichotomy | b140\\\_01\\\_grounded\\\_cauer\\\_monotone\\\_rc\\\_ladder.cir | PHYSICAL\\\_COTS | B140\\\_01: Grounded 2-Stage Cauer Passive RC Monotone Ladder |
| 174 | pack\\\_30\\\_m140\\\_inductorless\\\_rc\\\_overshoot\\\_dichotomy | b140\\\_02\\\_common\\\_ground\\\_zero\\\_start\\\_target\\\_overshoot.cir | PHYSICAL\\\_COTS | B140\\\_02: 3-Terminal Common-Ground Zero-Start Dual-Path RC Target-Overshoot Network |
| 175 | pack\\\_30\\\_m140\\\_inductorless\\\_rc\\\_overshoot\\\_dichotomy | b140\\\_03\\\_passive\\\_rc\\\_bridge\\\_negative\\\_undershoot\\\_reversal.cir | PHYSICAL\\\_COTS | B140\\\_03: Passive RC Non-Minimum-Phase Wheatstone Bridge Negative-Undershoot & Sign Reversal |
| 176 | pack\\\_30\\\_m140\\\_inductorless\\\_rc\\\_overshoot\\\_dichotomy | b140\\\_04\\\_common\\\_ground\\\_asymmetric\\\_twin\\\_t\\\_undershoot.cir | PHYSICAL\\\_COTS | B140\\\_04: 3rd-Order Common-Ground Asymmetric Twin-T Below-Ground Undershoot & Passive Bootstrap |
| 177 | pack\\\_31\\\_m141\\\_absorptive\\\_reflectionless\\\_notch | b141\\\_01\\\_zobel\\\_boucherot\\\_diplexer\\\_constant\\\_zin.cir | PHYSICAL\\\_COTS | B141\\\_01: Zobel-Boucherot Constant-Resistance Dual-Reactance Diplexer |
| 178 | pack\\\_31\\\_m141\\\_absorptive\\\_reflectionless\\\_notch | b141\\\_02\\\_reflective\\\_trap\\\_vs\\\_absorptive\\\_bridged\\\_t\\\_notch.cir | PHYSICAL\\\_COTS | B141\\\_02: Reflective Shunt-LC Trap Hazard vs Constant-Resistance Bridged-T Absorptive Notch |
| 179 | pack\\\_31\\\_m141\\\_absorptive\\\_reflectionless\\\_notch | b141\\\_03\\\_two\\\_stage\\\_cascade\\\_zero\\\_pulling\\\_deep\\\_notch.cir | PHYSICAL\\\_COTS | B141\\\_03: Two-Stage Cascaded Reflectionless Notch (Identical Deep Null & Stagger-Tuned Dual Spur) |
| 180 | pack\\\_31\\\_m141\\\_absorptive\\\_reflectionless\\\_notch | b141\\\_04\\\_cots\\\_reactive\\\_mismatch\\\_quadratic\\\_s11\\\_law.cir | PHYSICAL\\\_COTS | B141\\\_04: COTS Reactive Mismatch Quadratic \|S11\|^2 = O(delta^2) Reflection Immunity Law |
| 181 | pack\\\_32\\\_m142\\\_dickson\\\_cockcroft\\\_hierarchy | b142\\\_01\\\_dickson\\\_4x\\\_dc\\\_transformer\\\_first\\\_law.cir | PHYSICAL\\\_COTS | B142\\\_01: 3-Stage (4x) Dickson Switched-Capacitor DC Transformer & Emergent First-Law Balance |
| 182 | pack\\\_32\\\_m142\\\_dickson\\\_cockcroft\\\_hierarchy | b142\\\_02\\\_dickson\\\_vs\\\_uniform\\\_cw\\\_14\\\_to\\\_3\\\_ssl\\\_droop.cir | PHYSICAL\\\_COTS | B142\\\_02: 3-Stage Parallel Dickson vs Uniform Series Cockcroft-Walton 14:3 SSL Impedance Ratio |
| 183 | pack\\\_32\\\_m142\\\_dickson\\\_cockcroft\\\_hierarchy | b142\\\_03\\\_cauchy\\\_schwarz\\\_tapered\\\_cw\\\_42\\\_to\\\_36\\\_droop.cir | PHYSICAL\\\_COTS | B142\\\_03: Cauchy-Schwarz Optimal 3:2:1 Die-Area Tapering on 3-Stage CW (42:36 Speedup & 4x Dickson Floor) |
| 184 | pack\\\_32\\\_m142\\\_dickson\\\_cockcroft\\\_hierarchy | b142\\\_04\\\_ssl\\\_to\\\_fsl\\\_frequency\\\_sweep\\\_envelope.cir | PHYSICAL\\\_COTS | B142\\\_04: 60:1 SSL-to-FSL Frequency Sweep & Constructive Two-Sided Impedance Envelope |
| 185 | pack\\\_33\\\_m143\\\_boucherot\\\_lcc\\\_cc\\\_cv | b143\\\_01\\\_boucherot\\\_lcl\\\_cc\\\_and\\\_unity\\\_pf\\\_sweep.cir | PHYSICAL\\\_COTS | B143\\\_01: Boucherot LCL Constant Load Current, Unity Input PF & Dual CLC Phase Reversal |
| 186 | pack\\\_33\\\_m143\\\_boucherot\\\_lcc\\\_cc\\\_cv | b143\\\_02\\\_dead\\\_short\\\_immunity\\\_vs\\\_open\\\_surge.cir | PHYSICAL\\\_COTS | B143\\\_02: Boucherot Dead-Short Zero-Source-Current Immunity vs High-Load Open-Circuit Surge |
| 187 | pack\\\_33\\\_m143\\\_boucherot\\\_lcc\\\_cc\\\_cv | b143\\\_03\\\_lcc\\\_dual\\\_freq\\\_cc\\\_cv\\\_ev\\\_charger.cir | PHYSICAL\\\_COTS | B143\\\_03: 4-Element Passive LCC EV Wireless Charger Frequency-Hopped CC-to-CV Battery Charging |
| 188 | pack\\\_33\\\_m143\\\_boucherot\\\_lcc\\\_cc\\\_cv | b143\\\_04\\\_finite\\\_dcr\\\_efficiency\\\_optimal\\\_load.cir | PHYSICAL\\\_COTS | B143\\\_04: Dissipative LCL Finite-DCR Unity-PF Preservation, First-Law Balance & Efficiency Peak |
| 189 | pack\\\_34\\\_m144\\\_polyphase\\\_rc\\\_image\\\_rejection | b144\\\_01\\\_single\\\_stage\\\_constructive\\\_gain\\\_and\\\_image\\\_null.cir | PHYSICAL\\\_COTS | B144\\\_01: Single-Stage 4-Phase Gingell Passive RC Sequence-Chirality Symmetry Breaking |
| 190 | pack\\\_34\\\_m144\\\_polyphase\\\_rc\\\_image\\\_rejection | b144\\\_02\\\_differential\\\_hilbert\\\_all\\\_freq\\\_quadrature.cir | PHYSICAL\\\_COTS | B144\\\_02: Differential-to-Quadrature Hilbert 90-Deg Splitter (Type-I & Type-II Dual Modes) |
| 191 | pack\\\_34\\\_m144\\\_polyphase\\\_rc\\\_image\\\_rejection | b144\\\_03\\\_three\\\_stage\\\_scaled\\\_wideband\\\_polyphase\\\_cascade.cir | PHYSICAL\\\_COTS | B144\\\_03: 3-Stage Impedance-Scaled (1k, 10k, 100k) Passive Polyphase Cascade & Loading-Invariance |
| 192 | pack\\\_34\\\_m144\\\_polyphase\\\_rc\\\_image\\\_rejection | b144\\\_04\\\_rc\\\_mismatch\\\_image\\\_rejection\\\_floor.cir | PHYSICAL\\\_COTS | B144\\\_04: RC Component Mismatch Image-Rejection Floor & Chirality Mode-Conversion Audit |
| 193 | pack\\\_35\\\_m145\\\_four\\\_cell\\\_ring\\\_deadbeat | b145\\\_01\\\_wrap\\\_around\\\_ring\\\_one\\\_cycle\\\_deadbeat.cir | PHYSICAL\\\_COTS | B145\\\_01: 4-Cell Wrap-Around Ring 1-Cycle Exact Deadbeat Collapse |
| 194 | pack\\\_35\\\_m145\\\_four\\\_cell\\\_ring\\\_deadbeat | b145\\\_02\\\_open\\\_chain\\\_dipole\\\_stall\\\_vs\\\_ring\\\_deadbeat.cir | PHYSICAL\\\_COTS | B145\\\_02: 4-Cell Open-Chain Dipolar Localization Stall vs Ring 1-Cycle Finish |
| 195 | pack\\\_35\\\_m145\\\_four\\\_cell\\\_ring\\\_deadbeat | b145\\\_03\\\_total\\\_joule\\\_heat\\\_invariance\\\_audit.cir | PHYSICAL\\\_COTS | B145\\\_03: Direct Ohmic Joule Heat Calorimetry & Asymptotic Heat Invariance Audit |
| 196 | pack\\\_35\\\_m145\\\_four\\\_cell\\\_ring\\\_deadbeat | b145\\\_04\\\_checkerboard\\\_mismatch\\\_quadratic\\\_robustness.cir | PHYSICAL\\\_COTS | B145\\\_04: Checkerboard +/-5% and +/-10% Capacitance Mismatch Quadratic Deadbeat Robustness |
| 197 | pack\\\_36\\\_m146\\\_wilkinson\\\_selective\\\_dissipation | b146\\\_01\\\_port1\\\_split\\\_zero\\\_reflection\\\_zero\\\_bridge\\\_loss.cir | PHYSICAL\\\_COTS | B146\\\_01: Symmetric 500-\\\>1000/1000 Ohm Lumped-Pi Wilkinson Port-1 50/50 Split |
| 198 | pack\\\_36\\\_m146\\\_wilkinson\\\_selective\\\_dissipation | b146\\\_02\\\_simultaneous\\\_match\\\_and\\\_port23\\\_isolation.cir | PHYSICAL\\\_COTS | B146\\\_02: Simultaneous 3-Port Match, \\\>89 dB Port-2-to-3 Isolation & Lossless No-Go Witness |
| 199 | pack\\\_36\\\_m146\\\_wilkinson\\\_selective\\\_dissipation | b146\\\_03\\\_dual\\\_pa\\\_combining\\\_fault\\\_isolation\\\_and\\\_phase\\\_imbalance.cir | PHYSICAL\\\_COTS | B146\\\_03: Coherent Dual-PA 100% Combining, Single-PA Fault Isolation & 3:4:5 Phase-Imbalance Law |
| 200 | pack\\\_36\\\_m146\\\_wilkinson\\\_selective\\\_dissipation | b146\\\_04\\\_asymmetric\\\_4to1\\\_rational\\\_wilkinson\\\_splitter.cir | PHYSICAL\\\_COTS | B146\\\_04: Sqrt(2)-Free 4:1 Asymmetric Rational Wilkinson Divider/Combiner |
| 201 | pack\\\_37\\\_m147\\\_miller\\\_gic\\\_gbw\\\_compensation | b147\\\_01\\\_inverting\\\_miller\\\_vs\\\_bootstrap\\\_negative\\\_capacitance.cir | HYBRID\\\_ANALOG | B147\\\_01: Inverting Miller Capacitance Passivity vs Non-Inverting Bootstrap Negative Capacitance |
| 202 | pack\\\_37\\\_m147\\\_miller\\\_gic\\\_gbw\\\_compensation | b147\\\_02\\\_finite\\\_gbw\\\_follower\\\_synthetic\\\_inductance\\\_nyquist\\\_circle.cir | HYBRID\\\_ANALOG | B147\\\_02: Finite-GBW Op-Amp Follower Emergent Synthetic Output Inductance & Nyquist Circle |
| 203 | pack\\\_37\\\_m147\\\_miller\\\_gic\\\_gbw\\\_compensation | b147\\\_03\\\_parasitic\\\_negative\\\_resistance\\\_trap\\\_and\\\_passive\\\_riso\\\_cure.cir | HYBRID\\\_ANALOG | B147\\\_03: Parasitic Feedback-Lag Negative-Resistance Trap & Exact Passive R\\\_iso Cure |
| 204 | pack\\\_37\\\_m147\\\_miller\\\_gic\\\_gbw\\\_compensation | b147\\\_04\\\_sallen\\\_key\\\_k3\\\_stability\\\_and\\\_antoniou\\\_gic\\\_inductor.cir | HYBRID\\\_ANALOG | B147\\\_04: Equal-Component Sallen-Key K \\\< 3 Stability & Antoniou GIC Synthetic Inductor |
| 205 | pack\\\_38\\\_m148\\\_r2r\\\_switch\\\_matching\\\_dnl | b148\\\_01\\\_r2r\\\_self\\\_replication\\\_and\\\_3bit\\\_8bit\\\_transfer.cir | PHYSICAL\\\_COTS | B148\\\_01: N-Bit R-2R Self-Replication, Code-Invariant Rth=R & 3-Bit/8-Bit Binary Transfer |
| 206 | pack\\\_38\\\_m148\\\_r2r\\\_switch\\\_matching\\\_dnl | b148\\\_02\\\_asymmetric\\\_cmos\\\_switch\\\_code\\\_dependent\\\_corruption.cir | PHYSICAL\\\_COTS | B148\\\_02: Asymmetric PMOS/NMOS Switch Resistance Code-Dependent Rth & Superposition Corruption |
| 207 | pack\\\_38\\\_m148\\\_r2r\\\_switch\\\_matching\\\_dnl | b148\\\_03\\\_matched\\\_cmos\\\_switch\\\_absorption\\\_invariance.cir | PHYSICAL\\\_COTS | B148\\\_03: Matched CMOS Switch Absorption (R\\\_sw=200, R\\\_horiz=10.1k -\\\> Exact Rth=10.1k) |
| 208 | pack\\\_38\\\_m148\\\_r2r\\\_switch\\\_matching\\\_dnl | b148\\\_04\\\_major\\\_carry\\\_dnl\\\_vs\\\_thermometer\\\_monotonicity.cir | PHYSICAL\\\_COTS | B148\\\_04: 8-Bit Midscale Major-Carry Non-Monotonic Reversal vs 4-MSB Thermometer Rescue |
| 209 | pack\\\_39\\\_m149\\\_boost\\\_rhpz\\\_tristate\\\_cure | b149\\\_01\\\_boost\\\_steady\\\_state\\\_12v\\\_to\\\_24v\\\_power\\\_balance.cir | PHYSICAL\\\_COTS | B149\\\_01: Boost Steady-State Voltage, Quadratic Inductor Current Scaling & Emergent Power Balance |
| 210 | pack\\\_39\\\_m149\\\_boost\\\_rhpz\\\_tristate\\\_cure | b149\\\_02\\\_conventional\\\_boost\\\_duty\\\_step\\\_mandatory\\\_rhpz\\\_undershoot.cir | PHYSICAL\\\_COTS | B149\\\_02: Conventional Boost Duty Step-Up (D0=0.50 -\\\> D1=0.60) Mandatory RHP-Zero Undershoot |
| 211 | pack\\\_39\\\_m149\\\_boost\\\_rhpz\\\_tristate\\\_cure | b149\\\_03\\\_buck\\\_vs\\\_boost\\\_minimum\\\_phase\\\_contrast.cir | PHYSICAL\\\_COTS | B149\\\_03: Buck vs Boost Minimum-Phase vs Non-Minimum-Phase Step-Up Contrast |
| 212 | pack\\\_39\\\_m149\\\_boost\\\_rhpz\\\_tristate\\\_cure | b149\\\_04\\\_tristate\\\_freewheeling\\\_boost\\\_complete\\\_rhpz\\\_elimination.cir | PHYSICAL\\\_COTS | B149\\\_04: Tri-State Freewheeling Boost Complete Elimination of RHP-Zero Undershoot |
| 213 | pack\\\_40\\\_m150\\\_kinetic\\\_proofreading\\\_circuit | b150\\\_01\\\_single\\\_stage\\\_selectivity\\\_floor\\\_pareto.cir | PHYSICAL\\\_COTS | B150\\\_01: Single-Stage Selectivity Floor & Speed-Accuracy Pareto Monotonicity |
| 214 | pack\\\_40\\\_m150\\\_kinetic\\\_proofreading\\\_circuit | b150\\\_02\\\_wegscheider\\\_reciprocal\\\_triangle\\\_nogo.cir | PHYSICAL\\\_COTS | B150\\\_02: Passive Reciprocal 2-Stage Triangle under Wegscheider Detailed Balance |
| 215 | pack\\\_40\\\_m150\\\_kinetic\\\_proofreading\\\_circuit | b150\\\_03\\\_active\\\_buffer\\\_two\\\_and\\\_three\\\_stage\\\_gamma\\\_n\\\_collapse.cir | HYBRID\\\_ANALOG | B150\\\_03: Active Unidirectional E-Buffer 2-Stage & 3-Stage Proofreading Cascade |
| 216 | pack\\\_40\\\_m150\\\_kinetic\\\_proofreading\\\_circuit | b150\\\_04\\\_cots\\\_rc\\\_switch\\\_pulse\\\_width\\\_proofreader.cir | PHYSICAL\\\_COTS | B150\\\_04: CD4066 CMOS-Switch Active-Reset 2-Stage RC Dwell-Time Proofreader |
| 217 | pack\\\_41\\\_m151\\\_parallel\\\_busbar\\\_current\\\_reversal | b151\\\_01\\\_step\\\_didt\\\_backward\\\_current\\\_reversal\\\_and\\\_dc\\\_relaxation.cir | PHYSICAL\\\_COTS | B151\\\_01: High-di/dt Proximity Backward Current Reversal (M \\\> L2) & DC Relaxation |
| 218 | pack\\\_41\\\_m151\\\_parallel\\\_busbar\\\_current\\\_reversal | b151\\\_02\\\_sinusoidal\\\_excess\\\_ac\\\_copper\\\_loss\\\_frequency\\\_sweep.cir | PHYSICAL\\\_COTS | B151\\\_02: Sinusoidal Excess AC Proximity Copper Loss Across Frequency (50, 200, 1000 Hz) |
| 219 | pack_41_m151_parallel_busbar_current_reversal | b151_03_midpoint_trace_transposition_complete_cure.cir | PHYSICAL_COTS | B151_03: 180-Degree Midpoint Trace Transposition Complete Cure (Step + 1kHz AC) |
| 220 | pack\\\_41\\\_m151\\\_parallel\\\_busbar\\\_current\\\_reversal | b151\\\_04\\\_symmetric\\\_and\\\_time\\\_constant\\\_matched\\\_controls.cir | PHYSICAL\\\_COTS | B151\\\_04: Symmetric Self-Inductance Control & Time-Constant-Matched Asymmetric Busbar |
| 221 | pack\\\_42\\\_m152\\\_wave11\\\_end\\\_to\\\_end\\\_synthesis | b152\\\_01\\\_three\\\_stage\\\_gl2\\\_cable\\\_attenuator\\\_mobius\\\_rtd\\\_recovery.cir | PHYSICAL\\\_COTS | B152\\\_01: 3-Stage Cascaded Loaded Cable + Pi-Attenuator + Offset-ADC 4-Tap Mobius RTD Recovery |
| 222 | pack\\\_42\\\_m152\\\_wave11\\\_end\\\_to\\\_end\\\_synthesis | b152\\\_02\\\_dual\\\_four\\\_cap\\\_and\\\_four\\\_inductor\\\_ring\\\_one\\\_cycle\\\_deadbeat.cir | PHYSICAL\\\_COTS | B152\\\_02: Dual 4-Capacitor & 4-Inductor (50mH) Wrap-Around Ring 1-Cycle Deadbeat Collapse |
| 223 | pack\\\_42\\\_m152\\\_wave11\\\_end\\\_to\\\_end\\\_synthesis | b152\\\_03\\\_boucherot\\\_lcl\\\_gyrator\\\_absorptive\\\_notch\\\_fault\\\_firewall.cir | PHYSICAL\\\_COTS | B152\\\_03: Boucherot LCL Passive Gyrator + Constant-Resistance Absorptive Notch Fault Firewall |
| 224 | pack\\\_42\\\_m152\\\_wave11\\\_end\\\_to\\\_end\\\_synthesis | b152\\\_04\\\_end\\\_to\\\_end\\\_rtd\\\_r2r\\\_transposed\\\_busbar\\\_absorptive\\\_pipeline.cir | PHYSICAL\\\_COTS | B152\\\_04: End-to-End 4-Realm Sensor -\\\> Switch-Compensated R-2R DAC -\\\> Transposed Busbar Pipeline |
