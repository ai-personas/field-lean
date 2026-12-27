# `FieldLean.Circuits.SwitchedCapAndMetamaterials`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Circuits/SwitchedCapAndMetamaterials.lean`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean)
- **Verified Metrics:** `17,146` lines · `285` public theorems · `1` private theorems · `140` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/circuits_topolectric_cpa_calderon_cloaking_and_ising_machines.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Module 56: Time-Domain Zobel–Boucherot Constant-Resistance Diplexer & Negative-Resistance Constant-Power-Load (`CPL`) DC Bus Stabilizer

## Public Zero-Axiom Theorems (`285`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L21`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L21) | `zobel_eq_sub_of_eq_add_right` | — |
| [`L24`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L24) | `zobel_eq_sub_of_eq_add_left` | — |
| [`L27`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L27) | `zobel_add_eq_mul_two_of_mid_eq` | — |
| [`L34`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L34) | `zobel_bus_kcl_rearrange` | — |
| [`L53`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L53) | `zobel_half_sq_nonneg` | — |
| [`L81`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L81) | `invented_cpl_chord_negative_conductance` | **Theorem 56.1 (`invented_cpl_chord_negative_conductance`)**: From the exact non-Taylor hyperbolic constant-power law `v1 * i1 = P_0` and `v2 * i2 = P_0`… |
| [`L147`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L147) | `invented_undamped_lc_cpl_energy_growth` | **Theorem 56.2 (`invented_undamped_lc_cpl_energy_growth`)**: Connecting a negative incremental conductance `-G_cpl < 0` (`di_load_mid = -(G_cpl * δv_mid)`… |
| [`L196`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L196) | `invented_undamped_lc_nonlinear_cpl_destabilization` | **Theorem 56.3 (`invented_undamped_lc_nonlinear_cpl_destabilization`)**: Exact non-Taylor large-signal destabilization theorem for a physical undamped `LC`… |
| [`L308`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L308) | `invented_zobel_time_domain_residual_decoupling` | **Theorem 56.4 (`invented_zobel_time_domain_residual_decoupling`)**: Under Zobel's exact duality balance `L_d = sq R_0 * C_d` (`0 < R_0, 0 < C_d, 0 < dt`)… |
| [`L425`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L425) | `invented_zobel_arbitrary_waveform_memoryless_resistor` | **Theorem 56.5 (`invented_zobel_arbitrary_waveform_memoryless_resistor`)**: **Non-Phasor Arbitrary-Waveform Time-Domain Constant-Resistance Theorem**: Across… |
| [`L486`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L486) | `invented_zobel_diplexer_passive_first_law` | **Theorem 56.6 (`invented_zobel_diplexer_passive_first_law`)**: Exact discrete First-Law energy conservation & passivity identity of the Zobel–Boucherot… |
| [`L531`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L531) | `zobel_zobel_rest_polynomial_identity` | Exact rest-response polynomial factorization of a Zobel–Boucherot diplexer (`v_C0 = 0, i_L0 = 0`)… |
| [`L654`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L654) | `invented_zobel_time_domain_constant_resistance_iff` | **Theorem 56.7 (`invented_zobel_time_domain_constant_resistance_iff`)**: **Exact Time-Domain Zobel–Boucherot Necessary & Sufficient Condition (`iff`)**… |
| [`L740`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L740) | `invented_zero_dc_loss_cpl_stabilizer_dc_efficiency` | **Theorem 56.8 (`invented_zero_dc_loss_cpl_stabilizer_dc_efficiency`)**: **100% DC Power Efficiency / Zero Static Damper Dissipation Theorem**: 1. Every DC… |
| [`L801`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L801) | `invented_zero_dc_loss_cpl_bus_lyapunov_stability` | **Theorem 56.9 (`invented_zero_dc_loss_cpl_bus_lyapunov_stability`)**: **Exact Large-Signal Nonlinear CPL Bus Lyapunov Contraction Theorem**: For ANY… |
| [`L1047`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1047) | `invented_zero_dc_loss_cpl_two_step_strict_observability` | **Theorem 56.10 (`invented_zero_dc_loss_cpl_two_step_strict_observability`)**: **Two-Step Discrete LaSalle No-Hidden-Oscillation Theorem**: Across ANY two… |
| [`L1265`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1265) | `invented_zero_dc_loss_cpl_trajectory_contraction` | **Theorem 56.11 (`invented_zero_dc_loss_cpl_trajectory_contraction`)**… |
| [`L1441`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1441) | `invented_dual_zobel_middlebrook_bus_impedance_bound` | **Theorem 56.12 (`invented_dual_zobel_middlebrook_bus_impedance_bound`)**… |
| [`L1627`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1627) | `fibCp_three_pos` | — |
| [`L1630`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1630) | `fibCp_three_ne_zero` | — |
| [`L1642`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1642) | `invented_switched_cap_kcl_efficiency_ceiling` | **Theorem 57.1 (Fundamental KCL Charge-Multiplier Efficiency Ceiling for Any Inductorless Switched-Capacitor Converter)**: In periodic steady state… |
| [`L1702`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1702) | `invented_two_cap_fractional_3_over_2_and_2_over_3_gearbox_synthesis` | **Theorem 57.2 (Constructive 2-Flying-Capacitor Reconfigurable `{3/2, 2/3}` Rational Gearbox KCL Charge Ratios & Exact Open-Circuit Voltage Synthesis)** |
| [`L1771`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1771) | `invented_reconfigurable_gearbox_strictly_dominates_fixed_converter_plus_ldo` | **Theorem 57.3 (Gearbox Energy-Savings Dominance Over Fixed Doubler/LDO Topologies)** |
| [`L1826`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1826) | `invented_fibonacci_charge_pump_pos_and_strict_growth` | **Theorem 57.4 (Inductorless Fibonacci Ladder Step-Up Gain Positivity & Strict Exponential Growth)** |
| [`L1851`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1851) | `invented_ssl_cauchy_schwarz_optimal_capacitor_die_area` | **Theorem 57.5 (Exact Slow-Switching-Limit `SSL` Output Impedance Lower Bound & Cauchy–Schwarz Proportional Silicon Die-Area Optimality Theorem)** |
| [`L1995`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1995) | `invented_skewed_ebd_core_lossless_power_identity` | **Theorem 58.1 (Magnet-Free Skewed-Tap Hybrid Autotransformer Exact Lossless Tellegen Identity)** |
| [`L2019`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2019) | `invented_skewed_ebd_exact_tx_rx_isolation_iff` | **Theorem 58.2 (Exact TX-to-RX Self-Interference Cancellation Equivalence & Antenna VSWR Mismatch Leakage Formula)** |
| [`L2140`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2140) | `invented_skewed_ebd_full_duplex_star_and_universal_pareto_law` | Theorem 58.3 (Simultaneous 4-Port Full-Duplex `STAR` Solution, Complete `V_tx` Cancellation During Active Receive, & The Universal Reciprocal Pareto Law… |
| [`L2388`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2388) | `invented_skewed_ebd_rx_antenna_exact_impedance_match` | **Theorem 58.4 (Exact Antenna Port RX Impedance Match & Zero Reflection)** |
| [`L2471`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2471) | `palin_three_pos` | — |
| [`L2474`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2474) | `palin_eight_pos` | — |
| [`L2477`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2477) | `palin_sixteen_pos` | — |
| [`L2480`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2480) | `palin_twentyfour_pos` | — |
| [`L2483`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2483) | `palin_sixtyfour_pos` | — |
| [`L2486`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2486) | `palin_eight_ne_zero` | — |
| [`L2487`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2487) | `palin_sixteen_ne_zero` | — |
| [`L2488`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2488) | `palin_twentyfour_ne_zero` | — |
| [`L2489`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2489) | `palin_sixtyfour_ne_zero` | — |
| [`L2520`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2520) | `palin_four_mul_eq_two_two` | — |
| [`L2535`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2535) | `palin_second_diff_drift_exact` | Exact second finite difference of `palin_opampDrift`: `v_err(t0) - 2 * v_err(t0 + dt) + v_err(t0 + 2*dt) = 2 * alpha2 * dt^2` (both `V_os` AND `alpha1 * t`… |
| [`L2635`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2635) | `invented_standard_two_phase_chopper_ramp_drift_residual` | **Theorem 59.1 (Standard 2-Phase `[+1, -1]` Chopper Leaves Non-Zero Linear Ramp-Drift Bias)**: While conventional 2-phase chopping cancels static offset… |
| [`L2721`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2721) | `invented_palindromic_three_phase_chopper_annihilates_static_and_ramp_drift` | Theorem 59.2 (Invented 3-Phase Palindromic `[+1, -2, +1]` Chopper-CDS Circuit Annihilates Both Static Offset `V_os` AND Linear Ramp Drift `alpha1 * t`… |
| [`L2779`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2779) | `invented_binomial_four_phase_chopper_annihilates_quadratic_drift` | Theorem 59.3 (Invented 4-Phase Binomial `[+1, -3, +3, -1]` Chopper-CDS Circuit Annihilates Static Offset, Linear Ramp Drift, AND Quadratic Thermal-Transient… |
| [`L2869`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2869) | `invented_palindromic_chopper_noise_variance_tradeoff` | **Theorem 59.4 (Palindromic & Binomial Chopper Thermal-Noise Variance Superiority)**: For uncorrelated per-slot readout noise variance `sigma_sq > 0`: 1.… |
| [`L3048`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3048) | `invented_half_width_dummy_switch_simultaneous_channel_and_overlap_cancellation` | **Theorem 59.5 (Invented Geometric CMOS Half-Width Dummy-Switch Simultaneous Channel-Charge AND Gate-Overlap Clock-Feedthrough Annihilation Theorem)**: Sizing… |
| [`L3101`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3101) | `invented_palindromic_switched_cap_passive_averager_conservation` | **Theorem 59.6 (Passive Switched-Capacitor Palindromic `[1, 2, 1]` Charge-Sharing Averager Exact Conservation & Non-Negative Dissipation)**: Connecting three… |
| [`L3237`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3237) | `invented_hard_switched_half_bridge_coss_loss_exact` | **Theorem 60.1 (Hard-Switched Half-Bridge `R_on`-Independent `C_oss * V_bus^2` Energy Barrier)**: In any hard-switched GaN/SiC half-bridge (`C_oss > 0` on… |
| [`L3278`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3278) | `zvsGan_zvs_deadtime_step_energy_conservation` | Exact discrete First-Law energy balance across any ZVS dead-time resonant commutation step: `ΔE_cap + ΔE_ind = V_ref * C_sw * (v1 - v0)` (zero resistive… |
| [`L3310`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3310) | `invented_symmetric_llc_zvs_exact_deadtime_and_zero_loss` | **Theorem 60.2 (Symmetric LLC / Split-Capacitor Half-Bridge Exact Zero-Loss ZVS Dead-Time Law)**: When `V_ref = V_bus / 2` and `C_sw = 2 * C_oss`, choosing… |
| [`L3342`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3342) | `invented_asymmetric_zvs_energy_threshold_and_exact_deadtime` | Theorem 60.3 (General Asymmetric Half-Bridge / Buck / Active-Clamp Flyback Square-Root-Free ZVS Kinetic Energy Threshold & Exact Rational Dead-Time… |
| [`L3421`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3421) | `invented_zvs_deadtime_mismatch_unique_zero_loss_optimum` | **Theorem 60.4 (ZVS Dead-Time Window Mismatch Penalty — Unique Zero-Loss Optimum)**: Total turn-on switching energy loss across residual capacitive dump… |
| [`L3505`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3505) | `invented_unified_everyday_hardware_system_conservation_and_safety` | **Theorem 60.5 (Capstone Unified Everyday-Hardware Modular Safe-Composition Master Theorem)**: Simultaneously certifies zero harvester backfeed, exact… |
| [`L3596`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3596) | `pisi_four_lc_factor` | Reusable factorization `(L * 2) * (2 * (C * V)) = (4 * (L * C)) * V`. |
| [`L3607`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3607) | `pisi_sixteen_pos` | — |
| [`L3610`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3610) | `pisi_sixteen_ne_zero` | — |
| [`L3632`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3632) | `pisi_lti_rail_step_balance` | Single-step First-Law identity for any implicit-midpoint resistive step driving `C_a` from fixed rail `V_rail`… |
| [`L3687`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3687) | `invented_lti_bpsk_polarity_flip_unavoidable_energy_barrier` | **Theorem 61.1 (LTI BPSK Polarity-Flip Unavoidable `2 * C_a * V_0^2` Energy Barrier & Fixed `R_a * C_a` Settling Bottleneck)**: In any passive LTI… |
| [`L3777`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3777) | `invented_lti_arbitrary_trajectory_bpsk_dissipation_invariance` | **Theorem 61.2 (LTI Arbitrary Variable-Timestep Trajectory BPSK Dissipation Invariance)**: Across ANY `N`-step variable-timestep (`dt : Nat → F`)… |
| [`L3845`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3845) | `pisi_pisi_substep_first_law` | Exact discrete First-Law energy balance for any `pisi_PISISubStep`: `(E_em(v1, i1) - E_em(v0, i0)) + dt_sub * (R_sw * ((i1 + i0) / 2)^2) = 0`, derived purely… |
| [`L3894`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3894) | `invented_time_switched_pisi_substep_symplectic_conservation` | **Theorem 61.3 (Time-Switched PISI Sub-Step First-Law Passivity & Exact Symplectic Energy Conservation)**: Every implicit-midpoint PISI commutation sub-step… |
| [`L3927`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3927) | `invented_pisi_unique_mna_determinant_and_well_posedness` | **Theorem 61.4 (PISI `2 × 2` Implicit-Midpoint MNA Determinant Positivity & Next-State Uniqueness)**: For ANY `C_a > 0`, `L_flip > 0`, `R_sw ≥ 0`, and… |
| [`L4187`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4187) | `invented_time_switched_pisi_zero_loss_instantaneous_phase_flip` | **Theorem 61.5 (Synchronous Zero-Loss Polarity-Inverting Switched-Inductor `PISI` 2-Step `180°` Phase Flip)**: Briefly closing auxiliary commutation inductor… |
| [`L4236`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4236) | `invented_pisi_unbounded_bode_fano_bandwidth_q_gain` | **Theorem 61.6 (Unbounded Bandwidth-`Q` Multiplication Breaking the LTI Bode–Fano / Chu Ceiling)**: Let `tau_ant := R_a * C_a` be the passive LTI… |
| [`L4296`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4296) | `invented_pisi_parasitic_esr_closed_form_inversion` | **Theorem 61.7 (Damped Parasitic Switch-ESR PISI Closed-Form Solution & Exact `i2 = 0` Zero-Current Turn-Off)**: Even when the commutation switch + inductor… |
| [`L4513`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4513) | `invented_pisi_esr_strictly_beats_lti_bit_flip_loss` | **Theorem 61.8 (Damped Parasitic-ESR PISI Exact Total Top-Up Energy & Unconditional Dominance Over LTI Modulation)**: Following the 2-step damped PISI… |
| [`L4734`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4734) | `invented_time_switched_ook_magnetic_energy_freeze_and_resume` | **Theorem 61.9 (On-Off Keying `OOK` 1-Sub-Step Radiation Extinction, `N_off`-Step Magnetic Freeze & Zero-Preamble Resume)**: At synchronous tuning… |
| [`L4781`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4781) | `invented_pisi_arbitrary_pam_qam_amplitude_timing_invariance` | **Theorem 61.10 (Multi-Level PAM / QAM Constellation Amplitude-Independent Synchronous Gate Timing)**: Because `sq dt_sub = 4 * (L_flip * C_a)` depends solely… |
| [`L4813`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4813) | `invented_pisi_arbitrary_bitstream_trajectory_conservation` | **Theorem 61.11 (Arbitrary `K`-Bit BPSK Symbol-Stream Trajectory Conservation & Zero Cumulative Ringing)**: Across ANY `K`-symbol BPSK bitstream `b : Nat → F`… |
| [`L4870`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4870) | `invented_pisi_radiating_symbol_hold_and_efficiency_breakthrough` | **Theorem 61.12 (Hybrid Radiating Symbol-Hold + PISI Cycle & Wideband Radiation-Efficiency Breakthrough)**: During each steady radiating/ultrasonic symbol… |
| [`L4966`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4966) | `shared_342_one_lt_two` | — |
| [`L4986`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4986) | `npath_mul_div_left` | — |
| [`L4993`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4993) | `shared_814_mul_div_mul_right` | — |
| [`L5002`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5002) | `npath_div_one_div` | — |
| [`L5014`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5014) | `npath_cyclic4_add` | — |
| [`L5034`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5034) | `invented_lti_reciprocal_two_port_zero_gyration_nogo` | **Theorem 62.1 (`invented_lti_reciprocal_two_port_zero_gyration_nogo`)**: **LTI Passive Reciprocity No-Go Contrast**: Any passive linear time-invariant (LTI)… |
| [`L5072`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5072) | `invented_reciprocal_three_port_hybrid_3db_duplexer_ceiling` | **Theorem 62.2 (`invented_reciprocal_three_port_hybrid_3db_duplexer_ceiling`)**: **Universal Reciprocal `3-dB` Duplexer Ceiling (`η_TX + η_RX ≤ 1`)**: In any… |
| [`L5150`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5150) | `npath_packet_energy_step_invariant` | — |
| [`L5156`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5156) | `npath_packet_energy_iter_invariant` | — |
| [`L5163`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5163) | `npath_diff_quad_packet_energy_eval` | — |
| [`L5210`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5210) | `invented_commutated_quadrature_capacitor_packet_energy_invariance` | **Theorem 62.3 (`invented_commutated_quadrature_capacitor_packet_energy_invariance`)**: **Discrete Charge-Packet Capacitor Energy Invariance**: Permuting 4… |
| [`L5272`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5272) | `invented_magnet_free_commutated_capacitor_gyrator_laws` | **Theorem 62.4 (`invented_magnet_free_commutated_capacitor_gyrator_laws`)**… |
| [`L5355`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5355) | `invented_npath_staggered_bank_coherent_gyration_scaling` | **Theorem 62.5 (`invented_npath_staggered_bank_coherent_gyration_scaling`)**: **`N`-Path Staggered Parallel CMOS Bank Coherent Gyration Aggregation**… |
| [`L5402`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5402) | `invented_commutated_gyrator_inductorless_synthetic_inductance` | **Theorem 62.6 (`invented_commutated_gyrator_inductorless_synthetic_inductance`)**… |
| [`L5472`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5472) | `invented_three_gyrator_delta_ring_emergent_circulator_core` | **Theorem 62.7 (`invented_three_gyrator_delta_ring_emergent_circulator_core`)**… |
| [`L5533`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5533) | `npath_circulator_three_source_kcl_iff` | Master constructive existence-and-uniqueness solver for the matched 3-gyrator CMOS circulator under arbitrary simultaneous 3-port Norton excitations… |
| [`L5620`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5620) | `npath_matched_port_power` | — |
| [`L5645`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5645) | `invented_magnet_free_zero_db_three_port_cmos_circulator` | **Theorem 62.8 (`invented_magnet_free_zero_db_three_port_cmos_circulator`)**… |
| [`L5706`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5706) | `invented_magnet_free_circulator_cyclic_three_port_routing` | **Theorem 62.9 (`invented_magnet_free_circulator_cyclic_three_port_routing`)**: **Exact `Z_3`-Symmetric Unitary Cyclic Wave Routing (`1 → 2 → 3 → 1`)**… |
| [`L5756`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5756) | `invented_simultaneous_full_duplex_star_zero_self_interference` | **Theorem 62.10 (`invented_simultaneous_full_duplex_star_zero_self_interference`)**… |
| [`L5791`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5791) | `invented_magnet_free_cmos_unidirectional_isolator` | **Theorem 62.11 (`invented_magnet_free_cmos_unidirectional_isolator`)**: **Magnet-Free CMOS Unidirectional 2-Port Isolator**: Terminating Port 3 of the… |
| [`L5982`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5982) | `invented_commutated_circulator_switch_loss_and_exact_isolation_tuning` | **Theorem 62.12 (`invented_commutated_circulator_switch_loss_and_exact_isolation_tuning`)**… |
| [`L6263`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6263) | `npath_circulator_lossless_and_gyrator_bridge_nof` | Lossless 3-port circulator & gyrator bridge lifted to arbitrary `NonOrderedField K` with a `GF5` witness. |
| [`L6305`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6305) | `radSky_diff_of_fourth_powers` | Exact quartic Stefan-Boltzmann factorization: `T_plate^4 - T_sky^4 = (T_plate - T_sky) * ((T_plate + T_sky) * (T_plate^2 + T_sky^2))`. |
| [`L6312`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6312) | `shared_11_completion_of_square_sum_diff` | Exact zero-calculus completion-of-the-square identity underlying BOTH electrical load matching (`R_load = R_int`) and thermal conductance matching… |
| [`L6341`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6341) | `radSky_strict_mono_lt_iff` | — |
| [`L6379`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6379) | `invented_kelvin_planck_isothermal_darkness_zero_power_nogo` | **Theorem 63.1 (`invented_kelvin_planck_isothermal_darkness_zero_power_nogo`)**: **Kelvin–Planck Isothermal Single-Bath Darkness No-Go Theorem** (bottom-up… |
| [`L6547`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6547) | `invented_atmospheric_window_selective_ir_radiative_net_flux` | **Theorem 63.2 (`invented_atmospheric_window_selective_ir_radiative_net_flux`)**… |
| [`L6593`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6593) | `invented_cold_sky_passive_subambient_cooling_equilibrium` | **Theorem 63.3 (`invented_cold_sky_passive_subambient_cooling_equilibrium`)**: **Passive Sub-Ambient Cold-Plate Equilibrium in Pitch Darkness**. Coupling warm… |
| [`L6664`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6664) | `invented_vacuum_wind_shield_parasitic_suppression_gain` | **Theorem 63.4 (`invented_vacuum_wind_shield_parasitic_suppression_gain`)**: **IR-Transparent Convection Wind-Shield Sub-Ambient Depression Amplification**.… |
| [`L6744`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6744) | `invented_cold_sky_nighttime_optimal_power_and_load_matching` | **Theorem 63.5 (`invented_cold_sky_nighttime_optimal_power_and_load_matching`)**… |
| [`L6993`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6993) | `invented_finite_fin_parasitic_bypass_effective_thevenin_conductance` | **Theorem 63.6 (`invented_finite_fin_parasitic_bypass_effective_thevenin_conductance`)**… |
| [`L7135`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7135) | `radSky_peltier_alpha_mul_current` | — |
| [`L7141`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7141) | `radSky_peltier_first_law_core` | — |
| [`L7202`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7202) | `invented_cold_sky_peltier_coupled_first_and_second_law` | **Theorem 63.7 (`invented_cold_sky_peltier_coupled_first_and_second_law`)**… |
| [`L7444`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7444) | `invented_peltier_backaction_open_vs_loaded_plate_warming` | **Theorem 63.8 (`invented_peltier_backaction_open_vs_loaded_plate_warming`)**… |
| [`L7581`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7581) | `invented_thermoradiative_photodiode_dark_power_generation` | **Theorem 63.9 (`invented_thermoradiative_photodiode_dark_power_generation`)**… |
| [`L7826`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7826) | `invented_thermoradiative_midpoint_bias_constructive_witness` | **Theorem 63.10 (`invented_thermoradiative_midpoint_bias_constructive_witness`)**… |
| [`L7953`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7953) | `invented_twenty_four_hour_solar_plus_cold_sky_continuous_harvesting` | **Theorem 63.11 (`invented_twenty_four_hour_solar_plus_cold_sky_continuous_harvesting`)**… |
| [`L8079`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8079) | `invented_nighttime_cold_sky_supercapacitor_dark_charging_conservation` | **Theorem 63.12 (`invented_nighttime_cold_sky_supercapacitor_dark_charging_conservation`)**… |
| [`L8244`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8244) | `tEff_div_lt_div_of_pos_left` | — |
| [`L8262`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8262) | `tEff_powF_nonneg` | — |
| [`L8266`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8266) | `tEff_powF_pos` | — |
| [`L8270`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8270) | `tEff_powF_succ_le` | — |
| [`L8277`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8277) | `tEff_powF_le_one` | — |
| [`L8282`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8282) | `tEff_powF_succ_lt_one` | — |
| [`L8301`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8301) | `tEff_ensExpect_congr` | — |
| [`L8306`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8306) | `tEff_ensExpect_zero` | — |
| [`L8313`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8313) | `tEff_ensExpect_add` | — |
| [`L8322`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8322) | `tEff_ensExpect_sub` | — |
| [`L8331`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8331) | `tEff_ensExpect_const_mul` | — |
| [`L8340`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8340) | `tEff_ensExpect_cap_energy` | — |
| [`L8349`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8349) | `tEff_finSum_four` | — |
| [`L8361`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8361) | `tEff_cayley_contraction_identity` | Exact implicit-midpoint Cayley contraction identity: `1 - ((2 C - dt G) / (2 C + dt G))² = (4 · ((2 C) · (dt G))) / (2 C + dt G)²`, establishing… |
| [`L8387`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8387) | `tEff_sq_dual_port_step` | Pointwise quadratic expansion of the dual-port implicit-midpoint voltage update `v1 = rho · v0 + alpha · (i_w + i_c)`. |
| [`L8414`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8414) | `tEff_ensExpect_dual_port_sq` | Second-moment propagation across any uncorrelated three-term linear combination `y(s) = a · v0(s) + b · (iw(s) + ic(s))`. |
| [`L8444`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8444) | `tEff_zero_dt_error_fdt_cancellation` | Exact step-size-invariant Fluctuation-Dissipation algebraic cancellation: `((C / 2) · ((2 dt) / D)²) · ((2 W) / dt) = (1 - (N / D)²) · (W / (2 G_tot))` with… |
| [`L8512`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8512) | `invented_passive_warm_damping_equipartition_trap` | **Theorem 64.1 (`invented_passive_warm_damping_equipartition_trap`)**: **The Passive Warm-Resistor Damping Noise Trap (`E_steady = k_B T_amb / 2`)**: Adding… |
| [`L8606`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8606) | `invented_cold_damping_implicit_midpoint_kcl_cayley_contraction` | **Theorem 64.2 (`invented_cold_damping_implicit_midpoint_kcl_cayley_contraction`)**… |
| [`L8722`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8722) | `invented_cold_damped_implicit_midpoint_variance_evolution` | **Theorem 64.3 (`invented_cold_damped_implicit_midpoint_variance_evolution`)**… |
| [`L8805`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8805) | `invented_constructive_four_point_rademacher_nyquist_realization` | **Theorem 64.4 (`invented_constructive_four_point_rademacher_nyquist_realization`)**… |
| [`L8896`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8896) | `invented_room_temperature_cold_damping_subthermal_noise_cooling` | **Theorem 64.5 (`invented_room_temperature_cold_damping_subthermal_noise_cooling`)**… |
| [`L8977`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8977) | `invented_zero_kelvin_noiseless_port_arbitrary_cryogenic_floor_approach` | **Theorem 64.6 (`invented_zero_kelvin_noiseless_port_arbitrary_cryogenic_floor_approach`)**… |
| [`L9050`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9050) | `invented_cold_damping_multi_step_geometric_cooling` | **Theorem 64.7 (`invented_cold_damping_multi_step_geometric_cooling`)**: **Multi-Step Geometric Cooling Convergence Across `K` Implicit-Midpoint Steps**: For… |
| [`L9134`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9134) | `invented_lossless_transmission_line_wave_port_radiative_cold_damper` | **Theorem 64.8 (`invented_lossless_transmission_line_wave_port_radiative_cold_damper`)**… |
| [`L9220`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9220) | `invented_capacitive_differentiator_feedback_loop_conductance_synthesis` | **Theorem 64.9 (`invented_capacitive_differentiator_feedback_loop_conductance_synthesis`)**… |
| [`L9293`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9293) | `invented_capacitive_feedback_active_cold_damper_snr_and_cooling` | **Theorem 64.10 (`invented_capacitive_feedback_active_cold_damper_snr_and_cooling`)**… |
| [`L9404`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9404) | `invented_cold_damping_clausius_entropy_export_compliance` | **Theorem 64.11 (`invented_cold_damping_clausius_entropy_export_compliance`)**… |
| [`L9596`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9596) | `invented_active_benchtop_cold_damper_dc_bias_second_law_closure` | **Theorem 64.12 (`invented_active_benchtop_cold_damper_dc_bias_second_law_closure`)**… |
| [`L9806`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9806) | `guill_div_scale_left` | — |
| [`L9811`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9811) | `guill_div_div_two` | — |
| [`L9820`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9820) | `guill_sq_div_two_mul` | — |
| [`L9851`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9851) | `guill_nat_zero` | — |
| [`L9853`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9853) | `guill_nat_one` | — |
| [`L9857`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9857) | `guill_nat_two` | — |
| [`L9861`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9861) | `guill_nat_three` | — |
| [`L9865`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9865) | `guill_nat_four` | — |
| [`L9869`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9869) | `guill_nat_add` | — |
| [`L9875`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9875) | `guill_nat_mul` | — |
| [`L9883`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9883) | `guill_nat_pos` | — |
| [`L9889`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9889) | `guill_nat_ne_zero` | — |
| [`L9892`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9892) | `guill_nat_nonneg` | — |
| [`L9896`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9896) | `guill_nat_lt` | — |
| [`L9908`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9908) | `guill_z_pos` | — |
| [`L9912`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9912) | `guill_z_neg` | — |
| [`L9916`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9916) | `guill_z_add` | — |
| [`L9921`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9921) | `guill_z_sub` | — |
| [`L9932`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9932) | `guill_nat_mul_z` | — |
| [`L9937`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9937) | `guill_z_eq` | — |
| [`L9956`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9956) | `guill_grounded_rc_midpoint_identities` | Exact implicit-midpoint grounded `RC` error-contraction identity: if `C * (v1 - v0) = dt * (G * (V_in - (v1 + v0) / 2))`, then… |
| [`L10016`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10016) | `invented_passive_grounded_rc_no_voltage_boost_nogo` | **Theorem 65.1 (`invented_passive_grounded_rc_no_voltage_boost_nogo`)**: **Grounded `RC` Maximum-Principle & Polarity-Inversion No-Go Theorem**: For any… |
| [`L10069`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10069) | `invented_two_stage_grounded_rc_ladder_maximum_principle_nogo` | **Theorem 65.2 (`invented_two_stage_grounded_rc_ladder_maximum_principle_nogo`)**… |
| [`L10186`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10186) | `guill_shifted_sq_complement` | Exact shifted-square algebraic identity: `sq (v - V_in) + v * (2 * V_in - v) = sq V_in`. |
| [`L10212`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10212) | `guill_two_vin_sub_sq` | Exact parabola sign identity: `(2 * V_in) * v - sq v = v * (2 * V_in - v)`. |
| [`L10226`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10226) | `invented_single_stage_passive_lc_shifted_circle_invariant` | **Theorem 65.3 (`invented_single_stage_passive_lc_shifted_circle_invariant`)**: For ANY variable-timestep (`dt : Nat → F`) implicit-midpoint trajectory of a… |
| [`L10302`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10302) | `invented_single_stage_passive_lc_two_vin_ceiling` | **Theorem 65.4 (`invented_single_stage_passive_lc_two_vin_ceiling`)**… |
| [`L10411`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10411) | `guill_two_stage_lc_step_energy_conservation` | Exact per-step First-Law energy balance for `guill_TwoStageGroundedLCLadderStep`: `ΔE_total = V_in * (C1 * (v1_1 - v1_0) + C2 * (v2_1 - v2_0))`. |
| [`L10460`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10460) | `invented_two_stage_grounded_lc_ladder_exact_energy_conservation` | **Theorem 65.5 (`invented_two_stage_grounded_lc_ladder_exact_energy_conservation`)**… |
| [`L10564`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10564) | `guill_qVin_zero` | — |
| [`L10568`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10568) | `guill_qVin_pos_form` | — |
| [`L10573`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10573) | `guill_qVin_neg_form` | — |
| [`L10578`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10578) | `guill_qVin_gt_nat_mul` | — |
| [`L10590`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10590) | `guill_qVin_gt_frac_mul` | — |
| [`L10614`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10614) | `guill_qVin_lt_neg_vin` | — |
| [`L10629`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10629) | `guill_qVin_diff_over_two` | — |
| [`L10656`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10656) | `guill_qVin_mid_over_two` | — |
| [`L10677`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10677) | `guill_dt_mul_sub_zdiv` | — |
| [`L10759`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10759) | `invented_unswitched_two_stage_grounded_lc_fast_three_step_breakout_and_three_vin` | **Theorem 65.6 (`invented_unswitched_two_stage_grounded_lc_fast_three_step_breakout_and_three_vin`)**… |
| [`L10834`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10834) | `invented_unswitched_two_stage_grounded_lc_exceeds_two_vin_and_inverts_polarity` | **Theorem 65.7 (`invented_unswitched_two_stage_grounded_lc_exceeds_two_vin_and_inverts_polarity`)**… |
| [`L10929`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10929) | `guill_whip_step_charge_conservation` | Exact charge invariance across any `guill_TwoCapLCWhipStep`. |
| [`L10936`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10936) | `guill_whip_step_energy_conservation` | Exact First-Law electromagnetic energy invariance across any `guill_TwoCapLCWhipStep` (resolving the Two-Capacitor Paradox with ZERO dissipative loss!). |
| [`L10970`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10970) | `invented_passive_tapered_lc_tsunami_whip_voltage_multiplication` | **Theorem 65.8 (`invented_passive_tapered_lc_tsunami_whip_voltage_multiplication`)**… |
| [`L11146`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11146) | `invented_tsunami_whip_three_regimes_cradle_boost_and_bounce` | **Theorem 65.9 (`invented_tsunami_whip_three_regimes_cradle_boost_and_bounce`)**… |
| [`L11210`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11210) | `guill_taper_three_to_one_ratios` | — |
| [`L11227`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11227) | `guill_bernoulli_three_halves` | — |
| [`L11293`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11293) | `invented_passive_diode_tsunami_cascade_unbounded_voltage_gain` | **Theorem 65.10 (`invented_passive_diode_tsunami_cascade_unbounded_voltage_gain`)**… |
| [`L11382`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11382) | `invented_passive_diode_tsunami_cascade_energy_accounting` | **Theorem 65.11 (`invented_passive_diode_tsunami_cascade_energy_accounting`)**… |
| [`L11517`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11517) | `invented_guillemin_passive_transformerless_boost_trilogy_synthesis` | **Theorem 65.12 (`invented_guillemin_passive_transformerless_boost_trilogy_synthesis`)**… |
| [`L11587`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11587) | `guill_two_stage_lc_graph_kcl_and_energy` | Zero-axiom KCL & Tellegen energy-balance certificate on `guill_twoStageLCGraph`: matching node currents satisfy `divergence guill_twoStageLCGraph i v = 0` at… |
| [`L11643`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11643) | `ptSym_sub_div_eq_div_of_mul_eq` | — |
| [`L11676`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11676) | `ptSym_sq_sub_add_two_mul` | — |
| [`L11765`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11765) | `ptSym_secularElimination` | Secular determinant elimination for any coupled gain-loss KVL solution: eliminating `(Irx_re, Irx_im)` proves both real and imaginary parts of the 2×2 secular… |
| [`L11950`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11950) | `ptSym_ptTellegenActiveReactive` | Complex Tellegen active & reactive power balance across any `PT`-symmetric coupled 2-coil KVL state: 1. Active power generated by `-R_0` equals active power… |
| [`L12103`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12103) | `invented_passive_fixed_freq_wpt_kvl_and_power_law` | **Flagship Theorem 66.1 (`invented_passive_fixed_freq_wpt_kvl_and_power_law`)**: Exact 2-coil quadrature KVL solution and delivered load-power formula for a… |
| [`L12165`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12165) | `invented_passive_fixed_freq_wpt_distance_detuning_collapse` | **Flagship Theorem 66.2 (`invented_passive_fixed_freq_wpt_distance_detuning_collapse`)**: Passive Fixed-Frequency Wireless Power Distance-Detuning Collapse… |
| [`L12249`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12249) | `invented_pt_symmetry_coupled_coil_operator_invariance` | **Flagship Theorem 66.3 (`invented_pt_symmetry_coupled_coil_operator_invariance`)**: Exact Parity-Time (`PT`) Symmetry Invariance of Gain-Loss Coupled Coils… |
| [`L12334`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12334) | `invented_pt_saturable_gain_automatic_balance_clamping` | **Flagship Theorem 66.4 (`invented_pt_saturable_gain_automatic_balance_clamping`)**: Zero-Microcontroller Automatic Gain-Loss Clamping: Whenever a general… |
| [`L12363`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12363) | `invented_pt_reflected_zpa_distance_invariant_input_resistance` | **Flagship Theorem 66.5 (`invented_pt_reflected_zpa_distance_invariant_input_resistance`)**: Zero-Phase-Angle (`ZPA`) Self-Tuning Reflected Input Resistance… |
| [`L12404`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12404) | `invented_pt_symmetric_unbroken_current_magnitude_lock` | **Flagship Theorem 66.6 (`invented_pt_symmetric_unbroken_current_magnitude_lock`)**: Unbroken `PT`-Symmetric Regime (`R_0 ≤ X_m`… |
| [`L12485`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12485) | `invented_pt_symmetric_wireless_power_distance_invariant_transfer` | **Flagship Theorem 66.7 (`invented_pt_symmetric_wireless_power_distance_invariant_transfer`)**: 100% Distance-Invariant Wireless Power & Efficiency Across the… |
| [`L12560`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12560) | `invented_generalized_asymmetric_pt_distance_invariant_efficiency` | **Flagship Theorem 66.8 (`invented_generalized_asymmetric_pt_distance_invariant_efficiency`)**: Asymmetric `Tx`/`Rx` Coil-Loss Generalization… |
| [`L12700`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12700) | `invented_pt_exceptional_point_bifurcation_and_broken_phase_decay` | **Flagship Theorem 66.9 (`invented_pt_exceptional_point_bifurcation_and_broken_phase_decay`)**: Exceptional-Point (`EP`) Bifurcation (`X_m = R_0`) &… |
| [`L12921`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12921) | `invented_pt_vs_passive_multi_fold_airgap_sweep_superiority` | **Flagship Theorem 66.10 (`invented_pt_vs_passive_multi_fold_airgap_sweep_superiority`)**: Multi-Fold (`2×–10×`) Variable Air-Gap Coupling Sweep… |
| [`L13074`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13074) | `invented_pt_instantaneous_reactive_energy_exchange_and_kvl_synthesis` | **Flagship Theorem 66.11 (`invented_pt_instantaneous_reactive_energy_exchange_and_kvl_synthesis`)**: Zero-Capacitor-Bank Self-Cancelling Reactive Power… |
| [`L13131`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13131) | `negFst_neg_of_mul_neg_right` | Helper (`negFst_neg_of_mul_neg_right`): `a * b < 0` and `0 < b` imply `a < 0`. |
| [`L13138`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13138) | `negFst_inv_neg` | Helper (`negFst_inv_neg`): `inv (-a) = -(inv a)` for `a ≠ 0`. |
| [`L13151`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13151) | `negFst_div_div_cancel_left` | Helper (`negFst_div_div_cancel_left`): `a / (a / b) = b` for `a ≠ 0`, `b ≠ 0`. |
| [`L13193`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13193) | `negFst_passive_shunt_cleared_identity` | Helper (`negFst_passive_shunt_cleared_identity`): `(B_C(w) + B_L(w)) * (w * L_p) = sq w * (L_p * C_par) - 1` for `w ≠ 0`, `L_p ≠ 0`. |
| [`L13216`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13216) | `invented_passive_inductor_single_frequency_cancellation_only` | **Theorem 67.1 (`invented_passive_inductor_single_frequency_cancellation_only`)**: **Passive Single-Frequency Shunt Susceptance Cancellation Barrier**… |
| [`L13295`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13295) | `invented_passive_series_capacitor_single_frequency_inductance_cancellation_only` | **Theorem 67.2 (`invented_passive_series_capacitor_single_frequency_inductance_cancellation_only`)**… |
| [`L13347`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13347) | `invented_linvill_crosscoupled_nic_synthesizes_negative_capacitance_and_inductance` | **Theorem 67.3 (`invented_linvill_crosscoupled_nic_synthesizes_negative_capacitance_and_inductance`)**… |
| [`L13481`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13481) | `invented_linvill_nic_internal_rail_power_extraction_exact` | **Theorem 67.4 (`invented_linvill_nic_internal_rail_power_extraction_exact`)**… |
| [`L13555`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13555) | `invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure` | **Theorem 67.5 (`invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure`)**… |
| [`L13674`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13674) | `negFst_implicit_midpoint_relaxation_dichotomy` | Universal implicit-midpoint 1st-order relaxation identity and strict stability dichotomy for any autonomous balance… |
| [`L13921`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13921) | `invented_nonfoster_shunt_open_circuit_stability_dichotomy` | **Theorem 67.6 (`invented_nonfoster_shunt_open_circuit_stability_dichotomy`)**… |
| [`L13967`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13967) | `invented_nonfoster_series_short_circuit_stability_dichotomy` | **Theorem 67.7 (`invented_nonfoster_series_short_circuit_stability_dichotomy`)**… |
| [`L13993`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13993) | `invented_ocs_vs_scs_linvill_port_orientation_paradox_resolution` | **Theorem 67.8 (`invented_ocs_vs_scs_linvill_port_orientation_paradox_resolution`)**… |
| [`L14033`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14033) | `negFst_nonfoster_series_secant_diff` | Exact secant factorization for `negFst_nonFosterSeriesReactance`: `X_NF(w2) - X_NF(w1) = (w2 - w1) * (-L_NF - 1 / ((w1 * w2) * C_NF))`. |
| [`L14093`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14093) | `invented_nonfoster_broadband_negative_reactance_slope_violation` | **Theorem 67.9 (`invented_nonfoster_broadband_negative_reactance_slope_violation`)**… |
| [`L14161`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14161) | `invented_nonfoster_broadband_antenna_reactance_exact_all_frequency_cancellation` | **Theorem 67.10 (`invented_nonfoster_broadband_antenna_reactance_exact_all_frequency_cancellation`)**… |
| [`L14302`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14302) | `invented_nonfoster_fast_wave_unit_cell_lyapunov_stability_and_trajectory_conservation` | **Theorem 67.11 (`invented_nonfoster_fast_wave_unit_cell_lyapunov_stability_and_trajectory_conservation`)**… |
| [`L14449`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14449) | `invented_nonfoster_multi_step_dc_rail_trajectory_conservation` | **Theorem 67.12 (`invented_nonfoster_multi_step_dc_rail_trajectory_conservation`)**… |
| [`L14525`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14525) | `negPh_inv_neg_of_neg` | — |
| [`L14540`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14540) | `negPh_div_neg_of_pos_of_neg` | — |
| [`L14545`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14545) | `negPh_div_pos_of_neg_of_neg` | — |
| [`L14556`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14556) | `negPh_sub_one_div` | — |
| [`L14589`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14589) | `negPh_crlhSeriesReactance_factor` | — |
| [`L14594`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14594) | `negPh_crlhShuntSusceptance_factor` | — |
| [`L14600`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14600) | `negPh_crlhReactanceSusceptance_eq_dispSq` | — |
| [`L14610`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14610) | `negPh_balanced_dispSq_eq_nonneg_square` | — |
| [`L14621`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14621) | `negPh_unbalanced_midpoint_dispSq_neg` | — |
| [`L14723`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14723) | `invented_crlh_metamaterial_dirac_gapless_band_closure_iff` | **Flagship Theorem 1 (`invented_crlh_metamaterial_dirac_gapless_band_closure_iff`)**: For a `CRLH` metamaterial with series `(L_R, C_L)` and shunt… |
| [`L14808`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14808) | `invented_balanced_crlh_frequency_independent_bloch_impedance_and_dirac_slope` | **Flagship Theorem 2 (`invented_balanced_crlh_frequency_independent_bloch_impedance_and_dirac_slope`)**: Under the balanced matching condition… |
| [`L14962`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14962) | `invented_left_handed_backward_wave_antiparallel_phase_and_group_velocity` | **Flagship Theorem 3 (`invented_left_handed_backward_wave_antiparallel_phase_and_group_velocity`)**: 1. **Pure Left-Handed `C_L - L_L` Ladder**: For… |
| [`L15089`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15089) | `invented_crlh_left_handed_negative_index_forward_poynting_power_delivery` | **Flagship Theorem 4 (`invented_crlh_left_handed_negative_index_forward_poynting_power_delivery`)**: In the Left-Handed negative-index passband (`0 < w`… |
| [`L15195`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15195) | `negPh_abcd_ext` | — |
| [`L15207`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15207) | `negPh_portState_ext` | — |
| [`L15215`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15215) | `negPh_abcdMul_id_left` | — |
| [`L15227`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15227) | `negPh_abcdMul_id_right` | — |
| [`L15239`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15239) | `negPh_abcdMul_assoc` | — |
| [`L15267`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15267) | `negPh_abcdApply_id` | — |
| [`L15275`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15275) | `negPh_abcdApply_mul` | — |
| [`L15291`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15291) | `negPh_abcdApply_scale` | — |
| [`L15303`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15303) | `negPh_scaleState_mul` | — |
| [`L15309`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15309) | `negPh_scaleState_one` | — |
| [`L15315`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15315) | `negPh_abcdPow_id` | — |
| [`L15321`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15321) | `negPh_abcdPow_succ_right` | — |
| [`L15331`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15331) | `negPh_abcdPow_add` | — |
| [`L15341`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15341) | `negPh_abcdDet_mul` | — |
| [`L15391`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15391) | `negPh_abcdDet_pow_one` | — |
| [`L15401`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15401) | `negPh_abcdPow_eigenstate` | — |
| [`L15426`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15426) | `invented_crlh_zeroth_order_infinite_wavelength_matched_transmission` | **Flagship Theorem 5 (`invented_crlh_zeroth_order_infinite_wavelength_matched_transmission`)**: At the balanced Dirac transition frequency `w0 ≠ 0`… |
| [`L15541`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15541) | `invented_crlh_zeroth_order_resonator_length_independent_eigenmode` | **Flagship Theorem 6 (`invented_crlh_zeroth_order_resonator_length_independent_eigenmode`)**: In classical half-wavelength cavities (`L = λ / 2`), fundamental… |
| [`L15582`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15582) | `invented_pendry_discrete_flat_superlens_abcd_identity` | **Flagship Theorem 7 (`invented_pendry_discrete_flat_superlens_abcd_identity`)**: For ANY Right-Handed discrete cell `T_RH(X, B) = [[1 + X * B, X], [B, 1]]`… |
| [`L15632`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15632) | `invented_pendry_superlens_phase_conjugate_uniqueness_iff` | **Flagship Theorem 8 (`invented_pendry_superlens_phase_conjugate_uniqueness_iff`)**: A candidate Left-Handed metamaterial cell `T_LH(X', B')` annihilates the… |
| [`L15675`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15675) | `invented_pendry_multicell_cascade_evanescent_reconstruction` | **Flagship Theorem 9 (`invented_pendry_multicell_cascade_evanescent_reconstruction`)**: By induction over arbitrary slab thickness `K : Nat` layers and for… |
| [`L15732`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15732) | `negPh_powF_pos` | — |
| [`L15736`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15736) | `negPh_powF_lt_one_succ` | — |
| [`L15761`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15761) | `invented_pendry_evanescent_decay_and_passive_lh_amplification_theorem` | **Flagship Theorem 10 (`invented_pendry_evanescent_decay_and_passive_lh_amplification_theorem`)**: Explicit sub-wavelength evanescent near-field decay &… |
| [`L15928`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15928) | `invented_pendry_veselago_split_slab_double_focus_theorem` | **Flagship Theorem 11 (`invented_pendry_veselago_split_slab_double_focus_theorem`)**: For an object placed `K1 : Nat` Right-Handed layers in front of a… |
| [`L15962`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15962) | `negPh_crlhCellEnergy_nonneg` | — |
| [`L15975`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15975) | `negPh_crlh_single_cell_midpoint_step_balance` | — |
| [`L16067`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16067) | `invented_rh_lh_zero_phase_interconnect_exact_power_conservation` | **Flagship Theorem 12 (`invented_rh_lh_zero_phase_interconnect_exact_power_conservation`)**: First-principles thermodynamic & relativistic-causality… |
| [`L16160`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16160) | `negPh_pendry_rh_lh_inverse_sl2_nof` | Pendry RH * LH = I_2 and SL(2, K) determinant preservation lifted to arbitrary `NonOrderedField K`. |
| [`L16276`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16276) | `walsh_zero_lt_add_two` | — |
| [`L16284`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16284) | `walsh_natToF_pos` | — |
| [`L16289`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16289) | `walsh_natToF_ne_zero` | — |
| [`L16292`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16292) | `walsh_one_lt_natToF_add_two` | — |
| [`L16299`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16299) | `walsh_finSum_const` | — |
| [`L16318`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16318) | `walsh_sq_sub_alt` | — |
| [`L16323`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16323) | `walsh_sub_two_add_cancel` | — |
| [`L16330`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16330) | `walsh_correlator_linear_add` | — |
| [`L16340`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16340) | `walsh_correlator_scale` | — |
| [`L16350`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16350) | `walsh_finSum_four` | — |
| [`L16370`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16370) | `invented_active_standby_battery_exhaustion_vs_zero_quiescent_correlator` | **Flagship Theorem 69.1 (`invented_active_standby_battery_exhaustion_vs_zero_quiescent_correlator`)**: Any active always-on wake-up receiver (LNA + local… |
| [`L16401`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16401) | `invented_n_chip_passive_correlator_subthreshold_voltage_boost` | **Flagship Theorem 69.2 (`invented_n_chip_passive_correlator_subthreshold_voltage_boost`)**: For any `N`-chip bipolar wake-up address `c : Fin N → F`… |
| [`L16431`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16431) | `invented_passive_correlator_subthreshold_feasibility_window` | **Flagship Theorem 69.3 (`invented_passive_correlator_subthreshold_feasibility_window`)**: For every multi-chip length `N = n + 2 ≥ 2` and positive CMOS… |
| [`L16472`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16472) | `invented_walsh_hadamard_four_chip_orthogonality_and_jammer_null` | **Flagship Theorem 69.4 (`invented_walsh_hadamard_four_chip_orthogonality_and_jammer_null`)**: Concrete 4-chip Walsh–Hadamard verification: wake-up code… |
| [`L16541`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16541) | `invented_passive_hadamard_correlator_orthogonal_jammer_zero_response` | **Flagship Theorem 69.5 (`invented_passive_hadamard_correlator_orthogonal_jammer_zero_response`)**: For general `N`-chip orthogonal codes… |
| [`L16576`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16576) | `invented_multi_user_cdma_orthogonal_wakeup_isolation` | **Flagship Theorem 69.6 (`invented_multi_user_cdma_orthogonal_wakeup_isolation`)**: In an `M`-node multi-user IoT / implantable network assigned… |
| [`L16609`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16609) | `invented_passive_correlator_first_law_lagrange_deficit_identity` | **Flagship Theorem 69.7 (`invented_passive_correlator_first_law_lagrange_deficit_identity`)**: Exact First-Law Pythagorean / Lagrange Energy-Redistribution… |
| [`L16683`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16683) | `invented_passive_correlator_first_law_cauchy_schwarz_bound` | **Flagship Theorem 69.8 (`invented_passive_correlator_first_law_cauchy_schwarz_bound`)**: Why passive `N ×` voltage boosting (`v_wake = N · V_chip > V_chip`)… |
| [`L16773`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16773) | `invented_passive_correlator_loaded_gate_charge_sharing_monotonicity` | **Flagship Theorem 69.9 (`invented_passive_correlator_loaded_gate_charge_sharing_monotonicity`)**: Including parasitic CMOS comparator gate capacitance… |
| [`L16923`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16923) | `invented_passive_correlator_loaded_gate_optimal_stage_count` | **Flagship Theorem 69.10 (`invented_passive_correlator_loaded_gate_optimal_stage_count`)**: Optimal Series-Stage Count (`N^\star / s_opt`) & Capacitive… |
| [`L17042`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17042) | `invented_passive_correlator_leakage_hold_window_and_n_squared_power_sensitivity` | **Flagship Theorem 69.11 (`invented_passive_correlator_leakage_hold_window_and_n_squared_power_sensitivity`)**: 1.… |
| [`L17113`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17113) | `invented_zero_quiescent_wakeup_receiver_master_synthesis` | **Flagship Theorem 69.12 (`invented_zero_quiescent_wakeup_receiver_master_synthesis`)**: Complete Zero-Quiescent-Power Wake-Up Receiver Capstone Synthesis… |
