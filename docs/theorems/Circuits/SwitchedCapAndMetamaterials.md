# `FieldLean.Circuits.SwitchedCapAndMetamaterials`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Circuits/SwitchedCapAndMetamaterials.lean`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean)
- **Verified Metrics:** `18,227` lines · `298` public theorems · `203` private theorems · `140` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Module 56: Time-Domain Zobel–Boucherot Constant-Resistance Diplexer & Negative-Resistance Constant-Power-Load (`CPL`) DC Bus Stabilizer

## Public Zero-Axiom Theorems (`298`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L29`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L29) | `m56_eq_sub_of_eq_add_right` | — |
| [`L32`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L32) | `m56_eq_sub_of_eq_add_left` | — |
| [`L35`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L35) | `m56_add_eq_mul_two_of_mid_eq` | — |
| [`L62`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L62) | `m56_bus_kcl_rearrange` | — |
| [`L81`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L81) | `m56_half_sq_nonneg` | — |
| [`L185`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L185) | `invented_cpl_chord_negative_conductance` | **Theorem 56.1 (`invented_cpl_chord_negative_conductance`)**: From the exact non-Taylor hyperbolic constant-power law `v1 * i1 = P_0` and `v2 * i2 = P_0`… |
| [`L251`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L251) | `invented_undamped_lc_cpl_energy_growth` | **Theorem 56.2 (`invented_undamped_lc_cpl_energy_growth`)**: Connecting a negative incremental conductance `-G_cpl < 0` (`di_load_mid = -(G_cpl * δv_mid)`… |
| [`L300`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L300) | `invented_undamped_lc_nonlinear_cpl_destabilization` | **Theorem 56.3 (`invented_undamped_lc_nonlinear_cpl_destabilization`)**: Exact non-Taylor large-signal destabilization theorem for a physical undamped `LC`… |
| [`L412`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L412) | `invented_zobel_time_domain_residual_decoupling` | **Theorem 56.4 (`invented_zobel_time_domain_residual_decoupling`)**: Under Zobel's exact duality balance `L_d = sq R_0 * C_d` (`0 < R_0, 0 < C_d, 0 < dt`)… |
| [`L529`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L529) | `invented_zobel_arbitrary_waveform_memoryless_resistor` | **Theorem 56.5 (`invented_zobel_arbitrary_waveform_memoryless_resistor`)**: **Non-Phasor Arbitrary-Waveform Time-Domain Constant-Resistance Theorem**: Across… |
| [`L590`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L590) | `invented_zobel_diplexer_passive_first_law` | **Theorem 56.6 (`invented_zobel_diplexer_passive_first_law`)**: Exact discrete First-Law energy conservation & passivity identity of the Zobel–Boucherot… |
| [`L635`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L635) | `m56_zobel_rest_polynomial_identity` | Exact rest-response polynomial factorization of a Zobel–Boucherot diplexer (`v_C0 = 0, i_L0 = 0`)… |
| [`L758`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L758) | `invented_zobel_time_domain_constant_resistance_iff` | **Theorem 56.7 (`invented_zobel_time_domain_constant_resistance_iff`)**: **Exact Time-Domain Zobel–Boucherot Necessary & Sufficient Condition (`iff`)**… |
| [`L844`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L844) | `invented_zero_dc_loss_cpl_stabilizer_dc_efficiency` | **Theorem 56.8 (`invented_zero_dc_loss_cpl_stabilizer_dc_efficiency`)**: **100% DC Power Efficiency / Zero Static Damper Dissipation Theorem**: 1. Every DC… |
| [`L905`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L905) | `invented_zero_dc_loss_cpl_bus_lyapunov_stability` | **Theorem 56.9 (`invented_zero_dc_loss_cpl_bus_lyapunov_stability`)**: **Exact Large-Signal Nonlinear CPL Bus Lyapunov Contraction Theorem**: For ANY… |
| [`L1151`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1151) | `invented_zero_dc_loss_cpl_two_step_strict_observability` | **Theorem 56.10 (`invented_zero_dc_loss_cpl_two_step_strict_observability`)**: **Two-Step Discrete LaSalle No-Hidden-Oscillation Theorem**: Across ANY two… |
| [`L1369`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1369) | `invented_zero_dc_loss_cpl_trajectory_contraction` | **Theorem 56.11 (`invented_zero_dc_loss_cpl_trajectory_contraction`)**… |
| [`L1545`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1545) | `invented_dual_zobel_middlebrook_bus_impedance_bound` | **Theorem 56.12 (`invented_dual_zobel_middlebrook_bus_impedance_bound`)**… |
| [`L1731`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1731) | `m57_three_pos` | — |
| [`L1734`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1734) | `m57_three_ne_zero` | — |
| [`L1751`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1751) | `invented_switched_cap_kcl_efficiency_ceiling` | **Theorem 57.1 (Fundamental KCL Charge-Multiplier Efficiency Ceiling for Any Inductorless Switched-Capacitor Converter)**: In periodic steady state… |
| [`L1811`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1811) | `invented_two_cap_fractional_3_over_2_and_2_over_3_gearbox_synthesis` | **Theorem 57.2 (Constructive 2-Flying-Capacitor Reconfigurable `{3/2, 2/3}` Rational Gearbox KCL Charge Ratios & Exact Open-Circuit Voltage Synthesis)** |
| [`L1880`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1880) | `invented_reconfigurable_gearbox_strictly_dominates_fixed_converter_plus_ldo` | **Theorem 57.3 (Gearbox Energy-Savings Dominance Over Fixed Doubler/LDO Topologies)** |
| [`L1935`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1935) | `invented_fibonacci_charge_pump_pos_and_strict_growth` | **Theorem 57.4 (Inductorless Fibonacci Ladder Step-Up Gain Positivity & Strict Exponential Growth)** |
| [`L1960`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L1960) | `invented_ssl_cauchy_schwarz_optimal_capacitor_die_area` | **Theorem 57.5 (Exact Slow-Switching-Limit `SSL` Output Impedance Lower Bound & Cauchy–Schwarz Proportional Silicon Die-Area Optimality Theorem)** |
| [`L2109`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2109) | `invented_skewed_ebd_core_lossless_power_identity` | **Theorem 58.1 (Magnet-Free Skewed-Tap Hybrid Autotransformer Exact Lossless Tellegen Identity)** |
| [`L2133`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2133) | `invented_skewed_ebd_exact_tx_rx_isolation_iff` | **Theorem 58.2 (Exact TX-to-RX Self-Interference Cancellation Equivalence & Antenna VSWR Mismatch Leakage Formula)** |
| [`L2254`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2254) | `invented_skewed_ebd_full_duplex_star_and_universal_pareto_law` | Theorem 58.3 (Simultaneous 4-Port Full-Duplex `STAR` Solution, Complete `V_tx` Cancellation During Active Receive, & The Universal Reciprocal Pareto Law… |
| [`L2502`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2502) | `invented_skewed_ebd_rx_antenna_exact_impedance_match` | **Theorem 58.4 (Exact Antenna Port RX Impedance Match & Zero Reflection)** |
| [`L2584`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2584) | `m59_two_add_two` | — |
| [`L2586`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2586) | `m59_three_pos` | — |
| [`L2589`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2589) | `m59_eight_pos` | — |
| [`L2592`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2592) | `m59_sixteen_pos` | — |
| [`L2595`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2595) | `m59_twentyfour_pos` | — |
| [`L2598`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2598) | `m59_sixtyfour_pos` | — |
| [`L2602`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2602) | `m59_eight_ne_zero` | — |
| [`L2603`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2603) | `m59_sixteen_ne_zero` | — |
| [`L2604`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2604) | `m59_twentyfour_ne_zero` | — |
| [`L2605`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2605) | `m59_sixtyfour_ne_zero` | — |
| [`L2650`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2650) | `m59_four_mul_eq_two_two` | — |
| [`L2665`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2665) | `m59_second_diff_drift_exact` | Exact second finite difference of `m59_opampDrift`: `v_err(t0) - 2 * v_err(t0 + dt) + v_err(t0 + 2*dt) = 2 * alpha2 * dt^2` (both `V_os` AND `alpha1 * t`… |
| [`L2765`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2765) | `invented_standard_two_phase_chopper_ramp_drift_residual` | **Theorem 59.1 (Standard 2-Phase `[+1, -1]` Chopper Leaves Non-Zero Linear Ramp-Drift Bias)**: While conventional 2-phase chopping cancels static offset… |
| [`L2851`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2851) | `invented_palindromic_three_phase_chopper_annihilates_static_and_ramp_drift` | Theorem 59.2 (Invented 3-Phase Palindromic `[+1, -2, +1]` Chopper-CDS Circuit Annihilates Both Static Offset `V_os` AND Linear Ramp Drift `alpha1 * t`… |
| [`L2909`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2909) | `invented_binomial_four_phase_chopper_annihilates_quadratic_drift` | Theorem 59.3 (Invented 4-Phase Binomial `[+1, -3, +3, -1]` Chopper-CDS Circuit Annihilates Static Offset, Linear Ramp Drift, AND Quadratic Thermal-Transient… |
| [`L2999`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L2999) | `invented_palindromic_chopper_noise_variance_tradeoff` | **Theorem 59.4 (Palindromic & Binomial Chopper Thermal-Noise Variance Superiority)**: For uncorrelated per-slot readout noise variance `sigma_sq > 0`: 1.… |
| [`L3178`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3178) | `invented_half_width_dummy_switch_simultaneous_channel_and_overlap_cancellation` | **Theorem 59.5 (Invented Geometric CMOS Half-Width Dummy-Switch Simultaneous Channel-Charge AND Gate-Overlap Clock-Feedthrough Annihilation Theorem)**: Sizing… |
| [`L3231`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3231) | `invented_palindromic_switched_cap_passive_averager_conservation` | **Theorem 59.6 (Passive Switched-Capacitor Palindromic `[1, 2, 1]` Charge-Sharing Averager Exact Conservation & Non-Negative Dissipation)**: Connecting three… |
| [`L3372`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3372) | `invented_hard_switched_half_bridge_coss_loss_exact` | **Theorem 60.1 (Hard-Switched Half-Bridge `R_on`-Independent `C_oss * V_bus^2` Energy Barrier)**: In any hard-switched GaN/SiC half-bridge (`C_oss > 0` on… |
| [`L3413`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3413) | `m60_zvs_deadtime_step_energy_conservation` | Exact discrete First-Law energy balance across any ZVS dead-time resonant commutation step: `ΔE_cap + ΔE_ind = V_ref * C_sw * (v1 - v0)` (zero resistive… |
| [`L3445`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3445) | `invented_symmetric_llc_zvs_exact_deadtime_and_zero_loss` | **Theorem 60.2 (Symmetric LLC / Split-Capacitor Half-Bridge Exact Zero-Loss ZVS Dead-Time Law)**: When `V_ref = V_bus / 2` and `C_sw = 2 * C_oss`, choosing… |
| [`L3477`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3477) | `invented_asymmetric_zvs_energy_threshold_and_exact_deadtime` | Theorem 60.3 (General Asymmetric Half-Bridge / Buck / Active-Clamp Flyback Square-Root-Free ZVS Kinetic Energy Threshold & Exact Rational Dead-Time… |
| [`L3556`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3556) | `invented_zvs_deadtime_mismatch_unique_zero_loss_optimum` | **Theorem 60.4 (ZVS Dead-Time Window Mismatch Penalty — Unique Zero-Loss Optimum)**: Total turn-on switching energy loss across residual capacitive dump… |
| [`L3640`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3640) | `invented_unified_everyday_hardware_system_conservation_and_safety` | **Theorem 60.5 (Capstone Unified Everyday-Hardware Modular Safe-Composition Master Theorem)**: Simultaneously certifies zero harvester backfeed, exact… |
| [`L3745`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3745) | `m61_four_lc_factor` | Reusable factorization `(L * 2) * (2 * (C * V)) = (4 * (L * C)) * V`. |
| [`L3756`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3756) | `m61_sixteen_pos` | — |
| [`L3759`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3759) | `m61_sixteen_ne_zero` | — |
| [`L3822`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3822) | `m61_lti_rail_step_balance` | Single-step First-Law identity for any implicit-midpoint resistive step driving `C_a` from fixed rail `V_rail`… |
| [`L3877`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3877) | `invented_lti_bpsk_polarity_flip_unavoidable_energy_barrier` | **Theorem 61.1 (LTI BPSK Polarity-Flip Unavoidable `2 * C_a * V_0^2` Energy Barrier & Fixed `R_a * C_a` Settling Bottleneck)**: In any passive LTI… |
| [`L3967`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L3967) | `invented_lti_arbitrary_trajectory_bpsk_dissipation_invariance` | **Theorem 61.2 (LTI Arbitrary Variable-Timestep Trajectory BPSK Dissipation Invariance)**: Across ANY `N`-step variable-timestep (`dt : Nat → F`)… |
| [`L4035`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4035) | `m61_pisi_substep_first_law` | Exact discrete First-Law energy balance for any `m61_PISISubStep`: `(E_em(v1, i1) - E_em(v0, i0)) + dt_sub * (R_sw * ((i1 + i0) / 2)^2) = 0`, derived purely… |
| [`L4084`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4084) | `invented_time_switched_pisi_substep_symplectic_conservation` | **Theorem 61.3 (Time-Switched PISI Sub-Step First-Law Passivity & Exact Symplectic Energy Conservation)**: Every implicit-midpoint PISI commutation sub-step… |
| [`L4117`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4117) | `invented_pisi_unique_mna_determinant_and_well_posedness` | **Theorem 61.4 (PISI `2 × 2` Implicit-Midpoint MNA Determinant Positivity & Next-State Uniqueness)**: For ANY `C_a > 0`, `L_flip > 0`, `R_sw ≥ 0`, and… |
| [`L4377`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4377) | `invented_time_switched_pisi_zero_loss_instantaneous_phase_flip` | **Theorem 61.5 (Synchronous Zero-Loss Polarity-Inverting Switched-Inductor `PISI` 2-Step `180°` Phase Flip)**: Briefly closing auxiliary commutation inductor… |
| [`L4426`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4426) | `invented_pisi_unbounded_bode_fano_bandwidth_q_gain` | **Theorem 61.6 (Unbounded Bandwidth-`Q` Multiplication Breaking the LTI Bode–Fano / Chu Ceiling)**: Let `tau_ant := R_a * C_a` be the passive LTI… |
| [`L4486`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4486) | `invented_pisi_parasitic_esr_closed_form_inversion` | **Theorem 61.7 (Damped Parasitic Switch-ESR PISI Closed-Form Solution & Exact `i2 = 0` Zero-Current Turn-Off)**: Even when the commutation switch + inductor… |
| [`L4703`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4703) | `invented_pisi_esr_strictly_beats_lti_bit_flip_loss` | **Theorem 61.8 (Damped Parasitic-ESR PISI Exact Total Top-Up Energy & Unconditional Dominance Over LTI Modulation)**: Following the 2-step damped PISI… |
| [`L4924`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4924) | `invented_time_switched_ook_magnetic_energy_freeze_and_resume` | **Theorem 61.9 (On-Off Keying `OOK` 1-Sub-Step Radiation Extinction, `N_off`-Step Magnetic Freeze & Zero-Preamble Resume)**: At synchronous tuning… |
| [`L4971`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L4971) | `invented_pisi_arbitrary_pam_qam_amplitude_timing_invariance` | **Theorem 61.10 (Multi-Level PAM / QAM Constellation Amplitude-Independent Synchronous Gate Timing)**: Because `sq dt_sub = 4 * (L_flip * C_a)` depends solely… |
| [`L5003`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5003) | `invented_pisi_arbitrary_bitstream_trajectory_conservation` | **Theorem 61.11 (Arbitrary `K`-Bit BPSK Symbol-Stream Trajectory Conservation & Zero Cumulative Ringing)**: Across ANY `K`-symbol BPSK bitstream `b : Nat → F`… |
| [`L5060`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5060) | `invented_pisi_radiating_symbol_hold_and_efficiency_breakthrough` | **Theorem 61.12 (Hybrid Radiating Symbol-Hold + PISI Cycle & Wideband Radiation-Efficiency Breakthrough)**: During each steady radiating/ultrasonic symbol… |
| [`L5220`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5220) | `m62_mul_div_left` | — |
| [`L5251`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5251) | `m62_div_one_div` | — |
| [`L5295`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5295) | `m62_cyclic4_add` | — |
| [`L5328`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5328) | `invented_lti_reciprocal_two_port_zero_gyration_nogo` | **Theorem 62.1 (`invented_lti_reciprocal_two_port_zero_gyration_nogo`)**: **LTI Passive Reciprocity No-Go Contrast**: Any passive linear time-invariant (LTI)… |
| [`L5366`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5366) | `invented_reciprocal_three_port_hybrid_3db_duplexer_ceiling` | **Theorem 62.2 (`invented_reciprocal_three_port_hybrid_3db_duplexer_ceiling`)**: **Universal Reciprocal `3-dB` Duplexer Ceiling (`η_TX + η_RX ≤ 1`)**: In any… |
| [`L5444`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5444) | `m62_packet_energy_step_invariant` | — |
| [`L5450`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5450) | `m62_packet_energy_iter_invariant` | — |
| [`L5457`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5457) | `m62_diff_quad_packet_energy_eval` | — |
| [`L5504`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5504) | `invented_commutated_quadrature_capacitor_packet_energy_invariance` | **Theorem 62.3 (`invented_commutated_quadrature_capacitor_packet_energy_invariance`)**: **Discrete Charge-Packet Capacitor Energy Invariance**: Permuting 4… |
| [`L5566`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5566) | `invented_magnet_free_commutated_capacitor_gyrator_laws` | **Theorem 62.4 (`invented_magnet_free_commutated_capacitor_gyrator_laws`)**… |
| [`L5649`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5649) | `invented_npath_staggered_bank_coherent_gyration_scaling` | **Theorem 62.5 (`invented_npath_staggered_bank_coherent_gyration_scaling`)**: **`N`-Path Staggered Parallel CMOS Bank Coherent Gyration Aggregation**… |
| [`L5696`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5696) | `invented_commutated_gyrator_inductorless_synthetic_inductance` | **Theorem 62.6 (`invented_commutated_gyrator_inductorless_synthetic_inductance`)**… |
| [`L5766`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5766) | `invented_three_gyrator_delta_ring_emergent_circulator_core` | **Theorem 62.7 (`invented_three_gyrator_delta_ring_emergent_circulator_core`)**… |
| [`L5827`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5827) | `m62_circulator_three_source_kcl_iff` | Master constructive existence-and-uniqueness solver for the matched 3-gyrator CMOS circulator under arbitrary simultaneous 3-port Norton excitations… |
| [`L5914`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5914) | `m62_matched_port_power` | — |
| [`L5939`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L5939) | `invented_magnet_free_zero_db_three_port_cmos_circulator` | **Theorem 62.8 (`invented_magnet_free_zero_db_three_port_cmos_circulator`)**… |
| [`L6000`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6000) | `invented_magnet_free_circulator_cyclic_three_port_routing` | **Theorem 62.9 (`invented_magnet_free_circulator_cyclic_three_port_routing`)**: **Exact `Z_3`-Symmetric Unitary Cyclic Wave Routing (`1 → 2 → 3 → 1`)**… |
| [`L6050`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6050) | `invented_simultaneous_full_duplex_star_zero_self_interference` | **Theorem 62.10 (`invented_simultaneous_full_duplex_star_zero_self_interference`)**… |
| [`L6085`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6085) | `invented_magnet_free_cmos_unidirectional_isolator` | **Theorem 62.11 (`invented_magnet_free_cmos_unidirectional_isolator`)**: **Magnet-Free CMOS Unidirectional 2-Port Isolator**: Terminating Port 3 of the… |
| [`L6276`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6276) | `invented_commutated_circulator_switch_loss_and_exact_isolation_tuning` | **Theorem 62.12 (`invented_commutated_circulator_switch_loss_and_exact_isolation_tuning`)**… |
| [`L6587`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6587) | `m62_circulator_lossless_and_gyrator_bridge_nof` | Lossless 3-port circulator & gyrator bridge lifted to arbitrary `NonOrderedField K` with a `GF5` witness. |
| [`L6727`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6727) | `m63_diff_of_fourth_powers` | Exact quartic Stefan-Boltzmann factorization: `T_plate^4 - T_sky^4 = (T_plate - T_sky) * ((T_plate + T_sky) * (T_plate^2 + T_sky^2))`. |
| [`L6760`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6760) | `m63_mul_le_mul_of_nonneg_left` | — |
| [`L6766`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6766) | `m63_mul_le_mul_of_nonneg_right` | — |
| [`L6776`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6776) | `m63_strict_mono_lt_iff` | — |
| [`L6814`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6814) | `invented_kelvin_planck_isothermal_darkness_zero_power_nogo` | **Theorem 63.1 (`invented_kelvin_planck_isothermal_darkness_zero_power_nogo`)**: **Kelvin–Planck Isothermal Single-Bath Darkness No-Go Theorem** (bottom-up… |
| [`L6982`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L6982) | `invented_atmospheric_window_selective_ir_radiative_net_flux` | **Theorem 63.2 (`invented_atmospheric_window_selective_ir_radiative_net_flux`)**… |
| [`L7028`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7028) | `invented_cold_sky_passive_subambient_cooling_equilibrium` | **Theorem 63.3 (`invented_cold_sky_passive_subambient_cooling_equilibrium`)**: **Passive Sub-Ambient Cold-Plate Equilibrium in Pitch Darkness**. Coupling warm… |
| [`L7099`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7099) | `invented_vacuum_wind_shield_parasitic_suppression_gain` | **Theorem 63.4 (`invented_vacuum_wind_shield_parasitic_suppression_gain`)**: **IR-Transparent Convection Wind-Shield Sub-Ambient Depression Amplification**.… |
| [`L7179`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7179) | `invented_cold_sky_nighttime_optimal_power_and_load_matching` | **Theorem 63.5 (`invented_cold_sky_nighttime_optimal_power_and_load_matching`)**… |
| [`L7428`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7428) | `invented_finite_fin_parasitic_bypass_effective_thevenin_conductance` | **Theorem 63.6 (`invented_finite_fin_parasitic_bypass_effective_thevenin_conductance`)**… |
| [`L7570`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7570) | `m63_peltier_alpha_mul_current` | — |
| [`L7576`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7576) | `m63_peltier_first_law_core` | — |
| [`L7637`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7637) | `invented_cold_sky_peltier_coupled_first_and_second_law` | **Theorem 63.7 (`invented_cold_sky_peltier_coupled_first_and_second_law`)**… |
| [`L7879`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L7879) | `invented_peltier_backaction_open_vs_loaded_plate_warming` | **Theorem 63.8 (`invented_peltier_backaction_open_vs_loaded_plate_warming`)**… |
| [`L8016`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8016) | `invented_thermoradiative_photodiode_dark_power_generation` | **Theorem 63.9 (`invented_thermoradiative_photodiode_dark_power_generation`)**… |
| [`L8261`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8261) | `invented_thermoradiative_midpoint_bias_constructive_witness` | **Theorem 63.10 (`invented_thermoradiative_midpoint_bias_constructive_witness`)**… |
| [`L8388`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8388) | `invented_twenty_four_hour_solar_plus_cold_sky_continuous_harvesting` | **Theorem 63.11 (`invented_twenty_four_hour_solar_plus_cold_sky_continuous_harvesting`)**… |
| [`L8514`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8514) | `invented_nighttime_cold_sky_supercapacitor_dark_charging_conservation` | **Theorem 63.12 (`invented_nighttime_cold_sky_supercapacitor_dark_charging_conservation`)**… |
| [`L8675`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8675) | `m64_one_div` | — |
| [`L8737`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8737) | `m64_sq_two` | — |
| [`L8785`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8785) | `m64_div_lt_div_of_pos_left` | — |
| [`L8812`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8812) | `m64_powF_nonneg` | — |
| [`L8816`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8816) | `m64_powF_pos` | — |
| [`L8820`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8820) | `m64_powF_succ_le` | — |
| [`L8827`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8827) | `m64_powF_le_one` | — |
| [`L8832`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8832) | `m64_powF_succ_lt_one` | — |
| [`L8851`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8851) | `m64_ensExpect_congr` | — |
| [`L8856`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8856) | `m64_ensExpect_zero` | — |
| [`L8863`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8863) | `m64_ensExpect_add` | — |
| [`L8872`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8872) | `m64_ensExpect_sub` | — |
| [`L8881`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8881) | `m64_ensExpect_const_mul` | — |
| [`L8890`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8890) | `m64_ensExpect_cap_energy` | — |
| [`L8899`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8899) | `m64_finSum_four` | — |
| [`L8911`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8911) | `m64_cayley_contraction_identity` | Exact implicit-midpoint Cayley contraction identity: `1 - ((2 C - dt G) / (2 C + dt G))² = (4 · ((2 C) · (dt G))) / (2 C + dt G)²`, establishing… |
| [`L8937`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8937) | `m64_sq_dual_port_step` | Pointwise quadratic expansion of the dual-port implicit-midpoint voltage update `v1 = rho · v0 + alpha · (i_w + i_c)`. |
| [`L8964`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8964) | `m64_ensExpect_dual_port_sq` | Second-moment propagation across any uncorrelated three-term linear combination `y(s) = a · v0(s) + b · (iw(s) + ic(s))`. |
| [`L8994`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L8994) | `m64_zero_dt_error_fdt_cancellation` | Exact step-size-invariant Fluctuation-Dissipation algebraic cancellation: `((C / 2) · ((2 dt) / D)²) · ((2 W) / dt) = (1 - (N / D)²) · (W / (2 G_tot))` with… |
| [`L9062`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9062) | `invented_passive_warm_damping_equipartition_trap` | **Theorem 64.1 (`invented_passive_warm_damping_equipartition_trap`)**: **The Passive Warm-Resistor Damping Noise Trap (`E_steady = k_B T_amb / 2`)**: Adding… |
| [`L9156`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9156) | `invented_cold_damping_implicit_midpoint_kcl_cayley_contraction` | **Theorem 64.2 (`invented_cold_damping_implicit_midpoint_kcl_cayley_contraction`)**… |
| [`L9272`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9272) | `invented_cold_damped_implicit_midpoint_variance_evolution` | **Theorem 64.3 (`invented_cold_damped_implicit_midpoint_variance_evolution`)**… |
| [`L9355`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9355) | `invented_constructive_four_point_rademacher_nyquist_realization` | **Theorem 64.4 (`invented_constructive_four_point_rademacher_nyquist_realization`)**… |
| [`L9446`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9446) | `invented_room_temperature_cold_damping_subthermal_noise_cooling` | **Theorem 64.5 (`invented_room_temperature_cold_damping_subthermal_noise_cooling`)**… |
| [`L9527`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9527) | `invented_zero_kelvin_noiseless_port_arbitrary_cryogenic_floor_approach` | **Theorem 64.6 (`invented_zero_kelvin_noiseless_port_arbitrary_cryogenic_floor_approach`)**… |
| [`L9600`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9600) | `invented_cold_damping_multi_step_geometric_cooling` | **Theorem 64.7 (`invented_cold_damping_multi_step_geometric_cooling`)**: **Multi-Step Geometric Cooling Convergence Across `K` Implicit-Midpoint Steps**: For… |
| [`L9684`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9684) | `invented_lossless_transmission_line_wave_port_radiative_cold_damper` | **Theorem 64.8 (`invented_lossless_transmission_line_wave_port_radiative_cold_damper`)**… |
| [`L9770`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9770) | `invented_capacitive_differentiator_feedback_loop_conductance_synthesis` | **Theorem 64.9 (`invented_capacitive_differentiator_feedback_loop_conductance_synthesis`)**… |
| [`L9843`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9843) | `invented_capacitive_feedback_active_cold_damper_snr_and_cooling` | **Theorem 64.10 (`invented_capacitive_feedback_active_cold_damper_snr_and_cooling`)**… |
| [`L9954`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L9954) | `invented_cold_damping_clausius_entropy_export_compliance` | **Theorem 64.11 (`invented_cold_damping_clausius_entropy_export_compliance`)**… |
| [`L10146`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10146) | `invented_active_benchtop_cold_damper_dc_bias_second_law_closure` | **Theorem 64.12 (`invented_active_benchtop_cold_damper_dc_bias_second_law_closure`)**… |
| [`L10364`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10364) | `m65_two_add_one` | — |
| [`L10394`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10394) | `m65_div_scale_left` | — |
| [`L10399`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10399) | `m65_div_div_two` | — |
| [`L10408`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10408) | `m65_sq_div_two_mul` | — |
| [`L10434`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10434) | `m65_pos_of_mul_pos_left` | — |
| [`L10470`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10470) | `m65_nat_zero` | — |
| [`L10472`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10472) | `m65_nat_one` | — |
| [`L10476`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10476) | `m65_nat_two` | — |
| [`L10480`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10480) | `m65_nat_three` | — |
| [`L10484`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10484) | `m65_nat_four` | — |
| [`L10488`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10488) | `m65_nat_add` | — |
| [`L10494`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10494) | `m65_nat_mul` | — |
| [`L10502`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10502) | `m65_nat_pos` | — |
| [`L10508`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10508) | `m65_nat_ne_zero` | — |
| [`L10511`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10511) | `m65_nat_nonneg` | — |
| [`L10515`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10515) | `m65_nat_lt` | — |
| [`L10527`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10527) | `m65_z_pos` | — |
| [`L10531`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10531) | `m65_z_neg` | — |
| [`L10535`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10535) | `m65_z_add` | — |
| [`L10540`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10540) | `m65_z_sub` | — |
| [`L10551`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10551) | `m65_nat_mul_z` | — |
| [`L10556`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10556) | `m65_z_eq` | — |
| [`L10575`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10575) | `m65_grounded_rc_midpoint_identities` | Exact implicit-midpoint grounded `RC` error-contraction identity: if `C * (v1 - v0) = dt * (G * (V_in - (v1 + v0) / 2))`, then… |
| [`L10635`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10635) | `invented_passive_grounded_rc_no_voltage_boost_nogo` | **Theorem 65.1 (`invented_passive_grounded_rc_no_voltage_boost_nogo`)**: **Grounded `RC` Maximum-Principle & Polarity-Inversion No-Go Theorem**: For any… |
| [`L10688`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10688) | `invented_two_stage_grounded_rc_ladder_maximum_principle_nogo` | **Theorem 65.2 (`invented_two_stage_grounded_rc_ladder_maximum_principle_nogo`)**… |
| [`L10805`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10805) | `m65_shifted_sq_complement` | Exact shifted-square algebraic identity: `sq (v - V_in) + v * (2 * V_in - v) = sq V_in`. |
| [`L10831`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10831) | `m65_two_vin_sub_sq` | Exact parabola sign identity: `(2 * V_in) * v - sq v = v * (2 * V_in - v)`. |
| [`L10845`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10845) | `invented_single_stage_passive_lc_shifted_circle_invariant` | **Theorem 65.3 (`invented_single_stage_passive_lc_shifted_circle_invariant`)**: For ANY variable-timestep (`dt : Nat → F`) implicit-midpoint trajectory of a… |
| [`L10921`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L10921) | `invented_single_stage_passive_lc_two_vin_ceiling` | **Theorem 65.4 (`invented_single_stage_passive_lc_two_vin_ceiling`)**… |
| [`L11030`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11030) | `m65_two_stage_lc_step_energy_conservation` | Exact per-step First-Law energy balance for `m65_TwoStageGroundedLCLadderStep`: `ΔE_total = V_in * (C1 * (v1_1 - v1_0) + C2 * (v2_1 - v2_0))`. |
| [`L11079`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11079) | `invented_two_stage_grounded_lc_ladder_exact_energy_conservation` | **Theorem 65.5 (`invented_two_stage_grounded_lc_ladder_exact_energy_conservation`)**… |
| [`L11183`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11183) | `m65_qVin_zero` | — |
| [`L11187`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11187) | `m65_qVin_pos_form` | — |
| [`L11192`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11192) | `m65_qVin_neg_form` | — |
| [`L11197`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11197) | `m65_qVin_gt_nat_mul` | — |
| [`L11209`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11209) | `m65_qVin_gt_frac_mul` | — |
| [`L11233`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11233) | `m65_qVin_lt_neg_vin` | — |
| [`L11248`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11248) | `m65_qVin_diff_over_two` | — |
| [`L11275`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11275) | `m65_qVin_mid_over_two` | — |
| [`L11296`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11296) | `m65_dt_mul_sub_zdiv` | — |
| [`L11378`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11378) | `invented_unswitched_two_stage_grounded_lc_fast_three_step_breakout_and_three_vin` | **Theorem 65.6 (`invented_unswitched_two_stage_grounded_lc_fast_three_step_breakout_and_three_vin`)**… |
| [`L11453`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11453) | `invented_unswitched_two_stage_grounded_lc_exceeds_two_vin_and_inverts_polarity` | **Theorem 65.7 (`invented_unswitched_two_stage_grounded_lc_exceeds_two_vin_and_inverts_polarity`)**… |
| [`L11548`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11548) | `m65_whip_step_charge_conservation` | Exact charge invariance across any `m65_TwoCapLCWhipStep`. |
| [`L11555`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11555) | `m65_whip_step_energy_conservation` | Exact First-Law electromagnetic energy invariance across any `m65_TwoCapLCWhipStep` (resolving the Two-Capacitor Paradox with ZERO dissipative loss!). |
| [`L11589`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11589) | `invented_passive_tapered_lc_tsunami_whip_voltage_multiplication` | **Theorem 65.8 (`invented_passive_tapered_lc_tsunami_whip_voltage_multiplication`)**… |
| [`L11765`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11765) | `invented_tsunami_whip_three_regimes_cradle_boost_and_bounce` | **Theorem 65.9 (`invented_tsunami_whip_three_regimes_cradle_boost_and_bounce`)**… |
| [`L11831`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11831) | `m65_taper_three_to_one_ratios` | — |
| [`L11848`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11848) | `m65_bernoulli_three_halves` | — |
| [`L11912`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L11912) | `invented_passive_diode_tsunami_cascade_unbounded_voltage_gain` | **Theorem 65.10 (`invented_passive_diode_tsunami_cascade_unbounded_voltage_gain`)**… |
| [`L12001`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12001) | `invented_passive_diode_tsunami_cascade_energy_accounting` | **Theorem 65.11 (`invented_passive_diode_tsunami_cascade_energy_accounting`)**… |
| [`L12136`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12136) | `invented_guillemin_passive_transformerless_boost_trilogy_synthesis` | **Theorem 65.12 (`invented_guillemin_passive_transformerless_boost_trilogy_synthesis`)**… |
| [`L12209`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12209) | `m65_two_stage_lc_graph_kcl_and_energy` | Zero-axiom KCL & Tellegen energy-balance certificate on `m65_twoStageLCGraph`: matching node currents satisfy `divergence m65_twoStageLCGraph i v = 0` at… |
| [`L12267`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12267) | `m66_div_eq_div_of_mul_eq` | — |
| [`L12278`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12278) | `m66_sub_div_eq_div_of_mul_eq` | — |
| [`L12308`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12308) | `m66_lt_div_of_mul_lt` | — |
| [`L12317`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12317) | `m66_four_eq_two_add_two` | — |
| [`L12323`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12323) | `m66_four_mul` | — |
| [`L12363`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12363) | `m66_sq_sub_add_two_mul` | — |
| [`L12504`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12504) | `m66_secularElimination` | Secular determinant elimination for any coupled gain-loss KVL solution: eliminating `(Irx_re, Irx_im)` proves both real and imaginary parts of the 2×2 secular… |
| [`L12689`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12689) | `m66_ptTellegenActiveReactive` | Complex Tellegen active & reactive power balance across any `PT`-symmetric coupled 2-coil KVL state: 1. Active power generated by `-R_0` equals active power… |
| [`L12842`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12842) | `invented_passive_fixed_freq_wpt_kvl_and_power_law` | **Flagship Theorem 66.1 (`invented_passive_fixed_freq_wpt_kvl_and_power_law`)**: Exact 2-coil quadrature KVL solution and delivered load-power formula for a… |
| [`L12904`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12904) | `invented_passive_fixed_freq_wpt_distance_detuning_collapse` | **Flagship Theorem 66.2 (`invented_passive_fixed_freq_wpt_distance_detuning_collapse`)**: Passive Fixed-Frequency Wireless Power Distance-Detuning Collapse… |
| [`L12988`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L12988) | `invented_pt_symmetry_coupled_coil_operator_invariance` | **Flagship Theorem 66.3 (`invented_pt_symmetry_coupled_coil_operator_invariance`)**: Exact Parity-Time (`PT`) Symmetry Invariance of Gain-Loss Coupled Coils… |
| [`L13073`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13073) | `invented_pt_saturable_gain_automatic_balance_clamping` | **Flagship Theorem 66.4 (`invented_pt_saturable_gain_automatic_balance_clamping`)**: Zero-Microcontroller Automatic Gain-Loss Clamping: Whenever a general… |
| [`L13102`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13102) | `invented_pt_reflected_zpa_distance_invariant_input_resistance` | **Flagship Theorem 66.5 (`invented_pt_reflected_zpa_distance_invariant_input_resistance`)**: Zero-Phase-Angle (`ZPA`) Self-Tuning Reflected Input Resistance… |
| [`L13143`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13143) | `invented_pt_symmetric_unbroken_current_magnitude_lock` | **Flagship Theorem 66.6 (`invented_pt_symmetric_unbroken_current_magnitude_lock`)**: Unbroken `PT`-Symmetric Regime (`R_0 ≤ X_m`… |
| [`L13224`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13224) | `invented_pt_symmetric_wireless_power_distance_invariant_transfer` | **Flagship Theorem 66.7 (`invented_pt_symmetric_wireless_power_distance_invariant_transfer`)**: 100% Distance-Invariant Wireless Power & Efficiency Across the… |
| [`L13299`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13299) | `invented_generalized_asymmetric_pt_distance_invariant_efficiency` | **Flagship Theorem 66.8 (`invented_generalized_asymmetric_pt_distance_invariant_efficiency`)**: Asymmetric `Tx`/`Rx` Coil-Loss Generalization… |
| [`L13439`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13439) | `invented_pt_exceptional_point_bifurcation_and_broken_phase_decay` | **Flagship Theorem 66.9 (`invented_pt_exceptional_point_bifurcation_and_broken_phase_decay`)**: Exceptional-Point (`EP`) Bifurcation (`X_m = R_0`) &… |
| [`L13660`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13660) | `invented_pt_vs_passive_multi_fold_airgap_sweep_superiority` | **Flagship Theorem 66.10 (`invented_pt_vs_passive_multi_fold_airgap_sweep_superiority`)**: Multi-Fold (`2×–10×`) Variable Air-Gap Coupling Sweep… |
| [`L13813`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13813) | `invented_pt_instantaneous_reactive_energy_exchange_and_kvl_synthesis` | **Flagship Theorem 66.11 (`invented_pt_instantaneous_reactive_energy_exchange_and_kvl_synthesis`)**: Zero-Capacitor-Bank Self-Cancelling Reactive Power… |
| [`L13904`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13904) | `m67_neg_of_mul_neg_right` | Helper (`m67_neg_of_mul_neg_right`): `a * b < 0` and `0 < b` imply `a < 0`. |
| [`L13911`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13911) | `m67_inv_neg` | Helper (`m67_inv_neg`): `inv (-a) = -(inv a)` for `a ≠ 0`. |
| [`L13948`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L13948) | `m67_div_div_cancel_left` | Helper (`m67_div_div_cancel_left`): `a / (a / b) = b` for `a ≠ 0`, `b ≠ 0`. |
| [`L14034`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14034) | `m67_passive_shunt_cleared_identity` | Helper (`m67_passive_shunt_cleared_identity`): `(B_C(w) + B_L(w)) * (w * L_p) = sq w * (L_p * C_par) - 1` for `w ≠ 0`, `L_p ≠ 0`. |
| [`L14057`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14057) | `invented_passive_inductor_single_frequency_cancellation_only` | **Theorem 67.1 (`invented_passive_inductor_single_frequency_cancellation_only`)**: **Passive Single-Frequency Shunt Susceptance Cancellation Barrier**… |
| [`L14136`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14136) | `invented_passive_series_capacitor_single_frequency_inductance_cancellation_only` | **Theorem 67.2 (`invented_passive_series_capacitor_single_frequency_inductance_cancellation_only`)**… |
| [`L14188`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14188) | `invented_linvill_crosscoupled_nic_synthesizes_negative_capacitance_and_inductance` | **Theorem 67.3 (`invented_linvill_crosscoupled_nic_synthesizes_negative_capacitance_and_inductance`)**… |
| [`L14322`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14322) | `invented_linvill_nic_internal_rail_power_extraction_exact` | **Theorem 67.4 (`invented_linvill_nic_internal_rail_power_extraction_exact`)**… |
| [`L14396`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14396) | `invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure` | **Theorem 67.5 (`invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure`)**… |
| [`L14515`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14515) | `m67_implicit_midpoint_relaxation_dichotomy` | Universal implicit-midpoint 1st-order relaxation identity and strict stability dichotomy for any autonomous balance… |
| [`L14762`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14762) | `invented_nonfoster_shunt_open_circuit_stability_dichotomy` | **Theorem 67.6 (`invented_nonfoster_shunt_open_circuit_stability_dichotomy`)**… |
| [`L14808`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14808) | `invented_nonfoster_series_short_circuit_stability_dichotomy` | **Theorem 67.7 (`invented_nonfoster_series_short_circuit_stability_dichotomy`)**… |
| [`L14834`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14834) | `invented_ocs_vs_scs_linvill_port_orientation_paradox_resolution` | **Theorem 67.8 (`invented_ocs_vs_scs_linvill_port_orientation_paradox_resolution`)**… |
| [`L14874`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14874) | `m67_nonfoster_series_secant_diff` | Exact secant factorization for `m67_nonFosterSeriesReactance`: `X_NF(w2) - X_NF(w1) = (w2 - w1) * (-L_NF - 1 / ((w1 * w2) * C_NF))`. |
| [`L14934`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L14934) | `invented_nonfoster_broadband_negative_reactance_slope_violation` | **Theorem 67.9 (`invented_nonfoster_broadband_negative_reactance_slope_violation`)**… |
| [`L15002`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15002) | `invented_nonfoster_broadband_antenna_reactance_exact_all_frequency_cancellation` | **Theorem 67.10 (`invented_nonfoster_broadband_antenna_reactance_exact_all_frequency_cancellation`)**… |
| [`L15143`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15143) | `invented_nonfoster_fast_wave_unit_cell_lyapunov_stability_and_trajectory_conservation` | **Theorem 67.11 (`invented_nonfoster_fast_wave_unit_cell_lyapunov_stability_and_trajectory_conservation`)**… |
| [`L15290`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15290) | `invented_nonfoster_multi_step_dc_rail_trajectory_conservation` | **Theorem 67.12 (`invented_nonfoster_multi_step_dc_rail_trajectory_conservation`)**… |
| [`L15407`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15407) | `m68_mul_pos_of_neg_of_neg` | — |
| [`L15418`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15418) | `m68_inv_neg_of_neg` | — |
| [`L15433`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15433) | `m68_div_neg_of_pos_of_neg` | — |
| [`L15441`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15441) | `m68_div_pos_of_neg_of_neg` | — |
| [`L15487`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15487) | `m68_sub_one_div` | — |
| [`L15540`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15540) | `m68_crlhSeriesReactance_factor` | — |
| [`L15545`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15545) | `m68_crlhShuntSusceptance_factor` | — |
| [`L15551`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15551) | `m68_crlhReactanceSusceptance_eq_dispSq` | — |
| [`L15561`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15561) | `m68_balanced_dispSq_eq_nonneg_square` | — |
| [`L15572`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15572) | `m68_unbalanced_midpoint_dispSq_neg` | — |
| [`L15674`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15674) | `invented_crlh_metamaterial_dirac_gapless_band_closure_iff` | **Flagship Theorem 1 (`invented_crlh_metamaterial_dirac_gapless_band_closure_iff`)**: For a `CRLH` metamaterial with series `(L_R, C_L)` and shunt… |
| [`L15759`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15759) | `invented_balanced_crlh_frequency_independent_bloch_impedance_and_dirac_slope` | **Flagship Theorem 2 (`invented_balanced_crlh_frequency_independent_bloch_impedance_and_dirac_slope`)**: Under the balanced matching condition… |
| [`L15913`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L15913) | `invented_left_handed_backward_wave_antiparallel_phase_and_group_velocity` | **Flagship Theorem 3 (`invented_left_handed_backward_wave_antiparallel_phase_and_group_velocity`)**: 1. **Pure Left-Handed `C_L - L_L` Ladder**: For… |
| [`L16040`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16040) | `invented_crlh_left_handed_negative_index_forward_poynting_power_delivery` | **Flagship Theorem 4 (`invented_crlh_left_handed_negative_index_forward_poynting_power_delivery`)**: In the Left-Handed negative-index passband (`0 < w`… |
| [`L16146`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16146) | `m68_abcd_ext` | — |
| [`L16158`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16158) | `m68_portState_ext` | — |
| [`L16166`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16166) | `m68_abcdMul_id_left` | — |
| [`L16178`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16178) | `m68_abcdMul_id_right` | — |
| [`L16190`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16190) | `m68_abcdMul_assoc` | — |
| [`L16218`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16218) | `m68_abcdApply_id` | — |
| [`L16226`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16226) | `m68_abcdApply_mul` | — |
| [`L16242`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16242) | `m68_abcdApply_scale` | — |
| [`L16254`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16254) | `m68_scaleState_mul` | — |
| [`L16260`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16260) | `m68_scaleState_one` | — |
| [`L16266`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16266) | `m68_abcdPow_id` | — |
| [`L16272`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16272) | `m68_abcdPow_succ_right` | — |
| [`L16282`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16282) | `m68_abcdPow_add` | — |
| [`L16292`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16292) | `m68_abcdDet_mul` | — |
| [`L16342`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16342) | `m68_abcdDet_pow_one` | — |
| [`L16352`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16352) | `m68_abcdPow_eigenstate` | — |
| [`L16377`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16377) | `invented_crlh_zeroth_order_infinite_wavelength_matched_transmission` | **Flagship Theorem 5 (`invented_crlh_zeroth_order_infinite_wavelength_matched_transmission`)**: At the balanced Dirac transition frequency `w0 ≠ 0`… |
| [`L16492`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16492) | `invented_crlh_zeroth_order_resonator_length_independent_eigenmode` | **Flagship Theorem 6 (`invented_crlh_zeroth_order_resonator_length_independent_eigenmode`)**: In classical half-wavelength cavities (`L = λ / 2`), fundamental… |
| [`L16533`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16533) | `invented_pendry_discrete_flat_superlens_abcd_identity` | **Flagship Theorem 7 (`invented_pendry_discrete_flat_superlens_abcd_identity`)**: For ANY Right-Handed discrete cell `T_RH(X, B) = [[1 + X * B, X], [B, 1]]`… |
| [`L16583`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16583) | `invented_pendry_superlens_phase_conjugate_uniqueness_iff` | **Flagship Theorem 8 (`invented_pendry_superlens_phase_conjugate_uniqueness_iff`)**: A candidate Left-Handed metamaterial cell `T_LH(X', B')` annihilates the… |
| [`L16626`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16626) | `invented_pendry_multicell_cascade_evanescent_reconstruction` | **Flagship Theorem 9 (`invented_pendry_multicell_cascade_evanescent_reconstruction`)**: By induction over arbitrary slab thickness `K : Nat` layers and for… |
| [`L16683`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16683) | `m68_powF_pos` | — |
| [`L16687`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16687) | `m68_powF_lt_one_succ` | — |
| [`L16712`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16712) | `invented_pendry_evanescent_decay_and_passive_lh_amplification_theorem` | **Flagship Theorem 10 (`invented_pendry_evanescent_decay_and_passive_lh_amplification_theorem`)**: Explicit sub-wavelength evanescent near-field decay &… |
| [`L16879`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16879) | `invented_pendry_veselago_split_slab_double_focus_theorem` | **Flagship Theorem 11 (`invented_pendry_veselago_split_slab_double_focus_theorem`)**: For an object placed `K1 : Nat` Right-Handed layers in front of a… |
| [`L16913`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16913) | `m68_crlhCellEnergy_nonneg` | — |
| [`L16926`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L16926) | `m68_crlh_single_cell_midpoint_step_balance` | — |
| [`L17018`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17018) | `invented_rh_lh_zero_phase_interconnect_exact_power_conservation` | **Flagship Theorem 12 (`invented_rh_lh_zero_phase_interconnect_exact_power_conservation`)**: First-principles thermodynamic & relativistic-causality… |
| [`L17144`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17144) | `m68_pendry_rh_lh_inverse_sl2_nof` | Pendry RH * LH = I_2 and SL(2, K) determinant preservation lifted to arbitrary `NonOrderedField K`. |
| [`L17262`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17262) | `m69_zero_lt_add_two` | — |
| [`L17273`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17273) | `m69_natToF_nonneg` | — |
| [`L17277`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17277) | `m69_natToF_succ_pos` | — |
| [`L17280`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17280) | `m69_natToF_pos` | — |
| [`L17285`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17285) | `m69_natToF_ne_zero` | — |
| [`L17288`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17288) | `m69_one_lt_natToF_add_two` | — |
| [`L17295`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17295) | `m69_finSum_const` | — |
| [`L17302`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17302) | `m69_finSum_mul_right` | — |
| [`L17396`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17396) | `m69_sq_sub_alt` | — |
| [`L17401`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17401) | `m69_sub_two_add_cancel` | — |
| [`L17408`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17408) | `m69_correlator_linear_add` | — |
| [`L17418`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17418) | `m69_correlator_scale` | — |
| [`L17428`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17428) | `m69_finSum_four` | — |
| [`L17440`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17440) | `m69_sq_neg_one` | — |
| [`L17451`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17451) | `invented_active_standby_battery_exhaustion_vs_zero_quiescent_correlator` | **Flagship Theorem 69.1 (`invented_active_standby_battery_exhaustion_vs_zero_quiescent_correlator`)**: Any active always-on wake-up receiver (LNA + local… |
| [`L17482`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17482) | `invented_n_chip_passive_correlator_subthreshold_voltage_boost` | **Flagship Theorem 69.2 (`invented_n_chip_passive_correlator_subthreshold_voltage_boost`)**: For any `N`-chip bipolar wake-up address `c : Fin N → F`… |
| [`L17512`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17512) | `invented_passive_correlator_subthreshold_feasibility_window` | **Flagship Theorem 69.3 (`invented_passive_correlator_subthreshold_feasibility_window`)**: For every multi-chip length `N = n + 2 ≥ 2` and positive CMOS… |
| [`L17553`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17553) | `invented_walsh_hadamard_four_chip_orthogonality_and_jammer_null` | **Flagship Theorem 69.4 (`invented_walsh_hadamard_four_chip_orthogonality_and_jammer_null`)**: Concrete 4-chip Walsh–Hadamard verification: wake-up code… |
| [`L17622`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17622) | `invented_passive_hadamard_correlator_orthogonal_jammer_zero_response` | **Flagship Theorem 69.5 (`invented_passive_hadamard_correlator_orthogonal_jammer_zero_response`)**: For general `N`-chip orthogonal codes… |
| [`L17657`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17657) | `invented_multi_user_cdma_orthogonal_wakeup_isolation` | **Flagship Theorem 69.6 (`invented_multi_user_cdma_orthogonal_wakeup_isolation`)**: In an `M`-node multi-user IoT / implantable network assigned… |
| [`L17690`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17690) | `invented_passive_correlator_first_law_lagrange_deficit_identity` | **Flagship Theorem 69.7 (`invented_passive_correlator_first_law_lagrange_deficit_identity`)**: Exact First-Law Pythagorean / Lagrange Energy-Redistribution… |
| [`L17764`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17764) | `invented_passive_correlator_first_law_cauchy_schwarz_bound` | **Flagship Theorem 69.8 (`invented_passive_correlator_first_law_cauchy_schwarz_bound`)**: Why passive `N ×` voltage boosting (`v_wake = N · V_chip > V_chip`)… |
| [`L17854`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L17854) | `invented_passive_correlator_loaded_gate_charge_sharing_monotonicity` | **Flagship Theorem 69.9 (`invented_passive_correlator_loaded_gate_charge_sharing_monotonicity`)**: Including parasitic CMOS comparator gate capacitance… |
| [`L18004`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L18004) | `invented_passive_correlator_loaded_gate_optimal_stage_count` | **Flagship Theorem 69.10 (`invented_passive_correlator_loaded_gate_optimal_stage_count`)**: Optimal Series-Stage Count (`N^\star / s_opt`) & Capacitive… |
| [`L18123`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L18123) | `invented_passive_correlator_leakage_hold_window_and_n_squared_power_sensitivity` | **Flagship Theorem 69.11 (`invented_passive_correlator_leakage_hold_window_and_n_squared_power_sensitivity`)**: 1.… |
| [`L18194`](../../../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean#L18194) | `invented_zero_quiescent_wakeup_receiver_master_synthesis` | **Flagship Theorem 69.12 (`invented_zero_quiescent_wakeup_receiver_master_synthesis`)**: Complete Zero-Quiescent-Power Wake-Up Receiver Capstone Synthesis… |
