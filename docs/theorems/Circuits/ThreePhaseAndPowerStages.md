# `FieldLean.Circuits.ThreePhaseAndPowerStages`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Circuits/ThreePhaseAndPowerStages.lean`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean)
- **Verified Metrics:** `19,249` lines · `305` public theorems · `248` private theorems · `240` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Module 44: Emergent `√3`-Free Clarke-Park Three-Phase Power Invariance, Ferraris-Tesla Constant Instantaneous Polyphase Power, Neutral-Wire Elimination, & Synchronous `dq0` Rotating-Field Motor Conservation

## Public Zero-Axiom Theorems (`305`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L38`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L38) | `m44_mul_three` | — |
| [`L50`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L50) | `m44_three_halves_mul_three` | — |
| [`L122`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L122) | `m44_sub_sub_eq_sub_add` | — |
| [`L125`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L125) | `m44_add_sub_assoc` | — |
| [`L128`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L128) | `m44_sub_add_eq_add_sub` | — |
| [`L131`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L131) | `m44_sub_sub_neg` | — |
| [`L150`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L150) | `m44_three_diff_decomp` | — |
| [`L179`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L179) | `m44_bilinear_symm_pair` | — |
| [`L184`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L184) | `m44_clarke_zero_alpha_bilinear` | — |
| [`L232`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L232) | `m44_eisenstein_park_bilinear` | **Universal Eisenstein-Park $\mathbb{Q}(\sqrt{-3})$ Bilinear Composition Identity**: Without requiring `√3 ∈ F`, the `(1, 3)`-weighted bilinear form… |
| [`L313`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L313) | `m44_eisenstein_park_skew` | Companion skew-bilinear Eisenstein-Park identity for quadrature reactive cross-power… |
| [`L409`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L409) | `m44_weighted_ind_axis_step` | Universal weighted discrete inductor / shaft energy-work step lemma (`i_bar = (i1 + i0) / 2`)… |
| [`L488`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L488) | `m44_clarke_mid_sum_bc` | — |
| [`L512`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L512) | `m44_clarke_diff_bc` | — |
| [`L529`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L529) | `emergent_rational_clarke_reconstruction` | **Theorem 44.1 (`emergent_rational_clarke_reconstruction`)**: **Exact `√3`-Free Rational Clarke (`αβ0`) Inverse Reconstruction**: Over ANY `OrderedField F`… |
| [`L561`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L561) | `emergent_rational_clarke_inverse_bijection` | **Theorem 44.2 (`emergent_rational_clarke_inverse_bijection`)**: **Exact Two-Sided Rational Clarke Isomorphism (`F³ ≃ F³`)**: Synthesizing… |
| [`L616`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L616) | `emergent_rational_clarke_power_invariance` | **Theorem 44.3 (`emergent_rational_clarke_power_invariance`)**: **Membraneless GF5 Vortex `√3`-Free Bilinear Instantaneous Three-Phase Power Invariance**: For… |
| [`L719`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L719) | `emergent_rational_clarke_norm_invariance` | **Theorem 44.4 (`emergent_rational_clarke_norm_invariance`)**: **Exact Quadratic `√3`-Free Clarke `L²` Norm & Phase-Sum Square Identity**: For ANY 3-phase… |
| [`L745`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L745) | `emergent_three_phase_neutral_elimination_and_copper_saving` | **Theorem 44.5 (`emergent_three_phase_neutral_elimination_and_copper_saving`)**: **Balanced Zero-Neutral-Current Elimination & Minimum Copper-Loss Theorem**… |
| [`L823`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L823) | `emergent_single_phase_power_pulsation_contrast` | **Theorem 44.6 (`emergent_single_phase_power_pulsation_contrast`)**: **Why Single-Phase AC Suffers $100\%$ Double-Frequency ($2\omega$) Power Pulsation**: For… |
| [`L909`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L909) | `emergent_ferraris_tesla_constant_instantaneous_power` | **Theorem 44.7 (`emergent_ferraris_tesla_constant_instantaneous_power`)**… |
| [`L1071`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1071) | `emergent_rational_park_circle_parametrization` | **Theorem 44.8 (`emergent_rational_park_circle_parametrization`)**… |
| [`L1157`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1157) | `emergent_ferraris_tesla_constructive_waveform_synthesis` | **Theorem 44.9 (`emergent_ferraris_tesla_constructive_waveform_synthesis`)**… |
| [`L1217`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1217) | `emergent_park_dq_power_invariance` | **Theorem 44.10 (`emergent_park_dq_power_invariance`)**… |
| [`L1303`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1303) | `emergent_full_clarke_park_abc_to_dq0_power_invariance` | **Theorem 44.11 (`emergent_full_clarke_park_abc_to_dq0_power_invariance`)**… |
| [`L1336`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1336) | `emergent_park_120deg_rational_cyclic_phase_shift` | **Theorem 44.12 (`emergent_park_120deg_rational_cyclic_phase_shift`)**… |
| [`L1520`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1520) | `m44_sync_motional_back_emf_balance` | — |
| [`L1577`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1577) | `emergent_three_phase_synchronous_machine_conservation` | **Theorem 44.13 (`emergent_three_phase_synchronous_machine_conservation`)**… |
| [`L1734`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1734) | `emergent_synchronous_machine_passive_decay` | **Theorem 44.14 (`emergent_synchronous_machine_passive_decay`)**: **Unforced Shorted-Stator / Free-Shaft Lyapunov Coast-Down Energy Decay**: When all three… |
| [`L1803`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1803) | `emergent_pure_reluctance_motor_torque` | **Theorem 44.15 (`emergent_pure_reluctance_motor_torque`)**: **Magnet-Free Synchronous Reluctance Motor (`SynRM`) Anisotropy Torque Law**: With zero permanent… |
| [`L1834`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1834) | `emergent_synchronous_machine_trajectory_conservation` | **Theorem 44.16 (`emergent_synchronous_machine_trajectory_conservation`)**: **`K`-Step Variable-`dt` Synchronous Rotating-Field Trajectory Conservation**… |
| [`L1897`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1897) | `m45_natToField_nonneg` | Helper (`m45_natToField_nonneg`): `0 ≤ m45_natToField n` for every `n : Nat`. |
| [`L1903`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1903) | `m45_natToField_succ_pos` | Helper (`m45_natToField_succ_pos`): `0 < m45_natToField (n + 1)` for every `n : Nat`, proved directly by induction over `OrderedField F`. |
| [`L1913`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1913) | `m45_natToField_succ_ne_zero` | Helper (`m45_natToField_succ_ne_zero`): `m45_natToField (n + 1) ≠ 0`. |
| [`L1917`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L1917) | `m45_one_lt_natToField_succ_of_one_le` | Helper (`m45_one_lt_natToField_succ_of_one_le`): `1 < m45_natToField (N + 1)` whenever `1 ≤ N`. |
| [`L2006`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2006) | `m45_finSum_const` | Helper (`m45_finSum_const`): Summing constant `c` over `Fin n` yields `m45_natToField n * c`. |
| [`L2084`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2084) | `m45_rail_minus_midpoint` | Helper (`m45_rail_minus_midpoint`): `V_rail - (V_rail + v_prev) / 2 = (V_rail - v_prev) / 2`. |
| [`L2118`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2118) | `m45_rlc_rail_transient_conservation` | Helper (`m45_rlc_rail_transient_conservation`): Across ANY `M`-substep R-L-C midpoint transient driven by constant rail `V_rail`… |
| [`L2190`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2190) | `emergent_single_rail_step_charging_dissipation` | **Theorem 45.1 (`emergent_single_rail_step_charging_dissipation`)**: **Exact Single-Rail-Step Charging Dissipation & R-L-C Independence Law**: Across ANY… |
| [`L2254`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2254) | `m45_uniformStaircase_props` | Helper (`m45_uniformStaircase_props`): `m45_uniformStaircase N V` starts at `0`, ends at `V` at step `N + 1`, and has uniform increment… |
| [`L2273`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2273) | `m45_uniform_loss_collapse` | Helper (`m45_uniform_loss_collapse`): `K_F * ((C * sq (V / K_F)) / 2) = ((C * sq V) / 2) / K_F` for any `K_F ≠ 0`. |
| [`L2309`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2309) | `emergent_adiabatic_uniform_staircase_one_over_N_loss` | **Theorem 45.2 (`emergent_adiabatic_uniform_staircase_one_over_N_loss`)**… |
| [`L2398`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2398) | `m45_pointwise_variance_decomp` | Helper (`m45_pointwise_variance_decomp`): Exact pointwise quadratic completion around mean step increment `mu`… |
| [`L2427`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2427) | `m45_sub_double_add` | Helper (`m45_sub_double_add`): `(A - (B + B)) + B = A - B`. |
| [`L2445`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2445) | `emergent_optimal_adiabatic_staircase_unique_minimum` | **Theorem 45.3 (`emergent_optimal_adiabatic_staircase_unique_minimum`)**… |
| [`L2546`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2546) | `emergent_optimal_adiabatic_staircase_node_voltages_unique` | **Corollary 45.3b (`emergent_optimal_adiabatic_staircase_node_voltages_unique`)**: Any `(N + 1)`-step charging schedule `v_sched` (`v_sched 0 = 0`… |
| [`L2579`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2579) | `m45_boosted_plate_thevenin_energy_identity` | Helper (`m45_boosted_plate_thevenin_energy_identity`): **Boosted-Bottom-Plate Virtual-2Vdd Energy Equivalence**: When `C_fly` (charged to `V_dd`) has its… |
| [`L2610`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2610) | `m45_two_cap_voltage_form_gap` | Helper (`m45_two_cap_voltage_form_gap`): Voltage-form parallel capacitor quadratic gap identity (`0 < C1`, `0 < C2`): if… |
| [`L2724`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2724) | `emergent_flying_capacitor_voltage_doubler_accounting` | **Theorem 45.4 (`emergent_flying_capacitor_voltage_doubler_accounting`)**… |
| [`L2885`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2885) | `emergent_flying_capacitor_multi_cycle_convergence` | **Corollary 45.4b (`emergent_flying_capacitor_multi_cycle_convergence`)**: Across `K` consecutive switched-capacitor voltage-doubler clock cycles obeying… |
| [`L2931`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2931) | `m45_uniformDischargeStaircase_props` | Helper (`m45_uniformDischargeStaircase_props`): `m45_uniformDischargeStaircase N V_dd` starts at `V_dd`, ends at `0` at step `N + 1`, and steps downward by… |
| [`L2975`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L2975) | `emergent_cmos_irreversible_vs_adiabatic_erasure_entropy` | **Theorem 45.5 (`emergent_cmos_irreversible_vs_adiabatic_erasure_entropy`)**… |
| [`L3095`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3095) | `emergent_adiabatic_cmos_full_charge_discharge_cycle` | **Corollary 45.6 (`emergent_adiabatic_cmos_full_charge_discharge_cycle`)**: **Complete `0 → V_dd → 0` Logic-Bit Charge-Reset Cycle Entropy Comparison**… |
| [`L3146`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3146) | `m46_one_ne_neg_one` | — |
| [`L3155`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3155) | `m46_neg_one_ne_zero` | — |
| [`L3239`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3239) | `m46_four_div_two` | — |
| [`L3242`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3242) | `m46_one_sub_two` | — |
| [`L3248`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3248) | `m46_two_sub_four` | — |
| [`L3270`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3270) | `m46_two_sub_sq_sub_four` | — |
| [`L3288`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3288) | `m46_one_sub_half_discriminant` | — |
| [`L3356`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3356) | `m46_abcd_ext` | — |
| [`L3414`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3414) | `emergent_abcd_monoid_and_chain_action` | **Theorem 46.1 (`emergent_abcd_monoid_and_chain_action`)**: ABCD 2-port transfer matrices form a non-commutative associative monoid whose matrix product… |
| [`L3492`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3492) | `abcdDet_mul` | **Theorem 46.2 (`abcdDet_mul`)**: Multiplicative 2x2 Determinant Homomorphism `det(T1 · T2) = det(T1) · det(T2)` over `OrderedField F`. |
| [`L3533`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3533) | `emergent_abcd_sl2_group_structure` | **Theorem 46.3 (`emergent_abcd_sl2_group_structure`)**: **`SL(2, F)` Lie-Group Structure of Reciprocal 2-Ports**: 1. `abcdDet abcdId = 1`, 2.… |
| [`L3583`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3583) | `emergent_abcd_cascade_sl2_closure` | **Theorem 46.4 (`emergent_abcd_cascade_sl2_closure`)**: **`N`-Stage Cascade `SL(2, F)` Closure**: Any finite cascade of `N` reciprocal 2-port stages… |
| [`L3595`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3595) | `emergent_abcd_cascade_det_one` | Unbounded-index corollary of `emergent_abcd_cascade_sl2_closure` (`∀ k, abcdDet (stage k) = 1`). |
| [`L3610`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3610) | `emergent_abcd_symplectic_reciprocity_identity` | **Theorem 46.5 (`emergent_abcd_symplectic_reciprocity_identity`)**… |
| [`L3663`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3663) | `emergent_abcd_det_one_iff_reciprocity` | **Theorem 46.6 (`emergent_abcd_det_one_iff_reciprocity`)**: **Rayleigh-Carson 2-Port Reciprocity IS Symplecticity (`Sp(2, F) = SL(2, F)`)**: A 2-port ABCD… |
| [`L3692`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3692) | `emergent_abcd_open_and_short_circuit_reciprocity` | **Theorem 46.7 (`emergent_abcd_open_and_short_circuit_reciprocity`)**… |
| [`L3745`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3745) | `emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic` | **Theorem 46.8 (`emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic`)**: Series impedances, shunt admittances, and ideal transformers lie in… |
| [`L3787`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3787) | `emergent_two_gyrators_cascade_to_ideal_transformer` | **Theorem 46.9 (`emergent_two_gyrators_cascade_to_ideal_transformer`)**: **Membraneless GF5 Vortex Double-Gyrator Synthesis of an Ideal Transformer**… |
| [`L3835`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3835) | `emergent_gyrator_impossible_from_reciprocal_cascade` | **Theorem 46.10 (`emergent_gyrator_impossible_from_reciprocal_cascade`)**: **Topological No-Go Theorem for Single-Gyrator Synthesis**: No finite `N`-stage… |
| [`L3851`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3851) | `emergent_abcd_t_and_pi_section_symplectic` | **Theorem 46.11 (`emergent_abcd_t_and_pi_section_symplectic`)**… |
| [`L3943`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L3943) | `emergent_lc_cell_closed_form_and_discriminant` | **Theorem 46.12 (`emergent_lc_cell_closed_form_and_discriminant`)**… |
| [`L4047`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L4047) | `emergent_bloch_floquet_bragg_passband_stopband` | **Theorem 46.13 (`emergent_bloch_floquet_bragg_passband_stopband`)**… |
| [`L4215`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L4215) | `emergent_abcd_cayley_hamilton_and_stopband_evanescence` | **Theorem 46.14 (`emergent_abcd_cayley_hamilton_and_stopband_evanescence`)**… |
| [`L4328`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L4328) | `emergent_dual_cl_highpass_metamaterial_band_inversion` | **Theorem 46.15 (`emergent_dual_cl_highpass_metamaterial_band_inversion`)**… |
| [`L4609`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L4609) | `emergent_plasma_and_london_parameters_pos` | **Theorem 47.1a (`emergent_plasma_and_london_parameters_pos`)**: From raw carrier constants `0 < eps0`, `0 < mu0`, `0 < m_e`, `0 < n_e`, `e_chg ≠ 0`, London… |
| [`L4671`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L4671) | `emergent_langmuir_plasma_oscillator_conservation` | **Theorem 47.1b (`emergent_langmuir_plasma_oscillator_conservation`)**: In a zero-magnetic-field (`curl* H = 0`) electron gas obeying Implicit-Midpoint… |
| [`L4709`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L4709) | `emergent_langmuir_collisionless_exact_invariance` | **Theorem 47.1c (`emergent_langmuir_collisionless_exact_invariance`)**: In a collisionless plasma (`eta = 0`), electrostatic + electron kinetic energy is… |
| [`L4750`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L4750) | `emergent_meissner_no_positive_interior_maximum` | **Theorem 47.2a (`emergent_meissner_no_positive_interior_maximum`)**: In a collisionless superconductor (`eta = 0`, spatial step `0 < dx`, `0 < london_sq`)… |
| [`L4788`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L4788) | `emergent_london_meissner_thin_film_symmetric_expulsion` | **Theorem 47.2b (`emergent_london_meissner_thin_film_symmetric_expulsion`)**: For a symmetric superconducting slab exposed on both outer faces (`k = 0` and… |
| [`L4840`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L4840) | `emergent_london_meissner_halfspace_clamped_screening` | **Theorem 47.2c (`emergent_london_meissner_halfspace_clamped_screening`)**: In a semi-infinite / deep-clamped superconducting boundary layer… |
| [`L4909`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L4909) | `emergent_relativistic_plasma_waveguide_dispersion_laws` | **Theorem 47.3 (`emergent_relativistic_plasma_waveguide_dispersion_laws`)**: For any electromagnetic wave mode in a collisionless Drude plasma or hollow… |
| [`L5003`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5003) | `m48_add_div` | — |
| [`L5009`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5009) | `m48_sub_div` | — |
| [`L5015`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5015) | `m48_inv_diff_coboundary` | — |
| [`L5047`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5047) | `omni_thermal_graph_clausius_identity` | **Lemma 48.1 (`omni_thermal_graph_clausius_identity`)**: On any inter-component thermal conduction graph `G_th : CircuitGraph E E_th` with edge Fourier heat… |
| [`L5103`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5103) | `omni_kelvin_peltier_entropy_cancellation` | **Lemma 48.2 (`omni_kelvin_peltier_entropy_cancellation`)**: Under Lord Kelvin's Second Thermoelectric Relation `Π(T) = α_S · T`, reversible Peltier entropy… |
| [`L5120`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5120) | `omni_node_ambient_fourier_clausius_split` | **Lemma 48.3 (`omni_node_ambient_fourier_clausius_split`)**: For any ambient Fourier link `q_amb = dt * (G_amb * (T_ln - T_amb))` (`T_ln ≠ 0`, `T_amb ≠ 0`)… |
| [`L5275`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5275) | `omniphysical_master_first_law_conservation` | **Theorem 48.1 (`omniphysical_master_first_law_conservation`)**: From raw KCL (`discrete_green_gauss` on `G_elec`), inter-node thermal graph divergence… |
| [`L5485`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5485) | `omniphysical_master_isolated_cavity_exact_invariance` | **Theorem 48.2 (`omniphysical_master_isolated_cavity_exact_invariance`)**: In a closed, unforced, adiabatically & radiatively sealed 16-domain 3D enclosure… |
| [`L5527`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5527) | `omniphysical_master_clausius_entropy_decomposition` | **Theorem 48.3a (`omniphysical_master_clausius_entropy_decomposition`)**: Across ALL 16 coupled domains, total universe Clausius entropy production decomposes… |
| [`L5650`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5650) | `omniphysical_master_clausius_second_law` | **Theorem 48.3b (`omniphysical_master_clausius_second_law`)**: Unconditional 16-Domain Emergent Second Law of Thermodynamics… |
| [`L5683`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5683) | `omniphysical_master_forced_gouy_stodola_exergy_and_harvester_bound` | **Theorem 48.4 (`omniphysical_master_forced_gouy_stodola_exergy_and_harvester_bound`)**: Unifying Theorems 48.1 and 48.3 across ALL 16 domains proves: 1.… |
| [`L5737`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5737) | `omniphysical_master_n_step_trajectory_laws` | **Theorem 48.5 (`omniphysical_master_n_step_trajectory_laws`)**: Over ANY finite `N : Nat`-step horizon of chained 16-domain `OmniPhysicalMasterStep`… |
| [`L5971`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L5971) | `omni_coupled_w01_unified_em_conservation` | **Cross-Module Coupling Lemma (`omni_coupled_w01_unified_em_conservation`)**: Combines the `W01` nonlinear electromagnetic network step… |
| [`L6139`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L6139) | `m49_div_le_div_of_nonneg_right` | — |
| [`L6208`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L6208) | `m49_stepDenom_pos` | Positivity of `m49_stepDenom R L C dt = 4·L·C + 2·R·C·dt + dt²` for `R ≥ 0, L > 0, C > 0, dt > 0`. |
| [`L6220`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L6220) | `m49_rlc_step_energy_identity` | Exact single-step discrete First-Law / Poynting power balance for any implicit-midpoint `R-L-C` step. |
| [`L6266`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L6266) | `m49_rlc_step_scaled_equations` | Linear system elimination lemma: every solution `(v₁, i₁)` of `m49_IsRLCMidpointStep` satisfies the exact denominator-scaled update equations without division. |
| [`L6504`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L6504) | `m49_rlc_step_unique` | Uniqueness: when `m49_stepDenom R L C dt ≠ 0`, any implicit-midpoint solution equals `(m49_nextV ..., m49_nextI ...)`. |
| [`L6515`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L6515) | `m49_rlc_step_exists` | Existence: when `m49_stepDenom R L C dt ≠ 0`, `(m49_nextV ..., m49_nextI ...)` satisfies both implicit-midpoint `R-L-C` branch equations identically. |
| [`L6802`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L6802) | `m49_rlc_step_iff` | Exact equivalence between the implicit-midpoint `R-L-C` branch equations and the closed-form rational transition map `(m49_nextV, m49_nextI)`. |
| [`L6818`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L6818) | `m49_two_steps_const_drive_from_zero` | Closed-form two-step trajectory from rest `(v₀ = 0, i₀ = 0)` under constant drive `V_drv` for arbitrary `(R, L, C, dt)` with `D = m49_stepDenom R L C dt ≠ 0`… |
| [`L6959`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L6959) | `m49_resonant_two_steps_const_drive` | Specialization of `m49_two_steps_const_drive_from_zero` at resonant self-timing `dt² = 4·L·C`: since `D = 8·L·C + 2·R·C·dt = 2·dt·(dt + R·C)`, ANY constant… |
| [`L7058`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7058) | `m49_two_step_cauchy_variance` | 2-point Cauchy-Schwarz / variance identity over any `OrderedField F`: `a² + b² = ((a + b)² + (a - b)²) / 2`, written division-by-2 cleanly as… |
| [`L7082`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7082) | `invented_deadbeat_rlc_midpoint_well_posed_and_energy_conserving` | **Theorem 49.1 (`invented_deadbeat_rlc_midpoint_well_posed_and_energy_conserving`)**: For every series `R-L-C` power rail with `0 ≤ R`, `0 < L`, `0 < C`… |
| [`L7106`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7106) | `invented_deadbeat_hotplug_single_step_overshoot_and_residual_current` | **Theorem 49.2 (`invented_deadbeat_hotplug_single_step_overshoot_and_residual_current`)**: **The Direct Hot-Plug Overshoot & Trapped-Current Catastrophe**… |
| [`L7181`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7181) | `invented_deadbeat_naive_half_bus_resistive_shortfall` | **Theorem 49.3 (`invented_deadbeat_naive_half_bus_resistive_shortfall`)**… |
| [`L7218`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7218) | `invented_deadbeat_resistive_two_step_exact_settling` | **Theorem 49.4 (`invented_deadbeat_resistive_two_step_exact_settling`)**… |
| [`L7335`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7335) | `invented_deadbeat_arc_free_contactor_closure_equilibrium` | **Theorem 49.5 (`invented_deadbeat_arc_free_contactor_closure_equilibrium`)**: **Zero-Arc / Zero-Bounce Main Contactor & Bypass-FET Handover Theorem**: Once… |
| [`L7372`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7372) | `invented_deadbeat_universal_two_tap_exact_settling` | **Theorem 49.6 (`invented_deadbeat_universal_two_tap_exact_settling`)**: **Universal Arbitrary-`dt` Two-Tap Rational Deadbeat Synthesis Theorem**: For **ANY**… |
| [`L7556`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7556) | `invented_deadbeat_resonant_single_tap_collapse_iff` | **Theorem 49.7 (`invented_deadbeat_resonant_single_tap_collapse_iff`)**: **Necessary & Sufficient Single-Tap Collapse Theorem**: The universal two-tap… |
| [`L7667`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7667) | `invented_deadbeat_precharge_exact_energy_accounting` | **Theorem 49.8 (`invented_deadbeat_precharge_exact_energy_accounting`)**: **Exact Two-Step Precharge Energy Conservation & Closed-Form Power Budget**: Along… |
| [`L7756`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7756) | `invented_deadbeat_precharge_halves_dissipation` | **Theorem 49.9 (`invented_deadbeat_precharge_halves_dissipation`)**… |
| [`L7861`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7861) | `invented_deadbeat_precharge_universal_no_overshoot_under_lc_mismatch` | **Theorem 49.10 (`invented_deadbeat_precharge_universal_no_overshoot_under_lc_mismatch`)**… |
| [`L7984`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L7984) | `invented_deadbeat_precharge_tolerance_residual_energy_bound` | **Theorem 49.11 (`invented_deadbeat_precharge_tolerance_residual_energy_bound`)**… |
| [`L8197`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8197) | `invented_deadbeat_precharge_resistance_mismatch_quadratic_energy` | **Theorem 49.12 (`invented_deadbeat_precharge_resistance_mismatch_quadratic_energy`)**: **Parasitic-ESR & Contact-Resistance Mismatch Theorem**: At resonant… |
| [`L8352`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8352) | `m50_lt_of_mul_pos_left` | — |
| [`L8398`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8398) | `m50_lt_of_sq_lt_sq` | — |
| [`L8420`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8420) | `m50_cumTrajectorySum_nonneg` | — |
| [`L8427`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8427) | `m50_lagrange_bregman_poly` | **Core Lagrange-Bregman Polynomial Identity**: `(C1 * v1² + C2 * v2²) * (C1 + C2) - (C1 * v1 + C2 * v2)² = (C1 * C2) * (v1 - v2)²`. |
| [`L8547`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8547) | `m50_packEnergy_equal_voltage` | — |
| [`L8552`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8552) | `m50_packCharge_equal_voltage` | — |
| [`L8557`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8557) | `m50_bregman_loss_pos` | — |
| [`L8567`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8567) | `m50_pack_energy_minus_eq_energy` | — |
| [`L8616`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8616) | `m50_resistive_step_charge_and_first_law` | — |
| [`L8669`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8669) | `invented_resistive_battery_balancer_unavoidable_bregman_loss` | **Flagship Theorem 1 (`invented_resistive_battery_balancer_unavoidable_bregman_loss`)**: Fundamental Irreversible Bregman Loss of Any Passive /… |
| [`L8745`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8745) | `invented_general_convex_nernst_gibbs_bregman_balancing_loss` | **Flagship Theorem 2 (`invented_general_convex_nernst_gibbs_bregman_balancing_loss`)**: Nonlinear Convex Nernst-Gibbs Bregman Mixing Theorem (Zero… |
| [`L8783`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8783) | `invented_series_charge_conserving_equalizer_impossibility` | **Flagship Theorem 3 (`invented_series_charge_conserving_equalizer_impossibility`)**: Topological No-Go Theorem (**Theorem A**): NO 2-terminal… |
| [`L8863`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L8863) | `invented_zcs_inductive_shuttle_bregman_kinetic_capture` | **Flagship Theorem 4 (`invented_zcs_inductive_shuttle_bregman_kinetic_capture`)**: Exact Differential Kinetic Capture & Pack-Bus ZCS Recovery: 1. Any… |
| [`L9048`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9048) | `m50_zero_mul_factor` | — |
| [`L9059`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9059) | `m50_cramer_skew` | Universal 2x2 skew-symmetric Cramer elimination lemma (`Init`-only, zero division): From `a * x + b * y = r1` and `c * y = b * x + r2`, eliminates to… |
| [`L9148`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9148) | `m50_phaseDenom_pos` | — |
| [`L9159`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9159) | `m50_phase1_first_law` | — |
| [`L9190`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9190) | `m50_phase2_first_law` | — |
| [`L9217`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9217) | `m50_zcs_cycle_first_law` | Full-cycle energy conservation of any ZCS buck-boost shuttle cycle (`p2.i_pk = p1.i_pk`, `p2.i_end = 0`) for general `R_sw`… |
| [`L9263`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9263) | `m50_zcsShuttleStep_first_law` | — |
| [`L9282`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9282) | `invented_buck_boost_zcs_shuttle_exact_mna_and_conservation` | **Flagship Theorem 5 (`invented_buck_boost_zcs_shuttle_exact_mna_and_conservation`)**: Unique MNA Solvability, Closed-Form Rational Evolution, & Exact Cycle… |
| [`L9499`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9499) | `invented_buck_boost_zcs_shuttle_rational_commutation` | **Flagship Theorem 6 (`invented_buck_boost_zcs_shuttle_rational_commutation`)**: Exact Closed-Form Rational ZCS Commutation & Lossless Equalization Law: For… |
| [`L9633`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9633) | `invented_buck_boost_zcs_shuttle_exceeds_resistive_equilibrium_voltage` | **Flagship Theorem 7 (`invented_buck_boost_zcs_shuttle_exceeds_resistive_equilibrium_voltage`)**: Super-Equilibrium Voltage & DC-Transformer… |
| [`L9738`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9738) | `m50_zcs_cell_energy_drops` | — |
| [`L9824`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9824) | `invented_buck_boost_zcs_esr_closed_form_efficiency` | **Flagship Theorem 8 (`invented_buck_boost_zcs_esr_closed_form_efficiency`)**: Closed-Form Parasitic-ESR Energy Recovery & Efficiency Theorem: For any… |
| [`L9931`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L9931) | `invented_buck_boost_zcs_esr_efficiency_and_resistive_dominance` | **Flagship Theorem 9 (`invented_buck_boost_zcs_esr_efficiency_and_resistive_dominance`)**: Exact Parasitic-ESR Design Thresholds for Dominating ANY Resistive… |
| [`L10090`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10090) | `invented_zcs_multipulse_micro_packet_trajectory_and_clausius_entropy` | **Flagship Theorem 10 (`invented_zcs_multipulse_micro_packet_trajectory_and_clausius_entropy`)**: High-Frequency `K`-Pulse SMD-Inductor ZCS Micro-Packet… |
| [`L10337`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10337) | `m51_ite_true` | — |
| [`L10339`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10339) | `m51_ite_false` | — |
| [`L10407`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10407) | `m51_le_add_of_nonneg_right` | — |
| [`L10438`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10438) | `m51_sub_half` | — |
| [`L10443`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10443) | `m51_half_pos` | — |
| [`L10446`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10446) | `m51_half_lt_self` | — |
| [`L10476`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10476) | `m51_sq_half` | — |
| [`L10486`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10486) | `m51_complete_square_num` | Exact calculus-free completion-of-the-square numerator identity: `V_out * (V_ac - V_out) = sq (V_ac / 2) - sq (V_out - V_ac / 2)`. |
| [`L10501`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10501) | `m51_div_lt_div_of_lt_of_le` | Strict quotient dominance: `0 ≤ A`, `A < B`, `0 < D1`, and `D1 ≤ D2` imply `A / D2 < B / D1`. |
| [`L10537`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10537) | `m51_exists_polarityLatch` | Every AC instantaneous voltage constructively admits a physical polarity latch state (via `OrderedField.lt_trichotomy`, zero `Classical.choice`, zero… |
| [`L10550`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10550) | `m51_rectMag_nonneg` | — |
| [`L10561`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10561) | `m51_rectMag_of_nonneg` | — |
| [`L10571`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10571) | `m51_rectMag_of_nonpos` | — |
| [`L10581`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10581) | `m51_rectMag_neg_flip` | — |
| [`L10587`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10587) | `m51_polarityLatch_neg_flip` | — |
| [`L10602`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10602) | `m51_signed_mul_eq_rectMag_mul` | — |
| [`L10610`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10610) | `m51_signed_sq_eq_sq` | — |
| [`L10620`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10620) | `m51_exists_thresholdLatch` | — |
| [`L10633`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10633) | `m51_thresholdLatch_true_of_lt` | — |
| [`L10641`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10641) | `m51_thresholdLatch_false_of_le` | — |
| [`L10649`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10649) | `m51_thresholdLatch_unique` | — |
| [`L10697`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10697) | `invented_passive_graetz_bridge_subthreshold_deadzone_loss` | **Flagship Theorem 1 (`invented_passive_graetz_bridge_subthreshold_deadzone_loss`)**: In a classic 4-diode full-wave Graetz bridge (`V_th > 0`… |
| [`L10782`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10782) | `m51_naiveSeriesR_pos` | — |
| [`L10807`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10807) | `invented_naive_crosscoupled_bridge_reverse_backfeed_leakage` | **Flagship Theorem 2 (`invented_naive_crosscoupled_bridge_reverse_backfeed_leakage`)**: Whenever an AC harvester wave shoulder/trough satisfies… |
| [`L10863`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10863) | `m51_activeSeriesR_pos` | — |
| [`L10963`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10963) | `m51_finSum6_expand` | — |
| [`L10972`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L10972) | `m51_bridge_divergence_zero` | — |
| [`L11037`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11037) | `invented_active_sync_bridge_four_switch_kcl_tellegen_synthesis` | **Flagship Theorem 3 (`invented_active_sync_bridge_four_switch_kcl_tellegen_synthesis`)**: On the 4-node, 6-branch full-bridge circuit graph… |
| [`L11082`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11082) | `invented_active_sync_bridge_full_wave_polarity_rectification` | **Flagship Theorem 4 (`invented_active_sync_bridge_full_wave_polarity_rectification`)**: Full-wave bidirectional rectification and parity invariance of… |
| [`L11158`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11158) | `invented_active_sync_bridge_unconditional_zero_backfeed` | **Flagship Theorem 5 (`invented_active_sync_bridge_unconditional_zero_backfeed`)**: Unconditional zero reverse backfeed of `m51_ActiveSyncBridge`: Across ANY… |
| [`L11209`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11209) | `m51_monotone_nat_le` | — |
| [`L11223`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11223) | `invented_active_sync_bridge_monotone_storage_accumulation` | **Flagship Theorem 6 (`invented_active_sync_bridge_monotone_storage_accumulation`)**: Unconditional Monotone Storage Charge Accumulation across ANY arbitrary… |
| [`L11284`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11284) | `m51_activeSync_instantaneous_power_identity` | Instantaneous AC source power identity for `m51_ActiveSyncBridge`: `v_ac * i_ac = V_out * i_dc + (R_src + 2 * R_on) * sq i_dc`. |
| [`L11324`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11324) | `m51_activeSync_bridge_port_power_identity` | Bridge AC terminal port power identity (zero external auxiliary bias supply!): `v_bridge_in * i_ac = V_out * i_dc + 2 * R_on * sq i_dc`. |
| [`L11361`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11361) | `invented_active_sync_bridge_first_law_power_balance` | **Flagship Theorem 7 (`invented_active_sync_bridge_first_law_power_balance`)**: Exact Midpoint Discrete-Time First-Law Energy Balance & Strict Passivity (zero… |
| [`L11437`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11437) | `invented_active_sync_bridge_multistep_energy_conservation` | **Flagship Theorem 8 (`invented_active_sync_bridge_multistep_energy_conservation`)**: Global `K`-Step Harvesting Trajectory Energy Conservation across… |
| [`L11491`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11491) | `invented_active_sync_bridge_subthreshold_coldstart_dominance` | **Flagship Theorem 9 (`invented_active_sync_bridge_subthreshold_coldstart_dominance`)**: Sub-Threshold Cold-Start Dominance Theorem for low-voltage… |
| [`L11530`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11530) | `m51_passive_graetz_power_upper_bound` | Helper: Exact global MPPT upper bound of the passive 4-diode Graetz bridge when `2 * V_th ≤ V_ac`. |
| [`L11581`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11581) | `invented_active_sync_bridge_optimal_dc_bus_voltage` | **Flagship Theorem 10 (`invented_active_sync_bridge_optimal_dc_bus_voltage`)**: Exact Calculus-Free Optimal DC Bus Impedance-Matching (MPPT) Theorem: For AC… |
| [`L11685`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11685) | `invented_active_sync_bridge_voltage_conversion_efficiency_dominance` | **Flagship Theorem 11 (`invented_active_sync_bridge_voltage_conversion_efficiency_dominance`)**: Arbitrarily-Near-Unity Voltage Conversion Efficiency vs.… |
| [`L11770`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11770) | `m52_sub_nonneg_of_le` | — |
| [`L11773`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11773) | `m52_le_of_sub_nonneg` | — |
| [`L11807`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11807) | `m52_le_of_mul_le_mul_left` | — |
| [`L11815`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11815) | `m52_le_of_mul_le_mul_right` | — |
| [`L11879`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11879) | `m52_div_le_iff_of_pos` | — |
| [`L11972`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L11972) | `m52_poly_conductance_diff` | Pure polynomial cross-difference identity for rational foldback conductance monotonicity. |
| [`L12003`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12003) | `m52_poly_sq_current_diff` | Pure polynomial cross-difference identity for negative-differential fault current foldback. |
| [`L12055`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12055) | `m52_lt_sq_add_one` | Universal constructive domination `x < sq x + 1` over any `OrderedField F` (proved via `4 * ((sq x + 1) - x) = sq (2 * x - 1) + 3 > 0`, zero `sqrt` or… |
| [`L12118`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12118) | `invented_fixed_resistor_short_circuit_unbounded_temperature` | **Flagship Theorem 52.1 (`invented_fixed_resistor_short_circuit_unbounded_temperature`)**: Any fixed series ballast or current-sense conductance `G_fixed > 0`… |
| [`L12221`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12221) | `m52_deltaTMax_pos` | — |
| [`L12246`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12246) | `m52_efuseDenom_pos_of_ge_amb` | — |
| [`L12253`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12253) | `m52_efuseDenom_ge_deltaTMax` | — |
| [`L12261`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12261) | `m52_efuseConductance_nonneg` | — |
| [`L12269`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12269) | `m52_efuseConductance_pos` | — |
| [`L12277`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12277) | `m52_efuseConductance_at_amb` | — |
| [`L12283`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12283) | `m52_efuseConductance_at_cutoff` | — |
| [`L12288`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12288) | `m52_clampedConductance_satisfies_pinchoff` | — |
| [`L12307`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12307) | `m52_efuseConductance_diff_identity` | Exact difference identity between `G_efuse(T1)` and `G_efuse(T2)`… |
| [`L12358`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12358) | `invented_monolithic_ptc_ntc_gate_divider_synthesis` | **Flagship Theorem 52.2 (`invented_monolithic_ptc_ntc_gate_divider_synthesis`)**: First-Principles Monolithic PTC/NTC Gate-Divider Synthesis of the Foldback… |
| [`L12455`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12455) | `invented_efuse_arbitrary_fault_branch_power_bound` | **Flagship Theorem 52.3 (`invented_efuse_arbitrary_fault_branch_power_bound`)**: First-Principles Series Fault Envelope Theorem: When an `eFuse` of… |
| [`L12553`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12553) | `m52_backward_euler_ambient_identity` | Exact backward-Euler ambient-floor identity: `C_th * (T1 - T0) = dt * (P_diss - K_th * (T1 - T_amb))` implies… |
| [`L12580`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12580) | `m52_backward_euler_cutoff_margin_identity` | Exact backward-Euler SOA cutoff-margin identity: `C_th * (T1 - T0) = dt * (P_diss - K_th * (T1 - T_amb))` implies… |
| [`L12626`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12626) | `m52_efuseConductance_le_linear_envelope` | Upper affine slope envelope on `[T_amb, T_cutoff]`: `m52_efuseConductance p T ≤ (p.G_nom * (p.T_cutoff - T)) / (p.T_cutoff - p.T_amb)`. |
| [`L12658`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12658) | `invented_efuse_dead_short_strict_temperature_ceiling` | **Flagship Theorem 52.4 (`invented_efuse_dead_short_strict_temperature_ceiling`)**… |
| [`L12764`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12764) | `m52_midpoint_cutoff_margin_identity` | Exact Implicit-Midpoint SOA cutoff-margin identity at `T_mid = (T0 + T1) / 2`: `C_th * (T1 - T0) = dt * (P_mid - K_th * (T_mid - T_amb))` implies… |
| [`L12803`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12803) | `invented_efuse_midpoint_soa_ceiling_and_multi_step_invariance` | **Flagship Theorem 52.5 (`invented_efuse_midpoint_soa_ceiling_and_multi_step_invariance`)**: Implicit-Midpoint SOA Ceiling & Arbitrary `N`-Step Multi-Surge… |
| [`L12891`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12891) | `m52_equilibrium_quadratic_form` | Cleared-denominator quadratic form of dead-short equilibrium in `x = T_eq - T_amb`… |
| [`L12953`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L12953) | `invented_efuse_linear_foldback_closed_form_equilibrium` | **Flagship Theorem 52.6 (`invented_efuse_linear_foldback_closed_form_equilibrium`)**: Exact Closed-Form Rational Dead-Short Equilibrium for Linear Affine… |
| [`L13056`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L13056) | `invented_efuse_dead_short_equilibrium_and_power_clamp` | **Flagship Theorem 52.7 (`invented_efuse_dead_short_equilibrium_and_power_clamp`)**… |
| [`L13282`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L13282) | `invented_efuse_nominal_insertion_loss_vs_fault_blocking_ratio` | **Flagship Theorem 52.8 (`invented_efuse_nominal_insertion_loss_vs_fault_blocking_ratio`)**… |
| [`L13526`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L13526) | `invented_efuse_negative_differential_fault_current_foldback` | **Flagship Theorem 52.9 (`invented_efuse_negative_differential_fault_current_foldback`)**: True Negative-Differential Short-Circuit Current Foldback for ALL… |
| [`L13775`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L13775) | `invented_efuse_first_second_law_and_autonomous_recovery` | **Flagship Theorem 52.10 (`invented_efuse_first_second_law_and_autonomous_recovery`)**… |
| [`L13970`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L13970) | `m53_finSum_ite_eq_right` | — |
| [`L14086`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14086) | `m53_fault_current_diff_decomp` | — |
| [`L14110`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14110) | `m53_edgeDipole_pairing` | — |
| [`L14146`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14146) | `invented_boundary_fault_exact_cross_tellegen_identity` | **Theorem 53.1 (`invented_boundary_fault_exact_cross_tellegen_identity`)**: **Exact Large-Signal Cross-Tellegen Single-Branch Fault Bilinear Identity**. For… |
| [`L14235`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14235) | `invented_boundary_pad_only_zero_internal_probe_observability` | **Theorem 53.2 (`invented_boundary_pad_only_zero_internal_probe_observability`)**: **Zero-Internal-Probe Boundary-Pad Reduction Theorem**. When reference… |
| [`L14274`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14274) | `invented_boundary_self_screening_cancellation_cross_ratio` | **Theorem 53.3 (`invented_boundary_self_screening_cancellation_cross_ratio`)**: **Exact Nonlinear Self-Screening & Fault-Magnitude Cancellation Identity**.… |
| [`L14309`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14309) | `invented_boundary_ratio_fault_localization_uniqueness` | **Theorem 53.4 (`invented_boundary_ratio_fault_localization_uniqueness`)**: **Boundary-Only Scale-Invariant Ratio Fault Localization & Uniqueness Theorem**.… |
| [`L14388`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14388) | `invented_multi_pattern_gramian_fault_uniqueness` | **Theorem 53.5 (`invented_multi_pattern_gramian_fault_uniqueness`)**: **`K`-Pattern Cauchy-Binet / Gramian Collinearity Localization Metric**. Against an… |
| [`L14479`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14479) | `invented_exact_woodbury_internal_drop_self_screening_law` | **Theorem 53.6 (`invented_exact_woodbury_internal_drop_self_screening_law`)**… |
| [`L14588`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14588) | `invented_passive_thevenin_woodbury_positivity_guarantee` | **Theorem 53.7 (`invented_passive_thevenin_woodbury_positivity_guarantee`)**: **Universal Passive Woodbury Non-Degeneracy & Positivity Theorem**. On ANY… |
| [`L14728`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14728) | `invented_boundary_exact_woodbury_conductance_drift_recovery` | **Theorem 53.8 (`invented_boundary_exact_woodbury_conductance_drift_recovery`)**… |
| [`L14789`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14789) | `invented_boundary_cross_port_woodbury_conductance_recovery` | **Theorem 53.9 (`invented_boundary_cross_port_woodbury_conductance_recovery`)**… |
| [`L14847`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14847) | `invented_woodbury_vs_naive_taylor_linearization_exact_error` | **Theorem 53.10 (`invented_woodbury_vs_naive_taylor_linearization_exact_error`)**… |
| [`L14918`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L14918) | `invented_boundary_exact_large_signal_resistance_drift_recovery` | **Theorem 53.11 (`invented_boundary_exact_large_signal_resistance_drift_recovery`)**… |
| [`L15153`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15153) | `m53_fin4_cases` | — |
| [`L15179`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15179) | `m53_kelvin_div_node0` | — |
| [`L15189`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15189) | `m53_kelvin_div_node1` | — |
| [`L15199`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15199) | `m53_kelvin_div_node2` | — |
| [`L15209`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15209) | `m53_kelvin_div_node3` | — |
| [`L15220`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15220) | `m53_quarter_add_quarter` | — |
| [`L15226`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15226) | `m53_half_sub_quarter` | — |
| [`L15234`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15234) | `m53_kelvin_healthy_B_state` | — |
| [`L15263`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15263) | `m53_kelvin_healthy_C_state` | — |
| [`L15293`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15293) | `m53_kelvin_dipole_th0_state` | — |
| [`L15321`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15321) | `m53_kelvin_fault_open_state` | — |
| [`L15386`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15386) | `invented_four_port_kelvin_mesh_tomography_witness` | **Theorem 53.12 (`invented_four_port_kelvin_mesh_tomography_witness`)**… |
| [`L15639`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15639) | `m54_nonneg_add_eq_zero_left` | — |
| [`L15648`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15648) | `m54_nonneg_add_eq_zero_right` | — |
| [`L15659`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15659) | `m54_div_pos_eq_zero` | — |
| [`L15702`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15702) | `m54_two_mul_half` | — |
| [`L15746`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15746) | `m54_det2_reluctance_identity` | — |
| [`L15791`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15791) | `m54_coupledEnergy2_mmf_decomposition` | — |
| [`L15829`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15829) | `invented_coupled_core_positive_definite_from_reluctance` | **Flagship Theorem 1 (`invented_coupled_core_positive_definite_from_reluctance`)**: From physical core reluctance `R_mag > 0`, winding turns `(N₁, N₂)`… |
| [`L15924`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L15924) | `invented_coupled_converter_unique_ripple_solution` | **Flagship Theorem 2 (`invented_coupled_converter_unique_ripple_solution`)**: For any non-singular coupled inductor (`det_L = L₁ L₂ - M² ≠ 0`), a ripple pair… |
| [`L16045`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16045) | `invented_duty_invariant_zero_output_ripple_iff` | **Flagship Theorem 3 (`invented_duty_invariant_zero_output_ripple_iff`)**… |
| [`L16104`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16104) | `invented_reluctance_trim_zero_output_ripple_synthesis` | **Flagship Theorem 4 (`invented_reluctance_trim_zero_output_ripple_synthesis`)**: **Closed-Form Physical Turns & External Trim-Inductor Synthesis Theorem**… |
| [`L16166`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16166) | `invented_dual_zero_input_emi_ripple_synthesis` | **Flagship Theorem 5 (`invented_dual_zero_input_emi_ripple_synthesis`)**: **Port-Dual Zero-Input-EMI Ripple Synthesis (`Δi₁ = 0 ↔ L₂ = M`)**: When… |
| [`L16247`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16247) | `invented_two_winding_dual_zero_ripple_impossibility` | **Flagship Theorem 6 (`invented_two_winding_dual_zero_ripple_impossibility`)**: 1. **Faraday Impossibility**: For ANY two-winding parameters `(L₁, L₂, M)`… |
| [`L16331`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16331) | `m54_threeWindingFluxEqs_at_zero_ports` | — |
| [`L16343`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16343) | `m54_sq_add3` | — |
| [`L16358`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16358) | `m54_coupledEnergy3_mmf_decomposition` | — |
| [`L16424`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16424) | `m54_energy3_quadratic_form` | — |
| [`L16487`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16487) | `m54_det3_reluctance_identity` | — |
| [`L16594`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16594) | `invented_three_winding_tank_core_positive_definite` | **Flagship Theorem 7 (`invented_three_winding_tank_core_positive_definite`)**: For ANY 3-winding shared reluctance core with `R_mag > 0` and positive separate… |
| [`L16720`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16720) | `invented_three_winding_simultaneous_dual_port_zero_ripple` | **Flagship Theorem 8 (`invented_three_winding_simultaneous_dual_port_zero_ripple`)**… |
| [`L16847`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16847) | `invented_isolated_arbitrary_ratio_three_winding_zero_ripple` | **Flagship Theorem 9 (`invented_isolated_arbitrary_ratio_three_winding_zero_ripple`)**… |
| [`L16925`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16925) | `invented_pwm_on_off_arbitrary_duty_zero_port_ripple_trajectory` | **Flagship Theorem 10 (`invented_pwm_on_off_arbitrary_duty_zero_port_ripple_trajectory`)**… |
| [`L16985`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L16985) | `m54_energy3_midpoint_diff` | Exact general symmetric 3-winding implicit-midpoint magnetic energy increment identity (derived purely from `midpoint_quadratic_diff` and… |
| [`L17101`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17101) | `invented_three_winding_zero_ripple_energy_conservation_and_zero_esr_loss` | **Flagship Theorem 11 (`invented_three_winding_zero_ripple_energy_conservation_and_zero_esr_loss`)**… |
| [`L17163`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17163) | `invented_three_winding_multi_step_trajectory_conservation` | **Flagship Theorem 12 (`invented_three_winding_multi_step_trajectory_conservation`)**… |
| [`L17265`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17265) | `m55_add_sub_add_cancel` | — |
| [`L17273`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17273) | `m55_add_sub_sub_cancel` | — |
| [`L17299`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17299) | `m55_eq_zero_or_ne_zero` | Constructive zero/nonzero decidability from `[DecidableRel (<)]` (zero `Classical.choice`). |
| [`L17314`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17314) | `m55_polarization_sum` | Exact bilinear polarization identity over any `OrderedField F`: `(a + b)(c + d) + (a - b)(c - d) = 2(ac + bd)`. |
| [`L17334`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17334) | `m55_polarization_diff` | Cross-sign bilinear polarization identity: `(a + b)(c - d) + (a - b)(c + d) = 2(ac - bd)`. |
| [`L17344`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17344) | `m55_parallelogram_sq` | Quadratic parallelogram identity: `(a + b)^2 + (a - b)^2 = 2(a^2 + b^2)`. |
| [`L17394`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17394) | `m55_vp_reconstruct` | — |
| [`L17401`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17401) | `m55_vn_reconstruct` | — |
| [`L17408`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17408) | `m55_ip_reconstruct` | — |
| [`L17413`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17413) | `m55_in_reconstruct` | — |
| [`L17418`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17418) | `m55_v_cm_roundtrip` | — |
| [`L17423`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17423) | `m55_v_dm_roundtrip` | — |
| [`L17428`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17428) | `m55_i_cm_roundtrip` | — |
| [`L17433`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17433) | `m55_i_dm_roundtrip` | — |
| [`L17438`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17438) | `m55_cmdm_power_orthogonality` | — |
| [`L17458`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17458) | `invented_cmdm_bijection_and_power_orthogonality` | **Flagship Theorem 1 (`invented_cmdm_bijection_and_power_orthogonality`)**: Over any `OrderedField F` (zero `sqrt 2`, zero transcendental constants), the… |
| [`L17480`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17480) | `invented_m55_cmdm_discrete_step_work_orthogonality` | **Flagship Theorem 2 (`invented_m55_cmdm_discrete_step_work_orthogonality`)**: Across any discrete implicit-midpoint time step `dt` from `(v_p0, v_n0)` to… |
| [`L17553`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17553) | `m55_modal_asymmetry_diff_decomp` | Exact bilinear identity decomposing `(A_p * x_p - A_n * x_n) / 2` into `(CM, DM)` coordinates… |
| [`L17576`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17576) | `m55_pair_shunt_i_dm_modal_law` | Exact modal formula for Differential-Mode shunt current on an asymmetric pair under arbitrary mixed `(CM, DM)` voltage transition `(v_p0, v_n0) → (v_p1, v_n1)`. |
| [`L17617`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17617) | `m55_pure_cm_shunt_i_dm` | Pure Common-Mode surge (`v_p0 = v_n0 = v_cm0`, `v_p1 = v_n1 = v_cm1`, so `v_dm0 = 0, v_dm1 = 0`) specialized Differential-Mode crosstalk current formula. |
| [`L17642`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17642) | `invented_trace_asymmetry_cm_to_dm_crosstalk_iff` | **Flagship Theorem 3 (`invented_trace_asymmetry_cm_to_dm_crosstalk_iff`)**: **Parasitic Shunt Asymmetry `CM → DM` Crosstalk Law**: On a realistic PCB/cable… |
| [`L17699`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17699) | `invented_m55_series_asymmetry_cm_to_dm_voltage_crosstalk_iff` | **Flagship Theorem 4 (`invented_m55_series_asymmetry_cm_to_dm_voltage_crosstalk_iff`)**: **Dual Series Impedance Asymmetry `CM → DM` Voltage Crosstalk Law**… |
| [`L17824`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17824) | `m55_balun_kcl_mmf_and_tellegen` | Verification that `(i_1 = i_p_bal, i_2 = -i_n_bal, i_3 = -i_x)` satisfies exact lossless 3-winding core zero-MMF Ampere-turns, center-tap KCL, and exact… |
| [`L17913`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17913) | `m55_signed_tap_cancel` | Exact signed cancellation key lemma: `(A_p - A_n) + k_sel * (\|A_p - A_n\| / k_tap) = 0` for all `A_p, A_n` and `k_tap > 0`! |
| [`L17942`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L17942) | `invented_passive_lattice_neutralizer_exact_zero_mode_conversion` | **Flagship Theorem 5 (`invented_passive_lattice_neutralizer_exact_zero_mode_conversion`)**… |
| [`L18131`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L18131) | `invented_m55_minimum_shunt_trim_capacitance_optimality` | **Flagship Theorem 6 (`invented_m55_minimum_shunt_trim_capacitance_optimality`)**: **Exact Minimum Added Direct-Shunt Trim Capacitance Theorem**: 1. The… |
| [`L18207`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L18207) | `invented_m55_balun_tap_sub_shunt_dm_loading_and_rank1_passivity` | **Flagship Theorem 7 (`invented_m55_balun_tap_sub_shunt_dm_loading_and_rank1_passivity`)**… |
| [`L18350`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L18350) | `invented_hybrid_active_cm_choke_inductance_multiplication_and_zero_dm_loading` | **Flagship Theorem 8 (`invented_hybrid_active_cm_choke_inductance_multiplication_and_zero_dm_loading`)**… |
| [`L18452`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L18452) | `invented_m55_hybrid_active_cm_choke_core_reduction_and_passivity_iff` | **Flagship Theorem 9 (`invented_m55_hybrid_active_cm_choke_core_reduction_and_passivity_iff`)**… |
| [`L18598`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L18598) | `invented_m55_complete_emc_front_end_zero_dm_corruption_and_trajectory_conservation` | **Flagship Theorem 10 (`invented_m55_complete_emc_front_end_zero_dm_corruption_and_trajectory_conservation`)**… |
| [`L18764`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L18764) | `m55_nof_abcd_series_shunt_sl2_det` | 1. **Series/Shunt `SL(2, K)` ABCD 2-Port Cascade Determinant Law (`NonOrderedField K`)**. |
| [`L18838`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L18838) | `m55_nof_zobel_gamma_section_unit_det` | 2. **Zobel Gamma-Section Unit Determinant & Reflection Zero (`NonOrderedField K`)**. |
| [`L18876`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L18876) | `m55_nof_clarke_common_mode_drift_invariance` | 3. **Clarke Common-Mode Stock-Ratio Drift Invariance (`NonOrderedField K`)**. |
| [`L18943`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L18943) | `m55_gf5_zobel_gamma_cascade_witness` | 4. **Concrete `GF5` Witness for Zobel Gamma-Section Unit Determinant & Cascade**. |
| [`L18958`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L18958) | `m55_complex_zobel_gamma_sl2_and_clarke_drift` | 5. **`ComplexExt F` Zobel Gamma `SL(2)` & Clarke Drift-Invariance Carrier Lifting**. |
| [`L19090`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L19090) | `w02_subluminal_group_velocity_from_cutoff_dispersion` | **Genuine Subluminal Group Velocity from Plasma/Waveguide Cutoff Dispersion**: From `h_disp : sq w = sq wp + c0_sq * sq k` with `0 < wp`, `0 < c0_sq`, and… |
| [`L19187`](../../../FieldLean/Circuits/ThreePhaseAndPowerStages.lean#L19187) | `w02_minkowski_lorentz_boost_dispersion_invariance` | **Genuine `(1+1)D` Minkowski Lorentz Boost Invariance of the Wave-4-Vector**: For any subluminal boost parameter `beta` (`sq beta < 1`), wave speed `c0 ≠ 0`… |
