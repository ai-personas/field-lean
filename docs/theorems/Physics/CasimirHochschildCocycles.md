# `FieldLean.Physics.CasimirHochschildCocycles`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Physics/CasimirHochschildCocycles.lean`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean)
- **Verified Metrics:** `19,109` lines · `56` public theorems · `276` private theorems · `310` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Pytest Oracle](../../../verification/simulator/checks/check_categorical_casimir_cocycles.py) · [SPICE Pack 78](../../../verification/spice/netlists/pack_78_categorical_casimir_cohomology)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

MODULE 185 (`Module_185.lean`): CATEGORICAL CASIMIR COHOMOLOGY, HOCHSCHILD 2- & 3-COCYCLES, CLAUSEN–VON STAUDT `GF5` BASE CHANGE (`-1/12 ↦ 2` vs. `B_4` POLE), PASSIVE SMITH-CHART QUANTUM LEVITATION (`u_★ = 7/25`), KENNETH–KLICH CHIRAL ESCAPE, `1,000,000`-DEFECT

## Public Zero-Axiom Theorems (`56`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L145`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L145) | `shared_345_p185a_div_eq_of_mul_eq` | — |
| [`L731`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L731) | `m185_redheffer_and_schur_casimir_hochschild_2cocycle` | **Theorem 185.1 (`m185_redheffer_and_schur_casimir_hochschild_2cocycle`)**… |
| [`L879`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L879) | `m185_open_port_setoid_bulk_invariance_casimir_shielding` | **Theorem 185.2 (`m185_open_port_setoid_bulk_invariance_casimir_shielding`)**… |
| [`L1067`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L1067) | `m185_mayer_vietoris_betti_cut_vertex_casimir_firewall` | **Theorem 185.3 (`m185_mayer_vietoris_betti_cut_vertex_casimir_firewall`)**… |
| [`L1257`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L1257) | `m185_hochschild_3cocycle_pentagon_four_cavity_coherence` | **Theorem 185.4 (`m185_hochschild_3cocycle_pentagon_four_cavity_coherence`)**… |
| [`L1597`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L1597) | `m185_calderon_kron_schur_complement_casimir_bulk_subtraction` | **Theorem 185.5 (`m185_calderon_kron_schur_complement_casimir_bulk_subtraction`)**… |
| [`L1894`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L1894) | `shared_436_p185b_gf5_z2_ne_zero` | — |
| [`L1927`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L1927) | `shared_337_p185b_nof_sub_add_eq_add_sub` | — |
| [`L1933`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L1933) | `shared_750_p185b_nof_sub_add_eq_sub_sub` | — |
| [`L1942`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L1942) | `shared_869_p185b_nof_telescope_step` | — |
| [`L1949`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L1949) | `shared_541_p185b_nof_diff_mul_sum` | — |
| [`L1958`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L1958) | `shared_120_p185b_nof_sub_mul_sub` | — |
| [`L2382`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L2382) | `m185_boyer_dual_chebyshev_casimir_sign_inversion_and_product` | **Theorem 185.6 (`m185_boyer_dual_chebyshev_casimir_sign_inversion_and_product`)**… |
| [`L3074`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L3074) | `m185_discrete_euler_maclaurin_minus_one_twelfth_and_gf5_base_change` | **Theorem 185.7 (`m185_discrete_euler_maclaurin_minus_one_twelfth_and_gf5_base_change`)**… |
| [`L3355`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L3355) | `m185_gf5_bernoulli_b4_power_sums` | `GF(5)` Fermat quartic residue & Bernoulli `B_4` power-sum obstruction certificate. |
| [`L3394`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L3394) | `m185_euler_maclaurin_bernoulli_b4_3d_casimir_sign_flip_and_char5_pole` | **Theorem 185.8 (`m185_euler_maclaurin_bernoulli_b4_3d_casimir_sign_flip_and_char5_pole`)**… |
| [`L3727`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L3727) | `m185_projective_mobius_cross_ratio_invariance_of_casimir_cocycle` | **Theorem 185.9 (`m185_projective_mobius_cross_ratio_invariance_of_casimir_cocycle`)**… |
| [`L4106`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L4106) | `shared_312_p185c_nof_two_mul_two` | — |
| [`L4112`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L4112) | `shared_324_p185c_nof_sq_add` | — |
| [`L4123`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L4123) | `shared_710_p185c_nof_sq_sub` | — |
| [`L4602`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L4602) | `m185_single_gyrator_onsager_casimir_shielding_vs_dual_gyrator_repulsion` | **`T185.10` (`m185_single_gyrator_onsager_casimir_shielding_vs_dual_gyrator_repulsion`)**: Over ANY `[NonOrderedField K]`, decomposing 2-polarization cavity… |
| [`L4817`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L4817) | `shared_213_p185c_smithOmega_completed_square` | — |
| [`L4882`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L4882) | `m185_passive_smith_chart_quantum_levitation_completed_square_trap` | **`T185.11` (`m185_passive_smith_chart_quantum_levitation_completed_square_trap`)**: Over ANY `[OrderedField F]`: 1.… |
| [`L5352`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L5352) | `m185_galois_conjugate_nonfoster_active_casimir_amplification_and_pole` | **`T185.12` (`m185_galois_conjugate_nonfoster_active_casimir_amplification_and_pole`)**: Over ANY `[OrderedField F]`: (a)… |
| [`L5646`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L5646) | `m185_kenneth_klich_passive_reciprocal_mirror_attraction_vs_chiral_escape` | **`T185.13` (`m185_kenneth_klich_passive_reciprocal_mirror_attraction_vs_chiral_escape`)**: Constructive Algebraic Kenneth–Klich Mirror-Attraction Theorem &… |
| [`L6622`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L6622) | `m185_three_port_circulator_unidirectional_casimir_whispering_gallery` | **`T185.14` (`m185_three_port_circulator_unidirectional_casimir_whispering_gallery`)**: Over ANY `[NonOrderedField K]`, a 3-cavity ring coupled through the… |
| [`L6894`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L6894) | `p185d_nof_eq_zero_of_eq_neg_self` | — |
| [`L7919`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L7919) | `m185_kramers_helical_disorder_immune_casimir_cloaking_and_pfaffian_susy` | **Theorem 185.15 (`m185_kramers_helical_disorder_immune_casimir_cloaking_and_pfaffian_susy`)**: 1.… |
| [`L8418`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L8418) | `m185_pendry_sl2_superlens_casimir_gap_annihilation_and_overfocusing` | **Theorem 185.16 (`m185_pendry_sl2_superlens_casimir_gap_annihilation_and_overfocusing`)**: 1.… |
| [`L8678`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L8678) | `m185_kramers_magnetic_gyrator_valve_on_demand_casimir_switch` | **Theorem 185.17 (`m185_kramers_magnetic_gyrator_valve_on_demand_casimir_switch`)**: 1.… |
| [`L9068`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L9068) | `m185_bott_duffin_transformerless_cloak_and_ramsauer_transparency_window` | **Theorem 185.18 (`m185_bott_duffin_transformerless_cloak_and_ramsauer_transparency_window`)**: 1.… |
| [`L11012`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L11012) | `m185_4d_tesseract_second_chern_omnidirectional_repulsion_vs_3d_stiction` | **Theorem `T185.19` (`m185_4d_tesseract_second_chern_omnidirectional_repulsion_vs_3d_stiction`)**: 1. **(3D Dead-Axis No-Go)**: Every `3×3` skew-symmetric 3D… |
| [`L11535`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L11535) | `m185_friedrich_wintgen_bic_casimir_decoupling_and_fibonacci_involution` | **Theorem `T185.20` (`m185_friedrich_wintgen_bic_casimir_decoupling_and_fibonacci_involution`)**: 1. **(Friedrich-Wintgen BIC Vacuum-Noise Cloaking)**: For… |
| [`L11780`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L11780) | `m185_arbitrary_2m_symplectic_chern_pfaffian_vs_odd_dim_stiction_parity` | **Theorem `T185.21` (`m185_arbitrary_2m_symplectic_chern_pfaffian_vs_odd_dim_stiction_parity`)**… |
| [`L12033`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L12033) | `m185_q8_generator_table` | `Q_8` imaginary-unit multiplication table (`i² = j² = k² = -1`, `ij = k`, `ji = -k`). |
| [`L12057`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L12057) | `m185_quaternionic_isoclinic_su2_double_cover_tesseract_casimir_splitting` | **Theorem `T185.22` (`m185_quaternionic_isoclinic_su2_double_cover_tesseract_casimir_splitting`)**… |
| [`L12424`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L12424) | `shared_52_p185f_nof_mul_div_mul_right` | — |
| [`L14051`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L14051) | `m185_exceptional_point_jordan_nilpotent_casimir_hyper_divergence` | **Theorem 185.23 (`m185_exceptional_point_jordan_nilpotent_casimir_hyper_divergence`)**: Exceptional-Point `EP2` & `EP3` Terminating-Polynomial Resolvents… |
| [`L14567`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L14567) | `m185_wilczek_zee_nonabelian_dark_vault_casimir_berry_torque` | **Theorem 185.24 (`m185_wilczek_zee_nonabelian_dark_vault_casimir_berry_torque`)**: Non-Abelian Wilczek-Zee Dark-Vault Geodesic Casimir Transport & Berry… |
| [`L14794`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L14794) | `m185_ep2_gain_loss_mismatch_saturation_and_petermann_noise_snr_invariance` | **Theorem 185.25 (`m185_ep2_gain_loss_mismatch_saturation_and_petermann_noise_snr_invariance`)**: Hardware Gain-Loss Mismatch Detuning Resolvent, Lorentzian… |
| [`L15042`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L15042) | `m185_gf5_householder_two_unit_facts` | Characteristic-5 Householder unit-2 reduction certificate (`2 = z2 ≠ 0`, `inv z2 = z3`). |
| [`L15065`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L15065) | `m185_gf5_discrete_wilczek_zee_nonabelian_holonomy_quantum_gate` | **Theorem 185.26 (`m185_gf5_discrete_wilczek_zee_nonabelian_holonomy_quantum_gate`)**: Characteristic-5 `GF5` Division-Free Householder Dark-Vault Casimir… |
| [`L15939`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L15939) | `m185_fresnel_drag_propellantless_lateral_casimir_shear_ratchet` | **Theorem 185.27 (`m185_fresnel_drag_propellantless_lateral_casimir_shear_ratchet` / Blueprint L15)**: Stationary-PCB Synthetic-Fresnel-Drag Propellantless… |
| [`L16101`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L16101) | `m185_frustrated_gauge_holonomy_aharonov_bohm_casimir_and_first_law_no_perpetual_motion` | **Theorem 185.28 (`m185_frustrated_gauge_holonomy_aharonov_bohm_casimir_and_first_law_no_perpetual_motion` / Blueprint L16)**: Frustrated `GL(1)`… |
| [`L16352`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L16352) | `m185_superluminal_fresnel_drag_cherenkov_hawking_ergoregion_inversion` | **Theorem 185.29 (`m185_superluminal_fresnel_drag_cherenkov_hawking_ergoregion_inversion` — NEW DISCOVERY!)**: Superluminal Synthetic-Fresnel-Drag… |
| [`L16630`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L16630) | `m185_nonabelian_su2_wilson_loop_ring_casimir_double_harmonic_extinction` | **Theorem 185.30 (`m185_nonabelian_su2_wilson_loop_ring_casimir_double_harmonic_extinction` — NEW DISCOVERY!)**: Non-Abelian `GL(2, K)` / `SL(2, K)` Spinor &… |
| [`L16942`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L16942) | `shared_184_p185h_div_sub_div` | — |
| [`L17060`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L17060) | `m185_casimir_braess_paradox_adding_passive_link_weakens_vacuum_attraction` | **Theorem 185.31 (`m185_casimir_braess_paradox_adding_passive_link_weakens_vacuum_attraction`)**: **The Casimir Braess Paradox over `[OrderedField F]`**: 1.… |
| [`L17424`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L17424) | `shared_850_p185h_unit_smith_omega_quadratic` | — |
| [`L17592`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L17592) | `m185_mems_chiral_smith_levitation_eliminates_pullin_stiction_catastrophe` | **Theorem 185.32 (`m185_mems_chiral_smith_levitation_eliminates_pullin_stiction_catastrophe`)**… |
| [`L17875`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L17875) | `m185_boucherot_gyrator_bank_million_tile_casimir_stiction_puncture_firewall` | **Theorem 185.33 (`m185_boucherot_gyrator_bank_million_tile_casimir_stiction_puncture_firewall`)**… |
| [`L18175`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L18175) | `m185_matsubara_zero_mode_ac_vs_dc_gyrator_thermal_casimir_crossover` | **Theorem 185.34 (`m185_matsubara_zero_mode_ac_vs_dc_gyrator_thermal_casimir_crossover`)**… |
| [`L18539`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L18539) | `m185_hardware_parasitic_quadratic_null_floor_and_clausius_esr_budget` | **Theorem 185.35 (`m185_hardware_parasitic_quadratic_null_floor_and_clausius_esr_budget`)**… |
| [`L18668`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L18668) | `m185_categorical_casimir_cohomology_grand_frontier_synthesis` | **Theorem 185.36 (`m185_categorical_casimir_cohomology_grand_frontier_synthesis`)**… |
| [`L19077`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L19077) | `m185_isUnimodularPendry_id` | The `2×2` identity transfer matrix is unimodular (`det = 1`). |
| [`L19082`](../../../FieldLean/Physics/CasimirHochschildCocycles.lean#L19082) | `m185_isUnimodularPendry_mul` | Unimodular (`det = 1`) transfer matrices are closed under cascade multiplication. |
