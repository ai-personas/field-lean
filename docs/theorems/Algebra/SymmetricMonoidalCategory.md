# `FieldLean.Algebra.SymmetricMonoidalCategory`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Algebra/SymmetricMonoidalCategory.lean`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean)
- **Verified Metrics:** `23,482` lines · `206` public theorems · `198` private theorems · `230` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/algebra_setoid_monoidal_categories_and_hochschild_cohomology.tex) · [Pytest Oracle](../../../verification/simulator/checks/check_categorical_open_port_foundation.py)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

MODULE 177: ZERO-AXIOM CATEGORICAL ROOT KERNEL, CATEGORICAL FORMATION OF `NonOrderedField` & `OrderedField`, UNIVERSAL QUADRATIC EXTENSION `ComplexExt F`, `GF5` CATEGORICITY, GRAPH COCHAIN FUNCTOR & ARBITRARY-`N`-PORT SYMMETRIC MONOIDAL MULTIPHYSICS ARCHITECTURE SYNTHESIS

## Public Zero-Axiom Theorems (`206`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L61`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L61) | `orderedField_five_pos` | — |
| [`L64`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L64) | `p177_eight_pos` | — |
| [`L73`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L73) | `p177_ten_pos` | — |
| [`L76`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L76) | `p177_hundred_pos` | — |
| [`L79`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L79) | `p177_two_add_two_add_two_add_two` | — |
| [`L85`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L85) | `shared_add_sub_add_comm` | — |
| [`L90`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L90) | `shared_sq_sub_add_four_mul_assoc` | — |
| [`L97`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L97) | `nof_neg_ne_zero` | — |
| [`L105`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L105) | `shared_kapitza_det_a` | — |
| [`L110`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L110) | `shared_kapitza_det_b` | — |
| [`L115`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L115) | `shared_kapitza_det_c` | — |
| [`L120`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L120) | `shared_kapitza_det_d` | — |
| [`L125`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L125) | `shared_kapitza_base_pos_ten` | — |
| [`L258`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L258) | `m177_efunctor_preserves_eiso` | **Theorem 177.1 (`m177_efunctor_preserves_eiso`)**: Every E-Functor preserves isomorphisms constructively (`A ≅ B → F(A) ≅ F(B)`). |
| [`L270`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L270) | `m177_eiso_unique_inverse` | **Theorem 177.2 (`m177_eiso_unique_inverse`)**: Uniqueness of inverse morphisms up to `C.equiv` in any `m177_ECategory`. |
| [`L287`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L287) | `m177_sym_monoidal_sliding_interchange` | **Theorem 177.3 (`m177_sym_monoidal_sliding_interchange`)**: Universal parallel-series sliding interchange `(f ⊗ id) ∘ (id ⊗ g) ≈ f ⊗ g ≈ (id ⊗ g) ∘ (f ⊗ id)`. |
| [`L503`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L503) | `m177_formOrderedField_roundtrip_nonvacuous` | Non-vacuity witness for `m177_formOrderedField`: the formed `OrderedField` satisfies `0 < 1` and `1 + 1 ≠ 0`. |
| [`L691`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L691) | `m177_forgetful_tower_faithful_and_composable` | **Theorem 177.4 (`m177_forgetful_tower_faithful_and_composable`)**: The forgetful hierarchy `OrdFld ⥤ NonOrdFld ⥤ CommRing` is strictly faithful at every… |
| [`L711`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L711) | `m177_fieldHom_preserves_neg_sub_nonzero_and_inv` | **Theorem 177.5 (`m177_fieldHom_preserves_neg_sub_nonzero_and_inv`)**: Every `m177_FieldHom K L` preserves additive inverses, subtraction, non-vanishing… |
| [`L755`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L755) | `m177_fieldHom_from_ordered_field_injective` | **Theorem 177.6 (`m177_fieldHom_from_ordered_field_injective`)**: Constructive injectivity (`0 Classical.choice`): any `m177_FieldHom F K` from an… |
| [`L913`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L913) | `m177_complexExt_universal_property` | **Theorem 177.7 (`m177_complexExt_universal_property`)**: **Universal Property of `ComplexExt F` as Initial `(F, j² + 1 = 0)`-Algebra**: For EVERY… |
| [`L957`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L957) | `m177_gf5_model_theoretic_categoricity` | **Theorem 177.8 (`m177_gf5_model_theoretic_categoricity`)**: **Model-Theoretic Categoricity of `GF5` (`𝔽₅`)**: For ANY `[NonOrderedField K]` of characteristic… |
| [`L1131`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1131) | `m177_cochain_pullback_naturality_and_pushforward_adjoint_kcl` | **Theorem 177.9 (`m177_cochain_pullback_naturality_and_pushforward_adjoint_kcl`)**… |
| [`L1215`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1215) | `shared_385_p05_dite_true` | — |
| [`L1222`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1222) | `shared_527_p05_dite_false` | — |
| [`L1239`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1239) | `shared_407_p05_m177_appendVec_castSucc` | — |
| [`L1248`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1248) | `shared_652_p05_m177_appendVec_last` | — |
| [`L1258`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1258) | `m177_nof_finSum_append_and_dot_append` | **Theorem 177.10 (`m177_nof_finSum_append_and_dot_append`)**: Exact block-additivity of `finSum` and bilinear port-power pairing `m175_nof_dot` across… |
| [`L1386`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1386) | `m177_lossless_open_port_closed_under_id_comp_and_tensor` | **Theorem 177.11 (`m177_lossless_open_port_closed_under_id_comp_and_tensor`)**… |
| [`L1419`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1419) | `m177_passive_open_port_closed_under_id_comp_and_tensor` | **Theorem 177.12 (`m177_passive_open_port_closed_under_id_comp_and_tensor`)**: **Universal Compositional Passivity Law over `OrderedField F`**: Thermodynamic… |
| [`L1488`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1488) | `m177_arbitrary_n_port_boucherot_fault_firewall_synthesis` | **Theorem 177.13 (`m177_arbitrary_n_port_boucherot_fault_firewall_synthesis`)**… |
| [`L1700`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1700) | `m177_eiso_groupoid_and_cancellation_laws` | **Theorem 177.14 (`m177_eiso_groupoid_and_cancellation_laws`)**: Groupoid involution, unit, and associativity laws on `m177_EIso` together with universal left… |
| [`L1782`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1782) | `m177_enatTrans_vertical_horizontal_godement_interchange` | **Theorem 177.15 (`m177_enatTrans_vertical_horizontal_godement_interchange`)**: 2-categorical vertical unit and associativity laws, alternate horizontal… |
| [`L1883`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1883) | `m177_enatIso_from_pointwise_eiso_and_automatic_inverse_naturality` | **Theorem 177.16 (`m177_enatIso_from_pointwise_eiso_and_automatic_inverse_naturality`)**: Every `m177_ENatIso` induces pointwise component `m177_EIso`… |
| [`L1933`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L1933) | `m177_eadjunction_hom_setoid_bijection_and_naturality` | **Theorem 177.17 (`m177_eadjunction_hom_setoid_bijection_and_naturality`)**: Every Setoid-enriched adjunction `adj : F ⊣ G` induces a… |
| [`L2029`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2029) | `m177_sym_monoidal_tensor_preserves_eiso_and_braid_conjugation` | **Theorem 177.18 (`m177_sym_monoidal_tensor_preserves_eiso_and_braid_conjugation`)**: In any symmetric monoidal E-category `M`, parallel tensoring and port… |
| [`L2079`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2079) | `shared_414_p177b_complexExt_I_mul_I` | — |
| [`L2088`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2088) | `shared_496_p177b_ordered_eq_zero_or_ne_zero` | — |
| [`L2157`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2157) | `_root_.AxiomaticCircuits.AlgebraStd.Ring.add_left_cancel` | — |
| [`L2168`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2168) | `_root_.AxiomaticCircuits.AlgebraStd.Ring.neg_unique` | — |
| [`L2173`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2173) | `_root_.AxiomaticCircuits.AlgebraStd.Ring.neg_zero` | — |
| [`L2177`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2177) | `_root_.AxiomaticCircuits.lift01_ring_sub_zero` | — |
| [`L2181`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2181) | `_root_.AxiomaticCircuits.lift01_ring_add_add_add_comm` | — |
| [`L2191`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2191) | `_root_.AxiomaticCircuits.AlgebraStd.Ring.neg_add` | — |
| [`L2201`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2201) | `_root_.AxiomaticCircuits.lift01_ring_sub_add_sub_comm` | — |
| [`L2207`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2207) | `_root_.AxiomaticCircuits.AlgebraStd.Ring.mul_zero` | — |
| [`L2215`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2215) | `_root_.AxiomaticCircuits.AlgebraStd.Ring.zero_mul` | — |
| [`L2219`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2219) | `_root_.AxiomaticCircuits.AlgebraStd.Ring.mul_neg` | — |
| [`L2224`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2224) | `_root_.AxiomaticCircuits.AlgebraStd.Ring.neg_mul` | — |
| [`L2228`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2228) | `_root_.AxiomaticCircuits.AlgebraStd.SharedLemmas.cr_mul_sub` | — |
| [`L2232`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2232) | `_root_.AxiomaticCircuits.AlgebraStd.SharedLemmas.cr_sub_mul` | — |
| [`L2248`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2248) | `m177_fieldHom_preserves_div_sq_finSum_and_dot` | **Theorem 177.19 (`m177_fieldHom_preserves_div_sq_finSum_and_dot`)**: Every field homomorphism `f : m177_FieldHom K L` between arbitrary `[NonOrderedField]`s… |
| [`L2292`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2292) | `m177_ordFieldHom_reflects_order_and_pos_cone_rigidity` | **Theorem 177.20 (`m177_ordFieldHom_reflects_order_and_pos_cone_rigidity`)**: Constructive order-reflection & positive-cone rigidity (`0 Classical.choice`… |
| [`L2351`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2351) | `m177_ordered_field_char5_and_complexExt_impossibility_dichotomy` | **Theorem 177.21 (`m177_ordered_field_char5_and_complexExt_impossibility_dichotomy`)**… |
| [`L2392`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2392) | `m177_complexExt_galois_automorphism_rigidity_dichotomy` | **Theorem 177.22 (`m177_complexExt_galois_automorphism_rigidity_dichotomy`)**… |
| [`L2451`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2451) | `m177_complexExt_brahmagupta_normSq_and_cayley_allpass_unitarity` | **Theorem 177.23 (`m177_complexExt_brahmagupta_normSq_and_cayley_allpass_unitarity`)**… |
| [`L2572`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2572) | `m177_gf5_character_orthogonality_and_quadrature_wronskian_lift` | **Theorem 177.24 (`m177_gf5_character_orthogonality_and_quadrature_wronskian_lift`)**… |
| [`L2854`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2854) | `m177_commRing_gaussian_lift_into_gf5_conjugate_pair` | **Theorem 177.25 (`m177_commRing_gaussian_lift_into_gf5_conjugate_pair`)**… |
| [`L2985`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L2985) | `m177_divergence_pushforward_naturality_and_global_charge_conservation` | **Theorem 177.26 (`m177_divergence_pushforward_naturality_and_global_charge_conservation`)**… |
| [`L3059`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L3059) | `m177_cochain_pullback_and_chain_pushforward_functoriality` | **Theorem 177.27 (`m177_cochain_pullback_and_chain_pushforward_functoriality`)**… |
| [`L3218`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L3218) | `m177_kron_quotient_dirichlet_power_invariance_and_passivity` | **Theorem 177.28 (`m177_kron_quotient_dirichlet_power_invariance_and_passivity`)**… |
| [`L3936`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L3936) | `m177_appendVec_split_projections_and_openPort_braid_sym_monoidal` | **Theorem 177.29 (`m177_appendVec_split_projections_and_openPort_braid_sym_monoidal`)**: 1. Exact pointwise split-projection inversion between… |
| [`L3986`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L3986) | `m177_openPort_converse_dagger_and_thermodynamic_reversibility_iff` | **Theorem 177.30 (`m177_openPort_converse_dagger_and_thermodynamic_reversibility_iff`)**: 1. Double-dagger involution `(R†)† ≈ R`, 2. Contravariant cascade… |
| [`L4051`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4051) | `shared_529_p177d_one_div_mul_cancel` | — |
| [`L4058`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4058) | `shared_574_p177d_mul_one_div_cancel` | — |
| [`L4134`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4134) | `m177_nPortIdealTransformer_lossless_eiso_and_quadratic_impedance_reflection` | **Theorem 177.31 (`m177_nPortIdealTransformer_lossless_eiso_and_quadratic_impedance_reflection`)**: Over ANY `[NonOrderedField K]`: 1.… |
| [`L4293`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4293) | `m177_cascade_two_gyrator_banks_equiv_ideal_transformer_and_self_inverse` | **Theorem 177.32 (`m177_cascade_two_gyrator_banks_equiv_ideal_transformer_and_self_inverse`)**: Over ANY `[NonOrderedField K]`: 1. Cascading… |
| [`L4370`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4370) | `m177_nPortSeriesShunt_dissipation_identity_and_cauer_ladder_passivity` | **Theorem 177.33 (`m177_nPortSeriesShunt_dissipation_identity_and_cauer_ladder_passivity`)**: 1. Over ANY `[NonOrderedField K]`, exact multi-port… |
| [`L4473`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4473) | `shared_148_p177e_mul_div_cancel_right` | — |
| [`L4477`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4477) | `shared_948_p177e_div_mul_cancel` | — |
| [`L4481`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4481) | `shared_14_p177e_mul_div_cancel_left` | — |
| [`L4486`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4486) | `shared_49_p177e_eq_of_mul_right_cancel` | — |
| [`L4504`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4504) | `shared_721_p177e_mul_ne_zero` | — |
| [`L4512`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4512) | `_root_.AxiomaticCircuits.m190_s04_mul_lt_mul_of_pos_left` | — |
| [`L4518`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4518) | `_root_.AxiomaticCircuits.m190_s04_mul_lt_mul_of_pos_right` | — |
| [`L4651`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4651) | `shared_135_p177e_c_ofReal_ne_zero` | — |
| [`L4696`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L4696) | `m177_complexExt_sesquilinear_ac_gyrator_and_galois_conjugate_unity_pf` | **Theorem 177.34 (`m177_complexExt_sesquilinear_ac_gyrator_and_galois_conjugate_unity_pf`)**… |
| [`L5042`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L5042) | `shared_803_p177e_nof_finSum_mul_right` | — |
| [`L5546`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L5546) | `m177_pentagrammic_lazarus_overrail_synthesis` | **Theorem 177.35 (`m177_pentagrammic_lazarus_overrail_synthesis`)**… |
| [`L6240`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L6240) | `shared_450_p177f1_nof_sub_neg` | — |
| [`L6251`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L6251) | `shared_655_p177f1_nof_eq_of_mul_right_cancel` | — |
| [`L6256`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L6256) | `shared_137_p177f1_nof_div_eq_div_of_cross_mul` | — |
| [`L6373`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L6373) | `m177_traced_monoidal_feedback_yanking_superposing_and_conservation` | **Theorem 177.36 (`m177_traced_monoidal_feedback_yanking_superposing_and_conservation`)**: 1. **Yanking Untangling Law (`Tr(braid) ≈ extId`)**: tracing the… |
| [`L6562`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L6562) | `m177_feedback_trace_autonomous_persistent_mode_vs_strict_damping_dichotomy` | **Theorem 177.37 (`m177_feedback_trace_autonomous_persistent_mode_vs_strict_damping_dichotomy`)**… |
| [`L6644`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L6644) | `m177_redheffer_star_feedback_einstein_addition_and_ramsauer_transparency` | **Theorem 177.38 (`m177_redheffer_star_feedback_einstein_addition_and_ramsauer_transparency`)**: 1. **Bottom-Up Emergence from Wave Feedback Equations**: over… |
| [`L6967`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L6967) | `m177_three_port_gyrator_triangle_perfect_unidirectional_circulator` | **Theorem 177.39 (`m177_three_port_gyrator_triangle_perfect_unidirectional_circulator`)**… |
| [`L7127`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L7127) | `m177_even_bipartite_four_port_gyrator_ring_antipodal_beamforming_dichotomy` | **Theorem 177.40 (`m177_even_bipartite_four_port_gyrator_ring_antipodal_beamforming_dichotomy`)**… |
| [`L7460`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L7460) | `m177_bipartite_graph_hom_no_self_color_edges_and_pfaffian_parity_dichotomy` | **Theorem 177.41 (`m177_bipartite_graph_hom_no_self_color_edges_and_pfaffian_parity_dichotomy`)**… |
| [`L7822`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L7822) | `shared_270_p177f2_nof_one_div` | — |
| [`L7827`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L7827) | `_root_.AxiomaticCircuits.AlgebraStd.SharedLemmas.nof_add_div` | — |
| [`L7832`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L7832) | `_root_.AxiomaticCircuits.AlgebraStd.SharedLemmas.nof_sub_div` | — |
| [`L7838`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L7838) | `shared_957_p177f2_nof_div_mul_eq_mul_div` | — |
| [`L7846`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L7846) | `shared_340_p177f2_nof_mul_div_mul_left` | — |
| [`L7851`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L7851) | `shared_635_p177f2_nof_div_ne_zero` | — |
| [`L7859`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L7859) | `shared_w2_96_nof_sq_sub` | — |
| [`L8009`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L8009) | `m177_schur_complement_star_mesh_lagrange_dtn_identity` | **Theorem 177.42 (`m177_schur_complement_star_mesh_lagrange_dtn_identity`)**… |
| [`L8272`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L8272) | `m177_three_pin_star_uniqueness_vs_one_loop_calderon_invisibility_cloak` | **Theorem 177.43 (`m177_three_pin_star_uniqueness_vs_one_loop_calderon_invisibility_cloak`)**… |
| [`L8530`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L8530) | `m177_unimodular_abcd_reciprocity_and_blind_dual_end_fault_locator` | **Theorem 177.44 (`m177_unimodular_abcd_reciprocity_and_blind_dual_end_fault_locator`)**… |
| [`L8803`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L8803) | `m177_zobel_boucherot_dual_constant_resistance_all_frequency_diplexer` | **Theorem 177.45 (`m177_zobel_boucherot_dual_constant_resistance_all_frequency_diplexer`)**… |
| [`L8954`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L8954) | `m177_symplectic_cayley_midpoint_conservation_vs_euler_drift_dichotomy` | **Theorem 177.46 (`m177_symplectic_cayley_midpoint_conservation_vs_euler_drift_dichotomy`)**… |
| [`L9146`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L9146) | `m177_gf5_frobenius_and_four_point_ntt_convolution_parseval_inversion` | **Theorem 177.47 (`m177_gf5_frobenius_and_four_point_ntt_convolution_parseval_inversion`)**… |
| [`L9747`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L9747) | `m177_series_parallel_conductance_commutator_and_wheatstone_determinant_iff` | **Theorem 177.48 (`m177_series_parallel_conductance_commutator_and_wheatstone_determinant_iff`)**… |
| [`L10124`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L10124) | `m177_lazarus_unbounded_overrail_scaling_and_optimal_reactance_maximum` | **Theorem 177.49 (`m177_lazarus_unbounded_overrail_scaling_and_optimal_reactance_maximum`)**… |
| [`L10440`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L10440) | `m177_fifty_theorem_categorical_emergent_patterns_master_synthesis` | **Theorem 177.50 (`m177_fifty_theorem_categorical_emergent_patterns_master_synthesis`)**… |
| [`L10564`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L10564) | `shared_594_p177g1_nof_div_sub_div` | — |
| [`L10682`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L10682) | `m177_eyoneda_covariant_contravariant_fully_faithful_lemma` | **Theorem 177.51 (`m177_eyoneda_covariant_contravariant_fully_faithful_lemma`)**… |
| [`L11054`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L11054) | `m177_eadjunction_composition_and_emonad_kleisli_category` | **Theorem 177.52 (`m177_eadjunction_composition_and_emonad_kleisli_category`)**… |
| [`L11272`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L11272) | `m177_openPort_compact_closed_cup_cap_snake_and_transpose_duality` | **Theorem 177.53 (`m177_openPort_compact_closed_cup_cap_snake_and_transpose_duality`)**… |
| [`L11690`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L11690) | `m177_compact_closed_cup_cap_induces_traced_feedback` | **Theorem 177.54 (`m177_compact_closed_cup_cap_induces_traced_feedback`)**… |
| [`L11943`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L11943) | `m177_hyperbolic_mobius_abcd_action_and_characteristic_impedance_fixed_points` | **Theorem 177.55 (`m177_hyperbolic_mobius_abcd_action_and_characteristic_impedance_fixed_points`)**… |
| [`L12153`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L12153) | `shared_462_p177g2_nof_eq_zero_of_mul_eq_zero_left` | — |
| [`L12207`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L12207) | `shared_634_p177g2_nof_mul_div_mul_right` | — |
| [`L12218`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L12218) | `shared_606_p177g2_nof_div_div_cancel_denom` | — |
| [`L12263`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L12263) | `m177_symplectic_2x2_block_group_and_lossless_2port_iff_sl2` | **Theorem 177.56 (`m177_symplectic_2x2_block_group_and_lossless_2port_iff_sl2`)**… |
| [`L12458`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L12458) | `m177_complex_ac_lossless_abcd_conjugate_symplectic_characterization` | **Theorem 177.57 (`m177_complex_ac_lossless_abcd_conjugate_symplectic_characterization`)**… |
| [`L12733`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L12733) | `m177_foster_reactance_frequency_derivative_strict_positivity` | **Theorem 177.58 (`m177_foster_reactance_frequency_derivative_strict_positivity`)**… |
| [`L12846`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L12846) | `m177_bott_duffin_transformerless_balanced_bridge_exact_synthesis` | **Theorem 177.59 (`m177_bott_duffin_transformerless_balanced_bridge_exact_synthesis`)**… |
| [`L13051`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L13051) | `m177_tellegen_adjoint_exact_finite_nudge_sensitivity_and_cohn_theorem` | **Theorem 177.60 (`m177_tellegen_adjoint_exact_finite_nudge_sensitivity_and_cohn_theorem`)**… |
| [`L13261`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L13261) | `shared_404_p177g3_div_lt_of_lt_mul` | — |
| [`L13341`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L13341) | `m177_gf5_quadratic_reciprocity_legendre_and_sum_of_two_squares_classification` | **Theorem 177.61 (`m177_gf5_quadratic_reciprocity_legendre_and_sum_of_two_squares_classification`)**… |
| [`L13750`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L13750) | `m177_projective_line_p1_gf5_six_point_gl2_mobius_transitivity_and_cross_ratio` | **Theorem 177.62 (`m177_projective_line_p1_gf5_six_point_gl2_mobius_transitivity_and_cross_ratio`)**… |
| [`L14373`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L14373) | `m177_passive_braess_voltage_overshoot_and_current_redistribution_dichotomy` | **Theorem 177.63 (`m177_passive_braess_voltage_overshoot_and_current_redistribution_dichotomy`)**… |
| [`L14906`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L14906) | `m177_discrete_laplacian_greens_reciprocity_and_harmonic_maximum_principle` | **Theorem 177.64 (`m177_discrete_laplacian_greens_reciprocity_and_harmonic_maximum_principle`)**… |
| [`L15122`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L15122) | `m177_lazarus_complete_k_survivor_optimal_scaling_hierarchy` | **Theorem 177.65 (`m177_lazarus_complete_k_survivor_optimal_scaling_hierarchy`)**… |
| [`L15501`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L15501) | `_root_.AxiomaticCircuits.ord_add_sub_cancel_right` | — |
| [`L15505`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L15505) | `_root_.AxiomaticCircuits.ord_sub_add_cancel` | — |
| [`L15546`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L15546) | `shared_1_p177g4_mul_lt_mul_right` | — |
| [`L15983`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L15983) | `m177_pt_symmetric_gain_loss_dimer_exceptional_point_and_unbroken_norm_dichotomy` | **Theorem 177.66 (`m177_pt_symmetric_gain_loss_dimer_exceptional_point_and_unbroken_norm_dichotomy`)**… |
| [`L16896`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L16896) | `m177_quarter_wave_abcd_gyrator_inversion_and_standing_wave_vswr_bound` | **Theorem 177.67 (`m177_quarter_wave_abcd_gyrator_inversion_and_standing_wave_vswr_bound`)**… |
| [`L17228`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L17228) | `m177_capacitive_charge_sharing_total_charge_invariance_and_exact_energy_deficit` | **Theorem 177.68 (`m177_capacitive_charge_sharing_total_charge_invariance_and_exact_energy_deficit`)**… |
| [`L17636`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L17636) | `m177_noncommutative_three_capacitor_charge_sharing_braid_inequality` | **Theorem 177.69 (`m177_noncommutative_three_capacitor_charge_sharing_braid_inequality`)**… |
| [`L17882`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L17882) | `m177_seventy_theorem_categorical_emergent_patterns_grand_synthesis` | **Theorem 177.70 (`m177_seventy_theorem_categorical_emergent_patterns_grand_synthesis`)**… |
| [`L18003`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L18003) | `shared_902_p177h1_neg_sub` | — |
| [`L18014`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L18014) | `shared_371_p177h1_three_mul` | — |
| [`L18080`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L18080) | `p177h1_twentyfive_pos` | — |
| [`L18103`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L18103) | `p177h1_two_mul_four` | — |
| [`L18115`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L18115) | `p177h1_four_mul_four` | — |
| [`L18236`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L18236) | `m177_symplectic_uncertainty_zero_point_floor_and_no_cyclic_vacuum_work` | **Theorem 177.71 (`m177_symplectic_uncertainty_zero_point_floor_and_no_cyclic_vacuum_work`)**… |
| [`L18502`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L18502) | `m177_cayley_cutoff_casimir_piston_bulk_cancellation_and_attractive_force` | **Theorem 177.72 (`m177_cayley_cutoff_casimir_piston_bulk_cancellation_and_attractive_force`)**… |
| [`L18799`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L18799) | `m177_lifshitz_impedance_mismatch_attractive_vs_boyer_repulsive_casimir_dichotomy` | **Theorem 177.73 (`m177_lifshitz_impedance_mismatch_attractive_vs_boyer_repulsive_casimir_dichotomy`)**… |
| [`L19577`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L19577) | `m177_mems_casimir_electrostatic_quartic_pullin_bifurcation` | **Theorem 177.74 (`m177_mems_casimir_electrostatic_quartic_pullin_bifurcation`)**… |
| [`L19937`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L19937) | `m177_isothermal_nyquist_zero_point_detailed_balance_vs_rectifier_nogo` | **Theorem 177.75 (`m177_isothermal_nyquist_zero_point_detailed_balance_vs_rectifier_nogo`)**… |
| [`L20153`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L20153) | `shared_2_p177h2_mul_lt_mul_left` | — |
| [`L20246`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L20246) | `m177_dynamical_casimir_parametric_manley_rowe_squeezing_conservation` | **Theorem 177.76 (`m177_dynamical_casimir_parametric_manley_rowe_squeezing_conservation`)**… |
| [`L20538`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L20538) | `m177_acoustic_rf_transmission_line_radiation_pressure_casimir_analog_bridge` | **Theorem 177.77 (`m177_acoustic_rf_transmission_line_radiation_pressure_casimir_analog_bridge`)**… |
| [`L20808`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L20808) | `m177_zero_bias_virtual_ground_casimir_bridge_cold_damping_and_noise_cancellation` | **Theorem 177.78 (`m177_zero_bias_virtual_ground_casimir_bridge_cold_damping_and_noise_cancellation`)**… |
| [`L21261`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L21261) | `m177_casimir_parametric_varactor_adiabatic_frequency_upconversion_manley_rowe` | **Theorem 177.79 (`m177_casimir_parametric_varactor_adiabatic_frequency_upconversion_manley_rowe`)**… |
| [`L21497`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L21497) | `m177_eighty_theorem_categorical_casimir_zpe_and_emergent_hardware_synthesis` | **Theorem 177.80 (`m177_eighty_theorem_categorical_casimir_zpe_and_emergent_hardware_synthesis`)**… |
| [`L21702`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L21702) | `m177_bosonic_fock_commutator_zero_point_floor_and_vacuum_annihilation_iff` | **Theorem 177.81 (`m177_bosonic_fock_commutator_zero_point_floor_and_vacuum_annihilation_iff`)**: From the canonical bosonic commutation norm relation… |
| [`L21817`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L21817) | `m177_zero_point_virial_equipartition_and_circuit_qed_impedance_scaling` | **Theorem 177.82 (`m177_zero_point_virial_equipartition_and_circuit_qed_impedance_scaling`)**: In the Circuit-QED quantum LC ground state (`L = Z₀ / ω₀`… |
| [`L21933`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L21933) | `m177_coupled_oscillator_normal_mode_zero_point_london_dispersion_lowering` | **Theorem 177.83 (`m177_coupled_oscillator_normal_mode_zero_point_london_dispersion_lowering`)**: When two identical harmonic modes (`ω₀ > 0, ħ > 0`) couple… |
| [`L22049`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22049) | `m177_callen_welton_pade_crossover_cryogenic_quantum_vs_room_temp_thermal` | **Theorem 177.84 (`m177_callen_welton_pade_crossover_cryogenic_quantum_vs_room_temp_thermal`)**: 1. **Bose–Einstein Decomposition**… |
| [`L22216`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22216) | `m177_passive_unitary_multiport_vacuum_invariance_and_eighty_five_synthesis` | **Theorem 177.85 (`m177_passive_unitary_multiport_vacuum_invariance_and_eighty_five_synthesis`)**: 1. **Passive Multi-Port Vacuum Annihilation Invariance**… |
| [`L22334`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22334) | `m177_cochain_pullback_naturality_b` | — |
| [`L22494`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22494) | `hochschild_d1_d0_zero` | — |
| [`L22510`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22510) | `hochschild_d2_d1_zero` | — |
| [`L22588`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22588) | `hochschild_deformation_assoc_iff_2cocycle` | — |
| [`L22713`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22713) | `hochschildD1_rbilinear` | The Hochschild coboundary `hochschildD1` maps every `R`-linear 1-cochain to an `R`-bilinear 2-cochain with respect to any `RLinearAlgBimodule`. |
| [`L22889`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22889) | `kelly_right_unitor_tensor` | Kelly (1964) unit coherence Lemma: `ρ_{A ⊗ I} ≈ α_{A, I, I} ≫ (id_A ⊗ ρ_I)`. |
| [`L22970`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22970) | `kelly_left_unitor_unit_eq_right_unitor_unit` | Kelly (1964) unit coherence Theorem: `λ_I ≈ ρ_I` in every `CoherentSymMonoidalECat`. |
| [`L22986`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22986) | `shared_27_p186b_nof_add_div` | — |
| [`L22994`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L22994) | `shared_45_w1a4_sub_le_sub_of_le_of_le` | — |
| [`L23008`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23008) | `shared_62_ar_mul_le_mul_of_nonneg_left` | — |
| [`L23020`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23020) | `shared_83_p183d1_tc_minus_mean` | — |
| [`L23043`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23043) | `shared_90_s08_of_inv_pos` | — |
| [`L23067`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23067) | `shared_93_b10s10_of_left_distrib_sub` | — |
| [`L23071`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23071) | `AlgebraStd.SharedLemmas.cr_add_sub_cancel` | — |
| [`L23075`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23075) | `shared_146_p186i_nof_neg_div` | — |
| [`L23079`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23079) | `shared_153_p184f_inv_mul_distrib` | — |
| [`L23093`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23093) | `shared_159_p187e_lt_asymm` | — |
| [`L23097`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23097) | `AlgebraStd.SharedLemmas.cr_sub_self` | — |
| [`L23101`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23101) | `shared_219_p182_mul_inv_r` | — |
| [`L23105`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23105) | `shared_239_p189c_not_lt_of_le` | — |
| [`L23110`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23110) | `shared_248_n_swap_inner_b` | — |
| [`L23115`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23115) | `shared_262_p186f_nof_div_eq_of_mul_eq` | — |
| [`L23119`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23119) | `shared_301_p182_mul_mul_mul_comm` | — |
| [`L23128`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23128) | `shared_303_p185j_nof_sub_sub` | — |
| [`L23133`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23133) | `lift06_transformer_emergent_reciprocity` | — |
| [`L23138`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23138) | `shared_395_s03_four_cycle_cancel` | — |
| [`L23142`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23142) | `shared_408_p184b_mul_nonneg_of_pos_of_nonneg` | — |
| [`L23150`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23150) | `AlgebraStd.Ring.neg_neg` | — |
| [`L23159`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23159) | `AlgebraStd.Ring.neg_mul_neg` | — |
| [`L23166`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23166) | `shared_423_p188i_nof_add_sub_cancel` | — |
| [`L23173`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23173) | `shared_434_p182_inv_mul_r` | — |
| [`L23177`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23177) | `shared_473_p184g_sq_div` | — |
| [`L23188`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23188) | `shared_489_p185a_eq_of_mul_right_cancel` | — |
| [`L23193`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23193) | `shared_623_p186b_nof_div_add_div` | — |
| [`L23212`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23212) | `shared_687_p186a_add_right_comm` | — |
| [`L23219`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23219) | `shared_689_p185d_complex_normSq_pos` | — |
| [`L23240`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23240) | `shared_730_p187h_nof_div_mul_div` | — |
| [`L23251`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23251) | `shared_742_b10s10_of_right_distrib_sub` | — |
| [`L23255`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23255) | `shared_756_s10_ne_zero_of_pos` | — |
| [`L23261`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23261) | `shared_763_p189c_add_sub_cancel` | — |
| [`L23270`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23270) | `shared_771_b10s09_add_left_comm` | — |
| [`L23274`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23274) | `shared_779_p183e2_rearrange_four` | — |
| [`L23283`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23283) | `AlgebraStd.SharedLemmas.of_mul_inv_rev` | — |
| [`L23302`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23302) | `shared_833_p184g_div_eq_of_eq_mul` | — |
| [`L23306`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23306) | `shared_842_p188j_add_interchange` | — |
| [`L23310`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23310) | `shared_848_p185b_nof_sub_sub_sub_comm` | — |
| [`L23326`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23326) | `shared_851_of_add_right_cancel` | — |
| [`L23341`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23341) | `shared_855_p183e2_inv_inv` | — |
| [`L23354`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23354) | `shared_887_p183d1_mean_minus_th` | — |
| [`L23377`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23377) | `shared_899_p181_inv_lt_inv_of_pos` | — |
| [`L23394`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23394) | `shared_955_p185n_nof_div_mul_eq` | — |
| [`L23400`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23400) | `univ_cr_brahmagupta_two_square` | Canonical Brahmagupta-Fibonacci 2-square identity over ANY `m177_CommRingCore R`. |
| [`L23475`](../../../FieldLean/Algebra/SymmetricMonoidalCategory.lean#L23475) | `shared_w2_61_eq_zero_of_mul_eq_zero_left` | — |
