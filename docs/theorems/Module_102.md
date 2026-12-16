# Module 102: 2D Topological Chern Gyrator-Capacitor Plaquette Lattices (Unidirectional Chiral Corner-Bypass Edge Routing!) & Non-Hermitian Topological Signal Funnels

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_102_Chern_Gyrators_and_Skin_Funnels.lean`](../../lean/modules/Module_102_Chern_Gyrators_and_Skin_Funnels.lean) (`L117,213–L118,649` in `axiomatic_circuits.lean`, **1,437 lines**, **39 public + 0 private = 39 machine-verified theorems**, `0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)
> **Discovery Wave**: Wave 7 · **SPICE Verification**: Pack 19 (1 PASS)
> **Master Index**: [`docs/THEOREM_ENCYCLOPEDIA_INDEX.md`](../THEOREM_ENCYCLOPEDIA_INDEX.md)
> **Release**: `v174` (`2026-12-15`)

## Overview

**Module 102** formalizes 2D Topological Chern Gyrator-Capacitor Plaquette Lattices (Unidirectional Chiral Corner-Bypass Edge Routing!) & Non-Hermitian Topological Signal Funnels strictly bottom-up in stock Lean 4.15.0 (`Init`-only) over an abstract constructive `[OrderedField F]` without assuming conservation laws, reciprocity, or no-go decrees. All 39 public theorems pass `#print axioms` with zero axioms and zero compiler warnings under `-DwarningAsError=true`.

## Complete Index of Public Zero-Axiom Theorems (39 Public + 0 Private = 39 Total)

| # | Lean 4 Symbol | Kind | Zero-Axiom Audit |
| :---: | :--- | :---: | :---: |
| `01` | `AxiomaticCircuits.m102_two_mul_laws` | Supporting Lemma | `0` axioms (`PASS`) |
| `02` | `AxiomaticCircuits.m102_eq_zero_of_eq_neg_self` | Supporting Lemma | `0` axioms (`PASS`) |
| `03` | `AxiomaticCircuits.m102_finSum_mul_right` | Supporting Lemma | `0` axioms (`PASS`) |
| `04` | `AxiomaticCircuits.m102_mul_le_mul_of_nonneg` | Supporting Lemma | `0` axioms (`PASS`) |
| `05` | `AxiomaticCircuits.m102_powF_add` | Supporting Lemma | `0` axioms (`PASS`) |
| `06` | `AxiomaticCircuits.m102_quadBilinearForm_transpose_swap` | Supporting Lemma | `0` axioms (`PASS`) |
| `07` | `AxiomaticCircuits.m102_symmetric_quadBilinearForm_comm` | Supporting Lemma | `0` axioms (`PASS`) |
| `08` | `AxiomaticCircuits.m102_reciprocal_plaquette_cw_eq_ccw` | Supporting Lemma | `0` axioms (`PASS`) |
| `09` | `AxiomaticCircuits.invented_m102_reciprocal_2d_capacitor_grid_time_reversal_no_chiral_circulation_nogo` | Main Theorem | `0` axioms (`PASS`) |
| `10` | `AxiomaticCircuits.m102_gyrator2Port_lossless_and_nonreciprocal` | Supporting Lemma | `0` axioms (`PASS`) |
| `11` | `AxiomaticCircuits.m102_antisymmetrizeCoupling_isSkew` | Supporting Lemma | `0` axioms (`PASS`) |
| `12` | `AxiomaticCircuits.m102_skew_quadBilinearForm_self_zero` | Supporting Lemma | `0` axioms (`PASS`) |
| `13` | `AxiomaticCircuits.m102_plaquette4GyratorMatrix_flux_and_nonreciprocity` | Supporting Lemma | `0` axioms (`PASS`) |
| `14` | `AxiomaticCircuits.invented_m102_2d_plaquette_gyrator_flux_skew_hermitian_lossless_conservation` | Main Theorem | `0` axioms (`PASS`) |
| `15` | `AxiomaticCircuits.m102_lattice2D_vertex_kcl_zero` | Supporting Lemma | `0` axioms (`PASS`) |
| `16` | `AxiomaticCircuits.m102_rectPlaquette_bulk_cancellation` | Supporting Lemma | `0` axioms (`PASS`) |
| `17` | `AxiomaticCircuits.m102_rectPlaquette_perimeter_chiral_circulation` | Supporting Lemma | `0` axioms (`PASS`) |
| `18` | `AxiomaticCircuits.m102_grid2x2_divergence_zero` | Supporting Lemma | `0` axioms (`PASS`) |
| `19` | `AxiomaticCircuits.invented_m102_chiral_perimeter_circulator_lattice_bulk_cancellation_and_edge_mode` | Main Theorem | `0` axioms (`PASS`) |
| `20` | `AxiomaticCircuits.m102_excised_plaquette_exposed_edge_detour` | Supporting Lemma | `0` axioms (`PASS`) |
| `21` | `AxiomaticCircuits.invented_m102_chiral_edge_mode_defect_and_missing_corner_complete_immunity` | Main Theorem | `0` axioms (`PASS`) |
| `22` | `AxiomaticCircuits.m102_plaquette_field_negation_linearity` | Supporting Lemma | `0` axioms (`PASS`) |
| `23` | `AxiomaticCircuits.invented_m102_gyrator_polarity_reversal_flips_topological_chirality` | Main Theorem | `0` axioms (`PASS`) |
| `24` | `AxiomaticCircuits.invented_m102_heterojunction_chern_domain_wall_one_way_interior_highway` | Main Theorem | `0` axioms (`PASS`) |
| `25` | `AxiomaticCircuits.m102_natDist_step_laws` | Supporting Lemma | `0` axioms (`PASS`) |
| `26` | `AxiomaticCircuits.m102_powF_pos` | Supporting Lemma | `0` axioms (`PASS`) |
| `27` | `AxiomaticCircuits.m102_powF_strict_anti` | Supporting Lemma | `0` axioms (`PASS`) |
| `28` | `AxiomaticCircuits.m102_powF_bernoulli_decay_bound` | Supporting Lemma | `0` axioms (`PASS`) |
| `29` | `AxiomaticCircuits.m102_funnelBondCurrent_zero_on_profile` | Supporting Lemma | `0` axioms (`PASS`) |
| `30` | `AxiomaticCircuits.invented_m102_non_hermitian_topological_funnel_universal_interior_harvesting` | Main Theorem | `0` axioms (`PASS`) |
| `31` | `AxiomaticCircuits.m102_pow2_four_and_half_four_identities` | Supporting Lemma | `0` axioms (`PASS`) |
| `32` | `AxiomaticCircuits.invented_m102_exponential_funnel_concentration_gain_over_uniform_chain` | Main Theorem | `0` axioms (`PASS`) |
| `33` | `AxiomaticCircuits.m102_cnhse_sitewise_overlap_identity` | Supporting Lemma | `0` axioms (`PASS`) |
| `34` | `AxiomaticCircuits.invented_m102_critical_non_hermitian_skin_effect_bipolar_ladder_transition` | Main Theorem | `0` axioms (`PASS`) |
| `35` | `AxiomaticCircuits.m102_geometric_finSum_closed_form_and_bound` | Supporting Lemma | `0` axioms (`PASS`) |
| `36` | `AxiomaticCircuits.invented_m102_2d_corner_skin_hybrid_exponential_area_compression` | Main Theorem | `0` axioms (`PASS`) |
| `37` | `AxiomaticCircuits.m102_passive_symmetric_ohmic_identity` | Supporting Lemma | `0` axioms (`PASS`) |
| `38` | `AxiomaticCircuits.invented_m102_active_non_hermitian_funnel_power_rail_first_law_balance` | Main Theorem | `0` axioms (`PASS`) |
| `39` | `AxiomaticCircuits.invented_m102_concrete_l_shaped_corner_bypass_and_16x_funnel_rational_witness` | Main Theorem | `0` axioms (`PASS`) |
