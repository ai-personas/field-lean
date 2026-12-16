# Module 107: Signed Negative-Resistance Graph Topology, Effective-Resistance Global Stability Threshold (`g · R_eff < 1`), Sherman–Morrison Anti-Monotonicity, & Harary Gauge Balance

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_107_Signed_Negative_Resistance_Graphs.lean`](../../lean/modules/Module_107_Signed_Negative_Resistance_Graphs.lean) (`L120,688–L121,378` in `axiomatic_circuits.lean`, **691 lines**, **21 public + 0 private = 21 machine-verified theorems**, `0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)
> **Discovery Wave**: Wave 7 · **SPICE Verification**: Pack 20 (1 PASS)
> **Master Index**: [`docs/THEOREM_ENCYCLOPEDIA_INDEX.md`](../THEOREM_ENCYCLOPEDIA_INDEX.md)
> **Release**: `v174` (`2026-12-15`)

## Overview

**Module 107** formalizes Signed Negative-Resistance Graph Topology, Effective-Resistance Global Stability Threshold (`g · R_eff < 1`), Sherman–Morrison Anti-Monotonicity, & Harary Gauge Balance strictly bottom-up in stock Lean 4.15.0 (`Init`-only) over an abstract constructive `[OrderedField F]` without assuming conservation laws, reciprocity, or no-go decrees. All 21 public theorems pass `#print axioms` with zero axioms and zero compiler warnings under `-DwarningAsError=true`.

## Complete Index of Public Zero-Axiom Theorems (21 Public + 0 Private = 21 Total)

| # | Lean 4 Symbol | Kind | Zero-Axiom Audit |
| :---: | :--- | :---: | :---: |
| `01` | `AxiomaticCircuits.m107_parallelogram_identity` | Supporting Lemma | `0` axioms (`PASS`) |
| `02` | `AxiomaticCircuits.invented_m107_passive_network_effective_resistance_cauchy_schwarz_variational_bound` | Main Theorem | `0` axioms (`PASS`) |
| `03` | `AxiomaticCircuits.invented_m107_signed_graph_single_negative_resistor_global_passivity_iff_reff_bound` | Main Theorem | `0` axioms (`PASS`) |
| `04` | `AxiomaticCircuits.invented_m107_sherman_morrison_edge_addition_effective_resistance_formula` | Main Theorem | `0` axioms (`PASS`) |
| `05` | `AxiomaticCircuits.invented_m107_sherman_morrison_cross_pair_reverse_rayleigh_antimonotonicity` | Main Theorem | `0` axioms (`PASS`) |
| `06` | `AxiomaticCircuits.invented_m107_multi_negative_edge_leverage_sum_global_stability` | Main Theorem | `0` axioms (`PASS`) |
| `07` | `AxiomaticCircuits.invented_m107_complete_graph_kv_single_negative_edge_exact_threshold` | Main Theorem | `0` axioms (`PASS`) |
| `08` | `AxiomaticCircuits.invented_m107_signed_triangle_k3_negative_net_edge_global_passivity` | Main Theorem | `0` axioms (`PASS`) |
| `09` | `AxiomaticCircuits.invented_m107_tree_cut_bridge_zero_negative_net_conductance_tolerance_nogo` | Main Theorem | `0` axioms (`PASS`) |
| `10` | `AxiomaticCircuits.invented_m107_harary_balanced_signed_graph_gauge_positivity_isomorphism` | Main Theorem | `0` axioms (`PASS`) |
| `11` | `AxiomaticCircuits.invented_m107_frustrated_odd_cycle_signed_gauge_impossibility_nogo` | Main Theorem | `0` axioms (`PASS`) |
| `12` | `AxiomaticCircuits.invented_m107_signed_series_kron_elimination_sign_flip_across_pole` | Main Theorem | `0` axioms (`PASS`) |
| `13` | `AxiomaticCircuits.invented_m107_negative_resistance_reflection_amplifier_super_unity_power_gain` | Main Theorem | `0` axioms (`PASS`) |
| `14` | `AxiomaticCircuits.invented_m107_circulator_negative_resistance_unidirectional_matched_amplifier` | Main Theorem | `0` axioms (`PASS`) |
| `15` | `AxiomaticCircuits.invented_m107_active_negative_resistance_interconnect_loss_cancellation` | Main Theorem | `0` axioms (`PASS`) |
| `16` | `AxiomaticCircuits.invented_m107_negative_conductance_q_factor_multiplication` | Main Theorem | `0` axioms (`PASS`) |
| `17` | `AxiomaticCircuits.invented_m107_cycle_redundancy_expands_negative_conductance_stability_margin` | Main Theorem | `0` axioms (`PASS`) |
| `18` | `AxiomaticCircuits.invented_m107_bipartite_all_negative_coupling_harary_balance` | Main Theorem | `0` axioms (`PASS`) |
| `19` | `AxiomaticCircuits.invented_m107_subcritical_signed_rc_mesh_strict_lyapunov_decay` | Main Theorem | `0` axioms (`PASS`) |
| `20` | `AxiomaticCircuits.invented_m107_signed_active_network_power_rail_first_law_conservation` | Main Theorem | `0` axioms (`PASS`) |
| `21` | `AxiomaticCircuits.invented_m107_constructive_signed_triangle_and_reflection_gain_witness` | Main Theorem | `0` axioms (`PASS`) |
