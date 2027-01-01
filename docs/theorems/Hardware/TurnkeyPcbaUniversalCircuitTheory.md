# `FieldLean.Hardware.TurnkeyPcbaUniversalCircuitTheory`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean)
- **Verified Metrics:** `2,198` lines · `18` public theorems · `65` private theorems · `58` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Universal EDA Categorical & Mathematical Circuit Theory (`TKP-GEN26`–`TKP-GEN29`) Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`, `0 warnings`, `0 maxHeartbeats` overrides, `0` degenerate thin `equiv`) genuinely **non-thin** Setoid-enriched categorical and mathematical foundations for universal PCBA / EDA…

## Public Zero-Axiom Theorems (`18`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L364`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L364) | `connected_orthogonal_chain_len_ge_span` | **Theorem TKP-GEN26A (`connected_orthogonal_chain_len_ge_span`)**: Constructive Manhattan chain lower bound (`0` axioms): for ANY contiguous chain… |
| [`L461`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L461) | `orthogonal_segs_split_horiz_vert` | Orthogonal decomposition lemma: for any list of orthogonal segments (`y1 = y2 ∨ x1 = x2`), horizontal segments capture 100% of `Δx` wirelength, vertical… |
| [`L512`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L512) | `spanning_tree_wirelength_ge_hpwl` | **Theorem TKP-GEN26B (`spanning_tree_wirelength_ge_hpwl`)**: Zero-axiom Steiner / spanning-tree Half-Perimeter Wirelength (HPWL) lower bound: For ANY… |
| [`L613`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L613) | `placementMetricUCat_non_thin` | **Theorem TKP-GEN26C (`placementMetricUCat_non_thin`)**: Constructive non-thinness of `PlacementMetricUCat` separating a compact `12 mm` (`12000 µm`)… |
| [`L651`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L651) | `effectiveRes_pos` | Every `SeriesParallelCopperNet F` has strictly positive effective resistance (`0` axioms). |
| [`L662`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L662) | `effectiveCond_pos` | Every `SeriesParallelCopperNet F` has strictly positive effective conductance (`0` axioms). |
| [`L675`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L675) | `effectiveCond_eq_inv` | **Exact Series-Parallel Conductance-Resistance Duality (`effectiveCond_eq_inv`)**: For EVERY `SeriesParallelCopperNet F` over ANY `[OrderedField F]`… |
| [`L730`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L730) | `conductanceMonoidUCat_non_thin` | Constructive non-thinness of `ConductanceMonoidUCat F`: `0 ≠ 1` (`0` axioms). |
| [`L784`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L784) | `parallelCopperNetworkUCat_non_thin` | Constructive non-thinness of `ParallelCopperNetworkUCat F`: single strip (`G = 1`) vs. two parallel strips (`G = 2`) (`0` axioms). |
| [`L816`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L816) | `rayleigh_parallel_corridor_strict_impedance_drop` | **Theorem TKP-GEN27A (`rayleigh_parallel_corridor_strict_impedance_drop`)**: Zero-axiom Rayleigh parallel monotonicity and strict ground-impedance drop over… |
| [`L922`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L922) | `natParallelResUohm_bounds_orderedField_harmonic` | **Theorem TKP-GEN27B (`natParallelResUohm_bounds_orderedField_harmonic`)**: Exact integer-to-continuum parallel-impedance ceiling bridge (`0` axioms): for ANY… |
| [`L1139`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L1139) | `passive_network_tellegen_real_power_nonneg` | **Theorem TKP-GEN28A (`passive_network_tellegen_real_power_nonneg`)**: Zero-axiom universal Tellegen passive-network power theorem over ANY `[OrderedField F]`… |
| [`L1418`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L1418) | `arbitraryCircuitBlockUCat_non_thin` | Constructive non-thinness of `ArbitraryCircuitBlockUCat F`: empty identity block vs. loaded `85°C` resistive subblock (`0` axioms). |
| [`L1433`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L1433) | `arbitrary_circuit_block_composition_preserves_cost_thermal_passivity_nyquist` | **Theorem TKP-GEN28B (`arbitrary_circuit_block_composition_preserves_cost_thermal_passivity_nyquist`)**: Universal arbitrary-circuit multi-net composition… |
| [`L1552`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L1552) | `triangleCover_exact_primal_optimum` | **Theorem TKP-GEN29A (`triangleCover_exact_primal_optimum`)**: Every combination in `triangleCoverStages` costs at least `6000000 µUSD` (`$6.00`), and… |
| [`L1661`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L1661) | `submodular_feeder_integrality_gap_obstruction` | **Theorem TKP-GEN29B (`submodular_feeder_integrality_gap_obstruction`)**: Zero-axiom unclosable 25% (`$1.50`) Lagrangian integrality-gap obstruction: 1. For… |
| [`L1912`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L1912) | `nodeDualLB_admissible` | Admissibility of `nodeDualLB`: for ANY dual-feasible `remDual` and ANY suffix completion `tail ∈ remCands`, `nodeDualLB` never overestimates exact completed… |
| [`L2168`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalCircuitTheory.lean#L2168) | `dual_guided_bnb_exact_with_nonzero_gap` | **Theorem TKP-GEN29C (`dual_guided_bnb_exact_with_nonzero_gap`)**: Zero-axiom universal exactness of the live dual-bound-tightened branch-and-bound solver… |
