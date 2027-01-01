# `FieldLean.Hardware.TurnkeyPcbaComplexSystems`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean)
- **Verified Metrics:** `3,597` lines · `28` public theorems · `9` private theorems · `85` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Multi-Stage System Net Gluing, Proof-Based Compiler & Industrial Signoff Continuation of `TurnkeyPcbaComplexGates` (`0` axioms): multi-stage schematic net gluing, parametric end-to-end compiler (`compileComplexSystemWithCatalog`) enforcing 7-gate physical/PI signoff + proof-based continuous physics + catalog provenance, global turnkey…

## Public Zero-Axiom Theorems (`28`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L380`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L380) | `checkSystemAggregateCurrentBudgetBool_all_rails_bounded` | **Theorem TKP-X4B (`checkSystemAggregateCurrentBudgetBool_all_rails_bounded`)**: For every non-base multi-stage `SystemGraphSpec` passing… |
| [`L435`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L435) | `checkSystemGraphElectricalTargetBool_sound_for_all_stages` | **Theorem TKP-X4C (`checkSystemGraphElectricalTargetBool_sound_for_all_stages`)**: Structural soundness across all 4 multi-stage constructors: whenever… |
| [`L1099`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1099) | `sortByNatKeyAsc_mem_iff` | Membership preservation of structural $O(P \log P)$ bottom-up merge sort `sortByNatKeyAsc` (`0` axioms). |
| [`L1311`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1311) | `enumerateIndexedSystemGraph_parts_mem` | Every component of every schematic enumerated by `enumerateIndexedSystemGraph` draws its part exclusively from the input catalog `cat` (`0` axioms). |
| [`L1469`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1469) | `dynamicCatalog_branch_and_bound_argMin_equivalence` | **Theorem TKP-X8 (`dynamicCatalog_branch_and_bound_argMin_equivalence`)**: Zero-axiom lazy branch-and-bound equivalence for dynamic input-catalog synthesis… |
| [`L1523`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1523) | `dynamicUniqueUsedParts_feederSum_mono` | Feeder-fee monotonicity over deduplicated `dynamicUniqueUsedParts` (`0` axioms): whenever every part in `l1` appears in `l2` and `l1, l2` agree on… |
| [`L1705`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1705) | `dynamicCatalogTurnkeyCostMicroUsd_append_ge` | **Theorem (`dynamicCatalogTurnkeyCostMicroUsd_append_ge`)**: Admissible submodular lower bound for downstream stage extension (`0` axioms): whenever two part… |
| [`L1742`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1742) | `dynamicCatalogTurnkeyCostMicroUsd_filter_le` | **Theorem (`dynamicCatalogTurnkeyCostMicroUsd_filter_le`)**: Filtering a component list by any predicate `pred` never increases dynamic turnkey BOM + feeder… |
| [`L1802`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1802) | `subtreePrunedStageBnB_sound_and_global_optimal` | **Theorem TKP-X8B (`subtreePrunedStageBnB_sound_and_global_optimal`)**: Genuine subtree-pruning Branch-and-Bound soundness & global optimality (`0` axioms)… |
| [`L2058`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2058) | `validCatalogInputBool_skuIndex_unique_feeder` | Helper: valid input catalogs assign unique `feederMicroUsd` per `skuIndex` (`0` axioms). |
| [`L2131`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2131) | `expandStageOneStep_parts_mem` | Catalog provenance preservation across any single stage expansion `expandStageOneStep` (`0` axioms). |
| [`L2203`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2203) | `expandStageChain_append_mem_iff` | Exact chain-concatenation associativity for `expandStageChain` (`0` axioms). |
| [`L2247`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2247) | `expandStageChain_systemStageChain_mem_iff` | Exact equivalence between flattened `expandStageChain ic (systemStageChain sys)` and recursive `enumerateIndexedSystemGraph ic sys` (`0` axioms). |
| [`L2277`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2277) | `permanentCoreCostLowerBound_le_total` | `permanentCoreCostLowerBound p ≤ schemDynamicTurnkeyCostMicroUsd p` for every catalog-valid `p` (`0` axioms). |
| [`L2296`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2296) | `permanentCoreCostLowerBound_step_mono` | Single-step monotonicity of `permanentCoreCostLowerBound` across ANY stage extension (`0` axioms). |
| [`L2477`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2477) | `permanentCoreCostLowerBound_chain_mono_and_admissible` | Multi-stage chain monotonicity & leaf admissibility of `permanentCoreCostLowerBound` (`0` axioms): For ANY finite chain `stages` of downstream extensions… |
| [`L2508`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2508) | `stageParentLowerBound_step_admissible` | Single-step admissibility of exact `stageParentLowerBound` for ANY catalog-valid partial schematic `p` and ANY child `c ∈ expandStageOneStep ic stage p` (`0`… |
| [`L2615`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2615) | `recursiveSortedStageBnBAux_sound_and_global_optimal` | **Theorem TKP-X8C (`recursiveSortedStageBnBAux_sound_and_global_optimal`)**: Zero-axiom soundness, catalog provenance, and global turnkey cost-optimality of… |
| [`L2915`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2915) | `synthesizeComplexSystemWithCatalog_mem_sound_and_cost_optimal` | Membership + soundness + global turnkey cost-optimality of production `synthesizeComplexSystemWithCatalog` (backed directly by **recursive multi-depth**… |
| [`L2945`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2945) | `synthesizeComplexSystemWithCatalog_sound_and_cost_optimal` | Soundness and global turnkey cost-optimality of `synthesizeComplexSystemWithCatalog` (`0` axioms). |
| [`L2968`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L2968) | `compileComplexSystemWithCatalog_end_to_end_verified` | **Theorem TKP-X4 (`compileComplexSystemWithCatalog_end_to_end_verified`)**: Master Parametric Zero-Axiom Correctness Theorem for Dynamic Input-Catalog… |
| [`L3025`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L3025) | `compileComplexSystemBundle_end_to_end_industry_verified` | Default-catalog corollary (`compileComplexSystemBundle_end_to_end_industry_verified`). |
| [`L3125`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L3125) | `tkpCombineTwoSliceBoardSignoff` | Combine a zero-search `synthesizeComplexSystemWithCatalog` witness, a non-LVS 6-gate + physics DFM witness, and two tag-blind LVS net-slice witnesses (`0`… |
| [`L3187`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L3187) | `tkpCombineFourSliceBoardSignoff` | Combine a zero-search `synthesizeComplexSystemWithCatalog` witness, a non-LVS 6-gate + physics DFM witness, and four 5-to-6-net tag-blind LVS net-slice… |
| [`L3262`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L3262) | `tkpCombineSinglePassBoardSignoff` | Combine a zero-search `synthesizeComplexSystemWithCatalog` witness, a non-LVS 6-gate + physics DFM witness, and ONE single-pass `tkpCheckProgressiveBoardLvs`… |
| [`L3339`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L3339) | `tkpCombineAllGatesProgressiveSignoff` | Combine `synthesizeComplexSystemWithCatalog = some schem` with ONE single-routing, single-pass `tkpCheckAllGatesProgressive` certificate (`0` axioms, `0`… |
| [`L3441`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L3441) | `tkpCheckNonLvsGates_of_split` | Zero-axiom conjunction recombination of `tkpCheckNonLvsDrcOnly` and `tkpCheckNonLvsTailGates`. |
| [`L3464`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L3464) | `tkpCombinePreRoutedTwoSliceSignoff` | Certifies `(compileComplexSystemWithCatalog cat sys).isSome = true` and `minComps` from a pre-routed `board` witness evaluated **once** (`0` duplicate… |
