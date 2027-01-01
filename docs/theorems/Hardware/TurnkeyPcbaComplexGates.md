# `FieldLean.Hardware.TurnkeyPcbaComplexGates`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaComplexGates.lean`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean)
- **Verified Metrics:** `3,163` lines · `20` public theorems · `45` private theorems · `91` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Multi-Stage Complex Systems, Dynamic Input-Catalog Cost Synthesis & Industry-Above-and-Beyond Signoff Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`) extension of the Turnkey PCBA Hardware Synthesis & Foundry Compiler to multi-rail, multi-stage, multi-channel industrial systems parameterized…

## Public Zero-Axiom Theorems (`20`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L68`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L68) | `multiStageTree_feeder_telescoping_defect_and_core_trop_hom` | **Theorem TKP-X1 (`multiStageTree_feeder_telescoping_defect_and_core_trop_hom`)**: For every SMT feeder fee table `fees : List Nat` and $N$-stage list… |
| [`L195`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L195) | `industrySignoffCone_core_ufunctor_and_opposite_coherence` | **Theorem TKP-X2 (`industrySignoffCone_core_ufunctor_and_opposite_coherence`)**: `IndustrySignoffConeECat` and `forgetSignoffToPhysicalEFunctor` lift via… |
| [`L235`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L235) | `strictBoxK_eq` | Exact continuation identity for `strictBoxK` (`0` axioms). |
| [`L339`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L339) | `strictListK_eq` | Exact continuation identity for `strictListK` (`0` axioms). |
| [`L355`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L355) | `strictBoxListK_eq` | Exact continuation identity for `strictBoxListK` (`0` axioms). |
| [`L423`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L423) | `strictSchemK_eq` | `strictSchemK` evaluates directly to `k s`. |
| [`L456`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L456) | `strictRoutedBoardK_eq` | `strictRoutedBoardK` evaluates directly to `k b`. |
| [`L481`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L481) | `strictLvsOnlyBoardK_eq` | — |
| [`L504`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L504) | `boardPinNetPairs_eq_enumerate_map` | Exact definitional equivalence between `boardPinNetPairs` and `(enumeratePadsWithIdx 0 b.worldPads).map` (`0` axioms). |
| [`L615`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L615) | `gate7_certifies_exact_spice_pin_to_pin_ir_drop_and_copper_conservation` | **Theorem TKP-X0 (`gate7_certifies_exact_spice_pin_to_pin_ir_drop_and_copper_conservation`)**: Whenever `checkPostLayoutIrDropBudgetBool b = true`, for EVERY… |
| [`L662`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L662) | `industryAboveAndBeyondSignoff_entails_all_seven_gates` | **Theorem TKP-X3 (`industryAboveAndBeyondSignoff_entails_all_seven_gates`)**: Passing `checkIndustryAboveAndBeyondSignoffBool b = true` simultaneously… |
| [`L710`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L710) | `validCatalogInputBool_certifies_distinct_skuIndex_and_lcscPart` | **Theorem (`validCatalogInputBool_certifies_distinct_skuIndex_and_lcscPart`)**: Acceptance by the `O(N log N)` catalog input validator certifies pairwise… |
| [`L1250`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L1250) | `submodular_part_pair_dominance_pruning_sound` | **Theorem TKP-X3C (`submodular_part_pair_dominance_pruning_sound`)**: For every distinct-SKU catalog… |
| [`L1516`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L1516) | `submodular_part_triple_dominance_pruning_sound` | **Theorem TKP-X3D (`submodular_part_triple_dominance_pruning_sound`)**: For every distinct-SKU catalog… |
| [`L1696`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L1696) | `submodular_basic_dominance_pruning_sound` | **Theorem TKP-X3B (`submodular_basic_dominance_pruning_sound`)**: For every slot candidate set `cands : List OrderableCotsPart`, arbitrary external… |
| [`L2507`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L2507) | `indexCatalogParts_mem_cat` | Every bucket of `indexCatalogParts cat` is a strict subset of `cat` (`0` axioms). |
| [`L2805`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L2805) | `enumerateIndexedPowerCandidates_parts_mem` | — |
| [`L2962`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L2962) | `enumerateIndexedSubLdoPostCandidates_parts_mem` | — |
| [`L2988`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L2988) | `enumerateIndexedAnalogAfeCandidates_parts_mem` | — |
| [`L3091`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L3091) | `enumerateIndexedTimerChannelCores_parts_mem` | — |
