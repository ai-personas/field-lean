# `FieldLean.Hardware.TurnkeyPcbaComplexGates`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaComplexGates.lean`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean)
- **Verified Metrics:** `2,288` lines · `14` public theorems · `23` private theorems · `90` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Multi-Stage Complex Systems, Dynamic Input-Catalog Cost Synthesis & Industry-Above-and-Beyond Signoff Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`) extension of the Turnkey PCBA Hardware Synthesis & Foundry Compiler to multi-rail, multi-stage, multi-channel industrial systems parameterized…

## Public Zero-Axiom Theorems (`14`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L68`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L68) | `multiStageTree_feeder_telescoping_defect_and_core_trop_hom` | **Theorem TKP-X1 (`multiStageTree_feeder_telescoping_defect_and_core_trop_hom`)**: For every SMT feeder fee table `fees : List Nat` and $N$-stage list… |
| [`L195`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L195) | `industrySignoffCone_core_ufunctor_and_opposite_coherence` | **Theorem TKP-X2 (`industrySignoffCone_core_ufunctor_and_opposite_coherence`)**: `IndustrySignoffConeECat` and `forgetSignoffToPhysicalEFunctor` lift via… |
| [`L235`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L235) | `strictBoxK_eq` | Exact continuation identity for `strictBoxK` (`0` axioms). |
| [`L339`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L339) | `strictListK_eq` | Exact continuation identity for `strictListK` (`0` axioms). |
| [`L355`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L355) | `strictBoxListK_eq` | Exact continuation identity for `strictBoxListK` (`0` axioms). |
| [`L422`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L422) | `strictSchemK_eq` | `strictSchemK` evaluates directly to `k s`. |
| [`L455`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L455) | `strictRoutedBoardK_eq` | `strictRoutedBoardK` evaluates directly to `k b`. |
| [`L480`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L480) | `strictLvsOnlyBoardK_eq` | — |
| [`L503`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L503) | `boardPinNetPairs_eq_enumerate_map` | Exact definitional equivalence between `boardPinNetPairs` and `(enumeratePadsWithIdx 0 b.worldPads).map` (`0` axioms). |
| [`L614`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L614) | `gate7_certifies_exact_spice_pin_to_pin_ir_drop_and_copper_conservation` | **Theorem TKP-X0 (`gate7_certifies_exact_spice_pin_to_pin_ir_drop_and_copper_conservation`)**: Whenever `checkPostLayoutIrDropBudgetBool b = true`, for EVERY… |
| [`L661`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L661) | `industryAboveAndBeyondSignoff_entails_all_seven_gates` | **Theorem TKP-X3 (`industryAboveAndBeyondSignoff_entails_all_seven_gates`)**: Passing `checkIndustryAboveAndBeyondSignoffBool b = true` simultaneously… |
| [`L1230`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L1230) | `submodular_part_pair_dominance_pruning_sound` | **Theorem TKP-X3C (`submodular_part_pair_dominance_pruning_sound`)**: For every distinct-SKU catalog… |
| [`L1496`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L1496) | `submodular_part_triple_dominance_pruning_sound` | **Theorem TKP-X3D (`submodular_part_triple_dominance_pruning_sound`)**: For every distinct-SKU catalog… |
| [`L1676`](../../../FieldLean/Hardware/TurnkeyPcbaComplexGates.lean#L1676) | `submodular_basic_dominance_pruning_sound` | **Theorem TKP-X3B (`submodular_basic_dominance_pruning_sound`)**: For every slot candidate set `cands : List OrderableCotsPart`, arbitrary external… |
