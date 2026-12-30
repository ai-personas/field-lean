# `FieldLean.Hardware.TurnkeyPcbaComplexSystems`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean)
- **Verified Metrics:** `1,548` lines · `12` public theorems · `6` private theorems · `61` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Multi-Stage System Net Gluing, Proof-Based Compiler & Industrial Signoff Continuation of `TurnkeyPcbaComplexGates` (`0` axioms): multi-stage schematic net gluing, parametric end-to-end compiler (`compileComplexSystemWithCatalog`) enforcing 7-gate physical/PI signoff + proof-based continuous physics + catalog provenance, global turnkey…

## Public Zero-Axiom Theorems (`12`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L380`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L380) | `checkSystemAggregateCurrentBudgetBool_all_rails_bounded` | **Theorem TKP-X4B (`checkSystemAggregateCurrentBudgetBool_all_rails_bounded`)**: For every non-base multi-stage `SystemGraphSpec` passing… |
| [`L435`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L435) | `checkSystemGraphElectricalTargetBool_sound_for_all_stages` | **Theorem TKP-X4C (`checkSystemGraphElectricalTargetBool_sound_for_all_stages`)**: Structural soundness across all 4 multi-stage constructors: whenever… |
| [`L809`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L809) | `synthesizeComplexSystemWithCatalog_sound_and_cost_optimal` | Soundness and global turnkey cost-optimality of `synthesizeComplexSystemWithCatalog` (`0` axioms). |
| [`L853`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L853) | `compileComplexSystemWithCatalog_end_to_end_verified` | **Theorem TKP-X4 (`compileComplexSystemWithCatalog_end_to_end_verified`)**: Master Parametric Zero-Axiom Correctness Theorem for Dynamic Input-Catalog… |
| [`L910`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L910) | `compileComplexSystemBundle_end_to_end_industry_verified` | Default-catalog corollary (`compileComplexSystemBundle_end_to_end_industry_verified`). |
| [`L1010`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1010) | `tkpCombineTwoSliceBoardSignoff` | Combine a zero-search `synthesizeComplexSystemWithCatalog` witness, a non-LVS 6-gate + physics DFM witness, and two tag-blind LVS net-slice witnesses (`0`… |
| [`L1072`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1072) | `tkpCombineFourSliceBoardSignoff` | Combine a zero-search `synthesizeComplexSystemWithCatalog` witness, a non-LVS 6-gate + physics DFM witness, and four 5-to-6-net tag-blind LVS net-slice… |
| [`L1157`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1157) | `dynamicCatalog_branch_and_bound_argMin_equivalence` | **Theorem TKP-X8 (`dynamicCatalog_branch_and_bound_argMin_equivalence`)**: Zero-axiom lazy branch-and-bound equivalence for dynamic input-catalog synthesis… |
| [`L1213`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1213) | `tkpCombineSinglePassBoardSignoff` | Combine a zero-search `synthesizeComplexSystemWithCatalog` witness, a non-LVS 6-gate + physics DFM witness, and ONE single-pass `tkpCheckProgressiveBoardLvs`… |
| [`L1290`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1290) | `tkpCombineAllGatesProgressiveSignoff` | Combine `synthesizeComplexSystemWithCatalog = some schem` with ONE single-routing, single-pass `tkpCheckAllGatesProgressive` certificate (`0` axioms, `0`… |
| [`L1392`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1392) | `tkpCheckNonLvsGates_of_split` | Zero-axiom conjunction recombination of `tkpCheckNonLvsDrcOnly` and `tkpCheckNonLvsTailGates`. |
| [`L1415`](../../../FieldLean/Hardware/TurnkeyPcbaComplexSystems.lean#L1415) | `tkpCombinePreRoutedTwoSliceSignoff` | Certifies `(compileComplexSystemWithCatalog cat sys).isSome = true` and `minComps` from a pre-routed `board` witness evaluated **once** (`0` duplicate… |
