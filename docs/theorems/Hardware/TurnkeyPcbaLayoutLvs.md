# `FieldLean.Hardware.TurnkeyPcbaLayoutLvs`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean)
- **Verified Metrics:** `2,338` lines · `21` public theorems · `2` private theorems · `111` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Fast Multi-Layer DRC, Tag-Blind 3D Copper LVS & Physical Fab E-Category Continuation of `TurnkeyPcbaLayoutGeometry` (`0` axioms): fast multi-layer IPC copper DRC, tag-blind 3D excised-pour copper LVS, stitched physical board E-category (`PcbaPhysicalFabECat`), and end-to-end 4-family requirement-to-routed-board soundness theorems.

## Public Zero-Axiom Theorems (`21`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L64`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L64) | `revAuxChunk16_eq_reverseAux` | — |
| [`L126`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L126) | `mergeAscByKeyGo_eq_plain` | — |
| [`L204`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L204) | `mergePassByKeyGo_eq_plain` | — |
| [`L279`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L279) | `listLenSortTR_eq_add_length` | — |
| [`L422`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L422) | `indexBlindPrimsChunk16_eq_go` | — |
| [`L526`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L526) | `listLenSortTR_eq_listLenTR` | — |
| [`L587`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L587) | `checkBlindPinPartitionLvsBool_append` | Net-list decomposition law for `checkBlindPinPartitionLvsBool` enabling modular per-slice kernel LVS verification without `maxHeartbeats` overrides (`0`… |
| [`L608`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L608) | `eraseCuNetTag_blind_lvs_strictly_tag_independent` | **Theorem TKP-L2 (`eraseCuNetTag_blind_lvs_strictly_tag_independent`)**: Tag-blind LVS depends **exclusively** on `taggedPrims.map eraseCuNetTag`: any two… |
| [`L735`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L735) | `checkSweepLineSorted_eq_plain` | Zero-axiom equivalence between stride-16 chunked `checkSweepLineSorted` and `checkSweepLineSortedPlain`. |
| [`L835`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L835) | `footprintNetlistEquiv_preserves_drc_and_blind_lvs` | **Physical Layout Functoriality Theorem (`footprintNetlistEquiv_preserves_drc_and_blind_lvs`, `0` axioms)**: Whenever two synthesized schematics `s1` and `s2`… |
| [`L1103`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L1103) | `layoutFunctor_core_unatTrans_coherence` | **Theorem TKP-L3 (`layoutFunctor_core_unatTrans_coherence`)**: `zeroSheetResRecoveryENatTrans` transforms via `smcToCoreUNatTrans` into a verified… |
| [`L1131`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L1131) | `synthesizeAndRouteTurnkeyBoard_certified` | **Theorem TKP-L4 (`synthesizeAndRouteTurnkeyBoard_certified`)**: Whenever `synthesizeAndRouteTurnkeyBoard spec = some board`: 1. `board.schem` satisfies… |
| [`L1197`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L1197) | `corridorChainResUohm_append` | — |
| [`L1206`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L1206) | `corridorChainResUohm_reverse` | — |
| [`L1364`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L1364) | `expandHStripToPourMax_contains_and_unobstructed` | Zero-axiom lemma: `expandHStripToPourMax` always contains its input and preserves unobstructedness. |
| [`L1390`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L1390) | `expandVStripToPourMax_contains_and_unobstructed` | Zero-axiom lemma: `expandVStripToPourMax` always contains its input and preserves unobstructedness. |
| [`L1512`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L1512) | `expandCorridorChainInPour_preserves_valid` | **Theorem TKP-L8 (`expandCorridorChainInPour_preserves_valid`, `0` axioms)**: Maximal-width obstacle-free corridor expansion `expandCorridorChainInPour`… |
| [`L1693`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L1693) | `findExpandedGndCorridorToSpine_sound` | Exact zero-axiom soundness of `findExpandedGndCorridorToSpine`: every returned expanded corridor is a certified `validCopperCorridorBool` reaching… |
| [`L1868`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L1868) | `findParallelGndCorridorsToSpine_sound` | **Theorem TKP-L9 (`findParallelGndCorridorsToSpine_sound`, `0` axioms)**: Whenever `findParallelGndCorridorsToSpine` returns a parallel 2-corridor witness… |
| [`L2044`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L2044) | `checkExcisedGndPourConnectivityBool_certifies_lowZ_path_connected` | **Zero-Axiom Low-Impedance Split-Ground Immunity Theorem (`checkExcisedGndPourConnectivityBool_certifies_path_connected`)**: Whenever… |
| [`L2326`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean#L2326) | `checkExcisedGndPourConnectivityBool_certifies_path_connected` | Backward-compatible projection certifying geometric `≥ 400 µm` corridor path-connectedness (`0` axioms). |
