# `FieldLean.Hardware.TurnkeyPcbaLayoutLvs`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutLvs.lean)
- **Verified Metrics:** `1,160` lines · `12` public theorems · `1` private theorems · `67` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Fast Multi-Layer DRC, Tag-Blind 3D Copper LVS & Physical Fab E-Category Continuation of `TurnkeyPcbaLayoutGeometry` (`0` axioms): fast multi-layer IPC copper DRC, tag-blind 3D excised-pour copper LVS, stitched physical board E-category (`PcbaPhysicalFabECat`), and end-to-end 4-family requirement-to-routed-board soundness theorems.

## Public Zero-Axiom Theorems (`12`)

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
