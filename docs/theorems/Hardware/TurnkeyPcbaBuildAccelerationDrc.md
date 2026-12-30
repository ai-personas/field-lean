# `FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean)
- **Verified Metrics:** `2,075` lines · `16` public theorems · `6` private theorems · `52` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Certified O(M log M) Tag-Blind LVS & Unified Fast Signoff Factorization Continuation of `TurnkeyPcbaSweepLineDrc` (`0` axioms): O(M log M) balanced-BST proper-coloring homomorphism & spanning-forest reflection certifying `checkBlindPinPartitionLvsBool`, plus unified single-routing fast 7-gate + proof-based physics signoff factorization.

## Public Zero-Axiom Theorems (`16`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L54`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L54) | `buildNatBst_lookup_mem` | Soundness of `natBstLookup` on `buildNatBst`: any `some v` returned for key `k` guarantees `(k, v) ∈ xs` (`0` axioms, `0` ordering assumptions needed!). |
| [`L395`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L395) | `properColoring_blocks_diffColor_touch` | Soundness of `checkProperGeometricColoringBool` (`0` axioms): any two touching primitives in `indexed` MUST carry identical color… |
| [`L602`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L602) | `expandFastBlindShrinkBfs_preserves_color` | **Coloring Homomorphism Invariance of Tag-Blind BFS (`0` axioms, ZERO SHORTS)**: If every pair of touching primitives in `indexed` shares the same color, then… |
| [`L707`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L707) | `expandFastBlindShrinkBfs_reaches_primPath` | **BFS Hop-Bounded Completeness (`0` axioms, ZERO OPENS)**: If `indexed` has unique primitive indices (`NoDupIdx indexed`) and there exists a valid 3D copper… |
| [`L1038`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1038) | `certified_coloring_and_spanning_forest_implies_blind_lvs` | **Breakthrough Zero-Axiom Theorem (`certified_coloring_and_spanning_forest_implies_blind_lvs`)**: For ANY tag-erased 3D copper primitives `blindPrims`, ANY… |
| [`L1546`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1546) | `certifiedBoardBlindLvs_implies_pinPartitionLvs` | Zero-axiom soundness bridge: `checkCertifiedBoardBlindLvsBool b = true` certifies full tag-blind 3D copper LVS `checkBlindPinPartitionLvsBool` over 100% of… |
| [`L1571`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1571) | `fastTableDivisionFreeIrDrop_certifies_postLayoutIrDropBudget` | Soundness of `checkFastTableDivisionFreeIrDropBudgetBool` (`0` axioms): certifies Gate 7. |
| [`L1628`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1628) | `unified_fast_seven_gate_certifies_industry_signoff` | **Unified Fast 7-Gate Signoff Soundness (`0` axioms)**: Passing `checkUnifiedFastSevenGatesBool b = true` certifies the full canonical 7-gate… |
| [`L1690`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1690) | `unified_fast_all_gates_certifies_compile` | **Master Single-Routing End-to-End Signoff Theorem (`0` axioms)**: Combines `synthesizeComplexSystemWithCatalog cat sys = some schem` with ONE single… |
| [`L1720`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1720) | `shallowBoardK_eq` | — |
| [`L1778`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1778) | `certifiedBoardBlindLvsSplit_implies_pinPartitionLvs` | Zero-axiom combination of independent Zero-Shorts (`checkBoardBlindLvsColoringBool`) and Zero-Opens (`checkBoardBlindLvsSpanningBool`) certificates into exact… |
| [`L1883`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1883) | `unified_fast_all_gates_certifies_compile_split` | **Split-Budget Fast End-to-End Signoff Theorem (`0` axioms)**: Combines 3 low-heartbeat sub-certificates (`checkSplitDrcOnlyBool`… |
| [`L1945`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1945) | `unified_fast_all_gates_certifies_compile_fourWay` | **Four-Way Ultra-Low-Heartbeat Fast Signoff Theorem (`0` axioms)**: Splits Gate 2 into independent Zero-Shorts (`checkSplitLvsColoringBool`) and Zero-Opens… |
| [`L2009`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2009) | `asciiGlyphLocalStrokes_in_cell_bounds` | Zero-axiom geometric enclosure proof for every ASCII Hershey glyph stroke (`0 ≤ x ≤ 380`, `0 ≤ y ≤ 620`): every stroke emitted by `renderStrokeTextGo` lies… |
| [`L2026`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2026) | `synthesizeAndRoute_isSome_of_industry_signoff` | Zero-duplication reuse bridge (`0` axioms): transfers an already-verified 7-gate signoff certificate… |
| [`L2047`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2047) | `synthesizeAndRoute_isSome_of_geomEquiv` | Zero-axiom geometric-invariance transfer bridge: transfers an already-verified 7-gate signoff certificate on `schemRef` to ANY… |
