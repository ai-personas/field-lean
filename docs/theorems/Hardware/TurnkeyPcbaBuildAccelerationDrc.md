# `FieldLean.Hardware.TurnkeyPcbaBuildAccelerationDrc`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean)
- **Verified Metrics:** `2,454` lines · `21` public theorems · `6` private theorems · `62` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Certified O(M log M) Tag-Blind LVS & Unified Fast Signoff Factorization Continuation of `TurnkeyPcbaSweepLineDrc` (`0` axioms): O(M log M) balanced-BST proper-coloring homomorphism & spanning-forest reflection certifying `checkBlindPinPartitionLvsBool`, plus unified single-routing fast 7-gate + proof-based physics signoff factorization.

## Public Zero-Axiom Theorems (`21`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L89`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L89) | `buildNatBst_complete_unbounded` | **Theorem (`buildNatBst_complete_unbounded`)**: For EVERY list `xs : List (Nat × α)` of arbitrary length `M` (no hardcoded `4,095` cap!)… |
| [`L261`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L261) | `buildNatBst_lookup_mem` | Soundness of `natBstLookup` on `buildNatBst`: any `some v` returned for key `k` guarantees `(k, v) ∈ xs` (`0` axioms, `0` ordering assumptions needed!). |
| [`L604`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L604) | `properColoring_blocks_diffColor_touch` | Soundness of `checkProperGeometricColoringBool` (`0` axioms): any two touching primitives in `indexed` MUST carry identical color… |
| [`L811`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L811) | `expandFastBlindShrinkBfs_preserves_color` | **Coloring Homomorphism Invariance of Tag-Blind BFS (`0` axioms, ZERO SHORTS)**: If every pair of touching primitives in `indexed` shares the same color, then… |
| [`L916`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L916) | `expandFastBlindShrinkBfs_reaches_primPath` | **BFS Hop-Bounded Completeness (`0` axioms, ZERO OPENS)**: If `indexed` has unique primitive indices (`NoDupIdx indexed`) and there exists a valid 3D copper… |
| [`L1247`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1247) | `certified_coloring_and_spanning_forest_implies_blind_lvs` | **Breakthrough Zero-Axiom Theorem (`certified_coloring_and_spanning_forest_implies_blind_lvs`)**: For ANY tag-erased 3D copper primitives `blindPrims`, ANY… |
| [`L1755`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1755) | `certifiedBoardBlindLvs_implies_pinPartitionLvs` | Zero-axiom soundness bridge: `checkCertifiedBoardBlindLvsBool b = true` certifies full tag-blind 3D copper LVS `checkBlindPinPartitionLvsBool` over 100% of… |
| [`L1780`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1780) | `fastTableDivisionFreeIrDrop_certifies_postLayoutIrDropBudget` | Soundness of `checkFastTableDivisionFreeIrDropBudgetBool` (`0` axioms): certifies Gate 7. |
| [`L1837`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1837) | `unified_fast_seven_gate_certifies_industry_signoff` | **Unified Fast 7-Gate Signoff Soundness (`0` axioms)**: Passing `checkUnifiedFastSevenGatesBool b = true` certifies the full canonical 7-gate… |
| [`L1899`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1899) | `unified_fast_all_gates_certifies_compile` | **Master Single-Routing End-to-End Signoff Theorem (`0` axioms)**: Combines `synthesizeComplexSystemWithCatalog cat sys = some schem` with ONE single… |
| [`L1929`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1929) | `shallowBoardK_eq` | — |
| [`L1987`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L1987) | `certifiedBoardBlindLvsSplit_implies_pinPartitionLvs` | Zero-axiom combination of independent Zero-Shorts (`checkBoardBlindLvsColoringBool`) and Zero-Opens (`checkBoardBlindLvsSpanningBool`) certificates into exact… |
| [`L2092`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2092) | `unified_fast_all_gates_certifies_compile_split` | **Split-Budget Fast End-to-End Signoff Theorem (`0` axioms)**: Combines 3 low-heartbeat sub-certificates (`checkSplitDrcOnlyBool`… |
| [`L2154`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2154) | `unified_fast_all_gates_certifies_compile_fourWay` | **Four-Way Ultra-Low-Heartbeat Fast Signoff Theorem (`0` axioms)**: Splits Gate 2 into independent Zero-Shorts (`checkSplitLvsColoringBool`) and Zero-Opens… |
| [`L2218`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2218) | `asciiGlyphLocalStrokes_in_cell_bounds` | Zero-axiom geometric enclosure proof for every ASCII Hershey glyph stroke (`0 ≤ x ≤ 380`, `0 ≤ y ≤ 620`): every stroke emitted by `renderStrokeTextGo` lies… |
| [`L2235`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2235) | `synthesizeAndRoute_isSome_of_industry_signoff` | Zero-duplication reuse bridge (`0` axioms): transfers an already-verified 7-gate signoff certificate… |
| [`L2256`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2256) | `synthesizeAndRoute_isSome_of_geomEquiv` | Zero-axiom geometric-invariance transfer bridge: transfers an already-verified 7-gate signoff certificate on `schemRef` to ANY… |
| [`L2334`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2334) | `checkOnly_board_fourWay_certifies_all_gates_and_physics` | **Pure Check-Only Four-Way Board Certification Theorem (`0` axioms)**: For ANY pre-routed `board : RoutedPcbaBoard` (from our router OR any external untrusted… |
| [`L2394`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2394) | `checkOnly_board_fourWay_certifies_compile` | **Pure Check-Only Four-Way End-to-End Compilation Theorem (`0` axioms)**: Combines `synthesizeComplexSystemWithCatalog cat sys = some schem`, ONE pre-routed… |
| [`L2416`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2416) | `checkOnly_board_allGates_certifies_all_gates_and_physics` | Unified single-predicate convenience bridge from `checkBoardOnlyAllGatesBool` (`0` axioms). |
| [`L2436`](../../../FieldLean/Hardware/TurnkeyPcbaBuildAccelerationDrc.lean#L2436) | `checkOnly_board_allGates_certifies_compile` | Unified single-predicate end-to-end compilation bridge from `checkBoardOnlyAllGatesBool` (`0` axioms). |
