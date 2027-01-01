# `FieldLean.Hardware.TurnkeyPcbaSweepLineDrc`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean)
- **Verified Metrics:** `2,049` lines · `28` public theorems · `5` private theorems · `45` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Build-Time & Spatial DRC/Signoff Acceleration Theorems Zero-axiom constructive build-time and `whnf` signoff acceleration theorems for the parametric Turnkey PCBA compiler (`0` axioms: `0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`), covering:

## Public Zero-Axiom Theorems (`28`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L48`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L48) | `unique_sku_catalog_provenance_certificate_sound` | Soundness of the SKU-keyed catalog provenance certificate (`0` axioms): `checkBoardPlacedBySkuKeyBool cat b = true` entails… |
| [`L105`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L105) | `routed_board_single_pass_signoff_factorization` | Single-pass pre-routed board signoff factorization (`0` axioms): given an explicit pre-routed board witness `board` with… |
| [`L154`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L154) | `insertBoxAscByX1_preserves_sorted_and_membership` | `sortBoxesAscByX1` establishes `BoxesSortedByX1` and preserves exact box membership (`0` axioms). |
| [`L196`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L196) | `sortedBoxesByX1_tail_disjoint_of_strict_x_gap` | Spatial X-gap tail-pruning theorem (`0` axioms): if `b2 :: tail` satisfies `BoxesSortedByX1` and `intLtBool b1.x2 b2.x1 = true`, then `b1` is disjoint from… |
| [`L245`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L245) | `sweepLineSortedBoxes_certifies_quadratic_pairwise_disjoint` | Acceptance by the early-terminating ascending-`x1` sweep-line checker certifies the full quadratic all-pairs disjointness specification (`0` axioms). |
| [`L309`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L309) | `sortedTaggedBoxesByX1_diffNet_tail_pruning_sound` | Multi-net ascending-`x1` tail-pruning and sorting soundness (`0` axioms). |
| [`L407`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L407) | `fastMergeSortByX1_sorted_and_mem` | Exact soundness of the production `O(M log M)` bottom-up merge sort `fastMergeSortByX1` from `TurnkeyPcbaLayoutLvs`: guarantees both ascending-key order and… |
| [`L889`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L889) | `productionSweepLine_certifies_pairwise_diffNet_drc` | **Production Sweep-Line Copper DRC Soundness (`0` axioms)**: Acceptance by the actual production `O(M log M)` bottom-up merge-sort sweep-line DRC checker… |
| [`L995`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L995) | `sweepLineDiffNetDisjoint_certifies_quadratic_diffNet_drc` | Acceptance by `checkSweepLineDiffNetDisjointBool` (now backed by `O(M log M)` bottom-up merge sort `fastMergeSortByX1`) certifies the quadratic distinct-net… |
| [`L1052`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1052) | `productionSweepLine_output_sensitive_step_bound` | **Theorem (`productionSweepLine_output_sensitive_step_bound`)**: Exact output-sensitive complexity bound of the ascending-`x1` sweep-line DRC scan (`0`… |
| [`L1083`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1083) | `nat_mul_div_le_of_cross_mul_le` | Cross-multiplied division-free upper-bound transfer (`0` axioms) over `Nat.ble`. |
| [`L1182`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1182) | `divisionFreeIrDropBudget_certifies_postLayoutIrDropBudget` | Soundness bridge (`0` axioms): `checkDivisionFreeIrDropBudgetBool` certifies Gate 7 (`checkPostLayoutIrDropBudgetBool`) with exact 2-branch SPICE star-branch… |
| [`L1257`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1257) | `synthesizeAndRouteTurnkeyBoard_of_preRouted_gate` | Factor `synthesizeAndRouteTurnkeyBoard` through pre-evaluated `schem` and `board` witnesses once the combined DRC + blind-LVS gate holds (`0` axioms, `0`… |
| [`L1276`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1276) | `synthesizeAndRouteTurnkeyBoard_preRouted_witness_sound` | Eliminates full-candidate `decide` re-evaluation by factoring `synthesizeAndRouteTurnkeyBoard` into pre-routed `schem`/`board` witnesses with split DRC and… |
| [`L1304`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1304) | `synthesizeAndRouteTurnkeyBoard_preRouted_certified` | Direct 4-way electrical, IPC DRC / blind-LVS, and global BOM + feeder cost-optimality certification from pre-routed `schem` and `board` witnesses (`0` axioms). |
| [`L1326`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1326) | `complexSystem_preRouted_witness_compiles_with_catalog` | General catalog-parametric pre-routed witness compilation soundness across any `SystemGraphSpec`, avoiding unshared kernel thunk re-evaluation (`0` axioms… |
| [`L1352`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1352) | `baseBoard_preRouted_witness_compiles_with_catalog` | Certifies `(compileComplexSystemWithCatalog cat (.baseBoard spec)).isSome = true` in `O(1)` proof nodes (`0` `decide`, `0` axioms) from pre-routed `schem` and… |
| [`L1367`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1367) | `boxContained_transmits_boxDisjoint_left` | Corridor-inclusion pruning (`0` axioms): `feat ⊆ corr` and `fid ∩ corr = ∅` implies `fid ∩ feat = ∅`. |
| [`L1444`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1444) | `corridorPrunedSmemaFiducials_certifies_smemaOpticalFiducials` | Soundness of corridor-pruned SMEMA optical fiducial verification (`Gate 5` accelerator). |
| [`L1581`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1581) | `cachedBoardFeatureBoxes_keepout_eq` | Cached single-pass feature boxes produce the exact Gate 3 board-edge copper keepout decision. |
| [`L1619`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1619) | `cachedBoardFeatureBoxes_smemaFiducials_eq` | Cached single-pass feature boxes produce the exact Gate 5 SMEMA optical fiducial decision. |
| [`L1647`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1647) | `antipadSplitByX2_prunes_low_bucket_unconditionally` | Unconditional low-`x2` antipad pruning (`0` assumptions on `b`): `ap.x2 < splitX ≤ b.x2` forces `false`. |
| [`L1682`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1682) | `antipadSplitByX1_prunes_high_bucket_unconditionally` | Symmetric high-`x1` antipad pruning (`0` assumptions on `b`): `b.x1 ≤ splitX < ap.x1` forces `false`. |
| [`L1779`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1779) | `spatialBucketedAntipadContain_eq_any_boxContained` | Exact `Bool` equality between midpoint-bucketed antipad query and `aps.any (boxContainedBool b)`. |
| [`L1793`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1793) | `boxDisjointBool_of_antipadEnvelope_disjoint` | If `ap` lies inside bucket `env` and `b` is disjoint from `env`, then `b` and `ap` are bilaterally disjoint. |
| [`L1920`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1920) | `bucketedAntipadPruning_eq_excisedPourTouchesBox` | Exact `Bool` equivalence between envelope-pruned spatial bucket scan and flat `excisedPourTouchesBox`. |
| [`L1949`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1949) | `fusedTraceKeepoutAndOrthogonal_eq_conj` | Single-pass trace-keepout + Manhattan orthogonality fusion equals the 2-pass conjunction (`0` axioms). |
| [`L1984`](../../../FieldLean/Hardware/TurnkeyPcbaSweepLineDrc.lean#L1984) | `singlePassNetResTable_lookup_eq_netExtractedTraceResMohm` | Single-pass `(netId, accum)` table construction matches `netExtractedTraceResMohm` & pad counts (`0` axioms). |
