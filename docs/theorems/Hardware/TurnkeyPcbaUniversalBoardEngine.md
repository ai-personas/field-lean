# `FieldLean.Hardware.TurnkeyPcbaUniversalBoardEngine`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean)
- **Verified Metrics:** `2,351` lines · `22` public theorems · `0` private theorems · `64` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Universal Multi-Layer, Arbitrary-Footprint & Linear `KdDrcWitness` PCBA Board Engine Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`, `0 warnings`, `0 maxHeartbeats` overrides) executable multi-layer PCBA board engine and universal certification hub wiring `TurnkeyPcbaSpatialStackupCategory`…

## Public Zero-Axiom Theorems (`22`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L315`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L315) | `nat_lt_four_cases` | Zero-axiom finite case-split eliminator for `i < 4` (`0` axioms). |
| [`L334`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L334) | `nat_ne_of_beq_false` | Zero-axiom `Nat` inequality from Boolean `(a == b) = false` (`0` axioms). |
| [`L378`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L378) | `intLtBool_implies_lt` | Exact soundness of kernel-primitive `intLtBool` into propositional `Int` order `<` (`0` axioms). |
| [`L441`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L441) | `boxDisjointBool_implies_boxDisjoint` | Exact soundness of executable `boxDisjointBool` into propositional `boxDisjoint` (`0` axioms). |
| [`L462`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L462) | `checkPairwiseDiffNetDisjoint_implies_PairwiseDiffNetDisjoint` | Bridge from executable `checkPairwiseDiffNetDisjoint = true` to propositional `PairwiseDiffNetDisjoint` (`0` axioms). |
| [`L504`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L504) | `kdTree_witness_implies_PairwiseDiffNetDisjoint` | Direct zero-axiom bridge connecting `TKP-SCAL35A` (`KdDrcWitness`) into `TKP-SCAL30/32/33` (`PairwiseDiffNetDisjoint`) in linear `O(M)` verification steps… |
| [`L511`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L511) | `boxSeparatedBy_implies_boxDisjoint` | Positive clearance separation `boxSeparatedBy cMin` (`0 < cMin`) implies strict `boxDisjoint` (`0` axioms). |
| [`L541`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L541) | `bgaGridPads_contained_in_hull` | Symbolic `O(1)` bounding-hull containment for EVERY ball in `bgaGridPads rows cols pitch padW` (independent of `rows` and `cols` — zero kernel list expansion… |
| [`L614`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L614) | `replicateChannelArray_contained_in_hull` | Symbolic `O(1)` bounding-hull containment for EVERY primitive in `replicateChannelArray K strideX proto` (independent of `K` — zero kernel list expansion, `0`… |
| [`L712`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L712) | `embedFourSignalToEightLayer_freshPlanes_valid` | Proof that the 4 inserted internal reference planes `freshPlanes8L` are strictly disjoint from the image `{0, 2, 5, 7}` of `emb4SigTo8L`, stay `< 8`, and are… |
| [`L805`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L805) | `bga1024_8layer_1025comp_universal_certified` | — |
| [`L1346`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L1346) | `universal_gerber_headers_percent_free` | **Theorem (`universal_gerber_headers_percent_free`)**: Zero-axiom Ucamco RS-274X header compliance and file-count theorem (`0` axioms): 1.… |
| [`L1482`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L1482) | `intLeBool_implies_le` | Exact soundness of kernel-primitive `intLeBool` into propositional `Int` order `≤` (`0` axioms). |
| [`L1506`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L1506) | `boxDisjoint_implies_boxDisjointBool` | Exact completeness of propositional `boxDisjoint` into executable `boxDisjointBool` (`0` axioms). |
| [`L1556`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L1556) | `box_int_splitX_disjoint_sound` | Integer X-split gluing soundness (`0` axioms): if a valid box `q` (`q.x1 ≤ q.x2`) is strictly disjoint from BOTH integer X-halves `{ b with x2 := c }` and… |
| [`L1605`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L1605) | `box_int_splitY_disjoint_sound` | Integer Y-split gluing soundness (`0` axioms): if a valid box `q` (`q.y1 ≤ q.y2`) is strictly disjoint from BOTH integer Y-halves `{ b with y2 := c }` and… |
| [`L1623`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L1623) | `bspDrcTree_sound` | **Master Complete Integer Cut-Splitting BSP DRC Reflection Theorem (`bspDrcTree_sound`)**: For ANY `t : BspDrcTree` and ANY list of valid tagged 2D boxes… |
| [`L1907`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L1907) | `bspDrcTree_certifies_checkPairwiseDiffNetDisjoint` | Direct reflection of a valid `BspDrcTree` certificate into the reference `O(N^2)` Boolean specification `checkPairwiseDiffNetDisjoint xs = true` (`0` axioms). |
| [`L1966`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L1966) | `bspDrcTree_certifies_non_guillotine_pinwheel_drc` | **Pinwheel Separation Theorem (`bspDrcTree_certifies_non_guillotine_pinwheel_drc`)**: Proves strict expressiveness separation between unsplit k-d trees… |
| [`L2324`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L2324) | `saCompactBuck5v_synthesis_eq` | Schematic synthesis provenance: `saCompactBuck5vSchem` equals the live catalog synthesis of `buck_5v` (`0` axioms). |
| [`L2329`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L2329) | `saCompactBuck5v_pads_and_silkscreen_faithful` | Geometric faithfulness: materialized `worldPads` and `silkTopSegs` of `saCompactBuck5vBoard` exactly match IPC-7351B expansion of… |
| [`L2339`](../../../FieldLean/Hardware/TurnkeyPcbaUniversalBoardEngine.lean#L2339) | `saCompactBuck5v_external_layout_checkOnly_certified` | **Oracle-Independent Zero-Axiom Check-Only Certification of Externally SA-Optimized `buck_5v`**: Certifies the externally SA-placed, 2-layer Manhattan… |
