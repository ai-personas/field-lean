# `FieldLean.Hardware.TurnkeyPcbaLayoutGeometry`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean)
- **Verified Metrics:** `2,355` lines · `11` public theorems · `34` private theorems · `117` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Multi-Pad Auto-Placer, 2-Layer Manhattan Trace/Via/Antipad-Pour Router & Tag-Blind 3D Copper LVS Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`) physical PCB layout synthesis and geometric verification in stock Lean 4.15.0: 1.…

## Public Zero-Axiom Theorems (`11`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L232`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L232) | `netStarBranchResMohm_conserves_extracted_trace_res` | **Theorem TKP-L0A (`netStarBranchResMohm_conserves_extracted_trace_res`)**: For every routed PCBA board `b` and net `nid` with `1 ≤ pinCnt`: 1. Every branch… |
| [`L428`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L428) | `excisedPour_antipad_strict_isolation_theorem` | **Theorem TKP-L1 (`excisedPour_antipad_strict_isolation_theorem`)**: Any `B_Cu` trace or plated through-hole / via barrel whose bottom copper box `botBox` is… |
| [`L583`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L583) | `forceListRevOpt_eq_some_reverseAux` | Shared zero-axiom soundness of `forceListRevOpt` (`0` axioms). |
| [`L635`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L635) | `listAllChunk16_eq_all` | Exact zero-axiom equivalence `listAllChunk16 p xs = xs.all p` (`0` axioms). |
| [`L1248`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L1248) | `renderStrokeTextGo_contained_in_envelope` | Every emitted forward stroke of `renderStrokeTextGo` lies strictly inside `textStrokeEnvelopeBox` (`0` axioms). |
| [`L1321`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L1321) | `renderMirroredStrokeTextGo_contained_in_envelope` | Every emitted X-mirrored bottom silkscreen stroke of `renderMirroredStrokeTextGo` lies strictly inside `mirroredTextEnvelopeBox` (`0` axioms). |
| [`L1395`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L1395) | `botSilkscreenSegs_contained_in_botSilkTextBox` | **Theorem TKP-L0B (`botSilkscreenSegs_contained_in_botSilkTextBox`)**: 100% of the X-mirrored strokes emitted into `B_SilkS.gbo` by… |
| [`L1495`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L1495) | `interval_channel_packing_disjoint` | **Theorem TKP-L1B (`interval_channel_packing_disjoint`)**: Whenever two horizontal trunks on the same `yTrack` satisfy… |
| [`L1736`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L1736) | `thtGndThermalReliefBoxes_preserve_four_500um_spokes` | **Theorem TKP-L0C (`thtGndThermalReliefBoxes_preserve_four_500um_spokes`)**: Every THT `GND` pad's 4 corner `%LPC*%` thermal-relief cutouts are strictly… |
| [`L1856`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L1856) | `topSilkOverlaySegs_contained_in_topSilkOverlayBoxes` | **Theorem TKP-L0D (`topSilkOverlaySegs_contained_in_topSilkOverlayBoxes`)**: Every single RefDes vector stroke and Pin-1 cross-tick emitted into `F_SilkS.gto`… |
| [`L2344`](../../../FieldLean/Hardware/TurnkeyPcbaLayoutGeometry.lean#L2344) | `placeAndRoutePcbaBoard_schem` | Structural projection theorem: `(placeAndRoutePcbaBoard schem).schem = schem` (`0` axioms). |
