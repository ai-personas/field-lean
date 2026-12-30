# `FieldLean.Hardware.TurnkeyPcbaQuotientLvs`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean)
- **Verified Metrics:** `1,709` lines · `12` public theorems · `4` private theorems · `9` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Quotient-Pool Tag-Blind 3D Copper LVS Symmetry, Boundary Isolation & Single-Pass Verification Zero-axiom constructive symmetry, empty-frontier boundary isolation, and connected-component quotient invariance for single-pass progressive tag-blind 3D copper Layout-Versus-Schematic (LVS).

## Public Zero-Axiom Theorems (`12`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L19`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L19) | `boxDisjointBool_symm` | Exact geometric symmetry of `boxDisjointBool` across axis-aligned micrometer rectangles (`0` axioms). |
| [`L29`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L29) | `blindCuTouchesBool_symm` | Exact geometric symmetry of canonical tag-blind 3D copper contact `blindCuTouchesBool` (`0` axioms). |
| [`L62`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L62) | `fastBlindCuTouchesBool_symm` | **Theorem TKP-LVS1 (`fastBlindCuTouchesBool_symm`)**: Exact symmetry of the X-sorted-antipad 3D copper adjacency predicate `fastBlindCuTouchesBool` across all… |
| [`L101`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L101) | `indexedPrimTouchesBool_symm` | Exact symmetry of layer- and 2D-envelope-pruned adjacency `indexedPrimTouchesBool` (`0` axioms). |
| [`L139`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L139) | `indexedBlindPrim_envelope_and_coord_laws` | — |
| [`L390`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L390) | `frontierEnvelopeK_exists_cover` | — |
| [`L564`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L564) | `partitionFastFrontierGo_spec` | — |
| [`L853`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L853) | `blindBfs_closed_component_boundary_disjoint` | **Theorem TKP-LVS2 (`blindBfs_closed_component_boundary_disjoint`)**: Whenever `expandQuotientBlindBfs` closes a 3D copper connected component with empty… |
| [`L920`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L920) | `extractRootAndUnreachedGo_spec` | — |
| [`L1306`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L1306) | `noDupIdx_reverseAux` | Shared zero-axiom preservation of `NoDupIdx` across `List.reverseAux` (`0` axioms). |
| [`L1318`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L1318) | `indexBlindPrimsGo_noDupIdx` | Shared zero-axiom uniqueness of primitive indices produced by `indexBlindPrimsGo` (`0` axioms). |
| [`L1361`](../../../FieldLean/Hardware/TurnkeyPcbaQuotientLvs.lean#L1361) | `progressive_quotient_blind_lvs_certifies_pin_partition_lvs` | **Theorem TKP-LVS3 (`progressive_quotient_blind_lvs_certifies_pin_partition_lvs`)**: Soundness and connected-component quotient invariance of… |
