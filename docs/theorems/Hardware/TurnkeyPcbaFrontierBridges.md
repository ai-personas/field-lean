# `FieldLean.Hardware.TurnkeyPcbaFrontierBridges`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean)
- **Verified Metrics:** `2,486` lines · `13` public theorems · `0` private theorems · `23` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Frontier Compiler Bridges (2-Kharitonov, Heterogeneous Cut Packing & Dual Fast-Path) Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`, `0 warnings`, `0 maxHeartbeats` overrides) bridges connecting the foundational obstruction & stability theorems of `TurnkeyPcbaObstructionsAndFrontier` directly…

## Public Zero-Axiom Theorems (`13`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L60`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L60) | `routhHurwitz_quartic_2corner_kharitonov_iff` | **Sharp 2-Kharitonov Quartic Stability Theorem (`routhHurwitz_quartic_2corner_kharitonov_iff`)**: Anderson–Jury–Mansour (1987) sharp 2-polynomial Kharitonov… |
| [`L177`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L177) | `routhHurwitz_quartic_4kharitonov_iff` | **Classical 4-Kharitonov Quartic Stability Equivalence (`routhHurwitz_quartic_4kharitonov_iff`)**: Exact classical 4-polynomial Kharitonov theorem… |
| [`L212`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L212) | `checkBoardProofBasedPhysicsBool_certifies_interval_routhHurwitz_kharitonov` | **Live Compiler Bridge (`checkBoardProofBasedPhysicsBool_certifies_interval_routhHurwitz_kharitonov`)**: Bridges the executable… |
| [`L468`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L468) | `skQuarticPolyBounds_encloses_continuous_sallenKey_poly` | **Exact Continuous Sallen–Key Quartic Enclosure & 2-Kharitonov Closure (`skQuarticPolyBounds_encloses_continuous_sallenKey_poly`)**: Over ANY… |
| [`L773`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L773) | `skQuarticPolyBounds_certifies_unnormalized_sPlane_stability` | **End-to-End Unnormalized Physical `s`-Plane Sallen–Key 2-Kharitonov Bridge (`0` axioms)**: Composes `skQuarticPolyBounds_encloses_continuous_sallenKey_poly`… |
| [`L827`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L827) | `checkBoardProofBasedPhysicsBool_certifies_excised_pour_connected` | **Live Split-Ground Immunity Bridge (`checkBoardProofBasedPhysicsBool_certifies_excised_pour_connected`)**: Bridges the executable… |
| [`L847`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L847) | `synthesizeComplexSystemWithDualHint_sound_and_optimal` | **Live Self-Certifying Primal–Dual Fast-Path Synthesis Optimality (`synthesizeComplexSystemWithDualHint_sound_and_optimal`)**: Bridges the executable… |
| [`L1128`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L1128) | `manhattan_cut_congestion_heterogeneous_packing_bound` | **Heterogeneous-Width Manhattan Cut-Line Packing Theorem (`manhattan_cut_congestion_heterogeneous_packing_bound`)**: Generalizes… |
| [`L1363`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L1363) | `routedBoard_cutLine_bcu_tracks_packing_bound` | **Concrete Board-Level Cut-Line Packing Theorem (`routedBoard_cutLine_bcu_tracks_packing_bound`)**: Bridges… |
| [`L1707`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L1707) | `parseGerberFs46Coord_emitGerberFs46Coord_roundtrip` | **Zero-Axiom Gerber `%FSLAX46Y46*%` Coordinate Serialization Roundtrip (`parseGerberFs46Coord_emitGerberFs46Coord_roundtrip`)**: Inductive base-10 decoding… |
| [`L1796`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L1796) | `emitGerberFs46Coord_injective` | Direct injectivity of Gerber `%FSLAX46Y46*%` coordinate serialization on all of `Int` (`0` axioms). |
| [`L2085`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L2085) | `kharitonov_2corner_margin_contravariant_uFunctor_and_stability_iff` | **Order-Theoretic / Thin-Preorder Functorial Certificate TKP-CAT19 (`kharitonov_2corner_margin_contravariant_uFunctor_and_stability_iff`)**: Thin-poset… |
| [`L2471`](../../../FieldLean/Hardware/TurnkeyPcbaFrontierBridges.lean#L2471) | `stageExtension_coslice_cone_pruning_sound` | **Order-Theoretic / Thin-Preorder Functorial Certificate TKP-CAT21 (`stageExtension_coslice_cone_pruning_sound`)**: Thin-preorder… |
