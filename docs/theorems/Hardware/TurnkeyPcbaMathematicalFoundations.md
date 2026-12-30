# `FieldLean.Hardware.TurnkeyPcbaMathematicalFoundations`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean)
- **Verified Metrics:** `2,476` lines · `20` public theorems · `18` private theorems · `40` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Mathematical, Geometric, Homological & Categorical Foundations Zero-axiom (`0` axioms) mathematical foundations for automated printed-circuit-board synthesis, multi-layer geometry, cross-scale foundry serialization, and parametric component-catalog optimization:

## Public Zero-Axiom Theorems (`20`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L87`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L87) | `skuMaskSubset_refl_and_trans` | Preorder, union-inclusion, and SMT feeder-fee monotonicity laws for `skuMaskSubset`. |
| [`L193`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L193) | `turnkeyCost_marginal_feeder_antitone` | Exact marginal feeder decomposition and antitonicity of incremental SMT feeder setup fees. |
| [`L358`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L358) | `skuFeederFee_submodular_diminishing_returns` | Discrete submodular diminishing-marginal-returns theorem for SMT feeder setup fees and turnkey BOMs. |
| [`L435`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L435) | `turnkeyTropicalBellman_stage_selection_monotone` | Tropical min-plus (`UTrop Nat`) dynamic-programming stage-selection monotonicity theorem. |
| [`L595`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L595) | `skuMaskUnion_semilattice_assoc` | Strict associativity of the join-semilattice `(SkuMask, skuMaskUnion)` across masks of arbitrary lengths, ensuring well-definedness of the semilattice… |
| [`L610`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L610) | `skuMaskInter_union_cocycle_balance` | Subtraction-free associative 2-cocycle balance on `(SkuMask, skuMaskUnion)` for the shared-feeder defect `Δ(A, B) = skuFeederFee fees (skuMaskInter A B)`. |
| [`L659`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L659) | `feederDefect_semilattice_two_cocycle_identity` | Associative 2-cocycle identity (`δ² Δ = 0`) and exact 2-coboundary trivialization (`Δ = δ¹(skuFeederFee fees)`) for the lax monoidal SMT feeder-consolidation… |
| [`L768`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L768) | `pourTouchesBotFeature_antitone_in_antipad_cover` | Antitone Galois excision monotonicity of clear-polarity (`%LPC*%`) antipad planes. |
| [`L817`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L817) | `boxDisjoint_of_strict_x_separation` | Soundness of strict X-axis interval separation for axis-aligned micrometer bounding boxes. |
| [`L827`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L827) | `excisedPlane_galois_antitone_and_sweepLine_pruning_soundness` | Joint Galois antipad-excision monotonicity and X-ordered sweep-line pruning soundness. |
| [`L1032`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L1032) | `rotatePt90_fourfold_identity` | Four-fold periodicity of `rotatePt90` across all elements of `Rot90`. |
| [`L1044`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L1044) | `rotatePt90_norm_sq_invariance` | Euclidean squared-norm preservation (`rx^2 + ry^2 = dx^2 + dy^2`) of `rotatePt90` on `ℤ × ℤ`. |
| [`L1067`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L1067) | `rotateDim90_area_and_perimeter_invariance` | Area (`rw * rh = w * h`) and half-perimeter (`rw + rh = w + h`) invariance of `rotateDim90`. |
| [`L1081`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L1081) | `rot90_cyclic_action_and_minkowski_clearance_invariance` | Cyclic `ℤ/4ℤ` group action laws of `Rot90` on 2D footprint pads and Manhattan bounding boxes, commutativity of Minkowski clearance bloating with 90-degree… |
| [`L1354`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L1354) | `nm_to_um_euclid_ediv_emod_decomp` | Exact Euclidean division-remainder decomposition (`nm = 1000 * ediv nm 1000 + emod nm 1000`), sub-micrometer residual bound (`emod nm 1000 < 1000`), and tight… |
| [`L1415`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L1415) | `nm_bbox_enclosed_by_outward_um_pad` | Outward cross-scale silicon-to-package pad-enclosure soundness for `1 nm` SKY130 GDSII rectangles. |
| [`L1775`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L1775) | `nm_to_um_gerber_quantization_enclosure_and_monotonicity` | Cross-scale silicon-to-package foundry coordinate quantization, outward pad enclosure, guard-band DRC clearance preservation, and RS-274X Gerber `FSLAX33Y33`… |
| [`L1965`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L1965) | `feasibleSchematic_covariant_under_catalog_inclusion` | Covariant preservation of schematic feasibility and post-layout board catalog provenance under sub-catalog inclusion `∀ p ∈ cat1, p ∈ cat2`. |
| [`L2281`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L2281) | `optimal_turnkey_cost_antitone_under_catalog_inclusion` | Contravariant (antitone) turnkey cost monotonicity under sub-catalog inclusion `∀ p ∈ cat1, p ∈ cat2` and candidate-pool inclusion `S1 ⊆ S2`. |
| [`L2364`](../../../FieldLean/Hardware/TurnkeyPcbaMathematicalFoundations.lean#L2364) | `catalogDesignFiber_grothendieck_fibration_and_contravariant_cost_cocycle` | Grothendieck fibration coherence and contravariant turnkey cost cocycle theorem for parametric COTS hardware synthesis. |
