# `FieldLean.Hardware.TurnkeyPcbaSynthesisCore`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean)
- **Verified Metrics:** `1,487` lines · `15` public theorems · `3` private theorems · `42` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA 4-Family Requirement-to-Schematic Synthesizer, Exact Saddle-Corner Interval Theory & Global Cost-Optimal BOM Solver Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`) formalization of: 1. **Exact First-Order Saddle-Corner Tolerance & Antitone MLCC DC-Bias Theorems (`OrderedField F`)**:

## Public Zero-Axiom Theorems (`15`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L103`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L103) | `homographicRegulator_saddle_corner_exact_enclosure` | **Theorem TKP-S1 (`homographicRegulator_saddle_corner_exact_enclosure`)**: Exact non-asymptotic 3D tolerance-cube theorem for regulator feedback networks: For… |
| [`L243`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L243) | `passiveAttenuator_saddle_corner_exact_enclosure` | **Theorem TKP-S2 (`passiveAttenuator_saddle_corner_exact_enclosure`)**: Exact opposite-corner tolerance theorem for resistive voltage dividers / Bridged-T… |
| [`L334`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L334) | `mlccDcBias_antitone_galois_corner_enclosure` | **Theorem TKP-S3 (`mlccDcBias_antitone_galois_corner_enclosure`)**: Class-II X5R/X7R MLCC DC-bias derating `mlccBiasCapField cNom vKnee vDc` is strictly… |
| [`L405`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L405) | `posIntervalECat_core_lift_and_composite_enclosure` | **Theorem TKP-S4 (`posIntervalECat_core_lift_and_composite_enclosure`)**: `PosIntervalECat F` lifts via `smcToCoreUCat` into a `FieldLean.Core.UCategory`… |
| [`L666`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L666) | `checkLdoEsrDampingStabilityBool_certifies_bode_zero_and_bypass_pole` | **Theorem TKP-S2B (`checkLdoEsrDampingStabilityBool_certifies_bode_zero_and_bypass_pole`)**: Connected end-to-end frequency-domain Bode stability certificate… |
| [`L771`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L771) | `ams1117_esr_tunnel_stability_certified` | Scalar corollary of `checkLdoEsrDampingStabilityBool_certifies_bode_zero_and_bypass_pole` bounding `R_eff_mΩ * C_eff_nF` inside `[900,000, 66,000,000]`… |
| [`L1358`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L1358) | `skuMaskEquiv_refl` | — |
| [`L1361`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L1361) | `skuMaskEquiv_symm` | — |
| [`L1364`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L1364) | `skuMaskEquiv_trans` | — |
| [`L1368`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L1368) | `skuMaskUnion_right_nil` | — |
| [`L1387`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L1387) | `skuMaskUnion_congr` | — |
| [`L1393`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L1393) | `skuMaskUnion_assoc_equiv` | — |
| [`L1399`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L1399) | `skuFeederFee_nil_left` | — |
| [`L1416`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L1416) | `skuFeederFee_congr_of_equiv` | — |
| [`L1442`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesisCore.lean#L1442) | `cotsList_length_append` | — |
