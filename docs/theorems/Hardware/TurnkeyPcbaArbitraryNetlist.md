# `FieldLean.Hardware.TurnkeyPcbaArbitraryNetlist`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean)
- **Verified Metrics:** `1,981` lines · `15` public theorems · `22` private theorems · `45` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA General Arbitrary-Circuit Compiler, Diagnostic Verifier & 4-Board Signoff Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`, `-DwarningAsError=true`, `0 maxHeartbeats` overrides) generalization of the Turnkey PCBA compiler to **ANY ARBITRARY CIRCUIT NETLIST** completely beyond the 4 fixed…

## Public Zero-Axiom Theorems (`15`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L753`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L753) | `quartic2CornerKharitonovOk_sound` | **Theorem TKP-ARB1 (`quartic2CornerKharitonovOk_sound`)**: Universal `[OrderedField F]` 5D continuous-interval Hurwitz stability soundness (`0` axioms)… |
| [`L858`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L858) | `cubicRouthOk_sound` | **Theorem TKP-ARB2 (`cubicRouthOk_sound`)**: Universal `[OrderedField F]` 4D continuous-interval cubic Routh–Hurwitz soundness (`0` axioms): Whenever… |
| [`L946`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L946) | `dividerRatio_check_sound` | **Theorem TKP-ARB3 (`dividerRatio_check_sound`)**: Universal `[OrderedField F]` exact 3D saddle-corner voltage divider soundness (`0` axioms): Whenever… |
| [`L1132`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1132) | `rcCutoffBand_check_sound` | **Theorem TKP-ARB4 (`rcCutoffBand_check_sound`)**: Universal `[OrderedField F]` exact interval `1/(2πRC)` cutoff band soundness (`0` axioms): Whenever… |
| [`L1259`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1259) | `emitArbitraryCircuitFoundryBundle_coherence` | **Theorem TKP-ARB5 (`emitArbitraryCircuitFoundryBundle_coherence`)**: 13-stream PCB–BOM–CPL–SPICE AST pushout bijection + Ucamco `%`-free Gerber X2 `G04`… |
| [`L1277`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1277) | `diagnoseArbitraryCircuit_iff_compile` | **Theorem TKP-ARB6 (`diagnoseArbitraryCircuit_iff_compile`)**: Exact logical equivalence between structured diagnostic acceptance and executable compilation… |
| [`L1311`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1311) | `compileArbitraryCircuitWithCatalog_sound` | **Master Theorem TKP-ARB7 (`compileArbitraryCircuitWithCatalog_sound`)**: Zero-Axiom End-to-End Soundness of the General Arbitrary-Circuit Turnkey PCBA… |
| [`L1464`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1464) | `arbitraryCircuit_fourWay_certifies_compile` | **Split Four-Way Ultra-Low-Heartbeat Arbitrary-Circuit Certification Theorem (`0` axioms)**: Combines `resolveArbitrarySchematic`… |
| [`L1541`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1541) | `arbitraryCircuit_singlePass_certifies_compile` | **Single-Routing Arbitrary-Circuit Signoff Theorem (`0` axioms)**: Evaluates `placeAndRoutePcbaBoard schem` **once** to certify compilation + DRC + LVS… |
| [`L1785`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1785) | `arbWheatstoneInstAmp_verified` | **Theorem TKP-ARB8 (`arbWheatstoneInstAmp_verified`)**: Zero-axiom kernel signoff (`0` axioms, `0 maxHeartbeats`) for the 15-component Wheatstone Bridge +… |
| [`L1827`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1827) | `arbSpiI2cProtectedBus_verified` | **Theorem TKP-ARB9 (`arbSpiI2cProtectedBus_verified`)**: Zero-axiom kernel signoff (`0` axioms, `0 maxHeartbeats`) for the 14-component ESD/TVS-Protected Dual… |
| [`L1867`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1867) | `arbPiLcLowPassFilter_verified` | **Theorem TKP-ARB10 (`arbPiLcLowPassFilter_verified`)**: Zero-axiom kernel signoff (`0` axioms, `0 maxHeartbeats`) for the 12-component 3rd-Order Pi LC… |
| [`L1910`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1910) | `arbDualWindowComparator_verified` | **Theorem TKP-ARB11 (`arbDualWindowComparator_verified`)**: Zero-axiom kernel signoff (`0` axioms, `0 maxHeartbeats`) for the 15-component Precision… |
| [`L1922`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1922) | `allFourArbitraryCircuits_verified` | **Theorem TKP-ARB12 (`allFourArbitraryCircuits_verified`)**: Unified zero-axiom signoff proof that ALL 4 diverse arbitrary circuits completely outside the 4… |
| [`L1949`](../../../FieldLean/Hardware/TurnkeyPcbaArbitraryNetlist.lean#L1949) | `diagnostic_rejection_counterexamples_verified` | **Theorem TKP-ARB13 (`diagnostic_rejection_counterexamples_verified`)**: Kernel-verified (`0` axioms) negative-test counterexamples proving… |
