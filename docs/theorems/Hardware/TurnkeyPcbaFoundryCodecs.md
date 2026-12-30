# `FieldLean.Hardware.TurnkeyPcbaFoundryCodecs`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean`](../../../FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean)
- **Verified Metrics:** `1,563` lines · `8` public theorems · `6` private theorems · `58` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Foundry Codecs: 9-Layer Gerber X2, Explicit-Decimal Excellon, JLCPCB BOM/CPL & Post-Layout SPICE Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`) manufacturing and post-layout SPICE serialization directly from `RoutedPcbaBoard`: 1.…

## Public Zero-Axiom Theorems (`8`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L270`](../../../FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean#L270) | `parseUmFromMmDec3_emitUmAsMmDec3_roundtrip` | **Theorem TKP-F1 (`parseUmFromMmDec3_emitUmAsMmDec3_roundtrip`)**: Every physical board dimension `um < 10,000,000` (`0.000 mm` to `9999.999 mm` =… |
| [`L311`](../../../FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean#L311) | `emitUmAsMmDec3_injective_and_concrete_witnesses` | **Theorem TKP-F2 (`emitUmAsMmDec3_injective_and_concrete_witnesses`)**: `emitUmAsMmDec3` is strictly injective across `[0, 10^7)` (`0` coordinate aliasing)… |
| [`L344`](../../../FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean#L344) | `fastUmToMmString_eq_emitUmAsMmDec3` | **Theorem TKP-F2B (`fastUmToMmString_eq_emitUmAsMmDec3`)**: The production runtime decimal-millimeter emitter `fastUmToMmString` is **strictly equal** to the… |
| [`L553`](../../../FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean#L553) | `fastUmToMmString_roundtrip_and_injective` | **Corollary TKP-F2C (`fastUmToMmString_roundtrip_and_injective`)**: The live production Gerber/Excellon/BOM/CPL/SPICE formatter `fastUmToMmString` is provably… |
| [`L948`](../../../FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean#L948) | `emitJlcpcbCplCsvRows_serialized_smd_bijection` | **Theorem TKP-F2D (`emitJlcpcbCplCsvRows_serialized_smd_bijection`)**: The actual serialized text rows emitted into `CPL_JLCPCB.csv` are in exact 1-to-1… |
| [`L1175`](../../../FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean#L1175) | `emitSingleCompSpiceCards_nonempty_and_total` | **Theorem TKP-F2E (`emitSingleCompSpiceCards_nonempty_and_total`)**: Every placed component `pc ∈ b.placedComps` emits at least 1 serialized SPICE element… |
| [`L1501`](../../../FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean#L1501) | `foundryBundle_ast_pushout_bijection` | **Theorem TKP-F3 (`foundryBundle_ast_pushout_bijection`)**: Because all 12 foundry files and `board_post_layout.cir` are emitted by functorial projections out… |
| [`L1534`](../../../FieldLean/Hardware/TurnkeyPcbaFoundryCodecs.lean#L1534) | `compileTurnkeyPcbaBundle_end_to_end_verified` | **Theorem TKP-F4 (`compileTurnkeyPcbaBundle_end_to_end_verified`)**: Master Zero-Axiom Correctness Theorem of the Turnkey PCBA Compiler (`0` axioms): Whenever… |
