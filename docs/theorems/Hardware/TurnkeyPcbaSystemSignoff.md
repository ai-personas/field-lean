# `FieldLean.Hardware.TurnkeyPcbaSystemSignoff`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaSystemSignoff.lean`](../../../FieldLean/Hardware/TurnkeyPcbaSystemSignoff.lean)
- **Verified Metrics:** `212` lines · `5` public theorems · `5` private theorems · `4` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey Canonical 4-Family Layout & 41/39-Component Multi-Stage PCBA Signoff Certificates Decoupled leaf signoff module (`0` axioms, `0` `maxHeartbeats` overrides) verifying all 4 canonical PCBA board families (`TKP-L5..L7`, reusing `base_ldo/buck/buckT_dual_verified` for all 3 power boards with zero duplication and `O(M log M)` certified LVS for AFE/Timer…

## Public Zero-Axiom Theorems (`5`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L90`](../../../FieldLean/Hardware/TurnkeyPcbaSystemSignoff.lean#L90) | `allFourFamilies_power_boards_drc_and_blind_lvs_verified` | **Theorem TKP-L5 (`allFourFamilies_power_boards_drc_and_blind_lvs_verified`)**: Kernel-verified (`0` axioms) proof that the Low-Noise `3.3V` ESR-damped LDO… |
| [`L103`](../../../FieldLean/Hardware/TurnkeyPcbaSystemSignoff.lean#L103) | `allFourFamilies_afe_and_timer_drc_and_blind_lvs_verified` | **Theorem TKP-L6 (`allFourFamilies_afe_and_timer_drc_and_blind_lvs_verified`)**: Kernel-verified (`0` axioms) proof that the `15.9 kHz` Twin-T Notch AFE, the… |
| [`L117`](../../../FieldLean/Hardware/TurnkeyPcbaSystemSignoff.lean#L117) | `composite_powered_sallen_key_drc_and_blind_lvs_verified` | **Theorem TKP-L7 (`composite_powered_sallen_key_drc_and_blind_lvs_verified`)**: Kernel-verified (`0` axioms) proof that the 30-component Composite… |
| [`L129`](../../../FieldLean/Hardware/TurnkeyPcbaSystemSignoff.lean#L129) | `complexDualRailMixedSignalDaq_and_cascadedAfe_industry_verified` | **Theorem TKP-X6 (`complexDualRailMixedSignalDaq_and_cascadedAfe_industry_verified`)**: Kernel-verified (`0` axioms, `0` `maxHeartbeats`) proof that… |
| [`L157`](../../../FieldLean/Hardware/TurnkeyPcbaSystemSignoff.lean#L157) | `canonicalBoards_proofBased_physics_certified` | **Theorem TKP-P11 (`canonicalBoards_proofBased_physics_certified`)**: Kernel-verified (`0` axioms, zero duplicate reductions) proof that ALL 10 canonical… |
