# `FieldLean.Hardware.TurnkeyPcbaCategoricalArchitecture`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean)
- **Verified Metrics:** `1,651` lines · `12` public theorems · `8` private theorems · `70` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

End-to-End Categorical Turnkey PCBA Architecture (`FieldLean.Core` All The Way Around) Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`) unified categorical formalization lifting **every** layer of the Turnkey PCBA compiler into `FieldLean.Core`'s `UCategory`, `OppositeUCat`, `UInitialObj`, `UTerminalObj`…

## Public Zero-Axiom Theorems (`12`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L331`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L331) | `twinTNotch_absorbing_cascade_null` | **Categorical Null-Ideal Absorption (`twinTNotch_absorbing_cascade_null`)**: Any arbitrary buffered cascade `pre ++ (.twinTNotch :: post)` containing a… |
| [`L435`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L435) | `contractive_ideal_two_sided_absorption_and_middlebrook` | **Strict Contractive Ideal Absorption (`contractive_ideal_two_sided_absorption_and_middlebrook`)**: In `ContractiveStabilityUCat F`, composing any strictly… |
| [`L504`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L504) | `portHamiltonian_cascade_certifies_lyapunov_overshoot` | **Theorem TKP-CAT5 (`portHamiltonian_cascade_certifies_lyapunov_overshoot`)**: Any composite dissipative energy transfer… |
| [`L844`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L844) | `posInterval_scale_div_and_recip_duality_laws` | **Theorem TKP-CAT9A (`posInterval_scale_div_and_recip_duality_laws`)**: Derives BOTH the linear-gain interval equivalence `(c·I ≤ J ↔ I ≤ c⁻¹·J)` directly… |
| [`L859`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L859) | `skuMask_bicartesian_universal_laws_of_uAdjunctions` | **Theorem TKP-CAT9B (`skuMask_bicartesian_universal_laws_of_uAdjunctions`)**: Derives BOTH universal bicartesian lattice equivalences directly from… |
| [`L876`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L876) | `physics_foundry_cost_and_zeroRes_whiskering_naturality` | **Theorem TKP-CAT9C (`physics_foundry_cost_and_zeroRes_whiskering_naturality`)**: For every multi-stage schematic morphism `stageHom : PcbaSchemHom P Q`… |
| [`L909`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L909) | `checkBoardProofBasedPhysicsBool_inhabits_contractive_and_portHamiltonian_cats` | **Theorem TKP-CAT10 (`checkBoardProofBasedPhysicsBool_inhabits_contractive_and_portHamiltonian_cats`)**: Live board-to-category inhabitation bridge (`0`… |
| [`L1256`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L1256) | `turnkeyCost_lax_monoidal_pareto_and_admissible_lb` | **Theorem TKP-CAT12C (`turnkeyCost_lax_monoidal_pareto_and_admissible_lb`)**: Combines `turnkeyCostEvalUFunctor`, `turnkeyCostCombineBiFunctor`, and… |
| [`L1386`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L1386) | `cpl_smd_inclusion_is_uMono` | — |
| [`L1517`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L1517) | `nm_um_adjoint_triple_hom_equivalences` | **Theorem TKP-CAT15C (`nm_um_adjoint_triple_hom_equivalences`)**: Derives BOTH outward-quantization Galois equivalences directly via… |
| [`L1591`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L1591) | `stageProjection_commutes_over_catalogInclusion` | — |
| [`L1611`](../../../FieldLean/Hardware/TurnkeyPcbaCategoricalArchitecture.lean#L1611) | `compiled_board_fourway_categorical_certificate` | **Theorem TKP-CAT17 (`compiled_board_fourway_categorical_certificate`)**: Unified end-to-end categorical signoff theorem over ANY `[OrderedField F]` (`0`… |
