# `FieldLean.Synthesis.NonlinearSpineSynthesis`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Synthesis/NonlinearSpineSynthesis.lean`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean)
- **Verified Metrics:** `719` lines · `15` public theorems · `14` private theorems · `21` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Public Zero-Axiom Theorems (`15`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L148`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L148) | `b01_universalQETMStep_coupled_categorical_energy_ledger` | **Bridge Theorem B01.1b (`b01_universalQETMStep_coupled_categorical_energy_ledger`)**: Serial categorical composition `(m177_ExtOpenPortECat F).comp` of two in… |
| [`L192`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L192) | `b01_circuitGraph_wrapper_roundtrip` | **Bridge Theorem B01.1 (`b01_circuitGraph_wrapper_roundtrip`)**: All five multiphysics step wrappers preserve both the exact underlying `M04` graph inside `m17… |
| [`L224`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L224) | `b01_nonOrd_discrete_green_gauss_and_kcl_naturality` | **Bridge Theorem B01.2 (`b01_nonOrd_discrete_green_gauss_and_kcl_naturality`)**: Lifts `M04` discrete Green-Gauss (`⟨d⁰ φ, i⟩_E = ⟨φ, ∂₁ i⟩_V`), Faraday-Telleg… |
| [`L252`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L252) | `b01_green_gauss_kcl_nat_three_math_systems` | **Bridge Theorem B01.3 (`b01_green_gauss_kcl_nat_three_math_systems`)**: Simultaneous instantiation of `b01_nonOrd_discrete_green_gauss_and_kcl_naturality` acr… |
| [`L271`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L271) | `b01_dissipativeStepPortRel_isPassive` | Every `b01_dissipativeStepPortRel Q_loss` is Brune-passive (`0 ≤ P_in - P_out`). |
| [`L278`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L278) | `b01_powerBalancePortRel_isLossless` | Every `b01_powerBalancePortRel K` is lossless over arbitrary `[NonOrderedField K]`. |
| [`L286`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L286) | `b01_extOpenPort_lossless_and_passive_cascade_closure` | **Bridge Theorem B01.4 (`b01_extOpenPort_lossless_and_passive_cascade_closure`)**: Composing lossless morphisms via `(m177_ExtOpenPortECat K).comp` and `m177_t… |
| [`L341`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L341) | `b01_multiphysics_four_stage_passive_cascade` | **Bridge Theorem B01.5 (`b01_multiphysics_four_stage_passive_cascade`)**: Four-stage sequential composition `M07 ∘ M16 ∘ M20 ∘ M23` inside `m177_ExtOpenPortECa… |
| [`L506`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L506) | `b01_nof_yee3d_div_curl_zero` | **Bridge Theorem B01.6 (`b01_nof_yee3d_div_curl_zero`)**: Order-free lift of `M30` `emergent_yee3d_div_curl_zero` (`div3D ∘ curl3D = 0`) over ANY `[NonOrderedF… |
| [`L534`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L534) | `b01_nof_telegrapher_cell_poynting_step` | **Bridge Theorem B01.7 (`b01_nof_telegrapher_cell_poynting_step`)**: Order-free lift of `M17` `telegrapher_cell_poynting_step` over ANY `[NonOrderedField K]` (… |
| [`L580`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L580) | `b01_telegrapher_and_3d_yee_cochain_functor_lift` | **Bridge Theorem B01.8 (`b01_telegrapher_and_3d_yee_cochain_functor_lift`)**: Combined non-ordered lift of both `M17` telegrapher Poynting conservation and `M3… |
| [`L594`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L594) | `b01_shockley_and_brillouin_derived_strict_monotonicity` | **Bridge Theorem B01.9 (`b01_shockley_and_brillouin_derived_strict_monotonicity`)**: Discharges the `h_strict` hypothesis assumed in `M10` `nonlinear_newton_st… |
| [`L661`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L661) | `b01_lorentzFaraday_gyrator_lossless_nonOrd` | **Bridge Theorem B01.10 (`b01_lorentzFaraday_gyrator_lossless_nonOrd`)**: Over ANY `[NonOrderedField K]` (including `OrderedField F`, `ComplexExt F`, and `GF5`… |
| [`L691`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L691) | `b01_kelvinOnsager_thermoelectric_lossless_nonOrd` | **Bridge Theorem B01.11 (`b01_kelvinOnsager_thermoelectric_lossless_nonOrd`)**: Over ANY `[NonOrderedField K]`, the reversible `M29` Kelvin-Onsager thermoelect… |
| [`L706`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L706) | `b01_gyrator_kelvin_cascade_lossless_nonOrd` | **Bridge Theorem B01.12 (`b01_gyrator_kelvin_cascade_lossless_nonOrd`)**: Cascading the `M25` Lorentz-Faraday gyrator with the `M29` Kelvin-Onsager thermoelect… |
