# `FieldLean.Synthesis.NonlinearSpineSynthesis`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Synthesis/NonlinearSpineSynthesis.lean`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean)
- **Verified Metrics:** `667` lines · `16` public theorems · `3` private theorems · `22` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

BRIDGE MODULE B01: CATEGORICAL SPINE & NON-ORDERED FIELD BRIDGE FOR M01–M30 Connects the nonlinear electromagnetic, distributed transmission-line, 2D/3D Yee-grid, electromechanical, quantum-thermo-magnetic, and thermoelectric modules (`M04, M07, M08, M10, M16, M17, M20, M22, M23, M25, M26, M29, M30`) into the

## Public Zero-Axiom Theorems (`16`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L151`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L151) | `b01_universalQETMStep_coupled_categorical_energy_ledger` | **Bridge Theorem B01.1b (`b01_universalQETMStep_coupled_categorical_energy_ledger`)**: Serial categorical composition `(m177_ExtOpenPortECat F).comp` of two… |
| [`L195`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L195) | `b01_circuitGraph_wrapper_roundtrip` | **Bridge Theorem B01.1 (`b01_circuitGraph_wrapper_roundtrip`)**: All five multiphysics step wrappers preserve both the exact underlying `M04` graph inside… |
| [`L227`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L227) | `b01_nonOrd_discrete_green_gauss_and_kcl_naturality` | **Bridge Theorem B01.2 (`b01_nonOrd_discrete_green_gauss_and_kcl_naturality`)**: Lifts `M04` discrete Green-Gauss (`⟨d⁰ φ, i⟩_E = ⟨φ, ∂₁ i⟩_V`)… |
| [`L255`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L255) | `b01_green_gauss_kcl_nat_three_math_systems` | **Bridge Theorem B01.3 (`b01_green_gauss_kcl_nat_three_math_systems`)**: Simultaneous instantiation of `b01_nonOrd_discrete_green_gauss_and_kcl_naturality`… |
| [`L274`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L274) | `b01_dissipativeStepPortRel_isPassive` | Every `b01_dissipativeStepPortRel Q_loss` is Brune-passive (`0 ≤ P_in - P_out`). |
| [`L281`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L281) | `b01_powerBalancePortRel_isLossless` | Every `b01_powerBalancePortRel K` is lossless over arbitrary `[NonOrderedField K]`. |
| [`L289`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L289) | `b01_extOpenPort_lossless_and_passive_cascade_closure` | **Bridge Theorem B01.4 (`b01_extOpenPort_lossless_and_passive_cascade_closure`)**: Composing lossless morphisms via `(m177_ExtOpenPortECat K).comp` and… |
| [`L344`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L344) | `b01_multiphysics_four_stage_passive_cascade` | **Bridge Theorem B01.5 (`b01_multiphysics_four_stage_passive_cascade`)**: Four-stage sequential composition `M07 ∘ M16 ∘ M20 ∘ M23` inside… |
| [`L431`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L431) | `b01_nof_yee3d_div_curl_zero` | **Bridge Theorem B01.6 (`b01_nof_yee3d_div_curl_zero`)**: Order-free lift of `M30` `emergent_yee3d_div_curl_zero` (`div3D ∘ curl3D = 0`) over ANY… |
| [`L459`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L459) | `b01_nof_telegrapher_cell_poynting_step` | **Bridge Theorem B01.7 (`b01_nof_telegrapher_cell_poynting_step`)**: Order-free lift of `M17` `telegrapher_cell_poynting_step` over ANY `[NonOrderedField K]`… |
| [`L505`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L505) | `b01_telegrapher_and_3d_yee_cochain_functor_lift` | **Bridge Theorem B01.8 (`b01_telegrapher_and_3d_yee_cochain_functor_lift`)**: Combined non-ordered lift of both `M17` telegrapher Poynting conservation and… |
| [`L519`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L519) | `b01_shockley_and_brillouin_derived_strict_monotonicity` | **Bridge Theorem B01.9 (`b01_shockley_and_brillouin_derived_strict_monotonicity`)**: Discharges the `h_strict` hypothesis assumed in `M10`… |
| [`L586`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L586) | `b01_lorentzFaraday_gyrator_lossless_nonOrd` | **Bridge Theorem B01.10 (`b01_lorentzFaraday_gyrator_lossless_nonOrd`)**: Over ANY `[NonOrderedField K]` (including `OrderedField F`, `ComplexExt F`, and… |
| [`L616`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L616) | `b01_kelvinOnsager_thermoelectric_lossless_nonOrd` | **Bridge Theorem B01.11 (`b01_kelvinOnsager_thermoelectric_lossless_nonOrd`)**: Over ANY `[NonOrderedField K]`, the reversible `M29` Kelvin-Onsager… |
| [`L631`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L631) | `b01_gyrator_kelvin_cascade_lossless_nonOrd` | **Bridge Theorem B01.12 (`b01_gyrator_kelvin_cascade_lossless_nonOrd`)**: Cascading the `M25` Lorentz-Faraday gyrator with the `M29` Kelvin-Onsager… |
| [`L656`](../../../FieldLean/Synthesis/NonlinearSpineSynthesis.lean#L656) | `b01_universal_core_open_port_opposite_cascade_lossless` | Universal Core Rule-4 Opposite-Category Lossless Transducer Cascade over `b01_extOpenPortUCat K`. |
