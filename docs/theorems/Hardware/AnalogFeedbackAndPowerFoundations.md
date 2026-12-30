# `FieldLean.Hardware.AnalogFeedbackAndPowerFoundations`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean)
- **Verified Metrics:** `1,503` lines · `15` public theorems · `11` private theorems · `12` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Traced Feedback Desensitization, Zobel/Twin-T/Sallen-Key Filters & Synchronous Buck Foundations Zero-axiom (`0` axioms) formal verification uniting traced monoidal feedback sensitivity theory, constant-resistance Zobel cascades, ComplexExt Twin-T notch networks, `QuadExt F 2` Butterworth active filters, and synchronous buck power-stage optimization:

## Public Zero-Axiom Theorems (`15`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L69`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L69) | `blacks_feedback_gain_perturbation_desensitization` | Exact finite-perturbation Harold Black negative-feedback desensitization identity over `[NonOrderedField K]`. |
| [`L101`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L101) | `nested_feedback_loop_equivalent_beta_sum` | Nested two-loop negative-feedback composition law over `[NonOrderedField K]`. |
| [`L118`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L118) | `schur_blacks_feedback_desensitization_and_nested_trace_composition` | Schur–Black traced feedback desensitization, fractional Bode return-difference sensitivity, nested two-loop additive feedback action, and `smc_FieldHom`… |
| [`L455`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L455) | `zobel_bridged_t_input_impedance_invariance` | Constant-resistance driving-point input impedance invariance of a Zobel Bridged-T section. |
| [`L466`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L466) | `zobel_bridged_t_matched_transfer_ratio` | Matched port-to-port voltage transfer ratio `R0 / (R0 + Z1)` of a Zobel Bridged-T section. |
| [`L569`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L569) | `zobel_bridged_t_cascade_exact_power_attenuation` | Multi-stage constant-resistance Zobel Bridged-T cascade impedance invariance, zero reflection, multiplicative voltage transfer, and exact load power… |
| [`L791`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L791) | `twin_t_lowpass_transfer_admittance_closed_form` | Closed-form short-circuit forward transfer admittance of the symmetric Twin-T low-pass T-branch. |
| [`L875`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L875) | `twin_t_highpass_transfer_admittance_closed_form` | Closed-form short-circuit forward transfer admittance of the symmetric Twin-T high-pass T-branch. |
| [`L987`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L987) | `symmetric_twin_t_transfer_admittance_iff_notch_frequency` | Short-circuit forward transfer-admittance null equivalence for the symmetric Twin-T notch network. |
| [`L1031`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L1031) | `sallen_key_routh_hurwitz_damping_criterion` | Routh–Hurwitz strict damping criterion and imaginary-axis passband curvature decomposition for the normalized equal-component Sallen-Key second-order active… |
| [`L1056`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L1056) | `sallen_key_unity_gain_critical_damping_discriminant_zero` | Unity-gain follower (`K = 1`) critical-damping characterization (`Q = 1/2`, discriminant `0`). |
| [`L1089`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L1089) | `sallen_key_butterworth_maximally_flat_quad_ext_response` | Exact maximally-flat second-order Butterworth synthesis (`K = 3 - √2`, `\|H(jω)\|² = 1/(1 + ω⁴)`) over the real quadratic extension `QuadExt F (2 : F)`. |
| [`L1233`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L1233) | `sync_buck_effective_rdson_convex_enclosure` | Synchronous buck duty-cycle weighted effective MOSFET on-resistance convex enclosure. |
| [`L1291`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L1291) | `sync_buck_loss_am_gm_optimal_load_current` | Synchronous buck AM-GM per-ampere loss envelope and optimal load-current equipartition. |
| [`L1374`](../../../FieldLean/Hardware/AnalogFeedbackAndPowerFoundations.lean#L1374) | `sync_buck_power_stage_efficiency_optimization` | Synchronous buck power-stage converter efficiency optimization and loss-envelope theorem. |
