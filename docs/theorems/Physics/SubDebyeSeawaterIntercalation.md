# `FieldLean.Physics.SubDebyeSeawaterIntercalation`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Physics/SubDebyeSeawaterIntercalation.lean`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean)
- **Verified Metrics:** `1,755` lines · `14` public theorems · `11` private theorems · `21` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex) · [SPICE Pack 71](../../../verification/spice/netlists/pack_71_sub_debye_seawater_intercalation)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

MODULE 182: PERIODIC `𝔽₅ˣ` OPEN-CHAIN WRONSKIANS, RATIONAL PADÉ–`tanh` BOUNDS & LUMPED NERNST–INTERCALATION CHARGE-RECOVERY MODELS Scope Note: Formalizes open-chain `𝔽₅ˣ` discrete Wronskian telescoping, rational Padé bounds on `realTanh` (`CauchyReal`), quadratic salinity scaling

## Public Zero-Axiom Theorems (`14`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L222`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L222) | `m182_unrolled_bloch_galois_open_chain_endpoint_flux_accumulation` | **Theorem 182.1 (`m182_unrolled_bloch_galois_open_chain_endpoint_flux_accumulation`)**… |
| [`L353`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L353) | `m182_shallow_slit_lubrication_ohmic_suppression_law` | **Theorem 182.2 (`m182_shallow_slit_lubrication_ohmic_suppression_law`)**… |
| [`L462`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L462) | `m182_bikerman_steric_crowding_open_bore_seawater_quadratic_wall` | **Theorem 182.3 (`m182_bikerman_steric_crowding_open_bore_seawater_quadratic_wall`)**… |
| [`L513`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L513) | `m182_sub_debye_crystal_cage_steric_coion_exclusion_invariance` | **Theorem 182.4 (`m182_sub_debye_crystal_cage_steric_coion_exclusion_invariance`)**… |
| [`L570`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L570) | `m182_high_kappa_hzo_divalent_seawater_preshield_ratio` | **Theorem 182.5 (`m182_high_kappa_hzo_divalent_seawater_preshield_ratio`)**… |
| [`L680`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L680) | `m182_four_bed_nernst_intercalation_zcs_carousel_work_recovery` | **Theorem 182.6 (`m182_four_bed_nernst_intercalation_zcs_carousel_work_recovery`)**… |
| [`L731`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L731) | `m182_thermal_fiber_draw_aspect_invariance_and_zero_litho_equivalence` | **Theorem 182.7 (`m182_thermal_fiber_draw_aspect_invariance_and_zero_litho_equivalence`)**… |
| [`L775`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L775) | `m182_complete_zero_litho_seawater_purifier_master_synthesis` | **Theorem 182.8 (`m182_complete_zero_litho_seawater_purifier_master_synthesis`)**… |
| [`L841`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L841) | `m182_donnan_strict_coion_exclusion_and_counterion_enrichment` | **Strict Donnan Co-ion Exclusion & Counter-ion Enrichment (`M182` ratio form)**: Over any `[OrderedField F]`, given fixed membrane charge `X_fixed > 0`, bulk… |
| [`L1210`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L1210) | `m182_continuum_josephson_cpr_and_washboard_barrier` | **Unconditional Continuum Josephson Current-Phase Relation & Washboard Barrier** over `CauchyReal`: Proved with **zero postulated trigonometric hypotheses**… |
| [`L1387`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L1387) | `m182_continuum_gouy_chapman_tanh_saturation` | **Continuum Gouy-Chapman `realTanh` Saturation** over `CauchyReal`: 1. Exact oddness `realTanh (-x) ≈ᵣ -realTanh x`; 2. Strict monotonicity… |
| [`L1467`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L1467) | `m182_hasUniformDeriv_josephsonPotential` | **Uniform Derivative of the Continuum Josephson Washboard Potential** (0 axioms): For any compact phase interval `[a, b]` over `CauchyReal`… |
| [`L1506`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L1506) | `m182_josephson_work_energy_integral` | **Josephson Work-Energy Phase Integral via Constructive FTC** (0 axioms): For any phase interval `φ₁ ≤ᵣ φ₂`, the Riemann integral of the normalized Josephson… |
| [`L1556`](../../../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean#L1556) | `m182_realTanh_pade_error_bound` | **Continuum `realTanh` Conductance Ceiling & `realTanh`–Padé Error Bound** (0 axioms): 1. For any bulk conductivity `0 ≤ᵣ σ_b`, wavenumber `k`, and spacer… |
