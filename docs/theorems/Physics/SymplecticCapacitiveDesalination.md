# `FieldLean.Physics.SymplecticCapacitiveDesalination`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Physics/SymplecticCapacitiveDesalination.lean`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean)
- **Verified Metrics:** `1,837` lines · `36` public theorems · `0` private theorems · `24` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex) · [SPICE Pack 67](../../../verification/spice/netlists/pack_67_capacitive_desalination)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

MODULE 178: LUMPED CAPACITIVE-DEIONIZATION PORT NETWORKS, BOUCHEROT–CAYLEY RESONANT CHARGE RECOVERY & CONTINUUM GIBBS SEPARATION BOUNDS Scope Note: Formalizes idealized lumped-port algebraic models of capacitive deionization (Donnan Schur-complement identities, Onsager coupled linear ports,

## Public Zero-Axiom Theorems (`36`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L48`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L48) | `cdi_donnan_schur_polynomial_and_micro_dissipation` | **Theorem 178.1 (`cdi_donnan_schur_polynomial_and_micro_dissipation`)**: Bottom-up Donnan interfacial Schur-complement polynomial identity and strictly… |
| [`L134`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L134) | `cdi_faradaic_non_electrolysis_gyrator_clamp` | **Theorem 178.2 (`cdi_faradaic_non_electrolysis_gyrator_clamp`)**: Proves exact rational margin `V_safe = 6/5 < 123/100 = V_split` (`3/100` margin) and proves… |
| [`L191`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L191) | `cdi_onsager_hydro_harvester_dissipation_and_matched_power` | **Theorem 178.3 (`cdi_onsager_hydro_harvester_dissipation_and_matched_power`)**: Bottom-up Onsager electrokinetic / micro-hydro harvester dissipation… |
| [`L283`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L283) | `cdi_self_powered_zero_external_grid_equilibrium` | **Theorem 178.4 (`cdi_self_powered_zero_external_grid_equilibrium`)**: Zero external grid power (`P_ext = 0`) equilibrium delivering strictly positive… |
| [`L310`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L310) | `cdi_harvester_series_vs_parallel_crossover_law` | **Theorem 178.5 (`cdi_harvester_series_vs_parallel_crossover_law`)**: Exact polynomial form of… |
| [`L372`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L372) | `cdi_self_powered_desalination_ignition_threshold` | **Theorem 178.6 (`cdi_self_powered_desalination_ignition_threshold`)**: Square-root-free polynomial vertex completion… |
| [`L419`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L419) | `cdi_complex_cayley_shuttle_norm_and_first_law_balance` | **Theorem 178.7 (`cdi_complex_cayley_shuttle_norm_and_first_law_balance`)**: Proves exact equivalence to `ComplexExt F` product… |
| [`L458`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L458) | `cdi_quarter_turn_quadratic_gamma_brine_flush` | **Theorem 178.8 (`cdi_quarter_turn_quadratic_gamma_brine_flush`)**: At `α = 1` starting from `(0, V0)`, proves `0 < (1 + γ)² + 1`… |
| [`L526`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L526) | `cdi_universal_two_step_mobius_gaussian_swap` | **Theorem 178.9 (`cdi_universal_two_step_mobius_gaussian_swap`)**: Universal 2-Step Gaussian-Rational Factorization of `90°` Charge Swap (`Π₊.re = Π₊.im`)… |
| [`L574`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L574) | `cdi_staggered_voltage_ladder_carousel_fixed_point` | **Theorem 178.10 (`cdi_staggered_voltage_ladder_carousel_fixed_point`)**: `(M + 1)`-Bed Staggered Voltage-Ladder Gyrator Carousel Theorem: 1. Differential… |
| [`L620`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L620) | `cdi_quadrature_polarity_reversal_antifouling_rectification` | **Theorem 178.11 (`cdi_quadrature_polarity_reversal_antifouling_rectification`)**: 4-Step Cayley Quadrature Polarity-Reversal Self-Cleaning Theorem: 1. 4-step… |
| [`L666`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L666) | `cdi_sensorless_purity_inversion_and_two_freq_cramer_hardness` | **Theorem 178.12 (`cdi_sensorless_purity_inversion_and_two_freq_cramer_hardness`)**: 1. Upstream gyrator current `(Zcell * ofReal V0) / sq (ofReal rg)`… |
| [`L740`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L740) | `cdi_traceOpenPort_preserves_lossless_and_passive` | **Theorem 178.13 (`cdi_traceOpenPort_preserves_lossless_and_passive`)**: Universal closure of lossless (`NonOrderedField K`) and passive (`OrderedField F`)… |
| [`L786`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L786) | `cdi_tensorPower_and_cascadePower_preserves_lossless_and_passive` | **Theorem 178.14 (`cdi_tensorPower_and_cascadePower_preserves_lossless_and_passive`)**: Arbitrary `k`-parallel throughput scaling and `s`-stage purity-depth… |
| [`L823`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L823) | `cdi_exponential_cascade_attenuation_and_isovoltage_taper` | **Theorem 178.15 (`cdi_exponential_cascade_attenuation_and_isovoltage_taper`)**: Grading stage `r`'s Boucherot gyration impedance as `X_r = X₀ / α^r` against… |
| [`L878`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L878) | `cdi_scale_invariant_sbcg_cdi_master_synthesis` | **Theorem 178.16 (`cdi_scale_invariant_sbcg_cdi_master_synthesis`)**: Homogeneous `(k + 1)`-Unit Parallel Port Scaling & Gyrator Short-Circuit Isolation: 1.… |
| [`L943`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L943) | `desalination_mass_conservation` | Conservation of solute and solvent mass across a two-stream desalination separator `Q_f = Q_p + Q_b`, `c_f * Q_f = c_p * Q_p + c_b * Q_b`. |
| [`L970`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L970) | `gibbsMinWork_eq_kl_mixture` | Exact decomposition of `gibbsMinWork` as a weighted convex mixture of per-stream KL terms. |
| [`L980`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L980) | `desalination_min_work_strictly_pos` | Strict positivity of the Gibbs minimum separation work `W_min > 0` whenever `RT > 0`, `0 < y_p ≤ 1`, and permeate differs from feed (`c_p ≠ c_0`). |
| [`L1050`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1050) | `cdi_continuum_logarithmic_gibbs_mixing_pos` | **Continuum Logarithmic Gibbs / Kullback–Leibler Mixing Work Theorem** (0 axioms): Over constructive `CauchyReal` using the exact natural logarithm… |
| [`L1214`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1214) | `donnan_electroneutrality` | Donnan membrane electroneutrality: `c_+ = c_- + X_fixed`. |
| [`L1225`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1225) | `donnan_product_equilibrium` | Constructive `CauchyReal` Donnan product equilibrium: for any nonnegative discriminant `d = (X/2)² + c_bath²`, the constructive square root `s = realSqrt d _`… |
| [`L1241`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1241) | `cdi_donnan_strict_coion_exclusion_and_counterion_enrichment` | **Strict Donnan Co-ion Exclusion & Counter-ion Enrichment** (`[OrderedField F]`): For a positively fixed-charged ion-exchange membrane (`X_fixed > 0`) in… |
| [`L1328`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1328) | `cdi_rat_le_of_add_le_add_right` | — |
| [`L1341`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1341) | `cdi_rat_not_lt_of_le` | — |
| [`L1380`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1380) | `cdi_realNeg_mul_neg` | — |
| [`L1387`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1387) | `cdi_realOne_sub_neg_one` | — |
| [`L1394`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1394) | `cdi_realSub_eq_neg_sub` | — |
| [`L1402`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1402) | `cdi_realTwo_mul_half` | — |
| [`L1410`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1410) | `cdi_realAdd_self_eq_two_mul` | — |
| [`L1417`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1417) | `cdi_realSq_sub_eq` | — |
| [`L1435`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1435) | `cdi_realInvPos_congr` | — |
| [`L1508`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1508) | `cdi_continuum_shockley_passivity_and_equilibrium` | **Continuum Shockley Diode Strict Passivity & Zero-Bias Equilibrium** over `CauchyReal`. For `Is > 0` and `Vt > 0`, with `I(V) = Is * (exp(V / Vt) - 1)`: 1.… |
| [`L1573`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1573) | `cdi_continuum_shockley_rectification_asymmetry` | **Continuum Shockley Exponential Rectification Asymmetry** over `CauchyReal`. For `Is > 0`, `Vt > 0`, and any non-zero AC voltage amplitude `V > 0`: 1.… |
| [`L1659`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1659) | `cdi_continuum_boltzmann_donnan_exclusion` | **Continuum Boltzmann-Donnan Ion-Exclusion Ratio & Charge Separation** over `CauchyReal`. For `c_bulk > 0` and Donnan potential `phi_D > 0`, with… |
| [`L1742`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1742) | `cdi_continuum_desal_separation_work_nonneg` | **Continuum Two-Stream Desalination Logarithmic Gibbs Separation Work Non-Negativity** (0 axioms): For any thermal energy scale `0 ≤ᵣ RT`, permeate recovery… |
