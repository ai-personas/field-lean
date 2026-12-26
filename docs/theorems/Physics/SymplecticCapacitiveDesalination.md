# `FieldLean.Physics.SymplecticCapacitiveDesalination`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Physics/SymplecticCapacitiveDesalination.lean`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean)
- **Verified Metrics:** `1,832` lines · `36` public theorems · `0` private theorems · `24` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

MODULE 178: SELF-POWERED, SCALE-INVARIANT SYMPLECTIC BOUCHEROT–CAYLEY GYRATOR CAPACITIVE DEIONIZATION (SBCG-CDI) WATER FILTER

## Public Zero-Axiom Theorems (`36`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L43`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L43) | `m178_donnan_schur_polynomial_and_micro_dissipation` | **Theorem 178.1 (`m178_donnan_schur_polynomial_and_micro_dissipation`)**: Bottom-up Donnan interfacial Schur-complement polynomial identity and strictly… |
| [`L129`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L129) | `m178_faradaic_non_electrolysis_gyrator_clamp` | **Theorem 178.2 (`m178_faradaic_non_electrolysis_gyrator_clamp`)**: Proves exact rational margin `V_safe = 6/5 < 123/100 = V_split` (`3/100` margin) and… |
| [`L186`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L186) | `m178_onsager_hydro_harvester_dissipation_and_matched_power` | **Theorem 178.3 (`m178_onsager_hydro_harvester_dissipation_and_matched_power`)**: Bottom-up Onsager electrokinetic / micro-hydro harvester dissipation… |
| [`L278`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L278) | `m178_self_powered_zero_external_grid_equilibrium` | **Theorem 178.4 (`m178_self_powered_zero_external_grid_equilibrium`)**: Zero external grid power (`P_ext = 0`) equilibrium delivering strictly positive… |
| [`L305`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L305) | `m178_harvester_series_vs_parallel_crossover_law` | **Theorem 178.5 (`m178_harvester_series_vs_parallel_crossover_law`)**: Exact polynomial form of… |
| [`L367`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L367) | `m178_self_powered_desalination_ignition_threshold` | **Theorem 178.6 (`m178_self_powered_desalination_ignition_threshold`)**: Square-root-free polynomial vertex completion… |
| [`L414`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L414) | `m178_complex_cayley_shuttle_norm_and_first_law_balance` | **Theorem 178.7 (`m178_complex_cayley_shuttle_norm_and_first_law_balance`)**: Proves exact equivalence to `ComplexExt F` product… |
| [`L453`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L453) | `m178_quarter_turn_quadratic_gamma_brine_flush` | **Theorem 178.8 (`m178_quarter_turn_quadratic_gamma_brine_flush`)**: At `α = 1` starting from `(0, V0)`, proves `0 < (1 + γ)² + 1`… |
| [`L521`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L521) | `m178_universal_two_step_mobius_gaussian_swap` | **Theorem 178.9 (`m178_universal_two_step_mobius_gaussian_swap`)**: Universal 2-Step Gaussian-Rational Factorization of `90°` Charge Swap (`Π₊.re = Π₊.im`)… |
| [`L569`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L569) | `m178_staggered_voltage_ladder_carousel_fixed_point` | **Theorem 178.10 (`m178_staggered_voltage_ladder_carousel_fixed_point`)**: `(M + 1)`-Bed Staggered Voltage-Ladder Gyrator Carousel Theorem: 1. Differential… |
| [`L615`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L615) | `m178_quadrature_polarity_reversal_antifouling_rectification` | **Theorem 178.11 (`m178_quadrature_polarity_reversal_antifouling_rectification`)**: 4-Step Cayley Quadrature Polarity-Reversal Self-Cleaning Theorem: 1.… |
| [`L661`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L661) | `m178_sensorless_purity_inversion_and_two_freq_cramer_hardness` | **Theorem 178.12 (`m178_sensorless_purity_inversion_and_two_freq_cramer_hardness`)**: 1. Upstream gyrator current `(Zcell * ofReal V0) / sq (ofReal rg)`… |
| [`L735`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L735) | `m178_traceOpenPort_preserves_lossless_and_passive` | **Theorem 178.13 (`m178_traceOpenPort_preserves_lossless_and_passive`)**: Universal closure of lossless (`NonOrderedField K`) and passive (`OrderedField F`)… |
| [`L781`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L781) | `m178_tensorPower_and_cascadePower_preserves_lossless_and_passive` | **Theorem 178.14 (`m178_tensorPower_and_cascadePower_preserves_lossless_and_passive`)**: Arbitrary `k`-parallel throughput scaling and `s`-stage purity-depth… |
| [`L818`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L818) | `m178_exponential_cascade_attenuation_and_isovoltage_taper` | **Theorem 178.15 (`m178_exponential_cascade_attenuation_and_isovoltage_taper`)**: Grading stage `r`'s Boucherot gyration impedance as `X_r = X₀ / α^r` against… |
| [`L873`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L873) | `m178_scale_invariant_sbcg_cdi_master_synthesis` | **Theorem 178.16 (`m178_scale_invariant_sbcg_cdi_master_synthesis`)**: Master Pocket-Straw (`N = 1`) to Municipal-Plant (`N = k + 1`) Scale-Invariance… |
| [`L938`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L938) | `desalination_mass_conservation` | Conservation of solute and solvent mass across a two-stream desalination separator `Q_f = Q_p + Q_b`, `c_f * Q_f = c_p * Q_p + c_b * Q_b`. |
| [`L965`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L965) | `gibbsMinWork_eq_kl_mixture` | Exact decomposition of `gibbsMinWork` as a weighted convex mixture of per-stream KL terms. |
| [`L975`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L975) | `desalination_min_work_strictly_pos` | Strict positivity of the Gibbs minimum separation work `W_min > 0` whenever `RT > 0`, `0 < y_p ≤ 1`, and permeate differs from feed (`c_p ≠ c_0`). |
| [`L1045`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1045) | `m178_continuum_logarithmic_gibbs_mixing_pos` | **Continuum Logarithmic Gibbs / Kullback–Leibler Mixing Work Theorem** (0 axioms): Over constructive `CauchyReal` using the exact natural logarithm… |
| [`L1209`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1209) | `donnan_electroneutrality` | Donnan membrane electroneutrality: `c_+ = c_- + X_fixed`. |
| [`L1220`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1220) | `donnan_product_equilibrium` | Constructive `CauchyReal` Donnan product equilibrium: for any nonnegative discriminant `d = (X/2)² + c_bath²`, the constructive square root `s = realSqrt d _`… |
| [`L1236`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1236) | `m178_donnan_strict_coion_exclusion_and_counterion_enrichment` | **Strict Donnan Co-ion Exclusion & Counter-ion Enrichment** (`[OrderedField F]`): For a positively fixed-charged ion-exchange membrane (`X_fixed > 0`) in… |
| [`L1323`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1323) | `m178_rat_le_of_add_le_add_right` | — |
| [`L1336`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1336) | `m178_rat_not_lt_of_le` | — |
| [`L1375`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1375) | `m178_realNeg_mul_neg` | — |
| [`L1382`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1382) | `m178_realOne_sub_neg_one` | — |
| [`L1389`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1389) | `m178_realSub_eq_neg_sub` | — |
| [`L1397`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1397) | `m178_realTwo_mul_half` | — |
| [`L1405`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1405) | `m178_realAdd_self_eq_two_mul` | — |
| [`L1412`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1412) | `m178_realSq_sub_eq` | — |
| [`L1430`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1430) | `m178_realInvPos_congr` | — |
| [`L1503`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1503) | `m178_continuum_shockley_passivity_and_equilibrium` | **Continuum Shockley Diode Strict Passivity & Zero-Bias Equilibrium** over `CauchyReal`. For `Is > 0` and `Vt > 0`, with `I(V) = Is * (exp(V / Vt) - 1)`: 1.… |
| [`L1568`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1568) | `m178_continuum_shockley_rectification_asymmetry` | **Continuum Shockley Exponential Rectification Asymmetry** over `CauchyReal`. For `Is > 0`, `Vt > 0`, and any non-zero AC voltage amplitude `V > 0`: 1.… |
| [`L1654`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1654) | `m178_continuum_boltzmann_donnan_exclusion` | **Continuum Boltzmann-Donnan Ion-Exclusion Ratio & Charge Separation** over `CauchyReal`. For `c_bulk > 0` and Donnan potential `phi_D > 0`, with… |
| [`L1737`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1737) | `m178_continuum_desal_separation_work_nonneg` | **Continuum Two-Stream Desalination Logarithmic Gibbs Separation Work Non-Negativity** (0 axioms): For any thermal energy scale `0 ≤ᵣ RT`, permeate recovery… |
