# `FieldLean.Physics.SymplecticCapacitiveDesalination`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Physics/SymplecticCapacitiveDesalination.lean`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean)
- **Verified Metrics:** `2,065` lines · `49` public theorems · `20` private theorems · `24` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Public Zero-Axiom Theorems (`49`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L155`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L155) | `m178_donnan_schur_polynomial_and_micro_dissipation` | **Theorem 178.1 (`m178_donnan_schur_polynomial_and_micro_dissipation`)**: Bottom-up Donnan interfacial Schur-complement polynomial identity and strictly constr… |
| [`L241`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L241) | `m178_faradaic_non_electrolysis_gyrator_clamp` | **Theorem 178.2 (`m178_faradaic_non_electrolysis_gyrator_clamp`)**: Proves exact rational margin `V_safe = 6/5 < 123/100 = V_split` (`3/100` margin) and proves… |
| [`L298`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L298) | `m178_onsager_hydro_harvester_dissipation_and_matched_power` | **Theorem 178.3 (`m178_onsager_hydro_harvester_dissipation_and_matched_power`)**: Bottom-up Onsager electrokinetic / micro-hydro harvester dissipation sum-of-s… |
| [`L390`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L390) | `m178_self_powered_zero_external_grid_equilibrium` | **Theorem 178.4 (`m178_self_powered_zero_external_grid_equilibrium`)**: Zero external grid power (`P_ext = 0`) equilibrium delivering strictly positive continu… |
| [`L417`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L417) | `m178_harvester_series_vs_parallel_crossover_law` | **Theorem 178.5 (`m178_harvester_series_vs_parallel_crossover_law`)**: Exact polynomial form of `(G_elec + G_don) * (P_ser_max - P_par_max) = (G_don - G_elec)… |
| [`L479`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L479) | `m178_self_powered_desalination_ignition_threshold` | **Theorem 178.6 (`m178_self_powered_desalination_ignition_threshold`)**: Square-root-free polynomial vertex completion `4 A (-A g_B² + B g_B - C) = (B² - 4 A C… |
| [`L550`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L550) | `m178_complex_cayley_shuttle_norm_and_first_law_balance` | **Theorem 178.7 (`m178_complex_cayley_shuttle_norm_and_first_law_balance`)**: Proves exact equivalence to `ComplexExt F` product `⟨1+γ, α⟩ * ⟨vA⁺, vB⁺⟩ = ⟨1-γ,… |
| [`L589`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L589) | `m178_quarter_turn_quadratic_gamma_brine_flush` | **Theorem 178.8 (`m178_quarter_turn_quadratic_gamma_brine_flush`)**: At `α = 1` starting from `(0, V0)`, proves `0 < (1 + γ)² + 1`, `((1 + γ)² + 1) vA⁺ = 2 V0`… |
| [`L657`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L657) | `m178_universal_two_step_mobius_gaussian_swap` | **Theorem 178.9 (`m178_universal_two_step_mobius_gaussian_swap`)**: Universal 2-Step Gaussian-Rational Factorization of `90°` Charge Swap (`Π₊.re = Π₊.im`) plu… |
| [`L705`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L705) | `m178_staggered_voltage_ladder_carousel_fixed_point` | **Theorem 178.10 (`m178_staggered_voltage_ladder_carousel_fixed_point`)**: `(M + 1)`-Bed Staggered Voltage-Ladder Gyrator Carousel Theorem: 1. Differential swa… |
| [`L751`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L751) | `m178_quadrature_polarity_reversal_antifouling_rectification` | **Theorem 178.11 (`m178_quadrature_polarity_reversal_antifouling_rectification`)**: 4-Step Cayley Quadrature Polarity-Reversal Self-Cleaning Theorem: 1. 4-step… |
| [`L797`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L797) | `m178_sensorless_purity_inversion_and_two_freq_cramer_hardness` | **Theorem 178.12 (`m178_sensorless_purity_inversion_and_two_freq_cramer_hardness`)**: 1. Upstream gyrator current `(Zcell * ofReal V0) / sq (ofReal rg)` decoup… |
| [`L871`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L871) | `m178_traceOpenPort_preserves_lossless_and_passive` | **Theorem 178.13 (`m178_traceOpenPort_preserves_lossless_and_passive`)**: Universal closure of lossless (`NonOrderedField K`) and passive (`OrderedField F`) op… |
| [`L917`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L917) | `m178_tensorPower_and_cascadePower_preserves_lossless_and_passive` | **Theorem 178.14 (`m178_tensorPower_and_cascadePower_preserves_lossless_and_passive`)**: Arbitrary `k`-parallel throughput scaling and `s`-stage purity-depth c… |
| [`L954`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L954) | `m178_exponential_cascade_attenuation_and_isovoltage_taper` | **Theorem 178.15 (`m178_exponential_cascade_attenuation_and_isovoltage_taper`)**: Grading stage `r`'s Boucherot gyration impedance as `X_r = X₀ / α^r` against… |
| [`L1009`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1009) | `m178_scale_invariant_sbcg_cdi_master_synthesis` | **Theorem 178.16 (`m178_scale_invariant_sbcg_cdi_master_synthesis`)**: Master Pocket-Straw (`N = 1`) to Municipal-Plant (`N = k + 1`) Scale-Invariance Synthesi… |
| [`L1093`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1093) | `desalination_mass_conservation` | Conservation of solute and solvent mass across a two-stream desalination separator `Q_f = Q_p + Q_b`, `c_f * Q_f = c_p * Q_p + c_b * Q_b`. |
| [`L1120`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1120) | `gibbsMinWork_eq_kl_mixture` | Exact decomposition of `gibbsMinWork` as a weighted convex mixture of per-stream KL terms. |
| [`L1130`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1130) | `desalination_min_work_strictly_pos` | Strict positivity of the Gibbs minimum separation work `W_min > 0` whenever `RT > 0`, `0 < y_p ≤ 1`, and permeate differs from feed (`c_p ≠ c_0`). |
| [`L1200`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1200) | `m178_continuum_logarithmic_gibbs_mixing_pos` | **Continuum Logarithmic Gibbs / Kullback–Leibler Mixing Work Theorem** (0 axioms): Over constructive `CauchyReal` using the exact natural logarithm `realLnPos`… |
| [`L1364`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1364) | `donnan_electroneutrality` | Donnan membrane electroneutrality: `c_+ = c_- + X_fixed`. |
| [`L1375`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1375) | `donnan_product_equilibrium` | Constructive `CauchyReal` Donnan product equilibrium: for any nonnegative discriminant `d = (X/2)² + c_bath²`, the constructive square root `s = realSqrt d _`… |
| [`L1391`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1391) | `m178_donnan_strict_coion_exclusion_and_counterion_enrichment` | **Strict Donnan Co-ion Exclusion & Counter-ion Enrichment** (`[OrderedField F]`): For a positively fixed-charged ion-exchange membrane (`X_fixed > 0`) in conta… |
| [`L1472`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1472) | `m178_rat_inv_one` | — |
| [`L1477`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1477) | `m178_rat_inv_inv` | — |
| [`L1491`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1491) | `m178_nat_sub_add_cancel` | — |
| [`L1496`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1496) | `m178_rat_le_trans` | — |
| [`L1503`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1503) | `m178_rat_add_le_add_left` | — |
| [`L1509`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1509) | `m178_rat_add_le_add` | — |
| [`L1517`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1517) | `m178_rat_le_of_add_le_add_right` | — |
| [`L1524`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1524) | `m178_rat_mul_le_mul_of_nonneg_left` | — |
| [`L1532`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1532) | `m178_rat_mul_le_mul_of_nonneg_right` | — |
| [`L1537`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1537) | `m178_rat_inv_le_inv` | — |
| [`L1549`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1549) | `m178_rat_lt_of_lt_of_le` | — |
| [`L1555`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1555) | `m178_rat_mul_nonneg` | — |
| [`L1560`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1560) | `m178_rat_sub_nonneg_of_le` | — |
| [`L1564`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1564) | `m178_rat_not_lt_of_le` | — |
| [`L1603`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1603) | `m178_realNeg_mul_neg` | — |
| [`L1610`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1610) | `m178_realOne_sub_neg_one` | — |
| [`L1617`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1617) | `m178_realSub_eq_neg_sub` | — |
| [`L1624`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1624) | `m178_realLeft_distrib_sub` | — |
| [`L1630`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1630) | `m178_realTwo_mul_half` | — |
| [`L1638`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1638) | `m178_realAdd_self_eq_two_mul` | — |
| [`L1645`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1645) | `m178_realSq_sub_eq` | — |
| [`L1663`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1663) | `m178_realInvPos_congr` | — |
| [`L1736`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1736) | `m178_continuum_shockley_passivity_and_equilibrium` | **Continuum Shockley Diode Strict Passivity & Zero-Bias Equilibrium** over `CauchyReal`. For `Is > 0` and `Vt > 0`, with `I(V) = Is * (exp(V / Vt) - 1)`: 1. Ex… |
| [`L1801`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1801) | `m178_continuum_shockley_rectification_asymmetry` | **Continuum Shockley Exponential Rectification Asymmetry** over `CauchyReal`. For `Is > 0`, `Vt > 0`, and any non-zero AC voltage amplitude `V > 0`: 1. `I(V) +… |
| [`L1887`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1887) | `m178_continuum_boltzmann_donnan_exclusion` | **Continuum Boltzmann-Donnan Ion-Exclusion Ratio & Charge Separation** over `CauchyReal`. For `c_bulk > 0` and Donnan potential `phi_D > 0`, with `c_in_plus =… |
| [`L1970`](../../../FieldLean/Physics/SymplecticCapacitiveDesalination.lean#L1970) | `m178_continuum_desal_separation_work_nonneg` | **Continuum Two-Stream Desalination Logarithmic Gibbs Separation Work Non-Negativity** (0 axioms): For any thermal energy scale `0 ≤ᵣ RT`, permeate recovery `0… |
