# `FieldLean.Analysis.RiemannIntegralFTC`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/RiemannIntegralFTC.lean`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean)
- **Verified Metrics:** `8,220` lines · `182` public theorems · `112` private theorems · `46` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.ConstructiveCalculus — Bottom-Up Constructive Differential & Integral Calculus Wave 5 verified zero-axiom module (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`) providing: 1. **Bishop–Bridges Uniform Differentiability (`HasUniformDeriv`)**: linearity, scaling,

## Public Zero-Axiom Theorems (`182`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L32`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L32) | `_root_.AxiomaticCircuits.m178_rat_le_trans` | — |
| [`L40`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L40) | `_root_.AxiomaticCircuits.m178_rat_add_le_add_left` | — |
| [`L49`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L49) | `_root_.AxiomaticCircuits.m178_rat_add_le_add` | — |
| [`L52`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L52) | `_root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_left` | — |
| [`L56`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L56) | `_root_.AxiomaticCircuits.m178_rat_mul_le_mul_of_nonneg_right` | — |
| [`L60`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L60) | `_root_.AxiomaticCircuits.m178_rat_mul_nonneg` | — |
| [`L101`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L101) | `realOfRat_invSucc_nonneg` | — |
| [`L109`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L109) | `realSub_zero` | — |
| [`L114`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L114) | `realZero_sub` | — |
| [`L119`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L119) | `realSub_eq_add_neg` | — |
| [`L124`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L124) | `realNeg_neg` | — |
| [`L133`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L133) | `shared_776_realLe_neg_of_le` | — |
| [`L150`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L150) | `realLe_neg_iff` | Bidirectional negation reversal for `≤ᵣ`. |
| [`L154`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L154) | `realLe_of_realSub_nonneg` | — |
| [`L163`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L163) | `realSub_nonneg_of_realLe` | — |
| [`L175`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L175) | `realAbs_nonneg` | — |
| [`L180`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L180) | `realAbs_zero` | — |
| [`L185`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L185) | `realAbs_congr` | — |
| [`L189`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L189) | `realAbs_neg` | — |
| [`L194`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L194) | `realAbs_mul` | — |
| [`L200`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L200) | `realAbs_add_le` | — |
| [`L206`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L206) | `realAbs_le_realBound` | — |
| [`L211`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L211) | `realAbs_sub_comm` | — |
| [`L217`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L217) | `realAbs_sub_le` | — |
| [`L224`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L224) | `realMul_nonneg` | — |
| [`L283`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L283) | `realMul_le_mul_of_nonneg_left` | — |
| [`L293`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L293) | `realMul_le_mul_of_nonneg_right` | — |
| [`L297`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L297) | `realMul_le_mul_of_nonneg` | — |
| [`L302`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L302) | `realEquiv_of_tendsto` | — |
| [`L337`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L337) | `realSum_zero` | — |
| [`L338`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L338) | `realSum_succ` | — |
| [`L341`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L341) | `realSum_congr` | — |
| [`L346`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L346) | `realSum_add` | — |
| [`L359`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L359) | `realSum_mul_left` | — |
| [`L366`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L366) | `realSum_const` | — |
| [`L379`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L379) | `realSum_telescope` | — |
| [`L400`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L400) | `realSum_le_sum` | — |
| [`L405`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L405) | `realSum_abs_le` | — |
| [`L420`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L420) | `const_uniformlyContinuousOn` | — |
| [`L426`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L426) | `id_uniformlyContinuousOn` | — |
| [`L430`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L430) | `uniformlyContinuousOn_subinterval` | — |
| [`L438`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L438) | `uniformlyContinuousOn_congr` | — |
| [`L457`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L457) | `hasUniformDeriv_const` | — |
| [`L467`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L467) | `hasUniformDeriv_id` | — |
| [`L477`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L477) | `hasUniformDeriv_add` | — |
| [`L529`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L529) | `hasUniformDeriv_scale` | — |
| [`L575`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L575) | `hasUniformDeriv_neg` | — |
| [`L597`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L597) | `hasUniformDeriv_sub` | — |
| [`L613`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L613) | `hasUniformDeriv_congr` | — |
| [`L636`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L636) | `riemannSum_congr` | — |
| [`L641`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L641) | `riemannSum_const` | — |
| [`L664`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L664) | `riemannSum_add` | — |
| [`L670`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L670) | `riemannSum_scale` | — |
| [`L723`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L723) | `shared_161_realOfNat_nonneg` | — |
| [`L758`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L758) | `hasUniformDeriv_lipschitz_of_bound` | **Local Lipschitz Bound from Bounded Derivative**: If `f` has uniform derivative `f'` on `[a, b]` with `\|f'(x)\| ≤ M`, then for all `x, y ∈ [a, b]` with… |
| [`L802`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L802) | `hasUniformDeriv_mul` | **Product Rule** for `HasUniformDeriv` on `[a, b]`: `(f · g)' = f' · g + f · g'` given bounds `\|f\| ≤ Bf`, `\|g\| ≤ Bg`, `\|f'\| ≤ Mf` and uniform continuity… |
| [`L900`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L900) | `hasUniformDeriv_comp` | **Chain Rule** for `HasUniformDeriv`: If `g` has uniform derivative `g'` on `[c, d]` (with `\|g'\| ≤ Mg`), `f` has uniform derivative `f'` on `[a, b]` (with… |
| [`L992`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L992) | `gridPoint_zero` | — |
| [`L996`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L996) | `gridPoint_end` | — |
| [`L1005`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1005) | `gridPoint_diff` | — |
| [`L1018`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1018) | `stepSize_nonneg` | — |
| [`L1022`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1022) | `gridPoint_in_interval` | — |
| [`L1035`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1035) | `realSum_append` | — |
| [`L1045`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1045) | `realSum_blocks` | — |
| [`L1053`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1053) | `realSum_sub` | — |
| [`L1068`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1068) | `realAbs_of_nonneg` | — |
| [`L1101`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1101) | `realSum_le_sum_lt` | — |
| [`L1109`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1109) | `realSum_abs_le_const` | — |
| [`L1277`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1277) | `riemannSum_refine_bound` | Key refinement bound: subdividing each of the `N + 1` subintervals into `K + 1` pieces changes the Riemann sum by at most `((b - a) / (k + 1))` whenever… |
| [`L1289`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1289) | `stepSize_le_of_ge_integralModulus` | — |
| [`L1305`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1305) | `riemannSum_cauchy` | **Cauchy Convergence of Riemann Sums** for any `UniformlyContinuousOn` function on `[a, b]`. |
| [`L1348`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1348) | `constructiveIntegral_tendsto` | — |
| [`L1379`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1379) | `constructiveIntegral_const` | — |
| [`L1390`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1390) | `constructiveIntegral_congr` | — |
| [`L1414`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1414) | `realEquiv_of_realAbs_le_zero` | — |
| [`L1424`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1424) | `hasUniformDeriv_eval_congr` | — |
| [`L1480`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1480) | `constructiveIntegral_mono` | — |
| [`L1540`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1540) | `constructiveIntegral_scale` | — |
| [`L1571`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1571) | `ftc_constructive` | **Constructive Fundamental Theorem of Calculus (FTC)**: If `f` has uniform derivative `f'` on `[a, b]` with modulus `ωd`, and `f'` is uniformly continuous on… |
| [`L1681`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1681) | `_root_.AxiomaticCircuits.m178_rat_lt_of_lt_of_le` | — |
| [`L1736`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1736) | `cc_le_realMax_left` | — |
| [`L1742`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1742) | `shared_799_cc_realMax_eq_right` | — |
| [`L1846`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1846) | `realInvFrom_congr` | — |
| [`L1852`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1852) | `realInvFrom_eq_invPos` | — |
| [`L1857`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1857) | `shared_754_realZero_le_one` | — |
| [`L1897`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1897) | `realInvFrom_uniformlyContinuousOn` | — |
| [`L1928`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1928) | `realLn_one` | **`ln(1) = 0`**, proved directly from the degenerate definite integral. |
| [`L1945`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1945) | `realLn_le_sub_one` | **Fundamental inequality `ln(x) ≤ x - 1`** for `x ≥ᵣ 1`, since `1/t ≤ 1` on `[1, x]`. |
| [`L1987`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1987) | `realOne_le_two` | — |
| [`L2231`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2231) | `realLn_two_ge_7_12` | **`ln(2) ≥ 7/12`**: proved from the 3-step right-endpoint Riemann lower bound `(1/3) · (3/4 + 3/5 + 1/2) = 1/4 + 1/5 + 1/6 = 37/60 ≥ 7/12 = 35/60`. |
| [`L2447`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2447) | `realLn_scale_riemannSum` | Scaling invariance of the logarithm Riemann sum: `riemannSum (1/t) a (a·b) N ≈ᵣ riemannSum (1/t) 1 b N`. |
| [`L2455`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2455) | `realLn_scale_integral` | **Scaling Invariance of the Constructive Logarithm Integral**: `∫_a^{a·b} (1/t) dt ≈ᵣ ln(b)` for all `a ≥ᵣ 1`, `b ≥ᵣ 1`. |
| [`L2483`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2483) | `boltzmann_entropy_doubling_ge_7_12_kB` | — |
| [`L2488`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2488) | `shared_343_cc_realLe_of_realLt` | — |
| [`L2502`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2502) | `boltzmann_entropy_doubling_ge_half_kB` | — |
| [`L2530`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2530) | `clausius_integral_scale` | **Constructive Clausius Entropy Scaling**: `∫_{T_i}^{T_i · r} (C_th / T) dT ≈ᵣ C_th · ln(r)` for `C_th`, `T_i ≥ᵣ 1`, `r ≥ᵣ 1`. |
| [`L2566`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2566) | `_root_.AxiomaticCircuits.m178_rat_inv_inv` | — |
| [`L2701`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2701) | `realLn_congr` | Setoid congruence for `realLn`: `x ≈ᵣ y → realLn x hx ≈ᵣ realLn y hy`. |
| [`L2732`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2732) | `realLnPos_one` | **`realLnPos 1 ≈ᵣ 0`**. |
| [`L2744`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2744) | `realLnPos_eq_realLn_of_ge_one` | Agreement on `[1, ∞)`: `realLnPos x hx ≈ᵣ realLn x hx1` for `realOne ≤ᵣ x`. |
| [`L2758`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2758) | `realLnPos_inv` | **Reciprocal law on all `(0, ∞)`**: `realLnPos (1/x) ≈ᵣ -realLnPos x`. |
| [`L2776`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2776) | `realLn_ge_one_sub_inv` | Lower bound `1 - 1/b ≤ ln(b)` for all `b ≥ᵣ 1` with positivity witness `pb : RealPos b`, since `1/b ≤ 1/t` on `[1, b]`. |
| [`L2808`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2808) | `realLnPos_le_sub_one` | **Fundamental Gibbs Inequality on the ENTIRE Positive Real Ray `(0, ∞)`**: `realLnPos x hx ≤ᵣ x - 1` for EVERY `x > 0`, proved constructively with ZERO… |
| [`L2878`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2878) | `clausius_entropy_all_pos_temps_add` | Exact path additivity of Clausius entropy across ANY three positive temperatures `T₁, T₂, T₃ > 0`. |
| [`L2897`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2897) | `clausius_entropy_all_pos_temps_cycle` | Exact cycle vanishing of Clausius entropy for ANY two positive temperatures `T₁, T₂ > 0`. |
| [`L2906`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2906) | `ftc_constructive_id` | Explicit zero-axiom instantiation of `ftc_constructive` on the identity antiderivative: `∫_a^b 1 dt ≈ᵣ b - a`. |
| [`L2913`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2913) | `ftc_constructive_const` | Explicit zero-axiom instantiation of `ftc_constructive` on a constant antiderivative: `∫_a^b 0 dt ≈ᵣ c - c`. |
| [`L2920`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2920) | `realLnPos_congr` | **Setoid Congruence of `realLnPos`** across the entire positive real ray `(0, ∞)`. |
| [`L2932`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2932) | `double_uniformlyContinuousOn` | Uniform continuity of `x ↦ 2 * x` (`realAdd x x`) on `[a, b]` with explicit modulus `2*k + 1`. |
| [`L2949`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2949) | `hasUniformDeriv_sq` | Uniform derivative `(x²)' = 2x` (`realAdd x x`) on `[a, b]` with linear modulus `ω(k) = k`. |
| [`L2987`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2987) | `ftc_constructive_sq` | Non-trivial polynomial instantiation of `ftc_constructive`: `∫_a^b (2t) dt ≈ᵣ b² - a²` for all `a ≤ᵣ b` over `CauchyReal`. |
| [`L3121`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3121) | `shared_3_cc_le_realMax_right` | — |
| [`L3126`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3126) | `shared_926_cc_realMax_le` | — |
| [`L3139`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3139) | `cc_realMin_le_left` | — |
| [`L3143`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3143) | `cc_realMin_le_right` | — |
| [`L3147`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3147) | `cc_le_realMin` | — |
| [`L3187`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3187) | `shared_274_cc_sub_eq_zero_of_equiv` | — |
| [`L3191`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3191) | `shared_797_cc_sub_zero_imp_equiv` | — |
| [`L3246`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3246) | `shared_500_cc_realOfNat_add` | — |
| [`L3254`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3254) | `shared_947_cc_abs_sub_bound` | — |
| [`L3271`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3271) | `shared_575_cc_realEquiv_of_seq_eq` | — |
| [`L3441`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3441) | `hasUniformDeriv_subinterval` | Monotonic restriction of `HasUniformDeriv` to any subinterval `[a', b'] ⊆ [a, b]`. |
| [`L3454`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3454) | `ftc_zero_deriv_eq_left` | **Constructive Zero-Derivative Constancy (Endpoint Form)**. Proved directly from `ftc_constructive` (`L1653`) and `ftc_constructive_const` (`L3333`). |
| [`L3476`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3476) | `ftc_zero_deriv_const` | **Constructive Zero-Derivative Constancy (Two-Point Interior Form)**. |
| [`L3489`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3489) | `hasUniformDeriv_uniformlyContinuousOn_of_bound` | General Lipschitz-to-`UniformlyContinuousOn` combinator from `hasUniformDeriv_lipschitz_of_bound` (`L840`). |
| [`L3541`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3541) | `realLnFrom_eq_lnPos` | Agreement of `realLnFrom c hc t` with `realLnPos t ht` whenever `c ≤ᵣ t`. |
| [`L3548`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3548) | `realLnPos_ge_one_sub_inv` | **Global Gibbs Lower Bound on `(0, ∞)`**: `1 - 1/u ≤ᵣ realLnPos u hu` for every `u > 0`, derived directly from `realLnPos_le_sub_one` (`L3228`) on `1/u` and… |
| [`L3569`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3569) | `realExp_le_of_le` | Non-strict monotonicity of `realExp`: `x ≤ᵣ y → realExp x ≤ᵣ realExp y`. |
| [`L3681`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3681) | `hasUniformDeriv_exp` | Uniform derivative `(realExp)' = realExp` on any compact `[a, b]` with explicit modulus `ω(k) = realBound (realExp b) * (k + 1) - 1`. |
| [`L4508`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L4508) | `hasUniformDeriv_lnFrom_one` | **Uniform Derivative of `realLnFrom` on `[1, ∞)`** with exact linear modulus `ω(k) = k`, obtained by passing `cc_riemannSum_ln_secant_quad` to the `N → ∞`… |
| [`L4712`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L4712) | `realLn_mul_ge_one` | Multiplicative law `realLn (p * q) ≈ᵣ realLn p + realLn q` on `[1, ∞)` proved via `hasUniformDeriv_lnFrom_one` and `ftc_zero_deriv_eq_left` on… |
| [`L4980`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L4980) | `realLnPos_mul` | **Multiplicative Law of `realLnPos` Across the Entire Positive Real Ray `(0, ∞)`** (`realLnPos (x * y) ≈ᵣ realLnPos x + realLnPos y`, zero trichotomy). |
| [`L5051`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5051) | `hasUniformDeriv_lnFrom` | **Uniform Derivative of `realLnFrom c hc` on `[a, b]` (`c ≤ᵣ a`)** via the sign-free Gibbs sandwich `-(y - x)² / (x * y) ≤ᵣ ln(y/x) - (y - x)/x ≤ᵣ 0` with… |
| [`L5268`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5268) | `realLnPos_realExp` | **Mutual Inverse Theorem 1: `realLnPos (realExp x) (realExp_pos x) ≈ᵣ x` for all `x : CauchyReal`**. Constructively differentiates… |
| [`L5351`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5351) | `realExp_realLnPos` | **Mutual Inverse Theorem 2: `realExp (realLnPos u hu) ≈ᵣ u` for all `u > 0` (`hu : RealPos u`)**. Short non-circular proof via `v := u * exp(-ln(u))`… |
| [`L5396`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5396) | `realLn_realExp_of_ge_one` | **Corollary (`realLn` on `[1, ∞)` right-inverts `realExp`)**. |
| [`L5403`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5403) | `realExp_realLn_of_ge_one` | **Corollary (`realExp` left-inverts `realLn` on `[1, ∞)`)**. |
| [`L5415`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5415) | `realSin_abs_le_one` | Amplitude bound `\|realSin x\| ≤ᵣ 1` derived constructively from `real_pythagoras` (`L5395`) and `realSq_nonneg` (`ConstructiveReal.lean:L1428`). |
| [`L5448`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5448) | `realCos_abs_le_one` | Amplitude bound `\|realCos x\| ≤ᵣ 1` derived constructively from `real_pythagoras` (`L5395`). |
| [`L5500`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5500) | `hasUniformDeriv_sin` | **Uniform Derivative `(realSin)' = realCos`** on `[a, b]` with linear modulus `ω(k) = k`, combining `realSin_add`, `realSin_abs_le_one`, `realCos_abs_le_one`… |
| [`L5574`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5574) | `hasUniformDeriv_cos` | **Uniform Derivative `(realCos)' = -realSin`** on `[a, b]` with linear modulus `ω(k) = k`. |
| [`L5690`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5690) | `hasUniformDeriv_sq_of_bounded` | Reusable chain-rule combinator `(f(t)²)' = (f(t) + f(t)) * f'(t)` via `hasUniformDeriv_sq` (`L3369`). |
| [`L5760`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5760) | `shared_18_cc_one_eq_realOfNat_one` | — |
| [`L5768`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5768) | `harmonicOscillator_closedForm_solves_ode` | **Harmonic Oscillator Theorem 1 (Closed-Form Constructive Solution & IVP Satisfaction)**: For any `(x₀, v₀)` at `t₀` and `hω : RealPos ω`… |
| [`L6031`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6031) | `harmonicOscillator_energy_conservation` | **Harmonic Oscillator Theorem 2 (Mechanical Energy Conservation via Constructive FTC)**: For ANY trajectory `(x, v, acc)` satisfying `IsHarmonicOscillatorOn`… |
| [`L6068`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6068) | `harmonicOscillator_sub` | Linearity of `IsHarmonicOscillatorOn` under trajectory subtraction `(x₁ - x₂, v₁ - v₂, acc₁ - acc₂)`. |
| [`L6104`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6104) | `harmonicOscillator_zero_of_zero_init` | Zero-initial-state vanishing lemma via `harmonicOscillator_energy_conservation` + `realSq_nonneg`. |
| [`L6133`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6133) | `harmonicOscillator_ivp_unique` | **Harmonic Oscillator Theorem 3 (Constructive IVP Uniqueness without Grönwall's Inequality)**: Any two solutions `(x₁, v₁)` and `(x₂, v₂)` of… |
| [`L6151`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6151) | `harmonicOscillator_eq_closedForm` | **Harmonic Oscillator Theorem 4 (Every Solution Equals the Closed-Form Sinusoid)**: Every trajectory `(x, v, acc)` solving `IsHarmonicOscillatorOn` on… |
| [`L6168`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6168) | `realLnPos_le_one_eq_neg_realLn_inv` | Single-integral fast path for `realLnPos` on `(0, 1]`: evaluates `-realLn (1/x)` with a single Riemann integral rather than two. |
| [`L6211`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6211) | `uniformlyContinuousOn_eval_congr` | Any `UniformlyContinuousOn` function on `[a, b]` is automatically Setoid-extensional on `[a, b]`. |
| [`L6230`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6230) | `ucBound_pos` | — |
| [`L6236`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6236) | `uniformlyContinuousOn_bounded` | **Constructive Compact Boundedness**: every `UniformlyContinuousOn` function on `[a, b]` is uniformly bounded on `[a, b]` by `realOfNat (ucBound f a b ω)`. |
| [`L6295`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6295) | `uniformlyContinuousOn_add` | — |
| [`L6316`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6316) | `uniformlyContinuousOn_neg` | — |
| [`L6329`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6329) | `uniformlyContinuousOn_sub` | — |
| [`L6337`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6337) | `constructiveIntegral_add` | **Additivity of the Constructive Riemann Integral**: `∫_a^b (f + g) ≈ᵣ ∫_a^b f + ∫_a^b g`. |
| [`L6374`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6374) | `constructiveIntegral_sub` | **Subtractivity of the Constructive Riemann Integral**: `∫_a^b (f - g) ≈ᵣ ∫_a^b f - ∫_a^b g`. |
| [`L6400`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6400) | `constructiveIntegral_abs_le` | **Magnitude Bound for `constructiveIntegral`**: `\|∫_a^b f\| ≤ᵣ M * (b - a)` whenever `\|f\| ≤ᵣ M` on `[a, b]`. |
| [`L6455`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6455) | `constructiveIntegral_endpoints_congr` | **Full Setoid Congruence of `constructiveIntegral`** in both integration limits and integrand: `a₁ ≈ᵣ a₂ → b₁ ≈ᵣ b₂ → f ≈ᵣ g → ∫_{a₁}^{b₁} f ≈ᵣ ∫_{a₂}^{b₂} g`. |
| [`L6571`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6571) | `constructiveIntegral_endpoints_perturbation` | **Lipschitz Endpoint Perturbation Bound for `constructiveIntegral`** on subintervals of `[a, c]`. |
| [`L7021`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7021) | `constructiveIntegral_chasles` | **Chasles Interval Additivity for `constructiveIntegral`**: For any `a ≤ᵣ b` and `b ≤ᵣ c` and `UniformlyContinuousOn f a c ω`… |
| [`L7327`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7327) | `clampInterval_ge_left` | — |
| [`L7330`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7330) | `clampInterval_le_right` | — |
| [`L7334`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7334) | `clampInterval_eq_of_mem` | — |
| [`L7351`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7351) | `indefiniteIntegral_eq_constructiveIntegral` | — |
| [`L7374`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7374) | `orientedIntegral_antisymm` | — |
| [`L7384`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7384) | `orientedIntegral_chasles_any` | — |
| [`L7397`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7397) | `orientedIntegral_eq_constructiveIntegral` | — |
| [`L7534`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7534) | `ftc_part1_constructive` | **Constructive Fundamental Theorem of Calculus, Part I (`ftc_part1_constructive`)**: For any `UniformlyContinuousOn f a c ω` (`hac : a ≤ᵣ c`), the indefinite… |
| [`L7670`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7670) | `hasUniformDeriv_imp_deriv_uniformlyContinuousOn` | **Bishop–Bridges Proposition 5.4 (`hasUniformDeriv_imp_deriv_uniformlyContinuousOn`)**: Every uniformly differentiable function `HasUniformDeriv f f' a b ω`… |
| [`L7963`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7963) | `hasUniformDeriv_imp_uniformlyContinuousOn` | Every `HasUniformDeriv` function on a non-degenerate compact interval `[a, b]` is automatically `UniformlyContinuousOn` `[a, b]` without assuming an external… |
| [`L7983`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7983) | `hasUniformDeriv_bounded` | Automatic computable uniform `Nat` bounds on BOTH `\|f x\|` and `\|f' x\|` on `[a, b]` from `HasUniformDeriv f f' a b ω` on any non-degenerate interval… |
| [`L7999`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7999) | `ftc_constructive_of_pos` | **Derivative-Continuity-Free FTC Part II (`ftc_constructive_of_pos`)**: On any non-degenerate compact interval (`hab : a ≤ᵣ b`… |
| [`L8011`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8011) | `hasUniformDeriv_mul_auto` | **Bound-Free Product Rule (`hasUniformDeriv_mul_auto`)**: `(f · g)' = f' · g + f · g'` on `[a, b]` (`RealPos (realSub b a)`) with zero manual `Nat` bounds and… |
| [`L8045`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8045) | `hasUniformDeriv_comp_auto` | **Bound-Free Chain Rule (`hasUniformDeriv_comp_auto`)**: `(g ∘ f)' = (g' ∘ f) · f'` on non-degenerate `[a, b] → [c, d]` with zero manual `Nat` bounds. |
| [`L8073`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8073) | `hasUniformDeriv_sq_auto` | **Bound-Free Square Derivative Rule (`hasUniformDeriv_sq_auto`)**: `(f(x)²)' = 2 f(x) f'(x)` on non-degenerate `[a, b]` with zero manual `Nat` bounds. |
| [`L8106`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8106) | `hasUniformDeriv_lnPos_on_compact` | **Unclamped Compact-Interval Logarithm Derivative (`hasUniformDeriv_lnPos_on_compact`)**: Any `≈ᵣ`-extensional representation `(lnFn, invFn)` of… |
| [`L8139`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8139) | `hasUniformDeriv_lnPos_comp_auto` | **Unclamped Positive-Trajectory Logarithm Chain Rule (`hasUniformDeriv_lnPos_comp_auto`)**: For any `HasUniformDeriv f f' a b ωf` on non-degenerate `[a, b]`… |
| [`L8200`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8200) | `m178_rat_sub_nonneg_of_le` | — |
| [`L8204`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8204) | `m178_realLeft_distrib_sub` | — |
| [`L8210`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8210) | `shared_909_bud_realRight_distrib_sub` | — |
