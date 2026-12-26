# `FieldLean.Analysis.RiemannIntegralFTC`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/RiemannIntegralFTC.lean`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean)
- **Verified Metrics:** `8,334` lines · `167` public theorems · `148` private theorems · `46` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.ConstructiveCalculus — Bottom-Up Constructive Differential & Integral Calculus Wave 5 verified zero-axiom module (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`) providing: 1. **Bishop–Bridges Uniform Differentiability (`HasUniformDeriv`)**: linearity, scaling,

## Public Zero-Axiom Theorems (`167`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L121`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L121) | `realSub_self` | — |
| [`L123`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L123) | `realOfRat_invSucc_nonneg` | — |
| [`L129`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L129) | `realMul_zero_right` | — |
| [`L134`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L134) | `realMul_zero_left` | — |
| [`L137`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L137) | `realSub_zero` | — |
| [`L142`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L142) | `realZero_sub` | — |
| [`L147`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L147) | `realSub_eq_add_neg` | — |
| [`L152`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L152) | `realNeg_neg` | — |
| [`L157`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L157) | `realNeg_zero` | — |
| [`L162`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L162) | `realNeg_add` | — |
| [`L168`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L168) | `realMul_neg_left` | — |
| [`L174`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L174) | `realMul_neg_right` | — |
| [`L197`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L197) | `realLe_neg_iff` | Bidirectional negation reversal for `≤ᵣ`. |
| [`L201`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L201) | `realLe_of_realSub_nonneg` | — |
| [`L210`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L210) | `realSub_nonneg_of_realLe` | — |
| [`L222`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L222) | `realAbs_nonneg` | — |
| [`L227`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L227) | `realAbs_zero` | — |
| [`L232`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L232) | `realAbs_congr` | — |
| [`L236`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L236) | `realAbs_neg` | — |
| [`L241`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L241) | `realAbs_mul` | — |
| [`L247`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L247) | `realAbs_add_le` | — |
| [`L253`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L253) | `realAbs_le_realBound` | — |
| [`L258`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L258) | `realAbs_sub_comm` | — |
| [`L264`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L264) | `realAbs_sub_le` | — |
| [`L271`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L271) | `realMul_nonneg` | — |
| [`L330`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L330) | `realMul_le_mul_of_nonneg_left` | — |
| [`L340`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L340) | `realMul_le_mul_of_nonneg_right` | — |
| [`L344`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L344) | `realMul_le_mul_of_nonneg` | — |
| [`L349`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L349) | `realEquiv_of_tendsto` | — |
| [`L384`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L384) | `realSum_zero` | — |
| [`L385`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L385) | `realSum_succ` | — |
| [`L388`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L388) | `realSum_congr` | — |
| [`L393`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L393) | `realSum_add` | — |
| [`L406`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L406) | `realSum_mul_left` | — |
| [`L413`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L413) | `realSum_const` | — |
| [`L426`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L426) | `realSum_telescope` | — |
| [`L447`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L447) | `realSum_le_sum` | — |
| [`L452`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L452) | `realSum_abs_le` | — |
| [`L467`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L467) | `const_uniformlyContinuousOn` | — |
| [`L473`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L473) | `id_uniformlyContinuousOn` | — |
| [`L477`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L477) | `uniformlyContinuousOn_subinterval` | — |
| [`L485`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L485) | `uniformlyContinuousOn_congr` | — |
| [`L504`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L504) | `hasUniformDeriv_const` | — |
| [`L514`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L514) | `hasUniformDeriv_id` | — |
| [`L524`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L524) | `hasUniformDeriv_add` | — |
| [`L576`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L576) | `hasUniformDeriv_scale` | — |
| [`L622`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L622) | `hasUniformDeriv_neg` | — |
| [`L644`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L644) | `hasUniformDeriv_sub` | — |
| [`L660`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L660) | `hasUniformDeriv_congr` | — |
| [`L683`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L683) | `riemannSum_congr` | — |
| [`L688`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L688) | `riemannSum_const` | — |
| [`L711`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L711) | `riemannSum_add` | — |
| [`L717`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L717) | `riemannSum_scale` | — |
| [`L809`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L809) | `hasUniformDeriv_lipschitz_of_bound` | **Local Lipschitz Bound from Bounded Derivative**: If `f` has uniform derivative `f'` on `[a, b]` with `\|f'(x)\| ≤ M`, then for all `x, y ∈ [a, b]` with… |
| [`L853`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L853) | `hasUniformDeriv_mul` | **Product Rule** for `HasUniformDeriv` on `[a, b]`: `(f · g)' = f' · g + f · g'` given bounds `\|f\| ≤ Bf`, `\|g\| ≤ Bg`, `\|f'\| ≤ Mf` and uniform continuity… |
| [`L951`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L951) | `hasUniformDeriv_comp` | **Chain Rule** for `HasUniformDeriv`: If `g` has uniform derivative `g'` on `[c, d]` (with `\|g'\| ≤ Mg`), `f` has uniform derivative `f'` on `[a, b]` (with… |
| [`L1043`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1043) | `gridPoint_zero` | — |
| [`L1047`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1047) | `gridPoint_end` | — |
| [`L1056`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1056) | `gridPoint_diff` | — |
| [`L1069`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1069) | `stepSize_nonneg` | — |
| [`L1073`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1073) | `gridPoint_in_interval` | — |
| [`L1086`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1086) | `realSum_append` | — |
| [`L1096`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1096) | `realSum_blocks` | — |
| [`L1104`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1104) | `realSum_sub` | — |
| [`L1119`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1119) | `realAbs_of_nonneg` | — |
| [`L1152`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1152) | `realSum_le_sum_lt` | — |
| [`L1160`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1160) | `realSum_abs_le_const` | — |
| [`L1328`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1328) | `riemannSum_refine_bound` | Key refinement bound: subdividing each of the `N + 1` subintervals into `K + 1` pieces changes the Riemann sum by at most `((b - a) / (k + 1))` whenever… |
| [`L1340`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1340) | `stepSize_le_of_ge_integralModulus` | — |
| [`L1356`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1356) | `riemannSum_cauchy` | **Cauchy Convergence of Riemann Sums** for any `UniformlyContinuousOn` function on `[a, b]`. |
| [`L1399`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1399) | `constructiveIntegral_tendsto` | — |
| [`L1430`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1430) | `constructiveIntegral_const` | — |
| [`L1441`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1441) | `constructiveIntegral_congr` | — |
| [`L1465`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1465) | `realEquiv_of_realAbs_le_zero` | — |
| [`L1475`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1475) | `hasUniformDeriv_eval_congr` | — |
| [`L1531`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1531) | `constructiveIntegral_mono` | — |
| [`L1591`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1591) | `constructiveIntegral_scale` | — |
| [`L1622`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1622) | `ftc_constructive` | **Constructive Fundamental Theorem of Calculus (FTC)**: If `f` has uniform derivative `f'` on `[a, b]` with modulus `ωd`, and `f'` is uniformly continuous on… |
| [`L1787`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1787) | `cc_le_realMax_left` | — |
| [`L1908`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1908) | `realInvFrom_congr` | — |
| [`L1914`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1914) | `realInvFrom_eq_invPos` | — |
| [`L1959`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1959) | `realInvFrom_uniformlyContinuousOn` | — |
| [`L1990`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L1990) | `realLn_one` | **`ln(1) = 0`**, proved directly from the degenerate definite integral. |
| [`L2007`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2007) | `realLn_le_sub_one` | **Fundamental inequality `ln(x) ≤ x - 1`** for `x ≥ᵣ 1`, since `1/t ≤ 1` on `[1, x]`. |
| [`L2049`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2049) | `realOne_le_two` | — |
| [`L2079`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2079) | `realLn_two_ge_7_12` | **`ln(2) ≥ 7/12`**: proved from the 3-step right-endpoint Riemann lower bound `(1/3) · (3/4 + 3/5 + 1/2) = 1/4 + 1/5 + 1/6 = 37/60 ≥ 7/12 = 35/60`. |
| [`L2493`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2493) | `realLn_scale_riemannSum` | Scaling invariance of the logarithm Riemann sum: `riemannSum (1/t) a (a·b) N ≈ᵣ riemannSum (1/t) 1 b N`. |
| [`L2501`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2501) | `realLn_scale_integral` | **Scaling Invariance of the Constructive Logarithm Integral**: `∫_a^{a·b} (1/t) dt ≈ᵣ ln(b)` for all `a ≥ᵣ 1`, `b ≥ᵣ 1`. |
| [`L2529`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2529) | `boltzmann_entropy_doubling_ge_7_12_kB` | — |
| [`L2548`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2548) | `boltzmann_entropy_doubling_ge_half_kB` | — |
| [`L2576`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2576) | `clausius_integral_scale` | **Constructive Clausius Entropy Scaling**: `∫_{T_i}^{T_i · r} (C_th / T) dT ≈ᵣ C_th · ln(r)` for `C_th`, `T_i ≥ᵣ 1`, `r ≥ᵣ 1`. |
| [`L2763`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2763) | `realLn_congr` | Setoid congruence for `realLn`: `x ≈ᵣ y → realLn x hx ≈ᵣ realLn y hy`. |
| [`L2794`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2794) | `realLnPos_one` | **`realLnPos 1 ≈ᵣ 0`**. |
| [`L2806`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2806) | `realLnPos_eq_realLn_of_ge_one` | Agreement on `[1, ∞)`: `realLnPos x hx ≈ᵣ realLn x hx1` for `realOne ≤ᵣ x`. |
| [`L2820`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2820) | `realLnPos_inv` | **Reciprocal law on all `(0, ∞)`**: `realLnPos (1/x) ≈ᵣ -realLnPos x`. |
| [`L2838`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2838) | `realLn_ge_one_sub_inv` | Lower bound `1 - 1/b ≤ ln(b)` for all `b ≥ᵣ 1` with positivity witness `pb : RealPos b`, since `1/b ≤ 1/t` on `[1, b]`. |
| [`L2870`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2870) | `realLnPos_le_sub_one` | **Fundamental Gibbs Inequality on the ENTIRE Positive Real Ray `(0, ∞)`**: `realLnPos x hx ≤ᵣ x - 1` for EVERY `x > 0`, proved constructively with ZERO… |
| [`L2940`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2940) | `clausius_entropy_all_pos_temps_add` | Exact path additivity of Clausius entropy across ANY three positive temperatures `T₁, T₂, T₃ > 0`. |
| [`L2959`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2959) | `clausius_entropy_all_pos_temps_cycle` | Exact cycle vanishing of Clausius entropy for ANY two positive temperatures `T₁, T₂ > 0`. |
| [`L2968`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2968) | `ftc_constructive_id` | Explicit zero-axiom instantiation of `ftc_constructive` on the identity antiderivative: `∫_a^b 1 dt ≈ᵣ b - a`. |
| [`L2975`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2975) | `ftc_constructive_const` | Explicit zero-axiom instantiation of `ftc_constructive` on a constant antiderivative: `∫_a^b 0 dt ≈ᵣ c - c`. |
| [`L2982`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2982) | `realLnPos_congr` | **Setoid Congruence of `realLnPos`** across the entire positive real ray `(0, ∞)`. |
| [`L2994`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L2994) | `double_uniformlyContinuousOn` | Uniform continuity of `x ↦ 2 * x` (`realAdd x x`) on `[a, b]` with explicit modulus `2*k + 1`. |
| [`L3011`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3011) | `hasUniformDeriv_sq` | Uniform derivative `(x²)' = 2x` (`realAdd x x`) on `[a, b]` with linear modulus `ω(k) = k`. |
| [`L3049`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3049) | `ftc_constructive_sq` | Non-trivial polynomial instantiation of `ftc_constructive`: `∫_a^b (2t) dt ≈ᵣ b² - a²` for all `a ≤ᵣ b` over `CauchyReal`. |
| [`L3223`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3223) | `cc_realMin_le_left` | — |
| [`L3227`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3227) | `cc_realMin_le_right` | — |
| [`L3231`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3231) | `cc_le_realMin` | — |
| [`L3562`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3562) | `hasUniformDeriv_subinterval` | Monotonic restriction of `HasUniformDeriv` to any subinterval `[a', b'] ⊆ [a, b]`. |
| [`L3575`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3575) | `ftc_zero_deriv_eq_left` | **Constructive Zero-Derivative Constancy (Endpoint Form)**. Proved directly from `ftc_constructive` (`L1653`) and `ftc_constructive_const` (`L3333`). |
| [`L3597`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3597) | `ftc_zero_deriv_const` | **Constructive Zero-Derivative Constancy (Two-Point Interior Form)**. |
| [`L3610`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3610) | `hasUniformDeriv_uniformlyContinuousOn_of_bound` | General Lipschitz-to-`UniformlyContinuousOn` combinator from `hasUniformDeriv_lipschitz_of_bound` (`L840`). |
| [`L3662`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3662) | `realLnFrom_eq_lnPos` | Agreement of `realLnFrom c hc t` with `realLnPos t ht` whenever `c ≤ᵣ t`. |
| [`L3669`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3669) | `realLnPos_ge_one_sub_inv` | **Global Gibbs Lower Bound on `(0, ∞)`**: `1 - 1/u ≤ᵣ realLnPos u hu` for every `u > 0`, derived directly from `realLnPos_le_sub_one` (`L3228`) on `1/u` and… |
| [`L3690`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3690) | `realExp_le_of_le` | Non-strict monotonicity of `realExp`: `x ≤ᵣ y → realExp x ≤ᵣ realExp y`. |
| [`L3802`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L3802) | `hasUniformDeriv_exp` | Uniform derivative `(realExp)' = realExp` on any compact `[a, b]` with explicit modulus `ω(k) = realBound (realExp b) * (k + 1) - 1`. |
| [`L4629`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L4629) | `hasUniformDeriv_lnFrom_one` | **Uniform Derivative of `realLnFrom` on `[1, ∞)`** with exact linear modulus `ω(k) = k`, obtained by passing `cc_riemannSum_ln_secant_quad` to the `N → ∞`… |
| [`L4833`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L4833) | `realLn_mul_ge_one` | Multiplicative law `realLn (p * q) ≈ᵣ realLn p + realLn q` on `[1, ∞)` proved via `hasUniformDeriv_lnFrom_one` and `ftc_zero_deriv_eq_left` on… |
| [`L5101`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5101) | `realLnPos_mul` | **Multiplicative Law of `realLnPos` Across the Entire Positive Real Ray `(0, ∞)`** (`realLnPos (x * y) ≈ᵣ realLnPos x + realLnPos y`, zero trichotomy). |
| [`L5172`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5172) | `hasUniformDeriv_lnFrom` | **Uniform Derivative of `realLnFrom c hc` on `[a, b]` (`c ≤ᵣ a`)** via the sign-free Gibbs sandwich `-(y - x)² / (x * y) ≤ᵣ ln(y/x) - (y - x)/x ≤ᵣ 0` with… |
| [`L5389`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5389) | `realLnPos_realExp` | **Mutual Inverse Theorem 1: `realLnPos (realExp x) (realExp_pos x) ≈ᵣ x` for all `x : CauchyReal`**. Constructively differentiates… |
| [`L5472`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5472) | `realExp_realLnPos` | **Mutual Inverse Theorem 2: `realExp (realLnPos u hu) ≈ᵣ u` for all `u > 0` (`hu : RealPos u`)**. Short non-circular proof via `v := u * exp(-ln(u))`… |
| [`L5517`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5517) | `realLn_realExp_of_ge_one` | **Corollary (`realLn` on `[1, ∞)` right-inverts `realExp`)**. |
| [`L5524`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5524) | `realExp_realLn_of_ge_one` | **Corollary (`realExp` left-inverts `realLn` on `[1, ∞)`)**. |
| [`L5536`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5536) | `realSin_abs_le_one` | Amplitude bound `\|realSin x\| ≤ᵣ 1` derived constructively from `real_pythagoras` (`L5395`) and `realSq_nonneg` (`ConstructiveReal.lean:L1428`). |
| [`L5569`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5569) | `realCos_abs_le_one` | Amplitude bound `\|realCos x\| ≤ᵣ 1` derived constructively from `real_pythagoras` (`L5395`). |
| [`L5621`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5621) | `hasUniformDeriv_sin` | **Uniform Derivative `(realSin)' = realCos`** on `[a, b]` with linear modulus `ω(k) = k`, combining `realSin_add`, `realSin_abs_le_one`, `realCos_abs_le_one`… |
| [`L5695`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5695) | `hasUniformDeriv_cos` | **Uniform Derivative `(realCos)' = -realSin`** on `[a, b]` with linear modulus `ω(k) = k`. |
| [`L5811`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5811) | `hasUniformDeriv_sq_of_bounded` | Reusable chain-rule combinator `(f(t)²)' = (f(t) + f(t)) * f'(t)` via `hasUniformDeriv_sq` (`L3369`). |
| [`L5889`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L5889) | `harmonicOscillator_closedForm_solves_ode` | **Harmonic Oscillator Theorem 1 (Closed-Form Constructive Solution & IVP Satisfaction)**: For any `(x₀, v₀)` at `t₀` and `hω : RealPos ω`… |
| [`L6152`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6152) | `harmonicOscillator_energy_conservation` | **Harmonic Oscillator Theorem 2 (Mechanical Energy Conservation via Constructive FTC)**: For ANY trajectory `(x, v, acc)` satisfying `IsHarmonicOscillatorOn`… |
| [`L6189`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6189) | `harmonicOscillator_sub` | Linearity of `IsHarmonicOscillatorOn` under trajectory subtraction `(x₁ - x₂, v₁ - v₂, acc₁ - acc₂)`. |
| [`L6225`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6225) | `harmonicOscillator_zero_of_zero_init` | Zero-initial-state vanishing lemma via `harmonicOscillator_energy_conservation` + `realSq_nonneg`. |
| [`L6254`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6254) | `harmonicOscillator_ivp_unique` | **Harmonic Oscillator Theorem 3 (Constructive IVP Uniqueness without Grönwall's Inequality)**: Any two solutions `(x₁, v₁)` and `(x₂, v₂)` of… |
| [`L6272`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6272) | `harmonicOscillator_eq_closedForm` | **Harmonic Oscillator Theorem 4 (Every Solution Equals the Closed-Form Sinusoid)**: Every trajectory `(x, v, acc)` solving `IsHarmonicOscillatorOn` on… |
| [`L6288`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6288) | `factNat_eq_natFact` | Exact equality bridging `ConstructiveTrig.factNat` with `ConstructiveAnalysisExp.natFact`. |
| [`L6295`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6295) | `chooseN_eq_natChoose` | Exact equality bridging `ConstructiveTrig.chooseN` with `ConstructiveAnalysisExp.natChoose`. |
| [`L6304`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6304) | `realLnPos_le_one_eq_neg_realLn_inv` | Single-integral fast path for `realLnPos` on `(0, 1]`: evaluates `-realLn (1/x)` with a single Riemann integral rather than two. |
| [`L6349`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6349) | `uniformlyContinuousOn_eval_congr` | Any `UniformlyContinuousOn` function on `[a, b]` is automatically Setoid-extensional on `[a, b]`. |
| [`L6368`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6368) | `ucBound_pos` | — |
| [`L6374`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6374) | `uniformlyContinuousOn_bounded` | **Constructive Compact Boundedness**: every `UniformlyContinuousOn` function on `[a, b]` is uniformly bounded on `[a, b]` by `realOfNat (ucBound f a b ω)`. |
| [`L6433`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6433) | `uniformlyContinuousOn_add` | — |
| [`L6454`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6454) | `uniformlyContinuousOn_neg` | — |
| [`L6467`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6467) | `uniformlyContinuousOn_sub` | — |
| [`L6475`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6475) | `constructiveIntegral_add` | **Additivity of the Constructive Riemann Integral**: `∫_a^b (f + g) ≈ᵣ ∫_a^b f + ∫_a^b g`. |
| [`L6512`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6512) | `constructiveIntegral_sub` | **Subtractivity of the Constructive Riemann Integral**: `∫_a^b (f - g) ≈ᵣ ∫_a^b f - ∫_a^b g`. |
| [`L6538`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6538) | `constructiveIntegral_abs_le` | **Magnitude Bound for `constructiveIntegral`**: `\|∫_a^b f\| ≤ᵣ M * (b - a)` whenever `\|f\| ≤ᵣ M` on `[a, b]`. |
| [`L6593`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6593) | `constructiveIntegral_endpoints_congr` | **Full Setoid Congruence of `constructiveIntegral`** in both integration limits and integrand: `a₁ ≈ᵣ a₂ → b₁ ≈ᵣ b₂ → f ≈ᵣ g → ∫_{a₁}^{b₁} f ≈ᵣ ∫_{a₂}^{b₂} g`. |
| [`L6709`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L6709) | `constructiveIntegral_endpoints_perturbation` | **Lipschitz Endpoint Perturbation Bound for `constructiveIntegral`** on subintervals of `[a, c]`. |
| [`L7159`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7159) | `constructiveIntegral_chasles` | **Chasles Interval Additivity for `constructiveIntegral`**: For any `a ≤ᵣ b` and `b ≤ᵣ c` and `UniformlyContinuousOn f a c ω`… |
| [`L7465`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7465) | `clampInterval_ge_left` | — |
| [`L7468`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7468) | `clampInterval_le_right` | — |
| [`L7472`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7472) | `clampInterval_eq_of_mem` | — |
| [`L7489`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7489) | `indefiniteIntegral_eq_constructiveIntegral` | — |
| [`L7512`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7512) | `orientedIntegral_antisymm` | — |
| [`L7522`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7522) | `orientedIntegral_chasles_any` | — |
| [`L7535`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7535) | `orientedIntegral_eq_constructiveIntegral` | — |
| [`L7672`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7672) | `ftc_part1_constructive` | **Constructive Fundamental Theorem of Calculus, Part I (`ftc_part1_constructive`)**: For any `UniformlyContinuousOn f a c ω` (`hac : a ≤ᵣ c`), the indefinite… |
| [`L7808`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L7808) | `hasUniformDeriv_imp_deriv_uniformlyContinuousOn` | **Bishop–Bridges Proposition 5.4 (`hasUniformDeriv_imp_deriv_uniformlyContinuousOn`)**: Every uniformly differentiable function `HasUniformDeriv f f' a b ω`… |
| [`L8101`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8101) | `hasUniformDeriv_imp_uniformlyContinuousOn` | Every `HasUniformDeriv` function on a non-degenerate compact interval `[a, b]` is automatically `UniformlyContinuousOn` `[a, b]` without assuming an external… |
| [`L8121`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8121) | `hasUniformDeriv_bounded` | Automatic computable uniform `Nat` bounds on BOTH `\|f x\|` and `\|f' x\|` on `[a, b]` from `HasUniformDeriv f f' a b ω` on any non-degenerate interval… |
| [`L8137`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8137) | `ftc_constructive_of_pos` | **Derivative-Continuity-Free FTC Part II (`ftc_constructive_of_pos`)**: On any non-degenerate compact interval (`hab : a ≤ᵣ b`… |
| [`L8149`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8149) | `hasUniformDeriv_mul_auto` | **Bound-Free Product Rule (`hasUniformDeriv_mul_auto`)**: `(f · g)' = f' · g + f · g'` on `[a, b]` (`RealPos (realSub b a)`) with zero manual `Nat` bounds and… |
| [`L8183`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8183) | `hasUniformDeriv_comp_auto` | **Bound-Free Chain Rule (`hasUniformDeriv_comp_auto`)**: `(g ∘ f)' = (g' ∘ f) · f'` on non-degenerate `[a, b] → [c, d]` with zero manual `Nat` bounds. |
| [`L8211`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8211) | `hasUniformDeriv_sq_auto` | **Bound-Free Square Derivative Rule (`hasUniformDeriv_sq_auto`)**: `(f(x)²)' = 2 f(x) f'(x)` on non-degenerate `[a, b]` with zero manual `Nat` bounds. |
| [`L8244`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8244) | `hasUniformDeriv_lnPos_on_compact` | **Unclamped Compact-Interval Logarithm Derivative (`hasUniformDeriv_lnPos_on_compact`)**: Any `≈ᵣ`-extensional representation `(lnFn, invFn)` of… |
| [`L8277`](../../../FieldLean/Analysis/RiemannIntegralFTC.lean#L8277) | `hasUniformDeriv_lnPos_comp_auto` | **Unclamped Positive-Trajectory Logarithm Chain Rule (`hasUniformDeriv_lnPos_comp_auto`)**: For any `HasUniformDeriv f f' a b ωf` on non-degenerate `[a, b]`… |
