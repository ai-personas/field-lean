# `FieldLean.Analysis.ExponentialHyperbolic`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/ExponentialHyperbolic.lean`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean)
- **Verified Metrics:** `4,797` lines · `163` public theorems · `42` private theorems · `61` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Section 1: Bottom-Up Combinatorics, `fieldNatCast`, `fieldPow`, and `fieldSum`

## Public Zero-Axiom Theorems (`163`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L17`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L17) | `natFact_pos` | — |
| [`L24`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L24) | `natChoose_zero` | — |
| [`L27`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L27) | `natChoose_eq_zero_of_lt` | — |
| [`L41`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L41) | `natChoose_self` | — |
| [`L55`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L55) | `z_nat_succ_sub` | — |
| [`L64`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L64) | `z_nat_sub_pos_of_lt` | — |
| [`L74`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L74) | `natChoose_mul_fact` | — |
| [`L128`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L128) | `nat_lt_two_pow` | — |
| [`L140`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L140) | `nat_le_two_pow` | — |
| [`L143`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L143) | `natPow_pos` | — |
| [`L160`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L160) | `fieldNatCast_zero` | — |
| [`L161`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L161) | `fieldNatCast_one` | — |
| [`L163`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L163) | `fieldNatCast_two` | — |
| [`L167`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L167) | `fieldNatCast_three` | — |
| [`L171`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L171) | `fieldNatCast_add` | — |
| [`L178`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L178) | `fieldNatCast_mul` | — |
| [`L187`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L187) | `fieldNatCast_pos_succ` | — |
| [`L200`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L200) | `fieldNatCast_pos_of_pos` | — |
| [`L205`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L205) | `fieldNatCast_nonneg` | — |
| [`L209`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L209) | `fieldNatCast_ne_zero_of_pos` | — |
| [`L213`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L213) | `fieldNatCast_fact_pos` | — |
| [`L216`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L216) | `fieldNatCast_fact_ne_zero` | — |
| [`L219`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L219) | `fieldNatCast_le_of_le` | — |
| [`L228`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L228) | `fieldNatCast_lt_of_lt` | — |
| [`L249`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L249) | `ord_mul_le_mul_nonneg` | — |
| [`L257`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L257) | `ord_div_le_div_of_nonneg` | — |
| [`L274`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L274) | `ord_le_of_mul_le_mul_right` | — |
| [`L282`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L282) | `ord_pos_of_mul_pos_right` | — |
| [`L288`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L288) | `ord_sub_le_sub_of_le` | — |
| [`L299`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L299) | `fieldPow_zero` | — |
| [`L300`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L300) | `fieldPow_succ` | — |
| [`L301`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L301) | `fieldPow_one` | — |
| [`L303`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L303) | `fieldPow_two` | — |
| [`L307`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L307) | `fieldPow_zero_succ` | — |
| [`L310`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L310) | `fieldPow_add` | — |
| [`L316`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L316) | `fieldPow_nonneg` | — |
| [`L320`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L320) | `fieldPow_pos` | — |
| [`L324`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L324) | `fieldPow_natCast` | — |
| [`L331`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L331) | `fieldPow_div` | — |
| [`L348`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L348) | `fieldPow_le_fieldPow` | — |
| [`L355`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L355) | `fieldPow_lt_fieldPow` | — |
| [`L367`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L367) | `fieldPow_even_nonneg` | — |
| [`L374`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L374) | `fieldPow_neg_even` | — |
| [`L382`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L382) | `fieldPow_neg_odd` | — |
| [`L391`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L391) | `fieldSum_zero_eq` | — |
| [`L392`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L392) | `fieldSum_succ` | — |
| [`L394`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L394) | `fieldSum_add` | — |
| [`L405`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L405) | `fieldSum_neg` | — |
| [`L410`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L410) | `fieldSum_sub` | — |
| [`L418`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L418) | `fieldSum_mul_left` | — |
| [`L423`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L423) | `fieldSum_mul_right` | — |
| [`L428`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L428) | `fieldSum_congr` | — |
| [`L436`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L436) | `fieldSum_const_zero` | — |
| [`L440`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L440) | `fieldSum_nonneg` | — |
| [`L449`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L449) | `fieldSum_le_fieldSum` | — |
| [`L458`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L458) | `fieldSum_mono_of_nonneg` | — |
| [`L468`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L468) | `fieldSum_split_head` | — |
| [`L473`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L473) | `fieldSum_add_range` | — |
| [`L489`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L489) | `fieldSum_geom_half` | — |
| [`L526`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L526) | `absF_of_lt` | — |
| [`L533`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L533) | `neg_le_absF` | — |
| [`L547`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L547) | `le_absF` | — |
| [`L555`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L555) | `absF_add_le` | — |
| [`L565`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L565) | `absF_inv_of_pos` | — |
| [`L568`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L568) | `absF_div_of_pos` | — |
| [`L571`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L571) | `absF_fieldPow` | — |
| [`L575`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L575) | `absF_fieldSum_le` | — |
| [`L594`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L594) | `expTerm_zero_idx` | — |
| [`L599`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L599) | `expTerm_one_idx` | — |
| [`L605`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L605) | `expTerm_two_idx` | — |
| [`L611`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L611) | `expTerm_zero_base_succ` | — |
| [`L615`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L615) | `expTerm_step` | — |
| [`L626`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L626) | `expTerm_nonneg` | — |
| [`L632`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L632) | `expTerm_pos` | — |
| [`L637`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L637) | `expTerm_neg_even` | — |
| [`L641`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L641) | `expTerm_neg_odd` | — |
| [`L645`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L645) | `expTerm_even_nonneg` | — |
| [`L650`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L650) | `expTerm_absF` | — |
| [`L655`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L655) | `expTaylor_zero` | — |
| [`L663`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L663) | `expTaylor_one_add_le` | — |
| [`L676`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L676) | `expTaylor_one_add_lt` | — |
| [`L691`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L691) | `expTaylor_pos_of_nonneg` | — |
| [`L704`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L704) | `expTaylor_strict_mono_nonneg` | — |
| [`L723`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L723) | `expTaylor_mono_nonneg` | — |
| [`L736`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L736) | `expTaylor_mono_deg` | — |
| [`L744`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L744) | `expTerm_add_eq_conv` | Exact finite binomial convolution identity: `(x + y)^m / m! = ∑_{j=0}^m (x^j / j!) * (y^{m-j} / (m-j)!)`. |
| [`L799`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L799) | `fieldSum_diag_eq_cauchy` | — |
| [`L1078`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1078) | `expTaylor_mul_sub_add_eq_rem` | Exact Cauchy-product difference formula for `expTaylor`… |
| [`L1101`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1101) | `cauchyRem_cauchyKeep_self` | — |
| [`L1111`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1111) | `fieldSum_cauchyKeep_eq_diag` | — |
| [`L1131`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1131) | `expTaylor_mul_le_expTaylor_double` | For non-negative `u, v`, `expTaylor u N * expTaylor v N ≤ expTaylor (u + v) (2 * N)`. |
| [`L1172`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1172) | `expTaylor_add_sub_mul_abs_le` | General Cauchy-product error bound over any `[OrderedField F]` with `[DecidableRel]`… |
| [`L1196`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1196) | `expTerm_geom_step` | — |
| [`L1224`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1224) | `expTaylor_tail_le_term` | — |
| [`L1252`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1252) | `expTerm_base_bound` | — |
| [`L1266`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1266) | `expTerm_at_modulus_le` | — |
| [`L1299`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1299) | `expTaylor_cauchy_bound` | General Cauchy bound for `expTaylor x` over any `[OrderedField F]` with `[DecidableRel]`. |
| [`L1379`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1379) | `expTaylor_add_cauchy_bound` | General addition-law convergence bound over any `[OrderedField F]` with `[DecidableRel]`. |
| [`L1395`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1395) | `expTaylor_upper_bound` | Uniform upper bound on `expTaylor r N` for `0 ≤ r ≤ fieldNatCast B` and ALL `N : Nat`. |
| [`L1421`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1421) | `expTaylor_convex_tangent_neg_unit` | Convex tangent bound for `-1 ≤ x < 0`: `1 + x + x²/3 ≤ expTaylor x N` for all `N ≥ 3`. |
| [`L1577`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1577) | `one_le_coshTaylor` | — |
| [`L1623`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1623) | `coshTaylor_pos` | — |
| [`L1626`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1626) | `coshTaylor_sq_sub_sinhTaylor_sq` | — |
| [`L1674`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1674) | `tanhTaylor_bounds_of_pos` | — |
| [`L1724`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1724) | `fieldNatCast_rat_eq_ratOfNat` | — |
| [`L1742`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1742) | `absF_rat_le_ratBound` | — |
| [`L1841`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1841) | `ratExpLim_cauchy` | Bottom-up Cauchy convergence of `ratExpLim q` with computable modulus `expModulus (ratBound q) k`. |
| [`L1847`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1847) | `ratExpLim_add_cauchy` | Bottom-up Addition Law (Homomorphic Boltzmann Law) for `ratExpLim`. |
| [`L1854`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1854) | `ratExpLim_mul_neg_cauchy` | Bottom-up reciprocal law: `ratExpLim q N * ratExpLim (-q) N → 1`. |
| [`L1865`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1865) | `ratExpLim_pos_lower_bound` | Bottom-up uniform positive lower bound on `expTaylor q N` for EVERY `q : FieldLeanRat` (including negative `q`, via `1 / expTaylor (-q) N`). |
| [`L1931`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1931) | `ratExpLim_convex_tangent` | Bottom-up convex tangent inequality (`1 + q < exp(q)` for EVERY `q ≠ 0` in `FieldLeanRat`). |
| [`L1969`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1969) | `ratCosh_sq_sub_sinh_sq_cauchy` | Bottom-up `cosh²(q) - sinh²(q) → 1` on `FieldLeanRat`. |
| [`L1977`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L1977) | `ratTanh_bounds_eventually` | Eventually `-1 < tanhTaylor q N < 1` for EVERY `q : FieldLeanRat`. |
| [`L2000`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2000) | `one_add_absF_pos` | — |
| [`L2006`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2006) | `constructiveBrillouinTanh_law` | Bottom-up proof that `constructiveBrillouinTanh` satisfies `BrillouinTanhLaw` over ANY `[OrderedField F]`. |
| [`L2115`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2115) | `quad_exp_pos_of_nonneg` | — |
| [`L2126`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2126) | `quad_exp_strict_mono_nonneg` | — |
| [`L2138`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2138) | `constructivePiecewiseExp_pos` | — |
| [`L2160`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2160) | `constructivePiecewiseExp_law` | Bottom-up proof that `constructivePiecewiseExp` satisfies `BoltzmannExpLaw` over ANY `[OrderedField F]`. |
| [`L2244`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2244) | `constructivePiecewiseExp_strict_tangent` | Strict convex tangent inequality for `constructivePiecewiseExp`: `x ≠ 0 → 1 + x < constructivePiecewiseExp x` over ANY `[OrderedField F]`. |
| [`L2320`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2320) | `constructiveShockleyDiode_is_diode` | Bottom-up proof that `constructiveShockleyDiode` is a strict drift-diffusion diode. |
| [`L2326`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2326) | `constructiveShockleyDiode_strict_pos_power` | Bottom-up strict passivity for `constructiveShockleyDiode` (`v ≠ 0 → 0 < v * i_D(v)`). |
| [`L2332`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2332) | `constructiveShockleyDiode_nonneg_power` | Bottom-up non-negative passivity for `constructiveShockleyDiode` (`∀ v, 0 ≤ v * i_D(v)`). |
| [`L2368`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2368) | `jet2ExpHom_zero` | — |
| [`L2386`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2386) | `jet2ExpHom_add` | — |
| [`L2441`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2441) | `shared_684_cae_fieldNatCast_eq_ratNatCast` | Bridge lemma: `fieldNatCast n = ratNatCast n` over `FieldLeanRat`. |
| [`L2598`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2598) | `expTaylor_lipschitz_le` | Sharp uniform Lipschitz bound for `expTaylor` on `[-B, B]` for ALL degrees `N : Nat`. |
| [`L2645`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L2645) | `expLipNat_pos` | — |
| [`L3319`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L3319) | `realExp_congr` | **Setoid Congruence of `realExp`**: `x ≈ᵣ y → realExp x ≈ᵣ realExp y`. |
| [`L3415`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L3415) | `realExp_zero` | **`realExp realZero ≈ᵣ realOne`**. |
| [`L3450`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L3450) | `realTanh_zero` | **`realTanh realZero ≈ᵣ realZero`**. |
| [`L3684`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L3684) | `realExp_add` | **Continuum Exponential Addition Law**: `exp(x + y) ≈ᵣ exp(x) * exp(y)`. |
| [`L3696`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L3696) | `realExp_mul_neg` | Helper: `realExp (realNeg x) * realExp x ≈ᵣ realOne`. |
| [`L3702`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L3702) | `_root_.AxiomaticCircuits.realMul_zero_left` | Helper: `realMul realZero x ≈ᵣ realZero` and `realMul x realZero ≈ᵣ realZero`. |
| [`L3708`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L3708) | `_root_.AxiomaticCircuits.realMul_zero_right` | — |
| [`L3712`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L3712) | `_root_.AxiomaticCircuits.realSub_self` | — |
| [`L3717`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L3717) | `realCosh_sq_sub_sinh_sq` | **Continuum Hyperbolic Identity**: `cosh²(x) - sinh²(x) ≈ᵣ 1`. |
| [`L3851`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L3851) | `realExp_strict_mono` | **Strict Monotonicity of `realExp`** (propositional `Nonempty` wrapper). |
| [`L4004`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4004) | `realShockleyCurrent_zero` | **Unconditional Constructive Shockley Diode Zero-Current Law** over `CauchyReal`. |
| [`L4039`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4039) | `realShockleyCurrent_nonneg_power` | **Passivity (`0 ≤ᵣ v * I(v)`) of `realShockleyCurrent`** for `Is > 0`, `vt_inv > 0`. |
| [`L4249`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4249) | `realInvPos_congr` | Setoid congruence of `realInvPos` on strictly positive constructive reals. |
| [`L4262`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4262) | `realCosh_congr` | **Setoid Congruence of `realCosh`**: `x ≈ᵣ y → realCosh x ≈ᵣ realCosh y`. |
| [`L4268`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4268) | `realSinh_congr` | **Setoid Congruence of `realSinh`**: `x ≈ᵣ y → realSinh x ≈ᵣ realSinh y`. |
| [`L4274`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4274) | `realTanh_congr` | **Setoid Congruence of `realTanh`**: `x ≈ᵣ y → realTanh x ≈ᵣ realTanh y`. |
| [`L4280`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4280) | `realShockleyCurrent_congr` | **Setoid Congruence of `realShockleyCurrent`** in all arguments (`Is`, `vt_inv`, and `v`). |
| [`L4349`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4349) | `shared_415_cae_le_of_eq` | — |
| [`L4375`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4375) | `realExp_seq_eq` | Definitional sequence equation for `(realExp x).seq n`. |
| [`L4382`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4382) | `realExpMonoIdx_ge_self` | Index growth `m ≤ realExpMonoIdx x L m` proved directly from `cae_monoIdx` recursion. |
| [`L4388`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4388) | `realExpDeg_ge_self` | Degree lower bounds exported from `cae_deg`. |
| [`L4401`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4401) | `realExpDeg_ge_expModulus` | — |
| [`L4418`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4418) | `expTaylor_quad_tail_abs_le` | Termwise absolute-value domination for the degree-`≥ 2` Taylor tail of `expTaylor`… |
| [`L4452`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4452) | `realExp_one_add_le_of_seq_nonneg` | Pointwise non-negative lower tangent bound `1 + d ≤ᵣ realExp d` for `∀ m, 0 ≤ d.seq m`. |
| [`L4489`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4489) | `realExp_quad_rem_of_unit_abs_seq` | Pointwise two-sided quadratic remainder `\|realExp h - 1 - h\| ≤ᵣ \|h\|²` for any `h : CauchyReal` with `∀ m, ratAbs (h.seq m) ≤ 1`, combining… |
| [`L4614`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4614) | `ratRepeatedSq_eq_fieldPow` | Exact algebraic identity: `ratRepeatedSq y m = fieldPow y (natPow 2 m)`. |
| [`L4626`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4626) | `ratRepeatedSq_one` | — |
| [`L4632`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4632) | `ratRepeatedSq_nonneg` | — |
| [`L4647`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4647) | `ratExpFast_zero` | — |
| [`L4654`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4654) | `_root_.AxiomaticCircuits.m178_nat_sub_add_cancel` | — |
| [`L4657`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4657) | `ratExpFast_nonneg_of_nonneg` | — |
| [`L4673`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4673) | `ratExpFast_scaled_abs_le_one` | Range-reduction guarantee: for any `\|x\| ≤ B`, dividing by `2^(expHalvings B)` yields `≤ 1`. |
| [`L4704`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4704) | `realRepeatedSq_congr` | — |
| [`L4729`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4729) | `realRepeatedSq_realExp` | Algebraic scaling law for `realRepeatedSq ∘ realExp`: `(exp(x / 2^m))^(2^m) ≈ᵣ exp(x)`. |
| [`L4788`](../../../FieldLean/Analysis/ExponentialHyperbolic.lean#L4788) | `realExpFast_equiv_realExp` | Constructive equivalence `realExpFast x ≈ᵣ realExp x` proved directly via `realExp_add`. |
