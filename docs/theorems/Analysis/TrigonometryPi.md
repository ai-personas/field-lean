# `FieldLean.Analysis.TrigonometryPi`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/TrigonometryPi.lean`](../../../FieldLean/Analysis/TrigonometryPi.lean)
- **Verified Metrics:** `6,895` lines · `162` public theorems · `189` private theorems · `72` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Bottom-Up Constructive Trigonometry (`ConstructiveTrig.lean`) 100% zero-axiom (`Init`-only Lean 4.15.0) constructive development of: 1. Alternating Taylor series `cosTaylor`, `sinTaylor`, entire `sincTaylor`, and complex exponential `cexpImagTaylor` over any `[OrderedField F]`,

## Public Zero-Axiom Theorems (`162`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L479`](../../../FieldLean/Analysis/TrigonometryPi.lean#L479) | `natCastF_zero` | — |
| [`L481`](../../../FieldLean/Analysis/TrigonometryPi.lean#L481) | `natCastF_succ` | — |
| [`L483`](../../../FieldLean/Analysis/TrigonometryPi.lean#L483) | `natCastF_one` | — |
| [`L486`](../../../FieldLean/Analysis/TrigonometryPi.lean#L486) | `natCastF_two` | — |
| [`L489`](../../../FieldLean/Analysis/TrigonometryPi.lean#L489) | `natCastF_add` | — |
| [`L495`](../../../FieldLean/Analysis/TrigonometryPi.lean#L495) | `natCastF_mul` | — |
| [`L501`](../../../FieldLean/Analysis/TrigonometryPi.lean#L501) | `natCastF_nonneg` | — |
| [`L508`](../../../FieldLean/Analysis/TrigonometryPi.lean#L508) | `natCastF_pos` | — |
| [`L515`](../../../FieldLean/Analysis/TrigonometryPi.lean#L515) | `natCastF_ne_zero` | — |
| [`L518`](../../../FieldLean/Analysis/TrigonometryPi.lean#L518) | `natCastF_le_mono` | — |
| [`L532`](../../../FieldLean/Analysis/TrigonometryPi.lean#L532) | `factNat_zero` | — |
| [`L534`](../../../FieldLean/Analysis/TrigonometryPi.lean#L534) | `factNat_succ` | — |
| [`L536`](../../../FieldLean/Analysis/TrigonometryPi.lean#L536) | `factNat_pos` | — |
| [`L545`](../../../FieldLean/Analysis/TrigonometryPi.lean#L545) | `factF_zero` | — |
| [`L547`](../../../FieldLean/Analysis/TrigonometryPi.lean#L547) | `factF_succ` | — |
| [`L551`](../../../FieldLean/Analysis/TrigonometryPi.lean#L551) | `factF_pos` | — |
| [`L554`](../../../FieldLean/Analysis/TrigonometryPi.lean#L554) | `factF_ne_zero` | — |
| [`L562`](../../../FieldLean/Analysis/TrigonometryPi.lean#L562) | `chooseN_zero` | — |
| [`L565`](../../../FieldLean/Analysis/TrigonometryPi.lean#L565) | `chooseN_eq_zero_of_lt` | — |
| [`L580`](../../../FieldLean/Analysis/TrigonometryPi.lean#L580) | `chooseN_self` | — |
| [`L587`](../../../FieldLean/Analysis/TrigonometryPi.lean#L587) | `chooseN_mul_fact` | — |
| [`L637`](../../../FieldLean/Analysis/TrigonometryPi.lean#L637) | `powF_zero` | — |
| [`L639`](../../../FieldLean/Analysis/TrigonometryPi.lean#L639) | `powF_succ` | — |
| [`L641`](../../../FieldLean/Analysis/TrigonometryPi.lean#L641) | `powF_one` | — |
| [`L643`](../../../FieldLean/Analysis/TrigonometryPi.lean#L643) | `powF_add` | — |
| [`L648`](../../../FieldLean/Analysis/TrigonometryPi.lean#L648) | `powF_mul_base` | — |
| [`L653`](../../../FieldLean/Analysis/TrigonometryPi.lean#L653) | `powF_neg` | — |
| [`L657`](../../../FieldLean/Analysis/TrigonometryPi.lean#L657) | `powF_neg_one_even` | — |
| [`L664`](../../../FieldLean/Analysis/TrigonometryPi.lean#L664) | `powF_neg_one_odd` | — |
| [`L667`](../../../FieldLean/Analysis/TrigonometryPi.lean#L667) | `powF_zero_succ` | — |
| [`L670`](../../../FieldLean/Analysis/TrigonometryPi.lean#L670) | `powF_nonneg` | — |
| [`L675`](../../../FieldLean/Analysis/TrigonometryPi.lean#L675) | `powF_pos` | — |
| [`L680`](../../../FieldLean/Analysis/TrigonometryPi.lean#L680) | `powF_le_mono` | — |
| [`L688`](../../../FieldLean/Analysis/TrigonometryPi.lean#L688) | `powF_two_ge_succ` | — |
| [`L703`](../../../FieldLean/Analysis/TrigonometryPi.lean#L703) | `powF_two_sided` | — |
| [`L719`](../../../FieldLean/Analysis/TrigonometryPi.lean#L719) | `ctSum_zero` | — |
| [`L721`](../../../FieldLean/Analysis/TrigonometryPi.lean#L721) | `ctSum_succ` | — |
| [`L723`](../../../FieldLean/Analysis/TrigonometryPi.lean#L723) | `ctSum_congr` | — |
| [`L730`](../../../FieldLean/Analysis/TrigonometryPi.lean#L730) | `ctSum_add` | — |
| [`L736`](../../../FieldLean/Analysis/TrigonometryPi.lean#L736) | `ctSum_sub` | — |
| [`L744`](../../../FieldLean/Analysis/TrigonometryPi.lean#L744) | `ctSum_neg` | — |
| [`L749`](../../../FieldLean/Analysis/TrigonometryPi.lean#L749) | `ctSum_const_zero` | — |
| [`L754`](../../../FieldLean/Analysis/TrigonometryPi.lean#L754) | `ctSum_mul_left` | — |
| [`L760`](../../../FieldLean/Analysis/TrigonometryPi.lean#L760) | `ctSum_mul_right` | — |
| [`L766`](../../../FieldLean/Analysis/TrigonometryPi.lean#L766) | `ctSum_le_ctSum` | — |
| [`L774`](../../../FieldLean/Analysis/TrigonometryPi.lean#L774) | `ctSum_two_sided` | — |
| [`L782`](../../../FieldLean/Analysis/TrigonometryPi.lean#L782) | `ctSum_nonneg` | — |
| [`L787`](../../../FieldLean/Analysis/TrigonometryPi.lean#L787) | `ctSum_pair_even_odd` | — |
| [`L800`](../../../FieldLean/Analysis/TrigonometryPi.lean#L800) | `ctSum_mul_ctSum` | — |
| [`L805`](../../../FieldLean/Analysis/TrigonometryPi.lean#L805) | `ctSum_swap` | — |
| [`L814`](../../../FieldLean/Analysis/TrigonometryPi.lean#L814) | `ctSum_shift_split` | — |
| [`L834`](../../../FieldLean/Analysis/TrigonometryPi.lean#L834) | `ctSum_binomial` | — |
| [`L898`](../../../FieldLean/Analysis/TrigonometryPi.lean#L898) | `powF_add_div_fact` | — |
| [`L947`](../../../FieldLean/Analysis/TrigonometryPi.lean#L947) | `cpow_zero` | — |
| [`L949`](../../../FieldLean/Analysis/TrigonometryPi.lean#L949) | `cpow_succ` | — |
| [`L951`](../../../FieldLean/Analysis/TrigonometryPi.lean#L951) | `cpow_add` | — |
| [`L956`](../../../FieldLean/Analysis/TrigonometryPi.lean#L956) | `cpow_I_mul_even` | — |
| [`L979`](../../../FieldLean/Analysis/TrigonometryPi.lean#L979) | `cpow_I_mul_odd` | — |
| [`L993`](../../../FieldLean/Analysis/TrigonometryPi.lean#L993) | `ctSumC_re` | — |
| [`L999`](../../../FieldLean/Analysis/TrigonometryPi.lean#L999) | `ctSumC_im` | — |
| [`L1028`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1028) | `cexpTerm_even_re` | — |
| [`L1037`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1037) | `cexpTerm_even_im` | — |
| [`L1041`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1041) | `cexpTerm_odd_re` | — |
| [`L1045`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1045) | `cexpTerm_odd_im` | — |
| [`L1054`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1054) | `cexpImagTaylor_split` | — |
| [`L1070`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1070) | `mul_sincTaylor_eq_sinTaylor` | — |
| [`L1079`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1079) | `cosTaylor_zero` | — |
| [`L1092`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1092) | `sinTaylor_zero` | — |
| [`L1095`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1095) | `sincTaylor_zero` | — |
| [`L1108`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1108) | `cosTaylor_neg` | — |
| [`L1114`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1114) | `sinTaylor_neg` | — |
| [`L1121`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1121) | `sincTaylor_neg` | — |
| [`L1139`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1139) | `cexpImagTaylor_conj` | — |
| [`L1188`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1188) | `cexpTerm_norm_bound` | — |
| [`L1253`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1253) | `ext` | — |
| [`L1263`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1263) | `sinJ_zero` | — |
| [`L1265`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1265) | `cosJ_zero` | — |
| [`L1272`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1272) | `sinJ_neg` | — |
| [`L1278`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1278) | `cosJ_neg` | — |
| [`L1285`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1285) | `pythagoras_jet2` | — |
| [`L1298`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1298) | `cosJ_add_nil` | — |
| [`L1328`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1328) | `sinJ_add_nil` | — |
| [`L1340`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1340) | `cosJ_double_nil` | — |
| [`L1358`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1358) | `cos_diff_secant_jet2` | — |
| [`L1561`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1561) | `expTail_le_two_mul_term` | — |
| [`L1579`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1579) | `powF_div_factF_bound_by_inv` | — |
| [`L1597`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1597) | `expTaylor_mono` | — |
| [`L1609`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1609) | `expTaylor_bounded` | — |
| [`L1984`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1984) | `cexpImagTaylor_mul_sub_add_bound` | Main Euler / Cauchy-Product Remainder Bound: `cexpImagTaylor α N * cexpImagTaylor β N - cexpImagTaylor (α + β) N` has both `.re` and `.im` bounded by… |
| [`L2155`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2155) | `ct_arch_inv` | — |
| [`L2177`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2177) | `ct_exists_bound_nat` | — |
| [`L2199`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2199) | `ct_cexpImagTaylor_zero` | — |
| [`L2229`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2229) | `expTail_tendstoZero` | — |
| [`L2294`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2294) | `cexpImagTaylor_mul_tendstoZero` | **Euler's Formula / Exponential Homomorphism** (limit form over any Archimedean `[OrderedField F]`)… |
| [`L2308`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2308) | `expTaylor_cauchy` | — |
| [`L2418`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2418) | `cosTaylor_cauchy` | — |
| [`L2449`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2449) | `sinTaylor_cauchy` | — |
| [`L2519`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2519) | `sincTaylor_cauchy` | — |
| [`L2673`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2673) | `cos_add_tendstoZero` | Helper: `cexpImagTaylor θ (2*M+1)` product rules immediately yield `cos(α + β)`, `sin(α + β)` addition & subtraction laws. |
| [`L2697`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2697) | `sin_add_tendstoZero` | — |
| [`L2722`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2722) | `cos_sub_tendstoZero` | — |
| [`L2729`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2729) | `sin_sub_tendstoZero` | — |
| [`L2737`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2737) | `pythagoras_tendstoZero` | **Pythagorean Unit-Circle Identity** derived bottom-up from Euler's formula: `sin²(θ) + cos²(θ) - 1 → 0`. |
| [`L2747`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2747) | `sin_cos_sq_le_one_plus_eps` | **Unit-Circle Bounds**: for every `θ : F` and `ε > 0`, eventually `sin²(θ) < 1 + ε` and `cos²(θ) < 1 + ε`. |
| [`L2770`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2770) | `cos_two_mul_tendstoZero` | **Double-Angle Cosine Identity** (`h_trig` derived bottom-up): `cos(2x) - (1 - 2 sin²(x)) → 0`. |
| [`L2800`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2800) | `sin_two_mul_tendstoZero` | **Double-Angle Sine Identity**: `sin(2x) - 2 sin(x) cos(x) → 0`. |
| [`L2815`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2815) | `josephson_cos_diff_secant_tendstoZero` | **Josephson Difference-to-Product Secant Identity** (`JosephsonTrigLaw.cos_diff_secant` derived bottom-up)… |
| [`L2929`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2929) | `isArchimedean_FieldLeanRat` | `FieldLeanRat` satisfies `IsArchimedeanF` unconditionally with **ZERO axioms**! |
| [`L2997`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2997) | `cosMag_step_le` | For `0 ≤ q ≤ 2` and `j ≥ 1`, consecutive `\|cosTerm q j\|` magnitudes are non-increasing: `q^{2j+2}/(2j+2)! ≤ q^{2j}/(2j)!` (since… |
| [`L3045`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3045) | `sinMag_step_le` | For `0 ≤ q ≤ 2` and ALL `j : Nat`, consecutive `\|sinTerm q j\|` magnitudes are non-increasing: `q^{2j+3}/(2j+3)! ≤ q^{2j+1}/(2j+1)!` (since… |
| [`L3089`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3089) | `ct_alt_sum_bracket` | Generic alternating-series Leibniz bound (proved cleanly by 2-step induction on `r`). |
| [`L3154`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3154) | `cosTaylor_le_even_of_ge` | Alternating cosine bracket for `0 ≤ q ≤ 2`: - odd partial sum `cosTaylor q (2k+1)` ≤ `cosTaylor q M` for all `M ≥ 2k+1` (when `k ≥ 0`) - even partial sum… |
| [`L3191`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3191) | `cosTaylor_ge_odd_of_ge` | — |
| [`L3226`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3226) | `sinTaylor_ge_odd_of_ge` | — |
| [`L3366`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3366) | `cosTaylor4_neg_of_nat_cert` | Universal zero-axiom negative-sign certificate for `cosTaylor (p/q) 4 < 0` in ANY `[OrderedField F]`. |
| [`L3418`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3418) | `cosTaylor5_pos_of_nat_cert` | Universal zero-axiom positive-sign certificate for `0 < cosTaylor (p/q) 5` in ANY `[OrderedField F]`. |
| [`L3514`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3514) | `cosTaylor_three_halves_5_pos` | — |
| [`L3517`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3517) | `cosTaylor_eight_fifths_4_neg` | — |
| [`L3520`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3520) | `cosTaylor_piHalfLo_5_pos` | — |
| [`L3523`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3523) | `cosTaylor_piHalfHi_4_neg` | — |
| [`L3959`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3959) | `bisectState_hi_neg` | — |
| [`L3967`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3967) | `halfPiSeq_in_interval` | — |
| [`L4443`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4443) | `halfPiSeq_cauchy` | — |
| [`L4462`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4462) | `piSeq_cauchy` | — |
| [`L4482`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4482) | `pi_enclosure_endpoints` | Certified rational enclosure of `π/2 ∈ [157/100, 63/40]` and `π ∈ [314/100, 315/100]`: `0 < cosTaylor (157/100) 5`, `cosTaylor (63/40) 4 < 0`… |
| [`L4504`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4504) | `sin_cos_eventually_bounded_two` | Eventual `[-2, 2]` bound on `sinTaylor q` and `cosTaylor q` for any `q : FieldLeanRat`. |
| [`L4548`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4548) | `cos_pi_tendsto_neg_one` | **Bottom-Up Derivation of `cos(π) → -1`** (`h_cos_pi` derived from `sin(π/2) → 1` & double-angle!). |
| [`L4611`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4611) | `sin_pi_tendsto_zero` | **Bottom-Up Derivation of `sin(π) → 0`** from `cos(π/2) → 0` and `sin(2x) - 2 sin(x) cos(x) → 0`. |
| [`L4623`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4623) | `sin_shift_pi_tendsto_zero` | **Bottom-Up Derivation of Half-Period Sine Inversion `sin(φ + π) + sin(φ) → 0`** (`h_sin_shift`!). |
| [`L4652`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4652) | `cos_shift_pi_tendsto_zero` | **Bottom-Up Derivation of Half-Period Cosine Inversion `cos(φ + π) + cos(φ) → 0`**. |
| [`L4682`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4682) | `cos_add_two_pi_tendsto_zero` | **Bottom-Up Derivation of `2π`-Periodicity of Cosine**: `cos(φ + 2π) - cos(φ) → 0`. |
| [`L4704`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4704) | `sin_add_two_pi_tendsto_zero` | **Bottom-Up Derivation of `2π`-Periodicity of Sine**: `sin(φ + 2π) - sin(φ) → 0`. |
| [`L4778`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4778) | `realPi_eq_two_mul_realHalfPi` | Exact identity `realPi ≈ᵣ 2 * realHalfPi`. |
| [`L5340`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5340) | `realSin_zero` | — |
| [`L5345`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5345) | `realCos_zero` | — |
| [`L5350`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5350) | `realSincHalfDiff_diag` | — |
| [`L5395`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5395) | `real_pythagoras` | **Continuum Pythagorean Unit-Circle Identity**: `sin²(φ) + cos²(φ) ≈ᵣ 1`. |
| [`L5521`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5521) | `real_josephson_cos_diff_secant` | **Continuum Josephson Difference-to-Product Secant Identity** over `CauchyReal`. |
| [`L5710`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5710) | `realCos_congr` | **Setoid Congruence of `realCos`**: `x ≈ᵣ y → realCos x ≈ᵣ realCos y`. |
| [`L5755`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5755) | `realSin_congr` | **Setoid Congruence of `realSin`**: `x ≈ᵣ y → realSin x ≈ᵣ realSin y`. |
| [`L5800`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5800) | `realSinc_congr` | **Setoid Congruence of `realSinc`**: `x ≈ᵣ y → realSinc x ≈ᵣ realSinc y`. |
| [`L5846`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5846) | `realSincHalfDiff_congr` | **Setoid Congruence of `realSincHalfDiff`**: `φ₀ ≈ᵣ φ₀' → φ₁ ≈ᵣ φ₁' → realSincHalfDiff φ₀ φ₁ ≈ᵣ realSincHalfDiff φ₀' φ₁'`. |
| [`L5888`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5888) | `realCos_pi_neg_one` | **`cos(π) ≈ᵣ -1`** over `CauchyReal`, proved bottom-up from certified bisection `realPi` and `realCos`. |
| [`L5960`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5960) | `realSin_pi_zero` | **`sin(π) ≈ᵣ 0`** over `CauchyReal`, proved bottom-up from certified bisection `realPi` and `realSin`. |
| [`L6109`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6109) | `realCos_taylor_approx` | Public `cosTaylor` polynomial approximation theorem for `realCos`. |
| [`L6115`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6115) | `realSin_taylor_approx` | Public `sinTaylor` polynomial approximation theorem for `realSin`. |
| [`L6121`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6121) | `realSinc_taylor_approx` | Public `sincTaylor` polynomial approximation theorem for `realSinc`. |
| [`L6127`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6127) | `realCosTaylor_lip` | Public Lipschitz bound for `cosTaylor` over `FieldLeanRat`. |
| [`L6133`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6133) | `realSinTaylor_lip` | Public Lipschitz bound for `sinTaylor` over `FieldLeanRat`. |
| [`L6279`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6279) | `cosTaylor_quad_rem_le` | Alternating Leibniz quadratic remainder for `cosTaylor` on `[-1, 1]`. |
| [`L6307`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6307) | `sinTaylor_quad_rem_le` | Alternating Leibniz quadratic remainder for `sinTaylor` on `[-1, 1]`. |
| [`L6339`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6339) | `realSin_quad_rem_of_unit_abs_seq` | Pointwise unit-clamped quadratic remainder for `realSin`: `\|realSin h - h\| ≤ᵣ (1/2) * h²`. |
| [`L6374`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6374) | `realCos_quad_rem_of_unit_abs_seq` | Pointwise unit-clamped quadratic remainder for `realCos`: `\|realCos h - 1\| ≤ᵣ (1/2) * h²`. |
| [`L6537`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6537) | `realCos_add` | Constructive cosine angle-addition theorem on `CauchyReal`, lifted from `cos_add_tendstoZero` (`L2673`). |
| [`L6612`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6612) | `realSin_add` | Constructive sine angle-addition theorem on `CauchyReal`, lifted from `sin_add_tendstoZero` (`L2697`). |
| [`L6713`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6713) | `cosDoubleAngle_sub_eq` | Exact polynomial factorization of the cosine double-angle error: `cosDoubleAngle c₁ - cosDoubleAngle c₂ = 2 * (c₁ - c₂) * (c₁ + c₂)`. |
| [`L6728`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6728) | `sinDoubleAngle_sub_eq` | Exact polynomial factorization of the sine double-angle error: `sinDoubleAngle s₁ c₁ - sinDoubleAngle s₂ c₂ = 2 * ((s₁ - s₂) * c₁ + s₂ * (c₁ - c₂))`. |
| [`L6740`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6740) | `pythagorean_preserved_by_doubleAngle` | Pythagorean identity is preserved identically by double-angle steps: if `c² + s² = 1`, then `(cosDoubleAngle c)² + (sinDoubleAngle s c)² = 1`. |
| [`L6799`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6799) | `cosDoubleAngle_abs_err` | Concrete double-angle error bound for cosine on `FieldLeanRat`: if `\|c₁\| ≤ M`, `\|c₂\| ≤ M`, and `\|c₁ - c₂\| ≤ ε`, then… |
| [`L6825`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6825) | `sinDoubleAngle_abs_err` | Concrete double-angle error bound for sine on `FieldLeanRat`: if `\|c₁\| ≤ M`, `\|s₂\| ≤ M`, `\|s₁ - s₂\| ≤ ε`, and `\|c₁ - c₂\| ≤ ε`, then… |
| [`L6876`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6876) | `ratCosFast_zero` | — |
| [`L6884`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6884) | `ratSinFast_zero` | — |
