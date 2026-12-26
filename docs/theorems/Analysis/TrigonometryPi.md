# `FieldLean.Analysis.TrigonometryPi`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/TrigonometryPi.lean`](../../../FieldLean/Analysis/TrigonometryPi.lean)
- **Verified Metrics:** `6,829` lines · `169` public theorems · `108` private theorems · `78` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Bottom-Up Constructive Trigonometry (`ConstructiveTrig.lean`) 100% zero-axiom (`Init`-only Lean 4.15.0) constructive development of: 1. Alternating Taylor series `cosTaylor`, `sinTaylor`, entire `sincTaylor`, and complex exponential `cexpImagTaylor` over any `[OrderedField F]`,

## Public Zero-Axiom Theorems (`169`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L228`](../../../FieldLean/Analysis/TrigonometryPi.lean#L228) | `natCastF_zero` | — |
| [`L230`](../../../FieldLean/Analysis/TrigonometryPi.lean#L230) | `natCastF_succ` | — |
| [`L232`](../../../FieldLean/Analysis/TrigonometryPi.lean#L232) | `natCastF_one` | — |
| [`L235`](../../../FieldLean/Analysis/TrigonometryPi.lean#L235) | `natCastF_two` | — |
| [`L238`](../../../FieldLean/Analysis/TrigonometryPi.lean#L238) | `natCastF_add` | — |
| [`L244`](../../../FieldLean/Analysis/TrigonometryPi.lean#L244) | `natCastF_mul` | — |
| [`L250`](../../../FieldLean/Analysis/TrigonometryPi.lean#L250) | `natCastF_nonneg` | — |
| [`L257`](../../../FieldLean/Analysis/TrigonometryPi.lean#L257) | `natCastF_pos` | — |
| [`L264`](../../../FieldLean/Analysis/TrigonometryPi.lean#L264) | `natCastF_ne_zero` | — |
| [`L267`](../../../FieldLean/Analysis/TrigonometryPi.lean#L267) | `natCastF_le_mono` | — |
| [`L282`](../../../FieldLean/Analysis/TrigonometryPi.lean#L282) | `factF_zero` | — |
| [`L284`](../../../FieldLean/Analysis/TrigonometryPi.lean#L284) | `factF_succ` | — |
| [`L288`](../../../FieldLean/Analysis/TrigonometryPi.lean#L288) | `factF_pos` | — |
| [`L291`](../../../FieldLean/Analysis/TrigonometryPi.lean#L291) | `factF_ne_zero` | — |
| [`L301`](../../../FieldLean/Analysis/TrigonometryPi.lean#L301) | `powF_zero` | — |
| [`L303`](../../../FieldLean/Analysis/TrigonometryPi.lean#L303) | `powF_succ` | — |
| [`L305`](../../../FieldLean/Analysis/TrigonometryPi.lean#L305) | `powF_one` | — |
| [`L307`](../../../FieldLean/Analysis/TrigonometryPi.lean#L307) | `powF_add` | — |
| [`L312`](../../../FieldLean/Analysis/TrigonometryPi.lean#L312) | `powF_mul_base` | — |
| [`L317`](../../../FieldLean/Analysis/TrigonometryPi.lean#L317) | `powF_neg` | — |
| [`L321`](../../../FieldLean/Analysis/TrigonometryPi.lean#L321) | `powF_neg_one_even` | — |
| [`L328`](../../../FieldLean/Analysis/TrigonometryPi.lean#L328) | `powF_neg_one_odd` | — |
| [`L331`](../../../FieldLean/Analysis/TrigonometryPi.lean#L331) | `powF_zero_succ` | — |
| [`L334`](../../../FieldLean/Analysis/TrigonometryPi.lean#L334) | `powF_nonneg` | — |
| [`L339`](../../../FieldLean/Analysis/TrigonometryPi.lean#L339) | `powF_pos` | — |
| [`L344`](../../../FieldLean/Analysis/TrigonometryPi.lean#L344) | `powF_le_mono` | — |
| [`L352`](../../../FieldLean/Analysis/TrigonometryPi.lean#L352) | `powF_two_ge_succ` | — |
| [`L367`](../../../FieldLean/Analysis/TrigonometryPi.lean#L367) | `powF_two_sided` | — |
| [`L383`](../../../FieldLean/Analysis/TrigonometryPi.lean#L383) | `ctSum_zero` | — |
| [`L385`](../../../FieldLean/Analysis/TrigonometryPi.lean#L385) | `ctSum_succ` | — |
| [`L387`](../../../FieldLean/Analysis/TrigonometryPi.lean#L387) | `ctSum_congr` | — |
| [`L394`](../../../FieldLean/Analysis/TrigonometryPi.lean#L394) | `ctSum_add` | — |
| [`L400`](../../../FieldLean/Analysis/TrigonometryPi.lean#L400) | `ctSum_sub` | — |
| [`L408`](../../../FieldLean/Analysis/TrigonometryPi.lean#L408) | `ctSum_neg` | — |
| [`L413`](../../../FieldLean/Analysis/TrigonometryPi.lean#L413) | `ctSum_const_zero` | — |
| [`L418`](../../../FieldLean/Analysis/TrigonometryPi.lean#L418) | `ctSum_mul_left` | — |
| [`L424`](../../../FieldLean/Analysis/TrigonometryPi.lean#L424) | `ctSum_mul_right` | — |
| [`L430`](../../../FieldLean/Analysis/TrigonometryPi.lean#L430) | `ctSum_le_ctSum` | — |
| [`L438`](../../../FieldLean/Analysis/TrigonometryPi.lean#L438) | `ctSum_two_sided` | — |
| [`L446`](../../../FieldLean/Analysis/TrigonometryPi.lean#L446) | `ctSum_nonneg` | — |
| [`L451`](../../../FieldLean/Analysis/TrigonometryPi.lean#L451) | `ctSum_pair_even_odd` | — |
| [`L464`](../../../FieldLean/Analysis/TrigonometryPi.lean#L464) | `ctSum_mul_ctSum` | — |
| [`L469`](../../../FieldLean/Analysis/TrigonometryPi.lean#L469) | `ctSum_swap` | — |
| [`L478`](../../../FieldLean/Analysis/TrigonometryPi.lean#L478) | `ctSum_shift_split` | — |
| [`L498`](../../../FieldLean/Analysis/TrigonometryPi.lean#L498) | `ctSum_binomial` | — |
| [`L565`](../../../FieldLean/Analysis/TrigonometryPi.lean#L565) | `powF_add_div_fact` | — |
| [`L614`](../../../FieldLean/Analysis/TrigonometryPi.lean#L614) | `cpow_zero` | — |
| [`L616`](../../../FieldLean/Analysis/TrigonometryPi.lean#L616) | `cpow_succ` | — |
| [`L618`](../../../FieldLean/Analysis/TrigonometryPi.lean#L618) | `cpow_add` | — |
| [`L623`](../../../FieldLean/Analysis/TrigonometryPi.lean#L623) | `cpow_I_mul_even` | — |
| [`L646`](../../../FieldLean/Analysis/TrigonometryPi.lean#L646) | `cpow_I_mul_odd` | — |
| [`L660`](../../../FieldLean/Analysis/TrigonometryPi.lean#L660) | `ctSumC_re` | — |
| [`L666`](../../../FieldLean/Analysis/TrigonometryPi.lean#L666) | `ctSumC_im` | — |
| [`L695`](../../../FieldLean/Analysis/TrigonometryPi.lean#L695) | `cexpTerm_even_re` | — |
| [`L704`](../../../FieldLean/Analysis/TrigonometryPi.lean#L704) | `cexpTerm_even_im` | — |
| [`L708`](../../../FieldLean/Analysis/TrigonometryPi.lean#L708) | `cexpTerm_odd_re` | — |
| [`L712`](../../../FieldLean/Analysis/TrigonometryPi.lean#L712) | `cexpTerm_odd_im` | — |
| [`L721`](../../../FieldLean/Analysis/TrigonometryPi.lean#L721) | `cexpImagTaylor_split` | — |
| [`L737`](../../../FieldLean/Analysis/TrigonometryPi.lean#L737) | `mul_sincTaylor_eq_sinTaylor` | — |
| [`L746`](../../../FieldLean/Analysis/TrigonometryPi.lean#L746) | `cosTaylor_zero` | — |
| [`L759`](../../../FieldLean/Analysis/TrigonometryPi.lean#L759) | `sinTaylor_zero` | — |
| [`L762`](../../../FieldLean/Analysis/TrigonometryPi.lean#L762) | `sincTaylor_zero` | — |
| [`L775`](../../../FieldLean/Analysis/TrigonometryPi.lean#L775) | `cosTaylor_neg` | — |
| [`L781`](../../../FieldLean/Analysis/TrigonometryPi.lean#L781) | `sinTaylor_neg` | — |
| [`L788`](../../../FieldLean/Analysis/TrigonometryPi.lean#L788) | `sincTaylor_neg` | — |
| [`L795`](../../../FieldLean/Analysis/TrigonometryPi.lean#L795) | `cexpImagTaylor_conj` | — |
| [`L844`](../../../FieldLean/Analysis/TrigonometryPi.lean#L844) | `cexpTerm_norm_bound` | — |
| [`L921`](../../../FieldLean/Analysis/TrigonometryPi.lean#L921) | `sinJ_zero` | — |
| [`L924`](../../../FieldLean/Analysis/TrigonometryPi.lean#L924) | `cosJ_zero` | — |
| [`L931`](../../../FieldLean/Analysis/TrigonometryPi.lean#L931) | `sinJ_neg` | — |
| [`L937`](../../../FieldLean/Analysis/TrigonometryPi.lean#L937) | `cosJ_neg` | — |
| [`L944`](../../../FieldLean/Analysis/TrigonometryPi.lean#L944) | `pythagoras_jet2` | — |
| [`L957`](../../../FieldLean/Analysis/TrigonometryPi.lean#L957) | `cosJ_add_nil` | — |
| [`L987`](../../../FieldLean/Analysis/TrigonometryPi.lean#L987) | `sinJ_add_nil` | — |
| [`L999`](../../../FieldLean/Analysis/TrigonometryPi.lean#L999) | `cosJ_double_nil` | — |
| [`L1017`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1017) | `cos_diff_secant_jet2` | — |
| [`L1220`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1220) | `expTail_le_two_mul_term` | — |
| [`L1238`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1238) | `powF_div_factF_bound_by_inv` | — |
| [`L1256`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1256) | `expTaylor_mono` | — |
| [`L1268`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1268) | `expTaylor_bounded` | — |
| [`L1638`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1638) | `cexpImagTaylor_mul_sub_add_bound` | Main Euler / Cauchy-Product Remainder Bound: `cexpImagTaylor α N * cexpImagTaylor β N - cexpImagTaylor (α + β) N` has both `.re` and `.im` bounded by… |
| [`L1801`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1801) | `ct_arch_inv` | — |
| [`L1823`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1823) | `ct_exists_bound_nat` | — |
| [`L1845`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1845) | `ct_cexpImagTaylor_zero` | — |
| [`L1875`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1875) | `expTail_tendstoZero` | — |
| [`L1940`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1940) | `cexpImagTaylor_mul_tendstoZero` | **Euler's Formula / Exponential Homomorphism** (limit form over any Archimedean `[OrderedField F]`)… |
| [`L1954`](../../../FieldLean/Analysis/TrigonometryPi.lean#L1954) | `expTaylor_cauchy` | — |
| [`L2060`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2060) | `cosTaylor_cauchy` | — |
| [`L2091`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2091) | `sinTaylor_cauchy` | — |
| [`L2123`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2123) | `sincTaylor_cauchy` | — |
| [`L2277`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2277) | `cos_add_tendstoZero` | Helper: `cexpImagTaylor θ (2*M+1)` product rules immediately yield `cos(α + β)`, `sin(α + β)` addition & subtraction laws. |
| [`L2301`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2301) | `sin_add_tendstoZero` | — |
| [`L2326`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2326) | `cos_sub_tendstoZero` | — |
| [`L2333`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2333) | `sin_sub_tendstoZero` | — |
| [`L2341`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2341) | `pythagoras_tendstoZero` | **Pythagorean Unit-Circle Identity** derived bottom-up from Euler's formula: `sin²(θ) + cos²(θ) - 1 → 0`. |
| [`L2351`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2351) | `sin_cos_sq_le_one_plus_eps` | **Unit-Circle Bounds**: for every `θ : F` and `ε > 0`, eventually `sin²(θ) < 1 + ε` and `cos²(θ) < 1 + ε`. |
| [`L2374`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2374) | `cos_two_mul_tendstoZero` | **Double-Angle Cosine Identity** (`h_trig` derived bottom-up): `cos(2x) - (1 - 2 sin²(x)) → 0`. |
| [`L2404`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2404) | `sin_two_mul_tendstoZero` | **Double-Angle Sine Identity**: `sin(2x) - 2 sin(x) cos(x) → 0`. |
| [`L2419`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2419) | `josephson_cos_diff_secant_tendstoZero` | **Josephson Difference-to-Product Secant Identity** (`JosephsonTrigLaw.cos_diff_secant` derived bottom-up)… |
| [`L2522`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2522) | `isArchimedean_FieldLeanRat` | `FieldLeanRat` satisfies `IsArchimedeanF` unconditionally with **ZERO axioms**! |
| [`L2590`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2590) | `cosMag_step_le` | For `0 ≤ q ≤ 2` and `j ≥ 1`, consecutive `\|cosTerm q j\|` magnitudes are non-increasing: `q^{2j+2}/(2j+2)! ≤ q^{2j}/(2j)!` (since… |
| [`L2638`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2638) | `sinMag_step_le` | For `0 ≤ q ≤ 2` and ALL `j : Nat`, consecutive `\|sinTerm q j\|` magnitudes are non-increasing: `q^{2j+3}/(2j+3)! ≤ q^{2j+1}/(2j+1)!` (since… |
| [`L2682`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2682) | `ct_alt_sum_bracket` | Generic alternating-series Leibniz bound (proved cleanly by 2-step induction on `r`). |
| [`L2747`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2747) | `cosTaylor_le_even_of_ge` | Alternating cosine bracket for `0 ≤ q ≤ 2`: - odd partial sum `cosTaylor q (2k+1)` ≤ `cosTaylor q M` for all `M ≥ 2k+1` (when `k ≥ 0`) - even partial sum… |
| [`L2784`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2784) | `cosTaylor_ge_odd_of_ge` | — |
| [`L2819`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2819) | `sinTaylor_ge_odd_of_ge` | — |
| [`L2959`](../../../FieldLean/Analysis/TrigonometryPi.lean#L2959) | `cosTaylor4_neg_of_nat_cert` | Universal zero-axiom negative-sign certificate for `cosTaylor (p/q) 4 < 0` in ANY `[OrderedField F]`. |
| [`L3011`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3011) | `cosTaylor5_pos_of_nat_cert` | Universal zero-axiom positive-sign certificate for `0 < cosTaylor (p/q) 5` in ANY `[OrderedField F]`. |
| [`L3107`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3107) | `cosTaylor_three_halves_5_pos` | — |
| [`L3110`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3110) | `cosTaylor_eight_fifths_4_neg` | — |
| [`L3113`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3113) | `cosTaylor_piHalfLo_5_pos` | — |
| [`L3116`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3116) | `cosTaylor_piHalfHi_4_neg` | — |
| [`L3229`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3229) | `realCosTaylor_lip` | — |
| [`L3269`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3269) | `realSinTaylor_lip` | — |
| [`L3550`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3550) | `bisectState_hi_neg` | — |
| [`L3558`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3558) | `halfPiSeq_in_interval` | — |
| [`L3898`](../../../FieldLean/Analysis/TrigonometryPi.lean#L3898) | `shared_503_ct_telescope` | — |
| [`L4030`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4030) | `halfPiSeq_cauchy` | — |
| [`L4049`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4049) | `piSeq_cauchy` | — |
| [`L4069`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4069) | `pi_enclosure_endpoints` | Certified rational enclosure of `π/2 ∈ [157/100, 63/40]` and `π ∈ [314/100, 315/100]`: `0 < cosTaylor (157/100) 5`, `cosTaylor (63/40) 4 < 0`… |
| [`L4091`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4091) | `sin_cos_eventually_bounded_two` | Eventual `[-2, 2]` bound on `sinTaylor q` and `cosTaylor q` for any `q : FieldLeanRat`. |
| [`L4135`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4135) | `cos_pi_tendsto_neg_one` | **Bottom-Up Derivation of `cos(π) → -1`** (`h_cos_pi` derived from `sin(π/2) → 1` & double-angle!). |
| [`L4198`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4198) | `sin_pi_tendsto_zero` | **Bottom-Up Derivation of `sin(π) → 0`** from `cos(π/2) → 0` and `sin(2x) - 2 sin(x) cos(x) → 0`. |
| [`L4210`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4210) | `sin_shift_pi_tendsto_zero` | **Bottom-Up Derivation of Half-Period Sine Inversion `sin(φ + π) + sin(φ) → 0`** (`h_sin_shift`!). |
| [`L4239`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4239) | `cos_shift_pi_tendsto_zero` | **Bottom-Up Derivation of Half-Period Cosine Inversion `cos(φ + π) + cos(φ) → 0`**. |
| [`L4269`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4269) | `cos_add_two_pi_tendsto_zero` | **Bottom-Up Derivation of `2π`-Periodicity of Cosine**: `cos(φ + 2π) - cos(φ) → 0`. |
| [`L4291`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4291) | `sin_add_two_pi_tendsto_zero` | **Bottom-Up Derivation of `2π`-Periodicity of Sine**: `sin(φ + 2π) - sin(φ) → 0`. |
| [`L4365`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4365) | `realPi_eq_two_mul_realHalfPi` | Exact identity `realPi ≈ᵣ 2 * realHalfPi`. |
| [`L4889`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4889) | `realSin_zero` | — |
| [`L4894`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4894) | `realCos_zero` | — |
| [`L4899`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4899) | `realSincHalfDiff_diag` | — |
| [`L4944`](../../../FieldLean/Analysis/TrigonometryPi.lean#L4944) | `real_pythagoras` | **Continuum Pythagorean Unit-Circle Identity**: `sin²(φ) + cos²(φ) ≈ᵣ 1`. |
| [`L5070`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5070) | `real_josephson_cos_diff_secant` | **Continuum Josephson Difference-to-Product Secant Identity** over `CauchyReal`. |
| [`L5259`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5259) | `realCos_congr` | **Setoid Congruence of `realCos`**: `x ≈ᵣ y → realCos x ≈ᵣ realCos y`. |
| [`L5304`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5304) | `realSin_congr` | **Setoid Congruence of `realSin`**: `x ≈ᵣ y → realSin x ≈ᵣ realSin y`. |
| [`L5349`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5349) | `realSinc_congr` | **Setoid Congruence of `realSinc`**: `x ≈ᵣ y → realSinc x ≈ᵣ realSinc y`. |
| [`L5395`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5395) | `realSincHalfDiff_congr` | **Setoid Congruence of `realSincHalfDiff`**: `φ₀ ≈ᵣ φ₀' → φ₁ ≈ᵣ φ₁' → realSincHalfDiff φ₀ φ₁ ≈ᵣ realSincHalfDiff φ₀' φ₁'`. |
| [`L5437`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5437) | `realCos_pi_neg_one` | **`cos(π) ≈ᵣ -1`** over `CauchyReal`, proved bottom-up from certified bisection `realPi` and `realCos`. |
| [`L5509`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5509) | `realSin_pi_zero` | **`sin(π) ≈ᵣ 0`** over `CauchyReal`, proved bottom-up from certified bisection `realPi` and `realSin`. |
| [`L5570`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5570) | `shared_233_ct_add_left_comm` | — |
| [`L5577`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5577) | `_root_.AxiomaticCircuits.m178_rat_inv_le_inv` | — |
| [`L5588`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5588) | `shared_546_ct_mul_self_nonneg` | — |
| [`L5642`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5642) | `realCos_taylor_approx` | Public `cosTaylor` polynomial approximation theorem for `realCos`. |
| [`L5648`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5648) | `realSin_taylor_approx` | Public `sinTaylor` polynomial approximation theorem for `realSin`. |
| [`L5654`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5654) | `realSinc_taylor_approx` | Public `sincTaylor` polynomial approximation theorem for `realSinc`. |
| [`L5802`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5802) | `cosTaylor_quad_rem_le` | Alternating Leibniz quadratic remainder for `cosTaylor` on `[-1, 1]`. |
| [`L5830`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5830) | `sinTaylor_quad_rem_le` | Alternating Leibniz quadratic remainder for `sinTaylor` on `[-1, 1]`. |
| [`L5862`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5862) | `realSin_quad_rem_of_unit_abs_seq` | Pointwise unit-clamped quadratic remainder for `realSin`: `\|realSin h - h\| ≤ᵣ (1/2) * h²`. |
| [`L5897`](../../../FieldLean/Analysis/TrigonometryPi.lean#L5897) | `realCos_quad_rem_of_unit_abs_seq` | Pointwise unit-clamped quadratic remainder for `realCos`: `\|realCos h - 1\| ≤ᵣ (1/2) * h²`. |
| [`L6060`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6060) | `realCos_add` | Constructive cosine angle-addition theorem on `CauchyReal`, lifted from `cos_add_tendstoZero` (`L2673`). |
| [`L6135`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6135) | `realSin_add` | Constructive sine angle-addition theorem on `CauchyReal`, lifted from `sin_add_tendstoZero` (`L2697`). |
| [`L6233`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6233) | `cosDoubleAngle_sub_eq` | Exact polynomial factorization of the cosine double-angle error: `cosDoubleAngle c₁ - cosDoubleAngle c₂ = 2 * (c₁ - c₂) * (c₁ + c₂)`. |
| [`L6248`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6248) | `sinDoubleAngle_sub_eq` | Exact polynomial factorization of the sine double-angle error: `sinDoubleAngle s₁ c₁ - sinDoubleAngle s₂ c₂ = 2 * ((s₁ - s₂) * c₁ + s₂ * (c₁ - c₂))`. |
| [`L6260`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6260) | `pythagorean_preserved_by_doubleAngle` | Pythagorean identity is preserved identically by double-angle steps: if `c² + s² = 1`, then `(cosDoubleAngle c)² + (sinDoubleAngle s c)² = 1`. |
| [`L6319`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6319) | `cosDoubleAngle_abs_err` | Concrete double-angle error bound for cosine on `FieldLeanRat`: if `\|c₁\| ≤ M`, `\|c₂\| ≤ M`, and `\|c₁ - c₂\| ≤ ε`, then… |
| [`L6345`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6345) | `sinDoubleAngle_abs_err` | Concrete double-angle error bound for sine on `FieldLeanRat`: if `\|c₁\| ≤ M`, `\|s₂\| ≤ M`, `\|s₁ - s₂\| ≤ ε`, and `\|c₁ - c₂\| ≤ ε`, then… |
| [`L6396`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6396) | `ratCosFast_zero` | — |
| [`L6404`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6404) | `ratSinFast_zero` | — |
| [`L6415`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6415) | `realCos_neg` | Even parity of continuum `realCos` from power-series parity `cosTaylor_neg`. |
| [`L6436`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6436) | `realSin_neg` | Odd parity of continuum `realSin` from power-series parity `sinTaylor_neg`. |
| [`L6465`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6465) | `realCos_halfPi_zero` | **`cos(π/2) ≈ᵣ 0`** proved bottom-up from certified bisection `realHalfPi` and `realCos`. |
| [`L6703`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6703) | `realMul_pos_cancel_left` | Constructive left cancellation of a strictly positive `CauchyReal` factor: `RealPos a → realMul a b ≈ᵣ realZero → b ≈ᵣ realZero`. |
| [`L6720`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6720) | `realSq_eq_zero_imp` | Constructive zero-square radical law on `CauchyReal`: `realMul u u ≈ᵣ realZero → u ≈ᵣ realZero` (`0` axioms). |
| [`L6745`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6745) | `realSin_halfPi_one` | **`sin(π/2) ≈ᵣ 1`** proved bottom-up from `real_pythagoras`, `realCos_halfPi_zero`, and `realSin_halfPi_pos`. |
| [`L6790`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6790) | `realMul_neg_right` | — |
| [`L6796`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6796) | `realNeg_add` | — |
| [`L6802`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6802) | `realNeg_zero` | — |
| [`L6807`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6807) | `shared_641_ce_realMul_rearr4` | — |
| [`L6818`](../../../FieldLean/Analysis/TrigonometryPi.lean#L6818) | `realMul_neg_left` | — |
