# `FieldLean.Analysis.CauchyReal`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/CauchyReal.lean`](../../../FieldLean/Analysis/CauchyReal.lean)
- **Verified Metrics:** `2,712` lines · `92` public theorems · `56` private theorems · `55` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Wave 2 — Slice 02: Bottom-Up Bishop–Bridges Constructive Real Numbers (`Init`-only Lean 4.15.0, 100% zero-axiom: no `propext`, no `Quot.sound`, no `Classical.choice`, no `funext`, no `sorryAx`). Equality on `CauchyReal` is an explicit Setoid equivalence relation `RealEquiv`.

## Public Zero-Axiom Theorems (`92`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L29`](../../../FieldLean/Analysis/CauchyReal.lean#L29) | `le_natMax_left` | — |
| [`L35`](../../../FieldLean/Analysis/CauchyReal.lean#L35) | `le_natMax_right` | — |
| [`L43`](../../../FieldLean/Analysis/CauchyReal.lean#L43) | `le_natMax3_1` | — |
| [`L46`](../../../FieldLean/Analysis/CauchyReal.lean#L46) | `le_natMax3_2` | — |
| [`L49`](../../../FieldLean/Analysis/CauchyReal.lean#L49) | `le_natMax3_3` | — |
| [`L54`](../../../FieldLean/Analysis/CauchyReal.lean#L54) | `le_natMax4_1` | — |
| [`L57`](../../../FieldLean/Analysis/CauchyReal.lean#L57) | `le_natMax4_2` | — |
| [`L60`](../../../FieldLean/Analysis/CauchyReal.lean#L60) | `le_natMax4_3` | — |
| [`L63`](../../../FieldLean/Analysis/CauchyReal.lean#L63) | `le_natMax4_4` | — |
| [`L498`](../../../FieldLean/Analysis/CauchyReal.lean#L498) | `ratAbs_of_neg` | — |
| [`L504`](../../../FieldLean/Analysis/CauchyReal.lean#L504) | `ratAbs_of_nonneg` | — |
| [`L510`](../../../FieldLean/Analysis/CauchyReal.lean#L510) | `ratAbs_nonneg` | — |
| [`L516`](../../../FieldLean/Analysis/CauchyReal.lean#L516) | `ratAbs_neg` | — |
| [`L530`](../../../FieldLean/Analysis/CauchyReal.lean#L530) | `ratAbs_zero` | — |
| [`L533`](../../../FieldLean/Analysis/CauchyReal.lean#L533) | `ratAbs_eq_zero_iff` | — |
| [`L542`](../../../FieldLean/Analysis/CauchyReal.lean#L542) | `le_ratAbs_self` | — |
| [`L548`](../../../FieldLean/Analysis/CauchyReal.lean#L548) | `neg_ratAbs_le` | — |
| [`L555`](../../../FieldLean/Analysis/CauchyReal.lean#L555) | `ratAbs_le_iff` | — |
| [`L570`](../../../FieldLean/Analysis/CauchyReal.lean#L570) | `ratAbs_add_le` | — |
| [`L578`](../../../FieldLean/Analysis/CauchyReal.lean#L578) | `ratAbs_sub_comm` | — |
| [`L582`](../../../FieldLean/Analysis/CauchyReal.lean#L582) | `ratAbs_sub_le` | — |
| [`L587`](../../../FieldLean/Analysis/CauchyReal.lean#L587) | `ratAbs_sub_ratAbs_le` | — |
| [`L613`](../../../FieldLean/Analysis/CauchyReal.lean#L613) | `ratAbs_mul` | — |
| [`L654`](../../../FieldLean/Analysis/CauchyReal.lean#L654) | `ratAbs_inv` | — |
| [`L671`](../../../FieldLean/Analysis/CauchyReal.lean#L671) | `le_ratMax_left` | — |
| [`L677`](../../../FieldLean/Analysis/CauchyReal.lean#L677) | `le_ratMax_right` | — |
| [`L689`](../../../FieldLean/Analysis/CauchyReal.lean#L689) | `ratMax_le_iff` | — |
| [`L700`](../../../FieldLean/Analysis/CauchyReal.lean#L700) | `ratMax_zero_sub_le` | — |
| [`L751`](../../../FieldLean/Analysis/CauchyReal.lean#L751) | `ratNatCast_zero` | — |
| [`L752`](../../../FieldLean/Analysis/CauchyReal.lean#L752) | `ratNatCast_one` | — |
| [`L754`](../../../FieldLean/Analysis/CauchyReal.lean#L754) | `ratNatCast_succ` | — |
| [`L756`](../../../FieldLean/Analysis/CauchyReal.lean#L756) | `ratNatCast_add` | — |
| [`L762`](../../../FieldLean/Analysis/CauchyReal.lean#L762) | `ratNatCast_mul` | — |
| [`L768`](../../../FieldLean/Analysis/CauchyReal.lean#L768) | `ratNatCast_nonneg` | — |
| [`L775`](../../../FieldLean/Analysis/CauchyReal.lean#L775) | `ratNatCast_pos` | — |
| [`L779`](../../../FieldLean/Analysis/CauchyReal.lean#L779) | `ratNatCast_ne_zero` | — |
| [`L782`](../../../FieldLean/Analysis/CauchyReal.lean#L782) | `ratNatCast_le_mono` | — |
| [`L885`](../../../FieldLean/Analysis/CauchyReal.lean#L885) | `invSucc_eq_inv` | — |
| [`L889`](../../../FieldLean/Analysis/CauchyReal.lean#L889) | `invSucc_pos` | — |
| [`L893`](../../../FieldLean/Analysis/CauchyReal.lean#L893) | `invSucc_nonneg` | — |
| [`L896`](../../../FieldLean/Analysis/CauchyReal.lean#L896) | `invSucc_le_invSucc` | — |
| [`L900`](../../../FieldLean/Analysis/CauchyReal.lean#L900) | `invSucc_mul_eq` | — |
| [`L908`](../../../FieldLean/Analysis/CauchyReal.lean#L908) | `invSucc_add_invSucc_eq` | — |
| [`L914`](../../../FieldLean/Analysis/CauchyReal.lean#L914) | `invSucc_add3_eq` | — |
| [`L924`](../../../FieldLean/Analysis/CauchyReal.lean#L924) | `invSucc_add4_eq` | — |
| [`L936`](../../../FieldLean/Analysis/CauchyReal.lean#L936) | `invSucc_mul_invSucc` | — |
| [`L959`](../../../FieldLean/Analysis/CauchyReal.lean#L959) | `cauchy_tail` | — |
| [`L967`](../../../FieldLean/Analysis/CauchyReal.lean#L967) | `realBound_pos` | — |
| [`L970`](../../../FieldLean/Analysis/CauchyReal.lean#L970) | `realBound_spec` | — |
| [`L995`](../../../FieldLean/Analysis/CauchyReal.lean#L995) | `realEquiv_refl` | — |
| [`L1000`](../../../FieldLean/Analysis/CauchyReal.lean#L1000) | `realEquiv_symm` | — |
| [`L1006`](../../../FieldLean/Analysis/CauchyReal.lean#L1006) | `realEquiv_trans` | — |
| [`L1027`](../../../FieldLean/Analysis/CauchyReal.lean#L1027) | `realOfRat_equiv_iff` | — |
| [`L1144`](../../../FieldLean/Analysis/CauchyReal.lean#L1144) | `realAdd_congr` | — |
| [`L1158`](../../../FieldLean/Analysis/CauchyReal.lean#L1158) | `realNeg_congr` | — |
| [`L1168`](../../../FieldLean/Analysis/CauchyReal.lean#L1168) | `realSub_congr` | — |
| [`L1172`](../../../FieldLean/Analysis/CauchyReal.lean#L1172) | `realMul_congr` | — |
| [`L1212`](../../../FieldLean/Analysis/CauchyReal.lean#L1212) | `realAdd_assoc` | — |
| [`L1219`](../../../FieldLean/Analysis/CauchyReal.lean#L1219) | `realAdd_comm` | — |
| [`L1225`](../../../FieldLean/Analysis/CauchyReal.lean#L1225) | `realZero_add` | — |
| [`L1231`](../../../FieldLean/Analysis/CauchyReal.lean#L1231) | `realAdd_zero` | — |
| [`L1234`](../../../FieldLean/Analysis/CauchyReal.lean#L1234) | `realNeg_add_cancel` | — |
| [`L1240`](../../../FieldLean/Analysis/CauchyReal.lean#L1240) | `realAdd_neg_cancel` | — |
| [`L1243`](../../../FieldLean/Analysis/CauchyReal.lean#L1243) | `realMul_assoc` | — |
| [`L1250`](../../../FieldLean/Analysis/CauchyReal.lean#L1250) | `realMul_comm` | — |
| [`L1256`](../../../FieldLean/Analysis/CauchyReal.lean#L1256) | `realOne_mul` | — |
| [`L1262`](../../../FieldLean/Analysis/CauchyReal.lean#L1262) | `realMul_one` | — |
| [`L1265`](../../../FieldLean/Analysis/CauchyReal.lean#L1265) | `realLeft_distrib` | — |
| [`L1273`](../../../FieldLean/Analysis/CauchyReal.lean#L1273) | `realRight_distrib` | — |
| [`L1301`](../../../FieldLean/Analysis/CauchyReal.lean#L1301) | `realLe_refl` | — |
| [`L1307`](../../../FieldLean/Analysis/CauchyReal.lean#L1307) | `realLe_trans` | — |
| [`L1320`](../../../FieldLean/Analysis/CauchyReal.lean#L1320) | `realLe_antisymm` | — |
| [`L1348`](../../../FieldLean/Analysis/CauchyReal.lean#L1348) | `realLe_of_equiv` | — |
| [`L1356`](../../../FieldLean/Analysis/CauchyReal.lean#L1356) | `realLe_congr` | — |
| [`L1364`](../../../FieldLean/Analysis/CauchyReal.lean#L1364) | `realLe_bound_congr` | Representation-extensional upper-bound comparison: if `x ≈ᵣ y`, any rational upper bound on `x` is also an upper bound on `y`, independent of representation… |
| [`L1368`](../../../FieldLean/Analysis/CauchyReal.lean#L1368) | `realOfRat_le_iff` | — |
| [`L1421`](../../../FieldLean/Analysis/CauchyReal.lean#L1421) | `realLt_irrefl` | — |
| [`L1446`](../../../FieldLean/Analysis/CauchyReal.lean#L1446) | `realAdd_le_add` | — |
| [`L1468`](../../../FieldLean/Analysis/CauchyReal.lean#L1468) | `realSq_nonneg` | — |
| [`L1544`](../../../FieldLean/Analysis/CauchyReal.lean#L1544) | `realMul_invPos_cancel` | — |
| [`L1557`](../../../FieldLean/Analysis/CauchyReal.lean#L1557) | `realMul_inv_cancel` | — |
| [`L1632`](../../../FieldLean/Analysis/CauchyReal.lean#L1632) | `realLim_tendsto` | — |
| [`L2073`](../../../FieldLean/Analysis/CauchyReal.lean#L2073) | `realSqrt_nonneg` | — |
| [`L2084`](../../../FieldLean/Analysis/CauchyReal.lean#L2084) | `realSqrt_mul_self` | — |
| [`L2141`](../../../FieldLean/Analysis/CauchyReal.lean#L2141) | `realPyth_sq` | Constructive Pythagorean theorem on `CauchyReal` (bottom-up `h_pyth` with zero postulation!). |
| [`L2199`](../../../FieldLean/Analysis/CauchyReal.lean#L2199) | `nat_lt_two_pow_bitLen` | — |
| [`L2202`](../../../FieldLean/Analysis/CauchyReal.lean#L2202) | `nat_le_two_pow_bitLen` | — |
| [`L2386`](../../../FieldLean/Analysis/CauchyReal.lean#L2386) | `realSqrtFast_nonneg` | — |
| [`L2397`](../../../FieldLean/Analysis/CauchyReal.lean#L2397) | `realSqrtFast_mul_self` | — |
| [`L2454`](../../../FieldLean/Analysis/CauchyReal.lean#L2454) | `realSqrtFast_equiv_realSqrt` | Constructive equivalence `realSqrtFast x hx ≈ᵣ realSqrt x hx` via `cr_sq_diff_le`. |
| [`L2548`](../../../FieldLean/Analysis/CauchyReal.lean#L2548) | `realPos_congr` | Constructive positivity respects `RealEquiv` (returning `Nonempty (RealPos b)` to avoid eliminating `∃` from `Prop` into `Type` without `Classical.choice`). |
| [`L2576`](../../../FieldLean/Analysis/CauchyReal.lean#L2576) | `realLt_congr` | Constructive strict order `RealLt` respects `RealEquiv`. |
