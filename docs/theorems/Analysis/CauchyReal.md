# `FieldLean.Analysis.CauchyReal`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/CauchyReal.lean`](../../../FieldLean/Analysis/CauchyReal.lean)
- **Verified Metrics:** `2,732` lines · `102` public theorems · `46` private theorems · `56` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Wave 2 — Slice 02: Bottom-Up Bishop–Bridges Constructive Real Numbers (`Init`-only Lean 4.15.0, 100% zero-axiom: no `propext`, no `Quot.sound`, no `Classical.choice`, no `funext`, no `sorryAx`). Equality on `CauchyReal` is an explicit Setoid equivalence relation `RealEquiv`.

## Public Zero-Axiom Theorems (`102`)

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
| [`L112`](../../../FieldLean/Analysis/CauchyReal.lean#L112) | `shared_110_cr_nat_eq_one_of_dvd_one` | — |
| [`L462`](../../../FieldLean/Analysis/CauchyReal.lean#L462) | `ratAbs_of_neg` | — |
| [`L468`](../../../FieldLean/Analysis/CauchyReal.lean#L468) | `ratAbs_of_nonneg` | — |
| [`L474`](../../../FieldLean/Analysis/CauchyReal.lean#L474) | `ratAbs_nonneg` | — |
| [`L480`](../../../FieldLean/Analysis/CauchyReal.lean#L480) | `ratAbs_neg` | — |
| [`L494`](../../../FieldLean/Analysis/CauchyReal.lean#L494) | `ratAbs_zero` | — |
| [`L497`](../../../FieldLean/Analysis/CauchyReal.lean#L497) | `ratAbs_eq_zero_iff` | — |
| [`L506`](../../../FieldLean/Analysis/CauchyReal.lean#L506) | `le_ratAbs_self` | — |
| [`L512`](../../../FieldLean/Analysis/CauchyReal.lean#L512) | `neg_ratAbs_le` | — |
| [`L519`](../../../FieldLean/Analysis/CauchyReal.lean#L519) | `ratAbs_le_iff` | — |
| [`L534`](../../../FieldLean/Analysis/CauchyReal.lean#L534) | `ratAbs_add_le` | — |
| [`L542`](../../../FieldLean/Analysis/CauchyReal.lean#L542) | `ratAbs_sub_comm` | — |
| [`L546`](../../../FieldLean/Analysis/CauchyReal.lean#L546) | `ratAbs_sub_le` | — |
| [`L551`](../../../FieldLean/Analysis/CauchyReal.lean#L551) | `ratAbs_sub_ratAbs_le` | — |
| [`L577`](../../../FieldLean/Analysis/CauchyReal.lean#L577) | `ratAbs_mul` | — |
| [`L618`](../../../FieldLean/Analysis/CauchyReal.lean#L618) | `ratAbs_inv` | — |
| [`L635`](../../../FieldLean/Analysis/CauchyReal.lean#L635) | `le_ratMax_left` | — |
| [`L641`](../../../FieldLean/Analysis/CauchyReal.lean#L641) | `le_ratMax_right` | — |
| [`L653`](../../../FieldLean/Analysis/CauchyReal.lean#L653) | `ratMax_le_iff` | — |
| [`L664`](../../../FieldLean/Analysis/CauchyReal.lean#L664) | `ratMax_zero_sub_le` | — |
| [`L715`](../../../FieldLean/Analysis/CauchyReal.lean#L715) | `ratNatCast_zero` | — |
| [`L716`](../../../FieldLean/Analysis/CauchyReal.lean#L716) | `ratNatCast_one` | — |
| [`L718`](../../../FieldLean/Analysis/CauchyReal.lean#L718) | `ratNatCast_succ` | — |
| [`L720`](../../../FieldLean/Analysis/CauchyReal.lean#L720) | `ratNatCast_add` | — |
| [`L726`](../../../FieldLean/Analysis/CauchyReal.lean#L726) | `ratNatCast_mul` | — |
| [`L732`](../../../FieldLean/Analysis/CauchyReal.lean#L732) | `ratNatCast_nonneg` | — |
| [`L739`](../../../FieldLean/Analysis/CauchyReal.lean#L739) | `ratNatCast_pos` | — |
| [`L743`](../../../FieldLean/Analysis/CauchyReal.lean#L743) | `ratNatCast_ne_zero` | — |
| [`L746`](../../../FieldLean/Analysis/CauchyReal.lean#L746) | `ratNatCast_le_mono` | — |
| [`L755`](../../../FieldLean/Analysis/CauchyReal.lean#L755) | `shared_656_fl_nat_gcd_one_right` | — |
| [`L843`](../../../FieldLean/Analysis/CauchyReal.lean#L843) | `invSucc_eq_inv` | — |
| [`L847`](../../../FieldLean/Analysis/CauchyReal.lean#L847) | `invSucc_pos` | — |
| [`L851`](../../../FieldLean/Analysis/CauchyReal.lean#L851) | `invSucc_nonneg` | — |
| [`L854`](../../../FieldLean/Analysis/CauchyReal.lean#L854) | `invSucc_le_invSucc` | — |
| [`L858`](../../../FieldLean/Analysis/CauchyReal.lean#L858) | `invSucc_mul_eq` | — |
| [`L866`](../../../FieldLean/Analysis/CauchyReal.lean#L866) | `invSucc_add_invSucc_eq` | — |
| [`L872`](../../../FieldLean/Analysis/CauchyReal.lean#L872) | `invSucc_add3_eq` | — |
| [`L882`](../../../FieldLean/Analysis/CauchyReal.lean#L882) | `invSucc_add4_eq` | — |
| [`L894`](../../../FieldLean/Analysis/CauchyReal.lean#L894) | `invSucc_mul_invSucc` | — |
| [`L917`](../../../FieldLean/Analysis/CauchyReal.lean#L917) | `cauchy_tail` | — |
| [`L925`](../../../FieldLean/Analysis/CauchyReal.lean#L925) | `realBound_pos` | — |
| [`L928`](../../../FieldLean/Analysis/CauchyReal.lean#L928) | `realBound_spec` | — |
| [`L953`](../../../FieldLean/Analysis/CauchyReal.lean#L953) | `realEquiv_refl` | — |
| [`L958`](../../../FieldLean/Analysis/CauchyReal.lean#L958) | `realEquiv_symm` | — |
| [`L964`](../../../FieldLean/Analysis/CauchyReal.lean#L964) | `realEquiv_trans` | — |
| [`L985`](../../../FieldLean/Analysis/CauchyReal.lean#L985) | `realOfRat_equiv_iff` | — |
| [`L1102`](../../../FieldLean/Analysis/CauchyReal.lean#L1102) | `realAdd_congr` | — |
| [`L1116`](../../../FieldLean/Analysis/CauchyReal.lean#L1116) | `realNeg_congr` | — |
| [`L1126`](../../../FieldLean/Analysis/CauchyReal.lean#L1126) | `realSub_congr` | — |
| [`L1130`](../../../FieldLean/Analysis/CauchyReal.lean#L1130) | `realMul_congr` | — |
| [`L1170`](../../../FieldLean/Analysis/CauchyReal.lean#L1170) | `realAdd_assoc` | — |
| [`L1177`](../../../FieldLean/Analysis/CauchyReal.lean#L1177) | `realAdd_comm` | — |
| [`L1183`](../../../FieldLean/Analysis/CauchyReal.lean#L1183) | `realZero_add` | — |
| [`L1189`](../../../FieldLean/Analysis/CauchyReal.lean#L1189) | `realAdd_zero` | — |
| [`L1192`](../../../FieldLean/Analysis/CauchyReal.lean#L1192) | `realNeg_add_cancel` | — |
| [`L1198`](../../../FieldLean/Analysis/CauchyReal.lean#L1198) | `realAdd_neg_cancel` | — |
| [`L1201`](../../../FieldLean/Analysis/CauchyReal.lean#L1201) | `realMul_assoc` | — |
| [`L1208`](../../../FieldLean/Analysis/CauchyReal.lean#L1208) | `realMul_comm` | — |
| [`L1214`](../../../FieldLean/Analysis/CauchyReal.lean#L1214) | `realOne_mul` | — |
| [`L1220`](../../../FieldLean/Analysis/CauchyReal.lean#L1220) | `realMul_one` | — |
| [`L1223`](../../../FieldLean/Analysis/CauchyReal.lean#L1223) | `realLeft_distrib` | — |
| [`L1231`](../../../FieldLean/Analysis/CauchyReal.lean#L1231) | `realRight_distrib` | — |
| [`L1259`](../../../FieldLean/Analysis/CauchyReal.lean#L1259) | `realLe_refl` | — |
| [`L1265`](../../../FieldLean/Analysis/CauchyReal.lean#L1265) | `realLe_trans` | — |
| [`L1278`](../../../FieldLean/Analysis/CauchyReal.lean#L1278) | `realLe_antisymm` | — |
| [`L1306`](../../../FieldLean/Analysis/CauchyReal.lean#L1306) | `realLe_of_equiv` | — |
| [`L1314`](../../../FieldLean/Analysis/CauchyReal.lean#L1314) | `realLe_congr` | — |
| [`L1322`](../../../FieldLean/Analysis/CauchyReal.lean#L1322) | `realLe_bound_congr` | Representation-extensional upper-bound comparison: if `x ≈ᵣ y`, any rational upper bound on `x` is also an upper bound on `y`, independent of representation… |
| [`L1326`](../../../FieldLean/Analysis/CauchyReal.lean#L1326) | `realOfRat_le_iff` | — |
| [`L1379`](../../../FieldLean/Analysis/CauchyReal.lean#L1379) | `realLt_irrefl` | — |
| [`L1404`](../../../FieldLean/Analysis/CauchyReal.lean#L1404) | `realAdd_le_add` | — |
| [`L1426`](../../../FieldLean/Analysis/CauchyReal.lean#L1426) | `realSq_nonneg` | — |
| [`L1502`](../../../FieldLean/Analysis/CauchyReal.lean#L1502) | `realMul_invPos_cancel` | — |
| [`L1515`](../../../FieldLean/Analysis/CauchyReal.lean#L1515) | `realMul_inv_cancel` | — |
| [`L1590`](../../../FieldLean/Analysis/CauchyReal.lean#L1590) | `realLim_tendsto` | — |
| [`L2031`](../../../FieldLean/Analysis/CauchyReal.lean#L2031) | `realSqrt_nonneg` | — |
| [`L2042`](../../../FieldLean/Analysis/CauchyReal.lean#L2042) | `realSqrt_mul_self` | — |
| [`L2099`](../../../FieldLean/Analysis/CauchyReal.lean#L2099) | `realPyth_sq` | Constructive Pythagorean theorem on `CauchyReal` (bottom-up `h_pyth` with zero postulation!). |
| [`L2157`](../../../FieldLean/Analysis/CauchyReal.lean#L2157) | `nat_lt_two_pow_bitLen` | — |
| [`L2160`](../../../FieldLean/Analysis/CauchyReal.lean#L2160) | `nat_le_two_pow_bitLen` | — |
| [`L2333`](../../../FieldLean/Analysis/CauchyReal.lean#L2333) | `realSqrtFast_nonneg` | — |
| [`L2344`](../../../FieldLean/Analysis/CauchyReal.lean#L2344) | `realSqrtFast_mul_self` | — |
| [`L2401`](../../../FieldLean/Analysis/CauchyReal.lean#L2401) | `realSqrtFast_equiv_realSqrt` | Constructive equivalence `realSqrtFast x hx ≈ᵣ realSqrt x hx` via `cr_sq_diff_le`. |
| [`L2495`](../../../FieldLean/Analysis/CauchyReal.lean#L2495) | `realPos_congr` | Constructive positivity respects `RealEquiv` (returning `Nonempty (RealPos b)` to avoid eliminating `∃` from `Prop` into `Type` without `Classical.choice`). |
| [`L2523`](../../../FieldLean/Analysis/CauchyReal.lean#L2523) | `realLt_congr` | Constructive strict order `RealLt` respects `RealEquiv`. |
| [`L2663`](../../../FieldLean/Analysis/CauchyReal.lean#L2663) | `shared_78_ct_nat_mul_left_comm` | — |
| [`L2666`](../../../FieldLean/Analysis/CauchyReal.lean#L2666) | `shared_311_cae_add_right_comm` | — |
| [`L2669`](../../../FieldLean/Analysis/CauchyReal.lean#L2669) | `shared_367_ct_invSucc_double_eq` | — |
| [`L2683`](../../../FieldLean/Analysis/CauchyReal.lean#L2683) | `shared_677_cae_invSucc_6_le_8` | Helper: `invSucc (8*k + 7) + ...` (6 copies) ≤ `invSucc k`. |
| [`L2710`](../../../FieldLean/Analysis/CauchyReal.lean#L2710) | `shared_868_cae_add_sub_cancel_left` | — |
| [`L2713`](../../../FieldLean/Analysis/CauchyReal.lean#L2713) | `shared_966_ct_neg_add_rev` | — |
| [`L2722`](../../../FieldLean/Analysis/CauchyReal.lean#L2722) | `z_nat_succ_ne_zero` | — |
| [`L2725`](../../../FieldLean/Analysis/CauchyReal.lean#L2725) | `m178_rat_inv_one` | — |
