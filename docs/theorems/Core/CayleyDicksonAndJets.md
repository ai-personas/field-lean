# `FieldLean.Core.Functors.CayleyDicksonAndJets`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Functors/CayleyDicksonAndJets.lean`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean)
- **Verified Metrics:** `1,498` lines · `28` public theorems · `14` private theorems · `131` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript (Core)](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex) · [Conference Manuscript (WeilJets)](../../../papers/latex/weiljets_second_order_jet_autodiff_and_topological_sensitivity.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Functors.CayleyDicksonAndJets — Cayley–Dickson Tower (`ℂ, ℍ, 𝕆`) & Order-`k` Weil Jets `J^k(R)` Universal hypercomplex and infinitesimal system-generating functors (`0` axioms, `0` `simp`, `0` `funext`): 1. **Universal Complex Numbers (`UComplex R`, $R[i]/(i^2 + 1)$)**: - `USetoidCommRing` and `UStarAlgebra` over ANY `USetoidCommRing R`…

## Public Zero-Axiom Theorems (`28`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L50`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L50) | `uComplexNormSq_congr` | — |
| [`L148`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L148) | `uComplex_mul_conj_and_brahmagupta` | Brahmagupta–Fibonacci 2-Square Identity & Conjugate Product over ANY `USetoidCommRing R`. |
| [`L255`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L255) | `UQuat.ext` | — |
| [`L500`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L500) | `uQuat_mul_conj_and_euler_four_square` | **Euler's 4-Square Identity & Quaternion Conjugate Product** over ANY `USetoidCommRing R`! |
| [`L562`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L562) | `uQuat_mul_inv_cancel` | — |
| [`L602`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L602) | `UOct.ext` | — |
| [`L672`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L672) | `uOct_left_and_right_alternativity` | **Octonion Left & Right Alternativity and Conjugate Anti-Involution** over ANY `USetoidCommRing R`, proved universally via Rule-1 `uCommRingNorm_decide`! |
| [`L708`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L708) | `uOct_degen_graves_eight_square` | **Degen–Graves 8-Square Identity (`uOct_degen_graves_eight_square`)**: For ANY `USetoidCommRing R` and `x, y : UOct S.Carrier`, `N(x * y) ≈ N(x) * N(y)` and… |
| [`L750`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L750) | `uSeriesMul_congr_upto` | — |
| [`L1012`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1012) | `shared_897_uNat_le_add_right_aux` | — |
| [`L1029`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1029) | `uSeries_mul_inv_cancel` | — |
| [`L1119`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1119) | `UJet2.ext` | — |
| [`L1225`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1225) | `uDualExt` | — |
| [`L1339`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1339) | `uScatter2PortExt` | — |
| [`L1382`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1382) | `shared_108_u8_lt` | — |
| [`L1388`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1388) | `shared_155_ct_nat_pow_add` | — |
| [`L1395`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1395) | `shared_289_beq_false` | Helper: `nat_beq_false` when `a ≠ b`. |
| [`L1400`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1400) | `shared_482_ct_nat_le_of_add_le_add_left` | — |
| [`L1407`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1407) | `shared_567_p185e_nat_lt_trans` | — |
| [`L1413`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1413) | `_root_.AxiomaticCircuits.m192s17_nat_mul_pos` | — |
| [`L1423`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1423) | `shared_587_p189b_nat_mul_zero` | — |
| [`L1425`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1425) | `shared_808_nat_sub_sub` | — |
| [`L1431`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1431) | `shared_839_za_int_neg_mul_neg` | — |
| [`L1450`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1450) | `shared_921_cr_nat_le_of_sub_eq_zero` | — |
| [`L1460`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1460) | `shared_932_cr_two_pow_le_two_pow` | — |
| [`L1468`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1468) | `shared_935_p185e_le_add_right` | — |
| [`L1472`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1472) | `shared_963_hs_list_length_append` | — |
| [`L1487`](../../../FieldLean/Core/Functors/CayleyDicksonAndJets.lean#L1487) | `shared_976_spec14_add_sub_cancel_left_za` | **General Euler-Characteristic Planar Non-Embedding Lemma**: For any connected finite planar graph with `V` vertices, `E` edges, `F` faces satisfying Euler's… |
