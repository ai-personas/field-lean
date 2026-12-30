# `FieldLean.Automation.URingAutoTests`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Automation/URingAutoTests.lean`](../../../FieldLean/Automation/URingAutoTests.lean)
- **Verified Metrics:** `256` lines · `15` public theorems · `0` private theorems · `2` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Automation.URingAutoTests — Verification & Zero-Axiom Audit of `u_ring_auto` & `u_ring_rw` Certifies both top-level reflective ring normalization (`by u_ring_auto`) and deep zero-axiom Setoid subterm rewriting inside compound `Prop` and `Type v` goals (`by u_ring_rw [lhs => rhs]`), verifying via `#print axioms` that **every** proved theorem and…

## Public Zero-Axiom Theorems (`15`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L25`](../../../FieldLean/Automation/URingAutoTests.lean#L25) | `uRingAuto_gauss_cubic_right_assoc` | Gauss's 3-variable cubic factorization identity proved with **1 word** (`by u_ring_auto`), with **right-associated** cubes `a * (a * a)` and local `let`… |
| [`L38`](../../../FieldLean/Automation/URingAutoTests.lean#L38) | `uRingAuto_gauss_cubic_left_assoc` | Exact same left-associated Gauss cubic goal as `uRing_gauss_cubic_identity` for direct head-to-head elaboration/typecheck timing comparison (`u_ring` vs.… |
| [`L52`](../../../FieldLean/Automation/URingAutoTests.lean#L52) | `uRingAuto_brahmagupta_fibonacci` | Brahmagupta–Fibonacci 4-variable two-square identity with arbitrary opaque subterm atoms. |
| [`L61`](../../../FieldLean/Automation/URingAutoTests.lean#L61) | `uRingAuto_unatCast_binomial` | `unatCast` numeral reification inside `u_ring_auto`: `(x + 2)^2 - x^2 = 4x + 4`. |
| [`L73`](../../../FieldLean/Automation/URingAutoTests.lean#L73) | `uRingRw_orderedField_am_gm` | Constructive AM–GM square bound `0 ≤ (a + b)^2 - 4ab` inside ANY `USetoidOrderedField` proved via `u_ring_rw` subterm rewriting inside `F.le` (`0` trichotomy… |
| [`L84`](../../../FieldLean/Automation/URingAutoTests.lean#L84) | `uRingRw_extPred_setoidMap_subterm` | Deep subterm rewrite inside `ExtPred.holds (f.toFun ...)` for any `ExtPred` and `SetoidMap`. |
| [`L106`](../../../FieldLean/Automation/URingAutoTests.lean#L106) | `uRingAuto_compound_conj_and_map` | Compound conjunction + outer `SetoidMap.toFun` congruence closed in one `by u_ring_auto`. |
| [`L116`](../../../FieldLean/Automation/URingAutoTests.lean#L116) | `uRingAuto_euler_four_square` | **Real-Scale Benchmark 1 — 8-Variable Euler 4-Square Identity** proved in **1 word** (`by u_ring_auto`), with local `let` bindings automatically zeta-expanded… |
| [`L130`](../../../FieldLean/Automation/URingAutoTests.lean#L130) | `uRingAuto_mat3_det_mul` | **Real-Scale Benchmark 2 — 18-Variable `3×3` Determinant Multiplicativity** (`det(A·B) ≈ det(A)·det(B)`) proved in **1 word** (`by u_ring_auto`) over any… |
| [`L164`](../../../FieldLean/Automation/URingAutoTests.lean#L164) | `uRingAuto_coreReplay_mat2_det_cramer` | Exact replay of `DiracSheafTheory.uMat2_det_mul_and_cramer` (Core: 17 L manual AST+proof -> 1 word). |
| [`L174`](../../../FieldLean/Automation/URingAutoTests.lean#L174) | `uRingAuto_coreReplay_mat3_det_mul` | Exact replay of `DiracSheafTheory.uMat3_det_mul` on native `UMat3` (18 vars; Core: 25 L manual AST+proof -> 1 word). |
| [`L181`](../../../FieldLean/Automation/URingAutoTests.lean#L181) | `uRingAuto_coreReplay_quat_euler4` | Exact replay of `CayleyDicksonAndJets.uQuat_mul_conj_and_euler_four_square` on native `UQuat` (8 vars, 5 equations across `UQuatSetoid` + norm; Core: 7 L… |
| [`L192`](../../../FieldLean/Automation/URingAutoTests.lean#L192) | `uRingAuto_coreReplay_oct_alternativity` | Exact replay of `CayleyDicksonAndJets.uOct_left_and_right_alternativity` on native `UOct` (16 vars, 24 `S.equiv` component equations across `UOctSetoid`… |
| [`L201`](../../../FieldLean/Automation/URingAutoTests.lean#L201) | `uRingAuto_coreReplay_oct_degen_graves8` | Exact replay of `CayleyDicksonAndJets.uOct_degen_graves_eight_square` on native `UOct` (16 vars, 9 equations incl. 8-square norm; Core: 16 L manual AST+proof… |
| [`L228`](../../../FieldLean/Automation/URingAutoTests.lean#L228) | `uRingRw_cauchy_schwarz_2d` | **Constructive 2D Cauchy–Schwarz Inequality (`u_ring_rw` inside `USetoidOrderedField.le`)**: Proves `0 ≤ (a² + b²)(c² + d²) - (ac + bd)²` in 2 lines by… |
