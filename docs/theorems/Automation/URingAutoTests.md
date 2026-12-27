# `FieldLean.Automation.URingAutoTests`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Automation/URingAutoTests.lean`](../../../FieldLean/Automation/URingAutoTests.lean)
- **Verified Metrics:** `164` lines · `9` public theorems · `0` private theorems · `1` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Automation.URingAutoTests — Verification & Zero-Axiom Audit of `u_ring_auto` & `u_ring_rw` Certifies both top-level reflective ring normalization (`by u_ring_auto`) and deep zero-axiom Setoid subterm rewriting inside compound `Prop` and `Type v` goals (`by u_ring_rw [lhs => rhs]`), verifying via `#print axioms` that **every** proved theorem and…

## Public Zero-Axiom Theorems (`9`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L23`](../../../FieldLean/Automation/URingAutoTests.lean#L23) | `uRingAuto_gauss_cubic_right_assoc` | Gauss's 3-variable cubic factorization identity proved with **1 word** (`by u_ring_auto`), with **right-associated** cubes `a * (a * a)` and local `let`… |
| [`L36`](../../../FieldLean/Automation/URingAutoTests.lean#L36) | `uRingAuto_gauss_cubic_left_assoc` | Exact same left-associated Gauss cubic goal as `uRing_gauss_cubic_identity` for direct head-to-head elaboration/typecheck timing comparison (`u_ring` vs.… |
| [`L50`](../../../FieldLean/Automation/URingAutoTests.lean#L50) | `uRingAuto_brahmagupta_fibonacci` | Brahmagupta–Fibonacci 4-variable two-square identity with arbitrary opaque subterm atoms. |
| [`L59`](../../../FieldLean/Automation/URingAutoTests.lean#L59) | `uRingAuto_unatCast_binomial` | `unatCast` numeral reification inside `u_ring_auto`: `(x + 2)^2 - x^2 = 4x + 4`. |
| [`L71`](../../../FieldLean/Automation/URingAutoTests.lean#L71) | `uRingRw_orderedField_am_gm` | Constructive AM–GM square bound `0 ≤ (a + b)^2 - 4ab` inside ANY `USetoidOrderedField` proved via `u_ring_rw` subterm rewriting inside `F.le` (`0` trichotomy… |
| [`L82`](../../../FieldLean/Automation/URingAutoTests.lean#L82) | `uRingRw_extPred_setoidMap_subterm` | Deep subterm rewrite inside `ExtPred.holds (f.toFun ...)` for any `ExtPred` and `SetoidMap`. |
| [`L104`](../../../FieldLean/Automation/URingAutoTests.lean#L104) | `uRingAuto_compound_conj_and_map` | Compound conjunction + outer `SetoidMap.toFun` congruence closed in one `by u_ring_auto`. |
| [`L114`](../../../FieldLean/Automation/URingAutoTests.lean#L114) | `uRingAuto_euler_four_square` | **Real-Scale Benchmark 1 — 8-Variable Euler 4-Square Identity** proved in **1 word** (`by u_ring_auto`), with local `let` bindings automatically zeta-expanded… |
| [`L128`](../../../FieldLean/Automation/URingAutoTests.lean#L128) | `uRingAuto_mat3_det_mul` | **Real-Scale Benchmark 2 — 18-Variable `3×3` Determinant Multiplicativity** (`det(A·B) ≈ det(A)·det(B)`) proved in **1 word** (`by u_ring_auto`) over any… |
