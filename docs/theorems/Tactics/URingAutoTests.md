# `FieldLean.Tactics.URingAutoTests`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Tactics/URingAutoTests.lean`](../../../FieldLean/Tactics/URingAutoTests.lean)
- **Verified Metrics:** `74` lines · `4` public theorems · `0` private theorems · `0` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Tactics.URingAutoTests — Verification & Zero-Axiom Audit of `u_ring_auto` Proves benchmark ring identities via automatic `MetaM` goal reification (`by u_ring_auto`) — including **right-associated** products and local `let` numerals that cannot be unified by fixed left-associated syntax macros — and certifies via `#print axioms` that every proved

## Public Zero-Axiom Theorems (`4`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L23`](../../../FieldLean/Tactics/URingAutoTests.lean#L23) | `uRingAuto_gauss_cubic_right_assoc` | Gauss's 3-variable cubic factorization identity proved with **1 word** (`by u_ring_auto`), with **right-associated** cubes `a * (a * a)` and local `let`… |
| [`L36`](../../../FieldLean/Tactics/URingAutoTests.lean#L36) | `uRingAuto_gauss_cubic_left_assoc` | Exact same left-associated Gauss cubic goal as `uRing_gauss_cubic_identity` for direct head-to-head elaboration/typecheck timing comparison (`u_ring` vs.… |
| [`L50`](../../../FieldLean/Tactics/URingAutoTests.lean#L50) | `uRingAuto_brahmagupta_fibonacci` | Brahmagupta–Fibonacci 4-variable two-square identity with arbitrary opaque subterm atoms. |
| [`L59`](../../../FieldLean/Tactics/URingAutoTests.lean#L59) | `uRingAuto_unatCast_binomial` | `unatCast` numeral reification inside `u_ring_auto`: `(x + 2)^2 - x^2 = 4x + 4`. |
