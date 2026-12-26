# `FieldLean.Core.Normalizers`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Normalizers.lean`](../../../FieldLean/Core/Normalizers.lean)
- **Verified Metrics:** `708` lines · `23` public theorems · `0` private theorems · `37` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Normalizers — Rule-1 Universal `CommSemiring` & `CommRing` Polynomial Normalizers Zero-axiom, 100% structural-recursion, linear-merge implementation of **Rule 1 (Initial / Free Algebra Evaluation)** from the 5-Rule Theorem Transfer Calculus (`0` axioms, `0` `simp`, `0` `funext`, `0` `WellFounded.fix`):

## Public Zero-Axiom Theorems (`23`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L44`](../../../FieldLean/Core/Normalizers.lean#L44) | `uCommSemiring_mul4_swap` | Four-term multiplicative inner swap `(a * b) * (c * d) ≈ (a * c) * (b * d)` in `UCommSemiring`. |
| [`L64`](../../../FieldLean/Core/Normalizers.lean#L64) | `uNatLeBool_to_le` | — |
| [`L69`](../../../FieldLean/Core/Normalizers.lean#L69) | `uNatLeBool_of_le` | — |
| [`L81`](../../../FieldLean/Core/Normalizers.lean#L81) | `uNatCmp_eq` | — |
| [`L112`](../../../FieldLean/Core/Normalizers.lean#L112) | `uMonomCmp_eq` | — |
| [`L131`](../../../FieldLean/Core/Normalizers.lean#L131) | `evalUMonom_congr` | — |
| [`L137`](../../../FieldLean/Core/Normalizers.lean#L137) | `evalUMonom_mul` | — |
| [`L176`](../../../FieldLean/Core/Normalizers.lean#L176) | `unatCastPos_add` | — |
| [`L185`](../../../FieldLean/Core/Normalizers.lean#L185) | `unatCastPos_mul` | — |
| [`L240`](../../../FieldLean/Core/Normalizers.lean#L240) | `evalUPosPoly_add` | — |
| [`L282`](../../../FieldLean/Core/Normalizers.lean#L282) | `evalUPosPoly_scale` | — |
| [`L300`](../../../FieldLean/Core/Normalizers.lean#L300) | `evalUPosPoly_mul` | — |
| [`L334`](../../../FieldLean/Core/Normalizers.lean#L334) | `evalUPosPoly_uNormSemiring` | — |
| [`L380`](../../../FieldLean/Core/Normalizers.lean#L380) | `uCommSemiringNorm_decide` | Direct Rule-1 decision theorem for open `UCommSemiring` equations. |
| [`L400`](../../../FieldLean/Core/Normalizers.lean#L400) | `uSubSigned_sound` | — |
| [`L436`](../../../FieldLean/Core/Normalizers.lean#L436) | `uAddSignedCoeff_sound` | — |
| [`L453`](../../../FieldLean/Core/Normalizers.lean#L453) | `evalUSignedCoeff_mul` | — |
| [`L511`](../../../FieldLean/Core/Normalizers.lean#L511) | `evalUSignedPoly_add` | — |
| [`L571`](../../../FieldLean/Core/Normalizers.lean#L571) | `evalUSignedPoly_neg` | — |
| [`L590`](../../../FieldLean/Core/Normalizers.lean#L590) | `evalUSignedPoly_scale` | — |
| [`L613`](../../../FieldLean/Core/Normalizers.lean#L613) | `evalUSignedPoly_mul` | — |
| [`L653`](../../../FieldLean/Core/Normalizers.lean#L653) | `evalUSignedPoly_uNormRing` | — |
| [`L702`](../../../FieldLean/Core/Normalizers.lean#L702) | `uCommRingNorm_decide` | **One-line Rule-1 Universal Polynomial Theorem Prover (`uCommRingNorm_decide`)**! |
