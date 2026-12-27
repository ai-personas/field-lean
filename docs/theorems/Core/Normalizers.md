# `FieldLean.Core.Normalizers`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Normalizers.lean`](../../../FieldLean/Core/Normalizers.lean)
- **Verified Metrics:** `1,046` lines · `35` public theorems · `4` private theorems · `49` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Normalizers — Rule-1 Universal `CommSemiring` & `CommRing` Polynomial Normalizers Zero-axiom, 100% structural-recursion, graded-lex carry-tree implementation of **Rule 1 (Initial / Free Algebra Evaluation)** from the 5-Rule Theorem Transfer Calculus (`0` axioms, `0` `simp`, `0` `funext`, `0` `WellFounded.fix`):

## Public Zero-Axiom Theorems (`35`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L47`](../../../FieldLean/Core/Normalizers.lean#L47) | `uCommSemiring_mul4_swap` | Four-term multiplicative inner swap `(a * b) * (c * d) ≈ (a * c) * (b * d)` in `UCommSemiring`. |
| [`L67`](../../../FieldLean/Core/Normalizers.lean#L67) | `uNatLeBool_to_le` | — |
| [`L72`](../../../FieldLean/Core/Normalizers.lean#L72) | `uNatLeBool_of_le` | — |
| [`L84`](../../../FieldLean/Core/Normalizers.lean#L84) | `uNatCmp_eq` | — |
| [`L115`](../../../FieldLean/Core/Normalizers.lean#L115) | `uMonomLexCmp_eq` | — |
| [`L135`](../../../FieldLean/Core/Normalizers.lean#L135) | `uMonomCmp_eq` | — |
| [`L150`](../../../FieldLean/Core/Normalizers.lean#L150) | `uNatCmp_lt_iff` | — |
| [`L158`](../../../FieldLean/Core/Normalizers.lean#L158) | `uNatCmp_gt_iff` | — |
| [`L166`](../../../FieldLean/Core/Normalizers.lean#L166) | `uNatCmp_refl` | — |
| [`L170`](../../../FieldLean/Core/Normalizers.lean#L170) | `uMonomInsert_length` | — |
| [`L179`](../../../FieldLean/Core/Normalizers.lean#L179) | `uMonomInsert_preserves_lex_lt` | — |
| [`L221`](../../../FieldLean/Core/Normalizers.lean#L221) | `uMonomInsert_preserves_gradedLex_lt` | — |
| [`L314`](../../../FieldLean/Core/Normalizers.lean#L314) | `uMonomMul_preserves_gradedLex_lt` | **Graded-Lex Multiplication Compatibility (`uMonomMul_preserves_gradedLex_lt`)**: For every sorted monomial `m`, multiplication `uMonomMul m` strictly… |
| [`L335`](../../../FieldLean/Core/Normalizers.lean#L335) | `eval_uMergeCarry` | — |
| [`L357`](../../../FieldLean/Core/Normalizers.lean#L357) | `evalUMonom_congr` | — |
| [`L363`](../../../FieldLean/Core/Normalizers.lean#L363) | `evalUMonom_mul` | — |
| [`L402`](../../../FieldLean/Core/Normalizers.lean#L402) | `unatCastPos_add` | — |
| [`L411`](../../../FieldLean/Core/Normalizers.lean#L411) | `unatCastPos_mul` | — |
| [`L472`](../../../FieldLean/Core/Normalizers.lean#L472) | `evalUPosPoly_add` | — |
| [`L514`](../../../FieldLean/Core/Normalizers.lean#L514) | `evalUPosPoly_scale` | — |
| [`L530`](../../../FieldLean/Core/Normalizers.lean#L530) | `evalUPosPoly_mulAcc` | — |
| [`L557`](../../../FieldLean/Core/Normalizers.lean#L557) | `evalUPosPoly_mul` | — |
| [`L586`](../../../FieldLean/Core/Normalizers.lean#L586) | `evalUPosPoly_uNormSemiring` | — |
| [`L632`](../../../FieldLean/Core/Normalizers.lean#L632) | `uCommSemiringNorm_decide` | Direct Rule-1 decision theorem for open `UCommSemiring` equations. |
| [`L652`](../../../FieldLean/Core/Normalizers.lean#L652) | `uSubSigned_sound` | — |
| [`L688`](../../../FieldLean/Core/Normalizers.lean#L688) | `uAddSignedCoeff_sound` | — |
| [`L705`](../../../FieldLean/Core/Normalizers.lean#L705) | `evalUSignedCoeff_mul` | — |
| [`L769`](../../../FieldLean/Core/Normalizers.lean#L769) | `evalUSignedPoly_add` | — |
| [`L829`](../../../FieldLean/Core/Normalizers.lean#L829) | `evalUSignedPoly_neg` | — |
| [`L848`](../../../FieldLean/Core/Normalizers.lean#L848) | `evalUSignedPoly_scale` | — |
| [`L867`](../../../FieldLean/Core/Normalizers.lean#L867) | `evalUSignedPoly_mulAcc` | — |
| [`L893`](../../../FieldLean/Core/Normalizers.lean#L893) | `evalUSignedPoly_mul` | — |
| [`L928`](../../../FieldLean/Core/Normalizers.lean#L928) | `evalUSignedPoly_uNormRing` | — |
| [`L977`](../../../FieldLean/Core/Normalizers.lean#L977) | `uCommRingNorm_decide` | **One-line Rule-1 Universal Polynomial Theorem Prover (`uCommRingNorm_decide`)**! |
| [`L1031`](../../../FieldLean/Core/Normalizers.lean#L1031) | `uRing_gauss_cubic_identity` | **Gauss's 3-Variable Cubic Factorization Identity (`uRing_gauss_cubic_identity`)**: Proved in **1 line** via automatic `Init`-only named-variable reification… |
