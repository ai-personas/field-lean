# `FieldLean.Core.DiracSheafTheory`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/DiracSheafTheory.lean`](../../../FieldLean/Core/DiracSheafTheory.lean)
- **Verified Metrics:** `653` lines · `8` public theorems · `6` private theorems · `29` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.DiracSheafTheory — Universal Setoid Matrices, Cochain Homology & Cross-Theory Dirac Engine Machine-checked zero-axiom formalization (`0` axioms, `0` `simp`, `0` `funext`) of Cross-Theory Functorial Semantics (`TheoryInterp`) and Base-Change (`Rule 2`) across algebra, topology, circuits, and mathematical physics:

## Public Zero-Axiom Theorems (`8`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L74`](../../../FieldLean/Core/DiracSheafTheory.lean#L74) | `ufinSum_eq_zero` | Any `ufinSum` whose summands are all `S.equiv`-equal to `zero` evaluates to `zero`. |
| [`L169`](../../../FieldLean/Core/DiracSheafTheory.lean#L169) | `uMatMul_assoc` | **Universal Setoid Matrix Multiplication Associativity (`uMatMul_assoc`)**: Holds over **EVERY `USetoidSemiring R`** (`Bool`, `UTropical`, `Nat`, `ℤ`, `𝔽_p`… |
| [`L285`](../../../FieldLean/Core/DiracSheafTheory.lean#L285) | `uMat2_det_mul_and_cramer` | **Universal `2×2` Determinant Multiplicativity & Cramer Adjugate Identity** over ANY `USetoidCommRing R`! |
| [`L350`](../../../FieldLean/Core/DiracSheafTheory.lean#L350) | `uMat3_det_mul` | **Universal `3×3` Determinant Multiplicativity (`uMat3_det_mul`)**: `det(A * B) ≈ det(A) * det(B)` over EVERY `USetoidCommRing R` (`0` axioms, Rule-1 transfer)! |
| [`L516`](../../../FieldLean/Core/DiracSheafTheory.lean#L516) | `uDirac_green_gauss_and_tellegen` | **Universal Discrete Green–Gauss Adjoint Duality & Tellegen's Orthogonality Theorem**: Proved **ONCE** for ALL `USetoidCommRing`s… |
| [`L552`](../../../FieldLean/Core/DiracSheafTheory.lean#L552) | `uDirac_base_change_preserves_kcl_and_power` | **Rule-2 Functorial Network Base-Change (`uDirac_base_change_preserves_kcl_and_power`)**: For ANY `URingHom φ : R₁ → R₂` (`ℚ ↪ ℝ_Cauchy`, `ℤ ↠ 𝔽_p`, `ℝ ↪ ℂ`… |
| [`L580`](../../../FieldLean/Core/DiracSheafTheory.lean#L580) | `uItohAbe_skew_bilinear_sum_zero` | **Itoh–Abe Discrete-Gradient Port-Hamiltonian Energy Conservation (`uItohAbe_skew_dirac_conservation`)**: Over ANY `USetoidCommRing R`, if… |
| [`L633`](../../../FieldLean/Core/DiracSheafTheory.lean#L633) | `uBoucherot_and_wheatstone_braess_identities` | **Universal Boucherot Symplectic Gyrator ABCD Determinant & Wheatstone–Braess Balance** over ANY `USetoidCommRing R`, proved via Rule-1… |
