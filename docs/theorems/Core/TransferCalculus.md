# `FieldLean.Core.Meta.TransferCalculus`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Meta/TransferCalculus.lean`](../../../FieldLean/Core/Meta/TransferCalculus.lean)
- **Verified Metrics:** `291` lines · `6` public theorems · `0` private theorems · `13` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Meta.TransferCalculus — The 5-Rule Theorem Transfer Calculus & Functorial Semantics Machine-checked zero-axiom formalization (`0` axioms, `0` `simp`, `0` `funext`) of Categorical Logic and Functorial Semantics connecting distinct mathematical systems: - **Rule 1 (`FreeTheoryAlgebra`)**: Open-variable initial/free evaluation transferring…

## Public Zero-Axiom Theorems (`6`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L39`](../../../FieldLean/Core/Meta/TransferCalculus.lean#L39) | `universal_open_equation_transfer` | **Rule 1a (`universal_open_equation_transfer`)**: An open syntactic equation `t₁ ≈ t₂` proved ONCE in `FreeCarrier` transfers 100% automatically to EVERY… |
| [`L52`](../../../FieldLean/Core/Meta/TransferCalculus.lean#L52) | `universal_generator_env_congr` | **Rule 1b (`universal_generator_env_congr`)**: If two variable assignments `ρ₁, ρ₂ : X → M` agree up to `M.equiv` on a generator `x : X`, then evaluating… |
| [`L93`](../../../FieldLean/Core/Meta/TransferCalculus.lean#L93) | `rule2_hom_preserves_geom` | **Rule 2a (`rule2_hom_preserves_geom`)**: Every structure-preserving homomorphism `η : M₁ → M₂` commuting with term evaluation preserves 100% of Geometric /… |
| [`L137`](../../../FieldLean/Core/Meta/TransferCalculus.lean#L137) | `rule2_faithful_reflects_eq_and_ineq_iff` | **Rule 2b (`rule2_faithful_reflects_eq_and_ineq_iff`)**: Along any faithful (injective up to Setoid equivalence) homomorphism `η : M₁ ↪ M₂` (such as… |
| [`L189`](../../../FieldLean/Core/Meta/TransferCalculus.lean#L189) | `rule3_dense_le_and_eq_transfer` | **Rule 3 (`rule3_dense_le_and_eq_transfer`)**: For any sequentially/uniformly continuous operations `f, g : R → R` over a `UniformCompletionBridge Q R`: 1. If… |
| [`L231`](../../../FieldLean/Core/Meta/TransferCalculus.lean#L231) | `cross_theory_theorem_transfer` | **Cross-Theory Theorem Transfer (`cross_theory_theorem_transfer`)**: Every theorem `Thm` proved once for `ModelSrc` holds 100% automatically for every model… |
