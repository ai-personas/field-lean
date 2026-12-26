# `FieldLean.Core.Meta.CategoriesAndDuality`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Meta/CategoriesAndDuality.lean`](../../../FieldLean/Core/Meta/CategoriesAndDuality.lean)
- **Verified Metrics:** `360` lines · `2` public theorems · `0` private theorems · `27` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Meta.CategoriesAndDuality — Setoid-Enriched Categories, Adjoint Completions & Rule 4 Duality Universal categorical infrastructure over `SetoidCarrier` (`0` axioms, `0` `simp`, `0` `funext`): 1. `UCategory` (Setoid-enriched category), `UIso`, `UFunctor`, `UNatTrans`, `UNatIso`. 2. **Rule 4 (Contravariant Duality)**: `OppositeUCat` (`C.op`)…

## Public Zero-Axiom Theorems (`2`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L61`](../../../FieldLean/Core/Meta/CategoriesAndDuality.lean#L61) | `oppositeUCat_comp_involutive` | Double opposite involution `(C.op).op` recovers `C`'s morphisms and composition identically. |
| [`L127`](../../../FieldLean/Core/Meta/CategoriesAndDuality.lean#L127) | `rule4_mono_iff_opposite_epi` | **Rule 4b (`rule4_mono_iff_opposite_epi`)**: Epimorphisms in `C` are literally monomorphisms in `C.op`! |
