# `FieldLean.Core.Theories.Lattice`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Theories/Lattice.lean`](../../../FieldLean/Core/Theories/Lattice.lean)
- **Verified Metrics:** `731` lines · `42` public theorems · `0` private theorems · `39` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Theories.Lattice — Stratified Lattice of Partial-Horn Setoid Theories Unifies discrete (`=`) and continuum/quotient (`≈`) algebraic systems under zero axioms (`0` `simp`): - `USetoidCommMonoid` → `USetoidSemiring` (with `UIdempSemiring`) → `USetoidRing` (non-commutative) → `USetoidCommRing` → `USetoidLocalRing` & `UHeytingField`…

## Public Zero-Axiom Theorems (`42`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L41`](../../../FieldLean/Core/Theories/Lattice.lean#L41) | `ufinSum_congr` | — |
| [`L50`](../../../FieldLean/Core/Theories/Lattice.lean#L50) | `ufinSum_const_zero` | — |
| [`L56`](../../../FieldLean/Core/Theories/Lattice.lean#L56) | `uCommMonoid_add4_swap` | Four-term inner swap `(a + b) + (c + d) ≈ (a + c) + (b + d)` in any `USetoidCommMonoid`. |
| [`L68`](../../../FieldLean/Core/Theories/Lattice.lean#L68) | `ufinSum_add` | — |
| [`L86`](../../../FieldLean/Core/Theories/Lattice.lean#L86) | `ufinSum_swap` | Universal Fubini double-sum interchange over ANY `USetoidCommMonoid`. |
| [`L120`](../../../FieldLean/Core/Theories/Lattice.lean#L120) | `unatCast_add` | — |
| [`L128`](../../../FieldLean/Core/Theories/Lattice.lean#L128) | `unatCast_mul` | — |
| [`L137`](../../../FieldLean/Core/Theories/Lattice.lean#L137) | `ufinSum_mul_left` | — |
| [`L148`](../../../FieldLean/Core/Theories/Lattice.lean#L148) | `ufinSum_mul_right` | — |
| [`L167`](../../../FieldLean/Core/Theories/Lattice.lean#L167) | `uIdempLe_preorder` | — |
| [`L208`](../../../FieldLean/Core/Theories/Lattice.lean#L208) | `preserves_ufinSum` | — |
| [`L221`](../../../FieldLean/Core/Theories/Lattice.lean#L221) | `preserves_unatCast` | — |
| [`L243`](../../../FieldLean/Core/Theories/Lattice.lean#L243) | `uRing_sub_congr` | — |
| [`L249`](../../../FieldLean/Core/Theories/Lattice.lean#L249) | `uRing_add_left_cancel` | — |
| [`L263`](../../../FieldLean/Core/Theories/Lattice.lean#L263) | `uRing_eq_neg_of_add_zero` | — |
| [`L268`](../../../FieldLean/Core/Theories/Lattice.lean#L268) | `uRing_neg_zero` | — |
| [`L272`](../../../FieldLean/Core/Theories/Lattice.lean#L272) | `uRing_neg_neg` | — |
| [`L276`](../../../FieldLean/Core/Theories/Lattice.lean#L276) | `uRing_neg_add` | — |
| [`L284`](../../../FieldLean/Core/Theories/Lattice.lean#L284) | `uRing_mul_neg` | — |
| [`L290`](../../../FieldLean/Core/Theories/Lattice.lean#L290) | `uRing_neg_mul` | — |
| [`L296`](../../../FieldLean/Core/Theories/Lattice.lean#L296) | `uRing_neg_mul_neg` | — |
| [`L320`](../../../FieldLean/Core/Theories/Lattice.lean#L320) | `uRingHom_map_neg` | — |
| [`L328`](../../../FieldLean/Core/Theories/Lattice.lean#L328) | `uRingHom_map_sub` | — |
| [`L337`](../../../FieldLean/Core/Theories/Lattice.lean#L337) | `uRingHom_preserves_udot` | — |
| [`L362`](../../../FieldLean/Core/Theories/Lattice.lean#L362) | `uLocalRing_unit_not_equiv_zero` | No unit `u` in a `USetoidLocalRing` can be `S.equiv`-equal to `zero`. |
| [`L387`](../../../FieldLean/Core/Theories/Lattice.lean#L387) | `uHeytingField_inv_mul_cancel` | Left inverse law `inv x * x ≈ 1` in any `UHeytingField`. |
| [`L420`](../../../FieldLean/Core/Theories/Lattice.lean#L420) | `uHeytingFieldHom_faithful_and_map_inv` | Every `UHeytingFieldHom` is strictly faithful (`f x ≈ f y → x ≈ y`) and preserves `inv`! |
| [`L477`](../../../FieldLean/Core/Theories/Lattice.lean#L477) | `uOrderedField_le_congr` | — |
| [`L483`](../../../FieldLean/Core/Theories/Lattice.lean#L483) | `uOrderedField_le_refl` | — |
| [`L487`](../../../FieldLean/Core/Theories/Lattice.lean#L487) | `uOrderedField_le_of_lt` | — |
| [`L504`](../../../FieldLean/Core/Theories/Lattice.lean#L504) | `uOrderedField_sq_nonneg` | In any constructive `USetoidOrderedField`, `0 ≤ x²` holds for ALL `x` (`0` trichotomy / `0` LPO)! |
| [`L653`](../../../FieldLean/Core/Theories/Lattice.lean#L653) | `uNat_zero_add` | — |
| [`L657`](../../../FieldLean/Core/Theories/Lattice.lean#L657) | `uNat_succ_add` | — |
| [`L661`](../../../FieldLean/Core/Theories/Lattice.lean#L661) | `uNat_add_assoc` | — |
| [`L665`](../../../FieldLean/Core/Theories/Lattice.lean#L665) | `uNat_add_comm` | — |
| [`L669`](../../../FieldLean/Core/Theories/Lattice.lean#L669) | `uNat_zero_mul` | — |
| [`L673`](../../../FieldLean/Core/Theories/Lattice.lean#L673) | `uNat_succ_mul` | — |
| [`L683`](../../../FieldLean/Core/Theories/Lattice.lean#L683) | `uNat_one_mul` | — |
| [`L686`](../../../FieldLean/Core/Theories/Lattice.lean#L686) | `uNat_mul_one` | — |
| [`L689`](../../../FieldLean/Core/Theories/Lattice.lean#L689) | `uNat_mul_add` | — |
| [`L695`](../../../FieldLean/Core/Theories/Lattice.lean#L695) | `uNat_add_mul` | — |
| [`L705`](../../../FieldLean/Core/Theories/Lattice.lean#L705) | `uNat_mul_assoc_aux` | — |
