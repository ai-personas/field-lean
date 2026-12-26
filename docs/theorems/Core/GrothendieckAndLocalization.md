# `FieldLean.Core.Functors.GrothendieckAndLocalization`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Functors/GrothendieckAndLocalization.lean`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean)
- **Verified Metrics:** `1,050` lines · `18` public theorems · `10` private theorems · `27` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Functors.GrothendieckAndLocalization — Grothendieck Ring Completion & Ore Localization Universal adjoint system-generating functors (`0` axioms, `0` `simp`, `0` `funext`): 1. **Grothendieck Ring Completion (`UGrothRing`)**: Converts any cancellative commutative `USetoidSemiring` into a `USetoidCommRing` via pairs `(pos, neg)` modulo…

## Public Zero-Axiom Theorems (`18`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L380`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L380) | `shared_510_uNat_mul_comm_aux` | — |
| [`L390`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L390) | `z_nat_add_left_cancel` | — |
| [`L431`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L431) | `uGrothInt_initial_unique` | **Uniqueness of the Initial Integer Morphism (`uGrothInt_initial_unique`)**: Any `URingHom ψ : UGrothIntRing → R` agrees up to `S.equiv` with… |
| [`L461`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L461) | `uNat_succ_sub_succ` | — |
| [`L465`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L465) | `shared_334_uNat_zero_sub` | — |
| [`L469`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L469) | `shared_593_subNatNat_zero_right` | — |
| [`L511`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L511) | `shared_522_uGrothToInt_congr_aux` | — |
| [`L602`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L602) | `uCommRing_mul4_swap` | Four-term multiplicative inner swap `(a * b) * (c * d) ≈ (a * c) * (b * d)` in `USetoidCommRing`. |
| [`L823`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L823) | `uLocalization_inverts_submonoid` | — |
| [`L838`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L838) | `ee_two_pow_pos` | — |
| [`L851`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L851) | `uNat_mul_right_cancel_pos` | — |
| [`L920`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L920) | `not_lt_self` | — |
| [`L987`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L987) | `uInt_subNatNat_add` | — |
| [`L995`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L995) | `uInt_subNatNat_mul` | — |
| [`L1003`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L1003) | `uInt_ofNat_mul_subNatNat` | — |
| [`L1008`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L1008) | `uInt_negSucc_mul_subNatNat` | — |
| [`L1014`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L1014) | `uInt_add_mul` | — |
| [`L1027`](../../../FieldLean/Core/Functors/GrothendieckAndLocalization.lean#L1027) | `uInt_neg_mul` | — |
