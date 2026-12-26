# `FieldLean.Core.Functors.QuotientAndFiniteFields`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Functors/QuotientAndFiniteFields.lean`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean)
- **Verified Metrics:** `946` lines · `14` public theorems · `5` private theorems · `35` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Functors.QuotientAndFiniteFields — Setoid Quotient Rings, `UZMod n`, Prime Fields `𝔽_p` & Galois `𝔽_{p^k}` Universal quotient and finite-field hierarchy (`0` axioms, `0` `simp`, `0` `funext`): 1. **Zero-Axiom Setoid Quotient Ring (`UQuotientCommRing R I`)**: Forms `R / I` on the exact same carrier via `x ≈_I y ↔ (x - y) ∈ I`…

## Public Zero-Axiom Theorems (`14`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L60`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L60) | `uQuotientRing_coarsens` | Every `S.equiv` pair in `R` is automatically equivalent in `R / I`. |
| [`L264`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L264) | `uDivMod_spec` | — |
| [`L288`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L288) | `uExtGcd_bezout` | **Zero-Axiom Bézout Identity (`uExtGcd_bezout`)**: For ALL `a, b : Nat`, `⟨a, 0⟩ * u + ⟨b, 0⟩ * v ≈ ⟨g, 0⟩` in `UGrothIntRing`! |
| [`L346`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L346) | `isUPrime_2` | Explicit `IsUPrimeNat` witnesses for `p = 2, 3, 5, 7` (verified purely by kernel evaluation). |
| [`L354`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L354) | `isUPrime_3` | — |
| [`L363`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L363) | `isUPrime_5` | — |
| [`L376`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L376) | `isUPrime_7` | — |
| [`L398`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L398) | `uNat_add_sub_cancel_le` | — |
| [`L407`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L407) | `uGroth_equiv_modVal` | Every `z : UGrothPair Nat` is equivalent in `UZModSetoid n` (`n > 0`) to `⟨uGrothModVal n z, 0⟩`! |
| [`L475`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L475) | `uZMod_nat_rep_unique` | Uniqueness of canonical representative `< n` in `UZModSetoid n`: `⟨a, 0⟩ ≈_n ⟨b, 0⟩` with `a < n` and `b < n` implies `a = b`! |
| [`L485`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L485) | `uGrothModVal_congr` | `uGrothModVal n` is invariant under `(UZModSetoid n).equiv` for any `n > 0`! |
| [`L494`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L494) | `uGrothModVal_eq_zero_iff` | Characterization: `z ≈_n 0` iff `uGrothModVal n z = 0` (`n > 0`). |
| [`L647`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L647) | `uGaloisQuadNorm_congr` | — |
| [`L736`](../../../FieldLean/Core/Functors/QuotientAndFiniteFields.lean#L736) | `uGaloisQuad_mul_conj_and_norm_mul` | Galois norm identity `z * conj(z) ≈ (N(z), 0)` and norm multiplicativity `N(z₁ z₂) ≈ N(z₁) N(z₂)` over ANY `USetoidCommRing R`, proved in 1 line via Rule-1… |
