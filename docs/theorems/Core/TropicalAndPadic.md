# `FieldLean.Core.Functors.TropicalAndPadic`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Functors/TropicalAndPadic.lean`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean)
- **Verified Metrics:** `875` lines · `9` public theorems · `6` private theorems · `28` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Functors.TropicalAndPadic — Tropical Semirings, Ultrametric Valuations & `p`-adic `ℤ_p / ℚ_p` Universal non-Archimedean and idempotent system-generating functors (`0` axioms, `0` `simp`, `0` `funext`): 1. **Universal Tropical Min-Plus Semiring (`UTropical M`, $(M \cup \{\infty\}, \min, +)$)**: - Instantiates BOTH `UIdempSemiring` and…

## Public Zero-Axiom Theorems (`9`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L47`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L47) | `uNatMin_idem` | — |
| [`L51`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L51) | `uNatMin_comm` | — |
| [`L57`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L57) | `uNatMin_assoc` | — |
| [`L63`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L63) | `uNat_add_min_left` | — |
| [`L263`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L263) | `uBool_tropical_retraction` | Exact Retraction Identity: `uTropicalToBoolHom ∘ uBoolToTropicalHom = id_Bool`! |
| [`L457`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L457) | `uZMod_pow_coarsen` | Every ideal `p^{k+2} ℤ` is contained in `p^{k+1} ℤ` (`x ≡ y (mod p^{k+2}) → x ≡ y (mod p^{k+1})`). |
| [`L540`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L540) | `uHensel_quadratic_defect_identity` | Universal algebraic identity behind Newton–Hensel lifting, proved ONCE by Rule-1 normalization: `1 - x * (u * (2 - x * u)) ≈ (1 - x * u) * (1 - x * u)` in… |
| [`L575`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L575) | `uHenselInvApprox_mul_cancel` | At every level `k`, Newton–Hensel approximation satisfies `x_k * u_k ≡ 1 (mod p^{k+1})`! |
| [`L637`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L637) | `uHenselInvApprox_coherent` | Coherence of Newton–Hensel sequence: `u_{k+1} ≡ u_k (mod p^{k+1})`! |
