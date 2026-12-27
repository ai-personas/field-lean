# `FieldLean.Core.Functors.TropicalAndPadic`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Functors/TropicalAndPadic.lean`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean)
- **Verified Metrics:** `2,285` lines · `30` public theorems · `26` private theorems · `45` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Functors.TropicalAndPadic — Tropical Semirings, Ultrametric Valuations & `p`-adic `ℤ_p / ℚ_p` Universal non-Archimedean and idempotent system-generating functors (`0` axioms, `0` `simp`, `0` `funext`): 1. **Universal Tropical Min-Plus Semiring (`UTropical M`, $(M \cup \{\infty\}, \min, +)$)**: - Instantiates BOTH `UIdempSemiring` and…

## Public Zero-Axiom Theorems (`30`)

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
| [`L904`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L904) | `uListRel_refl` | — |
| [`L909`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L909) | `uUniPolyEval_congr` | — |
| [`L918`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L918) | `uUniPolyDerivEval_congr` | — |
| [`L952`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L952) | `uUniPoly_taylor_expand` | **Universal Zero-Axiom Algebraic Taylor Expansion (`uUniPoly_taylor_expand`)**: Over EVERY `USetoidCommRing R` (no division by 2!)… |
| [`L996`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L996) | `uPadicPolyTrunc_coherent` | — |
| [`L1003`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1003) | `uPadicPolyTrunc_descend` | — |
| [`L1031`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1031) | `uPadicIntEval_approx` | — |
| [`L1101`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1101) | `uPadicHenselSeq_spec` | Simultaneous induction proving at every precision `k`: (1) `P_k(a_k) ≡ 0 (mod p^{k+1})`, and (2) `a_k ≡ a_0 (mod p)`. |
| [`L1217`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1217) | `uPadicHenselRoot_eval_zero` | **General Polynomial Hensel's Lemma — Root Verification (`uPadicHenselRoot_eval_zero`)**: The lifted `p`-adic root satisfies `P(r) ≈ 0` identically in… |
| [`L1231`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1231) | `uPadicHenselRoot_unique` | **General Polynomial Hensel's Lemma — Uniqueness (`uPadicHenselRoot_unique`)**: Any `b ∈ ℤ_p` with `P(b) ≈ 0` and `b_0 ≡ a_0 (mod p)` is `ℤ_p`-equal to… |
| [`L1330`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1330) | `uPadicSqrt2InZ7_root0` | — |
| [`L1346`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1346) | `uPadicSqrt2InZ7_sq_eq_two` | Certified `p`-adic square root of `2` in `ℤ_7`: `uPadicSqrt2InZ7 * uPadicSqrt2InZ7 ≈ 2` in `ℤ_7`! |
| [`L1529`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1529) | `uGrothExactDiv_spec` | — |
| [`L1716`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1716) | `uPadicHenselGeneralSeq_spec` | Simultaneous inductive specification of `uPadicHenselGeneralSeq` (`0` axioms): at every step `n`, `P_{2d+n}(a_n) ≡ 0 (mod p^{2d+n+1})` and… |
| [`L1918`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1918) | `uPadicHenselGeneralRoot_eval_zero_and_prox` | **General-Valuation Hensel Root & Proximity (`uPadicHenselGeneralRoot_eval_zero_and_prox`)**: Proves `P(r) ≈ 0` identically in `ℤ_p` AND… |
| [`L1949`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L1949) | `uPadicHenselGeneralRoot_unique` | **General-Valuation Hensel Uniqueness (`uPadicHenselGeneralRoot_unique`)**: Any `b ∈ ℤ_p` with `P(b) ≈ 0` and `b_d ≡ a₀ (mod p^{d+1})`… |
| [`L2146`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L2146) | `uPadicSqrt17InZ2_root_val` | — |
| [`L2152`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L2152) | `uPadicSqrt17InZ2_deriv_factor` | — |
| [`L2166`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L2166) | `uPadicSqrt17InZ2_sq_eq_seventeen` | Certified `2`-adic square root of `17` in `ℤ_2`: `uPadicSqrt17InZ2 * uPadicSqrt17InZ2 ≈ 17` in `ℤ_2` (`0` axioms)! |
| [`L2193`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L2193) | `uPadicIntDerivEval_approx` | Level-`k` projection of the formal derivative in `ℤ_p[X]`. |
| [`L2242`](../../../FieldLean/Core/Functors/TropicalAndPadic.lean#L2242) | `uPadicHenselGeneralRootOfPadic_spec` | **Full `ℤ_p`-Native General-Valuation Hensel Specification (`uPadicHenselGeneralRootOfPadic_spec`)**: Existence (`P(r) ≈ 0`), proximity… |
