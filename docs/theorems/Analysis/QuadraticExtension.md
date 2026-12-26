# `FieldLean.Analysis.QuadraticExtension`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/QuadraticExtension.lean`](../../../FieldLean/Analysis/QuadraticExtension.lean)
- **Verified Metrics:** `1,959` lines · `28` public theorems · `84` private theorems · `33` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Section 1: Additional Literal & Zero-Axiom Ordered-Field Helpers

## Public Zero-Axiom Theorems (`28`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L412`](../../../FieldLean/Analysis/QuadraticExtension.lean#L412) | `ext` | — |
| [`L447`](../../../FieldLean/Analysis/QuadraticExtension.lean#L447) | `norm_eq_zero_imp` | Bottom-up norm non-vanishing: under `NonSquarePos F d`, `a^2 - d * b^2 = 0 → a = 0 ∧ b = 0`. |
| [`L469`](../../../FieldLean/Analysis/QuadraticExtension.lean#L469) | `norm_ne_zero` | — |
| [`L475`](../../../FieldLean/Analysis/QuadraticExtension.lean#L475) | `rad_mul_rad` | — |
| [`L482`](../../../FieldLean/Analysis/QuadraticExtension.lean#L482) | `norm_mul` | — |
| [`L528`](../../../FieldLean/Analysis/QuadraticExtension.lean#L528) | `conj_mul` | Galois conjugation automorphism `conj (u * v) = conj u * conj v` on `QuadExt F d`. |
| [`L1308`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1308) | `QuadExt.rad_pos` | — |
| [`L1319`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1319) | `QuadExt.sq_rad` | — |
| [`L1561`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1561) | `nat_non_sq_two` | Zero-axiom 2-adic parity descent: `p^2 ≠ 2 * q^2` for all `p, q : Nat` with `0 < q`. |
| [`L1581`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1581) | `nat_non_sq_three` | Zero-axiom mod-3 descent: `p^2 ≠ 3 * q^2` for all `p, q : Nat` with `0 < q`. |
| [`L1632`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1632) | `nat_non_sq_five` | Zero-axiom mod-5 descent: `p^2 ≠ 5 * q^2` for all `p, q : Nat` with `0 < q`. |
| [`L1754`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1754) | `sqrt2_pos` | — |
| [`L1755`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1755) | `sqrt3_pos` | — |
| [`L1756`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1756) | `sqrt5_pos` | — |
| [`L1758`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1758) | `sqrt2_sq` | — |
| [`L1762`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1762) | `sqrt3_sq` | — |
| [`L1766`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1766) | `sqrt5_sq` | — |
| [`L1773`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1773) | `goldenPhi_sq` | — |
| [`L1802`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1802) | `one_lt_goldenPhi` | — |
| [`L1837`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1837) | `unit_circle_45` | — |
| [`L1851`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1851) | `unit_circle_30` | — |
| [`L1866`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1866) | `cos72_minimal_poly` | — |
| [`L1914`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1914) | `wilkinson_exact_match` | Exact quarter-wave impedance match identity: `Z_arm^2 = 2 * R₀^2`. |
| [`L1920`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1920) | `wilkinson_exact_ratio` | Exact Wilkinson ratio identity for nonzero port impedance `R₀`: `Z_arm^2 / R₀ = 2 * R₀`. |
| [`L1930`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1930) | `pt_dimer_345_witness` | — |
| [`L1936`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1936) | `pt_dimer_sqrt2_witness` | — |
| [`L1944`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1944) | `pt_dimer_sqrt5_witness` | — |
| [`L1952`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1952) | `pt_dimer_strict_dominance` | — |
