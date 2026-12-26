# `FieldLean.Analysis.QuadraticExtension`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/QuadraticExtension.lean`](../../../FieldLean/Analysis/QuadraticExtension.lean)
- **Verified Metrics:** `1,717` lines · `28` public theorems · `40` private theorems · `33` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Section 1: Additional Literal & Zero-Axiom Ordered-Field Helpers

## Public Zero-Axiom Theorems (`28`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L232`](../../../FieldLean/Analysis/QuadraticExtension.lean#L232) | `ext` | — |
| [`L267`](../../../FieldLean/Analysis/QuadraticExtension.lean#L267) | `norm_eq_zero_imp` | Bottom-up norm non-vanishing: under `NonSquarePos F d`, `a^2 - d * b^2 = 0 → a = 0 ∧ b = 0`. |
| [`L289`](../../../FieldLean/Analysis/QuadraticExtension.lean#L289) | `norm_ne_zero` | — |
| [`L295`](../../../FieldLean/Analysis/QuadraticExtension.lean#L295) | `rad_mul_rad` | — |
| [`L302`](../../../FieldLean/Analysis/QuadraticExtension.lean#L302) | `norm_mul` | — |
| [`L348`](../../../FieldLean/Analysis/QuadraticExtension.lean#L348) | `conj_mul` | Galois conjugation automorphism `conj (u * v) = conj u * conj v` on `QuadExt F d`. |
| [`L1128`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1128) | `QuadExt.rad_pos` | — |
| [`L1139`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1139) | `QuadExt.sq_rad` | — |
| [`L1337`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1337) | `nat_non_sq_two` | Zero-axiom 2-adic parity descent: `p^2 ≠ 2 * q^2` for all `p, q : Nat` with `0 < q`. |
| [`L1357`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1357) | `nat_non_sq_three` | Zero-axiom mod-3 descent: `p^2 ≠ 3 * q^2` for all `p, q : Nat` with `0 < q`. |
| [`L1408`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1408) | `nat_non_sq_five` | Zero-axiom mod-5 descent: `p^2 ≠ 5 * q^2` for all `p, q : Nat` with `0 < q`. |
| [`L1512`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1512) | `sqrt2_pos` | — |
| [`L1513`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1513) | `sqrt3_pos` | — |
| [`L1514`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1514) | `sqrt5_pos` | — |
| [`L1516`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1516) | `sqrt2_sq` | — |
| [`L1520`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1520) | `sqrt3_sq` | — |
| [`L1524`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1524) | `sqrt5_sq` | — |
| [`L1531`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1531) | `goldenPhi_sq` | — |
| [`L1560`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1560) | `one_lt_goldenPhi` | — |
| [`L1595`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1595) | `unit_circle_45` | — |
| [`L1609`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1609) | `unit_circle_30` | — |
| [`L1624`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1624) | `cos72_minimal_poly` | — |
| [`L1672`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1672) | `wilkinson_exact_match` | Exact quarter-wave impedance match identity: `Z_arm^2 = 2 * R₀^2`. |
| [`L1678`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1678) | `wilkinson_exact_ratio` | Exact Wilkinson ratio identity for nonzero port impedance `R₀`: `Z_arm^2 / R₀ = 2 * R₀`. |
| [`L1688`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1688) | `pt_dimer_345_witness` | — |
| [`L1694`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1694) | `pt_dimer_sqrt2_witness` | — |
| [`L1702`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1702) | `pt_dimer_sqrt5_witness` | — |
| [`L1710`](../../../FieldLean/Analysis/QuadraticExtension.lean#L1710) | `pt_dimer_strict_dominance` | — |
