# `FieldLean.Analysis.RationalModel`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/RationalModel.lean`](../../../FieldLean/Analysis/RationalModel.lean)
- **Verified Metrics:** `2,411` lines · `22` public theorems · `103` private theorems · `15` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Section 1: Missing `OfNat F (nat_lit 3)` Instance for `[OrderedField F]`

## Public Zero-Axiom Theorems (`22`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L15`](../../../FieldLean/Analysis/RationalModel.lean#L15) | `orderedField_three_eq` | — |
| [`L18`](../../../FieldLean/Analysis/RationalModel.lean#L18) | `orderedField_three_pos` | — |
| [`L32`](../../../FieldLean/Analysis/RationalModel.lean#L32) | `orderedField_three_ne_zero` | — |
| [`L1301`](../../../FieldLean/Analysis/RationalModel.lean#L1301) | `flGcd_dvd_iff` | — |
| [`L1304`](../../../FieldLean/Analysis/RationalModel.lean#L1304) | `flGcd_dvd_left` | — |
| [`L1307`](../../../FieldLean/Analysis/RationalModel.lean#L1307) | `flGcd_dvd_right` | — |
| [`L1310`](../../../FieldLean/Analysis/RationalModel.lean#L1310) | `fl_dvd_flGcd` | — |
| [`L1313`](../../../FieldLean/Analysis/RationalModel.lean#L1313) | `flGcd_pos_of_pos_right` | — |
| [`L1395`](../../../FieldLean/Analysis/RationalModel.lean#L1395) | `flGcd_div_eq_one` | — |
| [`L1443`](../../../FieldLean/Analysis/RationalModel.lean#L1443) | `ext` | — |
| [`L1456`](../../../FieldLean/Analysis/RationalModel.lean#L1456) | `eq_of_cross_mul` | — |
| [`L1495`](../../../FieldLean/Analysis/RationalModel.lean#L1495) | `eq_iff_cross_mul` | — |
| [`L1516`](../../../FieldLean/Analysis/RationalModel.lean#L1516) | `mkRat_cross_mul` | — |
| [`L1530`](../../../FieldLean/Analysis/RationalModel.lean#L1530) | `eq_mkRat_of_cross_mul` | — |
| [`L1549`](../../../FieldLean/Analysis/RationalModel.lean#L1549) | `mkRat_eq_mkRat` | — |
| [`L2292`](../../../FieldLean/Analysis/RationalModel.lean#L2292) | `field_lean_rat_zero_lt_one_third` | — |
| [`L2324`](../../../FieldLean/Analysis/RationalModel.lean#L2324) | `field_lean_rat_complex_i_sq` | — |
| [`L2340`](../../../FieldLean/Analysis/RationalModel.lean#L2340) | `field_lean_rat_formOrderedField_ground_witness` | — |
| [`L2350`](../../../FieldLean/Analysis/RationalModel.lean#L2350) | `flGcd_mod_halving` | Fast Euclidean division halving bound: for any `0 < m ≤ n`, `2 * (n % m) < n`. Each Euclidean step with `m ≤ n` therefore reduces the larger argument by more… |
| [`L2378`](../../../FieldLean/Analysis/RationalModel.lean#L2378) | `flGcdAux_eq_of_lt_fuel` | Fuel-independence for `flGcdAux`: once the fuel strictly exceeds `m`, extra fuel does not change the computed GCD. |
| [`L2392`](../../../FieldLean/Analysis/RationalModel.lean#L2392) | `flGcdAux_eq_flGcd_of_gt` | Exact Euclidean two-step termination bound: for `0 < m ≤ n`, after two Euclidean steps the new first argument is strictly less than `n / 2` (i.e.… |
| [`L2396`](../../../FieldLean/Analysis/RationalModel.lean#L2396) | `field_lean_rat_ordered_field_nonvacuous` | — |
