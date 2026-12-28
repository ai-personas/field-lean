# `FieldLean.Analysis.RationalModel`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/RationalModel.lean`](../../../FieldLean/Analysis/RationalModel.lean)
- **Verified Metrics:** `2,008` lines · `33` public theorems · `60` private theorems · `15` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Section 1: Literal `3` Helpers for `[OrderedField F]` (Inheriting `OfNat F 3` from `OrderedAndFiniteFields`)

## Public Zero-Axiom Theorems (`33`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L13`](../../../FieldLean/Analysis/RationalModel.lean#L13) | `orderedField_three_eq` | — |
| [`L42`](../../../FieldLean/Analysis/RationalModel.lean#L42) | `shared_891_fl_nat_mul_left_cancel` | — |
| [`L65`](../../../FieldLean/Analysis/RationalModel.lean#L65) | `shared_602_fl_nat_mul_right_cancel` | — |
| [`L69`](../../../FieldLean/Analysis/RationalModel.lean#L69) | `shared_428_fl_nat_succ_sub_succ` | — |
| [`L251`](../../../FieldLean/Analysis/RationalModel.lean#L251) | `shared_884_fl_nat_div_add_mod` | — |
| [`L294`](../../../FieldLean/Analysis/RationalModel.lean#L294) | `shared_165_fl_nat_sub_eq_zero_of_le` | — |
| [`L308`](../../../FieldLean/Analysis/RationalModel.lean#L308) | `shared_988_fl_int_subNatNat_eq_iff` | — |
| [`L421`](../../../FieldLean/Analysis/RationalModel.lean#L421) | `shared_227_fl_int_subNatNat_neg` | — |
| [`L455`](../../../FieldLean/Analysis/RationalModel.lean#L455) | `shared_359_fl_int_zero_mul` | — |
| [`L466`](../../../FieldLean/Analysis/RationalModel.lean#L466) | `shared_683_fl_int_natAbs_mul` | — |
| [`L864`](../../../FieldLean/Analysis/RationalModel.lean#L864) | `flGcd_dvd_iff` | — |
| [`L867`](../../../FieldLean/Analysis/RationalModel.lean#L867) | `flGcd_dvd_left` | — |
| [`L870`](../../../FieldLean/Analysis/RationalModel.lean#L870) | `flGcd_dvd_right` | — |
| [`L873`](../../../FieldLean/Analysis/RationalModel.lean#L873) | `fl_dvd_flGcd` | — |
| [`L876`](../../../FieldLean/Analysis/RationalModel.lean#L876) | `flGcd_pos_of_pos_right` | — |
| [`L958`](../../../FieldLean/Analysis/RationalModel.lean#L958) | `flGcd_div_eq_one` | — |
| [`L1006`](../../../FieldLean/Analysis/RationalModel.lean#L1006) | `ext` | — |
| [`L1019`](../../../FieldLean/Analysis/RationalModel.lean#L1019) | `eq_of_cross_mul` | — |
| [`L1058`](../../../FieldLean/Analysis/RationalModel.lean#L1058) | `eq_iff_cross_mul` | — |
| [`L1079`](../../../FieldLean/Analysis/RationalModel.lean#L1079) | `mkRat_cross_mul` | — |
| [`L1093`](../../../FieldLean/Analysis/RationalModel.lean#L1093) | `eq_mkRat_of_cross_mul` | — |
| [`L1112`](../../../FieldLean/Analysis/RationalModel.lean#L1112) | `mkRat_eq_mkRat` | — |
| [`L1855`](../../../FieldLean/Analysis/RationalModel.lean#L1855) | `field_lean_rat_zero_lt_one_third` | — |
| [`L1887`](../../../FieldLean/Analysis/RationalModel.lean#L1887) | `field_lean_rat_complex_i_sq` | — |
| [`L1903`](../../../FieldLean/Analysis/RationalModel.lean#L1903) | `field_lean_rat_formOrderedField_ground_witness` | — |
| [`L1913`](../../../FieldLean/Analysis/RationalModel.lean#L1913) | `flGcd_mod_halving` | Fast Euclidean division halving bound: for any `0 < m ≤ n`, `2 * (n % m) < n`. Each Euclidean step with `m ≤ n` therefore reduces the larger argument by more… |
| [`L1941`](../../../FieldLean/Analysis/RationalModel.lean#L1941) | `flGcdAux_eq_of_lt_fuel` | Fuel-independence for `flGcdAux`: once the fuel strictly exceeds `m`, extra fuel does not change the computed GCD. |
| [`L1955`](../../../FieldLean/Analysis/RationalModel.lean#L1955) | `flGcdAux_eq_flGcd_of_gt` | Exact Euclidean two-step termination bound: for `0 < m ≤ n`, after two Euclidean steps the new first argument is strictly less than `n / 2` (i.e.… |
| [`L1959`](../../../FieldLean/Analysis/RationalModel.lean#L1959) | `field_lean_rat_ordered_field_nonvacuous` | — |
| [`L1974`](../../../FieldLean/Analysis/RationalModel.lean#L1974) | `lift01_ring_sub_add_sub_cancel` | — |
| [`L1984`](../../../FieldLean/Analysis/RationalModel.lean#L1984) | `shared_707_ar_nat_mod2` | — |
| [`L1997`](../../../FieldLean/Analysis/RationalModel.lean#L1997) | `shared_942_nat_sub_self_zero` | — |
| [`L2000`](../../../FieldLean/Analysis/RationalModel.lean#L2000) | `z_nat_add_sub_cancel'` | — |
