# `FieldLean.Analysis.RationalModel`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/RationalModel.lean`](../../../FieldLean/Analysis/RationalModel.lean)
- **Verified Metrics:** `2,008` lines · `33` public theorems · `60` private theorems · `15` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Section 1: Literal `3` Helpers for `[OrderedField F]` (Inheriting `OfNat F 3` from `OrderedAndFiniteFields`)

## Public Zero-Axiom Theorems (`33`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L12`](../../../FieldLean/Analysis/RationalModel.lean#L12) | `orderedField_three_eq` | — |
| [`L41`](../../../FieldLean/Analysis/RationalModel.lean#L41) | `shared_891_fl_nat_mul_left_cancel` | — |
| [`L64`](../../../FieldLean/Analysis/RationalModel.lean#L64) | `shared_602_fl_nat_mul_right_cancel` | — |
| [`L68`](../../../FieldLean/Analysis/RationalModel.lean#L68) | `shared_428_fl_nat_succ_sub_succ` | — |
| [`L250`](../../../FieldLean/Analysis/RationalModel.lean#L250) | `shared_884_fl_nat_div_add_mod` | — |
| [`L293`](../../../FieldLean/Analysis/RationalModel.lean#L293) | `shared_165_fl_nat_sub_eq_zero_of_le` | — |
| [`L307`](../../../FieldLean/Analysis/RationalModel.lean#L307) | `shared_988_fl_int_subNatNat_eq_iff` | — |
| [`L420`](../../../FieldLean/Analysis/RationalModel.lean#L420) | `shared_227_fl_int_subNatNat_neg` | — |
| [`L454`](../../../FieldLean/Analysis/RationalModel.lean#L454) | `shared_359_fl_int_zero_mul` | — |
| [`L465`](../../../FieldLean/Analysis/RationalModel.lean#L465) | `shared_683_fl_int_natAbs_mul` | — |
| [`L863`](../../../FieldLean/Analysis/RationalModel.lean#L863) | `flGcd_dvd_iff` | — |
| [`L866`](../../../FieldLean/Analysis/RationalModel.lean#L866) | `flGcd_dvd_left` | — |
| [`L869`](../../../FieldLean/Analysis/RationalModel.lean#L869) | `flGcd_dvd_right` | — |
| [`L872`](../../../FieldLean/Analysis/RationalModel.lean#L872) | `fl_dvd_flGcd` | — |
| [`L875`](../../../FieldLean/Analysis/RationalModel.lean#L875) | `flGcd_pos_of_pos_right` | — |
| [`L957`](../../../FieldLean/Analysis/RationalModel.lean#L957) | `flGcd_div_eq_one` | — |
| [`L1005`](../../../FieldLean/Analysis/RationalModel.lean#L1005) | `ext` | — |
| [`L1018`](../../../FieldLean/Analysis/RationalModel.lean#L1018) | `eq_of_cross_mul` | — |
| [`L1057`](../../../FieldLean/Analysis/RationalModel.lean#L1057) | `eq_iff_cross_mul` | — |
| [`L1078`](../../../FieldLean/Analysis/RationalModel.lean#L1078) | `mkRat_cross_mul` | — |
| [`L1092`](../../../FieldLean/Analysis/RationalModel.lean#L1092) | `eq_mkRat_of_cross_mul` | — |
| [`L1111`](../../../FieldLean/Analysis/RationalModel.lean#L1111) | `mkRat_eq_mkRat` | — |
| [`L1854`](../../../FieldLean/Analysis/RationalModel.lean#L1854) | `field_lean_rat_zero_lt_one_third` | — |
| [`L1886`](../../../FieldLean/Analysis/RationalModel.lean#L1886) | `field_lean_rat_complex_i_sq` | — |
| [`L1902`](../../../FieldLean/Analysis/RationalModel.lean#L1902) | `field_lean_rat_formOrderedField_ground_witness` | — |
| [`L1912`](../../../FieldLean/Analysis/RationalModel.lean#L1912) | `flGcd_mod_halving` | Fast Euclidean division halving bound: for any `0 < m ≤ n`, `2 * (n % m) < n`. Each Euclidean step with `m ≤ n` therefore reduces the larger argument by more… |
| [`L1940`](../../../FieldLean/Analysis/RationalModel.lean#L1940) | `flGcdAux_eq_of_lt_fuel` | Fuel-independence for `flGcdAux`: once the fuel strictly exceeds `m`, extra fuel does not change the computed GCD. |
| [`L1954`](../../../FieldLean/Analysis/RationalModel.lean#L1954) | `flGcdAux_eq_flGcd_of_gt` | Exact Euclidean two-step termination bound: for `0 < m ≤ n`, after two Euclidean steps the new first argument is strictly less than `n / 2` (i.e.… |
| [`L1958`](../../../FieldLean/Analysis/RationalModel.lean#L1958) | `field_lean_rat_ordered_field_nonvacuous` | — |
| [`L1974`](../../../FieldLean/Analysis/RationalModel.lean#L1974) | `lift01_ring_sub_add_sub_cancel` | — |
| [`L1984`](../../../FieldLean/Analysis/RationalModel.lean#L1984) | `shared_707_ar_nat_mod2` | — |
| [`L1997`](../../../FieldLean/Analysis/RationalModel.lean#L1997) | `shared_942_nat_sub_self_zero` | — |
| [`L2000`](../../../FieldLean/Analysis/RationalModel.lean#L2000) | `z_nat_add_sub_cancel'` | — |
