# `FieldLean.Core.Meta.SetoidSIP`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Core/Meta/SetoidSIP.lean`](../../../FieldLean/Core/Meta/SetoidSIP.lean)
- **Verified Metrics:** `404` lines · `6` public theorems · `0` private theorems · `37` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.Core.Meta.SetoidSIP — Zero-Axiom Setoid Ambient Base & Constructive Structure Identity Foundational `Init`-only layer for universal constructive mathematics (`0` kernel axioms, `0` `simp`): 1. `SetoidCarrier`: unifies discrete types (`DiscreteSetoid`, `=`) and continuum/quotient systems (`≈`). 2. `QuotientSetoid`, `SubSetoid`, `KerSetoid`, and…

## Public Zero-Axiom Theorems (`6`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L310`](../../../FieldLean/Core/Meta/SetoidSIP.lean#L310) | `transport_forall_iff` | **Rule 5a (`transport_forall_iff`)**: Universal theorems transfer 100% bidirectionally across `SetoidIso`. |
| [`L317`](../../../FieldLean/Core/Meta/SetoidSIP.lean#L317) | `transport_exists_iff` | **Rule 5b (`transport_exists_iff`)**: Existential theorems transfer 100% bidirectionally across `SetoidIso`. |
| [`L339`](../../../FieldLean/Core/Meta/SetoidSIP.lean#L339) | `transport_forall_exists_iff` | **Rule 5c (`transport_forall_exists_iff`)**: Alternating two-quantifier `∀ x, ∃ y, R(x, y)` theorems (e.g., inverse existence, Bezout, limits, path lifting)… |
| [`L379`](../../../FieldLean/Core/Meta/SetoidSIP.lean#L379) | `partialSetoidOp_transport_spec` | Round-trip coherence of transported `PartialSetoidOp` evaluation across `SetoidIso`. |
| [`L391`](../../../FieldLean/Core/Meta/SetoidSIP.lean#L391) | `uIte_pos` | Zero-axiom constructive `if-then-else` positive branch reduction (`0 propext`). |
| [`L398`](../../../FieldLean/Core/Meta/SetoidSIP.lean#L398) | `uIte_neg` | Zero-axiom constructive `if-then-else` negative branch reduction (`0 propext`). |
