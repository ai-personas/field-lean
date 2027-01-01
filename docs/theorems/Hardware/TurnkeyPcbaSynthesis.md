# `FieldLean.Hardware.TurnkeyPcbaSynthesis`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/TurnkeyPcbaSynthesis.lean`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean)
- **Verified Metrics:** `1,596` lines · `14` public theorems · `3` private theorems · `35` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Turnkey PCBA Categorical Non-Congruence Obstruction & Global Cost-Optimal BOM Solver Continuation of `TurnkeyPcbaSynthesisCore` (`0` axioms): proves the scalar turnkey cost non-congruence obstruction & Setoid resolution (`TKP-S5`), global turnkey cost optimality across all 4 hardware families (`TKP-S6`), lexicographic string distinctness & submodular…

## Public Zero-Axiom Theorems (`14`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L30`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L30) | `turnkeyCost_scalar_noncongruence_obstruction_and_setoid_resolution` | **Theorem TKP-S5 (`turnkeyCost_scalar_noncongruence_obstruction_and_setoid_resolution`)**: 1. **Scalar Non-Congruence Obstruction**: Two distinct Extended… |
| [`L48`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L48) | `homographicRegulator_rat_5v_buck_nominal` | Concrete `FieldLeanRat` instantiation of `regulatorVout` for an `800 mV = 4/5 V` reference regulator with `R_top = 21 kΩ` and `R_bot = 4 kΩ`… |
| [`L325`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L325) | `list_mem_insert_second` | — |
| [`L390`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L390) | `mem_filter_pred` | — |
| [`L409`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L409) | `filter_mem_of_mem_pred` | — |
| [`L434`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L434) | `synthesizeBoardSchematic_sound_and_globally_cost_optimal` | **Theorem TKP-S6 (`synthesizeBoardSchematic_sound_and_globally_cost_optimal`)**: For **every** declarative hardware requirement `spec : BoardRequirementSpec`… |
| [`L555`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L555) | `strLexLtBool_irrefl_and_trans_asymm` | `strLexLtBool` is irreflexive, transitive, asymmetric, and certifies strict distinctness (`0` axioms). |
| [`L617`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L617) | `sorted_adjacent_strLexLt_certifies_allDistinctStr` | `O(N log N)` bottom-up merge sort + `O(N)` adjacent strict lexicographic pass certifies `allDistinctStr xs = true` (`0` axioms). |
| [`L821`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L821) | `sorted_adjacent_natLt_certifies_allDistinctNat` | `O(N log N)` bottom-up merge sort + `O(N)` adjacent strict `<` pass certifies `allDistinctNat xs = true` (`0` axioms). |
| [`L1054`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L1054) | `flatMap_early_guard_factorization_equivalence` | **Theorem TKP-S9 (`flatMap_early_guard_factorization_equivalence`)**: Zero-axiom combinatorial early-guard factorization & necessary-precondition pullback… |
| [`L1193`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L1193) | `argMin_branch_and_bound_pruning_invariance` | **Theorem TKP-S10 (`argMin_branch_and_bound_pruning_invariance`)**: Zero-axiom Branch-and-Bound Cost Pruning & Lazy Feasibility ArgMin Invariance Theorem (`0`… |
| [`L1317`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L1317) | `submodular_stage_pareto_dominance_pruning_soundness` | **Theorem TKP-S11 (`submodular_stage_pareto_dominance_pruning_soundness`)**: Zero-axiom Submodular Stagewise Pareto-Dominance Pruning Soundness Theorem (`0`… |
| [`L1570`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L1570) | `automatic_power_topology_and_tolerance_tier_witnesses` | **Theorem TKP-S7 (`automatic_power_topology_and_tolerance_tier_witnesses`)**: Kernel-verified (`0` axioms) proof that from pure functional requirements alone… |
| [`L1586`](../../../FieldLean/Hardware/TurnkeyPcbaSynthesis.lean#L1586) | `automatic_afe_composite_and_digital_timer_witnesses` | **Theorem TKP-S8 (`automatic_afe_composite_and_digital_timer_witnesses`)**: Kernel-verified (`0` axioms) proof that all remaining board families… |
