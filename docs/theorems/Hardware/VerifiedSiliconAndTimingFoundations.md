# `FieldLean.Hardware.VerifiedSiliconAndTimingFoundations`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/VerifiedSiliconAndTimingFoundations.lean`](../../../FieldLean/Hardware/VerifiedSiliconAndTimingFoundations.lean)
- **Verified Metrics:** `1,806` lines · `6` public theorems · `24` private theorems · `21` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Verified Silicon Pipeline Hazard Invariants & VLSI Timing Closure Foundations Zero-axiom (`0` axioms) formal verification uniting processor microarchitecture and VLSI clock-tree and static-timing closure: 1. **RV32I Five-Stage Pipeline Interlock Refractory Bound, `x0` Isolation & Cycle Decomposition**:

## Public Zero-Axiom Theorems (`6`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L42`](../../../FieldLean/Hardware/VerifiedSiliconAndTimingFoundations.lean#L42) | `stepForwardPipe_nonload_zero_stall_and_interlock_refractory` | Zero-stall non-load bypass and single-cycle load-use interlock two-cycle refractory bound. |
| [`L169`](../../../FieldLean/Hardware/VerifiedSiliconAndTimingFoundations.lean#L169) | `rv32i_x0_hardwired_zero_forwarding_invariance` | Hardwired-zero (`x0`) bypass multiplexer isolation and arbitrary-stream invariance. |
| [`L325`](../../../FieldLean/Hardware/VerifiedSiliconAndTimingFoundations.lean#L325) | `rv32i_pipeline_retirement_bubble_fill_cycle_decomposition` | In-order `WB`-retirement, bubble-penalty, and pipeline-fill exact cycle decomposition theorem. |
| [`L1196`](../../../FieldLean/Hardware/VerifiedSiliconAndTimingFoundations.lean#L1196) | `balanced_htree_elmore_delay_monotone` | Balanced H-tree distributed RC Elmore delay monotonicity and exact affine sink-load linearity. |
| [`L1518`](../../../FieldLean/Hardware/VerifiedSiliconAndTimingFoundations.lean#L1518) | `retiming_register_shift_preserves_cycle_sum` | Leiserson–Saxe register-shift cycle-sum invariance and tropical `UTrop Nat` path-delay subadditivity. |
| [`L1707`](../../../FieldLean/Hardware/VerifiedSiliconAndTimingFoundations.lean#L1707) | `tropical_critical_path_slack_preservation_and_htree_elmore_monotonicity` | Tropical critical-path arrival-time slack preservation and balanced H-tree Elmore delay monotonicity. |
