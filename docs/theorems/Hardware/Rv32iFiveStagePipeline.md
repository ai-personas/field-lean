# `FieldLean.Hardware.Rv32iFiveStagePipeline`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/Rv32iFiveStagePipeline.lean`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean)
- **Verified Metrics:** `3,744` lines · `22` public theorems · `49` private theorems · `43` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean.VerifiedRv32iPipeline — Full 37-Instruction Control-Flow & Memory RV32I 5-Stage Data-Forwarding Pipeline Equivalence Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`, `0 simp`) Burch–Dill flushing equivalence and hardware-drain commit theorem for the full 37-instruction RV32I 5-stage…

## Public Zero-Axiom Theorems (`22`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L161`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L161) | `initForwardPipe_valid` | — |
| [`L614`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L614) | `stepForwardPipe_preserves_data_and_refines_stepPipe` | `ValidForwardDataLatches` is preserved by `stepForwardPipe` under ANY `fetch`, and `stepForwardPipe` refines `stepPipe` on all pipeline stage latches… |
| [`L735`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L735) | `stepForwardPipe_burch_dill_commutes` | **Theorem 2A (1-Cycle Burch–Dill Flushing Commuting Diagram & Exact Cycle-Retirement Conservation)**: For ANY `ValidForwardPipe p` and total instruction… |
| [`L1254`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L1254) | `rv32i_full_control_memory_pipeline_matches_sequential` | **Theorem 2B (Full 37-Instruction Control-Flow & Memory RV32I 5-Stage Pipeline Sequential Equivalence)**: For ANY initial architectural state… |
| [`L1344`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L1344) | `demoControlMemProg_8cycle_validPipe` | — |
| [`L1350`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L1350) | `demoControlMemProg_8cycle_validDataLatches` | — |
| [`L1587`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L1587) | `rv32i_pipeline_linear_forward_progress_no_livelock` | **R1 — Sharp Linear Forward-Progress / Non-Livelock Equivalence Theorem**: Extends `rv32i_full_control_memory_pipeline_matches_sequential` with… |
| [`L1694`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L1694) | `demoResetState_wellFormed` | Concrete constructive witness for `WellFormedRv32iState` (Gate 8). |
| [`L1729`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L1729) | `stepArchRv32i_preserves_wellFormed` | `stepArchRv32i` preserves `WellFormedRv32iState` across all 37 opcodes without needing instruction preconditions. |
| [`L1792`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L1792) | `stepArchAtPc_preserves_wellFormed` | — |
| [`L1842`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L1842) | `stepForwardPipe_preserves_wellFormed_arch` | `stepForwardPipe` preserves `WellFormedRv32iState` on `.arch` under ANY `fetch`. |
| [`L2068`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L2068) | `initMemStagePipe_valid` | — |
| [`L2592`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L2592) | `stepMemStagePipe_burch_dill_commutes` | **R2 — 1-Cycle Burch–Dill Commuting Diagram for the True `MEM`-Stage Pipeline**: `load` reads and `store` writes occur in `EX/MEM` (`MEM` stage), `memWbFwd`… |
| [`L3145`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L3145) | `rv32i_memStage_pipeline_full_state_matches_sequential` | **R2 & R3 — Full-State (`pc` + `regs` + `mem`) Sequential Equivalence for the True `MEM`-Stage Pipeline**: After any `n` active cycles + 5 PC-preserving… |
| [`L3213`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L3213) | `stepMemStagePipe_preserves_wellFormed_arch` | `stepMemStagePipe` preserves `WellFormedRv32iState` on `.arch` under ANY `fetch` (`R6`). |
| [`L3375`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L3375) | `fence_is_nop_checked_and_pipe` | `FENCE` executes as an exact architectural/pipeline NOP preserving `.regs` and `.mem`. |
| [`L3382`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L3382) | `checkedSysPipe_trap_halts_permanently` | Halting property: once `trapLatch` is set, `stepCheckedSysPipe` performs zero further mutations. |
| [`L3400`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L3400) | `rv32i_checked_40inst_pipeline_trap_and_commit_sound` | **R4 — 40-Instruction Checked RV32I Trap & Commit Soundness**: 1. Every trap raised by `stepArchRv32iChecked` or `IALIGN = 32` (`checkTargetAlign`) latches… |
| [`L3479`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L3479) | `rv32i_binary_imem_decoded_pipeline_matches_sequential` | — |
| [`L3697`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L3697) | `demoBinaryImem_decodes_pc0` | — |
| [`L3712`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L3712) | `demoBinaryImem_decodes_pc12` | — |
| [`L3732`](../../../FieldLean/Hardware/Rv32iFiveStagePipeline.lean#L3732) | `demoControlMemProg_8cycle_exact_outcome` | **R7 — Concrete Witness Exact Outcome Certificate**: Certifies that after 8 active cycles + 5 drain cycles on `demoControlMemProg`: - `pn.stalls = 1`… |
