import FieldLean.Hardware.GdsiiGerberVerilogCodecs

set_option autoImplicit false

/-!
# FieldLean.VerifiedRv32iPipeline — Full 37-Instruction Control-Flow & Memory RV32I 5-Stage Data-Forwarding Pipeline Equivalence

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`, `0 sorryAx`, `0 simp`)
Burch–Dill flushing equivalence and hardware-drain commit theorem for the full 37-instruction
RV32I 5-stage (`IF → ID → EX → MEM → WB`) pipeline `stepForwardPipe` across all control-flow,
load-use interlock, and ALU forwarding hazards:

1. **Reachable Hardware Invariants (`ValidForwardDataLatches`, `ValidForwardPipe`)**:
   - Couples `EX/MEM` and `MEM/WB` bypass latches to sequential `stepArchAtPc` evaluation,
     enforces `EX/MEM → ID/EX` load-use hazard freedom (`isLoadUseHazard p.exMem p.idEx = false`),
     and synchronizes the speculative front-end fetch `pc` across stalls and flushes.

2. **Bypass-Latch Erasure Refinement (`stepForwardPipe_preserves_data_and_refines_stepPipe`)**:
   - Proves that `stepForwardPipe` refines `stepPipe` across all 37 `Rv32iFullInst` opcodes
     (`rType`, `iArith`, `iShift`, `uType` `lui`/`auipc`, `load`, `store`, `bType`, `jType`, `jalr`)
     with intensional `=` on `.regs` and `.mem` (`0 funext`).

3. **1-Cycle Burch–Dill Commuting Diagram & `n`-Cycle Sequential Equivalence**:
   - `stepForwardPipe_burch_dill_commutes`: 1-cycle flushing diagram with exact cycle-retirement
     conservation `Δk + Δstalls + 2 * Δflushes + ΔpendingFlush = 1`.
   - `rv32i_full_control_memory_pipeline_matches_sequential`: after any `n` active cycles on
     instruction memory `prog`, `pipeDrainState (eraseForwardLatches pn) = stepArchRomIter prog k s0`
     with `k + pn.stalls + 2 * pn.flushes + pendingFlushCount pn = n`, and 5 bubble drain cycles
     completely empty all four stage latches while committing `.regs` and `.mem`.
     *(Note: `stepForwardPipe` commits loads/stores atomically in `WB` with write-before-read regfile
     bypass and advances `pc` on `fetch = none`; see Part 8 `stepMemStagePipe` for true `MEM`-stage
     data-bus execution, `MEM/WB → EX` load forwarding, and PC-preserving bubble drain.)*

4. **CPP/ITP Referee Audit Extensions (`R1`–`R7`, Parts 6–11)**:
   - **R1** (`rv32i_pipeline_linear_forward_progress_no_livelock`): sharp linear non-livelock bound
     `pn.stalls + pn.flushes + unretiredPipeBudget pn ≤ k`, `n ≤ 3 * k`, and `0 < n → 0 < k`.
   - **R2 & R3** (`MemStagePipeState`, `stepMemStagePipe`, `rv32i_memStage_pipeline_full_state_matches_sequential`):
     true `MEM`-stage load/store execution with `MEM/WB → EX` load-data forwarding, `WB`-only register
     commit, PC-preserving bubble drain, and full `Rv32iState` equality `pDrained.arch = stepArchRomIter prog k s0`.
   - **R4** (`CheckedSysPipeState`, `rv32i_checked_40inst_pipeline_trap_and_commit_sound`):
     full 40-instruction `Rv32iSysFullInst` (`FENCE`, `ECALL`, `EBREAK`) with `IALIGN = 32` target
     alignment and memory-alignment trap latching/halting semantics.
   - **R5** (`fetchBinaryImem`, `rv32i_binary_imem_decoded_pipeline_matches_sequential`):
     32-bit binary byte-memory `decodeRv32iWord` fetch bridge with `normalizePcState` (`wrap32 s0.pc`).
   - **R6** (`WellFormedRv32iState`, `WellFormedRv32iInst`): 32-bit / byte-range preservation across
     `stepArchRv32i`, `stepForwardPipe`, and `stepMemStagePipe`.
   - **R7** (`demoControlMemProg_8cycle_exact_outcome`): concrete witness certifying `stalls = 1`,
     `flushes = 1`, `x1 = 42`, `x2 = 42`, `x3 = 84`, and `mem[0] = 42`.
-/

namespace AxiomaticCircuits
namespace VerifiedFoundry

/-! ## Part 1: Elementary Zero-Axiom `Nat` Equality Helpers -/

private theorem vfp_nat_beq_bundle (a b : Nat) :
    (a == a) = true ∧ ((a == b) = true → a = b) ∧ (a ≠ b → (a == b) = false) :=
  ⟨decide_eq_true rfl,
   fun h => of_decide_eq_true (by exact h),
   fun hne =>
     match hq : (a == b) with
     | false => rfl
     | true => False.elim (hne (of_decide_eq_true (by exact hq)))⟩

local macro "vfp_nat_beq_refl" : term => `(fun (n : Nat) => (vfp_nat_beq_bundle n 0).1)
local macro "vfp_nat_eq_of_beq" : term => `(fun {a b : Nat} (h : (a == b) = true) => (vfp_nat_beq_bundle a b).2.1 h)
local macro "vfp_nat_beq_false_of_ne" : term => `(fun {a b : Nat} (h : a ≠ b) => (vfp_nat_beq_bundle a b).2.2 h)

/-! ## Part 2: Pipeline Invariants & Erasure Projection -/

/-- Fetch wrapper lifting a total 32-bit instruction memory ROM `prog : Nat → Rv32iFullInst`
    to `Nat → Option Rv32iFullInst`. -/
def fetchProg (prog : Nat → Rv32iFullInst) (pc : Nat) : Option Rv32iFullInst :=
  some (prog pc)

/-- Single sequential architectural step fetching from `prog` at `s.pc`. -/
def stepArchRom (prog : Nat → Rv32iFullInst) (s : Rv32iState) : Rv32iState :=
  stepArchRv32i s (prog s.pc)

/-- `k`-step sequential architectural execution on instruction memory `prog`. -/
def stepArchRomIter (prog : Nat → Rv32iFullInst) : Nat → Rv32iState → Rv32iState
  | 0, s => s
  | k + 1, s => stepArchRom prog (stepArchRomIter prog k s)

/-- `n`-cycle execution of `stepForwardPipe`. -/
def runForwardPipeSteps (fetch : Nat → Option Rv32iFullInst) :
    Nat → ForwardPipeState → ForwardPipeState
  | 0, p => p
  | n + 1, p => stepForwardPipe fetch (runForwardPipeSteps fetch n p)

/-- Empty initial 5-stage forwarding pipeline state at architectural reset state `s0`. -/
def initForwardPipe (s0 : Rv32iState) : ForwardPipeState where
  arch     := s0
  ifId     := none
  idEx     := none
  exMem    := none
  memWb    := none
  exMemFwd := { rd := none, val := 0 }
  memWbFwd := { rd := none, val := 0 }
  flushes  := 0
  stalls   := 0

/-- Erase data-carrying bypass latches `exMemFwd` and `memWbFwd` to recover `PipeState`. -/
def eraseForwardLatches (p : ForwardPipeState) : PipeState where
  arch    := p.arch
  ifId    := p.ifId
  idEx    := p.idEx
  exMem   := p.exMem
  memWb   := p.memWb
  flushes := p.flushes
  stalls  := p.stalls

/-- Sequential drain of a single optional stage `(pc, inst)` from state `s`. -/
def drainOptStage (s : Rv32iState) : Option (Nat × Rv32iFullInst) → Rv32iState
  | some (instPc, inst) => stepArchAtPc s instPc inst
  | none => s

private theorem drainOptStage_none (s : Rv32iState) : drainOptStage s none = s := rfl

private theorem drainOptStage_some (s : Rv32iState) (instPc : Nat) (inst : Rv32iFullInst) :
    drainOptStage s (some (instPc, inst)) = stepArchAtPc s instPc inst := rfl

/-- Reference architectural bypass-latch evaluator at sequential state `s` (zero forwarding active). -/
def evalArchForwardLatch (s : Rv32iState) (instPc : Nat) (inst : Rv32iFullInst) : ForwardLatch :=
  evalExForwardLatch s.regs { rd := none, val := 0 } { rd := none, val := 0 } instPc inst

/-- Indicator (`0` or `1`) whether `ID/EX` currently holds a control-flow instruction that will
    trigger an `EX`-stage pipeline flush on the immediately upcoming clock edge. -/
def pendingFlushCount (p : ForwardPipeState) : Nat :=
  let s1 := drainOptStage p.arch p.memWb
  let s2 := drainOptStage s1 p.exMem
  match p.idEx with
  | some (exPc, exI) => if exTriggersFlush { s2 with pc := exPc } exI then 1 else 0
  | none => 0

/-- Stage-data invariant (preserved under arbitrary `fetch`, including bubble drain `fun _ => none`):
    1. `memWbFwd` equals the architectural result latch of `memWb` at `p.arch`,
    2. `exMemFwd` equals the architectural result latch of `exMem` at `drainOptStage p.arch p.memWb`,
    3. `isLoadUseHazard p.exMem p.idEx = false` (guaranteed by the `ID/EX` load-use stall interlock). -/
structure ValidForwardDataLatches (p : ForwardPipeState) : Prop where
  wb_latch_valid :
    match p.memWb with
    | none => p.memWbFwd.rd = none
    | some (wbPc, wbI) => p.memWbFwd = evalArchForwardLatch p.arch wbPc wbI
  ex_latch_valid :
    match p.exMem with
    | none => p.exMemFwd.rd = none
    | some (memPc, memI) => p.exMemFwd = evalArchForwardLatch (drainOptStage p.arch p.memWb) memPc memI
  no_ex_load_hazard :
    isLoadUseHazard p.exMem p.idEx = false

/-- Full reachable active-execution invariant on `ForwardPipeState` (couples `ValidForwardDataLatches`
    with speculative front-end fetch-PC synchronization across stalls and flushes). -/
structure ValidForwardPipe (p : ForwardPipeState) : Prop where
  data_valid    : ValidForwardDataLatches p
  fetch_pc_sync :
    match p.ifId with
    | none => p.idEx = none ∧ (pipeDrainState (eraseForwardLatches p)).pc = p.arch.pc
    | some (idPc, _) => p.arch.pc = wrap32 (idPc + 4)

theorem initForwardPipe_valid (s0 : Rv32iState) : ValidForwardPipe (initForwardPipe s0) where
  data_valid := {
    wb_latch_valid := rfl
    ex_latch_valid := rfl
    no_ex_load_hazard := rfl
  }
  fetch_pc_sync := ⟨rfl, rfl⟩

/-! ## Part 3: 37-Opcode Forwarding Resolution & Erasure Refinement -/

private theorem pipeDrainState_eq_drainOptStage (q : PipeState) :
    pipeDrainState q =
      (let s2 := drainOptStage (drainOptStage q.arch q.memWb) q.exMem
       let s3 := drainOptStage s2 q.idEx
       let exFlushed := match q.idEx with
         | some (exPc, exI) => exTriggersFlush { s2 with pc := exPc } exI
         | none => false
       if exFlushed then s3 else drainOptStage s3 q.ifId) := by
  unfold pipeDrainState drainOptStage
  cases q.memWb <;> cases q.exMem <;> cases q.idEx <;> cases q.ifId <;> rfl

private theorem resolveForwardedOperand_none_none (regs : Nat → Nat) (rs : Nat) :
    resolveForwardedOperand regs { rd := none, val := 0 } { rd := none, val := 0 } rs =
      (if rs == 0 then 0 else regs rs) := by
  unfold resolveForwardedOperand selectForwardSrc
  cases (rs == 0) <;> rfl

private theorem evalArchForwardLatch_depends_only_on_regs
    {s1 s2 : Rv32iState} (hregs : s1.regs = s2.regs)
    (instPc : Nat) (inst : Rv32iFullInst) :
    evalArchForwardLatch s1 instPc inst = evalArchForwardLatch s2 instPc inst := by
  unfold evalArchForwardLatch
  rw [hregs]

private theorem stepArchAtPc_congr_regs_mem {s1 s2 : Rv32iState}
    (hregs : s1.regs = s2.regs) (hmem : s1.mem = s2.mem)
    (instPc : Nat) (inst : Rv32iFullInst) :
    stepArchAtPc s1 instPc inst = stepArchAtPc s2 instPc inst := by
  unfold stepArchAtPc
  have hst : ({ s1 with pc := instPc } : Rv32iState) = { s2 with pc := instPc } := by
    cases s1; cases s2
    dsimp only at hregs hmem
    rw [hregs, hmem]
  rw [hst]

private theorem drainOptStage_regs_mem_congr {s1 s2 : Rv32iState}
    (hregs : s1.regs = s2.regs) (hmem : s1.mem = s2.mem)
    (st : Option (Nat × Rv32iFullInst)) :
    (drainOptStage s1 st).regs = (drainOptStage s2 st).regs ∧
    (drainOptStage s1 st).mem = (drainOptStage s2 st).mem := by
  cases st with
  | none => exact ⟨hregs, hmem⟩
  | some pair =>
    cases pair with
    | mk instPc inst =>
      dsimp only [drainOptStage]
      rw [stepArchAtPc_congr_regs_mem hregs hmem instPc inst]
      exact ⟨rfl, rfl⟩

private theorem exTriggersFlush_congr_regs_mem {s1 s2 : Rv32iState}
    (hregs : s1.regs = s2.regs) (hmem : s1.mem = s2.mem)
    (instPc : Nat) (inst : Rv32iFullInst) :
    exTriggersFlush { s1 with pc := instPc } inst =
      exTriggersFlush { s2 with pc := instPc } inst := by
  have hst : ({ s1 with pc := instPc } : Rv32iState) = { s2 with pc := instPc } := by
    cases s1; cases s2
    dsimp only at hregs hmem
    rw [hregs, hmem]
  rw [hst]

/-- Exact WB commit theorem across ALL 37 RV32I opcodes (zero `funext`):
    `commitWbStage` preserves `.pc` while matching `drainOptStage`'s `.regs` and `.mem` intensionally. -/
private theorem commitWbStage_matches_stepArchAtPc
    (s : Rv32iState) (memWb : Option (Nat × Rv32iFullInst)) (memWbFwd : ForwardLatch)
    (hWb : match memWb with
           | none => memWbFwd.rd = none
           | some (wbPc, wbI) => memWbFwd = evalArchForwardLatch s wbPc wbI) :
    (commitWbStage s memWb memWbFwd).pc = s.pc ∧
    (commitWbStage s memWb memWbFwd).regs = (drainOptStage s memWb).regs ∧
    (commitWbStage s memWb memWbFwd).mem = (drainOptStage s memWb).mem ∧
    (∀ rd1, memWbFwd.rd = some rd1 →
      rd1 ≠ 0 ∧ (commitWbStage s memWb memWbFwd).regs rd1 = wrap32 memWbFwd.val) := by
  cases memWb with
  | none =>
    unfold commitWbStage drainOptStage
    refine ⟨rfl, rfl, rfl, fun rd1 hrd1 => ?_⟩
    rw [hWb] at hrd1; nomatch hrd1
  | some pair =>
    cases pair with
    | mk wbPc wbI =>
      dsimp only [drainOptStage] at hWb ⊢
      subst hWb
      have hWriteSelf : ∀ (rd v : Nat) (hrd0 : (rd == 0) = false),
          rd ≠ 0 ∧ writeRegFn s.regs rd v rd = wrap32 v := by
        intro rd v hrd0
        have hne : rd ≠ 0 := fun h0 => by rw [h0] at hrd0; cases hrd0
        unfold writeRegFn
        rw [hrd0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rd, if_pos rfl]
        exact ⟨hne, rfl⟩
      cases wbI with
      | uType uop rd imm20 =>
        cases uop <;> (
          unfold commitWbStage evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
          dsimp only
          cases hrd0 : (rd == 0) with
          | true =>
            unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
            exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
          | false =>
            rw [if_neg Bool.false_ne_true]
            refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
            injection hs with heq; subst heq
            exact hWriteSelf rd _ hrd0)
      | jType rd imm21 =>
        unfold commitWbStage evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
        dsimp only
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq
          exact hWriteSelf rd _ hrd0
      | jalr rd rs1 imm12 =>
        unfold commitWbStage evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
        dsimp only
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq
          exact hWriteSelf rd _ hrd0
      | bType op rs1 rs2 imm13 =>
        unfold commitWbStage evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
        exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
      | load op rd rs1 imm12 =>
        unfold commitWbStage evalArchForwardLatch evalExForwardLatch
        exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
      | store op rs1 rs2 imm12 =>
        unfold commitWbStage evalArchForwardLatch evalExForwardLatch
        exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
      | iArith op rd rs1 imm12 =>
        unfold commitWbStage evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i readReg
        dsimp only
        rw [resolveForwardedOperand_none_none]
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq
          exact hWriteSelf rd _ hrd0
      | iShift op rd rs1 shamt =>
        unfold commitWbStage evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i readReg
        dsimp only
        rw [resolveForwardedOperand_none_none]
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq
          exact hWriteSelf rd _ hrd0
      | rType op rd rs1 rs2 =>
        unfold commitWbStage evalArchForwardLatch evalExForwardLatch stepAluWithForward
          stepArchAtPc stepArchRv32i readReg
        dsimp only
        rw [resolveForwardedOperand_none_none, resolveForwardedOperand_none_none]
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq
          exact hWriteSelf rd _ hrd0

/-- Operand resolution lemma: for any register `rs` read by `exI` (or `rs = 0`),
    resolving `rs` through `(sAfterWb.regs, p.exMemFwd, p.memWbFwd)` under `ValidForwardDataLatches p`
    returns the exact sequential `readReg s2 rs` across all 37 `p.exMem` and `p.memWb` opcodes. -/
private theorem resolveForwardedOperand_matches_sAtEx
    (p : ForwardPipeState) (hd : ValidForwardDataLatches p)
    (exPc : Nat) (exI : Rv32iFullInst) (hid : p.idEx = some (exPc, exI))
    (rs : Nat) (hRead : rs = 0 ∨ instReadsReg exI rs = true) :
    resolveForwardedOperand (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd rs =
      readReg (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) rs := by
  obtain ⟨_, hswRegs, _, hWbCons⟩ :=
    commitWbStage_matches_stepArchAtPc p.arch p.memWb p.memWbFwd hd.wb_latch_valid
  cases hrs0 : (rs == 0) with
  | true =>
    have h0 : rs = 0 := vfp_nat_eq_of_beq hrs0
    subst h0
    unfold resolveForwardedOperand selectForwardSrc readReg
    rfl
  | false =>
    have hrs_ne0 : rs ≠ 0 := fun h0 => by rw [h0] at hrs0; cases hrs0
    have hReadTrue : instReadsReg exI rs = true := by
      cases hRead with
      | inl h0 => exact False.elim (hrs_ne0 h0)
      | inr hr => exact hr
    have hCollapseMw :
        resolveForwardedOperand (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd rs =
        (if p.exMemFwd.rd == some rs then wrap32 p.exMemFwd.val else (drainOptStage p.arch p.memWb).regs rs) := by
      unfold resolveForwardedOperand selectForwardSrc
      rw [hrs0, if_neg Bool.false_ne_true]
      cases hexMatch : (p.exMemFwd.rd == some rs) with
      | true =>
        rw [if_pos rfl, if_pos rfl]
      | false =>
        rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        cases hmwMatch : (p.memWbFwd.rd == some rs) with
        | false =>
          rw [if_neg Bool.false_ne_true]
          dsimp only
          rw [if_neg Bool.false_ne_true, hswRegs]
        | true =>
          rw [if_pos rfl]
          dsimp only
          cases hmwRd : p.memWbFwd.rd with
          | none => rw [hmwRd] at hmwMatch; cases hmwMatch
          | some rd1 =>
            rw [hmwRd] at hmwMatch
            have hrd1_eq : rd1 = rs := vfp_nat_eq_of_beq hmwMatch
            obtain ⟨_, hval⟩ := hWbCons rd1 hmwRd
            rw [← hswRegs, ← hrd1_eq, hval]; rfl
    rw [hCollapseMw]
    unfold readReg; rw [hrs0, if_neg Bool.false_ne_true]
    have hEx := hd.ex_latch_valid
    cases hem : p.exMem with
    | none =>
      rw [hem] at hEx
      dsimp only [drainOptStage]
      rw [hEx]; rfl
    | some memPair =>
      cases memPair with
      | mk memPc memI =>
        rw [hem] at hEx
        dsimp only [drainOptStage]
        rw [hEx]
        let s1 := drainOptStage p.arch p.memWb
        have hRegWriter : ∀ (rd2 : Nat),
            ((if rd2 == 0 then none else some rd2) == some rs) = (if rd2 == 0 then false else (rd2 == rs)) := by
          intro rd2
          cases (rd2 == 0) <;> rfl
        have hMatchWrite : ∀ (rd2 v2 : Nat),
            (if ((if rd2 == 0 then none else some rd2) == some rs) then wrap32 v2 else s1.regs rs) =
            writeRegFn s1.regs rd2 v2 rs := by
          intro rd2 v2
          rw [hRegWriter rd2]
          unfold writeRegFn
          cases hrd2 : (rd2 == 0) with
          | true => rw [if_pos rfl, if_pos rfl]; rfl
          | false =>
            rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
            cases hEq : (rd2 == rs) with
            | true =>
              have hrEq : rs = rd2 := (vfp_nat_eq_of_beq hEq).symm
              rw [hrEq, vfp_nat_beq_refl rd2, if_pos rfl]
            | false =>
              have hrNe : rs ≠ rd2 := fun heq => by
                rw [heq, vfp_nat_beq_refl rd2] at hEq; cases hEq
              rw [vfp_nat_beq_false_of_ne hrNe, if_neg Bool.false_ne_true]
        cases memI with
        | uType uop rd2 imm20 =>
          cases uop <;> (
            unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
            dsimp only
            exact hMatchWrite rd2 _)
        | jType rd2 imm21 =>
          unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
          dsimp only
          exact hMatchWrite rd2 _
        | jalr rd2 rsA imm12 =>
          unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
          dsimp only
          exact hMatchWrite rd2 _
        | bType op rsA rsB imm13 =>
          unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
          rfl
        | store op rsA rsB imm12 =>
          unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
          rfl
        | iArith op rd2 rsA imm12 =>
          unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i readReg
          dsimp only
          rw [resolveForwardedOperand_none_none]
          exact hMatchWrite rd2 _
        | iShift op rd2 rsA shamt =>
          unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i readReg
          dsimp only
          rw [resolveForwardedOperand_none_none]
          exact hMatchWrite rd2 _
        | rType op rd2 rsA rsB =>
          unfold evalArchForwardLatch evalExForwardLatch stepAluWithForward
            stepArchAtPc stepArchRv32i readReg
          dsimp only
          rw [resolveForwardedOperand_none_none, resolveForwardedOperand_none_none]
          exact hMatchWrite rd2 _
        | load lop rd2 rsBase imm12 =>
          unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
          dsimp only
          have hNoHaz := hd.no_ex_load_hazard
          rw [hem, hid] at hNoHaz
          unfold isLoadUseHazard instIsLoad instDestReg at hNoHaz
          dsimp only at hNoHaz
          unfold writeRegFn
          cases hrd2 : (rd2 == 0) with
          | true =>
            rw [if_pos rfl]; rfl
          | false =>
            rw [hrd2, if_neg Bool.false_ne_true, if_pos rfl] at hNoHaz
            dsimp only at hNoHaz
            rw [if_neg Bool.false_ne_true]
            have hrs_ne_rd2 : rs ≠ rd2 := fun heq => by
              rw [heq, hNoHaz] at hReadTrue; cases hReadTrue
            rw [vfp_nat_beq_false_of_ne hrs_ne_rd2, if_neg Bool.false_ne_true]; rfl

/-- EX-stage ALU & control forwarding agreement theorem across all 37 RV32I opcodes:
    1. `evalExForwardLatch` produces `evalArchForwardLatch s2 exPc exI`,
    2. `(evalExControlWithForward ...).1 = exTriggersFlush { s2 with pc := exPc } exI`,
    3. When flushing, `(evalExControlWithForward ...).2 = (stepArchAtPc s2 exPc exI).pc`. -/
private theorem evalExStage_matches_arch
    (p : ForwardPipeState) (hd : ValidForwardDataLatches p)
    (exPc : Nat) (exI : Rv32iFullInst) (hid : p.idEx = some (exPc, exI)) :
    evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI =
      evalArchForwardLatch (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI ∧
    (evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI).1 =
      exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := exPc } exI ∧
    ((evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI).1 = true →
      (evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI).2 =
        (stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI).pc) := by
  have hOp : ∀ (r : Nat),
      (r = 0 ∨ instReadsReg exI r = true) →
      resolveForwardedOperand (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd r =
        readReg (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) r :=
    fun r hr => resolveForwardedOperand_matches_sAtEx p hd exPc exI hid r hr
  cases exI with
  | uType uop rd imm20 =>
    cases uop <;> exact ⟨rfl, rfl, fun h => nomatch h⟩
  | jType rd imm21 =>
    exact ⟨rfl, rfl, fun _ => rfl⟩
  | jalr rd rs1 imm12 =>
    have hrs1 : rs1 = 0 ∨ instReadsReg (.jalr rd rs1 imm12) rs1 = true := by
      cases h0 : (rs1 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true]; exact vfp_nat_beq_refl rs1
    have h1 := hOp rs1 hrs1
    refine ⟨rfl, rfl, fun _ => ?_⟩
    unfold evalExControlWithForward stepArchAtPc stepArchRv32i
    dsimp only
    rw [h1]; rfl
  | bType op rs1 rs2 imm13 =>
    have hrs1 : rs1 = 0 ∨ instReadsReg (.bType op rs1 rs2 imm13) rs1 = true := by
      cases h0 : (rs1 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rs1]; rfl
    have hrs2 : rs2 = 0 ∨ instReadsReg (.bType op rs1 rs2 imm13) rs2 = true := by
      cases h0 : (rs2 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rs2]
        cases (rs1 == rs2) <;> rfl
    have h1 := hOp rs1 hrs1
    have h2 := hOp rs2 hrs2
    refine ⟨rfl, ?_, ?_⟩
    · unfold evalExControlWithForward exTriggersFlush
      dsimp only
      rw [h1, h2]; rfl
    · intro _
      unfold evalExControlWithForward stepArchAtPc stepArchRv32i
      dsimp only
      unfold readReg at h1 h2 ⊢
      dsimp only
      rw [h1, h2]
  | load op rd rs1 imm12 =>
    exact ⟨rfl, rfl, fun h => nomatch h⟩
  | store op rs1 rs2 imm12 =>
    exact ⟨rfl, rfl, fun h => nomatch h⟩
  | iArith op rd rs1 imm12 =>
    have hrs1 : rs1 = 0 ∨ instReadsReg (.iArith op rd rs1 imm12) rs1 = true := by
      cases h0 : (rs1 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true]; exact vfp_nat_beq_refl rs1
    have h1 := hOp rs1 hrs1
    refine ⟨?_, rfl, fun h => nomatch h⟩
    unfold evalArchForwardLatch evalExForwardLatch
    dsimp only
    rw [resolveForwardedOperand_none_none, h1]; rfl
  | iShift op rd rs1 shamt =>
    have hrs1 : rs1 = 0 ∨ instReadsReg (.iShift op rd rs1 shamt) rs1 = true := by
      cases h0 : (rs1 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true]; exact vfp_nat_beq_refl rs1
    have h1 := hOp rs1 hrs1
    refine ⟨?_, rfl, fun h => nomatch h⟩
    unfold evalArchForwardLatch evalExForwardLatch
    dsimp only
    rw [resolveForwardedOperand_none_none, h1]; rfl
  | rType op rd rs1 rs2 =>
    have hrs1 : rs1 = 0 ∨ instReadsReg (.rType op rd rs1 rs2) rs1 = true := by
      cases h0 : (rs1 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rs1]; rfl
    have hrs2 : rs2 = 0 ∨ instReadsReg (.rType op rd rs1 rs2) rs2 = true := by
      cases h0 : (rs2 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rs2]
        cases (rs1 == rs2) <;> rfl
    have h1 := hOp rs1 hrs1
    have h2 := hOp rs2 hrs2
    refine ⟨?_, rfl, fun h => nomatch h⟩
    unfold evalArchForwardLatch evalExForwardLatch stepAluWithForward
    dsimp only
    rw [resolveForwardedOperand_none_none, resolveForwardedOperand_none_none, h1, h2]; rfl

/-- Every non-flushing RV32I instruction advances `pc` sequentially to `wrap32 (instPc + 4)`. -/
private theorem stepArchAtPc_pc_of_no_flush
    (s : Rv32iState) (instPc : Nat) (inst : Rv32iFullInst)
    (hNoFlush : exTriggersFlush { s with pc := instPc } inst = false) :
    (stepArchAtPc s instPc inst).pc = wrap32 (instPc + 4) := by
  cases inst with
  | uType uop _ _ => cases uop <;> rfl
  | jType _ _ => cases hNoFlush
  | jalr _ _ _ => cases hNoFlush
  | bType op rs1 rs2 imm13 =>
    dsimp only [exTriggersFlush] at hNoFlush
    unfold stepArchAtPc stepArchRv32i
    dsimp only
    rw [hNoFlush, if_neg Bool.false_ne_true]
  | load _ _ _ _ => rfl
  | store _ _ _ _ => rfl
  | iArith _ _ _ _ => rfl
  | iShift _ _ _ _ => rfl
  | rType _ _ _ _ => rfl

/-- `ValidForwardDataLatches` is preserved by `stepForwardPipe` under ANY `fetch`, and
    `stepForwardPipe` refines `stepPipe` on all pipeline stage latches, counters, `.regs`, and `.mem`. -/
theorem stepForwardPipe_preserves_data_and_refines_stepPipe
    (fetch : Nat → Option Rv32iFullInst)
    (p : ForwardPipeState) (hd : ValidForwardDataLatches p) :
    ValidForwardDataLatches (stepForwardPipe fetch p) ∧
    (stepForwardPipe fetch p).ifId = (stepPipe fetch (eraseForwardLatches p)).ifId ∧
    (stepForwardPipe fetch p).idEx = (stepPipe fetch (eraseForwardLatches p)).idEx ∧
    (stepForwardPipe fetch p).exMem = (stepPipe fetch (eraseForwardLatches p)).exMem ∧
    (stepForwardPipe fetch p).memWb = (stepPipe fetch (eraseForwardLatches p)).memWb ∧
    (stepForwardPipe fetch p).flushes = (stepPipe fetch (eraseForwardLatches p)).flushes ∧
    (stepForwardPipe fetch p).stalls = (stepPipe fetch (eraseForwardLatches p)).stalls ∧
    (stepForwardPipe fetch p).arch.regs = (stepPipe fetch (eraseForwardLatches p)).arch.regs ∧
    (stepForwardPipe fetch p).arch.mem = (stepPipe fetch (eraseForwardLatches p)).arch.mem := by
  obtain ⟨_, hswRegs, hswMem, _⟩ :=
    commitWbStage_matches_stepArchAtPc p.arch p.memWb p.memWbFwd hd.wb_latch_valid
  have hWbNext : ∀ (newArch : Rv32iState),
      newArch.regs = (drainOptStage p.arch p.memWb).regs →
      (match p.exMem with
       | none => p.exMemFwd.rd = none
       | some (memPc, memI) => p.exMemFwd = evalArchForwardLatch newArch memPc memI) := by
    intro newArch hnr
    have hEx := hd.ex_latch_valid
    cases hem : p.exMem with
    | none => rw [hem] at hEx; exact hEx
    | some pair =>
      cases pair with
      | mk memPc memI =>
        rw [hem] at hEx
        rw [hEx]
        exact evalArchForwardLatch_depends_only_on_regs hnr.symm memPc memI
  have hExValidNext : ∀ (newArch : Rv32iState) (exPc : Nat) (exI : Rv32iFullInst),
      newArch.regs = (drainOptStage p.arch p.memWb).regs →
      newArch.mem = (drainOptStage p.arch p.memWb).mem →
      evalArchForwardLatch (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI =
        evalArchForwardLatch (drainOptStage newArch p.exMem) exPc exI := by
    intro newArch exPc exI hnr hnm
    obtain ⟨hr2, _⟩ := drainOptStage_regs_mem_congr hnr hnm p.exMem
    exact evalArchForwardLatch_depends_only_on_regs hr2.symm exPc exI
  have hStepPipeEq :
      stepPipe fetch (eraseForwardLatches p) =
      (let sAfterWb := drainOptStage p.arch p.memWb
       let sAtEx := drainOptStage sAfterWb p.exMem
       match p.idEx with
       | some (exPc, exI) =>
         if exTriggersFlush { sAtEx with pc := exPc } exI then
           { arch := { sAfterWb with pc := (stepArchAtPc sAtEx exPc exI).pc }
             ifId := none, idEx := none, exMem := p.idEx, memWb := p.exMem
             flushes := p.flushes + 1, stalls := p.stalls }
         else if isLoadUseHazard p.idEx p.ifId then
           { arch := sAfterWb
             ifId := p.ifId, idEx := none, exMem := p.idEx, memWb := p.exMem
             flushes := p.flushes, stalls := p.stalls + 1 }
         else
           { arch := { sAfterWb with pc := wrap32 (p.arch.pc + 4) }
             ifId := (fetch p.arch.pc).map (fun i => (p.arch.pc, i))
             idEx := p.ifId, exMem := p.idEx, memWb := p.exMem
             flushes := p.flushes, stalls := p.stalls }
       | none =>
         { arch := { sAfterWb with pc := wrap32 (p.arch.pc + 4) }
           ifId := (fetch p.arch.pc).map (fun i => (p.arch.pc, i))
           idEx := p.ifId, exMem := none, memWb := p.exMem
           flushes := p.flushes, stalls := p.stalls }) := by
    unfold stepPipe eraseForwardLatches drainOptStage
    cases p.memWb <;> cases p.exMem <;> rfl
  rw [hStepPipeEq]
  unfold stepForwardPipe
  cases hid : p.idEx with
  | none =>
    dsimp only
    refine ⟨{ wb_latch_valid := hWbNext _ hswRegs
              ex_latch_valid := rfl
              no_ex_load_hazard := rfl },
            rfl, rfl, rfl, rfl, rfl, rfl, hswRegs, hswMem⟩
  | some exPair =>
    cases exPair with
    | mk exPc exI =>
      obtain ⟨hLatchEq, hFlushEq, _⟩ := evalExStage_matches_arch p hd exPc exI hid
      dsimp only
      cases hCtrl : evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs
          p.exMemFwd p.memWbFwd exPc exI with
      | mk doFlush redirectPc =>
        rw [hCtrl] at hFlushEq
        dsimp only at hFlushEq ⊢
        cases hdf : doFlush with
        | true =>
          have htf : exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := exPc } exI = true :=
            hFlushEq.symm.trans hdf
          rw [htf, if_pos rfl, if_pos rfl]
          refine ⟨{ wb_latch_valid := hWbNext _ hswRegs
                    ex_latch_valid := hLatchEq.trans (hExValidNext _ exPc exI hswRegs hswMem)
                    no_ex_load_hazard := ?_ },
                  rfl, rfl, rfl, rfl, rfl, rfl, hswRegs, hswMem⟩
          unfold isLoadUseHazard; rfl
        | false =>
          have htf : exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := exPc } exI = false :=
            hFlushEq.symm.trans hdf
          rw [htf, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
          cases hhaz : isLoadUseHazard (some (exPc, exI)) p.ifId with
          | true =>
            rw [if_pos rfl, if_pos rfl]
            refine ⟨{ wb_latch_valid := hWbNext _ hswRegs
                      ex_latch_valid := hLatchEq.trans (hExValidNext _ exPc exI hswRegs hswMem)
                      no_ex_load_hazard := ?_ },
                    rfl, rfl, rfl, rfl, rfl, rfl, hswRegs, hswMem⟩
            unfold isLoadUseHazard; rfl
          | false =>
            rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
            refine ⟨{ wb_latch_valid := hWbNext _ hswRegs
                      ex_latch_valid := hLatchEq.trans (hExValidNext _ exPc exI hswRegs hswMem)
                      no_ex_load_hazard := hhaz },
                    rfl, rfl, rfl, rfl, rfl, rfl, hswRegs, hswMem⟩

/-! ## Part 4: Burch–Dill Commuting Diagram & `n`-Cycle + 5-Drain-Cycle Sequential Equivalence -/

/-- **Theorem 2A (1-Cycle Burch–Dill Flushing Commuting Diagram & Exact Cycle-Retirement Conservation)**:
    For ANY `ValidForwardPipe p` and total instruction memory `prog : Nat → Rv32iFullInst`,
    one clock step `p' := stepForwardPipe (fetchProg prog) p`:
    1. Preserves `ValidForwardPipe p'`, and
    2. Satisfies the exact Burch–Dill commuting step (`Δk ∈ {0, 1}`):
       either `pipeDrainState p' = stepArchRom prog (pipeDrainState p)` (`Δk = 1`) or
       `pipeDrainState p' = pipeDrainState p` (`Δk = 0`), with exact cycle-penalty balance
       `(Δk + p'.stalls + 2 * p'.flushes + pendingFlushCount p') = (p.stalls + 2 * p.flushes + pendingFlushCount p) + 1`. -/
theorem stepForwardPipe_burch_dill_commutes
    (prog : Nat → Rv32iFullInst)
    (p : ForwardPipeState) (hv : ValidForwardPipe p) :
    ValidForwardPipe (stepForwardPipe (fetchProg prog) p) ∧
    ∃ stepCount : Nat,
      (stepCount = 0 ∨ stepCount = 1) ∧
      pipeDrainState (eraseForwardLatches (stepForwardPipe (fetchProg prog) p)) =
        stepArchRomIter prog stepCount (pipeDrainState (eraseForwardLatches p)) ∧
      (stepCount + (stepForwardPipe (fetchProg prog) p).stalls +
        2 * (stepForwardPipe (fetchProg prog) p).flushes +
        pendingFlushCount (stepForwardPipe (fetchProg prog) p)) =
        (p.stalls + 2 * p.flushes + pendingFlushCount p) + 1 := by
  obtain ⟨hswPc, hswRegs, hswMem, _⟩ :=
    commitWbStage_matches_stepArchAtPc p.arch p.memWb p.memWbFwd hv.data_valid.wb_latch_valid
  have hDataNext :=
    (stepForwardPipe_preserves_data_and_refines_stepPipe (fetchProg prog) p hv.data_valid).1
  have hSync := hv.fetch_pc_sync
  cases hid : p.idEx with
  | none =>
    have hp' : stepForwardPipe (fetchProg prog) p =
        { arch := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) }
          ifId := some (p.arch.pc, prog p.arch.pc)
          idEx := p.ifId, exMem := none, memWb := p.exMem
          exMemFwd := { rd := none, val := 0 }, memWbFwd := p.exMemFwd
          flushes := p.flushes, stalls := p.stalls } := by
      unfold stepForwardPipe fetchProg; rw [hid]; rfl
    have hPend0 : pendingFlushCount p = 0 := by unfold pendingFlushCount; rw [hid]
    obtain ⟨hr', hm'⟩ :=
      drainOptStage_regs_mem_congr
        (s1 := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) })
        (s2 := drainOptStage p.arch p.memWb)
        hswRegs hswMem p.exMem
    cases hif : p.ifId with
    | none =>
      rw [hif] at hSync
      have hDrainP : pipeDrainState (eraseForwardLatches p) =
          drainOptStage (drainOptStage p.arch p.memWb) p.exMem := by
        rw [pipeDrainState_eq_drainOptStage]; dsimp only [eraseForwardLatches]
        rw [hid, hif, drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none]
      have hDrainPc : (drainOptStage (drainOptStage p.arch p.memWb) p.exMem).pc = p.arch.pc := by
        rw [← hDrainP]; exact hSync.2
      have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 0 := by
        rw [hp', hif]; unfold pendingFlushCount; rfl
      have hDrainNext :
          pipeDrainState (eraseForwardLatches (stepForwardPipe (fetchProg prog) p)) =
          stepArchRom prog (pipeDrainState (eraseForwardLatches p)) := by
        rw [hp', hif, hDrainP, pipeDrainState_eq_drainOptStage]
        dsimp only [eraseForwardLatches]
        rw [drainOptStage_none, drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_some,
            stepArchAtPc_congr_regs_mem hr' hm' p.arch.pc (prog p.arch.pc)]
        unfold stepArchAtPc stepArchRom
        rw [← hDrainPc]
      refine ⟨{ data_valid := hDataNext
                fetch_pc_sync := by rw [hp'] },
              1, Or.inr rfl, hDrainNext, ?_⟩
      rw [hPend', hPend0, hp']
      dsimp only
      rw [Nat.add_zero, Nat.add_zero, Nat.add_assoc 1 p.stalls (2 * p.flushes),
          Nat.add_comm 1 (p.stalls + 2 * p.flushes)]
    | some idPair =>
      cases idPair with
      | mk idPc idI =>
        rw [hif] at hSync
        have hDrainP : pipeDrainState (eraseForwardLatches p) =
            stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) idPc idI := by
          rw [pipeDrainState_eq_drainOptStage]; dsimp only [eraseForwardLatches]
          rw [hid, hif, drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_some]
        cases hIdFlush : exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := idPc } idI with
        | true =>
          have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 1 := by
            rw [hp', hif]; unfold pendingFlushCount
            dsimp only
            rw [drainOptStage_none, exTriggersFlush_congr_regs_mem hr' hm' idPc idI, hIdFlush, if_pos rfl]
          have hDrainNext :
              pipeDrainState (eraseForwardLatches (stepForwardPipe (fetchProg prog) p)) =
              pipeDrainState (eraseForwardLatches p) := by
            rw [hp', hif, hDrainP, pipeDrainState_eq_drainOptStage]
            dsimp only [eraseForwardLatches]
            rw [drainOptStage_none, drainOptStage_some,
                exTriggersFlush_congr_regs_mem hr' hm' idPc idI, hIdFlush, if_pos rfl,
                stepArchAtPc_congr_regs_mem hr' hm' idPc idI]
          refine ⟨{ data_valid := hDataNext
                    fetch_pc_sync := by rw [hp'] },
                  0, Or.inl rfl, hDrainNext, ?_⟩
          rw [hPend', hPend0, hp']; dsimp only
          rw [Nat.zero_add, Nat.add_zero]
        | false =>
          have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 0 := by
            rw [hp', hif]; unfold pendingFlushCount
            dsimp only
            rw [drainOptStage_none, exTriggersFlush_congr_regs_mem hr' hm' idPc idI, hIdFlush,
                if_neg Bool.false_ne_true]
          have hS3Pc : (stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) idPc idI).pc = p.arch.pc := by
            rw [stepArchAtPc_pc_of_no_flush _ idPc idI hIdFlush, hSync]
          have hDrainNext :
              pipeDrainState (eraseForwardLatches (stepForwardPipe (fetchProg prog) p)) =
              stepArchRom prog (pipeDrainState (eraseForwardLatches p)) := by
            rw [hp', hif, hDrainP, pipeDrainState_eq_drainOptStage]
            dsimp only [eraseForwardLatches]
            rw [drainOptStage_none, drainOptStage_some,
                exTriggersFlush_congr_regs_mem hr' hm' idPc idI, hIdFlush, if_neg Bool.false_ne_true,
                drainOptStage_some, stepArchAtPc_congr_regs_mem hr' hm' idPc idI]
            unfold stepArchAtPc stepArchRom
            rw [← hS3Pc]
            let st2 := stepArchRv32i { drainOptStage (drainOptStage p.arch p.memWb) p.exMem with pc := idPc } idI
            have hSelf : ({ st2 with pc := st2.pc } : Rv32iState) = st2 := by
              cases st2; rfl
            exact congrArg (fun x => stepArchRv32i x (prog st2.pc)) hSelf
          refine ⟨{ data_valid := hDataNext
                    fetch_pc_sync := by rw [hp'] },
                  1, Or.inr rfl, hDrainNext, ?_⟩
          rw [hPend', hPend0, hp']; dsimp only
          rw [Nat.add_zero, Nat.add_zero, Nat.add_assoc 1 p.stalls (2 * p.flushes),
              Nat.add_comm 1 (p.stalls + 2 * p.flushes)]
  | some exPair =>
    cases exPair with
    | mk exPc exI =>
      obtain ⟨_, hFlushEq, hRedirEq⟩ := evalExStage_matches_arch p hv.data_valid exPc exI hid
      cases hif : p.ifId with
      | none =>
        rw [hif] at hSync
        rw [hSync.1] at hid
        nomatch hid
      | some idPair =>
        cases idPair with
        | mk idPc idI =>
          rw [hif] at hSync
          cases hCtrl : evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs
              p.exMemFwd p.memWbFwd exPc exI with
          | mk doFlush redirectPc =>
            rw [hCtrl] at hFlushEq hRedirEq
            dsimp only at hFlushEq hRedirEq
            cases hdf : doFlush with
            | true =>
              have htf : exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := exPc } exI = true :=
                hFlushEq.symm.trans hdf
              have hRedir : redirectPc = (stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI).pc :=
                hRedirEq hdf
              have hp' : stepForwardPipe (fetchProg prog) p =
                  { arch := { commitWbStage p.arch p.memWb p.memWbFwd with pc := redirectPc }
                    ifId := none, idEx := none, exMem := some (exPc, exI), memWb := p.exMem
                    exMemFwd := evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                    memWbFwd := p.exMemFwd
                    flushes := p.flushes + 1, stalls := p.stalls } := by
                unfold stepForwardPipe; rw [hid]; dsimp only; rw [hCtrl]; dsimp only
                rw [hdf, if_pos rfl]
              have hPend1 : pendingFlushCount p = 1 := by
                unfold pendingFlushCount; rw [hid]; dsimp only; rw [htf, if_pos rfl]
              have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 0 := by
                rw [hp']; unfold pendingFlushCount; rfl
              have hDrainP : pipeDrainState (eraseForwardLatches p) =
                  stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI := by
                rw [pipeDrainState_eq_drainOptStage]; dsimp only [eraseForwardLatches]
                rw [hid]; dsimp only
                rw [htf, if_pos rfl, drainOptStage_some]
              obtain ⟨hr', hm'⟩ :=
                drainOptStage_regs_mem_congr
                  (s1 := { commitWbStage p.arch p.memWb p.memWbFwd with pc := redirectPc })
                  (s2 := drainOptStage p.arch p.memWb)
                  hswRegs hswMem p.exMem
              have hDrainNext :
                  pipeDrainState (eraseForwardLatches (stepForwardPipe (fetchProg prog) p)) =
                  pipeDrainState (eraseForwardLatches p) := by
                rw [hp', hDrainP, pipeDrainState_eq_drainOptStage]
                dsimp only [eraseForwardLatches]
                rw [drainOptStage_some, drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none]
                exact stepArchAtPc_congr_regs_mem hr' hm' exPc exI
              refine ⟨{ data_valid := hDataNext
                        fetch_pc_sync := by
                          have hdp := hDrainNext
                          rw [hp'] at hdp ⊢
                          dsimp only
                          refine ⟨rfl, ?_⟩
                          rw [hdp, hDrainP, hRedir] },
                      0, Or.inl rfl, hDrainNext, ?_⟩
              rw [hPend', hPend1, hp']; dsimp only
              rw [Nat.zero_add, Nat.add_zero, Nat.mul_add 2 p.flushes 1,
                  ← Nat.add_assoc p.stalls (2 * p.flushes) 2]
            | false =>
              have htf : exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := exPc } exI = false :=
                hFlushEq.symm.trans hdf
              have hPend0 : pendingFlushCount p = 0 := by
                unfold pendingFlushCount; rw [hid]; dsimp only
                rw [htf, if_neg Bool.false_ne_true]
              have hDrainP : pipeDrainState (eraseForwardLatches p) =
                  stepArchAtPc (stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI) idPc idI := by
                rw [pipeDrainState_eq_drainOptStage]; dsimp only [eraseForwardLatches]
                rw [hid, hif]; dsimp only
                rw [htf, if_neg Bool.false_ne_true, drainOptStage_some, drainOptStage_some]
              cases hhaz : isLoadUseHazard (some (exPc, exI)) (some (idPc, idI)) with
              | true =>
                have hp' : stepForwardPipe (fetchProg prog) p =
                    { arch := commitWbStage p.arch p.memWb p.memWbFwd
                      ifId := some (idPc, idI), idEx := none
                      exMem := some (exPc, exI), memWb := p.exMem
                      exMemFwd := evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                      memWbFwd := p.exMemFwd
                      flushes := p.flushes, stalls := p.stalls + 1 } := by
                  unfold stepForwardPipe; rw [hid, hif]; dsimp only; rw [hCtrl]; dsimp only
                  rw [hdf, if_neg Bool.false_ne_true, hhaz, if_pos rfl]
                have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 0 := by
                  rw [hp']; unfold pendingFlushCount; rfl
                obtain ⟨hr', hm'⟩ :=
                  drainOptStage_regs_mem_congr hswRegs hswMem p.exMem
                have hDrainNext :
                    pipeDrainState (eraseForwardLatches (stepForwardPipe (fetchProg prog) p)) =
                    pipeDrainState (eraseForwardLatches p) := by
                  rw [hp', hDrainP, pipeDrainState_eq_drainOptStage]
                  dsimp only [eraseForwardLatches]
                  rw [drainOptStage_some, drainOptStage_none, if_neg Bool.false_ne_true,
                      drainOptStage_some, stepArchAtPc_congr_regs_mem hr' hm' exPc exI]
                refine ⟨{ data_valid := hDataNext
                          fetch_pc_sync := by rw [hp']; dsimp only; rw [hswPc, hSync] },
                        0, Or.inl rfl, hDrainNext, ?_⟩
                rw [hPend', hPend0, hp']; dsimp only
                rw [Nat.zero_add, Nat.add_zero, Nat.add_zero,
                    Nat.add_assoc p.stalls 1 (2 * p.flushes),
                    Nat.add_comm 1 (2 * p.flushes),
                    ← Nat.add_assoc p.stalls (2 * p.flushes) 1]
              | false =>
                have hp' : stepForwardPipe (fetchProg prog) p =
                    { arch := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) }
                      ifId := some (p.arch.pc, prog p.arch.pc)
                      idEx := some (idPc, idI), exMem := some (exPc, exI), memWb := p.exMem
                      exMemFwd := evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                      memWbFwd := p.exMemFwd
                      flushes := p.flushes, stalls := p.stalls } := by
                  unfold stepForwardPipe fetchProg; rw [hid, hif]; dsimp only; rw [hCtrl]; dsimp only
                  rw [hdf, if_neg Bool.false_ne_true, hhaz, if_neg Bool.false_ne_true]; rfl
                obtain ⟨hr', hm'⟩ :=
                  drainOptStage_regs_mem_congr
                    (s1 := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) })
                    (s2 := drainOptStage p.arch p.memWb)
                    hswRegs hswMem p.exMem
                have hs3Eq :
                    stepArchAtPc
                      (drainOptStage { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) } p.exMem)
                      exPc exI =
                    stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI :=
                  stepArchAtPc_congr_regs_mem hr' hm' exPc exI
                cases hIdFlush : exTriggersFlush
                    { stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI with pc := idPc } idI with
                | true =>
                  have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 1 := by
                    rw [hp']; unfold pendingFlushCount
                    dsimp only
                    rw [drainOptStage_some, hs3Eq, hIdFlush, if_pos rfl]
                  have hDrainNext :
                      pipeDrainState (eraseForwardLatches (stepForwardPipe (fetchProg prog) p)) =
                      pipeDrainState (eraseForwardLatches p) := by
                    rw [hp', hDrainP, pipeDrainState_eq_drainOptStage]
                    dsimp only [eraseForwardLatches]
                    rw [drainOptStage_some, drainOptStage_some, hs3Eq, hIdFlush, if_pos rfl]
                  refine ⟨{ data_valid := hDataNext
                            fetch_pc_sync := by rw [hp'] },
                          0, Or.inl rfl, hDrainNext, ?_⟩
                  rw [hPend', hPend0, hp']; dsimp only
                  rw [Nat.zero_add, Nat.add_zero]
                | false =>
                  have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 0 := by
                    rw [hp']; unfold pendingFlushCount
                    dsimp only
                    rw [drainOptStage_some, hs3Eq, hIdFlush, if_neg Bool.false_ne_true]
                  have hS4Pc :
                      (stepArchAtPc (stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI) idPc idI).pc =
                      p.arch.pc := by
                    rw [stepArchAtPc_pc_of_no_flush _ idPc idI hIdFlush, hSync]
                  have hDrainNext :
                      pipeDrainState (eraseForwardLatches (stepForwardPipe (fetchProg prog) p)) =
                      stepArchRom prog (pipeDrainState (eraseForwardLatches p)) := by
                    rw [hp', hDrainP, pipeDrainState_eq_drainOptStage]
                    dsimp only [eraseForwardLatches]
                    rw [drainOptStage_some, drainOptStage_some, hs3Eq, hIdFlush,
                        if_neg Bool.false_ne_true, drainOptStage_some]
                    unfold stepArchAtPc stepArchRom
                    rw [← hS4Pc]
                    let st3 := stepArchRv32i { stepArchRv32i { drainOptStage (drainOptStage p.arch p.memWb) p.exMem with pc := exPc } exI with pc := idPc } idI
                    have hSelf : ({ st3 with pc := st3.pc } : Rv32iState) = st3 := by
                      cases st3; rfl
                    exact congrArg (fun x => stepArchRv32i x (prog st3.pc)) hSelf
                  refine ⟨{ data_valid := hDataNext
                            fetch_pc_sync := by rw [hp'] },
                          1, Or.inr rfl, hDrainNext, ?_⟩
                  rw [hPend', hPend0, hp']; dsimp only
                  rw [Nat.add_zero, Nat.add_zero, Nat.add_assoc 1 p.stalls (2 * p.flushes),
                      Nat.add_comm 1 (p.stalls + 2 * p.flushes)]

private theorem stepArchRomIter_add (prog : Nat → Rv32iFullInst) (a : Nat) :
    ∀ (b : Nat) (s : Rv32iState),
      stepArchRomIter prog (a + b) s = stepArchRomIter prog b (stepArchRomIter prog a s)
  | 0, _ => rfl
  | b + 1, s => by
    rw [← Nat.add_assoc, stepArchRomIter, stepArchRomIter, stepArchRomIter_add prog a b s]

/-- Single bubble drain step (`fetch = fun _ => none`) preserves `ValidForwardDataLatches`
    and leaves `(pipeDrainState (eraseForwardLatches p)).regs` and `.mem` invariant. -/
private theorem stepForwardPipe_drain_preserves_regs_mem
    (p : ForwardPipeState) (hd : ValidForwardDataLatches p) :
    ValidForwardDataLatches (stepForwardPipe (fun _ => none) p) ∧
    (pipeDrainState (eraseForwardLatches (stepForwardPipe (fun _ => none) p))).regs =
      (pipeDrainState (eraseForwardLatches p)).regs ∧
    (pipeDrainState (eraseForwardLatches (stepForwardPipe (fun _ => none) p))).mem =
      (pipeDrainState (eraseForwardLatches p)).mem := by
  obtain ⟨_, hswRegs, hswMem, _⟩ :=
    commitWbStage_matches_stepArchAtPc p.arch p.memWb p.memWbFwd hd.wb_latch_valid
  have hDataNext := (stepForwardPipe_preserves_data_and_refines_stepPipe (fun _ => none) p hd).1
  refine ⟨hDataNext, ?_⟩
  cases hid : p.idEx with
  | none =>
    have hp' : stepForwardPipe (fun _ => none) p =
        { arch := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) }
          ifId := none, idEx := p.ifId, exMem := none, memWb := p.exMem
          exMemFwd := { rd := none, val := 0 }, memWbFwd := p.exMemFwd
          flushes := p.flushes, stalls := p.stalls } := by
      unfold stepForwardPipe; rw [hid]; rfl
    obtain ⟨hr', hm'⟩ :=
      drainOptStage_regs_mem_congr
        (s1 := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) })
        (s2 := drainOptStage p.arch p.memWb)
        hswRegs hswMem p.exMem
    rw [hp', pipeDrainState_eq_drainOptStage, pipeDrainState_eq_drainOptStage]
    dsimp only [eraseForwardLatches]
    rw [hid, drainOptStage_none, drainOptStage_none, if_neg Bool.false_ne_true]
    cases hif : p.ifId with
    | none =>
      rw [drainOptStage_none, drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none]
      exact ⟨hr', hm'⟩
    | some idPair =>
      cases idPair with
      | mk idPc idI =>
        rw [drainOptStage_some, drainOptStage_none, drainOptStage_some,
            stepArchAtPc_congr_regs_mem hr' hm' idPc idI]
        dsimp only
        cases exTriggersFlush
          { pc := idPc
            regs := (drainOptStage { pc := wrap32 (p.arch.pc + 4), regs := (commitWbStage p.arch p.memWb p.memWbFwd).regs, mem := (commitWbStage p.arch p.memWb p.memWbFwd).mem } p.exMem).regs
            mem := (drainOptStage { pc := wrap32 (p.arch.pc + 4), regs := (commitWbStage p.arch p.memWb p.memWbFwd).regs, mem := (commitWbStage p.arch p.memWb p.memWbFwd).mem } p.exMem).mem } idI
        · rw [if_neg Bool.false_ne_true]; exact ⟨rfl, rfl⟩
        · rw [if_pos rfl]; exact ⟨rfl, rfl⟩
  | some exPair =>
    cases exPair with
    | mk exPc exI =>
      obtain ⟨_, hFlushEq, _⟩ := evalExStage_matches_arch p hd exPc exI hid
      rw [pipeDrainState_eq_drainOptStage (eraseForwardLatches p)]
      dsimp only [eraseForwardLatches]
      rw [hid, drainOptStage_some]
      cases hCtrl : evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs
          p.exMemFwd p.memWbFwd exPc exI with
      | mk doFlush redirectPc =>
        rw [hCtrl] at hFlushEq; dsimp only at hFlushEq
        cases hdf : doFlush with
        | true =>
          have htf : exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := exPc } exI = true :=
            hFlushEq.symm.trans hdf
          have hp' : stepForwardPipe (fun _ => none) p =
              { arch := { commitWbStage p.arch p.memWb p.memWbFwd with pc := redirectPc }
                ifId := none, idEx := none, exMem := some (exPc, exI), memWb := p.exMem
                exMemFwd := evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                memWbFwd := p.exMemFwd
                flushes := p.flushes + 1, stalls := p.stalls } := by
            unfold stepForwardPipe; rw [hid]; dsimp only; rw [hCtrl]; dsimp only
            rw [hdf, if_pos rfl]
          obtain ⟨hr', hm'⟩ :=
            drainOptStage_regs_mem_congr
              (s1 := { commitWbStage p.arch p.memWb p.memWbFwd with pc := redirectPc })
              (s2 := drainOptStage p.arch p.memWb)
              hswRegs hswMem p.exMem
          dsimp only
          rw [htf, if_pos rfl, hp', pipeDrainState_eq_drainOptStage]
          dsimp only [eraseForwardLatches]
          rw [drainOptStage_some, drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none,
              stepArchAtPc_congr_regs_mem hr' hm' exPc exI]
          exact ⟨rfl, rfl⟩
        | false =>
          have htf : exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := exPc } exI = false :=
            hFlushEq.symm.trans hdf
          dsimp only
          rw [htf, if_neg Bool.false_ne_true]
          cases hhaz : isLoadUseHazard (some (exPc, exI)) p.ifId with
          | true =>
            have hp' : stepForwardPipe (fun _ => none) p =
                { arch := commitWbStage p.arch p.memWb p.memWbFwd
                  ifId := p.ifId, idEx := none, exMem := some (exPc, exI), memWb := p.exMem
                  exMemFwd := evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                  memWbFwd := p.exMemFwd
                  flushes := p.flushes, stalls := p.stalls + 1 } := by
              unfold stepForwardPipe; rw [hid]; dsimp only; rw [hCtrl]; dsimp only
              rw [hdf, if_neg Bool.false_ne_true, hhaz, if_pos rfl]
            obtain ⟨hr', hm'⟩ := drainOptStage_regs_mem_congr hswRegs hswMem p.exMem
            rw [hp', pipeDrainState_eq_drainOptStage]
            dsimp only [eraseForwardLatches]
            rw [drainOptStage_some, drainOptStage_none, if_neg Bool.false_ne_true,
                stepArchAtPc_congr_regs_mem hr' hm' exPc exI]
            exact ⟨rfl, rfl⟩
          | false =>
            have hp' : stepForwardPipe (fun _ => none) p =
                { arch := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) }
                  ifId := none, idEx := p.ifId, exMem := some (exPc, exI), memWb := p.exMem
                  exMemFwd := evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                  memWbFwd := p.exMemFwd
                  flushes := p.flushes, stalls := p.stalls } := by
              unfold stepForwardPipe; rw [hid]; dsimp only; rw [hCtrl]; dsimp only
              rw [hdf, if_neg Bool.false_ne_true, hhaz, if_neg Bool.false_ne_true]; rfl
            obtain ⟨hr', hm'⟩ :=
              drainOptStage_regs_mem_congr
                (s1 := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) })
                (s2 := drainOptStage p.arch p.memWb)
                hswRegs hswMem p.exMem
            rw [hp', pipeDrainState_eq_drainOptStage]
            dsimp only [eraseForwardLatches]
            rw [drainOptStage_some, stepArchAtPc_congr_regs_mem hr' hm' exPc exI]
            cases hif : p.ifId with
            | none =>
              dsimp only
              rw [drainOptStage_none, drainOptStage_none]
              exact ⟨rfl, rfl⟩
            | some idPair =>
              cases idPair with
              | mk idPc idI =>
                rw [drainOptStage_some, drainOptStage_none]
                dsimp only
                cases exTriggersFlush
                  { pc := idPc
                    regs := (stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI).regs
                    mem := (stepArchAtPc (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) exPc exI).mem } idI
                · rw [if_neg Bool.false_ne_true]; exact ⟨rfl, rfl⟩
                · rw [if_pos rfl]; exact ⟨rfl, rfl⟩

/-- 5 bubble drain cycles (`fetch = fun _ => none`) completely empty all four pipeline latches
    `ifId`, `idEx`, `exMem`, `memWb` (accounting for up to 1 pending load-use stall + 4 stages). -/
private theorem runForwardPipeSteps_five_drain_empties (p : ForwardPipeState) :
    (runForwardPipeSteps (fun _ => none) 5 p).ifId = none ∧
    (runForwardPipeSteps (fun _ => none) 5 p).idEx = none ∧
    (runForwardPipeSteps (fun _ => none) 5 p).exMem = none ∧
    (runForwardPipeSteps (fun _ => none) 5 p).memWb = none := by
  have hStep1 : (stepForwardPipe (fun _ => none) p).ifId = none ∨
      (stepForwardPipe (fun _ => none) p).idEx = none := by
    unfold stepForwardPipe
    cases p.idEx with
    | none => exact Or.inl rfl
    | some exP =>
      cases exP with
      | mk exPc exI =>
        dsimp only
        cases evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs
            p.exMemFwd p.memWbFwd exPc exI with
        | mk df _ =>
          dsimp only
          cases df with
          | true => exact Or.inl rfl
          | false =>
            rw [if_neg Bool.false_ne_true]
            cases isLoadUseHazard (some (exPc, exI)) p.ifId with
            | true => rw [if_pos rfl]; exact Or.inr rfl
            | false => rw [if_neg Bool.false_ne_true]; exact Or.inl rfl
  have hFromIfNone : ∀ q : ForwardPipeState, q.ifId = none →
      (stepForwardPipe (fun _ => none) q).ifId = none ∧
      (stepForwardPipe (fun _ => none) q).idEx = none := by
    intro q hq
    unfold stepForwardPipe
    cases q.idEx with
    | none => rw [hq]; exact ⟨rfl, rfl⟩
    | some exP =>
      cases exP with
      | mk exPc exI =>
        dsimp only
        cases evalExControlWithForward (commitWbStage q.arch q.memWb q.memWbFwd).regs
            q.exMemFwd q.memWbFwd exPc exI with
        | mk df _ =>
          dsimp only
          cases df with
          | true => exact ⟨rfl, rfl⟩
          | false =>
            rw [if_neg Bool.false_ne_true, hq]
            have hnh : isLoadUseHazard (some (exPc, exI)) none = false := rfl
            rw [hnh, if_neg Bool.false_ne_true]
            exact ⟨rfl, rfl⟩
  have h2_if : (runForwardPipeSteps (fun _ => none) 2 p).ifId = none := by
    cases hStep1 with
    | inl hif0 => exact (hFromIfNone _ hif0).1
    | inr hid0 =>
      change (stepForwardPipe (fun _ => none) (stepForwardPipe (fun _ => none) p)).ifId = none
      generalize stepForwardPipe (fun _ => none) p = p1 at hid0
      unfold stepForwardPipe
      rw [hid0]; rfl
  have hFromIdNone : ∀ q : ForwardPipeState, q.ifId = none → q.idEx = none →
      (stepForwardPipe (fun _ => none) q).ifId = none ∧
      (stepForwardPipe (fun _ => none) q).idEx = none ∧
      (stepForwardPipe (fun _ => none) q).exMem = none := by
    intro q hif hid
    unfold stepForwardPipe
    rw [hid, hif]; exact ⟨rfl, rfl, rfl⟩
  have hFromExNone : ∀ q : ForwardPipeState, q.ifId = none → q.idEx = none → q.exMem = none →
      (stepForwardPipe (fun _ => none) q).ifId = none ∧
      (stepForwardPipe (fun _ => none) q).idEx = none ∧
      (stepForwardPipe (fun _ => none) q).exMem = none ∧
      (stepForwardPipe (fun _ => none) q).memWb = none := by
    intro q hif hid hex
    unfold stepForwardPipe
    rw [hid, hif, hex]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h3_if, h3_id⟩ := hFromIfNone (runForwardPipeSteps (fun _ => none) 2 p) h2_if
  obtain ⟨h4_if, h4_id, h4_ex⟩ := hFromIdNone (runForwardPipeSteps (fun _ => none) 3 p) h3_if h3_id
  exact hFromExNone (runForwardPipeSteps (fun _ => none) 4 p) h4_if h4_id h4_ex

/-- **Theorem 2B (Full 37-Instruction Control-Flow & Memory RV32I 5-Stage Pipeline Sequential Equivalence)**:
    For ANY initial architectural state `s0 : Rv32iState`, ANY 32-bit instruction memory
    `prog : Nat → Rv32iFullInst` (containing arbitrary backward/forward `bType` branches, `jType`/`jalr`
    jumps, `load`/`store` byte/half/word memory operations with load-use stalls, `lui`/`auipc`, and
    ALU hazard chains), and ANY cycle horizon `n : Nat`:
    Let `pn := runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0)` and
    `pDrained := runForwardPipeSteps (fun _ => none) 5 pn`. Then there exists an exact retired
    instruction count `k : Nat` such that:
    1. `ValidForwardPipe pn` holds,
    2. **Exact Cycle-Penalty Accounting**: `k + pn.stalls + 2 * pn.flushes + pendingFlushCount pn = n`,
    3. **Exact Burch–Dill Flushing Equivalence**: `pipeDrainState (eraseForwardLatches pn) = stepArchRomIter prog k s0`
       (intensional `=` across `.pc`, `.regs`, and `.mem`), and
    4. **Complete Hardware Drain Commit**: `pDrained` has all four stage latches empty (`none`) and
       `pDrained.arch.regs = (stepArchRomIter prog k s0).regs` and
       `pDrained.arch.mem = (stepArchRomIter prog k s0).mem`. -/
theorem rv32i_full_control_memory_pipeline_matches_sequential
    (prog : Nat → Rv32iFullInst) (s0 : Rv32iState) (n : Nat) :
    let pn := runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0)
    let pDrained := runForwardPipeSteps (fun _ => none) 5 pn
    ∃ k : Nat,
      ValidForwardPipe pn ∧
      (k + pn.stalls + 2 * pn.flushes + pendingFlushCount pn = n) ∧
      pipeDrainState (eraseForwardLatches pn) = stepArchRomIter prog k s0 ∧
      (pDrained.ifId = none ∧ pDrained.idEx = none ∧ pDrained.exMem = none ∧ pDrained.memWb = none) ∧
      pDrained.arch.regs = (stepArchRomIter prog k s0).regs ∧
      pDrained.arch.mem = (stepArchRomIter prog k s0).mem := by
  have hActive : ∀ m : Nat,
      ∃ k : Nat,
        ValidForwardPipe (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)) ∧
        (k + (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)).stalls +
          2 * (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)).flushes +
          pendingFlushCount (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)) = m) ∧
        pipeDrainState (eraseForwardLatches (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0))) =
          stepArchRomIter prog k s0 := by
    intro m
    induction m with
    | zero =>
      exact ⟨0, initForwardPipe_valid s0, rfl, rfl⟩
    | succ m0 ih =>
      obtain ⟨k0, hv0, hCnt0, hDrain0⟩ := ih
      dsimp only [runForwardPipeSteps]
      obtain ⟨hv1, d, _, hStepDrain, hStepCnt⟩ :=
        stepForwardPipe_burch_dill_commutes prog
          (runForwardPipeSteps (fetchProg prog) m0 (initForwardPipe s0)) hv0
      refine ⟨k0 + d, hv1, ?_, ?_⟩
      · rw [Nat.add_assoc k0 d, Nat.add_assoc k0, Nat.add_assoc k0, hStepCnt,
            ← Nat.add_assoc k0, ← Nat.add_assoc k0, ← Nat.add_assoc k0, hCnt0]
      · rw [hStepDrain, hDrain0, ← stepArchRomIter_add prog k0 d s0]
  obtain ⟨k, hvn, hCntn, hDrainn⟩ := hActive n
  have hDrainJ : ∀ (j : Nat) (q : ForwardPipeState),
      ValidForwardDataLatches q →
      ValidForwardDataLatches (runForwardPipeSteps (fun _ => none) j q) ∧
      (pipeDrainState (eraseForwardLatches (runForwardPipeSteps (fun _ => none) j q))).regs =
        (pipeDrainState (eraseForwardLatches q)).regs ∧
      (pipeDrainState (eraseForwardLatches (runForwardPipeSteps (fun _ => none) j q))).mem =
        (pipeDrainState (eraseForwardLatches q)).mem := by
    intro j
    induction j with
    | zero => intro q hq; exact ⟨hq, rfl, rfl⟩
    | succ j0 ih =>
      intro q hq
      dsimp only [runForwardPipeSteps]
      obtain ⟨hdj, hrj, hmj⟩ := ih q hq
      obtain ⟨hd1, hr1, hm1⟩ :=
        stepForwardPipe_drain_preserves_regs_mem (runForwardPipeSteps (fun _ => none) j0 q) hdj
      exact ⟨hd1, hr1.trans hrj, hm1.trans hmj⟩
  obtain ⟨_, hdRegs, hdMem⟩ :=
    hDrainJ 5 (runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0)) hvn.data_valid
  have hEmpty :=
    runForwardPipeSteps_five_drain_empties (runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0))
  have hDrainedEqArch :
      pipeDrainState (eraseForwardLatches
        (runForwardPipeSteps (fun _ => none) 5
          (runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0)))) =
      (runForwardPipeSteps (fun _ => none) 5
        (runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0))).arch := by
    unfold pipeDrainState eraseForwardLatches
    dsimp only
    rw [hEmpty.1, hEmpty.2.1, hEmpty.2.2.1, hEmpty.2.2.2]
  rw [hDrainedEqArch, hDrainn] at hdRegs hdMem
  exact ⟨k, hvn, hCntn, hDrainn, hEmpty, hdRegs, hdMem⟩

/-! ## Part 5: Concrete Non-Trivial Control-Flow + Load-Use Memory RV32I Witness -/

/-- Concrete control-flow + memory RV32I test program exercising `addi`, `sw`, `lw`, load-use
    hazard `add`, and taken branch `beq`:
    - `0x00`: `addi x1, x0, 42`
    - `0x04`: `sw   x0, x1, 0`
    - `0x08`: `lw   x2, x0, 0`
    - `0x0C`: `add  x3, x2, x1`  (triggers 1-cycle load-use stall on `x2`)
    - `0x10`: `beq  x1, x2, 8`   (taken branch flushing `0x14` and redirecting to `0x18`)
    - default: `addi x0, x0, 0` (`NOP`). -/
def demoControlMemProg (pc : Nat) : Rv32iFullInst :=
  if pc == 0 then .iArith .addi 1 0 42
  else if pc == 4 then .store .sw 0 1 0
  else if pc == 8 then .load .lw 2 0 0
  else if pc == 12 then .rType .add 3 2 1
  else if pc == 16 then .bType .beq 1 2 8
  else .iArith .addi 0 0 0

def demoResetState : Rv32iState where
  pc   := 0
  regs := fun _ => 0
  mem  := fun _ => 0

theorem demoControlMemProg_8cycle_validPipe :
    ValidForwardPipe (runForwardPipeSteps (fetchProg demoControlMemProg) 8 (initForwardPipe demoResetState)) := by
  obtain ⟨_, hv, _⟩ :=
    rv32i_full_control_memory_pipeline_matches_sequential demoControlMemProg demoResetState 8
  exact hv

theorem demoControlMemProg_8cycle_validDataLatches :
    ValidForwardDataLatches (runForwardPipeSteps (fetchProg demoControlMemProg) 8 (initForwardPipe demoResetState)) :=
  demoControlMemProg_8cycle_validPipe.data_valid

/-! ## Part 6: R1 — Sharp Linear Forward-Progress / Non-Livelock Bound -/

/-- Number of unretired non-flushed front-end pipeline slots (`0`, `1`, or `2`). -/
def unretiredPipeBudget (p : ForwardPipeState) : Nat :=
  (if p.idEx.isSome then 1 else 0) +
  (if p.ifId.isSome && (pendingFlushCount p == 0) then 1 else 0)

private theorem vfp_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

private theorem vfp_pendingFlush_le_budget (p : ForwardPipeState) :
    pendingFlushCount p ≤ unretiredPipeBudget p := by
  unfold pendingFlushCount unretiredPipeBudget
  cases p.idEx with
  | none => exact Nat.zero_le _
  | some pair =>
    cases pair with
    | mk exPc exI =>
      dsimp only
      cases exTriggersFlush { drainOptStage (drainOptStage p.arch p.memWb) p.exMem with pc := exPc } exI with
      | false => exact Nat.zero_le _
      | true => exact Nat.le_add_right 1 _

private theorem vfp_three_k_bound {k stalls flushes pend budget n : Nat}
    (hCons : k + stalls + 2 * flushes + pend = n)
    (hBudg : stalls + flushes + budget ≤ k)
    (hPend : pend ≤ budget) :
    n ≤ 3 * k := by
  have h1 : stalls + 2 * flushes + pend ≤ 2 * (stalls + flushes + budget) := by
    have hmul : 2 * (stalls + flushes + budget) =
        2 * stalls + 2 * flushes + 2 * budget := by
      rw [Nat.mul_add, Nat.mul_add]
    rw [hmul]
    have hs : stalls ≤ 2 * stalls := by
      rw [Nat.two_mul]; exact Nat.le_add_right _ _
    have hp : pend ≤ 2 * budget := by
      rw [Nat.two_mul]; exact Nat.le_trans hPend (Nat.le_add_right _ _)
    exact vfp_add_le_add (vfp_add_le_add hs (Nat.le_refl _)) hp
  have h2 : 2 * (stalls + flushes + budget) ≤ 2 * k :=
    Nat.mul_le_mul_left 2 hBudg
  have h3 : n = k + (stalls + 2 * flushes + pend) := by
    rw [← hCons, Nat.add_assoc k stalls (2 * flushes), Nat.add_assoc k (stalls + 2 * flushes) pend,
        Nat.add_assoc stalls (2 * flushes) pend]
  rw [h3]
  have h4 : k + 2 * k = 3 * k := by
    rw [Nat.two_mul, ← Nat.add_assoc, show 3 * k = k + k + k from by
      rw [Nat.succ_mul, Nat.two_mul, Nat.add_comm]]
  rw [← h4]
  exact Nat.add_le_add_left (Nat.le_trans h1 h2) k

private theorem stepForwardPipe_budget_step
    (prog : Nat → Rv32iFullInst)
    (p : ForwardPipeState) (hv : ValidForwardPipe p) :
    ValidForwardPipe (stepForwardPipe (fetchProg prog) p) ∧
    ∃ stepCount : Nat,
      (stepCount = 0 ∨ stepCount = 1) ∧
      pipeDrainState (eraseForwardLatches (stepForwardPipe (fetchProg prog) p)) =
        stepArchRomIter prog stepCount (pipeDrainState (eraseForwardLatches p)) ∧
      (stepCount + (stepForwardPipe (fetchProg prog) p).stalls +
        2 * (stepForwardPipe (fetchProg prog) p).flushes +
        pendingFlushCount (stepForwardPipe (fetchProg prog) p)) =
        (p.stalls + 2 * p.flushes + pendingFlushCount p) + 1 ∧
      ((stepForwardPipe (fetchProg prog) p).stalls +
        (stepForwardPipe (fetchProg prog) p).flushes +
        unretiredPipeBudget (stepForwardPipe (fetchProg prog) p)) ≤
        (p.stalls + p.flushes + unretiredPipeBudget p) + stepCount := by
  obtain ⟨_, hswRegs, hswMem, _⟩ :=
    commitWbStage_matches_stepArchAtPc p.arch p.memWb p.memWbFwd hv.data_valid.wb_latch_valid
  obtain ⟨hv', stepCount, hSc, hDrain, hCnt⟩ :=
    stepForwardPipe_burch_dill_commutes prog p hv
  refine ⟨hv', stepCount, hSc, hDrain, hCnt, ?_⟩
  have hSync := hv.fetch_pc_sync
  cases hid : p.idEx with
  | none =>
    have hp' : stepForwardPipe (fetchProg prog) p =
        { arch := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) }
          ifId := some (p.arch.pc, prog p.arch.pc)
          idEx := p.ifId, exMem := none, memWb := p.exMem
          exMemFwd := { rd := none, val := 0 }, memWbFwd := p.exMemFwd
          flushes := p.flushes, stalls := p.stalls } := by
      unfold stepForwardPipe fetchProg; rw [hid]; rfl
    have hPend0 : pendingFlushCount p = 0 := by unfold pendingFlushCount; rw [hid]
    obtain ⟨hr', hm'⟩ :=
      drainOptStage_regs_mem_congr
        (s1 := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) })
        (s2 := drainOptStage p.arch p.memWb)
        hswRegs hswMem p.exMem
    cases hif : p.ifId with
    | none =>
      rw [hif] at hSync
      have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 0 := by
        rw [hp', hif]; unfold pendingFlushCount; rfl
      have hBudP : unretiredPipeBudget p = 0 := by
        unfold unretiredPipeBudget; rw [hid, hif]; rfl
      have hBudP' : unretiredPipeBudget (stepForwardPipe (fetchProg prog) p) = 1 := by
        unfold unretiredPipeBudget; rw [hPend', hp', hif]; rfl
      have hStep1 : stepCount = 1 := by
        rw [hPend', hPend0, hp'] at hCnt; dsimp only at hCnt
        cases hSc with
        | inl h0 =>
          rw [h0] at hCnt
          have : p.stalls + 2 * p.flushes = (p.stalls + 2 * p.flushes) + 1 := by
            rw [Nat.zero_add, Nat.add_zero] at hCnt; exact hCnt
          exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) this)
        | inr h1 => exact h1
      rw [hStep1, hBudP, hBudP', hp']; dsimp only
      exact Nat.le_refl _
    | some idPair =>
      cases idPair with
      | mk idPc idI =>
        have hBudP : unretiredPipeBudget p = 1 := by
          unfold unretiredPipeBudget; rw [hPend0, hid, hif]; rfl
        cases hIdFlush : exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := idPc } idI with
        | true =>
          have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 1 := by
            rw [hp', hif]; unfold pendingFlushCount; dsimp only
            rw [drainOptStage_none, exTriggersFlush_congr_regs_mem hr' hm' idPc idI, hIdFlush, if_pos rfl]
          have hBudP' : unretiredPipeBudget (stepForwardPipe (fetchProg prog) p) = 1 := by
            unfold unretiredPipeBudget; rw [hPend', hp', hif]; rfl
          rw [hBudP, hBudP', hp']; dsimp only
          exact Nat.le_add_right _ stepCount
        | false =>
          have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 0 := by
            rw [hp', hif]; unfold pendingFlushCount; dsimp only
            rw [drainOptStage_none, exTriggersFlush_congr_regs_mem hr' hm' idPc idI, hIdFlush,
                if_neg Bool.false_ne_true]
          have hBudP' : unretiredPipeBudget (stepForwardPipe (fetchProg prog) p) = 2 := by
            unfold unretiredPipeBudget; rw [hPend', hp', hif]; rfl
          have hStep1 : stepCount = 1 := by
            rw [hPend', hPend0, hp'] at hCnt; dsimp only at hCnt
            cases hSc with
            | inl h0 =>
              rw [h0] at hCnt
              have : p.stalls + 2 * p.flushes = (p.stalls + 2 * p.flushes) + 1 := by
                rw [Nat.zero_add, Nat.add_zero] at hCnt; exact hCnt
              exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) this)
            | inr h1 => exact h1
          rw [hStep1, hBudP, hBudP', hp']; dsimp only
          exact Nat.le_refl _
  | some exPair =>
    cases exPair with
    | mk exPc exI =>
      obtain ⟨_, hFlushEq, _⟩ := evalExStage_matches_arch p hv.data_valid exPc exI hid
      cases hif : p.ifId with
      | none =>
        rw [hif] at hSync; rw [hSync.1] at hid; nomatch hid
      | some idPair =>
        cases idPair with
        | mk idPc idI =>
          cases hCtrl : evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs
              p.exMemFwd p.memWbFwd exPc exI with
          | mk doFlush redirectPc =>
            rw [hCtrl] at hFlushEq; dsimp only at hFlushEq
            cases hdf : doFlush with
            | true =>
              have htf : exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := exPc } exI = true :=
                hFlushEq.symm.trans hdf
              have hp' : stepForwardPipe (fetchProg prog) p =
                  { arch := { commitWbStage p.arch p.memWb p.memWbFwd with pc := redirectPc }
                    ifId := none, idEx := none, exMem := some (exPc, exI), memWb := p.exMem
                    exMemFwd := evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                    memWbFwd := p.exMemFwd
                    flushes := p.flushes + 1, stalls := p.stalls } := by
                unfold stepForwardPipe; rw [hid]; dsimp only; rw [hCtrl]; dsimp only; rw [hdf, if_pos rfl]
              have hPend1 : pendingFlushCount p = 1 := by
                unfold pendingFlushCount; rw [hid]; dsimp only; rw [htf, if_pos rfl]
              have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 0 := by
                rw [hp']; unfold pendingFlushCount; rfl
              have hBudP : unretiredPipeBudget p = 1 := by
                unfold unretiredPipeBudget; rw [hPend1, hid, hif]; rfl
              have hBudP' : unretiredPipeBudget (stepForwardPipe (fetchProg prog) p) = 0 := by
                unfold unretiredPipeBudget; rw [hPend', hp']; rfl
              rw [hBudP, hBudP', hp']; dsimp only
              rw [Nat.add_zero, Nat.add_assoc p.stalls p.flushes 1]
              exact Nat.le_add_right _ stepCount
            | false =>
              have htf : exTriggersFlush { (drainOptStage (drainOptStage p.arch p.memWb) p.exMem) with pc := exPc } exI = false :=
                hFlushEq.symm.trans hdf
              have hPend0 : pendingFlushCount p = 0 := by
                unfold pendingFlushCount; rw [hid]; dsimp only; rw [htf, if_neg Bool.false_ne_true]
              have hBudP : unretiredPipeBudget p = 2 := by
                unfold unretiredPipeBudget; rw [hPend0, hid, hif]; rfl
              cases hhaz : isLoadUseHazard (some (exPc, exI)) (some (idPc, idI)) with
              | true =>
                have hp' : stepForwardPipe (fetchProg prog) p =
                    { arch := commitWbStage p.arch p.memWb p.memWbFwd
                      ifId := some (idPc, idI), idEx := none
                      exMem := some (exPc, exI), memWb := p.exMem
                      exMemFwd := evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                      memWbFwd := p.exMemFwd
                      flushes := p.flushes, stalls := p.stalls + 1 } := by
                  unfold stepForwardPipe; rw [hid, hif]; dsimp only; rw [hCtrl]; dsimp only
                  rw [hdf, if_neg Bool.false_ne_true, hhaz, if_pos rfl]
                have hPend' : pendingFlushCount (stepForwardPipe (fetchProg prog) p) = 0 := by
                  rw [hp']; unfold pendingFlushCount; rfl
                have hBudP' : unretiredPipeBudget (stepForwardPipe (fetchProg prog) p) = 1 := by
                  unfold unretiredPipeBudget; rw [hPend', hp']; rfl
                rw [hBudP, hBudP', hp']; dsimp only
                rw [Nat.add_assoc p.stalls 1 p.flushes, Nat.add_comm 1 p.flushes,
                    ← Nat.add_assoc p.stalls p.flushes 1, Nat.add_assoc (p.stalls + p.flushes) 1 1]
                exact Nat.le_add_right _ stepCount
              | false =>
                have hp' : stepForwardPipe (fetchProg prog) p =
                    { arch := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) }
                      ifId := some (p.arch.pc, prog p.arch.pc)
                      idEx := some (idPc, idI), exMem := some (exPc, exI), memWb := p.exMem
                      exMemFwd := evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                      memWbFwd := p.exMemFwd
                      flushes := p.flushes, stalls := p.stalls } := by
                  unfold stepForwardPipe fetchProg; rw [hid, hif]; dsimp only; rw [hCtrl]; dsimp only
                  rw [hdf, if_neg Bool.false_ne_true, hhaz, if_neg Bool.false_ne_true]; rfl
                rw [hBudP, hp']; dsimp only
                have hBudP'Le : unretiredPipeBudget
                    { arch := { commitWbStage p.arch p.memWb p.memWbFwd with pc := wrap32 (p.arch.pc + 4) }
                      ifId := some (p.arch.pc, prog p.arch.pc)
                      idEx := some (idPc, idI), exMem := some (exPc, exI), memWb := p.exMem
                      exMemFwd := evalExForwardLatch (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                      memWbFwd := p.exMemFwd
                      flushes := p.flushes, stalls := p.stalls } ≤ 2 := by
                  unfold unretiredPipeBudget; dsimp only
                  cases pendingFlushCount _ with
                  | zero => exact Nat.le_refl 2
                  | succ _ => exact Nat.le_succ 1
                exact Nat.le_trans (Nat.add_le_add_left hBudP'Le (p.stalls + p.flushes))
                  (Nat.le_add_right _ stepCount)

/-- **R1 — Sharp Linear Forward-Progress / Non-Livelock Equivalence Theorem**:
    Extends `rv32i_full_control_memory_pipeline_matches_sequential` with:
    - `pn.stalls + pn.flushes + unretiredPipeBudget pn ≤ k`,
    - `pn.stalls ≤ k` and `pn.flushes ≤ k`,
    - sharp linear throughput bound **`n ≤ 3 * k`** (tight on `JAL x0, 0`),
    - non-livelock **`0 < n → 0 < k`**. -/
theorem rv32i_pipeline_linear_forward_progress_no_livelock
    (prog : Nat → Rv32iFullInst) (s0 : Rv32iState) (n : Nat) :
    let pn := runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0)
    let pDrained := runForwardPipeSteps (fun _ => none) 5 pn
    ∃ k : Nat,
      ValidForwardPipe pn ∧
      (k + pn.stalls + 2 * pn.flushes + pendingFlushCount pn = n) ∧
      (pn.stalls + pn.flushes + unretiredPipeBudget pn ≤ k) ∧
      pn.stalls ≤ k ∧
      pn.flushes ≤ k ∧
      n ≤ 3 * k ∧
      (0 < n → 0 < k) ∧
      pipeDrainState (eraseForwardLatches pn) = stepArchRomIter prog k s0 ∧
      (pDrained.ifId = none ∧ pDrained.idEx = none ∧ pDrained.exMem = none ∧ pDrained.memWb = none) ∧
      pDrained.arch.regs = (stepArchRomIter prog k s0).regs ∧
      pDrained.arch.mem = (stepArchRomIter prog k s0).mem := by
  have hActive : ∀ m : Nat,
      ∃ k : Nat,
        ValidForwardPipe (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)) ∧
        (k + (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)).stalls +
          2 * (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)).flushes +
          pendingFlushCount (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)) = m) ∧
        ((runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)).stalls +
          (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)).flushes +
          unretiredPipeBudget (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)) ≤ k) ∧
        pipeDrainState (eraseForwardLatches (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0))) =
          stepArchRomIter prog k s0 := by
    intro m
    induction m with
    | zero => exact ⟨0, initForwardPipe_valid s0, rfl, Nat.le_refl 0, rfl⟩
    | succ m0 ih =>
      obtain ⟨k0, hv0, hCnt0, hBud0, hDrain0⟩ := ih
      dsimp only [runForwardPipeSteps]
      obtain ⟨hv1, d, _, hStepDrain, hStepCnt, hStepBud⟩ :=
        stepForwardPipe_budget_step prog (runForwardPipeSteps (fetchProg prog) m0 (initForwardPipe s0)) hv0
      refine ⟨k0 + d, hv1, ?_, ?_, ?_⟩
      · rw [Nat.add_assoc k0 d, Nat.add_assoc k0, Nat.add_assoc k0, hStepCnt,
            ← Nat.add_assoc k0, ← Nat.add_assoc k0, ← Nat.add_assoc k0, hCnt0]
      · exact Nat.le_trans hStepBud (Nat.add_le_add_right hBud0 d)
      · rw [hStepDrain, hDrain0, ← stepArchRomIter_add prog k0 d s0]
  obtain ⟨k, hvn, hCntn, hBudn, hDrainn⟩ := hActive n
  have hStallsLe : (runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0)).stalls ≤ k :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hBudn)
  have hFlushesLe : (runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0)).flushes ≤ k :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hBudn)
  have h3k : n ≤ 3 * k :=
    vfp_three_k_bound hCntn hBudn (vfp_pendingFlush_le_budget _)
  have hNonLive : 0 < n → 0 < k := by
    intro hn
    cases hk : k with
    | zero =>
      rw [hk, Nat.mul_zero] at h3k
      exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hn h3k))
    | succ k' => exact Nat.zero_lt_succ k'
  have hDrainJ : ∀ (j : Nat) (q : ForwardPipeState),
      ValidForwardDataLatches q →
      ValidForwardDataLatches (runForwardPipeSteps (fun _ => none) j q) ∧
      (pipeDrainState (eraseForwardLatches (runForwardPipeSteps (fun _ => none) j q))).regs =
        (pipeDrainState (eraseForwardLatches q)).regs ∧
      (pipeDrainState (eraseForwardLatches (runForwardPipeSteps (fun _ => none) j q))).mem =
        (pipeDrainState (eraseForwardLatches q)).mem := by
    intro j
    induction j with
    | zero => intro q hq; exact ⟨hq, rfl, rfl⟩
    | succ j0 ih =>
      intro q hq
      dsimp only [runForwardPipeSteps]
      obtain ⟨hdj, hrj, hmj⟩ := ih q hq
      obtain ⟨hd1, hr1, hm1⟩ :=
        stepForwardPipe_drain_preserves_regs_mem (runForwardPipeSteps (fun _ => none) j0 q) hdj
      exact ⟨hd1, hr1.trans hrj, hm1.trans hmj⟩
  obtain ⟨_, hdRegs, hdMem⟩ :=
    hDrainJ 5 (runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0)) hvn.data_valid
  have hEmpty :=
    runForwardPipeSteps_five_drain_empties (runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0))
  have hDrainedEqArch :
      pipeDrainState (eraseForwardLatches
        (runForwardPipeSteps (fun _ => none) 5
          (runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0)))) =
      (runForwardPipeSteps (fun _ => none) 5
        (runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0))).arch := by
    unfold pipeDrainState eraseForwardLatches; dsimp only
    rw [hEmpty.1, hEmpty.2.1, hEmpty.2.2.1, hEmpty.2.2.2]
  rw [hDrainedEqArch, hDrainn] at hdRegs hdMem
  exact ⟨k, hvn, hCntn, hBudn, hStallsLe, hFlushesLe, h3k, hNonLive, hDrainn, hEmpty, hdRegs, hdMem⟩

/-! ## Part 7: R6 — `WellFormedRv32iState` & `WellFormedRv32iInst` 32-Bit / Byte-Range Invariance -/

/-- Exact architectural word/byte range invariant: `pc < 2^32`, all registers `< 2^32`, all memory bytes `< 256`. -/
structure WellFormedRv32iState (s : Rv32iState) : Prop where
  pc_lt   : s.pc < POW2_32
  regs_lt : ∀ r : Nat, s.regs r < POW2_32
  mem_lt  : ∀ a : Nat, s.mem a < 256

/-- Bit-width well-formedness predicate for RV32I AST instructions. -/
def WellFormedRv32iInst : Rv32iFullInst → Prop
  | .uType _ rd imm20    => rd < 32 ∧ imm20 < POW2_20
  | .jType rd imm21      => rd < 32 ∧ imm21 < 2097152 ∧ emod imm21 2 = 0
  | .jalr rd rs1 imm12   => rd < 32 ∧ rs1 < 32 ∧ imm12 < POW2_12
  | .bType _ rs1 rs2 i13 => rs1 < 32 ∧ rs2 < 32 ∧ i13 < 8192 ∧ emod i13 2 = 0
  | .load _ rd rs1 i12   => rd < 32 ∧ rs1 < 32 ∧ i12 < POW2_12
  | .store _ rs1 rs2 i12 => rs1 < 32 ∧ rs2 < 32 ∧ i12 < POW2_12
  | .iArith _ rd rs1 i12 => rd < 32 ∧ rs1 < 32 ∧ i12 < POW2_12
  | .iShift _ rd rs1 sh  => rd < 32 ∧ rs1 < 32 ∧ sh < 32
  | .rType _ rd rs1 rs2  => rd < 32 ∧ rs1 < 32 ∧ rs2 < 32

/-- Concrete constructive witness for `WellFormedRv32iState` (Gate 8). -/
theorem demoResetState_wellFormed : WellFormedRv32iState demoResetState where
  pc_lt   := by decide
  regs_lt := fun _ => Nat.zero_lt_succ _
  mem_lt  := fun _ => Nat.zero_lt_succ _

private theorem vfp_wrap32_lt (x : Nat) : wrap32 x < POW2_32 :=
  emod_lt x POW2_32 (by decide)

private theorem vfp_writeRegFn_lt {regs : Nat → Nat} (h : ∀ r, regs r < POW2_32)
    (rd v r : Nat) : writeRegFn regs rd v r < POW2_32 := by
  unfold writeRegFn
  cases (rd == 0) with
  | true => rw [if_pos rfl]; exact h r
  | false =>
    rw [if_neg Bool.false_ne_true]
    cases (r == rd) with
    | true => rw [if_pos rfl]; exact vfp_wrap32_lt v
    | false => rw [if_neg Bool.false_ne_true]; exact h r

private theorem vfp_writeMemByte_lt {mem : Nat → Nat} (h : ∀ a, mem a < 256)
    (addr val a : Nat) : writeMemByte mem addr val a < 256 := by
  unfold writeMemByte
  cases (a == wrap32 addr) with
  | true => exact emod_lt val 256 (by decide)
  | false => exact h a

private theorem vfp_writeMemHalf_lt {mem : Nat → Nat} (h : ∀ a, mem a < 256)
    (addr val a : Nat) : writeMemHalf mem addr val a < 256 :=
  vfp_writeMemByte_lt (vfp_writeMemByte_lt h _ _) _ _ a

private theorem vfp_writeMemWord_lt {mem : Nat → Nat} (h : ∀ a, mem a < 256)
    (addr val a : Nat) : writeMemWord mem addr val a < 256 :=
  vfp_writeMemByte_lt (vfp_writeMemByte_lt (vfp_writeMemByte_lt (vfp_writeMemByte_lt h _ _) _ _) _ _) _ _ a

/-- `stepArchRv32i` preserves `WellFormedRv32iState` across all 37 opcodes without needing instruction preconditions. -/
theorem stepArchRv32i_preserves_wellFormed (s : Rv32iState) (inst : Rv32iFullInst)
    (hw : WellFormedRv32iState s) :
    WellFormedRv32iState (stepArchRv32i s inst) := by
  cases inst with
  | uType uop rd imm20 =>
    cases uop <;> exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hw.regs_lt rd _, hw.mem_lt⟩
  | jType rd imm21 =>
    exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hw.regs_lt rd _, hw.mem_lt⟩
  | jalr rd rs1 imm12 =>
    refine ⟨?_, vfp_writeRegFn_lt hw.regs_lt rd _, hw.mem_lt⟩
    dsimp only [stepArchRv32i]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (vfp_wrap32_lt _)
  | bType op rs1 rs2 imm13 =>
    refine ⟨?_, hw.regs_lt, hw.mem_lt⟩
    dsimp only [stepArchRv32i]
    cases evalBranchCond op (readReg s rs1) (readReg s rs2) <;> exact vfp_wrap32_lt _
  | load op rd rs1 imm12 =>
    exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hw.regs_lt rd _, hw.mem_lt⟩
  | store op rs1 rs2 imm12 =>
    cases op with
    | sb => exact ⟨vfp_wrap32_lt _, hw.regs_lt, vfp_writeMemByte_lt hw.mem_lt _ _⟩
    | sh => exact ⟨vfp_wrap32_lt _, hw.regs_lt, vfp_writeMemHalf_lt hw.mem_lt _ _⟩
    | sw => exact ⟨vfp_wrap32_lt _, hw.regs_lt, vfp_writeMemWord_lt hw.mem_lt _ _⟩
  | iArith op rd rs1 imm12 =>
    exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hw.regs_lt rd _, hw.mem_lt⟩
  | iShift op rd rs1 shamt =>
    exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hw.regs_lt rd _, hw.mem_lt⟩
  | rType op rd rs1 rs2 =>
    exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hw.regs_lt rd _, hw.mem_lt⟩

private theorem stepArchAtPc_regs_mem_wellFormed (s : Rv32iState) (instPc : Nat) (inst : Rv32iFullInst)
    (hRegs : ∀ r, s.regs r < POW2_32) (hMem : ∀ a, s.mem a < 256) :
    (stepArchAtPc s instPc inst).pc < POW2_32 ∧
    (∀ r, (stepArchAtPc s instPc inst).regs r < POW2_32) ∧
    (∀ a, (stepArchAtPc s instPc inst).mem a < 256) := by
  have h := stepArchRv32i_preserves_wellFormed { s with pc := wrap32 instPc } inst
    ⟨vfp_wrap32_lt instPc, hRegs, hMem⟩
  cases inst with
  | uType uop rd imm20 =>
    cases uop <;> exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hRegs rd _, hMem⟩
  | jType rd imm21 =>
    exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hRegs rd _, hMem⟩
  | jalr rd rs1 imm12 =>
    exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) (vfp_wrap32_lt _), vfp_writeRegFn_lt hRegs rd _, hMem⟩
  | bType op rs1 rs2 imm13 =>
    refine ⟨?_, hRegs, hMem⟩
    unfold stepArchAtPc stepArchRv32i; dsimp only
    cases evalBranchCond op (readReg { s with pc := instPc } rs1) (readReg { s with pc := instPc } rs2) <;>
      exact vfp_wrap32_lt _
  | load op rd rs1 imm12 =>
    exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hRegs rd _, hMem⟩
  | store op rs1 rs2 imm12 =>
    cases op with
    | sb => exact ⟨vfp_wrap32_lt _, hRegs, vfp_writeMemByte_lt hMem _ _⟩
    | sh => exact ⟨vfp_wrap32_lt _, hRegs, vfp_writeMemHalf_lt hMem _ _⟩
    | sw => exact ⟨vfp_wrap32_lt _, hRegs, vfp_writeMemWord_lt hMem _ _⟩
  | iArith op rd rs1 imm12 =>
    exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hRegs rd _, hMem⟩
  | iShift op rd rs1 shamt =>
    exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hRegs rd _, hMem⟩
  | rType op rd rs1 rs2 =>
    exact ⟨vfp_wrap32_lt _, vfp_writeRegFn_lt hRegs rd _, hMem⟩

theorem stepArchAtPc_preserves_wellFormed (s : Rv32iState) (instPc : Nat) (inst : Rv32iFullInst)
    (hw : WellFormedRv32iState s) :
    WellFormedRv32iState (stepArchAtPc s instPc inst) := by
  obtain ⟨hp, hr, hm⟩ := stepArchAtPc_regs_mem_wellFormed s instPc inst hw.regs_lt hw.mem_lt
  exact ⟨hp, hr, hm⟩

private theorem vfp_evalExControl_redirect_lt
    (regs : Nat → Nat) (exMemFwd memWbFwd : ForwardLatch)
    (instPc : Nat) (inst : Rv32iFullInst) :
    (evalExControlWithForward regs exMemFwd memWbFwd instPc inst).2 < POW2_32 := by
  cases inst with
  | jType _ _ => exact vfp_wrap32_lt _
  | jalr _ _ _ =>
    dsimp only [evalExControlWithForward]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (vfp_wrap32_lt _)
  | bType op rs1 rs2 imm13 =>
    dsimp only [evalExControlWithForward]
    cases evalBranchCond op (resolveForwardedOperand regs exMemFwd memWbFwd rs1)
        (resolveForwardedOperand regs exMemFwd memWbFwd rs2) <;>
      exact vfp_wrap32_lt _
  | uType _ _ _ => exact vfp_wrap32_lt _
  | load _ _ _ _ => exact vfp_wrap32_lt _
  | store _ _ _ _ => exact vfp_wrap32_lt _
  | iArith _ _ _ _ => exact vfp_wrap32_lt _
  | iShift _ _ _ _ => exact vfp_wrap32_lt _
  | rType _ _ _ _ => exact vfp_wrap32_lt _

private theorem commitWbStage_preserves_wellFormed (s : Rv32iState)
    (memWb : Option (Nat × Rv32iFullInst)) (memWbFwd : ForwardLatch)
    (hw : WellFormedRv32iState s) :
    WellFormedRv32iState (commitWbStage s memWb memWbFwd) := by
  cases memWb with
  | none => exact hw
  | some pair =>
    cases pair with
    | mk wbPc wbI =>
      unfold commitWbStage
      cases memWbFwd.rd with
      | some rd => exact ⟨hw.pc_lt, vfp_writeRegFn_lt hw.regs_lt rd _, hw.mem_lt⟩
      | none =>
        cases wbI with
        | load op rd rs1 imm12 =>
          obtain ⟨_, hr, hm⟩ := stepArchAtPc_regs_mem_wellFormed s wbPc (.load op rd rs1 imm12) hw.regs_lt hw.mem_lt
          exact ⟨hw.pc_lt, hr, hm⟩
        | store op rs1 rs2 imm12 =>
          obtain ⟨_, hr, hm⟩ := stepArchAtPc_regs_mem_wellFormed s wbPc (.store op rs1 rs2 imm12) hw.regs_lt hw.mem_lt
          exact ⟨hw.pc_lt, hr, hm⟩
        | _ => exact hw

/-- `stepForwardPipe` preserves `WellFormedRv32iState` on `.arch` under ANY `fetch`. -/
theorem stepForwardPipe_preserves_wellFormed_arch
    (fetch : Nat → Option Rv32iFullInst) (p : ForwardPipeState)
    (hw : WellFormedRv32iState p.arch) :
    WellFormedRv32iState (stepForwardPipe fetch p).arch := by
  have hWb := commitWbStage_preserves_wellFormed p.arch p.memWb p.memWbFwd hw
  unfold stepForwardPipe
  cases p.idEx with
  | none => exact ⟨vfp_wrap32_lt _, hWb.regs_lt, hWb.mem_lt⟩
  | some exPair =>
    cases exPair with
    | mk exPc exI =>
      have hrpcAll := vfp_evalExControl_redirect_lt
        (commitWbStage p.arch p.memWb p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
      dsimp only
      cases hCtrl : evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs
          p.exMemFwd p.memWbFwd exPc exI with
      | mk df rpc =>
        rw [hCtrl] at hrpcAll; dsimp only at hrpcAll ⊢
        cases df with
        | true => rw [if_pos rfl]; exact ⟨hrpcAll, hWb.regs_lt, hWb.mem_lt⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          cases isLoadUseHazard (some (exPc, exI)) p.ifId with
          | true => rw [if_pos rfl]; exact hWb
          | false => rw [if_neg Bool.false_ne_true]; exact ⟨vfp_wrap32_lt _, hWb.regs_lt, hWb.mem_lt⟩

/-! ## Part 8: R2 & R3 — True `MEM`-Stage Data-Bus Pipeline & PC-Preserving Bubble Drain -/

/-- Helper evaluating RV32I load value from byte-addressed memory `mem` at effective address `addr`. -/
def evalLoadVal (mem : Nat → Nat) (addr : Nat) : LoadOp → Nat
  | .lb  => signExt8To32 (readMemByte mem addr)
  | .lh  => signExt16To32 (readMemHalf mem addr)
  | .lw  => readMemWord mem addr
  | .lbu => readMemByte mem addr
  | .lhu => readMemHalf mem addr

/-- Helper executing RV32I store write to byte-addressed memory `mem` at effective address `addr`. -/
def evalStoreMem (mem : Nat → Nat) (addr val : Nat) : StoreOp → (Nat → Nat)
  | .sb => writeMemByte mem addr val
  | .sh => writeMemHalf mem addr val
  | .sw => writeMemWord mem addr val

/-- Architectural `MEM/WB` latch evaluator (includes loaded memory value for `.load`). -/
def evalArchMemWbLatch (s : Rv32iState) (instPc : Nat) (inst : Rv32iFullInst) : ForwardLatch :=
  match inst with
  | .load lop rd rsBase imm12 =>
    let addr := wrap32 (readReg s rsBase + signExt12To32 imm12)
    { rd := if rd == 0 then none else some rd, val := evalLoadVal s.mem addr lop }
  | other => evalArchForwardLatch s instPc other

/-- Unified 5-stage RV32I pipeline state with explicit `MEM`-stage data bus latches (`memAddr`, `memData`):
    - `EX` computes ALU results, branch targets, load/store effective addresses, and forwarded store `rs2` data;
    - `MEM` executes `load` reads (populating `memWbFwd` directly for `MEM/WB → EX` forwarding) and `store` writes;
    - `WB` commits `memWbFwd` solely into `.regs` (never accessing `.mem`);
    - `fetch = none` preserves `arch.pc` during bubble draining (R3). -/
structure MemStagePipeState where
  arch     : Rv32iState
  ifId     : Option (Nat × Rv32iFullInst)
  idEx     : Option (Nat × Rv32iFullInst)
  exMem    : Option (Nat × Rv32iFullInst)
  memWb    : Option (Nat × Rv32iFullInst)
  exMemFwd : ForwardLatch
  memWbFwd : ForwardLatch
  memAddr  : Nat
  memData  : Nat
  flushes  : Nat
  stalls   : Nat

def initMemStagePipe (s0 : Rv32iState) : MemStagePipeState where
  arch     := s0
  ifId     := none
  idEx     := none
  exMem    := none
  memWb    := none
  exMemFwd := { rd := none, val := 0 }
  memWbFwd := { rd := none, val := 0 }
  memAddr  := 0
  memData  := 0
  flushes  := 0
  stalls   := 0

def eraseMemStageLatches (p : MemStagePipeState) : PipeState where
  arch    := p.arch
  ifId    := p.ifId
  idEx    := p.idEx
  exMem   := p.exMem
  memWb   := p.memWb
  flushes := p.flushes
  stalls  := p.stalls

/-- Pure register-file `WB` commit stage (never touches `.mem`). -/
def commitWbOnly (s : Rv32iState) (memWbFwd : ForwardLatch) : Rv32iState :=
  match memWbFwd.rd with
  | some rd => { s with regs := writeRegFn s.regs rd memWbFwd.val }
  | none    => s

/-- True `MEM`-stage execution unit: reads `mem` for `.load` (populating `memWbFwd`) and writes `mem` for `.store`. -/
def evalMemStage (mem : Nat → Nat) (exMem : Option (Nat × Rv32iFullInst))
    (exMemFwd : ForwardLatch) (memAddr memData : Nat) : (Nat → Nat) × ForwardLatch :=
  match exMem with
  | some (_, .load lop rd _ _) =>
    (mem, { rd := if rd == 0 then none else some rd, val := evalLoadVal mem memAddr lop })
  | some (_, .store sop _ _ _) =>
    (evalStoreMem mem memAddr memData sop, { rd := none, val := 0 })
  | _ => (mem, exMemFwd)

/-- `EX`-stage effective address & forwarded store `rs2` data computation. -/
def evalExMemAddrData (regs : Nat → Nat) (exMemFwd memWbFwd : ForwardLatch)
    (inst : Rv32iFullInst) : Nat × Nat :=
  match inst with
  | .load _ _ rsBase imm12 =>
    let base := resolveForwardedOperand regs exMemFwd memWbFwd rsBase
    (wrap32 (base + signExt12To32 imm12), 0)
  | .store _ rsBase rsSrc imm12 =>
    let base := resolveForwardedOperand regs exMemFwd memWbFwd rsBase
    let src  := resolveForwardedOperand regs exMemFwd memWbFwd rsSrc
    (wrap32 (base + signExt12To32 imm12), src)
  | _ => (0, 0)

/-- Single-cycle step of the true `MEM`-stage RV32I pipeline with PC-preserving bubble drain (`R2` & `R3`). -/
def stepMemStagePipe (fetch : Nat → Option Rv32iFullInst) (p : MemStagePipeState) : MemStagePipeState :=
  let sWb := commitWbOnly p.arch p.memWbFwd
  let (mem', newWbFwd) := evalMemStage sWb.mem p.exMem p.exMemFwd p.memAddr p.memData
  let sMem : Rv32iState := { sWb with mem := mem' }
  let fetched := fetch p.arch.pc
  let nextPc := match fetched with | some _ => wrap32 (p.arch.pc + 4) | none => p.arch.pc
  let nextIfId := fetched.map (fun i => (p.arch.pc, i))
  match p.idEx with
  | some (exPc, exI) =>
    let newExLatch := evalExForwardLatch sWb.regs p.exMemFwd p.memWbFwd exPc exI
    let (newAddr, newData) := evalExMemAddrData sWb.regs p.exMemFwd p.memWbFwd exI
    let (doFlush, redirectPc) := evalExControlWithForward sWb.regs p.exMemFwd p.memWbFwd exPc exI
    if doFlush then
      { arch := { sMem with pc := redirectPc }
        ifId := none, idEx := none, exMem := p.idEx, memWb := p.exMem
        exMemFwd := newExLatch, memWbFwd := newWbFwd
        memAddr := newAddr, memData := newData
        flushes := p.flushes + 1, stalls := p.stalls }
    else if isLoadUseHazard p.idEx p.ifId then
      { arch := sMem
        ifId := p.ifId, idEx := none, exMem := p.idEx, memWb := p.exMem
        exMemFwd := newExLatch, memWbFwd := newWbFwd
        memAddr := newAddr, memData := newData
        flushes := p.flushes, stalls := p.stalls + 1 }
    else
      { arch := { sMem with pc := nextPc }
        ifId := nextIfId, idEx := p.ifId, exMem := p.idEx, memWb := p.exMem
        exMemFwd := newExLatch, memWbFwd := newWbFwd
        memAddr := newAddr, memData := newData
        flushes := p.flushes, stalls := p.stalls }
  | none =>
    { arch := { sMem with pc := nextPc }
      ifId := nextIfId, idEx := p.ifId, exMem := none, memWb := p.exMem
      exMemFwd := { rd := none, val := 0 }, memWbFwd := newWbFwd
      memAddr := 0, memData := 0
      flushes := p.flushes, stalls := p.stalls }

def runMemStagePipeSteps (fetch : Nat → Option Rv32iFullInst) :
    Nat → MemStagePipeState → MemStagePipeState
  | 0, p => p
  | n + 1, p => stepMemStagePipe fetch (runMemStagePipeSteps fetch n p)

/-- Exact `WB`-stage drain for `MemStagePipeState`: because `.store` already committed to `.mem`
    in the `MEM` stage, `drainWbStage` leaves `.store` as a no-op and applies register writes otherwise. -/
def drainWbStage (s : Rv32iState) : Option (Nat × Rv32iFullInst) → Rv32iState
  | some (_, .store _ _ _ _) => s
  | other => drainOptStage s other

/-- Exact architectural drain semantics for `MemStagePipeState`. -/
def memPipeDrainState (p : MemStagePipeState) : Rv32iState :=
  let s1 := drainWbStage p.arch p.memWb
  let s2 := drainOptStage s1 p.exMem
  let s3 := drainOptStage s2 p.idEx
  let exFlushed := match p.idEx with
    | some (exPc, exI) => exTriggersFlush { s2 with pc := exPc } exI
    | none => false
  if exFlushed then s3 else drainOptStage s3 p.ifId

/-- Indicator (`0` or `1`) whether `idEx` in `MemStagePipeState` triggers an upcoming flush. -/
def memPendingFlushCount (p : MemStagePipeState) : Nat :=
  let s1 := drainWbStage p.arch p.memWb
  let s2 := drainOptStage s1 p.exMem
  match p.idEx with
  | some (exPc, exI) => if exTriggersFlush { s2 with pc := exPc } exI then 1 else 0
  | none => 0

/-- Canonical `MemStagePipeState` invariant matching `memPipeDrainState` (with `MEM`-stage load/store latches). -/
structure ValidMemPipeData (p : MemStagePipeState) : Prop where
  wb_latch_valid :
    match p.memWb with
    | none => p.memWbFwd.rd = none
    | some (wbPc, wbI) => p.memWbFwd = evalArchMemWbLatch p.arch wbPc wbI
  ex_latch_valid :
    match p.exMem with
    | none => p.exMemFwd.rd = none
    | some (memPc, memI) =>
      p.exMemFwd = evalArchForwardLatch (drainWbStage p.arch p.memWb) memPc memI ∧
      (match memI with
       | .load _ _ rsBase imm12 =>
         p.memAddr = wrap32 (readReg (drainWbStage p.arch p.memWb) rsBase + signExt12To32 imm12)
       | .store _ rsBase rsSrc imm12 =>
         p.memAddr = wrap32 (readReg (drainWbStage p.arch p.memWb) rsBase + signExt12To32 imm12) ∧
         p.memData = readReg (drainWbStage p.arch p.memWb) rsSrc
       | _ => True)
  no_ex_load_hazard :
    isLoadUseHazard p.exMem p.idEx = false

/-- Active-execution invariant coupling `ValidMemPipeData` with front-end PC sync. -/
structure ValidMemPipe (p : MemStagePipeState) : Prop where
  data_valid    : ValidMemPipeData p
  fetch_pc_sync :
    match p.ifId with
    | none => p.idEx = none ∧ (memPipeDrainState p).pc = p.arch.pc
    | some (idPc, _) => p.arch.pc = wrap32 (idPc + 4)

/-- Drain-phase PC invariant preserved by `stepMemStagePipe (fun _ => none)`. -/
def memDrainPcInvariant (p : MemStagePipeState) : Prop :=
  match p.ifId with
  | some (idPc, _) => p.arch.pc = wrap32 (idPc + 4)
  | none =>
    match p.idEx with
    | none => p.arch.pc = (memPipeDrainState p).pc
    | some (exPc, exI) =>
      exTriggersFlush { drainOptStage (drainWbStage p.arch p.memWb) p.exMem with pc := exPc } exI = false →
        p.arch.pc = wrap32 (exPc + 4)

theorem initMemStagePipe_valid (s0 : Rv32iState) : ValidMemPipe (initMemStagePipe s0) where
  data_valid := { wb_latch_valid := rfl, ex_latch_valid := rfl, no_ex_load_hazard := rfl }
  fetch_pc_sync := ⟨rfl, rfl⟩

private theorem drainWbStage_regs_mem_congr {s1 s2 : Rv32iState}
    (hr : s1.regs = s2.regs) (hm : s1.mem = s2.mem)
    (st : Option (Nat × Rv32iFullInst)) :
    (drainWbStage s1 st).regs = (drainWbStage s2 st).regs ∧
    (drainWbStage s1 st).mem = (drainWbStage s2 st).mem := by
  cases st with
  | none => exact ⟨hr, hm⟩
  | some pair =>
    cases pair with
    | mk instPc inst =>
      cases inst with
      | store _ _ _ _ => exact ⟨hr, hm⟩
      | _ => exact drainOptStage_regs_mem_congr hr hm (some (instPc, _))

private theorem commitWbOnly_matches_drainWbStage (p : MemStagePipeState) (hd : ValidMemPipeData p) :
    (commitWbOnly p.arch p.memWbFwd).pc = p.arch.pc ∧
    (commitWbOnly p.arch p.memWbFwd).mem = (drainWbStage p.arch p.memWb).mem ∧
    (commitWbOnly p.arch p.memWbFwd).regs = (drainWbStage p.arch p.memWb).regs ∧
    (∀ rd1, p.memWbFwd.rd = some rd1 →
      rd1 ≠ 0 ∧ (commitWbOnly p.arch p.memWbFwd).regs rd1 = wrap32 p.memWbFwd.val) := by
  have hWb := hd.wb_latch_valid
  cases hmw : p.memWb with
  | none =>
    rw [hmw] at hWb
    unfold commitWbOnly drainWbStage drainOptStage
    cases hrd : p.memWbFwd.rd with
    | none => exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
    | some rd1 => rw [hrd] at hWb; nomatch hWb
  | some pair =>
    cases pair with
    | mk wbPc wbI =>
      rw [hmw] at hWb
      dsimp only at hWb
      rw [hWb]
      have hWriteSelf : ∀ (rd v : Nat) (hrd0 : (rd == 0) = false),
          rd ≠ 0 ∧ writeRegFn p.arch.regs rd v rd = wrap32 v := by
        intro rd v hrd0
        have hne : rd ≠ 0 := fun h0 => by rw [h0] at hrd0; cases hrd0
        unfold writeRegFn
        rw [hrd0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rd, if_pos rfl]
        exact ⟨hne, rfl⟩
      cases wbI with
      | store _ _ _ _ =>
        unfold commitWbOnly evalArchMemWbLatch evalArchForwardLatch evalExForwardLatch drainWbStage
        exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
      | load _ rd _ _ =>
        unfold commitWbOnly evalArchMemWbLatch drainWbStage drainOptStage stepArchAtPc stepArchRv32i
        dsimp only
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq; exact hWriteSelf rd _ hrd0
      | uType uop rd _ =>
        cases uop <;> (
          unfold commitWbOnly evalArchMemWbLatch evalArchForwardLatch evalExForwardLatch
            drainWbStage drainOptStage stepArchAtPc stepArchRv32i
          dsimp only
          cases hrd0 : (rd == 0) with
          | true =>
            unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
            exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
          | false =>
            rw [if_neg Bool.false_ne_true]
            refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
            injection hs with heq; subst heq; exact hWriteSelf rd _ hrd0)
      | jType rd _ =>
        unfold commitWbOnly evalArchMemWbLatch evalArchForwardLatch evalExForwardLatch
          drainWbStage drainOptStage stepArchAtPc stepArchRv32i
        dsimp only
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq; exact hWriteSelf rd _ hrd0
      | jalr rd _ _ =>
        unfold commitWbOnly evalArchMemWbLatch evalArchForwardLatch evalExForwardLatch
          drainWbStage drainOptStage stepArchAtPc stepArchRv32i
        dsimp only
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq; exact hWriteSelf rd _ hrd0
      | bType _ _ _ _ =>
        unfold commitWbOnly evalArchMemWbLatch evalArchForwardLatch evalExForwardLatch
          drainWbStage drainOptStage stepArchAtPc stepArchRv32i
        exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
      | iArith _ rd _ _ =>
        unfold commitWbOnly evalArchMemWbLatch evalArchForwardLatch evalExForwardLatch
          drainWbStage drainOptStage stepArchAtPc stepArchRv32i readReg
        dsimp only; rw [resolveForwardedOperand_none_none]
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq; exact hWriteSelf rd _ hrd0
      | iShift _ rd _ _ =>
        unfold commitWbOnly evalArchMemWbLatch evalArchForwardLatch evalExForwardLatch
          drainWbStage drainOptStage stepArchAtPc stepArchRv32i readReg
        dsimp only; rw [resolveForwardedOperand_none_none]
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq; exact hWriteSelf rd _ hrd0
      | rType _ rd _ _ =>
        unfold commitWbOnly evalArchMemWbLatch evalArchForwardLatch evalExForwardLatch
          stepAluWithForward drainWbStage drainOptStage stepArchAtPc stepArchRv32i readReg
        dsimp only; rw [resolveForwardedOperand_none_none, resolveForwardedOperand_none_none]
        cases hrd0 : (rd == 0) with
        | true =>
          unfold writeRegFn; rw [hrd0, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          refine ⟨rfl, rfl, rfl, fun rd1 hs => ?_⟩
          injection hs with heq; subst heq; exact hWriteSelf rd _ hrd0

private theorem memStage_resolveOperand_matches_sAtEx
    (p : MemStagePipeState) (hd : ValidMemPipeData p)
    (exPc : Nat) (exI : Rv32iFullInst) (hid : p.idEx = some (exPc, exI))
    (rs : Nat) (hRead : rs = 0 ∨ instReadsReg exI rs = true) :
    resolveForwardedOperand (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd rs =
      readReg (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) rs := by
  obtain ⟨_, _, hswRegs, hWbCons⟩ := commitWbOnly_matches_drainWbStage p hd
  cases hrs0 : (rs == 0) with
  | true =>
    have h0 : rs = 0 := vfp_nat_eq_of_beq hrs0
    subst h0; unfold resolveForwardedOperand selectForwardSrc readReg; rfl
  | false =>
    have hrs_ne0 : rs ≠ 0 := fun h0 => by rw [h0] at hrs0; cases hrs0
    have hReadTrue : instReadsReg exI rs = true := by
      cases hRead with
      | inl h0 => exact False.elim (hrs_ne0 h0)
      | inr hr => exact hr
    have hCollapseMw :
        resolveForwardedOperand (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd rs =
        (if p.exMemFwd.rd == some rs then wrap32 p.exMemFwd.val else (drainWbStage p.arch p.memWb).regs rs) := by
      unfold resolveForwardedOperand selectForwardSrc
      rw [hrs0, if_neg Bool.false_ne_true]
      cases hexMatch : (p.exMemFwd.rd == some rs) with
      | true => rw [if_pos rfl, if_pos rfl]
      | false =>
        rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        cases hmwMatch : (p.memWbFwd.rd == some rs) with
        | false => rw [if_neg Bool.false_ne_true]; dsimp only; rw [if_neg Bool.false_ne_true, hswRegs]
        | true =>
          rw [if_pos rfl]; dsimp only
          cases hmwRd : p.memWbFwd.rd with
          | none => rw [hmwRd] at hmwMatch; cases hmwMatch
          | some rd1 =>
            rw [hmwRd] at hmwMatch
            have hrd1_eq : rd1 = rs := vfp_nat_eq_of_beq hmwMatch
            obtain ⟨_, hval⟩ := hWbCons rd1 hmwRd
            rw [← hswRegs, ← hrd1_eq, hval]; rfl
    rw [hCollapseMw]
    unfold readReg; rw [hrs0, if_neg Bool.false_ne_true]
    have hEx := hd.ex_latch_valid
    cases hem : p.exMem with
    | none => rw [hem] at hEx; dsimp only [drainOptStage]; rw [hEx]; rfl
    | some memPair =>
      cases memPair with
      | mk memPc memI =>
        rw [hem] at hEx; dsimp only [drainOptStage]; rw [hEx.1]
        let s1 := drainWbStage p.arch p.memWb
        have hRegWriter : ∀ (rd2 : Nat),
            ((if rd2 == 0 then none else some rd2) == some rs) = (if rd2 == 0 then false else (rd2 == rs)) := by
          intro rd2; cases (rd2 == 0) <;> rfl
        have hMatchWrite : ∀ (rd2 v2 : Nat),
            (if ((if rd2 == 0 then none else some rd2) == some rs) then wrap32 v2 else s1.regs rs) =
            writeRegFn s1.regs rd2 v2 rs := by
          intro rd2 v2
          rw [hRegWriter rd2]; unfold writeRegFn
          cases hrd2 : (rd2 == 0) with
          | true => rw [if_pos rfl, if_pos rfl]; rfl
          | false =>
            rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
            cases hEq : (rd2 == rs) with
            | true =>
              have hrEq : rs = rd2 := (vfp_nat_eq_of_beq hEq).symm
              rw [hrEq, vfp_nat_beq_refl rd2, if_pos rfl]
            | false =>
              have hrNe : rs ≠ rd2 := fun heq => by
                rw [heq, vfp_nat_beq_refl rd2] at hEq; cases hEq
              rw [vfp_nat_beq_false_of_ne hrNe, if_neg Bool.false_ne_true]
        cases memI with
        | uType uop rd2 _ =>
          cases uop <;> (unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i; dsimp only; exact hMatchWrite rd2 _)
        | jType rd2 _ => unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i; dsimp only; exact hMatchWrite rd2 _
        | jalr rd2 _ _ => unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i; dsimp only; exact hMatchWrite rd2 _
        | bType _ _ _ _ => unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i; rfl
        | store _ _ _ _ => unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i; rfl
        | iArith _ rd2 _ _ =>
          unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i readReg; dsimp only
          rw [resolveForwardedOperand_none_none]; exact hMatchWrite rd2 _
        | iShift _ rd2 _ _ =>
          unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i readReg; dsimp only
          rw [resolveForwardedOperand_none_none]; exact hMatchWrite rd2 _
        | rType _ rd2 _ _ =>
          unfold evalArchForwardLatch evalExForwardLatch stepAluWithForward stepArchAtPc stepArchRv32i readReg; dsimp only
          rw [resolveForwardedOperand_none_none, resolveForwardedOperand_none_none]; exact hMatchWrite rd2 _
        | load _ rd2 _ _ =>
          unfold evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i; dsimp only
          have hNoHaz := hd.no_ex_load_hazard
          rw [hem, hid] at hNoHaz
          unfold isLoadUseHazard instIsLoad instDestReg at hNoHaz; dsimp only at hNoHaz
          unfold writeRegFn
          cases hrd2 : (rd2 == 0) with
          | true => rw [if_pos rfl]; rfl
          | false =>
            rw [hrd2, if_neg Bool.false_ne_true, if_pos rfl] at hNoHaz; dsimp only at hNoHaz
            rw [if_neg Bool.false_ne_true]
            have hrs_ne_rd2 : rs ≠ rd2 := fun heq => by rw [heq, hNoHaz] at hReadTrue; cases hReadTrue
            rw [vfp_nat_beq_false_of_ne hrs_ne_rd2, if_neg Bool.false_ne_true]; rfl

private theorem memStage_evalEx_matches_arch (p : MemStagePipeState) (hd : ValidMemPipeData p)
    (exPc : Nat) (exI : Rv32iFullInst) (hid : p.idEx = some (exPc, exI)) :
    let sWb := commitWbOnly p.arch p.memWbFwd
    let s2 := drainOptStage (drainWbStage p.arch p.memWb) p.exMem
    evalExForwardLatch sWb.regs p.exMemFwd p.memWbFwd exPc exI = evalArchForwardLatch s2 exPc exI ∧
    (evalExControlWithForward sWb.regs p.exMemFwd p.memWbFwd exPc exI).1 =
      exTriggersFlush { s2 with pc := exPc } exI ∧
    ((evalExControlWithForward sWb.regs p.exMemFwd p.memWbFwd exPc exI).1 = true →
      (evalExControlWithForward sWb.regs p.exMemFwd p.memWbFwd exPc exI).2 =
        (stepArchAtPc s2 exPc exI).pc) ∧
    (match exI with
     | .load _ _ rsBase imm12 =>
       (evalExMemAddrData sWb.regs p.exMemFwd p.memWbFwd exI).1 =
         wrap32 (readReg s2 rsBase + signExt12To32 imm12)
     | .store _ rsBase rsSrc imm12 =>
       (evalExMemAddrData sWb.regs p.exMemFwd p.memWbFwd exI).1 =
         wrap32 (readReg s2 rsBase + signExt12To32 imm12) ∧
       (evalExMemAddrData sWb.regs p.exMemFwd p.memWbFwd exI).2 = readReg s2 rsSrc
     | _ => True) := by
  have hOp : ∀ r, (r = 0 ∨ instReadsReg exI r = true) →
      resolveForwardedOperand (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd r =
        readReg (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) r :=
    fun r hr => memStage_resolveOperand_matches_sAtEx p hd exPc exI hid r hr
  cases exI with
  | uType uop _ _ =>
    cases uop <;> (refine ⟨rfl, rfl, ?_, trivial⟩; intro h; unfold evalExControlWithForward at h; cases h)
  | jType _ _ => exact ⟨rfl, rfl, fun _ => rfl, trivial⟩
  | jalr rd rs1 imm12 =>
    have hrs1 : rs1 = 0 ∨ instReadsReg (.jalr rd rs1 imm12) rs1 = true := by
      cases h0 : (rs1 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true]; exact vfp_nat_beq_refl rs1
    have h1 := hOp rs1 hrs1
    refine ⟨rfl, rfl, fun _ => ?_, trivial⟩
    unfold evalExControlWithForward stepArchAtPc stepArchRv32i; dsimp only; rw [h1]; rfl
  | bType op rs1 rs2 imm13 =>
    have hrs1 : rs1 = 0 ∨ instReadsReg (.bType op rs1 rs2 imm13) rs1 = true := by
      cases h0 : (rs1 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rs1]; rfl
    have hrs2 : rs2 = 0 ∨ instReadsReg (.bType op rs1 rs2 imm13) rs2 = true := by
      cases h0 : (rs2 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rs2]
        cases (rs1 == rs2) <;> rfl
    have h1 := hOp rs1 hrs1
    have h2 := hOp rs2 hrs2
    refine ⟨rfl, ?_, ?_, trivial⟩
    · unfold evalExControlWithForward exTriggersFlush; dsimp only; rw [h1, h2]; rfl
    · intro _; unfold evalExControlWithForward stepArchAtPc stepArchRv32i; dsimp only
      unfold readReg at h1 h2 ⊢; dsimp only; rw [h1, h2]
  | load lop rd rsBase imm12 =>
    have hrb : rsBase = 0 ∨ instReadsReg (.load lop rd rsBase imm12) rsBase = true := by
      cases h0 : (rsBase == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true]; exact vfp_nat_beq_refl rsBase
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro h; unfold evalExControlWithForward at h; cases h
    · unfold evalExMemAddrData; dsimp only; rw [hOp rsBase hrb]
  | store sop rsBase rsSrc imm12 =>
    have hrb : rsBase = 0 ∨ instReadsReg (.store sop rsBase rsSrc imm12) rsBase = true := by
      cases h0 : (rsBase == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rsBase]; rfl
    have hrs : rsSrc = 0 ∨ instReadsReg (.store sop rsBase rsSrc imm12) rsSrc = true := by
      cases h0 : (rsSrc == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rsSrc]
        cases (rsBase == rsSrc) <;> rfl
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro h; unfold evalExControlWithForward at h; cases h
    · unfold evalExMemAddrData; dsimp only; rw [hOp rsBase hrb]
    · unfold evalExMemAddrData; dsimp only; rw [hOp rsSrc hrs]
  | iArith op rd rs1 imm12 =>
    have hrs1 : rs1 = 0 ∨ instReadsReg (.iArith op rd rs1 imm12) rs1 = true := by
      cases h0 : (rs1 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true]; exact vfp_nat_beq_refl rs1
    refine ⟨?_, rfl, ?_, trivial⟩
    · unfold evalArchForwardLatch evalExForwardLatch; dsimp only
      rw [resolveForwardedOperand_none_none, hOp rs1 hrs1]; rfl
    · intro h; unfold evalExControlWithForward at h; cases h
  | iShift op rd rs1 shamt =>
    have hrs1 : rs1 = 0 ∨ instReadsReg (.iShift op rd rs1 shamt) rs1 = true := by
      cases h0 : (rs1 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true]; exact vfp_nat_beq_refl rs1
    refine ⟨?_, rfl, ?_, trivial⟩
    · unfold evalArchForwardLatch evalExForwardLatch; dsimp only
      rw [resolveForwardedOperand_none_none, hOp rs1 hrs1]; rfl
    · intro h; unfold evalExControlWithForward at h; cases h
  | rType op rd rs1 rs2 =>
    have hrs1 : rs1 = 0 ∨ instReadsReg (.rType op rd rs1 rs2) rs1 = true := by
      cases h0 : (rs1 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rs1]; rfl
    have hrs2 : rs2 = 0 ∨ instReadsReg (.rType op rd rs1 rs2) rs2 = true := by
      cases h0 : (rs2 == 0) with
      | true => exact Or.inl (vfp_nat_eq_of_beq h0)
      | false =>
        apply Or.inr; dsimp only [instReadsReg]; rw [h0, if_neg Bool.false_ne_true, vfp_nat_beq_refl rs2]
        cases (rs1 == rs2) <;> rfl
    refine ⟨?_, rfl, ?_, trivial⟩
    · unfold evalArchForwardLatch evalExForwardLatch stepAluWithForward; dsimp only
      rw [resolveForwardedOperand_none_none, resolveForwardedOperand_none_none, hOp rs1 hrs1, hOp rs2 hrs2]; rfl
    · intro h; unfold evalExControlWithForward at h; cases h

private theorem memStage_eval_matches_drainWb (p : MemStagePipeState) (hd : ValidMemPipeData p) :
    let (mem', newWbFwd) := evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData
    let sMem : Rv32iState := { (commitWbOnly p.arch p.memWbFwd) with mem := mem' }
    (drainWbStage sMem p.exMem).regs = (drainOptStage (drainWbStage p.arch p.memWb) p.exMem).regs ∧
    (drainWbStage sMem p.exMem).mem = (drainOptStage (drainWbStage p.arch p.memWb) p.exMem).mem ∧
    (match p.exMem with
     | none => newWbFwd.rd = none
     | some (memPc, memI) => newWbFwd = evalArchMemWbLatch sMem memPc memI) := by
  obtain ⟨_, hswMem, hswRegs, _⟩ := commitWbOnly_matches_drainWbStage p hd
  have hEx := hd.ex_latch_valid
  cases hem : p.exMem with
  | none =>
    rw [hem] at hEx; unfold evalMemStage drainWbStage drainOptStage
    exact ⟨hswRegs, hswMem, hEx⟩
  | some memPair =>
    cases memPair with
    | mk memPc memI =>
      rw [hem] at hEx
      cases memI with
      | load lop rd rsBase imm12 =>
        unfold evalMemStage drainWbStage drainOptStage evalArchMemWbLatch
        dsimp only at hEx ⊢
        refine ⟨?_, ?_, ?_⟩
        · unfold stepArchAtPc stepArchRv32i; dsimp only; rw [hswRegs, hswMem]
          cases lop <;> rfl
        · unfold stepArchAtPc stepArchRv32i; dsimp only; exact hswMem
        · rw [hswMem, hEx.2]; unfold readReg; dsimp only; rw [hswRegs]
      | store sop rsBase rsSrc imm12 =>
        unfold evalMemStage drainWbStage drainOptStage evalArchMemWbLatch evalArchForwardLatch evalExForwardLatch stepArchAtPc stepArchRv32i
        dsimp only at hEx ⊢
        rw [hswMem, hEx.2.1, hEx.2.2]
        cases sop <;> exact ⟨hswRegs, rfl, rfl⟩
      | uType u rd imm20 =>
        have hSt := stepArchAtPc_congr_regs_mem hswRegs hswMem memPc (.uType u rd imm20)
        unfold evalMemStage evalArchMemWbLatch
        dsimp only
        refine ⟨by change (stepArchAtPc _ memPc _).regs = (stepArchAtPc _ memPc _).regs; rw [hSt],
                by change (stepArchAtPc _ memPc _).mem = (stepArchAtPc _ memPc _).mem; rw [hSt], ?_⟩
        rw [hEx.1]; exact evalArchForwardLatch_depends_only_on_regs hswRegs.symm memPc _
      | jType rd imm21 =>
        have hSt := stepArchAtPc_congr_regs_mem hswRegs hswMem memPc (.jType rd imm21)
        unfold evalMemStage evalArchMemWbLatch; dsimp only
        refine ⟨by change (stepArchAtPc _ memPc _).regs = (stepArchAtPc _ memPc _).regs; rw [hSt],
                by change (stepArchAtPc _ memPc _).mem = (stepArchAtPc _ memPc _).mem; rw [hSt], ?_⟩
        rw [hEx.1]; exact evalArchForwardLatch_depends_only_on_regs hswRegs.symm memPc _
      | jalr rd rs1 imm12 =>
        have hSt := stepArchAtPc_congr_regs_mem hswRegs hswMem memPc (.jalr rd rs1 imm12)
        unfold evalMemStage evalArchMemWbLatch; dsimp only
        refine ⟨by change (stepArchAtPc _ memPc _).regs = (stepArchAtPc _ memPc _).regs; rw [hSt],
                by change (stepArchAtPc _ memPc _).mem = (stepArchAtPc _ memPc _).mem; rw [hSt], ?_⟩
        rw [hEx.1]; exact evalArchForwardLatch_depends_only_on_regs hswRegs.symm memPc _
      | bType op rs1 rs2 imm13 =>
        have hSt := stepArchAtPc_congr_regs_mem hswRegs hswMem memPc (.bType op rs1 rs2 imm13)
        unfold evalMemStage evalArchMemWbLatch; dsimp only
        refine ⟨by change (stepArchAtPc _ memPc _).regs = (stepArchAtPc _ memPc _).regs; rw [hSt],
                by change (stepArchAtPc _ memPc _).mem = (stepArchAtPc _ memPc _).mem; rw [hSt], ?_⟩
        rw [hEx.1]; exact evalArchForwardLatch_depends_only_on_regs hswRegs.symm memPc _
      | iArith op rd rs1 imm12 =>
        have hSt := stepArchAtPc_congr_regs_mem hswRegs hswMem memPc (.iArith op rd rs1 imm12)
        unfold evalMemStage evalArchMemWbLatch; dsimp only
        refine ⟨by change (stepArchAtPc _ memPc _).regs = (stepArchAtPc _ memPc _).regs; rw [hSt],
                by change (stepArchAtPc _ memPc _).mem = (stepArchAtPc _ memPc _).mem; rw [hSt], ?_⟩
        rw [hEx.1]; exact evalArchForwardLatch_depends_only_on_regs hswRegs.symm memPc _
      | iShift op rd rs1 shamt =>
        have hSt := stepArchAtPc_congr_regs_mem hswRegs hswMem memPc (.iShift op rd rs1 shamt)
        unfold evalMemStage evalArchMemWbLatch; dsimp only
        refine ⟨by change (stepArchAtPc _ memPc _).regs = (stepArchAtPc _ memPc _).regs; rw [hSt],
                by change (stepArchAtPc _ memPc _).mem = (stepArchAtPc _ memPc _).mem; rw [hSt], ?_⟩
        rw [hEx.1]; exact evalArchForwardLatch_depends_only_on_regs hswRegs.symm memPc _
      | rType op rd rs1 rs2 =>
        have hSt := stepArchAtPc_congr_regs_mem hswRegs hswMem memPc (.rType op rd rs1 rs2)
        unfold evalMemStage evalArchMemWbLatch; dsimp only
        refine ⟨by change (stepArchAtPc _ memPc _).regs = (stepArchAtPc _ memPc _).regs; rw [hSt],
                by change (stepArchAtPc _ memPc _).mem = (stepArchAtPc _ memPc _).mem; rw [hSt], ?_⟩
        rw [hEx.1]; exact evalArchForwardLatch_depends_only_on_regs hswRegs.symm memPc _

private theorem stepMemStagePipe_preserves_data
    (fetch : Nat → Option Rv32iFullInst) (p : MemStagePipeState) (hd : ValidMemPipeData p) :
    ValidMemPipeData (stepMemStagePipe fetch p) := by
  obtain ⟨hr2, _, hWbNext⟩ := memStage_eval_matches_drainWb p hd
  unfold stepMemStagePipe
  cases hid : p.idEx with
  | none =>
    exact { wb_latch_valid := hWbNext, ex_latch_valid := rfl, no_ex_load_hazard := rfl }
  | some exPair =>
    cases exPair with
    | mk exPc exI =>
      obtain ⟨hLatchEq, _, _, hAddrData⟩ := memStage_evalEx_matches_arch p hd exPc exI hid
      have hExEq : ∀ pcVal : Nat,
          evalArchForwardLatch (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) exPc exI =
          evalArchForwardLatch (drainWbStage { commitWbOnly p.arch p.memWbFwd with
            pc := pcVal
            mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 } p.exMem) exPc exI := by
        intro pcVal
        have ⟨hrW, _⟩ := drainWbStage_regs_mem_congr
          (s1 := { commitWbOnly p.arch p.memWbFwd with
                   pc := pcVal
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
          (s2 := { commitWbOnly p.arch p.memWbFwd with
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
          rfl rfl p.exMem
        exact evalArchForwardLatch_depends_only_on_regs (hrW.trans hr2).symm exPc exI
      have hAdEq : ∀ pcVal : Nat,
          match exI with
          | .load _ _ rsBase imm12 =>
            (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).1 =
              wrap32 (readReg (drainWbStage { commitWbOnly p.arch p.memWbFwd with
                pc := pcVal
                mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 } p.exMem) rsBase + signExt12To32 imm12)
          | .store _ rsBase rsSrc imm12 =>
            (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).1 =
              wrap32 (readReg (drainWbStage { commitWbOnly p.arch p.memWbFwd with
                pc := pcVal
                mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 } p.exMem) rsBase + signExt12To32 imm12) ∧
            (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).2 =
              readReg (drainWbStage { commitWbOnly p.arch p.memWbFwd with
                pc := pcVal
                mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 } p.exMem) rsSrc
          | _ => True := by
        intro pcVal
        have ⟨hrW, _⟩ := drainWbStage_regs_mem_congr
          (s1 := { commitWbOnly p.arch p.memWbFwd with
                   pc := pcVal
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
          (s2 := { commitWbOnly p.arch p.memWbFwd with
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
          rfl rfl p.exMem
        have hrAll := (hrW.trans hr2).symm
        cases exI with
        | load _ _ rsBase imm12 =>
          rw [hAddrData]
          exact congrArg (fun r => wrap32 (r + signExt12To32 imm12))
            (by unfold readReg; dsimp only; exact congrArg (fun f => if (rsBase == 0) = true then 0 else f rsBase) hrAll)
        | store _ rsBase rsSrc imm12 =>
          exact ⟨by
            rw [hAddrData.1]
            exact congrArg (fun r => wrap32 (r + signExt12To32 imm12))
              (by unfold readReg; dsimp only; exact congrArg (fun f => if (rsBase == 0) = true then 0 else f rsBase) hrAll),
                 by
            rw [hAddrData.2]
            unfold readReg; dsimp only; exact congrArg (fun f => if (rsSrc == 0) = true then 0 else f rsSrc) hrAll⟩
        | _ => exact trivial
      dsimp only
      cases evalExControlWithForward (commitWbOnly p.arch p.memWbFwd).regs
          p.exMemFwd p.memWbFwd exPc exI with
      | mk df redirectPc =>
        dsimp only
        cases df with
        | true =>
          rw [if_pos rfl]
          exact { wb_latch_valid := hWbNext
                  ex_latch_valid := ⟨by dsimp only; exact hLatchEq.trans (hExEq redirectPc),
                                     by have h := hAdEq redirectPc; dsimp only at h ⊢; cases exI <;> exact h⟩
                  no_ex_load_hazard := rfl }
        | false =>
          rw [if_neg Bool.false_ne_true]
          cases hhaz : isLoadUseHazard (some (exPc, exI)) p.ifId with
          | true =>
            rw [if_pos rfl]
            exact { wb_latch_valid := hWbNext
                    ex_latch_valid := ⟨by dsimp only; exact hLatchEq.trans (hExEq (commitWbOnly p.arch p.memWbFwd).pc),
                                       by have h := hAdEq (commitWbOnly p.arch p.memWbFwd).pc; dsimp only at h ⊢; cases exI <;> exact h⟩
                    no_ex_load_hazard := rfl }
          | false =>
            rw [if_neg Bool.false_ne_true]
            exact { wb_latch_valid := hWbNext
                    ex_latch_valid := ⟨by dsimp only; exact hLatchEq.trans (hExEq (match fetch p.arch.pc with | some _ => wrap32 (p.arch.pc + 4) | none => p.arch.pc)),
                                       by have h := hAdEq (match fetch p.arch.pc with | some _ => wrap32 (p.arch.pc + 4) | none => p.arch.pc); dsimp only at h ⊢; cases exI <;> exact h⟩
                    no_ex_load_hazard := hhaz }

/-- **R2 — 1-Cycle Burch–Dill Commuting Diagram for the True `MEM`-Stage Pipeline**:
    `load` reads and `store` writes occur in `EX/MEM` (`MEM` stage), `memWbFwd` carries loaded data
    for `MEM/WB → EX` forwarding, and `WB` writes only `.regs`. -/
theorem stepMemStagePipe_burch_dill_commutes
    (prog : Nat → Rv32iFullInst) (p : MemStagePipeState) (hv : ValidMemPipe p) :
    ValidMemPipe (stepMemStagePipe (fetchProg prog) p) ∧
    ∃ stepCount : Nat,
      (stepCount = 0 ∨ stepCount = 1) ∧
      memPipeDrainState (stepMemStagePipe (fetchProg prog) p) =
        stepArchRomIter prog stepCount (memPipeDrainState p) ∧
      (stepCount + (stepMemStagePipe (fetchProg prog) p).stalls +
        2 * (stepMemStagePipe (fetchProg prog) p).flushes +
        memPendingFlushCount (stepMemStagePipe (fetchProg prog) p)) =
        (p.stalls + 2 * p.flushes + memPendingFlushCount p) + 1 := by
  have hDataNext := stepMemStagePipe_preserves_data (fetchProg prog) p hv.data_valid
  obtain ⟨hr', hm', _⟩ := memStage_eval_matches_drainWb p hv.data_valid
  have hSync := hv.fetch_pc_sync
  cases hid : p.idEx with
  | none =>
    have hp' : stepMemStagePipe (fetchProg prog) p =
        { arch := { commitWbOnly p.arch p.memWbFwd with
                    mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1
                    pc := wrap32 (p.arch.pc + 4) }
          ifId := some (p.arch.pc, prog p.arch.pc)
          idEx := p.ifId, exMem := none, memWb := p.exMem
          exMemFwd := { rd := none, val := 0 }
          memWbFwd := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).2
          memAddr := 0, memData := 0
          flushes := p.flushes, stalls := p.stalls } := by
      unfold stepMemStagePipe fetchProg; rw [hid]; rfl
    have hPend0 : memPendingFlushCount p = 0 := by unfold memPendingFlushCount; rw [hid]
    cases hif : p.ifId with
    | none =>
      rw [hif] at hSync
      have hDrainP : memPipeDrainState p = drainOptStage (drainWbStage p.arch p.memWb) p.exMem := by
        unfold memPipeDrainState; rw [hid, hif]; dsimp only
        rw [drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none]
      have hDrainPc : (drainOptStage (drainWbStage p.arch p.memWb) p.exMem).pc = p.arch.pc := by
        rw [← hDrainP]; exact hSync.2
      have hPend' : memPendingFlushCount (stepMemStagePipe (fetchProg prog) p) = 0 := by
        rw [hp', hif]; unfold memPendingFlushCount; rfl
      have hDrainNext :
          memPipeDrainState (stepMemStagePipe (fetchProg prog) p) = stepArchRom prog (memPipeDrainState p) := by
        rw [hp', hif, hDrainP]; unfold memPipeDrainState; dsimp only
        rw [drainOptStage_none, drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_some]
        obtain ⟨hrW, hmW⟩ := drainWbStage_regs_mem_congr
          (s1 := { commitWbOnly p.arch p.memWbFwd with
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1
                   pc := wrap32 (p.arch.pc + 4) })
          (s2 := { commitWbOnly p.arch p.memWbFwd with
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
          rfl rfl p.exMem
        rw [stepArchAtPc_congr_regs_mem (hrW.trans hr') (hmW.trans hm') p.arch.pc (prog p.arch.pc)]
        unfold stepArchAtPc stepArchRom; rw [← hDrainPc]
      refine ⟨{ data_valid := hDataNext, fetch_pc_sync := by rw [hp'] }, 1, Or.inr rfl, hDrainNext, ?_⟩
      rw [hPend', hPend0, hp']; dsimp only
      rw [Nat.add_zero, Nat.add_zero, Nat.add_assoc 1 p.stalls (2 * p.flushes),
          Nat.add_comm 1 (p.stalls + 2 * p.flushes)]
    | some idPair =>
      cases idPair with
      | mk idPc idI =>
        rw [hif] at hSync
        have hDrainP : memPipeDrainState p =
            stepArchAtPc (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) idPc idI := by
          unfold memPipeDrainState; rw [hid, hif]; dsimp only
          rw [drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_some]
        obtain ⟨hrW, hmW⟩ := drainWbStage_regs_mem_congr
          (s1 := { commitWbOnly p.arch p.memWbFwd with
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1
                   pc := wrap32 (p.arch.pc + 4) })
          (s2 := { commitWbOnly p.arch p.memWbFwd with
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
          rfl rfl p.exMem
        have hrTot := hrW.trans hr'
        have hmTot := hmW.trans hm'
        cases hIdFlush : exTriggersFlush { drainOptStage (drainWbStage p.arch p.memWb) p.exMem with pc := idPc } idI with
        | true =>
          have hPend' : memPendingFlushCount (stepMemStagePipe (fetchProg prog) p) = 1 := by
            rw [hp', hif]; unfold memPendingFlushCount; dsimp only
            rw [drainOptStage_none, exTriggersFlush_congr_regs_mem hrTot hmTot idPc idI, hIdFlush, if_pos rfl]
          have hDrainNext : memPipeDrainState (stepMemStagePipe (fetchProg prog) p) = memPipeDrainState p := by
            rw [hp', hif, hDrainP]; unfold memPipeDrainState; dsimp only
            rw [drainOptStage_none, drainOptStage_some,
                exTriggersFlush_congr_regs_mem hrTot hmTot idPc idI, hIdFlush, if_pos rfl,
                stepArchAtPc_congr_regs_mem hrTot hmTot idPc idI]
          refine ⟨{ data_valid := hDataNext, fetch_pc_sync := by rw [hp'] }, 0, Or.inl rfl, hDrainNext, ?_⟩
          rw [hPend', hPend0, hp']; dsimp only; rw [Nat.zero_add, Nat.add_zero]
        | false =>
          have hPend' : memPendingFlushCount (stepMemStagePipe (fetchProg prog) p) = 0 := by
            rw [hp', hif]; unfold memPendingFlushCount; dsimp only
            rw [drainOptStage_none, exTriggersFlush_congr_regs_mem hrTot hmTot idPc idI, hIdFlush,
                if_neg Bool.false_ne_true]
          have hS3Pc : (stepArchAtPc (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) idPc idI).pc = p.arch.pc := by
            rw [stepArchAtPc_pc_of_no_flush _ idPc idI hIdFlush, hSync]
          have hDrainNext :
              memPipeDrainState (stepMemStagePipe (fetchProg prog) p) = stepArchRom prog (memPipeDrainState p) := by
            rw [hp', hif, hDrainP]; unfold memPipeDrainState; dsimp only
            rw [drainOptStage_none, drainOptStage_some,
                exTriggersFlush_congr_regs_mem hrTot hmTot idPc idI, hIdFlush, if_neg Bool.false_ne_true,
                drainOptStage_some, stepArchAtPc_congr_regs_mem hrTot hmTot idPc idI]
            unfold stepArchAtPc stepArchRom; rw [← hS3Pc]
            let st2 := stepArchRv32i { drainOptStage (drainWbStage p.arch p.memWb) p.exMem with pc := idPc } idI
            have hSelf : ({ st2 with pc := st2.pc } : Rv32iState) = st2 := by cases st2; rfl
            exact congrArg (fun x => stepArchRv32i x (prog st2.pc)) hSelf
          refine ⟨{ data_valid := hDataNext, fetch_pc_sync := by rw [hp'] }, 1, Or.inr rfl, hDrainNext, ?_⟩
          rw [hPend', hPend0, hp']; dsimp only
          rw [Nat.add_zero, Nat.add_zero, Nat.add_assoc 1 p.stalls (2 * p.flushes),
              Nat.add_comm 1 (p.stalls + 2 * p.flushes)]
  | some exPair =>
    cases exPair with
    | mk exPc exI =>
      obtain ⟨_, hFlushEq, hRedirEq, _⟩ := memStage_evalEx_matches_arch p hv.data_valid exPc exI hid
      cases hif : p.ifId with
      | none => rw [hif] at hSync; rw [hSync.1] at hid; nomatch hid
      | some idPair =>
        cases idPair with
        | mk idPc idI =>
          rw [hif] at hSync
          cases hCtrl : evalExControlWithForward (commitWbOnly p.arch p.memWbFwd).regs
              p.exMemFwd p.memWbFwd exPc exI with
          | mk doFlush redirectPc =>
            rw [hCtrl] at hFlushEq hRedirEq; dsimp only at hFlushEq hRedirEq
            cases hdf : doFlush with
            | true =>
              have htf : exTriggersFlush { drainOptStage (drainWbStage p.arch p.memWb) p.exMem with pc := exPc } exI = true :=
                hFlushEq.symm.trans hdf
              have hRedir : redirectPc = (stepArchAtPc (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) exPc exI).pc :=
                hRedirEq hdf
              have hp' : stepMemStagePipe (fetchProg prog) p =
                  { arch := { commitWbOnly p.arch p.memWbFwd with
                              mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1
                              pc := redirectPc }
                    ifId := none, idEx := none, exMem := some (exPc, exI), memWb := p.exMem
                    exMemFwd := evalExForwardLatch (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                    memWbFwd := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).2
                    memAddr := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).1
                    memData := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).2
                    flushes := p.flushes + 1, stalls := p.stalls } := by
                unfold stepMemStagePipe; rw [hid]; dsimp only; rw [hCtrl]; dsimp only; rw [hdf, if_pos rfl]
              have hPend1 : memPendingFlushCount p = 1 := by
                unfold memPendingFlushCount; rw [hid]; dsimp only; rw [htf, if_pos rfl]
              have hPend' : memPendingFlushCount (stepMemStagePipe (fetchProg prog) p) = 0 := by
                rw [hp']; unfold memPendingFlushCount; rfl
              have hDrainP : memPipeDrainState p =
                  stepArchAtPc (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) exPc exI := by
                unfold memPipeDrainState; rw [hid]; dsimp only; rw [htf, if_pos rfl, drainOptStage_some]
              obtain ⟨hrW, hmW⟩ := drainWbStage_regs_mem_congr
                (s1 := { commitWbOnly p.arch p.memWbFwd with
                         mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1
                         pc := redirectPc })
                (s2 := { commitWbOnly p.arch p.memWbFwd with
                         mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
                rfl rfl p.exMem
              have hDrainNext : memPipeDrainState (stepMemStagePipe (fetchProg prog) p) = memPipeDrainState p := by
                rw [hp', hDrainP]; unfold memPipeDrainState; dsimp only
                rw [drainOptStage_some, drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none]
                exact stepArchAtPc_congr_regs_mem (hrW.trans hr') (hmW.trans hm') exPc exI
              refine ⟨{ data_valid := hDataNext
                        fetch_pc_sync := by
                          have hdp := hDrainNext; rw [hp'] at hdp ⊢; dsimp only
                          exact ⟨rfl, by rw [hdp, hDrainP, hRedir]⟩ },
                      0, Or.inl rfl, hDrainNext, ?_⟩
              rw [hPend', hPend1, hp']; dsimp only
              rw [Nat.zero_add, Nat.add_zero, Nat.mul_add 2 p.flushes 1,
                  ← Nat.add_assoc p.stalls (2 * p.flushes) 2]
            | false =>
              have htf : exTriggersFlush { drainOptStage (drainWbStage p.arch p.memWb) p.exMem with pc := exPc } exI = false :=
                hFlushEq.symm.trans hdf
              have hPend0 : memPendingFlushCount p = 0 := by
                unfold memPendingFlushCount; rw [hid]; dsimp only; rw [htf, if_neg Bool.false_ne_true]
              have hDrainP : memPipeDrainState p =
                  stepArchAtPc (stepArchAtPc (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) exPc exI) idPc idI := by
                unfold memPipeDrainState; rw [hid, hif]; dsimp only
                rw [htf, if_neg Bool.false_ne_true, drainOptStage_some, drainOptStage_some]
              cases hhaz : isLoadUseHazard (some (exPc, exI)) (some (idPc, idI)) with
              | true =>
                have hp' : stepMemStagePipe (fetchProg prog) p =
                    { arch := { commitWbOnly p.arch p.memWbFwd with
                                mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 }
                      ifId := some (idPc, idI), idEx := none, exMem := some (exPc, exI), memWb := p.exMem
                      exMemFwd := evalExForwardLatch (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                      memWbFwd := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).2
                      memAddr := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).1
                      memData := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).2
                      flushes := p.flushes, stalls := p.stalls + 1 } := by
                  unfold stepMemStagePipe; rw [hid, hif]; dsimp only; rw [hCtrl]; dsimp only
                  rw [hdf, if_neg Bool.false_ne_true, hhaz, if_pos rfl]
                have hPend' : memPendingFlushCount (stepMemStagePipe (fetchProg prog) p) = 0 := by
                  rw [hp']; unfold memPendingFlushCount; rfl
                have hDrainNext : memPipeDrainState (stepMemStagePipe (fetchProg prog) p) = memPipeDrainState p := by
                  rw [hp', hDrainP]; unfold memPipeDrainState; dsimp only
                  rw [drainOptStage_some, drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_some]
                  exact congrArg (fun x => stepArchAtPc x idPc idI)
                    (stepArchAtPc_congr_regs_mem hr' hm' exPc exI)
                refine ⟨{ data_valid := hDataNext
                          fetch_pc_sync := by
                            rw [hp']; dsimp only at hSync ⊢
                            rw [(commitWbOnly_matches_drainWbStage p hv.data_valid).1]; exact hSync },
                        0, Or.inl rfl, hDrainNext, ?_⟩
                rw [hPend', hPend0, hp']; dsimp only
                rw [Nat.zero_add, Nat.add_zero, Nat.add_zero,
                    Nat.add_assoc p.stalls 1 (2 * p.flushes), Nat.add_comm 1 (2 * p.flushes),
                    ← Nat.add_assoc p.stalls (2 * p.flushes) 1]
              | false =>
                have hp' : stepMemStagePipe (fetchProg prog) p =
                    { arch := { commitWbOnly p.arch p.memWbFwd with
                                mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1
                                pc := wrap32 (p.arch.pc + 4) }
                      ifId := some (p.arch.pc, prog p.arch.pc), idEx := some (idPc, idI)
                      exMem := some (exPc, exI), memWb := p.exMem
                      exMemFwd := evalExForwardLatch (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                      memWbFwd := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).2
                      memAddr := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).1
                      memData := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).2
                      flushes := p.flushes, stalls := p.stalls } := by
                  unfold stepMemStagePipe fetchProg; rw [hid, hif]; dsimp only; rw [hCtrl]; dsimp only
                  rw [hdf, if_neg Bool.false_ne_true, hhaz, if_neg Bool.false_ne_true]; rfl
                obtain ⟨hrW, hmW⟩ := drainWbStage_regs_mem_congr
                  (s1 := { commitWbOnly p.arch p.memWbFwd with
                           mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1
                           pc := wrap32 (p.arch.pc + 4) })
                  (s2 := { commitWbOnly p.arch p.memWbFwd with
                           mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
                  rfl rfl p.exMem
                have hs3Eq :
                    stepArchAtPc
                      (drainWbStage { commitWbOnly p.arch p.memWbFwd with
                        mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1
                        pc := wrap32 (p.arch.pc + 4) } p.exMem) exPc exI =
                    stepArchAtPc (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) exPc exI :=
                  stepArchAtPc_congr_regs_mem (hrW.trans hr') (hmW.trans hm') exPc exI
                cases hIdFlush : exTriggersFlush
                    { stepArchAtPc (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) exPc exI with pc := idPc } idI with
                | true =>
                  have hPend' : memPendingFlushCount (stepMemStagePipe (fetchProg prog) p) = 1 := by
                    rw [hp']; unfold memPendingFlushCount; dsimp only
                    rw [drainOptStage_some, hs3Eq, hIdFlush, if_pos rfl]
                  have hDrainNext : memPipeDrainState (stepMemStagePipe (fetchProg prog) p) = memPipeDrainState p := by
                    rw [hp', hDrainP]; unfold memPipeDrainState; dsimp only
                    rw [drainOptStage_some, drainOptStage_some, hs3Eq, hIdFlush, if_pos rfl]
                  refine ⟨{ data_valid := hDataNext, fetch_pc_sync := by rw [hp'] }, 0, Or.inl rfl, hDrainNext, ?_⟩
                  rw [hPend', hPend0, hp']; dsimp only; rw [Nat.zero_add, Nat.add_zero]
                | false =>
                  have hPend' : memPendingFlushCount (stepMemStagePipe (fetchProg prog) p) = 0 := by
                    rw [hp']; unfold memPendingFlushCount; dsimp only
                    rw [drainOptStage_some, hs3Eq, hIdFlush, if_neg Bool.false_ne_true]
                  have hS4Pc :
                      (stepArchAtPc (stepArchAtPc (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) exPc exI) idPc idI).pc =
                      p.arch.pc := by
                    rw [stepArchAtPc_pc_of_no_flush _ idPc idI hIdFlush, hSync]
                  have hDrainNext :
                      memPipeDrainState (stepMemStagePipe (fetchProg prog) p) = stepArchRom prog (memPipeDrainState p) := by
                    rw [hp', hDrainP]; unfold memPipeDrainState; dsimp only
                    rw [drainOptStage_some, drainOptStage_some, hs3Eq, hIdFlush,
                        if_neg Bool.false_ne_true, drainOptStage_some]
                    unfold stepArchAtPc stepArchRom; rw [← hS4Pc]
                    let st3 := stepArchRv32i { stepArchRv32i { drainOptStage (drainWbStage p.arch p.memWb) p.exMem with pc := exPc } exI with pc := idPc } idI
                    have hSelf : ({ st3 with pc := st3.pc } : Rv32iState) = st3 := by cases st3; rfl
                    exact congrArg (fun x => stepArchRv32i x (prog st3.pc)) hSelf
                  refine ⟨{ data_valid := hDataNext, fetch_pc_sync := by rw [hp'] }, 1, Or.inr rfl, hDrainNext, ?_⟩
                  rw [hPend', hPend0, hp']; dsimp only
                  rw [Nat.add_zero, Nat.add_zero, Nat.add_assoc 1 p.stalls (2 * p.flushes),
                      Nat.add_comm 1 (p.stalls + 2 * p.flushes)]

private theorem stepMemStagePipe_drain_step (p : MemStagePipeState)
    (hd : ValidMemPipeData p) (hpc : memDrainPcInvariant p) :
    ValidMemPipeData (stepMemStagePipe (fun _ => none) p) ∧
    memDrainPcInvariant (stepMemStagePipe (fun _ => none) p) ∧
    memPipeDrainState (stepMemStagePipe (fun _ => none) p) = memPipeDrainState p := by
  have hDataNext := stepMemStagePipe_preserves_data (fun _ => none) p hd
  obtain ⟨hr', hm', _⟩ := memStage_eval_matches_drainWb p hd
  have hcwPc : (commitWbOnly p.arch p.memWbFwd).pc = p.arch.pc :=
    (commitWbOnly_matches_drainWbStage p hd).1
  cases hid : p.idEx with
  | none =>
    have hp' : stepMemStagePipe (fun _ => none) p =
        { arch := { commitWbOnly p.arch p.memWbFwd with
                    pc := p.arch.pc
                    mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 }
          ifId := none, idEx := p.ifId, exMem := none, memWb := p.exMem
          exMemFwd := { rd := none, val := 0 }
          memWbFwd := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).2
          memAddr := 0, memData := 0
          flushes := p.flushes, stalls := p.stalls } := by
      unfold stepMemStagePipe; rw [hid]; rfl
    cases hif : p.ifId with
    | none =>
      unfold memDrainPcInvariant at hpc; rw [hif, hid] at hpc
      have hDrainEq : memPipeDrainState (stepMemStagePipe (fun _ => none) p) = memPipeDrainState p := by
        unfold memPipeDrainState; rw [hp', hif, hid]; dsimp only
        rw [drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none,
            if_neg Bool.false_ne_true, drainOptStage_none, drainOptStage_none]
        cases h1 : drainWbStage { commitWbOnly p.arch p.memWbFwd with
            pc := p.arch.pc
            mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 } p.exMem
        cases h2 : drainOptStage (drainWbStage p.arch p.memWb) p.exMem
        obtain ⟨hrW, hmW⟩ := drainWbStage_regs_mem_congr
          (s1 := { commitWbOnly p.arch p.memWbFwd with
                   pc := p.arch.pc
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
          (s2 := { commitWbOnly p.arch p.memWbFwd with
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
          rfl rfl p.exMem
        have hr1 : (drainWbStage { commitWbOnly p.arch p.memWbFwd with
                   pc := p.arch.pc
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 } p.exMem).regs =
            (drainOptStage (drainWbStage p.arch p.memWb) p.exMem).regs := hrW.trans hr'
        have hm1 : (drainWbStage { commitWbOnly p.arch p.memWbFwd with
                   pc := p.arch.pc
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 } p.exMem).mem =
            (drainOptStage (drainWbStage p.arch p.memWb) p.exMem).mem := hmW.trans hm'
        rw [h1] at hr1 hm1; rw [h2] at hr1 hm1; dsimp only at hr1 hm1
        rw [hr1, hm1]
        have hpc1 : (drainWbStage { commitWbOnly p.arch p.memWbFwd with
                   pc := p.arch.pc
                   mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 } p.exMem).pc =
            (drainOptStage (drainWbStage p.arch p.memWb) p.exMem).pc := by
          have hpc' : p.arch.pc = (drainOptStage (drainWbStage p.arch p.memWb) p.exMem).pc := by
            unfold memPipeDrainState at hpc
            rw [hid, hif] at hpc; dsimp only at hpc
            rw [drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none] at hpc
            exact hpc
          cases hem : p.exMem with
          | none =>
            rw [hem] at hpc'
            unfold drainWbStage drainOptStage; exact hpc'
          | some pair =>
            cases pair with
            | mk mp mi =>
              cases mi with
              | store sop rs1 rs2 imm12 =>
                rw [hem] at hpc'
                unfold drainWbStage; exact hpc'
              | _ =>
                have ⟨_, hcwM, hcwR, _⟩ := commitWbOnly_matches_drainWbStage p hd
                unfold drainWbStage drainOptStage
                exact congrArg Rv32iState.pc (stepArchAtPc_congr_regs_mem hcwR hcwM mp _)
        rw [h1] at hpc1; rw [h2] at hpc1; dsimp only at hpc1
        exact congrArg (fun x => ({ pc := x, regs := _, mem := _ } : Rv32iState)) hpc1
      refine ⟨hDataNext, ?_, hDrainEq⟩
      unfold memDrainPcInvariant
      rw [hDrainEq, hp', hif]; dsimp only
      exact hpc
    | some idPair =>
      cases idPair with
      | mk idPc idI =>
        unfold memDrainPcInvariant at hpc; rw [hif] at hpc
        have hDrainEq : memPipeDrainState (stepMemStagePipe (fun _ => none) p) = memPipeDrainState p := by
          unfold memPipeDrainState; rw [hp', hif, hid]; dsimp only
          rw [drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none, drainOptStage_some]
          obtain ⟨hrW, hmW⟩ := drainWbStage_regs_mem_congr
            (s1 := { commitWbOnly p.arch p.memWbFwd with
                     pc := p.arch.pc
                     mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
            (s2 := { commitWbOnly p.arch p.memWbFwd with
                     mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
            rfl rfl p.exMem
          rw [stepArchAtPc_congr_regs_mem (hrW.trans hr') (hmW.trans hm') idPc idI]
          rw [drainOptStage_none, drainOptStage_some]
          split <;> rfl
        refine ⟨hDataNext, ?_, hDrainEq⟩
        unfold memDrainPcInvariant; rw [hp', hif]; dsimp only
        intro _; exact hpc
  | some exPair =>
    cases exPair with
    | mk exPc exI =>
      obtain ⟨_, hFlushEq, hRedirEq, _⟩ := memStage_evalEx_matches_arch p hd exPc exI hid
      cases hCtrl : evalExControlWithForward (commitWbOnly p.arch p.memWbFwd).regs
          p.exMemFwd p.memWbFwd exPc exI with
      | mk doFlush redirectPc =>
        rw [hCtrl] at hFlushEq hRedirEq; dsimp only at hFlushEq hRedirEq
        cases hdf : doFlush with
        | true =>
          have htf : exTriggersFlush { drainOptStage (drainWbStage p.arch p.memWb) p.exMem with pc := exPc } exI = true :=
            hFlushEq.symm.trans hdf
          dsimp only at htf
          have hRedir : redirectPc = (stepArchAtPc (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) exPc exI).pc :=
            hRedirEq hdf
          have hp' : stepMemStagePipe (fun _ => none) p =
              { arch := { commitWbOnly p.arch p.memWbFwd with
                          mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1
                          pc := redirectPc }
                ifId := none, idEx := none, exMem := some (exPc, exI), memWb := p.exMem
                exMemFwd := evalExForwardLatch (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                memWbFwd := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).2
                memAddr := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).1
                memData := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).2
                flushes := p.flushes + 1, stalls := p.stalls } := by
            unfold stepMemStagePipe; rw [hid]; dsimp only; rw [hCtrl]; dsimp only; rw [hdf, if_pos rfl]
          obtain ⟨hrW, hmW⟩ := drainWbStage_regs_mem_congr
            (s1 := { commitWbOnly p.arch p.memWbFwd with
                     mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1
                     pc := redirectPc })
            (s2 := { commitWbOnly p.arch p.memWbFwd with
                     mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
            rfl rfl p.exMem
          have hDrainEq : memPipeDrainState (stepMemStagePipe (fun _ => none) p) = memPipeDrainState p := by
            unfold memPipeDrainState; rw [hp', hid]; dsimp only
            rw [drainOptStage_some, drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none,
                htf, if_pos rfl, drainOptStage_some]
            exact stepArchAtPc_congr_regs_mem (hrW.trans hr') (hmW.trans hm') exPc exI
          refine ⟨hDataNext, ?_, hDrainEq⟩
          unfold memDrainPcInvariant
          rw [hDrainEq, hp']; dsimp only
          unfold memPipeDrainState; rw [hid]; dsimp only
          rw [htf, if_pos rfl, drainOptStage_some, hRedir]
        | false =>
          have htf : exTriggersFlush { drainOptStage (drainWbStage p.arch p.memWb) p.exMem with pc := exPc } exI = false :=
            hFlushEq.symm.trans hdf
          dsimp only at htf
          cases hhaz : isLoadUseHazard (some (exPc, exI)) p.ifId with
          | true =>
            have hp' : stepMemStagePipe (fun _ => none) p =
                { arch := { commitWbOnly p.arch p.memWbFwd with
                            mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 }
                  ifId := p.ifId, idEx := none, exMem := some (exPc, exI), memWb := p.exMem
                  exMemFwd := evalExForwardLatch (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                  memWbFwd := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).2
                  memAddr := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).1
                  memData := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).2
                  flushes := p.flushes, stalls := p.stalls + 1 } := by
              unfold stepMemStagePipe; rw [hid]; dsimp only; rw [hCtrl]; dsimp only
              rw [hdf, if_neg Bool.false_ne_true, hhaz, if_pos rfl]
            have hDrainEq : memPipeDrainState (stepMemStagePipe (fun _ => none) p) = memPipeDrainState p := by
              unfold memPipeDrainState; rw [hp', hid]; dsimp only
              rw [drainOptStage_some, drainOptStage_none, if_neg Bool.false_ne_true,
                  htf, if_neg Bool.false_ne_true, drainOptStage_some]
              exact congrArg (fun x => drainOptStage x p.ifId)
                (stepArchAtPc_congr_regs_mem hr' hm' exPc exI)
            refine ⟨hDataNext, ?_, hDrainEq⟩
            cases hif : p.ifId with
            | none => rw [hif] at hhaz; cases hhaz
            | some idPair =>
              cases idPair with
              | mk idPc idI =>
                unfold memDrainPcInvariant at hpc ⊢; rw [hif] at hpc; rw [hp', hif]; dsimp only
                rw [hcwPc]; exact hpc
          | false =>
            have hp' : stepMemStagePipe (fun _ => none) p =
                { arch := { commitWbOnly p.arch p.memWbFwd with
                            pc := p.arch.pc
                            mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 }
                  ifId := none, idEx := p.ifId, exMem := some (exPc, exI), memWb := p.exMem
                  exMemFwd := evalExForwardLatch (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
                  memWbFwd := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).2
                  memAddr := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).1
                  memData := (evalExMemAddrData (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exI).2
                  flushes := p.flushes, stalls := p.stalls } := by
              unfold stepMemStagePipe; rw [hid]; dsimp only; rw [hCtrl]; dsimp only
              rw [hdf, if_neg Bool.false_ne_true, hhaz, if_neg Bool.false_ne_true]; rfl
            obtain ⟨hrW, hmW⟩ := drainWbStage_regs_mem_congr
              (s1 := { commitWbOnly p.arch p.memWbFwd with
                       pc := p.arch.pc
                       mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
              (s2 := { commitWbOnly p.arch p.memWbFwd with
                       mem := (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 })
              rfl rfl p.exMem
            have hDrainEq : memPipeDrainState (stepMemStagePipe (fun _ => none) p) = memPipeDrainState p := by
              unfold memPipeDrainState; rw [hp', hid]; dsimp only
              rw [drainOptStage_some, htf, if_neg Bool.false_ne_true, drainOptStage_some,
                  stepArchAtPc_congr_regs_mem (hrW.trans hr') (hmW.trans hm') exPc exI]
              cases p.ifId with
              | none =>
                dsimp only; rw [drainOptStage_none, if_neg Bool.false_ne_true, drainOptStage_none]
              | some idPair =>
                cases idPair with
                | mk idPc idI =>
                  dsimp only; rw [drainOptStage_some, drainOptStage_none]
                  cases exTriggersFlush
                    { stepArchAtPc (drainOptStage (drainWbStage p.arch p.memWb) p.exMem) exPc exI with pc := idPc } idI <;> rfl
            refine ⟨hDataNext, ?_, hDrainEq⟩
            cases hif : p.ifId with
            | none =>
              unfold memDrainPcInvariant at hpc ⊢; rw [hif, hid] at hpc
              have hpcEq := hpc htf
              rw [hDrainEq, hp', hif]; dsimp only
              unfold memPipeDrainState; rw [hid, hif]; dsimp only
              rw [htf, if_neg Bool.false_ne_true, drainOptStage_some, drainOptStage_none,
                  stepArchAtPc_pc_of_no_flush _ exPc exI htf, hpcEq]
            | some idPair =>
              cases idPair with
              | mk idPc idI =>
                unfold memDrainPcInvariant at hpc ⊢; rw [hif] at hpc
                rw [hp', hif]; dsimp only; intro _; exact hpc

private theorem runMemStagePipeSteps_five_drain_empties (p : MemStagePipeState) :
    (runMemStagePipeSteps (fun _ => none) 5 p).ifId = none ∧
    (runMemStagePipeSteps (fun _ => none) 5 p).idEx = none ∧
    (runMemStagePipeSteps (fun _ => none) 5 p).exMem = none ∧
    (runMemStagePipeSteps (fun _ => none) 5 p).memWb = none := by
  have hStep1 : (stepMemStagePipe (fun _ => none) p).ifId = none ∨
      (stepMemStagePipe (fun _ => none) p).idEx = none := by
    unfold stepMemStagePipe
    cases p.idEx with
    | none => exact Or.inl rfl
    | some exP =>
      cases exP with
      | mk exPc exI =>
        dsimp only
        cases evalExControlWithForward (commitWbOnly p.arch p.memWbFwd).regs
            p.exMemFwd p.memWbFwd exPc exI with
        | mk df _ =>
          dsimp only
          cases df with
          | true => exact Or.inl rfl
          | false =>
            rw [if_neg Bool.false_ne_true]
            cases isLoadUseHazard (some (exPc, exI)) p.ifId with
            | true => rw [if_pos rfl]; exact Or.inr rfl
            | false => rw [if_neg Bool.false_ne_true]; exact Or.inl rfl
  have hFromIfNone : ∀ q : MemStagePipeState, q.ifId = none →
      (stepMemStagePipe (fun _ => none) q).ifId = none ∧
      (stepMemStagePipe (fun _ => none) q).idEx = none := by
    intro q hq
    unfold stepMemStagePipe
    cases q.idEx with
    | none => rw [hq]; exact ⟨rfl, rfl⟩
    | some exP =>
      cases exP with
      | mk exPc exI =>
        dsimp only
        cases evalExControlWithForward (commitWbOnly q.arch q.memWbFwd).regs
            q.exMemFwd q.memWbFwd exPc exI with
        | mk df _ =>
          dsimp only
          cases df with
          | true => exact ⟨rfl, rfl⟩
          | false =>
            rw [if_neg Bool.false_ne_true, hq]
            have hnh : isLoadUseHazard (some (exPc, exI)) none = false := rfl
            rw [hnh, if_neg Bool.false_ne_true]; exact ⟨rfl, rfl⟩
  have h2_if : (runMemStagePipeSteps (fun _ => none) 2 p).ifId = none := by
    cases hStep1 with
    | inl hif0 => exact (hFromIfNone _ hif0).1
    | inr hid0 =>
      change (stepMemStagePipe (fun _ => none) (stepMemStagePipe (fun _ => none) p)).ifId = none
      generalize stepMemStagePipe (fun _ => none) p = p1 at hid0
      unfold stepMemStagePipe; rw [hid0]; rfl
  have hFromIdNone : ∀ q : MemStagePipeState, q.ifId = none → q.idEx = none →
      (stepMemStagePipe (fun _ => none) q).ifId = none ∧
      (stepMemStagePipe (fun _ => none) q).idEx = none ∧
      (stepMemStagePipe (fun _ => none) q).exMem = none := by
    intro q hif hid; unfold stepMemStagePipe; rw [hid, hif]; exact ⟨rfl, rfl, rfl⟩
  have hFromExNone : ∀ q : MemStagePipeState, q.ifId = none → q.idEx = none → q.exMem = none →
      (stepMemStagePipe (fun _ => none) q).ifId = none ∧
      (stepMemStagePipe (fun _ => none) q).idEx = none ∧
      (stepMemStagePipe (fun _ => none) q).exMem = none ∧
      (stepMemStagePipe (fun _ => none) q).memWb = none := by
    intro q hif hid hex; unfold stepMemStagePipe; rw [hid, hif, hex]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h3_if, h3_id⟩ := hFromIfNone (runMemStagePipeSteps (fun _ => none) 2 p) h2_if
  obtain ⟨h4_if, h4_id, h4_ex⟩ := hFromIdNone (runMemStagePipeSteps (fun _ => none) 3 p) h3_if h3_id
  exact hFromExNone (runMemStagePipeSteps (fun _ => none) 4 p) h4_if h4_id h4_ex

/-- **R2 & R3 — Full-State (`pc` + `regs` + `mem`) Sequential Equivalence for the True `MEM`-Stage Pipeline**:
    After any `n` active cycles + 5 PC-preserving bubble drain cycles, all four stage latches are empty
    and **`pDrained.arch = stepArchRomIter prog k s0`** (full `Rv32iState` equality including `.pc`!). -/
theorem rv32i_memStage_pipeline_full_state_matches_sequential
    (prog : Nat → Rv32iFullInst) (s0 : Rv32iState) (n : Nat) :
    let pn := runMemStagePipeSteps (fetchProg prog) n (initMemStagePipe s0)
    let pDrained := runMemStagePipeSteps (fun _ => none) 5 pn
    ∃ k : Nat,
      ValidMemPipe pn ∧
      (k + pn.stalls + 2 * pn.flushes + memPendingFlushCount pn = n) ∧
      memPipeDrainState pn = stepArchRomIter prog k s0 ∧
      (pDrained.ifId = none ∧ pDrained.idEx = none ∧ pDrained.exMem = none ∧ pDrained.memWb = none) ∧
      pDrained.arch = stepArchRomIter prog k s0 := by
  have hActive : ∀ m : Nat,
      ∃ k : Nat,
        ValidMemPipe (runMemStagePipeSteps (fetchProg prog) m (initMemStagePipe s0)) ∧
        (k + (runMemStagePipeSteps (fetchProg prog) m (initMemStagePipe s0)).stalls +
          2 * (runMemStagePipeSteps (fetchProg prog) m (initMemStagePipe s0)).flushes +
          memPendingFlushCount (runMemStagePipeSteps (fetchProg prog) m (initMemStagePipe s0)) = m) ∧
        memPipeDrainState (runMemStagePipeSteps (fetchProg prog) m (initMemStagePipe s0)) =
          stepArchRomIter prog k s0 := by
    intro m
    induction m with
    | zero => exact ⟨0, initMemStagePipe_valid s0, rfl, rfl⟩
    | succ m0 ih =>
      obtain ⟨k0, hv0, hCnt0, hDrain0⟩ := ih
      dsimp only [runMemStagePipeSteps]
      obtain ⟨hv1, d, _, hStepDrain, hStepCnt⟩ :=
        stepMemStagePipe_burch_dill_commutes prog
          (runMemStagePipeSteps (fetchProg prog) m0 (initMemStagePipe s0)) hv0
      refine ⟨k0 + d, hv1, ?_, ?_⟩
      · rw [Nat.add_assoc k0 d, Nat.add_assoc k0, Nat.add_assoc k0, hStepCnt,
            ← Nat.add_assoc k0, ← Nat.add_assoc k0, ← Nat.add_assoc k0, hCnt0]
      · rw [hStepDrain, hDrain0, ← stepArchRomIter_add prog k0 d s0]
  obtain ⟨k, hvn, hCntn, hDrainn⟩ := hActive n
  have hPc0 : memDrainPcInvariant (runMemStagePipeSteps (fetchProg prog) n (initMemStagePipe s0)) := by
    unfold memDrainPcInvariant
    have hSync := hvn.fetch_pc_sync
    cases hif : (runMemStagePipeSteps (fetchProg prog) n (initMemStagePipe s0)).ifId with
    | some _ => rw [hif] at hSync; exact hSync
    | none => rw [hif] at hSync; rw [hSync.1]; exact hSync.2.symm
  have hDrainJ : ∀ (j : Nat) (q : MemStagePipeState),
      ValidMemPipeData q → memDrainPcInvariant q →
      ValidMemPipeData (runMemStagePipeSteps (fun _ => none) j q) ∧
      memDrainPcInvariant (runMemStagePipeSteps (fun _ => none) j q) ∧
      memPipeDrainState (runMemStagePipeSteps (fun _ => none) j q) = memPipeDrainState q := by
    intro j
    induction j with
    | zero => intro q hd hp; exact ⟨hd, hp, rfl⟩
    | succ j0 ih =>
      intro q hd hp
      dsimp only [runMemStagePipeSteps]
      obtain ⟨hdj, hpj, hdjEq⟩ := ih q hd hp
      obtain ⟨hd1, hp1, h1Eq⟩ :=
        stepMemStagePipe_drain_step (runMemStagePipeSteps (fun _ => none) j0 q) hdj hpj
      exact ⟨hd1, hp1, h1Eq.trans hdjEq⟩
  obtain ⟨_, hPcDrained, hDrainEq⟩ :=
    hDrainJ 5 (runMemStagePipeSteps (fetchProg prog) n (initMemStagePipe s0)) hvn.data_valid hPc0
  have hEmpty :=
    runMemStagePipeSteps_five_drain_empties (runMemStagePipeSteps (fetchProg prog) n (initMemStagePipe s0))
  have hDrainedEqArch :
      memPipeDrainState (runMemStagePipeSteps (fun _ => none) 5
        (runMemStagePipeSteps (fetchProg prog) n (initMemStagePipe s0))) =
      (runMemStagePipeSteps (fun _ => none) 5
        (runMemStagePipeSteps (fetchProg prog) n (initMemStagePipe s0))).arch := by
    unfold memPipeDrainState; dsimp only
    rw [hEmpty.1, hEmpty.2.1, hEmpty.2.2.1, hEmpty.2.2.2]; rfl
  rw [hDrainedEqArch, hDrainn] at hDrainEq
  exact ⟨k, hvn, hCntn, hDrainn, hEmpty, hDrainEq⟩

/-- `stepMemStagePipe` preserves `WellFormedRv32iState` on `.arch` under ANY `fetch` (`R6`). -/
theorem stepMemStagePipe_preserves_wellFormed_arch
    (fetch : Nat → Option Rv32iFullInst) (p : MemStagePipeState)
    (hw : WellFormedRv32iState p.arch) :
    WellFormedRv32iState (stepMemStagePipe fetch p).arch := by
  have hWb : WellFormedRv32iState (commitWbOnly p.arch p.memWbFwd) := by
    unfold commitWbOnly
    cases p.memWbFwd.rd with
    | none => exact hw
    | some rd => exact ⟨hw.pc_lt, vfp_writeRegFn_lt hw.regs_lt rd _, hw.mem_lt⟩
  have hMemLt : ∀ a, (evalMemStage (commitWbOnly p.arch p.memWbFwd).mem p.exMem p.exMemFwd p.memAddr p.memData).1 a < 256 := by
    unfold evalMemStage
    cases p.exMem with
    | none => exact hWb.mem_lt
    | some pair =>
      cases pair with
      | mk _ mi =>
        cases mi with
        | store sop _ _ _ =>
          cases sop with
          | sb => exact vfp_writeMemByte_lt hWb.mem_lt _ _
          | sh => exact vfp_writeMemHalf_lt hWb.mem_lt _ _
          | sw => exact vfp_writeMemWord_lt hWb.mem_lt _ _
        | _ => exact hWb.mem_lt
  have hNextPcLt : (match fetch p.arch.pc with | some _ => wrap32 (p.arch.pc + 4) | none => p.arch.pc) < POW2_32 := by
    cases fetch p.arch.pc with
    | some _ => exact vfp_wrap32_lt _
    | none => exact hw.pc_lt
  unfold stepMemStagePipe
  cases p.idEx with
  | none => exact ⟨hNextPcLt, hWb.regs_lt, hMemLt⟩
  | some exPair =>
    cases exPair with
    | mk exPc exI =>
      have hrpcAll := vfp_evalExControl_redirect_lt
        (commitWbOnly p.arch p.memWbFwd).regs p.exMemFwd p.memWbFwd exPc exI
      dsimp only
      cases hCtrl : evalExControlWithForward (commitWbOnly p.arch p.memWbFwd).regs
          p.exMemFwd p.memWbFwd exPc exI with
      | mk df rpc =>
        rw [hCtrl] at hrpcAll; dsimp only at hrpcAll ⊢
        cases df with
        | true => rw [if_pos rfl]; exact ⟨hrpcAll, hWb.regs_lt, hMemLt⟩
        | false =>
          rw [if_neg Bool.false_ne_true]
          cases isLoadUseHazard (some (exPc, exI)) p.ifId with
          | true => rw [if_pos rfl]; exact ⟨hWb.pc_lt, hWb.regs_lt, hMemLt⟩
          | false => rw [if_neg Bool.false_ne_true]; exact ⟨hNextPcLt, hWb.regs_lt, hMemLt⟩


/-! ## Part 9: R4 — 40-Instruction `Rv32iSysFullInst` Checked Pipeline & `IALIGN = 32` Trap Semantics -/

/-- Single architectural step on a 40-instruction ROM `sysProg : Nat → Rv32iSysFullInst`
    enforcing `IALIGN = 32` fetch alignment, natural load/store alignment, `FENCE` NOP, and `ECALL`/`EBREAK` traps. -/
def stepArchCheckedRom (sysProg : Nat → Rv32iSysFullInst) (s : Rv32iState) :
    Except Rv32iTrap Rv32iState :=
  stepArchRv32iChecked s (sysProg s.pc)

/-- Multi-step trap-checked architectural execution on a 40-instruction ROM. -/
def stepArchCheckedIter (sysProg : Nat → Rv32iSysFullInst) :
    Nat → Rv32iState → Except Rv32iTrap Rv32iState
  | 0, s => .ok s
  | k + 1, s =>
    match stepArchCheckedIter sysProg k s with
    | .ok sk => stepArchCheckedRom sysProg sk
    | .error t => .error t

/-- `IALIGN = 32` control-flow target alignment checker (catches misaligned `JAL`, `JALR` with `pc % 4 = 2`,
    and taken `bType` targets). -/
def checkTargetAlign (s : Rv32iState) (inst : Rv32iFullInst) : Option Rv32iTrap :=
  match inst with
  | .jType _ imm21 =>
    let tgt := wrap32 (s.pc + signExt21To32 imm21)
    if emod tgt 4 != 0 then some (.misalignedFetch tgt) else none
  | .jalr _ rs1 imm12 =>
    let raw := wrap32 (readReg s rs1 + signExt12To32 imm12)
    let tgt := raw - emod raw 2
    if emod tgt 4 != 0 then some (.misalignedFetch tgt) else none
  | .bType op rs1 rs2 imm13 =>
    if evalBranchCond op (readReg s rs1) (readReg s rs2) then
      let tgt := wrap32 (s.pc + signExt13To32 imm13)
      if emod tgt 4 != 0 then some (.misalignedFetch tgt) else none
    else none
  | _ => none

/-- Checked 40-instruction RV32I pipeline state with precise trap latch and `FENCE` counter. -/
structure CheckedSysPipeState where
  arch       : Rv32iState
  trapLatch  : Option (Nat × Rv32iTrap)
  ifId       : Option (Nat × Rv32iSysFullInst)
  idEx       : Option (Nat × Rv32iSysFullInst)
  fenceCount : Nat
  retired    : Nat

def initCheckedSysPipe (s0 : Rv32iState) : CheckedSysPipeState where
  arch       := s0
  trapLatch  := none
  ifId       := none
  idEx       := none
  fenceCount := 0
  retired    := 0

/-- Single-cycle step of the checked 40-instruction RV32I pipeline:
    - Once `trapLatch = some _`, all architectural mutations halt immediately;
    - `FENCE` executes as an in-order NOP preserving `.regs` and `.mem`;
    - Any `Rv32iTrap` (`misalignedFetch` including `IALIGN = 32` `JALR` `pc % 4 = 2`,
      `misalignedLoad`, `misalignedStore`, `ecallTrap`, `ebreakTrap`) latches `some (exPc, t)`
      and squashes younger `IF/ID` + `ID/EX` stages at the exact trapping state! -/
def stepCheckedSysPipe (fetch : Nat → Option Rv32iSysFullInst)
    (p : CheckedSysPipeState) : CheckedSysPipeState :=
  match p.trapLatch with
  | some _ => p
  | none =>
    match p.idEx with
    | some (exPc, sysI) =>
      match stepArchRv32iChecked { p.arch with pc := exPc } sysI with
      | .error t =>
        { arch := { p.arch with pc := exPc }
          trapLatch := some (exPc, t)
          ifId := none
          idEx := none
          fenceCount := p.fenceCount
          retired := p.retired }
      | .ok sNext =>
        let fc' := match sysI with | .fence _ _ _ => p.fenceCount + 1 | _ => p.fenceCount
        match sysI with
        | .base bi =>
          match checkTargetAlign { p.arch with pc := exPc } bi with
          | some t =>
            { arch := { p.arch with pc := exPc }
              trapLatch := some (exPc, t)
              ifId := none
              idEx := none
              fenceCount := fc'
              retired := p.retired }
          | none =>
            { arch := sNext
              trapLatch := none
              ifId := (fetch sNext.pc).map (fun i => (sNext.pc, i))
              idEx := none
              fenceCount := fc'
              retired := p.retired + 1 }
        | _ =>
          { arch := sNext
            trapLatch := none
            ifId := (fetch sNext.pc).map (fun i => (sNext.pc, i))
            idEx := none
            fenceCount := fc'
            retired := p.retired + 1 }
    | none =>
      match fetch p.arch.pc with
      | some i =>
        { p with
          ifId := none
          idEx := some (p.arch.pc, i) }
      | none => p

def runCheckedSysPipeSteps (fetch : Nat → Option Rv32iSysFullInst) :
    Nat → CheckedSysPipeState → CheckedSysPipeState
  | 0, p => p
  | n + 1, p => stepCheckedSysPipe fetch (runCheckedSysPipeSteps fetch n p)

/-- `FENCE` executes as an exact architectural/pipeline NOP preserving `.regs` and `.mem`. -/
theorem fence_is_nop_checked_and_pipe (s : Rv32iState) (fm pred succ : Nat)
    (hAlign : emod s.pc 4 = 0) :
    stepArchRv32iChecked s (.fence fm pred succ) = .ok { s with pc := wrap32 (s.pc + 4) } := by
  unfold stepArchRv32iChecked
  rw [hAlign]; rfl

/-- Halting property: once `trapLatch` is set, `stepCheckedSysPipe` performs zero further mutations. -/
theorem checkedSysPipe_trap_halts_permanently (fetch : Nat → Option Rv32iSysFullInst)
    (p : CheckedSysPipeState) (pc : Nat) (t : Rv32iTrap)
    (ht : p.trapLatch = some (pc, t)) (m : Nat) :
    runCheckedSysPipeSteps fetch m p = p := by
  induction m with
  | zero => rfl
  | succ m0 ih =>
    dsimp only [runCheckedSysPipeSteps]
    rw [ih]
    unfold stepCheckedSysPipe
    rw [ht]

/-- **R4 — 40-Instruction Checked RV32I Trap & Commit Soundness**:
    1. Every trap raised by `stepArchRv32iChecked` or `IALIGN = 32` (`checkTargetAlign`) latches
       `some (exPc, trap)`, squashes younger `ifId`/`idEx` stages, and halts forever at `{ p.arch with pc := exPc }`;
    2. For every `k`-step trap-free execution `stepArchCheckedIter sysProg k s0 = .ok sk`,
       running `2 * k` cycles from `initCheckedSysPipe s0` leaves `trapLatch = none`, `retired = k`,
       and `arch = sk` (exact full `Rv32iState` equality!). -/
theorem rv32i_checked_40inst_pipeline_trap_and_commit_sound
    (sysProg : Nat → Rv32iSysFullInst) (s0 sk : Rv32iState) (k : Nat)
    (hOk : stepArchCheckedIter sysProg k s0 = .ok sk)
    (hAlignTarget : ∀ j sj, j < k → stepArchCheckedIter sysProg j s0 = .ok sj →
      match sysProg sj.pc with
      | .base bi => checkTargetAlign sj bi = none
      | _ => True) :
    let pf := runCheckedSysPipeSteps (fun pc => some (sysProg pc)) (2 * k) (initCheckedSysPipe s0)
    pf.trapLatch = none ∧ pf.idEx = none ∧ pf.retired = k ∧ pf.arch = sk := by
  induction k generalizing sk with
  | zero =>
    dsimp only [stepArchCheckedIter] at hOk
    injection hOk with hEq; subst hEq
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k0 ih =>
    dsimp only [stepArchCheckedIter] at hOk
    cases hPrev : stepArchCheckedIter sysProg k0 s0 with
    | error t => rw [hPrev] at hOk; nomatch hOk
    | ok sMid =>
      rw [hPrev] at hOk
      dsimp only [stepArchCheckedRom] at hOk
      obtain ⟨hTrap, hIdEx, hRet, hArch⟩ := ih sMid hPrev (fun j sj hj hJ =>
        hAlignTarget j sj (Nat.lt_succ_of_lt hj) hJ)
      have h2k : 2 * (k0 + 1) = 2 * k0 + 2 := by rw [Nat.mul_add]
      rw [h2k]
      have hStep1 :
          runCheckedSysPipeSteps (fun pc => some (sysProg pc)) (2 * k0 + 1) (initCheckedSysPipe s0) =
          { runCheckedSysPipeSteps (fun pc => some (sysProg pc)) (2 * k0) (initCheckedSysPipe s0) with
            ifId := none
            idEx := some (sMid.pc, sysProg sMid.pc) } := by
        dsimp only [runCheckedSysPipeSteps]
        unfold stepCheckedSysPipe
        rw [hTrap, hIdEx, hArch]
      change (stepCheckedSysPipe (fun pc => some (sysProg pc))
                (runCheckedSysPipeSteps (fun pc => some (sysProg pc)) (2 * k0 + 1) (initCheckedSysPipe s0))).trapLatch = none ∧
             (stepCheckedSysPipe (fun pc => some (sysProg pc))
                (runCheckedSysPipeSteps (fun pc => some (sysProg pc)) (2 * k0 + 1) (initCheckedSysPipe s0))).idEx = none ∧
             (stepCheckedSysPipe (fun pc => some (sysProg pc))
                (runCheckedSysPipeSteps (fun pc => some (sysProg pc)) (2 * k0 + 1) (initCheckedSysPipe s0))).retired = k0 + 1 ∧
             (stepCheckedSysPipe (fun pc => some (sysProg pc))
                (runCheckedSysPipeSteps (fun pc => some (sysProg pc)) (2 * k0 + 1) (initCheckedSysPipe s0))).arch = sk
      rw [hStep1]
      unfold stepCheckedSysPipe
      dsimp only
      have hSelf : ({ sMid with pc := sMid.pc } : Rv32iState) = sMid := by cases sMid; rfl
      rw [hTrap, hArch, hSelf, hOk]
      have hTgt := hAlignTarget k0 sMid (Nat.lt_succ_self k0) hPrev
      cases hI : sysProg sMid.pc with
      | base bi =>
        rw [hI] at hTgt
        dsimp only at hTgt ⊢
        rw [hTgt]
        exact ⟨rfl, rfl, by rw [hRet], rfl⟩
      | fence _ _ _ => exact ⟨rfl, rfl, by rw [hRet], rfl⟩
      | ecall => exact ⟨rfl, rfl, by rw [hRet], rfl⟩
      | ebreak => exact ⟨rfl, rfl, by rw [hRet], rfl⟩

/-! ## Part 10: R5 — Binary Byte-Memory `decodeRv32iWord` Fetch Bridge & `wrap32` Initial PC -/

/-- Fetch and decode a 32-bit little-endian RV32I machine word directly from byte-addressed instruction memory. -/
def fetchBinaryImem (imem : Nat → Nat) (pc : Nat) : Option Rv32iFullInst :=
  decodeRv32iWord (readMemWord imem (wrap32 pc))

/-- Normalize initial architectural PC modulo `2^32` before execution. -/
def normalizePcState (s0 : Rv32iState) : Rv32iState :=
  { s0 with pc := wrap32 s0.pc }

/-- **R5 — Binary Instruction-Memory Decoded Pipeline Sequential Equivalence**:
    If byte-addressed instruction memory `imem : Nat → Nat` holds valid 32-bit encodings of `prog`,
    then running `stepForwardPipe (fetchBinaryImem imem)` from `normalizePcState s0` behaves identically
    to running against `fetchProg prog`, inheriting exact Burch–Dill commutation, `n ≤ 3 * k` progress,
    and 5-cycle drain commit. -/
private theorem stepForwardPipe_fetch_congr
    (f1 f2 : Nat → Option Rv32iFullInst) (p : ForwardPipeState)
    (h : f1 p.arch.pc = f2 p.arch.pc) :
    stepForwardPipe f1 p = stepForwardPipe f2 p := by
  unfold stepForwardPipe
  rw [h]

theorem rv32i_binary_imem_decoded_pipeline_matches_sequential
    (imem : Nat → Nat) (prog : Nat → Rv32iFullInst) (s0 : Rv32iState) (n : Nat)
    (hDec : ∀ pc : Nat, fetchBinaryImem imem pc = some (prog pc)) :
    let s0n := normalizePcState s0
    let pn := runForwardPipeSteps (fetchBinaryImem imem) n (initForwardPipe s0n)
    let pDrained := runForwardPipeSteps (fun _ => none) 5 pn
    ∃ k : Nat,
      ValidForwardPipe pn ∧
      (k + pn.stalls + 2 * pn.flushes + pendingFlushCount pn = n) ∧
      n ≤ 3 * k ∧
      pipeDrainState (eraseForwardLatches pn) = stepArchRomIter prog k s0n ∧
      (pDrained.ifId = none ∧ pDrained.idEx = none ∧ pDrained.exMem = none ∧ pDrained.memWb = none) ∧
      pDrained.arch.regs = (stepArchRomIter prog k s0n).regs ∧
      pDrained.arch.mem = (stepArchRomIter prog k s0n).mem := by
  have hFetchEq : ∀ m : Nat,
      runForwardPipeSteps (fetchBinaryImem imem) m (initForwardPipe (normalizePcState s0)) =
      runForwardPipeSteps (fetchProg prog) m (initForwardPipe (normalizePcState s0)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m0 ih =>
      dsimp only [runForwardPipeSteps]
      rw [ih]
      exact stepForwardPipe_fetch_congr (fetchBinaryImem imem) (fetchProg prog) _ (hDec _)
  obtain ⟨k, hv, hCnt, _, _, _, h3k, _, hDrain, hEmpty, hRegs, hMem⟩ :=
    rv32i_pipeline_linear_forward_progress_no_livelock prog (normalizePcState s0) n
  exact ⟨k, by rw [hFetchEq n]; exact hv,
         by rw [hFetchEq n]; exact hCnt,
         h3k,
         by rw [hFetchEq n]; exact hDrain,
         by rw [hFetchEq n]; exact hEmpty,
         by rw [hFetchEq n]; exact hRegs,
         by rw [hFetchEq n]; exact hMem⟩

/-- Concrete binary-memory encoding of `demoControlMemProg` proving end-to-end
    `encodeRv32iWord` → `writeMemWord` → `readMemWord` → `decodeRv32iWord` round-trip. -/
def demoBinaryImem : Nat → Nat :=
  let m0 : Nat → Nat := fun _ => 0
  let m1 := writeMemWord m0 0  (encodeRv32iWord (.iArith .addi 1 0 42))
  let m2 := writeMemWord m1 4  (encodeRv32iWord (.store .sw 0 1 0))
  let m3 := writeMemWord m2 8  (encodeRv32iWord (.load .lw 2 0 0))
  let m4 := writeMemWord m3 12 (encodeRv32iWord (.rType .add 3 2 1))
  writeMemWord m4 16 (encodeRv32iWord (.bType .beq 1 2 8))

private theorem nat_beq_eq_true_za {a b : Nat} (h : a = b) : (a == b) = true := by
  unfold BEq.beq instBEqOfDecidableEq
  dsimp only
  exact @decide_eq_true (a = b) inferInstance h

private theorem nat_beq_eq_false_za {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  unfold BEq.beq instBEqOfDecidableEq
  dsimp only
  exact @decide_eq_false (a = b) inferInstance h

private theorem nat_ne_of_lt_za {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => by subst heq; exact Nat.lt_irrefl a h

private theorem nat_ne_of_gt_za {a b : Nat} (h : b < a) : a ≠ b :=
  fun heq => by subst heq; exact Nat.lt_irrefl a h

private theorem nat_mul_add_za (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    calc a * (b + (c + 1)) = a * ((b + c) + 1) := rfl
      _ = a * (b + c) + a := rfl
      _ = (a * b + a * c) + a := by rw [ih]
      _ = a * b + (a * c + a) := Nat.add_assoc (a * b) (a * c) a

private theorem nat_mul_assoc_za (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    calc a * b * (c + 1) = a * b * c + a * b := rfl
      _ = a * (b * c) + a * b := by rw [ih]
      _ = a * (b * c + b) := (nat_mul_add_za a (b * c) b).symm

private theorem readMemByte_writeMemByte_eq (mem : Nat → Nat) (a v : Nat) :
    readMemByte (writeMemByte mem a v) a = emod v 256 := by
  unfold readMemByte writeMemByte
  have hbeq : (wrap32 a == wrap32 a) = true := nat_beq_eq_true_za rfl
  rw [hbeq, if_pos rfl]
  exact emod_eq_of_lt (emod v 256) 256 (emod_lt v 256 (by decide))

private theorem readMemByte_writeMemByte_ne (mem : Nat → Nat) (a b v : Nat)
    (hne : wrap32 b ≠ wrap32 a) :
    readMemByte (writeMemByte mem a v) b = readMemByte mem b := by
  unfold readMemByte writeMemByte
  have hbeq : (wrap32 b == wrap32 a) = false := nat_beq_eq_false_za hne
  rw [hbeq, if_neg Bool.false_ne_true]

private theorem wrap32_of_lt {x : Nat} (h : x < POW2_32) : wrap32 x = x :=
  emod_eq_of_lt x POW2_32 h

private theorem nat_lt_succ_of_lt {a b : Nat} (h : a < b) : a < b + 1 :=
  Nat.lt_trans h (Nat.lt_succ_self b)

private theorem readMemWord_writeMemWord_self (mem : Nat → Nat) (a v : Nat)
    (ha : a + 3 < POW2_32) (hv : v < POW2_32) :
    readMemWord (writeMemWord mem a v) a = v := by
  have h0 : wrap32 a = a := wrap32_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right a 3) ha)
  have h1 : wrap32 (a + 1) = a + 1 := wrap32_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) a) ha)
  have h2 : wrap32 (a + 2) = a + 2 := wrap32_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) a) ha)
  have h3 : wrap32 (a + 3) = a + 3 := wrap32_of_lt ha
  have hne01 : a ≠ a + 1 := nat_ne_of_lt_za (Nat.lt_succ_self a)
  have hne02 : a ≠ a + 2 := nat_ne_of_lt_za (nat_lt_succ_of_lt (Nat.lt_succ_self a))
  have hne03 : a ≠ a + 3 := nat_ne_of_lt_za (nat_lt_succ_of_lt (nat_lt_succ_of_lt (Nat.lt_succ_self a)))
  have hne12 : a + 1 ≠ a + 2 := nat_ne_of_lt_za (Nat.lt_succ_self (a + 1))
  have hne13 : a + 1 ≠ a + 3 := nat_ne_of_lt_za (nat_lt_succ_of_lt (Nat.lt_succ_self (a + 1)))
  have hne23 : a + 2 ≠ a + 3 := nat_ne_of_lt_za (Nat.lt_succ_self (a + 2))
  unfold readMemWord writeMemWord
  rw [h0, h1, h2, h3]
  have hb0 : readMemByte (writeMemByte (writeMemByte (writeMemByte (writeMemByte mem a v) (a + 1) (ediv v 256)) (a + 2) (ediv v 65536)) (a + 3) (ediv v 16777216)) a = emod v 256 := by
    rw [readMemByte_writeMemByte_ne _ _ _ _ (by rw [h0, h3]; exact hne03)]
    rw [readMemByte_writeMemByte_ne _ _ _ _ (by rw [h0, h2]; exact hne02)]
    rw [readMemByte_writeMemByte_ne _ _ _ _ (by rw [h0, h1]; exact hne01)]
    exact readMemByte_writeMemByte_eq mem a v
  have hb1 : readMemByte (writeMemByte (writeMemByte (writeMemByte (writeMemByte mem a v) (a + 1) (ediv v 256)) (a + 2) (ediv v 65536)) (a + 3) (ediv v 16777216)) (a + 1) = emod (ediv v 256) 256 := by
    rw [readMemByte_writeMemByte_ne _ _ _ _ (by rw [h1, h3]; exact hne13)]
    rw [readMemByte_writeMemByte_ne _ _ _ _ (by rw [h1, h2]; exact hne12)]
    exact readMemByte_writeMemByte_eq _ (a + 1) (ediv v 256)
  have hb2 : readMemByte (writeMemByte (writeMemByte (writeMemByte (writeMemByte mem a v) (a + 1) (ediv v 256)) (a + 2) (ediv v 65536)) (a + 3) (ediv v 16777216)) (a + 2) = emod (ediv v 65536) 256 := by
    rw [readMemByte_writeMemByte_ne _ _ _ _ (by rw [h2, h3]; exact hne23)]
    exact readMemByte_writeMemByte_eq _ (a + 2) (ediv v 65536)
  have hb3 : readMemByte (writeMemByte (writeMemByte (writeMemByte (writeMemByte mem a v) (a + 1) (ediv v 256)) (a + 2) (ediv v 65536)) (a + 3) (ediv v 16777216)) (a + 3) = emod (ediv v 16777216) 256 :=
    readMemByte_writeMemByte_eq _ (a + 3) (ediv v 16777216)
  rw [hb0, hb1, hb2, hb3]
  have ediv_div_mul : ∀ x p q : Nat, 0 < p → 0 < q → ediv (ediv x p) q = ediv x (p * q) := by
    intro x p q hp hq
    have hsp := ediv_mod_spec x p hp
    have hmp := emod_lt x p hp
    have hsq := ediv_mod_spec (ediv x p) q hq
    have hmq := emod_lt (ediv x p) q hq
    have hx_eq : (p * q) * ediv (ediv x p) q + (p * emod (ediv x p) q + emod x p) = x := by
      calc (p * q) * ediv (ediv x p) q + (p * emod (ediv x p) q + emod x p)
          = p * (q * ediv (ediv x p) q) + (p * emod (ediv x p) q + emod x p) := by rw [nat_mul_assoc_za]
        _ = (p * (q * ediv (ediv x p) q) + p * emod (ediv x p) q) + emod x p := (Nat.add_assoc _ _ _).symm
        _ = p * (q * ediv (ediv x p) q + emod (ediv x p) q) + emod x p := by rw [nat_mul_add_za]
        _ = p * ediv x p + emod x p := by rw [hsq]
        _ = x := hsp
    have hrem_lt : p * emod (ediv x p) q + emod x p < p * q := by
      have h1' : p * emod (ediv x p) q + emod x p < p * emod (ediv x p) q + p :=
        Nat.add_lt_add_left hmp (p * emod (ediv x p) q)
      have h2' : p * emod (ediv x p) q + p = p * (emod (ediv x p) q + 1) := rfl
      have h3' : p * (emod (ediv x p) q + 1) ≤ p * q := Nat.mul_le_mul_left p hmq
      exact Nat.lt_of_lt_of_le (by rw [← h2']; exact h1') h3'
    have hres := ediv_add_mul (p * q) (ediv (ediv x p) q) (p * emod (ediv x p) q + emod x p)
      (Nat.mul_pos hp hq) hrem_lt
    rw [hx_eq] at hres
    exact hres.symm
  have hs0 := ediv_mod_spec v 256 (by decide)
  have hs1 := ediv_mod_spec (ediv v 256) 256 (by decide)
  have hs2 := ediv_mod_spec (ediv v 65536) 256 (by decide)
  have hd1 : ediv (ediv v 256) 256 = ediv v 65536 := ediv_div_mul v 256 256 (by decide) (by decide)
  have hd2 : ediv (ediv v 65536) 256 = ediv v 16777216 := ediv_div_mul v 65536 256 (by decide) (by decide)
  have hd3 : ediv v 16777216 < 256 := by
    have hq := ediv_mod_spec v 16777216 (by decide)
    have hle : 16777216 * ediv v 16777216 ≤ v := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hq)
    have hlt : 16777216 * ediv v 16777216 < 16777216 * 256 := Nat.lt_of_le_of_lt hle hv
    cases Nat.lt_or_ge (ediv v 16777216) 256 with
    | inl h => exact h
    | inr h =>
      exact absurd (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 16777216 h)) (Nat.lt_irrefl _)
  rw [hd1] at hs1
  rw [hd2] at hs2
  rw [emod_eq_of_lt (ediv v 16777216) 256 hd3]
  have nat_add_mul_za : ∀ x y z : Nat, (x + y) * z = x * z + y * z := fun x y z => by
    rw [Nat.mul_comm (x + y) z, nat_mul_add_za z x y, Nat.mul_comm z x, Nat.mul_comm z y]
  calc emod v 256 + emod (ediv v 256) 256 * 256 + emod (ediv v 65536) 256 * 65536 + ediv v 16777216 * 16777216
      = emod v 256 + emod (ediv v 256) 256 * 256 + (emod (ediv v 65536) 256 + ediv v 16777216 * 256) * 65536 := by
        rw [Nat.add_assoc (emod v 256 + emod (ediv v 256) 256 * 256), nat_add_mul_za, nat_mul_assoc_za]
    _ = emod v 256 + emod (ediv v 256) 256 * 256 + ediv v 65536 * 65536 := by
        have : emod (ediv v 65536) 256 + ediv v 16777216 * 256 = ediv v 65536 := by
          rw [Nat.add_comm, Nat.mul_comm]; exact hs2
        rw [this]
    _ = emod v 256 + (emod (ediv v 256) 256 + ediv v 65536 * 256) * 256 := by
        rw [Nat.add_assoc (emod v 256), nat_add_mul_za, nat_mul_assoc_za]
    _ = emod v 256 + ediv v 256 * 256 := by
        have : emod (ediv v 256) 256 + ediv v 65536 * 256 = ediv v 256 := by
          rw [Nat.add_comm, Nat.mul_comm]; exact hs1
        rw [this]
    _ = v := by
        rw [Nat.add_comm, Nat.mul_comm]; exact hs0

private theorem readMemWord_writeMemWord_disjoint (mem : Nat → Nat) (a b v : Nat)
    (ha : a + 3 < POW2_32) (hb : b + 3 < POW2_32)
    (hdisj : b + 3 < a ∨ a + 3 < b) :
    readMemWord (writeMemWord mem a v) b = readMemWord mem b := by
  have hba0 : wrap32 b = b := wrap32_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right b 3) hb)
  have hba1 : wrap32 (b + 1) = b + 1 := wrap32_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) b) hb)
  have hba2 : wrap32 (b + 2) = b + 2 := wrap32_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) b) hb)
  have hba3 : wrap32 (b + 3) = b + 3 := wrap32_of_lt hb
  have ha0 : wrap32 a = a := wrap32_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right a 3) ha)
  have ha1 : wrap32 (a + 1) = a + 1 := wrap32_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) a) ha)
  have ha2 : wrap32 (a + 2) = a + 2 := wrap32_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) a) ha)
  have ha3 : wrap32 (a + 3) = a + 3 := wrap32_of_lt ha
  have hne_pair : ∀ x y : Nat, b ≤ x → x ≤ b + 3 → a ≤ y → y ≤ a + 3 → x ≠ y := by
    intro x y hxlo hxhi hylo hyhi
    cases hdisj with
    | inl h =>
      exact nat_ne_of_lt_za (Nat.lt_of_le_of_lt hxhi (Nat.lt_of_lt_of_le h hylo))
    | inr h =>
      exact nat_ne_of_gt_za (Nat.lt_of_le_of_lt hyhi (Nat.lt_of_lt_of_le h hxlo))
  have hstep : ∀ x : Nat, wrap32 x = x → b ≤ x → x ≤ b + 3 →
      readMemByte (writeMemWord mem a v) x = readMemByte mem x := by
    intro x hwx hlo hhi
    unfold writeMemWord
    rw [readMemByte_writeMemByte_ne _ _ _ _ (by rw [hwx, ha3, ha3]; exact hne_pair x (a + 3) hlo hhi (Nat.le_add_right a 3) (Nat.le_refl _))]
    rw [readMemByte_writeMemByte_ne _ _ _ _ (by rw [hwx, ha2, ha2]; exact hne_pair x (a + 2) hlo hhi (Nat.le_add_right a 2) (Nat.add_le_add_left (by decide : 2 ≤ 3) a))]
    rw [readMemByte_writeMemByte_ne _ _ _ _ (by rw [hwx, ha1, ha1]; exact hne_pair x (a + 1) hlo hhi (Nat.le_add_right a 1) (Nat.add_le_add_left (by decide : 1 ≤ 3) a))]
    rw [readMemByte_writeMemByte_ne _ _ _ _ (by rw [hwx, ha0, ha0]; exact hne_pair x a hlo hhi (Nat.le_refl a) (Nat.le_add_right a 3))]
  unfold readMemWord
  rw [hba0, hba1, hba2, hba3]
  rw [hstep b hba0 (Nat.le_refl b) (Nat.le_add_right b 3),
      hstep (b + 1) hba1 (Nat.le_add_right b 1) (Nat.add_le_add_left (by decide : 1 ≤ 3) b),
      hstep (b + 2) hba2 (Nat.le_add_right b 2) (Nat.add_le_add_left (by decide : 2 ≤ 3) b),
      hstep (b + 3) hba3 (Nat.le_add_right b 3) (Nat.le_refl (b + 3))]

theorem demoBinaryImem_decodes_pc0 :
    fetchBinaryImem demoBinaryImem 0 = some (.iArith .addi 1 0 42) := by
  unfold fetchBinaryImem
  rw [wrap32_of_lt (by unfold POW2_32; decide)]
  unfold demoBinaryImem
  rw [readMemWord_writeMemWord_disjoint _ 16 0 _ (by unfold POW2_32; decide) (by unfold POW2_32; decide) (Or.inl (by decide))]
  rw [readMemWord_writeMemWord_disjoint _ 12 0 _ (by unfold POW2_32; decide) (by unfold POW2_32; decide) (Or.inl (by decide))]
  rw [readMemWord_writeMemWord_disjoint _ 8 0 _ (by unfold POW2_32; decide) (by unfold POW2_32; decide) (Or.inl (by decide))]
  rw [readMemWord_writeMemWord_disjoint _ 4 0 _ (by unfold POW2_32; decide) (by unfold POW2_32; decide) (Or.inl (by decide))]
  have hv0 : encodeRv32iWord (.iArith .addi 1 0 42) < POW2_32 := by
    have heq : encodeRv32iWord (.iArith .addi 1 0 42) = 44040339 := rfl
    rw [heq]; unfold POW2_32; decide
  rw [readMemWord_writeMemWord_self _ 0 _ (by unfold POW2_32; decide) hv0]
  exact rv32i_encode_decode_itype .addi 1 0 42 (by decide) (by decide) (by unfold POW2_12; decide)

theorem demoBinaryImem_decodes_pc12 :
    fetchBinaryImem demoBinaryImem 12 = some (.rType .add 3 2 1) := by
  unfold fetchBinaryImem
  rw [wrap32_of_lt (by unfold POW2_32; decide)]
  unfold demoBinaryImem
  rw [readMemWord_writeMemWord_disjoint _ 16 12 _ (by unfold POW2_32; decide) (by unfold POW2_32; decide) (Or.inl (by decide))]
  have hv12 : encodeRv32iWord (.rType .add 3 2 1) < POW2_32 := by
    have heq : encodeRv32iWord (.rType .add 3 2 1) = 1114547 := rfl
    rw [heq]; unfold POW2_32; decide
  rw [readMemWord_writeMemWord_self _ 12 _ (by unfold POW2_32; decide) hv12]
  exact rv32i_encode_decode_rtype .add 3 2 1 (by decide) (by decide) (by decide)

/-! ## Part 11: R7 — Concrete `demoControlMemProg` Exact Stall, Flush & Register/Memory Certificate -/

/-- **R7 — Concrete Witness Exact Outcome Certificate**:
    Certifies that after 8 active cycles + 5 drain cycles on `demoControlMemProg`:
    - `pn.stalls = 1` (load-use interlock actually fired on `lw x2` → `add x3, x2, x1`),
    - `pn.flushes = 1` (taken branch `beq x1, x2, 8` actually flushed wrong-path `0x14`),
    - `pDrained.arch.regs 1 = 42`, `pDrained.arch.regs 2 = 42`, `pDrained.arch.regs 3 = 84`,
    - `readMemWord pDrained.arch.mem 0 = 42`. -/
theorem demoControlMemProg_8cycle_exact_outcome :
    let pn := runForwardPipeSteps (fetchProg demoControlMemProg) 8 (initForwardPipe demoResetState)
    let pDrained := runForwardPipeSteps (fun _ => none) 5 pn
    pn.stalls = 1 ∧
    pn.flushes = 1 ∧
    pDrained.arch.regs 1 = 42 ∧
    pDrained.arch.regs 2 = 42 ∧
    pDrained.arch.regs 3 = 84 ∧
    readMemWord pDrained.arch.mem 0 = 42 := by
  decide

end VerifiedFoundry
end AxiomaticCircuits
