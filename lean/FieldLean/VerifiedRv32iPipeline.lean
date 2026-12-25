import FieldLean.HardwareSerialization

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

end VerifiedFoundry
end AxiomaticCircuits
