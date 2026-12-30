import FieldLean.Hardware.Rv32iFiveStagePipeline
import FieldLean.Hardware.SynchronousStreamCoalgebra

set_option autoImplicit false

/-!
# Verified Silicon Pipeline Hazard Invariants & VLSI Timing Closure Foundations

Zero-axiom (`0` axioms) formal verification uniting processor microarchitecture and VLSI clock-tree
and static-timing closure:

1. **RV32I Five-Stage Pipeline Interlock Refractory Bound, `x0` Isolation & Cycle Decomposition**:
   - `stepForwardPipe_nonload_zero_stall_and_interlock_refractory`
   - `rv32i_x0_hardwired_zero_forwarding_invariance`
   - `rv32i_pipeline_retirement_bubble_fill_cycle_decomposition`
2. **Balanced H-Tree Distributed RC Elmore Monotonicity & Tropical Max-Plus Retiming Slack**:
   - `balanced_htree_elmore_delay_monotone`
   - `retiming_register_shift_preserves_cycle_sum`
   - `tropical_critical_path_slack_preservation_and_htree_elmore_monotonicity`
-/

namespace AxiomaticCircuits

/-! ## Part 1: RV32I Five-Stage Pipeline Interlock Refractory Bound & WB-Retirement Decomposition -/

namespace VerifiedFoundry

/-- Exact count (`0..4`) of valid, non-squashed in-flight instructions occupying the four
    pipeline stage latches (`MEM/WB`, `EX/MEM`, `ID/EX`, and non-squashed `IF/ID`). -/
def inFlightStageOccupancy (p : ForwardPipeState) : Nat :=
  (if p.memWb.isSome then 1 else 0) +
  (if p.exMem.isSome then 1 else 0) +
  (if p.idEx.isSome then 1 else 0) +
  (if p.ifId.isSome && (pendingFlushCount p == 0) then 1 else 0)

/-- Cumulative pipeline penalty bubble count (`load-use interlock stalls + 2 * completed
    control-hazard flushes + pending wrong-path fetch awaiting next-cycle EX squash`). -/
def cumulativeBubbleCycles (p : ForwardPipeState) : Nat :=
  p.stalls + 2 * p.flushes + pendingFlushCount p

/-- Zero-stall non-load bypass and single-cycle load-use interlock two-cycle refractory bound. -/
theorem stepForwardPipe_nonload_zero_stall_and_interlock_refractory
    (fetch : Nat → Option Rv32iFullInst) (p : ForwardPipeState) :
    ((∀ exPc exI, p.idEx = some (exPc, exI) → instIsLoad exI = false) →
      (stepForwardPipe fetch p).stalls = p.stalls) ∧
    (∀ exPc lop rsBase imm12,
      p.idEx = some (exPc, .load lop 0 rsBase imm12) →
      (stepForwardPipe fetch p).stalls = p.stalls) ∧
    p.stalls ≤ (stepForwardPipe fetch p).stalls ∧
    (stepForwardPipe fetch p).stalls ≤ p.stalls + 1 ∧
    ((stepForwardPipe fetch p).stalls = p.stalls + 1 →
      (stepForwardPipe fetch p).idEx = none ∧
      (stepForwardPipe fetch (stepForwardPipe fetch p)).stalls = (stepForwardPipe fetch p).stalls ∧
      (stepForwardPipe fetch (stepForwardPipe fetch p)).flushes = (stepForwardPipe fetch p).flushes) ∧
    (stepForwardPipe fetch (stepForwardPipe fetch p)).stalls ≤ p.stalls + 1 := by
  have hIdNone : ∀ q : ForwardPipeState, q.idEx = none →
      (stepForwardPipe fetch q).stalls = q.stalls ∧
      (stepForwardPipe fetch q).flushes = q.flushes := by
    intro q hq; unfold stepForwardPipe; rw [hq]; exact ⟨rfl, rfl⟩
  have hOneStep : ∀ q : ForwardPipeState,
      q.stalls ≤ (stepForwardPipe fetch q).stalls ∧
      (stepForwardPipe fetch q).stalls ≤ q.stalls + 1 := by
    intro q; unfold stepForwardPipe
    cases q.idEx with
    | none => exact ⟨Nat.le_refl _, Nat.le_succ _⟩
    | some exP =>
      cases exP with
      | mk exPc exI =>
        dsimp only
        cases evalExControlWithForward (commitWbStage q.arch q.memWb q.memWbFwd).regs
            q.exMemFwd q.memWbFwd exPc exI with
        | mk df _ =>
          dsimp only
          cases df with
          | true => rw [if_pos rfl]; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
          | false =>
            rw [if_neg Bool.false_ne_true]
            cases isLoadUseHazard (some (exPc, exI)) q.ifId with
            | true => rw [if_pos rfl]; exact ⟨Nat.le_succ _, Nat.le_refl _⟩
            | false => rw [if_neg Bool.false_ne_true]; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  have hNoHazStall : ∀ (exPc : Nat) (exI : Rv32iFullInst),
      p.idEx = some (exPc, exI) →
      isLoadUseHazard (some (exPc, exI)) p.ifId = false →
      (stepForwardPipe fetch p).stalls = p.stalls := by
    intro exPc exI hid hnh; unfold stepForwardPipe; rw [hid]; dsimp only
    cases evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs
        p.exMemFwd p.memWbFwd exPc exI with
    | mk df _ =>
      dsimp only
      cases df with
      | true => rw [if_pos rfl]
      | false => rw [if_neg Bool.false_ne_true, hnh, if_neg Bool.false_ne_true]
  refine ⟨?_, ?_, (hOneStep p).1, (hOneStep p).2, ?_, ?_⟩
  · intro hNonLoad
    cases hid : p.idEx with
    | none => exact (hIdNone p hid).1
    | some exP =>
      cases exP with
      | mk exPc exI =>
        have hnl : instIsLoad exI = false := hNonLoad exPc exI hid
        have hnh : isLoadUseHazard (some (exPc, exI)) p.ifId = false := by
          unfold isLoadUseHazard
          cases p.ifId with | none => rfl | some idP => cases idP; dsimp only; rw [hnl]; rfl
        exact hNoHazStall exPc exI hid hnh
  · intro exPc lop rsBase imm12 hid
    have hnh : isLoadUseHazard (some (exPc, .load lop 0 rsBase imm12)) p.ifId = false := by
      unfold isLoadUseHazard instIsLoad instDestReg
      cases p.ifId with | none => rfl | some idP => cases idP; rfl
    exact hNoHazStall exPc (.load lop 0 rsBase imm12) hid hnh
  · intro hStallInc
    have hIdNext : (stepForwardPipe fetch p).idEx = none := by
      unfold stepForwardPipe at hStallInc ⊢
      cases hid : p.idEx with
      | none =>
        rw [hid] at hStallInc; dsimp only at hStallInc
        exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self p.stalls) hStallInc)
      | some exP =>
        cases exP with
        | mk exPc exI =>
          rw [hid] at hStallInc; dsimp only at hStallInc ⊢
          cases hCtrl : evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs
              p.exMemFwd p.memWbFwd exPc exI with
          | mk df _ =>
            rw [hCtrl] at hStallInc; dsimp only at hStallInc ⊢
            cases df with
            | true => rw [if_pos rfl]
            | false =>
              rw [if_neg Bool.false_ne_true] at hStallInc ⊢
              cases hhaz : isLoadUseHazard (some (exPc, exI)) p.ifId with
              | true => rw [if_pos rfl]
              | false =>
                rw [hhaz, if_neg Bool.false_ne_true] at hStallInc
                exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self p.stalls) hStallInc)
    obtain ⟨hs2, hf2⟩ := hIdNone (stepForwardPipe fetch p) hIdNext
    exact ⟨hIdNext, hs2, hf2⟩
  · cases hid : p.idEx with
    | none =>
      have hs1 : (stepForwardPipe fetch p).stalls = p.stalls := (hIdNone p hid).1
      have hs2 := (hOneStep (stepForwardPipe fetch p)).2
      rw [hs1] at hs2; exact hs2
    | some exP =>
      cases exP with
      | mk exPc exI =>
        have hSplit :
            (stepForwardPipe fetch p).stalls = p.stalls ∨
            ((stepForwardPipe fetch p).stalls = p.stalls + 1 ∧ (stepForwardPipe fetch p).idEx = none) := by
          unfold stepForwardPipe; rw [hid]; dsimp only
          cases evalExControlWithForward (commitWbStage p.arch p.memWb p.memWbFwd).regs
              p.exMemFwd p.memWbFwd exPc exI with
          | mk df _ =>
            dsimp only
            cases df with
            | true => rw [if_pos rfl]; exact Or.inl rfl
            | false =>
              rw [if_neg Bool.false_ne_true]
              cases isLoadUseHazard (some (exPc, exI)) p.ifId with
              | true => rw [if_pos rfl]; exact Or.inr ⟨rfl, rfl⟩
              | false => rw [if_neg Bool.false_ne_true]; exact Or.inl rfl
        cases hSplit with
        | inl hs1 =>
          have hs2 := (hOneStep (stepForwardPipe fetch p)).2
          rw [hs1] at hs2; exact hs2
        | inr hStall =>
          have hs2 : (stepForwardPipe fetch (stepForwardPipe fetch p)).stalls =
              (stepForwardPipe fetch p).stalls := (hIdNone _ hStall.2).1
          rw [hs2, hStall.1]; exact Nat.le_refl _

/-- Hardwired-zero (`x0`) bypass multiplexer isolation and arbitrary-stream invariance. -/
theorem rv32i_x0_hardwired_zero_forwarding_invariance
    (fetch : Nat → Option Rv32iFullInst) (s0 : Rv32iState) (hx0 : s0.regs 0 = 0) (n : Nat) :
    let pn := runForwardPipeSteps fetch n (initForwardPipe s0)
    (∀ exLatch wbLatch : ForwardLatch,
      selectForwardSrc exLatch wbLatch 0 = .regFile ∧
      resolveForwardedOperand pn.arch.regs exLatch wbLatch 0 = 0) ∧
    (∀ regs exLatch wbLatch instPc inst,
      (evalExForwardLatch regs exLatch wbLatch instPc inst).rd ≠ some 0) ∧
    pn.arch.regs 0 = 0 ∧
    pn.exMemFwd.rd ≠ some 0 ∧
    pn.memWbFwd.rd ≠ some 0 := by
  have hNoneNe0 : (none : Option Nat) ≠ some 0 := fun h => Option.noConfusion h
  have hMkLatchNe0 : ∀ rd : Nat, (if rd == 0 then none else some rd) ≠ some 0 := by
    intro rd
    cases hrd : (rd == 0) with
    | true => rw [if_pos rfl]; exact hNoneNe0
    | false =>
      rw [if_neg Bool.false_ne_true]
      intro h; injection h with hEq; rw [hEq] at hrd; cases hrd
  have hEvalLatchNe0 : ∀ regs exLatch wbLatch instPc inst,
      (evalExForwardLatch regs exLatch wbLatch instPc inst).rd ≠ some 0 := by
    intro regs exLatch wbLatch instPc inst
    unfold evalExForwardLatch
    cases inst with
    | uType uop rd _ => cases uop <;> exact hMkLatchNe0 rd
    | jType rd _ => exact hMkLatchNe0 rd
    | jalr rd _ _ => exact hMkLatchNe0 rd
    | iArith _ rd _ _ => exact hMkLatchNe0 rd
    | iShift _ rd _ _ => exact hMkLatchNe0 rd
    | rType _ rd _ _ => exact hMkLatchNe0 rd
    | load _ _ _ _ => exact hNoneNe0
    | bType _ _ _ _ => exact hNoneNe0
    | store _ _ _ _ => exact hNoneNe0
  have hWriteReg0 : ∀ (regs : Nat → Nat) (rd v : Nat),
      regs 0 = 0 → writeRegFn regs rd v 0 = 0 := by
    intro regs rd v hr0; unfold writeRegFn
    cases hrd : (rd == 0) with
    | true => rw [if_pos rfl]; exact hr0
    | false =>
      rw [if_neg Bool.false_ne_true]
      cases h0rd : (0 == rd) with
      | false => rw [if_neg Bool.false_ne_true]; exact hr0
      | true =>
        have hEq : 0 = rd := of_decide_eq_true (by exact h0rd)
        rw [← hEq] at hrd; cases hrd
  have hCommitWb0 : ∀ (st : Rv32iState) (mw : Option (Nat × Rv32iFullInst)) (mwFwd : ForwardLatch),
      st.regs 0 = 0 → (commitWbStage st mw mwFwd).regs 0 = 0 := by
    intro st mw mwFwd hst0; unfold commitWbStage
    cases mw with
    | none => exact hst0
    | some pair =>
      cases pair with
      | mk wbPc wbI =>
        cases mwFwd.rd with
        | some rd => exact hWriteReg0 st.regs rd mwFwd.val hst0
        | none =>
          cases wbI with
          | load lop rd rs1 imm12 =>
            exact stepArchRv32i_x0_zero { st with pc := wbPc } (.load lop rd rs1 imm12) hst0
          | store sop rs1 rs2 imm12 =>
            exact stepArchRv32i_x0_zero { st with pc := wbPc } (.store sop rs1 rs2 imm12) hst0
          | uType _ _ _ => exact hst0
          | jType _ _ => exact hst0
          | jalr _ _ _ => exact hst0
          | bType _ _ _ _ => exact hst0
          | iArith _ _ _ _ => exact hst0
          | iShift _ _ _ _ => exact hst0
          | rType _ _ _ _ => exact hst0
  have hStream : ∀ m : Nat,
      (runForwardPipeSteps fetch m (initForwardPipe s0)).arch.regs 0 = 0 ∧
      (runForwardPipeSteps fetch m (initForwardPipe s0)).exMemFwd.rd ≠ some 0 ∧
      (runForwardPipeSteps fetch m (initForwardPipe s0)).memWbFwd.rd ≠ some 0 := by
    intro m
    induction m with
    | zero => exact ⟨hx0, hNoneNe0, hNoneNe0⟩
    | succ m0 ih =>
      obtain ⟨hr0, hex0, _⟩ := ih
      dsimp only [runForwardPipeSteps]
      let pm := runForwardPipeSteps fetch m0 (initForwardPipe s0)
      have hWb0 : (commitWbStage pm.arch pm.memWb pm.memWbFwd).regs 0 = 0 :=
        hCommitWb0 pm.arch pm.memWb pm.memWbFwd hr0
      change (stepForwardPipe fetch pm).arch.regs 0 = 0 ∧
             (stepForwardPipe fetch pm).exMemFwd.rd ≠ some 0 ∧
             (stepForwardPipe fetch pm).memWbFwd.rd ≠ some 0
      unfold stepForwardPipe
      cases pm.idEx with
      | none => exact ⟨hWb0, hNoneNe0, hex0⟩
      | some exP =>
        cases exP with
        | mk exPc exI =>
          dsimp only
          cases evalExControlWithForward (commitWbStage pm.arch pm.memWb pm.memWbFwd).regs
              pm.exMemFwd pm.memWbFwd exPc exI with
          | mk df _ =>
            dsimp only
            cases df with
            | true => rw [if_pos rfl]; exact ⟨hWb0, hEvalLatchNe0 _ _ _ exPc exI, hex0⟩
            | false =>
              rw [if_neg Bool.false_ne_true]
              cases isLoadUseHazard (some (exPc, exI)) pm.ifId with
              | true => rw [if_pos rfl]; exact ⟨hWb0, hEvalLatchNe0 _ _ _ exPc exI, hex0⟩
              | false => rw [if_neg Bool.false_ne_true]; exact ⟨hWb0, hEvalLatchNe0 _ _ _ exPc exI, hex0⟩
  obtain ⟨hn0, hnEx, hnWb⟩ := hStream n
  exact ⟨fun _ _ => ⟨rfl, rfl⟩, hEvalLatchNe0, hn0, hnEx, hnWb⟩

private def optStageMatchesRom (prog : Nat → Rv32iFullInst) (s : Rv32iState) :
    Option (Nat × Rv32iFullInst) → Prop
  | none => True
  | some (pc, inst) => pc = s.pc ∧ inst = prog s.pc

private def stageMemState (prog : Nat → Rv32iFullInst) (sRet : Rv32iState) (p : ForwardPipeState) : Rv32iState :=
  stepArchRomIter prog (if p.memWb.isSome then 1 else 0) sRet

private def stageExState (prog : Nat → Rv32iFullInst) (sRet : Rv32iState) (p : ForwardPipeState) : Rv32iState :=
  stepArchRomIter prog (if p.exMem.isSome then 1 else 0) (stageMemState prog sRet p)

private def stageIdState (prog : Nat → Rv32iFullInst) (sRet : Rv32iState) (p : ForwardPipeState) : Rv32iState :=
  stepArchRomIter prog (if p.idEx.isSome then 1 else 0) (stageExState prog sRet p)

private structure ValidRetirementStageQueue
    (prog : Nat → Rv32iFullInst) (sRet : Rv32iState) (p : ForwardPipeState) : Prop where
  pipe_valid  : ValidForwardPipe p
  wb_arch_eq  : p.arch.regs = sRet.regs ∧ p.arch.mem = sRet.mem
  memWb_match : optStageMatchesRom prog sRet p.memWb
  exMem_match : optStageMatchesRom prog (stageMemState prog sRet p) p.exMem
  idEx_match  : optStageMatchesRom prog (stageExState prog sRet p) p.idEx
  ifId_match  :
    pendingFlushCount p = 0 →
      match p.ifId with
      | none => p.arch.pc = (stageIdState prog sRet p).pc
      | some (idPc, idI) =>
        idPc = (stageIdState prog sRet p).pc ∧ idI = prog (stageIdState prog sRet p).pc

private theorem drainOptStage_of_optStageMatchesRom
    (prog : Nat → Rv32iFullInst) (sArch sSeq : Rv32iState)
    (st : Option (Nat × Rv32iFullInst))
    (hRegs : sArch.regs = sSeq.regs) (hMem : sArch.mem = sSeq.mem)
    (hMatch : optStageMatchesRom prog sSeq st) :
    let sNext := stepArchRomIter prog (if st.isSome then 1 else 0) sSeq
    (drainOptStage sArch st).regs = sNext.regs ∧
    (drainOptStage sArch st).mem = sNext.mem ∧
    (∀ pc inst, st = some (pc, inst) → drainOptStage sArch st = sNext) := by
  cases st with
  | none => exact ⟨hRegs, hMem, fun _ _ h => Option.noConfusion h⟩
  | some pair =>
    cases pair with
    | mk pc inst =>
      dsimp only [optStageMatchesRom, Option.isSome, drainOptStage, stepArchRomIter, stepArchRom] at hMatch ⊢
      have hStEq : ({ sArch with pc := pc } : Rv32iState) = sSeq := by
        cases sArch; cases sSeq
        dsimp only at hRegs hMem hMatch ⊢
        rw [hMatch.1, hRegs, hMem]
      unfold stepArchAtPc; rw [hStEq, hMatch.2]
      exact ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- In-order `WB`-retirement, bubble-penalty, and pipeline-fill exact cycle decomposition theorem. -/
theorem rv32i_pipeline_retirement_bubble_fill_cycle_decomposition
    (prog : Nat → Rv32iFullInst) (s0 : Rv32iState) (n : Nat) :
    let pn := runForwardPipeSteps (fetchProg prog) n (initForwardPipe s0)
    ∃ retired : Nat,
      retired + cumulativeBubbleCycles pn + inFlightStageOccupancy pn = n ∧
      inFlightStageOccupancy pn ≤ 4 ∧
      2 * pn.stalls ≤ n ∧
      pn.arch.regs = (stepArchRomIter prog retired s0).regs ∧
      pn.arch.mem = (stepArchRomIter prog retired s0).mem ∧
      pipeDrainState (eraseForwardLatches pn) =
        stepArchRomIter prog (retired + inFlightStageOccupancy pn) s0 ∧
      (s0.regs 0 = 0 → pn.arch.regs 0 = 0) := by
  have stepArchRomIterCompose : ∀ (a b : Nat) (s : Rv32iState),
      stepArchRomIter prog (a + b) s = stepArchRomIter prog b (stepArchRomIter prog a s) := by
    intro a b; induction b with
    | zero => intro _; rfl
    | succ b0 ih =>
      intro s; rw [← Nat.add_assoc, stepArchRomIter, stepArchRomIter, ih s]
  have cycleDecompBalance :
      ∀ (ret w e B pend dB e' d' f' dOld fOld : Nat),
        dB + (e' + d' + f') = pend + (dOld + fOld) + 1 →
        (ret + w) + (B + dB) + (((e + e') + d') + f') =
          (ret + (B + pend) + (((w + e) + dOld) + fOld)) + 1 := by
    intro ret w e B pend dB e' d' f' dOld fOld hTail
    have hGroupNew : ((e + e') + d') + f' = e + (e' + d' + f') := by
      rw [Nat.add_assoc (e + e') d' f', Nat.add_assoc e e' (d' + f'), Nat.add_assoc e' d' f']
    have hGroupOld : ((w + e) + dOld) + fOld = (w + e) + (dOld + fOld) := by
      rw [Nat.add_assoc (w + e) dOld fOld]
    rw [hGroupNew, hGroupOld]
    have hL : (ret + w) + (B + dB) + (e + (e' + d' + f')) =
        ret + B + w + e + (dB + (e' + d' + f')) := by
      rw [← Nat.add_assoc (ret + w) B dB,
          Nat.add_assoc ret w B, Nat.add_comm w B, ← Nat.add_assoc ret B w,
          Nat.add_assoc (ret + B + w) dB (e + (e' + d' + f')),
          ← Nat.add_assoc dB e (e' + d' + f'), Nat.add_comm dB e, Nat.add_assoc e dB (e' + d' + f'),
          ← Nat.add_assoc (ret + B + w) e (dB + (e' + d' + f'))]
    have hR : (ret + (B + pend) + ((w + e) + (dOld + fOld))) + 1 =
        ret + B + w + e + (pend + (dOld + fOld) + 1) := by
      rw [← Nat.add_assoc ret B pend,
          Nat.add_assoc (ret + B) pend ((w + e) + (dOld + fOld)),
          ← Nat.add_assoc pend (w + e) (dOld + fOld), Nat.add_comm pend (w + e),
          Nat.add_assoc (w + e) pend (dOld + fOld),
          ← Nat.add_assoc (ret + B) (w + e) (pend + (dOld + fOld)),
          ← Nat.add_assoc (ret + B) w e,
          Nat.add_assoc (ret + B + w + e) (pend + (dOld + fOld)) 1]
    rw [hL, hR, hTail]
  have hAddLe : ∀ {a b c d : Nat}, a ≤ b → c ≤ d → a + c ≤ b + d :=
    fun ha hb => Nat.le_trans (Nat.add_le_add_right ha _) (Nat.add_le_add_left hb _)
  have hBitLe1 : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
  have hOccLe4 : ∀ q : ForwardPipeState, inFlightStageOccupancy q ≤ 4 := by
    intro q; unfold inFlightStageOccupancy
    exact hAddLe (hAddLe (hAddLe (hBitLe1 _) (hBitLe1 _)) (hBitLe1 _)) (hBitLe1 _)
  have hStallPair : ∀ m : Nat,
      2 * (runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)).stalls ≤ m ∧
      2 * (runForwardPipeSteps (fetchProg prog) (m + 1) (initForwardPipe s0)).stalls ≤ m + 1 := by
    intro m
    induction m with
    | zero => exact ⟨Nat.le_refl 0, Nat.zero_le 1⟩
    | succ m0 ih =>
      refine ⟨ih.2, ?_⟩
      let pm := runForwardPipeSteps (fetchProg prog) m0 (initForwardPipe s0)
      have hTwo :=
        (stepForwardPipe_nonload_zero_stall_and_interlock_refractory (fetchProg prog) pm).2.2.2.2.2
      have hMul : 2 * (stepForwardPipe (fetchProg prog) (stepForwardPipe (fetchProg prog) pm)).stalls ≤
          2 * pm.stalls + 2 := by
        have h1 := Nat.mul_le_mul_left 2 hTwo; rw [Nat.mul_add] at h1; exact h1
      exact Nat.le_trans hMul (Nat.add_le_add_right ih.1 2)
  have hNoFlushPc : ∀ (st : Rv32iState) (inst : Rv32iFullInst),
      exTriggersFlush st inst = false →
      (stepArchRv32i st inst).pc = wrap32 (st.pc + 4) := by
    intro st inst hnf
    cases inst with
    | uType uop _ _ => cases uop <;> rfl
    | jType _ _ => cases hnf
    | jalr _ _ _ => cases hnf
    | bType op rs1 rs2 imm13 =>
      dsimp only [exTriggersFlush] at hnf; unfold stepArchRv32i; dsimp only
      rw [hnf, if_neg Bool.false_ne_true]
    | load _ _ _ _ => rfl
    | store _ _ _ _ => rfl
    | iArith _ _ _ _ => rfl
    | iShift _ _ _ _ => rfl
    | rType _ _ _ _ => rfl
  have hPendComp : ∀ q : ForwardPipeState,
      pendingFlushCount q + (if true && (pendingFlushCount q == 0) then 1 else 0) = 1 := by
    intro q; unfold pendingFlushCount
    cases q.idEx with
    | none => rfl
    | some pair =>
      cases pair with
      | mk exPc exI =>
        dsimp only
        cases exTriggersFlush { drainOptStage (drainOptStage q.arch q.memWb) q.exMem with pc := exPc } exI <;> rfl
  have hStepMemWb : ∀ q : ForwardPipeState, (stepForwardPipe (fetchProg prog) q).memWb = q.exMem := by
    intro q; unfold stepForwardPipe
    cases q.idEx with
    | none => rfl
    | some exP =>
      cases exP with
      | mk exPc exI =>
        dsimp only
        cases evalExControlWithForward (commitWbStage q.arch q.memWb q.memWbFwd).regs
            q.exMemFwd q.memWbFwd exPc exI with
        | mk df _ => dsimp only; cases df <;> cases isLoadUseHazard (some (exPc, exI)) q.ifId <;> rfl
  have hDrainFromQueue : ∀ (ret : Nat) (q : ForwardPipeState),
      ValidRetirementStageQueue prog (stepArchRomIter prog ret s0) q →
      pipeDrainState (eraseForwardLatches q) =
        stepArchRomIter prog (ret + inFlightStageOccupancy q) s0 := by
    intro ret q hq
    let sWb := stepArchRomIter prog ret s0
    obtain ⟨hs1R, hs1M, _⟩ :=
      drainOptStage_of_optStageMatchesRom prog q.arch sWb q.memWb hq.wb_arch_eq.1 hq.wb_arch_eq.2 hq.memWb_match
    obtain ⟨hs2R, hs2M, _⟩ :=
      drainOptStage_of_optStageMatchesRom prog (drainOptStage q.arch q.memWb) (stageMemState prog sWb q) q.exMem hs1R hs1M hq.exMem_match
    obtain ⟨_, _, hs3Full⟩ :=
      drainOptStage_of_optStageMatchesRom prog (drainOptStage (drainOptStage q.arch q.memWb) q.exMem) (stageExState prog sWb q) q.idEx hs2R hs2M hq.idEx_match
    have hChainEq :
        stepArchRomIter prog (if q.ifId.isSome && (pendingFlushCount q == 0) then 1 else 0) (stageIdState prog sWb q) =
        stepArchRomIter prog (ret + inFlightStageOccupancy q) s0 := by
      unfold stageIdState stageExState stageMemState inFlightStageOccupancy
      let w := if q.memWb.isSome then 1 else 0
      let e := if q.exMem.isSome then 1 else 0
      let d := if q.idEx.isSome then 1 else 0
      let f := if q.ifId.isSome && (pendingFlushCount q == 0) then 1 else 0
      change stepArchRomIter prog f (stepArchRomIter prog d (stepArchRomIter prog e (stepArchRomIter prog w (stepArchRomIter prog ret s0)))) =
             stepArchRomIter prog (ret + (w + e + d + f)) s0
      rw [← stepArchRomIterCompose ret w s0,
          ← stepArchRomIterCompose (ret + w) e s0,
          ← stepArchRomIterCompose (ret + w + e) d s0,
          ← stepArchRomIterCompose (ret + w + e + d) f s0,
          Nat.add_assoc ret w e, Nat.add_assoc ret (w + e) d, Nat.add_assoc ret (w + e + d) f]
    have hPipeEq : pipeDrainState (eraseForwardLatches q) =
        (let s2 := drainOptStage (drainOptStage q.arch q.memWb) q.exMem
         let s3 := drainOptStage s2 q.idEx
         match q.idEx with
         | some (exPc, exI) =>
           if exTriggersFlush { s2 with pc := exPc } exI then s3 else drainOptStage s3 q.ifId
         | none => drainOptStage s3 q.ifId) := by
      unfold pipeDrainState eraseForwardLatches drainOptStage
      cases q.memWb <;> cases q.exMem <;> cases q.idEx <;> cases q.ifId <;> rfl
    rw [← hChainEq]
    have hIfMatch := hq.ifId_match
    cases hid : q.idEx with
    | none =>
      have hPend0 : pendingFlushCount q = 0 := by unfold pendingFlushCount; rw [hid]
      have hIf := hIfMatch hPend0
      have hsIdEq : stageIdState prog sWb q = stageExState prog sWb q := by
        unfold stageIdState; rw [hid]; rfl
      cases hif : q.ifId with
      | none =>
        rw [hif] at hIf
        have hSync := hq.pipe_valid.fetch_pc_sync; rw [hif] at hSync
        have hDrainEqS2 : pipeDrainState (eraseForwardLatches q) =
            drainOptStage (drainOptStage q.arch q.memWb) q.exMem := by
          rw [hPipeEq]; dsimp only; rw [hid, hif]; rfl
        have hs2Pc : (drainOptStage (drainOptStage q.arch q.memWb) q.exMem).pc = (stageIdState prog sWb q).pc := by
          rw [← hDrainEqS2, hSync.2, hIf]
        rw [hsIdEq] at hs2Pc; rw [hDrainEqS2, hsIdEq]
        dsimp only [Option.isSome, Bool.false_and, stepArchRomIter]
        have hs2R' : (drainOptStage (drainOptStage q.arch q.memWb) q.exMem).regs = (stageExState prog sWb q).regs := hs2R
        have hs2M' : (drainOptStage (drainOptStage q.arch q.memWb) q.exMem).mem = (stageExState prog sWb q).mem := hs2M
        cases hL : drainOptStage (drainOptStage q.arch q.memWb) q.exMem
        cases hR : stageExState prog sWb q
        rw [hL, hR] at hs2Pc hs2R' hs2M'
        dsimp only at hs2Pc hs2R' hs2M'
        rw [hs2Pc, hs2R', hs2M']
      | some idPair =>
        cases idPair with
        | mk idPc idI =>
          rw [hif] at hIf
          have hDrainEq : pipeDrainState (eraseForwardLatches q) =
              drainOptStage (drainOptStage (drainOptStage q.arch q.memWb) q.exMem) (some (idPc, idI)) := by
            rw [hPipeEq]; dsimp only; rw [hid, hif]; rfl
          rw [hDrainEq, hPend0]
          have hs2R' : (drainOptStage (drainOptStage q.arch q.memWb) q.exMem).regs = (stageIdState prog sWb q).regs := by
            rw [hsIdEq]; exact hs2R
          have hs2M' : (drainOptStage (drainOptStage q.arch q.memWb) q.exMem).mem = (stageIdState prog sWb q).mem := by
            rw [hsIdEq]; exact hs2M
          exact (drainOptStage_of_optStageMatchesRom prog
            (drainOptStage (drainOptStage q.arch q.memWb) q.exMem) (stageIdState prog sWb q)
            (some (idPc, idI)) hs2R' hs2M' hIf).2.2 idPc idI rfl
    | some exPair =>
      cases exPair with
      | mk exPc exI =>
        have h3Full : drainOptStage (drainOptStage (drainOptStage q.arch q.memWb) q.exMem) (some (exPc, exI)) =
            stageIdState prog sWb q := by
          have hf := hs3Full exPc exI hid; unfold stageIdState; rw [hid] at hf ⊢; exact hf
        cases htf : exTriggersFlush { drainOptStage (drainOptStage q.arch q.memWb) q.exMem with pc := exPc } exI with
        | true =>
          have hPend1 : pendingFlushCount q = 1 := by
            unfold pendingFlushCount; rw [hid]; dsimp only; rw [htf, if_pos rfl]
          have hDrainEq : pipeDrainState (eraseForwardLatches q) =
              drainOptStage (drainOptStage (drainOptStage q.arch q.memWb) q.exMem) (some (exPc, exI)) := by
            rw [hPipeEq]; dsimp only; rw [hid]; dsimp only; rw [htf, if_pos rfl]
          have hIfFalse : (q.ifId.isSome && (pendingFlushCount q == 0)) = false := by
            rw [hPend1]; cases q.ifId.isSome <;> rfl
          rw [hDrainEq, hIfFalse, if_neg Bool.false_ne_true]
          exact h3Full
        | false =>
          have hPend0 : pendingFlushCount q = 0 := by
            unfold pendingFlushCount; rw [hid]; dsimp only; rw [htf, if_neg Bool.false_ne_true]
          have hIf := hIfMatch hPend0
          have hSync := hq.pipe_valid.fetch_pc_sync
          cases hif : q.ifId with
          | none => rw [hif] at hSync; rw [hSync.1] at hid; nomatch hid
          | some idPair =>
            cases idPair with
            | mk idPc idI =>
              rw [hif] at hIf
              have hDrainEq : pipeDrainState (eraseForwardLatches q) =
                  drainOptStage (drainOptStage (drainOptStage (drainOptStage q.arch q.memWb) q.exMem) (some (exPc, exI))) (some (idPc, idI)) := by
                rw [hPipeEq]; dsimp only; rw [hid, hif]; dsimp only; rw [htf, if_neg Bool.false_ne_true]
              rw [hDrainEq, hPend0, h3Full]
              exact (drainOptStage_of_optStageMatchesRom prog
                (stageIdState prog sWb q) (stageIdState prog sWb q)
                (some (idPc, idI)) rfl rfl hIf).2.2 idPc idI rfl
  have hStepQueue : ∀ (ret : Nat) (q : ForwardPipeState),
      ValidRetirementStageQueue prog (stepArchRomIter prog ret s0) q →
      let w := if q.memWb.isSome then 1 else 0
      ValidRetirementStageQueue prog (stepArchRomIter prog (ret + w) s0) (stepForwardPipe (fetchProg prog) q) ∧
      ((ret + w) + cumulativeBubbleCycles (stepForwardPipe (fetchProg prog) q) +
        inFlightStageOccupancy (stepForwardPipe (fetchProg prog) q)) =
        (ret + cumulativeBubbleCycles q + inFlightStageOccupancy q) + 1 := by
    intro ret q hq
    let sWb := stepArchRomIter prog ret s0
    let w := if q.memWb.isSome then 1 else 0
    let e := if q.exMem.isSome then 1 else 0
    have hsWb' : stepArchRomIter prog (ret + w) s0 = stageMemState prog sWb q :=
      stepArchRomIterCompose ret w s0
    have hv' : ValidForwardPipe (stepForwardPipe (fetchProg prog) q) :=
      (stepForwardPipe_burch_dill_commutes prog q hq.pipe_valid).1
    obtain ⟨_, hIfRef, hIdRef, hExRef, hWbRef, hFlRef, hStRef, hRgRef, hMmRef⟩ :=
      stepForwardPipe_preserves_data_and_refines_stepPipe (fetchProg prog) q hq.pipe_valid.data_valid
    obtain ⟨hs1R, hs1M, _⟩ :=
      drainOptStage_of_optStageMatchesRom prog q.arch sWb q.memWb hq.wb_arch_eq.1 hq.wb_arch_eq.2 hq.memWb_match
    have hsMem' : stageMemState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q) =
        stageExState prog sWb q := by
      dsimp only [stageMemState, stageExState]; rw [hStepMemWb q]
    have hStepPipeUnfold :
        stepPipe (fetchProg prog) (eraseForwardLatches q) =
        (let sAfterWb := drainOptStage q.arch q.memWb
         let sAtEx := drainOptStage sAfterWb q.exMem
         match q.idEx with
         | some (exPc, exI) =>
           if exTriggersFlush { sAtEx with pc := exPc } exI then
             { arch := { sAfterWb with pc := (stepArchAtPc sAtEx exPc exI).pc }
               ifId := none, idEx := none, exMem := q.idEx, memWb := q.exMem
               flushes := q.flushes + 1, stalls := q.stalls }
           else if isLoadUseHazard q.idEx q.ifId then
             { arch := sAfterWb
               ifId := q.ifId, idEx := none, exMem := q.idEx, memWb := q.exMem
               flushes := q.flushes, stalls := q.stalls + 1 }
           else
             { arch := { sAfterWb with pc := wrap32 (q.arch.pc + 4) }
               ifId := some (q.arch.pc, prog q.arch.pc)
               idEx := q.ifId, exMem := q.idEx, memWb := q.exMem
               flushes := q.flushes, stalls := q.stalls }
         | none =>
           { arch := { sAfterWb with pc := wrap32 (q.arch.pc + 4) }
             ifId := some (q.arch.pc, prog q.arch.pc)
             idEx := q.ifId, exMem := none, memWb := q.exMem
             flushes := q.flushes, stalls := q.stalls }) := by
      unfold stepPipe eraseForwardLatches drainOptStage fetchProg
      cases q.memWb <;> cases q.exMem <;> rfl
    rw [hStepPipeUnfold] at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
    have hIfMatch := hq.ifId_match
    have hIdMatch := hq.idEx_match
    cases hid : q.idEx with
    | none =>
      rw [hid] at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
      dsimp only at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
      have hPend0 : pendingFlushCount q = 0 := by unfold pendingFlushCount; rw [hid]
      have hIfPrev := hIfMatch hPend0
      have hsIdEq : stageIdState prog sWb q = stageExState prog sWb q := by
        dsimp only [stageIdState]; rw [hid]; rfl
      have hArchEq' : (stepForwardPipe (fetchProg prog) q).arch.regs = (stageMemState prog sWb q).regs ∧
          (stepForwardPipe (fetchProg prog) q).arch.mem = (stageMemState prog sWb q).mem :=
        ⟨hRgRef.trans hs1R, hMmRef.trans hs1M⟩
      have hsEx' : stageExState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q) =
          stageExState prog sWb q := by
        dsimp only [stageExState]; rw [hExRef, hsMem']; rfl
      cases hif : q.ifId with
      | none =>
        rw [hif] at hIdRef hIfPrev
        have hPend'0 : pendingFlushCount (stepForwardPipe (fetchProg prog) q) = 0 := by
          unfold pendingFlushCount; rw [hIdRef]
        have hsId' : stageIdState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q) =
            stageIdState prog sWb q := by
          change stepArchRomIter prog (if (stepForwardPipe (fetchProg prog) q).idEx.isSome then 1 else 0)
            (stageExState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q)) = _
          rw [hIdRef, hsEx']; exact hsIdEq.symm
        refine ⟨?_, ?_⟩
        · rw [hsWb']
          exact { pipe_valid := hv'
                  wb_arch_eq := hArchEq'
                  memWb_match := by rw [hWbRef]; exact hq.exMem_match
                  exMem_match := by rw [hExRef]; trivial
                  idEx_match := by rw [hIdRef]; trivial
                  ifId_match := fun _ => by rw [hIfRef, hsId']; exact ⟨hIfPrev, congrArg prog hIfPrev⟩ }
        · unfold cumulativeBubbleCycles inFlightStageOccupancy
          rw [hWbRef, hExRef, hIdRef, hIfRef, hFlRef, hStRef, hPend'0, hid, hif, hPend0]
          exact cycleDecompBalance ret w e (q.stalls + 2 * q.flushes) 0 0 0 0 1 0 0 rfl
      | some idPair =>
        cases idPair with
        | mk idPc idI =>
          rw [hif] at hIdRef hIfPrev
          have hSync := hq.pipe_valid.fetch_pc_sync; rw [hif] at hSync
          have hsId' : stageIdState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q) =
              stepArchRom prog (stageIdState prog sWb q) := by
            change stepArchRomIter prog (if (stepForwardPipe (fetchProg prog) q).idEx.isSome then 1 else 0)
              (stageExState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q)) = _
            rw [hIdRef, hsEx', ← hsIdEq]; rfl
          refine ⟨?_, ?_⟩
          · rw [hsWb']
            refine { pipe_valid := hv'
                     wb_arch_eq := hArchEq'
                     memWb_match := by rw [hWbRef]; exact hq.exMem_match
                     exMem_match := by rw [hExRef]; trivial
                     idEx_match := by rw [hIdRef, hsEx', ← hsIdEq]; exact hIfPrev
                     ifId_match := ?_ }
            intro hPend'0; rw [hIfRef, hsId']
            have hNoFl : exTriggersFlush (stageIdState prog sWb q) idI = false := by
              unfold pendingFlushCount at hPend'0
              rw [hIdRef, hWbRef, hExRef] at hPend'0
              obtain ⟨hs1'R, hs1'M, _⟩ :=
                drainOptStage_of_optStageMatchesRom prog (stepForwardPipe (fetchProg prog) q).arch
                  (stageMemState prog sWb q) q.exMem hArchEq'.1 hArchEq'.2 hq.exMem_match
              have hs1'R2 : (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem).regs =
                  (stageIdState prog sWb q).regs := by rw [hsIdEq]; exact hs1'R
              have hs1'M2 : (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem).mem =
                  (stageIdState prog sWb q).mem := by rw [hsIdEq]; exact hs1'M
              have hIfPc : idPc = (stageIdState prog sWb q).pc := hIfPrev.1
              have hS2Eq : ({ pc := idPc
                              regs := (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem).regs
                              mem := (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem).mem } : Rv32iState) =
                  stageIdState prog sWb q := by
                cases hB : stageIdState prog sWb q with
                | mk bPc bRegs bMem =>
                  rw [hB] at hIfPc hs1'R2 hs1'M2; dsimp only at hIfPc hs1'R2 hs1'M2
                  rw [hIfPc, hs1'R2, hs1'M2]
              have hPendSimpl :
                  (if exTriggersFlush
                      { pc := idPc
                        regs := (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem).regs
                        mem := (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem).mem } idI then 1 else 0) = 0 :=
                hPend'0
              rw [hS2Eq] at hPendSimpl
              cases htf : exTriggersFlush (stageIdState prog sWb q) idI with
              | false => rfl
              | true => rw [htf, if_pos rfl] at hPendSimpl; cases hPendSimpl
            have hNextPc : (stepArchRom prog (stageIdState prog sWb q)).pc = q.arch.pc := by
              unfold stepArchRom; rw [← hIfPrev.2, hNoFlushPc _ idI hNoFl, ← hIfPrev.1, hSync]
            rw [hNextPc]; exact ⟨rfl, rfl⟩
          · have hpc1 := hPendComp (stepForwardPipe (fetchProg prog) q)
            let p'c := pendingFlushCount (stepForwardPipe (fetchProg prog) q)
            let b' := if true && (p'c == 0) then 1 else 0
            have hbp : p'c + b' = 1 := hpc1
            unfold cumulativeBubbleCycles inFlightStageOccupancy
            rw [hWbRef, hExRef, hIdRef, hIfRef, hFlRef, hStRef, hid, hif, hPend0]
            have hTail : p'c + (0 + 1 + b') = 0 + (0 + 1) + 1 := by
              change p'c + (1 + b') = 2
              rw [← Nat.add_assoc p'c 1 b', Nat.add_comm p'c 1, Nat.add_assoc 1 p'c b', hbp]
            exact cycleDecompBalance ret w e (q.stalls + 2 * q.flushes) 0 p'c 0 1 b' 0 1 hTail
    | some exPair =>
      cases exPair with
      | mk exPc exI =>
        rw [hid] at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef hIdMatch
        dsimp only at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
        have hsIdDef : stageIdState prog sWb q = stepArchRom prog (stageExState prog sWb q) := by
          dsimp only [stageIdState]; rw [hid]; rfl
        cases htf : exTriggersFlush { drainOptStage (drainOptStage q.arch q.memWb) q.exMem with pc := exPc } exI with
        | true =>
          rw [htf, if_pos rfl] at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
          dsimp only at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
          have hArchEq' : (stepForwardPipe (fetchProg prog) q).arch.regs = (stageMemState prog sWb q).regs ∧
              (stepForwardPipe (fetchProg prog) q).arch.mem = (stageMemState prog sWb q).mem :=
            ⟨hRgRef.trans hs1R, hMmRef.trans hs1M⟩
          have hPend1 : pendingFlushCount q = 1 := by
            unfold pendingFlushCount; rw [hid]; dsimp only; rw [htf, if_pos rfl]
          have hPend'0 : pendingFlushCount (stepForwardPipe (fetchProg prog) q) = 0 := by
            unfold pendingFlushCount; rw [hIdRef]
          have hsEx' : stageExState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q) =
              stageIdState prog sWb q := by
            dsimp only [stageExState]; rw [hExRef, hsMem', hsIdDef]; rfl
          have hsId' : stageIdState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q) =
              stageIdState prog sWb q := by
            change stepArchRomIter prog (if (stepForwardPipe (fetchProg prog) q).idEx.isSome then 1 else 0)
              (stageExState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q)) = _
            rw [hIdRef, hsEx']; rfl
          refine ⟨?_, ?_⟩
          · rw [hsWb']
            refine { pipe_valid := hv'
                     wb_arch_eq := hArchEq'
                     memWb_match := by rw [hWbRef]; exact hq.exMem_match
                     exMem_match := by rw [hExRef, hsMem']; exact hIdMatch
                     idEx_match := by rw [hIdRef]; trivial
                     ifId_match := ?_ }
            intro _; rw [hIfRef, hsId']
            have hSync' := hv'.fetch_pc_sync; rw [hIfRef] at hSync'
            obtain ⟨hs1'R, hs1'M, _⟩ :=
              drainOptStage_of_optStageMatchesRom prog (stepForwardPipe (fetchProg prog) q).arch
                (stageMemState prog sWb q) q.exMem hArchEq'.1 hArchEq'.2 hq.exMem_match
            have hs2'Full :=
              (drainOptStage_of_optStageMatchesRom prog
                (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem)
                (stageExState prog sWb q) (some (exPc, exI)) hs1'R hs1'M hIdMatch).2.2 exPc exI rfl
            have hDrainQ' : pipeDrainState (eraseForwardLatches (stepForwardPipe (fetchProg prog) q)) =
                drainOptStage (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem) (some (exPc, exI)) := by
              unfold pipeDrainState eraseForwardLatches drainOptStage
              rw [hWbRef, hExRef, hIdRef, hIfRef]; dsimp only; cases q.exMem <;> rfl
            rw [← hSync'.2, hDrainQ', hs2'Full, hsIdDef]; rfl
          · unfold cumulativeBubbleCycles inFlightStageOccupancy
            rw [hWbRef, hExRef, hIdRef, hIfRef, hFlRef, hStRef, hPend'0, hid, hPend1]
            have hIfFalse : (q.ifId.isSome && (1 == 0)) = false := by cases q.ifId.isSome <;> rfl
            rw [hIfFalse, Nat.mul_add 2 q.flushes 1, Nat.add_zero,
                ← Nat.add_assoc q.stalls (2 * q.flushes) 2]
            exact cycleDecompBalance ret w e (q.stalls + 2 * q.flushes) 1 2 1 0 0 1 0 rfl
        | false =>
          rw [htf, if_neg Bool.false_ne_true] at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
          have hPend0 : pendingFlushCount q = 0 := by
            unfold pendingFlushCount; rw [hid]; dsimp only; rw [htf, if_neg Bool.false_ne_true]
          have hIfPrev := hIfMatch hPend0
          have hSync := hq.pipe_valid.fetch_pc_sync
          cases hif : q.ifId with
          | none => rw [hif] at hSync; rw [hSync.1] at hid; nomatch hid
          | some idPair =>
            cases idPair with
            | mk idPc idI =>
              rw [hif] at hSync hIfPrev hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
              cases hhaz : isLoadUseHazard (some (exPc, exI)) (some (idPc, idI)) with
              | true =>
                rw [hhaz, if_pos rfl] at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
                dsimp only at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
                have hArchEq' : (stepForwardPipe (fetchProg prog) q).arch.regs = (stageMemState prog sWb q).regs ∧
                    (stepForwardPipe (fetchProg prog) q).arch.mem = (stageMemState prog sWb q).mem :=
                  ⟨hRgRef.trans hs1R, hMmRef.trans hs1M⟩
                have hPend'0 : pendingFlushCount (stepForwardPipe (fetchProg prog) q) = 0 := by
                  unfold pendingFlushCount; rw [hIdRef]
                have hsEx' : stageExState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q) =
                    stageIdState prog sWb q := by
                  dsimp only [stageExState]; rw [hExRef, hsMem', hsIdDef]; rfl
                have hsId' : stageIdState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q) =
                    stageIdState prog sWb q := by
                  change stepArchRomIter prog (if (stepForwardPipe (fetchProg prog) q).idEx.isSome then 1 else 0)
                    (stageExState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q)) = _
                  rw [hIdRef, hsEx']; rfl
                refine ⟨?_, ?_⟩
                · rw [hsWb']
                  exact { pipe_valid := hv'
                          wb_arch_eq := hArchEq'
                          memWb_match := by rw [hWbRef]; exact hq.exMem_match
                          exMem_match := by rw [hExRef, hsMem']; exact hIdMatch
                          idEx_match := by rw [hIdRef]; trivial
                          ifId_match := fun _ => by rw [hIfRef, hsId']; exact hIfPrev }
                · unfold cumulativeBubbleCycles inFlightStageOccupancy
                  rw [hWbRef, hExRef, hIdRef, hIfRef, hFlRef, hStRef, hPend'0, hid, hif, hPend0]
                  have hStAdd : (q.stalls + 1) + 2 * q.flushes + 0 = (q.stalls + 2 * q.flushes) + 1 := by
                    rw [Nat.add_zero, Nat.add_assoc q.stalls 1 (2 * q.flushes),
                        Nat.add_comm 1 (2 * q.flushes), ← Nat.add_assoc q.stalls (2 * q.flushes) 1]
                  rw [hStAdd]
                  exact cycleDecompBalance ret w e (q.stalls + 2 * q.flushes) 0 1 1 0 1 1 1 rfl
              | false =>
                rw [hhaz, if_neg Bool.false_ne_true] at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
                dsimp only at hIfRef hIdRef hExRef hWbRef hFlRef hStRef hRgRef hMmRef
                have hArchEq' : (stepForwardPipe (fetchProg prog) q).arch.regs = (stageMemState prog sWb q).regs ∧
                    (stepForwardPipe (fetchProg prog) q).arch.mem = (stageMemState prog sWb q).mem :=
                  ⟨hRgRef.trans hs1R, hMmRef.trans hs1M⟩
                have hsEx' : stageExState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q) =
                    stageIdState prog sWb q := by
                  dsimp only [stageExState]; rw [hExRef, hsMem', hsIdDef]; rfl
                have hsId' : stageIdState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q) =
                    stepArchRom prog (stageIdState prog sWb q) := by
                  change stepArchRomIter prog (if (stepForwardPipe (fetchProg prog) q).idEx.isSome then 1 else 0)
                    (stageExState prog (stageMemState prog sWb q) (stepForwardPipe (fetchProg prog) q)) = _
                  rw [hIdRef, hsEx']; rfl
                refine ⟨?_, ?_⟩
                · rw [hsWb']
                  refine { pipe_valid := hv'
                           wb_arch_eq := hArchEq'
                           memWb_match := by rw [hWbRef]; exact hq.exMem_match
                           exMem_match := by rw [hExRef, hsMem']; exact hIdMatch
                           idEx_match := by rw [hIdRef, hsEx']; exact hIfPrev
                           ifId_match := ?_ }
                  intro hPend'0; rw [hIfRef, hsId']
                  have hNoFl : exTriggersFlush (stageIdState prog sWb q) idI = false := by
                    unfold pendingFlushCount at hPend'0
                    rw [hIdRef, hWbRef, hExRef] at hPend'0
                    obtain ⟨hs1'R, hs1'M, _⟩ :=
                      drainOptStage_of_optStageMatchesRom prog (stepForwardPipe (fetchProg prog) q).arch
                        (stageMemState prog sWb q) q.exMem hArchEq'.1 hArchEq'.2 hq.exMem_match
                    have hs2'Full :=
                      (drainOptStage_of_optStageMatchesRom prog
                        (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem)
                        (stageExState prog sWb q) (some (exPc, exI)) hs1'R hs1'M hIdMatch).2.2 exPc exI rfl
                    have hPendSimpl :
                        (if exTriggersFlush
                            { pc := idPc
                              regs := (drainOptStage (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem) (some (exPc, exI))).regs
                              mem := (drainOptStage (drainOptStage (stepForwardPipe (fetchProg prog) q).arch q.exMem) (some (exPc, exI))).mem } idI then 1 else 0) = 0 :=
                      hPend'0
                    rw [hs2'Full] at hPendSimpl
                    dsimp only [Option.isSome, stepArchRomIter] at hPendSimpl
                    rw [← hsIdDef] at hPendSimpl
                    have hIfPc : idPc = (stageIdState prog sWb q).pc := hIfPrev.1
                    have hS2Eq : ({ pc := idPc
                                    regs := (stageIdState prog sWb q).regs
                                    mem := (stageIdState prog sWb q).mem } : Rv32iState) =
                        stageIdState prog sWb q := by
                      cases hB : stageIdState prog sWb q with
                      | mk bPc bRegs bMem => rw [hB] at hIfPc; dsimp only at hIfPc ⊢; rw [hIfPc]
                    rw [hS2Eq] at hPendSimpl
                    cases htf2 : exTriggersFlush (stageIdState prog sWb q) idI with
                    | false => rfl
                    | true => rw [htf2, if_pos rfl] at hPendSimpl; cases hPendSimpl
                  have hNextPc : (stepArchRom prog (stageIdState prog sWb q)).pc = q.arch.pc := by
                    unfold stepArchRom; rw [← hIfPrev.2, hNoFlushPc _ idI hNoFl, ← hIfPrev.1, hSync]
                  rw [hNextPc]; exact ⟨rfl, rfl⟩
                · have hpc1 := hPendComp (stepForwardPipe (fetchProg prog) q)
                  let p'c := pendingFlushCount (stepForwardPipe (fetchProg prog) q)
                  let b' := if true && (p'c == 0) then 1 else 0
                  have hbp : p'c + b' = 1 := hpc1
                  unfold cumulativeBubbleCycles inFlightStageOccupancy
                  rw [hWbRef, hExRef, hIdRef, hIfRef, hFlRef, hStRef, hid, hif, hPend0]
                  have hTail : p'c + (1 + 1 + b') = 0 + (1 + 1) + 1 := by
                    change p'c + (2 + b') = 3
                    rw [← Nat.add_assoc p'c 2 b', Nat.add_comm p'c 2, Nat.add_assoc 2 p'c b', hbp]
                  exact cycleDecompBalance ret w e (q.stalls + 2 * q.flushes) 0 p'c 1 1 b' 1 1 hTail
  have hMain : ∀ m : Nat,
      let pm := runForwardPipeSteps (fetchProg prog) m (initForwardPipe s0)
      ∃ ret : Nat,
        ValidRetirementStageQueue prog (stepArchRomIter prog ret s0) pm ∧
        ret + cumulativeBubbleCycles pm + inFlightStageOccupancy pm = m := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, ?_, rfl⟩
      exact { pipe_valid := initForwardPipe_valid s0
              wb_arch_eq := ⟨rfl, rfl⟩
              memWb_match := trivial
              exMem_match := trivial
              idEx_match := trivial
              ifId_match := fun _ => rfl }
    | succ m0 ih =>
      obtain ⟨ret0, hq0, hCnt0⟩ := ih
      dsimp only [runForwardPipeSteps]
      let pm0 := runForwardPipeSteps (fetchProg prog) m0 (initForwardPipe s0)
      obtain ⟨hq1, hCnt1⟩ := hStepQueue ret0 pm0 hq0
      refine ⟨ret0 + (if pm0.memWb.isSome then 1 else 0), hq1, ?_⟩
      rw [hCnt1, hCnt0]
  obtain ⟨retired, hQueueN, hCountN⟩ := hMain n
  exact ⟨retired, hCountN, hOccLe4 _, (hStallPair n).1,
         hQueueN.wb_arch_eq.1, hQueueN.wb_arch_eq.2,
         hDrainFromQueue retired _ hQueueN,
         fun hx0 => (rv32i_x0_hardwired_zero_forwarding_invariance (fetchProg prog) s0 hx0 n).2.2.1⟩

end VerifiedFoundry

/-! ## Part 5: Balanced H-Tree Distributed RC Elmore Monotonicity & Tropical Max-Plus Retiming Slack -/

section BalancedHtreeCtsAndTropicalRetimingSta

universe u

/-- Physical non-negativity of a balanced H-tree level specification. -/
def htreeLevelPhysicallyValid {F : Type u} [OrderedField F]
    (sp : syncCts_HTreeLevelSpec F) : Prop :=
  (0 : F) ≤ sp.armLen ∧ (0 : F) ≤ sp.R_buf ∧ (0 : F) ≤ sp.C_buf ∧ (0 : F) ≤ sp.t_buf_intr

/-- Downstream sink-capacitance visibility gain `∂C_root / ∂C_sink` across `k` balanced H-tree levels. -/
def htreeSinkCapGain {F : Type u} [OrderedField F]
    (lvlSpec : Nat → syncCts_HTreeLevelSpec F) : Nat → F
  | 0 => 1
  | k + 1 =>
    match (lvlSpec k).hasBuf with
    | true  => 0
    | false => (2 : F) * htreeSinkCapGain lvlSpec k

/-- Exact effective Thevenin driver-to-sink path resistance `∂τ_Elmore / ∂C_sink` of a depth-`L` H-tree. -/
def htreeEffectiveSinkResistance {F : Type u} [OrderedField F]
    (r : F) (lvlSpec : Nat → syncCts_HTreeLevelSpec F) : Nat → F
  | 0 => 0
  | k + 1 =>
    let sp := lvlSpec k
    let gk := htreeSinkCapGain lvlSpec k
    let rStage :=
      match sp.hasBuf with
      | true  => sp.R_buf * ((2 : F) * gk) + (r * sp.armLen) * gk
      | false => (r * sp.armLen) * gk
    rStage + htreeEffectiveSinkResistance r lvlSpec k

private theorem balanced_htree_elmore_step {F : Type u} [OrderedField F]
    (r c : F) (lvlSpec : Nat → syncCts_HTreeLevelSpec F) (C_sink : F)
    (k : Nat) (path : Fin (k + 1) → Bool) :
    let sp := lvlSpec k
    let child := syncCts_buildBalancedHTree lvlSpec C_sink k
    let cCh := syncCts_subtreeCap c child
    let cSplit := (c * sp.armLen + cCh) + (c * sp.armLen + cCh)
    let tStage := match sp.hasBuf with | true => sp.t_buf_intr + sp.R_buf * cSplit | false => 0
    syncCts_sinkElmoreDelay r c (k + 1) (syncCts_buildBalancedHTree lvlSpec C_sink (k + 1)) path =
      (tStage + (r * sp.armLen) * ((c * sp.armLen) / 2 + cCh)) +
        syncCts_sinkElmoreDelay r c k child (fun i => path (castSuccFin i)) := by
  intro sp child cCh cSplit tStage
  change (match path (lastFin k) with
          | false => (tStage + (r * sp.armLen) * ((c * sp.armLen) / 2 + cCh)) +
                       syncCts_sinkElmoreDelay r c k child (fun i => path (castSuccFin i))
          | true  => (tStage + (r * sp.armLen) * ((c * sp.armLen) / 2 + cCh)) +
                       syncCts_sinkElmoreDelay r c k child (fun i => path (castSuccFin i))) = _
  cases path (lastFin k) <;> rfl

private theorem htreeSinkCapGain_nonneg {F : Type u} [OrderedField F]
    (lvlSpec : Nat → syncCts_HTreeLevelSpec F) :
    ∀ k : Nat, (0 : F) ≤ htreeSinkCapGain lvlSpec k
  | 0 => le_of_lt OrderedField.zero_lt_one
  | k + 1 => by
    unfold htreeSinkCapGain
    cases (lvlSpec k).hasBuf with
    | true => exact le_refl 0
    | false =>
      exact _root_.AxiomaticCircuits.mul_nonneg
        (le_of_lt _root_.AxiomaticCircuits.two_pos)
        (htreeSinkCapGain_nonneg lvlSpec k)

private theorem htreeEffectiveSinkResistance_nonneg {F : Type u} [OrderedField F]
    {r : F} (hr : (0 : F) ≤ r) (lvlSpec : Nat → syncCts_HTreeLevelSpec F) :
    ∀ (L : Nat),
      (∀ j : Nat, j < L → htreeLevelPhysicallyValid (lvlSpec j)) →
      (0 : F) ≤ htreeEffectiveSinkResistance r lvlSpec L
  | 0, _ => le_refl 0
  | k + 1, hValid => by
    have hk : htreeLevelPhysicallyValid (lvlSpec k) := hValid k (Nat.lt_succ_self k)
    have hPrev : ∀ j : Nat, j < k → htreeLevelPhysicallyValid (lvlSpec j) :=
      fun j hj => hValid j (Nat.lt_trans hj (Nat.lt_succ_self k))
    have hgk : (0 : F) ≤ htreeSinkCapGain lvlSpec k := htreeSinkCapGain_nonneg lvlSpec k
    have hWire : (0 : F) ≤ (r * (lvlSpec k).armLen) * htreeSinkCapGain lvlSpec k :=
      _root_.AxiomaticCircuits.mul_nonneg (_root_.AxiomaticCircuits.mul_nonneg hr hk.1) hgk
    have hStage :
        (0 : F) ≤
          (match (lvlSpec k).hasBuf with
           | true  => (lvlSpec k).R_buf * ((2 : F) * htreeSinkCapGain lvlSpec k) +
                        (r * (lvlSpec k).armLen) * htreeSinkCapGain lvlSpec k
           | false => (r * (lvlSpec k).armLen) * htreeSinkCapGain lvlSpec k) := by
      cases (lvlSpec k).hasBuf with
      | false => exact hWire
      | true =>
        exact add_nonneg
          (_root_.AxiomaticCircuits.mul_nonneg hk.2.1
            (_root_.AxiomaticCircuits.mul_nonneg (le_of_lt _root_.AxiomaticCircuits.two_pos) hgk))
          hWire
    exact add_nonneg hStage (htreeEffectiveSinkResistance_nonneg hr lvlSpec k hPrev)

private theorem balanced_htree_subtreeCap_affine {F : Type u} [OrderedField F]
    (c : F) (lvlSpec : Nat → syncCts_HTreeLevelSpec F) (C_sink : F) :
    ∀ k : Nat,
      syncCts_subtreeCap c (syncCts_buildBalancedHTree lvlSpec C_sink k) =
        syncCts_subtreeCap c (syncCts_buildBalancedHTree lvlSpec 0 k) +
          htreeSinkCapGain lvlSpec k * C_sink
  | 0 => by change C_sink = (0 : F) + (1 : F) * C_sink; rw [one_mul, zero_add]
  | k + 1 => by
    let sp := lvlSpec k
    let chS := syncCts_buildBalancedHTree lvlSpec C_sink k
    let ch0 := syncCts_buildBalancedHTree lvlSpec 0 k
    change (match sp.hasBuf with
            | true  => sp.C_buf
            | false => (c * sp.armLen + syncCts_subtreeCap c chS) +
                         (c * sp.armLen + syncCts_subtreeCap c chS)) =
           (match sp.hasBuf with
            | true  => sp.C_buf
            | false => (c * sp.armLen + syncCts_subtreeCap c ch0) +
                         (c * sp.armLen + syncCts_subtreeCap c ch0)) +
           (match sp.hasBuf with
            | true  => 0
            | false => (2 : F) * htreeSinkCapGain lvlSpec k) * C_sink
    cases sp.hasBuf with
    | true => rw [zero_mul, add_zero]
    | false =>
      have ih : syncCts_subtreeCap c chS =
          syncCts_subtreeCap c ch0 + htreeSinkCapGain lvlSpec k * C_sink :=
        balanced_htree_subtreeCap_affine c lvlSpec C_sink k
      rw [ih]
      let armC := c * sp.armLen
      let c0 := syncCts_subtreeCap c ch0
      let gk := htreeSinkCapGain lvlSpec k
      rw [← add_assoc armC c0 (gk * C_sink),
          add_add_add_comm (armC + c0) (gk * C_sink) (armC + c0) (gk * C_sink),
          ← add_mul gk gk C_sink,
          ← _root_.AxiomaticCircuits.shared_485_p06_two_mul gk]

private theorem balanced_htree_elmore_delay_affine {F : Type u} [OrderedField F]
    (r c : F) (lvlSpec : Nat → syncCts_HTreeLevelSpec F) (C_sink : F) :
    ∀ (L : Nat) (path : Fin L → Bool),
      syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink L) path =
        syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec 0 L) path +
          htreeEffectiveSinkResistance r lvlSpec L * C_sink
  | 0, _ => by change (0 : F) = (0 : F) + (0 : F) * C_sink; rw [zero_mul, add_zero]
  | k + 1, path => by
    let sp := lvlSpec k
    let childS := syncCts_buildBalancedHTree lvlSpec C_sink k
    let child0 := syncCts_buildBalancedHTree lvlSpec 0 k
    let subPath : Fin k → Bool := fun i => path (castSuccFin i)
    let c0 := syncCts_subtreeCap c child0
    let gk := htreeSinkCapGain lvlSpec k
    let rStage :=
      match sp.hasBuf with
      | true  => sp.R_buf * ((2 : F) * gk) + (r * sp.armLen) * gk
      | false => (r * sp.armLen) * gk
    have hCap : syncCts_subtreeCap c childS = c0 + gk * C_sink :=
      balanced_htree_subtreeCap_affine c lvlSpec C_sink k
    have hSplit :
        (c * sp.armLen + syncCts_subtreeCap c childS) + (c * sp.armLen + syncCts_subtreeCap c childS) =
          ((c * sp.armLen + c0) + (c * sp.armLen + c0)) + ((2 : F) * gk) * C_sink := by
      rw [hCap, ← add_assoc (c * sp.armLen) c0 (gk * C_sink),
          add_add_add_comm (c * sp.armLen + c0) (gk * C_sink) (c * sp.armLen + c0) (gk * C_sink),
          ← add_mul gk gk C_sink, ← _root_.AxiomaticCircuits.shared_485_p06_two_mul gk]
    have hWire :
        (r * sp.armLen) * ((c * sp.armLen) / 2 + syncCts_subtreeCap c childS) =
          (r * sp.armLen) * ((c * sp.armLen) / 2 + c0) + ((r * sp.armLen) * gk) * C_sink := by
      rw [hCap, ← add_assoc ((c * sp.armLen) / 2) c0 (gk * C_sink),
          mul_add (r * sp.armLen) ((c * sp.armLen) / 2 + c0) (gk * C_sink),
          ← mul_assoc (r * sp.armLen) gk C_sink]
    have hStage :
        (match sp.hasBuf with
         | true  => sp.t_buf_intr + sp.R_buf * ((c * sp.armLen + syncCts_subtreeCap c childS) +
                      (c * sp.armLen + syncCts_subtreeCap c childS))
         | false => (0 : F)) +
          (r * sp.armLen) * ((c * sp.armLen) / 2 + syncCts_subtreeCap c childS) =
        ((match sp.hasBuf with
          | true  => sp.t_buf_intr + sp.R_buf * ((c * sp.armLen + c0) + (c * sp.armLen + c0))
          | false => (0 : F)) +
          (r * sp.armLen) * ((c * sp.armLen) / 2 + c0)) +
        (rStage * C_sink) := by
      unfold rStage; rw [hSplit, hWire]
      cases sp.hasBuf with
      | false => rw [zero_add, zero_add]
      | true =>
        let cSp0 := (c * sp.armLen + c0) + (c * sp.armLen + c0)
        let w0 := (r * sp.armLen) * ((c * sp.armLen) / 2 + c0)
        rw [mul_add sp.R_buf cSp0 (((2 : F) * gk) * C_sink),
            ← mul_assoc sp.R_buf ((2 : F) * gk) C_sink,
            ← add_assoc sp.t_buf_intr (sp.R_buf * cSp0) ((sp.R_buf * ((2 : F) * gk)) * C_sink),
            add_add_add_comm (sp.t_buf_intr + sp.R_buf * cSp0) ((sp.R_buf * ((2 : F) * gk)) * C_sink)
              w0 (((r * sp.armLen) * gk) * C_sink),
            ← add_mul (sp.R_buf * ((2 : F) * gk)) ((r * sp.armLen) * gk) C_sink]
    have hIh := balanced_htree_elmore_delay_affine r c lvlSpec C_sink k subPath
    have hReff : htreeEffectiveSinkResistance r lvlSpec (k + 1) =
        rStage + htreeEffectiveSinkResistance r lvlSpec k := rfl
    rw [balanced_htree_elmore_step r c lvlSpec C_sink k path,
        balanced_htree_elmore_step r c lvlSpec 0 k path,
        hStage, hIh, hReff,
        add_add_add_comm _ (rStage * C_sink) (syncCts_sinkElmoreDelay r c k child0 subPath)
          (htreeEffectiveSinkResistance r lvlSpec k * C_sink),
        ← add_mul rStage (htreeEffectiveSinkResistance r lvlSpec k) C_sink]

private theorem balanced_htree_subtreeCap_nonneg_and_mono {F : Type u} [OrderedField F]
    {c1 c2 C_sink1 C_sink2 : F} (lvlSpec : Nat → syncCts_HTreeLevelSpec F)
    (hc0 : (0 : F) ≤ c1) (hc : c1 ≤ c2)
    (hCs0 : (0 : F) ≤ C_sink1) (hCs : C_sink1 ≤ C_sink2) :
    ∀ (k : Nat),
      (∀ j : Nat, j < k → htreeLevelPhysicallyValid (lvlSpec j)) →
      (0 : F) ≤ syncCts_subtreeCap c1 (syncCts_buildBalancedHTree lvlSpec C_sink1 k) ∧
      syncCts_subtreeCap c1 (syncCts_buildBalancedHTree lvlSpec C_sink1 k) ≤
        syncCts_subtreeCap c2 (syncCts_buildBalancedHTree lvlSpec C_sink2 k)
  | 0, _ => ⟨hCs0, hCs⟩
  | k + 1, hValid => by
    let sp := lvlSpec k
    let ch1 := syncCts_buildBalancedHTree lvlSpec C_sink1 k
    let ch2 := syncCts_buildBalancedHTree lvlSpec C_sink2 k
    have hk : htreeLevelPhysicallyValid sp := hValid k (Nat.lt_succ_self k)
    have hPrev : ∀ j : Nat, j < k → htreeLevelPhysicallyValid (lvlSpec j) :=
      fun j hj => hValid j (Nat.lt_trans hj (Nat.lt_succ_self k))
    have ih := balanced_htree_subtreeCap_nonneg_and_mono lvlSpec hc0 hc hCs0 hCs k hPrev
    change (0 : F) ≤ (match sp.hasBuf with
                      | true  => sp.C_buf
                      | false => (c1 * sp.armLen + syncCts_subtreeCap c1 ch1) +
                                   (c1 * sp.armLen + syncCts_subtreeCap c1 ch1)) ∧
           (match sp.hasBuf with
            | true  => sp.C_buf
            | false => (c1 * sp.armLen + syncCts_subtreeCap c1 ch1) +
                         (c1 * sp.armLen + syncCts_subtreeCap c1 ch1)) ≤
           (match sp.hasBuf with
            | true  => sp.C_buf
            | false => (c2 * sp.armLen + syncCts_subtreeCap c2 ch2) +
                         (c2 * sp.armLen + syncCts_subtreeCap c2 ch2))
    cases sp.hasBuf with
    | true => exact ⟨hk.2.2.1, le_refl sp.C_buf⟩
    | false =>
      have hArm0 : (0 : F) ≤ c1 * sp.armLen := _root_.AxiomaticCircuits.mul_nonneg hc0 hk.1
      have hArmLe : c1 * sp.armLen ≤ c2 * sp.armLen :=
        _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_right hk.1 hc
      have hHalf0 : (0 : F) ≤ c1 * sp.armLen + syncCts_subtreeCap c1 ch1 := add_nonneg hArm0 ih.1
      have hHalfLe :
          c1 * sp.armLen + syncCts_subtreeCap c1 ch1 ≤
          c2 * sp.armLen + syncCts_subtreeCap c2 ch2 :=
        _root_.AxiomaticCircuits.hyst_add_le_add hArmLe ih.2
      exact ⟨add_nonneg hHalf0 hHalf0, _root_.AxiomaticCircuits.hyst_add_le_add hHalfLe hHalfLe⟩

private theorem balanced_htree_elmore_nonneg_and_mono_same_path {F : Type u} [OrderedField F]
    {r1 r2 c1 c2 C_sink1 C_sink2 : F} (lvlSpec : Nat → syncCts_HTreeLevelSpec F)
    (hr0 : (0 : F) ≤ r1) (hr : r1 ≤ r2)
    (hc0 : (0 : F) ≤ c1) (hc : c1 ≤ c2)
    (hCs0 : (0 : F) ≤ C_sink1) (hCs : C_sink1 ≤ C_sink2) :
    ∀ (L : Nat) (path : Fin L → Bool),
      (∀ j : Nat, j < L → htreeLevelPhysicallyValid (lvlSpec j)) →
      (0 : F) ≤ syncCts_sinkElmoreDelay r1 c1 L (syncCts_buildBalancedHTree lvlSpec C_sink1 L) path ∧
      syncCts_sinkElmoreDelay r1 c1 L (syncCts_buildBalancedHTree lvlSpec C_sink1 L) path ≤
        syncCts_sinkElmoreDelay r2 c2 L (syncCts_buildBalancedHTree lvlSpec C_sink2 L) path
  | 0, _, _ => ⟨le_refl 0, le_refl 0⟩
  | k + 1, path, hValid => by
    let sp := lvlSpec k
    have hk : htreeLevelPhysicallyValid sp := hValid k (Nat.lt_succ_self k)
    have hPrev : ∀ j : Nat, j < k → htreeLevelPhysicallyValid (lvlSpec j) :=
      fun j hj => hValid j (Nat.lt_trans hj (Nat.lt_succ_self k))
    let subPath : Fin k → Bool := fun i => path (castSuccFin i)
    have ih := balanced_htree_elmore_nonneg_and_mono_same_path lvlSpec hr0 hr hc0 hc hCs0 hCs k subPath hPrev
    have hCap := balanced_htree_subtreeCap_nonneg_and_mono lvlSpec hc0 hc hCs0 hCs k hPrev
    let ch1 := syncCts_buildBalancedHTree lvlSpec C_sink1 k
    let ch2 := syncCts_buildBalancedHTree lvlSpec C_sink2 k
    have hArmC0 : (0 : F) ≤ c1 * sp.armLen := _root_.AxiomaticCircuits.mul_nonneg hc0 hk.1
    have hArmCLe : c1 * sp.armLen ≤ c2 * sp.armLen :=
      _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_right hk.1 hc
    have hArmR0 : (0 : F) ≤ r1 * sp.armLen := _root_.AxiomaticCircuits.mul_nonneg hr0 hk.1
    have hArmRLe : r1 * sp.armLen ≤ r2 * sp.armLen :=
      _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_right hk.1 hr
    have hHalfC0 : (0 : F) ≤ (c1 * sp.armLen) / 2 :=
      _root_.AxiomaticCircuits.shared_715_p05_div_nonneg hArmC0 _root_.AxiomaticCircuits.two_pos
    have hHalfCLe : (c1 * sp.armLen) / 2 ≤ (c2 * sp.armLen) / 2 := by
      rw [div_eq_mul_inv (c1 * sp.armLen) 2, div_eq_mul_inv (c2 * sp.armLen) 2]
      exact _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_right
        (le_of_lt (_root_.AxiomaticCircuits.inv_pos _root_.AxiomaticCircuits.two_pos)) hArmCLe
    have hLoad0 : (0 : F) ≤ (c1 * sp.armLen) / 2 + syncCts_subtreeCap c1 ch1 :=
      add_nonneg hHalfC0 hCap.1
    have hLoadLe :
        (c1 * sp.armLen) / 2 + syncCts_subtreeCap c1 ch1 ≤
        (c2 * sp.armLen) / 2 + syncCts_subtreeCap c2 ch2 :=
      _root_.AxiomaticCircuits.hyst_add_le_add hHalfCLe hCap.2
    have hWire0 : (0 : F) ≤ (r1 * sp.armLen) * ((c1 * sp.armLen) / 2 + syncCts_subtreeCap c1 ch1) :=
      _root_.AxiomaticCircuits.mul_nonneg hArmR0 hLoad0
    have hWireLe :
        (r1 * sp.armLen) * ((c1 * sp.armLen) / 2 + syncCts_subtreeCap c1 ch1) ≤
        (r2 * sp.armLen) * ((c2 * sp.armLen) / 2 + syncCts_subtreeCap c2 ch2) :=
      _root_.AxiomaticCircuits.hyst_le_trans
        (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_right hLoad0 hArmRLe)
        (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left
          (_root_.AxiomaticCircuits.hyst_le_trans hArmR0 hArmRLe) hLoadLe)
    let split1 := (c1 * sp.armLen + syncCts_subtreeCap c1 ch1) + (c1 * sp.armLen + syncCts_subtreeCap c1 ch1)
    let split2 := (c2 * sp.armLen + syncCts_subtreeCap c2 ch2) + (c2 * sp.armLen + syncCts_subtreeCap c2 ch2)
    have hSplit0 : (0 : F) ≤ split1 :=
      add_nonneg (add_nonneg hArmC0 hCap.1) (add_nonneg hArmC0 hCap.1)
    have hSplitLe : split1 ≤ split2 :=
      _root_.AxiomaticCircuits.hyst_add_le_add
        (_root_.AxiomaticCircuits.hyst_add_le_add hArmCLe hCap.2)
        (_root_.AxiomaticCircuits.hyst_add_le_add hArmCLe hCap.2)
    have hStage0 :
        (0 : F) ≤ (match sp.hasBuf with | true => sp.t_buf_intr + sp.R_buf * split1 | false => 0) := by
      cases sp.hasBuf with
      | false => exact le_refl 0
      | true => exact add_nonneg hk.2.2.2 (_root_.AxiomaticCircuits.mul_nonneg hk.2.1 hSplit0)
    have hStageLe :
        (match sp.hasBuf with | true => sp.t_buf_intr + sp.R_buf * split1 | false => (0 : F)) ≤
        (match sp.hasBuf with | true => sp.t_buf_intr + sp.R_buf * split2 | false => (0 : F)) := by
      cases sp.hasBuf with
      | false => exact le_refl 0
      | true =>
        exact _root_.AxiomaticCircuits.hyst_add_le_add (le_refl sp.t_buf_intr)
          (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left hk.2.1 hSplitLe)
    rw [balanced_htree_elmore_step r1 c1 lvlSpec C_sink1 k path,
        balanced_htree_elmore_step r2 c2 lvlSpec C_sink2 k path]
    exact ⟨add_nonneg (add_nonneg hStage0 hWire0) ih.1,
           _root_.AxiomaticCircuits.hyst_add_le_add
             (_root_.AxiomaticCircuits.hyst_add_le_add hStageLe hWireLe) ih.2⟩

/-- Balanced H-tree distributed RC Elmore delay monotonicity and exact affine sink-load linearity. -/
theorem balanced_htree_elmore_delay_monotone {F : Type u} [OrderedField F]
    (lvlSpec : Nat → syncCts_HTreeLevelSpec F) (L : Nat) :
    (∀ (r c C_sink : F) (path : Fin L → Bool),
      syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink L) path =
        syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec 0 L) path +
          htreeEffectiveSinkResistance r lvlSpec L * C_sink) ∧
    (∀ (r c C_sink1 C_sink2 : F) (path1 path2 : Fin L → Bool),
      syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink2 L) path2 -
        syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink1 L) path1 =
      htreeEffectiveSinkResistance r lvlSpec L * (C_sink2 - C_sink1)) ∧
    ((∀ j : Nat, j < L → htreeLevelPhysicallyValid (lvlSpec j)) →
      ∀ {r1 r2 c1 c2 C_sink1 C_sink2 : F},
        (0 : F) ≤ r1 → r1 ≤ r2 →
        (0 : F) ≤ c1 → c1 ≤ c2 →
        (0 : F) ≤ C_sink1 → C_sink1 ≤ C_sink2 →
        ∀ (path1 path2 : Fin L → Bool),
          (0 : F) ≤ htreeEffectiveSinkResistance r1 lvlSpec L ∧
          (0 : F) ≤ syncCts_sinkElmoreDelay r1 c1 L (syncCts_buildBalancedHTree lvlSpec C_sink1 L) path1 ∧
          syncCts_sinkElmoreDelay r1 c1 L (syncCts_buildBalancedHTree lvlSpec C_sink1 L) path1 ≤
            syncCts_sinkElmoreDelay r2 c2 L (syncCts_buildBalancedHTree lvlSpec C_sink2 L) path2) := by
  refine ⟨fun r c C_sink path => balanced_htree_elmore_delay_affine r c lvlSpec C_sink L path, ?_, ?_⟩
  · intro r c C_sink1 C_sink2 path1 path2
    have hSkew :
        syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec 0 L) path2 =
          syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec 0 L) path1 :=
      (sync_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew.2.1
        r c lvlSpec 0 L path2 path1).1
    rw [balanced_htree_elmore_delay_affine r c lvlSpec C_sink2 L path2,
        balanced_htree_elmore_delay_affine r c lvlSpec C_sink1 L path1, hSkew]
    let d0 := syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec 0 L) path1
    let rEff := htreeEffectiveSinkResistance r lvlSpec L
    calc (d0 + rEff * C_sink2) - (d0 + rEff * C_sink1)
      _ = (d0 - d0) + (rEff * C_sink2 - rEff * C_sink1) :=
        (sub_add_sub_comm d0 d0 (rEff * C_sink2) (rEff * C_sink1)).symm
      _ = rEff * (C_sink2 - C_sink1) := by
        rw [sub_self d0, zero_add, ← mul_sub rEff C_sink2 C_sink1]
  · intro hValid r1 r2 c1 c2 C_sink1 C_sink2 hr0 hr hc0 hc hCs0 hCs path1 path2
    have hMono :=
      balanced_htree_elmore_nonneg_and_mono_same_path lvlSpec hr0 hr hc0 hc hCs0 hCs L path1 hValid
    have hEq2 :
        syncCts_sinkElmoreDelay r2 c2 L (syncCts_buildBalancedHTree lvlSpec C_sink2 L) path1 =
          syncCts_sinkElmoreDelay r2 c2 L (syncCts_buildBalancedHTree lvlSpec C_sink2 L) path2 :=
      (sync_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew.2.1
        r2 c2 lvlSpec C_sink2 L path1 path2).1
    rw [hEq2] at hMono
    exact ⟨htreeEffectiveSinkResistance_nonneg hr0 lvlSpec L hValid, hMono.1, hMono.2⟩

/-- Pure structural `max` on `Nat` (`0` axioms, dual to `FieldLean.Core.uNatMin`). -/
def staNatMax : Nat → Nat → Nat
  | 0, b         => b
  | a + 1, 0     => a + 1
  | a + 1, b + 1 => staNatMax a b + 1

private theorem staNatMax_idem : ∀ a : Nat, staNatMax a a = a
  | 0     => rfl
  | a + 1 => congrArg Nat.succ (staNatMax_idem a)

private theorem staNatMax_comm : ∀ a b : Nat, staNatMax a b = staNatMax b a
  | 0, 0         => rfl
  | 0, _ + 1     => rfl
  | _ + 1, 0     => rfl
  | a + 1, b + 1 => congrArg Nat.succ (staNatMax_comm a b)

private theorem staNatMax_assoc : ∀ a b c : Nat,
    staNatMax (staNatMax a b) c = staNatMax a (staNatMax b c)
  | 0, _, _             => rfl
  | _ + 1, 0, 0         => rfl
  | _ + 1, 0, _ + 1     => rfl
  | _ + 1, _ + 1, 0     => rfl
  | a + 1, b + 1, c + 1 => congrArg Nat.succ (staNatMax_assoc a b c)

private theorem staNat_add_max_left : ∀ c a b : Nat,
    c + staNatMax a b = staNatMax (c + a) (c + b)
  | 0, a, b => by
    rw [_root_.FieldLean.Core.uNat_zero_add (staNatMax a b),
        _root_.FieldLean.Core.uNat_zero_add a,
        _root_.FieldLean.Core.uNat_zero_add b]
  | c + 1, a, b => by
    rw [_root_.FieldLean.Core.uNat_succ_add c (staNatMax a b),
        _root_.FieldLean.Core.uNat_succ_add c a,
        _root_.FieldLean.Core.uNat_succ_add c b]
    exact congrArg Nat.succ (staNat_add_max_left c a b)

/-- `(Nat, +, staNatMax)` as a `FieldLean.Core.UTropValueMonoid`. -/
def staNatMaxTropValueMonoid :
    FieldLean.Core.UTropValueMonoid (FieldLean.Core.DiscreteSetoid Nat) where
  toUSetoidCommMonoid := FieldLean.Core.uNatSemiring.toUSetoidCommMonoid
  minOp        := staNatMax
  min_congr    := fun ha hb => by rw [ha, hb]
  min_idem     := staNatMax_idem
  min_comm     := staNatMax_comm
  min_assoc    := staNatMax_assoc
  add_min_left := staNat_add_max_left

/-- Constructive Tropical Max-Plus STA Idempotent Semiring over `FieldLean.Core.UTrop Nat`. -/
def staTropMaxPlusSemiring :
    FieldLean.Core.UIdempSemiring
      (FieldLean.Core.UTropSetoid (FieldLean.Core.DiscreteSetoid Nat)) :=
  FieldLean.Core.UTropicalIdempSemiring staNatMaxTropValueMonoid

/-- Parallel reconvergent fan-in worst-case arrival join `x ⊕_max y` on `FieldLean.Core.UTrop Nat`. -/
def staTropMaxJoin :
    FieldLean.Core.UTrop Nat → FieldLean.Core.UTrop Nat → FieldLean.Core.UTrop Nat :=
  FieldLean.Core.uTropAdd staNatMaxTropValueMonoid

/-- Serial combinational stage delay composition `x ⊙ y` on `FieldLean.Core.UTrop Nat`. -/
def staTropDelaySeq :
    FieldLean.Core.UTrop Nat → FieldLean.Core.UTrop Nat → FieldLean.Core.UTrop Nat :=
  FieldLean.Core.uTropMul staNatMaxTropValueMonoid

/-- Canonical tropical max-plus arrival dioid order `x ≤_trop y` (`x ⊕_max y = y`) on `UTrop Nat`. -/
def staTropArrivalLe (x y : FieldLean.Core.UTrop Nat) : Prop :=
  staTropMaxJoin x y = y

private theorem utrop_nat_eq_of_equiv {x y : FieldLean.Core.UTrop Nat}
    (h : (FieldLean.Core.UTropSetoid (FieldLean.Core.DiscreteSetoid Nat)).equiv x y) : x = y :=
  match x, y with
  | .inf, .inf     => rfl
  | .fin _, .fin _ => congrArg FieldLean.Core.UTrop.fin h
  | .inf, .fin _   => nomatch h
  | .fin _, .inf   => nomatch h

private theorem staTropMaxJoin_assoc (a b c : FieldLean.Core.UTrop Nat) :
    staTropMaxJoin (staTropMaxJoin a b) c = staTropMaxJoin a (staTropMaxJoin b c) :=
  utrop_nat_eq_of_equiv (staTropMaxPlusSemiring.add_assoc a b c)

private theorem staTropDelaySeq_assoc (a b c : FieldLean.Core.UTrop Nat) :
    staTropDelaySeq (staTropDelaySeq a b) c = staTropDelaySeq a (staTropDelaySeq b c) :=
  utrop_nat_eq_of_equiv (staTropMaxPlusSemiring.mul_assoc a b c)

private theorem staTropDelaySeq_right_distrib (a b c : FieldLean.Core.UTrop Nat) :
    staTropDelaySeq (staTropMaxJoin a b) c =
      staTropMaxJoin (staTropDelaySeq a c) (staTropDelaySeq b c) :=
  utrop_nat_eq_of_equiv (staTropMaxPlusSemiring.right_distrib a b c)

private theorem utrop_dioid_parallel_serial_subadditive
    (M : FieldLean.Core.UTropValueMonoid (FieldLean.Core.DiscreteSetoid Nat))
    (x1 x2 y1 y2 : FieldLean.Core.UTrop Nat) :
    FieldLean.Core.uTropAdd M
      (FieldLean.Core.uTropAdd M (FieldLean.Core.uTropMul M x1 x2) (FieldLean.Core.uTropMul M y1 y2))
      (FieldLean.Core.uTropMul M (FieldLean.Core.uTropAdd M x1 y1) (FieldLean.Core.uTropAdd M x2 y2)) =
    FieldLean.Core.uTropMul M (FieldLean.Core.uTropAdd M x1 y1) (FieldLean.Core.uTropAdd M x2 y2) := by
  let D := FieldLean.Core.UTropicalIdempSemiring M
  have hAddAssoc : ∀ a b c : FieldLean.Core.UTrop Nat,
      FieldLean.Core.uTropAdd M (FieldLean.Core.uTropAdd M a b) c =
        FieldLean.Core.uTropAdd M a (FieldLean.Core.uTropAdd M b c) :=
    fun a b c => utrop_nat_eq_of_equiv (D.add_assoc a b c)
  have hAddComm : ∀ a b : FieldLean.Core.UTrop Nat,
      FieldLean.Core.uTropAdd M a b = FieldLean.Core.uTropAdd M b a :=
    fun a b => utrop_nat_eq_of_equiv (D.add_comm a b)
  have hAddIdem : ∀ a : FieldLean.Core.UTrop Nat,
      FieldLean.Core.uTropAdd M a a = a :=
    fun a => utrop_nat_eq_of_equiv (D.add_idem a)
  have hLeftDist : ∀ a b c : FieldLean.Core.UTrop Nat,
      FieldLean.Core.uTropMul M a (FieldLean.Core.uTropAdd M b c) =
        FieldLean.Core.uTropAdd M (FieldLean.Core.uTropMul M a b) (FieldLean.Core.uTropMul M a c) :=
    fun a b c => utrop_nat_eq_of_equiv (D.left_distrib a b c)
  have hRightDist : ∀ a b c : FieldLean.Core.UTrop Nat,
      FieldLean.Core.uTropMul M (FieldLean.Core.uTropAdd M a b) c =
        FieldLean.Core.uTropAdd M (FieldLean.Core.uTropMul M a c) (FieldLean.Core.uTropMul M b c) :=
    fun a b c => utrop_nat_eq_of_equiv (D.right_distrib a b c)
  have hLeTrans : ∀ {a b c : FieldLean.Core.UTrop Nat},
      FieldLean.Core.uTropAdd M a b = b →
      FieldLean.Core.uTropAdd M b c = c →
      FieldLean.Core.uTropAdd M a c = c := by
    intro a b c hab hbc; rw [← hbc, ← hAddAssoc a b c, hab]
  have hLeJoinL : ∀ a b : FieldLean.Core.UTrop Nat,
      FieldLean.Core.uTropAdd M a (FieldLean.Core.uTropAdd M a b) =
        FieldLean.Core.uTropAdd M a b := by
    intro a b; rw [← hAddAssoc a a b, hAddIdem a]
  have hLeJoinR : ∀ a b : FieldLean.Core.UTrop Nat,
      FieldLean.Core.uTropAdd M b (FieldLean.Core.uTropAdd M a b) =
        FieldLean.Core.uTropAdd M a b := by
    intro a b; rw [hAddComm a b]; exact hLeJoinL b a
  have hMulMono : ∀ {a1 a2 b1 b2 : FieldLean.Core.UTrop Nat},
      FieldLean.Core.uTropAdd M a1 a2 = a2 →
      FieldLean.Core.uTropAdd M b1 b2 = b2 →
      FieldLean.Core.uTropAdd M (FieldLean.Core.uTropMul M a1 b1) (FieldLean.Core.uTropMul M a2 b2) =
        FieldLean.Core.uTropMul M a2 b2 := by
    intro a1 a2 b1 b2 ha hb
    have h1 :
        FieldLean.Core.uTropAdd M (FieldLean.Core.uTropMul M a1 b1) (FieldLean.Core.uTropMul M a2 b1) =
          FieldLean.Core.uTropMul M a2 b1 := by rw [← hRightDist a1 a2 b1, ha]
    have h2 :
        FieldLean.Core.uTropAdd M (FieldLean.Core.uTropMul M a2 b1) (FieldLean.Core.uTropMul M a2 b2) =
          FieldLean.Core.uTropMul M a2 b2 := by rw [← hLeftDist a2 b1 b2, hb]
    exact hLeTrans h1 h2
  have hLeftBound := hMulMono (hLeJoinL x1 y1) (hLeJoinL x2 y2)
  have hRightBound := hMulMono (hLeJoinR x1 y1) (hLeJoinR x2 y2)
  rw [hAddAssoc, hRightBound]
  exact hLeftBound

/-- Concatenation of two non-empty directed walks in `syncDag_CombNetGraph V E`. -/
def combWalkAppend {V E : Nat} {G : syncDag_CombNetGraph V E} {u w v : Fin V} :
    syncDag_CombWalk G u w → syncDag_CombWalk G w v → syncDag_CombWalk G u v
  | .single e, q => .step e q
  | .step e rest, q => .step e (combWalkAppend rest q)

/-- Cumulative discrete flip-flop register count along a directed walk `syncDag_CombWalk G u v`. -/
def walkRegisterCount {V E : Nat} {G : syncDag_CombNetGraph V E} (w : Fin E → Nat) :
    {u v : Fin V} → syncDag_CombWalk G u v → Nat
  | _, _, .single e => w e
  | _, _, .step e rest => w e + walkRegisterCount w rest

/-- Cumulative discrete combinational propagation delay along a directed walk `syncDag_CombWalk G u v`. -/
def walkCombDelay {V E : Nat} {G : syncDag_CombNetGraph V E} (d : Fin E → Nat) :
    {u v : Fin V} → syncDag_CombWalk G u v → Nat
  | _, _, .single e => d e
  | _, _, .step e rest => d e + walkCombDelay d rest

/-- Tropical max-plus path delay accumulated in `FieldLean.Core.UTrop Nat` along a directed walk. -/
def walkTropDelay {V E : Nat} {G : syncDag_CombNetGraph V E}
    (arcDelay : Fin E → FieldLean.Core.UTrop Nat) :
    {u v : Fin V} → syncDag_CombWalk G u v → FieldLean.Core.UTrop Nat
  | _, _, .single e => arcDelay e
  | _, _, .step e rest => staTropDelaySeq (arcDelay e) (walkTropDelay arcDelay rest)

/-- Signed-integer Leiserson–Saxe register retiming relation on `G : syncDag_CombNetGraph V E`. -/
def validIntegerRetimingShift {V E : Nat} (G : syncDag_CombNetGraph V E)
    (wOrig wRetimed : Fin E → Nat)
    (r : Fin V → FieldLean.Core.UGrothPair Nat) : Prop :=
  ∀ e : Fin E,
    (wRetimed e + (r (G.src e)).pos) + (r (G.dst e)).neg =
      (wOrig e + (r (G.dst e)).pos) + (r (G.src e)).neg

private theorem retiming_walk_register_telescope {V E : Nat}
    {G : syncDag_CombNetGraph V E} {wOrig wRetimed : Fin E → Nat}
    {r : Fin V → FieldLean.Core.UGrothPair Nat}
    (hShift : validIntegerRetimingShift G wOrig wRetimed r) :
    ∀ {u v : Fin V} (p : syncDag_CombWalk G u v),
      (walkRegisterCount wRetimed p + (r u).pos) + (r v).neg =
        (walkRegisterCount wOrig p + (r v).pos) + (r u).neg
  | _, _, .single e => hShift e
  | _, vEnd, .step e rest => by
    have addRightCancel : ∀ {a b : Nat} (c : Nat), a + c = b + c → a = b := by
      intro _ _ c; induction c with
      | zero => intro h; exact h
      | succ _ ih => intro h; exact ih (Nat.succ.inj h)
    have he := hShift e
    have ih := retiming_walk_register_telescope hShift rest
    let CS : FieldLean.Core.UCommSemiring (FieldLean.Core.DiscreteSetoid Nat) :=
      { toUSetoidSemiring := FieldLean.Core.uNatSemiring
        mul_comm := FieldLean.Core.uNatCancellativeSemiring.mul_comm }
    let we' := wRetimed e
    let wr' := walkRegisterCount wRetimed rest
    let we := wOrig e
    let wr := walkRegisterCount wOrig rest
    let ruP := (r (G.src e)).pos
    let ruN := (r (G.src e)).neg
    let rmP := (r (G.dst e)).pos
    let rmN := (r (G.dst e)).neg
    let rvP := (r vEnd).pos
    let rvN := (r vEnd).neg
    have hL :
        (((we' + wr') + ruP) + rvN) + (rmP + rmN) =
          ((we' + ruP) + rmN) + ((wr' + rmP) + rvN) :=
      FieldLean.Core.uCommSemiringNorm_decide CS
        (FieldLean.Core.uListEnv 0 [we', wr', ruP, rvN, rmP, rmN])
        (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.add (.var 4) (.var 5)))
        (.add (.add (.add (.var 0) (.var 2)) (.var 5)) (.add (.add (.var 1) (.var 4)) (.var 3)))
        (rfl : FieldLean.Core.uNormSemiring _ = FieldLean.Core.uNormSemiring _)
    have hR :
        ((we + rmP) + ruN) + ((wr + rvP) + rmN) =
          (((we + wr) + rvP) + ruN) + (rmP + rmN) :=
      FieldLean.Core.uCommSemiringNorm_decide CS
        (FieldLean.Core.uListEnv 0 [we, wr, ruN, rvP, rmP, rmN])
        (.add (.add (.add (.var 0) (.var 4)) (.var 2)) (.add (.add (.var 1) (.var 3)) (.var 5)))
        (.add (.add (.add (.add (.var 0) (.var 1)) (.var 3)) (.var 2)) (.add (.var 4) (.var 5)))
        (rfl : FieldLean.Core.uNormSemiring _ = FieldLean.Core.uNormSemiring _)
    apply addRightCancel (rmP + rmN)
    change (((we' + wr') + ruP) + rvN) + (rmP + rmN) =
           (((we + wr) + rvP) + ruN) + (rmP + rmN)
    rw [hL, he, ih, hR]

private theorem walkTropDelay_fin_lift {V E : Nat} {G : syncDag_CombNetGraph V E}
    (w : Fin E → Nat) :
    ∀ {u v : Fin V} (p : syncDag_CombWalk G u v),
      walkTropDelay (fun e => FieldLean.Core.UTrop.fin (w e)) p =
        FieldLean.Core.UTrop.fin (walkRegisterCount w p)
  | _, _, .single _ => rfl
  | _, _, .step e rest => by
    change staTropDelaySeq (.fin (w e)) (walkTropDelay (fun i => .fin (w i)) rest) =
           FieldLean.Core.UTrop.fin (w e + walkRegisterCount w rest)
    rw [walkTropDelay_fin_lift w rest]; rfl

private theorem walkTropDelay_append {V E : Nat} {G : syncDag_CombNetGraph V E}
    (arcDelay : Fin E → FieldLean.Core.UTrop Nat) :
    ∀ {u w v : Fin V} (p1 : syncDag_CombWalk G u w) (p2 : syncDag_CombWalk G w v),
      walkTropDelay arcDelay (combWalkAppend p1 p2) =
        staTropDelaySeq (walkTropDelay arcDelay p1) (walkTropDelay arcDelay p2)
  | _, _, _, .single _, _ => rfl
  | _, _, _, .step e rest, p2 => by
    change staTropDelaySeq (arcDelay e) (walkTropDelay arcDelay (combWalkAppend rest p2)) =
           staTropDelaySeq (staTropDelaySeq (arcDelay e) (walkTropDelay arcDelay rest))
             (walkTropDelay arcDelay p2)
    rw [walkTropDelay_append arcDelay rest p2]
    exact (staTropDelaySeq_assoc (arcDelay e)
      (walkTropDelay arcDelay rest) (walkTropDelay arcDelay p2)).symm

private theorem walkTropDelay_arrival_envelope {V E : Nat} {G : syncDag_CombNetGraph V E}
    (arcDelay : Fin E → FieldLean.Core.UTrop Nat)
    (arrival : Fin V → FieldLean.Core.UTrop Nat)
    (hEdge : ∀ e : Fin E,
      staTropArrivalLe (staTropDelaySeq (arrival (G.src e)) (arcDelay e)) (arrival (G.dst e))) :
    ∀ {u v : Fin V} (p : syncDag_CombWalk G u v),
      staTropArrivalLe (staTropDelaySeq (arrival u) (walkTropDelay arcDelay p)) (arrival v)
  | _, _, .single e => hEdge e
  | _, vEnd, .step e rest => by
    change staTropArrivalLe
      (staTropDelaySeq (arrival (G.src e)) (staTropDelaySeq (arcDelay e) (walkTropDelay arcDelay rest)))
      (arrival vEnd)
    rw [← staTropDelaySeq_assoc (arrival (G.src e)) (arcDelay e) (walkTropDelay arcDelay rest)]
    have hMonoL : staTropArrivalLe
        (staTropDelaySeq (staTropDelaySeq (arrival (G.src e)) (arcDelay e)) (walkTropDelay arcDelay rest))
        (staTropDelaySeq (arrival (G.dst e)) (walkTropDelay arcDelay rest)) := by
      unfold staTropArrivalLe
      rw [← staTropDelaySeq_right_distrib _ _ (walkTropDelay arcDelay rest), hEdge e]
    have hStep := walkTropDelay_arrival_envelope arcDelay arrival hEdge rest
    unfold staTropArrivalLe at hMonoL hStep ⊢
    rw [← hStep, ← staTropMaxJoin_assoc, hMonoL]

/-- Leiserson–Saxe register-shift cycle-sum invariance and tropical `UTrop Nat` path-delay subadditivity. -/
theorem retiming_register_shift_preserves_cycle_sum {V E : Nat}
    (G : syncDag_CombNetGraph V E) :
    (∀ (wOrig wRetimed : Fin E → Nat) (r : Fin V → FieldLean.Core.UGrothPair Nat),
      validIntegerRetimingShift G wOrig wRetimed r →
      (∀ {u v : Fin V} (p : syncDag_CombWalk G u v),
        (walkRegisterCount wRetimed p + (r u).pos) + (r v).neg =
          (walkRegisterCount wOrig p + (r v).pos) + (r u).neg) ∧
      (∀ {v : Fin V} (cyc : syncDag_CombWalk G v v),
        walkRegisterCount wRetimed cyc = walkRegisterCount wOrig cyc ∧
        walkTropDelay (fun e => FieldLean.Core.UTrop.fin (wRetimed e)) cyc =
          walkTropDelay (fun e => FieldLean.Core.UTrop.fin (wOrig e)) cyc) ∧
      (∀ {srcIo sinkIo : Fin V},
        FieldLean.Core.UGrothIntSetoid.equiv (r srcIo) (r sinkIo) →
        ∀ (path : syncDag_CombWalk G srcIo sinkIo),
          walkRegisterCount wRetimed path = walkRegisterCount wOrig path)) ∧
    (∀ (x1 x2 y1 y2 : FieldLean.Core.UTrop Nat),
      staTropArrivalLe
        (staTropMaxJoin (staTropDelaySeq x1 x2) (staTropDelaySeq y1 y2))
        (staTropDelaySeq (staTropMaxJoin x1 y1) (staTropMaxJoin x2 y2))) ∧
    (∀ (arcDelay : Fin E → FieldLean.Core.UTrop Nat)
       {u w v : Fin V} (p1 : syncDag_CombWalk G u w) (p2 : syncDag_CombWalk G w v),
      walkTropDelay arcDelay (combWalkAppend p1 p2) =
        staTropDelaySeq (walkTropDelay arcDelay p1) (walkTropDelay arcDelay p2)) ∧
    (∀ (arcDelay : Fin E → FieldLean.Core.UTrop Nat)
       (arrival : Fin V → FieldLean.Core.UTrop Nat),
      (∀ e : Fin E,
        staTropArrivalLe (staTropDelaySeq (arrival (G.src e)) (arcDelay e)) (arrival (G.dst e))) →
      ∀ {u v : Fin V} (p : syncDag_CombWalk G u v),
        staTropArrivalLe (staTropDelaySeq (arrival u) (walkTropDelay arcDelay p)) (arrival v)) := by
  have addRightCancel : ∀ {a b : Nat} (c : Nat), a + c = b + c → a = b := by
    intro _ _ c; induction c with
    | zero => intro h; exact h
    | succ _ ih => intro h; exact ih (Nat.succ.inj h)
  refine ⟨?_, ?_,
          fun arcDelay _ _ _ p1 p2 => walkTropDelay_append arcDelay p1 p2,
          fun arcDelay arrival hEdge _ _ p => walkTropDelay_arrival_envelope arcDelay arrival hEdge p⟩
  · intro wOrig wRetimed r hShift
    refine ⟨fun p => retiming_walk_register_telescope hShift p, ?_, ?_⟩
    · intro v cyc
      have hTel := retiming_walk_register_telescope hShift cyc
      rw [_root_.FieldLean.Core.uNat_add_assoc (walkRegisterCount wRetimed cyc),
          _root_.FieldLean.Core.uNat_add_assoc (walkRegisterCount wOrig cyc)] at hTel
      have hEq : walkRegisterCount wRetimed cyc = walkRegisterCount wOrig cyc :=
        addRightCancel ((r v).pos + (r v).neg) hTel
      refine ⟨hEq, ?_⟩
      rw [walkTropDelay_fin_lift wRetimed cyc, walkTropDelay_fin_lift wOrig cyc, hEq]
    · intro srcIo sinkIo hLag path
      have hTel := retiming_walk_register_telescope hShift path
      have hLagEq : (r srcIo).pos + (r sinkIo).neg = (r sinkIo).pos + (r srcIo).neg := hLag
      rw [_root_.FieldLean.Core.uNat_add_assoc (walkRegisterCount wRetimed path),
          _root_.FieldLean.Core.uNat_add_assoc (walkRegisterCount wOrig path),
          hLagEq] at hTel
      exact addRightCancel ((r sinkIo).pos + (r srcIo).neg) hTel
  · intro x1 x2 y1 y2
    exact utrop_dioid_parallel_serial_subadditive staNatMaxTropValueMonoid x1 x2 y1 y2

private theorem staNatMax_eq_right_iff : ∀ (a b : Nat), staNatMax a b = b ↔ a ≤ b
  | 0, b => Iff.intro (fun _ => Nat.zero_le b) (fun _ => rfl)
  | _ + 1, 0 => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | a + 1, b + 1 =>
    Iff.intro
      (fun h => Nat.succ_le_succ ((staNatMax_eq_right_iff a b).mp (Nat.succ.inj h)))
      (fun h => congrArg Nat.succ ((staNatMax_eq_right_iff a b).mpr (Nat.le_of_succ_le_succ h)))

private theorem uNatMin_eq_left_iff : ∀ (a b : Nat), FieldLean.Core.uNatMin a b = a ↔ a ≤ b
  | 0, b => Iff.intro (fun _ => Nat.zero_le b) (fun _ => rfl)
  | _ + 1, 0 => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | a + 1, b + 1 =>
    Iff.intro
      (fun h => Nat.succ_le_succ ((uNatMin_eq_left_iff a b).mp (Nat.succ.inj h)))
      (fun h => congrArg Nat.succ ((uNatMin_eq_left_iff a b).mpr (Nat.le_of_succ_le_succ h)))

private theorem pipelined_boundary_retiming_slack_conservation
    {dA dB dC tClk : Nat}
    (hStage1 : dA + dB ≤ tClk)
    (hStage2Orig : dC ≤ tClk)
    (hStage2Ret : dB + dC ≤ tClk) :
    ((tClk - (dA + dB)) + (tClk - dC) = (tClk - dA) + (tClk - (dB + dC))) ∧
    (dB + dC ≤ dA + dB →
      staNatMax dA (dB + dC) ≤ staNatMax (dA + dB) dC ∧
      FieldLean.Core.uNatMin (tClk - (dA + dB)) (tClk - dC) ≤
        FieldLean.Core.uNatMin (tClk - dA) (tClk - (dB + dC))) := by
  have addLeftCancel : ∀ (c : Nat) {a b : Nat}, c + a = c + b → a = b := by
    intro c; induction c with
    | zero =>
      intro a b h
      rw [_root_.FieldLean.Core.uNat_zero_add a, _root_.FieldLean.Core.uNat_zero_add b] at h
      exact h
    | succ c0 ih =>
      intro a b h
      rw [_root_.FieldLean.Core.uNat_succ_add c0 a, _root_.FieldLean.Core.uNat_succ_add c0 b] at h
      exact ih (Nat.succ.inj h)
  have subLeSelf : ∀ (m n : Nat), m - n ≤ m := by
    intro m; induction m with
    | zero => intro _; rw [_root_.FieldLean.Core.uNat_zero_sub]; exact Nat.le.refl
    | succ m0 ih =>
      intro n; cases n with
      | zero => exact Nat.le.refl
      | succ n0 =>
        rw [_root_.FieldLean.Core.uNat_succ_sub_succ m0 n0]
        exact Nat.le.step (ih n0)
  have subAntitone : ∀ (t x y : Nat), x ≤ y → t - y ≤ t - x := by
    intro t; induction t with
    | zero =>
      intro _ _ _; rw [_root_.FieldLean.Core.uNat_zero_sub, _root_.FieldLean.Core.uNat_zero_sub]
      exact Nat.le.refl
    | succ t0 ih =>
      intro x y hxy; cases x with
      | zero =>
        cases y with
        | zero => exact Nat.le.refl
        | succ y' =>
          rw [_root_.FieldLean.Core.uNat_succ_sub_succ t0 y']
          exact Nat.le.step (subLeSelf t0 y')
      | succ x0 =>
        cases y with
        | zero => exact nomatch hxy
        | succ y0 =>
          rw [_root_.FieldLean.Core.uNat_succ_sub_succ t0 y0,
              _root_.FieldLean.Core.uNat_succ_sub_succ t0 x0]
          exact ih x0 y0 (Nat.le_of_succ_le_succ hxy)
  have hdA_le_sum : dA ≤ dA + dB := _root_.FieldLean.Core.uNat_le_add_right_param dA dB
  have hdA_le_clk : dA ≤ tClk :=
    _root_.AxiomaticCircuits.shared_304_p189c_nat_le_trans hdA_le_sum hStage1
  have hSumEq : (tClk - (dA + dB)) + (tClk - dC) = (tClk - dA) + (tClk - (dB + dC)) := by
    let CS : FieldLean.Core.UCommSemiring (FieldLean.Core.DiscreteSetoid Nat) :=
      { toUSetoidSemiring := FieldLean.Core.uNatSemiring
        mul_comm := FieldLean.Core.uNatCancellativeSemiring.mul_comm }
    apply addLeftCancel (dA + (dB + dC))
    have hL :
        (dA + (dB + dC)) + ((tClk - (dA + dB)) + (tClk - dC)) =
          ((dA + dB) + (tClk - (dA + dB))) + (dC + (tClk - dC)) :=
      FieldLean.Core.uCommSemiringNorm_decide CS
        (FieldLean.Core.uListEnv 0 [dA, dB, dC, tClk - (dA + dB), tClk - dC])
        (.add (.add (.var 0) (.add (.var 1) (.var 2))) (.add (.var 3) (.var 4)))
        (.add (.add (.add (.var 0) (.var 1)) (.var 3)) (.add (.var 2) (.var 4)))
        (rfl : FieldLean.Core.uNormSemiring _ = FieldLean.Core.uNormSemiring _)
    have hR :
        (dA + (dB + dC)) + ((tClk - dA) + (tClk - (dB + dC))) =
          (dA + (tClk - dA)) + ((dB + dC) + (tClk - (dB + dC))) :=
      FieldLean.Core.uCommSemiringNorm_decide CS
        (FieldLean.Core.uListEnv 0 [dA, dB + dC, tClk - dA, tClk - (dB + dC)])
        (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))
        (rfl : FieldLean.Core.uNormSemiring _ = FieldLean.Core.uNormSemiring _)
    rw [hL,
        _root_.FieldLean.Core.uNat_add_sub_cancel_le hStage1,
        _root_.FieldLean.Core.uNat_add_sub_cancel_le hStage2Orig,
        hR,
        _root_.FieldLean.Core.uNat_add_sub_cancel_le hdA_le_clk,
        _root_.FieldLean.Core.uNat_add_sub_cancel_le hStage2Ret]
  refine ⟨hSumEq, ?_⟩
  intro hBal
  have hLeMaxLeft : ∀ (a b : Nat), a ≤ staNatMax a b := fun a b =>
    (staNatMax_eq_right_iff a (staNatMax a b)).mp
      (by rw [← staNatMax_assoc a a b, staNatMax_idem a])
  have hMaxLeOfLe : ∀ {a b c : Nat}, a ≤ c → b ≤ c → staNatMax a b ≤ c := fun ha hb =>
    (staNatMax_eq_right_iff _ _).mp
      (by rw [staNatMax_assoc, (staNatMax_eq_right_iff _ _).mpr hb,
              (staNatMax_eq_right_iff _ _).mpr ha])
  have hMinLeLeft : ∀ (a b : Nat), FieldLean.Core.uNatMin a b ≤ a := fun a b =>
    (uNatMin_eq_left_iff _ _).mp
      (by rw [FieldLean.Core.uNatMin_comm a b,
              FieldLean.Core.uNatMin_assoc b a a,
              FieldLean.Core.uNatMin_idem a,
              FieldLean.Core.uNatMin_comm b a])
  have hLeMinOfLe : ∀ {c a b : Nat}, c ≤ a → c ≤ b → c ≤ FieldLean.Core.uNatMin a b := fun ha hb =>
    (uNatMin_eq_left_iff _ _).mp
      (by rw [← FieldLean.Core.uNatMin_assoc,
              (uNatMin_eq_left_iff _ _).mpr ha,
              (uNatMin_eq_left_iff _ _).mpr hb])
  have hMaxBound : staNatMax dA (dB + dC) ≤ staNatMax (dA + dB) dC :=
    hMaxLeOfLe
      (_root_.AxiomaticCircuits.shared_304_p189c_nat_le_trans hdA_le_sum (hLeMaxLeft (dA + dB) dC))
      (_root_.AxiomaticCircuits.shared_304_p189c_nat_le_trans hBal (hLeMaxLeft (dA + dB) dC))
  have hMinOrigLe1 :
      FieldLean.Core.uNatMin (tClk - (dA + dB)) (tClk - dC) ≤ tClk - (dA + dB) :=
    hMinLeLeft (tClk - (dA + dB)) (tClk - dC)
  have hMinBound :
      FieldLean.Core.uNatMin (tClk - (dA + dB)) (tClk - dC) ≤
        FieldLean.Core.uNatMin (tClk - dA) (tClk - (dB + dC)) :=
    hLeMinOfLe
      (_root_.AxiomaticCircuits.shared_304_p189c_nat_le_trans hMinOrigLe1
        (subAntitone tClk dA (dA + dB) hdA_le_sum))
      (_root_.AxiomaticCircuits.shared_304_p189c_nat_le_trans hMinOrigLe1
        (subAntitone tClk (dB + dC) (dA + dB) hBal))
  exact ⟨hMaxBound, hMinBound⟩

/-- Tropical critical-path arrival-time slack preservation and balanced H-tree Elmore delay monotonicity. -/
theorem tropical_critical_path_slack_preservation_and_htree_elmore_monotonicity
    {F : Type u} [OrderedField F] :
    (∀ (lvlSpec : Nat → syncCts_HTreeLevelSpec F) (L : Nat),
      (∀ (r c C_sink1 C_sink2 : F) (s1 s2 : Fin L → Bool),
        syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink2 L) s2 -
          syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink1 L) s1 =
        htreeEffectiveSinkResistance r lvlSpec L * (C_sink2 - C_sink1)) ∧
      ((∀ j : Nat, j < L → htreeLevelPhysicallyValid (lvlSpec j)) →
        ∀ {r1 r2 c1 c2 C_sink1 C_sink2 : F},
          (0 : F) ≤ r1 → r1 ≤ r2 →
          (0 : F) ≤ c1 → c1 ≤ c2 →
          (0 : F) ≤ C_sink1 → C_sink1 ≤ C_sink2 →
          ∀ (s1 s2 : Fin L → Bool),
            (0 : F) ≤ syncCts_sinkElmoreDelay r1 c1 L (syncCts_buildBalancedHTree lvlSpec C_sink1 L) s1 ∧
            syncCts_sinkElmoreDelay r1 c1 L (syncCts_buildBalancedHTree lvlSpec C_sink1 L) s1 ≤
              syncCts_sinkElmoreDelay r2 c2 L (syncCts_buildBalancedHTree lvlSpec C_sink2 L) s2) ∧
      (∀ (r c C_sink tClk tSetup dComb : F) (sLaunch sCapture : Fin L → Bool),
        ((tClk + syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink L) sCapture) - tSetup) -
          (syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink L) sLaunch + dComb) =
        (tClk - tSetup) - dComb)) ∧
    ((∀ (x1 x2 y1 y2 : FieldLean.Core.UTrop Nat),
        staTropArrivalLe
          (staTropMaxJoin (staTropDelaySeq x1 x2) (staTropDelaySeq y1 y2))
          (staTropDelaySeq (staTropMaxJoin x1 y1) (staTropMaxJoin x2 y2)) ∧
        FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid
          (FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid
            (FieldLean.Core.uTropMul FieldLean.Core.uNatTropValueMonoid x1 x2)
            (FieldLean.Core.uTropMul FieldLean.Core.uNatTropValueMonoid y1 y2))
          (FieldLean.Core.uTropMul FieldLean.Core.uNatTropValueMonoid
            (FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid x1 y1)
            (FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid x2 y2)) =
        FieldLean.Core.uTropMul FieldLean.Core.uNatTropValueMonoid
          (FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid x1 y1)
          (FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid x2 y2)) ∧
      (∀ (tA1 tA2 tB tC : FieldLean.Core.UTrop Nat),
        staTropDelaySeq (staTropDelaySeq (staTropMaxJoin tA1 tA2) tB) tC =
          staTropMaxJoin
            (staTropDelaySeq tA1 (staTropDelaySeq tB tC))
            (staTropDelaySeq tA2 (staTropDelaySeq tB tC)))) ∧
    (∀ {V E : Nat} (G : syncDag_CombNetGraph V E)
       (wOrig wRetimed d : Fin E → Nat)
       (r : Fin V → FieldLean.Core.UGrothPair Nat) (tClk : Nat),
      validIntegerRetimingShift G wOrig wRetimed r →
      (∀ {v : Fin V} (cyc : syncDag_CombWalk G v v),
        walkRegisterCount wRetimed cyc = walkRegisterCount wOrig cyc ∧
        walkRegisterCount wRetimed cyc * tClk - walkCombDelay d cyc =
          walkRegisterCount wOrig cyc * tClk - walkCombDelay d cyc) ∧
      (∀ {srcIo sinkIo : Fin V},
        FieldLean.Core.UGrothIntSetoid.equiv (r srcIo) (r sinkIo) →
        ∀ (path : syncDag_CombWalk G srcIo sinkIo),
          walkRegisterCount wRetimed path * tClk - walkCombDelay d path =
            walkRegisterCount wOrig path * tClk - walkCombDelay d path)) ∧
    (∀ {dA dB dC tClk : Nat},
      dA + dB ≤ tClk → dC ≤ tClk → dB + dC ≤ tClk →
      ((tClk - (dA + dB)) + (tClk - dC) = (tClk - dA) + (tClk - (dB + dC))) ∧
      (dB + dC ≤ dA + dB →
        staNatMax dA (dB + dC) ≤ staNatMax (dA + dB) dC ∧
        FieldLean.Core.uNatMin (tClk - (dA + dB)) (tClk - dC) ≤
          FieldLean.Core.uNatMin (tClk - dA) (tClk - (dB + dC)))) := by
  refine ⟨?_, ?_, ?_, fun h1 h2 h3 => pipelined_boundary_retiming_slack_conservation h1 h2 h3⟩
  · intro lvlSpec L
    have hHtree := balanced_htree_elmore_delay_monotone lvlSpec L
    refine ⟨hHtree.2.1, ?_, ?_⟩
    · intro hValid r1 r2 c1 c2 C_sink1 C_sink2 hr0 hr hc0 hc hCs0 hCs s1 s2
      have hRes := hHtree.2.2 hValid hr0 hr hc0 hc hCs0 hCs s1 s2
      exact ⟨hRes.2.1, hRes.2.2⟩
    · intro r c C_sink tClk tSetup dComb sLaunch sCapture
      have hEq :
          syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink L) sCapture =
            syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink L) sLaunch :=
        (sync_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew.2.1
          r c lvlSpec C_sink L sCapture sLaunch).1
      rw [hEq]
      let tau := syncCts_sinkElmoreDelay r c L (syncCts_buildBalancedHTree lvlSpec C_sink L) sLaunch
      calc ((tClk + tau) - tSetup) - (tau + dComb)
        _ = (tau + (tClk - tSetup)) - (tau + dComb) := by
          rw [add_comm tClk tau, sub_eq_add_neg (tau + tClk) tSetup,
              add_assoc tau tClk (-tSetup), ← sub_eq_add_neg tClk tSetup]
        _ = (tau - tau) + ((tClk - tSetup) - dComb) :=
          (sub_add_sub_comm tau tau (tClk - tSetup) dComb).symm
        _ = (tClk - tSetup) - dComb := by rw [sub_self tau, zero_add]
  · refine ⟨fun x1 x2 y1 y2 =>
      ⟨utrop_dioid_parallel_serial_subadditive staNatMaxTropValueMonoid x1 x2 y1 y2,
       utrop_dioid_parallel_serial_subadditive FieldLean.Core.uNatTropValueMonoid x1 x2 y1 y2⟩, ?_⟩
    intro tA1 tA2 tB tC
    exact (staTropDelaySeq_assoc (staTropMaxJoin tA1 tA2) tB tC).trans
      (staTropDelaySeq_right_distrib tA1 tA2 (staTropDelaySeq tB tC))
  · intro V E G wOrig wRetimed d r tClk hShift
    have hRet := (retiming_register_shift_preserves_cycle_sum G).1 wOrig wRetimed r hShift
    refine ⟨?_, ?_⟩
    · intro v cyc
      have hCyc := (hRet.2.1 cyc).1
      refine ⟨hCyc, ?_⟩; rw [hCyc]
    · intro srcIo sinkIo hLag path
      have hPath := hRet.2.2 hLag path
      rw [hPath]

end BalancedHtreeCtsAndTropicalRetimingSta

end AxiomaticCircuits
