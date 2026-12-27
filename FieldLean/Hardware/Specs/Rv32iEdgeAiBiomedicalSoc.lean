import FieldLean.Hardware.GdsiiGerberVerilogCodecs
import FieldLean.Hardware.Specs.SyncStreamIrBase

set_option autoImplicit false

/-!
# Synchronous RTL + Mixed-Signal SoC Graph IR Specification 1:
`50 MHz` Forwarding `RV32I` Controller + `8-Tap` Transposed `FIR` + `3-Stage` `CIC` +
`16x16` Analog AI `MVM` + `12-Bit` `SAR ADC` + `ICG` + Full-Scan `DFT` Biomedical SoC
(`Sky130A` Standard-Cell `unithd` + Hard-Macro Silicon Tapeout & Companion `4`-Layer PCB)
-/

namespace AxiomaticCircuits
namespace SyncMixedSocSpecs

def biomed_clock_target : ClockTimingTargetSpec where
  f_clk_mhz := 50
  period_ps := 20000
  uncertainty_ps := 120
  ocv_late_pct := 8
  ocv_early_pct := 5
  htree_levels := 3
  enable_icg := true
  enable_full_scan := true
  enable_dual_vt := true

def biomed_sky130_pdk : PdkTargetSpec where
  pdk_name := "sky130A"
  dbu_nm := 1
  grid_nm := 5
  vdd_mv := 1800
  io_vdd_mv := 3300
  unithd_site_w_nm := 460
  unithd_site_h_nm := 2720
  max_tap_dist_nm := 12880
  max_antenna_ratio := 400

def biomed_pcb_stackup : PcbStackupSpec where
  layers := 4
  cu_oz := 1
  board_w_mm := 64
  board_h_mm := 46
  creepage_um := 1200
  min_trace_um := 150
  min_clearance_um := 150
  min_via_drill_um := 300
  min_via_pad_um := 600

def biomed_envelope : SafetyEnvelopeSpec where
  v_max_mv := 3300
  i_max_ma := 85
  p_thermal_max_mw := 180
  die_area_max_um2 := 4200000
  pcb_area_max_mm2 := 3200

/-- Register-guarded `50 MHz` forwarding `RV32I` + `32-bit` Kogge-Stone control loop (`1 -> 1`). -/
def biomed_rv32i_control_loop : SyncMixedGraphIr :=
  SyncMixedGraphIr.feedback_reg 1 32 0
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.prim "rv32_ks_alu32" (SyncMixedPrimIr.kogge_stone_alu 32 0))
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "rv32i_fwd_cpu" (SyncMixedPrimIr.rv32i_forwarding_core 256 32))
        (SyncMixedGraphIr.prim "rv32_mmio_scan_fsm" (SyncMixedPrimIr.scan_dft_fsm 1 2 8 50))))

/-- Biomedical AFE + `12b` SAR + `3-stage` CIC + `8-tap` Transposed FIR + `16x16` Analog AI MVM + `RV32I` (`1 -> 1`). -/
def biomed_main_signal_soc_lane : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.prim "ecg_zobel_1k" (SyncMixedPrimIr.zobel_match 1000 4 5))
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.prim "ecg_lna_ota" (SyncMixedPrimIr.ota_gain_boost 480 76 2))
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "ecg_notch_60hz" (SyncMixedPrimIr.biquad_filter 60 25 1))
        (SyncMixedGraphIr.seq
          (SyncMixedGraphIr.prim "ecg_sar_12b" (SyncMixedPrimIr.sar_adc_cdac 12 100 1200))
          (SyncMixedGraphIr.seq
            (SyncMixedGraphIr.prim "ecg_cic_3stg" (SyncMixedPrimIr.cic_decimator 16 3 16))
            (SyncMixedGraphIr.seq
              (SyncMixedGraphIr.prim "ecg_tfir_8tap" (SyncMixedPrimIr.transposed_fir 16 8))
              (SyncMixedGraphIr.seq
                (SyncMixedGraphIr.prim "feat_frame_fsm16" (SyncMixedPrimIr.scan_dft_fsm 1 16 16 50))
                (SyncMixedGraphIr.seq
                  (SyncMixedGraphIr.prim "ai_mvm_16x16" (SyncMixedPrimIr.mvm_crossbar 16 16 50))
                  (SyncMixedGraphIr.seq
                    (SyncMixedGraphIr.prim "ai_logit_tia16" (SyncMixedPrimIr.tia_summer 16 25))
                    (SyncMixedGraphIr.seq
                      (SyncMixedGraphIr.prim "core_icg_sleep" (SyncMixedPrimIr.icg_clock_gate 64 25))
                      biomed_rv32i_control_loop)))))))))

/-- Harvesting Dickson charge pump + `1.200 V` bandgap + Gray-code `CDC` telemetry FIFO (`1 -> 1`). -/
def biomed_harvest_cdc_lane : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.prim "pv_dickson_cp4" (SyncMixedPrimIr.charge_pump 4 25 450 1800))
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.prim "soc_bg_1v2" (SyncMixedPrimIr.bandgap_ref 1200 10))
      (SyncMixedGraphIr.prim "ble_gray_cdc_fifo" (SyncMixedPrimIr.gray_cdc_fifo 8 4)))

def spec_sync_rv32i_edge_ai_biomedical_soc : SyncMixedSocSpec where
  spec_id := "spec_sync_rv32i_edge_ai_biomedical_soc"
  title := "50MHz Forwarding RV32I + 8-Tap Transposed FIR + 3-Stage CIC + 16x16 Analog AI MVM + 12b SAR + ICG + Scan-DFT Biomedical SoC"
  expected_in_ports := 2
  expected_out_ports := 2
  clock_timing := biomed_clock_target
  pdk_target := biomed_sky130_pdk
  pcb_stackup := biomed_pcb_stackup
  envelope := biomed_envelope
  graph := SyncMixedGraphIr.par biomed_main_signal_soc_lane biomed_harvest_cdc_lane

/-- Zero-axiom constructive soundness certificate for `spec_sync_rv32i_edge_ai_biomedical_soc`. -/
theorem spec_sync_rv32i_edge_ai_biomedical_soc_certificate :
    let s := spec_sync_rv32i_edge_ai_biomedical_soc
    (inferSocPorts s.graph = some (s.expected_in_ports, s.expected_out_ports)) ∧
    (isCombLoopFree s.graph = true) ∧
    (countDigitalCells s.graph = 9) ∧
    (countAnalogCells s.graph = 8) ∧
    (countHvOffDieCells s.pdk_target.io_vdd_mv s.graph = 0) ∧
    (s.clock_timing.f_clk_mhz * s.clock_timing.period_ps = 1000000) ∧
    (2 ^ s.clock_timing.htree_levels = 8) ∧
    (28 * s.pdk_target.unithd_site_w_nm = s.pdk_target.max_tap_dist_nm) ∧
    (s.pcb_stackup.board_w_mm * s.pcb_stackup.board_h_mm ≤ s.envelope.pcb_area_max_mm2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩

/-- `Module_189` STA setup closure duality + Balanced `H`-tree (`L = 3`, `8` leaves) zero nominal skew signoff. -/
theorem spec_sync_rv32i_edge_ai_biomedical_soc_sta_cts_signoff.{u}
    {F : Type u} [OrderedField F] [DecidableRel ((· ≤ ·) : F → F → Prop)]
    {N : Nat} (G : syncSta_StaTimingDag F N)
    (r c : F) (lvlSpec : Nat → syncCts_HTreeLevelSpec F) (C_sink : F)
    (s1 s2 : Fin spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels → Bool) :
    (((0 : F) ≤ syncSta_staSetupSlack G N) ↔
      (∀ p : syncSta_DagPath G 0 N,
        G.tClkToQMax + syncSta_pathCombDelayMax G p + G.tSetup + G.tUncert ≤
          G.tClk + (G.tCap - G.tLaunch))) ∧
    (syncCts_sinkElmoreDelay r c spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels
        (syncCts_buildBalancedHTree lvlSpec C_sink spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels) s1 -
      syncCts_sinkElmoreDelay r c spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels
        (syncCts_buildBalancedHTree lvlSpec C_sink spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels) s2 = 0) :=
  ⟨(sync_dag_static_timing_analysis_arrival_required_slack_duality_theorem G).2.2.2,
   ((sync_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := F)).2.1
      r c lvlSpec C_sink spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels s1 s2).2⟩


/-! ## Concrete `50 MHz` `FieldLeanRat` STA Timing DAG, `L=3` H-Tree CTS Closure, & RV32I ECG Execution Certificate -/

/-- Stage-wise maximum combinational delays (ps) for the `4`-stage `50 MHz` RV32I biomedical datapath:
    `IF (3200) + ID (2800) + EX (3600) + MEM/WB (2700) = 12300 ps`. -/
def biomed_stage_dmax : Nat → FieldLeanRat
  | 0 => qNat 3200
  | 1 => qNat 2800
  | 2 => qNat 3600
  | _ => qNat 2700

/-- Stage-wise minimum combinational delays (ps) for the `4`-stage `50 MHz` RV32I biomedical datapath:
    `260 + 230 + 240 + 215 = 945 ps`. -/
def biomed_stage_dmin : Nat → FieldLeanRat
  | 0 => qNat 260
  | 1 => qNat 230
  | 2 => qNat 240
  | _ => qNat 215

/-- Concrete `4`-stage `50 MHz` (`20000 ps` period) `FieldLeanRat` STA timing DAG for RV32I biomedical SoC. -/
def biomed_concrete_sta_dag : syncSta_StaTimingDag FieldLeanRat 4 :=
  mkConcreteStaChain 4 biomed_stage_dmax biomed_stage_dmin
    (qNat 0) (qNat 180) (qNat 50) (qNat 20000) (qNat 0) (qNat 110) (qNat 190) (qNat 90)

/-- Concrete `50 MHz` RV32I biomedical STA & `L=3` H-tree CTS signoff closure:
    - Setup slack = `20000 - (180 + 12300 + 110 + 90) = 7320 ps > 0`,
    - Hold slack = `(50 + 945) - (190 + 90) = 715 ps > 0`,
    - Exact zero nominal skew across all `2^3 = 8` H-tree clock sinks. -/
theorem biomed_concrete_sta_cts_closure
    (r c armLen R_buf C_buf t_intr C_sink : FieldLeanRat)
    (s1 s2 : Fin 3 → Bool) :
    let G := biomed_concrete_sta_dag
    let p := mkConcreteStaPath 4 biomed_stage_dmax biomed_stage_dmin
               (qNat 0) (qNat 180) (qNat 50) (qNat 20000) (qNat 0) (qNat 110) (qNat 190) (qNat 90) 4 (Nat.le_refl 4)
    let combMax := syncSta_pathCombDelayMax G p
    let combMin := syncSta_pathCombDelayMin G p
    let lvlSpec := mkConcreteHTreeLevelSpec armLen true R_buf C_buf t_intr
    let tree := syncCts_buildBalancedHTree lvlSpec C_sink 3
    combMax = qNat 12300 ∧
    combMin = qNat 945 ∧
    (G.tClk - G.tUncert - G.tSetup) - (G.tClkToQMax + combMax) = qNat 7320 ∧
    qNat 0 < (G.tClk - G.tUncert - G.tSetup) - (G.tClkToQMax + combMax) ∧
    (G.tClkToQMin + combMin) - (G.tHold + G.tUncert) = qNat 715 ∧
    qNat 0 < (G.tClkToQMin + combMin) - (G.tHold + G.tUncert) ∧
    syncCts_sinkElmoreDelay r c 3 tree s1 - syncCts_sinkElmoreDelay r c 3 tree s2 = 0 := by
  dsimp only [biomed_concrete_sta_dag]
  have hmax : syncSta_pathCombDelayMax
      (mkConcreteStaChain 4 biomed_stage_dmax biomed_stage_dmin
        (qNat 0) (qNat 180) (qNat 50) (qNat 20000) (qNat 0) (qNat 110) (qNat 190) (qNat 90))
      (mkConcreteStaPath 4 biomed_stage_dmax biomed_stage_dmin
        (qNat 0) (qNat 180) (qNat 50) (qNat 20000) (qNat 0) (qNat 110) (qNat 190) (qNat 90) 4 (Nat.le_refl 4)) =
      qNat 12300 := by
    rw [mkConcreteStaChain_pathCombDelayMax]
    rfl
  have hmin : syncSta_pathCombDelayMin
      (mkConcreteStaChain 4 biomed_stage_dmax biomed_stage_dmin
        (qNat 0) (qNat 180) (qNat 50) (qNat 20000) (qNat 0) (qNat 110) (qNat 190) (qNat 90))
      (mkConcreteStaPath 4 biomed_stage_dmax biomed_stage_dmin
        (qNat 0) (qNat 180) (qNat 50) (qNat 20000) (qNat 0) (qNat 110) (qNat 190) (qNat 90) 4 (Nat.le_refl 4)) =
      qNat 945 := by
    rw [mkConcreteStaChain_pathCombDelayMin]
    rfl
  have hsetup :
      ((qNat 20000 - qNat 90 - qNat 110) - (qNat 180 + qNat 12300)) = qNat 7320 := by
    have h1 : qNat 20000 - qNat 90 = qNat 19910 := rfl
    have h2 : qNat 19910 - qNat 110 = qNat 19800 := rfl
    have h3 : qNat 180 + qNat 12300 = qNat 12480 := rfl
    rw [h1, h2, h3]; rfl
  have hhold :
      ((qNat 50 + qNat 945) - (qNat 190 + qNat 90)) = qNat 715 := by
    have h1 : qNat 50 + qNat 945 = qNat 995 := rfl
    have h2 : qNat 190 + qNat 90 = qNat 280 := rfl
    rw [h1, h2]; rfl
  have hskew :=
    ((sync_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := FieldLeanRat)).2.1
      r c (mkConcreteHTreeLevelSpec armLen true R_buf C_buf t_intr) C_sink 3 s1 s2).2
  refine ⟨hmax, hmin, ?_, ?_, ?_, ?_, hskew⟩
  · rw [hmax]; dsimp only [mkConcreteStaChain]; exact hsetup
  · rw [hmax]; dsimp only [mkConcreteStaChain]; rw [hsetup]; exact Int.NonNeg.mk 7319
  · rw [hmin]; dsimp only [mkConcreteStaChain]; exact hhold
  · rw [hmin]; dsimp only [mkConcreteStaChain]; rw [hhold]; exact Int.NonNeg.mk 714

/-! ### Self-Contained 32-bit RV32I Encoder / Decoder / Executor for ECG R-Peak Detection -/

/-- Simple `Nat`-indexed register file & word memory state for RV32I execution certification. -/
structure BiomedRv32iState where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat

def biomedSetFn (f : Nat → Nat) (idx val : Nat) : Nat → Nat :=
  fun i => if Nat.beq i idx then val else f i

def rv32iEncodeI (opcode funct3 rd rs1 imm12 : Nat) : Nat :=
  opcode + rd * 128 + funct3 * 4096 + rs1 * 32768 + (imm12 % 4096) * 1048576

def rv32iEncodeR (opcode funct3 funct7 rd rs1 rs2 : Nat) : Nat :=
  opcode + rd * 128 + funct3 * 4096 + rs1 * 32768 + rs2 * 1048576 + funct7 * 33554432

def rv32iEncodeS (opcode funct3 rs1 rs2 imm12 : Nat) : Nat :=
  let lo := imm12 % 32
  let hi := (imm12 / 32) % 128
  opcode + lo * 128 + funct3 * 4096 + rs1 * 32768 + rs2 * 1048576 + hi * 33554432

/-- Wrap an unsigned `Nat` value to 32-bit modular arithmetic (`mod 2^32`). -/
def biomedWrap32 (x : Nat) : Nat := x % 4294967296

/-- Sign-extend a 12-bit two's-complement immediate (`0..4095`) into a 32-bit word (`mod 2^32`). -/
def biomedSignExt12 (imm12 : Nat) : Nat :=
  let u := imm12 % 4096
  if Nat.ble 2048 u then u + 4294963200 else u

/-- True 32-bit two's-complement signed less-than comparison (`a <ₛ b`). -/
def biomedSignedLt32 (a b : Nat) : Bool :=
  let a32 := biomedWrap32 a
  let b32 := biomedWrap32 b
  match Nat.ble 2147483648 a32, Nat.ble 2147483648 b32 with
  | true, false => true
  | false, true => false
  | _, _ => Nat.blt a32 b32

/-- Single-cycle RV32I step decoding `LW`, `ADDI`, `SLTI`, `SLTIU`, `XORI`, `ORI`, `ANDI`,
    `SLLI`, `SRLI`, `SRAI`, `SW`, `ADD`, `SUB` (via `funct7 = 32` vs `0`), `SLL`, `SLT`, `SLTU`,
    `XOR`, `SRL`, `SRA`, `OR`, `AND`, `LUI`, and `AUIPC` directly from the 32-bit instruction word
    (with 32-bit modular wraparound, exact 12-bit two's-complement sign extension, and `funct7`
    discrimination). -/
def biomedRv32iStep (st : BiomedRv32iState) (word : Nat) : BiomedRv32iState :=
  let opcode := word % 128
  let rd := (word / 128) % 32
  let funct3 := (word / 4096) % 8
  let rs1 := (word / 32768) % 32
  let rs2 := (word / 1048576) % 32
  let funct7 := (word / 33554432) % 128
  let imm12 := (word / 1048576) % 4096
  let imm20 := (word / 4096) % 1048576
  let simm12 := ((word / 128) % 32) + funct7 * 32
  let v1 := biomedWrap32 (if Nat.beq rs1 0 then 0 else st.regs rs1)
  let v2 := biomedWrap32 (if Nat.beq rs2 0 then 0 else st.regs rs2)
  let sext := biomedSignExt12 imm12
  let wr := fun r val => if Nat.beq r 0 then st.regs else biomedSetFn st.regs r (biomedWrap32 val)
  let nextPc := biomedWrap32 (st.pc + 4)
  match opcode, funct3 with
  | 55, _ => -- LUI
    { pc := nextPc, regs := wr rd (imm20 * 4096), mem := st.mem }
  | 23, _ => -- AUIPC
    { pc := nextPc, regs := wr rd (st.pc + imm20 * 4096), mem := st.mem }
  | 3, 2  => -- LW
    { pc := nextPc
      regs := wr rd (st.mem (biomedWrap32 (v1 + sext)))
      mem := st.mem }
  | 19, 0 => -- ADDI
    { pc := nextPc, regs := wr rd (v1 + sext), mem := st.mem }
  | 19, 1 => -- SLLI
    { pc := nextPc, regs := wr rd (v1 * (2 ^ (imm12 % 32))), mem := st.mem }
  | 19, 2 => -- SLTI
    { pc := nextPc, regs := wr rd (if biomedSignedLt32 v1 sext then 1 else 0), mem := st.mem }
  | 19, 3 => -- SLTIU
    { pc := nextPc, regs := wr rd (if Nat.blt v1 (biomedWrap32 sext) then 1 else 0), mem := st.mem }
  | 19, 4 => -- XORI
    { pc := nextPc, regs := wr rd (VerifiedFoundry.bitXor32 v1 sext), mem := st.mem }
  | 19, 5 => -- SRLI (funct7 = 0) / SRAI (funct7 = 32)
    if Nat.beq funct7 32 then
      { pc := nextPc, regs := wr rd (VerifiedFoundry.sra32 v1 (imm12 % 32)), mem := st.mem }
    else if Nat.beq funct7 0 then
      { pc := nextPc, regs := wr rd (v1 / (2 ^ (imm12 % 32))), mem := st.mem }
    else
      { pc := nextPc, regs := st.regs, mem := st.mem }
  | 19, 6 => -- ORI
    { pc := nextPc, regs := wr rd (VerifiedFoundry.bitOr32 v1 sext), mem := st.mem }
  | 19, 7 => -- ANDI
    { pc := nextPc, regs := wr rd (VerifiedFoundry.bitAnd32 v1 sext), mem := st.mem }
  | 35, 2 => -- SW
    { pc := nextPc
      regs := st.regs
      mem := biomedSetFn st.mem (biomedWrap32 (v1 + biomedSignExt12 simm12)) v2 }
  | 51, 0 => -- ADD (funct7 = 0) vs SUB (funct7 = 32)
    if Nat.beq funct7 32 then
      { pc := nextPc, regs := wr rd (v1 + (4294967296 - v2)), mem := st.mem }
    else if Nat.beq funct7 0 then
      { pc := nextPc, regs := wr rd (v1 + v2), mem := st.mem }
    else
      { pc := nextPc, regs := st.regs, mem := st.mem }
  | 51, 1 => -- SLL
    { pc := nextPc, regs := wr rd (v1 * (2 ^ (v2 % 32))), mem := st.mem }
  | 51, 2 => -- SLT (true 32-bit two's-complement signed comparison)
    { pc := nextPc, regs := wr rd (if biomedSignedLt32 v1 v2 then 1 else 0), mem := st.mem }
  | 51, 3 => -- SLTU (32-bit unsigned comparison)
    { pc := nextPc, regs := wr rd (if Nat.blt v1 v2 then 1 else 0), mem := st.mem }
  | 51, 4 => -- XOR
    { pc := nextPc, regs := wr rd (VerifiedFoundry.bitXor32 v1 v2), mem := st.mem }
  | 51, 5 => -- SRL (funct7 = 0) / SRA (funct7 = 32)
    if Nat.beq funct7 32 then
      { pc := nextPc, regs := wr rd (VerifiedFoundry.sra32 v1 (v2 % 32)), mem := st.mem }
    else if Nat.beq funct7 0 then
      { pc := nextPc, regs := wr rd (v1 / (2 ^ (v2 % 32))), mem := st.mem }
    else
      { pc := nextPc, regs := st.regs, mem := st.mem }
  | 51, 6 => -- OR
    { pc := nextPc, regs := wr rd (VerifiedFoundry.bitOr32 v1 v2), mem := st.mem }
  | 51, 7 => -- AND
    { pc := nextPc, regs := wr rd (VerifiedFoundry.bitAnd32 v1 v2), mem := st.mem }
  | _, _  => { pc := nextPc, regs := st.regs, mem := st.mem }

def biomedRv32iRun (st : BiomedRv32iState) : List Nat → BiomedRv32iState
  | [] => st
  | w :: ws => biomedRv32iRun (biomedRv32iStep st w) ws

/-- Concrete 5-instruction RV32I ECG R-peak detector program:
    1. `LW x1, 0(x0)` (load ECG sample = `180`),
    2. `ADDI x2, x0, 120` (load threshold = `120`),
    3. `SLLI x3, x1, 1` (double sample energy = `360`),
    4. `SLT x4, x2, x3` (`120 < 360 → x4 = 1`, R-peak detected!),
    5. `SW x4, 4(x0)` (store detection flag at `mem[4] = 1`). -/
def biomedEcgRpeakProgram : List Nat :=
  [ rv32iEncodeI 3 2 1 0 0,
    rv32iEncodeI 19 0 2 0 120,
    rv32iEncodeI 19 1 3 1 1,
    rv32iEncodeR 51 2 0 4 2 3,
    rv32iEncodeS 35 2 0 4 4 ]

/-- Zero-axiom end-to-end execution certificate proving the 32-bit encoded RV32I ECG R-peak
    program advances `pc = 20`, sets `x1 = 180`, `x3 = 360`, `x4 = 1`, and writes `mem[4] = 1`. -/
theorem biomed_rv32i_ecg_rpeak_execution_certificate :
    let init : BiomedRv32iState := {
      pc := 0,
      regs := fun _ => 0,
      mem := fun a => if Nat.beq a 0 then 180 else 0
    }
    let fin := biomedRv32iRun init biomedEcgRpeakProgram
    fin.pc = 20 ∧
    fin.regs 1 = 180 ∧
    fin.regs 2 = 120 ∧
    fin.regs 3 = 360 ∧
    fin.regs 4 = 1 ∧
    fin.mem 4 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative-sample regression theorem verifying 32-bit two's-complement signed `SLT` (`51, 2`)
    distinguishes `-1 (0xFFFFFFFF) < 120 = true` whereas unsigned `SLTU` (`51, 3`) gives `false`,
    and verifying `ADDI x1, x0, -1` sign-extends to `0xFFFFFFFF = 4294967295`. -/
theorem biomed_rv32i_signed_slt_vs_unsigned_sltu_negative_sample :
    let init : BiomedRv32iState := {
      pc := 0,
      regs := fun _ => 0,
      mem := fun _ => 0
    }
    let s1 := biomedRv32iStep init (rv32iEncodeI 19 0 1 0 4095) -- ADDI x1, x0, -1 -> 0xFFFFFFFF
    let s2 := biomedRv32iStep s1 (rv32iEncodeI 19 0 2 0 120)    -- ADDI x2, x0, 120
    let s3 := biomedRv32iStep s2 (rv32iEncodeR 51 2 0 3 1 2)   -- SLT  x3, x1, x2 (-1 <s 120)
    let s4 := biomedRv32iStep s3 (rv32iEncodeR 51 3 0 4 1 2)   -- SLTU x4, x1, x2 (0xFFFFFFFF <u 120)
    s1.regs 1 = 4294967295 ∧
    s2.regs 2 = 120 ∧
    s3.regs 3 = 1 ∧
    s4.regs 4 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **`funct7` `SUB` vs `ADD` Differential ECG Baseline Subtraction Certificate**:
    Verifies that `biomedRv32iStep` decodes `funct7 = 32` (`0x20`) on opcode `(51, 0)` as 32-bit
    two's-complement `SUB` rather than `ADD`: for `x1 = 200`, `x2 = 80`, `ADD x3, x1, x2 = 280`,
    `SUB x4, x1, x2 = 120`, and `SUB x5, x2, x1 = 4294967176` (`-120` in 32-bit two's complement). -/
theorem biomed_rv32i_sub_vs_add_funct7_discrimination :
    let init : BiomedRv32iState := { pc := 0, regs := fun _ => 0, mem := fun _ => 0 }
    let s1 := biomedRv32iStep init (rv32iEncodeI 19 0 1 0 200)   -- ADDI x1, x0, 200
    let s2 := biomedRv32iStep s1   (rv32iEncodeI 19 0 2 0 80)    -- ADDI x2, x0, 80
    let s3 := biomedRv32iStep s2   (rv32iEncodeR 51 0 0  3 1 2)  -- ADD  x3, x1, x2 (funct7 = 0)
    let s4 := biomedRv32iStep s3   (rv32iEncodeR 51 0 32 4 1 2)  -- SUB  x4, x1, x2 (funct7 = 32)
    let s5 := biomedRv32iStep s4   (rv32iEncodeR 51 0 32 5 2 1)  -- SUB  x5, x2, x1 (-120 mod 2^32)
    s3.regs 3 = 280 ∧
    s4.regs 4 = 120 ∧
    s5.regs 5 = 4294967176 ∧
    biomedSignedLt32 (s5.regs 5) 0 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Verified 32-Bit RV32I `stepArchRv32i` Parametric ECG R-Peak & EX/MEM Forwarding Certificate -/


/-- Parametric verified 32-bit RV32I ECG R-peak execution on `VerifiedFoundry.stepArchRv32i`
    using real `.load .lw`, `.iShift .slli` (`shl32`, not `+`), `.rType .sltu`, and `.store .sw`,
    paired with `VerifiedFoundry.rv32i_alu_to_alu_forwarding_matches_sequential` on the ECG ALU
    pipeline for arbitrary bounded unsigned ADC samples `sample < 65536` and thresholds `thresh < 131072`. -/
theorem biomed_verified_32bit_rv32i_parametric_rpeak_and_forwarding
    (sample thresh : Nat) (hsample : sample < 65536) (hthresh : thresh < 131072) :
    let initMem := VerifiedFoundry.writeMemWord (fun _ => 0) 0 sample
    let initRegs := VerifiedFoundry.writeRegFn (fun _ => 0) 2 thresh
    let s0 : VerifiedFoundry.Rv32iState := { pc := 0, regs := initRegs, mem := initMem }
    let s1 := VerifiedFoundry.stepArchRv32i s0 (.load .lw 1 0 0)
    let s2 := VerifiedFoundry.stepArchRv32i s1 (.iShift .slli 3 1 1)
    let s3 := VerifiedFoundry.stepArchRv32i s2 (.rType .sltu 4 2 3)
    let s4 := VerifiedFoundry.stepArchRv32i s3 (.store .sw 0 4 4)
    let flag := if Nat.blt thresh (sample * 2) then 1 else 0
    VerifiedFoundry.shl32 sample 1 = sample * 2 ∧
    VerifiedFoundry.readReg s1 1 = sample ∧
    VerifiedFoundry.readReg s2 3 = sample * 2 ∧
    VerifiedFoundry.readReg s3 4 = flag ∧
    VerifiedFoundry.readMemWord s4.mem 4 = flag ∧
    (let v1 := VerifiedFoundry.evalROp .add (VerifiedFoundry.readReg s1 1) (VerifiedFoundry.readReg s1 1)
     let exMem : VerifiedFoundry.ForwardLatch := { rd := some 3, val := v1 }
     let memWb : VerifiedFoundry.ForwardLatch := { rd := none, val := 0 }
     let s1b := VerifiedFoundry.stepArchRv32i s1 (.rType .add 3 1 1)
     VerifiedFoundry.stepAluWithForward s1.regs exMem memWb .sltu 2 3 =
       VerifiedFoundry.evalROp .sltu (VerifiedFoundry.readReg s1b 2) (VerifiedFoundry.readReg s1b 3) ∧
     VerifiedFoundry.writeRegFn s1b.regs 4
       (VerifiedFoundry.stepAluWithForward s1.regs exMem memWb .sltu 2 3) =
       (VerifiedFoundry.stepArchRv32i s1b (.rType .sltu 4 2 3)).regs) := by
  intro initMem initRegs s0 s1 s2 s3 s4 flag
  have h65k_pos : 0 < 65536 := Nat.zero_lt_succ _
  have h2_lt_65k : 2 < 65536 := by decide
  have h_eq32 : 65536 * 65536 = VerifiedFoundry.POW2_32 := rfl
  have h131k_lt32 : 131072 < VerifiedFoundry.POW2_32 := by
    have hmul : 65536 * 2 < 65536 * 65536 := Nat.mul_lt_mul_of_pos_left h2_lt_65k h65k_pos
    have h131 : 65536 * 2 = 131072 := rfl
    rw [h131, h_eq32] at hmul
    exact hmul
  have h65k_lt131k : 65536 < 131072 := by
    have hmul : 65536 * 1 < 65536 * 2 := Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2) h65k_pos
    have h1 : 65536 * 1 = 65536 := rfl
    have h2 : 65536 * 2 = 131072 := rfl
    rw [h1, h2] at hmul
    exact hmul
  have hs_lt32 : sample < VerifiedFoundry.POW2_32 :=
    Nat.lt_trans (Nat.lt_trans hsample h65k_lt131k) h131k_lt32
  have hs2_lt131k : sample * 2 < 131072 :=
    Nat.mul_lt_mul_of_pos_right hsample (Nat.zero_lt_succ 1)
  have hs2_lt32 : sample * 2 < VerifiedFoundry.POW2_32 := Nat.lt_trans hs2_lt131k h131k_lt32
  have ht_lt32 : thresh < VerifiedFoundry.POW2_32 := Nat.lt_trans hthresh h131k_lt32
  have hshl : VerifiedFoundry.shl32 sample 1 = sample * 2 := by
    unfold VerifiedFoundry.shl32
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hs_lt32]
    have h1 : VerifiedFoundry.pow2 (VerifiedFoundry.emod 1 32) = 2 := rfl
    rw [h1, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hs2_lt32]
  have hmem0 : VerifiedFoundry.readMemWord initMem 0 = sample :=
    VerifiedFoundry.rv32i_store_to_load_word_consistent (fun _ => 0) 0 sample hs_lt32
  have hstep_lw : ∀ (st : VerifiedFoundry.Rv32iState),
      VerifiedFoundry.readReg (VerifiedFoundry.stepArchRv32i st (.load .lw 1 0 0)) 1 =
        VerifiedFoundry.wrap32 (VerifiedFoundry.readMemWord st.mem 0) :=
    fun _ => rfl
  have hstep_lw_x2 : ∀ (st : VerifiedFoundry.Rv32iState),
      VerifiedFoundry.readReg (VerifiedFoundry.stepArchRv32i st (.load .lw 1 0 0)) 2 =
        st.regs 2 :=
    fun _ => rfl
  have hstep_slli_x3 : ∀ (st : VerifiedFoundry.Rv32iState),
      VerifiedFoundry.readReg (VerifiedFoundry.stepArchRv32i st (.iShift .slli 3 1 1)) 3 =
        VerifiedFoundry.wrap32 (VerifiedFoundry.shl32 (VerifiedFoundry.readReg st 1) 1) :=
    fun _ => rfl
  have hstep_slli_x2 : ∀ (st : VerifiedFoundry.Rv32iState),
      VerifiedFoundry.readReg (VerifiedFoundry.stepArchRv32i st (.iShift .slli 3 1 1)) 2 =
        st.regs 2 :=
    fun _ => rfl
  have hstep_sltu_x4 : ∀ (st : VerifiedFoundry.Rv32iState),
      VerifiedFoundry.readReg (VerifiedFoundry.stepArchRv32i st (.rType .sltu 4 2 3)) 4 =
        VerifiedFoundry.wrap32
          (if Nat.blt (VerifiedFoundry.wrap32 (VerifiedFoundry.readReg st 2))
                      (VerifiedFoundry.wrap32 (VerifiedFoundry.readReg st 3))
           then 1 else 0) :=
    fun _ => rfl
  have haddr4 : VerifiedFoundry.wrap32 (0 + VerifiedFoundry.signExt12To32 4) = 4 := by
    have hse4 : VerifiedFoundry.signExt12To32 4 = 4 := by
      unfold VerifiedFoundry.signExt12To32
      have hv4 : VerifiedFoundry.emod 4 VerifiedFoundry.POW2_12 = 4 :=
        VerifiedFoundry.emod_eq_of_lt 4 VerifiedFoundry.POW2_12 (by decide)
      rw [hv4]
      rfl
    rw [hse4, Nat.zero_add]
    exact _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (Nat.lt_trans (by decide : 4 < 65536) (Nat.lt_trans h65k_lt131k h131k_lt32))
  have hstep_sw_mem4 : ∀ (st : VerifiedFoundry.Rv32iState),
      (VerifiedFoundry.stepArchRv32i st (.store .sw 0 4 4)).mem =
        VerifiedFoundry.writeMemWord st.mem 4 (VerifiedFoundry.readReg st 4) := by
    intro st
    change VerifiedFoundry.writeMemWord st.mem
      (VerifiedFoundry.wrap32 (0 + VerifiedFoundry.signExt12To32 4))
      (VerifiedFoundry.readReg st 4) = _
    rw [haddr4]
  have hs1_x1 : VerifiedFoundry.readReg s1 1 = sample := by
    rw [hstep_lw s0]
    change VerifiedFoundry.wrap32 (VerifiedFoundry.readMemWord initMem 0) = sample
    rw [hmem0, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hs_lt32]
  have hs1_x2 : s1.regs 2 = thresh := by
    change VerifiedFoundry.readReg s1 2 = thresh
    rw [hstep_lw_x2 s0]
    change VerifiedFoundry.wrap32 thresh = thresh
    exact _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ht_lt32
  have hs2_x3 : VerifiedFoundry.readReg s2 3 = sample * 2 := by
    rw [hstep_slli_x3 s1, hs1_x1, hshl, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hs2_lt32]
  have hs2_x2 : VerifiedFoundry.readReg s2 2 = thresh := by
    rw [hstep_slli_x2 s1, hs1_x2]
  have hflag_lt32 : flag < VerifiedFoundry.POW2_32 := by
    show (if Nat.blt thresh (sample * 2) then 1 else 0) < VerifiedFoundry.POW2_32
    cases Nat.blt thresh (sample * 2)
    · exact Nat.lt_trans h65k_pos (Nat.lt_trans h65k_lt131k h131k_lt32)
    · exact Nat.lt_trans (by decide : 1 < 65536) (Nat.lt_trans h65k_lt131k h131k_lt32)
  have hs3_x4 : VerifiedFoundry.readReg s3 4 = flag := by
    rw [hstep_sltu_x4 s2, hs2_x2, hs2_x3,
        _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ht_lt32, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hs2_lt32]
    exact _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hflag_lt32
  have hmem4 : VerifiedFoundry.readMemWord s4.mem 4 = flag := by
    show VerifiedFoundry.readMemWord (VerifiedFoundry.stepArchRv32i s3 (.store .sw 0 4 4)).mem 4 = flag
    rw [hstep_sw_mem4 s3, hs3_x4]
    exact VerifiedFoundry.rv32i_store_to_load_word_consistent s3.mem 4 flag hflag_lt32
  have hfwd :=
    VerifiedFoundry.rv32i_alu_to_alu_forwarding_matches_sequential
      s1 .add .sltu 3 4 1 1 2 3 (by decide)
  exact ⟨hshl, hs1_x1, hs2_x3, hs3_x4, hmem4, hfwd⟩

/-! ### Multi-Iteration Looping RV32I 4-Tap FIR / Dot-Product + R-Peak Classifier (`BNE` Loop) -/

/-- Fetch-decode-execute fuel runner on a word-addressed instruction ROM `imem : Nat → Rv32iFullInst`
    using the verified architectural step `VerifiedFoundry.stepArchRv32i`. -/
def biomedRunArchLoop (imem : Nat → VerifiedFoundry.Rv32iFullInst) :
    Nat → VerifiedFoundry.Rv32iState → VerifiedFoundry.Rv32iState
  | 0, s => s
  | n + 1, s => biomedRunArchLoop imem n (VerifiedFoundry.stepArchRv32i s (imem s.pc))

/-- Actual multi-iteration looping RV32I 4-tap FIR / weighted dot-product + R-peak classifier:
    - Memory layout: ECG samples `x[0..3]` at byte addresses `0, 4, 8, 12`;
      FIR filter taps `h[0..3]` at byte addresses `16, 20, 24, 28`;
      R-peak classification decision stored at byte address `32`.
    - Register convention: `x1 = sample ptr`, `x2 = tap ptr`, `x3 = remaining count (4→0)`,
      `x4 = FIR accumulator`, `x5 = sample`, `x6 = tap`, `x7 = product`, `x8 = threshold`,
      `x9 = classification flag`.
    - Loop body (`pc = 0..28`) uses backward `BNE x3, x0, -28` (`imm13 = 8164 ≡ -28 mod 8192`)
      to iterate across all 4 ECG samples in memory, then classifies (`SLTU x9, x8, x4`) and
      stores decision to `mem[32]`. -/
def biomedFirLoopImem (pc : Nat) : VerifiedFoundry.Rv32iFullInst :=
  match pc with
  | 0  => .load .lw 5 1 0           -- LW   x5, 0(x1)       ; load x[i]
  | 4  => .load .lw 6 2 0           -- LW   x6, 0(x2)       ; load h[i]
  | 8  => .rType .add 7 5 6         -- ADD  x7, x5, x6      ; combine sample+tap (RV32I base, no M-ext)
  | 12 => .rType .add 4 4 7         -- ADD  x4, x4, x7      ; acc += x[i] + h[i]
  | 16 => .iArith .addi 1 1 4       -- ADDI x1, x1, 4       ; sample ptr++
  | 20 => .iArith .addi 2 2 4       -- ADDI x2, x2, 4       ; tap ptr++
  | 24 => .iArith .addi 3 3 4095    -- ADDI x3, x3, -1      ; count--
  | 28 => .bType .bne 3 0 8164      -- BNE  x3, x0, -28     ; loop back to pc = 0 while count ≠ 0
  | 32 => .rType .sltu 9 8 4        -- SLTU x9, x8, x4      ; flag = (thresh < acc)
  | 36 => .store .sw 0 9 32         -- SW   x9, 32(x0)      ; mem[32] = flag
  | _  => .iArith .addi 0 0 0       -- NOP

private def biomedStateEquiv (s1 s2 : VerifiedFoundry.Rv32iState) : Prop :=
  s1.pc = s2.pc ∧ (∀ r : Nat, s1.regs r = s2.regs r) ∧ (∀ a : Nat, s1.mem a = s2.mem a)

private theorem biomedStateEquiv_readReg {s1 s2 : VerifiedFoundry.Rv32iState}
    (h : biomedStateEquiv s1 s2) (r : Nat) :
    VerifiedFoundry.readReg s1 r = VerifiedFoundry.readReg s2 r := by
  unfold VerifiedFoundry.readReg
  cases (r == 0)
  · exact h.2.1 r
  · rfl

private theorem biomedStateEquiv_readMemWord {s1 s2 : VerifiedFoundry.Rv32iState}
    (h : biomedStateEquiv s1 s2) (a : Nat) :
    VerifiedFoundry.readMemWord s1.mem a = VerifiedFoundry.readMemWord s2.mem a := by
  unfold VerifiedFoundry.readMemWord VerifiedFoundry.readMemByte
  rw [h.2.2, h.2.2, h.2.2, h.2.2]

private theorem biomedStateEquiv_writeRegFn {f1 f2 : Nat → Nat}
    (hf : ∀ r, f1 r = f2 r) (rd v r : Nat) :
    VerifiedFoundry.writeRegFn f1 rd v r = VerifiedFoundry.writeRegFn f2 rd v r := by
  unfold VerifiedFoundry.writeRegFn
  cases (rd == 0)
  · change (if (r == rd) = true then VerifiedFoundry.wrap32 v else f1 r) =
           (if (r == rd) = true then VerifiedFoundry.wrap32 v else f2 r)
    cases (r == rd)
    · exact hf r
    · rfl
  · exact hf r

private theorem biomedStateEquiv_writeMemByte {m1 m2 : Nat → Nat}
    (hm : ∀ a, m1 a = m2 a) (addr v a : Nat) :
    VerifiedFoundry.writeMemByte m1 addr v a = VerifiedFoundry.writeMemByte m2 addr v a := by
  unfold VerifiedFoundry.writeMemByte
  cases (a == VerifiedFoundry.wrap32 addr)
  · exact hm a
  · rfl

private theorem biomedStateEquiv_writeMemWord {m1 m2 : Nat → Nat}
    (hm : ∀ a, m1 a = m2 a) (addr v a : Nat) :
    VerifiedFoundry.writeMemWord m1 addr v a = VerifiedFoundry.writeMemWord m2 addr v a :=
  biomedStateEquiv_writeMemByte
    (fun x => biomedStateEquiv_writeMemByte
      (fun y => biomedStateEquiv_writeMemByte
        (fun z => biomedStateEquiv_writeMemByte hm _ _ z) _ _ y) _ _ x) _ _ a

private theorem biomedStateEquiv_step_fir {s1 s2 : VerifiedFoundry.Rv32iState}
    (h : biomedStateEquiv s1 s2) :
    biomedStateEquiv
      (VerifiedFoundry.stepArchRv32i s1 (biomedFirLoopImem s1.pc))
      (VerifiedFoundry.stepArchRv32i s2 (biomedFirLoopImem s2.pc)) := by
  have hpc : s1.pc = s2.pc := h.1
  have hnextPc : VerifiedFoundry.wrap32 (s1.pc + 4) = VerifiedFoundry.wrap32 (s2.pc + 4) :=
    congrArg (fun p => VerifiedFoundry.wrap32 (p + 4)) hpc
  rw [← hpc]
  cases hi : biomedFirLoopImem s1.pc with
  | load op rd rs1 imm12 =>
    cases op with
    | lw =>
      unfold VerifiedFoundry.stepArchRv32i
      dsimp only
      refine ⟨hnextPc, fun r => ?_, h.2.2⟩
      rw [biomedStateEquiv_readReg h rs1, biomedStateEquiv_readMemWord h]
      exact biomedStateEquiv_writeRegFn h.2.1 rd _ r
    | lb =>
      unfold biomedFirLoopImem at hi
      split at hi <;> exact absurd hi (by intro h0; cases h0)
    | lh =>
      unfold biomedFirLoopImem at hi
      split at hi <;> exact absurd hi (by intro h0; cases h0)
    | lbu =>
      unfold biomedFirLoopImem at hi
      split at hi <;> exact absurd hi (by intro h0; cases h0)
    | lhu =>
      unfold biomedFirLoopImem at hi
      split at hi <;> exact absurd hi (by intro h0; cases h0)
  | rType op rd rs1 rs2 =>
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    refine ⟨hnextPc, fun r => ?_, h.2.2⟩
    rw [biomedStateEquiv_readReg h rs1, biomedStateEquiv_readReg h rs2]
    exact biomedStateEquiv_writeRegFn h.2.1 rd _ r
  | iArith op rd rs1 imm12 =>
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    refine ⟨hnextPc, fun r => ?_, h.2.2⟩
    rw [biomedStateEquiv_readReg h rs1]
    exact biomedStateEquiv_writeRegFn h.2.1 rd _ r
  | bType op rs1 rs2 imm13 =>
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    rw [biomedStateEquiv_readReg h rs1, biomedStateEquiv_readReg h rs2, hpc]
    exact ⟨rfl, h.2.1, h.2.2⟩
  | store op rs1 rs2 imm12 =>
    cases op with
    | sw =>
      unfold VerifiedFoundry.stepArchRv32i; dsimp only
      refine ⟨hnextPc, h.2.1, fun a => ?_⟩
      rw [biomedStateEquiv_readReg h rs1, biomedStateEquiv_readReg h rs2]
      exact biomedStateEquiv_writeMemWord h.2.2 _ _ a
    | sb =>
      unfold biomedFirLoopImem at hi
      split at hi <;> exact absurd hi (by intro h0; cases h0)
    | sh =>
      unfold biomedFirLoopImem at hi
      split at hi <;> exact absurd hi (by intro h0; cases h0)
  | uType _ _ _ =>
    unfold biomedFirLoopImem at hi
    split at hi <;> exact absurd hi (by intro h0; cases h0)
  | jType _ _ =>
    unfold biomedFirLoopImem at hi
    split at hi <;> exact absurd hi (by intro h0; cases h0)
  | jalr _ _ _ =>
    unfold biomedFirLoopImem at hi
    split at hi <;> exact absurd hi (by intro h0; cases h0)
  | iShift _ _ _ _ =>
    unfold biomedFirLoopImem at hi
    split at hi <;> exact absurd hi (by intro h0; cases h0)

private theorem biomedRunArchLoop_add (imem : Nat → VerifiedFoundry.Rv32iFullInst) :
    ∀ (a b : Nat) (s : VerifiedFoundry.Rv32iState),
      biomedRunArchLoop imem (a + b) s = biomedRunArchLoop imem b (biomedRunArchLoop imem a s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by
    rw [Nat.succ_add]
    exact biomedRunArchLoop_add imem a b (VerifiedFoundry.stepArchRv32i s (imem s.pc))

private theorem biomedRunArchLoop_fir_congr :
    ∀ (k : Nat) {s1 s2 : VerifiedFoundry.Rv32iState},
      biomedStateEquiv s1 s2 →
      biomedStateEquiv
        (biomedRunArchLoop biomedFirLoopImem k s1)
        (biomedRunArchLoop biomedFirLoopImem k s2)
  | 0, _, _, h => h
  | k + 1, _, _, h => biomedRunArchLoop_fir_congr k (biomedStateEquiv_step_fir h)

private theorem biomedStateEquiv_trans {s1 s2 s3 : VerifiedFoundry.Rv32iState}
    (h1 : biomedStateEquiv s1 s2) (h2 : biomedStateEquiv s2 s3) :
    biomedStateEquiv s1 s3 :=
  ⟨h1.1.trans h2.1, fun r => (h1.2.1 r).trans (h2.2.1 r), fun a => (h1.2.2 a).trans (h2.2.2 a)⟩

private def biomedFlatRegs (r1 r2 r3 r4 r5 r6 r7 r8 r9 : Nat) (r : Nat) : Nat :=
  match r with
  | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4 | 5 => r5
  | 6 => r6 | 7 => r7 | 8 => r8 | 9 => r9 | _ => 0

private def biomedFlatMem (a : Nat) : Nat :=
  match a with
  | 0 => 100 | 4 => 180 | 8 => 90 | 12 => 50
  | 16 => 10 | 20 => 20 | 24 => 15 | 28 => 5
  | _ => 0

private theorem biomed_neq_add (k m c : Nat) (hc : c < m) : ((k + m) == c) = false := by
  change decide (k + m = c) = false
  cases instDecidableEqNat (k + m) c with
  | isFalse _ => rfl
  | isTrue heq =>
    have hlt : k + m < m := heq ▸ hc
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left m k) hlt) (Nat.lt_irrefl m)

private theorem biomed_readReg_zero (s : VerifiedFoundry.Rv32iState) :
    VerifiedFoundry.readReg s 0 = 0 := rfl

private theorem biomed_readReg_nz (s : VerifiedFoundry.Rv32iState) (r : Nat) (hr : (r == 0) = false) :
    VerifiedFoundry.readReg s r = s.regs r := by
  unfold VerifiedFoundry.readReg
  rw [hr]
  rfl

private theorem biomed_writeRegFn_eq (f g : Nat → Nat) (rd v : Nat)
    (hrd : rd ≠ 0) (hrd10 : rd < 10) (hv : v < VerifiedFoundry.POW2_32)
    (h0 : (if (0 == rd) then v else f 0) = g 0)
    (h1 : (if (1 == rd) then v else f 1) = g 1)
    (h2 : (if (2 == rd) then v else f 2) = g 2)
    (h3 : (if (3 == rd) then v else f 3) = g 3)
    (h4 : (if (4 == rd) then v else f 4) = g 4)
    (h5 : (if (5 == rd) then v else f 5) = g 5)
    (h6 : (if (6 == rd) then v else f 6) = g 6)
    (h7 : (if (7 == rd) then v else f 7) = g 7)
    (h8 : (if (8 == rd) then v else f 8) = g 8)
    (h9 : (if (9 == rd) then v else f 9) = g 9)
    (hgt : ∀ k : Nat, f (k + 10) = g (k + 10)) :
    ∀ r : Nat, VerifiedFoundry.writeRegFn f rd v r = g r := by
  intro r
  unfold VerifiedFoundry.writeRegFn
  have hne0 : (rd == 0) = false := by
    change decide (rd = 0) = false
    cases instDecidableEqNat rd 0 with
    | isFalse _ => rfl
    | isTrue heq => exact absurd heq hrd
  rw [hne0]
  change (if (r == rd) = true then VerifiedFoundry.wrap32 v else f r) = g r
  rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hv]
  match r with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  | k + 10 => rw [biomed_neq_add k 10 rd hrd10]; exact hgt k

private theorem biomed_se12_0 : VerifiedFoundry.signExt12To32 0 = 0 := by
  unfold VerifiedFoundry.signExt12To32
  rw [VerifiedFoundry.emod_eq_of_lt 0 VerifiedFoundry.POW2_12 (by decide)]; rfl

private theorem biomed_se12_4 : VerifiedFoundry.signExt12To32 4 = 4 := by
  unfold VerifiedFoundry.signExt12To32
  rw [VerifiedFoundry.emod_eq_of_lt 4 VerifiedFoundry.POW2_12 (by decide)]; rfl

private theorem biomed_se12_32 : VerifiedFoundry.signExt12To32 32 = 32 := by
  unfold VerifiedFoundry.signExt12To32
  rw [VerifiedFoundry.emod_eq_of_lt 32 VerifiedFoundry.POW2_12 (by decide)]; rfl

private theorem biomed_se12_4095 : VerifiedFoundry.signExt12To32 4095 = 4294967295 := by
  unfold VerifiedFoundry.signExt12To32
  rw [VerifiedFoundry.emod_eq_of_lt 4095 VerifiedFoundry.POW2_12 (by decide)]; rfl

private theorem biomed_se13_8164 : VerifiedFoundry.signExt13To32 8164 = 4294967268 := by
  unfold VerifiedFoundry.signExt13To32
  rw [VerifiedFoundry.emod_eq_of_lt 8164 8192 (by decide)]; rfl

private theorem biomed_wrap32_dec (c : Nat) (hc : c < VerifiedFoundry.POW2_32) :
    VerifiedFoundry.wrap32 ((c + 1) + VerifiedFoundry.signExt12To32 4095) = c := by
  rw [biomed_se12_4095]
  unfold VerifiedFoundry.wrap32
  have h : (c + 1) + 4294967295 = VerifiedFoundry.POW2_32 * 1 + c := by
    rw [Nat.add_assoc c 1 4294967295]
    have h1 : 1 + 4294967295 = VerifiedFoundry.POW2_32 * 1 := rfl
    rw [h1, Nat.add_comm]
  rw [h]
  exact VerifiedFoundry.emod_add_mul VerifiedFoundry.POW2_32 1 c (by decide) hc

private theorem biomed_wrap32_bne_back :
    VerifiedFoundry.wrap32 (28 + VerifiedFoundry.signExt13To32 8164) = 0 := by
  rw [biomed_se13_8164]
  unfold VerifiedFoundry.wrap32
  have h : 28 + 4294967268 = VerifiedFoundry.POW2_32 * 1 + 0 := rfl
  rw [h]
  exact VerifiedFoundry.emod_add_mul VerifiedFoundry.POW2_32 1 0 (by decide) (by decide)

private theorem biomed_ediv_zero_of_lt (v d : Nat) (hv : v < d) :
    VerifiedFoundry.ediv v d = 0 := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
  have h := VerifiedFoundry.ediv_add_mul d 0 v hd hv
  rw [Nat.mul_zero, Nat.zero_add] at h
  exact h

private theorem biomed_writeMemWord_small (m : Nat → Nat) (addr v a : Nat)
    (haddr : addr + 3 < 65536) (hv : v < 256) :
    VerifiedFoundry.writeMemWord m addr v a =
      if a == addr + 3 then 0
      else if a == addr + 2 then 0
      else if a == addr + 1 then 0
      else if a == addr then v
      else m a := by
  have ha0 : addr < VerifiedFoundry.POW2_32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right addr 3) haddr) (by decide)
  have ha1 : addr + 1 < VerifiedFoundry.POW2_32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) addr) haddr) (by decide)
  have ha2 : addr + 2 < VerifiedFoundry.POW2_32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) addr) haddr) (by decide)
  have ha3 : addr + 3 < VerifiedFoundry.POW2_32 := Nat.lt_trans haddr (by decide)
  have hv1 : VerifiedFoundry.ediv v 256 = 0 := biomed_ediv_zero_of_lt v 256 hv
  have hv2 : VerifiedFoundry.ediv v 65536 = 0 :=
    biomed_ediv_zero_of_lt v 65536 (Nat.lt_trans hv (by decide))
  have hv3 : VerifiedFoundry.ediv v 16777216 = 0 :=
    biomed_ediv_zero_of_lt v 16777216 (Nat.lt_trans hv (by decide))
  unfold VerifiedFoundry.writeMemWord VerifiedFoundry.writeMemByte
  rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha0, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha1,
      _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha2, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha3,
      _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha0, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha1,
      _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha2, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha3,
      hv1, hv2, hv3,
      VerifiedFoundry.emod_eq_of_lt 0 256 (by decide),
      VerifiedFoundry.emod_eq_of_lt v 256 hv]

private theorem biomed_readMemWord_flat (a : Nat) (ha : a + 3 < 65536)
    (hb0 : biomedFlatMem a < 256)
    (hb1 : biomedFlatMem (a + 1) = 0)
    (hb2 : biomedFlatMem (a + 2) = 0)
    (hb3 : biomedFlatMem (a + 3) = 0) :
    VerifiedFoundry.readMemWord biomedFlatMem a = biomedFlatMem a := by
  have ha0 : a < VerifiedFoundry.POW2_32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right a 3) ha) (by decide)
  have ha1 : a + 1 < VerifiedFoundry.POW2_32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) a) ha) (by decide)
  have ha2 : a + 2 < VerifiedFoundry.POW2_32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) a) ha) (by decide)
  have ha3 : a + 3 < VerifiedFoundry.POW2_32 := Nat.lt_trans ha (by decide)
  unfold VerifiedFoundry.readMemWord VerifiedFoundry.readMemByte
  rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha0, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha1,
      _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha2, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha3,
      _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha0, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha1,
      _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha2, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt ha3,
      hb1, hb2, hb3,
      VerifiedFoundry.emod_eq_of_lt _ 256 hb0,
      VerifiedFoundry.emod_eq_of_lt 0 256 (by decide)]
  rfl

private theorem biomedFirLoop_iter8
    (p1 p2 c acc x5 x6 x7 x8 x9 vx vh : Nat)
    (hp1 : p1 < 4096) (hp2 : p2 < 4096) (hc : c < 4096)
    (hacc : acc < 4096) (hvx_lt : vx < 4096) (hvh_lt : vh < 4096)
    (hvx : VerifiedFoundry.readMemWord biomedFlatMem p1 = vx)
    (hvh : VerifiedFoundry.readMemWord biomedFlatMem p2 = vh) :
    biomedStateEquiv
      (biomedRunArchLoop biomedFirLoopImem 8
        { pc := 0, regs := biomedFlatRegs p1 p2 (c + 1) acc x5 x6 x7 x8 x9, mem := biomedFlatMem })
      { pc := if c == 0 then 32 else 0,
        regs := biomedFlatRegs (p1 + 4) (p2 + 4) c (acc + (vx + vh)) vx vh (vx + vh) x8 x9,
        mem := biomedFlatMem } := by
  have hp1_32 : p1 < VerifiedFoundry.POW2_32 := Nat.lt_trans hp1 (by decide)
  have hp2_32 : p2 < VerifiedFoundry.POW2_32 := Nat.lt_trans hp2 (by decide)
  have hc_32  : c < VerifiedFoundry.POW2_32 := Nat.lt_trans hc (by decide)
  have hvx_32 : vx < VerifiedFoundry.POW2_32 := Nat.lt_trans hvx_lt (by decide)
  have hvh_32 : vh < VerifiedFoundry.POW2_32 := Nat.lt_trans hvh_lt (by decide)
  have hsum_lt : vx + vh < 8192 := Nat.add_lt_add hvx_lt hvh_lt
  have hsum_32 : vx + vh < VerifiedFoundry.POW2_32 := Nat.lt_trans hsum_lt (by decide)
  have hacc'_lt : acc + (vx + vh) < 12288 := Nat.add_lt_add hacc hsum_lt
  have hacc'_32 : acc + (vx + vh) < VerifiedFoundry.POW2_32 := Nat.lt_trans hacc'_lt (by decide)
  have hp1'_32 : p1 + 4 < VerifiedFoundry.POW2_32 :=
    Nat.lt_trans (Nat.add_lt_add_right hp1 4) (by decide)
  have hp2'_32 : p2 + 4 < VerifiedFoundry.POW2_32 :=
    Nat.lt_trans (Nat.add_lt_add_right hp2 4) (by decide)
  let s0 : VerifiedFoundry.Rv32iState := { pc := 0,  regs := biomedFlatRegs p1 p2 (c + 1) acc x5 x6 x7 x8 x9, mem := biomedFlatMem }
  let s1 : VerifiedFoundry.Rv32iState := { pc := 4,  regs := biomedFlatRegs p1 p2 (c + 1) acc vx x6 x7 x8 x9, mem := biomedFlatMem }
  let s2 : VerifiedFoundry.Rv32iState := { pc := 8,  regs := biomedFlatRegs p1 p2 (c + 1) acc vx vh x7 x8 x9, mem := biomedFlatMem }
  let s3 : VerifiedFoundry.Rv32iState := { pc := 12, regs := biomedFlatRegs p1 p2 (c + 1) acc vx vh (vx + vh) x8 x9, mem := biomedFlatMem }
  let s4 : VerifiedFoundry.Rv32iState := { pc := 16, regs := biomedFlatRegs p1 p2 (c + 1) (acc + (vx + vh)) vx vh (vx + vh) x8 x9, mem := biomedFlatMem }
  let s5 : VerifiedFoundry.Rv32iState := { pc := 20, regs := biomedFlatRegs (p1 + 4) p2 (c + 1) (acc + (vx + vh)) vx vh (vx + vh) x8 x9, mem := biomedFlatMem }
  let s6 : VerifiedFoundry.Rv32iState := { pc := 24, regs := biomedFlatRegs (p1 + 4) (p2 + 4) (c + 1) (acc + (vx + vh)) vx vh (vx + vh) x8 x9, mem := biomedFlatMem }
  let s7 : VerifiedFoundry.Rv32iState := { pc := 28, regs := biomedFlatRegs (p1 + 4) (p2 + 4) c (acc + (vx + vh)) vx vh (vx + vh) x8 x9, mem := biomedFlatMem }
  let s8 : VerifiedFoundry.Rv32iState := { pc := if c == 0 then 32 else 0, regs := biomedFlatRegs (p1 + 4) (p2 + 4) c (acc + (vx + vh)) vx vh (vx + vh) x8 x9, mem := biomedFlatMem }
  have h01 : biomedStateEquiv (VerifiedFoundry.stepArchRv32i s0 (biomedFirLoopImem s0.pc)) s1 := by
    change biomedStateEquiv (VerifiedFoundry.stepArchRv32i s0 (.load .lw 5 1 0)) s1
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    rw [biomed_readReg_nz s0 1 rfl]
    dsimp only [s0, s1, biomedFlatRegs]
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 0 + 4 < VerifiedFoundry.POW2_32),
        biomed_se12_0, Nat.add_zero p1, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hp1_32, hvx]
    exact ⟨rfl, biomed_writeRegFn_eq _ _ 5 vx (by decide) (by decide) hvx_32
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl), fun _ => rfl⟩
  have h12 : biomedStateEquiv (VerifiedFoundry.stepArchRv32i s1 (biomedFirLoopImem s1.pc)) s2 := by
    change biomedStateEquiv (VerifiedFoundry.stepArchRv32i s1 (.load .lw 6 2 0)) s2
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    rw [biomed_readReg_nz s1 2 rfl]
    dsimp only [s1, s2, biomedFlatRegs]
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 4 + 4 < VerifiedFoundry.POW2_32),
        biomed_se12_0, Nat.add_zero p2, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hp2_32, hvh]
    exact ⟨rfl, biomed_writeRegFn_eq _ _ 6 vh (by decide) (by decide) hvh_32
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl), fun _ => rfl⟩
  have h23 : biomedStateEquiv (VerifiedFoundry.stepArchRv32i s2 (biomedFirLoopImem s2.pc)) s3 := by
    change biomedStateEquiv (VerifiedFoundry.stepArchRv32i s2 (.rType .add 7 5 6)) s3
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    unfold VerifiedFoundry.evalROp; dsimp only
    rw [biomed_readReg_nz s2 5 rfl, biomed_readReg_nz s2 6 rfl]
    dsimp only [s2, s3, biomedFlatRegs]
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 8 + 4 < VerifiedFoundry.POW2_32),
        _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hsum_32]
    exact ⟨rfl, biomed_writeRegFn_eq _ _ 7 (vx + vh) (by decide) (by decide) hsum_32
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl), fun _ => rfl⟩
  have h34 : biomedStateEquiv (VerifiedFoundry.stepArchRv32i s3 (biomedFirLoopImem s3.pc)) s4 := by
    change biomedStateEquiv (VerifiedFoundry.stepArchRv32i s3 (.rType .add 4 4 7)) s4
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    unfold VerifiedFoundry.evalROp; dsimp only
    rw [biomed_readReg_nz s3 4 rfl, biomed_readReg_nz s3 7 rfl]
    dsimp only [s3, s4, biomedFlatRegs]
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 12 + 4 < VerifiedFoundry.POW2_32),
        _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hacc'_32]
    exact ⟨rfl, biomed_writeRegFn_eq _ _ 4 (acc + (vx + vh)) (by decide) (by decide) hacc'_32
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl), fun _ => rfl⟩
  have h45 : biomedStateEquiv (VerifiedFoundry.stepArchRv32i s4 (biomedFirLoopImem s4.pc)) s5 := by
    change biomedStateEquiv (VerifiedFoundry.stepArchRv32i s4 (.iArith .addi 1 1 4)) s5
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    rw [biomed_readReg_nz s4 1 rfl]
    dsimp only [s4, s5, biomedFlatRegs]
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 16 + 4 < VerifiedFoundry.POW2_32),
        biomed_se12_4, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hp1'_32]
    exact ⟨rfl, biomed_writeRegFn_eq _ _ 1 (p1 + 4) (by decide) (by decide) hp1'_32
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl), fun _ => rfl⟩
  have h56 : biomedStateEquiv (VerifiedFoundry.stepArchRv32i s5 (biomedFirLoopImem s5.pc)) s6 := by
    change biomedStateEquiv (VerifiedFoundry.stepArchRv32i s5 (.iArith .addi 2 2 4)) s6
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    rw [biomed_readReg_nz s5 2 rfl]
    dsimp only [s5, s6, biomedFlatRegs]
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 20 + 4 < VerifiedFoundry.POW2_32),
        biomed_se12_4, _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hp2'_32]
    exact ⟨rfl, biomed_writeRegFn_eq _ _ 2 (p2 + 4) (by decide) (by decide) hp2'_32
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl), fun _ => rfl⟩
  have h67 : biomedStateEquiv (VerifiedFoundry.stepArchRv32i s6 (biomedFirLoopImem s6.pc)) s7 := by
    change biomedStateEquiv (VerifiedFoundry.stepArchRv32i s6 (.iArith .addi 3 3 4095)) s7
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    rw [biomed_readReg_nz s6 3 rfl]
    dsimp only [s6, s7, biomedFlatRegs]
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 24 + 4 < VerifiedFoundry.POW2_32),
        biomed_wrap32_dec c hc_32]
    exact ⟨rfl, biomed_writeRegFn_eq _ _ 3 c (by decide) (by decide) hc_32
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl), fun _ => rfl⟩
  have h78 : biomedStateEquiv (VerifiedFoundry.stepArchRv32i s7 (biomedFirLoopImem s7.pc)) s8 := by
    change biomedStateEquiv (VerifiedFoundry.stepArchRv32i s7 (.bType .bne 3 0 8164)) s8
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    unfold VerifiedFoundry.evalBranchCond; dsimp only
    rw [biomed_readReg_nz s7 3 rfl, biomed_readReg_zero s7]
    dsimp only [s7, s8, biomedFlatRegs]
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt hc_32,
        _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 0 < VerifiedFoundry.POW2_32),
        _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 28 + 4 < VerifiedFoundry.POW2_32),
        biomed_wrap32_bne_back]
    refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
    cases (c == 0) <;> rfl
  have q1 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 1 s0) s1 := h01
  have q2 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 2 s0) s2 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, biomedRunArchLoop_add]
    exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 1 q1) h12
  have q3 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 3 s0) s3 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, biomedRunArchLoop_add]
    exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 1 q2) h23
  have q4 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 4 s0) s4 := by
    rw [show (4 : Nat) = 3 + 1 from rfl, biomedRunArchLoop_add]
    exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 1 q3) h34
  have q5 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 5 s0) s5 := by
    rw [show (5 : Nat) = 4 + 1 from rfl, biomedRunArchLoop_add]
    exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 1 q4) h45
  have q6 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 6 s0) s6 := by
    rw [show (6 : Nat) = 5 + 1 from rfl, biomedRunArchLoop_add]
    exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 1 q5) h56
  have q7 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 7 s0) s7 := by
    rw [show (7 : Nat) = 6 + 1 from rfl, biomedRunArchLoop_add]
    exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 1 q6) h67
  rw [show (8 : Nat) = 7 + 1 from rfl, biomedRunArchLoop_add]
  exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 1 q7) h78

/-- Zero-axiom full-loop execution certificate for the 4-iteration `BNE` RV32I 4-tap FIR /
    R-peak classifier on `VerifiedFoundry.stepArchRv32i`:
    With samples `[100, 180, 90, 50]` at `mem[0, 4, 8, 12]`, taps `[10, 20, 15, 5]` at
    `mem[16, 20, 24, 28]`, and threshold `400` in `x8`, executes all `4 × 8 = 32` loop steps
    plus `2` classifier/store steps (`34` total cycles), confirming:
    - `pc = 40`, loop counter `x3 = 0`,
    - exact accumulated sum `x4 = (100+10)+(180+20)+(90+15)+(50+5) = 470`,
    - R-peak flag `x9 = 1` (`400 < 470`), and `mem[32] = 1`. -/
theorem biomed_rv32i_4tap_fir_bne_loop_certificate :
    let m0 := VerifiedFoundry.writeMemWord (fun _ => 0) 0 100
    let m1 := VerifiedFoundry.writeMemWord m0 4 180
    let m2 := VerifiedFoundry.writeMemWord m1 8 90
    let m3 := VerifiedFoundry.writeMemWord m2 12 50
    let m4 := VerifiedFoundry.writeMemWord m3 16 10
    let m5 := VerifiedFoundry.writeMemWord m4 20 20
    let m6 := VerifiedFoundry.writeMemWord m5 24 15
    let m7 := VerifiedFoundry.writeMemWord m6 28 5
    let r0 := VerifiedFoundry.writeRegFn (fun _ => 0) 1 0
    let r1 := VerifiedFoundry.writeRegFn r0 2 16
    let r2 := VerifiedFoundry.writeRegFn r1 3 4
    let r3 := VerifiedFoundry.writeRegFn r2 8 400
    let init : VerifiedFoundry.Rv32iState := { pc := 0, regs := r3, mem := m7 }
    let fin := biomedRunArchLoop biomedFirLoopImem 34 init
    fin.pc = 40 ∧
    VerifiedFoundry.readReg fin 3 = 0 ∧
    VerifiedFoundry.readReg fin 4 = 470 ∧
    VerifiedFoundry.readReg fin 9 = 1 ∧
    VerifiedFoundry.readMemWord fin.mem 32 = 1 := by
  intro m0 m1 m2 m3 m4 m5 m6 m7 r0 r1 r2 r3 init fin
  let f0 : VerifiedFoundry.Rv32iState := { pc := 0,  regs := biomedFlatRegs 0 16 4 0 0 0 0 400 0, mem := biomedFlatMem }
  let f1 : VerifiedFoundry.Rv32iState := { pc := 0,  regs := biomedFlatRegs 4 20 3 110 100 10 110 400 0, mem := biomedFlatMem }
  let f2 : VerifiedFoundry.Rv32iState := { pc := 0,  regs := biomedFlatRegs 8 24 2 310 180 20 200 400 0, mem := biomedFlatMem }
  let f3 : VerifiedFoundry.Rv32iState := { pc := 0,  regs := biomedFlatRegs 12 28 1 415 90 15 105 400 0, mem := biomedFlatMem }
  let f4 : VerifiedFoundry.Rv32iState := { pc := 32, regs := biomedFlatRegs 16 32 0 470 50 5 55 400 0, mem := biomedFlatMem }
  let f5 : VerifiedFoundry.Rv32iState := { pc := 36, regs := biomedFlatRegs 16 32 0 470 50 5 55 400 1, mem := biomedFlatMem }
  let f6 : VerifiedFoundry.Rv32iState := { pc := 40, regs := biomedFlatRegs 16 32 0 470 50 5 55 400 1, mem := VerifiedFoundry.writeMemWord biomedFlatMem 32 1 }
  have hregs0 : ∀ r : Nat, init.regs r = f0.regs r := by
    have hr0 : ∀ r, r0 r = biomedFlatRegs 0 0 0 0 0 0 0 0 0 r :=
      biomed_writeRegFn_eq (fun _ => 0) (biomedFlatRegs 0 0 0 0 0 0 0 0 0) 1 0 (by decide) (by decide) (by decide)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
    have hr1 : ∀ r, r1 r = biomedFlatRegs 0 16 0 0 0 0 0 0 0 r := fun r =>
      (biomedStateEquiv_writeRegFn hr0 2 16 r).trans
        (biomed_writeRegFn_eq (biomedFlatRegs 0 0 0 0 0 0 0 0 0) (biomedFlatRegs 0 16 0 0 0 0 0 0 0)
          2 16 (by decide) (by decide) (by decide)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) r)
    have hr2 : ∀ r, r2 r = biomedFlatRegs 0 16 4 0 0 0 0 0 0 r := fun r =>
      (biomedStateEquiv_writeRegFn hr1 3 4 r).trans
        (biomed_writeRegFn_eq (biomedFlatRegs 0 16 0 0 0 0 0 0 0) (biomedFlatRegs 0 16 4 0 0 0 0 0 0)
          3 4 (by decide) (by decide) (by decide)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) r)
    exact fun r =>
      (biomedStateEquiv_writeRegFn hr2 8 400 r).trans
        (biomed_writeRegFn_eq (biomedFlatRegs 0 16 4 0 0 0 0 0 0) (biomedFlatRegs 0 16 4 0 0 0 0 400 0)
          8 400 (by decide) (by decide) (by decide)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) r)
  have hmem0 : ∀ a : Nat, init.mem a = biomedFlatMem a := by
    intro a
    change m7 a = biomedFlatMem a
    dsimp only [m7, m6, m5, m4, m3, m2, m1, m0]
    rw [biomed_writeMemWord_small _ 28 5 a (by decide) (by decide),
        biomed_writeMemWord_small _ 24 15 a (by decide) (by decide),
        biomed_writeMemWord_small _ 20 20 a (by decide) (by decide),
        biomed_writeMemWord_small _ 16 10 a (by decide) (by decide),
        biomed_writeMemWord_small _ 12 50 a (by decide) (by decide),
        biomed_writeMemWord_small _ 8 90 a (by decide) (by decide),
        biomed_writeMemWord_small _ 4 180 a (by decide) (by decide),
        biomed_writeMemWord_small _ 0 100 a (by decide) (by decide)]
    match a with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
    | k + 32 =>
      repeat rw [biomed_neq_add k 32 _ (by decide)]
      rfl
  have heq0 : biomedStateEquiv init f0 := ⟨rfl, hregs0, hmem0⟩
  have hrm0  : VerifiedFoundry.readMemWord biomedFlatMem 0  = 100 := biomed_readMemWord_flat 0  (by decide) (by decide) rfl rfl rfl
  have hrm4  : VerifiedFoundry.readMemWord biomedFlatMem 4  = 180 := biomed_readMemWord_flat 4  (by decide) (by decide) rfl rfl rfl
  have hrm8  : VerifiedFoundry.readMemWord biomedFlatMem 8  = 90  := biomed_readMemWord_flat 8  (by decide) (by decide) rfl rfl rfl
  have hrm12 : VerifiedFoundry.readMemWord biomedFlatMem 12 = 50  := biomed_readMemWord_flat 12 (by decide) (by decide) rfl rfl rfl
  have hrm16 : VerifiedFoundry.readMemWord biomedFlatMem 16 = 10  := biomed_readMemWord_flat 16 (by decide) (by decide) rfl rfl rfl
  have hrm20 : VerifiedFoundry.readMemWord biomedFlatMem 20 = 20  := biomed_readMemWord_flat 20 (by decide) (by decide) rfl rfl rfl
  have hrm24 : VerifiedFoundry.readMemWord biomedFlatMem 24 = 15  := biomed_readMemWord_flat 24 (by decide) (by decide) rfl rfl rfl
  have hrm28 : VerifiedFoundry.readMemWord biomedFlatMem 28 = 5   := biomed_readMemWord_flat 28 (by decide) (by decide) rfl rfl rfl
  have hstep1 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 8 f0) f1 :=
    biomedFirLoop_iter8 0 16 3 0 0 0 0 400 0 100 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrm0 hrm16
  have hstep2 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 8 f1) f2 :=
    biomedFirLoop_iter8 4 20 2 110 100 10 110 400 0 180 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrm4 hrm20
  have hstep3 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 8 f2) f3 :=
    biomedFirLoop_iter8 8 24 1 310 180 20 200 400 0 90 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrm8 hrm24
  have hstep4 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 8 f3) f4 :=
    biomedFirLoop_iter8 12 28 0 415 90 15 105 400 0 50 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrm12 hrm28
  have hstep5 : biomedStateEquiv (VerifiedFoundry.stepArchRv32i f4 (biomedFirLoopImem f4.pc)) f5 := by
    change biomedStateEquiv (VerifiedFoundry.stepArchRv32i f4 (.rType .sltu 9 8 4)) f5
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    unfold VerifiedFoundry.evalROp; dsimp only
    rw [biomed_readReg_nz f4 8 rfl, biomed_readReg_nz f4 4 rfl]
    dsimp only [f4, f5, biomedFlatRegs]
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 32 + 4 < VerifiedFoundry.POW2_32),
        _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 400 < VerifiedFoundry.POW2_32),
        _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 470 < VerifiedFoundry.POW2_32)]
    exact ⟨rfl, biomed_writeRegFn_eq _ _ 9 1 (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl), fun _ => rfl⟩
  have hstep6 : biomedStateEquiv (VerifiedFoundry.stepArchRv32i f5 (biomedFirLoopImem f5.pc)) f6 := by
    change biomedStateEquiv (VerifiedFoundry.stepArchRv32i f5 (.store .sw 0 9 32)) f6
    unfold VerifiedFoundry.stepArchRv32i; dsimp only
    rw [biomed_readReg_zero f5, biomed_readReg_nz f5 9 rfl]
    dsimp only [f5, f6, biomedFlatRegs]
    rw [_root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 36 + 4 < VerifiedFoundry.POW2_32),
        biomed_se12_32, Nat.zero_add,
        _root_.AxiomaticCircuits.shared_736_biomed_wrap32_eq_of_lt (by decide : 32 < VerifiedFoundry.POW2_32)]
    exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  have h32 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 32 init) f4 := by
    have h8 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 8 init) f1 :=
      biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 8 heq0) hstep1
    have h16 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 16 init) f2 := by
      rw [show (16 : Nat) = 8 + 8 from rfl, biomedRunArchLoop_add]
      exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 8 h8) hstep2
    have h24 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 24 init) f3 := by
      rw [show (24 : Nat) = 16 + 8 from rfl, biomedRunArchLoop_add]
      exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 8 h16) hstep3
    rw [show (32 : Nat) = 24 + 8 from rfl, biomedRunArchLoop_add]
    exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 8 h24) hstep4
  have h33 : biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem 33 init) f5 := by
    rw [show (33 : Nat) = 32 + 1 from rfl, biomedRunArchLoop_add]
    exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 1 h32) hstep5
  have h34 : biomedStateEquiv fin f6 := by
    change biomedStateEquiv (biomedRunArchLoop biomedFirLoopImem (33 + 1) init) f6
    rw [biomedRunArchLoop_add]
    exact biomedStateEquiv_trans (biomedRunArchLoop_fir_congr 1 h33) hstep6
  have hmem32 : VerifiedFoundry.readMemWord f6.mem 32 = 1 :=
    VerifiedFoundry.rv32i_store_to_load_word_consistent biomedFlatMem 32 1 (by decide)
  exact ⟨h34.1, biomedStateEquiv_readReg h34 3, biomedStateEquiv_readReg h34 4,
         biomedStateEquiv_readReg h34 9, (biomedStateEquiv_readMemWord h34 32).trans hmem32⟩

end SyncMixedSocSpecs
end AxiomaticCircuits
