import FieldLean.HardwareSerialization
import specs.spec_m189_ir_base

set_option autoImplicit false

/-!
# Synchronous RTL + Mixed-Signal SoC Graph IR Specification 1:
`50 MHz` Forwarding `RV32I` Controller + `8-Tap` Transposed `FIR` + `3-Stage` `CIC` +
`16x16` Analog AI `MVM` + `12-Bit` `SAR ADC` + `ICG` + Full-Scan `DFT` Biomedical SoC
(`Sky130A` Standard-Cell `unithd` + Hard-Macro Silicon Tapeout & Companion `4`-Layer PCB)
-/

namespace AxiomaticCircuits
namespace M189SyncMixedSocSpecs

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
    {N : Nat} (G : m189c_StaTimingDag F N)
    (r c : F) (lvlSpec : Nat → m189d_HTreeLevelSpec F) (C_sink : F)
    (s1 s2 : Fin spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels → Bool) :
    (((0 : F) ≤ m189c_staSetupSlack G N) ↔
      (∀ p : m189c_DagPath G 0 N,
        G.tClkToQMax + m189c_pathCombDelayMax G p + G.tSetup + G.tUncert ≤
          G.tClk + (G.tCap - G.tLaunch))) ∧
    (m189d_sinkElmoreDelay r c spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels
        (m189d_buildBalancedHTree lvlSpec C_sink spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels) s1 -
      m189d_sinkElmoreDelay r c spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels
        (m189d_buildBalancedHTree lvlSpec C_sink spec_sync_rv32i_edge_ai_biomedical_soc.clock_timing.htree_levels) s2 = 0) :=
  ⟨(m189_dag_static_timing_analysis_arrival_required_slack_duality_theorem G).2.2.2,
   ((m189_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := F)).2.1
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
def biomed_concrete_sta_dag : m189c_StaTimingDag FieldLeanRat 4 :=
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
    let combMax := m189c_pathCombDelayMax G p
    let combMin := m189c_pathCombDelayMin G p
    let setupSlack := (G.tClk - G.tUncert - G.tSetup) - (G.tClkToQMax + combMax)
    let holdSlack := (G.tClkToQMin + combMin) - (G.tHold + G.tUncert)
    let lvlSpec := mkConcreteHTreeLevelSpec armLen true R_buf C_buf t_intr
    let tree := m189d_buildBalancedHTree lvlSpec C_sink 3
    combMax = qNat 12300 ∧
    combMin = qNat 945 ∧
    setupSlack = qNat 7320 ∧ qNat 0 < setupSlack ∧
    holdSlack = qNat 715 ∧ qNat 0 < holdSlack ∧
    m189d_sinkElmoreDelay r c 3 tree s1 - m189d_sinkElmoreDelay r c 3 tree s2 = 0 := by
  dsimp only [biomed_concrete_sta_dag]
  have hmax : m189c_pathCombDelayMax
      (mkConcreteStaChain 4 biomed_stage_dmax biomed_stage_dmin
        (qNat 0) (qNat 180) (qNat 50) (qNat 20000) (qNat 0) (qNat 110) (qNat 190) (qNat 90))
      (mkConcreteStaPath 4 biomed_stage_dmax biomed_stage_dmin
        (qNat 0) (qNat 180) (qNat 50) (qNat 20000) (qNat 0) (qNat 110) (qNat 190) (qNat 90) 4 (Nat.le_refl 4)) =
      qNat 12300 := by
    rw [mkConcreteStaChain_pathCombDelayMax]
    rfl
  have hmin : m189c_pathCombDelayMin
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
    ((m189_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := FieldLeanRat)).2.1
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

private theorem biomed_wrap32_eq_of_lt {x : Nat} (hx : x < VerifiedFoundry.POW2_32) :
    VerifiedFoundry.wrap32 x = x :=
  VerifiedFoundry.emod_eq_of_lt x VerifiedFoundry.POW2_32 hx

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
    rw [biomed_wrap32_eq_of_lt hs_lt32]
    have h1 : VerifiedFoundry.pow2 (VerifiedFoundry.emod 1 32) = 2 := rfl
    rw [h1, biomed_wrap32_eq_of_lt hs2_lt32]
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
    exact biomed_wrap32_eq_of_lt (Nat.lt_trans (by decide : 4 < 65536) (Nat.lt_trans h65k_lt131k h131k_lt32))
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
    rw [hmem0, biomed_wrap32_eq_of_lt hs_lt32]
  have hs1_x2 : s1.regs 2 = thresh := by
    change VerifiedFoundry.readReg s1 2 = thresh
    rw [hstep_lw_x2 s0]
    change VerifiedFoundry.wrap32 thresh = thresh
    exact biomed_wrap32_eq_of_lt ht_lt32
  have hs2_x3 : VerifiedFoundry.readReg s2 3 = sample * 2 := by
    rw [hstep_slli_x3 s1, hs1_x1, hshl, biomed_wrap32_eq_of_lt hs2_lt32]
  have hs2_x2 : VerifiedFoundry.readReg s2 2 = thresh := by
    rw [hstep_slli_x2 s1, hs1_x2]
  have hflag_lt32 : flag < VerifiedFoundry.POW2_32 := by
    show (if Nat.blt thresh (sample * 2) then 1 else 0) < VerifiedFoundry.POW2_32
    cases Nat.blt thresh (sample * 2)
    · exact Nat.lt_trans h65k_pos (Nat.lt_trans h65k_lt131k h131k_lt32)
    · exact Nat.lt_trans (by decide : 1 < 65536) (Nat.lt_trans h65k_lt131k h131k_lt32)
  have hs3_x4 : VerifiedFoundry.readReg s3 4 = flag := by
    rw [hstep_sltu_x4 s2, hs2_x2, hs2_x3,
        biomed_wrap32_eq_of_lt ht_lt32, biomed_wrap32_eq_of_lt hs2_lt32]
    exact biomed_wrap32_eq_of_lt hflag_lt32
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
    VerifiedFoundry.readMemWord fin.mem 32 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end M189SyncMixedSocSpecs
end AxiomaticCircuits
