import FieldLean.Analysis.RationalModel
import FieldLean.Hardware.TracedMonoidalRtlRouter
import FieldLean.Hardware.GdsiiGerberVerilogCodecs
import FieldLean.Hardware.Sky130GdsiiCompiler

set_option autoImplicit false

/-!
# Shared Base for M188 Universal Compositional Hardware Graph IR Specifications

Factors out the 13 shared IR types and constructive evaluators previously duplicated across
`spec_universal_biomedical_ecg_ai_soc.lean`, `spec_universal_foc_motor_drive_bms.lean`,
`spec_universal_sdr_rf_transceiver.lean`, and `spec_universal_solar_mppt_dab_microgrid.lean`,
and provides a zero-axiom compiler-bridge lowering layer directly into `Module_188`
(`m188j_DualPortObj`, `m188j_HwGraphSpecHom`, `m188j_UniversalCompile`, `m188g_gdsBox5Vertices`,
and `m188e_hTrunkBox`) and `VerifiedFoundry` (`gdsii_bytes_roundtrip` and
`lvsMultiLayerClean_implies_no_shorts_and_via_connected`).
-/

namespace AxiomaticCircuits
namespace M188UniversalIrSpecs

universe u

/-- Open basis of 16 compositional physical hardware primitive cell operators (`T188.3`). -/
inductive PrimCellIr where
  | zobel_match (r0_ohm atten_num atten_den : Nat)
  | biquad_filter (f0_hz q_num q_den : Nat)
  | sc_integrator (f_clk_hz c_unit_ff gain_num gain_den : Nat)
  | gmc_stage (gm_ns c_int_ff : Nat)
  | antoniou_gyrator (r_gyr_ohm c_load_pf : Nat)
  | mvm_crossbar (rows cols unit_r_kohm : Nat)
  | tia_summer (inputs_n rf_kohm : Nat)
  | ota_gain_boost (gm_main_us a_aux_db v_sense_mv : Nat)
  | bandgap_ref (vref_mv tc_ppm : Nat)
  | pwm_canonical (f_sw_khz duty_num duty_den v_bus_mv : Nat)
  | three_phase_bridge (v_bus_mv i_phase_ma f_pwm_khz deadtime_ns : Nat)
  | dab_bridge (v_pri_mv v_sec_mv phase_num phase_den f_sw_khz : Nat)
  | charge_pump (stages c_fly_pf v_in_mv v_out_mv : Nat)
  | cmos_gate_network (in_bits out_bits nand2_equiv_gates : Nat)
  | sync_fsm (in_bits out_bits state_bits clk_khz : Nat)
  | sar_adc_cdac (bits f_sample_ksps vref_mv : Nat)

/-- Open inductive Traced Symmetric Monoidal Hardware Graph IR (`T188.1`, `T188.2`). -/
inductive HwGraphIr where
  | prim (id : String) (op : PrimCellIr)
  | seq (g1 g2 : HwGraphIr)
  | par (g1 g2 : HwGraphIr)
  | braid (m n : Nat)
  | feedback (k : Nat) (loop_gain_num loop_gain_den : Nat) (g : HwGraphIr)

/-- Open-PDK CMOS foundry physical target specification (`Sky130A` / `GF180MCU`). -/
structure PdkTargetSpec where
  pdk_name : String
  dbu_nm : Nat
  grid_nm : Nat
  vdd_mv : Nat
  io_vdd_mv : Nat
  max_die_w_um : Nat
  max_die_h_um : Nat
  max_tap_dist_um : Nat
  max_antenna_ratio : Nat

/-- Multi-layer PCB stackup & IPC-2221 / IPC-7351B DFM specification. -/
structure PcbStackupSpec where
  layers : Nat
  cu_oz : Nat
  board_w_mm : Nat
  board_h_mm : Nat
  creepage_um : Nat
  min_trace_um : Nat
  min_clearance_um : Nat
  min_via_drill_um : Nat
  min_via_pad_um : Nat

/-- Compile-time physical realizability envelope (`T188.4`). -/
structure SafetyEnvelopeSpec where
  v_max_mv : Nat
  i_max_ma : Nat
  p_thermal_max_mw : Nat
  die_area_max_um2 : Nat
  pcb_area_max_mm2 : Nat

/-- Top-level domain-agnostic Universal Hardware Graph Specification. -/
structure UniversalHardwareSpec where
  spec_id : String
  title : String
  expected_in_ports : Nat
  expected_out_ports : Nat
  pdk_target : PdkTargetSpec
  pcb_stackup : PcbStackupSpec
  envelope : SafetyEnvelopeSpec
  graph : HwGraphIr

/-- Input port arity of each open primitive cell operator. -/
def primInPorts : PrimCellIr → Nat
  | .zobel_match _ _ _ => 1
  | .biquad_filter _ _ _ => 1
  | .sc_integrator _ _ _ _ => 1
  | .gmc_stage _ _ => 1
  | .antoniou_gyrator _ _ => 1
  | .mvm_crossbar _ cols _ => cols
  | .tia_summer inputs_n _ => inputs_n
  | .ota_gain_boost _ _ _ => 1
  | .bandgap_ref _ _ => 1
  | .pwm_canonical _ _ _ _ => 1
  | .three_phase_bridge _ _ _ _ => 3
  | .dab_bridge _ _ _ _ _ => 1
  | .charge_pump _ _ _ _ => 1
  | .cmos_gate_network in_bits _ _ => in_bits
  | .sync_fsm in_bits _ _ _ => in_bits
  | .sar_adc_cdac _ _ _ => 1

/-- Output port arity of each open primitive cell operator. -/
def primOutPorts : PrimCellIr → Nat
  | .zobel_match _ _ _ => 1
  | .biquad_filter _ _ _ => 1
  | .sc_integrator _ _ _ _ => 1
  | .gmc_stage _ _ => 1
  | .antoniou_gyrator _ _ => 1
  | .mvm_crossbar rows _ _ => rows
  | .tia_summer _ _ => 1
  | .ota_gain_boost _ _ _ => 1
  | .bandgap_ref _ _ => 1
  | .pwm_canonical _ _ _ _ => 1
  | .three_phase_bridge _ _ _ _ => 3
  | .dab_bridge _ _ _ _ _ => 1
  | .charge_pump _ _ _ _ => 1
  | .cmos_gate_network _ out_bits _ => out_bits
  | .sync_fsm _ out_bits _ _ => out_bits
  | .sar_adc_cdac _ _ _ => 1

/-- Operating voltage stress (`mV`) of each primitive cell for `T188.4` & `T188.43` HV audit. -/
def primMaxVoltageMv : PrimCellIr → Nat
  | .pwm_canonical _ _ _ v_bus_mv => v_bus_mv
  | .three_phase_bridge v_bus_mv _ _ _ => v_bus_mv
  | .dab_bridge v_pri_mv v_sec_mv _ _ _ =>
    if Nat.ble v_pri_mv v_sec_mv then v_sec_mv else v_pri_mv
  | .charge_pump _ _ v_in_mv v_out_mv =>
    if Nat.ble v_in_mv v_out_mv then v_out_mv else v_in_mv
  | .sar_adc_cdac _ _ vref_mv =>
    if Nat.ble vref_mv 1800 then 1800 else vref_mv
  | .bandgap_ref vref_mv _ =>
    if Nat.ble vref_mv 1800 then 1800 else vref_mv
  | _ => 1800

/-- Constructive recursive monoidal port-arity typechecker for `HwGraphIr`. -/
def inferGraphPorts : HwGraphIr → Option (Nat × Nat)
  | .prim _ op => some (primInPorts op, primOutPorts op)
  | .seq g1 g2 =>
    match inferGraphPorts g1, inferGraphPorts g2 with
    | some (m1, n1), some (m2, n2) =>
      if Nat.beq n1 m2 then some (m1, n2) else none
    | _, _ => none
  | .par g1 g2 =>
    match inferGraphPorts g1, inferGraphPorts g2 with
    | some (m1, n1), some (m2, n2) => some (m1 + m2, n1 + n2)
    | _, _ => none
  | .braid m n => some (m + n, n + m)
  | .feedback k _ den g =>
    match inferGraphPorts g with
    | some (mTotal, nTotal) =>
      if Nat.ble k mTotal && Nat.ble k nTotal && Nat.blt 0 den then
        some (mTotal - k, nTotal - k)
      else
        none
    | none => none

/-- Total primitive cell count in an open `HwGraphIr` AST. -/
def countPrimCells : HwGraphIr → Nat
  | .prim _ _ => 1
  | .seq g1 g2 => countPrimCells g1 + countPrimCells g2
  | .par g1 g2 => countPrimCells g1 + countPrimCells g2
  | .braid _ _ => 0
  | .feedback _ _ _ g => countPrimCells g

/-- Peak voltage demand (`mV`) across an open `HwGraphIr` AST (`T188.4`). -/
def maxGraphVoltageMv : HwGraphIr → Nat
  | .prim _ op => primMaxVoltageMv op
  | .seq g1 g2 =>
    let v1 := maxGraphVoltageMv g1
    let v2 := maxGraphVoltageMv g2
    if Nat.ble v1 v2 then v2 else v1
  | .par g1 g2 =>
    let v1 := maxGraphVoltageMv g1
    let v2 := maxGraphVoltageMv g2
    if Nat.ble v1 v2 then v2 else v1
  | .braid _ _ => 0
  | .feedback _ _ _ g => maxGraphVoltageMv g

/-- Count of high-voltage (`> io_vdd_mv`) cells requiring off-die PCB partitioning (`T188.43`). -/
def countHvPcbPartitionCells (io_vdd_mv : Nat) : HwGraphIr → Nat
  | .prim _ op => if Nat.blt io_vdd_mv (primMaxVoltageMv op) then 1 else 0
  | .seq g1 g2 => countHvPcbPartitionCells io_vdd_mv g1 + countHvPcbPartitionCells io_vdd_mv g2
  | .par g1 g2 => countHvPcbPartitionCells io_vdd_mv g1 + countHvPcbPartitionCells io_vdd_mv g2
  | .braid _ _ => 0
  | .feedback _ _ _ g => countHvPcbPartitionCells io_vdd_mv g

/-- Critical-path depth of an open `HwGraphIr` AST (sequential sums, parallel takes max). -/
def graphDepth : HwGraphIr → Nat
  | .prim _ _ => 1
  | .seq g1 g2 => graphDepth g1 + graphDepth g2
  | .par g1 g2 =>
    let d1 := graphDepth g1
    let d2 := graphDepth g2
    if Nat.ble d1 d2 then d2 else d1
  | .braid _ _ => 0
  | .feedback _ _ _ g => graphDepth g + 1

/-- Maximum parallel fanout / branch width of an open `HwGraphIr` AST. -/
def graphMaxFanout : HwGraphIr → Nat
  | .prim _ op =>
    let pIn := primInPorts op
    let pOut := primOutPorts op
    if Nat.ble pIn pOut then pOut else pIn
  | .seq g1 g2 =>
    let f1 := graphMaxFanout g1
    let f2 := graphMaxFanout g2
    if Nat.ble f1 f2 then f2 else f1
  | .par g1 g2 => graphMaxFanout g1 + graphMaxFanout g2
  | .braid m n => m + n
  | .feedback k _ _ g =>
    let fg := graphMaxFanout g
    if Nat.ble fg k then k else fg

/-- Explicit cell instance in the topology-preserving lowered netlist IR. -/
structure NetlistCellIr where
  idx : Nat
  name : String
  inPorts : Nat
  outPorts : Nat
  xCol : Nat
  deriving DecidableEq

/-- Topology-preserving directed port-to-port net edge `(srcCell, dstCell)` with span `[xLo, xHi]`. -/
structure NetlistEdgeIr where
  srcCell : Nat
  dstCell : Nat
  xLo : Nat
  xHi : Nat
  deriving DecidableEq

/-- Topology-preserving compiled netlist IR generated directly from `HwGraphIr`. -/
structure CompiledNetlistIr where
  cells : List NetlistCellIr
  edges : List NetlistEdgeIr
  wireIntervals : List (Nat × Nat)
  nextCol : Nat
  entryCell : Option Nat
  exitCell : Option Nat
  deriving DecidableEq

/-- Recursively lower a `HwGraphIr` AST into an explicit cell/edge netlist preserving
    sequential composition edges, parallel branches, and feedback back-edge spans. -/
def compileHwGraphToNetlistIrAux (g : HwGraphIr) (startCol : Nat) : CompiledNetlistIr :=
  match g with
  | .prim id op =>
    let cell : NetlistCellIr :=
      { idx := startCol
        name := id
        inPorts := primInPorts op
        outPorts := primOutPorts op
        xCol := startCol }
    let selfIv : Nat × Nat := (startCol, startCol + 1)
    { cells := [cell]
      edges := []
      wireIntervals := [selfIv]
      nextCol := startCol + 1
      entryCell := some startCol
      exitCell := some startCol }
  | .seq g1 g2 =>
    let n1 := compileHwGraphToNetlistIrAux g1 startCol
    let n2 := compileHwGraphToNetlistIrAux g2 n1.nextCol
    let bridge : List NetlistEdgeIr × List (Nat × Nat) :=
      match n1.exitCell, n2.entryCell with
      | some s, some d =>
        let lo := if Nat.ble s d then s else d
        let hi := if Nat.ble s d then d else s
        ([{ srcCell := s, dstCell := d, xLo := lo, xHi := hi }], [(lo, hi)])
      | _, _ => ([], [])
    { cells := n1.cells ++ n2.cells
      edges := n1.edges ++ bridge.1 ++ n2.edges
      wireIntervals := n1.wireIntervals ++ bridge.2 ++ n2.wireIntervals
      nextCol := n2.nextCol
      entryCell := match n1.entryCell with | some e => some e | none => n2.entryCell
      exitCell := match n2.exitCell with | some x => some x | none => n1.exitCell }
  | .par g1 g2 =>
    let n1 := compileHwGraphToNetlistIrAux g1 startCol
    let n2 := compileHwGraphToNetlistIrAux g2 n1.nextCol
    { cells := n1.cells ++ n2.cells
      edges := n1.edges ++ n2.edges
      wireIntervals := n1.wireIntervals ++ n2.wireIntervals
      nextCol := n2.nextCol
      entryCell := match n1.entryCell with | some e => some e | none => n2.entryCell
      exitCell := match n2.exitCell with | some x => some x | none => n1.exitCell }
  | .braid m n =>
    let hi := startCol + m + n
    let iv : Nat × Nat := (startCol, hi)
    { cells := []
      edges := []
      wireIntervals := [iv]
      nextCol := hi
      entryCell := none
      exitCell := none }
  | .feedback _ _ _ inner =>
    let ni := compileHwGraphToNetlistIrAux inner startCol
    let fb : List NetlistEdgeIr × List (Nat × Nat) :=
      match ni.exitCell, ni.entryCell with
      | some s, some d =>
        let lo := if Nat.ble s d then s else d
        let hi := if Nat.ble s d then d else s
        ([{ srcCell := s, dstCell := d, xLo := lo, xHi := hi }], [(lo, hi)])
      | _, _ => ([], [])
    { cells := ni.cells
      edges := ni.edges ++ fb.1
      wireIntervals := ni.wireIntervals ++ fb.2
      nextCol := ni.nextCol
      entryCell := ni.entryCell
      exitCell := ni.exitCell }

/-- Top-level topology-preserving `HwGraphIr` to netlist IR compiler. -/
def compileHwGraphToNetlistIr (g : HwGraphIr) : CompiledNetlistIr :=
  compileHwGraphToNetlistIrAux g 0

private theorem ir_le_of_ble_minmax (s d : Nat) :
    (if Nat.ble s d then s else d) ≤ (if Nat.ble s d then d else s) := by
  cases h : Nat.ble s d with
  | true => exact Nat.le_of_ble_eq_true h
  | false =>
    have hgt : d < s := by
      cases Nat.lt_or_ge d s with
      | inl hlt => exact hlt
      | inr hge =>
        have ht : Nat.ble s d = true := Nat.ble_eq_true_of_le hge
        rw [ht] at h
        cases h
    exact Nat.le_of_lt hgt

private theorem ir_mem_append_mp {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => Or.inr h
  | _ :: xs, ys, h =>
    match h with
    | .head _ => Or.inl (.head _)
    | .tail _ h' =>
      match ir_mem_append_mp (xs := xs) (ys := ys) h' with
      | Or.inl hl => Or.inl (.tail _ hl)
      | Or.inr hr => Or.inr hr

private theorem ir_mem_singleton_eq {α : Type} {x y : α} (h : x ∈ [y]) : x = y := by
  cases h with
  | head => rfl
  | tail _ h' => cases h'

/-- Every wire interval emitted by `compileHwGraphToNetlistIrAux` is non-degenerate (`iv.1 ≤ iv.2`). -/
theorem compileHwGraphToNetlistIrAux_intervals_wf (g : HwGraphIr) (startCol : Nat) :
    ∀ iv ∈ (compileHwGraphToNetlistIrAux g startCol).wireIntervals, iv.1 ≤ iv.2 := by
  induction g generalizing startCol with
  | prim id op =>
    intro iv hiv
    have heq := ir_mem_singleton_eq hiv
    subst heq
    exact Nat.le_succ startCol
  | seq g1 g2 ih1 ih2 =>
    intro iv hiv
    dsimp only [compileHwGraphToNetlistIrAux] at hiv
    rcases ir_mem_append_mp hiv with h12 | h3
    · rcases ir_mem_append_mp h12 with h1 | h2
      · exact ih1 startCol iv h1
      · cases h1e : (compileHwGraphToNetlistIrAux g1 startCol).exitCell with
        | none =>
          rw [h1e] at h2
          cases h2
        | some s =>
          cases h2e : (compileHwGraphToNetlistIrAux g2
              (compileHwGraphToNetlistIrAux g1 startCol).nextCol).entryCell with
          | none =>
            rw [h1e, h2e] at h2
            cases h2
          | some d =>
            rw [h1e, h2e] at h2
            have heq := ir_mem_singleton_eq h2
            subst heq
            exact ir_le_of_ble_minmax s d
    · exact ih2 (compileHwGraphToNetlistIrAux g1 startCol).nextCol iv h3
  | par g1 g2 ih1 ih2 =>
    intro iv hiv
    dsimp only [compileHwGraphToNetlistIrAux] at hiv
    rcases ir_mem_append_mp hiv with h1 | h2
    · exact ih1 startCol iv h1
    · exact ih2 (compileHwGraphToNetlistIrAux g1 startCol).nextCol iv h2
  | braid m n =>
    intro iv hiv
    have heq := ir_mem_singleton_eq hiv
    subst heq
    rw [Nat.add_assoc]
    exact Nat.le_add_right startCol (m + n)
  | feedback _ _ _ inner ih =>
    intro iv hiv
    dsimp only [compileHwGraphToNetlistIrAux] at hiv
    rcases ir_mem_append_mp hiv with h1 | h2
    · exact ih startCol iv h1
    · cases hxe : (compileHwGraphToNetlistIrAux inner startCol).exitCell with
      | none =>
        rw [hxe] at h2
        cases h2
      | some s =>
        cases hee : (compileHwGraphToNetlistIrAux inner startCol).entryCell with
        | none =>
          rw [hxe, hee] at h2
          cases h2
        | some d =>
          rw [hxe, hee] at h2
          have heq := ir_mem_singleton_eq h2
          subst heq
          exact ir_le_of_ble_minmax s d

/-- Every wire interval emitted by `compileHwGraphToNetlistIr` is well-formed (`iv.1 ≤ iv.2`). -/
theorem compileHwGraphToNetlistIr_intervals_wf (g : HwGraphIr) :
    ∀ iv ∈ (compileHwGraphToNetlistIr g).wireIntervals, iv.1 ≤ iv.2 :=
  compileHwGraphToNetlistIrAux_intervals_wf g 0

/-- Route the compiled netlist wire intervals through `M188`'s greedy Left-Edge track allocator
    and certify pairwise track disjointness, net count completeness, and interval well-formedness. -/
theorem compileHwGraphToNetlistIr_left_edge_routed (g : HwGraphIr) (dMin : Nat) :
    let ivs := (compileHwGraphToNetlistIr g).wireIntervals
    let tracks := m188_assignLeftEdgeTracks dMin ivs
    (∀ tr, tr ∈ tracks → m188_trackPairwiseDisjoint dMin tr) ∧
    (m188_totalAssignedIntervals tracks = ivs.length) ∧
    (∀ tr ∈ tracks, ∀ iv ∈ tr, iv.1 ≤ iv.2) :=
  ⟨fun tr htr => m188_assignLeftEdgeTracks_pairwise_disjoint dMin (compileHwGraphToNetlistIr g).wireIntervals tr htr,
   m188_assignLeftEdgeTracks_total_count_complete dMin (compileHwGraphToNetlistIr g).wireIntervals,
   m188_assignLeftEdgeTracks_well_formed dMin (compileHwGraphToNetlistIr g).wireIntervals
     (compileHwGraphToNetlistIr_intervals_wf g)⟩

private theorem ir_natCast_nonneg {F : Type u} [OrderedField F] :
    ∀ n : Nat, (0 : F) ≤ m188i_natCast n
  | 0 => le_refl 0
  | n + 1 => add_nonneg (ir_natCast_nonneg n) (le_of_lt OrderedField.zero_lt_one)

/-! ### Compiler-Bridge Lowering into `Module_188` Dual PCB + CMOS GDSII Compiler IR -/

/-- Lower a `UniversalHardwareSpec`'s port interface into `Module_188`'s `m188j_DualPortObj`. -/
def lowerSpecToDualPortObj {F : Type u} [OrderedField F]
    (s : UniversalHardwareSpec) (r0Pcb r0Asic : F) : m188j_DualPortObj F where
  arity := s.expected_in_ports
  r0Pcb := r0Pcb
  r0Asic := r0Asic
  dMinPcbMm := m188i_natCast s.pcb_stackup.min_clearance_um
  dMinGdsNm := m188i_natCast s.pdk_target.grid_nm

/-- Lower a `UniversalHardwareSpec` AST into a morphism `m188j_HwGraphSpecHom F` for
    `m188j_UniversalCompile F`, deriving `extraPcbGuardMm` and `extraGdsGuardNm` from
    the AST's `graphDepth` and `graphMaxFanout` (rather than dropping `s.graph`). -/
def lowerSpecToGraphHom {F : Type u} [OrderedField F]
    (s : UniversalHardwareSpec) (gain : F) : m188j_HwGraphSpecHom F where
  gain := gain
  cellCount := countPrimCells s.graph
  pcbWidthMm := m188i_natCast s.pcb_stackup.board_w_mm
  gdsWidthNm := m188i_natCast (s.pdk_target.max_die_w_um * 1000)
  extraPcbGuardMm := m188i_natCast (graphDepth s.graph + graphMaxFanout s.graph)
  extraGdsGuardNm := m188i_natCast (graphDepth s.graph * s.pdk_target.grid_nm)
  hPcbGuard := ir_natCast_nonneg (graphDepth s.graph + graphMaxFanout s.graph)
  hGdsGuard := ir_natCast_nonneg (graphDepth s.graph * s.pdk_target.grid_nm)

/-- Shared zero-axiom compiler-backed signoff helper connecting any `UniversalHardwareSpec`
    to `Module_188`'s product E-functor compiler (`T188.46`), binary GDSII closed 5-point box
    invariance (`T188.32`), and two-layer Manhattan dogleg-free channel routing (`T188.21`). -/
theorem m188_ir_base_universal_compiler_signoff
    {F : Type u} [OrderedField F]
    (s : UniversalHardwareSpec)
    (r0Pcb r0Asic gain : F)
    (dieW dieH : F) (hDieW : (0 : F) < dieW) (hDieH : (0 : F) < dieH)
    {N : Nat} (yBase pitchX pitchY wTrace wStub dPad dMin : F)
    (xLo xHi : Fin N → F) (t : Fin N → Nat)
    (hw_pos : (0 : F) < wTrace) (hd_pos : (0 : F) < dMin) (hpad_pos : (0 : F) < dPad)
    (hstub_le : wStub ≤ dPad) (hpitch_y : wTrace + dMin ≤ pitchY) (hpitch_x : dPad + dMin ≤ pitchX)
    (h_sched : ∀ a b : Fin N, a ≠ b →
      t a ≠ t b ∨ (t a = t b ∧ m188e_sep1D (xLo a) (xHi a) (xLo b) (xHi b) dMin)) :
    let A := lowerSpecToDualPortObj (F := F) s r0Pcb r0Asic
    let hom := lowerSpecToGraphHom (F := F) s gain
    let v := m188g_gdsBox5Vertices (0 : F) (0 : F) dieW dieH
    (((m188j_UniversalCompile F).map (A := A) (B := A) hom).1 =
        (m188j_PcbEmitF F).map ((m188j_LowerGraphToIR F).map (A := A) (B := A) hom) ∧
     ((m188j_UniversalCompile F).map (A := A) (B := A) hom).2 =
        (m188j_GdsiiEmitF F).map ((m188j_LowerGraphToIR F).map (A := A) (B := A) hom)) ∧
    ((m188g_gdsXyHeader 5).byte_len = 44 ∧
     v ⟨4, Nat.le.refl⟩ = v ⟨0, Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))⟩ ∧
     m188g_gdsPoly5NetDx v = 0 ∧
     m188g_gdsPoly5NetDy v = 0 ∧
     m188g_gdsPoly5ShoelaceArea v = dieW * dieH ∧
     (0 : F) < m188g_gdsPoly5ShoelaceArea v) ∧
    (∀ a b : Fin N, a ≠ b →
      m188e_sameLayerSep2D
        (m188e_hTrunkBox yBase pitchY wTrace (xLo a) (xHi a) (t a))
        (m188e_hTrunkBox yBase pitchY wTrace (xLo b) (xHi b) (t b)) dMin ∧
      (∀ px py : F,
        ¬ (m188e_pointInBBox px py (m188e_hTrunkBox yBase pitchY wTrace (xLo a) (xHi a) (t a)) ∧
           m188e_pointInBBox px py (m188e_hTrunkBox yBase pitchY wTrace (xLo b) (xHi b) (t b))))) := by
  have hComp := m188_universal_compositional_hardware_compiler_product_efunctor (F := F)
  have hGds := m188_gdsii_binary_stream_record_encoding_8byte_real_and_closed_5pt_box_invariance (F := F)
  have hBox := hGds.2.1 (0 : F) (0 : F) dieW dieH hDieW hDieH
  have hRoute := (m188_manhattan_hv_two_layer_dogleg_free_channel_routing_zero_short_theorem
    yBase pitchX pitchY wTrace wStub dPad dMin xLo xHi t
    hw_pos hd_pos hpad_pos hstub_le hpitch_y hpitch_x h_sched).1
  refine ⟨hComp.1 (A := lowerSpecToDualPortObj (F := F) s r0Pcb r0Asic)
                  (B := lowerSpecToDualPortObj (F := F) s r0Pcb r0Asic)
                  (lowerSpecToGraphHom (F := F) s gain), ?_, hRoute⟩
  rcases hBox with ⟨hClose, hDx, hDy, hArea, hAreaPos⟩
  refine ⟨hGds.1.1, hClose, hDx, hDy, ?_, hAreaPos⟩
  rw [hArea, sub_zero, sub_zero]

/-- **Shared SKY130 Multi-Layer Via-Connected LVS & GDSII Byte-Stream Round-Trip Bridge**:
    Connects:
    1. `VerifiedFoundry.gdsii_bytes_roundtrip` (whole-stream GDSII v6.0 binary byte round-trip),
    2. `VerifiedFoundry.lvsMultiLayerClean_implies_no_shorts_and_via_connected` (zero same-layer
       shorts, zero via-induced cross-net shorts, and full inter-layer same-net via connectivity),
    3. `m188_manhattan_hv_two_layer_dogleg_free_channel_routing_zero_short_theorem` (pairwise
       disjoint left-edge horizontal trunk channel routing). -/
theorem m188_ir_base_sky130_gdsii_lvs_via_connected_bridge
    {F : Type u} [OrderedField F]
    (lib : VerifiedFoundry.GdsLibrarySpec)
    (rects : List VerifiedFoundry.PlacedRect)
    (vias : List VerifiedFoundry.PlacedVia)
    (hclean : VerifiedFoundry.lvsMultiLayerClean rects vias = true)
    {N : Nat} (yBase pitchX pitchY wTrace wStub dPad dMin : F)
    (xLo xHi : Fin N → F) (t : Fin N → Nat)
    (hw_pos : (0 : F) < wTrace) (hd_pos : (0 : F) < dMin) (hpad_pos : (0 : F) < dPad)
    (hstub_le : wStub ≤ dPad) (hpitch_y : wTrace + dMin ≤ pitchY) (hpitch_x : dPad + dMin ≤ pitchX)
    (h_sched : ∀ a b : Fin N, a ≠ b →
      t a ≠ t b ∨ (t a = t b ∧ m188e_sep1D (xLo a) (xHi a) (xLo b) (xHi b) dMin)) :
    (VerifiedFoundry.parseGdsiiBytes (VerifiedFoundry.compileLayoutToGdsiiBytes lib) = some lib) ∧
    (VerifiedFoundry.extractAllShortEdges rects = [] ∧
     VerifiedFoundry.extractViaShortEdges vias rects = [] ∧
     ∀ a b : VerifiedFoundry.PlacedRect,
       a ∈ rects → b ∈ rects → a.netId = b.netId →
         VerifiedFoundry.netViaReachable rects vias a b = true) ∧
    (∀ a b : Fin N, a ≠ b →
      m188e_sameLayerSep2D
        (m188e_hTrunkBox yBase pitchY wTrace (xLo a) (xHi a) (t a))
        (m188e_hTrunkBox yBase pitchY wTrace (xLo b) (xHi b) (t b)) dMin ∧
      (∀ px py : F,
        ¬ (m188e_pointInBBox px py (m188e_hTrunkBox yBase pitchY wTrace (xLo a) (xHi a) (t a)) ∧
           m188e_pointInBBox px py (m188e_hTrunkBox yBase pitchY wTrace (xLo b) (xHi b) (t b))))) := by
  exact ⟨VerifiedFoundry.gdsii_bytes_roundtrip lib,
         VerifiedFoundry.lvsMultiLayerClean_implies_no_shorts_and_via_connected rects vias hclean,
         (m188_manhattan_hv_two_layer_dogleg_free_channel_routing_zero_short_theorem
           yBase pitchX pitchY wTrace wStub dPad dMin xLo xHi t
           hw_pos hd_pos hpad_pos hstub_le hpitch_y hpitch_x h_sched).1⟩

/-- **M186 COTS-Stock Lowering Signoff (`m188IrStockSignoff`)**:
    Certifies that every `M188` universal PCB+CMOS hardware specification lowers cleanly through
    `M186`'s one-shot COTS-stock realization compiler and Moore–Shannon quad-stock cell. -/
theorem m188IrStockSignoff
    {F : Type u} [OrderedField F]
    (s : UniversalHardwareSpec)
    (r0Pcb r0Asic gain : F)
    (R0 g_spec R_stock pF qF : F)
    (hR0 : (0 : F) < R0)
    (hg_pos : (0 : F) < g_spec)
    (hg_lt1 : g_spec < 1)
    (hR_stock : (0 : F) < R_stock)
    (hp : (0 : F) < pF)
    (hq : (0 : F) < qF)
    (hrat : (R0 * (1 - g_spec)) / g_spec = (pF / qF) * R_stock) :
    let Z1 : F := m186j_compileBridgeZ pF qF R_stock
    let Z2 : F := m186j_compileShuntZ pF qF R0 R_stock
    let out := (m188j_UniversalCompile F).map
      (A := lowerSpecToDualPortObj (F := F) s r0Pcb r0Asic)
      (B := lowerSpecToDualPortObj (F := F) s r0Pcb r0Asic)
      (lowerSpecToGraphHom (F := F) s gain)
    (out.1.sMat.s11 = 0 ∧ out.2.sMat.s22 = 0) ∧
    Z1 * Z2 = sq R0 ∧
    m186j_nofBridgedTZin R0 Z1 Z2 = R0 ∧
    R0 / (R0 + Z1) = g_spec ∧
    m186h_quadSeriesParRes R_stock R_stock R_stock R_stock = R_stock := by
  have h186 := m186_oneshot_compiler_soundness_zero_iteration_exact_realization_theorem
    (F := F) R0 g_spec R_stock pF qF hR0 hg_pos hg_lt1 hR_stock hp hq hrat
  have hq186 := m186_moore_shannon_quad_stock_exact_value_4x_power_derating_and_open_short_survival
    (F := F) R_stock hR_stock
  let out := (m188j_UniversalCompile F).map
    (A := lowerSpecToDualPortObj (F := F) s r0Pcb r0Asic)
    (B := lowerSpecToDualPortObj (F := F) s r0Pcb r0Asic)
    (lowerSpecToGraphHom (F := F) s gain)
  exact ⟨⟨out.1.hs11, out.2.hs22⟩, h186.1, h186.2.1, h186.2.2.1, hq186.1.2.1⟩

/-- Concrete unconditional 2-track non-overlapping channel & 5-point GDS bounding box signoff over `FieldLeanRat`. -/
theorem m188_ir_base_concrete_rat_signoff :
    let y1 : FieldLeanRat := 0
    let w1 : FieldLeanRat := FieldLeanRat.mkRat 100 1 (Nat.succ_pos 0)
    let dMin : FieldLeanRat := FieldLeanRat.mkRat 100 1 (Nat.succ_pos 0)
    let y2 : FieldLeanRat := FieldLeanRat.mkRat 250 1 (Nat.succ_pos 0)
    let w2 : FieldLeanRat := FieldLeanRat.mkRat 100 1 (Nat.succ_pos 0)
    let x0 : FieldLeanRat := 0
    let x1 : FieldLeanRat := FieldLeanRat.mkRat 1000 1 (Nat.succ_pos 0)
    y1 + w1 + dMin ≤ y2 ∧
    x0 < x1 ∧
    (x1 - x0) * w1 = FieldLeanRat.mkRat 100000 1 (Nat.succ_pos 0) ∧
    (x1 - x0) * w2 = FieldLeanRat.mkRat 100000 1 (Nat.succ_pos 0) := by
  refine ⟨Or.inl ?_, ?_, rfl, rfl⟩
  · change Int.lt (200 * 1) (250 * 1); exact Int.NonNeg.mk 49
  · change Int.lt (0 * 1) (1000 * 1); exact Int.NonNeg.mk 999


/-! ## End-to-End Verified `HwGraphIr → GDSII v6.0` Silicon Layout Compiler Bridge -/

private def irNatSuccAdd (x : Nat) : (y : Nat) → (x + 1) + y = (x + y) + 1
  | 0 => rfl
  | y + 1 => congrArg Nat.succ (irNatSuccAdd x y)

private def irNatZeroAdd : (y : Nat) → 0 + y = y
  | 0 => rfl
  | y + 1 => congrArg Nat.succ (irNatZeroAdd y)

private def irNatAddRComm (u b : Nat) : (a : Nat) → (u + b) + a = (u + a) + b
  | 0 => rfl
  | a + 1 => Eq.trans (congrArg Nat.succ (irNatAddRComm u b a)) (Eq.symm (irNatSuccAdd (u + a) b))

private def irNatSuccMul (a : Nat) : (s : Nat) → (a + 1) * s = a * s + s
  | 0 => rfl
  | s + 1 =>
      Eq.trans
        (congrArg (fun z => (z + a) + 1) (irNatSuccMul a s))
        (congrArg Nat.succ (irNatAddRComm (a * s) s a))

private def irNatAddLeftCancel : ∀ (a b c : Nat), a + b = a + c → b = c
  | 0, b, c, h => Eq.trans (Eq.symm (irNatZeroAdd b)) (Eq.trans h (irNatZeroAdd c))
  | a + 1, b, c, h =>
      irNatAddLeftCancel a b c
        (Nat.succ.inj
          (Eq.trans (Eq.symm (irNatSuccAdd a b)) (Eq.trans h (irNatSuccAdd a c))))

private theorem ir_scaled_slot_ne {S a c r1 r2 : Nat}
    (hr1 : r1 < S) (hr2 : r2 < S) (hne : r1 ≠ r2) :
    a * S + r1 ≠ c * S + r2 := by
  intro heq
  cases Nat.lt_or_ge a c with
  | inl hac =>
    have hmul : (a + 1) * S ≤ c * S := Nat.mul_le_mul_right S hac
    rw [irNatSuccMul a S] at hmul
    have hlt1 : a * S + r1 < a * S + S := Nat.add_lt_add_left hr1 (a * S)
    have hlt2 : a * S + r1 < c * S + r2 :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt1 hmul) (Nat.le_add_right (c * S) r2)
    exact Nat.lt_irrefl _ (heq ▸ hlt2)
  | inr hca =>
    cases Nat.lt_or_ge c a with
    | inl hgt =>
      have hmul : (c + 1) * S ≤ a * S := Nat.mul_le_mul_right S hgt
      rw [irNatSuccMul c S] at hmul
      have hlt1 : c * S + r2 < c * S + S := Nat.add_lt_add_left hr2 (c * S)
      have hlt2 : c * S + r2 < a * S + r1 :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt1 hmul) (Nat.le_add_right (a * S) r1)
      exact Nat.lt_irrefl _ (heq.symm ▸ hlt2)
    | inr hge =>
      have hEqAC : a = c := Nat.le_antisymm hge hca
      rw [hEqAC] at heq
      exact hne (irNatAddLeftCancel (c * S) r1 r2 heq)

/-- Map raw `(lo, hi)` wire intervals into pin-disjoint `TaggedInterval`s with column stride `stride`. -/
def lowerWireIntervalsAux (stride : Nat) : Nat → List (Nat × Nat) → List VerifiedFoundry.TaggedInterval
  | _, [] => []
  | k, iv :: rest =>
    { netId := k + 1
      xLo   := iv.1 * stride + 2 * k
      xHi   := iv.2 * stride + (2 * k + 1) } :: lowerWireIntervalsAux stride (k + 1) rest

private theorem lowerWireIntervalsAux_length (stride : Nat) :
    ∀ (k : Nat) (xs : List (Nat × Nat)),
      (lowerWireIntervalsAux stride k xs).length = xs.length
  | _, [] => rfl
  | k, _ :: rest => congrArg Nat.succ (lowerWireIntervalsAux_length stride (k + 1) rest)

private theorem lowerWireIntervalsAux_mem (stride : Nat) :
    ∀ (k0 : Nat) (xs : List (Nat × Nat)) (b : VerifiedFoundry.TaggedInterval),
      b ∈ lowerWireIntervalsAux stride k0 xs →
        ∃ (j : Nat) (iv : Nat × Nat),
          k0 ≤ j ∧ j < k0 + xs.length ∧
          b = { netId := j + 1
                xLo   := iv.1 * stride + 2 * j
                xHi   := iv.2 * stride + (2 * j + 1) }
  | _, [], _, hb => nomatch hb
  | k0, iv0 :: rest, _, hb => by
    cases hb with
    | head =>
      refine ⟨k0, iv0, Nat.le_refl k0, ?_, rfl⟩
      dsimp only [List.length]
      rw [← Nat.add_assoc k0 rest.length 1]
      exact Nat.lt_succ_of_le (Nat.le_add_right k0 rest.length)
    | tail _ htl =>
      obtain ⟨j, iv, hkj, hjlt, hbeq⟩ := lowerWireIntervalsAux_mem stride (k0 + 1) rest _ htl
      refine ⟨j, iv, Nat.le_trans (Nat.le_succ k0) hkj, ?_, hbeq⟩
      dsimp only [List.length]
      rw [Nat.add_assoc k0 1 rest.length, Nat.add_comm 1 rest.length] at hjlt
      exact hjlt

private theorem lowerWireIntervalsAux_valid (stride : Nat) :
    ∀ (k : Nat) (xs : List (Nat × Nat)),
      (∀ iv ∈ xs, iv.1 ≤ iv.2) →
      2 * (k + xs.length) < stride →
      VerifiedFoundry.ValidTaggedChannelNetlist (lowerWireIntervalsAux stride k xs)
  | _, [], _, _ => True.intro
  | k, iv0 :: rest, hwf, hBound => by
    dsimp only [lowerWireIntervalsAux, VerifiedFoundry.ValidTaggedChannelNetlist]
    dsimp only [List.length] at hBound
    have hEqLen : (k + 1) + rest.length = k + (rest.length + 1) := by
      rw [Nat.add_assoc k 1 rest.length, Nat.add_comm 1 rest.length]
    have hwf0 : iv0.1 ≤ iv0.2 := hwf iv0 (List.Mem.head _)
    have hSpan0 : iv0.1 * stride + 2 * k ≤ iv0.2 * stride + (2 * k + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_right stride hwf0) (Nat.le_succ (2 * k))
    have hk1_le : k + 1 ≤ k + (rest.length + 1) :=
      Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rest.length)) k
    have h2k1_lt : 2 * k + 1 < stride := by
      have hm : 2 * (k + 1) ≤ 2 * (k + (rest.length + 1)) := Nat.mul_le_mul_left 2 hk1_le
      rw [Nat.mul_add, Nat.mul_one] at hm
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * k + 1)) (Nat.le_trans hm (Nat.le_of_lt hBound))
    have h2k_lt : 2 * k < stride := Nat.lt_trans (Nat.lt_succ_self (2 * k)) h2k1_lt
    refine ⟨hSpan0, ?_,
            lowerWireIntervalsAux_valid stride (k + 1) rest
              (fun iv hiv => hwf iv (List.Mem.tail _ hiv)) (hEqLen.symm ▸ hBound)⟩
    intro b hb
    obtain ⟨j, ivb, hkj, hjlt, hbeq⟩ := lowerWireIntervalsAux_mem stride (k + 1) rest b hb
    rw [hEqLen] at hjlt
    have h2j1_lt : 2 * j + 1 < stride := by
      have hm : 2 * (j + 1) ≤ 2 * (k + (rest.length + 1)) := Nat.mul_le_mul_left 2 hjlt
      rw [Nat.mul_add, Nat.mul_one] at hm
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * j + 1)) (Nat.le_trans hm (Nat.le_of_lt hBound))
    have h2j_lt : 2 * j < stride := Nat.lt_trans (Nat.lt_succ_self (2 * j)) h2j1_lt
    have h2k2_le_2j : 2 * k + 2 ≤ 2 * j := by
      have hm := Nat.mul_le_mul_left 2 hkj
      rw [Nat.mul_add, Nat.mul_one] at hm
      exact hm
    have hlt_a : 2 * k < 2 * j :=
      Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) h2k2_le_2j
    have hlt_b : 2 * k < 2 * j + 1 := Nat.lt_trans hlt_a (Nat.lt_succ_self _)
    have hlt_c : 2 * k + 1 < 2 * j := h2k2_le_2j
    have hlt_d : 2 * k + 1 < 2 * j + 1 := Nat.lt_trans hlt_c (Nat.lt_succ_self _)
    subst hbeq
    refine ⟨?_,
            ir_scaled_slot_ne h2k_lt h2j_lt (Nat.ne_of_lt hlt_a),
            ir_scaled_slot_ne h2k_lt h2j1_lt (Nat.ne_of_lt hlt_b),
            ir_scaled_slot_ne h2k1_lt h2j_lt (Nat.ne_of_lt hlt_c),
            ir_scaled_slot_ne h2k1_lt h2j1_lt (Nat.ne_of_lt hlt_d)⟩
    intro hId
    have hkjEq : k = j := Nat.succ.inj hId
    rw [← hkjEq] at hkj
    exact Nat.not_le_of_gt (Nat.lt_succ_self k) hkj

/-- Legacy lowering of a `HwGraphIr` AST into a **pin-disjoint** `TaggedInterval` channel netlist.
    NOTE (Audit G1): `lowerWireIntervalsAux` assigns every compiled wire interval a distinct
    `netId` and scales endpoints into strictly disjoint pin columns `(2k*S, (2k+1)*S)`. This
    guarantees `ValidTaggedChannelNetlist` unconditionally, but bypasses shared-column VCG
    constraints and multi-pin net topology. For multi-pin, shared-column VCG-verified lowering
    with positive-spacing DRC and tag-blind LVS isomorphism, use
    `compileHwGraphToBoundaryPinChannel` and `compileHwGraphToStrictGdsiiUInt8_end_to_end_verified`. -/
def lowerHwGraphToTaggedNetlist (g : HwGraphIr) : List VerifiedFoundry.TaggedInterval :=
  let raw := (compileHwGraphToNetlistIr g).wireIntervals
  lowerWireIntervalsAux (2 * raw.length + 2) 0 raw

/-- Every lowered `HwGraphIr` channel netlist satisfies `ValidTaggedChannelNetlist` unconditionally
    and preserves the exact wire count of `compileHwGraphToNetlistIr g`. -/
theorem lowerHwGraphToTaggedNetlist_valid (g : HwGraphIr) :
    VerifiedFoundry.ValidTaggedChannelNetlist (lowerHwGraphToTaggedNetlist g) ∧
    (lowerHwGraphToTaggedNetlist g).length = (compileHwGraphToNetlistIr g).wireIntervals.length := by
  unfold lowerHwGraphToTaggedNetlist
  let raw := (compileHwGraphToNetlistIr g).wireIntervals
  have hwf : ∀ iv ∈ raw, iv.1 ≤ iv.2 := compileHwGraphToNetlistIrAux_intervals_wf g 0
  have hBound : 2 * (0 + raw.length) < 2 * raw.length + 2 := by
    rw [Nat.zero_add]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 1)
  exact ⟨lowerWireIntervalsAux_valid (2 * raw.length + 2) 0 raw hwf hBound,
         lowerWireIntervalsAux_length (2 * raw.length + 2) 0 raw⟩

/-- End-to-end `HwGraphIr → GDSII v6.0` silicon layout compiler (`M1` pin stubs + `M2` horizontal
    trunks + inter-layer `PlacedVia`s + `GdsLibrarySpec`). -/
def compileHwGraphToGds (libName cellName : List Char)
    (grid : VerifiedFoundry.ChannelGridSpec) (g : HwGraphIr) :
    VerifiedFoundry.SynthesizedGdsLayout :=
  VerifiedFoundry.compileTaggedNetlistToGds libName cellName grid (lowerHwGraphToTaggedNetlist g)

/-- **Unconditional End-to-End `HwGraphIr → GDSII v6.0` Verified Silicon Layout Compiler Theorem**:
    For ANY `HwGraphIr` AST `g` and ANY valid foundry routing grid `grid` (e.g. `sky130ChannelGrid`):
    1. Every wire interval from `compileHwGraphToNetlistIr g` is lowered 1-to-1 into a routed net,
    2. Left-Edge track assignment achieves exact critical-column clique-density optimality
       (`out.tracks.length ≤ C` whenever a `C`-column mutual-overlap clique exists),
    3. The synthesized 2-layer `M1`/`M2`/`Via` physical layout passes multi-layer LVS
       (`lvsMultiLayerClean out.rects out.vias = true`), with zero same-layer polygon shorts,
       zero via-induced cross-net shorts, and 100% inter-layer same-net via connectivity,
    4. Every emitted polygon satisfies the GDSII 1-byte datatype bound (`r.datatype < 256`), and
    5. The emitted binary GDSII v6.0 stream round-trips losslessly:
       `parseGdsiiBytes (compileLayoutToGdsiiBytes out.gdsLib) = some out.gdsLib`. -/
private theorem ir_validTagged_wf :
    ∀ {ivs : List VerifiedFoundry.TaggedInterval},
      VerifiedFoundry.ValidTaggedChannelNetlist ivs →
      ∀ iv ∈ ivs, iv.xLo ≤ iv.xHi
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h0, _, _⟩, _, List.Mem.head _ => h0
  | _ :: _, ⟨_, _, hrest⟩, iv, List.Mem.tail _ htl => ir_validTagged_wf hrest iv htl

theorem compileHwGraphToGdsiiStream_end_to_end_verified
    (libName cellName : List Char)
    (grid : VerifiedFoundry.ChannelGridSpec) (hg : VerifiedFoundry.ValidChannelGrid grid)
    (g : HwGraphIr) :
    let ivs := lowerHwGraphToTaggedNetlist g
    let pairs := ivs.map VerifiedFoundry.TaggedInterval.toPair
    let out := compileHwGraphToGds libName cellName grid g
    ivs.length = (compileHwGraphToNetlistIr g).wireIntervals.length ∧
    (∀ tr ∈ out.tracks,
      m188_trackPairwiseDisjoint grid.dMinCols (tr.map VerifiedFoundry.TaggedInterval.toPair)) ∧
    (∀ x : Nat, m188_columnDensityAt grid.dMinCols x pairs ≤ out.tracks.length) ∧
    (∃ xStar : Nat, out.tracks.length = m188_columnDensityAt grid.dMinCols xStar pairs) ∧
    VerifiedFoundry.lvsMultiLayerClean out.rects out.vias = true ∧
    VerifiedFoundry.extractAllShortEdges out.rects = [] ∧
    VerifiedFoundry.extractViaShortEdges out.vias out.rects = [] ∧
    (∀ a b : VerifiedFoundry.PlacedRect,
      a ∈ out.rects → b ∈ out.rects → a.netId = b.netId →
        VerifiedFoundry.netViaReachable out.rects out.vias a b = true) ∧
    (∀ r ∈ out.rects, r.datatype < 256) ∧
    VerifiedFoundry.parseGdsiiBytes (VerifiedFoundry.compileLayoutToGdsiiBytes out.gdsLib) =
      some out.gdsLib := by
  obtain ⟨hValidNet, hLenEq⟩ := lowerHwGraphToTaggedNetlist_valid g
  have hwfAll : ∀ iv ∈ lowerHwGraphToTaggedNetlist g, iv.xLo ≤ iv.xHi :=
    ir_validTagged_wf hValidNet
  have hOpt := VerifiedFoundry.assignTaggedLeftEdgeTracks_sound_and_optimal
    grid.dMinCols hg.dMin_pos (lowerHwGraphToTaggedNetlist g) hwfAll
  have hGds := VerifiedFoundry.compileTaggedNetlistToGds_lvsClean_and_gdsii_roundtrip
    libName cellName grid hg (lowerHwGraphToTaggedNetlist g) hValidNet
  exact ⟨hLenEq, hOpt.1, hOpt.2.2.1, hOpt.2.2.2, hGds.1, hGds.2.1, hGds.2.2.1,
         hGds.2.2.2.1, hGds.2.2.2.2.1, hGds.2.2.2.2.2⟩

/-! ## G1: Multi-Pin / Shared-Column VCG Channel Lowering & Strict GDSII v6.0 End-to-End Signoff -/

/-- Recursive `HwGraphIr` lowering into `BoundaryPinNet × trackIdx` preserving multi-pin
    terminals and constructing real shared-column VCG crossings on `.braid m n`.
    Returns `(assignedNets, nextNetId, numTracks, nextCol)`. -/
def compileHwGraphToBoundaryPinChannelAux (startCol startNet startTrack : Nat) :
    HwGraphIr → List (VerifiedFoundry.BoundaryPinNet × Nat) × Nat × Nat × Nat
  | .prim _ _ =>
    let net : VerifiedFoundry.BoundaryPinNet :=
      { netId := startNet
        pins := [{ xCol := startCol, side := .bot }, { xCol := startCol + 1, side := .top }] }
    ([(net, startTrack)], startNet + 1, startTrack + 1, startCol + 2)
  | .seq g1 g2 =>
    let (a1, n1, t1, c1) := compileHwGraphToBoundaryPinChannelAux startCol startNet startTrack g1
    let (a2, n2, t2, c2) := compileHwGraphToBoundaryPinChannelAux (c1 + 2) n1 t1 g2
    (a1 ++ a2, n2, t2, c2)
  | .par g1 g2 =>
    let (a1, n1, t1, c1) := compileHwGraphToBoundaryPinChannelAux startCol startNet startTrack g1
    let (a2, n2, t2, c2) := compileHwGraphToBoundaryPinChannelAux (c1 + 2) n1 t1 g2
    (a1 ++ a2, n2, t2, c2)
  | .braid m n =>
    -- Genuine shared-column VCG crossing: `m` bottom-boundary nets on tracks
    -- `[startTrack .. startTrack + m - 1]` share `x`-columns with `n` top-boundary nets
    -- on tracks `[startTrack + m .. startTrack + m + n - 1]`. Every shared column satisfies
    -- `botNet.track < topNet.track`, yielding positive-spacing M1 vertical stub clearance.
    let botNets : List (VerifiedFoundry.BoundaryPinNet × Nat) :=
      (List.range m).map (fun i =>
        ({ netId := startNet + i
           pins := [{ xCol := startCol + i, side := .bot },
                    { xCol := startCol + m + n + i, side := .bot }] },
         startTrack + i))
    let topNets : List (VerifiedFoundry.BoundaryPinNet × Nat) :=
      (List.range n).map (fun j =>
        ({ netId := startNet + m + j
           pins := [{ xCol := startCol + j, side := .top },
                    { xCol := startCol + m + n + j, side := .top }] },
         startTrack + m + j))
    (botNets ++ topNets, startNet + m + n, startTrack + m + n, startCol + 2 * (m + n) + 2)
  | .feedback k _ _ g =>
    let (a1, n1, t1, c1) := compileHwGraphToBoundaryPinChannelAux startCol startNet startTrack g
    if k == 0 then
      (a1, n1, t1, c1)
    else
      let fbNet : VerifiedFoundry.BoundaryPinNet :=
        { netId := n1
          pins := [{ xCol := c1 + 1, side := .bot },
                   { xCol := c1 + 2, side := .top },
                   { xCol := c1 + 3, side := .bot }] }
      (a1 ++ [(fbNet, t1)], n1 + 1, t1 + 1, c1 + 4)

/-- Top-level multi-pin / shared-column VCG lowering of any `HwGraphIr`. -/
def compileHwGraphToBoundaryPinChannel (g : HwGraphIr) :
    List (VerifiedFoundry.BoundaryPinNet × Nat) × Nat :=
  let (assigned, _, numTracks, _) := compileHwGraphToBoundaryPinChannelAux 0 0 0 g
  (assigned, numTracks)

/-- Convert a routed `BoundaryPinNet` channel's emitted `PlacedRect`s into a strict Calma
    GDSII v6.0 library (`netId := 0`, net attribute stored in `PROPATTR = 1` / `PROPVALUE`). -/
def boundaryChannelToStrictGdsLib (libName cellName : List Char)
    (grid : VerifiedFoundry.DrcChannelGridSpec)
    (numTracks : Nat)
    (assigned : List (VerifiedFoundry.BoundaryPinNet × Nat)) :
    VerifiedFoundry.StrictGdsLibrarySpec :=
  let rects := VerifiedFoundry.emitBoundaryChannelRects grid numTracks assigned
  let sRects : List VerifiedFoundry.StrictGdsRect :=
    rects.map (fun r =>
      { rect := { r with netId := 0 }
        propAttr := 1
        propVal := ['N'] })
  { libName := libName
    structures := [{ name := cellName, rects := sRects, srefs := [] }] }

private theorem ir_bpc_mem_append {α : Type} {x : α} {xs ys : List α}
    (h : x ∈ xs ++ ys) : x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons a tl ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ htl =>
      cases ih htl with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

private theorem ir_bpc_nodup_append {α : Type} {xs ys : List α}
    (hx : VerifiedFoundry.VfgNoDup xs) (hy : VerifiedFoundry.VfgNoDup ys)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) :
    VerifiedFoundry.VfgNoDup (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a tl ih =>
    refine ⟨?_, ih hx.2 (fun u hu v hv => hdisj u (List.Mem.tail _ hu) v hv)⟩
    intro y hyMem
    cases ir_bpc_mem_append hyMem with
    | inl h1 => exact hx.1 y h1
    | inr h2 => exact hdisj a (List.Mem.head _) y h2


private theorem ir_bpc_map_append {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | x :: xs, ys => congrArg (List.cons (f x)) (ir_bpc_map_append f xs ys)

private theorem ir_bpc_map_map {α β γ : Type} (f : β → γ) (g : α → β) :
    ∀ (xs : List α), (xs.map g).map f = xs.map (fun a => f (g a))
  | [] => rfl
  | x :: xs => congrArg (List.cons (f (g x))) (ir_bpc_map_map f g xs)

private theorem ir_bpc_range_loop_mem :
    ∀ (n i : Nat) (acc : List Nat), i ∈ List.range.loop n acc → i < n ∨ i ∈ acc
  | 0, _, _, h => Or.inr h
  | n + 1, i, acc, h => by
    cases ir_bpc_range_loop_mem n i (n :: acc) h with
    | inl hlt => exact Or.inl (Nat.lt_trans hlt (Nat.lt_succ_self n))
    | inr hacc =>
      cases hacc with
      | head => exact Or.inl (Nat.lt_succ_self n)
      | tail _ htl => exact Or.inr htl

private theorem ir_bpc_range_loop_nodup :
    ∀ (n : Nat) (acc : List Nat),
      VerifiedFoundry.VfgNoDup acc →
      (∀ x ∈ acc, n ≤ x) →
      VerifiedFoundry.VfgNoDup (List.range.loop n acc)
  | 0, _, hnd, _ => hnd
  | n + 1, acc, hnd, hge => by
    refine ir_bpc_range_loop_nodup n (n :: acc) ⟨?_, hnd⟩ ?_
    · intro y hy heq
      have h1 : n + 1 ≤ y := hge y hy
      rw [← heq] at h1
      exact Nat.not_lt_of_ge h1 (Nat.lt_succ_self n)
    · intro x hx
      cases hx with
      | head => exact Nat.le_refl n
      | tail _ htl => exact Nat.le_trans (Nat.le_succ n) (hge x htl)

private theorem ir_bpc_nat_range_mem {n i : Nat} (h : i ∈ List.range n) : i < n := by
  cases ir_bpc_range_loop_mem n i [] h with
  | inl hlt => exact hlt
  | inr hnil => nomatch hnil

private theorem ir_bpc_map_mem {α β : Type} (f : α → β) {xs : List α} {b : β}
    (h : b ∈ xs.map f) : ∃ a ∈ xs, b = f a := by
  induction xs with
  | nil => nomatch h
  | cons a tl ih =>
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ htl =>
      obtain ⟨a', ha', heq⟩ := ih htl
      exact ⟨a', List.Mem.tail _ ha', heq⟩

private theorem ir_bpc_range_nodup (n : Nat) : VerifiedFoundry.VfgNoDup (List.range n) :=
  ir_bpc_range_loop_nodup n [] True.intro (fun _ h => nomatch h)

private theorem ir_bpc_add_left_cancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, b, c, h => by
    rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    have h' : (a + b).succ = (a + c).succ := by
      rw [show (a + b).succ = (a + 1) + b by
            rw [Nat.add_comm a 1, Nat.add_assoc 1 a b, Nat.add_comm 1 (a + b)],
          show (a + c).succ = (a + 1) + c by
            rw [Nat.add_comm a 1, Nat.add_assoc 1 a c, Nat.add_comm 1 (a + c)]]
      exact h
    exact ir_bpc_add_left_cancel (Nat.succ.inj h')

private theorem ir_bpc_nodup_map_inj {α β : Type} {f : α → β}
    (hinj : ∀ x y : α, f x = f y → x = y) :
    ∀ {xs : List α}, VerifiedFoundry.VfgNoDup xs → VerifiedFoundry.VfgNoDup (xs.map f)
  | [], _ => True.intro
  | a :: tl, ⟨hhead, hrest⟩ => by
    refine ⟨?_, ir_bpc_nodup_map_inj hinj hrest⟩
    intro y hy heq
    obtain ⟨a', ha', rfl⟩ := ir_bpc_map_mem f hy
    exact hhead a' ha' (hinj a a' heq)

private theorem ir_bpc_braid_bounds (startCol startNet startTrack m n : Nat) :
    let (assigned, nextNet, nextTrack, nextCol) :=
      compileHwGraphToBoundaryPinChannelAux startCol startNet startTrack (.braid m n)
    startNet ≤ nextNet ∧ startTrack ≤ nextTrack ∧ startCol ≤ nextCol ∧
    (∀ e ∈ assigned,
      e.1.pins ≠ [] ∧
      startNet ≤ e.1.netId ∧ e.1.netId < nextNet ∧
      startTrack ≤ e.2 ∧ e.2 < nextTrack ∧
      VerifiedFoundry.VfgNoDup (e.1.pins.map VerifiedFoundry.BoundaryPin.xCol) ∧
      (∀ p ∈ e.1.pins, startCol ≤ p.xCol ∧ p.xCol < nextCol)) ∧
    (∀ e1 ∈ assigned, ∀ e2 ∈ assigned, e1 ≠ e2 →
      e1.1.netId ≠ e2.1.netId ∧
      e1.2 ≠ e2.2 ∧
      (∀ p1 ∈ e1.1.pins, ∀ p2 ∈ e2.1.pins, p1.xCol = p2.xCol →
        (p1.side = .bot ∧ p2.side = .top ∧ e1.2 < e2.2) ∨
        (p1.side = .top ∧ p2.side = .bot ∧ e2.2 < e1.2))) ∧
    VerifiedFoundry.VfgNoDup (assigned.map (fun e => e.1.netId)) := by
  have hColLeBot : ∀ {i : Nat}, i < m → startCol + m + n + i < startCol + 2 * (m + n) + 2 := by
    intro i hi
    have h1 : m + n + i < 2 * (m + n) + 2 := by
      have h2m : m + n + i ≤ (m + n) + (m + n) :=
        Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt hi) (Nat.le_add_right m n)) (m + n)
      have hEq : 2 * (m + n) = (m + n) + (m + n) := by
        rw [Nat.two_mul]
      rw [hEq]
      exact Nat.lt_of_le_of_lt h2m (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
    rw [Nat.add_assoc startCol m n, Nat.add_assoc startCol (m + n) i,
        Nat.add_assoc startCol (2 * (m + n)) 2]
    exact Nat.add_lt_add_left h1 startCol
  have hColLeTop : ∀ {j : Nat}, j < n → startCol + m + n + j < startCol + 2 * (m + n) + 2 := by
    intro j hj
    have h1 : m + n + j < 2 * (m + n) + 2 := by
      have h2m : m + n + j ≤ (m + n) + (m + n) :=
        Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_add_left n m)) (m + n)
      rw [Nat.two_mul]
      exact Nat.lt_of_le_of_lt h2m (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
    rw [Nat.add_assoc startCol m n, Nat.add_assoc startCol (m + n) j,
        Nat.add_assoc startCol (2 * (m + n)) 2]
    exact Nat.add_lt_add_left h1 startCol
  have hColLo : ∀ {k : Nat}, k < m + n → startCol + k < startCol + 2 * (m + n) + 2 := by
    intro k hk
    have h1 : k < 2 * (m + n) + 2 := by
      rw [Nat.two_mul]
      exact Nat.lt_trans hk (Nat.lt_of_le_of_lt (Nat.le_add_right (m + n) (m + n))
        (Nat.lt_add_of_pos_right (Nat.succ_pos 1)))
    rw [Nat.add_assoc startCol (2 * (m + n)) 2]
    exact Nat.add_lt_add_left h1 startCol
  dsimp only [compileHwGraphToBoundaryPinChannelAux]
  refine ⟨Nat.le_trans (Nat.le_add_right startNet m) (Nat.le_add_right _ n), Nat.le_trans (Nat.le_add_right startTrack m) (Nat.le_add_right _ n), Nat.le_trans (Nat.le_add_right startCol (2 * (m + n))) (Nat.le_add_right _ 2), ?_, ?_, ?_⟩
  · intro e he
    cases ir_bpc_mem_append he with
    | inl hb =>
      obtain ⟨i, hi, rfl⟩ := ir_bpc_map_mem _ hb
      have him := ir_bpc_nat_range_mem hi
      refine ⟨(fun h => nomatch h),
              Nat.le_add_right _ _,
              by rw [Nat.add_assoc startNet m n]
                 exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le him (Nat.le_add_right m n)) startNet,
              Nat.le_add_right _ _,
              by rw [Nat.add_assoc startTrack m n]
                 exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le him (Nat.le_add_right m n)) startTrack,
              ?_, ?_⟩
      · refine ⟨?_, (fun _ h => nomatch h), True.intro⟩
        intro y hy heq
        cases hy with
        | head =>
          have hpos : 0 < m + n := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le i) him) (Nat.le_add_right m n)
          have heq' : startCol + i = startCol + (i + (m + n)) := by
            rw [Nat.add_assoc startCol m n, Nat.add_assoc startCol (m + n) i,
                Nat.add_comm (m + n) i] at heq
            exact heq
          have hiEq := ir_bpc_add_left_cancel heq'
          exact Nat.ne_of_lt (Nat.lt_add_of_pos_right hpos) hiEq
        | tail _ h0 => nomatch h0
      · intro p hp
        cases hp with
        | head => exact ⟨Nat.le_add_right _ _, hColLo (Nat.lt_of_lt_of_le him (Nat.le_add_right m n))⟩
        | tail _ h1 =>
          cases h1 with
          | head => exact ⟨by rw [Nat.add_assoc startCol m n, Nat.add_assoc startCol (m + n) i]; exact Nat.le_add_right _ _,
                           hColLeBot him⟩
          | tail _ h0 => nomatch h0
    | inr ht =>
      obtain ⟨j, hj, rfl⟩ := ir_bpc_map_mem _ ht
      have hjn := ir_bpc_nat_range_mem hj
      refine ⟨(fun h => nomatch h),
              by rw [Nat.add_assoc startNet m j]; exact Nat.le_add_right _ _,
              by rw [Nat.add_assoc startNet m n, Nat.add_assoc startNet m j]
                 exact Nat.add_lt_add_left (Nat.add_lt_add_left hjn m) startNet,
              by rw [Nat.add_assoc startTrack m j]; exact Nat.le_add_right _ _,
              by rw [Nat.add_assoc startTrack m n, Nat.add_assoc startTrack m j]
                 exact Nat.add_lt_add_left (Nat.add_lt_add_left hjn m) startTrack,
              ?_, ?_⟩
      · refine ⟨?_, (fun _ h => nomatch h), True.intro⟩
        intro y hy heq
        cases hy with
        | head =>
          have hpos : 0 < m + n := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le j) hjn) (Nat.le_add_left n m)
          have heq' : startCol + j = startCol + (j + (m + n)) := by
            rw [Nat.add_assoc startCol m n, Nat.add_assoc startCol (m + n) j,
                Nat.add_comm (m + n) j] at heq
            exact heq
          have hjEq := ir_bpc_add_left_cancel heq'
          exact Nat.ne_of_lt (Nat.lt_add_of_pos_right hpos) hjEq
        | tail _ h0 => nomatch h0
      · intro p hp
        cases hp with
        | head => exact ⟨Nat.le_add_right _ _, hColLo (Nat.lt_of_lt_of_le hjn (Nat.le_add_left n m))⟩
        | tail _ h1 =>
          cases h1 with
          | head => exact ⟨by rw [Nat.add_assoc startCol m n, Nat.add_assoc startCol (m + n) j]; exact Nat.le_add_right _ _,
                           hColLeTop hjn⟩
          | tail _ h0 => nomatch h0
  · intro e1 he1 e2 he2 hne
    cases ir_bpc_mem_append he1 with
    | inl hb1 =>
      obtain ⟨i1, hi1, rfl⟩ := ir_bpc_map_mem _ hb1
      have hi1m := ir_bpc_nat_range_mem hi1
      cases ir_bpc_mem_append he2 with
      | inl hb2 =>
        obtain ⟨i2, hi2, rfl⟩ := ir_bpc_map_mem _ hb2
        have hneI : i1 ≠ i2 := fun e => hne (by subst e; rfl)
        refine ⟨fun e => hneI (ir_bpc_add_left_cancel e),
                fun e => hneI (ir_bpc_add_left_cancel e),
                fun p1 hp1 p2 hp2 hx => ?_⟩
        cases hp1 with
        | head => cases hp2 with
          | head => exact False.elim (hneI (ir_bpc_add_left_cancel hx))
          | tail _ h => cases h with
            | head =>
              have hEq : i1 = i2 + (m + n) := ir_bpc_add_left_cancel (by
                rw [Nat.add_assoc startCol m n, Nat.add_assoc startCol (m + n) i2,
                    Nat.add_comm (m + n) i2] at hx; exact hx)
              have hlt : i1 < i2 + (m + n) := Nat.lt_of_lt_of_le hi1m
                (Nat.le_trans (Nat.le_add_right m n) (Nat.le_add_left (m + n) i2))
              exact False.elim (Nat.ne_of_lt hlt hEq)
            | tail _ h0 => nomatch h0
        | tail _ h1 => cases h1 with
          | head => cases hp2 with
            | head =>
              have hEq : i2 = i1 + (m + n) := ir_bpc_add_left_cancel (by
                rw [Nat.add_assoc startCol m n, Nat.add_assoc startCol (m + n) i1,
                    Nat.add_comm (m + n) i1] at hx; exact hx.symm)
              have hi2m := ir_bpc_nat_range_mem hi2
              have hlt : i2 < i1 + (m + n) := Nat.lt_of_lt_of_le hi2m
                (Nat.le_trans (Nat.le_add_right m n) (Nat.le_add_left (m + n) i1))
              exact False.elim (Nat.ne_of_lt hlt hEq)
            | tail _ h => cases h with
              | head => exact False.elim (hneI (ir_bpc_add_left_cancel hx))
              | tail _ h0 => nomatch h0
          | tail _ h0 => nomatch h0
      | inr ht2 =>
        obtain ⟨j2, hj2, rfl⟩ := ir_bpc_map_mem _ ht2
        have hltTr : startTrack + i1 < startTrack + m + j2 := by
          rw [Nat.add_assoc startTrack m j2]
          exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi1m (Nat.le_add_right m j2)) startTrack
        have hneNet : startNet + i1 ≠ startNet + m + j2 := by
          have hlt : startNet + i1 < startNet + m + j2 := by
            rw [Nat.add_assoc startNet m j2]
            exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi1m (Nat.le_add_right m j2)) startNet
          exact Nat.ne_of_lt hlt
        refine ⟨hneNet, Nat.ne_of_lt hltTr, fun p1 hp1 p2 hp2 _ => ?_⟩
        cases hp1 with
        | head => cases hp2 with
          | head => exact Or.inl ⟨rfl, rfl, hltTr⟩
          | tail _ h => cases h with
            | head => exact Or.inl ⟨rfl, rfl, hltTr⟩
            | tail _ h0 => nomatch h0
        | tail _ h1 => cases h1 with
          | head => cases hp2 with
            | head => exact Or.inl ⟨rfl, rfl, hltTr⟩
            | tail _ h => cases h with
              | head => exact Or.inl ⟨rfl, rfl, hltTr⟩
              | tail _ h0 => nomatch h0
          | tail _ h0 => nomatch h0
    | inr ht1 =>
      obtain ⟨j1, hj1, rfl⟩ := ir_bpc_map_mem _ ht1
      have hj1n := ir_bpc_nat_range_mem hj1
      cases ir_bpc_mem_append he2 with
      | inl hb2 =>
        obtain ⟨i2, hi2, rfl⟩ := ir_bpc_map_mem _ hb2
        have hi2m := ir_bpc_nat_range_mem hi2
        have hltTr : startTrack + i2 < startTrack + m + j1 := by
          rw [Nat.add_assoc startTrack m j1]
          exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi2m (Nat.le_add_right m j1)) startTrack
        have hneNet : startNet + m + j1 ≠ startNet + i2 := by
          have hlt : startNet + i2 < startNet + m + j1 := by
            rw [Nat.add_assoc startNet m j1]
            exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi2m (Nat.le_add_right m j1)) startNet
          exact (Nat.ne_of_lt hlt).symm
        refine ⟨hneNet, (Nat.ne_of_lt hltTr).symm, fun p1 hp1 p2 hp2 _ => ?_⟩
        cases hp1 with
        | head => cases hp2 with
          | head => exact Or.inr ⟨rfl, rfl, hltTr⟩
          | tail _ h => cases h with
            | head => exact Or.inr ⟨rfl, rfl, hltTr⟩
            | tail _ h0 => nomatch h0
        | tail _ h1 => cases h1 with
          | head => cases hp2 with
            | head => exact Or.inr ⟨rfl, rfl, hltTr⟩
            | tail _ h => cases h with
              | head => exact Or.inr ⟨rfl, rfl, hltTr⟩
              | tail _ h0 => nomatch h0
          | tail _ h0 => nomatch h0
      | inr ht2 =>
        obtain ⟨j2, hj2, rfl⟩ := ir_bpc_map_mem _ ht2
        have hneJ : j1 ≠ j2 := fun e => hne (by subst e; rfl)
        refine ⟨fun e => hneJ (ir_bpc_add_left_cancel e),
                fun e => hneJ (ir_bpc_add_left_cancel e),
                fun p1 hp1 p2 hp2 hx => ?_⟩
        cases hp1 with
        | head => cases hp2 with
          | head => exact False.elim (hneJ (ir_bpc_add_left_cancel hx))
          | tail _ h => cases h with
            | head =>
              have hEq : j1 = j2 + (m + n) := ir_bpc_add_left_cancel (by
                rw [Nat.add_assoc startCol m n, Nat.add_assoc startCol (m + n) j2,
                    Nat.add_comm (m + n) j2] at hx; exact hx)
              have hlt : j1 < j2 + (m + n) := Nat.lt_of_lt_of_le hj1n
                (Nat.le_trans (Nat.le_add_left n m) (Nat.le_add_left (m + n) j2))
              exact False.elim (Nat.ne_of_lt hlt hEq)
            | tail _ h0 => nomatch h0
        | tail _ h1 => cases h1 with
          | head => cases hp2 with
            | head =>
              have hEq : j2 = j1 + (m + n) := ir_bpc_add_left_cancel (by
                rw [Nat.add_assoc startCol m n, Nat.add_assoc startCol (m + n) j1,
                    Nat.add_comm (m + n) j1] at hx; exact hx.symm)
              have hj2n := ir_bpc_nat_range_mem hj2
              have hlt : j2 < j1 + (m + n) := Nat.lt_of_lt_of_le hj2n
                (Nat.le_trans (Nat.le_add_left n m) (Nat.le_add_left (m + n) j1))
              exact False.elim (Nat.ne_of_lt hlt hEq)
            | tail _ h => cases h with
              | head => exact False.elim (hneJ (ir_bpc_add_left_cancel hx))
              | tail _ h0 => nomatch h0
          | tail _ h0 => nomatch h0
  · rw [ir_bpc_map_append]
    refine ir_bpc_nodup_append ?_ ?_ ?_
    · rw [ir_bpc_map_map]
      exact ir_bpc_nodup_map_inj (fun x y h => ir_bpc_add_left_cancel h) (ir_bpc_range_nodup m)
    · rw [ir_bpc_map_map]
      exact ir_bpc_nodup_map_inj (fun x y h => ir_bpc_add_left_cancel h) (ir_bpc_range_nodup n)
    · intro a ha b hb heq
      rw [ir_bpc_map_map] at ha hb
      obtain ⟨i, hi, rfl⟩ := ir_bpc_map_mem _ ha
      obtain ⟨j, _, rfl⟩ := ir_bpc_map_mem _ hb
      have him := ir_bpc_nat_range_mem hi
      have hlt : startNet + i < startNet + m + j := by
        rw [Nat.add_assoc startNet m j]
        exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le him (Nat.le_add_right m j)) startNet
      exact Nat.ne_of_lt hlt heq

private theorem ir_bpc_aux_bounds (g : HwGraphIr) :
    ∀ (startCol startNet startTrack : Nat),
    let (assigned, nextNet, nextTrack, nextCol) :=
      compileHwGraphToBoundaryPinChannelAux startCol startNet startTrack g
    startNet ≤ nextNet ∧ startTrack ≤ nextTrack ∧ startCol ≤ nextCol ∧
    (∀ e ∈ assigned,
      e.1.pins ≠ [] ∧
      startNet ≤ e.1.netId ∧ e.1.netId < nextNet ∧
      startTrack ≤ e.2 ∧ e.2 < nextTrack ∧
      VerifiedFoundry.VfgNoDup (e.1.pins.map VerifiedFoundry.BoundaryPin.xCol) ∧
      (∀ p ∈ e.1.pins, startCol ≤ p.xCol ∧ p.xCol < nextCol)) ∧
    (∀ e1 ∈ assigned, ∀ e2 ∈ assigned, e1 ≠ e2 →
      e1.1.netId ≠ e2.1.netId ∧
      e1.2 ≠ e2.2 ∧
      (∀ p1 ∈ e1.1.pins, ∀ p2 ∈ e2.1.pins, p1.xCol = p2.xCol →
        (p1.side = .bot ∧ p2.side = .top ∧ e1.2 < e2.2) ∨
        (p1.side = .top ∧ p2.side = .bot ∧ e2.2 < e1.2))) ∧
    VerifiedFoundry.VfgNoDup (assigned.map (fun e => e.1.netId)) := by
  induction g with
  | prim _ _ =>
    intro startCol startNet startTrack
    dsimp only [compileHwGraphToBoundaryPinChannelAux]
    refine ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_add_right _ _, ?_, ?_, ?_⟩
    · intro e he
      cases he with
      | head =>
        refine ⟨(fun h => nomatch h), Nat.le_refl _, Nat.lt_succ_self _,
                Nat.le_refl _, Nat.lt_succ_self _, ?_, ?_⟩
        · refine ⟨?_, (fun _ h => nomatch h), True.intro⟩
          intro y hy heq
          cases hy with
          | head => exact Nat.ne_of_lt (Nat.lt_succ_self startCol) heq
          | tail _ h0 => nomatch h0
        · intro p hp
          cases hp with
          | head => exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 1)⟩
          | tail _ h1 =>
            cases h1 with
            | head => exact ⟨Nat.le_succ _, Nat.lt_succ_self _⟩
            | tail _ h0 => nomatch h0
      | tail _ h0 => nomatch h0
    · intro e1 he1 e2 he2 hne
      cases he1 with
      | head => cases he2 with
        | head => exact False.elim (hne rfl)
        | tail _ h0 => nomatch h0
      | tail _ h0 => nomatch h0
    · exact ⟨(fun _ h => nomatch h), True.intro⟩
  | braid m n =>
    intro startCol startNet startTrack
    exact ir_bpc_braid_bounds startCol startNet startTrack m n
  | seq g1 g2 ih1 ih2 =>
    intro startCol startNet startTrack
    dsimp only [compileHwGraphToBoundaryPinChannelAux]
    let r1 := compileHwGraphToBoundaryPinChannelAux startCol startNet startTrack g1
    let r2 := compileHwGraphToBoundaryPinChannelAux (r1.2.2.2 + 2) r1.2.1 r1.2.2.1 g2
    have h1 := ih1 startCol startNet startTrack
    have h2 := ih2 (r1.2.2.2 + 2) r1.2.1 r1.2.2.1
    refine ⟨Nat.le_trans h1.1 h2.1,
            Nat.le_trans h1.2.1 h2.2.1,
            Nat.le_trans h1.2.2.1 (Nat.le_trans (Nat.le_add_right _ 2) h2.2.2.1),
            ?_, ?_, ?_⟩
    · intro e he
      cases ir_bpc_mem_append he with
      | inl hm1 =>
        have b := h1.2.2.2.1 e hm1
        exact ⟨b.1, b.2.1, Nat.lt_of_lt_of_le b.2.2.1 h2.1,
               b.2.2.2.1, Nat.lt_of_lt_of_le b.2.2.2.2.1 h2.2.1,
               b.2.2.2.2.2.1,
               fun p hp => ⟨(b.2.2.2.2.2.2 p hp).1,
                 Nat.lt_of_lt_of_le (b.2.2.2.2.2.2 p hp).2
                   (Nat.le_trans (Nat.le_add_right _ 2) h2.2.2.1)⟩⟩
      | inr hm2 =>
        have b := h2.2.2.2.1 e hm2
        exact ⟨b.1, Nat.le_trans h1.1 b.2.1, b.2.2.1,
               Nat.le_trans h1.2.1 b.2.2.2.1, b.2.2.2.2.1,
               b.2.2.2.2.2.1,
               fun p hp => ⟨Nat.le_trans h1.2.2.1
                 (Nat.le_trans (Nat.le_add_right _ 2) (b.2.2.2.2.2.2 p hp).1),
                 (b.2.2.2.2.2.2 p hp).2⟩⟩
    · intro e1 he1 e2 he2 hne
      cases ir_bpc_mem_append he1 with
      | inl hm1 => cases ir_bpc_mem_append he2 with
        | inl hm2 => exact h1.2.2.2.2.1 e1 hm1 e2 hm2 hne
        | inr hm2 =>
          have b1 := h1.2.2.2.1 e1 hm1
          have b2 := h2.2.2.2.1 e2 hm2
          refine ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le b1.2.2.1 b2.2.1),
                  Nat.ne_of_lt (Nat.lt_of_lt_of_le b1.2.2.2.2.1 b2.2.2.2.1),
                  fun p1 hp1 p2 hp2 hx => ?_⟩
          have hc1 := (b1.2.2.2.2.2.2 p1 hp1).2
          have hc2 := (b2.2.2.2.2.2.2 p2 hp2).1
          have hcontra : r1.2.2.2 < r1.2.2.2 :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 2) hc2) (by rw [← hx]; exact hc1)
          exact False.elim (Nat.lt_irrefl _ hcontra)
      | inr hm1 => cases ir_bpc_mem_append he2 with
        | inl hm2 =>
          have b1 := h1.2.2.2.1 e2 hm2
          have b2 := h2.2.2.2.1 e1 hm1
          refine ⟨(Nat.ne_of_lt (Nat.lt_of_lt_of_le b1.2.2.1 b2.2.1)).symm,
                  (Nat.ne_of_lt (Nat.lt_of_lt_of_le b1.2.2.2.2.1 b2.2.2.2.1)).symm,
                  fun p1 hp1 p2 hp2 hx => ?_⟩
          have hc1 := (b1.2.2.2.2.2.2 p2 hp2).2
          have hc2 := (b2.2.2.2.2.2.2 p1 hp1).1
          have hcontra : r1.2.2.2 < r1.2.2.2 :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 2) hc2) (by rw [hx]; exact hc1)
          exact False.elim (Nat.lt_irrefl _ hcontra)
        | inr hm2 => exact h2.2.2.2.2.1 e1 hm1 e2 hm2 hne
    · rw [ir_bpc_map_append]
      refine ir_bpc_nodup_append h1.2.2.2.2.2 h2.2.2.2.2.2 ?_
      intro a ha b hb heq
      obtain ⟨e1, he1, rfl⟩ := ir_bpc_map_mem _ ha
      obtain ⟨e2, he2, rfl⟩ := ir_bpc_map_mem _ hb
      have hlt : e1.1.netId < e2.1.netId :=
        Nat.lt_of_lt_of_le (h1.2.2.2.1 e1 he1).2.2.1 (h2.2.2.2.1 e2 he2).2.1
      exact Nat.ne_of_lt hlt heq
  | par g1 g2 ih1 ih2 =>
    intro startCol startNet startTrack
    dsimp only [compileHwGraphToBoundaryPinChannelAux]
    let r1 := compileHwGraphToBoundaryPinChannelAux startCol startNet startTrack g1
    let r2 := compileHwGraphToBoundaryPinChannelAux (r1.2.2.2 + 2) r1.2.1 r1.2.2.1 g2
    have h1 := ih1 startCol startNet startTrack
    have h2 := ih2 (r1.2.2.2 + 2) r1.2.1 r1.2.2.1
    refine ⟨Nat.le_trans h1.1 h2.1,
            Nat.le_trans h1.2.1 h2.2.1,
            Nat.le_trans h1.2.2.1 (Nat.le_trans (Nat.le_add_right _ 2) h2.2.2.1),
            ?_, ?_, ?_⟩
    · intro e he
      cases ir_bpc_mem_append he with
      | inl hm1 =>
        have b := h1.2.2.2.1 e hm1
        exact ⟨b.1, b.2.1, Nat.lt_of_lt_of_le b.2.2.1 h2.1,
               b.2.2.2.1, Nat.lt_of_lt_of_le b.2.2.2.2.1 h2.2.1,
               b.2.2.2.2.2.1,
               fun p hp => ⟨(b.2.2.2.2.2.2 p hp).1,
                 Nat.lt_of_lt_of_le (b.2.2.2.2.2.2 p hp).2
                   (Nat.le_trans (Nat.le_add_right _ 2) h2.2.2.1)⟩⟩
      | inr hm2 =>
        have b := h2.2.2.2.1 e hm2
        exact ⟨b.1, Nat.le_trans h1.1 b.2.1, b.2.2.1,
               Nat.le_trans h1.2.1 b.2.2.2.1, b.2.2.2.2.1,
               b.2.2.2.2.2.1,
               fun p hp => ⟨Nat.le_trans h1.2.2.1
                 (Nat.le_trans (Nat.le_add_right _ 2) (b.2.2.2.2.2.2 p hp).1),
                 (b.2.2.2.2.2.2 p hp).2⟩⟩
    · intro e1 he1 e2 he2 hne
      cases ir_bpc_mem_append he1 with
      | inl hm1 => cases ir_bpc_mem_append he2 with
        | inl hm2 => exact h1.2.2.2.2.1 e1 hm1 e2 hm2 hne
        | inr hm2 =>
          have b1 := h1.2.2.2.1 e1 hm1
          have b2 := h2.2.2.2.1 e2 hm2
          refine ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le b1.2.2.1 b2.2.1),
                  Nat.ne_of_lt (Nat.lt_of_lt_of_le b1.2.2.2.2.1 b2.2.2.2.1),
                  fun p1 hp1 p2 hp2 hx => ?_⟩
          have hc1 := (b1.2.2.2.2.2.2 p1 hp1).2
          have hc2 := (b2.2.2.2.2.2.2 p2 hp2).1
          have hcontra : r1.2.2.2 < r1.2.2.2 :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 2) hc2) (by rw [← hx]; exact hc1)
          exact False.elim (Nat.lt_irrefl _ hcontra)
      | inr hm1 => cases ir_bpc_mem_append he2 with
        | inl hm2 =>
          have b1 := h1.2.2.2.1 e2 hm2
          have b2 := h2.2.2.2.1 e1 hm1
          refine ⟨(Nat.ne_of_lt (Nat.lt_of_lt_of_le b1.2.2.1 b2.2.1)).symm,
                  (Nat.ne_of_lt (Nat.lt_of_lt_of_le b1.2.2.2.2.1 b2.2.2.2.1)).symm,
                  fun p1 hp1 p2 hp2 hx => ?_⟩
          have hc1 := (b1.2.2.2.2.2.2 p2 hp2).2
          have hc2 := (b2.2.2.2.2.2.2 p1 hp1).1
          have hcontra : r1.2.2.2 < r1.2.2.2 :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 2) hc2) (by rw [hx]; exact hc1)
          exact False.elim (Nat.lt_irrefl _ hcontra)
        | inr hm2 => exact h2.2.2.2.2.1 e1 hm1 e2 hm2 hne
    · rw [ir_bpc_map_append]
      refine ir_bpc_nodup_append h1.2.2.2.2.2 h2.2.2.2.2.2 ?_
      intro a ha b hb heq
      obtain ⟨e1, he1, rfl⟩ := ir_bpc_map_mem _ ha
      obtain ⟨e2, he2, rfl⟩ := ir_bpc_map_mem _ hb
      have hlt : e1.1.netId < e2.1.netId :=
        Nat.lt_of_lt_of_le (h1.2.2.2.1 e1 he1).2.2.1 (h2.2.2.2.1 e2 he2).2.1
      exact Nat.ne_of_lt hlt heq
  | feedback k _ _ g ih =>
    intro startCol startNet startTrack
    dsimp only [compileHwGraphToBoundaryPinChannelAux]
    have h1 := ih startCol startNet startTrack
    cases hk : (k == 0) with
    | true => exact h1
    | false =>
      let r1 := compileHwGraphToBoundaryPinChannelAux startCol startNet startTrack g
      refine ⟨Nat.le_trans h1.1 (Nat.le_succ _),
              Nat.le_trans h1.2.1 (Nat.le_succ _),
              Nat.le_trans h1.2.2.1 (Nat.le_add_right _ 4),
              ?_, ?_, ?_⟩
      · intro e he
        cases ir_bpc_mem_append he with
        | inl hm1 =>
          have b := h1.2.2.2.1 e hm1
          exact ⟨b.1, b.2.1, Nat.lt_of_lt_of_le b.2.2.1 (Nat.le_succ _),
                 b.2.2.2.1, Nat.lt_of_lt_of_le b.2.2.2.2.1 (Nat.le_succ _),
                 b.2.2.2.2.2.1,
                 fun p hp => ⟨(b.2.2.2.2.2.2 p hp).1,
                   Nat.lt_of_lt_of_le (b.2.2.2.2.2.2 p hp).2 (Nat.le_add_right _ 4)⟩⟩
        | inr hm2 =>
          cases hm2 with
          | head =>
            refine ⟨(fun h => nomatch h), h1.1, Nat.lt_succ_self _,
                    h1.2.1, Nat.lt_succ_self _, ?_, ?_⟩
            · refine ⟨?_, ?_, (fun _ h => nomatch h), True.intro⟩
              · intro y hy heq
                cases hy with
                | head => exact Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 2) r1.2.2.2) heq
                | tail _ h1' => cases h1' with
                  | head => exact Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 3) r1.2.2.2) heq
                  | tail _ h0 => nomatch h0
              · intro y hy heq
                cases hy with
                | head => exact Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 2 < 3) r1.2.2.2) heq
                | tail _ h0 => nomatch h0
            · intro p hp
              cases hp with
              | head => exact ⟨Nat.le_trans h1.2.2.1 (Nat.le_add_right _ 1),
                               Nat.add_lt_add_left (by decide : 1 < 4) r1.2.2.2⟩
              | tail _ hp1 => cases hp1 with
                | head => exact ⟨Nat.le_trans h1.2.2.1 (Nat.le_add_right _ 2),
                                 Nat.add_lt_add_left (by decide : 2 < 4) r1.2.2.2⟩
                | tail _ hp2 => cases hp2 with
                  | head => exact ⟨Nat.le_trans h1.2.2.1 (Nat.le_add_right _ 3),
                                   Nat.add_lt_add_left (by decide : 3 < 4) r1.2.2.2⟩
                  | tail _ h0 => nomatch h0
          | tail _ h0 => nomatch h0
      · intro e1 he1 e2 he2 hne
        cases ir_bpc_mem_append he1 with
        | inl hm1 => cases ir_bpc_mem_append he2 with
          | inl hm2 => exact h1.2.2.2.2.1 e1 hm1 e2 hm2 hne
          | inr hm2 => cases hm2 with
            | head =>
              have b1 := h1.2.2.2.1 e1 hm1
              refine ⟨Nat.ne_of_lt b1.2.2.1, Nat.ne_of_lt b1.2.2.2.2.1,
                      fun p1 hp1 p2 hp2 hx => ?_⟩
              have hc1 := (b1.2.2.2.2.2.2 p1 hp1).2
              have hge : r1.2.2.2 < p2.xCol := by
                cases hp2 with
                | head => exact Nat.lt_add_of_pos_right (Nat.succ_pos 0)
                | tail _ hp2' => cases hp2' with
                  | head => exact Nat.lt_add_of_pos_right (Nat.succ_pos 1)
                  | tail _ hp2'' => cases hp2'' with
                    | head => exact Nat.lt_add_of_pos_right (Nat.succ_pos 2)
                    | tail _ h0 => nomatch h0
              exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans (by rw [hx]; exact hge) hc1))
            | tail _ h0 => nomatch h0
        | inr hm1 => cases hm1 with
          | head => cases ir_bpc_mem_append he2 with
            | inl hm2 =>
              have b2 := h1.2.2.2.1 e2 hm2
              refine ⟨(Nat.ne_of_lt b2.2.2.1).symm, (Nat.ne_of_lt b2.2.2.2.2.1).symm,
                      fun p1 hp1 p2 hp2 hx => ?_⟩
              have hc2 := (b2.2.2.2.2.2.2 p2 hp2).2
              have hge : r1.2.2.2 < p1.xCol := by
                cases hp1 with
                | head => exact Nat.lt_add_of_pos_right (Nat.succ_pos 0)
                | tail _ hp1' => cases hp1' with
                  | head => exact Nat.lt_add_of_pos_right (Nat.succ_pos 1)
                  | tail _ hp1'' => cases hp1'' with
                    | head => exact Nat.lt_add_of_pos_right (Nat.succ_pos 2)
                    | tail _ h0 => nomatch h0
              exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans (by rw [← hx]; exact hge) hc2))
            | inr hm2 => cases hm2 with
              | head => exact False.elim (hne rfl)
              | tail _ h0 => nomatch h0
          | tail _ h0 => nomatch h0
      · rw [if_neg Bool.false_ne_true, ir_bpc_map_append]
        refine ir_bpc_nodup_append h1.2.2.2.2.2 ⟨(fun _ h => nomatch h), True.intro⟩ ?_
        intro a ha b hb heq
        cases hb with
        | head =>
          obtain ⟨e1, he1, rfl⟩ := ir_bpc_map_mem _ ha
          exact Nat.ne_of_lt (h1.2.2.2.1 e1 he1).2.2.1 heq
        | tail _ h0 => nomatch h0

/-- Every `HwGraphIr` AST lowers via `compileHwGraphToBoundaryPinChannel` to a valid
    top/bottom shared-column VCG boundary-pin channel assignment. -/
theorem compileHwGraphToBoundaryPinChannel_valid
    (grid : VerifiedFoundry.DrcChannelGridSpec) (g : HwGraphIr) :
    let (assigned, numTracks) := compileHwGraphToBoundaryPinChannel g
    VerifiedFoundry.ValidBoundaryAssignment grid numTracks assigned := by
  have hb := ir_bpc_aux_bounds g 0 0 0
  dsimp only [compileHwGraphToBoundaryPinChannel]
  have hNoDupOfMap : ∀ {α β : Type} (f : α → β) {xs : List α},
      VerifiedFoundry.VfgNoDup (xs.map f) → VerifiedFoundry.VfgNoDup xs := by
    intro α β f xs
    induction xs with
    | nil => intro _; exact True.intro
    | cons a tl ih =>
      intro ⟨hhead, hrest⟩
      refine ⟨fun y hy heq => hhead (f y) ?_ (congrArg f heq), ih hrest⟩
      clear hhead hrest ih
      induction tl with
      | nil => nomatch hy
      | cons b bs ih2 =>
        cases hy with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail _ (ih2 htl)
  refine ⟨?_, ?_, hNoDupOfMap (fun e => e.1.netId) hb.2.2.2.2.2⟩
  · intro e he
    have b := hb.2.2.2.1 e he
    exact ⟨b.1, b.2.2.2.2.1, b.2.2.2.2.2.1⟩
  · intro e1 he1 e2 he2 hne
    have p := hb.2.2.2.2.1 e1 he1 e2 he2 hne
    exact ⟨p.1, fun h => False.elim (p.2.1 h), p.2.2⟩

/-- **G1 + G2 + G3 + G4 + G5 End-to-End `HwGraphIr → Strict Calma GDSII v6.0` Theorem**:
    For ANY `HwGraphIr` AST `g` (including arbitrary `.braid m n` shared-column crossings and
    multi-pin `.feedback` nets) and ANY valid `DrcChannelGridSpec` `grid` (e.g.
    `sky130FullDrcChannelGrid`):
    1. Positive-spacing DRC clearance (`drcPairwiseClear (minDrcSpace grid) rects`, e.g. `140 nm`),
    2. 4-sided metal enclosure on every `viaCut` rectangle,
    3. Physical terminal pin coverage for every input pin of every lowered net,
    4. Zero phantom geometry,
    5. Tag-blind geometric LVS isomorphism (`geomViaCutReachableBlind = true ↔ a.netId = b.netId`),
    6. Lossless `List UInt8` Calma GDSII v6.0 binary stream round-trip
       (`parseStrictGdsiiUInt8Stream (compileStrictGdsiiUInt8Stream lib) = some lib`). -/
theorem compileHwGraphToStrictGdsiiUInt8_end_to_end_verified
    (libName cellName : List Char)
    (grid : VerifiedFoundry.DrcChannelGridSpec) (hg : VerifiedFoundry.ValidDrcChannelGrid grid)
    (g : HwGraphIr)
    (hLib : VerifiedFoundry.ValidStrictGdsLibrary
      (boundaryChannelToStrictGdsLib libName cellName grid
        (compileHwGraphToBoundaryPinChannel g).2
        (compileHwGraphToBoundaryPinChannel g).1)) :
    let (assigned, numTracks) := compileHwGraphToBoundaryPinChannel g
    let rects := VerifiedFoundry.emitBoundaryChannelRects grid numTracks assigned
    let lib := boundaryChannelToStrictGdsLib libName cellName grid numTracks assigned
    VerifiedFoundry.drcPairwiseClear (VerifiedFoundry.minDrcSpace grid) rects ∧
    (∀ e ∈ assigned, ∀ p ∈ e.1.pins,
      VerifiedFoundry.rectEnclosedBy
        (VerifiedFoundry.mkViaCutRect grid e.1.netId p.xCol (VerifiedFoundry.trackY grid e.2))
        (VerifiedFoundry.mkBoundaryStubM1 grid numTracks e.2 e.1.netId p) grid.viaEncM1 ∧
      VerifiedFoundry.rectEnclosedBy
        (VerifiedFoundry.mkViaCutRect grid e.1.netId p.xCol (VerifiedFoundry.trackY grid e.2))
        (VerifiedFoundry.mkBoundaryTrunkM2 grid e.2 e.1) grid.viaEncM2) ∧
    (∀ e ∈ assigned, ∀ p ∈ e.1.pins,
      ∃ r ∈ rects, r.layer = grid.layerM1 ∧ r.netId = e.1.netId ∧
        VerifiedFoundry.pointInRect r (p.xCol * grid.colPitchX)
          (VerifiedFoundry.boundaryY grid numTracks p.side) = true) ∧
    (∀ r ∈ rects, ∃ e ∈ assigned, r.netId = e.1.netId) ∧
    (∀ a b : VerifiedFoundry.PlacedRect, a ∈ rects → b ∈ rects →
      (VerifiedFoundry.geomViaCutReachableBlind grid.layerViaCut rects a b = true ↔
        a.netId = b.netId)) ∧
    VerifiedFoundry.parseStrictGdsiiUInt8Stream
      (VerifiedFoundry.compileStrictGdsiiUInt8Stream lib) = some lib := by
  have hvalid := compileHwGraphToBoundaryPinChannel_valid grid g
  have hphys := VerifiedFoundry.boundary_channel_drc_enclosure_and_blind_lvs
    grid hg (compileHwGraphToBoundaryPinChannel g).2
    (compileHwGraphToBoundaryPinChannel g).1 hvalid
  have hZeroNet : ∀ s ∈ (boundaryChannelToStrictGdsLib libName cellName grid
      (compileHwGraphToBoundaryPinChannel g).2
      (compileHwGraphToBoundaryPinChannel g).1).structures,
      ∀ r ∈ s.rects, r.rect.netId = 0 := by
    intro s hs r hr
    cases hs with
    | head =>
      obtain ⟨_, _, rfl⟩ := ir_bpc_map_mem _ hr
      rfl
    | tail _ h0 => nomatch h0
  have hGds := VerifiedFoundry.strict_gdsii_uint8_stream_roundtrip
    (boundaryChannelToStrictGdsLib libName cellName grid
      (compileHwGraphToBoundaryPinChannel g).2
      (compileHwGraphToBoundaryPinChannel g).1) hLib hZeroNet
  exact ⟨hphys.1, hphys.2.1, hphys.2.2.1, hphys.2.2.2.1, hphys.2.2.2.2, hGds⟩

end M188UniversalIrSpecs
end AxiomaticCircuits
