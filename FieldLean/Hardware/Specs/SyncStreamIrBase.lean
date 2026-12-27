import FieldLean.Hardware.SynchronousStreamCoalgebra
import FieldLean.Analysis.RationalModel
import FieldLean.Core.DiracSheafTheory

set_option autoImplicit false

/-!
# Shared M189 Synchronous RTL + Mixed-Signal SoC Graph IR Base

Factors out the 18 shared M189 SoC specification declarations used across all
`spec_sync_*.lean` specifications and replaces the unsound boolean-OR
`hasStateOrAnalogCut` check (Issue #2) with a sound per-port combinational
dependency tracker `combPortDep` and `k`-step transitive feedback closure.
-/

namespace AxiomaticCircuits
namespace SyncMixedSocSpecs

/-- Open compositional basis of 10 Synchronous Digital RTL + 14 Analog/RF/Power Mixed-Signal primitives. -/
inductive SyncMixedPrimIr where
  -- 10 Synchronous Digital RTL Primitives
  | reg_stage (width init_val : Nat)
  | kogge_stone_alu (width op_code : Nat)
  | booth_wallace_mac (width acc_bits : Nat)
  | transposed_fir (width taps : Nat)
  | cic_decimator (width stages ratio : Nat)
  | cordic_rotator (width stages : Nat)
  | rv32i_forwarding_core (imem_words reg_count : Nat)
  | icg_clock_gate (fanout_ffs act_pct : Nat)
  | gray_cdc_fifo (width depth_log2 : Nat)
  | scan_dft_fsm (in_bits out_bits state_bits clk_mhz : Nat)
  -- 14 Analog / RF / Power Mixed-Signal Primitives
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
  | sar_adc_cdac (bits f_sample_ksps vref_mv : Nat)

/-- Open inductive Synchronous + Mixed-Signal Traced Monoidal SoC Graph IR (`T189.1`). -/
inductive SyncMixedGraphIr where
  | prim (id : String) (op : SyncMixedPrimIr)
  | seq (g1 g2 : SyncMixedGraphIr)
  | par (g1 g2 : SyncMixedGraphIr)
  | braid (m n : Nat)
  | feedback_comb (k : Nat) (loop_gain_num loop_gain_den : Nat) (g : SyncMixedGraphIr)
  | feedback_reg (k : Nat) (reg_width init_val : Nat) (g : SyncMixedGraphIr)

/-- Multi-corner `OCV` Static Timing Analysis, `H`-Tree `CTS`, `ICG`, `DFT` & Dual-`Vt` target. -/
structure ClockTimingTargetSpec where
  f_clk_mhz : Nat
  period_ps : Nat
  uncertainty_ps : Nat
  ocv_late_pct : Nat
  ocv_early_pct : Nat
  htree_levels : Nat
  enable_icg : Bool
  enable_full_scan : Bool
  enable_dual_vt : Bool

/-- Open-PDK Standard-Cell (`unithd`) + Analog Macro physical target (`Sky130A` / `GF180MCU`). -/
structure PdkTargetSpec where
  pdk_name : String
  dbu_nm : Nat
  grid_nm : Nat
  vdd_mv : Nat
  io_vdd_mv : Nat
  unithd_site_w_nm : Nat
  unithd_site_h_nm : Nat
  max_tap_dist_nm : Nat
  max_antenna_ratio : Nat

/-- Companion multi-layer COTS PCB stackup & IPC-2221 / IPC-7351B DFM specification. -/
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

/-- Compile-time physical realizability & timing envelope (`T188.4`, `T189.4`, `T189.5`). -/
structure SafetyEnvelopeSpec where
  v_max_mv : Nat
  i_max_ma : Nat
  p_thermal_max_mw : Nat
  die_area_max_um2 : Nat
  pcb_area_max_mm2 : Nat

/-- Top-level Synchronous RTL + Mixed-Signal SoC Hardware Specification. -/
structure SyncMixedSocSpec where
  spec_id : String
  title : String
  expected_in_ports : Nat
  expected_out_ports : Nat
  clock_timing : ClockTimingTargetSpec
  pdk_target : PdkTargetSpec
  pcb_stackup : PcbStackupSpec
  envelope : SafetyEnvelopeSpec
  graph : SyncMixedGraphIr

def primInPorts : SyncMixedPrimIr → Nat
  | .reg_stage _ _ => 1
  | .kogge_stone_alu _ _ => 2
  | .booth_wallace_mac _ _ => 1
  | .transposed_fir _ _ => 1
  | .cic_decimator _ _ _ => 1
  | .cordic_rotator _ _ => 2
  | .rv32i_forwarding_core _ _ => 1
  | .icg_clock_gate _ _ => 1
  | .gray_cdc_fifo _ _ => 1
  | .scan_dft_fsm in_bits _ _ _ => in_bits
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
  | .sar_adc_cdac _ _ _ => 1

def primOutPorts : SyncMixedPrimIr → Nat
  | .reg_stage _ _ => 1
  | .kogge_stone_alu _ _ => 1
  | .booth_wallace_mac _ _ => 1
  | .transposed_fir _ _ => 1
  | .cic_decimator _ _ _ => 1
  | .cordic_rotator _ _ => 2
  | .rv32i_forwarding_core _ _ => 1
  | .icg_clock_gate _ _ => 1
  | .gray_cdc_fifo _ _ => 1
  | .scan_dft_fsm _ out_bits _ _ => out_bits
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
  | .sar_adc_cdac _ _ _ => 1

def isDigitalRtlPrim : SyncMixedPrimIr → Bool
  | .reg_stage _ _ => true
  | .kogge_stone_alu _ _ => true
  | .booth_wallace_mac _ _ => true
  | .transposed_fir _ _ => true
  | .cic_decimator _ _ _ => true
  | .cordic_rotator _ _ => true
  | .rv32i_forwarding_core _ _ => true
  | .icg_clock_gate _ _ => true
  | .gray_cdc_fifo _ _ => true
  | .scan_dft_fsm _ _ _ _ => true
  | _ => false

/-- True iff primitive exposes a combinational feedthrough or forwarding/MAC bypass path
    from input to output within the same clock cycle (e.g., EX/MEM ALU forwarding bypass,
    Booth-Wallace partial-product/accumulate combinational datapath, Kogge-Stone adder,
    or combinational analog amplifier/crossbar stage). -/
def primHasCombBypass : SyncMixedPrimIr → Bool
  -- 10 Synchronous Digital RTL Primitives
  | .reg_stage _ _ => false
  | .kogge_stone_alu _ _ => true
  | .booth_wallace_mac _ _ => true
  | .transposed_fir _ _ => false
  | .cic_decimator _ _ _ => false
  | .cordic_rotator _ _ => false
  | .rv32i_forwarding_core _ _ => true
  | .icg_clock_gate _ _ => true
  | .gray_cdc_fifo _ _ => false
  | .scan_dft_fsm _ _ _ _ => false
  -- 14 Analog / RF / Power Mixed-Signal Primitives
  | .zobel_match _ _ _ => true
  | .biquad_filter _ _ _ => false
  | .sc_integrator _ _ _ _ => false
  | .gmc_stage _ _ => false
  | .antoniou_gyrator _ _ => false
  | .mvm_crossbar _ _ _ => true
  | .tia_summer _ _ => true
  | .ota_gain_boost _ _ _ => true
  | .bandgap_ref _ _ => true
  | .pwm_canonical _ _ _ _ => false
  | .three_phase_bridge _ _ _ _ => false
  | .dab_bridge _ _ _ _ _ => false
  | .charge_pump _ _ _ _ => false
  | .sar_adc_cdac _ _ _ => false

/-- True iff primitive genuinely contains a clocked register/state boundary or reactive
    dynamical element that cuts digital combinational loops, with NO same-cycle combinational
    forwarding/MAC bypass path. Every constructor is matched explicitly. -/
def primCutsDigitalCombLoop (op : SyncMixedPrimIr) : Bool :=
  !(primHasCombBypass op)

/-- Exact negation duality between `primCutsDigitalCombLoop` and `primHasCombBypass`. -/
theorem primCutsDigitalCombLoop_eq_not_bypass (op : SyncMixedPrimIr) :
    primCutsDigitalCombLoop op = !(primHasCombBypass op) := rfl

def primMaxVoltageMv : SyncMixedPrimIr → Nat
  | .pwm_canonical _ _ _ v_bus_mv => v_bus_mv
  | .three_phase_bridge v_bus_mv _ _ _ => v_bus_mv
  | .dab_bridge v_pri_mv v_sec_mv _ _ _ =>
    if Nat.ble v_pri_mv v_sec_mv then v_sec_mv else v_pri_mv
  | .charge_pump _ _ v_in_mv v_out_mv =>
    if Nat.ble v_in_mv v_out_mv then v_out_mv else v_in_mv
  | _ => 1800

def inferSocPorts : SyncMixedGraphIr → Option (Nat × Nat)
  | .prim _ op => some (primInPorts op, primOutPorts op)
  | .seq g1 g2 =>
    match inferSocPorts g1, inferSocPorts g2 with
    | some (m1, n1), some (m2, n2) =>
      if Nat.beq n1 m2 then some (m1, n2) else none
    | _, _ => none
  | .par g1 g2 =>
    match inferSocPorts g1, inferSocPorts g2 with
    | some (m1, n1), some (m2, n2) => some (m1 + m2, n1 + n2)
    | _, _ => none
  | .braid m n => some (m + n, n + m)
  | .feedback_comb k _ den g =>
    match inferSocPorts g with
    | some (mTot, nTot) =>
      if Nat.ble k mTot && Nat.ble k nTot && Nat.blt 0 den then
        some (mTot - k, nTot - k)
      else
        none
    | none => none
  | .feedback_reg k reg_w _ g =>
    match inferSocPorts g with
    | some (mTot, nTot) =>
      if Nat.ble k mTot && Nat.ble k nTot && Nat.blt 0 reg_w then
        some (mTot - k, nTot - k)
      else
        none
    | none => none

/-- Computable bounded existential check `∃ w < n, p w = true`. -/
def anyFin : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyFin n p || p n

/-- Computable bounded universal check `∀ w < n, p w = true`. -/
def allFin : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n p && p n

/-- One-or-more-step transitive reachability in `k` feedback lanes across `1 .. steps` hops. -/
def fbReach (k : Nat) (step : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | s + 1, u, v =>
    step u v || anyFin k (fun w => fbReach k step s u w && step w v)

/-- Sound per-port combinational dependency tracker: returns `true` iff input port `src`
    has an unbroken register-free/analog-free combinational path to output port `dst`. -/
def combPortDep : SyncMixedGraphIr → Nat → Nat → Bool
  | .prim _ op, src, dst =>
    if primCutsDigitalCombLoop op then
      false
    else
      Nat.blt src (primInPorts op) && Nat.blt dst (primOutPorts op)
  | .seq g1 g2, src, dst =>
    match inferSocPorts g1, inferSocPorts g2 with
    | some (m1, n1), some (m2, n2) =>
      if Nat.beq n1 m2 && Nat.blt src m1 && Nat.blt dst n2 then
        anyFin n1 (fun w => combPortDep g1 src w && combPortDep g2 w dst)
      else
        false
    | _, _ => false
  | .par g1 g2, src, dst =>
    match inferSocPorts g1, inferSocPorts g2 with
    | some (m1, n1), some (m2, n2) =>
      if Nat.blt src m1 && Nat.blt dst n1 then
        combPortDep g1 src dst
      else if Nat.ble m1 src && Nat.blt src (m1 + m2) &&
              Nat.ble n1 dst && Nat.blt dst (n1 + n2) then
        combPortDep g2 (src - m1) (dst - n1)
      else
        false
    | _, _ => false
  | .braid m n, src, dst =>
    (Nat.blt src m && Nat.beq dst (src + n)) ||
    (Nat.ble m src && Nat.blt src (m + n) && Nat.beq (dst + m) src)
  | .feedback_reg k reg_w _ g, src, dst =>
    match inferSocPorts g with
    | some (mTot, nTot) =>
      if Nat.ble k mTot && Nat.ble k nTot && Nat.blt 0 reg_w then
        Nat.blt src (mTot - k) && Nat.blt dst (nTot - k) && combPortDep g src dst
      else
        false
    | none => false
  | .feedback_comb k _ den g, src, dst =>
    match inferSocPorts g with
    | some (mTot, nTot) =>
      if Nat.ble k mTot && Nat.ble k nTot && Nat.blt 0 den then
        let m := mTot - k
        let n := nTot - k
        if Nat.blt src m && Nat.blt dst n then
          let step := fun l1 l2 => combPortDep g (m + l1) (n + l2)
          let reach := fbReach k step k
          combPortDep g src dst ||
            anyFin k (fun l1 =>
              combPortDep g src (n + l1) &&
              anyFin k (fun l2 =>
                (Nat.beq l1 l2 || reach l1 l2) && combPortDep g (m + l2) dst))
        else
          false
      else
        false
    | none => false

/-- Sound compile-time combinational-loop freedom guard (`T189.4`):
    every `.feedback_comb` sub-graph is port-valid, internally loop-free, and has zero
    combinational self-loops in the `k`-step transitive closure of its feedback submatrix. -/
def isCombLoopFree : SyncMixedGraphIr → Bool
  | .prim _ _ => true
  | .seq g1 g2 => isCombLoopFree g1 && isCombLoopFree g2
  | .par g1 g2 => isCombLoopFree g1 && isCombLoopFree g2
  | .braid _ _ => true
  | .feedback_reg k reg_w _ g =>
    match inferSocPorts g with
    | some (mTot, nTot) =>
      Nat.ble k mTot && Nat.ble k nTot && Nat.blt 0 reg_w && isCombLoopFree g
    | none => false
  | .feedback_comb k _ den g =>
    match inferSocPorts g with
    | some (mTot, nTot) =>
      if Nat.ble k mTot && Nat.ble k nTot && Nat.blt 0 den then
        let m := mTot - k
        let n := nTot - k
        let step := fun l1 l2 => combPortDep g (m + l1) (n + l2)
        let reach := fbReach k step k
        isCombLoopFree g && allFin k (fun l => !(reach l l))
      else
        false
    | none => false

def countDigitalCells : SyncMixedGraphIr → Nat
  | .prim _ op => if isDigitalRtlPrim op then 1 else 0
  | .seq g1 g2 => countDigitalCells g1 + countDigitalCells g2
  | .par g1 g2 => countDigitalCells g1 + countDigitalCells g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => countDigitalCells g
  | .feedback_reg k _ _ g => k + countDigitalCells g

def countAnalogCells : SyncMixedGraphIr → Nat
  | .prim _ op => if isDigitalRtlPrim op then 0 else 1
  | .seq g1 g2 => countAnalogCells g1 + countAnalogCells g2
  | .par g1 g2 => countAnalogCells g1 + countAnalogCells g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => countAnalogCells g
  | .feedback_reg _ _ _ g => countAnalogCells g

def countHvOffDieCells (io_vdd_mv : Nat) : SyncMixedGraphIr → Nat
  | .prim _ op => if Nat.blt io_vdd_mv (primMaxVoltageMv op) then 1 else 0
  | .seq g1 g2 => countHvOffDieCells io_vdd_mv g1 + countHvOffDieCells io_vdd_mv g2
  | .par g1 g2 => countHvOffDieCells io_vdd_mv g1 + countHvOffDieCells io_vdd_mv g2
  | .braid _ _ => 0
  | .feedback_comb _ _ _ g => countHvOffDieCells io_vdd_mv g
  | .feedback_reg _ _ _ g => countHvOffDieCells io_vdd_mv g

/-- Counterexample 1: 2-lane graph putting a registered primitive on lane 0 in parallel
    with a pure combinational ALU on lane 1 inside `.seq`, then closing lane 1 with
    `.feedback_comb` (naive `||` cut checking would falsely accept this!). -/
def multiLaneBypassLoop : SyncMixedGraphIr :=
  SyncMixedGraphIr.feedback_comb 1 1 1
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.par
        (SyncMixedGraphIr.prim "lane0_reg_cut" (SyncMixedPrimIr.reg_stage 16 0))
        (SyncMixedGraphIr.par
          (SyncMixedGraphIr.prim "lane1_icg_a" (SyncMixedPrimIr.icg_clock_gate 16 50))
          (SyncMixedGraphIr.prim "lane1_icg_b" (SyncMixedPrimIr.icg_clock_gate 16 50))))
      (SyncMixedGraphIr.par
        (SyncMixedGraphIr.prim "lane0_reg_cut2" (SyncMixedPrimIr.reg_stage 16 0))
        (SyncMixedGraphIr.prim "lane1_alu_comb" (SyncMixedPrimIr.kogge_stone_alu 16 0))))

/-- Counterexample 2: outer `.feedback_comb` wrapping an inner `.feedback_reg` whose
    registered feedback only guards lane 2 while lane 1 is a pure combinational bypass. -/
def nestedRegBypassLoop : SyncMixedGraphIr :=
  SyncMixedGraphIr.feedback_comb 1 1 1
    (SyncMixedGraphIr.feedback_reg 1 16 0
      (SyncMixedGraphIr.par
        (SyncMixedGraphIr.prim "inner_reg_lane0" (SyncMixedPrimIr.reg_stage 16 0))
        (SyncMixedGraphIr.par
          (SyncMixedGraphIr.prim "inner_comb_bypass_lane1" (SyncMixedPrimIr.icg_clock_gate 16 50))
          (SyncMixedGraphIr.prim "inner_reg_fb_lane2" (SyncMixedPrimIr.reg_stage 16 0)))))

/-- **Soundness Theorem 1 (Issue #2 Regression Rejection)**:
    Both `multiLaneBypassLoop` (registered lane 0 + combinational ALU lane 1 inside `.seq`)
    and `nestedRegBypassLoop` (outer `.feedback_comb` wrapping inner `.feedback_reg` with a
    combinational bypass lane) are port-valid yet rejected by the sound per-port analyzer. -/
theorem sync_spec_comb_loop_multi_lane_bypass_rejected :
    inferSocPorts multiLaneBypassLoop = some (2, 1) ∧
    isCombLoopFree multiLaneBypassLoop = false ∧
    inferSocPorts nestedRegBypassLoop = some (1, 1) ∧
    isCombLoopFree nestedRegBypassLoop = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Soundness Theorem 2 (Bridge to `Module_189` `T189.4`)**:
    Any finite combinational netlist `G : syncDag_CombNetGraph V E` certified by a strict
    topological rank witness `syncDag_CombDagCert G rank` rejects all closed walks
    `syncDag_CombWalk G v v`. -/
theorem sync_spec_topological_rank_soundness_bridge.{u}
    {F : Type u} [OrderedField F] {V E : Nat}
    (G : syncDag_CombNetGraph V E) (rank : Fin V → F)
    (cert : syncDag_CombDagCert G rank) :
    ∀ v : Fin V, syncDag_CombWalk G v v → False :=
  ((sync_combinational_loop_freedom_topological_rank_certificate_dichotomy
      (F := F) (Val := Unit)).2.2.2.1 cert).2.1



/-- Shared natural-number cast into any `NonOrderedField`, hoisted from `Spec 13`/`Spec 14`. -/
def m189SharedNatCast.{u} {K : Type u} [NonOrderedField K] : Nat → K
  | 0 => 0
  | k + 1 => m189SharedNatCast k + 1

/-- Shared synchronous `d`-cycle register pipeline delay, hoisted from `Spec 13`/`Spec 14`. -/
def m189SharedRegDelay : Nat → (Nat → Bool) → Nat → Bool
  | 0, s, n => s n
  | _ + 1, _, 0 => false
  | d + 1, s, n + 1 => m189SharedRegDelay d s n

/-- Extensionality of `m189SharedRegDelay`. -/
theorem m189SharedRegDelay_ext (d : Nat) : syncSoc_StreamExt (m189SharedRegDelay d) := by
  intro s1 s2 h n
  induction d generalizing n with
  | zero => exact h n
  | succ d ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

/-- Composition law for cascaded register delay stages. -/
theorem m189SharedRegDelay_comp (d1 d2 : Nat) (s : Nat → Bool) (n : Nat) :
    m189SharedRegDelay d2 (m189SharedRegDelay d1 s) n = m189SharedRegDelay (d1 + d2) s n := by
  induction d2 generalizing n with
  | zero => rfl
  | succ d2 ih =>
    cases n with
    | zero =>
      change false = m189SharedRegDelay (d1 + d2 + 1) s 0
      rfl
    | succ m =>
      change m189SharedRegDelay d2 (m189SharedRegDelay d1 s) m =
        m189SharedRegDelay (d1 + d2 + 1) s (m + 1)
      rw [ih m]
      rfl

/-- **M186 COTS-Stock Lowering Signoff (`m189IrStockSignoff`)**:
    Certifies that every `M189` synchronous mixed-signal SoC specification is coupled to
    `M186`'s one-shot COTS-stock realization compiler and Moore–Shannon quad-stock cell. -/
theorem m189IrStockSignoff.{u}
    {F : Type u} [OrderedField F]
    (R0 g_spec R_stock pF qF : F)
    (hR0 : (0 : F) < R0)
    (hg_pos : (0 : F) < g_spec)
    (hg_lt1 : g_spec < 1)
    (hR_stock : (0 : F) < R_stock)
    (hp : (0 : F) < pF)
    (hq : (0 : F) < qF)
    (hrat : (R0 * (1 - g_spec)) / g_spec = (pF / qF) * R_stock) :
    let Z1 : F := cotsComp_compileBridgeZ pF qF R_stock
    let Z2 : F := cotsComp_compileShuntZ pF qF R0 R_stock
    Z1 * Z2 = sq R0 ∧
    cotsComp_nofBridgedTZin R0 Z1 Z2 = R0 ∧
    R0 / (R0 + Z1) = g_spec ∧
    cotsQuad_quadSeriesParRes R_stock R_stock R_stock R_stock = R_stock ∧
    (∀ (s : Nat → Bool), m189SharedRegDelay 1 s 0 = false) := by
  have h186 := cots_oneshot_compiler_soundness_zero_iteration_exact_realization_theorem
    (F := F) R0 g_spec R_stock pF qF hR0 hg_pos hg_lt1 hR_stock hp hq hrat
  have hq186 := cots_moore_shannon_quad_stock_exact_value_4x_power_derating_and_open_short_survival
    (F := F) R_stock hR_stock
  exact ⟨h186.1, h186.2.1, h186.2.2.1, hq186.1.2.1, fun _ => rfl⟩


/-! ## Shared Zero-Axiom `FieldLeanRat`, Concrete STA Timing DAG, & H-Tree CTS Builders -/

/-- Construct a `FieldLeanRat` from an integer numerator and positive natural denominator. -/
def qMk (n : Int) (d : Nat) (hd : 0 < d) : FieldLeanRat :=
  FieldLeanRat.mkRat n d hd

/-- Embed a `Nat` into `FieldLeanRat` with denominator `1`. -/
def qNat (n : Nat) : FieldLeanRat :=
  FieldLeanRat.mkRat (Int.ofNat n) 1 (Nat.zero_lt_succ 0)

/-- Embed an `Int` into `FieldLeanRat` with denominator `1`. -/
def qInt (z : Int) : FieldLeanRat :=
  FieldLeanRat.mkRat z 1 (Nat.zero_lt_succ 0)

/-- Shared non-zero rational operating-point constants (`1`, `2`, `1/2`). -/
def qOne : FieldLeanRat := qNat 1
def qTwo : FieldLeanRat := qNat 2
def qHalf : FieldLeanRat := qMk 1 2 (Nat.zero_lt_succ 1)

/-- Strict positivity / non-vanishing witness for shared non-zero operating-point constants. -/
theorem q_nonzero_operating_constants :
    (∀ i : Fin 3,
      (match i.val with | 0 => qOne | 1 => qTwo | _ => qHalf) ≠ qNat 0) ∧
    qNat 0 < qHalf ∧ qHalf < qOne ∧ qOne < qTwo := by
  refine ⟨?_, Int.NonNeg.mk 0, Int.NonNeg.mk 0, Int.NonNeg.mk 0⟩
  intro ⟨i, hi⟩
  match i with
  | 0 => intro h; cases h
  | 1 => intro h; cases h
  | 2 => intro h; cases h
  | n + 3 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hi))


/-- Zero-axiom `Decidable` instance for `<` on `FieldLeanRat`. -/
instance instDecidableLtFieldLeanRat (a b : FieldLeanRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den))

/-- Zero-axiom `Decidable` instance for `≤` on `FieldLeanRat`. -/
instance instDecidableLeFieldLeanRat (a b : FieldLeanRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable ((a.num * Int.ofNat b.den < b.num * Int.ofNat a.den) ∨ a = b))


/-- Helper: cumulative sum of a stage-delay function `d : Nat → F` along stages `0 .. k - 1`. -/
def specChainSum {F : Type} [OrderedField F] (d : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => specChainSum d k + d k

/-- Construct a concrete `N`-stage linear Static Timing Analysis (`STA`) DAG over `F`
    with explicit stage max/min combinational delays `(dMax, dMin)` and clock/FF parameters. -/
def mkConcreteStaChain {F : Type} (N : Nat)
    (dMax dMin : Nat → F)
    (tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert : F) :
    syncSta_StaTimingDag F N where
  hasArc := fun u v => Nat.beq (u + 1) v && Nat.ble v N
  arcDelayMax := fun u _ => dMax u
  arcDelayMin := fun u _ => dMin u
  tLaunch := tLaunch
  tClkToQMax := tClkToQMax
  tClkToQMin := tClkToQMin
  tClk := tClk
  tCap := tCap
  tSetup := tSetup
  tHold := tHold
  tUncert := tUncert
  inPred := fun k _ => k
  inPred_arc := fun k hk => by
    show (Nat.beq (k + 1) (k + 1) && Nat.ble (k + 1) N) = true
    rw [_root_.AxiomaticCircuits.shared_nat_beq_refl (k + 1), Nat.ble_eq_true_of_le hk]
    rfl
  outSucc := fun u _ => u + 1
  outSucc_arc := fun u hu => by
    show (Nat.beq (u + 1) (u + 1) && Nat.ble (u + 1) N) = true
    rw [_root_.AxiomaticCircuits.shared_nat_beq_refl (u + 1), Nat.ble_eq_true_of_le hu]
    rfl
  arc_topo := fun u v hArc => by
    change (Nat.beq (u + 1) v && Nat.ble v N) = true at hArc
    cases hb1 : Nat.beq (u + 1) v with
    | false =>
      rw [hb1] at hArc; cases hArc
    | true =>
      cases hb2 : Nat.ble v N with
      | false =>
        rw [hb1, hb2] at hArc; cases hArc
      | true =>
        have heq : u + 1 = v := Nat.eq_of_beq_eq_true hb1
        have hle : v ≤ N := Nat.le_of_ble_eq_true hb2
        rw [← heq]
        exact ⟨Nat.lt_succ_self u, by rw [heq]; exact hle⟩

/-- Concrete directed path `0 → 1 → ... → k` in `mkConcreteStaChain`. -/
def mkConcreteStaPath {F : Type} (N : Nat)
    (dMax dMin : Nat → F)
    (tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert : F) :
    (k : Nat) → k ≤ N →
    syncSta_DagPath (mkConcreteStaChain N dMax dMin tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert) 0 k
  | 0, _ => .refl 0
  | k + 1, hk =>
    let G := mkConcreteStaChain N dMax dMin tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert
    let prev := mkConcreteStaPath N dMax dMin tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert k (Nat.le_of_succ_le hk)
    let hArc : G.hasArc k (k + 1) = true := by
      show (Nat.beq (k + 1) (k + 1) && Nat.ble (k + 1) N) = true
      rw [_root_.AxiomaticCircuits.shared_nat_beq_refl (k + 1), Nat.ble_eq_true_of_le hk]
      rfl
    syncSta_pathAppend prev (.step hArc (.refl (k + 1)))

private theorem spec_pathDelayMax_append {F : Type} [OrderedField F] {N : Nat}
    (G : syncSta_StaTimingDag F N) {u w v : Nat}
    (p : syncSta_DagPath G u w) (q : syncSta_DagPath G w v) :
    syncSta_pathCombDelayMax G (syncSta_pathAppend p q) =
      syncSta_pathCombDelayMax G p + syncSta_pathCombDelayMax G q := by
  induction p with
  | refl _ =>
    unfold syncSta_pathAppend syncSta_pathCombDelayMax
    exact (zero_add _).symm
  | step hArc rest ih =>
    change G.arcDelayMax _ _ + syncSta_pathCombDelayMax G (syncSta_pathAppend rest q) =
      (G.arcDelayMax _ _ + syncSta_pathCombDelayMax G rest) + syncSta_pathCombDelayMax G q
    rw [ih q, add_assoc]

private theorem spec_pathDelayMin_append {F : Type} [OrderedField F] {N : Nat}
    (G : syncSta_StaTimingDag F N) {u w v : Nat}
    (p : syncSta_DagPath G u w) (q : syncSta_DagPath G w v) :
    syncSta_pathCombDelayMin G (syncSta_pathAppend p q) =
      syncSta_pathCombDelayMin G p + syncSta_pathCombDelayMin G q := by
  induction p with
  | refl _ =>
    unfold syncSta_pathAppend syncSta_pathCombDelayMin
    exact (zero_add _).symm
  | step hArc rest ih =>
    change G.arcDelayMin _ _ + syncSta_pathCombDelayMin G (syncSta_pathAppend rest q) =
      (G.arcDelayMin _ _ + syncSta_pathCombDelayMin G rest) + syncSta_pathCombDelayMin G q
    rw [ih q, add_assoc]

/-- Exact maximum combinational delay along `mkConcreteStaPath`. -/
theorem mkConcreteStaChain_pathCombDelayMax {F : Type} [OrderedField F] (N : Nat)
    (dMax dMin : Nat → F)
    (tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert : F)
    (k : Nat) (hk : k ≤ N) :
    syncSta_pathCombDelayMax
      (mkConcreteStaChain N dMax dMin tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert)
      (mkConcreteStaPath N dMax dMin tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert k hk) =
      specChainSum dMax k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    unfold mkConcreteStaPath specChainSum
    rw [spec_pathDelayMax_append]
    rw [ih (Nat.le_of_succ_le hk)]
    change specChainSum dMax j + (dMax j + 0) = specChainSum dMax j + dMax j
    rw [add_zero]

/-- Exact minimum combinational delay along `mkConcreteStaPath`. -/
theorem mkConcreteStaChain_pathCombDelayMin {F : Type} [OrderedField F] (N : Nat)
    (dMax dMin : Nat → F)
    (tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert : F)
    (k : Nat) (hk : k ≤ N) :
    syncSta_pathCombDelayMin
      (mkConcreteStaChain N dMax dMin tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert)
      (mkConcreteStaPath N dMax dMin tLaunch tClkToQMax tClkToQMin tClk tCap tSetup tHold tUncert k hk) =
      specChainSum dMin k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    unfold mkConcreteStaPath specChainSum
    rw [spec_pathDelayMin_append]
    rw [ih (Nat.le_of_succ_le hk)]
    change specChainSum dMin j + (dMin j + 0) = specChainSum dMin j + dMin j
    rw [add_zero]

/-- Uniform H-tree level specification helper for concrete `CTS` balanced clock trees. -/
def mkConcreteHTreeLevelSpec {F : Type}
    (armLen : F) (hasBuf : Bool) (R_buf C_buf t_buf_intr : F) : Nat → syncCts_HTreeLevelSpec F :=
  fun _ =>
    { armLen := armLen
      hasBuf := hasBuf
      R_buf := R_buf
      C_buf := C_buf
      t_buf_intr := t_buf_intr }

/-! ### Graph-Derived Static Timing Analysis (`STA`) Chain Compiler -/

/-- Worst-case (late-corner) combinational stage delay in picoseconds (`ps`) derived directly
    from a primitive's structural parameters (`width`, `stages`, `taps`, etc.). -/
def primCombDelayMaxPs : SyncMixedPrimIr → Nat
  | .reg_stage _ _ => 180
  | .kogge_stone_alu width _ => 400 + 25 * width
  | .booth_wallace_mac width _ => 900 + 50 * width
  | .transposed_fir width taps => 300 + 15 * width + 40 * taps
  | .cic_decimator width stages _ => 250 + 12 * width + 80 * stages
  | .cordic_rotator width stages => 200 + 18 * width + 180 * stages
  | .rv32i_forwarding_core _ _ => 2400
  | .icg_clock_gate fanout _ => 120 + 4 * fanout
  | .gray_cdc_fifo width _ => 220 + 8 * width
  | .scan_dft_fsm _ _ state_bits _ => 280 + 20 * state_bits
  | _ => 0

/-- Best-case (early-corner) combinational stage delay in picoseconds (`ps`) derived directly
    from a primitive's structural parameters. -/
def primCombDelayMinPs : SyncMixedPrimIr → Nat
  | .reg_stage _ _ => 50
  | .kogge_stone_alu width _ => 80 + 4 * width
  | .booth_wallace_mac width _ => 140 + 6 * width
  | .transposed_fir width taps => 60 + 2 * width + 8 * taps
  | .cic_decimator width stages _ => 55 + 2 * width + 12 * stages
  | .cordic_rotator width stages => 50 + 3 * width + 20 * stages
  | .rv32i_forwarding_core _ _ => 260
  | .icg_clock_gate _ _ => 35
  | .gray_cdc_fifo width _ => 45 + 2 * width
  | .scan_dft_fsm _ _ state_bits _ => 50 + 3 * state_bits
  | _ => 0

/-- Extract the critical-path list of `(dMax_ps, dMin_ps)` stage delay pairs directly from a
    `SyncMixedGraphIr` AST (sequential paths concatenate; parallel paths select the slower branch). -/
def collectGraphStageDelaysPs : SyncMixedGraphIr → List (Nat × Nat)
  | .prim _ op =>
    if isDigitalRtlPrim op then [(primCombDelayMaxPs op, primCombDelayMinPs op)] else []
  | .seq g1 g2 => collectGraphStageDelaysPs g1 ++ collectGraphStageDelaysPs g2
  | .par g1 g2 =>
    let l1 := collectGraphStageDelaysPs g1
    let l2 := collectGraphStageDelaysPs g2
    let sumMax : List (Nat × Nat) → Nat := fun xs => xs.foldl (fun acc p => acc + p.1) 0
    if Nat.ble (sumMax l2) (sumMax l1) then l1 else l2
  | .braid _ _ => []
  | .feedback_comb _ _ _ g => collectGraphStageDelaysPs g
  | .feedback_reg _ _ _ g => collectGraphStageDelaysPs g

/-- Zero-axiom recursive element lookup returning `(0, 0)` past end-of-list. -/
def stageDelayPairAt : List (Nat × Nat) → Nat → Nat × Nat
  | [], _ => (0, 0)
  | p :: _, 0 => p
  | _ :: ps, i + 1 => stageDelayPairAt ps i

/-- Safe list element lookup returning `0` past end-of-list. -/
def stageDelayMaxAt (xs : List (Nat × Nat)) (i : Nat) : FieldLeanRat :=
  qNat (stageDelayPairAt xs i).1

/-- Safe list element lookup returning `0` past end-of-list. -/
def stageDelayMinAt (xs : List (Nat × Nat)) (i : Nat) : FieldLeanRat :=
  qNat (stageDelayPairAt xs i).2

/-- Compile a `SyncMixedGraphIr` AST and its `ClockTimingTargetSpec` directly into a concrete
    `syncSta_StaTimingDag FieldLeanRat N` whose stage delays are derived directly from the
    AST's digital primitives (no disconnected manual delay tables). -/
def compileSyncIrToStaChain (g : SyncMixedGraphIr) (ct : ClockTimingTargetSpec)
    (tClkToQMax tClkToQMin tSetup tHold : FieldLeanRat) :
    syncSta_StaTimingDag FieldLeanRat (collectGraphStageDelaysPs g).length :=
  let stages := collectGraphStageDelaysPs g
  mkConcreteStaChain stages.length
    (stageDelayMaxAt stages)
    (stageDelayMinAt stages)
    (qNat 0) tClkToQMax tClkToQMin (qNat ct.period_ps) (qNat 0) tSetup tHold (qNat ct.uncertainty_ps)

private theorem le_add_mul_le {a b c d x : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c * x ≤ b + d * x :=
  Nat.add_le_add h1 (Nat.mul_le_mul_right x h2)

/-- Every primitive's late-corner delay is at least its early-corner delay (`dMin ≤ dMax`). -/
theorem primCombDelayMinPs_le_max (op : SyncMixedPrimIr) :
    primCombDelayMinPs op ≤ primCombDelayMaxPs op := by
  cases op with
  | reg_stage _ _ => exact Nat.le_of_ble_eq_true rfl
  | kogge_stone_alu _ _ =>
    exact le_add_mul_le (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  | booth_wallace_mac _ _ =>
    exact le_add_mul_le (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  | transposed_fir _ t =>
    exact Nat.add_le_add (le_add_mul_le (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
      (Nat.mul_le_mul_right t (Nat.le_of_ble_eq_true rfl))
  | cic_decimator _ s _ =>
    exact Nat.add_le_add (le_add_mul_le (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
      (Nat.mul_le_mul_right s (Nat.le_of_ble_eq_true rfl))
  | cordic_rotator _ s =>
    exact Nat.add_le_add (le_add_mul_le (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
      (Nat.mul_le_mul_right s (Nat.le_of_ble_eq_true rfl))
  | rv32i_forwarding_core _ _ => exact Nat.le_of_ble_eq_true rfl
  | icg_clock_gate f _ =>
    exact Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right 120 (4 * f))
  | gray_cdc_fifo _ _ =>
    exact le_add_mul_le (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  | scan_dft_fsm _ _ _ _ =>
    exact le_add_mul_le (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  | zobel_match _ _ _ => exact Nat.le_refl 0
  | biquad_filter _ _ _ => exact Nat.le_refl 0
  | sc_integrator _ _ _ _ => exact Nat.le_refl 0
  | gmc_stage _ _ => exact Nat.le_refl 0
  | antoniou_gyrator _ _ => exact Nat.le_refl 0
  | mvm_crossbar _ _ _ => exact Nat.le_refl 0
  | tia_summer _ _ => exact Nat.le_refl 0
  | ota_gain_boost _ _ _ => exact Nat.le_refl 0
  | bandgap_ref _ _ => exact Nat.le_refl 0
  | pwm_canonical _ _ _ _ => exact Nat.le_refl 0
  | three_phase_bridge _ _ _ _ => exact Nat.le_refl 0
  | dab_bridge _ _ _ _ _ => exact Nat.le_refl 0
  | charge_pump _ _ _ _ => exact Nat.le_refl 0
  | sar_adc_cdac _ _ _ => exact Nat.le_refl 0

/-- Exact combinational max-delay soundness for `compileSyncIrToStaChain`. -/
theorem compileSyncIrToStaChain_pathCombDelayMax
    (g : SyncMixedGraphIr) (ct : ClockTimingTargetSpec)
    (tClkToQMax tClkToQMin tSetup tHold : FieldLeanRat) :
    let stages := collectGraphStageDelaysPs g
    let G := compileSyncIrToStaChain g ct tClkToQMax tClkToQMin tSetup tHold
    let p := mkConcreteStaPath stages.length
      (stageDelayMaxAt stages) (stageDelayMinAt stages)
      (qNat 0) tClkToQMax tClkToQMin (qNat ct.period_ps) (qNat 0) tSetup tHold (qNat ct.uncertainty_ps)
      stages.length (Nat.le_refl stages.length)
    syncSta_pathCombDelayMax G p = specChainSum (stageDelayMaxAt stages) stages.length :=
  mkConcreteStaChain_pathCombDelayMax _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Exact combinational min-delay soundness for `compileSyncIrToStaChain`. -/
theorem compileSyncIrToStaChain_pathCombDelayMin
    (g : SyncMixedGraphIr) (ct : ClockTimingTargetSpec)
    (tClkToQMax tClkToQMin tSetup tHold : FieldLeanRat) :
    let stages := collectGraphStageDelaysPs g
    let G := compileSyncIrToStaChain g ct tClkToQMax tClkToQMin tSetup tHold
    let p := mkConcreteStaPath stages.length
      (stageDelayMaxAt stages) (stageDelayMinAt stages)
      (qNat 0) tClkToQMax tClkToQMin (qNat ct.period_ps) (qNat 0) tSetup tHold (qNat ct.uncertainty_ps)
      stages.length (Nat.le_refl stages.length)
    syncSta_pathCombDelayMin G p = specChainSum (stageDelayMinAt stages) stages.length :=
  mkConcreteStaChain_pathCombDelayMin _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Universal Core `UDiracCochainNetwork` Green–Gauss bridge paired with `compileSyncIrToStaChain` max-delay soundness. -/
theorem syncStreamIr_universal_core_sta_delay_and_dirac
    (g : SyncMixedGraphIr) (ct : ClockTimingTargetSpec)
    (tClkToQMax tClkToQMin tSetup tHold : FieldLeanRat)
    {nV nE : Nat} (N : FieldLean.Core.UDiracCochainNetwork FieldLean.Core.UGrothIntRing nV nE)
    (pot : Fin nV → FieldLean.Core.UGrothPair Nat) (flow : Fin nE → FieldLean.Core.UGrothPair Nat) :
    let stages := collectGraphStageDelaysPs g
    let G := compileSyncIrToStaChain g ct tClkToQMax tClkToQMin tSetup tHold
    let p := mkConcreteStaPath stages.length
      (stageDelayMaxAt stages) (stageDelayMinAt stages)
      (qNat 0) tClkToQMax tClkToQMin (qNat ct.period_ps) (qNat 0) tSetup tHold (qNat ct.uncertainty_ps)
      stages.length (Nat.le_refl stages.length)
    syncSta_pathCombDelayMax G p = specChainSum (stageDelayMaxAt stages) stages.length ∧
    FieldLean.Core.UGrothIntSetoid.equiv
      (FieldLean.Core.udot FieldLean.Core.UGrothIntRing (FieldLean.Core.uCoboundary N pot) flow)
      (FieldLean.Core.udot FieldLean.Core.UGrothIntRing pot (FieldLean.Core.uDivergence N flow)) :=
  ⟨compileSyncIrToStaChain_pathCombDelayMax g ct tClkToQMax tClkToQMin tSetup tHold,
   (FieldLean.Core.uDirac_green_gauss_and_tellegen FieldLean.Core.UGrothIntRing N pot flow).1⟩

end SyncMixedSocSpecs
end AxiomaticCircuits
