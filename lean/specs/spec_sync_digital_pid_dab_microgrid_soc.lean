set_option autoImplicit false

/-!
# Synchronous RTL + Mixed-Signal SoC Graph IR Specification 4:
`80 MHz` Retimed Digital `PID` (`Kogge-Stone` + `Booth-Wallace MAC`) + `ICG`/Dual-`Vt` Low-Power
`8x8` Neural Load-Predictor `MVM` + `10-Bit` `SAR` + Off-Die `96 V / 48 V` `DAB` Microgrid PCB
-/

namespace M189SyncMixedSocSpecs

inductive SyncMixedPrimIr where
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

inductive SyncMixedGraphIr where
  | prim (id : String) (op : SyncMixedPrimIr)
  | seq (g1 g2 : SyncMixedGraphIr)
  | par (g1 g2 : SyncMixedGraphIr)
  | braid (m n : Nat)
  | feedback_comb (k : Nat) (loop_gain_num loop_gain_den : Nat) (g : SyncMixedGraphIr)
  | feedback_reg (k : Nat) (reg_width init_val : Nat) (g : SyncMixedGraphIr)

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

structure SafetyEnvelopeSpec where
  v_max_mv : Nat
  i_max_ma : Nat
  p_thermal_max_mw : Nat
  die_area_max_um2 : Nat
  pcb_area_max_mm2 : Nat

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

def primCutsDigitalCombLoop : SyncMixedPrimIr → Bool
  | .kogge_stone_alu _ _ => false
  | .icg_clock_gate _ _ => false
  | _ => true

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

def hasStateOrAnalogCut : SyncMixedGraphIr → Bool
  | .prim _ op => primCutsDigitalCombLoop op
  | .seq g1 g2 => hasStateOrAnalogCut g1 || hasStateOrAnalogCut g2
  | .par g1 g2 => hasStateOrAnalogCut g1 && hasStateOrAnalogCut g2
  | .braid _ _ => false
  | .feedback_comb _ _ _ g => hasStateOrAnalogCut g
  | .feedback_reg _ _ _ _ => true

def isCombLoopFree : SyncMixedGraphIr → Bool
  | .prim _ _ => true
  | .seq g1 g2 => isCombLoopFree g1 && isCombLoopFree g2
  | .par g1 g2 => isCombLoopFree g1 && isCombLoopFree g2
  | .braid _ _ => true
  | .feedback_comb _ _ _ g => isCombLoopFree g && hasStateOrAnalogCut g
  | .feedback_reg _ _ _ g => isCombLoopFree g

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

def pid_dab_clock_target : ClockTimingTargetSpec where
  f_clk_mhz := 80
  period_ps := 12500
  uncertainty_ps := 100
  ocv_late_pct := 8
  ocv_early_pct := 5
  htree_levels := 3
  enable_icg := true
  enable_full_scan := true
  enable_dual_vt := true

def pid_dab_sky130_pdk : PdkTargetSpec where
  pdk_name := "sky130A"
  dbu_nm := 1
  grid_nm := 5
  vdd_mv := 1800
  io_vdd_mv := 3300
  unithd_site_w_nm := 460
  unithd_site_h_nm := 2720
  max_tap_dist_nm := 12880
  max_antenna_ratio := 400

def pid_dab_pcb_stackup : PcbStackupSpec where
  layers := 4
  cu_oz := 2
  board_w_mm := 142
  board_h_mm := 92
  creepage_um := 6400
  min_trace_um := 200
  min_clearance_um := 200
  min_via_drill_um := 300
  min_via_pad_um := 650

def pid_dab_envelope : SafetyEnvelopeSpec where
  v_max_mv := 120000
  i_max_ma := 25000
  p_thermal_max_mw := 40000
  die_area_max_um2 := 4600000
  pcb_area_max_mm2 := 13500

/-- `96 V` MPPT boost + register-guarded `80 MHz` retimed Digital `PID` (`Kogge-Stone` + `Booth-Wallace`) + `d=1/4` `DAB` (`1 -> 1`). -/
def dab_retimed_digital_pid_lane : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.prim "pv_mppt_96v" (SyncMixedPrimIr.pwm_canonical 100 3 4 96000))
    (SyncMixedGraphIr.feedback_reg 1 16 0
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "pid_err_ks16" (SyncMixedPrimIr.kogge_stone_alu 16 1))
        (SyncMixedGraphIr.seq
          (SyncMixedGraphIr.prim "pid_gain_bw_mac16" (SyncMixedPrimIr.booth_wallace_mac 16 32))
          (SyncMixedGraphIr.seq
            (SyncMixedGraphIr.prim "pid_retime_reg16" (SyncMixedPrimIr.reg_stage 16 0))
            (SyncMixedGraphIr.seq
              (SyncMixedGraphIr.prim "iso_dab_96v_48v" (SyncMixedPrimIr.dab_bridge 96000 48000 1 4 100))
              (SyncMixedGraphIr.seq
                (SyncMixedGraphIr.prim "dab_vbus_ota" (SyncMixedPrimIr.ota_gain_boost 950 82 25))
                (SyncMixedGraphIr.seq
                  (SyncMixedGraphIr.prim "dab_sar_10b" (SyncMixedPrimIr.sar_adc_cdac 10 500 1200))
                  (SyncMixedGraphIr.prim "dab_phase_dft_fsm" (SyncMixedPrimIr.scan_dft_fsm 1 2 10 80)))))))))

/-- `ICG` + Dual-`Vt` Low-Power `8x8` Neural Load-Predictor `MVM` + `RV32I` Supervisor + Gray `CDC` (`1 -> 1`). -/
def neural_load_predictor_lane : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.prim "grid_bg_1v2" (SyncMixedPrimIr.bandgap_ref 1200 8))
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.prim "neural_icg_lp" (SyncMixedPrimIr.icg_clock_gate 96 20))
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "load_win_fsm8" (SyncMixedPrimIr.scan_dft_fsm 1 8 8 80))
        (SyncMixedGraphIr.seq
          (SyncMixedGraphIr.prim "neural_mvm_8x8" (SyncMixedPrimIr.mvm_crossbar 8 8 40))
          (SyncMixedGraphIr.seq
            (SyncMixedGraphIr.prim "neural_sum_tia8" (SyncMixedPrimIr.tia_summer 8 20))
            (SyncMixedGraphIr.seq
              (SyncMixedGraphIr.prim "grid_tfir_6tap" (SyncMixedPrimIr.transposed_fir 16 6))
              (SyncMixedGraphIr.seq
                (SyncMixedGraphIr.prim "bist_rv32i_sup" (SyncMixedPrimIr.rv32i_forwarding_core 128 32))
                (SyncMixedGraphIr.prim "pmbus_gray_cdc" (SyncMixedPrimIr.gray_cdc_fifo 16 4))))))))

def spec_sync_digital_pid_dab_microgrid_soc : SyncMixedSocSpec where
  spec_id := "spec_sync_digital_pid_dab_microgrid_soc"
  title := "80MHz Retimed Digital PID (Kogge-Stone + Booth-Wallace MAC) + ICG/Dual-Vt 8x8 Neural MVM + 10b SAR + Off-Die 96V/48V DAB Microgrid PCB"
  expected_in_ports := 2
  expected_out_ports := 2
  clock_timing := pid_dab_clock_target
  pdk_target := pid_dab_sky130_pdk
  pcb_stackup := pid_dab_pcb_stackup
  envelope := pid_dab_envelope
  graph := SyncMixedGraphIr.par dab_retimed_digital_pid_lane neural_load_predictor_lane

/-- Zero-axiom constructive soundness certificate for `spec_sync_digital_pid_dab_microgrid_soc`:
    1. Exact `(2, 2)` port signature and `100%` combinational-loop freedom (`isCombLoopFree = true`),
    2. `10` digital RTL blocks (`9` explicit digital cells + `1` feedback register bank) + `7` analog/power
       blocks, with exactly `2` HV off-die PCB power blocks (`pv_mppt_96v`, `iso_dab_96v_48v`, `T188.43`)
       and `>= 6400 um` (`6.4 mm`) IEC 60664-1 reinforced galvanic creepage,
    3. `80 MHz` × `12,500 ps` = `1,000,000`, `2^3 = 8` balanced `H`-tree leaves, and `28 * 460 = 12,880 nm`. -/
theorem spec_sync_digital_pid_dab_microgrid_soc_certificate :
    let s := spec_sync_digital_pid_dab_microgrid_soc
    (inferSocPorts s.graph = some (s.expected_in_ports, s.expected_out_ports)) ∧
    (isCombLoopFree s.graph = true) ∧
    (countDigitalCells s.graph = 10) ∧
    (countAnalogCells s.graph = 7) ∧
    (countHvOffDieCells s.pdk_target.io_vdd_mv s.graph = 2) ∧
    (6400 ≤ s.pcb_stackup.creepage_um) ∧
    (s.clock_timing.f_clk_mhz * s.clock_timing.period_ps = 1000000) ∧
    (2 ^ s.clock_timing.htree_levels = 8) ∧
    (28 * s.pdk_target.unithd_site_w_nm = s.pdk_target.max_tap_dist_nm) ∧
    (s.pcb_stackup.board_w_mm * s.pcb_stackup.board_h_mm ≤ s.envelope.pcb_area_max_mm2) :=
  ⟨rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   Nat.le_of_ble_eq_true rfl,
   rfl,
   rfl,
   rfl,
   Nat.le_of_ble_eq_true rfl⟩

#print axioms M189SyncMixedSocSpecs.spec_sync_digital_pid_dab_microgrid_soc_certificate

end M189SyncMixedSocSpecs
