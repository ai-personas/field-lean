set_option autoImplicit false

/-!
# Synchronous RTL + Mixed-Signal SoC Graph IR Specification 3:
`125 MHz` Quadrature Digital Down-Converter (`CORDIC` NCO + Dual `CIC` + `12-Tap` Transposed `FIR` +
Gray `CDC` `SPI` FIFO) + `50 Ohm` Zobel/Antoniou RF Front-End + Dual `12-Bit` `SAR` SoC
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

def ddc_clock_target : ClockTimingTargetSpec where
  f_clk_mhz := 125
  period_ps := 8000
  uncertainty_ps := 80
  ocv_late_pct := 7
  ocv_early_pct := 5
  htree_levels := 4
  enable_icg := true
  enable_full_scan := true
  enable_dual_vt := true

def ddc_sky130_pdk : PdkTargetSpec where
  pdk_name := "sky130A"
  dbu_nm := 1
  grid_nm := 5
  vdd_mv := 1800
  io_vdd_mv := 3300
  unithd_site_w_nm := 460
  unithd_site_h_nm := 2720
  max_tap_dist_nm := 12880
  max_antenna_ratio := 400

def ddc_pcb_stackup : PcbStackupSpec where
  layers := 4
  cu_oz := 1
  board_w_mm := 92
  board_h_mm := 64
  creepage_um := 1000
  min_trace_um := 150
  min_clearance_um := 150
  min_via_drill_um := 300
  min_via_pad_um := 600

def ddc_envelope : SafetyEnvelopeSpec where
  v_max_mv := 3300
  i_max_ma := 220
  p_thermal_max_mw := 420
  die_area_max_um2 := 5200000
  pcb_area_max_mm2 := 6200

/-- Matched `I`-channel `50 Ohm` Zobel + Antoniou gyrator + `Gm-C` + `12-bit` `SAR` front-end (`1 -> 1`). -/
def ddc_rf_sar_arm_i : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.prim "rf_zobel50_i" (SyncMixedPrimIr.zobel_match 50 4 5))
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.prim "rf_antoniou_i" (SyncMixedPrimIr.antoniou_gyrator 50 10))
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "rf_gmc_i" (SyncMixedPrimIr.gmc_stage 900 1000))
        (SyncMixedGraphIr.prim "rf_sar12_i" (SyncMixedPrimIr.sar_adc_cdac 12 25000 1200))))

/-- Matched `Q`-channel `50 Ohm` Zobel + Antoniou gyrator + `Gm-C` + `12-bit` `SAR` front-end (`1 -> 1`). -/
def ddc_rf_sar_arm_q : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.prim "rf_zobel50_q" (SyncMixedPrimIr.zobel_match 50 4 5))
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.prim "rf_antoniou_q" (SyncMixedPrimIr.antoniou_gyrator 50 10))
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "rf_gmc_q" (SyncMixedPrimIr.gmc_stage 900 1000))
        (SyncMixedGraphIr.prim "rf_sar12_q" (SyncMixedPrimIr.sar_adc_cdac 12 25000 1200))))

/-- `I`-channel `125 MHz` `4-Stage` `CIC` + `12-Tap` Transposed `FIR` + `Booth-Wallace` + Gray `CDC` FIFO (`1 -> 1`). -/
def ddc_dsp_fifo_arm_i : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.prim "ddc_cic4_i" (SyncMixedPrimIr.cic_decimator 18 4 32))
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.prim "ddc_tfir12_i" (SyncMixedPrimIr.transposed_fir 18 12))
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "radar_mac18_i" (SyncMixedPrimIr.booth_wallace_mac 18 36))
        (SyncMixedGraphIr.seq
          (SyncMixedGraphIr.prim "ddc_pipe_reg_i" (SyncMixedPrimIr.reg_stage 18 0))
          (SyncMixedGraphIr.seq
            (SyncMixedGraphIr.prim "spi_gray_cdc_i" (SyncMixedPrimIr.gray_cdc_fifo 18 5))
            (SyncMixedGraphIr.prim "ddc_icg_i" (SyncMixedPrimIr.icg_clock_gate 48 50))))))

/-- `Q`-channel `125 MHz` `4-Stage` `CIC` + `12-Tap` Transposed `FIR` + `Booth-Wallace` + Gray `CDC` FIFO (`1 -> 1`). -/
def ddc_dsp_fifo_arm_q : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.prim "ddc_cic4_q" (SyncMixedPrimIr.cic_decimator 18 4 32))
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.prim "ddc_tfir12_q" (SyncMixedPrimIr.transposed_fir 18 12))
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "radar_mac18_q" (SyncMixedPrimIr.booth_wallace_mac 18 36))
        (SyncMixedGraphIr.seq
          (SyncMixedGraphIr.prim "ddc_pipe_reg_q" (SyncMixedPrimIr.reg_stage 18 0))
          (SyncMixedGraphIr.seq
            (SyncMixedGraphIr.prim "spi_gray_cdc_q" (SyncMixedPrimIr.gray_cdc_fifo 18 5))
            (SyncMixedGraphIr.prim "ddc_icg_q" (SyncMixedPrimIr.icg_clock_gate 48 50))))))

/-- Full Quadrature `I/Q` SDR/Radar Baseband SoC Graph (`2 -> 2`) with `CORDIC` NCO & `braid 1 1`. -/
def ddc_full_soc_graph : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.par ddc_rf_sar_arm_i ddc_rf_sar_arm_q)
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.braid 1 1)
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "nco_cordic16_s10" (SyncMixedPrimIr.cordic_rotator 16 10))
        (SyncMixedGraphIr.seq
          (SyncMixedGraphIr.braid 1 1)
          (SyncMixedGraphIr.seq
            (SyncMixedGraphIr.par ddc_dsp_fifo_arm_i ddc_dsp_fifo_arm_q)
            (SyncMixedGraphIr.prim "radar_frame_dft_fsm" (SyncMixedPrimIr.scan_dft_fsm 2 2 14 125))))))

def spec_sync_ddc_sdr_radar_baseband_soc : SyncMixedSocSpec where
  spec_id := "spec_sync_ddc_sdr_radar_baseband_soc"
  title := "125MHz Quadrature DDC (CORDIC NCO + Dual CIC + 12-Tap Transposed FIR + Gray CDC FIFO) + 50-Ohm Zobel/Antoniou RF + Dual 12b SAR SoC"
  expected_in_ports := 2
  expected_out_ports := 2
  clock_timing := ddc_clock_target
  pdk_target := ddc_sky130_pdk
  pcb_stackup := ddc_pcb_stackup
  envelope := ddc_envelope
  graph := ddc_full_soc_graph

/-- Zero-axiom constructive soundness certificate for `spec_sync_ddc_sdr_radar_baseband_soc`:
    1. Exact `(2, 2)` quadrature port signature and `100%` combinational-loop freedom,
    2. `14` digital RTL blocks + `8` matched RF/analog blocks (`0` HV off-die blocks),
    3. `125 MHz` × `8,000 ps` = `1,000,000`, `2^4 = 16` balanced `H`-tree clock leaves, and `28 * 460 = 12,880 nm`. -/
theorem spec_sync_ddc_sdr_radar_baseband_soc_certificate :
    let s := spec_sync_ddc_sdr_radar_baseband_soc
    (inferSocPorts s.graph = some (s.expected_in_ports, s.expected_out_ports)) ∧
    (isCombLoopFree s.graph = true) ∧
    (countDigitalCells s.graph = 14) ∧
    (countAnalogCells s.graph = 8) ∧
    (countHvOffDieCells s.pdk_target.io_vdd_mv s.graph = 0) ∧
    (s.clock_timing.f_clk_mhz * s.clock_timing.period_ps = 1000000) ∧
    (2 ^ s.clock_timing.htree_levels = 16) ∧
    (28 * s.pdk_target.unithd_site_w_nm = s.pdk_target.max_tap_dist_nm) ∧
    (s.pcb_stackup.board_w_mm * s.pcb_stackup.board_h_mm ≤ s.envelope.pcb_area_max_mm2) :=
  ⟨rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   Nat.le_of_ble_eq_true rfl⟩

#print axioms M189SyncMixedSocSpecs.spec_sync_ddc_sdr_radar_baseband_soc_certificate

end M189SyncMixedSocSpecs
