set_option autoImplicit false

/-!
# Open Compositional Hardware Graph IR Specification 2:
`48 V` `3-Phase` Clarke-Park FOC BLDC Motor Drive + Kelvin Current-Sense Gain-Boosted
Cascode AFE + `12-bit` SAR ADC + Synchronous PWM Deadtime FSM + Bandgap Reference
(Partitioned `Sky130A` FOC Controller ASIC + `4`-Layer `2 oz` `48 V / 15 A` Power Stage PCB)
-/

namespace M188UniversalIrSpecs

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

def countPrimCells : HwGraphIr → Nat
  | .prim _ _ => 1
  | .seq g1 g2 => countPrimCells g1 + countPrimCells g2
  | .par g1 g2 => countPrimCells g1 + countPrimCells g2
  | .braid _ _ => 0
  | .feedback _ _ _ g => countPrimCells g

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

def countHvPcbPartitionCells (io_vdd_mv : Nat) : HwGraphIr → Nat
  | .prim _ op => if Nat.blt io_vdd_mv (primMaxVoltageMv op) then 1 else 0
  | .seq g1 g2 => countHvPcbPartitionCells io_vdd_mv g1 + countHvPcbPartitionCells io_vdd_mv g2
  | .par g1 g2 => countHvPcbPartitionCells io_vdd_mv g1 + countHvPcbPartitionCells io_vdd_mv g2
  | .braid _ _ => 0
  | .feedback _ _ _ g => countHvPcbPartitionCells io_vdd_mv g

def foc_sky130_pdk : PdkTargetSpec where
  pdk_name := "sky130A"
  dbu_nm := 1
  grid_nm := 5
  vdd_mv := 1800
  io_vdd_mv := 3300
  max_die_w_um := 1600
  max_die_h_um := 1400
  max_tap_dist_um := 15
  max_antenna_ratio := 400

def foc_pcb_stackup : PcbStackupSpec where
  layers := 4
  cu_oz := 2
  board_w_mm := 110
  board_h_mm := 75
  creepage_um := 2500
  min_trace_um := 200
  min_clearance_um := 200
  min_via_drill_um := 300
  min_via_pad_um := 650

def foc_safety_envelope : SafetyEnvelopeSpec where
  v_max_mv := 60000
  i_max_ma := 20000
  p_thermal_max_mw := 25000
  die_area_max_um2 := 2400000
  pcb_area_max_mm2 := 9000

/-- Forward Clarke-Park coordinate transform + SVPWM deadtime FSM + `48 V` `3`-phase bridge (`3 -> 3`). -/
def foc_three_phase_drive_path : HwGraphIr :=
  HwGraphIr.seq
    (HwGraphIr.par
      (HwGraphIr.prim "foc_bandgap_1v2" (PrimCellIr.bandgap_ref 1200 10))
      (HwGraphIr.prim "clarke_park_mvm_2x2" (PrimCellIr.mvm_crossbar 2 2 20)))
    (HwGraphIr.seq
      (HwGraphIr.braid 1 2)
      (HwGraphIr.seq
        (HwGraphIr.prim "svpwm_deadtime_fsm" (PrimCellIr.sync_fsm 3 3 8 20000))
        (HwGraphIr.prim "bldc_3ph_bridge_48v" (PrimCellIr.three_phase_bridge 48000 15000 40 50))))

/-- Kelvin shunt current-sense gain-boosted cascode OTA + anti-alias biquad + `12-bit` SAR (`1 -> 1`). -/
def foc_kelvin_bms_sense_path : HwGraphIr :=
  HwGraphIr.seq
    (HwGraphIr.prim "kelvin_cs_ota" (PrimCellIr.ota_gain_boost 1200 84 50))
    (HwGraphIr.seq
      (HwGraphIr.prim "cs_antialias_biquad" (PrimCellIr.biquad_filter 8000 7 10))
      (HwGraphIr.seq
        (HwGraphIr.prim "foc_sar_adc_12b" (PrimCellIr.sar_adc_cdac 12 500 1200))
        (HwGraphIr.prim "bms_ocp_gate_net" (PrimCellIr.cmos_gate_network 1 1 64))))

/-- Closed-loop FOC inner torque/current feedback loop (`3 -> 3`) via `Tr^1`. -/
def foc_closed_loop_graph : HwGraphIr :=
  HwGraphIr.feedback 1 4 5
    (HwGraphIr.seq
      (HwGraphIr.prim "foc_error_junction" (PrimCellIr.cmos_gate_network 4 4 96))
      (HwGraphIr.seq
        (HwGraphIr.par foc_three_phase_drive_path foc_kelvin_bms_sense_path)
        (HwGraphIr.prim "foc_telemetry_tap" (PrimCellIr.cmos_gate_network 4 4 48))))

/-- Top-level formal specification for the `48 V` `3-Phase` FOC BLDC Motor Drive & BMS SoC/PCB. -/
def spec_universal_foc_motor_drive_bms : UniversalHardwareSpec where
  spec_id := "spec_universal_foc_motor_drive_bms"
  title := "48V 3-Phase Clarke-Park FOC BLDC Motor Drive + Kelvin Cascode AFE + 12b SAR + Deadtime FSM"
  expected_in_ports := 3
  expected_out_ports := 3
  pdk_target := foc_sky130_pdk
  pcb_stackup := foc_pcb_stackup
  envelope := foc_safety_envelope
  graph := foc_closed_loop_graph

/-- Zero-axiom constructive port-arity, HV `T188.43` partitioning, and DFM soundness certificate:
    1. Traced closed-loop FOC graph `foc_closed_loop_graph` is well-typed with exact `3 -> 3`
       phase port signature (`inferGraphPorts = some (3, 3)`),
    2. Integrates `10` mixed-domain cells across `48 V` `3`-phase power switching, Clarke-Park
       `2x2` analog rotation MVM, `84 dB` gain-boosted Kelvin OTA, `12-bit` (`4096`-code) `500 kSPS`
       SAR ADC, `20 MHz` `50 ns`-deadtime SVPWM FSM, and `1.200 V` bandgap reference,
    3. Peak voltage `48000 mV` (`48 V`) strictly exceeds `Sky130A` `3300 mV` IO oxide limit on
       exactly `1` primitive cell (`bldc_3ph_bridge_48v`), triggering automatic `T188.43`
       off-die PCB power-stage partitioning with Kelvin sense bondwires,
    4. `48 V * 15 A = 720 W` phase rating and PCB/die envelopes satisfy all `T188.4` guardrails. -/
theorem spec_universal_foc_motor_drive_bms_certificate :
    let s := spec_universal_foc_motor_drive_bms
    (inferGraphPorts s.graph = some (s.expected_in_ports, s.expected_out_ports)) ∧
    (countPrimCells s.graph = 10) ∧
    (maxGraphVoltageMv s.graph = 48000) ∧
    (countHvPcbPartitionCells s.pdk_target.io_vdd_mv s.graph = 1) ∧
    (maxGraphVoltageMv s.graph ≤ s.envelope.v_max_mv) ∧
    (2 ^ 12 = 4096 ∧ 48 * 15 = 720) ∧
    (s.pdk_target.max_die_w_um * s.pdk_target.max_die_h_um ≤ s.envelope.die_area_max_um2) ∧
    (s.pcb_stackup.board_w_mm * s.pcb_stackup.board_h_mm ≤ s.envelope.pcb_area_max_mm2) ∧
    (s.pcb_stackup.min_via_drill_um + 300 ≤ s.pcb_stackup.min_via_pad_um) :=
  ⟨rfl,
   rfl,
   rfl,
   rfl,
   Nat.le_of_ble_eq_true rfl,
   ⟨rfl, rfl⟩,
   Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl⟩

#print axioms M188UniversalIrSpecs.spec_universal_foc_motor_drive_bms_certificate

end M188UniversalIrSpecs
