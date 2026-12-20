import specs.spec_m189_ir_base

set_option autoImplicit false

/-!
# Synchronous RTL + Mixed-Signal SoC Graph IR Specification 2:
`100 MHz` `8-Stage` Unrolled `CORDIC` + `16-Bit` `Kogge-Stone`/`Booth-Wallace` `PI` Controller +
Deadtime `SVPWM` FSM + Kelvin Cascode `OTA` + `12-Bit` `SAR` + Off-Die `48 V` `3-Phase` Power PCB
-/

namespace AxiomaticCircuits
namespace M189SyncMixedSocSpecs

def foc_clock_target : ClockTimingTargetSpec where
  f_clk_mhz := 100
  period_ps := 10000
  uncertainty_ps := 90
  ocv_late_pct := 8
  ocv_early_pct := 5
  htree_levels := 3
  enable_icg := true
  enable_full_scan := true
  enable_dual_vt := true

def foc_sky130_pdk : PdkTargetSpec where
  pdk_name := "sky130A"
  dbu_nm := 1
  grid_nm := 5
  vdd_mv := 1800
  io_vdd_mv := 3300
  unithd_site_w_nm := 460
  unithd_site_h_nm := 2720
  max_tap_dist_nm := 12880
  max_antenna_ratio := 400

def foc_pcb_stackup : PcbStackupSpec where
  layers := 4
  cu_oz := 2
  board_w_mm := 115
  board_h_mm := 78
  creepage_um := 2500
  min_trace_um := 200
  min_clearance_um := 200
  min_via_drill_um := 300
  min_via_pad_um := 650

def foc_envelope : SafetyEnvelopeSpec where
  v_max_mv := 60000
  i_max_ma := 20000
  p_thermal_max_mw := 25000
  die_area_max_um2 := 4500000
  pcb_area_max_mm2 := 9500

/-- `100 MHz` `8-Stage` `CORDIC` + `Booth-Wallace` `d/q` channels + deadtime `SVPWM` + `48 V` `3`-phase bridge (`3 -> 3`). -/
def foc_cordic_svpwm_power_path : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.par
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "park_cordic16_s8" (SyncMixedPrimIr.cordic_rotator 16 8))
        (SyncMixedGraphIr.par
          (SyncMixedGraphIr.seq
            (SyncMixedGraphIr.prim "id_bw_mac16" (SyncMixedPrimIr.booth_wallace_mac 16 32))
            (SyncMixedGraphIr.prim "id_pipe_reg" (SyncMixedPrimIr.reg_stage 16 0)))
          (SyncMixedGraphIr.seq
            (SyncMixedGraphIr.prim "iq_bw_mac16" (SyncMixedPrimIr.booth_wallace_mac 16 32))
            (SyncMixedGraphIr.prim "iq_pipe_reg" (SyncMixedPrimIr.reg_stage 16 0)))))
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "foc_bg_1v2" (SyncMixedPrimIr.bandgap_ref 1200 10))
        (SyncMixedGraphIr.prim "foc_icg_pwm" (SyncMixedPrimIr.icg_clock_gate 48 45))))
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.braid 2 1)
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "svpwm_deadtime_dft_fsm" (SyncMixedPrimIr.scan_dft_fsm 3 3 16 100))
        (SyncMixedGraphIr.prim "hv_bldc_3ph_48v" (SyncMixedPrimIr.three_phase_bridge 48000 15000 40 50))))

/-- Kelvin Cascode `OTA` + `12-bit` `SAR` + `4-tap` `FIR` + `16-bit` `Kogge-Stone` PI feedback path (`1 -> 1`). -/
def foc_kelvin_pi_feedback_path : SyncMixedGraphIr :=
  SyncMixedGraphIr.seq
    (SyncMixedGraphIr.prim "kelvin_cascode_ota" (SyncMixedPrimIr.ota_gain_boost 1200 84 50))
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.prim "shunt_aa_biquad" (SyncMixedPrimIr.biquad_filter 10000 7 10))
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.prim "shunt_sar_12b" (SyncMixedPrimIr.sar_adc_cdac 12 1000 1200))
        (SyncMixedGraphIr.seq
          (SyncMixedGraphIr.prim "shunt_tfir_4tap" (SyncMixedPrimIr.transposed_fir 16 4))
          (SyncMixedGraphIr.feedback_reg 1 16 0
            (SyncMixedGraphIr.seq
              (SyncMixedGraphIr.prim "pi_ks_alu16" (SyncMixedPrimIr.kogge_stone_alu 16 0))
              (SyncMixedGraphIr.prim "pi_acc_tap_fsm" (SyncMixedPrimIr.scan_dft_fsm 1 2 8 100)))))))

/-- Outer register-guarded `3-Phase` FOC current-control SoC graph (`3 -> 3`). -/
def foc_full_soc_graph : SyncMixedGraphIr :=
  SyncMixedGraphIr.feedback_reg 1 16 0
    (SyncMixedGraphIr.seq
      (SyncMixedGraphIr.prim "foc_cmd_err_fsm" (SyncMixedPrimIr.scan_dft_fsm 4 4 12 100))
      (SyncMixedGraphIr.seq
        (SyncMixedGraphIr.par foc_cordic_svpwm_power_path foc_kelvin_pi_feedback_path)
        (SyncMixedGraphIr.prim "foc_fb_route_fsm" (SyncMixedPrimIr.scan_dft_fsm 4 4 8 100))))

def spec_sync_cordic_svpwm_foc_motor_soc : SyncMixedSocSpec where
  spec_id := "spec_sync_cordic_svpwm_foc_motor_soc"
  title := "100MHz 8-Stage CORDIC + 16b Kogge-Stone/Booth-Wallace PI + Deadtime SVPWM + Kelvin OTA + 12b SAR + Off-Die 48V 3-Phase PCB"
  expected_in_ports := 3
  expected_out_ports := 3
  clock_timing := foc_clock_target
  pdk_target := foc_sky130_pdk
  pcb_stackup := foc_pcb_stackup
  envelope := foc_envelope
  graph := foc_full_soc_graph

/-- Zero-axiom constructive soundness certificate for `spec_sync_cordic_svpwm_foc_motor_soc`. -/
theorem spec_sync_cordic_svpwm_foc_motor_soc_certificate :
    let s := spec_sync_cordic_svpwm_foc_motor_soc
    (inferSocPorts s.graph = some (s.expected_in_ports, s.expected_out_ports)) ∧
    (isCombLoopFree s.graph = true) ∧
    (countDigitalCells s.graph = 14) ∧
    (countAnalogCells s.graph = 5) ∧
    (countHvOffDieCells s.pdk_target.io_vdd_mv s.graph = 1) ∧
    (s.clock_timing.f_clk_mhz * s.clock_timing.period_ps = 1000000) ∧
    (2 ^ s.clock_timing.htree_levels = 8) ∧
    (28 * s.pdk_target.unithd_site_w_nm = s.pdk_target.max_tap_dist_nm) ∧
    (s.pcb_stackup.board_w_mm * s.pcb_stackup.board_h_mm ≤ s.envelope.pcb_area_max_mm2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩

/-- `Module_189` STA setup closure duality + Balanced `H`-tree (`L = 3`, `8` leaves) zero nominal skew signoff. -/
theorem spec_sync_cordic_svpwm_foc_motor_soc_sta_cts_signoff.{u}
    {F : Type u} [OrderedField F] [DecidableRel ((· ≤ ·) : F → F → Prop)]
    {N : Nat} (G : m189c_StaTimingDag F N)
    (r c : F) (lvlSpec : Nat → m189d_HTreeLevelSpec F) (C_sink : F)
    (s1 s2 : Fin spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels → Bool) :
    (((0 : F) ≤ m189c_staSetupSlack G N) ↔
      (∀ p : m189c_DagPath G 0 N,
        G.tClkToQMax + m189c_pathCombDelayMax G p + G.tSetup + G.tUncert ≤
          G.tClk + (G.tCap - G.tLaunch))) ∧
    (m189d_sinkElmoreDelay r c spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels
        (m189d_buildBalancedHTree lvlSpec C_sink spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels) s1 -
      m189d_sinkElmoreDelay r c spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels
        (m189d_buildBalancedHTree lvlSpec C_sink spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels) s2 = 0) :=
  ⟨(m189_dag_static_timing_analysis_arrival_required_slack_duality_theorem G).2.2.2,
   ((m189_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := F)).2.1
      r c lvlSpec C_sink spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels s1 s2).2⟩

#print axioms AxiomaticCircuits.M189SyncMixedSocSpecs.spec_sync_cordic_svpwm_foc_motor_soc_certificate
#print axioms AxiomaticCircuits.M189SyncMixedSocSpecs.spec_sync_cordic_svpwm_foc_motor_soc_sta_cts_signoff

end M189SyncMixedSocSpecs
end AxiomaticCircuits
