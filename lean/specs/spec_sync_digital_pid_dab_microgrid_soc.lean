import specs.spec_m189_ir_base

set_option autoImplicit false

/-!
# Synchronous RTL + Mixed-Signal SoC Graph IR Specification 4:
`80 MHz` Retimed Digital `PID` (`Kogge-Stone` + `Booth-Wallace MAC`) + `ICG`/Dual-`Vt` Low-Power
`8x8` Neural Load-Predictor `MVM` + `10-Bit` `SAR` + Off-Die `96 V / 48 V` `DAB` Microgrid PCB
-/

namespace AxiomaticCircuits
namespace M189SyncMixedSocSpecs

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

/-- Zero-axiom constructive soundness certificate for `spec_sync_digital_pid_dab_microgrid_soc`. -/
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
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl, rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩

/-- `Module_189` STA setup closure duality + Balanced `H`-tree (`L = 3`, `8` leaves) zero nominal skew signoff. -/
theorem spec_sync_digital_pid_dab_microgrid_soc_sta_cts_signoff.{u}
    {F : Type u} [OrderedField F] [DecidableRel ((· ≤ ·) : F → F → Prop)]
    {N : Nat} (G : m189c_StaTimingDag F N)
    (r c : F) (lvlSpec : Nat → m189d_HTreeLevelSpec F) (C_sink : F)
    (s1 s2 : Fin spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels → Bool) :
    (((0 : F) ≤ m189c_staSetupSlack G N) ↔
      (∀ p : m189c_DagPath G 0 N,
        G.tClkToQMax + m189c_pathCombDelayMax G p + G.tSetup + G.tUncert ≤
          G.tClk + (G.tCap - G.tLaunch))) ∧
    (m189d_sinkElmoreDelay r c spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels
        (m189d_buildBalancedHTree lvlSpec C_sink spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels) s1 -
      m189d_sinkElmoreDelay r c spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels
        (m189d_buildBalancedHTree lvlSpec C_sink spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels) s2 = 0) :=
  ⟨(m189_dag_static_timing_analysis_arrival_required_slack_duality_theorem G).2.2.2,
   ((m189_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := F)).2.1
      r c lvlSpec C_sink spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels s1 s2).2⟩

#print axioms AxiomaticCircuits.M189SyncMixedSocSpecs.spec_sync_digital_pid_dab_microgrid_soc_certificate
#print axioms AxiomaticCircuits.M189SyncMixedSocSpecs.spec_sync_digital_pid_dab_microgrid_soc_sta_cts_signoff

end M189SyncMixedSocSpecs
end AxiomaticCircuits
