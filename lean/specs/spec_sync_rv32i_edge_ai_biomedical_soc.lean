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

#print axioms AxiomaticCircuits.M189SyncMixedSocSpecs.spec_sync_rv32i_edge_ai_biomedical_soc_certificate
#print axioms AxiomaticCircuits.M189SyncMixedSocSpecs.spec_sync_rv32i_edge_ai_biomedical_soc_sta_cts_signoff

end M189SyncMixedSocSpecs
end AxiomaticCircuits
