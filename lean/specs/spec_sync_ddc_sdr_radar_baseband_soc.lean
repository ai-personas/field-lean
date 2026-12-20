import specs.spec_m189_ir_base

set_option autoImplicit false

/-!
# Synchronous RTL + Mixed-Signal SoC Graph IR Specification 3:
`125 MHz` Quadrature Digital Down-Converter (`CORDIC` NCO + Dual `CIC` + `12-Tap` Transposed `FIR` +
Gray `CDC` `SPI` FIFO) + `50 Ohm` Zobel/Antoniou RF Front-End + Dual `12-Bit` `SAR` SoC
-/

namespace AxiomaticCircuits
namespace M189SyncMixedSocSpecs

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

/-- Zero-axiom constructive soundness certificate for `spec_sync_ddc_sdr_radar_baseband_soc`. -/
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
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩

/-- `Module_189` STA setup closure duality + Balanced `H`-tree (`L = 4`, `16` leaves) zero nominal skew signoff. -/
theorem spec_sync_ddc_sdr_radar_baseband_soc_sta_cts_signoff.{u}
    {F : Type u} [OrderedField F] [DecidableRel ((· ≤ ·) : F → F → Prop)]
    {N : Nat} (G : m189c_StaTimingDag F N)
    (r c : F) (lvlSpec : Nat → m189d_HTreeLevelSpec F) (C_sink : F)
    (s1 s2 : Fin spec_sync_ddc_sdr_radar_baseband_soc.clock_timing.htree_levels → Bool) :
    (((0 : F) ≤ m189c_staSetupSlack G N) ↔
      (∀ p : m189c_DagPath G 0 N,
        G.tClkToQMax + m189c_pathCombDelayMax G p + G.tSetup + G.tUncert ≤
          G.tClk + (G.tCap - G.tLaunch))) ∧
    (m189d_sinkElmoreDelay r c spec_sync_ddc_sdr_radar_baseband_soc.clock_timing.htree_levels
        (m189d_buildBalancedHTree lvlSpec C_sink spec_sync_ddc_sdr_radar_baseband_soc.clock_timing.htree_levels) s1 -
      m189d_sinkElmoreDelay r c spec_sync_ddc_sdr_radar_baseband_soc.clock_timing.htree_levels
        (m189d_buildBalancedHTree lvlSpec C_sink spec_sync_ddc_sdr_radar_baseband_soc.clock_timing.htree_levels) s2 = 0) :=
  ⟨(m189_dag_static_timing_analysis_arrival_required_slack_duality_theorem G).2.2.2,
   ((m189_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := F)).2.1
      r c lvlSpec C_sink spec_sync_ddc_sdr_radar_baseband_soc.clock_timing.htree_levels s1 s2).2⟩

#print axioms AxiomaticCircuits.M189SyncMixedSocSpecs.spec_sync_ddc_sdr_radar_baseband_soc_certificate
#print axioms AxiomaticCircuits.M189SyncMixedSocSpecs.spec_sync_ddc_sdr_radar_baseband_soc_sta_cts_signoff

end M189SyncMixedSocSpecs
end AxiomaticCircuits
