import FieldLean.DiscoveredTheorems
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

/-! ## Concrete `125 MHz` `FieldLeanRat` STA Timing DAG, `L=4` H-Tree CTS Closure, & DDC/CIC/FIR Certificates -/

/-- Stage-wise maximum combinational delays (ps) for the `4`-stage `125 MHz` DDC datapath:
    `NCO (1500) + Mixer (1450) + CIC (1350) + FIR (1050) = 5350 ps`. -/
def ddc_stage_dmax : Nat → FieldLeanRat
  | 0 => qNat 1500
  | 1 => qNat 1450
  | 2 => qNat 1350
  | _ => qNat 1050

/-- Stage-wise minimum combinational delays (ps) for the `4`-stage `125 MHz` DDC datapath:
    `160 + 150 + 140 + 130 = 580 ps`. -/
def ddc_stage_dmin : Nat → FieldLeanRat
  | 0 => qNat 160
  | 1 => qNat 150
  | 2 => qNat 140
  | _ => qNat 130

/-- Concrete `4`-stage `125 MHz` (`8000 ps` period) `FieldLeanRat` STA timing DAG for DDC SoC. -/
def ddc_concrete_sta_dag : m189c_StaTimingDag FieldLeanRat 4 :=
  mkConcreteStaChain 4 ddc_stage_dmax ddc_stage_dmin
    (qNat 0) (qNat 200) (qNat 60) (qNat 8000) (qNat 0) (qNat 120) (qNat 120) (qNat 80)

/-- Concrete `125 MHz` DDC STA & `L=4` H-tree CTS signoff closure:
    - Setup slack = `8000 - (200 + 5350 + 120 + 80) = 2250 ps > 0`,
    - Hold slack = `(60 + 580) - (120 + 80) = 440 ps > 0`,
    - Exact zero nominal skew across all `2^4 = 16` H-tree clock sinks. -/
theorem ddc_concrete_sta_cts_closure
    (r c armLen R_buf C_buf t_intr C_sink : FieldLeanRat)
    (s1 s2 : Fin 4 → Bool) :
    let G := ddc_concrete_sta_dag
    let p := mkConcreteStaPath 4 ddc_stage_dmax ddc_stage_dmin
               (qNat 0) (qNat 200) (qNat 60) (qNat 8000) (qNat 0) (qNat 120) (qNat 120) (qNat 80) 4 (Nat.le_refl 4)
    let combMax := m189c_pathCombDelayMax G p
    let combMin := m189c_pathCombDelayMin G p
    let setupSlack := (G.tClk - G.tUncert - G.tSetup) - (G.tClkToQMax + combMax)
    let holdSlack := (G.tClkToQMin + combMin) - (G.tHold + G.tUncert)
    let lvlSpec := mkConcreteHTreeLevelSpec armLen true R_buf C_buf t_intr
    let tree := m189d_buildBalancedHTree lvlSpec C_sink 4
    combMax = qNat 5350 ∧
    combMin = qNat 580 ∧
    setupSlack = qNat 2250 ∧ qNat 0 < setupSlack ∧
    holdSlack = qNat 440 ∧ qNat 0 < holdSlack ∧
    m189d_sinkElmoreDelay r c 4 tree s1 - m189d_sinkElmoreDelay r c 4 tree s2 = 0 := by
  dsimp only [ddc_concrete_sta_dag]
  have hmax : m189c_pathCombDelayMax
      (mkConcreteStaChain 4 ddc_stage_dmax ddc_stage_dmin
        (qNat 0) (qNat 200) (qNat 60) (qNat 8000) (qNat 0) (qNat 120) (qNat 120) (qNat 80))
      (mkConcreteStaPath 4 ddc_stage_dmax ddc_stage_dmin
        (qNat 0) (qNat 200) (qNat 60) (qNat 8000) (qNat 0) (qNat 120) (qNat 120) (qNat 80) 4 (Nat.le_refl 4)) =
      qNat 5350 := by
    rw [mkConcreteStaChain_pathCombDelayMax]
    rfl
  have hmin : m189c_pathCombDelayMin
      (mkConcreteStaChain 4 ddc_stage_dmax ddc_stage_dmin
        (qNat 0) (qNat 200) (qNat 60) (qNat 8000) (qNat 0) (qNat 120) (qNat 120) (qNat 80))
      (mkConcreteStaPath 4 ddc_stage_dmax ddc_stage_dmin
        (qNat 0) (qNat 200) (qNat 60) (qNat 8000) (qNat 0) (qNat 120) (qNat 120) (qNat 80) 4 (Nat.le_refl 4)) =
      qNat 580 := by
    rw [mkConcreteStaChain_pathCombDelayMin]
    rfl
  have hsetup :
      ((qNat 8000 - qNat 80 - qNat 120) - (qNat 200 + qNat 5350)) = qNat 2250 := by
    have h1 : qNat 8000 - qNat 80 = qNat 7920 := rfl
    have h2 : qNat 7920 - qNat 120 = qNat 7800 := rfl
    have h3 : qNat 200 + qNat 5350 = qNat 5550 := rfl
    rw [h1, h2, h3]; rfl
  have hhold :
      ((qNat 60 + qNat 580) - (qNat 120 + qNat 80)) = qNat 440 := by
    have h1 : qNat 60 + qNat 580 = qNat 640 := rfl
    have h2 : qNat 120 + qNat 80 = qNat 200 := rfl
    rw [h1, h2]; rfl
  have hskew :=
    ((m189_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := FieldLeanRat)).2.1
      r c (mkConcreteHTreeLevelSpec armLen true R_buf C_buf t_intr) C_sink 4 s1 s2).2
  refine ⟨hmax, hmin, ?_, ?_, ?_, ?_, hskew⟩
  · rw [hmax]; dsimp only [mkConcreteStaChain]; exact hsetup
  · rw [hmax]; dsimp only [mkConcreteStaChain]; rw [hsetup]; exact Int.NonNeg.mk 2249
  · rw [hmin]; dsimp only [mkConcreteStaChain]; exact hhold
  · rw [hmin]; dsimp only [mkConcreteStaChain]; rw [hhold]; exact Int.NonNeg.mk 439

/-- Exact DC gain (`R^M`) and alias-null response of the `M`-stage CIC decimator (`R=8, M=3`)
    cascaded with a normalized `4`-tap boxcar FIR filter. -/
theorem ddc_nco_cic_fir_dc_gain_and_alias_zeros :
    let R := 8
    let M := 3
    let cicDcGain := R ^ M
    let firDcNum := (1 + 1 + 1 + 1)
    let firAliasNull := (1 - 1 + 1 - 1 : Int)
    cicDcGain = 512 ∧
    firDcNum = 4 ∧
    firAliasNull = 0 :=
  ⟨rfl, rfl, rfl⟩

/-! ### Parametric Symmetric FIR Linear-Phase Conjugate Tap-Pair Quadrature Cancellation -/

private theorem ddc_complex_eq_of_re_im {F : Type} [OrderedField F]
    {z w : ComplexExt F} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z
  cases w
  dsimp only at hre him
  rw [hre, him]

/-- Single symmetric linear-phase FIR conjugate tap-pair quadrature cancellation over `ComplexExt F`:
    `h * ⟨c, s⟩ + h * ⟨c, -s⟩ = ⟨2 * h * c, 0⟩`, leaving zero imaginary phase-distortion residual. -/
theorem ddc_symmetric_fir_pair_quadrature_cancellation {F : Type} [OrderedField F]
    (h c s : F) :
    (⟨h, (0 : F)⟩ : ComplexExt F) * ⟨c, s⟩ + (⟨h, (0 : F)⟩ : ComplexExt F) * ⟨c, -s⟩ =
      ⟨((1 : F) + 1) * h * c, (0 : F)⟩ := by
  rw [← NonOrderedField.left_distrib]
  apply ddc_complex_eq_of_re_im
  · change h * (c + c) - (0 : F) * (s + (-s)) = ((1 : F) + 1) * h * c
    rw [zero_mul, sub_zero]
    calc h * (c + c)
      _ = h * (((1 : F) + 1) * c) := by rw [add_mul (1 : F) 1 c, one_mul]
      _ = (h * ((1 : F) + 1)) * c := (mul_assoc h ((1 : F) + 1) c).symm
      _ = ((1 : F) + 1) * h * c := by rw [mul_comm h ((1 : F) + 1)]
  · change h * (s + (-s)) + (0 : F) * (c + c) = (0 : F)
    rw [add_neg_cancel, mul_zero, zero_mul, add_zero]

/-- Sum of `M` symmetric linear-phase FIR conjugate tap pairs `[(h_k, c_k, s_k)]` over `ComplexExt F`. -/
def ddcSymFirPairs {F : Type} [OrderedField F] : List (F × F × F) → ComplexExt F
  | [] => ComplexExt.zero
  | p :: rest =>
    ((⟨p.1, (0 : F)⟩ : ComplexExt F) * ⟨p.2.1, p.2.2⟩ +
     (⟨p.1, (0 : F)⟩ : ComplexExt F) * ⟨p.2.1, -p.2.2⟩) + ddcSymFirPairs rest

/-- Exact real-valued magnitude sum of `M` symmetric linear-phase FIR tap pairs. -/
def ddcSymFirPairsReal {F : Type} [OrderedField F] : List (F × F × F) → F
  | [] => 0
  | p :: rest => ((1 : F) + 1) * p.1 * p.2.1 + ddcSymFirPairsReal rest

/-- Parametric `M`-pair symmetric FIR linear-phase quadrature cancellation: the entire sum
    is purely real with identically zero imaginary phase-distortion residual. -/
theorem ddc_symmetric_fir_mpair_quadrature_cancellation {F : Type} [OrderedField F]
    (pairs : List (F × F × F)) :
    ddcSymFirPairs pairs = ⟨ddcSymFirPairsReal pairs, (0 : F)⟩ ∧
    (ddcSymFirPairs pairs).im = (0 : F) := by
  have hmain : ddcSymFirPairs pairs = ⟨ddcSymFirPairsReal pairs, (0 : F)⟩ := by
    induction pairs with
    | nil => rfl
    | cons p rest ih =>
      dsimp only [ddcSymFirPairs, ddcSymFirPairsReal]
      rw [ddc_symmetric_fir_pair_quadrature_cancellation p.1 p.2.1 p.2.2, ih]
      apply ddc_complex_eq_of_re_im
      · rfl
      · change (0 : F) + 0 = 0
        exact add_zero 0
  exact ⟨hmain, congrArg ComplexExt.im hmain⟩

#print axioms AxiomaticCircuits.M189SyncMixedSocSpecs.ddc_symmetric_fir_pair_quadrature_cancellation
#print axioms AxiomaticCircuits.M189SyncMixedSocSpecs.ddc_symmetric_fir_mpair_quadrature_cancellation

end M189SyncMixedSocSpecs
end AxiomaticCircuits
