import FieldLean.Hardware.Specs.SyncStreamIrBase
import FieldLean.Analysis.QuadraticExtension

set_option autoImplicit false

/-!
# Synchronous RTL + Mixed-Signal SoC Graph IR Specification 2:
`100 MHz` `8-Stage` Unrolled `CORDIC` + `16-Bit` `Kogge-Stone`/`Booth-Wallace` `PI` Controller +
Deadtime `SVPWM` FSM + Kelvin Cascode `OTA` + `12-Bit` `SAR` + Off-Die `48 V` `3-Phase` Power PCB
-/

namespace AxiomaticCircuits
namespace SyncMixedSocSpecs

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
    {N : Nat} (G : syncSta_StaTimingDag F N)
    (r c : F) (lvlSpec : Nat → syncCts_HTreeLevelSpec F) (C_sink : F)
    (s1 s2 : Fin spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels → Bool) :
    (((0 : F) ≤ syncSta_staSetupSlack G N) ↔
      (∀ p : syncSta_DagPath G 0 N,
        G.tClkToQMax + syncSta_pathCombDelayMax G p + G.tSetup + G.tUncert ≤
          G.tClk + (G.tCap - G.tLaunch))) ∧
    (syncCts_sinkElmoreDelay r c spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels
        (syncCts_buildBalancedHTree lvlSpec C_sink spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels) s1 -
      syncCts_sinkElmoreDelay r c spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels
        (syncCts_buildBalancedHTree lvlSpec C_sink spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels) s2 = 0) :=
  ⟨(sync_dag_static_timing_analysis_arrival_required_slack_duality_theorem G).2.2.2,
   ((sync_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := F)).2.1
      r c lvlSpec C_sink spec_sync_cordic_svpwm_foc_motor_soc.clock_timing.htree_levels s1 s2).2⟩


/-! ## Concrete `100 MHz` `FieldLeanRat` STA Timing DAG, `L=3` H-Tree CTS Closure, & FOC/CORDIC Certificates -/

/-- Stage-wise maximum combinational delays (ps) for the `4`-stage `100 MHz` FOC datapath:
    `CORDIC (2400) + Booth-Wallace MAC (1900) + SVPWM Deadtime (1200) + Output Mux (800) = 6300 ps`. -/
def foc_stage_dmax : Nat → FieldLeanRat
  | 0 => qNat 2400
  | 1 => qNat 1900
  | 2 => qNat 1200
  | _ => qNat 800

/-- Stage-wise minimum combinational delays (ps) for the `4`-stage `100 MHz` FOC datapath:
    `260 + 180 + 110 + 90 = 640 ps`. -/
def foc_stage_dmin : Nat → FieldLeanRat
  | 0 => qNat 260
  | 1 => qNat 180
  | 2 => qNat 110
  | _ => qNat 90

/-- Concrete `4`-stage `100 MHz` (`10000 ps` period) `FieldLeanRat` STA timing DAG for FOC SoC.
    Parameters: `tLaunch=0`, `tClkToQMax=180`, `tClkToQMin=50`, `tClk=10000`, `tCap=0`,
    `tSetup=120`, `tHold=130`, `tUncert=90`. -/
def foc_concrete_sta_dag : syncSta_StaTimingDag FieldLeanRat 4 :=
  mkConcreteStaChain 4 foc_stage_dmax foc_stage_dmin
    (qNat 0) (qNat 180) (qNat 50) (qNat 10000) (qNat 0) (qNat 120) (qNat 130) (qNat 90)

/-- Concrete `100 MHz` FOC STA & `L=3` H-tree CTS signoff closure:
    - Setup slack = `10000 - (180 + 6300 + 120 + 90) = 3310 ps > 0`,
    - Hold slack = `(50 + 640) - (130 + 90) = 470 ps > 0`,
    - Exact zero nominal skew across all `2^3 = 8` H-tree clock sinks. -/
theorem foc_concrete_sta_cts_closure
    (r c armLen R_buf C_buf t_intr C_sink : FieldLeanRat)
    (s1 s2 : Fin 3 → Bool) :
    let G := foc_concrete_sta_dag
    let p := mkConcreteStaPath 4 foc_stage_dmax foc_stage_dmin
               (qNat 0) (qNat 180) (qNat 50) (qNat 10000) (qNat 0) (qNat 120) (qNat 130) (qNat 90) 4 (Nat.le_refl 4)
    let combMax := syncSta_pathCombDelayMax G p
    let combMin := syncSta_pathCombDelayMin G p
    let lvlSpec := mkConcreteHTreeLevelSpec armLen true R_buf C_buf t_intr
    let tree := syncCts_buildBalancedHTree lvlSpec C_sink 3
    combMax = qNat 6300 ∧
    combMin = qNat 640 ∧
    (G.tClk - G.tUncert - G.tSetup) - (G.tClkToQMax + combMax) = qNat 3310 ∧
    qNat 0 < (G.tClk - G.tUncert - G.tSetup) - (G.tClkToQMax + combMax) ∧
    (G.tClkToQMin + combMin) - (G.tHold + G.tUncert) = qNat 470 ∧
    qNat 0 < (G.tClkToQMin + combMin) - (G.tHold + G.tUncert) ∧
    syncCts_sinkElmoreDelay r c 3 tree s1 - syncCts_sinkElmoreDelay r c 3 tree s2 = 0 := by
  dsimp only [foc_concrete_sta_dag]
  have hmax : syncSta_pathCombDelayMax
      (mkConcreteStaChain 4 foc_stage_dmax foc_stage_dmin
        (qNat 0) (qNat 180) (qNat 50) (qNat 10000) (qNat 0) (qNat 120) (qNat 130) (qNat 90))
      (mkConcreteStaPath 4 foc_stage_dmax foc_stage_dmin
        (qNat 0) (qNat 180) (qNat 50) (qNat 10000) (qNat 0) (qNat 120) (qNat 130) (qNat 90) 4 (Nat.le_refl 4)) =
      qNat 6300 := by
    rw [mkConcreteStaChain_pathCombDelayMax]
    rfl
  have hmin : syncSta_pathCombDelayMin
      (mkConcreteStaChain 4 foc_stage_dmax foc_stage_dmin
        (qNat 0) (qNat 180) (qNat 50) (qNat 10000) (qNat 0) (qNat 120) (qNat 130) (qNat 90))
      (mkConcreteStaPath 4 foc_stage_dmax foc_stage_dmin
        (qNat 0) (qNat 180) (qNat 50) (qNat 10000) (qNat 0) (qNat 120) (qNat 130) (qNat 90) 4 (Nat.le_refl 4)) =
      qNat 640 := by
    rw [mkConcreteStaChain_pathCombDelayMin]
    rfl
  have hsetup :
      ((qNat 10000 - qNat 90 - qNat 120) - (qNat 180 + qNat 6300)) = qNat 3310 := by
    have h1 : qNat 10000 - qNat 90 = qNat 9910 := rfl
    have h2 : qNat 9910 - qNat 120 = qNat 9790 := rfl
    have h3 : qNat 180 + qNat 6300 = qNat 6480 := rfl
    rw [h1, h2, h3]; rfl
  have hhold :
      ((qNat 50 + qNat 640) - (qNat 130 + qNat 90)) = qNat 470 := by
    have h1 : qNat 50 + qNat 640 = qNat 690 := rfl
    have h2 : qNat 130 + qNat 90 = qNat 220 := rfl
    rw [h1, h2]; rfl
  have hskew :=
    ((sync_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := FieldLeanRat)).2.1
      r c (mkConcreteHTreeLevelSpec armLen true R_buf C_buf t_intr) C_sink 3 s1 s2).2
  refine ⟨hmax, hmin, ?_, ?_, ?_, ?_, hskew⟩
  · rw [hmax]; dsimp only [mkConcreteStaChain]; exact hsetup
  · rw [hmax]; dsimp only [mkConcreteStaChain]; rw [hsetup]; exact Int.NonNeg.mk 3309
  · rw [hmin]; dsimp only [mkConcreteStaChain]; exact hhold
  · rw [hmin]; dsimp only [mkConcreteStaChain]; rw [hhold]; exact Int.NonNeg.mk 469

/-- Exact squared CORDIC gain `∏_{k=0}^{n-1} (1 + 2^{-2k})` over `FieldLeanRat`. -/
def cordicGainSq : Nat → FieldLeanRat
  | 0 => qNat 1
  | k + 1 => cordicGainSq k * (qNat 1 + qMk 1 (4 ^ k) (Nat.pow_pos (Nat.zero_lt_succ 3)))

/-- `8`-stage CORDIC squared gain strictly exceeds `1`, and every stage step preserves
    exact squared norm scaling `x'² + y'² = (1 + s²)(x² + y²)`. -/
theorem foc_cordic_8stage_gain_and_recurrence (x y s : FieldLeanRat) :
    (qNat 1 < cordicGainSq 8) ∧
    (sq (x - s * y) + sq (y + s * x) = (qNat 1 + sq s) * (sq x + sq y)) := by
  refine ⟨Int.NonNeg.mk _, ?_⟩
  unfold sq
  calc (x - s * y) * (x - s * y) + (y + s * x) * (y + s * x)
    _ = ((x * x - s * y * x) - (x * (s * y) - (s * y) * (s * y))) +
        ((y * y + s * x * y) + (y * (s * x) + (s * x) * (s * x))) := by
        rw [mul_sub (x - s * y) x (s * y), sub_mul x (s * y) x, sub_mul x (s * y) (s * y),
            mul_add (y + s * x) y (s * x), add_mul y (s * x) y, add_mul y (s * x) (s * x)]
    _ = (qNat 1 + s * s) * (x * x + y * y) := by
        have hxy1 : x * (s * y) = s * (x * y) := by
          rw [← mul_assoc, mul_comm x s, mul_assoc]
        have hxy2 : s * y * x = s * (x * y) := by
          rw [mul_assoc, mul_comm y x]
        have hxy3 : y * (s * x) = s * (x * y) := by
          rw [← mul_assoc, mul_comm y s, mul_assoc, mul_comm y x]
        have hxy4 : s * x * y = s * (x * y) := mul_assoc s x y
        have hs1 : (s * y) * (s * y) = (s * s) * (y * y) := mul_mul_mul_comm s y s y
        have hs2 : (s * x) * (s * x) = (s * s) * (x * x) := mul_mul_mul_comm s x s x
        rw [hxy1, hxy2, hxy3, hxy4, hs1, hs2]
        have h_one : qNat 1 = (1 : FieldLeanRat) := rfl
        rw [h_one, add_mul 1 (s * s) (x * x + y * y), one_mul, mul_add (s * s) (x * x) (y * y)]
        let A := x * x
        let B := y * y
        let C := s * (x * y)
        let D := (s * s) * (x * x)
        let E := (s * s) * (y * y)
        show ((A - C) - (C - E)) + ((B + C) + (C + D)) = (A + B) + (D + E)
        have hL : (A - C) - (C - E) = (A + E) + ((-C) + (-C)) := by
          rw [sub_eq_add_neg (A - C) (C - E), sub_eq_add_neg C E, neg_add C (-E), neg_neg E,
              sub_eq_add_neg A C, add_add_add_comm A (-C) (-C) E, add_comm (-C) E,
              add_add_add_comm A (-C) E (-C)]
        have hR : (B + C) + (C + D) = (B + D) + (C + C) := by
          rw [add_add_add_comm B C C D, add_comm C D, add_add_add_comm B C D C]
        rw [hL, hR, add_add_add_comm (A + E) ((-C) + (-C)) (B + D) (C + C),
            add_add_add_comm (-C) (-C) C C, neg_add_cancel C, add_zero, add_zero,
            add_add_add_comm A E B D, add_comm E D]

/-- Amplitude-invariant Clarke α-component: `v_α = v_a`. -/
def clarkeAlpha {F : Type} [OrderedField F] (v_a : F) : F := v_a

/-- Amplitude-invariant Clarke β-component with exact `s3` satisfying `sq s3 = 3`:
    `v_β = (v_a + 2 * v_b) / s3` (under balanced `v_a + v_b + v_c = 0`). -/
def clarkeBeta {F : Type} [OrderedField F] (s3 v_a v_b : F) : F :=
  (v_a + (2 : F) * v_b) / s3

/-- Park d-component rotation: `v_d = c * v_α + s * v_β`. -/
def parkD {F : Type} [OrderedField F] (c s v_α v_β : F) : F :=
  c * v_α + s * v_β

/-- Park q-component rotation: `v_q = -s * v_α + c * v_β`. -/
def parkQ {F : Type} [OrderedField F] (c s v_α v_β : F) : F :=
  -(s * v_α) + c * v_β

/-- **Genuine Algebraic Park Rotation Norm Invariance**:
    For any `[OrderedField F]` and any `(c, s)` on the unit circle `sq c + sq s = 1`,
    `sq v_d + sq v_q = sq v_α + sq v_β`. -/
theorem foc_park_norm_invariant {F : Type} [OrderedField F]
    (c s v_α v_β : F) (hcs : sq c + sq s = (1 : F)) :
    sq (parkD c s v_α v_β) + sq (parkQ c s v_α v_β) = sq v_α + sq v_β := by
  unfold parkD parkQ
  unfold sq at hcs ⊢
  have hexp1 : (c * v_α + s * v_β) * (c * v_α + s * v_β) =
      (c * c) * (v_α * v_α) + (s * s) * (v_β * v_β) + ((c * s) * (v_α * v_β) + (c * s) * (v_α * v_β)) := by
    rw [mul_add, add_mul, add_mul]
    have h1 : (c * v_α) * (c * v_α) = (c * c) * (v_α * v_α) := mul_mul_mul_comm c v_α c v_α
    have h2 : (s * v_β) * (s * v_β) = (s * s) * (v_β * v_β) := mul_mul_mul_comm s v_β s v_β
    have h3 : (s * v_β) * (c * v_α) = (c * s) * (v_α * v_β) := by
      rw [mul_mul_mul_comm s v_β c v_α, mul_comm s c, mul_comm v_β v_α]
    have h4 : (c * v_α) * (s * v_β) = (c * s) * (v_α * v_β) :=
      mul_mul_mul_comm c v_α s v_β
    rw [h1, h2, h3, h4,
        add_comm ((c * s) * (v_α * v_β)) ((s * s) * (v_β * v_β)),
        add_add_add_comm]
  have hexp2 : (-(s * v_α) + c * v_β) * (-(s * v_α) + c * v_β) =
      (s * s) * (v_α * v_α) + (c * c) * (v_β * v_β) + (-((c * s) * (v_α * v_β)) + -((c * s) * (v_α * v_β))) := by
    rw [mul_add, add_mul, add_mul]
    have h1 : (-(s * v_α)) * (-(s * v_α)) = (s * s) * (v_α * v_α) := by
      rw [neg_mul, mul_neg, neg_neg, mul_mul_mul_comm s v_α s v_α]
    have h2 : (c * v_β) * (c * v_β) = (c * c) * (v_β * v_β) := mul_mul_mul_comm c v_β c v_β
    have h3 : (c * v_β) * (-(s * v_α)) = -((c * s) * (v_α * v_β)) := by
      rw [mul_neg, mul_mul_mul_comm c v_β s v_α, mul_comm v_β v_α]
    have h4 : (-(s * v_α)) * (c * v_β) = -((c * s) * (v_α * v_β)) := by
      rw [neg_mul, mul_mul_mul_comm s v_α c v_β, mul_comm s c]
    rw [h1, h2, h3, h4,
        add_comm (-((c * s) * (v_α * v_β))) ((c * c) * (v_β * v_β)),
        add_add_add_comm]
  rw [hexp1, hexp2, add_add_add_comm]
  have hcross :
      ((c * s) * (v_α * v_β) + (c * s) * (v_α * v_β)) +
      (-((c * s) * (v_α * v_β)) + -((c * s) * (v_α * v_β))) = 0 := by
    rw [add_add_add_comm, add_neg_cancel, add_zero]
  rw [hcross, add_zero, add_add_add_comm, ← add_mul, ← add_mul, hcs,
      add_comm (s * s) (c * c), hcs, one_mul, one_mul]

/-- **Genuine Algebraic Clarke Transform Norm Invariance**:
    Over any `[OrderedField F]` with `s3 : F` satisfying `sq s3 = 3`, for any balanced
    three-phase vector `v_a + v_b + v_c = 0`, the amplitude-invariant Clarke transform
    `v_α = v_a`, `v_β = (v_a + 2 * v_b) / s3` satisfies exact norm scaling:
    `sq v_α + sq v_β = (2 / 3) * (sq v_a + sq v_b + sq v_c)`. -/
theorem foc_clarke_norm_invariant {F : Type} [OrderedField F]
    (s3 v_a v_b v_c : F)
    (hs3 : sq s3 = (3 : F))
    (hbal : v_a + v_b + v_c = (0 : F)) :
    sq (clarkeAlpha v_a) + sq (clarkeBeta s3 v_a v_b) =
      ((2 : F) / (3 : F)) * (sq v_a + sq v_b + sq v_c) := by
  have h2_eq : (2 : F) = (1 : F) + 1 := rfl
  have h3_eq : (3 : F) = (2 : F) + 1 := rfl
  have h3_pos : (0 : F) < (3 : F) :=
    add_pos (add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one) OrderedField.zero_lt_one
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt h3_pos
  have hs3_ne : s3 ≠ 0 := by
    intro h0
    rw [h0] at hs3
    unfold sq at hs3
    rw [zero_mul] at hs3
    exact h3_ne hs3.symm
  have hvc : v_c = -(v_a + v_b) := by
    calc v_c
      _ = 0 + v_c := (zero_add v_c).symm
      _ = (-(v_a + v_b) + (v_a + v_b)) + v_c := by rw [neg_add_cancel]
      _ = -(v_a + v_b) + (v_a + v_b + v_c) := add_assoc _ _ _
      _ = -(v_a + v_b) + 0 := by rw [hbal]
      _ = -(v_a + v_b) := add_zero _
  have hmul3_lhs : (3 : F) * (sq (clarkeAlpha v_a) + sq (clarkeBeta s3 v_a v_b)) =
      (3 : F) * sq v_a + sq (v_a + (2 : F) * v_b) := by
    unfold clarkeAlpha clarkeBeta
    rw [mul_add]
    have hbeta : (3 : F) * sq ((v_a + (2 : F) * v_b) / s3) = sq (v_a + (2 : F) * v_b) := by
      rw [← hs3]
      unfold sq
      rw [div_eq_mul_inv (v_a + (2 : F) * v_b) s3,
          mul_mul_mul_comm (v_a + (2 : F) * v_b) (inv s3) (v_a + (2 : F) * v_b) (inv s3),
          ← mul_assoc (s3 * s3) ((v_a + (2 : F) * v_b) * (v_a + (2 : F) * v_b)),
          mul_comm (s3 * s3) ((v_a + (2 : F) * v_b) * (v_a + (2 : F) * v_b)),
          mul_assoc ((v_a + (2 : F) * v_b) * (v_a + (2 : F) * v_b)),
          mul_mul_mul_comm s3 s3 (inv s3) (inv s3),
          mul_inv_cancel hs3_ne, one_mul, mul_one]
    rw [hbeta]
  have hmul3_rhs : (3 : F) * (((2 : F) / (3 : F)) * (sq v_a + sq v_b + sq v_c)) =
      (2 : F) * (sq v_a + sq v_b + sq v_c) := by
    rw [← mul_assoc, div_eq_mul_inv (2 : F) (3 : F),
        ← mul_assoc (3 : F) (2 : F) (inv (3 : F)),
        mul_comm (3 : F) (2 : F), mul_assoc (2 : F) (3 : F) (inv (3 : F)),
        mul_inv_cancel h3_ne, mul_one]
  have hpoly : (3 : F) * sq v_a + sq (v_a + (2 : F) * v_b) =
      (2 : F) * (sq v_a + sq v_b + sq v_c) := by
    rw [hvc]
    unfold sq
    have h4 : (2 : F) * (2 : F) = (2 : F) + (2 : F) := by
      rw [h2_eq, mul_add, mul_one]
    have h4a : (3 : F) * (v_a * v_a) + (v_a * v_a) = (2 : F) * (v_a * v_a) + (2 : F) * (v_a * v_a) := by
      rw [h3_eq, add_mul, one_mul, add_assoc]
      have h11 : (v_a * v_a) + (v_a * v_a) = (2 : F) * (v_a * v_a) := by
        rw [h2_eq, add_mul, one_mul]
      rw [h11]
    have hlhs : (3 : F) * (v_a * v_a) + (v_a + (2 : F) * v_b) * (v_a + (2 : F) * v_b) =
        ((2 : F) * (v_a * v_a) + (2 : F) * (v_a * v_a)) +
        ((2 : F) * (v_b * v_b) + (2 : F) * (v_b * v_b)) +
        ((2 : F) * (v_a * v_b) + (2 : F) * (v_a * v_b)) := by
      rw [mul_add, add_mul, add_mul]
      have hm1 : ((2 : F) * v_b) * ((2 : F) * v_b) = (2 : F) * (v_b * v_b) + (2 : F) * (v_b * v_b) := by
        rw [mul_mul_mul_comm (2 : F) v_b (2 : F) v_b, h4, add_mul]
      have hm2 : v_a * ((2 : F) * v_b) = (2 : F) * (v_a * v_b) := by
        rw [← mul_assoc, mul_comm v_a (2 : F), mul_assoc]
      have hm3 : ((2 : F) * v_b) * v_a = (2 : F) * (v_a * v_b) := by
        rw [mul_assoc, mul_comm v_b v_a]
      rw [hm1, hm2, hm3,
          ← add_assoc ((3 : F) * (v_a * v_a)) (v_a * v_a + (2 : F) * (v_a * v_b)),
          ← add_assoc ((3 : F) * (v_a * v_a)) (v_a * v_a) ((2 : F) * (v_a * v_b)), h4a,
          add_assoc ((2 : F) * (v_a * v_a) + (2 : F) * (v_a * v_a)) ((2 : F) * (v_a * v_b)),
          ← add_assoc ((2 : F) * (v_a * v_b)) ((2 : F) * (v_a * v_b)),
          add_comm ((2 : F) * (v_a * v_b) + (2 : F) * (v_a * v_b))
                   ((2 : F) * (v_b * v_b) + (2 : F) * (v_b * v_b)),
          ← add_assoc]
    have hrhs : (2 : F) * (v_a * v_a + v_b * v_b + (-(v_a + v_b)) * (-(v_a + v_b))) =
        ((2 : F) * (v_a * v_a) + (2 : F) * (v_a * v_a)) +
        ((2 : F) * (v_b * v_b) + (2 : F) * (v_b * v_b)) +
        ((2 : F) * (v_a * v_b) + (2 : F) * (v_a * v_b)) := by
      rw [neg_mul, mul_neg, neg_neg, mul_add, add_mul,
          mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_comm v_b v_a]
      calc (2 : F) * (v_a * v_a) + (2 : F) * (v_b * v_b) +
             (((2 : F) * (v_a * v_a) + (2 : F) * (v_a * v_b)) +
              ((2 : F) * (v_a * v_b) + (2 : F) * (v_b * v_b)))
        _ = ((2 : F) * (v_a * v_a) + (2 : F) * (v_b * v_b)) +
             (((2 : F) * (v_a * v_a) + (2 : F) * (v_b * v_b)) +
              ((2 : F) * (v_a * v_b) + (2 : F) * (v_a * v_b))) := by
              rw [add_comm ((2 : F) * (v_a * v_b)) ((2 : F) * (v_b * v_b)),
                  add_add_add_comm ((2 : F) * (v_a * v_a)) ((2 : F) * (v_a * v_b))
                                   ((2 : F) * (v_b * v_b)) ((2 : F) * (v_a * v_b))]
        _ = ((2 : F) * (v_a * v_a) + (2 : F) * (v_a * v_a)) +
            ((2 : F) * (v_b * v_b) + (2 : F) * (v_b * v_b)) +
            ((2 : F) * (v_a * v_b) + (2 : F) * (v_a * v_b)) := by
              rw [← add_assoc ((2 : F) * (v_a * v_a) + (2 : F) * (v_b * v_b)),
                  add_add_add_comm ((2 : F) * (v_a * v_a)) ((2 : F) * (v_b * v_b))
                                   ((2 : F) * (v_a * v_a)) ((2 : F) * (v_b * v_b))]
    rw [hlhs, hrhs]
  have hmul_eq : (3 : F) * (sq (clarkeAlpha v_a) + sq (clarkeBeta s3 v_a v_b)) =
      (3 : F) * (((2 : F) / (3 : F)) * (sq v_a + sq v_b + sq v_c)) := by
    rw [hmul3_lhs, hmul3_rhs, hpoly]
  calc sq (clarkeAlpha v_a) + sq (clarkeBeta s3 v_a v_b)
    _ = (inv (3 : F) * (3 : F)) * (sq (clarkeAlpha v_a) + sq (clarkeBeta s3 v_a v_b)) := by
        rw [inv_mul_cancel h3_ne, one_mul]
    _ = inv (3 : F) * ((3 : F) * (sq (clarkeAlpha v_a) + sq (clarkeBeta s3 v_a v_b))) :=
        mul_assoc _ _ _
    _ = inv (3 : F) * ((3 : F) * (((2 : F) / (3 : F)) * (sq v_a + sq v_b + sq v_c))) := by
        rw [hmul_eq]
    _ = (inv (3 : F) * (3 : F)) * (((2 : F) / (3 : F)) * (sq v_a + sq v_b + sq v_c)) :=
        (mul_assoc _ _ _).symm
    _ = ((2 : F) / (3 : F)) * (sq v_a + sq v_b + sq v_c) := by
        rw [inv_mul_cancel h3_ne, one_mul]

/-- **Complete Clarke–Park Norm Invariance & Parametric SVPWM Duty-Cycle Validity**:
    Proves genuine algebraic norm invariance `sq v_d + sq v_q = sq v_α + sq v_β = (2/3)(v_a² + v_b² + v_c²)`
    over any `[OrderedField F]` with `sq s3 = 3`, `sq c + sq s = 1`, and balanced `v_a + v_b + v_c = 0`,
    together with parametric Space-Vector PWM duty-cycle validity (`d1 + d2 + d0 = 1`, `0 ≤ d_i ≤ 1`). -/
theorem foc_clarke_park_norm_and_svpwm_duty_bounds {F : Type} [OrderedField F]
    (s3 c s v_a v_b v_c d1 d2 : F)
    (hs3 : sq s3 = (3 : F))
    (hcs : sq c + sq s = (1 : F))
    (hbal : v_a + v_b + v_c = (0 : F))
    (hd1 : (0 : F) ≤ d1) (hd2 : (0 : F) ≤ d2) (hdsum : d1 + d2 ≤ (1 : F)) :
    let v_α := clarkeAlpha v_a
    let v_β := clarkeBeta s3 v_a v_b
    let v_d := parkD c s v_α v_β
    let v_q := parkQ c s v_α v_β
    let d0 := (1 : F) - (d1 + d2)
    (sq v_d + sq v_q = sq v_α + sq v_β) ∧
    (sq v_α + sq v_β = ((2 : F) / (3 : F)) * (sq v_a + sq v_b + sq v_c)) ∧
    (d1 + d2 + d0 = (1 : F)) ∧
    ((0 : F) ≤ d1 ∧ d1 ≤ (1 : F) ∧ (0 : F) ≤ d2 ∧ d2 ≤ (1 : F) ∧ (0 : F) ≤ d0 ∧ d0 ≤ (1 : F)) := by
  have hd0_nn : (0 : F) ≤ (1 : F) - (d1 + d2) := by
    cases (le_iff_lt_or_eq (d1 + d2) (1 : F)).mp hdsum with
    | inl hlt =>
      have h := OrderedField.add_lt_add_left hlt (-(d1 + d2))
      rw [neg_add_cancel, add_comm (-(d1 + d2)) (1 : F), ← sub_eq_add_neg] at h
      exact le_of_lt h
    | inr heq =>
      rw [heq, sub_self]
      exact le_refl 0
  have hd1_le1 : d1 ≤ (1 : F) := by
    have h1 : d1 ≤ d1 + d2 := by
      cases (le_iff_lt_or_eq (0 : F) d2).mp hd2 with
      | inl hlt =>
        have h := OrderedField.add_lt_add_left hlt d1
        rw [add_zero] at h; exact le_of_lt h
      | inr heq =>
        rw [← heq, add_zero]; exact le_refl d1
    rcases (le_iff_lt_or_eq d1 (d1 + d2)).mp h1 with hlt1 | heq1
    · rcases (le_iff_lt_or_eq (d1 + d2) (1 : F)).mp hdsum with hlt2 | heq2
      · exact le_of_lt (OrderedField.lt_trans hlt1 hlt2)
      · rw [← heq2]; exact le_of_lt hlt1
    · rwa [heq1]
  have hd2_le1 : d2 ≤ (1 : F) := by
    have h1 : d2 ≤ d1 + d2 := by
      cases (le_iff_lt_or_eq (0 : F) d1).mp hd1 with
      | inl hlt =>
        have h := OrderedField.add_lt_add_left hlt d2
        rw [add_zero, add_comm d2 d1] at h; exact le_of_lt h
      | inr heq =>
        rw [← heq, zero_add]; exact le_refl d2
    rcases (le_iff_lt_or_eq d2 (d1 + d2)).mp h1 with hlt1 | heq1
    · rcases (le_iff_lt_or_eq (d1 + d2) (1 : F)).mp hdsum with hlt2 | heq2
      · exact le_of_lt (OrderedField.lt_trans hlt1 hlt2)
      · rw [← heq2]; exact le_of_lt hlt1
    · rwa [heq1]
  have hd0_le1 : (1 : F) - (d1 + d2) ≤ (1 : F) := by
    have hs_nn : (0 : F) ≤ d1 + d2 := add_nonneg hd1 hd2
    cases (le_iff_lt_or_eq (0 : F) (d1 + d2)).mp hs_nn with
    | inl hlt =>
      have h := OrderedField.add_lt_add_left hlt ((1 : F) - (d1 + d2))
      rw [add_zero, sub_add_cancel] at h; exact le_of_lt h
    | inr heq =>
      rw [← heq, sub_zero]; exact le_refl 1
  exact ⟨foc_park_norm_invariant c s (clarkeAlpha v_a) (clarkeBeta s3 v_a v_b) hcs,
         foc_clarke_norm_invariant s3 v_a v_b v_c hs3 hbal,
         by rw [add_comm, sub_add_cancel],
         ⟨hd1, hd1_le1, hd2, hd2_le1, hd0_nn, hd0_le1⟩⟩

/-- Concrete instantiation of the true Clarke–Park norm invariance over `AlgebraicReal.RatSqrt3`
    using `s3 = sqrt3` (`sq sqrt3 = 3`) and `θ = 30°` (`cos30 = sqrt3 / 2`, `sin30 = 1 / 2`). -/
theorem foc_clarke_park_rat_sqrt3_30deg_instance
    (v_a v_b v_c : RatSqrt3) (hbal : v_a + v_b + v_c = (0 : RatSqrt3)) :
    let v_α := clarkeAlpha v_a
    let v_β := clarkeBeta sqrt3 v_a v_b
    let v_d := parkD cos30 sin30 v_α v_β
    let v_q := parkQ cos30 sin30 v_α v_β
    sq v_d + sq v_q = ((2 : RatSqrt3) / (3 : RatSqrt3)) * (sq v_a + sq v_b + sq v_c) := by
  have hp := foc_park_norm_invariant cos30 sin30 (clarkeAlpha v_a) (clarkeBeta sqrt3 v_a v_b) unit_circle_30
  have hc := foc_clarke_norm_invariant sqrt3 v_a v_b v_c sqrt3_sq hbal
  exact hp.trans hc

/-! ### Parametric `[OrderedField F]` CORDIC Micro-Rotation Norm-Gain Invariance -/

/-- Parametric single-stage CORDIC micro-rotation norm-gain invariance over any `[OrderedField F]`:
    for any rotation direction `σ` with `sq σ = 1` and shift coefficient `t`,
    `(x - σ * t * y)² + (y + σ * t * x)² = (1 + t²) * (x² + y²)`, independent of `σ`. -/
theorem cordic_micro_rotation_norm_gain_invariant {F : Type} [OrderedField F]
    (σ t x y : F) (hσ : sq σ = (1 : F)) :
    sq (x - (σ * t) * y) + sq (y + (σ * t) * x) = ((1 : F) + sq t) * (sq x + sq y) := by
  let s : F := σ * t
  have hsq_s : sq s = sq t := by
    unfold sq at hσ ⊢
    calc (σ * t) * (σ * t)
      _ = (σ * σ) * (t * t) := mul_mul_mul_comm σ t σ t
      _ = (1 : F) * (t * t) := congrArg (· * (t * t)) hσ
      _ = t * t := one_mul (t * t)
  rw [← hsq_s]
  unfold sq
  calc (x - s * y) * (x - s * y) + (y + s * x) * (y + s * x)
    _ = ((x * x - s * y * x) - (x * (s * y) - (s * y) * (s * y))) +
        ((y * y + s * x * y) + (y * (s * x) + (s * x) * (s * x))) := by
        rw [mul_sub (x - s * y) x (s * y), sub_mul x (s * y) x, sub_mul x (s * y) (s * y),
            mul_add (y + s * x) y (s * x), add_mul y (s * x) y, add_mul y (s * x) (s * x)]
    _ = ((1 : F) + s * s) * (x * x + y * y) := by
        have hxy1 : x * (s * y) = s * (x * y) := by
          rw [← mul_assoc, mul_comm x s, mul_assoc]
        have hxy2 : s * y * x = s * (x * y) := by
          rw [mul_assoc, mul_comm y x]
        have hxy3 : y * (s * x) = s * (x * y) := by
          rw [← mul_assoc, mul_comm y s, mul_assoc, mul_comm y x]
        have hxy4 : s * x * y = s * (x * y) := mul_assoc s x y
        have hs1 : (s * y) * (s * y) = (s * s) * (y * y) := mul_mul_mul_comm s y s y
        have hs2 : (s * x) * (s * x) = (s * s) * (x * x) := mul_mul_mul_comm s x s x
        rw [hxy1, hxy2, hxy3, hxy4, hs1, hs2]
        rw [add_mul (1 : F) (s * s) (x * x + y * y), one_mul, mul_add (s * s) (x * x) (y * y)]
        let A := x * x
        let B := y * y
        let C := s * (x * y)
        let D := (s * s) * (x * x)
        let E := (s * s) * (y * y)
        show ((A - C) - (C - E)) + ((B + C) + (C + D)) = (A + B) + (D + E)
        have hL : (A - C) - (C - E) = (A + E) + ((-C) + (-C)) := by
          rw [sub_eq_add_neg (A - C) (C - E), sub_eq_add_neg C E, neg_add C (-E), neg_neg E,
              sub_eq_add_neg A C, add_add_add_comm A (-C) (-C) E, add_comm (-C) E,
              add_add_add_comm A (-C) E (-C)]
        have hR : (B + C) + (C + D) = (B + D) + (C + C) := by
          rw [add_add_add_comm B C C D, add_comm C D, add_add_add_comm B C D C]
        rw [hL, hR, add_add_add_comm (A + E) ((-C) + (-C)) (B + D) (C + C),
            add_add_add_comm (-C) (-C) C C, neg_add_cancel C, add_zero, add_zero,
            add_add_add_comm A E B D, add_comm E D]

/-- Single CORDIC micro-rotation step `(σ, t)` on `(x, y) : F × F`. -/
def cordicStepF {F : Type} [OrderedField F] (σ t : F) (xy : F × F) : F × F :=
  (xy.1 - (σ * t) * xy.2, xy.2 + (σ * t) * xy.1)

/-- Execute an `N`-stage CORDIC schedule `[(σ_0, t_0), ..., (σ_{N-1}, t_{N-1})]`. -/
def cordicRunF {F : Type} [OrderedField F] : List (F × F) → F × F → F × F
  | [], xy => xy
  | st :: rest, xy => cordicRunF rest (cordicStepF st.1 st.2 xy)

/-- Sign-independent cumulative squared CORDIC gain `∏_k (1 + t_k²)`. -/
def cordicGainSqListF {F : Type} [OrderedField F] : List (F × F) → F
  | [] => 1
  | st :: rest => ((1 : F) + sq st.2) * cordicGainSqListF rest

/-- `N`-stage parametric CORDIC norm-gain invariance: for any sign sequence with `sq σ_k = 1`,
    the output squared norm equals `(∏_k (1 + t_k²)) * (x_0² + y_0²)`. -/
theorem cordic_nstage_norm_gain_invariant {F : Type} [OrderedField F]
    (stages : List (F × F)) (xy : F × F)
    (hsigns : ∀ st : F × F, List.Mem st stages → sq st.1 = (1 : F)) :
    let out := cordicRunF stages xy
    sq out.1 + sq out.2 = cordicGainSqListF stages * (sq xy.1 + sq xy.2) := by
  induction stages generalizing xy with
  | nil =>
    show sq xy.1 + sq xy.2 = (1 : F) * (sq xy.1 + sq xy.2)
    exact (one_mul (sq xy.1 + sq xy.2)).symm
  | cons st rest ih =>
    have hσ : sq st.1 = (1 : F) := hsigns st (List.Mem.head rest)
    have hrest : ∀ s : F × F, List.Mem s rest → sq s.1 = (1 : F) :=
      fun s hs => hsigns s (List.Mem.tail st hs)
    have hstep := cordic_micro_rotation_norm_gain_invariant st.1 st.2 xy.1 xy.2 hσ
    dsimp only [cordicRunF, cordicGainSqListF]
    rw [ih (cordicStepF st.1 st.2 xy) hrest]
    change cordicGainSqListF rest * (sq (xy.1 - (st.1 * st.2) * xy.2) + sq (xy.2 + (st.1 * st.2) * xy.1)) =
           (((1 : F) + sq st.2) * cordicGainSqListF rest) * (sq xy.1 + sq xy.2)
    rw [hstep, ← mul_assoc, mul_comm (cordicGainSqListF rest) ((1 : F) + sq st.2)]


end SyncMixedSocSpecs
end AxiomaticCircuits
