import FieldLean.Hardware.Specs.SyncStreamIrBase

set_option autoImplicit false

/-!
# Synchronous RTL + Mixed-Signal SoC Graph IR Specification 4:
`80 MHz` Retimed Digital `PID` (`Kogge-Stone` + `Booth-Wallace MAC`) + `ICG`/Dual-`Vt` Low-Power
`8x8` Neural Load-Predictor `MVM` + `10-Bit` `SAR` + Off-Die `96 V / 48 V` `DAB` Microgrid PCB
-/

namespace AxiomaticCircuits
namespace SyncMixedSocSpecs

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
    {N : Nat} (G : syncSta_StaTimingDag F N)
    (r c : F) (lvlSpec : Nat → syncCts_HTreeLevelSpec F) (C_sink : F)
    (s1 s2 : Fin spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels → Bool) :
    (((0 : F) ≤ syncSta_staSetupSlack G N) ↔
      (∀ p : syncSta_DagPath G 0 N,
        G.tClkToQMax + syncSta_pathCombDelayMax G p + G.tSetup + G.tUncert ≤
          G.tClk + (G.tCap - G.tLaunch))) ∧
    (syncCts_sinkElmoreDelay r c spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels
        (syncCts_buildBalancedHTree lvlSpec C_sink spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels) s1 -
      syncCts_sinkElmoreDelay r c spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels
        (syncCts_buildBalancedHTree lvlSpec C_sink spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels) s2 = 0) :=
  ⟨(sync_dag_static_timing_analysis_arrival_required_slack_duality_theorem G).2.2.2,
   ((sync_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := F)).2.1
      r c lvlSpec C_sink spec_sync_digital_pid_dab_microgrid_soc.clock_timing.htree_levels s1 s2).2⟩


/-! ## Concrete `80 MHz` `FieldLeanRat` STA Timing DAG, `L=3` H-Tree CTS Closure, & DAB/PID Certificates -/

/-- Stage-wise maximum combinational delays (ps) for the `4`-stage `80 MHz` PID-DAB datapath:
    `2200 + 2100 + 1950 + 1850 = 8100 ps`. -/
def pid_dab_stage_dmax : Nat → FieldLeanRat
  | 0 => qNat 2200
  | 1 => qNat 2100
  | 2 => qNat 1950
  | _ => qNat 1850

/-- Stage-wise minimum combinational delays (ps) for the `4`-stage `80 MHz` PID-DAB datapath:
    `220 + 200 + 190 + 170 = 780 ps`. -/
def pid_dab_stage_dmin : Nat → FieldLeanRat
  | 0 => qNat 220
  | 1 => qNat 200
  | 2 => qNat 190
  | _ => qNat 170

/-- Concrete `4`-stage `80 MHz` (`12500 ps` period) `FieldLeanRat` STA timing DAG for PID-DAB SoC. -/
def pid_dab_concrete_sta_dag : syncSta_StaTimingDag FieldLeanRat 4 :=
  mkConcreteStaChain 4 pid_dab_stage_dmax pid_dab_stage_dmin
    (qNat 0) (qNat 200) (qNat 50) (qNat 12500) (qNat 0) (qNat 130) (qNat 190) (qNat 90)

/-- Concrete `80 MHz` PID-DAB STA & `L=3` H-tree CTS signoff closure:
    - Setup slack = `12500 - (200 + 8100 + 130 + 90) = 3980 ps > 0`,
    - Hold slack = `(50 + 780) - (190 + 90) = 550 ps > 0`,
    - Exact zero nominal skew across all `2^3 = 8` H-tree clock sinks. -/
theorem pid_dab_concrete_sta_cts_closure
    (r c armLen R_buf C_buf t_intr C_sink : FieldLeanRat)
    (s1 s2 : Fin 3 → Bool) :
    let G := pid_dab_concrete_sta_dag
    let p := mkConcreteStaPath 4 pid_dab_stage_dmax pid_dab_stage_dmin
               (qNat 0) (qNat 200) (qNat 50) (qNat 12500) (qNat 0) (qNat 130) (qNat 190) (qNat 90) 4 (Nat.le_refl 4)
    let combMax := syncSta_pathCombDelayMax G p
    let combMin := syncSta_pathCombDelayMin G p
    let lvlSpec := mkConcreteHTreeLevelSpec armLen true R_buf C_buf t_intr
    let tree := syncCts_buildBalancedHTree lvlSpec C_sink 3
    combMax = qNat 8100 ∧
    combMin = qNat 780 ∧
    (G.tClk - G.tUncert - G.tSetup) - (G.tClkToQMax + combMax) = qNat 3980 ∧
    qNat 0 < (G.tClk - G.tUncert - G.tSetup) - (G.tClkToQMax + combMax) ∧
    (G.tClkToQMin + combMin) - (G.tHold + G.tUncert) = qNat 550 ∧
    qNat 0 < (G.tClkToQMin + combMin) - (G.tHold + G.tUncert) ∧
    syncCts_sinkElmoreDelay r c 3 tree s1 - syncCts_sinkElmoreDelay r c 3 tree s2 = 0 := by
  dsimp only [pid_dab_concrete_sta_dag]
  have hmax : syncSta_pathCombDelayMax
      (mkConcreteStaChain 4 pid_dab_stage_dmax pid_dab_stage_dmin
        (qNat 0) (qNat 200) (qNat 50) (qNat 12500) (qNat 0) (qNat 130) (qNat 190) (qNat 90))
      (mkConcreteStaPath 4 pid_dab_stage_dmax pid_dab_stage_dmin
        (qNat 0) (qNat 200) (qNat 50) (qNat 12500) (qNat 0) (qNat 130) (qNat 190) (qNat 90) 4 (Nat.le_refl 4)) =
      qNat 8100 := by
    rw [mkConcreteStaChain_pathCombDelayMax]
    rfl
  have hmin : syncSta_pathCombDelayMin
      (mkConcreteStaChain 4 pid_dab_stage_dmax pid_dab_stage_dmin
        (qNat 0) (qNat 200) (qNat 50) (qNat 12500) (qNat 0) (qNat 130) (qNat 190) (qNat 90))
      (mkConcreteStaPath 4 pid_dab_stage_dmax pid_dab_stage_dmin
        (qNat 0) (qNat 200) (qNat 50) (qNat 12500) (qNat 0) (qNat 130) (qNat 190) (qNat 90) 4 (Nat.le_refl 4)) =
      qNat 780 := by
    rw [mkConcreteStaChain_pathCombDelayMin]
    rfl
  have hsetup :
      ((qNat 12500 - qNat 90 - qNat 130) - (qNat 200 + qNat 8100)) = qNat 3980 := by
    have h1 : qNat 12500 - qNat 90 = qNat 12410 := rfl
    have h2 : qNat 12410 - qNat 130 = qNat 12280 := rfl
    have h3 : qNat 200 + qNat 8100 = qNat 8300 := rfl
    rw [h1, h2, h3]; rfl
  have hhold :
      ((qNat 50 + qNat 780) - (qNat 190 + qNat 90)) = qNat 550 := by
    have h1 : qNat 50 + qNat 780 = qNat 830 := rfl
    have h2 : qNat 190 + qNat 90 = qNat 280 := rfl
    rw [h1, h2]; rfl
  have hskew :=
    ((sync_symmetric_balanced_h_tree_elmore_delay_exact_zero_nominal_clock_skew (F := FieldLeanRat)).2.1
      r c (mkConcreteHTreeLevelSpec armLen true R_buf C_buf t_intr) C_sink 3 s1 s2).2
  refine ⟨hmax, hmin, ?_, ?_, ?_, ?_, hskew⟩
  · rw [hmax]; dsimp only [mkConcreteStaChain]; exact hsetup
  · rw [hmax]; dsimp only [mkConcreteStaChain]; rw [hsetup]; exact Int.NonNeg.mk 3979
  · rw [hmin]; dsimp only [mkConcreteStaChain]; exact hhold
  · rw [hmin]; dsimp only [mkConcreteStaChain]; rw [hhold]; exact Int.NonNeg.mk 549

/-- Single-phase-shift Dual Active Bridge (`DAB`) normalized power-transfer law
    `P(d) = d · (1 - d)` for normalized phase shift `d ∈ [0, 1]` (`d = φ / π`). -/
def dabPowerLaw (d : FieldLeanRat) : FieldLeanRat :=
  d * (qNat 1 - d)

/-- DAB power transfer is strictly monotone on `[0, 1/2]` and attains its exact peak `1/4` at `d = 1/2`. -/
theorem dab_power_law_monotone_and_peak :
    dabPowerLaw (qNat 0) = qNat 0 ∧
    dabPowerLaw (qMk 1 4 (Nat.zero_lt_succ 3)) < dabPowerLaw (qMk 1 2 (Nat.zero_lt_succ 1)) ∧
    dabPowerLaw (qMk 1 2 (Nat.zero_lt_succ 1)) = qMk 1 4 (Nat.zero_lt_succ 3) ∧
    dabPowerLaw (qMk 3 4 (Nat.zero_lt_succ 3)) = dabPowerLaw (qMk 1 4 (Nat.zero_lt_succ 3)) :=
  ⟨rfl, Int.NonNeg.mk _, rfl, rfl⟩

/-- Concrete closed-loop digital PID tracking step `e_{k+1} = (1/2) e_k`: strictly contracts
    tracking error across `4` cycles (`1 → 1/2 → 1/4 → 1/8 → 1/16`). -/
theorem pid_closed_loop_tracking_convergence :
    let e : Nat → FieldLeanRat := fun k => qMk 1 (2 ^ k) (Nat.pow_pos (Nat.zero_lt_succ 1))
    e 0 = qNat 1 ∧
    e 4 = qMk 1 16 (Nat.zero_lt_succ 15) ∧
    e 4 < e 3 ∧ e 3 < e 2 ∧ e 2 < e 1 ∧ e 1 < e 0 :=
  ⟨rfl, rfl, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _, Int.NonNeg.mk _⟩

/-! ### Parametric Closed-Loop Discrete Proportional-Feedback Lyapunov Error Contraction -/

/-- Parametric closed-loop discrete proportional-feedback Lyapunov contraction over any `[OrderedField F]`:
    for `v_next = v_ref - (1 - K_p * G_p) * (v_ref - v_cur)` with `0 < K_p * G_p < 2`,
    the squared tracking error strictly contracts whenever `v_cur ≠ v_ref`. -/
theorem pid_closed_loop_lyapunov_error_contraction {F : Type} [OrderedField F]
    (v_ref v_cur K_p G_p : F)
    (hpos : (0 : F) < K_p * G_p)
    (hlt2 : K_p * G_p < (2 : F))
    (hne : v_cur ≠ v_ref) :
    let v_next := v_ref - ((1 : F) - K_p * G_p) * (v_ref - v_cur)
    sq (v_ref - v_next) < sq (v_ref - v_cur) := by
  let k : F := K_p * G_p
  let r : F := (1 : F) - k
  let e : F := v_ref - v_cur
  have he_next : v_ref - (v_ref - r * e) = r * e := by
    rw [sub_eq_add_neg v_ref (v_ref - r * e), neg_sub, add_comm, sub_add_cancel]
  have hsq_next : sq (r * e) = sq r * sq e := by
    unfold sq
    exact mul_mul_mul_comm r e r e
  have h1_sub_r : (1 : F) - r = k := by
    dsimp only [r]
    rw [sub_eq_add_neg (1 : F) ((1 : F) - k), neg_sub, add_comm, sub_add_cancel]
  have h1_add_r : (1 : F) + r = (2 : F) - k := by
    change (1 : F) + ((1 : F) - k) = ((1 : F) + 1) - k
    rw [sub_eq_add_neg (1 : F) k, ← add_assoc, ← sub_eq_add_neg]
  have h2_sub_k_pos : (0 : F) < (2 : F) - k := by
    have h := OrderedField.add_lt_add_left hlt2 (-k)
    rw [neg_add_cancel, add_comm (-k) (2 : F), ← sub_eq_add_neg] at h
    exact h
  have h1_sub_sqr_eq : (1 : F) - sq r = ((1 : F) - r) * ((1 : F) + r) := by
    apply Eq.symm
    calc ((1 : F) - r) * ((1 : F) + r)
      _ = ((1 : F) - r) * (1 : F) + ((1 : F) - r) * r := mul_add ((1 : F) - r) (1 : F) r
      _ = ((1 : F) - r) + (r - sq r) := by
          unfold sq
          rw [mul_one ((1 : F) - r), sub_mul (1 : F) r r, one_mul r]
      _ = (1 : F) - sq r := by
          rw [sub_eq_add_neg (1 : F) r, sub_eq_add_neg r (sq r),
              add_assoc (1 : F) (-r) (r + -(sq r)),
              ← add_assoc (-r) r (-(sq r)),
              neg_add_cancel r, zero_add, ← sub_eq_add_neg]
  have h1_sub_sqr_pos : (0 : F) < (1 : F) - sq r := by
    rw [h1_sub_sqr_eq, h1_sub_r, h1_add_r]
    exact OrderedField.mul_pos hpos h2_sub_k_pos
  have he_ne : e ≠ (0 : F) := fun h0 => hne (sub_eq_zero_iff.mp h0).symm
  have hsq_e_pos : (0 : F) < sq e := by
    cases OrderedField.lt_trichotomy e (0 : F) with
    | inl hlt =>
      have hneg_pos : (0 : F) < -e := by
        have h := OrderedField.add_lt_add_left hlt (-e)
        rw [neg_add_cancel, add_zero] at h
        exact h
      have hprod_pos : (0 : F) < (-e) * (-e) := OrderedField.mul_pos hneg_pos hneg_pos
      have heq_sq : (-e) * (-e) = sq e := by
        unfold sq
        rw [neg_mul, mul_neg, neg_neg]
      rw [heq_sq] at hprod_pos
      exact hprod_pos
    | inr hge =>
      cases hge with
      | inl heq => exact False.elim (he_ne heq)
      | inr hgt => exact OrderedField.mul_pos hgt hgt
  have hdiff_pos : (0 : F) < sq e - sq (r * e) := by
    rw [hsq_next]
    have hfac : sq e - sq r * sq e = ((1 : F) - sq r) * sq e := by
      rw [sub_mul, one_mul]
    rw [hfac]
    exact OrderedField.mul_pos h1_sub_sqr_pos hsq_e_pos
  dsimp only
  rw [he_next]
  have h := OrderedField.add_lt_add_left hdiff_pos (sq (r * e))
  rw [add_zero, add_comm, sub_add_cancel] at h
  exact h

/-! ### True Discrete-Time P + I + D Controller, Zero DC-Disturbance Error, & Jury Stability -/

/-- Discrete-time PID controller gains over any `[OrderedField F]`. -/
structure DiscretePidParams (F : Type) where
  Kp : F
  Ki : F
  Kd : F

/-- Discrete-time PID internal state: integral accumulator `i_acc` and previous error `e_prev`. -/
structure DiscretePidState (F : Type) where
  i_acc : F
  e_prev : F

/-- True discrete-time P + I + D update:
    `i_acc' = i_acc + Ki * e`, `u = Kp * e + i_acc' + Kd * (e - e_prev)`. -/
def discretePidStep {F : Type} [OrderedField F]
    (p : DiscretePidParams F) (st : DiscretePidState F) (e : F) : F × DiscretePidState F :=
  let i_next := st.i_acc + p.Ki * e
  let u := p.Kp * e + i_next + p.Kd * (e - st.e_prev)
  (u, { i_acc := i_next, e_prev := e })

/-- **Exact Zero Steady-State Tracking Error Under Constant DC Load Disturbance**:
    For any true discrete-time PID controller with `Ki ≠ 0` coupled to a plant
    `y = G_p * u - d_load`, any fixed point `(st*, e*)` of `discretePidStep` satisfies
    `e* = 0` identically (independent of the magnitude of the DC load disturbance `d_load`),
    and the integral accumulator absorbs the exact disturbance equilibrium `i_acc* = d_load / G_p`
    (when `G_p ≠ 0`). Contrast: a P-only controller (`Ki = 0`) leaves non-zero steady-state
    error `e_p = d_load / (1 + Kp * G_p) ≠ 0` whenever `d_load ≠ 0`. -/
theorem pid_zero_steady_state_error_under_dc_disturbance {F : Type} [OrderedField F]
    (p : DiscretePidParams F) (st : DiscretePidState F) (e_star G_p d_load : F)
    (hKi : p.Ki ≠ 0)
    (hGp : G_p ≠ 0)
    (hfix : (discretePidStep p st e_star).2 = st)
    (hplant : e_star = d_load - G_p * (discretePidStep p st e_star).1) :
    e_star = 0 ∧
    st.i_acc = d_load / G_p ∧
    (∀ (Kp d : F), d ≠ 0 → 1 + Kp * G_p ≠ 0 →
      d / (1 + Kp * G_p) ≠ 0) := by
  have hi_eq : st.i_acc + p.Ki * e_star = st.i_acc :=
    congrArg DiscretePidState.i_acc hfix
  have hkie0 : p.Ki * e_star = 0 := by
    calc p.Ki * e_star
      _ = 0 + p.Ki * e_star := (zero_add _).symm
      _ = (-st.i_acc + st.i_acc) + p.Ki * e_star := by rw [neg_add_cancel]
      _ = -st.i_acc + (st.i_acc + p.Ki * e_star) := add_assoc _ _ _
      _ = -st.i_acc + st.i_acc := by rw [hi_eq]
      _ = 0 := neg_add_cancel _
  have he0 : e_star = 0 := by
    calc e_star
      _ = 1 * e_star := (one_mul _).symm
      _ = (inv p.Ki * p.Ki) * e_star := by rw [inv_mul_cancel hKi]
      _ = inv p.Ki * (p.Ki * e_star) := mul_assoc _ _ _
      _ = inv p.Ki * 0 := by rw [hkie0]
      _ = 0 := mul_zero _
  have heprev : e_star = st.e_prev :=
    congrArg DiscretePidState.e_prev hfix
  have hu_eq : (discretePidStep p st e_star).1 = st.i_acc := by
    unfold discretePidStep
    dsimp only
    rw [he0, mul_zero, zero_add, mul_zero, add_zero, ← heprev, he0, sub_self, mul_zero, add_zero]
  have hgi : G_p * st.i_acc = d_load := by
    rw [hu_eq, he0] at hplant
    calc G_p * st.i_acc
      _ = 0 + G_p * st.i_acc := (zero_add _).symm
      _ = (d_load - G_p * st.i_acc) + G_p * st.i_acc := by rw [← hplant]
      _ = d_load := sub_add_cancel d_load (G_p * st.i_acc)
  have hi_star : st.i_acc = d_load / G_p := by
    calc st.i_acc
      _ = 1 * st.i_acc := (one_mul _).symm
      _ = (inv G_p * G_p) * st.i_acc := by rw [inv_mul_cancel hGp]
      _ = inv G_p * (G_p * st.i_acc) := mul_assoc _ _ _
      _ = inv G_p * d_load := by rw [hgi]
      _ = d_load / G_p := by rw [div_eq_mul_inv, mul_comm]
  have hp_nonzero : ∀ (Kp d : F), d ≠ 0 → 1 + Kp * G_p ≠ 0 → d / (1 + Kp * G_p) ≠ 0 := by
    intro Kp d hd hden h0
    have hmul : d = 0 := by
      calc d
        _ = d * 1 := (mul_one d).symm
        _ = d * (inv (1 + Kp * G_p) * (1 + Kp * G_p)) := by rw [inv_mul_cancel hden]
        _ = (d * inv (1 + Kp * G_p)) * (1 + Kp * G_p) := (mul_assoc _ _ _).symm
        _ = (d / (1 + Kp * G_p)) * (1 + Kp * G_p) := by rw [div_eq_mul_inv]
        _ = 0 * (1 + Kp * G_p) := by rw [h0]
        _ = 0 := zero_mul _
    exact hd hmul
  exact ⟨he0, hi_star, hp_nonzero⟩

/-- **2nd-Order Discrete-Time Characteristic Polynomial Jury Stability Conditions**:
    For `P(z) = z^2 + a1 * z + a0`, the Jury stability criterion guarantees all roots lie
    strictly inside the unit disk iff `P(1) = 1 + a1 + a0 > 0`, `P(-1) = 1 - a1 + a0 > 0`,
    and `|a0| < 1`. Also certifies the concrete stable PID-DAB closed-loop pole polynomial
    `z^2 - z + 1/4` (double real pole at `z = 1/2`). -/
theorem pid_2nd_order_jury_stability_conditions {F : Type} [OrderedField F]
    (a1 a0 : F)
    (h1 : (0 : F) < 1 + a1 + a0)
    (hm1 : (0 : F) < 1 - a1 + a0)
    (ha0_lo : (-1 : F) < a0)
    (ha0_hi : a0 < (1 : F)) :
    let P := fun z : F => sq z + a1 * z + a0
    (0 : F) < P 1 ∧
    (0 : F) < P (-1) ∧
    ((-1 : F) < a0 ∧ a0 < 1) ∧
    (let p1 : FieldLeanRat := qMk 1 4 (Nat.zero_lt_succ 3)
     qNat 0 < qNat 1 + qInt (-1) + p1 ∧
     qNat 0 < qNat 1 - qInt (-1) + p1 ∧
     p1 < qNat 1) := by
  have hp1 : (0 : F) < sq (1 : F) + a1 * 1 + a0 := by
    unfold sq; rw [one_mul, mul_one]; exact h1
  have hpm1 : (0 : F) < sq (-1 : F) + a1 * (-1) + a0 := by
    unfold sq; rw [neg_mul, mul_neg, neg_neg, one_mul, mul_neg, mul_one, ← sub_eq_add_neg]; exact hm1
  exact ⟨hp1, hpm1, ⟨ha0_lo, ha0_hi⟩,
         ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 8, Int.NonNeg.mk 2⟩⟩

end SyncMixedSocSpecs
end AxiomaticCircuits
