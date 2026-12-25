import FieldLean.Hardware.Specs.PcbTileIrBase

set_option autoImplicit false

/-!
# Formal Lean 4 Hardware Requirement Specification: 1,000 W (1 kW) Isolated SMPS
`230 V_AC` -> `400 V_DC` 2-Phase 180-Degree Interleaved Totem-Pole PFC ->
`100 kHz` ZVS Resonant LLC `25:6` Planar `PQ3535` Transformer ->
`48 V_DC / 20.833 A` (`125/6 A`) `4x` Parallel `100 V / 2.2 mOhm` Synchronous Rectifier
(`4`-Layer `2 oz` `70 um` Copper PCB with `6400 um` IEC 60664-1 Reinforced Creepage Trench)
-/

namespace AxiomaticCircuits

open M187FormalSpecs

universe u

/-- Power-stage target for the `1,000 W` (`400 V` PFC bus to `48 V` DC) isolated SMPS. -/
def smps_1kw_power_target : PowerTarget where
  vin_ac_rms_v := 230
  vbus_pfc_v := 400
  vout_dc_v := 48
  pout_w := 1000
  iout_max_a := { num := 125, den := 6 }
  pfc_phases := 2
  pfc_interleave_deg := 180
  llc_freq_khz := 100
  xfmr_pri_turns := 25
  xfmr_sec_turns := 6
  xfmr_core := "PQ3535"
  sync_rect_parallel_count := 4
  sync_rect_vds_v := 100
  sync_rect_rdson_uohm := 2200
  hv_creepage_trench_um := 6400
  efficiency_min_pct := 96
  tj_max_c := 125

/-- `4`-layer `2 oz` (`70 um`) heavy-copper PCB foundry & IEC 60664-1 DFM rules (`160 mm x 100 mm`). -/
def smps_1kw_fab_rules : FabRuleSpec where
  board_w_mm := 160
  board_h_mm := 100
  layer_count := 4
  copper_weight_oz := 2
  copper_thickness_um := 70
  min_trace_um := 200
  min_clearance_um := 200
  min_via_drill_um := 300
  min_via_pad_um := 650
  min_annular_ring_um := 150
  hv_creepage_min_um := 6400
  pcb_thickness_um := 1600

/-- Top-level formal hardware requirement specification for the `1 kW` isolated SMPS. -/
def spec_1kw_smps_400v_to_48v : FormalHardwareSpec where
  spec_id := "spec_1kw_smps_400v_to_48v"
  title := "1000W 230VAC/400VDC-to-48VDC Isolated Totem-Pole PFC + 100kHz ZVS LLC Planar SMPS"
  input_port :=
    { port_name := "AC_MAINS_230V_IN"
      num_terminals := 3
      nominal_voltage_mv := 230000
      impedance_ohm := 53
      isolated := true }
  output_port :=
    { port_name := "DC_BUS_48V_20A83_OUT"
      num_terminals := 2
      nominal_voltage_mv := 48000
      impedance_ohm := 2
      isolated := true }
  fab_rules := smps_1kw_fab_rules
  domain := DomainTarget.power smps_1kw_power_target
  bom_budget_cents := 4850

/-- Zero-axiom constructive consistency & DFM soundness certificate for `spec_1kw_smps_400v_to_48v`. -/
theorem spec_1kw_smps_consistency_certificate :
    let p := smps_1kw_power_target
    let f := smps_1kw_fab_rules
    ((p.vbus_pfc_v / 2) * p.xfmr_sec_turns / p.xfmr_pri_turns = 48) ∧
    ((p.vbus_pfc_v / 2) * p.xfmr_sec_turns = p.vout_dc_v * p.xfmr_pri_turns) ∧
    (p.vout_dc_v * p.iout_max_a.num = p.pout_w * p.iout_max_a.den) ∧
    (p.pfc_phases * p.pfc_interleave_deg = 360) ∧
    (p.sync_rect_rdson_uohm / p.sync_rect_parallel_count = 550) ∧
    ((100 - p.efficiency_min_pct) * p.pout_w / 100 = 40) ∧
    (96 ≤ p.efficiency_min_pct ∧ p.efficiency_min_pct ≤ 98) ∧
    (p.vout_dc_v + 30 ≤ p.sync_rect_vds_v) ∧
    (6400 ≤ p.hv_creepage_trench_um ∧ f.hv_creepage_min_um ≤ p.hv_creepage_trench_um) ∧
    (f.min_via_drill_um + 2 * f.min_annular_ring_um ≤ f.min_via_pad_um) ∧
    (f.pcb_thickness_um ≤ 8 * f.min_via_drill_um) :=
  ⟨rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩,
   Nat.le_of_ble_eq_true rfl,
   ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩,
   Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl⟩

/-- `Module_187` compiler-backed foundry signoff theorem for `spec_1kw_smps_400v_to_48v`:
    Applies `m187_spec_ir_drc_gerber_and_via_signoff` (DRC monoidal guard-band, RS-274X grid
    closure, solder-mask web no-sliver, Excellon via DFM),
    `m187_high_voltage_galvanic_isolation_trench_creepage_clearance_theorem` (`6400 um` trench),
    and `m187_one_kilowatt_smps_efficiency_loss_budget_and_pass1_compliance_certificate`
    (`> 96%` Pass-1 efficiency on `1000 W`: `32 W` nominal COTS benchmark loss yields `1000/1032 > 96%`,
     strictly inside the `40 W` maximum loss envelope allowed by `efficiency_min_pct = 96`). -/
theorem spec_1kw_smps_m187_foundry_signoff
    {F : Type u} [OrderedField F]
    {a b c : Nat}
    (T1 : m187a_PcbTile F a b)
    (T2 : m187a_PcbTile F b c)
    (hH : T1.height = T2.height)
    (hL : T1.layerCount = T2.layerCount)
    (hClean1 : m187a_tileInternalDrcClean T1 (fabMinClearance smps_1kw_fab_rules))
    (hClean2 : m187a_tileInternalDrcClean T2 (fabMinClearance smps_1kw_fab_rules))
    (hRight1 : m187a_hasRightGuardBand T1 (fabMinClearance smps_1kw_fab_rules))
    (hLeft2 : m187a_hasLeftGuardBand T2 (fabMinClearance smps_1kw_fab_rules))
    (N : Nat) (q : F) (hq : (0 : F) < q)
    (p : Fin (N + 1) → F)
    (ix iy : Fin (N + 1) → Int)
    (x_pad1_right d_cu e_mask w_web_min : F)
    (he_mask : (0 : F) ≤ e_mask)
    (hd_drill_pos : (0 : F) < (specExcellonViaSpec spec_1kw_smps_400v_to_48v).dDrill)
    (c_creep d_base X_pri_max h_rib x_p y_p x_s y_s : F)
    (hc : (0 : F) < c_creep) (hd : (0 : F) < d_base)
    (hVbus_nn : (0 : F) ≤ m187i_natCast smps_1kw_power_target.vbus_pfc_v)
    (hW_trench :
      m187b_minTrenchRule c_creep (m187i_natCast smps_1kw_power_target.vbus_pfc_v) d_base ≤
      m187i_natCast smps_1kw_power_target.hv_creepage_trench_um)
    (hrib : (0 : F) ≤ h_rib)
    (hpri : x_p ≤ X_pri_max)
    (hsec : X_pri_max + m187i_natCast smps_1kw_power_target.hv_creepage_trench_um ≤ x_s) :
    let dMin : F := fabMinClearance smps_1kw_fab_rules
    let wTrench : F := m187i_natCast smps_1kw_power_target.hv_creepage_trench_um
    let px : Fin (N + 1) → F := fun k => m187i_gerberGridCoord q (ix k)
    let py : Fin (N + 1) → F := fun k => m187i_gerberGridCoord q (iy k)
    m187a_tileInternalDrcClean (m187a_tileCascade T1 T2 hH hL) dMin ∧
    ((finSum N (m187i_gerberContourStep px) = 0 ∧
      finSum N (m187i_gerberContourStep py) = 0) ↔
     (ix (lastFin N) = ix (m187i_zeroFin N) ∧
      iy (lastFin N) = iy (m187i_zeroFin N))) ∧
    (wTrench ≤ x_s - x_p ∧
     sq wTrench ≤ m187b_euclidDistSq2D x_p y_p x_s y_s) ∧
    ((m187d_c24 : F) / m187d_c25 <
     m187d_smpsEfficiency m187d_c1000 (m187d_cots1kWBenchmarkBudget (F := F))) := by
  intro dMin wTrench px py
  have hBase := m187_spec_ir_drc_gerber_and_via_signoff (F := F)
    spec_1kw_smps_400v_to_48v T1 T2 hH hL hClean1 hClean2 hRight1 hLeft2
    N q hq p ix iy x_pad1_right d_cu e_mask w_web_min he_mask hd_drill_pos
  have hCreep := m187_high_voltage_galvanic_isolation_trench_creepage_clearance_theorem (F := F)
    c_creep (m187i_natCast smps_1kw_power_target.vbus_pfc_v) d_base wTrench
    X_pri_max h_rib x_p y_p x_s y_s hc hVbus_nn hd hW_trench hrib hpri hsec
  have hSmps :=
    (m187_one_kilowatt_smps_efficiency_loss_budget_and_pass1_compliance_certificate (F := F)).2.2
  exact ⟨hBase.1, hBase.2.1, ⟨hCreep.1.2.2.1, hCreep.2.1⟩, hSmps.2.2.2.2.2⟩

/-- Net ripple current envelope of a 2-phase `180°`-interleaved boost PFC:
    `ΔI_net(D) = (V_in * T_sw / L) * (1 - 2 * D)`. -/
def pfcInterleavedNetRipple {F : Type u} [OrderedField F] (V_in T_sw L D : F) : F :=
  (V_in * T_sw / L) * (1 - 2 * D)

private theorem smps_lt_of_sub_pos {F : Type u} [OrderedField F] {a b : F}
    (h : (0 : F) < b - a) : a < b := by
  have h' := OrderedField.add_lt_add_left h a
  rw [add_zero, add_comm a (b - a), sub_add_cancel] at h'
  exact h'

private theorem smps_sq_diff_factor {F : Type u} [OrderedField F] (a b : F) :
    sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  calc a * a - b * b
    _ = (a * a + a * b) - (b * a + b * b) := by
        rw [mul_comm b a, add_comm (a * b) (b * b),
            ← sub_add_sub_comm (a * a) (b * b) (a * b) (a * b),
            sub_self, add_zero]
    _ = a * (a + b) - b * (a + b) := by rw [← mul_add, ← mul_add]
    _ = (a - b) * (a + b) := (sub_mul a b (a + b)).symm

private theorem smps_sub_pos_of_lt {F : Type u} [OrderedField F] {a b : F} (h : a < b) :
    (0 : F) < b - a := by
  have h' := OrderedField.add_lt_add_left h (-a)
  rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h'
  exact h'

private theorem smps_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (hc : (0 : F) < c) (hab : a < b) : c * a < c * b := by
  have hp : (0 : F) < c * (b - a) := OrderedField.mul_pos hc (smps_sub_pos_of_lt hab)
  rw [mul_sub] at hp
  exact smps_lt_of_sub_pos hp

/-- **Parametric 2-Phase `180°`-Interleaved Boost PFC Ripple Cancellation Theorem**:
    1. Exact zero net ripple at `D = 1/2` (`V_out = 2 * V_in`): `ΔI_net(1/2) = 0`.
    2. For `0 < D ≤ 1/2`, strict squared-magnitude reduction relative to the un-interleaved
       factor `(1 - D)`: `sq (1 - 2 * D) < sq (1 - D)` and
       `sq (ΔI_net(D)) < sq ((V_in * T_sw / L) * (1 - D))`.
    3. Symmetrically for `1/2 ≤ D < 1`, `sq (2 * D - 1) < sq D`. -/
theorem spec_1kw_smps_interleaved_pfc_ripple_cancellation
    {F : Type u} [OrderedField F]
    (V_in T_sw L D : F)
    (hVin : (0 : F) < V_in)
    (hTsw : (0 : F) < T_sw)
    (hL : (0 : F) < L)
    (hD_pos : (0 : F) < D)
    (hD_lt1 : D < 1) :
    pfcInterleavedNetRipple V_in T_sw L (1 / 2) = 0 ∧
    (2 * D ≤ 1 →
      sq (1 - 2 * D) < sq (1 - D) ∧
      sq (pfcInterleavedNetRipple V_in T_sw L D) < sq ((V_in * T_sw / L) * (1 - D))) ∧
    (1 ≤ 2 * D → sq (2 * D - 1) < sq D) := by
  have h2_pos : (0 : F) < (2 : F) := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have h2_ne : (2 : F) ≠ 0 := ne_of_gt h2_pos
  have hZero : pfcInterleavedNetRipple V_in T_sw L (1 / 2) = 0 := by
    unfold pfcInterleavedNetRipple
    have h2h : (2 : F) * (1 / 2) = 1 := by
      rw [div_eq_mul_inv, one_mul, mul_inv_cancel h2_ne]
    rw [h2h, sub_self, mul_zero]
  have hInvL_pos : (0 : F) < inv L := by
    cases OrderedField.lt_trichotomy 0 (inv L) with
    | inl hp => exact hp
    | inr hor =>
      cases hor with
      | inl hz =>
        have h1 : L * inv L = 1 := mul_inv_cancel (ne_of_gt hL)
        rw [← hz, mul_zero] at h1
        exact False.elim (ne_of_gt OrderedField.zero_lt_one h1.symm)
      | inr hn =>
        have hp : (0 : F) < L * (-inv L) := OrderedField.mul_pos hL (neg_pos_of_neg hn)
        rw [mul_neg, mul_inv_cancel (ne_of_gt hL)] at hp
        have hlt : (1 : F) < 0 := by
          have h := OrderedField.add_lt_add_left hp 1
          rw [add_neg_cancel, add_zero] at h
          exact h
        exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans OrderedField.zero_lt_one hlt))
  have hK_pos : (0 : F) < V_in * T_sw / L := by
    rw [div_eq_mul_inv]
    exact OrderedField.mul_pos (OrderedField.mul_pos hVin hTsw) hInvL_pos
  have hLow : 2 * D ≤ 1 →
      sq (1 - 2 * D) < sq (1 - D) ∧
      sq (pfcInterleavedNetRipple V_in T_sw L D) < sq ((V_in * T_sw / L) * (1 - D)) := by
    intro hD_le
    have hdiff1 : (1 - D) - (1 - 2 * D) = D := by
      rw [sub_eq_add_neg (1 - D) (1 - 2 * D), neg_sub 1 (2 * D),
          sub_eq_add_neg 1 D, sub_eq_add_neg (2 * D) 1, add_comm (2 * D) (-1),
          add_add_add_comm, add_neg_cancel, zero_add]
      calc (-D) + 2 * D
        _ = (-D) + (D + D) := by
            have h2d : (2 : F) * D = D + D := by
              change (1 + 1) * D = D + D; rw [add_mul, one_mul]
            rw [h2d]
        _ = ((-D) + D) + D := (add_assoc (-D) D D).symm
        _ = D := by rw [neg_add_cancel, zero_add]
    have hsum1_pos : (0 : F) < (1 - D) + (1 - 2 * D) := by
      have h1mD_pos : (0 : F) < 1 - D := smps_sub_pos_of_lt hD_lt1
      have h1m2D_nn : (0 : F) ≤ 1 - 2 * D := by
        cases (le_iff_lt_or_eq (2 * D) 1).mp hD_le with
        | inl hlt => exact le_of_lt (smps_sub_pos_of_lt hlt)
        | inr heq => rw [heq, sub_self]; exact le_refl 0
      exact add_pos_of_pos_of_nonneg h1mD_pos h1m2D_nn
    have hSq : sq (1 - 2 * D) < sq (1 - D) := by
      apply smps_lt_of_sub_pos
      rw [smps_sq_diff_factor, hdiff1]
      exact OrderedField.mul_pos hD_pos hsum1_pos
    have hSqScaled :
        sq (pfcInterleavedNetRipple V_in T_sw L D) < sq ((V_in * T_sw / L) * (1 - D)) := by
      unfold pfcInterleavedNetRipple
      have hfac : ∀ y : F, sq ((V_in * T_sw / L) * y) = sq (V_in * T_sw / L) * sq y := fun y => by
        unfold sq; exact mul_mul_mul_comm _ _ _ _
      rw [hfac (1 - 2 * D), hfac (1 - D)]
      exact smps_mul_lt_mul_of_pos_left (sq_pos_of_ne_zero (ne_of_gt hK_pos)) hSq
    exact ⟨hSq, hSqScaled⟩
  have hHigh : 1 ≤ 2 * D → sq (2 * D - 1) < sq D := by
    intro hD_ge
    have hdiff2 : D - (2 * D - 1) = 1 - D := by
      rw [sub_eq_add_neg D (2 * D - 1), neg_sub (2 * D) 1]
      have h2d : (2 : F) * D = D + D := by
        change (1 + 1) * D = D + D; rw [add_mul, one_mul]
      rw [h2d, sub_eq_add_neg 1 (D + D), neg_add, add_comm 1 ((-D) + (-D)),
          ← add_assoc D ((-D) + (-D)) 1, ← add_assoc D (-D) (-D),
          add_neg_cancel, zero_add, add_comm (-D) 1, ← sub_eq_add_neg]
    have hsum2_pos : (0 : F) < D + (2 * D - 1) := by
      have h2Dm1_nn : (0 : F) ≤ 2 * D - 1 := by
        cases (le_iff_lt_or_eq 1 (2 * D)).mp hD_ge with
        | inl hlt => exact le_of_lt (smps_sub_pos_of_lt hlt)
        | inr heq => rw [heq, sub_self]; exact le_refl 0
      exact add_pos_of_pos_of_nonneg hD_pos h2Dm1_nn
    apply smps_lt_of_sub_pos
    rw [smps_sq_diff_factor, hdiff2]
    exact OrderedField.mul_pos (smps_sub_pos_of_lt hD_lt1) hsum2_pos
  exact ⟨hZero, hLow, hHigh⟩

/-- Concrete unconditional `400V -> 48V`, `1kW` SMPS operating-point signoff over `FieldLeanRat`,
    directly bound to `smps_1kw_power_target` (`vbus_pfc_v = 400`, `vout_dc_v = 48`, `pout_w = 1000`,
    `efficiency_min_pct = 96`, `pLoss = 40 W`). Verifies exact turns/duty ratio `48/400 = 3/25`,
    output current `1000/48 = 125/6 A`, `P_in = 1040 W`, and strict `> 96%` efficiency
    (`1000 / 1040 = 25 / 26 > 24 / 25 = 96 / 100`). -/
theorem spec_1kw_smps_concrete_rat_signoff :
    let p := smps_1kw_power_target
    let vIn : FieldLeanRat := FieldLeanRat.mkRat (Int.ofNat p.vbus_pfc_v) 1 (Nat.succ_pos 0)
    let vOut : FieldLeanRat := FieldLeanRat.mkRat (Int.ofNat p.vout_dc_v) 1 (Nat.succ_pos 0)
    let pOut : FieldLeanRat := FieldLeanRat.mkRat (Int.ofNat p.pout_w) 1 (Nat.succ_pos 0)
    let pLoss : FieldLeanRat :=
      FieldLeanRat.mkRat (Int.ofNat ((100 - p.efficiency_min_pct) * p.pout_w / 100)) 1 (Nat.succ_pos 0)
    let effMin : FieldLeanRat := FieldLeanRat.mkRat (Int.ofNat p.efficiency_min_pct) 100 (Nat.succ_pos 99)
    let pIn : FieldLeanRat := pOut + pLoss
    vOut / vIn = FieldLeanRat.mkRat (Int.ofNat p.xfmr_sec_turns) (2 * p.xfmr_pri_turns) (Nat.succ_pos 49) ∧
    pOut / vOut = FieldLeanRat.mkRat (Int.ofNat p.iout_max_a.num) p.iout_max_a.den (Nat.succ_pos 5) ∧
    pIn = FieldLeanRat.mkRat 1040 1 (Nat.succ_pos 0) ∧
    effMin < pOut / pIn := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change Int.lt (24 * 26) (25 * 25)
  exact Int.NonNeg.mk 0

/-- **Loss-Budget Reconciliation (`40 W` spec floor vs `32 W` nominal COTS benchmark)**:
    At `P_out = 1000 W` and `efficiency_min_pct = 96`, the maximum permitted total loss is
    `P_loss_max = 40 W` (`1000 / 1040 = 25/26 > 24/25 = 96%`). The nominal `M187` COTS
    benchmark loss `32 W` (`1000 / 1032 = 125/129 > 96.89%`) sits strictly inside that
    envelope with `8 W` of thermal margin. -/
theorem spec_1kw_smps_loss_budget_reconciliation :
    let p := smps_1kw_power_target
    let pLossMax := (100 - p.efficiency_min_pct) * p.pout_w / 100
    let pLossBench := 32
    pLossMax = 40 ∧
    pLossBench < pLossMax ∧
    pLossMax - pLossBench = 8 ∧
    FieldLeanRat.mkRat (Int.ofNat p.efficiency_min_pct) 100 (Nat.succ_pos 99) <
      FieldLeanRat.mkRat (Int.ofNat p.pout_w) (p.pout_w + pLossMax) (by dsimp only [p, pLossMax]; unfold smps_1kw_power_target; exact Nat.succ_pos 1039) ∧
    FieldLeanRat.mkRat (Int.ofNat p.pout_w) (p.pout_w + pLossMax) (by dsimp only [p, pLossMax]; unfold smps_1kw_power_target; exact Nat.succ_pos 1039) <
      FieldLeanRat.mkRat (Int.ofNat p.pout_w) (p.pout_w + pLossBench) (Nat.succ_pos 1031) := by
  refine ⟨rfl, by decide, rfl, ?_, ?_⟩
  · change Int.lt (24 * 26) (25 * 25); exact Int.NonNeg.mk 0
  · change Int.lt (25 * 129) (26 * 125); exact Int.NonNeg.mk 24

end AxiomaticCircuits

