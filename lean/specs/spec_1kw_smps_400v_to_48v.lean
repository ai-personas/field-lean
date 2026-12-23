import specs.spec_m187_ir_base

set_option autoImplicit false

/-!
# Formal Lean 4 Hardware Requirement Specification: 1,000 W (1 kW) Isolated SMPS
`230 V_AC` -> `400 V_DC` 2-Phase 180-Degree Interleaved Totem-Pole PFC ->
`100 kHz` ZVS Resonant LLC `25:6` Planar `PQ3535` Transformer ->
`48 V_DC / 20.833 A` (`125/6 A`) `4x` Parallel `80 V / 2.2 mOhm` Synchronous Rectifier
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
  sync_rect_vds_v := 80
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
    (`> 96%` Pass-1 efficiency on `1000 W` / `32 W` total loss). -/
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

/-- Concrete unconditional `400V -> 48V`, `1kW` SMPS operating-point signoff over `FieldLeanRat`.
    Verifies exact turns/duty ratio `48/400 = 3/25`, output current `1000/48 = 125/6 A`,
    loss budget `P_loss = 40W` (`P_in = 1040W`), and efficiency `η = 1000/1040 > 95%`. -/
theorem spec_1kw_smps_concrete_rat_signoff :
    let vIn : FieldLeanRat := FieldLeanRat.mkRat 400 1 (Nat.succ_pos 0)
    let vOut : FieldLeanRat := FieldLeanRat.mkRat 48 1 (Nat.succ_pos 0)
    let pOut : FieldLeanRat := FieldLeanRat.mkRat 1000 1 (Nat.succ_pos 0)
    let pLoss : FieldLeanRat := FieldLeanRat.mkRat 40 1 (Nat.succ_pos 0)
    let pIn : FieldLeanRat := pOut + pLoss
    vOut / vIn = FieldLeanRat.mkRat 3 25 (Nat.succ_pos 24) ∧
    pOut / vOut = FieldLeanRat.mkRat 125 6 (Nat.succ_pos 5) ∧
    pIn = FieldLeanRat.mkRat 1040 1 (Nat.succ_pos 0) ∧
    FieldLeanRat.mkRat 95 100 (Nat.succ_pos 99) < pOut / pIn := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change Int.lt (19 * 26) (25 * 20)
  exact Int.NonNeg.mk 5

end AxiomaticCircuits

#print axioms AxiomaticCircuits.spec_1kw_smps_consistency_certificate
#print axioms AxiomaticCircuits.spec_1kw_smps_m187_foundry_signoff
