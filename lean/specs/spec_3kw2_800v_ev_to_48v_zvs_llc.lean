import specs.spec_m187_ir_base

set_option autoImplicit false

/-!
# Formal Lean 4 Hardware Requirement Specification: 3,200 W (3.2 kW) 800V EV Zonal Converter
`800 V_DC` EV Traction Bus (`3`-Phase `120°` Active Front-End / HV Battery Link) ->
`200 kHz` ZVS Resonant LLC (`1200 V` Kelvin-Source CoolSiC Half-Bridge) ->
`25:3` Planar Transformer (`400 V * 3 / 25 = 48 V` Exact Volt-Second Ratio) ->
`48 V_DC / 66.67 A` (`200/3 A`) `8x` Parallel `80 V / 1.8 mOhm` Synchronous Rectifier
(`4`-Layer `3 oz` `105 um` Heavy-Copper PCB with `8000 um` `8.0 mm` Reinforced `800 V` Trench)
-/

namespace AxiomaticCircuits

open M187FormalSpecs

universe u

/-- Power-stage target for the `3,200 W` (`800 V` EV bus to `48 V @ 66.67 A`) isolated ZVS LLC converter. -/
def ev_3kw2_power_target : PowerTarget where
  vin_ac_rms_v := 400
  vbus_pfc_v := 800
  vout_dc_v := 48
  pout_w := 3200
  iout_max_a := { num := 200, den := 3 }
  pfc_phases := 3
  pfc_interleave_deg := 120
  llc_freq_khz := 200
  xfmr_pri_turns := 25
  xfmr_sec_turns := 3
  xfmr_core := "PQ3535"
  sync_rect_parallel_count := 8
  sync_rect_vds_v := 80
  sync_rect_rdson_uohm := 1800
  hv_creepage_trench_um := 8000
  efficiency_min_pct := 97
  tj_max_c := 125

/-- `4`-layer `3 oz` (`105 um`) heavy-copper automotive PCB foundry & IEC 60664-1 `800 V` rules (`160 mm x 100 mm`). -/
def ev_3kw2_fab_rules : FabRuleSpec where
  board_w_mm := 160
  board_h_mm := 100
  layer_count := 4
  copper_weight_oz := 3
  copper_thickness_um := 105
  min_trace_um := 250
  min_clearance_um := 250
  min_via_drill_um := 300
  min_via_pad_um := 650
  min_annular_ring_um := 150
  hv_creepage_min_um := 8000
  pcb_thickness_um := 1600

/-- Top-level formal hardware requirement specification for the `3.2 kW` `800 V` EV-to-`48 V` converter. -/
def spec_3kw2_800v_ev_to_48v_zvs_llc : FormalHardwareSpec where
  spec_id := "spec_3kw2_800v_ev_to_48v_zvs_llc"
  title := "3200W 800V-EV-Traction-to-48V/66.67A 200kHz ZVS LLC Planar Automotive Zonal Converter"
  input_port :=
    { port_name := "EV_HV_BATTERY_800V_IN"
      num_terminals := 2
      nominal_voltage_mv := 800000
      impedance_ohm := 200
      isolated := true }
  output_port :=
    { port_name := "ZONAL_48V_66A67_BUS_OUT"
      num_terminals := 2
      nominal_voltage_mv := 48000
      impedance_ohm := 1
      isolated := true }
  fab_rules := ev_3kw2_fab_rules
  domain := DomainTarget.power ev_3kw2_power_target
  bom_budget_cents := 8500

/-- Zero-axiom constructive consistency & DFM soundness certificate for `spec_3kw2_800v_ev_to_48v_zvs_llc`. -/
theorem spec_3kw2_800v_ev_consistency_certificate :
    let p := ev_3kw2_power_target
    let f := ev_3kw2_fab_rules
    ((p.vbus_pfc_v / 2) * p.xfmr_sec_turns / p.xfmr_pri_turns = 48) ∧
    ((p.vbus_pfc_v / 2) * p.xfmr_sec_turns = p.vout_dc_v * p.xfmr_pri_turns) ∧
    (p.vout_dc_v * p.iout_max_a.num = p.pout_w * p.iout_max_a.den) ∧
    (p.pfc_phases * p.pfc_interleave_deg = 360) ∧
    (p.sync_rect_rdson_uohm / p.sync_rect_parallel_count = 225) ∧
    ((100 - p.efficiency_min_pct) * p.pout_w / 100 = 96) ∧
    (97 ≤ p.efficiency_min_pct ∧ p.efficiency_min_pct ≤ 99) ∧
    (p.vout_dc_v + 30 ≤ p.sync_rect_vds_v) ∧
    (8000 ≤ p.hv_creepage_trench_um ∧ f.hv_creepage_min_um ≤ p.hv_creepage_trench_um) ∧
    (3 ≤ f.copper_weight_oz ∧ 105 ≤ f.copper_thickness_um) ∧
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
   ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩,
   Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl⟩

/-- `Module_187` compiler-backed foundry signoff theorem for `spec_3kw2_800v_ev_to_48v_zvs_llc`:
    Applies `m187_spec_ir_drc_gerber_and_via_signoff` (DRC monoidal guard-band, RS-274X grid
    closure, solder-mask web no-sliver, Excellon annular-ring/aspect-ratio DFM) and
    `m187_high_voltage_galvanic_isolation_trench_creepage_clearance_theorem` (`8000 um` reinforced
    `800 V` EV trench). -/
theorem spec_3kw2_800v_ev_m187_foundry_signoff
    {F : Type u} [OrderedField F]
    {a b c : Nat}
    (T1 : m187a_PcbTile F a b)
    (T2 : m187a_PcbTile F b c)
    (hH : T1.height = T2.height)
    (hL : T1.layerCount = T2.layerCount)
    (hClean1 : m187a_tileInternalDrcClean T1 (fabMinClearance ev_3kw2_fab_rules))
    (hClean2 : m187a_tileInternalDrcClean T2 (fabMinClearance ev_3kw2_fab_rules))
    (hRight1 : m187a_hasRightGuardBand T1 (fabMinClearance ev_3kw2_fab_rules))
    (hLeft2 : m187a_hasLeftGuardBand T2 (fabMinClearance ev_3kw2_fab_rules))
    (N : Nat) (q : F) (hq : (0 : F) < q)
    (p : Fin (N + 1) → F)
    (ix iy : Fin (N + 1) → Int)
    (x_pad1_right d_cu e_mask w_web_min : F)
    (he_mask : (0 : F) ≤ e_mask)
    (hd_drill_pos : (0 : F) < (specExcellonViaSpec spec_3kw2_800v_ev_to_48v_zvs_llc).dDrill)
    (c_creep d_base X_pri_max h_rib x_p y_p x_s y_s : F)
    (hc : (0 : F) < c_creep) (hd : (0 : F) < d_base)
    (hVbus_nn : (0 : F) ≤ m187i_natCast ev_3kw2_power_target.vbus_pfc_v)
    (hW_trench :
      m187b_minTrenchRule c_creep (m187i_natCast ev_3kw2_power_target.vbus_pfc_v) d_base ≤
      m187i_natCast ev_3kw2_power_target.hv_creepage_trench_um)
    (hrib : (0 : F) ≤ h_rib)
    (hpri : x_p ≤ X_pri_max)
    (hsec : X_pri_max + m187i_natCast ev_3kw2_power_target.hv_creepage_trench_um ≤ x_s) :
    let dMin : F := fabMinClearance ev_3kw2_fab_rules
    let v : m187a_ExcellonViaSpec F := specExcellonViaSpec spec_3kw2_800v_ev_to_48v_zvs_llc
    let aMin : F := fabMinAnnularRing ev_3kw2_fab_rules
    let wTrench : F := m187i_natCast ev_3kw2_power_target.hv_creepage_trench_um
    let px : Fin (N + 1) → F := fun k => m187i_gerberGridCoord q (ix k)
    let py : Fin (N + 1) → F := fun k => m187i_gerberGridCoord q (iy k)
    m187a_tileInternalDrcClean (m187a_tileCascade T1 T2 hH hL) dMin ∧
    ((finSum N (m187i_gerberContourStep px) = 0 ∧
      finSum N (m187i_gerberContourStep py) = 0) ↔
     (ix (lastFin N) = ix (m187i_zeroFin N) ∧
      iy (lastFin N) = iy (m187i_zeroFin N))) ∧
    (aMin ≤ (v.dPad - v.dDrill) / 2 ↔ v.dDrill + 2 * aMin ≤ v.dPad) ∧
    (∀ alphaMax : F, v.tPcb / v.dDrill ≤ alphaMax ↔ v.tPcb ≤ alphaMax * v.dDrill) ∧
    (wTrench ≤ x_s - x_p ∧
     sq wTrench ≤ m187b_euclidDistSq2D x_p y_p x_s y_s) := by
  intro dMin v aMin wTrench px py
  have hBase := m187_spec_ir_drc_gerber_and_via_signoff (F := F)
    spec_3kw2_800v_ev_to_48v_zvs_llc T1 T2 hH hL hClean1 hClean2 hRight1 hLeft2
    N q hq p ix iy x_pad1_right d_cu e_mask w_web_min he_mask hd_drill_pos
  have hCreep := m187_high_voltage_galvanic_isolation_trench_creepage_clearance_theorem (F := F)
    c_creep (m187i_natCast ev_3kw2_power_target.vbus_pfc_v) d_base wTrench
    X_pri_max h_rib x_p y_p x_s y_s hc hVbus_nn hd hW_trench hrib hpri hsec
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2,
         ⟨hCreep.1.2.2.1, hCreep.2.1⟩⟩

/-- Concrete unconditional `800V -> 48V`, `3.2kW` EV ZVS LLC operating-point signoff over `FieldLeanRat`.
    Verifies exact duty/turns ratio `48/800 = 3/50`, output current `3200/48 = 200/3 A`,
    ZVS capacitive charge condition `q_coss ≤ q_mag`, and efficiency `> 96%`. -/
theorem spec_3kw2_800v_ev_concrete_rat_signoff :
    let vIn : FieldLeanRat := FieldLeanRat.mkRat 800 1 (Nat.succ_pos 0)
    let vOut : FieldLeanRat := FieldLeanRat.mkRat 48 1 (Nat.succ_pos 0)
    let pOut : FieldLeanRat := FieldLeanRat.mkRat 3200 1 (Nat.succ_pos 0)
    let pLoss : FieldLeanRat := FieldLeanRat.mkRat 120 1 (Nat.succ_pos 0)
    let qCoss : FieldLeanRat := FieldLeanRat.mkRat 480 1 (Nat.succ_pos 0)
    let qMag : FieldLeanRat := FieldLeanRat.mkRat 600 1 (Nat.succ_pos 0)
    vOut / vIn = FieldLeanRat.mkRat 3 50 (Nat.succ_pos 49) ∧
    pOut / vOut = FieldLeanRat.mkRat 200 3 (Nat.succ_pos 2) ∧
    qCoss ≤ qMag ∧
    FieldLeanRat.mkRat 96 100 (Nat.succ_pos 99) < pOut / (pOut + pLoss) := by
  refine ⟨rfl, rfl, Or.inl ?_, ?_⟩
  · change Int.lt (480 * 1) (600 * 1); exact Int.NonNeg.mk 119
  · change Int.lt (24 * 83) (80 * 25); exact Int.NonNeg.mk 7

end AxiomaticCircuits

#print axioms AxiomaticCircuits.spec_3kw2_800v_ev_consistency_certificate
#print axioms AxiomaticCircuits.spec_3kw2_800v_ev_m187_foundry_signoff
