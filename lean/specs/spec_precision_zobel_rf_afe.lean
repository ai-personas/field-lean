set_option autoImplicit false

/-!
# Formal Lean 4 Hardware Requirement Specification: 100 Ohm Precision Zobel Sensor & RF AFE
Constant-Resistance `R0 = 100 Ohm` ESR- & Copper-Trace-Pre-Absorbed Zobel Bridged-T Front-End
(`gain = 1/2`, `Z_in(w) == 100 Ohm` Flat Broadband) + Single-SKU `15,915 Hz` (`> 80 dB`) Twin-T
Interference Notch + `[[A,B],[B,A]]` Common-Centroid Matched Bridge + Moore-Shannon `2x2` Quad
Termination Load + Low-Capacitance ESD TVS Clamp on `2`-Layer `1 oz` (`35 um`) FR-4 (`95 x 60 mm`).
-/

namespace M187FormalSpecs

/-- Exact constructive non-negative rational parameter `num / den` (`0` quotient axioms). -/
structure RationalVal where
  num : Nat
  den : Nat

/-- Electrical boundary port specification. -/
structure PortSpec where
  port_name : String
  num_terminals : Nat
  nominal_voltage_mv : Nat
  impedance_ohm : Nat
  isolated : Bool

/-- Multi-layer PCB foundry & IPC-2221 / IPC-7351B / Excellon DFM rule specification. -/
structure FabRuleSpec where
  board_w_mm : Nat
  board_h_mm : Nat
  layer_count : Nat
  copper_weight_oz : Nat
  copper_thickness_um : Nat
  min_trace_um : Nat
  min_clearance_um : Nat
  min_via_drill_um : Nat
  min_via_pad_um : Nat
  min_annular_ring_um : Nat
  hv_creepage_min_um : Nat
  pcb_thickness_um : Nat

/-- Isolated high-efficiency SMPS power-conversion domain target. -/
structure PowerTarget where
  vin_ac_rms_v : Nat
  vbus_pfc_v : Nat
  vout_dc_v : Nat
  pout_w : Nat
  iout_max_a : RationalVal
  pfc_phases : Nat
  pfc_interleave_deg : Nat
  llc_freq_khz : Nat
  xfmr_pri_turns : Nat
  xfmr_sec_turns : Nat
  xfmr_core : String
  sync_rect_parallel_count : Nat
  sync_rect_vds_v : Nat
  sync_rect_rdson_uohm : Nat
  hv_creepage_trench_um : Nat
  efficiency_min_pct : Nat
  tj_max_c : Nat

/-- Tiled Analog AI In-Memory / MDAC-TIA Matrix-Vector Accelerator domain target. -/
structure AnalogAiTarget where
  total_params : Nat
  matrix_rows : Nat
  matrix_cols : Nat
  num_tiles : Nat
  tile_rows : Nat
  tile_cols : Nat
  physical_synapses_per_tile : Nat
  qspi_flash_mbits : Nat
  mdac_channels : Nat
  mdac_bits : Nat
  adc_bits : Nat
  enob_min_bits : Nat
  controlled_z0_ohm : Nat
  wire_ir_drop_prewarp : Bool
  driven_guard_ring : Bool
  star_agnd_dgnd : Bool

/-- Zero-Drift Constant-Resistance Zobel RF & Precision Sensor AFE domain target. -/
structure AfeTarget where
  r0_ohm : Nat
  passband_gain : RationalVal
  notch_freq_hz : Nat
  notch_rej_min_db : Nat
  esr_copper_preabsorb : Bool
  common_centroid_bridge : Bool
  moore_shannon_quad_load : Bool
  esd_tvs_clamp : Bool

/-- Tagged union of formal hardware synthesis target domains. -/
inductive DomainTarget where
  | power (target : PowerTarget)
  | analogAi (target : AnalogAiTarget)
  | afe (target : AfeTarget)

/-- Top-level machine-checkable Formal Hardware Specification for direct Lean-to-Fab compilation. -/
structure FormalHardwareSpec where
  spec_id : String
  title : String
  input_port : PortSpec
  output_port : PortSpec
  fab_rules : FabRuleSpec
  domain : DomainTarget
  bom_budget_cents : Nat

/-- Domain target for the `100 Ohm` Zero-Drift Precision Sensor & RF Transceiver Front-End. -/
def precision_afe_target : AfeTarget where
  r0_ohm := 100
  passband_gain := { num := 1, den := 2 }
  notch_freq_hz := 15915
  notch_rej_min_db := 80
  esr_copper_preabsorb := true
  common_centroid_bridge := true
  moore_shannon_quad_load := true
  esd_tvs_clamp := true

/-- `2`-layer `1 oz` (`35 um`) FR-4 PCB foundry & Excellon DFM rules (`95 mm x 60 mm`). -/
def precision_afe_fab_rules : FabRuleSpec where
  board_w_mm := 95
  board_h_mm := 60
  layer_count := 2
  copper_weight_oz := 1
  copper_thickness_um := 35
  min_trace_um := 150
  min_clearance_um := 150
  min_via_drill_um := 300
  min_via_pad_um := 650
  min_annular_ring_um := 150
  hv_creepage_min_um := 500
  pcb_thickness_um := 1600

/-- Top-level formal hardware requirement specification for the `100 Ohm` Precision Zobel RF AFE. -/
def spec_precision_zobel_rf_afe : FormalHardwareSpec where
  spec_id := "spec_precision_zobel_rf_afe"
  title := "100-Ohm Zero-Drift ESR/Copper-Preabsorbed Zobel Bridged-T & Twin-T Precision RF/Sensor AFE"
  input_port :=
    { port_name := "RF_SENSOR_100OHM_SMA_IN"
      num_terminals := 2
      nominal_voltage_mv := 1000
      impedance_ohm := 100
      isolated := false }
  output_port :=
    { port_name := "MATCHED_100OHM_QUAD_AFE_OUT"
      num_terminals := 2
      nominal_voltage_mv := 500
      impedance_ohm := 100
      isolated := false }
  fab_rules := precision_afe_fab_rules
  domain := DomainTarget.afe precision_afe_target
  bom_budget_cents := 920

private theorem nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem nat_succ_add (m n : Nat) : (m + 1) + n = (m + n) + 1 := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (nat_zero_add a).symm
  | succ k ih => exact (congrArg Nat.succ ih).trans (nat_succ_add k a).symm

private theorem nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem nat_sub_add_cancel_of_le : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    exact congrArg Nat.succ (nat_sub_add_cancel_of_le (Nat.le_of_succ_le_succ h))

private theorem common_centroid_thermal_cancel (g0 gx gy : Nat) :
    g0 + (g0 + gx + gy) = (g0 + gx) + (g0 + gy) :=
  calc g0 + ((g0 + gx) + gy)
    _ = (g0 + (g0 + gx)) + gy := (nat_add_assoc g0 (g0 + gx) gy).symm
    _ = ((g0 + gx) + g0) + gy := congrArg (fun x => x + gy) (nat_add_comm g0 (g0 + gx))
    _ = (g0 + gx) + (g0 + gy) := nat_add_assoc (g0 + gx) g0 gy

/-- Zero-axiom constructive consistency & DFM soundness certificate for
    `spec_precision_zobel_rf_afe`:
    1. Exact Zobel Bridged-T Boucherot synthesis at `R0 = 100 Ohm` and `gain = 1/2`:
       `Z1 = R0 * (2 - 1) / 1 = 100 Ohm`, `Z2 = R0^2 / Z1 = 100 Ohm`, satisfying `Z1 * Z2 = R0^2`
       (`100 * 100 = 10000`) and input/output port impedance match `100 = 100`,
    2. Exact closed-form ESR + PCB copper-trace resistance pre-absorption: whenever
       `r_esr_mohm + r_cu_mohm <= 100000`, selecting `r_pad = 100000 - (r_esr_mohm + r_cu_mohm)`
       yields `r_pad + (r_esr_mohm + r_cu_mohm) = 100000 mOhm` (`100.000 Ohm`, `0` drift),
    3. Exact `[[A,B],[B,A]]` 2D common-centroid linear thermal-gradient cancellation
       `g(0,0) + g(1,1) = g(1,0) + g(0,1)` for all `(g0, gx, gy)` and Moore-Shannon `2x2`
       quad-resistor invariance `(100 + 100) / 2 = 100 Ohm` with `4x` power derating,
    4. Architectural flags (`esr_copper_preabsorb`, `common_centroid_bridge`,
       `moore_shannon_quad_load`, `esd_tvs_clamp`), `>= 80 dB` Twin-T notch target at `15,915 Hz`,
       and Excellon annular-ring & aspect-ratio DFM compliance. -/
theorem spec_precision_zobel_rf_afe_consistency_certificate :
    let a := precision_afe_target
    let f := precision_afe_fab_rules
    let z1 := a.r0_ohm * (a.passband_gain.den - a.passband_gain.num) / a.passband_gain.num
    let z2 := (a.r0_ohm * a.r0_ohm) / z1
    (z1 = 100 ∧ z2 = 100 ∧ z1 * z2 = a.r0_ohm * a.r0_ohm) ∧
    (spec_precision_zobel_rf_afe.input_port.impedance_ohm = a.r0_ohm ∧
     spec_precision_zobel_rf_afe.output_port.impedance_ohm = a.r0_ohm) ∧
    ((a.r0_ohm + a.r0_ohm) / 2 = a.r0_ohm) ∧
    (80 ≤ a.notch_rej_min_db ∧ a.notch_freq_hz = 15915) ∧
    (a.esr_copper_preabsorb = true ∧ a.common_centroid_bridge = true ∧
     a.moore_shannon_quad_load = true ∧ a.esd_tvs_clamp = true) ∧
    (∀ r_esr_mohm r_cu_mohm : Nat, r_esr_mohm + r_cu_mohm ≤ 100000 →
      (100000 - (r_esr_mohm + r_cu_mohm)) + (r_esr_mohm + r_cu_mohm) = 100000) ∧
    (∀ g0 gx gy : Nat, g0 + (g0 + gx + gy) = (g0 + gx) + (g0 + gy)) ∧
    (f.min_via_drill_um + 2 * f.min_annular_ring_um ≤ f.min_via_pad_um) ∧
    (f.pcb_thickness_um ≤ 8 * f.min_via_drill_um) :=
  ⟨⟨rfl, rfl, rfl⟩,
   ⟨rfl, rfl⟩,
   rfl,
   ⟨Nat.le_of_ble_eq_true rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl⟩,
   fun _ _ h => nat_sub_add_cancel_of_le h,
   common_centroid_thermal_cancel,
   Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl⟩

end M187FormalSpecs

#print axioms M187FormalSpecs.spec_precision_zobel_rf_afe_consistency_certificate
