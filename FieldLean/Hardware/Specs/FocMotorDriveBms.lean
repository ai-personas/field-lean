import FieldLean.Hardware.Specs.TracedRtlIrBase

set_option autoImplicit false

/-!
# Open Compositional Hardware Graph IR Specification 2:
`48 V` `3-Phase` Clarke-Park FOC BLDC Motor Drive + Kelvin Current-Sense Gain-Boosted
Cascode AFE + `12-bit` SAR ADC + Synchronous PWM Deadtime FSM + Bandgap Reference
(Partitioned `Sky130A` FOC Controller ASIC + `4`-Layer `2 oz` `48 V / 15 A` Power Stage PCB)
-/

namespace AxiomaticCircuits
namespace M188UniversalIrSpecs

universe u

def foc_sky130_pdk : PdkTargetSpec where
  pdk_name := "sky130A"
  dbu_nm := 1
  grid_nm := 5
  vdd_mv := 1800
  io_vdd_mv := 3300
  max_die_w_um := 1600
  max_die_h_um := 1400
  max_tap_dist_um := 15
  max_antenna_ratio := 400

def foc_pcb_stackup : PcbStackupSpec where
  layers := 4
  cu_oz := 2
  board_w_mm := 110
  board_h_mm := 75
  creepage_um := 2500
  min_trace_um := 200
  min_clearance_um := 200
  min_via_drill_um := 300
  min_via_pad_um := 650

def foc_safety_envelope : SafetyEnvelopeSpec where
  v_max_mv := 60000
  i_max_ma := 20000
  p_thermal_max_mw := 25000
  die_area_max_um2 := 2400000
  pcb_area_max_mm2 := 9000

/-- Forward Clarke-Park coordinate transform + SVPWM deadtime FSM + `48 V` `3`-phase bridge (`3 -> 3`). -/
def foc_three_phase_drive_path : HwGraphIr :=
  HwGraphIr.seq
    (HwGraphIr.par
      (HwGraphIr.prim "foc_bandgap_1v2" (PrimCellIr.bandgap_ref 1200 10))
      (HwGraphIr.prim "clarke_park_mvm_2x2" (PrimCellIr.mvm_crossbar 2 2 20)))
    (HwGraphIr.seq
      (HwGraphIr.braid 1 2)
      (HwGraphIr.seq
        (HwGraphIr.prim "svpwm_deadtime_fsm" (PrimCellIr.sync_fsm 3 3 8 20000))
        (HwGraphIr.prim "bldc_3ph_bridge_48v" (PrimCellIr.three_phase_bridge 48000 15000 40 50))))

/-- Kelvin shunt current-sense gain-boosted cascode OTA + anti-alias biquad + `12-bit` SAR +
    `bms_ocp_gate_net` overcurrent protection digital latch/gating logic (`1 -> 1`; acts on the
    overcurrent trip threshold flag from the sensed phase current rather than full cell-balancing BMS). -/
def foc_kelvin_bms_sense_path : HwGraphIr :=
  HwGraphIr.seq
    (HwGraphIr.prim "kelvin_cs_ota" (PrimCellIr.ota_gain_boost 1200 84 50))
    (HwGraphIr.seq
      (HwGraphIr.prim "cs_antialias_biquad" (PrimCellIr.biquad_filter 8000 7 10))
      (HwGraphIr.seq
        (HwGraphIr.prim "foc_sar_adc_12b" (PrimCellIr.sar_adc_cdac 12 500 1200))
        (HwGraphIr.prim "bms_ocp_gate_net" (PrimCellIr.cmos_gate_network 1 1 64))))

/-- Closed-loop FOC inner torque/current feedback loop (`3 -> 3`) via `Tr^1`. -/
def foc_closed_loop_graph : HwGraphIr :=
  HwGraphIr.feedback 1 4 5
    (HwGraphIr.seq
      (HwGraphIr.prim "foc_error_junction" (PrimCellIr.cmos_gate_network 4 4 96))
      (HwGraphIr.seq
        (HwGraphIr.par foc_three_phase_drive_path foc_kelvin_bms_sense_path)
        (HwGraphIr.prim "foc_telemetry_tap" (PrimCellIr.cmos_gate_network 4 4 48))))

/-- Top-level formal specification for the `48 V` `3-Phase` FOC BLDC Motor Drive & BMS SoC/PCB. -/
def spec_universal_foc_motor_drive_bms : UniversalHardwareSpec where
  spec_id := "spec_universal_foc_motor_drive_bms"
  title := "48V 3-Phase Clarke-Park FOC BLDC Motor Drive + Kelvin Cascode AFE + 12b SAR + Deadtime FSM"
  expected_in_ports := 3
  expected_out_ports := 3
  pdk_target := foc_sky130_pdk
  pcb_stackup := foc_pcb_stackup
  envelope := foc_safety_envelope
  graph := foc_closed_loop_graph

/-- Zero-axiom constructive port-arity, HV `T188.43` partitioning, and DFM soundness certificate. -/
theorem spec_universal_foc_motor_drive_bms_certificate :
    let s := spec_universal_foc_motor_drive_bms
    (inferGraphPorts s.graph = some (s.expected_in_ports, s.expected_out_ports)) ∧
    (countPrimCells s.graph = 10) ∧
    (maxGraphVoltageMv s.graph = 48000) ∧
    (countHvPcbPartitionCells s.pdk_target.io_vdd_mv s.graph = 1) ∧
    (maxGraphVoltageMv s.graph ≤ s.envelope.v_max_mv) ∧
    (2 ^ 12 = 4096 ∧ 48 * 15 = 720) ∧
    (s.pdk_target.max_die_w_um * s.pdk_target.max_die_h_um ≤ s.envelope.die_area_max_um2) ∧
    (s.pcb_stackup.board_w_mm * s.pcb_stackup.board_h_mm ≤ s.envelope.pcb_area_max_mm2) ∧
    (s.pcb_stackup.min_via_drill_um + 300 ≤ s.pcb_stackup.min_via_pad_um) :=
  ⟨rfl,
   rfl,
   rfl,
   rfl,
   Nat.le_of_ble_eq_true rfl,
   ⟨rfl, rfl⟩,
   Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl⟩

private theorem foc_neg_add {F : Type u} [OrderedField F] (a b : F) : -(a + b) = (-a) + (-b) := by
  have hcancel : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b))
      _ = a + (b + ((-a) + (-b))) := add_assoc a b _
      _ = a + ((b + (-a)) + (-b)) := by rw [← add_assoc b (-a) (-b)]
      _ = a + (((-a) + b) + (-b)) := by rw [add_comm b (-a)]
      _ = a + ((-a) + (b + (-b))) := by rw [add_assoc (-a) b (-b)]
      _ = a + ((-a) + 0) := by rw [add_neg_cancel b]
      _ = a + (-a) := by rw [add_zero (-a)]
      _ = 0 := add_neg_cancel a
  calc -(a + b)
    _ = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [hcancel]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (add_assoc _ _ _).symm
    _ = 0 + ((-a) + (-b)) := by rw [neg_add_cancel]
    _ = (-a) + (-b) := zero_add _

private theorem foc_neg_neg {F : Type u} [OrderedField F] (a : F) : -(-a) = a := by
  calc -(-a)
    _ = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + ((-a) + a) := by rw [neg_add_cancel a]
    _ = (-(-a) + (-a)) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel (-a)]
    _ = a := zero_add a

private theorem foc_zero_mul {F : Type u} [OrderedField F] (a : F) : (0 : F) * a = 0 := by
  have h : (0 : F) * a + (0 : F) * a = (0 : F) * a + 0 := by
    rw [← add_mul, zero_add, add_zero]
  calc (0 : F) * a
    _ = 0 + (0 : F) * a := (zero_add _).symm
    _ = (-((0 : F) * a) + (0 : F) * a) + (0 : F) * a := by rw [neg_add_cancel]
    _ = -((0 : F) * a) + ((0 : F) * a + (0 : F) * a) := add_assoc _ _ _
    _ = -((0 : F) * a) + ((0 : F) * a + 0) := by rw [h]
    _ = (-((0 : F) * a) + (0 : F) * a) + 0 := (add_assoc _ _ _).symm
    _ = 0 + 0 := by rw [neg_add_cancel]
    _ = 0 := add_zero 0

private theorem foc_neg_mul {F : Type u} [OrderedField F] (a b : F) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← add_mul, add_neg_cancel, foc_zero_mul]
  calc (-a) * b
    _ = 0 + (-a) * b := (zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + (-a) * b) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

private theorem foc_mul_neg {F : Type u} [OrderedField F] (a b : F) : a * (-b) = -(a * b) := by
  rw [mul_comm a (-b), foc_neg_mul, mul_comm b a]

private theorem foc_neg_mul_neg {F : Type u} [OrderedField F] (a b : F) : (-a) * (-b) = a * b := by
  rw [foc_neg_mul, foc_mul_neg, foc_neg_neg]

private theorem foc_mul_four_mid {F : Type u} [OrderedField F] (a b c d : F) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
    _ = a * (b * (c * d)) := mul_assoc a b _
    _ = a * ((b * c) * d) := by rw [← mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [mul_comm b c]
    _ = a * (c * (b * d)) := by rw [mul_assoc c b d]
    _ = (a * c) * (b * d) := (mul_assoc a c _).symm

/-- **Parametric 3-Phase Clarke–Park Active Power Invariance & Orthogonal Rotor Decoupling**:
    Over any `[OrderedField F]`:
    1. **Balanced Clarke Active Power Invariance**: whenever `i_a + i_b + i_c = 0` and
       `v_a + v_b + v_c = 0`,
       `2 * (v_a * i_a + v_b * i_b + v_c * i_c) = 3 * v_a * i_a + (v_b - v_c) * (i_b - i_c)`.
    2. **Park Orthogonal Rotation Power Invariance**: whenever `sq c + sq s = 1`, the rotating
       `d–q` frame preserves active inner-product power identically:
       `v_d * i_d + v_q * i_q = v_α * i_α + v_β * i_β`.
    3. **Orthogonal Rotor Current Magnitude Preservation**:
       `sq i_d + sq i_q = sq i_α + sq i_β`. -/
theorem spec_universal_foc_motor_drive_bms_clarke_park_power_invariance
    {F : Type u} [OrderedField F]
    (v_a v_b v_c i_a i_b i_c : F)
    (v_α v_β i_α i_β c s : F)
    (h_vb : (v_a + v_b) + v_c = 0)
    (h_ib : (i_a + i_b) + i_c = 0)
    (h_cs : sq c + sq s = 1) :
    let v_d := c * v_α + s * v_β
    let v_q := (-s) * v_α + c * v_β
    let i_d := c * i_α + s * i_β
    let i_q := (-s) * i_α + c * i_β
    ((2 : F) * ((v_a * i_a + v_b * i_b) + v_c * i_c) =
      (3 : F) * (v_a * i_a) + (v_b - v_c) * (i_b - i_c)) ∧
    (v_d * i_d + v_q * i_q = v_α * i_α + v_β * i_β) ∧
    (sq i_d + sq i_q = sq i_α + sq i_β) := by
  intro v_d v_q i_d i_q
  have h2 : ∀ x : F, (2 : F) * x = x + x := fun x => by
    show ((1 : F) + 1) * x = x + x
    rw [add_mul, one_mul]
  have h_vsum : v_b + v_c = -v_a := by
    rw [add_assoc] at h_vb
    calc v_b + v_c
      _ = 0 + (v_b + v_c) := (zero_add _).symm
      _ = ((-v_a) + v_a) + (v_b + v_c) := by rw [neg_add_cancel]
      _ = (-v_a) + (v_a + (v_b + v_c)) := add_assoc _ _ _
      _ = (-v_a) + 0 := by rw [h_vb]
      _ = -v_a := add_zero _
  have h_isum : i_b + i_c = -i_a := by
    rw [add_assoc] at h_ib
    calc i_b + i_c
      _ = 0 + (i_b + i_c) := (zero_add _).symm
      _ = ((-i_a) + i_a) + (i_b + i_c) := by rw [neg_add_cancel]
      _ = (-i_a) + (i_a + (i_b + i_c)) := add_assoc _ _ _
      _ = (-i_a) + 0 := by rw [h_ib]
      _ = -i_a := add_zero _
  have h_clarke : (2 : F) * ((v_a * i_a + v_b * i_b) + v_c * i_c) =
      (3 : F) * (v_a * i_a) + (v_b - v_c) * (i_b - i_c) := by
    have hsum_prod : (v_b + v_c) * (i_b + i_c) = v_a * i_a := by
      rw [h_vsum, h_isum, foc_neg_mul_neg]
    have hpar : (v_b + v_c) * (i_b + i_c) + (v_b - v_c) * (i_b - i_c) =
        (2 : F) * (v_b * i_b + v_c * i_c) := by
      have hp1 : (v_b + v_c) * (i_b + i_c) = (v_b * i_b + v_c * i_b) + (v_b * i_c + v_c * i_c) := by
        rw [mul_add, add_mul, add_mul]
      have hp2 : (v_b - v_c) * (i_b - i_c) =
          (v_b * i_b + -(v_c * i_b)) + (-(v_b * i_c) + v_c * i_c) := by
        rw [sub_eq_add_neg v_b v_c, sub_eq_add_neg i_b i_c,
            mul_add, add_mul, add_mul, foc_neg_mul, foc_mul_neg, foc_neg_mul_neg]
      rw [hp1, hp2,
          add_add_add_comm (v_b * i_b + v_c * i_b) (v_b * i_c + v_c * i_c)
                           (v_b * i_b + -(v_c * i_b)) (-(v_b * i_c) + v_c * i_c),
          add_add_add_comm (v_b * i_b) (v_c * i_b) (v_b * i_b) (-(v_c * i_b)),
          add_add_add_comm (v_b * i_c) (v_c * i_c) (-(v_b * i_c)) (v_c * i_c),
          add_neg_cancel, add_zero, add_neg_cancel, zero_add,
          ← h2 (v_b * i_b), ← h2 (v_c * i_c), ← mul_add]
    have h3 : (3 : F) * (v_a * i_a) = (2 : F) * (v_a * i_a) + v_a * i_a := by
      show (((1 : F) + 1) + 1) * (v_a * i_a) = ((1 : F) + 1) * (v_a * i_a) + v_a * i_a
      rw [add_mul, one_mul]
    rw [add_assoc (v_a * i_a), mul_add, ← hpar, hsum_prod, h3, add_assoc]
  have h_park_dot : ∀ (u1 u2 w1 w2 : F),
      (c * u1 + s * u2) * (c * w1 + s * w2) +
        ((-s) * u1 + c * u2) * ((-s) * w1 + c * w2) = u1 * w1 + u2 * w2 := by
    intro u1 u2 w1 w2
    have t1 : (c * u1 + s * u2) * (c * w1 + s * w2) =
        (sq c * (u1 * w1) + (c * s) * (u2 * w1)) + ((c * s) * (u1 * w2) + sq s * (u2 * w2)) := by
      unfold sq
      rw [mul_add, add_mul, add_mul,
          foc_mul_four_mid c u1 c w1, foc_mul_four_mid s u2 c w1,
          foc_mul_four_mid c u1 s w2, foc_mul_four_mid s u2 s w2,
          mul_comm s c]
    have t2 : ((-s) * u1 + c * u2) * ((-s) * w1 + c * w2) =
        (sq s * (u1 * w1) + -((c * s) * (u2 * w1))) + (-((c * s) * (u1 * w2)) + sq c * (u2 * w2)) := by
      unfold sq
      rw [mul_add, add_mul, add_mul,
          foc_mul_four_mid (-s) u1 (-s) w1, foc_mul_four_mid c u2 (-s) w1,
          foc_mul_four_mid (-s) u1 c w2, foc_mul_four_mid c u2 c w2,
          foc_neg_mul_neg, foc_mul_neg c s, foc_neg_mul s c, mul_comm s c,
          foc_neg_mul (c * s) (u2 * w1), foc_neg_mul (c * s) (u1 * w2)]
    rw [t1, t2,
        add_add_add_comm (sq c * (u1 * w1) + (c * s) * (u2 * w1))
                         ((c * s) * (u1 * w2) + sq s * (u2 * w2))
                         (sq s * (u1 * w1) + -((c * s) * (u2 * w1)))
                         (-((c * s) * (u1 * w2)) + sq c * (u2 * w2)),
        add_add_add_comm (sq c * (u1 * w1)) ((c * s) * (u2 * w1))
                         (sq s * (u1 * w1)) (-((c * s) * (u2 * w1))),
        add_add_add_comm ((c * s) * (u1 * w2)) (sq s * (u2 * w2))
                         (-((c * s) * (u1 * w2))) (sq c * (u2 * w2)),
        add_neg_cancel, add_zero, add_neg_cancel, zero_add,
        ← add_mul (sq c) (sq s) (u1 * w1),
        ← add_mul (sq s) (sq c) (u2 * w2),
        add_comm (sq s) (sq c),
        h_cs, one_mul, one_mul]
  exact ⟨h_clarke, h_park_dot v_α v_β i_α i_β, h_park_dot i_α i_β i_α i_β⟩

/-- Genuine `Module_188` compiler-backed dual PCB + `Sky130A` GDSII signoff theorem for the
    `48 V` `3-Phase` FOC BLDC Motor Drive & BMS SoC/PCB, invoking:
    1. `m188_universal_compositional_hardware_compiler_product_efunctor` (`T188.46`),
    2. `m188_gdsii_binary_stream_record_encoding_8byte_real_and_closed_5pt_box_invariance` (`T188.32`),
    3. `m188_manhattan_hv_two_layer_dogleg_free_channel_routing_zero_short_theorem` (`T188.21`),
    4. `m188_three_phase_inverter_clarke_park_space_vector_zero_neutral_synthesis` (`T188.13`). -/
theorem spec_universal_foc_motor_drive_bms_m188_signoff
    {F : Type u} [OrderedField F]
    (r0Pcb r0Asic gain dieW dieH : F) (hDieW : (0 : F) < dieW) (hDieH : (0 : F) < dieH)
    {N : Nat} (yBase pitchX pitchY wTrace wStub dPad dMin : F)
    (xLo xHi : Fin N → F) (t : Fin N → Nat)
    (hw_pos : (0 : F) < wTrace) (hd_pos : (0 : F) < dMin) (hpad_pos : (0 : F) < dPad)
    (hstub_le : wStub ≤ dPad) (hpitch_y : wTrace + dMin ≤ pitchY) (hpitch_x : dPad + dMin ≤ pitchX)
    (h_sched : ∀ a b : Fin N, a ≠ b →
      t a ≠ t b ∨ (t a = t b ∧ m188e_sep1D (xLo a) (xHi a) (xLo b) (xHi b) dMin))
    (V_dc s_a s_b s_c : F) :
    let s := spec_universal_foc_motor_drive_bms
    let A := lowerSpecToDualPortObj (F := F) s r0Pcb r0Asic
    let hom := lowerSpecToGraphHom (F := F) s gain
    let v := m188g_gdsBox5Vertices (0 : F) (0 : F) dieW dieH
    let p := m188c_vsiStarPhaseVoltages V_dc s_a s_b s_c
    ((((m188j_UniversalCompile F).map (A := A) (B := A) hom).1 =
        (m188j_PcbEmitF F).map ((m188j_LowerGraphToIR F).map (A := A) (B := A) hom) ∧
      ((m188j_UniversalCompile F).map (A := A) (B := A) hom).2 =
        (m188j_GdsiiEmitF F).map ((m188j_LowerGraphToIR F).map (A := A) (B := A) hom)) ∧
     ((m188g_gdsXyHeader 5).byte_len = 44 ∧
      v ⟨4, Nat.le.refl⟩ = v ⟨0, Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))⟩ ∧
      m188g_gdsPoly5NetDx v = 0 ∧
      m188g_gdsPoly5NetDy v = 0 ∧
      m188g_gdsPoly5ShoelaceArea v = dieW * dieH ∧
      (0 : F) < m188g_gdsPoly5ShoelaceArea v) ∧
     (∀ a b : Fin N, a ≠ b →
       m188e_sameLayerSep2D
         (m188e_hTrunkBox yBase pitchY wTrace (xLo a) (xHi a) (t a))
         (m188e_hTrunkBox yBase pitchY wTrace (xLo b) (xHi b) (t b)) dMin ∧
       (∀ px py : F,
         ¬ (m188e_pointInBBox px py (m188e_hTrunkBox yBase pitchY wTrace (xLo a) (xHi a) (t a)) ∧
            m188e_pointInBBox px py (m188e_hTrunkBox yBase pitchY wTrace (xLo b) (xHi b) (t b)))))) ∧
    ((p.1 + p.2.1) + p.2.2 = 0 ∧
     m188c_clarkeZero p.1 p.2.1 p.2.2 = 0 ∧
     m188c_clarkeAlpha p.1 p.2.1 p.2.2 = p.1) := by
  have h3ph := m188_three_phase_inverter_clarke_park_space_vector_zero_neutral_synthesis (F := F)
  have hZero : (m188c_vsiStarPhaseVoltages V_dc s_a s_b s_c).1 +
      (m188c_vsiStarPhaseVoltages V_dc s_a s_b s_c).2.1 +
      (m188c_vsiStarPhaseVoltages V_dc s_a s_b s_c).2.2 = 0 := h3ph.1 V_dc s_a s_b s_c
  have hClarke := h3ph.2.1
    (m188c_vsiStarPhaseVoltages V_dc s_a s_b s_c).1
    (m188c_vsiStarPhaseVoltages V_dc s_a s_b s_c).2.1
    (m188c_vsiStarPhaseVoltages V_dc s_a s_b s_c).2.2 hZero
  exact ⟨m188_ir_base_universal_compiler_signoff spec_universal_foc_motor_drive_bms
      r0Pcb r0Asic gain dieW dieH hDieW hDieH yBase pitchX pitchY wTrace wStub dPad dMin
      xLo xHi t hw_pos hd_pos hpad_pos hstub_le hpitch_y hpitch_x h_sched,
    ⟨hZero, hClarke.1, hClarke.2⟩⟩

/-- Concrete unconditional `FieldLeanRat` balanced 3-phase Clarke transform signoff witness (`ia + ib + ic = 0`). -/
theorem spec_universal_foc_motor_drive_bms_concrete_rat_signoff :
    let ia : FieldLeanRat := FieldLeanRat.mkRat 20 1 (Nat.succ_pos 0)
    let ib : FieldLeanRat := FieldLeanRat.mkRat (-10) 1 (Nat.succ_pos 0)
    let ic : FieldLeanRat := FieldLeanRat.mkRat (-10) 1 (Nat.succ_pos 0)
    let two : FieldLeanRat := FieldLeanRat.mkRat 2 1 (Nat.succ_pos 0)
    let three : FieldLeanRat := FieldLeanRat.mkRat 3 1 (Nat.succ_pos 0)
    let iAlpha : FieldLeanRat := (two * ia - ib - ic) / three
    ia + ib + ic = 0 ∧
    iAlpha = ia ∧
    (0 : FieldLeanRat) < ia * ia + ib * ib + ic * ic := by
  refine ⟨rfl, rfl, ?_⟩
  change Int.lt (0 * 1) (600 * 1)
  exact Int.NonNeg.mk 599

end M188UniversalIrSpecs
end AxiomaticCircuits
