/-! ## Module 67: Shattering Foster's 1924 Reactance Slope Limit (`dX/dω > 0`) via Lyapunov-Stable Cross-Coupled Linvill-NIC Non-Foster Negative Capacitance & Negative Inductance (`Init`-Only, Zero `Classical.choice`) -/

section ActiveNonFosterNegativeCapacitanceBroadbandErasureModule

variable {F : Type u} [OrderedField F]

/-! ### Part 1: Self-Contained `OrderedField` Algebraic & Sign Helpers (`m67_...`) -/

/-- Helper (`m67_two_mul`): `(2 : F) * a = a + a`. -/
private theorem m67_two_mul (a : F) : (2 : F) * a = a + a := by
  show ((1 : F) + 1) * a = a + a
  rw [add_mul, one_mul]

/-- Helper (`m67_mul_two`): `a * (2 : F) = a + a`. -/
private theorem m67_mul_two (a : F) : a * (2 : F) = a + a := by
  rw [mul_comm, m67_two_mul]

/-- Helper (`m67_ne_of_lt`): `a < b` implies `a ≠ b`. -/
private theorem m67_ne_of_lt {a b : F} (h : a < b) : a ≠ b :=
  fun heq => OrderedField.lt_irrefl a (heq ▸ h)

/-- Helper (`m67_neg_ne_zero`): `a ≠ 0` implies `-a ≠ 0`. -/
private theorem m67_neg_ne_zero {a : F} (ha : a ≠ 0) : -a ≠ 0 :=
  fun h => ha (eq_zero_of_neg_eq_zero h)

/-- Helper (`m67_neg_lt_zero_of_pos`): `0 < a` implies `-a < 0`. -/
private theorem m67_neg_lt_zero_of_pos {a : F} (ha : (0 : F) < a) : -a < 0 := by
  have h := OrderedField.add_lt_add_left ha (-a)
  rw [neg_add_cancel, add_zero] at h
  exact h

/-- Helper (`m67_lt_zero_of_neg_pos`): `0 < -a` implies `a < 0`. -/
private theorem m67_lt_zero_of_neg_pos {a : F} (ha : (0 : F) < -a) : a < 0 := by
  have h := OrderedField.add_lt_add_left ha a
  rw [add_zero, add_neg_cancel] at h
  exact h

/-- Helper (`m67_lt_of_mul_pos_right`): `0 < a * b` and `0 < b` imply `0 < a`. -/
private theorem m67_lt_of_mul_pos_right {a b : F} (hab : (0 : F) < a * b) (hb : (0 : F) < b) :
    (0 : F) < a := by
  have h := mul_lt_mul_of_pos_right hab (inv_pos hb)
  rw [zero_mul, mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one] at h
  exact h

/-- Helper (`m67_lt_of_mul_pos_left`): `0 < a * b` and `0 < a` imply `0 < b`. -/
private theorem m67_lt_of_mul_pos_left {a b : F} (hab : (0 : F) < a * b) (ha : (0 : F) < a) :
    (0 : F) < b := by
  rw [mul_comm] at hab
  exact m67_lt_of_mul_pos_right hab ha

/-- Helper (`m67_neg_of_mul_neg_right`): `a * b < 0` and `0 < b` imply `a < 0`. -/
theorem m67_neg_of_mul_neg_right {a b : F} (hab : a * b < 0) (hb : (0 : F) < b) :
    a < 0 := by
  have h := mul_lt_mul_of_pos_right hab (inv_pos hb)
  rw [zero_mul, mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one] at h
  exact h

/-- Helper (`m67_inv_neg`): `inv (-a) = -(inv a)` for `a ≠ 0`. -/
theorem m67_inv_neg {a : F} (ha : a ≠ 0) : inv (-a) = -(inv a) := by
  have hna : -a ≠ 0 := m67_neg_ne_zero ha
  apply eq_of_mul_right_cancel hna
  rw [inv_mul_cancel hna, neg_mul_neg, inv_mul_cancel ha]

/-- Helper (`m67_neg_div`): `(-a) / b = -(a / b)`. -/
private theorem m67_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

/-- Helper (`m67_div_neg`): `a / (-b) = -(a / b)` for `b ≠ 0`. -/
private theorem m67_div_neg (a : F) {b : F} (hb : b ≠ 0) : a / (-b) = -(a / b) := by
  rw [div_eq_mul_inv, m67_inv_neg hb, mul_neg, ← div_eq_mul_inv]

/-- Helper (`m67_add_div`): `a / c + b / c = (a + b) / c`. -/
private theorem m67_add_div (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← add_mul, ← div_eq_mul_inv]

/-- Helper (`m67_sub_div`): `a / c - b / c = (a - b) / c`. -/
private theorem m67_sub_div (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← sub_mul, ← div_eq_mul_inv]

/-- Helper (`m67_mul_div_assoc`): `(a * b) / c = a * (b / c)`. -/
private theorem m67_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]

/-- Helper (`m67_div_self`): `a / a = 1` for `a ≠ 0`. -/
private theorem m67_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

/-- Helper (`m67_div_ne_zero`): `a ≠ 0` and `b ≠ 0` imply `a / b ≠ 0`. -/
private theorem m67_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h
  have hmul : (a / b) * b = 0 := by rw [h, zero_mul]
  rw [div_mul_cancel a hb] at hmul
  exact ha hmul

/-- Helper (`m67_div_div_cancel_left`): `a / (a / b) = b` for `a ≠ 0`, `b ≠ 0`. -/
theorem m67_div_div_cancel_left {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    a / (a / b) = b := by
  have hab : a / b ≠ 0 := m67_div_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  rw [div_mul_cancel a hab, mul_comm b (a / b), div_mul_cancel a hb]

/-- Helper (`m67_sub_sub_self`): `a - (a - b) = b`. -/
private theorem m67_sub_sub_self (a b : F) : a - (a - b) = b := by
  rw [sub_eq_add_neg a (a - b), neg_sub, add_comm a (b - a), sub_add_cancel]

/-- Helper (`m67_sub_sub_eq_sub_add_sub`): `(a - d) - (b - c) = (a - b) + (c - d)`. -/
private theorem m67_sub_sub_eq_sub_add_sub (a d b c : F) :
    (a - d) - (b - c) = (a - b) + (c - d) := by
  calc (a - d) - (b - c)
    _ = (a + (-d)) + (-(b + (-c))) := by
        rw [sub_eq_add_neg (a - d) (b - c), sub_eq_add_neg a d, sub_eq_add_neg b c]
    _ = (a + (-d)) + ((-b) + c) := by rw [neg_add, neg_neg]
    _ = (a + (-b)) + ((-d) + c) := add_add_add_comm a (-d) (-b) c
    _ = (a - b) + (c - d) := by
        rw [add_comm (-d) c, ← sub_eq_add_neg a b, ← sub_eq_add_neg c d]

/-- Helper (`m67_diff_sq`): `sq a - sq b = (a - b) * (a + b)`. -/
private theorem m67_diff_sq (a b : F) : sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  calc a * a - b * b
    _ = (a * a - a * b) + (a * b - b * b) :=
        (sub_add_sub_cancel (a * a) (a * b) (b * b)).symm
    _ = (a * a - b * a) + (a * b - b * b) := by rw [mul_comm a b]
    _ = (a - b) * a + (a - b) * b := by rw [← sub_mul, ← sub_mul]
    _ = (a - b) * (a + b) := (mul_add (a - b) a b).symm

/-- Helper (`m67_sq_neg`): `sq (-a) = sq a`. -/
private theorem m67_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

/-- Helper (`m67_sq_mul`): `sq (a * b) = sq a * sq b`. -/
private theorem m67_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

/-- Helper (`m67_sq_lt_sq_of_pos`): `0 < a` and `a < b` imply `sq a < sq b`. -/
private theorem m67_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    sq a < sq b := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have hsum : (0 : F) < b + a := add_pos hb ha
  have hdiff : (0 : F) < b - a := sub_pos_of_lt hab
  have hprod : (0 : F) < (b - a) * (b + a) := OrderedField.mul_pos hdiff hsum
  rw [← m67_diff_sq] at hprod
  exact lt_of_sub_pos hprod

/-- Helper (`m67_eq_zero_of_mul_pos_left`): `0 < a` and `a * x = 0` imply `x = 0`. -/
private theorem m67_eq_zero_of_mul_pos_left {a x : F} (ha : (0 : F) < a) (h : a * x = 0) :
    x = 0 := by
  apply eq_of_mul_right_cancel (ne_of_gt ha)
  rw [mul_comm x a, h, zero_mul]


/-! ### Part 2: Passive Single-Frequency Cancellation Barrier (`Theorems 67.1 & 67.2`) -/

/-- Passive capacitor shunt susceptance `B_C(w) = w * C_par`. -/
def m67_passiveCapSusceptance (C_par w : F) : F :=
  w * C_par

/-- Passive inductor shunt susceptance `B_L(w) = -(1 / (w * L_p))`. -/
def m67_passiveIndSusceptance (L_p w : F) : F :=
  -(1 / (w * L_p))

/-- Total passive LC shunt susceptance `B_LC(w) = B_C(w) + B_L(w) = w * C_par - 1 / (w * L_p)`. -/
def m67_passiveShuntSusceptance (C_par L_p w : F) : F :=
  m67_passiveCapSusceptance C_par w + m67_passiveIndSusceptance L_p w

/-- Passive inductor series reactance `X_L(w) = w * L_par`. -/
def m67_passiveIndReactance (L_par w : F) : F :=
  w * L_par

/-- Passive capacitor series reactance `X_C(w) = -(1 / (w * C_s))`. -/
def m67_passiveCapReactance (C_s w : F) : F :=
  -(1 / (w * C_s))

/-- Total passive LC series reactance `X_LC(w) = X_L(w) + X_C(w) = w * L_par - 1 / (w * C_s)`. -/
def m67_passiveSeriesReactance (L_par C_s w : F) : F :=
  m67_passiveIndReactance L_par w + m67_passiveCapReactance C_s w

/-- Helper (`m67_passive_shunt_cleared_identity`):
    `(B_C(w) + B_L(w)) * (w * L_p) = sq w * (L_p * C_par) - 1` for `w ≠ 0`, `L_p ≠ 0`. -/
theorem m67_passive_shunt_cleared_identity
    {C_par L_p w : F} (hw : w ≠ 0) (hL : L_p ≠ 0) :
    m67_passiveShuntSusceptance C_par L_p w * (w * L_p) =
      sq w * (L_p * C_par) - 1 := by
  have hwL : w * L_p ≠ 0 := mul_ne_zero hw hL
  unfold m67_passiveShuntSusceptance m67_passiveCapSusceptance m67_passiveIndSusceptance
  rw [← sub_eq_add_neg, sub_mul, div_mul_cancel 1 hwL]
  unfold sq
  have h1 : (w * C_par) * (w * L_p) = (w * w) * (L_p * C_par) := by
    rw [mul_mul_mul_comm w C_par w L_p, mul_comm C_par L_p]
  rw [h1]

/-- **Theorem 67.1 (`invented_passive_inductor_single_frequency_cancellation_only`)**:
    **Passive Single-Frequency Shunt Susceptance Cancellation Barrier**:
    Shunting a parasitic capacitor `C_par > 0` (`B_C(w) = w * C_par`) with ANY passive inductor
    `L_p > 0` (`B_L(w) = -(1 / (w * L_p))`):
    1. Cancels total susceptance `B_C(w) + B_L(w) = 0` at `w ≠ 0` **if and only if**
       `sq w = 1 / (L_p * C_par)` (at most one positive resonant frequency!),
    2. If `w1 ≠ 0` achieves cancellation (`B_C(w1) + B_L(w1) = 0`), then at **every** frequency
       `w2 ≠ 0` with `sq w2 ≠ sq w1`, total susceptance is strictly nonzero (`B_C(w2) + B_L(w2) ≠ 0`),
    3. For positive frequencies `0 < w1`, `0 < w2`, residual susceptance is strictly inductive
       (`B_C(w2) + B_L(w2) < 0`) below resonance (`w2 < w1`) and strictly capacitive
       (`0 < B_C(w2) + B_L(w2)`) above resonance (`w1 < w2`). -/
theorem invented_passive_inductor_single_frequency_cancellation_only
    {C_par L_p : F} (hC : (0 : F) < C_par) (hL : (0 : F) < L_p) :
    let w_res_sq := (1 : F) / (L_p * C_par)
    (∀ w : F, w ≠ 0 →
      (m67_passiveShuntSusceptance C_par L_p w = 0 ↔ sq w = w_res_sq)) ∧
    (∀ w1 w2 : F, w1 ≠ 0 → w2 ≠ 0 →
      m67_passiveShuntSusceptance C_par L_p w1 = 0 →
      sq w2 ≠ sq w1 →
      m67_passiveShuntSusceptance C_par L_p w2 ≠ 0) ∧
    (∀ w1 w2 : F, (0 : F) < w1 → (0 : F) < w2 →
      m67_passiveShuntSusceptance C_par L_p w1 = 0 →
      (w2 < w1 → m67_passiveShuntSusceptance C_par L_p w2 < 0) ∧
      (w1 < w2 → (0 : F) < m67_passiveShuntSusceptance C_par L_p w2)) := by
  have hL_ne : L_p ≠ 0 := ne_of_gt hL
  have hLC_pos : (0 : F) < L_p * C_par := OrderedField.mul_pos hL hC
  have hLC_ne : L_p * C_par ≠ 0 := ne_of_gt hLC_pos
  have h_iff : ∀ w : F, w ≠ 0 →
      (m67_passiveShuntSusceptance C_par L_p w = 0 ↔ sq w = (1 : F) / (L_p * C_par)) := by
    intro w hw
    have hwL : w * L_p ≠ 0 := mul_ne_zero hw hL_ne
    have h_id := m67_passive_shunt_cleared_identity (C_par := C_par) hw hL_ne
    constructor
    · intro hB0
      rw [hB0, zero_mul] at h_id
      have h_mul : sq w * (L_p * C_par) = 1 := sub_eq_zero_iff.mp h_id.symm
      apply (eq_div_iff_mul_eq hLC_ne).mpr
      rw [mul_comm]
      exact h_mul
    · intro hsq
      have h_mul : sq w * (L_p * C_par) = 1 := by
        rw [mul_comm]
        exact (eq_div_iff_mul_eq hLC_ne).mp hsq
      rw [h_mul, sub_self] at h_id
      apply eq_of_mul_right_cancel hwL
      rw [h_id, zero_mul]
  refine ⟨h_iff, ?_, ?_⟩
  · intro w1 w2 hw1 hw2 hB1 hsq_ne hB2
    have hsq1 : sq w1 = (1 : F) / (L_p * C_par) := (h_iff w1 hw1).mp hB1
    have hsq2 : sq w2 = (1 : F) / (L_p * C_par) := (h_iff w2 hw2).mp hB2
    exact hsq_ne (hsq2.trans hsq1.symm)
  · intro w1 w2 hw1 hw2 hB1
    have hw1_ne : w1 ≠ 0 := ne_of_gt hw1
    have hw2_ne : w2 ≠ 0 := ne_of_gt hw2
    have hw2L_pos : (0 : F) < w2 * L_p := OrderedField.mul_pos hw2 hL
    have h_id1 : sq w1 * (L_p * C_par) = 1 := by
      have hid := m67_passive_shunt_cleared_identity (C_par := C_par) hw1_ne hL_ne
      rw [hB1, zero_mul] at hid
      exact sub_eq_zero_iff.mp hid.symm
    have h_rel :
        m67_passiveShuntSusceptance C_par L_p w2 * (w2 * L_p) =
          (sq w2 - sq w1) * (L_p * C_par) := by
      rw [m67_passive_shunt_cleared_identity (C_par := C_par) hw2_ne hL_ne,
          ← h_id1, ← sub_mul]
    refine ⟨?_, ?_⟩
    · intro hlt
      have hsq_lt : sq w2 < sq w1 := m67_sq_lt_sq_of_pos hw2 hlt
      have hdiff_neg : sq w2 - sq w1 < 0 := by
        have hpos : (0 : F) < sq w1 - sq w2 := sub_pos_of_lt hsq_lt
        rw [← neg_sub (sq w2) (sq w1)] at hpos
        exact m67_lt_zero_of_neg_pos hpos
      have hprod_neg : (sq w2 - sq w1) * (L_p * C_par) < 0 := by
        have hm := mul_lt_mul_of_pos_right hdiff_neg hLC_pos
        rw [zero_mul] at hm
        exact hm
      rw [← h_rel] at hprod_neg
      exact m67_neg_of_mul_neg_right hprod_neg hw2L_pos
    · intro hgt
      have hsq_gt : sq w1 < sq w2 := m67_sq_lt_sq_of_pos hw1 hgt
      have hprod_pos : (0 : F) < (sq w2 - sq w1) * (L_p * C_par) :=
        OrderedField.mul_pos (sub_pos_of_lt hsq_gt) hLC_pos
      rw [← h_rel] at hprod_pos
      exact m67_lt_of_mul_pos_right hprod_pos hw2L_pos

/-- **Theorem 67.2 (`invented_passive_series_capacitor_single_frequency_inductance_cancellation_only`)**:
    **Dual Passive Single-Frequency Series Reactance Cancellation Barrier**:
    Tuning a parasitic series inductor `L_par > 0` (`X_L(w) = w * L_par`) with ANY passive series
    capacitor `C_s > 0` (`X_C(w) = -(1 / (w * C_s))`) cancels total series reactance
    `X_L(w) + X_C(w) = 0` at `w ≠ 0` **if and only if** `sq w = 1 / (C_s * L_par)`, leaving
    strictly nonzero residual reactance at every frequency `sq w2 ≠ sq w1`. -/
theorem invented_passive_series_capacitor_single_frequency_inductance_cancellation_only
    {L_par C_s : F} (hL : (0 : F) < L_par) (hC : (0 : F) < C_s) :
    let w_res_sq := (1 : F) / (C_s * L_par)
    (∀ w : F, w ≠ 0 →
      (m67_passiveSeriesReactance L_par C_s w = 0 ↔ sq w = w_res_sq)) ∧
    (∀ w1 w2 : F, w1 ≠ 0 → w2 ≠ 0 →
      m67_passiveSeriesReactance L_par C_s w1 = 0 →
      sq w2 ≠ sq w1 →
      m67_passiveSeriesReactance L_par C_s w2 ≠ 0) := by
  have h_dual := invented_passive_inductor_single_frequency_cancellation_only
    (C_par := L_par) (L_p := C_s) hL hC
  exact ⟨h_dual.1, h_dual.2.1⟩


/-! ### Part 3: Cross-Coupled Linvill Negative-Impedance Converter (`NIC`) Synthesis (`Theorems 67.3 & 67.4`) -/

/-- Operational 2-port constitutive structure of a balanced cross-coupled differential Linvill
    Negative-Impedance Converter (`NIC`) transistor bridge:
    - Voltage-tracking buffer gain `k_nic > 0`: `v_ref = k_nic * v_port`,
    - Cross-coupled collector/drain current-inversion mirror gain `m_nic > 0`: `i_port = -(m_nic * i_ref)`. -/
structure m67_LinvillCrossCoupledNIC (F : Type u) [OrderedField F] where
  k_nic : F
  m_nic : F
  hk_pos : (0 : F) < k_nic
  hm_pos : (0 : F) < m_nic

/-- Effective negative-capacitance magnitude synthesized by loading `nic` with physical `C_ref > 0`:
    `C_NF = (k_nic * m_nic) * C_ref`. -/
def m67_nicSynthesizedCapMag (nic : m67_LinvillCrossCoupledNIC F) (C_ref : F) : F :=
  (nic.k_nic * nic.m_nic) * C_ref

/-- Effective negative-inductance magnitude synthesized by loading `nic` with physical `L_ref > 0`:
    `L_NF = L_ref / (k_nic * m_nic)`. -/
def m67_nicSynthesizedIndMag (nic : m67_LinvillCrossCoupledNIC F) (L_ref : F) : F :=
  L_ref / (nic.k_nic * nic.m_nic)

/-- **Theorem 67.3 (`invented_linvill_crosscoupled_nic_synthesizes_negative_capacitance_and_inductance`)**:
    **Constructive Cross-Coupled Linvill-NIC Synthesis of Broadband Negative Capacitance & Inductance**:
    Loading a balanced cross-coupled Linvill NIC (`v_ref = k_nic * v_port`, `i_port = -(m_nic * i_ref)`,
    `k_nic > 0`, `m_nic > 0`) with physical passive storage elements (`C_ref > 0`, `L_ref > 0`):
    1. **Exact Negative Differential Capacitance (`-C_NF < 0`) Across Every Waveform & Frequency**:
       For EVERY implicit-midpoint voltage transition `(v0, v1)` over ANY step `dt`, when the physical
       reference capacitor obeys `i_ref = (C_ref * (v_ref1 - v_ref0)) / dt` with
       `v_ref1 = k_nic * v1`, `v_ref0 = k_nic * v0`, the input port current satisfies
       `i_port = ((-C_NF) * (v1 - v0)) / dt` and frequency-domain susceptance
       `B_port(w) = (-C_NF) * w` with `C_NF = (k_nic * m_nic) * C_ref > 0` (`-C_NF < 0`)!
    2. **Exact Negative Differential Inductance (`-L_NF < 0`) Across Every Waveform & Frequency**:
       When loaded with a physical inductor obeying `v_ref_mid = (L_ref * (i_ref1 - i_ref0)) / dt`
       with `v_ref_mid = k_nic * v_port_mid`, `i_port1 = -(m_nic * i_ref1)`, `i_port0 = -(m_nic * i_ref0)`
       (`dt ≠ 0`), the driving-point midpoint voltage satisfies
       `v_port_mid = ((-L_NF) * (i_port1 - i_port0)) / dt` and frequency-domain reactance
       `X_port(w) = (-L_NF) * w` with `L_NF = L_ref / (k_nic * m_nic) > 0` (`-L_NF < 0`)! -/
theorem invented_linvill_crosscoupled_nic_synthesizes_negative_capacitance_and_inductance
    (nic : m67_LinvillCrossCoupledNIC F)
    {C_ref L_ref : F} (hC_ref : (0 : F) < C_ref) (hL_ref : (0 : F) < L_ref) :
    let C_NF := m67_nicSynthesizedCapMag nic C_ref
    let L_NF := m67_nicSynthesizedIndMag nic L_ref
    (0 : F) < C_NF ∧
    -C_NF < 0 ∧
    (0 : F) < L_NF ∧
    -L_NF < 0 ∧
    (∀ v0 v1 dt : F,
      let v_ref0 := nic.k_nic * v0
      let v_ref1 := nic.k_nic * v1
      let i_ref := (C_ref * (v_ref1 - v_ref0)) / dt
      let i_port := -(nic.m_nic * i_ref)
      i_port = ((-C_NF) * (v1 - v0)) / dt) ∧
    (∀ w : F,
      -(nic.m_nic * (w * C_ref * nic.k_nic)) = (-C_NF) * w) ∧
    (∀ i_ref0 i_ref1 v_port_mid dt : F, dt ≠ 0 →
      nic.k_nic * v_port_mid = (L_ref * (i_ref1 - i_ref0)) / dt →
      let i_port0 := -(nic.m_nic * i_ref0)
      let i_port1 := -(nic.m_nic * i_ref1)
      v_port_mid = ((-L_NF) * (i_port1 - i_port0)) / dt) ∧
    (∀ w : F,
      -((w * L_ref) / (nic.k_nic * nic.m_nic)) = (-L_NF) * w) := by
  have hkm_pos : (0 : F) < nic.k_nic * nic.m_nic :=
    OrderedField.mul_pos nic.hk_pos nic.hm_pos
  have hC_NF_pos : (0 : F) < m67_nicSynthesizedCapMag nic C_ref :=
    OrderedField.mul_pos hkm_pos hC_ref
  have hL_NF_pos : (0 : F) < m67_nicSynthesizedIndMag nic L_ref :=
    div_pos hL_ref hkm_pos
  refine ⟨hC_NF_pos, m67_neg_lt_zero_of_pos hC_NF_pos,
          hL_NF_pos, m67_neg_lt_zero_of_pos hL_NF_pos, ?_, ?_, ?_, ?_⟩
  · intro v0 v1 dt
    dsimp only
    unfold m67_nicSynthesizedCapMag
    rw [← mul_sub nic.k_nic v1 v0, ← m67_mul_div_assoc nic.m_nic,
        ← m67_neg_div]
    have h_num :
        -(nic.m_nic * (C_ref * (nic.k_nic * (v1 - v0)))) =
          (-((nic.k_nic * nic.m_nic) * C_ref)) * (v1 - v0) := by
      have h_inner :
          nic.m_nic * (C_ref * (nic.k_nic * (v1 - v0))) =
            ((nic.k_nic * nic.m_nic) * C_ref) * (v1 - v0) := by
        calc nic.m_nic * (C_ref * (nic.k_nic * (v1 - v0)))
          _ = (nic.m_nic * C_ref) * (nic.k_nic * (v1 - v0)) :=
              (mul_assoc nic.m_nic C_ref _).symm
          _ = ((nic.m_nic * C_ref) * nic.k_nic) * (v1 - v0) :=
              (mul_assoc (nic.m_nic * C_ref) nic.k_nic (v1 - v0)).symm
          _ = (nic.k_nic * (nic.m_nic * C_ref)) * (v1 - v0) := by
              rw [mul_comm (nic.m_nic * C_ref) nic.k_nic]
          _ = ((nic.k_nic * nic.m_nic) * C_ref) * (v1 - v0) := by
              rw [mul_assoc nic.k_nic nic.m_nic C_ref]
      rw [h_inner, neg_mul]
    rw [h_num]
  · intro w
    unfold m67_nicSynthesizedCapMag
    have h_inner :
        nic.m_nic * (w * C_ref * nic.k_nic) =
          ((nic.k_nic * nic.m_nic) * C_ref) * w := by
      calc nic.m_nic * (w * C_ref * nic.k_nic)
        _ = nic.m_nic * (nic.k_nic * (w * C_ref)) := by
            rw [mul_comm (w * C_ref) nic.k_nic]
        _ = (nic.m_nic * nic.k_nic) * (C_ref * w) := by
            rw [← mul_assoc nic.m_nic nic.k_nic (w * C_ref), mul_comm w C_ref]
        _ = ((nic.k_nic * nic.m_nic) * C_ref) * w := by
            rw [mul_comm nic.m_nic nic.k_nic, mul_assoc (nic.k_nic * nic.m_nic) C_ref w]
    rw [h_inner, neg_mul]
  · intro i_ref0 i_ref1 v_port_mid dt hdt h_faraday
    dsimp only
    unfold m67_nicSynthesizedIndMag
    have hk_ne : nic.k_nic ≠ 0 := ne_of_gt nic.hk_pos
    have hm_ne : nic.m_nic ≠ 0 := ne_of_gt nic.hm_pos
    have hkm_ne : nic.k_nic * nic.m_nic ≠ 0 := mul_ne_zero hk_ne hm_ne
    have h_idiff :
        (-(nic.m_nic * i_ref1)) - (-(nic.m_nic * i_ref0)) =
          -(nic.m_nic * (i_ref1 - i_ref0)) := by
      calc (-(nic.m_nic * i_ref1)) - (-(nic.m_nic * i_ref0))
        _ = (-(nic.m_nic * i_ref1)) + (nic.m_nic * i_ref0) := by
            rw [sub_eq_add_neg, neg_neg]
        _ = nic.m_nic * i_ref0 - nic.m_nic * i_ref1 := by
            rw [add_comm, ← sub_eq_add_neg]
        _ = nic.m_nic * (i_ref0 - i_ref1) := (mul_sub _ _ _).symm
        _ = nic.m_nic * (-(i_ref1 - i_ref0)) := by rw [← neg_sub i_ref1 i_ref0]
        _ = -(nic.m_nic * (i_ref1 - i_ref0)) := mul_neg _ _
    rw [h_idiff, neg_mul_neg]
    apply eq_of_mul_right_cancel hk_ne
    apply eq_of_mul_right_cancel hdt
    have h_lhs : (v_port_mid * nic.k_nic) * dt = L_ref * (i_ref1 - i_ref0) := by
      rw [mul_comm v_port_mid nic.k_nic, h_faraday, div_mul_cancel _ hdt]
    have h_rhs :
        ((((L_ref / (nic.k_nic * nic.m_nic)) * (nic.m_nic * (i_ref1 - i_ref0))) / dt) *
          nic.k_nic) * dt = L_ref * (i_ref1 - i_ref0) := by
      calc ((((L_ref / (nic.k_nic * nic.m_nic)) * (nic.m_nic * (i_ref1 - i_ref0))) / dt) *
              nic.k_nic) * dt
        _ = (((L_ref / (nic.k_nic * nic.m_nic)) * (nic.m_nic * (i_ref1 - i_ref0))) / dt * dt) *
              nic.k_nic := by
            rw [mul_assoc _ nic.k_nic dt, mul_comm nic.k_nic dt, ← mul_assoc]
        _ = ((L_ref / (nic.k_nic * nic.m_nic)) * (nic.m_nic * (i_ref1 - i_ref0))) * nic.k_nic := by
            rw [div_mul_cancel _ hdt]
        _ = ((L_ref / (nic.k_nic * nic.m_nic)) * (nic.k_nic * nic.m_nic)) * (i_ref1 - i_ref0) := by
            calc ((L_ref / (nic.k_nic * nic.m_nic)) * (nic.m_nic * (i_ref1 - i_ref0))) * nic.k_nic
              _ = (L_ref / (nic.k_nic * nic.m_nic)) * ((nic.m_nic * (i_ref1 - i_ref0)) * nic.k_nic) :=
                  mul_assoc _ _ _
              _ = (L_ref / (nic.k_nic * nic.m_nic)) * (nic.k_nic * (nic.m_nic * (i_ref1 - i_ref0))) := by
                  rw [mul_comm (nic.m_nic * (i_ref1 - i_ref0)) nic.k_nic]
              _ = (L_ref / (nic.k_nic * nic.m_nic)) * ((nic.k_nic * nic.m_nic) * (i_ref1 - i_ref0)) := by
                  rw [← mul_assoc nic.k_nic nic.m_nic (i_ref1 - i_ref0)]
              _ = ((L_ref / (nic.k_nic * nic.m_nic)) * (nic.k_nic * nic.m_nic)) * (i_ref1 - i_ref0) :=
                  (mul_assoc _ _ _).symm
        _ = L_ref * (i_ref1 - i_ref0) := by
            rw [div_mul_cancel L_ref hkm_ne]
    exact h_lhs.trans h_rhs.symm
  · intro w
    unfold m67_nicSynthesizedIndMag
    calc -((w * L_ref) / (nic.k_nic * nic.m_nic))
      _ = -((L_ref * w) / (nic.k_nic * nic.m_nic)) := by rw [mul_comm w L_ref]
      _ = -((L_ref * inv (nic.k_nic * nic.m_nic)) * w) := by
          rw [div_eq_mul_inv (L_ref * w), mul_assoc L_ref w (inv (nic.k_nic * nic.m_nic)),
              mul_comm w (inv (nic.k_nic * nic.m_nic)), ← mul_assoc]
      _ = -((L_ref / (nic.k_nic * nic.m_nic)) * w) := by rw [← div_eq_mul_inv]
      _ = (-(L_ref / (nic.k_nic * nic.m_nic))) * w := (neg_mul _ w).symm

/-- **Theorem 67.4 (`invented_linvill_nic_internal_rail_power_extraction_exact`)**:
    **Microscopic Internal Reference-Capacitor vs. DC-Supply-Rail Energy Accounting**:
    Inside the physical cross-coupled Linvill NIC bridge loaded with `C_ref > 0`:
    1. The physical internal reference capacitor stores strictly non-negative electrostatic energy
       `E_ref(v) = (C_ref * sq (k_nic * v)) / 2 ≥ 0` at every voltage `v`,
    2. Over any implicit-midpoint step `(v0, v1)` (`dt ≠ 0`), external work entering the NIC port is
       `W_port_in = dt * (v_mid * i_port) = -((C_NF * sq v1) / 2 - (C_NF * sq v0) / 2)`
       (so the NIC **delivers** work `W_NIC_out = (C_NF * sq v1) / 2 - (C_NF * sq v0) / 2` into the external node!),
    3. Simultaneously charging the physical internal capacitor `E_ref(v1) - E_ref(v0)` and pumping
       `W_NIC_out` out the port requires exact active transistor DC-rail work
       `W_rail_total = (E_ref(v1) - E_ref(v0)) + W_NIC_out = (((sq nic.k_nic + nic.k_nic * nic.m_nic) * C_ref) * sq v1) / 2 - (((sq nic.k_nic + nic.k_nic * nic.m_nic) * C_ref) * sq v0) / 2`
       (equal to `2 * ΔE_ref` for a unity-gain `k_nic = m_nic = 1` transistor bridge!). -/
theorem invented_linvill_nic_internal_rail_power_extraction_exact
    (nic : m67_LinvillCrossCoupledNIC F)
    {C_ref : F} (hC_ref : (0 : F) < C_ref)
    (v0 v1 dt : F) (hdt : dt ≠ 0) :
    let C_NF := m67_nicSynthesizedCapMag nic C_ref
    let v_mid := (v1 + v0) / 2
    let i_port := ((-C_NF) * (v1 - v0)) / dt
    let E_ref0 := (C_ref * sq (nic.k_nic * v0)) / 2
    let E_ref1 := (C_ref * sq (nic.k_nic * v1)) / 2
    let W_port_in := dt * (v_mid * i_port)
    let W_NIC_out := -W_port_in
    let C_rail := (sq nic.k_nic + nic.k_nic * nic.m_nic) * C_ref
    (0 : F) ≤ E_ref1 ∧
    W_NIC_out = (C_NF * sq v1) / 2 - (C_NF * sq v0) / 2 ∧
    (E_ref1 - E_ref0) + W_NIC_out =
      (C_rail * sq v1) / 2 - (C_rail * sq v0) / 2 := by
  have hE_nn : (0 : F) ≤ (C_ref * sq (nic.k_nic * v1)) / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (le_of_lt hC_ref) (sq_nonneg (nic.k_nic * v1)))
      (le_of_lt (inv_pos two_pos))
  have h_port :
      -(dt * (((v1 + v0) / 2) * (((-(m67_nicSynthesizedCapMag nic C_ref)) * (v1 - v0)) / dt))) =
        (m67_nicSynthesizedCapMag nic C_ref * sq v1) / 2 -
          (m67_nicSynthesizedCapMag nic C_ref * sq v0) / 2 := by
    have h1 :
        dt * (((v1 + v0) / 2) * (((-(m67_nicSynthesizedCapMag nic C_ref)) * (v1 - v0)) / dt)) =
          (-(m67_nicSynthesizedCapMag nic C_ref)) * (v1 - v0) * ((v1 + v0) / 2) := by
      calc dt * (((v1 + v0) / 2) * (((-(m67_nicSynthesizedCapMag nic C_ref)) * (v1 - v0)) / dt))
        _ = ((v1 + v0) / 2) * (dt * (((-(m67_nicSynthesizedCapMag nic C_ref)) * (v1 - v0)) / dt)) := by
            rw [← mul_assoc dt, mul_comm dt ((v1 + v0) / 2), mul_assoc ((v1 + v0) / 2)]
        _ = ((v1 + v0) / 2) * ((-(m67_nicSynthesizedCapMag nic C_ref)) * (v1 - v0)) := by
            rw [mul_div_cancel_left _ hdt]
        _ = (-(m67_nicSynthesizedCapMag nic C_ref)) * (v1 - v0) * ((v1 + v0) / 2) :=
            mul_comm _ _
    rw [h1, neg_mul (m67_nicSynthesizedCapMag nic C_ref) (v1 - v0),
        neg_mul, neg_neg, ← midpoint_quadratic_diff]
  refine ⟨hE_nn, h_port, ?_⟩
  dsimp only
  rw [h_port]
  have h_e1 : C_ref * sq (nic.k_nic * v1) = (sq nic.k_nic * C_ref) * sq v1 := by
    rw [m67_sq_mul, ← mul_assoc C_ref (sq nic.k_nic) (sq v1), mul_comm C_ref (sq nic.k_nic)]
  have h_e0 : C_ref * sq (nic.k_nic * v0) = (sq nic.k_nic * C_ref) * sq v0 := by
    rw [m67_sq_mul, ← mul_assoc C_ref (sq nic.k_nic) (sq v0), mul_comm C_ref (sq nic.k_nic)]
  rw [h_e1, h_e0,
      midpoint_quadratic_diff (sq nic.k_nic * C_ref) v1 v0,
      midpoint_quadratic_diff (m67_nicSynthesizedCapMag nic C_ref) v1 v0,
      midpoint_quadratic_diff ((sq nic.k_nic + nic.k_nic * nic.m_nic) * C_ref) v1 v0]
  unfold m67_nicSynthesizedCapMag
  rw [← add_mul, ← add_mul, ← add_mul]


/-! ### Part 4: All-Waveform Broadband Parasitic Capacitance Erasure & First-Law Accounting (`Theorem 67.5`) -/

/-- **Theorem 67.5 (`invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure`)**:
    **All-Waveform Broadband Parasitic Capacitance Erasure, Exact First-Law DC-Rail Conservation,
    & Arbitrary Bandwidth Multiplication**:
    Shunting a noisy/capacitive front-end `(G_load > 0, C_par > 0)` with an active Linvill-NIC
    negative capacitor `-C_NF` (`i_ext = G_load * v_mid + (C_par * (v1 - v0)) / dt + ((-C_NF) * (v1 - v0)) / dt`,
    `v_mid = (v1 + v0) / 2`, `dt > 0`):
    1. **All-Waveform Constitutive Reduction**: Across EVERY discrete trajectory `(v0, v1, dt)`,
       `i_ext = G_load * v_mid + ((C_par - C_NF) * (v1 - v0)) / dt` (and at `C_NF = C_par`,
       `i_ext = G_load * v_mid`, erasing reactive lag identically across ALL waveforms!),
    2. **Exact First-Law Energy Balance with Active NIC DC Bias Supply Work (Zero Perpetual Motion)**:
       With external port work `W_ext = dt * (v_mid * i_ext)`, active NIC DC supply rail work
       `W_NIC_DC = (C_NF * sq v1) / 2 - (C_NF * sq v0) / 2`, parasitic stored energy change
       `ΔE_par = (C_par * sq v1) / 2 - (C_par * sq v0) / 2`, effective net stored energy change
       `ΔE_eff = ((C_par - C_NF) * sq v1) / 2 - ((C_par - C_NF) * sq v0) / 2`, and Joule heat
       `Q_Joule = dt * (G_load * sq v_mid) ≥ 0`:
       `W_ext + W_NIC_DC = ΔE_par + Q_Joule` AND `W_ext = ΔE_eff + Q_Joule`,
    3. **Arbitrary Lyapunov-Safe Bandwidth Multiplication (`C_par / (C_par - C_NF) > M`)**:
       For ANY positive target factor `M > 0`, tuning `C_NF = C_par - C_par / (M + 1)` guarantees
       `0 < C_NF`, `C_NF < C_par` (strictly inside the positive net-capacitance stability margin!),
       and exact bandwidth multiplication `C_par / (C_par - C_NF) = M + 1 > M`! -/
theorem invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure
    {G_load C_par C_NF : F}
    (hG : (0 : F) < G_load) (hC_par : (0 : F) < C_par) :
    (∀ v0 v1 dt : F,
      let v_mid := (v1 + v0) / 2
      let i_ext := G_load * v_mid + (C_par * (v1 - v0)) / dt + ((-C_NF) * (v1 - v0)) / dt
      i_ext = G_load * v_mid + ((C_par - C_NF) * (v1 - v0)) / dt) ∧
    (∀ v0 v1 dt : F, (0 : F) < dt →
      let v_mid := (v1 + v0) / 2
      let i_ext := G_load * v_mid + (C_par * (v1 - v0)) / dt + ((-C_NF) * (v1 - v0)) / dt
      let W_ext := dt * (v_mid * i_ext)
      let W_NIC_DC := (C_NF * sq v1) / 2 - (C_NF * sq v0) / 2
      let dE_par := (C_par * sq v1) / 2 - (C_par * sq v0) / 2
      let dE_eff := ((C_par - C_NF) * sq v1) / 2 - ((C_par - C_NF) * sq v0) / 2
      let Q_Joule := dt * (G_load * sq v_mid)
      (0 : F) ≤ Q_Joule ∧
      W_ext + W_NIC_DC = dE_par + Q_Joule ∧
      W_ext = dE_eff + Q_Joule) ∧
    (∀ M : F, (0 : F) < M →
      let C_NF_tune := C_par - C_par / (M + 1)
      (0 : F) < C_NF_tune ∧
      C_NF_tune < C_par ∧
      C_par / (C_par - C_NF_tune) = M + 1 ∧
      M < C_par / (C_par - C_NF_tune)) := by
  have h_red : ∀ v0 v1 dt : F,
      G_load * ((v1 + v0) / 2) + (C_par * (v1 - v0)) / dt + ((-C_NF) * (v1 - v0)) / dt =
        G_load * ((v1 + v0) / 2) + ((C_par - C_NF) * (v1 - v0)) / dt := by
    intro v0 v1 dt
    rw [add_assoc, m67_add_div, ← add_mul, ← sub_eq_add_neg]
  refine ⟨h_red, ?_, ?_⟩
  · intro v0 v1 dt hdt
    have hdt_ne : dt ≠ 0 := ne_of_gt hdt
    let v_mid := (v1 + v0) / 2
    have hQ_nn : (0 : F) ≤ dt * (G_load * sq v_mid) :=
      mul_nonneg (le_of_lt hdt) (mul_nonneg (le_of_lt hG) (sq_nonneg v_mid))
    have h_wext :
        dt * (v_mid * (G_load * v_mid + (C_par * (v1 - v0)) / dt + ((-C_NF) * (v1 - v0)) / dt)) =
          (((C_par - C_NF) * sq v1) / 2 - ((C_par - C_NF) * sq v0) / 2) +
            dt * (G_load * sq v_mid) := by
      rw [h_red v0 v1 dt, mul_add v_mid, mul_add dt]
      have h_j : dt * (v_mid * (G_load * v_mid)) = dt * (G_load * sq v_mid) := by
        unfold sq
        rw [← mul_assoc v_mid G_load v_mid, mul_comm v_mid G_load, mul_assoc G_load v_mid v_mid]
      have h_c :
          dt * (v_mid * (((C_par - C_NF) * (v1 - v0)) / dt)) =
            ((C_par - C_NF) * sq v1) / 2 - ((C_par - C_NF) * sq v0) / 2 := by
        calc dt * (v_mid * (((C_par - C_NF) * (v1 - v0)) / dt))
          _ = v_mid * (dt * (((C_par - C_NF) * (v1 - v0)) / dt)) := by
              rw [← mul_assoc dt, mul_comm dt v_mid, mul_assoc v_mid]
          _ = v_mid * ((C_par - C_NF) * (v1 - v0)) := by
              rw [mul_div_cancel_left _ hdt_ne]
          _ = (C_par - C_NF) * (v1 - v0) * v_mid := mul_comm _ _
          _ = ((C_par - C_NF) * sq v1) / 2 - ((C_par - C_NF) * sq v0) / 2 :=
              (midpoint_quadratic_diff (C_par - C_NF) v1 v0).symm
      rw [h_j, h_c, add_comm]
    have h_fl :
        ((((C_par - C_NF) * sq v1) / 2 - ((C_par - C_NF) * sq v0) / 2) +
          dt * (G_load * sq v_mid)) +
          ((C_NF * sq v1) / 2 - (C_NF * sq v0) / 2) =
          ((C_par * sq v1) / 2 - (C_par * sq v0) / 2) + dt * (G_load * sq v_mid) := by
      rw [midpoint_quadratic_diff (C_par - C_NF) v1 v0,
          midpoint_quadratic_diff C_NF v1 v0,
          midpoint_quadratic_diff C_par v1 v0]
      have h_sum_cap :
          (C_par - C_NF) * (v1 - v0) * v_mid + C_NF * (v1 - v0) * v_mid =
            C_par * (v1 - v0) * v_mid := by
        rw [← add_mul, ← add_mul, sub_add_cancel]
      calc ((C_par - C_NF) * (v1 - v0) * v_mid + dt * (G_load * sq v_mid)) +
             C_NF * (v1 - v0) * v_mid
        _ = ((C_par - C_NF) * (v1 - v0) * v_mid + C_NF * (v1 - v0) * v_mid) +
              dt * (G_load * sq v_mid) := by
            rw [add_assoc, add_comm (dt * (G_load * sq v_mid)) (C_NF * (v1 - v0) * v_mid),
                ← add_assoc]
        _ = C_par * (v1 - v0) * v_mid + dt * (G_load * sq v_mid) := by
            rw [h_sum_cap]
    refine ⟨hQ_nn, ?_, h_wext⟩
    dsimp only
    rw [h_wext]
    exact h_fl
  · intro M hM
    dsimp only
    have hM1_pos : (0 : F) < M + 1 := add_pos hM OrderedField.zero_lt_one
    have hM1_ne : M + 1 ≠ 0 := ne_of_gt hM1_pos
    have hC_ne : C_par ≠ 0 := ne_of_gt hC_par
    have h_diff : C_par - (C_par - C_par / (M + 1)) = C_par / (M + 1) :=
      m67_sub_sub_self C_par (C_par / (M + 1))
    have h_tune_formula : C_par - C_par / (M + 1) = (C_par * M) / (M + 1) := by
      have h_c : C_par = (C_par * (M + 1)) / (M + 1) :=
        (mul_div_cancel_right C_par hM1_ne).symm
      calc C_par - C_par / (M + 1)
        _ = (C_par * (M + 1)) / (M + 1) - (C_par * 1) / (M + 1) := by
            rw [← h_c, mul_one C_par]
        _ = (C_par * (M + 1) - C_par * 1) / (M + 1) := m67_sub_div _ _ _
        _ = (C_par * M) / (M + 1) := by
            rw [mul_add C_par M 1, add_sub_cancel]
    have h_tune_pos : (0 : F) < C_par - C_par / (M + 1) := by
      rw [h_tune_formula]
      exact div_pos (OrderedField.mul_pos hC_par hM) hM1_pos
    have h_tune_lt : C_par - C_par / (M + 1) < C_par := by
      apply lt_of_sub_pos
      rw [h_diff]
      exact div_pos hC_par hM1_pos
    have h_bw_eq : C_par / (C_par - (C_par - C_par / (M + 1))) = M + 1 := by
      rw [h_diff]
      exact m67_div_div_cancel_left hC_ne hM1_ne
    have h_M_lt : M < C_par / (C_par - (C_par - C_par / (M + 1))) := by
      rw [h_bw_eq]
      have h1 : M + (0 : F) < M + 1 :=
        OrderedField.add_lt_add_left OrderedField.zero_lt_one M
      rw [add_zero] at h1
      exact h1
    exact ⟨h_tune_pos, h_tune_lt, h_bw_eq, h_M_lt⟩


/-! ### Part 5: Complete Open-Circuit vs. Short-Circuit Non-Foster Lyapunov Stability Dichotomy (`Theorems 67.6, 67.7 & 67.8`) -/

/-- Universal implicit-midpoint 1st-order relaxation identity and strict stability dichotomy
    for any autonomous balance `D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0`
    with `dt > 0`, `D_loss > 0`, `x0 ≠ 0`. -/
theorem m67_implicit_midpoint_relaxation_dichotomy
    {D_loss M_eff dt x0 : F}
    (hD : (0 : F) < D_loss) (hdt : (0 : F) < dt) (hx0 : x0 ≠ 0) :
    ((0 : F) < M_eff →
      (0 : F) < 2 * M_eff + dt * D_loss ∧
      let x1 := ((2 * M_eff - dt * D_loss) / (2 * M_eff + dt * D_loss)) * x0
      D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0 ∧
      sq x1 < sq x0) ∧
    (∀ x1 : F,
      D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0 →
      M_eff * (sq x0 - sq x1) = 2 * (dt * (D_loss * sq ((x1 + x0) / 2))) ∧
      (sq x1 < sq x0 ↔ (0 : F) < M_eff) ∧
      (sq x0 < sq x1 ↔ M_eff < 0) ∧
      (sq x1 = sq x0 ↔ M_eff = 0)) := by
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h_energy : ∀ x1 : F,
      D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0 →
      M_eff * (sq x0 - sq x1) = 2 * (dt * (D_loss * sq ((x1 + x0) / 2))) := by
    intro x1 heq
    let x_mid := (x1 + x0) / 2
    have h_step : M_eff * (x1 - x0) = -(dt * (D_loss * x_mid)) := by
      have hm : (D_loss * x_mid + (M_eff * (x1 - x0)) / dt) * dt = 0 := by
        rw [heq, zero_mul]
      rw [add_mul, div_mul_cancel _ hdt_ne, mul_comm (D_loss * x_mid) dt] at hm
      exact eq_neg_of_add_eq_zero hm
    have h_quad := midpoint_quadratic_diff M_eff x1 x0
    rw [h_step] at h_quad
    have h_rhs : (-(dt * (D_loss * x_mid))) * x_mid = -(dt * (D_loss * sq x_mid)) := by
      unfold sq
      rw [neg_mul, mul_assoc dt (D_loss * x_mid) x_mid, mul_assoc D_loss x_mid x_mid]
    rw [h_rhs] at h_quad
    have h_mul2 :
        ((M_eff * sq x1) / 2 - (M_eff * sq x0) / 2) * 2 =
          (-(dt * (D_loss * sq x_mid))) * 2 :=
      congrArg (fun z => z * 2) h_quad
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
        ← mul_sub M_eff (sq x1) (sq x0), neg_mul, mul_comm (dt * (D_loss * sq x_mid)) 2] at h_mul2
    have h_neg :
        -(M_eff * (sq x1 - sq x0)) = -(-(2 * (dt * (D_loss * sq x_mid)))) :=
      congrArg (fun z => -z) h_mul2
    rw [neg_neg, ← mul_neg M_eff (sq x1 - sq x0), neg_sub] at h_neg
    exact h_neg
  have h_mid_ne : ∀ x1 : F,
      D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0 →
      M_eff ≠ 0 →
      (x1 + x0) / 2 ≠ 0 := by
    intro x1 heq hM_ne hmid0
    rw [hmid0, mul_zero, zero_add] at heq
    have hm1 : M_eff * (x1 - x0) = 0 := by
      have hm : ((M_eff * (x1 - x0)) / dt) * dt = (0 : F) * dt :=
        congrArg (fun z => z * dt) heq
      rw [div_mul_cancel _ hdt_ne, zero_mul] at hm
      exact hm
    have hsum0 : x1 + x0 = 0 := by
      have hm : ((x1 + x0) / 2) * 2 = (0 : F) * 2 :=
        congrArg (fun z => z * 2) hmid0
      rw [div_mul_cancel _ two_ne_zero, zero_mul] at hm
      exact hm
    have hx1_eq : x1 = -x0 := by
      rw [add_comm] at hsum0
      exact eq_neg_of_add_eq_zero hsum0
    rw [hx1_eq, sub_eq_add_neg, ← neg_add, ← m67_two_mul x0] at hm1
    have h2x0_ne : -(2 * x0) ≠ 0 := m67_neg_ne_zero (mul_ne_zero two_ne_zero hx0)
    exact mul_ne_zero hM_ne h2x0_ne hm1
  have h_cayley : ∀ (h_den : 2 * M_eff + dt * D_loss ≠ 0),
      let x1 := ((2 * M_eff - dt * D_loss) / (2 * M_eff + dt * D_loss)) * x0
      D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0 := by
    intro h_den
    let den := 2 * M_eff + dt * D_loss
    let x1 := ((2 * M_eff - dt * D_loss) / den) * x0
    have hx1_den : x1 * den = (2 * M_eff - dt * D_loss) * x0 := by
      dsimp only [x1]
      rw [mul_assoc, mul_comm x0 den, ← mul_assoc, div_mul_cancel _ h_den]
    have hx0_den : x0 * den = (2 * M_eff + dt * D_loss) * x0 := mul_comm x0 den
    have h_sum_den : (x1 + x0) * den = (2 * (2 * M_eff)) * x0 := by
      rw [add_mul, hx1_den, hx0_den, ← add_mul]
      have h_alg : (2 * M_eff - dt * D_loss) + (2 * M_eff + dt * D_loss) = 2 * (2 * M_eff) := by
        calc (2 * M_eff - dt * D_loss) + (2 * M_eff + dt * D_loss)
          _ = ((2 * M_eff) + (-(dt * D_loss))) + ((2 * M_eff) + (dt * D_loss)) := by
              rw [sub_eq_add_neg]
          _ = ((2 * M_eff) + (2 * M_eff)) + ((-(dt * D_loss)) + (dt * D_loss)) :=
              add_add_add_comm _ _ _ _
          _ = ((2 * M_eff) + (2 * M_eff)) + 0 := by rw [neg_add_cancel]
          _ = (2 * M_eff) + (2 * M_eff) := add_zero _
          _ = 2 * (2 * M_eff) := (m67_two_mul (2 * M_eff)).symm
      rw [h_alg]
    have h_diff_den : (x1 - x0) * den = (-(2 * (dt * D_loss))) * x0 := by
      rw [sub_mul, hx1_den, hx0_den, ← sub_mul]
      have h_alg : (2 * M_eff - dt * D_loss) - (2 * M_eff + dt * D_loss) = -(2 * (dt * D_loss)) := by
        calc (2 * M_eff - dt * D_loss) - (2 * M_eff + dt * D_loss)
          _ = ((2 * M_eff) + (-(dt * D_loss))) + ((-(2 * M_eff)) + (-(dt * D_loss))) := by
              rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
          _ = ((2 * M_eff) + (-(2 * M_eff))) + ((-(dt * D_loss)) + (-(dt * D_loss))) :=
              add_add_add_comm _ _ _ _
          _ = 0 + (-(dt * D_loss + dt * D_loss)) := by rw [add_neg_cancel, ← neg_add]
          _ = -(2 * (dt * D_loss)) := by rw [zero_add, ← m67_two_mul (dt * D_loss)]
      rw [h_alg]
    have h_clear_ne : (2 * dt) * den ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hdt_ne) h_den
    apply eq_of_mul_right_cancel h_clear_ne
    rw [zero_mul, add_mul]
    have h_t1 :
        (D_loss * ((x1 + x0) / 2)) * ((2 * dt) * den) =
          (2 * ((dt * D_loss) * (2 * M_eff))) * x0 := by
      calc (D_loss * ((x1 + x0) / 2)) * ((2 * dt) * den)
        _ = (D_loss * (((x1 + x0) / 2) * 2)) * (dt * den) := by
            rw [mul_assoc (2 : F) dt den,
                ← mul_assoc (D_loss * ((x1 + x0) / 2)) 2 (dt * den),
                mul_assoc D_loss ((x1 + x0) / 2) 2]
        _ = (D_loss * (x1 + x0)) * (dt * den) := by
            rw [div_mul_cancel _ two_ne_zero]
        _ = (dt * D_loss) * ((x1 + x0) * den) := by
            rw [mul_mul_mul_comm D_loss (x1 + x0) dt den, mul_comm D_loss dt]
        _ = (dt * D_loss) * ((2 * (2 * M_eff)) * x0) := by rw [h_sum_den]
        _ = (2 * ((dt * D_loss) * (2 * M_eff))) * x0 := by
            rw [← mul_assoc (dt * D_loss) (2 * (2 * M_eff)) x0,
                ← mul_assoc (dt * D_loss) 2 (2 * M_eff),
                mul_comm (dt * D_loss) 2,
                mul_assoc 2 (dt * D_loss) (2 * M_eff)]
    have h_t2 :
        ((M_eff * (x1 - x0)) / dt) * ((2 * dt) * den) =
          -((2 * ((dt * D_loss) * (2 * M_eff))) * x0) := by
      calc ((M_eff * (x1 - x0)) / dt) * ((2 * dt) * den)
        _ = (((M_eff * (x1 - x0)) / dt) * dt) * (2 * den) := by
            rw [mul_comm (2 : F) dt, mul_assoc dt 2 den,
                ← mul_assoc ((M_eff * (x1 - x0)) / dt) dt (2 * den)]
        _ = (M_eff * (x1 - x0)) * (2 * den) := by
            rw [div_mul_cancel _ hdt_ne]
        _ = (2 * M_eff) * ((x1 - x0) * den) := by
            rw [mul_mul_mul_comm M_eff (x1 - x0) 2 den, mul_comm M_eff 2]
        _ = (2 * M_eff) * ((-(2 * (dt * D_loss))) * x0) := by rw [h_diff_den]
        _ = -((2 * ((dt * D_loss) * (2 * M_eff))) * x0) := by
            rw [neg_mul, mul_neg, ← mul_assoc (2 * M_eff) (2 * (dt * D_loss)) x0,
                ← mul_assoc (2 * M_eff) 2 (dt * D_loss),
                mul_comm (2 * M_eff) 2,
                mul_assoc 2 (2 * M_eff) (dt * D_loss),
                mul_comm (2 * M_eff) (dt * D_loss)]
    rw [h_t1, h_t2, add_neg_cancel]
  have h_pos_branch :
      ∀ (x1 : F),
        D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0 →
        (0 : F) < M_eff →
        sq x1 < sq x0 := by
    intro x1 heq hM_pos
    have hmid_ne := h_mid_ne x1 heq (ne_of_gt hM_pos)
    have hrhs_pos : (0 : F) < 2 * (dt * (D_loss * sq ((x1 + x0) / 2))) :=
      OrderedField.mul_pos two_pos
        (OrderedField.mul_pos hdt (OrderedField.mul_pos hD (sq_pos_of_ne_zero hmid_ne)))
    rw [← h_energy x1 heq] at hrhs_pos
    exact lt_of_sub_pos (m67_lt_of_mul_pos_left hrhs_pos hM_pos)
  have h_neg_branch :
      ∀ (x1 : F),
        D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0 →
        M_eff < 0 →
        sq x0 < sq x1 := by
    intro x1 heq hM_neg
    have hM_ne : M_eff ≠ 0 := m67_ne_of_lt hM_neg
    have hmid_ne := h_mid_ne x1 heq hM_ne
    have hrhs_pos : (0 : F) < 2 * (dt * (D_loss * sq ((x1 + x0) / 2))) :=
      OrderedField.mul_pos two_pos
        (OrderedField.mul_pos hdt (OrderedField.mul_pos hD (sq_pos_of_ne_zero hmid_ne)))
    rw [← h_energy x1 heq] at hrhs_pos
    have h_flip : (-M_eff) * (sq x1 - sq x0) = M_eff * (sq x0 - sq x1) := by
      rw [neg_mul, ← mul_neg, neg_sub]
    rw [← h_flip] at hrhs_pos
    exact lt_of_sub_pos (m67_lt_of_mul_pos_left hrhs_pos (neg_pos_of_neg hM_neg))
  have h_zero_branch :
      ∀ (x1 : F),
        D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0 →
        M_eff = 0 →
        sq x1 = sq x0 := by
    intro x1 heq hM0
    rw [hM0, zero_mul, div_eq_mul_inv 0 dt, zero_mul, add_zero] at heq
    have hmid0 : (x1 + x0) / 2 = 0 := m67_eq_zero_of_mul_pos_left hD heq
    have hsum0 : x1 + x0 = 0 := by
      have hm : ((x1 + x0) / 2) * 2 = (0 : F) * 2 :=
        congrArg (fun z => z * 2) hmid0
      rw [div_mul_cancel _ two_ne_zero, zero_mul] at hm
      exact hm
    rw [add_comm] at hsum0
    have hx1 : x1 = -x0 := eq_neg_of_add_eq_zero hsum0
    rw [hx1, m67_sq_neg]
  refine ⟨?_, ?_⟩
  · intro hM_pos
    have h_den_pos : (0 : F) < 2 * M_eff + dt * D_loss :=
      add_pos (OrderedField.mul_pos two_pos hM_pos) (OrderedField.mul_pos hdt hD)
    have h_sol := h_cayley (ne_of_gt h_den_pos)
    exact ⟨h_den_pos, h_sol, h_pos_branch _ h_sol hM_pos⟩
  · intro x1 heq
    refine ⟨h_energy x1 heq, ?_, ?_, ?_⟩
    · constructor
      · intro hlt
        cases OrderedField.lt_trichotomy 0 M_eff with
        | inl hpos => exact hpos
        | inr hrest =>
          cases hrest with
          | inl hz =>
            have heq_sq := h_zero_branch x1 heq hz.symm
            rw [heq_sq] at hlt
            exact False.elim (OrderedField.lt_irrefl (sq x0) hlt)
          | inr hneg =>
            have hgt := h_neg_branch x1 heq hneg
            exact False.elim (OrderedField.lt_irrefl (sq x1) (OrderedField.lt_trans hlt hgt))
      · exact h_pos_branch x1 heq
    · constructor
      · intro hgt
        cases OrderedField.lt_trichotomy M_eff 0 with
        | inl hneg => exact hneg
        | inr hrest =>
          cases hrest with
          | inl hz =>
            have heq_sq := h_zero_branch x1 heq hz
            rw [heq_sq] at hgt
            exact False.elim (OrderedField.lt_irrefl (sq x0) hgt)
          | inr hpos =>
            have hlt := h_pos_branch x1 heq hpos
            exact False.elim (OrderedField.lt_irrefl (sq x0) (OrderedField.lt_trans hgt hlt))
      · exact h_neg_branch x1 heq
    · constructor
      · intro heq_sq
        cases OrderedField.lt_trichotomy M_eff 0 with
        | inl hneg =>
          have hgt := h_neg_branch x1 heq hneg
          rw [heq_sq] at hgt
          exact False.elim (OrderedField.lt_irrefl (sq x0) hgt)
        | inr hrest =>
          cases hrest with
          | inl hz => exact hz
          | inr hpos =>
            have hlt := h_pos_branch x1 heq hpos
            rw [heq_sq] at hlt
            exact False.elim (OrderedField.lt_irrefl (sq x0) hlt)
      · exact h_zero_branch x1 heq

/-- **Theorem 67.6 (`invented_nonfoster_shunt_open_circuit_stability_dichotomy`)**:
    **Complete Open-Circuit Parallel Shunt Non-Foster (`-C_NF` across `(G_load, C_par)`)
    Lyapunov Stability Dichotomy**:
    For the autonomous open-circuit shunt Non-Foster node
    `G_load * ((v1 + v0) / 2) + ((C_par - C_NF) * (v1 - v0)) / dt = 0` (`G_load > 0`, `dt > 0`, `v0 ≠ 0`):
    1. **Sub-Critical Regime (`C_NF < C_par`)**: The implicit-midpoint step denominator
       `2 * (C_par - C_NF) + dt * G_load > 0` is strictly positive for ALL `dt > 0`, the unique
       update `v1 = ((2 * (C_par - C_NF) - dt * G_load) / (2 * (C_par - C_NF) + dt * G_load)) * v0`
       solves the dynamics, and voltage amplitude strictly decays (`sq v1 < sq v0`)!
    2. **Exact Necessary & Sufficient Stability & Instability Laws**: For EVERY solution `v1`:
       - `(C_par - C_NF) * (sq v0 - sq v1) = 2 * (dt * (G_load * sq ((v1 + v0) / 2)))`,
       - **`sq v1 < sq v0 ↔ C_NF < C_par`** (exponentially Lyapunov stable iff `C_NF < C_par`!),
       - **`sq v0 < sq v1 ↔ C_par < C_NF`** (strictly unstable runaway when `C_par < C_NF`!). -/
theorem invented_nonfoster_shunt_open_circuit_stability_dichotomy
    {G_load C_par C_NF dt v0 : F}
    (hG : (0 : F) < G_load) (hdt : (0 : F) < dt) (hv0 : v0 ≠ 0) :
    (C_NF < C_par →
      (0 : F) < 2 * (C_par - C_NF) + dt * G_load ∧
      let v1 := ((2 * (C_par - C_NF) - dt * G_load) / (2 * (C_par - C_NF) + dt * G_load)) * v0
      G_load * ((v1 + v0) / 2) + ((C_par - C_NF) * (v1 - v0)) / dt = 0 ∧
      sq v1 < sq v0) ∧
    (∀ v1 : F,
      G_load * ((v1 + v0) / 2) + ((C_par - C_NF) * (v1 - v0)) / dt = 0 →
      (C_par - C_NF) * (sq v0 - sq v1) = 2 * (dt * (G_load * sq ((v1 + v0) / 2))) ∧
      (sq v1 < sq v0 ↔ C_NF < C_par) ∧
      (sq v0 < sq v1 ↔ C_par < C_NF)) := by
  have h_gen := m67_implicit_midpoint_relaxation_dichotomy
    (D_loss := G_load) (M_eff := C_par - C_NF) hG hdt hv0
  have h_pos_iff : (0 : F) < C_par - C_NF ↔ C_NF < C_par :=
    ⟨lt_of_sub_pos, sub_pos_of_lt⟩
  have h_neg_iff : C_par - C_NF < 0 ↔ C_par < C_NF := by
    constructor
    · intro hneg
      have hp : (0 : F) < -(C_par - C_NF) := neg_pos_of_neg hneg
      rw [neg_sub] at hp
      exact lt_of_sub_pos hp
    · intro hlt
      have hp : (0 : F) < C_NF - C_par := sub_pos_of_lt hlt
      rw [← neg_sub C_par C_NF] at hp
      exact m67_lt_zero_of_neg_pos hp
  refine ⟨?_, ?_⟩
  · intro hlt
    exact h_gen.1 (sub_pos_of_lt hlt)
  · intro v1 heq
    have h2 := h_gen.2 v1 heq
    exact ⟨h2.1, h2.2.1.trans h_pos_iff, h2.2.2.1.trans h_neg_iff⟩

/-- **Theorem 67.7 (`invented_nonfoster_series_short_circuit_stability_dichotomy`)**:
    **Complete Short-Circuit Series Loop Non-Foster (`-L_NF` in `(R_loop, L_par, -L_NF)`)
    Lyapunov Stability Dichotomy**:
    For the shorted-port series Non-Foster loop
    `R_loop * ((i1 + i0) / 2) + ((L_par - L_NF) * (i1 - i0)) / dt = 0` (`R_loop > 0`, `dt > 0`, `i0 ≠ 0`):
    1. **Sub-Critical Regime (`L_NF < L_par`)**: Denominator `2 * (L_par - L_NF) + dt * R_loop > 0`
       is strictly positive for ALL `dt > 0`, the unique Cayley step solves the loop equation,
       and loop current strictly decays (`sq i1 < sq i0`)!
    2. **Exact Necessary & Sufficient Stability & Instability Laws**: For EVERY solution `i1`:
       - `(L_par - L_NF) * (sq i0 - sq i1) = 2 * (dt * (R_loop * sq ((i1 + i0) / 2)))`,
       - **`sq i1 < sq i0 ↔ L_NF < L_par`** (exponentially stable iff `L_NF < L_par`!),
       - **`sq i0 < sq i1 ↔ L_par < L_NF`** (strictly unstable current runaway when `L_par < L_NF`!). -/
theorem invented_nonfoster_series_short_circuit_stability_dichotomy
    {R_loop L_par L_NF dt i0 : F}
    (hR : (0 : F) < R_loop) (hdt : (0 : F) < dt) (hi0 : i0 ≠ 0) :
    (L_NF < L_par →
      (0 : F) < L_par - L_NF ∧
      (0 : F) < 2 * (L_par - L_NF) + dt * R_loop ∧
      let i1 := ((2 * (L_par - L_NF) - dt * R_loop) / (2 * (L_par - L_NF) + dt * R_loop)) * i0
      R_loop * ((i1 + i0) / 2) + ((L_par - L_NF) * (i1 - i0)) / dt = 0 ∧
      sq i1 < sq i0) ∧
    (∀ i1 : F,
      R_loop * ((i1 + i0) / 2) + ((L_par - L_NF) * (i1 - i0)) / dt = 0 →
      (L_par - L_NF) * (sq i0 - sq i1) = 2 * (dt * (R_loop * sq ((i1 + i0) / 2))) ∧
      (sq i1 < sq i0 ↔ L_NF < L_par) ∧
      (sq i0 < sq i1 ↔ L_par < L_NF)) := by
  have h := invented_nonfoster_shunt_open_circuit_stability_dichotomy (C_par := L_par) (C_NF := L_NF) hR hdt hi0
  exact ⟨fun hlt => ⟨sub_pos_of_lt hlt, h.1 hlt⟩, h.2⟩

/-- **Theorem 67.8 (`invented_ocs_vs_scs_linvill_port_orientation_paradox_resolution`)**:
    **Resolution of Stearns' Open-Circuit vs. Terminated-Port Non-Foster Stability Paradox**:
    Consider an active Non-Foster shunt module `-C_NF` with internal package/pad capacitance `C_pad > 0`
    sized so that `C_pad < C_NF < C_pad + C_ant` for its intended capacitive antenna/transducer `C_ant > 0`:
    1. **Open-Bench Instability**: When tested disconnected on an open bench (`C_total = C_pad < C_NF`),
       ANY non-singular autonomous perturbation `v0 ≠ 0` strictly grows (`sq v0 < sq v1`)!
    2. **Connected-System Unconditional Stability**: The exact same `-C_NF` module, once connected
       across the antenna/transducer (`C_total = C_pad + C_ant > C_NF`, total conductance `G_tot > 0`),
       is **unconditionally Lyapunov exponentially stable (`sq v1 < sq v0`)** for EVERY `dt > 0` and `v0 ≠ 0`! -/
theorem invented_ocs_vs_scs_linvill_port_orientation_paradox_resolution
    {G_pad G_ant C_pad C_ant C_NF dt v0 : F}
    (hG_pad : (0 : F) < G_pad) (hG_ant : (0 : F) ≤ G_ant)
    (hdt : (0 : F) < dt) (hv0 : v0 ≠ 0)
    (h_open_super : C_pad < C_NF)
    (h_closed_sub : C_NF < C_pad + C_ant) :
    (∀ v1_open : F,
      G_pad * ((v1_open + v0) / 2) + ((C_pad - C_NF) * (v1_open - v0)) / dt = 0 →
      sq v0 < sq v1_open) ∧
    ((0 : F) < 2 * ((C_pad + C_ant) - C_NF) + dt * (G_pad + G_ant) ∧
      let v1_closed :=
        ((2 * ((C_pad + C_ant) - C_NF) - dt * (G_pad + G_ant)) /
         (2 * ((C_pad + C_ant) - C_NF) + dt * (G_pad + G_ant))) * v0
      (G_pad + G_ant) * ((v1_closed + v0) / 2) +
        (((C_pad + C_ant) - C_NF) * (v1_closed - v0)) / dt = 0 ∧
      sq v1_closed < sq v0) := by
  have h_open := invented_nonfoster_shunt_open_circuit_stability_dichotomy
    (C_par := C_pad) (C_NF := C_NF) hG_pad hdt hv0
  have hG_tot : (0 : F) < G_pad + G_ant := add_pos_of_pos_of_nonneg hG_pad hG_ant
  have h_closed := invented_nonfoster_shunt_open_circuit_stability_dichotomy
    (C_par := C_pad + C_ant) (C_NF := C_NF) hG_tot hdt hv0
  refine ⟨?_, h_closed.1 h_closed_sub⟩
  intro v1_open heq
  exact (h_open.2 v1_open heq).2.2.mpr h_open_super


/-! ### Part 6: Dispersionless Broadband Negative-`L` / Negative-`C` Reactance Slope Inversion & All-Frequency Antenna Matching (`Theorems 67.9 & 67.10`) -/

/-- Series Non-Foster negative-`L` / negative-`C` reactance:
    `X_NF(w) = -(w * L_NF) + 1 / (w * C_NF)` (inverting passive `w * L - 1 / (w * C)`). -/
def m67_nonFosterSeriesReactance (L_NF C_NF w : F) : F :=
  -(w * L_NF) + (1 : F) / (w * C_NF)

/-- Exact calculus-free diagonal derivative (`dX_NF / dw`) of `m67_nonFosterSeriesReactance`:
    `dX_NF/dw(w) = -L_NF - 1 / (sq w * C_NF)`. -/
def m67_nonFosterReactanceSlope (L_NF C_NF w : F) : F :=
  -L_NF - (1 : F) / (sq w * C_NF)

/-- Exact secant factorization for `m67_nonFosterSeriesReactance`:
    `X_NF(w2) - X_NF(w1) = (w2 - w1) * (-L_NF - 1 / ((w1 * w2) * C_NF))`. -/
theorem m67_nonfoster_series_secant_diff
    {L_NF C_NF w1 w2 : F} (hC : C_NF ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) :
    m67_nonFosterSeriesReactance L_NF C_NF w2 - m67_nonFosterSeriesReactance L_NF C_NF w1 =
      (w2 - w1) * (-L_NF - (1 : F) / ((w1 * w2) * C_NF)) := by
  have hw12C : (w1 * w2) * C_NF ≠ 0 := mul_ne_zero (mul_ne_zero hw1 hw2) hC
  have hw1C : w1 * C_NF ≠ 0 := mul_ne_zero hw1 hC
  have hw2C : w2 * C_NF ≠ 0 := mul_ne_zero hw2 hC
  have h_cap :
      (1 : F) / (w2 * C_NF) - (1 : F) / (w1 * C_NF) =
        -((w2 - w1) * ((1 : F) / ((w1 * w2) * C_NF))) := by
    apply eq_of_mul_right_cancel hw12C
    have h_lhs :
        ((1 : F) / (w2 * C_NF) - (1 : F) / (w1 * C_NF)) * ((w1 * w2) * C_NF) =
          -(w2 - w1) := by
      rw [sub_mul]
      have p1 : ((1 : F) / (w2 * C_NF)) * ((w1 * w2) * C_NF) = w1 := by
        calc ((1 : F) / (w2 * C_NF)) * ((w1 * w2) * C_NF)
          _ = ((1 : F) / (w2 * C_NF)) * ((w2 * C_NF) * w1) := by
              rw [mul_comm w1 w2, mul_assoc w2 w1 C_NF, mul_comm w1 C_NF, ← mul_assoc w2 C_NF w1]
          _ = (((1 : F) / (w2 * C_NF)) * (w2 * C_NF)) * w1 := (mul_assoc _ _ _).symm
          _ = w1 := by rw [div_mul_cancel 1 hw2C, one_mul]
      have p2 : ((1 : F) / (w1 * C_NF)) * ((w1 * w2) * C_NF) = w2 := by
        calc ((1 : F) / (w1 * C_NF)) * ((w1 * w2) * C_NF)
          _ = ((1 : F) / (w1 * C_NF)) * ((w1 * C_NF) * w2) := by
              rw [mul_assoc w1 w2 C_NF, mul_comm w2 C_NF, ← mul_assoc w1 C_NF w2]
          _ = (((1 : F) / (w1 * C_NF)) * (w1 * C_NF)) * w2 := (mul_assoc _ _ _).symm
          _ = w2 := by rw [div_mul_cancel 1 hw1C, one_mul]
      rw [p1, p2, ← neg_sub w2 w1]
    have h_rhs :
        (-((w2 - w1) * ((1 : F) / ((w1 * w2) * C_NF)))) * ((w1 * w2) * C_NF) =
          -(w2 - w1) := by
      rw [neg_mul, mul_assoc (w2 - w1), div_mul_cancel 1 hw12C, mul_one]
    exact h_lhs.trans h_rhs.symm
  have h_ind : (-(w2 * L_NF)) - (-(w1 * L_NF)) = (w2 - w1) * (-L_NF) := by
    calc (-(w2 * L_NF)) - (-(w1 * L_NF))
      _ = w1 * L_NF - w2 * L_NF := by
          rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
      _ = (w1 - w2) * L_NF := (sub_mul w1 w2 L_NF).symm
      _ = (-(w2 - w1)) * L_NF := by rw [← neg_sub w2 w1]
      _ = (w2 - w1) * (-L_NF) := by rw [neg_mul, ← mul_neg]
  unfold m67_nonFosterSeriesReactance
  calc (-(w2 * L_NF) + (1 : F) / (w2 * C_NF)) - (-(w1 * L_NF) + (1 : F) / (w1 * C_NF))
    _ = ((-(w2 * L_NF)) - (-(w1 * L_NF))) + ((1 : F) / (w2 * C_NF) - (1 : F) / (w1 * C_NF)) := by
        rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
    _ = (w2 - w1) * (-L_NF) + (-((w2 - w1) * ((1 : F) / ((w1 * w2) * C_NF)))) := by
        rw [h_ind, h_cap]
    _ = (w2 - w1) * (-L_NF) - (w2 - w1) * ((1 : F) / ((w1 * w2) * C_NF)) := by
        rw [← sub_eq_add_neg]
    _ = (w2 - w1) * (-L_NF - (1 : F) / ((w1 * w2) * C_NF)) :=
        (mul_sub (w2 - w1) (-L_NF) _).symm

/-- **Theorem 67.9 (`invented_nonfoster_broadband_negative_reactance_slope_violation`)**:
    **Global Broadband Inversion of Foster's 1924 Reactance Slope Theorem (`dX_NF / dω < 0`)**:
    For an active Linvill-NIC series negative-`L` / negative-`C` branch
    `X_NF(w) = -(w * L_NF) + 1 / (w * C_NF)` with `L_NF > 0` and `C_NF > 0`:
    1. **Global Strict Negative Instantaneous Slope**: At EVERY nonzero frequency `w ≠ 0`,
       `dX_NF/dw(w) = -L_NF - 1 / (sq w * C_NF) < 0` (globally violating passive Foster `dX/dw > 0`!),
    2. **Global Strict Negative Secant Slope**: For ALL positive frequencies `0 < w1`, `0 < w2` with
       `w1 ≠ w2`, `(X_NF(w2) - X_NF(w1)) / (w2 - w1) = -L_NF - 1 / ((w1 * w2) * C_NF) < 0`,
    3. **Global Strict Downward Reactance Monotonicity**: `0 < w1 < w2 → X_NF(w2) < X_NF(w1)`. -/
theorem invented_nonfoster_broadband_negative_reactance_slope_violation
    {L_NF C_NF : F} (hL : (0 : F) < L_NF) (hC : (0 : F) < C_NF) :
    (∀ w : F, w ≠ 0 →
      m67_nonFosterReactanceSlope L_NF C_NF w < 0) ∧
    (∀ w1 w2 : F, (0 : F) < w1 → (0 : F) < w2 → w1 ≠ w2 →
      (m67_nonFosterSeriesReactance L_NF C_NF w2 -
       m67_nonFosterSeriesReactance L_NF C_NF w1) / (w2 - w1) =
        -L_NF - (1 : F) / ((w1 * w2) * C_NF) ∧
      (m67_nonFosterSeriesReactance L_NF C_NF w2 -
       m67_nonFosterSeriesReactance L_NF C_NF w1) / (w2 - w1) < 0) ∧
    (∀ w1 w2 : F, (0 : F) < w1 → w1 < w2 →
      m67_nonFosterSeriesReactance L_NF C_NF w2 <
        m67_nonFosterSeriesReactance L_NF C_NF w1) := by
  have hC_ne : C_NF ≠ 0 := ne_of_gt hC
  have h_neg_sum : ∀ {p : F}, (0 : F) < p → -L_NF - p < 0 := by
    intro p hp
    have hsum_pos : (0 : F) < L_NF + p := add_pos hL hp
    have h_eq : -L_NF - p = -(L_NF + p) := by
      rw [sub_eq_add_neg, ← neg_add]
    rw [h_eq]
    exact m67_neg_lt_zero_of_pos hsum_pos
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    unfold m67_nonFosterReactanceSlope
    have h_term : (0 : F) < (1 : F) / (sq w * C_NF) :=
      div_pos OrderedField.zero_lt_one (OrderedField.mul_pos (sq_pos_of_ne_zero hw) hC)
    exact h_neg_sum h_term
  · intro w1 w2 hw1 hw2 hne
    have hdiff_ne : w2 - w1 ≠ 0 := fun h => hne (sub_eq_zero_iff.mp h).symm
    have h_sec := m67_nonfoster_series_secant_diff (L_NF := L_NF) hC_ne (ne_of_gt hw1) (ne_of_gt hw2)
    have h_quot :
        (m67_nonFosterSeriesReactance L_NF C_NF w2 -
         m67_nonFosterSeriesReactance L_NF C_NF w1) / (w2 - w1) =
          -L_NF - (1 : F) / ((w1 * w2) * C_NF) := by
      rw [h_sec, mul_comm (w2 - w1) _, mul_div_cancel_right _ hdiff_ne]
    have h_term : (0 : F) < (1 : F) / ((w1 * w2) * C_NF) :=
      div_pos OrderedField.zero_lt_one (OrderedField.mul_pos (OrderedField.mul_pos hw1 hw2) hC)
    exact ⟨h_quot, h_quot ▸ h_neg_sum h_term⟩
  · intro w1 w2 hw1 hlt
    have hw2 : (0 : F) < w2 := OrderedField.lt_trans hw1 hlt
    have h_sec := m67_nonfoster_series_secant_diff (L_NF := L_NF) hC_ne (ne_of_gt hw1) (ne_of_gt hw2)
    have h_slope_neg : -L_NF - (1 : F) / ((w1 * w2) * C_NF) < 0 :=
      h_neg_sum (div_pos OrderedField.zero_lt_one
        (OrderedField.mul_pos (OrderedField.mul_pos hw1 hw2) hC))
    have h_prod_neg :
        (w2 - w1) * (-L_NF - (1 : F) / ((w1 * w2) * C_NF)) < 0 := by
      have hm := mul_lt_mul_of_pos_left h_slope_neg (sub_pos_of_lt hlt)
      rw [mul_zero] at hm
      exact hm
    rw [← h_sec] at h_prod_neg
    have h_pos : (0 : F) < -(m67_nonFosterSeriesReactance L_NF C_NF w2 -
                             m67_nonFosterSeriesReactance L_NF C_NF w1) :=
      neg_pos_of_neg h_prod_neg
    rw [neg_sub] at h_pos
    exact lt_of_sub_pos h_pos

/-- **Theorem 67.10 (`invented_nonfoster_broadband_antenna_reactance_exact_all_frequency_cancellation`)**:
    **Shattering the Chu-Wheeler / Foster Single-Frequency Antenna Matching Barrier**:
    Whereas ANY passive series tuner cancels an electrically small antenna's reactive impedance
    `X_ant(w) = w * L_ant - 1 / (w * C_ant)` (`L_ant > 0`, `C_ant > 0`) at **at most one positive
    frequency** (Theorem 67.2), placing an active Non-Foster series network `X_NF(w)` in series:
    1. **Exact All-Frequency Reactance Erasure**: At `L_NF = L_ant`, `C_NF = C_ant`,
       `X_ant(w) + X_NF(w) = 0` **identically at EVERY frequency `w` simultaneously**!
    2. **Lyapunov-Stabilized Sub-Critical Partial Erasure (`0 < eps < 1`)**: Choosing
       `L_NF = (1 - eps) * L_ant` and `C_NF = C_ant / (1 - eps)` preserves strictly positive net
       series inductance `L_ant - L_NF = eps * L_ant > 0` (short-circuit Lyapunov stability!) while
       shrinking antenna reactance uniformly across ALL nonzero frequencies `w ≠ 0` to
       `X_ant(w) + X_NF(w) = eps * X_ant(w)`! -/
theorem invented_nonfoster_broadband_antenna_reactance_exact_all_frequency_cancellation
    {L_ant C_ant : F} (hL : (0 : F) < L_ant) (hC : (0 : F) < C_ant) :
    (∀ w : F,
      m67_passiveSeriesReactance L_ant C_ant w +
        m67_nonFosterSeriesReactance L_ant C_ant w = 0) ∧
    (∀ eps : F, (0 : F) < eps → eps < 1 →
      let L_NF := (1 - eps) * L_ant
      let C_NF := C_ant / (1 - eps)
      (0 : F) < L_NF ∧
      L_NF < L_ant ∧
      (0 : F) < C_NF ∧
      (∀ w : F, w ≠ 0 →
        m67_passiveSeriesReactance L_ant C_ant w +
          m67_nonFosterSeriesReactance L_NF C_NF w =
          eps * m67_passiveSeriesReactance L_ant C_ant w)) := by
  refine ⟨?_, ?_⟩
  · intro w
    unfold m67_passiveSeriesReactance m67_passiveIndReactance
           m67_passiveCapReactance m67_nonFosterSeriesReactance
    calc (w * L_ant + (-((1 : F) / (w * C_ant)))) +
           (-(w * L_ant) + (1 : F) / (w * C_ant))
      _ = (w * L_ant + (-(w * L_ant))) +
            ((-((1 : F) / (w * C_ant))) + (1 : F) / (w * C_ant)) :=
          add_add_add_comm _ _ _ _
      _ = 0 + 0 := by rw [add_neg_cancel, neg_add_cancel]
      _ = 0 := add_zero 0
  · intro eps heps_pos heps_lt1
    have h1me_pos : (0 : F) < 1 - eps := sub_pos_of_lt heps_lt1
    have h1me_ne : 1 - eps ≠ 0 := ne_of_gt h1me_pos
    have hC_ne : C_ant ≠ 0 := ne_of_gt hC
    have hL_NF_pos : (0 : F) < (1 - eps) * L_ant := OrderedField.mul_pos h1me_pos hL
    have h_L_diff : L_ant - (1 - eps) * L_ant = eps * L_ant := by
      calc L_ant - (1 - eps) * L_ant
        _ = 1 * L_ant - (1 - eps) * L_ant := by rw [one_mul]
        _ = (1 - (1 - eps)) * L_ant := (sub_mul 1 (1 - eps) L_ant).symm
        _ = eps * L_ant := by rw [m67_sub_sub_self 1 eps]
    have hL_NF_lt : (1 - eps) * L_ant < L_ant := by
      apply lt_of_sub_pos
      rw [h_L_diff]
      exact OrderedField.mul_pos heps_pos hL
    have hC_NF_pos : (0 : F) < C_ant / (1 - eps) := div_pos hC h1me_pos
    refine ⟨hL_NF_pos, hL_NF_lt, hC_NF_pos, ?_⟩
    intro w hw
    have hwC_ne : w * C_ant ≠ 0 := mul_ne_zero hw hC_ne
    have h_cap_scale :
        (1 : F) / (w * (C_ant / (1 - eps))) = (1 - eps) / (w * C_ant) := by
      have h_den_ne : w * (C_ant / (1 - eps)) ≠ 0 :=
        mul_ne_zero hw (m67_div_ne_zero hC_ne h1me_ne)
      apply eq_of_mul_right_cancel h_den_ne
      rw [div_mul_cancel 1 h_den_ne]
      apply Eq.symm
      calc ((1 - eps) / (w * C_ant)) * (w * (C_ant / (1 - eps)))
        _ = ((1 - eps) / (w * C_ant)) * ((w * C_ant) / (1 - eps)) := by
            rw [← m67_mul_div_assoc w C_ant (1 - eps)]
        _ = (((1 - eps) / (w * C_ant)) * (w * C_ant)) / (1 - eps) := by
            rw [← m67_mul_div_assoc]
        _ = (1 - eps) / (1 - eps) := by rw [div_mul_cancel _ hwC_ne]
        _ = 1 := m67_div_self h1me_ne
    unfold m67_passiveSeriesReactance m67_passiveIndReactance
           m67_passiveCapReactance m67_nonFosterSeriesReactance
    rw [h_cap_scale]
    have h_ind_part : w * L_ant + (-(w * ((1 - eps) * L_ant))) = eps * (w * L_ant) := by
      calc w * L_ant + (-(w * ((1 - eps) * L_ant)))
        _ = w * L_ant - w * ((1 - eps) * L_ant) := (sub_eq_add_neg _ _).symm
        _ = w * (L_ant - (1 - eps) * L_ant) := (mul_sub w L_ant _).symm
        _ = w * (eps * L_ant) := by rw [h_L_diff]
        _ = eps * (w * L_ant) := by
            rw [← mul_assoc w eps L_ant, mul_comm w eps, mul_assoc eps w L_ant]
    have h_cap_part :
        (-((1 : F) / (w * C_ant))) + (1 - eps) / (w * C_ant) =
          eps * (-((1 : F) / (w * C_ant))) := by
      calc (-((1 : F) / (w * C_ant))) + (1 - eps) / (w * C_ant)
        _ = (1 - eps) / (w * C_ant) - (1 : F) / (w * C_ant) := by
            rw [add_comm, ← sub_eq_add_neg]
        _ = ((1 - eps) - 1) / (w * C_ant) := m67_sub_div _ _ _
        _ = (-eps) / (w * C_ant) := by
            have h_e : (1 - eps) - 1 = -eps := by
              rw [sub_eq_add_neg (1 - eps) 1, sub_eq_add_neg 1 eps,
                  add_comm 1 (-eps), add_assoc (-eps) 1 (-1), add_neg_cancel, add_zero]
            rw [h_e]
        _ = ((-eps) * 1) / (w * C_ant) := by rw [mul_one]
        _ = (-eps) * ((1 : F) / (w * C_ant)) := m67_mul_div_assoc (-eps) 1 (w * C_ant)
        _ = -(eps * ((1 : F) / (w * C_ant))) := neg_mul _ _
        _ = eps * (-((1 : F) / (w * C_ant))) := (mul_neg _ _).symm
    calc (w * L_ant + (-((1 : F) / (w * C_ant)))) +
           (-(w * ((1 - eps) * L_ant)) + (1 - eps) / (w * C_ant))
      _ = (w * L_ant + (-(w * ((1 - eps) * L_ant)))) +
            ((-((1 : F) / (w * C_ant))) + (1 - eps) / (w * C_ant)) :=
          add_add_add_comm _ _ _ _
      _ = eps * (w * L_ant) + eps * (-((1 : F) / (w * C_ant))) := by
          rw [h_ind_part, h_cap_part]
      _ = eps * (w * L_ant + (-((1 : F) / (w * C_ant)))) :=
          (mul_add eps _ _).symm


/-! ### Part 7: Host-Dominated Non-Foster Artificial Fast-Wave Unit Cell & Multi-Step DC-Rail Conservation (`Theorems 67.11 & 67.12`) -/

/-- Coupled 2-state implicit-midpoint transmission-line unit cell consisting of a passive host cell
    `(L_host, C_host, R_cell, G_cell)` loaded with active Linvill-NIC Non-Foster elements `(-L_NF, -C_NF)`:
    - Series KVL: `((L_host - L_NF) * (i1 - i0)) / dt + R_cell * i_mid + v_mid = v_in_mid`,
    - Shunt KCL: `((C_host - C_NF) * (v1 - v0)) / dt + G_cell * v_mid - i_mid = i_in_mid`. -/
structure m67_NonFosterFastWaveCellStep (F : Type u) [OrderedField F] where
  L_host : F
  L_NF : F
  C_host : F
  C_NF : F
  R_cell : F
  G_cell : F
  dt : F
  i0 : F
  i1 : F
  v0 : F
  v1 : F
  v_in_mid : F
  i_in_mid : F
  hdt_pos : (0 : F) < dt
  hL_dom : L_NF < L_host
  hC_dom : C_NF < C_host
  hR_nn : (0 : F) ≤ R_cell
  hG_nn : (0 : F) ≤ G_cell
  h_kvl :
    ((L_host - L_NF) * (i1 - i0)) / dt + R_cell * ((i1 + i0) / 2) + ((v1 + v0) / 2) = v_in_mid
  h_kcl :
    ((C_host - C_NF) * (v1 - v0)) / dt + G_cell * ((v1 + v0) / 2) - ((i1 + i0) / 2) = i_in_mid

/-- Net quadratic electromagnetic Lyapunov storage of a Non-Foster-loaded fast-wave cell:
    `U_cell(i, v) = ((L_host - L_NF) * sq i) / 2 + ((C_host - C_NF) * sq v) / 2`. -/
def m67_fastWaveCellLyapunov (L_host L_NF C_host C_NF i v : F) : F :=
  ((L_host - L_NF) * sq i) / 2 + ((C_host - C_NF) * sq v) / 2

/-- **Theorem 67.11 (`invented_nonfoster_fast_wave_unit_cell_lyapunov_stability_and_trajectory_conservation`)**:
    **Coexistence of Non-Foster Negative Reactance Slope & Unconditional Host-Dominated Lyapunov Stability**:
    In a coupled transmission-line unit cell `(L_host, C_host, R_cell, G_cell)` loaded with active
    Non-Foster elements `(-L_NF, -C_NF)` (`0 < L_NF < L_host`, `0 < C_NF < C_host`):
    1. Even though the Non-Foster loading branch strictly violates Foster's slope theorem everywhere
       (`dX_NF/dw(w) < 0` for all `w ≠ 0`), the composite cell Lyapunov functional `U_cell(i, v)` is
       **strictly positive-definite** (`0 ≤ U_cell(i, v)`, and `(i ≠ 0 ∨ v ≠ 0) → 0 < U_cell(i, v)`),
    2. Every implicit-midpoint step satisfies exact electromagnetic power conservation
       `(U_cell(i1, v1) - U_cell(i0, v0)) + dt * (R_cell * sq i_mid + G_cell * sq v_mid) = dt * (v_in_mid * i_mid + v_mid * i_in_mid)`,
    3. Under unforced autonomous evolution (`v_in_mid = 0`, `i_in_mid = 0`), `U_cell(i1, v1) ≤ U_cell(i0, v0)`
       unconditionally! -/
theorem invented_nonfoster_fast_wave_unit_cell_lyapunov_stability_and_trajectory_conservation
    (S : m67_NonFosterFastWaveCellStep F)
    (hL_NF_pos : (0 : F) < S.L_NF) (hC_NF_pos : (0 : F) < S.C_NF) :
    let U0 := m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF S.i0 S.v0
    let U1 := m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF S.i1 S.v1
    let i_mid := (S.i1 + S.i0) / 2
    let v_mid := (S.v1 + S.v0) / 2
    let Q_diss := S.dt * (S.R_cell * sq i_mid + S.G_cell * sq v_mid)
    let W_drive := S.dt * (S.v_in_mid * i_mid + v_mid * S.i_in_mid)
    (∀ w : F, w ≠ 0 → m67_nonFosterReactanceSlope S.L_NF S.C_NF w < 0) ∧
    (∀ i v : F,
      (0 : F) ≤ m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF i v ∧
      ((i ≠ 0 ∨ v ≠ 0) →
        (0 : F) < m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF i v)) ∧
    (U1 - U0) + Q_diss = W_drive ∧
    (S.v_in_mid = 0 → S.i_in_mid = 0 → U1 ≤ U0) := by
  have hL_eff : (0 : F) < S.L_host - S.L_NF := sub_pos_of_lt S.hL_dom
  have hC_eff : (0 : F) < S.C_host - S.C_NF := sub_pos_of_lt S.hC_dom
  have h_slope := (invented_nonfoster_broadband_negative_reactance_slope_violation
    hL_NF_pos hC_NF_pos).1
  have h_pos_def : ∀ i v : F,
      (0 : F) ≤ m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF i v ∧
      ((i ≠ 0 ∨ v ≠ 0) →
        (0 : F) < m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF i v) := by
    intro i v
    unfold m67_fastWaveCellLyapunov
    have hi_nn : (0 : F) ≤ ((S.L_host - S.L_NF) * sq i) / 2 := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (mul_nonneg (le_of_lt hL_eff) (sq_nonneg i)) (le_of_lt (inv_pos two_pos))
    have hv_nn : (0 : F) ≤ ((S.C_host - S.C_NF) * sq v) / 2 := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (mul_nonneg (le_of_lt hC_eff) (sq_nonneg v)) (le_of_lt (inv_pos two_pos))
    refine ⟨add_nonneg hi_nn hv_nn, ?_⟩
    intro hor
    cases hor with
    | inl hi_ne =>
      have hi_pos : (0 : F) < ((S.L_host - S.L_NF) * sq i) / 2 :=
        div_pos (OrderedField.mul_pos hL_eff (sq_pos_of_ne_zero hi_ne)) two_pos
      exact add_pos_of_pos_of_nonneg hi_pos hv_nn
    | inr hv_ne =>
      have hv_pos : (0 : F) < ((S.C_host - S.C_NF) * sq v) / 2 :=
        div_pos (OrderedField.mul_pos hC_eff (sq_pos_of_ne_zero hv_ne)) two_pos
      exact add_pos_of_nonneg_of_pos hi_nn hv_pos
  have hdt_ne : S.dt ≠ 0 := ne_of_gt S.hdt_pos
  let i_mid := (S.i1 + S.i0) / 2
  let v_mid := (S.v1 + S.v0) / 2
  have hkvl_mid :
      ((S.L_host - S.L_NF) * (S.i1 - S.i0)) / S.dt + S.R_cell * i_mid + v_mid = S.v_in_mid :=
    S.h_kvl
  have hkcl_mid :
      ((S.C_host - S.C_NF) * (S.v1 - S.v0)) / S.dt + S.G_cell * v_mid - i_mid = S.i_in_mid :=
    S.h_kcl
  have h_balance :
      (m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF S.i1 S.v1 -
       m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF S.i0 S.v0) +
        S.dt * (S.R_cell * sq i_mid + S.G_cell * sq v_mid) =
        S.dt * (S.v_in_mid * i_mid + v_mid * S.i_in_mid) := by
    unfold m67_fastWaveCellLyapunov
    have h_udiff :
        (((S.L_host - S.L_NF) * sq S.i1) / 2 + ((S.C_host - S.C_NF) * sq S.v1) / 2) -
        (((S.L_host - S.L_NF) * sq S.i0) / 2 + ((S.C_host - S.C_NF) * sq S.v0) / 2) =
        (((S.L_host - S.L_NF) * sq S.i1) / 2 - ((S.L_host - S.L_NF) * sq S.i0) / 2) +
        (((S.C_host - S.C_NF) * sq S.v1) / 2 - ((S.C_host - S.C_NF) * sq S.v0) / 2) := by
      rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
    have h_quad_i :
        ((S.L_host - S.L_NF) * sq S.i1) / 2 - ((S.L_host - S.L_NF) * sq S.i0) / 2 =
          (S.L_host - S.L_NF) * (S.i1 - S.i0) * i_mid :=
      midpoint_quadratic_diff (S.L_host - S.L_NF) S.i1 S.i0
    have h_quad_v :
        ((S.C_host - S.C_NF) * sq S.v1) / 2 - ((S.C_host - S.C_NF) * sq S.v0) / 2 =
          (S.C_host - S.C_NF) * (S.v1 - S.v0) * v_mid :=
      midpoint_quadratic_diff (S.C_host - S.C_NF) S.v1 S.v0
    rw [h_udiff, h_quad_i, h_quad_v, ← hkvl_mid, ← hkcl_mid]
    have h_kvl_mul :
        S.dt * ((((S.L_host - S.L_NF) * (S.i1 - S.i0)) / S.dt + S.R_cell * i_mid + v_mid) * i_mid) =
          (S.L_host - S.L_NF) * (S.i1 - S.i0) * i_mid +
            S.dt * (S.R_cell * sq i_mid) + S.dt * (v_mid * i_mid) := by
      rw [add_mul, add_mul, mul_add S.dt, mul_add S.dt]
      have p1 : S.dt * ((((S.L_host - S.L_NF) * (S.i1 - S.i0)) / S.dt) * i_mid) =
          (S.L_host - S.L_NF) * (S.i1 - S.i0) * i_mid := by
        rw [← mul_assoc S.dt, mul_div_cancel_left _ hdt_ne]
      have p2 : (S.R_cell * i_mid) * i_mid = S.R_cell * sq i_mid := by
        unfold sq
        exact mul_assoc S.R_cell i_mid i_mid
      rw [p1, p2]
    have h_kcl_mul :
        S.dt * (v_mid * (((S.C_host - S.C_NF) * (S.v1 - S.v0)) / S.dt + S.G_cell * v_mid - i_mid)) =
          (S.C_host - S.C_NF) * (S.v1 - S.v0) * v_mid +
            S.dt * (S.G_cell * sq v_mid) - S.dt * (v_mid * i_mid) := by
      rw [mul_sub v_mid, mul_add v_mid, mul_sub S.dt, mul_add S.dt]
      have p1 : S.dt * (v_mid * (((S.C_host - S.C_NF) * (S.v1 - S.v0)) / S.dt)) =
          (S.C_host - S.C_NF) * (S.v1 - S.v0) * v_mid := by
        calc S.dt * (v_mid * (((S.C_host - S.C_NF) * (S.v1 - S.v0)) / S.dt))
          _ = v_mid * (S.dt * (((S.C_host - S.C_NF) * (S.v1 - S.v0)) / S.dt)) := by
              rw [← mul_assoc S.dt, mul_comm S.dt v_mid, mul_assoc v_mid]
          _ = v_mid * ((S.C_host - S.C_NF) * (S.v1 - S.v0)) := by
              rw [mul_div_cancel_left _ hdt_ne]
          _ = (S.C_host - S.C_NF) * (S.v1 - S.v0) * v_mid := mul_comm _ _
      have p2 : v_mid * (S.G_cell * v_mid) = S.G_cell * sq v_mid := by
        unfold sq
        rw [← mul_assoc v_mid S.G_cell v_mid, mul_comm v_mid S.G_cell, mul_assoc S.G_cell v_mid v_mid]
      rw [p1, p2]
    rw [mul_add S.dt (S.R_cell * sq i_mid) (S.G_cell * sq v_mid),
        mul_add S.dt _ _, h_kvl_mul, h_kcl_mul]
    let dUL := (S.L_host - S.L_NF) * (S.i1 - S.i0) * i_mid
    let dUC := (S.C_host - S.C_NF) * (S.v1 - S.v0) * v_mid
    let qR := S.dt * (S.R_cell * sq i_mid)
    let qG := S.dt * (S.G_cell * sq v_mid)
    let cpl := S.dt * (v_mid * i_mid)
    show (dUL + dUC) + (qR + qG) = (dUL + qR + cpl) + ((dUC + qG) - cpl)
    calc (dUL + dUC) + (qR + qG)
      _ = (dUL + qR) + (dUC + qG) := add_add_add_comm dUL dUC qR qG
      _ = (dUL + qR) + (((dUC + qG) - cpl) + cpl) := by rw [sub_add_cancel (dUC + qG) cpl]
      _ = (dUL + qR) + (cpl + ((dUC + qG) - cpl)) := by rw [add_comm ((dUC + qG) - cpl) cpl]
      _ = (dUL + qR + cpl) + ((dUC + qG) - cpl) :=
          (add_assoc (dUL + qR) cpl ((dUC + qG) - cpl)).symm
  refine ⟨h_slope, h_pos_def, h_balance, ?_⟩
  intro hvin hiin
  have hQ_nn : (0 : F) ≤ S.dt * (S.R_cell * sq i_mid + S.G_cell * sq v_mid) :=
    mul_nonneg (le_of_lt S.hdt_pos)
      (add_nonneg
        (mul_nonneg S.hR_nn (sq_nonneg i_mid))
        (mul_nonneg S.hG_nn (sq_nonneg v_mid)))
  have h_bal0 := h_balance
  rw [hvin, hiin, zero_mul, mul_zero, add_zero, mul_zero] at h_bal0
  have h_diff_eq :
      m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF S.i0 S.v0 -
        m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF S.i1 S.v1 =
        S.dt * (S.R_cell * sq i_mid + S.G_cell * sq v_mid) := by
    have hn := eq_neg_of_add_eq_zero h_bal0
    rw [neg_sub] at hn
    exact hn.symm
  apply hyst_sub_nonneg_iff.mp
  rw [h_diff_eq]
  exact hQ_nn

/-- **Theorem 67.12 (`invented_nonfoster_multi_step_dc_rail_trajectory_conservation`)**:
    **Multi-Step (`K : Nat` Variable-`dt_k`) Active Non-Foster First-Law Trajectory Conservation
    & Zero Net Cycle-Averaged DC-Rail Reactive Energy Law**:
    Across ANY `K`-step variable-timestep (`dt k > 0`) arbitrary trajectory `v : Nat → F` on the
    Linvill-NIC Non-Foster shunt front-end `(G_load > 0, C_par > 0, -C_NF)`:
    1. Cumulative external port work plus cumulative active NIC DC-rail work equals exact net
       parasitic capacitor stored-energy change plus cumulative non-negative Joule dissipation:
       `(((C_par * sq (v K)) / 2 - (C_par * sq (v 0)) / 2) + cumTrajectorySum dQ_Joule K) = cumTrajectorySum dW_ext K + ((C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2)`,
    2. Over ANY closed periodic trajectory (`v K = v 0`), cumulative net active NIC DC-rail reactive
       work vanishes identically (`(C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2 = 0`), leaving
       `cumTrajectorySum dW_ext K = cumTrajectorySum dQ_Joule K ≥ 0`! -/
theorem invented_nonfoster_multi_step_dc_rail_trajectory_conservation
    (K : Nat) {G_load C_par C_NF : F}
    (hG : (0 : F) < G_load) (hC_par : (0 : F) < C_par)
    (v dt : Nat → F) (hdt : ∀ k : Nat, (0 : F) < dt k) :
    let v_mid := fun k : Nat => (v (k + 1) + v k) / 2
    let i_ext := fun k : Nat =>
      G_load * v_mid k + (C_par * (v (k + 1) - v k)) / dt k + ((-C_NF) * (v (k + 1) - v k)) / dt k
    let dW_ext := fun k : Nat => dt k * (v_mid k * i_ext k)
    let dQ_Joule := fun k : Nat => dt k * (G_load * sq (v_mid k))
    let U_eff := fun k : Nat => ((C_par - C_NF) * sq (v k)) / 2
    ((U_eff K - U_eff 0) + cumTrajectorySum dQ_Joule K = cumTrajectorySum dW_ext K) ∧
    ((((C_par * sq (v K)) / 2 - (C_par * sq (v 0)) / 2) + cumTrajectorySum dQ_Joule K) =
      cumTrajectorySum dW_ext K + ((C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2)) ∧
    (v K = v 0 →
      (C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2 = 0 ∧
      cumTrajectorySum dW_ext K = cumTrajectorySum dQ_Joule K) := by
  let v_mid := fun k : Nat => (v (k + 1) + v k) / 2
  let i_ext := fun k : Nat =>
    G_load * v_mid k + (C_par * (v (k + 1) - v k)) / dt k + ((-C_NF) * (v (k + 1) - v k)) / dt k
  let dW_ext := fun k : Nat => dt k * (v_mid k * i_ext k)
  let dQ_Joule := fun k : Nat => dt k * (G_load * sq (v_mid k))
  let U_eff := fun k : Nat => ((C_par - C_NF) * sq (v k)) / 2
  have h_erasure :=
    (invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure
      (C_NF := C_NF) hG hC_par).2.1
  have h_step : ∀ k : Nat, (U_eff (k + 1) - U_eff k) + dQ_Joule k = dW_ext k := by
    intro k
    exact (h_erasure (v k) (v (k + 1)) (dt k) (hdt k)).2.2.symm
  have h_traj := simulator_trajectory_conservation K U_eff dQ_Joule dW_ext h_step
  have h_split :
      (U_eff K - U_eff 0) + ((C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2) =
        (C_par * sq (v K)) / 2 - (C_par * sq (v 0)) / 2 := by
    dsimp only [U_eff]
    rw [midpoint_quadratic_diff (C_par - C_NF) (v K) (v 0),
        midpoint_quadratic_diff C_NF (v K) (v 0),
        midpoint_quadratic_diff C_par (v K) (v 0),
        ← add_mul, ← add_mul, sub_add_cancel]
  have h_full :
      (((C_par * sq (v K)) / 2 - (C_par * sq (v 0)) / 2) + cumTrajectorySum dQ_Joule K) =
        cumTrajectorySum dW_ext K + ((C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2) := by
    rw [← h_split,
        add_assoc (U_eff K - U_eff 0) _ (cumTrajectorySum dQ_Joule K),
        add_comm ((C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2) (cumTrajectorySum dQ_Joule K),
        ← add_assoc (U_eff K - U_eff 0) (cumTrajectorySum dQ_Joule K) _,
        h_traj]
  refine ⟨h_traj, h_full, ?_⟩
  intro hperiodic
  have h_dc0 : (C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2 = 0 := by
    rw [hperiodic, sub_self]
  have h_ueff0 : U_eff K - U_eff 0 = 0 := by
    dsimp only [U_eff]
    rw [hperiodic, sub_self]
  have h_w_eq_q : cumTrajectorySum dW_ext K = cumTrajectorySum dQ_Joule K := by
    have ht := h_traj
    rw [h_ueff0, zero_add] at ht
    exact ht.symm
  exact ⟨h_dc0, h_w_eq_q⟩

end ActiveNonFosterNegativeCapacitanceBroadbandErasureModule
