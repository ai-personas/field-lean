/-! ## Module 174: Parametric Self-Start Threshold m > 2/Q vs. Closed Self-Pump Back-Action Dichotomy -/

section M174ParametricSelfStartVsClosedBackActionModule

variable {F : Type u} [OrderedField F]

/-! ### Part 0: Constructive Natural Embedding & Ordered-Field Algebraic Building Blocks -/

def m174_natF : Nat → F
  | 0 => 0
  | n + 1 => m174_natF n + 1

private theorem m174_natF_one : (m174_natF 1 : F) = 1 := by
  show (0 : F) + 1 = 1
  exact zero_add 1

private theorem m174_natF_two : (m174_natF 2 : F) = 2 := by
  show ((0 : F) + 1) + 1 = 2
  rw [zero_add]
  rfl

private theorem m174_natF_three : (m174_natF 3 : F) = 3 := by
  show (((0 : F) + 1) + 1) + 1 = 3
  rw [zero_add]
  rfl

private theorem m174_natF_four : (m174_natF 4 : F) = 4 := by
  show ((((0 : F) + 1) + 1) + 1) + 1 = 4
  rw [zero_add]
  show ((1 : F) + 1 + 1) + 1 = (1 + 1) + (1 + 1)
  rw [add_assoc (1 + 1) 1 1]

private theorem m174_natF_add : ∀ (m n : Nat),
    (m174_natF (m + n) : F) = m174_natF m + m174_natF n
  | m, 0 => (add_zero (m174_natF m)).symm
  | m, n + 1 => by
    show m174_natF (m + n) + 1 = m174_natF m + (m174_natF n + 1)
    rw [m174_natF_add m n, add_assoc]

private theorem m174_natF_mul : ∀ (m n : Nat),
    (m174_natF (m * n) : F) = m174_natF m * m174_natF n
  | m, 0 => (mul_zero (m174_natF m)).symm
  | m, n + 1 => by
    show (m174_natF (m * n + m) : F) = m174_natF m * (m174_natF n + 1)
    rw [m174_natF_add (m * n) m, m174_natF_mul m n, mul_add, mul_one]

private theorem m174_natF_pos : ∀ (n : Nat), (0 : F) < m174_natF (n + 1)
  | 0 => by
    rw [m174_natF_one]
    exact OrderedField.zero_lt_one
  | n + 1 => by
    show (0 : F) < m174_natF (n + 1) + 1
    exact add_pos (m174_natF_pos n) OrderedField.zero_lt_one

private theorem m174_two_mul_two : (2 : F) * 2 = 4 := by
  show (2 : F) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, mul_one]
  rfl

private theorem m174_div_add_div (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem m174_div_sub_div (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]

private theorem m174_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m174_div_div (a b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply eq_of_mul_right_cancel (mul_ne_zero hb hc)
  calc ((a / b) / c) * (b * c)
    _ = ((a / b) / c) * (c * b) := by rw [mul_comm b c]
    _ = (((a / b) / c) * c) * b := (mul_assoc _ c b).symm
    _ = (a / b) * b := by rw [div_mul_cancel _ hc]
    _ = a := div_mul_cancel a hb
    _ = (a / (b * c)) * (b * c) := (div_mul_cancel a (mul_ne_zero hb hc)).symm

private theorem m174_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply eq_of_mul_right_cancel (mul_ne_zero hb hd)
  calc ((a / b) * (c / d)) * (b * d)
    _ = ((a / b) * b) * ((c / d) * d) := mul_mul_mul_comm (a / b) (c / d) b d
    _ = a * c := by rw [div_mul_cancel a hb, div_mul_cancel c hd]
    _ = ((a * c) / (b * d)) * (b * d) := (div_mul_cancel (a * c) (mul_ne_zero hb hd)).symm

private theorem m174_div_cancel_right_mul (a b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  apply eq_of_mul_right_cancel hb
  rw [div_mul_cancel a hb]
  apply eq_of_mul_right_cancel hc
  calc (((a * c) / (b * c)) * b) * c
    _ = ((a * c) / (b * c)) * (b * c) := mul_assoc _ b c
    _ = a * c := div_mul_cancel (a * c) (mul_ne_zero hb hc)

private theorem m174_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0 := by
  have h := OrderedField.add_lt_add_left hx (-x)
  rw [add_zero, neg_add_cancel] at h
  exact h

private theorem m174_sub_neg_of_lt {a b : F} (h : a < b) : a - b < 0 := by
  have h1 := OrderedField.add_lt_add_left h (-b)
  rw [neg_add_cancel, add_comm (-b) a, ← sub_eq_add_neg] at h1
  exact h1

private theorem m174_lt_of_sub_neg {a b : F} (h : a - b < 0) : a < b := by
  have h1 := OrderedField.add_lt_add_left h b
  rw [add_zero, add_comm b (a - b), sub_add_cancel] at h1
  exact h1

private theorem m174_mul_pos_iff_of_pos_left {c x : F} (hc : (0 : F) < c) :
    (0 : F) < c * x ↔ (0 : F) < x := by
  constructor
  · intro hcx
    have hinv := inv_pos hc
    have h1 := OrderedField.mul_pos hinv hcx
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul] at h1
    exact h1
  · intro hx
    exact OrderedField.mul_pos hc hx

private theorem m174_mul_neg_iff_of_pos_left {c x : F} (hc : (0 : F) < c) :
    c * x < 0 ↔ x < 0 := by
  constructor
  · intro hcx
    have h1 : (0 : F) < c * (-x) := by
      rw [mul_neg]
      exact neg_pos_of_neg hcx
    have h2 : (0 : F) < -x := (m174_mul_pos_iff_of_pos_left hc).mp h1
    have h3 := m174_neg_lt_zero_of_pos h2
    rw [neg_neg] at h3
    exact h3
  · intro hx
    have h1 := OrderedField.mul_pos hc (neg_pos_of_neg hx)
    rw [mul_neg] at h1
    have h2 := m174_neg_lt_zero_of_pos h1
    rw [neg_neg] at h2
    exact h2

private theorem m174_mul_eq_zero_iff_of_pos_left {c x : F} (hc : (0 : F) < c) :
    c * x = 0 ↔ x = 0 := by
  constructor
  · intro hcx
    calc x
      _ = (inv c * c) * x := by rw [inv_mul_cancel (ne_of_gt hc), one_mul]
      _ = inv c * (c * x) := mul_assoc (inv c) c x
      _ = 0 := by rw [hcx, mul_zero]
  · intro hx
    rw [hx, mul_zero]

private theorem m174_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m174_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq =>
    rw [← heq]
    exact hab

private theorem m174_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq =>
    rw [heq]
    exact hbc

/-- Exact discrete product rule for time-varying quadratic energy `(S * q^2) / 2`:
    `(S1 * q1^2) / 2 - (S0 * q0^2) / 2
      = ((S1 - S0) * ((q0^2 + q1^2) / 2)) / 2 + ((S0 + S1) / 2) * ((q0 + q1) / 2) * (q1 - q0)`. -/
private theorem m174_discrete_gradient_time_varying_quad (S0 S1 q0 q1 : F) :
    (S1 * sq q1) / 2 - (S0 * sq q0) / 2 =
      ((S1 - S0) * ((sq q0 + sq q1) / 2)) / 2 +
      (((S0 + S1) / 2) * ((q0 + q1) / 2)) * (q1 - q0) := by
  have hbil := bilinear_midpoint_diff S0 S1 (sq q0) (sq q1)
  have hmid := midpoint_quadratic_diff (1 : F) q1 q0
  rw [one_mul, one_mul, one_mul] at hmid
  have hdiff_q : (sq q1 - sq q0) / 2 = (q1 - q0) * ((q1 + q0) / 2) := by
    rw [← m174_div_sub_div, hmid]
  calc (S1 * sq q1) / 2 - (S0 * sq q0) / 2
    _ = (S1 * sq q1 - S0 * sq q0) / 2 := m174_div_sub_div _ _ 2
    _ = (((S1 + S0) / 2) * (sq q1 - sq q0) + (S1 - S0) * ((sq q1 + sq q0) / 2)) / 2 := by
        rw [hbil]
    _ = (((S1 + S0) / 2) * (sq q1 - sq q0)) / 2 + ((S1 - S0) * ((sq q1 + sq q0) / 2)) / 2 :=
        (m174_div_add_div _ _ 2).symm
    _ = ((S1 - S0) * ((sq q0 + sq q1) / 2)) / 2 + (((S0 + S1) / 2) * ((sq q1 - sq q0) / 2)) := by
        rw [add_comm, add_comm (sq q1) (sq q0), add_comm S1 S0, m174_mul_div_assoc ((S0 + S1) / 2) (sq q1 - sq q0) 2]
    _ = ((S1 - S0) * ((sq q0 + sq q1) / 2)) / 2 +
        (((S0 + S1) / 2) * ((q0 + q1) / 2)) * (q1 - q0) := by
        rw [hdiff_q, add_comm q1 q0, mul_comm (q1 - q0) ((q0 + q1) / 2), ← mul_assoc]

/-! ### Part 1: Exact Discrete-Gradient Time-Varying Elastance & Magnetic Reluctance Dual Identities -/

/-- Stored electromagnetic energy of a series `L`–`R`–`S(t)` parametric resonator:
    `H = (S * q^2) / 2 + (L * i^2) / 2`. -/
def m174_elastance_energy (S L q i : F) : F :=
  (S * sq q) / 2 + (L * sq i) / 2

/-- Discrete-gradient open pump work injected by modulating elastance `S0 → S1`:
    `W_pump = ((S1 - S0) * ((q0^2 + q1^2) / 2)) / 2`. -/
def m174_elastance_pump_work (S0 S1 q0 q1 : F) : F :=
  ((S1 - S0) * ((sq q0 + sq q1) / 2)) / 2

/-- Discrete step Joule dissipation `Q_Joule = dt * R * i_bar^2`. -/
def m174_joule_step (dt R i_bar : F) : F :=
  dt * (R * sq i_bar)

/-- **Theorem 1 (`m174_time_varying_elastance_discrete_energy_identity`)**:
    From raw discrete charge-current kinematics `q1 - q0 = dt * i_bar` and discrete KVL
    `L * (i1 - i0) + dt * R * i_bar + dt * S_bar * q_bar = 0`, the exact step energy balance
    `ΔH = W_pump - Q_Joule` emerges purely algebraically with zero assumed conservation laws. -/
theorem m174_time_varying_elastance_discrete_energy_identity
    (S0 S1 L R dt q0 q1 i0 i1 : F)
    (h_kin : q1 - q0 = dt * ((i0 + i1) / 2))
    (h_kvl : L * (i1 - i0) + dt * (R * ((i0 + i1) / 2)) +
             dt * (((S0 + S1) / 2) * ((q0 + q1) / 2)) = 0) :
    m174_elastance_energy S1 L q1 i1 - m174_elastance_energy S0 L q0 i0 =
      m174_elastance_pump_work S0 S1 q0 q1 - m174_joule_step dt R ((i0 + i1) / 2) := by
  let ibar : F := (i0 + i1) / 2
  let Sbar : F := (S0 + S1) / 2
  let qbar : F := (q0 + q1) / 2
  have h_ind : (L * sq i1) / 2 - (L * sq i0) / 2 = L * (i1 - i0) * ibar := by
    have hm := midpoint_quadratic_diff L i1 i0
    rw [add_comm i1 i0] at hm
    exact hm
  have h_cap := m174_discrete_gradient_time_varying_quad S0 S1 q0 q1
  have h_kvl_rearr : L * (i1 - i0) + dt * (Sbar * qbar) = -(dt * (R * ibar)) := by
    apply eq_neg_of_add_eq_zero
    rw [add_comm (dt * (R * ibar)) (L * (i1 - i0) + dt * (Sbar * qbar)),
        add_assoc (L * (i1 - i0)), add_comm (dt * (Sbar * qbar)) (dt * (R * ibar)), ← add_assoc]
    exact h_kvl
  have h_elec_work :
      (Sbar * qbar) * (q1 - q0) + L * (i1 - i0) * ibar = -(dt * (R * sq ibar)) := by
    calc (Sbar * qbar) * (q1 - q0) + L * (i1 - i0) * ibar
      _ = (Sbar * qbar) * (dt * ibar) + L * (i1 - i0) * ibar := by rw [h_kin]
      _ = (dt * (Sbar * qbar)) * ibar + (L * (i1 - i0)) * ibar := by
          rw [mul_comm (Sbar * qbar) (dt * ibar), mul_assoc dt ibar (Sbar * qbar),
              mul_comm ibar (Sbar * qbar), ← mul_assoc dt (Sbar * qbar) ibar]
      _ = (L * (i1 - i0) + dt * (Sbar * qbar)) * ibar := by
          rw [add_comm, ← add_mul]
      _ = (-(dt * (R * ibar))) * ibar := by rw [h_kvl_rearr]
      _ = -((dt * (R * ibar)) * ibar) := neg_mul _ ibar
      _ = -(dt * (R * sq ibar)) := by
          unfold sq
          rw [mul_assoc dt (R * ibar) ibar, mul_assoc R ibar ibar]
  unfold m174_elastance_energy m174_elastance_pump_work m174_joule_step
  calc ((S1 * sq q1) / 2 + (L * sq i1) / 2) - ((S0 * sq q0) / 2 + (L * sq i0) / 2)
    _ = ((S1 * sq q1) / 2 - (S0 * sq q0) / 2) + ((L * sq i1) / 2 - (L * sq i0) / 2) :=
        (sub_add_sub_comm _ _ _ _).symm
    _ = (((S1 - S0) * ((sq q0 + sq q1) / 2)) / 2 + (Sbar * qbar) * (q1 - q0)) +
        L * (i1 - i0) * ibar := by rw [h_cap, h_ind]
    _ = ((S1 - S0) * ((sq q0 + sq q1) / 2)) / 2 +
        ((Sbar * qbar) * (q1 - q0) + L * (i1 - i0) * ibar) := add_assoc _ _ _
    _ = ((S1 - S0) * ((sq q0 + sq q1) / 2)) / 2 + (-(dt * (R * sq ibar))) := by rw [h_elec_work]
    _ = ((S1 - S0) * ((sq q0 + sq q1) / 2)) / 2 - dt * (R * sq ibar) := (sub_eq_add_neg _ _).symm

/-- Dual stored energy of a parallel `C`–`G`–`Rel(t)` magnetic parametric resonator:
    `H_dual = (Rel * phi^2) / 2 + (C * v^2) / 2`. -/
def m174_reluctance_energy (Rel C phi v : F) : F :=
  (Rel * sq phi) / 2 + (C * sq v) / 2

/-- **Theorem 2 (`m174_time_varying_reluctance_dual_energy_identity`)**:
    Exact electromagnetic dual of Theorem 1 for a time-varying magnetic reluctance `Rel(t) = 1/L(t)`
    coupled to parallel capacitance `C` and conductance `G`: from Faraday flux kinematics
    `phi1 - phi0 = dt * v_bar` and discrete KCL
    `C * (v1 - v0) + dt * G * v_bar + dt * Rel_bar * phi_bar = 0`,
    `ΔH_dual = W_pump_mag - Q_G`. -/
theorem m174_time_varying_reluctance_dual_energy_identity
    (Rel0 Rel1 C G dt phi0 phi1 v0 v1 : F)
    (h_faraday : phi1 - phi0 = dt * ((v0 + v1) / 2))
    (h_kcl : C * (v1 - v0) + dt * (G * ((v0 + v1) / 2)) +
             dt * (((Rel0 + Rel1) / 2) * ((phi0 + phi1) / 2)) = 0) :
    m174_reluctance_energy Rel1 C phi1 v1 - m174_reluctance_energy Rel0 C phi0 v0 =
      m174_elastance_pump_work Rel0 Rel1 phi0 phi1 - m174_joule_step dt G ((v0 + v1) / 2) :=
  m174_time_varying_elastance_discrete_energy_identity Rel0 Rel1 C G dt phi0 phi1 v0 v1
    h_faraday h_kcl

/-! ### Part 2: Strict Positivity of Open Pump Work on Pull & 4-Phase 2ω₀ Parametric Cycle Net Gain -/

/-- **Theorem 3 (`m174_open_pump_work_pos_on_pull`)**:
    For an open time-varying elastance step `S0 → S1`:
    1. On a pull (`S0 < S1`) with nonzero charge (`q0 ≠ 0 ∨ q1 ≠ 0`), `W_pump > 0`.
    2. For a constant-charge pull (`q0 = q1 = q ≠ 0`, `S0 < S1`),
       `W_pump = ((S1 - S0) * sq q) / 2 > 0`.
    3. On a push (`S1 < S0`) with nonzero charge (`q0 ≠ 0 ∨ q1 ≠ 0`), `W_pump < 0`.
    4. At zero charge (`q0 = 0 ∧ q1 = 0`), `W_pump = 0`. -/
theorem m174_open_pump_work_pos_on_pull
    (S0 S1 q0 q1 q : F) :
    (S0 < S1 → (q0 ≠ 0 ∨ q1 ≠ 0) → (0 : F) < m174_elastance_pump_work S0 S1 q0 q1) ∧
    (S0 < S1 → q ≠ 0 →
      m174_elastance_pump_work S0 S1 q q = ((S1 - S0) * sq q) / 2 ∧
      (0 : F) < m174_elastance_pump_work S0 S1 q q) ∧
    (S1 < S0 → (q0 ≠ 0 ∨ q1 ≠ 0) → m174_elastance_pump_work S0 S1 q0 q1 < 0) ∧
    (m174_elastance_pump_work S0 S1 0 0 = 0) := by
  have h_qbar_pos : (q0 ≠ 0 ∨ q1 ≠ 0) → (0 : F) < (sq q0 + sq q1) / 2 := by
    intro hq
    apply div_pos _ two_pos
    cases hq with
    | inl h0 => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg q1)
    | inr h1 => exact add_pos_of_nonneg_of_pos (sq_nonneg q0) (sq_pos_of_ne_zero h1)
  have h_const_q : m174_elastance_pump_work S0 S1 q q = ((S1 - S0) * sq q) / 2 := by
    unfold m174_elastance_pump_work
    have h2q : (sq q + sq q) / 2 = sq q := by
      have hsum : sq q + sq q = sq q * 2 := by
        show sq q + sq q = sq q * (1 + 1)
        rw [mul_add, mul_one]
      rw [hsum, mul_div_cancel_right (sq q) two_ne_zero]
    rw [h2q]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hS hq
    unfold m174_elastance_pump_work
    exact div_pos (OrderedField.mul_pos (sub_pos_of_lt hS) (h_qbar_pos hq)) two_pos
  · intro hS hq
    refine ⟨h_const_q, ?_⟩
    rw [h_const_q]
    exact div_pos (OrderedField.mul_pos (sub_pos_of_lt hS) (sq_pos_of_ne_zero hq)) two_pos
  · intro hS hq
    unfold m174_elastance_pump_work
    have hpos : (0 : F) < ((S0 - S1) * ((sq q0 + sq q1) / 2)) / 2 :=
      div_pos (OrderedField.mul_pos (sub_pos_of_lt hS) (h_qbar_pos hq)) two_pos
    have hneg : ((S1 - S0) * ((sq q0 + sq q1) / 2)) / 2 =
                -(((S0 - S1) * ((sq q0 + sq q1) / 2)) / 2) := by
      rw [← neg_sub S0 S1, neg_mul, div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
    rw [hneg]
    exact m174_neg_lt_zero_of_pos hpos
  · unfold m174_elastance_pump_work sq
    rw [mul_zero, add_zero, div_eq_mul_inv (0 : F) 2, zero_mul, mul_zero, div_eq_mul_inv (0 : F) 2, zero_mul]

/-- **Theorem 4 (`m174_four_phase_2w0_parametric_cycle_net_gain`)**:
    4-phase `2ω₀` parametric pumping cycle (pull `S_min → S_max` at peak charge `+Qm`,
    push `S_max → S_min` at `q = 0`, pull `S_min → S_max` at `-Qm`, push `S_max → S_min` at `q = 0`):
    1. Exact total cycle work `W_cycle = (S_max - S_min) * sq Qm`.
    2. For symmetric modulation `S_max = S0 * (1 + m)`, `S_min = S0 * (1 - m)` with `S0 > 0`,
       `m > 0`, `Qm ≠ 0`: `W_cycle = 2 * m * S0 * sq Qm > 0`, and the fractional energy gain per
       cycle relative to nominal peak energy `E0 = (S0 * sq Qm) / 2` is `W_cycle / E0 = 4 * m > 0`. -/
theorem m174_four_phase_2w0_parametric_cycle_net_gain
    (S0 m Qm : F)
    (hS0 : (0 : F) < S0) (hm : (0 : F) < m) (hQm : Qm ≠ 0) :
    let S_max := S0 * (1 + m)
    let S_min := S0 * (1 - m)
    let W1 := m174_elastance_pump_work S_min S_max Qm Qm
    let W2 := m174_elastance_pump_work S_max S_min 0 0
    let W3 := m174_elastance_pump_work S_min S_max (-Qm) (-Qm)
    let W4 := m174_elastance_pump_work S_max S_min 0 0
    let W_cycle := W1 + W2 + W3 + W4
    let E0 := (S0 * sq Qm) / 2
    W_cycle = (S_max - S_min) * sq Qm ∧
    W_cycle = 2 * m * S0 * sq Qm ∧
    (0 : F) < W_cycle ∧
    W_cycle / E0 = 4 * m := by
  intro S_max S_min W1 W2 W3 W4 W_cycle E0
  have hW2 : W2 = 0 := (m174_open_pump_work_pos_on_pull S_max S_min 0 0 0).2.2.2
  have hW4 : W4 = 0 := hW2
  have hS_diff : S_max - S_min = 2 * m * S0 := by
    dsimp [S_max, S_min]
    calc S0 * (1 + m) - S0 * (1 - m)
      _ = S0 * ((1 + m) - (1 - m)) := (mul_sub S0 (1 + m) (1 - m)).symm
      _ = S0 * (m + m) := by
          have h1m : (1 + m) - (1 - m) = m + m := by
            rw [sub_eq_add_neg (1 + m) (1 - m), neg_sub 1 m, add_comm 1 m,
                add_assoc m 1 (m - 1), add_comm 1 (m - 1), sub_add_cancel]
          rw [h1m]
      _ = S0 * (2 * m) := by
          have h2m : m + m = 2 * m := by
            show m + m = (1 + 1) * m
            rw [add_mul, one_mul]
          rw [h2m]
      _ = 2 * m * S0 := mul_comm S0 (2 * m)
  have hS_lt : S_min < S_max := by
    apply lt_of_sub_pos
    rw [hS_diff]
    exact OrderedField.mul_pos (OrderedField.mul_pos two_pos hm) hS0
  have hW1 : W1 = ((S_max - S_min) * sq Qm) / 2 :=
    ((m174_open_pump_work_pos_on_pull S_min S_max Qm Qm Qm).2.1 hS_lt hQm).1
  have hnegQm : -Qm ≠ 0 := fun h => hQm (eq_zero_of_neg_eq_zero h)
  have hsq_neg : sq (-Qm) = sq Qm := by
    unfold sq
    exact neg_mul_neg Qm Qm
  have hW3 : W3 = ((S_max - S_min) * sq Qm) / 2 := by
    have h := ((m174_open_pump_work_pos_on_pull S_min S_max (-Qm) (-Qm) (-Qm)).2.1 hS_lt hnegQm).1
    rw [hsq_neg] at h
    exact h
  have h_half_add : ∀ x : F, x / 2 + x / 2 = x := by
    intro x
    rw [m174_div_add_div]
    have h2x : x + x = x * 2 := by
      show x + x = x * (1 + 1)
      rw [mul_add, mul_one]
    rw [h2x, mul_div_cancel_right x two_ne_zero]
  have hW_eq1 : W_cycle = (S_max - S_min) * sq Qm := by
    dsimp [W_cycle]
    rw [hW2, hW4, add_zero, add_zero, hW1, hW3, h_half_add]
  have hW_eq2 : W_cycle = 2 * m * S0 * sq Qm := by
    rw [hW_eq1, hS_diff]
  have hW_pos : (0 : F) < W_cycle := by
    rw [hW_eq2]
    exact OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hm) hS0)
      (sq_pos_of_ne_zero hQm)
  have hE0_pos : (0 : F) < E0 := div_pos (OrderedField.mul_pos hS0 (sq_pos_of_ne_zero hQm)) two_pos
  have h_ratio : W_cycle / E0 = 4 * m := by
    apply eq_of_mul_right_cancel (ne_of_gt hE0_pos)
    rw [div_mul_cancel W_cycle (ne_of_gt hE0_pos), hW_eq2]
    dsimp [E0]
    apply eq_of_mul_right_cancel two_ne_zero
    calc (2 * m * S0 * sq Qm) * 2
      _ = (2 * 2) * m * (S0 * sq Qm) := by
          rw [mul_comm (2 * m * S0 * sq Qm) 2, mul_assoc (2 * m) S0 (sq Qm),
              ← mul_assoc 2 (2 * m) (S0 * sq Qm), ← mul_assoc 2 2 m]
      _ = (4 * m) * (S0 * sq Qm) := by rw [m174_two_mul_two]
      _ = (4 * m) * (((S0 * sq Qm) / 2) * 2) := by rw [div_mul_cancel _ two_ne_zero]
      _ = (4 * m * ((S0 * sq Qm) / 2)) * 2 := (mul_assoc (4 * m) ((S0 * sq Qm) / 2) 2).symm
  exact ⟨hW_eq1, hW_eq2, hW_pos, h_ratio⟩

/-! ### Part 3: Exact 2ω₀ Parametric Power Balance & Bidirectional Self-Start Threshold `iff` -/

/-- Cycle-averaged `2ω₀` parametric pump power `P_pump = (m * w0 * S0 * A^2) / 4`. -/
def m174_pump_power_2w0 (m w0 S0 A : F) : F :=
  (m * w0 * S0 * sq A) / 4

/-- Cycle-averaged Joule dissipation power `P_diss = (R * w0^2 * A^2) / 2`. -/
def m174_diss_power (R w0 A : F) : F :=
  (R * sq w0 * sq A) / 2

/-- Resonator quality factor `Q = (w0 * L) / R`. -/
def m174_quality_factor (w0 L R : F) : F :=
  (w0 * L) / R

/-- Parametric negative resistance `R_neg = (m * w0 * L) / 2`. -/
def m174_parametric_neg_resistance (m w0 L : F) : F :=
  (m * w0 * L) / 2

/-- **Theorem 5 (`m174_2w0_parametric_power_balance_factorization`)**:
    From exact resonance `sq w0 * L = S0` and `Q = (w0 * L) / R` (`w0 > 0, L > 0, R > 0`):
    1. Dual quality-factor identity `Q = S0 / (w0 * R)`.
    2. Exact power-balance factorization:
       `P_pump - P_diss = ((w0 * S0 * sq A) / 4) * (m - 2 / Q)`.
    3. Exact effective-resistance representation `R_eff = R - R_neg`:
       `P_pump - P_diss = -(((R - R_neg) * sq w0 * sq A) / 2)`. -/
theorem m174_2w0_parametric_power_balance_factorization
    (m w0 L S0 R A : F)
    (hw0 : (0 : F) < w0) (hL : (0 : F) < L) (hR : (0 : F) < R)
    (h_res : sq w0 * L = S0) :
    let Q := m174_quality_factor w0 L R
    let R_neg := m174_parametric_neg_resistance m w0 L
    Q = S0 / (w0 * R) ∧
    m174_pump_power_2w0 m w0 S0 A - m174_diss_power R w0 A =
      ((w0 * S0 * sq A) / 4) * (m - 2 / Q) ∧
    m174_pump_power_2w0 m w0 S0 A - m174_diss_power R w0 A =
      -(((R - R_neg) * sq w0 * sq A) / 2) := by
  intro Q R_neg
  have hw0_ne : w0 ≠ 0 := ne_of_gt hw0
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hQ_pos : (0 : F) < Q := div_pos (OrderedField.mul_pos hw0 hL) hR
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
  have hQ_dual : Q = S0 / (w0 * R) := by
    dsimp [Q, m174_quality_factor]
    rw [← h_res]
    unfold sq
    calc (w0 * L) / R
      _ = ((w0 * L) * w0) / (R * w0) := (m174_div_cancel_right_mul (w0 * L) R w0 hR_ne hw0_ne).symm
      _ = (w0 * w0 * L) / (w0 * R) := by
          rw [mul_comm (w0 * L) w0, ← mul_assoc w0 w0 L, mul_comm R w0]
  have h2_div_Q : 2 / Q = (2 * R) / (w0 * L) := by
    apply eq_of_mul_right_cancel hQ_ne
    rw [div_mul_cancel 2 hQ_ne]
    dsimp [Q, m174_quality_factor]
    rw [m174_div_mul_div (2 * R) (w0 * L) (w0 * L) R (mul_ne_zero hw0_ne hL_ne) hR_ne]
    symm
    calc (2 * R * (w0 * L)) / (w0 * L * R)
      _ = (2 * (w0 * L * R)) / (w0 * L * R) := by
          rw [mul_assoc 2 R (w0 * L), mul_comm R (w0 * L)]
      _ = 2 := mul_div_cancel_right 2 (mul_ne_zero (mul_ne_zero hw0_ne hL_ne) hR_ne)
  have hS0_div_Q : (S0 / 4) * (2 / Q) = (R * w0) / 2 := by
    rw [h2_div_Q, ← h_res]
    unfold sq
    rw [m174_div_mul_div (w0 * w0 * L) 4 (2 * R) (w0 * L) four_ne_zero (mul_ne_zero hw0_ne hL_ne)]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel (R * w0) two_ne_zero]
    apply eq_of_mul_right_cancel (mul_ne_zero four_ne_zero (mul_ne_zero hw0_ne hL_ne))
    calc ((w0 * w0 * L * (2 * R)) / (4 * (w0 * L)) * 2) * (4 * (w0 * L))
      _ = ((w0 * w0 * L * (2 * R)) / (4 * (w0 * L))) * (4 * (w0 * L)) * 2 := by
          rw [mul_assoc, mul_comm 2 (4 * (w0 * L)), ← mul_assoc]
      _ = (w0 * w0 * L * (2 * R)) * 2 := by
          rw [div_mul_cancel _ (mul_ne_zero four_ne_zero (mul_ne_zero hw0_ne hL_ne))]
      _ = (R * w0) * (4 * (w0 * L)) := by
          calc (w0 * w0 * L * (2 * R)) * 2
            _ = (w0 * (w0 * L)) * ((2 * R) * 2) := by
                rw [mul_assoc w0 w0 L, mul_assoc (w0 * (w0 * L)) (2 * R) 2]
            _ = (w0 * (w0 * L)) * (R * 4) := by
                rw [mul_comm 2 R, mul_assoc R 2 2, m174_two_mul_two]
            _ = (R * w0) * (4 * (w0 * L)) := by
                rw [mul_mul_mul_comm w0 (w0 * L) R 4, mul_comm w0 R, mul_comm (w0 * L) 4]
  have h_diss_eq : m174_diss_power R w0 A = ((w0 * S0 * sq A) / 4) * (2 / Q) := by
    unfold m174_diss_power sq
    calc (R * (w0 * w0) * (A * A)) / 2
      _ = ((R * w0) / 2) * (w0 * (A * A)) := by
          rw [← mul_assoc R w0 w0, mul_assoc (R * w0) w0 (A * A),
              div_eq_mul_inv, div_eq_mul_inv, mul_assoc (R * w0) (w0 * (A * A)) (inv 2),
              mul_comm (w0 * (A * A)) (inv 2), ← mul_assoc (R * w0) (inv 2) (w0 * (A * A))]
      _ = ((S0 / 4) * (2 / Q)) * (w0 * (A * A)) := by rw [← hS0_div_Q]
      _ = ((w0 * S0 * (A * A)) / 4) * (2 / Q) := by
          rw [mul_assoc (S0 / 4) (2 / Q) (w0 * (A * A)), mul_comm (2 / Q) (w0 * (A * A)),
              ← mul_assoc (S0 / 4) (w0 * (A * A)) (2 / Q)]
          have h_re : (S0 / 4) * (w0 * (A * A)) = (w0 * S0 * (A * A)) / 4 := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc S0 (inv 4) (w0 * (A * A)),
                mul_comm (inv 4) (w0 * (A * A)), ← mul_assoc S0 (w0 * (A * A)) (inv 4),
                ← mul_assoc S0 w0 (A * A), mul_comm S0 w0]
          rw [h_re]
  have h_pump_eq : m174_pump_power_2w0 m w0 S0 A = ((w0 * S0 * sq A) / 4) * m := by
    unfold m174_pump_power_2w0
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc (w0 * S0 * sq A) (inv 4) m,
        mul_comm (inv 4) m, ← mul_assoc (w0 * S0 * sq A) m (inv 4),
        mul_comm (w0 * S0 * sq A) m, ← mul_assoc m (w0 * S0) (sq A), ← mul_assoc m w0 S0]
  have h_fact :
      m174_pump_power_2w0 m w0 S0 A - m174_diss_power R w0 A =
        ((w0 * S0 * sq A) / 4) * (m - 2 / Q) := by
    rw [h_pump_eq, h_diss_eq, ← mul_sub]
  have h_pump_Rneg : m174_pump_power_2w0 m w0 S0 A = (R_neg * sq w0 * sq A) / 2 := by
    unfold m174_pump_power_2w0
    dsimp [R_neg, m174_parametric_neg_resistance]
    rw [← h_res]
    apply eq_of_mul_right_cancel four_ne_zero
    rw [div_mul_cancel _ four_ne_zero]
    rw [← m174_two_mul_two, ← mul_assoc (((m * w0 * L) / 2) * sq w0 * sq A / 2) 2 2,
        div_mul_cancel _ two_ne_zero]
    calc (m * w0 * (sq w0 * L) * sq A)
      _ = (m * w0 * L) * sq w0 * sq A := by
          rw [mul_comm (sq w0) L, ← mul_assoc (m * w0) L (sq w0)]
      _ = (((m * w0 * L) / 2) * 2) * sq w0 * sq A := by
          rw [div_mul_cancel _ two_ne_zero]
      _ = ((m * w0 * L) / 2) * sq w0 * sq A * 2 := by
          rw [mul_assoc ((m * w0 * L) / 2) 2 (sq w0), mul_comm 2 (sq w0),
              ← mul_assoc ((m * w0 * L) / 2) (sq w0) 2,
              mul_assoc (((m * w0 * L) / 2) * sq w0) 2 (sq A), mul_comm 2 (sq A),
              ← mul_assoc (((m * w0 * L) / 2) * sq w0) (sq A) 2]
  have h_reff :
      m174_pump_power_2w0 m w0 S0 A - m174_diss_power R w0 A =
        -(((R - R_neg) * sq w0 * sq A) / 2) := by
    rw [h_pump_Rneg]
    unfold m174_diss_power
    calc (R_neg * sq w0 * sq A) / 2 - (R * sq w0 * sq A) / 2
      _ = (R_neg * sq w0 * sq A - R * sq w0 * sq A) / 2 := m174_div_sub_div _ _ 2
      _ = ((R_neg - R) * sq w0 * sq A) / 2 := by rw [← sub_mul, ← sub_mul]
      _ = (-((R - R_neg) * sq w0 * sq A)) / 2 := by
          rw [← neg_sub R R_neg, neg_mul, neg_mul]
      _ = -(((R - R_neg) * sq w0 * sq A) / 2) := by
          rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
  exact ⟨hQ_dual, h_fact, h_reff⟩

/-- **Theorem 6 (`m174_parametric_self_start_threshold_iff`)**:
    Bidirectional `2ω₀` parametric self-start threshold equivalence for any `w0 > 0, L > 0, R > 0`,
    `sq w0 * L = S0`, and nonzero oscillation amplitude `A ≠ 0`:
    1. `P_pump > P_diss ↔ m > 2 / Q`
    2. `P_pump = P_diss ↔ m = 2 / Q`
    3. `P_pump < P_diss ↔ m < 2 / Q`
    4. `R - R_neg < 0 ↔ m > 2 / Q`. -/
theorem m174_parametric_self_start_threshold_iff
    (m w0 L S0 R A : F)
    (hw0 : (0 : F) < w0) (hL : (0 : F) < L) (hR : (0 : F) < R) (hA : A ≠ 0)
    (h_res : sq w0 * L = S0) :
    let Q := m174_quality_factor w0 L R
    let R_neg := m174_parametric_neg_resistance m w0 L
    (m174_diss_power R w0 A < m174_pump_power_2w0 m w0 S0 A ↔ 2 / Q < m) ∧
    (m174_pump_power_2w0 m w0 S0 A = m174_diss_power R w0 A ↔ m = 2 / Q) ∧
    (m174_pump_power_2w0 m w0 S0 A < m174_diss_power R w0 A ↔ m < 2 / Q) ∧
    (R - R_neg < 0 ↔ 2 / Q < m) := by
  intro Q R_neg
  have hS0 : (0 : F) < S0 := by
    rw [← h_res]
    exact OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hw0)) hL
  have hc_pos : (0 : F) < (w0 * S0 * sq A) / 4 :=
    div_pos (OrderedField.mul_pos (OrderedField.mul_pos hw0 hS0) (sq_pos_of_ne_zero hA)) four_pos
  have hd_pos : (0 : F) < (sq w0 * sq A) / 2 :=
    div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hw0)) (sq_pos_of_ne_zero hA)) two_pos
  have hbal := m174_2w0_parametric_power_balance_factorization m w0 L S0 R A hw0 hL hR h_res
  have h_gt : m174_diss_power R w0 A < m174_pump_power_2w0 m w0 S0 A ↔ 2 / Q < m := by
    constructor
    · intro h
      have hpos : (0 : F) < ((w0 * S0 * sq A) / 4) * (m - 2 / Q) := by
        rw [← hbal.2.1]
        exact sub_pos_of_lt h
      exact lt_of_sub_pos ((m174_mul_pos_iff_of_pos_left hc_pos).mp hpos)
    · intro h
      have hpos : (0 : F) < m174_pump_power_2w0 m w0 S0 A - m174_diss_power R w0 A := by
        rw [hbal.2.1]
        exact OrderedField.mul_pos hc_pos (sub_pos_of_lt h)
      exact lt_of_sub_pos hpos
  have h_eq : m174_pump_power_2w0 m w0 S0 A = m174_diss_power R w0 A ↔ m = 2 / Q := by
    constructor
    · intro h
      have h0 : ((w0 * S0 * sq A) / 4) * (m - 2 / Q) = 0 := by
        rw [← hbal.2.1, h, sub_self]
      exact sub_eq_zero_iff.mp ((m174_mul_eq_zero_iff_of_pos_left hc_pos).mp h0)
    · intro h
      apply sub_eq_zero_iff.mp
      rw [hbal.2.1, h, sub_self, mul_zero]
  have h_lt : m174_pump_power_2w0 m w0 S0 A < m174_diss_power R w0 A ↔ m < 2 / Q := by
    constructor
    · intro h
      have hneg : ((w0 * S0 * sq A) / 4) * (m - 2 / Q) < 0 := by
        rw [← hbal.2.1]
        exact m174_sub_neg_of_lt h
      exact m174_lt_of_sub_neg ((m174_mul_neg_iff_of_pos_left hc_pos).mp hneg)
    · intro h
      have hneg : m174_pump_power_2w0 m w0 S0 A - m174_diss_power R w0 A < 0 := by
        rw [hbal.2.1]
        exact (m174_mul_neg_iff_of_pos_left hc_pos).mpr (m174_sub_neg_of_lt h)
      exact m174_lt_of_sub_neg hneg
  have h_reff_p : R - R_neg < 0 ↔ m174_diss_power R w0 A < m174_pump_power_2w0 m w0 S0 A := by
    constructor
    · intro hr
      have hpos : (0 : F) < m174_pump_power_2w0 m w0 S0 A - m174_diss_power R w0 A := by
        rw [hbal.2.2]
        have hmul_neg : ((R - R_neg) * sq w0 * sq A) / 2 < 0 := by
          have hrew : ((R - R_neg) * sq w0 * sq A) / 2 = ((sq w0 * sq A) / 2) * (R - R_neg) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc (R - R_neg) (sq w0) (sq A),
                mul_comm (R - R_neg) (sq w0 * sq A), mul_assoc (sq w0 * sq A) (R - R_neg) (inv 2),
                mul_comm (R - R_neg) (inv 2), ← mul_assoc (sq w0 * sq A) (inv 2) (R - R_neg)]
          rw [hrew]
          exact (m174_mul_neg_iff_of_pos_left hd_pos).mpr hr
        exact neg_pos_of_neg hmul_neg
      exact lt_of_sub_pos hpos
    · intro hp
      have hpos : (0 : F) < -(((R - R_neg) * sq w0 * sq A) / 2) := by
        rw [← hbal.2.2]
        exact sub_pos_of_lt hp
      have hneg : ((sq w0 * sq A) / 2) * (R - R_neg) < 0 := by
        have h1 := m174_neg_lt_zero_of_pos hpos
        rw [neg_neg] at h1
        have hrew : ((R - R_neg) * sq w0 * sq A) / 2 = ((sq w0 * sq A) / 2) * (R - R_neg) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc (R - R_neg) (sq w0) (sq A),
              mul_comm (R - R_neg) (sq w0 * sq A), mul_assoc (sq w0 * sq A) (R - R_neg) (inv 2),
              mul_comm (R - R_neg) (inv 2), ← mul_assoc (sq w0 * sq A) (inv 2) (R - R_neg)]
        rw [← hrew]
        exact h1
      exact (m174_mul_neg_iff_of_pos_left hd_pos).mp hneg
  exact ⟨h_gt, h_eq, h_lt, Iff.trans h_reff_p h_gt⟩

/-! ### Part 4: Sub-Threshold Monotonic Decay, Super-Threshold Cubic Varactor Limit Cycle & Work Accounting -/

/-- **Theorem 7 (`m174_sub_threshold_monotonic_energy_decay`)**:
    Below threshold (`m < 2 / Q`) with `w0 > 0, L > 0, R > 0, sq w0 * L = S0, A ≠ 0, dT > 0`:
    1. Net cycle energy change `dT * (P_pump - P_diss) < 0`, so `E1 = E0 + dT * (P_pump - P_diss) < E0`.
    2. For a geometric cycle envelope update `E_next = (1 - gamma) * E_curr` with
       `gamma = (dT * w0 * (2 / Q - m)) / 2`, whenever `0 < E_curr` and `gamma < 1`:
       `0 < gamma`, `0 < E_next`, and `E_next < E_curr` (strict monotonic decay toward zero). -/
theorem m174_sub_threshold_monotonic_energy_decay
    (m w0 L S0 R A dT E0 : F)
    (hw0 : (0 : F) < w0) (hL : (0 : F) < L) (hR : (0 : F) < R) (hA : A ≠ 0)
    (hdT : (0 : F) < dT) (h_res : sq w0 * L = S0)
    (h_sub : m < 2 / m174_quality_factor w0 L R) :
    let dE := dT * (m174_pump_power_2w0 m w0 S0 A - m174_diss_power R w0 A)
    let gamma := (dT * w0 * (2 / m174_quality_factor w0 L R - m)) / 2
    dE < 0 ∧
    E0 + dE < E0 ∧
    (0 : F) < gamma ∧
    ((0 : F) < E0 → gamma < 1 → (0 : F) < (1 - gamma) * E0 ∧ (1 - gamma) * E0 < E0) := by
  intro dE gamma
  have hlt := (m174_parametric_self_start_threshold_iff m w0 L S0 R A hw0 hL hR hA h_res).2.2.1.mpr h_sub
  have hdE_neg : dE < 0 := (m174_mul_neg_iff_of_pos_left hdT).mpr (m174_sub_neg_of_lt hlt)
  have hE1_lt : E0 + dE < E0 := by
    have h := OrderedField.add_lt_add_left hdE_neg E0
    rw [add_zero] at h
    exact h
  have hgamma_pos : (0 : F) < gamma :=
    div_pos (OrderedField.mul_pos (OrderedField.mul_pos hdT hw0) (sub_pos_of_lt h_sub)) two_pos
  refine ⟨hdE_neg, hE1_lt, hgamma_pos, ?_⟩
  intro hE0 hgamma_lt1
  have hpos_next : (0 : F) < (1 - gamma) * E0 :=
    OrderedField.mul_pos (sub_pos_of_lt hgamma_lt1) hE0
  have hlt_next : (1 - gamma) * E0 < E0 := by
    have h1g : 1 - gamma < 1 := by
      have h := OrderedField.add_lt_add_left (m174_neg_lt_zero_of_pos hgamma_pos) 1
      rw [add_zero, ← sub_eq_add_neg] at h
      exact h
    have h := mul_lt_mul_of_pos_right h1g hE0
    rw [one_mul] at h
    exact h
  exact ⟨hpos_next, hlt_next⟩

/-- Cubic varactor-detuned effective parametric pump power at squared amplitude `A2`:
    `P_pump_detuned(A2) = ((w0 * S0 * A2) / 4) * (m - kappa * A2)`. -/
def m174_detuned_pump_power (m kappa w0 S0 A2 : F) : F :=
  ((w0 * S0 * A2) / 4) * (m - kappa * A2)

/-- Total linear dissipation power at squared amplitude `A2` across coil, diode, and load:
    `P_diss_tot(A2) = ((R_coil + R_diode + R_load) * sq w0 * A2) / 2`. -/
def m174_total_diss_power_sq (R_coil R_diode R_load w0 A2 : F) : F :=
  ((R_coil + R_diode + R_load) * sq w0 * A2) / 2

/-- **Theorem 8 (`m174_super_threshold_varactor_detuning_limit_cycle`)**:
    Above loaded threshold (`2 / Q_tot < m`) with cubic varactor detuning `kappa > 0`,
    `R_tot = R_coil + R_diode + R_load > 0`, `R_load > 0`, `sq w0 * L = S0`:
    1. Exact rational steady-state squared amplitude `A2_star = (m - 2 / Q_tot) / kappa > 0`.
    2. Exact limit-cycle power balance `P_pump_detuned(A2_star) = P_diss_tot(A2_star)`.
    3. Strictly positive delivered load power
       `P_load = (R_load * sq w0 * A2_star) / 2 > 0`.
    4. Attracting stability: for `0 < A2 < A2_star`, `P_pump_detuned(A2) > P_diss_tot(A2)` (growth);
       for `A2_star < A2`, `P_pump_detuned(A2) < P_diss_tot(A2)` (contraction). -/
theorem m174_super_threshold_varactor_detuning_limit_cycle
    (m kappa w0 L S0 R_coil R_diode R_load : F)
    (hw0 : (0 : F) < w0) (hL : (0 : F) < L) (hkappa : (0 : F) < kappa)
    (hRtot : (0 : F) < R_coil + R_diode + R_load) (hRload : (0 : F) < R_load)
    (h_res : sq w0 * L = S0)
    (h_sup : 2 / m174_quality_factor w0 L (R_coil + R_diode + R_load) < m) :
    let R_tot := R_coil + R_diode + R_load
    let Q_tot := m174_quality_factor w0 L R_tot
    let A2_star := (m - 2 / Q_tot) / kappa
    let P_load := (R_load * sq w0 * A2_star) / 2
    (0 : F) < A2_star ∧
    m174_detuned_pump_power m kappa w0 S0 A2_star =
      m174_total_diss_power_sq R_coil R_diode R_load w0 A2_star ∧
    (0 : F) < P_load ∧
    (∀ A2 : F, (0 : F) < A2 → A2 < A2_star →
      m174_total_diss_power_sq R_coil R_diode R_load w0 A2 <
        m174_detuned_pump_power m kappa w0 S0 A2) ∧
    (∀ A2 : F, A2_star < A2 →
      m174_detuned_pump_power m kappa w0 S0 A2 <
        m174_total_diss_power_sq R_coil R_diode R_load w0 A2) := by
  intro R_tot Q_tot A2_star P_load
  have hS0 : (0 : F) < S0 := by
    rw [← h_res]
    exact OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hw0)) hL
  have hA2_pos : (0 : F) < A2_star := div_pos (sub_pos_of_lt h_sup) hkappa
  have h_diss_factor : ∀ A2 : F,
      m174_total_diss_power_sq R_coil R_diode R_load w0 A2 =
        ((w0 * S0 * A2) / 4) * (2 / Q_tot) := by
    intro A2
    have hbal1 := m174_2w0_parametric_power_balance_factorization 0 w0 L S0 R_tot 1 hw0 hL hRtot h_res
    have h1 : m174_diss_power R_tot w0 1 = ((w0 * S0 * sq (1 : F)) / 4) * (2 / Q_tot) := by
      have hsub := hbal1.2.1
      unfold m174_pump_power_2w0 at hsub
      rw [zero_mul, zero_mul, zero_mul, div_eq_mul_inv, zero_mul,
          sub_eq_add_neg 0 _, zero_add, sub_eq_add_neg 0 _, zero_add, mul_neg] at hsub
      have hneg := congrArg (fun x : F => -x) hsub
      dsimp at hneg
      rw [neg_neg, neg_neg] at hneg
      exact hneg
    unfold m174_diss_power sq at h1
    rw [mul_one, mul_one, mul_one] at h1
    unfold m174_total_diss_power_sq sq
    calc (R_tot * (w0 * w0) * A2) / 2
      _ = ((R_tot * (w0 * w0)) / 2) * A2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc (R_tot * (w0 * w0)) A2 (inv 2),
              mul_comm A2 (inv 2), ← mul_assoc (R_tot * (w0 * w0)) (inv 2) A2]
      _ = (((w0 * S0) / 4) * (2 / Q_tot)) * A2 := by rw [h1]
      _ = ((w0 * S0 * A2) / 4) * (2 / Q_tot) := by
          rw [mul_assoc ((w0 * S0) / 4) (2 / Q_tot) A2, mul_comm (2 / Q_tot) A2,
              ← mul_assoc ((w0 * S0) / 4) A2 (2 / Q_tot),
              div_eq_mul_inv (w0 * S0) 4, div_eq_mul_inv (w0 * S0 * A2) 4,
              mul_assoc (w0 * S0) (inv 4) A2,
              mul_comm (inv 4) A2, ← mul_assoc (w0 * S0) A2 (inv 4)]
  have h_diff_factor : ∀ A2 : F,
      m174_detuned_pump_power m kappa w0 S0 A2 -
        m174_total_diss_power_sq R_coil R_diode R_load w0 A2 =
      ((w0 * S0 * A2) / 4) * (kappa * (A2_star - A2)) := by
    intro A2
    rw [h_diss_factor A2]
    unfold m174_detuned_pump_power
    rw [← mul_sub]
    have h_inner : (m - kappa * A2) - 2 / Q_tot = kappa * (A2_star - A2) := by
      rw [mul_sub]
      have hkA : kappa * A2_star = m - 2 / Q_tot :=
        mul_div_cancel_left (m - 2 / Q_tot) (ne_of_gt hkappa)
      rw [hkA, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          add_assoc m (-(kappa * A2)) (-(2 / Q_tot)),
          add_comm (-(kappa * A2)) (-(2 / Q_tot)),
          ← add_assoc m (-(2 / Q_tot)) (-(kappa * A2))]
    rw [h_inner]
  have h_eq_star :
      m174_detuned_pump_power m kappa w0 S0 A2_star =
        m174_total_diss_power_sq R_coil R_diode R_load w0 A2_star := by
    apply sub_eq_zero_iff.mp
    rw [h_diff_factor A2_star, sub_self, mul_zero, mul_zero]
  have h_Pload_pos : (0 : F) < P_load :=
    div_pos (OrderedField.mul_pos (OrderedField.mul_pos hRload (sq_pos_of_ne_zero (ne_of_gt hw0))) hA2_pos) two_pos
  refine ⟨hA2_pos, h_eq_star, h_Pload_pos, ?_, ?_⟩
  · intro A2 hA2 hlt
    apply lt_of_sub_pos
    rw [h_diff_factor A2]
    exact OrderedField.mul_pos
      (div_pos (OrderedField.mul_pos (OrderedField.mul_pos hw0 hS0) hA2) four_pos)
      (OrderedField.mul_pos hkappa (sub_pos_of_lt hlt))
  · intro A2 hgt
    have hA2 : (0 : F) < A2 := OrderedField.lt_trans hA2_pos hgt
    apply m174_lt_of_sub_neg
    rw [h_diff_factor A2]
    have hc : (0 : F) < (w0 * S0 * A2) / 4 :=
      div_pos (OrderedField.mul_pos (OrderedField.mul_pos hw0 hS0) hA2) four_pos
    exact (m174_mul_neg_iff_of_pos_left hc).mpr
      ((m174_mul_neg_iff_of_pos_left hkappa).mpr (m174_sub_neg_of_lt hgt))

/-- **Theorem 9 (`m174_open_mechanical_to_electrical_work_accounting`)**:
    On the steady-state super-threshold limit cycle `A2_star`, the mechanical pump power
    `P_mech = P_pump_detuned(A2_star)` splits identically into coil, diode, and load power:
    1. `P_mech = P_coil + P_diode + P_load`.
    2. Strictly sub-unity conversion efficiency: when `R_coil + R_diode > 0` and `R_load > 0`,
       `P_load < P_mech` and `P_load / P_mech = R_load / (R_coil + R_diode + R_load) < 1`. -/
theorem m174_open_mechanical_to_electrical_work_accounting
    (m kappa w0 L S0 R_coil R_diode R_load : F)
    (hw0 : (0 : F) < w0) (hL : (0 : F) < L) (hkappa : (0 : F) < kappa)
    (hRloss : (0 : F) < R_coil + R_diode) (hRload : (0 : F) < R_load)
    (h_res : sq w0 * L = S0)
    (h_sup : 2 / m174_quality_factor w0 L (R_coil + R_diode + R_load) < m) :
    let R_tot := R_coil + R_diode + R_load
    let A2_star := (m - 2 / m174_quality_factor w0 L R_tot) / kappa
    let P_mech := m174_detuned_pump_power m kappa w0 S0 A2_star
    let P_coil := (R_coil * sq w0 * A2_star) / 2
    let P_diode := (R_diode * sq w0 * A2_star) / 2
    let P_load := (R_load * sq w0 * A2_star) / 2
    P_mech = P_coil + P_diode + P_load ∧
    P_load < P_mech ∧
    P_load / P_mech = R_load / R_tot ∧
    P_load / P_mech < 1 := by
  intro R_tot A2_star P_mech P_coil P_diode P_load
  have hRtot : (0 : F) < R_tot := add_pos hRloss hRload
  have hlc := m174_super_threshold_varactor_detuning_limit_cycle
    m kappa w0 L S0 R_coil R_diode R_load hw0 hL hkappa hRtot hRload h_res h_sup
  have hA2_pos : (0 : F) < A2_star := hlc.1
  have h_split : P_mech = P_coil + P_diode + P_load := by
    dsimp [P_mech, P_coil, P_diode, P_load]
    rw [hlc.2.1]
    unfold m174_total_diss_power_sq
    rw [add_mul, add_mul, add_mul, add_mul, m174_div_add_div, m174_div_add_div]
  have h_wA_pos : (0 : F) < (sq w0 * A2_star) / 2 :=
    div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hw0)) hA2_pos) two_pos
  have h_loss_pos : (0 : F) < P_coil + P_diode := by
    dsimp [P_coil, P_diode]
    rw [m174_div_add_div, ← add_mul, ← add_mul,
        mul_assoc (R_coil + R_diode) (sq w0) A2_star, m174_mul_div_assoc]
    exact OrderedField.mul_pos hRloss h_wA_pos
  have h_Pload_lt : P_load < P_mech := by
    rw [h_split]
    have h := OrderedField.add_lt_add_left h_loss_pos P_load
    rw [add_zero, add_comm P_load (P_coil + P_diode)] at h
    exact h
  have h_eff : P_load / P_mech = R_load / R_tot := by
    dsimp [P_load, P_mech]
    rw [hlc.2.1]
    unfold m174_total_diss_power_sq
    rw [mul_assoc R_load (sq w0) A2_star, m174_mul_div_assoc R_load (sq w0 * A2_star) 2,
        mul_assoc R_tot (sq w0) A2_star, m174_mul_div_assoc R_tot (sq w0 * A2_star) 2]
    exact m174_div_cancel_right_mul R_load R_tot ((sq w0 * A2_star) / 2)
      (ne_of_gt hRtot) (ne_of_gt h_wA_pos)
  have h_eff_lt1 : P_load / P_mech < 1 := by
    rw [h_eff]
    have hRlt : R_load < R_tot := by
      dsimp [R_tot]
      have h := OrderedField.add_lt_add_left hRloss R_load
      rw [add_zero, add_comm R_load (R_coil + R_diode)] at h
      exact h
    have h := mul_lt_mul_of_pos_right hRlt (inv_pos hRtot)
    rw [mul_inv_cancel (ne_of_gt hRtot), ← div_eq_mul_inv] at h
    exact h
  exact ⟨h_split, h_Pload_lt, h_eff, h_eff_lt1⟩

/-! ### Part 5: Coupled Closed-Box Electromechanical Potential, Back-Action Force, Conservation, Decay & Ceiling -/

/-- Coupled closed-box electromechanical potential energy:
    `U(q, x) = (S0 * (1 + alpha * x) * q^2) / 2 + (k * x^2) / 2`. -/
def m174_coupled_potential (S0 alpha k q x : F) : F :=
  (S0 * (1 + alpha * x) * sq q) / 2 + (k * sq x) / 2

/-- Instantaneous emergent electrostatic back-action force on the modulator:
    `F_x(q) = -((S0 * alpha * q^2) / 2)`. -/
def m174_point_back_action_force (S0 alpha q : F) : F :=
  -((S0 * alpha * sq q) / 2)

/-- Discrete-gradient midpoint back-action force over step `(q0, q1)`:
    `F_back(q0, q1) = -((S0 * alpha * ((q0^2 + q1^2) / 2)) / 2)`. -/
def m174_step_back_action_force (S0 alpha q0 q1 : F) : F :=
  -((S0 * alpha * ((sq q0 + sq q1) / 2)) / 2)

/-- Total closed-box electromechanical Hamiltonian:
    `H_tot(q, i, x, v) = (L * i^2) / 2 + (M * v^2) / 2 + U(q, x)`. -/
def m174_closed_total_energy (L M S0 alpha k q i x v : F) : F :=
  (L * sq i) / 2 + (M * sq v) / 2 + m174_coupled_potential S0 alpha k q x

/-- Work done by the modulator on the electrical subsystem during step `(q0, x0) → (q1, x1)`. -/
def m174_port_work_on_elec (S0 alpha q0 q1 x0 x1 : F) : F :=
  m174_elastance_pump_work (S0 * (1 + alpha * x0)) (S0 * (1 + alpha * x1)) q0 q1

/-- Work done by the electrical back-action force on the modulator during step `(q0, x0) → (q1, x1)`. -/
def m174_port_work_on_mod (S0 alpha q0 q1 x0 x1 : F) : F :=
  m174_step_back_action_force S0 alpha q0 q1 * (x1 - x0)

/-- **Theorem 10 (`m174_closed_electromechanical_potential_and_back_action_force`)**:
    From the coupled potential `U(q, x) = (S0 * (1 + alpha * x) * q^2) / 2 + (k * x^2) / 2`:
    1. Exact discrete gradient decomposition:
       `U(q1, x1) - U(q0, x0) = S_bar * q_bar * (q1 - q0) + (k * x_bar - F_back) * (x1 - x0)`,
       where `S_bar = S0 * (1 + alpha * x_bar)` and `F_back = -((S0 * alpha * ((q0^2 + q1^2)/2)) / 2)`.
    2. At constant charge `q0 = q1 = q`, `F_back = F_x(q) = -((S0 * alpha * sq q) / 2)` and
       `U(q, x1) - U(q, x0) = (k * x_bar - F_x(q)) * (x1 - x0)`.
    3. For `S0 > 0, alpha > 0, q ≠ 0`, `F_x(q) < 0` (the electrostatic back-action opposes
       increasing `x`, i.e., opposes pulling the plates apart). -/
theorem m174_closed_electromechanical_potential_and_back_action_force
    (S0 alpha k q0 q1 x0 x1 q : F) :
    let qbar := (q0 + q1) / 2
    let xbar := (x0 + x1) / 2
    let Sbar := S0 * (1 + alpha * xbar)
    let F_back := m174_step_back_action_force S0 alpha q0 q1
    let F_pt := m174_point_back_action_force S0 alpha q
    m174_coupled_potential S0 alpha k q1 x1 - m174_coupled_potential S0 alpha k q0 x0 =
      (Sbar * qbar) * (q1 - q0) + (k * xbar - F_back) * (x1 - x0) ∧
    m174_step_back_action_force S0 alpha q q = F_pt ∧
    m174_coupled_potential S0 alpha k q x1 - m174_coupled_potential S0 alpha k q x0 =
      (k * xbar - F_pt) * (x1 - x0) ∧
    ((0 : F) < S0 → (0 : F) < alpha → q ≠ 0 → F_pt < 0) := by
  intro qbar xbar Sbar F_back F_pt
  have hS_avg : (S0 * (1 + alpha * x0) + S0 * (1 + alpha * x1)) / 2 = Sbar := by
    dsimp [Sbar, xbar]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero]
    calc S0 * (1 + alpha * x0) + S0 * (1 + alpha * x1)
      _ = S0 * ((1 + alpha * x0) + (1 + alpha * x1)) := (mul_add S0 _ _).symm
      _ = S0 * (2 + alpha * (x0 + x1)) := by
          rw [add_add_add_comm 1 (alpha * x0) 1 (alpha * x1), ← mul_add alpha x0 x1]
          rfl
      _ = S0 * ((1 + alpha * ((x0 + x1) / 2)) * 2) := by
          rw [add_mul, one_mul, mul_assoc alpha ((x0 + x1) / 2) 2,
              div_mul_cancel (x0 + x1) two_ne_zero]
      _ = (S0 * (1 + alpha * ((x0 + x1) / 2))) * 2 := (mul_assoc S0 _ 2).symm
  have hS_diff : S0 * (1 + alpha * x1) - S0 * (1 + alpha * x0) = S0 * alpha * (x1 - x0) := by
    calc S0 * (1 + alpha * x1) - S0 * (1 + alpha * x0)
      _ = S0 * ((1 + alpha * x1) - (1 + alpha * x0)) := (mul_sub S0 _ _).symm
      _ = S0 * (alpha * x1 - alpha * x0) := by
          rw [sub_eq_add_neg (1 + alpha * x1) (1 + alpha * x0), neg_add 1 (alpha * x0),
              add_add_add_comm 1 (alpha * x1) (-1) (-(alpha * x0)), add_neg_cancel 1,
              zero_add, ← sub_eq_add_neg]
      _ = S0 * (alpha * (x1 - x0)) := by rw [← mul_sub]
      _ = S0 * alpha * (x1 - x0) := (mul_assoc S0 alpha (x1 - x0)).symm
  have h_mech_quad : (k * sq x1) / 2 - (k * sq x0) / 2 = (k * xbar) * (x1 - x0) := by
    have hm := midpoint_quadratic_diff k x1 x0
    rw [add_comm x1 x0, mul_assoc k (x1 - x0) xbar, mul_comm (x1 - x0) xbar, ← mul_assoc k xbar (x1 - x0)] at hm
    exact hm
  have h_elec_quad := m174_discrete_gradient_time_varying_quad
    (S0 * (1 + alpha * x0)) (S0 * (1 + alpha * x1)) q0 q1
  have h_pump_neg_F :
      ((S0 * (1 + alpha * x1) - S0 * (1 + alpha * x0)) * ((sq q0 + sq q1) / 2)) / 2 =
        (-F_back) * (x1 - x0) := by
    dsimp [F_back, m174_step_back_action_force]
    rw [hS_diff, neg_neg]
    rw [mul_assoc (S0 * alpha) (x1 - x0) ((sq q0 + sq q1) / 2),
        mul_comm (x1 - x0) ((sq q0 + sq q1) / 2),
        ← mul_assoc (S0 * alpha) ((sq q0 + sq q1) / 2) (x1 - x0),
        div_eq_mul_inv (S0 * alpha * ((sq q0 + sq q1) / 2) * (x1 - x0)) 2,
        div_eq_mul_inv (S0 * alpha * ((sq q0 + sq q1) / 2)) 2,
        mul_assoc (S0 * alpha * ((sq q0 + sq q1) / 2)) (x1 - x0) (inv 2),
        mul_comm (x1 - x0) (inv 2),
        ← mul_assoc (S0 * alpha * ((sq q0 + sq q1) / 2)) (inv 2) (x1 - x0)]
  have h_grad :
      m174_coupled_potential S0 alpha k q1 x1 - m174_coupled_potential S0 alpha k q0 x0 =
        (Sbar * qbar) * (q1 - q0) + (k * xbar - F_back) * (x1 - x0) := by
    unfold m174_coupled_potential
    calc ((S0 * (1 + alpha * x1) * sq q1) / 2 + (k * sq x1) / 2) -
         ((S0 * (1 + alpha * x0) * sq q0) / 2 + (k * sq x0) / 2)
      _ = ((S0 * (1 + alpha * x1) * sq q1) / 2 - (S0 * (1 + alpha * x0) * sq q0) / 2) +
          ((k * sq x1) / 2 - (k * sq x0) / 2) := (sub_add_sub_comm _ _ _ _).symm
      _ = ((-F_back) * (x1 - x0) + (Sbar * qbar) * (q1 - q0)) + (k * xbar) * (x1 - x0) := by
          rw [h_elec_quad, hS_avg, h_pump_neg_F, h_mech_quad]
      _ = (Sbar * qbar) * (q1 - q0) + ((k * xbar) * (x1 - x0) + (-F_back) * (x1 - x0)) := by
          rw [add_comm ((-F_back) * (x1 - x0)) ((Sbar * qbar) * (q1 - q0)),
              add_assoc, add_comm ((-F_back) * (x1 - x0)) ((k * xbar) * (x1 - x0))]
      _ = (Sbar * qbar) * (q1 - q0) + (k * xbar - F_back) * (x1 - x0) := by
          rw [← add_mul, ← sub_eq_add_neg]
  have h_pt_eq : m174_step_back_action_force S0 alpha q q = F_pt := by
    unfold m174_step_back_action_force
    dsimp [F_pt, m174_point_back_action_force]
    have h2q : (sq q + sq q) / 2 = sq q := by
      have hsum : sq q + sq q = sq q * 2 := by
        show sq q + sq q = sq q * (1 + 1)
        rw [mul_add, mul_one]
      rw [hsum, mul_div_cancel_right (sq q) two_ne_zero]
    rw [h2q]
  have h_const_q :
      m174_coupled_potential S0 alpha k q x1 - m174_coupled_potential S0 alpha k q x0 =
        (k * xbar - F_pt) * (x1 - x0) := by
    have h := (m174_discrete_gradient_time_varying_quad
      (S0 * (1 + alpha * x0)) (S0 * (1 + alpha * x1)) q q)
    unfold m174_coupled_potential
    rw [← sub_add_sub_comm, h, sub_self, mul_zero, add_zero, h_mech_quad]
    have h2q : (sq q + sq q) / 2 = sq q := by
      have hsum : sq q + sq q = sq q * 2 := by
        show sq q + sq q = sq q * (1 + 1)
        rw [mul_add, mul_one]
      rw [hsum, mul_div_cancel_right (sq q) two_ne_zero]
    rw [h2q, hS_diff]
    have h_rew : (S0 * alpha * (x1 - x0) * sq q) / 2 = (-F_pt) * (x1 - x0) := by
      dsimp [F_pt, m174_point_back_action_force]
      rw [neg_neg, mul_assoc (S0 * alpha) (x1 - x0) (sq q), mul_comm (x1 - x0) (sq q),
          ← mul_assoc (S0 * alpha) (sq q) (x1 - x0),
          div_eq_mul_inv, div_eq_mul_inv,
          mul_assoc (S0 * alpha * sq q) (x1 - x0) (inv 2), mul_comm (x1 - x0) (inv 2),
          ← mul_assoc (S0 * alpha * sq q) (inv 2) (x1 - x0)]
    rw [h_rew, add_comm, ← add_mul, ← sub_eq_add_neg]
  refine ⟨h_grad, h_pt_eq, h_const_q, ?_⟩
  intro hS0 halpha hq
  dsimp [F_pt, m174_point_back_action_force]
  exact m174_neg_lt_zero_of_pos
    (div_pos (OrderedField.mul_pos (OrderedField.mul_pos hS0 halpha) (sq_pos_of_ne_zero hq)) two_pos)

/-- **Theorem 11 (`m174_closed_box_back_action_work_cancellation`)**:
    Across the coupled electromechanical port, the work injected into the electrical subsystem
    and the back-action work done on the modulator cancel identically:
    1. `ΔW_elec + ΔW_mod = 0` for all states `(q0, q1, x0, x1)`.
    2. On any nonzero pull (`S0 > 0, alpha > 0, x0 < x1, q0 ≠ 0 ∨ q1 ≠ 0`),
       `ΔW_elec > 0` and `ΔW_mod = -ΔW_elec < 0`. -/
theorem m174_closed_box_back_action_work_cancellation
    (S0 alpha q0 q1 x0 x1 : F) :
    m174_port_work_on_elec S0 alpha q0 q1 x0 x1 +
      m174_port_work_on_mod S0 alpha q0 q1 x0 x1 = 0 ∧
    ((0 : F) < S0 → (0 : F) < alpha → x0 < x1 → (q0 ≠ 0 ∨ q1 ≠ 0) →
      (0 : F) < m174_port_work_on_elec S0 alpha q0 q1 x0 x1 ∧
      m174_port_work_on_mod S0 alpha q0 q1 x0 x1 < 0) := by
  have hS_diff : S0 * (1 + alpha * x1) - S0 * (1 + alpha * x0) = S0 * alpha * (x1 - x0) := by
    calc S0 * (1 + alpha * x1) - S0 * (1 + alpha * x0)
      _ = S0 * ((1 + alpha * x1) - (1 + alpha * x0)) := (mul_sub S0 _ _).symm
      _ = S0 * (alpha * x1 - alpha * x0) := by
          rw [sub_eq_add_neg (1 + alpha * x1) (1 + alpha * x0), neg_add 1 (alpha * x0),
              add_add_add_comm 1 (alpha * x1) (-1) (-(alpha * x0)), add_neg_cancel 1,
              zero_add, ← sub_eq_add_neg]
      _ = S0 * (alpha * (x1 - x0)) := by rw [← mul_sub]
      _ = S0 * alpha * (x1 - x0) := (mul_assoc S0 alpha (x1 - x0)).symm
  have h_elec_eq :
      m174_port_work_on_elec S0 alpha q0 q1 x0 x1 =
        ((S0 * alpha * ((sq q0 + sq q1) / 2)) / 2) * (x1 - x0) := by
    unfold m174_port_work_on_elec m174_elastance_pump_work
    rw [hS_diff, mul_assoc (S0 * alpha) (x1 - x0) ((sq q0 + sq q1) / 2),
        mul_comm (x1 - x0) ((sq q0 + sq q1) / 2),
        ← mul_assoc (S0 * alpha) ((sq q0 + sq q1) / 2) (x1 - x0),
        div_eq_mul_inv (S0 * alpha * ((sq q0 + sq q1) / 2) * (x1 - x0)) 2,
        div_eq_mul_inv (S0 * alpha * ((sq q0 + sq q1) / 2)) 2,
        mul_assoc (S0 * alpha * ((sq q0 + sq q1) / 2)) (x1 - x0) (inv 2),
        mul_comm (x1 - x0) (inv 2),
        ← mul_assoc (S0 * alpha * ((sq q0 + sq q1) / 2)) (inv 2) (x1 - x0)]
  have h_mod_eq :
      m174_port_work_on_mod S0 alpha q0 q1 x0 x1 =
        -(m174_port_work_on_elec S0 alpha q0 q1 x0 x1) := by
    rw [h_elec_eq]
    unfold m174_port_work_on_mod m174_step_back_action_force
    exact neg_mul _ (x1 - x0)
  have h_cancel :
      m174_port_work_on_elec S0 alpha q0 q1 x0 x1 +
        m174_port_work_on_mod S0 alpha q0 q1 x0 x1 = 0 := by
    rw [h_mod_eq, add_neg_cancel]
  refine ⟨h_cancel, ?_⟩
  intro hS0 halpha hx hq
  have hS_lt : S0 * (1 + alpha * x0) < S0 * (1 + alpha * x1) := by
    apply lt_of_sub_pos
    rw [hS_diff]
    exact OrderedField.mul_pos (OrderedField.mul_pos hS0 halpha) (sub_pos_of_lt hx)
  have hpos : (0 : F) < m174_port_work_on_elec S0 alpha q0 q1 x0 x1 :=
    (m174_open_pump_work_pos_on_pull _ _ q0 q1 0).1 hS_lt hq
  refine ⟨hpos, ?_⟩
  rw [h_mod_eq]
  exact m174_neg_lt_zero_of_pos hpos

/-- Internal helper: exact coupled electromechanical step identity with optional external force `F_ext`,
    electrical resistance `R`, and mechanical damping `c_m`. -/
private theorem m174_coupled_step_general_identity
    (L M S0 alpha k R c_m F_ext dt q0 q1 i0 i1 x0 x1 v0 v1 : F)
    (h_qkin : q1 - q0 = dt * ((i0 + i1) / 2))
    (h_xkin : x1 - x0 = dt * ((v0 + v1) / 2))
    (h_kvl : L * (i1 - i0) + dt * (R * ((i0 + i1) / 2)) +
             dt * ((S0 * (1 + alpha * ((x0 + x1) / 2))) * ((q0 + q1) / 2)) = 0)
    (h_newton : M * (v1 - v0) + dt * (c_m * ((v0 + v1) / 2)) +
                dt * (k * ((x0 + x1) / 2)) =
                dt * (m174_step_back_action_force S0 alpha q0 q1 + F_ext)) :
    m174_closed_total_energy L M S0 alpha k q1 i1 x1 v1 -
      m174_closed_total_energy L M S0 alpha k q0 i0 x0 v0 =
    F_ext * (x1 - x0) - m174_joule_step dt R ((i0 + i1) / 2) -
      m174_joule_step dt c_m ((v0 + v1) / 2) := by
  let ibar : F := (i0 + i1) / 2
  let vbar : F := (v0 + v1) / 2
  let qbar : F := (q0 + q1) / 2
  let xbar : F := (x0 + x1) / 2
  let Sbar : F := S0 * (1 + alpha * xbar)
  let F_back : F := m174_step_back_action_force S0 alpha q0 q1
  have h_dL : (L * sq i1) / 2 - (L * sq i0) / 2 = L * (i1 - i0) * ibar := by
    have hm := midpoint_quadratic_diff L i1 i0
    rw [add_comm i1 i0] at hm
    exact hm
  have h_dM : (M * sq v1) / 2 - (M * sq v0) / 2 = M * (v1 - v0) * vbar := by
    have hm := midpoint_quadratic_diff M v1 v0
    rw [add_comm v1 v0] at hm
    exact hm
  have h_dU := (m174_closed_electromechanical_potential_and_back_action_force
    S0 alpha k q0 q1 x0 x1 0).1
  have h_elec_part :
      L * (i1 - i0) * ibar + (Sbar * qbar) * (q1 - q0) = -(m174_joule_step dt R ibar) := by
    have h_rearr : L * (i1 - i0) + dt * (Sbar * qbar) = -(dt * (R * ibar)) := by
      apply eq_neg_of_add_eq_zero
      rw [add_comm (dt * (R * ibar)) (L * (i1 - i0) + dt * (Sbar * qbar)),
          add_assoc (L * (i1 - i0)), add_comm (dt * (Sbar * qbar)) (dt * (R * ibar)), ← add_assoc]
      exact h_kvl
    calc L * (i1 - i0) * ibar + (Sbar * qbar) * (q1 - q0)
      _ = L * (i1 - i0) * ibar + (Sbar * qbar) * (dt * ibar) := by rw [h_qkin]
      _ = L * (i1 - i0) * ibar + (dt * (Sbar * qbar)) * ibar := by
          rw [mul_comm (Sbar * qbar) (dt * ibar), mul_assoc dt ibar (Sbar * qbar),
              mul_comm ibar (Sbar * qbar), ← mul_assoc dt (Sbar * qbar) ibar]
      _ = (L * (i1 - i0) + dt * (Sbar * qbar)) * ibar := (add_mul _ _ ibar).symm
      _ = (-(dt * (R * ibar))) * ibar := by rw [h_rearr]
      _ = -(dt * (R * sq ibar)) := by
          rw [neg_mul]
          unfold sq
          rw [mul_assoc dt (R * ibar) ibar, mul_assoc R ibar ibar]
  have h_mech_part :
      M * (v1 - v0) * vbar + (k * xbar - F_back) * (x1 - x0) =
        F_ext * (x1 - x0) - m174_joule_step dt c_m vbar := by
    have h_rearr :
        M * (v1 - v0) + dt * (k * xbar - F_back) = dt * F_ext - dt * (c_m * vbar) := by
      have h1 : M * (v1 - v0) + dt * (c_m * vbar) + dt * (k * xbar) =
                dt * F_back + dt * F_ext := by
        rw [← mul_add dt F_back F_ext]
        exact h_newton
      apply add_right_cancel (c := dt * (c_m * vbar) + dt * F_back)
      calc (M * (v1 - v0) + dt * (k * xbar - F_back)) + (dt * (c_m * vbar) + dt * F_back)
        _ = (M * (v1 - v0) + (dt * (k * xbar) - dt * F_back)) + (dt * (c_m * vbar) + dt * F_back) := by
            rw [mul_sub dt (k * xbar) F_back]
        _ = (M * (v1 - v0) + dt * (c_m * vbar)) + ((dt * (k * xbar) - dt * F_back) + dt * F_back) :=
            add_add_add_comm _ _ _ _
        _ = M * (v1 - v0) + dt * (c_m * vbar) + dt * (k * xbar) := by rw [sub_add_cancel]
        _ = dt * F_back + dt * F_ext := h1
        _ = (dt * F_ext - dt * (c_m * vbar)) + (dt * (c_m * vbar) + dt * F_back) := by
            rw [← add_assoc, sub_add_cancel, add_comm (dt * F_ext) (dt * F_back)]
    calc M * (v1 - v0) * vbar + (k * xbar - F_back) * (x1 - x0)
      _ = M * (v1 - v0) * vbar + (k * xbar - F_back) * (dt * vbar) := by rw [h_xkin]
      _ = M * (v1 - v0) * vbar + (dt * (k * xbar - F_back)) * vbar := by
          rw [mul_comm (k * xbar - F_back) (dt * vbar), mul_assoc dt vbar (k * xbar - F_back),
              mul_comm vbar (k * xbar - F_back), ← mul_assoc dt (k * xbar - F_back) vbar]
      _ = (M * (v1 - v0) + dt * (k * xbar - F_back)) * vbar := (add_mul _ _ vbar).symm
      _ = (dt * F_ext - dt * (c_m * vbar)) * vbar := by rw [h_rearr]
      _ = (dt * F_ext) * vbar - (dt * (c_m * vbar)) * vbar := sub_mul _ _ vbar
      _ = F_ext * (x1 - x0) - dt * (c_m * sq vbar) := by
          rw [h_xkin]
          have h1 : (dt * F_ext) * vbar = F_ext * (dt * vbar) := by
            rw [mul_comm dt F_ext, mul_assoc F_ext dt vbar]
          have h2 : (dt * (c_m * vbar)) * vbar = dt * (c_m * sq vbar) := by
            unfold sq
            rw [mul_assoc dt (c_m * vbar) vbar, mul_assoc c_m vbar vbar]
          rw [h1, h2]
  unfold m174_closed_total_energy
  calc ((L * sq i1) / 2 + (M * sq v1) / 2 + m174_coupled_potential S0 alpha k q1 x1) -
       ((L * sq i0) / 2 + (M * sq v0) / 2 + m174_coupled_potential S0 alpha k q0 x0)
    _ = (((L * sq i1) / 2 - (L * sq i0) / 2) + ((M * sq v1) / 2 - (M * sq v0) / 2)) +
        (m174_coupled_potential S0 alpha k q1 x1 - m174_coupled_potential S0 alpha k q0 x0) := by
        rw [← sub_add_sub_comm, ← sub_add_sub_comm]
    _ = (L * (i1 - i0) * ibar + M * (v1 - v0) * vbar) +
        ((Sbar * qbar) * (q1 - q0) + (k * xbar - F_back) * (x1 - x0)) := by
        rw [h_dL, h_dM, h_dU]
    _ = (L * (i1 - i0) * ibar + (Sbar * qbar) * (q1 - q0)) +
        (M * (v1 - v0) * vbar + (k * xbar - F_back) * (x1 - x0)) := add_add_add_comm _ _ _ _
    _ = -(m174_joule_step dt R ibar) + (F_ext * (x1 - x0) - m174_joule_step dt c_m vbar) := by
        rw [h_elec_part, h_mech_part]
    _ = F_ext * (x1 - x0) - m174_joule_step dt R ibar - m174_joule_step dt c_m vbar := by
        rw [sub_eq_add_neg (F_ext * (x1 - x0)) (m174_joule_step dt c_m vbar),
            sub_eq_add_neg (F_ext * (x1 - x0) - m174_joule_step dt R ibar) (m174_joule_step dt c_m vbar),
            sub_eq_add_neg (F_ext * (x1 - x0)) (m174_joule_step dt R ibar),
            add_comm (-(m174_joule_step dt R ibar)) (F_ext * (x1 - x0) + -(m174_joule_step dt c_m vbar)),
            add_assoc (F_ext * (x1 - x0)),
            add_comm (-(m174_joule_step dt c_m vbar)) (-(m174_joule_step dt R ibar)),
            ← add_assoc (F_ext * (x1 - x0))]

/-- **Theorem 12 (`m174_closed_box_lossless_discrete_conservation`)**:
    In a lossless closed electromechanical box (`R = 0`, `c_m = 0`, `F_ext = 0`), the raw
    coupled discrete KVL and mechanical Newton's 2nd law with emergent back-action force
    `F_back` force exact discrete energy conservation `ΔH_tot = 0` (`H_tot_1 = H_tot_0`). -/
theorem m174_closed_box_lossless_discrete_conservation
    (L M S0 alpha k dt q0 q1 i0 i1 x0 x1 v0 v1 : F)
    (h_qkin : q1 - q0 = dt * ((i0 + i1) / 2))
    (h_xkin : x1 - x0 = dt * ((v0 + v1) / 2))
    (h_kvl : L * (i1 - i0) + dt * ((S0 * (1 + alpha * ((x0 + x1) / 2))) * ((q0 + q1) / 2)) = 0)
    (h_newton : M * (v1 - v0) + dt * (k * ((x0 + x1) / 2)) =
                dt * m174_step_back_action_force S0 alpha q0 q1) :
    m174_closed_total_energy L M S0 alpha k q1 i1 x1 v1 -
      m174_closed_total_energy L M S0 alpha k q0 i0 x0 v0 = 0 ∧
    m174_closed_total_energy L M S0 alpha k q1 i1 x1 v1 =
      m174_closed_total_energy L M S0 alpha k q0 i0 x0 v0 := by
  have h_kvl0 : L * (i1 - i0) + dt * ((0 : F) * ((i0 + i1) / 2)) +
      dt * ((S0 * (1 + alpha * ((x0 + x1) / 2))) * ((q0 + q1) / 2)) = 0 := by
    rw [zero_mul, mul_zero, add_zero]
    exact h_kvl
  have h_newt0 : M * (v1 - v0) + dt * ((0 : F) * ((v0 + v1) / 2)) +
      dt * (k * ((x0 + x1) / 2)) =
      dt * (m174_step_back_action_force S0 alpha q0 q1 + 0) := by
    rw [zero_mul, mul_zero, add_zero, add_zero]
    exact h_newton
  have h := m174_coupled_step_general_identity L M S0 alpha k 0 0 0 dt q0 q1 i0 i1 x0 x1 v0 v1
    h_qkin h_xkin h_kvl0 h_newt0
  unfold m174_joule_step at h
  rw [zero_mul, zero_mul, zero_mul, mul_zero, sub_zero, sub_zero] at h
  exact ⟨h, sub_eq_zero_iff.mp h⟩

/-- **Theorem 13 (`m174_closed_box_dissipative_strict_monotonic_decay`)**:
    In a dissipative closed self-pumped box (`F_ext = 0`, electrical resistance `R > 0`,
    mechanical damping `c_m ≥ 0`, `dt > 0`):
    1. Exact step identity `ΔH_tot = -dt * R * i_bar^2 - dt * c_m * v_bar^2`.
    2. When `c_m = 0`: `ΔH_tot = -dt * R * i_bar^2`.
    3. Whenever `i_bar ≠ 0`, `ΔH_tot < 0` and `H_tot_1 < H_tot_0` (strict monotonic decay). -/
theorem m174_closed_box_dissipative_strict_monotonic_decay
    (L M S0 alpha k R c_m dt q0 q1 i0 i1 x0 x1 v0 v1 : F)
    (h_qkin : q1 - q0 = dt * ((i0 + i1) / 2))
    (h_xkin : x1 - x0 = dt * ((v0 + v1) / 2))
    (h_kvl : L * (i1 - i0) + dt * (R * ((i0 + i1) / 2)) +
             dt * ((S0 * (1 + alpha * ((x0 + x1) / 2))) * ((q0 + q1) / 2)) = 0)
    (h_newton : M * (v1 - v0) + dt * (c_m * ((v0 + v1) / 2)) +
                dt * (k * ((x0 + x1) / 2)) =
                dt * m174_step_back_action_force S0 alpha q0 q1) :
    let dH := m174_closed_total_energy L M S0 alpha k q1 i1 x1 v1 -
              m174_closed_total_energy L M S0 alpha k q0 i0 x0 v0
    dH = -(m174_joule_step dt R ((i0 + i1) / 2)) - m174_joule_step dt c_m ((v0 + v1) / 2) ∧
    (c_m = 0 → dH = -(m174_joule_step dt R ((i0 + i1) / 2))) ∧
    ((0 : F) < dt → (0 : F) < R → (0 : F) ≤ c_m → (i0 + i1) / 2 ≠ 0 →
      dH < 0 ∧
      m174_closed_total_energy L M S0 alpha k q1 i1 x1 v1 <
        m174_closed_total_energy L M S0 alpha k q0 i0 x0 v0) := by
  intro dH
  have h_newt0 : M * (v1 - v0) + dt * (c_m * ((v0 + v1) / 2)) +
      dt * (k * ((x0 + x1) / 2)) =
      dt * (m174_step_back_action_force S0 alpha q0 q1 + 0) := by
    rw [add_zero]
    exact h_newton
  have h := m174_coupled_step_general_identity L M S0 alpha k R c_m 0 dt q0 q1 i0 i1 x0 x1 v0 v1
    h_qkin h_xkin h_kvl h_newt0
  rw [zero_mul, sub_eq_add_neg 0 _, zero_add] at h
  refine ⟨h, ?_, ?_⟩
  · intro hcm
    dsimp [dH]
    rw [h, hcm]
    unfold m174_joule_step
    rw [zero_mul, mul_zero, sub_zero]
  · intro hdt hR hcm hibar
    have hQe_pos : (0 : F) < m174_joule_step dt R ((i0 + i1) / 2) :=
      OrderedField.mul_pos hdt (OrderedField.mul_pos hR (sq_pos_of_ne_zero hibar))
    have hQm_nonneg : (0 : F) ≤ m174_joule_step dt c_m ((v0 + v1) / 2) :=
      mul_nonneg (le_of_lt hdt) (mul_nonneg hcm (sq_nonneg _))
    have hsum_pos : (0 : F) <
        m174_joule_step dt R ((i0 + i1) / 2) + m174_joule_step dt c_m ((v0 + v1) / 2) :=
      add_pos_of_pos_of_nonneg hQe_pos hQm_nonneg
    have hdH_neg : dH < 0 := by
      dsimp [dH]
      rw [h, sub_eq_add_neg, ← neg_add]
      exact m174_neg_lt_zero_of_pos hsum_pos
    exact ⟨hdH_neg, m174_lt_of_sub_neg hdH_neg⟩

/-- **Theorem 14 (`m174_closed_box_cumulative_load_energy_ceiling`)**:
    Over any finite `N`-step trajectory of a closed self-pumped box (`R_tot = R_coil + R_load`,
    `F_ext = 0`) satisfying the raw coupled discrete KVL + Newton's 2nd law at every step `n < N`:
    1. Exact telescoping balance:
       `H_tot(N) + ∑_{n<N} Q_load(n) + ∑_{n<N} Q_loss(n) = H_tot(0)`.
    2. Universal cumulative load-energy ceiling: whenever `H_tot(N) ≥ 0` and
       `dt > 0, R_coil ≥ 0, c_m ≥ 0`,
       `∑_{n<N} Q_load(n) ≤ H_tot(0)` (never exceeding initial stored energy `H_0`).
    3. Whenever `0 < H_tot(N)` (non-empty final state), the inequality is strict:
       `∑_{n<N} Q_load(n) < H_tot(0)`. -/
theorem m174_closed_box_cumulative_load_energy_ceiling
    (L M S0 alpha k R_coil R_load c_m dt : F)
    (q i x v : Nat → F) (N : Nat)
    (h_steps : ∀ n : Fin N,
      let j := n.val
      q (j + 1) - q j = dt * ((i j + i (j + 1)) / 2) ∧
      x (j + 1) - x j = dt * ((v j + v (j + 1)) / 2) ∧
      L * (i (j + 1) - i j) + dt * ((R_coil + R_load) * ((i j + i (j + 1)) / 2)) +
        dt * ((S0 * (1 + alpha * ((x j + x (j + 1)) / 2))) * ((q j + q (j + 1)) / 2)) = 0 ∧
      M * (v (j + 1) - v j) + dt * (c_m * ((v j + v (j + 1)) / 2)) +
        dt * (k * ((x j + x (j + 1)) / 2)) =
        dt * m174_step_back_action_force S0 alpha (q j) (q (j + 1))) :
    let H := fun n => m174_closed_total_energy L M S0 alpha k (q n) (i n) (x n) (v n)
    let Q_load := fun n : Fin N => m174_joule_step dt R_load ((i n.val + i (n.val + 1)) / 2)
    let Q_loss := fun n : Fin N =>
      m174_joule_step dt R_coil ((i n.val + i (n.val + 1)) / 2) +
      m174_joule_step dt c_m ((v n.val + v (n.val + 1)) / 2)
    H N + finSum N Q_load + finSum N Q_loss = H 0 ∧
    ((0 : F) ≤ H N → (0 : F) ≤ dt → (0 : F) ≤ R_coil → (0 : F) ≤ c_m →
      finSum N Q_load ≤ H 0) ∧
    ((0 : F) < H N → (0 : F) ≤ dt → (0 : F) ≤ R_coil → (0 : F) ≤ c_m →
      finSum N Q_load < H 0) := by
  intro H Q_load Q_loss
  have h_step_eq : ∀ n : Fin N, H n.val - H (n.val + 1) = Q_load n + Q_loss n := by
    intro n
    have hs := h_steps n
    have hd := (m174_closed_box_dissipative_strict_monotonic_decay
      L M S0 alpha k (R_coil + R_load) c_m dt
      (q n.val) (q (n.val + 1)) (i n.val) (i (n.val + 1))
      (x n.val) (x (n.val + 1)) (v n.val) (v (n.val + 1))
      hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).1
    have hneg : H n.val - H (n.val + 1) = -(H (n.val + 1) - H n.val) := (neg_sub _ _).symm
    rw [hneg, hd, sub_eq_add_neg, ← neg_add, neg_neg]
    dsimp [Q_load, Q_loss]
    unfold m174_joule_step
    rw [add_mul, mul_add, add_comm (dt * (R_coil * sq _)) (dt * (R_load * sq _)), add_assoc]
  have h_tel : H 0 - H N = finSum N Q_load + finSum N Q_loss := by
    rw [← yee2d_finSum_telescope N H, ← finSum_add N Q_load Q_loss]
    exact finSum_congr h_step_eq
  have h_bal : H N + finSum N Q_load + finSum N Q_loss = H 0 := by
    rw [add_assoc (H N), ← h_tel, add_comm (H N) (H 0 - H N), sub_add_cancel]
  have h_Qloss_nonneg : (0 : F) ≤ dt → (0 : F) ≤ R_coil → (0 : F) ≤ c_m →
      (0 : F) ≤ finSum N Q_loss := by
    intro hdt hRc hcm
    apply finSum_nonneg N Q_loss
    intro n
    dsimp [Q_loss]
    unfold m174_joule_step
    exact add_nonneg
      (mul_nonneg hdt (mul_nonneg hRc (sq_nonneg _)))
      (mul_nonneg hdt (mul_nonneg hcm (sq_nonneg _)))
  refine ⟨h_bal, ?_, ?_⟩
  · intro hHN hdt hRc hcm
    have hdiff : H 0 - finSum N Q_load = H N + finSum N Q_loss := by
      rw [← h_bal, add_comm (H N) (finSum N Q_load), add_assoc (finSum N Q_load) (H N),
          add_comm (finSum N Q_load) (H N + finSum N Q_loss), add_sub_cancel]
    apply hyst_sub_nonneg_iff.mp
    rw [hdiff]
    exact add_nonneg hHN (h_Qloss_nonneg hdt hRc hcm)
  · intro hHN hdt hRc hcm
    have hdiff : H 0 - finSum N Q_load = H N + finSum N Q_loss := by
      rw [← h_bal, add_comm (H N) (finSum N Q_load), add_assoc (finSum N Q_load) (H N),
          add_comm (finSum N Q_load) (H N + finSum N Q_loss), add_sub_cancel]
    apply lt_of_sub_pos
    rw [hdiff]
    exact add_pos_of_pos_of_nonneg hHN (h_Qloss_nonneg hdt hRc hcm)

/-! ### Part 6: Master Bidirectional Dichotomy `iff` & Concrete Rational Bench Witness -/

/-- **Theorem 15 (`m174_open_vs_closed_parametric_dichotomy_iff`)**:
    Master bidirectional dichotomy uniting open parametric amplification and closed self-pumped
    back-action decay:
    1. **Open `2ω₀` external work reservoir**: net electrical power gain
       `P_pump > P_diss ↔ m > 2 / Q`.
    2. **Coupled electromechanical step with external work `W_ext = F_ext * (x1 - x0)`**:
       total energy increases strictly (`H_tot_1 > H_tot_0`) if and only if external reservoir
       work strictly exceeds total dissipation (`W_ext > Q_Joule + Q_mech`).
    3. **Closed self-pumped specialization (`F_ext = 0`)**: external work vanishes (`W_ext = 0`),
       port work cancels identically (`ΔW_elec + ΔW_mod = 0`), and every dissipative step with
       `dt > 0, R > 0, c_m ≥ 0, i_bar ≠ 0` strictly loses total energy (`H_tot_1 < H_tot_0`). -/
theorem m174_open_vs_closed_parametric_dichotomy_iff
    (m w0 L S0 R A M alpha k c_m F_ext dt q0 q1 i0 i1 x0 x1 v0 v1 : F)
    (hw0 : (0 : F) < w0) (hL : (0 : F) < L) (hR : (0 : F) < R) (hA : A ≠ 0)
    (h_res : sq w0 * L = S0)
    (h_qkin : q1 - q0 = dt * ((i0 + i1) / 2))
    (h_xkin : x1 - x0 = dt * ((v0 + v1) / 2))
    (h_kvl : L * (i1 - i0) + dt * (R * ((i0 + i1) / 2)) +
             dt * ((S0 * (1 + alpha * ((x0 + x1) / 2))) * ((q0 + q1) / 2)) = 0)
    (h_newton : M * (v1 - v0) + dt * (c_m * ((v0 + v1) / 2)) +
                dt * (k * ((x0 + x1) / 2)) =
                dt * (m174_step_back_action_force S0 alpha q0 q1 + F_ext)) :
    let H0 := m174_closed_total_energy L M S0 alpha k q0 i0 x0 v0
    let H1 := m174_closed_total_energy L M S0 alpha k q1 i1 x1 v1
    let Q_tot_step := m174_joule_step dt R ((i0 + i1) / 2) + m174_joule_step dt c_m ((v0 + v1) / 2)
    (m174_diss_power R w0 A < m174_pump_power_2w0 m w0 S0 A ↔
      2 / m174_quality_factor w0 L R < m) ∧
    (H0 < H1 ↔ Q_tot_step < F_ext * (x1 - x0)) ∧
    m174_port_work_on_elec S0 alpha q0 q1 x0 x1 +
      m174_port_work_on_mod S0 alpha q0 q1 x0 x1 = 0 ∧
    (F_ext = 0 → (0 : F) < dt → (0 : F) ≤ c_m → (i0 + i1) / 2 ≠ 0 → H1 < H0) := by
  intro H0 H1 Q_tot_step
  have h_open := (m174_parametric_self_start_threshold_iff m w0 L S0 R A hw0 hL hR hA h_res).1
  have h_gen := m174_coupled_step_general_identity L M S0 alpha k R c_m F_ext dt
    q0 q1 i0 i1 x0 x1 v0 v1 h_qkin h_xkin h_kvl h_newton
  have h_dH : H1 - H0 = F_ext * (x1 - x0) - Q_tot_step := by
    dsimp [H0, H1, Q_tot_step]
    rw [h_gen, sub_eq_add_neg (F_ext * (x1 - x0) - m174_joule_step dt R ((i0 + i1) / 2)),
        sub_eq_add_neg (F_ext * (x1 - x0)),
        add_assoc (F_ext * (x1 - x0)), ← neg_add, ← sub_eq_add_neg]
  have h_grow_iff : H0 < H1 ↔ Q_tot_step < F_ext * (x1 - x0) := by
    constructor
    · intro h
      have hpos : (0 : F) < F_ext * (x1 - x0) - Q_tot_step := by
        rw [← h_dH]
        exact sub_pos_of_lt h
      exact lt_of_sub_pos hpos
    · intro h
      have hpos : (0 : F) < H1 - H0 := by
        rw [h_dH]
        exact sub_pos_of_lt h
      exact lt_of_sub_pos hpos
  have h_cancel := (m174_closed_box_back_action_work_cancellation S0 alpha q0 q1 x0 x1).1
  refine ⟨h_open, h_grow_iff, h_cancel, ?_⟩
  intro hF0 hdt hcm hibar
  rw [hF0] at h_newton
  rw [add_zero] at h_newton
  exact ((m174_closed_box_dissipative_strict_monotonic_decay
    L M S0 alpha k R c_m dt q0 q1 i0 i1 x0 x1 v0 v1
    h_qkin h_xkin h_kvl h_newton).2.2 hdt hR hcm hibar).2

/-- **Theorem 16 (`m174_concrete_rational_bench_witness`)**:
    Concrete rational bench witness valid in EVERY `[OrderedField F]`, matching:
    - `L = 10 mH = 1 / 100 H`
    - `C0 = 1 uF = 1 / 1000000 F` (`S0 = 1000000 F^-1`, `w0 = 10000 rad/s`, `sq w0 * L = S0`)
    - `R_coil = 2 Ohm` (`Q = 50`, threshold `2 / Q = 1 / 25`)
    - Sub-threshold `m_sub = 1 / 50 < 2 / Q`: `P_pump(m_sub) < P_diss` (monotonic decay)
    - Super-threshold `m_sup = 3 / 20 > 2 / Q`: `P_pump(m_sup) > P_diss` (self-start)
    - Loaded super-threshold varactor limit cycle (`R_diode = 1`, `R_load = 2`, `R_tot = 5`,
      `Q_tot = 20`, `2 / Q_tot = 1 / 10 < 3 / 20`, `kappa = 1`): `A2_star = 1 / 20 > 0`,
      `P_load > 0`, `P_mech = P_coil + P_diode + P_load`, `P_load < P_mech`
    - Closed-box back-action witness (`F_ext = 0`, `R_coil = 2`): `F_x(1) < 0`,
      `ΔW_elec + ΔW_mod = 0`, and strict dissipative total-energy decay `H1 < H0`. -/
theorem m174_concrete_rational_bench_witness :
    let ten : F := m174_natF 10
    let five : F := m174_natF 5
    let hundred : F := ten * ten
    let w0 : F := hundred * hundred
    let L : F := 1 / hundred
    let S0 : F := w0 * hundred
    let C0 : F := 1 / S0
    let R_coil : F := 2
    let Q : F := m174_quality_factor w0 L R_coil
    let m_sub : F := 1 / (five * ten)
    let m_sup : F := 3 / (2 * ten)
    let R_diode : F := 1
    let R_load : F := 2
    let R_tot : F := R_coil + R_diode + R_load
    let Q_tot : F := m174_quality_factor w0 L R_tot
    let A2_star : F := (m_sup - 2 / Q_tot) / 1
    let P_mech : F := m174_detuned_pump_power m_sup 1 w0 S0 A2_star
    let P_coil : F := (R_coil * sq w0 * A2_star) / 2
    let P_diode : F := (R_diode * sq w0 * A2_star) / 2
    let P_load : F := (R_load * sq w0 * A2_star) / 2
    S0 * C0 = 1 ∧
    sq w0 * L = S0 ∧
    Q = five * ten ∧
    2 / Q = 1 / (five * five) ∧
    m_sub < 2 / Q ∧
    m174_pump_power_2w0 m_sub w0 S0 1 < m174_diss_power R_coil w0 1 ∧
    2 / Q < m_sup ∧
    m174_diss_power R_coil w0 1 < m174_pump_power_2w0 m_sup w0 S0 1 ∧
    A2_star = 1 / (2 * ten) ∧
    (0 : F) < P_load ∧
    P_mech = P_coil + P_diode + P_load ∧
    P_load < P_mech ∧
    m174_point_back_action_force S0 1 1 < 0 ∧
    m174_port_work_on_elec S0 1 1 1 0 1 + m174_port_work_on_mod S0 1 1 1 0 1 = 0 ∧
    (∃ (q0 q1 i0 i1 x0 x1 v0 v1 : F),
      q1 - q0 = 1 * ((i0 + i1) / 2) ∧
      x1 - x0 = 1 * ((v0 + v1) / 2) ∧
      L * (i1 - i0) + 1 * (R_coil * ((i0 + i1) / 2)) +
        1 * ((S0 * (1 + 1 * ((x0 + x1) / 2))) * ((q0 + q1) / 2)) = 0 ∧
      1 * (v1 - v0) + 1 * (0 * ((v0 + v1) / 2)) + 1 * (1 * ((x0 + x1) / 2)) =
        1 * m174_step_back_action_force S0 1 q0 q1 ∧
      m174_closed_total_energy L 1 S0 1 1 q1 i1 x1 v1 <
        m174_closed_total_energy L 1 S0 1 1 q0 i0 x0 v0) := by
  intro ten five hundred w0 L S0 C0 R_coil Q m_sub m_sup R_diode R_load R_tot Q_tot A2_star
        P_mech P_coil P_diode P_load
  have h1_pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt h1_pos
  have h5_pos : (0 : F) < five := m174_natF_pos 4
  have h5_ne : five ≠ 0 := ne_of_gt h5_pos
  have h10_pos : (0 : F) < ten := m174_natF_pos 9
  have h10_ne : ten ≠ 0 := ne_of_gt h10_pos
  have h100_pos : (0 : F) < hundred := OrderedField.mul_pos h10_pos h10_pos
  have h100_ne : hundred ≠ 0 := ne_of_gt h100_pos
  have hw0_pos : (0 : F) < w0 := OrderedField.mul_pos h100_pos h100_pos
  have hL_pos : (0 : F) < L := div_pos h1_pos h100_pos
  have hS0_pos : (0 : F) < S0 := OrderedField.mul_pos hw0_pos h100_pos
  have hS0_ne : S0 ≠ 0 := ne_of_gt hS0_pos
  have h2_mul_5 : (2 : F) * five = ten := by
    dsimp [five, ten]
    rw [← m174_natF_two, ← m174_natF_mul 2 5]
  have h5_eq : R_tot = five := by
    dsimp [R_tot, R_coil, R_diode, R_load, five]
    rw [← m174_natF_two, ← m174_natF_one, ← m174_natF_add 2 1, ← m174_natF_add 3 2]
  have hS0C0 : S0 * C0 = 1 := mul_div_cancel_left 1 hS0_ne
  have h_res : sq w0 * L = S0 := by
    unfold sq
    dsimp [w0, L, S0]
    rw [mul_assoc (hundred * hundred) (hundred * hundred) (1 / hundred),
        mul_assoc hundred hundred (1 / hundred),
        mul_div_cancel_left 1 h100_ne, mul_one]
  have hw0L : w0 * L = hundred := by
    dsimp [w0, L]
    rw [mul_assoc hundred hundred (1 / hundred), mul_div_cancel_left 1 h100_ne, mul_one]
  have hQ_eq : Q = five * ten := by
    dsimp [Q, m174_quality_factor, R_coil]
    rw [hw0L]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel hundred two_ne_zero]
    dsimp [hundred]
    rw [mul_comm (five * ten) 2, ← mul_assoc 2 five ten, h2_mul_5]
  have h2Q_eq : 2 / Q = 1 / (five * five) := by
    rw [hQ_eq]
    apply eq_of_mul_right_cancel (mul_ne_zero h5_ne h10_ne)
    rw [div_mul_cancel 2 (mul_ne_zero h5_ne h10_ne)]
    symm
    calc (1 / (five * five)) * (five * ten)
      _ = (1 / (five * five)) * (five * (2 * five)) := by rw [← h2_mul_5]
      _ = (1 / (five * five)) * ((five * five) * 2) := by
          rw [mul_comm 2 five, ← mul_assoc five five 2]
      _ = ((1 / (five * five)) * (five * five)) * 2 := (mul_assoc _ _ 2).symm
      _ = 1 * 2 := by rw [div_mul_cancel 1 (mul_ne_zero h5_ne h5_ne)]
      _ = 2 := one_mul 2
  have h_sub_lt : m_sub < 2 / Q := by
    rw [h2Q_eq]
    dsimp [m_sub]
    apply lt_of_sub_pos
    have hdiff : 1 / (five * five) - 1 / (five * ten) = 1 / (five * ten) := by
      apply eq_of_mul_right_cancel (mul_ne_zero h5_ne h10_ne)
      rw [div_mul_cancel 1 (mul_ne_zero h5_ne h10_ne), sub_mul,
          div_mul_cancel 1 (mul_ne_zero h5_ne h10_ne)]
      have h2 : (1 / (five * five)) * (five * ten) = 2 := by
        calc (1 / (five * five)) * (five * ten)
          _ = (1 / (five * five)) * (five * (2 * five)) := by rw [← h2_mul_5]
          _ = (1 / (five * five)) * ((five * five) * 2) := by
              rw [mul_comm 2 five, ← mul_assoc five five 2]
          _ = ((1 / (five * five)) * (five * five)) * 2 := (mul_assoc _ _ 2).symm
          _ = 2 := by rw [div_mul_cancel 1 (mul_ne_zero h5_ne h5_ne), one_mul]
      rw [h2]
      show (1 + 1 : F) - 1 = 1
      exact add_sub_cancel 1 1
    rw [hdiff]
    exact div_pos h1_pos (OrderedField.mul_pos h5_pos h10_pos)
  have h_sub_power : m174_pump_power_2w0 m_sub w0 S0 1 < m174_diss_power R_coil w0 1 :=
    (m174_parametric_self_start_threshold_iff m_sub w0 L S0 R_coil 1
      hw0_pos hL_pos two_pos h1_ne h_res).2.2.1.mpr h_sub_lt
  have h_sup_gt : 2 / Q < m_sup := by
    rw [h2Q_eq]
    dsimp [m_sup]
    apply lt_of_sub_pos
    have hdiff : 3 / (2 * ten) - 1 / (five * five) = m174_natF 11 / hundred := by
      apply eq_of_mul_right_cancel h100_ne
      rw [div_mul_cancel _ h100_ne, sub_mul]
      have ha : (3 / (2 * ten)) * hundred = m174_natF 15 := by
        have h100 : hundred = (2 * ten) * five := by
          dsimp [hundred]
          rw [mul_comm 2 ten, mul_assoc ten 2 five, h2_mul_5]
        rw [h100, ← mul_assoc, div_mul_cancel 3 (mul_ne_zero two_ne_zero h10_ne)]
        dsimp [five]
        rw [← m174_natF_three, ← m174_natF_mul 3 5]
      have hb : (1 / (five * five)) * hundred = 4 := by
        have h100 : hundred = (five * five) * 4 := by
          dsimp [hundred]
          rw [← h2_mul_5, mul_mul_mul_comm 2 five 2 five, m174_two_mul_two, mul_comm 4 (five * five)]
        rw [h100, ← mul_assoc, div_mul_cancel 1 (mul_ne_zero h5_ne h5_ne), one_mul]
      rw [ha, hb, ← m174_natF_four]
      have h15 : (m174_natF 15 : F) = m174_natF 11 + m174_natF 4 := m174_natF_add 11 4
      rw [h15, add_sub_cancel]
    rw [hdiff]
    exact div_pos (m174_natF_pos 10) h100_pos
  have h_sup_power : m174_diss_power R_coil w0 1 < m174_pump_power_2w0 m_sup w0 S0 1 :=
    (m174_parametric_self_start_threshold_iff m_sup w0 L S0 R_coil 1
      hw0_pos hL_pos two_pos h1_ne h_res).1.mpr h_sup_gt
  have hQtot_eq : Q_tot = 2 * ten := by
    dsimp [Q_tot, m174_quality_factor]
    rw [hw0L, h5_eq]
    apply eq_of_mul_right_cancel h5_ne
    rw [div_mul_cancel hundred h5_ne]
    dsimp [hundred]
    rw [mul_comm 2 ten, mul_assoc ten 2 five, h2_mul_5]
  have h2Qtot_eq : 2 / Q_tot = 1 / ten := by
    rw [hQtot_eq]
    apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero h10_ne)
    rw [div_mul_cancel 2 (mul_ne_zero two_ne_zero h10_ne),
        mul_comm 2 ten, ← mul_assoc, div_mul_cancel 1 h10_ne, one_mul]
  have hA2_eq : A2_star = 1 / (2 * ten) := by
    dsimp [A2_star, m_sup]
    rw [h2Qtot_eq, div_eq_mul_inv]
    have hinv1 : inv (1 : F) = 1 := by
      calc inv (1 : F)
        _ = 1 * inv 1 := (one_mul _).symm
        _ = 1 := mul_inv_cancel h1_ne
    rw [hinv1, mul_one]
    apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero h10_ne)
    rw [div_mul_cancel 1 (mul_ne_zero two_ne_zero h10_ne), sub_mul,
        div_mul_cancel 3 (mul_ne_zero two_ne_zero h10_ne),
        mul_comm 2 ten, ← mul_assoc, div_mul_cancel 1 h10_ne, one_mul]
    show (1 + 1 + 1 : F) - (1 + 1) = 1
    rw [add_comm (1 + 1 : F) 1, add_sub_cancel]
  have h_sup_loaded : 2 / Q_tot < m_sup := by
    apply lt_of_sub_pos
    have hdiff : m_sup - 2 / Q_tot = 1 / (2 * ten) := by
      have h1 : A2_star = m_sup - 2 / Q_tot := by
        dsimp [A2_star]
        rw [div_eq_mul_inv]
        have hinv1 : inv (1 : F) = 1 := by
          calc inv (1 : F)
            _ = 1 * inv 1 := (one_mul _).symm
            _ = 1 := mul_inv_cancel h1_ne
        rw [hinv1, mul_one]
      rw [← h1, hA2_eq]
    rw [hdiff]
    exact div_pos h1_pos (OrderedField.mul_pos two_pos h10_pos)
  have h_acct := m174_open_mechanical_to_electrical_work_accounting
    m_sup 1 w0 L S0 R_coil R_diode R_load hw0_pos hL_pos h1_pos
    (add_pos two_pos h1_pos) two_pos h_res h_sup_loaded
  have h_Pload_pos : (0 : F) < P_load := by
    dsimp [P_load]
    rw [hA2_eq]
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos two_pos (sq_pos_of_ne_zero (ne_of_gt hw0_pos)))
        (div_pos h1_pos (OrderedField.mul_pos two_pos h10_pos)))
      two_pos
  have h_Fx_neg : m174_point_back_action_force S0 1 1 < 0 :=
    (m174_closed_electromechanical_potential_and_back_action_force S0 1 1 1 1 0 1 1).2.2.2
      hS0_pos h1_pos h1_ne
  have h_port_cancel := (m174_closed_box_back_action_work_cancellation S0 1 1 1 0 1).1
  refine ⟨hS0C0, h_res, hQ_eq, h2Q_eq, h_sub_lt, h_sub_power, h_sup_gt, h_sup_power,
          hA2_eq, h_Pload_pos, h_acct.1, h_acct.2.1, h_Fx_neg, h_port_cancel, ?_⟩
  -- Constructive closed-box dissipative step witness:
  -- Choose q0 = -1, q1 = 1 (so q_bar = 0, q1 - q0 = 2), i0 = 2 + 2*hundred, i1 = 2 - 2*hundred
  -- Wait: L * (i1 - i0) + R_coil * i_bar + S_bar * q_bar = 0 with q_bar = 0, i_bar = 2, R_coil = 2:
  -- L * (i1 - i0) + 4 = 0 => i1 - i0 = -4 * hundred.
  -- So i0 = 2 + 2 * hundred, i1 = 2 - 2 * hundred => (i0 + i1) / 2 = 2, i1 - i0 = -4 * hundred!
  -- For mechanical step with x0 = 0, x1 = 0 (so x_bar = 0, v_bar = 0):
  -- v1 - v0 = F_back = -(S0 / 2), so v0 = S0 / 4, v1 = -(S0 / 4) => v_bar = 0, v1 - v0 = -(S0 / 2)!
  let i0_w : F := 2 + 2 * hundred
  let i1_w : F := 2 - 2 * hundred
  let v0_w : F := S0 / 4
  let v1_w : F := -(S0 / 4)
  refine ⟨-(1 : F), 1, i0_w, i1_w, 0, 0, v0_w, v1_w, ?_, ?_, ?_, ?_, ?_⟩
  · -- q1 - q0 = 1 * ((i0 + i1) / 2)
    have hq : (1 : F) - (-(1 : F)) = 2 := by
      rw [sub_eq_add_neg, neg_neg]
      rfl
    have hi : (i0_w + i1_w) / 2 = 2 := by
      dsimp [i0_w, i1_w]
      have hsum : (2 + 2 * hundred) + (2 - 2 * hundred) = 4 := by
        rw [sub_eq_add_neg 2 (2 * hundred), add_add_add_comm 2 (2 * hundred) 2 (-(2 * hundred)),
            add_neg_cancel, add_zero]
        rfl
      rw [hsum, ← m174_two_mul_two, mul_div_cancel_right 2 two_ne_zero]
    rw [hq, hi, one_mul]
  · -- x1 - x0 = 1 * ((v0 + v1) / 2)
    have hv : (v0_w + v1_w) / 2 = 0 := by
      dsimp [v0_w, v1_w]
      rw [add_neg_cancel, div_eq_mul_inv, zero_mul]
    rw [sub_self, hv, mul_zero]
  · -- KVL
    have hqb : ((-(1 : F)) + 1) / 2 = 0 := by
      rw [neg_add_cancel, div_eq_mul_inv, zero_mul]
    have hib : (i0_w + i1_w) / 2 = 2 := by
      dsimp [i0_w, i1_w]
      have hsum : (2 + 2 * hundred) + (2 - 2 * hundred) = 4 := by
        rw [sub_eq_add_neg 2 (2 * hundred), add_add_add_comm 2 (2 * hundred) 2 (-(2 * hundred)),
            add_neg_cancel, add_zero]
        rfl
      rw [hsum, ← m174_two_mul_two, mul_div_cancel_right 2 two_ne_zero]
    have hidiff : i1_w - i0_w = -(4 * hundred) := by
      dsimp [i0_w, i1_w]
      rw [sub_eq_add_neg (2 - 2 * hundred) (2 + 2 * hundred),
          sub_eq_add_neg 2 (2 * hundred), neg_add 2 (2 * hundred),
          add_add_add_comm 2 (-(2 * hundred)) (-2) (-(2 * hundred)),
          add_neg_cancel 2, zero_add, ← neg_add, ← add_mul]
      have h4 : (2 : F) + 2 = 4 := rfl
      rw [h4]
    rw [hqb, mul_zero, mul_zero, add_zero, hib, hidiff]
    dsimp [L, R_coil]
    rw [mul_neg, mul_comm 4 hundred, ← mul_assoc (1 / hundred) hundred 4,
        div_mul_cancel 1 h100_ne, one_mul, one_mul, m174_two_mul_two, neg_add_cancel]
  · -- Newton's 2nd law
    have hvb : (v0_w + v1_w) / 2 = 0 := by
      dsimp [v0_w, v1_w]
      rw [add_neg_cancel, div_eq_mul_inv, zero_mul]
    have hxb : ((0 : F) + 0) / 2 = 0 := by
      rw [add_zero, div_eq_mul_inv, zero_mul]
    have hvdiff : v1_w - v0_w = -(S0 / 2) := by
      dsimp [v0_w, v1_w]
      rw [sub_eq_add_neg, ← neg_add, m174_div_add_div]
      have h2S : (S0 + S0) / 4 = S0 / 2 := by
        have hsum : S0 + S0 = S0 * 2 := by
          show S0 + S0 = S0 * (1 + 1)
          rw [mul_add, mul_one]
        rw [hsum, ← m174_two_mul_two]
        exact m174_div_cancel_right_mul S0 2 2 two_ne_zero two_ne_zero
      rw [h2S]
    have hFback : m174_step_back_action_force S0 1 (-(1 : F)) 1 = -(S0 / 2) := by
      unfold m174_step_back_action_force sq
      rw [neg_mul_neg, mul_one, mul_one]
      have h22 : ((1 : F) + 1) / 2 = 1 := by
        show (2 : F) / 2 = 1
        rw [div_eq_mul_inv, mul_inv_cancel two_ne_zero]
      rw [h22, mul_one]
    rw [hvb, hxb, hvdiff, hFback, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
  · -- Strict decay H1 < H0 via Theorem 13
    have hq : (1 : F) - (-(1 : F)) = 1 * ((i0_w + i1_w) / 2) := by
      have hq1 : (1 : F) - (-(1 : F)) = 2 := by
        rw [sub_eq_add_neg, neg_neg]
        rfl
      have hi : (i0_w + i1_w) / 2 = 2 := by
        dsimp [i0_w, i1_w]
        have hsum : (2 + 2 * hundred) + (2 - 2 * hundred) = 4 := by
          rw [sub_eq_add_neg 2 (2 * hundred), add_add_add_comm 2 (2 * hundred) 2 (-(2 * hundred)),
              add_neg_cancel, add_zero]
          rfl
        rw [hsum, ← m174_two_mul_two, mul_div_cancel_right 2 two_ne_zero]
      rw [hq1, hi, one_mul]
    have hx : (0 : F) - 0 = 1 * ((v0_w + v1_w) / 2) := by
      dsimp [v0_w, v1_w]
      rw [sub_self, add_neg_cancel, div_eq_mul_inv, zero_mul, mul_zero]
    have hkvl : L * (i1_w - i0_w) + 1 * (R_coil * ((i0_w + i1_w) / 2)) +
        1 * ((S0 * (1 + 1 * (((0 : F) + 0) / 2))) * ((-(1 : F) + 1) / 2)) = 0 := by
      have hqb : ((-(1 : F)) + 1) / 2 = 0 := by
        rw [neg_add_cancel, div_eq_mul_inv, zero_mul]
      have hib : (i0_w + i1_w) / 2 = 2 := by
        dsimp [i0_w, i1_w]
        have hsum : (2 + 2 * hundred) + (2 - 2 * hundred) = 4 := by
          rw [sub_eq_add_neg 2 (2 * hundred), add_add_add_comm 2 (2 * hundred) 2 (-(2 * hundred)),
              add_neg_cancel, add_zero]
          rfl
        rw [hsum, ← m174_two_mul_two, mul_div_cancel_right 2 two_ne_zero]
      have hidiff : i1_w - i0_w = -(4 * hundred) := by
        dsimp [i0_w, i1_w]
        rw [sub_eq_add_neg (2 - 2 * hundred) (2 + 2 * hundred),
            sub_eq_add_neg 2 (2 * hundred), neg_add 2 (2 * hundred),
            add_add_add_comm 2 (-(2 * hundred)) (-2) (-(2 * hundred)),
            add_neg_cancel 2, zero_add, ← neg_add, ← add_mul]
        have h4 : (2 : F) + 2 = 4 := rfl
        rw [h4]
      rw [hqb, mul_zero, mul_zero, add_zero, hib, hidiff]
      dsimp [L, R_coil]
      rw [mul_neg, mul_comm 4 hundred, ← mul_assoc (1 / hundred) hundred 4,
          div_mul_cancel 1 h100_ne, one_mul, one_mul, m174_two_mul_two, neg_add_cancel]
    have hnewt : (1 : F) * (v1_w - v0_w) + 1 * ((0 : F) * ((v0_w + v1_w) / 2)) +
        1 * (1 * (((0 : F) + 0) / 2)) = 1 * m174_step_back_action_force S0 1 (-(1 : F)) 1 := by
      have hvb : (v0_w + v1_w) / 2 = 0 := by
        dsimp [v0_w, v1_w]
        rw [add_neg_cancel, div_eq_mul_inv, zero_mul]
      have hxb : ((0 : F) + 0) / 2 = 0 := by
        rw [add_zero, div_eq_mul_inv, zero_mul]
      have hvdiff : v1_w - v0_w = -(S0 / 2) := by
        dsimp [v0_w, v1_w]
        rw [sub_eq_add_neg, ← neg_add, m174_div_add_div]
        have h2S : (S0 + S0) / 4 = S0 / 2 := by
          have hsum : S0 + S0 = S0 * 2 := by
            show S0 + S0 = S0 * (1 + 1)
            rw [mul_add, mul_one]
          rw [hsum, ← m174_two_mul_two]
          exact m174_div_cancel_right_mul S0 2 2 two_ne_zero two_ne_zero
        rw [h2S]
      have hFback : m174_step_back_action_force S0 1 (-(1 : F)) 1 = -(S0 / 2) := by
        unfold m174_step_back_action_force sq
        rw [neg_mul_neg, mul_one, mul_one]
        have h22 : ((1 : F) + 1) / 2 = 1 := by
          show (2 : F) / 2 = 1
          rw [div_eq_mul_inv, mul_inv_cancel two_ne_zero]
        rw [h22, mul_one]
      rw [hvb, hxb, hvdiff, hFback, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    have hib_ne : (i0_w + i1_w) / 2 ≠ 0 := by
      have hi : (i0_w + i1_w) / 2 = 2 := by
        dsimp [i0_w, i1_w]
        have hsum : (2 + 2 * hundred) + (2 - 2 * hundred) = 4 := by
          rw [sub_eq_add_neg 2 (2 * hundred), add_add_add_comm 2 (2 * hundred) 2 (-(2 * hundred)),
              add_neg_cancel, add_zero]
          rfl
        rw [hsum, ← m174_two_mul_two, mul_div_cancel_right 2 two_ne_zero]
      rw [hi]
      exact two_ne_zero
    exact ((m174_closed_box_dissipative_strict_monotonic_decay
      L 1 S0 1 1 R_coil 0 1 (-(1 : F)) 1 i0_w i1_w 0 0 v0_w v1_w
      hq hx hkvl hnewt).2.2 h1_pos two_pos (le_refl 0) hib_ne).2


/-- **Wave-2 Bridge (`m174_parametric_threshold_damping_dichotomy`)**:
    Exact sign dichotomy between net parametric pumping gain `gPump` and
    dissipation `gLoss` over any `OrderedField F` (zero axioms). -/
theorem m174_parametric_threshold_damping_dichotomy
    {F : Type u} [OrderedField F] (gPump gLoss : F) :
    ((0 : F) < gPump - gLoss → gLoss < gPump) ∧
    (gPump - gLoss ≤ 0 → gPump ≤ gLoss) ∧
    (gPump = gLoss → gPump - gLoss = 0) := by
  refine ⟨fun h => lt_of_sub_pos h, fun h => ?_, fun h => by rw [h, sub_self]⟩
  have h1 := hyst_add_le_add h (le_refl gLoss)
  rw [sub_add_cancel, zero_add] at h1
  exact h1

#print axioms m174_parametric_threshold_damping_dichotomy

end M174ParametricSelfStartVsClosedBackActionModule
