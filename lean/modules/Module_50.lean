/-! ## Module 50: The Zero-Bregman-Loss ZCS Resonant Shuttle Battery-Pack Equalizer (`InductorAssistedBregmanZeroLossBatteryBalancerModule`) -/

section InductorAssistedBregmanZeroLossBatteryBalancerModule

variable {F : Type u} [OrderedField F]

/-! ### Part 1: `m50_` Algebraic, Rational, & Order Helpers (`Init`-Only, Zero Global `axiom`) -/

private theorem m50_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m50_inv_ne_zero {b : F} (hb : b ≠ 0) : inv b ≠ 0 := by
  intro h0
  have h1 : b * inv b = 1 := mul_inv_cancel hb
  rw [h0, mul_zero] at h1
  exact (ne_of_gt OrderedField.zero_lt_one) h1.symm

private theorem m50_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m50_div_add_div_same (a b : F) {c : F} : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem m50_div_sub_div_same (a b : F) {c : F} : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]

private theorem m50_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply eq_of_mul_right_cancel hbd
  rw [div_mul_cancel (a * c) hbd]
  calc ((a / b) * (c / d)) * (b * d)
    _ = ((a / b) * b) * ((c / d) * d) := mul_mul_mul_comm (a / b) (c / d) b d
    _ = a * c := by rw [div_mul_cancel a hb, div_mul_cancel c hd]

private theorem m50_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m50_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m50_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m50_sq_zero : sq (0 : F) = 0 := by
  unfold sq
  exact mul_zero 0

private theorem m50_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem m50_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m50_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m50_div_mul_div hb hb

private theorem m50_diff_of_squares (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m50_two_mul (x : F) : 2 * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m50_mul_two (x : F) : x * 2 = x + x := by
  rw [mul_comm, m50_two_mul]

private theorem m50_four_eq_two_mul_two : (4 : F) = 2 * 2 := by
  show (1 + 1) + (1 + 1) = 2 * 2
  exact (m50_two_mul 2).symm

private theorem m50_lt_of_mul_pos_right {a b c : F} (hc : (0 : F) < c) (h : a * c < b * c) :
    a < b := by
  have h_sub : (0 : F) < (b - a) * c := by
    rw [sub_mul]
    exact sub_pos_of_lt h
  have h_pos : (0 : F) < ((b - a) * c) * inv c := OrderedField.mul_pos h_sub (inv_pos hc)
  rw [mul_assoc (b - a) c (inv c), mul_inv_cancel (ne_of_gt hc), mul_one] at h_pos
  exact lt_of_sub_pos h_pos

theorem m50_lt_of_mul_pos_left {a b c : F} (hc : (0 : F) < c) (h : c * a < c * b) :
    a < b := by
  apply m50_lt_of_mul_pos_right hc
  rw [mul_comm a c, mul_comm b c]
  exact h

private theorem m50_div_lt_iff {a b c : F} (hb : (0 : F) < b) : a / b < c ↔ a < c * b := by
  have hbnz : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hm : (a / b) * b < c * b := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a hbnz] at hm
    exact hm
  · intro h
    apply m50_lt_of_mul_pos_right hb
    rw [div_mul_cancel a hbnz]
    exact h

private theorem m50_lt_div_iff {a b c : F} (hc : (0 : F) < c) : a < b / c ↔ a * c < b := by
  have hcnz : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm : a * c < (b / c) * c := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b hcnz] at hm
    exact hm
  · intro h
    apply m50_lt_of_mul_pos_right hc
    rw [div_mul_cancel b hcnz]
    exact h

private theorem m50_div_lt_div_iff {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 : a < (c / d) * b := (m50_div_lt_iff hb).mp h
    rw [mul_comm (c / d) b, m50_mul_div_assoc, mul_comm b c] at h1
    exact (m50_lt_div_iff hd).mp h1
  · intro h
    apply (m50_div_lt_iff hb).mpr
    rw [mul_comm (c / d) b, m50_mul_div_assoc, mul_comm b c]
    exact (m50_lt_div_iff hd).mpr h

private theorem m50_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem m50_lt_of_sq_lt_sq {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) (h : sq a < sq b) :
    a < b := by
  have hdiff : (0 : F) < (b - a) * (b + a) := by
    rw [m50_diff_of_squares]
    exact sub_pos_of_lt h
  have hsum : (0 : F) < b + a := add_pos_of_pos_of_nonneg hb ha
  have h_prod : (0 : F) * (b + a) < (b - a) * (b + a) := by
    rw [zero_mul]
    exact hdiff
  exact lt_of_sub_pos (m50_lt_of_mul_pos_right hsum h_prod)

private theorem m50_add_sub_add_left_cancel (D A B : F) : (D + A) - (D + B) = A - B := by
  calc (D + A) - (D + B)
    _ = (D - D) + (A - B) := (sub_add_sub_comm D D A B).symm
    _ = A - B := by rw [sub_self D, zero_add]

private theorem m50_zero_sum : ∀ (n : Nat), cumTrajectorySum (fun _ => (0 : F)) n = 0
  | 0 => rfl
  | k + 1 => by
    show cumTrajectorySum (fun _ => (0 : F)) k + 0 = 0
    rw [m50_zero_sum k, add_zero]

theorem m50_cumTrajectorySum_nonneg :
    ∀ (K : Nat) (d : Nat → F), (∀ k : Nat, (0 : F) ≤ d k) → (0 : F) ≤ cumTrajectorySum d K
  | 0, _, _ => le_refl 0
  | k + 1, d, hd => add_nonneg (m50_cumTrajectorySum_nonneg k d hd) (hd k)

/-- **Core Lagrange-Bregman Polynomial Identity**:
    `(C1 * v1² + C2 * v2²) * (C1 + C2) - (C1 * v1 + C2 * v2)² = (C1 * C2) * (v1 - v2)²`. -/
theorem m50_lagrange_bregman_poly (C1 C2 v1 v2 : F) :
    (C1 * sq v1 + C2 * sq v2) * (C1 + C2) - sq (C1 * v1 + C2 * v2) =
      (C1 * C2) * sq (v1 - v2) := by
  unfold sq
  have h_lhs1 :
      (C1 * (v1 * v1) + C2 * (v2 * v2)) * (C1 + C2) =
        ((C1 * (v1 * v1)) * C1 + (C2 * (v2 * v2)) * C2) +
        ((C1 * (v1 * v1)) * C2 + (C2 * (v2 * v2)) * C1) := by
    calc (C1 * (v1 * v1) + C2 * (v2 * v2)) * (C1 + C2)
      _ = (C1 * (v1 * v1)) * (C1 + C2) + (C2 * (v2 * v2)) * (C1 + C2) :=
          add_mul _ _ (C1 + C2)
      _ = ((C1 * (v1 * v1)) * C1 + (C1 * (v1 * v1)) * C2) +
          ((C2 * (v2 * v2)) * C1 + (C2 * (v2 * v2)) * C2) := by
          rw [mul_add, mul_add]
      _ = ((C1 * (v1 * v1)) * C1 + (C1 * (v1 * v1)) * C2) +
          ((C2 * (v2 * v2)) * C2 + (C2 * (v2 * v2)) * C1) := by
          rw [add_comm ((C2 * (v2 * v2)) * C1) ((C2 * (v2 * v2)) * C2)]
      _ = ((C1 * (v1 * v1)) * C1 + (C2 * (v2 * v2)) * C2) +
          ((C1 * (v1 * v1)) * C2 + (C2 * (v2 * v2)) * C1) :=
          add_add_add_comm _ _ _ _
  have h_diag1 : (C1 * v1) * (C1 * v1) = (C1 * (v1 * v1)) * C1 := by
    calc (C1 * v1) * (C1 * v1)
      _ = (C1 * C1) * (v1 * v1) := mul_mul_mul_comm C1 v1 C1 v1
      _ = C1 * (C1 * (v1 * v1)) := mul_assoc C1 C1 (v1 * v1)
      _ = (C1 * (v1 * v1)) * C1 := mul_comm C1 (C1 * (v1 * v1))
  have h_diag2 : (C2 * v2) * (C2 * v2) = (C2 * (v2 * v2)) * C2 := by
    calc (C2 * v2) * (C2 * v2)
      _ = (C2 * C2) * (v2 * v2) := mul_mul_mul_comm C2 v2 C2 v2
      _ = C2 * (C2 * (v2 * v2)) := mul_assoc C2 C2 (v2 * v2)
      _ = (C2 * (v2 * v2)) * C2 := mul_comm C2 (C2 * (v2 * v2))
  have h_lhs2 :
      (C1 * v1 + C2 * v2) * (C1 * v1 + C2 * v2) =
        ((C1 * (v1 * v1)) * C1 + (C2 * (v2 * v2)) * C2) +
        ((C1 * C2) * (v1 * v2) + (C1 * C2) * (v1 * v2)) := by
    have hc1 : (C1 * v1) * (C2 * v2) = (C1 * C2) * (v1 * v2) :=
      mul_mul_mul_comm C1 v1 C2 v2
    have hc2 : (C2 * v2) * (C1 * v1) = (C1 * C2) * (v1 * v2) := by
      rw [mul_comm (C2 * v2) (C1 * v1)]
      exact hc1
    calc (C1 * v1 + C2 * v2) * (C1 * v1 + C2 * v2)
      _ = (C1 * v1) * (C1 * v1 + C2 * v2) + (C2 * v2) * (C1 * v1 + C2 * v2) :=
          add_mul _ _ _
      _ = ((C1 * v1) * (C1 * v1) + (C1 * v1) * (C2 * v2)) +
          ((C2 * v2) * (C1 * v1) + (C2 * v2) * (C2 * v2)) := by
          rw [mul_add, mul_add]
      _ = ((C1 * (v1 * v1)) * C1 + (C1 * C2) * (v1 * v2)) +
          ((C2 * (v2 * v2)) * C2 + (C1 * C2) * (v1 * v2)) := by
          rw [h_diag1, h_diag2, hc1, hc2,
              add_comm ((C1 * C2) * (v1 * v2)) ((C2 * (v2 * v2)) * C2)]
      _ = ((C1 * (v1 * v1)) * C1 + (C2 * (v2 * v2)) * C2) +
          ((C1 * C2) * (v1 * v2) + (C1 * C2) * (v1 * v2)) :=
          add_add_add_comm _ _ _ _
  have h_off1 : (C1 * (v1 * v1)) * C2 = (C1 * C2) * (v1 * v1) := by
    rw [mul_comm (C1 * (v1 * v1)) C2, ← mul_assoc C2 C1 (v1 * v1), mul_comm C2 C1]
  have h_off2 : (C2 * (v2 * v2)) * C1 = (C1 * C2) * (v2 * v2) := by
    rw [mul_comm (C2 * (v2 * v2)) C1, ← mul_assoc C1 C2 (v2 * v2)]
  have h_sq_sub :
      (v1 - v2) * (v1 - v2) = (v1 * v1 + v2 * v2) - (v1 * v2 + v1 * v2) := by
    calc (v1 - v2) * (v1 - v2)
      _ = v1 * (v1 - v2) - v2 * (v1 - v2) := sub_mul v1 v2 (v1 - v2)
      _ = (v1 * v1 - v1 * v2) - (v2 * v1 - v2 * v2) := by rw [mul_sub, mul_sub]
      _ = (v1 * v1 - v1 * v2) + (v2 * v2 - v1 * v2) := by
          rw [sub_eq_add_neg (v1 * v1 - v1 * v2) (v2 * v1 - v2 * v2),
              neg_sub (v2 * v1) (v2 * v2), mul_comm v2 v1]
      _ = (v1 * v1 + v2 * v2) - (v1 * v2 + v1 * v2) :=
          sub_add_sub_comm (v1 * v1) (v1 * v2) (v2 * v2) (v1 * v2)
  rw [h_lhs1, h_lhs2, h_off1, h_off2, m50_add_sub_add_left_cancel, h_sq_sub,
      ← mul_add (C1 * C2) (v1 * v1) (v2 * v2),
      ← mul_add (C1 * C2) (v1 * v2) (v1 * v2),
      ← mul_sub (C1 * C2)]

/-! ### Part 2: Dual-Cell Thermodynamic State Definitions & Passive Resistive Bregman Loss -/

/-- Stored electrochemical free energy of a cell with differential capacitance `C` at voltage `v`:
    `E_cell(C, v) = (C · v²) / 2`. -/
def m50_cellEnergy (C v : F) : F :=
  (C * sq v) / 2

/-- Total stored dual-cell battery pack energy `E_pack = C1 · v1² / 2 + C2 · v2² / 2`. -/
def m50_packEnergy (C1 C2 v1 v2 : F) : F :=
  m50_cellEnergy C1 v1 + m50_cellEnergy C2 v2

/-- Total stored dual-cell Coulombic charge `Q_pack = C1 · v1 + C2 · v2`. -/
def m50_packCharge (C1 C2 v1 v2 : F) : F :=
  C1 * v1 + C2 * v2

/-- Stored magnetic kinetic energy of the shared shuttle inductor `L_sh`:
    `E_mag(L_sh, i) = (L_sh · i²) / 2`. -/
def m50_inductorEnergy (L_sh i : F) : F :=
  (L_sh * sq i) / 2

/-- Charge-conserving resistive equilibrium voltage `v_eq = (C1 · v1_0 + C2 · v2_0) / (C1 + C2)`. -/
def m50_resistiveEquilibriumVoltage (C1 C2 v1_0 v2_0 : F) : F :=
  (C1 * v1_0 + C2 * v2_0) / (C1 + C2)

/-- Unavoidable irreversible Bregman mixing free-energy loss of charge-conserving equalization:
    `ΔE_Bregman = ((C1 · C2) / (2 · (C1 + C2))) · (v1_0 - v2_0)²`. -/
def m50_bregmanMixingLoss (C1 C2 v1_0 v2_0 : F) : F :=
  ((C1 * C2) / (2 * (C1 + C2))) * sq (v1_0 - v2_0)

/-- General calculus-free convex Nernst-Gibbs Bregman divergence of a cell with Gibbs free energy
    `U : F → F` and open-circuit chemical potential / OCV `mu : F → F`:
    `D_U(q0, qf) = U(q0) - U(qf) - mu(qf) · (q0 - qf)`. -/
def m50_bregmanDivergence (U mu : F → F) (q0 qf : F) : F :=
  (U q0 - U qf) - mu qf * (q0 - qf)

/-- Implicit-midpoint step of an arbitrary passive / PWM-switched / nonlinear resistive balancer
    between Cell 1 (`C1`) and Cell 2 (`C2`) over step `dt` with effective resistance `R_eff`. -/
structure m50_ResistiveBalancerStep (C1 C2 : F) where
  dt      : F
  R_eff   : F
  v1      : F
  v2      : F
  v1_next : F
  v2_next : F
  i_bal   : F
  h_c1    : C1 * (v1_next - v1) = -(dt * i_bal)
  h_c2    : C2 * (v2_next - v2) = dt * i_bal
  h_ohm   : (v1_next + v1) / 2 - (v2_next + v2) / 2 = R_eff * i_bal

theorem m50_packEnergy_equal_voltage (C1 C2 v : F) :
    m50_packEnergy C1 C2 v v = ((C1 + C2) * sq v) / 2 := by
  unfold m50_packEnergy m50_cellEnergy
  rw [m50_div_add_div_same, ← add_mul]

theorem m50_packCharge_equal_voltage (C1 C2 v : F) :
    m50_packCharge C1 C2 v v = (C1 + C2) * v := by
  unfold m50_packCharge
  exact (add_mul C1 C2 v).symm

theorem m50_bregman_loss_pos {C1 C2 v1_0 v2_0 : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) (hne : v1_0 ≠ v2_0) :
    (0 : F) < m50_bregmanMixingLoss C1 C2 v1_0 v2_0 := by
  unfold m50_bregmanMixingLoss
  have hsum : (0 : F) < C1 + C2 := add_pos hC1 hC2
  have hcoeff : (0 : F) < (C1 * C2) / (2 * (C1 + C2)) :=
    div_pos (OrderedField.mul_pos hC1 hC2) (OrderedField.mul_pos two_pos hsum)
  have hdiff_nz : v1_0 - v2_0 ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
  exact OrderedField.mul_pos hcoeff (sq_pos_of_ne_zero hdiff_nz)

theorem m50_pack_energy_minus_eq_energy {C1 C2 : F} (v1_0 v2_0 : F)
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) :
    m50_packEnergy C1 C2 v1_0 v2_0 -
      m50_packEnergy C1 C2 (m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0)
        (m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0) =
      m50_bregmanMixingLoss C1 C2 v1_0 v2_0 := by
  have hCsum_pos : (0 : F) < C1 + C2 := add_pos hC1 hC2
  have hCsum_nz : C1 + C2 ≠ 0 := ne_of_gt hCsum_pos
  have h2C_nz : 2 * (C1 + C2) ≠ 0 := mul_ne_zero two_ne_zero hCsum_nz
  rw [m50_packEnergy_equal_voltage]
  unfold m50_packEnergy m50_cellEnergy m50_resistiveEquilibriumVoltage m50_bregmanMixingLoss
  rw [m50_div_add_div_same, m50_sq_div hCsum_nz]
  have h_inner :
      (C1 + C2) * (sq (C1 * v1_0 + C2 * v2_0) / sq (C1 + C2)) =
        sq (C1 * v1_0 + C2 * v2_0) / (C1 + C2) := by
    have hsq_nz : sq (C1 + C2) ≠ 0 := mul_ne_zero hCsum_nz hCsum_nz
    apply eq_of_mul_right_cancel hCsum_nz
    rw [div_mul_cancel _ hCsum_nz]
    calc ((C1 + C2) * (sq (C1 * v1_0 + C2 * v2_0) / sq (C1 + C2))) * (C1 + C2)
      _ = (sq (C1 * v1_0 + C2 * v2_0) / sq (C1 + C2)) * ((C1 + C2) * (C1 + C2)) := by
          rw [mul_comm (C1 + C2) _, mul_assoc]
      _ = (sq (C1 * v1_0 + C2 * v2_0) / sq (C1 + C2)) * sq (C1 + C2) := rfl
      _ = sq (C1 * v1_0 + C2 * v2_0) := div_mul_cancel _ hsq_nz
  rw [h_inner]
  apply eq_of_mul_right_cancel h2C_nz
  have h_rhs :
      (((C1 * C2) / (2 * (C1 + C2))) * sq (v1_0 - v2_0)) * (2 * (C1 + C2)) =
        (C1 * C2) * sq (v1_0 - v2_0) := by
    rw [mul_comm (((C1 * C2) / (2 * (C1 + C2)))) (sq (v1_0 - v2_0)),
        mul_assoc (sq (v1_0 - v2_0)) _ (2 * (C1 + C2)),
        div_mul_cancel (C1 * C2) h2C_nz, mul_comm]
  have h_lhs :
      ((C1 * sq v1_0 + C2 * sq v2_0) / 2 -
        (sq (C1 * v1_0 + C2 * v2_0) / (C1 + C2)) / 2) * (2 * (C1 + C2)) =
        (C1 * sq v1_0 + C2 * sq v2_0) * (C1 + C2) - sq (C1 * v1_0 + C2 * v2_0) := by
    calc ((C1 * sq v1_0 + C2 * sq v2_0) / 2 -
            (sq (C1 * v1_0 + C2 * v2_0) / (C1 + C2)) / 2) * (2 * (C1 + C2))
      _ = (((C1 * sq v1_0 + C2 * sq v2_0) / 2 -
            (sq (C1 * v1_0 + C2 * v2_0) / (C1 + C2)) / 2) * 2) * (C1 + C2) :=
          (mul_assoc _ 2 (C1 + C2)).symm
      _ = ((C1 * sq v1_0 + C2 * sq v2_0) -
            (sq (C1 * v1_0 + C2 * v2_0) / (C1 + C2))) * (C1 + C2) := by
          rw [sub_mul _ _ 2, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
      _ = (C1 * sq v1_0 + C2 * sq v2_0) * (C1 + C2) -
            sq (C1 * v1_0 + C2 * v2_0) := by
          rw [sub_mul, div_mul_cancel _ hCsum_nz]
  rw [h_lhs, h_rhs]
  exact m50_lagrange_bregman_poly C1 C2 v1_0 v2_0

theorem m50_resistive_step_charge_and_first_law {C1 C2 : F} (s : m50_ResistiveBalancerStep C1 C2) :
    m50_packCharge C1 C2 s.v1_next s.v2_next = m50_packCharge C1 C2 s.v1 s.v2 ∧
    (m50_packEnergy C1 C2 s.v1_next s.v2_next - m50_packEnergy C1 C2 s.v1 s.v2) +
      s.dt * (s.R_eff * sq s.i_bal) = 0 := by
  constructor
  · unfold m50_packCharge
    apply sub_eq_zero_iff.mp
    calc (C1 * s.v1_next + C2 * s.v2_next) - (C1 * s.v1 + C2 * s.v2)
      _ = (C1 * s.v1_next - C1 * s.v1) + (C2 * s.v2_next - C2 * s.v2) :=
          (sub_add_sub_comm _ _ _ _).symm
      _ = C1 * (s.v1_next - s.v1) + C2 * (s.v2_next - s.v2) := by
          rw [← mul_sub, ← mul_sub]
      _ = -(s.dt * s.i_bal) + (s.dt * s.i_bal) := by rw [s.h_c1, s.h_c2]
      _ = 0 := neg_add_cancel _
  · unfold m50_packEnergy m50_cellEnergy
    have h_ediff :
        ((C1 * sq s.v1_next) / 2 + (C2 * sq s.v2_next) / 2) -
        ((C1 * sq s.v1) / 2 + (C2 * sq s.v2) / 2) =
          ((C1 * sq s.v1_next) / 2 - (C1 * sq s.v1) / 2) +
          ((C2 * sq s.v2_next) / 2 - (C2 * sq s.v2) / 2) :=
      (sub_add_sub_comm _ _ _ _).symm
    rw [h_ediff, midpoint_quadratic_diff C1 s.v1_next s.v1,
        midpoint_quadratic_diff C2 s.v2_next s.v2, s.h_c1, s.h_c2]
    have h_work :
        (-(s.dt * s.i_bal)) * ((s.v1_next + s.v1) / 2) +
        (s.dt * s.i_bal) * ((s.v2_next + s.v2) / 2) =
          -(s.dt * (s.R_eff * sq s.i_bal)) := by
      calc (-(s.dt * s.i_bal)) * ((s.v1_next + s.v1) / 2) +
             (s.dt * s.i_bal) * ((s.v2_next + s.v2) / 2)
        _ = (s.dt * s.i_bal) * ((s.v2_next + s.v2) / 2 - (s.v1_next + s.v1) / 2) := by
            rw [neg_mul, add_comm, ← sub_eq_add_neg, ← mul_sub]
        _ = (s.dt * s.i_bal) * (-(((s.v1_next + s.v1) / 2) - ((s.v2_next + s.v2) / 2))) := by
            rw [neg_sub]
        _ = -((s.dt * s.i_bal) * (s.R_eff * s.i_bal)) := by
            rw [s.h_ohm, mul_neg]
        _ = -(s.dt * (s.R_eff * sq s.i_bal)) := by
            unfold sq
            rw [mul_assoc s.dt s.i_bal (s.R_eff * s.i_bal),
                ← mul_assoc s.i_bal s.R_eff s.i_bal, mul_comm s.i_bal s.R_eff,
                mul_assoc s.R_eff s.i_bal s.i_bal]
    rw [h_work, neg_add_cancel]

/-- **Flagship Theorem 1 (`invented_resistive_battery_balancer_unavoidable_bregman_loss`)**:
    Fundamental Irreversible Bregman Loss of Any Passive / Switched-Resistor Battery Equalizer:
    1. Equalizing unequal cells `(C1, C2 > 0, v1_0 ≠ v2_0)` to common charge-conserving equilibrium
       `v_eq = (C1 · v1_0 + C2 · v2_0) / (C1 + C2)` preserves total charge while inevitably
       destroying the exact positive free energy
       `ΔE_Bregman = ((C1 · C2) / (2 · (C1 + C2))) · (v1_0 - v2_0)² > 0`.
    2. Across ANY `K`-step implicit-midpoint resistive / PWM-switched-resistor trajectory
       `(steps : Nat → m50_ResistiveBalancerStep C1 C2)` with arbitrary variable timesteps `dt_k`
       and arbitrary time-varying resistance schedule `R_eff_k` reaching `v1 K = v2 K`,
       the final voltage is forced to `v1 K = v2 K = v_eq` and cumulative Joule dissipation equals
       `ΔE_Bregman` identically — completely independent of `K`, `dt_k`, and `R_eff_k`! -/
theorem invented_resistive_battery_balancer_unavoidable_bregman_loss
    {C1 C2 v1_0 v2_0 : F} (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) (hne : v1_0 ≠ v2_0) :
    let v_eq := m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0
    m50_packCharge C1 C2 v_eq v_eq = m50_packCharge C1 C2 v1_0 v2_0 ∧
    (0 : F) < m50_bregmanMixingLoss C1 C2 v1_0 v2_0 ∧
    m50_packEnergy C1 C2 v1_0 v2_0 - m50_packEnergy C1 C2 v_eq v_eq =
      m50_bregmanMixingLoss C1 C2 v1_0 v2_0 ∧
    (∀ (K : Nat) (v1 v2 : Nat → F) (steps : Nat → m50_ResistiveBalancerStep C1 C2),
      v1 0 = v1_0 → v2 0 = v2_0 →
      (∀ k : Nat, (steps k).v1 = v1 k ∧ (steps k).v2 = v2 k ∧
                  (steps k).v1_next = v1 (k + 1) ∧ (steps k).v2_next = v2 (k + 1)) →
      v1 K = v2 K →
      v1 K = v_eq ∧ v2 K = v_eq ∧
      cumTrajectorySum (fun k => (steps k).dt * ((steps k).R_eff * sq (steps k).i_bal)) K =
        m50_bregmanMixingLoss C1 C2 v1_0 v2_0) := by
  have hCsum_nz : C1 + C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h_chg :
      m50_packCharge C1 C2 (m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0)
        (m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0) =
        m50_packCharge C1 C2 v1_0 v2_0 := by
    rw [m50_packCharge_equal_voltage]
    unfold m50_resistiveEquilibriumVoltage m50_packCharge
    exact mul_div_cancel_left _ hCsum_nz
  refine ⟨h_chg, m50_bregman_loss_pos hC1 hC2 hne,
          m50_pack_energy_minus_eq_energy v1_0 v2_0 hC1 hC2, ?_⟩
  intro K v1 v2 steps hv1_0 hv2_0 h_link h_eqK
  have h_inv_chg : ∀ n : Nat, m50_packCharge C1 C2 (v1 n) (v2 n) = m50_packCharge C1 C2 v1_0 v2_0 := by
    intro n
    induction n with
    | zero => rw [hv1_0, hv2_0]
    | succ k ih =>
      have hk := h_link k
      have hstep := (m50_resistive_step_charge_and_first_law (steps k)).1
      rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2] at hstep
      exact hstep.trans ih
  have hK_chg : (C1 + C2) * v1 K = C1 * v1_0 + C2 * v2_0 := by
    have h1 := h_inv_chg K
    rw [← h_eqK, m50_packCharge_equal_voltage] at h1
    exact h1
  have hv1K : v1 K = m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0 :=
    (eq_div_iff_mul_eq hCsum_nz).mpr hK_chg
  have hv2K : v2 K = m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0 :=
    h_eqK.symm.trans hv1K
  have h_traj :
      (m50_packEnergy C1 C2 (v1 K) (v2 K) - m50_packEnergy C1 C2 (v1 0) (v2 0)) +
        cumTrajectorySum (fun k => (steps k).dt * ((steps k).R_eff * sq (steps k).i_bal)) K =
        cumTrajectorySum (fun _ => (0 : F)) K :=
    simulator_trajectory_conservation K
      (fun k => m50_packEnergy C1 C2 (v1 k) (v2 k))
      (fun k => (steps k).dt * ((steps k).R_eff * sq (steps k).i_bal))
      (fun _ => (0 : F))
      (fun k => by
        have hk := h_link k
        have hstep := (m50_resistive_step_charge_and_first_law (steps k)).2
        rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2] at hstep
        exact hstep)
  rw [m50_zero_sum K, hv1_0, hv2_0, hv1K, hv2K] at h_traj
  have h_qsum :
      cumTrajectorySum (fun k => (steps k).dt * ((steps k).R_eff * sq (steps k).i_bal)) K =
        m50_packEnergy C1 C2 v1_0 v2_0 -
          m50_packEnergy C1 C2 (m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0)
            (m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0) := by
    have h_neg := eq_neg_of_add_eq_zero h_traj
    rw [h_neg, neg_sub]
  rw [m50_pack_energy_minus_eq_energy v1_0 v2_0 hC1 hC2] at h_qsum
  exact ⟨hv1K, hv2K, h_qsum⟩

/-- **Flagship Theorem 2 (`invented_general_convex_nernst_gibbs_bregman_balancing_loss`)**:
    Nonlinear Convex Nernst-Gibbs Bregman Mixing Theorem (Zero Linearization / Zero Calculus):
    For arbitrary nonlinear convex electrochemical cells `(U1, mu1)` and `(U2, mu2)` (LFP, NMC,
    solid-state, logarithmic Nernst) equalized to common OCV `mu1 q1_f = mu2 q2_f` under charge
    conservation `q1_f + q2_f = q1_0 + q2_0`, the open-circuit chemical-potential work terms cancel
    identically so total free-energy loss equals the sum of cell Bregman divergences:
    `(U1 q1_0 + U2 q2_0) - (U1 q1_f + U2 q2_f) = D_{U1}(q1_0, q1_f) + D_{U2}(q2_0, q2_f) > 0`
    whenever `U1` is strictly convex (`q1_0 ≠ q1_f → 0 < D_{U1}(q1_0, q1_f)`), `U2` is convex, and
    `q1_0 ≠ q1_f`! -/
theorem invented_general_convex_nernst_gibbs_bregman_balancing_loss
    (U1 mu1 U2 mu2 : F → F) {q1_0 q2_0 q1_f q2_f : F}
    (h_chg : q1_f + q2_f = q1_0 + q2_0)
    (h_ocv_eq : mu1 q1_f = mu2 q2_f)
    (h_conv1 : q1_0 ≠ q1_f → (0 : F) < m50_bregmanDivergence U1 mu1 q1_0 q1_f)
    (h_conv2 : (0 : F) ≤ m50_bregmanDivergence U2 mu2 q2_0 q2_f) :
    (U1 q1_0 + U2 q2_0) - (U1 q1_f + U2 q2_f) =
      m50_bregmanDivergence U1 mu1 q1_0 q1_f + m50_bregmanDivergence U2 mu2 q2_0 q2_f ∧
    (q1_0 ≠ q1_f → (0 : F) < (U1 q1_0 + U2 q2_0) - (U1 q1_f + U2 q2_f)) := by
  have h_dq_sum : (q1_0 - q1_f) + (q2_0 - q2_f) = 0 := by
    rw [sub_add_sub_comm, ← h_chg, sub_self]
  have h_work_zero : mu1 q1_f * (q1_0 - q1_f) + mu2 q2_f * (q2_0 - q2_f) = 0 := by
    rw [← h_ocv_eq, ← mul_add, h_dq_sum, mul_zero]
  have h_decomp :
      (U1 q1_0 + U2 q2_0) - (U1 q1_f + U2 q2_f) =
        m50_bregmanDivergence U1 mu1 q1_0 q1_f + m50_bregmanDivergence U2 mu2 q2_0 q2_f := by
    unfold m50_bregmanDivergence
    calc (U1 q1_0 + U2 q2_0) - (U1 q1_f + U2 q2_f)
      _ = ((U1 q1_0 - U1 q1_f) + (U2 q2_0 - U2 q2_f)) - 0 := by
          rw [sub_zero, sub_add_sub_comm]
      _ = ((U1 q1_0 - U1 q1_f) + (U2 q2_0 - U2 q2_f)) -
          (mu1 q1_f * (q1_0 - q1_f) + mu2 q2_f * (q2_0 - q2_f)) := by
          rw [h_work_zero]
      _ = ((U1 q1_0 - U1 q1_f) - mu1 q1_f * (q1_0 - q1_f)) +
          ((U2 q2_0 - U2 q2_f) - mu2 q2_f * (q2_0 - q2_f)) :=
          (sub_add_sub_comm _ _ _ _).symm
  refine ⟨h_decomp, ?_⟩
  intro h_neq
  rw [h_decomp]
  exact add_pos_of_pos_of_nonneg (h_conv1 h_neq) h_conv2

/-- **Flagship Theorem 3 (`invented_series_charge_conserving_equalizer_impossibility`)**:
    Topological No-Go Theorem (**Theorem A**):
    NO 2-terminal charge-conserving element (`m50_packCharge C1 C2 v1_f v2_f = m50_packCharge C1 C2 v1_0 v2_0`,
    even lossless nonlinear LC, flying-capacitor-in-series, or memristive!) obeying global energy
    conservation `(E_pack_f + E_aux_f) - (E_pack_0 + E_aux_0) + Q_diss = 0` (`E_aux_0 ≤ E_aux_f`,
    `0 ≤ Q_diss`) can EVER equalize unequal cells (`v1_0 ≠ v2_0 → v1_f = v2_f`) at rest
    (`E_aux_f = E_aux_0`) without burning or trapping at least `ΔE_Bregman > 0`! -/
theorem invented_series_charge_conserving_equalizer_impossibility
    {C1 C2 v1_0 v2_0 v1_f v2_f E_aux_0 E_aux_f Q_diss : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) (hne : v1_0 ≠ v2_0)
    (h_chg_cons : m50_packCharge C1 C2 v1_f v2_f = m50_packCharge C1 C2 v1_0 v2_0)
    (h_energy_cons :
      (m50_packEnergy C1 C2 v1_f v2_f + E_aux_f) -
        (m50_packEnergy C1 C2 v1_0 v2_0 + E_aux_0) + Q_diss = 0)
    (h_eq_f : v1_f = v2_f) :
    v1_f = m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0 ∧
    (E_aux_f - E_aux_0) + Q_diss = m50_bregmanMixingLoss C1 C2 v1_0 v2_0 ∧
    (0 : F) < (E_aux_f - E_aux_0) + Q_diss ∧
    (Q_diss = 0 → (0 : F) < E_aux_f - E_aux_0) ∧
    ¬ (E_aux_f = E_aux_0 ∧ Q_diss = 0) := by
  have hCsum_nz : C1 + C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h_chg_eq : (C1 + C2) * v1_f = C1 * v1_0 + C2 * v2_0 := by
    have hc := h_chg_cons
    rw [← h_eq_f, m50_packCharge_equal_voltage] at hc
    exact hc
  have hv1f : v1_f = m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0 :=
    (eq_div_iff_mul_eq hCsum_nz).mpr h_chg_eq
  have hv2f : v2_f = m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0 :=
    h_eq_f.symm.trans hv1f
  have h_split :
      (E_aux_f - E_aux_0) + Q_diss =
        m50_packEnergy C1 C2 v1_0 v2_0 - m50_packEnergy C1 C2 v1_f v2_f := by
    have h_rearr :
        (m50_packEnergy C1 C2 v1_f v2_f - m50_packEnergy C1 C2 v1_0 v2_0) +
          ((E_aux_f - E_aux_0) + Q_diss) = 0 := by
      rw [← add_assoc, sub_add_sub_comm]
      exact h_energy_cons
    have h_neg := eq_neg_of_add_eq_zero h_rearr
    rw [h_neg, neg_sub]
  rw [hv1f, hv2f, m50_pack_energy_minus_eq_energy v1_0 v2_0 hC1 hC2] at h_split
  have h_bpos : (0 : F) < m50_bregmanMixingLoss C1 C2 v1_0 v2_0 :=
    m50_bregman_loss_pos hC1 hC2 hne
  have h_sum_pos : (0 : F) < (E_aux_f - E_aux_0) + Q_diss := by
    rw [h_split]
    exact h_bpos
  refine ⟨hv1f, h_split, h_sum_pos, ?_, ?_⟩
  · intro hQ0
    rw [hQ0, add_zero] at h_sum_pos
    exact h_sum_pos
  · intro h_both
    rw [h_both.1, sub_self, h_both.2, add_zero] at h_sum_pos
    exact OrderedField.lt_irrefl 0 h_sum_pos

/-! ### Part 3: Differential Inductive Bregman Kinetic Capture & Pack-Bus ZCS Injection -/

/-- Phase 1 differential inductive capture step (`L_sh` across `v1 - v2` starting at `i_L = 0`). -/
structure m50_DifferentialCaptureStep (C1 C2 L_sh : F) where
  dt1  : F
  v1_0 : F
  v2_0 : F
  v1_1 : F
  v2_1 : F
  i_pk : F
  h_c1 : C1 * (v1_1 - v1_0) = -(dt1 * (i_pk / 2))
  h_c2 : C2 * (v2_1 - v2_0) = dt1 * (i_pk / 2)
  h_l  : L_sh * i_pk = dt1 * (((v1_1 - v2_1) + (v1_0 - v2_0)) / 2)

/-- Phase 2 symmetric pack-bus ZCS landing step (`L_sh` decelerating from `i_pk` to `i_end = 0`
    while raising both equalized cells together from `v_eq` to `v_bal`). -/
structure m50_PackBusZCSLandingStep (C1 C2 L_sh : F) where
  dt2   : F
  v_eq  : F
  v_bal : F
  i_pk  : F
  h_bus : (C1 + C2) * (v_bal - v_eq) = dt2 * (i_pk / 2)
  h_zcs : L_sh * (0 - i_pk) = -(dt2 * ((v_bal + v_eq) / 2))

/-- **Flagship Theorem 4 (`invented_zcs_inductive_shuttle_bregman_kinetic_capture`)**:
    Exact Differential Kinetic Capture & Pack-Bus ZCS Recovery:
    1. Any implicit-midpoint differential capture step (`m50_DifferentialCaptureStep`) conserves
       total cell + magnetic energy (`E_pack_1 + E_mag(i_pk) = E_pack_0`) and total cell charge.
    2. At the quarter-wave resonance timing `(C1 + C2) · dt1² = 4 · L_sh · C1 · C2` (`dt1 ≠ 0`),
       the cells land at **exact equalization** `v1_1 = v2_1 = v_eq` while **100% of `ΔE_Bregman`**
       is captured cleanly as magnetic kinetic energy `L_sh · i_pk² / 2 = ΔE_Bregman > 0`!
    3. Following capture with a symmetric pack-bus ZCS landing step (`m50_PackBusZCSLandingStep`)
       decelerates `i_L` cleanly to `0` while returning `100%` of `ΔE_Bregman` into the battery pack:
       `m50_packEnergy C1 C2 v_bal v_bal = m50_packEnergy C1 C2 v1_0 v2_0`! -/
theorem invented_zcs_inductive_shuttle_bregman_kinetic_capture
    {C1 C2 L_sh : F} (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2)
    (s : m50_DifferentialCaptureStep C1 C2 L_sh) :
    m50_packCharge C1 C2 s.v1_1 s.v2_1 = m50_packCharge C1 C2 s.v1_0 s.v2_0 ∧
    m50_packEnergy C1 C2 s.v1_1 s.v2_1 + m50_inductorEnergy L_sh s.i_pk =
      m50_packEnergy C1 C2 s.v1_0 s.v2_0 ∧
    (s.dt1 ≠ 0 → (C1 + C2) * sq s.dt1 = 4 * (L_sh * (C1 * C2)) →
      s.v1_1 = m50_resistiveEquilibriumVoltage C1 C2 s.v1_0 s.v2_0 ∧
      s.v2_1 = m50_resistiveEquilibriumVoltage C1 C2 s.v1_0 s.v2_0 ∧
      m50_inductorEnergy L_sh s.i_pk = m50_bregmanMixingLoss C1 C2 s.v1_0 s.v2_0) ∧
    (∀ (p : m50_PackBusZCSLandingStep C1 C2 L_sh),
      p.v_eq = m50_resistiveEquilibriumVoltage C1 C2 s.v1_0 s.v2_0 →
      p.i_pk = s.i_pk →
      s.v1_1 = p.v_eq → s.v2_1 = p.v_eq →
      m50_packEnergy C1 C2 p.v_bal p.v_bal = m50_packEnergy C1 C2 s.v1_0 s.v2_0) := by
  have hCsum_nz : C1 + C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h_chg : m50_packCharge C1 C2 s.v1_1 s.v2_1 = m50_packCharge C1 C2 s.v1_0 s.v2_0 := by
    unfold m50_packCharge
    apply sub_eq_zero_iff.mp
    calc (C1 * s.v1_1 + C2 * s.v2_1) - (C1 * s.v1_0 + C2 * s.v2_0)
      _ = C1 * (s.v1_1 - s.v1_0) + C2 * (s.v2_1 - s.v2_0) := by
          rw [← sub_add_sub_comm, ← mul_sub, ← mul_sub]
      _ = -(s.dt1 * (s.i_pk / 2)) + (s.dt1 * (s.i_pk / 2)) := by rw [s.h_c1, s.h_c2]
      _ = 0 := neg_add_cancel _
  have h_cons :
      m50_packEnergy C1 C2 s.v1_1 s.v2_1 + m50_inductorEnergy L_sh s.i_pk =
        m50_packEnergy C1 C2 s.v1_0 s.v2_0 := by
    apply sub_eq_zero_iff.mp
    have h_l_diff : m50_inductorEnergy L_sh s.i_pk = L_sh * s.i_pk * (s.i_pk / 2) := by
      have hm := midpoint_quadratic_diff L_sh s.i_pk 0
      rw [m50_sq_zero, mul_zero, m50_zero_div, sub_zero, sub_zero, add_zero] at hm
      exact hm
    unfold m50_packEnergy m50_cellEnergy
    have h_rearr_e :
        (((C1 * sq s.v1_1) / 2 + (C2 * sq s.v2_1) / 2) + m50_inductorEnergy L_sh s.i_pk) -
          ((C1 * sq s.v1_0) / 2 + (C2 * sq s.v2_0) / 2) =
        (((C1 * sq s.v1_1) / 2 - (C1 * sq s.v1_0) / 2) +
         ((C2 * sq s.v2_1) / 2 - (C2 * sq s.v2_0) / 2)) + m50_inductorEnergy L_sh s.i_pk := by
      rw [sub_eq_add_neg (((C1 * sq s.v1_1) / 2 + (C2 * sq s.v2_1) / 2) + _),
          add_comm ((C1 * sq s.v1_1) / 2 + (C2 * sq s.v2_1) / 2) (m50_inductorEnergy L_sh s.i_pk),
          add_assoc (m50_inductorEnergy L_sh s.i_pk),
          ← sub_eq_add_neg ((C1 * sq s.v1_1) / 2 + (C2 * sq s.v2_1) / 2),
          ← sub_add_sub_comm, add_comm (m50_inductorEnergy L_sh s.i_pk)]
    rw [h_rearr_e, midpoint_quadratic_diff C1 s.v1_1 s.v1_0,
        midpoint_quadratic_diff C2 s.v2_1 s.v2_0, h_l_diff, s.h_c1, s.h_c2, s.h_l]
    have h_mid :
        ((s.v2_1 + s.v2_0) / 2 - (s.v1_1 + s.v1_0) / 2) +
          (((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) / 2) = 0 := by
      rw [m50_div_sub_div_same, m50_div_add_div_same, sub_add_sub_comm s.v1_1 s.v2_1 s.v1_0 s.v2_0,
          ← neg_sub (s.v1_1 + s.v1_0) (s.v2_1 + s.v2_0), neg_add_cancel, m50_zero_div]
    have h_l_term :
        (s.dt1 * (((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) / 2)) * (s.i_pk / 2) =
          (s.dt1 * (s.i_pk / 2)) * (((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) / 2) := by
      rw [mul_assoc s.dt1 _ (s.i_pk / 2),
          mul_comm (((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) / 2) (s.i_pk / 2),
          ← mul_assoc s.dt1 (s.i_pk / 2)]
    calc ((-(s.dt1 * (s.i_pk / 2))) * ((s.v1_1 + s.v1_0) / 2) +
           (s.dt1 * (s.i_pk / 2)) * ((s.v2_1 + s.v2_0) / 2)) +
          (s.dt1 * (((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) / 2)) * (s.i_pk / 2)
      _ = (s.dt1 * (s.i_pk / 2)) * ((s.v2_1 + s.v2_0) / 2 - (s.v1_1 + s.v1_0) / 2) +
          (s.dt1 * (s.i_pk / 2)) * (((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) / 2) := by
          rw [neg_mul, add_comm (-((s.dt1 * (s.i_pk / 2)) * ((s.v1_1 + s.v1_0) / 2))),
              ← sub_eq_add_neg, ← mul_sub, h_l_term]
      _ = (s.dt1 * (s.i_pk / 2)) *
          (((s.v2_1 + s.v2_0) / 2 - (s.v1_1 + s.v1_0) / 2) +
           (((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) / 2)) := (mul_add _ _ _).symm
      _ = 0 := by rw [h_mid, mul_zero]
  refine ⟨h_chg, h_cons, ?_, ?_⟩
  · intro hdt_nz h_qwave
    have h_diff_kcl :
        (C1 * C2) * ((s.v1_1 - s.v2_1) - (s.v1_0 - s.v2_0)) =
          -((C1 + C2) * (s.dt1 * (s.i_pk / 2))) := by
      have h1 : C2 * (C1 * (s.v1_1 - s.v1_0)) = -(C2 * (s.dt1 * (s.i_pk / 2))) := by
        rw [s.h_c1, mul_neg]
      have h2 : C1 * (C2 * (s.v2_1 - s.v2_0)) = C1 * (s.dt1 * (s.i_pk / 2)) := by
        rw [s.h_c2]
      calc (C1 * C2) * ((s.v1_1 - s.v2_1) - (s.v1_0 - s.v2_0))
        _ = (C1 * C2) * ((s.v1_1 - s.v1_0) - (s.v2_1 - s.v2_0)) := by
            have hswap : (s.v1_1 - s.v2_1) - (s.v1_0 - s.v2_0) =
                (s.v1_1 - s.v1_0) - (s.v2_1 - s.v2_0) := by
              rw [sub_eq_add_neg (s.v1_1 - s.v2_1) (s.v1_0 - s.v2_0), neg_sub,
                  sub_add_sub_comm s.v1_1 s.v2_1 s.v2_0 s.v1_0,
                  add_comm s.v2_1 s.v1_0, ← sub_add_sub_comm s.v1_1 s.v1_0 s.v2_0 s.v2_1,
                  ← neg_sub s.v2_1 s.v2_0, ← sub_eq_add_neg]
            rw [hswap]
        _ = C2 * (C1 * (s.v1_1 - s.v1_0)) - C1 * (C2 * (s.v2_1 - s.v2_0)) := by
            rw [mul_sub, mul_comm C1 C2, mul_assoc C2 C1, mul_comm C2 C1, mul_assoc C1 C2]
        _ = -(C2 * (s.dt1 * (s.i_pk / 2))) - C1 * (s.dt1 * (s.i_pk / 2)) := by rw [h1, h2]
        _ = -((C1 + C2) * (s.dt1 * (s.i_pk / 2))) := by
            rw [sub_eq_add_neg, ← neg_add, add_comm (C2 * _) (C1 * _), ← add_mul]
    have h_4L :
        (4 * (L_sh * (C1 * C2))) * ((s.v1_1 - s.v2_1) - (s.v1_0 - s.v2_0)) =
          -((C1 + C2) * sq s.dt1) * ((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) := by
      have h_2L_ipk : (2 * L_sh) * s.i_pk = s.dt1 * ((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) := by
        calc (2 * L_sh) * s.i_pk
          _ = 2 * (L_sh * s.i_pk) := mul_assoc 2 L_sh s.i_pk
          _ = 2 * (s.dt1 * (((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) / 2)) := by rw [s.h_l]
          _ = s.dt1 * (2 * (((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) / 2)) := by
              rw [← mul_assoc 2 s.dt1, mul_comm 2 s.dt1, mul_assoc s.dt1 2]
          _ = s.dt1 * ((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) := by
              rw [mul_div_cancel_left _ two_ne_zero]
      calc (4 * (L_sh * (C1 * C2))) * ((s.v1_1 - s.v2_1) - (s.v1_0 - s.v2_0))
        _ = (4 * L_sh) * ((C1 * C2) * ((s.v1_1 - s.v2_1) - (s.v1_0 - s.v2_0))) := by
            rw [← mul_assoc 4 L_sh (C1 * C2), mul_assoc (4 * L_sh) (C1 * C2)]
        _ = (4 * L_sh) * (-((C1 + C2) * (s.dt1 * (s.i_pk / 2)))) := by rw [h_diff_kcl]
        _ = -((C1 + C2) * (s.dt1 * ((4 * L_sh) * (s.i_pk / 2)))) := by
            rw [mul_neg, ← mul_assoc (4 * L_sh) (C1 + C2), mul_comm (4 * L_sh) (C1 + C2),
                mul_assoc (C1 + C2) (4 * L_sh), ← mul_assoc (4 * L_sh) s.dt1,
                mul_comm (4 * L_sh) s.dt1, mul_assoc s.dt1 (4 * L_sh)]
        _ = -((C1 + C2) * (s.dt1 * ((2 * L_sh) * s.i_pk))) := by
            have h42 : (4 * L_sh) * (s.i_pk / 2) = (2 * L_sh) * s.i_pk := by
              rw [m50_four_eq_two_mul_two, mul_assoc 2 2 L_sh, mul_comm 2 (2 * L_sh),
                  mul_assoc (2 * L_sh) 2 (s.i_pk / 2), mul_div_cancel_left _ two_ne_zero]
            rw [h42]
        _ = -((C1 + C2) * sq s.dt1) * ((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) := by
            unfold sq
            rw [h_2L_ipk, ← mul_assoc s.dt1 s.dt1, ← mul_assoc (C1 + C2) (s.dt1 * s.dt1), neg_mul]
    rw [← h_qwave] at h_4L
    have h_k_nz : (C1 + C2) * sq s.dt1 ≠ 0 :=
      mul_ne_zero hCsum_nz (mul_ne_zero hdt_nz hdt_nz)
    have h_eq_diff : s.v1_1 - s.v2_1 = 0 := by
      have h_lin :
          (s.v1_1 - s.v2_1) - (s.v1_0 - s.v2_0) =
            -((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) := by
        apply m50_eq_of_mul_left_cancel h_k_nz
        rw [h_4L, neg_mul, mul_neg]
      have h_two : 2 * (s.v1_1 - s.v2_1) = 0 := by
        rw [m50_two_mul]
        calc (s.v1_1 - s.v2_1) + (s.v1_1 - s.v2_1)
          _ = ((s.v1_1 - s.v2_1) - (s.v1_0 - s.v2_0)) + ((s.v1_0 - s.v2_0) + (s.v1_1 - s.v2_1)) := by
              rw [← add_assoc ((s.v1_1 - s.v2_1) - (s.v1_0 - s.v2_0)), sub_add_cancel]
          _ = ((s.v1_1 - s.v2_1) - (s.v1_0 - s.v2_0)) + ((s.v1_1 - s.v2_1) + (s.v1_0 - s.v2_0)) := by
              rw [add_comm (s.v1_0 - s.v2_0) (s.v1_1 - s.v2_1)]
          _ = 0 := by rw [h_lin, neg_add_cancel]
      exact m50_eq_of_mul_left_cancel two_ne_zero (h_two.trans (mul_zero 2).symm)
    have hv12 : s.v1_1 = s.v2_1 := sub_eq_zero_iff.mp h_eq_diff
    have hv1_eq : s.v1_1 = m50_resistiveEquilibriumVoltage C1 C2 s.v1_0 s.v2_0 := by
      apply (eq_div_iff_mul_eq hCsum_nz).mpr
      have hc := h_chg
      rw [← hv12, m50_packCharge_equal_voltage] at hc
      exact hc
    have hv2_eq : s.v2_1 = m50_resistiveEquilibriumVoltage C1 C2 s.v1_0 s.v2_0 :=
      hv12.symm.trans hv1_eq
    have h_mag : m50_inductorEnergy L_sh s.i_pk = m50_bregmanMixingLoss C1 C2 s.v1_0 s.v2_0 := by
      have h_e :
          m50_inductorEnergy L_sh s.i_pk =
            m50_packEnergy C1 C2 s.v1_0 s.v2_0 - m50_packEnergy C1 C2 s.v1_1 s.v2_1 := by
        rw [← h_cons, add_comm, add_sub_cancel]
      rw [h_e, hv1_eq, hv2_eq]
      exact m50_pack_energy_minus_eq_energy s.v1_0 s.v2_0 hC1 hC2
    exact ⟨hv1_eq, hv2_eq, h_mag⟩
  · intro p _ hp_ipk hv1 hv2
    have h_bus_cons :
        m50_packEnergy C1 C2 p.v_bal p.v_bal =
          m50_packEnergy C1 C2 p.v_eq p.v_eq + m50_inductorEnergy L_sh p.i_pk := by
      rw [m50_packEnergy_equal_voltage, m50_packEnergy_equal_voltage]
      apply sub_eq_zero_iff.mp
      have hm := midpoint_quadratic_diff (C1 + C2) p.v_bal p.v_eq
      have hl := midpoint_quadratic_diff L_sh 0 p.i_pk
      rw [m50_sq_zero, mul_zero, m50_zero_div, zero_add] at hl
      have hl2 : m50_inductorEnergy L_sh p.i_pk = -(L_sh * (0 - p.i_pk) * (p.i_pk / 2)) := by
        unfold m50_inductorEnergy
        have hneg : -((0 : F) - (L_sh * sq p.i_pk) / 2) = (L_sh * sq p.i_pk) / 2 := by
          rw [neg_sub, sub_zero]
        rw [← hneg, hl]
      calc ((C1 + C2) * sq p.v_bal) / 2 -
             (((C1 + C2) * sq p.v_eq) / 2 + m50_inductorEnergy L_sh p.i_pk)
        _ = (((C1 + C2) * sq p.v_bal) / 2 - ((C1 + C2) * sq p.v_eq) / 2) -
              m50_inductorEnergy L_sh p.i_pk := by
            rw [sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = (p.dt2 * (p.i_pk / 2)) * ((p.v_bal + p.v_eq) / 2) -
              (-( (-(p.dt2 * ((p.v_bal + p.v_eq) / 2))) * (p.i_pk / 2))) := by
            rw [hm, hl2, p.h_bus, p.h_zcs]
        _ = 0 := by
            rw [neg_mul, neg_neg, mul_assoc p.dt2 ((p.v_bal + p.v_eq) / 2) (p.i_pk / 2),
                mul_comm ((p.v_bal + p.v_eq) / 2) (p.i_pk / 2),
                ← mul_assoc p.dt2 (p.i_pk / 2) ((p.v_bal + p.v_eq) / 2), sub_self]
    rw [h_bus_cons, hp_ipk, ← hv1]
    have h_pack1 : m50_packEnergy C1 C2 s.v1_1 s.v1_1 = m50_packEnergy C1 C2 s.v1_1 s.v2_1 := by
      rw [hv1, hv2]
    rw [h_pack1]
    exact h_cons

/-! ### Part 4: Invented 3-Terminal Single-Inductor Buck-Boost ZCS Shuttle Equalizer -/

theorem m50_zero_mul_factor {r a b : F} (hr : r = 0) : (r * a) * b = 0 := by
  rw [hr, zero_mul, zero_mul]

private theorem m50_lt_add_of_pos (a : F) {b : F} (hb : (0 : F) < b) : a < a + b := by
  have h := OrderedField.add_lt_add_left hb a
  rw [add_zero] at h
  exact h

/-- Universal 2x2 skew-symmetric Cramer elimination lemma (`Init`-only, zero division):
    From `a * x + b * y = r1` and `c * y = b * x + r2`, eliminates to
    `(a * c + sq b) * x = c * r1 - b * r2` and `(a * c + sq b) * y = b * r1 + a * r2`. -/
theorem m50_cramer_skew {a b c x y r1 r2 : F}
    (h1 : a * x + b * y = r1) (h2 : c * y = b * x + r2) :
    (a * c + sq b) * x = c * r1 - b * r2 ∧
    (a * c + sq b) * y = b * r1 + a * r2 := by
  unfold sq
  have h_cby : c * (b * y) = (b * b) * x + b * r2 := by
    calc c * (b * y)
      _ = b * (c * y) := by rw [← mul_assoc c b y, mul_comm c b, mul_assoc b c y]
      _ = b * (b * x + r2) := by rw [h2]
      _ = (b * b) * x + b * r2 := by rw [mul_add, mul_assoc b b x]
  have hx : (a * c + b * b) * x = c * r1 - b * r2 := by
    have h_cr1 : c * r1 = ((a * c + b * b) * x) + b * r2 := by
      calc c * r1
        _ = c * (a * x + b * y) := by rw [← h1]
        _ = (a * c) * x + ((b * b) * x + b * r2) := by
            rw [mul_add, ← mul_assoc c a x, mul_comm c a, h_cby]
        _ = ((a * c + b * b) * x) + b * r2 := by
            rw [← add_assoc, ← add_mul]
    rw [h_cr1, add_sub_cancel]
  have hy : (a * c + b * b) * y = b * r1 + a * r2 := by
    calc (a * c + b * b) * y
      _ = a * (c * y) + b * (b * y) := by
          rw [add_mul, mul_assoc a c y, mul_assoc b b y]
      _ = (a * (b * x) + a * r2) + b * (b * y) := by rw [h2, mul_add]
      _ = (b * (a * x) + b * (b * y)) + a * r2 := by
          rw [← mul_assoc a b x, mul_comm a b, mul_assoc b a x,
              add_assoc (b * (a * x)) (a * r2) (b * (b * y)),
              add_comm (a * r2) (b * (b * y)), ← add_assoc]
      _ = b * r1 + a * r2 := by rw [← mul_add b (a * x) (b * y), h1]
  exact ⟨hx, hy⟩

/-- Phase 1 of the ground-referenced Single-Inductor Synchronous Half-Bridge Buck-Boost Shuttle
    with parasitic switch/winding ESR `R_sw`: Cell 1 (`C1`) discharges from `v1_0` to `v1_1`
    into shared inductor `L_sh` (`i_0 = 0 → i_pk`) over implicit-midpoint step `dt1`. -/
structure m50_ZCSBuckBoostPhase1 (C1 L_sh R_sw : F) where
  dt1  : F
  v1_0 : F
  v1_1 : F
  i_pk : F
  h_c1 : C1 * (v1_1 - v1_0) = -(dt1 * (i_pk / 2))
  h_l1 : L_sh * i_pk = dt1 * ((v1_1 + v1_0) / 2 - R_sw * (i_pk / 2))

/-- Phase 2 of the ground-referenced Single-Inductor Synchronous Half-Bridge Buck-Boost Shuttle
    with parasitic switch/winding ESR `R_sw`: shared inductor `L_sh` freewheels from ground into
    Cell 2 (`C2`), decelerating from `i_pk` to `i_end` (`i_end = 0` at ZCS!) while charging Cell 2
    from `v2_0` to `v2_2` over implicit-midpoint step `dt2`. -/
structure m50_ZCSBuckBoostPhase2 (C2 L_sh R_sw : F) where
  dt2   : F
  v2_0  : F
  v2_2  : F
  i_pk  : F
  i_end : F
  h_c2  : C2 * (v2_2 - v2_0) = dt2 * ((i_end + i_pk) / 2)
  h_l2  : L_sh * (i_end - i_pk) = -(dt2 * ((v2_2 + v2_0) / 2 + R_sw * ((i_end + i_pk) / 2)))

/-- Complete 2-phase Single-Inductor Synchronous Half-Bridge Zero-Current-Switched (`ZCS`)
    Dual-Cell Shuttle Equalizer cycle (`i_0 = 0 → i_pk → i_end = 0`). -/
structure m50_ZCSShuttleStep (C1 C2 L_sh R_sw : F) where
  phase1      : m50_ZCSBuckBoostPhase1 C1 L_sh R_sw
  phase2      : m50_ZCSBuckBoostPhase2 C2 L_sh R_sw
  h_commutate : phase2.i_pk = phase1.i_pk
  h_zcs       : phase2.i_end = 0

/-- Implicit-midpoint MNA determinant for Phase 1: `(2 C1)(2 L_sh + R_sw dt1) + dt1²`. -/
def m50_phase1Denom (C1 L_sh R_sw dt1 : F) : F :=
  (2 * C1) * (2 * L_sh + R_sw * dt1) + sq dt1

/-- Closed-form Phase-1 post-extraction Cell-1 voltage `v1_1`. -/
def m50_phase1NextV (C1 L_sh R_sw dt1 v1_0 : F) : F :=
  (((2 * C1) * (2 * L_sh + R_sw * dt1) - sq dt1) * v1_0) / m50_phase1Denom C1 L_sh R_sw dt1

/-- Closed-form Phase-1 peak inductor current `i_pk`. -/
def m50_phase1PeakI (C1 L_sh R_sw dt1 v1_0 : F) : F :=
  ((4 * C1) * (dt1 * v1_0)) / m50_phase1Denom C1 L_sh R_sw dt1

/-- Implicit-midpoint MNA determinant for Phase 2: `(2 C2)(2 L_sh + R_sw dt2) + dt2²`. -/
def m50_phase2Denom (C2 L_sh R_sw dt2 : F) : F :=
  (2 * C2) * (2 * L_sh + R_sw * dt2) + sq dt2

/-- Closed-form Phase-2 post-landing Cell-2 voltage `v2_2`. -/
def m50_phase2NextV (C2 L_sh R_sw dt2 v2_0 i_pk : F) : F :=
  ((((2 * C2) * (2 * L_sh + R_sw * dt2) - sq dt2) * v2_0) + dt2 * ((4 * L_sh) * i_pk)) /
    m50_phase2Denom C2 L_sh R_sw dt2

/-- Closed-form Phase-2 terminal inductor current `i_end` (`= 0` at exact ZCS commutation). -/
def m50_phase2EndI (C2 L_sh R_sw dt2 v2_0 i_pk : F) : F :=
  ((((2 * C2) * (2 * L_sh - R_sw * dt2) - sq dt2) * i_pk) - (4 * C2) * (dt2 * v2_0)) /
    m50_phase2Denom C2 L_sh R_sw dt2

theorem m50_phaseDenom_pos {C L_sh R_sw dt : F}
    (hC : (0 : F) < C) (hL : (0 : F) < L_sh) (hR : (0 : F) ≤ R_sw) (hdt : (0 : F) ≤ dt) :
    (0 : F) < m50_phase1Denom C L_sh R_sw dt := by
  unfold m50_phase1Denom
  have h2C : (0 : F) < 2 * C := OrderedField.mul_pos two_pos hC
  have h2L : (0 : F) < 2 * L_sh := OrderedField.mul_pos two_pos hL
  have hRdt : (0 : F) ≤ R_sw * dt := mul_nonneg hR hdt
  have h_left : (0 : F) < (2 * C) * (2 * L_sh + R_sw * dt) :=
    OrderedField.mul_pos h2C (add_pos_of_pos_of_nonneg h2L hRdt)
  exact add_pos_of_pos_of_nonneg h_left (sq_nonneg dt)

theorem m50_phase1_first_law {C1 L_sh R_sw : F} (p1 : m50_ZCSBuckBoostPhase1 C1 L_sh R_sw) :
    (m50_cellEnergy C1 p1.v1_1 + m50_inductorEnergy L_sh p1.i_pk) -
      m50_cellEnergy C1 p1.v1_0 + p1.dt1 * (R_sw * sq (p1.i_pk / 2)) = 0 := by
  unfold m50_cellEnergy m50_inductorEnergy
  have hl := midpoint_quadratic_diff L_sh p1.i_pk 0
  rw [m50_sq_zero, mul_zero, m50_zero_div, sub_zero, sub_zero, add_zero] at hl
  have h_rearr :
      ((C1 * sq p1.v1_1) / 2 + (L_sh * sq p1.i_pk) / 2) - (C1 * sq p1.v1_0) / 2 =
        ((C1 * sq p1.v1_1) / 2 - (C1 * sq p1.v1_0) / 2) + (L_sh * sq p1.i_pk) / 2 := by
    rw [sub_eq_add_neg, add_comm ((C1 * sq p1.v1_1) / 2) ((L_sh * sq p1.i_pk) / 2),
        add_assoc, ← sub_eq_add_neg, add_comm ((L_sh * sq p1.i_pk) / 2)]
  rw [h_rearr, midpoint_quadratic_diff C1 p1.v1_1 p1.v1_0, hl, p1.h_c1, p1.h_l1]
  unfold sq
  calc ((-(p1.dt1 * (p1.i_pk / 2))) * ((p1.v1_1 + p1.v1_0) / 2) +
         (p1.dt1 * ((p1.v1_1 + p1.v1_0) / 2 - R_sw * (p1.i_pk / 2))) * (p1.i_pk / 2)) +
        p1.dt1 * (R_sw * ((p1.i_pk / 2) * (p1.i_pk / 2)))
    _ = (-( (p1.dt1 * (p1.i_pk / 2)) * ((p1.v1_1 + p1.v1_0) / 2)) +
          ((p1.dt1 * (p1.i_pk / 2)) * ((p1.v1_1 + p1.v1_0) / 2) -
           p1.dt1 * (R_sw * ((p1.i_pk / 2) * (p1.i_pk / 2))))) +
        p1.dt1 * (R_sw * ((p1.i_pk / 2) * (p1.i_pk / 2))) := by
        rw [neg_mul, mul_sub p1.dt1, sub_mul,
            mul_assoc p1.dt1 ((p1.v1_1 + p1.v1_0) / 2) (p1.i_pk / 2),
            mul_comm ((p1.v1_1 + p1.v1_0) / 2) (p1.i_pk / 2),
            ← mul_assoc p1.dt1 (p1.i_pk / 2),
            mul_assoc p1.dt1 (R_sw * (p1.i_pk / 2)) (p1.i_pk / 2),
            mul_assoc R_sw (p1.i_pk / 2) (p1.i_pk / 2)]
    _ = 0 := by
        rw [sub_eq_add_neg ((p1.dt1 * (p1.i_pk / 2)) * ((p1.v1_1 + p1.v1_0) / 2)),
            ← add_assoc (-( (p1.dt1 * (p1.i_pk / 2)) * ((p1.v1_1 + p1.v1_0) / 2))),
            neg_add_cancel, zero_add, neg_add_cancel]

theorem m50_phase2_first_law {C2 L_sh R_sw : F} (p2 : m50_ZCSBuckBoostPhase2 C2 L_sh R_sw) :
    (m50_cellEnergy C2 p2.v2_2 + m50_inductorEnergy L_sh p2.i_end) -
      (m50_cellEnergy C2 p2.v2_0 + m50_inductorEnergy L_sh p2.i_pk) +
      p2.dt2 * (R_sw * sq ((p2.i_end + p2.i_pk) / 2)) = 0 := by
  unfold m50_cellEnergy m50_inductorEnergy
  rw [← sub_add_sub_comm,
      midpoint_quadratic_diff C2 p2.v2_2 p2.v2_0,
      midpoint_quadratic_diff L_sh p2.i_end p2.i_pk,
      p2.h_c2, p2.h_l2]
  unfold sq
  let im := (p2.i_end + p2.i_pk) / 2
  let vm := (p2.v2_2 + p2.v2_0) / 2
  show ((p2.dt2 * im) * vm + (-(p2.dt2 * (vm + R_sw * im))) * im) +
         p2.dt2 * (R_sw * (im * im)) = 0
  calc ((p2.dt2 * im) * vm + (-(p2.dt2 * (vm + R_sw * im))) * im) +
         p2.dt2 * (R_sw * (im * im))
    _ = ((p2.dt2 * im) * vm + (-((p2.dt2 * im) * vm) + -(p2.dt2 * (R_sw * (im * im))))) +
         p2.dt2 * (R_sw * (im * im)) := by
        rw [neg_mul, mul_add p2.dt2 vm (R_sw * im), add_mul,
            mul_assoc p2.dt2 vm im, mul_comm vm im, ← mul_assoc p2.dt2 im vm,
            mul_assoc p2.dt2 (R_sw * im) im, mul_assoc R_sw im im, neg_add]
    _ = 0 := by
        rw [← add_assoc ((p2.dt2 * im) * vm), add_neg_cancel, zero_add, neg_add_cancel]

/-- Full-cycle energy conservation of any ZCS buck-boost shuttle cycle (`p2.i_pk = p1.i_pk`,
    `p2.i_end = 0`) for general `R_sw`:
    `(E_pack_2 - E_pack_0) + (R_sw * (dt1 + dt2)) * (i_pk / 2)² = 0`. -/
theorem m50_zcs_cycle_first_law {C1 C2 L_sh R_sw : F}
    (p1 : m50_ZCSBuckBoostPhase1 C1 L_sh R_sw)
    (p2 : m50_ZCSBuckBoostPhase2 C2 L_sh R_sw)
    (h_link : p2.i_pk = p1.i_pk) (h_zcs : p2.i_end = 0) :
    (m50_packEnergy C1 C2 p1.v1_1 p2.v2_2 - m50_packEnergy C1 C2 p1.v1_0 p2.v2_0) +
      (R_sw * (p1.dt1 + p2.dt2)) * sq (p1.i_pk / 2) = 0 := by
  have hf1 := m50_phase1_first_law p1
  have hf2 := m50_phase2_first_law p2
  rw [h_link, h_zcs, zero_add] at hf2
  have h_ind0 : m50_inductorEnergy L_sh 0 = 0 := by
    unfold m50_inductorEnergy
    rw [m50_sq_zero, mul_zero, m50_zero_div]
  rw [h_ind0, add_zero] at hf2
  unfold m50_packEnergy
  have h_sum :
      (((m50_cellEnergy C1 p1.v1_1 + m50_inductorEnergy L_sh p1.i_pk) -
          m50_cellEnergy C1 p1.v1_0) + p1.dt1 * (R_sw * sq (p1.i_pk / 2))) +
      ((m50_cellEnergy C2 p2.v2_2 -
          (m50_cellEnergy C2 p2.v2_0 + m50_inductorEnergy L_sh p1.i_pk)) +
        p2.dt2 * (R_sw * sq (p1.i_pk / 2))) = 0 := by
    rw [hf1, hf2, add_zero]
  have h_cancel_L :
      ((m50_cellEnergy C1 p1.v1_1 + m50_inductorEnergy L_sh p1.i_pk) -
        m50_cellEnergy C1 p1.v1_0) +
      (m50_cellEnergy C2 p2.v2_2 -
        (m50_cellEnergy C2 p2.v2_0 + m50_inductorEnergy L_sh p1.i_pk)) =
      (m50_cellEnergy C1 p1.v1_1 + m50_cellEnergy C2 p2.v2_2) -
        (m50_cellEnergy C1 p1.v1_0 + m50_cellEnergy C2 p2.v2_0) := by
    let e1_1 := m50_cellEnergy C1 p1.v1_1
    let e1_0 := m50_cellEnergy C1 p1.v1_0
    let e2_2 := m50_cellEnergy C2 p2.v2_2
    let e2_0 := m50_cellEnergy C2 p2.v2_0
    let eL := m50_inductorEnergy L_sh p1.i_pk
    show ((e1_1 + eL) - e1_0) + (e2_2 - (e2_0 + eL)) = (e1_1 + e2_2) - (e1_0 + e2_0)
    have h_num : (e1_1 + eL) + e2_2 = eL + (e1_1 + e2_2) := by
      rw [add_comm e1_1 eL, add_assoc]
    have h_den : e1_0 + (e2_0 + eL) = eL + (e1_0 + e2_0) := by
      rw [← add_assoc e1_0 e2_0 eL, add_comm (e1_0 + e2_0) eL]
    rw [sub_add_sub_comm, h_num, h_den, m50_add_sub_add_left_cancel]
  have h_q :
      p1.dt1 * (R_sw * sq (p1.i_pk / 2)) + p2.dt2 * (R_sw * sq (p1.i_pk / 2)) =
        (R_sw * (p1.dt1 + p2.dt2)) * sq (p1.i_pk / 2) := by
    rw [← add_mul, mul_comm R_sw (p1.dt1 + p2.dt2), mul_assoc (p1.dt1 + p2.dt2) R_sw]
  rw [add_add_add_comm, h_cancel_L, h_q] at h_sum
  exact h_sum

theorem m50_zcsShuttleStep_first_law {C1 C2 L_sh R_sw : F}
    (s : m50_ZCSShuttleStep C1 C2 L_sh R_sw) :
    (m50_packEnergy C1 C2 s.phase1.v1_1 s.phase2.v2_2 -
      m50_packEnergy C1 C2 s.phase1.v1_0 s.phase2.v2_0) +
      (R_sw * (s.phase1.dt1 + s.phase2.dt2)) * sq (s.phase1.i_pk / 2) = 0 :=
  m50_zcs_cycle_first_law s.phase1 s.phase2 s.h_commutate s.h_zcs

/-- **Flagship Theorem 5 (`invented_buck_boost_zcs_shuttle_exact_mna_and_conservation`)**:
    Unique MNA Solvability, Closed-Form Rational Evolution, & Exact Cycle Energy Balance of the
    3-Terminal Ground-Referenced Single-Inductor Buck-Boost ZCS Shuttle:
    1. Phase-1 and Phase-2 implicit-midpoint MNA denominators are strictly positive for all
       `C1, C2, L_sh > 0`, `R_sw ≥ 0`, `dt1, dt2 ≥ 0`.
    2. Every Phase-1 state `(v1_1, i_pk)` and Phase-2 state `(v2_2, i_end)` is uniquely determined
       by the rational closed forms `m50_phase1NextV`, `m50_phase1PeakI`, `m50_phase2NextV`,
       `m50_phase2EndI`.
    3. Across any ZCS cycle (`p2.i_pk = p1.i_pk`, `p2.i_end = 0`), zero magnetic energy remains
       trapped in `L_sh`, total cycle dissipation is `R_sw * (dt1 + dt2) * (i_pk / 2)²`, and in the
       lossless limit `R_sw = 0`, dual-cell pack energy is **100% conserved**:
       `m50_packEnergy C1 C2 p1.v1_1 p2.v2_2 = m50_packEnergy C1 C2 p1.v1_0 p2.v2_0`! -/
theorem invented_buck_boost_zcs_shuttle_exact_mna_and_conservation
    {C1 C2 L_sh R_sw : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) (hL : (0 : F) < L_sh) (hR : (0 : F) ≤ R_sw)
    (p1 : m50_ZCSBuckBoostPhase1 C1 L_sh R_sw)
    (p2 : m50_ZCSBuckBoostPhase2 C2 L_sh R_sw)
    (hdt1 : (0 : F) ≤ p1.dt1) (hdt2 : (0 : F) ≤ p2.dt2) :
    (0 : F) < m50_phase1Denom C1 L_sh R_sw p1.dt1 ∧
    (0 : F) < m50_phase2Denom C2 L_sh R_sw p2.dt2 ∧
    p1.v1_1 = m50_phase1NextV C1 L_sh R_sw p1.dt1 p1.v1_0 ∧
    p1.i_pk = m50_phase1PeakI C1 L_sh R_sw p1.dt1 p1.v1_0 ∧
    p2.v2_2 = m50_phase2NextV C2 L_sh R_sw p2.dt2 p2.v2_0 p2.i_pk ∧
    p2.i_end = m50_phase2EndI C2 L_sh R_sw p2.dt2 p2.v2_0 p2.i_pk ∧
    (p2.i_pk = p1.i_pk → p2.i_end = 0 →
      (m50_packEnergy C1 C2 p1.v1_1 p2.v2_2 - m50_packEnergy C1 C2 p1.v1_0 p2.v2_0) +
        (R_sw * (p1.dt1 + p2.dt2)) * sq (p1.i_pk / 2) = 0 ∧
      (R_sw = 0 → m50_packEnergy C1 C2 p1.v1_1 p2.v2_2 = m50_packEnergy C1 C2 p1.v1_0 p2.v2_0)) := by
  have hD1_pos : (0 : F) < m50_phase1Denom C1 L_sh R_sw p1.dt1 :=
    m50_phaseDenom_pos hC1 hL hR hdt1
  have hD2_pos : (0 : F) < m50_phase2Denom C2 L_sh R_sw p2.dt2 :=
    m50_phaseDenom_pos hC2 hL hR hdt2
  have hD1_nz : m50_phase1Denom C1 L_sh R_sw p1.dt1 ≠ 0 := ne_of_gt hD1_pos
  have hD2_nz : m50_phase2Denom C2 L_sh R_sw p2.dt2 ≠ 0 := ne_of_gt hD2_pos
  have h1_c : (2 * C1) * p1.v1_1 + p1.dt1 * p1.i_pk = (2 * C1) * p1.v1_0 := by
    have hm : 2 * (C1 * (p1.v1_1 - p1.v1_0)) = 2 * (-(p1.dt1 * (p1.i_pk / 2))) := by
      rw [p1.h_c1]
    have hlhs : 2 * (C1 * (p1.v1_1 - p1.v1_0)) = (2 * C1) * p1.v1_1 - (2 * C1) * p1.v1_0 := by
      rw [← mul_assoc 2 C1, mul_sub]
    have hrhs : 2 * (-(p1.dt1 * (p1.i_pk / 2))) = -(p1.dt1 * p1.i_pk) := by
      rw [mul_neg, ← mul_assoc 2 p1.dt1, mul_comm 2 p1.dt1, mul_assoc p1.dt1 2,
          mul_div_cancel_left _ two_ne_zero]
    rw [hlhs, hrhs] at hm
    calc (2 * C1) * p1.v1_1 + p1.dt1 * p1.i_pk
      _ = ((2 * C1) * p1.v1_1 - (2 * C1) * p1.v1_0) + ((2 * C1) * p1.v1_0 + p1.dt1 * p1.i_pk) := by
          rw [← add_assoc, sub_add_cancel]
      _ = (-(p1.dt1 * p1.i_pk) + p1.dt1 * p1.i_pk) + (2 * C1) * p1.v1_0 := by
          rw [hm, add_comm ((2 * C1) * p1.v1_0) (p1.dt1 * p1.i_pk), ← add_assoc]
      _ = (2 * C1) * p1.v1_0 := by rw [neg_add_cancel, zero_add]
  have h1_l : (2 * L_sh + R_sw * p1.dt1) * p1.i_pk = p1.dt1 * p1.v1_1 + p1.dt1 * p1.v1_0 := by
    have hm : 2 * (L_sh * p1.i_pk) =
        2 * (p1.dt1 * ((p1.v1_1 + p1.v1_0) / 2 - R_sw * (p1.i_pk / 2))) := by
      rw [p1.h_l1]
    have hrhs :
        2 * (p1.dt1 * ((p1.v1_1 + p1.v1_0) / 2 - R_sw * (p1.i_pk / 2))) =
          (p1.dt1 * p1.v1_1 + p1.dt1 * p1.v1_0) - (R_sw * p1.dt1) * p1.i_pk := by
      rw [← mul_assoc 2 p1.dt1, mul_comm 2 p1.dt1, mul_assoc p1.dt1 2,
          mul_sub 2, mul_div_cancel_left _ two_ne_zero,
          ← mul_assoc 2 R_sw, mul_comm 2 R_sw, mul_assoc R_sw 2,
          mul_div_cancel_left _ two_ne_zero, mul_sub p1.dt1, mul_add p1.dt1,
          ← mul_assoc p1.dt1 R_sw, mul_comm p1.dt1 R_sw]
    rw [← mul_assoc 2 L_sh, hrhs] at hm
    calc (2 * L_sh + R_sw * p1.dt1) * p1.i_pk
      _ = (2 * L_sh) * p1.i_pk + (R_sw * p1.dt1) * p1.i_pk := add_mul _ _ _
      _ = p1.dt1 * p1.v1_1 + p1.dt1 * p1.v1_0 := by rw [hm, sub_add_cancel]
  have h_cram1 := m50_cramer_skew h1_c h1_l
  have hv1_1 : p1.v1_1 = m50_phase1NextV C1 L_sh R_sw p1.dt1 p1.v1_0 := by
    unfold m50_phase1NextV
    apply (eq_div_iff_mul_eq hD1_nz).mpr
    show m50_phase1Denom C1 L_sh R_sw p1.dt1 * p1.v1_1 =
      (((2 * C1) * (2 * L_sh + R_sw * p1.dt1) - sq p1.dt1) * p1.v1_0)
    unfold m50_phase1Denom
    rw [h_cram1.1]
    unfold sq
    rw [← mul_assoc (2 * L_sh + R_sw * p1.dt1) (2 * C1) p1.v1_0,
        mul_comm (2 * L_sh + R_sw * p1.dt1) (2 * C1),
        ← mul_assoc p1.dt1 p1.dt1 p1.v1_0, ← sub_mul]
  have hi_pk : p1.i_pk = m50_phase1PeakI C1 L_sh R_sw p1.dt1 p1.v1_0 := by
    unfold m50_phase1PeakI
    apply (eq_div_iff_mul_eq hD1_nz).mpr
    unfold m50_phase1Denom
    rw [h_cram1.2]
    calc p1.dt1 * ((2 * C1) * p1.v1_0) + (2 * C1) * (p1.dt1 * p1.v1_0)
      _ = (2 * C1) * (p1.dt1 * p1.v1_0) + (2 * C1) * (p1.dt1 * p1.v1_0) := by
          rw [← mul_assoc p1.dt1 (2 * C1), mul_comm p1.dt1 (2 * C1), mul_assoc (2 * C1) p1.dt1]
      _ = (4 * C1) * (p1.dt1 * p1.v1_0) := by
          rw [← m50_two_mul ((2 * C1) * (p1.dt1 * p1.v1_0)),
              ← mul_assoc 2 (2 * C1), ← mul_assoc 2 2 C1, ← m50_four_eq_two_mul_two]
  have h2_c : (2 * C2) * p2.v2_2 = p2.dt2 * (p2.i_end + p2.i_pk) + (2 * C2) * p2.v2_0 := by
    have hm : 2 * (C2 * (p2.v2_2 - p2.v2_0)) = 2 * (p2.dt2 * ((p2.i_end + p2.i_pk) / 2)) := by
      rw [p2.h_c2]
    rw [← mul_assoc 2 C2, mul_sub, ← mul_assoc 2 p2.dt2, mul_comm 2 p2.dt2,
        mul_assoc p2.dt2 2, mul_div_cancel_left _ two_ne_zero] at hm
    calc (2 * C2) * p2.v2_2
      _ = ((2 * C2) * p2.v2_2 - (2 * C2) * p2.v2_0) + (2 * C2) * p2.v2_0 :=
          (sub_add_cancel _ _).symm
      _ = p2.dt2 * (p2.i_end + p2.i_pk) + (2 * C2) * p2.v2_0 := by rw [hm]
  have h2_l :
      (2 * L_sh + R_sw * p2.dt2) * (p2.i_end + p2.i_pk) + p2.dt2 * p2.v2_2 =
        (4 * L_sh) * p2.i_pk - p2.dt2 * p2.v2_0 := by
    have hm : 2 * (L_sh * (p2.i_end - p2.i_pk)) =
        2 * (-(p2.dt2 * ((p2.v2_2 + p2.v2_0) / 2 + R_sw * ((p2.i_end + p2.i_pk) / 2)))) := by
      rw [p2.h_l2]
    have hlhs : 2 * (L_sh * (p2.i_end - p2.i_pk)) =
        (2 * L_sh) * (p2.i_end + p2.i_pk) - (4 * L_sh) * p2.i_pk := by
      have hi_id : p2.i_end - p2.i_pk = (p2.i_end + p2.i_pk) - 2 * p2.i_pk := by
        rw [m50_two_mul, sub_eq_add_neg (p2.i_end + p2.i_pk), neg_add,
            ← add_assoc (p2.i_end + p2.i_pk), add_assoc p2.i_end p2.i_pk (-p2.i_pk),
            add_neg_cancel, add_zero, ← sub_eq_add_neg]
      rw [← mul_assoc 2 L_sh, hi_id, mul_sub, ← mul_assoc (2 * L_sh) 2 p2.i_pk,
          mul_comm (2 * L_sh) 2, ← mul_assoc 2 2 L_sh, ← m50_four_eq_two_mul_two]
    have hrhs :
        2 * (-(p2.dt2 * ((p2.v2_2 + p2.v2_0) / 2 + R_sw * ((p2.i_end + p2.i_pk) / 2)))) =
          -((p2.dt2 * p2.v2_2 + p2.dt2 * p2.v2_0) + (R_sw * p2.dt2) * (p2.i_end + p2.i_pk)) := by
      rw [mul_neg, ← mul_assoc 2 p2.dt2, mul_comm 2 p2.dt2, mul_assoc p2.dt2 2,
          mul_add 2, mul_div_cancel_left _ two_ne_zero,
          ← mul_assoc 2 R_sw, mul_comm 2 R_sw, mul_assoc R_sw 2,
          mul_div_cancel_left _ two_ne_zero, mul_add p2.dt2, mul_add p2.dt2,
          ← mul_assoc p2.dt2 R_sw, mul_comm p2.dt2 R_sw]
    rw [hlhs, hrhs] at hm
    have h_move :
        (2 * L_sh) * (p2.i_end + p2.i_pk) =
          (-((p2.dt2 * p2.v2_2 + p2.dt2 * p2.v2_0) +
             (R_sw * p2.dt2) * (p2.i_end + p2.i_pk))) + (4 * L_sh) * p2.i_pk := by
      rw [← hm, sub_add_cancel]
    calc (2 * L_sh + R_sw * p2.dt2) * (p2.i_end + p2.i_pk) + p2.dt2 * p2.v2_2
      _ = ((2 * L_sh) * (p2.i_end + p2.i_pk) + (R_sw * p2.dt2) * (p2.i_end + p2.i_pk)) +
            p2.dt2 * p2.v2_2 := by rw [add_mul]
      _ = (4 * L_sh) * p2.i_pk - p2.dt2 * p2.v2_0 := by
          rw [h_move, neg_add, neg_add,
              add_comm ((-(p2.dt2 * p2.v2_2) + -(p2.dt2 * p2.v2_0)) +
                  -((R_sw * p2.dt2) * (p2.i_end + p2.i_pk))) ((4 * L_sh) * p2.i_pk),
              add_assoc ((4 * L_sh) * p2.i_pk),
              add_assoc (-(p2.dt2 * p2.v2_2) + -(p2.dt2 * p2.v2_0)),
              neg_add_cancel, add_zero, add_assoc ((4 * L_sh) * p2.i_pk),
              add_comm (-(p2.dt2 * p2.v2_2)) (-(p2.dt2 * p2.v2_0)),
              add_assoc (-(p2.dt2 * p2.v2_0)), neg_add_cancel, add_zero, ← sub_eq_add_neg]
  have h_cram2 := m50_cramer_skew h2_l h2_c
  have hD2_comm :
      (2 * L_sh + R_sw * p2.dt2) * (2 * C2) + sq p2.dt2 =
        m50_phase2Denom C2 L_sh R_sw p2.dt2 := by
    unfold m50_phase2Denom
    rw [mul_comm (2 * L_sh + R_sw * p2.dt2) (2 * C2)]
  have hv2_2 : p2.v2_2 = m50_phase2NextV C2 L_sh R_sw p2.dt2 p2.v2_0 p2.i_pk := by
    unfold m50_phase2NextV
    apply (eq_div_iff_mul_eq hD2_nz).mpr
    have hy := h_cram2.2
    rw [hD2_comm] at hy
    rw [hy]
    unfold sq
    calc p2.dt2 * ((4 * L_sh) * p2.i_pk - p2.dt2 * p2.v2_0) +
           (2 * L_sh + R_sw * p2.dt2) * ((2 * C2) * p2.v2_0)
      _ = (p2.dt2 * ((4 * L_sh) * p2.i_pk) - (p2.dt2 * p2.dt2) * p2.v2_0) +
           ((2 * C2) * (2 * L_sh + R_sw * p2.dt2)) * p2.v2_0 := by
          rw [mul_sub, mul_assoc p2.dt2 p2.dt2 p2.v2_0,
              ← mul_assoc (2 * L_sh + R_sw * p2.dt2) (2 * C2) p2.v2_0,
              mul_comm (2 * L_sh + R_sw * p2.dt2) (2 * C2)]
      _ = (((2 * C2) * (2 * L_sh + R_sw * p2.dt2) - p2.dt2 * p2.dt2) * p2.v2_0) +
            p2.dt2 * ((4 * L_sh) * p2.i_pk) := by
          rw [add_comm, sub_eq_add_neg (p2.dt2 * ((4 * L_sh) * p2.i_pk)),
              add_comm (p2.dt2 * ((4 * L_sh) * p2.i_pk)), ← add_assoc,
              ← sub_eq_add_neg, ← sub_mul]
  have hi_end : p2.i_end = m50_phase2EndI C2 L_sh R_sw p2.dt2 p2.v2_0 p2.i_pk := by
    unfold m50_phase2EndI
    apply (eq_div_iff_mul_eq hD2_nz).mpr
    have hx := h_cram2.1
    rw [hD2_comm] at hx
    have h_sub_ipk :
        m50_phase2Denom C2 L_sh R_sw p2.dt2 * p2.i_end =
          m50_phase2Denom C2 L_sh R_sw p2.dt2 * (p2.i_end + p2.i_pk) -
            m50_phase2Denom C2 L_sh R_sw p2.dt2 * p2.i_pk := by
      rw [← mul_sub, add_sub_cancel]
    rw [h_sub_ipk, hx]
    unfold m50_phase2Denom
    have h_first :
        (2 * C2) * ((4 * L_sh) * p2.i_pk - p2.dt2 * p2.v2_0) - p2.dt2 * ((2 * C2) * p2.v2_0) =
          ((2 * C2) * (4 * L_sh)) * p2.i_pk - (4 * C2) * (p2.dt2 * p2.v2_0) := by
      have hc_dt : p2.dt2 * ((2 * C2) * p2.v2_0) = (2 * C2) * (p2.dt2 * p2.v2_0) := by
        rw [← mul_assoc p2.dt2 (2 * C2), mul_comm p2.dt2 (2 * C2), mul_assoc (2 * C2) p2.dt2]
      have h_two_2c :
          (2 * C2) * (p2.dt2 * p2.v2_0) + (2 * C2) * (p2.dt2 * p2.v2_0) =
            (4 * C2) * (p2.dt2 * p2.v2_0) := by
        rw [← m50_two_mul ((2 * C2) * (p2.dt2 * p2.v2_0)),
            ← mul_assoc 2 (2 * C2), ← mul_assoc 2 2 C2, ← m50_four_eq_two_mul_two]
      rw [mul_sub, ← mul_assoc (2 * C2) (4 * L_sh), hc_dt,
          sub_eq_add_neg (((2 * C2) * (4 * L_sh)) * p2.i_pk),
          sub_eq_add_neg _ ((2 * C2) * (p2.dt2 * p2.v2_0)),
          add_assoc, ← neg_add, h_two_2c, ← sub_eq_add_neg]
    have h_4L_sub : 4 * L_sh - (2 * L_sh + R_sw * p2.dt2) = 2 * L_sh - R_sw * p2.dt2 := by
      have h4L : (4 : F) * L_sh = 2 * L_sh + 2 * L_sh := by
        rw [m50_four_eq_two_mul_two, mul_assoc 2 2 L_sh, m50_two_mul (2 * L_sh)]
      rw [h4L, m50_add_sub_add_left_cancel]
    rw [h_first]
    calc (((2 * C2) * (4 * L_sh)) * p2.i_pk - (4 * C2) * (p2.dt2 * p2.v2_0)) -
           (((2 * C2) * (2 * L_sh + R_sw * p2.dt2) + sq p2.dt2) * p2.i_pk)
      _ = (((2 * C2) * (4 * L_sh)) * p2.i_pk -
           (((2 * C2) * (2 * L_sh + R_sw * p2.dt2) + sq p2.dt2) * p2.i_pk)) -
            (4 * C2) * (p2.dt2 * p2.v2_0) := by
          rw [sub_eq_add_neg, sub_eq_add_neg (((2 * C2) * (4 * L_sh)) * p2.i_pk),
              add_assoc (((2 * C2) * (4 * L_sh)) * p2.i_pk),
              add_comm (-((4 * C2) * (p2.dt2 * p2.v2_0))),
              ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (((2 * C2) * (2 * L_sh - R_sw * p2.dt2) - sq p2.dt2) * p2.i_pk) -
            (4 * C2) * (p2.dt2 * p2.v2_0) := by
          rw [← sub_mul, sub_eq_add_neg ((2 * C2) * (4 * L_sh)), neg_add,
              ← add_assoc, ← sub_eq_add_neg ((2 * C2) * (4 * L_sh)),
              ← mul_sub (2 * C2), h_4L_sub, ← sub_eq_add_neg]
  refine ⟨hD1_pos, hD2_pos, hv1_1, hi_pk, hv2_2, hi_end, ?_⟩
  intro h_link h_zcs
  have h_cyc := m50_zcs_cycle_first_law p1 p2 h_link h_zcs
  refine ⟨h_cyc, ?_⟩
  intro hR0
  have h_q0 : (R_sw * (p1.dt1 + p2.dt2)) * sq (p1.i_pk / 2) = 0 :=
    m50_zero_mul_factor hR0
  rw [h_q0, add_zero] at h_cyc
  exact sub_eq_zero_iff.mp h_cyc

/-- **Flagship Theorem 6 (`invented_buck_boost_zcs_shuttle_rational_commutation`)**:
    Exact Closed-Form Rational ZCS Commutation & Lossless Equalization Law:
    For any unequal dual-cell battery pack `(C1, C2, L_sh > 0, 0 ≤ v2_0 < v1_0)` and target RMS
    balanced voltage `0 < v_bal` and peak shuttle current `0 < i_pk` satisfying
    `(C1 + C2) · v_bal² = C1 · v1_0² + C2 · v2_0²` and `L_sh · i_pk² = C1 · (v1_0² - v_bal²)`,
    the closed-form rational commutation times
    `dt1 = (2 · L_sh · i_pk) / (v1_0 + v_bal)` and `dt2 = (2 · L_sh · i_pk) / (v_bal + v2_0)`
    satisfy `0 < dt1 < dt2`, `dt1 * (v1_0 + v_bal) = dt2 * (v_bal + v2_0)`, and uniquely drive the
    implicit-midpoint lossless (`R_sw = 0`) buck-boost MNA equations to:
    1. `v1_1 = v_bal` and `i_1 = i_pk` at the end of Phase 1,
    2. `v2_2 = v_bal` and **`i_end = 0` (exact Zero-Current Switching!)** at the end of Phase 2,
    3. `m50_packEnergy C1 C2 v_bal v_bal = m50_packEnergy C1 C2 v1_0 v2_0` (`0` Bregman loss)! -/
theorem invented_buck_boost_zcs_shuttle_rational_commutation
    {C1 C2 L_sh v1_0 v2_0 v_bal i_pk : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) (hL : (0 : F) < L_sh)
    (hv2_nn : (0 : F) ≤ v2_0) (hv_lt : v2_0 < v1_0)
    (hvbal_pos : (0 : F) < v_bal) (hipk_pos : (0 : F) < i_pk)
    (h_rms : (C1 + C2) * sq v_bal = C1 * sq v1_0 + C2 * sq v2_0)
    (h_mag1 : L_sh * sq i_pk = C1 * (sq v1_0 - sq v_bal)) :
    let dt1 := (2 * (L_sh * i_pk)) / (v1_0 + v_bal)
    let dt2 := (2 * (L_sh * i_pk)) / (v_bal + v2_0)
    (0 : F) < dt1 ∧
    dt1 < dt2 ∧
    dt1 * (v1_0 + v_bal) = dt2 * (v_bal + v2_0) ∧
    m50_phase1NextV C1 L_sh 0 dt1 v1_0 = v_bal ∧
    m50_phase1PeakI C1 L_sh 0 dt1 v1_0 = i_pk ∧
    m50_phase2NextV C2 L_sh 0 dt2 v2_0 i_pk = v_bal ∧
    m50_phase2EndI C2 L_sh 0 dt2 v2_0 i_pk = 0 ∧
    m50_packEnergy C1 C2 v_bal v_bal = m50_packEnergy C1 C2 v1_0 v2_0 := by
  let dt1 := (2 * (L_sh * i_pk)) / (v1_0 + v_bal)
  let dt2 := (2 * (L_sh * i_pk)) / (v_bal + v2_0)
  have hv1_pos : (0 : F) < v1_0 := by
    cases (le_iff_lt_or_eq 0 v2_0).mp hv2_nn with
    | inl hpos => exact OrderedField.lt_trans hpos hv_lt
    | inr heq =>
      rw [← heq] at hv_lt
      exact hv_lt
  have h_sum1_pos : (0 : F) < v1_0 + v_bal := add_pos hv1_pos hvbal_pos
  have h_sum2_pos : (0 : F) < v_bal + v2_0 := add_pos_of_pos_of_nonneg hvbal_pos hv2_nn
  have h_sum1_nz : v1_0 + v_bal ≠ 0 := ne_of_gt h_sum1_pos
  have h_sum2_nz : v_bal + v2_0 ≠ 0 := ne_of_gt h_sum2_pos
  have h_num_pos : (0 : F) < 2 * (L_sh * i_pk) :=
    OrderedField.mul_pos two_pos (OrderedField.mul_pos hL hipk_pos)
  have hdt1_pos : (0 : F) < dt1 := div_pos h_num_pos h_sum1_pos
  have hdt2_pos : (0 : F) < dt2 := div_pos h_num_pos h_sum2_pos
  have h_dt_prod : dt1 * (v1_0 + v_bal) = dt2 * (v_bal + v2_0) := by
    show ((2 * (L_sh * i_pk)) / (v1_0 + v_bal)) * (v1_0 + v_bal) =
         ((2 * (L_sh * i_pk)) / (v_bal + v2_0)) * (v_bal + v2_0)
    rw [div_mul_cancel _ h_sum1_nz, div_mul_cancel _ h_sum2_nz]
  have hdt_lt : dt1 < dt2 := by
    apply (m50_div_lt_div_iff h_sum1_pos h_sum2_pos).mpr
    apply mul_lt_mul_of_pos_left _ h_num_pos
    rw [add_comm v1_0 v_bal]
    exact OrderedField.add_lt_add_left hv_lt v_bal
  have h_mag2 : L_sh * sq i_pk = C2 * (sq v_bal - sq v2_0) := by
    rw [h_mag1]
    have h_split : C1 * sq v_bal + C2 * sq v_bal = C1 * sq v1_0 + C2 * sq v2_0 := by
      rw [← add_mul]
      exact h_rms
    calc C1 * (sq v1_0 - sq v_bal)
      _ = (C1 * sq v1_0 + C2 * sq v2_0) - (C2 * sq v2_0 + C1 * sq v_bal) := by
          rw [mul_sub, add_comm (C2 * sq v2_0) (C1 * sq v_bal),
              add_comm (C1 * sq v1_0) (C2 * sq v2_0),
              add_comm (C1 * sq v_bal) (C2 * sq v2_0),
              m50_add_sub_add_left_cancel]
      _ = (C1 * sq v_bal + C2 * sq v_bal) - (C1 * sq v_bal + C2 * sq v2_0) := by
          rw [← h_split, add_comm (C2 * sq v2_0) (C1 * sq v_bal)]
      _ = C2 * (sq v_bal - sq v2_0) := by
          rw [m50_add_sub_add_left_cancel, ← mul_sub]
  have hp1_c : C1 * (v_bal - v1_0) = -(dt1 * (i_pk / 2)) := by
    apply eq_of_mul_right_cancel h_sum1_nz
    have hlhs : (C1 * (v_bal - v1_0)) * (v1_0 + v_bal) = -(C1 * (sq v1_0 - sq v_bal)) := by
      rw [mul_assoc C1 (v_bal - v1_0), add_comm v1_0 v_bal,
          m50_diff_of_squares v_bal v1_0, ← neg_sub (sq v1_0) (sq v_bal), mul_neg]
    have hrhs : (-(dt1 * (i_pk / 2))) * (v1_0 + v_bal) = -(L_sh * sq i_pk) := by
      unfold sq
      calc (-(dt1 * (i_pk / 2))) * (v1_0 + v_bal)
        _ = -((dt1 * (v1_0 + v_bal)) * (i_pk / 2)) := by
            rw [neg_mul, mul_assoc dt1 (i_pk / 2), mul_comm (i_pk / 2) (v1_0 + v_bal),
                ← mul_assoc dt1 (v1_0 + v_bal)]
        _ = -((2 * (L_sh * i_pk)) * (i_pk / 2)) := by
            show -((((2 * (L_sh * i_pk)) / (v1_0 + v_bal)) * (v1_0 + v_bal)) * (i_pk / 2)) = _
            rw [div_mul_cancel _ h_sum1_nz]
        _ = -(L_sh * (i_pk * i_pk)) := by
            rw [mul_comm 2 (L_sh * i_pk), mul_assoc (L_sh * i_pk) 2 (i_pk / 2),
                mul_div_cancel_left _ two_ne_zero, mul_assoc L_sh i_pk i_pk]
    rw [hlhs, hrhs, h_mag1]
  have hp1_l : L_sh * i_pk = dt1 * ((v_bal + v1_0) / 2 - 0 * (i_pk / 2)) := by
    rw [zero_mul, sub_zero, add_comm v_bal v1_0]
    show L_sh * i_pk = ((2 * (L_sh * i_pk)) / (v1_0 + v_bal)) * ((v1_0 + v_bal) / 2)
    rw [m50_div_mul_div h_sum1_nz two_ne_zero]
    apply (eq_div_iff_mul_eq (mul_ne_zero h_sum1_nz two_ne_zero)).mpr
    rw [mul_comm (v1_0 + v_bal) 2, mul_assoc 2 (v1_0 + v_bal) (L_sh * i_pk),
        mul_comm (v1_0 + v_bal) (L_sh * i_pk), ← mul_assoc 2 (L_sh * i_pk)]
  have hp2_c : C2 * (v_bal - v2_0) = dt2 * ((0 + i_pk) / 2) := by
    rw [zero_add]
    apply eq_of_mul_right_cancel h_sum2_nz
    have hlhs : (C2 * (v_bal - v2_0)) * (v_bal + v2_0) = C2 * (sq v_bal - sq v2_0) := by
      rw [mul_assoc C2, m50_diff_of_squares]
    have hrhs : (dt2 * (i_pk / 2)) * (v_bal + v2_0) = L_sh * sq i_pk := by
      unfold sq
      calc (dt2 * (i_pk / 2)) * (v_bal + v2_0)
        _ = (dt2 * (v_bal + v2_0)) * (i_pk / 2) := by
            rw [mul_assoc dt2 (i_pk / 2), mul_comm (i_pk / 2) (v_bal + v2_0),
                ← mul_assoc dt2 (v_bal + v2_0)]
        _ = (2 * (L_sh * i_pk)) * (i_pk / 2) := by
            show (((2 * (L_sh * i_pk)) / (v_bal + v2_0)) * (v_bal + v2_0)) * (i_pk / 2) = _
            rw [div_mul_cancel _ h_sum2_nz]
        _ = L_sh * (i_pk * i_pk) := by
            rw [mul_comm 2 (L_sh * i_pk), mul_assoc (L_sh * i_pk) 2 (i_pk / 2),
                mul_div_cancel_left _ two_ne_zero, mul_assoc L_sh i_pk i_pk]
    rw [hlhs, hrhs, h_mag2]
  have hp2_l : L_sh * (0 - i_pk) = -(dt2 * ((v_bal + v2_0) / 2 + 0 * ((0 + i_pk) / 2))) := by
    rw [zero_mul, add_zero, sub_eq_add_neg 0 i_pk, zero_add, mul_neg]
    have h_pos_eq : L_sh * i_pk = dt2 * ((v_bal + v2_0) / 2) := by
      show L_sh * i_pk = ((2 * (L_sh * i_pk)) / (v_bal + v2_0)) * ((v_bal + v2_0) / 2)
      rw [m50_div_mul_div h_sum2_nz two_ne_zero]
      apply (eq_div_iff_mul_eq (mul_ne_zero h_sum2_nz two_ne_zero)).mpr
      rw [mul_comm (v_bal + v2_0) 2, mul_assoc 2 (v_bal + v2_0) (L_sh * i_pk),
          mul_comm (v_bal + v2_0) (L_sh * i_pk), ← mul_assoc 2 (L_sh * i_pk)]
    rw [h_pos_eq]
  let p1 : m50_ZCSBuckBoostPhase1 C1 L_sh 0 :=
    { dt1 := dt1, v1_0 := v1_0, v1_1 := v_bal, i_pk := i_pk, h_c1 := hp1_c, h_l1 := hp1_l }
  let p2 : m50_ZCSBuckBoostPhase2 C2 L_sh 0 :=
    { dt2 := dt2, v2_0 := v2_0, v2_2 := v_bal, i_pk := i_pk, i_end := 0, h_c2 := hp2_c, h_l2 := hp2_l }
  have h_mna :=
    invented_buck_boost_zcs_shuttle_exact_mna_and_conservation
      hC1 hC2 hL (le_refl 0) p1 p2 (le_of_lt hdt1_pos) (le_of_lt hdt2_pos)
  have h_cons := (h_mna.2.2.2.2.2.2 rfl rfl).2 rfl
  exact ⟨hdt1_pos, hdt_lt, h_dt_prod,
         h_mna.2.2.1.symm, h_mna.2.2.2.1.symm, h_mna.2.2.2.2.1.symm, h_mna.2.2.2.2.2.1.symm,
         h_cons⟩

/-- **Flagship Theorem 7 (`invented_buck_boost_zcs_shuttle_exceeds_resistive_equilibrium_voltage`)**:
    Super-Equilibrium Voltage & DC-Transformer Charge-Multiplication Theorem (**Theorem B**):
    Whenever a lossless ZCS buck-boost shuttle equalizes unequal cells `(C1, C2 > 0, v1_0 ≠ v2_0)`
    to common voltage `v_bal > 0` (`0 ≤ v_eq`) conserving total pack energy
    (`m50_packEnergy C1 C2 v_bal v_bal = m50_packEnergy C1 C2 v1_0 v2_0`), it achieves:
    1. Exact RMS-over-mean squared voltage lift:
       `sq v_bal - sq v_eq = ((C1 · C2) / (C1 + C2)²) · (v1_0 - v2_0)² > 0`,
    2. Strictly higher equalized pack voltage than ANY resistive balancer:
       `sq v_eq < sq v_bal` AND `v_eq < v_bal`,
    3. Strictly greater total stored Coulombic pack charge (`ΔQ_pack = (C1 + C2)(v_bal - v_eq) > 0`,
       i.e. DC-transformer charge multiplication `Δq2 > Δq1` via the ground-return freewheel path!):
       `m50_packCharge C1 C2 v1_0 v2_0 < m50_packCharge C1 C2 v_bal v_bal`,
    4. Exact free-energy preservation gain `E_pack(v_bal) - E_pack(v_eq) = ΔE_Bregman > 0`! -/
theorem invented_buck_boost_zcs_shuttle_exceeds_resistive_equilibrium_voltage
    {C1 C2 v1_0 v2_0 v_bal : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) (hne : v1_0 ≠ v2_0)
    (hvbal_pos : (0 : F) < v_bal)
    (hveq_nn : (0 : F) ≤ m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0)
    (h_pack_cons : m50_packEnergy C1 C2 v_bal v_bal = m50_packEnergy C1 C2 v1_0 v2_0) :
    let v_eq := m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0
    sq v_bal - sq v_eq = ((C1 * C2) / sq (C1 + C2)) * sq (v1_0 - v2_0) ∧
    sq v_eq < sq v_bal ∧
    v_eq < v_bal ∧
    m50_packCharge C1 C2 v_bal v_bal - m50_packCharge C1 C2 v1_0 v2_0 =
      (C1 + C2) * (v_bal - v_eq) ∧
    m50_packCharge C1 C2 v1_0 v2_0 < m50_packCharge C1 C2 v_bal v_bal ∧
    m50_packEnergy C1 C2 v_bal v_bal - m50_packEnergy C1 C2 v_eq v_eq =
      m50_bregmanMixingLoss C1 C2 v1_0 v2_0 := by
  let v_eq := m50_resistiveEquilibriumVoltage C1 C2 v1_0 v2_0
  have hCsum_pos : (0 : F) < C1 + C2 := add_pos hC1 hC2
  have hCsum_nz : C1 + C2 ≠ 0 := ne_of_gt hCsum_pos
  have h_ediff :
      m50_packEnergy C1 C2 v_bal v_bal - m50_packEnergy C1 C2 v_eq v_eq =
        m50_bregmanMixingLoss C1 C2 v1_0 v2_0 := by
    rw [h_pack_cons]
    exact m50_pack_energy_minus_eq_energy v1_0 v2_0 hC1 hC2
  have h_sq_lift :
      sq v_bal - sq v_eq = ((C1 * C2) / sq (C1 + C2)) * sq (v1_0 - v2_0) := by
    have h_2e :
        (C1 + C2) * (sq v_bal - sq v_eq) =
          2 * (m50_packEnergy C1 C2 v_bal v_bal - m50_packEnergy C1 C2 v_eq v_eq) := by
      rw [m50_packEnergy_equal_voltage, m50_packEnergy_equal_voltage,
          m50_div_sub_div_same, ← mul_sub (C1 + C2), mul_div_cancel_left _ two_ne_zero]
    rw [h_ediff] at h_2e
    unfold m50_bregmanMixingLoss at h_2e
    have h_rhs2 :
        2 * (((C1 * C2) / (2 * (C1 + C2))) * sq (v1_0 - v2_0)) =
          ((C1 * C2) / (C1 + C2)) * sq (v1_0 - v2_0) := by
      apply eq_of_mul_right_cancel hCsum_nz
      have h2C_nz : 2 * (C1 + C2) ≠ 0 := mul_ne_zero two_ne_zero hCsum_nz
      calc (2 * (((C1 * C2) / (2 * (C1 + C2))) * sq (v1_0 - v2_0))) * (C1 + C2)
        _ = ((((C1 * C2) / (2 * (C1 + C2))) * (2 * (C1 + C2)))) * sq (v1_0 - v2_0) := by
            rw [← mul_assoc 2 _ (sq (v1_0 - v2_0)),
                mul_comm 2 ((C1 * C2) / (2 * (C1 + C2))),
                mul_assoc _ (sq (v1_0 - v2_0)) (C1 + C2),
                mul_comm (sq (v1_0 - v2_0)) (C1 + C2),
                ← mul_assoc ((C1 * C2) / (2 * (C1 + C2)) * 2) (C1 + C2),
                mul_assoc ((C1 * C2) / (2 * (C1 + C2))) 2 (C1 + C2)]
        _ = (C1 * C2) * sq (v1_0 - v2_0) := by rw [div_mul_cancel _ h2C_nz]
        _ = (((C1 * C2) / (C1 + C2)) * (C1 + C2)) * sq (v1_0 - v2_0) := by
            rw [div_mul_cancel _ hCsum_nz]
        _ = (((C1 * C2) / (C1 + C2)) * sq (v1_0 - v2_0)) * (C1 + C2) := by
            rw [mul_assoc ((C1 * C2) / (C1 + C2)) (C1 + C2),
                mul_comm (C1 + C2) (sq (v1_0 - v2_0)),
                ← mul_assoc ((C1 * C2) / (C1 + C2))]
    rw [h_rhs2] at h_2e
    apply eq_of_mul_right_cancel (mul_ne_zero hCsum_nz hCsum_nz)
    calc (sq v_bal - sq v_eq) * ((C1 + C2) * (C1 + C2))
      _ = ((C1 + C2) * (sq v_bal - sq v_eq)) * (C1 + C2) := by
          rw [← mul_assoc, mul_comm (sq v_bal - sq v_eq) (C1 + C2)]
      _ = (((C1 * C2) / (C1 + C2)) * sq (v1_0 - v2_0)) * (C1 + C2) := by rw [h_2e]
      _ = (C1 * C2) * sq (v1_0 - v2_0) := by
          rw [mul_assoc, mul_comm (sq (v1_0 - v2_0)) (C1 + C2), ← mul_assoc,
              div_mul_cancel _ hCsum_nz]
      _ = (((C1 * C2) / sq (C1 + C2)) * sq (C1 + C2)) * sq (v1_0 - v2_0) := by
          unfold sq
          rw [div_mul_cancel _ (mul_ne_zero hCsum_nz hCsum_nz)]
      _ = (((C1 * C2) / sq (C1 + C2)) * sq (v1_0 - v2_0)) * ((C1 + C2) * (C1 + C2)) := by
          unfold sq
          rw [mul_assoc ((C1 * C2) / ((C1 + C2) * (C1 + C2))),
              mul_comm ((C1 + C2) * (C1 + C2)) ((v1_0 - v2_0) * (v1_0 - v2_0)),
              ← mul_assoc]
  have h_sq_pos : (0 : F) < sq v_bal - sq v_eq := by
    rw [h_sq_lift]
    have hdiff_nz : v1_0 - v2_0 ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
    exact OrderedField.mul_pos
      (div_pos (OrderedField.mul_pos hC1 hC2) (sq_pos_of_ne_zero hCsum_nz))
      (sq_pos_of_ne_zero hdiff_nz)
  have h_sq_lt : sq v_eq < sq v_bal := lt_of_sub_pos h_sq_pos
  have h_v_lt : v_eq < v_bal := m50_lt_of_sq_lt_sq hveq_nn hvbal_pos h_sq_lt
  have h_chg_diff :
      m50_packCharge C1 C2 v_bal v_bal - m50_packCharge C1 C2 v1_0 v2_0 =
        (C1 + C2) * (v_bal - v_eq) := by
    have h_chg0 : m50_packCharge C1 C2 v1_0 v2_0 = (C1 + C2) * v_eq := by
      show C1 * v1_0 + C2 * v2_0 = (C1 + C2) * ((C1 * v1_0 + C2 * v2_0) / (C1 + C2))
      exact (mul_div_cancel_left _ hCsum_nz).symm
    rw [m50_packCharge_equal_voltage, h_chg0, ← mul_sub]
  have h_chg_lt : m50_packCharge C1 C2 v1_0 v2_0 < m50_packCharge C1 C2 v_bal v_bal := by
    apply lt_of_sub_pos
    rw [h_chg_diff]
    exact OrderedField.mul_pos hCsum_pos (sub_pos_of_lt h_v_lt)
  exact ⟨h_sq_lift, h_sq_lt, h_v_lt, h_chg_diff, h_chg_lt, h_ediff⟩

/-! ### Part 5: Parasitic-ESR Closed-Form ZCS Efficiency & Design-Threshold Dominance -/

/-- Exact closed-form rational cell-to-cell energy recovery efficiency of a parasitic-ESR ZCS
    buck-boost cycle (`i_0 = 0 → i_pk → i_end = 0`):
    `η_ZCS = (2 · L_sh - R_sw · dt2) / (2 · L_sh + R_sw · dt1)`. -/
def m50_zcsShuttleEfficiency (L_sh R_sw dt1 dt2 : F) : F :=
  (2 * L_sh - R_sw * dt2) / (2 * L_sh + R_sw * dt1)

/-- Exact critical parasitic switch/winding ESR threshold `R_crit` below which a ZCS buck-boost
    shuttle recovers strictly more usable energy into Cell 2 than ANY resistive balancer
    extracting the same charge at midpoint voltages `(v1_mid, v2_res_mid)`:
    `R_crit = (2 · L_sh · (v1_mid - v2_res_mid)) / (dt1 · v2_res_mid + dt2 · v1_mid)`. -/
def m50_esrDominanceThreshold (L_sh dt1 dt2 v1_mid v2_res_mid : F) : F :=
  (2 * L_sh * (v1_mid - v2_res_mid)) / (dt1 * v2_res_mid + dt2 * v1_mid)

theorem m50_zcs_cell_energy_drops {C1 C2 L_sh R_sw : F}
    (p1 : m50_ZCSBuckBoostPhase1 C1 L_sh R_sw)
    (p2 : m50_ZCSBuckBoostPhase2 C2 L_sh R_sw)
    (h_link : p2.i_pk = p1.i_pk) (h_zcs : p2.i_end = 0) :
    m50_cellEnergy C1 p1.v1_0 - m50_cellEnergy C1 p1.v1_1 =
      (2 * L_sh + R_sw * p1.dt1) * sq (p1.i_pk / 2) ∧
    m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0 =
      (2 * L_sh - R_sw * p2.dt2) * sq (p1.i_pk / 2) := by
  have h_mag_q : m50_inductorEnergy L_sh p1.i_pk = (2 * L_sh) * sq (p1.i_pk / 2) := by
    unfold m50_inductorEnergy
    rw [m50_sq_div two_ne_zero]
    have h4 : sq (2 : F) = 2 * 2 := rfl
    rw [h4]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero]
    apply Eq.symm
    calc ((2 * L_sh) * (sq p1.i_pk / (2 * 2))) * 2
      _ = L_sh * ((sq p1.i_pk / (2 * 2)) * (2 * 2)) := by
          rw [mul_comm 2 L_sh, mul_assoc L_sh 2, mul_comm 2 (sq p1.i_pk / (2 * 2)),
              mul_assoc L_sh ((sq p1.i_pk / (2 * 2)) * 2) 2,
              mul_assoc (sq p1.i_pk / (2 * 2)) 2 2]
      _ = L_sh * sq p1.i_pk := by
          rw [div_mul_cancel _ (mul_ne_zero two_ne_zero two_ne_zero)]
  have hf1 := m50_phase1_first_law p1
  have hf2 := m50_phase2_first_law p2
  rw [h_link, h_zcs, zero_add] at hf2
  have h_ind0 : m50_inductorEnergy L_sh 0 = 0 := by
    unfold m50_inductorEnergy
    rw [m50_sq_zero, mul_zero, m50_zero_div]
  rw [h_ind0, add_zero] at hf2
  have h_e1 :
      m50_cellEnergy C1 p1.v1_0 - m50_cellEnergy C1 p1.v1_1 =
        m50_inductorEnergy L_sh p1.i_pk + p1.dt1 * (R_sw * sq (p1.i_pk / 2)) := by
    have h_re :
        (m50_cellEnergy C1 p1.v1_1 - m50_cellEnergy C1 p1.v1_0) +
          (m50_inductorEnergy L_sh p1.i_pk + p1.dt1 * (R_sw * sq (p1.i_pk / 2))) = 0 := by
      rw [← add_assoc]
      have h_sub_swap :
          (m50_cellEnergy C1 p1.v1_1 - m50_cellEnergy C1 p1.v1_0) +
            m50_inductorEnergy L_sh p1.i_pk =
          (m50_cellEnergy C1 p1.v1_1 + m50_inductorEnergy L_sh p1.i_pk) -
            m50_cellEnergy C1 p1.v1_0 := by
        rw [sub_eq_add_neg, add_assoc, add_comm (-m50_cellEnergy C1 p1.v1_0),
            ← add_assoc, ← sub_eq_add_neg]
      rw [h_sub_swap]
      exact hf1
    have hn := eq_neg_of_add_eq_zero h_re
    rw [← neg_sub (m50_cellEnergy C1 p1.v1_1) (m50_cellEnergy C1 p1.v1_0), ← hn]
  have h_e2 :
      m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0 =
        m50_inductorEnergy L_sh p1.i_pk - p2.dt2 * (R_sw * sq (p1.i_pk / 2)) := by
    have h_re :
        p2.dt2 * (R_sw * sq (p1.i_pk / 2)) +
          ((m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0) -
            m50_inductorEnergy L_sh p1.i_pk) = 0 := by
      rw [add_comm]
      have h_sub2 :
          (m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0) -
            m50_inductorEnergy L_sh p1.i_pk =
          m50_cellEnergy C2 p2.v2_2 -
            (m50_cellEnergy C2 p2.v2_0 + m50_inductorEnergy L_sh p1.i_pk) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← neg_add, ← sub_eq_add_neg]
      rw [h_sub2]
      exact hf2
    have hn := eq_neg_of_add_eq_zero h_re
    calc m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0
      _ = ((m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0) -
            m50_inductorEnergy L_sh p1.i_pk) + m50_inductorEnergy L_sh p1.i_pk :=
          (sub_add_cancel _ _).symm
      _ = m50_inductorEnergy L_sh p1.i_pk - p2.dt2 * (R_sw * sq (p1.i_pk / 2)) := by
          rw [hn, add_comm, ← sub_eq_add_neg]
  rw [h_e1, h_e2, h_mag_q]
  constructor
  · rw [← mul_assoc p1.dt1 R_sw, mul_comm p1.dt1 R_sw, ← add_mul]
  · rw [← mul_assoc p2.dt2 R_sw, mul_comm p2.dt2 R_sw, ← sub_mul]

/-- **Flagship Theorem 8 (`invented_buck_boost_zcs_esr_closed_form_efficiency`)**:
    Closed-Form Parasitic-ESR Energy Recovery & Efficiency Theorem:
    For any parasitic switch/inductor ESR `R_sw > 0`, inductance `L_sh > 0`, and ZCS buck-boost
    cycle (`i_0 = 0 → i_pk ≠ 0 → i_end = 0`) with `dt1, dt2 > 0` and underdamped ZCS delivery
    `R_sw · dt2 < 2 · L_sh`:
    1. Extracted Cell-1 energy is `ΔE1 = (2 L_sh + R_sw dt1) · (i_pk / 2)² > 0`,
    2. Recovered usable Cell-2 energy is `ΔE2 = (2 L_sh - R_sw dt2) · (i_pk / 2)² > 0`,
    3. Total Joule loss is `Q_ZCS = R_sw · (dt1 + dt2) · (i_pk / 2)² = R_sw · (i_pk / 2) · (Δq1 + Δq2) > 0`,
    4. Exact cell-to-cell energy transfer efficiency is the rational closed form
       `ΔE2 / ΔE1 = (2 · L_sh - R_sw · dt2) / (2 · L_sh + R_sw · dt1) ∈ (0, 1)`! -/
theorem invented_buck_boost_zcs_esr_closed_form_efficiency
    {C1 C2 L_sh R_sw : F}
    (hL : (0 : F) < L_sh) (hR : (0 : F) < R_sw)
    (p1 : m50_ZCSBuckBoostPhase1 C1 L_sh R_sw)
    (p2 : m50_ZCSBuckBoostPhase2 C2 L_sh R_sw)
    (hdt1 : (0 : F) < p1.dt1) (hdt2 : (0 : F) < p2.dt2)
    (hipk_nz : p1.i_pk ≠ 0)
    (h_link : p2.i_pk = p1.i_pk) (h_zcs : p2.i_end = 0)
    (h_underdamped : R_sw * p2.dt2 < 2 * L_sh) :
    let dE1 := m50_cellEnergy C1 p1.v1_0 - m50_cellEnergy C1 p1.v1_1
    let dE2 := m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0
    let dq1 := C1 * (p1.v1_0 - p1.v1_1)
    let dq2 := C2 * (p2.v2_2 - p2.v2_0)
    (0 : F) < dE1 ∧
    (0 : F) < dE2 ∧
    dE1 - dE2 = (R_sw * (p1.dt1 + p2.dt2)) * sq (p1.i_pk / 2) ∧
    dE1 - dE2 = (R_sw * (p1.i_pk / 2)) * (dq1 + dq2) ∧
    dE2 / dE1 = m50_zcsShuttleEfficiency L_sh R_sw p1.dt1 p2.dt2 ∧
    (0 : F) < m50_zcsShuttleEfficiency L_sh R_sw p1.dt1 p2.dt2 ∧
    m50_zcsShuttleEfficiency L_sh R_sw p1.dt1 p2.dt2 < 1 := by
  have h_drops := m50_zcs_cell_energy_drops p1 p2 h_link h_zcs
  have him_nz : p1.i_pk / 2 ≠ 0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero hipk_nz (m50_inv_ne_zero two_ne_zero)
  have hsq_pos : (0 : F) < sq (p1.i_pk / 2) := sq_pos_of_ne_zero him_nz
  have hsq_nz : sq (p1.i_pk / 2) ≠ 0 := ne_of_gt hsq_pos
  have h2L_pos : (0 : F) < 2 * L_sh := OrderedField.mul_pos two_pos hL
  have h_den_pos : (0 : F) < 2 * L_sh + R_sw * p1.dt1 :=
    add_pos h2L_pos (OrderedField.mul_pos hR hdt1)
  have h_num_pos : (0 : F) < 2 * L_sh - R_sw * p2.dt2 := sub_pos_of_lt h_underdamped
  have hdE1_pos : (0 : F) < m50_cellEnergy C1 p1.v1_0 - m50_cellEnergy C1 p1.v1_1 := by
    rw [h_drops.1]
    exact OrderedField.mul_pos h_den_pos hsq_pos
  have hdE2_pos : (0 : F) < m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0 := by
    rw [h_drops.2]
    exact OrderedField.mul_pos h_num_pos hsq_pos
  have h_qdiff :
      (m50_cellEnergy C1 p1.v1_0 - m50_cellEnergy C1 p1.v1_1) -
        (m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0) =
      (R_sw * (p1.dt1 + p2.dt2)) * sq (p1.i_pk / 2) := by
    rw [h_drops.1, h_drops.2, ← sub_mul]
    have h_lin : (2 * L_sh + R_sw * p1.dt1) - (2 * L_sh - R_sw * p2.dt2) =
        R_sw * (p1.dt1 + p2.dt2) := by
      rw [sub_eq_add_neg (2 * L_sh) (R_sw * p2.dt2),
          m50_add_sub_add_left_cancel, sub_eq_add_neg, neg_neg, ← mul_add]
    rw [h_lin]
  have h_q_dq :
      (m50_cellEnergy C1 p1.v1_0 - m50_cellEnergy C1 p1.v1_1) -
        (m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0) =
      (R_sw * (p1.i_pk / 2)) * (C1 * (p1.v1_0 - p1.v1_1) + C2 * (p2.v2_2 - p2.v2_0)) := by
    rw [h_qdiff]
    have hdq1 : C1 * (p1.v1_0 - p1.v1_1) = p1.dt1 * (p1.i_pk / 2) := by
      rw [← neg_sub p1.v1_1 p1.v1_0, mul_neg, p1.h_c1, neg_neg]
    have hdq2 : C2 * (p2.v2_2 - p2.v2_0) = p2.dt2 * (p1.i_pk / 2) := by
      have hc2 := p2.h_c2
      rw [h_link, h_zcs, zero_add] at hc2
      exact hc2
    rw [hdq1, hdq2, ← add_mul]
    unfold sq
    rw [mul_assoc R_sw (p1.dt1 + p2.dt2),
        ← mul_assoc (p1.dt1 + p2.dt2) (p1.i_pk / 2) (p1.i_pk / 2),
        mul_comm (p1.dt1 + p2.dt2) (p1.i_pk / 2),
        mul_assoc (p1.i_pk / 2) (p1.dt1 + p2.dt2) (p1.i_pk / 2),
        ← mul_assoc R_sw (p1.i_pk / 2),
        mul_comm (p1.dt1 + p2.dt2) (p1.i_pk / 2)]
  have h_eta :
      (m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0) /
        (m50_cellEnergy C1 p1.v1_0 - m50_cellEnergy C1 p1.v1_1) =
      m50_zcsShuttleEfficiency L_sh R_sw p1.dt1 p2.dt2 := by
    unfold m50_zcsShuttleEfficiency
    rw [h_drops.1, h_drops.2]
    have hd1_nz : (2 * L_sh + R_sw * p1.dt1) * sq (p1.i_pk / 2) ≠ 0 :=
      mul_ne_zero (ne_of_gt h_den_pos) hsq_nz
    apply Eq.symm
    apply (eq_div_iff_mul_eq hd1_nz).mpr
    rw [mul_comm ((2 * L_sh + R_sw * p1.dt1) * sq (p1.i_pk / 2)),
        ← mul_assoc, div_mul_cancel _ (ne_of_gt h_den_pos)]
  have h_eta_pos : (0 : F) < m50_zcsShuttleEfficiency L_sh R_sw p1.dt1 p2.dt2 :=
    div_pos h_num_pos h_den_pos
  have h_eta_lt1 : m50_zcsShuttleEfficiency L_sh R_sw p1.dt1 p2.dt2 < 1 := by
    unfold m50_zcsShuttleEfficiency
    apply (m50_div_lt_iff h_den_pos).mpr
    rw [one_mul]
    apply lt_of_sub_pos
    have h_lin : (2 * L_sh + R_sw * p1.dt1) - (2 * L_sh - R_sw * p2.dt2) =
        R_sw * (p1.dt1 + p2.dt2) := by
      rw [sub_eq_add_neg (2 * L_sh) (R_sw * p2.dt2),
          m50_add_sub_add_left_cancel, sub_eq_add_neg, neg_neg, ← mul_add]
    rw [h_lin]
    exact OrderedField.mul_pos hR (add_pos hdt1 hdt2)
  exact ⟨hdE1_pos, hdE2_pos, h_qdiff, h_q_dq, h_eta, h_eta_pos, h_eta_lt1⟩

/-- **Flagship Theorem 9 (`invented_buck_boost_zcs_esr_efficiency_and_resistive_dominance`)**:
    Exact Parasitic-ESR Design Thresholds for Dominating ANY Resistive Balancer (`↔`):
    1. **Per-Pulse Equal-Charge Dominance (`↔`)**: Comparing a ZCS buck-boost cycle (`R_sw ≥ 0`,
       `L_sh > 0`, `dt1, dt2 > 0`, `i_pk > 0`, `i_end = 0`) extracting charge
       `Δq1 = dt1 · (i_pk / 2)` from Cell 1 at midpoint voltage `v1_mid = (v1_1 + v1_0) / 2 > 0`
       against ANY resistive balancer transferring the same charge `Δq1` into Cell 2 at midpoint
       voltage `0 < v2_res_mid < v1_mid` (`ΔE2_res = Δq1 · v2_res_mid`), the ZCS buck-boost shuttle
       recovers **strictly more usable Cell-2 energy** (`ΔE2_res < ΔE2_ZCS`) **if and only if**:
       `R_sw < m50_esrDominanceThreshold L_sh dt1 dt2 v1_mid v2_res_mid`
       `= (2 · L_sh · (v1_mid - v2_res_mid)) / (dt1 · v2_res_mid + dt2 · v1_mid)`!
    2. **Full-Equalization Bregman-Dominance (`↔`)**: Whenever a ZCS buck-boost cycle equalizes
       `v1_1 = v2_2 = v_f` (`C1, C2 > 0`, `v1_0 ≠ v2_0`, `dt1 + dt2 > 0`, `i_pk ≠ 0`, `i_end = 0`),
       final equalized pack energy strictly beats resistive balancing
       (`E_pack(v_eq) < E_pack(v_f)`, equivalently `Q_ZCS < ΔE_Bregman`) **if and only if**:
       `R_sw < ΔE_Bregman / ((dt1 + dt2) · (i_pk / 2)²)`! -/
theorem invented_buck_boost_zcs_esr_efficiency_and_resistive_dominance
    {C1 C2 L_sh R_sw v2_res_mid : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) (hL : (0 : F) < L_sh)
    (p1 : m50_ZCSBuckBoostPhase1 C1 L_sh R_sw)
    (p2 : m50_ZCSBuckBoostPhase2 C2 L_sh R_sw)
    (hdt1 : (0 : F) < p1.dt1) (hdt2 : (0 : F) < p2.dt2)
    (hipk_pos : (0 : F) < p1.i_pk)
    (h_link : p2.i_pk = p1.i_pk) (h_zcs : p2.i_end = 0)
    (hv2m_pos : (0 : F) < v2_res_mid)
    (hvm_lt : v2_res_mid < (p1.v1_1 + p1.v1_0) / 2) :
    let v1_mid := (p1.v1_1 + p1.v1_0) / 2
    let dq1 := p1.dt1 * (p1.i_pk / 2)
    let dE2_res := dq1 * v2_res_mid
    let dE2_zcs := m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0
    (0 : F) < m50_esrDominanceThreshold L_sh p1.dt1 p2.dt2 v1_mid v2_res_mid ∧
    ((dE2_res < dE2_zcs) ↔ R_sw < m50_esrDominanceThreshold L_sh p1.dt1 p2.dt2 v1_mid v2_res_mid) ∧
    (p1.v1_0 ≠ p2.v2_0 → p1.v1_1 = p2.v2_2 →
      (m50_packEnergy C1 C2 (m50_resistiveEquilibriumVoltage C1 C2 p1.v1_0 p2.v2_0)
          (m50_resistiveEquilibriumVoltage C1 C2 p1.v1_0 p2.v2_0) <
        m50_packEnergy C1 C2 p1.v1_1 p2.v2_2 ↔
       R_sw < m50_bregmanMixingLoss C1 C2 p1.v1_0 p2.v2_0 /
         ((p1.dt1 + p2.dt2) * sq (p1.i_pk / 2)))) := by
  let v1_mid := (p1.v1_1 + p1.v1_0) / 2
  have hv1m_pos : (0 : F) < v1_mid := OrderedField.lt_trans hv2m_pos hvm_lt
  have him_pos : (0 : F) < p1.i_pk / 2 := div_pos hipk_pos two_pos
  have hsq_pos : (0 : F) < sq (p1.i_pk / 2) := sq_pos_of_ne_zero (ne_of_gt him_pos)
  have h_drops := m50_zcs_cell_energy_drops p1 p2 h_link h_zcs
  have hdE1_vm :
      (p1.dt1 * (p1.i_pk / 2)) * v1_mid = (2 * L_sh + R_sw * p1.dt1) * sq (p1.i_pk / 2) := by
    have h_mid :
        m50_cellEnergy C1 p1.v1_0 - m50_cellEnergy C1 p1.v1_1 =
          (p1.dt1 * (p1.i_pk / 2)) * v1_mid := by
      unfold m50_cellEnergy
      have hm := midpoint_quadratic_diff C1 p1.v1_1 p1.v1_0
      rw [p1.h_c1, neg_mul] at hm
      rw [← neg_sub ((C1 * sq p1.v1_1) / 2) ((C1 * sq p1.v1_0) / 2), hm, neg_neg]
    rw [← h_mid]
    exact h_drops.1
  have h_den_thresh_pos : (0 : F) < p1.dt1 * v2_res_mid + p2.dt2 * v1_mid :=
    add_pos (OrderedField.mul_pos hdt1 hv2m_pos) (OrderedField.mul_pos hdt2 hv1m_pos)
  have h_part1 :
      ((p1.dt1 * (p1.i_pk / 2)) * v2_res_mid <
        m50_cellEnergy C2 p2.v2_2 - m50_cellEnergy C2 p2.v2_0) ↔
      R_sw < m50_esrDominanceThreshold L_sh p1.dt1 p2.dt2 v1_mid v2_res_mid := by
    rw [h_drops.2]
    unfold m50_esrDominanceThreshold
    have h_lhs_v1 :
        ((p1.dt1 * (p1.i_pk / 2)) * v2_res_mid) * v1_mid =
          ((2 * L_sh + R_sw * p1.dt1) * v2_res_mid) * sq (p1.i_pk / 2) := by
      calc ((p1.dt1 * (p1.i_pk / 2)) * v2_res_mid) * v1_mid
        _ = ((p1.dt1 * (p1.i_pk / 2)) * v1_mid) * v2_res_mid := by
            rw [mul_assoc, mul_comm v2_res_mid v1_mid, ← mul_assoc]
        _ = ((2 * L_sh + R_sw * p1.dt1) * v2_res_mid) * sq (p1.i_pk / 2) := by
            rw [hdE1_vm, mul_assoc, mul_comm (sq (p1.i_pk / 2)) v2_res_mid, ← mul_assoc]
    have h_rhs_v1 :
        ((2 * L_sh - R_sw * p2.dt2) * sq (p1.i_pk / 2)) * v1_mid =
          ((2 * L_sh - R_sw * p2.dt2) * v1_mid) * sq (p1.i_pk / 2) := by
      rw [mul_assoc, mul_comm (sq (p1.i_pk / 2)) v1_mid, ← mul_assoc]
    have h_poly_diff :
        ((2 * L_sh - R_sw * p2.dt2) * v1_mid) -
          ((2 * L_sh + R_sw * p1.dt1) * v2_res_mid) =
        (2 * L_sh * (v1_mid - v2_res_mid)) -
          R_sw * (p1.dt1 * v2_res_mid + p2.dt2 * v1_mid) := by
      rw [sub_mul, add_mul, mul_sub (2 * L_sh), mul_add R_sw,
          mul_assoc R_sw p1.dt1 v2_res_mid, mul_assoc R_sw p2.dt2 v1_mid]
      let a := (2 * L_sh) * v1_mid
      let b := R_sw * (p2.dt2 * v1_mid)
      let c := (2 * L_sh) * v2_res_mid
      let d := R_sw * (p1.dt1 * v2_res_mid)
      show (a - b) - (c + d) = (a - c) - (d + b)
      rw [sub_eq_add_neg (a - b) (c + d), neg_add,
          sub_eq_add_neg a b, add_assoc a (-b) (-c + -d),
          ← add_assoc (-b) (-c) (-d), add_comm (-b) (-c),
          add_assoc (-c) (-b) (-d), add_comm (-b) (-d),
          ← add_assoc a (-c) (-d + -b), ← neg_add d b,
          ← sub_eq_add_neg a c, ← sub_eq_add_neg (a - c) (d + b)]
    constructor
    · intro hlt
      have hm : ((p1.dt1 * (p1.i_pk / 2)) * v2_res_mid) * v1_mid <
                ((2 * L_sh - R_sw * p2.dt2) * sq (p1.i_pk / 2)) * v1_mid :=
        mul_lt_mul_of_pos_right hlt hv1m_pos
      rw [h_lhs_v1, h_rhs_v1] at hm
      have h_lin := m50_lt_of_mul_pos_right hsq_pos hm
      have h_pos := sub_pos_of_lt h_lin
      rw [h_poly_diff] at h_pos
      exact (m50_lt_div_iff h_den_thresh_pos).mpr (lt_of_sub_pos h_pos)
    · intro hR_div
      have hR_lt := (m50_lt_div_iff h_den_thresh_pos).mp hR_div
      have h_pos := sub_pos_of_lt hR_lt
      rw [← h_poly_diff] at h_pos
      have h_lin := lt_of_sub_pos h_pos
      have hm := mul_lt_mul_of_pos_right h_lin hsq_pos
      rw [← h_lhs_v1, ← h_rhs_v1] at hm
      exact m50_lt_of_mul_pos_right hv1m_pos hm
  have h_rcrit_pos : (0 : F) < m50_esrDominanceThreshold L_sh p1.dt1 p2.dt2 v1_mid v2_res_mid := by
    unfold m50_esrDominanceThreshold
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos two_pos hL) (sub_pos_of_lt hvm_lt))
      h_den_thresh_pos
  refine ⟨h_rcrit_pos, h_part1, ?_⟩
  intro _ _
  have h_cyc := m50_zcs_cycle_first_law p1 p2 h_link h_zcs
  have h_breg_minus_q :
      m50_packEnergy C1 C2 p1.v1_1 p2.v2_2 -
        m50_packEnergy C1 C2 (m50_resistiveEquilibriumVoltage C1 C2 p1.v1_0 p2.v2_0)
          (m50_resistiveEquilibriumVoltage C1 C2 p1.v1_0 p2.v2_0) =
      m50_bregmanMixingLoss C1 C2 p1.v1_0 p2.v2_0 -
        R_sw * ((p1.dt1 + p2.dt2) * sq (p1.i_pk / 2)) := by
    have h_e0_e2 :
        m50_packEnergy C1 C2 p1.v1_0 p2.v2_0 - m50_packEnergy C1 C2 p1.v1_1 p2.v2_2 =
          R_sw * ((p1.dt1 + p2.dt2) * sq (p1.i_pk / 2)) := by
      have h_cyc_comm :
          (R_sw * (p1.dt1 + p2.dt2)) * sq (p1.i_pk / 2) +
            (m50_packEnergy C1 C2 p1.v1_1 p2.v2_2 - m50_packEnergy C1 C2 p1.v1_0 p2.v2_0) = 0 := by
        rw [add_comm]
        exact h_cyc
      have hn := eq_neg_of_add_eq_zero h_cyc_comm
      rw [← neg_sub (m50_packEnergy C1 C2 p1.v1_1 p2.v2_2) (m50_packEnergy C1 C2 p1.v1_0 p2.v2_0),
          hn, neg_neg, mul_assoc R_sw (p1.dt1 + p2.dt2)]
    rw [← m50_pack_energy_minus_eq_energy p1.v1_0 p2.v2_0 hC1 hC2, ← h_e0_e2]
    let e2 := m50_packEnergy C1 C2 p1.v1_1 p2.v2_2
    let e0 := m50_packEnergy C1 C2 p1.v1_0 p2.v2_0
    let eeq := m50_packEnergy C1 C2 (m50_resistiveEquilibriumVoltage C1 C2 p1.v1_0 p2.v2_0)
                 (m50_resistiveEquilibriumVoltage C1 C2 p1.v1_0 p2.v2_0)
    show e2 - eeq = (e0 - eeq) - (e0 - e2)
    rw [sub_eq_add_neg (e0 - eeq) (e0 - e2), neg_sub e0 e2,
        add_comm (e0 - eeq) (e2 - e0), sub_add_sub_cancel e2 e0 eeq]
  have h_denom_q_pos : (0 : F) < (p1.dt1 + p2.dt2) * sq (p1.i_pk / 2) :=
    OrderedField.mul_pos (add_pos hdt1 hdt2) hsq_pos
  constructor
  · intro h_ebeat
    have h_pos := sub_pos_of_lt h_ebeat
    rw [h_breg_minus_q] at h_pos
    exact (m50_lt_div_iff h_denom_q_pos).mpr (lt_of_sub_pos h_pos)
  · intro h_rdiv
    have h_rlt := (m50_lt_div_iff h_denom_q_pos).mp h_rdiv
    have h_pos := sub_pos_of_lt h_rlt
    rw [← h_breg_minus_q] at h_pos
    exact lt_of_sub_pos h_pos

/-! ### Part 6: `K`-Pulse Micro-Packet ZCS Trajectory, Clausius Entropy, & Integer EV/Laptop Witnesses -/

/-- **Flagship Theorem 10 (`invented_zcs_multipulse_micro_packet_trajectory_and_clausius_entropy`)**:
    High-Frequency `K`-Pulse SMD-Inductor ZCS Micro-Packet Equalizer, Second-Law Clausius Entropy
    Dominance, & Constructive Integer EV / Laptop Witnesses over ANY `OrderedField F`:
    1. Across ANY `K`-pulse ZCS micro-packet train (`k = 0, …, K - 1`, where every pulse starts at
       `i_L = 0` and lands at ZCS `i_end = 0`), cumulative pack energy balance holds identically:
       `(E_pack(K) - E_pack(0)) + ∑_{k < K} R_sw · (dt1_k + dt2_k) · (i_pk_k / 2)² = 0`,
       and in the lossless limit `R_sw = 0`, `E_pack(K) = E_pack(0)` for ALL `K : Nat`!
    2. Coupled to an isothermal ambient BMS heat sink at `T_amb > 0`, cumulative universe entropy
       production `ΔS_ZCS = Q_ZCS_total / T_amb ≥ 0` satisfies strict Clausius Second-Law entropy
       reduction `ΔS_ZCS < ΔS_resistive = ΔE_Bregman / T_amb` iff `Q_ZCS_total < ΔE_Bregman`!
    3. **Constructive Integer Witnesses over EVERY `OrderedField F`** (`0` square roots!):
       - **Lossless ZCS Super-Equilibrium Witness**: `(C1=1, C2=1, L_sh=6, v1_0=7, v2_0=1, dt1=2, dt2=4)`
         achieves `i_pk = 2`, exact ZCS `i_end = 0`, `v1_1 = v2_2 = 5 > 4 = v_eq`, `100%` pack
         energy conservation, and `+2` Coulombs of multiplied pack charge (`10 > 8`)!
       - **Parasitic-ESR ZCS Dominance Witness**: `(C1=1, C2=1, L_sh=8, R_sw=1, v1_0=10, v2_0=1, dt1=2, dt2=4)`
         achieves `i_pk = 2`, exact ZCS `i_end = 0`, `v1_1 = 8`, `v2_2 = 5`, recovering **`3×` more
         usable energy into Cell 2** (`ΔE2_ZCS = 12 > 4 = ΔE2_res`) than a resistive balancer! -/
theorem invented_zcs_multipulse_micro_packet_trajectory_and_clausius_entropy
    {C1 C2 L_sh R_sw T_amb : F}
    (hR : (0 : F) ≤ R_sw) (hTamb : (0 : F) < T_amb) :
    (∀ (K : Nat) (v1 v2 : Nat → F)
       (p1 : Nat → m50_ZCSBuckBoostPhase1 C1 L_sh R_sw)
       (p2 : Nat → m50_ZCSBuckBoostPhase2 C2 L_sh R_sw),
      (∀ k : Nat, (p1 k).v1_0 = v1 k ∧ (p1 k).v1_1 = v1 (k + 1) ∧
                  (p2 k).v2_0 = v2 k ∧ (p2 k).v2_2 = v2 (k + 1) ∧
                  (p2 k).i_pk = (p1 k).i_pk ∧ (p2 k).i_end = 0 ∧
                  (0 : F) ≤ (p1 k).dt1 + (p2 k).dt2) →
      let Q_step := fun k => (R_sw * ((p1 k).dt1 + (p2 k).dt2)) * sq ((p1 k).i_pk / 2)
      (m50_packEnergy C1 C2 (v1 K) (v2 K) - m50_packEnergy C1 C2 (v1 0) (v2 0)) +
        cumTrajectorySum Q_step K = 0 ∧
      (R_sw = 0 → m50_packEnergy C1 C2 (v1 K) (v2 K) = m50_packEnergy C1 C2 (v1 0) (v2 0)) ∧
      (0 : F) ≤ cumTrajectorySum Q_step K / T_amb ∧
      (cumTrajectorySum Q_step K / T_amb <
        m50_bregmanMixingLoss C1 C2 (v1 0) (v2 0) / T_amb ↔
       cumTrajectorySum Q_step K < m50_bregmanMixingLoss C1 C2 (v1 0) (v2 0))) ∧
    (let n5 : F := 4 + 1
     let n6 : F := 4 + 2
     let n7 : F := 4 + 3
     m50_phase1NextV 1 n6 0 2 n7 = n5 ∧
     m50_phase1PeakI 1 n6 0 2 n7 = 2 ∧
     m50_phase2NextV 1 n6 0 4 1 2 = n5 ∧
     m50_phase2EndI 1 n6 0 4 1 2 = 0 ∧
     m50_resistiveEquilibriumVoltage 1 1 n7 1 < n5 ∧
     m50_packCharge 1 1 n7 1 < m50_packCharge 1 1 n5 n5) ∧
    (let n5 : F := 4 + 1
     let n8 : F := 4 + 4
     let n10 : F := (4 + 4) + 2
     m50_phase1NextV 1 n8 1 2 n10 = n8 ∧
     m50_phase1PeakI 1 n8 1 2 n10 = 2 ∧
     m50_phase2NextV 1 n8 1 4 1 2 = n5 ∧
     m50_phase2EndI 1 n8 1 4 1 2 = 0 ∧
     (2 * (1 : F)) * 2 < m50_cellEnergy 1 n5 - m50_cellEnergy 1 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K v1 v2 p1 p2 h_chain
    let Q_step := fun k => (R_sw * ((p1 k).dt1 + (p2 k).dt2)) * sq ((p1 k).i_pk / 2)
    have h_traj :
        (m50_packEnergy C1 C2 (v1 K) (v2 K) - m50_packEnergy C1 C2 (v1 0) (v2 0)) +
          cumTrajectorySum Q_step K = cumTrajectorySum (fun _ => (0 : F)) K :=
      simulator_trajectory_conservation K
        (fun k => m50_packEnergy C1 C2 (v1 k) (v2 k))
        Q_step
        (fun _ => (0 : F))
        (fun k => by
          have hk := h_chain k
          have hstep := m50_zcs_cycle_first_law (p1 k) (p2 k) hk.2.2.2.2.1 hk.2.2.2.2.2.1
          rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1] at hstep
          exact hstep)
    rw [m50_zero_sum K] at h_traj
    have hQ_nn : (0 : F) ≤ cumTrajectorySum Q_step K :=
      m50_cumTrajectorySum_nonneg K Q_step (fun k =>
        mul_nonneg (mul_nonneg hR (h_chain k).2.2.2.2.2.2) (sq_nonneg _))
    have hS_nn : (0 : F) ≤ cumTrajectorySum Q_step K / T_amb :=
      m50_div_nonneg hQ_nn hTamb
    have h_zero_R :
        R_sw = 0 → m50_packEnergy C1 C2 (v1 K) (v2 K) = m50_packEnergy C1 C2 (v1 0) (v2 0) := by
      intro hR0
      have h_q0 : ∀ n : Nat, cumTrajectorySum Q_step n = 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ k ih =>
          show cumTrajectorySum Q_step k +
                 (R_sw * ((p1 k).dt1 + (p2 k).dt2)) * sq ((p1 k).i_pk / 2) = 0
          have hk0 : (R_sw * ((p1 k).dt1 + (p2 k).dt2)) * sq ((p1 k).i_pk / 2) = 0 :=
            m50_zero_mul_factor hR0
          rw [ih, hk0, add_zero]
      rw [h_q0 K, add_zero] at h_traj
      exact sub_eq_zero_iff.mp h_traj
    have h_clausius_iff :
        cumTrajectorySum Q_step K / T_amb <
          m50_bregmanMixingLoss C1 C2 (v1 0) (v2 0) / T_amb ↔
        cumTrajectorySum Q_step K < m50_bregmanMixingLoss C1 C2 (v1 0) (v2 0) := by
      constructor
      · intro hdiv
        exact m50_lt_of_mul_pos_right hTamb ((m50_div_lt_div_iff hTamb hTamb).mp hdiv)
      · intro hlt
        exact (m50_div_lt_div_iff hTamb hTamb).mpr (mul_lt_mul_of_pos_right hlt hTamb)
    exact ⟨h_traj, h_zero_R, hS_nn, h_clausius_iff⟩
  · let n5 : F := 4 + 1
    let n6 : F := 4 + 2
    let n7 : F := 4 + 3
    have h_one_pos : (0 : F) < 1 := OrderedField.zero_lt_one
    have h_n6_pos : (0 : F) < n6 := add_pos four_pos two_pos
    have h_2div2 : (2 : F) / 2 = 1 := m50_div_self two_ne_zero
    have h_5_sub_7 : n5 - n7 = -(2 : F) := by
      have h3 : (3 : F) = 1 + 2 := add_assoc 1 1 1
      calc (4 + 1 : F) - (4 + 3)
        _ = ((4 + 1) + 0) - ((4 + 1) + 2) := by rw [add_zero (4 + 1), h3, ← add_assoc 4 1 2]
        _ = 0 - 2 := m50_add_sub_add_left_cancel (4 + 1) 0 2
        _ = -2 := by rw [sub_eq_add_neg, zero_add]
    have h_5_add_7 : (n5 + n7) / 2 = n6 := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      rw [m50_two_mul]
      show (4 + 2) + (4 + 2) = (4 + 1) + (4 + 3)
      have h3 : (3 : F) = 1 + 2 := add_assoc 1 1 1
      have h2 : (2 : F) = 1 + 1 := rfl
      calc (4 + 2 : F) + (4 + 2)
        _ = (4 + 4) + (2 + 2) := add_add_add_comm 4 2 4 2
        _ = (4 + 4) + (1 + 3) := by rw [h3, ← add_assoc 1 1 2, ← h2]
        _ = (4 + 1) + (4 + 3) := add_add_add_comm 4 4 1 3
    let hw1_p1 : m50_ZCSBuckBoostPhase1 (1 : F) n6 0 :=
      { dt1 := 2, v1_0 := n7, v1_1 := n5, i_pk := 2
        h_c1 := by rw [one_mul, h_5_sub_7, h_2div2, mul_one]
        h_l1 := by rw [zero_mul, sub_zero, h_5_add_7, mul_comm n6 2] }
    have h_5_sub_1 : n5 - 1 = 4 := add_sub_cancel 4 1
    have h_5_add_1 : (n5 + 1) / 2 = 3 := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      rw [m50_two_mul]
      have h33 : ((1 + 1 : F) + 1) + ((1 + 1) + 1) = ((1 + 1) + (1 + 1)) + (1 + 1) :=
        add_add_add_comm (1 + 1) 1 (1 + 1) 1
      show ((1 + 1) + 1) + ((1 + 1) + 1) = (4 + 1) + 1
      rw [h33]
      exact (add_assoc 4 1 1).symm
    have h_6_mul_2_eq_4_mul_3 : n6 * (2 : F) = 4 * 3 := by
      show (4 + 2) * 2 = 4 * (2 + 1)
      rw [add_mul, mul_add, mul_one, ← m50_four_eq_two_mul_two, m50_mul_two 4, add_assoc]
    let hw1_p2 : m50_ZCSBuckBoostPhase2 (1 : F) n6 0 :=
      { dt2 := 4, v2_0 := 1, v2_2 := n5, i_pk := 2, i_end := 0
        h_c2 := by rw [one_mul, h_5_sub_1, zero_add, h_2div2, mul_one]
        h_l2 := by
          rw [zero_mul, add_zero, h_5_add_1, sub_eq_add_neg 0 2, zero_add, mul_neg,
              h_6_mul_2_eq_4_mul_3] }
    have h_mna1 :=
      invented_buck_boost_zcs_shuttle_exact_mna_and_conservation
        h_one_pos h_one_pos h_n6_pos (le_refl 0) hw1_p1 hw1_p2
        (le_of_lt two_pos) (le_of_lt four_pos)
    have h_veq_4 : m50_resistiveEquilibriumVoltage 1 1 n7 1 = 4 := by
      unfold m50_resistiveEquilibriumVoltage
      rw [one_mul, one_mul]
      show ((4 + 3) + 1) / 2 = 4
      apply Eq.symm
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      rw [m50_two_mul, add_assoc 4 3 1]
      have h31 : (3 : F) + 1 = 4 := add_assoc (1 + 1) 1 1
      rw [h31]
    have h_4_lt_5 : (4 : F) < n5 := m50_lt_add_of_pos (4 : F) h_one_pos
    have h_veq_lt : m50_resistiveEquilibriumVoltage 1 1 n7 1 < n5 := by
      rw [h_veq_4]
      exact h_4_lt_5
    have h_chg_lt : m50_packCharge 1 1 n7 1 < m50_packCharge 1 1 n5 n5 := by
      have h_cons1 := (h_mna1.2.2.2.2.2.2 rfl rfl).2 rfl
      have h14 : (1 : F) < 4 := by
        have h12 : (1 : F) < 2 := m50_lt_add_of_pos (1 : F) h_one_pos
        have h24 : (2 : F) < 4 := m50_lt_add_of_pos (2 : F) two_pos
        exact OrderedField.lt_trans h12 h24
      have h47 : (4 : F) < n7 := m50_lt_add_of_pos (4 : F) three_pos
      have h_n7_ne_1 : n7 ≠ 1 := ne_of_gt (OrderedField.lt_trans h14 h47)
      have h_veq_nn : (0 : F) ≤ m50_resistiveEquilibriumVoltage 1 1 n7 1 := by
        rw [h_veq_4]
        exact le_of_lt four_pos
      exact (invented_buck_boost_zcs_shuttle_exceeds_resistive_equilibrium_voltage
        h_one_pos h_one_pos h_n7_ne_1 (OrderedField.lt_trans four_pos h_4_lt_5) h_veq_nn h_cons1).2.2.2.2.1
    exact ⟨h_mna1.2.2.1.symm, h_mna1.2.2.2.1.symm, h_mna1.2.2.2.2.1.symm,
           h_mna1.2.2.2.2.2.1.symm, h_veq_lt, h_chg_lt⟩
  · let n5 : F := 4 + 1
    let n8 : F := 4 + 4
    let n10 : F := n8 + 2
    have h_one_pos : (0 : F) < 1 := OrderedField.zero_lt_one
    have h_n8_pos : (0 : F) < n8 := add_pos four_pos four_pos
    have h_2div2 : (2 : F) / 2 = 1 := m50_div_self two_ne_zero
    have h_8_sub_10 : n8 - n10 = -(2 : F) := by
      calc n8 - (n8 + 2)
        _ = (n8 + 0) - (n8 + 2) := by rw [add_zero]
        _ = 0 - 2 := m50_add_sub_add_left_cancel n8 0 2
        _ = -2 := by rw [sub_eq_add_neg, zero_add]
    have h_8_add_10 : (n8 + n10) / 2 - 1 = n8 := by
      have h_div : (n8 + n10) / 2 = n8 + 1 := by
        apply Eq.symm
        apply (eq_div_iff_mul_eq two_ne_zero).mpr
        rw [m50_two_mul]
        show (n8 + 1) + (n8 + 1) = n8 + (n8 + 2)
        rw [add_add_add_comm n8 1 n8 1]
        exact add_assoc n8 n8 2
      rw [h_div, add_sub_cancel]
    let hw2_p1 : m50_ZCSBuckBoostPhase1 (1 : F) n8 1 :=
      { dt1 := 2, v1_0 := n10, v1_1 := n8, i_pk := 2
        h_c1 := by rw [one_mul, h_8_sub_10, h_2div2, mul_one]
        h_l1 := by rw [h_2div2, mul_one, h_8_add_10, mul_comm n8 2] }
    have h_5_sub_1 : n5 - 1 = 4 := add_sub_cancel 4 1
    have h_5_add_1 : (n5 + 1) / 2 = 3 := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      rw [m50_two_mul]
      have h33 : ((1 + 1 : F) + 1) + ((1 + 1) + 1) = ((1 + 1) + (1 + 1)) + (1 + 1) :=
        add_add_add_comm (1 + 1) 1 (1 + 1) 1
      show ((1 + 1) + 1) + ((1 + 1) + 1) = (4 + 1) + 1
      rw [h33]
      exact (add_assoc 4 1 1).symm
    have h_8_mul_2_eq_4_mul_4 : n8 * (2 : F) = 4 * (3 + 1) := by
      have h31 : (3 : F) + 1 = 4 := add_assoc (1 + 1) 1 1
      rw [h31]
      show (4 + 4) * 2 = 4 * 4
      rw [m50_mul_two (4 + 4)]
      calc (4 + 4 : F) + (4 + 4)
        _ = 4 * 2 + 4 * 2 := by rw [m50_mul_two 4]
        _ = 4 * (2 + 2) := (mul_add 4 2 2).symm
        _ = 4 * 4 := rfl
    let hw2_p2 : m50_ZCSBuckBoostPhase2 (1 : F) n8 1 :=
      { dt2 := 4, v2_0 := 1, v2_2 := n5, i_pk := 2, i_end := 0
        h_c2 := by rw [one_mul, h_5_sub_1, zero_add, h_2div2, mul_one]
        h_l2 := by
          rw [zero_add, h_2div2, mul_one, h_5_add_1, sub_eq_add_neg 0 2, zero_add, mul_neg,
              h_8_mul_2_eq_4_mul_4] }
    have h_mna2 :=
      invented_buck_boost_zcs_shuttle_exact_mna_and_conservation
        h_one_pos h_one_pos h_n8_pos (le_of_lt h_one_pos) hw2_p1 hw2_p2
        (le_of_lt two_pos) (le_of_lt four_pos)
    have h_e2_gain : m50_cellEnergy 1 n5 - m50_cellEnergy 1 1 = 4 * 3 := by
      have h_drops2 := m50_zcs_cell_energy_drops hw2_p1 hw2_p2 rfl rfl
      have h_sq1 : sq ((2 : F) / 2) = 1 := by
        rw [h_2div2]
        unfold sq
        exact mul_one 1
      have h_sub_2L : (2 * n8 - (1 : F) * 4) * 1 = 4 * 3 := by
        rw [mul_one, one_mul, m50_two_mul n8]
        show ((4 + 4) + (4 + 4)) - 4 = 4 * (2 + 1)
        rw [← add_assoc (4 + 4) 4 4, add_sub_cancel, mul_add 4 2 1, mul_one, m50_mul_two 4]
      have hd2 := h_drops2.2
      change m50_cellEnergy 1 n5 - m50_cellEnergy 1 1 = (2 * n8 - (1 : F) * 4) * sq ((2 : F) / 2) at hd2
      rw [hd2, h_sq1, h_sub_2L]
    have h_res_lt_zcs : (2 * (1 : F)) * 2 < m50_cellEnergy 1 n5 - m50_cellEnergy 1 1 := by
      rw [h_e2_gain, mul_one, ← m50_four_eq_two_mul_two]
      have h13 : (1 : F) < 3 := by
        have h12 : (1 : F) < 2 := m50_lt_add_of_pos (1 : F) h_one_pos
        have h23 : (2 : F) < 3 := m50_lt_add_of_pos (2 : F) h_one_pos
        exact OrderedField.lt_trans h12 h23
      have hm := mul_lt_mul_of_pos_left h13 four_pos
      rw [mul_one] at hm
      exact hm
    exact ⟨h_mna2.2.2.1.symm, h_mna2.2.2.2.1.symm, h_mna2.2.2.2.2.1.symm,
           h_mna2.2.2.2.2.2.1.symm, h_res_lt_zcs⟩

end InductorAssistedBregmanZeroLossBatteryBalancerModule
