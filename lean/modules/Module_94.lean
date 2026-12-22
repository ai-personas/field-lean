/-! ## Module 94: Shattering "Zero-Conductivity Plastic Insulators & Slow Sub-Hertz Motion Cannot Generate High-Voltage Power" via Maxwell Displacement-Current Triboelectric Nanogenerators (`TENG`) & Synchronous `V-Q` Charge-Pump Cycles (`TriboelectricContactElectrificationDisplacementCurrentGeneratorModule`) -/

section TriboelectricContactElectrificationDisplacementCurrentGeneratorModule

variable {F : Type u} [OrderedField F]

/-! ### Part 1: Constructive Ordered-Field & Fraction Algebra Helpers -/

private theorem m94_one_pos : (0 : F) < 1 := OrderedField.zero_lt_one
private theorem m94_inv_ne_zero {a : F} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h0
  have h1 : (1 : F) = 0 := by rw [← mul_inv_cancel ha, h0, mul_zero]
  exact (ne_of_gt m94_one_pos) h1
private theorem m94_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply eq_of_mul_right_cancel (mul_ne_zero ha hb)
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel (mul_ne_zero ha hb)
    _ = 1 * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

private theorem m94_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
private theorem m94_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv b) c, ← mul_assoc]
private theorem m94_div_add_div_same (a b c : F) : (a / c) + (b / c) = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]
private theorem m94_div_sub_div_same (a b c : F) : (a / c) - (b / c) = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]
private theorem m94_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by rw [div_eq_mul_inv, mul_inv_cancel ha]
private theorem m94_div_mul_div_comm (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, m94_inv_mul hb hd]; exact mul_mul_mul_comm a (inv b) c (inv d)
theorem m94_div_div_eq_mul_div (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (b / c) = (a * c) / b := by
  have hbc : b / c ≠ 0 := by rw [div_eq_mul_inv]; exact mul_ne_zero hb (m94_inv_ne_zero hc)
  apply Eq.symm
  apply (eq_div_iff_mul_eq hbc).mpr
  calc (b / c) * ((a * c) / b)
    _ = (((b / c) * c) * a) / b := by rw [m94_mul_div_assoc, mul_comm a c, ← mul_assoc (b / c) c a]
    _ = a := by rw [div_mul_cancel b hc, mul_comm b a, mul_div_cancel_right a hb]

private theorem m94_div_div_eq_div_mul (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  rw [div_eq_mul_inv (a / b) c, div_eq_mul_inv a b, div_eq_mul_inv a (b * c), m94_inv_mul hb hc, mul_assoc]
private theorem m94_mul_div_mul_left (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (c * a) / (c * b) = a / b := by
  rw [← m94_div_mul_div_comm c c a b hc hb, m94_div_self hc, one_mul]
private theorem m94_mul_div_mul_right (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  rw [mul_comm a c, mul_comm b c]; exact m94_mul_div_mul_left a hb hc
private theorem m94_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]; exact mul_nonneg ha (le_of_lt (inv_pos hb))
private theorem m94_div_lt_div_iff {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  have hbd : (0 : F) < b * d := OrderedField.mul_pos hb hd
  have hLHS : (a / b) * (b * d) = a * d := by rw [← mul_assoc, div_mul_cancel a (ne_of_gt hb)]
  have hRHS : (c / d) * (b * d) = c * b := by rw [mul_comm b d, ← mul_assoc, div_mul_cancel c (ne_of_gt hd)]
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hbd
    rw [hLHS, hRHS] at hm; exact hm
  · intro h
    have hm : (a * d) * inv (b * d) < (c * b) * inv (b * d) := mul_lt_mul_of_pos_right h (inv_pos hbd)
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← hLHS, ← hRHS, mul_div_cancel_right (a / b) (ne_of_gt hbd),
        mul_div_cancel_right (c / d) (ne_of_gt hbd)] at hm
    exact hm

private theorem m94_sq_mul (a b : F) : sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

private theorem m94_sq_div (a : F) {b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b :=
  m94_div_mul_div_comm a b a b hb hb

/-! ### Part 2: 3-Layer Contact-Separation TENG Electrostatics & `V-Q-x` Governing Definitions -/

/-- Parameter bundle for a contact-separation Triboelectric Nanogenerator (`TENG`) consisting of top dielectric layer `(d_1, eps_r1)`,
    variable air gap `x`, bottom dielectric layer `(d_2, eps_r2)`, plate area `A`, vacuum permittivity `eps_0`, bound surface charge
    `sigma_T`, and bulk insulator conductivity `sigma_cond`. -/
structure m94_TengStackParams (F : Type u) [OrderedField F] where
  d_1        : F
  eps_r1     : F
  d_2        : F
  eps_r2     : F
  A          : F
  eps_0      : F
  sigma_T    : F
  sigma_cond : F

/-- Effective dielectric stack thickness `d_0 = d_1 / eps_r1 + d_2 / eps_r2`. -/
def m94_effectiveDielectricThickness (d_1 eps_r1 d_2 eps_r2 : F) : F := (d_1 / eps_r1) + (d_2 / eps_r2)
/-- Bulk conduction current across an insulator gap of conductivity `sigma_cond` and area `A`. -/
def m94_conductionCurrent (sigma_cond A E_gap : F) : F := sigma_cond * (A * E_gap)
/-- Gauss-law electric field inside top dielectric 1 (`eps_0 * eps_r1 * E_1 = - Q / A`). -/
def m94_eFieldLayer1 (A eps_0 eps_r1 Q : F) : F := (-Q) / (A * (eps_0 * eps_r1))
/-- Gauss-law electric field inside the air gap (`eps_0 * E_air = - Q / A + sigma_T`). -/
def m94_eFieldAirGap (A eps_0 sigma_T Q : F) : F := ((-Q) / A + sigma_T) / eps_0
/-- Gauss-law electric field inside bottom dielectric 2 (`eps_0 * eps_r2 * E_2 = - Q / A`). -/
def m94_eFieldLayer2 (A eps_0 eps_r2 Q : F) : F := (-Q) / (A * (eps_0 * eps_r2))
/-- Line-integral electrostatic voltage drop `V = E_1 * d_1 + E_air * x + E_2 * d_2` across the 3-layer stack. -/
def m94_vGaussThreeLayer (d_1 eps_r1 d_2 eps_r2 A eps_0 sigma_T Q x : F) : F :=
  m94_eFieldLayer1 A eps_0 eps_r1 Q * d_1 + m94_eFieldAirGap A eps_0 sigma_T Q * x + m94_eFieldLayer2 A eps_0 eps_r2 Q * d_2

/-- Variable TENG stack capacitance `C_teng(x) = (eps_0 * A) / (d_0 + x)`. -/
def m94_cTeng (d_0 A eps_0 x : F) : F := (eps_0 * A) / (d_0 + x)
/-- TENG open-circuit voltage `V_oc_teng(x) = (sigma_T * x) / eps_0`. -/
def m94_vOcTeng (sigma_T eps_0 x : F) : F := (sigma_T * x) / eps_0
/-- Fundamental `V-Q-x` governing voltage of a contact-separation TENG: `V_teng(Q, x) = - (Q / C_teng(x)) + V_oc_teng(x)`. -/
def m94_vTeng (d_0 A eps_0 sigma_T Q x : F) : F := -(Q / m94_cTeng d_0 A eps_0 x) + m94_vOcTeng sigma_T eps_0 x
/-- Short-circuit transferred free charge `Q_sc(x) = (A * sigma_T * x) / (d_0 + x)`. -/
def m94_qScTeng (d_0 A sigma_T x : F) : F := ((A * sigma_T) * x) / (d_0 + x)

/-- Total electrostatic field energy stored across dielectric 1, air gap `x`, and dielectric 2: `U_field(Q, x) = (sq Q * d_0 + sq (A *
    sigma_T - Q) * x) / (2 * (eps_0 * A))`. -/
def m94_uField (d_0 A eps_0 sigma_T Q x : F) : F := (sq Q * d_0 + sq (A * sigma_T - Q) * x) / ((2 : F) * (eps_0 * A))
/-- Electrostatic plate attraction force at transferred charge `Q`: `F_attract(Q) = sq (A * sigma_T - Q) / (2 * (eps_0 * A))`. -/
def m94_fAttract (A eps_0 sigma_T Q : F) : F := sq (A * sigma_T - Q) / ((2 : F) * (eps_0 * A))

/-! ### Part 3: Electrostatic No-Go & Fundamental `V-Q-x` Governing Equation Proofs -/

/-- Helper: At fixed air gap `x_0`, `V_teng` midpoint electrical work equals the negative increment of `m94_uField`: `uField(Q_1, x_0) -
    uField(Q_0, x_0) = - (vTeng((Q_1 + Q_0)/2, x_0) * (Q_1 - Q_0))`. -/
theorem m94_u_field_electrical_step_diff
    {d_0 A eps_0 sigma_T x_0 : F} (Q_0 Q_1 : F) (hd0x : (0 : F) < d_0 + x_0) (hA : (0 : F) < A) (heps : (0 : F) < eps_0) :
    m94_uField d_0 A eps_0 sigma_T Q_1 x_0 - m94_uField d_0 A eps_0 sigma_T Q_0 x_0 =
      -(m94_vTeng d_0 A eps_0 sigma_T ((Q_1 + Q_0) / 2) x_0 * (Q_1 - Q_0)) := by
  have hepsA_ne : eps_0 * A ≠ 0 := ne_of_gt (OrderedField.mul_pos heps hA); have hd0x_ne : d_0 + x_0 ≠ 0 := ne_of_gt hd0x
  have h_diff_sq : ∀ a b : F, sq a - sq b = (a + b) * (a - b) := by
    intro a b
    unfold sq
    calc a * a - b * b
      _ = (a * a - a * b) + (a * b - b * b) := (sub_add_sub_cancel (a * a) (a * b) (b * b)).symm
      _ = a * (a - b) + b * (a - b) := by rw [← mul_sub a a b, mul_comm a b, ← mul_sub b a b]
      _ = (a + b) * (a - b) := (add_mul a b (a - b)).symm
  have h_sub_air : (A * sigma_T - Q_1) - (A * sigma_T - Q_0) = -(Q_1 - Q_0) := by
    rw [sub_eq_add_neg (A * sigma_T - Q_1) (A * sigma_T - Q_0), neg_sub, add_comm (A * sigma_T - Q_1), sub_add_sub_cancel,
        ← neg_sub Q_1 Q_0]
  have h_add_air : (A * sigma_T - Q_1) + (A * sigma_T - Q_0) = (2 : F) * (A * sigma_T) - (Q_1 + Q_0) := by
    have h2 : A * sigma_T + A * sigma_T = (2 : F) * (A * sigma_T) := by
      show A * sigma_T + A * sigma_T = ((1 : F) + 1) * (A * sigma_T)
      rw [add_mul, one_mul]
    rw [sub_add_sub_comm, h2]
  have h_num : (sq Q_1 * d_0 + sq (A * sigma_T - Q_1) * x_0) - (sq Q_0 * d_0 + sq (A * sigma_T - Q_0) * x_0) =
      (((Q_1 + Q_0) * (d_0 + x_0)) - (2 : F) * ((A * sigma_T) * x_0)) * (Q_1 - Q_0) := by
    calc (sq Q_1 * d_0 + sq (A * sigma_T - Q_1) * x_0) - (sq Q_0 * d_0 + sq (A * sigma_T - Q_0) * x_0)
      _ = (sq Q_1 - sq Q_0) * d_0 +
            (sq (A * sigma_T - Q_1) - sq (A * sigma_T - Q_0)) * x_0 := by
          rw [← sub_add_sub_comm, ← sub_mul, ← sub_mul]
      _ = ((Q_1 + Q_0) * (Q_1 - Q_0)) * d_0 +
            (((2 : F) * (A * sigma_T) - (Q_1 + Q_0)) * (-(Q_1 - Q_0))) * x_0 := by
          rw [h_diff_sq Q_1 Q_0, h_diff_sq (A * sigma_T - Q_1) (A * sigma_T - Q_0), h_add_air, h_sub_air]
      _ = (((Q_1 + Q_0) * d_0) + (((Q_1 + Q_0) - (2 : F) * (A * sigma_T)) * x_0)) *
            (Q_1 - Q_0) := by
          rw [mul_assoc (Q_1 + Q_0) (Q_1 - Q_0) d_0, mul_comm (Q_1 - Q_0) d_0, ← mul_assoc (Q_1 + Q_0) d_0 (Q_1 - Q_0),
              mul_neg ((2 : F) * (A * sigma_T) - (Q_1 + Q_0)) (Q_1 - Q_0), ← neg_mul, neg_sub,
              mul_assoc ((Q_1 + Q_0) - (2 : F) * (A * sigma_T)) (Q_1 - Q_0) x_0, mul_comm (Q_1 - Q_0) x_0,
              ← mul_assoc ((Q_1 + Q_0) - (2 : F) * (A * sigma_T)) x_0 (Q_1 - Q_0), ← add_mul]
      _ = (((Q_1 + Q_0) * (d_0 + x_0)) - (2 : F) * ((A * sigma_T) * x_0)) * (Q_1 - Q_0) := by
          rw [sub_mul (Q_1 + Q_0) ((2 : F) * (A * sigma_T)) x_0, mul_assoc (2 : F) (A * sigma_T) x_0, sub_eq_add_neg ((Q_1 + Q_0) * x_0),
              ← add_assoc ((Q_1 + Q_0) * d_0), ← mul_add (Q_1 + Q_0) d_0 x_0, ← sub_eq_add_neg]
  have h_vteng : -(m94_vTeng d_0 A eps_0 sigma_T ((Q_1 + Q_0) / 2) x_0) =
      (((Q_1 + Q_0) * (d_0 + x_0)) - (2 : F) * ((A * sigma_T) * x_0)) /
        ((2 : F) * (eps_0 * A)) := by
    unfold m94_vTeng m94_cTeng m94_vOcTeng
    have h1 : (((Q_1 + Q_0) / 2) / ((eps_0 * A) / (d_0 + x_0))) = ((Q_1 + Q_0) * (d_0 + x_0)) / ((2 : F) * (eps_0 * A)) := by
      rw [m94_div_div_eq_mul_div ((Q_1 + Q_0) / 2) hepsA_ne hd0x_ne, m94_div_mul_eq_mul_div (Q_1 + Q_0) 2 (d_0 + x_0),
          m94_div_div_eq_div_mul _ two_ne_zero hepsA_ne]
    have h2 : (sigma_T * x_0) / eps_0 = ((2 : F) * ((A * sigma_T) * x_0)) / ((2 : F) * (eps_0 * A)) := by
      rw [m94_mul_div_mul_left _ hepsA_ne two_ne_zero, mul_comm A sigma_T, mul_assoc sigma_T A x_0, mul_comm A x_0,
          ← mul_assoc sigma_T x_0 A, m94_mul_div_mul_right (sigma_T * x_0) (ne_of_gt heps) (ne_of_gt hA)]
    rw [← m94_div_sub_div_same, ← h1, ← h2, neg_add, neg_neg, ← sub_eq_add_neg]
  unfold m94_uField; rw [m94_div_sub_div_same, h_num, ← neg_mul, h_vteng, m94_div_mul_eq_mul_div]

/-- **Flagship Theorem 1 (`invented_m94_uncharged_insulator_or_static_gap_zero_displacement_power_nogo`)**: Between two zero-conductivity
    plastic dielectric insulators (`sigma_cond = 0`), bulk conduction current vanishes identically; if either contact tribo-charge density
    vanishes (`sigma_T = 0`) or the air gap stays fixed (`x_1 = x_0`), open-circuit voltage change vanishes (`ΔV_oc = 0`), and over any
    `K`-step closed periodic charge cycle (`Q K = Q 0`) at fixed gap `x_0` driving a passive load with internal dissipation `dJ k ≥ 0`,
    net extracted load energy is `≤ 0`! -/
theorem invented_m94_uncharged_insulator_or_static_gap_zero_displacement_power_nogo
    {d_0 A eps_0 sigma_T sigma_cond E_gap x_0 x_1 : F} (h_insulator : sigma_cond = 0)
    (hd0x : (0 : F) < d_0 + x_0) (hA : (0 : F) < A) (heps : (0 : F) < eps_0) (K : Nat) (Q dJ dE_load : Nat → F) (h_closed_Q : Q K = Q 0)
    (h_passive_diss : ∀ k : Nat, (0 : F) ≤ dJ k)
    (h_load_step : ∀ k : Nat, dE_load k = m94_vTeng d_0 A eps_0 sigma_T ((Q (k + 1) + Q k) / 2) x_0 * (Q (k + 1) - Q k) - dJ k) :
    m94_conductionCurrent sigma_cond A E_gap = 0 ∧
    ((sigma_T = 0 ∨ x_1 = x_0) → m94_vOcTeng sigma_T eps_0 x_1 - m94_vOcTeng sigma_T eps_0 x_0 = 0) ∧ cumTrajectorySum dE_load K ≤ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold m94_conductionCurrent
    rw [h_insulator, zero_mul]
  · intro h_cond
    unfold m94_vOcTeng
    cases h_cond with
    | inl hs0 => rw [hs0, zero_mul, zero_mul, sub_self]
    | inr hx => rw [hx, sub_self]
  · let U : Nat → F := fun k => m94_uField d_0 A eps_0 sigma_T (Q k) x_0
    have h_step_cons : ∀ k : Nat, (U (k + 1) - U k) + (dE_load k + dJ k) = 0 := by
      intro k
      have hu := m94_u_field_electrical_step_diff (d_0 := d_0) (A := A) (eps_0 := eps_0)
        (sigma_T := sigma_T) (x_0 := x_0) (Q k) (Q (k + 1)) hd0x hA heps
      have hl : dE_load k + dJ k = m94_vTeng d_0 A eps_0 sigma_T ((Q (k + 1) + Q k) / 2) x_0 * (Q (k + 1) - Q k) := by
        rw [h_load_step k, sub_add_cancel]
      show (m94_uField d_0 A eps_0 sigma_T (Q (k + 1)) x_0 - m94_uField d_0 A eps_0 sigma_T (Q k) x_0) + (dE_load k + dJ k) = 0
      rw [hu, hl, neg_add_cancel]
    have h_traj := simulator_trajectory_conservation K U (fun k => dE_load k + dJ k) (fun _ => 0) h_step_cons
    have h_zero_rhs : ∀ n : Nat, cumTrajectorySum (fun _ : Nat => (0 : F)) n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih =>
        show cumTrajectorySum (fun _ : Nat => (0 : F)) m + 0 = 0
        rw [ih, add_zero]
    have h_split : ∀ n : Nat, cumTrajectorySum (fun k => dE_load k + dJ k) n = cumTrajectorySum dE_load n + cumTrajectorySum dJ n := by
      intro n
      induction n with
      | zero => exact (add_zero 0).symm
      | succ m ih =>
        show cumTrajectorySum (fun k => dE_load k + dJ k) m + (dE_load m + dJ m) =
             (cumTrajectorySum dE_load m + dE_load m) + (cumTrajectorySum dJ m + dJ m)
        rw [ih, add_add_add_comm]
    have h_u_closed : U K - U 0 = 0 := by
      show m94_uField d_0 A eps_0 sigma_T (Q K) x_0 - m94_uField d_0 A eps_0 sigma_T (Q 0) x_0 = 0
      rw [h_closed_Q, sub_self]
    rw [h_u_closed, zero_add, h_split K, h_zero_rhs K] at h_traj
    have h_diss_nn : ∀ n : Nat, (0 : F) ≤ cumTrajectorySum dJ n := by
      intro n
      induction n with
      | zero => exact le_refl 0
      | succ m ih => exact add_nonneg ih (h_passive_diss m)
    have h_nn : (0 : F) ≤ -(cumTrajectorySum dE_load K) := by rw [(eq_neg_of_add_eq_zero h_traj).symm]; exact h_diss_nn K
    exact nonpos_of_neg_nonneg h_nn

/-- Helper: Exact Gauss-law reduction from the 3-layer stack potential drop `E_1 * d_1 + E_air * x + E_2 * d_2` to `m94_vTeng d_0 A eps_0
    sigma_T Q x`. -/
theorem m94_gauss_three_layer_potential_eq_v_teng
    {d_1 eps_r1 d_2 eps_r2 A eps_0 sigma_T Q x : F} (hr1 : eps_r1 ≠ 0) (hr2 : eps_r2 ≠ 0) (hA : A ≠ 0) (heps : eps_0 ≠ 0)
    (hd0x : m94_effectiveDielectricThickness d_1 eps_r1 d_2 eps_r2 + x ≠ 0) :
    m94_vGaussThreeLayer d_1 eps_r1 d_2 eps_r2 A eps_0 sigma_T Q x =
      m94_vTeng (m94_effectiveDielectricThickness d_1 eps_r1 d_2 eps_r2) A eps_0 sigma_T Q x := by
  let d_0 := m94_effectiveDielectricThickness d_1 eps_r1 d_2 eps_r2; have hepsA : eps_0 * A ≠ 0 := mul_ne_zero heps hA
  have h1 : m94_eFieldLayer1 A eps_0 eps_r1 Q * d_1 = ((-Q) * (d_1 / eps_r1)) / (eps_0 * A) := by
    unfold m94_eFieldLayer1; rw [m94_div_mul_eq_mul_div (-Q) (A * (eps_0 * eps_r1)) d_1, ← mul_assoc A eps_0 eps_r1, mul_comm A eps_0,
        ← m94_div_mul_div_comm (-Q) (eps_0 * A) d_1 eps_r1 hepsA hr1, m94_div_mul_eq_mul_div]
  have h2 : m94_eFieldLayer2 A eps_0 eps_r2 Q * d_2 = ((-Q) * (d_2 / eps_r2)) / (eps_0 * A) := by
    unfold m94_eFieldLayer2; rw [m94_div_mul_eq_mul_div (-Q) (A * (eps_0 * eps_r2)) d_2, ← mul_assoc A eps_0 eps_r2, mul_comm A eps_0,
        ← m94_div_mul_div_comm (-Q) (eps_0 * A) d_2 eps_r2 hepsA hr2, m94_div_mul_eq_mul_div]
  have h_air : m94_eFieldAirGap A eps_0 sigma_T Q * x = ((-Q) * x) / (eps_0 * A) + (sigma_T * x) / eps_0 := by
    unfold m94_eFieldAirGap
    rw [m94_div_mul_eq_mul_div _ eps_0 x, add_mul ((-Q) / A) sigma_T x, ← m94_div_add_div_same, m94_div_mul_eq_mul_div (-Q) A x,
        m94_div_div_eq_div_mul ((-Q) * x) hA heps, mul_comm A eps_0]
  have h_qterm : -(Q / m94_cTeng d_0 A eps_0 x) = ((-Q) * (d_0 + x)) / (eps_0 * A) := by
    unfold m94_cTeng
    rw [m94_div_div_eq_mul_div Q hepsA hd0x, div_eq_mul_inv, div_eq_mul_inv, ← neg_mul (Q * (d_0 + x)), ← neg_mul Q (d_0 + x)]
  unfold m94_vGaussThreeLayer m94_vTeng m94_vOcTeng
  change m94_eFieldLayer1 A eps_0 eps_r1 Q * d_1 + m94_eFieldAirGap A eps_0 sigma_T Q * x + m94_eFieldLayer2 A eps_0 eps_r2 Q * d_2 =
    -(Q / m94_cTeng d_0 A eps_0 x) + (sigma_T * x) / eps_0
  rw [h1, h2, h_air, h_qterm]
  calc (((-Q) * (d_1 / eps_r1)) / (eps_0 * A) + (((-Q) * x) / (eps_0 * A) + (sigma_T * x) / eps_0)) +
          (((-Q) * (d_2 / eps_r2)) / (eps_0 * A))
    _ = ((((-Q) * (d_1 / eps_r1)) / (eps_0 * A) + ((-Q) * (d_2 / eps_r2)) / (eps_0 * A)) +
          ((-Q) * x) / (eps_0 * A)) + (sigma_T * x) / eps_0 := by
        rw [← add_assoc (((-Q) * (d_1 / eps_r1)) / (eps_0 * A)),
            add_assoc _ ((sigma_T * x) / eps_0) (((-Q) * (d_2 / eps_r2)) / (eps_0 * A)),
            add_comm ((sigma_T * x) / eps_0) (((-Q) * (d_2 / eps_r2)) / (eps_0 * A)), ← add_assoc,
            add_assoc (((-Q) * (d_1 / eps_r1)) / (eps_0 * A)), add_comm (((-Q) * x) / (eps_0 * A)) (((-Q) * (d_2 / eps_r2)) / (eps_0 * A)),
            ← add_assoc]
    _ = ((-Q) * (d_0 + x)) / (eps_0 * A) + (sigma_T * x) / eps_0 := by
        rw [m94_div_add_div_same, m94_div_add_div_same, ← mul_add (-Q) (d_1 / eps_r1) (d_2 / eps_r2),
            ← mul_add (-Q) (d_1 / eps_r1 + d_2 / eps_r2) x]
        rfl

/-- Helper: Maxwell short-circuit displacement charge step increment across `(x_0, x_1)`: `Q_sc(x_1) - Q_sc(x_0) = ((A * sigma_T * d_0) *
    (x_1 - x_0)) / ((d_0 + x_1) * (d_0 + x_0))`. -/
theorem m94_short_circuit_displacement_charge_step
    {d_0 A sigma_T x_0 x_1 : F} (hx0 : d_0 + x_0 ≠ 0) (hx1 : d_0 + x_1 ≠ 0) :
    m94_qScTeng d_0 A sigma_T x_1 - m94_qScTeng d_0 A sigma_T x_0 =
      (((A * sigma_T) * d_0) * (x_1 - x_0)) / ((d_0 + x_1) * (d_0 + x_0)) := by
  unfold m94_qScTeng
  have h1 : ((A * sigma_T) * x_1) / (d_0 + x_1) = (((A * sigma_T) * x_1) * (d_0 + x_0)) / ((d_0 + x_1) * (d_0 + x_0)) :=
    (m94_mul_div_mul_right ((A * sigma_T) * x_1) hx1 hx0).symm
  have h0 : ((A * sigma_T) * x_0) / (d_0 + x_0) = (((A * sigma_T) * x_0) * (d_0 + x_1)) / ((d_0 + x_1) * (d_0 + x_0)) := by
    rw [mul_comm (d_0 + x_1) (d_0 + x_0)]; exact (m94_mul_div_mul_right ((A * sigma_T) * x_0) hx0 hx1).symm
  rw [h1, h0, m94_div_sub_div_same]
  let K := A * sigma_T
  have h_num : (K * x_1) * (d_0 + x_0) - (K * x_0) * (d_0 + x_1) = (K * d_0) * (x_1 - x_0) := by
    rw [mul_add, mul_add, mul_assoc K x_1 d_0, mul_comm x_1 d_0, ← mul_assoc K d_0 x_1, mul_assoc K x_1 x_0, mul_assoc K x_0 d_0,
        mul_comm x_0 d_0, ← mul_assoc K d_0 x_0, mul_assoc K x_0 x_1, mul_comm x_0 x_1, ← sub_add_sub_comm, sub_self, add_zero, ← mul_sub]
  rw [h_num]

/-- **Flagship Theorem 2 (`invented_m94_teng_fundamental_v_q_x_governing_equation_and_high_voltage_law`)**: From Gauss's law across
    dielectric stack effective thickness `d_0 = d_1 / eps_r1 + d_2 / eps_r2 > 0`, variable air gap `x ≥ 0`, plate area `A > 0`,
    permittivity `eps_0 > 0`, and bound contact surface charge `sigma_T ≠ 0`: 1. `V_gauss = V_teng(Q, x) = - (Q / C_teng(x)) +
    V_oc_teng(x)` with `C_teng(x) > 0`, 2. Open-circuit voltage `V_teng(0, x) = V_oc_teng(x) = (sigma_T * x) / eps_0` satisfies `sq
    (V_oc_teng(x)) > 0` for `x > 0` and scales linearly (`V_oc_teng(alpha * x) = alpha * V_oc_teng(x)`), 3. Short-circuit transferred
    charge `Q_sc(x) = (A * sigma_T * x) / (d_0 + x)` satisfies `V_teng(Q_sc(x), x) = 0` and `Q_sc(x) = C_teng(x) * V_oc_teng(x)`. -/
theorem invented_m94_teng_fundamental_v_q_x_governing_equation_and_high_voltage_law
    {d_1 eps_r1 d_2 eps_r2 A eps_0 sigma_T Q x alpha : F} (hd1 : (0 : F) < d_1) (hr1 : (0 : F) < eps_r1)
    (hd2 : (0 : F) ≤ d_2) (hr2 : (0 : F) < eps_r2) (hA : (0 : F) < A) (heps : (0 : F) < eps_0)
    (hsigma : sigma_T ≠ 0) (hx_nn : (0 : F) ≤ x) :
    let d_0 := m94_effectiveDielectricThickness d_1 eps_r1 d_2 eps_r2
    (0 : F) < d_0 ∧ (0 : F) < m94_cTeng d_0 A eps_0 x ∧
    m94_vGaussThreeLayer d_1 eps_r1 d_2 eps_r2 A eps_0 sigma_T Q x = m94_vTeng d_0 A eps_0 sigma_T Q x ∧
    m94_vTeng d_0 A eps_0 sigma_T 0 x = m94_vOcTeng sigma_T eps_0 x ∧
    m94_vOcTeng sigma_T eps_0 (alpha * x) = alpha * m94_vOcTeng sigma_T eps_0 x ∧
    ((0 : F) < x → (0 : F) < sq (m94_vOcTeng sigma_T eps_0 x)) ∧
    m94_qScTeng d_0 A sigma_T x = m94_cTeng d_0 A eps_0 x * m94_vOcTeng sigma_T eps_0 x ∧
    m94_vTeng d_0 A eps_0 sigma_T (m94_qScTeng d_0 A sigma_T x) x = 0 := by
  intro d_0
  have hd0 : (0 : F) < d_0 := add_pos_of_pos_of_nonneg (div_pos hd1 hr1) (m94_div_nonneg hd2 hr2)
  have hd0x : (0 : F) < d_0 + x := add_pos_of_pos_of_nonneg hd0 hx_nn
  have hc_pos : (0 : F) < m94_cTeng d_0 A eps_0 x := div_pos (OrderedField.mul_pos heps hA) hd0x
  have h_qsc_prod : m94_qScTeng d_0 A sigma_T x = m94_cTeng d_0 A eps_0 x * m94_vOcTeng sigma_T eps_0 x := by
    unfold m94_qScTeng m94_cTeng m94_vOcTeng
    rw [m94_div_mul_div_comm (eps_0 * A) (d_0 + x) (sigma_T * x) eps_0 (ne_of_gt hd0x) (ne_of_gt heps), mul_assoc eps_0 A (sigma_T * x),
        mul_comm (d_0 + x) eps_0, m94_mul_div_mul_left (A * (sigma_T * x)) (ne_of_gt hd0x) (ne_of_gt heps), mul_assoc A sigma_T x]
  refine ⟨hd0, hc_pos, ?_, ?_, ?_, ?_, h_qsc_prod, ?_⟩
  · exact m94_gauss_three_layer_potential_eq_v_teng (ne_of_gt hr1) (ne_of_gt hr2) (ne_of_gt hA) (ne_of_gt heps) (ne_of_gt hd0x)
  · unfold m94_vTeng
    rw [div_eq_mul_inv, zero_mul, neg_zero, zero_add]
  · unfold m94_vOcTeng
    rw [mul_comm sigma_T (alpha * x), mul_assoc alpha x sigma_T, mul_comm x sigma_T, m94_mul_div_assoc alpha (sigma_T * x) eps_0]
  · intro hx_pos
    apply sq_pos_of_ne_zero
    unfold m94_vOcTeng; rw [div_eq_mul_inv]; exact mul_ne_zero (mul_ne_zero hsigma (ne_of_gt hx_pos)) (m94_inv_ne_zero (ne_of_gt heps))
  · unfold m94_vTeng
    rw [h_qsc_prod, mul_comm (m94_cTeng d_0 A eps_0 x) (m94_vOcTeng sigma_T eps_0 x), mul_div_cancel_right _ (ne_of_gt hc_pos),
        neg_add_cancel]

/-! ### Part 4: Capacitive Saturation Ceiling vs. Maximized `V-Q` Switched Cycle (`100×+` Gain!) -/

/-- Standard passive diode-bridge / clamped-load cycle energy at clamping voltage `V_C`. -/
def m94_eStdClampedCycle (d_0 A eps_0 sigma_T x_max V_C : F) : F :=
  (2 : F) * (V_C * (m94_cTeng d_0 A eps_0 x_max * (m94_vOcTeng sigma_T eps_0 x_max - V_C) - m94_cTeng d_0 A eps_0 0 * V_C))
/-- Tight analytical maximum of the unswitched diode-bridge passive load cycle over all `V_C`. -/
def m94_eBridgeMax (d_0 A eps_0 sigma_T x_max : F) : F :=
  (((A * sq sigma_T) * sq x_max) * d_0) / (((2 : F) * eps_0) * ((d_0 + x_max) * ((2 : F) * d_0 + x_max)))
/-- Unswitched contact-clamped capacitive energy ceiling `E_unswitched_cap`. -/
def m94_eUnswitchedCap (d_0 A eps_0 sigma_T x_max : F) : F := (((A * sq sigma_T) * x_max) * d_0) / (((2 : F) * eps_0) * (d_0 + x_max))
/-- Direct unswitched storage-capacitor (`C_L = C_teng(0)`) single-stroke energy. -/
def m94_eDirectCoupledC0 (d_0 A eps_0 sigma_T x_max : F) : F :=
  (((A * sq sigma_T) * sq x_max) * d_0) / (((2 : F) * eps_0) * sq ((2 : F) * d_0 + x_max))

/-- Helper: Completing-the-square ceiling `2 * (v * (Q - K_c * v)) ≤ sq Q / (2 * K_c)` for `0 < K_c`. -/
theorem m94_quadratic_cap_bound {Q K_c v : F} (hK : (0 : F) < K_c) :
    (2 : F) * (v * (Q - K_c * v)) ≤ sq Q / ((2 : F) * K_c) := by
  have h2K_pos : (0 : F) < (2 : F) * K_c := OrderedField.mul_pos two_pos hK
  apply hyst_sub_nonneg_iff.mp
  have h_id : sq Q / ((2 : F) * K_c) - (2 : F) * (v * (Q - K_c * v)) = sq (Q - ((2 : F) * K_c) * v) / ((2 : F) * K_c) := by
    have h_lhs : (2 : F) * (v * (Q - K_c * v)) = (((2 : F) * (v * (Q - K_c * v))) * ((2 : F) * K_c)) / ((2 : F) * K_c) :=
      (mul_div_cancel_right _ (ne_of_gt h2K_pos)).symm
    rw [h_lhs, m94_div_sub_div_same]
    let u := ((2 : F) * K_c) * v
    have h_sq_sub : sq (Q - u) = (sq Q - (2 : F) * (Q * u)) + sq u := by
      unfold sq
      have h2 : Q * u + Q * u = (2 : F) * (Q * u) := by
        show Q * u + Q * u = ((1 : F) + 1) * (Q * u)
        rw [add_mul, one_mul]
      calc (Q - u) * (Q - u)
        _ = (Q * Q - Q * u) - (Q * u - u * u) := by rw [mul_sub, sub_mul, sub_mul, mul_comm u Q]
        _ = (Q * Q - (Q * u + Q * u)) + u * u := by
            rw [sub_eq_add_neg (Q * Q), sub_eq_add_neg (Q * u), sub_eq_add_neg (Q * Q + -(Q * u)), neg_add, neg_neg,
                ← add_assoc (Q * Q + -(Q * u)), add_assoc (Q * Q), ← neg_add, ← sub_eq_add_neg]
        _ = (Q * Q - (2 : F) * (Q * u)) + u * u := by rw [h2]
    have hu : ((2 : F) * (v * (Q - K_c * v))) * ((2 : F) * K_c) = (2 : F) * (Q * u) - sq u := by
      unfold u sq
      calc ((2 : F) * (v * (Q - K_c * v))) * ((2 : F) * K_c)
        _ = (2 : F) * ((Q - K_c * v) * (((2 : F) * K_c) * v)) := by
            rw [mul_assoc, mul_comm v (Q - K_c * v), mul_assoc (Q - K_c * v) v, mul_comm v]
        _ = (2 : F) * (Q * (((2 : F) * K_c) * v)) -
              (((2 : F) * K_c) * v) * (((2 : F) * K_c) * v) := by
            rw [sub_mul, mul_sub, ← mul_assoc (2 : F) (K_c * v), ← mul_assoc (2 : F) K_c v]
    rw [h_sq_sub, hu, sub_eq_add_neg (sq Q), sub_eq_add_neg ((2 : F) * (Q * u)), neg_add, neg_neg, ← add_assoc (sq Q), ← sub_eq_add_neg]
  rw [h_id]; exact m94_div_nonneg (sq_nonneg _) h2K_pos

/-- **Flagship Theorem 3 (`invented_m94_direct_resistive_load_finite_saturation_energy_ceiling_nogo`)**: Without synchronous switching: 1.
    Short-circuit charge transfer strictly saturates below bound tribo-charge (`Q_sc(x_max) < A * sigma_T`) with positive trapped deficit
    `A * sigma_T - Q_sc(x_max) = (A * sigma_T * d_0) / (d_0 + x_max) > 0`, 2. Across EVERY passive clamping load voltage `V_C`, standard
    unswitched cycle energy satisfies `E_std_trapezoid(V_C) ≤ E_bridge_max < E_unswitched_cap`, 3. Directly coupling an unswitched
    capacitor `C_L = C_teng(0)` across separation `0 → x_max` (`V_teng(Q_L, x_max) = Q_L / C_teng(0)`) harvests `E_direct_c0 <
    E_unswitched_cap`. -/
theorem invented_m94_direct_resistive_load_finite_saturation_energy_ceiling_nogo
    {d_0 A eps_0 sigma_T x_max V_C : F} (hd0 : (0 : F) < d_0) (hA : (0 : F) < A) (heps : (0 : F) < eps_0)
    (hsigma : (0 : F) < sigma_T) (hxmax : (0 : F) < x_max) :
    let Q_L := ((A * sigma_T) * x_max) / ((2 : F) * d_0 + x_max)
    A * sigma_T - m94_qScTeng d_0 A sigma_T x_max = ((A * sigma_T) * d_0) / (d_0 + x_max) ∧
    m94_qScTeng d_0 A sigma_T x_max < A * sigma_T ∧
    m94_eStdClampedCycle d_0 A eps_0 sigma_T x_max V_C ≤ m94_eBridgeMax d_0 A eps_0 sigma_T x_max ∧
    m94_eBridgeMax d_0 A eps_0 sigma_T x_max < m94_eUnswitchedCap d_0 A eps_0 sigma_T x_max ∧
    m94_vTeng d_0 A eps_0 sigma_T Q_L x_max = Q_L / m94_cTeng d_0 A eps_0 0 ∧
    sq Q_L / ((2 : F) * m94_cTeng d_0 A eps_0 0) = m94_eDirectCoupledC0 d_0 A eps_0 sigma_T x_max ∧
    m94_eDirectCoupledC0 d_0 A eps_0 sigma_T x_max <
      m94_eUnswitchedCap d_0 A eps_0 sigma_T x_max := by
  intro Q_L
  have hd0x : (0 : F) < d_0 + x_max := add_pos hd0 hxmax; have h2d0 : (0 : F) < (2 : F) * d_0 := OrderedField.mul_pos two_pos hd0
  have h2d0x : (0 : F) < (2 : F) * d_0 + x_max := add_pos h2d0 hxmax; have hAs : (0 : F) < A * sigma_T := OrderedField.mul_pos hA hsigma
  have hepsA : (0 : F) < eps_0 * A := OrderedField.mul_pos heps hA
  have h2eps : (0 : F) < (2 : F) * eps_0 := OrderedField.mul_pos two_pos heps
  have h2d_sum : d_0 + (d_0 + x_max) = (2 : F) * d_0 + x_max := by
    have hd2 : d_0 + d_0 = (2 : F) * d_0 := by
      show d_0 + d_0 = ((1 : F) + 1) * d_0
      rw [add_mul, one_mul]
    rw [← add_assoc, hd2]
  have h_def : A * sigma_T - m94_qScTeng d_0 A sigma_T x_max = ((A * sigma_T) * d_0) / (d_0 + x_max) := by
    unfold m94_qScTeng
    calc A * sigma_T - ((A * sigma_T) * x_max) / (d_0 + x_max)
      _ = ((A * sigma_T) * (d_0 + x_max)) / (d_0 + x_max) - ((A * sigma_T) * x_max) / (d_0 + x_max) :=
          congrArg (fun z => z - ((A * sigma_T) * x_max) / (d_0 + x_max)) (mul_div_cancel_right (A * sigma_T) (ne_of_gt hd0x)).symm
      _ = ((A * sigma_T) * d_0) / (d_0 + x_max) := by rw [m94_div_sub_div_same, mul_add, add_sub_cancel]
  have h_qsc_lt : m94_qScTeng d_0 A sigma_T x_max < A * sigma_T := by
    apply lt_of_sub_pos
    rw [h_def]; exact div_pos (OrderedField.mul_pos hAs hd0) hd0x
  have h_std_le : m94_eStdClampedCycle d_0 A eps_0 sigma_T x_max V_C ≤ m94_eBridgeMax d_0 A eps_0 sigma_T x_max := by
    let C1 := m94_cTeng d_0 A eps_0 x_max; let C0 := m94_cTeng d_0 A eps_0 0
    let Qsc := m94_qScTeng d_0 A sigma_T x_max; have hC1 : (0 : F) < C1 := div_pos hepsA hd0x
    have hC0 : (0 : F) < C0 := by unfold C0 m94_cTeng; rw [add_zero]; exact div_pos hepsA hd0
    have h_qsc_eq : C1 * m94_vOcTeng sigma_T eps_0 x_max = Qsc := by
      unfold C1 Qsc m94_cTeng m94_vOcTeng m94_qScTeng
      rw [m94_div_mul_div_comm (eps_0 * A) (d_0 + x_max) (sigma_T * x_max) eps_0 (ne_of_gt hd0x) (ne_of_gt heps),
          mul_assoc eps_0 A (sigma_T * x_max), mul_comm (d_0 + x_max) eps_0,
          m94_mul_div_mul_left (A * (sigma_T * x_max)) (ne_of_gt hd0x) (ne_of_gt heps), mul_assoc A sigma_T x_max]
    have h_std_eq : m94_eStdClampedCycle d_0 A eps_0 sigma_T x_max V_C = (2 : F) * (V_C * (Qsc - (C1 + C0) * V_C)) := by
      unfold m94_eStdClampedCycle
      change (2 : F) * (V_C * (C1 * (m94_vOcTeng sigma_T eps_0 x_max - V_C) - C0 * V_C)) = _
      rw [mul_sub C1, h_qsc_eq, add_mul, sub_eq_add_neg (Qsc - C1 * V_C), sub_eq_add_neg Qsc, add_assoc Qsc, ← neg_add, ← sub_eq_add_neg]
    have h_csum_eq : C1 + C0 = ((eps_0 * A) * ((2 : F) * d_0 + x_max)) / (d_0 * (d_0 + x_max)) := by
      unfold C1 C0 m94_cTeng; rw [add_zero]
      have p1 := (m94_mul_div_mul_right (eps_0 * A) (ne_of_gt hd0x) (ne_of_gt hd0)).symm
      have p0 : (eps_0 * A) / d_0 = ((eps_0 * A) * (d_0 + x_max)) / ((d_0 + x_max) * d_0) := by
        rw [mul_comm (d_0 + x_max) d_0]; exact (m94_mul_div_mul_right (eps_0 * A) (ne_of_gt hd0) (ne_of_gt hd0x)).symm
      rw [p1, p0, m94_div_add_div_same, ← mul_add, h2d_sum, mul_comm (d_0 + x_max) d_0]
    have h_bmax_eq : sq Qsc / ((2 : F) * (C1 + C0)) = m94_eBridgeMax d_0 A eps_0 sigma_T x_max := by
      unfold Qsc m94_qScTeng m94_eBridgeMax
      have h_num_ne : (2 : F) * ((eps_0 * A) * ((2 : F) * d_0 + x_max)) ≠ 0 :=
        mul_ne_zero two_ne_zero (mul_ne_zero (ne_of_gt hepsA) (ne_of_gt h2d0x))
      rw [h_csum_eq, m94_mul_div_assoc (2 : F), m94_div_div_eq_mul_div _ h_num_ne (mul_ne_zero (ne_of_gt hd0) (ne_of_gt hd0x)),
          m94_sq_div ((A * sigma_T) * x_max) (ne_of_gt hd0x), m94_div_mul_eq_mul_div _ (sq (d_0 + x_max)) (d_0 * (d_0 + x_max))]
      have h_c1 : (sq ((A * sigma_T) * x_max) * (d_0 * (d_0 + x_max))) / sq (d_0 + x_max) =
          (sq ((A * sigma_T) * x_max) * d_0) / (d_0 + x_max) := by
        unfold sq; rw [← mul_assoc (((A * sigma_T) * x_max) * ((A * sigma_T) * x_max)) d_0 (d_0 + x_max)]
        exact m94_mul_div_mul_right _ (ne_of_gt hd0x) (ne_of_gt hd0x)
      have h_numA : sq ((A * sigma_T) * x_max) * d_0 = A * (((A * sq sigma_T) * sq x_max) * d_0) := by
        rw [m94_sq_mul (A * sigma_T) x_max, m94_sq_mul A sigma_T]; unfold sq; rw [mul_assoc A A, mul_assoc A (A * _), mul_assoc A (_ * _)]
      have h_denA : (d_0 + x_max) * ((2 : F) * ((eps_0 * A) * ((2 : F) * d_0 + x_max))) =
          A * (((2 : F) * eps_0) * ((d_0 + x_max) * ((2 : F) * d_0 + x_max))) := by
        rw [← mul_assoc (2 : F) (eps_0 * A), ← mul_assoc (d_0 + x_max) ((2 : F) * (eps_0 * A)),
            mul_comm (d_0 + x_max) ((2 : F) * (eps_0 * A)), mul_assoc ((2 : F) * (eps_0 * A)), ← mul_assoc (2 : F) eps_0 A,
            mul_comm ((2 : F) * eps_0) A, mul_assoc A]
      rw [h_c1, m94_div_div_eq_div_mul _ (ne_of_gt hd0x) h_num_ne, h_numA, h_denA]
      exact m94_mul_div_mul_left _ (mul_ne_zero (ne_of_gt h2eps) (mul_ne_zero (ne_of_gt hd0x) (ne_of_gt h2d0x))) (ne_of_gt hA)
    rw [h_std_eq, ← h_bmax_eq]; exact m94_quadratic_cap_bound (add_pos hC1 hC0)
  have h_bmax_lt : m94_eBridgeMax d_0 A eps_0 sigma_T x_max < m94_eUnswitchedCap d_0 A eps_0 sigma_T x_max := by
    unfold m94_eBridgeMax m94_eUnswitchedCap
    have hK_pos : (0 : F) < ((A * sq sigma_T) * x_max) * d_0 := OrderedField.mul_pos
        (OrderedField.mul_pos (OrderedField.mul_pos hA (sq_pos_of_ne_zero (ne_of_gt hsigma))) hxmax)
        hd0
    have hD1 : (0 : F) < ((2 : F) * eps_0) * ((d_0 + x_max) * ((2 : F) * d_0 + x_max)) :=
      OrderedField.mul_pos h2eps (OrderedField.mul_pos hd0x h2d0x)
    have hD2 : (0 : F) < ((2 : F) * eps_0) * (d_0 + x_max) := OrderedField.mul_pos h2eps hd0x
    apply (m94_div_lt_div_iff hD1 hD2).mpr
    have h_lhs : ((((A * sq sigma_T) * sq x_max) * d_0) * (((2 : F) * eps_0) * (d_0 + x_max))) =
        ((((A * sq sigma_T) * x_max) * d_0) * (((2 : F) * eps_0) * (d_0 + x_max))) * x_max := by
      unfold sq
      rw [← mul_assoc (A * (sigma_T * sigma_T)) x_max x_max, mul_assoc ((A * (sigma_T * sigma_T)) * x_max) x_max d_0, mul_comm x_max d_0,
          ← mul_assoc ((A * (sigma_T * sigma_T)) * x_max) d_0 x_max, mul_assoc (((A * (sigma_T * sigma_T)) * x_max) * d_0) x_max,
          mul_comm x_max (((2 : F) * eps_0) * (d_0 + x_max)), ← mul_assoc]
    have h_rhs : ((((A * sq sigma_T) * x_max) * d_0) * (((2 : F) * eps_0) * ((d_0 + x_max) * ((2 : F) * d_0 + x_max)))) =
          ((((A * sq sigma_T) * x_max) * d_0) * (((2 : F) * eps_0) * (d_0 + x_max))) *
            ((2 : F) * d_0 + x_max) := by
      rw [← mul_assoc ((2 : F) * eps_0), ← mul_assoc (((A * sq sigma_T) * x_max) * d_0)]
    rw [h_lhs, h_rhs]
    have hx_lt : x_max < (2 : F) * d_0 + x_max := by
      have h0 : x_max + (0 : F) < x_max + (2 : F) * d_0 := OrderedField.add_lt_add_left h2d0 x_max
      rw [add_zero, add_comm x_max] at h0; exact h0
    exact mul_lt_mul_of_pos_left hx_lt (OrderedField.mul_pos hK_pos hD2)
  have h_kvl_c0 : m94_vTeng d_0 A eps_0 sigma_T Q_L x_max = Q_L / m94_cTeng d_0 A eps_0 0 := by
    unfold m94_vTeng m94_cTeng m94_vOcTeng Q_L
    rw [add_zero, m94_div_div_eq_mul_div _ (ne_of_gt hepsA) (ne_of_gt hd0x), m94_div_div_eq_mul_div _ (ne_of_gt hepsA) (ne_of_gt hd0),
        m94_div_mul_eq_mul_div ((A * sigma_T) * x_max) ((2 : F) * d_0 + x_max) (d_0 + x_max),
        m94_div_mul_eq_mul_div ((A * sigma_T) * x_max) ((2 : F) * d_0 + x_max) d_0,
        m94_div_div_eq_div_mul _ (ne_of_gt h2d0x) (ne_of_gt hepsA), m94_div_div_eq_div_mul _ (ne_of_gt h2d0x) (ne_of_gt hepsA)]
    have h_voc_exp : (sigma_T * x_max) / eps_0 = (((A * sigma_T) * x_max) * ((2 : F) * d_0 + x_max)) /
          (((2 : F) * d_0 + x_max) * (eps_0 * A)) := by
      calc (sigma_T * x_max) / eps_0
        _ = ((A * sigma_T) * x_max) / (eps_0 * A) := by
            rw [← m94_mul_div_mul_right (sigma_T * x_max) (ne_of_gt heps) (ne_of_gt hA), mul_comm (sigma_T * x_max) A,
                mul_assoc A sigma_T x_max]
        _ = (((A * sigma_T) * x_max) * ((2 : F) * d_0 + x_max)) /
              (((2 : F) * d_0 + x_max) * (eps_0 * A)) := by
            rw [← m94_mul_div_mul_left _ (ne_of_gt hepsA) (ne_of_gt h2d0x), mul_comm ((2 : F) * d_0 + x_max) ((A * sigma_T) * x_max)]
    have h_neg_d : ∀ u v : F, -(u / v) = (-u) / v := fun u v => by
      rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
    rw [h_voc_exp, h_neg_d, m94_div_add_div_same, add_comm (-_), ← sub_eq_add_neg, ← mul_sub, ← h2d_sum, add_sub_cancel]
  have h_edirect_eq : sq Q_L / ((2 : F) * m94_cTeng d_0 A eps_0 0) = m94_eDirectCoupledC0 d_0 A eps_0 sigma_T x_max := by
    unfold Q_L m94_cTeng m94_eDirectCoupledC0; rw [add_zero, m94_mul_div_assoc (2 : F) (eps_0 * A) d_0,
        m94_div_div_eq_mul_div _ (mul_ne_zero two_ne_zero (ne_of_gt hepsA)) (ne_of_gt hd0),
        m94_sq_div ((A * sigma_T) * x_max) (ne_of_gt h2d0x), m94_div_mul_eq_mul_div _ (sq ((2 : F) * d_0 + x_max)) d_0,
        m94_div_div_eq_div_mul _ (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt h2d0x))) (mul_ne_zero two_ne_zero (ne_of_gt hepsA))]
    have h_numA : sq ((A * sigma_T) * x_max) * d_0 = A * (((A * sq sigma_T) * sq x_max) * d_0) := by
      rw [m94_sq_mul (A * sigma_T) x_max, m94_sq_mul A sigma_T]; unfold sq; rw [mul_assoc A A, mul_assoc A (A * _), mul_assoc A (_ * _)]
    have h_denA : sq ((2 : F) * d_0 + x_max) * ((2 : F) * (eps_0 * A)) = A * (((2 : F) * eps_0) * sq ((2 : F) * d_0 + x_max)) := by
      rw [mul_comm (sq _) ((2 : F) * (eps_0 * A)), ← mul_assoc (2 : F) eps_0 A, mul_comm ((2 : F) * eps_0) A, mul_assoc A]
    rw [h_numA, h_denA]
    exact m94_mul_div_mul_left _ (mul_ne_zero (ne_of_gt h2eps) (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt h2d0x)))) (ne_of_gt hA)
  have h_edirect_lt : m94_eDirectCoupledC0 d_0 A eps_0 sigma_T x_max < m94_eUnswitchedCap d_0 A eps_0 sigma_T x_max := by
    have h_le_bmax : m94_eDirectCoupledC0 d_0 A eps_0 sigma_T x_max < m94_eBridgeMax d_0 A eps_0 sigma_T x_max := by
      unfold m94_eDirectCoupledC0 m94_eBridgeMax
      have hN : (0 : F) < (((A * sq sigma_T) * sq x_max) * d_0) := OrderedField.mul_pos (OrderedField.mul_pos
            (OrderedField.mul_pos hA (sq_pos_of_ne_zero (ne_of_gt hsigma))) (sq_pos_of_ne_zero (ne_of_gt hxmax))) hd0
      apply (m94_div_lt_div_iff (OrderedField.mul_pos h2eps (sq_pos_of_ne_zero (ne_of_gt h2d0x)))
        (OrderedField.mul_pos h2eps (OrderedField.mul_pos hd0x h2d0x))).mpr
      apply mul_lt_mul_of_pos_left _ hN
      apply mul_lt_mul_of_pos_left _ h2eps
      unfold sq; apply mul_lt_mul_of_pos_right _ h2d0x; rw [← h2d_sum]
      have h0 : (d_0 + x_max) + (0 : F) < (d_0 + x_max) + d_0 := OrderedField.add_lt_add_left hd0 (d_0 + x_max)
      rw [add_zero, add_comm (d_0 + x_max) d_0] at h0; exact h0
    exact OrderedField.lt_trans h_le_bmax h_bmax_lt
  exact ⟨h_def, h_qsc_lt, h_std_le, h_bmax_lt, h_kvl_c0, h_edirect_eq, h_edirect_lt⟩

/-- Closed `4`-corner synchronous-switch `V-Q` cycle electrical energy (`∮ V dQ`) around `(Q=0, x=0) → (Q=0, x=x_max) → (Q=Q_m, x=x_max) →
    (Q=Q_m, x=0) → (Q=0, x=0)`. -/
def m94_wCycleVQFourCorner (d_0 A eps_0 sigma_T x_max Q_m : F) : F :=
  ((m94_vTeng d_0 A eps_0 sigma_T 0 0 + m94_vTeng d_0 A eps_0 sigma_T 0 x_max) / 2) * (0 - 0) +
  ((m94_vTeng d_0 A eps_0 sigma_T 0 x_max + m94_vTeng d_0 A eps_0 sigma_T Q_m x_max) / 2) * (Q_m - 0) +
  ((m94_vTeng d_0 A eps_0 sigma_T Q_m x_max + m94_vTeng d_0 A eps_0 sigma_T Q_m 0) / 2) * (Q_m - Q_m) +
  ((m94_vTeng d_0 A eps_0 sigma_T Q_m 0 + m94_vTeng d_0 A eps_0 sigma_T 0 0) / 2) * (0 - Q_m)
/-- Maximized unipolar `4`-corner `V-Q` cycle energy `E_max_VQ = (A * sq sigma_T * x_max) / (2 * eps_0)`. -/
def m94_eMaxVQ (A eps_0 sigma_T x_max : F) : F := ((A * sq sigma_T) * x_max) / ((2 : F) * eps_0)
/-- Maximized bipolar / double-sided `V-Q` cycle energy `E_max_VQ_bipolar = (A * sq sigma_T * x_max) / eps_0`. -/
def m94_eMaxVQBipolar (A eps_0 sigma_T x_max : F) : F := ((A * sq sigma_T) * x_max) / eps_0

/-- Helper: Exact completing-the-square reduction of the `4`-corner `V-Q` cycle integral `∮ V dQ` directly from `m94_vTeng`: `W_cycle(Q_m)
    = E_max_VQ - (x_max * sq (Q_m - A * sigma_T)) / (2 * (eps_0 * A))`. -/
theorem m94_vq_four_corner_cycle_completing_square
    {d_0 A eps_0 sigma_T x_max : F} (Q_m : F) (hd0 : (0 : F) < d_0) (hA : (0 : F) < A) (heps : (0 : F) < eps_0)
    (hxmax : (0 : F) ≤ x_max) :
    m94_wCycleVQFourCorner d_0 A eps_0 sigma_T x_max Q_m = m94_eMaxVQ A eps_0 sigma_T x_max -
        (x_max * sq (Q_m - A * sigma_T)) / ((2 : F) * (eps_0 * A)) := by
  have hd0x : (0 : F) < d_0 + x_max := add_pos_of_pos_of_nonneg hd0 hxmax
  have hd00 : (0 : F) < d_0 + 0 := by rw [add_zero]; exact hd0
  have h_neg_div : ∀ u v : F, (-u) / v = -(u / v) := fun u v => by
    rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
  have h_zero_div : ∀ v : F, (0 : F) / v = 0 := fun v => by rw [div_eq_mul_inv, zero_mul]
  unfold m94_wCycleVQFourCorner
  rw [sub_self 0, mul_zero, zero_add, sub_zero Q_m, sub_self Q_m, mul_zero, add_zero, sub_eq_add_neg 0 Q_m, zero_add]
  have hu_xmax := m94_u_field_electrical_step_diff (d_0 := d_0) (A := A) (eps_0 := eps_0)
    (sigma_T := sigma_T) (x_0 := x_max) 0 Q_m hd0x hA heps
  rw [add_zero, sub_zero] at hu_xmax
  have h23 : ((m94_vTeng d_0 A eps_0 sigma_T 0 x_max + m94_vTeng d_0 A eps_0 sigma_T Q_m x_max) / 2) * Q_m =
        m94_uField d_0 A eps_0 sigma_T 0 x_max - m94_uField d_0 A eps_0 sigma_T Q_m x_max := by
    have hv_mid : (m94_vTeng d_0 A eps_0 sigma_T 0 x_max + m94_vTeng d_0 A eps_0 sigma_T Q_m x_max) / 2 =
          m94_vTeng d_0 A eps_0 sigma_T (Q_m / 2) x_max := by
      unfold m94_vTeng; rw [h_zero_div, neg_zero, zero_add]
      have h2v : m94_vOcTeng sigma_T eps_0 x_max + (-(Q_m / m94_cTeng d_0 A eps_0 x_max) + m94_vOcTeng sigma_T eps_0 x_max) =
          -(Q_m / m94_cTeng d_0 A eps_0 x_max) + (2 : F) * m94_vOcTeng sigma_T eps_0 x_max := by
        have hv2 : m94_vOcTeng sigma_T eps_0 x_max + m94_vOcTeng sigma_T eps_0 x_max = (2 : F) * m94_vOcTeng sigma_T eps_0 x_max := by
          show _ + _ = ((1 : F) + 1) * _; rw [add_mul, one_mul]
        rw [add_comm (m94_vOcTeng sigma_T eps_0 x_max), add_assoc, hv2]
      have hc_ne : m94_cTeng d_0 A eps_0 x_max ≠ 0 := ne_of_gt (div_pos (OrderedField.mul_pos heps hA) hd0x)
      rw [h2v, ← m94_div_add_div_same, mul_comm (2 : F), mul_div_cancel_right _ two_ne_zero, h_neg_div,
          m94_div_div_eq_div_mul Q_m hc_ne two_ne_zero, mul_comm (m94_cTeng d_0 A eps_0 x_max) 2,
          ← m94_div_div_eq_div_mul Q_m two_ne_zero hc_ne]
    rw [hv_mid, ← neg_neg (m94_vTeng _ _ _ _ _ _ * Q_m), ← hu_xmax, neg_sub]
  have hu_zero := m94_u_field_electrical_step_diff (d_0 := d_0) (A := A) (eps_0 := eps_0)
    (sigma_T := sigma_T) (x_0 := 0) Q_m 0 hd00 hA heps
  rw [zero_add, sub_eq_add_neg 0 Q_m, zero_add] at hu_zero
  have h41 : ((m94_vTeng d_0 A eps_0 sigma_T Q_m 0 + m94_vTeng d_0 A eps_0 sigma_T 0 0) / 2) * (-Q_m) =
        m94_uField d_0 A eps_0 sigma_T Q_m 0 - m94_uField d_0 A eps_0 sigma_T 0 0 := by
    have hv_mid0 : (m94_vTeng d_0 A eps_0 sigma_T Q_m 0 + m94_vTeng d_0 A eps_0 sigma_T 0 0) / 2 =
          m94_vTeng d_0 A eps_0 sigma_T (Q_m / 2) 0 := by
      unfold m94_vTeng m94_vOcTeng
      have hc0_ne : m94_cTeng d_0 A eps_0 0 ≠ 0 := ne_of_gt (div_pos (OrderedField.mul_pos heps hA) hd00)
      rw [mul_zero, h_zero_div, add_zero, add_zero, h_zero_div, neg_zero, add_zero, add_zero, h_neg_div,
          m94_div_div_eq_div_mul Q_m hc0_ne two_ne_zero, mul_comm (m94_cTeng d_0 A eps_0 0) 2,
          ← m94_div_div_eq_div_mul Q_m two_ne_zero hc0_ne]
    rw [hv_mid0, ← neg_neg (m94_vTeng _ _ _ _ _ _ * (-Q_m)), ← hu_zero, neg_sub]
  rw [h23, h41]; unfold m94_uField m94_eMaxVQ
  have hsq0 : sq (0 : F) = 0 := mul_zero 0
  have h_qm_sub : sq (A * sigma_T - Q_m) = sq (Q_m - A * sigma_T) := by unfold sq; rw [← neg_sub Q_m (A * sigma_T), neg_mul_neg]
  rw [hsq0, zero_mul, zero_add, sub_zero, mul_zero, mul_zero, add_zero, add_zero, h_zero_div, sub_zero, h_qm_sub, m94_div_sub_div_same,
      m94_div_add_div_same]
  have h_cancel_d0 : (sq (A * sigma_T) * x_max - (sq Q_m * d_0 + sq (Q_m - A * sigma_T) * x_max)) + sq Q_m * d_0 =
        sq (A * sigma_T) * x_max - sq (Q_m - A * sigma_T) * x_max := by
    rw [sub_eq_add_neg, neg_add, add_comm (-(sq Q_m * d_0)) (-(sq (Q_m - A * sigma_T) * x_max)),
        ← add_assoc (sq (A * sigma_T) * x_max) (-(sq (Q_m - A * sigma_T) * x_max)) (-(sq Q_m * d_0)),
        add_assoc ((sq (A * sigma_T) * x_max) + -(sq (Q_m - A * sigma_T) * x_max)) (-(sq Q_m * d_0)) (sq Q_m * d_0),
        neg_add_cancel (sq Q_m * d_0), add_zero, ← sub_eq_add_neg]
  rw [h_cancel_d0, ← m94_div_sub_div_same, mul_comm (sq (Q_m - A * sigma_T)) x_max]
  have h_first : (sq (A * sigma_T) * x_max) / ((2 : F) * (eps_0 * A)) = ((A * sq sigma_T) * x_max) / ((2 : F) * eps_0) := by
    rw [m94_sq_mul A sigma_T]; unfold sq
    rw [mul_assoc A A, mul_assoc A (A * _), ← mul_assoc (2 : F) eps_0 A, mul_comm ((2 : F) * eps_0) A]
    exact m94_mul_div_mul_left _ (mul_ne_zero two_ne_zero (ne_of_gt heps)) (ne_of_gt hA)
  rw [h_first]

/-- **Flagship Theorem 4 (`invented_m94_maximized_v_q_instantaneous_switch_rectangular_cycle_unbounded_gain`)**: **Shattering Capacitive
    Saturation (`V-Q` Maximized Cycle Breakthrough)**: 1. Holding the switch OPEN during separation `0 → x_max` (`Q = 0`) reaches full
    open-circuit peak voltage `V_peak = (sigma_T * x_max) / eps_0`, and switching `Q : 0 ↔ A * sigma_T` collapses air-gap field at both `x
    = x_max` and `x = 0` (`V_3 = V_4 = -(sigma_T * d_0) / eps_0`), 2. The closed `4`-corner `V-Q` cycle harvests `E_max_VQ = (A * sq
    sigma_T * x_max) / (2 * eps_0)` (`E_max_VQ_bipolar = (A * sq sigma_T * x_max) / eps_0 = 2 * E_max_VQ`), which is the unique global
    maximum of `m94_wCycleVQFourCorner` over ALL `Q_m : F`, 3. Gain over unswitched capacitance ceiling equals the arbitrarily large
    geometric ratio `E_max_VQ / E_unswitched_cap = (d_0 + x_max) / d_0` (and `E_max_VQ_bipolar / E_unswitched_cap = (2 * (d_0 + x_max)) /
    d_0`)! -/
theorem invented_m94_maximized_v_q_instantaneous_switch_rectangular_cycle_unbounded_gain
    {d_0 A eps_0 sigma_T x_max Q_m : F} (hd0 : (0 : F) < d_0) (hA : (0 : F) < A) (heps : (0 : F) < eps_0)
    (hsigma : sigma_T ≠ 0) (hxmax : (0 : F) < x_max) :
    m94_vTeng d_0 A eps_0 sigma_T 0 x_max = (sigma_T * x_max) / eps_0 ∧
    m94_vTeng d_0 A eps_0 sigma_T (A * sigma_T) x_max = -((sigma_T * d_0) / eps_0) ∧
    m94_vTeng d_0 A eps_0 sigma_T (A * sigma_T) 0 = -((sigma_T * d_0) / eps_0) ∧
    m94_wCycleVQFourCorner d_0 A eps_0 sigma_T x_max (A * sigma_T) = m94_eMaxVQ A eps_0 sigma_T x_max ∧
    m94_eMaxVQBipolar A eps_0 sigma_T x_max = (2 : F) * m94_eMaxVQ A eps_0 sigma_T x_max ∧
    m94_wCycleVQFourCorner d_0 A eps_0 sigma_T x_max Q_m ≤ m94_eMaxVQ A eps_0 sigma_T x_max ∧
    m94_eMaxVQ A eps_0 sigma_T x_max / m94_eUnswitchedCap d_0 A eps_0 sigma_T x_max = (d_0 + x_max) / d_0 ∧
    m94_eMaxVQBipolar A eps_0 sigma_T x_max / m94_eUnswitchedCap d_0 A eps_0 sigma_T x_max =
      ((2 : F) * (d_0 + x_max)) / d_0 := by
  have hd0x : (0 : F) < d_0 + x_max := add_pos hd0 hxmax; have hepsA : (0 : F) < eps_0 * A := OrderedField.mul_pos heps hA
  have h2eps : (0 : F) < (2 : F) * eps_0 := OrderedField.mul_pos two_pos heps
  have h_v2 : m94_vTeng d_0 A eps_0 sigma_T 0 x_max = (sigma_T * x_max) / eps_0 := by
    unfold m94_vTeng m94_vOcTeng; rw [div_eq_mul_inv 0, zero_mul, neg_zero, zero_add]
  have h_v3 : m94_vTeng d_0 A eps_0 sigma_T (A * sigma_T) x_max = -((sigma_T * d_0) / eps_0) := by
    unfold m94_vTeng m94_cTeng m94_vOcTeng
    rw [m94_div_div_eq_mul_div (A * sigma_T) (ne_of_gt hepsA) (ne_of_gt hd0x), mul_assoc A sigma_T (d_0 + x_max), mul_comm eps_0 A,
        m94_mul_div_mul_left (sigma_T * (d_0 + x_max)) (ne_of_gt heps) (ne_of_gt hA), mul_add sigma_T d_0 x_max, ← m94_div_add_div_same,
        neg_add, add_assoc, neg_add_cancel ((sigma_T * x_max) / eps_0), add_zero]
  have h_v4 : m94_vTeng d_0 A eps_0 sigma_T (A * sigma_T) 0 = -((sigma_T * d_0) / eps_0) := by
    unfold m94_vTeng m94_cTeng m94_vOcTeng
    rw [add_zero, mul_zero, div_eq_mul_inv 0, zero_mul, add_zero, m94_div_div_eq_mul_div (A * sigma_T) (ne_of_gt hepsA) (ne_of_gt hd0),
        mul_assoc A sigma_T d_0, mul_comm eps_0 A, m94_mul_div_mul_left (sigma_T * d_0) (ne_of_gt heps) (ne_of_gt hA)]
  have h_sq_form := m94_vq_four_corner_cycle_completing_square (d_0 := d_0) (A := A)
    (eps_0 := eps_0) (sigma_T := sigma_T) (x_max := x_max) (A * sigma_T)
    hd0 hA heps (le_of_lt hxmax)
  have h_opt_val : m94_wCycleVQFourCorner d_0 A eps_0 sigma_T x_max (A * sigma_T) = m94_eMaxVQ A eps_0 sigma_T x_max := by
    rw [h_sq_form, sub_self (A * sigma_T)]; unfold sq; rw [mul_zero, mul_zero, div_eq_mul_inv 0, zero_mul, sub_zero]
  have h_bip : m94_eMaxVQBipolar A eps_0 sigma_T x_max = (2 : F) * m94_eMaxVQ A eps_0 sigma_T x_max := by
    unfold m94_eMaxVQBipolar m94_eMaxVQ; rw [m94_mul_div_assoc (2 : F), m94_mul_div_mul_left _ (ne_of_gt heps) two_ne_zero]
  have h_le_all : m94_wCycleVQFourCorner d_0 A eps_0 sigma_T x_max Q_m ≤ m94_eMaxVQ A eps_0 sigma_T x_max := by
    apply hyst_sub_nonneg_iff.mp
    have hq := m94_vq_four_corner_cycle_completing_square (d_0 := d_0) (A := A) (eps_0 := eps_0) (sigma_T := sigma_T) (x_max := x_max) Q_m
      hd0 hA heps (le_of_lt hxmax)
    have h_diff : m94_eMaxVQ A eps_0 sigma_T x_max - m94_wCycleVQFourCorner d_0 A eps_0 sigma_T x_max Q_m =
          (x_max * sq (Q_m - A * sigma_T)) / ((2 : F) * (eps_0 * A)) := by
      rw [hq, sub_eq_add_neg (m94_eMaxVQ A eps_0 sigma_T x_max), neg_sub, add_comm (m94_eMaxVQ A eps_0 sigma_T x_max), sub_add_cancel]
    rw [h_diff]; exact m94_div_nonneg (mul_nonneg (le_of_lt hxmax) (sq_nonneg _)) (OrderedField.mul_pos two_pos hepsA)
  have h_ratio1 : m94_eMaxVQ A eps_0 sigma_T x_max / m94_eUnswitchedCap d_0 A eps_0 sigma_T x_max = (d_0 + x_max) / d_0 := by
    unfold m94_eMaxVQ m94_eUnswitchedCap
    have hK_ne : (A * sq sigma_T) * x_max ≠ 0 := mul_ne_zero (mul_ne_zero (ne_of_gt hA) (ne_of_gt (sq_pos_of_ne_zero hsigma)))
        (ne_of_gt hxmax)
    rw [m94_div_div_eq_mul_div _ (mul_ne_zero hK_ne (ne_of_gt hd0)) (mul_ne_zero (ne_of_gt h2eps) (ne_of_gt hd0x)),
        m94_div_mul_eq_mul_div ((A * sq sigma_T) * x_max) ((2 : F) * eps_0), mul_comm ((2 : F) * eps_0) (d_0 + x_max),
        ← mul_assoc ((A * sq sigma_T) * x_max) (d_0 + x_max) ((2 : F) * eps_0), mul_div_cancel_right _ (ne_of_gt h2eps),
        m94_mul_div_mul_left (d_0 + x_max) (ne_of_gt hd0) hK_ne]
  have h_ratio2 : m94_eMaxVQBipolar A eps_0 sigma_T x_max / m94_eUnswitchedCap d_0 A eps_0 sigma_T x_max =
        ((2 : F) * (d_0 + x_max)) / d_0 := by
    rw [h_bip, ← m94_mul_div_assoc (2 : F), h_ratio1, m94_mul_div_assoc]
  exact ⟨h_v2, h_v3, h_v4, h_opt_val, h_bip, h_le_all, h_ratio1, h_ratio2⟩

/-! ### Part 5: Electromechanical First-Law Pull-Apart Force & Energy Conservation -/

/-- Helper: At constant charge `Q` across mechanical separation `x_0 → x_1`, field energy changes by exact electrostatic plate-attraction
    work `fAttract(Q) * (x_1 - x_0)`. -/
theorem m94_u_field_mechanical_step_diff
    (d_0 A eps_0 sigma_T Q x_0 x_1 : F) :
    m94_uField d_0 A eps_0 sigma_T Q x_1 - m94_uField d_0 A eps_0 sigma_T Q x_0 =
      m94_fAttract A eps_0 sigma_T Q * (x_1 - x_0) := by
  unfold m94_uField m94_fAttract
  rw [m94_div_sub_div_same, m94_div_mul_eq_mul_div, ← sub_add_sub_comm, sub_self (sq Q * d_0), zero_add, ← mul_sub]

/-- **Flagship Theorem 5 (`invented_m94_teng_electromechanical_first_law_pull_force_work_conservation`)**: 1. Electrostatic plate
    attraction force equals Maxwell air-gap tension `F_attract(Q) = ((eps_0 * A) * sq (E_air(Q))) / 2 ≥ 0` (`> 0` whenever `Q ≠ A *
    sigma_T`), 2. Across any electromechanical step `(Q_0, x_0) → (Q_0, x_1) → (Q_1, x_1)`, mechanical pull-apart work `W_mech` equals
    stored field energy increment `ΔE_field` plus harvested electrical load energy `W_elec` (`W_mech = ΔE_field + W_elec`), 3. Over any
    `K`-step closed periodic electromechanical cycle (`Q K = Q 0 ∧ x K = x 0`), total mechanical pull-apart work equals total electrical
    energy delivered (`W_mech_tot = W_elec_tot`). -/
theorem invented_m94_teng_electromechanical_first_law_pull_force_work_conservation
    {d_0 A eps_0 sigma_T Q_0 Q_1 x_0 x_1 : F} (hd0x1 : (0 : F) < d_0 + x_1) (hA : (0 : F) < A) (heps : (0 : F) < eps_0)
    (K : Nat) (Q_traj x_traj dW_mech dW_elec : Nat → F) (h_closed_Q : Q_traj K = Q_traj 0) (h_closed_x : x_traj K = x_traj 0)
    (h_d0x_traj : ∀ k : Nat, (0 : F) < d_0 + x_traj (k + 1))
    (h_mech_def : ∀ k : Nat, dW_mech k = m94_fAttract A eps_0 sigma_T (Q_traj k) * (x_traj (k + 1) - x_traj k))
    (h_elec_def : ∀ k : Nat, dW_elec k = m94_vTeng d_0 A eps_0 sigma_T ((Q_traj (k + 1) + Q_traj k) / 2) (x_traj (k + 1)) *
          (Q_traj (k + 1) - Q_traj k)) :
    (0 : F) ≤ m94_fAttract A eps_0 sigma_T Q_0 ∧ (Q_0 ≠ A * sigma_T → (0 : F) < m94_fAttract A eps_0 sigma_T Q_0) ∧
    m94_fAttract A eps_0 sigma_T Q_0 = ((eps_0 * A) * sq (m94_eFieldAirGap A eps_0 sigma_T Q_0)) / 2 ∧
    m94_fAttract A eps_0 sigma_T Q_0 * (x_1 - x_0) = (m94_uField d_0 A eps_0 sigma_T Q_1 x_1 - m94_uField d_0 A eps_0 sigma_T Q_0 x_0) +
        m94_vTeng d_0 A eps_0 sigma_T ((Q_1 + Q_0) / 2) x_1 * (Q_1 - Q_0) ∧
    cumTrajectorySum dW_mech K = cumTrajectorySum dW_elec K := by
  have hepsA : (0 : F) < eps_0 * A := OrderedField.mul_pos heps hA
  have h2epsA : (0 : F) < (2 : F) * (eps_0 * A) := OrderedField.mul_pos two_pos hepsA
  have h_step_law :
      ∀ q0 q1 y0 y1 : F, (0 : F) < d_0 + y1 → (m94_uField d_0 A eps_0 sigma_T q1 y1 - m94_uField d_0 A eps_0 sigma_T q0 y0) +
            m94_vTeng d_0 A eps_0 sigma_T ((q1 + q0) / 2) y1 * (q1 - q0) =
          m94_fAttract A eps_0 sigma_T q0 * (y1 - y0) := by
    intro q0 q1 y0 y1 hy1
    rw [← sub_add_sub_cancel (m94_uField d_0 A eps_0 sigma_T q1 y1) (m94_uField d_0 A eps_0 sigma_T q0 y1) (m94_uField d_0 A eps_0 sigma_T q0 y0),
        m94_u_field_electrical_step_diff q0 q1 hy1 hA heps, m94_u_field_mechanical_step_diff d_0 A eps_0 sigma_T q0 y0 y1,
        add_comm (-(m94_vTeng d_0 A eps_0 sigma_T ((q1 + q0) / 2) y1 * (q1 - q0))), add_assoc, neg_add_cancel, add_zero]
  refine ⟨m94_div_nonneg (sq_nonneg _) h2epsA, ?_, ?_, (h_step_law Q_0 Q_1 x_0 x_1 hd0x1).symm, ?_⟩
  · intro hne
    exact div_pos (sq_pos_of_ne_zero (fun h0 => hne (sub_eq_zero_iff.mp h0).symm)) h2epsA
  · unfold m94_fAttract m94_eFieldAirGap
    have h_air_rewrite : ((-Q_0) / A + sigma_T) / eps_0 = (A * sigma_T - Q_0) / (eps_0 * A) := by
      calc ((-Q_0) / A + sigma_T) / eps_0
        _ = ((-Q_0) / A + (A * sigma_T) / A) / eps_0 := by
            have hs : sigma_T = (A * sigma_T) / A := by rw [mul_comm A sigma_T, mul_div_cancel_right sigma_T (ne_of_gt hA)]
            exact congrArg (fun z => ((-Q_0) / A + z) / eps_0) hs
        _ = (A * sigma_T - Q_0) / (eps_0 * A) := by
            rw [m94_div_add_div_same, add_comm (-Q_0) (A * sigma_T), ← sub_eq_add_neg,
                m94_div_div_eq_div_mul _ (ne_of_gt hA) (ne_of_gt heps), mul_comm A eps_0]
    rw [h_air_rewrite, m94_sq_div _ (ne_of_gt hepsA), m94_mul_div_assoc (eps_0 * A)]
    have h_cancel_ea : ((eps_0 * A) * sq (A * sigma_T - Q_0)) / sq (eps_0 * A) = sq (A * sigma_T - Q_0) / (eps_0 * A) := by
      unfold sq; exact m94_mul_div_mul_left _ (ne_of_gt hepsA) (ne_of_gt hepsA)
    rw [h_cancel_ea, m94_div_div_eq_div_mul _ (ne_of_gt hepsA) two_ne_zero, mul_comm (eps_0 * A) 2]
  · let U : Nat → F := fun k => m94_uField d_0 A eps_0 sigma_T (Q_traj k) (x_traj k)
    have h_traj := simulator_trajectory_conservation K U dW_elec dW_mech (fun k => by
      rw [h_elec_def k, h_mech_def k]; exact h_step_law (Q_traj k) (Q_traj (k + 1)) (x_traj k) (x_traj (k + 1)) (h_d0x_traj k))
    have h_u0 : U K - U 0 = 0 := by
      show m94_uField d_0 A eps_0 sigma_T (Q_traj K) (x_traj K) - m94_uField d_0 A eps_0 sigma_T (Q_traj 0) (x_traj 0) = 0
      rw [h_closed_Q, h_closed_x, sub_self]
    rw [h_u0, zero_add] at h_traj; exact h_traj.symm

/-! ### Part 6: Sub-Hertz Ocean-Wave "Blue Energy" Crossover Advantage Over Electromagnetic Coils (`EMG`) -/

/-- Faraday electromagnetic coil peak voltage `V_EMG = B * L * w * x_max`. -/
def m94_vEmgPeak (B L w x_max : F) : F := ((B * L) * w) * x_max
/-- Electromagnetic generator time-averaged matched output power `P_EMG(w) = sq (V_EMG) / (2 * R_eff) ∝ sq w`. -/
def m94_pEmgAvg (B L R_eff x_max w : F) : F := sq (m94_vEmgPeak B L w x_max) / ((2 : F) * R_eff)
/-- Switched-cycle TENG time-averaged output power `P_TENG(w) = (w / (2 * pi_val)) * E_max_VQ ∝ w`. -/
def m94_pTengAvg (A eps_0 sigma_T x_max pi_val w : F) : F := (w / ((2 : F) * pi_val)) * m94_eMaxVQ A eps_0 sigma_T x_max
/-- Exact low-frequency crossover angular frequency `w_cross > 0` below which plastic TENG beats EMG. -/
def m94_wCrossoverTengEmg (A eps_0 sigma_T B L R_eff x_max pi_val : F) : F :=
  (m94_eMaxVQ A eps_0 sigma_T x_max * R_eff) / (pi_val * sq ((B * L) * x_max))

/-- **Flagship Theorem 6 (`invented_m94_sub_hertz_ocean_wave_blue_energy_frequency_advantage_over_emg`)**: Comparing a switched-cycle TENG
    (`P_TENG ∝ w`) against a Faraday electromagnetic coil (`P_EMG ∝ sq w`): 1. Exact crossover angular frequency `w_cross > 0` satisfies
    `P_TENG(w_cross) = P_EMG(w_cross)`, 2. For EVERY slow sub-crossover motion frequency `0 < w < w_cross` (`< 1 Hz` ocean swell /
    footsteps), `P_EMG(w) < P_TENG(w)` (plastic TENG strictly outperforms copper-magnet EMG!), 3. Exact low-frequency advantage ratio
    `P_TENG(w) / P_EMG(w) = w_cross / w > 1`. -/
theorem invented_m94_sub_hertz_ocean_wave_blue_energy_frequency_advantage_over_emg
    {A eps_0 sigma_T B L R_eff x_max pi_val w : F} (hA : (0 : F) < A) (heps : (0 : F) < eps_0) (hsigma : sigma_T ≠ 0)
    (hB : (0 : F) < B) (hL : (0 : F) < L) (hR : (0 : F) < R_eff) (hxmax : (0 : F) < x_max) (hpi : (0 : F) < pi_val) :
    let w_cross := m94_wCrossoverTengEmg A eps_0 sigma_T B L R_eff x_max pi_val
    (0 : F) < w_cross ∧ m94_pTengAvg A eps_0 sigma_T x_max pi_val w_cross = m94_pEmgAvg B L R_eff x_max w_cross ∧
    ((0 : F) < w → w < w_cross → m94_pEmgAvg B L R_eff x_max w < m94_pTengAvg A eps_0 sigma_T x_max pi_val w ∧
      m94_pTengAvg A eps_0 sigma_T x_max pi_val w / m94_pEmgAvg B L R_eff x_max w = w_cross / w ∧ (1 : F) < w_cross / w) := by
  intro w_cross
  let E_c := m94_eMaxVQ A eps_0 sigma_T x_max; let BLx := (B * L) * x_max
  let K_emg := sq BLx / ((2 : F) * R_eff); let K_teng := E_c / ((2 : F) * pi_val)
  have hEc : (0 : F) < E_c := div_pos (OrderedField.mul_pos (OrderedField.mul_pos hA (sq_pos_of_ne_zero hsigma)) hxmax)
      (OrderedField.mul_pos two_pos heps)
  have hBLx : (0 : F) < BLx := OrderedField.mul_pos (OrderedField.mul_pos hB hL) hxmax
  have hsqBLx : (0 : F) < sq BLx := sq_pos_of_ne_zero (ne_of_gt hBLx)
  have hKemg : (0 : F) < K_emg := div_pos hsqBLx (OrderedField.mul_pos two_pos hR)
  have hw_pos : (0 : F) < w_cross := div_pos (OrderedField.mul_pos hEc hR) (OrderedField.mul_pos hpi hsqBLx)
  have h_pemg_form : ∀ u : F, m94_pEmgAvg B L R_eff x_max u = K_emg * sq u := fun u => by
    unfold m94_pEmgAvg m94_vEmgPeak K_emg BLx
    have hv : ((B * L) * u) * x_max = ((B * L) * x_max) * u := by
      rw [mul_assoc (B * L) u x_max, mul_comm u x_max, ← mul_assoc (B * L) x_max u]
    rw [hv, m94_sq_mul, m94_div_mul_eq_mul_div]
  have h_pteng_form : ∀ u : F, m94_pTengAvg A eps_0 sigma_T x_max pi_val u = K_teng * u := fun u => by
    unfold m94_pTengAvg K_teng E_c; rw [m94_div_mul_eq_mul_div, m94_div_mul_eq_mul_div, mul_comm u]
  have h_wcross_ratio : w_cross = K_teng / K_emg := by
    unfold w_cross m94_wCrossoverTengEmg K_teng K_emg E_c BLx
    rw [m94_div_div_eq_mul_div _ (ne_of_gt hsqBLx) (mul_ne_zero two_ne_zero (ne_of_gt hR)),
        m94_div_mul_eq_mul_div _ ((2 : F) * pi_val) ((2 : F) * R_eff),
        m94_div_div_eq_div_mul _ (mul_ne_zero two_ne_zero (ne_of_gt hpi)) (ne_of_gt hsqBLx), mul_assoc (2 : F) pi_val,
        mul_comm _ ((2 : F) * R_eff), mul_assoc (2 : F) R_eff,
        m94_mul_div_mul_left _ (ne_of_gt (OrderedField.mul_pos hpi hsqBLx)) two_ne_zero, mul_comm R_eff]
  refine ⟨hw_pos, ?_, ?_⟩
  · rw [h_pteng_form w_cross, h_pemg_form w_cross, h_wcross_ratio]
    unfold sq; rw [← mul_assoc K_emg, mul_div_cancel_left K_teng (ne_of_gt hKemg)]
  · intro hw_p hw_lt
    have hKt_eq : K_teng = K_emg * w_cross := by rw [h_wcross_ratio, mul_div_cancel_left K_teng (ne_of_gt hKemg)]
    have h_ineq : m94_pEmgAvg B L R_eff x_max w < m94_pTengAvg A eps_0 sigma_T x_max pi_val w := by
      rw [h_pemg_form w, h_pteng_form w, hKt_eq]; unfold sq
      rw [← mul_assoc K_emg w w, mul_assoc K_emg w_cross w, mul_comm w_cross w, ← mul_assoc K_emg w w_cross]
      exact mul_lt_mul_of_pos_left hw_lt (OrderedField.mul_pos hKemg hw_p)
    have h_ratio : m94_pTengAvg A eps_0 sigma_T x_max pi_val w / m94_pEmgAvg B L R_eff x_max w = w_cross / w := by
      rw [h_pteng_form w, h_pemg_form w, hKt_eq, mul_assoc K_emg w_cross w,
          m94_mul_div_mul_left (w_cross * w) (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hw_p))) (ne_of_gt hKemg)]
      unfold sq; exact m94_mul_div_mul_right w_cross (ne_of_gt hw_p) (ne_of_gt hw_p)
    have h_gt_one : (1 : F) < w_cross / w := by
      have h1 : w * inv w < w_cross * inv w := mul_lt_mul_of_pos_right hw_lt (inv_pos hw_p)
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, m94_div_self (ne_of_gt hw_p)] at h1; exact h1
    exact ⟨h_ineq, h_ratio, h_gt_one⟩

/-! ### Part 7: Bennet Self-Charge-Excitation & Paschen Air-Breakdown Saturation -/

/-- Embedding of `Nat` into any `OrderedField F`. -/
def m94_natCastF : Nat → F
  | 0 => 0
  | n + 1 => m94_natCastF n + 1

/-- Unclamped Bennet charge-excitation compounding recurrence `sigma_{n+1} = (1 + gamma) * sigma_n`. -/
def m94_bennetUnclampedIter (gamma sigma_0 : F) : Nat → F
  | 0 => sigma_0
  | n + 1 => ((1 : F) + gamma) * m94_bennetUnclampedIter gamma sigma_0 n

/-- Paschen-breakdown-clamped self-charge-excitation step `min(sigma_paschen, (1 + gamma) * sigma_n)`. -/
def m94_bennetPaschenStep [DecidableRel (fun a b : F => a < b)]
    (sigma_paschen gamma sigma_n : F) : F :=
  minF sigma_paschen (((1 : F) + gamma) * sigma_n)

/-- Paschen-clamped self-charge-excitation `n`-cycle trajectory. -/
def m94_bennetPaschenIter [DecidableRel (fun a b : F => a < b)]
    (sigma_paschen gamma sigma_0 : F) : Nat → F
  | 0 => sigma_0
  | n + 1 => m94_bennetPaschenStep sigma_paschen gamma (m94_bennetPaschenIter sigma_paschen gamma sigma_0 n)

/-- Helper: Non-negativity of `m94_natCastF n`. -/
theorem m94_natCastF_nonneg (n : Nat) : (0 : F) ≤ m94_natCastF n := by
  induction n with
  | zero => exact le_refl 0
  | succ m ih => exact add_nonneg ih (le_of_lt m94_one_pos)

/-- Helper: Bernoulli compound charge-excitation growth bound over any `OrderedField F`: `((1 + n * gamma) * sigma_0) ≤
    m94_bennetUnclampedIter gamma sigma_0 n`. -/
theorem m94_bernoulli_unclamped_excitation
    {gamma sigma_0 : F} (hgamma : (0 : F) ≤ gamma) (hsigma0 : (0 : F) ≤ sigma_0) (n : Nat) :
    ((1 : F) + m94_natCastF n * gamma) * sigma_0 ≤ m94_bennetUnclampedIter gamma sigma_0 n := by
  have h_mul_le_l : ∀ {a b c : F}, a ≤ b → (0 : F) ≤ c → c * a ≤ c * b := fun hab hc => by
    apply hyst_sub_nonneg_iff.mp; rw [← mul_sub]; exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)
  induction n with
  | zero =>
    show ((1 : F) + (0 : F) * gamma) * sigma_0 ≤ sigma_0
    rw [zero_mul, add_zero, one_mul]; exact le_refl sigma_0
  | succ m ih =>
    show ((1 : F) + (m94_natCastF m + 1) * gamma) * sigma_0 ≤ ((1 : F) + gamma) * m94_bennetUnclampedIter gamma sigma_0 m
    have h_step1 := h_mul_le_l ih (add_nonneg (le_of_lt m94_one_pos) hgamma)
    have h_bernoulli : ((1 : F) + (m94_natCastF m + 1) * gamma) * sigma_0 ≤
          ((1 : F) + gamma) * (((1 : F) + m94_natCastF m * gamma) * sigma_0) := by
      rw [← mul_assoc ((1 : F) + gamma), mul_comm _ sigma_0, mul_comm (((1 : F) + gamma) * _) sigma_0]
      apply h_mul_le_l _ hsigma0
      apply hyst_sub_nonneg_iff.mp
      have h_diff : ((1 : F) + gamma) * ((1 : F) + m94_natCastF m * gamma) - ((1 : F) + (m94_natCastF m + 1) * gamma) =
            m94_natCastF m * sq gamma := by
        unfold sq
        let B := ((1 : F) + gamma) + m94_natCastF m * gamma
        have h_lhs_exp : ((1 : F) + gamma) * ((1 : F) + m94_natCastF m * gamma) = (gamma * (m94_natCastF m * gamma)) + B := by
          unfold B
          calc ((1 : F) + gamma) * ((1 : F) + m94_natCastF m * gamma)
            _ = ((1 : F) + m94_natCastF m * gamma) + (gamma + gamma * (m94_natCastF m * gamma)) := by
                rw [add_mul (1 : F) gamma, one_mul, mul_add gamma (1 : F), mul_one]
            _ = ((1 : F) + gamma) + (m94_natCastF m * gamma + gamma * (m94_natCastF m * gamma)) := add_add_add_comm _ _ _ _
            _ = (((1 : F) + gamma) + m94_natCastF m * gamma) + gamma * (m94_natCastF m * gamma) := (add_assoc _ _ _).symm
            _ = (gamma * (m94_natCastF m * gamma)) + (((1 : F) + gamma) + m94_natCastF m * gamma) := add_comm _ _
        have h_rhs_exp : (1 : F) + (m94_natCastF m + 1) * gamma = B := by
          unfold B; rw [add_mul, one_mul, add_comm (m94_natCastF m * gamma) gamma, ← add_assoc]
        rw [h_lhs_exp, h_rhs_exp, add_sub_cancel, ← mul_assoc gamma, mul_comm gamma (m94_natCastF m), mul_assoc]
      rw [h_diff]; exact mul_nonneg (m94_natCastF_nonneg m) (sq_nonneg gamma)
    exact hyst_le_trans h_bernoulli h_step1

/-- **Flagship Theorem 7 (`invented_m94_bennet_charge_excitation_auto_multiplying_sigma_t`)**: Self-charge-excitation (`gamma > 0`)
    auto-multiplies surface charge density `sigma_T`: 1. Strictly increases `sigma_n < sigma_{n+1}` on every sub-breakdown step `((1 +
    gamma) * sigma_n ≤ sigma_paschen)`, 2. Grows at least linearly-compounded `((1 + n * gamma) * sigma_0 ≤ sigma_unclamped_n)` across
    cycles, 3. Remains strictly positive and globally bounded by the Paschen air-breakdown ceiling (`0 < sigma_n ≤ sigma_paschen`) across
    ALL `n : Nat`, 4. Locks onto `sigma_paschen` once `(1 + gamma) * sigma_n ≥ sigma_paschen`, multiplying maximized `V-Q` cycle energy by
    `sq (sigma_paschen / sigma_0)`! -/
theorem invented_m94_bennet_charge_excitation_auto_multiplying_sigma_t
    [DecidableRel (fun a b : F => a < b)]
    {A eps_0 x_max sigma_paschen gamma sigma_0 sigma_n : F} (heps : (0 : F) < eps_0) (hgamma : (0 : F) < gamma)
    (hs0_pos : (0 : F) < sigma_0) (hs0_le : sigma_0 ≤ sigma_paschen) (hsn_pos : (0 : F) < sigma_n) (n : Nat) :
    (((1 : F) + gamma) * sigma_n ≤ sigma_paschen → sigma_n < m94_bennetPaschenStep sigma_paschen gamma sigma_n) ∧
    ((1 : F) + m94_natCastF n * gamma) * sigma_0 ≤ m94_bennetUnclampedIter gamma sigma_0 n ∧
    ((0 : F) < m94_bennetPaschenIter sigma_paschen gamma sigma_0 n ∧
      m94_bennetPaschenIter sigma_paschen gamma sigma_0 n ≤ sigma_paschen) ∧
    (sigma_paschen ≤ ((1 : F) + gamma) * sigma_n → m94_bennetPaschenStep sigma_paschen gamma sigma_n = sigma_paschen) ∧
    m94_eMaxVQ A eps_0 sigma_paschen x_max =
      sq (sigma_paschen / sigma_0) * m94_eMaxVQ A eps_0 sigma_0 x_max := by
  have h1g_pos : (0 : F) < (1 : F) + gamma := add_pos m94_one_pos hgamma
  have hpas_pos : (0 : F) < sigma_paschen := by
    cases (le_iff_lt_or_eq sigma_0 sigma_paschen).mp hs0_le with
    | inl hlt => exact OrderedField.lt_trans hs0_pos hlt
    | inr heq => rw [← heq]; exact hs0_pos
  refine ⟨?_, m94_bernoulli_unclamped_excitation (le_of_lt hgamma) (le_of_lt hs0_pos) n, ?_, ?_, ?_⟩
  · intro h_sub
    unfold m94_bennetPaschenStep
    rw [hyst_le_antisymm (hyst_minF_le_right _ _) (hyst_le_minF h_sub (le_refl _)), add_mul (1 : F) gamma sigma_n, one_mul]
    have h0 : sigma_n + (0 : F) < sigma_n + gamma * sigma_n := OrderedField.add_lt_add_left (OrderedField.mul_pos hgamma hsn_pos) sigma_n
    rw [add_zero] at h0; exact h0
  · induction n with
    | zero => exact ⟨hs0_pos, hs0_le⟩
    | succ m ih =>
      unfold m94_bennetPaschenIter m94_bennetPaschenStep
      refine ⟨?_, hyst_minF_le_left _ _⟩
      unfold minF
      by_cases hlt : ((1 : F) + gamma) * m94_bennetPaschenIter sigma_paschen gamma sigma_0 m < sigma_paschen
      · rw [if_pos hlt]; exact OrderedField.mul_pos h1g_pos ih.1
      · rw [if_neg hlt]; exact hpas_pos
  · intro h_sat
    unfold m94_bennetPaschenStep; exact hyst_le_antisymm (hyst_minF_le_left _ _) (hyst_le_minF (le_refl _) h_sat)
  · unfold m94_eMaxVQ
    rw [m94_sq_div sigma_paschen (ne_of_gt hs0_pos),
        m94_div_mul_div_comm (sq sigma_paschen) (sq sigma_0) ((A * sq sigma_0) * x_max) ((2 : F) * eps_0) (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hs0_pos))) (mul_ne_zero two_ne_zero (ne_of_gt heps))]
    have h_num : sq sigma_paschen * ((A * sq sigma_0) * x_max) = sq sigma_0 * ((A * sq sigma_paschen) * x_max) := by
      rw [← mul_assoc (sq sigma_paschen), ← mul_assoc (sq sigma_0), ← mul_assoc (sq sigma_paschen) A, mul_comm (sq sigma_paschen) A,
          mul_assoc A (sq sigma_paschen), mul_comm (sq sigma_paschen) (sq sigma_0), ← mul_assoc A (sq sigma_0), mul_comm A (sq sigma_0),
          mul_assoc (sq sigma_0) A]
    rw [h_num]
    exact (m94_mul_div_mul_left _ (mul_ne_zero two_ne_zero (ne_of_gt heps)) (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hs0_pos)))).symm

/-! ### Part 8: Resonant `LC` / Synchronous Buck High-to-Low Voltage Impedance Matching -/

/-- Capacitive reactance magnitude `Z_cap(w, C) = 1 / (w * C)`. -/
def m94_zCapReactance (w C : F) : F := (1 : F) / (w * C)

/-- Helper: Direct inductorless charge-sharing loss when `C_teng` at `V_high` dumps directly into an uncharged capacitor `C_bat`: loses
    fraction `C_bat / (C_teng + C_bat)` of `E_init`. -/
theorem m94_direct_cap_sharing_loss_identity
    {C_teng C_bat V_high : F} (hCt : (0 : F) < C_teng) (hCb : (0 : F) < C_bat) :
    let E_init := (C_teng * sq V_high) / 2; let V_final := (C_teng * V_high) / (C_teng + C_bat)
    let E_final := ((C_teng + C_bat) * sq V_final) / 2
    E_init - E_final = (C_bat / (C_teng + C_bat)) * E_init := by
  intro E_init V_final E_final
  have hsum : (0 : F) < C_teng + C_bat := add_pos hCt hCb
  have h_efinal : E_final = (C_teng / (C_teng + C_bat)) * E_init := by
    unfold E_final V_final E_init; rw [m94_sq_div _ (ne_of_gt hsum), m94_mul_div_assoc (C_teng + C_bat)]
    have h_c1 : ((C_teng + C_bat) * sq (C_teng * V_high)) / sq (C_teng + C_bat) = sq (C_teng * V_high) / (C_teng + C_bat) := by
      unfold sq; exact m94_mul_div_mul_left _ (ne_of_gt hsum) (ne_of_gt hsum)
    rw [h_c1, m94_sq_mul C_teng V_high, m94_div_div_eq_div_mul _ (ne_of_gt hsum) two_ne_zero,
        m94_div_mul_div_comm C_teng (C_teng + C_bat) (C_teng * sq V_high) 2 (ne_of_gt hsum) two_ne_zero]
    unfold sq; rw [mul_assoc C_teng C_teng]
  rw [h_efinal]
  calc E_init - (C_teng / (C_teng + C_bat)) * E_init
    _ = ((C_teng + C_bat) / (C_teng + C_bat)) * E_init -
          (C_teng / (C_teng + C_bat)) * E_init := by
        rw [m94_div_self (ne_of_gt hsum), one_mul]
    _ = (C_bat / (C_teng + C_bat)) * E_init := by rw [← sub_mul, m94_div_sub_div_same, add_comm C_teng C_bat, add_sub_cancel]

/-- **Flagship Theorem 8 (`invented_m94_step_down_inductive_buck_transformer_kiloohm_to_ohm_matching`)**: Matching mega-ohm
    high-voltage/microamp TENG pulses (`V_high`) to low-voltage CMOS battery rails (`0 < V_low < V_high`) via resonant `LC` / synchronous
    buck step-down conversion: 1. Resonant discharge `C_teng → L_ind` followed by freewheeling transfer `L_ind → C_bat_step` satisfies
    `C_teng * sq V_high = C_bat_step * sq V_low`, conserving `100%` of pulse energy, 2. Effective step capacitance `C_bat_step = C_teng *
    sq (V_high / V_low) > C_teng` multiplies delivered low-voltage charge `Q_low = C_bat_step * V_low = (V_high / V_low) * Q_high >
    Q_high`, 3. Matched impedance steps down quadratically from mega-ohms to ohms: `Z_cap(w, C_bat_step) / Z_cap(w, C_teng) = sq (V_low /
    V_high) < 1`! -/
theorem invented_m94_step_down_inductive_buck_transformer_kiloohm_to_ohm_matching
    {C_teng L_ind I_peak V_high V_low w : F} (hCt : (0 : F) < C_teng) (hVlow : (0 : F) < V_low) (hVlt : V_low < V_high) (hw : (0 : F) < w)
    (h_stage1 : (C_teng * sq V_high) / 2 = (L_ind * sq I_peak) / 2) :
    let C_bat_step := C_teng * sq (V_high / V_low); let Q_high := C_teng * V_high; let Q_low := C_bat_step * V_low
    C_teng * sq V_high = C_bat_step * sq V_low ∧ (L_ind * sq I_peak) / 2 = (C_bat_step * sq V_low) / 2 ∧ C_teng < C_bat_step ∧
    Q_low = (V_high / V_low) * Q_high ∧ Q_high < Q_low ∧
    m94_zCapReactance w C_bat_step / m94_zCapReactance w C_teng = sq (V_low / V_high) ∧
    m94_zCapReactance w C_bat_step / m94_zCapReactance w C_teng < 1 := by
  intro C_bat_step Q_high Q_low
  have hVhigh : (0 : F) < V_high := OrderedField.lt_trans hVlow hVlt
  have hN_gt1 : (1 : F) < V_high / V_low := by
    have h1 := mul_lt_mul_of_pos_right hVlt (inv_pos hVlow)
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, m94_div_self (ne_of_gt hVlow)] at h1; exact h1
  have hN_pos : (0 : F) < V_high / V_low := OrderedField.lt_trans m94_one_pos hN_gt1
  have h_energy_eq : C_teng * sq V_high = C_bat_step * sq V_low := by
    unfold C_bat_step
    rw [m94_sq_div V_high (ne_of_gt hVlow), mul_assoc C_teng, div_mul_cancel (sq V_high) (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hVlow)))]
  have h_stage2 : (L_ind * sq I_peak) / 2 = (C_bat_step * sq V_low) / 2 := by rw [← h_stage1, h_energy_eq]
  have h_sqN_gt1 : (1 : F) < sq (V_high / V_low) := by
    unfold sq
    have h1 := mul_lt_mul_of_pos_right hN_gt1 m94_one_pos
    rw [mul_one] at h1; exact OrderedField.lt_trans h1 (mul_lt_mul_of_pos_left hN_gt1 hN_pos)
  have h_c_lt : C_teng < C_bat_step := by
    unfold C_bat_step
    have h1 := mul_lt_mul_of_pos_left h_sqN_gt1 hCt
    rw [mul_one] at h1; exact h1
  have h_q_eq : Q_low = (V_high / V_low) * Q_high := by
    unfold Q_low Q_high C_bat_step sq
    rw [← mul_assoc C_teng (V_high / V_low), mul_assoc (C_teng * (V_high / V_low)), div_mul_cancel V_high (ne_of_gt hVlow),
        mul_comm C_teng (V_high / V_low), mul_assoc]
  have h_q_lt : Q_high < Q_low := by
    rw [h_q_eq]
    have h1 := mul_lt_mul_of_pos_right hN_gt1 (OrderedField.mul_pos hCt hVhigh)
    rw [one_mul] at h1; exact h1
  have h_z_ratio : m94_zCapReactance w C_bat_step / m94_zCapReactance w C_teng = sq (V_low / V_high) := by
    unfold m94_zCapReactance C_bat_step
    have hwCt : (0 : F) < w * C_teng := OrderedField.mul_pos hw hCt
    have hsqN_pos : (0 : F) < sq (V_high / V_low) := sq_pos_of_ne_zero (ne_of_gt hN_pos)
    have h_inv1 : inv (1 : F) = 1 := by
      have h : (1 : F) * inv (1 : F) = 1 := mul_inv_cancel (ne_of_gt m94_one_pos)
      rw [one_mul] at h; exact h
    rw [m94_div_div_eq_mul_div _ (ne_of_gt m94_one_pos) (ne_of_gt hwCt), div_eq_mul_inv _ 1, h_inv1, mul_one,
        m94_div_mul_eq_mul_div (1 : F) (w * (C_teng * sq (V_high / V_low))) (w * C_teng), one_mul, ← mul_assoc w C_teng]
    have h_c : (w * C_teng) / ((w * C_teng) * sq (V_high / V_low)) = (1 : F) / sq (V_high / V_low) := by
      calc (w * C_teng) / ((w * C_teng) * sq (V_high / V_low))
        _ = ((w * C_teng) * 1) / ((w * C_teng) * sq (V_high / V_low)) := congrArg (fun z => z / _) (mul_one (w * C_teng)).symm
        _ = (1 : F) / sq (V_high / V_low) := m94_mul_div_mul_left 1 (ne_of_gt hsqN_pos) (ne_of_gt hwCt)
    rw [h_c, m94_sq_div V_high (ne_of_gt hVlow),
        m94_div_div_eq_mul_div (1 : F) (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hVhigh))) (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hVlow))),
        one_mul, ← m94_sq_div V_low (ne_of_gt hVhigh)]
  have h_z_lt1 : m94_zCapReactance w C_bat_step / m94_zCapReactance w C_teng < 1 := by
    rw [h_z_ratio]
    have hM_lt1 : V_low / V_high < 1 := by
      have h1 := mul_lt_mul_of_pos_right hVlt (inv_pos hVhigh)
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, m94_div_self (ne_of_gt hVhigh)] at h1; exact h1
    unfold sq
    have h1 := mul_lt_mul_of_pos_left hM_lt1 (div_pos hVlow hVhigh)
    rw [mul_one] at h1; exact OrderedField.lt_trans h1 hM_lt1
  exact ⟨h_energy_eq, h_stage2, h_c_lt, h_q_eq, h_q_lt, h_z_ratio, h_z_lt1⟩

/-! ### Part 9: Freestanding Sliding-Grating `N_seg`-Segment Frequency & Power Multiplication -/

/-- Helper: Constant finite sum `finSum N (fun _ => c) = m94_natCastF N * c`. -/
theorem m94_finSum_const (N : Nat) (c : F) :
    finSum N (fun _ => c) = m94_natCastF N * c := by
  induction N with
  | zero => exact (zero_mul c).symm
  | succ m ih =>
    show finSum m (fun _ => c) + c = (m94_natCastF m + 1) * c
    rw [ih, add_mul, one_mul]

/-- **Flagship Theorem 9 (`invented_m94_freestanding_sliding_grating_n_segment_frequency_multiplication`)**: In an `N_seg`-segment
    freestanding sliding-grating TENG (`N_seg = n_extra + 2 ≥ 2`) traversing a single mechanical stroke of duration `T_stroke > 0`
    (`f_mech = 1 / T_stroke`): 1. Electrical charge-pumping frequency multiplies by `N_seg`: `f_elec = N_seg * f_mech > f_mech`, 2. Total
    charge `finSum N_seg (fun _ => Q_seg) = N_seg * Q_seg` and total harvested stroke energy `finSum N_seg (fun _ => E_seg) = N_seg *
    E_seg`, 3. Time-averaged output power `P_grating = (finSum N_seg (fun _ => E_seg)) / T_stroke` equals `N_seg * P_single` and strictly
    exceeds `P_single` for `E_seg > 0`! -/
theorem invented_m94_freestanding_sliding_grating_n_segment_frequency_multiplication
    (n_extra : Nat) {Q_seg E_seg T_stroke : F} (hE : (0 : F) < E_seg) (hT : (0 : F) < T_stroke) :
    let N_seg := n_extra + 2; let f_mech := (1 : F) / T_stroke
    let f_elec := m94_natCastF N_seg * f_mech; let P_single := E_seg / T_stroke
    let P_grating := finSum N_seg (fun _ => E_seg) / T_stroke
    (1 : F) < m94_natCastF N_seg ∧ f_mech < f_elec ∧ finSum N_seg (fun _ => Q_seg) = m94_natCastF N_seg * Q_seg ∧
    finSum N_seg (fun _ => E_seg) = m94_natCastF N_seg * E_seg ∧ P_grating = m94_natCastF N_seg * P_single ∧ P_single < P_grating := by
  intro N_seg f_mech f_elec P_single P_grating
  have hN_gt1 : (1 : F) < m94_natCastF N_seg := by
    show (1 : F) < (m94_natCastF n_extra + 1) + 1
    have h_p : (0 : F) < m94_natCastF n_extra + 1 := add_pos_of_nonneg_of_pos (m94_natCastF_nonneg n_extra) m94_one_pos
    have h1 : (1 : F) + (0 : F) < (1 : F) + (m94_natCastF n_extra + 1) := OrderedField.add_lt_add_left h_p 1
    rw [add_zero, add_comm (1 : F)] at h1; exact h1
  have hf_lt : f_mech < f_elec := by
    unfold f_elec
    have h1 := mul_lt_mul_of_pos_right hN_gt1 (div_pos m94_one_pos hT)
    rw [one_mul] at h1; exact h1
  have hE_sum := m94_finSum_const N_seg E_seg
  have hP_eq : P_grating = m94_natCastF N_seg * P_single := by unfold P_grating P_single; rw [hE_sum, m94_mul_div_assoc]
  have hP_lt : P_single < P_grating := by
    rw [hP_eq]
    have h1 := mul_lt_mul_of_pos_right hN_gt1 (div_pos hE hT)
    rw [one_mul] at h1; exact h1
  exact ⟨hN_gt1, hf_lt, m94_finSum_const N_seg Q_seg, hE_sum, hP_eq, hP_lt⟩

/-! ### Part 10: Non-Ideal Switch ESR, Leakage & Clausius Second-Law Universe Entropy Positivity -/

/-- Step electrical Joule dissipation in TENG switch on-resistance `R_sw`, buck inductor ESR `R_L`, and dielectric/air leakage conductance
    `G_leak` over step `dt`. -/
def m94_qDissTengStep (dt R_sw I_sw R_L I_L G_leak V_gap : F) : F := dt * (R_sw * sq I_sw + R_L * sq I_L + G_leak * sq V_gap)

/-- Helper: Exact Clausius universe entropy decomposition over any `OrderedField F`: `dSUniverseStep = Q_diss / T_ln + ((dt * G_th) * sq
    (T_ln - T_amb)) / (T_ln * T_amb)`. -/
theorem m94_clausius_universe_entropy_identity
    {C_th T0 T1 T_ln dt G_th T_amb Q_diss : F} (hTln : T_ln ≠ 0) (hTamb : T_amb ≠ 0)
    (h_evol : C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_ln - T_amb))) :
    dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb =
      (Q_diss / T_ln) + (((dt * G_th) * sq (T_ln - T_amb)) / (T_ln * T_amb)) := by
  unfold dSUniverseStep dSDeviceStep; rw [h_evol, ← m94_div_sub_div_same Q_diss (dt * (G_th * (T_ln - T_amb))) T_ln]
  let Q_sink := dt * (G_th * (T_ln - T_amb))
  change (Q_diss / T_ln - Q_sink / T_ln) + Q_sink / T_amb = _
  rw [sub_eq_add_neg (Q_diss / T_ln), add_assoc (Q_diss / T_ln), add_comm (-(Q_sink / T_ln)) (Q_sink / T_amb),
      ← sub_eq_add_neg (Q_sink / T_amb), ← m94_mul_div_mul_left Q_sink hTamb hTln, ← m94_mul_div_mul_right Q_sink hTln hTamb,
      m94_div_sub_div_same, mul_comm T_ln Q_sink, ← mul_sub Q_sink T_ln T_amb]
  unfold Q_sink sq; rw [← mul_assoc dt G_th, mul_assoc (dt * G_th)]

/-- **Flagship Theorem 10 (`invented_m94_teng_switch_esr_clausius_second_law_entropy_positivity`)**: For any real switched TENG with
    switch ESR `R_sw ≥ 0`, inductor ESR `R_L ≥ 0`, leakage conductance `G_leak ≥ 0`, Fourier sink `G_th ≥ 0`, `dt ≥ 0`, `T_ln > 0`, and
    `T_amb > 0`: 1. Exact First-Law electro-thermal step balance holds (`ΔU_th + Q_sink = Q_diss`), 2. Joule loss `0 ≤ Q_diss` and
    Clausius universe entropy production `0 ≤ ΔS_univ`, 3. Whenever a non-zero discharge pulse traverses positive switch resistance (`dt >
    0`, `R_sw > 0`, `I_sw ≠ 0`), strict universe entropy positivity `0 < ΔS_univ` holds! -/
theorem invented_m94_teng_switch_esr_clausius_second_law_entropy_positivity
    {C_th T0 T1 T_ln dt G_th T_amb R_sw I_sw R_L I_L G_leak V_gap : F} (hdt : (0 : F) ≤ dt) (hGth : (0 : F) ≤ G_th)
    (hRsw : (0 : F) ≤ R_sw) (hRL : (0 : F) ≤ R_L) (hGleak : (0 : F) ≤ G_leak) (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb)
    (h_evol : C_th * (T1 - T0) = m94_qDissTengStep dt R_sw I_sw R_L I_L G_leak V_gap - dt * (G_th * (T_ln - T_amb))) :
    let Q_diss := m94_qDissTengStep dt R_sw I_sw R_L I_L G_leak V_gap
    (uThermal C_th T1 T_amb - uThermal C_th T0 T_amb) + qSinkStep dt G_th T_ln T_amb = Q_diss ∧ (0 : F) ≤ Q_diss ∧
    (0 : F) ≤ dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb ∧ ((0 : F) < dt → (0 : F) < R_sw → I_sw ≠ 0 →
      (0 : F) < dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb) := by
  intro Q_diss
  have hQ_nn : (0 : F) ≤ Q_diss := mul_nonneg hdt (add_nonneg
      (add_nonneg (mul_nonneg hRsw (sq_nonneg I_sw)) (mul_nonneg hRL (sq_nonneg I_L))) (mul_nonneg hGleak (sq_nonneg V_gap)))
  have h_clausius := m94_clausius_universe_entropy_identity (ne_of_gt hTln) (ne_of_gt hTamb) h_evol
  have h_four_nn : (0 : F) ≤ (((dt * G_th) * sq (T_ln - T_amb)) / (T_ln * T_amb)) :=
    m94_div_nonneg (mul_nonneg (mul_nonneg hdt hGth) (sq_nonneg _)) (OrderedField.mul_pos hTln hTamb)
  refine ⟨electrothermal_step_energy_balance h_evol, hQ_nn, ?_, ?_⟩
  · rw [h_clausius]; exact add_nonneg (m94_div_nonneg hQ_nn hTln) h_four_nn
  · intro hdt_p hRsw_p hI_ne
    rw [h_clausius]
    have h_tot_p : (0 : F) < R_sw * sq I_sw + R_L * sq I_L + G_leak * sq V_gap := by
      rw [add_assoc]; exact add_pos_of_pos_of_nonneg (OrderedField.mul_pos hRsw_p (sq_pos_of_ne_zero hI_ne))
        (add_nonneg (mul_nonneg hRL (sq_nonneg I_L)) (mul_nonneg hGleak (sq_nonneg V_gap)))
    exact add_pos_of_pos_of_nonneg (div_pos (OrderedField.mul_pos hdt_p h_tot_p) hTln) h_four_nn

/-! ### Part 11: Raindrop Water-PTFE Interfacial-Switch Droplet Electricity Generator (`DEG`) -/

/-- Unbridged (`OFF`) top-wire parasitic capacitance `C_off = (eps_0 * A_drop) / (d_eff + d_air)`. -/
def m94_cDropOff (d_eff d_air A_drop eps_0 : F) : F := (eps_0 * A_drop) / (d_eff + d_air)
/-- Bridged (`ON`) EDL + PTFE capacitance `C_on = (eps_0 * A_drop) / d_eff`. -/
def m94_cDropOn (d_eff A_drop eps_0 : F) : F := (eps_0 * A_drop) / d_eff
/-- Pre-contact electrostatic induced charge `Q_off = (A_drop * sigma_ptfe * d_eff) / (d_eff + d_air)`. -/
def m94_qDropOff (d_eff d_air A_drop sigma_ptfe : F) : F := ((A_drop * sigma_ptfe) * d_eff) / (d_eff + d_air)
/-- Instantaneous interfacial-switch surge voltage `V_surge = ((sigma_ptfe * d_eff) / eps_0) * (d_air / (d_eff + d_air))`. -/
def m94_vDropSurge (d_eff d_air eps_0 sigma_ptfe : F) : F := ((sigma_ptfe * d_eff) / eps_0) * (d_air / (d_eff + d_air))
/-- Single-raindrop bridged capacitive impulse energy `E_impulse = (C_on * sq V_surge) / 2`. -/
def m94_eDropImpulse (d_eff d_air A_drop eps_0 sigma_ptfe : F) : F :=
  (m94_cDropOn d_eff A_drop eps_0 * sq (m94_vDropSurge d_eff d_air eps_0 sigma_ptfe)) / 2

/-- **Flagship Theorem 11 (`invented_m94_bipolar_raindrop_water_ptfe_interfacial_switch_impulse_harvest`)**: When a falling raindrop
    spreads across area `A_drop > 0` on pre-charged PTFE (`d_eff > 0`, `sigma_ptfe ≠ 0`) and bridges the air gap `d_air > 0` to the top
    electrode over `dt_spread > 0`: 1. Effective capacitance switches instantaneously by `C_on / C_off = (d_eff + d_air) / d_eff > 1`, 2.
    Bridged terminal voltage jumps to `V_surge = (A_drop * sigma_ptfe - Q_off) / C_on` (`sq V_surge > 0`), 3. Bridged impulse charge
    transfer `ΔQ_impulse = (d_air / d_eff) * Q_off`, 4. Impulse energy amplifies unbridged electrostatic baseline `E_off = sq Q_off / (2 *
    C_on)` by `E_impulse / E_off = sq (C_on / C_off - 1) = sq (d_air / d_eff)` with `E_impulse / dt_spread > 0`! -/
theorem invented_m94_bipolar_raindrop_water_ptfe_interfacial_switch_impulse_harvest
    {d_eff d_air A_drop eps_0 sigma_ptfe dt_spread : F} (hdeff : (0 : F) < d_eff) (hdair : (0 : F) < d_air)
    (hA : (0 : F) < A_drop) (heps : (0 : F) < eps_0) (hsigma : sigma_ptfe ≠ 0) (hdt : (0 : F) < dt_spread) :
    let C_off := m94_cDropOff d_eff d_air A_drop eps_0; let C_on := m94_cDropOn d_eff A_drop eps_0
    let Q_off := m94_qDropOff d_eff d_air A_drop sigma_ptfe; let V_surge := m94_vDropSurge d_eff d_air eps_0 sigma_ptfe
    let E_impulse := m94_eDropImpulse d_eff d_air A_drop eps_0 sigma_ptfe; let E_off := sq Q_off / ((2 : F) * C_on)
    C_on / C_off = (d_eff + d_air) / d_eff ∧ (1 : F) < C_on / C_off ∧ V_surge = (A_drop * sigma_ptfe - Q_off) / C_on ∧
    (0 : F) < sq V_surge ∧ A_drop * sigma_ptfe - Q_off = (d_air / d_eff) * Q_off ∧ E_impulse / E_off = sq (C_on / C_off - 1) ∧
    (0 : F) < E_impulse / dt_spread := by
  intro C_off C_on Q_off V_surge E_impulse E_off
  have hdsum : (0 : F) < d_eff + d_air := add_pos hdeff hdair; have hepsA : (0 : F) < eps_0 * A_drop := OrderedField.mul_pos heps hA
  have hCon_pos : (0 : F) < C_on := div_pos hepsA hdeff
  have h_c_ratio : C_on / C_off = (d_eff + d_air) / d_eff := by
    unfold C_on C_off m94_cDropOn m94_cDropOff
    rw [m94_div_div_eq_mul_div _ (ne_of_gt hepsA) (ne_of_gt hdsum), m94_div_mul_eq_mul_div (eps_0 * A_drop) d_eff (d_eff + d_air),
        m94_div_div_eq_div_mul _ (ne_of_gt hdeff) (ne_of_gt hepsA), mul_comm d_eff (eps_0 * A_drop),
        m94_mul_div_mul_left (d_eff + d_air) (ne_of_gt hdeff) (ne_of_gt hepsA)]
  have h_c_gt1 : (1 : F) < C_on / C_off := by
    rw [h_c_ratio]
    have h0 : d_eff + (0 : F) < d_eff + d_air := OrderedField.add_lt_add_left hdair d_eff
    rw [add_zero] at h0
    have h1 := mul_lt_mul_of_pos_right h0 (inv_pos hdeff)
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, m94_div_self (ne_of_gt hdeff)] at h1; exact h1
  have h_dq : A_drop * sigma_ptfe - Q_off = ((A_drop * sigma_ptfe) * d_air) / (d_eff + d_air) := by
    unfold Q_off m94_qDropOff
    calc A_drop * sigma_ptfe - ((A_drop * sigma_ptfe) * d_eff) / (d_eff + d_air)
      _ = ((A_drop * sigma_ptfe) * (d_eff + d_air)) / (d_eff + d_air) - ((A_drop * sigma_ptfe) * d_eff) / (d_eff + d_air) :=
          congrArg (fun z => z - _) (mul_div_cancel_right _ (ne_of_gt hdsum)).symm
      _ = ((A_drop * sigma_ptfe) * d_air) / (d_eff + d_air) := by
          rw [m94_div_sub_div_same, mul_add, add_comm ((A_drop * sigma_ptfe) * d_eff), add_comm ((A_drop * sigma_ptfe) * d_air),
              add_comm ((A_drop * sigma_ptfe) * d_eff), add_sub_cancel]
  have h_dq_mul : A_drop * sigma_ptfe - Q_off = (d_air / d_eff) * Q_off := by
    rw [h_dq]; unfold Q_off m94_qDropOff
    rw [m94_div_mul_div_comm d_air d_eff ((A_drop * sigma_ptfe) * d_eff) (d_eff + d_air) (ne_of_gt hdeff) (ne_of_gt hdsum),
        mul_comm d_eff (d_eff + d_air), mul_comm d_air ((A_drop * sigma_ptfe) * d_eff), mul_assoc (A_drop * sigma_ptfe) d_eff d_air,
        mul_comm d_eff d_air, ← mul_assoc (A_drop * sigma_ptfe) d_air d_eff,
        m94_mul_div_mul_right ((A_drop * sigma_ptfe) * d_air) (ne_of_gt hdsum) (ne_of_gt hdeff)]
  have h_vsurge_eq : V_surge = (A_drop * sigma_ptfe - Q_off) / C_on := by
    rw [h_dq]; unfold V_surge m94_vDropSurge C_on m94_cDropOn
    rw [m94_div_div_eq_mul_div _ (ne_of_gt hepsA) (ne_of_gt hdeff),
        m94_div_mul_eq_mul_div ((A_drop * sigma_ptfe) * d_air) (d_eff + d_air) d_eff,
        m94_div_div_eq_div_mul _ (ne_of_gt hdsum) (ne_of_gt hepsA),
        m94_div_mul_div_comm (sigma_ptfe * d_eff) eps_0 d_air (d_eff + d_air) (ne_of_gt heps) (ne_of_gt hdsum)]
    have h_num : ((A_drop * sigma_ptfe) * d_air) * d_eff = A_drop * ((sigma_ptfe * d_eff) * d_air) := by
      rw [mul_assoc (A_drop * sigma_ptfe) d_air d_eff, mul_comm d_air d_eff, mul_assoc A_drop sigma_ptfe (d_eff * d_air),
          ← mul_assoc sigma_ptfe d_eff d_air]
    have h_den : (d_eff + d_air) * (eps_0 * A_drop) = A_drop * (eps_0 * (d_eff + d_air)) := by
      rw [mul_comm eps_0 A_drop, ← mul_assoc (d_eff + d_air) A_drop eps_0, mul_comm (d_eff + d_air) A_drop,
          mul_assoc A_drop (d_eff + d_air) eps_0, mul_comm (d_eff + d_air) eps_0]
    rw [h_num, h_den, m94_mul_div_mul_left _ (mul_ne_zero (ne_of_gt heps) (ne_of_gt hdsum)) (ne_of_gt hA)]
  have h_vsurge_sq_pos : (0 : F) < sq V_surge := by
    apply sq_pos_of_ne_zero
    unfold V_surge m94_vDropSurge; rw [m94_div_mul_div_comm _ _ _ _ (ne_of_gt heps) (ne_of_gt hdsum), div_eq_mul_inv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsigma (ne_of_gt hdeff)) (ne_of_gt hdair))
      (m94_inv_ne_zero (mul_ne_zero (ne_of_gt heps) (ne_of_gt hdsum)))
  have h_e_imp_eq : E_impulse = sq (A_drop * sigma_ptfe - Q_off) / ((2 : F) * C_on) := by
    unfold E_impulse m94_eDropImpulse
    change (C_on * sq V_surge) / 2 = sq (A_drop * sigma_ptfe - Q_off) / ((2 : F) * C_on)
    rw [h_vsurge_eq, m94_sq_div _ (ne_of_gt hCon_pos), m94_mul_div_assoc C_on]
    have hc : (C_on * sq (A_drop * sigma_ptfe - Q_off)) / sq C_on = sq (A_drop * sigma_ptfe - Q_off) / C_on := by
      unfold sq; exact m94_mul_div_mul_left _ (ne_of_gt hCon_pos) (ne_of_gt hCon_pos)
    rw [hc, m94_div_div_eq_div_mul _ (ne_of_gt hCon_pos) two_ne_zero, mul_comm C_on 2]
  have h_e_ratio : E_impulse / E_off = sq (C_on / C_off - 1) := by
    unfold E_off; rw [h_e_imp_eq, h_dq_mul, m94_sq_mul (d_air / d_eff) Q_off]
    have hQoff_ne : Q_off ≠ 0 := by
      unfold Q_off m94_qDropOff; rw [div_eq_mul_inv]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hA) hsigma) (ne_of_gt hdeff)) (m94_inv_ne_zero (ne_of_gt hdsum))
    have h2Con_ne : (2 : F) * C_on ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hCon_pos)
    rw [m94_div_div_eq_mul_div _ (ne_of_gt (sq_pos_of_ne_zero hQoff_ne)) h2Con_ne,
        m94_div_mul_eq_mul_div _ ((2 : F) * C_on) ((2 : F) * C_on), mul_div_cancel_right _ h2Con_ne,
        mul_div_cancel_right (sq (d_air / d_eff)) (ne_of_gt (sq_pos_of_ne_zero hQoff_ne)), h_c_ratio]
    have hc_sub : (d_eff + d_air) / d_eff - 1 = d_air / d_eff := by
      calc (d_eff + d_air) / d_eff - 1
        _ = (d_eff + d_air) / d_eff - d_eff / d_eff :=
            congrArg (fun z => (d_eff + d_air) / d_eff - z) (m94_div_self (ne_of_gt hdeff)).symm
        _ = d_air / d_eff := by rw [m94_div_sub_div_same, add_comm d_eff d_air, add_sub_cancel]
    rw [hc_sub]
  have h_p_pos : (0 : F) < E_impulse / dt_spread := div_pos (div_pos (OrderedField.mul_pos hCon_pos h_vsurge_sq_pos) two_pos) hdt
  exact ⟨h_c_ratio, h_c_gt1, h_vsurge_eq, h_vsurge_sq_pos, h_dq_mul, h_e_ratio, h_p_pos⟩

/-! ### Part 12: Concrete `1 Hz` Footstep `100×` `V-Q` Boost, `0.5 Hz` Ocean-Wave & Raindrop Witness -/

def m94_five : F := (4 : F) + 1
def m94_seven : F := (4 : F) + 3
def m94_nine : F := m94_five + 4
def m94_ten : F := (2 : F) * m94_five
def m94_hundred : F := m94_ten * m94_ten
def m94_thousand : F := m94_ten * m94_hundred

/-- **Flagship Theorem 12 (`invented_m94_concrete_1hz_footstep_100x_vq_boost_and_ocean_wave_witness`)**: Concrete rational SI engineering
    witness over any `OrderedField F`: 1. **`1 Hz` Footstep Contact-Separation TENG** (`d_0 = 100 μm = 10^{-4} m`, `x_max = 10 mm =
    10^{-2} m`, `sigma_T = 9 μC/m²`, `eps_0 = 9 × 10^{-12} F/m`): - Exact stroke-to-dielectric ratio `x_max / d_0 = 100`, - Open-circuit
    voltage `V_oc(x_max) = 10,000 V > 1,000 V` (kilovolts from zero-conductivity plastic!), - Switched `V-Q` energy boost `E_max_VQ /
    E_unswitched_cap = 101 > 100` (`> 100×` gain per footstep!), 2. **`0.5 Hz` Sub-Hertz Ocean-Wave TENG vs. `1 T` NdFeB Electromagnetic
    Coil (`EMG`)** (`w_wave = 22 / 7 rad/s`, `A = 1 m²`, `x_wave = 0.1 m`, `sigma_wave = 90 μC/m²`, `B = 1 T`, `L = 10 m`, `R_eff = 1 Ω`):
    - `0 < w_wave < w_cross` and `P_EMG(w_wave) < P_TENG(w_wave)` (`~4.94 W` vs `22.5 W`!), 3. **Single-Raindrop Water-PTFE `DEG` Pulse**
    (`d_eff = 10 μm`, `d_air = 1 mm`, `sigma_ptfe = 180 μC/m²`): - Interfacial capacitance switching jump `C_on / C_off = 101` and
    `V_surge = 20,000 / 101 V > 100 V`! -/
theorem invented_m94_concrete_1hz_footstep_100x_vq_boost_and_ocean_wave_witness :
    let eps_0 := m94_nine / sq (sq m94_thousand); let d_0 := (1 : F) / (m94_ten * m94_thousand)
    let x_foot := (1 : F) / m94_hundred; let A_foot := (1 : F) / m94_hundred
    let sigma_foot := m94_nine / sq m94_thousand; let pi_val := ((2 : F) * (m94_ten + 1)) / m94_seven
    let w_wave := pi_val; let x_wave := (1 : F) / m94_ten
    let sigma_wave := m94_nine / (m94_hundred * m94_thousand); let d_eff_drop := (1 : F) / (m94_hundred * m94_thousand)
    let d_air_drop := (1 : F) / m94_thousand; let sigma_drop := ((2 : F) * m94_nine) / (m94_hundred * m94_thousand)
    x_foot / d_0 = m94_hundred ∧ m94_vOcTeng sigma_foot eps_0 x_foot = m94_ten * m94_thousand ∧
    m94_thousand < m94_vOcTeng sigma_foot eps_0 x_foot ∧
    m94_eMaxVQ A_foot eps_0 sigma_foot x_foot / m94_eUnswitchedCap d_0 A_foot eps_0 sigma_foot x_foot = m94_hundred + 1 ∧
    m94_hundred < m94_eMaxVQ A_foot eps_0 sigma_foot x_foot / m94_eUnswitchedCap d_0 A_foot eps_0 sigma_foot x_foot ∧ (0 : F) < w_wave ∧
    w_wave < m94_wCrossoverTengEmg 1 eps_0 sigma_wave 1 m94_ten 1 x_wave pi_val ∧
    m94_pEmgAvg 1 m94_ten 1 x_wave w_wave < m94_pTengAvg 1 eps_0 sigma_wave x_wave pi_val w_wave ∧
    m94_cDropOn d_eff_drop A_foot eps_0 / m94_cDropOff d_eff_drop d_air_drop A_foot eps_0 = m94_hundred + 1 ∧
    m94_hundred < m94_vDropSurge d_eff_drop d_air_drop eps_0 sigma_drop := by
  intro eps_0 d_0 x_foot A_foot sigma_foot pi_val w_wave x_wave sigma_wave d_eff_drop d_air_drop sigma_drop
  have h5 : (0 : F) < m94_five := add_pos four_pos m94_one_pos; have h7 : (0 : F) < m94_seven := add_pos four_pos three_pos
  have h9 : (0 : F) < m94_nine := add_pos h5 four_pos; have h10 : (0 : F) < m94_ten := OrderedField.mul_pos two_pos h5
  have h100 : (0 : F) < m94_hundred := OrderedField.mul_pos h10 h10; have h1000 : (0 : F) < m94_thousand := OrderedField.mul_pos h10 h100
  have he5 : (0 : F) < m94_hundred * m94_thousand := OrderedField.mul_pos h100 h1000
  have hsqe5 : (0 : F) < sq (m94_hundred * m94_thousand) := sq_pos_of_ne_zero (ne_of_gt he5)
  have hsq1000 : (0 : F) < sq m94_thousand := sq_pos_of_ne_zero (ne_of_gt h1000)
  have h4_1000 : (0 : F) < sq (sq m94_thousand) := sq_pos_of_ne_zero (ne_of_gt hsq1000); have heps : (0 : F) < eps_0 := div_pos h9 h4_1000
  have hd0 : (0 : F) < d_0 := div_pos m94_one_pos (OrderedField.mul_pos h10 h1000)
  have hxfoot : (0 : F) < x_foot := div_pos m94_one_pos h100; have hAfoot : (0 : F) < A_foot := div_pos m94_one_pos h100
  have hsfoot : (0 : F) < sigma_foot := div_pos h9 hsq1000; have h11 : (0 : F) < m94_ten + 1 := add_pos h10 m94_one_pos
  have hpi : (0 : F) < pi_val := div_pos (OrderedField.mul_pos two_pos h11) h7; have hxwave : (0 : F) < x_wave := div_pos m94_one_pos h10
  have hswave : (0 : F) < sigma_wave := div_pos h9 he5; have hdeff : (0 : F) < d_eff_drop := div_pos m94_one_pos he5
  have hdair : (0 : F) < d_air_drop := div_pos m94_one_pos h1000
  have h_div1 : ∀ u : F, u / (1 : F) = u := fun u => by
    have h := mul_div_cancel_left u (ne_of_gt m94_one_pos); rw [one_mul] at h; exact h
  have h_e12 : sq (sq (m94_thousand (F := F))) = m94_hundred * sq (m94_hundred * m94_thousand) := by
    have h_e6 : sq (m94_thousand (F := F)) = m94_ten * (m94_hundred * m94_thousand) :=
      mul_assoc (m94_ten (F := F)) m94_hundred m94_thousand
    rw [h_e6, m94_sq_mul (m94_ten (F := F)) (m94_hundred * m94_thousand)]; rfl
  have h_xf_d0 : x_foot / d_0 = m94_hundred := by
    unfold x_foot d_0; rw [m94_div_div_eq_mul_div _ (ne_of_gt m94_one_pos) (ne_of_gt (OrderedField.mul_pos h10 h1000)), h_div1,
        m94_div_mul_eq_mul_div (1 : F) m94_hundred, one_mul]
    unfold m94_thousand; rw [← mul_assoc m94_ten m94_ten m94_hundred]; exact mul_div_cancel_right m94_hundred (ne_of_gt h100)
  have h_voc_foot : m94_vOcTeng sigma_foot eps_0 x_foot = m94_ten * m94_thousand := by
    unfold m94_vOcTeng sigma_foot eps_0 x_foot
    rw [m94_div_mul_div_comm m94_nine (sq m94_thousand) (1 : F) m94_hundred (ne_of_gt hsq1000) (ne_of_gt h100), mul_one,
        m94_div_div_eq_mul_div _ (ne_of_gt h9) (ne_of_gt h4_1000),
        m94_div_mul_eq_mul_div m94_nine (sq m94_thousand * m94_hundred) (sq (sq m94_thousand)),
        m94_div_div_eq_div_mul _ (ne_of_gt (OrderedField.mul_pos hsq1000 h100)) (ne_of_gt h9),
        mul_comm (sq m94_thousand * m94_hundred) m94_nine,
        m94_mul_div_mul_left _ (ne_of_gt (OrderedField.mul_pos hsq1000 h100)) (ne_of_gt h9)]
    unfold sq
    have h_split_1000 : (m94_thousand : F) * m94_thousand = (m94_ten * m94_thousand) * m94_hundred := by
      show (m94_thousand : F) * (m94_ten * m94_hundred) = (m94_ten * m94_thousand) * m94_hundred
      rw [← mul_assoc (m94_thousand : F) m94_ten m94_hundred, mul_comm (m94_thousand : F) m94_ten]
    rw [m94_mul_div_mul_left _ (ne_of_gt h100) (mul_ne_zero (ne_of_gt h1000) (ne_of_gt h1000)), h_split_1000,
        mul_div_cancel_right _ (ne_of_gt h100)]
  have h1_lt_10 : (1 : F) < m94_ten := by
    have h5_gt1 : (1 : F) < m94_five := by
      unfold m94_five
      have h0 : (1 : F) + (0 : F) < (1 : F) + 4 := OrderedField.add_lt_add_left four_pos 1
      rw [add_zero, add_comm (1 : F) 4] at h0; exact h0
    unfold m94_ten
    show (1 : F) < ((1 : F) + 1) * m94_five
    rw [add_mul, one_mul]
    have h1 : (1 : F) + (0 : F) < (1 : F) + m94_five := OrderedField.add_lt_add_left h5 1
    rw [add_zero] at h1
    have h2 : m94_five + (1 : F) < m94_five + m94_five := OrderedField.add_lt_add_left h5_gt1 m94_five
    rw [add_comm m94_five 1] at h2; exact OrderedField.lt_trans h1 h2
  have h_voc_gt : m94_thousand < m94_vOcTeng sigma_foot eps_0 x_foot := by
    rw [h_voc_foot]
    have h1 := mul_lt_mul_of_pos_right h1_lt_10 h1000
    rw [one_mul] at h1; exact h1
  have h_gain_eq : m94_eMaxVQ A_foot eps_0 sigma_foot x_foot / m94_eUnswitchedCap d_0 A_foot eps_0 sigma_foot x_foot =
        m94_hundred + 1 := by
    have h_m4 := invented_m94_maximized_v_q_instantaneous_switch_rectangular_cycle_unbounded_gain
      (d_0 := d_0) (A := A_foot) (eps_0 := eps_0) (sigma_T := sigma_foot)
      (x_max := x_foot) (Q_m := 0) hd0 hAfoot heps (ne_of_gt hsfoot) hxfoot
    rw [h_m4.2.2.2.2.2.2.1, ← m94_div_add_div_same, m94_div_self (ne_of_gt hd0), h_xf_d0, add_comm (1 : F) m94_hundred]
  have h_gain_gt : m94_hundred < m94_eMaxVQ A_foot eps_0 sigma_foot x_foot / m94_eUnswitchedCap d_0 A_foot eps_0 sigma_foot x_foot := by
    rw [h_gain_eq]
    have h0 : m94_hundred + (0 : F) < m94_hundred + (1 : F) := OrderedField.add_lt_add_left m94_one_pos m94_hundred
    rw [add_zero] at h0; exact h0
  have h_ec_wave : m94_eMaxVQ 1 eps_0 sigma_wave x_wave = m94_nine * m94_five := by
    unfold m94_eMaxVQ sigma_wave eps_0 x_wave
    let u5 : F := m94_hundred * m94_thousand
    change (((1 : F) * sq (m94_nine / u5)) * ((1 : F) / m94_ten)) / ((2 : F) * (m94_nine / sq (sq m94_thousand))) = m94_nine * m94_five
    rw [one_mul, h_e12, m94_sq_div m94_nine (ne_of_gt he5),
        m94_div_mul_div_comm (sq m94_nine) (sq u5) (1 : F) m94_ten (ne_of_gt hsqe5) (ne_of_gt h10), mul_one,
        m94_mul_div_assoc (2 : F) m94_nine (m94_hundred * sq u5),
        m94_div_div_eq_mul_div _ (ne_of_gt (OrderedField.mul_pos two_pos h9)) (ne_of_gt (OrderedField.mul_pos h100 hsqe5)),
        m94_div_mul_eq_mul_div (sq m94_nine) (sq u5 * m94_ten) (m94_hundred * sq u5),
        m94_div_div_eq_div_mul _ (ne_of_gt (OrderedField.mul_pos hsqe5 h10)) (ne_of_gt (OrderedField.mul_pos two_pos h9))]
    have h_num_f : sq m94_nine * (m94_hundred * sq u5) = ((m94_nine * m94_five) * ((2 : F) * m94_nine)) * (sq u5 * m94_ten) := by
      unfold sq m94_hundred
      calc (m94_nine * m94_nine) * ((m94_ten * m94_ten) * (u5 * u5))
        _ = ((m94_nine * m94_ten) * m94_nine) * ((u5 * u5) * m94_ten) := by
            rw [mul_assoc m94_ten m94_ten (u5 * u5), mul_comm m94_ten (u5 * u5), ← mul_assoc (m94_nine * m94_nine) m94_ten,
                mul_assoc m94_nine m94_nine m94_ten, mul_comm m94_nine m94_ten, ← mul_assoc m94_nine m94_ten m94_nine,
                mul_comm m94_nine m94_ten]
        _ = ((m94_nine * m94_five) * ((2 : F) * m94_nine)) * ((u5 * u5) * m94_ten) := by
            have h10_def : (m94_ten : F) = m94_five * (2 : F) := mul_comm (2 : F) m94_five
            rw [← mul_assoc (m94_nine * m94_five) (2 : F) m94_nine, mul_assoc m94_nine m94_five (2 : F), ← h10_def]
    rw [h_num_f, mul_comm (sq u5 * m94_ten) ((2 : F) * m94_nine), mul_assoc (m94_nine * m94_five) ((2 : F) * m94_nine) (sq u5 * m94_ten),
        mul_div_cancel_right (m94_nine * m94_five) (ne_of_gt (OrderedField.mul_pos (OrderedField.mul_pos two_pos h9) (OrderedField.mul_pos hsqe5 h10)))]
  have h_wcross_gt : w_wave < m94_wCrossoverTengEmg 1 eps_0 sigma_wave 1 m94_ten 1 x_wave pi_val := by
    unfold m94_wCrossoverTengEmg w_wave
    have hBLx1 : ((1 : F) * m94_ten) * x_wave = 1 := by unfold x_wave; rw [one_mul, mul_div_cancel_left 1 (ne_of_gt h10)]
    have hsq1 : sq (1 : F) = 1 := mul_one 1
    rw [h_ec_wave, mul_one, hBLx1, hsq1, mul_one]; unfold pi_val
    rw [m94_div_div_eq_mul_div _ (ne_of_gt (OrderedField.mul_pos two_pos h11)) (ne_of_gt h7)]
    apply (m94_div_lt_div_iff h7 (OrderedField.mul_pos two_pos h11)).mpr
    have h45 : m94_nine * m94_five = (4 : F) * m94_ten + m94_five := by
      unfold m94_nine m94_ten
      have h2m : (4 : F) * m94_five + (4 : F) * m94_five = (4 : F) * ((2 : F) * m94_five) := by
        show (4 : F) * m94_five + (4 : F) * m94_five = (4 : F) * (((1 : F) + 1) * m94_five)
        rw [add_mul, one_mul, mul_add]
      have hf55 : m94_five * m94_five = (4 : F) * m94_five + m94_five := by
        show ((4 : F) + 1) * m94_five = (4 : F) * m94_five + m94_five
        rw [add_mul, one_mul]
      calc (m94_five + 4) * m94_five
        _ = ((4 : F) * m94_five + m94_five) + (4 : F) * m94_five := by rw [add_mul, hf55]
        _ = ((4 : F) * m94_five + (4 : F) * m94_five) + m94_five := by
            rw [add_assoc ((4 : F) * m94_five) m94_five, add_comm m94_five, ← add_assoc]
        _ = (4 : F) * ((2 : F) * m94_five) + m94_five := by rw [h2m]
    have h22_lt_45 : (2 : F) * (m94_ten + 1) < m94_nine * m94_five := by
      apply lt_of_sub_pos
      have h4_2 : (4 : F) * m94_ten = (2 : F) * m94_ten + (2 : F) * m94_ten := add_mul 2 2 m94_ten
      have h5_2 : m94_five - (2 : F) = 3 := by
        show ((2 : F) + 2) + 1 - 2 = (2 : F) + 1
        rw [add_comm ((2 : F) + 2) 1, ← add_assoc 1 2 2, add_comm 1 2, add_sub_cancel]
      rw [h45, mul_add (2 : F) m94_ten 1, mul_one, ← sub_add_sub_comm, h4_2, add_sub_cancel, h5_2]
      exact add_pos (OrderedField.mul_pos two_pos h10) three_pos
    have h45_lt_49 : (m94_nine : F) * m94_five < m94_seven * m94_seven := by
      -- `(5 + 2) * (5 + 2) - (5 + 4) * 5 = 25 + 20 + 4 - (25 + 20) = 4 > 0`!
      have h7_52 : (m94_seven : F) = m94_five + 2 := by
        show (4 : F) + (((1 : F) + 1) + 1) = ((4 : F) + 1) + (1 + 1)
        rw [add_comm ((1 : F) + 1) 1, ← add_assoc (4 : F) 1 (1 + 1)]
      have h22_4 : (2 : F) * 2 = 4 := by show (2 : F) * ((1 : F) + 1) = (2 : F) + 2; rw [mul_add, mul_one]
      have h52 : m94_five * 2 + (2 : F) * m94_five = (4 : F) * m94_five := by rw [mul_comm m94_five 2]; exact (add_mul 2 2 m94_five).symm
      apply lt_of_sub_pos
      have h_diff4 : (m94_seven : F) * m94_seven - m94_nine * m94_five = 4 := by
        unfold m94_nine; rw [h7_52, add_mul m94_five 2 (m94_five + 2), mul_add m94_five m94_five 2, mul_add (2 : F) m94_five 2, h22_4,
            ← add_assoc (m94_five * m94_five + m94_five * 2) ((2 : F) * m94_five) 4,
            add_assoc (m94_five * m94_five) (m94_five * 2) ((2 : F) * m94_five), h52, add_mul m94_five 4 m94_five,
            add_comm (m94_five * m94_five + (4 : F) * m94_five) 4, add_sub_cancel]
      rw [h_diff4]; exact four_pos
    have h22_lt_49 := OrderedField.lt_trans h22_lt_45 h45_lt_49
    have hm1 := mul_lt_mul_of_pos_right h22_lt_45 (OrderedField.mul_pos two_pos h11)
    have hm2 := mul_lt_mul_of_pos_left h22_lt_49 (OrderedField.mul_pos h9 h5)
    rw [← mul_assoc (m94_nine * m94_five) m94_seven m94_seven] at hm2; exact OrderedField.lt_trans hm1 hm2
  have h_m6 := invented_m94_sub_hertz_ocean_wave_blue_energy_frequency_advantage_over_emg
    (A := 1) (eps_0 := eps_0) (sigma_T := sigma_wave) (B := 1) (L := m94_ten) (R_eff := 1)
    (x_max := x_wave) (pi_val := pi_val) (w := w_wave)
    m94_one_pos heps (ne_of_gt hswave) m94_one_pos h10 m94_one_pos hxwave hpi
  have h_p_wave_lt := (h_m6.2.2 hpi h_wcross_gt).1
  have h_air_eff : d_air_drop / d_eff_drop = m94_hundred := by
    unfold d_air_drop d_eff_drop
    rw [m94_div_div_eq_mul_div _ (ne_of_gt m94_one_pos) (ne_of_gt he5), h_div1, m94_div_mul_eq_mul_div (1 : F) m94_thousand, one_mul,
        mul_div_cancel_right m94_hundred (ne_of_gt h1000)]
  have h_drop_ratio : m94_cDropOn d_eff_drop A_foot eps_0 / m94_cDropOff d_eff_drop d_air_drop A_foot eps_0 = m94_hundred + 1 := by
    have h_m11 := invented_m94_bipolar_raindrop_water_ptfe_interfacial_switch_impulse_harvest
      (d_eff := d_eff_drop) (d_air := d_air_drop) (A_drop := A_foot) (eps_0 := eps_0) (sigma_ptfe := sigma_drop) (dt_spread := 1)
      hdeff hdair hAfoot heps (ne_of_gt (div_pos (OrderedField.mul_pos two_pos h9) he5)) m94_one_pos
    rw [h_m11.1, ← m94_div_add_div_same, m94_div_self (ne_of_gt hdeff), h_air_eff, add_comm (1 : F) m94_hundred]
  have h_vsurge_gt100 : m94_hundred < m94_vDropSurge d_eff_drop d_air_drop eps_0 sigma_drop := by
    unfold m94_vDropSurge
    have h_vptfe : (sigma_drop * d_eff_drop) / eps_0 = (2 : F) * m94_hundred := by
      unfold sigma_drop d_eff_drop eps_0
      let u5 : F := m94_hundred * m94_thousand
      change ((((2 : F) * m94_nine) / u5) * ((1 : F) / u5)) / (m94_nine / sq (sq m94_thousand)) = (2 : F) * m94_hundred
      rw [h_e12, m94_div_mul_div_comm ((2 : F) * m94_nine) u5 (1 : F) u5 (ne_of_gt he5) (ne_of_gt he5), mul_one,
          m94_div_div_eq_mul_div _ (ne_of_gt h9) (ne_of_gt (OrderedField.mul_pos h100 hsqe5)),
          m94_div_mul_eq_mul_div ((2 : F) * m94_nine) (u5 * u5) (m94_hundred * sq u5),
          m94_div_div_eq_div_mul _ (mul_ne_zero (ne_of_gt he5) (ne_of_gt he5)) (ne_of_gt h9)]
      unfold sq; rw [mul_comm (u5 * u5) m94_nine, mul_comm (2 : F) m94_nine, mul_assoc m94_nine (2 : F) (m94_hundred * (u5 * u5)),
          m94_mul_div_mul_left _ (mul_ne_zero (ne_of_gt he5) (ne_of_gt he5)) (ne_of_gt h9), ← mul_assoc (2 : F) m94_hundred (u5 * u5),
          mul_div_cancel_right ((2 : F) * m94_hundred) (mul_ne_zero (ne_of_gt he5) (ne_of_gt he5))]
    have h_air_frac : d_air_drop / (d_eff_drop + d_air_drop) = m94_hundred / (m94_hundred + 1) := by
      have h_air_100 : d_air_drop = m94_hundred * d_eff_drop := by rw [← h_air_eff, div_mul_cancel d_air_drop (ne_of_gt hdeff)]
      rw [h_air_100]
      have h_sum_d : d_eff_drop + m94_hundred * d_eff_drop = (m94_hundred + 1) * d_eff_drop := by rw [add_mul, one_mul, add_comm]
      rw [h_sum_d]; exact m94_mul_div_mul_right m94_hundred (ne_of_gt (add_pos h100 m94_one_pos)) (ne_of_gt hdeff)
    rw [h_vptfe, h_air_frac, m94_mul_div_assoc ((2 : F) * m94_hundred) m94_hundred]
    have h100_1 : m94_hundred = m94_hundred / (1 : F) := (h_div1 m94_hundred).symm
    calc m94_hundred
      _ = m94_hundred / (1 : F) := h100_1
      _ < (((2 : F) * m94_hundred) * m94_hundred) / (m94_hundred + 1) := by
          apply (m94_div_lt_div_iff m94_one_pos (add_pos h100 m94_one_pos)).mpr
          rw [mul_one, mul_comm m94_hundred (m94_hundred + 1)]
          have h10_lt_100 : (m94_ten : F) < m94_hundred := by
            unfold m94_hundred
            have h1 := mul_lt_mul_of_pos_right h1_lt_10 h10
            rw [one_mul] at h1; exact h1
          have h1_lt_100 : (1 : F) < m94_hundred := OrderedField.lt_trans h1_lt_10 h10_lt_100
          have h101_lt_200 : (m94_hundred : F) + 1 < (2 : F) * m94_hundred := by
            show (m94_hundred : F) + 1 < ((1 : F) + 1) * m94_hundred
            rw [add_mul, one_mul]; exact OrderedField.add_lt_add_left h1_lt_100 m94_hundred
          exact mul_lt_mul_of_pos_right h101_lt_200 h100
  exact ⟨h_xf_d0, h_voc_foot, h_voc_gt, h_gain_eq, h_gain_gt, hpi, h_wcross_gt, h_p_wave_lt, h_drop_ratio, h_vsurge_gt100⟩

end TriboelectricContactElectrificationDisplacementCurrentGeneratorModule
