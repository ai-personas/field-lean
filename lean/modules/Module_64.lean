/-! ## Module 64: Shattering the `300 K` Room-Temperature `k_B T_amb` Thermal Noise Floor on a Warm Workbench via Lossless Wave-Port / Capacitive-Feedback Cold Damping (`Init`-Only, Zero `Classical.choice`) -/

section SubThermalNoiseParametricColdDampingCoolingModule

variable {F : Type u} [OrderedField F]

/-! ### Constructive Finite-Ensemble Operators & Field Algebra Helpers (`m64_`-prefixed) -/

/-- Constructive finite probability ensemble over `Fin Omega` on any `OrderedField F`
    (zero measure-theory axioms, zero `Classical.choice`). -/
structure m64_EnsembleSpace (F : Type u) [OrderedField F] (Omega : Nat) where
  p       : Fin Omega → F
  nonneg  : ∀ s : Fin Omega, (0 : F) ≤ p s
  sum_one : finSum Omega p = 1

/-- Constructive finite-ensemble expectation operator `E[X] = ∑_{s < Omega} p(s) · X(s)`. -/
def m64_ensExpect {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) : F :=
  finSum Omega (fun s => p s * X s)

/-- Constructive natural-number power `a^K` over any `OrderedField F` for multi-step geometric cooling. -/
def m64_powF (a : F) : Nat → F
  | 0 => 1
  | k + 1 => m64_powF a k * a

/-- Uniform weight `p(s) = 1 / 4` for the constructive 4-point two-channel Rademacher Nyquist ensemble. -/
def m64_rademacherPairProb : Fin 4 → F :=
  fun _ => (1 : F) / 4

/-- First orthogonal Rademacher Nyquist noise channel `(+σ₁, +σ₁, -σ₁, -σ₁)` on `Fin 4`. -/
def m64_rademacherNoiseWarm (sigma1 : F) (s : Fin 4) : F :=
  if s.val = 0 then sigma1 else if s.val = 1 then sigma1 else -sigma1

/-- Second orthogonal Rademacher Nyquist noise channel `(+σ₂, -σ₂, +σ₂, -σ₂)` on `Fin 4`. -/
def m64_rademacherNoiseCold (sigma2 : F) (s : Fin 4) : F :=
  if s.val = 0 then sigma2 else if s.val = 2 then sigma2 else -sigma2

private theorem m64_two_mul (a : F) : (2 : F) * a = a + a := by
  show ((1 : F) + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m64_mul_two (a : F) : a * (2 : F) = a + a := by
  rw [mul_comm, m64_two_mul]

private theorem m64_four_eq_two_mul_two : (4 : F) = 2 * 2 := by
  show ((1 : F) + 1) + ((1 : F) + 1) = ((1 : F) + 1) * 2
  rw [add_mul, one_mul]
  rfl

private theorem m64_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, mul_comm b k]
  exact h

private theorem m64_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m64_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

theorem m64_one_div (a : F) : (1 : F) / a = inv a := by
  rw [div_eq_mul_inv, one_mul]

private theorem m64_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m64_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m64_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m64_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv b) c, ← mul_assoc]

private theorem m64_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply eq_of_mul_right_cancel (mul_ne_zero ha hb)
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel (mul_ne_zero ha hb)
    _ = 1 * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

private theorem m64_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, div_eq_mul_inv (a * c) (b * d),
      m64_inv_mul hb hd, mul_mul_mul_comm]

private theorem m64_div_div {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  rw [div_eq_mul_inv (a / b) c, div_eq_mul_inv a b, mul_assoc,
      ← m64_inv_mul hb hc, ← div_eq_mul_inv]

private theorem m64_mul_div_mul_left (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (c * a) / (c * b) = a / b := by
  rw [← m64_div_mul_div hc hb, m64_div_self hc, one_mul]

private theorem m64_mul_div_mul_right (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  rw [← m64_div_mul_div hb hc, m64_div_self hc, mul_one]

private theorem m64_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m64_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m64_div_mul_div hb hb

private theorem m64_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem m64_sq_zero : sq (0 : F) = 0 := by
  unfold sq
  exact mul_zero 0

private theorem m64_sq_one : sq (1 : F) = 1 := by
  unfold sq
  exact mul_one 1

theorem m64_sq_two : sq (2 : F) = 4 := by
  unfold sq
  exact m64_four_eq_two_mul_two.symm

private theorem m64_sq_add (a b : F) : sq (a + b) = sq a + (2 * (a * b) + sq b) := by
  unfold sq
  calc (a + b) * (a + b)
    _ = a * (a + b) + b * (a + b) := add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [mul_add, mul_add]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = a * a + (a * b + (a * b + b * b)) := add_assoc (a * a) (a * b) (a * b + b * b)
    _ = a * a + ((a * b + a * b) + b * b) := by rw [← add_assoc (a * b) (a * b) (b * b)]
    _ = a * a + (2 * (a * b) + b * b) := by rw [← m64_two_mul (a * b)]

private theorem m64_sq_add_sub_sq_sub (a b : F) :
    sq (a + b) - sq (a - b) = 4 * (a * b) := by
  have h1 : sq (a + b) = (sq a + sq b) + 2 * (a * b) := by
    rw [m64_sq_add, add_comm (2 * (a * b)) (sq b), ← add_assoc]
  have h2 : sq (a - b) = (sq a + sq b) - 2 * (a * b) := by
    rw [sub_eq_add_neg a b, m64_sq_add a (-b), m64_sq_neg b,
        mul_neg a b, mul_neg 2 (a * b), add_comm (-(2 * (a * b))) (sq b),
        ← add_assoc, ← sub_eq_add_neg]
  rw [h1, h2]
  calc ((sq a + sq b) + 2 * (a * b)) - ((sq a + sq b) - 2 * (a * b))
    _ = ((sq a + sq b) + 2 * (a * b)) + (-((sq a + sq b) + (-(2 * (a * b))))) := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
    _ = ((sq a + sq b) + 2 * (a * b)) + ((-(sq a + sq b)) + 2 * (a * b)) := by
        rw [neg_add, neg_neg]
    _ = ((sq a + sq b) + (-(sq a + sq b))) + (2 * (a * b) + 2 * (a * b)) :=
        add_add_add_comm _ _ _ _
    _ = 2 * (a * b) + 2 * (a * b) := by rw [add_neg_cancel, zero_add]
    _ = 2 * (2 * (a * b)) := (m64_two_mul (2 * (a * b))).symm
    _ = 4 * (a * b) := by rw [← mul_assoc 2 2 (a * b), ← m64_four_eq_two_mul_two]

private theorem m64_add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

private theorem m64_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m64_div_lt_div_of_pos_right {a b c : F} (hab : a < b) (hc : (0 : F) < c) :
    a / c < b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hab (inv_pos hc)

theorem m64_div_lt_div_of_pos_left {a b c : F}
    (ha : (0 : F) < a) (hb : (0 : F) < b) (hc : (0 : F) < c) (hbc : b < c) :
    a / c < a / b := by
  have hbc_pos : (0 : F) < b * c := OrderedField.mul_pos hb hc
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hdiff : a / b - a / c = (a * (c - b)) / (b * c) := by
    calc a / b - a / c
      _ = (a * c) / (b * c) - (b * a) / (b * c) := by
          rw [m64_mul_div_mul_right a hb_ne hc_ne, m64_mul_div_mul_left a hc_ne hb_ne]
      _ = (a * c - a * b) / (b * c) := by rw [mul_comm b a, ← m64_sub_div]
      _ = (a * (c - b)) / (b * c) := by rw [← mul_sub]
  apply lt_of_sub_pos
  rw [hdiff]
  exact div_pos (OrderedField.mul_pos ha (sub_pos_of_lt hbc)) hbc_pos

private theorem m64_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m64_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m64_mul_le_mul_of_nonneg_left hab hc

theorem m64_powF_nonneg {a : F} (ha : (0 : F) ≤ a) : ∀ K : Nat, (0 : F) ≤ m64_powF a K
  | 0 => le_of_lt OrderedField.zero_lt_one
  | k + 1 => mul_nonneg (m64_powF_nonneg ha k) ha

theorem m64_powF_pos {a : F} (ha : (0 : F) < a) : ∀ K : Nat, (0 : F) < m64_powF a K
  | 0 => OrderedField.zero_lt_one
  | k + 1 => OrderedField.mul_pos (m64_powF_pos ha k) ha

theorem m64_powF_succ_le {a : F} (ha0 : (0 : F) ≤ a) (ha1 : a ≤ 1) (K : Nat) :
    m64_powF a (K + 1) ≤ m64_powF a K := by
  calc m64_powF a (K + 1)
    _ = m64_powF a K * a := rfl
    _ ≤ m64_powF a K * 1 := m64_mul_le_mul_of_nonneg_left ha1 (m64_powF_nonneg ha0 K)
    _ = m64_powF a K := mul_one _

theorem m64_powF_le_one {a : F} (ha0 : (0 : F) ≤ a) (ha1 : a ≤ 1) :
    ∀ K : Nat, m64_powF a K ≤ 1
  | 0 => le_refl 1
  | k + 1 => hyst_le_trans (m64_powF_succ_le ha0 ha1 k) (m64_powF_le_one ha0 ha1 k)

theorem m64_powF_succ_lt_one {a : F} (ha0 : (0 : F) ≤ a) (ha1 : a < 1) :
    ∀ K : Nat, m64_powF a (K + 1) < 1
  | 0 => by
    show (1 : F) * a < 1
    rw [one_mul]
    exact ha1
  | k + 1 => by
    have hk_le : m64_powF a (k + 1) ≤ 1 := m64_powF_le_one ha0 (le_of_lt ha1) (k + 1)
    have hmul : m64_powF a (k + 1) * a ≤ 1 * a := m64_mul_le_mul_of_nonneg_right hk_le ha0
    rw [one_mul] at hmul
    cases (le_iff_lt_or_eq (m64_powF a (k + 1) * a) a).mp hmul with
    | inl hlt => exact OrderedField.lt_trans hlt ha1
    | inr heq =>
      show m64_powF a (k + 1) * a < 1
      rw [heq]
      exact ha1

/-! ### Finite-Ensemble Expectation Linearity & 4-Point Rademacher Helpers (`m64_`-prefixed) -/

theorem m64_ensExpect_congr {Omega : Nat} (p : Fin Omega → F) {X Y : Fin Omega → F}
    (h : ∀ s : Fin Omega, X s = Y s) :
    m64_ensExpect p X = m64_ensExpect p Y :=
  finSum_congr (fun s => by rw [h s])

theorem m64_ensExpect_zero {Omega : Nat} (p : Fin Omega → F) :
    m64_ensExpect p (fun _ => (0 : F)) = 0 := by
  unfold m64_ensExpect
  calc finSum Omega (fun s => p s * (0 : F))
    _ = finSum Omega (fun _ => (0 : F)) := finSum_congr (fun s => mul_zero (p s))
    _ = 0 := finSum_zero Omega

theorem m64_ensExpect_add {Omega : Nat} (p X Y : Fin Omega → F) :
    m64_ensExpect p (fun s => X s + Y s) = m64_ensExpect p X + m64_ensExpect p Y := by
  unfold m64_ensExpect
  calc finSum Omega (fun s => p s * (X s + Y s))
    _ = finSum Omega (fun s => p s * X s + p s * Y s) :=
        finSum_congr (fun s => mul_add (p s) (X s) (Y s))
    _ = finSum Omega (fun s => p s * X s) + finSum Omega (fun s => p s * Y s) :=
        finSum_add Omega _ _

theorem m64_ensExpect_sub {Omega : Nat} (p X Y : Fin Omega → F) :
    m64_ensExpect p (fun s => X s - Y s) = m64_ensExpect p X - m64_ensExpect p Y := by
  unfold m64_ensExpect
  calc finSum Omega (fun s => p s * (X s - Y s))
    _ = finSum Omega (fun s => p s * X s - p s * Y s) :=
        finSum_congr (fun s => mul_sub (p s) (X s) (Y s))
    _ = finSum Omega (fun s => p s * X s) - finSum Omega (fun s => p s * Y s) :=
        finSum_sub Omega _ _

theorem m64_ensExpect_const_mul {Omega : Nat} (p : Fin Omega → F) (c : F) (X : Fin Omega → F) :
    m64_ensExpect p (fun s => c * X s) = c * m64_ensExpect p X := by
  unfold m64_ensExpect
  calc finSum Omega (fun s => p s * (c * X s))
    _ = finSum Omega (fun s => c * (p s * X s)) :=
        finSum_congr (fun s => by
          rw [← mul_assoc (p s) c (X s), mul_comm (p s) c, mul_assoc c (p s) (X s)])
    _ = c * finSum Omega (fun s => p s * X s) := (mul_finSum Omega c _).symm

theorem m64_ensExpect_cap_energy {Omega : Nat} (p : Fin Omega → F) (C : F) (v : Fin Omega → F) :
    m64_ensExpect p (fun s => (C * sq (v s)) / 2) =
      (C / 2) * m64_ensExpect p (fun s => sq (v s)) := by
  calc m64_ensExpect p (fun s => (C * sq (v s)) / 2)
    _ = m64_ensExpect p (fun s => (C / 2) * sq (v s)) :=
        m64_ensExpect_congr p (fun s => (m64_div_mul_eq_mul_div C 2 (sq (v s))).symm)
    _ = (C / 2) * m64_ensExpect p (fun s => sq (v s)) :=
        m64_ensExpect_const_mul p (C / 2) _

theorem m64_finSum_four (f : Fin 4 → F) :
    finSum 4 f =
      ((f ⟨0, by decide⟩ + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩ := by
  show (((0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩ =
       ((f ⟨0, by decide⟩ + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩
  rw [zero_add]

/-! ### Implicit-Midpoint Cayley Contraction & Variance Algebraic Core (`m64_`-prefixed) -/

/-- Exact implicit-midpoint Cayley contraction identity:
    `1 - ((2 C - dt G) / (2 C + dt G))² = (4 · ((2 C) · (dt G))) / (2 C + dt G)²`,
    establishing `(0 : F) ≤ sq rho` and `sq rho < 1` unconditionally for ALL `C, dt, G > 0`! -/
theorem m64_cayley_contraction_identity {C dt G_tot : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt) (hG : (0 : F) < G_tot) :
    let rho := (2 * C - dt * G_tot) / (2 * C + dt * G_tot)
    1 - sq rho = (4 * ((2 * C) * (dt * G_tot))) / sq (2 * C + dt * G_tot) ∧
    (0 : F) ≤ sq rho ∧
    sq rho < 1 := by
  have h2C : (0 : F) < 2 * C := OrderedField.mul_pos two_pos hC
  have hdtG : (0 : F) < dt * G_tot := OrderedField.mul_pos hdt hG
  have hD_pos : (0 : F) < 2 * C + dt * G_tot := add_pos h2C hdtG
  have hD_ne : 2 * C + dt * G_tot ≠ 0 := ne_of_gt hD_pos
  have hD_sq_pos : (0 : F) < sq (2 * C + dt * G_tot) := sq_pos_of_ne_zero hD_ne
  have hD_sq_ne : sq (2 * C + dt * G_tot) ≠ 0 := ne_of_gt hD_sq_pos
  have h_id :
      1 - sq ((2 * C - dt * G_tot) / (2 * C + dt * G_tot)) =
        (4 * ((2 * C) * (dt * G_tot))) / sq (2 * C + dt * G_tot) := by
    rw [m64_sq_div hD_ne, ← m64_div_self hD_sq_ne, ← m64_sub_div,
        m64_sq_add_sub_sq_sub (2 * C) (dt * G_tot)]
  have h_num_pos : (0 : F) < 4 * ((2 * C) * (dt * G_tot)) :=
    OrderedField.mul_pos four_pos (OrderedField.mul_pos h2C hdtG)
  have h_one_sub_pos : (0 : F) < 1 - sq ((2 * C - dt * G_tot) / (2 * C + dt * G_tot)) := by
    rw [h_id]
    exact div_pos h_num_pos hD_sq_pos
  exact ⟨h_id, sq_nonneg _, lt_of_sub_pos h_one_sub_pos⟩

/-- Pointwise quadratic expansion of the dual-port implicit-midpoint voltage update
    `v1 = rho · v0 + alpha · (i_w + i_c)`. -/
theorem m64_sq_dual_port_step (rho alpha v0 iw ic : F) :
    sq (rho * v0 + alpha * (iw + ic)) =
      (sq rho * sq v0 +
        ((2 * (rho * alpha)) * (v0 * iw) + (2 * (rho * alpha)) * (v0 * ic))) +
      (sq alpha * sq iw + ((2 * sq alpha) * (iw * ic) + sq alpha * sq ic)) := by
  have h_outer := m64_sq_add (rho * v0) (alpha * (iw + ic))
  rw [m64_sq_mul rho v0, m64_sq_mul alpha (iw + ic)] at h_outer
  have h_cross :
      2 * ((rho * v0) * (alpha * (iw + ic))) =
        (2 * (rho * alpha)) * (v0 * iw) + (2 * (rho * alpha)) * (v0 * ic) := by
    calc 2 * ((rho * v0) * (alpha * (iw + ic)))
      _ = 2 * ((rho * alpha) * (v0 * (iw + ic))) := by
          rw [mul_mul_mul_comm rho v0 alpha (iw + ic)]
      _ = (2 * (rho * alpha)) * (v0 * iw + v0 * ic) := by
          rw [← mul_assoc 2 (rho * alpha) _, mul_add v0 iw ic]
      _ = (2 * (rho * alpha)) * (v0 * iw) + (2 * (rho * alpha)) * (v0 * ic) :=
          mul_add _ _ _
  have h_noise :
      sq alpha * sq (iw + ic) =
        sq alpha * sq iw + ((2 * sq alpha) * (iw * ic) + sq alpha * sq ic) := by
    rw [m64_sq_add iw ic, mul_add (sq alpha) (sq iw) _, mul_add (sq alpha) (2 * (iw * ic)) (sq ic),
        ← mul_assoc (sq alpha) 2 (iw * ic), mul_comm (sq alpha) 2]
  rw [h_cross, h_noise, ← add_assoc] at h_outer
  exact h_outer

/-- Second-moment propagation across any uncorrelated three-term linear combination
    `y(s) = a · v0(s) + b · (iw(s) + ic(s))`. -/
theorem m64_ensExpect_dual_port_sq {Omega : Nat}
    (p v0 y iw ic : Fin Omega → F) (a b Vw Vc : F)
    (h_lin : ∀ s : Fin Omega, y s = a * v0 s + b * (iw s + ic s))
    (h_var_w : m64_ensExpect p (fun s => sq (iw s)) = Vw)
    (h_var_c : m64_ensExpect p (fun s => sq (ic s)) = Vc)
    (h_vw : m64_ensExpect p (fun s => v0 s * iw s) = 0)
    (h_vc : m64_ensExpect p (fun s => v0 s * ic s) = 0)
    (h_wc : m64_ensExpect p (fun s => iw s * ic s) = 0) :
    m64_ensExpect p (fun s => sq (y s)) =
      sq a * m64_ensExpect p (fun s => sq (v0 s)) + sq b * (Vw + Vc) := by
  calc m64_ensExpect p (fun s => sq (y s))
    _ = m64_ensExpect p (fun s =>
          (sq a * sq (v0 s) +
            ((2 * (a * b)) * (v0 s * iw s) + (2 * (a * b)) * (v0 s * ic s))) +
          (sq b * sq (iw s) + ((2 * sq b) * (iw s * ic s) + sq b * sq (ic s)))) :=
        m64_ensExpect_congr p (fun s => by
          rw [h_lin s]
          exact m64_sq_dual_port_step a b (v0 s) (iw s) (ic s))
    _ = sq a * m64_ensExpect p (fun s => sq (v0 s)) + sq b * (Vw + Vc) := by
        rw [m64_ensExpect_add, m64_ensExpect_add, m64_ensExpect_add,
            m64_ensExpect_add, m64_ensExpect_add,
            m64_ensExpect_const_mul, m64_ensExpect_const_mul, m64_ensExpect_const_mul,
            m64_ensExpect_const_mul, m64_ensExpect_const_mul, m64_ensExpect_const_mul,
            h_vw, h_vc, h_wc, h_var_w, h_var_c,
            mul_zero (2 * (a * b)), mul_zero (2 * sq b), add_zero (0 : F), add_zero (sq a * _), zero_add,
            ← mul_add (sq b)]

/-- Exact step-size-invariant Fluctuation-Dissipation algebraic cancellation:
    `((C / 2) · ((2 dt) / D)²) · ((2 W) / dt) = (1 - (N / D)²) · (W / (2 G_tot))`
    with **zero `dt`-discretization error** for every `C, dt, G_tot > 0`! -/
theorem m64_zero_dt_error_fdt_cancellation {C dt G_tot W : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt) (hG : (0 : F) < G_tot) :
    let D := 2 * C + dt * G_tot
    let rho := (2 * C - dt * G_tot) / D
    let alpha := (2 * dt) / D
    ((C / 2) * sq alpha) * ((2 * W) / dt) = (1 - sq rho) * (W / (2 * G_tot)) := by
  have h2C : (0 : F) < 2 * C := OrderedField.mul_pos two_pos hC
  have hdtG : (0 : F) < dt * G_tot := OrderedField.mul_pos hdt hG
  have hD_ne : 2 * C + dt * G_tot ≠ 0 := ne_of_gt (add_pos h2C hdtG)
  have hD_sq_ne : sq (2 * C + dt * G_tot) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hD_ne)
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have hG_ne : G_tot ≠ 0 := ne_of_gt hG
  have h2G_ne : 2 * G_tot ≠ 0 := mul_ne_zero two_ne_zero hG_ne
  have h_lhs :
      ((C / 2) * sq ((2 * dt) / (2 * C + dt * G_tot))) * ((2 * W) / dt) =
        (4 * ((C * dt) * W)) / sq (2 * C + dt * G_tot) := by
    have h_cw : (C / 2) * ((2 * W) / dt) = (C * W) / dt := by
      rw [m64_div_mul_div two_ne_zero hdt_ne,
          ← mul_assoc C 2 W, mul_comm C 2, mul_assoc 2 C W,
          m64_mul_div_mul_left (C * W) hdt_ne two_ne_zero]
    have h_a2 : sq ((2 * dt) / (2 * C + dt * G_tot)) =
        (4 * (dt * dt)) / sq (2 * C + dt * G_tot) := by
      rw [m64_sq_div hD_ne, m64_sq_mul 2 dt, m64_sq_two]
      rfl
    calc ((C / 2) * sq ((2 * dt) / (2 * C + dt * G_tot))) * ((2 * W) / dt)
      _ = ((C / 2) * ((2 * W) / dt)) * sq ((2 * dt) / (2 * C + dt * G_tot)) := by
          rw [mul_assoc (C / 2) _ _, mul_comm (sq _) ((2 * W) / dt), ← mul_assoc]
      _ = ((C * W) / dt) * ((4 * (dt * dt)) / sq (2 * C + dt * G_tot)) := by
          rw [h_cw, h_a2]
      _ = (((C * W) * (4 * dt)) * dt) / (sq (2 * C + dt * G_tot) * dt) := by
          rw [m64_div_mul_div hdt_ne hD_sq_ne, mul_comm dt (sq (2 * C + dt * G_tot)),
              ← mul_assoc 4 dt dt, ← mul_assoc (C * W) (4 * dt) dt]
      _ = ((C * W) * (4 * dt)) / sq (2 * C + dt * G_tot) :=
          m64_mul_div_mul_right ((C * W) * (4 * dt)) hD_sq_ne hdt_ne
      _ = (4 * ((C * dt) * W)) / sq (2 * C + dt * G_tot) := by
          have h_num : (C * W) * (4 * dt) = 4 * ((C * dt) * W) := by
            rw [mul_comm 4 dt, mul_mul_mul_comm C W dt 4, mul_comm W 4,
                ← mul_assoc (C * dt) 4 W, mul_comm (C * dt) 4, mul_assoc 4 (C * dt) W]
          rw [h_num]
  have h_cayley := (m64_cayley_contraction_identity hC hdt hG).1
  have h_rhs :
      (1 - sq ((2 * C - dt * G_tot) / (2 * C + dt * G_tot))) * (W / (2 * G_tot)) =
        (4 * ((C * dt) * W)) / sq (2 * C + dt * G_tot) := by
    rw [h_cayley, m64_div_mul_div hD_sq_ne h2G_ne]
    have h_num :
        (4 * ((2 * C) * (dt * G_tot))) * W = (4 * ((C * dt) * W)) * (2 * G_tot) := by
      have h_inner : (2 * C) * (dt * G_tot) = (C * dt) * (2 * G_tot) := by
        rw [mul_comm 2 C]
        exact mul_mul_mul_comm C 2 dt G_tot
      calc (4 * ((2 * C) * (dt * G_tot))) * W
        _ = (4 * ((C * dt) * (2 * G_tot))) * W := by rw [h_inner]
        _ = ((4 * (C * dt)) * (2 * G_tot)) * W := by rw [← mul_assoc 4 (C * dt) (2 * G_tot)]
        _ = ((4 * (C * dt)) * W) * (2 * G_tot) := by
            rw [mul_assoc (4 * (C * dt)) (2 * G_tot) W, mul_comm (2 * G_tot) W,
                ← mul_assoc (4 * (C * dt)) W (2 * G_tot)]
        _ = (4 * ((C * dt) * W)) * (2 * G_tot) := by rw [mul_assoc 4 (C * dt) W]
    rw [h_num, m64_mul_div_mul_right (4 * ((C * dt) * W)) hD_sq_ne h2G_ne]
  exact h_lhs.trans h_rhs.symm

/-! ### Flagship Cold-Damping & Sub-`k_B T_amb` Noise-Floor Shattering Theorems (`invented_...`) -/

/-- **Theorem 64.1 (`invented_passive_warm_damping_equipartition_trap`)**:
    **The Passive Warm-Resistor Damping Noise Trap (`E_steady = k_B T_amb / 2`)**:
    Adding ANY passive room-temperature (`300 K`) damping resistor `G_damp > 0` at `kB_T_amb`
    alongside intrinsic tank/sensor loss `G_warm > 0` at `kB_T_amb` widens bandwidth
    (`G_warm < G_warm + G_damp`), yet locks the implicit-midpoint steady-state fluctuation energy
    identically at `E_steady = kB_T_amb / 2` (and voltage variance at `kB_T_amb / C`)
    **completely independent of `G_damp`, `G_warm`, `C`, and step size `dt`**! -/
theorem invented_passive_warm_damping_equipartition_trap {Omega : Nat}
    {C dt G_warm G_damp kB_T_amb : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hGw : (0 : F) < G_warm) (hGd : (0 : F) < G_damp)
    (p v0 v1 i_N_warm i_N_damp : Fin Omega → F)
    (h_var_w : m64_ensExpect p (fun s => sq (i_N_warm s)) = ((2 * G_warm) * kB_T_amb) / dt)
    (h_var_d : m64_ensExpect p (fun s => sq (i_N_damp s)) = ((2 * G_damp) * kB_T_amb) / dt)
    (h_uncorr_vw : m64_ensExpect p (fun s => v0 s * i_N_warm s) = 0)
    (h_uncorr_vd : m64_ensExpect p (fun s => v0 s * i_N_damp s) = 0)
    (h_uncorr_wd : m64_ensExpect p (fun s => i_N_warm s * i_N_damp s) = 0)
    (h_step : ∀ s : Fin Omega,
      v1 s = ((2 * C - dt * (G_warm + G_damp)) / (2 * C + dt * (G_warm + G_damp))) * v0 s +
             ((2 * dt) / (2 * C + dt * (G_warm + G_damp))) * (i_N_warm s + i_N_damp s)) :
    let G_tot := G_warm + G_damp
    let rho := (2 * C - dt * G_tot) / (2 * C + dt * G_tot)
    let E_curr := m64_ensExpect p (fun s => (C * sq (v0 s)) / 2)
    let E_next := m64_ensExpect p (fun s => (C * sq (v1 s)) / 2)
    let E_steady := (G_warm * kB_T_amb + G_damp * kB_T_amb) / (2 * G_tot)
    G_warm < G_tot ∧
    E_steady = kB_T_amb / 2 ∧
    E_next = sq rho * E_curr + (1 - sq rho) * (kB_T_amb / 2) ∧
    (E_next = E_curr ↔ E_curr = kB_T_amb / 2) := by
  have hG_tot : (0 : F) < G_warm + G_damp := add_pos hGw hGd
  have hG_ne : G_warm + G_damp ≠ 0 := ne_of_gt hG_tot
  have h_bw : G_warm < G_warm + G_damp := by
    have h1 := OrderedField.add_lt_add_left hGd G_warm
    rw [add_zero] at h1
    exact h1
  have h_steady :
      (G_warm * kB_T_amb + G_damp * kB_T_amb) / (2 * (G_warm + G_damp)) = kB_T_amb / 2 := by
    rw [← add_mul G_warm G_damp kB_T_amb, mul_comm 2 (G_warm + G_damp),
        m64_mul_div_mul_left kB_T_amb two_ne_zero hG_ne]
  let rho := (2 * C - dt * (G_warm + G_damp)) / (2 * C + dt * (G_warm + G_damp))
  let alpha := (2 * dt) / (2 * C + dt * (G_warm + G_damp))
  have h_v1_sq :
      m64_ensExpect p (fun s => sq (v1 s)) =
        sq rho * m64_ensExpect p (fun s => sq (v0 s)) +
        sq alpha * (((2 * G_warm) * kB_T_amb) / dt + ((2 * G_damp) * kB_T_amb) / dt) :=
    m64_ensExpect_dual_port_sq p v0 v1 i_N_warm i_N_damp rho alpha _ _
      h_step h_var_w h_var_d h_uncorr_vw h_uncorr_vd h_uncorr_wd
  have h_sum_var :
      ((2 * G_warm) * kB_T_amb) / dt + ((2 * G_damp) * kB_T_amb) / dt =
        (2 * (G_warm * kB_T_amb + G_damp * kB_T_amb)) / dt := by
    rw [← m64_add_div, mul_assoc 2 G_warm kB_T_amb, mul_assoc 2 G_damp kB_T_amb,
        ← mul_add 2 (G_warm * kB_T_amb) (G_damp * kB_T_amb)]
  have h_evol :
      m64_ensExpect p (fun s => (C * sq (v1 s)) / 2) =
        sq rho * m64_ensExpect p (fun s => (C * sq (v0 s)) / 2) +
        (1 - sq rho) * (kB_T_amb / 2) := by
    rw [m64_ensExpect_cap_energy p C v1, m64_ensExpect_cap_energy p C v0,
        h_v1_sq, h_sum_var, mul_add (C / 2)]
    have h_first :
        (C / 2) * (sq rho * m64_ensExpect p (fun s => sq (v0 s))) =
          sq rho * ((C / 2) * m64_ensExpect p (fun s => sq (v0 s))) := by
      rw [← mul_assoc (C / 2) (sq rho) _, mul_comm (C / 2) (sq rho), mul_assoc]
    have h_second :=
      m64_zero_dt_error_fdt_cancellation (W := G_warm * kB_T_amb + G_damp * kB_T_amb)
        hC hdt hG_tot
    dsimp only at h_second
    rw [h_first, ← mul_assoc (C / 2) (sq alpha) _, h_second, h_steady]
  have h_cayley_lt := (m64_cayley_contraction_identity hC hdt hG_tot).2.2
  have h_one_sub_ne : (1 : F) - sq rho ≠ 0 := ne_of_gt (sub_pos_of_lt h_cayley_lt)
  have h_fp :
      m64_ensExpect p (fun s => (C * sq (v1 s)) / 2) =
        m64_ensExpect p (fun s => (C * sq (v0 s)) / 2) ↔
      m64_ensExpect p (fun s => (C * sq (v0 s)) / 2) = kB_T_amb / 2 := by
    let Ec := m64_ensExpect p (fun s => (C * sq (v0 s)) / 2)
    constructor
    · intro heq
      rw [h_evol] at heq
      have h_lin : (1 - sq rho) * Ec = (1 - sq rho) * (kB_T_amb / 2) := by
        calc (1 - sq rho) * Ec
          _ = Ec - sq rho * Ec := by rw [sub_mul, one_mul]
          _ = (sq rho * Ec + (1 - sq rho) * (kB_T_amb / 2)) - sq rho * Ec := by rw [heq]
          _ = (1 - sq rho) * (kB_T_amb / 2) := by
              rw [add_comm (sq rho * Ec) _, add_sub_cancel]
      exact m64_eq_of_mul_left_cancel h_one_sub_ne h_lin
    · intro hEc
      rw [h_evol, hEc]
      calc sq rho * (kB_T_amb / 2) + (1 - sq rho) * (kB_T_amb / 2)
        _ = (sq rho + (1 - sq rho)) * (kB_T_amb / 2) := (add_mul _ _ _).symm
        _ = 1 * (kB_T_amb / 2) := by rw [add_comm (sq rho) (1 - sq rho), sub_add_cancel]
        _ = kB_T_amb / 2 := one_mul _
  exact ⟨h_bw, h_steady, h_evol, h_fp⟩

/-- **Theorem 64.2 (`invented_cold_damping_implicit_midpoint_kcl_cayley_contraction`)**:
    **First-Principles Implicit-Midpoint Dual-Port KCL State Update & Unconditional Cayley Contraction**:
    From raw discrete implicit-midpoint KCL
    `C * (v1 - v0) + dt * ((G_warm + G_cold) * ((v1 + v0) / 2)) = dt * (i_N_warm + i_N_cold)`
    alone (without assuming the closed-form state-transition formula!), derives:
    1. Exact state-transition solution `v1 = rho * v0 + alpha * (i_N_warm + i_N_cold)`,
    2. Exact midpoint voltage `v_mid = ((2 * C) / (2 * C + dt * G_tot)) * v0 + (dt / (2 * C + dt * G_tot)) * (i_N_warm + i_N_cold)`,
    3. Exact Cayley dissipation factor `1 - sq rho = (4 * ((2 * C) * (dt * G_tot))) / sq (2 * C + dt * G_tot)`
       with `0 ≤ sq rho` and `sq rho < 1` unconditionally for ALL step sizes `dt > 0`! -/
theorem invented_cold_damping_implicit_midpoint_kcl_cayley_contraction
    {C dt G_warm G_cold v0 v1 i_N_warm i_N_cold : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hGw : (0 : F) < G_warm) (hGc : (0 : F) ≤ G_cold)
    (h_kcl : C * (v1 - v0) + dt * ((G_warm + G_cold) * ((v1 + v0) / 2)) =
             dt * (i_N_warm + i_N_cold)) :
    let G_tot := G_warm + G_cold
    let D := 2 * C + dt * G_tot
    let rho := (2 * C - dt * G_tot) / D
    let alpha := (2 * dt) / D
    v1 = rho * v0 + alpha * (i_N_warm + i_N_cold) ∧
    (v1 + v0) / 2 = ((2 * C) / D) * v0 + (dt / D) * (i_N_warm + i_N_cold) ∧
    1 - sq rho = (4 * ((2 * C) * (dt * G_tot))) / sq D ∧
    (0 : F) ≤ sq rho ∧
    sq rho < 1 := by
  let G_tot := G_warm + G_cold
  have hG_tot : (0 : F) < G_tot := add_pos_of_pos_of_nonneg hGw hGc
  have hD_pos : (0 : F) < 2 * C + dt * G_tot :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG_tot)
  have hD_ne : 2 * C + dt * G_tot ≠ 0 := ne_of_gt hD_pos
  have h_kcl2 : (2 * C + dt * G_tot) * v1 =
      (2 * C - dt * G_tot) * v0 + (2 * dt) * (i_N_warm + i_N_cold) := by
    have h_mul2 :
        (C * (v1 - v0) + dt * (G_tot * ((v1 + v0) / 2))) * 2 =
          (dt * (i_N_warm + i_N_cold)) * 2 :=
      congrArg (fun x => x * 2) h_kcl
    have h_l :
        (C * (v1 - v0) + dt * (G_tot * ((v1 + v0) / 2))) * 2 =
          (2 * C + dt * G_tot) * v1 - (2 * C - dt * G_tot) * v0 := by
      calc (C * (v1 - v0) + dt * (G_tot * ((v1 + v0) / 2))) * 2
        _ = (C * (v1 - v0)) * 2 + (dt * (G_tot * ((v1 + v0) / 2))) * 2 := add_mul _ _ 2
        _ = (2 * C) * (v1 - v0) + (dt * G_tot) * (((v1 + v0) / 2) * 2) := by
            rw [mul_comm (C * (v1 - v0)) 2, ← mul_assoc 2 C (v1 - v0),
                ← mul_assoc dt G_tot ((v1 + v0) / 2),
                mul_assoc (dt * G_tot) ((v1 + v0) / 2) 2]
        _ = ((2 * C) * v1 - (2 * C) * v0) + ((dt * G_tot) * v1 + (dt * G_tot) * v0) := by
            rw [div_mul_cancel (v1 + v0) two_ne_zero, mul_sub, mul_add]
        _ = ((2 * C) * v1 + (dt * G_tot) * v1) + ((-((2 * C) * v0)) + (dt * G_tot) * v0) := by
            rw [sub_eq_add_neg, add_add_add_comm]
        _ = (2 * C + dt * G_tot) * v1 - (2 * C - dt * G_tot) * v0 := by
            rw [← add_mul (2 * C) (dt * G_tot) v1, sub_mul (2 * C) (dt * G_tot) v0,
                sub_eq_add_neg ((2 * C + dt * G_tot) * v1),
                sub_eq_add_neg ((2 * C) * v0), neg_add, neg_neg]
    have h_r : (dt * (i_N_warm + i_N_cold)) * 2 = (2 * dt) * (i_N_warm + i_N_cold) := by
      rw [mul_comm _ 2, ← mul_assoc 2 dt _]
    rw [h_l, h_r] at h_mul2
    calc (2 * C + dt * G_tot) * v1
      _ = ((2 * C + dt * G_tot) * v1 - (2 * C - dt * G_tot) * v0) +
            (2 * C - dt * G_tot) * v0 := (sub_add_cancel _ _).symm
      _ = (2 * C - dt * G_tot) * v0 + (2 * dt) * (i_N_warm + i_N_cold) := by
          rw [h_mul2, add_comm]
  have h_v1 :
      v1 = ((2 * C - dt * G_tot) / (2 * C + dt * G_tot)) * v0 +
           ((2 * dt) / (2 * C + dt * G_tot)) * (i_N_warm + i_N_cold) := by
    apply m64_eq_of_mul_left_cancel hD_ne
    rw [h_kcl2, mul_add (2 * C + dt * G_tot)]
    have t1 : (2 * C + dt * G_tot) * (((2 * C - dt * G_tot) / (2 * C + dt * G_tot)) * v0) =
        (2 * C - dt * G_tot) * v0 := by
      rw [← mul_assoc, mul_div_cancel_left _ hD_ne]
    have t2 : (2 * C + dt * G_tot) * (((2 * dt) / (2 * C + dt * G_tot)) * (i_N_warm + i_N_cold)) =
        (2 * dt) * (i_N_warm + i_N_cold) := by
      rw [← mul_assoc, mul_div_cancel_left _ hD_ne]
    rw [t1, t2]
  have h_vmid :
      (v1 + v0) / 2 =
        ((2 * C) / (2 * C + dt * G_tot)) * v0 +
        (dt / (2 * C + dt * G_tot)) * (i_N_warm + i_N_cold) := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel (v1 + v0) two_ne_zero]
    apply m64_eq_of_mul_left_cancel hD_ne
    rw [mul_add (2 * C + dt * G_tot) v1 v0, h_kcl2]
    have h_sum_v0 :
        ((2 * C - dt * G_tot) * v0 + (2 * dt) * (i_N_warm + i_N_cold)) +
          (2 * C + dt * G_tot) * v0 =
        ((2 * (2 * C)) * v0) + (2 * dt) * (i_N_warm + i_N_cold) := by
      calc ((2 * C - dt * G_tot) * v0 + (2 * dt) * (i_N_warm + i_N_cold)) +
             (2 * C + dt * G_tot) * v0
        _ = ((2 * C - dt * G_tot) * v0 + (2 * C + dt * G_tot) * v0) +
              (2 * dt) * (i_N_warm + i_N_cold) := by
            rw [add_assoc, add_comm ((2 * dt) * (i_N_warm + i_N_cold)) _, ← add_assoc]
        _ = ((2 * C - dt * G_tot) + (2 * C + dt * G_tot)) * v0 +
              (2 * dt) * (i_N_warm + i_N_cold) := by rw [← add_mul]
        _ = ((2 * (2 * C)) * v0) + (2 * dt) * (i_N_warm + i_N_cold) := by
            have h_c : (2 * C - dt * G_tot) + (2 * C + dt * G_tot) = 2 * (2 * C) := by
              rw [sub_eq_add_neg, add_add_add_comm, neg_add_cancel, add_zero, ← m64_two_mul]
            rw [h_c]
    have h_rhs2 :
        (2 * C + dt * G_tot) *
          ((((2 * C) / (2 * C + dt * G_tot)) * v0 +
            (dt / (2 * C + dt * G_tot)) * (i_N_warm + i_N_cold)) * 2) =
        ((2 * (2 * C)) * v0) + (2 * dt) * (i_N_warm + i_N_cold) := by
      rw [add_mul _ _ 2, mul_add (2 * C + dt * G_tot)]
      have s1 :
          (2 * C + dt * G_tot) * ((((2 * C) / (2 * C + dt * G_tot)) * v0) * 2) =
            (2 * (2 * C)) * v0 := by
        rw [← mul_assoc (2 * C + dt * G_tot), ← mul_assoc (2 * C + dt * G_tot),
            mul_div_cancel_left _ hD_ne, mul_comm ((2 * C) * v0) 2, ← mul_assoc 2 (2 * C) v0]
      have s2 :
          (2 * C + dt * G_tot) * (((dt / (2 * C + dt * G_tot)) * (i_N_warm + i_N_cold)) * 2) =
            (2 * dt) * (i_N_warm + i_N_cold) := by
        rw [← mul_assoc (2 * C + dt * G_tot), ← mul_assoc (2 * C + dt * G_tot),
            mul_div_cancel_left _ hD_ne, mul_comm (dt * _) 2, ← mul_assoc 2 dt _]
      rw [s1, s2]
    exact h_sum_v0.trans h_rhs2.symm
  have h_cay := m64_cayley_contraction_identity hC hdt hG_tot
  exact ⟨h_v1, h_vmid, h_cay.1, h_cay.2.1, h_cay.2.2⟩

/-- **Theorem 64.3 (`invented_cold_damped_implicit_midpoint_variance_evolution`)**:
    **Implicit-Midpoint Dual-Port Cold-Damped Stochastic Energy Evolution (Zero `dt`-Discretization Error)**:
    Over any constructive finite ensemble `p : Fin Omega → F`, for uncorrelated Johnson-Nyquist
    sources `E[i_N_warm²] = (2 G_warm kB_T_amb) / dt` and `E[i_N_cold²] = (2 G_cold kB_T_cold) / dt`
    (`E[v0 · i_N_warm] = 0`, `E[v0 · i_N_cold] = 0`, `E[i_N_warm · i_N_cold] = 0`), the capacitor
    mode energy `E = E[(C / 2) v²]` evolves with **zero `dt`-discretization error** according to:
    `E_next = sq rho * E_curr + (1 - sq rho) * E_cold_eq`,
    where `rho = (2 * C - dt * G_tot) / (2 * C + dt * G_tot)` (`0 ≤ sq rho < 1` for all `C, dt, G_tot > 0`)
    and `E_cold_eq = (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * (G_warm + G_cold))`! -/
theorem invented_cold_damped_implicit_midpoint_variance_evolution {Omega : Nat}
    {C dt G_warm G_cold kB_T_amb kB_T_cold : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hGw : (0 : F) < G_warm) (hGc : (0 : F) ≤ G_cold)
    (p v0 v1 i_N_warm i_N_cold : Fin Omega → F)
    (h_var_w : m64_ensExpect p (fun s => sq (i_N_warm s)) = ((2 * G_warm) * kB_T_amb) / dt)
    (h_var_c : m64_ensExpect p (fun s => sq (i_N_cold s)) = ((2 * G_cold) * kB_T_cold) / dt)
    (h_uncorr_vw : m64_ensExpect p (fun s => v0 s * i_N_warm s) = 0)
    (h_uncorr_vc : m64_ensExpect p (fun s => v0 s * i_N_cold s) = 0)
    (h_uncorr_wc : m64_ensExpect p (fun s => i_N_warm s * i_N_cold s) = 0)
    (h_step : ∀ s : Fin Omega,
      v1 s = ((2 * C - dt * (G_warm + G_cold)) / (2 * C + dt * (G_warm + G_cold))) * v0 s +
             ((2 * dt) / (2 * C + dt * (G_warm + G_cold))) * (i_N_warm s + i_N_cold s)) :
    let G_tot := G_warm + G_cold
    let rho := (2 * C - dt * G_tot) / (2 * C + dt * G_tot)
    let E_curr := m64_ensExpect p (fun s => (C * sq (v0 s)) / 2)
    let E_next := m64_ensExpect p (fun s => (C * sq (v1 s)) / 2)
    let E_cold_eq := (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * (G_warm + G_cold))
    E_next = sq rho * E_curr + (1 - sq rho) * E_cold_eq ∧
    (0 : F) ≤ sq rho ∧
    sq rho < 1 ∧
    (E_next = E_curr ↔ E_curr = E_cold_eq) := by
  have hG_tot : (0 : F) < G_warm + G_cold := add_pos_of_pos_of_nonneg hGw hGc
  let rho := (2 * C - dt * (G_warm + G_cold)) / (2 * C + dt * (G_warm + G_cold))
  let alpha := (2 * dt) / (2 * C + dt * (G_warm + G_cold))
  let E_cold_eq := (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * (G_warm + G_cold))
  have h_v1_sq :
      m64_ensExpect p (fun s => sq (v1 s)) =
        sq rho * m64_ensExpect p (fun s => sq (v0 s)) +
        sq alpha * (((2 * G_warm) * kB_T_amb) / dt + ((2 * G_cold) * kB_T_cold) / dt) :=
    m64_ensExpect_dual_port_sq p v0 v1 i_N_warm i_N_cold rho alpha _ _
      h_step h_var_w h_var_c h_uncorr_vw h_uncorr_vc h_uncorr_wc
  have h_sum_var :
      ((2 * G_warm) * kB_T_amb) / dt + ((2 * G_cold) * kB_T_cold) / dt =
        (2 * (G_warm * kB_T_amb + G_cold * kB_T_cold)) / dt := by
    rw [← m64_add_div, mul_assoc 2 G_warm kB_T_amb, mul_assoc 2 G_cold kB_T_cold,
        ← mul_add 2 (G_warm * kB_T_amb) (G_cold * kB_T_cold)]
  have h_evol :
      m64_ensExpect p (fun s => (C * sq (v1 s)) / 2) =
        sq rho * m64_ensExpect p (fun s => (C * sq (v0 s)) / 2) +
        (1 - sq rho) * E_cold_eq := by
    rw [m64_ensExpect_cap_energy p C v1, m64_ensExpect_cap_energy p C v0,
        h_v1_sq, h_sum_var, mul_add (C / 2)]
    have h_first :
        (C / 2) * (sq rho * m64_ensExpect p (fun s => sq (v0 s))) =
          sq rho * ((C / 2) * m64_ensExpect p (fun s => sq (v0 s))) := by
      rw [← mul_assoc (C / 2) (sq rho) _, mul_comm (C / 2) (sq rho), mul_assoc]
    have h_second :=
      m64_zero_dt_error_fdt_cancellation (W := G_warm * kB_T_amb + G_cold * kB_T_cold)
        hC hdt hG_tot
    dsimp only at h_second
    rw [h_first, ← mul_assoc (C / 2) (sq alpha) _, h_second]
  have h_cay := m64_cayley_contraction_identity hC hdt hG_tot
  have h_one_sub_ne : (1 : F) - sq rho ≠ 0 := ne_of_gt (sub_pos_of_lt h_cay.2.2)
  have h_fp :
      m64_ensExpect p (fun s => (C * sq (v1 s)) / 2) =
        m64_ensExpect p (fun s => (C * sq (v0 s)) / 2) ↔
      m64_ensExpect p (fun s => (C * sq (v0 s)) / 2) = E_cold_eq := by
    let Ec := m64_ensExpect p (fun s => (C * sq (v0 s)) / 2)
    constructor
    · intro heq
      rw [h_evol] at heq
      have h_lin : (1 - sq rho) * Ec = (1 - sq rho) * E_cold_eq := by
        calc (1 - sq rho) * Ec
          _ = Ec - sq rho * Ec := by rw [sub_mul, one_mul]
          _ = (sq rho * Ec + (1 - sq rho) * E_cold_eq) - sq rho * Ec := by rw [heq]
          _ = (1 - sq rho) * E_cold_eq := by
              rw [add_comm (sq rho * Ec) _, add_sub_cancel]
      exact m64_eq_of_mul_left_cancel h_one_sub_ne h_lin
    · intro hEc
      rw [h_evol, hEc]
      calc sq rho * E_cold_eq + (1 - sq rho) * E_cold_eq
        _ = (sq rho + (1 - sq rho)) * E_cold_eq := (add_mul _ _ _).symm
        _ = 1 * E_cold_eq := by rw [add_comm (sq rho) (1 - sq rho), sub_add_cancel]
        _ = E_cold_eq := one_mul _
  exact ⟨h_evol, h_cay.2.1, h_cay.2.2, h_fp⟩

/-- **Theorem 64.4 (`invented_constructive_four_point_rademacher_nyquist_realization`)**:
    **Constructive 4-Point Rademacher Finite-Ensemble Nyquist Realization (Zero Measure-Theory Axioms)**:
    Explicitly constructs a 4-state probability ensemble `Fin 4` (`p(s) = 1/4`) with orthogonal
    binary Rademacher thermal current realizations `(m64_rademacherNoiseWarm, m64_rademacherNoiseCold)`,
    proving non-vacuity of all uncorrelated dual-port Johnson-Nyquist covariance hypotheses
    purely inside `OrderedField F`! -/
theorem invented_constructive_four_point_rademacher_nyquist_realization
    (v0_det sigma_warm sigma_cold : F) :
    let p : Fin 4 → F := m64_rademacherPairProb
    let iw : Fin 4 → F := m64_rademacherNoiseWarm sigma_warm
    let ic : Fin 4 → F := m64_rademacherNoiseCold sigma_cold
    (∀ s : Fin 4, (0 : F) ≤ p s) ∧
    finSum 4 p = 1 ∧
    m64_ensExpect p iw = 0 ∧
    m64_ensExpect p ic = 0 ∧
    m64_ensExpect p (fun s => v0_det * iw s) = 0 ∧
    m64_ensExpect p (fun s => v0_det * ic s) = 0 ∧
    m64_ensExpect p (fun s => iw s * ic s) = 0 ∧
    m64_ensExpect p (fun s => sq (iw s)) = sq sigma_warm ∧
    m64_ensExpect p (fun s => sq (ic s)) = sq sigma_cold := by
  have h_q_pos : (0 : F) < (1 : F) / 4 := div_pos OrderedField.zero_lt_one four_pos
  have h_nonneg : ∀ s : Fin 4, (0 : F) ≤ m64_rademacherPairProb s :=
    fun _ => le_of_lt h_q_pos
  have h1111 : (((1 : F) + 1) + 1) + 1 = 4 := by
    show (((1 : F) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    exact add_assoc ((1 : F) + 1) 1 1
  have h_four_quarters : (((1 : F) / 4 + (1 : F) / 4) + (1 : F) / 4) + (1 : F) / 4 = 1 := by
    rw [← m64_add_div, ← m64_add_div, ← m64_add_div, h1111]
    exact m64_div_self four_ne_zero
  have h_sum_one : finSum 4 (m64_rademacherPairProb (F := F)) = 1 := by
    rw [m64_finSum_four]
    exact h_four_quarters
  have h_mean_w : m64_ensExpect m64_rademacherPairProb (m64_rademacherNoiseWarm sigma_warm) = 0 := by
    unfold m64_ensExpect
    rw [m64_finSum_four]
    show ((((1 : F) / 4) * sigma_warm + ((1 : F) / 4) * sigma_warm) +
          ((1 : F) / 4) * (-sigma_warm)) + ((1 : F) / 4) * (-sigma_warm) = 0
    rw [mul_neg, add_assoc (((1 : F) / 4) * sigma_warm + ((1 : F) / 4) * sigma_warm),
        ← neg_add, add_neg_cancel]
  have h_mean_c : m64_ensExpect m64_rademacherPairProb (m64_rademacherNoiseCold sigma_cold) = 0 := by
    unfold m64_ensExpect
    rw [m64_finSum_four]
    show ((((1 : F) / 4) * sigma_cold + ((1 : F) / 4) * (-sigma_cold)) +
          ((1 : F) / 4) * sigma_cold) + ((1 : F) / 4) * (-sigma_cold) = 0
    rw [mul_neg, add_neg_cancel, zero_add, add_neg_cancel]
  have h_vw :
      m64_ensExpect m64_rademacherPairProb
        (fun s => v0_det * m64_rademacherNoiseWarm sigma_warm s) = 0 := by
    rw [m64_ensExpect_const_mul, h_mean_w, mul_zero]
  have h_vc :
      m64_ensExpect m64_rademacherPairProb
        (fun s => v0_det * m64_rademacherNoiseCold sigma_cold s) = 0 := by
    rw [m64_ensExpect_const_mul, h_mean_c, mul_zero]
  have h_wc :
      m64_ensExpect m64_rademacherPairProb
        (fun s => m64_rademacherNoiseWarm sigma_warm s *
                  m64_rademacherNoiseCold sigma_cold s) = 0 := by
    unfold m64_ensExpect
    rw [m64_finSum_four]
    show ((((1 : F) / 4) * (sigma_warm * sigma_cold) +
           ((1 : F) / 4) * (sigma_warm * (-sigma_cold))) +
          ((1 : F) / 4) * ((-sigma_warm) * sigma_cold)) +
         ((1 : F) / 4) * ((-sigma_warm) * (-sigma_cold)) = 0
    rw [mul_neg sigma_warm sigma_cold, neg_mul sigma_warm sigma_cold,
        neg_mul_neg sigma_warm sigma_cold,
        mul_neg ((1 : F) / 4) (sigma_warm * sigma_cold),
        add_neg_cancel, zero_add, neg_add_cancel]
  have h_sq_w :
      m64_ensExpect m64_rademacherPairProb
        (fun s => sq (m64_rademacherNoiseWarm sigma_warm s)) = sq sigma_warm := by
    unfold m64_ensExpect
    rw [m64_finSum_four]
    show ((((1 : F) / 4) * sq sigma_warm + ((1 : F) / 4) * sq sigma_warm) +
          ((1 : F) / 4) * sq (-sigma_warm)) + ((1 : F) / 4) * sq (-sigma_warm) = sq sigma_warm
    rw [m64_sq_neg, ← add_mul, ← add_mul, ← add_mul, h_four_quarters, one_mul]
  have h_sq_c :
      m64_ensExpect m64_rademacherPairProb
        (fun s => sq (m64_rademacherNoiseCold sigma_cold s)) = sq sigma_cold := by
    unfold m64_ensExpect
    rw [m64_finSum_four]
    show ((((1 : F) / 4) * sq sigma_cold + ((1 : F) / 4) * sq (-sigma_cold)) +
          ((1 : F) / 4) * sq sigma_cold) + ((1 : F) / 4) * sq (-sigma_cold) = sq sigma_cold
    rw [m64_sq_neg, ← add_mul, ← add_mul, ← add_mul, h_four_quarters, one_mul]
  exact ⟨h_nonneg, h_sum_one, h_mean_w, h_mean_c, h_vw, h_vc, h_wc, h_sq_w, h_sq_c⟩

/-- **Theorem 64.5 (`invented_room_temperature_cold_damping_subthermal_noise_cooling`)**:
    **Simultaneous Bandwidth Widening AND Cryogenic Sub-`k_B T_amb` Mode Cooling on a `300 K` Workbench**:
    Whenever `0 < G_warm`, `0 < G_cold`, and `0 ≤ kB_T_cold < kB_T_amb`, coupling the cold-damping
    conductance `G_cold` onto a room-temperature (`300 K`) resonator/sensor simultaneously achieves:
    1. **Strict Bandwidth Widening** (`G_warm < G_tot = G_warm + G_cold`, faster transient settling!),
    2. **Exact Cooling Reduction Formula**:
       `kB_T_amb / 2 - E_cold_eq = (G_cold * (kB_T_amb - kB_T_cold)) / (2 * G_tot) > 0`,
    3. **Strict Sub-Thermal Noise Floor Shattering**:
       `E_cold_eq < kB_T_amb / 2` (mode energy strictly below room-temperature equipartition!),
    4. **Exact Residual Above Cold-Bath Floor**:
       `E_cold_eq - kB_T_cold / 2 = (G_warm * (kB_T_amb - kB_T_cold)) / (2 * G_tot) > 0`
       and `(0 : F) < E_cold_eq`. -/
theorem invented_room_temperature_cold_damping_subthermal_noise_cooling
    {G_warm G_cold kB_T_amb kB_T_cold : F}
    (hGw : (0 : F) < G_warm) (hGc : (0 : F) < G_cold)
    (hTc_nn : (0 : F) ≤ kB_T_cold) (hT_lt : kB_T_cold < kB_T_amb) :
    let G_tot := G_warm + G_cold
    let E_cold_eq := (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * G_tot)
    let dE_cooling := (G_cold * (kB_T_amb - kB_T_cold)) / (2 * G_tot)
    G_warm < G_tot ∧
    kB_T_amb / 2 - E_cold_eq = dE_cooling ∧
    (0 : F) < dE_cooling ∧
    E_cold_eq < kB_T_amb / 2 ∧
    E_cold_eq - kB_T_cold / 2 = (G_warm * (kB_T_amb - kB_T_cold)) / (2 * G_tot) ∧
    (0 : F) < E_cold_eq := by
  let G_tot := G_warm + G_cold
  have hG_tot : (0 : F) < G_tot := add_pos hGw hGc
  have hG_ne : G_tot ≠ 0 := ne_of_gt hG_tot
  have h2G_pos : (0 : F) < 2 * G_tot := OrderedField.mul_pos two_pos hG_tot
  have h_bw : G_warm < G_tot := by
    have h1 := OrderedField.add_lt_add_left hGc G_warm
    rw [add_zero] at h1
    exact h1
  have h_amb_half : kB_T_amb / 2 = ((G_warm + G_cold) * kB_T_amb) / (2 * G_tot) := by
    symm
    rw [mul_comm 2 G_tot, m64_mul_div_mul_left kB_T_amb two_ne_zero hG_ne]
  have h_cold_half : kB_T_cold / 2 = ((G_warm + G_cold) * kB_T_cold) / (2 * G_tot) := by
    symm
    rw [mul_comm 2 G_tot, m64_mul_div_mul_left kB_T_cold two_ne_zero hG_ne]
  have h_cool_eq :
      kB_T_amb / 2 - (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * G_tot) =
        (G_cold * (kB_T_amb - kB_T_cold)) / (2 * G_tot) := by
    rw [h_amb_half, ← m64_sub_div, add_mul G_warm G_cold kB_T_amb]
    have h_num :
        (G_warm * kB_T_amb + G_cold * kB_T_amb) - (G_warm * kB_T_amb + G_cold * kB_T_cold) =
          G_cold * (kB_T_amb - kB_T_cold) := by
      calc (G_warm * kB_T_amb + G_cold * kB_T_amb) - (G_warm * kB_T_amb + G_cold * kB_T_cold)
        _ = (G_warm * kB_T_amb - G_warm * kB_T_amb) +
              (G_cold * kB_T_amb - G_cold * kB_T_cold) := by
            rw [sub_eq_add_neg, neg_add, add_add_add_comm,
                ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = G_cold * (kB_T_amb - kB_T_cold) := by rw [sub_self, zero_add, ← mul_sub]
    rw [h_num]
  have h_dT_pos : (0 : F) < kB_T_amb - kB_T_cold := sub_pos_of_lt hT_lt
  have h_cool_pos : (0 : F) < (G_cold * (kB_T_amb - kB_T_cold)) / (2 * G_tot) :=
    div_pos (OrderedField.mul_pos hGc h_dT_pos) h2G_pos
  have h_subthermal : (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * G_tot) < kB_T_amb / 2 := by
    apply lt_of_sub_pos
    rw [h_cool_eq]
    exact h_cool_pos
  have h_resid_eq :
      (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * G_tot) - kB_T_cold / 2 =
        (G_warm * (kB_T_amb - kB_T_cold)) / (2 * G_tot) := by
    rw [h_cold_half, ← m64_sub_div, add_mul G_warm G_cold kB_T_cold]
    have h_num :
        (G_warm * kB_T_amb + G_cold * kB_T_cold) - (G_warm * kB_T_cold + G_cold * kB_T_cold) =
          G_warm * (kB_T_amb - kB_T_cold) := by
      calc (G_warm * kB_T_amb + G_cold * kB_T_cold) - (G_warm * kB_T_cold + G_cold * kB_T_cold)
        _ = (G_warm * kB_T_amb - G_warm * kB_T_cold) +
              (G_cold * kB_T_cold - G_cold * kB_T_cold) := by
            rw [sub_eq_add_neg, neg_add, add_add_add_comm,
                ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = G_warm * (kB_T_amb - kB_T_cold) := by rw [sub_self, add_zero, ← mul_sub]
    rw [h_num]
  have h_Tamb_pos : (0 : F) < kB_T_amb := by
    cases (le_iff_lt_or_eq 0 kB_T_cold).mp hTc_nn with
    | inl hc_pos => exact OrderedField.lt_trans hc_pos hT_lt
    | inr hc_zero =>
      rw [← hc_zero] at hT_lt
      exact hT_lt
  have h_E_pos : (0 : F) < (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * G_tot) :=
    div_pos (add_pos_of_pos_of_nonneg (OrderedField.mul_pos hGw h_Tamb_pos)
              (mul_nonneg (le_of_lt hGc) hTc_nn)) h2G_pos
  exact ⟨h_bw, h_cool_eq, h_cool_pos, h_subthermal, h_resid_eq, h_E_pos⟩

/-- **Theorem 64.6 (`invented_zero_kelvin_noiseless_port_arbitrary_cryogenic_floor_approach`)**:
    **Arbitrary Cryogenic Approach to the `0 K` Noise Floor on a `300 K` PCB (`kB_T_cold = 0`, `G_cold ≫ G_warm`)**:
    When `kB_T_cold = 0` (noiseless cold termination or ideal zero-noise capacitive feedback):
    1. `E_cold_eq(G_cold) = (G_warm / (G_warm + G_cold)) * (kB_T_amb / 2)`,
    2. Increasing `G_cold1 < G_cold2` strictly cools the mode further (`E_cold_eq(G_cold2) < E_cold_eq(G_cold1)`),
    3. For ANY arbitrarily small cryogenic target energy `0 < E_target < kB_T_amb / 2`, choosing any
       `G_cold > (G_warm * (kB_T_amb - 2 * E_target)) / (2 * E_target)` guarantees `(0 : F) < G_cold`
       AND drives the `300 K` PCB mode strictly below `E_target` (`E_cold_eq < E_target`)! -/
theorem invented_zero_kelvin_noiseless_port_arbitrary_cryogenic_floor_approach
    {G_warm G_cold1 G_cold2 G_cold kB_T_amb E_target : F}
    (hGw : (0 : F) < G_warm) (hTamb : (0 : F) < kB_T_amb)
    (hGc1 : (0 : F) < G_cold1) (hGc12 : G_cold1 < G_cold2)
    (hEt_pos : (0 : F) < E_target) (hEt_lt : E_target < kB_T_amb / 2)
    (hGc_thresh : (G_warm * (kB_T_amb - 2 * E_target)) / (2 * E_target) < G_cold) :
    let E0 (Gc : F) := (G_warm * kB_T_amb + Gc * (0 : F)) / (2 * (G_warm + Gc))
    E0 G_cold1 = (G_warm / (G_warm + G_cold1)) * (kB_T_amb / 2) ∧
    E0 G_cold2 < E0 G_cold1 ∧
    (0 : F) < G_cold ∧
    E0 G_cold < E_target := by
  have hGt1_pos : (0 : F) < G_warm + G_cold1 := add_pos hGw hGc1
  have hGt1_ne : G_warm + G_cold1 ≠ 0 := ne_of_gt hGt1_pos
  have h_ratio1 :
      (G_warm * kB_T_amb + G_cold1 * (0 : F)) / (2 * (G_warm + G_cold1)) =
        (G_warm / (G_warm + G_cold1)) * (kB_T_amb / 2) := by
    rw [mul_zero, add_zero, m64_div_mul_div hGt1_ne two_ne_zero, mul_comm (G_warm + G_cold1) 2]
  have h2Gt1_pos : (0 : F) < 2 * (G_warm + G_cold1) := OrderedField.mul_pos two_pos hGt1_pos
  have h2Gt2_pos : (0 : F) < 2 * (G_warm + G_cold2) :=
    OrderedField.mul_pos two_pos (add_pos hGw (OrderedField.lt_trans hGc1 hGc12))
  have h2Gt12_lt : 2 * (G_warm + G_cold1) < 2 * (G_warm + G_cold2) :=
    mul_lt_mul_of_pos_left (OrderedField.add_lt_add_left hGc12 G_warm) two_pos
  have h_mono :
      (G_warm * kB_T_amb + G_cold2 * (0 : F)) / (2 * (G_warm + G_cold2)) <
        (G_warm * kB_T_amb + G_cold1 * (0 : F)) / (2 * (G_warm + G_cold1)) := by
    rw [mul_zero, add_zero, mul_zero, add_zero]
    exact m64_div_lt_div_of_pos_left
      (OrderedField.mul_pos hGw hTamb) h2Gt1_pos h2Gt2_pos h2Gt12_lt
  have h2Et_pos : (0 : F) < 2 * E_target := OrderedField.mul_pos two_pos hEt_pos
  have h2Et_ne : 2 * E_target ≠ 0 := ne_of_gt h2Et_pos
  have h_2Et_lt : 2 * E_target < kB_T_amb := by
    have hm := mul_lt_mul_of_pos_left hEt_lt two_pos
    rw [mul_div_cancel_left kB_T_amb two_ne_zero] at hm
    exact hm
  have h_thresh_pos : (0 : F) < (G_warm * (kB_T_amb - 2 * E_target)) / (2 * E_target) :=
    div_pos (OrderedField.mul_pos hGw (sub_pos_of_lt h_2Et_lt)) h2Et_pos
  have hGc_pos : (0 : F) < G_cold := OrderedField.lt_trans h_thresh_pos hGc_thresh
  have hGt_pos : (0 : F) < G_warm + G_cold := add_pos hGw hGc_pos
  have h2Gt_pos : (0 : F) < 2 * (G_warm + G_cold) := OrderedField.mul_pos two_pos hGt_pos
  have h_mul_thresh : G_warm * (kB_T_amb - 2 * E_target) < G_cold * (2 * E_target) := by
    have hm := mul_lt_mul_of_pos_right hGc_thresh h2Et_pos
    rw [div_mul_cancel _ h2Et_ne] at hm
    exact hm
  have h_prod_lt : G_warm * kB_T_amb < (2 * (G_warm + G_cold)) * E_target := by
    have h1 := m64_add_lt_add_right h_mul_thresh (G_warm * (2 * E_target))
    rw [mul_sub G_warm kB_T_amb (2 * E_target), sub_add_cancel] at h1
    have h_r :
        G_cold * (2 * E_target) + G_warm * (2 * E_target) =
          (2 * (G_warm + G_cold)) * E_target := by
      rw [add_comm (G_cold * _) (G_warm * _), ← add_mul G_warm G_cold (2 * E_target),
          ← mul_assoc (G_warm + G_cold) 2 E_target, mul_comm (G_warm + G_cold) 2]
    rw [h_r] at h1
    exact h1
  have h_target :
      (G_warm * kB_T_amb + G_cold * (0 : F)) / (2 * (G_warm + G_cold)) < E_target := by
    rw [mul_zero, add_zero]
    have hd := m64_div_lt_div_of_pos_right h_prod_lt h2Gt_pos
    rw [mul_comm (2 * (G_warm + G_cold)) E_target,
        mul_div_cancel_right E_target (ne_of_gt h2Gt_pos)] at hd
    exact hd
  exact ⟨h_ratio1, h_mono, hGc_pos, h_target⟩

/-- **Theorem 64.7 (`invented_cold_damping_multi_step_geometric_cooling`)**:
    **Multi-Step Geometric Cooling Convergence Across `K` Implicit-Midpoint Steps**:
    For any energy sequence `E : Nat → F` evolving via `E (k + 1) = sq rho * E k + (1 - sq rho) * E_cold_eq`
    with `rho = (2 * C - dt * G_tot) / (2 * C + dt * G_tot)` (`C, dt, G_tot > 0`):
    1. Exact `K`-step closed-form error contraction:
       `E K - E_cold_eq = m64_powF (sq rho) K * (E 0 - E_cold_eq)`,
    2. Uniform contraction rate `(0 : F) ≤ sq rho ∧ sq rho < 1`,
    3. Starting from room-temperature thermal equilibrium `E 0 = kB_T_amb / 2 > E_cold_eq`,
       every step `K + 1` (`K ≥ 0`) sits monotonically inside the cryogenic window
       `E_cold_eq ≤ E (K + 1) ∧ E (K + 1) ≤ E K` AND strictly shatters the `300 K` thermal floor
       from the very first step onward (`E (K + 1) < kB_T_amb / 2`)! -/
theorem invented_cold_damping_multi_step_geometric_cooling
    {C dt G_tot E_cold_eq kB_T_amb : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt) (hG : (0 : F) < G_tot)
    (E : Nat → F)
    (h_step : ∀ k : Nat,
      E (k + 1) =
        sq ((2 * C - dt * G_tot) / (2 * C + dt * G_tot)) * E k +
        (1 - sq ((2 * C - dt * G_tot) / (2 * C + dt * G_tot))) * E_cold_eq) :
    let rho := (2 * C - dt * G_tot) / (2 * C + dt * G_tot)
    (0 : F) ≤ sq rho ∧
    sq rho < 1 ∧
    (∀ K : Nat, E K - E_cold_eq = m64_powF (sq rho) K * (E 0 - E_cold_eq)) ∧
    (E 0 = kB_T_amb / 2 → E_cold_eq < kB_T_amb / 2 →
      ∀ K : Nat,
        E_cold_eq ≤ E (K + 1) ∧
        E (K + 1) ≤ E K ∧
        E (K + 1) < kB_T_amb / 2) := by
  let rho := (2 * C - dt * G_tot) / (2 * C + dt * G_tot)
  have h_cay := m64_cayley_contraction_identity hC hdt hG
  have h_one_step : ∀ k : Nat, E (k + 1) - E_cold_eq = sq rho * (E k - E_cold_eq) := by
    intro k
    rw [h_step k]
    calc (sq rho * E k + (1 - sq rho) * E_cold_eq) - E_cold_eq
      _ = (sq rho * E k + (E_cold_eq - sq rho * E_cold_eq)) - E_cold_eq := by
          rw [sub_mul, one_mul]
      _ = ((sq rho * E k - sq rho * E_cold_eq) + E_cold_eq) - E_cold_eq := by
          rw [sub_eq_add_neg E_cold_eq _, add_comm E_cold_eq _, ← add_assoc, ← sub_eq_add_neg]
      _ = sq rho * (E k - E_cold_eq) := by rw [add_sub_cancel, ← mul_sub]
  have h_geom : ∀ K : Nat, E K - E_cold_eq = m64_powF (sq rho) K * (E 0 - E_cold_eq) := by
    intro K
    induction K with
    | zero =>
      show E 0 - E_cold_eq = 1 * (E 0 - E_cold_eq)
      rw [one_mul]
    | succ k ih =>
      calc E (k + 1) - E_cold_eq
        _ = sq rho * (E k - E_cold_eq) := h_one_step k
        _ = sq rho * (m64_powF (sq rho) k * (E 0 - E_cold_eq)) := by rw [ih]
        _ = (m64_powF (sq rho) k * sq rho) * (E 0 - E_cold_eq) := by
            rw [← mul_assoc (sq rho), mul_comm (sq rho) (m64_powF (sq rho) k)]
        _ = m64_powF (sq rho) (k + 1) * (E 0 - E_cold_eq) := rfl
  refine ⟨h_cay.2.1, h_cay.2.2, h_geom, ?_⟩
  intro hE0 h_lt K
  have h_d0_pos : (0 : F) < E 0 - E_cold_eq := by
    rw [hE0]
    exact sub_pos_of_lt h_lt
  have h_floor : E_cold_eq ≤ E (K + 1) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_geom (K + 1)]
    exact mul_nonneg (m64_powF_nonneg h_cay.2.1 (K + 1)) (le_of_lt h_d0_pos)
  have h_monotone : E (K + 1) ≤ E K := by
    apply hyst_sub_nonneg_iff.mp
    have h_diff : E K - E (K + 1) = (E K - E_cold_eq) - (E (K + 1) - E_cold_eq) := by
      rw [sub_eq_add_neg (E K - E_cold_eq), neg_sub, sub_add_sub_cancel]
    rw [h_diff, h_geom K, h_geom (K + 1), ← sub_mul]
    exact mul_nonneg
      (hyst_sub_nonneg_iff.mpr (m64_powF_succ_le h_cay.2.1 (le_of_lt h_cay.2.2) K))
      (le_of_lt h_d0_pos)
  have h_below_amb : E (K + 1) < kB_T_amb / 2 := by
    apply lt_of_sub_pos
    have h_diff : kB_T_amb / 2 - E (K + 1) = (E 0 - E_cold_eq) - (E (K + 1) - E_cold_eq) := by
      rw [hE0, sub_eq_add_neg (kB_T_amb / 2 - E_cold_eq), neg_sub, sub_add_sub_cancel]
    have h_factor :
        (E 0 - E_cold_eq) - (E (K + 1) - E_cold_eq) =
          (1 - m64_powF (sq rho) (K + 1)) * (E 0 - E_cold_eq) := by
      rw [h_geom (K + 1), sub_mul, one_mul]
    rw [h_diff, h_factor]
    exact OrderedField.mul_pos
      (sub_pos_of_lt (m64_powF_succ_lt_one h_cay.2.1 h_cay.2.2 K))
      h_d0_pos
  exact ⟨h_floor, h_monotone, h_below_amb⟩

/-- **Theorem 64.8 (`invented_lossless_transmission_line_wave_port_radiative_cold_damper`)**:
    **Lossless Characteristic-Admittance Wave-Port / Circulator Radiative Cold-Damper Synthesis**:
    Coupling a `300 K` sensor node (`C > 0`, intrinsic warm loss `G_warm > 0` at `kB_T_amb`) to a
    lossless transmission-line / circulator wave-port of characteristic admittance `Y_0 > 0`
    (`v = v_fwd + v_rev`, `i_port = Y_0 * (v_fwd - v_rev)`) whose incoming wave `v_rev` arrives from
    a remote cold sky-horn or cryogenic termination at `0 ≤ kB_T_rad < kB_T_amb`:
    1. Synthesizes exact Norton damping current `i_port = Y_0 * v - 2 * Y_0 * v_rev` (`G_cold = Y_0 > 0`),
    2. Maps incoming wave variance `E[v_rev²] = kB_T_rad / ((2 * Y_0) * dt)` identically to Nyquist
       current variance `E[(2 * Y_0 * v_rev)²] = ((2 * Y_0) * kB_T_rad) / dt`,
    3. Cools steady-state capacitor energy strictly below `kB_T_amb / 2`, AND when over-coupled
       (`G_warm < Y_0`) into a noiseless wave sink (`kB_T_rad = 0`), shatters **half** the room-temperature
       floor (`E_wave_eq < kB_T_amb / 4`) while more than doubling bandwidth (`2 * G_warm < G_warm + Y_0`)! -/
theorem invented_lossless_transmission_line_wave_port_radiative_cold_damper {Omega : Nat}
    {Y_0 G_warm kB_T_amb kB_T_rad dt v_fwd_det v_rev_det : F}
    (hY0 : (0 : F) < Y_0) (hGw : (0 : F) < G_warm) (hdt : (0 : F) < dt)
    (hTrad_nn : (0 : F) ≤ kB_T_rad) (hTrad_lt : kB_T_rad < kB_T_amb)
    (p v_rev : Fin Omega → F)
    (h_wave_var : m64_ensExpect p (fun s => sq (v_rev s)) = kB_T_rad / ((2 * Y_0) * dt)) :
    let v_port := v_fwd_det + v_rev_det
    let i_port := Y_0 * (v_fwd_det - v_rev_det)
    let i_N_rad := fun s : Fin Omega => (2 * Y_0) * v_rev s
    let E_wave_eq := (G_warm * kB_T_amb + Y_0 * kB_T_rad) / (2 * (G_warm + Y_0))
    let E_wave_zero := (G_warm * kB_T_amb + Y_0 * (0 : F)) / (2 * (G_warm + Y_0))
    i_port = Y_0 * v_port - (2 * Y_0) * v_rev_det ∧
    m64_ensExpect p (fun s => sq (i_N_rad s)) = ((2 * Y_0) * kB_T_rad) / dt ∧
    E_wave_eq < kB_T_amb / 2 ∧
    (G_warm < Y_0 → 2 * G_warm < G_warm + Y_0 ∧ E_wave_zero < kB_T_amb / 4) := by
  have h2Y0_ne : 2 * Y_0 ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hY0)
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h_norton :
      Y_0 * (v_fwd_det - v_rev_det) = Y_0 * (v_fwd_det + v_rev_det) - (2 * Y_0) * v_rev_det := by
    calc Y_0 * (v_fwd_det - v_rev_det)
      _ = Y_0 * v_fwd_det - Y_0 * v_rev_det := mul_sub Y_0 v_fwd_det v_rev_det
      _ = (Y_0 * v_fwd_det + (Y_0 * v_rev_det - Y_0 * v_rev_det)) - Y_0 * v_rev_det := by
          rw [sub_self, add_zero]
      _ = (Y_0 * v_fwd_det + Y_0 * v_rev_det) - (Y_0 * v_rev_det + Y_0 * v_rev_det) := by
          rw [sub_eq_add_neg (Y_0 * v_rev_det), sub_eq_add_neg _ (Y_0 * v_rev_det),
              ← add_assoc (Y_0 * v_fwd_det) (Y_0 * v_rev_det) (-(Y_0 * v_rev_det)),
              add_assoc (Y_0 * v_fwd_det + Y_0 * v_rev_det),
              ← neg_add, ← sub_eq_add_neg]
      _ = Y_0 * (v_fwd_det + v_rev_det) - (2 * Y_0) * v_rev_det := by
          rw [← mul_add Y_0 v_fwd_det v_rev_det, ← m64_two_mul (Y_0 * v_rev_det),
              ← mul_assoc 2 Y_0 v_rev_det]
  have h_nyquist :
      m64_ensExpect p (fun s => sq ((2 * Y_0) * v_rev s)) = ((2 * Y_0) * kB_T_rad) / dt := by
    calc m64_ensExpect p (fun s => sq ((2 * Y_0) * v_rev s))
      _ = m64_ensExpect p (fun s => sq (2 * Y_0) * sq (v_rev s)) :=
          m64_ensExpect_congr p (fun s => m64_sq_mul (2 * Y_0) (v_rev s))
      _ = sq (2 * Y_0) * m64_ensExpect p (fun s => sq (v_rev s)) :=
          m64_ensExpect_const_mul p (sq (2 * Y_0)) _
      _ = ((2 * Y_0) * (2 * Y_0)) * (kB_T_rad / ((2 * Y_0) * dt)) := by
          rw [h_wave_var]; rfl
      _ = ((2 * Y_0) * ((2 * Y_0) * kB_T_rad)) / ((2 * Y_0) * dt) := by
          rw [m64_mul_div_assoc, mul_assoc (2 * Y_0) (2 * Y_0) kB_T_rad]
      _ = ((2 * Y_0) * kB_T_rad) / dt :=
          m64_mul_div_mul_left ((2 * Y_0) * kB_T_rad) hdt_ne h2Y0_ne
  have h_sub :=
    (invented_room_temperature_cold_damping_subthermal_noise_cooling
      hGw hY0 hTrad_nn hTrad_lt).2.2.2.1
  refine ⟨h_norton, h_nyquist, h_sub, ?_⟩
  intro h_over
  have h_bw2 : 2 * G_warm < G_warm + Y_0 := by
    rw [m64_two_mul]
    exact OrderedField.add_lt_add_left h_over G_warm
  have hTamb_pos : (0 : F) < kB_T_amb := by
    cases (le_iff_lt_or_eq 0 kB_T_rad).mp hTrad_nn with
    | inl hp => exact OrderedField.lt_trans hp hTrad_lt
    | inr hz => rw [← hz] at hTrad_lt; exact hTrad_lt
  have h2Gt_pos : (0 : F) < 2 * (G_warm + Y_0) :=
    OrderedField.mul_pos two_pos (add_pos hGw hY0)
  have h_4Gw_lt : 4 * G_warm < 2 * (G_warm + Y_0) := by
    rw [m64_four_eq_two_mul_two, mul_assoc 2 2 G_warm]
    exact mul_lt_mul_of_pos_left h_bw2 two_pos
  have h_quarter :
      (G_warm * kB_T_amb + Y_0 * (0 : F)) / (2 * (G_warm + Y_0)) < kB_T_amb / 4 := by
    rw [mul_zero, add_zero]
    have h1 :
        (G_warm * kB_T_amb) / (2 * (G_warm + Y_0)) < (G_warm * kB_T_amb) / (4 * G_warm) :=
      m64_div_lt_div_of_pos_left
        (OrderedField.mul_pos hGw hTamb_pos)
        (OrderedField.mul_pos four_pos hGw) h2Gt_pos h_4Gw_lt
    have h2 : (G_warm * kB_T_amb) / (4 * G_warm) = kB_T_amb / 4 := by
      rw [mul_comm 4 G_warm, m64_mul_div_mul_left kB_T_amb four_ne_zero (ne_of_gt hGw)]
    rw [h2] at h1
    exact h1
  exact ⟨h_bw2, h_quarter⟩

/-- **Theorem 64.9 (`invented_capacitive_differentiator_feedback_loop_conductance_synthesis`)**:
    **Capacitive Differentiator / Transconductance Feedback Loop Conductance & Effective Temperature Synthesis**:
    Formalizes the concrete `300 K` benchtop active cold-damper circuit on sensor capacitor `C_s > 0`:
    1. An inverting low-noise sense amplifier `v_amp = -A_v * v` (`A_v > 0`) driving feedback
       transconductance / differentiator-integrator transfer `G_fb > 0` alongside feedback capacitor
       `C_fb ≥ 0` transforms discrete implicit-midpoint node KCL into a damped tank with Miller
       capacitance `C_tot = C_s + (1 + A_v) * C_fb > 0` and synthesized active damping conductance
       `G_act = A_v * G_fb > 0` (zero `300 K` physical damping resistor on the sensor node!),
    2. Amplifier input-referred voltage noise spectral density `S_en ≥ 0` injected through `G_act`
       exhibits effective cold-damping noise temperature `kB_T_eff_fb = (G_act * S_en) / 2`,
       satisfying `0 ≤ kB_T_eff_fb < kB_T_amb` whenever `S_en < (2 * kB_T_amb) / (A_v * G_fb)`! -/
theorem invented_capacitive_differentiator_feedback_loop_conductance_synthesis
    {C_s C_fb A_v G_fb G_warm dt v0 v1 i_in S_en kB_T_amb : F}
    (hCs : (0 : F) < C_s) (hCfb : (0 : F) ≤ C_fb)
    (hAv : (0 : F) < A_v) (hGfb : (0 : F) < G_fb)
    (hSen_nn : (0 : F) ≤ S_en)
    (hSen_low : S_en < (2 * kB_T_amb) / (A_v * G_fb))
    (h_node_kcl :
      C_s * (v1 - v0) + C_fb * ((v1 - (-A_v * v1)) - (v0 - (-A_v * v0))) +
        dt * (G_warm * ((v1 + v0) / 2) + G_fb * (-(-A_v * ((v1 + v0) / 2)))) =
      dt * i_in) :
    let C_tot := C_s + (1 + A_v) * C_fb
    let G_act := A_v * G_fb
    let kB_T_eff_fb := (G_act * S_en) / 2
    (0 : F) < C_tot ∧
    (0 : F) < G_act ∧
    C_tot * (v1 - v0) + dt * ((G_warm + G_act) * ((v1 + v0) / 2)) = dt * i_in ∧
    (2 * G_act) * kB_T_eff_fb = sq G_act * S_en ∧
    (0 : F) ≤ kB_T_eff_fb ∧
    kB_T_eff_fb < kB_T_amb := by
  have h1Av_pos : (0 : F) < 1 + A_v := add_pos OrderedField.zero_lt_one hAv
  have hCtot_pos : (0 : F) < C_s + (1 + A_v) * C_fb :=
    add_pos_of_pos_of_nonneg hCs (mul_nonneg (le_of_lt h1Av_pos) hCfb)
  have hGact_pos : (0 : F) < A_v * G_fb := OrderedField.mul_pos hAv hGfb
  have hGact_ne : A_v * G_fb ≠ 0 := ne_of_gt hGact_pos
  have h_miller :
      C_s * (v1 - v0) + C_fb * ((v1 - (-A_v * v1)) - (v0 - (-A_v * v0))) =
        (C_s + (1 + A_v) * C_fb) * (v1 - v0) := by
    have h_v : ∀ v : F, v - (-A_v * v) = (1 + A_v) * v := by
      intro v
      rw [neg_mul, sub_eq_add_neg, neg_neg, add_mul, one_mul]
    rw [h_v v1, h_v v0, ← mul_sub (1 + A_v) v1 v0,
        ← mul_assoc C_fb (1 + A_v) (v1 - v0), mul_comm C_fb (1 + A_v),
        ← add_mul C_s ((1 + A_v) * C_fb) (v1 - v0)]
  have h_damp :
      G_warm * ((v1 + v0) / 2) + G_fb * (-(-A_v * ((v1 + v0) / 2))) =
        (G_warm + A_v * G_fb) * ((v1 + v0) / 2) := by
    rw [neg_mul A_v _, neg_neg, ← mul_assoc G_fb A_v _, mul_comm G_fb A_v, ← add_mul]
  have h_kcl_out :
      (C_s + (1 + A_v) * C_fb) * (v1 - v0) +
        dt * ((G_warm + A_v * G_fb) * ((v1 + v0) / 2)) = dt * i_in := by
    rw [← h_miller, ← h_damp]
    exact h_node_kcl
  have h_psd : (2 * (A_v * G_fb)) * (((A_v * G_fb) * S_en) / 2) = sq (A_v * G_fb) * S_en := by
    calc (2 * (A_v * G_fb)) * (((A_v * G_fb) * S_en) / 2)
      _ = (A_v * G_fb) * (2 * (((A_v * G_fb) * S_en) / 2)) := by
          rw [mul_comm 2 (A_v * G_fb), mul_assoc]
      _ = (A_v * G_fb) * ((A_v * G_fb) * S_en) := by rw [mul_div_cancel_left _ two_ne_zero]
      _ = sq (A_v * G_fb) * S_en := (mul_assoc (A_v * G_fb) (A_v * G_fb) S_en).symm
  have h_Teff_nn : (0 : F) ≤ ((A_v * G_fb) * S_en) / 2 :=
    m64_div_nonneg (mul_nonneg (le_of_lt hGact_pos) hSen_nn) two_pos
  have h_Teff_lt : ((A_v * G_fb) * S_en) / 2 < kB_T_amb := by
    have hm := mul_lt_mul_of_pos_left hSen_low hGact_pos
    rw [mul_div_cancel_left (2 * kB_T_amb) hGact_ne] at hm
    have hd := m64_div_lt_div_of_pos_right hm two_pos
    rw [mul_comm 2 kB_T_amb, mul_div_cancel_right kB_T_amb two_ne_zero] at hd
    exact hd
  exact ⟨hCtot_pos, hGact_pos, h_kcl_out, h_psd, h_Teff_nn, h_Teff_lt⟩

/-- **Theorem 64.10 (`invented_capacitive_feedback_active_cold_damper_snr_and_cooling`)**:
    **Capacitive Velocity-Feedback Active Cold-Damper Sub-Thermal Variance & SNR Superiority Theorem**:
    For a room-temperature sensor (`C_tot > 0`, intrinsic loss `G_warm > 0` at `kB_T_amb`) driven by
    force/current signal `I_sig ≠ 0` and actively damped by capacitive-feedback transconductance
    `G_act = A_v * G_fb > 0` with feedback noise temperature `0 ≤ kB_T_eff_fb < kB_T_amb`:
    1. **Bandwidth Widening**: `G_warm < G_warm + G_act`,
    2. **Sub-Thermal Integrated Voltage Variance**:
       `Var_v_active = (G_warm * kB_T_amb + G_act * kB_T_eff_fb) / (C_tot * (G_warm + G_act)) < kB_T_amb / C_tot`,
    3. **Strict Force/Current SNR Improvement over Bandwidth-Matched Passive Warm Damping**:
       Compared against a `300 K` passive resistor damped to the **exact same wide bandwidth `G_warm + G_act`**,
       `SNR_passive_matched_bw < SNR_active_cold_damped` with exact gain ratio
       `SNR_active_cold_damped / SNR_passive_matched_bw = ((G_warm + G_act) * kB_T_amb) / (G_warm * kB_T_amb + G_act * kB_T_eff_fb)`,
    4. **100% Intrinsic SNR Preservation in the Noiseless Feedback Limit (`kB_T_eff_fb = 0`)**:
       `SNR_active_noiseless = sq I_sig / ((2 * G_warm) * kB_T_amb) = SNR_intrinsic_undamped`
       independent of `A_v` and `G_fb`! -/
theorem invented_capacitive_feedback_active_cold_damper_snr_and_cooling
    {C_tot G_warm A_v G_fb kB_T_amb kB_T_eff_fb I_sig : F}
    (hC : (0 : F) < C_tot) (hGw : (0 : F) < G_warm)
    (hAv : (0 : F) < A_v) (hGfb : (0 : F) < G_fb)
    (hTeff_nn : (0 : F) ≤ kB_T_eff_fb) (hTeff_lt : kB_T_eff_fb < kB_T_amb)
    (hIsig : I_sig ≠ 0) :
    let G_act := A_v * G_fb
    let G_tot := G_warm + G_act
    let Var_v_active := (G_warm * kB_T_amb + G_act * kB_T_eff_fb) / (C_tot * G_tot)
    let S_I_active := 2 * (G_warm * kB_T_amb + G_act * kB_T_eff_fb)
    let S_I_passive_matched := (2 * G_tot) * kB_T_amb
    let V_sig_dc := I_sig / G_tot
    let S_v_active_dc := S_I_active / sq G_tot
    let SNR_active := sq V_sig_dc / S_v_active_dc
    let SNR_passive_matched := sq I_sig / S_I_passive_matched
    let SNR_active_noiseless := sq I_sig / (2 * (G_warm * kB_T_amb + G_act * (0 : F)))
    let SNR_intrinsic_undamped := sq I_sig / ((2 * G_warm) * kB_T_amb)
    G_warm < G_tot ∧
    Var_v_active < kB_T_amb / C_tot ∧
    SNR_active = sq I_sig / S_I_active ∧
    SNR_passive_matched < SNR_active ∧
    SNR_active / SNR_passive_matched =
      (G_tot * kB_T_amb) / (G_warm * kB_T_amb + G_act * kB_T_eff_fb) ∧
    SNR_active_noiseless = SNR_intrinsic_undamped := by
  let G_act := A_v * G_fb
  let G_tot := G_warm + G_act
  have hGact : (0 : F) < G_act := OrderedField.mul_pos hAv hGfb
  have hGtot : (0 : F) < G_tot := add_pos hGw hGact
  have hGtot_ne : G_tot ≠ 0 := ne_of_gt hGtot
  have hGtot_sq_ne : sq G_tot ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hGtot_ne)
  have hTamb_pos : (0 : F) < kB_T_amb := by
    cases (le_iff_lt_or_eq 0 kB_T_eff_fb).mp hTeff_nn with
    | inl hp => exact OrderedField.lt_trans hp hTeff_lt
    | inr hz => rw [← hz] at hTeff_lt; exact hTeff_lt
  have h_bw : G_warm < G_tot := by
    have h1 := OrderedField.add_lt_add_left hGact G_warm
    rw [add_zero] at h1
    exact h1
  have hW_pos : (0 : F) < G_warm * kB_T_amb + G_act * kB_T_eff_fb :=
    add_pos_of_pos_of_nonneg (OrderedField.mul_pos hGw hTamb_pos)
      (mul_nonneg (le_of_lt hGact) hTeff_nn)
  have hW_lt : G_warm * kB_T_amb + G_act * kB_T_eff_fb < G_tot * kB_T_amb := by
    rw [add_mul G_warm G_act kB_T_amb]
    exact OrderedField.add_lt_add_left (mul_lt_mul_of_pos_left hTeff_lt hGact) (G_warm * kB_T_amb)
  have h_var_lt :
      (G_warm * kB_T_amb + G_act * kB_T_eff_fb) / (C_tot * G_tot) < kB_T_amb / C_tot := by
    have hd := m64_div_lt_div_of_pos_right hW_lt (OrderedField.mul_pos hC hGtot)
    have h_amb_c : (G_tot * kB_T_amb) / (C_tot * G_tot) = kB_T_amb / C_tot := by
      rw [mul_comm C_tot G_tot, m64_mul_div_mul_left kB_T_amb (ne_of_gt hC) hGtot_ne]
    rw [h_amb_c] at hd
    exact hd
  let S_I_act := 2 * (G_warm * kB_T_amb + G_act * kB_T_eff_fb)
  let S_I_pas := (2 * G_tot) * kB_T_amb
  have hSI_act_pos : (0 : F) < S_I_act := OrderedField.mul_pos two_pos hW_pos
  have hSI_act_ne : S_I_act ≠ 0 := ne_of_gt hSI_act_pos
  have hSI_pas_pos : (0 : F) < S_I_pas :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hGtot) hTamb_pos
  have hSI_pas_ne : S_I_pas ≠ 0 := ne_of_gt hSI_pas_pos
  have h_snr_eq :
      sq (I_sig / G_tot) / (S_I_act / sq G_tot) = sq I_sig / S_I_act := by
    have h_sv_ne : S_I_act / sq G_tot ≠ 0 :=
      ne_of_gt (div_pos hSI_act_pos (sq_pos_of_ne_zero hGtot_ne))
    apply eq_of_mul_right_cancel h_sv_ne
    rw [div_mul_cancel _ h_sv_ne,
        m64_div_mul_div hSI_act_ne hGtot_sq_ne,
        mul_comm (sq I_sig) S_I_act,
        m64_mul_div_mul_left (sq I_sig) hGtot_sq_ne hSI_act_ne,
        m64_sq_div hGtot_ne]
  have hSI_lt : S_I_act < S_I_pas := by
    show 2 * (G_warm * kB_T_amb + G_act * kB_T_eff_fb) < (2 * G_tot) * kB_T_amb
    rw [mul_assoc 2 G_tot kB_T_amb]
    exact mul_lt_mul_of_pos_left hW_lt two_pos
  have h_snr_lt : sq I_sig / S_I_pas < sq (I_sig / G_tot) / (S_I_act / sq G_tot) := by
    rw [h_snr_eq]
    exact m64_div_lt_div_of_pos_left (sq_pos_of_ne_zero hIsig) hSI_act_pos hSI_pas_pos hSI_lt
  have h_snr_ratio :
      (sq (I_sig / G_tot) / (S_I_act / sq G_tot)) / (sq I_sig / S_I_pas) =
        (G_tot * kB_T_amb) / (G_warm * kB_T_amb + G_act * kB_T_eff_fb) := by
    rw [h_snr_eq]
    have h_pas_snr_ne : sq I_sig / S_I_pas ≠ 0 :=
      ne_of_gt (div_pos (sq_pos_of_ne_zero hIsig) hSI_pas_pos)
    have h_quot : (sq I_sig / S_I_act) / (sq I_sig / S_I_pas) = S_I_pas / S_I_act := by
      apply eq_of_mul_right_cancel h_pas_snr_ne
      rw [div_mul_cancel _ h_pas_snr_ne,
          m64_div_mul_div hSI_act_ne hSI_pas_ne,
          mul_comm S_I_pas (sq I_sig),
          m64_mul_div_mul_right (sq I_sig) hSI_act_ne hSI_pas_ne]
    rw [h_quot]
    show ((2 * G_tot) * kB_T_amb) / (2 * (G_warm * kB_T_amb + G_act * kB_T_eff_fb)) =
         (G_tot * kB_T_amb) / (G_warm * kB_T_amb + G_act * kB_T_eff_fb)
    rw [mul_assoc 2 G_tot kB_T_amb,
        m64_mul_div_mul_left (G_tot * kB_T_amb) (ne_of_gt hW_pos) two_ne_zero]
  have h_noiseless :
      sq I_sig / (2 * (G_warm * kB_T_amb + G_act * (0 : F))) =
        sq I_sig / ((2 * G_warm) * kB_T_amb) := by
    rw [mul_zero, add_zero, mul_assoc 2 G_warm kB_T_amb]
  exact ⟨h_bw, h_var_lt, h_snr_eq, h_snr_lt, h_snr_ratio, h_noiseless⟩

/-- **Theorem 64.11 (`invented_cold_damping_clausius_entropy_export_compliance`)**:
    **Second-Law Clausius Compliance of Benchtop Electronic / Radiative Mode Cooling**:
    Proves why cooling a `300 K` room-temperature circuit mode strictly below `300 K` does NOT
    violate the Second Law of Thermodynamics:
    1. Under dual-port stochastic node KCL `(G_warm + G_cold) * v(s) = i_N_warm(s) + i_N_cold(s)`
       with uncorrelated Nyquist sources (`E[i_N_warm²] = (2 G_warm kB_T_amb) / dt`,
       `E[i_N_cold²] = (2 G_cold kB_T_cold) / dt`, `E[i_N_warm · i_N_cold] = 0`), net stochastic
       fluctuation power is continuously extracted from the warm `300 K` port into the cold port:
       `P_export = E[v · (i_N_warm - G_warm v)] = E[v · (G_cold v - i_N_cold)]`
       `         = ((2 * G_warm * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold) > 0`!
    2. Across step `dt > 0` with `0 < kB_T_cold < kB_T_amb`, total universe Clausius entropy change
       `dS_univ = dt * P_export * (1 / kB_T_cold - 1 / kB_T_amb)` equals the positive-definite square
       `((2 * G_warm * G_cold) / sq G_tot) * (sq (kB_T_amb - kB_T_cold) / (kB_T_amb * kB_T_cold)) > 0`! -/
theorem invented_cold_damping_clausius_entropy_export_compliance {Omega : Nat}
    {G_warm G_cold kB_T_amb kB_T_cold dt : F}
    (hGw : (0 : F) < G_warm) (hGc : (0 : F) < G_cold) (hdt : (0 : F) < dt)
    (hTc_pos : (0 : F) < kB_T_cold) (hT_lt : kB_T_cold < kB_T_amb)
    (p v i_N_warm i_N_cold : Fin Omega → F)
    (h_var_w : m64_ensExpect p (fun s => sq (i_N_warm s)) = ((2 * G_warm) * kB_T_amb) / dt)
    (h_var_c : m64_ensExpect p (fun s => sq (i_N_cold s)) = ((2 * G_cold) * kB_T_cold) / dt)
    (h_uncorr : m64_ensExpect p (fun s => i_N_warm s * i_N_cold s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G_warm + G_cold) * v s = i_N_warm s + i_N_cold s) :
    let G_tot := G_warm + G_cold
    let P_export := m64_ensExpect p (fun s => v s * (i_N_warm s - G_warm * v s))
    let P_cold_abs := m64_ensExpect p (fun s => v s * (G_cold * v s - i_N_cold s))
    let dS_univ := (dt * P_export) * ((1 : F) / kB_T_cold - (1 : F) / kB_T_amb)
    P_cold_abs = P_export ∧
    P_export = (((2 * G_warm) * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold) ∧
    (0 : F) < P_export ∧
    dS_univ = (((2 * G_warm) * G_cold) / sq G_tot) *
                (sq (kB_T_amb - kB_T_cold) / (kB_T_amb * kB_T_cold)) ∧
    (0 : F) < dS_univ := by
  let G_tot := G_warm + G_cold
  have hGtot : (0 : F) < G_tot := add_pos hGw hGc
  have hGtot_ne : G_tot ≠ 0 := ne_of_gt hGtot
  have hGtot_sq_pos : (0 : F) < sq G_tot := sq_pos_of_ne_zero hGtot_ne
  have hGtot_sq_ne : sq G_tot ≠ 0 := ne_of_gt hGtot_sq_pos
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have hTamb_pos : (0 : F) < kB_T_amb := OrderedField.lt_trans hTc_pos hT_lt
  have h_port_balance :
      m64_ensExpect p (fun s => v s * (G_cold * v s - i_N_cold s)) =
        m64_ensExpect p (fun s => v s * (i_N_warm s - G_warm * v s)) := by
    apply m64_ensExpect_congr p
    intro s
    have h_curr : G_cold * v s - i_N_cold s = i_N_warm s - G_warm * v s := by
      have hk := h_kcl s
      rw [add_mul G_warm G_cold (v s)] at hk
      calc G_cold * v s - i_N_cold s
        _ = ((G_warm * v s + G_cold * v s) - G_warm * v s) - i_N_cold s := by
            rw [add_comm (G_warm * v s) (G_cold * v s), add_sub_cancel]
        _ = ((i_N_warm s + i_N_cold s) - G_warm * v s) - i_N_cold s := by rw [hk]
        _ = i_N_warm s - G_warm * v s := by
            rw [sub_eq_add_neg (i_N_warm s + i_N_cold s), sub_eq_add_neg _ (i_N_cold s),
                add_assoc (i_N_warm s) (i_N_cold s) (-(G_warm * v s)),
                add_comm (i_N_cold s) (-(G_warm * v s)),
                ← add_assoc (i_N_warm s) (-(G_warm * v s)) (i_N_cold s),
                add_assoc (i_N_warm s + (-(G_warm * v s))) (i_N_cold s) (-(i_N_cold s)),
                add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [h_curr]
  have h_ptwise : ∀ s : Fin Omega,
      v s * (i_N_warm s - G_warm * v s) =
        (inv (sq G_tot)) *
          ((G_cold * sq (i_N_warm s) + (G_cold - G_warm) * (i_N_warm s * i_N_cold s)) -
           G_warm * sq (i_N_cold s)) := by
    intro s
    have hv : v s = (i_N_warm s + i_N_cold s) / G_tot := by
      apply m64_eq_of_mul_left_cancel hGtot_ne
      rw [h_kcl s, mul_div_cancel_left _ hGtot_ne]
    have hiw : i_N_warm s - G_warm * v s = (G_cold * i_N_warm s - G_warm * i_N_cold s) / G_tot := by
      rw [hv]
      calc i_N_warm s - G_warm * ((i_N_warm s + i_N_cold s) / G_tot)
        _ = (G_tot * i_N_warm s) / G_tot - (G_warm * (i_N_warm s + i_N_cold s)) / G_tot := by
            rw [mul_comm G_tot (i_N_warm s), mul_div_cancel_right (i_N_warm s) hGtot_ne,
                m64_mul_div_assoc]
        _ = ((G_warm * i_N_warm s + G_cold * i_N_warm s) -
             (G_warm * i_N_warm s + G_warm * i_N_cold s)) / G_tot := by
            rw [← m64_sub_div, add_mul G_warm G_cold (i_N_warm s),
                mul_add G_warm (i_N_warm s) (i_N_cold s)]
        _ = (G_cold * i_N_warm s - G_warm * i_N_cold s) / G_tot := by
            have hc :
                (G_warm * i_N_warm s + G_cold * i_N_warm s) -
                  (G_warm * i_N_warm s + G_warm * i_N_cold s) =
                G_cold * i_N_warm s - G_warm * i_N_cold s := by
              rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add,
                  ← sub_eq_add_neg]
            rw [hc]
    rw [hiw, hv, m64_div_mul_div hGtot_ne hGtot_ne]
    have h_quad :
        (i_N_warm s + i_N_cold s) * (G_cold * i_N_warm s - G_warm * i_N_cold s) =
          (G_cold * sq (i_N_warm s) + (G_cold - G_warm) * (i_N_warm s * i_N_cold s)) -
          G_warm * sq (i_N_cold s) := by
      unfold sq
      calc (i_N_warm s + i_N_cold s) * (G_cold * i_N_warm s - G_warm * i_N_cold s)
        _ = i_N_warm s * (G_cold * i_N_warm s - G_warm * i_N_cold s) +
            i_N_cold s * (G_cold * i_N_warm s - G_warm * i_N_cold s) := add_mul _ _ _
        _ = (G_cold * (i_N_warm s * i_N_warm s) - G_warm * (i_N_warm s * i_N_cold s)) +
            (G_cold * (i_N_warm s * i_N_cold s) - G_warm * (i_N_cold s * i_N_cold s)) := by
            rw [mul_sub, mul_sub,
                ← mul_assoc (i_N_warm s) G_cold (i_N_warm s), mul_comm (i_N_warm s) G_cold,
                mul_assoc G_cold (i_N_warm s) (i_N_warm s),
                ← mul_assoc (i_N_warm s) G_warm (i_N_cold s), mul_comm (i_N_warm s) G_warm,
                mul_assoc G_warm (i_N_warm s) (i_N_cold s),
                ← mul_assoc (i_N_cold s) G_cold (i_N_warm s), mul_comm (i_N_cold s) G_cold,
                mul_assoc G_cold (i_N_cold s) (i_N_warm s), mul_comm (i_N_cold s) (i_N_warm s),
                ← mul_assoc (i_N_cold s) G_warm (i_N_cold s), mul_comm (i_N_cold s) G_warm,
                mul_assoc G_warm (i_N_cold s) (i_N_cold s)]
        _ = (G_cold * (i_N_warm s * i_N_warm s) +
              (G_cold * (i_N_warm s * i_N_cold s) - G_warm * (i_N_warm s * i_N_cold s))) -
            G_warm * (i_N_cold s * i_N_cold s) := by
            rw [sub_eq_add_neg, sub_eq_add_neg,
                add_assoc (G_cold * (i_N_warm s * i_N_warm s)),
                ← add_assoc (-(G_warm * (i_N_warm s * i_N_cold s))),
                add_comm (-(G_warm * (i_N_warm s * i_N_cold s))) (G_cold * (i_N_warm s * i_N_cold s)),
                ← sub_eq_add_neg (G_cold * (i_N_warm s * i_N_cold s)),
                ← add_assoc, ← sub_eq_add_neg]
        _ = (G_cold * (i_N_warm s * i_N_warm s) + (G_cold - G_warm) * (i_N_warm s * i_N_cold s)) -
            G_warm * (i_N_cold s * i_N_cold s) := by rw [← sub_mul]
    rw [h_quad, div_eq_mul_inv, mul_comm _ (inv (G_tot * G_tot))]
    rfl
  have h_P_eq :
      m64_ensExpect p (fun s => v s * (i_N_warm s - G_warm * v s)) =
        (((2 * G_warm) * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold) := by
    calc m64_ensExpect p (fun s => v s * (i_N_warm s - G_warm * v s))
      _ = m64_ensExpect p (fun s =>
            (inv (sq G_tot)) *
              ((G_cold * sq (i_N_warm s) + (G_cold - G_warm) * (i_N_warm s * i_N_cold s)) -
               G_warm * sq (i_N_cold s))) := m64_ensExpect_congr p h_ptwise
      _ = (inv (sq G_tot)) *
            ((G_cold * (((2 * G_warm) * kB_T_amb) / dt) + (G_cold - G_warm) * 0) -
             G_warm * (((2 * G_cold) * kB_T_cold) / dt)) := by
          rw [m64_ensExpect_const_mul, m64_ensExpect_sub, m64_ensExpect_add,
              m64_ensExpect_const_mul, m64_ensExpect_const_mul, m64_ensExpect_const_mul,
              h_var_w, h_var_c, h_uncorr]
      _ = ((((2 * G_warm) * G_cold) * (kB_T_amb - kB_T_cold)) / dt) / sq G_tot := by
          rw [mul_zero, add_zero, m64_mul_div_assoc, m64_mul_div_assoc, ← m64_sub_div]
          have h_n :
              G_cold * ((2 * G_warm) * kB_T_amb) - G_warm * ((2 * G_cold) * kB_T_cold) =
                ((2 * G_warm) * G_cold) * (kB_T_amb - kB_T_cold) := by
            have n1 : G_cold * ((2 * G_warm) * kB_T_amb) = ((2 * G_warm) * G_cold) * kB_T_amb := by
              rw [← mul_assoc G_cold (2 * G_warm) kB_T_amb, mul_comm G_cold (2 * G_warm)]
            have n2 : G_warm * ((2 * G_cold) * kB_T_cold) = ((2 * G_warm) * G_cold) * kB_T_cold := by
              rw [← mul_assoc G_warm (2 * G_cold) kB_T_cold,
                  ← mul_assoc G_warm 2 G_cold, mul_comm G_warm 2]
            rw [n1, n2, ← mul_sub]
          rw [h_n, div_eq_mul_inv _ (sq G_tot), mul_comm (inv (sq G_tot)) _]
      _ = (((2 * G_warm) * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold) := by
          rw [m64_div_div hdt_ne hGtot_sq_ne, mul_comm dt (sq G_tot), ← m64_div_mul_eq_mul_div]
  have h2GwGc_pos : (0 : F) < (2 * G_warm) * G_cold :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hGw) hGc
  have h_dT_pos : (0 : F) < kB_T_amb - kB_T_cold := sub_pos_of_lt hT_lt
  have h_P_pos : (0 : F) < m64_ensExpect p (fun s => v s * (i_N_warm s - G_warm * v s)) := by
    rw [h_P_eq]
    exact OrderedField.mul_pos
      (div_pos h2GwGc_pos (OrderedField.mul_pos hGtot_sq_pos hdt))
      h_dT_pos
  have h_inv_diff :
      (1 : F) / kB_T_cold - (1 : F) / kB_T_amb =
        (kB_T_amb - kB_T_cold) / (kB_T_amb * kB_T_cold) := by
    have hTT_ne : kB_T_amb * kB_T_cold ≠ 0 :=
      mul_ne_zero (ne_of_gt hTamb_pos) (ne_of_gt hTc_pos)
    apply eq_of_mul_right_cancel hTT_ne
    rw [div_mul_cancel _ hTT_ne, sub_mul, m64_one_div, m64_one_div]
    have t1 : inv kB_T_cold * (kB_T_amb * kB_T_cold) = kB_T_amb := by
      rw [mul_comm kB_T_amb kB_T_cold, ← mul_assoc, inv_mul_cancel (ne_of_gt hTc_pos), one_mul]
    have t2 : inv kB_T_amb * (kB_T_amb * kB_T_cold) = kB_T_cold := by
      rw [← mul_assoc, inv_mul_cancel (ne_of_gt hTamb_pos), one_mul]
    rw [t1, t2]
  have h_dS_eq :
      (dt * m64_ensExpect p (fun s => v s * (i_N_warm s - G_warm * v s))) *
          ((1 : F) / kB_T_cold - (1 : F) / kB_T_amb) =
        (((2 * G_warm) * G_cold) / sq G_tot) *
          (sq (kB_T_amb - kB_T_cold) / (kB_T_amb * kB_T_cold)) := by
    rw [h_P_eq, h_inv_diff]
    have h_dt_cancel :
        dt * ((((2 * G_warm) * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold)) =
          (((2 * G_warm) * G_cold) / sq G_tot) * (kB_T_amb - kB_T_cold) := by
      rw [← mul_assoc dt, mul_comm dt (((2 * G_warm) * G_cold) / (sq G_tot * dt)),
          m64_div_mul_eq_mul_div,
          m64_mul_div_mul_right ((2 * G_warm) * G_cold) hGtot_sq_ne hdt_ne]
    rw [h_dt_cancel, mul_assoc, m64_mul_div_assoc (kB_T_amb - kB_T_cold)]
    rfl
  have h_dS_pos :
      (0 : F) <
        (dt * m64_ensExpect p (fun s => v s * (i_N_warm s - G_warm * v s))) *
          ((1 : F) / kB_T_cold - (1 : F) / kB_T_amb) := by
    rw [h_dS_eq]
    exact OrderedField.mul_pos
      (div_pos h2GwGc_pos hGtot_sq_pos)
      (div_pos (sq_pos_of_ne_zero (ne_of_gt h_dT_pos))
               (OrderedField.mul_pos hTamb_pos hTc_pos))
  exact ⟨h_port_balance, h_P_eq, h_P_pos, h_dS_eq, h_dS_pos⟩

/-- **Theorem 64.12 (`invented_active_benchtop_cold_damper_dc_bias_second_law_closure`)**:
    **Finite-Capacitance Implicit-Midpoint Heat-Flux Filter & Active `300 K` Benchtop DC-Bias Second-Law Closure**:
    Completes the thermodynamic accounting for an all-room-temperature (`300 K`) PCB cold-damper:
    1. Across a finite sensor capacitor `C > 0` in cold-damped steady state (`E_curr = E_cold_eq`),
       the filtered per-step implicit-midpoint stochastic heat flux exported from `G_warm` into
       the cold-damping port `P_cap_export = E[v_mid · (G_cold v_mid - i_N_cold)]` equals
       `((2 * G_warm * G_cold) / (G_tot * (2 * C + dt * G_tot))) * (kB_T_amb - kB_T_cold) > 0`
       (which converges identically to `((2 * G_warm * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold)`
       in the `C → 0` resistive-shunt limit!),
    2. When the cold port is synthesized on a `300 K` workbench by a low-noise amplifier drawing
       DC supply power `P_dc_bias > 0` and rejecting all extracted fluctuation power plus bias
       dissipation `Q_heatsink = dt * (P_cap_export + P_dc_bias)` into the `300 K` room heatsink,
       the net isothermal-room entropy production is `dS_room = (dt * P_dc_bias) / kB_T_amb > 0`! -/
theorem invented_active_benchtop_cold_damper_dc_bias_second_law_closure {Omega : Nat}
    {C dt G_warm G_cold kB_T_amb kB_T_cold P_dc_bias : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hGw : (0 : F) < G_warm) (hGc : (0 : F) < G_cold)
    (hTc_nn : (0 : F) ≤ kB_T_cold) (hT_lt : kB_T_cold < kB_T_amb)
    (hPdc : (0 : F) < P_dc_bias)
    (p v0 v_mid i_N_warm i_N_cold : Fin Omega → F)
    (h_var_w : m64_ensExpect p (fun s => sq (i_N_warm s)) = ((2 * G_warm) * kB_T_amb) / dt)
    (h_var_c : m64_ensExpect p (fun s => sq (i_N_cold s)) = ((2 * G_cold) * kB_T_cold) / dt)
    (h_uncorr_vw : m64_ensExpect p (fun s => v0 s * i_N_warm s) = 0)
    (h_uncorr_vc : m64_ensExpect p (fun s => v0 s * i_N_cold s) = 0)
    (h_uncorr_wc : m64_ensExpect p (fun s => i_N_warm s * i_N_cold s) = 0)
    (h_steady_v0 :
      m64_ensExpect p (fun s => (C * sq (v0 s)) / 2) =
        (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * (G_warm + G_cold)))
    (h_vmid : ∀ s : Fin Omega,
      v_mid s = ((2 * C) / (2 * C + dt * (G_warm + G_cold))) * v0 s +
                (dt / (2 * C + dt * (G_warm + G_cold))) * (i_N_warm s + i_N_cold s)) :
    let G_tot := G_warm + G_cold
    let D := 2 * C + dt * G_tot
    let P_cap_export := m64_ensExpect p (fun s => v_mid s * (G_cold * v_mid s - i_N_cold s))
    let Q_extract := dt * P_cap_export
    let Q_heatsink := dt * (P_cap_export + P_dc_bias)
    let dS_room := Q_heatsink / kB_T_amb - Q_extract / kB_T_amb
    P_cap_export = (((2 * G_warm) * G_cold) / (G_tot * D)) * (kB_T_amb - kB_T_cold) ∧
    (0 : F) < P_cap_export ∧
    (((2 * G_warm) * G_cold) / (G_tot * (2 * (0 : F) + dt * G_tot))) * (kB_T_amb - kB_T_cold) =
      (((2 * G_warm) * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold) ∧
    dS_room = (dt * P_dc_bias) / kB_T_amb ∧
    (0 : F) < dS_room := by
  let G_tot := G_warm + G_cold
  let D := 2 * C + dt * G_tot
  let W := G_warm * kB_T_amb + G_cold * kB_T_cold
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have hGtot : (0 : F) < G_tot := add_pos hGw hGc
  have hGtot_ne : G_tot ≠ 0 := ne_of_gt hGtot
  have hD_pos : (0 : F) < D :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hGtot)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hD_sq_ne : sq D ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hD_ne)
  have hTamb_pos : (0 : F) < kB_T_amb := by
    cases (le_iff_lt_or_eq 0 kB_T_cold).mp hTc_nn with
    | inl hp => exact OrderedField.lt_trans hp hT_lt
    | inr hz => rw [← hz] at hT_lt; exact hT_lt
  have h_v0_sq : m64_ensExpect p (fun s => sq (v0 s)) = W / (C * G_tot) := by
    rw [m64_ensExpect_cap_energy p C v0] at h_steady_v0
    have hC2_ne : C / 2 ≠ 0 := ne_of_gt (div_pos hC two_pos)
    apply m64_eq_of_mul_left_cancel hC2_ne
    rw [h_steady_v0, m64_div_mul_div two_ne_zero (mul_ne_zero hC_ne hGtot_ne),
        ← mul_assoc 2 C G_tot, mul_comm 2 C, mul_assoc C 2 G_tot,
        m64_mul_div_mul_left W (mul_ne_zero two_ne_zero hGtot_ne) hC_ne]
  let a := (2 * C) / D
  let b := dt / D
  have h_vmid_sq :
      m64_ensExpect p (fun s => sq (v_mid s)) = (2 * W) / (G_tot * D) := by
    have h_raw0 :=
      m64_ensExpect_dual_port_sq p v0 v_mid i_N_warm i_N_cold a b _ _
        h_vmid h_var_w h_var_c h_uncorr_vw h_uncorr_vc h_uncorr_wc
    have h_raw :
        m64_ensExpect p (fun s => sq (v_mid s)) =
          sq a * (W / (C * G_tot)) + sq b * ((2 * W) / dt) := by
      rw [h_raw0, h_v0_sq, ← m64_add_div,
          mul_assoc 2 G_warm kB_T_amb, mul_assoc 2 G_cold kB_T_cold,
          ← mul_add 2 (G_warm * kB_T_amb) (G_cold * kB_T_cold)]
    have t1 : sq a * (W / (C * G_tot)) = ((4 * C) * W) / (G_tot * sq D) := by
      show sq ((2 * C) / D) * (W / (C * G_tot)) = ((4 * C) * W) / (G_tot * sq D)
      rw [m64_sq_div hD_ne, m64_sq_mul 2 C, m64_sq_two,
          m64_div_mul_div hD_sq_ne (mul_ne_zero hC_ne hGtot_ne)]
      have h_num : (4 * sq C) * W = C * ((4 * C) * W) := by
        unfold sq
        rw [← mul_assoc 4 C C, mul_comm (4 * C) C, mul_assoc C (4 * C) W]
      have h_den : sq D * (C * G_tot) = C * (G_tot * sq D) := by
        rw [mul_comm (sq D) (C * G_tot), mul_assoc C G_tot (sq D)]
      rw [h_num, h_den, m64_mul_div_mul_left ((4 * C) * W) (mul_ne_zero hGtot_ne hD_sq_ne) hC_ne]
    have t2 : sq b * ((2 * W) / dt) = (((2 * dt) * G_tot) * W) / (G_tot * sq D) := by
      show sq (dt / D) * ((2 * W) / dt) = (((2 * dt) * G_tot) * W) / (G_tot * sq D)
      rw [m64_sq_div hD_ne, m64_div_mul_div hD_sq_ne hdt_ne]
      have h_num1 : sq dt * (2 * W) = dt * ((2 * dt) * W) := by
        unfold sq
        rw [mul_assoc dt dt (2 * W), ← mul_assoc dt 2 W, mul_comm dt 2, mul_assoc 2 dt W]
      have h_den1 : sq D * dt = dt * sq D := mul_comm (sq D) dt
      rw [h_num1, h_den1, m64_mul_div_mul_left ((2 * dt) * W) hD_sq_ne hdt_ne,
          ← m64_mul_div_mul_left ((2 * dt) * W) hD_sq_ne hGtot_ne]
      have h_num2 : G_tot * ((2 * dt) * W) = ((2 * dt) * G_tot) * W := by
        rw [← mul_assoc G_tot (2 * dt) W, mul_comm G_tot (2 * dt)]
      rw [h_num2]
    rw [h_raw, t1, t2, ← m64_add_div, ← add_mul (4 * C) ((2 * dt) * G_tot) W]
    have h_2D : 4 * C + (2 * dt) * G_tot = 2 * D := by
      show 4 * C + (2 * dt) * G_tot = 2 * (2 * C + dt * G_tot)
      rw [mul_add 2 (2 * C) (dt * G_tot), ← mul_assoc 2 2 C, ← m64_four_eq_two_mul_two,
          ← mul_assoc 2 dt G_tot]
    rw [h_2D]
    have h_numD : (2 * D) * W = (2 * W) * D := by
      rw [mul_assoc 2 D W, mul_comm D W, ← mul_assoc 2 W D]
    have h_denD : G_tot * sq D = (G_tot * D) * D := by
      unfold sq
      rw [← mul_assoc G_tot D D]
    rw [h_numD, h_denD, m64_mul_div_mul_right (2 * W) (mul_ne_zero hGtot_ne hD_ne) hD_ne]
  have h_vmid_ic :
      m64_ensExpect p (fun s => v_mid s * i_N_cold s) = ((2 * G_cold) * kB_T_cold) / D := by
    calc m64_ensExpect p (fun s => v_mid s * i_N_cold s)
      _ = m64_ensExpect p (fun s =>
            (a * (v0 s * i_N_cold s) + b * (i_N_warm s * i_N_cold s)) +
            b * sq (i_N_cold s)) :=
          m64_ensExpect_congr p (fun s => by
            unfold sq
            rw [h_vmid s, add_mul, mul_assoc a (v0 s) (i_N_cold s),
                mul_assoc b (i_N_warm s + i_N_cold s) (i_N_cold s),
                add_mul (i_N_warm s) (i_N_cold s) (i_N_cold s),
                mul_add b, ← add_assoc])
      _ = b * (((2 * G_cold) * kB_T_cold) / dt) := by
          rw [m64_ensExpect_add, m64_ensExpect_add,
              m64_ensExpect_const_mul, m64_ensExpect_const_mul, m64_ensExpect_const_mul,
              h_uncorr_vc, h_uncorr_wc, h_var_c, mul_zero a, mul_zero b, add_zero (0 : F), zero_add]
      _ = ((2 * G_cold) * kB_T_cold) / D := by
          show (dt / D) * (((2 * G_cold) * kB_T_cold) / dt) = ((2 * G_cold) * kB_T_cold) / D
          rw [m64_div_mul_div hD_ne hdt_ne, mul_comm D dt,
              m64_mul_div_mul_left ((2 * G_cold) * kB_T_cold) hD_ne hdt_ne]
  have h_Pcap :
      m64_ensExpect p (fun s => v_mid s * (G_cold * v_mid s - i_N_cold s)) =
        (((2 * G_warm) * G_cold) / (G_tot * D)) * (kB_T_amb - kB_T_cold) := by
    calc m64_ensExpect p (fun s => v_mid s * (G_cold * v_mid s - i_N_cold s))
      _ = m64_ensExpect p (fun s => G_cold * sq (v_mid s) - v_mid s * i_N_cold s) :=
          m64_ensExpect_congr p (fun s => by
            unfold sq
            rw [mul_sub (v_mid s), ← mul_assoc (v_mid s) G_cold (v_mid s),
                mul_comm (v_mid s) G_cold, mul_assoc G_cold (v_mid s) (v_mid s)])
      _ = G_cold * ((2 * W) / (G_tot * D)) - ((2 * G_cold) * kB_T_cold) / D := by
          rw [m64_ensExpect_sub, m64_ensExpect_const_mul, h_vmid_sq, h_vmid_ic]
      _ = (G_cold * (2 * W) - G_tot * ((2 * G_cold) * kB_T_cold)) / (G_tot * D) := by
          rw [m64_mul_div_assoc G_cold (2 * W) (G_tot * D),
              ← m64_mul_div_mul_left ((2 * G_cold) * kB_T_cold) hD_ne hGtot_ne,
              ← m64_sub_div]
      _ = (((2 * G_warm) * G_cold) / (G_tot * D)) * (kB_T_amb - kB_T_cold) := by
          have h_num :
              G_cold * (2 * (G_warm * kB_T_amb + G_cold * kB_T_cold)) -
                (G_warm + G_cold) * ((2 * G_cold) * kB_T_cold) =
              ((2 * G_warm) * G_cold) * (kB_T_amb - kB_T_cold) := by
            have p1 :
                G_cold * (2 * (G_warm * kB_T_amb + G_cold * kB_T_cold)) =
                  ((2 * G_warm) * G_cold) * kB_T_amb + G_cold * ((2 * G_cold) * kB_T_cold) := by
              rw [mul_add 2, mul_add G_cold,
                  ← mul_assoc 2 G_warm kB_T_amb,
                  ← mul_assoc G_cold (2 * G_warm) kB_T_amb,
                  mul_comm G_cold (2 * G_warm),
                  ← mul_assoc 2 G_cold kB_T_cold]
            have p2 :
                (G_warm + G_cold) * ((2 * G_cold) * kB_T_cold) =
                  ((2 * G_warm) * G_cold) * kB_T_cold + G_cold * ((2 * G_cold) * kB_T_cold) := by
              rw [add_mul G_warm G_cold,
                  ← mul_assoc G_warm (2 * G_cold) kB_T_cold,
                  ← mul_assoc G_warm 2 G_cold, mul_comm G_warm 2]
            rw [p1, p2, sub_eq_add_neg, neg_add, add_add_add_comm,
                add_neg_cancel, add_zero, ← sub_eq_add_neg, ← mul_sub]
          show (G_cold * (2 * W) - G_tot * ((2 * G_cold) * kB_T_cold)) / (G_tot * D) =
               (((2 * G_warm) * G_cold) / (G_tot * D)) * (kB_T_amb - kB_T_cold)
          rw [h_num, ← m64_div_mul_eq_mul_div]
  have h_Pcap_pos :
      (0 : F) < m64_ensExpect p (fun s => v_mid s * (G_cold * v_mid s - i_N_cold s)) := by
    rw [h_Pcap]
    exact OrderedField.mul_pos
      (div_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hGw) hGc)
               (OrderedField.mul_pos hGtot hD_pos))
      (sub_pos_of_lt hT_lt)
  have h_c0_limit :
      (((2 * G_warm) * G_cold) / (G_tot * (2 * (0 : F) + dt * G_tot))) * (kB_T_amb - kB_T_cold) =
        (((2 * G_warm) * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold) := by
    have h_den : G_tot * (2 * (0 : F) + dt * G_tot) = sq G_tot * dt := by
      unfold sq
      rw [mul_zero, zero_add, mul_comm dt G_tot, ← mul_assoc G_tot G_tot dt]
    rw [h_den]
  let P_cap := m64_ensExpect p (fun s => v_mid s * (G_cold * v_mid s - i_N_cold s))
  have h_dS_room :
      (dt * (P_cap + P_dc_bias)) / kB_T_amb - (dt * P_cap) / kB_T_amb =
        (dt * P_dc_bias) / kB_T_amb := by
    rw [mul_add dt P_cap P_dc_bias, m64_add_div, add_comm (dt * P_cap / kB_T_amb),
        add_sub_cancel]
  have h_dS_room_pos :
      (0 : F) < (dt * (P_cap + P_dc_bias)) / kB_T_amb - (dt * P_cap) / kB_T_amb := by
    rw [h_dS_room]
    exact div_pos (OrderedField.mul_pos hdt hPdc) hTamb_pos
  exact ⟨h_Pcap, h_Pcap_pos, h_c0_limit, h_dS_room, h_dS_room_pos⟩

end SubThermalNoiseParametricColdDampingCoolingModule
