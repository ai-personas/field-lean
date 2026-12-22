/-! ## Module 70: Shattering the `50%` Thin-Absorber Ceiling, "Loss Always Reduces Transmission", & Linear Sensor Scaling via Coherent Perfect Absorption (`Circuit Anti-Laser`), Loss-Induced Revival, & Exceptional-Point (`EP`) Sensors (`Init`-Only, Zero `Classical.choice`) -/

section LossInducedGainAntiLaserCoherentPerfectAbsorberAndEPAmplifierModule

variable {F : Type u} [OrderedField F]

/-! ### Part 0: Constructive `OrderedField` Algebraic & Order Helpers (`m70_...`) -/

def m70_cube (x : F) : F := x * sq x

def m70_pow6 (x : F) : F := sq (m70_cube x)

private theorem m70_two_mul (x : F) : (2 : F) * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m70_mul_two (x : F) : x * (2 : F) = x + x := by
  rw [mul_comm, m70_two_mul]

private theorem m70_two_mul_two : (2 : F) * 2 = 4 := by
  show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, mul_one]

private theorem m70_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m70_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0 := by
  cases OrderedField.lt_trichotomy 0 x with
  | inl hpos =>
    have hsq : (0 : F) < sq x := sq_pos_of_ne_zero (ne_of_gt hpos)
    rw [h] at hsq
    exact False.elim (OrderedField.lt_irrefl 0 hsq)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq.symm
    | inr hneg =>
      have hne : x ≠ 0 := fun hx0 => OrderedField.lt_irrefl 0 (hx0 ▸ hneg)
      have hsq : (0 : F) < sq x := sq_pos_of_ne_zero hne
      rw [h] at hsq
      exact False.elim (OrderedField.lt_irrefl 0 hsq)

private theorem m70_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0 := by
  constructor
  · exact m70_eq_zero_of_sq_eq_zero
  · intro hx
    unfold sq
    rw [hx, mul_zero]

private theorem m70_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m70_zero_div (b : F) : (0 : F) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m70_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h
  have h1 : (a / b) * b = 0 * b := congrArg (fun x => x * b) h
  rw [div_mul_cancel a hb, zero_mul] at h1
  exact ha h1

private theorem m70_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m70_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply eq_of_mul_right_cancel hbd
  calc ((a / b) * (c / d)) * (b * d)
    _ = ((a / b) * b) * ((c / d) * d) := mul_mul_mul_comm (a / b) (c / d) b d
    _ = a * c := by rw [div_mul_cancel a hb, div_mul_cancel c hd]
    _ = ((a * c) / (b * d)) * (b * d) := (div_mul_cancel (a * c) hbd).symm

private theorem m70_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b :=
  m70_div_mul_div a b a b hb hb

theorem m70_cube_div (a b : F) (hb : b ≠ 0) :
    m70_cube (a / b) = m70_cube a / m70_cube b := by
  unfold m70_cube
  rw [m70_sq_div a b hb, m70_div_mul_div a b (sq a) (sq b) hb (mul_ne_zero hb hb)]

private theorem m70_sub_div_sub (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply eq_of_mul_right_cancel hbd
  have h1 : (a / b) * (b * d) = a * d := by
    rw [← mul_assoc (a / b) b d, div_mul_cancel a hb]
  have h2 : (c / d) * (b * d) = c * b := by
    rw [mul_comm b d, ← mul_assoc (c / d) d b, div_mul_cancel c hd]
  rw [sub_mul, h1, h2, div_mul_cancel _ hbd]

theorem m70_sub_div_same (a c b : F) (hb : b ≠ 0) :
    a / b - c / b = (a - c) / b := by
  apply eq_of_mul_right_cancel hb
  rw [sub_mul, div_mul_cancel a hb, div_mul_cancel c hb, div_mul_cancel (a - c) hb]

theorem m70_add_div_same (a c b : F) (hb : b ≠ 0) :
    a / b + c / b = (a + c) / b := by
  apply eq_of_mul_right_cancel hb
  rw [add_mul, div_mul_cancel a hb, div_mul_cancel c hb, div_mul_cancel (a + c) hb]

private theorem m70_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem m70_mul_div_mul_left (k a b : F) (hk : k ≠ 0) (hb : b ≠ 0) :
    (k * a) / (k * b) = a / b := by
  have hkb : k * b ≠ 0 := mul_ne_zero hk hb
  apply Eq.symm
  apply (eq_div_iff_mul_eq hkb).mpr
  rw [mul_assoc k b (a / b), mul_div_cancel_left a hb]

private theorem m70_mul_div_mul_right (a b k : F) (hk : k ≠ 0) (hb : b ≠ 0) :
    (a * k) / (b * k) = a / b := by
  rw [mul_comm a k, mul_comm b k]
  exact m70_mul_div_mul_left k a b hk hb

private theorem m70_div_div_eq (a b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hcd : c / d ≠ 0 := m70_div_ne_zero hc hd
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  apply Eq.symm
  apply (eq_div_iff_mul_eq hcd).mpr
  rw [m70_div_mul_div c d (a * d) (b * c) hd hbc]
  have h_num : c * (a * d) = (c * d) * a := by
    calc c * (a * d)
      _ = c * (d * a) := by rw [mul_comm a d]
      _ = (c * d) * a := (mul_assoc c d a).symm
  have h_den : d * (b * c) = (c * d) * b := by
    calc d * (b * c)
      _ = d * (c * b) := by rw [mul_comm b c]
      _ = (d * c) * b := (mul_assoc d c b).symm
      _ = (c * d) * b := by rw [mul_comm d c]
  rw [h_num, h_den]
  exact m70_mul_div_mul_left (c * d) a b (mul_ne_zero hc hd) hb

private theorem m70_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m70_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem m70_diff_of_squares (a b : F) : (a + b) * (a - b) = sq a - sq b := by
  unfold sq
  calc (a + b) * (a - b)
    _ = a * (a - b) + b * (a - b) := add_mul a b (a - b)
    _ = (a * a - a * b) + (b * a - b * b) := by rw [mul_sub, mul_sub]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m70_sq_add (a b : F) : sq (a + b) = sq a + 2 * (a * b) + sq b := by
  unfold sq
  calc (a + b) * (a + b)
    _ = a * (a + b) + b * (a + b) := add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [mul_add, mul_add]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = ((a * a + a * b) + a * b) + b * b := (add_assoc (a * a + a * b) (a * b) (b * b)).symm
    _ = (a * a + (a * b + a * b)) + b * b := by rw [add_assoc (a * a) (a * b) (a * b)]
    _ = (a * a + 2 * (a * b)) + b * b := by rw [← m70_two_mul (a * b)]

private theorem m70_sq_sub (a b : F) : sq (a - b) = sq a - 2 * (a * b) + sq b := by
  calc sq (a - b)
    _ = sq (a + (-b)) := by rw [sub_eq_add_neg]
    _ = sq a + 2 * (a * (-b)) + sq (-b) := m70_sq_add a (-b)
    _ = sq a - 2 * (a * b) + sq b := by
        rw [mul_neg a b, mul_neg 2 (a * b), ← sub_eq_add_neg (sq a) (2 * (a * b)), m70_sq_neg b]

/-- Fundamental wave-matching deficit identity: `(a + b)² - 4ab = (a - b)²`. -/
private theorem m70_sq_add_sub_four_mul (a b : F) :
    sq (a + b) - 4 * (a * b) = sq (a - b) := by
  have h4 : (4 : F) * (a * b) = 2 * (a * b) + 2 * (a * b) := by
    rw [← m70_two_mul_two, mul_assoc 2 2 (a * b), m70_two_mul (2 * (a * b))]
  calc sq (a + b) - 4 * (a * b)
    _ = (sq a + 2 * (a * b) + sq b) - (2 * (a * b) + 2 * (a * b)) := by
        rw [m70_sq_add, h4]
    _ = ((sq a + sq b) + 2 * (a * b)) - (2 * (a * b) + 2 * (a * b)) := by
        rw [add_assoc (sq a) (2 * (a * b)) (sq b), add_comm (2 * (a * b)) (sq b),
            ← add_assoc (sq a) (sq b) (2 * (a * b))]
    _ = ((sq a + sq b) - 2 * (a * b)) + (2 * (a * b) - 2 * (a * b)) := by
        rw [sub_add_sub_comm (sq a + sq b) (2 * (a * b)) (2 * (a * b)) (2 * (a * b))]
    _ = (sq a + sq b) - 2 * (a * b) := by rw [sub_self, add_zero]
    _ = sq a - 2 * (a * b) + sq b := by
        rw [sub_eq_add_neg (sq a + sq b) (2 * (a * b)),
            add_assoc (sq a) (sq b) (-(2 * (a * b))),
            add_comm (sq b) (-(2 * (a * b))),
            ← add_assoc (sq a) (-(2 * (a * b))) (sq b),
            ← sub_eq_add_neg (sq a) (2 * (a * b))]
    _ = sq (a - b) := (m70_sq_sub a b).symm

private theorem m70_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub c b a]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m70_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m70_mul_le_mul_of_nonneg_left hab hc

private theorem m70_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    sq a < sq b := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  unfold sq
  have h1 : a * a < a * b := mul_lt_mul_of_pos_left hab ha
  have h2 : a * b < b * b := mul_lt_mul_of_pos_right hab hb
  exact OrderedField.lt_trans h1 h2

private theorem m70_sq_le_sq_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) :
    sq a ≤ sq b := by
  have hb : (0 : F) ≤ b := hyst_le_trans ha hab
  unfold sq
  have h1 : a * a ≤ a * b := m70_mul_le_mul_of_nonneg_left hab ha
  have h2 : a * b ≤ b * b := m70_mul_le_mul_of_nonneg_right hab hb
  exact hyst_le_trans h1 h2

private theorem m70_lt_of_sq_lt_sq {a b : F} (hb : (0 : F) ≤ b) (hsq : sq a < sq b) :
    a < b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq] at hsq
      exact False.elim (OrderedField.lt_irrefl (sq b) hsq)
    | inr hgt =>
      have hle : sq b ≤ sq a := m70_sq_le_sq_of_nonneg hb (le_of_lt hgt)
      exact False.elim ((hyst_not_lt_iff_le.mpr hle) hsq)

theorem m70_cube_pos {a : F} (ha : (0 : F) < a) : (0 : F) < m70_cube a :=
  OrderedField.mul_pos ha (sq_pos_of_ne_zero (ne_of_gt ha))

theorem m70_cube_le_cube_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) :
    m70_cube a ≤ m70_cube b := by
  unfold m70_cube
  have hb : (0 : F) ≤ b := hyst_le_trans ha hab
  have hsq : sq a ≤ sq b := m70_sq_le_sq_of_nonneg ha hab
  have h1 : a * sq a ≤ b * sq a := m70_mul_le_mul_of_nonneg_right hab (sq_nonneg a)
  have h2 : b * sq a ≤ b * sq b := m70_mul_le_mul_of_nonneg_left hsq hb
  exact hyst_le_trans h1 h2

theorem m70_lt_of_cube_lt_cube {a b : F} (hb : (0 : F) ≤ b)
    (hcube : m70_cube a < m70_cube b) : a < b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq] at hcube
      exact False.elim (OrderedField.lt_irrefl (m70_cube b) hcube)
    | inr hgt =>
      have hle : m70_cube b ≤ m70_cube a := m70_cube_le_cube_of_nonneg hb (le_of_lt hgt)
      exact False.elim ((hyst_not_lt_iff_le.mpr hle) hcube)

theorem m70_pow6_eq_cube_sq (x : F) : m70_pow6 x = m70_cube (sq x) := by
  unfold m70_pow6 m70_cube sq
  rw [← mul_assoc x x x,
      mul_assoc (x * x) x ((x * x) * x),
      ← mul_assoc x (x * x) x,
      ← mul_assoc x x x,
      mul_assoc (x * x) x x]


/-! ### Part I: Two-Port Fresnel Wave Junction & Universal `50%` Single-Port Thin-Absorber Ceiling -/

/-- Exact junction voltage `v` across a sub-wavelength shunt resistive sheet `G_s` placed between
    two symmetric transmission-line / free-space wave ports of characteristic conductance `G_0`
    driven by counter-propagating incident voltage waves `w_1` and `w_2`. -/
def m70_cpaJunctionVoltage (G_0 G_s w_1 w_2 : F) : F :=
  (2 * G_0 * (w_1 + w_2)) / (2 * G_0 + G_s)

/-- Outgoing scattered wave at Port 1 (`w_out1 = v - w_1`: reflection of `w_1` plus transmission of `w_2`). -/
def m70_cpaScatteredWave1 (G_0 G_s w_1 w_2 : F) : F :=
  m70_cpaJunctionVoltage G_0 G_s w_1 w_2 - w_1

/-- Outgoing scattered wave at Port 2 (`w_out2 = v - w_2`: transmission of `w_1` plus reflection of `w_2`). -/
def m70_cpaScatteredWave2 (G_0 G_s w_1 w_2 : F) : F :=
  m70_cpaJunctionVoltage G_0 G_s w_1 w_2 - w_2

/-- Core Tellegen wave-port power identity: from voltage wave continuity `w_out = v - w_in` and
    d'Alembert port current `i_port = G_0 * (w_in - w_out)`, port input power decomposes as
    `v * i_port = G_0 * sq w_in - G_0 * sq w_out`. -/
theorem m70_wave_port_power_diff (G_0 v w_in w_out : F) (hw : w_out = v - w_in) :
    v * (G_0 * (w_in - w_out)) = G_0 * sq w_in - G_0 * sq w_out := by
  have h_sum : w_in + w_out = v := by
    rw [hw, add_comm w_in (v - w_in), sub_add_cancel]
  calc v * (G_0 * (w_in - w_out))
    _ = G_0 * (v * (w_in - w_out)) := by
        rw [← mul_assoc v G_0 (w_in - w_out), mul_comm v G_0, mul_assoc G_0 v (w_in - w_out)]
    _ = G_0 * ((w_in + w_out) * (w_in - w_out)) := by rw [h_sum]
    _ = G_0 * (sq w_in - sq w_out) := by rw [m70_diff_of_squares]
    _ = G_0 * sq w_in - G_0 * sq w_out := mul_sub G_0 (sq w_in) (sq w_out)

/-- **Theorem 70.1 (`invented_two_port_thin_sheet_wave_kcl_and_power_unitarity`)**:
    First-principles derivation of 2-port thin-sheet Fresnel wave scattering and exact wave power
    unitarity from KCL + voltage continuity alone (`2 * G_0 + G_s ≠ 0`):
    1. `(v, w_out1, w_out2)` satisfies exact KCL `G_0 * (w_1 - w_out1) + G_0 * (w_2 - w_out2) = G_s * v`
       and continuity `w_out1 = v - w_1`, `w_out2 = v - w_2` iff `v = m70_cpaJunctionVoltage G_0 G_s w_1 w_2`;
    2. Outgoing wave powers plus sheet Joule dissipation equal total incident wave power identically:
       `G_0 * sq w_out1 + G_0 * sq w_out2 + G_s * sq v = G_0 * sq w_1 + G_0 * sq w_2`. -/
theorem invented_two_port_thin_sheet_wave_kcl_and_power_unitarity
    {G_0 G_s w_1 w_2 : F} (hD : 2 * G_0 + G_s ≠ 0) :
    (∀ v : F,
      G_0 * (w_1 - (v - w_1)) + G_0 * (w_2 - (v - w_2)) = G_s * v ↔
        v = m70_cpaJunctionVoltage G_0 G_s w_1 w_2) ∧
    (G_0 * sq (m70_cpaScatteredWave1 G_0 G_s w_1 w_2) +
      G_0 * sq (m70_cpaScatteredWave2 G_0 G_s w_1 w_2) +
      G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_1 w_2) =
      G_0 * sq w_1 + G_0 * sq w_2) := by
  have h_rearr : ∀ x v : F, x - (v - x) = 2 * x - v := by
    intro x v
    rw [sub_eq_add_neg x (v - x), neg_sub v x, sub_eq_add_neg x v,
        ← add_assoc x x (-v), ← m70_two_mul x, ← sub_eq_add_neg (2 * x) v]
  have h_lhs_lin : ∀ v : F,
      G_0 * (w_1 - (v - w_1)) + G_0 * (w_2 - (v - w_2)) =
      2 * G_0 * (w_1 + w_2) - (2 * G_0) * v := by
    intro v
    rw [h_rearr w_1 v, h_rearr w_2 v, mul_sub G_0 (2 * w_1) v, mul_sub G_0 (2 * w_2) v,
        sub_add_sub_comm (G_0 * (2 * w_1)) (G_0 * v) (G_0 * (2 * w_2)) (G_0 * v)]
    have h_v2 : G_0 * v + G_0 * v = (2 * G_0) * v := by
      rw [← m70_two_mul (G_0 * v), ← mul_assoc 2 G_0 v]
    have h_w : G_0 * (2 * w_1) + G_0 * (2 * w_2) = 2 * G_0 * (w_1 + w_2) := by
      calc G_0 * (2 * w_1) + G_0 * (2 * w_2)
        _ = G_0 * (2 * w_1 + 2 * w_2) := (mul_add G_0 (2 * w_1) (2 * w_2)).symm
        _ = G_0 * (2 * (w_1 + w_2)) := by rw [← mul_add 2 w_1 w_2]
        _ = (2 * G_0) * (w_1 + w_2) := by rw [← mul_assoc G_0 2 (w_1 + w_2), mul_comm G_0 2]
    rw [h_v2, h_w]
  have h_kcl_iff : ∀ v : F,
      G_0 * (w_1 - (v - w_1)) + G_0 * (w_2 - (v - w_2)) = G_s * v ↔
        v = m70_cpaJunctionVoltage G_0 G_s w_1 w_2 := by
    intro v
    rw [h_lhs_lin v]
    unfold m70_cpaJunctionVoltage
    constructor
    · intro h
      apply (eq_div_iff_mul_eq hD).mpr
      rw [add_mul (2 * G_0) G_s v]
      have h1 := congrArg (fun z => (2 * G_0) * v + z) h
      dsimp at h1
      rw [add_comm ((2 * G_0) * v) (2 * G_0 * (w_1 + w_2) - (2 * G_0) * v),
          sub_add_cancel] at h1
      exact h1.symm
    · intro h
      have hmul : (2 * G_0 + G_s) * v = 2 * G_0 * (w_1 + w_2) :=
        (eq_div_iff_mul_eq hD).mp h
      rw [add_mul (2 * G_0) G_s v] at hmul
      rw [← hmul, add_comm ((2 * G_0) * v) (G_s * v), add_sub_cancel]
  refine ⟨h_kcl_iff, ?_⟩
  let v := m70_cpaJunctionVoltage G_0 G_s w_1 w_2
  let wo1 := m70_cpaScatteredWave1 G_0 G_s w_1 w_2
  let wo2 := m70_cpaScatteredWave2 G_0 G_s w_1 w_2
  have hkcl : G_0 * (w_1 - wo1) + G_0 * (w_2 - wo2) = G_s * v :=
    (h_kcl_iff v).mpr rfl
  have hp1 : v * (G_0 * (w_1 - wo1)) = G_0 * sq w_1 - G_0 * sq wo1 :=
    m70_wave_port_power_diff G_0 v w_1 wo1 rfl
  have hp2 : v * (G_0 * (w_2 - wo2)) = G_0 * sq w_2 - G_0 * sq wo2 :=
    m70_wave_port_power_diff G_0 v w_2 wo2 rfl
  have h_abs : G_s * sq v = (G_0 * sq w_1 + G_0 * sq w_2) - (G_0 * sq wo1 + G_0 * sq wo2) := by
    calc G_s * sq v
      _ = (G_s * v) * v := (mul_assoc G_s v v).symm
      _ = v * (G_s * v) := mul_comm (G_s * v) v
      _ = v * (G_0 * (w_1 - wo1) + G_0 * (w_2 - wo2)) := by rw [← hkcl]
      _ = v * (G_0 * (w_1 - wo1)) + v * (G_0 * (w_2 - wo2)) := mul_add v _ _
      _ = (G_0 * sq w_1 - G_0 * sq wo1) + (G_0 * sq w_2 - G_0 * sq wo2) := by rw [hp1, hp2]
      _ = (G_0 * sq w_1 + G_0 * sq w_2) - (G_0 * sq wo1 + G_0 * sq wo2) :=
          sub_add_sub_comm _ _ _ _
  calc G_0 * sq wo1 + G_0 * sq wo2 + G_s * sq v
    _ = (G_0 * sq wo1 + G_0 * sq wo2) +
          ((G_0 * sq w_1 + G_0 * sq w_2) - (G_0 * sq wo1 + G_0 * sq wo2)) := by
        rw [h_abs]
    _ = G_0 * sq w_1 + G_0 * sq w_2 := by
        rw [add_comm (G_0 * sq wo1 + G_0 * sq wo2) _, sub_add_cancel]

/-- **Theorem 70.2 (`invented_single_port_thin_absorber_fifty_percent_ceiling`)**:
    **Universal `50%` Single-Port Wave-Absorption Ceiling**:
    For ANY positive transmission-line conductance `G_0 > 0`, ANY positive thin resistive sheet
    `G_s > 0`, and ANY non-zero single-sided incident wave `w_in ≠ 0` (`w_2 = 0`):
    1. Junction voltage is `v = (2 * G_0 * w_in) / (2 * G_0 + G_s)`, reflected wave is
       `w_refl = -(G_s * w_in) / (2 * G_0 + G_s)`, and transmitted wave is `w_trans = v`;
    2. Exact 1-port wave power unitarity holds: `P_refl + P_trans + P_abs = P_in`;
    3. Single-port absorption efficiency `η_1port = (G_s * sq v) / (G_0 * sq w_in)` obeys the exact
       universal square-deficit law:
       `1 / 2 - η_1port = sq (2 * G_0 - G_s) / (2 * sq (2 * G_0 + G_s))`;
    4. Therefore `0 ≤ 1 / 2 - η_1port` (`η_1port ≤ 1 / 2`, **never exceeding `50%`!**) for EVERY
       `G_s > 0`, attaining `1 / 2` iff `G_s = 2 * G_0`. -/
theorem invented_single_port_thin_absorber_fifty_percent_ceiling
    {G_0 G_s w_in : F} (hG0 : (0 : F) < G_0) (hGs : (0 : F) < G_s) (hw : w_in ≠ 0) :
    let v := m70_cpaJunctionVoltage G_0 G_s w_in 0
    let w_refl := m70_cpaScatteredWave1 G_0 G_s w_in 0
    let w_trans := m70_cpaScatteredWave2 G_0 G_s w_in 0
    let eta_1port := (G_s * sq v) / (G_0 * sq w_in)
    v = (2 * G_0 * w_in) / (2 * G_0 + G_s) ∧
    w_refl = (-(G_s * w_in)) / (2 * G_0 + G_s) ∧
    w_trans = v ∧
    G_0 * sq w_refl + G_0 * sq w_trans + G_s * sq v = G_0 * sq w_in ∧
    (1 : F) / 2 - eta_1port = sq (2 * G_0 - G_s) / (2 * sq (2 * G_0 + G_s)) ∧
    eta_1port ≤ (1 : F) / 2 ∧
    (eta_1port = (1 : F) / 2 ↔ G_s = 2 * G_0) := by
  have h2G0 : (0 : F) < 2 * G_0 := OrderedField.mul_pos two_pos hG0
  have hD_pos : (0 : F) < 2 * G_0 + G_s := add_pos h2G0 hGs
  have hD_ne : 2 * G_0 + G_s ≠ 0 := ne_of_gt hD_pos
  have hG0_ne : G_0 ≠ 0 := ne_of_gt hG0
  have hsqw_ne : sq w_in ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hw)
  have hPin_ne : G_0 * sq w_in ≠ 0 := mul_ne_zero hG0_ne hsqw_ne
  have hv_eq : m70_cpaJunctionVoltage G_0 G_s w_in 0 = (2 * G_0 * w_in) / (2 * G_0 + G_s) := by
    unfold m70_cpaJunctionVoltage
    rw [add_zero]
  have h_refl :
      m70_cpaScatteredWave1 G_0 G_s w_in 0 = (-(G_s * w_in)) / (2 * G_0 + G_s) := by
    unfold m70_cpaScatteredWave1
    rw [hv_eq]
    apply (eq_div_iff_mul_eq hD_ne).mpr
    rw [mul_sub (2 * G_0 + G_s) _ w_in, mul_div_cancel_left _ hD_ne,
        add_mul (2 * G_0) G_s w_in, sub_eq_add_neg, neg_add,
        ← add_assoc (2 * G_0 * w_in) (-(2 * G_0 * w_in)) (-(G_s * w_in)),
        add_neg_cancel, zero_add]
  have h_trans :
      m70_cpaScatteredWave2 G_0 G_s w_in 0 = m70_cpaJunctionVoltage G_0 G_s w_in 0 := by
    unfold m70_cpaScatteredWave2
    exact sub_zero _
  have h_unit := (invented_two_port_thin_sheet_wave_kcl_and_power_unitarity
    (w_1 := w_in) (w_2 := 0) hD_ne).2
  have hsq0 : G_0 * sq (0 : F) = 0 := by
    unfold sq
    rw [mul_zero, mul_zero]
  rw [hsq0, add_zero] at h_unit
  have h_eta_simp :
      (G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_in 0)) / (G_0 * sq w_in) =
      (4 * (G_0 * G_s)) / sq (2 * G_0 + G_s) := by
    rw [hv_eq, m70_sq_div _ _ hD_ne, m70_mul_div_assoc]
    have h_num :
        G_s * sq (2 * G_0 * w_in) = (G_0 * sq w_in) * (4 * (G_0 * G_s)) := by
      rw [m70_sq_mul (2 * G_0) w_in, m70_sq_mul 2 G_0]
      have hsq2 : sq (2 : F) = 4 := m70_two_mul_two
      rw [hsq2]
      unfold sq
      calc G_s * (4 * (G_0 * G_0) * (w_in * w_in))
        _ = (G_s * (4 * (G_0 * G_0))) * (w_in * w_in) := (mul_assoc _ _ _).symm
        _ = (G_0 * (4 * (G_0 * G_s))) * (w_in * w_in) := by
            have hc : G_s * (4 * (G_0 * G_0)) = G_0 * (4 * (G_0 * G_s)) := by
              calc G_s * (4 * (G_0 * G_0))
                _ = (4 * G_0) * (G_0 * G_s) := by
                    rw [← mul_assoc G_s 4 (G_0 * G_0), mul_comm G_s 4,
                        mul_assoc 4 G_s (G_0 * G_0),
                        ← mul_assoc G_s G_0 G_0, mul_comm G_s G_0,
                        mul_assoc G_0 G_s G_0, mul_comm G_s G_0,
                        ← mul_assoc 4 G_0 (G_0 * G_s)]
                _ = G_0 * (4 * (G_0 * G_s)) := by
                    rw [mul_comm 4 G_0, mul_assoc G_0 4 (G_0 * G_s)]
            rw [hc]
        _ = (G_0 * (w_in * w_in)) * (4 * (G_0 * G_s)) := by
            rw [mul_assoc G_0 (4 * (G_0 * G_s)) (w_in * w_in),
                mul_comm (4 * (G_0 * G_s)) (w_in * w_in),
                ← mul_assoc G_0 (w_in * w_in) (4 * (G_0 * G_s))]
    rw [h_num]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hPin_ne).mpr
    exact m70_mul_div_assoc (G_0 * sq w_in) (4 * (G_0 * G_s)) (sq (2 * G_0 + G_s))
  have hsqD_pos : (0 : F) < sq (2 * G_0 + G_s) := sq_pos_of_ne_zero hD_ne
  have hsqD_ne : sq (2 * G_0 + G_s) ≠ 0 := ne_of_gt hsqD_pos
  have h_deficit :
      (1 : F) / 2 - (G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_in 0)) / (G_0 * sq w_in) =
      sq (2 * G_0 - G_s) / (2 * sq (2 * G_0 + G_s)) := by
    rw [h_eta_simp, m70_sub_div_sub 1 2 (4 * (G_0 * G_s)) (sq (2 * G_0 + G_s)) two_ne_zero hsqD_ne,
        one_mul]
    have h_eight : (4 : F) * (G_0 * G_s) * 2 = 4 * ((2 * G_0) * G_s) := by
      calc (4 : F) * (G_0 * G_s) * 2
        _ = 4 * ((G_0 * G_s) * 2) := mul_assoc 4 (G_0 * G_s) 2
        _ = 4 * (2 * (G_0 * G_s)) := by rw [mul_comm (G_0 * G_s) 2]
        _ = 4 * ((2 * G_0) * G_s) := by rw [← mul_assoc 2 G_0 G_s]
    rw [h_eight, m70_sq_add_sub_four_mul (2 * G_0) G_s]
  have h2sqD_pos : (0 : F) < 2 * sq (2 * G_0 + G_s) := OrderedField.mul_pos two_pos hsqD_pos
  have h_nonneg : (0 : F) ≤ sq (2 * G_0 - G_s) / (2 * sq (2 * G_0 + G_s)) :=
    m70_div_nonneg (sq_nonneg _) h2sqD_pos
  have h_le : (G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_in 0)) / (G_0 * sq w_in) ≤ (1 : F) / 2 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_deficit]
    exact h_nonneg
  have h_eq_iff :
      (G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_in 0)) / (G_0 * sq w_in) = (1 : F) / 2 ↔
        G_s = 2 * G_0 := by
    constructor
    · intro heq
      have h0 : (1 : F) / 2 -
          (G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_in 0)) / (G_0 * sq w_in) = 0 := by
        rw [heq, sub_self]
      rw [h_deficit] at h0
      have h2sqD_ne : 2 * sq (2 * G_0 + G_s) ≠ 0 := ne_of_gt h2sqD_pos
      have hsq0' : sq (2 * G_0 - G_s) = 0 := by
        have hm := congrArg (fun z => z * (2 * sq (2 * G_0 + G_s))) h0
        dsimp at hm
        rw [div_mul_cancel _ h2sqD_ne, zero_mul] at hm
        exact hm
      have hsub0 : 2 * G_0 - G_s = 0 := m70_eq_zero_of_sq_eq_zero hsq0'
      exact (sub_eq_zero_iff.mp hsub0).symm
    · intro hmatch
      have hsub0 : 2 * G_0 - G_s = 0 := sub_eq_zero_iff.mpr hmatch.symm
      have hsq0' : sq (2 * G_0 - G_s) = 0 := m70_sq_eq_zero_iff.mpr hsub0
      have hd0 : (1 : F) / 2 -
          (G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_in 0)) / (G_0 * sq w_in) = 0 := by
        rw [h_deficit, hsq0', m70_zero_div]
      exact (sub_eq_zero_iff.mp hd0).symm
  exact ⟨hv_eq, h_refl, h_trans, h_unit, h_deficit, h_le, h_eq_iff⟩


/-! ### Part II: Shattering the `50%` Ceiling — `100%` Two-Port Coherent Perfect Absorption (`Circuit Anti-Laser`) & `0% → 100%` Phase-Switched Transparency -/

/-- **Theorem 70.3 (`invented_two_port_coherent_perfect_absorber_antilaser_hundred_percent`)**:
    **Shattering the `50%` Ceiling via Coherent Perfect Absorption (`Circuit Anti-Laser`)**:
    Under symmetric in-phase two-port illumination `w_1 = w_0`, `w_2 = w_0` (`w_0 ≠ 0`, `G_0 > 0`, `G_s > 0`):
    1. Outgoing scattered waves at both ports equal `w_0 * (2 * G_0 - G_s) / (2 * G_0 + G_s)`;
    2. Total two-port absorption efficiency obeys the exact square-deficit law
       `1 - (G_s * sq v) / (2 * G_0 * sq w_0) = sq (2 * G_0 - G_s) / sq (2 * G_0 + G_s)`;
    3. **Zero outgoing scattered waves at BOTH ports (`w_out1 = 0 ∧ w_out2 = 0`) holds iff `G_s = 2 * G_0`**;
    4. **`100%` total wave absorption (`G_s * sq v = 2 * G_0 * sq w_0`) holds iff `G_s = 2 * G_0`**! -/
theorem invented_two_port_coherent_perfect_absorber_antilaser_hundred_percent
    {G_0 G_s w_0 : F} (hG0 : (0 : F) < G_0) (hGs : (0 : F) < G_s) (hw0 : w_0 ≠ 0) :
    let v := m70_cpaJunctionVoltage G_0 G_s w_0 w_0
    let w_out1 := m70_cpaScatteredWave1 G_0 G_s w_0 w_0
    let w_out2 := m70_cpaScatteredWave2 G_0 G_s w_0 w_0
    w_out1 = (w_0 * (2 * G_0 - G_s)) / (2 * G_0 + G_s) ∧
    w_out2 = (w_0 * (2 * G_0 - G_s)) / (2 * G_0 + G_s) ∧
    (1 : F) - (G_s * sq v) / (2 * G_0 * sq w_0) =
      sq (2 * G_0 - G_s) / sq (2 * G_0 + G_s) ∧
    ((w_out1 = 0 ∧ w_out2 = 0) ↔ G_s = 2 * G_0) ∧
    (G_s * sq v = 2 * G_0 * sq w_0 ↔ G_s = 2 * G_0) := by
  have h2G0 : (0 : F) < 2 * G_0 := OrderedField.mul_pos two_pos hG0
  have hD_pos : (0 : F) < 2 * G_0 + G_s := add_pos h2G0 hGs
  have hD_ne : 2 * G_0 + G_s ≠ 0 := ne_of_gt hD_pos
  have hsqD_ne : sq (2 * G_0 + G_s) ≠ 0 := mul_ne_zero hD_ne hD_ne
  have hPin_pos : (0 : F) < 2 * G_0 * sq w_0 :=
    OrderedField.mul_pos h2G0 (sq_pos_of_ne_zero hw0)
  have hPin_ne : 2 * G_0 * sq w_0 ≠ 0 := ne_of_gt hPin_pos
  have h_wout1 :
      m70_cpaScatteredWave1 G_0 G_s w_0 w_0 = (w_0 * (2 * G_0 - G_s)) / (2 * G_0 + G_s) := by
    unfold m70_cpaScatteredWave1 m70_cpaJunctionVoltage
    apply (eq_div_iff_mul_eq hD_ne).mpr
    rw [mul_sub (2 * G_0 + G_s) _ w_0, mul_div_cancel_left _ hD_ne,
        ← m70_two_mul w_0, add_mul (2 * G_0) G_s w_0, mul_sub w_0 (2 * G_0) G_s,
        mul_comm w_0 (2 * G_0), mul_comm w_0 G_s]
    have h4 : 2 * G_0 * (2 * w_0) = (2 * G_0 * w_0) + (2 * G_0 * w_0) := by
      rw [m70_two_mul w_0, mul_add (2 * G_0) w_0 w_0]
    rw [h4, sub_eq_add_neg ((2 * G_0 * w_0) + (2 * G_0 * w_0)) _,
        neg_add, add_assoc (2 * G_0 * w_0) (2 * G_0 * w_0) _,
        ← add_assoc (2 * G_0 * w_0) (-(2 * G_0 * w_0)) (-(G_s * w_0)),
        add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have h_wout2 :
      m70_cpaScatteredWave2 G_0 G_s w_0 w_0 = (w_0 * (2 * G_0 - G_s)) / (2 * G_0 + G_s) := by
    show m70_cpaScatteredWave1 G_0 G_s w_0 w_0 = _
    exact h_wout1
  have h_unit := (invented_two_port_thin_sheet_wave_kcl_and_power_unitarity
    (w_1 := w_0) (w_2 := w_0) hD_ne).2
  have h_pin_sum : G_0 * sq w_0 + G_0 * sq w_0 = 2 * G_0 * sq w_0 := by
    rw [← m70_two_mul (G_0 * sq w_0), ← mul_assoc 2 G_0 (sq w_0)]
  have h_pout_sum :
      G_0 * sq (m70_cpaScatteredWave1 G_0 G_s w_0 w_0) +
        G_0 * sq (m70_cpaScatteredWave2 G_0 G_s w_0 w_0) =
      (2 * G_0 * sq w_0) * (sq (2 * G_0 - G_s) / sq (2 * G_0 + G_s)) := by
    rw [h_wout1, h_wout2, ← m70_two_mul (G_0 * sq ((w_0 * (2 * G_0 - G_s)) / (2 * G_0 + G_s))),
        ← mul_assoc 2 G_0 _, m70_sq_div _ _ hD_ne, m70_sq_mul w_0 (2 * G_0 - G_s),
        m70_mul_div_assoc (2 * G_0) _ _, ← mul_assoc (2 * G_0) (sq w_0) (sq (2 * G_0 - G_s)),
        ← m70_mul_div_assoc (2 * G_0 * sq w_0) (sq (2 * G_0 - G_s)) (sq (2 * G_0 + G_s))]
  have h_deficit :
      (1 : F) - (G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_0 w_0)) / (2 * G_0 * sq w_0) =
      sq (2 * G_0 - G_s) / sq (2 * G_0 + G_s) := by
    apply m70_eq_of_mul_left_cancel hPin_ne
    rw [mul_sub (2 * G_0 * sq w_0) 1 _, mul_one, mul_div_cancel_left _ hPin_ne]
    have h_u2 := h_unit
    rw [h_pout_sum, h_pin_sum] at h_u2
    calc 2 * G_0 * sq w_0 - G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_0 w_0)
      _ = ((2 * G_0 * sq w_0) * (sq (2 * G_0 - G_s) / sq (2 * G_0 + G_s)) +
            G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_0 w_0)) -
          G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_0 w_0) :=
          congrArg (fun z => z - G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_0 w_0)) h_u2.symm
      _ = (2 * G_0 * sq w_0) * (sq (2 * G_0 - G_s) / sq (2 * G_0 + G_s)) := add_sub_cancel _ _
  have h_zero_out_iff :
      (m70_cpaScatteredWave1 G_0 G_s w_0 w_0 = 0 ∧
       m70_cpaScatteredWave2 G_0 G_s w_0 w_0 = 0) ↔ G_s = 2 * G_0 := by
    constructor
    · intro hpair
      have h1 := hpair.1
      rw [h_wout1] at h1
      have hm := congrArg (fun z => z * (2 * G_0 + G_s)) h1
      dsimp at hm
      rw [div_mul_cancel _ hD_ne, zero_mul] at hm
      have hsub : 2 * G_0 - G_s = 0 := by
        apply m70_eq_of_mul_left_cancel hw0
        rw [hm, mul_zero]
      exact (sub_eq_zero_iff.mp hsub).symm
    · intro hmatch
      have hsub : 2 * G_0 - G_s = 0 := sub_eq_zero_iff.mpr hmatch.symm
      have hz : (w_0 * (2 * G_0 - G_s)) / (2 * G_0 + G_s) = 0 := by
        rw [hsub, mul_zero, m70_zero_div]
      exact ⟨h_wout1.trans hz, h_wout2.trans hz⟩
  have h_abs_iff :
      G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_0 w_0) = 2 * G_0 * sq w_0 ↔ G_s = 2 * G_0 := by
    constructor
    · intro habs
      have h1 : (1 : F) -
          (G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_0 w_0)) / (2 * G_0 * sq w_0) = 0 := by
        rw [habs, m70_div_self hPin_ne, sub_self]
      rw [h_deficit] at h1
      have hm := congrArg (fun z => z * sq (2 * G_0 + G_s)) h1
      dsimp at hm
      rw [div_mul_cancel _ hsqD_ne, zero_mul] at hm
      exact (sub_eq_zero_iff.mp (m70_eq_zero_of_sq_eq_zero hm)).symm
    · intro hmatch
      have hz := h_zero_out_iff.mpr hmatch
      rw [hz.1, hz.2, h_pin_sum] at h_unit
      have h0sq : G_0 * sq (0 : F) = 0 := by
        unfold sq
        rw [mul_zero, mul_zero]
      rw [h0sq, add_zero, zero_add] at h_unit
      exact h_unit
  exact ⟨h_wout1, h_wout2, h_deficit, h_zero_out_iff, h_abs_iff⟩

/-- **Theorem 70.4 (`invented_coherent_absorber_antisymmetric_zero_loss_transparency`)**:
    **`180°` Antisymmetric Standing-Wave Node & `0%`-Loss Transparency Through a Lossy Resistor**:
    Under antisymmetric `180°` excitation (`w_1 = w_0`, `w_2 = -w_0`) on ANY thin absorber `G_s`
    (`2 * G_0 + G_s ≠ 0`, including the `100%`-absorbing CPA sheet `G_s = 2 * G_0`):
    1. A voltage standing-wave node forms directly on the resistive sheet (`v = 0`);
    2. Joule dissipation vanishes identically (`G_s * sq v = 0`, **`0%` absorption**);
    3. Both waves pass straight through the lossy resistor with `100%` lossless transmission
       (`w_out1 = -w_0`, `w_out2 = w_0`, and `G_0 * sq w_out1 + G_0 * sq w_out2 = 2 * G_0 * sq w_0`). -/
theorem invented_coherent_absorber_antisymmetric_zero_loss_transparency
    {G_0 G_s w_0 : F} (hD : 2 * G_0 + G_s ≠ 0) :
    let v := m70_cpaJunctionVoltage G_0 G_s w_0 (-w_0)
    let w_out1 := m70_cpaScatteredWave1 G_0 G_s w_0 (-w_0)
    let w_out2 := m70_cpaScatteredWave2 G_0 G_s w_0 (-w_0)
    v = 0 ∧
    G_s * sq v = 0 ∧
    w_out1 = -w_0 ∧
    w_out2 = w_0 ∧
    G_0 * sq w_out1 + G_0 * sq w_out2 = 2 * G_0 * sq w_0 := by
  have hv : m70_cpaJunctionVoltage G_0 G_s w_0 (-w_0) = 0 := by
    unfold m70_cpaJunctionVoltage
    rw [add_neg_cancel, mul_zero, m70_zero_div]
  have habs : G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_0 (-w_0)) = 0 := by
    rw [hv]
    unfold sq
    rw [mul_zero, mul_zero]
  have hwo1 : m70_cpaScatteredWave1 G_0 G_s w_0 (-w_0) = -w_0 := by
    unfold m70_cpaScatteredWave1
    rw [hv, sub_eq_add_neg, zero_add]
  have hwo2 : m70_cpaScatteredWave2 G_0 G_s w_0 (-w_0) = w_0 := by
    unfold m70_cpaScatteredWave2
    rw [hv, sub_eq_add_neg, neg_neg, zero_add]
  have hpout :
      G_0 * sq (m70_cpaScatteredWave1 G_0 G_s w_0 (-w_0)) +
        G_0 * sq (m70_cpaScatteredWave2 G_0 G_s w_0 (-w_0)) =
      2 * G_0 * sq w_0 := by
    have h_unit := (invented_two_port_thin_sheet_wave_kcl_and_power_unitarity
      (w_1 := w_0) (w_2 := -w_0) hD).2
    rw [habs, add_zero, m70_sq_neg w_0, ← m70_two_mul (G_0 * sq w_0),
        ← mul_assoc 2 G_0 (sq w_0)] at h_unit
    exact h_unit
  exact ⟨hv, habs, hwo1, hwo2, hpout⟩

/-- **Theorem 70.5 (`invented_coherent_absorber_continuous_phase_modulation_law`)**:
    **All-Linear Wave-on-Wave Coherent Phase Modulator (`0% → 50% → 100%` Extinction Law)**:
    At the CPA matching sheet `G_s = 2 * G_0` (`G_0 > 0`, `w_0 ≠ 0`), let Port 1 carry reference
    phasor `(w_0, 0)` and Port 2 carry phase-shifted equal-amplitude phasor `(w_0 * c, w_0 * s)`
    on the unit phase circle `sq c + sq s = 1` (`c = cos φ`, `s = sin φ`):
    1. Total incident two-port phasor power is constant `P_in = 2 * G_0 * sq w_0`;
    2. Absorbed phasor power `P_abs = G_s * (sq v_re + sq v_im)` obeys the exact phase modulation law
       `P_abs = (2 * G_0 * sq w_0) * ((1 + c) / 2)` (`η_CPA(c, s) = (1 + c) / 2`);
    3. Modulation efficiency is bounded across `0 ≤ (1 + c) / 2 ≤ 1`, achieving `1` (`100%` CPA)
       at `c = 1` (`φ = 0°`), `1 / 2` (`50%`) at `c = 0` (`φ = ±90°`), and `0` (`0%` lossless
       transparency) at `c = -1` (`φ = 180°`). -/
theorem invented_coherent_absorber_continuous_phase_modulation_law
    {G_0 w_0 c s : F} (hG0 : (0 : F) < G_0) (hw0 : w_0 ≠ 0) (h_unit_circle : sq c + sq s = 1) :
    let G_s := 2 * G_0
    let v_re := m70_cpaJunctionVoltage G_0 G_s w_0 (w_0 * c)
    let v_im := m70_cpaJunctionVoltage G_0 G_s 0 (w_0 * s)
    let P_in := G_0 * (sq w_0 + sq (0 : F)) + G_0 * (sq (w_0 * c) + sq (w_0 * s))
    let P_abs := G_s * (sq v_re + sq v_im)
    P_in = 2 * G_0 * sq w_0 ∧
    P_abs = (2 * G_0 * sq w_0) * ((1 + c) / 2) ∧
    P_abs / P_in = (1 + c) / 2 ∧
    (0 : F) ≤ (1 + c) / 2 ∧
    (1 + c) / 2 ≤ 1 := by
  have h2G0_pos : (0 : F) < 2 * G_0 := OrderedField.mul_pos two_pos hG0
  have hPin_ne : 2 * G_0 * sq w_0 ≠ 0 :=
    ne_of_gt (OrderedField.mul_pos h2G0_pos (sq_pos_of_ne_zero hw0))
  have h_pin :
      G_0 * (sq w_0 + sq (0 : F)) + G_0 * (sq (w_0 * c) + sq (w_0 * s)) = 2 * G_0 * sq w_0 := by
    have hsq0 : sq (0 : F) = 0 := m70_sq_eq_zero_iff.mpr rfl
    rw [hsq0, add_zero, m70_sq_mul w_0 c, m70_sq_mul w_0 s,
        ← mul_add (sq w_0) (sq c) (sq s), h_unit_circle, mul_one,
        ← m70_two_mul (G_0 * sq w_0), ← mul_assoc 2 G_0 (sq w_0)]
  have hD_eq : 2 * G_0 + 2 * G_0 = (2 * G_0) * 2 := (m70_mul_two (2 * G_0)).symm
  have h2G0_ne : 2 * G_0 ≠ 0 := ne_of_gt h2G0_pos
  have hv_re :
      m70_cpaJunctionVoltage G_0 (2 * G_0) w_0 (w_0 * c) = (w_0 * (1 + c)) / 2 := by
    unfold m70_cpaJunctionVoltage
    have hw1c : w_0 + w_0 * c = w_0 * (1 + c) := by
      rw [mul_add w_0 1 c, mul_one]
    rw [hw1c, hD_eq]
    exact m70_mul_div_mul_left (2 * G_0) (w_0 * (1 + c)) 2 h2G0_ne two_ne_zero
  have hv_im :
      m70_cpaJunctionVoltage G_0 (2 * G_0) 0 (w_0 * s) = (w_0 * s) / 2 := by
    unfold m70_cpaJunctionVoltage
    rw [zero_add, hD_eq]
    exact m70_mul_div_mul_left (2 * G_0) (w_0 * s) 2 h2G0_ne two_ne_zero
  have hsq1 : sq (1 : F) = 1 := mul_one (1 : F)
  have h_trig_plus : sq (1 + c) + sq s = 2 * (1 + c) := by
    rw [m70_sq_add (1 : F) c, hsq1, one_mul, add_assoc (1 + 2 * c) (sq c) (sq s), h_unit_circle]
    calc (1 + 2 * c) + 1
      _ = (1 + 1) + 2 * c := by
          rw [add_assoc 1 (2 * c) 1, add_comm (2 * c) 1, ← add_assoc 1 1 (2 * c)]
      _ = 2 * 1 + 2 * c := by
          have h21 : (1 : F) + 1 = 2 * 1 := (mul_one (2 : F)).symm
          rw [h21]
      _ = 2 * (1 + c) := (mul_add 2 1 c).symm
  have h_trig_minus : sq (1 - c) + sq s = 2 * (1 - c) := by
    rw [m70_sq_sub (1 : F) c, hsq1, one_mul, add_assoc (1 - 2 * c) (sq c) (sq s), h_unit_circle,
        sub_eq_add_neg 1 (2 * c), add_assoc 1 (-(2 * c)) 1,
        add_comm (-(2 * c)) 1, ← add_assoc 1 1 (-(2 * c)), ← sub_eq_add_neg]
    show (2 : F) - 2 * c = 2 * (1 - c)
    rw [mul_sub 2 1 c, mul_one]
  have h_pabs :
      (2 * G_0) *
        (sq (m70_cpaJunctionVoltage G_0 (2 * G_0) w_0 (w_0 * c)) +
         sq (m70_cpaJunctionVoltage G_0 (2 * G_0) 0 (w_0 * s))) =
      (2 * G_0 * sq w_0) * ((1 + c) / 2) := by
    rw [hv_re, hv_im, m70_sq_div _ 2 two_ne_zero, m70_sq_div _ 2 two_ne_zero]
    have hsq2_ne : sq (2 : F) ≠ 0 := mul_ne_zero two_ne_zero two_ne_zero
    rw [m70_add_div_same _ _ (sq 2) hsq2_ne, m70_sq_mul w_0 (1 + c), m70_sq_mul w_0 s,
        ← mul_add (sq w_0) (sq (1 + c)) (sq s), h_trig_plus]
    have h_div2 : (sq w_0 * (2 * (1 + c))) / sq (2 : F) = sq w_0 * ((1 + c) / 2) := by
      unfold sq
      calc ((w_0 * w_0) * (2 * (1 + c))) / (2 * 2)
        _ = (2 * ((w_0 * w_0) * (1 + c))) / (2 * 2) := by
            rw [← mul_assoc (w_0 * w_0) 2 (1 + c), mul_comm (w_0 * w_0) 2,
                mul_assoc 2 (w_0 * w_0) (1 + c)]
        _ = ((w_0 * w_0) * (1 + c)) / 2 :=
            m70_mul_div_mul_left 2 ((w_0 * w_0) * (1 + c)) 2 two_ne_zero two_ne_zero
        _ = (w_0 * w_0) * ((1 + c) / 2) := (m70_mul_div_assoc (w_0 * w_0) (1 + c) 2).symm
    rw [h_div2, ← mul_assoc (2 * G_0) (sq w_0) ((1 + c) / 2)]
  have h_ratio :
      ((2 * G_0) *
        (sq (m70_cpaJunctionVoltage G_0 (2 * G_0) w_0 (w_0 * c)) +
         sq (m70_cpaJunctionVoltage G_0 (2 * G_0) 0 (w_0 * s)))) /
      (G_0 * (sq w_0 + sq (0 : F)) + G_0 * (sq (w_0 * c) + sq (w_0 * s))) =
      (1 + c) / 2 := by
    rw [h_pabs, h_pin]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hPin_ne).mpr
    rfl
  have h_1pc_nn : (0 : F) ≤ (1 + c) / 2 := by
    have h2_1pc : (0 : F) ≤ 2 * (1 + c) := by
      rw [← h_trig_plus]
      exact add_nonneg (sq_nonneg (1 + c)) (sq_nonneg s)
    have h4 : (1 + c) / 2 = (2 * (1 + c)) / 4 := by
      rw [← m70_two_mul_two]
      exact (m70_mul_div_mul_left 2 (1 + c) 2 two_ne_zero two_ne_zero).symm
    rw [h4]
    exact m70_div_nonneg h2_1pc four_pos
  have h_1pc_le1 : (1 + c) / 2 ≤ 1 := by
    apply hyst_sub_nonneg_iff.mp
    have h_diff : (1 : F) - (1 + c) / 2 = (sq (1 - c) + sq s) / 4 := by
      have h1_rw : (1 : F) - (1 + c) / 2 = (2 : F) / 2 - (1 + c) / 2 :=
        congrArg (fun z => z - (1 + c) / 2) (m70_div_self two_ne_zero).symm
      have h2sub : (2 : F) - (1 + c) = 1 - c := by
        show (1 + 1) - (1 + c) = 1 - c
        rw [sub_eq_add_neg (1 + 1) (1 + c), neg_add 1 c,
            add_add_add_comm 1 1 (-1) (-c), add_neg_cancel 1, zero_add, ← sub_eq_add_neg]
      rw [h_trig_minus, ← m70_two_mul_two,
          m70_mul_div_mul_left 2 (1 - c) 2 two_ne_zero two_ne_zero,
          h1_rw, m70_sub_div_same 2 (1 + c) 2 two_ne_zero, h2sub]
    rw [h_diff]
    exact m70_div_nonneg (add_nonneg (sq_nonneg (1 - c)) (sq_nonneg s)) four_pos
  exact ⟨h_pin, h_pabs, h_ratio, h_1pc_nn, h_1pc_le1⟩


/-! ### Part III: Counter-Intuitive Loss-Induced Revival in Coupled Resonators -/

/-- Primary resonator voltage `v_1(G_2) = (G_2 / (G_1 * G_2 + sq X_m)) * I_s` in a reactively coupled
    2-resonator dimer at resonance (`G_1 * v_1 + X_m * v_2 = I_s`, `-X_m * v_1 + G_2 * v_2 = 0`). -/
def m70_dimerPrimaryVoltage (G_1 G_2 X_m I_s : F) : F :=
  (G_2 / (G_1 * G_2 + sq X_m)) * I_s

/-- Secondary quadrature resonator voltage `v_2(G_2) = (X_m / (G_1 * G_2 + sq X_m)) * I_s`. -/
def m70_dimerSecondaryVoltage (G_1 G_2 X_m I_s : F) : F :=
  (X_m / (G_1 * G_2 + sq X_m)) * I_s

/-- Power absorbed/detected in Lossy Resonator 2: `P_2(G_2) = G_2 * sq (v_2(G_2))`. -/
def m70_dimerSecondaryPower (G_1 G_2 X_m I_s : F) : F :=
  G_2 * sq (m70_dimerSecondaryVoltage G_1 G_2 X_m I_s)

/-- **Theorem 70.6 (`invented_coupled_resonator_dimer_kcl_and_fano_destructive_blocking`)**:
    **Coupled-Resonator Dimer KCL, Passive Power Balance, & Lossless-Secondary Fano Blocking**:
    For two reactively coupled resonators (`G_1 * G_2 + sq X_m ≠ 0`):
    1. `(v_1, v_2)` solves coupled-mode KCL `G_1 * v_1 + X_m * v_2 = I_s` and `-X_m * v_1 + G_2 * v_2 = 0`;
    2. Input source power equals total Joule dissipation: `v_1 * I_s = G_1 * sq v_1 + G_2 * sq v_2`;
    3. **Fano Destructive Blocking at Zero Secondary Loss (`G_2 = 0`, `X_m ≠ 0`)**: When Resonator 2
       is completely lossless (`G_2 = 0`), destructive coupled-mode interference clamps primary
       resonator voltage AND input power to **identically zero** (`v_1 = 0` and `v_1 * I_s = 0`)! -/
theorem invented_coupled_resonator_dimer_kcl_and_fano_destructive_blocking
    {G_1 G_2 X_m I_s : F} (hD : G_1 * G_2 + sq X_m ≠ 0) :
    let v_1 := m70_dimerPrimaryVoltage G_1 G_2 X_m I_s
    let v_2 := m70_dimerSecondaryVoltage G_1 G_2 X_m I_s
    G_1 * v_1 + X_m * v_2 = I_s ∧
    (-X_m) * v_1 + G_2 * v_2 = 0 ∧
    v_1 * I_s = G_1 * sq v_1 + G_2 * sq v_2 ∧
    (X_m ≠ 0 → m70_dimerPrimaryVoltage G_1 0 X_m I_s = 0 ∧
      m70_dimerPrimaryVoltage G_1 0 X_m I_s * I_s = 0) := by
  have h_kcl1 :
      G_1 * m70_dimerPrimaryVoltage G_1 G_2 X_m I_s +
        X_m * m70_dimerSecondaryVoltage G_1 G_2 X_m I_s = I_s := by
    unfold m70_dimerPrimaryVoltage m70_dimerSecondaryVoltage
    rw [← mul_assoc G_1 _ I_s, ← mul_assoc X_m _ I_s, ← add_mul _ _ I_s,
        m70_mul_div_assoc G_1 G_2 _, m70_mul_div_assoc X_m X_m _,
        m70_add_div_same (G_1 * G_2) (X_m * X_m) (G_1 * G_2 + sq X_m) hD]
    show ((G_1 * G_2 + sq X_m) / (G_1 * G_2 + sq X_m)) * I_s = I_s
    rw [m70_div_self hD, one_mul]
  have h_kcl2 :
      (-X_m) * m70_dimerPrimaryVoltage G_1 G_2 X_m I_s +
        G_2 * m70_dimerSecondaryVoltage G_1 G_2 X_m I_s = 0 := by
    unfold m70_dimerPrimaryVoltage m70_dimerSecondaryVoltage
    rw [← mul_assoc (-X_m) _ I_s, ← mul_assoc G_2 _ I_s, ← add_mul _ _ I_s,
        m70_mul_div_assoc (-X_m) G_2 _, m70_mul_div_assoc G_2 X_m _,
        m70_add_div_same ((-X_m) * G_2) (G_2 * X_m) _ hD,
        neg_mul X_m G_2, mul_comm G_2 X_m, neg_add_cancel (X_m * G_2),
        m70_zero_div, zero_mul]
  have h_pbal :
      m70_dimerPrimaryVoltage G_1 G_2 X_m I_s * I_s =
      G_1 * sq (m70_dimerPrimaryVoltage G_1 G_2 X_m I_s) +
        G_2 * sq (m70_dimerSecondaryVoltage G_1 G_2 X_m I_s) := by
    let v1 := m70_dimerPrimaryVoltage G_1 G_2 X_m I_s
    let v2 := m70_dimerSecondaryVoltage G_1 G_2 X_m I_s
    have h2 : v2 * ((-X_m) * v1 + G_2 * v2) = 0 := by rw [h_kcl2, mul_zero]
    calc v1 * I_s
      _ = v1 * (G_1 * v1 + X_m * v2) + 0 := by rw [h_kcl1, add_zero]
      _ = v1 * (G_1 * v1 + X_m * v2) + v2 * ((-X_m) * v1 + G_2 * v2) := by rw [h2]
      _ = (G_1 * sq v1 + v1 * (X_m * v2)) + (-(v1 * (X_m * v2)) + G_2 * sq v2) := by
          unfold sq
          rw [mul_add v1 (G_1 * v1) (X_m * v2), mul_add v2 ((-X_m) * v1) (G_2 * v2),
              ← mul_assoc v1 G_1 v1, mul_comm v1 G_1, mul_assoc G_1 v1 v1,
              ← mul_assoc v2 G_2 v2, mul_comm v2 G_2, mul_assoc G_2 v2 v2]
          have h_cross : v2 * ((-X_m) * v1) = -(v1 * (X_m * v2)) := by
            rw [neg_mul X_m v1, mul_neg v2 (X_m * v1),
                ← mul_assoc v2 X_m v1, mul_comm v2 X_m,
                mul_comm (X_m * v2) v1]
          rw [h_cross]
      _ = G_1 * sq v1 + G_2 * sq v2 := by
          rw [add_assoc (G_1 * sq v1) (v1 * (X_m * v2)) _,
              ← add_assoc (v1 * (X_m * v2)) (-(v1 * (X_m * v2))) (G_2 * sq v2),
              add_neg_cancel, zero_add]
  have h_fano : X_m ≠ 0 →
      m70_dimerPrimaryVoltage G_1 0 X_m I_s = 0 ∧
      m70_dimerPrimaryVoltage G_1 0 X_m I_s * I_s = 0 := by
    intro _
    have hv0 : m70_dimerPrimaryVoltage G_1 0 X_m I_s = 0 := by
      unfold m70_dimerPrimaryVoltage
      rw [m70_zero_div, zero_mul]
    refine ⟨hv0, ?_⟩
    rw [hv0, zero_mul]
  exact ⟨h_kcl1, h_kcl2, h_pbal, h_fano⟩

/-- Key polynomial cancellation for over-coupled secondary power revival:
    `b * (g * a + x)² - a * (g * b + x)² = (b - a) * (x² - g² * (a * b))`. -/
theorem m70_overcoupled_power_diff_poly (g a b x : F) :
    b * sq (g * a + x) - a * sq (g * b + x) =
      (b - a) * (sq x - sq g * (a * b)) := by
  rw [m70_sq_add (g * a) x, m70_sq_add (g * b) x]
  have hb_exp :
      b * (sq (g * a) + 2 * ((g * a) * x) + sq x) =
      (b * sq (g * a) + b * sq x) + 2 * (g * (a * b) * x) := by
    rw [mul_add b (sq (g * a) + 2 * ((g * a) * x)) (sq x),
        mul_add b (sq (g * a)) (2 * ((g * a) * x)),
        add_assoc (b * sq (g * a)) _ (b * sq x),
        add_comm (b * (2 * ((g * a) * x))) (b * sq x),
        ← add_assoc (b * sq (g * a)) (b * sq x) _]
    have h_mid : b * (2 * ((g * a) * x)) = 2 * (g * (a * b) * x) := by
      calc b * (2 * ((g * a) * x))
        _ = 2 * (b * ((g * a) * x)) := by
            rw [← mul_assoc b 2 _, mul_comm b 2, mul_assoc 2 b _]
        _ = 2 * (((g * a) * b) * x) := by
            rw [← mul_assoc b (g * a) x, mul_comm b (g * a)]
        _ = 2 * ((g * (a * b)) * x) := by rw [mul_assoc g a b]
    rw [h_mid]
  have ha_exp :
      a * (sq (g * b) + 2 * ((g * b) * x) + sq x) =
      (a * sq (g * b) + a * sq x) + 2 * (g * (a * b) * x) := by
    rw [mul_add a (sq (g * b) + 2 * ((g * b) * x)) (sq x),
        mul_add a (sq (g * b)) (2 * ((g * b) * x)),
        add_assoc (a * sq (g * b)) _ (a * sq x),
        add_comm (a * (2 * ((g * b) * x))) (a * sq x),
        ← add_assoc (a * sq (g * b)) (a * sq x) _]
    have h_mid : a * (2 * ((g * b) * x)) = 2 * (g * (a * b) * x) := by
      calc a * (2 * ((g * b) * x))
        _ = 2 * (a * ((g * b) * x)) := by
            rw [← mul_assoc a 2 _, mul_comm a 2, mul_assoc 2 a _]
        _ = 2 * (((g * b) * a) * x) := by
            rw [← mul_assoc a (g * b) x, mul_comm a (g * b)]
        _ = 2 * ((g * (a * b)) * x) := by rw [mul_assoc g b a, mul_comm b a]
    rw [h_mid]
  rw [hb_exp, ha_exp]
  have h_cancel_mid : ∀ u v m : F, (u + m) - (v + m) = u - v := by
    intro u v m
    rw [← sub_add_sub_comm u v m m, sub_self, add_zero]
  rw [h_cancel_mid]
  have h_ab1 : b * sq (g * a) = (sq g * (a * b)) * a := by
    rw [m70_sq_mul g a]
    unfold sq
    calc b * ((g * g) * (a * a))
      _ = (g * g) * (b * (a * a)) := by
          rw [← mul_assoc b (g * g) (a * a), mul_comm b (g * g), mul_assoc (g * g) b (a * a)]
      _ = (g * g) * ((a * b) * a) := by
          rw [← mul_assoc b a a, mul_comm b a]
      _ = ((g * g) * (a * b)) * a := (mul_assoc (g * g) (a * b) a).symm
  have h_ab2 : a * sq (g * b) = (sq g * (a * b)) * b := by
    rw [m70_sq_mul g b]
    unfold sq
    calc a * ((g * g) * (b * b))
      _ = (g * g) * (a * (b * b)) := by
          rw [← mul_assoc a (g * g) (b * b), mul_comm a (g * g), mul_assoc (g * g) a (b * b)]
      _ = (g * g) * ((a * b) * b) := by rw [← mul_assoc a b b]
      _ = ((g * g) * (a * b)) * b := (mul_assoc (g * g) (a * b) b).symm
  rw [h_ab1, h_ab2]
  calc ((sq g * (a * b)) * a + b * sq x) - ((sq g * (a * b)) * b + a * sq x)
    _ = (b * sq x - a * sq x) - ((sq g * (a * b)) * b - (sq g * (a * b)) * a) := by
        rw [add_comm ((sq g * (a * b)) * a) (b * sq x),
            add_comm ((sq g * (a * b)) * b) (a * sq x),
            ← sub_add_sub_comm (b * sq x) (a * sq x)
              ((sq g * (a * b)) * a) ((sq g * (a * b)) * b),
            sub_eq_add_neg (b * sq x - a * sq x) _,
            neg_sub ((sq g * (a * b)) * b) ((sq g * (a * b)) * a)]
    _ = (b - a) * sq x - (sq g * (a * b)) * (b - a) := by
        rw [← sub_mul b a (sq x), ← mul_sub (sq g * (a * b)) b a]
    _ = (b - a) * sq x - (b - a) * (sq g * (a * b)) := by
        rw [mul_comm (sq g * (a * b)) (b - a)]
    _ = (b - a) * (sq x - sq g * (a * b)) := (mul_sub (b - a) (sq x) (sq g * (a * b))).symm

/-- **Theorem 70.7 (`invented_loss_induced_transmission_revival_in_coupled_dimer`)**:
    **100%-Passive Counter-Intuitive Loss-Induced Amplitude & Signal-Power Revival**:
    In a reactively coupled passive dimer (`G_1 > 0`, `X_m ≠ 0`, `I_s > 0`) as secondary loss
    conductance increases (`0 < G_2a < G_2b`):
    1. **Unconditional Primary Voltage Revival**: Primary amplitude `v_1(G_2)` **strictly increases**
       with loss (`v_1(G_2a) < v_1(G_2b)`), with exact difference
       `v_1(G_2b) - v_1(G_2a) = (sq X_m * (G_2b - G_2a) * I_s) / ((G_1 * G_2a + sq X_m) * (G_1 * G_2b + sq X_m))`;
    2. **Over-Coupled Secondary Absorbed-Power Revival**: Signal power `P_2(G_2) = G_2 * sq (v_2(G_2))`
       delivered into Lossy Resonator 2 obeys
       `P_2(G_2b) - P_2(G_2a) = ((sq X_m * sq I_s) * ((G_2b - G_2a) * (sq (sq X_m) - sq G_1 * (G_2a * G_2b)))) / (sq (G_1 * G_2a + sq X_m) * sq (G_1 * G_2b + sq X_m))`,
       so in the strongly coupled / over-coupled regime `sq G_1 * (G_2a * G_2b) < sq (sq X_m)`
       (in particular whenever `G_1 * G_2b ≤ sq X_m`), **increasing secondary loss `G_2` strictly
       INCREASES power delivered to Resonator 2 (`P_2(G_2a) < P_2(G_2b)`)**!
    3. **Critical-Coupling Available-Power Ceiling**: For every `G_2 > 0`,
       `sq I_s / (4 * G_1) - P_2(G_2) = (sq I_s * sq (sq X_m - G_1 * G_2)) / (4 * G_1 * sq (G_1 * G_2 + sq X_m)) ≥ 0`
       (`P_2(G_2) ≤ sq I_s / (4 * G_1)`). -/
theorem invented_loss_induced_transmission_revival_in_coupled_dimer
    {G_1 G_2a G_2b X_m I_s : F}
    (hG1 : (0 : F) < G_1) (hXm : X_m ≠ 0) (hIs : (0 : F) < I_s)
    (hG2a : (0 : F) < G_2a) (hG2_lt : G_2a < G_2b) :
    let D_a := G_1 * G_2a + sq X_m
    let D_b := G_1 * G_2b + sq X_m
    let v_1a := m70_dimerPrimaryVoltage G_1 G_2a X_m I_s
    let v_1b := m70_dimerPrimaryVoltage G_1 G_2b X_m I_s
    let P_2a := m70_dimerSecondaryPower G_1 G_2a X_m I_s
    let P_2b := m70_dimerSecondaryPower G_1 G_2b X_m I_s
    v_1b - v_1a = (sq X_m * (G_2b - G_2a) * I_s) / (D_a * D_b) ∧
    v_1a < v_1b ∧
    P_2b - P_2a =
      ((sq X_m * sq I_s) * ((G_2b - G_2a) * (sq (sq X_m) - sq G_1 * (G_2a * G_2b)))) /
        (sq D_a * sq D_b) ∧
    (sq G_1 * (G_2a * G_2b) < sq (sq X_m) → P_2a < P_2b) ∧
    (G_1 * G_2b ≤ sq X_m → P_2a < P_2b) ∧
    (sq I_s / (4 * G_1) - P_2a =
      (sq I_s * sq (sq X_m - G_1 * G_2a)) / (4 * G_1 * sq D_a) ∧
     P_2a ≤ sq I_s / (4 * G_1)) := by
  have hG2b : (0 : F) < G_2b := OrderedField.lt_trans hG2a hG2_lt
  have hsqXm : (0 : F) < sq X_m := sq_pos_of_ne_zero hXm
  have hDa_pos : (0 : F) < G_1 * G_2a + sq X_m := add_pos (OrderedField.mul_pos hG1 hG2a) hsqXm
  have hDb_pos : (0 : F) < G_1 * G_2b + sq X_m := add_pos (OrderedField.mul_pos hG1 hG2b) hsqXm
  have hDa_ne : G_1 * G_2a + sq X_m ≠ 0 := ne_of_gt hDa_pos
  have hDb_ne : G_1 * G_2b + sq X_m ≠ 0 := ne_of_gt hDb_pos
  have h_v1_diff :
      m70_dimerPrimaryVoltage G_1 G_2b X_m I_s - m70_dimerPrimaryVoltage G_1 G_2a X_m I_s =
      (sq X_m * (G_2b - G_2a) * I_s) / ((G_1 * G_2a + sq X_m) * (G_1 * G_2b + sq X_m)) := by
    unfold m70_dimerPrimaryVoltage
    rw [← sub_mul _ _ I_s,
        m70_sub_div_sub G_2b (G_1 * G_2b + sq X_m) G_2a (G_1 * G_2a + sq X_m) hDb_ne hDa_ne]
    have h_num :
        G_2b * (G_1 * G_2a + sq X_m) - G_2a * (G_1 * G_2b + sq X_m) = sq X_m * (G_2b - G_2a) := by
      rw [mul_add G_2b (G_1 * G_2a) (sq X_m), mul_add G_2a (G_1 * G_2b) (sq X_m)]
      have hc : G_2b * (G_1 * G_2a) = G_2a * (G_1 * G_2b) := by
        calc G_2b * (G_1 * G_2a)
          _ = G_2b * (G_2a * G_1) := by rw [mul_comm G_1 G_2a]
          _ = (G_2a * G_2b) * G_1 := by rw [← mul_assoc G_2b G_2a G_1, mul_comm G_2b G_2a]
          _ = G_2a * (G_1 * G_2b) := by rw [mul_assoc G_2a G_2b G_1, mul_comm G_2b G_1]
      rw [hc, ← sub_add_sub_comm (G_2a * (G_1 * G_2b)) (G_2a * (G_1 * G_2b))
            (G_2b * sq X_m) (G_2a * sq X_m), sub_self, zero_add,
          ← sub_mul G_2b G_2a (sq X_m), mul_comm (G_2b - G_2a) (sq X_m)]
    rw [h_num, mul_comm (G_1 * G_2b + sq X_m) (G_1 * G_2a + sq X_m),
        mul_comm ((sq X_m * (G_2b - G_2a)) / _) I_s,
        m70_mul_div_assoc I_s (sq X_m * (G_2b - G_2a)) _,
        mul_comm I_s (sq X_m * (G_2b - G_2a))]
  have h_v1_lt :
      m70_dimerPrimaryVoltage G_1 G_2a X_m I_s < m70_dimerPrimaryVoltage G_1 G_2b X_m I_s := by
    apply lt_of_sub_pos
    rw [h_v1_diff]
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos hsqXm (sub_pos_of_lt hG2_lt)) hIs)
      (OrderedField.mul_pos hDa_pos hDb_pos)
  have h_p2_form : ∀ G_2 : F, G_1 * G_2 + sq X_m ≠ 0 →
      m70_dimerSecondaryPower G_1 G_2 X_m I_s =
      (sq X_m * sq I_s) * (G_2 / sq (G_1 * G_2 + sq X_m)) := by
    intro G_2 hD2
    unfold m70_dimerSecondaryPower m70_dimerSecondaryVoltage
    rw [m70_sq_mul _ I_s, m70_sq_div X_m _ hD2]
    calc G_2 * ((sq X_m / sq (G_1 * G_2 + sq X_m)) * sq I_s)
      _ = G_2 * ((sq X_m * sq I_s) / sq (G_1 * G_2 + sq X_m)) := by
          rw [mul_comm (sq X_m / _) (sq I_s), m70_mul_div_assoc (sq I_s) (sq X_m) _,
              mul_comm (sq I_s) (sq X_m)]
      _ = ((sq X_m * sq I_s) * G_2) / sq (G_1 * G_2 + sq X_m) := by
          rw [m70_mul_div_assoc G_2 (sq X_m * sq I_s) _, mul_comm G_2 (sq X_m * sq I_s)]
      _ = (sq X_m * sq I_s) * (G_2 / sq (G_1 * G_2 + sq X_m)) :=
          (m70_mul_div_assoc (sq X_m * sq I_s) G_2 _).symm
  have hsqDa_ne : sq (G_1 * G_2a + sq X_m) ≠ 0 := mul_ne_zero hDa_ne hDa_ne
  have hsqDb_ne : sq (G_1 * G_2b + sq X_m) ≠ 0 := mul_ne_zero hDb_ne hDb_ne
  have h_p2_diff :
      m70_dimerSecondaryPower G_1 G_2b X_m I_s - m70_dimerSecondaryPower G_1 G_2a X_m I_s =
      ((sq X_m * sq I_s) * ((G_2b - G_2a) * (sq (sq X_m) - sq G_1 * (G_2a * G_2b)))) /
        (sq (G_1 * G_2a + sq X_m) * sq (G_1 * G_2b + sq X_m)) := by
    rw [h_p2_form G_2b hDb_ne, h_p2_form G_2a hDa_ne, ← mul_sub (sq X_m * sq I_s) _ _,
        m70_sub_div_sub G_2b _ G_2a _ hsqDb_ne hsqDa_ne,
        m70_overcoupled_power_diff_poly G_1 G_2a G_2b (sq X_m),
        mul_comm (sq (G_1 * G_2b + sq X_m)) (sq (G_1 * G_2a + sq X_m)),
        m70_mul_div_assoc (sq X_m * sq I_s) _ _]
  have h_p2_revival :
      sq G_1 * (G_2a * G_2b) < sq (sq X_m) →
        m70_dimerSecondaryPower G_1 G_2a X_m I_s < m70_dimerSecondaryPower G_1 G_2b X_m I_s := by
    intro h_over
    apply lt_of_sub_pos
    rw [h_p2_diff]
    have h_num_pos :
        (0 : F) < (sq X_m * sq I_s) * ((G_2b - G_2a) * (sq (sq X_m) - sq G_1 * (G_2a * G_2b))) :=
      OrderedField.mul_pos
        (OrderedField.mul_pos hsqXm (sq_pos_of_ne_zero (ne_of_gt hIs)))
        (OrderedField.mul_pos (sub_pos_of_lt hG2_lt) (sub_pos_of_lt h_over))
    have h_den_pos :
        (0 : F) < sq (G_1 * G_2a + sq X_m) * sq (G_1 * G_2b + sq X_m) :=
      OrderedField.mul_pos (sq_pos_of_ne_zero hDa_ne) (sq_pos_of_ne_zero hDb_ne)
    exact div_pos h_num_pos h_den_pos
  have h_p2_from_crit :
      G_1 * G_2b ≤ sq X_m →
        m70_dimerSecondaryPower G_1 G_2a X_m I_s < m70_dimerSecondaryPower G_1 G_2b X_m I_s := by
    intro h_crit
    apply h_p2_revival
    have h1 : G_1 * G_2a < G_1 * G_2b := mul_lt_mul_of_pos_left hG2_lt hG1
    have h2 : G_1 * G_2a < sq X_m := by
      cases (le_iff_lt_or_eq (G_1 * G_2b) (sq X_m)).mp h_crit with
      | inl hlt => exact OrderedField.lt_trans h1 hlt
      | inr heq => rw [← heq]; exact h1
    have h_prod1 : (G_1 * G_2a) * (G_1 * G_2b) < sq X_m * (G_1 * G_2b) :=
      mul_lt_mul_of_pos_right h2 (OrderedField.mul_pos hG1 hG2b)
    have h_prod2 : sq X_m * (G_1 * G_2b) ≤ sq (sq X_m) :=
      m70_mul_le_mul_of_nonneg_left h_crit (le_of_lt hsqXm)
    have h_rearr_prod : sq G_1 * (G_2a * G_2b) = (G_1 * G_2a) * (G_1 * G_2b) :=
      mul_mul_mul_comm G_1 G_1 G_2a G_2b
    rw [h_rearr_prod]
    cases (le_iff_lt_or_eq (sq X_m * (G_1 * G_2b)) (sq (sq X_m))).mp h_prod2 with
    | inl hlt => exact OrderedField.lt_trans h_prod1 hlt
    | inr heq => rw [← heq]; exact h_prod1
  have h4G1_pos : (0 : F) < 4 * G_1 := OrderedField.mul_pos four_pos hG1
  have h4G1_ne : 4 * G_1 ≠ 0 := ne_of_gt h4G1_pos
  have h_ceil_id :
      sq I_s / (4 * G_1) - m70_dimerSecondaryPower G_1 G_2a X_m I_s =
      (sq I_s * sq (sq X_m - G_1 * G_2a)) / (4 * G_1 * sq (G_1 * G_2a + sq X_m)) := by
    rw [h_p2_form G_2a hDa_ne]
    have h_t1 : sq I_s / (4 * G_1) = sq I_s * ((1 : F) / (4 * G_1)) := by
      rw [m70_mul_div_assoc (sq I_s) 1 (4 * G_1), mul_one]
    have h_t2 :
        (sq X_m * sq I_s) * (G_2a / sq (G_1 * G_2a + sq X_m)) =
        sq I_s * ((sq X_m * G_2a) / sq (G_1 * G_2a + sq X_m)) := by
      rw [mul_comm (sq X_m) (sq I_s), mul_assoc (sq I_s) (sq X_m) _,
          m70_mul_div_assoc (sq X_m) G_2a _]
    rw [h_t1, h_t2, ← mul_sub (sq I_s) _ _,
        m70_sub_div_sub 1 (4 * G_1) (sq X_m * G_2a) _ h4G1_ne hsqDa_ne,
        one_mul, m70_mul_div_assoc (sq I_s) _ _]
    have h4x : (sq X_m * G_2a) * (4 * G_1) = 4 * (sq X_m * (G_1 * G_2a)) := by
      calc (sq X_m * G_2a) * (4 * G_1)
        _ = (4 * sq X_m) * (G_2a * G_1) := by
            rw [mul_comm 4 G_1, mul_mul_mul_comm (sq X_m) G_2a G_1 4,
                mul_comm (sq X_m * G_1) (G_2a * 4)]
            calc (G_2a * 4) * (sq X_m * G_1)
              _ = (4 * G_2a) * (sq X_m * G_1) := by rw [mul_comm G_2a 4]
              _ = (4 * sq X_m) * (G_2a * G_1) := mul_mul_mul_comm 4 G_2a (sq X_m) G_1
        _ = 4 * (sq X_m * (G_1 * G_2a)) := by
            rw [mul_comm G_2a G_1, mul_assoc 4 (sq X_m) (G_1 * G_2a)]
    rw [add_comm (G_1 * G_2a) (sq X_m), h4x, m70_sq_add_sub_four_mul (sq X_m) (G_1 * G_2a),
        add_comm (sq X_m) (G_1 * G_2a)]
  have h_ceil_le : m70_dimerSecondaryPower G_1 G_2a X_m I_s ≤ sq I_s / (4 * G_1) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_ceil_id]
    exact m70_div_nonneg
      (mul_nonneg (sq_nonneg I_s) (sq_nonneg _))
      (OrderedField.mul_pos h4G1_pos (sq_pos_of_ne_zero hDa_ne))
  exact ⟨h_v1_diff, h_v1_lt, h_p2_diff, h_p2_revival, h_p2_from_crit, ⟨h_ceil_id, h_ceil_le⟩⟩

/-- Effective net lasing gain `G_net_gain(G_loss) = G_gain - sq X_m / G_loss` seen at Active Gain
    Resonator 1 (`-G_gain`) when loaded by Lossy Resonator 2 (`G_loss`) through coupling `X_m`. -/
def m70_pengEffectiveNetGain (G_gain X_m G_loss : F) : F :=
  G_gain - sq X_m / G_loss

/-- **Theorem 70.8 (`invented_nonhermitian_gain_loss_dimer_dual_mode_and_lasing_revival`)**:
    **Non-Hermitian Gain-Loss Dimer Dual-Mode Amplification & Peng-Ozdemir Lasing Revival**:
    For an active-gain resonator (`-G_gain`, `G_gain > 0`) coupled via `X_m > 0` to a variable-loss
    resonator (`G_loss > 0`):
    1. **Sub-threshold dual-mode loss-induced amplification** (`0 < G_la < G_lb`, `G_gain * G_lb < sq X_m`,
       `I_s > 0`): In `-G_gain * v_1 + X_m * v_2 = I_s`, `-X_m * v_1 + G_loss * v_2 = 0`, increasing
       loss `G_loss` strictly amplifies **BOTH** `v_1` (`v_1(G_la) < v_1(G_lb)`) **AND** `v_2`
       (`v_2(G_la) < v_2(G_lb)`)!
    2. **Peng-Ozdemir Loss-Induced Suppression & Revival of Net Lasing Gain**:
       - For moderate loss `0 < G_loss < sq X_m / G_gain` (`G_gain * G_loss < sq X_m`),
         `m70_pengEffectiveNetGain G_gain X_m G_loss < 0` (lasing is **suppressed** by passive loading);
       - For high loss `sq X_m < G_gain * G_loss`, **adding MORE loss decouples the lossy resonator and
         REVIVES net positive lasing gain (`0 < m70_pengEffectiveNetGain G_gain X_m G_loss`)**;
       - For ALL `0 < G_la < G_lb`, effective net gain strictly increases with loss:
         `m70_pengEffectiveNetGain G_gain X_m G_lb - m70_pengEffectiveNetGain G_gain X_m G_la = (sq X_m * (G_lb - G_la)) / (G_la * G_lb) > 0`! -/
theorem invented_nonhermitian_gain_loss_dimer_dual_mode_and_lasing_revival
    {G_gain G_la G_lb X_m I_s : F}
    (hGg : (0 : F) < G_gain) (hXm : (0 : F) < X_m) (hIs : (0 : F) < I_s)
    (hGla : (0 : F) < G_la) (hGl_lt : G_la < G_lb) :
    let v_1 := fun G_l => m70_dimerPrimaryVoltage (-G_gain) G_l X_m I_s
    let v_2 := fun G_l => m70_dimerSecondaryVoltage (-G_gain) G_l X_m I_s
    (G_gain * G_lb < sq X_m →
      v_1 G_lb - v_1 G_la =
        (sq X_m * (G_lb - G_la) * I_s) /
          ((sq X_m - G_gain * G_la) * (sq X_m - G_gain * G_lb)) ∧
      v_2 G_lb - v_2 G_la =
        (X_m * G_gain * (G_lb - G_la) * I_s) /
          ((sq X_m - G_gain * G_la) * (sq X_m - G_gain * G_lb)) ∧
      v_1 G_la < v_1 G_lb ∧
      v_2 G_la < v_2 G_lb) ∧
    (G_gain * G_la < sq X_m → m70_pengEffectiveNetGain G_gain X_m G_la < 0) ∧
    (sq X_m < G_gain * G_lb → (0 : F) < m70_pengEffectiveNetGain G_gain X_m G_lb) ∧
    (m70_pengEffectiveNetGain G_gain X_m G_lb - m70_pengEffectiveNetGain G_gain X_m G_la =
      (sq X_m * (G_lb - G_la)) / (G_la * G_lb) ∧
     m70_pengEffectiveNetGain G_gain X_m G_la < m70_pengEffectiveNetGain G_gain X_m G_lb) := by
  have hGlb : (0 : F) < G_lb := OrderedField.lt_trans hGla hGl_lt
  have hsqXm : (0 : F) < sq X_m := sq_pos_of_ne_zero (ne_of_gt hXm)
  have h_denom_rw : ∀ G_l : F, (-G_gain) * G_l + sq X_m = sq X_m - G_gain * G_l := by
    intro G_l
    rw [neg_mul G_gain G_l, add_comm (-(G_gain * G_l)) (sq X_m), ← sub_eq_add_neg]
  have h_sub_thresh :
      G_gain * G_lb < sq X_m →
      m70_dimerPrimaryVoltage (-G_gain) G_lb X_m I_s -
        m70_dimerPrimaryVoltage (-G_gain) G_la X_m I_s =
        (sq X_m * (G_lb - G_la) * I_s) /
          ((sq X_m - G_gain * G_la) * (sq X_m - G_gain * G_lb)) ∧
      m70_dimerSecondaryVoltage (-G_gain) G_lb X_m I_s -
        m70_dimerSecondaryVoltage (-G_gain) G_la X_m I_s =
        (X_m * G_gain * (G_lb - G_la) * I_s) /
          ((sq X_m - G_gain * G_la) * (sq X_m - G_gain * G_lb)) ∧
      m70_dimerPrimaryVoltage (-G_gain) G_la X_m I_s <
        m70_dimerPrimaryVoltage (-G_gain) G_lb X_m I_s ∧
      m70_dimerSecondaryVoltage (-G_gain) G_la X_m I_s <
        m70_dimerSecondaryVoltage (-G_gain) G_lb X_m I_s := by
    intro h_ub
    have h_ua : G_gain * G_la < sq X_m :=
      OrderedField.lt_trans (mul_lt_mul_of_pos_left hGl_lt hGg) h_ub
    have hDa_pos : (0 : F) < sq X_m - G_gain * G_la := sub_pos_of_lt h_ua
    have hDb_pos : (0 : F) < sq X_m - G_gain * G_lb := sub_pos_of_lt h_ub
    have hDa_ne : sq X_m - G_gain * G_la ≠ 0 := ne_of_gt hDa_pos
    have hDb_ne : sq X_m - G_gain * G_lb ≠ 0 := ne_of_gt hDb_pos
    have hv1_diff :
        m70_dimerPrimaryVoltage (-G_gain) G_lb X_m I_s -
          m70_dimerPrimaryVoltage (-G_gain) G_la X_m I_s =
        (sq X_m * (G_lb - G_la) * I_s) /
          ((sq X_m - G_gain * G_la) * (sq X_m - G_gain * G_lb)) := by
      unfold m70_dimerPrimaryVoltage
      rw [h_denom_rw G_lb, h_denom_rw G_la, ← sub_mul _ _ I_s,
          m70_sub_div_sub G_lb _ G_la _ hDb_ne hDa_ne]
      have h_num :
          G_lb * (sq X_m - G_gain * G_la) - G_la * (sq X_m - G_gain * G_lb) =
          sq X_m * (G_lb - G_la) := by
        rw [mul_sub G_lb (sq X_m) (G_gain * G_la), mul_sub G_la (sq X_m) (G_gain * G_lb)]
        have hc : G_lb * (G_gain * G_la) = G_la * (G_gain * G_lb) := by
          calc G_lb * (G_gain * G_la)
            _ = (G_lb * G_la) * G_gain := by
                rw [mul_comm G_gain G_la, ← mul_assoc G_lb G_la G_gain]
            _ = G_la * (G_gain * G_lb) := by
                rw [mul_comm G_lb G_la, mul_assoc G_la G_lb G_gain, mul_comm G_lb G_gain]
        rw [hc, sub_eq_add_neg (G_lb * sq X_m - G_la * (G_gain * G_lb)) _,
            neg_sub (G_la * sq X_m) (G_la * (G_gain * G_lb)),
            sub_add_sub_comm (G_lb * sq X_m) (G_la * (G_gain * G_lb))
              (G_la * (G_gain * G_lb)) (G_la * sq X_m),
            add_comm (G_lb * sq X_m) (G_la * (G_gain * G_lb)),
            ← sub_add_sub_comm (G_la * (G_gain * G_lb)) (G_la * (G_gain * G_lb))
              (G_lb * sq X_m) (G_la * sq X_m),
            sub_self, zero_add, ← sub_mul G_lb G_la (sq X_m), mul_comm (G_lb - G_la) (sq X_m)]
      rw [h_num, mul_comm (sq X_m - G_gain * G_lb) (sq X_m - G_gain * G_la),
          mul_comm ((sq X_m * (G_lb - G_la)) / _) I_s,
          m70_mul_div_assoc I_s _ _, mul_comm I_s (sq X_m * (G_lb - G_la))]
    have hv2_diff :
        m70_dimerSecondaryVoltage (-G_gain) G_lb X_m I_s -
          m70_dimerSecondaryVoltage (-G_gain) G_la X_m I_s =
        (X_m * G_gain * (G_lb - G_la) * I_s) /
          ((sq X_m - G_gain * G_la) * (sq X_m - G_gain * G_lb)) := by
      unfold m70_dimerSecondaryVoltage
      rw [h_denom_rw G_lb, h_denom_rw G_la, ← sub_mul _ _ I_s,
          m70_sub_div_sub X_m _ X_m _ hDb_ne hDa_ne]
      have h_num :
          X_m * (sq X_m - G_gain * G_la) - X_m * (sq X_m - G_gain * G_lb) =
          X_m * G_gain * (G_lb - G_la) := by
        rw [← mul_sub X_m (sq X_m - G_gain * G_la) (sq X_m - G_gain * G_lb),
            sub_eq_add_neg (sq X_m - G_gain * G_la) (sq X_m - G_gain * G_lb),
            neg_sub (sq X_m) (G_gain * G_lb),
            sub_add_sub_comm (sq X_m) (G_gain * G_la) (G_gain * G_lb) (sq X_m),
            add_comm (G_gain * G_la) (sq X_m),
            ← sub_add_sub_comm (sq X_m) (sq X_m) (G_gain * G_lb) (G_gain * G_la),
            sub_self, zero_add, ← mul_sub G_gain G_lb G_la,
            ← mul_assoc X_m G_gain (G_lb - G_la)]
      rw [h_num, mul_comm (sq X_m - G_gain * G_lb) (sq X_m - G_gain * G_la),
          mul_comm ((X_m * G_gain * (G_lb - G_la)) / _) I_s,
          m70_mul_div_assoc I_s _ _, mul_comm I_s (X_m * G_gain * (G_lb - G_la))]
    have hv1_lt :
        m70_dimerPrimaryVoltage (-G_gain) G_la X_m I_s <
          m70_dimerPrimaryVoltage (-G_gain) G_lb X_m I_s := by
      apply lt_of_sub_pos
      rw [hv1_diff]
      exact div_pos
        (OrderedField.mul_pos (OrderedField.mul_pos hsqXm (sub_pos_of_lt hGl_lt)) hIs)
        (OrderedField.mul_pos hDa_pos hDb_pos)
    have hv2_lt :
        m70_dimerSecondaryVoltage (-G_gain) G_la X_m I_s <
          m70_dimerSecondaryVoltage (-G_gain) G_lb X_m I_s := by
      apply lt_of_sub_pos
      rw [hv2_diff]
      exact div_pos
        (OrderedField.mul_pos
          (OrderedField.mul_pos (OrderedField.mul_pos hXm hGg) (sub_pos_of_lt hGl_lt)) hIs)
        (OrderedField.mul_pos hDa_pos hDb_pos)
    exact ⟨hv1_diff, hv2_diff, hv1_lt, hv2_lt⟩
  have h_peng_form : ∀ G_l : F, G_l ≠ 0 →
      m70_pengEffectiveNetGain G_gain X_m G_l = (G_gain * G_l - sq X_m) / G_l := by
    intro G_l hne
    unfold m70_pengEffectiveNetGain
    have hg : G_gain = (G_gain * G_l) / G_l := (mul_div_cancel_right G_gain hne).symm
    conv => lhs; rw [hg]
    exact m70_sub_div_same (G_gain * G_l) (sq X_m) G_l hne
  have h_suppressed :
      G_gain * G_la < sq X_m → m70_pengEffectiveNetGain G_gain X_m G_la < 0 := by
    intro hlt
    have hpos_neg : (0 : F) < -(m70_pengEffectiveNetGain G_gain X_m G_la) := by
      rw [h_peng_form G_la (ne_of_gt hGla)]
      have hneg_div : -((G_gain * G_la - sq X_m) / G_la) = (sq X_m - G_gain * G_la) / G_la := by
        rw [div_eq_mul_inv, ← neg_mul (G_gain * G_la - sq X_m) (inv G_la),
            neg_sub, ← div_eq_mul_inv]
      rw [hneg_div]
      exact div_pos (sub_pos_of_lt hlt) hGla
    have h1 := OrderedField.add_lt_add_left hpos_neg (m70_pengEffectiveNetGain G_gain X_m G_la)
    rw [add_zero, add_neg_cancel] at h1
    exact h1
  have h_revived :
      sq X_m < G_gain * G_lb → (0 : F) < m70_pengEffectiveNetGain G_gain X_m G_lb := by
    intro hgt
    rw [h_peng_form G_lb (ne_of_gt hGlb)]
    exact div_pos (sub_pos_of_lt hgt) hGlb
  have h_peng_diff :
      m70_pengEffectiveNetGain G_gain X_m G_lb - m70_pengEffectiveNetGain G_gain X_m G_la =
      (sq X_m * (G_lb - G_la)) / (G_la * G_lb) := by
    unfold m70_pengEffectiveNetGain
    rw [sub_eq_add_neg (G_gain - sq X_m / G_lb) (G_gain - sq X_m / G_la),
        neg_sub G_gain (sq X_m / G_la),
        sub_add_sub_comm G_gain (sq X_m / G_lb) (sq X_m / G_la) G_gain,
        add_comm (sq X_m / G_lb) G_gain,
        ← sub_add_sub_comm G_gain G_gain (sq X_m / G_la) (sq X_m / G_lb),
        sub_self, zero_add,
        m70_sub_div_sub (sq X_m) G_la (sq X_m) G_lb (ne_of_gt hGla) (ne_of_gt hGlb),
        ← mul_sub (sq X_m) G_lb G_la]
  have h_peng_lt :
      m70_pengEffectiveNetGain G_gain X_m G_la < m70_pengEffectiveNetGain G_gain X_m G_lb := by
    apply lt_of_sub_pos
    rw [h_peng_diff]
    exact div_pos
      (OrderedField.mul_pos hsqXm (sub_pos_of_lt hGl_lt))
      (OrderedField.mul_pos hGla hGlb)
  exact ⟨h_sub_thresh, h_suppressed, h_revived, ⟨h_peng_diff, h_peng_lt⟩⟩

/-- **Theorem 70.9 (`invented_two_port_bus_coupled_dimer_loss_induced_transparency`)**:
    **2-Port Waveguide Loss-Induced Transparency (`LIT`)**:
    When Resonator 1 (internal conductance `G_1 ≥ 0`) shunts a 2-port transmission line of wave
    conductance `G_0 > 0` (`(2 * G_0 + G_1) * v_1 + X_m * v_2 = 2 * G_0 * w_in`,
    `-X_m * v_1 + G_2 * v_2 = 0` with `X_m ≠ 0`, `w_in ≠ 0`), the transmitted wave into matched
    Port 2 is `w_trans(G_2) = v_1(G_2)`:
    1. At zero secondary loss (`G_2 = 0`), the channel is **completely opaque** (`w_trans(0) = 0`,
       transmitted power `G_0 * sq (w_trans(0)) = 0`);
    2. For all `0 < G_2a < G_2b`, **increasing secondary loss `G_2` strictly INCREASES transmitted
       wave power** (`G_0 * sq (w_trans(G_2a)) < G_0 * sq (w_trans(G_2b))`)! -/
theorem invented_two_port_bus_coupled_dimer_loss_induced_transparency
    {G_0 G_1 G_2a G_2b X_m w_in : F}
    (hG0 : (0 : F) < G_0) (hG1 : (0 : F) ≤ G_1) (hXm : X_m ≠ 0) (hw : w_in ≠ 0)
    (hG2a : (0 : F) < G_2a) (hG2_lt : G_2a < G_2b) :
    let G_eff := 2 * G_0 + G_1
    let w_trans := fun G_2 => m70_dimerPrimaryVoltage G_eff G_2 X_m (2 * G_0 * w_in)
    w_trans 0 = 0 ∧
    G_0 * sq (w_trans 0) = 0 ∧
    G_0 * sq (w_trans G_2a) < G_0 * sq (w_trans G_2b) := by
  have h2G0 : (0 : F) < 2 * G_0 := OrderedField.mul_pos two_pos hG0
  have hGeff_pos : (0 : F) < 2 * G_0 + G_1 := add_pos_of_pos_of_nonneg h2G0 hG1
  have hw0 : m70_dimerPrimaryVoltage (2 * G_0 + G_1) 0 X_m (2 * G_0 * w_in) = 0 := by
    unfold m70_dimerPrimaryVoltage
    rw [m70_zero_div, zero_mul]
  have hp0 : G_0 * sq (m70_dimerPrimaryVoltage (2 * G_0 + G_1) 0 X_m (2 * G_0 * w_in)) = 0 := by
    rw [hw0]
    unfold sq
    rw [mul_zero, mul_zero]
  have hDa : (0 : F) < (2 * G_0 + G_1) * G_2a + sq X_m :=
    add_pos (OrderedField.mul_pos hGeff_pos hG2a) (sq_pos_of_ne_zero hXm)
  have h1_pos : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h_unit_revival := (invented_loss_induced_transmission_revival_in_coupled_dimer
    hGeff_pos hXm h1_pos hG2a hG2_lt).2.1
  unfold m70_dimerPrimaryVoltage at h_unit_revival
  rw [mul_one, mul_one] at h_unit_revival
  have h_pos_a : (0 : F) < G_2a / ((2 * G_0 + G_1) * G_2a + sq X_m) := div_pos hG2a hDa
  have h_sq_lt :
      sq (G_2a / ((2 * G_0 + G_1) * G_2a + sq X_m)) <
      sq (G_2b / ((2 * G_0 + G_1) * G_2b + sq X_m)) :=
    m70_sq_lt_sq_of_pos h_pos_a h_unit_revival
  have h_drive_pos : (0 : F) < sq (2 * G_0 * w_in) :=
    sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt h2G0) hw)
  have h_w_sq_lt :
      sq (m70_dimerPrimaryVoltage (2 * G_0 + G_1) G_2a X_m (2 * G_0 * w_in)) <
      sq (m70_dimerPrimaryVoltage (2 * G_0 + G_1) G_2b X_m (2 * G_0 * w_in)) := by
    unfold m70_dimerPrimaryVoltage
    rw [m70_sq_mul _ (2 * G_0 * w_in), m70_sq_mul _ (2 * G_0 * w_in)]
    exact mul_lt_mul_of_pos_right h_sq_lt h_drive_pos
  exact ⟨hw0, hp0, mul_lt_mul_of_pos_left h_w_sq_lt hG0⟩


/-! ### Part IV: Order-`N` Exceptional-Point (`EP_2` & `EP_3`) Secular Splitting & Sensor Amplification -/

/-- **Theorem 70.10 (`invented_ep2_and_ep3_jordan_secular_splitting_laws`)**:
    **First-Principles `EP_2` and `EP_3` Jordan-Block Coupled-Mode Secular Splitting Laws**:
    1. **2nd-Order Exceptional Point (`EP_2`)**: For coupled modes `(x_1, x_2)` with non-trivial
       reference component `x_1 ≠ 0` and forward chiral coupling `kappa ≠ 0` perturbed by reverse
       measurand coupling `eps`, the `2 × 2` secular system
       `(dw * x_1 - kappa * x_2 = 0) ∧ (-eps * x_1 + dw * x_2 = 0)`
       holds **iff** `sq dw = kappa * eps ∧ x_2 = (dw / kappa) * x_1` (collapsing at `eps = 0` to
       `dw = 0 ∧ x_2 = 0`, i.e., a coalesced single Jordan eigenvector `(x_1, 0)`!).
    2. **3rd-Order Exceptional Point (`EP_3`)**: For 3-mode chain `(x_1, x_2, x_3)` with `x_1 ≠ 0`
       and `kappa ≠ 0` perturbed by `eps`, the `3 × 3` secular system
       `(dw * x_1 - kappa * x_2 = 0) ∧ (dw * x_2 - kappa * x_3 = 0) ∧ (-eps * x_1 + dw * x_3 = 0)`
       holds **iff** `m70_cube dw = sq kappa * eps ∧ x_2 = (dw / kappa) * x_1 ∧ x_3 = (sq dw / sq kappa) * x_1`
       (collapsing at `eps = 0` to `dw = 0 ∧ x_2 = 0 ∧ x_3 = 0`, 3-fold Jordan coalescence!). -/
theorem invented_ep2_and_ep3_jordan_secular_splitting_laws
    {kappa eps dw x_1 x_2 x_3 : F} (hkappa : kappa ≠ 0) (hx1 : x_1 ≠ 0) :
    (((dw * x_1 - kappa * x_2 = 0) ∧ ((-eps) * x_1 + dw * x_2 = 0)) ↔
      (sq dw = kappa * eps ∧ x_2 = (dw / kappa) * x_1)) ∧
    (((dw * x_1 - kappa * x_2 = 0) ∧ (dw * x_2 - kappa * x_3 = 0) ∧
      ((-eps) * x_1 + dw * x_3 = 0)) ↔
      (m70_cube dw = sq kappa * eps ∧
       x_2 = (dw / kappa) * x_1 ∧
       x_3 = (sq dw / sq kappa) * x_1)) := by
  have h_x2_iff : ∀ u v : F, dw * u - kappa * v = 0 ↔ v = (dw / kappa) * u := by
    intro u v
    constructor
    · intro h0
      have h : dw * u = kappa * v := sub_eq_zero_iff.mp h0
      apply Eq.symm
      rw [mul_comm (dw / kappa) u, m70_mul_div_assoc u dw kappa, mul_comm u dw]
      exact ((eq_div_iff_mul_eq hkappa).mpr h.symm).symm
    · intro h
      apply sub_eq_zero_iff.mpr
      rw [h, ← mul_assoc kappa (dw / kappa) u, mul_div_cancel_left dw hkappa]
  have h_ep2 :
      ((dw * x_1 - kappa * x_2 = 0) ∧ ((-eps) * x_1 + dw * x_2 = 0)) ↔
      (sq dw = kappa * eps ∧ x_2 = (dw / kappa) * x_1) := by
    constructor
    · intro h
      have hx2 : x_2 = (dw / kappa) * x_1 := (h_x2_iff x_1 x_2).mp h.1
      have h2 := h.2
      rw [hx2, ← mul_assoc dw (dw / kappa) x_1, m70_mul_div_assoc dw dw kappa] at h2
      have h3 : (sq dw / kappa - eps) * x_1 = 0 := by
        unfold sq
        rw [sub_mul, sub_eq_add_neg, add_comm _ (-(eps * x_1)), ← neg_mul eps x_1]
        exact h2
      have h4 : sq dw / kappa - eps = 0 := by
        apply eq_of_mul_right_cancel hx1
        rw [h3, zero_mul]
      have h5 : sq dw = kappa * eps :=
        ((eq_div_iff_mul_eq hkappa).mp (sub_eq_zero_iff.mp h4).symm).symm
      exact ⟨h5, hx2⟩
    · intro h
      have heq1 : dw * x_1 - kappa * x_2 = 0 := (h_x2_iff x_1 x_2).mpr h.2
      have heq2 : (-eps) * x_1 + dw * x_2 = 0 := by
        rw [h.2, ← mul_assoc dw (dw / kappa) x_1, m70_mul_div_assoc dw dw kappa]
        have h_div : (dw * dw) / kappa = eps := by
          show sq dw / kappa = eps
          rw [h.1, mul_comm kappa eps, mul_div_cancel_right eps hkappa]
        rw [h_div, neg_mul eps x_1, neg_add_cancel]
      exact ⟨heq1, heq2⟩
  have hsqk_ne : sq kappa ≠ 0 := mul_ne_zero hkappa hkappa
  have h_ep3 :
      ((dw * x_1 - kappa * x_2 = 0) ∧ (dw * x_2 - kappa * x_3 = 0) ∧
       ((-eps) * x_1 + dw * x_3 = 0)) ↔
      (m70_cube dw = sq kappa * eps ∧
       x_2 = (dw / kappa) * x_1 ∧
       x_3 = (sq dw / sq kappa) * x_1) := by
    constructor
    · intro h
      have hx2 : x_2 = (dw / kappa) * x_1 := (h_x2_iff x_1 x_2).mp h.1
      have hx3_raw : x_3 = (dw / kappa) * x_2 := (h_x2_iff x_2 x_3).mp h.2.1
      have hx3 : x_3 = (sq dw / sq kappa) * x_1 := by
        rw [hx3_raw, hx2, ← mul_assoc (dw / kappa) (dw / kappa) x_1,
            ← m70_sq_div dw kappa hkappa]
        rfl
      have h3 := h.2.2
      rw [hx3, ← mul_assoc dw (sq dw / sq kappa) x_1,
          m70_mul_div_assoc dw (sq dw) (sq kappa)] at h3
      have h4 : (m70_cube dw / sq kappa - eps) * x_1 = 0 := by
        unfold m70_cube
        rw [sub_mul, sub_eq_add_neg, add_comm _ (-(eps * x_1)), ← neg_mul eps x_1]
        exact h3
      have h5 : m70_cube dw / sq kappa - eps = 0 := by
        apply eq_of_mul_right_cancel hx1
        rw [h4, zero_mul]
      have h6 : m70_cube dw = sq kappa * eps :=
        ((eq_div_iff_mul_eq hsqk_ne).mp (sub_eq_zero_iff.mp h5).symm).symm
      exact ⟨h6, hx2, hx3⟩
    · intro h
      have heq1 : dw * x_1 - kappa * x_2 = 0 := (h_x2_iff x_1 x_2).mpr h.2.1
      have heq2 : dw * x_2 - kappa * x_3 = 0 := by
        apply (h_x2_iff x_2 x_3).mpr
        rw [h.2.2, h.2.1, ← mul_assoc (dw / kappa) (dw / kappa) x_1,
            ← m70_sq_div dw kappa hkappa]
        rfl
      have heq3 : (-eps) * x_1 + dw * x_3 = 0 := by
        rw [h.2.2, ← mul_assoc dw (sq dw / sq kappa) x_1,
            m70_mul_div_assoc dw (sq dw) (sq kappa)]
        have h_div : (dw * sq dw) / sq kappa = eps := by
          show m70_cube dw / sq kappa = eps
          rw [h.1, mul_comm (sq kappa) eps, mul_div_cancel_right eps hsqk_ne]
        rw [h_div, neg_mul eps x_1, neg_add_cancel]
      exact ⟨heq1, heq2, heq3⟩
  exact ⟨h_ep2, h_ep3⟩

/-- **Theorem 70.11 (`invented_exceptional_point_ep2_and_ep3_sensor_amplification`)**:
    **Shattering Linear Sensor Scaling (`Δω ∝ ε`): `EP_3 > EP_2 > Hermitian` Unbounded Sensitivity Hierarchy**:
    For any small measurand perturbation `0 < eps < kappa` with Hermitian linear shift `dw_Herm = eps`,
    2nd-order `EP_2` shift `dw_EP2 > 0` (`sq dw_EP2 = kappa * eps`), and 3rd-order `EP_3` shift
    `dw_EP3 > 0` (`m70_cube dw_EP3 = sq kappa * eps`):
    1. **`EP_2` strictly dominates Hermitian sensing**:
       `sq dw_EP2 / sq dw_Herm = kappa / eps`, `1 < kappa / eps`, and `dw_Herm < dw_EP2`;
    2. **`EP_3` strictly dominates Hermitian sensing**:
       `m70_cube dw_EP3 / m70_cube dw_Herm = sq (kappa / eps)`, `1 < sq (kappa / eps)`, and `dw_Herm < dw_EP3`;
    3. **`EP_3` strictly dominates `EP_2` sensing**:
       `m70_pow6 dw_EP3 / m70_pow6 dw_EP2 = kappa / eps`, `1 < m70_pow6 dw_EP3 / m70_pow6 dw_EP2`,
       and `dw_EP2 < dw_EP3` (`dw_Herm < dw_EP2 < dw_EP3`);
    4. **Unbounded Arbitrary-Gain Law**: For ANY target enhancement factor `M > 0`, whenever
       `M * eps < kappa`, `M < sq dw_EP2 / sq dw_Herm ∧ sq M < m70_cube dw_EP3 / m70_cube dw_Herm ∧ M < m70_pow6 dw_EP3 / m70_pow6 dw_EP2`! -/
theorem invented_exceptional_point_ep2_and_ep3_sensor_amplification
    {kappa eps dw_EP2 dw_EP3 : F}
    (heps_pos : (0 : F) < eps) (heps_lt_kappa : eps < kappa)
    (hEP2_pos : (0 : F) < dw_EP2) (hEP2_law : sq dw_EP2 = kappa * eps)
    (hEP3_pos : (0 : F) < dw_EP3) (hEP3_law : m70_cube dw_EP3 = sq kappa * eps) :
    let dw_Herm := eps
    sq dw_EP2 / sq dw_Herm = kappa / eps ∧
    (1 : F) < kappa / eps ∧
    dw_Herm < dw_EP2 ∧
    m70_cube dw_EP3 / m70_cube dw_Herm = sq (kappa / eps) ∧
    (1 : F) < sq (kappa / eps) ∧
    dw_Herm < dw_EP3 ∧
    m70_pow6 dw_EP3 / m70_pow6 dw_EP2 = kappa / eps ∧
    (1 : F) < m70_pow6 dw_EP3 / m70_pow6 dw_EP2 ∧
    dw_EP2 < dw_EP3 ∧
    (∀ M : F, (0 : F) < M → M * eps < kappa →
      M < sq dw_EP2 / sq dw_Herm ∧
      sq M < m70_cube dw_EP3 / m70_cube dw_Herm ∧
      M < m70_pow6 dw_EP3 / m70_pow6 dw_EP2) := by
  have hkappa_pos : (0 : F) < kappa := OrderedField.lt_trans heps_pos heps_lt_kappa
  have heps_ne : eps ≠ 0 := ne_of_gt heps_pos
  have h_ep2_ratio : sq dw_EP2 / sq eps = kappa / eps := by
    rw [hEP2_law]
    unfold sq
    exact m70_mul_div_mul_right kappa eps eps heps_ne heps_ne
  have h_gt1 : (1 : F) < kappa / eps := by
    have h1 : eps * inv eps < kappa * inv eps :=
      mul_lt_mul_of_pos_right heps_lt_kappa (inv_pos heps_pos)
    rw [mul_inv_cancel heps_ne, ← div_eq_mul_inv] at h1
    exact h1
  have h_herm_lt_ep2 : eps < dw_EP2 := by
    apply m70_lt_of_sq_lt_sq (le_of_lt hEP2_pos)
    rw [hEP2_law]
    unfold sq
    exact mul_lt_mul_of_pos_right heps_lt_kappa heps_pos
  have h_ep3_ratio : m70_cube dw_EP3 / m70_cube eps = sq (kappa / eps) := by
    rw [hEP3_law, m70_sq_div kappa eps heps_ne]
    unfold m70_cube
    rw [mul_comm (sq kappa) eps]
    exact m70_mul_div_mul_left eps (sq kappa) (sq eps) heps_ne (mul_ne_zero heps_ne heps_ne)
  have h_sq_gt1 : (1 : F) < sq (kappa / eps) := by
    have hsq1 : sq (1 : F) = 1 := mul_one (1 : F)
    rw [← hsq1]
    exact m70_sq_lt_sq_of_pos OrderedField.zero_lt_one h_gt1
  have h_herm_lt_ep3 : eps < dw_EP3 := by
    apply m70_lt_of_cube_lt_cube (le_of_lt hEP3_pos)
    rw [hEP3_law]
    unfold m70_cube
    rw [mul_comm (sq kappa) eps]
    exact mul_lt_mul_of_pos_left (m70_sq_lt_sq_of_pos heps_pos heps_lt_kappa) heps_pos
  have h_pow6_ep3 : m70_pow6 dw_EP3 = (m70_cube kappa * sq eps) * kappa := by
    unfold m70_pow6
    rw [hEP3_law, m70_sq_mul (sq kappa) eps]
    have h4 : sq (sq kappa) = m70_cube kappa * kappa := by
      unfold m70_cube sq
      rw [← mul_assoc (kappa * kappa) kappa kappa, mul_assoc kappa kappa kappa]
    rw [h4, mul_assoc (m70_cube kappa) kappa (sq eps), mul_comm kappa (sq eps),
        ← mul_assoc (m70_cube kappa) (sq eps) kappa]
  have h_pow6_ep2 : m70_pow6 dw_EP2 = (m70_cube kappa * sq eps) * eps := by
    rw [m70_pow6_eq_cube_sq dw_EP2, hEP2_law]
    unfold m70_cube
    rw [m70_sq_mul kappa eps,
        mul_mul_mul_comm kappa eps (sq kappa) (sq eps),
        mul_comm eps (sq eps),
        ← mul_assoc (kappa * sq kappa) (sq eps) eps]
  have h_common_pos : (0 : F) < m70_cube kappa * sq eps :=
    OrderedField.mul_pos (m70_cube_pos hkappa_pos) (sq_pos_of_ne_zero heps_ne)
  have h_common_ne : m70_cube kappa * sq eps ≠ 0 := ne_of_gt h_common_pos
  have h_ep3_vs_ep2_ratio : m70_pow6 dw_EP3 / m70_pow6 dw_EP2 = kappa / eps := by
    rw [h_pow6_ep3, h_pow6_ep2]
    exact m70_mul_div_mul_left (m70_cube kappa * sq eps) kappa eps h_common_ne heps_ne
  have h_ep3_vs_ep2_gt1 : (1 : F) < m70_pow6 dw_EP3 / m70_pow6 dw_EP2 := by
    rw [h_ep3_vs_ep2_ratio]
    exact h_gt1
  have h_ep2_lt_ep3 : dw_EP2 < dw_EP3 := by
    have h_p6_lt : m70_pow6 dw_EP2 < m70_pow6 dw_EP3 := by
      rw [h_pow6_ep2, h_pow6_ep3]
      exact mul_lt_mul_of_pos_left heps_lt_kappa h_common_pos
    unfold m70_pow6 at h_p6_lt
    have h_c_lt : m70_cube dw_EP2 < m70_cube dw_EP3 :=
      m70_lt_of_sq_lt_sq (le_of_lt (m70_cube_pos hEP3_pos)) h_p6_lt
    exact m70_lt_of_cube_lt_cube (le_of_lt hEP3_pos) h_c_lt
  have h_unbounded :
      ∀ M : F, (0 : F) < M → M * eps < kappa →
        M < sq dw_EP2 / sq eps ∧
        sq M < m70_cube dw_EP3 / m70_cube eps ∧
        M < m70_pow6 dw_EP3 / m70_pow6 dw_EP2 := by
    intro M hM_pos hM_lt
    have hM_div : M < kappa / eps := by
      have h1 : (M * eps) * inv eps < kappa * inv eps :=
        mul_lt_mul_of_pos_right hM_lt (inv_pos heps_pos)
      rw [mul_assoc M eps (inv eps), mul_inv_cancel heps_ne, mul_one, ← div_eq_mul_inv] at h1
      exact h1
    have h1 : M < sq dw_EP2 / sq eps := by
      rw [h_ep2_ratio]
      exact hM_div
    have h2 : sq M < m70_cube dw_EP3 / m70_cube eps := by
      rw [h_ep3_ratio]
      exact m70_sq_lt_sq_of_pos hM_pos hM_div
    have h3 : M < m70_pow6 dw_EP3 / m70_pow6 dw_EP2 := by
      rw [h_ep3_vs_ep2_ratio]
      exact hM_div
    exact ⟨h1, h2, h3⟩
  exact ⟨h_ep2_ratio, h_gt1, h_herm_lt_ep2, h_ep3_ratio, h_sq_gt1, h_herm_lt_ep3,
         h_ep3_vs_ep2_ratio, h_ep3_vs_ep2_gt1, h_ep2_lt_ep3, h_unbounded⟩


/-! ### Part V: Electro-Thermal Calorimetric First/Second Law & Multi-Step Conservation for CPA Bolometers -/

/-- **Theorem 70.12 (`invented_cpa_bolometer_calorimetric_first_and_second_law`)**:
    **Coherent-Perfect-Absorber (`CPA`) Phase-Modulated Calorimetric Bolometer First & Second Law**:
    When a CPA resistive sheet `G_s = 2 * G_0` (`G_0 > 0`, `w_0 ≠ 0`) under unit-circle phase
    control `sq c + sq s = 1` deposits step wave Joule heat
    `Q_diss = dt * (G_s * (sq v_re + sq v_im))` (`dt > 0`) into a calorimeter evolving as
    `C_th * (T_1 - T_0) = Q_diss - dt * (G_th * (T_ln - T_amb))` (`0 < T_amb ≤ T_ln`, `G_th > 0`):
    1. Exact step First-Law calorimetric balance:
       `(uThermal C_th T_1 T_amb - uThermal C_th T_0 T_amb) + qSinkStep dt G_th T_ln T_amb = dt * ((2 * G_0 * sq w_0) * ((1 + c) / 2))`;
    2. Exact Second-Law Clausius universe entropy non-negativity:
       `0 ≤ dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_amb`;
    3. Exact `K`-step trajectory energy conservation across variable steps:
       `(U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K`. -/
theorem invented_cpa_bolometer_calorimetric_first_and_second_law
    {G_0 w_0 c s dt C_th T_0 T_1 T_ln G_th T_amb : F}
    (hG0 : (0 : F) < G_0) (hw0 : w_0 ≠ 0) (h_circle : sq c + sq s = 1)
    (hdt : (0 : F) < dt) (hGth : (0 : F) < G_th)
    (hTamb : (0 : F) < T_amb) (hTln_ge : T_amb ≤ T_ln)
    (h_evol :
      C_th * (T_1 - T_0) =
        dt * ((2 * G_0) *
          (sq (m70_cpaJunctionVoltage G_0 (2 * G_0) w_0 (w_0 * c)) +
           sq (m70_cpaJunctionVoltage G_0 (2 * G_0) 0 (w_0 * s)))) -
        dt * (G_th * (T_ln - T_amb))) :
    ((uThermal C_th T_1 T_amb - uThermal C_th T_0 T_amb) + qSinkStep dt G_th T_ln T_amb =
      dt * ((2 * G_0 * sq w_0) * ((1 + c) / 2))) ∧
    ((0 : F) ≤ dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_amb) ∧
    (∀ (K : Nat) (U dJ dW : Nat → F),
      (∀ k : Nat, (U (k + 1) - U k) + dJ k = dW k) →
      (U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K) := by
  have h_mod := invented_coherent_absorber_continuous_phase_modulation_law hG0 hw0 h_circle
  have h_first :
      (uThermal C_th T_1 T_amb - uThermal C_th T_0 T_amb) + qSinkStep dt G_th T_ln T_amb =
      dt * ((2 * G_0 * sq w_0) * ((1 + c) / 2)) := by
    rw [electrothermal_step_energy_balance h_evol, h_mod.2.1]
  have hTln_pos : (0 : F) < T_ln := by
    cases (le_iff_lt_or_eq T_amb T_ln).mp hTln_ge with
    | inl hlt => exact OrderedField.lt_trans hTamb hlt
    | inr heq => rw [← heq]; exact hTamb
  have hTln_ne : T_ln ≠ 0 := ne_of_gt hTln_pos
  have hTamb_ne : T_amb ≠ 0 := ne_of_gt hTamb
  have h_qdiss_nn :
      (0 : F) ≤ dt * ((2 * G_0 * sq w_0) * ((1 + c) / 2)) := by
    have h2G0w : (0 : F) < 2 * G_0 * sq w_0 :=
      OrderedField.mul_pos (OrderedField.mul_pos two_pos hG0) (sq_pos_of_ne_zero hw0)
    exact mul_nonneg (le_of_lt hdt) (mul_nonneg (le_of_lt h2G0w) h_mod.2.2.2.1)
  have h_second : (0 : F) ≤ dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_amb := by
    unfold dSUniverseStep dSDeviceStep
    rw [h_evol, h_mod.2.1]
    let Q_d := dt * ((2 * G_0 * sq w_0) * ((1 + c) / 2))
    have h_clausius :
        (Q_d - dt * (G_th * (T_ln - T_amb))) / T_ln +
          (dt * (G_th * (T_ln - T_amb))) / T_amb =
        Q_d / T_ln + ((dt * G_th) * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
      have h_prod_ne : T_ln * T_amb ≠ 0 := mul_ne_zero hTln_ne hTamb_ne
      apply eq_of_mul_right_cancel h_prod_ne
      rw [add_mul, add_mul, div_mul_cancel _ h_prod_ne]
      have ht1 :
          ((Q_d - dt * (G_th * (T_ln - T_amb))) / T_ln) * (T_ln * T_amb) =
          (Q_d - dt * (G_th * (T_ln - T_amb))) * T_amb := by
        rw [← mul_assoc _ T_ln T_amb, div_mul_cancel _ hTln_ne]
      have ht2 :
          ((dt * (G_th * (T_ln - T_amb))) / T_amb) * (T_ln * T_amb) =
          (dt * (G_th * (T_ln - T_amb))) * T_ln := by
        rw [mul_comm T_ln T_amb, ← mul_assoc _ T_amb T_ln, div_mul_cancel _ hTamb_ne]
      have ht3 : (Q_d / T_ln) * (T_ln * T_amb) = Q_d * T_amb := by
        rw [← mul_assoc _ T_ln T_amb, div_mul_cancel _ hTln_ne]
      rw [ht1, ht2, ht3, sub_mul, sub_eq_add_neg,
          add_assoc (Q_d * T_amb) _ _,
          add_comm (- _) ((dt * (G_th * (T_ln - T_amb))) * T_ln),
          ← sub_eq_add_neg, ← mul_sub (dt * (G_th * (T_ln - T_amb))) T_ln T_amb]
      unfold sq
      rw [← mul_assoc dt G_th (T_ln - T_amb),
          mul_assoc (dt * G_th) (T_ln - T_amb) (T_ln - T_amb)]
    rw [h_clausius]
    exact add_nonneg
      (m70_div_nonneg h_qdiss_nn hTln_pos)
      (m70_div_nonneg
        (mul_nonneg (le_of_lt (OrderedField.mul_pos hdt hGth)) (sq_nonneg _))
        (OrderedField.mul_pos hTln_pos hTamb))
  exact ⟨h_first, h_second, fun K U dJ dW h_step =>
    simulator_trajectory_conservation K U dJ dW h_step⟩


omit [OrderedField F] in
private theorem m70_nof_sub_self {K : Type u} [NonOrderedField K] (a : K) :
    a - a = NonOrderedField.zero := by
  rw [NonOrderedField.sub_def]
  exact NonOrderedField.add_neg_cancel a

omit [OrderedField F] in
private theorem m70_nof_zero_mul {K : Type u} [NonOrderedField K] (a : K) :
    NonOrderedField.zero * a = NonOrderedField.zero := by
  have h : NonOrderedField.zero * a + NonOrderedField.zero * a =
      NonOrderedField.zero * a + NonOrderedField.zero := by
    rw [← NonOrderedField.right_distrib, NonOrderedField.zero_add, NonOrderedField.add_zero]
  have h2 := congrArg (fun x => (-(NonOrderedField.zero * a)) + x) h
  dsimp only at h2
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      NonOrderedField.neg_add_cancel, NonOrderedField.zero_add, NonOrderedField.zero_add] at h2
  exact h2

omit [OrderedField F] in
/-- CPA zero-reflection condition lifted to arbitrary `NonOrderedField K` with a `GF5` witness. -/
theorem m70_cpa_zero_reflection_nof_and_gf5
    {K : Type u} [NonOrderedField K] (Z0 : K) (hZ : Z0 ≠ NonOrderedField.zero) :
    (Z0 - Z0) * NonOrderedField.inv (Z0 + Z0) = NonOrderedField.zero ∧
    (GF5.mul (GF5.sub GF5.z2 GF5.z2) (GF5.inv (GF5.add GF5.z2 GF5.z2)) = GF5.z0) ∧
    (Z0 * NonOrderedField.inv Z0 = NonOrderedField.one) := by
  refine ⟨?_, rfl, NonOrderedField.mul_inv_cancel hZ⟩
  rw [m70_nof_sub_self, m70_nof_zero_mul]

#print axioms m70_cpa_zero_reflection_nof_and_gf5

end LossInducedGainAntiLaserCoherentPerfectAbsorberAndEPAmplifierModule
