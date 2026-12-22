/-! ## Module 43: Emergent Oliver Heaviside (1887) Distortionless Transmission Line Theorem (`R / L = G / C`), Zero-Backscatter Wave Decoupling, Uniform Cayley Attenuation, & Pupin Inductive-Loading Improvement -/

section HeavisideDistortionlessWaveguideModule

variable {F : Type u} [OrderedField F]

/-- Forward (`+x`) Riemann electromagnetic travelling-wave state for surge impedance `Z0`:
    `w_plus = v + Z0 * i`. -/
def heavisideWavePlus (Z0 v i : F) : F :=
  v + Z0 * i

/-- Backward (`-x`) Riemann electromagnetic travelling-wave state for surge impedance `Z0`:
    `w_minus = v - Z0 * i`. -/
def heavisideWaveMinus (Z0 v i : F) : F :=
  v - Z0 * i

/-- Frequency-independent Implicit-Midpoint Cayley uniform wave attenuation factor
    over step `dt` at Heaviside damping rate `gamma = dG / dC = dR / dL`:
    `λ = (2 - dt * gamma) / (2 + dt * gamma)`. -/
def heavisideCayleyFactor (dt gamma : F) : F :=
  (2 - dt * gamma) / (2 + dt * gamma)

/-- High-frequency spatial wave attenuation functional for per-cell series resistance `dR`,
    shunt dielectric leakage conductance `dG`, and surge impedance `Z0`:
    `alpha_spatial(Z0) = dR / (2 * Z0) + (dG * Z0) / 2`. -/
def spatialWaveAtten (dR dG Z0 : F) : F :=
  dR / (2 * Z0) + (dG * Z0) / 2

/-- Pupin (1899) lossless series loading-coil inductance required to bring a
    resistance-dominated cable (`dL * dG < dR * dC`) to Oliver Heaviside's
    1887 distortionless balance (`dR * dC = (dL + L_pupin) * dG`):
    `L_pupin = (dR * dC - dL * dG) / dG`. -/
def pupinLoadingInductance (dR dG dL dC : F) : F :=
  (dR * dC - dL * dG) / dG

private theorem m43_two_mul (a : F) : (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m43_two_mul_two : (2 : F) * 2 = 4 := by
  show (2 : F) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, mul_one]
  rfl

private theorem m43_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m43_add_div (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← add_mul, ← div_eq_mul_inv]

private theorem m43_sub_div (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← sub_mul, ← div_eq_mul_inv]

private theorem m43_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]

private theorem m43_div_mul_assoc (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv a b, mul_assoc a (inv b) c, mul_comm (inv b) c,
      ← mul_assoc a c (inv b), ← div_eq_mul_inv]

private theorem m43_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m43_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m43_four_sub (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d) := by
  have h_neg_sub : b - d = -((-b) + d) := by
    rw [neg_add, neg_neg, ← sub_eq_add_neg]
  calc (a - b) - (c - d)
    _ = (a + (-b)) + ((-c) + d) := by
        rw [sub_eq_add_neg a b, sub_eq_add_neg c d, sub_eq_add_neg _ (c + (-d)),
            neg_add, neg_neg]
    _ = (a + (-c)) + ((-b) + d) := add_add_add_comm a (-b) (-c) d
    _ = (a - c) - (b - d) := by
        rw [h_neg_sub, sub_eq_add_neg (a - c) _, neg_neg, ← sub_eq_add_neg a c]

private theorem m43_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel hab
    _ = 1 * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

private theorem m43_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d,
      mul_mul_mul_comm a (inv b) c (inv d), ← m43_inv_mul hb hd, ← div_eq_mul_inv]

private theorem m43_sq_div (a b : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b :=
  m43_div_mul_div a b a b hb hb

private theorem m43_sq_mul (a b : F) : sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

private theorem m43_diff_sq (a b : F) : sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  apply Eq.symm
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m43_sum_add_diff (a b : F) : (a + b) + (a - b) = 2 * a := by
  calc (a + b) + (a - b)
    _ = (a + b) + (a + (-b)) := by rw [sub_eq_add_neg]
    _ = (a + a) + (b + (-b)) := add_add_add_comm a b a (-b)
    _ = (a + a) + 0 := by rw [add_neg_cancel]
    _ = a + a := add_zero (a + a)
    _ = 2 * a := (m43_two_mul a).symm

private theorem m43_sum_sub_diff (a b : F) : (a + b) - (a - b) = 2 * b := by
  calc (a + b) - (a - b)
    _ = (a + b) + (-(a + (-b))) := by rw [sub_eq_add_neg, sub_eq_add_neg]
    _ = (a + b) + ((-a) + b) := by rw [neg_add, neg_neg]
    _ = (a + (-a)) + (b + b) := add_add_add_comm a b (-a) b
    _ = 0 + (b + b) := by rw [add_neg_cancel]
    _ = b + b := zero_add (b + b)
    _ = 2 * b := (m43_two_mul b).symm

private theorem m43_polarization_identity (a b : F) :
    sq (a + b) - sq (a - b) = 4 * (a * b) := by
  calc sq (a + b) - sq (a - b)
    _ = ((a + b) - (a - b)) * ((a + b) + (a - b)) := m43_diff_sq (a + b) (a - b)
    _ = (2 * b) * (2 * a) := by rw [m43_sum_sub_diff, m43_sum_add_diff]
    _ = (2 * 2) * (b * a) := mul_mul_mul_comm 2 b 2 a
    _ = 4 * (a * b) := by rw [m43_two_mul_two, mul_comm b a]

private theorem m43_parallelogram_sq (a b : F) :
    sq (a + b) + sq (a - b) = 2 * (sq a + sq b) := by
  unfold sq
  calc (a + b) * (a + b) + (a - b) * (a - b)
    _ = ((a + b) * a + (a + b) * b) + ((a - b) * a + (-((a - b) * b))) := by
        rw [mul_add (a + b) a b, mul_sub (a - b) a b, sub_eq_add_neg ((a - b) * a) _]
    _ = ((a + b) * a + (a - b) * a) + ((a + b) * b - (a - b) * b) := by
        rw [add_add_add_comm, ← sub_eq_add_neg ((a + b) * b) _]
    _ = ((a + b) + (a - b)) * a + ((a + b) - (a - b)) * b := by
        rw [← add_mul, ← sub_mul]
    _ = (2 * a) * a + (2 * b) * b := by rw [m43_sum_add_diff, m43_sum_sub_diff]
    _ = 2 * (a * a) + 2 * (b * b) := by rw [mul_assoc 2 a a, mul_assoc 2 b b]
    _ = 2 * (a * a + b * b) := (mul_add 2 (a * a) (b * b)).symm

theorem m43_div_eq_div_iff {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = b * c := by
  constructor
  · intro h
    calc a * d
      _ = ((a / b) * b) * d := by rw [div_mul_cancel a hb]
      _ = (a / b) * (b * d) := mul_assoc (a / b) b d
      _ = (c / d) * (b * d) := by rw [h]
      _ = (c / d) * (d * b) := by rw [mul_comm b d]
      _ = ((c / d) * d) * b := (mul_assoc (c / d) d b).symm
      _ = c * b := by rw [div_mul_cancel c hd]
      _ = b * c := mul_comm c b
  · intro h
    have hbd : b * d ≠ 0 := mul_ne_zero hb hd
    apply eq_of_mul_right_cancel hbd
    calc (a / b) * (b * d)
      _ = ((a / b) * b) * d := (mul_assoc (a / b) b d).symm
      _ = a * d := by rw [div_mul_cancel a hb]
      _ = b * c := h
      _ = c * b := mul_comm b c
      _ = ((c / d) * d) * b := by rw [div_mul_cancel c hd]
      _ = (c / d) * (d * b) := mul_assoc (c / d) d b
      _ = (c / d) * (b * d) := by rw [mul_comm d b]

private theorem m43_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hne : x ≠ 0 := fun hx => OrderedField.lt_irrefl 0 (hx ▸ hlt)
      have hpos : (0 : F) < sq x := sq_pos_of_ne_zero hne
      rw [h] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hpos : (0 : F) < sq x := sq_pos_of_ne_zero (ne_of_gt hgt)
        rw [h] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
  · intro h
    unfold sq
    rw [h, mul_zero]

private theorem m43_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m43_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq =>
    rw [heq]
    exact hbc

private theorem m43_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq =>
    rw [← heq]
    exact hab

theorem m43_pos_le_of_sq_le {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a ≤ sq b) : a ≤ b := by
  apply hyst_sub_nonneg_iff.mp
  have hsum_pos : (0 : F) < b + a := add_pos hb ha
  have hsum_ne : b + a ≠ 0 := ne_of_gt hsum_pos
  have hid : b - a = (sq b - sq a) / (b + a) := by
    rw [m43_diff_sq b a, mul_div_cancel_right (b - a) hsum_ne]
  rw [hid]
  exact m43_div_nonneg (hyst_sub_nonneg_iff.mpr hsq) hsum_pos

private theorem m43_pos_lt_of_sq_lt {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a < sq b) : a < b := by
  apply lt_of_sub_pos
  have hsum_pos : (0 : F) < b + a := add_pos hb ha
  have hsum_ne : b + a ≠ 0 := ne_of_gt hsum_pos
  have hid : b - a = (sq b - sq a) / (b + a) := by
    rw [m43_diff_sq b a, mul_div_cancel_right (b - a) hsum_ne]
  rw [hid]
  exact div_pos (sub_pos_of_lt hsq) hsum_pos

theorem m43_pos_eq_of_sq_eq {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a = sq b) : a = b := by
  have h1 : a ≤ b := m43_pos_le_of_sq_le ha hb (by rw [hsq]; exact le_refl (sq b))
  have h2 : b ≤ a := m43_pos_le_of_sq_le hb ha (by rw [hsq]; exact le_refl (sq b))
  exact hyst_le_antisymm h1 h2

theorem m43_bilinear_plus_minus (A B X Y : F) :
    (A + B) * (X + Y) + (A - B) * (X - Y) = 2 * (A * X + B * Y) ∧
    (A - B) * (X + Y) + (A + B) * (X - Y) = 2 * (A * X - B * Y) := by
  let P := X + Y
  let M := X - Y
  have hPM_add : P + M = 2 * X := m43_sum_add_diff X Y
  have hPM_sub : P - M = 2 * Y := m43_sum_sub_diff X Y
  constructor
  · calc (A + B) * P + (A - B) * M
      _ = (A * P + B * P) + (A * M + (-B) * M) := by
          rw [add_mul, sub_eq_add_neg A B, add_mul]
      _ = (A * P + A * M) + (B * P + (-B) * M) := add_add_add_comm _ _ _ _
      _ = A * (P + M) + (B * P - B * M) := by
          rw [← mul_add A P M, neg_mul B M, ← sub_eq_add_neg (B * P) (B * M)]
      _ = A * (2 * X) + B * (2 * Y) := by rw [← mul_sub B P M, hPM_add, hPM_sub]
      _ = 2 * (A * X) + 2 * (B * Y) := by
          rw [← mul_assoc A 2 X, mul_comm A 2, mul_assoc 2 A X,
              ← mul_assoc B 2 Y, mul_comm B 2, mul_assoc 2 B Y]
      _ = 2 * (A * X + B * Y) := (mul_add 2 (A * X) (B * Y)).symm
  · calc (A - B) * P + (A + B) * M
      _ = (A * P + (-B) * P) + (A * M + B * M) := by
          rw [sub_eq_add_neg A B, add_mul, add_mul]
      _ = (A * P + A * M) + ((-B) * P + B * M) := add_add_add_comm _ _ _ _
      _ = A * (P + M) + (-(B * P - B * M)) := by
          rw [← mul_add A P M, neg_mul B P, add_comm (-(B * P)) (B * M),
              ← sub_eq_add_neg (B * M) (B * P), ← neg_sub (B * P) (B * M)]
      _ = A * (2 * X) - B * (2 * Y) := by
          rw [← sub_eq_add_neg, ← mul_sub B P M, hPM_add, hPM_sub]
      _ = 2 * (A * X) - 2 * (B * Y) := by
          rw [← mul_assoc A 2 X, mul_comm A 2, mul_assoc 2 A X,
              ← mul_assoc B 2 Y, mul_comm B 2, mul_assoc 2 B Y]
      _ = 2 * (A * X - B * Y) := (mul_sub 2 (A * X) (B * Y)).symm

theorem m43_div_sq_mul_cancel {Z0 : F} (hZ0 : Z0 ≠ 0) (dR i_bar : F) :
    (dR / sq Z0) * (Z0 * i_bar) = (dR * i_bar) / Z0 := by
  unfold sq
  rw [div_eq_mul_inv dR (Z0 * Z0), m43_inv_mul hZ0 hZ0]
  calc (dR * (inv Z0 * inv Z0)) * (Z0 * i_bar)
    _ = ((dR * inv Z0) * (inv Z0 * Z0)) * i_bar := by
        rw [← mul_assoc (dR * (inv Z0 * inv Z0)) Z0 i_bar,
            ← mul_assoc dR (inv Z0) (inv Z0),
            mul_assoc (dR * inv Z0) (inv Z0) Z0]
    _ = (dR * inv Z0) * i_bar := by rw [inv_mul_cancel hZ0, mul_one]
    _ = (dR * i_bar) / Z0 := by
        rw [← div_eq_mul_inv dR Z0, m43_div_mul_assoc]

/-- **Theorem 43.1 (`emergent_lossy_telegrapher_riemann_coupling_identity`)**:
    For a lossy Telegrapher waveguide cell `(dL, dC, dR, dG)` with characteristic surge impedance
    `0 < Z0` satisfying `dL = sq Z0 * dC` (`0 < dC`), obeying Implicit-Midpoint Faraday induction
      `dL * (i1 - i0) = dt * (dx_v - dR * i_bar)` (`i_bar = (i1 + i0) / 2`)
    and Gauss displacement-current continuity
      `dC * (v1 - v0) = dt * (dx_i - dG * v_bar)` (`v_bar = (v1 + v0) / 2`),
    the forward and backward Riemann travelling-wave states `w_plus = v + Z0 * i` and
    `w_minus = v - Z0 * i` obey the **exact coupled Riemann wave evolution equations**:
    1. `w_plus_bar = heavisideWavePlus Z0 v_bar i_bar` and `w_minus_bar = heavisideWaveMinus Z0 v_bar i_bar`,
    2. `2 * dC * (w_plus_1 - w_plus_0) = dt * (2 * (dx_i + dx_v / Z0) - ((dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar))`,
    3. `2 * dC * (w_minus_1 - w_minus_0) = dt * (2 * (dx_i - dx_v / Z0) - ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar))`. -/
theorem emergent_lossy_telegrapher_riemann_coupling_identity
    (dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i : F)
    (hZ0 : (0 : F) < Z0)
    (_hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (hv_bar : v_bar = (v1 + v0) / 2)
    (hi_bar : i_bar = (i1 + i0) / 2)
    (h_faraday : dL * (i1 - i0) = dt * (dx_v - dR * i_bar))
    (h_gauss : dC * (v1 - v0) = dt * (dx_i - dG * v_bar)) :
    let w_plus_0 := heavisideWavePlus Z0 v0 i0
    let w_plus_1 := heavisideWavePlus Z0 v1 i1
    let w_minus_0 := heavisideWaveMinus Z0 v0 i0
    let w_minus_1 := heavisideWaveMinus Z0 v1 i1
    let w_plus_bar := (w_plus_1 + w_plus_0) / 2
    let w_minus_bar := (w_minus_1 + w_minus_0) / 2
    w_plus_bar = heavisideWavePlus Z0 v_bar i_bar ∧
    w_minus_bar = heavisideWaveMinus Z0 v_bar i_bar ∧
    2 * dC * (w_plus_1 - w_plus_0) =
      dt * (2 * (dx_i + dx_v / Z0) -
        ((dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar)) ∧
    2 * dC * (w_minus_1 - w_minus_0) =
      dt * (2 * (dx_i - dx_v / Z0) -
        ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar)) := by
  intro w_plus_0 w_plus_1 w_minus_0 w_minus_1 w_plus_bar w_minus_bar
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hw_p_bar : w_plus_bar = heavisideWavePlus Z0 v_bar i_bar := by
    show ((v1 + Z0 * i1) + (v0 + Z0 * i0)) / 2 = v_bar + Z0 * i_bar
    calc ((v1 + Z0 * i1) + (v0 + Z0 * i0)) / 2
      _ = ((v1 + v0) + (Z0 * i1 + Z0 * i0)) / 2 := by rw [add_add_add_comm]
      _ = ((v1 + v0) + Z0 * (i1 + i0)) / 2 := by rw [← mul_add Z0 i1 i0]
      _ = (v1 + v0) / 2 + (Z0 * (i1 + i0)) / 2 := (m43_add_div _ _ 2).symm
      _ = v_bar + Z0 * i_bar := by
          rw [← m43_mul_div_assoc Z0 (i1 + i0) 2, ← hv_bar, ← hi_bar]
  have hw_m_bar : w_minus_bar = heavisideWaveMinus Z0 v_bar i_bar := by
    show ((v1 - Z0 * i1) + (v0 - Z0 * i0)) / 2 = v_bar - Z0 * i_bar
    calc ((v1 - Z0 * i1) + (v0 - Z0 * i0)) / 2
      _ = ((v1 + v0) - (Z0 * i1 + Z0 * i0)) / 2 := by rw [sub_add_sub_comm]
      _ = ((v1 + v0) - Z0 * (i1 + i0)) / 2 := by rw [← mul_add Z0 i1 i0]
      _ = (v1 + v0) / 2 - (Z0 * (i1 + i0)) / 2 := (m43_sub_div _ _ 2).symm
      _ = v_bar - Z0 * i_bar := by
          rw [← m43_mul_div_assoc Z0 (i1 + i0) 2, ← hv_bar, ← hi_bar]
  have h_far_scaled :
      dC * (Z0 * (i1 - i0)) = dt * (dx_v / Z0 - (dR * i_bar) / Z0) := by
    have hdCZ0 : dC * Z0 = dL / Z0 := by
      rw [hdL]
      unfold sq
      calc dC * Z0
        _ = ((dC * Z0) * Z0) / Z0 := (mul_div_cancel_right (dC * Z0) hZ0_ne).symm
        _ = ((Z0 * Z0) * dC) / Z0 := by
            rw [mul_assoc dC Z0 Z0, mul_comm dC (Z0 * Z0)]
    calc dC * (Z0 * (i1 - i0))
      _ = (dC * Z0) * (i1 - i0) := (mul_assoc dC Z0 (i1 - i0)).symm
      _ = (dL / Z0) * (i1 - i0) := by rw [hdCZ0]
      _ = (dL * (i1 - i0)) / Z0 := m43_div_mul_assoc dL Z0 (i1 - i0)
      _ = (dt * (dx_v - dR * i_bar)) / Z0 := by rw [h_faraday]
      _ = dt * ((dx_v - dR * i_bar) / Z0) := (m43_mul_div_assoc dt _ Z0).symm
      _ = dt * (dx_v / Z0 - (dR * i_bar) / Z0) := by rw [m43_sub_div]
  have h_bilin := m43_bilinear_plus_minus dG (dR / sq Z0) v_bar (Z0 * i_bar)
  have h_loss_p :
      (dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar =
        2 * (dG * v_bar + (dR * i_bar) / Z0) := by
    rw [hw_p_bar, hw_m_bar]
    unfold heavisideWavePlus heavisideWaveMinus
    rw [h_bilin.1, m43_div_sq_mul_cancel hZ0_ne dR i_bar]
  have h_loss_m :
      (dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar =
        2 * (dG * v_bar - (dR * i_bar) / Z0) := by
    rw [hw_p_bar, hw_m_bar]
    unfold heavisideWavePlus heavisideWaveMinus
    rw [h_bilin.2, m43_div_sq_mul_cancel hZ0_ne dR i_bar]
  have h_evol_p :
      2 * dC * (w_plus_1 - w_plus_0) =
        dt * (2 * (dx_i + dx_v / Z0) -
          ((dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar)) := by
    have h_diff_p : w_plus_1 - w_plus_0 = (v1 - v0) + Z0 * (i1 - i0) := by
      show (v1 + Z0 * i1) - (v0 + Z0 * i0) = (v1 - v0) + Z0 * (i1 - i0)
      rw [← sub_add_sub_comm, ← mul_sub Z0 i1 i0]
    calc 2 * dC * (w_plus_1 - w_plus_0)
      _ = 2 * (dC * ((v1 - v0) + Z0 * (i1 - i0))) := by
          rw [h_diff_p, mul_assoc 2 dC _]
      _ = 2 * (dC * (v1 - v0) + dC * (Z0 * (i1 - i0))) := by rw [mul_add dC _ _]
      _ = 2 * (dt * (dx_i - dG * v_bar) + dt * (dx_v / Z0 - (dR * i_bar) / Z0)) := by
          rw [h_gauss, h_far_scaled]
      _ = 2 * (dt * ((dx_i + dx_v / Z0) - (dG * v_bar + (dR * i_bar) / Z0))) := by
          rw [← mul_add dt _ _, sub_add_sub_comm]
      _ = dt * (2 * ((dx_i + dx_v / Z0) - (dG * v_bar + (dR * i_bar) / Z0))) := by
          rw [← mul_assoc 2 dt _, mul_comm 2 dt, mul_assoc dt 2 _]
      _ = dt * (2 * (dx_i + dx_v / Z0) - 2 * (dG * v_bar + (dR * i_bar) / Z0)) := by
          rw [mul_sub 2 _ _]
      _ = dt * (2 * (dx_i + dx_v / Z0) -
            ((dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar)) := by
          rw [h_loss_p]
  have h_evol_m :
      2 * dC * (w_minus_1 - w_minus_0) =
        dt * (2 * (dx_i - dx_v / Z0) -
          ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar)) := by
    have h_diff_m : w_minus_1 - w_minus_0 = (v1 - v0) - Z0 * (i1 - i0) := by
      show (v1 - Z0 * i1) - (v0 - Z0 * i0) = (v1 - v0) - Z0 * (i1 - i0)
      rw [m43_four_sub v1 (Z0 * i1) v0 (Z0 * i0), ← mul_sub Z0 i1 i0]
    calc 2 * dC * (w_minus_1 - w_minus_0)
      _ = 2 * (dC * ((v1 - v0) - Z0 * (i1 - i0))) := by
          rw [h_diff_m, mul_assoc 2 dC _]
      _ = 2 * (dC * (v1 - v0) - dC * (Z0 * (i1 - i0))) := by rw [mul_sub dC _ _]
      _ = 2 * (dt * (dx_i - dG * v_bar) - dt * (dx_v / Z0 - (dR * i_bar) / Z0)) := by
          rw [h_gauss, h_far_scaled]
      _ = 2 * (dt * ((dx_i - dx_v / Z0) - (dG * v_bar - (dR * i_bar) / Z0))) := by
          rw [← mul_sub dt _ _, m43_four_sub]
      _ = dt * (2 * ((dx_i - dx_v / Z0) - (dG * v_bar - (dR * i_bar) / Z0))) := by
          rw [← mul_assoc 2 dt _, mul_comm 2 dt, mul_assoc dt 2 _]
      _ = dt * (2 * (dx_i - dx_v / Z0) - 2 * (dG * v_bar - (dR * i_bar) / Z0)) := by
          rw [mul_sub 2 _ _]
      _ = dt * (2 * (dx_i - dx_v / Z0) -
            ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar)) := by
          rw [h_loss_m]
  exact ⟨hw_p_bar, hw_m_bar, h_evol_p, h_evol_m⟩

/-- **Theorem 43.2 (`emergent_heaviside_zero_backscatter_iff`)**:
    **Oliver Heaviside's 1887 Distortionless Zero-Backscatter Theorem**:
    For a lossy waveguide cell `(dL, dC, dR, dG)` with surge impedance `0 < Z0` and `0 < dC`
    satisfying `dL = sq Z0 * dC`:
    1. The forward-to-backward Riemann wave cross-scattering coefficient `dG - dR / sq Z0` vanishes
       **if and only if** Heaviside's distortionless balance `dR * dC = dL * dG` holds,
    2. `dR * dC = dL * dG` is equivalent to equal series/shunt relaxation rates `dR / dL = dG / dC`
       and to matched resistive/dielectric surge scaling `dR = sq Z0 * dG`,
    3. For any active forward wave `w_plus_bar ≠ 0`, the backscatter source term
       `(dG - dR / sq Z0) * w_plus_bar` vanishes **if and only if** `dR * dC = dL * dG`. -/
theorem emergent_heaviside_zero_backscatter_iff
    {dL dC Z0 : F}
    (dR dG : F)
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC) :
    (dG - dR / sq Z0 = 0 ↔ dR * dC = dL * dG) ∧
    (dR * dC = dL * dG ↔ dR / dL = dG / dC) ∧
    (dR * dC = dL * dG ↔ dR = sq Z0 * dG) ∧
    (∀ w_plus_bar : F, w_plus_bar ≠ 0 →
      ((dG - dR / sq Z0) * w_plus_bar = 0 ↔ dR * dC = dL * dG)) := by
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hZ0_sq_pos : (0 : F) < sq Z0 := sq_pos_of_ne_zero hZ0_ne
  have hZ0_sq_ne : sq Z0 ≠ 0 := ne_of_gt hZ0_sq_pos
  have hdC_ne : dC ≠ 0 := ne_of_gt hdC
  have hdL_pos : (0 : F) < dL := by
    rw [hdL]
    exact OrderedField.mul_pos hZ0_sq_pos hdC
  have hdL_ne : dL ≠ 0 := ne_of_gt hdL_pos
  have h_heav_iff_sq : dR * dC = dL * dG ↔ dR = sq Z0 * dG := by
    constructor
    · intro h
      apply eq_of_mul_right_cancel hdC_ne
      calc dR * dC
        _ = dL * dG := h
        _ = (sq Z0 * dC) * dG := by rw [hdL]
        _ = (sq Z0 * dG) * dC := by
            rw [mul_assoc (sq Z0) dC dG, mul_comm dC dG, ← mul_assoc (sq Z0) dG dC]
    · intro h
      calc dR * dC
        _ = (sq Z0 * dG) * dC := by rw [h]
        _ = (sq Z0 * dC) * dG := by
            rw [mul_assoc (sq Z0) dG dC, mul_comm dG dC, ← mul_assoc (sq Z0) dC dG]
        _ = dL * dG := by rw [← hdL]
  have h_cross_iff_sq : dG - dR / sq Z0 = 0 ↔ dR = sq Z0 * dG := by
    constructor
    · intro h
      have h1 : dG = dR / sq Z0 := sub_eq_zero_iff.mp h
      exact ((eq_div_iff_mul_eq hZ0_sq_ne).mp h1).symm
    · intro h
      apply sub_eq_zero_iff.mpr
      exact (eq_div_iff_mul_eq hZ0_sq_ne).mpr h.symm
  have h_cross_iff_heav : dG - dR / sq Z0 = 0 ↔ dR * dC = dL * dG := by
    constructor
    · intro h
      exact h_heav_iff_sq.mpr (h_cross_iff_sq.mp h)
    · intro h
      exact h_cross_iff_sq.mpr (h_heav_iff_sq.mp h)
  have h_heav_iff_div : dR * dC = dL * dG ↔ dR / dL = dG / dC :=
    (m43_div_eq_div_iff hdL_ne hdC_ne).symm
  have h_active :
      ∀ w_plus_bar : F, w_plus_bar ≠ 0 →
        ((dG - dR / sq Z0) * w_plus_bar = 0 ↔ dR * dC = dL * dG) := by
    intro w_plus_bar hw
    constructor
    · intro h0
      have hc0 : dG - dR / sq Z0 = 0 := by
        apply eq_of_mul_right_cancel hw
        rw [h0, zero_mul]
      exact h_cross_iff_heav.mp hc0
    · intro h_heav
      rw [h_cross_iff_heav.mpr h_heav, zero_mul]
  exact ⟨h_cross_iff_heav, h_heav_iff_div, h_heav_iff_sq, h_active⟩

/-- **Theorem 43.3 (`emergent_heaviside_dynamic_zero_wake_iff`)**:
    **Dynamic Backward-Wake Annihilation Theorem**:
    Starting from an initially pure forward state (`w_minus_0 = 0`) with forward-matched spatial
    gradient (`dx_v = Z0 * dx_i`), passive losses (`0 ≤ dR`, `0 ≤ dG`), `0 < dt`, and active
    forward wave (`w_plus_bar ≠ 0`), the Implicit-Midpoint Telegrapher step produces **zero
    reflected backward wake** (`w_minus_1 = 0`) **if and only if** Heaviside's distortionless
    condition `dR * dC = dL * dG` holds! -/
theorem emergent_heaviside_dynamic_zero_wake_iff
    (dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i : F)
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdt : (0 : F) < dt)
    (hdR : (0 : F) ≤ dR)
    (hdG : (0 : F) ≤ dG)
    (hdL : dL = sq Z0 * dC)
    (hv_bar : v_bar = (v1 + v0) / 2)
    (hi_bar : i_bar = (i1 + i0) / 2)
    (h_faraday : dL * (i1 - i0) = dt * (dx_v - dR * i_bar))
    (h_gauss : dC * (v1 - v0) = dt * (dx_i - dG * v_bar))
    (h_advect_fwd : dx_v = Z0 * dx_i)
    (h_no_init_bwd : heavisideWaveMinus Z0 v0 i0 = 0)
    (h_active_fwd : ((heavisideWavePlus Z0 v1 i1 + heavisideWavePlus Z0 v0 i0) / 2) ≠ 0) :
    heavisideWaveMinus Z0 v1 i1 = 0 ↔ dR * dC = dL * dG := by
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hZ0_sq_pos : (0 : F) < sq Z0 := sq_pos_of_ne_zero hZ0_ne
  have h_coup :=
    emergent_lossy_telegrapher_riemann_coupling_identity
      dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i
      hZ0 hdC hdL hv_bar hi_bar h_faraday h_gauss
  have h_heav_eqv := emergent_heaviside_zero_backscatter_iff dR dG hZ0 hdC hdL
  let w_plus_bar := (heavisideWavePlus Z0 v1 i1 + heavisideWavePlus Z0 v0 i0) / 2
  let w_minus_1 := heavisideWaveMinus Z0 v1 i1
  have h_adv_zero : dx_i - dx_v / Z0 = 0 := by
    rw [h_advect_fwd, mul_comm Z0 dx_i, mul_div_cancel_right dx_i hZ0_ne, sub_self]
  have h_m_eq :
      (4 * dC + dt * (dG + dR / sq Z0)) * w_minus_1 +
        (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) = 0 := by
    have hm := h_coup.2.2.2
    show (4 * dC + dt * (dG + dR / sq Z0)) * w_minus_1 +
           (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) = 0
    have hm1 :
        2 * dC * w_minus_1 =
          -(dt * ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * (w_minus_1 / 2))) := by
      have hm0 :
          2 * dC * (w_minus_1 - heavisideWaveMinus Z0 v0 i0) =
            dt * (2 * (dx_i - dx_v / Z0) -
              ((dG - dR / sq Z0) * w_plus_bar +
               (dG + dR / sq Z0) * ((w_minus_1 + heavisideWaveMinus Z0 v0 i0) / 2))) := hm
      rw [h_no_init_bwd, sub_zero, add_zero, h_adv_zero, mul_zero,
          sub_eq_add_neg 0 _, zero_add, mul_neg] at hm0
      exact hm0
    have hm2 :
        2 * (2 * dC * w_minus_1) +
          2 * (dt * ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * (w_minus_1 / 2))) = 0 := by
      rw [hm1, mul_neg, neg_add_cancel]
    have h_left : 2 * (2 * dC * w_minus_1) = (4 * dC) * w_minus_1 := by
      rw [← mul_assoc 2 (2 * dC) w_minus_1, ← mul_assoc 2 2 dC, m43_two_mul_two]
    have h_right :
        2 * (dt * ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * (w_minus_1 / 2))) =
          (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) +
          (dt * (dG + dR / sq Z0)) * w_minus_1 := by
      calc 2 * (dt * ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * (w_minus_1 / 2)))
        _ = (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * (w_minus_1 / 2)) :=
            (mul_assoc 2 dt _).symm
        _ = (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) +
            (2 * dt) * ((dG + dR / sq Z0) * (w_minus_1 / 2)) := mul_add (2 * dt) _ _
        _ = (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) +
            (dt * (dG + dR / sq Z0)) * (2 * (w_minus_1 / 2)) := by
            have h_mid :
                (2 * dt) * ((dG + dR / sq Z0) * (w_minus_1 / 2)) =
                  (dt * (dG + dR / sq Z0)) * (2 * (w_minus_1 / 2)) := by
              calc (2 * dt) * ((dG + dR / sq Z0) * (w_minus_1 / 2))
                _ = (dt * 2) * ((dG + dR / sq Z0) * (w_minus_1 / 2)) := by rw [mul_comm 2 dt]
                _ = (dt * (dG + dR / sq Z0)) * (2 * (w_minus_1 / 2)) :=
                    mul_mul_mul_comm dt 2 (dG + dR / sq Z0) (w_minus_1 / 2)
            rw [h_mid]
        _ = (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) +
            (dt * (dG + dR / sq Z0)) * w_minus_1 := by
            rw [mul_div_cancel_left w_minus_1 two_ne_zero]
    rw [h_left, h_right] at hm2
    calc (4 * dC + dt * (dG + dR / sq Z0)) * w_minus_1 +
           (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar)
      _ = ((4 * dC) * w_minus_1 + (dt * (dG + dR / sq Z0)) * w_minus_1) +
            (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) := by rw [add_mul]
      _ = (4 * dC) * w_minus_1 +
            ((2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) +
             (dt * (dG + dR / sq Z0)) * w_minus_1) := by
            rw [add_assoc, add_comm ((dt * (dG + dR / sq Z0)) * w_minus_1) _]
      _ = 0 := hm2
  have hK_pos : (0 : F) < 4 * dC + dt * (dG + dR / sq Z0) := by
    have h4dC : (0 : F) < 4 * dC := OrderedField.mul_pos four_pos hdC
    have h_sum_nn : (0 : F) ≤ dG + dR / sq Z0 :=
      add_nonneg hdG (m43_div_nonneg hdR hZ0_sq_pos)
    exact add_pos_of_pos_of_nonneg h4dC (mul_nonneg (le_of_lt hdt) h_sum_nn)
  have hK_ne : 4 * dC + dt * (dG + dR / sq Z0) ≠ 0 := ne_of_gt hK_pos
  have h2dt_ne : 2 * dt ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hdt)
  show w_minus_1 = 0 ↔ dR * dC = dL * dG
  constructor
  · intro hw1_zero
    have h_term : (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) = 0 := by
      have h0 := h_m_eq
      rw [hw1_zero, mul_zero, zero_add] at h0
      exact h0
    have h_src : (dG - dR / sq Z0) * w_plus_bar = 0 := by
      apply m43_eq_of_mul_left_cancel h2dt_ne
      rw [h_term, mul_zero]
    exact (h_heav_eqv.2.2.2 w_plus_bar h_active_fwd).mp h_src
  · intro h_heav
    have h_src : (dG - dR / sq Z0) * w_plus_bar = 0 :=
      (h_heav_eqv.2.2.2 w_plus_bar h_active_fwd).mpr h_heav
    have h_Km : (4 * dC + dt * (dG + dR / sq Z0)) * w_minus_1 = 0 := by
      have h0 := h_m_eq
      rw [h_src, mul_zero, add_zero] at h0
      exact h0
    apply m43_eq_of_mul_left_cancel hK_ne
    rw [h_Km, mul_zero]

/-- **Theorem 43.4 (`emergent_heaviside_electric_magnetic_equipartition_loss`)**:
    Under Oliver Heaviside's 1887 Distortionless Condition `dR * dC = dL * dG` (`dL = sq Z0 * dC`,
    `0 < Z0`, `0 < dC`):
    1. `dR = sq Z0 * dG` and `dR / dL = dG / dC`,
    2. For any pure forward travelling wave (`v = Z0 * i`, equivalently `w_minus = 0`), electric
       stored energy `(dC * sq v) / 2` equals magnetic stored energy `(dL * sq i) / 2` **identically**,
    3. For any pure forward midpoint wave (`v_bar = Z0 * i_bar`), series conductor Ohmic loss
       `dR * sq i_bar` equals shunt dielectric leakage loss `dG * sq v_bar` **identically**
       (exact 50% series / 50% shunt balanced dissipation). -/
theorem emergent_heaviside_electric_magnetic_equipartition_loss
    {dL dC dR dG Z0 : F}
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (h_heav : dR * dC = dL * dG) :
    dR = sq Z0 * dG ∧
    dR / dL = dG / dC ∧
    (∀ v i : F, v = Z0 * i →
      heavisideWaveMinus Z0 v i = 0 ∧
      (dC * sq v) / 2 = (dL * sq i) / 2 ∧
      (dL * sq i) / 2 + (dC * sq v) / 2 = dC * sq v) ∧
    (∀ v_bar i_bar : F, v_bar = Z0 * i_bar →
      dR * sq i_bar = dG * sq v_bar ∧
      dR * sq i_bar + dG * sq v_bar = 2 * (dG * sq v_bar)) := by
  have h_eqv := emergent_heaviside_zero_backscatter_iff dR dG hZ0 hdC hdL
  have hdR_eq : dR = sq Z0 * dG := h_eqv.2.2.1.mp h_heav
  have h_rate_eq : dR / dL = dG / dC := h_eqv.2.1.mp h_heav
  have h_energy :
      ∀ v i : F, v = Z0 * i →
        heavisideWaveMinus Z0 v i = 0 ∧
        (dC * sq v) / 2 = (dL * sq i) / 2 ∧
        (dL * sq i) / 2 + (dC * sq v) / 2 = dC * sq v := by
    intro v i hvi
    have hw_zero : heavisideWaveMinus Z0 v i = 0 := by
      unfold heavisideWaveMinus
      rw [hvi, sub_self]
    have h_em_raw : dC * sq v = dL * sq i := by
      rw [hvi, m43_sq_mul Z0 i, ← mul_assoc dC (sq Z0) (sq i),
          mul_comm dC (sq Z0), ← hdL]
    have h_em : (dC * sq v) / 2 = (dL * sq i) / 2 := by rw [h_em_raw]
    have h_tot : (dL * sq i) / 2 + (dC * sq v) / 2 = dC * sq v := by
      calc (dL * sq i) / 2 + (dC * sq v) / 2
        _ = (dC * sq v) / 2 + (dC * sq v) / 2 := by rw [← h_em]
        _ = ((dC * sq v) + (dC * sq v)) / 2 := m43_add_div _ _ 2
        _ = ((dC * sq v) * 2) / 2 := by rw [← m43_two_mul (dC * sq v), mul_comm 2 _]
        _ = dC * sq v := mul_div_cancel_right (dC * sq v) two_ne_zero
    exact ⟨hw_zero, h_em, h_tot⟩
  have h_loss :
      ∀ v_bar i_bar : F, v_bar = Z0 * i_bar →
        dR * sq i_bar = dG * sq v_bar ∧
        dR * sq i_bar + dG * sq v_bar = 2 * (dG * sq v_bar) := by
    intro v_bar i_bar hv_bar
    have h_rg : dR * sq i_bar = dG * sq v_bar := by
      calc dR * sq i_bar
        _ = (sq Z0 * dG) * sq i_bar := by rw [hdR_eq]
        _ = dG * (sq Z0 * sq i_bar) := by
            rw [mul_comm (sq Z0) dG, mul_assoc dG (sq Z0) (sq i_bar)]
        _ = dG * sq (Z0 * i_bar) := by rw [← m43_sq_mul Z0 i_bar]
        _ = dG * sq v_bar := by rw [← hv_bar]
    have h_sum : dR * sq i_bar + dG * sq v_bar = 2 * (dG * sq v_bar) := by
      rw [h_rg, ← m43_two_mul (dG * sq v_bar)]
    exact ⟨h_rg, h_sum⟩
  exact ⟨hdR_eq, h_rate_eq, h_energy, h_loss⟩

/-- **Theorem 43.5 (`emergent_heaviside_energy_dissipation_diagonalization`)**:
    **Riemann-Wave Energy & Rayleigh-Dissipation Diagonalization Theorem**:
    For any waveguide cell with `0 < Z0`, `0 < dC`, and `dL = sq Z0 * dC`:
    1. Total electromagnetic stored energy diagonalizes unconditionally into independent forward and
       backward squared wave energies:
       `(dL * sq i) / 2 + (dC * sq v) / 2 = (dC * sq w_plus) / 4 + (dC * sq w_minus) / 4`,
    2. Total series + shunt dissipation obeys the exact interference identity
       `4 * (dR * sq i_bar + dG * sq v_bar) = (dG + dR / sq Z0) * (sq w_plus_bar + sq w_minus_bar) + 2 * ((dG - dR / sq Z0) * (w_plus_bar * w_minus_bar))`,
    3. Under Heaviside's condition `dR * dC = dL * dG`, cross-wave dissipation interference vanishes
       identically: `dR * sq i_bar + dG * sq v_bar = (dG * sq w_plus_bar) / 2 + (dG * sq w_minus_bar) / 2`. -/
theorem emergent_heaviside_energy_dissipation_diagonalization
    {dL dC dR dG Z0 : F}
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (v i v_bar i_bar : F) :
    let w_plus := heavisideWavePlus Z0 v i
    let w_minus := heavisideWaveMinus Z0 v i
    let w_plus_bar := heavisideWavePlus Z0 v_bar i_bar
    let w_minus_bar := heavisideWaveMinus Z0 v_bar i_bar
    (dL * sq i) / 2 + (dC * sq v) / 2 =
      (dC * sq w_plus) / 4 + (dC * sq w_minus) / 4 ∧
    4 * (dR * sq i_bar + dG * sq v_bar) =
      (dG + dR / sq Z0) * (sq w_plus_bar + sq w_minus_bar) +
        2 * ((dG - dR / sq Z0) * (w_plus_bar * w_minus_bar)) ∧
    (dR * dC = dL * dG →
      dR * sq i_bar + dG * sq v_bar =
        (dG * sq w_plus_bar) / 2 + (dG * sq w_minus_bar) / 2) := by
  intro w_plus w_minus w_plus_bar w_minus_bar
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hZ0_sq_ne : sq Z0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hZ0_ne)
  have h_en :
      (dL * sq i) / 2 + (dC * sq v) / 2 =
        (dC * sq w_plus) / 4 + (dC * sq w_minus) / 4 := by
    apply eq_of_mul_right_cancel four_ne_zero
    have h_lhs : ((dL * sq i) / 2 + (dC * sq v) / 2) * 4 = 2 * (dC * (sq v + sq (Z0 * i))) := by
      calc ((dL * sq i) / 2 + (dC * sq v) / 2) * 4
        _ = (((dL * sq i + dC * sq v) / 2) * 2) * 2 := by
            rw [m43_add_div, ← m43_two_mul_two, ← mul_assoc _ 2 2]
        _ = (dL * sq i + dC * sq v) * 2 := by rw [div_mul_cancel _ two_ne_zero]
        _ = 2 * (dC * sq v + (sq Z0 * dC) * sq i) := by
            rw [mul_comm _ 2, hdL, add_comm (sq Z0 * dC * sq i) (dC * sq v)]
        _ = 2 * (dC * (sq v + sq (Z0 * i))) := by
            rw [mul_comm (sq Z0) dC, mul_assoc dC (sq Z0) (sq i),
                ← m43_sq_mul Z0 i, ← mul_add dC (sq v) (sq (Z0 * i))]
    have h_rhs : ((dC * sq w_plus) / 4 + (dC * sq w_minus) / 4) * 4 =
        2 * (dC * (sq v + sq (Z0 * i))) := by
      calc ((dC * sq w_plus) / 4 + (dC * sq w_minus) / 4) * 4
        _ = ((dC * (sq w_plus + sq w_minus)) / 4) * 4 := by
            rw [m43_add_div, ← mul_add dC (sq w_plus) (sq w_minus)]
        _ = dC * (sq (v + Z0 * i) + sq (v - Z0 * i)) :=
            div_mul_cancel _ four_ne_zero
        _ = dC * (2 * (sq v + sq (Z0 * i))) := by rw [m43_parallelogram_sq v (Z0 * i)]
        _ = 2 * (dC * (sq v + sq (Z0 * i))) := by
            rw [← mul_assoc dC 2 _, mul_comm dC 2, mul_assoc 2 dC _]
    exact h_lhs.trans h_rhs.symm
  have h_diss :
      4 * (dR * sq i_bar + dG * sq v_bar) =
        (dG + dR / sq Z0) * (sq w_plus_bar + sq w_minus_bar) +
          2 * ((dG - dR / sq Z0) * (w_plus_bar * w_minus_bar)) := by
    have h2v : w_plus_bar + w_minus_bar = 2 * v_bar := m43_sum_add_diff v_bar (Z0 * i_bar)
    have h2i : w_plus_bar - w_minus_bar = 2 * (Z0 * i_bar) := m43_sum_sub_diff v_bar (Z0 * i_bar)
    have h_par : sq (w_plus_bar + w_minus_bar) + sq (w_plus_bar - w_minus_bar) =
        2 * (sq w_plus_bar + sq w_minus_bar) := m43_parallelogram_sq w_plus_bar w_minus_bar
    have h_pol : sq (w_plus_bar + w_minus_bar) - sq (w_plus_bar - w_minus_bar) =
        4 * (w_plus_bar * w_minus_bar) := m43_polarization_identity w_plus_bar w_minus_bar
    have h_sum_sq :
        sq (w_plus_bar + w_minus_bar) =
          (sq w_plus_bar + sq w_minus_bar) + 2 * (w_plus_bar * w_minus_bar) := by
      apply m43_eq_of_mul_left_cancel two_ne_zero
      calc 2 * sq (w_plus_bar + w_minus_bar)
        _ = (sq (w_plus_bar + w_minus_bar) + sq (w_plus_bar - w_minus_bar)) +
              (sq (w_plus_bar + w_minus_bar) - sq (w_plus_bar - w_minus_bar)) :=
            (m43_sum_add_diff _ _).symm
        _ = 2 * (sq w_plus_bar + sq w_minus_bar) + (2 * 2) * (w_plus_bar * w_minus_bar) := by
            rw [h_par, h_pol, m43_two_mul_two]
        _ = 2 * ((sq w_plus_bar + sq w_minus_bar) + 2 * (w_plus_bar * w_minus_bar)) := by
            rw [mul_assoc 2 2 _, ← mul_add 2 _ _]
    have h_diff_sq :
        sq (w_plus_bar - w_minus_bar) =
          (sq w_plus_bar + sq w_minus_bar) - 2 * (w_plus_bar * w_minus_bar) := by
      apply m43_eq_of_mul_left_cancel two_ne_zero
      calc 2 * sq (w_plus_bar - w_minus_bar)
        _ = (sq (w_plus_bar + w_minus_bar) + sq (w_plus_bar - w_minus_bar)) -
              (sq (w_plus_bar + w_minus_bar) - sq (w_plus_bar - w_minus_bar)) :=
            (m43_sum_sub_diff _ _).symm
        _ = 2 * (sq w_plus_bar + sq w_minus_bar) - (2 * 2) * (w_plus_bar * w_minus_bar) := by
            rw [h_par, h_pol, m43_two_mul_two]
        _ = 2 * ((sq w_plus_bar + sq w_minus_bar) - 2 * (w_plus_bar * w_minus_bar)) := by
            rw [mul_assoc 2 2 _, ← mul_sub 2 _ _]
    have h4v_sq : 4 * sq v_bar = sq (w_plus_bar + w_minus_bar) := by
      rw [h2v, m43_sq_mul 2 v_bar]
      unfold sq
      rw [m43_two_mul_two]
    have h4i_sq : 4 * (dR * sq i_bar) = (dR / sq Z0) * sq (w_plus_bar - w_minus_bar) := by
      rw [h2i, m43_sq_mul 2 (Z0 * i_bar), m43_sq_mul Z0 i_bar]
      have hsq2 : sq (2 : F) = 4 := m43_two_mul_two
      rw [hsq2]
      calc 4 * (dR * sq i_bar)
        _ = dR * (4 * sq i_bar) := by
            rw [← mul_assoc 4 dR _, mul_comm 4 dR, mul_assoc dR 4 _]
        _ = ((dR / sq Z0) * sq Z0) * (4 * sq i_bar) := by
            rw [div_mul_cancel dR hZ0_sq_ne]
        _ = (dR / sq Z0) * (4 * (sq Z0 * sq i_bar)) := by
            rw [mul_assoc (dR / sq Z0) (sq Z0) _,
                ← mul_assoc (sq Z0) 4 _, mul_comm (sq Z0) 4, mul_assoc 4 (sq Z0) _]
    let S := sq w_plus_bar + sq w_minus_bar
    let P := 2 * (w_plus_bar * w_minus_bar)
    calc 4 * (dR * sq i_bar + dG * sq v_bar)
      _ = 4 * (dG * sq v_bar) + 4 * (dR * sq i_bar) := by
          rw [add_comm (dR * sq i_bar) (dG * sq v_bar), mul_add 4 _ _]
      _ = dG * (4 * sq v_bar) + (dR / sq Z0) * sq (w_plus_bar - w_minus_bar) := by
          rw [← mul_assoc 4 dG _, mul_comm 4 dG, mul_assoc dG 4 _, h4i_sq]
      _ = dG * (S + P) + (dR / sq Z0) * (S - P) := by rw [h4v_sq, h_sum_sq, h_diff_sq]
      _ = (dG * S + dG * P) + ((dR / sq Z0) * S + (-((dR / sq Z0) * P))) := by
          rw [mul_add dG S P, mul_sub (dR / sq Z0) S P, sub_eq_add_neg ((dR / sq Z0) * S) _]
      _ = (dG * S + (dR / sq Z0) * S) + (dG * P - (dR / sq Z0) * P) := by
          rw [add_add_add_comm, ← sub_eq_add_neg (dG * P) _]
      _ = (dG + dR / sq Z0) * S + (dG - dR / sq Z0) * P := by
          rw [← add_mul, ← sub_mul]
      _ = (dG + dR / sq Z0) * (sq w_plus_bar + sq w_minus_bar) +
            2 * ((dG - dR / sq Z0) * (w_plus_bar * w_minus_bar)) := by
          show (dG + dR / sq Z0) * S + (dG - dR / sq Z0) * (2 * (w_plus_bar * w_minus_bar)) = _
          rw [← mul_assoc (dG - dR / sq Z0) 2 _, mul_comm (dG - dR / sq Z0) 2,
              mul_assoc 2 (dG - dR / sq Z0) _]
  have h_heav_diag :
      dR * dC = dL * dG →
        dR * sq i_bar + dG * sq v_bar =
          (dG * sq w_plus_bar) / 2 + (dG * sq w_minus_bar) / 2 := by
    intro h_heav
    have h_eqv := emergent_heaviside_zero_backscatter_iff dR dG hZ0 hdC hdL
    have hc0 : dG - dR / sq Z0 = 0 := h_eqv.1.mpr h_heav
    have hdR_sq : dR = sq Z0 * dG := h_eqv.2.2.1.mp h_heav
    have h_sum_g : dG + dR / sq Z0 = 2 * dG := by
      rw [hdR_sq, mul_comm (sq Z0) dG, mul_div_cancel_right dG hZ0_sq_ne, ← m43_two_mul dG]
    apply m43_eq_of_mul_left_cancel four_ne_zero
    calc 4 * (dR * sq i_bar + dG * sq v_bar)
      _ = (2 * dG) * (sq w_plus_bar + sq w_minus_bar) + 2 * (0 * (w_plus_bar * w_minus_bar)) := by
          rw [h_diss, hc0, h_sum_g]
      _ = 2 * (dG * (sq w_plus_bar + sq w_minus_bar)) := by
          rw [zero_mul, mul_zero, add_zero, mul_assoc 2 dG _]
      _ = (2 * 2) * ((dG * (sq w_plus_bar + sq w_minus_bar)) / 2) := by
          rw [mul_assoc 2 2 _, mul_div_cancel_left _ two_ne_zero]
      _ = 4 * ((dG * sq w_plus_bar) / 2 + (dG * sq w_minus_bar) / 2) := by
          rw [m43_two_mul_two, m43_add_div, ← mul_add dG _ _]
  exact ⟨h_en, h_diss, h_heav_diag⟩

/-- **Theorem 43.6 (`emergent_heaviside_uniform_cayley_attenuation`)**:
    **Exact Shape-Preserving Uniform Cayley Attenuation Under Heaviside's Condition**:
    When `dR * dC = dL * dG` (`dL = sq Z0 * dC`, `0 < Z0`, `0 < dC`, `gamma := dG / dC`):
    1. Equal series and shunt relaxation rates: `dR / dL = gamma`,
    2. Complete decoupling of forward and backward Riemann wave evolution for arbitrary spatial
       differences `(dx_v, dx_i)` and arbitrary counter-propagating wave `w_minus`:
       `dC * (w_plus_1 - w_plus_0) = dt * ((dx_i + dx_v / Z0) - dG * w_plus_bar)` and
       `dC * (w_minus_1 - w_minus_0) = dt * ((dx_i - dx_v / Z0) - dG * w_minus_bar)`,
    3. In any co-moving or spatially uniform mode (`dx_i + dx_v / Z0 = 0`, in particular when
       `dx_v = 0 ∧ dx_i = 0`) with `0 < dt` and `0 ≤ dG` (`0 ≤ gamma`), `0 < 2 + dt * gamma` and
       `w_plus_1 = ((2 - dt * gamma) / (2 + dt * gamma)) * w_plus_0`,
    4. Exact Cayley unitarity defect `1 - sq λ = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma)`,
       yielding unconditional passivity `sq λ ≤ 1` (`0 ≤ dG`) and strict contraction `sq λ < 1`
       whenever `0 < dt ∧ 0 < gamma` (`0 < dG`). -/
theorem emergent_heaviside_uniform_cayley_attenuation
    (dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i : F)
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (h_heav : dR * dC = dL * dG)
    (hv_bar : v_bar = (v1 + v0) / 2)
    (hi_bar : i_bar = (i1 + i0) / 2)
    (h_faraday : dL * (i1 - i0) = dt * (dx_v - dR * i_bar))
    (h_gauss : dC * (v1 - v0) = dt * (dx_i - dG * v_bar)) :
    let gamma := dG / dC
    let lam := heavisideCayleyFactor dt gamma
    let w_plus_0 := heavisideWavePlus Z0 v0 i0
    let w_plus_1 := heavisideWavePlus Z0 v1 i1
    let w_minus_0 := heavisideWaveMinus Z0 v0 i0
    let w_minus_1 := heavisideWaveMinus Z0 v1 i1
    let w_plus_bar := (w_plus_1 + w_plus_0) / 2
    let w_minus_bar := (w_minus_1 + w_minus_0) / 2
    dR / dL = gamma ∧
    dC * (w_plus_1 - w_plus_0) = dt * ((dx_i + dx_v / Z0) - dG * w_plus_bar) ∧
    dC * (w_minus_1 - w_minus_0) = dt * ((dx_i - dx_v / Z0) - dG * w_minus_bar) ∧
    (dx_i + dx_v / Z0 = 0 → (0 : F) < dt → (0 : F) ≤ gamma →
      (0 : F) < 2 + dt * gamma ∧
      w_plus_1 = ((2 - dt * gamma) / (2 + dt * gamma)) * w_plus_0 ∧
      1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) ∧
      sq lam ≤ 1) ∧
    ((0 : F) < dt → (0 : F) < gamma → sq lam < 1) := by
  intro gamma lam w_plus_0 w_plus_1 w_minus_0 w_minus_1 w_plus_bar w_minus_bar
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hZ0_sq_ne : sq Z0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hZ0_ne)
  have hdC_ne : dC ≠ 0 := ne_of_gt hdC
  have h_eqv := emergent_heaviside_zero_backscatter_iff dR dG hZ0 hdC hdL
  have h_rate : dR / dL = gamma := h_eqv.2.1.mp h_heav
  have hc0 : dG - dR / sq Z0 = 0 := h_eqv.1.mpr h_heav
  have hdR_sq : dR = sq Z0 * dG := h_eqv.2.2.1.mp h_heav
  have h_sum_g : dG + dR / sq Z0 = 2 * dG := by
    rw [hdR_sq, mul_comm (sq Z0) dG, mul_div_cancel_right dG hZ0_sq_ne, ← m43_two_mul dG]
  have h_coup :=
    emergent_lossy_telegrapher_riemann_coupling_identity
      dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i
      hZ0 hdC hdL hv_bar hi_bar h_faraday h_gauss
  have h_dec_p : dC * (w_plus_1 - w_plus_0) = dt * ((dx_i + dx_v / Z0) - dG * w_plus_bar) := by
    apply m43_eq_of_mul_left_cancel two_ne_zero
    calc 2 * (dC * (w_plus_1 - w_plus_0))
      _ = 2 * dC * (w_plus_1 - w_plus_0) := (mul_assoc 2 dC _).symm
      _ = dt * (2 * (dx_i + dx_v / Z0) - ((2 * dG) * w_plus_bar + 0 * w_minus_bar)) := by
          have hp := h_coup.2.2.1
          rw [hc0, h_sum_g] at hp
          exact hp
      _ = dt * (2 * ((dx_i + dx_v / Z0) - dG * w_plus_bar)) := by
          rw [zero_mul, add_zero, mul_assoc 2 dG w_plus_bar, ← mul_sub 2 _ _]
      _ = 2 * (dt * ((dx_i + dx_v / Z0) - dG * w_plus_bar)) := by
          rw [← mul_assoc dt 2 _, mul_comm dt 2, mul_assoc 2 dt _]
  have h_dec_m : dC * (w_minus_1 - w_minus_0) = dt * ((dx_i - dx_v / Z0) - dG * w_minus_bar) := by
    apply m43_eq_of_mul_left_cancel two_ne_zero
    calc 2 * (dC * (w_minus_1 - w_minus_0))
      _ = 2 * dC * (w_minus_1 - w_minus_0) := (mul_assoc 2 dC _).symm
      _ = dt * (2 * (dx_i - dx_v / Z0) - (0 * w_plus_bar + (2 * dG) * w_minus_bar)) := by
          have hm := h_coup.2.2.2
          rw [hc0, h_sum_g] at hm
          exact hm
      _ = dt * (2 * ((dx_i - dx_v / Z0) - dG * w_minus_bar)) := by
          rw [zero_mul, zero_add, mul_assoc 2 dG w_minus_bar, ← mul_sub 2 _ _]
      _ = 2 * (dt * ((dx_i - dx_v / Z0) - dG * w_minus_bar)) := by
          rw [← mul_assoc dt 2 _, mul_comm dt 2, mul_assoc 2 dt _]
  have h_defect_id :
      ∀ (hdt : (0 : F) < dt) (hgam_nn : (0 : F) ≤ gamma),
        (0 : F) < 2 + dt * gamma ∧
        1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) := by
    intro hdt hgam_nn
    have h_denom_pos : (0 : F) < 2 + dt * gamma :=
      add_pos_of_pos_of_nonneg two_pos (mul_nonneg (le_of_lt hdt) hgam_nn)
    have h_denom_ne : 2 + dt * gamma ≠ 0 := ne_of_gt h_denom_pos
    have h_denom_sq_ne : sq (2 + dt * gamma) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h_denom_ne)
    have h_def : 1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) := by
      show 1 - sq ((2 - dt * gamma) / (2 + dt * gamma)) = _
      calc 1 - sq ((2 - dt * gamma) / (2 + dt * gamma))
        _ = sq (2 + dt * gamma) / sq (2 + dt * gamma) -
              sq (2 - dt * gamma) / sq (2 + dt * gamma) := by
            rw [← m43_div_self h_denom_sq_ne, m43_sq_div _ _ h_denom_ne]
        _ = (sq (2 + dt * gamma) - sq (2 - dt * gamma)) / sq (2 + dt * gamma) :=
            m43_sub_div _ _ _
        _ = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) := by
            rw [m43_polarization_identity 2 (dt * gamma)]
    exact ⟨h_denom_pos, h_def⟩
  have h_cayley :
      dx_i + dx_v / Z0 = 0 → (0 : F) < dt → (0 : F) ≤ gamma →
        (0 : F) < 2 + dt * gamma ∧
        w_plus_1 = ((2 - dt * gamma) / (2 + dt * gamma)) * w_plus_0 ∧
        1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) ∧
        sq lam ≤ 1 := by
    intro h_comov hdt hgam_nn
    have h_dd := h_defect_id hdt hgam_nn
    have h_denom_pos : (0 : F) < 2 + dt * gamma := h_dd.1
    have h_denom_ne : 2 + dt * gamma ≠ 0 := ne_of_gt h_denom_pos
    have hdG_eq : dG = dC * gamma := (mul_div_cancel_left dG hdC_ne).symm
    have h_lin : (2 + dt * gamma) * w_plus_1 = (2 - dt * gamma) * w_plus_0 := by
      have h1 : dC * (2 * (w_plus_1 - w_plus_0)) = -(dC * ((dt * gamma) * (w_plus_1 + w_plus_0))) := by
        calc dC * (2 * (w_plus_1 - w_plus_0))
          _ = 2 * (dC * (w_plus_1 - w_plus_0)) := by
              rw [← mul_assoc dC 2 _, mul_comm dC 2, mul_assoc 2 dC _]
          _ = 2 * (dt * (0 - (dC * gamma) * ((w_plus_1 + w_plus_0) / 2))) := by
              rw [h_dec_p, h_comov, hdG_eq]
          _ = -(2 * (dt * ((dC * gamma) * ((w_plus_1 + w_plus_0) / 2)))) := by
              rw [sub_eq_add_neg 0 _, zero_add, mul_neg dt _, mul_neg 2 _]
          _ = -((dC * (dt * gamma)) * (2 * ((w_plus_1 + w_plus_0) / 2))) := by
              have h_rearr :
                  2 * (dt * ((dC * gamma) * ((w_plus_1 + w_plus_0) / 2))) =
                    (dC * (dt * gamma)) * (2 * ((w_plus_1 + w_plus_0) / 2)) := by
                calc 2 * (dt * ((dC * gamma) * ((w_plus_1 + w_plus_0) / 2)))
                  _ = (dt * (dC * gamma)) * (2 * ((w_plus_1 + w_plus_0) / 2)) := by
                      rw [← mul_assoc dt (dC * gamma) _,
                          ← mul_assoc 2 (dt * (dC * gamma)) _,
                          mul_comm 2 (dt * (dC * gamma)),
                          mul_assoc (dt * (dC * gamma)) 2 _]
                  _ = (dC * (dt * gamma)) * (2 * ((w_plus_1 + w_plus_0) / 2)) := by
                      rw [← mul_assoc dt dC gamma, mul_comm dt dC, mul_assoc dC dt gamma]
              rw [h_rearr]
          _ = -(dC * ((dt * gamma) * (w_plus_1 + w_plus_0))) := by
              rw [mul_div_cancel_left _ two_ne_zero, mul_assoc dC (dt * gamma) _]
      have h2 : 2 * (w_plus_1 - w_plus_0) = -((dt * gamma) * (w_plus_1 + w_plus_0)) := by
        apply m43_eq_of_mul_left_cancel hdC_ne
        rw [h1, mul_neg]
      have h3 : 2 * (w_plus_1 - w_plus_0) + (dt * gamma) * (w_plus_1 + w_plus_0) = 0 := by
        rw [h2, neg_add_cancel]
      have h4 : (2 + dt * gamma) * w_plus_1 - (2 - dt * gamma) * w_plus_0 = 0 := by
        calc (2 + dt * gamma) * w_plus_1 - (2 - dt * gamma) * w_plus_0
          _ = (2 * w_plus_1 + (dt * gamma) * w_plus_1) +
                ((-(2 * w_plus_0)) + (dt * gamma) * w_plus_0) := by
              rw [add_mul, sub_mul, sub_eq_add_neg _ (2 * w_plus_0 - _),
                  sub_eq_add_neg (2 * w_plus_0) _, neg_add, neg_neg]
          _ = (2 * w_plus_1 - 2 * w_plus_0) +
                ((dt * gamma) * w_plus_1 + (dt * gamma) * w_plus_0) := by
              rw [add_add_add_comm, ← sub_eq_add_neg (2 * w_plus_1) (2 * w_plus_0)]
          _ = 2 * (w_plus_1 - w_plus_0) + (dt * gamma) * (w_plus_1 + w_plus_0) := by
              rw [← mul_sub 2 w_plus_1 w_plus_0, ← mul_add (dt * gamma) w_plus_1 w_plus_0]
          _ = 0 := h3
      exact sub_eq_zero_iff.mp h4
    have h_step : w_plus_1 = ((2 - dt * gamma) / (2 + dt * gamma)) * w_plus_0 := by
      apply m43_eq_of_mul_left_cancel h_denom_ne
      rw [h_lin, ← mul_assoc (2 + dt * gamma) _ w_plus_0,
          mul_div_cancel_left (2 - dt * gamma) h_denom_ne]
    have h_passive : sq lam ≤ 1 := by
      apply hyst_sub_nonneg_iff.mp
      rw [h_dd.2]
      have h_num_nn : (0 : F) ≤ 4 * (2 * (dt * gamma)) :=
        mul_nonneg (le_of_lt four_pos)
          (mul_nonneg (le_of_lt two_pos) (mul_nonneg (le_of_lt hdt) hgam_nn))
      exact m43_div_nonneg h_num_nn (sq_pos_of_ne_zero h_denom_ne)
    exact ⟨h_denom_pos, h_step, h_dd.2, h_passive⟩
  have h_strict : (0 : F) < dt → (0 : F) < gamma → sq lam < 1 := by
    intro hdt hgam_pos
    have h_dd := h_defect_id hdt (le_of_lt hgam_pos)
    apply lt_of_sub_pos
    rw [h_dd.2]
    have h_num_pos : (0 : F) < 4 * (2 * (dt * gamma)) :=
      OrderedField.mul_pos four_pos
        (OrderedField.mul_pos two_pos (OrderedField.mul_pos hdt hgam_pos))
    exact div_pos h_num_pos (sq_pos_of_ne_zero (ne_of_gt h_dd.1))
  exact ⟨h_rate, h_dec_p, h_dec_m, h_cayley, h_strict⟩

/-- **Theorem 43.7 (`emergent_heaviside_multimode_shape_preservation`)**:
    **Waveform Multi-Mode Shape & Cross-Ratio Preservation**:
    When a `K`-component pulse `(w_plus_0 : Fin K → F)` evolves under Heaviside's frequency-independent
    Cayley factor `w_plus_1 k = heavisideCayleyFactor dt gamma * w_plus_0 k`:
    1. Every pair of spectral/wavelet components `(j, k)` preserves its exact amplitude cross-ratio
       `w_plus_1 j * w_plus_0 k = w_plus_1 k * w_plus_0 j` (zero dispersion / zero waveform distortion),
    2. Total `L²` pulse energy scales uniformly by `sq (heavisideCayleyFactor dt gamma)`, strictly
       contracting whenever `0 < dt`, `0 < gamma`, and at least one mode `k0` is active (`w_plus_0 k0 ≠ 0`). -/
theorem emergent_heaviside_multimode_shape_preservation
    {K : Nat} (dt gamma : F) (w_plus_0 w_plus_1 : Fin K → F)
    (h_uniform : ∀ k : Fin K, w_plus_1 k = heavisideCayleyFactor dt gamma * w_plus_0 k) :
    let lam := heavisideCayleyFactor dt gamma
    (∀ j k : Fin K, w_plus_1 j * w_plus_0 k = w_plus_1 k * w_plus_0 j) ∧
    finSum K (fun k => sq (w_plus_1 k)) =
      sq lam * finSum K (fun k => sq (w_plus_0 k)) ∧
    ((0 : F) < dt → (0 : F) < gamma →
      ∀ k0 : Fin K, w_plus_0 k0 ≠ 0 →
        finSum K (fun k => sq (w_plus_1 k)) < finSum K (fun k => sq (w_plus_0 k))) := by
  intro lam
  have h_ratio : ∀ j k : Fin K, w_plus_1 j * w_plus_0 k = w_plus_1 k * w_plus_0 j := by
    intro j k
    rw [h_uniform j, h_uniform k]
    calc (lam * w_plus_0 j) * w_plus_0 k
      _ = lam * (w_plus_0 j * w_plus_0 k) := mul_assoc lam _ _
      _ = lam * (w_plus_0 k * w_plus_0 j) := by rw [mul_comm (w_plus_0 j) (w_plus_0 k)]
      _ = (lam * w_plus_0 k) * w_plus_0 j := (mul_assoc lam _ _).symm
  have h_l2 :
      finSum K (fun k => sq (w_plus_1 k)) =
        sq lam * finSum K (fun k => sq (w_plus_0 k)) := by
    rw [mul_finSum]
    apply finSum_congr
    intro k
    exact (congrArg sq (h_uniform k)).trans (m43_sq_mul lam (w_plus_0 k))
  have h_strict :
      (0 : F) < dt → (0 : F) < gamma →
        ∀ k0 : Fin K, w_plus_0 k0 ≠ 0 →
          finSum K (fun k => sq (w_plus_1 k)) < finSum K (fun k => sq (w_plus_0 k)) := by
    intro hdt hgam k0 hk0
    have h_denom_pos : (0 : F) < 2 + dt * gamma :=
      add_pos two_pos (OrderedField.mul_pos hdt hgam)
    have h_denom_ne : 2 + dt * gamma ≠ 0 := ne_of_gt h_denom_pos
    have h_denom_sq_ne : sq (2 + dt * gamma) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h_denom_ne)
    have h_lam_lt : sq lam < 1 := by
      apply lt_of_sub_pos
      have h_def : 1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) := by
        show 1 - sq ((2 - dt * gamma) / (2 + dt * gamma)) = _
        rw [← m43_div_self h_denom_sq_ne, m43_sq_div _ _ h_denom_ne,
            m43_sub_div, m43_polarization_identity 2 (dt * gamma)]
      rw [h_def]
      exact div_pos
        (OrderedField.mul_pos four_pos
          (OrderedField.mul_pos two_pos (OrderedField.mul_pos hdt hgam)))
        (sq_pos_of_ne_zero h_denom_ne)
    have h_sum_pos : (0 : F) < finSum K (fun k => sq (w_plus_0 k)) :=
      finSum_pos_of_pos_at K (fun k => sq (w_plus_0 k))
        (fun k => sq_nonneg (w_plus_0 k)) k0 (sq_pos_of_ne_zero hk0)
    rw [h_l2]
    calc sq lam * finSum K (fun k => sq (w_plus_0 k))
      _ < 1 * finSum K (fun k => sq (w_plus_0 k)) := mul_lt_mul_of_pos_right h_lam_lt h_sum_pos
      _ = finSum K (fun k => sq (w_plus_0 k)) := one_mul _
  exact ⟨h_ratio, h_l2, h_strict⟩

/-- **Theorem 43.8 (`emergent_heaviside_minimizes_spatial_wave_attenuation`)**:
    **Emergent Global AM-GM Minimum of Spatial Wave Attenuation at Heaviside's Condition**:
    For fixed cable losses `(0 < dR, 0 < dG)` and ANY adjustable surge impedance `0 < Z0`,
    the spatial wave attenuation constant `alpha_spatial(Z0) = dR / (2 * Z0) + (dG * Z0) / 2`
    satisfies:
    1. **Exact AM-GM Square-Completion Identity**:
       `sq (spatialWaveAtten dR dG Z0) - dR * dG = sq (dR / (2 * Z0) - (dG * Z0) / 2)`,
    2. **Universal Lower Bound**: `0 < spatialWaveAtten dR dG Z0` and
       `dR * dG ≤ sq (spatialWaveAtten dR dG Z0)`,
    3. **Unique Global Minimum iff Heaviside's Condition Holds**:
       `sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ sq Z0 = dR / dG`
       (and for `dL = sq Z0 * dC` with `0 < dC`, `sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ dR * dC = dL * dG`),
    4. **Strict Global Optimality**: If `0 < Z_opt` satisfies Heaviside's balance `sq Z_opt = dR / dG`,
       then `spatialWaveAtten dR dG Z_opt = dG * Z_opt`, `spatialWaveAtten dR dG Z_opt ≤ spatialWaveAtten dR dG Z0`,
       and `spatialWaveAtten dR dG Z_opt < spatialWaveAtten dR dG Z0` strictly whenever `Z0 ≠ Z_opt`. -/
theorem emergent_heaviside_minimizes_spatial_wave_attenuation
    {dR dG Z0 : F}
    (hdR : (0 : F) < dR)
    (hdG : (0 : F) < dG)
    (hZ0 : (0 : F) < Z0) :
    sq (spatialWaveAtten dR dG Z0) - dR * dG =
      sq (dR / (2 * Z0) - (dG * Z0) / 2) ∧
    (0 : F) < spatialWaveAtten dR dG Z0 ∧
    dR * dG ≤ sq (spatialWaveAtten dR dG Z0) ∧
    (sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ sq Z0 = dR / dG) ∧
    (∀ dL dC : F, (0 : F) < dC → dL = sq Z0 * dC →
      (sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ dR * dC = dL * dG)) ∧
    (∀ Z_opt : F, (0 : F) < Z_opt → sq Z_opt = dR / dG →
      spatialWaveAtten dR dG Z_opt = dG * Z_opt ∧
      spatialWaveAtten dR dG Z_opt ≤ spatialWaveAtten dR dG Z0 ∧
      (Z0 ≠ Z_opt → spatialWaveAtten dR dG Z_opt < spatialWaveAtten dR dG Z0)) := by
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hdG_ne : dG ≠ 0 := ne_of_gt hdG
  have h2Z0_pos : (0 : F) < 2 * Z0 := OrderedField.mul_pos two_pos hZ0
  have h2Z0_ne : 2 * Z0 ≠ 0 := ne_of_gt h2Z0_pos
  have h_amgm_id :
      ∀ Z : F, Z ≠ 0 →
        sq (spatialWaveAtten dR dG Z) - dR * dG =
          sq (dR / (2 * Z) - (dG * Z) / 2) := by
    intro Z hZ
    have h2Z : 2 * Z ≠ 0 := mul_ne_zero two_ne_zero hZ
    let a := dR / (2 * Z)
    let b := (dG * Z) / 2
    have h4ab : 4 * (a * b) = dR * dG := by
      calc 4 * (a * b)
        _ = (2 * 2) * (a * b) := by rw [← m43_two_mul_two]
        _ = (2 * a) * (2 * b) := mul_mul_mul_comm 2 2 a b
        _ = (2 * (dR / (2 * Z))) * (dG * Z) := by
            show (2 * (dR / (2 * Z))) * (2 * ((dG * Z) / 2)) = _
            rw [mul_div_cancel_left (dG * Z) two_ne_zero]
        _ = (2 * (dR / (2 * Z))) * (Z * dG) := by rw [mul_comm dG Z]
        _ = (2 * Z) * ((dR / (2 * Z)) * dG) := mul_mul_mul_comm 2 (dR / (2 * Z)) Z dG
        _ = ((2 * Z) * (dR / (2 * Z))) * dG := (mul_assoc (2 * Z) _ dG).symm
        _ = dR * dG := by rw [mul_div_cancel_left dR h2Z]
    have h_pol : sq (a + b) - sq (a - b) = dR * dG :=
      (m43_polarization_identity a b).trans h4ab
    show sq (a + b) - dR * dG = sq (a - b)
    calc sq (a + b) - dR * dG
      _ = sq (a + b) - (sq (a + b) - sq (a - b)) := by rw [← h_pol]
      _ = (sq (a + b) + (-sq (a + b))) + sq (a - b) := by
          rw [sub_eq_add_neg (sq (a + b)) _, sub_eq_add_neg (sq (a + b)) (sq (a - b)),
              neg_add, neg_neg, ← add_assoc]
      _ = sq (a - b) := by rw [add_neg_cancel, zero_add]
  have h_gap := h_amgm_id Z0 hZ0_ne
  have h_pos : (0 : F) < spatialWaveAtten dR dG Z0 :=
    add_pos (div_pos hdR h2Z0_pos) (div_pos (OrderedField.mul_pos hdG hZ0) two_pos)
  have h_lb : dR * dG ≤ sq (spatialWaveAtten dR dG Z0) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_gap]
    exact sq_nonneg _
  have h_eq_iff : sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ sq Z0 = dR / dG := by
    constructor
    · intro h_eq
      have h_sq0 : sq (dR / (2 * Z0) - (dG * Z0) / 2) = 0 := by
        rw [← h_gap, h_eq, sub_self]
      have h_ab : dR / (2 * Z0) = (dG * Z0) / 2 :=
        sub_eq_zero_iff.mp (m43_sq_eq_zero_iff.mp h_sq0)
      have h_cross : dR * 2 = (2 * Z0) * (dG * Z0) :=
        (m43_div_eq_div_iff h2Z0_ne two_ne_zero).mp h_ab
      have h_rearr : (2 * Z0) * (dG * Z0) = (dG * sq Z0) * 2 := by
        unfold sq
        calc (2 * Z0) * (dG * Z0)
          _ = (2 * dG) * (Z0 * Z0) := mul_mul_mul_comm 2 Z0 dG Z0
          _ = 2 * (dG * (Z0 * Z0)) := mul_assoc 2 dG (Z0 * Z0)
          _ = (dG * (Z0 * Z0)) * 2 := mul_comm 2 _
      rw [h_rearr] at h_cross
      have hdR_eq : dR = dG * sq Z0 := eq_of_mul_right_cancel two_ne_zero h_cross
      exact (eq_div_iff_mul_eq hdG_ne).mpr hdR_eq.symm
    · intro h_zsq
      have hdR_eq : dG * sq Z0 = dR := (eq_div_iff_mul_eq hdG_ne).mp h_zsq
      have h_cross : dR * 2 = (2 * Z0) * (dG * Z0) := by
        unfold sq at hdR_eq
        calc dR * 2
          _ = (dG * (Z0 * Z0)) * 2 := by rw [← hdR_eq]
          _ = 2 * (dG * (Z0 * Z0)) := mul_comm _ 2
          _ = (2 * dG) * (Z0 * Z0) := (mul_assoc 2 dG (Z0 * Z0)).symm
          _ = (2 * Z0) * (dG * Z0) := mul_mul_mul_comm 2 dG Z0 Z0
      have h_ab : dR / (2 * Z0) = (dG * Z0) / 2 :=
        (m43_div_eq_div_iff h2Z0_ne two_ne_zero).mpr h_cross
      apply sub_eq_zero_iff.mp
      rw [h_gap, h_ab, sub_self]
      exact m43_sq_eq_zero_iff.mpr rfl
  have h_cell_iff :
      ∀ dL dC : F, (0 : F) < dC → dL = sq Z0 * dC →
        (sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ dR * dC = dL * dG) := by
    intro dL dC hdC hdL
    have h_heav_eqv := (emergent_heaviside_zero_backscatter_iff dR dG hZ0 hdC hdL).2.2.1
    constructor
    · intro h_min
      have h_zsq : sq Z0 = dR / dG := h_eq_iff.mp h_min
      have hdR_sq : dR = sq Z0 * dG := by
        rw [mul_comm (sq Z0) dG]
        exact ((eq_div_iff_mul_eq hdG_ne).mp h_zsq).symm
      exact h_heav_eqv.mpr hdR_sq
    · intro h_heav
      have hdR_sq : dR = sq Z0 * dG := h_heav_eqv.mp h_heav
      have h_zsq : sq Z0 = dR / dG := by
        apply (eq_div_iff_mul_eq hdG_ne).mpr
        rw [mul_comm dG (sq Z0)]
        exact hdR_sq.symm
      exact h_eq_iff.mpr h_zsq
  have h_opt :
      ∀ Z_opt : F, (0 : F) < Z_opt → sq Z_opt = dR / dG →
        spatialWaveAtten dR dG Z_opt = dG * Z_opt ∧
        spatialWaveAtten dR dG Z_opt ≤ spatialWaveAtten dR dG Z0 ∧
        (Z0 ≠ Z_opt → spatialWaveAtten dR dG Z_opt < spatialWaveAtten dR dG Z0) := by
    intro Z_opt hZ_opt hZ_opt_sq
    have h2Z_opt_pos : (0 : F) < 2 * Z_opt := OrderedField.mul_pos two_pos hZ_opt
    have h2Z_opt_ne : 2 * Z_opt ≠ 0 := ne_of_gt h2Z_opt_pos
    have hdR_opt : dR = dG * sq Z_opt := ((eq_div_iff_mul_eq hdG_ne).mp hZ_opt_sq).symm
    have h_opt_val : spatialWaveAtten dR dG Z_opt = dG * Z_opt := by
      unfold spatialWaveAtten
      have h_first : dR / (2 * Z_opt) = (dG * Z_opt) / 2 := by
        apply (m43_div_eq_div_iff h2Z_opt_ne two_ne_zero).mpr
        rw [hdR_opt]
        unfold sq
        calc (dG * (Z_opt * Z_opt)) * 2
          _ = 2 * (dG * (Z_opt * Z_opt)) := mul_comm _ 2
          _ = (2 * dG) * (Z_opt * Z_opt) := (mul_assoc 2 dG _).symm
          _ = (2 * Z_opt) * (dG * Z_opt) := mul_mul_mul_comm 2 dG Z_opt Z_opt
      rw [h_first, m43_add_div, ← m43_two_mul (dG * Z_opt), mul_comm 2 (dG * Z_opt),
          mul_div_cancel_right (dG * Z_opt) two_ne_zero]
    have h_opt_pos : (0 : F) < spatialWaveAtten dR dG Z_opt := by
      rw [h_opt_val]
      exact OrderedField.mul_pos hdG hZ_opt
    have h_opt_sq : sq (spatialWaveAtten dR dG Z_opt) = dR * dG := by
      rw [h_opt_val, m43_sq_mul dG Z_opt]
      calc sq dG * sq Z_opt
        _ = (dG * dG) * sq Z_opt := rfl
        _ = dG * (dG * sq Z_opt) := mul_assoc dG dG (sq Z_opt)
        _ = dG * dR := by rw [← hdR_opt]
        _ = dR * dG := mul_comm dG dR
    have h_le : spatialWaveAtten dR dG Z_opt ≤ spatialWaveAtten dR dG Z0 := by
      apply m43_pos_le_of_sq_le h_opt_pos h_pos
      rw [h_opt_sq]
      exact h_lb
    have h_strict_ne : Z0 ≠ Z_opt → spatialWaveAtten dR dG Z_opt < spatialWaveAtten dR dG Z0 := by
      intro hne
      apply m43_pos_lt_of_sq_lt h_opt_pos h_pos
      rw [h_opt_sq]
      cases (le_iff_lt_or_eq (dR * dG) (sq (spatialWaveAtten dR dG Z0))).mp h_lb with
      | inl hlt => exact hlt
      | inr heq =>
        have hz_eq : sq Z0 = sq Z_opt := (h_eq_iff.mp heq.symm).trans hZ_opt_sq.symm
        exact False.elim (hne (m43_pos_eq_of_sq_eq hZ0 hZ_opt hz_eq))
    exact ⟨h_opt_val, h_le, h_strict_ne⟩
  exact ⟨h_gap, h_pos, h_lb, h_eq_iff, h_cell_iff, h_opt⟩

/-- **Theorem 43.9 (`emergent_pupin_inductive_loading_reduces_attenuation`)**:
    **Pupin (1899) Inductive-Loading Attenuation Reduction Theorem**:
    For a resistance-dominated copper cable (`0 < dR`, `0 < dG`, `0 < dL`, `0 < dC`, and
    `dL * dG < dR * dC`, i.e. `dG / dC < dR / dL`), adding the lossless Pupin loading coil
    `L_pupin = pupinLoadingInductance dR dG dL dC = (dR * dC - dL * dG) / dG` (`dL_new := dL + L_pupin`,
    keeping `dR, dG, dC` fixed):
    1. `0 < L_pupin` and `dL < dL_new`,
    2. Restores Oliver Heaviside's 1887 Distortionless Condition `dR * dC = dL_new * dG`
       (`dR / dL_new = dG / dC`),
    3. Strictly increases squared surge impedance: `dL / dC < dL_new / dC` with `dL_new / dC = dR / dG`,
    4. For initial surge impedance `0 < Z0_old` (`dL = sq Z0_old * dC`) and loaded surge impedance
       `0 < Z0_new` (`dL_new = sq Z0_new * dC`), initial attenuation is series-resistance dominated
       (`(dG * Z0_old) / 2 < dR / (2 * Z0_old)`), `Z0_old < Z0_new`, and Pupin inductive loading
       **strictly reduces spatial wave attenuation** (`spatialWaveAtten dR dG Z0_new < spatialWaveAtten dR dG Z0_old`)
       down to its AM-GM global minimum `sq (spatialWaveAtten dR dG Z0_new) = dR * dG`! -/
theorem emergent_pupin_inductive_loading_reduces_attenuation
    {dR dG dL dC Z0_old Z0_new : F}
    (hdR : (0 : F) < dR)
    (hdG : (0 : F) < dG)
    (_hdL : (0 : F) < dL)
    (hdC : (0 : F) < dC)
    (h_resistive : dL * dG < dR * dC)
    (hZ_old_pos : (0 : F) < Z0_old)
    (hZ_old_sq : dL = sq Z0_old * dC)
    (hZ_new_pos : (0 : F) < Z0_new)
    (hZ_new_sq : dL + pupinLoadingInductance dR dG dL dC = sq Z0_new * dC) :
    let L_pupin := pupinLoadingInductance dR dG dL dC
    let dL_new := dL + L_pupin
    (0 : F) < L_pupin ∧
    dR * dC = dL_new * dG ∧
    dR / dL_new = dG / dC ∧
    dL / dC < dL_new / dC ∧
    dL_new / dC = dR / dG ∧
    Z0_old < Z0_new ∧
    (dG * Z0_old) / 2 < dR / (2 * Z0_old) ∧
    sq (spatialWaveAtten dR dG Z0_new) = dR * dG ∧
    spatialWaveAtten dR dG Z0_new < spatialWaveAtten dR dG Z0_old := by
  intro L_pupin dL_new
  have hdG_ne : dG ≠ 0 := ne_of_gt hdG
  have hdC_ne : dC ≠ 0 := ne_of_gt hdC
  have hL_pos : (0 : F) < L_pupin :=
    div_pos (sub_pos_of_lt h_resistive) hdG
  have h_heav_new : dR * dC = dL_new * dG := by
    show dR * dC = (dL + (dR * dC - dL * dG) / dG) * dG
    calc dR * dC
      _ = (dR * dC - dL * dG) + dL * dG := (sub_add_cancel (dR * dC) (dL * dG)).symm
      _ = dL * dG + ((dR * dC - dL * dG) / dG) * dG := by
          rw [add_comm _ (dL * dG), div_mul_cancel _ hdG_ne]
      _ = (dL + (dR * dC - dL * dG) / dG) * dG := (add_mul dL _ dG).symm
  have hdL_lt : dL < dL_new := by
    apply lt_of_sub_pos
    show (0 : F) < (dL + L_pupin) - dL
    rw [add_comm dL L_pupin, add_sub_cancel]
    exact hL_pos
  have h_rate_new : dR / dL_new = dG / dC :=
    (emergent_heaviside_zero_backscatter_iff dR dG hZ_new_pos hdC hZ_new_sq).2.1.mp h_heav_new
  have h_imp_lt : dL / dC < dL_new / dC := by
    rw [div_eq_mul_inv dL dC, div_eq_mul_inv dL_new dC]
    exact mul_lt_mul_of_pos_right hdL_lt (inv_pos hdC)
  have h_imp_eq : dL_new / dC = dR / dG := by
    apply (m43_div_eq_div_iff hdC_ne hdG_ne).mpr
    calc dL_new * dG
      _ = dR * dC := h_heav_new.symm
      _ = dC * dR := mul_comm dR dC
  have h_sq_old : sq Z0_old = dL / dC := by
    rw [hZ_old_sq, mul_div_cancel_right (sq Z0_old) hdC_ne]
  have h_sq_new : sq Z0_new = dL_new / dC := by
    show sq Z0_new = (dL + pupinLoadingInductance dR dG dL dC) / dC
    rw [hZ_new_sq, mul_div_cancel_right (sq Z0_new) hdC_ne]
  have h_sq_lt : sq Z0_old < sq Z0_new := by
    rw [h_sq_old, h_sq_new]
    exact h_imp_lt
  have hZ_lt : Z0_old < Z0_new :=
    m43_pos_lt_of_sq_lt hZ_old_pos hZ_new_pos h_sq_lt
  have h_series_dom : (dG * Z0_old) / 2 < dR / (2 * Z0_old) := by
    have h_znew_rg : sq Z0_new = dR / dG := h_sq_new.trans h_imp_eq
    have h_old_lt_rg : sq Z0_old < dR / dG := by
      rw [← h_znew_rg]
      exact h_sq_lt
    have h_g_sq : dG * sq Z0_old < dR := by
      calc dG * sq Z0_old
        _ < dG * (dR / dG) := mul_lt_mul_of_pos_left h_old_lt_rg hdG
        _ = dR := mul_div_cancel_left dR hdG_ne
    have h_inv_2z : (0 : F) < inv (2 * Z0_old) :=
      inv_pos (OrderedField.mul_pos two_pos hZ_old_pos)
    calc (dG * Z0_old) / 2
      _ = (dG * sq Z0_old) * inv (2 * Z0_old) := by
          unfold sq
          rw [← div_eq_mul_inv]
          apply (m43_div_eq_div_iff two_ne_zero (ne_of_gt (OrderedField.mul_pos two_pos hZ_old_pos))).mpr
          calc (dG * Z0_old) * (2 * Z0_old)
            _ = (dG * 2) * (Z0_old * Z0_old) := mul_mul_mul_comm dG Z0_old 2 Z0_old
            _ = (2 * dG) * (Z0_old * Z0_old) := by rw [mul_comm dG 2]
            _ = 2 * (dG * (Z0_old * Z0_old)) := mul_assoc 2 dG _
      _ < dR * inv (2 * Z0_old) := mul_lt_mul_of_pos_right h_g_sq h_inv_2z
      _ = dR / (2 * Z0_old) := (div_eq_mul_inv dR (2 * Z0_old)).symm
  have h_min :=
    emergent_heaviside_minimizes_spatial_wave_attenuation
      (dR := dR) (dG := dG) hdR hdG hZ_old_pos
  have h_znew_rg : sq Z0_new = dR / dG := h_sq_new.trans h_imp_eq
  have h_new_min :=
    emergent_heaviside_minimizes_spatial_wave_attenuation
      (dR := dR) (dG := dG) hdR hdG hZ_new_pos
  have h_atten_sq_new : sq (spatialWaveAtten dR dG Z0_new) = dR * dG :=
    h_new_min.2.2.2.1.mpr h_znew_rg
  have hZ_ne : Z0_old ≠ Z0_new := fun heq => OrderedField.lt_irrefl Z0_old (heq ▸ hZ_lt)
  have h_atten_lt : spatialWaveAtten dR dG Z0_new < spatialWaveAtten dR dG Z0_old :=
    (h_min.2.2.2.2.2 Z0_new hZ_new_pos h_znew_rg).2.2 hZ_ne
  exact ⟨hL_pos, h_heav_new, h_rate_new, h_imp_lt, h_imp_eq,
         hZ_lt, h_series_dom, h_atten_sq_new, h_atten_lt⟩

/-- **Theorem 43.10 (`emergent_pupin_monotone_loading_regime_dichotomy`)**:
    **Rational (`√`-Free) Monotone Pupin Loading Dichotomy Across Under-Loaded & Over-Loaded Regimes**:
    For ANY two positive surge impedances `0 < Z1 < Z2` and losses `0 < dR`, `0 < dG` over an
    arbitrary `OrderedField F` (without assuming `dR / dG` has a square root in `F`!):
    1. **Exact Bilinear Attenuation-Difference Factorization**:
       `spatialWaveAtten dR dG Z1 - spatialWaveAtten dR dG Z2 = ((Z2 - Z1) * (dR - dG * (Z1 * Z2))) / (2 * (Z1 * Z2))`,
    2. **Under-Loaded / Critical Pupin Improvement (`sq Z2 ≤ dR / dG`)**:
       Every inductive loading increment `Z1 < Z2` up to and including Heaviside's balance strictly
       decreases spatial attenuation: `spatialWaveAtten dR dG Z2 < spatialWaveAtten dR dG Z1`,
    3. **Over-Loaded Dielectric-Leakage Penalty (`dR / dG ≤ sq Z1`)**:
       Every inductive increment `Z1 < Z2` past Heaviside's balance strictly increases spatial
       attenuation: `spatialWaveAtten dR dG Z1 < spatialWaveAtten dR dG Z2`. -/
theorem emergent_pupin_monotone_loading_regime_dichotomy
    {dR dG Z1 Z2 : F}
    (_hdR : (0 : F) < dR)
    (hdG : (0 : F) < dG)
    (hZ1 : (0 : F) < Z1)
    (hZ2 : (0 : F) < Z2) :
    spatialWaveAtten dR dG Z1 - spatialWaveAtten dR dG Z2 =
      ((Z2 - Z1) * (dR - dG * (Z1 * Z2))) / (2 * (Z1 * Z2)) ∧
    (Z1 < Z2 → sq Z2 ≤ dR / dG →
      spatialWaveAtten dR dG Z2 < spatialWaveAtten dR dG Z1) ∧
    (Z1 < Z2 → dR / dG ≤ sq Z1 →
      spatialWaveAtten dR dG Z1 < spatialWaveAtten dR dG Z2) := by
  have hdG_ne : dG ≠ 0 := ne_of_gt hdG
  have hZ12_pos : (0 : F) < Z1 * Z2 := OrderedField.mul_pos hZ1 hZ2
  have h2Z12_pos : (0 : F) < 2 * (Z1 * Z2) := OrderedField.mul_pos two_pos hZ12_pos
  have h2Z12_ne : 2 * (Z1 * Z2) ≠ 0 := ne_of_gt h2Z12_pos
  have h2Z1_ne : 2 * Z1 ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hZ1)
  have h2Z2_ne : 2 * Z2 ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hZ2)
  have h_diff_id :
      spatialWaveAtten dR dG Z1 - spatialWaveAtten dR dG Z2 =
        ((Z2 - Z1) * (dR - dG * (Z1 * Z2))) / (2 * (Z1 * Z2)) := by
    apply (eq_div_iff_mul_eq h2Z12_ne).mpr
    unfold spatialWaveAtten
    have ht1 : (2 * (Z1 * Z2)) * (dR / (2 * Z1)) = dR * Z2 := by
      calc (2 * (Z1 * Z2)) * (dR / (2 * Z1))
        _ = (Z2 * (2 * Z1)) * (dR / (2 * Z1)) := by
            rw [← mul_assoc 2 Z1 Z2, mul_comm (2 * Z1) Z2]
        _ = Z2 * ((2 * Z1) * (dR / (2 * Z1))) := mul_assoc Z2 (2 * Z1) _
        _ = Z2 * dR := by rw [mul_div_cancel_left dR h2Z1_ne]
        _ = dR * Z2 := mul_comm Z2 dR
    have ht2 : (2 * (Z1 * Z2)) * ((dG * Z1) / 2) = (dG * (Z1 * Z2)) * Z1 := by
      calc (2 * (Z1 * Z2)) * ((dG * Z1) / 2)
        _ = ((Z1 * Z2) * 2) * ((dG * Z1) / 2) := by rw [mul_comm 2 (Z1 * Z2)]
        _ = (Z1 * Z2) * (2 * ((dG * Z1) / 2)) := mul_assoc (Z1 * Z2) 2 _
        _ = (Z1 * Z2) * (dG * Z1) := by rw [mul_div_cancel_left (dG * Z1) two_ne_zero]
        _ = (dG * (Z1 * Z2)) * Z1 := by
            rw [← mul_assoc (Z1 * Z2) dG Z1, mul_comm (Z1 * Z2) dG]
    have ht3 : (2 * (Z1 * Z2)) * (dR / (2 * Z2)) = dR * Z1 := by
      calc (2 * (Z1 * Z2)) * (dR / (2 * Z2))
        _ = (Z1 * (2 * Z2)) * (dR / (2 * Z2)) := by
            rw [mul_comm Z1 Z2, ← mul_assoc 2 Z2 Z1, mul_comm (2 * Z2) Z1]
        _ = Z1 * ((2 * Z2) * (dR / (2 * Z2))) := mul_assoc Z1 (2 * Z2) _
        _ = Z1 * dR := by rw [mul_div_cancel_left dR h2Z2_ne]
        _ = dR * Z1 := mul_comm Z1 dR
    have ht4 : (2 * (Z1 * Z2)) * ((dG * Z2) / 2) = (dG * (Z1 * Z2)) * Z2 := by
      calc (2 * (Z1 * Z2)) * ((dG * Z2) / 2)
        _ = ((Z1 * Z2) * 2) * ((dG * Z2) / 2) := by rw [mul_comm 2 (Z1 * Z2)]
        _ = (Z1 * Z2) * (2 * ((dG * Z2) / 2)) := mul_assoc (Z1 * Z2) 2 _
        _ = (Z1 * Z2) * (dG * Z2) := by rw [mul_div_cancel_left (dG * Z2) two_ne_zero]
        _ = (dG * (Z1 * Z2)) * Z2 := by
            rw [← mul_assoc (Z1 * Z2) dG Z2, mul_comm (Z1 * Z2) dG]
    let M := dG * (Z1 * Z2)
    calc (2 * (Z1 * Z2)) * ((dR / (2 * Z1) + (dG * Z1) / 2) - (dR / (2 * Z2) + (dG * Z2) / 2))
      _ = (dR * Z2 + M * Z1) - (dR * Z1 + M * Z2) := by
          rw [mul_sub, mul_add, mul_add, ht1, ht2, ht3, ht4]
      _ = (dR * Z2 - dR * Z1) + (M * Z1 - M * Z2) :=
          (sub_add_sub_comm (dR * Z2) (dR * Z1) (M * Z1) (M * Z2)).symm
      _ = (dR * Z2 - dR * Z1) - (M * Z2 - M * Z1) := by
          rw [← neg_sub (M * Z2) (M * Z1), ← sub_eq_add_neg]
      _ = dR * (Z2 - Z1) - M * (Z2 - Z1) := by
          rw [← mul_sub dR Z2 Z1, ← mul_sub M Z2 Z1]
      _ = (Z2 - Z1) * (dR - M) := by
          rw [← sub_mul dR M (Z2 - Z1), mul_comm (dR - M) (Z2 - Z1)]
  have h_under :
      Z1 < Z2 → sq Z2 ≤ dR / dG →
        spatialWaveAtten dR dG Z2 < spatialWaveAtten dR dG Z1 := by
    intro hlt h_z2_le
    apply lt_of_sub_pos
    rw [h_diff_id]
    have h_prod_lt : Z1 * Z2 < dR / dG :=
      m43_lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hZ2) h_z2_le
    have h_g_lt : dG * (Z1 * Z2) < dR := by
      calc dG * (Z1 * Z2)
        _ < dG * (dR / dG) := mul_lt_mul_of_pos_left h_prod_lt hdG
        _ = dR := mul_div_cancel_left dR hdG_ne
    exact div_pos
      (OrderedField.mul_pos (sub_pos_of_lt hlt) (sub_pos_of_lt h_g_lt))
      h2Z12_pos
  have h_over :
      Z1 < Z2 → dR / dG ≤ sq Z1 →
        spatialWaveAtten dR dG Z1 < spatialWaveAtten dR dG Z2 := by
    intro hlt h_z1_ge
    apply lt_of_sub_pos
    have h_rev :
        spatialWaveAtten dR dG Z2 - spatialWaveAtten dR dG Z1 =
          ((Z2 - Z1) * (dG * (Z1 * Z2) - dR)) / (2 * (Z1 * Z2)) := by
      calc spatialWaveAtten dR dG Z2 - spatialWaveAtten dR dG Z1
        _ = -(spatialWaveAtten dR dG Z1 - spatialWaveAtten dR dG Z2) := (neg_sub _ _).symm
        _ = -(((Z2 - Z1) * (dR - dG * (Z1 * Z2))) / (2 * (Z1 * Z2))) := by rw [h_diff_id]
        _ = ((Z2 - Z1) * (-(dR - dG * (Z1 * Z2)))) / (2 * (Z1 * Z2)) := by
            rw [div_eq_mul_inv, ← neg_mul, ← mul_neg (Z2 - Z1) _, ← div_eq_mul_inv]
        _ = ((Z2 - Z1) * (dG * (Z1 * Z2) - dR)) / (2 * (Z1 * Z2)) := by rw [neg_sub]
    rw [h_rev]
    have h_prod_gt : dR / dG < Z1 * Z2 :=
      m43_lt_of_le_of_lt h_z1_ge (mul_lt_mul_of_pos_left hlt hZ1)
    have h_g_gt : dR < dG * (Z1 * Z2) := by
      calc dR
        _ = dG * (dR / dG) := (mul_div_cancel_left dR hdG_ne).symm
        _ < dG * (Z1 * Z2) := mul_lt_mul_of_pos_left h_prod_gt hdG
    exact div_pos
      (OrderedField.mul_pos (sub_pos_of_lt hlt) (sub_pos_of_lt h_g_gt))
      h2Z12_pos
  exact ⟨h_diff_id, h_under, h_over⟩

end HeavisideDistortionlessWaveguideModule
