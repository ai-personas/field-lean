/-! ## Module 52: Firmware-Free Electro-Thermal Foldback Solid-State Breaker (`eFuse`) & Unconditional Hard SOA Temperature Ceiling (`IntrinsicPTCNTCSelfProtectingSolidStateBreakerModule`) -/

section IntrinsicPTCNTCSelfProtectingSolidStateBreakerModule

variable {F : Type u} [OrderedField F]

/-! ### 52.0 Ordered-Field Rational, Polynomial & Inequality Helpers (`m52_...`) -/

theorem m52_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq =>
    rw [heq]
    exact hbc

theorem m52_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq =>
    rw [← heq]
    exact hab

theorem m52_add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

theorem m52_sub_lt_sub_right {a b : F} (h : a < b) (c : F) : a - c < b - c := by
  rw [sub_eq_add_neg a c, sub_eq_add_neg b c]
  exact m52_add_lt_add_right h (-c)

theorem m52_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  OrderedField.lt_trans (m52_add_lt_add_right hab c) (OrderedField.add_lt_add_left hcd b)

theorem m52_add_lt_add_of_lt_of_le {a b c d : F} (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  cases (le_iff_lt_or_eq c d).mp hcd with
  | inl hlt => exact m52_add_lt_add hab hlt
  | inr heq =>
    rw [heq]
    exact m52_add_lt_add_right hab d

theorem m52_add_lt_add_of_le_of_lt {a b c d : F} (hab : a ≤ b) (hcd : c < d) : a + c < b + d := by
  rw [add_comm a c, add_comm b d]
  exact m52_add_lt_add_of_lt_of_le hcd hab

theorem m52_sub_nonneg_of_le {a b : F} (h : a ≤ b) : (0 : F) ≤ b - a :=
  hyst_sub_nonneg_iff.mpr h

theorem m52_le_of_sub_nonneg {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b :=
  hyst_sub_nonneg_iff.mp h

theorem m52_four_sub_rearrange (a b c d : F) :
    (a - b) - (c - d) = (a - c) + (d - b) := by
  rw [sub_eq_add_neg (a - b) (c - d), neg_sub c d,
      sub_eq_add_neg a b, sub_eq_add_neg d c, add_comm d (-c),
      add_add_add_comm a (-b) (-c) d, add_comm (-b) d,
      ← sub_eq_add_neg a c, ← sub_eq_add_neg d b]

theorem m52_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply m52_le_of_sub_nonneg
  rw [← mul_sub]
  exact mul_nonneg hc (m52_sub_nonneg_of_le hab)

theorem m52_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m52_mul_le_mul_of_nonneg_left hab hc

theorem m52_lt_of_mul_lt_mul_left {a b c : F} (h : c * a < c * b) (hc : (0 : F) < c) :
    a < b := by
  have hinv : (0 : F) < inv c := inv_pos hc
  have hne : c ≠ 0 := ne_of_gt hc
  have hm : inv c * (c * a) < inv c * (c * b) := mul_lt_mul_of_pos_left h hinv
  rw [← mul_assoc (inv c) c a, ← mul_assoc (inv c) c b, inv_mul_cancel hne, one_mul, one_mul] at hm
  exact hm

theorem m52_lt_of_mul_lt_mul_right {a b c : F} (h : a * c < b * c) (hc : (0 : F) < c) :
    a < b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact m52_lt_of_mul_lt_mul_left h hc

theorem m52_le_of_mul_le_mul_left {a b c : F} (h : c * a ≤ c * b) (hc : (0 : F) < c) :
    a ≤ b := by
  have hinv : (0 : F) ≤ inv c := le_of_lt (inv_pos hc)
  have hne : c ≠ 0 := ne_of_gt hc
  have hm : inv c * (c * a) ≤ inv c * (c * b) := m52_mul_le_mul_of_nonneg_left h hinv
  rw [← mul_assoc (inv c) c a, ← mul_assoc (inv c) c b, inv_mul_cancel hne, one_mul, one_mul] at hm
  exact hm

theorem m52_le_of_mul_le_mul_right {a b c : F} (h : a * c ≤ b * c) (hc : (0 : F) < c) :
    a ≤ b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact m52_le_of_mul_le_mul_left h hc

theorem m52_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, mul_comm b k]
  exact h

theorem m52_zero_div (b : F) : (0 : F) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

theorem m52_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

theorem m52_div_one (a : F) : a / (1 : F) = a := by
  have h1 : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  calc a / (1 : F)
    _ = (a * 1) / 1 := by rw [mul_one]
    _ = a := mul_div_cancel_right a h1

theorem m52_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem m52_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

theorem m52_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

theorem m52_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]

theorem m52_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv b) c, ← mul_assoc]

theorem m52_div_lt_iff_of_pos {a b c : F} (hb : (0 : F) < b) :
    a / b < c ↔ a < c * b := by
  have hne : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a hne] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [← div_eq_mul_inv a b, ← div_eq_mul_inv (c * b) b, mul_div_cancel_right c hne] at hm
    exact hm

theorem m52_lt_div_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a < b / c ↔ a * c < b := by
  have hne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b hne] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← div_eq_mul_inv (a * c) c, mul_div_cancel_right a hne, ← div_eq_mul_inv b c] at hm
    exact hm

theorem m52_div_le_iff_of_pos {a b c : F} (hb : (0 : F) < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  have hne : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hm := m52_mul_le_mul_of_nonneg_right h (le_of_lt hb)
    rw [div_mul_cancel a hne] at hm
    exact hm
  · intro h
    have hm := m52_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
    rw [← div_eq_mul_inv a b, ← div_eq_mul_inv (c * b) b, mul_div_cancel_right c hne] at hm
    exact hm

theorem m52_le_div_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := m52_mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel b hne] at hm
    exact hm
  · intro h
    have hm := m52_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [← div_eq_mul_inv (a * c) c, mul_div_cancel_right a hne, ← div_eq_mul_inv b c] at hm
    exact hm

theorem m52_div_eq_div_iff {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 : ((a / b) * b) * d = ((c / d) * b) * d := by rw [h]
    rw [div_mul_cancel a hb] at h1
    have h2 : ((c / d) * b) * d = c * b := by
      calc ((c / d) * b) * d
        _ = (c / d) * (b * d) := mul_assoc (c / d) b d
        _ = (c / d) * (d * b) := by rw [mul_comm b d]
        _ = ((c / d) * d) * b := (mul_assoc (c / d) d b).symm
        _ = c * b := by rw [div_mul_cancel c hd]
    rw [h2] at h1
    exact h1
  · intro h
    have hbd : b * d ≠ 0 := mul_ne_zero hb hd
    apply eq_of_mul_right_cancel hbd
    have h1 : (a / b) * (b * d) = a * d := by
      rw [← mul_assoc (a / b) b d, div_mul_cancel a hb]
    have h2 : (c / d) * (b * d) = c * b := by
      rw [mul_comm b d, ← mul_assoc (c / d) d b, div_mul_cancel c hd]
    rw [h1, h2]
    exact h

theorem m52_mul_div_mul_right (a b : F) {c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  apply (m52_div_eq_div_iff (mul_ne_zero hb hc) hb).mpr
  calc (a * c) * b
    _ = a * (c * b) := mul_assoc a c b
    _ = a * (b * c) := by rw [mul_comm c b]

theorem m52_div_mul_div_comm (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply eq_of_mul_right_cancel hbd
  rw [div_mul_cancel (a * c) hbd]
  calc ((a / b) * (c / d)) * (b * d)
    _ = ((a / b) * b) * ((c / d) * d) := mul_mul_mul_comm (a / b) (c / d) b d
    _ = a * c := by rw [div_mul_cancel a hb, div_mul_cancel c hd]

theorem m52_div_add_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have h1 : a / b = (a * d) / (b * d) := (m52_mul_div_mul_right a b hb hd).symm
  have h2 : c / d = (c * b) / (b * d) := by
    rw [mul_comm b d]
    exact (m52_mul_div_mul_right c d hd hb).symm
  rw [h1, h2, ← m52_add_div]

theorem m52_div_sub_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have h1 : a / b = (a * d) / (b * d) := (m52_mul_div_mul_right a b hb hd).symm
  have h2 : c / d = (c * b) / (b * d) := by
    rw [mul_comm b d]
    exact (m52_mul_div_mul_right c d hd hb).symm
  rw [h1, h2, ← m52_sub_div]

theorem m52_one_div_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : F) / (a / b) = b / a := by
  have hab : a / b ≠ 0 := by
    intro h0
    have hm : (a / b) * b = 0 * b := by rw [h0]
    rw [div_mul_cancel a hb, zero_mul] at hm
    exact ha hm
  apply (m52_div_eq_div_iff hab ha).mpr
  rw [one_mul, mul_comm b (a / b), div_mul_cancel a hb]

/-- Pure polynomial cross-difference identity for rational foldback conductance monotonicity. -/
theorem m52_poly_conductance_diff (d b u1 u2 : F) :
    (d - u1) * (d + b * u2) - (d - u2) * (d + b * u1) =
      d * ((1 : F) + b) * (u2 - u1) := by
  have hcomm_u : u2 * (b * u1) = u1 * (b * u2) := by
    calc u2 * (b * u1)
      _ = u2 * (u1 * b) := by rw [mul_comm b u1]
      _ = (u2 * u1) * b := (mul_assoc u2 u1 b).symm
      _ = (u1 * u2) * b := by rw [mul_comm u2 u1]
      _ = u1 * (u2 * b) := mul_assoc u1 u2 b
      _ = u1 * (b * u2) := by rw [mul_comm u2 b]
  have e1 : (d - u1) * (d + b * u2) =
      (d * d + d * (b * u2)) - (u1 * d + u1 * (b * u2)) := by
    rw [sub_mul d u1 (d + b * u2), mul_add d d (b * u2), mul_add u1 d (b * u2)]
  have e2 : (d - u2) * (d + b * u1) =
      (d * d + d * (b * u1)) - (u2 * d + u1 * (b * u2)) := by
    rw [sub_mul d u2 (d + b * u1), mul_add d d (b * u1), mul_add u2 d (b * u1), hcomm_u]
  have h1 : (d * d + d * (b * u2)) - (d * d + d * (b * u1)) = (d * b) * (u2 - u1) := by
    rw [sub_eq_add_neg (d * d + _) (d * d + _), neg_add,
        add_add_add_comm (d * d) (d * (b * u2)) (-(d * d)) (-(d * (b * u1))),
        add_neg_cancel (d * d), zero_add, ← sub_eq_add_neg,
        ← mul_assoc d b u2, ← mul_assoc d b u1, ← mul_sub]
  have h2 : (u2 * d + u1 * (b * u2)) - (u1 * d + u1 * (b * u2)) = (d * (1 : F)) * (u2 - u1) := by
    rw [sub_eq_add_neg (u2 * d + _) (u1 * d + _), neg_add,
        add_add_add_comm (u2 * d) _ (-(u1 * d)) _,
        add_neg_cancel (u1 * (b * u2)), add_zero, ← sub_eq_add_neg,
        ← sub_mul u2 u1 d, mul_comm (u2 - u1) d, mul_one d]
  rw [e1, e2, m52_four_sub_rearrange, h1, h2,
      add_comm ((d * b) * (u2 - u1)) ((d * (1 : F)) * (u2 - u1)),
      ← add_mul, ← mul_add]

/-- Pure polynomial cross-difference identity for negative-differential fault current foldback. -/
theorem m52_poly_sq_current_diff (d b x1 x2 : F) :
    (x1 * (d - x1)) * (d + b * x2) - (x2 * (d - x2)) * (d + b * x1) =
      (x2 - x1) * (d * ((x1 + x2) - d) + b * (x1 * x2)) := by
  have p1 : (x1 * (d - x1)) * (d + b * x2) =
      d * (x1 * (d - x1)) + (b * (x1 * x2)) * (d - x1) := by
    rw [mul_add (x1 * (d - x1)) d (b * x2), mul_comm (x1 * (d - x1)) d]
    have hr : (x1 * (d - x1)) * (b * x2) = (b * (x1 * x2)) * (d - x1) := by
      calc (x1 * (d - x1)) * (b * x2)
        _ = (x1 * b) * ((d - x1) * x2) := mul_mul_mul_comm _ _ _ _
        _ = (b * x1) * (x2 * (d - x1)) := by rw [mul_comm x1 b, mul_comm (d - x1) x2]
        _ = ((b * x1) * x2) * (d - x1) := (mul_assoc _ _ _).symm
        _ = (b * (x1 * x2)) * (d - x1) := by rw [mul_assoc b x1 x2]
    rw [hr]
  have p2 : (x2 * (d - x2)) * (d + b * x1) =
      d * (x2 * (d - x2)) + (b * (x1 * x2)) * (d - x2) := by
    rw [mul_add (x2 * (d - x2)) d (b * x1), mul_comm (x2 * (d - x2)) d]
    have hr : (x2 * (d - x2)) * (b * x1) = (b * (x1 * x2)) * (d - x2) := by
      calc (x2 * (d - x2)) * (b * x1)
        _ = (x2 * b) * ((d - x2) * x1) := mul_mul_mul_comm _ _ _ _
        _ = (b * x2) * (x1 * (d - x2)) := by rw [mul_comm x2 b, mul_comm (d - x2) x1]
        _ = ((b * x2) * x1) * (d - x2) := (mul_assoc _ _ _).symm
        _ = (b * (x2 * x1)) * (d - x2) := by rw [mul_assoc b x2 x1]
        _ = (b * (x1 * x2)) * (d - x2) := by rw [mul_comm x2 x1]
    rw [hr]
  have hsq_clean : x2 * x2 - x1 * x1 = (x2 - x1) * (x1 + x2) := by
    calc x2 * x2 - x1 * x1
      _ = (x2 * x2 - x1 * x2) + (x2 * x1 - x1 * x1) := by
          rw [mul_comm x2 x1]
          exact (sub_add_sub_cancel (x2 * x2) (x1 * x2) (x1 * x1)).symm
      _ = (x2 - x1) * x2 + (x2 - x1) * x1 := by rw [← sub_mul, ← sub_mul]
      _ = (x2 - x1) * (x1 + x2) := by rw [← mul_add, add_comm x2 x1]
  have h_part1 : x1 * (d - x1) - x2 * (d - x2) = (x2 - x1) * ((x1 + x2) - d) := by
    calc x1 * (d - x1) - x2 * (d - x2)
      _ = (x1 * d - x1 * x1) - (x2 * d - x2 * x2) := by
          rw [mul_sub x1 d x1, mul_sub x2 d x2]
      _ = (x1 * d - x2 * d) + (x2 * x2 - x1 * x1) := m52_four_sub_rearrange _ _ _ _
      _ = (x2 * x2 - x1 * x1) - (x2 * d - x1 * d) := by
          rw [add_comm (x1 * d - x2 * d) (x2 * x2 - x1 * x1),
              ← neg_sub (x2 * d) (x1 * d), ← sub_eq_add_neg]
      _ = (x2 - x1) * (x1 + x2) - (x2 - x1) * d := by rw [hsq_clean, ← sub_mul]
      _ = (x2 - x1) * ((x1 + x2) - d) := (mul_sub _ _ _).symm
  have h_part2 : (d - x1) - (d - x2) = x2 - x1 := by
    rw [m52_four_sub_rearrange d x1 d x2, sub_self, zero_add]
  rw [p1, p2, ← sub_add_sub_comm, ← mul_sub, ← mul_sub, h_part1, h_part2]
  calc d * ((x2 - x1) * ((x1 + x2) - d)) + (b * (x1 * x2)) * (x2 - x1)
    _ = (x2 - x1) * (d * ((x1 + x2) - d)) + (x2 - x1) * (b * (x1 * x2)) := by
        rw [← mul_assoc d (x2 - x1) _, mul_comm d (x2 - x1), mul_assoc (x2 - x1) d _,
            mul_comm (b * (x1 * x2)) (x2 - x1)]
    _ = (x2 - x1) * (d * ((x1 + x2) - d) + b * (x1 * x2)) := (mul_add _ _ _).symm

/-- Universal constructive domination `x < sq x + 1` over any `OrderedField F`
    (proved via `4 * ((sq x + 1) - x) = sq (2 * x - 1) + 3 > 0`, zero `sqrt` or `DecidableRel`!). -/
theorem m52_lt_sq_add_one (x : F) : x < sq x + 1 := by
  apply lt_of_sub_pos
  have hid : (4 : F) * ((sq x + 1) - x) = sq (2 * x - 1) + 3 := by
    unfold sq
    have h4 : (4 : F) = 2 * 2 := by
      show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
      rw [mul_add, mul_one]
    have h22 : 2 * x + 2 * x = 4 * x := by
      calc 2 * x + 2 * x
        _ = (2 + 2) * x := (add_mul 2 2 x).symm
        _ = 4 * x := rfl
    have h2x1 : (2 * x - 1) * (2 * x - 1) = (4 * (x * x) - 4 * x) + 1 := by
      calc (2 * x - 1) * (2 * x - 1)
        _ = (2 * x - 1) * (2 * x) - (2 * x - 1) * 1 := mul_sub (2 * x - 1) (2 * x) 1
        _ = ((2 * x) * (2 * x) - 1 * (2 * x)) - (2 * x - 1) := by
            rw [sub_mul (2 * x) 1 (2 * x), mul_one (2 * x - 1)]
        _ = (4 * (x * x) - 2 * x) - (2 * x - 1) := by
            rw [mul_mul_mul_comm 2 x 2 x, ← h4, one_mul]
        _ = (4 * (x * x) - 2 * x) + (1 - 2 * x) := by
            rw [sub_eq_add_neg (4 * (x * x) - 2 * x) (2 * x - 1), neg_sub]
        _ = (4 * (x * x) - (2 * x + 2 * x)) + 1 := by
            rw [sub_eq_add_neg (4 * (x * x)) (2 * x),
                sub_eq_add_neg 1 (2 * x), add_comm 1 (-(2 * x)),
                ← add_assoc (4 * (x * x) + -(2 * x)) (-(2 * x)) 1,
                add_assoc (4 * (x * x)) (-(2 * x)) (-(2 * x)),
                ← neg_add (2 * x) (2 * x), ← sub_eq_add_neg]
        _ = (4 * (x * x) - 4 * x) + 1 := by rw [h22]
    have h4_one_three : (4 : F) = 1 + 3 := by
      show (1 + 1) + (1 + 1) = 1 + ((1 + 1) + 1)
      rw [add_assoc 1 1 (1 + 1), add_comm 1 (1 + 1)]
    calc (4 : F) * ((x * x + 1) - x)
      _ = 4 * (x * x + 1) - 4 * x := mul_sub 4 (x * x + 1) x
      _ = (4 * (x * x) + 4) - 4 * x := by rw [mul_add, mul_one]
      _ = (4 * (x * x) - 4 * x) + 4 := by
          rw [sub_eq_add_neg (4 * (x * x) + 4) (4 * x),
              add_assoc (4 * (x * x)) 4 (-(4 * x)),
              add_comm 4 (-(4 * x)), ← add_assoc, ← sub_eq_add_neg]
      _ = ((4 * (x * x) - 4 * x) + 1) + 3 := by
          rw [h4_one_three, ← add_assoc]
      _ = (2 * x - 1) * (2 * x - 1) + 3 := by rw [h2x1]
  have hpos4 : (0 : F) < (4 : F) * ((sq x + 1) - x) := by
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg (2 * x - 1)) three_pos
  have h0 : (4 : F) * 0 < (4 : F) * ((sq x + 1) - x) := by
    rw [mul_zero]
    exact hpos4
  exact m52_lt_of_mul_lt_mul_left h0 four_pos

/-! ### 52.1 Thermal Runaway Catastrophe of Fixed-Conductance Ballast / Current Limiters -/

/-- Steady-state junction equilibrium temperature of a fixed series conductance `G_fixed > 0`
    under a `0 Ω` dead short circuit across bus voltage `V_bus` with ambient thermal sink `K_th > 0`:
    `T_eq = T_amb + (G_fixed * V_bus^2) / K_th`. -/
def m52_fixedResistorEquilibriumTemp (T_amb G_fixed K_th V_bus : F) : F :=
  T_amb + (G_fixed * sq V_bus) / K_th

/-- **Flagship Theorem 52.1 (`invented_fixed_resistor_short_circuit_unbounded_temperature`)**:
    Any fixed series ballast or current-sense conductance `G_fixed > 0` cooled by finite ambient
    thermal conductance `K_th > 0` suffers unbounded dead-short equilibrium heating:
    1. Steady-state Fourier cooling `K_th * (T_eq - T_amb)` equals Joule fault power `G_fixed * V_bus^2`;
    2. `T_eq` exceeds any safe silicon junction ceiling `T_safe` iff `(K_th * (T_safe - T_amb)) / G_fixed < sq V_bus`;
    3. Constructively (zero `sqrt`, zero `Classical.choice`), for **every** proposed silicon limit `T_safe`,
       there exists an explicit positive bus voltage `V_bus > 0` driving `T_safe < T_eq` (thermal runaway!). -/
theorem invented_fixed_resistor_short_circuit_unbounded_temperature
    (T_amb G_fixed K_th : F)
    (hG : (0 : F) < G_fixed) (hK : (0 : F) < K_th) :
    (∀ V_bus : F,
      K_th * (m52_fixedResistorEquilibriumTemp T_amb G_fixed K_th V_bus - T_amb) =
        G_fixed * sq V_bus) ∧
    (∀ V_bus T_safe : F,
      T_safe < m52_fixedResistorEquilibriumTemp T_amb G_fixed K_th V_bus ↔
        (K_th * (T_safe - T_amb)) / G_fixed < sq V_bus) ∧
    (∀ T_safe : F, ∃ V_bus : F,
      (0 : F) < V_bus ∧
      T_safe < m52_fixedResistorEquilibriumTemp T_amb G_fixed K_th V_bus) := by
  have hKne : K_th ≠ 0 := ne_of_gt hK
  refine ⟨?_, ?_, ?_⟩
  · intro V_bus
    unfold m52_fixedResistorEquilibriumTemp
    rw [add_comm T_amb _, add_sub_cancel, mul_div_cancel_left _ hKne]
  · intro V_bus T_safe
    unfold m52_fixedResistorEquilibriumTemp
    constructor
    · intro hlt
      have h1 : T_safe - T_amb < (G_fixed * sq V_bus) / K_th := by
        have ha := m52_sub_lt_sub_right hlt T_amb
        rw [add_comm T_amb _, add_sub_cancel] at ha
        exact ha
      have h2 : (T_safe - T_amb) * K_th < G_fixed * sq V_bus :=
        (m52_lt_div_iff_of_pos hK).mp h1
      rw [mul_comm (T_safe - T_amb) K_th, mul_comm G_fixed (sq V_bus)] at h2
      exact (m52_div_lt_iff_of_pos hG).mpr h2
    · intro hlt
      have h1 : K_th * (T_safe - T_amb) < sq V_bus * G_fixed :=
        (m52_div_lt_iff_of_pos hG).mp hlt
      rw [mul_comm K_th (T_safe - T_amb), mul_comm (sq V_bus) G_fixed] at h1
      have h2 : T_safe - T_amb < (G_fixed * sq V_bus) / K_th :=
        (m52_lt_div_iff_of_pos hK).mpr h1
      have ha := OrderedField.add_lt_add_left h2 T_amb
      rw [add_comm T_amb (T_safe - T_amb), sub_add_cancel] at ha
      exact ha
  · intro T_safe
    let B : F := sq (T_safe - T_amb) + 1
    have hB_pos : (0 : F) < B :=
      add_pos_of_nonneg_of_pos (sq_nonneg (T_safe - T_amb)) OrderedField.zero_lt_one
    let M : F := (K_th * B) / G_fixed
    have hM_pos : (0 : F) < M := div_pos (OrderedField.mul_pos hK hB_pos) hG
    refine ⟨(1 : F) + M, add_pos OrderedField.zero_lt_one hM_pos, ?_⟩
    unfold m52_fixedResistorEquilibriumTemp
    have hM_lt_sq : M < sq ((1 : F) + M) := by
      apply lt_of_sub_pos
      have hid : sq ((1 : F) + M) - M = (1 + M) + sq M := by
        unfold sq
        calc ((1 : F) + M) * (1 + M) - M
          _ = ((1 + M) * 1 + (1 + M) * M) - M := by rw [mul_add]
          _ = ((1 + M) + (M + M * M)) - M := by
              rw [mul_one, add_mul 1 M M, one_mul]
          _ = (1 + M + (M * M + M)) - M := by rw [add_comm M (M * M)]
          _ = ((1 + M + M * M) + M) - M := by rw [← add_assoc (1 + M) (M * M) M]
          _ = (1 + M) + M * M := add_sub_cancel _ M
      rw [hid]
      exact add_pos_of_pos_of_nonneg (add_pos OrderedField.zero_lt_one hM_pos) (sq_nonneg M)
    have hGne : G_fixed ≠ 0 := ne_of_gt hG
    have hGM : K_th * B < G_fixed * sq ((1 : F) + M) := by
      have hm := mul_lt_mul_of_pos_left hM_lt_sq hG
      unfold M at hm
      rw [mul_div_cancel_left (K_th * B) hGne] at hm
      exact hm
    have hB_lt : B < (G_fixed * sq ((1 : F) + M)) / K_th := by
      apply (m52_lt_div_iff_of_pos hK).mpr
      rw [mul_comm B K_th]
      exact hGM
    have h_safe_sub : T_safe - T_amb < (G_fixed * sq ((1 : F) + M)) / K_th :=
      OrderedField.lt_trans (m52_lt_sq_add_one (T_safe - T_amb)) hB_lt
    have ha := OrderedField.add_lt_add_left h_safe_sub T_amb
    rw [add_comm T_amb (T_safe - T_amb), sub_add_cancel] at ha
    exact ha

/-! ### 52.2 Invented Monolithic PTC/NTC Gate-Pinchoff Foldback `eFuse` Architecture -/

/-- Physical parameters of the firmware-free 2-terminal monolithic Electro-Thermal Foldback
    Solid-State Breaker (`eFuse`):
    - `T_amb > 0`: absolute ambient heat-sink temperature (`K`),
    - `T_cutoff > T_amb`: intrinsic gate-pinchoff temperature (`T_cutoff < T_max_silicon`),
    - `G_nom > 0`: low-loss nominal on-state conductance (`1 / R_DS(on)`) at `T = T_amb`,
    - `beta_fb ≥ 0`: dimensionless PTC/NTC hyperbolic foldback sharpness gain,
    - `C_th > 0`: monolithic die thermal heat capacity (`J / K`),
    - `K_th > 0`: die-to-ambient Fourier thermal conductance (`W / K`). -/
structure m52_FoldbackEFuseParams (F : Type u) [OrderedField F] where
  T_amb      : F
  T_cutoff   : F
  G_nom      : F
  beta_fb    : F
  C_th       : F
  K_th       : F
  h_Tamb_pos : (0 : F) < T_amb
  h_Tcut     : T_amb < T_cutoff
  h_Gnom     : (0 : F) < G_nom
  h_beta     : (0 : F) ≤ beta_fb
  h_Cth      : (0 : F) < C_th
  h_Kth      : (0 : F) < K_th

/-- Maximum allowable junction temperature rise `ΔT_max = T_cutoff - T_amb > 0` before full gate pinchoff. -/
def m52_deltaTMax (p : m52_FoldbackEFuseParams F) : F :=
  p.T_cutoff - p.T_amb

theorem m52_deltaTMax_pos (p : m52_FoldbackEFuseParams F) :
    (0 : F) < m52_deltaTMax p :=
  sub_pos_of_lt p.h_Tcut

/-- Electro-thermal gate-divider denominator `(T_cutoff - T_amb) + beta_fb * (T - T_amb)`. -/
def m52_efuseDenom (p : m52_FoldbackEFuseParams F) (T : F) : F :=
  (p.T_cutoff - p.T_amb) + p.beta_fb * (T - p.T_amb)

/-- Smooth rational electro-thermal foldback channel conductance on `[T_amb, T_cutoff]`:
    `G_efuse(T) = (G_nom * (T_cutoff - T)) / ((T_cutoff - T_amb) + beta_fb * (T - T_amb))`. -/
def m52_efuseConductance (p : m52_FoldbackEFuseParams F) (T : F) : F :=
  (p.G_nom * (p.T_cutoff - T)) / m52_efuseDenom p T

/-- Constitutive pinchoff channel relation capturing subthreshold MOSFET cutoff across all `T`:
    equals `m52_efuseConductance p T` below `T_cutoff` and clamps strictly to `0` for `T ≥ T_cutoff`. -/
structure m52_IsPinchoffChannelConductance (p : m52_FoldbackEFuseParams F) (T G_chan : F) : Prop where
  nonneg       : (0 : F) ≤ G_chan
  active_eq    : T < p.T_cutoff → G_chan = m52_efuseConductance p T
  pinchoff_eq  : p.T_cutoff ≤ T → G_chan = 0

/-- Constructive computable clamped channel conductance when `<` is decidable. -/
def m52_efuseClampedConductance [DecidableRel (fun a b : F => a < b)]
    (p : m52_FoldbackEFuseParams F) (T : F) : F :=
  if T < p.T_cutoff then m52_efuseConductance p T else 0

theorem m52_efuseDenom_pos_of_ge_amb (p : m52_FoldbackEFuseParams F) {T : F}
    (hT : p.T_amb ≤ T) :
    (0 : F) < m52_efuseDenom p T := by
  unfold m52_efuseDenom
  exact add_pos_of_pos_of_nonneg (sub_pos_of_lt p.h_Tcut)
    (mul_nonneg p.h_beta (m52_sub_nonneg_of_le hT))

theorem m52_efuseDenom_ge_deltaTMax (p : m52_FoldbackEFuseParams F) {T : F}
    (hT : p.T_amb ≤ T) :
    m52_deltaTMax p ≤ m52_efuseDenom p T := by
  unfold m52_efuseDenom m52_deltaTMax
  apply m52_le_of_sub_nonneg
  rw [add_comm (p.T_cutoff - p.T_amb) _, add_sub_cancel]
  exact mul_nonneg p.h_beta (m52_sub_nonneg_of_le hT)

theorem m52_efuseConductance_nonneg (p : m52_FoldbackEFuseParams F) {T : F}
    (h_low : p.T_amb ≤ T) (h_high : T ≤ p.T_cutoff) :
    (0 : F) ≤ m52_efuseConductance p T := by
  unfold m52_efuseConductance
  exact m52_div_nonneg
    (mul_nonneg (le_of_lt p.h_Gnom) (m52_sub_nonneg_of_le h_high))
    (m52_efuseDenom_pos_of_ge_amb p h_low)

theorem m52_efuseConductance_pos (p : m52_FoldbackEFuseParams F) {T : F}
    (h_low : p.T_amb ≤ T) (h_high : T < p.T_cutoff) :
    (0 : F) < m52_efuseConductance p T := by
  unfold m52_efuseConductance
  exact div_pos
    (OrderedField.mul_pos p.h_Gnom (sub_pos_of_lt h_high))
    (m52_efuseDenom_pos_of_ge_amb p h_low)

theorem m52_efuseConductance_at_amb (p : m52_FoldbackEFuseParams F) :
    m52_efuseConductance p p.T_amb = p.G_nom := by
  unfold m52_efuseConductance m52_efuseDenom
  have hd : p.T_cutoff - p.T_amb ≠ 0 := ne_of_gt (sub_pos_of_lt p.h_Tcut)
  rw [sub_self p.T_amb, mul_zero, add_zero, mul_div_cancel_right p.G_nom hd]

theorem m52_efuseConductance_at_cutoff (p : m52_FoldbackEFuseParams F) :
    m52_efuseConductance p p.T_cutoff = 0 := by
  unfold m52_efuseConductance
  rw [sub_self p.T_cutoff, mul_zero, m52_zero_div]

theorem m52_clampedConductance_satisfies_pinchoff [DecidableRel (fun a b : F => a < b)]
    (p : m52_FoldbackEFuseParams F) {T : F} (h_low : p.T_amb ≤ T) :
    m52_IsPinchoffChannelConductance p T (m52_efuseClampedConductance p T) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold m52_efuseClampedConductance
    by_cases hlt : T < p.T_cutoff
    · rw [if_pos hlt]
      exact le_of_lt (m52_efuseConductance_pos p h_low hlt)
    · rw [if_neg hlt]
      exact le_refl 0
  · intro hlt
    unfold m52_efuseClampedConductance
    exact if_pos hlt
  · intro hge
    unfold m52_efuseClampedConductance
    exact if_neg (hyst_not_lt_iff_le.mpr hge)

/-- Exact difference identity between `G_efuse(T1)` and `G_efuse(T2)`:
    `G_efuse(T1) - G_efuse(T2) = (G_nom * (T_cutoff - T_amb) * (1 + beta_fb) * (T2 - T1)) / (denom(T1) * denom(T2))`. -/
theorem m52_efuseConductance_diff_identity (p : m52_FoldbackEFuseParams F) {T1 T2 : F}
    (h1 : p.T_amb ≤ T1) (h2 : p.T_amb ≤ T2) :
    m52_efuseConductance p T1 - m52_efuseConductance p T2 =
      (p.G_nom * (p.T_cutoff - p.T_amb) * ((1 : F) + p.beta_fb) * (T2 - T1)) /
        (m52_efuseDenom p T1 * m52_efuseDenom p T2) := by
  unfold m52_efuseConductance
  have hd1 : m52_efuseDenom p T1 ≠ 0 := ne_of_gt (m52_efuseDenom_pos_of_ge_amb p h1)
  have hd2 : m52_efuseDenom p T2 ≠ 0 := ne_of_gt (m52_efuseDenom_pos_of_ge_amb p h2)
  rw [m52_div_sub_div hd1 hd2]
  apply congrArg (fun z => z / (m52_efuseDenom p T1 * m52_efuseDenom p T2))
  unfold m52_efuseDenom
  have hc1 : p.T_cutoff - T1 = (p.T_cutoff - p.T_amb) - (T1 - p.T_amb) := by
    rw [sub_eq_add_neg (p.T_cutoff - p.T_amb) (T1 - p.T_amb), neg_sub,
        sub_add_sub_cancel p.T_cutoff p.T_amb T1]
  have hc2 : p.T_cutoff - T2 = (p.T_cutoff - p.T_amb) - (T2 - p.T_amb) := by
    rw [sub_eq_add_neg (p.T_cutoff - p.T_amb) (T2 - p.T_amb), neg_sub,
        sub_add_sub_cancel p.T_cutoff p.T_amb T2]
  have hT21 : T2 - T1 = (T2 - p.T_amb) - (T1 - p.T_amb) := by
    rw [sub_eq_add_neg (T2 - p.T_amb) (T1 - p.T_amb), neg_sub,
        sub_add_sub_cancel T2 p.T_amb T1]
  rw [hc1, hc2, hT21]
  calc (p.G_nom * ((p.T_cutoff - p.T_amb) - (T1 - p.T_amb))) *
         ((p.T_cutoff - p.T_amb) + p.beta_fb * (T2 - p.T_amb)) -
       (p.G_nom * ((p.T_cutoff - p.T_amb) - (T2 - p.T_amb))) *
         ((p.T_cutoff - p.T_amb) + p.beta_fb * (T1 - p.T_amb))
    _ = p.G_nom *
          (((p.T_cutoff - p.T_amb) - (T1 - p.T_amb)) *
             ((p.T_cutoff - p.T_amb) + p.beta_fb * (T2 - p.T_amb)) -
           ((p.T_cutoff - p.T_amb) - (T2 - p.T_amb)) *
             ((p.T_cutoff - p.T_amb) + p.beta_fb * (T1 - p.T_amb))) := by
        rw [mul_assoc p.G_nom _ _, mul_assoc p.G_nom _ _, ← mul_sub]
    _ = p.G_nom *
          ((p.T_cutoff - p.T_amb) * ((1 : F) + p.beta_fb) * ((T2 - p.T_amb) - (T1 - p.T_amb))) := by
        rw [m52_poly_conductance_diff]
    _ = p.G_nom * (p.T_cutoff - p.T_amb) * ((1 : F) + p.beta_fb) *
          ((T2 - p.T_amb) - (T1 - p.T_amb)) := by
        rw [← mul_assoc p.G_nom _ ((T2 - p.T_amb) - (T1 - p.T_amb)),
            ← mul_assoc p.G_nom (p.T_cutoff - p.T_amb) ((1 : F) + p.beta_fb)]

/-- **Flagship Theorem 52.2 (`invented_monolithic_ptc_ntc_gate_divider_synthesis`)**:
    First-Principles Monolithic PTC/NTC Gate-Divider Synthesis of the Foldback `eFuse`:
    When an upper PTC pull-up network of effective thermal conductance
    `G_up(T) = G_0 * ((T_cutoff - T) / (T_cutoff - T_amb))` and a lower NTC / `V_BE(T)` gate shunt
    yielding total gate-node conductance `G_div(T) = G_0 + g_ntc * (T - T_amb)` (`G_0 > 0`, `g_ntc ≥ 0`)
    share the pass-FET substrate at temperature `T`, Kirchhoff's Current Law at the gate node
    `G_up(T) * V_ref = G_div(T) * V_ov(T)` produces exact channel conductance
    `p.G_nom * (V_ov(T) / V_ref) = m52_efuseConductance p T` with `p.beta_fb = (g_ntc * (p.T_cutoff - p.T_amb)) / G_0`,
    satisfying:
    1. Exact full nominal conductance at ambient: `G_efuse(T_amb) = G_nom`,
    2. Exact hard channel pinchoff at cutoff: `G_efuse(T_cutoff) = 0`,
    3. Strict monotonic electro-thermal foldback (`T1 < T2 → G_efuse(T2) < G_efuse(T1)`) across `[T_amb, T_cutoff]`. -/
theorem invented_monolithic_ptc_ntc_gate_divider_synthesis
    (p : m52_FoldbackEFuseParams F)
    (G_0 g_ntc V_ref : F)
    (hG0 : (0 : F) < G_0) (hg_ntc : (0 : F) ≤ g_ntc) (hVref : V_ref ≠ 0)
    (h_beta_div : p.beta_fb = (g_ntc * (p.T_cutoff - p.T_amb)) / G_0) :
    (∀ T V_ov : F, p.T_amb ≤ T →
      (G_0 * ((p.T_cutoff - T) / (p.T_cutoff - p.T_amb))) * V_ref =
        (G_0 + g_ntc * (T - p.T_amb)) * V_ov →
      p.G_nom * (V_ov / V_ref) = m52_efuseConductance p T) ∧
    (m52_efuseConductance p p.T_amb = p.G_nom) ∧
    (m52_efuseConductance p p.T_cutoff = 0) ∧
    (∀ T1 T2 : F, p.T_amb ≤ T1 → T1 < T2 →
      m52_efuseConductance p T2 < m52_efuseConductance p T1) := by
  refine ⟨?_, m52_efuseConductance_at_amb p, m52_efuseConductance_at_cutoff p, ?_⟩
  · intro T V_ov hT h_kcl
    have hG0_ne : G_0 ≠ 0 := ne_of_gt hG0
    have hd_pos : (0 : F) < p.T_cutoff - p.T_amb := sub_pos_of_lt p.h_Tcut
    have hd_ne : p.T_cutoff - p.T_amb ≠ 0 := ne_of_gt hd_pos
    have _ : (0 : F) < G_0 + g_ntc * (T - p.T_amb) :=
      add_pos_of_pos_of_nonneg hG0 (mul_nonneg hg_ntc (m52_sub_nonneg_of_le hT))
    have hden_ne : m52_efuseDenom p T ≠ 0 := ne_of_gt (m52_efuseDenom_pos_of_ge_amb p hT)
    unfold m52_efuseConductance
    rw [← m52_mul_div_assoc p.G_nom V_ov V_ref]
    apply (m52_div_eq_div_iff hVref hden_ne).mpr
    have h_denom_rel :
        G_0 * m52_efuseDenom p T =
          (p.T_cutoff - p.T_amb) * (G_0 + g_ntc * (T - p.T_amb)) := by
      unfold m52_efuseDenom
      rw [h_beta_div, mul_add G_0 (p.T_cutoff - p.T_amb) _]
      have hterm2 :
          G_0 * (((g_ntc * (p.T_cutoff - p.T_amb)) / G_0) * (T - p.T_amb)) =
            (p.T_cutoff - p.T_amb) * (g_ntc * (T - p.T_amb)) := by
        calc G_0 * (((g_ntc * (p.T_cutoff - p.T_amb)) / G_0) * (T - p.T_amb))
          _ = (G_0 * ((g_ntc * (p.T_cutoff - p.T_amb)) / G_0)) * (T - p.T_amb) :=
              (mul_assoc G_0 _ _).symm
          _ = (g_ntc * (p.T_cutoff - p.T_amb)) * (T - p.T_amb) := by
              rw [mul_div_cancel_left _ hG0_ne]
          _ = ((p.T_cutoff - p.T_amb) * g_ntc) * (T - p.T_amb) := by
              rw [mul_comm g_ntc _]
          _ = (p.T_cutoff - p.T_amb) * (g_ntc * (T - p.T_amb)) := mul_assoc _ _ _
      rw [hterm2, mul_comm G_0 (p.T_cutoff - p.T_amb), ← mul_add]
    apply m52_eq_of_mul_left_cancel hG0_ne
    have h_kcl_scaled :
        (p.T_cutoff - p.T_amb) * ((G_0 + g_ntc * (T - p.T_amb)) * V_ov) =
          G_0 * ((p.T_cutoff - T) * V_ref) := by
      rw [← h_kcl]
      calc (p.T_cutoff - p.T_amb) * ((G_0 * ((p.T_cutoff - T) / (p.T_cutoff - p.T_amb))) * V_ref)
        _ = (G_0 * ((p.T_cutoff - p.T_amb) * ((p.T_cutoff - T) / (p.T_cutoff - p.T_amb)))) * V_ref := by
            rw [← mul_assoc (p.T_cutoff - p.T_amb) _ V_ref,
                ← mul_assoc (p.T_cutoff - p.T_amb) G_0 _,
                mul_comm (p.T_cutoff - p.T_amb) G_0,
                mul_assoc G_0 (p.T_cutoff - p.T_amb) _]
        _ = (G_0 * (p.T_cutoff - T)) * V_ref := by rw [mul_div_cancel_left _ hd_ne]
        _ = G_0 * ((p.T_cutoff - T) * V_ref) := mul_assoc _ _ _
    calc G_0 * ((p.G_nom * V_ov) * m52_efuseDenom p T)
      _ = (G_0 * m52_efuseDenom p T) * (p.G_nom * V_ov) := by
          rw [mul_comm (p.G_nom * V_ov) (m52_efuseDenom p T),
              ← mul_assoc G_0 (m52_efuseDenom p T) (p.G_nom * V_ov)]
      _ = p.G_nom * ((G_0 * m52_efuseDenom p T) * V_ov) := by
          rw [← mul_assoc (G_0 * m52_efuseDenom p T) p.G_nom V_ov,
              mul_comm (G_0 * m52_efuseDenom p T) p.G_nom,
              mul_assoc p.G_nom (G_0 * m52_efuseDenom p T) V_ov]
      _ = p.G_nom * ((p.T_cutoff - p.T_amb) * ((G_0 + g_ntc * (T - p.T_amb)) * V_ov)) := by
          rw [h_denom_rel, mul_assoc (p.T_cutoff - p.T_amb) _ V_ov]
      _ = p.G_nom * (G_0 * ((p.T_cutoff - T) * V_ref)) := by rw [h_kcl_scaled]
      _ = G_0 * ((p.G_nom * (p.T_cutoff - T)) * V_ref) := by
          rw [← mul_assoc p.G_nom G_0 _, mul_comm p.G_nom G_0,
              mul_assoc G_0 p.G_nom _, ← mul_assoc p.G_nom (p.T_cutoff - T) V_ref]
  · intro T1 T2 h1 h12
    have h2 : p.T_amb ≤ T2 := hyst_le_trans h1 (le_of_lt h12)
    apply lt_of_sub_pos
    rw [m52_efuseConductance_diff_identity p h1 h2]
    have hnum1 : (0 : F) < p.G_nom * (p.T_cutoff - p.T_amb) :=
      OrderedField.mul_pos p.h_Gnom (sub_pos_of_lt p.h_Tcut)
    have hnum2 : (0 : F) < (1 : F) + p.beta_fb :=
      add_pos_of_pos_of_nonneg OrderedField.zero_lt_one p.h_beta
    have hnum : (0 : F) < p.G_nom * (p.T_cutoff - p.T_amb) * ((1 : F) + p.beta_fb) * (T2 - T1) :=
      OrderedField.mul_pos (OrderedField.mul_pos hnum1 hnum2) (sub_pos_of_lt h12)
    have hden : (0 : F) < m52_efuseDenom p T1 * m52_efuseDenom p T2 :=
      OrderedField.mul_pos (m52_efuseDenom_pos_of_ge_amb p h1) (m52_efuseDenom_pos_of_ge_amb p h2)
    exact div_pos hnum hden

/-! ### 52.3 Series Fault Branch Power Envelope (`0 Ω` Dead Short Upper-Bounds Every Load!) -/

/-- Effective 2-element series branch conductance `(G_efuse * G_load) / (G_efuse + G_load)`. -/
def m52_seriesConductance (G_efuse G_load : F) : F :=
  (G_efuse * G_load) / (G_efuse + G_load)

/-- **Flagship Theorem 52.3 (`invented_efuse_arbitrary_fault_branch_power_bound`)**:
    First-Principles Series Fault Envelope Theorem:
    When an `eFuse` of conductance `G_e ≥ 0` is placed in series with ANY external load or fault
    conductance `G_load ≥ 0` (`G_e + G_load > 0`) across bus voltage `V_bus = V_efuse + V_load`
    with series KCL `I_branch = G_e * V_efuse = G_load * V_load`:
    1. Exact harmonic defect identity: `G_e - m52_seriesConductance G_e G_load = sq G_e / (G_e + G_load) ≥ 0`,
       so `0 ≤ m52_seriesConductance G_e G_load ≤ G_e` AND `m52_seriesConductance G_e G_load ≤ G_load`;
    2. Total branch fault dissipation `P_branch = V_bus * I_branch` equals `m52_seriesConductance G_e G_load * sq V_bus`
       and is unconditionally bounded above by `G_e * sq V_bus` (the `0 Ω` dead-short limit `G_load → ∞`!);
    3. Internal `eFuse` silicon Joule heating `P_efuse = V_efuse * I_branch` satisfies
       `0 ≤ P_efuse ≤ P_branch ≤ G_e * sq V_bus`! -/
theorem invented_efuse_arbitrary_fault_branch_power_bound
    (G_e G_load V_bus V_efuse V_load I_branch : F)
    (hGe : (0 : F) ≤ G_e) (hGL : (0 : F) ≤ G_load)
    (h_sum_pos : (0 : F) < G_e + G_load)
    (h_kvl : V_bus = V_efuse + V_load)
    (h_ohm_e : I_branch = G_e * V_efuse)
    (h_ohm_L : I_branch = G_load * V_load) :
    (G_e - m52_seriesConductance G_e G_load = sq G_e / (G_e + G_load)) ∧
    ((0 : F) ≤ m52_seriesConductance G_e G_load ∧
      m52_seriesConductance G_e G_load ≤ G_e ∧
      m52_seriesConductance G_e G_load ≤ G_load) ∧
    (V_bus * I_branch = m52_seriesConductance G_e G_load * sq V_bus ∧
      V_bus * I_branch ≤ G_e * sq V_bus) ∧
    ((0 : F) ≤ V_efuse * I_branch ∧
      V_efuse * I_branch ≤ V_bus * I_branch ∧
      V_efuse * I_branch ≤ G_e * sq V_bus) := by
  have h_sum_ne : G_e + G_load ≠ 0 := ne_of_gt h_sum_pos
  have h_defect_e : G_e - m52_seriesConductance G_e G_load = sq G_e / (G_e + G_load) := by
    unfold m52_seriesConductance sq
    have h1 : G_e = (G_e * (G_e + G_load)) / (G_e + G_load) :=
      (mul_div_cancel_right G_e h_sum_ne).symm
    calc G_e - (G_e * G_load) / (G_e + G_load)
      _ = (G_e * (G_e + G_load)) / (G_e + G_load) - (G_e * G_load) / (G_e + G_load) := by
          rw [← h1]
      _ = (G_e * (G_e + G_load) - G_e * G_load) / (G_e + G_load) := (m52_sub_div _ _ _).symm
      _ = (G_e * G_e) / (G_e + G_load) := by rw [mul_add, add_sub_cancel]
  have h_defect_L : G_load - m52_seriesConductance G_e G_load = sq G_load / (G_e + G_load) := by
    unfold m52_seriesConductance sq
    have h1 : G_load = (G_load * (G_e + G_load)) / (G_e + G_load) :=
      (mul_div_cancel_right G_load h_sum_ne).symm
    calc G_load - (G_e * G_load) / (G_e + G_load)
      _ = (G_load * (G_e + G_load)) / (G_e + G_load) - (G_e * G_load) / (G_e + G_load) := by
          rw [← h1]
      _ = (G_load * (G_e + G_load) - G_e * G_load) / (G_e + G_load) := (m52_sub_div _ _ _).symm
      _ = (G_load * G_load) / (G_e + G_load) := by
          rw [mul_add, mul_comm G_load G_e, add_comm (G_e * G_load) (G_load * G_load), add_sub_cancel]
  have h_ser_nn : (0 : F) ≤ m52_seriesConductance G_e G_load :=
    m52_div_nonneg (mul_nonneg hGe hGL) h_sum_pos
  have h_ser_le_e : m52_seriesConductance G_e G_load ≤ G_e := by
    apply m52_le_of_sub_nonneg
    rw [h_defect_e]
    exact m52_div_nonneg (sq_nonneg G_e) h_sum_pos
  have h_ser_le_L : m52_seriesConductance G_e G_load ≤ G_load := by
    apply m52_le_of_sub_nonneg
    rw [h_defect_L]
    exact m52_div_nonneg (sq_nonneg G_load) h_sum_pos
  have h_term1 : G_e * I_branch = (G_e * G_load) * V_load := by
    rw [h_ohm_L, ← mul_assoc]
  have h_term2 : G_load * I_branch = (G_e * G_load) * V_efuse := by
    rw [h_ohm_e, ← mul_assoc, mul_comm G_load G_e]
  have h_sum_I_clean : (G_e + G_load) * I_branch = (G_e * G_load) * V_bus := by
    calc (G_e + G_load) * I_branch
      _ = G_e * I_branch + G_load * I_branch := add_mul G_e G_load I_branch
      _ = (G_e * G_load) * V_load + (G_e * G_load) * V_efuse := by rw [h_term1, h_term2]
      _ = (G_e * G_load) * (V_efuse + V_load) := by
          rw [add_comm ((G_e * G_load) * V_load) _, ← mul_add]
      _ = (G_e * G_load) * V_bus := by rw [← h_kvl]
  have h_I_eq : I_branch = m52_seriesConductance G_e G_load * V_bus := by
    unfold m52_seriesConductance
    rw [m52_div_mul_eq_mul_div]
    exact (eq_div_iff_mul_eq h_sum_ne).mpr h_sum_I_clean
  have h_Pbranch_eq : V_bus * I_branch = m52_seriesConductance G_e G_load * sq V_bus := by
    unfold sq
    calc V_bus * I_branch
      _ = V_bus * (m52_seriesConductance G_e G_load * V_bus) := by rw [h_I_eq]
      _ = m52_seriesConductance G_e G_load * (V_bus * V_bus) := by
          rw [← mul_assoc, mul_comm V_bus (m52_seriesConductance G_e G_load), mul_assoc]
  have h_Pbranch_le : V_bus * I_branch ≤ G_e * sq V_bus := by
    rw [h_Pbranch_eq]
    exact m52_mul_le_mul_of_nonneg_right h_ser_le_e (sq_nonneg V_bus)
  have h_Pe_eq : V_efuse * I_branch = G_e * sq V_efuse := by
    unfold sq
    rw [h_ohm_e, ← mul_assoc, mul_comm V_efuse G_e, mul_assoc]
  have h_PL_eq : V_load * I_branch = G_load * sq V_load := by
    unfold sq
    rw [h_ohm_L, ← mul_assoc, mul_comm V_load G_load, mul_assoc]
  have h_Pe_nn : (0 : F) ≤ V_efuse * I_branch := by
    rw [h_Pe_eq]
    exact mul_nonneg hGe (sq_nonneg V_efuse)
  have h_PL_nn : (0 : F) ≤ V_load * I_branch := by
    rw [h_PL_eq]
    exact mul_nonneg hGL (sq_nonneg V_load)
  have h_Pe_le_branch : V_efuse * I_branch ≤ V_bus * I_branch := by
    apply m52_le_of_sub_nonneg
    have hsplit : V_bus * I_branch - V_efuse * I_branch = V_load * I_branch := by
      rw [h_kvl, add_mul, add_comm (V_efuse * I_branch) (V_load * I_branch), add_sub_cancel]
    rw [hsplit]
    exact h_PL_nn
  exact ⟨h_defect_e,
         ⟨h_ser_nn, h_ser_le_e, h_ser_le_L⟩,
         ⟨h_Pbranch_eq, h_Pbranch_le⟩,
         ⟨h_Pe_nn, h_Pe_le_branch, hyst_le_trans h_Pe_le_branch h_Pbranch_le⟩⟩

/-! ### 52.4 Theorem 1 — Unconditional Hard SOA Junction Temperature Ceiling under Dead Short -/

/-- Exact backward-Euler ambient-floor identity:
    `C_th * (T1 - T0) = dt * (P_diss - K_th * (T1 - T_amb))` implies
    `(C_th + dt * K_th) * (T1 - T_amb) = C_th * (T0 - T_amb) + dt * P_diss`. -/
theorem m52_backward_euler_ambient_identity
    (C_th K_th T_amb T0 T1 dt P_diss : F)
    (h_evol : C_th * (T1 - T0) = dt * (P_diss - K_th * (T1 - T_amb))) :
    (C_th + dt * K_th) * (T1 - T_amb) = C_th * (T0 - T_amb) + dt * P_diss := by
  have hT10 : T1 - T0 = (T1 - T_amb) - (T0 - T_amb) := by
    rw [sub_eq_add_neg (T1 - T_amb) (T0 - T_amb), neg_sub,
        sub_add_sub_cancel T1 T_amb T0]
  have h1 : C_th * (T1 - T_amb) - C_th * (T0 - T_amb) =
      dt * P_diss - (dt * K_th) * (T1 - T_amb) := by
    rw [← mul_sub C_th (T1 - T_amb) (T0 - T_amb), ← hT10, h_evol, mul_sub, mul_assoc dt K_th _]
  calc (C_th + dt * K_th) * (T1 - T_amb)
    _ = C_th * (T1 - T_amb) + (dt * K_th) * (T1 - T_amb) := add_mul _ _ _
    _ = (C_th * (T1 - T_amb) - C_th * (T0 - T_amb)) +
          (C_th * (T0 - T_amb) + (dt * K_th) * (T1 - T_amb)) := by
        rw [sub_eq_add_neg (C_th * (T1 - T_amb)) (C_th * (T0 - T_amb)),
            add_assoc (C_th * (T1 - T_amb)) _ _,
            ← add_assoc (-(C_th * (T0 - T_amb))) (C_th * (T0 - T_amb)) _,
            neg_add_cancel, zero_add]
    _ = (dt * P_diss - (dt * K_th) * (T1 - T_amb)) +
          (C_th * (T0 - T_amb) + (dt * K_th) * (T1 - T_amb)) := by rw [h1]
    _ = C_th * (T0 - T_amb) + dt * P_diss := by
        rw [add_comm (C_th * (T0 - T_amb)) ((dt * K_th) * (T1 - T_amb)),
            ← add_assoc, sub_add_cancel, add_comm]

/-- Exact backward-Euler SOA cutoff-margin identity:
    `C_th * (T1 - T0) = dt * (P_diss - K_th * (T1 - T_amb))` implies
    `(C_th + dt * K_th) * (T_cutoff - T1) + dt * P_diss = C_th * (T_cutoff - T0) + dt * (K_th * (T_cutoff - T_amb))`. -/
theorem m52_backward_euler_cutoff_margin_identity
    (C_th K_th T_amb T_cutoff T0 T1 dt P_diss : F)
    (h_evol : C_th * (T1 - T0) = dt * (P_diss - K_th * (T1 - T_amb))) :
    (C_th + dt * K_th) * (T_cutoff - T1) + dt * P_diss =
      C_th * (T_cutoff - T0) + dt * (K_th * (T_cutoff - T_amb)) := by
  have hT10 : T1 - T0 = (T_cutoff - T0) - (T_cutoff - T1) := by
    rw [sub_eq_add_neg (T_cutoff - T0) (T_cutoff - T1), neg_sub,
        add_comm (T_cutoff - T0) (T1 - T_cutoff),
        sub_add_sub_cancel T1 T_cutoff T0]
  have hT1a : T1 - T_amb = (T_cutoff - T_amb) - (T_cutoff - T1) := by
    rw [sub_eq_add_neg (T_cutoff - T_amb) (T_cutoff - T1), neg_sub,
        add_comm (T_cutoff - T_amb) (T1 - T_cutoff),
        sub_add_sub_cancel T1 T_cutoff T_amb]
  have h_lhs_evol : C_th * (T_cutoff - T0) - C_th * (T_cutoff - T1) =
      dt * P_diss - (dt * (K_th * (T_cutoff - T_amb)) - (dt * K_th) * (T_cutoff - T1)) := by
    calc C_th * (T_cutoff - T0) - C_th * (T_cutoff - T1)
      _ = C_th * ((T_cutoff - T0) - (T_cutoff - T1)) :=
          (mul_sub C_th (T_cutoff - T0) (T_cutoff - T1)).symm
      _ = C_th * (T1 - T0) := by rw [← hT10]
      _ = dt * (P_diss - K_th * (T1 - T_amb)) := h_evol
      _ = dt * P_diss - dt * (K_th * (T1 - T_amb)) := mul_sub _ _ _
      _ = dt * P_diss - (dt * (K_th * (T_cutoff - T_amb)) - (dt * K_th) * (T_cutoff - T1)) := by
          rw [hT1a, mul_sub K_th _ _, mul_sub dt _ _, mul_assoc dt K_th (T_cutoff - T1)]
  calc (C_th + dt * K_th) * (T_cutoff - T1) + dt * P_diss
    _ = C_th * (T_cutoff - T1) + ((dt * K_th) * (T_cutoff - T1) + dt * P_diss) := by
        rw [add_mul, add_assoc]
    _ = C_th * (T_cutoff - T1) +
          ((dt * P_diss - (dt * (K_th * (T_cutoff - T_amb)) - (dt * K_th) * (T_cutoff - T1))) +
            dt * (K_th * (T_cutoff - T_amb))) := by
        have hinner :
            (dt * K_th) * (T_cutoff - T1) + dt * P_diss =
              (dt * P_diss - (dt * (K_th * (T_cutoff - T_amb)) - (dt * K_th) * (T_cutoff - T1))) +
                dt * (K_th * (T_cutoff - T_amb)) := by
          rw [sub_eq_add_neg (dt * P_diss) _, neg_sub,
              add_assoc (dt * P_diss) _ _,
              sub_add_cancel ((dt * K_th) * (T_cutoff - T1)) (dt * (K_th * (T_cutoff - T_amb))),
              add_comm (dt * P_diss) _]
        rw [hinner]
    _ = C_th * (T_cutoff - T1) +
          ((C_th * (T_cutoff - T0) - C_th * (T_cutoff - T1)) +
            dt * (K_th * (T_cutoff - T_amb))) := by rw [← h_lhs_evol]
    _ = C_th * (T_cutoff - T0) + dt * (K_th * (T_cutoff - T_amb)) := by
        rw [← add_assoc, add_comm (C_th * (T_cutoff - T1)) _, sub_add_cancel]

/-- Upper affine slope envelope on `[T_amb, T_cutoff]`:
    `m52_efuseConductance p T ≤ (p.G_nom * (p.T_cutoff - T)) / (p.T_cutoff - p.T_amb)`. -/
theorem m52_efuseConductance_le_linear_envelope
    (p : m52_FoldbackEFuseParams F) {T : F}
    (h_low : p.T_amb ≤ T) (h_high : T ≤ p.T_cutoff) :
    m52_efuseConductance p T ≤ (p.G_nom * (p.T_cutoff - T)) / (p.T_cutoff - p.T_amb) := by
  unfold m52_efuseConductance
  have hd_pos : (0 : F) < p.T_cutoff - p.T_amb := sub_pos_of_lt p.h_Tcut
  have hden_pos : (0 : F) < m52_efuseDenom p T := m52_efuseDenom_pos_of_ge_amb p h_low
  apply (m52_div_le_iff_of_pos hden_pos).mpr
  have hd_ne : p.T_cutoff - p.T_amb ≠ 0 := ne_of_gt hd_pos
  have h_ge : p.T_cutoff - p.T_amb ≤ m52_efuseDenom p T := m52_efuseDenom_ge_deltaTMax p h_low
  have hnum_nn : (0 : F) ≤ (p.G_nom * (p.T_cutoff - T)) / (p.T_cutoff - p.T_amb) :=
    m52_div_nonneg (mul_nonneg (le_of_lt p.h_Gnom) (m52_sub_nonneg_of_le h_high)) hd_pos
  have hm := m52_mul_le_mul_of_nonneg_left h_ge hnum_nn
  rw [div_mul_cancel _ hd_ne] at hm
  exact hm

/-- **Flagship Theorem 52.4 (`invented_efuse_dead_short_strict_temperature_ceiling`)**:
    **Theorem 1 — Unconditional Hard Safe-Operating-Area (`SOA`) Junction Temperature Ceiling**:
    Connect the firmware-free monolithic `eFuse` in series with ANY arbitrary external load/fault
    conductance `G_load ≥ 0` OR a `0 Ω` dead short circuit across ANY bus voltage `V_bus : F`
    (arbitrary magnitude, including `V_bus > 0` kilovolt surges!) over ANY time step `dt > 0`.
    Under backward-Euler electro-thermal balance
    `p.C_th * (T1 - T0) = dt * (P_diss1 - p.K_th * (T1 - p.T_amb))`
    where channel conductance `G_chan1` satisfies `m52_IsPinchoffChannelConductance p T1 G_chan1`
    and branch/die power satisfies `0 ≤ P_diss1 ≤ G_chan1 * sq V_bus`:
    If `p.T_amb ≤ T0` and `T0 ≤ p.T_cutoff` (including `T0 < p.T_cutoff`!), then:
    1. Ambient thermal floor is preserved: `p.T_amb ≤ T1`;
    2. **Unconditional strict SOA temperature ceiling**: **`T1 < p.T_cutoff`** — silicon junction
       temperature can **NEVER** reach or cross `p.T_cutoff` under ANY `0 Ω` short circuit;
    3. Explicit positive quantitative SOA margin lower bound:
       `p.C_th * (p.T_cutoff - T0) + dt * (p.K_th * (p.T_cutoff - p.T_amb)) ≤`
       `(p.C_th + dt * (p.K_th + (p.G_nom * sq V_bus) / (p.T_cutoff - p.T_amb))) * (p.T_cutoff - T1)`. -/
theorem invented_efuse_dead_short_strict_temperature_ceiling
    (p : m52_FoldbackEFuseParams F)
    (V_bus dt T0 T1 G_chan1 P_diss1 : F)
    (hdt : (0 : F) < dt)
    (hT0_low : p.T_amb ≤ T0)
    (hT0_high : T0 ≤ p.T_cutoff)
    (h_pinch : m52_IsPinchoffChannelConductance p T1 G_chan1)
    (hP_nn : (0 : F) ≤ P_diss1)
    (hP_bound : P_diss1 ≤ G_chan1 * sq V_bus)
    (h_evol : p.C_th * (T1 - T0) = dt * (P_diss1 - p.K_th * (T1 - p.T_amb))) :
    p.T_amb ≤ T1 ∧
    T1 < p.T_cutoff ∧
    p.C_th * (p.T_cutoff - T0) + dt * (p.K_th * (p.T_cutoff - p.T_amb)) ≤
      (p.C_th + dt * (p.K_th + (p.G_nom * sq V_bus) / (p.T_cutoff - p.T_amb))) *
        (p.T_cutoff - T1) := by
  have hCK_pos : (0 : F) < p.C_th + dt * p.K_th :=
    add_pos p.h_Cth (OrderedField.mul_pos hdt p.h_Kth)
  have hT1_low : p.T_amb ≤ T1 := by
    apply m52_le_of_sub_nonneg
    have h_amb_id := m52_backward_euler_ambient_identity
      p.C_th p.K_th p.T_amb T0 T1 dt P_diss1 h_evol
    have h_rhs_nn : (0 : F) ≤ p.C_th * (T0 - p.T_amb) + dt * P_diss1 :=
      add_nonneg
        (mul_nonneg (le_of_lt p.h_Cth) (m52_sub_nonneg_of_le hT0_low))
        (mul_nonneg (le_of_lt hdt) hP_nn)
    rw [← h_amb_id] at h_rhs_nn
    have h0 : (p.C_th + dt * p.K_th) * 0 ≤ (p.C_th + dt * p.K_th) * (T1 - p.T_amb) := by
      rw [mul_zero]
      exact h_rhs_nn
    exact m52_le_of_mul_le_mul_left h0 hCK_pos
  have h_margin_id := m52_backward_euler_cutoff_margin_identity
    p.C_th p.K_th p.T_amb p.T_cutoff T0 T1 dt P_diss1 h_evol
  have h_rhs_pos :
      (0 : F) < p.C_th * (p.T_cutoff - T0) + dt * (p.K_th * (p.T_cutoff - p.T_amb)) :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (le_of_lt p.h_Cth) (m52_sub_nonneg_of_le hT0_high))
      (OrderedField.mul_pos hdt (OrderedField.mul_pos p.h_Kth (sub_pos_of_lt p.h_Tcut)))
  have hT1_lt_cut : T1 < p.T_cutoff := by
    cases OrderedField.lt_trichotomy T1 p.T_cutoff with
    | inl hlt => exact hlt
    | inr hrest =>
      have hge : p.T_cutoff ≤ T1 := by
        cases hrest with
        | inl heq =>
          rw [heq]
          exact le_refl p.T_cutoff
        | inr hgt => exact le_of_lt hgt
      have hG0 : G_chan1 = 0 := h_pinch.pinchoff_eq hge
      have hP_le0 : P_diss1 ≤ 0 := by
        rw [hG0, zero_mul] at hP_bound
        exact hP_bound
      have hP0 : P_diss1 = 0 := hyst_le_antisymm hP_le0 hP_nn
      have h_u1_np : p.T_cutoff - T1 ≤ 0 := by
        have hn : (0 : F) ≤ -(p.T_cutoff - T1) := by
          rw [neg_sub]
          exact m52_sub_nonneg_of_le hge
        exact nonpos_of_neg_nonneg hn
      have h_lhs_np : (p.C_th + dt * p.K_th) * (p.T_cutoff - T1) + dt * P_diss1 ≤ 0 := by
        rw [hP0, mul_zero, add_zero]
        have hm := m52_mul_le_mul_of_nonneg_left h_u1_np (le_of_lt hCK_pos)
        rw [mul_zero] at hm
        exact hm
      rw [h_margin_id] at h_lhs_np
      exact False.elim ((hyst_not_lt_iff_le.mpr h_lhs_np) h_rhs_pos)
  have hG_eq : G_chan1 = m52_efuseConductance p T1 := h_pinch.active_eq hT1_lt_cut
  have hG_env : G_chan1 ≤ (p.G_nom * (p.T_cutoff - T1)) / (p.T_cutoff - p.T_amb) := by
    rw [hG_eq]
    exact m52_efuseConductance_le_linear_envelope p hT1_low (le_of_lt hT1_lt_cut)
  have hP_env : P_diss1 ≤ ((p.G_nom * sq V_bus) / (p.T_cutoff - p.T_amb)) * (p.T_cutoff - T1) := by
    have hm : G_chan1 * sq V_bus ≤
        ((p.G_nom * (p.T_cutoff - T1)) / (p.T_cutoff - p.T_amb)) * sq V_bus :=
      m52_mul_le_mul_of_nonneg_right hG_env (sq_nonneg V_bus)
    have hrew :
        ((p.G_nom * (p.T_cutoff - T1)) / (p.T_cutoff - p.T_amb)) * sq V_bus =
          ((p.G_nom * sq V_bus) / (p.T_cutoff - p.T_amb)) * (p.T_cutoff - T1) := by
      rw [m52_div_mul_eq_mul_div, m52_div_mul_eq_mul_div,
          mul_assoc p.G_nom (p.T_cutoff - T1) (sq V_bus),
          mul_comm (p.T_cutoff - T1) (sq V_bus),
          ← mul_assoc p.G_nom (sq V_bus) (p.T_cutoff - T1)]
    rw [hrew] at hm
    exact hyst_le_trans hP_bound hm
  have hdtP_env :
      dt * P_diss1 ≤
        (dt * ((p.G_nom * sq V_bus) / (p.T_cutoff - p.T_amb))) * (p.T_cutoff - T1) := by
    rw [mul_assoc]
    exact m52_mul_le_mul_of_nonneg_left hP_env (le_of_lt hdt)
  have h_quant :
      p.C_th * (p.T_cutoff - T0) + dt * (p.K_th * (p.T_cutoff - p.T_amb)) ≤
        (p.C_th + dt * (p.K_th + (p.G_nom * sq V_bus) / (p.T_cutoff - p.T_amb))) *
          (p.T_cutoff - T1) := by
    rw [← h_margin_id]
    have hsum := hyst_add_le_add
      (le_refl ((p.C_th + dt * p.K_th) * (p.T_cutoff - T1))) hdtP_env
    have hcomb :
        (p.C_th + dt * p.K_th) * (p.T_cutoff - T1) +
          (dt * ((p.G_nom * sq V_bus) / (p.T_cutoff - p.T_amb))) * (p.T_cutoff - T1) =
        (p.C_th + dt * (p.K_th + (p.G_nom * sq V_bus) / (p.T_cutoff - p.T_amb))) *
          (p.T_cutoff - T1) := by
      rw [← add_mul, mul_add dt p.K_th _, add_assoc p.C_th (dt * p.K_th) _]
    rw [hcomb] at hsum
    exact hsum
  exact ⟨hT1_low, hT1_lt_cut, h_quant⟩

/-- Exact Implicit-Midpoint SOA cutoff-margin identity at `T_mid = (T0 + T1) / 2`:
    `C_th * (T1 - T0) = dt * (P_mid - K_th * (T_mid - T_amb))` implies
    `(2 * C_th + dt * K_th) * (T_cutoff - T_mid) + dt * P_mid = 2 * C_th * (T_cutoff - T0) + dt * (K_th * (T_cutoff - T_amb))`. -/
theorem m52_midpoint_cutoff_margin_identity
    (C_th K_th T_amb T_cutoff T0 T1 dt P_mid : F)
    (h_evol : C_th * (T1 - T0) = dt * (P_mid - K_th * (((T0 + T1) / 2) - T_amb))) :
    ((2 : F) * C_th + dt * K_th) * (T_cutoff - ((T0 + T1) / 2)) + dt * P_mid =
      ((2 : F) * C_th) * (T_cutoff - T0) + dt * (K_th * (T_cutoff - T_amb)) := by
  let T_mid : F := (T0 + T1) / 2
  have h2_mid : (2 : F) * T_mid = T0 + T1 := mul_div_cancel_left (T0 + T1) two_ne_zero
  have hT10_mid : T1 - T0 = (2 : F) * ((T_cutoff - T0) - (T_cutoff - T_mid)) := by
    have h2diff : (2 : F) * ((T_cutoff - T0) - (T_cutoff - T_mid)) = (2 : F) * T_mid - (2 : F) * T0 := by
      have hr : (T_cutoff - T0) - (T_cutoff - T_mid) = T_mid - T0 := by
        rw [sub_eq_add_neg (T_cutoff - T0) (T_cutoff - T_mid), neg_sub,
            add_comm (T_cutoff - T0) (T_mid - T_cutoff),
            sub_add_sub_cancel T_mid T_cutoff T0]
      rw [hr, mul_sub]
    rw [h2diff, h2_mid]
    have h2T0 : (2 : F) * T0 = T0 + T0 := by
      show ((1 : F) + 1) * T0 = T0 + T0
      rw [add_mul, one_mul]
    rw [h2T0, add_comm T0 T1, sub_eq_add_neg (T1 + T0) (T0 + T0), neg_add,
        ← add_assoc (T1 + T0) (-T0) (-T0), add_assoc T1 T0 (-T0),
        add_neg_cancel T0, add_zero, ← sub_eq_add_neg]
  have hC_scaled : ((2 : F) * C_th) * (T_mid - T0) = C_th * (T1 - T0) := by
    have hr : T_mid - T0 = (T_cutoff - T0) - (T_cutoff - T_mid) := by
      rw [sub_eq_add_neg (T_cutoff - T0) (T_cutoff - T_mid), neg_sub,
          add_comm (T_cutoff - T0) (T_mid - T_cutoff),
          sub_add_sub_cancel T_mid T_cutoff T0]
    rw [hT10_mid, ← hr, mul_comm (2 : F) C_th, mul_assoc C_th 2 (T_mid - T0)]
  have h_be_equiv : ((2 : F) * C_th) * (T_mid - T0) = dt * (P_mid - K_th * (T_mid - T_amb)) :=
    hC_scaled.trans h_evol
  exact m52_backward_euler_cutoff_margin_identity
    ((2 : F) * C_th) K_th T_amb T_cutoff T0 T_mid dt P_mid h_be_equiv

/-- **Flagship Theorem 52.5 (`invented_efuse_midpoint_soa_ceiling_and_multi_step_invariance`)**:
    Implicit-Midpoint SOA Ceiling & Arbitrary `N`-Step Multi-Surge Fault Trajectory Invariance:
    1. Under Implicit-Midpoint electro-thermal integration at `T_mid = (T0 + T1) / 2`,
       `T0 ≤ p.T_cutoff` guarantees **`T_mid < p.T_cutoff`** unconditionally for every `V_bus` and `dt > 0`;
    2. Across ANY `N : Nat` variable time steps `dt k > 0`, arbitrary bus voltage surges `V_bus k`,
       and arbitrary time-varying load faults `P_diss (k + 1) ≤ G_chan (k + 1) * sq (V_bus k)`,
       starting in `[p.T_amb, p.T_cutoff)` guarantees **`p.T_amb ≤ T N ∧ T N < p.T_cutoff` for all `N`**! -/
theorem invented_efuse_midpoint_soa_ceiling_and_multi_step_invariance
    (p : m52_FoldbackEFuseParams F) :
    (∀ V_bus dt T0 T1 G_mid P_mid : F,
      (0 : F) < dt →
      T0 ≤ p.T_cutoff →
      m52_IsPinchoffChannelConductance p ((T0 + T1) / 2) G_mid →
      (0 : F) ≤ P_mid →
      P_mid ≤ G_mid * sq V_bus →
      p.C_th * (T1 - T0) = dt * (P_mid - p.K_th * (((T0 + T1) / 2) - p.T_amb)) →
      (T0 + T1) / 2 < p.T_cutoff) ∧
    (∀ (N : Nat) (T G_chan P_diss dt V_bus : Nat → F),
      p.T_amb ≤ T 0 →
      T 0 < p.T_cutoff →
      (∀ k : Nat, (0 : F) < dt k) →
      (∀ k : Nat, m52_IsPinchoffChannelConductance p (T (k + 1)) (G_chan (k + 1))) →
      (∀ k : Nat, (0 : F) ≤ P_diss (k + 1)) →
      (∀ k : Nat, P_diss (k + 1) ≤ G_chan (k + 1) * sq (V_bus k)) →
      (∀ k : Nat,
        p.C_th * (T (k + 1) - T k) =
          dt k * (P_diss (k + 1) - p.K_th * (T (k + 1) - p.T_amb))) →
      p.T_amb ≤ T N ∧ T N < p.T_cutoff) := by
  refine ⟨?_, ?_⟩
  · intro V_bus dt T0 T1 G_mid P_mid hdt hT0_high h_pinch hP_nn hP_bound h_evol
    let T_mid : F := (T0 + T1) / 2
    have h_id := m52_midpoint_cutoff_margin_identity
      p.C_th p.K_th p.T_amb p.T_cutoff T0 T1 dt P_mid h_evol
    have h2C_pos : (0 : F) < (2 : F) * p.C_th := OrderedField.mul_pos two_pos p.h_Cth
    have h2CK_pos : (0 : F) < (2 : F) * p.C_th + dt * p.K_th :=
      add_pos h2C_pos (OrderedField.mul_pos hdt p.h_Kth)
    have h_rhs_pos :
        (0 : F) < ((2 : F) * p.C_th) * (p.T_cutoff - T0) + dt * (p.K_th * (p.T_cutoff - p.T_amb)) :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt h2C_pos) (m52_sub_nonneg_of_le hT0_high))
        (OrderedField.mul_pos hdt (OrderedField.mul_pos p.h_Kth (sub_pos_of_lt p.h_Tcut)))
    cases OrderedField.lt_trichotomy T_mid p.T_cutoff with
    | inl hlt => exact hlt
    | inr hrest =>
      have hge : p.T_cutoff ≤ T_mid := by
        cases hrest with
        | inl heq =>
          rw [heq]
          exact le_refl p.T_cutoff
        | inr hgt => exact le_of_lt hgt
      have hG0 : G_mid = 0 := h_pinch.pinchoff_eq hge
      have hP_le0 : P_mid ≤ 0 := by
        rw [hG0, zero_mul] at hP_bound
        exact hP_bound
      have hP0 : P_mid = 0 := hyst_le_antisymm hP_le0 hP_nn
      have h_umid_np : p.T_cutoff - T_mid ≤ 0 := by
        have hn : (0 : F) ≤ -(p.T_cutoff - T_mid) := by
          rw [neg_sub]
          exact m52_sub_nonneg_of_le hge
        exact nonpos_of_neg_nonneg hn
      have h_lhs_np : ((2 : F) * p.C_th + dt * p.K_th) * (p.T_cutoff - T_mid) + dt * P_mid ≤ 0 := by
        rw [hP0, mul_zero, add_zero]
        have hm := m52_mul_le_mul_of_nonneg_left h_umid_np (le_of_lt h2CK_pos)
        rw [mul_zero] at hm
        exact hm
      rw [h_id] at h_lhs_np
      exact False.elim ((hyst_not_lt_iff_le.mpr h_lhs_np) h_rhs_pos)
  · intro N T G_chan P_diss dt V_bus hT0_low hT0_lt hdt h_pinch hP_nn hP_bound h_evol
    induction N with
    | zero => exact ⟨hT0_low, hT0_lt⟩
    | succ k ih =>
      have hstep := invented_efuse_dead_short_strict_temperature_ceiling
        p (V_bus k) (dt k) (T k) (T (k + 1)) (G_chan (k + 1)) (P_diss (k + 1))
        (hdt k) ih.1 (le_of_lt ih.2) (h_pinch k) (hP_nn k) (hP_bound k) (h_evol k)
      exact ⟨hstep.1, hstep.2.1⟩

/-! ### 52.5 Theorem 2 — Dead-Short Equilibrium Temperature, Steady-State Power Clamp & `beta_fb` Gain -/

/-- Steady-state dead-short (`0 Ω` fault) electro-thermal equilibrium predicate:
    `T_amb ≤ T_eq ≤ T_cutoff` and `G_efuse(T_eq) * sq V_bus = K_th * (T_eq - T_amb)`. -/
structure m52_IsDeadShortEquilibrium
    (p : m52_FoldbackEFuseParams F) (V_bus T_eq : F) : Prop where
  ge_amb    : p.T_amb ≤ T_eq
  le_cutoff : T_eq ≤ p.T_cutoff
  balance   : m52_efuseConductance p T_eq * sq V_bus = p.K_th * (T_eq - p.T_amb)

/-- Exact closed-form dead-short equilibrium temperature for linear foldback (`beta_fb = 0`):
    `T_eq = T_amb + (G_nom * V_bus^2 * (T_cutoff - T_amb)) / (K_th * (T_cutoff - T_amb) + G_nom * V_bus^2)`. -/
def m52_linearFoldbackEquilibriumTemp (p : m52_FoldbackEFuseParams F) (V_bus : F) : F :=
  p.T_amb +
    (p.G_nom * sq V_bus * (p.T_cutoff - p.T_amb)) /
      (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus)

/-- Cleared-denominator quadratic form of dead-short equilibrium in `x = T_eq - T_amb`:
    `K_th * beta_fb * sq (T_eq - T_amb) + (K_th * (T_cutoff - T_amb) + G_nom * sq V_bus) * (T_eq - T_amb) = G_nom * (T_cutoff - T_amb) * sq V_bus`. -/
theorem m52_equilibrium_quadratic_form
    (p : m52_FoldbackEFuseParams F) {V_bus T_eq : F}
    (heq : m52_IsDeadShortEquilibrium p V_bus T_eq) :
    p.K_th * p.beta_fb * sq (T_eq - p.T_amb) +
      (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus) * (T_eq - p.T_amb) =
    p.G_nom * (p.T_cutoff - p.T_amb) * sq V_bus := by
  have hden_pos : (0 : F) < m52_efuseDenom p T_eq := m52_efuseDenom_pos_of_ge_amb p heq.ge_amb
  have hden_ne : m52_efuseDenom p T_eq ≠ 0 := ne_of_gt hden_pos
  have hraw : (p.G_nom * (p.T_cutoff - T_eq)) * sq V_bus =
      (p.K_th * (T_eq - p.T_amb)) * m52_efuseDenom p T_eq := by
    have hb := heq.balance
    unfold m52_efuseConductance at hb
    rw [m52_div_mul_eq_mul_div] at hb
    have hm : (((p.G_nom * (p.T_cutoff - T_eq)) * sq V_bus) / m52_efuseDenom p T_eq) *
        m52_efuseDenom p T_eq =
        (p.K_th * (T_eq - p.T_amb)) * m52_efuseDenom p T_eq := by rw [hb]
    rw [div_mul_cancel _ hden_ne] at hm
    exact hm
  let d : F := p.T_cutoff - p.T_amb
  let x : F := T_eq - p.T_amb
  have hcut : p.T_cutoff - T_eq = d - x := by
    unfold d x
    rw [sub_eq_add_neg (p.T_cutoff - p.T_amb) (T_eq - p.T_amb), neg_sub,
        sub_add_sub_cancel p.T_cutoff p.T_amb T_eq]
  unfold m52_efuseDenom at hraw
  show p.K_th * p.beta_fb * sq x + (p.K_th * d + p.G_nom * sq V_bus) * x =
       p.G_nom * d * sq V_bus
  have hraw2 : (p.G_nom * (d - x)) * sq V_bus = (p.K_th * x) * (d + p.beta_fb * x) := by
    rw [← hcut]
    exact hraw
  have h_lhs_exp :
      p.K_th * p.beta_fb * sq x + (p.K_th * d + p.G_nom * sq V_bus) * x =
        (p.K_th * x) * (d + p.beta_fb * x) + (p.G_nom * x) * sq V_bus := by
    unfold sq
    have ht1 : (p.K_th * x) * (d + p.beta_fb * x) =
        p.K_th * p.beta_fb * (x * x) + (p.K_th * d) * x := by
      calc (p.K_th * x) * (d + p.beta_fb * x)
        _ = (p.K_th * x) * d + (p.K_th * x) * (p.beta_fb * x) := mul_add _ _ _
        _ = (p.K_th * d) * x + (p.K_th * p.beta_fb) * (x * x) := by
            rw [mul_assoc p.K_th x d, mul_comm x d, ← mul_assoc p.K_th d x,
                mul_mul_mul_comm p.K_th x p.beta_fb x]
        _ = p.K_th * p.beta_fb * (x * x) + (p.K_th * d) * x := add_comm _ _
    have ht2 : (p.G_nom * sq V_bus) * x = (p.G_nom * x) * sq V_bus := by
      unfold sq
      rw [mul_assoc p.G_nom _ x, mul_comm (V_bus * V_bus) x, ← mul_assoc]
    rw [add_mul (p.K_th * d) (p.G_nom * (V_bus * V_bus)) x, ← add_assoc, ← ht1]
    unfold sq at ht2
    rw [ht2]
  rw [h_lhs_exp, ← hraw2]
  calc (p.G_nom * (d - x)) * sq V_bus + (p.G_nom * x) * sq V_bus
    _ = (p.G_nom * (d - x) + p.G_nom * x) * sq V_bus := (add_mul _ _ _).symm
    _ = (p.G_nom * ((d - x) + x)) * sq V_bus := by rw [← mul_add]
    _ = p.G_nom * d * sq V_bus := by rw [sub_add_cancel]

/-- **Flagship Theorem 52.6 (`invented_efuse_linear_foldback_closed_form_equilibrium`)**:
    Exact Closed-Form Rational Dead-Short Equilibrium for Linear Affine Foldback (`beta_fb = 0`):
    For ANY `V_bus > 0` when `p.beta_fb = 0`, `T_eq = m52_linearFoldbackEquilibriumTemp p V_bus`
    is the unique dead-short equilibrium, strictly satisfies `p.T_amb < T_eq < p.T_cutoff` with
    closed-form thermal safety margin
    `p.T_cutoff - T_eq = (p.K_th * sq (p.T_cutoff - p.T_amb)) / (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus) > 0`,
    and clamps steady-state dead-short power to
    `P_fault_ss = (p.K_th * (p.T_cutoff - p.T_amb) * (p.G_nom * sq V_bus)) / (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus) < p.K_th * (p.T_cutoff - p.T_amb)`. -/
theorem invented_efuse_linear_foldback_closed_form_equilibrium
    (p : m52_FoldbackEFuseParams F) (V_bus : F)
    (hb0 : p.beta_fb = 0) (hV : (0 : F) < V_bus) :
    let T_eq := m52_linearFoldbackEquilibriumTemp p V_bus
    let D := p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus
    m52_IsDeadShortEquilibrium p V_bus T_eq ∧
    (p.T_amb < T_eq ∧ T_eq < p.T_cutoff) ∧
    (p.T_cutoff - T_eq = (p.K_th * sq (p.T_cutoff - p.T_amb)) / D) ∧
    (m52_efuseConductance p T_eq * sq V_bus =
      (p.K_th * (p.T_cutoff - p.T_amb) * (p.G_nom * sq V_bus)) / D ∧
     m52_efuseConductance p T_eq * sq V_bus < p.K_th * (p.T_cutoff - p.T_amb)) := by
  let d : F := p.T_cutoff - p.T_amb
  let GV : F := p.G_nom * sq V_bus
  let D : F := p.K_th * d + GV
  have hd_pos : (0 : F) < d := sub_pos_of_lt p.h_Tcut
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hV_ne : V_bus ≠ 0 := ne_of_gt hV
  have hGV_pos : (0 : F) < GV := OrderedField.mul_pos p.h_Gnom (sq_pos_of_ne_zero hV_ne)
  have hKd_pos : (0 : F) < p.K_th * d := OrderedField.mul_pos p.h_Kth hd_pos
  have hD_pos : (0 : F) < D := add_pos hKd_pos hGV_pos
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  let T_eq : F := m52_linearFoldbackEquilibriumTemp p V_bus
  have h_Teq_sub_amb : T_eq - p.T_amb = (GV * d) / D := by
    show (p.T_amb + (GV * d) / D) - p.T_amb = (GV * d) / D
    rw [add_comm p.T_amb _, add_sub_cancel]
  have h_amb_lt : p.T_amb < T_eq := by
    apply lt_of_sub_pos
    rw [h_Teq_sub_amb]
    exact div_pos (OrderedField.mul_pos hGV_pos hd_pos) hD_pos
  have h_cut_sub : p.T_cutoff - T_eq = (p.K_th * sq d) / D := by
    have hsplit : p.T_cutoff - T_eq = d - (T_eq - p.T_amb) := by
      unfold d
      rw [sub_eq_add_neg (p.T_cutoff - p.T_amb) (T_eq - p.T_amb), neg_sub,
          sub_add_sub_cancel p.T_cutoff p.T_amb T_eq]
    rw [hsplit, h_Teq_sub_amb]
    have hdD : d = (D * d) / D := by
      rw [mul_comm D d]
      exact (mul_div_cancel_right d hD_ne).symm
    calc d - (GV * d) / D
      _ = (D * d) / D - (GV * d) / D := by rw [← hdD]
      _ = (D * d - GV * d) / D := (m52_sub_div _ _ _).symm
      _ = ((p.K_th * d) * d) / D := by
          unfold D
          rw [add_mul (p.K_th * d) GV d, add_sub_cancel]
      _ = (p.K_th * sq d) / D := by
          unfold sq
          rw [mul_assoc]
  have h_lt_cut : T_eq < p.T_cutoff := by
    apply lt_of_sub_pos
    rw [h_cut_sub]
    exact div_pos (OrderedField.mul_pos p.h_Kth (sq_pos_of_ne_zero hd_ne)) hD_pos
  have h_denom_b0 : m52_efuseDenom p T_eq = d := by
    unfold m52_efuseDenom
    rw [hb0, zero_mul, add_zero]
  have h_G_Teq : m52_efuseConductance p T_eq = (p.G_nom * (p.K_th * d)) / D := by
    unfold m52_efuseConductance
    rw [h_denom_b0, h_cut_sub]
    apply (m52_div_eq_div_iff hd_ne hD_ne).mpr
    unfold sq
    calc (p.G_nom * ((p.K_th * (d * d)) / D)) * D
      _ = p.G_nom * (((p.K_th * (d * d)) / D) * D) := mul_assoc _ _ _
      _ = p.G_nom * (p.K_th * (d * d)) := by rw [div_mul_cancel _ hD_ne]
      _ = (p.G_nom * (p.K_th * d)) * d := by
          rw [← mul_assoc p.K_th d d, ← mul_assoc p.G_nom (p.K_th * d) d]
  have h_P_eq : m52_efuseConductance p T_eq * sq V_bus = (p.K_th * d * GV) / D := by
    rw [h_G_Teq, m52_div_mul_eq_mul_div]
    apply congrArg (fun z => z / D)
    unfold GV
    rw [mul_comm p.G_nom (p.K_th * d), mul_assoc (p.K_th * d) p.G_nom (sq V_bus)]
  have h_bal : m52_efuseConductance p T_eq * sq V_bus = p.K_th * (T_eq - p.T_amb) := by
    rw [h_P_eq, h_Teq_sub_amb, ← m52_mul_div_assoc p.K_th (GV * d) D]
    apply congrArg (fun z => z / D)
    rw [mul_comm GV d, ← mul_assoc p.K_th d GV]
  have h_P_clamp : m52_efuseConductance p T_eq * sq V_bus < p.K_th * d := by
    rw [h_P_eq]
    apply (m52_div_lt_iff_of_pos hD_pos).mpr
    unfold D
    rw [mul_add (p.K_th * d) (p.K_th * d) GV]
    have h0 : (0 : F) + (p.K_th * d) * GV < sq (p.K_th * d) + (p.K_th * d) * GV :=
      m52_add_lt_add_right (sq_pos_of_ne_zero (ne_of_gt hKd_pos)) ((p.K_th * d) * GV)
    rw [zero_add] at h0
    exact h0
  exact ⟨⟨le_of_lt h_amb_lt, le_of_lt h_lt_cut, h_bal⟩,
         ⟨h_amb_lt, h_lt_cut⟩,
         h_cut_sub,
         ⟨h_P_eq, h_P_clamp⟩⟩

/-- **Flagship Theorem 52.7 (`invented_efuse_dead_short_equilibrium_and_power_clamp`)**:
    **Theorem 2 — Universal Dead-Short Steady-State Power Clamp, Uniqueness & `beta_fb` Gain Monotonicity**:
    For ANY `p : m52_FoldbackEFuseParams F` (`beta_fb ≥ 0`) and ANY bus voltage `V_bus > 0`:
    1. Every dead-short equilibrium `T_eq` (`m52_IsDeadShortEquilibrium p V_bus T_eq`) strictly lies inside
       the Safe Operating Area `p.T_amb < T_eq < p.T_cutoff`;
    2. **Universal voltage-independent steady-state fault power ceiling**:
       `P_fault_ss = m52_efuseConductance p T_eq * sq V_bus < p.K_th * (p.T_cutoff - p.T_amb)`
       regardless of how large `V_bus` is (even kilovolt surges!);
    3. **Equilibrium Uniqueness**: At any fixed `V_bus > 0`, the dead-short equilibrium `T_eq` is unique;
    4. **Strict `beta_fb` Foldback Gain Monotonicity**: If two `eFuse` designs `p1, p2` share
       `(T_amb, T_cutoff, G_nom, K_th)` with `p1.beta_fb < p2.beta_fb`, then at ANY `V_bus > 0`:
       - Equilibrium temperature drops strictly: `T_eq2 < T_eq1`,
       - Steady-state fault dissipation drops strictly:
         `m52_efuseConductance p2 T_eq2 * sq V_bus < m52_efuseConductance p T_eq1 * sq V_bus`,
       - Steady-state short-circuit current drops strictly:
         `m52_efuseConductance p2 T_eq2 * V_bus < m52_efuseConductance p T_eq1 * V_bus`! -/
theorem invented_efuse_dead_short_equilibrium_and_power_clamp
    (p : m52_FoldbackEFuseParams F) (V_bus : F) (hV : (0 : F) < V_bus) :
    (∀ T_eq : F, m52_IsDeadShortEquilibrium p V_bus T_eq →
      p.T_amb < T_eq ∧
      T_eq < p.T_cutoff ∧
      m52_efuseConductance p T_eq * sq V_bus < p.K_th * (p.T_cutoff - p.T_amb)) ∧
    (∀ T_eq1 T_eq2 : F,
      m52_IsDeadShortEquilibrium p V_bus T_eq1 →
      m52_IsDeadShortEquilibrium p V_bus T_eq2 →
      T_eq1 = T_eq2) ∧
    (∀ (p2 : m52_FoldbackEFuseParams F) (T_eq1 T_eq2 : F),
      p2.T_amb = p.T_amb →
      p2.T_cutoff = p.T_cutoff →
      p2.G_nom = p.G_nom →
      p2.K_th = p.K_th →
      p.beta_fb < p2.beta_fb →
      m52_IsDeadShortEquilibrium p V_bus T_eq1 →
      m52_IsDeadShortEquilibrium p2 V_bus T_eq2 →
      T_eq2 < T_eq1 ∧
      m52_efuseConductance p2 T_eq2 * sq V_bus < m52_efuseConductance p T_eq1 * sq V_bus ∧
      m52_efuseConductance p2 T_eq2 * V_bus < m52_efuseConductance p T_eq1 * V_bus) := by
  have hV_ne : V_bus ≠ 0 := ne_of_gt hV
  have hsqV : (0 : F) < sq V_bus := sq_pos_of_ne_zero hV_ne
  have h_interior :
      ∀ (q : m52_FoldbackEFuseParams F) (T_eq : F),
        m52_IsDeadShortEquilibrium q V_bus T_eq →
        q.T_amb < T_eq ∧ T_eq < q.T_cutoff := by
    intro q T_eq heq
    have h_amb_lt : q.T_amb < T_eq := by
      cases (le_iff_lt_or_eq q.T_amb T_eq).mp heq.ge_amb with
      | inl hlt => exact hlt
      | inr heq_amb =>
        have hb := heq.balance
        rw [← heq_amb, m52_efuseConductance_at_amb q, sub_self, mul_zero] at hb
        have hpos : (0 : F) < q.G_nom * sq V_bus := OrderedField.mul_pos q.h_Gnom hsqV
        rw [hb] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
    have h_lt_cut : T_eq < q.T_cutoff := by
      cases (le_iff_lt_or_eq T_eq q.T_cutoff).mp heq.le_cutoff with
      | inl hlt => exact hlt
      | inr heq_cut =>
        have hb := heq.balance
        rw [heq_cut, m52_efuseConductance_at_cutoff q, zero_mul] at hb
        have hpos : (0 : F) < q.K_th * (q.T_cutoff - q.T_amb) :=
          OrderedField.mul_pos q.h_Kth (sub_pos_of_lt q.h_Tcut)
        rw [← hb] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
    exact ⟨h_amb_lt, h_lt_cut⟩
  have h_quad_compare :
      ∀ (p2 : m52_FoldbackEFuseParams F) (T_eq1 T_eq2 : F),
        p2.T_amb = p.T_amb →
        p2.T_cutoff = p.T_cutoff →
        p2.G_nom = p.G_nom →
        p2.K_th = p.K_th →
        m52_IsDeadShortEquilibrium p V_bus T_eq1 →
        m52_IsDeadShortEquilibrium p2 V_bus T_eq2 →
        (p.K_th * p2.beta_fb * ((T_eq2 - p.T_amb) + (T_eq1 - p.T_amb)) +
          (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus)) * (T_eq2 - T_eq1) +
        p.K_th * (p2.beta_fb - p.beta_fb) * sq (T_eq1 - p.T_amb) = 0 := by
    intro p2 T_eq1 T_eq2 hTamb hTcut hGnom hKth heq1 heq2
    have hq1 := m52_equilibrium_quadratic_form p heq1
    have hq2 := m52_equilibrium_quadratic_form p2 heq2
    rw [hTamb, hTcut, hGnom, hKth] at hq2
    let x1 : F := T_eq1 - p.T_amb
    let x2 : F := T_eq2 - p.T_amb
    let A : F := p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus
    have hdiff0 :
        (p.K_th * p2.beta_fb * sq x2 + A * x2) -
          (p.K_th * p.beta_fb * sq x1 + A * x1) = 0 := by
      change (p.K_th * p2.beta_fb * sq (T_eq2 - p.T_amb) + A * (T_eq2 - p.T_amb)) -
             (p.K_th * p.beta_fb * sq (T_eq1 - p.T_amb) + A * (T_eq1 - p.T_amb)) = 0
      rw [hq2, hq1, sub_self]
    have hx21 : T_eq2 - T_eq1 = x2 - x1 := by
      unfold x2 x1
      rw [sub_eq_add_neg (T_eq2 - p.T_amb) (T_eq1 - p.T_amb), neg_sub,
          sub_add_sub_cancel T_eq2 p.T_amb T_eq1]
    have hsq_diff : sq x2 - sq x1 = (x2 + x1) * (x2 - x1) := by
      unfold sq
      calc x2 * x2 - x1 * x1
        _ = (x2 * x2 - x2 * x1) + (x2 * x1 - x1 * x1) :=
            (sub_add_sub_cancel (x2 * x2) (x2 * x1) (x1 * x1)).symm
        _ = (x2 * x2 - x2 * x1) + (x1 * x2 - x1 * x1) := by rw [mul_comm x2 x1]
        _ = x2 * (x2 - x1) + x1 * (x2 - x1) := by rw [← mul_sub, ← mul_sub]
        _ = (x2 + x1) * (x2 - x1) := (add_mul x2 x1 (x2 - x1)).symm
    have hquad_split :
        p.K_th * p2.beta_fb * sq x2 - p.K_th * p.beta_fb * sq x1 =
          (p.K_th * p2.beta_fb * (x2 + x1)) * (x2 - x1) +
            p.K_th * (p2.beta_fb - p.beta_fb) * sq x1 := by
      calc p.K_th * p2.beta_fb * sq x2 - p.K_th * p.beta_fb * sq x1
        _ = (p.K_th * p2.beta_fb * sq x2 - p.K_th * p2.beta_fb * sq x1) +
              (p.K_th * p2.beta_fb * sq x1 - p.K_th * p.beta_fb * sq x1) :=
            (sub_add_sub_cancel _ (p.K_th * p2.beta_fb * sq x1) _).symm
        _ = (p.K_th * p2.beta_fb) * (sq x2 - sq x1) +
              (p.K_th * p2.beta_fb - p.K_th * p.beta_fb) * sq x1 := by
            rw [← mul_sub, ← sub_mul]
        _ = (p.K_th * p2.beta_fb * (x2 + x1)) * (x2 - x1) +
              p.K_th * (p2.beta_fb - p.beta_fb) * sq x1 := by
            rw [hsq_diff, ← mul_assoc (p.K_th * p2.beta_fb) (x2 + x1) (x2 - x1), ← mul_sub]
    rw [hx21]
    calc (p.K_th * p2.beta_fb * (x2 + x1) + A) * (x2 - x1) +
           p.K_th * (p2.beta_fb - p.beta_fb) * sq x1
      _ = ((p.K_th * p2.beta_fb * (x2 + x1)) * (x2 - x1) +
            p.K_th * (p2.beta_fb - p.beta_fb) * sq x1) + A * (x2 - x1) := by
          rw [add_mul (p.K_th * p2.beta_fb * (x2 + x1)) A (x2 - x1),
              add_assoc _ (A * (x2 - x1)) _,
              add_comm (A * (x2 - x1)) _, ← add_assoc]
      _ = (p.K_th * p2.beta_fb * sq x2 - p.K_th * p.beta_fb * sq x1) +
            (A * x2 - A * x1) := by rw [← hquad_split, mul_sub]
      _ = (p.K_th * p2.beta_fb * sq x2 + A * x2) -
            (p.K_th * p.beta_fb * sq x1 + A * x1) := sub_add_sub_comm _ _ _ _
      _ = 0 := hdiff0
  refine ⟨?_, ?_, ?_⟩
  · intro T_eq heq
    have hint := h_interior p T_eq heq
    have hP : m52_efuseConductance p T_eq * sq V_bus < p.K_th * (p.T_cutoff - p.T_amb) := by
      rw [heq.balance]
      exact mul_lt_mul_of_pos_left (m52_sub_lt_sub_right hint.2 p.T_amb) p.h_Kth
    exact ⟨hint.1, hint.2, hP⟩
  · intro T_eq1 T_eq2 heq1 heq2
    have hcmp := h_quad_compare p T_eq1 T_eq2 rfl rfl rfl rfl heq1 heq2
    rw [sub_self p.beta_fb, mul_zero, zero_mul, add_zero] at hcmp
    have hint1 := h_interior p T_eq1 heq1
    have hint2 := h_interior p T_eq2 heq2
    have hx_sum_pos : (0 : F) < (T_eq2 - p.T_amb) + (T_eq1 - p.T_amb) :=
      add_pos (sub_pos_of_lt hint2.1) (sub_pos_of_lt hint1.1)
    have hcoeff_pos :
        (0 : F) < p.K_th * p.beta_fb * ((T_eq2 - p.T_amb) + (T_eq1 - p.T_amb)) +
          (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus) :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (le_of_lt p.h_Kth) p.h_beta) (le_of_lt hx_sum_pos))
        (add_pos
          (OrderedField.mul_pos p.h_Kth (sub_pos_of_lt p.h_Tcut))
          (OrderedField.mul_pos p.h_Gnom hsqV))
    have hzero_rhs :
        (p.K_th * p.beta_fb * ((T_eq2 - p.T_amb) + (T_eq1 - p.T_amb)) +
          (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus)) * (T_eq2 - T_eq1) =
        (p.K_th * p.beta_fb * ((T_eq2 - p.T_amb) + (T_eq1 - p.T_amb)) +
          (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus)) * 0 := by
      rw [mul_zero]
      exact hcmp
    have hsub0 : T_eq2 - T_eq1 = 0 :=
      m52_eq_of_mul_left_cancel (ne_of_gt hcoeff_pos) hzero_rhs
    exact (sub_eq_zero_iff.mp hsub0).symm
  · intro p2 T_eq1 T_eq2 hTamb hTcut hGnom hKth hbeta_lt heq1 heq2
    have hcmp := h_quad_compare p2 T_eq1 T_eq2 hTamb hTcut hGnom hKth heq1 heq2
    have hint1 := h_interior p T_eq1 heq1
    have hint2 := h_interior p2 T_eq2 heq2
    rw [hTamb] at hint2
    have hx1_pos : (0 : F) < T_eq1 - p.T_amb := sub_pos_of_lt hint1.1
    have hx_sum_pos : (0 : F) < (T_eq2 - p.T_amb) + (T_eq1 - p.T_amb) :=
      add_pos (sub_pos_of_lt hint2.1) hx1_pos
    have hcoeff_pos :
        (0 : F) < p.K_th * p2.beta_fb * ((T_eq2 - p.T_amb) + (T_eq1 - p.T_amb)) +
          (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus) :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (le_of_lt p.h_Kth) p2.h_beta) (le_of_lt hx_sum_pos))
        (add_pos
          (OrderedField.mul_pos p.h_Kth (sub_pos_of_lt p.h_Tcut))
          (OrderedField.mul_pos p.h_Gnom hsqV))
    have hshift_pos : (0 : F) < p.K_th * (p2.beta_fb - p.beta_fb) * sq (T_eq1 - p.T_amb) :=
      OrderedField.mul_pos
        (OrderedField.mul_pos p.h_Kth (sub_pos_of_lt hbeta_lt))
        (sq_pos_of_ne_zero (ne_of_gt hx1_pos))
    have hprod_neg :
        (p.K_th * p2.beta_fb * ((T_eq2 - p.T_amb) + (T_eq1 - p.T_amb)) +
          (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus)) * (T_eq2 - T_eq1) <
        (p.K_th * p2.beta_fb * ((T_eq2 - p.T_amb) + (T_eq1 - p.T_amb)) +
          (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus)) * 0 := by
      rw [mul_zero]
      have hneg :
          (p.K_th * p2.beta_fb * ((T_eq2 - p.T_amb) + (T_eq1 - p.T_amb)) +
            (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus)) * (T_eq2 - T_eq1) =
          -(p.K_th * (p2.beta_fb - p.beta_fb) * sq (T_eq1 - p.T_amb)) := by
        rw [add_comm] at hcmp
        exact eq_neg_of_add_eq_zero hcmp
      rw [hneg]
      have ha := OrderedField.add_lt_add_left hshift_pos
        (-(p.K_th * (p2.beta_fb - p.beta_fb) * sq (T_eq1 - p.T_amb)))
      rw [add_zero, neg_add_cancel] at ha
      exact ha
    have hdiff_neg : T_eq2 - T_eq1 < 0 :=
      m52_lt_of_mul_lt_mul_left hprod_neg hcoeff_pos
    have hT_lt : T_eq2 < T_eq1 := by
      have ha := m52_add_lt_add_right hdiff_neg T_eq1
      rw [sub_add_cancel, zero_add] at ha
      exact ha
    have hP_lt :
        m52_efuseConductance p2 T_eq2 * sq V_bus < m52_efuseConductance p T_eq1 * sq V_bus := by
      rw [heq2.balance, heq1.balance, hKth, hTamb]
      exact mul_lt_mul_of_pos_left (m52_sub_lt_sub_right hT_lt p.T_amb) p.h_Kth
    have hI_lt :
        m52_efuseConductance p2 T_eq2 * V_bus < m52_efuseConductance p T_eq1 * V_bus := by
      have hrew1 : m52_efuseConductance p2 T_eq2 * sq V_bus =
          (m52_efuseConductance p2 T_eq2 * V_bus) * V_bus := by
        unfold sq
        rw [mul_assoc]
      have hrew2 : m52_efuseConductance p T_eq1 * sq V_bus =
          (m52_efuseConductance p T_eq1 * V_bus) * V_bus := by
        unfold sq
        rw [mul_assoc]
      rw [hrew1, hrew2] at hP_lt
      exact m52_lt_of_mul_lt_mul_right hP_lt hV
    exact ⟨hT_lt, hP_lt, hI_lt⟩

/-! ### 52.6 Theorem 3 — Low-Loss Nominal Insertion Drop vs. `1 / V_bus` Short-Circuit Current Foldback -/

/-- Nominal series insertion voltage drop `V_drop = I_nom / G_efuse(T_nom)`. -/
def m52_nominalInsertionDrop (p : m52_FoldbackEFuseParams F) (T_nom I_nom : F) : F :=
  I_nom / m52_efuseConductance p T_nom

/-- **Flagship Theorem 52.8 (`invented_efuse_nominal_insertion_loss_vs_fault_blocking_ratio`)**:
    **Theorem 3 — Low-Loss Nominal Conduction vs. `O(1/V_bus)` Inverse-Voltage Fault Current Foldback**:
    1. **Nominal low-loss conduction**: At any nominal temperature `T_nom ∈ [p.T_amb, p.T_cutoff)` and
       nominal load current `I_nom ≥ 0`, exact series insertion voltage drop equals
       `(I_nom / p.G_nom) * ((1 : F) + (((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) / (p.T_cutoff - T_nom))`,
       and whenever self-heating headroom satisfies `T_nom - p.T_amb ≤ eps * (p.T_cutoff - T_nom)` (`eps ≥ 0`),
       insertion drop is strictly bounded by `(I_nom / p.G_nom) * ((1 : F) + ((1 : F) + p.beta_fb) * eps)`;
    2. **Exact two-sided `1 / V_bus` hyperbolic dead-short current squeeze**: Under ANY dead-short
       equilibrium `T_eq` at ANY `V_bus > 0`, steady-state fault current
       `I_fault_ss = m52_efuseConductance p T_eq * V_bus` satisfies:
       `(p.K_th * d) / V_bus - (sq p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * (V_bus * sq V_bus)) < I_fault_ss`
       AND `I_fault_ss < (p.K_th * d) / V_bus` (where `d = p.T_cutoff - p.T_amb`), folding back
       **inversely proportional to `V_bus`** with `O(1 / V_bus^3)` convergence!
    3. **Quadratic Fault-Current Blocking Ratio**: The prospective-to-clamped short-circuit current
       suppression ratio `(p.G_nom * V_bus) / I_fault_ss` strictly exceeds
       `(p.G_nom * sq V_bus) / (p.K_th * (p.T_cutoff - p.T_amb))`! -/
theorem invented_efuse_nominal_insertion_loss_vs_fault_blocking_ratio
    (p : m52_FoldbackEFuseParams F) :
    (∀ T_nom I_nom eps : F,
      p.T_amb ≤ T_nom →
      T_nom < p.T_cutoff →
      (0 : F) ≤ I_nom →
      (0 : F) ≤ eps →
      T_nom - p.T_amb ≤ eps * (p.T_cutoff - T_nom) →
      m52_nominalInsertionDrop p T_nom I_nom =
        (I_nom / p.G_nom) *
          ((1 : F) + (((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) / (p.T_cutoff - T_nom)) ∧
      m52_nominalInsertionDrop p T_nom I_nom ≤
        (I_nom / p.G_nom) * ((1 : F) + ((1 : F) + p.beta_fb) * eps)) ∧
    (∀ V_bus T_eq : F,
      (0 : F) < V_bus →
      m52_IsDeadShortEquilibrium p V_bus T_eq →
      let d := p.T_cutoff - p.T_amb
      let I_fault_ss := m52_efuseConductance p T_eq * V_bus
      (p.K_th * d) / V_bus -
        (sq p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * (V_bus * sq V_bus)) <
          I_fault_ss ∧
      I_fault_ss < (p.K_th * d) / V_bus ∧
      (p.G_nom * sq V_bus) / (p.K_th * d) < (p.G_nom * V_bus) / I_fault_ss) := by
  refine ⟨?_, ?_⟩
  · intro T_nom I_nom eps h_low h_high hI_nn _ h_eps
    have hden_pos : (0 : F) < m52_efuseDenom p T_nom := m52_efuseDenom_pos_of_ge_amb p h_low
    have hden_ne : m52_efuseDenom p T_nom ≠ 0 := ne_of_gt hden_pos
    have hcut_pos : (0 : F) < p.T_cutoff - T_nom := sub_pos_of_lt h_high
    have hcut_ne : p.T_cutoff - T_nom ≠ 0 := ne_of_gt hcut_pos
    have hG_ne : p.G_nom ≠ 0 := ne_of_gt p.h_Gnom
    have hnumG_ne : p.G_nom * (p.T_cutoff - T_nom) ≠ 0 := mul_ne_zero hG_ne hcut_ne
    have h_invG : (1 : F) / m52_efuseConductance p T_nom =
        (1 / p.G_nom) *
          ((1 : F) + (((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) / (p.T_cutoff - T_nom)) := by
      unfold m52_efuseConductance
      rw [m52_one_div_div hnumG_ne hden_ne]
      have h1 : (1 : F) = (p.T_cutoff - T_nom) / (p.T_cutoff - T_nom) := (m52_div_self hcut_ne).symm
      have hrhs :
          (1 / p.G_nom) *
            ((1 : F) + (((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) / (p.T_cutoff - T_nom)) =
          ((p.T_cutoff - T_nom) + ((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) /
            (p.G_nom * (p.T_cutoff - T_nom)) := by
        calc (1 / p.G_nom) *
               ((1 : F) + (((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) / (p.T_cutoff - T_nom))
          _ = (1 / p.G_nom) *
                (((p.T_cutoff - T_nom) + ((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) /
                  (p.T_cutoff - T_nom)) := by
              rw [h1, ← m52_add_div, ← h1]
          _ = ((1 : F) * ((p.T_cutoff - T_nom) + ((1 : F) + p.beta_fb) * (T_nom - p.T_amb))) /
                (p.G_nom * (p.T_cutoff - T_nom)) :=
              m52_div_mul_div_comm 1 p.G_nom _ (p.T_cutoff - T_nom) hG_ne hcut_ne
          _ = ((p.T_cutoff - T_nom) + ((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) /
                (p.G_nom * (p.T_cutoff - T_nom)) := by rw [one_mul]
      rw [hrhs]
      apply congrArg (fun z => z / (p.G_nom * (p.T_cutoff - T_nom)))
      unfold m52_efuseDenom
      calc (p.T_cutoff - p.T_amb) + p.beta_fb * (T_nom - p.T_amb)
        _ = ((p.T_cutoff - T_nom) + (T_nom - p.T_amb)) + p.beta_fb * (T_nom - p.T_amb) := by
            rw [sub_add_sub_cancel p.T_cutoff T_nom p.T_amb]
        _ = (p.T_cutoff - T_nom) + ((1 : F) * (T_nom - p.T_amb) + p.beta_fb * (T_nom - p.T_amb)) := by
            rw [one_mul, add_assoc]
        _ = (p.T_cutoff - T_nom) + ((1 : F) + p.beta_fb) * (T_nom - p.T_amb) := by
            rw [← add_mul]
    have h_drop_eq :
        m52_nominalInsertionDrop p T_nom I_nom =
          (I_nom / p.G_nom) *
            ((1 : F) + (((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) / (p.T_cutoff - T_nom)) := by
      unfold m52_nominalInsertionDrop
      have hid : I_nom / m52_efuseConductance p T_nom =
          I_nom * ((1 : F) / m52_efuseConductance p T_nom) := by
        rw [← m52_mul_div_assoc, mul_one]
      have hid2 : I_nom * (1 / p.G_nom) = I_nom / p.G_nom := by
        rw [← m52_mul_div_assoc, mul_one]
      rw [hid, h_invG, ← mul_assoc I_nom (1 / p.G_nom) _, hid2]
    have h1b_nn : (0 : F) ≤ (1 : F) + p.beta_fb :=
      le_of_lt (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one p.h_beta)
    have h_ratio_le :
        (((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) / (p.T_cutoff - T_nom) ≤
          ((1 : F) + p.beta_fb) * eps := by
      apply (m52_div_le_iff_of_pos hcut_pos).mpr
      rw [mul_assoc ((1 : F) + p.beta_fb) eps (p.T_cutoff - T_nom)]
      exact m52_mul_le_mul_of_nonneg_left h_eps h1b_nn
    have h_drop_le :
        m52_nominalInsertionDrop p T_nom I_nom ≤
          (I_nom / p.G_nom) * ((1 : F) + ((1 : F) + p.beta_fb) * eps) := by
      rw [h_drop_eq]
      exact m52_mul_le_mul_of_nonneg_left
        (hyst_add_le_add (le_refl (1 : F)) h_ratio_le)
        (m52_div_nonneg hI_nn p.h_Gnom)
    exact ⟨h_drop_eq, h_drop_le⟩
  · intro V_bus T_eq hV heq
    let d : F := p.T_cutoff - p.T_amb
    let I_ss : F := m52_efuseConductance p T_eq * V_bus
    have h_thm2 := (invented_efuse_dead_short_equilibrium_and_power_clamp p V_bus hV).1 T_eq heq
    have h_amb_lt : p.T_amb < T_eq := h_thm2.1
    have h_lt_cut : T_eq < p.T_cutoff := h_thm2.2.1
    have hd_pos : (0 : F) < d := sub_pos_of_lt p.h_Tcut
    have hV_ne : V_bus ≠ 0 := ne_of_gt hV
    have hsqV : (0 : F) < sq V_bus := sq_pos_of_ne_zero hV_ne
    have h_Iss_eq : I_ss = (p.K_th * (T_eq - p.T_amb)) / V_bus := by
      apply (eq_div_iff_mul_eq hV_ne).mpr
      unfold I_ss
      calc V_bus * (m52_efuseConductance p T_eq * V_bus)
        _ = m52_efuseConductance p T_eq * sq V_bus := by
            unfold sq
            rw [← mul_assoc, mul_comm V_bus (m52_efuseConductance p T_eq), mul_assoc]
        _ = p.K_th * (T_eq - p.T_amb) := heq.balance
    have h_Iss_pos : (0 : F) < I_ss := by
      rw [h_Iss_eq]
      exact div_pos (OrderedField.mul_pos p.h_Kth (sub_pos_of_lt h_amb_lt)) hV
    have h_Iss_upper : I_ss < (p.K_th * d) / V_bus := by
      rw [h_Iss_eq]
      apply (m52_div_lt_iff_of_pos hV).mpr
      rw [div_mul_cancel _ hV_ne]
      exact mul_lt_mul_of_pos_left (m52_sub_lt_sub_right h_lt_cut p.T_amb) p.h_Kth
    have h_gap : (p.K_th * d) / V_bus - I_ss = (p.K_th * (p.T_cutoff - T_eq)) / V_bus := by
      rw [h_Iss_eq, ← m52_sub_div, ← mul_sub]
      apply congrArg (fun z => (p.K_th * z) / V_bus)
      unfold d
      rw [sub_eq_add_neg (p.T_cutoff - p.T_amb) (T_eq - p.T_amb), neg_sub,
          sub_add_sub_cancel p.T_cutoff p.T_amb T_eq]
    have h_cut_margin_lt :
        p.T_cutoff - T_eq <
          (p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * sq V_bus) := by
      have hden_pos : (0 : F) < m52_efuseDenom p T_eq := m52_efuseDenom_pos_of_ge_amb p heq.ge_amb
      have hden_ne : m52_efuseDenom p T_eq ≠ 0 := ne_of_gt hden_pos
      have hraw : (p.G_nom * sq V_bus) * (p.T_cutoff - T_eq) =
          p.K_th * ((T_eq - p.T_amb) * m52_efuseDenom p T_eq) := by
        have hb := heq.balance
        unfold m52_efuseConductance at hb
        rw [m52_div_mul_eq_mul_div] at hb
        have hm : (((p.G_nom * (p.T_cutoff - T_eq)) * sq V_bus) / m52_efuseDenom p T_eq) *
            m52_efuseDenom p T_eq =
            (p.K_th * (T_eq - p.T_amb)) * m52_efuseDenom p T_eq := by rw [hb]
        rw [div_mul_cancel _ hden_ne] at hm
        calc (p.G_nom * sq V_bus) * (p.T_cutoff - T_eq)
          _ = (p.G_nom * (p.T_cutoff - T_eq)) * sq V_bus := by
              rw [mul_assoc p.G_nom (sq V_bus) _, mul_comm (sq V_bus) _, ← mul_assoc]
          _ = (p.K_th * (T_eq - p.T_amb)) * m52_efuseDenom p T_eq := hm
          _ = p.K_th * ((T_eq - p.T_amb) * m52_efuseDenom p T_eq) := mul_assoc _ _ _
      let x : F := T_eq - p.T_amb
      have hx_lt_d : x < d := m52_sub_lt_sub_right h_lt_cut p.T_amb
      have hden_le : m52_efuseDenom p T_eq ≤ ((1 : F) + p.beta_fb) * d := by
        unfold m52_efuseDenom
        have hbx : p.beta_fb * x ≤ p.beta_fb * d :=
          m52_mul_le_mul_of_nonneg_left (le_of_lt hx_lt_d) p.h_beta
        have hsum : d + p.beta_fb * x ≤ d + p.beta_fb * d :=
          hyst_add_le_add (le_refl d) hbx
        have hr : d + p.beta_fb * d = ((1 : F) + p.beta_fb) * d := by
          rw [add_mul, one_mul]
        rw [← hr]
        exact hsum
      have hprod_lt : x * m52_efuseDenom p T_eq < ((1 : F) + p.beta_fb) * sq d := by
        have h1 : x * m52_efuseDenom p T_eq ≤ x * (((1 : F) + p.beta_fb) * d) :=
          m52_mul_le_mul_of_nonneg_left hden_le (le_of_lt (sub_pos_of_lt h_amb_lt))
        have h1bd_pos : (0 : F) < ((1 : F) + p.beta_fb) * d :=
          OrderedField.mul_pos
            (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one p.h_beta) hd_pos
        have h2 : x * (((1 : F) + p.beta_fb) * d) < d * (((1 : F) + p.beta_fb) * d) :=
          mul_lt_mul_of_pos_right hx_lt_d h1bd_pos
        have hr : d * (((1 : F) + p.beta_fb) * d) = ((1 : F) + p.beta_fb) * sq d := by
          unfold sq
          rw [← mul_assoc d ((1 : F) + p.beta_fb) d,
              mul_comm d ((1 : F) + p.beta_fb), mul_assoc]
        rw [hr] at h2
        exact m52_lt_of_le_of_lt h1 h2
      have hGV_pos : (0 : F) < p.G_nom * sq V_bus := OrderedField.mul_pos p.h_Gnom hsqV
      apply (m52_lt_div_iff_of_pos hGV_pos).mpr
      rw [mul_comm (p.T_cutoff - T_eq) (p.G_nom * sq V_bus), hraw, mul_assoc p.K_th _ (sq d)]
      exact mul_lt_mul_of_pos_left hprod_lt p.h_Kth
    have h_gap_lt :
        (p.K_th * d) / V_bus - I_ss <
          (sq p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * (V_bus * sq V_bus)) := by
      rw [h_gap]
      have hGV_ne : p.G_nom * sq V_bus ≠ 0 :=
        ne_of_gt (OrderedField.mul_pos p.h_Gnom hsqV)
      have hm := mul_lt_mul_of_pos_left h_cut_margin_lt p.h_Kth
      have hm_div := (m52_div_lt_iff_of_pos hV).mpr (by
        have h1 := mul_lt_mul_of_pos_right hm (inv_pos hV)
        rw [← div_eq_mul_inv (p.K_th * (p.T_cutoff - T_eq)) V_bus,
            ← div_eq_mul_inv _ V_bus] at h1
        have h2 := mul_lt_mul_of_pos_right h1 hV
        rw [div_mul_cancel _ hV_ne] at h2
        exact h2)
      have hrhs_simp :
          (p.K_th * ((p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * sq V_bus))) / V_bus =
            (sq p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * (V_bus * sq V_bus)) := by
        have h1 :
            p.K_th * ((p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * sq V_bus)) =
              (sq p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * sq V_bus) := by
          rw [← m52_mul_div_assoc]
          apply congrArg (fun z => z / (p.G_nom * sq V_bus))
          unfold sq
          rw [← mul_assoc p.K_th (p.K_th * ((1 : F) + p.beta_fb)) (d * d),
              ← mul_assoc p.K_th p.K_th ((1 : F) + p.beta_fb)]
        have h2 : (1 : F) / V_bus = inv V_bus := by
          rw [div_eq_mul_inv, one_mul]
        rw [h1, div_eq_mul_inv _ V_bus, ← h2,
            m52_div_mul_div_comm _ (p.G_nom * sq V_bus) 1 V_bus hGV_ne hV_ne,
            mul_one, mul_assoc p.G_nom (sq V_bus) V_bus, mul_comm (sq V_bus) V_bus]
      rw [hrhs_simp] at hm_div
      exact hm_div
    have h_Iss_lower :
        (p.K_th * d) / V_bus -
          (sq p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * (V_bus * sq V_bus)) <
        I_ss := by
      let E : F := (sq p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * (V_bus * sq V_bus))
      change (p.K_th * d) / V_bus - E < I_ss
      change (p.K_th * d) / V_bus - I_ss < E at h_gap_lt
      have ha := m52_add_lt_add_right (m52_add_lt_add_right h_gap_lt I_ss) (-E)
      rw [sub_add_cancel, ← sub_eq_add_neg ((p.K_th * d) / V_bus) E,
          add_assoc E I_ss (-E), add_comm I_ss (-E), ← add_assoc E (-E) I_ss,
          add_neg_cancel, zero_add] at ha
      exact ha
    have h_block :
        (p.G_nom * sq V_bus) / (p.K_th * d) < (p.G_nom * V_bus) / I_ss := by
      have hKd_pos : (0 : F) < p.K_th * d := OrderedField.mul_pos p.h_Kth hd_pos
      apply (m52_lt_div_iff_of_pos h_Iss_pos).mpr
      have hm := mul_lt_mul_of_pos_left h_Iss_upper
        (div_pos (OrderedField.mul_pos p.h_Gnom hsqV) hKd_pos)
      have hrhs_cancel :
          ((p.G_nom * sq V_bus) / (p.K_th * d)) * ((p.K_th * d) / V_bus) = p.G_nom * V_bus := by
        have hKd_ne : p.K_th * d ≠ 0 := ne_of_gt hKd_pos
        rw [m52_div_mul_div_comm _ (p.K_th * d) (p.K_th * d) V_bus hKd_ne hV_ne]
        unfold sq
        have hnum : (p.G_nom * (V_bus * V_bus)) * (p.K_th * d) =
            (p.G_nom * V_bus) * ((p.K_th * d) * V_bus) := by
          rw [← mul_assoc p.G_nom V_bus V_bus,
              mul_assoc (p.G_nom * V_bus) V_bus (p.K_th * d),
              mul_comm V_bus (p.K_th * d)]
        rw [hnum, mul_div_cancel_right (p.G_nom * V_bus) (mul_ne_zero hKd_ne hV_ne)]
      rw [hrhs_cancel] at hm
      exact hm
    exact ⟨h_Iss_lower, h_Iss_upper, h_block⟩

/-- **Flagship Theorem 52.9 (`invented_efuse_negative_differential_fault_current_foldback`)**:
    True Negative-Differential Short-Circuit Current Foldback for ALL `beta_fb ≥ 0`:
    For ANY two bus voltages `0 < V1 < V2` with dead-short equilibria `T_eq1, T_eq2`:
    1. Higher bus voltage strictly raises equilibrium temperature within the SOA: `T_eq1 < T_eq2 < p.T_cutoff`;
    2. Exact squared fault-current law:
       `sq (m52_efuseConductance p T_eq1 * V1) = (p.K_th * p.G_nom * (T_eq1 - p.T_amb) * (p.T_cutoff - T_eq1)) / m52_efuseDenom p T_eq1`;
    3. Above the midpoint thermal foldback knee `(T_eq1 - p.T_amb) + (T_eq2 - p.T_amb) > p.T_cutoff - p.T_amb`
       (e.g., once `T_eq > (p.T_amb + p.T_cutoff) / 2`), **higher bus voltage `V2 > V1` produces
       STRICTLY LOWER steady-state short-circuit current `I_fault_ss2 < I_fault_ss1`**! -/
theorem invented_efuse_negative_differential_fault_current_foldback
    (p : m52_FoldbackEFuseParams F)
    (V1 V2 T_eq1 T_eq2 : F)
    (hV1 : (0 : F) < V1) (hV12 : V1 < V2)
    (heq1 : m52_IsDeadShortEquilibrium p V1 T_eq1)
    (heq2 : m52_IsDeadShortEquilibrium p V2 T_eq2) :
    T_eq1 < T_eq2 ∧
    sq (m52_efuseConductance p T_eq1 * V1) =
      (p.K_th * p.G_nom * (T_eq1 - p.T_amb) * (p.T_cutoff - T_eq1)) / m52_efuseDenom p T_eq1 ∧
    (p.T_cutoff - p.T_amb < (T_eq1 - p.T_amb) + (T_eq2 - p.T_amb) →
      m52_efuseConductance p T_eq2 * V2 < m52_efuseConductance p T_eq1 * V1) := by
  have hV2 : (0 : F) < V2 := OrderedField.lt_trans hV1 hV12
  have h1_int := (invented_efuse_dead_short_equilibrium_and_power_clamp p V1 hV1).1 T_eq1 heq1
  have h2_int := (invented_efuse_dead_short_equilibrium_and_power_clamp p V2 hV2).1 T_eq2 heq2
  let d : F := p.T_cutoff - p.T_amb
  let x1 : F := T_eq1 - p.T_amb
  let x2 : F := T_eq2 - p.T_amb
  have hd_pos : (0 : F) < d := sub_pos_of_lt p.h_Tcut
  have hx1_pos : (0 : F) < x1 := sub_pos_of_lt h1_int.1
  have hx2_pos : (0 : F) < x2 := sub_pos_of_lt h2_int.1
  have hsqV_lt : sq V1 < sq V2 := by
    unfold sq
    exact OrderedField.lt_trans
      (mul_lt_mul_of_pos_left hV12 hV1)
      (mul_lt_mul_of_pos_right hV12 hV2)
  have h_rearr :
      ∀ (V T_eq : F), m52_IsDeadShortEquilibrium p V T_eq →
        p.K_th * p.beta_fb * sq (T_eq - p.T_amb) + (p.K_th * d) * (T_eq - p.T_amb) =
          p.G_nom * (d - (T_eq - p.T_amb)) * sq V := by
    intro V T_eq heq
    have hq := m52_equilibrium_quadratic_form p heq
    change p.K_th * p.beta_fb * sq (T_eq - p.T_amb) +
        (p.K_th * d + p.G_nom * sq V) * (T_eq - p.T_amb) = p.G_nom * d * sq V at hq
    calc p.K_th * p.beta_fb * sq (T_eq - p.T_amb) + (p.K_th * d) * (T_eq - p.T_amb)
      _ = (p.K_th * p.beta_fb * sq (T_eq - p.T_amb) +
            (p.K_th * d + p.G_nom * sq V) * (T_eq - p.T_amb)) -
          (p.G_nom * sq V) * (T_eq - p.T_amb) := by
          rw [add_mul (p.K_th * d) (p.G_nom * sq V) (T_eq - p.T_amb),
              ← add_assoc, add_sub_cancel]
      _ = p.G_nom * d * sq V - (p.G_nom * sq V) * (T_eq - p.T_amb) := by rw [hq]
      _ = p.G_nom * (d - (T_eq - p.T_amb)) * sq V := by
          have hr : (p.G_nom * sq V) * (T_eq - p.T_amb) = p.G_nom * (T_eq - p.T_amb) * sq V := by
            rw [mul_assoc p.G_nom (sq V) _, mul_comm (sq V) _, ← mul_assoc]
          rw [hr, ← sub_mul, ← mul_sub]
  have hr1 := h_rearr V1 T_eq1 heq1
  have hr2 := h_rearr V2 T_eq2 heq2
  have hcut1_eq : d - x1 = p.T_cutoff - T_eq1 := by
    unfold d x1
    rw [sub_eq_add_neg (p.T_cutoff - p.T_amb) (T_eq1 - p.T_amb), neg_sub,
        sub_add_sub_cancel p.T_cutoff p.T_amb T_eq1]
  have hT12 : T_eq1 < T_eq2 := by
    have hdiff_id :
        (p.K_th * p.beta_fb * (x2 + x1) + p.K_th * d + p.G_nom * sq V2) * (x2 - x1) =
          (p.G_nom * (d - x1)) * (sq V2 - sq V1) := by
      have hsq_d : sq x2 - sq x1 = (x2 + x1) * (x2 - x1) := by
        unfold sq
        calc x2 * x2 - x1 * x1
          _ = (x2 * x2 - x2 * x1) + (x2 * x1 - x1 * x1) :=
              (sub_add_sub_cancel (x2 * x2) (x2 * x1) (x1 * x1)).symm
          _ = (x2 * x2 - x2 * x1) + (x1 * x2 - x1 * x1) := by rw [mul_comm x2 x1]
          _ = x2 * (x2 - x1) + x1 * (x2 - x1) := by rw [← mul_sub, ← mul_sub]
          _ = (x2 + x1) * (x2 - x1) := (add_mul x2 x1 (x2 - x1)).symm
      have hlhs_split :
          (p.K_th * p.beta_fb * sq x2 + (p.K_th * d) * x2) -
            (p.K_th * p.beta_fb * sq x1 + (p.K_th * d) * x1) =
          (p.K_th * p.beta_fb * (x2 + x1) + p.K_th * d) * (x2 - x1) := by
        rw [← sub_add_sub_comm, ← mul_sub (p.K_th * p.beta_fb),
            ← mul_sub (p.K_th * d), hsq_d,
            ← mul_assoc (p.K_th * p.beta_fb) (x2 + x1) (x2 - x1), ← add_mul]
      have hrhs_split :
          p.G_nom * (d - x2) * sq V2 - p.G_nom * (d - x1) * sq V1 =
            (p.G_nom * (d - x1)) * (sq V2 - sq V1) - (p.G_nom * sq V2) * (x2 - x1) := by
        have hdx : (d - x2) - (d - x1) = -(x2 - x1) := by
          rw [m52_four_sub_rearrange d x2 d x1, sub_self, zero_add, ← neg_sub x2 x1]
        calc p.G_nom * (d - x2) * sq V2 - p.G_nom * (d - x1) * sq V1
          _ = (p.G_nom * (d - x2) * sq V2 - p.G_nom * (d - x1) * sq V2) +
                (p.G_nom * (d - x1) * sq V2 - p.G_nom * (d - x1) * sq V1) :=
              (sub_add_sub_cancel _ (p.G_nom * (d - x1) * sq V2) _).symm
          _ = ((p.G_nom * ((d - x2) - (d - x1))) * sq V2) +
                (p.G_nom * (d - x1)) * (sq V2 - sq V1) := by
              rw [← sub_mul, ← mul_sub p.G_nom (d - x2) (d - x1), ← mul_sub (p.G_nom * (d - x1))]
          _ = -((p.G_nom * sq V2) * (x2 - x1)) + (p.G_nom * (d - x1)) * (sq V2 - sq V1) := by
              rw [hdx, mul_neg, neg_mul,
                  mul_assoc p.G_nom (x2 - x1) (sq V2),
                  mul_comm (x2 - x1) (sq V2), ← mul_assoc]
          _ = (p.G_nom * (d - x1)) * (sq V2 - sq V1) - (p.G_nom * sq V2) * (x2 - x1) := by
              rw [add_comm, ← sub_eq_add_neg]
      have h_eq_sides :
          (p.K_th * p.beta_fb * (x2 + x1) + p.K_th * d) * (x2 - x1) =
            (p.G_nom * (d - x1)) * (sq V2 - sq V1) - (p.G_nom * sq V2) * (x2 - x1) := by
        rw [← hlhs_split, ← hrhs_split]
        change (p.K_th * p.beta_fb * sq (T_eq2 - p.T_amb) + (p.K_th * d) * (T_eq2 - p.T_amb)) -
               (p.K_th * p.beta_fb * sq (T_eq1 - p.T_amb) + (p.K_th * d) * (T_eq1 - p.T_amb)) =
               p.G_nom * (d - (T_eq2 - p.T_amb)) * sq V2 - p.G_nom * (d - (T_eq1 - p.T_amb)) * sq V1
        rw [hr2, hr1]
      calc (p.K_th * p.beta_fb * (x2 + x1) + p.K_th * d + p.G_nom * sq V2) * (x2 - x1)
        _ = (p.K_th * p.beta_fb * (x2 + x1) + p.K_th * d) * (x2 - x1) +
              (p.G_nom * sq V2) * (x2 - x1) := add_mul _ _ _
        _ = ((p.G_nom * (d - x1)) * (sq V2 - sq V1) - (p.G_nom * sq V2) * (x2 - x1)) +
              (p.G_nom * sq V2) * (x2 - x1) := by rw [h_eq_sides]
        _ = (p.G_nom * (d - x1)) * (sq V2 - sq V1) := sub_add_cancel _ _
    have hrhs_pos : (0 : F) < (p.G_nom * (d - x1)) * (sq V2 - sq V1) := by
      rw [hcut1_eq]
      exact OrderedField.mul_pos
        (OrderedField.mul_pos p.h_Gnom (sub_pos_of_lt h1_int.2.1))
        (sub_pos_of_lt hsqV_lt)
    have hcoeff_pos :
        (0 : F) < p.K_th * p.beta_fb * (x2 + x1) + p.K_th * d + p.G_nom * sq V2 :=
      add_pos
        (add_pos_of_nonneg_of_pos
          (mul_nonneg (mul_nonneg (le_of_lt p.h_Kth) p.h_beta) (le_of_lt (add_pos hx2_pos hx1_pos)))
          (OrderedField.mul_pos p.h_Kth hd_pos))
        (OrderedField.mul_pos p.h_Gnom (sq_pos_of_ne_zero (ne_of_gt hV2)))
    rw [← hdiff_id] at hrhs_pos
    have hx_pos : (0 : F) < x2 - x1 := by
      have h0 : (p.K_th * p.beta_fb * (x2 + x1) + p.K_th * d + p.G_nom * sq V2) * 0 <
          (p.K_th * p.beta_fb * (x2 + x1) + p.K_th * d + p.G_nom * sq V2) * (x2 - x1) := by
        rw [mul_zero]
        exact hrhs_pos
      exact m52_lt_of_mul_lt_mul_left h0 hcoeff_pos
    have hx21_T : x2 - x1 = T_eq2 - T_eq1 := by
      unfold x2 x1
      rw [sub_eq_add_neg (T_eq2 - p.T_amb) (T_eq1 - p.T_amb), neg_sub,
          sub_add_sub_cancel T_eq2 p.T_amb T_eq1]
    rw [hx21_T] at hx_pos
    exact lt_of_sub_pos hx_pos
  have h_sq_I :
      ∀ (V T_eq : F), m52_IsDeadShortEquilibrium p V T_eq →
        sq (m52_efuseConductance p T_eq * V) =
          (p.K_th * p.G_nom * (T_eq - p.T_amb) * (p.T_cutoff - T_eq)) / m52_efuseDenom p T_eq := by
    intro V T_eq heq
    unfold sq
    calc (m52_efuseConductance p T_eq * V) * (m52_efuseConductance p T_eq * V)
      _ = m52_efuseConductance p T_eq * (m52_efuseConductance p T_eq * (V * V)) := by
          rw [mul_mul_mul_comm, mul_assoc]
      _ = m52_efuseConductance p T_eq * (p.K_th * (T_eq - p.T_amb)) := by
          change m52_efuseConductance p T_eq * (m52_efuseConductance p T_eq * sq V) = _
          rw [heq.balance]
      _ = (p.K_th * p.G_nom * (T_eq - p.T_amb) * (p.T_cutoff - T_eq)) / m52_efuseDenom p T_eq := by
          unfold m52_efuseConductance
          rw [m52_div_mul_eq_mul_div]
          apply congrArg (fun z => z / m52_efuseDenom p T_eq)
          calc (p.G_nom * (p.T_cutoff - T_eq)) * (p.K_th * (T_eq - p.T_amb))
            _ = (p.G_nom * p.K_th) * ((p.T_cutoff - T_eq) * (T_eq - p.T_amb)) :=
                mul_mul_mul_comm _ _ _ _
            _ = p.K_th * p.G_nom * (T_eq - p.T_amb) * (p.T_cutoff - T_eq) := by
                rw [mul_comm p.G_nom p.K_th, mul_comm (p.T_cutoff - T_eq) (T_eq - p.T_amb),
                    ← mul_assoc (p.K_th * p.G_nom) (T_eq - p.T_amb) (p.T_cutoff - T_eq)]
  refine ⟨hT12, h_sq_I V1 T_eq1 heq1, ?_⟩
  intro h_knee
  let I1 : F := m52_efuseConductance p T_eq1 * V1
  let I2 : F := m52_efuseConductance p T_eq2 * V2
  have hI1_pos : (0 : F) < I1 :=
    OrderedField.mul_pos (m52_efuseConductance_pos p heq1.ge_amb h1_int.2.1) hV1
  have hI2_pos : (0 : F) < I2 :=
    OrderedField.mul_pos (m52_efuseConductance_pos p heq2.ge_amb h2_int.2.1) hV2
  have hden1_pos : (0 : F) < m52_efuseDenom p T_eq1 := m52_efuseDenom_pos_of_ge_amb p heq1.ge_amb
  have hden2_pos : (0 : F) < m52_efuseDenom p T_eq2 := m52_efuseDenom_pos_of_ge_amb p heq2.ge_amb
  have hden1_ne : m52_efuseDenom p T_eq1 ≠ 0 := ne_of_gt hden1_pos
  have hden2_ne : m52_efuseDenom p T_eq2 ≠ 0 := ne_of_gt hden2_pos
  have hcut2_eq : d - x2 = p.T_cutoff - T_eq2 := by
    unfold d x2
    rw [sub_eq_add_neg (p.T_cutoff - p.T_amb) (T_eq2 - p.T_amb), neg_sub,
        sub_add_sub_cancel p.T_cutoff p.T_amb T_eq2]
  have h_sqI_diff :
      sq I1 - sq I2 =
        ((p.K_th * p.G_nom) *
          ((x2 - x1) * (d * ((x1 + x2) - d) + p.beta_fb * (x1 * x2)))) /
          (m52_efuseDenom p T_eq1 * m52_efuseDenom p T_eq2) := by
    unfold I1 I2
    rw [h_sq_I V1 T_eq1 heq1, h_sq_I V2 T_eq2 heq2, m52_div_sub_div hden1_ne hden2_ne]
    apply congrArg (fun z => z / (m52_efuseDenom p T_eq1 * m52_efuseDenom p T_eq2))
    unfold m52_efuseDenom
    change (p.K_th * p.G_nom * x1 * (p.T_cutoff - T_eq1)) * (d + p.beta_fb * x2) -
           (p.K_th * p.G_nom * x2 * (p.T_cutoff - T_eq2)) * (d + p.beta_fb * x1) =
           (p.K_th * p.G_nom) * ((x2 - x1) * (d * ((x1 + x2) - d) + p.beta_fb * (x1 * x2)))
    rw [← hcut1_eq, ← hcut2_eq]
    have h_factor_KG :
        (p.K_th * p.G_nom * x1 * (d - x1)) * (d + p.beta_fb * x2) -
          (p.K_th * p.G_nom * x2 * (d - x2)) * (d + p.beta_fb * x1) =
        (p.K_th * p.G_nom) *
          ((x1 * (d - x1)) * (d + p.beta_fb * x2) - (x2 * (d - x2)) * (d + p.beta_fb * x1)) := by
      rw [mul_assoc (p.K_th * p.G_nom) x1 (d - x1),
          mul_assoc (p.K_th * p.G_nom) (x1 * (d - x1)) _,
          mul_assoc (p.K_th * p.G_nom) x2 (d - x2),
          mul_assoc (p.K_th * p.G_nom) (x2 * (d - x2)) _,
          ← mul_sub]
    rw [h_factor_KG, m52_poly_sq_current_diff]
  have hx21_pos : (0 : F) < x2 - x1 := by
    have hT21_x : x2 - x1 = T_eq2 - T_eq1 := by
      unfold x2 x1
      rw [sub_eq_add_neg (T_eq2 - p.T_amb) (T_eq1 - p.T_amb), neg_sub,
          sub_add_sub_cancel T_eq2 p.T_amb T_eq1]
    rw [hT21_x]
    exact sub_pos_of_lt hT12
  have h_sqI_pos : (0 : F) < sq I1 - sq I2 := by
    rw [h_sqI_diff]
    have hKG_pos : (0 : F) < p.K_th * p.G_nom := OrderedField.mul_pos p.h_Kth p.h_Gnom
    have hknee_pos : (0 : F) < d * ((x1 + x2) - d) + p.beta_fb * (x1 * x2) :=
      add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos hd_pos (sub_pos_of_lt h_knee))
        (mul_nonneg p.h_beta (le_of_lt (OrderedField.mul_pos hx1_pos hx2_pos)))
    exact div_pos
      (OrderedField.mul_pos hKG_pos (OrderedField.mul_pos hx21_pos hknee_pos))
      (OrderedField.mul_pos hden1_pos hden2_pos)
  have hprod_I : (I1 + I2) * (I1 - I2) = sq I1 - sq I2 := by
    unfold sq
    calc (I1 + I2) * (I1 - I2)
      _ = I1 * (I1 - I2) + I2 * (I1 - I2) := add_mul _ _ _
      _ = (I1 * I1 - I1 * I2) + (I1 * I2 - I2 * I2) := by
          rw [mul_sub, mul_sub, mul_comm I2 I1]
      _ = I1 * I1 - I2 * I2 := sub_add_sub_cancel _ _ _
  rw [← hprod_I] at h_sqI_pos
  have hI_diff_pos : (0 : F) < I1 - I2 := by
    have h0 : (I1 + I2) * 0 < (I1 + I2) * (I1 - I2) := by
      rw [mul_zero]
      exact h_sqI_pos
    exact m52_lt_of_mul_lt_mul_left h0 (add_pos hI1_pos hI2_pos)
  exact lt_of_sub_pos hI_diff_pos

/-! ### 52.7 Theorem 4 — First Law, Clausius Second Law (`ΔS_univ ≥ 0`) & Autonomous Cool-Down Recovery -/

/-- Exact discrete geometric cool-down contraction factor `rho = C_th / (C_th + dt * K_th)` when `P_diss = 0`. -/
def m52_cooldownFactor (p : m52_FoldbackEFuseParams F) (dt : F) : F :=
  p.C_th / (p.C_th + dt * p.K_th)

/-- Power `rho^K` for `K`-step constant-`dt` latch-free cool-down trajectory. -/
def m52_pow (r : F) : Nat → F
  | 0 => 1
  | k + 1 => m52_pow r k * r

/-- **Flagship Theorem 52.10 (`invented_efuse_first_second_law_and_autonomous_recovery`)**:
    **Theorem 4 — First-Principles Electro-Thermal First Law, Clausius Second Law (`ΔS_univ ≥ 0`), & Latch-Free Autonomous Cool-Down Recovery**:
    1. **Exact Step & `K`-Step Trajectory First-Law Energy Balance**:
       From discrete calorimetry `uThermal` and Fourier sink heat `qSinkStep` alone (zero energy postulates!),
       `(uThermal p.C_th T1 p.T_amb - uThermal p.C_th T0 p.T_amb) + qSinkStep dt p.K_th T_ln p.T_amb = Q_diss`,
       and multi-step trajectories telescope identically via `cumTrajectorySum`;
    2. **Exact Clausius Second-Law Non-Negative Universe Entropy Decomposition**:
       At logarithmic-mean device temperature `T_ln > 0`,
       `dSUniverseStep p.C_th T0 T1 T_ln dt p.K_th p.T_amb = Q_diss / T_ln + (dt * p.K_th * sq (T_ln - p.T_amb)) / (T_ln * p.T_amb) ≥ 0`
       whenever `Q_diss ≥ 0` and `dt ≥ 0` (strictly `> 0` whenever `Q_diss > 0` or `T_ln ≠ p.T_amb`);
    3. **Latch-Free Autonomous Cool-Down & Conductance Self-Recovery**:
       Once the external short or bus voltage is cleared (`P_diss = 0`, `dt > 0`):
       - Single step: `T1 - p.T_amb = m52_cooldownFactor p dt * (T0 - p.T_amb)` with strict geometric
         contraction `0 < m52_cooldownFactor p dt < 1`, strictly cooling `p.T_amb < T1 < T0` and
         strictly restoring channel conductance `m52_efuseConductance p T0 < m52_efuseConductance p T1`
         whenever `p.T_amb < T0`;
       - `K`-step trajectory: `T K - p.T_amb = m52_pow (m52_cooldownFactor p dt) K * (T 0 - p.T_amb)`
         with zero MCU reset, zero latch release, and zero firmware intervention! -/
theorem invented_efuse_first_second_law_and_autonomous_recovery
    (p : m52_FoldbackEFuseParams F) :
    (∀ T0 T1 T_ln dt Q_diss : F,
      p.C_th * (T1 - T0) = Q_diss - dt * (p.K_th * (T_ln - p.T_amb)) →
      (uThermal p.C_th T1 p.T_amb - uThermal p.C_th T0 p.T_amb) +
        qSinkStep dt p.K_th T_ln p.T_amb = Q_diss) ∧
    (∀ (K : Nat) (T T_ln dt Q_diss : Nat → F),
      (∀ k : Nat,
        p.C_th * (T (k + 1) - T k) =
          Q_diss k - dt k * (p.K_th * (T_ln k - p.T_amb))) →
      (uThermal p.C_th (T K) p.T_amb - uThermal p.C_th (T 0) p.T_amb) +
        cumTrajectorySum (fun k => qSinkStep (dt k) p.K_th (T_ln k) p.T_amb) K =
      cumTrajectorySum Q_diss K) ∧
    (∀ T0 T1 T_ln dt Q_diss : F,
      (0 : F) < T_ln →
      (0 : F) ≤ dt →
      (0 : F) ≤ Q_diss →
      p.C_th * (T1 - T0) = Q_diss - dt * (p.K_th * (T_ln - p.T_amb)) →
      dSUniverseStep p.C_th T0 T1 T_ln dt p.K_th p.T_amb =
        Q_diss / T_ln + (dt * p.K_th * sq (T_ln - p.T_amb)) / (T_ln * p.T_amb) ∧
      (0 : F) ≤ dSUniverseStep p.C_th T0 T1 T_ln dt p.K_th p.T_amb) ∧
    (∀ dt T0 T1 : F,
      (0 : F) < dt →
      p.C_th * (T1 - T0) = dt * ((0 : F) - p.K_th * (T1 - p.T_amb)) →
      ((0 : F) < m52_cooldownFactor p dt ∧ m52_cooldownFactor p dt < 1) ∧
      (T1 - p.T_amb = m52_cooldownFactor p dt * (T0 - p.T_amb)) ∧
      (p.T_amb < T0 →
        p.T_amb < T1 ∧ T1 < T0 ∧
        m52_efuseConductance p T0 < m52_efuseConductance p T1)) ∧
    (∀ (K : Nat) (dt : F) (T : Nat → F),
      (0 : F) < dt →
      (∀ k : Nat,
        p.C_th * (T (k + 1) - T k) = dt * ((0 : F) - p.K_th * (T (k + 1) - p.T_amb))) →
      T K - p.T_amb = m52_pow (m52_cooldownFactor p dt) K * (T 0 - p.T_amb)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T0 T1 T_ln dt Q_diss h_evol
    exact electrothermal_step_energy_balance h_evol
  · intro K T T_ln dt Q_diss h_steps
    exact simulator_trajectory_conservation K
      (fun k => uThermal p.C_th (T k) p.T_amb)
      (fun k => qSinkStep (dt k) p.K_th (T_ln k) p.T_amb)
      Q_diss
      (fun k => electrothermal_step_energy_balance (h_steps k))
  · intro T0 T1 T_ln dt Q_diss hTln hdt_nn hQ_nn h_evol
    have hTln_ne : T_ln ≠ 0 := ne_of_gt hTln
    have hTamb_ne : p.T_amb ≠ 0 := ne_of_gt p.h_Tamb_pos
    have h_dS_id :
        dSUniverseStep p.C_th T0 T1 T_ln dt p.K_th p.T_amb =
          Q_diss / T_ln + (dt * p.K_th * sq (T_ln - p.T_amb)) / (T_ln * p.T_amb) := by
      unfold dSUniverseStep dSDeviceStep
      rw [h_evol, m52_sub_div, sub_eq_add_neg (Q_diss / T_ln) _, add_assoc]
      apply congrArg (fun z => Q_diss / T_ln + z)
      let H : F := dt * (p.K_th * (T_ln - p.T_amb))
      have h_diff_T : H / p.T_amb - H / T_ln =
          (H * (T_ln - p.T_amb)) / (T_ln * p.T_amb) := by
        rw [m52_div_sub_div hTamb_ne hTln_ne, mul_comm p.T_amb T_ln, ← mul_sub]
      calc -(H / T_ln) + H / p.T_amb
        _ = H / p.T_amb - H / T_ln := by rw [add_comm, ← sub_eq_add_neg]
        _ = (H * (T_ln - p.T_amb)) / (T_ln * p.T_amb) := h_diff_T
        _ = (dt * p.K_th * sq (T_ln - p.T_amb)) / (T_ln * p.T_amb) := by
            unfold H sq
            rw [← mul_assoc dt p.K_th (T_ln - p.T_amb),
                mul_assoc (dt * p.K_th) (T_ln - p.T_amb) (T_ln - p.T_amb)]
    have h_dS_nn : (0 : F) ≤ dSUniverseStep p.C_th T0 T1 T_ln dt p.K_th p.T_amb := by
      rw [h_dS_id]
      exact add_nonneg
        (m52_div_nonneg hQ_nn hTln)
        (m52_div_nonneg
          (mul_nonneg (mul_nonneg hdt_nn (le_of_lt p.h_Kth)) (sq_nonneg (T_ln - p.T_amb)))
          (OrderedField.mul_pos hTln p.h_Tamb_pos))
    exact ⟨h_dS_id, h_dS_nn⟩
  · intro dt T0 T1 hdt h_cool
    have hCK_pos : (0 : F) < p.C_th + dt * p.K_th :=
      add_pos p.h_Cth (OrderedField.mul_pos hdt p.h_Kth)
    have hCK_ne : p.C_th + dt * p.K_th ≠ 0 := ne_of_gt hCK_pos
    have h_rho_pos : (0 : F) < m52_cooldownFactor p dt :=
      div_pos p.h_Cth hCK_pos
    have h_rho_lt1 : m52_cooldownFactor p dt < 1 := by
      unfold m52_cooldownFactor
      apply (m52_div_lt_iff_of_pos hCK_pos).mpr
      rw [one_mul]
      have h0 : p.C_th + 0 < p.C_th + dt * p.K_th :=
        OrderedField.add_lt_add_left (OrderedField.mul_pos hdt p.h_Kth) p.C_th
      rw [add_zero] at h0
      exact h0
    have h_amb_id := m52_backward_euler_ambient_identity
      p.C_th p.K_th p.T_amb T0 T1 dt 0 h_cool
    rw [mul_zero, add_zero] at h_amb_id
    have h_step_eq : T1 - p.T_amb = m52_cooldownFactor p dt * (T0 - p.T_amb) := by
      unfold m52_cooldownFactor
      rw [m52_div_mul_eq_mul_div]
      exact (eq_div_iff_mul_eq hCK_ne).mpr h_amb_id
    refine ⟨⟨h_rho_pos, h_rho_lt1⟩, h_step_eq, ?_⟩
    intro hT0_gt
    have hT0_sub_pos : (0 : F) < T0 - p.T_amb := sub_pos_of_lt hT0_gt
    have hT1_gt : p.T_amb < T1 := by
      apply lt_of_sub_pos
      rw [h_step_eq]
      exact OrderedField.mul_pos h_rho_pos hT0_sub_pos
    have hT1_lt_T0 : T1 < T0 := by
      have hsub_lt : T1 - p.T_amb < T0 - p.T_amb := by
        rw [h_step_eq]
        have hm := mul_lt_mul_of_pos_right h_rho_lt1 hT0_sub_pos
        rw [one_mul] at hm
        exact hm
      have ha := m52_add_lt_add_right hsub_lt p.T_amb
      rw [sub_add_cancel, sub_add_cancel] at ha
      exact ha
    have hG_recov : m52_efuseConductance p T0 < m52_efuseConductance p T1 := by
      have h_synth := (invented_monolithic_ptc_ntc_gate_divider_synthesis
        p 1 ((p.beta_fb * 1) / (p.T_cutoff - p.T_amb)) 1
        OrderedField.zero_lt_one
        (m52_div_nonneg (by rw [mul_one]; exact p.h_beta) (sub_pos_of_lt p.h_Tcut))
        (ne_of_gt OrderedField.zero_lt_one)
        (by
          have hd_ne : p.T_cutoff - p.T_amb ≠ 0 := ne_of_gt (sub_pos_of_lt p.h_Tcut)
          rw [mul_one, div_mul_cancel _ hd_ne, m52_div_one])).2.2.2
      exact h_synth T1 T0 (le_of_lt hT1_gt) hT1_lt_T0
    exact ⟨hT1_gt, hT1_lt_T0, hG_recov⟩
  · intro K dt T hdt h_steps
    have hCK_pos : (0 : F) < p.C_th + dt * p.K_th :=
      add_pos p.h_Cth (OrderedField.mul_pos hdt p.h_Kth)
    have hCK_ne : p.C_th + dt * p.K_th ≠ 0 := ne_of_gt hCK_pos
    induction K with
    | zero =>
      show T 0 - p.T_amb = (1 : F) * (T 0 - p.T_amb)
      rw [one_mul]
    | succ k ih =>
      show T (k + 1) - p.T_amb =
        (m52_pow (m52_cooldownFactor p dt) k * m52_cooldownFactor p dt) * (T 0 - p.T_amb)
      have h_amb_id := m52_backward_euler_ambient_identity
        p.C_th p.K_th p.T_amb (T k) (T (k + 1)) dt 0 (h_steps k)
      rw [mul_zero, add_zero] at h_amb_id
      have h_one : T (k + 1) - p.T_amb = m52_cooldownFactor p dt * (T k - p.T_amb) := by
        unfold m52_cooldownFactor
        rw [m52_div_mul_eq_mul_div]
        exact (eq_div_iff_mul_eq hCK_ne).mpr h_amb_id
      rw [h_one, ih, ← mul_assoc, mul_comm (m52_cooldownFactor p dt) _]

end IntrinsicPTCNTCSelfProtectingSolidStateBreakerModule
