import FieldLean.RationalModel

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-! ## Section 1: Additional Literal & Zero-Axiom Ordered-Field Helpers -/

instance {F : Type u} [OrderedField F] : OfNat F (nat_lit 5) where
  ofNat := (OrderedField.one + OrderedField.one) +
    ((OrderedField.one + OrderedField.one) + OrderedField.one)

section ARFieldHelpers

variable {F : Type u} [OrderedField F]

private theorem ar_two_eq : (2 : F) = (1 : F) + 1 := rfl
private theorem ar_three_eq : (3 : F) = ((1 : F) + 1) + 1 := rfl
private theorem ar_four_eq : (4 : F) = ((1 : F) + 1) + ((1 : F) + 1) := rfl
private theorem ar_five_eq : (5 : F) = ((1 : F) + 1) + (((1 : F) + 1) + 1) := rfl

private theorem ar_not_lt_of_lt {a b : F} (h : a < b) : ¬ (b < a) :=
  fun hba => OrderedField.lt_irrefl a (OrderedField.lt_trans h hba)

private theorem ar_not_lt_of_le {a b : F} (h : a ≤ b) : ¬ (b < a) := by
  intro hba
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hab => exact ar_not_lt_of_lt hab hba
  | inr heq => exact OrderedField.lt_irrefl a (heq ▸ hba)

private theorem ar_le_of_not_lt {a b : F} (h : ¬ (b < a)) : a ≤ b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hab => exact le_of_lt hab
  | inr hor =>
    cases hor with
    | inl heq => exact (le_iff_lt_or_eq a b).mpr (Or.inr heq)
    | inr hba => exact False.elim (h hba)

private theorem ar_lt_of_le_of_ne {a b : F} (h : a ≤ b) (hne : a ≠ b) : a < b := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact hlt
  | inr heq => exact False.elim (hne heq)

private theorem ar_add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

private theorem ar_add_le_add_left {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (OrderedField.add_lt_add_left hlt c)
  | inr heq => rw [heq]; exact le_refl (c + b)

private theorem ar_add_lt_add {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrderedField.lt_trans (ar_add_lt_add_right h1 c) (OrderedField.add_lt_add_left h2 b)

private theorem ar_add_lt_add_of_lt_of_le {a b c d : F} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d := by
  cases (le_iff_lt_or_eq c d).mp h2 with
  | inl hlt => exact ar_add_lt_add h1 hlt
  | inr heq => rw [heq]; exact ar_add_lt_add_right h1 d

private theorem ar_add_lt_add_of_le_of_lt {a b c d : F} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d := by
  rw [add_comm a c, add_comm b d]
  exact ar_add_lt_add_of_lt_of_le h2 h1

private theorem ar_sub_pos_of_lt {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 := ar_add_lt_add_right h (-a)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h1
  exact h1

private theorem ar_lt_of_sub_pos {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 := ar_add_lt_add_right h a
  rw [zero_add, sub_add_cancel] at h1
  exact h1

private theorem ar_neg_lt_neg {a b : F} (h : a < b) : -b < -a := by
  have hpos : (0 : F) < b - a := ar_sub_pos_of_lt h
  have h1 := OrderedField.add_lt_add_left hpos (-b)
  rw [add_zero, sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add] at h1
  exact h1

private theorem ar_neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (ar_neg_lt_neg hlt)
  | inr heq => rw [heq]; exact le_refl (-b)

private theorem ar_neg_nonneg_of_nonpos {a : F} (h : a ≤ 0) : (0 : F) ≤ -a := by
  have h1 := ar_neg_le_neg h
  rw [neg_zero] at h1
  exact h1

private theorem ar_mul_lt_mul_of_pos_left {c a b : F} (hc : (0 : F) < c) (h : a < b) :
    c * a < c * b := by
  apply ar_lt_of_sub_pos
  rw [← mul_sub]
  exact OrderedField.mul_pos hc (ar_sub_pos_of_lt h)

private theorem ar_mul_lt_mul_of_pos_right {c a b : F} (hc : (0 : F) < c) (h : a < b) :
    a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact ar_mul_lt_mul_of_pos_left hc h

private theorem ar_mul_le_mul_of_nonneg_left {c a b : F} (hc : (0 : F) ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  cases (le_iff_lt_or_eq 0 c).mp hc with
  | inl hcp =>
    cases (le_iff_lt_or_eq a b).mp h with
    | inl hab => exact le_of_lt (ar_mul_lt_mul_of_pos_left hcp hab)
    | inr heq => rw [heq]; exact le_refl (c * b)
  | inr hc0 =>
    rw [← hc0, zero_mul, zero_mul]
    exact le_refl 0

private theorem ar_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem ar_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem ar_sq_add (a b : F) : sq (a + b) = sq a + 2 * (a * b) + sq b := by
  unfold sq
  have h2 : (2 : F) * (a * b) = a * b + a * b := by
    rw [ar_two_eq, add_mul, one_mul]
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = a * a + (a * b + a * b) + b * b := by
        rw [add_assoc (a * a) (a * b) (a * b + b * b),
            ← add_assoc (a * b) (a * b) (b * b),
            ← add_assoc (a * a) (a * b + a * b) (b * b)]
    _ = a * a + 2 * (a * b) + b * b := by rw [← h2]

private theorem ar_sq_sub (a b : F) : sq (a - b) = sq a - 2 * (a * b) + sq b := by
  rw [sub_eq_add_neg, ar_sq_add, mul_neg, mul_neg, ar_sq_neg, ← sub_eq_add_neg]

private theorem ar_sq_lt_sq_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a < b) :
    sq a < sq b := by
  unfold sq
  have hb : (0 : F) < b := by
    cases (le_iff_lt_or_eq 0 a).mp ha with
    | inl hp => exact OrderedField.lt_trans hp hab
    | inr heq => rw [heq]; exact hab
  have h1 : a * a ≤ a * b := ar_mul_le_mul_of_nonneg_left ha (le_of_lt hab)
  have h2 : a * b < b * b := ar_mul_lt_mul_of_pos_right hb hab
  cases (le_iff_lt_or_eq (a * a) (a * b)).mp h1 with
  | inl hlt => exact OrderedField.lt_trans hlt h2
  | inr heq => exact heq ▸ h2

private theorem ar_sq_le_sq_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) :
    sq a ≤ sq b := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact le_of_lt (ar_sq_lt_sq_of_nonneg ha hlt)
  | inr heq => rw [heq]; exact le_refl (sq b)

private theorem ar_lt_of_sq_lt_sq_of_nonneg {a b : F} (hb : (0 : F) ≤ b) (h : sq a < sq b) :
    a < b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt => exact hlt
  | inr hor =>
    cases hor with
    | inl heq =>
      rw [heq] at h
      exact False.elim (OrderedField.lt_irrefl (sq b) h)
    | inr hba =>
      exact False.elim (ar_not_lt_of_lt h (ar_sq_lt_sq_of_nonneg hb hba))

private theorem ar_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0 := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hneg =>
    have hpos := sq_pos_of_ne_zero (x := x) (fun hx => by rw [hx] at hneg; exact OrderedField.lt_irrefl 0 hneg)
    rw [h] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr hor =>
    cases hor with
    | inl heq => exact heq
    | inr hpos =>
      have hsq := sq_pos_of_ne_zero (ne_of_gt hpos)
      rw [h] at hsq
      exact False.elim (OrderedField.lt_irrefl 0 hsq)

private theorem ar_inv_eq_of_mul_eq_one {a b : F} (ha : a ≠ 0) (h : a * b = 1) : inv a = b :=
  calc inv a
    _ = inv a * 1 := (mul_one (inv a)).symm
    _ = inv a * (a * b) := by rw [← h]
    _ = (inv a * a) * b := (mul_assoc (inv a) a b).symm
    _ = 1 * b := by rw [inv_mul_cancel ha]
    _ = b := one_mul b

private theorem ar_inv_mul (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply ar_inv_eq_of_mul_eq_one (mul_ne_zero ha hb)
  calc (a * b) * (inv a * inv b)
    _ = (a * inv a) * (b * inv b) := mul_mul_mul_comm a b (inv a) (inv b)
    _ = 1 * 1 := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
    _ = 1 := one_mul 1

private theorem ar_div_sq (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  rw [div_eq_mul_inv a b, mul_mul_mul_comm a (inv b) a (inv b),
      ← ar_inv_mul b b hb hb, ← div_eq_mul_inv]

private theorem ar_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private theorem ar_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem ar_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, mul_mul_mul_comm a (inv b) c (inv d),
      ← ar_inv_mul b d hb hd, ← div_eq_mul_inv]

private theorem ar_div_add_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + b * c) / (b * d) := by
  apply eq_of_mul_right_cancel (mul_ne_zero hb hd)
  rw [div_mul_cancel _ (mul_ne_zero hb hd), add_mul]
  have h1 : (a / b) * (b * d) = a * d := by
    rw [← mul_assoc, div_mul_cancel a hb]
  have h2 : (c / d) * (b * d) = b * c := by
    rw [mul_comm b d, ← mul_assoc, div_mul_cancel c hd, mul_comm]
  rw [h1, h2]

private theorem ar_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem ar_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem ar_mul_pos_iff_left {a b : F} (ha : (0 : F) < a) :
    (0 : F) < a * b ↔ (0 : F) < b := by
  constructor
  · intro hab
    have h := OrderedField.mul_pos (inv_pos ha) hab
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul] at h
    exact h
  · intro hb
    exact OrderedField.mul_pos ha hb

private theorem ar_neg_mul_pos_of_neg {a b : F} (ha : a < 0) (hb : b < 0) :
    (0 : F) < a * b := by
  have h := OrderedField.mul_pos (neg_pos_of_neg ha) (neg_pos_of_neg hb)
  rw [neg_mul_neg] at h
  exact h

private theorem ar_mul_neg_of_pos_of_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) :
    a * b < 0 := by
  have h : (0 : F) < -(a * b) := by
    rw [← mul_neg]
    exact OrderedField.mul_pos ha (neg_pos_of_neg hb)
  have h1 := OrderedField.add_lt_add_left h (a * b)
  rw [add_zero, add_neg_cancel] at h1
  exact h1

private theorem ar_mul_neg_of_neg_of_pos {a b : F} (ha : a < 0) (hb : (0 : F) < b) :
    a * b < 0 := by
  rw [mul_comm]
  exact ar_mul_neg_of_pos_of_neg hb ha

private theorem ar_five_pos : (0 : F) < (5 : F) :=
  add_pos two_pos orderedField_three_pos

private theorem ar_five_ne_zero : (5 : F) ≠ 0 := ne_of_gt ar_five_pos

private theorem ar_four_ne_zero : (4 : F) ≠ 0 := ne_of_gt four_pos

/-- Key inequality helper for `quadPos_add`:
    if `0 < d`, `0 ≤ x1`, `0 ≤ x2`, `0 < y1`, `0 < y2`, `d * y1^2 < x1^2`, `d * y2^2 < x2^2`,
    then `d * (y1 + y2)^2 < (x1 + x2)^2`. -/
private theorem ar_quad_cs_lt {d x1 x2 y1 y2 : F}
    (hd : (0 : F) < d)
    (hx1 : (0 : F) ≤ x1) (hx2 : (0 : F) ≤ x2)
    (hy1 : (0 : F) < y1) (hy2 : (0 : F) < y2)
    (h1 : d * sq y1 < sq x1) (h2 : d * sq y2 < sq x2) :
    d * sq (y1 + y2) < sq (x1 + x2) := by
  have h_prod : sq (d * (y1 * y2)) < sq (x1 * x2) := by
    rw [ar_sq_mul d (y1 * y2), ar_sq_mul y1 y2, ar_sq_mul x1 x2]
    have hl : sq d * (sq y1 * sq y2) = (d * sq y1) * (d * sq y2) := by
      unfold sq
      exact mul_mul_mul_comm d d (y1 * y1) (y2 * y2)
    rw [hl]
    have hdy1_pos : (0 : F) < d * sq y1 := OrderedField.mul_pos hd (sq_pos_of_ne_zero (ne_of_gt hy1))
    have hdy2_pos : (0 : F) < d * sq y2 := OrderedField.mul_pos hd (sq_pos_of_ne_zero (ne_of_gt hy2))
    have hsx1_pos : (0 : F) < sq x1 := OrderedField.lt_trans hdy1_pos h1
    exact OrderedField.lt_trans
      (ar_mul_lt_mul_of_pos_right hdy2_pos h1)
      (ar_mul_lt_mul_of_pos_left hsx1_pos h2)
  have h_cross : d * (y1 * y2) < x1 * x2 :=
    ar_lt_of_sq_lt_sq_of_nonneg (mul_nonneg hx1 hx2) h_prod
  rw [ar_sq_add y1 y2, ar_sq_add x1 x2, mul_add, mul_add]
  have h_mid : d * (2 * (y1 * y2)) < 2 * (x1 * x2) := by
    rw [← mul_assoc, mul_comm d 2, mul_assoc]
    exact ar_mul_lt_mul_of_pos_left two_pos h_cross
  exact ar_add_lt_add (ar_add_lt_add h1 h_mid) h2

/-- Symmetric version with `≤` on the first bound and `<` on the second. -/
private theorem ar_quad_cs_lt_le_lt {d x1 x2 y1 y2 : F}
    (hd : (0 : F) < d)
    (hx1 : (0 : F) ≤ x1) (hx2 : (0 : F) ≤ x2)
    (hy1 : (0 : F) < y1) (hy2 : (0 : F) < y2)
    (h1 : d * sq y1 ≤ sq x1) (h2 : d * sq y2 < sq x2) :
    d * sq (y1 + y2) < sq (x1 + x2) := by
  cases (le_iff_lt_or_eq (d * sq y1) (sq x1)).mp h1 with
  | inl h1lt => exact ar_quad_cs_lt hd hx1 hx2 hy1 hy2 h1lt h2
  | inr h1eq =>
    have h_prod : sq (d * (y1 * y2)) < sq (x1 * x2) := by
      rw [ar_sq_mul d (y1 * y2), ar_sq_mul y1 y2, ar_sq_mul x1 x2]
      have hl : sq d * (sq y1 * sq y2) = (d * sq y1) * (d * sq y2) := by
        unfold sq
        exact mul_mul_mul_comm d d (y1 * y1) (y2 * y2)
      rw [hl, h1eq]
      have hsx1_pos : (0 : F) < sq x1 :=
        h1eq ▸ OrderedField.mul_pos hd (sq_pos_of_ne_zero (ne_of_gt hy1))
      exact ar_mul_lt_mul_of_pos_left hsx1_pos h2
    have h_cross : d * (y1 * y2) < x1 * x2 :=
      ar_lt_of_sq_lt_sq_of_nonneg (mul_nonneg hx1 hx2) h_prod
    rw [ar_sq_add y1 y2, ar_sq_add x1 x2, mul_add, mul_add, h1eq]
    have h_mid : d * (2 * (y1 * y2)) < 2 * (x1 * x2) := by
      rw [← mul_assoc, mul_comm d 2, mul_assoc]
      exact ar_mul_lt_mul_of_pos_left two_pos h_cross
    exact ar_add_lt_add (OrderedField.add_lt_add_left h_mid (sq x1)) h2

/-- Second symmetric Cauchy-Schwarz helper:
    `x1^2 < d * y1^2` and `x2^2 < d * y2^2` imply `(x1 + x2)^2 < d * (y1 + y2)^2`. -/
private theorem ar_quad_cs_lt_rev {d x1 x2 y1 y2 : F}
    (hd : (0 : F) < d)
    (_hx1 : (0 : F) ≤ x1) (_hx2 : (0 : F) ≤ x2)
    (hy1 : (0 : F) < y1) (hy2 : (0 : F) < y2)
    (h1 : sq x1 < d * sq y1) (h2 : sq x2 < d * sq y2) :
    sq (x1 + x2) < d * sq (y1 + y2) := by
  have h_prod : sq (x1 * x2) < sq (d * (y1 * y2)) := by
    rw [ar_sq_mul x1 x2, ar_sq_mul d (y1 * y2), ar_sq_mul y1 y2]
    have hr : sq d * (sq y1 * sq y2) = (d * sq y1) * (d * sq y2) := by
      unfold sq
      exact mul_mul_mul_comm d d (y1 * y1) (y2 * y2)
    rw [hr]
    have hdy1_pos : (0 : F) < d * sq y1 := OrderedField.mul_pos hd (sq_pos_of_ne_zero (ne_of_gt hy1))
    cases (le_iff_lt_or_eq 0 (sq x2)).mp (sq_nonneg x2) with
    | inl hsx2_pos =>
      exact OrderedField.lt_trans
        (ar_mul_lt_mul_of_pos_right hsx2_pos h1)
        (ar_mul_lt_mul_of_pos_left hdy1_pos h2)
    | inr hsx2_zero =>
      rw [← hsx2_zero, mul_zero]
      exact OrderedField.mul_pos hdy1_pos (OrderedField.mul_pos hd (sq_pos_of_ne_zero (ne_of_gt hy2)))
  have h_cross : x1 * x2 < d * (y1 * y2) :=
    ar_lt_of_sq_lt_sq_of_nonneg
      (le_of_lt (OrderedField.mul_pos hd (OrderedField.mul_pos hy1 hy2)))
      h_prod
  rw [ar_sq_add x1 x2, ar_sq_add y1 y2, mul_add, mul_add]
  have h_mid : 2 * (x1 * x2) < d * (2 * (y1 * y2)) := by
    rw [← mul_assoc d 2 (y1 * y2), mul_comm d 2, mul_assoc 2 d (y1 * y2)]
    exact ar_mul_lt_mul_of_pos_left two_pos h_cross
  exact ar_add_lt_add (ar_add_lt_add h1 h_mid) h2

private theorem ar_quad_cs_lt_rev_le_lt {d x1 x2 y1 y2 : F}
    (hd : (0 : F) < d)
    (hx1 : (0 : F) ≤ x1) (hx2 : (0 : F) ≤ x2)
    (hy1 : (0 : F) < y1) (hy2 : (0 : F) < y2)
    (h1 : sq x1 ≤ d * sq y1) (h2 : sq x2 < d * sq y2) :
    sq (x1 + x2) < d * sq (y1 + y2) := by
  cases (le_iff_lt_or_eq (sq x1) (d * sq y1)).mp h1 with
  | inl h1lt => exact ar_quad_cs_lt_rev hd hx1 hx2 hy1 hy2 h1lt h2
  | inr h1eq =>
    have h_prod : sq (x1 * x2) < sq (d * (y1 * y2)) := by
      rw [ar_sq_mul x1 x2, ar_sq_mul d (y1 * y2), ar_sq_mul y1 y2]
      have hr : sq d * (sq y1 * sq y2) = (d * sq y1) * (d * sq y2) := by
        unfold sq
        exact mul_mul_mul_comm d d (y1 * y1) (y2 * y2)
      rw [hr, h1eq]
      have hdy1_pos : (0 : F) < d * sq y1 := OrderedField.mul_pos hd (sq_pos_of_ne_zero (ne_of_gt hy1))
      exact ar_mul_lt_mul_of_pos_left hdy1_pos h2
    have h_cross : x1 * x2 < d * (y1 * y2) :=
      ar_lt_of_sq_lt_sq_of_nonneg
        (le_of_lt (OrderedField.mul_pos hd (OrderedField.mul_pos hy1 hy2)))
        h_prod
    rw [ar_sq_add x1 x2, ar_sq_add y1 y2, mul_add, mul_add, h1eq]
    have h_mid : 2 * (x1 * x2) < d * (2 * (y1 * y2)) := by
      rw [← mul_assoc d 2 (y1 * y2), mul_comm d 2, mul_assoc 2 d (y1 * y2)]
      exact ar_mul_lt_mul_of_pos_left two_pos h_cross
    exact ar_add_lt_add (OrderedField.add_lt_add_left h_mid (d * sq y1)) h2

end ARFieldHelpers

/-! ## Section 2: Decidable Ordering on `FieldLeanRat` -/

instance instDecidableRelLtFieldLeanRat :
    DecidableRel ((· < ·) : FieldLeanRat → FieldLeanRat → Prop) := fun a b =>
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den))

/-! ## Section 3: Real Quadratic Extension `QuadExt (F : Type u) (d : F)` -/

/-- Elements `re + im * √d` of the quadratic extension `F(√d)`. -/
structure QuadExt (F : Type u) (d : F) where
  re : F
  im : F

/-- Witness that `d` is strictly positive and not a square in `F`. -/
structure NonSquarePos (F : Type u) [OrderedField F] (d : F) : Prop where
  d_pos : (0 : F) < d
  non_sq : ∀ x : F, sq x ≠ d

/-- Typeclass wrapper enabling automatic `OrderedField (QuadExt F d)` synthesis. -/
class NonSquarePosClass (F : Type u) [OrderedField F] (d : F) : Prop where
  proof : NonSquarePos F d

namespace QuadExt

theorem ext {F : Type u} {d : F} {z w : QuadExt F d}
    (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; cases hr; cases hi; rfl

instance instDecidableEqQuadExt {F : Type u} {d : F} [DecidableEq F] :
    DecidableEq (QuadExt F d) := fun z w =>
  match inferInstanceAs (Decidable (z.re = w.re)), inferInstanceAs (Decidable (z.im = w.im)) with
  | isTrue hr, isTrue hi => isTrue (QuadExt.ext hr hi)
  | isFalse hr, _ => isFalse (fun h => hr (congrArg QuadExt.re h))
  | _, isFalse hi => isFalse (fun h => hi (congrArg QuadExt.im h))

section Ops

variable {F : Type u} [OrderedField F] {d : F}

def ofBase (a : F) : QuadExt F d := ⟨a, 0⟩
def zero : QuadExt F d := ⟨0, 0⟩
def one : QuadExt F d := ⟨1, 0⟩
def rad : QuadExt F d := ⟨0, 1⟩
def conj (z : QuadExt F d) : QuadExt F d := ⟨z.re, -z.im⟩
def norm (z : QuadExt F d) : F := sq z.re - d * sq z.im

def add (z w : QuadExt F d) : QuadExt F d := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : QuadExt F d) : QuadExt F d := ⟨-z.re, -z.im⟩
def sub (z w : QuadExt F d) : QuadExt F d := ⟨z.re - w.re, z.im - w.im⟩

def mul (z w : QuadExt F d) : QuadExt F d :=
  ⟨z.re * w.re + d * (z.im * w.im), z.re * w.im + z.im * w.re⟩

def inv (z : QuadExt F d) : QuadExt F d :=
  ⟨z.re / norm z, (-z.im) / norm z⟩

def div (z w : QuadExt F d) : QuadExt F d := mul z (inv w)

/-- Bottom-up norm non-vanishing: under `NonSquarePos F d`, `a^2 - d * b^2 = 0 → a = 0 ∧ b = 0`. -/
theorem norm_eq_zero_imp (hns : NonSquarePos F d) {a b : F}
    (h : sq a - d * sq b = 0) : a = 0 ∧ b = 0 := by
  have heq : sq a = d * sq b := sub_eq_zero_iff.mp h
  cases OrderedField.lt_trichotomy b 0 with
  | inl hb_neg =>
    have hb_ne : b ≠ 0 := fun hb0 => OrderedField.lt_irrefl 0 (hb0 ▸ hb_neg)
    have hsq_eq : sq (a / b) = d := by
      rw [ar_div_sq a b hb_ne, heq, mul_div_cancel_right d (ne_of_gt (sq_pos_of_ne_zero hb_ne))]
    exact False.elim (hns.non_sq (a / b) hsq_eq)
  | inr hor =>
    cases hor with
    | inl hb0 =>
      rw [hb0] at heq
      unfold sq at heq
      rw [mul_zero, mul_zero] at heq
      exact ⟨ar_eq_zero_of_sq_eq_zero heq, hb0⟩
    | inr hb_pos =>
      have hb_ne : b ≠ 0 := ne_of_gt hb_pos
      have hsq_eq : sq (a / b) = d := by
        rw [ar_div_sq a b hb_ne, heq, mul_div_cancel_right d (ne_of_gt (sq_pos_of_ne_zero hb_ne))]
      exact False.elim (hns.non_sq (a / b) hsq_eq)

theorem norm_ne_zero (hns : NonSquarePos F d) {z : QuadExt F d} (hz : z ≠ zero) :
    norm z ≠ 0 := by
  intro hn
  have ⟨hr, hi⟩ := norm_eq_zero_imp hns hn
  exact hz (QuadExt.ext hr hi)

theorem rad_mul_rad : mul (rad : QuadExt F d) rad = ofBase d := by
  apply QuadExt.ext
  · change (0 : F) * 0 + d * (1 * 1) = d
    rw [zero_mul, one_mul, mul_one, zero_add]
  · change (0 : F) * 1 + 1 * 0 = 0
    rw [zero_mul, one_mul, add_zero]

theorem norm_mul (u v : QuadExt F d) : norm (mul u v) = norm u * norm v := by
  unfold norm mul
  have h1 : sq (u.re * v.re + d * (u.im * v.im)) =
      (sq u.re * sq v.re) + 2 * (d * ((u.re * v.re) * (u.im * v.im))) +
      (sq d * (sq u.im * sq v.im)) := by
    rw [ar_sq_add, ar_sq_mul u.re v.re, ar_sq_mul d (u.im * v.im), ar_sq_mul u.im v.im]
    congr 1
    congr 1
    congr 1
    rw [mul_comm d (u.im * v.im), ← mul_assoc, mul_comm ((u.re * v.re) * (u.im * v.im)) d]
  have h2 : d * sq (u.re * v.im + u.im * v.re) =
      d * (sq u.re * sq v.im) + 2 * (d * ((u.re * v.re) * (u.im * v.im))) +
      d * (sq u.im * sq v.re) := by
    rw [ar_sq_add, mul_add, mul_add, ar_sq_mul u.re v.im, ar_sq_mul u.im v.re]
    congr 1
    congr 1
    rw [← mul_assoc d 2, mul_comm d 2, mul_assoc 2 d]
    exact congrArg (fun x => 2 * (d * x))
      (by rw [mul_mul_mul_comm u.re v.im u.im v.re, mul_comm v.im v.re, mul_mul_mul_comm u.re u.im v.re v.im])
  have hsub : ∀ (A B C D E : F), (A + C + B) - (D + C + E) = (A - D) + (B - E) := by
    intro A B C D E
    rw [add_assoc A C B, add_assoc D C E, add_comm C B, add_comm C E,
        ← add_assoc A B C, ← add_assoc D E C, sub_eq_add_neg, neg_add,
        add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg, sub_add_sub_comm]
  rw [h1, h2, hsub]
  rw [sub_mul, mul_sub, mul_sub]
  have h_aa : sq u.re * (d * sq v.im) = d * (sq u.re * sq v.im) := by
    rw [← mul_assoc, mul_comm (sq u.re) d, mul_assoc]
  have h_bb : (d * sq u.im) * sq v.re = d * (sq u.im * sq v.re) :=
    mul_assoc d (sq u.im) (sq v.re)
  have h_bd : (d * sq u.im) * (d * sq v.im) = sq d * (sq u.im * sq v.im) := by
    unfold sq
    exact mul_mul_mul_comm d (u.im * u.im) d (v.im * v.im)
  rw [h_aa, h_bb, h_bd]
  calc (sq u.re * sq v.re - d * (sq u.re * sq v.im)) +
        (sq d * (sq u.im * sq v.im) - d * (sq u.im * sq v.re))
    _ = (sq u.re * sq v.re + -(d * (sq u.re * sq v.im))) +
        (-(d * (sq u.im * sq v.re)) + sq d * (sq u.im * sq v.im)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (sq d * (sq u.im * sq v.im))]
    _ = (sq u.re * sq v.re - d * (sq u.re * sq v.im)) -
        (d * (sq u.im * sq v.re) - sq d * (sq u.im * sq v.im)) := by
      rw [sub_eq_add_neg (sq u.re * sq v.re), sub_eq_add_neg (d * (sq u.im * sq v.re)),
          sub_eq_add_neg (sq u.re * sq v.re + -(d * (sq u.re * sq v.im))),
          neg_add, neg_neg]

/-- Galois conjugation automorphism `conj (u * v) = conj u * conj v` on `QuadExt F d`. -/
theorem conj_mul (u v : QuadExt F d) : conj (mul u v) = mul (conj u) (conj v) := by
  apply QuadExt.ext
  · change u.re * v.re + d * (u.im * v.im) = u.re * v.re + d * ((-u.im) * (-v.im))
    rw [neg_mul_neg]
  · change -(u.re * v.im + u.im * v.re) = u.re * (-v.im) + (-u.im) * v.re
    rw [neg_add, mul_neg, neg_mul]

-- Field law proofs
private theorem add_assoc_q (a b c : QuadExt F d) : add (add a b) c = add a (add b c) :=
  QuadExt.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)

private theorem add_comm_q (a b : QuadExt F d) : add a b = add b a :=
  QuadExt.ext (add_comm a.re b.re) (add_comm a.im b.im)

private theorem zero_add_q (a : QuadExt F d) : add zero a = a :=
  QuadExt.ext (zero_add a.re) (zero_add a.im)

private theorem add_zero_q (a : QuadExt F d) : add a zero = a :=
  QuadExt.ext (add_zero a.re) (add_zero a.im)

private theorem neg_add_cancel_q (a : QuadExt F d) : add (neg a) a = zero :=
  QuadExt.ext (neg_add_cancel a.re) (neg_add_cancel a.im)

private theorem add_neg_cancel_q (a : QuadExt F d) : add a (neg a) = zero :=
  QuadExt.ext (add_neg_cancel a.re) (add_neg_cancel a.im)

private theorem mul_comm_q (a b : QuadExt F d) : mul a b = mul b a := by
  apply QuadExt.ext
  · change a.re * b.re + d * (a.im * b.im) = b.re * a.re + d * (b.im * a.im)
    rw [mul_comm a.re b.re, mul_comm a.im b.im]
  · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [mul_comm a.re b.im, mul_comm a.im b.re, add_comm]

private theorem mul_assoc_q (a b c : QuadExt F d) : mul (mul a b) c = mul a (mul b c) := by
  apply QuadExt.ext
  · change (a.re * b.re + d * (a.im * b.im)) * c.re +
        d * ((a.re * b.im + a.im * b.re) * c.im) =
      a.re * (b.re * c.re + d * (b.im * c.im)) +
        d * (a.im * (b.re * c.im + b.im * c.re))
    rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add]
    rw [mul_assoc a.re b.re c.re,
        mul_assoc d (a.im * b.im) c.re, mul_assoc a.im b.im c.re,
        mul_assoc a.re b.im c.im, mul_assoc a.im b.re c.im,
        ← mul_assoc a.re d (b.im * c.im), mul_comm a.re d, mul_assoc d a.re (b.im * c.im),
        add_add_add_comm, add_comm (d * (a.im * (b.im * c.re))) (d * (a.im * (b.re * c.im)))]
  · change (a.re * b.re + d * (a.im * b.im)) * c.im +
        (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) +
        a.im * (b.re * c.re + d * (b.im * c.im))
    rw [add_mul, add_mul, mul_add, mul_add]
    rw [mul_assoc a.re b.re c.im,
        mul_assoc d (a.im * b.im) c.im, mul_assoc a.im b.im c.im,
        mul_assoc a.re b.im c.re, mul_assoc a.im b.re c.re,
        ← mul_assoc a.im d (b.im * c.im), mul_comm a.im d, mul_assoc d a.im (b.im * c.im),
        add_add_add_comm, add_comm (d * (a.im * (b.im * c.im))) (a.im * (b.re * c.re))]

private theorem one_mul_q (a : QuadExt F d) : mul one a = a := by
  apply QuadExt.ext
  · change (1 : F) * a.re + d * (0 * a.im) = a.re
    rw [one_mul, zero_mul, mul_zero, add_zero]
  · change (1 : F) * a.im + 0 * a.re = a.im
    rw [one_mul, zero_mul, add_zero]

private theorem mul_one_q (a : QuadExt F d) : mul a one = a := by
  rw [mul_comm_q, one_mul_q]

private theorem left_distrib_q (a b c : QuadExt F d) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  apply QuadExt.ext
  · change a.re * (b.re + c.re) + d * (a.im * (b.im + c.im)) =
      (a.re * b.re + d * (a.im * b.im)) + (a.re * c.re + d * (a.im * c.im))
    rw [mul_add, mul_add, mul_add, add_add_add_comm]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [mul_add, mul_add, add_add_add_comm]

private theorem right_distrib_q (a b c : QuadExt F d) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm_q (add a b) c, left_distrib_q, mul_comm_q c a, mul_comm_q c b]

private theorem mul_inv_cancel_q (hns : NonSquarePos F d) {a : QuadExt F d} (ha : a ≠ zero) :
    mul a (inv a) = one := by
  have hn : norm a ≠ 0 := norm_ne_zero hns ha
  apply QuadExt.ext
  · change a.re * (a.re / norm a) + d * (a.im * ((-a.im) / norm a)) = 1
    rw [div_eq_mul_inv a.re (norm a), ← mul_assoc a.re a.re (AxiomaticCircuits.inv (norm a)),
        div_eq_mul_inv (-a.im) (norm a), ← mul_assoc a.im (-a.im) (AxiomaticCircuits.inv (norm a)),
        ← mul_assoc d (a.im * (-a.im)) (AxiomaticCircuits.inv (norm a)),
        mul_neg, mul_neg, ← add_mul, ← sub_eq_add_neg]
    exact mul_inv_cancel hn
  · change a.re * ((-a.im) / norm a) + a.im * (a.re / norm a) = 0
    rw [div_eq_mul_inv (-a.im) (norm a), div_eq_mul_inv a.re (norm a),
        ← mul_assoc a.re (-a.im), ← mul_assoc a.im a.re, ← add_mul,
        mul_neg, mul_comm a.im a.re, neg_add_cancel, zero_mul]

private theorem inv_mul_cancel_q (hns : NonSquarePos F d) {a : QuadExt F d} (ha : a ≠ zero) :
    mul (inv a) a = one := by
  rw [mul_comm_q]
  exact mul_inv_cancel_q hns ha

/-! ### Constructive Positive Cone on `QuadExt F d` -/

/-- Constructive positive cone representing `0 < z.re + z.im * √d` (with `√d > 0`). -/
def QuadPos (z : QuadExt F d) : Prop :=
  ((0 : F) < z.re ∧ (0 : F) ≤ z.im) ∨
  ((0 : F) < z.re ∧ z.im < 0 ∧ d * sq z.im < sq z.re) ∨
  (z.re ≤ 0 ∧ (0 : F) < z.im ∧ sq z.re < d * sq z.im)

def lt (a b : QuadExt F d) : Prop := QuadPos (sub b a)
def le (a b : QuadExt F d) : Prop := lt a b ∨ a = b

private theorem quadPos_not_zero : ¬ QuadPos (zero : QuadExt F d) := by
  intro h
  cases h with
  | inl h1 => exact OrderedField.lt_irrefl 0 h1.1
  | inr hor =>
    cases hor with
    | inl h2 => exact OrderedField.lt_irrefl 0 h2.1
    | inr h3 => exact OrderedField.lt_irrefl 0 h3.2.1

private theorem quadPos_one : QuadPos (one : QuadExt F d) :=
  Or.inl ⟨OrderedField.zero_lt_one, le_refl 0⟩

private theorem quadPos_smul_pos {c : F} (hc : (0 : F) < c) {z : QuadExt F d}
    (hz : QuadPos z) : QuadPos (d := d) ⟨c * z.re, c * z.im⟩ := by
  have hcsq : (0 : F) < sq c := sq_pos_of_ne_zero (ne_of_gt hc)
  cases hz with
  | inl h1 =>
    exact Or.inl ⟨OrderedField.mul_pos hc h1.1, mul_nonneg (le_of_lt hc) h1.2⟩
  | inr hor =>
    cases hor with
    | inl h2 =>
      refine Or.inr (Or.inl ⟨OrderedField.mul_pos hc h2.1,
        ar_mul_neg_of_pos_of_neg hc h2.2.1, ?_⟩)
      rw [ar_sq_mul c z.im, ar_sq_mul c z.re, ← mul_assoc, mul_comm d (sq c), mul_assoc]
      exact ar_mul_lt_mul_of_pos_left hcsq h2.2.2
    | inr h3 =>
      have hcre : c * z.re ≤ 0 := by
        cases (le_iff_lt_or_eq z.re 0).mp h3.1 with
        | inl hneg => exact le_of_lt (ar_mul_neg_of_pos_of_neg hc hneg)
        | inr heq => rw [heq, mul_zero]; exact le_refl 0
      refine Or.inr (Or.inr ⟨hcre, OrderedField.mul_pos hc h3.2.1, ?_⟩)
      rw [ar_sq_mul c z.re, ar_sq_mul c z.im, ← mul_assoc, mul_comm d (sq c), mul_assoc]
      exact ar_mul_lt_mul_of_pos_left hcsq h3.2.2

private theorem quadPos_mul_rad (hd : (0 : F) < d) {z : QuadExt F d}
    (hz : QuadPos z) : QuadPos (mul rad z) := by
  change QuadPos ⟨(0 : F) * z.re + d * (1 * z.im), (0 : F) * z.im + 1 * z.re⟩
  rw [zero_mul, one_mul, zero_add, zero_mul, one_mul, zero_add]
  cases hz with
  | inl h1 =>
    cases (le_iff_lt_or_eq 0 z.im).mp h1.2 with
    | inl him => exact Or.inl ⟨OrderedField.mul_pos hd him, le_of_lt h1.1⟩
    | inr him0 =>
      refine Or.inr (Or.inr ⟨?_, h1.1, ?_⟩)
      · rw [← him0, mul_zero]; exact le_refl 0
      · rw [← him0, mul_zero]; unfold sq; rw [mul_zero]
        exact OrderedField.mul_pos hd (sq_pos_of_ne_zero (ne_of_gt h1.1))
  | inr hor =>
    cases hor with
    | inl h2 =>
      refine Or.inr (Or.inr ⟨le_of_lt (ar_mul_neg_of_pos_of_neg hd h2.2.1), h2.1, ?_⟩)
      rw [ar_sq_mul d z.im]
      unfold sq
      rw [mul_assoc d d (z.im * z.im)]
      exact ar_mul_lt_mul_of_pos_left hd h2.2.2
    | inr h3 =>
      cases (le_iff_lt_or_eq z.re 0).mp h3.1 with
      | inl hre_neg =>
        refine Or.inr (Or.inl ⟨OrderedField.mul_pos hd h3.2.1, hre_neg, ?_⟩)
        rw [ar_sq_mul d z.im]
        unfold sq
        rw [mul_assoc d d (z.im * z.im)]
        exact ar_mul_lt_mul_of_pos_left hd h3.2.2
      | inr hre0 =>
        exact Or.inl ⟨OrderedField.mul_pos hd h3.2.1, by rw [hre0]; exact le_refl 0⟩

private theorem quadPos_add (hd : (0 : F) < d) {u v : QuadExt F d}
    (hu : QuadPos u) (hv : QuadPos v) : QuadPos (add u v) := by
  -- Helper for branch (1, 2)
  have h12 : ∀ {a1 b1 a2 b2 : F},
      (0 : F) < a1 → (0 : F) ≤ b1 →
      (0 : F) < a2 → b2 < 0 → d * sq b2 < sq a2 →
      QuadPos (d := d) ⟨a1 + a2, b1 + b2⟩ := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 h2
    have hre : (0 : F) < a1 + a2 := add_pos ha1 ha2
    cases OrderedField.lt_trichotomy (b1 + b2) 0 with
    | inl hneg =>
      refine Or.inr (Or.inl ⟨hre, hneg, ?_⟩)
      have hnb_le : -(b1 + b2) ≤ -b2 := by
        have h := ar_add_le_add_left hb1 b2
        rw [add_zero, add_comm b2 b1] at h
        exact ar_neg_le_neg h
      have hsq_b : sq (b1 + b2) ≤ sq b2 := by
        rw [← ar_sq_neg (b1 + b2), ← ar_sq_neg b2]
        exact ar_sq_le_sq_of_nonneg (le_of_lt (neg_pos_of_neg hneg)) hnb_le
      have hsq_a : sq a2 < sq (a1 + a2) :=
        ar_sq_lt_sq_of_nonneg (le_of_lt ha2) (by
          have h := ar_add_lt_add_right ha1 a2; rw [zero_add] at h; exact h)
      have hdb : d * sq (b1 + b2) ≤ d * sq b2 := ar_mul_le_mul_of_nonneg_left (le_of_lt hd) hsq_b
      exact OrderedField.lt_trans
        (by cases (le_iff_lt_or_eq _ _).mp hdb with
            | inl h => exact OrderedField.lt_trans h h2
            | inr e => exact e ▸ h2)
        hsq_a
    | inr hor =>
      cases hor with
      | inl heq => exact Or.inl ⟨hre, by rw [heq]; exact le_refl 0⟩
      | inr hpos => exact Or.inl ⟨hre, le_of_lt hpos⟩
  -- Helper for branch (1, 3)
  have h13 : ∀ {a1 b1 a2 b2 : F},
      (0 : F) < a1 → (0 : F) ≤ b1 →
      a2 ≤ 0 → (0 : F) < b2 → sq a2 < d * sq b2 →
      QuadPos (d := d) ⟨a1 + a2, b1 + b2⟩ := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 h3
    have him : (0 : F) < b1 + b2 := add_pos_of_nonneg_of_pos hb1 hb2
    cases OrderedField.lt_trichotomy 0 (a1 + a2) with
    | inl hpos => exact Or.inl ⟨hpos, le_of_lt him⟩
    | inr hor =>
      have hre : a1 + a2 ≤ 0 := by
        cases hor with
        | inl heq => rw [← heq]; exact le_refl 0
        | inr hneg => exact le_of_lt hneg
      refine Or.inr (Or.inr ⟨hre, him, ?_⟩)
      have hna_lt : -(a1 + a2) < -a2 := by
        have h := ar_add_lt_add_right ha1 a2
        rw [zero_add] at h
        exact ar_neg_lt_neg h
      have hsq_a : sq (a1 + a2) < sq a2 := by
        rw [← ar_sq_neg (a1 + a2), ← ar_sq_neg a2]
        exact ar_sq_lt_sq_of_nonneg (ar_neg_nonneg_of_nonpos hre) hna_lt
      have hsq_b : sq b2 ≤ sq (b1 + b2) :=
        ar_sq_le_sq_of_nonneg (le_of_lt hb2) (by
          have h := ar_add_le_add_left hb1 b2; rw [add_zero, add_comm b2 b1] at h; exact h)
      have hdb : d * sq b2 ≤ d * sq (b1 + b2) := ar_mul_le_mul_of_nonneg_left (le_of_lt hd) hsq_b
      cases (le_iff_lt_or_eq _ _).mp hdb with
      | inl hlt => exact OrderedField.lt_trans (OrderedField.lt_trans hsq_a h3) hlt
      | inr heq => exact heq ▸ OrderedField.lt_trans hsq_a h3
  have ar_lt_of_not_le : ∀ {x y : F}, ¬ (y ≤ x) → x < y := fun {x y} h => by
    cases OrderedField.lt_trichotomy x y with
    | inl hlt => exact hlt
    | inr hor =>
      cases hor with
      | inl heq => exact False.elim (h (heq ▸ le_refl x))
      | inr hgt => exact False.elim (h (le_of_lt hgt))
  -- Helper for branch (2, 3)
  have h23 : ∀ {a1 b1 a2 b2 : F},
      (0 : F) < a1 → b1 < 0 → d * sq b1 < sq a1 →
      a2 ≤ 0 → (0 : F) < b2 → sq a2 < d * sq b2 →
      QuadPos (d := d) ⟨a1 + a2, b1 + b2⟩ := by
    intro a1 b1 a2 b2 ha1 hb1 h2 ha2 hb2 h3
    cases OrderedField.lt_trichotomy 0 (a1 + a2) with
    | inl hre_pos =>
      cases OrderedField.lt_trichotomy (b1 + b2) 0 with
      | inl him_neg =>
        refine Or.inr (Or.inl ⟨hre_pos, him_neg, ?_⟩)
        apply ar_lt_of_not_le
        intro hle
        exact False.elim (by
          have h_cs := ar_quad_cs_lt_rev_le_lt hd
            (le_of_lt hre_pos) (ar_neg_nonneg_of_nonpos ha2)
            (neg_pos_of_neg him_neg) hb2
            (by rw [ar_sq_neg (b1 + b2)]; exact hle)
            (by rw [ar_sq_neg a2]; exact h3)
          have h_a_eq : (a1 + a2) + (-a2) = a1 := by rw [add_assoc, add_neg_cancel, add_zero]
          have h_b_eq : -(b1 + b2) + b2 = -b1 := by
            rw [neg_add, add_assoc, neg_add_cancel, add_zero]
          rw [h_a_eq, h_b_eq, ar_sq_neg b1] at h_cs
          exact ar_not_lt_of_lt h2 h_cs)
      | inr hor =>
        cases hor with
        | inl heq => exact Or.inl ⟨hre_pos, by change (0 : F) ≤ b1 + b2; rw [heq]; exact le_refl _⟩
        | inr hpos => exact Or.inl ⟨hre_pos, le_of_lt hpos⟩
    | inr hor_a =>
      have hre_le : a1 + a2 ≤ 0 := by
        cases hor_a with
        | inl heq => rw [← heq]; exact le_refl 0
        | inr hneg => exact le_of_lt hneg
      cases OrderedField.lt_trichotomy 0 (b1 + b2) with
      | inl him_pos =>
        refine Or.inr (Or.inr ⟨hre_le, him_pos, ?_⟩)
        cases OrderedField.lt_trichotomy (sq (a1 + a2)) (d * sq (b1 + b2)) with
        | inl hlt => exact hlt
        | inr hor_sq =>
          have hle : d * sq (b1 + b2) ≤ sq (a1 + a2) := by
            cases hor_sq with
            | inl heq => exact heq ▸ le_refl _
            | inr hgt => exact le_of_lt hgt
          have h_cs := ar_quad_cs_lt_le_lt hd
            (ar_neg_nonneg_of_nonpos hre_le) (le_of_lt ha1)
            him_pos (neg_pos_of_neg hb1)
            (by rw [ar_sq_neg (a1 + a2)]; exact hle)
            (by rw [ar_sq_neg b1]; exact h2)
          have h_a_eq : -(a1 + a2) + a1 = -a2 := by
            rw [neg_add, add_comm (-a1) (-a2), add_assoc, neg_add_cancel, add_zero]
          have h_b_eq : (b1 + b2) + (-b1) = b2 := by
            rw [add_comm b1 b2, add_assoc, add_neg_cancel, add_zero]
          rw [h_a_eq, h_b_eq, ar_sq_neg a2] at h_cs
          exact False.elim (ar_not_lt_of_lt h3 h_cs)
      | inr hor_b =>
        -- Both a1 + a2 ≤ 0 and b1 + b2 ≤ 0: contradiction!
        have hna_le : a1 ≤ -a2 := by
          have h := ar_add_le_add_left (ar_neg_nonneg_of_nonpos hre_le) a1
          rw [add_zero, neg_add, ← add_assoc, add_neg_cancel, zero_add] at h
          exact h
        have hnb_le : b2 ≤ -b1 := by
          have hnb_nonneg : (0 : F) ≤ -(b1 + b2) := by
            cases hor_b with
            | inl heq => rw [← heq, neg_zero]; exact le_refl 0
            | inr hneg => exact le_of_lt (neg_pos_of_neg hneg)
          have h := ar_add_le_add_left hnb_nonneg b2
          rw [add_zero, neg_add, add_comm (-b1) (-b2), ← add_assoc, add_neg_cancel, zero_add] at h
          exact h
        have hsq_a : sq a1 ≤ sq a2 := by
          rw [← ar_sq_neg a2]
          exact ar_sq_le_sq_of_nonneg (le_of_lt ha1) hna_le
        have hsq_b : sq b2 ≤ sq b1 := by
          rw [← ar_sq_neg b1]
          exact ar_sq_le_sq_of_nonneg (le_of_lt hb2) hnb_le
        have hdb : d * sq b2 ≤ d * sq b1 := ar_mul_le_mul_of_nonneg_left (le_of_lt hd) hsq_b
        have hchain : sq a1 < d * sq b1 := by
          have h1' : sq a1 < d * sq b2 := by
            cases (le_iff_lt_or_eq _ _).mp hsq_a with
            | inl hlt => exact OrderedField.lt_trans hlt h3
            | inr heq => exact heq ▸ h3
          cases (le_iff_lt_or_eq _ _).mp hdb with
          | inl hlt => exact OrderedField.lt_trans h1' hlt
          | inr heq => exact heq ▸ h1'
        exact False.elim (ar_not_lt_of_lt h2 hchain)
  -- Dispatch the 9 cases
  cases hu with
  | inl hu1 =>
    cases hv with
    | inl hv1 => exact Or.inl ⟨add_pos hu1.1 hv1.1, add_nonneg hu1.2 hv1.2⟩
    | inr hvr =>
      cases hvr with
      | inl hv2 => exact h12 hu1.1 hu1.2 hv2.1 hv2.2.1 hv2.2.2
      | inr hv3 => exact h13 hu1.1 hu1.2 hv3.1 hv3.2.1 hv3.2.2
  | inr hur =>
    cases hur with
    | inl hu2 =>
      cases hv with
      | inl hv1 =>
        rw [add_comm_q u v]
        exact h12 hv1.1 hv1.2 hu2.1 hu2.2.1 hu2.2.2
      | inr hvr =>
        cases hvr with
        | inl hv2 =>
          refine Or.inr (Or.inl ⟨add_pos hu2.1 hv2.1,
            by have h := ar_add_lt_add hu2.2.1 hv2.2.1; rw [zero_add] at h; exact h, ?_⟩)
          have h := ar_quad_cs_lt hd
            (le_of_lt hu2.1) (le_of_lt hv2.1)
            (neg_pos_of_neg hu2.2.1) (neg_pos_of_neg hv2.2.1)
            (by rw [ar_sq_neg u.im]; exact hu2.2.2)
            (by rw [ar_sq_neg v.im]; exact hv2.2.2)
          rw [← neg_add u.im v.im, ar_sq_neg (u.im + v.im)] at h
          exact h
        | inr hv3 => exact h23 hu2.1 hu2.2.1 hu2.2.2 hv3.1 hv3.2.1 hv3.2.2
    | inr hu3 =>
      cases hv with
      | inl hv1 =>
        rw [add_comm_q u v]
        exact h13 hv1.1 hv1.2 hu3.1 hu3.2.1 hu3.2.2
      | inr hvr =>
        cases hvr with
        | inl hv2 =>
          rw [add_comm_q u v]
          exact h23 hv2.1 hv2.2.1 hv2.2.2 hu3.1 hu3.2.1 hu3.2.2
        | inr hv3 =>
          have hre_le : u.re + v.re ≤ 0 := by
            have h := ar_add_le_add_left hv3.1 u.re
            rw [add_zero] at h
            cases (le_iff_lt_or_eq (u.re + v.re) u.re).mp h with
            | inl hlt =>
              cases (le_iff_lt_or_eq u.re 0).mp hu3.1 with
              | inl hlt' => exact le_of_lt (OrderedField.lt_trans hlt hlt')
              | inr heq' => exact le_of_lt (heq' ▸ hlt)
            | inr heq => exact by rw [heq]; exact hu3.1
          refine Or.inr (Or.inr ⟨hre_le, add_pos hu3.2.1 hv3.2.1, ?_⟩)
          have h := ar_quad_cs_lt_rev hd
            (ar_neg_nonneg_of_nonpos hu3.1) (ar_neg_nonneg_of_nonpos hv3.1)
            hu3.2.1 hv3.2.1
            (by rw [ar_sq_neg u.re]; exact hu3.2.2)
            (by rw [ar_sq_neg v.re]; exact hv3.2.2)
          rw [← neg_add u.re v.re, ar_sq_neg (u.re + v.re)] at h
          exact h

private theorem quadPos_mul (hd : (0 : F) < d) {u v : QuadExt F d}
    (hu : QuadPos u) (hv : QuadPos v) : QuadPos (mul u v) := by
  -- Helper when u is in branch 1
  have h1 : ∀ {x y : QuadExt F d}, (0 : F) < x.re → (0 : F) ≤ x.im → QuadPos y →
      QuadPos (mul x y) := by
    intro x y hxre hxim hy
    have hsplit : mul x y = add ⟨x.re * y.re, x.re * y.im⟩
        (mul ⟨0, x.im⟩ y) := by
      apply QuadExt.ext
      · change x.re * y.re + d * (x.im * y.im) = x.re * y.re + ((0 : F) * y.re + d * (x.im * y.im))
        rw [zero_mul (y.re), zero_add]
      · change x.re * y.im + x.im * y.re = x.re * y.im + ((0 : F) * y.im + x.im * y.re)
        rw [zero_mul (y.im), zero_add]
    rw [hsplit]
    cases (le_iff_lt_or_eq 0 x.im).mp hxim with
    | inl hpos =>
      have hterm2 : mul ⟨0, x.im⟩ y = ⟨x.im * (mul rad y).re, x.im * (mul rad y).im⟩ := by
        apply QuadExt.ext
        · change (0 : F) * y.re + d * (x.im * y.im) =
            x.im * ((0 : F) * y.re + d * (1 * y.im))
          rw [zero_mul y.re, zero_add, zero_add, one_mul,
              ← mul_assoc, mul_comm d x.im, mul_assoc]
        · change (0 : F) * y.im + x.im * y.re =
            x.im * ((0 : F) * y.im + 1 * y.re)
          rw [zero_mul y.im, zero_add, zero_add, one_mul]
      rw [hterm2]
      exact quadPos_add hd (quadPos_smul_pos hxre hy) (quadPos_smul_pos hpos (quadPos_mul_rad hd hy))
    | inr hzero =>
      have hterm2 : mul ⟨0, x.im⟩ y = zero := by
        apply QuadExt.ext
        · change (0 : F) * y.re + d * (x.im * y.im) = 0
          rw [← hzero, zero_mul, zero_mul, mul_zero, add_zero]
        · change (0 : F) * y.im + x.im * y.re = 0
          rw [← hzero, zero_mul, zero_mul, add_zero]
      rw [hterm2, add_zero_q]
      exact quadPos_smul_pos hxre hy
  cases hu with
  | inl hu1 => exact h1 hu1.1 hu1.2 hv
  | inr hur =>
    cases hv with
    | inl hv1 => rw [mul_comm_q]; exact h1 hv1.1 hv1.2 (Or.inr hur)
    | inr hvr =>
      cases hur with
      | inl hu2 =>
        cases hvr with
        | inl hv2 =>
          -- (2, 2): re > 0, im < 0, norm > 0
          have hre : (0 : F) < u.re * v.re + d * (u.im * v.im) :=
            add_pos (OrderedField.mul_pos hu2.1 hv2.1)
              (OrderedField.mul_pos hd (ar_neg_mul_pos_of_neg hu2.2.1 hv2.2.1))
          have him : u.re * v.im + u.im * v.re < 0 := by
            have ha := ar_mul_neg_of_pos_of_neg hu2.1 hv2.2.1
            have hb := ar_mul_neg_of_neg_of_pos hu2.2.1 hv2.1
            have h := ar_add_lt_add ha hb; rw [add_zero] at h; exact h
          have hnorm : (0 : F) < norm (mul u v) := by
            rw [norm_mul]
            exact OrderedField.mul_pos (ar_sub_pos_of_lt hu2.2.2) (ar_sub_pos_of_lt hv2.2.2)
          exact Or.inr (Or.inl ⟨hre, him, ar_lt_of_sub_pos hnorm⟩)
        | inr hv3 =>
          -- (2, 3): re < 0, im > 0, norm < 0
          have hre : u.re * v.re + d * (u.im * v.im) ≤ 0 := by
            have ha : u.re * v.re ≤ 0 := by
              cases (le_iff_lt_or_eq v.re 0).mp hv3.1 with
              | inl hlt => exact le_of_lt (ar_mul_neg_of_pos_of_neg hu2.1 hlt)
              | inr heq => rw [heq, mul_zero]; exact le_refl 0
            have hb : d * (u.im * v.im) < 0 :=
              ar_mul_neg_of_pos_of_neg hd (ar_mul_neg_of_neg_of_pos hu2.2.1 hv3.2.1)
            exact le_of_lt (ar_add_lt_add_of_le_of_lt ha hb |> fun h => by rwa [add_zero] at h)
          have him : (0 : F) < u.re * v.im + u.im * v.re := by
            have ha : (0 : F) < u.re * v.im := OrderedField.mul_pos hu2.1 hv3.2.1
            have hb : (0 : F) ≤ u.im * v.re := by
              cases (le_iff_lt_or_eq v.re 0).mp hv3.1 with
              | inl hlt => exact le_of_lt (ar_neg_mul_pos_of_neg hu2.2.1 hlt)
              | inr heq => rw [heq, mul_zero]; exact le_refl 0
            exact add_pos_of_pos_of_nonneg ha hb
          have hnorm_neg : norm (mul u v) < 0 := by
            rw [norm_mul]
            have hnv : norm v < 0 := by
              have h := ar_sub_pos_of_lt hv3.2.2
              have h1' := OrderedField.add_lt_add_left h (norm v)
              unfold norm at h1' ⊢
              rw [add_zero, sub_add_sub_cancel, sub_self] at h1'
              exact h1'
            exact ar_mul_neg_of_pos_of_neg (ar_sub_pos_of_lt hu2.2.2) hnv
          have hsq : sq (mul u v).re < d * sq (mul u v).im := by
            have h := OrderedField.add_lt_add_left hnorm_neg (d * sq (mul u v).im)
            unfold norm at h
            rw [add_zero, add_comm (d * sq (mul u v).im), sub_add_cancel] at h
            exact h
          exact Or.inr (Or.inr ⟨hre, him, hsq⟩)
      | inr hu3 =>
        cases hvr with
        | inl hv2 =>
          -- (3, 2): symmetric to (2, 3)
          rw [mul_comm_q]
          have hre : v.re * u.re + d * (v.im * u.im) ≤ 0 := by
            have ha : v.re * u.re ≤ 0 := by
              cases (le_iff_lt_or_eq u.re 0).mp hu3.1 with
              | inl hlt => exact le_of_lt (ar_mul_neg_of_pos_of_neg hv2.1 hlt)
              | inr heq => rw [heq, mul_zero]; exact le_refl 0
            have hb : d * (v.im * u.im) < 0 :=
              ar_mul_neg_of_pos_of_neg hd (ar_mul_neg_of_neg_of_pos hv2.2.1 hu3.2.1)
            exact le_of_lt (ar_add_lt_add_of_le_of_lt ha hb |> fun h => by rwa [add_zero] at h)
          have him : (0 : F) < v.re * u.im + v.im * u.re := by
            have ha : (0 : F) < v.re * u.im := OrderedField.mul_pos hv2.1 hu3.2.1
            have hb : (0 : F) ≤ v.im * u.re := by
              cases (le_iff_lt_or_eq u.re 0).mp hu3.1 with
              | inl hlt => exact le_of_lt (ar_neg_mul_pos_of_neg hv2.2.1 hlt)
              | inr heq => rw [heq, mul_zero]; exact le_refl 0
            exact add_pos_of_pos_of_nonneg ha hb
          have hnorm_neg : norm (mul v u) < 0 := by
            rw [norm_mul]
            have hnu : norm u < 0 := by
              have h := ar_sub_pos_of_lt hu3.2.2
              have h1' := OrderedField.add_lt_add_left h (norm u)
              unfold norm at h1' ⊢
              rw [add_zero, sub_add_sub_cancel, sub_self] at h1'
              exact h1'
            exact ar_mul_neg_of_pos_of_neg (ar_sub_pos_of_lt hv2.2.2) hnu
          have hsq : sq (mul v u).re < d * sq (mul v u).im := by
            have h := OrderedField.add_lt_add_left hnorm_neg (d * sq (mul v u).im)
            unfold norm at h
            rw [add_zero, add_comm (d * sq (mul v u).im), sub_add_cancel] at h
            exact h
          exact Or.inr (Or.inr ⟨hre, him, hsq⟩)
        | inr hv3 =>
          -- (3, 3): re > 0, im ≤ 0, norm > 0
          have hre : (0 : F) < u.re * v.re + d * (u.im * v.im) := by
            have ha : (0 : F) ≤ u.re * v.re := by
              have h := mul_nonneg (ar_neg_nonneg_of_nonpos hu3.1) (ar_neg_nonneg_of_nonpos hv3.1)
              rwa [neg_mul_neg] at h
            exact add_pos_of_nonneg_of_pos ha
              (OrderedField.mul_pos hd (OrderedField.mul_pos hu3.2.1 hv3.2.1))
          have him : u.re * v.im + u.im * v.re ≤ 0 := by
            have ha : u.re * v.im ≤ 0 := by
              cases (le_iff_lt_or_eq u.re 0).mp hu3.1 with
              | inl hlt => exact le_of_lt (ar_mul_neg_of_neg_of_pos hlt hv3.2.1)
              | inr heq => rw [heq, zero_mul]; exact le_refl 0
            have hb : u.im * v.re ≤ 0 := by
              cases (le_iff_lt_or_eq v.re 0).mp hv3.1 with
              | inl hlt => exact le_of_lt (ar_mul_neg_of_pos_of_neg hu3.2.1 hlt)
              | inr heq => rw [heq, mul_zero]; exact le_refl 0
            have h := ar_add_le_add_left hb (u.re * v.im)
            rw [add_zero] at h
            cases (le_iff_lt_or_eq (u.re * v.im + u.im * v.re) (u.re * v.im)).mp h with
            | inl hlt =>
              cases (le_iff_lt_or_eq (u.re * v.im) 0).mp ha with
              | inl hlt' => exact le_of_lt (OrderedField.lt_trans hlt hlt')
              | inr heq' => exact le_of_lt (heq' ▸ hlt)
            | inr heq => rw [heq]; exact ha
          have hnorm : (0 : F) < norm (mul u v) := by
            rw [norm_mul]
            have hnu : norm u < 0 := by
              have h := ar_sub_pos_of_lt hu3.2.2
              have h1' := OrderedField.add_lt_add_left h (norm u)
              unfold norm at h1' ⊢
              rw [add_zero, sub_add_sub_cancel, sub_self] at h1'
              exact h1'
            have hnv : norm v < 0 := by
              have h := ar_sub_pos_of_lt hv3.2.2
              have h1' := OrderedField.add_lt_add_left h (norm v)
              unfold norm at h1' ⊢
              rw [add_zero, sub_add_sub_cancel, sub_self] at h1'
              exact h1'
            exact ar_neg_mul_pos_of_neg hnu hnv
          cases (le_iff_lt_or_eq (mul u v).im 0).mp him with
          | inl hlt => exact Or.inr (Or.inl ⟨hre, hlt, ar_lt_of_sub_pos hnorm⟩)
          | inr heq => exact Or.inl ⟨hre, by rw [heq]; exact le_refl 0⟩

private theorem quadPos_trichotomy (hns : NonSquarePos F d) (z : QuadExt F d) :
    QuadPos z ∨ z = zero ∨ QuadPos (neg z) := by
  cases OrderedField.lt_trichotomy 0 z.re with
  | inl hre_pos =>
    cases OrderedField.lt_trichotomy 0 z.im with
    | inl him_pos => exact Or.inl (Or.inl ⟨hre_pos, le_of_lt him_pos⟩)
    | inr hor =>
      cases hor with
      | inl him0 => exact Or.inl (Or.inl ⟨hre_pos, by rw [← him0]; exact le_refl 0⟩)
      | inr him_neg =>
        cases OrderedField.lt_trichotomy (d * sq z.im) (sq z.re) with
        | inl hlt => exact Or.inl (Or.inr (Or.inl ⟨hre_pos, him_neg, hlt⟩))
        | inr hor2 =>
          cases hor2 with
          | inl heq =>
            have ⟨hr, _⟩ := norm_eq_zero_imp hns (sub_eq_zero_iff.mpr heq.symm)
            exact False.elim (ne_of_gt hre_pos hr)
          | inr hgt =>
            refine Or.inr (Or.inr (Or.inr (Or.inr
              ⟨le_of_lt (by have h := ar_neg_lt_neg hre_pos; rwa [neg_zero] at h),
               neg_pos_of_neg him_neg, ?_⟩)))
            change sq (-z.re) < d * sq (-z.im)
            change sq (-z.re) < d * sq (-z.im)
            rw [ar_sq_neg z.re, ar_sq_neg z.im]
            exact hgt
  | inr hor_re =>
    cases hor_re with
    | inl hre0 =>
      cases OrderedField.lt_trichotomy 0 z.im with
      | inl him_pos =>
        refine Or.inl (Or.inr (Or.inr ⟨by change z.re ≤ 0; rw [← hre0]; exact le_refl 0, him_pos, ?_⟩))
        rw [← hre0]; unfold sq; rw [mul_zero]
        exact OrderedField.mul_pos hns.d_pos (sq_pos_of_ne_zero (ne_of_gt him_pos))
      | inr hor_im =>
        cases hor_im with
        | inl him0 => exact Or.inr (Or.inl (QuadExt.ext hre0.symm him0.symm))
        | inr him_neg =>
          refine Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by change -z.re ≤ 0; rw [← hre0, neg_zero]; exact le_refl 0, neg_pos_of_neg him_neg, ?_⟩)))
          change sq (-z.re) < d * sq (-z.im)
          rw [← hre0, neg_zero, ar_sq_neg z.im]; unfold sq; rw [mul_zero]
          exact OrderedField.mul_pos hns.d_pos (sq_pos_of_ne_zero (fun h =>
            OrderedField.lt_irrefl 0 (h ▸ him_neg)))
    | inr hre_neg =>
      cases OrderedField.lt_trichotomy 0 z.im with
      | inl him_pos =>
        cases OrderedField.lt_trichotomy (sq z.re) (d * sq z.im) with
        | inl hlt => exact Or.inl (Or.inr (Or.inr ⟨le_of_lt hre_neg, him_pos, hlt⟩))
        | inr hor2 =>
          cases hor2 with
          | inl heq =>
            have ⟨_, hi⟩ := norm_eq_zero_imp hns (sub_eq_zero_iff.mpr heq)
            exact False.elim (ne_of_gt him_pos hi)
          | inr hgt =>
            refine Or.inr (Or.inr (Or.inr (Or.inl
              ⟨neg_pos_of_neg hre_neg,
               by have h := ar_neg_lt_neg him_pos; rwa [neg_zero] at h, ?_⟩)))
            change d * sq (-z.im) < sq (-z.re)
            change d * sq (-z.im) < sq (-z.re)
            change d * sq (-z.im) < sq (-z.re)
            rw [ar_sq_neg z.re, ar_sq_neg z.im]
            exact hgt
      | inr hor_im =>
        cases hor_im with
        | inl him0 =>
          exact Or.inr (Or.inr (Or.inl ⟨neg_pos_of_neg hre_neg,
            by change (0 : F) ≤ -z.im; rw [← him0, neg_zero]; exact le_refl 0⟩))
        | inr him_neg =>
          exact Or.inr (Or.inr (Or.inl ⟨neg_pos_of_neg hre_neg,
            le_of_lt (neg_pos_of_neg him_neg)⟩))

private def quadPos_dec [DecidableRel ((· < ·) : F → F → Prop)] (z : QuadExt F d) :
    Decidable (QuadPos z) := by
  unfold QuadPos
  have d_re_pos : Decidable ((0 : F) < z.re) := inferInstance
  have d_im_neg : Decidable (z.im < 0) := inferInstance
  have d_re_gt0 : Decidable ((0 : F) < z.re) := d_re_pos
  have d_im_pos : Decidable ((0 : F) < z.im) := inferInstance
  have d_sq1 : Decidable (d * sq z.im < sq z.re) := inferInstance
  have d_sq2 : Decidable (sq z.re < d * sq z.im) := inferInstance
  match d_re_gt0, d_im_neg, d_im_pos, d_sq1, d_sq2 with
  | isTrue hr, isFalse hni, _, _, _ =>
    exact isTrue (Or.inl ⟨hr, ar_le_of_not_lt hni⟩)
  | isTrue hr, isTrue hi, _, isTrue hs, _ =>
    exact isTrue (Or.inr (Or.inl ⟨hr, hi, hs⟩))
  | isTrue hr, isTrue hi, _, isFalse hns, _ =>
    refine isFalse (fun h => ?_)
    cases h with
    | inl h1 => exact ar_not_lt_of_le h1.2 hi
    | inr hor =>
      cases hor with
      | inl h2 => exact hns h2.2.2
      | inr h3 => exact ar_not_lt_of_le h3.1 hr
  | isFalse hnr, _, isTrue hi, _, isTrue hs =>
    exact isTrue (Or.inr (Or.inr ⟨ar_le_of_not_lt hnr, hi, hs⟩))
  | isFalse hnr, _, isTrue hi, _, isFalse hns =>
    refine isFalse (fun h => ?_)
    cases h with
    | inl h1 => exact hnr h1.1
    | inr hor =>
      cases hor with
      | inl h2 => exact hnr h2.1
      | inr h3 => exact hns h3.2.2
  | isFalse hnr, _, isFalse hni, _, _ =>
    refine isFalse (fun h => ?_)
    cases h with
    | inl h1 => exact hnr h1.1
    | inr hor =>
      cases hor with
      | inl h2 => exact hnr h2.1
      | inr h3 => exact hni h3.2.1

end Ops

end QuadExt

instance instAddQuadExt {F : Type u} [OrderedField F] {d : F} : Add (QuadExt F d) :=
  ⟨QuadExt.add⟩
instance instSubQuadExt {F : Type u} [OrderedField F] {d : F} : Sub (QuadExt F d) :=
  ⟨QuadExt.sub⟩
instance instNegQuadExt {F : Type u} [OrderedField F] {d : F} : Neg (QuadExt F d) :=
  ⟨QuadExt.neg⟩
instance instMulQuadExt {F : Type u} [OrderedField F] {d : F} : Mul (QuadExt F d) :=
  ⟨QuadExt.mul⟩
instance instDivQuadExt {F : Type u} [OrderedField F] {d : F} : Div (QuadExt F d) :=
  ⟨QuadExt.div⟩
instance instLTQuadExt {F : Type u} [OrderedField F] {d : F} : LT (QuadExt F d) :=
  ⟨QuadExt.lt⟩
instance instLEQuadExt {F : Type u} [OrderedField F] {d : F} : LE (QuadExt F d) :=
  ⟨QuadExt.le⟩

instance instDecidableRelLtQuadExt {F : Type u} [OrderedField F] {d : F}
    [DecidableRel ((· < ·) : F → F → Prop)] :
    DecidableRel ((· < ·) : QuadExt F d → QuadExt F d → Prop) := fun a b =>
  QuadExt.quadPos_dec (QuadExt.sub b a)

/-- Automatic zero-axiom `OrderedField` instance on `QuadExt F d` for any `NonSquarePosClass F d`. -/
instance instOrderedFieldQuadExt {F : Type u} [OrderedField F] {d : F}
    [FactNonSq : NonSquarePosClass F d] : OrderedField (QuadExt F d) where
  toAdd := inferInstance
  toSub := inferInstance
  toNeg := inferInstance
  toMul := inferInstance
  toDiv := inferInstance
  toLT  := inferInstance
  toLE  := inferInstance
  zero := QuadExt.zero
  one  := QuadExt.one
  inv  := QuadExt.inv
  sub_def := fun a b => QuadExt.ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)
  div_def := fun _ _ => rfl
  le_def  := fun _ _ => Iff.rfl
  add_assoc := QuadExt.add_assoc_q
  add_comm  := QuadExt.add_comm_q
  zero_add  := QuadExt.zero_add_q
  add_zero  := QuadExt.add_zero_q
  neg_add_cancel := QuadExt.neg_add_cancel_q
  add_neg_cancel := QuadExt.add_neg_cancel_q
  mul_assoc := QuadExt.mul_assoc_q
  mul_comm  := QuadExt.mul_comm_q
  one_mul   := QuadExt.one_mul_q
  mul_one   := QuadExt.mul_one_q
  mul_inv_cancel := fun h => QuadExt.mul_inv_cancel_q FactNonSq.proof h
  inv_mul_cancel := fun h => QuadExt.inv_mul_cancel_q FactNonSq.proof h
  left_distrib  := QuadExt.left_distrib_q
  right_distrib := QuadExt.right_distrib_q
  zero_lt_one := by
    change QuadExt.QuadPos (QuadExt.sub QuadExt.one QuadExt.zero)
    have h : QuadExt.sub (QuadExt.one : QuadExt F d) QuadExt.zero = QuadExt.one :=
      QuadExt.ext (sub_zero 1) (sub_zero 0)
    rw [h]
    exact QuadExt.quadPos_one
  lt_irrefl := fun a h => by
    change QuadExt.QuadPos (QuadExt.sub a a) at h
    have h0 : QuadExt.sub a a = QuadExt.zero := QuadExt.ext (sub_self a.re) (sub_self a.im)
    rw [h0] at h
    exact QuadExt.quadPos_not_zero h
  lt_trans := fun {a b c} h1 h2 => by
    change QuadExt.QuadPos (QuadExt.sub b a) at h1
    change QuadExt.QuadPos (QuadExt.sub c b) at h2
    change QuadExt.QuadPos (QuadExt.sub c a)
    have heq : QuadExt.sub c a = QuadExt.add (QuadExt.sub c b) (QuadExt.sub b a) :=
      QuadExt.ext (sub_add_sub_cancel c.re b.re a.re).symm
                  (sub_add_sub_cancel c.im b.im a.im).symm
    rw [heq]
    exact QuadExt.quadPos_add FactNonSq.proof.d_pos h2 h1
  lt_trichotomy := fun a b => by
    cases QuadExt.quadPos_trichotomy FactNonSq.proof (QuadExt.sub b a) with
    | inl hpos => exact Or.inl hpos
    | inr hor =>
      cases hor with
      | inl heq =>
        exact Or.inr (Or.inl (QuadExt.ext
          (sub_eq_zero_iff.mp (congrArg QuadExt.re heq)).symm
          (sub_eq_zero_iff.mp (congrArg QuadExt.im heq)).symm))
      | inr hneg =>
        refine Or.inr (Or.inr ?_)
        change QuadExt.QuadPos (QuadExt.sub a b)
        have heq : QuadExt.sub a b = QuadExt.neg (QuadExt.sub b a) :=
          QuadExt.ext (neg_sub b.re a.re).symm (neg_sub b.im a.im).symm
        rw [heq]
        exact hneg
  add_lt_add_left := fun {a b} h c => by
    change QuadExt.QuadPos (QuadExt.sub b a) at h
    change QuadExt.QuadPos (QuadExt.sub (QuadExt.add c b) (QuadExt.add c a))
    have heq : QuadExt.sub (QuadExt.add c b) (QuadExt.add c a) = QuadExt.sub b a :=
      QuadExt.ext
        (by change (c.re + b.re) - (c.re + a.re) = b.re - a.re
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add])
        (by change (c.im + b.im) - (c.im + a.im) = b.im - a.im
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add])
    rw [heq]
    exact h
  mul_pos := fun {a b} ha hb => by
    change QuadExt.QuadPos (QuadExt.sub a QuadExt.zero) at ha
    change QuadExt.QuadPos (QuadExt.sub b QuadExt.zero) at hb
    change QuadExt.QuadPos (QuadExt.sub (QuadExt.mul a b) QuadExt.zero)
    have h1 : QuadExt.sub a QuadExt.zero = a := QuadExt.ext (sub_zero a.re) (sub_zero a.im)
    have h2 : QuadExt.sub b QuadExt.zero = b := QuadExt.ext (sub_zero b.re) (sub_zero b.im)
    have h3 : QuadExt.sub (QuadExt.mul a b) QuadExt.zero = QuadExt.mul a b :=
      QuadExt.ext (sub_zero (QuadExt.mul a b).re) (sub_zero (QuadExt.mul a b).im)
    rw [h1] at ha
    rw [h2] at hb
    rw [h3]
    exact QuadExt.quadPos_mul FactNonSq.proof.d_pos ha hb

theorem QuadExt.rad_pos {F : Type u} [OrderedField F] {d : F}
    [FactNonSq : NonSquarePosClass F d] : (0 : QuadExt F d) < QuadExt.rad := by
  change QuadExt.QuadPos (QuadExt.sub QuadExt.rad QuadExt.zero)
  have h : QuadExt.sub (QuadExt.rad : QuadExt F d) QuadExt.zero = QuadExt.rad :=
    QuadExt.ext (sub_zero 0) (sub_zero 1)
  rw [h]
  refine Or.inr (Or.inr ⟨le_refl 0, OrderedField.zero_lt_one, ?_⟩)
  change (0 : F) * 0 < d * ((1 : F) * 1)
  rw [mul_zero, mul_one, mul_one]
  exact FactNonSq.proof.d_pos

theorem QuadExt.sq_rad {F : Type u} [OrderedField F] {d : F}
    [NonSquarePosClass F d] : sq (QuadExt.rad : QuadExt F d) = QuadExt.ofBase d :=
  QuadExt.rad_mul_rad

/-! ## Section 4: Bottom-Up Infinite-Descent Non-Squareness for `2`, `3`, `5` -/

section NatDescent

private theorem ar_nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

private theorem ar_nat_exists_add_of_lt {a b : Nat} (h : a < b) :
    ∃ k, b = a + (k + 1) := by
  induction b generalizing a with
  | zero => exact nomatch h
  | succ b ih =>
    cases a with
    | zero => exact ⟨b, by rw [Nat.zero_add]⟩
    | succ a =>
      let ⟨k, hk⟩ := ih (Nat.lt_of_succ_lt_succ h)
      exact ⟨k, by rw [hk, Nat.succ_add]⟩

private theorem ar_nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem ar_nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih => rw [Nat.succ_mul, ar_nat_add_mul, ih, Nat.succ_mul]

private theorem ar_nat_mul_left_cancel {m a b : Nat} (hm : 0 < m) (h : m * a = m * b) :
    a = b := by
  cases Nat.lt_trichotomy a b with
  | inl hlt =>
    have hmul : m * a < m * b := by
      have : ∃ k, b = a + (k + 1) := ar_nat_exists_add_of_lt hlt
      let ⟨k, hk⟩ := this
      rw [hk, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have hp : 0 < m * k + m := Nat.add_pos_right (m * k) hm
      exact Nat.lt_add_of_pos_right hp
    exact False.elim (Nat.lt_irrefl _ (h ▸ hmul))
  | inr hor =>
    cases hor with
    | inl heq => exact heq
    | inr hgt =>
      have hmul : m * b < m * a := by
        have : ∃ k, a = b + (k + 1) := ar_nat_exists_add_of_lt hgt
        let ⟨k, hk⟩ := this
        rw [hk, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have hp : 0 < m * k + m := Nat.add_pos_right (m * k) hm
        exact Nat.lt_add_of_pos_right hp
      exact False.elim (Nat.lt_irrefl _ (h ▸ hmul))

private theorem ar_nat_mod_eq_zero_or_false {m r : Nat} (hr : 0 < r) (hrm : r < m)
    {a b : Nat} (h : m * a + r = m * b) : False := by
  cases Nat.lt_trichotomy a b with
  | inl hlt =>
    have hd : ∃ k, b = a + (k + 1) := ar_nat_exists_add_of_lt hlt
    let ⟨k, hk⟩ := hd
    rw [hk, Nat.mul_add, Nat.mul_add, Nat.mul_one] at h
    have h1 : r = m * k + m := ar_nat_add_left_cancel h
    have h2 : m ≤ m * k + m := Nat.le_add_left m (m * k)
    exact Nat.lt_irrefl r (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hrm h2) (by rw [h1]; exact Nat.le_refl _))
  | inr hor =>
    cases hor with
    | inl heq =>
      rw [heq] at h
      have hr0 : r = 0 := ar_nat_add_left_cancel (h.trans (Nat.add_zero (m * b)).symm)
      rw [hr0] at hr
      exact nomatch hr
    | inr hgt =>
      have hd : ∃ k, a = b + (k + 1) := ar_nat_exists_add_of_lt hgt
      let ⟨k, hk⟩ := hd
      rw [hk, Nat.mul_add, Nat.mul_add, Nat.mul_one] at h
      rw [Nat.add_assoc (m * b) (m * k + m) r, Nat.add_assoc (m * k) m r] at h
      have h1 : m * k + (m + r) = 0 :=
        ar_nat_add_left_cancel (h.trans (Nat.add_zero (m * b)).symm)
      have hpos : 0 < m + r := Nat.add_pos_right m hr
      rw [← Nat.add_zero 0] at h1
      cases hmk : m * k + (m + r) with
      | zero =>
        rw [hmk] at h1
        have : m + r = 0 := Nat.eq_zero_of_add_eq_zero_left hmk
        rw [this] at hpos
        exact nomatch hpos
      | succ _ =>
        rw [hmk] at h1
        exact nomatch h1

private theorem ar_nat_lt_of_sq_eq_mul_sq {m p q : Nat} (hm : 1 < m) (hq : 0 < q)
    (h : p * p = m * (q * q)) : p < m * q := by
  -- Actually for descent we only need `p = m * k → k < q` when `0 < q` and `1 < m`.
  cases Nat.lt_trichotomy p (m * q) with
  | inl hlt => exact hlt
  | inr hor =>
    have hge : m * q ≤ p := by
      cases hor with
      | inl heq => exact heq ▸ Nat.le_refl _
      | inr hgt => exact Nat.le_of_lt hgt
    have hqq : 0 < q * q := Nat.mul_pos hq hq
    have hlt_m : m * (q * q) < (m * m) * (q * q) := by
      have hm_lt : m < m * m := by
        have h1 : m * 1 < m * m := by
          have : ∃ k, m = 1 + (k + 1) := ar_nat_exists_add_of_lt hm
          let ⟨k, hk⟩ := this
          rw [hk, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ (Nat.succ_pos _))
        rwa [Nat.mul_one] at h1
      have : ∃ k, m * m = m + (k + 1) := ar_nat_exists_add_of_lt hm_lt
      let ⟨k, hk⟩ := this
      rw [hk, ar_nat_add_mul]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos k) hqq)
    have hle_sq : (m * q) * (m * q) ≤ p * p := Nat.mul_le_mul hge hge
    have heq_sq : (m * q) * (m * q) = (m * m) * (q * q) := by
      rw [ar_nat_mul_assoc, Nat.mul_comm q (m * q), ar_nat_mul_assoc,
          Nat.mul_comm q q, ← ar_nat_mul_assoc m m (q * q)]
    rw [heq_sq, h] at hle_sq
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt_m hle_sq))

private theorem ar_nat_k_lt_q {m k q : Nat} (hm : 1 < m) (hq : 0 < q)
    (h : q * q = m * (k * k)) : k < q := by
  cases Nat.lt_trichotomy k q with
  | inl hlt => exact hlt
  | inr hor =>
    have hge : q ≤ k := by
      cases hor with
      | inl heq => exact heq ▸ Nat.le_refl _
      | inr hgt => exact Nat.le_of_lt hgt
    have hle_sq : q * q ≤ k * k := Nat.mul_le_mul hge hge
    rw [h] at hle_sq
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le hq hge
    have hkk_pos : 0 < k * k := Nat.mul_pos hk_pos hk_pos
    have hlt_sq : k * k < m * (k * k) := by
      have : ∃ r, m = 1 + (r + 1) := ar_nat_exists_add_of_lt hm
      let ⟨r, hr⟩ := this
      rw [hr, ar_nat_add_mul, Nat.one_mul]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos r) hkk_pos)
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt_sq hle_sq))

-- Mod-2 residue trichotomy
private theorem ar_nat_mod2 (n : Nat) :
    (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    cases ih with
    | inl h0 =>
      let ⟨k, hk⟩ := h0
      exact Or.inr ⟨k, congrArg Nat.succ hk⟩
    | inr h1 =>
      let ⟨k, hk⟩ := h1
      exact Or.inl ⟨k + 1, by rw [hk, Nat.mul_succ]⟩

-- Mod-3 residue cases
private theorem ar_nat_mod3 (n : Nat) :
    (∃ k, n = 3 * k) ∨ (∃ k, n = 3 * k + 1) ∨ (∃ k, n = 3 * k + 2) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    cases ih with
    | inl h0 =>
      let ⟨k, hk⟩ := h0
      exact Or.inr (Or.inl ⟨k, congrArg Nat.succ hk⟩)
    | inr hor =>
      cases hor with
      | inl h1 =>
        let ⟨k, hk⟩ := h1
        exact Or.inr (Or.inr ⟨k, congrArg Nat.succ hk⟩)
      | inr h2 =>
        let ⟨k, hk⟩ := h2
        exact Or.inl ⟨k + 1, by rw [hk, Nat.mul_succ]⟩

-- Mod-5 residue cases
private theorem ar_nat_mod5 (n : Nat) :
    (∃ k, n = 5 * k) ∨ (∃ k, n = 5 * k + 1) ∨ (∃ k, n = 5 * k + 2) ∨
    (∃ k, n = 5 * k + 3) ∨ (∃ k, n = 5 * k + 4) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    cases ih with
    | inl h0 =>
      let ⟨k, hk⟩ := h0
      exact Or.inr (Or.inl ⟨k, congrArg Nat.succ hk⟩)
    | inr hor1 =>
      cases hor1 with
      | inl h1 =>
        let ⟨k, hk⟩ := h1
        exact Or.inr (Or.inr (Or.inl ⟨k, congrArg Nat.succ hk⟩))
      | inr hor2 =>
        cases hor2 with
        | inl h2 =>
          let ⟨k, hk⟩ := h2
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, congrArg Nat.succ hk⟩)))
        | inr hor3 =>
          cases hor3 with
          | inl h3 =>
            let ⟨k, hk⟩ := h3
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, congrArg Nat.succ hk⟩)))
          | inr h4 =>
            let ⟨k, hk⟩ := h4
            exact Or.inl ⟨k + 1, by rw [hk, Nat.mul_succ]⟩

-- Generic descent engine: if `m * (q * q) = p * p` always implies `∃ k, p = m * k`,
-- then `p * p ≠ m * (q * q)` for all `p, q` with `0 < q`.
private theorem ar_nat_non_sq_descent {m : Nat} (hm : 1 < m)
    (hdvd : ∀ p q : Nat, p * p = m * (q * q) → ∃ k, p = m * k) :
    ∀ n : Nat, ∀ p q : Nat, q ≤ n → 0 < q → p * p ≠ m * (q * q) := by
  have hm_pos : 0 < m := Nat.lt_trans (Nat.succ_pos 0) hm
  intro n
  induction n with
  | zero =>
    intro _ q hq0 hqp _
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hqp hq0)
  | succ n ih =>
    intro p q hqle hqp heq
    let ⟨k, hk⟩ := hdvd p q heq
    have hqq_eq : q * q = m * (k * k) := by
      apply ar_nat_mul_left_cancel hm_pos
      rw [← heq, hk]
      calc (m * k) * (m * k)
        _ = m * (k * (m * k)) := ar_nat_mul_assoc m k (m * k)
        _ = m * ((k * m) * k) := by rw [← ar_nat_mul_assoc k m k]
        _ = m * ((m * k) * k) := by rw [Nat.mul_comm k m]
        _ = m * (m * (k * k)) := by rw [ar_nat_mul_assoc m k k]
    have hk_lt_q : k < q := ar_nat_k_lt_q hm hqp hqq_eq
    have hk_le_n : k ≤ n := Nat.le_of_succ_le_succ (Nat.lt_of_lt_of_le hk_lt_q hqle)
    have hk_pos : 0 < k := by
      cases k with
      | zero =>
        rw [Nat.zero_mul, Nat.mul_zero] at hqq_eq
        cases q with
        | zero => exact nomatch hqp
        | succ q' =>
          have : 0 < (q' + 1) * (q' + 1) := Nat.mul_pos (Nat.succ_pos q') (Nat.succ_pos q')
          rw [hqq_eq] at this
          exact nomatch this
      | succ k' => exact Nat.succ_pos k'
    exact ih q k hk_le_n hk_pos hqq_eq

/-- Zero-axiom 2-adic parity descent: `p^2 ≠ 2 * q^2` for all `p, q : Nat` with `0 < q`. -/
theorem nat_non_sq_two (p q : Nat) (hq : 0 < q) : p * p ≠ 2 * (q * q) :=
  ar_nat_non_sq_descent (m := 2) (Nat.succ_lt_succ (Nat.succ_pos 0)) (fun p q heq => by
    cases ar_nat_mod2 p with
    | inl h0 => exact h0
    | inr h1 =>
      let ⟨k, hk⟩ := h1
      rw [hk] at heq
      have hsq : (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 := by
        rw [ar_nat_add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
            Nat.add_assoc, ← Nat.add_assoc (2 * k) (2 * k) 1]
        have h_t1 : (2 * k) * (2 * k) = 2 * (2 * k * k) := by
          rw [ar_nat_mul_assoc, Nat.mul_comm k (2 * k), ← ar_nat_mul_assoc, ar_nat_mul_assoc]
        rw [h_t1, ← Nat.add_assoc (2 * (2 * k * k)) (2 * k + 2 * k) 1,
            ← Nat.two_mul (2 * k), Nat.mul_add 2 (2 * k * k) (2 * k)]
      rw [hsq] at heq
      exact False.elim (ar_nat_mod_eq_zero_or_false (m := 2) (r := 1)
        (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos 0)) heq)
  ) q p q (Nat.le_refl q) hq

/-- Zero-axiom mod-3 descent: `p^2 ≠ 3 * q^2` for all `p, q : Nat` with `0 < q`. -/
theorem nat_non_sq_three (p q : Nat) (hq : 0 < q) : p * p ≠ 3 * (q * q) :=
  ar_nat_non_sq_descent (m := 3) (Nat.succ_lt_succ (Nat.succ_pos 1)) (fun p q heq => by
    cases ar_nat_mod3 p with
    | inl h0 => exact h0
    | inr hor =>
      cases hor with
      | inl h1 =>
        let ⟨k, hk⟩ := h1
        rw [hk] at heq
        have hsq : (3 * k + 1) * (3 * k + 1) = 3 * (3 * k * k + 2 * k) + 1 := by
          rw [ar_nat_add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have ht : (3 * k) * (3 * k) = 3 * (3 * k * k) := by
            rw [ar_nat_mul_assoc, Nat.mul_comm k (3 * k), ← ar_nat_mul_assoc, ar_nat_mul_assoc]
          have h2 : 3 * k + 3 * k = 3 * (2 * k) := by
            rw [← Nat.mul_add, ← Nat.two_mul k]
          rw [ht, Nat.add_assoc (3 * (3 * k * k)) (3 * k) (3 * k + 1),
              ← Nat.add_assoc (3 * k) (3 * k) 1, h2,
              ← Nat.add_assoc (3 * (3 * k * k)) (3 * (2 * k)) 1,
              ← Nat.mul_add]
        rw [hsq] at heq
        exact False.elim (ar_nat_mod_eq_zero_or_false (m := 3) (r := 1)
          (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos 1)) heq)
      | inr h2 =>
        let ⟨k, hk⟩ := h2
        rw [hk] at heq
        have hsq : (3 * k + 2) * (3 * k + 2) = 3 * (3 * k * k + 4 * k + 1) + 1 := by
          rw [ar_nat_add_mul, Nat.mul_add, Nat.mul_add]
          have ht : (3 * k) * (3 * k) = 3 * (3 * k * k) := by
            rw [ar_nat_mul_assoc, Nat.mul_comm k (3 * k), ← ar_nat_mul_assoc, ar_nat_mul_assoc]
          have hm1 : (3 * k) * 2 = 3 * (2 * k) := by
            rw [ar_nat_mul_assoc, Nat.mul_comm k 2]
          have hm2 : 2 * (3 * k) = 3 * (2 * k) := by
            rw [Nat.mul_comm 2 (3 * k), hm1]
          have hsum : 3 * (2 * k) + 3 * (2 * k) = 3 * (4 * k) := by
            rw [← Nat.mul_add, ← ar_nat_add_mul]
          rw [ht, hm1, hm2]
          change 3 * (3 * k * k) + 3 * (2 * k) + (3 * (2 * k) + 4) =
            3 * (3 * k * k + 4 * k + 1) + 1
          rw [Nat.add_assoc (3 * (3 * k * k)) (3 * (2 * k)) (3 * (2 * k) + 4),
              ← Nat.add_assoc (3 * (2 * k)) (3 * (2 * k)) 4, hsum]
          change 3 * (3 * k * k) + (3 * (4 * k) + (3 * 1 + 1)) =
            3 * (3 * k * k + 4 * k + 1) + 1
          rw [← Nat.add_assoc (3 * (4 * k)) (3 * 1) 1,
              ← Nat.add_assoc (3 * (3 * k * k)) (3 * (4 * k) + 3 * 1) 1,
              ← Nat.mul_add, ← Nat.mul_add, Nat.add_assoc]
        rw [hsq] at heq
        exact False.elim (ar_nat_mod_eq_zero_or_false (m := 3) (r := 1)
          (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos 1)) heq)
  ) q p q (Nat.le_refl q) hq

/-- Zero-axiom mod-5 descent: `p^2 ≠ 5 * q^2` for all `p, q : Nat` with `0 < q`. -/
theorem nat_non_sq_five (p q : Nat) (hq : 0 < q) : p * p ≠ 5 * (q * q) :=
  ar_nat_non_sq_descent (m := 5) (Nat.succ_lt_succ (Nat.succ_pos 3)) (fun p q heq => by
    have hsq_mod : ∀ (k r : Nat),
        (5 * k + r) * (5 * k + r) = 5 * (5 * k * k + 2 * r * k) + r * r := by
      intro k r
      rw [ar_nat_add_mul, Nat.mul_add, Nat.mul_add]
      have ht : (5 * k) * (5 * k) = 5 * (5 * k * k) := by
        rw [ar_nat_mul_assoc, Nat.mul_comm k (5 * k), ← ar_nat_mul_assoc, ar_nat_mul_assoc]
      have hm1 : (5 * k) * r = 5 * (r * k) := by
        rw [ar_nat_mul_assoc, Nat.mul_comm k r]
      have hm2 : r * (5 * k) = 5 * (r * k) := by
        rw [Nat.mul_comm r (5 * k), hm1]
      rw [ht, hm1, hm2,
          Nat.add_assoc (5 * (5 * k * k)) (5 * (r * k)) (5 * (r * k) + r * r),
          ← Nat.add_assoc (5 * (r * k)) (5 * (r * k)) (r * r),
          ← Nat.mul_add 5 (r * k) (r * k),
          ← ar_nat_add_mul r r k,
          ← Nat.two_mul r,
          ← Nat.add_assoc (5 * (5 * k * k)) (5 * (2 * r * k)) (r * r),
          ← Nat.mul_add 5 (5 * k * k) (2 * r * k)]
    cases ar_nat_mod5 p with
    | inl h0 => exact h0
    | inr hor1 =>
      cases hor1 with
      | inl h1 =>
        let ⟨k, hk⟩ := h1
        rw [hk, hsq_mod k 1] at heq
        exact False.elim (ar_nat_mod_eq_zero_or_false (m := 5) (r := 1)
          (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos 3)) heq)
      | inr hor2 =>
        cases hor2 with
        | inl h2 =>
          let ⟨k, hk⟩ := h2
          rw [hk, hsq_mod k 2] at heq
          exact False.elim (ar_nat_mod_eq_zero_or_false (m := 5) (r := 4)
            (Nat.succ_pos 3) (Nat.succ_lt_succ (Nat.le_refl 4)) heq)
        | inr hor3 =>
          cases hor3 with
          | inl h3 =>
            let ⟨k, hk⟩ := h3
            rw [hk, hsq_mod k 3] at heq
            have h9 : 5 * (5 * k * k + 2 * 3 * k) + 3 * 3 =
                5 * (5 * k * k + 2 * 3 * k + 1) + 4 := by
              rw [Nat.mul_add 5 (5 * k * k + 2 * 3 * k) 1, Nat.mul_one, Nat.add_assoc]
            rw [h9] at heq
            exact False.elim (ar_nat_mod_eq_zero_or_false (m := 5) (r := 4)
              (Nat.succ_pos 3) (Nat.succ_lt_succ (Nat.le_refl 4)) heq)
          | inr h4 =>
            let ⟨k, hk⟩ := h4
            rw [hk, hsq_mod k 4] at heq
            have h16 : 5 * (5 * k * k + 2 * 4 * k) + 4 * 4 =
                5 * (5 * k * k + 2 * 4 * k + 3) + 1 := by
              rw [Nat.mul_add 5 (5 * k * k + 2 * 4 * k) 3, Nat.add_assoc]
            rw [h16] at heq
            exact False.elim (ar_nat_mod_eq_zero_or_false (m := 5) (r := 1)
              (Nat.succ_pos 0) (Nat.succ_lt_succ (Nat.succ_pos 3)) heq)
  ) q p q (Nat.le_refl q) hq

end NatDescent

/-! ### Lifting Non-Squareness to `FieldLeanRat` -/

private theorem ar_int_natAbs_mul (a b : Int) : (a * b).natAbs = a.natAbs * b.natAbs := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      change (Int.negOfNat (m * (n + 1))).natAbs = m * (n + 1)
      cases m * (n + 1) with
      | zero => rfl
      | succ k => rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      change (Int.negOfNat ((m + 1) * n)).natAbs = (m + 1) * n
      cases (m + 1) * n with
      | zero => rfl
      | succ k => rfl
    | negSucc n => rfl

private theorem ar_rat_sq_ne_int_of_nat_non_sq {m : Nat} {c : FieldLeanRat}
    (hc_num : c.num = Int.ofNat m) (hc_den : c.den = 1)
    (hnon_sq : ∀ p q : Nat, 0 < q → p * p ≠ m * (q * q)) :
    ∀ x : FieldLeanRat, sq x ≠ c := by
  intro x hx
  unfold sq at hx
  have hcm := FieldLeanRat.mkRat_cross_mul (x.num * x.num) (x.den * x.den)
    (Nat.mul_pos x.den_pos x.den_pos)
  change (x * x).num * Int.ofNat (x.den * x.den) = (x.num * x.num) * Int.ofNat (x * x).den at hcm
  rw [hx, hc_num, hc_den] at hcm
  have habs := congrArg Int.natAbs hcm
  rw [ar_int_natAbs_mul, ar_int_natAbs_mul] at habs
  change m * (x.den * x.den) = (x.num * x.num).natAbs * 1 at habs
  rw [Nat.mul_one, ar_int_natAbs_mul] at habs
  exact hnon_sq x.num.natAbs x.den x.den_pos habs.symm

instance instNonSquarePosRat2 : NonSquarePosClass FieldLeanRat 2 where
  proof :=
    { d_pos := two_pos
      non_sq := ar_rat_sq_ne_int_of_nat_non_sq (m := 2) rfl rfl nat_non_sq_two }

instance instNonSquarePosRat3 : NonSquarePosClass FieldLeanRat 3 where
  proof :=
    { d_pos := orderedField_three_pos
      non_sq := ar_rat_sq_ne_int_of_nat_non_sq (m := 3) rfl rfl nat_non_sq_three }

instance instNonSquarePosRat5 : NonSquarePosClass FieldLeanRat 5 where
  proof :=
    { d_pos := ar_five_pos
      non_sq := ar_rat_sq_ne_int_of_nat_non_sq (m := 5) rfl rfl nat_non_sq_five }

/-! ## Section 5: Concrete Real Algebraic Carriers & Trigonometric / Circuit Witnesses -/

abbrev RatSqrt2 := QuadExt FieldLeanRat 2
abbrev RatSqrt3 := QuadExt FieldLeanRat 3
abbrev RatSqrt5 := QuadExt FieldLeanRat 5

def sqrt2 : RatSqrt2 := QuadExt.rad
def sqrt3 : RatSqrt3 := QuadExt.rad
def sqrt5 : RatSqrt5 := QuadExt.rad

theorem sqrt2_pos : (0 : RatSqrt2) < sqrt2 := QuadExt.rad_pos
theorem sqrt3_pos : (0 : RatSqrt3) < sqrt3 := QuadExt.rad_pos
theorem sqrt5_pos : (0 : RatSqrt5) < sqrt5 := QuadExt.rad_pos

theorem sqrt2_sq : sq sqrt2 = 2 := by
  have h := QuadExt.sq_rad (F := FieldLeanRat) (d := 2)
  exact h.trans (QuadExt.ext rfl (add_zero 0).symm)

theorem sqrt3_sq : sq sqrt3 = 3 := by
  have h := QuadExt.sq_rad (F := FieldLeanRat) (d := 3)
  exact h.trans (QuadExt.ext rfl (add_zero 0).symm)

theorem sqrt5_sq : sq sqrt5 = 5 := by
  have h := QuadExt.sq_rad (F := FieldLeanRat) (d := 5)
  exact h.trans (QuadExt.ext rfl (add_zero 0).symm)

/-- Golden ratio `φ = (1 + √5) / 2` in `ℚ(√5)`. -/
def goldenPhi : RatSqrt5 := ((1 : RatSqrt5) + sqrt5) / 2

theorem goldenPhi_sq : sq goldenPhi = goldenPhi + 1 := by
  unfold goldenPhi
  rw [ar_div_sq ((1 : RatSqrt5) + sqrt5) 2 two_ne_zero]
  rw [show sq ((1 : RatSqrt5) + sqrt5) = ((1 : RatSqrt5) + 5) + 2 * sqrt5 by
    rw [ar_sq_add, sqrt5_sq]; unfold sq; rw [one_mul, one_mul, add_assoc, add_comm (2 * sqrt5) 5, ← add_assoc]]
  have hden : sq (2 : RatSqrt5) = (4 : RatSqrt5) := by
    have hgen : ∀ {K : Type} [OrderedField K], sq (2 : K) = (4 : K) := by
      intro K _
      unfold sq; rw [ar_two_eq, add_mul, one_mul]; rfl
    exact hgen
  rw [hden]
  apply eq_of_mul_right_cancel (ar_four_ne_zero (F := RatSqrt5))
  rw [div_mul_cancel _ (ar_four_ne_zero (F := RatSqrt5)), add_mul, one_mul]
  have hphi4 : ((1 : RatSqrt5) + sqrt5) / 2 * 4 = 2 * ((1 : RatSqrt5) + sqrt5) := by
    rw [show (4 : RatSqrt5) = 2 * 2 by rw [ar_four_eq, ar_two_eq, mul_add, mul_one]]
    rw [← mul_assoc, div_mul_cancel _ two_ne_zero, mul_comm]
  rw [hphi4, mul_add, mul_one,
      show (2 : RatSqrt5) + 2 * sqrt5 + 4 = (2 + 4) + 2 * sqrt5 by
        rw [add_assoc, add_comm (2 * sqrt5) 4, ← add_assoc]]
  exact congrArg (fun x => x + 2 * sqrt5) (by
    have hgen : ∀ {K : Type} [OrderedField K], (1 : K) + 5 = 2 + 4 := by
      intro K _
      rw [ar_five_eq, ar_four_eq, ar_two_eq]
      calc (1 : K) + ((1 + 1) + ((1 + 1) + 1))
        _ = ((1 + 1) + ((1 + 1) + 1)) + 1 := add_comm _ _
        _ = (1 + 1) + (((1 + 1) + 1) + 1) := add_assoc _ _ _
        _ = (1 + 1) + ((1 + 1) + (1 + 1)) := by rw [add_assoc (1 + 1 : K) 1 1]
    exact hgen)

theorem one_lt_goldenPhi : (1 : RatSqrt5) < goldenPhi := by
  unfold goldenPhi
  apply ar_lt_of_sub_pos
  have heq : ((1 : RatSqrt5) + sqrt5) / 2 - 1 = (sqrt5 - 1) / 2 := by
    apply eq_of_mul_right_cancel (two_ne_zero (F := RatSqrt5))
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, one_mul,
        ar_two_eq, sub_eq_add_neg, neg_add, add_comm (1 : RatSqrt5) sqrt5,
        add_assoc sqrt5 1 (-1 + -1), ← add_assoc 1 (-1) (-1),
        add_neg_cancel, zero_add, ← sub_eq_add_neg]
  rw [heq]
  apply div_pos _ two_pos
  apply ar_sub_pos_of_lt
  apply ar_lt_of_sq_lt_sq_of_nonneg (le_of_lt sqrt5_pos)
  rw [sqrt5_sq]
  unfold sq
  rw [one_mul]
  have hgen : ∀ {K : Type} [OrderedField K], (1 : K) < (5 : K) := by
    intro K _
    have h12 : (1 : K) < 2 := by
      have h := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := K)) (1 : K)
      change (1 : K) + 0 < 1 + 1 at h
      rwa [add_zero] at h
    have h25 : (2 : K) < 5 := by
      have h := OrderedField.add_lt_add_left (orderedField_three_pos (F := K)) (2 : K)
      change (2 : K) + 0 < 2 + 3 at h
      rw [add_zero] at h
      exact h
    exact OrderedField.lt_trans h12 h25
  exact hgen

/-! ### Exact Special-Angle `(cos, sin)` Pairs on the Unit Circle -/

def cos45 : RatSqrt2 := sqrt2 / 2
def sin45 : RatSqrt2 := sqrt2 / 2

theorem unit_circle_45 : sq cos45 + sq sin45 = 1 := by
  unfold cos45 sin45
  rw [ar_div_sq sqrt2 2 two_ne_zero, sqrt2_sq, ← ar_add_div]
  have h24 : (2 : RatSqrt2) + 2 = sq 2 := by
    have hgen : ∀ {K : Type} [OrderedField K], (2 : K) + 2 = sq 2 := by
      intro K _
      unfold sq; rw [ar_two_eq, mul_add, mul_one]
    exact hgen
  rw [h24]
  exact ar_div_self (ne_of_gt (sq_pos_of_ne_zero two_ne_zero))

def cos30 : RatSqrt3 := sqrt3 / 2
def sin30 : RatSqrt3 := 1 / 2

theorem unit_circle_30 : sq cos30 + sq sin30 = 1 := by
  unfold cos30 sin30
  rw [ar_div_sq sqrt3 2 two_ne_zero, ar_div_sq (1 : RatSqrt3) 2 two_ne_zero,
      sqrt3_sq, ← ar_add_div]
  have hnum : (3 : RatSqrt3) + sq (1 : RatSqrt3) = sq 2 := by
    have hgen : ∀ {K : Type} [OrderedField K], (3 : K) + sq (1 : K) = sq 2 := by
      intro K _
      unfold sq
      rw [one_mul, ar_three_eq, ar_two_eq, add_mul, one_mul, add_assoc]
    exact hgen
  rw [hnum]
  exact ar_div_self (ne_of_gt (sq_pos_of_ne_zero two_ne_zero))

def cos72 : RatSqrt5 := (sqrt5 - 1) / 4

theorem cos72_minimal_poly :
    (4 : RatSqrt5) * sq cos72 + (2 : RatSqrt5) * cos72 - 1 = 0 := by
  unfold cos72
  rw [ar_div_sq (sqrt5 - 1) 4 ar_four_ne_zero]
  apply eq_of_mul_right_cancel (ar_four_ne_zero (F := RatSqrt5))
  rw [zero_mul, sub_mul, add_mul]
  have hden : sq (4 : RatSqrt5) = 4 * 4 := rfl
  have hterm1 : (4 : RatSqrt5) * (sq (sqrt5 - 1) / sq 4) * 4 = sq (sqrt5 - 1) := by
    rw [mul_assoc, mul_comm (sq (sqrt5 - 1) / sq 4) 4, ← mul_assoc,
        ← hden, mul_div_cancel_left _ (ne_of_gt (sq_pos_of_ne_zero ar_four_ne_zero))]
  have hterm2 : (2 : RatSqrt5) * ((sqrt5 - 1) / 4) * 4 = 2 * (sqrt5 - 1) := by
    rw [mul_assoc, div_mul_cancel _ ar_four_ne_zero]
  rw [hterm1, hterm2, one_mul, ar_sq_sub, sqrt5_sq, mul_sub, mul_one,
      show sq (1 : RatSqrt5) = 1 from one_mul 1,
      mul_one]
  -- (5 - 2√5 + 1) + (2√5 - 2) - 4 = 0
  rw [sub_eq_add_neg (5 : RatSqrt5) (2 * sqrt5),
      sub_eq_add_neg (2 * sqrt5) (2 : RatSqrt5)]
  have h1 : (5 : RatSqrt5) + -(2 * sqrt5) + 1 + (2 * sqrt5 + -2) - 4 = (5 + -2) + (1 + -4) := by
    have hgen : ∀ {K : Type} [OrderedField K] (x : K),
        (5 : K) + -x + 1 + (x + -2) - 4 = (5 + -2) + (1 + -4) := by
      intro K _ x
      have hmid : ((5 : K) + -x) + (x + -2) = (5 : K) + -2 := by
        rw [add_assoc (5 : K) (-x) (x + -2), ← add_assoc (-x) x (-2),
            neg_add_cancel, zero_add]
      calc ((5 : K) + -x + 1) + (x + -2) - 4
        _ = ((5 : K) + -x) + (1 + (x + -2)) - 4 := by rw [add_assoc]
        _ = ((5 : K) + -x) + ((x + -2) + 1) - 4 := by rw [add_comm (1 : K) (x + -2)]
        _ = (((5 : K) + -x) + (x + -2)) + 1 - 4 := by rw [← add_assoc]
        _ = ((5 : K) + -2) + 1 - 4 := by rw [hmid]
        _ = ((5 : K) + -2) + (1 + -4) := by rw [sub_eq_add_neg, add_assoc]
    exact hgen (2 * sqrt5)
  exact h1.trans (by
    have hgen : ∀ {K : Type} [OrderedField K], ((5 : K) + -2) + (1 + -4) = 0 := by
      intro K _
      rw [add_add_add_comm (5 : K) (-2) 1 (-4), ← neg_add (2 : K) 4]
      have hl : (5 : K) + 1 = 2 + 4 := by
        rw [ar_five_eq, ar_four_eq, ar_two_eq, add_assoc ((1 : K) + 1) ((1 + 1) + 1) 1,
            add_assoc ((1 : K) + 1) 1 1]
      rw [hl, add_neg_cancel]
    exact hgen)

/-! ### Circuit & PT-Dimer Witnesses -/

/-- Wilkinson 3-port power divider arm impedance `Z_arm = √2 · R₀` in `ℚ(√2)`. -/
def wilkinsonZArm (R0 : RatSqrt2) : RatSqrt2 := sqrt2 * R0

/-- Exact quarter-wave impedance match identity: `Z_arm^2 = 2 * R₀^2`. -/
theorem wilkinson_exact_match (R0 : RatSqrt2) :
    sq (wilkinsonZArm R0) = 2 * sq R0 := by
  unfold wilkinsonZArm
  rw [ar_sq_mul, sqrt2_sq]

/-- Exact Wilkinson ratio identity for nonzero port impedance `R₀`: `Z_arm^2 / R₀ = 2 * R₀`. -/
theorem wilkinson_exact_ratio {R0 : RatSqrt2} (hR0 : R0 ≠ 0) :
    sq (wilkinsonZArm R0) / R0 = 2 * R0 := by
  rw [wilkinson_exact_match]
  unfold sq
  rw [← mul_assoc, mul_div_cancel_right _ hR0]

/-- Pythagorean PT-dimer coupling relation `κ^2 = G^2 + Ω^2`. -/
def ptDimerCoupling {F : Type u} [OrderedField F] (kappa G Omega : F) : Prop :=
  sq kappa = sq G + sq Omega

theorem pt_dimer_345_witness :
    ptDimerCoupling (5 : FieldLeanRat) 3 4 := by
  unfold ptDimerCoupling sq
  apply FieldLeanRat.eq_of_cross_mul
  rfl

theorem pt_dimer_sqrt2_witness :
    ptDimerCoupling (sqrt2 : RatSqrt2) 1 1 := by
  unfold ptDimerCoupling
  rw [sqrt2_sq]
  have hgen : ∀ {K : Type} [OrderedField K], (2 : K) = sq 1 + sq 1 := by
    intro K _; unfold sq; rw [one_mul, ar_two_eq]
  exact hgen

theorem pt_dimer_sqrt5_witness :
    ptDimerCoupling (sqrt5 : RatSqrt5) 2 1 := by
  unfold ptDimerCoupling
  rw [sqrt5_sq]
  have hgen : ∀ {K : Type} [OrderedField K], (5 : K) = sq 2 + sq 1 := by
    intro K _; unfold sq; rw [one_mul, ar_two_eq, add_mul, one_mul, ar_five_eq, ← add_assoc ((1 : K) + 1) (1 + 1) 1]
  exact hgen

theorem pt_dimer_strict_dominance {F : Type u} [OrderedField F]
    {kappa G Omega : F} (h : ptDimerCoupling kappa G Omega) (hG : (0 : F) < G) :
    sq Omega < sq kappa := by
  rw [h, add_comm]
  have hp := OrderedField.add_lt_add_left (sq_pos_of_ne_zero (ne_of_gt hG)) (sq Omega)
  rwa [add_zero] at hp

end AxiomaticCircuits
