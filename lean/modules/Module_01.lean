/-! ## Module 1: Self-Contained Ordered Field Foundation (`Init`-Only, Zero Global `axiom`) -/

class OrderedField (F : Type u) extends
    Add F, Sub F, Neg F, Mul F, Div F, LT F, LE F where
  zero : F
  one  : F
  inv  : F → F
  sub_def : ∀ a b : F, a - b = a + (-b)
  div_def : ∀ a b : F, a / b = a * inv b
  le_def  : ∀ a b : F, (a ≤ b) ↔ (a < b ∨ a = b)
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm  : ∀ a b : F, a + b = b + a
  zero_add  : ∀ a : F, zero + a = a
  add_zero  : ∀ a : F, a + zero = a
  neg_add_cancel : ∀ a : F, (-a) + a = zero
  add_neg_cancel : ∀ a : F, a + (-a) = zero
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm  : ∀ a b : F, a * b = b * a
  one_mul   : ∀ a : F, one * a = a
  mul_one   : ∀ a : F, a * one = a
  mul_inv_cancel : ∀ {a : F}, a ≠ zero → a * inv a = one
  inv_mul_cancel : ∀ {a : F}, a ≠ zero → inv a * a = one
  left_distrib  : ∀ a b c : F, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : F, (a + b) * c = a * c + b * c
  zero_lt_one : zero < one
  lt_irrefl   : ∀ a : F, ¬ (a < a)
  lt_trans    : ∀ {a b c : F}, a < b → b < c → a < c
  lt_trichotomy : ∀ a b : F, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ {a b : F}, a < b → ∀ c : F, c + a < c + b
  mul_pos     : ∀ {a b : F}, zero < a → zero < b → zero < a * b

instance {F : Type u} [OrderedField F] : OfNat F (nat_lit 0) where
  ofNat := OrderedField.zero

instance {F : Type u} [OrderedField F] : OfNat F (nat_lit 1) where
  ofNat := OrderedField.one

instance {F : Type u} [OrderedField F] : OfNat F (nat_lit 2) where
  ofNat := OrderedField.one + OrderedField.one

instance {F : Type u} [OrderedField F] : OfNat F (nat_lit 3) where
  ofNat := (OrderedField.one + OrderedField.one) + OrderedField.one

instance {F : Type u} [OrderedField F] : OfNat F (nat_lit 4) where
  ofNat := (OrderedField.one + OrderedField.one) + (OrderedField.one + OrderedField.one)

def sq {F : Type u} [OrderedField F] (x : F) : F := x * x
def inv {F : Type u} [OrderedField F] (x : F) : F := OrderedField.inv x

section FieldAlgebra

variable {F : Type u} [OrderedField F]

theorem sub_eq_add_neg (a b : F) : a - b = a + (-b) := OrderedField.sub_def a b
theorem div_eq_mul_inv (a b : F) : a / b = a * inv b := OrderedField.div_def a b
theorem le_iff_lt_or_eq (a b : F) : (a ≤ b) ↔ (a < b ∨ a = b) := OrderedField.le_def a b
theorem add_assoc (a b c : F) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm (a b : F) : a + b = b + a := OrderedField.add_comm a b
theorem zero_add (a : F) : 0 + a = a := OrderedField.zero_add a
theorem add_zero (a : F) : a + 0 = a := OrderedField.add_zero a
theorem neg_add_cancel (a : F) : (-a) + a = 0 := OrderedField.neg_add_cancel a
theorem add_neg_cancel (a : F) : a + (-a) = 0 := OrderedField.add_neg_cancel a
theorem mul_assoc (a b c : F) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm (a b : F) : a * b = b * a := OrderedField.mul_comm a b
theorem one_mul (a : F) : 1 * a = a := OrderedField.one_mul a
theorem mul_one (a : F) : a * 1 = a := OrderedField.mul_one a
theorem mul_inv_cancel {a : F} (h : a ≠ 0) : a * inv a = 1 := OrderedField.mul_inv_cancel h
theorem inv_mul_cancel {a : F} (h : a ≠ 0) : inv a * a = 1 := OrderedField.inv_mul_cancel h
theorem mul_add (a b c : F) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem add_mul (a b c : F) : (a + b) * c = a * c + b * c := OrderedField.right_distrib a b c

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c :=
  calc b
    _ = 0 + b := (zero_add b).symm
    _ = ((-a) + a) + b := by rw [neg_add_cancel a]
    _ = (-a) + (a + b) := add_assoc (-a) a b
    _ = (-a) + (a + c) := by rw [h]
    _ = ((-a) + a) + c := (add_assoc (-a) a c).symm
    _ = 0 + c := by rw [neg_add_cancel a]
    _ = c := zero_add c

theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (a := c)
  rw [add_comm c a, h, add_comm b c]

theorem eq_neg_of_add_eq_zero {a b : F} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg_cancel a]

theorem neg_zero : -(0 : F) = 0 :=
  (eq_neg_of_add_eq_zero (zero_add 0)).symm

theorem neg_neg (a : F) : -(-a) = a :=
  (eq_neg_of_add_eq_zero (neg_add_cancel a)).symm

theorem eq_zero_of_neg_eq_zero {a : F} (h : -a = 0) : a = 0 := by
  calc a
    _ = -(-a) := (neg_neg a).symm
    _ = -(0 : F) := by rw [h]
    _ = 0 := neg_zero

theorem sub_zero (a : F) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem sub_self (a : F) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_eq_zero_iff {a b : F} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    apply add_right_cancel (c := -b)
    rw [← sub_eq_add_neg, h, add_neg_cancel]
  · intro h
    rw [h, sub_self]

theorem add_add_add_comm (a b c d : F) : (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d)
    _ = a + (b + (c + d)) := add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [add_comm b c]
    _ = a + (c + (b + d)) := by rw [add_assoc c b d]
    _ = (a + c) + (b + d) := (add_assoc a c (b + d)).symm

theorem neg_add (a b : F) : -(a + b) = (-a) + (-b) := by
  apply Eq.symm
  apply eq_neg_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
    _ = (a + (-a)) + (b + (-b)) := add_add_add_comm a b (-a) (-b)
    _ = 0 + 0 := by rw [add_neg_cancel a, add_neg_cancel b]
    _ = 0 := add_zero 0

theorem neg_sub (a b : F) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem sub_add_sub_comm (a b c d : F) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [sub_eq_add_neg a b, sub_eq_add_neg c d, add_add_add_comm, ← neg_add, ← sub_eq_add_neg]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (a b : F) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_sub_cancel (a b c : F) : (a - b) + (b - c) = a - c := by
  calc (a - b) + (b - c)
    _ = ((a + (-b)) + b) + (-c) := by
        rw [sub_eq_add_neg a b, sub_eq_add_neg b c, ← add_assoc (a + (-b)) b (-c)]
    _ = a + (-c) := by rw [add_assoc a (-b) b, neg_add_cancel b, add_zero]
    _ = a - c := (sub_eq_add_neg a c).symm

theorem mul_zero (a : F) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  calc a * 0 + a * 0
    _ = a * (0 + 0) := (mul_add a 0 0).symm
    _ = a * 0 := by rw [zero_add]
    _ = a * 0 + 0 := (add_zero (a * 0)).symm

theorem zero_mul (a : F) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  apply eq_neg_of_add_eq_zero
  rw [← mul_add, add_neg_cancel, mul_zero]

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_comm (-a) b, mul_neg, mul_comm b a]

theorem neg_mul_neg (a b : F) : (-a) * (-b) = a * b := by
  rw [mul_neg, neg_mul, neg_neg]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem mul_mul_mul_comm (a b c d : F) : (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d)
    _ = a * (b * (c * d)) := mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [← mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [mul_comm b c]
    _ = a * (c * (b * d)) := by rw [mul_assoc c b d]
    _ = (a * c) * (b * d) := (mul_assoc a c (b * d)).symm

theorem mul_ite_zero (p : Prop) [inst : Decidable p] (c x : F) :
    c * (if p then x else 0) = if p then c * x else 0 := by
  cases inst with
  | isFalse _ => exact mul_zero c
  | isTrue _  => rfl

theorem ne_of_gt {a b : F} (h : b < a) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact OrderedField.lt_irrefl b h

theorem le_refl (a : F) : a ≤ a := (le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt {a b : F} (h : a < b) : a ≤ b := (le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem add_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a + b := by
  have h1 : a + 0 < a + b := OrderedField.add_lt_add_left hb a
  rw [add_zero] at h1
  exact OrderedField.lt_trans ha h1

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : (0 : F) < a) (hb : (0 : F) ≤ b) :
    (0 : F) < a + b := by
  cases (le_iff_lt_or_eq 0 b).mp hb with
  | inl hlt => exact add_pos ha hlt
  | inr heq =>
    rw [← heq, add_zero]
    exact ha

theorem add_pos_of_nonneg_of_pos {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) < a + b := by
  rw [add_comm]
  exact add_pos_of_pos_of_nonneg hb ha

theorem add_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a + b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hal => exact le_of_lt (add_pos_of_pos_of_nonneg hal hb)
  | inr ha0 =>
    rw [← ha0, zero_add]
    exact hb

theorem mul_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hal =>
    cases (le_iff_lt_or_eq 0 b).mp hb with
    | inl hbl => exact le_of_lt (OrderedField.mul_pos hal hbl)
    | inr hb0 =>
      rw [← hb0, mul_zero]
      exact le_refl 0
  | inr ha0 =>
    rw [← ha0, zero_mul]
    exact le_refl 0

theorem neg_pos_of_neg {x : F} (hx : x < 0) : (0 : F) < -x := by
  have h := OrderedField.add_lt_add_left hx (-x)
  rw [neg_add_cancel, add_zero] at h
  exact h

theorem sq_pos_of_ne_zero {x : F} (hx : x ≠ 0) : (0 : F) < sq x := by
  unfold sq
  cases OrderedField.lt_trichotomy 0 x with
  | inl hpos => exact OrderedField.mul_pos hpos hpos
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hx heq.symm)
    | inr hneg =>
      have hn : (0 : F) < -x := neg_pos_of_neg hneg
      have hm : (0 : F) < (-x) * (-x) := OrderedField.mul_pos hn hn
      rw [neg_mul_neg] at hm
      exact hm

theorem sq_nonneg (x : F) : (0 : F) ≤ sq x := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hlt =>
    have hne : x ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
    exact le_of_lt (sq_pos_of_ne_zero hne)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      unfold sq
      rw [heq, mul_zero]
      exact le_refl 0
    | inr hgt =>
      exact le_of_lt (sq_pos_of_ne_zero (ne_of_gt hgt))

theorem nonpos_of_neg_nonneg {x : F} (h : (0 : F) ≤ -x) : x ≤ 0 := by
  cases (le_iff_lt_or_eq 0 (-x)).mp h with
  | inl hlt =>
    have h1 := OrderedField.add_lt_add_left hlt x
    rw [add_zero, add_neg_cancel] at h1
    exact le_of_lt h1
  | inr heq =>
    have hx0 : x = 0 := eq_zero_of_neg_eq_zero heq.symm
    rw [hx0]
    exact le_refl 0

theorem two_pos : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

theorem four_pos : (0 : F) < 4 :=
  add_pos two_pos two_pos

theorem two_ne_zero : (2 : F) ≠ 0 := ne_of_gt two_pos

theorem inv_pos {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := by
  have hne : a ≠ 0 := ne_of_gt ha
  cases OrderedField.lt_trichotomy 0 (inv a) with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl heq =>
      have h1 : (1 : F) = 0 := by
        rw [← mul_inv_cancel hne, ← heq, mul_zero]
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h1)
    | inr hneg =>
      have hn : (0 : F) < -(inv a) := neg_pos_of_neg hneg
      have hm : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha hn
      rw [mul_neg, mul_inv_cancel hne] at hm
      have h10 := OrderedField.add_lt_add_left hm 1
      rw [add_zero, add_neg_cancel] at h10
      exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans OrderedField.zero_lt_one h10))

theorem div_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (inv_pos hb)

theorem mul_div_cancel_left {a : F} (b : F) (ha : a ≠ 0) : a * (b / a) = b := by
  rw [div_eq_mul_inv, mul_comm b (inv a), ← mul_assoc, mul_inv_cancel ha, one_mul]

theorem div_mul_cancel (a : F) {b : F} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [mul_comm, mul_div_cancel_left a hb]

theorem mul_div_cancel_right (a : F) {b : F} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hb, mul_one]

theorem eq_div_iff_mul_eq {a b c : F} (hb : b ≠ 0) : a = c / b ↔ b * a = c := by
  constructor
  · intro h
    rw [h]
    exact mul_div_cancel_left c hb
  · intro h
    calc a
      _ = (b * a) / b := by rw [mul_comm b a, mul_div_cancel_right a hb]
      _ = c / b := by rw [h]

theorem eq_of_mul_right_cancel {a b k : F} (hk : k ≠ 0) (h : a * k = b * k) : a = b :=
  calc a
    _ = (a * k) / k := (mul_div_cancel_right a hk).symm
    _ = (b * k) / k := by rw [h]
    _ = b := mul_div_cancel_right b hk

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  apply hb
  calc b
    _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
    _ = inv a * (a * b) := mul_assoc (inv a) a b
    _ = 0 := by rw [hab, mul_zero]

/-- Crucial algebraic identity for midpoint discrete dynamics (zero calculus assumed!):
    `(M * x1^2) / 2 - (M * x0^2) / 2 = M * (x1 - x0) * ((x1 + x0) / 2)`. -/
theorem midpoint_quadratic_diff (M x1 x0 : F) :
    (M * sq x1) / 2 - (M * sq x0) / 2 = M * (x1 - x0) * ((x1 + x0) / 2) := by
  apply eq_of_mul_right_cancel two_ne_zero
  have h_lhs : ((M * sq x1) / 2 - (M * sq x0) / 2) * 2 = M * (sq x1 - sq x0) := by
    calc ((M * sq x1) / 2 - (M * sq x0) / 2) * 2
      _ = ((M * sq x1) / 2) * 2 - ((M * sq x0) / 2) * 2 := sub_mul _ _ 2
      _ = M * sq x1 - M * sq x0 := by
          rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
      _ = M * (sq x1 - sq x0) := (mul_sub M (sq x1) (sq x0)).symm
  have h_diff_sq : (x1 - x0) * (x1 + x0) = sq x1 - sq x0 := by
    unfold sq
    calc (x1 - x0) * (x1 + x0)
      _ = (x1 - x0) * x1 + (x1 - x0) * x0 := mul_add (x1 - x0) x1 x0
      _ = (x1 * x1 - x0 * x1) + (x1 * x0 - x0 * x0) := by rw [sub_mul, sub_mul]
      _ = (x1 * x1 - x1 * x0) + (x1 * x0 - x0 * x0) := by rw [mul_comm x0 x1]
      _ = x1 * x1 - x0 * x0 := sub_add_sub_cancel (x1 * x1) (x1 * x0) (x0 * x0)
  have h_rhs : (M * (x1 - x0) * ((x1 + x0) / 2)) * 2 = M * (sq x1 - sq x0) := by
    calc (M * (x1 - x0) * ((x1 + x0) / 2)) * 2
      _ = (M * (x1 - x0)) * (((x1 + x0) / 2) * 2) := mul_assoc _ _ 2
      _ = (M * (x1 - x0)) * (x1 + x0) := by rw [div_mul_cancel (x1 + x0) two_ne_zero]
      _ = M * ((x1 - x0) * (x1 + x0)) := mul_assoc M (x1 - x0) (x1 + x0)
      _ = M * (sq x1 - sq x0) := by rw [h_diff_sq]
  exact h_lhs.trans h_rhs.symm

end FieldAlgebra
