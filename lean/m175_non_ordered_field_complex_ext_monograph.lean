set_option autoImplicit false

namespace AxiomaticCircuits

universe u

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

/-! ## Module 2: Finite Indexing, Double-Sum Fubini Swap, Positivity, & Kronecker Collapse -/

def castSuccFin {n : Nat} (i : Fin n) : Fin (n + 1) :=
  ⟨i.val, Nat.le.step i.isLt⟩

def lastFin (n : Nat) : Fin (n + 1) :=
  ⟨n, Nat.le.refl⟩

theorem fin_eq_of_val_eq {n : Nat} {i j : Fin n} (h : i.val = j.val) : i = j := by
  cases i with
  | mk iv _ =>
    cases j with
    | mk jv _ =>
      cases h
      rfl

def isZeroNat : Nat → Prop
  | 0 => True
  | _ + 1 => False

def predNat : Nat → Nat
  | 0 => 0
  | n + 1 => n

theorem not_succ_le_zero {a : Nat} (h : Nat.le (Nat.succ a) 0) : False :=
  @Nat.le.rec (Nat.succ a) (fun m _ => isZeroNat m → False)
    (fun hf => hf)
    (fun {_} _ _ hf => hf)
    0 h True.intro

theorem not_lt_zero {k : Nat} (h : k < 0) : False :=
  not_succ_le_zero h

theorem le_of_succ_le {a b : Nat} (h : Nat.le (Nat.succ a) b) : Nat.le a b :=
  @Nat.le.rec (Nat.succ a) (fun m _ => Nat.le a m)
    (Nat.le.step Nat.le.refl)
    (fun {_} _ ih => Nat.le.step ih)
    b h

theorem pred_le_pred {a b : Nat} (h : Nat.le (Nat.succ a) (Nat.succ b)) : Nat.le a b :=
  @Nat.le.rec (Nat.succ a) (fun m _ => Nat.le a (predNat m))
    Nat.le.refl
    (fun {m} hm _ =>
      match m with
      | 0 => False.elim (not_succ_le_zero hm)
      | _ + 1 => le_of_succ_le hm)
    (Nat.succ b) h

theorem not_lt_self : ∀ (n : Nat), ¬(n < n)
  | 0 => fun h => not_lt_zero h
  | n + 1 => fun h => not_lt_self n (pred_le_pred h)

theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b :=
  fun heq => not_lt_self a (Eq.subst (motive := fun x => a < x) heq.symm h)

theorem lt_or_eq_of_lt_succ {k n : Nat} (h : k < n + 1) : k < n ∨ k = n :=
  @Nat.le.rec (Nat.succ k) (fun m _ => k < predNat m ∨ k = predNat m)
    (Or.inr rfl)
    (fun {m} hm _ =>
      match m with
      | 0 => False.elim (not_succ_le_zero hm)
      | _ + 1 => Or.inl hm)
    (Nat.succ n) h

def finSum {F : Type u} [OrderedField F] : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f (castSuccFin i)) + f (lastFin n)

section FiniteSums

variable {F : Type u} [OrderedField F]

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun i => f (castSuccFin i)) + f (lastFin n) =
         finSum n (fun i => g (castSuccFin i)) + g (lastFin n)
    rw [ih (fun i => h (castSuccFin i)), h (lastFin n)]

theorem finSum_zero : ∀ (n : Nat), finSum n (fun _ => (0 : F)) = 0
  | 0 => rfl
  | n + 1 => by
    show finSum n (fun _ => (0 : F)) + 0 = 0
    rw [finSum_zero n, add_zero]

theorem finSum_add : ∀ (n : Nat) (f g : Fin n → F),
    finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => (add_zero (0 : F)).symm
  | n + 1, f, g => by
    show finSum n (fun i => f (castSuccFin i) + g (castSuccFin i)) + (f (lastFin n) + g (lastFin n)) =
         (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) +
         (finSum n (fun i => g (castSuccFin i)) + g (lastFin n))
    rw [finSum_add n]
    exact add_add_add_comm _ _ _ _

theorem finSum_sub : ∀ (n : Nat) (f g : Fin n → F),
    finSum n (fun i => f i - g i) = finSum n f - finSum n g
  | 0, _, _ => (sub_zero (0 : F)).symm
  | n + 1, f, g => by
    show finSum n (fun i => f (castSuccFin i) - g (castSuccFin i)) + (f (lastFin n) - g (lastFin n)) =
         (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) -
         (finSum n (fun i => g (castSuccFin i)) + g (lastFin n))
    rw [finSum_sub n]
    exact sub_add_sub_comm _ _ _ _

theorem finSum_neg : ∀ (n : Nat) (f : Fin n → F),
    finSum n (fun i => -(f i)) = -(finSum n f)
  | 0, _ => (neg_zero (F := F)).symm
  | n + 1, f => by
    show finSum n (fun i => -(f (castSuccFin i))) + (-(f (lastFin n))) =
         -(finSum n (fun i => f (castSuccFin i)) + f (lastFin n))
    rw [finSum_neg n]
    exact (neg_add _ _).symm

theorem mul_finSum : ∀ (n : Nat) (c : F) (f : Fin n → F),
    c * finSum n f = finSum n (fun i => c * f i)
  | 0, c, _ => mul_zero c
  | n + 1, c, f => by
    show c * (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) =
         finSum n (fun i => c * f (castSuccFin i)) + c * f (lastFin n)
    rw [mul_add, mul_finSum n]

theorem finSum_nonneg (n : Nat) : ∀ (f : Fin n → F),
    (∀ i, (0 : F) ≤ f i) → (0 : F) ≤ finSum n f := by
  induction n with
  | zero =>
    intro _ _
    exact le_refl 0
  | succ n ih =>
    intro f hf
    exact add_nonneg (ih _ (fun i => hf (castSuccFin i))) (hf (lastFin n))

theorem finSum_pos_of_pos_at :
    ∀ (n : Nat) (f : Fin n → F),
      (∀ i, (0 : F) ≤ f i) → ∀ (i0 : Fin n), (0 : F) < f i0 → (0 : F) < finSum n f
  | 0, _, _, i0, _ => False.elim (not_lt_zero i0.isLt)
  | n + 1, f, hf, i0, hi0 => by
    show (0 : F) < finSum n (fun i => f (castSuccFin i)) + f (lastFin n)
    cases lt_or_eq_of_lt_succ i0.isLt with
    | inl hlt =>
      let w : Fin n := ⟨i0.val, hlt⟩
      have hw : i0 = castSuccFin w := fin_eq_of_val_eq rfl
      rw [hw] at hi0
      have h_head : (0 : F) < finSum n (fun i => f (castSuccFin i)) :=
        finSum_pos_of_pos_at n _ (fun i => hf (castSuccFin i)) w hi0
      exact add_pos_of_pos_of_nonneg h_head (hf (lastFin n))
    | inr heq =>
      have hlast : i0 = lastFin n := fin_eq_of_val_eq heq
      rw [hlast] at hi0
      have h_head_nn : (0 : F) ≤ finSum n (fun i => f (castSuccFin i)) :=
        finSum_nonneg n _ (fun i => hf (castSuccFin i))
      exact add_pos_of_nonneg_of_pos h_head_nn hi0

theorem finSum_comm : ∀ (n m : Nat) (f : Fin n → Fin m → F),
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j))
  | 0, m, _ => (finSum_zero (F := F) m).symm
  | n + 1, m, f => by
    show finSum n (fun i => finSum m (fun j => f (castSuccFin i) j)) +
           finSum m (fun j => f (lastFin n) j) =
         finSum m (fun j => finSum n (fun i => f (castSuccFin i) j) + f (lastFin n) j)
    rw [finSum_comm n m (fun i j => f (castSuccFin i) j)]
    exact (finSum_add m _ _).symm

theorem finSum_ite_eq : ∀ (n : Nat) (v0 : Fin n) (g : Fin n → F),
    finSum n (fun v => if v0 = v then g v else 0) = g v0
  | 0, v0, _ => False.elim (not_lt_zero v0.isLt)
  | n + 1, v0, g => by
    show finSum n (fun i => if v0 = castSuccFin i then g (castSuccFin i) else 0) +
           (if v0 = lastFin n then g (lastFin n) else 0) = g v0
    cases lt_or_eq_of_lt_succ v0.isLt with
    | inl hlt =>
      let w : Fin n := ⟨v0.val, hlt⟩
      have hw : v0 = castSuccFin w := fin_eq_of_val_eq rfl
      have hne : v0 ≠ lastFin n := fun heq => nat_ne_of_lt hlt (congrArg Fin.val heq)
      have hsum :
          finSum n (fun i => if v0 = castSuccFin i then g (castSuccFin i) else 0) =
          finSum n (fun i => if w = i then g (castSuccFin i) else 0) := by
        apply finSum_congr
        intro i
        cases (inferInstance : Decidable (w = i)) with
        | isTrue hwi =>
          rw [if_pos (hw.trans (congrArg castSuccFin hwi)), if_pos hwi]
        | isFalse hwi =>
          have h1 : v0 ≠ castSuccFin i := by
            intro hc
            have hval : w.val = i.val := congrArg (Fin.val (n := n + 1)) (hw.symm.trans hc)
            exact hwi (fin_eq_of_val_eq hval)
          rw [if_neg h1, if_neg hwi]
      rw [hsum, if_neg hne, add_zero, finSum_ite_eq n w, ← hw]
    | inr heq_val =>
      have hlast : v0 = lastFin n := fin_eq_of_val_eq heq_val
      have hzero :
          finSum n (fun i => if v0 = castSuccFin i then g (castSuccFin i) else 0) =
          finSum n (fun _ => (0 : F)) := by
        apply finSum_congr
        intro i
        have hne_i : v0 ≠ castSuccFin i := fun hi =>
          nat_ne_of_lt i.isLt (heq_val.symm.trans (congrArg Fin.val hi)).symm
        exact if_neg hne_i
      rw [hzero, finSum_zero, zero_add, if_pos hlast, ← hlast]

end FiniteSums

def dot {F : Type u} [OrderedField F] {n : Nat} (x y : Fin n → F) : F :=
  finSum n (fun k => x k * y k)


/-! ## Module 4: Operational Graph Building Blocks & Emergent KCL / Faraday-Tellegen -/

structure CircuitGraph (V E : Nat) where
  src : Fin E → Fin V
  dst : Fin E → Fin V

def divergence {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (v : Fin V) : F :=
  finSum E (fun e => (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0))

def coboundary {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (e : Fin E) : F :=
  phi (G.src e) - phi (G.dst e)

section EmergentGraphLaws

variable {F : Type u} [OrderedField F]

theorem dot_sub_left {n : Nat} (x y z : Fin n → F) :
    dot (fun k => x k - y k) z = dot x z - dot y z := by
  unfold dot
  calc finSum n (fun k => (x k - y k) * z k)
    _ = finSum n (fun k => x k * z k - y k * z k) := finSum_congr (fun k => sub_mul _ _ _)
    _ = finSum n (fun k => x k * z k) - finSum n (fun k => y k * z k) := finSum_sub n _ _

theorem dot_zero_right {n : Nat} (x y : Fin n → F) (hy : ∀ k, y k = 0) :
    dot x y = 0 := by
  unfold dot
  calc finSum n (fun k => x k * y k)
    _ = finSum n (fun _ => (0 : F)) := finSum_congr (fun k => by rw [hy k, mul_zero])
    _ = 0 := finSum_zero n

theorem finSum_divergence_zero {V E : Nat} (G : CircuitGraph V E) (i : Fin E → F) :
    finSum V (divergence G i) = 0 := by
  unfold divergence
  calc finSum V (fun v => finSum E (fun e =>
          (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0)))
    _ = finSum E (fun e => finSum V (fun v =>
          (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0))) :=
        finSum_comm V E _
    _ = finSum E (fun _ => (0 : F)) := by
        apply finSum_congr
        intro e
        rw [finSum_sub, finSum_ite_eq V (G.src e), finSum_ite_eq V (G.dst e), sub_self]
    _ = 0 := finSum_zero E

/-- **Emergent Global Charge Conservation**: From local region inflow accounting alone
    (`dq_node v = - divergence G i v`), total region charge rate vanishes identically. -/
theorem emergent_global_charge_conservation {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (dq_node : Fin V → F)
    (h_local_continuity : ∀ v : Fin V, dq_node v = -(divergence G i v)) :
    finSum V dq_node = 0 := by
  calc finSum V dq_node
    _ = finSum V (fun v => -(divergence G i v)) := finSum_congr h_local_continuity
    _ = -(finSum V (divergence G i)) := finSum_neg V _
    _ = 0 := by rw [finSum_divergence_zero, neg_zero]

/-- **Emergent KCL**: Local charge accounting + Gauss neutrality (`dq_node v = 0`)
    forces `divergence G i v = 0` at every interior conductor node. -/
theorem emergent_kcl {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (dq_node : Fin V → F)
    (h_local_continuity : ∀ v : Fin V, dq_node v = -(divergence G i v))
    (h_gauss_neutrality : ∀ v : Fin V, dq_node v = 0) :
    ∀ v : Fin V, divergence G i v = 0 :=
  fun v => eq_zero_of_neg_eq_zero ((h_local_continuity v).symm.trans (h_gauss_neutrality v))

/-- **Discrete Green-Gauss Adjoint Identity** (`⟨d⁰ phi, i⟩_E = ⟨phi, ∂₁ i⟩_V`):
    Proved purely by double-sum Fubini commutation (`finSum_comm`), zero energy principles. -/
theorem discrete_green_gauss {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (i : Fin E → F) :
    dot (coboundary G phi) i = dot phi (divergence G i) := by
  apply Eq.symm
  calc dot phi (divergence G i)
    _ = finSum V (fun v => finSum E (fun e =>
          (if G.src e = v then phi v * i e else 0) -
          (if G.dst e = v then phi v * i e else 0))) := by
        apply finSum_congr
        intro v
        calc phi v * divergence G i v
          _ = finSum E (fun e =>
                phi v * ((if G.src e = v then i e else 0) -
                         (if G.dst e = v then i e else 0))) := mul_finSum E (phi v) _
          _ = finSum E (fun e =>
                (if G.src e = v then phi v * i e else 0) -
                (if G.dst e = v then phi v * i e else 0)) :=
              finSum_congr (fun e => by rw [mul_sub, mul_ite_zero, mul_ite_zero])
    _ = finSum E (fun e => finSum V (fun v =>
          (if G.src e = v then phi v * i e else 0) -
          (if G.dst e = v then phi v * i e else 0))) := finSum_comm V E _
    _ = dot (coboundary G phi) i := by
        apply finSum_congr
        intro e
        rw [finSum_sub, finSum_ite_eq V (G.src e), finSum_ite_eq V (G.dst e), ← sub_mul]
        rfl

/-- **Emergent Faraday-Tellegen Identity**:
    Under `divergence G i = 0` and Faraday decomposition `v e = coboundary G phi e - dPhi e`,
    `dot v i + dot dPhi i = 0` emerges algebraically. -/
theorem emergent_faraday_tellegen {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (v dPhi i : Fin E → F)
    (h_div : ∀ w : Fin V, divergence G i w = 0)
    (h_faraday : ∀ e : Fin E, v e = coboundary G phi e - dPhi e) :
    dot v i + dot dPhi i = 0 := by
  have hv : dot v i = dot (fun e => coboundary G phi e - dPhi e) i :=
    finSum_congr (fun e => by rw [h_faraday e])
  calc dot v i + dot dPhi i
    _ = (dot (coboundary G phi) i - dot dPhi i) + dot dPhi i := by rw [hv, dot_sub_left]
    _ = dot (coboundary G phi) i := sub_add_cancel _ _
    _ = dot phi (divergence G i) := discrete_green_gauss G phi i
    _ = 0 := dot_zero_right phi (divergence G i) h_div

/-- **Emergent Faraday Cycle Law (Refutation of Naive KVL)**:
    Around any closed cycle `c` (`divergence G c = 0`), `dot v c = -(dot dPhi c)`.
    Hence naive KVL (`dot v c = 0`) is FALSE whenever `dot dPhi c ≠ 0`! -/
theorem emergent_faraday_loop_law {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (v dPhi c : Fin E → F)
    (h_cycle : ∀ w : Fin V, divergence G c w = 0)
    (h_faraday : ∀ e : Fin E, v e = coboundary G phi e - dPhi e) :
    dot v c = -(dot dPhi c) := by
  have h := emergent_faraday_tellegen G phi v dPhi c h_cycle h_faraday
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero h

end EmergentGraphLaws


section TrajHelper
variable {F : Type u} [OrderedField F]
def cumTrajectorySum (d : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => cumTrajectorySum d k + d k

/-- **Theorem 7.2 (`simulator_trajectory_conservation`)**:
    Telescoping multi-step induction over `K : Nat` steps proves exact global conservation
    `(U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K` across arbitrary variable `dt_k`! -/
theorem simulator_trajectory_conservation
    (K : Nat) (U dJ dW : Nat → F)
    (h_step : ∀ k : Nat, (U (k + 1) - U k) + dJ k = dW k) :
    (U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K := by
  induction K with
  | zero =>
    show (U 0 - U 0) + 0 = 0
    rw [sub_self, add_zero]
  | succ k ih =>
    show (U (k + 1) - U 0) + (cumTrajectorySum dJ k + dJ k) = cumTrajectorySum dW k + dW k
    calc (U (k + 1) - U 0) + (cumTrajectorySum dJ k + dJ k)
      _ = ((U (k + 1) - U k) + (U k - U 0)) + (cumTrajectorySum dJ k + dJ k) := by
          rw [sub_add_sub_cancel (U (k + 1)) (U k) (U 0)]
      _ = ((U k - U 0) + cumTrajectorySum dJ k) + ((U (k + 1) - U k) + dJ k) := by
          rw [add_comm (U (k + 1) - U k) (U k - U 0), add_add_add_comm]
      _ = cumTrajectorySum dW k + dW k := by rw [ih, h_step k]

end TrajHelper

/-! ## Module 175: Constructive Non-Ordered Field Foundation (`NonOrderedField K`), Complex Quadratic Extension (`ComplexExt F`) with Total Multiplicative Inverse, Complex Phasor Tellegen–Poynting Cohomology & Cayley Scattering Unitarity -/

/-- Self-contained constructive (non-ordered) commutative field `K` (`Init`-only, zero axioms),
    decoupling pure field algebra, linear systems, graph cohomology, and rational transfer functions
    from order trichotomy so algebraic extensions such as `ComplexExt F = F[i]/(i² + 1)` are first-class
    fields in `AxiomaticCircuits`. -/
class NonOrderedField (K : Type u) extends
    Add K, Sub K, Neg K, Mul K, Div K where
  zero : K
  one  : K
  inv  : K → K
  zero_ne_one : zero ≠ one
  sub_def : ∀ a b : K, a - b = a + (-b)
  div_def : ∀ a b : K, a / b = a * inv b
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm  : ∀ a b : K, a + b = b + a
  zero_add  : ∀ a : K, zero + a = a
  add_zero  : ∀ a : K, a + zero = a
  neg_add_cancel : ∀ a : K, (-a) + a = zero
  add_neg_cancel : ∀ a : K, a + (-a) = zero
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm  : ∀ a b : K, a * b = b * a
  one_mul   : ∀ a : K, one * a = a
  mul_one   : ∀ a : K, a * one = a
  mul_inv_cancel : ∀ {a : K}, a ≠ zero → a * inv a = one
  inv_mul_cancel : ∀ {a : K}, a ≠ zero → inv a * a = one
  left_distrib  : ∀ a b c : K, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : K, (a + b) * c = a * c + b * c

instance (priority := 90) {K : Type u} [NonOrderedField K] : OfNat K (nat_lit 0) where
  ofNat := NonOrderedField.zero

instance (priority := 90) {K : Type u} [NonOrderedField K] : OfNat K (nat_lit 1) where
  ofNat := NonOrderedField.one

instance (priority := 90) {K : Type u} [NonOrderedField K] : OfNat K (nat_lit 2) where
  ofNat := NonOrderedField.one + NonOrderedField.one

instance (priority := 90) {K : Type u} [NonOrderedField K] : OfNat K (nat_lit 3) where
  ofNat := (NonOrderedField.one + NonOrderedField.one) + NonOrderedField.one

instance (priority := 90) {K : Type u} [NonOrderedField K] : OfNat K (nat_lit 4) where
  ofNat := (NonOrderedField.one + NonOrderedField.one) + (NonOrderedField.one + NonOrderedField.one)

/-- Canonical forgetful `NonOrderedField F` instance induced by any `[OrderedField F]`. -/
instance (priority := 80) OrderedField.toNonOrderedField {F : Type u} [OrderedField F] :
    NonOrderedField F where
  toAdd := inferInstance
  toSub := inferInstance
  toNeg := inferInstance
  toMul := inferInstance
  toDiv := inferInstance
  zero := OrderedField.zero
  one  := OrderedField.one
  inv  := OrderedField.inv
  zero_ne_one := fun h => ne_of_gt OrderedField.zero_lt_one h.symm
  sub_def := OrderedField.sub_def
  div_def := OrderedField.div_def
  add_assoc := OrderedField.add_assoc
  add_comm  := OrderedField.add_comm
  zero_add  := OrderedField.zero_add
  add_zero  := OrderedField.add_zero
  neg_add_cancel := OrderedField.neg_add_cancel
  add_neg_cancel := OrderedField.add_neg_cancel
  mul_assoc := OrderedField.mul_assoc
  mul_comm  := OrderedField.mul_comm
  one_mul   := OrderedField.one_mul
  mul_one   := OrderedField.mul_one
  mul_inv_cancel := OrderedField.mul_inv_cancel
  inv_mul_cancel := OrderedField.inv_mul_cancel
  left_distrib  := OrderedField.left_distrib
  right_distrib := OrderedField.right_distrib

/-- Quadratic complex extension `ComplexExt F ≅ F[i] / (i² + 1)` over any base type `F`.
    When `[OrderedField F]`, `sq re + sq im > 0` for every nonzero `z : ComplexExt F`,
    yielding a 100% total, division-by-normSq multiplicative inverse with zero `Classical.choice`
    and zero `DecidableEq` hypotheses. -/
structure ComplexExt (F : Type u) where
  re : F
  im : F

namespace ComplexExt

def zero {F : Type u} [OrderedField F] : ComplexExt F := ⟨0, 0⟩
def one  {F : Type u} [OrderedField F] : ComplexExt F := ⟨1, 0⟩
def I    {F : Type u} [OrderedField F] : ComplexExt F := ⟨0, 1⟩

def ofReal {F : Type u} [OrderedField F] (x : F) : ComplexExt F := ⟨x, 0⟩
def conj   {F : Type u} [OrderedField F] (z : ComplexExt F) : ComplexExt F := ⟨z.re, -z.im⟩
def normSq {F : Type u} [OrderedField F] (z : ComplexExt F) : F := sq z.re + sq z.im

def add {F : Type u} [OrderedField F] (z w : ComplexExt F) : ComplexExt F :=
  ⟨z.re + w.re, z.im + w.im⟩

def neg {F : Type u} [OrderedField F] (z : ComplexExt F) : ComplexExt F :=
  ⟨-z.re, -z.im⟩

def sub {F : Type u} [OrderedField F] (z w : ComplexExt F) : ComplexExt F :=
  ⟨z.re - w.re, z.im - w.im⟩

def mul {F : Type u} [OrderedField F] (z w : ComplexExt F) : ComplexExt F :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def smul {F : Type u} [OrderedField F] (c : F) (z : ComplexExt F) : ComplexExt F :=
  ⟨c * z.re, c * z.im⟩

/-- Total constructive multiplicative inverse on `ComplexExt F`:
    `inv ⟨a, b⟩ = ⟨a / (a² + b²), (-b) / (a² + b²)⟩`.
    Requires zero `if` branching, zero `DecidableEq F`, and zero `Classical.choice`. -/
def inv {F : Type u} [OrderedField F] (z : ComplexExt F) : ComplexExt F :=
  ⟨z.re / normSq z, (-z.im) / normSq z⟩

def div {F : Type u} [OrderedField F] (z w : ComplexExt F) : ComplexExt F :=
  mul z (inv w)

instance {F : Type u} [OrderedField F] : Add (ComplexExt F) := ⟨add⟩
instance {F : Type u} [OrderedField F] : Neg (ComplexExt F) := ⟨neg⟩
instance {F : Type u} [OrderedField F] : Sub (ComplexExt F) := ⟨sub⟩
instance {F : Type u} [OrderedField F] : Mul (ComplexExt F) := ⟨mul⟩
instance {F : Type u} [OrderedField F] : Div (ComplexExt F) := ⟨div⟩

theorem ext {F : Type u} {z w : ComplexExt F} (hre : z.re = w.re) (him : z.im = w.im) :
    z = w := by
  cases z
  cases w
  dsimp at hre him
  rw [hre, him]

end ComplexExt

section M175NonOrderedFieldAndComplexExtModule

/-! ### Source Segment: `part01_nonordered_ring.lean` -/

/-! ### Part 1: `NonOrderedField K` Additive & Multiplicative Ring/Group Algebra -/

namespace NonOrderedField

/-- Square `sq x = x * x` in any constructive non-ordered field `K`. -/
def sq {K : Type u} [NonOrderedField K] (x : K) : K := x * x

variable {K : Type u} [NonOrderedField K]

/-- Subtraction rewrites as addition of the additive inverse: `a - b = a + (-b)`. -/
theorem sub_eq_add_neg (a b : K) : a - b = a + (-b) :=
  NonOrderedField.sub_def a b

/-- Division rewrites as multiplication by the multiplicative inverse: `a / b = a * inv b`. -/
theorem div_eq_mul_inv (a b : K) : a / b = a * inv b :=
  NonOrderedField.div_def a b

/-- Left distributivity of multiplication over addition: `a * (b + c) = a * b + a * c`. -/
theorem mul_add (a b c : K) : a * (b + c) = a * b + a * c :=
  NonOrderedField.left_distrib a b c

/-- Right distributivity of multiplication over addition: `(a + b) * c = a * c + b * c`. -/
theorem add_mul (a b c : K) : (a + b) * c = a * c + b * c :=
  NonOrderedField.right_distrib a b c

/-- Left additive cancellation in `NonOrderedField K`: `a + b = a + c → b = c`. -/
theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c :=
  calc b
    _ = zero + b := (zero_add b).symm
    _ = ((-a) + a) + b := by rw [neg_add_cancel a]
    _ = (-a) + (a + b) := add_assoc (-a) a b
    _ = (-a) + (a + c) := by rw [h]
    _ = ((-a) + a) + c := (add_assoc (-a) a c).symm
    _ = zero + c := by rw [neg_add_cancel a]
    _ = c := zero_add c

/-- Right additive cancellation in `NonOrderedField K`: `a + c = b + c → a = b`. -/
theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (a := c)
  rw [add_comm c a, h, add_comm b c]

/-- Uniqueness of the additive inverse: `a + b = 0 → b = -a`. -/
theorem eq_neg_of_add_eq_zero {a b : K} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  have h0 : a + (-a) = 0 := add_neg_cancel a
  rw [h, h0]

/-- Additive inverse of zero vanishes: `-(0 : K) = 0`. -/
theorem neg_zero : -(0 : K) = 0 := by
  have h0 : (0 : K) + 0 = 0 := zero_add 0
  exact (eq_neg_of_add_eq_zero h0).symm

/-- Double negation involution in `NonOrderedField K`: `-(-a) = a`. -/
theorem neg_neg (a : K) : -(-a) = a := by
  have h0 : (-a) + a = 0 := neg_add_cancel a
  exact (eq_neg_of_add_eq_zero h0).symm

/-- Vanishing of additive inverse implies vanishing of the element: `-a = 0 → a = 0`. -/
theorem eq_zero_of_neg_eq_zero {a : K} (h : -a = 0) : a = 0 :=
  calc a
    _ = -(-a) := (neg_neg a).symm
    _ = -(0 : K) := by rw [h]
    _ = 0 := neg_zero

/-- Subtracting zero leaves an element unchanged: `a - 0 = a`. -/
theorem sub_zero (a : K) : a - 0 = a := by
  have hz : a + 0 = a := add_zero a
  rw [sub_eq_add_neg, neg_zero, hz]

/-- Subtracting an element from zero yields its negation: `0 - a = -a`. -/
theorem zero_sub (a : K) : 0 - a = -a := by
  have hz : (0 : K) + (-a) = -a := zero_add (-a)
  rw [sub_eq_add_neg, hz]

/-- Self-subtraction vanishes identically: `a - a = 0`. -/
theorem sub_self (a : K) : a - a = 0 := by
  have hc : a + (-a) = 0 := add_neg_cancel a
  rw [sub_eq_add_neg, hc]

/-- Constructive equivalence `a - b = 0 ↔ a = b` in `NonOrderedField K`. -/
theorem sub_eq_zero_iff {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    apply add_right_cancel (c := -b)
    have hc : b + (-b) = 0 := add_neg_cancel b
    rw [← sub_eq_add_neg, h, hc]
  · intro h
    rw [h, sub_self]

/-- Four-term additive middle-exchange law: `(a + b) + (c + d) = (a + c) + (b + d)`. -/
theorem add_add_add_comm (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d)
    _ = a + (b + (c + d)) := add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [add_comm b c]
    _ = a + (c + (b + d)) := by rw [add_assoc c b d]
    _ = (a + c) + (b + d) := (add_assoc a c (b + d)).symm

/-- Negation distributes over addition: `-(a + b) = (-a) + (-b)`. -/
theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply Eq.symm
  apply eq_neg_of_add_eq_zero
  have ha : a + (-a) = 0 := add_neg_cancel a
  have hb : b + (-b) = 0 := add_neg_cancel b
  have hz : (0 : K) + 0 = 0 := add_zero 0
  calc (a + b) + ((-a) + (-b))
    _ = (a + (-a)) + (b + (-b)) := add_add_add_comm a b (-a) (-b)
    _ = (0 : K) + 0 := by rw [ha, hb]
    _ = 0 := hz

/-- Negating a difference reverses operand order: `-(a - b) = b - a`. -/
theorem neg_sub (a b : K) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

/-- Sum of two differences equals difference of sums: `(a - b) + (c - d) = (a + c) - (b + d)`. -/
theorem sub_add_sub_comm (a b c d : K) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [sub_eq_add_neg a b, sub_eq_add_neg c d, add_add_add_comm, ← neg_add, ← sub_eq_add_neg]

/-- Adding back a subtracted term cancels: `(a - b) + b = a`. -/
theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  have hc : (-b) + b = 0 := neg_add_cancel b
  have hz : a + 0 = a := add_zero a
  rw [sub_eq_add_neg, add_assoc, hc, hz]

/-- Subtracting an added term cancels: `(a + b) - b = a`. -/
theorem add_sub_cancel (a b : K) : (a + b) - b = a := by
  have hc : b + (-b) = 0 := add_neg_cancel b
  have hz : a + 0 = a := add_zero a
  rw [sub_eq_add_neg, add_assoc, hc, hz]

/-- Telescoping difference cancellation: `(a - b) + (b - c) = a - c`. -/
theorem sub_add_sub_cancel (a b c : K) : (a - b) + (b - c) = a - c :=
  calc (a - b) + (b - c)
    _ = ((a - b) + b) + (-c) := by
        rw [sub_eq_add_neg b c, ← add_assoc (a - b) b (-c)]
    _ = a + (-c) := by rw [sub_add_cancel a b]
    _ = a - c := (sub_eq_add_neg a c).symm

/-- Right multiplication by zero annihilates: `a * 0 = 0`. -/
theorem mul_zero (a : K) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  have hz0 : (0 : K) + 0 = 0 := zero_add 0
  have hza : a * 0 + 0 = a * 0 := add_zero (a * 0)
  calc a * 0 + a * 0
    _ = a * (0 + 0) := (mul_add a 0 0).symm
    _ = a * 0 := by rw [hz0]
    _ = a * 0 + 0 := hza.symm

/-- Left multiplication by zero annihilates: `0 * a = 0`. -/
theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

/-- Right factor negation pulls out of multiplication: `a * (-b) = -(a * b)`. -/
theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply eq_neg_of_add_eq_zero
  have hc : b + (-b) = 0 := add_neg_cancel b
  rw [← mul_add, hc, mul_zero]

/-- Left factor negation pulls out of multiplication: `(-a) * b = -(a * b)`. -/
theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm (-a) b, mul_neg, mul_comm b a]

/-- Sign cancellation in products of two negations: `(-a) * (-b) = a * b`. -/
theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [mul_neg, neg_mul, neg_neg]

/-- Left multiplication distributes over subtraction: `a * (b - c) = a * b - a * c`. -/
theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

/-- Right multiplication distributes over subtraction: `(a - b) * c = a * c - b * c`. -/
theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

/-- Four-factor multiplicative middle-exchange law: `(a * b) * (c * d) = (a * c) * (b * d)`. -/
theorem mul_mul_mul_comm (a b c d : K) : (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d)
    _ = a * (b * (c * d)) := mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [← mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [mul_comm b c]
    _ = a * (c * (b * d)) := by rw [mul_assoc c b d]
    _ = (a * c) * (b * d) := (mul_assoc a c (b * d)).symm

/-- Evenness of squaring under negation: `sq (-a) = sq a`. -/
theorem sq_neg (a : K) : sq (-a) = sq a :=
  neg_mul_neg a a

/-- Bilinear four-term distributive expansion: `(a + b) * (c + d) = a * c + a * d + b * c + b * d`. -/
theorem bilinear_four_term_identity (a b c d : K) :
    (a + b) * (c + d) = a * c + a * d + b * c + b * d :=
  calc (a + b) * (c + d)
    _ = a * (c + d) + b * (c + d) := add_mul a b (c + d)
    _ = (a * c + a * d) + (b * c + b * d) := by rw [mul_add a c d, mul_add b c d]
    _ = ((a * c + a * d) + b * c) + b * d := (add_assoc (a * c + a * d) (b * c) (b * d)).symm

/-- Difference-of-squares factorization in `NonOrderedField K`: `sq a - sq b = (a + b) * (a - b)`. -/
theorem sq_sub_sq (a b : K) : sq a - sq b = (a + b) * (a - b) := by
  unfold sq
  apply Eq.symm
  calc (a + b) * (a - b)
    _ = (a + b) * a - (a + b) * b := mul_sub (a + b) a b
    _ = (a * a + b * a) - (a * b + b * b) := by rw [add_mul a b a, add_mul a b b]
    _ = (a * a + a * b) + (-(a * b + b * b)) := by rw [mul_comm b a, sub_eq_add_neg]
    _ = (a * a + a * b) + ((-(a * b)) + (-(b * b))) := by rw [neg_add (a * b) (b * b)]
    _ = ((a * a + a * b) + (-(a * b))) + (-(b * b)) :=
        (add_assoc (a * a + a * b) (-(a * b)) (-(b * b))).symm
    _ = a * a + (-(b * b)) := by rw [← sub_eq_add_neg (a * a + a * b) (a * b), add_sub_cancel]
    _ = a * a - b * b := (sub_eq_add_neg (a * a) (b * b)).symm

/-- Binomial square expansion of a sum: `sq (a + b) = sq a + 2 * a * b + sq b`. -/
theorem add_sq (a b : K) : sq (a + b) = sq a + 2 * a * b + sq b := by
  unfold sq
  have h2 : (2 : K) * a * b = a * b + a * b := by
    change ((1 : K) + 1) * a * b = a * b + a * b
    have h1 : (1 : K) * a = a := one_mul a
    rw [add_mul 1 1 a, h1, add_mul a a b]
  calc (a + b) * (a + b)
    _ = a * a + a * b + b * a + b * b := bilinear_four_term_identity a b a b
    _ = a * a + a * b + a * b + b * b := by rw [mul_comm b a]
    _ = (a * a + (a * b + a * b)) + b * b := by rw [add_assoc (a * a) (a * b) (a * b)]
    _ = (a * a + 2 * a * b) + b * b := by rw [← h2]

/-- Binomial square expansion of a difference: `sq (a - b) = sq a - 2 * a * b + sq b`. -/
theorem sub_sq (a b : K) : sq (a - b) = sq a - 2 * a * b + sq b :=
  calc sq (a - b)
    _ = sq (a + (-b)) := by rw [sub_eq_add_neg]
    _ = sq a + 2 * a * (-b) + sq (-b) := add_sq a (-b)
    _ = sq a + (-(2 * a * b)) + sq b := by rw [mul_neg (2 * a) b, sq_neg b]
    _ = sq a - 2 * a * b + sq b := by rw [← sub_eq_add_neg (sq a) (2 * a * b)]

/-- Scalar multiplication commutes into zero-branched decidable conditionals. -/
theorem mul_ite_zero (p : Prop) [inst : Decidable p] (c x : K) :
    c * (if p then x else 0) = if p then c * x else 0 := by
  cases inst with
  | isFalse _ => exact mul_zero c
  | isTrue _  => rfl

end NonOrderedField


/-! ### Source Segment: `part02_nonordered_div_linalg.lean` -/

/-! ### Part 2: `NonOrderedField K` Multiplicative Inverse, Division Calculus, 2x2 Cramer Unique Solvability & GL(2, K) Möbius Closure -/

section P02PrivateHelpers

variable {K : Type u} [NonOrderedField K]

private theorem p02_zero_add (a : K) : 0 + a = a := NonOrderedField.zero_add a
private theorem p02_add_zero (a : K) : a + 0 = a := NonOrderedField.add_zero a
private theorem p02_neg_add_cancel (a : K) : (-a) + a = 0 := NonOrderedField.neg_add_cancel a
private theorem p02_add_neg_cancel (a : K) : a + (-a) = 0 := NonOrderedField.add_neg_cancel a
private theorem p02_one_mul (a : K) : 1 * a = a := NonOrderedField.one_mul a
private theorem p02_mul_one (a : K) : a * 1 = a := NonOrderedField.mul_one a
private theorem p02_mul_inv_cancel {a : K} (h : a ≠ 0) : a * NonOrderedField.inv a = 1 :=
  NonOrderedField.mul_inv_cancel h
private theorem p02_inv_mul_cancel {a : K} (h : a ≠ 0) : NonOrderedField.inv a * a = 1 :=
  NonOrderedField.inv_mul_cancel h

private theorem p02_add_left_cancel {a b c : K} (h : a + b = a + c) : b = c :=
  calc b
    _ = 0 + b := (p02_zero_add b).symm
    _ = ((-a) + a) + b := by rw [p02_neg_add_cancel a]
    _ = (-a) + (a + b) := NonOrderedField.add_assoc (-a) a b
    _ = (-a) + (a + c) := by rw [h]
    _ = ((-a) + a) + c := (NonOrderedField.add_assoc (-a) a c).symm
    _ = 0 + c := by rw [p02_neg_add_cancel a]
    _ = c := p02_zero_add c

private theorem p02_eq_neg_of_add_eq_zero {a b : K} (h : a + b = 0) : b = -a := by
  apply p02_add_left_cancel (a := a)
  rw [h, p02_add_neg_cancel a]

private theorem p02_neg_neg (a : K) : -(-a) = a :=
  (p02_eq_neg_of_add_eq_zero (p02_neg_add_cancel a)).symm

private theorem p02_add_add_add_comm (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d)
    _ = a + (b + (c + d)) := NonOrderedField.add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← NonOrderedField.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [NonOrderedField.add_comm b c]
    _ = a + (c + (b + d)) := by rw [NonOrderedField.add_assoc c b d]
    _ = (a + c) + (b + d) := (NonOrderedField.add_assoc a c (b + d)).symm

private theorem p02_neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  apply Eq.symm
  apply p02_eq_neg_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
    _ = (a + (-a)) + (b + (-b)) := p02_add_add_add_comm a b (-a) (-b)
    _ = 0 + 0 := by rw [p02_add_neg_cancel a, p02_add_neg_cancel b]
    _ = 0 := p02_add_zero 0

private theorem p02_sub_self (a : K) : a - a = 0 := by
  rw [NonOrderedField.sub_def, p02_add_neg_cancel]

private theorem p02_sub_add_sub_comm (a b c d : K) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [NonOrderedField.sub_def a b, NonOrderedField.sub_def c d,
      p02_add_add_add_comm, ← p02_neg_add, ← NonOrderedField.sub_def]

private theorem p02_sub_add_sub_cancel (a b c : K) : (a - b) + (b - c) = a - c := by
  calc (a - b) + (b - c)
    _ = ((a + (-b)) + b) + (-c) := by
        rw [NonOrderedField.sub_def a b, NonOrderedField.sub_def b c,
            ← NonOrderedField.add_assoc (a + (-b)) b (-c)]
    _ = a + (-c) := by
        rw [NonOrderedField.add_assoc a (-b) b, p02_neg_add_cancel b,
            p02_add_zero]
    _ = a - c := (NonOrderedField.sub_def a c).symm

private theorem p02_add_sub_add_right_eq_sub (a b c : K) : (a + c) - (b + c) = a - b := by
  calc (a + c) - (b + c)
    _ = (a - b) + (c - c) := (p02_sub_add_sub_comm a b c c).symm
    _ = (a - b) + 0 := by rw [p02_sub_self c]
    _ = a - b := p02_add_zero (a - b)

private theorem p02_sub_sub_sub (x y z w : K) : (x - y) - (z - w) = (x + w) - (y + z) := by
  calc (x - y) - (z - w)
    _ = (x + (-y)) + (-(z + (-w))) := by
        rw [NonOrderedField.sub_def (x - y) (z - w),
            NonOrderedField.sub_def x y, NonOrderedField.sub_def z w]
    _ = (x + (-y)) + ((-z) + w) := by rw [p02_neg_add, p02_neg_neg]
    _ = (x + (-y)) + (w + (-z)) := by rw [NonOrderedField.add_comm (-z) w]
    _ = (x + w) + ((-y) + (-z)) := p02_add_add_add_comm x (-y) w (-z)
    _ = (x + w) - (y + z) := by rw [← p02_neg_add y z, ← NonOrderedField.sub_def]

private theorem p02_mul_zero (a : K) : a * 0 = 0 := by
  apply p02_add_left_cancel (a := a * 0)
  calc a * 0 + a * 0
    _ = a * (0 + 0) := (NonOrderedField.left_distrib a 0 0).symm
    _ = a * 0 := by rw [p02_zero_add]
    _ = a * 0 + 0 := (p02_add_zero (a * 0)).symm

private theorem p02_zero_mul (a : K) : 0 * a = 0 := by
  rw [NonOrderedField.mul_comm, p02_mul_zero]

private theorem p02_mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply p02_eq_neg_of_add_eq_zero
  rw [← NonOrderedField.left_distrib, p02_add_neg_cancel, p02_mul_zero]

private theorem p02_neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [NonOrderedField.mul_comm (-a) b, p02_mul_neg, NonOrderedField.mul_comm b a]

private theorem p02_neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [p02_mul_neg, p02_neg_mul, p02_neg_neg]

private theorem p02_mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [NonOrderedField.sub_def, NonOrderedField.left_distrib, p02_mul_neg, ← NonOrderedField.sub_def]

private theorem p02_sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [NonOrderedField.sub_def, NonOrderedField.right_distrib, p02_neg_mul, ← NonOrderedField.sub_def]

private theorem p02_mul_mul_mul_comm (a b c d : K) : (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d)
    _ = a * (b * (c * d)) := NonOrderedField.mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [← NonOrderedField.mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [NonOrderedField.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [NonOrderedField.mul_assoc c b d]
    _ = (a * c) * (b * d) := (NonOrderedField.mul_assoc a c (b * d)).symm

private theorem p02_mul_div_assoc (a b c : K) : a * (b / c) = (a * b) / c := by
  rw [NonOrderedField.div_def b c, ← NonOrderedField.mul_assoc a b (NonOrderedField.inv c),
      ← NonOrderedField.div_def (a * b) c]

private theorem p02_linear_comb (u v p q r s w : K) :
    u * (p * w + q) + v * (r * w + s) =
    (u * p + v * r) * w + (u * q + v * s) :=
  calc u * (p * w + q) + v * (r * w + s)
    _ = (u * (p * w) + u * q) + (v * (r * w) + v * s) := by
        rw [NonOrderedField.left_distrib, NonOrderedField.left_distrib]
    _ = (u * (p * w) + v * (r * w)) + (u * q + v * s) :=
        p02_add_add_add_comm _ _ _ _
    _ = ((u * p) * w + (v * r) * w) + (u * q + v * s) := by
        rw [← NonOrderedField.mul_assoc u p w, ← NonOrderedField.mul_assoc v r w]
    _ = (u * p + v * r) * w + (u * q + v * s) := by
        rw [← NonOrderedField.right_distrib (u * p) (v * r) w]

end P02PrivateHelpers

namespace NonOrderedField

section DivLinAlg

variable {K : Type u} [NonOrderedField K]

/-- Non-triviality `1 ≠ 0` in any `NonOrderedField K`. -/
theorem one_ne_zero : (1 : K) ≠ 0 :=
  fun h => NonOrderedField.zero_ne_one h.symm

/-- Constructive domain property: product of two nonzero elements in `K` is nonzero. -/
theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  apply hb
  calc b
    _ = 1 * b := (p02_one_mul b).symm
    _ = (inv a * a) * b := by rw [p02_inv_mul_cancel ha]
    _ = inv a * (a * b) := NonOrderedField.mul_assoc (inv a) a b
    _ = inv a * 0 := by rw [hab]
    _ = 0 := p02_mul_zero (inv a)

/-- Constructive left multiplicative cancellation for nonzero `k : K`. -/
theorem eq_of_mul_left_cancel {k a b : K} (hk : k ≠ 0) (h : k * a = k * b) : a = b :=
  calc a
    _ = 1 * a := (p02_one_mul a).symm
    _ = (inv k * k) * a := by rw [p02_inv_mul_cancel hk]
    _ = inv k * (k * a) := NonOrderedField.mul_assoc (inv k) k a
    _ = inv k * (k * b) := by rw [h]
    _ = (inv k * k) * b := (NonOrderedField.mul_assoc (inv k) k b).symm
    _ = 1 * b := by rw [p02_inv_mul_cancel hk]
    _ = b := p02_one_mul b

/-- Constructive right multiplicative cancellation for nonzero `k : K`. -/
theorem eq_of_mul_right_cancel {a b k : K} (hk : k ≠ 0) (h : a * k = b * k) : a = b := by
  apply eq_of_mul_left_cancel hk
  rw [NonOrderedField.mul_comm k a, h, NonOrderedField.mul_comm b k]

/-- Constructive zero-divisor elimination cancelling a nonzero left factor (`a * b = 0 → a ≠ 0 → b = 0`). -/
theorem eq_zero_of_mul_eq_zero_left {a b : K} (hab : a * b = 0) (ha : a ≠ 0) : b = 0 :=
  eq_of_mul_left_cancel ha (hab.trans (p02_mul_zero a).symm)

/-- Constructive zero-divisor elimination cancelling a nonzero right factor (`a * b = 0 → b ≠ 0 → a = 0`). -/
theorem eq_zero_of_mul_eq_zero_right {a b : K} (hab : a * b = 0) (hb : b ≠ 0) : a = 0 :=
  eq_of_mul_right_cancel hb (hab.trans (p02_zero_mul b).symm)

/-- Uniqueness of multiplicative inverse: `a * b = 1 → b = inv a` (deriving `a ≠ 0` constructively). -/
theorem eq_inv_of_mul_eq_one {a b : K} (h : a * b = 1) : b = inv a := by
  have ha : a ≠ 0 := by
    intro ha0
    have h01 : (0 : K) = 1 := by
      calc (0 : K)
        _ = 0 * b := (p02_zero_mul b).symm
        _ = a * b := by rw [ha0]
        _ = 1 := h
    exact NonOrderedField.zero_ne_one h01
  calc b
    _ = 1 * b := (p02_one_mul b).symm
    _ = (inv a * a) * b := by rw [p02_inv_mul_cancel ha]
    _ = inv a * (a * b) := NonOrderedField.mul_assoc (inv a) a b
    _ = inv a * 1 := by rw [h]
    _ = inv a := p02_mul_one (inv a)

/-- Multiplicative inverse of `1` is `1`. -/
theorem inv_one : inv (1 : K) = 1 :=
  (eq_inv_of_mul_eq_one (p02_one_mul (1 : K))).symm

/-- Multiplicative inverse of a nonzero element is nonzero. -/
theorem inv_ne_zero {a : K} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h0
  have h10 : (1 : K) = 0 := by
    calc (1 : K)
      _ = a * inv a := (p02_mul_inv_cancel ha).symm
      _ = a * 0 := by rw [h0]
      _ = 0 := p02_mul_zero a
  exact one_ne_zero h10

/-- Involutive law `inv (inv a) = a` for nonzero `a : K`. -/
theorem inv_inv {a : K} (ha : a ≠ 0) : inv (inv a) = a :=
  (eq_inv_of_mul_eq_one (p02_inv_mul_cancel ha)).symm

/-- Odd symmetry `inv (-a) = -(inv a)` for nonzero `a : K`. -/
theorem inv_neg {a : K} (ha : a ≠ 0) : inv (-a) = -(inv a) := by
  apply Eq.symm
  apply eq_inv_of_mul_eq_one
  rw [p02_neg_mul_neg, p02_mul_inv_cancel ha]

/-- Multiplicative inverse distributes over products of nonzero elements. -/
theorem inv_mul_distrib {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply Eq.symm
  apply eq_inv_of_mul_eq_one
  calc (a * b) * (inv a * inv b)
    _ = (a * inv a) * (b * inv b) := p02_mul_mul_mul_comm a b (inv a) (inv b)
    _ = 1 * 1 := by rw [p02_mul_inv_cancel ha, p02_mul_inv_cancel hb]
    _ = 1 := p02_one_mul 1

/-- Left multiplication cancels division: `a * (b / a) = b` for `a ≠ 0`. -/
theorem mul_div_cancel_left {a : K} (b : K) (ha : a ≠ 0) : a * (b / a) = b := by
  rw [NonOrderedField.div_def, NonOrderedField.mul_comm b (inv a),
      ← NonOrderedField.mul_assoc, p02_mul_inv_cancel ha,
      p02_one_mul]

/-- Division followed by right multiplication cancels: `(a / b) * b = a` for `b ≠ 0`. -/
theorem div_mul_cancel (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [NonOrderedField.mul_comm, mul_div_cancel_left a hb]

/-- Right multiplication followed by division cancels: `(a * b) / b = a` for `b ≠ 0`. -/
theorem mul_div_cancel_right (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [NonOrderedField.div_def, NonOrderedField.mul_assoc,
      p02_mul_inv_cancel hb, p02_mul_one]

/-- Self-division `a / a = 1` for nonzero `a : K`. -/
theorem div_self {a : K} (ha : a ≠ 0) : a / a = 1 := by
  rw [NonOrderedField.div_def, p02_mul_inv_cancel ha]

/-- Zero numerator division `0 / a = 0` for any `a : K`. -/
theorem zero_div (a : K) : (0 : K) / a = 0 := by
  rw [NonOrderedField.div_def, p02_zero_mul]

/-- Division by unity `a / 1 = a` for any `a : K`. -/
theorem div_one (a : K) : a / 1 = a := by
  rw [NonOrderedField.div_def, inv_one, p02_mul_one]

/-- Division-multiplication equivalence `a = c / b ↔ b * a = c` for `b ≠ 0`. -/
theorem eq_div_iff_mul_eq {a b c : K} (hb : b ≠ 0) : a = c / b ↔ b * a = c := by
  constructor
  · intro h
    rw [h]
    exact mul_div_cancel_left c hb
  · intro h
    calc a
      _ = (b * a) / b := by rw [NonOrderedField.mul_comm b a, mul_div_cancel_right a hb]
      _ = c / b := by rw [h]

/-- Cross-multiplication characterization of fraction equality `a / b = c / d ↔ a * d = c * b`. -/
theorem div_eq_div_iff {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    calc a * d
      _ = ((a / b) * b) * d := by rw [div_mul_cancel a hb]
      _ = (a / b) * (b * d) := NonOrderedField.mul_assoc (a / b) b d
      _ = (c / d) * (d * b) := by rw [h, NonOrderedField.mul_comm b d]
      _ = ((c / d) * d) * b := (NonOrderedField.mul_assoc (c / d) d b).symm
      _ = c * b := by rw [div_mul_cancel c hd]
  · intro h
    apply eq_of_mul_right_cancel (mul_ne_zero hb hd)
    calc (a / b) * (b * d)
      _ = ((a / b) * b) * d := (NonOrderedField.mul_assoc (a / b) b d).symm
      _ = a * d := by rw [div_mul_cancel a hb]
      _ = c * b := h
      _ = ((c / d) * d) * b := by rw [div_mul_cancel c hd]
      _ = (c / d) * (d * b) := NonOrderedField.mul_assoc (c / d) d b
      _ = (c / d) * (b * d) := by rw [NonOrderedField.mul_comm d b]

/-- Addition of fractions over a common denominator. -/
theorem div_add_div_same (a b c : K) : a / c + b / c = (a + b) / c := by
  rw [NonOrderedField.div_def a c, NonOrderedField.div_def b c,
      ← NonOrderedField.right_distrib, ← NonOrderedField.div_def]

/-- Subtraction of fractions over a common denominator. -/
theorem div_sub_div_same (a b c : K) : a / c - b / c = (a - b) / c := by
  rw [NonOrderedField.div_def a c, NonOrderedField.div_def b c,
      ← p02_sub_mul, ← NonOrderedField.div_def]

/-- Addition of fractions over arbitrary nonzero denominators `b ≠ 0`, `d ≠ 0`. -/
theorem div_add_div (a : K) {b : K} (c : K) {d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + b * c) / (b * d) := by
  have h1 : a / b = (a * d) / (b * d) := by
    apply (div_eq_div_iff hb (mul_ne_zero hb hd)).mpr
    calc a * (b * d)
      _ = b * (a * d) := by
          rw [← NonOrderedField.mul_assoc a b d, NonOrderedField.mul_comm a b,
              NonOrderedField.mul_assoc b a d]
      _ = (a * d) * b := NonOrderedField.mul_comm b (a * d)
  have h2 : c / d = (b * c) / (b * d) := by
    apply (div_eq_div_iff hd (mul_ne_zero hb hd)).mpr
    calc c * (b * d)
      _ = (b * c) * d := by
          rw [← NonOrderedField.mul_assoc c b d, NonOrderedField.mul_comm c b]
  rw [h1, h2, div_add_div_same]

/-- Subtraction of fractions over arbitrary nonzero denominators `b ≠ 0`, `d ≠ 0`. -/
theorem div_sub_div (a : K) {b : K} (c : K) {d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - b * c) / (b * d) := by
  have h1 : a / b = (a * d) / (b * d) := by
    apply (div_eq_div_iff hb (mul_ne_zero hb hd)).mpr
    calc a * (b * d)
      _ = b * (a * d) := by
          rw [← NonOrderedField.mul_assoc a b d, NonOrderedField.mul_comm a b,
              NonOrderedField.mul_assoc b a d]
      _ = (a * d) * b := NonOrderedField.mul_comm b (a * d)
  have h2 : c / d = (b * c) / (b * d) := by
    apply (div_eq_div_iff hd (mul_ne_zero hb hd)).mpr
    calc c * (b * d)
      _ = (b * c) * d := by
          rw [← NonOrderedField.mul_assoc c b d, NonOrderedField.mul_comm c b]
  rw [h1, h2, div_sub_div_same]

/-- Multiplication of fractions `(a / b) * (c / d) = (a * c) / (b * d)` for `b ≠ 0`, `d ≠ 0`. -/
theorem div_mul_div (a : K) {b : K} (c : K) {d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  calc (a / b) * (c / d)
    _ = (a * inv b) * (c * inv d) := by
        rw [NonOrderedField.div_def a b, NonOrderedField.div_def c d]
    _ = (a * c) * (inv b * inv d) := p02_mul_mul_mul_comm a (inv b) c (inv d)
    _ = (a * c) * inv (b * d) := by rw [← inv_mul_distrib hb hd]
    _ = (a * c) / (b * d) := (NonOrderedField.div_def (a * c) (b * d)).symm

/-- Iterated division `(a / b) / c = a / (b * c)` for `b ≠ 0`, `c ≠ 0`. -/
theorem div_div (a : K) {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  calc (a / b) / c
    _ = (a * inv b) * inv c := by
        rw [NonOrderedField.div_def (a / b) c, NonOrderedField.div_def a b]
    _ = a * (inv b * inv c) := NonOrderedField.mul_assoc a (inv b) (inv c)
    _ = a * inv (b * c) := by rw [← inv_mul_distrib hb hc]
    _ = a / (b * c) := (NonOrderedField.div_def a (b * c)).symm

/-- Multiplicative inverse of a quotient `inv (a / b) = b / a` for `a ≠ 0`, `b ≠ 0`. -/
theorem inv_div {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : inv (a / b) = b / a := by
  apply Eq.symm
  apply eq_inv_of_mul_eq_one
  calc (a / b) * (b / a)
    _ = (a * b) / (b * a) := div_mul_div a b hb ha
    _ = (a * b) / (a * b) := by rw [NonOrderedField.mul_comm b a]
    _ = 1 := div_self (mul_ne_zero ha hb)

/-- Determinant `a * d - b * c` of a 2×2 matrix `[[a, b], [c, d]]` over `NonOrderedField K`. -/
def det2x2 (a b c d : K) : K :=
  a * d - b * c

/-- Multiplicative homomorphism `det(A B) = det(A) * det(B)` for 2×2 matrices over `K`. -/
theorem det2x2_mul (a1 b1 c1 d1 a2 b2 c2 d2 : K) :
    det2x2 (a1 * a2 + b1 * c2) (a1 * b2 + b1 * d2)
           (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2) =
    det2x2 a1 b1 c1 d1 * det2x2 a2 b2 c2 d2 := by
  unfold det2x2
  have h_diag1 : (a1 * b2) * (c1 * a2) = (a1 * a2) * (c1 * b2) := by
    calc (a1 * b2) * (c1 * a2)
      _ = (a1 * c1) * (b2 * a2) := p02_mul_mul_mul_comm a1 b2 c1 a2
      _ = (a1 * c1) * (a2 * b2) := by rw [NonOrderedField.mul_comm b2 a2]
      _ = (a1 * a2) * (c1 * b2) := (p02_mul_mul_mul_comm a1 a2 c1 b2).symm
  have h_diag2 : (b1 * d2) * (d1 * c2) = (b1 * c2) * (d1 * d2) := by
    calc (b1 * d2) * (d1 * c2)
      _ = (b1 * d1) * (d2 * c2) := p02_mul_mul_mul_comm b1 d2 d1 c2
      _ = (b1 * d1) * (c2 * d2) := by rw [NonOrderedField.mul_comm d2 c2]
      _ = (b1 * c2) * (d1 * d2) := (p02_mul_mul_mul_comm b1 c2 d1 d2).symm
  have h_lhs1 :
      (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) =
      ((a1 * a2) * (d1 * d2) + (b1 * c2) * (c1 * b2)) +
      ((a1 * a2) * (c1 * b2) + (b1 * c2) * (d1 * d2)) := by
    calc (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2)
      _ = ((a1 * a2) * (c1 * b2) + (a1 * a2) * (d1 * d2)) +
          ((b1 * c2) * (c1 * b2) + (b1 * c2) * (d1 * d2)) := by
          rw [NonOrderedField.right_distrib, NonOrderedField.left_distrib,
              NonOrderedField.left_distrib]
      _ = ((a1 * a2) * (d1 * d2) + (a1 * a2) * (c1 * b2)) +
          ((b1 * c2) * (c1 * b2) + (b1 * c2) * (d1 * d2)) := by
          rw [NonOrderedField.add_comm ((a1 * a2) * (c1 * b2)) ((a1 * a2) * (d1 * d2))]
      _ = ((a1 * a2) * (d1 * d2) + (b1 * c2) * (c1 * b2)) +
          ((a1 * a2) * (c1 * b2) + (b1 * c2) * (d1 * d2)) :=
          p02_add_add_add_comm _ _ _ _
  have h_lhs2 :
      (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2) =
      ((a1 * b2) * (d1 * c2) + (b1 * d2) * (c1 * a2)) +
      ((a1 * a2) * (c1 * b2) + (b1 * c2) * (d1 * d2)) := by
    calc (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2)
      _ = ((a1 * b2) * (c1 * a2) + (a1 * b2) * (d1 * c2)) +
          ((b1 * d2) * (c1 * a2) + (b1 * d2) * (d1 * c2)) := by
          rw [NonOrderedField.right_distrib, NonOrderedField.left_distrib,
              NonOrderedField.left_distrib]
      _ = ((a1 * a2) * (c1 * b2) + (a1 * b2) * (d1 * c2)) +
          ((b1 * d2) * (c1 * a2) + (b1 * c2) * (d1 * d2)) := by
          rw [h_diag1, h_diag2]
      _ = ((a1 * b2) * (d1 * c2) + (a1 * a2) * (c1 * b2)) +
          ((b1 * d2) * (c1 * a2) + (b1 * c2) * (d1 * d2)) := by
          rw [NonOrderedField.add_comm ((a1 * a2) * (c1 * b2)) ((a1 * b2) * (d1 * c2))]
      _ = ((a1 * b2) * (d1 * c2) + (b1 * d2) * (c1 * a2)) +
          ((a1 * a2) * (c1 * b2) + (b1 * c2) * (d1 * d2)) :=
          p02_add_add_add_comm _ _ _ _
  calc (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) -
       (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2)
    _ = ((a1 * a2) * (d1 * d2) + (b1 * c2) * (c1 * b2)) -
        ((a1 * b2) * (d1 * c2) + (b1 * d2) * (c1 * a2)) := by
        rw [h_lhs1, h_lhs2, p02_add_sub_add_right_eq_sub]
    _ = ((a1 * d1) * (a2 * d2) + (b1 * c1) * (b2 * c2)) -
        ((a1 * d1) * (b2 * c2) + (b1 * c1) * (a2 * d2)) := by
        rw [p02_mul_mul_mul_comm a1 a2 d1 d2,
            p02_mul_mul_mul_comm b1 c2 c1 b2, NonOrderedField.mul_comm c2 b2,
            p02_mul_mul_mul_comm a1 b2 d1 c2,
            p02_mul_mul_mul_comm b1 d2 c1 a2, NonOrderedField.mul_comm d2 a2]
    _ = ((a1 * d1) * (a2 * d2) - (a1 * d1) * (b2 * c2)) -
        ((b1 * c1) * (a2 * d2) - (b1 * c1) * (b2 * c2)) :=
        (p02_sub_sub_sub _ _ _ _).symm
    _ = (a1 * d1) * (a2 * d2 - b2 * c2) - (b1 * c1) * (a2 * d2 - b2 * c2) := by
        rw [← p02_mul_sub, ← p02_mul_sub]
    _ = (a1 * d1 - b1 * c1) * (a2 * d2 - b2 * c2) :=
        (p02_sub_mul _ _ _).symm

/-- **2×2 Cramer Existence over `NonOrderedField K`**:
    Whenever `det2x2 a b c d ≠ 0`, `x = (e * d - b * f) / det2x2 a b c d` and
    `y = (a * f - e * c) / det2x2 a b c d` satisfy `a * x + b * y = e ∧ c * x + d * y = f`. -/
theorem cramer_2x2_solution_satisfies {a b c d : K} (e f : K)
    (hdet : det2x2 a b c d ≠ 0) :
    a * ((e * d - b * f) / det2x2 a b c d) +
      b * ((a * f - e * c) / det2x2 a b c d) = e ∧
    c * ((e * d - b * f) / det2x2 a b c d) +
      d * ((a * f - e * c) / det2x2 a b c d) = f := by
  constructor
  · have h_mid1 : a * (b * f) = b * (a * f) := by
      rw [← NonOrderedField.mul_assoc a b f, NonOrderedField.mul_comm a b,
          NonOrderedField.mul_assoc b a f]
    have h_num1 : a * (e * d - b * f) + b * (a * f - e * c) = e * det2x2 a b c d := by
      unfold det2x2
      calc a * (e * d - b * f) + b * (a * f - e * c)
        _ = (a * (e * d) - a * (b * f)) + (b * (a * f) - b * (e * c)) := by
            rw [p02_mul_sub, p02_mul_sub]
        _ = (a * (e * d) - b * (a * f)) + (b * (a * f) - b * (e * c)) := by rw [h_mid1]
        _ = a * (e * d) - b * (e * c) := p02_sub_add_sub_cancel _ _ _
        _ = e * (a * d) - e * (b * c) := by
            rw [← NonOrderedField.mul_assoc a e d, NonOrderedField.mul_comm a e,
                NonOrderedField.mul_assoc e a d,
                ← NonOrderedField.mul_assoc b e c, NonOrderedField.mul_comm b e,
                NonOrderedField.mul_assoc e b c]
        _ = e * (a * d - b * c) := (p02_mul_sub e (a * d) (b * c)).symm
    calc a * ((e * d - b * f) / det2x2 a b c d) +
         b * ((a * f - e * c) / det2x2 a b c d)
      _ = (a * (e * d - b * f)) / det2x2 a b c d +
          (b * (a * f - e * c)) / det2x2 a b c d := by
          rw [p02_mul_div_assoc, p02_mul_div_assoc]
      _ = (a * (e * d - b * f) + b * (a * f - e * c)) / det2x2 a b c d :=
          div_add_div_same _ _ _
      _ = (e * det2x2 a b c d) / det2x2 a b c d := by rw [h_num1]
      _ = e := mul_div_cancel_right e hdet
  · have h_mid2 : d * (e * c) = c * (e * d) := by
      calc d * (e * c)
        _ = (d * e) * c := (NonOrderedField.mul_assoc d e c).symm
        _ = c * (e * d) := by
            rw [NonOrderedField.mul_comm d e, NonOrderedField.mul_comm (e * d) c]
    have h_num2 : c * (e * d - b * f) + d * (a * f - e * c) = f * det2x2 a b c d := by
      unfold det2x2
      calc c * (e * d - b * f) + d * (a * f - e * c)
        _ = d * (a * f - e * c) + c * (e * d - b * f) := NonOrderedField.add_comm _ _
        _ = (d * (a * f) - d * (e * c)) + (c * (e * d) - c * (b * f)) := by
            rw [p02_mul_sub, p02_mul_sub]
        _ = (d * (a * f) - c * (e * d)) + (c * (e * d) - c * (b * f)) := by rw [h_mid2]
        _ = d * (a * f) - c * (b * f) := p02_sub_add_sub_cancel _ _ _
        _ = (a * d) * f - (b * c) * f := by
            rw [← NonOrderedField.mul_assoc d a f, NonOrderedField.mul_comm d a,
                ← NonOrderedField.mul_assoc c b f, NonOrderedField.mul_comm c b]
        _ = (a * d - b * c) * f := (p02_sub_mul (a * d) (b * c) f).symm
        _ = f * (a * d - b * c) := NonOrderedField.mul_comm _ f
    calc c * ((e * d - b * f) / det2x2 a b c d) +
         d * ((a * f - e * c) / det2x2 a b c d)
      _ = (c * (e * d - b * f)) / det2x2 a b c d +
          (d * (a * f - e * c)) / det2x2 a b c d := by
          rw [p02_mul_div_assoc, p02_mul_div_assoc]
      _ = (c * (e * d - b * f) + d * (a * f - e * c)) / det2x2 a b c d :=
          div_add_div_same _ _ _
      _ = (f * det2x2 a b c d) / det2x2 a b c d := by rw [h_num2]
      _ = f := mul_div_cancel_right f hdet

/-- **2×2 Cramer Uniqueness over `NonOrderedField K`**:
    Any solution `(x, y)` of `a * x + b * y = e` and `c * x + d * y = f` with
    `det2x2 a b c d ≠ 0` must equal Cramer's quotient formulas. -/
theorem cramer_2x2_unique {a b c d x y e f : K}
    (hdet : det2x2 a b c d ≠ 0)
    (h1 : a * x + b * y = e)
    (h2 : c * x + d * y = f) :
    x = (e * d - b * f) / det2x2 a b c d ∧
    y = (a * f - e * c) / det2x2 a b c d := by
  constructor
  · apply (eq_div_iff_mul_eq hdet).mpr
    unfold det2x2
    have h_byd : (b * y) * d = b * (d * y) := by
      rw [NonOrderedField.mul_assoc b y d, NonOrderedField.mul_comm y d]
    calc (a * d - b * c) * x
      _ = (a * d) * x - (b * c) * x := p02_sub_mul (a * d) (b * c) x
      _ = (a * x) * d - b * (c * x) := by
          rw [NonOrderedField.mul_assoc a d x, NonOrderedField.mul_comm d x,
              ← NonOrderedField.mul_assoc a x d, NonOrderedField.mul_assoc b c x]
      _ = ((a * x) * d + b * (d * y)) - (b * (c * x) + b * (d * y)) :=
          (p02_add_sub_add_right_eq_sub _ _ (b * (d * y))).symm
      _ = ((a * x) * d + (b * y) * d) - (b * (c * x) + b * (d * y)) := by rw [← h_byd]
      _ = (a * x + b * y) * d - b * (c * x + d * y) := by
          rw [← NonOrderedField.right_distrib, ← NonOrderedField.left_distrib]
      _ = e * d - b * f := by rw [h1, h2]
  · apply (eq_div_iff_mul_eq hdet).mpr
    unfold det2x2
    have h_acx : a * (c * x) = (a * x) * c := by
      calc a * (c * x)
        _ = (a * c) * x := (NonOrderedField.mul_assoc a c x).symm
        _ = (c * a) * x := by rw [NonOrderedField.mul_comm a c]
        _ = c * (a * x) := NonOrderedField.mul_assoc c a x
        _ = (a * x) * c := NonOrderedField.mul_comm c (a * x)
    calc (a * d - b * c) * y
      _ = (a * d) * y - (b * c) * y := p02_sub_mul (a * d) (b * c) y
      _ = a * (d * y) - (b * y) * c := by
          rw [NonOrderedField.mul_assoc a d y,
              NonOrderedField.mul_assoc b c y, NonOrderedField.mul_comm c y,
              ← NonOrderedField.mul_assoc b y c]
      _ = (a * (d * y) + (a * x) * c) - ((b * y) * c + (a * x) * c) :=
          (p02_add_sub_add_right_eq_sub _ _ ((a * x) * c)).symm
      _ = (a * (c * x) + a * (d * y)) - ((a * x) * c + (b * y) * c) := by
          rw [NonOrderedField.add_comm ((b * y) * c) ((a * x) * c),
              ← h_acx,
              NonOrderedField.add_comm (a * (d * y)) (a * (c * x))]
      _ = a * (c * x + d * y) - (a * x + b * y) * c := by
          rw [← NonOrderedField.left_distrib, ← NonOrderedField.right_distrib]
      _ = a * f - e * c := by rw [h1, h2]

/-- **GL(2, K) Möbius Fractional Linear Composition**:
    Composing `T₁(z) = (a1 * z + b1) / (c1 * z + d1)` with `z = T₂(w) = (a2 * w + b2) / (c2 * w + d2)`
    equals `T_{A₁ A₂}(w) = ((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) / ((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2))`
    whenever the inner denominator `c2 * w + d2 ≠ 0` and outer denominator `c1 * z + d1 ≠ 0`. -/
theorem mobius_compose_numerator_denominator
    (a1 b1 c1 d1 a2 b2 c2 d2 w : K)
    (hd2 : c2 * w + d2 ≠ 0)
    (hd1 : c1 * ((a2 * w + b2) / (c2 * w + d2)) + d1 ≠ 0) :
    (a1 * ((a2 * w + b2) / (c2 * w + d2)) + b1) /
      (c1 * ((a2 * w + b2) / (c2 * w + d2)) + d1) =
    ((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) /
      ((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2)) := by
  have h_num_collapse :
      a1 * ((a2 * w + b2) / (c2 * w + d2)) + b1 =
      ((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) / (c2 * w + d2) := by
    calc a1 * ((a2 * w + b2) / (c2 * w + d2)) + b1
      _ = (a1 * (a2 * w + b2)) / (c2 * w + d2) +
          (b1 * (c2 * w + d2)) / (c2 * w + d2) := by
          rw [p02_mul_div_assoc, mul_div_cancel_right b1 hd2]
      _ = (a1 * (a2 * w + b2) + b1 * (c2 * w + d2)) / (c2 * w + d2) :=
          div_add_div_same _ _ _
      _ = ((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) / (c2 * w + d2) := by
          rw [p02_linear_comb]
  have h_den_collapse :
      c1 * ((a2 * w + b2) / (c2 * w + d2)) + d1 =
      ((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2)) / (c2 * w + d2) := by
    calc c1 * ((a2 * w + b2) / (c2 * w + d2)) + d1
      _ = (c1 * (a2 * w + b2)) / (c2 * w + d2) +
          (d1 * (c2 * w + d2)) / (c2 * w + d2) := by
          rw [p02_mul_div_assoc, mul_div_cancel_right d1 hd2]
      _ = (c1 * (a2 * w + b2) + d1 * (c2 * w + d2)) / (c2 * w + d2) :=
          div_add_div_same _ _ _
      _ = ((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2)) / (c2 * w + d2) := by
          rw [p02_linear_comb]
  have hd_comp : (c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2) ≠ 0 := by
    have h_prod :
        (c1 * ((a2 * w + b2) / (c2 * w + d2)) + d1) * (c2 * w + d2) =
        (c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2) := by
      rw [h_den_collapse, div_mul_cancel _ hd2]
    rw [← h_prod]
    exact mul_ne_zero hd1 hd2
  rw [h_num_collapse, h_den_collapse]
  calc (((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) / (c2 * w + d2)) /
         (((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2)) / (c2 * w + d2))
    _ = (((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) / (c2 * w + d2)) *
          inv (((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2)) / (c2 * w + d2)) :=
        NonOrderedField.div_def _ _
    _ = (((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) / (c2 * w + d2)) *
          ((c2 * w + d2) / ((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2))) := by
        rw [inv_div hd_comp hd2]
    _ = (((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) * (c2 * w + d2)) /
          ((c2 * w + d2) * ((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2))) :=
        div_mul_div _ _ hd2 hd_comp
    _ = ((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) /
          ((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2)) := by
        apply (div_eq_div_iff (mul_ne_zero hd2 hd_comp) hd_comp).mpr
        calc (((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) * (c2 * w + d2)) *
               ((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2))
          _ = ((a1 * a2 + b1 * c2) * w + (a1 * b2 + b1 * d2)) *
               ((c2 * w + d2) * ((c1 * a2 + d1 * c2) * w + (c1 * b2 + d1 * d2))) :=
              NonOrderedField.mul_assoc _ _ _

end DivLinAlg

end NonOrderedField


/-! ### Source Segment: `part03_nonordered_cohomology.lean` -/

/-! ### Part 3: Order-Free Finite Fubini Summation & Discrete Graph Cohomology over `[NonOrderedField K]` -/

section M175NonOrderedGraphCohomology

private theorem p03_sub_eq_add_neg {K : Type u} [NonOrderedField K] (a b : K) :
    a - b = a + (-b) :=
  NonOrderedField.sub_def a b

private theorem p03_add_assoc {K : Type u} [NonOrderedField K] (a b c : K) :
    (a + b) + c = a + (b + c) :=
  NonOrderedField.add_assoc a b c

private theorem p03_add_comm {K : Type u} [NonOrderedField K] (a b : K) :
    a + b = b + a :=
  NonOrderedField.add_comm a b

private theorem p03_zero_add {K : Type u} [NonOrderedField K] (a : K) :
    0 + a = a :=
  NonOrderedField.zero_add a

private theorem p03_add_zero {K : Type u} [NonOrderedField K] (a : K) :
    a + 0 = a :=
  NonOrderedField.add_zero a

private theorem p03_neg_add_cancel {K : Type u} [NonOrderedField K] (a : K) :
    (-a) + a = 0 :=
  NonOrderedField.neg_add_cancel a

private theorem p03_add_neg_cancel {K : Type u} [NonOrderedField K] (a : K) :
    a + (-a) = 0 :=
  NonOrderedField.add_neg_cancel a

private theorem p03_mul_comm {K : Type u} [NonOrderedField K] (a b : K) :
    a * b = b * a :=
  NonOrderedField.mul_comm a b

private theorem p03_mul_add {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b + c) = a * b + a * c :=
  NonOrderedField.left_distrib a b c

private theorem p03_add_mul {K : Type u} [NonOrderedField K] (a b c : K) :
    (a + b) * c = a * c + b * c :=
  NonOrderedField.right_distrib a b c

private theorem p03_add_left_cancel {K : Type u} [NonOrderedField K] {a b c : K}
    (h : a + b = a + c) : b = c :=
  calc b
    _ = 0 + b := (p03_zero_add b).symm
    _ = ((-a) + a) + b := by rw [p03_neg_add_cancel a]
    _ = (-a) + (a + b) := p03_add_assoc (-a) a b
    _ = (-a) + (a + c) := by rw [h]
    _ = ((-a) + a) + c := (p03_add_assoc (-a) a c).symm
    _ = 0 + c := by rw [p03_neg_add_cancel a]
    _ = c := p03_zero_add c

private theorem p03_eq_neg_of_add_eq_zero {K : Type u} [NonOrderedField K] {a b : K}
    (h : a + b = 0) : b = -a := by
  apply p03_add_left_cancel (a := a)
  rw [h, p03_add_neg_cancel a]

private theorem p03_neg_zero {K : Type u} [NonOrderedField K] : -(0 : K) = 0 :=
  (p03_eq_neg_of_add_eq_zero (p03_zero_add (0 : K))).symm

private theorem p03_neg_neg {K : Type u} [NonOrderedField K] (a : K) : -(-a) = a :=
  (p03_eq_neg_of_add_eq_zero (p03_neg_add_cancel a)).symm

private theorem p03_eq_zero_of_neg_eq_zero {K : Type u} [NonOrderedField K] {a : K}
    (h : -a = 0) : a = 0 := by
  calc a
    _ = -(-a) := (p03_neg_neg a).symm
    _ = -(0 : K) := by rw [h]
    _ = 0 := p03_neg_zero

private theorem p03_sub_zero {K : Type u} [NonOrderedField K] (a : K) : a - 0 = a := by
  rw [p03_sub_eq_add_neg, p03_neg_zero, p03_add_zero]

private theorem p03_sub_self {K : Type u} [NonOrderedField K] (a : K) : a - a = 0 := by
  rw [p03_sub_eq_add_neg, p03_add_neg_cancel]

private theorem p03_add_add_add_comm {K : Type u} [NonOrderedField K] (a b c d : K) :
    (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d)
    _ = a + (b + (c + d)) := p03_add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← p03_add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [p03_add_comm b c]
    _ = a + (c + (b + d)) := by rw [p03_add_assoc c b d]
    _ = (a + c) + (b + d) := (p03_add_assoc a c (b + d)).symm

private theorem p03_neg_add {K : Type u} [NonOrderedField K] (a b : K) :
    -(a + b) = (-a) + (-b) := by
  apply Eq.symm
  apply p03_eq_neg_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
    _ = (a + (-a)) + (b + (-b)) := p03_add_add_add_comm a b (-a) (-b)
    _ = 0 + 0 := by rw [p03_add_neg_cancel a, p03_add_neg_cancel b]
    _ = 0 := p03_add_zero 0

private theorem p03_sub_add_sub_comm {K : Type u} [NonOrderedField K] (a b c d : K) :
    (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [p03_sub_eq_add_neg a b, p03_sub_eq_add_neg c d, p03_add_add_add_comm,
      ← p03_neg_add, ← p03_sub_eq_add_neg]

private theorem p03_sub_add_cancel {K : Type u} [NonOrderedField K] (a b : K) :
    (a - b) + b = a := by
  rw [p03_sub_eq_add_neg, p03_add_assoc, p03_neg_add_cancel, p03_add_zero]

private theorem p03_mul_zero {K : Type u} [NonOrderedField K] (a : K) : a * 0 = 0 := by
  apply p03_add_left_cancel (a := a * 0)
  calc a * 0 + a * 0
    _ = a * (0 + 0) := (p03_mul_add a 0 0).symm
    _ = a * 0 := by rw [p03_zero_add]
    _ = a * 0 + 0 := (p03_add_zero (a * 0)).symm

private theorem p03_zero_mul {K : Type u} [NonOrderedField K] (a : K) : 0 * a = 0 := by
  rw [p03_mul_comm, p03_mul_zero]

private theorem p03_mul_neg {K : Type u} [NonOrderedField K] (a b : K) :
    a * (-b) = -(a * b) := by
  apply p03_eq_neg_of_add_eq_zero
  rw [← p03_mul_add, p03_add_neg_cancel, p03_mul_zero]

private theorem p03_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  rw [p03_mul_comm (-a) b, p03_mul_neg, p03_mul_comm b a]

private theorem p03_mul_sub {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [p03_sub_eq_add_neg, p03_mul_add, p03_mul_neg, ← p03_sub_eq_add_neg]

private theorem p03_sub_mul {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) * c = a * c - b * c := by
  rw [p03_sub_eq_add_neg, p03_add_mul, p03_neg_mul, ← p03_sub_eq_add_neg]

private theorem p03_mul_ite_zero {K : Type u} [NonOrderedField K]
    (p : Prop) [inst : Decidable p] (c x : K) :
    c * (if p then x else 0) = if p then c * x else 0 := by
  cases inst with
  | isFalse _ => exact p03_mul_zero c
  | isTrue _  => rfl

private theorem p03_ite_add_ite {K : Type u} [NonOrderedField K]
    (p : Prop) [inst : Decidable p] (x y : K) :
    (if p then x else 0) + (if p then y else 0) = if p then x + y else 0 := by
  cases inst with
  | isFalse _ => exact p03_add_zero 0
  | isTrue _  => rfl

/-- Constructive order-free finite summation `∑_{i < n} f(i)` over any `[NonOrderedField K]`. -/
def m175_nof_finSum {K : Type u} [NonOrderedField K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n)

/-- Constructive bilinear pairing `⟨u, v⟩ = ∑_{k < n} u_k v_k` over any `[NonOrderedField K]`. -/
def m175_nof_dot {K : Type u} [NonOrderedField K] {n : Nat} (u v : Fin n → K) : K :=
  m175_nof_finSum n (fun k => u k * v k)

/-- Discrete graph boundary / divergence operator `(∂₁ i)(v)` over any `[NonOrderedField K]`. -/
def m175_nof_divergence {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → K) (v : Fin V) : K :=
  m175_nof_finSum E (fun e =>
    (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0))

/-- Discrete graph coboundary / potential-difference operator `(d⁰ phi)(e) = phi(src e) - phi(dst e)`
    over any `[NonOrderedField K]`. -/
def m175_nof_coboundary {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → K) (e : Fin E) : K :=
  phi (G.src e) - phi (G.dst e)

/-- Pointwise congruence of finite sums over `[NonOrderedField K]` (zero `funext` / `Quot.sound`). -/
theorem m175_nof_finSum_congr {K : Type u} [NonOrderedField K] {n : Nat} {f g : Fin n → K}
    (h : ∀ i, f i = g i) :
    m175_nof_finSum n f = m175_nof_finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n) =
         m175_nof_finSum n (fun i => g (castSuccFin i)) + g (lastFin n)
    rw [ih (fun i => h (castSuccFin i)), h (lastFin n)]

/-- Finite sum of identically zero terms vanishes over `[NonOrderedField K]`. -/
theorem m175_nof_finSum_zero {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat), m175_nof_finSum n (fun _ => (0 : K)) = 0
  | 0 => rfl
  | n + 1 => by
    show m175_nof_finSum n (fun _ => (0 : K)) + 0 = 0
    rw [m175_nof_finSum_zero n, p03_add_zero]

/-- Additivity of `m175_nof_finSum` over `[NonOrderedField K]`. -/
theorem m175_nof_finSum_add {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat) (f g : Fin n → K),
      m175_nof_finSum n (fun i => f i + g i) = m175_nof_finSum n f + m175_nof_finSum n g
  | 0, _, _ => (p03_add_zero (0 : K)).symm
  | n + 1, f, g => by
    show m175_nof_finSum n (fun i => f (castSuccFin i) + g (castSuccFin i)) +
           (f (lastFin n) + g (lastFin n)) =
         (m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) +
         (m175_nof_finSum n (fun i => g (castSuccFin i)) + g (lastFin n))
    rw [m175_nof_finSum_add n]
    exact p03_add_add_add_comm _ _ _ _

/-- Negation commutes with `m175_nof_finSum` over `[NonOrderedField K]`. -/
theorem m175_nof_finSum_neg {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat) (f : Fin n → K),
      m175_nof_finSum n (fun i => -(f i)) = -(m175_nof_finSum n f)
  | 0, _ => (p03_neg_zero (K := K)).symm
  | n + 1, f => by
    show m175_nof_finSum n (fun i => -(f (castSuccFin i))) + (-(f (lastFin n))) =
         -(m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n))
    rw [m175_nof_finSum_neg n]
    exact (p03_neg_add _ _).symm

/-- Subtraction commutes with `m175_nof_finSum` over `[NonOrderedField K]`. -/
theorem m175_nof_finSum_sub {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat) (f g : Fin n → K),
      m175_nof_finSum n (fun i => f i - g i) = m175_nof_finSum n f - m175_nof_finSum n g
  | 0, _, _ => (p03_sub_zero (0 : K)).symm
  | n + 1, f, g => by
    show m175_nof_finSum n (fun i => f (castSuccFin i) - g (castSuccFin i)) +
           (f (lastFin n) - g (lastFin n)) =
         (m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) -
         (m175_nof_finSum n (fun i => g (castSuccFin i)) + g (lastFin n))
    rw [m175_nof_finSum_sub n]
    exact p03_sub_add_sub_comm _ _ _ _

/-- Left scalar multiplication distributes into `m175_nof_finSum` over `[NonOrderedField K]`. -/
theorem m175_nof_mul_finSum {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat) (c : K) (f : Fin n → K),
      c * m175_nof_finSum n f = m175_nof_finSum n (fun i => c * f i)
  | 0, c, _ => p03_mul_zero c
  | n + 1, c, f => by
    show c * (m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) =
         m175_nof_finSum n (fun i => c * f (castSuccFin i)) + c * f (lastFin n)
    rw [p03_mul_add, m175_nof_mul_finSum n]

/-- Right scalar multiplication distributes into `m175_nof_finSum` over `[NonOrderedField K]`. -/
theorem m175_nof_finSum_mul {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat) (f : Fin n → K) (c : K),
      m175_nof_finSum n f * c = m175_nof_finSum n (fun i => f i * c)
  | 0, _, c => p03_zero_mul c
  | n + 1, f, c => by
    show (m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c =
         m175_nof_finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c
    rw [p03_add_mul, m175_nof_finSum_mul n]

/-- **Order-Free Discrete Fubini Theorem (`m175_nof_finSum_comm`)**:
    Double finite sums commute identically over any `[NonOrderedField K]`. -/
theorem m175_nof_finSum_comm {K : Type u} [NonOrderedField K] :
    ∀ (n m : Nat) (f : Fin n → Fin m → K),
      m175_nof_finSum n (fun i => m175_nof_finSum m (fun j => f i j)) =
      m175_nof_finSum m (fun j => m175_nof_finSum n (fun i => f i j))
  | 0, m, _ => (m175_nof_finSum_zero (K := K) m).symm
  | n + 1, m, f => by
    show m175_nof_finSum n (fun i => m175_nof_finSum m (fun j => f (castSuccFin i) j)) +
           m175_nof_finSum m (fun j => f (lastFin n) j) =
         m175_nof_finSum m (fun j =>
           m175_nof_finSum n (fun i => f (castSuccFin i) j) + f (lastFin n) j)
    rw [m175_nof_finSum_comm n m (fun i j => f (castSuccFin i) j)]
    exact (m175_nof_finSum_add m _ _).symm

/-- **Order-Free Kronecker Delta Collapse (`m175_nof_finSum_ite_eq`)**:
    Summing a Kronecker-delta indicator over `Fin n` extracts `g v0` over any `[NonOrderedField K]`
    using constructive `Fin` decidable equality (`0 Classical.choice`, `0 propext`). -/
theorem m175_nof_finSum_ite_eq {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat) (v0 : Fin n) (g : Fin n → K),
      m175_nof_finSum n (fun v => if v0 = v then g v else 0) = g v0
  | 0, v0, _ => False.elim (not_lt_zero v0.isLt)
  | n + 1, v0, g => by
    show m175_nof_finSum n (fun i => if v0 = castSuccFin i then g (castSuccFin i) else 0) +
           (if v0 = lastFin n then g (lastFin n) else 0) = g v0
    cases lt_or_eq_of_lt_succ v0.isLt with
    | inl hlt =>
      let w : Fin n := ⟨v0.val, hlt⟩
      have hw : v0 = castSuccFin w := fin_eq_of_val_eq rfl
      have hne : v0 ≠ lastFin n := fun heq => nat_ne_of_lt hlt (congrArg Fin.val heq)
      have hsum :
          m175_nof_finSum n (fun i => if v0 = castSuccFin i then g (castSuccFin i) else 0) =
          m175_nof_finSum n (fun i => if w = i then g (castSuccFin i) else 0) := by
        apply m175_nof_finSum_congr
        intro i
        cases (inferInstance : Decidable (w = i)) with
        | isTrue hwi =>
          rw [if_pos (hw.trans (congrArg castSuccFin hwi)), if_pos hwi]
        | isFalse hwi =>
          have h1 : v0 ≠ castSuccFin i := by
            intro hc
            have hval : w.val = i.val := congrArg (Fin.val (n := n + 1)) (hw.symm.trans hc)
            exact hwi (fin_eq_of_val_eq hval)
          rw [if_neg h1, if_neg hwi]
      rw [hsum, if_neg hne, p03_add_zero, m175_nof_finSum_ite_eq n w, ← hw]
    | inr heq_val =>
      have hlast : v0 = lastFin n := fin_eq_of_val_eq heq_val
      have hzero :
          m175_nof_finSum n (fun i => if v0 = castSuccFin i then g (castSuccFin i) else 0) =
          m175_nof_finSum n (fun _ => (0 : K)) := by
        apply m175_nof_finSum_congr
        intro i
        have hne_i : v0 ≠ castSuccFin i := fun hi =>
          nat_ne_of_lt i.isLt (heq_val.symm.trans (congrArg Fin.val hi)).symm
        exact if_neg hne_i
      rw [hzero, m175_nof_finSum_zero, p03_zero_add, if_pos hlast, ← hlast]

/-- Symmetry of the bilinear pairing `m175_nof_dot` over commutative `[NonOrderedField K]`. -/
theorem m175_nof_dot_comm {K : Type u} [NonOrderedField K] {n : Nat} (u v : Fin n → K) :
    m175_nof_dot u v = m175_nof_dot v u :=
  m175_nof_finSum_congr (fun k => p03_mul_comm (u k) (v k))

/-- Left additivity of `m175_nof_dot` over `[NonOrderedField K]`. -/
theorem m175_nof_dot_add_left {K : Type u} [NonOrderedField K] {n : Nat} (u w v : Fin n → K) :
    m175_nof_dot (fun k => u k + w k) v = m175_nof_dot u v + m175_nof_dot w v := by
  unfold m175_nof_dot
  calc m175_nof_finSum n (fun k => (u k + w k) * v k)
    _ = m175_nof_finSum n (fun k => u k * v k + w k * v k) :=
        m175_nof_finSum_congr (fun k => p03_add_mul _ _ _)
    _ = m175_nof_finSum n (fun k => u k * v k) + m175_nof_finSum n (fun k => w k * v k) :=
        m175_nof_finSum_add n _ _

/-- Right additivity of `m175_nof_dot` over `[NonOrderedField K]`. -/
theorem m175_nof_dot_add_right {K : Type u} [NonOrderedField K] {n : Nat} (u v w : Fin n → K) :
    m175_nof_dot u (fun k => v k + w k) = m175_nof_dot u v + m175_nof_dot u w := by
  unfold m175_nof_dot
  calc m175_nof_finSum n (fun k => u k * (v k + w k))
    _ = m175_nof_finSum n (fun k => u k * v k + u k * w k) :=
        m175_nof_finSum_congr (fun k => p03_mul_add _ _ _)
    _ = m175_nof_finSum n (fun k => u k * v k) + m175_nof_finSum n (fun k => u k * w k) :=
        m175_nof_finSum_add n _ _

/-- Left subtraction linearity of `m175_nof_dot` over `[NonOrderedField K]`. -/
theorem m175_nof_dot_sub_left {K : Type u} [NonOrderedField K] {n : Nat} (u w v : Fin n → K) :
    m175_nof_dot (fun k => u k - w k) v = m175_nof_dot u v - m175_nof_dot w v := by
  unfold m175_nof_dot
  calc m175_nof_finSum n (fun k => (u k - w k) * v k)
    _ = m175_nof_finSum n (fun k => u k * v k - w k * v k) :=
        m175_nof_finSum_congr (fun k => p03_sub_mul _ _ _)
    _ = m175_nof_finSum n (fun k => u k * v k) - m175_nof_finSum n (fun k => w k * v k) :=
        m175_nof_finSum_sub n _ _

/-- Pairing against an identically zero vector vanishes over `[NonOrderedField K]`. -/
theorem m175_nof_dot_zero_right {K : Type u} [NonOrderedField K] {n : Nat} (u v : Fin n → K)
    (hv : ∀ k, v k = 0) :
    m175_nof_dot u v = 0 := by
  unfold m175_nof_dot
  calc m175_nof_finSum n (fun k => u k * v k)
    _ = m175_nof_finSum n (fun _ => (0 : K)) :=
        m175_nof_finSum_congr (fun k => by rw [hv k, p03_mul_zero])
    _ = 0 := m175_nof_finSum_zero n

/-- Linearity of discrete divergence under edge-flow superposition over `[NonOrderedField K]`. -/
theorem m175_nof_divergence_add {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (i1 i2 : Fin E → K) (v : Fin V) :
    m175_nof_divergence G (fun e => i1 e + i2 e) v =
      m175_nof_divergence G i1 v + m175_nof_divergence G i2 v := by
  unfold m175_nof_divergence
  calc m175_nof_finSum E (fun e =>
          (if G.src e = v then i1 e + i2 e else 0) -
          (if G.dst e = v then i1 e + i2 e else 0))
    _ = m175_nof_finSum E (fun e =>
          ((if G.src e = v then i1 e else 0) - (if G.dst e = v then i1 e else 0)) +
          ((if G.src e = v then i2 e else 0) - (if G.dst e = v then i2 e else 0))) := by
        apply m175_nof_finSum_congr
        intro e
        rw [p03_sub_add_sub_comm, p03_ite_add_ite, p03_ite_add_ite]
    _ = m175_nof_finSum E (fun e =>
          (if G.src e = v then i1 e else 0) - (if G.dst e = v then i1 e else 0)) +
        m175_nof_finSum E (fun e =>
          (if G.src e = v then i2 e else 0) - (if G.dst e = v then i2 e else 0)) :=
        m175_nof_finSum_add E _ _

/-- Potential gauge invariance: constant node potential lies in `ker(d⁰)` over `[NonOrderedField K]`. -/
theorem m175_nof_coboundary_const_zero {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (c : K) (e : Fin E) :
    m175_nof_coboundary G (fun _ => c) e = 0 :=
  p03_sub_self c

/-- **Order-Free Global Divergence Cancellation (`∑_v (∂₁ i)(v) = 0`)**:
    Every directed edge exits one source vertex and enters one destination vertex, so the sum
    of divergences across all vertices vanishes over any `[NonOrderedField K]`. -/
theorem m175_nof_finSum_divergence_zero {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → K) :
    m175_nof_finSum V (m175_nof_divergence G i) = 0 := by
  unfold m175_nof_divergence
  calc m175_nof_finSum V (fun v => m175_nof_finSum E (fun e =>
          (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0)))
    _ = m175_nof_finSum E (fun e => m175_nof_finSum V (fun v =>
          (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0))) :=
        m175_nof_finSum_comm V E _
    _ = m175_nof_finSum E (fun _ => (0 : K)) := by
        apply m175_nof_finSum_congr
        intro e
        rw [m175_nof_finSum_sub, m175_nof_finSum_ite_eq V (G.src e),
            m175_nof_finSum_ite_eq V (G.dst e), p03_sub_self]
    _ = 0 := m175_nof_finSum_zero E

/-- **Order-Free Emergent Global Charge Conservation**:
    From local nodal inflow continuity (`dq_node v = - divergence G i v`) over any `[NonOrderedField K]`
    (including complex phasor charge-rate amplitudes `j ω Q_v` in `ComplexExt F`), total network
    charge rate vanishes identically. -/
theorem m175_nof_emergent_global_charge_conservation {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → K) (dq_node : Fin V → K)
    (h_local_continuity : ∀ v : Fin V, dq_node v = -(m175_nof_divergence G i v)) :
    m175_nof_finSum V dq_node = 0 := by
  calc m175_nof_finSum V dq_node
    _ = m175_nof_finSum V (fun v => -(m175_nof_divergence G i v)) :=
        m175_nof_finSum_congr h_local_continuity
    _ = -(m175_nof_finSum V (m175_nof_divergence G i)) :=
        m175_nof_finSum_neg V _
    _ = 0 := by rw [m175_nof_finSum_divergence_zero, p03_neg_zero]

/-- **Order-Free Emergent KCL**:
    Local continuity combined with nodal Gauss neutrality (`dq_node v = 0`) forces
    `m175_nof_divergence G i v = 0` at every vertex over any `[NonOrderedField K]`. -/
theorem m175_nof_emergent_kcl {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → K) (dq_node : Fin V → K)
    (h_local_continuity : ∀ v : Fin V, dq_node v = -(m175_nof_divergence G i v))
    (h_gauss_neutrality : ∀ v : Fin V, dq_node v = 0) :
    ∀ v : Fin V, m175_nof_divergence G i v = 0 :=
  fun v => p03_eq_zero_of_neg_eq_zero ((h_local_continuity v).symm.trans (h_gauss_neutrality v))

/-- **Order-Free Discrete Green-Gauss Adjoint Identity (`⟨d⁰ phi, i⟩_E = ⟨phi, ∂₁ i⟩_V`)**:
    Proved purely via `m175_nof_finSum_comm` and `m175_nof_finSum_ite_eq` over any `[NonOrderedField K]`,
    with zero order relation and zero postulated circuit axioms. -/
theorem m175_nof_discrete_green_gauss {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → K) (i : Fin E → K) :
    m175_nof_dot (m175_nof_coboundary G phi) i = m175_nof_dot phi (m175_nof_divergence G i) := by
  apply Eq.symm
  calc m175_nof_dot phi (m175_nof_divergence G i)
    _ = m175_nof_finSum V (fun v => m175_nof_finSum E (fun e =>
          (if G.src e = v then phi v * i e else 0) -
          (if G.dst e = v then phi v * i e else 0))) := by
        apply m175_nof_finSum_congr
        intro v
        calc phi v * m175_nof_divergence G i v
          _ = m175_nof_finSum E (fun e =>
                phi v * ((if G.src e = v then i e else 0) -
                         (if G.dst e = v then i e else 0))) :=
              m175_nof_mul_finSum E (phi v) _
          _ = m175_nof_finSum E (fun e =>
                (if G.src e = v then phi v * i e else 0) -
                (if G.dst e = v then phi v * i e else 0)) :=
              m175_nof_finSum_congr (fun e => by
                rw [p03_mul_sub, p03_mul_ite_zero, p03_mul_ite_zero])
    _ = m175_nof_finSum E (fun e => m175_nof_finSum V (fun v =>
          (if G.src e = v then phi v * i e else 0) -
          (if G.dst e = v then phi v * i e else 0))) :=
        m175_nof_finSum_comm V E _
    _ = m175_nof_dot (m175_nof_coboundary G phi) i := by
        apply m175_nof_finSum_congr
        intro e
        rw [m175_nof_finSum_sub, m175_nof_finSum_ite_eq V (G.src e),
            m175_nof_finSum_ite_eq V (G.dst e), ← p03_sub_mul]
        rfl

/-- **Order-Free Emergent Faraday-Tellegen Identity**:
    For any divergence-free 1-chain `i` (`∂₁ i = 0`) and Faraday edge decomposition
    `v = d⁰ phi - dPhi` over `[NonOrderedField K]`, `⟨v, i⟩ + ⟨dPhi, i⟩ = 0`. -/
theorem m175_nof_emergent_faraday_tellegen {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → K) (v dPhi i : Fin E → K)
    (h_div : ∀ w : Fin V, m175_nof_divergence G i w = 0)
    (h_faraday : ∀ e : Fin E, v e = m175_nof_coboundary G phi e - dPhi e) :
    m175_nof_dot v i + m175_nof_dot dPhi i = 0 := by
  have hv : m175_nof_dot v i = m175_nof_dot (fun e => m175_nof_coboundary G phi e - dPhi e) i :=
    m175_nof_finSum_congr (fun e => by rw [h_faraday e])
  calc m175_nof_dot v i + m175_nof_dot dPhi i
    _ = (m175_nof_dot (m175_nof_coboundary G phi) i - m175_nof_dot dPhi i) + m175_nof_dot dPhi i := by
        rw [hv, m175_nof_dot_sub_left]
    _ = m175_nof_dot (m175_nof_coboundary G phi) i := p03_sub_add_cancel _ _
    _ = m175_nof_dot phi (m175_nof_divergence G i) := m175_nof_discrete_green_gauss G phi i
    _ = 0 := m175_nof_dot_zero_right phi (m175_nof_divergence G i) h_div

/-- **Order-Free Emergent Faraday Cycle Law**:
    Around any closed 1-cycle `c` (`∂₁ c = 0`) over `[NonOrderedField K]` (including AC phasor
    magnetic-flux linkage `j ω Φ` in `ComplexExt F`), `⟨v, c⟩ = -⟨dPhi, c⟩`. -/
theorem m175_nof_emergent_faraday_loop_law {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → K) (v dPhi c : Fin E → K)
    (h_cycle : ∀ w : Fin V, m175_nof_divergence G c w = 0)
    (h_faraday : ∀ e : Fin E, v e = m175_nof_coboundary G phi e - dPhi e) :
    m175_nof_dot v c = -(m175_nof_dot dPhi c) := by
  have h := m175_nof_emergent_faraday_tellegen G phi v dPhi c h_cycle h_faraday
  rw [p03_add_comm] at h
  exact p03_eq_neg_of_add_eq_zero h

/-- **Order-Free Pure KVL Tellegen Orthogonality**:
    Whenever `∂₁ i = 0` and `v = d⁰ phi` (zero non-exact inductive magnetic flux linkage `dPhi = 0`),
    `⟨v, i⟩ = 0` holds over ANY `[NonOrderedField K]` — including conjugated or unconjugated
    complex phasors `i, i* ∈ ComplexExt F`! -/
theorem m175_nof_pure_kvl_tellegen_orthogonality {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → K) (v i : Fin E → K)
    (h_div : ∀ w : Fin V, m175_nof_divergence G i w = 0)
    (h_kvl : ∀ e : Fin E, v e = m175_nof_coboundary G phi e) :
    m175_nof_dot v i = 0 := by
  calc m175_nof_dot v i
    _ = m175_nof_dot (m175_nof_coboundary G phi) i :=
        m175_nof_finSum_congr (fun e => by rw [h_kvl e])
    _ = m175_nof_dot phi (m175_nof_divergence G i) :=
        m175_nof_discrete_green_gauss G phi i
    _ = 0 := m175_nof_dot_zero_right phi (m175_nof_divergence G i) h_div

/-- Exact conservativity bridge: over any `[OrderedField F]` equipped with its forgetful
    `OrderedField.toNonOrderedField` instance, `m175_nof_finSum` agrees identically with `finSum`. -/
theorem m175_nof_finSum_eq_ordered_finSum {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f : Fin n → F), m175_nof_finSum n f = finSum n f
  | 0, _ => rfl
  | n + 1, f => by
    show m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n) =
         finSum n (fun i => f (castSuccFin i)) + f (lastFin n)
    rw [m175_nof_finSum_eq_ordered_finSum n]

/-- Exact conservativity bridge for bilinear pairing `m175_nof_dot` vs `dot` over `[OrderedField F]`. -/
theorem m175_nof_dot_eq_ordered_dot {F : Type u} [OrderedField F] {n : Nat} (u v : Fin n → F) :
    m175_nof_dot u v = dot u v :=
  m175_nof_finSum_eq_ordered_finSum n (fun k => u k * v k)

/-- Exact conservativity bridge for discrete divergence over `[OrderedField F]`. -/
theorem m175_nof_divergence_eq_ordered_divergence {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (v : Fin V) :
    m175_nof_divergence G i v = divergence G i v :=
  m175_nof_finSum_eq_ordered_finSum E _

/-- Exact conservativity bridge for discrete coboundary over `[OrderedField F]`. -/
theorem m175_nof_coboundary_eq_ordered_coboundary {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (e : Fin E) :
    m175_nof_coboundary G phi e = coboundary G phi e :=
  rfl

end M175NonOrderedGraphCohomology


/-! ### Source Segment: `part04_complex_ring_conj.lean` -/

/-! ### Part 4: `ComplexExt F` Commutative Ring Laws, Imaginary Unit Powers (`I² = -1`), `ofReal` Embedding & `conj` Involutive Ring Automorphism -/

namespace ComplexExt

variable {F : Type u} [OrderedField F]

/-! #### Local Base-Field Algebraic Helpers -/

private theorem p04_re_mul_assoc (a b c d e f : F) :
    (a * c - b * d) * e - (a * d + b * c) * f =
    a * (c * e - d * f) - b * (c * f + d * e) := by
  calc (a * c - b * d) * e - (a * d + b * c) * f
    _ = ((a * c) * e - (b * d) * e) - ((a * d) * f + (b * c) * f) := by
        rw [_root_.AxiomaticCircuits.sub_mul, _root_.AxiomaticCircuits.add_mul]
    _ = ((a * c) * e + (-((b * d) * e))) + ((-((a * d) * f)) + (-((b * c) * f))) := by
        rw [_root_.AxiomaticCircuits.sub_eq_add_neg,
            _root_.AxiomaticCircuits.sub_eq_add_neg ((a * c) * e) ((b * d) * e),
            _root_.AxiomaticCircuits.neg_add]
    _ = ((a * c) * e + (-((a * d) * f))) + ((-((b * d) * e)) + (-((b * c) * f))) :=
        _root_.AxiomaticCircuits.add_add_add_comm _ _ _ _
    _ = ((a * c) * e + (-((a * d) * f))) + ((-((b * c) * f)) + (-((b * d) * e))) := by
        rw [_root_.AxiomaticCircuits.add_comm (-((b * d) * e)) (-((b * c) * f))]
    _ = (a * (c * e) + (-(a * (d * f)))) + ((-(b * (c * f))) + (-(b * (d * e)))) := by
        rw [_root_.AxiomaticCircuits.mul_assoc a c e,
            _root_.AxiomaticCircuits.mul_assoc a d f,
            _root_.AxiomaticCircuits.mul_assoc b c f,
            _root_.AxiomaticCircuits.mul_assoc b d e]
    _ = (a * (c * e) - a * (d * f)) - (b * (c * f) + b * (d * e)) := by
        rw [← _root_.AxiomaticCircuits.neg_add,
            ← _root_.AxiomaticCircuits.sub_eq_add_neg (a * (c * e)) (a * (d * f)),
            ← _root_.AxiomaticCircuits.sub_eq_add_neg]
    _ = a * (c * e - d * f) - b * (c * f + d * e) := by
        rw [← _root_.AxiomaticCircuits.mul_sub, ← _root_.AxiomaticCircuits.mul_add]

private theorem p04_im_mul_assoc (a b c d e f : F) :
    (a * c - b * d) * f + (a * d + b * c) * e =
    a * (c * f + d * e) + b * (c * e - d * f) := by
  calc (a * c - b * d) * f + (a * d + b * c) * e
    _ = ((a * c) * f + (-((b * d) * f))) + ((a * d) * e + (b * c) * e) := by
        rw [_root_.AxiomaticCircuits.sub_mul, _root_.AxiomaticCircuits.add_mul,
            _root_.AxiomaticCircuits.sub_eq_add_neg]
    _ = ((a * c) * f + (a * d) * e) + ((-((b * d) * f)) + (b * c) * e) :=
        _root_.AxiomaticCircuits.add_add_add_comm _ _ _ _
    _ = ((a * c) * f + (a * d) * e) + ((b * c) * e - (b * d) * f) := by
        rw [_root_.AxiomaticCircuits.add_comm (-((b * d) * f)) ((b * c) * e),
            ← _root_.AxiomaticCircuits.sub_eq_add_neg]
    _ = (a * (c * f) + a * (d * e)) + (b * (c * e) - b * (d * f)) := by
        rw [_root_.AxiomaticCircuits.mul_assoc a c f,
            _root_.AxiomaticCircuits.mul_assoc a d e,
            _root_.AxiomaticCircuits.mul_assoc b c e,
            _root_.AxiomaticCircuits.mul_assoc b d f]
    _ = a * (c * f + d * e) + b * (c * e - d * f) := by
        rw [← _root_.AxiomaticCircuits.mul_add, ← _root_.AxiomaticCircuits.mul_sub]

/-! #### Component Projections -/

theorem re_add (z w : ComplexExt F) : (z + w).re = z.re + w.re := rfl

theorem im_add (z w : ComplexExt F) : (z + w).im = z.im + w.im := rfl

theorem re_neg (z : ComplexExt F) : (-z).re = -z.re := rfl

theorem im_neg (z : ComplexExt F) : (-z).im = -z.im := rfl

theorem re_sub (z w : ComplexExt F) : (z - w).re = z.re - w.re := rfl

theorem im_sub (z w : ComplexExt F) : (z - w).im = z.im - w.im := rfl

theorem re_mul (z w : ComplexExt F) : (z * w).re = z.re * w.re - z.im * w.im := rfl

theorem im_mul (z w : ComplexExt F) : (z * w).im = z.re * w.im + z.im * w.re := rfl

theorem re_smul (c : F) (z : ComplexExt F) : (smul c z).re = c * z.re := rfl

theorem im_smul (c : F) (z : ComplexExt F) : (smul c z).im = c * z.im := rfl

/-! #### Commutative Ring Axioms on `ComplexExt F` -/

theorem sub_def (z w : ComplexExt F) : z - w = z + (-w) :=
  ext (_root_.AxiomaticCircuits.sub_eq_add_neg z.re w.re)
      (_root_.AxiomaticCircuits.sub_eq_add_neg z.im w.im)

theorem add_assoc (z w u : ComplexExt F) : (z + w) + u = z + (w + u) :=
  ext (_root_.AxiomaticCircuits.add_assoc z.re w.re u.re)
      (_root_.AxiomaticCircuits.add_assoc z.im w.im u.im)

theorem add_comm (z w : ComplexExt F) : z + w = w + z :=
  ext (_root_.AxiomaticCircuits.add_comm z.re w.re)
      (_root_.AxiomaticCircuits.add_comm z.im w.im)

theorem zero_add (z : ComplexExt F) : zero + z = z :=
  ext (_root_.AxiomaticCircuits.zero_add z.re)
      (_root_.AxiomaticCircuits.zero_add z.im)

theorem add_zero (z : ComplexExt F) : z + zero = z :=
  ext (_root_.AxiomaticCircuits.add_zero z.re)
      (_root_.AxiomaticCircuits.add_zero z.im)

theorem neg_add_cancel (z : ComplexExt F) : (-z) + z = zero :=
  ext (_root_.AxiomaticCircuits.neg_add_cancel z.re)
      (_root_.AxiomaticCircuits.neg_add_cancel z.im)

theorem add_neg_cancel (z : ComplexExt F) : z + (-z) = zero :=
  ext (_root_.AxiomaticCircuits.add_neg_cancel z.re)
      (_root_.AxiomaticCircuits.add_neg_cancel z.im)

theorem mul_assoc (z w u : ComplexExt F) : (z * w) * u = z * (w * u) :=
  ext (p04_re_mul_assoc z.re z.im w.re w.im u.re u.im)
      (p04_im_mul_assoc z.re z.im w.re w.im u.re u.im)

theorem mul_comm (z w : ComplexExt F) : z * w = w * z := by
  apply ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [_root_.AxiomaticCircuits.mul_comm z.re w.re,
        _root_.AxiomaticCircuits.mul_comm z.im w.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [_root_.AxiomaticCircuits.mul_comm z.re w.im,
        _root_.AxiomaticCircuits.mul_comm z.im w.re,
        _root_.AxiomaticCircuits.add_comm]

theorem one_mul (z : ComplexExt F) : one * z = z := by
  apply ext
  · show (1 : F) * z.re - (0 : F) * z.im = z.re
    rw [_root_.AxiomaticCircuits.one_mul, _root_.AxiomaticCircuits.zero_mul,
        _root_.AxiomaticCircuits.sub_zero]
  · show (1 : F) * z.im + (0 : F) * z.re = z.im
    rw [_root_.AxiomaticCircuits.one_mul, _root_.AxiomaticCircuits.zero_mul,
        _root_.AxiomaticCircuits.add_zero]

theorem mul_one (z : ComplexExt F) : z * one = z := by
  rw [mul_comm, one_mul]

theorem left_distrib (z w u : ComplexExt F) : z * (w + u) = z * w + z * u := by
  apply ext
  · show z.re * (w.re + u.re) - z.im * (w.im + u.im) =
         (z.re * w.re - z.im * w.im) + (z.re * u.re - z.im * u.im)
    rw [_root_.AxiomaticCircuits.mul_add, _root_.AxiomaticCircuits.mul_add]
    exact (_root_.AxiomaticCircuits.sub_add_sub_comm _ _ _ _).symm
  · show z.re * (w.im + u.im) + z.im * (w.re + u.re) =
         (z.re * w.im + z.im * w.re) + (z.re * u.im + z.im * u.re)
    rw [_root_.AxiomaticCircuits.mul_add, _root_.AxiomaticCircuits.mul_add]
    exact _root_.AxiomaticCircuits.add_add_add_comm _ _ _ _

theorem right_distrib (z w u : ComplexExt F) : (z + w) * u = z * u + w * u := by
  rw [mul_comm (z + w) u, left_distrib, mul_comm u z, mul_comm u w]

theorem zero_ne_one : (zero : ComplexExt F) ≠ one := by
  intro h
  have hre : (0 : F) = 1 := congrArg ComplexExt.re h
  exact _root_.AxiomaticCircuits.ne_of_gt OrderedField.zero_lt_one hre.symm

/-! #### Derived Ring Laws on `ComplexExt F` -/

theorem neg_zero : -(zero : ComplexExt F) = zero :=
  ext _root_.AxiomaticCircuits.neg_zero _root_.AxiomaticCircuits.neg_zero

theorem neg_neg (z : ComplexExt F) : -(-z) = z :=
  ext (_root_.AxiomaticCircuits.neg_neg z.re)
      (_root_.AxiomaticCircuits.neg_neg z.im)

theorem mul_zero (z : ComplexExt F) : z * zero = zero := by
  apply ext
  · show z.re * (0 : F) - z.im * (0 : F) = 0
    rw [_root_.AxiomaticCircuits.mul_zero, _root_.AxiomaticCircuits.mul_zero,
        _root_.AxiomaticCircuits.sub_self]
  · show z.re * (0 : F) + z.im * (0 : F) = 0
    rw [_root_.AxiomaticCircuits.mul_zero, _root_.AxiomaticCircuits.mul_zero,
        _root_.AxiomaticCircuits.add_zero]

theorem zero_mul (z : ComplexExt F) : zero * z = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (z w : ComplexExt F) : z * (-w) = -(z * w) :=
  calc z * (-w)
    _ = z * (-w) + zero := (add_zero _).symm
    _ = z * (-w) + (z * w + (-(z * w))) := by rw [add_neg_cancel]
    _ = (z * (-w) + z * w) + (-(z * w)) := (add_assoc _ _ _).symm
    _ = z * ((-w) + w) + (-(z * w)) := by rw [← left_distrib]
    _ = z * zero + (-(z * w)) := by rw [neg_add_cancel]
    _ = zero + (-(z * w)) := by rw [mul_zero]
    _ = -(z * w) := zero_add _

theorem neg_mul (z w : ComplexExt F) : (-z) * w = -(z * w) := by
  rw [mul_comm (-z) w, mul_neg, mul_comm w z]

theorem sub_self (z : ComplexExt F) : z - z = zero := by
  rw [sub_def, add_neg_cancel]

/-! #### Imaginary Unit Algebra (`I² = -1`) & Real-Imaginary Decomposition -/

theorem I_mul_I : (I : ComplexExt F) * I = -one := by
  apply ext
  · show (0 : F) * 0 - (1 : F) * 1 = -(1 : F)
    rw [_root_.AxiomaticCircuits.mul_zero, _root_.AxiomaticCircuits.mul_one,
        _root_.AxiomaticCircuits.sub_eq_add_neg, _root_.AxiomaticCircuits.zero_add]
  · show (0 : F) * 1 + (1 : F) * 0 = -(0 : F)
    rw [_root_.AxiomaticCircuits.zero_mul, _root_.AxiomaticCircuits.mul_zero,
        _root_.AxiomaticCircuits.add_zero, _root_.AxiomaticCircuits.neg_zero]

theorem I_mul_I_add_one : (I : ComplexExt F) * I + one = zero := by
  rw [I_mul_I, neg_add_cancel]

theorem I_pow_three : ((I : ComplexExt F) * I) * I = -I := by
  rw [I_mul_I, neg_mul, one_mul]

theorem I_pow_four : ((I : ComplexExt F) * I) * (I * I) = one := by
  rw [I_mul_I, neg_mul, mul_neg, neg_neg, one_mul]

theorem decomp_re_im (z : ComplexExt F) : ofReal z.re + ofReal z.im * I = z := by
  apply ext
  · show z.re + (z.im * (0 : F) - (0 : F) * 1) = z.re
    rw [_root_.AxiomaticCircuits.mul_zero, _root_.AxiomaticCircuits.zero_mul,
        _root_.AxiomaticCircuits.sub_self, _root_.AxiomaticCircuits.add_zero]
  · show (0 : F) + (z.im * (1 : F) + (0 : F) * 0) = z.im
    rw [_root_.AxiomaticCircuits.mul_one, _root_.AxiomaticCircuits.mul_zero,
        _root_.AxiomaticCircuits.add_zero, _root_.AxiomaticCircuits.zero_add]

/-! #### Canonical Base-Field Embedding `ofReal : F → ComplexExt F` -/

theorem ofReal_zero : ofReal (0 : F) = zero := rfl

theorem ofReal_one : ofReal (1 : F) = one := rfl

theorem ofReal_add (x y : F) : ofReal (x + y) = ofReal x + ofReal y :=
  ext rfl (_root_.AxiomaticCircuits.add_zero (0 : F)).symm

theorem ofReal_neg (x : F) : ofReal (-x) = -(ofReal x) :=
  ext rfl _root_.AxiomaticCircuits.neg_zero.symm

theorem ofReal_sub (x y : F) : ofReal (x - y) = ofReal x - ofReal y :=
  ext rfl (_root_.AxiomaticCircuits.sub_self (0 : F)).symm

theorem ofReal_mul (x y : F) : ofReal (x * y) = ofReal x * ofReal y := by
  apply ext
  · show x * y = x * y - (0 : F) * 0
    rw [_root_.AxiomaticCircuits.mul_zero, _root_.AxiomaticCircuits.sub_zero]
  · show (0 : F) = x * 0 + (0 : F) * y
    rw [_root_.AxiomaticCircuits.mul_zero, _root_.AxiomaticCircuits.zero_mul,
        _root_.AxiomaticCircuits.add_zero]

theorem ofReal_inj {x y : F} (h : ofReal x = ofReal y) : x = y :=
  congrArg ComplexExt.re h

/-! #### Conjugation `conj` Involutive Ring Automorphism -/

theorem conj_zero : conj (zero : ComplexExt F) = zero :=
  ext rfl _root_.AxiomaticCircuits.neg_zero

theorem conj_one : conj (one : ComplexExt F) = one :=
  ext rfl _root_.AxiomaticCircuits.neg_zero

theorem conj_I : conj (I : ComplexExt F) = -I :=
  ext _root_.AxiomaticCircuits.neg_zero.symm rfl

theorem conj_ofReal (x : F) : conj (ofReal x) = ofReal x :=
  ext rfl _root_.AxiomaticCircuits.neg_zero

theorem conj_conj (z : ComplexExt F) : conj (conj z) = z :=
  ext rfl (_root_.AxiomaticCircuits.neg_neg z.im)

theorem conj_add (z w : ComplexExt F) : conj (z + w) = conj z + conj w :=
  ext rfl (_root_.AxiomaticCircuits.neg_add z.im w.im)

theorem conj_neg (z : ComplexExt F) : conj (-z) = -(conj z) := rfl

theorem conj_sub (z w : ComplexExt F) : conj (z - w) = conj z - conj w := by
  rw [sub_def, conj_add, conj_neg, ← sub_def]

theorem conj_mul (z w : ComplexExt F) : conj (z * w) = conj z * conj w := by
  apply ext
  · show z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [_root_.AxiomaticCircuits.neg_mul_neg]
  · show -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [_root_.AxiomaticCircuits.neg_add, _root_.AxiomaticCircuits.mul_neg,
        _root_.AxiomaticCircuits.neg_mul]

theorem add_conj (z : ComplexExt F) : z + conj z = ofReal (z.re + z.re) :=
  ext rfl (_root_.AxiomaticCircuits.add_neg_cancel z.im)

theorem sub_conj (z : ComplexExt F) : z - conj z = ofReal (z.im + z.im) * I := by
  apply ext
  · show z.re - z.re = (z.im + z.im) * (0 : F) - (0 : F) * 1
    rw [_root_.AxiomaticCircuits.sub_self, _root_.AxiomaticCircuits.mul_zero,
        _root_.AxiomaticCircuits.zero_mul, _root_.AxiomaticCircuits.sub_self]
  · show z.im - (-z.im) = (z.im + z.im) * (1 : F) + (0 : F) * 0
    rw [_root_.AxiomaticCircuits.sub_eq_add_neg, _root_.AxiomaticCircuits.neg_neg,
        _root_.AxiomaticCircuits.mul_one, _root_.AxiomaticCircuits.mul_zero,
        _root_.AxiomaticCircuits.add_zero]

end ComplexExt


/-! ### Source Segment: `part05_complex_inv_field.lean` -/

/-! ### Part 5: `ComplexExt F` Constructive `normSq` Positivity, Brahmagupta–Fibonacci Multiplicativity, Complete Multiplicative Inverse Proofs & `NonOrderedField (ComplexExt F)` Instance -/

namespace ComplexExt

section Part05ComplexInvField

variable {F : Type u} [OrderedField F]

/-! #### Self-Contained Private Ring & Base-Field Fraction Helpers (`p05_*`) -/

private theorem p05_zero_ne_one : (zero : ComplexExt F) ≠ one := by
  intro h
  have hre : (0 : F) = 1 := congrArg ComplexExt.re h
  exact AxiomaticCircuits.ne_of_gt OrderedField.zero_lt_one hre.symm

private theorem p05_one_ne_zero : (one : ComplexExt F) ≠ zero :=
  fun h => p05_zero_ne_one h.symm

private theorem p05_I_ne_zero : (I : ComplexExt F) ≠ zero := by
  intro h
  have him : (1 : F) = 0 := congrArg ComplexExt.im h
  exact AxiomaticCircuits.ne_of_gt OrderedField.zero_lt_one him

private theorem p05_sub_def (a b : ComplexExt F) : a - b = a + (-b) :=
  ext (AxiomaticCircuits.sub_eq_add_neg a.re b.re)
      (AxiomaticCircuits.sub_eq_add_neg a.im b.im)

private theorem p05_add_assoc (a b c : ComplexExt F) : (a + b) + c = a + (b + c) :=
  ext (AxiomaticCircuits.add_assoc a.re b.re c.re)
      (AxiomaticCircuits.add_assoc a.im b.im c.im)

private theorem p05_add_comm (a b : ComplexExt F) : a + b = b + a :=
  ext (AxiomaticCircuits.add_comm a.re b.re)
      (AxiomaticCircuits.add_comm a.im b.im)

private theorem p05_zero_add (a : ComplexExt F) : zero + a = a :=
  ext (AxiomaticCircuits.zero_add a.re)
      (AxiomaticCircuits.zero_add a.im)

private theorem p05_add_zero (a : ComplexExt F) : a + zero = a :=
  ext (AxiomaticCircuits.add_zero a.re)
      (AxiomaticCircuits.add_zero a.im)

private theorem p05_neg_add_cancel (a : ComplexExt F) : (-a) + a = zero :=
  ext (AxiomaticCircuits.neg_add_cancel a.re)
      (AxiomaticCircuits.neg_add_cancel a.im)

private theorem p05_add_neg_cancel (a : ComplexExt F) : a + (-a) = zero :=
  ext (AxiomaticCircuits.add_neg_cancel a.re)
      (AxiomaticCircuits.add_neg_cancel a.im)

private theorem p05_mul_comm (a b : ComplexExt F) : a * b = b * a := by
  apply ext
  · show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [AxiomaticCircuits.mul_comm a.re b.re, AxiomaticCircuits.mul_comm a.im b.im]
  · show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [AxiomaticCircuits.mul_comm a.re b.im,
        AxiomaticCircuits.mul_comm a.im b.re,
        AxiomaticCircuits.add_comm]

private theorem p05_mul_assoc (a b c : ComplexExt F) : (a * b) * c = a * (b * c) := by
  apply ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    calc (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im
      _ = ((a.re * b.re) * c.re - (a.im * b.im) * c.re) -
          ((a.re * b.im) * c.im + (a.im * b.re) * c.im) := by
            rw [AxiomaticCircuits.sub_mul, AxiomaticCircuits.add_mul]
      _ = (a.re * (b.re * c.re) + (-(a.im * (b.im * c.re)))) +
          ((-(a.re * (b.im * c.im))) + (-(a.im * (b.re * c.im)))) := by
            rw [AxiomaticCircuits.mul_assoc, AxiomaticCircuits.mul_assoc,
                AxiomaticCircuits.mul_assoc, AxiomaticCircuits.mul_assoc,
                AxiomaticCircuits.sub_eq_add_neg, AxiomaticCircuits.sub_eq_add_neg,
                AxiomaticCircuits.neg_add]
      _ = (a.re * (b.re * c.re) + (-(a.re * (b.im * c.im)))) +
          ((-(a.im * (b.im * c.re))) + (-(a.im * (b.re * c.im)))) :=
            AxiomaticCircuits.add_add_add_comm _ _ _ _
      _ = (a.re * (b.re * c.re) - a.re * (b.im * c.im)) -
          (a.im * (b.re * c.im) + a.im * (b.im * c.re)) := by
            rw [AxiomaticCircuits.add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im))),
                ← AxiomaticCircuits.neg_add,
                ← AxiomaticCircuits.sub_eq_add_neg,
                ← AxiomaticCircuits.sub_eq_add_neg]
      _ = a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re) := by
            rw [← AxiomaticCircuits.mul_sub, ← AxiomaticCircuits.mul_add]
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    calc (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re
      _ = (a.re * (b.re * c.im) + (-(a.im * (b.im * c.im)))) +
          (a.re * (b.im * c.re) + a.im * (b.re * c.re)) := by
            rw [AxiomaticCircuits.sub_mul, AxiomaticCircuits.add_mul,
                AxiomaticCircuits.mul_assoc, AxiomaticCircuits.mul_assoc,
                AxiomaticCircuits.mul_assoc, AxiomaticCircuits.mul_assoc,
                AxiomaticCircuits.sub_eq_add_neg]
      _ = (a.re * (b.re * c.im) + a.re * (b.im * c.re)) +
          ((-(a.im * (b.im * c.im))) + a.im * (b.re * c.re)) :=
            AxiomaticCircuits.add_add_add_comm _ _ _ _
      _ = (a.re * (b.re * c.im) + a.re * (b.im * c.re)) +
          (a.im * (b.re * c.re) - a.im * (b.im * c.im)) := by
            rw [AxiomaticCircuits.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re)),
                ← AxiomaticCircuits.sub_eq_add_neg]
      _ = a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im) := by
            rw [← AxiomaticCircuits.mul_add, ← AxiomaticCircuits.mul_sub]

private theorem p05_mul_mul_mul_comm (a b c d : ComplexExt F) :
    (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d)
    _ = a * (b * (c * d)) := p05_mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [← p05_mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [p05_mul_comm b c]
    _ = a * (c * (b * d)) := by rw [p05_mul_assoc c b d]
    _ = (a * c) * (b * d) := (p05_mul_assoc a c (b * d)).symm

private theorem p05_one_mul (a : ComplexExt F) : one * a = a := by
  apply ext
  · show (1 : F) * a.re - (0 : F) * a.im = a.re
    rw [AxiomaticCircuits.one_mul, AxiomaticCircuits.zero_mul, AxiomaticCircuits.sub_zero]
  · show (1 : F) * a.im + (0 : F) * a.re = a.im
    rw [AxiomaticCircuits.one_mul, AxiomaticCircuits.zero_mul, AxiomaticCircuits.add_zero]

private theorem p05_mul_one (a : ComplexExt F) : a * one = a := by
  rw [p05_mul_comm, p05_one_mul]

private theorem p05_zero_mul (a : ComplexExt F) : zero * a = zero := by
  apply ext
  · show (0 : F) * a.re - (0 : F) * a.im = 0
    rw [AxiomaticCircuits.zero_mul, AxiomaticCircuits.zero_mul, AxiomaticCircuits.sub_zero]
  · show (0 : F) * a.im + (0 : F) * a.re = 0
    rw [AxiomaticCircuits.zero_mul, AxiomaticCircuits.zero_mul, AxiomaticCircuits.add_zero]

private theorem p05_mul_zero (a : ComplexExt F) : a * zero = zero := by
  rw [p05_mul_comm, p05_zero_mul]

private theorem p05_left_distrib (a b c : ComplexExt F) : a * (b + c) = a * b + a * c := by
  apply ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
         (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [AxiomaticCircuits.mul_add, AxiomaticCircuits.mul_add,
        ← AxiomaticCircuits.sub_add_sub_comm]
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
         (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [AxiomaticCircuits.mul_add, AxiomaticCircuits.mul_add,
        AxiomaticCircuits.add_add_add_comm]

private theorem p05_right_distrib (a b c : ComplexExt F) : (a + b) * c = a * c + b * c := by
  rw [p05_mul_comm (a + b) c, p05_left_distrib, p05_mul_comm c a, p05_mul_comm c b]

private theorem p05_conj_mul (z w : ComplexExt F) : conj (z * w) = conj z * conj w := by
  apply ext
  · show z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [AxiomaticCircuits.neg_mul_neg]
  · show -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [AxiomaticCircuits.neg_add, AxiomaticCircuits.mul_neg, AxiomaticCircuits.neg_mul]

private theorem p05_ofReal_mul (x y : F) : ofReal (x * y) = ofReal x * ofReal y := by
  apply ext
  · show x * y = x * y - (0 : F) * 0
    rw [AxiomaticCircuits.mul_zero, AxiomaticCircuits.sub_zero]
  · show (0 : F) = x * 0 + (0 : F) * y
    rw [AxiomaticCircuits.mul_zero, AxiomaticCircuits.zero_mul, AxiomaticCircuits.add_zero]

private theorem p05_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [AxiomaticCircuits.div_eq_mul_inv, AxiomaticCircuits.add_mul,
      ← AxiomaticCircuits.div_eq_mul_inv, ← AxiomaticCircuits.div_eq_mul_inv]

private theorem p05_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [AxiomaticCircuits.div_eq_mul_inv, ← AxiomaticCircuits.mul_assoc,
      ← AxiomaticCircuits.div_eq_mul_inv]

private theorem p05_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [AxiomaticCircuits.div_eq_mul_inv, AxiomaticCircuits.neg_mul,
      ← AxiomaticCircuits.div_eq_mul_inv]

private theorem p05_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [AxiomaticCircuits.div_eq_mul_inv, AxiomaticCircuits.mul_inv_cancel ha]

/-! #### Constructive `normSq` Algebra & Trichotomy Positivity -/

theorem normSq_zero : normSq (zero : ComplexExt F) = 0 := by
  show (0 : F) * 0 + (0 : F) * 0 = 0
  rw [AxiomaticCircuits.mul_zero, AxiomaticCircuits.add_zero]

theorem normSq_one : normSq (one : ComplexExt F) = 1 := by
  show (1 : F) * 1 + (0 : F) * 0 = 1
  rw [AxiomaticCircuits.mul_one, AxiomaticCircuits.mul_zero, AxiomaticCircuits.add_zero]

theorem normSq_I : normSq (I : ComplexExt F) = 1 := by
  show (0 : F) * 0 + (1 : F) * 1 = 1
  rw [AxiomaticCircuits.mul_zero, AxiomaticCircuits.mul_one, AxiomaticCircuits.zero_add]

theorem normSq_ofReal (x : F) : normSq (ofReal x) = AxiomaticCircuits.sq x := by
  show AxiomaticCircuits.sq x + (0 : F) * 0 = AxiomaticCircuits.sq x
  rw [AxiomaticCircuits.mul_zero, AxiomaticCircuits.add_zero]

theorem normSq_conj (z : ComplexExt F) : normSq (conj z) = normSq z := by
  show AxiomaticCircuits.sq z.re + (-z.im) * (-z.im) =
       AxiomaticCircuits.sq z.re + AxiomaticCircuits.sq z.im
  rw [AxiomaticCircuits.neg_mul_neg]
  rfl

theorem normSq_neg (z : ComplexExt F) : normSq (-z) = normSq z := by
  show (-z.re) * (-z.re) + (-z.im) * (-z.im) =
       AxiomaticCircuits.sq z.re + AxiomaticCircuits.sq z.im
  rw [AxiomaticCircuits.neg_mul_neg, AxiomaticCircuits.neg_mul_neg]
  rfl

theorem normSq_nonneg (z : ComplexExt F) : (0 : F) ≤ normSq z :=
  AxiomaticCircuits.add_nonneg
    (AxiomaticCircuits.sq_nonneg z.re)
    (AxiomaticCircuits.sq_nonneg z.im)

theorem normSq_pos_of_ne_zero {z : ComplexExt F} (hz : z ≠ zero) : (0 : F) < normSq z := by
  cases OrderedField.lt_trichotomy z.re 0 with
  | inl hlt =>
    have hne : z.re ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
    exact AxiomaticCircuits.add_pos_of_pos_of_nonneg
      (AxiomaticCircuits.sq_pos_of_ne_zero hne)
      (AxiomaticCircuits.sq_nonneg z.im)
  | inr hrest =>
    cases hrest with
    | inl hre0 =>
      cases OrderedField.lt_trichotomy z.im 0 with
      | inl him_lt =>
        have hne_im : z.im ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ him_lt)
        exact AxiomaticCircuits.add_pos_of_nonneg_of_pos
          (AxiomaticCircuits.sq_nonneg z.re)
          (AxiomaticCircuits.sq_pos_of_ne_zero hne_im)
      | inr him_rest =>
        cases him_rest with
        | inl him0 =>
          exact False.elim (hz (ext hre0 him0))
        | inr him_gt =>
          exact AxiomaticCircuits.add_pos_of_nonneg_of_pos
            (AxiomaticCircuits.sq_nonneg z.re)
            (AxiomaticCircuits.sq_pos_of_ne_zero (AxiomaticCircuits.ne_of_gt him_gt))
    | inr hgt =>
      exact AxiomaticCircuits.add_pos_of_pos_of_nonneg
        (AxiomaticCircuits.sq_pos_of_ne_zero (AxiomaticCircuits.ne_of_gt hgt))
        (AxiomaticCircuits.sq_nonneg z.im)

theorem normSq_ne_zero_of_ne_zero {z : ComplexExt F} (hz : z ≠ zero) : normSq z ≠ 0 :=
  AxiomaticCircuits.ne_of_gt (normSq_pos_of_ne_zero hz)

theorem normSq_eq_zero_iff {z : ComplexExt F} : normSq z = 0 ↔ z = zero := by
  constructor
  · intro h0
    have hre0 : z.re = 0 := by
      cases OrderedField.lt_trichotomy z.re 0 with
      | inl hlt =>
        have hne : z.re ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
        have hpos : (0 : F) < normSq z :=
          AxiomaticCircuits.add_pos_of_pos_of_nonneg
            (AxiomaticCircuits.sq_pos_of_ne_zero hne)
            (AxiomaticCircuits.sq_nonneg z.im)
        exact False.elim (AxiomaticCircuits.ne_of_gt hpos h0)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hpos : (0 : F) < normSq z :=
            AxiomaticCircuits.add_pos_of_pos_of_nonneg
              (AxiomaticCircuits.sq_pos_of_ne_zero (AxiomaticCircuits.ne_of_gt hgt))
              (AxiomaticCircuits.sq_nonneg z.im)
          exact False.elim (AxiomaticCircuits.ne_of_gt hpos h0)
    have him0 : z.im = 0 := by
      cases OrderedField.lt_trichotomy z.im 0 with
      | inl hlt =>
        have hne : z.im ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
        have hpos : (0 : F) < normSq z :=
          AxiomaticCircuits.add_pos_of_nonneg_of_pos
            (AxiomaticCircuits.sq_nonneg z.re)
            (AxiomaticCircuits.sq_pos_of_ne_zero hne)
        exact False.elim (AxiomaticCircuits.ne_of_gt hpos h0)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hpos : (0 : F) < normSq z :=
            AxiomaticCircuits.add_pos_of_nonneg_of_pos
              (AxiomaticCircuits.sq_nonneg z.re)
              (AxiomaticCircuits.sq_pos_of_ne_zero (AxiomaticCircuits.ne_of_gt hgt))
          exact False.elim (AxiomaticCircuits.ne_of_gt hpos h0)
    exact ext hre0 him0
  · intro hz
    rw [hz]
    exact normSq_zero

/-! #### Conjugate Products & Brahmagupta–Fibonacci Multiplicativity -/

theorem mul_conj_eq_ofReal_normSq (z : ComplexExt F) : z * conj z = ofReal (normSq z) := by
  apply ext
  · show z.re * z.re - z.im * (-z.im) =
         AxiomaticCircuits.sq z.re + AxiomaticCircuits.sq z.im
    rw [AxiomaticCircuits.mul_neg, AxiomaticCircuits.sub_eq_add_neg, AxiomaticCircuits.neg_neg]
    rfl
  · show z.re * (-z.im) + z.im * z.re = 0
    rw [AxiomaticCircuits.mul_neg,
        AxiomaticCircuits.mul_comm z.im z.re,
        AxiomaticCircuits.neg_add_cancel]

theorem conj_mul_eq_ofReal_normSq (z : ComplexExt F) : conj z * z = ofReal (normSq z) := by
  rw [p05_mul_comm]
  exact mul_conj_eq_ofReal_normSq z

/-- **Brahmagupta–Fibonacci Identity**: `normSq (z * w) = normSq z * normSq w`. -/
theorem normSq_mul (z w : ComplexExt F) : normSq (z * w) = normSq z * normSq w := by
  have h_lhs : (z * w) * conj (z * w) = ofReal (normSq (z * w)) :=
    mul_conj_eq_ofReal_normSq (z * w)
  have h_rhs : (z * w) * conj (z * w) = ofReal (normSq z * normSq w) :=
    calc (z * w) * conj (z * w)
      _ = (z * w) * (conj z * conj w) := by rw [p05_conj_mul]
      _ = (z * conj z) * (w * conj w) := p05_mul_mul_mul_comm z w (conj z) (conj w)
      _ = ofReal (normSq z) * ofReal (normSq w) := by
          rw [mul_conj_eq_ofReal_normSq z, mul_conj_eq_ofReal_normSq w]
      _ = ofReal (normSq z * normSq w) := (p05_ofReal_mul (normSq z) (normSq w)).symm
  exact congrArg ComplexExt.re (h_lhs.symm.trans h_rhs)

/-! #### Total Constructive Multiplicative Inverse & Division Identities -/

theorem div_def (z w : ComplexExt F) : z / w = z * inv w := rfl

theorem inv_eq_conj_smul_inv_normSq (z : ComplexExt F) :
    inv z = smul (AxiomaticCircuits.inv (normSq z)) (conj z) := by
  apply ext
  · show z.re / normSq z = AxiomaticCircuits.inv (normSq z) * z.re
    rw [AxiomaticCircuits.div_eq_mul_inv, AxiomaticCircuits.mul_comm]
  · show (-z.im) / normSq z = AxiomaticCircuits.inv (normSq z) * (-z.im)
    rw [AxiomaticCircuits.div_eq_mul_inv, AxiomaticCircuits.mul_comm]

theorem mul_inv_cancel {z : ComplexExt F} (hz : z ≠ zero) : z * inv z = one := by
  have hN : normSq z ≠ 0 := normSq_ne_zero_of_ne_zero hz
  apply ext
  · show z.re * (z.re / normSq z) - z.im * ((-z.im) / normSq z) = 1
    calc z.re * (z.re / normSq z) - z.im * ((-z.im) / normSq z)
      _ = (z.re * z.re) / normSq z - (z.im * (-z.im)) / normSq z := by
          rw [p05_mul_div_assoc, p05_mul_div_assoc]
      _ = (AxiomaticCircuits.sq z.re) / normSq z - (-(AxiomaticCircuits.sq z.im)) / normSq z := by
          rw [AxiomaticCircuits.mul_neg]
          rfl
      _ = (AxiomaticCircuits.sq z.re) / normSq z + (AxiomaticCircuits.sq z.im) / normSq z := by
          rw [p05_neg_div, AxiomaticCircuits.sub_eq_add_neg, AxiomaticCircuits.neg_neg]
      _ = normSq z / normSq z :=
          (p05_add_div (AxiomaticCircuits.sq z.re) (AxiomaticCircuits.sq z.im) (normSq z)).symm
      _ = 1 := p05_div_self hN
  · show z.re * ((-z.im) / normSq z) + z.im * (z.re / normSq z) = 0
    calc z.re * ((-z.im) / normSq z) + z.im * (z.re / normSq z)
      _ = (z.re * (-z.im)) / normSq z + (z.im * z.re) / normSq z := by
          rw [p05_mul_div_assoc, p05_mul_div_assoc]
      _ = -((z.re * z.im) / normSq z) + (z.re * z.im) / normSq z := by
          rw [AxiomaticCircuits.mul_neg, p05_neg_div, AxiomaticCircuits.mul_comm z.im z.re]
      _ = 0 := AxiomaticCircuits.neg_add_cancel _

theorem inv_mul_cancel {z : ComplexExt F} (hz : z ≠ zero) : inv z * z = one := by
  rw [p05_mul_comm]
  exact mul_inv_cancel hz

private theorem p05_inv_eq_of_mul_eq_one {z w : ComplexExt F}
    (hz : z ≠ zero) (h : z * w = one) : inv z = w :=
  calc inv z
    _ = inv z * one := (p05_mul_one (inv z)).symm
    _ = inv z * (z * w) := by rw [h]
    _ = (inv z * z) * w := (p05_mul_assoc (inv z) z w).symm
    _ = one * w := by rw [inv_mul_cancel hz]
    _ = w := p05_one_mul w

private theorem p05_mul_ne_zero {z w : ComplexExt F}
    (hz : z ≠ zero) (hw : w ≠ zero) : z * w ≠ zero := by
  intro hzw
  apply hw
  calc w
    _ = (inv z * z) * w := by rw [inv_mul_cancel hz, p05_one_mul]
    _ = inv z * (z * w) := p05_mul_assoc (inv z) z w
    _ = zero := by rw [hzw, p05_mul_zero]

theorem inv_zero : inv (zero : ComplexExt F) = zero := by
  apply ext
  · show (0 : F) / normSq (zero : ComplexExt F) = 0
    rw [AxiomaticCircuits.div_eq_mul_inv, AxiomaticCircuits.zero_mul]
  · show (-(0 : F)) / normSq (zero : ComplexExt F) = 0
    rw [AxiomaticCircuits.neg_zero, AxiomaticCircuits.div_eq_mul_inv, AxiomaticCircuits.zero_mul]

theorem inv_one : inv (one : ComplexExt F) = one :=
  p05_inv_eq_of_mul_eq_one p05_one_ne_zero (p05_one_mul one)

theorem inv_I : inv (I : ComplexExt F) = -I := by
  apply p05_inv_eq_of_mul_eq_one p05_I_ne_zero
  apply ext
  · show (0 : F) * (-(0 : F)) - (1 : F) * (-(1 : F)) = 1
    rw [AxiomaticCircuits.zero_mul, AxiomaticCircuits.mul_neg, AxiomaticCircuits.mul_one,
        AxiomaticCircuits.sub_eq_add_neg, AxiomaticCircuits.neg_neg, AxiomaticCircuits.zero_add]
  · show (0 : F) * (-(1 : F)) + (1 : F) * (-(0 : F)) = 0
    rw [AxiomaticCircuits.zero_mul, AxiomaticCircuits.neg_zero,
        AxiomaticCircuits.mul_zero, AxiomaticCircuits.add_zero]

theorem inv_ofReal {x : F} (hx : x ≠ 0) :
    inv (ofReal x) = ofReal (AxiomaticCircuits.inv x) := by
  have hne : ofReal x ≠ zero := fun h => hx (congrArg ComplexExt.re h)
  apply p05_inv_eq_of_mul_eq_one hne
  calc ofReal x * ofReal (AxiomaticCircuits.inv x)
    _ = ofReal (x * AxiomaticCircuits.inv x) := (p05_ofReal_mul x (AxiomaticCircuits.inv x)).symm
    _ = one := by
        rw [AxiomaticCircuits.mul_inv_cancel hx]
        rfl

theorem conj_inv (z : ComplexExt F) : conj (inv z) = inv (conj z) := by
  apply ext
  · show z.re / normSq z = z.re / normSq (conj z)
    rw [normSq_conj]
  · show -((-z.im) / normSq z) = (-(-z.im)) / normSq (conj z)
    rw [p05_neg_div, AxiomaticCircuits.neg_neg, AxiomaticCircuits.neg_neg, normSq_conj]

theorem normSq_inv {z : ComplexExt F} (hz : z ≠ zero) :
    normSq (inv z) = AxiomaticCircuits.inv (normSq z) := by
  have hN : normSq z ≠ 0 := normSq_ne_zero_of_ne_zero hz
  calc normSq (inv z)
    _ = (1 : F) * normSq (inv z) := (AxiomaticCircuits.one_mul _).symm
    _ = (AxiomaticCircuits.inv (normSq z) * normSq z) * normSq (inv z) := by
        rw [AxiomaticCircuits.inv_mul_cancel hN]
    _ = AxiomaticCircuits.inv (normSq z) * (normSq z * normSq (inv z)) :=
        AxiomaticCircuits.mul_assoc _ _ _
    _ = AxiomaticCircuits.inv (normSq z) * normSq (z * inv z) := by rw [← normSq_mul]
    _ = AxiomaticCircuits.inv (normSq z) * 1 := by rw [mul_inv_cancel hz, normSq_one]
    _ = AxiomaticCircuits.inv (normSq z) := AxiomaticCircuits.mul_one _

theorem inv_ne_zero {z : ComplexExt F} (hz : z ≠ zero) : inv z ≠ zero := by
  intro h0
  have h1 : z * inv z = one := mul_inv_cancel hz
  rw [h0, p05_mul_zero] at h1
  exact p05_zero_ne_one h1

theorem inv_inv {z : ComplexExt F} (hz : z ≠ zero) : inv (inv z) = z :=
  p05_inv_eq_of_mul_eq_one (inv_ne_zero hz) (inv_mul_cancel hz)

theorem inv_neg (z : ComplexExt F) : inv (-z) = -(inv z) := by
  apply ext
  · show (-z.re) / normSq (-z) = -(z.re / normSq z)
    rw [normSq_neg, p05_neg_div]
  · show (-(-z.im)) / normSq (-z) = -((-z.im) / normSq z)
    rw [normSq_neg, AxiomaticCircuits.neg_neg, p05_neg_div, AxiomaticCircuits.neg_neg]

theorem inv_mul_distrib {z w : ComplexExt F} (hz : z ≠ zero) (hw : w ≠ zero) :
    inv (z * w) = inv z * inv w := by
  apply p05_inv_eq_of_mul_eq_one (p05_mul_ne_zero hz hw)
  calc (z * w) * (inv z * inv w)
    _ = (z * inv z) * (w * inv w) := p05_mul_mul_mul_comm z w (inv z) (inv w)
    _ = one * one := by rw [mul_inv_cancel hz, mul_inv_cancel hw]
    _ = one := p05_one_mul one

/-! #### Complete Field Division Cancellation Laws -/

theorem div_self {z : ComplexExt F} (hz : z ≠ zero) : z / z = one :=
  mul_inv_cancel hz

theorem div_one (z : ComplexExt F) : z / one = z := by
  rw [div_def, inv_one, p05_mul_one]

theorem zero_div (z : ComplexExt F) : zero / z = zero := by
  rw [div_def, p05_zero_mul]

theorem mul_div_cancel_left {z : ComplexExt F} (w : ComplexExt F) (hz : z ≠ zero) :
    z * (w / z) = w := by
  rw [div_def, p05_mul_comm w (inv z), ← p05_mul_assoc, mul_inv_cancel hz, p05_one_mul]

theorem div_mul_cancel (z : ComplexExt F) {w : ComplexExt F} (hw : w ≠ zero) :
    (z / w) * w = z := by
  rw [p05_mul_comm, mul_div_cancel_left z hw]

theorem mul_div_cancel_right (z : ComplexExt F) {w : ComplexExt F} (hw : w ≠ zero) :
    (z * w) / w = z := by
  rw [div_def, p05_mul_assoc, mul_inv_cancel hw, p05_mul_one]

end Part05ComplexInvField

/-- Constructive `NonOrderedField` instance on `ComplexExt F` over any `[OrderedField F]`,
    with 100% total multiplicative inverse `inv z = ⟨z.re / normSq z, (-z.im) / normSq z⟩`
    and zero `Classical.choice`, `DecidableEq`, or `propext` dependencies. -/
instance instNonOrderedField {F : Type u} [OrderedField F] :
    NonOrderedField (ComplexExt F) where
  toAdd := inferInstance
  toSub := inferInstance
  toNeg := inferInstance
  toMul := inferInstance
  toDiv := inferInstance
  zero := zero
  one  := one
  inv  := inv
  zero_ne_one := p05_zero_ne_one
  sub_def := p05_sub_def
  div_def := div_def
  add_assoc := p05_add_assoc
  add_comm  := p05_add_comm
  zero_add  := p05_zero_add
  add_zero  := p05_add_zero
  neg_add_cancel := p05_neg_add_cancel
  add_neg_cancel := p05_add_neg_cancel
  mul_assoc := p05_mul_assoc
  mul_comm  := p05_mul_comm
  one_mul   := p05_one_mul
  mul_one   := p05_mul_one
  mul_inv_cancel := fun hz => mul_inv_cancel hz
  inv_mul_cancel := fun hz => inv_mul_cancel hz
  left_distrib  := p05_left_distrib
  right_distrib := p05_right_distrib

end ComplexExt


/-! ### Source Segment: `part06_no_order_quadratic.lean` -/

/-! ### Part 6: Universal Impossibility of Ordering `ComplexExt F` & Underdamped `RLC` Negative-Discriminant Quadratic Root Factorization -/

section M175NoOrderingAndQuadraticRoots

/-! #### Local Private Base-Field & `ComplexExt F` Helpers (`p06_*`) -/

private theorem p06_not_one_le_zero {K : Type u} [OrderedField K] (h : (1 : K) ≤ 0) : False := by
  cases (le_iff_lt_or_eq (1 : K) 0).mp h with
  | inl hlt =>
    exact OrderedField.lt_irrefl (0 : K) (OrderedField.lt_trans OrderedField.zero_lt_one hlt)
  | inr heq =>
    exact ne_of_gt OrderedField.zero_lt_one heq

private theorem p06_two_mul {F : Type u} [OrderedField F] (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem p06_four_eq_two_add_two {F : Type u} [OrderedField F] : (4 : F) = 2 + 2 := rfl

private theorem p06_four_eq_two_mul_two {F : Type u} [OrderedField F] : (4 : F) = 2 * 2 := by
  rw [p06_two_mul (2 : F)]
  exact p06_four_eq_two_add_two

private theorem p06_sq_neg {F : Type u} [OrderedField F] (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem p06_sq_add {F : Type u} [OrderedField F] (s a : F) :
    sq (s + a) = s * s + (2 * a) * s + sq a := by
  unfold sq
  calc (s + a) * (s + a)
    _ = (s + a) * s + (s + a) * a := mul_add (s + a) s a
    _ = (s * s + a * s) + (s * a + a * a) := by rw [add_mul, add_mul]
    _ = (s * s + a * s) + (a * s + a * a) := by rw [mul_comm s a]
    _ = ((s * s + a * s) + a * s) + a * a := (add_assoc (s * s + a * s) (a * s) (a * a)).symm
    _ = (s * s + (a * s + a * s)) + a * a := by rw [add_assoc (s * s) (a * s) (a * s)]
    _ = (s * s + (a + a) * s) + a * a := by rw [← add_mul a a s]
    _ = s * s + (2 * a) * s + a * a := by rw [← p06_two_mul a]

private theorem p06_sub_sub_sub_cancel_left {F : Type u} [OrderedField F] (s a b : F) :
    (s - b) - (s - a) = a - b := by
  calc (s - b) - (s - a)
    _ = (s + (-b)) + (-(s + (-a))) := by
        rw [sub_eq_add_neg (s - b) (s - a), sub_eq_add_neg s b, sub_eq_add_neg s a]
    _ = (s + (-b)) + ((-s) + a) := by rw [neg_add s (-a), neg_neg a]
    _ = (s + (-s)) + ((-b) + a) := add_add_add_comm s (-b) (-s) a
    _ = 0 + (a + (-b)) := by rw [add_neg_cancel s, add_comm (-b) a]
    _ = a - b := by rw [zero_add, ← sub_eq_add_neg a b]

private theorem p06_neg_div_sq_self {F : Type u} [OrderedField F] {u : F} (hu : u ≠ 0) :
    (-u) / (u * u) = -(1 / u) := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (mul_ne_zero hu hu)).mpr
  calc (u * u) * (-(1 / u))
    _ = -((u * u) * (1 / u)) := mul_neg (u * u) (1 / u)
    _ = -(u * (u * (1 / u))) := by rw [mul_assoc u u (1 / u)]
    _ = -(u * 1) := by rw [mul_div_cancel_left 1 hu]
    _ = -u := by rw [mul_one]

private theorem p06_sq_div_mul_sq {F : Type u} [OrderedField F] (x : F) {w : F} (hw : w ≠ 0) :
    sq (x / w) * sq w = sq x := by
  unfold sq
  calc ((x / w) * (x / w)) * (w * w)
    _ = ((x / w) * w) * ((x / w) * w) := mul_mul_mul_comm (x / w) (x / w) w w
    _ = x * x := by rw [div_mul_cancel x hw]

private theorem p06_div_add_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a + b) c, ← add_mul]

private theorem p06_div_sub_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a - b) c, ← sub_mul]

private theorem p06_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv b c, div_eq_mul_inv (a * b) c, mul_assoc]

private theorem p06_zero_div {F : Type u} [OrderedField F] (c : F) : (0 : F) / c = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem p06_div_self {F : Type u} [OrderedField F] {c : F} (hc : c ≠ 0) : c / c = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel hc]

private theorem p06_complex_add_assoc {F : Type u} [OrderedField F] (a b c : ComplexExt F) :
    (a + b) + c = a + (b + c) :=
  ComplexExt.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)

private theorem p06_complex_add_comm {F : Type u} [OrderedField F] (a b : ComplexExt F) :
    a + b = b + a :=
  ComplexExt.ext (add_comm a.re b.re) (add_comm a.im b.im)

private theorem p06_complex_add_zero {F : Type u} [OrderedField F] (a : ComplexExt F) :
    a + ComplexExt.zero = a :=
  ComplexExt.ext (add_zero a.re) (add_zero a.im)

private theorem p06_complex_zero_add {F : Type u} [OrderedField F] (a : ComplexExt F) :
    ComplexExt.zero + a = a :=
  ComplexExt.ext (zero_add a.re) (zero_add a.im)

private theorem p06_complex_sub_eq_add_neg {F : Type u} [OrderedField F] (a b : ComplexExt F) :
    a - b = a + (-b) :=
  ComplexExt.ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)

private theorem p06_complex_sub_self {F : Type u} [OrderedField F] (a : ComplexExt F) :
    a - a = ComplexExt.zero :=
  ComplexExt.ext (sub_self a.re) (sub_self a.im)

private theorem p06_complex_sub_ne_zero_of_ne {F : Type u} [OrderedField F]
    {a b : ComplexExt F} (h : a ≠ b) : a - b ≠ ComplexExt.zero := by
  intro h0
  apply h
  have hre : a.re - b.re = 0 := congrArg ComplexExt.re h0
  have him : a.im - b.im = 0 := congrArg ComplexExt.im h0
  exact ComplexExt.ext (sub_eq_zero_iff.mp hre) (sub_eq_zero_iff.mp him)

private theorem p06_complex_neg_add {F : Type u} [OrderedField F] (a b : ComplexExt F) :
    -(a + b) = (-a) + (-b) :=
  ComplexExt.ext (neg_add a.re b.re) (neg_add a.im b.im)

private theorem p06_complex_mul_comm {F : Type u} [OrderedField F] (a b : ComplexExt F) :
    a * b = b * a := by
  apply ComplexExt.ext
  · show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [mul_comm a.re b.re, mul_comm a.im b.im]
  · show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [mul_comm a.re b.im, mul_comm a.im b.re, add_comm]

private theorem p06_complex_mul_assoc {F : Type u} [OrderedField F] (a b c : ComplexExt F) :
    (a * b) * c = a * (b * c) := by
  apply ComplexExt.ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    calc (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im
      _ = ((a.re * b.re) * c.re - (a.im * b.im) * c.re) -
          ((a.re * b.im) * c.im + (a.im * b.re) * c.im) := by
          rw [sub_mul, add_mul]
      _ = ((a.re * b.re) * c.re + (-((a.im * b.im) * c.re))) +
          ((-((a.re * b.im) * c.im)) + (-((a.im * b.re) * c.im))) := by
          rw [sub_eq_add_neg, sub_eq_add_neg ((a.re * b.re) * c.re) ((a.im * b.im) * c.re), neg_add]
      _ = ((a.re * b.re) * c.re + (-((a.re * b.im) * c.im))) +
          ((-((a.im * b.im) * c.re)) + (-((a.im * b.re) * c.im))) :=
          add_add_add_comm _ _ _ _
      _ = (a.re * (b.re * c.re) + (-(a.re * (b.im * c.im)))) +
          ((-(a.im * (b.re * c.im))) + (-(a.im * (b.im * c.re)))) := by
          rw [add_comm (-((a.im * b.im) * c.re)) (-((a.im * b.re) * c.im)),
              mul_assoc a.re b.re c.re, mul_assoc a.re b.im c.im,
              mul_assoc a.im b.re c.im, mul_assoc a.im b.im c.re]
      _ = (a.re * (b.re * c.re) - a.re * (b.im * c.im)) -
          (a.im * (b.re * c.im) + a.im * (b.im * c.re)) := by
          rw [← neg_add, ← sub_eq_add_neg (a.re * (b.re * c.re)) (a.re * (b.im * c.im)),
              ← sub_eq_add_neg]
      _ = a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re) := by
          rw [← mul_sub, ← mul_add]
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    calc (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re
      _ = ((a.re * b.re) * c.im + (-((a.im * b.im) * c.im))) +
          ((a.re * b.im) * c.re + (a.im * b.re) * c.re) := by
          rw [sub_mul, add_mul, sub_eq_add_neg]
      _ = ((a.re * b.re) * c.im + (a.re * b.im) * c.re) +
          ((-((a.im * b.im) * c.im)) + (a.im * b.re) * c.re) :=
          add_add_add_comm _ _ _ _
      _ = (a.re * (b.re * c.im) + a.re * (b.im * c.re)) +
          (a.im * (b.re * c.re) + (-(a.im * (b.im * c.im)))) := by
          rw [add_comm (-((a.im * b.im) * c.im)) ((a.im * b.re) * c.re),
              mul_assoc a.re b.re c.im, mul_assoc a.re b.im c.re,
              mul_assoc a.im b.re c.re, mul_assoc a.im b.im c.im]
      _ = a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im) := by
          rw [← sub_eq_add_neg (a.im * (b.re * c.re)) (a.im * (b.im * c.im)),
              ← mul_add, ← mul_sub]

private theorem p06_complex_one_mul {F : Type u} [OrderedField F] (a : ComplexExt F) :
    ComplexExt.one * a = a := by
  apply ComplexExt.ext
  · show (1 : F) * a.re - (0 : F) * a.im = a.re
    rw [one_mul, zero_mul, sub_zero]
  · show (1 : F) * a.im + (0 : F) * a.re = a.im
    rw [one_mul, zero_mul, add_zero]

private theorem p06_complex_mul_one {F : Type u} [OrderedField F] (a : ComplexExt F) :
    a * ComplexExt.one = a := by
  rw [p06_complex_mul_comm, p06_complex_one_mul]

private theorem p06_complex_mul_zero {F : Type u} [OrderedField F] (a : ComplexExt F) :
    a * ComplexExt.zero = ComplexExt.zero := by
  apply ComplexExt.ext
  · show a.re * (0 : F) - a.im * (0 : F) = 0
    rw [mul_zero, mul_zero, sub_self]
  · show a.re * (0 : F) + a.im * (0 : F) = 0
    rw [mul_zero, mul_zero, add_zero]

private theorem p06_complex_zero_mul {F : Type u} [OrderedField F] (a : ComplexExt F) :
    ComplexExt.zero * a = ComplexExt.zero := by
  rw [p06_complex_mul_comm, p06_complex_mul_zero]

private theorem p06_complex_mul_add {F : Type u} [OrderedField F] (a b c : ComplexExt F) :
    a * (b + c) = a * b + a * c := by
  apply ComplexExt.ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
         (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [mul_add, mul_add, sub_add_sub_comm]
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
         (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [mul_add, mul_add, add_add_add_comm]

private theorem p06_complex_add_mul {F : Type u} [OrderedField F] (a b c : ComplexExt F) :
    (a + b) * c = a * c + b * c := by
  rw [p06_complex_mul_comm (a + b) c, p06_complex_mul_add,
      p06_complex_mul_comm c a, p06_complex_mul_comm c b]

private theorem p06_complex_mul_neg {F : Type u} [OrderedField F] (a b : ComplexExt F) :
    a * (-b) = -(a * b) := by
  apply ComplexExt.ext
  · show a.re * (-b.re) - a.im * (-b.im) = -(a.re * b.re - a.im * b.im)
    rw [mul_neg, mul_neg, sub_eq_add_neg (-(a.re * b.re)) (-(a.im * b.im)),
        sub_eq_add_neg (a.re * b.re) (a.im * b.im), neg_add]
  · show a.re * (-b.im) + a.im * (-b.re) = -(a.re * b.im + a.im * b.re)
    rw [mul_neg, mul_neg, ← neg_add]

private theorem p06_complex_neg_mul {F : Type u} [OrderedField F] (a b : ComplexExt F) :
    (-a) * b = -(a * b) := by
  rw [p06_complex_mul_comm (-a) b, p06_complex_mul_neg, p06_complex_mul_comm b a]

private theorem p06_complex_sub_mul {F : Type u} [OrderedField F] (a b c : ComplexExt F) :
    (a - b) * c = a * c - b * c := by
  rw [p06_complex_sub_eq_add_neg a b, p06_complex_add_mul,
      p06_complex_neg_mul, ← p06_complex_sub_eq_add_neg]

private theorem p06_I_mul_I_eq_neg_one {F : Type u} [OrderedField F] :
    ComplexExt.mul (F := F) ComplexExt.I ComplexExt.I = ComplexExt.neg ComplexExt.one := by
  apply ComplexExt.ext
  · show (0 : F) * 0 - (1 : F) * 1 = -(1 : F)
    rw [mul_zero, one_mul, sub_eq_add_neg, zero_add]
  · show (0 : F) * 1 + (1 : F) * 0 = -(0 : F)
    rw [zero_mul, mul_zero, add_zero, neg_zero]

private theorem p06_monic_quadratic_factor_expand {F : Type u} [OrderedField F]
    (s p m : ComplexExt F) :
    (s - p) * (s - m) = s * s + (-(p + m)) * s + p * m := by
  calc (s - p) * (s - m)
    _ = (s + (-p)) * (s + (-m)) := by
        rw [p06_complex_sub_eq_add_neg s p, p06_complex_sub_eq_add_neg s m]
    _ = (s + (-p)) * s + (s + (-p)) * (-m) := p06_complex_mul_add (s + (-p)) s (-m)
    _ = (s * s + (-p) * s) + (s * (-m) + (-p) * (-m)) := by
        rw [p06_complex_add_mul, p06_complex_add_mul]
    _ = (s * s + (-p) * s) + ((-m) * s + p * m) := by
        have h_sm : s * (-m) = (-m) * s := by
          rw [p06_complex_mul_neg, p06_complex_mul_comm s m, ← p06_complex_neg_mul]
        have h_pm : (-p) * (-m) = p * m := by
          apply ComplexExt.ext
          · show (-p.re) * (-m.re) - (-p.im) * (-m.im) = p.re * m.re - p.im * m.im
            rw [neg_mul_neg, neg_mul_neg]
          · show (-p.re) * (-m.im) + (-p.im) * (-m.re) = p.re * m.im + p.im * m.re
            rw [neg_mul_neg, neg_mul_neg]
        rw [h_sm, h_pm]
    _ = ((s * s + (-p) * s) + (-m) * s) + p * m :=
        (p06_complex_add_assoc (s * s + (-p) * s) ((-m) * s) (p * m)).symm
    _ = (s * s + ((-p) * s + (-m) * s)) + p * m := by
        rw [p06_complex_add_assoc (s * s) ((-p) * s) ((-m) * s)]
    _ = (s * s + ((-p) + (-m)) * s) + p * m := by
        rw [← p06_complex_add_mul (-p) (-m) s]
    _ = s * s + (-(p + m)) * s + p * m := by
        rw [← p06_complex_neg_add p m]

private theorem p06_normSq_ne_zero_of_ne_zero {F : Type u} [OrderedField F]
    {z : ComplexExt F} (hz : z ≠ ComplexExt.zero) :
    ComplexExt.normSq z ≠ 0 := by
  intro hnorm
  have hre0 : z.re = 0 := by
    cases OrderedField.lt_trichotomy 0 z.re with
    | inl hpos =>
      have hsq : (0 : F) < sq z.re := OrderedField.mul_pos hpos hpos
      have htot : (0 : F) < ComplexExt.normSq z :=
        add_pos_of_pos_of_nonneg hsq (sq_nonneg z.im)
      exact False.elim (ne_of_gt htot hnorm)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq.symm
      | inr hneg =>
        have hn : (0 : F) < -z.re := neg_pos_of_neg hneg
        have hsq : (0 : F) < sq z.re := by
          rw [← p06_sq_neg z.re]
          exact OrderedField.mul_pos hn hn
        have htot : (0 : F) < ComplexExt.normSq z :=
          add_pos_of_pos_of_nonneg hsq (sq_nonneg z.im)
        exact False.elim (ne_of_gt htot hnorm)
  have him0 : z.im = 0 := by
    cases OrderedField.lt_trichotomy 0 z.im with
    | inl hpos =>
      have hsq : (0 : F) < sq z.im := OrderedField.mul_pos hpos hpos
      have htot : (0 : F) < ComplexExt.normSq z :=
        add_pos_of_nonneg_of_pos (sq_nonneg z.re) hsq
      exact False.elim (ne_of_gt htot hnorm)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq.symm
      | inr hneg =>
        have hn : (0 : F) < -z.im := neg_pos_of_neg hneg
        have hsq : (0 : F) < sq z.im := by
          rw [← p06_sq_neg z.im]
          exact OrderedField.mul_pos hn hn
        have htot : (0 : F) < ComplexExt.normSq z :=
          add_pos_of_nonneg_of_pos (sq_nonneg z.re) hsq
        exact False.elim (ne_of_gt htot hnorm)
  exact hz (ComplexExt.ext hre0 him0)

private theorem p06_complex_mul_inv_cancel {F : Type u} [OrderedField F]
    {z : ComplexExt F} (hz : z ≠ ComplexExt.zero) :
    z * ComplexExt.inv z = ComplexExt.one := by
  have hn : ComplexExt.normSq z ≠ 0 := p06_normSq_ne_zero_of_ne_zero hz
  apply ComplexExt.ext
  · show z.re * (z.re / ComplexExt.normSq z) - z.im * ((-z.im) / ComplexExt.normSq z) = 1
    calc z.re * (z.re / ComplexExt.normSq z) - z.im * ((-z.im) / ComplexExt.normSq z)
      _ = (z.re * z.re) / ComplexExt.normSq z - (z.im * (-z.im)) / ComplexExt.normSq z := by
          rw [p06_mul_div_assoc, p06_mul_div_assoc]
      _ = (z.re * z.re - z.im * (-z.im)) / ComplexExt.normSq z :=
          p06_div_sub_div_same _ _ _
      _ = ComplexExt.normSq z / ComplexExt.normSq z := by
          have hnum : z.re * z.re - z.im * (-z.im) = ComplexExt.normSq z := by
            rw [mul_neg, sub_eq_add_neg, neg_neg]
            rfl
          rw [hnum]
      _ = 1 := p06_div_self hn
  · show z.re * ((-z.im) / ComplexExt.normSq z) + z.im * (z.re / ComplexExt.normSq z) = 0
    calc z.re * ((-z.im) / ComplexExt.normSq z) + z.im * (z.re / ComplexExt.normSq z)
      _ = (z.re * (-z.im)) / ComplexExt.normSq z + (z.im * z.re) / ComplexExt.normSq z := by
          rw [p06_mul_div_assoc, p06_mul_div_assoc]
      _ = (z.re * (-z.im) + z.im * z.re) / ComplexExt.normSq z :=
          p06_div_add_div_same _ _ _
      _ = (0 : F) / ComplexExt.normSq z := by
          rw [mul_neg, mul_comm z.im z.re, neg_add_cancel]
      _ = 0 := p06_zero_div _

private theorem p06_complex_inv_mul_cancel {F : Type u} [OrderedField F]
    {z : ComplexExt F} (hz : z ≠ ComplexExt.zero) :
    ComplexExt.inv z * z = ComplexExt.one := by
  rw [p06_complex_mul_comm, p06_complex_mul_inv_cancel hz]

private theorem p06_complex_mul_ne_zero {F : Type u} [OrderedField F]
    {z w : ComplexExt F} (hz : z ≠ ComplexExt.zero) (hw : w ≠ ComplexExt.zero) :
    z * w ≠ ComplexExt.zero := by
  intro hzw
  apply hw
  calc w
    _ = ComplexExt.one * w := (p06_complex_one_mul w).symm
    _ = (ComplexExt.inv z * z) * w := by rw [p06_complex_inv_mul_cancel hz]
    _ = ComplexExt.inv z * (z * w) := p06_complex_mul_assoc (ComplexExt.inv z) z w
    _ = ComplexExt.zero := by rw [hzw, p06_complex_mul_zero]

private theorem p06_complex_eq_of_mul_right_cancel {F : Type u} [OrderedField F]
    {a b k : ComplexExt F} (hk : k ≠ ComplexExt.zero) (h : a * k = b * k) :
    a = b :=
  calc a
    _ = a * ComplexExt.one := (p06_complex_mul_one a).symm
    _ = a * (k * ComplexExt.inv k) := by rw [p06_complex_mul_inv_cancel hk]
    _ = (a * k) * ComplexExt.inv k := (p06_complex_mul_assoc a k (ComplexExt.inv k)).symm
    _ = (b * k) * ComplexExt.inv k := by rw [h]
    _ = b * (k * ComplexExt.inv k) := p06_complex_mul_assoc b k (ComplexExt.inv k)
    _ = b * ComplexExt.one := by rw [p06_complex_mul_inv_cancel hk]
    _ = b := p06_complex_mul_one b

/-! #### 1 & 2. Universal Impossibility of Ordering Any Field Containing `i² = -1` (`ComplexExt F`) -/

/-- **Theorem 6.1 (`m175_order_no_sum_of_squares_eq_neg_one_in_ordered_field`)**:
    Over any `[OrderedField K]`, no element `j : K` can satisfy `j * j = -(1 : K)`.
    Proved purely constructively from `sq_nonneg j` and `OrderedField.zero_lt_one`. -/
theorem m175_order_no_sum_of_squares_eq_neg_one_in_ordered_field
    {K : Type u} [OrderedField K] (j : K) :
    j * j ≠ -(1 : K) := by
  intro hj
  have h_nn : (0 : K) ≤ -(1 : K) := by
    have hsq : (0 : K) ≤ sq j := sq_nonneg j
    unfold sq at hsq
    rw [hj] at hsq
    exact hsq
  exact p06_not_one_le_zero (nonpos_of_neg_nonneg h_nn)

/-- **Theorem 6.2 (`m175_order_two_squares_sum_ne_neg_one_in_ordered_field`)**:
    Over any `[OrderedField K]`, no pair `a b : K` can satisfy `sq a + sq b = -(1 : K)`. -/
theorem m175_order_two_squares_sum_ne_neg_one_in_ordered_field
    {K : Type u} [OrderedField K] (a b : K) :
    sq a + sq b ≠ -(1 : K) := by
  intro hab
  have h_nn : (0 : K) ≤ -(1 : K) := by
    have hsum : (0 : K) ≤ sq a + sq b := add_nonneg (sq_nonneg a) (sq_nonneg b)
    rw [hab] at hsum
    exact hsum
  exact p06_not_one_le_zero (nonpos_of_neg_nonneg h_nn)

/-- **Theorem 6.3 (`m175_order_complex_ext_no_pointwise_compatible_ordered_field`)**:
    For any `[OrderedField F]`, there does NOT exist any `inst : OrderedField (ComplexExt F)`
    pointwise compatible with `ComplexExt.zero`, `ComplexExt.one`, `ComplexExt.add`,
    `ComplexExt.neg`, and `ComplexExt.mul`. -/
theorem m175_order_complex_ext_no_pointwise_compatible_ordered_field
    {F : Type u} [OrderedField F]
    (inst : OrderedField (ComplexExt F))
    (h_zero : inst.zero = ComplexExt.zero)
    (h_one  : inst.one = ComplexExt.one)
    (h_add  : ∀ z w : ComplexExt F, inst.add z w = ComplexExt.add z w)
    (h_neg  : ∀ z : ComplexExt F, inst.neg z = ComplexExt.neg z)
    (h_mul  : ∀ z w : ComplexExt F, inst.mul z w = ComplexExt.mul z w) :
    False := by
  have h_no_i : inst.mul ComplexExt.I ComplexExt.I ≠ inst.neg inst.one :=
    @m175_order_no_sum_of_squares_eq_neg_one_in_ordered_field (ComplexExt F) inst ComplexExt.I
  have h_i_sq : inst.mul ComplexExt.I ComplexExt.I = inst.neg inst.one := by
    calc inst.mul ComplexExt.I ComplexExt.I
      _ = ComplexExt.mul ComplexExt.I ComplexExt.I := h_mul ComplexExt.I ComplexExt.I
      _ = ComplexExt.neg ComplexExt.one := p06_I_mul_I_eq_neg_one
      _ = ComplexExt.add (ComplexExt.neg ComplexExt.one) ComplexExt.zero :=
          (p06_complex_add_zero (ComplexExt.neg ComplexExt.one)).symm
      _ = inst.add (inst.neg inst.one) inst.zero := by
          rw [← h_zero, ← h_one, ← h_neg inst.one, ← h_add (inst.neg inst.one) inst.zero]
      _ = inst.neg inst.one := @add_zero (ComplexExt F) inst (inst.neg inst.one)
  exact h_no_i h_i_sq

/-- **Theorem 6.4 (`m175_order_complex_ext_no_compatible_ordered_field`)**:
    For any `[OrderedField F]`, there does NOT exist an `inst : OrderedField (ComplexExt F)`
    whose `zero = ComplexExt.zero`, `one = ComplexExt.one`, `add = ComplexExt.add`,
    `neg = ComplexExt.neg`, and `mul = ComplexExt.mul` (`→ False`).
    Mathematically proves why `AxiomaticCircuits` requires `NonOrderedField K` to host `ComplexExt F`. -/
theorem m175_order_complex_ext_no_compatible_ordered_field
    {F : Type u} [OrderedField F]
    (inst : OrderedField (ComplexExt F))
    (h_zero : inst.zero = ComplexExt.zero)
    (h_one  : inst.one = ComplexExt.one)
    (h_add  : inst.add = ComplexExt.add)
    (h_neg  : inst.neg = ComplexExt.neg)
    (h_mul  : inst.mul = ComplexExt.mul) :
    False :=
  m175_order_complex_ext_no_pointwise_compatible_ordered_field inst h_zero h_one
    (fun z w => by rw [h_add])
    (fun z => by rw [h_neg])
    (fun z w => by rw [h_mul])

/-! #### 3–8. Underdamped `RLC` Negative-Discriminant Characteristic Quadratic, Conjugate Poles, Vieta Relations, Partial Fractions & Quality-Factor Pole-Angle Invariants -/

/-- Complex characteristic polynomial of a second-order damped `RLC` resonator:
    `P(s) = s² + (2 α) s + (α² + ω_d²)`. -/
def m175_rlc_quad_poly {F : Type u} [OrderedField F]
    (alpha omega_d : F) (s : ComplexExt F) : ComplexExt F :=
  s * s + ComplexExt.ofReal (2 * alpha) * s + ComplexExt.ofReal (sq alpha + sq omega_d)

/-- Upper half-plane conjugate complex natural-frequency pole `s_+ = -α + i ω_d`. -/
def m175_rlc_quad_pole_plus {F : Type u} [OrderedField F]
    (alpha omega_d : F) : ComplexExt F :=
  ⟨-alpha, omega_d⟩

/-- Lower half-plane conjugate complex natural-frequency pole `s_- = -α - i ω_d`. -/
def m175_rlc_quad_pole_minus {F : Type u} [OrderedField F]
    (alpha omega_d : F) : ComplexExt F :=
  ⟨-alpha, -omega_d⟩

/-- Dimensionless damping ratio `ζ = α / ω_0`. -/
def m175_rlc_quad_damping_ratio {F : Type u} [OrderedField F]
    (alpha omega_0 : F) : F :=
  alpha / omega_0

/-- Resonator quality factor `Q = ω_0 / (2 α)`. -/
def m175_rlc_quad_quality_factor {F : Type u} [OrderedField F]
    (alpha omega_0 : F) : F :=
  omega_0 / (2 * alpha)

/-- **Theorem 6.5 (`m175_rlc_quad_underdamped_no_real_pole`)**:
    For an underdamped `RLC` characteristic quadratic `P_real(s) = sq (s + alpha) + sq omega_d`
    over `[OrderedField F]`, whenever `omega_d ≠ 0`, `P_real(s) > 0` and `P_real(s) ≠ 0`
    for every `s : F` (strictly zero real roots in `F`). -/
theorem m175_rlc_quad_underdamped_no_real_pole
    {F : Type u} [OrderedField F]
    (alpha omega_d : F) (h_omega_d : omega_d ≠ 0) (s : F) :
    (0 : F) < sq (s + alpha) + sq omega_d ∧ sq (s + alpha) + sq omega_d ≠ 0 := by
  have h_pos : (0 : F) < sq (s + alpha) + sq omega_d :=
    add_pos_of_nonneg_of_pos (sq_nonneg (s + alpha)) (sq_pos_of_ne_zero h_omega_d)
  exact ⟨h_pos, ne_of_gt h_pos⟩

/-- **Theorem 6.6 (`m175_rlc_quad_complex_poly_def`)**:
    Definitional unfolding and real-axis completion-of-the-square embedding for `m175_rlc_quad_poly`:
    `m175_rlc_quad_poly alpha omega_d s = s * s + ofReal (2 * alpha) * s + ofReal (sq alpha + sq omega_d)`
    and on the real axis `s = ofReal x`, `m175_rlc_quad_poly alpha omega_d (ofReal x) = ofReal (sq (x + alpha) + sq omega_d)`. -/
theorem m175_rlc_quad_complex_poly_def
    {F : Type u} [OrderedField F]
    (alpha omega_d : F) (s : ComplexExt F) (x : F) :
    m175_rlc_quad_poly alpha omega_d s =
      s * s + ComplexExt.ofReal (2 * alpha) * s + ComplexExt.ofReal (sq alpha + sq omega_d) ∧
    m175_rlc_quad_poly alpha omega_d (ComplexExt.ofReal x) =
      ComplexExt.ofReal (sq (x + alpha) + sq omega_d) := by
  constructor
  · rfl
  · apply ComplexExt.ext
    · show (x * x - (0 : F) * 0) + ((2 * alpha) * x - (0 : F) * 0) + (sq alpha + sq omega_d) =
           sq (x + alpha) + sq omega_d
      rw [mul_zero, sub_zero, sub_zero, ← add_assoc (x * x + (2 * alpha) * x) (sq alpha) (sq omega_d),
          ← p06_sq_add x alpha]
    · show ((x * (0 : F) + (0 : F) * x) + ((2 * alpha) * (0 : F) + (0 : F) * x)) + 0 = 0
      rw [mul_zero, zero_mul, mul_zero, add_zero, add_zero, add_zero]

/-- **Theorem 6.7 (`m175_rlc_quad_negative_discriminant_and_no_embedded_real_root`)**:
    In the underdamped regime `omega_d ≠ 0`, the quadratic discriminant
    `Δ = sq (2 * alpha) - 4 * (sq alpha + sq omega_d) = -(4 * sq omega_d)` is strictly negative
    (`Δ < 0`), and `m175_rlc_quad_poly alpha omega_d (ComplexExt.ofReal x) ≠ ComplexExt.zero` for all `x : F`. -/
theorem m175_rlc_quad_negative_discriminant_and_no_embedded_real_root
    {F : Type u} [OrderedField F]
    (alpha omega_d : F) (h_omega_d : omega_d ≠ 0) :
    sq (2 * alpha) - 4 * (sq alpha + sq omega_d) = -(4 * sq omega_d) ∧
    sq (2 * alpha) - 4 * (sq alpha + sq omega_d) < 0 ∧
    (∀ x : F, m175_rlc_quad_poly alpha omega_d (ComplexExt.ofReal x) ≠ ComplexExt.zero) := by
  have h_4a2 : sq (2 * alpha) = 4 * sq alpha := by
    unfold sq
    calc (2 * alpha) * (2 * alpha)
      _ = (2 * 2) * (alpha * alpha) := mul_mul_mul_comm 2 alpha 2 alpha
      _ = 4 * (alpha * alpha) := by rw [← p06_four_eq_two_mul_two]
  have h_disc : sq (2 * alpha) - 4 * (sq alpha + sq omega_d) = -(4 * sq omega_d) := by
    calc sq (2 * alpha) - 4 * (sq alpha + sq omega_d)
      _ = 4 * sq alpha - (4 * sq alpha + 4 * sq omega_d) := by rw [h_4a2, mul_add]
      _ = 4 * sq alpha + (-(4 * sq alpha) + (-(4 * sq omega_d))) := by
          rw [sub_eq_add_neg, neg_add]
      _ = (4 * sq alpha + (-(4 * sq alpha))) + (-(4 * sq omega_d)) :=
          (add_assoc (4 * sq alpha) (-(4 * sq alpha)) (-(4 * sq omega_d))).symm
      _ = -(4 * sq omega_d) := by rw [add_neg_cancel, zero_add]
  have h_disc_neg : sq (2 * alpha) - 4 * (sq alpha + sq omega_d) < 0 := by
    rw [h_disc]
    have h_pos : (0 : F) < 4 * sq omega_d :=
      OrderedField.mul_pos four_pos (sq_pos_of_ne_zero h_omega_d)
    have h_sh := OrderedField.add_lt_add_left h_pos (-(4 * sq omega_d))
    rw [add_zero, neg_add_cancel] at h_sh
    exact h_sh
  refine ⟨h_disc, h_disc_neg, ?_⟩
  intro x hx
  have h_emb := (m175_rlc_quad_complex_poly_def alpha omega_d (ComplexExt.ofReal x) x).2
  rw [h_emb] at hx
  have h_re : sq (x + alpha) + sq omega_d = 0 := congrArg ComplexExt.re hx
  exact (m175_rlc_quad_underdamped_no_real_pole alpha omega_d h_omega_d x).2 h_re

/-- **Theorem 6.8 (`m175_rlc_quad_vieta_sum_product_and_pole_separation`)**:
    Vieta's exact pole sum, pole product, imaginary pole separation, and distinctness in the
    underdamped regime (`s_plus = ⟨-alpha, omega_d⟩`, `s_minus = ⟨-alpha, -omega_d⟩`):
    1. `s_plus + s_minus = ComplexExt.ofReal (-(2 * alpha))`
    2. `s_plus * s_minus = ComplexExt.ofReal (sq alpha + sq omega_d)`
    3. `s_plus - s_minus = ComplexExt.ofReal (2 * omega_d) * ComplexExt.I`
    4. `omega_d ≠ 0 → s_plus ≠ s_minus`. -/
theorem m175_rlc_quad_vieta_sum_product_and_pole_separation
    {F : Type u} [OrderedField F]
    (alpha omega_d : F) :
    m175_rlc_quad_pole_plus alpha omega_d + m175_rlc_quad_pole_minus alpha omega_d =
      ComplexExt.ofReal (-(2 * alpha)) ∧
    m175_rlc_quad_pole_plus alpha omega_d * m175_rlc_quad_pole_minus alpha omega_d =
      ComplexExt.ofReal (sq alpha + sq omega_d) ∧
    m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d =
      ComplexExt.ofReal (2 * omega_d) * ComplexExt.I ∧
    (omega_d ≠ 0 → m175_rlc_quad_pole_plus alpha omega_d ≠ m175_rlc_quad_pole_minus alpha omega_d) := by
  have h_sum :
      m175_rlc_quad_pole_plus alpha omega_d + m175_rlc_quad_pole_minus alpha omega_d =
      ComplexExt.ofReal (-(2 * alpha)) := by
    apply ComplexExt.ext
    · show (-alpha) + (-alpha) = -(2 * alpha)
      rw [p06_two_mul alpha, neg_add]
    · show omega_d + (-omega_d) = 0
      exact add_neg_cancel omega_d
  have h_prod :
      m175_rlc_quad_pole_plus alpha omega_d * m175_rlc_quad_pole_minus alpha omega_d =
      ComplexExt.ofReal (sq alpha + sq omega_d) := by
    apply ComplexExt.ext
    · show (-alpha) * (-alpha) - omega_d * (-omega_d) = sq alpha + sq omega_d
      rw [neg_mul_neg, mul_neg, sub_eq_add_neg, neg_neg]
      rfl
    · show (-alpha) * (-omega_d) + omega_d * (-alpha) = 0
      rw [neg_mul_neg, mul_neg, mul_comm omega_d alpha, add_neg_cancel]
  have h_diff :
      m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d =
      ComplexExt.ofReal (2 * omega_d) * ComplexExt.I := by
    apply ComplexExt.ext
    · show (-alpha) - (-alpha) = (2 * omega_d) * 0 - (0 : F) * 1
      rw [sub_self, mul_zero, zero_mul, sub_self]
    · show omega_d - (-omega_d) = (2 * omega_d) * 1 + (0 : F) * 0
      rw [sub_eq_add_neg, neg_neg, ← p06_two_mul omega_d, mul_one, mul_zero, add_zero]
  have h_sep :
      omega_d ≠ 0 →
      m175_rlc_quad_pole_plus alpha omega_d ≠ m175_rlc_quad_pole_minus alpha omega_d := by
    intro h_wd heq
    have h_zero_diff :
        m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d =
        ComplexExt.zero := by
      rw [heq]
      exact p06_complex_sub_self _
    rw [h_diff] at h_zero_diff
    have him : (ComplexExt.ofReal (2 * omega_d) * ComplexExt.I).im = 0 :=
      congrArg ComplexExt.im h_zero_diff
    show False
    have h2w : 2 * omega_d = 0 := by
      calc 2 * omega_d
        _ = (2 * omega_d) * 1 + (0 : F) * 0 := by rw [mul_one, mul_zero, add_zero]
        _ = (ComplexExt.ofReal (2 * omega_d) * ComplexExt.I).im := rfl
        _ = 0 := him
    exact mul_ne_zero two_ne_zero h_wd h2w
  exact ⟨h_sum, h_prod, h_diff, h_sep⟩

/-- **Theorem 6.9 (`m175_rlc_quad_conjugate_poles_factorization`)**:
    Exact conjugate-pole linear factorization of the complex `RLC` characteristic quadratic
    over `ComplexExt F` for ALL `s : ComplexExt F`:
    `m175_rlc_quad_poly alpha omega_d s = (s - s_plus) * (s - s_minus)`. -/
theorem m175_rlc_quad_conjugate_poles_factorization
    {F : Type u} [OrderedField F]
    (alpha omega_d : F) (s : ComplexExt F) :
    m175_rlc_quad_poly alpha omega_d s =
      (s - m175_rlc_quad_pole_plus alpha omega_d) *
      (s - m175_rlc_quad_pole_minus alpha omega_d) := by
  have hv := m175_rlc_quad_vieta_sum_product_and_pole_separation alpha omega_d
  have h_neg_sum :
      -(m175_rlc_quad_pole_plus alpha omega_d + m175_rlc_quad_pole_minus alpha omega_d) =
      ComplexExt.ofReal (2 * alpha) := by
    rw [hv.1]
    apply ComplexExt.ext
    · exact neg_neg (2 * alpha)
    · exact neg_zero
  apply Eq.symm
  rw [p06_monic_quadratic_factor_expand, h_neg_sum, hv.2.1]
  rfl

/-- **Theorem 6.10 (`m175_rlc_quad_both_conjugate_poles_are_exact_roots`)**:
    Both `s_plus = ⟨-alpha, omega_d⟩` and `s_minus = ⟨-alpha, -omega_d⟩` are exact roots of
    `m175_rlc_quad_poly alpha omega_d`, and form a complex-conjugate pair (`conj s_plus = s_minus`). -/
theorem m175_rlc_quad_both_conjugate_poles_are_exact_roots
    {F : Type u} [OrderedField F]
    (alpha omega_d : F) :
    m175_rlc_quad_poly alpha omega_d (m175_rlc_quad_pole_plus alpha omega_d) = ComplexExt.zero ∧
    m175_rlc_quad_poly alpha omega_d (m175_rlc_quad_pole_minus alpha omega_d) = ComplexExt.zero ∧
    ComplexExt.conj (m175_rlc_quad_pole_plus alpha omega_d) =
      m175_rlc_quad_pole_minus alpha omega_d := by
  refine ⟨?_, ?_, rfl⟩
  · rw [m175_rlc_quad_conjugate_poles_factorization, p06_complex_sub_self, p06_complex_zero_mul]
  · rw [m175_rlc_quad_conjugate_poles_factorization, p06_complex_sub_self, p06_complex_mul_zero]

/-- **Theorem 6.11 (`m175_rlc_quad_resolvent_partial_fraction_decomposition`)**:
    When `omega_d ≠ 0`, the pole separation `s_plus - s_minus` is nonzero with explicit imaginary
    inverse `ComplexExt.inv (s_plus - s_minus) = ⟨0, -(1 / (2 * omega_d))⟩`, and for every
    `s : ComplexExt F`, `(s - s_minus) - (s - s_plus) = s_plus - s_minus`, yielding the unit
    partial-fraction numerator partition of unity
    `ComplexExt.inv (s_plus - s_minus) * ((s - s_minus) - (s - s_plus)) = ComplexExt.one`. -/
theorem m175_rlc_quad_resolvent_partial_fraction_decomposition
    {F : Type u} [OrderedField F]
    (alpha omega_d : F) (h_omega_d : omega_d ≠ 0) (s : ComplexExt F) :
    (m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d) ≠
      ComplexExt.zero ∧
    ComplexExt.inv
      (m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d) =
      ⟨0, -(1 / (2 * omega_d))⟩ ∧
    (s - m175_rlc_quad_pole_minus alpha omega_d) -
      (s - m175_rlc_quad_pole_plus alpha omega_d) =
      m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d ∧
    ComplexExt.inv
      (m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d) *
      ((s - m175_rlc_quad_pole_minus alpha omega_d) -
        (s - m175_rlc_quad_pole_plus alpha omega_d)) =
      ComplexExt.one := by
  have hv := m175_rlc_quad_vieta_sum_product_and_pole_separation alpha omega_d
  have h_ne : m175_rlc_quad_pole_plus alpha omega_d ≠ m175_rlc_quad_pole_minus alpha omega_d :=
    hv.2.2.2 h_omega_d
  have h_diff_ne :
      (m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d) ≠
      ComplexExt.zero :=
    p06_complex_sub_ne_zero_of_ne h_ne
  have h_diff_val :
      m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d =
      ⟨0, 2 * omega_d⟩ := by
    apply ComplexExt.ext
    · exact sub_self (-alpha)
    · show omega_d - (-omega_d) = 2 * omega_d
      rw [sub_eq_add_neg, neg_neg, p06_two_mul]
  have h_inv_val :
      ComplexExt.inv
        (m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d) =
      ⟨0, -(1 / (2 * omega_d))⟩ := by
    rw [h_diff_val]
    apply ComplexExt.ext
    · show (0 : F) / (sq 0 + sq (2 * omega_d)) = 0
      exact p06_zero_div _
    · show (-(2 * omega_d)) / (sq 0 + sq (2 * omega_d)) = -(1 / (2 * omega_d))
      have hsq0 : sq (0 : F) + sq (2 * omega_d) = (2 * omega_d) * (2 * omega_d) := by
        unfold sq
        rw [mul_zero, zero_add]
      rw [hsq0]
      exact p06_neg_div_sq_self (mul_ne_zero two_ne_zero h_omega_d)
  have h_num :
      (s - m175_rlc_quad_pole_minus alpha omega_d) -
        (s - m175_rlc_quad_pole_plus alpha omega_d) =
      m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d :=
    ComplexExt.ext
      (p06_sub_sub_sub_cancel_left s.re (-alpha) (-alpha))
      (p06_sub_sub_sub_cancel_left s.im omega_d (-omega_d))
  have h_part :
      ComplexExt.inv
        (m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d) *
        ((s - m175_rlc_quad_pole_minus alpha omega_d) -
          (s - m175_rlc_quad_pole_plus alpha omega_d)) =
      ComplexExt.one := by
    rw [h_num]
    exact p06_complex_inv_mul_cancel h_diff_ne
  exact ⟨h_diff_ne, h_inv_val, h_num, h_part⟩

/-- **Theorem 6.12 (`m175_rlc_quad_resolvent_exact_inverse_partial_fractions`)**:
    Away from the two conjugate poles (`s ≠ s_plus`, `s ≠ s_minus`) with `omega_d ≠ 0`,
    `m175_rlc_quad_poly alpha omega_d s ≠ ComplexExt.zero` and its exact reciprocal decomposes
    into single-pole partial fractions:
    `inv (P(s)) = inv (s_plus - s_minus) * (inv (s - s_plus) - inv (s - s_minus))`. -/
theorem m175_rlc_quad_resolvent_exact_inverse_partial_fractions
    {F : Type u} [OrderedField F]
    (alpha omega_d : F) (s : ComplexExt F)
    (h_omega_d : omega_d ≠ 0)
    (hs_plus : s ≠ m175_rlc_quad_pole_plus alpha omega_d)
    (hs_minus : s ≠ m175_rlc_quad_pole_minus alpha omega_d) :
    m175_rlc_quad_poly alpha omega_d s ≠ ComplexExt.zero ∧
    ComplexExt.inv (m175_rlc_quad_poly alpha omega_d s) =
      ComplexExt.inv
        (m175_rlc_quad_pole_plus alpha omega_d - m175_rlc_quad_pole_minus alpha omega_d) *
      (ComplexExt.inv (s - m175_rlc_quad_pole_plus alpha omega_d) -
        ComplexExt.inv (s - m175_rlc_quad_pole_minus alpha omega_d)) := by
  have ha : s - m175_rlc_quad_pole_plus alpha omega_d ≠ ComplexExt.zero :=
    p06_complex_sub_ne_zero_of_ne hs_plus
  have hb : s - m175_rlc_quad_pole_minus alpha omega_d ≠ ComplexExt.zero :=
    p06_complex_sub_ne_zero_of_ne hs_minus
  have hfact := m175_rlc_quad_conjugate_poles_factorization alpha omega_d s
  have hpoly_ne : m175_rlc_quad_poly alpha omega_d s ≠ ComplexExt.zero := by
    rw [hfact]
    exact p06_complex_mul_ne_zero ha hb
  refine ⟨hpoly_ne, ?_⟩
  have hpfd := m175_rlc_quad_resolvent_partial_fraction_decomposition alpha omega_d h_omega_d s
  apply p06_complex_eq_of_mul_right_cancel hpoly_ne
  rw [p06_complex_inv_mul_cancel hpoly_ne]
  have h_inner :
      (ComplexExt.inv (s - m175_rlc_quad_pole_plus alpha omega_d) -
        ComplexExt.inv (s - m175_rlc_quad_pole_minus alpha omega_d)) *
      m175_rlc_quad_poly alpha omega_d s =
      (s - m175_rlc_quad_pole_minus alpha omega_d) -
        (s - m175_rlc_quad_pole_plus alpha omega_d) := by
    rw [hfact, p06_complex_sub_mul]
    have h_t1 :
        ComplexExt.inv (s - m175_rlc_quad_pole_plus alpha omega_d) *
          ((s - m175_rlc_quad_pole_plus alpha omega_d) *
            (s - m175_rlc_quad_pole_minus alpha omega_d)) =
        s - m175_rlc_quad_pole_minus alpha omega_d := by
      rw [← p06_complex_mul_assoc, p06_complex_inv_mul_cancel ha, p06_complex_one_mul]
    have h_t2 :
        ComplexExt.inv (s - m175_rlc_quad_pole_minus alpha omega_d) *
          ((s - m175_rlc_quad_pole_plus alpha omega_d) *
            (s - m175_rlc_quad_pole_minus alpha omega_d)) =
        s - m175_rlc_quad_pole_plus alpha omega_d := by
      rw [p06_complex_mul_comm (s - m175_rlc_quad_pole_plus alpha omega_d)
            (s - m175_rlc_quad_pole_minus alpha omega_d),
          ← p06_complex_mul_assoc, p06_complex_inv_mul_cancel hb, p06_complex_one_mul]
    rw [h_t1, h_t2]
  rw [p06_complex_mul_assoc, h_inner, hpfd.2.2.2]

/-- **Theorem 6.13 (`m175_rlc_quad_quality_factor_pole_angle_invariant`)**:
    When `alpha > 0`, `omega_d > 0`, `omega_0 > 0`, and `sq omega_0 = sq alpha + sq omega_d`,
    with damping ratio `zeta = alpha / omega_0` (`m175_rlc_quad_damping_ratio alpha omega_0`)
    and quality factor `Q = omega_0 / (2 * alpha)` (`m175_rlc_quad_quality_factor alpha omega_0`):
    1. `ComplexExt.normSq s_plus = sq omega_0` and `ComplexExt.normSq s_minus = sq omega_0`
    2. `sq zeta + sq (omega_d / omega_0) = 1` (pole-angle unit-circle Pythagorean invariant)
    3. `0 < zeta` and `sq zeta < 1` (strict underdamped regime `0 < ζ² < 1`)
    4. `(2 * zeta) * Q = 1` (`Q = 1 / (2 ζ)`). -/
theorem m175_rlc_quad_quality_factor_pole_angle_invariant
    {F : Type u} [OrderedField F]
    (alpha omega_d omega_0 : F)
    (h_alpha : (0 : F) < alpha)
    (h_omega_d : (0 : F) < omega_d)
    (h_omega_0 : (0 : F) < omega_0)
    (h_omega_0_sq : sq omega_0 = sq alpha + sq omega_d) :
    ComplexExt.normSq (m175_rlc_quad_pole_plus alpha omega_d) = sq omega_0 ∧
    ComplexExt.normSq (m175_rlc_quad_pole_minus alpha omega_d) = sq omega_0 ∧
    sq (m175_rlc_quad_damping_ratio alpha omega_0) + sq (omega_d / omega_0) = 1 ∧
    ((0 : F) < m175_rlc_quad_damping_ratio alpha omega_0 ∧
      sq (m175_rlc_quad_damping_ratio alpha omega_0) < 1) ∧
    (2 * m175_rlc_quad_damping_ratio alpha omega_0) *
      m175_rlc_quad_quality_factor alpha omega_0 = 1 := by
  have hw0_ne : omega_0 ≠ 0 := ne_of_gt h_omega_0
  have ha_ne : alpha ≠ 0 := ne_of_gt h_alpha
  have h2a_ne : 2 * alpha ≠ 0 := mul_ne_zero two_ne_zero ha_ne
  have h_norm_plus : ComplexExt.normSq (m175_rlc_quad_pole_plus alpha omega_d) = sq omega_0 := by
    show sq (-alpha) + sq omega_d = sq omega_0
    rw [p06_sq_neg, h_omega_0_sq]
  have h_norm_minus : ComplexExt.normSq (m175_rlc_quad_pole_minus alpha omega_d) = sq omega_0 := by
    show sq (-alpha) + sq (-omega_d) = sq omega_0
    rw [p06_sq_neg, p06_sq_neg, h_omega_0_sq]
  have h_unit : sq (m175_rlc_quad_damping_ratio alpha omega_0) + sq (omega_d / omega_0) = 1 := by
    unfold m175_rlc_quad_damping_ratio
    have hsq_ne : sq omega_0 ≠ 0 := mul_ne_zero hw0_ne hw0_ne
    apply eq_of_mul_right_cancel hsq_ne
    calc (sq (alpha / omega_0) + sq (omega_d / omega_0)) * sq omega_0
      _ = sq (alpha / omega_0) * sq omega_0 + sq (omega_d / omega_0) * sq omega_0 :=
          add_mul _ _ _
      _ = sq alpha + sq omega_d := by
          rw [p06_sq_div_mul_sq alpha hw0_ne, p06_sq_div_mul_sq omega_d hw0_ne]
      _ = sq omega_0 := h_omega_0_sq.symm
      _ = 1 * sq omega_0 := (one_mul (sq omega_0)).symm
  have h_zeta_pos : (0 : F) < m175_rlc_quad_damping_ratio alpha omega_0 :=
    div_pos h_alpha h_omega_0
  have h_zeta_sq_lt_one : sq (m175_rlc_quad_damping_ratio alpha omega_0) < 1 := by
    have h_sin_pos : (0 : F) < omega_d / omega_0 := div_pos h_omega_d h_omega_0
    have h_sin_sq_pos : (0 : F) < sq (omega_d / omega_0) :=
      sq_pos_of_ne_zero (ne_of_gt h_sin_pos)
    have h_lt := OrderedField.add_lt_add_left h_sin_sq_pos
      (sq (m175_rlc_quad_damping_ratio alpha omega_0))
    rw [add_zero, h_unit] at h_lt
    exact h_lt
  have h_q_rel :
      (2 * m175_rlc_quad_damping_ratio alpha omega_0) *
        m175_rlc_quad_quality_factor alpha omega_0 = 1 := by
    unfold m175_rlc_quad_damping_ratio m175_rlc_quad_quality_factor
    rw [p06_mul_div_assoc 2 alpha omega_0]
    apply eq_of_mul_right_cancel (mul_ne_zero hw0_ne h2a_ne)
    calc (((2 * alpha) / omega_0) * (omega_0 / (2 * alpha))) * (omega_0 * (2 * alpha))
      _ = (((2 * alpha) / omega_0) * omega_0) * ((omega_0 / (2 * alpha)) * (2 * alpha)) :=
          mul_mul_mul_comm _ _ _ _
      _ = (2 * alpha) * omega_0 := by
          rw [div_mul_cancel (2 * alpha) hw0_ne, div_mul_cancel omega_0 h2a_ne]
      _ = omega_0 * (2 * alpha) := mul_comm (2 * alpha) omega_0
      _ = 1 * (omega_0 * (2 * alpha)) := (one_mul _).symm
  exact ⟨h_norm_plus, h_norm_minus, h_unit, ⟨h_zeta_pos, h_zeta_sq_lt_one⟩, h_q_rel⟩

end M175NoOrderingAndQuadraticRoots


/-! ### Source Segment: `part07_complex_tellegen_poynting.lean` -/

/-! ### Part 7: Complex Phasor Circuit Cohomology, Sesquilinear Hermitian Tellegen's Theorem (`∑ V_e * conj(I_e) = 0`) & Discrete Complex Poynting Active/Reactive Power Decomposition -/

section M175ComplexPhasorTellegenAndPoynting

/-! #### Private Constructive Algebraic & Componentwise Helpers on `ComplexExt F` (`p07_*`) -/

private theorem p07_sub_sub_swap {F : Type u} [OrderedField F] (a b c d : F) :
    (a - b) - (c + d) = (a - c) - (b + d) := by
  rw [sub_eq_add_neg a b, sub_eq_add_neg (a + -b) (c + d), neg_add c d,
      add_add_add_comm a (-b) (-c) (-d),
      ← neg_add b d, ← sub_eq_add_neg a c, ← sub_eq_add_neg (a - c) (b + d)]

private theorem p07_sub_add_add_swap {F : Type u} [OrderedField F] (a b c d : F) :
    (a - b) + (c + d) = (a + c) + (d - b) := by
  rw [sub_eq_add_neg a b, add_add_add_comm a (-b) c d, add_comm (-b) d, ← sub_eq_add_neg d b]

private theorem p07_neg_sub_distrib {F : Type u} [OrderedField F] (a b : F) :
    -(a - b) = (-a) - (-b) := by
  rw [sub_eq_add_neg a b, neg_add a (-b), ← sub_eq_add_neg (-a) (-b)]

private theorem p07_sub_eq_add_negC {F : Type u} [OrderedField F] (z w : ComplexExt F) :
    z - w = z + (-w) :=
  ComplexExt.ext (sub_eq_add_neg z.re w.re) (sub_eq_add_neg z.im w.im)

private theorem p07_sub_add_cancelC {F : Type u} [OrderedField F] (z w : ComplexExt F) :
    (z - w) + w = z :=
  ComplexExt.ext (sub_add_cancel z.re w.re) (sub_add_cancel z.im w.im)

private theorem p07_mul_commC {F : Type u} [OrderedField F] (z w : ComplexExt F) :
    z * w = w * z := by
  apply ComplexExt.ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [mul_comm z.re w.re, mul_comm z.im w.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [mul_comm z.re w.im, mul_comm z.im w.re, add_comm]

private theorem p07_mul_assocC {F : Type u} [OrderedField F] (u v w : ComplexExt F) :
    (u * v) * w = u * (v * w) := by
  apply ComplexExt.ext
  · show (u.re * v.re - u.im * v.im) * w.re - (u.re * v.im + u.im * v.re) * w.im =
         u.re * (v.re * w.re - v.im * w.im) - u.im * (v.re * w.im + v.im * w.re)
    rw [sub_mul, add_mul, mul_sub, mul_add,
        add_comm (u.im * (v.re * w.im)) (u.im * (v.im * w.re)),
        ← mul_assoc u.re v.re w.re, ← mul_assoc u.re v.im w.im,
        ← mul_assoc u.im v.im w.re, ← mul_assoc u.im v.re w.im]
    exact p07_sub_sub_swap _ _ _ _
  · show (u.re * v.re - u.im * v.im) * w.im + (u.re * v.im + u.im * v.re) * w.re =
         u.re * (v.re * w.im + v.im * w.re) + u.im * (v.re * w.re - v.im * w.im)
    rw [sub_mul, add_mul, mul_add, mul_sub,
        ← mul_assoc u.re v.re w.im, ← mul_assoc u.re v.im w.re,
        ← mul_assoc u.im v.re w.re, ← mul_assoc u.im v.im w.im]
    exact p07_sub_add_add_swap _ _ _ _

private theorem p07_mul_mul_mul_commC {F : Type u} [OrderedField F]
    (a b c d : ComplexExt F) :
    (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d)
    _ = a * (b * (c * d)) := p07_mul_assocC a b (c * d)
    _ = a * ((b * c) * d) := by rw [← p07_mul_assocC b c d]
    _ = a * ((c * b) * d) := by rw [p07_mul_commC b c]
    _ = a * (c * (b * d)) := by rw [p07_mul_assocC c b d]
    _ = (a * c) * (b * d) := (p07_mul_assocC a c (b * d)).symm

private theorem p07_mul_zeroC {F : Type u} [OrderedField F] (z : ComplexExt F) :
    z * ComplexExt.zero = ComplexExt.zero := by
  apply ComplexExt.ext
  · show z.re * 0 - z.im * 0 = 0
    rw [mul_zero, mul_zero, sub_self]
  · show z.re * 0 + z.im * 0 = 0
    rw [mul_zero, mul_zero, add_zero]

private theorem p07_mul_addC {F : Type u} [OrderedField F] (u v w : ComplexExt F) :
    u * (v + w) = u * v + u * w := by
  apply ComplexExt.ext
  · show u.re * (v.re + w.re) - u.im * (v.im + w.im) =
         (u.re * v.re - u.im * v.im) + (u.re * w.re - u.im * w.im)
    rw [mul_add, mul_add]
    exact (sub_add_sub_comm _ _ _ _).symm
  · show u.re * (v.im + w.im) + u.im * (v.re + w.re) =
         (u.re * v.im + u.im * v.re) + (u.re * w.im + u.im * w.re)
    rw [mul_add, mul_add]
    exact add_add_add_comm _ _ _ _

private theorem p07_mul_negC {F : Type u} [OrderedField F] (u v : ComplexExt F) :
    u * (-v) = -(u * v) := by
  apply ComplexExt.ext
  · show u.re * (-v.re) - u.im * (-v.im) = -(u.re * v.re - u.im * v.im)
    rw [mul_neg, mul_neg, ← p07_neg_sub_distrib]
  · show u.re * (-v.im) + u.im * (-v.re) = -(u.re * v.im + u.im * v.re)
    rw [mul_neg, mul_neg, ← neg_add]

private theorem p07_mul_subC {F : Type u} [OrderedField F] (u v w : ComplexExt F) :
    u * (v - w) = u * v - u * w := by
  rw [p07_sub_eq_add_negC v w, p07_mul_addC, p07_mul_negC, ← p07_sub_eq_add_negC]

private theorem p07_sub_mulC {F : Type u} [OrderedField F] (u v w : ComplexExt F) :
    (u - v) * w = u * w - v * w := by
  rw [p07_mul_commC (u - v) w, p07_mul_subC, p07_mul_commC w u, p07_mul_commC w v]

private theorem p07_conj_zero {F : Type u} [OrderedField F] :
    ComplexExt.conj (ComplexExt.zero : ComplexExt F) = ComplexExt.zero :=
  ComplexExt.ext rfl neg_zero

private theorem p07_conj_conj {F : Type u} [OrderedField F] (z : ComplexExt F) :
    ComplexExt.conj (ComplexExt.conj z) = z :=
  ComplexExt.ext rfl (neg_neg z.im)

private theorem p07_conj_sub {F : Type u} [OrderedField F] (z w : ComplexExt F) :
    ComplexExt.conj (z - w) = ComplexExt.conj z - ComplexExt.conj w :=
  ComplexExt.ext rfl (p07_neg_sub_distrib z.im w.im)

private theorem p07_conj_mul {F : Type u} [OrderedField F] (z w : ComplexExt F) :
    ComplexExt.conj (z * w) = ComplexExt.conj z * ComplexExt.conj w := by
  apply ComplexExt.ext
  · show z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [neg_mul_neg]
  · show -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [mul_neg, neg_mul, neg_add]

private theorem p07_conj_ite_zero {F : Type u} [OrderedField F]
    (p : Prop) [inst : Decidable p] (z : ComplexExt F) :
    ComplexExt.conj (if p then z else ComplexExt.zero) =
      if p then ComplexExt.conj z else ComplexExt.zero := by
  cases inst with
  | isFalse _ => exact p07_conj_zero
  | isTrue _  => rfl

private theorem p07_ite_re {F : Type u} [OrderedField F]
    (p : Prop) [inst : Decidable p] (z : ComplexExt F) :
    (if p then z else ComplexExt.zero).re = if p then z.re else 0 := by
  cases inst with
  | isFalse _ => rfl
  | isTrue _  => rfl

private theorem p07_ite_im {F : Type u} [OrderedField F]
    (p : Prop) [inst : Decidable p] (z : ComplexExt F) :
    (if p then z else ComplexExt.zero).im = if p then z.im else 0 := by
  cases inst with
  | isFalse _ => rfl
  | isTrue _  => rfl

private theorem p07_mul_ite_zeroC {F : Type u} [OrderedField F]
    (p : Prop) [inst : Decidable p] (c x : ComplexExt F) :
    c * (if p then x else ComplexExt.zero) = if p then c * x else ComplexExt.zero := by
  cases inst with
  | isFalse _ => exact p07_mul_zeroC c
  | isTrue _  => rfl

private theorem p07_mul_conj_self {F : Type u} [OrderedField F] (z : ComplexExt F) :
    z * ComplexExt.conj z = ComplexExt.ofReal (ComplexExt.normSq z) := by
  apply ComplexExt.ext
  · show z.re * z.re - z.im * (-z.im) = sq z.re + sq z.im
    unfold sq
    rw [mul_neg, sub_eq_add_neg, neg_neg]
  · show z.re * (-z.im) + z.im * z.re = 0
    rw [mul_neg, mul_comm z.im z.re, neg_add_cancel]

private theorem p07_mul_ofReal_right {F : Type u} [OrderedField F]
    (z : ComplexExt F) (r : F) :
    z * ComplexExt.ofReal r = ⟨z.re * r, z.im * r⟩ := by
  apply ComplexExt.ext
  · show z.re * r - z.im * 0 = z.re * r
    rw [mul_zero, sub_zero]
  · show z.re * 0 + z.im * r = z.im * r
    rw [mul_zero, zero_add]

private theorem p07_normSq_conj {F : Type u} [OrderedField F] (z : ComplexExt F) :
    ComplexExt.normSq (ComplexExt.conj z) = ComplexExt.normSq z := by
  unfold ComplexExt.normSq ComplexExt.conj sq
  dsimp
  rw [neg_mul_neg]

private theorem p07_normSq_nonneg {F : Type u} [OrderedField F] (z : ComplexExt F) :
    (0 : F) ≤ ComplexExt.normSq z :=
  add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)

private theorem p07_not_pos_and_le_zero {F : Type u} [OrderedField F]
    {x : F} (hpos : (0 : F) < x) (hle : x ≤ 0) : False := by
  cases (le_iff_lt_or_eq x 0).mp hle with
  | inl hlt => exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans hpos hlt)
  | inr heq =>
    rw [heq] at hpos
    exact OrderedField.lt_irrefl 0 hpos

private theorem p07_eq_zero_of_normSq_le_zero {F : Type u} [OrderedField F]
    {z : ComplexExt F} (hle : ComplexExt.normSq z ≤ 0) :
    z = ComplexExt.zero := by
  have hre0 : z.re = 0 := by
    cases OrderedField.lt_trichotomy z.re 0 with
    | inl hlt =>
      have hne : z.re ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
      have hpos : (0 : F) < ComplexExt.normSq z :=
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg z.im)
      exact False.elim (p07_not_pos_and_le_zero hpos hle)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hpos : (0 : F) < ComplexExt.normSq z :=
          add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hgt)) (sq_nonneg z.im)
        exact False.elim (p07_not_pos_and_le_zero hpos hle)
  have him0 : z.im = 0 := by
    cases OrderedField.lt_trichotomy z.im 0 with
    | inl hlt =>
      have hne : z.im ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
      have hpos : (0 : F) < ComplexExt.normSq z :=
        add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero hne)
      exact False.elim (p07_not_pos_and_le_zero hpos hle)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hpos : (0 : F) < ComplexExt.normSq z :=
          add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero (ne_of_gt hgt))
        exact False.elim (p07_not_pos_and_le_zero hpos hle)
  exact ComplexExt.ext hre0 him0

/-! #### 1. Complex Finite Summation (`m175_phasor_finSumC`) & Conjugation / Fubini Algebra -/

/-- Componentwise finite sum over `ComplexExt F`, inheriting all constructive `finSum` laws
    from Module 2 directly via `ComplexExt.ext`. -/
def m175_phasor_finSumC {F : Type u} [OrderedField F]
    (n : Nat) (f : Fin n → ComplexExt F) : ComplexExt F :=
  ⟨finSum n (fun k => (f k).re), finSum n (fun k => (f k).im)⟩

private theorem p07_finSumC_congr {F : Type u} [OrderedField F] {n : Nat}
    {f g : Fin n → ComplexExt F} (h : ∀ k : Fin n, f k = g k) :
    m175_phasor_finSumC n f = m175_phasor_finSumC n g :=
  ComplexExt.ext
    (finSum_congr (fun k => congrArg ComplexExt.re (h k)))
    (finSum_congr (fun k => congrArg ComplexExt.im (h k)))

private theorem p07_finSumC_zero {F : Type u} [OrderedField F] (n : Nat) :
    m175_phasor_finSumC n (fun _ => (ComplexExt.zero : ComplexExt F)) = ComplexExt.zero :=
  ComplexExt.ext (finSum_zero n) (finSum_zero n)

private theorem p07_mul_finSumC {F : Type u} [OrderedField F]
    (n : Nat) (c : ComplexExt F) (f : Fin n → ComplexExt F) :
    c * m175_phasor_finSumC n f = m175_phasor_finSumC n (fun k => c * f k) := by
  apply ComplexExt.ext
  · show c.re * finSum n (fun k => (f k).re) - c.im * finSum n (fun k => (f k).im) =
         finSum n (fun k => c.re * (f k).re - c.im * (f k).im)
    rw [mul_finSum, mul_finSum, ← finSum_sub]
  · show c.re * finSum n (fun k => (f k).im) + c.im * finSum n (fun k => (f k).re) =
         finSum n (fun k => c.re * (f k).im + c.im * (f k).re)
    rw [mul_finSum, mul_finSum, ← finSum_add]

private theorem p07_finSumC_ite_eq {F : Type u} [OrderedField F]
    (n : Nat) (v0 : Fin n) (g : Fin n → ComplexExt F) :
    m175_phasor_finSumC n (fun v => if v0 = v then g v else ComplexExt.zero) = g v0 := by
  apply ComplexExt.ext
  · calc finSum n (fun v => (if v0 = v then g v else ComplexExt.zero).re)
      _ = finSum n (fun v => if v0 = v then (g v).re else 0) :=
          finSum_congr (fun v => p07_ite_re (v0 = v) (g v))
      _ = (g v0).re := finSum_ite_eq n v0 (fun v => (g v).re)
  · calc finSum n (fun v => (if v0 = v then g v else ComplexExt.zero).im)
      _ = finSum n (fun v => if v0 = v then (g v).im else 0) :=
          finSum_congr (fun v => p07_ite_im (v0 = v) (g v))
      _ = (g v0).im := finSum_ite_eq n v0 (fun v => (g v).im)

/-- **Theorem 7.1 (`m175_phasor_finSumC_re_im`)**:
    Real and imaginary parts commute identically with `m175_phasor_finSumC`. -/
theorem m175_phasor_finSumC_re_im {F : Type u} [OrderedField F]
    (n : Nat) (f : Fin n → ComplexExt F) :
    (m175_phasor_finSumC n f).re = finSum n (fun k => (f k).re) ∧
    (m175_phasor_finSumC n f).im = finSum n (fun k => (f k).im) :=
  ⟨rfl, rfl⟩

/-- **Theorem 7.2 (`m175_phasor_finSumC_conj`)**:
    Complex conjugation is an exact additive automorphism over finite phasor sums:
    `conj (∑_k f_k) = ∑_k conj(f_k)`. -/
theorem m175_phasor_finSumC_conj {F : Type u} [OrderedField F]
    (n : Nat) (f : Fin n → ComplexExt F) :
    ComplexExt.conj (m175_phasor_finSumC n f) =
      m175_phasor_finSumC n (fun k => ComplexExt.conj (f k)) :=
  ComplexExt.ext rfl (finSum_neg n (fun k => (f k).im)).symm

/-- **Theorem 7.3 (`m175_phasor_finSumC_add_sub`)**:
    Exact additive and subtractive linearity of `m175_phasor_finSumC`. -/
theorem m175_phasor_finSumC_add_sub {F : Type u} [OrderedField F]
    (n : Nat) (f g : Fin n → ComplexExt F) :
    m175_phasor_finSumC n (fun k => f k + g k) =
      m175_phasor_finSumC n f + m175_phasor_finSumC n g ∧
    m175_phasor_finSumC n (fun k => f k - g k) =
      m175_phasor_finSumC n f - m175_phasor_finSumC n g :=
  ⟨ComplexExt.ext (finSum_add n _ _) (finSum_add n _ _),
   ComplexExt.ext (finSum_sub n _ _) (finSum_sub n _ _)⟩

/-- **Theorem 7.4 (`m175_phasor_finSumC_comm`)**:
    Double-sum Fubini commutation for complex phasor arrays over `Fin n × Fin m`. -/
theorem m175_phasor_finSumC_comm {F : Type u} [OrderedField F]
    (n m : Nat) (f : Fin n → Fin m → ComplexExt F) :
    m175_phasor_finSumC n (fun i => m175_phasor_finSumC m (fun j => f i j)) =
      m175_phasor_finSumC m (fun j => m175_phasor_finSumC n (fun i => f i j)) :=
  ComplexExt.ext
    (finSum_comm n m (fun i j => (f i j).re))
    (finSum_comm n m (fun i j => (f i j).im))

/-! #### 2. Complex Phasor Divergence & Coboundary Operators on `CircuitGraph V E` -/

/-- Complex phasor nodal boundary (divergence) operator `∂₁ I_branch` on `CircuitGraph V E`. -/
def m175_phasor_divergenceC {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (I_branch : Fin E → ComplexExt F) (v : Fin V) : ComplexExt F :=
  m175_phasor_finSumC E (fun e =>
    (if G.src e = v then I_branch e else ComplexExt.zero) -
    (if G.dst e = v then I_branch e else ComplexExt.zero))

/-- Complex phasor branch coboundary (potential-drop) operator `d⁰ Phi_node` on `CircuitGraph V E`. -/
def m175_phasor_coboundaryC {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (Phi_node : Fin V → ComplexExt F) (e : Fin E) : ComplexExt F :=
  Phi_node (G.src e) - Phi_node (G.dst e)

/-- **Theorem 7.5 (`m175_phasor_divergenceC_coboundaryC_re_im`)**:
    Complex phasor divergence and coboundary decompose cleanly into the real Module-4
    `divergence` and `coboundary` operators acting separately on in-phase (`.re`) and
    quadrature (`.im`) components. -/
theorem m175_phasor_divergenceC_coboundaryC_re_im {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E)
    (I_branch : Fin E → ComplexExt F) (Phi_node : Fin V → ComplexExt F)
    (v : Fin V) (e : Fin E) :
    (m175_phasor_divergenceC G I_branch v).re =
      divergence G (fun k => (I_branch k).re) v ∧
    (m175_phasor_divergenceC G I_branch v).im =
      divergence G (fun k => (I_branch k).im) v ∧
    (m175_phasor_coboundaryC G Phi_node e).re =
      coboundary G (fun w => (Phi_node w).re) e ∧
    (m175_phasor_coboundaryC G Phi_node e).im =
      coboundary G (fun w => (Phi_node w).im) e := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · apply finSum_congr
    intro k
    show (if G.src k = v then I_branch k else ComplexExt.zero).re -
         (if G.dst k = v then I_branch k else ComplexExt.zero).re =
         (if G.src k = v then (I_branch k).re else 0) -
         (if G.dst k = v then (I_branch k).re else 0)
    rw [p07_ite_re, p07_ite_re]
  · apply finSum_congr
    intro k
    show (if G.src k = v then I_branch k else ComplexExt.zero).im -
         (if G.dst k = v then I_branch k else ComplexExt.zero).im =
         (if G.src k = v then (I_branch k).im else 0) -
         (if G.dst k = v then (I_branch k).im else 0)
    rw [p07_ite_im, p07_ite_im]

/-- **Theorem 7.6 (`m175_phasor_global_charge_conservationC`)**:
    For every complex branch phasor field `I_branch` on any `CircuitGraph V E`, the sum of
    complex nodal divergences across all `V` nodes vanishes identically (`∑_v ∂₁ I_branch(v) = 0`). -/
theorem m175_phasor_global_charge_conservationC {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (I_branch : Fin E → ComplexExt F) :
    m175_phasor_finSumC V (m175_phasor_divergenceC G I_branch) = ComplexExt.zero := by
  apply ComplexExt.ext
  · calc finSum V (fun v => (m175_phasor_divergenceC G I_branch v).re)
      _ = finSum V (divergence G (fun e => (I_branch e).re)) :=
          finSum_congr (fun v => by
            apply finSum_congr
            intro k
            show (if G.src k = v then I_branch k else ComplexExt.zero).re -
                 (if G.dst k = v then I_branch k else ComplexExt.zero).re =
                 (if G.src k = v then (I_branch k).re else 0) -
                 (if G.dst k = v then (I_branch k).re else 0)
            rw [p07_ite_re, p07_ite_re])
      _ = 0 := finSum_divergence_zero G (fun e => (I_branch e).re)
  · calc finSum V (fun v => (m175_phasor_divergenceC G I_branch v).im)
      _ = finSum V (divergence G (fun e => (I_branch e).im)) :=
          finSum_congr (fun v => by
            apply finSum_congr
            intro k
            show (if G.src k = v then I_branch k else ComplexExt.zero).im -
                 (if G.dst k = v then I_branch k else ComplexExt.zero).im =
                 (if G.src k = v then (I_branch k).im else 0) -
                 (if G.dst k = v then (I_branch k).im else 0)
            rw [p07_ite_im, p07_ite_im])
      _ = 0 := finSum_divergence_zero G (fun e => (I_branch e).im)

/-- **Theorem 7.7 (`m175_phasor_conj_commutes_with_divergenceC`)**:
    Complex conjugation commutes with the graph divergence operator `m175_phasor_divergenceC`
    because graph incidence coefficients belong to `{+1, -1, 0} ⊂ F`:
    `conj (divergenceC G I_branch v) = divergenceC G (conj ∘ I_branch) v`. -/
theorem m175_phasor_conj_commutes_with_divergenceC {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (I_branch : Fin E → ComplexExt F) (v : Fin V) :
    ComplexExt.conj (m175_phasor_divergenceC G I_branch v) =
      m175_phasor_divergenceC G (fun e => ComplexExt.conj (I_branch e)) v := by
  unfold m175_phasor_divergenceC
  rw [m175_phasor_finSumC_conj]
  apply p07_finSumC_congr
  intro e
  rw [p07_conj_sub, p07_conj_ite_zero, p07_conj_ite_zero]

/-- **Theorem 7.8 (`m175_phasor_kcl_conj_invariance`)**:
    **Conjugate-Current KCL Invariance**: Whenever a complex phasor branch current `I_branch`
    satisfies KCL (`∀ v, divergenceC G I_branch v = 0`), its complex-conjugate current field
    `fun e => conj (I_branch e)` automatically satisfies KCL as well! -/
theorem m175_phasor_kcl_conj_invariance {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (I_branch : Fin E → ComplexExt F)
    (h_kcl : ∀ v : Fin V, m175_phasor_divergenceC G I_branch v = ComplexExt.zero) :
    ∀ v : Fin V,
      m175_phasor_divergenceC G (fun e => ComplexExt.conj (I_branch e)) v = ComplexExt.zero := by
  intro v
  rw [← m175_phasor_conj_commutes_with_divergenceC, h_kcl v]
  exact p07_conj_zero

/-! #### 3. Sesquilinear Hermitian Inner Product, Green-Gauss Adjointness & Complex Tellegen's Theorem -/

/-- Sesquilinear Hermitian inner product (total complex power pairing)
    `⟨V, I⟩_H = ∑_e V_e * conj(I_e)` on `Fin n → ComplexExt F`. -/
def m175_phasor_hermitian_dot {F : Type u} [OrderedField F] {n : Nat}
    (V_vec I_vec : Fin n → ComplexExt F) : ComplexExt F :=
  m175_phasor_finSumC n (fun e => V_vec e * ComplexExt.conj (I_vec e))

/-- **Theorem 7.9 (`m175_phasor_hermitian_dot_conj_symm`)**:
    Hermitian conjugate symmetry of the complex power inner product:
    `conj ⟨V, I⟩_H = ⟨I, V⟩_H`. -/
theorem m175_phasor_hermitian_dot_conj_symm {F : Type u} [OrderedField F] {n : Nat}
    (V_vec I_vec : Fin n → ComplexExt F) :
    ComplexExt.conj (m175_phasor_hermitian_dot V_vec I_vec) =
      m175_phasor_hermitian_dot I_vec V_vec := by
  unfold m175_phasor_hermitian_dot
  rw [m175_phasor_finSumC_conj]
  apply p07_finSumC_congr
  intro e
  rw [p07_conj_mul, p07_conj_conj, p07_mul_commC]

/-- **Theorem 7.10 (`m175_phasor_hermitian_green_gauss`)**:
    **Sesquilinear Hermitian Discrete Green-Gauss Adjoint Identity**:
    `⟨d⁰ Phi_node, I_branch⟩_H = ∑_{v=0}^{V-1} Phi_node(v) * conj(∂₁ I_branch(v))`,
    derived purely from double-sum Fubini commutation (`m175_phasor_finSumC_comm`) and
    conjugate-divergence commutation (`m175_phasor_conj_commutes_with_divergenceC`). -/
theorem m175_phasor_hermitian_green_gauss {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E)
    (Phi_node : Fin V → ComplexExt F) (I_branch : Fin E → ComplexExt F) :
    m175_phasor_hermitian_dot (m175_phasor_coboundaryC G Phi_node) I_branch =
      m175_phasor_finSumC V
        (fun v => Phi_node v * ComplexExt.conj (m175_phasor_divergenceC G I_branch v)) := by
  apply Eq.symm
  calc m175_phasor_finSumC V
        (fun v => Phi_node v * ComplexExt.conj (m175_phasor_divergenceC G I_branch v))
    _ = m175_phasor_finSumC V (fun v =>
          m175_phasor_finSumC E (fun e =>
            (if G.src e = v then Phi_node v * ComplexExt.conj (I_branch e) else ComplexExt.zero) -
            (if G.dst e = v then Phi_node v * ComplexExt.conj (I_branch e) else ComplexExt.zero))) := by
        apply p07_finSumC_congr
        intro v
        rw [m175_phasor_conj_commutes_with_divergenceC]
        unfold m175_phasor_divergenceC
        rw [p07_mul_finSumC]
        apply p07_finSumC_congr
        intro e
        rw [p07_mul_subC, p07_mul_ite_zeroC, p07_mul_ite_zeroC]
    _ = m175_phasor_finSumC E (fun e =>
          m175_phasor_finSumC V (fun v =>
            (if G.src e = v then Phi_node v * ComplexExt.conj (I_branch e) else ComplexExt.zero) -
            (if G.dst e = v then Phi_node v * ComplexExt.conj (I_branch e) else ComplexExt.zero))) :=
        m175_phasor_finSumC_comm V E _
    _ = m175_phasor_hermitian_dot (m175_phasor_coboundaryC G Phi_node) I_branch := by
        unfold m175_phasor_hermitian_dot m175_phasor_coboundaryC
        apply p07_finSumC_congr
        intro e
        rw [(m175_phasor_finSumC_add_sub V _ _).2,
            p07_finSumC_ite_eq V (G.src e),
            p07_finSumC_ite_eq V (G.dst e),
            ← p07_sub_mulC]

/-- **Theorem 7.11 (`m175_phasor_sesquilinear_tellegen_orthogonality`)**:
    **Sesquilinear Hermitian Tellegen's Theorem**:
    Whenever complex current phasors `I_branch` satisfy KCL (`∀ v, divergenceC G I_branch v = 0`)
    and complex voltage phasors `V_branch` satisfy KVL (`∀ e, V_branch e = coboundaryC G Phi_node e`),
    total complex apparent power and conjugate apparent power vanish identically:
    `⟨V_branch, I_branch⟩_H = 0` AND `⟨I_branch, V_branch⟩_H = 0`. -/
theorem m175_phasor_sesquilinear_tellegen_orthogonality {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (Phi_node : Fin V → ComplexExt F)
    (V_branch I_branch : Fin E → ComplexExt F)
    (h_kcl : ∀ v : Fin V, m175_phasor_divergenceC G I_branch v = ComplexExt.zero)
    (h_kvl : ∀ e : Fin E, V_branch e = m175_phasor_coboundaryC G Phi_node e) :
    m175_phasor_hermitian_dot V_branch I_branch = ComplexExt.zero ∧
    m175_phasor_hermitian_dot I_branch V_branch = ComplexExt.zero := by
  have h_vi : m175_phasor_hermitian_dot V_branch I_branch = ComplexExt.zero := by
    calc m175_phasor_hermitian_dot V_branch I_branch
      _ = m175_phasor_hermitian_dot (m175_phasor_coboundaryC G Phi_node) I_branch :=
          p07_finSumC_congr (fun e => by rw [h_kvl e])
      _ = m175_phasor_finSumC V
            (fun v => Phi_node v * ComplexExt.conj (m175_phasor_divergenceC G I_branch v)) :=
          m175_phasor_hermitian_green_gauss G Phi_node I_branch
      _ = m175_phasor_finSumC V (fun _ => (ComplexExt.zero : ComplexExt F)) :=
          p07_finSumC_congr (fun v => by rw [h_kcl v, p07_conj_zero, p07_mul_zeroC])
      _ = ComplexExt.zero := p07_finSumC_zero V
  have h_iv : m175_phasor_hermitian_dot I_branch V_branch = ComplexExt.zero := by
    rw [← m175_phasor_hermitian_dot_conj_symm V_branch I_branch, h_vi]
    exact p07_conj_zero
  exact ⟨h_vi, h_iv⟩

/-- **Theorem 7.12 (`m175_phasor_faraday_emf_tellegen`)**:
    **Complex Phasor Faraday-Tellegen Balance**:
    Under divergence-free KCL (`∀ v, divergenceC G I_branch v = 0`) and non-conservative AC
    Faraday induction `V_branch e = coboundaryC G Phi_node e - E_emf e` (where `E_emf e = i ω Φ_mag,e`),
    total branch complex power plus induced magnetic-flux EMF complex power vanishes identically:
    `⟨V_branch, I_branch⟩_H + ⟨E_emf, I_branch⟩_H = 0`. -/
theorem m175_phasor_faraday_emf_tellegen {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (Phi_node : Fin V → ComplexExt F)
    (V_branch E_emf I_branch : Fin E → ComplexExt F)
    (h_kcl : ∀ v : Fin V, m175_phasor_divergenceC G I_branch v = ComplexExt.zero)
    (h_faraday : ∀ e : Fin E, V_branch e = m175_phasor_coboundaryC G Phi_node e - E_emf e) :
    m175_phasor_hermitian_dot V_branch I_branch +
      m175_phasor_hermitian_dot E_emf I_branch = ComplexExt.zero := by
  have h_sub :
      m175_phasor_hermitian_dot V_branch I_branch =
        m175_phasor_hermitian_dot (m175_phasor_coboundaryC G Phi_node) I_branch -
        m175_phasor_hermitian_dot E_emf I_branch := by
    unfold m175_phasor_hermitian_dot
    calc m175_phasor_finSumC E (fun e => V_branch e * ComplexExt.conj (I_branch e))
      _ = m175_phasor_finSumC E (fun e =>
            m175_phasor_coboundaryC G Phi_node e * ComplexExt.conj (I_branch e) -
            E_emf e * ComplexExt.conj (I_branch e)) :=
          p07_finSumC_congr (fun e => by rw [h_faraday e, p07_sub_mulC])
      _ = m175_phasor_finSumC E
            (fun e => m175_phasor_coboundaryC G Phi_node e * ComplexExt.conj (I_branch e)) -
          m175_phasor_finSumC E
            (fun e => E_emf e * ComplexExt.conj (I_branch e)) :=
          (m175_phasor_finSumC_add_sub E _ _).2
  rw [h_sub, p07_sub_add_cancelC]
  exact (m175_phasor_sesquilinear_tellegen_orthogonality G Phi_node
    (m175_phasor_coboundaryC G Phi_node) I_branch h_kcl (fun _ => rfl)).1

/-! #### 4. Branch Complex Power Decomposition & Discrete Complex Poynting Network Theorems -/

/-- **Theorem 7.13 (`m175_phasor_apparent_power_normSq_multiplicative`)**:
    **AC Power Triangle / Brahmagupta–Fibonacci Identity**:
    For any branch voltage phasor `V_e` and current phasor `I_e`, the complex power
    `S_e = V_e * conj(I_e)` satisfies `P_e² + Q_e² = |S_e|² = |V_e|² * |I_e|²`. -/
theorem m175_phasor_apparent_power_normSq_multiplicative {F : Type u} [OrderedField F]
    (V_e I_e : ComplexExt F) :
    ComplexExt.normSq (V_e * ComplexExt.conj I_e) =
      ComplexExt.normSq V_e * ComplexExt.normSq I_e := by
  have h_prod :
      ComplexExt.ofReal (ComplexExt.normSq (V_e * ComplexExt.conj I_e)) =
        ⟨ComplexExt.normSq V_e * ComplexExt.normSq I_e, 0⟩ := by
    calc ComplexExt.ofReal (ComplexExt.normSq (V_e * ComplexExt.conj I_e))
      _ = (V_e * ComplexExt.conj I_e) * ComplexExt.conj (V_e * ComplexExt.conj I_e) :=
          (p07_mul_conj_self _).symm
      _ = (V_e * ComplexExt.conj I_e) * (ComplexExt.conj V_e * ComplexExt.conj (ComplexExt.conj I_e)) := by
          rw [p07_conj_mul]
      _ = (V_e * ComplexExt.conj V_e) * (ComplexExt.conj I_e * ComplexExt.conj (ComplexExt.conj I_e)) :=
          p07_mul_mul_mul_commC _ _ _ _
      _ = ComplexExt.ofReal (ComplexExt.normSq V_e) *
            ComplexExt.ofReal (ComplexExt.normSq (ComplexExt.conj I_e)) := by
          rw [p07_mul_conj_self V_e, p07_mul_conj_self (ComplexExt.conj I_e)]
      _ = ⟨ComplexExt.normSq V_e * ComplexExt.normSq I_e, 0⟩ := by
          rw [p07_normSq_conj, p07_mul_ofReal_right]
          dsimp [ComplexExt.ofReal]
          rw [zero_mul]
  exact congrArg ComplexExt.re h_prod

/-- **Theorem 7.14 (`m175_phasor_admittance_branch_complex_power`)**:
    For a linear AC admittance branch with parallel conductance `G_e`, capacitive susceptance
    `ω * C_e`, and inductive susceptance `B_Le` (`I_e = ⟨G_e, ω * C_e - B_Le⟩ * V_e`),
    complex branch power decomposes identically into active Joule dissipation `G_e |V_e|²`
    and reactive magnetic-minus-electric power `(B_Le - ω * C_e) |V_e|²`:
    `V_e * conj(I_e) = ⟨G_e * normSq V_e, (B_Le - ω * C_e) * normSq V_e⟩`. -/
theorem m175_phasor_admittance_branch_complex_power {F : Type u} [OrderedField F]
    (G_e ω C_e B_Le : F) (V_e I_e : ComplexExt F)
    (h_adm : I_e = (⟨G_e, ω * C_e - B_Le⟩ : ComplexExt F) * V_e) :
    V_e * ComplexExt.conj I_e =
      ⟨G_e * ComplexExt.normSq V_e, (B_Le - ω * C_e) * ComplexExt.normSq V_e⟩ := by
  let Y : ComplexExt F := ⟨G_e, ω * C_e - B_Le⟩
  calc V_e * ComplexExt.conj I_e
    _ = V_e * ComplexExt.conj (Y * V_e) := by rw [h_adm]
    _ = V_e * (ComplexExt.conj Y * ComplexExt.conj V_e) := by rw [p07_conj_mul]
    _ = (V_e * ComplexExt.conj Y) * ComplexExt.conj V_e := (p07_mul_assocC _ _ _).symm
    _ = (ComplexExt.conj Y * V_e) * ComplexExt.conj V_e := by rw [p07_mul_commC V_e (ComplexExt.conj Y)]
    _ = ComplexExt.conj Y * (V_e * ComplexExt.conj V_e) := p07_mul_assocC _ _ _
    _ = ComplexExt.conj Y * ComplexExt.ofReal (ComplexExt.normSq V_e) := by rw [p07_mul_conj_self]
    _ = ⟨(ComplexExt.conj Y).re * ComplexExt.normSq V_e,
         (ComplexExt.conj Y).im * ComplexExt.normSq V_e⟩ := p07_mul_ofReal_right _ _
    _ = ⟨G_e * ComplexExt.normSq V_e, (B_Le - ω * C_e) * ComplexExt.normSq V_e⟩ := by
        apply ComplexExt.ext
        · rfl
        · show (-(ω * C_e - B_Le)) * ComplexExt.normSq V_e =
               (B_Le - ω * C_e) * ComplexExt.normSq V_e
          rw [neg_sub]

/-- **Theorem 7.15 (`m175_phasor_impedance_branch_complex_power`)**:
    Dual series-impedance branch (`V_e = ⟨R_e, ω * L_e - X_Ce⟩ * I_e`) complex power decomposition:
    `V_e * conj(I_e) = ⟨R_e * normSq I_e, (ω * L_e - X_Ce) * normSq I_e⟩`. -/
theorem m175_phasor_impedance_branch_complex_power {F : Type u} [OrderedField F]
    (R_e ω L_e X_Ce : F) (V_e I_e : ComplexExt F)
    (h_imp : V_e = (⟨R_e, ω * L_e - X_Ce⟩ : ComplexExt F) * I_e) :
    V_e * ComplexExt.conj I_e =
      ⟨R_e * ComplexExt.normSq I_e, (ω * L_e - X_Ce) * ComplexExt.normSq I_e⟩ := by
  let Z : ComplexExt F := ⟨R_e, ω * L_e - X_Ce⟩
  calc V_e * ComplexExt.conj I_e
    _ = (Z * I_e) * ComplexExt.conj I_e := by rw [h_imp]
    _ = Z * (I_e * ComplexExt.conj I_e) := p07_mul_assocC _ _ _
    _ = Z * ComplexExt.ofReal (ComplexExt.normSq I_e) := by rw [p07_mul_conj_self]
    _ = ⟨R_e * ComplexExt.normSq I_e, (ω * L_e - X_Ce) * ComplexExt.normSq I_e⟩ :=
        p07_mul_ofReal_right Z (ComplexExt.normSq I_e)

/-- **Theorem 7.16 (`m175_phasor_complex_poynting_network_balance`)**:
    **Discrete Complex Poynting Active/Reactive Power Balance & Resonance Theorem**:
    On ANY `CircuitGraph V E` with nodal port KCL (`I_inj v = divergenceC G I_branch v`),
    branch KVL (`V_branch e = coboundaryC G Phi e`), parallel RLC branch admittances
    `I_branch e = ⟨G_e e, ω * C_e e - B_Le e⟩ * V_branch e`, and total delivered port complex power
    `S_in = ∑_v Phi(v) * conj(I_inj(v))`:
    1. **Active Joule Power Identity**: `S_in.re = ∑_e G_e(e) * |V_branch(e)|²`,
    2. **Reactive Magnetic-minus-Electric Power Identity**:
       `S_in.im = ∑_e (B_Le(e) - ω * C_e(e)) * |V_branch(e)|²`,
    3. **Emergent AC Passivity** (zero assumed energy conservation!):
       `(∀ e, 0 ≤ G_e e) → 0 ≤ S_in.re`,
    4. **Whole-Network AC Resonance Criterion**:
       `S_in.im = 0 ↔ ∑_e B_Le(e) * |V_branch(e)|² = ∑_e (ω * C_e(e)) * |V_branch(e)|²`. -/
theorem m175_phasor_complex_poynting_network_balance {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E)
    (Phi : Fin V → ComplexExt F)
    (I_inj : Fin V → ComplexExt F)
    (V_branch I_branch : Fin E → ComplexExt F)
    (G_e C_e B_Le : Fin E → F) (ω : F)
    (S_in : ComplexExt F)
    (h_port_kcl : ∀ v : Fin V, I_inj v = m175_phasor_divergenceC G I_branch v)
    (h_kvl : ∀ e : Fin E, V_branch e = m175_phasor_coboundaryC G Phi e)
    (h_adm : ∀ e : Fin E, I_branch e = (⟨G_e e, ω * C_e e - B_Le e⟩ : ComplexExt F) * V_branch e)
    (h_Sin : S_in = m175_phasor_finSumC V (fun v => Phi v * ComplexExt.conj (I_inj v))) :
    S_in.re = finSum E (fun e => G_e e * ComplexExt.normSq (V_branch e)) ∧
    S_in.im = finSum E (fun e => (B_Le e - ω * C_e e) * ComplexExt.normSq (V_branch e)) ∧
    ((∀ e : Fin E, (0 : F) ≤ G_e e) → (0 : F) ≤ S_in.re) ∧
    (S_in.im = 0 ↔
      finSum E (fun e => B_Le e * ComplexExt.normSq (V_branch e)) =
        finSum E (fun e => (ω * C_e e) * ComplexExt.normSq (V_branch e))) := by
  have h_Sin_branches :
      S_in = m175_phasor_finSumC E (fun e =>
        (⟨G_e e * ComplexExt.normSq (V_branch e),
          (B_Le e - ω * C_e e) * ComplexExt.normSq (V_branch e)⟩ : ComplexExt F)) := by
    calc S_in
      _ = m175_phasor_finSumC V (fun v => Phi v * ComplexExt.conj (I_inj v)) := h_Sin
      _ = m175_phasor_finSumC V
            (fun v => Phi v * ComplexExt.conj (m175_phasor_divergenceC G I_branch v)) :=
          p07_finSumC_congr (fun v => by rw [h_port_kcl v])
      _ = m175_phasor_hermitian_dot (m175_phasor_coboundaryC G Phi) I_branch :=
          (m175_phasor_hermitian_green_gauss G Phi I_branch).symm
      _ = m175_phasor_hermitian_dot V_branch I_branch :=
          p07_finSumC_congr (fun e => by rw [← h_kvl e])
      _ = m175_phasor_finSumC E (fun e =>
            (⟨G_e e * ComplexExt.normSq (V_branch e),
              (B_Le e - ω * C_e e) * ComplexExt.normSq (V_branch e)⟩ : ComplexExt F)) :=
          p07_finSumC_congr (fun e =>
            m175_phasor_admittance_branch_complex_power
              (G_e e) ω (C_e e) (B_Le e) (V_branch e) (I_branch e) (h_adm e))
  have h_re : S_in.re = finSum E (fun e => G_e e * ComplexExt.normSq (V_branch e)) :=
    congrArg ComplexExt.re h_Sin_branches
  have h_im : S_in.im = finSum E (fun e => (B_Le e - ω * C_e e) * ComplexExt.normSq (V_branch e)) :=
    congrArg ComplexExt.im h_Sin_branches
  have h_passivity : (∀ e : Fin E, (0 : F) ≤ G_e e) → (0 : F) ≤ S_in.re := by
    intro hG
    rw [h_re]
    exact finSum_nonneg E _ (fun e => mul_nonneg (hG e) (p07_normSq_nonneg (V_branch e)))
  have h_im_diff :
      S_in.im =
        finSum E (fun e => B_Le e * ComplexExt.normSq (V_branch e)) -
        finSum E (fun e => (ω * C_e e) * ComplexExt.normSq (V_branch e)) := by
    calc S_in.im
      _ = finSum E (fun e => (B_Le e - ω * C_e e) * ComplexExt.normSq (V_branch e)) := h_im
      _ = finSum E (fun e =>
            B_Le e * ComplexExt.normSq (V_branch e) -
            (ω * C_e e) * ComplexExt.normSq (V_branch e)) :=
          finSum_congr (fun e => sub_mul (B_Le e) (ω * C_e e) (ComplexExt.normSq (V_branch e)))
      _ = finSum E (fun e => B_Le e * ComplexExt.normSq (V_branch e)) -
          finSum E (fun e => (ω * C_e e) * ComplexExt.normSq (V_branch e)) :=
          finSum_sub E _ _
  have h_res :
      S_in.im = 0 ↔
        finSum E (fun e => B_Le e * ComplexExt.normSq (V_branch e)) =
          finSum E (fun e => (ω * C_e e) * ComplexExt.normSq (V_branch e)) := by
    constructor
    · intro him0
      rw [h_im_diff] at him0
      exact sub_eq_zero_iff.mp him0
    · intro heq
      rw [h_im_diff]
      exact sub_eq_zero_iff.mpr heq
  exact ⟨h_re, h_im, h_passivity, h_res⟩

/-- **Theorem 7.17 (`m175_phasor_impedance_poynting_network_balance`)**:
    **Dual Series-Impedance Complex Poynting Balance & Resonance Theorem**:
    On ANY `CircuitGraph V E` with nodal port KCL (`I_inj v = divergenceC G I_branch v`),
    branch KVL (`V_branch e = coboundaryC G Phi e`), series RLC branch impedances
    `V_branch e = ⟨R_e e, ω * L_e e - X_Ce e⟩ * I_branch e`, and delivered port complex power
    `S_in = ∑_v Phi(v) * conj(I_inj(v))`, active power equals `∑_e R_e(e) * |I_branch(e)|²`,
    reactive power equals `∑_e (ω * L_e(e) - X_Ce(e)) * |I_branch(e)|²`, passive resistances force
    `0 ≤ S_in.re`, and `S_in.im = 0` iff total magnetic reactive power equals total capacitive
    reactive power. -/
theorem m175_phasor_impedance_poynting_network_balance {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E)
    (Phi : Fin V → ComplexExt F)
    (I_inj : Fin V → ComplexExt F)
    (V_branch I_branch : Fin E → ComplexExt F)
    (R_e L_e X_Ce : Fin E → F) (ω : F)
    (S_in : ComplexExt F)
    (h_port_kcl : ∀ v : Fin V, I_inj v = m175_phasor_divergenceC G I_branch v)
    (h_kvl : ∀ e : Fin E, V_branch e = m175_phasor_coboundaryC G Phi e)
    (h_imp : ∀ e : Fin E, V_branch e = (⟨R_e e, ω * L_e e - X_Ce e⟩ : ComplexExt F) * I_branch e)
    (h_Sin : S_in = m175_phasor_finSumC V (fun v => Phi v * ComplexExt.conj (I_inj v))) :
    S_in.re = finSum E (fun e => R_e e * ComplexExt.normSq (I_branch e)) ∧
    S_in.im = finSum E (fun e => (ω * L_e e - X_Ce e) * ComplexExt.normSq (I_branch e)) ∧
    ((∀ e : Fin E, (0 : F) ≤ R_e e) → (0 : F) ≤ S_in.re) ∧
    (S_in.im = 0 ↔
      finSum E (fun e => (ω * L_e e) * ComplexExt.normSq (I_branch e)) =
        finSum E (fun e => X_Ce e * ComplexExt.normSq (I_branch e))) := by
  have h_Sin_branches :
      S_in = m175_phasor_finSumC E (fun e =>
        (⟨R_e e * ComplexExt.normSq (I_branch e),
          (ω * L_e e - X_Ce e) * ComplexExt.normSq (I_branch e)⟩ : ComplexExt F)) := by
    calc S_in
      _ = m175_phasor_finSumC V (fun v => Phi v * ComplexExt.conj (I_inj v)) := h_Sin
      _ = m175_phasor_finSumC V
            (fun v => Phi v * ComplexExt.conj (m175_phasor_divergenceC G I_branch v)) :=
          p07_finSumC_congr (fun v => by rw [h_port_kcl v])
      _ = m175_phasor_hermitian_dot (m175_phasor_coboundaryC G Phi) I_branch :=
          (m175_phasor_hermitian_green_gauss G Phi I_branch).symm
      _ = m175_phasor_hermitian_dot V_branch I_branch :=
          p07_finSumC_congr (fun e => by rw [← h_kvl e])
      _ = m175_phasor_finSumC E (fun e =>
            (⟨R_e e * ComplexExt.normSq (I_branch e),
              (ω * L_e e - X_Ce e) * ComplexExt.normSq (I_branch e)⟩ : ComplexExt F)) :=
          p07_finSumC_congr (fun e =>
            m175_phasor_impedance_branch_complex_power
              (R_e e) ω (L_e e) (X_Ce e) (V_branch e) (I_branch e) (h_imp e))
  have h_re : S_in.re = finSum E (fun e => R_e e * ComplexExt.normSq (I_branch e)) :=
    congrArg ComplexExt.re h_Sin_branches
  have h_im : S_in.im = finSum E (fun e => (ω * L_e e - X_Ce e) * ComplexExt.normSq (I_branch e)) :=
    congrArg ComplexExt.im h_Sin_branches
  have h_passivity : (∀ e : Fin E, (0 : F) ≤ R_e e) → (0 : F) ≤ S_in.re := by
    intro hR
    rw [h_re]
    exact finSum_nonneg E _ (fun e => mul_nonneg (hR e) (p07_normSq_nonneg (I_branch e)))
  have h_im_diff :
      S_in.im =
        finSum E (fun e => (ω * L_e e) * ComplexExt.normSq (I_branch e)) -
        finSum E (fun e => X_Ce e * ComplexExt.normSq (I_branch e)) := by
    calc S_in.im
      _ = finSum E (fun e => (ω * L_e e - X_Ce e) * ComplexExt.normSq (I_branch e)) := h_im
      _ = finSum E (fun e =>
            (ω * L_e e) * ComplexExt.normSq (I_branch e) -
            X_Ce e * ComplexExt.normSq (I_branch e)) :=
          finSum_congr (fun e => sub_mul (ω * L_e e) (X_Ce e) (ComplexExt.normSq (I_branch e)))
      _ = finSum E (fun e => (ω * L_e e) * ComplexExt.normSq (I_branch e)) -
          finSum E (fun e => X_Ce e * ComplexExt.normSq (I_branch e)) :=
          finSum_sub E _ _
  have h_res :
      S_in.im = 0 ↔
        finSum E (fun e => (ω * L_e e) * ComplexExt.normSq (I_branch e)) =
          finSum E (fun e => X_Ce e * ComplexExt.normSq (I_branch e)) := by
    constructor
    · intro him0
      rw [h_im_diff] at him0
      exact sub_eq_zero_iff.mp him0
    · intro heq
      rw [h_im_diff]
      exact sub_eq_zero_iff.mpr heq
  exact ⟨h_re, h_im, h_passivity, h_res⟩

/-- **Theorem 7.18 (`m175_phasor_undriven_passive_conductive_extinction`)**:
    **Emergent Undriven AC Dissipative Extinction**:
    In any undriven (`∀ v, divergenceC G I_branch v = 0`) passive AC admittance network
    (`∀ e, 0 ≤ G_e e`), every strictly conductive branch `e0` (`0 < G_e e0`) carries
    identically zero steady-state AC voltage phasor and zero AC current phasor
    (`V_branch e0 = 0 ∧ I_branch e0 = 0`), proved strictly constructively with zero `Classical.choice`. -/
theorem m175_phasor_undriven_passive_conductive_extinction {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E)
    (Phi : Fin V → ComplexExt F)
    (V_branch I_branch : Fin E → ComplexExt F)
    (G_e C_e B_Le : Fin E → F) (ω : F)
    (h_kcl : ∀ v : Fin V, m175_phasor_divergenceC G I_branch v = ComplexExt.zero)
    (h_kvl : ∀ e : Fin E, V_branch e = m175_phasor_coboundaryC G Phi e)
    (h_adm : ∀ e : Fin E, I_branch e = (⟨G_e e, ω * C_e e - B_Le e⟩ : ComplexExt F) * V_branch e)
    (h_passive : ∀ e : Fin E, (0 : F) ≤ G_e e)
    (e0 : Fin E) (h_pos_G : (0 : F) < G_e e0) :
    V_branch e0 = ComplexExt.zero ∧ I_branch e0 = ComplexExt.zero := by
  have h_tellegen : m175_phasor_hermitian_dot V_branch I_branch = ComplexExt.zero :=
    (m175_phasor_sesquilinear_tellegen_orthogonality G Phi V_branch I_branch h_kcl h_kvl).1
  have h_joule_zero : finSum E (fun e => G_e e * ComplexExt.normSq (V_branch e)) = 0 := by
    have h_dot_eq :
        m175_phasor_hermitian_dot V_branch I_branch =
          m175_phasor_finSumC E (fun e =>
            (⟨G_e e * ComplexExt.normSq (V_branch e),
              (B_Le e - ω * C_e e) * ComplexExt.normSq (V_branch e)⟩ : ComplexExt F)) :=
      p07_finSumC_congr (fun e =>
        m175_phasor_admittance_branch_complex_power
          (G_e e) ω (C_e e) (B_Le e) (V_branch e) (I_branch e) (h_adm e))
    have h_re_zero :
        (m175_phasor_hermitian_dot V_branch I_branch).re = (ComplexExt.zero : ComplexExt F).re :=
      congrArg ComplexExt.re h_tellegen
    rw [h_dot_eq] at h_re_zero
    exact h_re_zero
  have h_norm_le_zero : ComplexExt.normSq (V_branch e0) ≤ 0 := by
    cases OrderedField.lt_trichotomy 0 (ComplexExt.normSq (V_branch e0)) with
    | inl h_norm_pos =>
      have h_term_pos : (0 : F) < G_e e0 * ComplexExt.normSq (V_branch e0) :=
        OrderedField.mul_pos h_pos_G h_norm_pos
      have h_sum_pos : (0 : F) < finSum E (fun e => G_e e * ComplexExt.normSq (V_branch e)) :=
        finSum_pos_of_pos_at E _
          (fun e => mul_nonneg (h_passive e) (p07_normSq_nonneg (V_branch e)))
          e0 h_term_pos
      rw [h_joule_zero] at h_sum_pos
      exact False.elim (OrderedField.lt_irrefl 0 h_sum_pos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact (le_iff_lt_or_eq _ _).mpr (Or.inr heq.symm)
      | inr hlt => exact le_of_lt hlt
  have hV0 : V_branch e0 = ComplexExt.zero := p07_eq_zero_of_normSq_le_zero h_norm_le_zero
  have hI0 : I_branch e0 = ComplexExt.zero := by
    rw [h_adm e0, hV0]
    exact p07_mul_zeroC _
  exact ⟨hV0, hI0⟩

/-- **Theorem 7.19 (`m175_phasor_two_state_quasi_power_reciprocity`)**:
    **Cross-State Sesquilinear Tellegen Quasi-Power Identity**:
    For ANY two distinct complex phasor states `(Phi_1, V_1)` and `(I_2, I_inj_2)` on the same
    `CircuitGraph V E` (even across distinct frequencies `ω_1 ≠ ω_2` or distinct branch laws!),
    `⟨V_1, I_2⟩_H = ∑_v Phi_1(v) * conj(I_inj_2(v))`. -/
theorem m175_phasor_two_state_quasi_power_reciprocity {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E)
    (Phi_1 : Fin V → ComplexExt F) (V_1 : Fin E → ComplexExt F)
    (I_2 : Fin E → ComplexExt F) (I_inj_2 : Fin V → ComplexExt F)
    (h_kvl_1 : ∀ e : Fin E, V_1 e = m175_phasor_coboundaryC G Phi_1 e)
    (h_port_kcl_2 : ∀ v : Fin V, I_inj_2 v = m175_phasor_divergenceC G I_2 v) :
    m175_phasor_hermitian_dot V_1 I_2 =
      m175_phasor_finSumC V (fun v => Phi_1 v * ComplexExt.conj (I_inj_2 v)) :=
  calc m175_phasor_hermitian_dot V_1 I_2
    _ = m175_phasor_hermitian_dot (m175_phasor_coboundaryC G Phi_1) I_2 :=
        p07_finSumC_congr (fun e => by rw [h_kvl_1 e])
    _ = m175_phasor_finSumC V
          (fun v => Phi_1 v * ComplexExt.conj (m175_phasor_divergenceC G I_2 v)) :=
        m175_phasor_hermitian_green_gauss G Phi_1 I_2
    _ = m175_phasor_finSumC V (fun v => Phi_1 v * ComplexExt.conj (I_inj_2 v)) :=
        p07_finSumC_congr (fun v => by rw [← h_port_kcl_2 v])

end M175ComplexPhasorTellegenAndPoynting


/-! ### Source Segment: `part08_complex_immittance_boucherot.lean` -/

/-! ### Part 8: Complex Immittance Inversion (`Y = Z⁻¹`), Brune Positive-Real Passivity Preservation (`Re(Z) > 0 ↔ Re(Z⁻¹) > 0`), Series/Parallel RLC Resonance & Complex Boucherot `LCL` Constant-Current Gyrator -/

section M175ComplexImmittanceAndBoucherot

variable {F : Type u} [OrderedField F]

/-! #### Local Constructive Field & Complex Helpers (`p08_`, Zero Axioms) -/

private theorem p08_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem p08_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem p08_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem p08_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem p08_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem p08_one_div_ne_zero {a : F} (ha : a ≠ 0) : (1 : F) / a ≠ 0 := by
  intro h
  have h1 : (1 : F) = 0 := by
    calc (1 : F)
      _ = ((1 : F) / a) * a := (div_mul_cancel 1 ha).symm
      _ = 0 * a := by rw [h]
      _ = 0 := zero_mul a
  exact ne_of_gt OrderedField.zero_lt_one h1

private theorem p08_inv_mul_inv {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv a * inv b = inv (a * b) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  calc (inv a * inv b) * (a * b)
    _ = (inv a * a) * (inv b * b) := mul_mul_mul_comm (inv a) (inv b) a b
    _ = 1 * 1 := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = 1 := one_mul 1
    _ = inv (a * b) * (a * b) := (inv_mul_cancel hab).symm

private theorem p08_div_mul_div_same {a b c : F} (hc : c ≠ 0) :
    (a / c) * (b / c) = (a * b) / sq c := by
  unfold sq
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm, p08_inv_mul_inv hc hc]

private theorem p08_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0 := by
  have h := OrderedField.add_lt_add_left hx (-x)
  rw [add_zero, neg_add_cancel] at h
  exact h

private theorem p08_lt_zero_of_neg_pos {x : F} (hx : (0 : F) < -x) : x < 0 := by
  have h := OrderedField.add_lt_add_left hx x
  rw [add_zero, add_neg_cancel] at h
  exact h

private theorem p08_sub_sub_add_swap (t1 t2 t3 t4 : F) :
    (t1 - t2) - (t3 + t4) = (t1 - t3) - (t4 + t2) := by
  calc (t1 - t2) - (t3 + t4)
    _ = (t1 + (-t2)) + ((-t3) + (-t4)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
    _ = (t1 + (-t3)) + ((-t2) + (-t4)) := add_add_add_comm t1 (-t2) (-t3) (-t4)
    _ = (t1 + (-t3)) + ((-t4) + (-t2)) := by rw [add_comm (-t2) (-t4)]
    _ = (t1 - t3) - (t4 + t2) := by
        rw [← neg_add, ← sub_eq_add_neg, ← sub_eq_add_neg]

private theorem p08_sub_add_add_swap (s1 s2 s3 s4 : F) :
    (s1 - s2) + (s3 + s4) = (s1 + s3) + (s4 - s2) := by
  calc (s1 - s2) + (s3 + s4)
    _ = (s1 + (-s2)) + (s3 + s4) := by rw [sub_eq_add_neg]
    _ = (s1 + s3) + ((-s2) + s4) := add_add_add_comm s1 (-s2) s3 s4
    _ = (s1 + s3) + (s4 + (-s2)) := by rw [add_comm (-s2) s4]
    _ = (s1 + s3) + (s4 - s2) := by rw [← sub_eq_add_neg]

private theorem p08_ne_zero_of_lt_zero {x : F} (hx : x < 0) : x ≠ 0 := by
  intro heq
  rw [heq] at hx
  exact OrderedField.lt_irrefl 0 hx

private theorem p08_normSq_pos {Z : ComplexExt F} (hZ : Z ≠ ComplexExt.zero) :
    (0 : F) < ComplexExt.normSq Z := by
  unfold ComplexExt.normSq
  cases OrderedField.lt_trichotomy Z.re 0 with
  | inl hre_neg =>
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (p08_ne_zero_of_lt_zero hre_neg)) (sq_nonneg Z.im)
  | inr hre_rest =>
    cases hre_rest with
    | inl hre_zero =>
      cases OrderedField.lt_trichotomy Z.im 0 with
      | inl him_neg =>
        exact add_pos_of_nonneg_of_pos (sq_nonneg Z.re) (sq_pos_of_ne_zero (p08_ne_zero_of_lt_zero him_neg))
      | inr him_rest =>
        cases him_rest with
        | inl him_zero =>
          exact False.elim (hZ (ComplexExt.ext hre_zero him_zero))
        | inr him_pos =>
          exact add_pos_of_nonneg_of_pos (sq_nonneg Z.re) (sq_pos_of_ne_zero (ne_of_gt him_pos))
    | inr hre_pos =>
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hre_pos)) (sq_nonneg Z.im)

private theorem p08_cadd_comm (a b : ComplexExt F) : a + b = b + a :=
  ComplexExt.ext (add_comm a.re b.re) (add_comm a.im b.im)

private theorem p08_cadd_assoc (a b c : ComplexExt F) : (a + b) + c = a + (b + c) :=
  ComplexExt.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)

private theorem p08_czero_add (a : ComplexExt F) : ComplexExt.zero + a = a :=
  ComplexExt.ext (zero_add a.re) (zero_add a.im)

private theorem p08_cadd_zero (a : ComplexExt F) : a + ComplexExt.zero = a :=
  ComplexExt.ext (add_zero a.re) (add_zero a.im)

private theorem p08_cadd_neg_cancel (a : ComplexExt F) : a + (-a) = ComplexExt.zero :=
  ComplexExt.ext (add_neg_cancel a.re) (add_neg_cancel a.im)

private theorem p08_csub_eq_add_neg (a b : ComplexExt F) : a - b = a + (-b) :=
  ComplexExt.ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)

private theorem p08_cadd_sub_cancel_left (a b : ComplexExt F) : (a + b) + (-a) = b := by
  calc (a + b) + (-a)
    _ = (b + a) + (-a) := by rw [p08_cadd_comm a b]
    _ = b + (a + (-a)) := p08_cadd_assoc b a (-a)
    _ = b + ComplexExt.zero := by rw [p08_cadd_neg_cancel a]
    _ = b := p08_cadd_zero b

private theorem p08_cadd_left_cancel {a b c : ComplexExt F} (h : a + b = a + c) : b = c := by
  calc b
    _ = (a + b) + (-a) := (p08_cadd_sub_cancel_left a b).symm
    _ = (a + c) + (-a) := by rw [h]
    _ = c := p08_cadd_sub_cancel_left a c

private theorem p08_cmul_comm (a b : ComplexExt F) : a * b = b * a := by
  apply ComplexExt.ext
  · show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [mul_comm a.re b.re, mul_comm a.im b.im]
  · show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [mul_comm a.re b.im, mul_comm a.im b.re, add_comm]

private theorem p08_cmul_assoc (a b c : ComplexExt F) : (a * b) * c = a * (b * c) := by
  apply ComplexExt.ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [sub_mul, add_mul, mul_sub, mul_add,
        mul_assoc a.re b.re c.re, mul_assoc a.im b.im c.re,
        mul_assoc a.re b.im c.im, mul_assoc a.im b.re c.im]
    exact p08_sub_sub_add_swap _ _ _ _
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [sub_mul, add_mul, mul_add, mul_sub,
        mul_assoc a.re b.re c.im, mul_assoc a.im b.im c.im,
        mul_assoc a.re b.im c.re, mul_assoc a.im b.re c.re]
    exact p08_sub_add_add_swap _ _ _ _

private theorem p08_cone_mul (a : ComplexExt F) : ComplexExt.one * a = a := by
  apply ComplexExt.ext
  · show (1 : F) * a.re - 0 * a.im = a.re
    rw [one_mul, zero_mul, sub_zero]
  · show (1 : F) * a.im + 0 * a.re = a.im
    rw [one_mul, zero_mul, add_zero]

private theorem p08_cmul_one (a : ComplexExt F) : a * ComplexExt.one = a := by
  rw [p08_cmul_comm, p08_cone_mul]

private theorem p08_czero_mul (a : ComplexExt F) : ComplexExt.zero * a = ComplexExt.zero := by
  apply ComplexExt.ext
  · show (0 : F) * a.re - 0 * a.im = 0
    rw [zero_mul, zero_mul, sub_zero]
  · show (0 : F) * a.im + 0 * a.re = 0
    rw [zero_mul, zero_mul, add_zero]

private theorem p08_cmul_zero (a : ComplexExt F) : a * ComplexExt.zero = ComplexExt.zero := by
  rw [p08_cmul_comm, p08_czero_mul]

private theorem p08_cmul_neg (a b : ComplexExt F) : a * (-b) = -(a * b) := by
  apply ComplexExt.ext
  · show a.re * (-b.re) - a.im * (-b.im) = -(a.re * b.re - a.im * b.im)
    rw [mul_neg, mul_neg, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg, neg_sub]
  · show a.re * (-b.im) + a.im * (-b.re) = -(a.re * b.im + a.im * b.re)
    rw [mul_neg, mul_neg, ← neg_add]

private theorem p08_cneg_mul (a b : ComplexExt F) : (-a) * b = -(a * b) := by
  rw [p08_cmul_comm (-a) b, p08_cmul_neg, p08_cmul_comm b a]

private theorem p08_cmul_add (a b c : ComplexExt F) : a * (b + c) = a * b + a * c := by
  apply ComplexExt.ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
         (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [mul_add, mul_add]
    exact (sub_add_sub_comm _ _ _ _).symm
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
         (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [mul_add, mul_add]
    exact add_add_add_comm _ _ _ _

private theorem p08_cadd_mul (a b c : ComplexExt F) : (a + b) * c = a * c + b * c := by
  rw [p08_cmul_comm (a + b) c, p08_cmul_add, p08_cmul_comm c a, p08_cmul_comm c b]

private theorem p08_mul_inv_cancel {Z : ComplexExt F} (hZ : Z ≠ ComplexExt.zero) :
    Z * ComplexExt.inv Z = ComplexExt.one := by
  have hN_pos : (0 : F) < ComplexExt.normSq Z := p08_normSq_pos hZ
  have hN_ne : ComplexExt.normSq Z ≠ 0 := ne_of_gt hN_pos
  apply ComplexExt.ext
  · show Z.re * (Z.re / ComplexExt.normSq Z) - Z.im * ((-Z.im) / ComplexExt.normSq Z) = 1
    calc Z.re * (Z.re / ComplexExt.normSq Z) - Z.im * ((-Z.im) / ComplexExt.normSq Z)
      _ = (Z.re * Z.re) / ComplexExt.normSq Z - (Z.im * (-Z.im)) / ComplexExt.normSq Z := by
          rw [p08_mul_div_assoc, p08_mul_div_assoc]
      _ = sq Z.re / ComplexExt.normSq Z + sq Z.im / ComplexExt.normSq Z := by
          unfold sq
          rw [mul_neg, p08_neg_div, sub_eq_add_neg, neg_neg]
      _ = (sq Z.re + sq Z.im) / ComplexExt.normSq Z := (p08_add_div _ _ _).symm
      _ = 1 := p08_div_self hN_ne
  · show Z.re * ((-Z.im) / ComplexExt.normSq Z) + Z.im * (Z.re / ComplexExt.normSq Z) = 0
    calc Z.re * ((-Z.im) / ComplexExt.normSq Z) + Z.im * (Z.re / ComplexExt.normSq Z)
      _ = (Z.re * (-Z.im)) / ComplexExt.normSq Z + (Z.im * Z.re) / ComplexExt.normSq Z := by
          rw [p08_mul_div_assoc, p08_mul_div_assoc]
      _ = (-(Z.re * Z.im) + Z.re * Z.im) / ComplexExt.normSq Z := by
          rw [mul_neg, mul_comm Z.im Z.re, ← p08_add_div]
      _ = (0 : F) / ComplexExt.normSq Z := by rw [neg_add_cancel]
      _ = 0 := p08_zero_div _

private theorem p08_inv_mul_cancel {Z : ComplexExt F} (hZ : Z ≠ ComplexExt.zero) :
    ComplexExt.inv Z * Z = ComplexExt.one := by
  rw [p08_cmul_comm, p08_mul_inv_cancel hZ]

private theorem p08_cinv_eq_of_mul_eq_one {w u : ComplexExt F}
    (hw : w ≠ ComplexExt.zero) (h : w * u = ComplexExt.one) :
    ComplexExt.inv w = u := by
  calc ComplexExt.inv w
    _ = ComplexExt.inv w * ComplexExt.one := (p08_cmul_one _).symm
    _ = ComplexExt.inv w * (w * u) := by rw [← h]
    _ = (ComplexExt.inv w * w) * u := (p08_cmul_assoc _ _ _).symm
    _ = ComplexExt.one * u := by rw [p08_inv_mul_cancel hw]
    _ = u := p08_cone_mul u

private theorem p08_cmul_ne_zero {a b : ComplexExt F}
    (ha : a ≠ ComplexExt.zero) (hb : b ≠ ComplexExt.zero) :
    a * b ≠ ComplexExt.zero := by
  intro hab
  apply hb
  calc b
    _ = (ComplexExt.inv a * a) * b := by rw [p08_inv_mul_cancel ha, p08_cone_mul]
    _ = ComplexExt.inv a * (a * b) := p08_cmul_assoc _ _ _
    _ = ComplexExt.zero := by rw [hab, p08_cmul_zero]

private theorem p08_ceq_of_cmul_right_cancel {a b k : ComplexExt F}
    (hk : k ≠ ComplexExt.zero) (h : a * k = b * k) : a = b := by
  calc a
    _ = a * (k * ComplexExt.inv k) := by rw [p08_mul_inv_cancel hk, p08_cmul_one]
    _ = (a * k) * ComplexExt.inv k := (p08_cmul_assoc _ _ _).symm
    _ = (b * k) * ComplexExt.inv k := by rw [h]
    _ = b * (k * ComplexExt.inv k) := p08_cmul_assoc _ _ _
    _ = b := by rw [p08_mul_inv_cancel hk, p08_cmul_one]

private theorem p08_inv_sum_mul_prod {Z1 Z2 : ComplexExt F}
    (hZ1 : Z1 ≠ ComplexExt.zero) (hZ2 : Z2 ≠ ComplexExt.zero) :
    (ComplexExt.inv Z1 + ComplexExt.inv Z2) * (Z1 * Z2) = Z1 + Z2 := by
  calc (ComplexExt.inv Z1 + ComplexExt.inv Z2) * (Z1 * Z2)
    _ = ComplexExt.inv Z1 * (Z1 * Z2) + ComplexExt.inv Z2 * (Z1 * Z2) := p08_cadd_mul _ _ _
    _ = (ComplexExt.inv Z1 * Z1) * Z2 + ComplexExt.inv Z2 * (Z2 * Z1) := by
        rw [← p08_cmul_assoc (ComplexExt.inv Z1) Z1 Z2, p08_cmul_comm Z1 Z2]
    _ = ComplexExt.one * Z2 + (ComplexExt.inv Z2 * Z2) * Z1 := by
        rw [p08_inv_mul_cancel hZ1, ← p08_cmul_assoc (ComplexExt.inv Z2) Z2 Z1]
    _ = Z2 + Z1 := by rw [p08_cone_mul, p08_inv_mul_cancel hZ2, p08_cone_mul]
    _ = Z1 + Z2 := p08_cadd_comm Z2 Z1

private theorem p08_ofReal_mul (x y : F) :
    ComplexExt.ofReal x * ComplexExt.ofReal y = ComplexExt.ofReal (x * y) := by
  apply ComplexExt.ext
  · show x * y - 0 * 0 = x * y
    rw [zero_mul, sub_zero]
  · show x * 0 + 0 * y = 0
    rw [mul_zero, zero_mul, add_zero]

private theorem p08_ofReal_ne_zero {x : F} (hx : x ≠ 0) :
    ComplexExt.ofReal x ≠ ComplexExt.zero := by
  intro h
  exact hx (congrArg ComplexExt.re h)

private theorem p08_inv_ofReal {x : F} (hx : x ≠ 0) :
    ComplexExt.inv (ComplexExt.ofReal x) = ComplexExt.ofReal (1 / x) := by
  apply p08_cinv_eq_of_mul_eq_one (p08_ofReal_ne_zero hx)
  rw [p08_ofReal_mul, mul_div_cancel_left 1 hx]
  rfl

private theorem p08_pure_imag_ne_zero {X : F} (hX : X ≠ 0) :
    (⟨0, X⟩ : ComplexExt F) ≠ ComplexExt.zero := by
  intro h
  exact hX (congrArg ComplexExt.im h)

private theorem p08_inv_pure_imag {X : F} (hX : X ≠ 0) :
    ComplexExt.inv (⟨0, X⟩ : ComplexExt F) = ⟨0, -(1 / X)⟩ := by
  apply p08_cinv_eq_of_mul_eq_one (p08_pure_imag_ne_zero hX)
  apply ComplexExt.ext
  · show (0 : F) * 0 - X * (-(1 / X)) = 1
    rw [zero_mul, mul_neg, sub_eq_add_neg, zero_add, neg_neg, mul_div_cancel_left 1 hX]
  · show (0 : F) * (-(1 / X)) + X * 0 = 0
    rw [zero_mul, mul_zero, add_zero]

/-! #### Public Module 175 Part 8 Immittance, Brune Passivity, Resonance & Boucherot Theorems -/

/-- **Theorem 8.1 (`m175_imm_conductance_susceptance_from_impedance`)**:
    Complex admittance decomposition `Y = Z⁻¹ = G + jB` with conductance `G = Re(Z) / |Z|²`,
    susceptance `B = (-Im(Z)) / |Z|²`, and exact multiplicative cancellation `Z * Z⁻¹ = 1`
    for every nonzero complex impedance `Z`. -/
theorem m175_imm_conductance_susceptance_from_impedance (Z : ComplexExt F) :
    (ComplexExt.inv Z).re = Z.re / ComplexExt.normSq Z ∧
    (ComplexExt.inv Z).im = (-Z.im) / ComplexExt.normSq Z ∧
    (Z ≠ ComplexExt.zero → Z * ComplexExt.inv Z = ComplexExt.one) :=
  ⟨rfl, rfl, fun hZ => p08_mul_inv_cancel hZ⟩

/-- **Theorem 8.2 (`m175_imm_inv_involutive_and_normSq_reciprocal`)**:
    Total immittance duality `(Z⁻¹)⁻¹ = Z` across ALL `Z : ComplexExt F` (including `Z = 0` with zero
    classical branching), conjugate commutativity `(Z*)⁻¹ = (Z⁻¹)*`, and reciprocal magnitude-squared
    law `|Z⁻¹|² = 1 / |Z|²` whenever `Z ≠ 0`. -/
theorem m175_imm_inv_involutive_and_normSq_reciprocal (Z : ComplexExt F) :
    ComplexExt.inv (ComplexExt.inv Z) = Z ∧
    ComplexExt.inv (ComplexExt.conj Z) = ComplexExt.conj (ComplexExt.inv Z) ∧
    (Z ≠ ComplexExt.zero → ComplexExt.normSq (ComplexExt.inv Z) = 1 / ComplexExt.normSq Z) := by
  have h_inv_zero : ComplexExt.inv (ComplexExt.zero : ComplexExt F) = ComplexExt.zero := by
    apply ComplexExt.ext
    · show (0 : F) / ComplexExt.normSq (ComplexExt.zero : ComplexExt F) = 0
      exact p08_zero_div _
    · show (-(0 : F)) / ComplexExt.normSq (ComplexExt.zero : ComplexExt F) = 0
      rw [neg_zero]
      exact p08_zero_div _
  have h_invol_nz : ∀ {W : ComplexExt F}, W ≠ ComplexExt.zero →
      ComplexExt.inv (ComplexExt.inv W) = W := by
    intro W hW
    have hinvW : ComplexExt.inv W ≠ ComplexExt.zero := by
      intro h0
      have h10 : (ComplexExt.one (F := F)) = ComplexExt.zero (F := F) := by
        rw [← p08_mul_inv_cancel hW, h0, p08_cmul_zero]
      have h10_re : (1 : F) = 0 := congrArg ComplexExt.re h10
      exact ne_of_gt OrderedField.zero_lt_one h10_re
    exact p08_cinv_eq_of_mul_eq_one hinvW (p08_inv_mul_cancel hW)
  constructor
  · cases OrderedField.lt_trichotomy Z.re 0 with
    | inl hre_neg =>
      exact h_invol_nz (fun h0 => p08_ne_zero_of_lt_zero hre_neg (congrArg ComplexExt.re h0))
    | inr hre_rest =>
      cases hre_rest with
      | inl hre_zero =>
        cases OrderedField.lt_trichotomy Z.im 0 with
        | inl him_neg =>
          exact h_invol_nz (fun h0 => p08_ne_zero_of_lt_zero him_neg (congrArg ComplexExt.im h0))
        | inr him_rest =>
          cases him_rest with
          | inl him_zero =>
            have hZ0 : Z = ComplexExt.zero := ComplexExt.ext hre_zero him_zero
            rw [hZ0, h_inv_zero, h_inv_zero]
          | inr him_pos =>
            exact h_invol_nz (fun h0 => ne_of_gt him_pos (congrArg ComplexExt.im h0))
      | inr hre_pos =>
        exact h_invol_nz (fun h0 => ne_of_gt hre_pos (congrArg ComplexExt.re h0))
  · constructor
    · have h_norm_conj : ComplexExt.normSq (ComplexExt.conj Z) = ComplexExt.normSq Z := by
        show sq Z.re + sq (-Z.im) = sq Z.re + sq Z.im
        unfold sq
        rw [neg_mul_neg]
      apply ComplexExt.ext
      · show Z.re / ComplexExt.normSq (ComplexExt.conj Z) = Z.re / ComplexExt.normSq Z
        rw [h_norm_conj]
      · show (-(-Z.im)) / ComplexExt.normSq (ComplexExt.conj Z) = -((-Z.im) / ComplexExt.normSq Z)
        rw [h_norm_conj, neg_neg, p08_neg_div, neg_neg]
    · intro hZ
      have hN_ne : ComplexExt.normSq Z ≠ 0 := ne_of_gt (p08_normSq_pos hZ)
      have hsq_ne : sq (ComplexExt.normSq Z) ≠ 0 :=
        mul_ne_zero hN_ne hN_ne
      calc ComplexExt.normSq (ComplexExt.inv Z)
        _ = (Z.re / ComplexExt.normSq Z) * (Z.re / ComplexExt.normSq Z) +
            ((-Z.im) / ComplexExt.normSq Z) * ((-Z.im) / ComplexExt.normSq Z) := rfl
        _ = (Z.re * Z.re) / sq (ComplexExt.normSq Z) +
            ((-Z.im) * (-Z.im)) / sq (ComplexExt.normSq Z) := by
            rw [p08_div_mul_div_same hN_ne, p08_div_mul_div_same hN_ne]
        _ = ComplexExt.normSq Z / sq (ComplexExt.normSq Z) := by
            rw [neg_mul_neg, ← p08_add_div]
            rfl
        _ = 1 / ComplexExt.normSq Z := by
            apply Eq.symm
            apply (eq_div_iff_mul_eq hsq_ne).mpr
            unfold sq
            calc (ComplexExt.normSq Z * ComplexExt.normSq Z) * (1 / ComplexExt.normSq Z)
              _ = ComplexExt.normSq Z * (ComplexExt.normSq Z * (1 / ComplexExt.normSq Z)) :=
                  mul_assoc _ _ _
              _ = ComplexExt.normSq Z * 1 := by rw [mul_div_cancel_left 1 hN_ne]
              _ = ComplexExt.normSq Z := mul_one _

/-- **Theorem 8.3 (`m175_imm_strict_positive_real_inversion_iff`)**:
    Unconditional Brune strict positive-real passivity equivalence across complex inversion:
    for ANY `Z : ComplexExt F` (with zero nonzero side-conditions!), `0 < Re(Z) ↔ 0 < Re(Z⁻¹)`. -/
theorem m175_imm_strict_positive_real_inversion_iff (Z : ComplexExt F) :
    (0 : F) < Z.re ↔ (0 : F) < (ComplexExt.inv Z).re := by
  constructor
  · intro hre
    have hN_pos : (0 : F) < ComplexExt.normSq Z :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hre)) (sq_nonneg Z.im)
    exact div_pos hre hN_pos
  · intro hinv
    have hre_ne : Z.re ≠ 0 := by
      intro h0
      have hinv0 : (ComplexExt.inv Z).re = 0 := by
        show Z.re / ComplexExt.normSq Z = 0
        rw [h0]
        exact p08_zero_div _
      rw [hinv0] at hinv
      exact OrderedField.lt_irrefl 0 hinv
    have hN_pos : (0 : F) < ComplexExt.normSq Z :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hre_ne) (sq_nonneg Z.im)
    have hmul : (0 : F) < (Z.re / ComplexExt.normSq Z) * ComplexExt.normSq Z :=
      OrderedField.mul_pos hinv hN_pos
    rw [div_mul_cancel Z.re (ne_of_gt hN_pos)] at hmul
    exact hmul

/-- **Theorem 8.4 (`m175_imm_nonneg_real_passivity_inversion_iff`)**:
    Lossless & passive Brune boundary preservation for any nonzero impedance `Z ≠ 0`:
    `0 ≤ Re(Z) ↔ 0 ≤ Re(Z⁻¹)`, lossless pure-reactance axis invariance `Re(Z⁻¹) = 0 ↔ Re(Z) = 0`,
    and pure-real resonance axis invariance `Im(Z⁻¹) = 0 ↔ Im(Z) = 0`. -/
theorem m175_imm_nonneg_real_passivity_inversion_iff
    (Z : ComplexExt F) (hZ : Z ≠ ComplexExt.zero) :
    ((0 : F) ≤ Z.re ↔ (0 : F) ≤ (ComplexExt.inv Z).re) ∧
    ((ComplexExt.inv Z).re = 0 ↔ Z.re = 0) ∧
    ((ComplexExt.inv Z).im = 0 ↔ Z.im = 0) := by
  have hN_ne : ComplexExt.normSq Z ≠ 0 := ne_of_gt (p08_normSq_pos hZ)
  have h_re_zero : (ComplexExt.inv Z).re = 0 ↔ Z.re = 0 := by
    constructor
    · intro h
      have h_div : Z.re / ComplexExt.normSq Z = 0 := h
      calc Z.re
        _ = (Z.re / ComplexExt.normSq Z) * ComplexExt.normSq Z := (div_mul_cancel Z.re hN_ne).symm
        _ = 0 * ComplexExt.normSq Z := by rw [h_div]
        _ = 0 := zero_mul _
    · intro h
      show Z.re / ComplexExt.normSq Z = 0
      rw [h]
      exact p08_zero_div _
  have h_im_zero : (ComplexExt.inv Z).im = 0 ↔ Z.im = 0 := by
    constructor
    · intro h
      have h_div : (-Z.im) / ComplexExt.normSq Z = 0 := h
      apply eq_zero_of_neg_eq_zero
      calc -Z.im
        _ = ((-Z.im) / ComplexExt.normSq Z) * ComplexExt.normSq Z :=
            (div_mul_cancel (-Z.im) hN_ne).symm
        _ = 0 * ComplexExt.normSq Z := by rw [h_div]
        _ = 0 := zero_mul _
    · intro h
      show (-Z.im) / ComplexExt.normSq Z = 0
      rw [h, neg_zero]
      exact p08_zero_div _
  refine ⟨?_, h_re_zero, h_im_zero⟩
  constructor
  · intro hle
    cases (le_iff_lt_or_eq 0 Z.re).mp hle with
    | inl hlt =>
      exact le_of_lt ((m175_imm_strict_positive_real_inversion_iff Z).mp hlt)
    | inr heq =>
      exact (le_iff_lt_or_eq 0 (ComplexExt.inv Z).re).mpr (Or.inr (h_re_zero.mpr heq.symm).symm)
  · intro hle
    cases (le_iff_lt_or_eq 0 (ComplexExt.inv Z).re).mp hle with
    | inl hlt =>
      exact le_of_lt ((m175_imm_strict_positive_real_inversion_iff Z).mpr hlt)
    | inr heq =>
      exact (le_iff_lt_or_eq 0 Z.re).mpr (Or.inr (h_re_zero.mp heq.symm).symm)

/-- **Theorem 8.5 (`m175_imm_reactance_susceptance_opposite_sign_iff`)**:
    Reactance-to-susceptance sign reversal for any nonzero complex impedance `Z ≠ 0`:
    inductive reactance (`0 < Im(Z)`) inverts into negative susceptance (`Im(Z⁻¹) < 0`),
    and capacitive reactance (`Im(Z) < 0`) inverts into positive susceptance (`0 < Im(Z⁻¹)`). -/
theorem m175_imm_reactance_susceptance_opposite_sign_iff
    (Z : ComplexExt F) (hZ : Z ≠ ComplexExt.zero) :
    ((0 : F) < Z.im ↔ (ComplexExt.inv Z).im < 0) ∧
    (Z.im < 0 ↔ (0 : F) < (ComplexExt.inv Z).im) := by
  have hN_pos : (0 : F) < ComplexExt.normSq Z := p08_normSq_pos hZ
  have hN_ne : ComplexExt.normSq Z ≠ 0 := ne_of_gt hN_pos
  constructor
  · constructor
    · intro him_pos
      have hdiv_pos : (0 : F) < Z.im / ComplexExt.normSq Z := div_pos him_pos hN_pos
      show (-Z.im) / ComplexExt.normSq Z < 0
      rw [p08_neg_div]
      exact p08_neg_lt_zero_of_pos hdiv_pos
    · intro hinv_neg
      have hneg_pos : (0 : F) < -((-Z.im) / ComplexExt.normSq Z) := neg_pos_of_neg hinv_neg
      rw [p08_neg_div, neg_neg] at hneg_pos
      have hmul : (0 : F) < (Z.im / ComplexExt.normSq Z) * ComplexExt.normSq Z :=
        OrderedField.mul_pos hneg_pos hN_pos
      rw [div_mul_cancel Z.im hN_ne] at hmul
      exact hmul
  · constructor
    · intro him_neg
      exact div_pos (neg_pos_of_neg him_neg) hN_pos
    · intro hinv_pos
      have hmul : (0 : F) < ((-Z.im) / ComplexExt.normSq Z) * ComplexExt.normSq Z :=
        OrderedField.mul_pos hinv_pos hN_pos
      rw [div_mul_cancel (-Z.im) hN_ne] at hmul
      exact p08_lt_zero_of_neg_pos hmul

/-- **Theorem 8.6 (`m175_imm_parallel_sum_preserve_strict_passivity`)**:
    Closure of Brune strict passivity under parallel connection: if `Re(Z1) > 0` and `Re(Z2) > 0`,
    then the total parallel admittance `Z1⁻¹ + Z2⁻¹` cannot cancel to zero and the parallel
    impedance `(Z1⁻¹ + Z2⁻¹)⁻¹` is strictly passive (`Re((Z1⁻¹ + Z2⁻¹)⁻¹) > 0`). -/
theorem m175_imm_parallel_sum_preserve_strict_passivity
    (Z1 Z2 : ComplexExt F) (h1 : (0 : F) < Z1.re) (h2 : (0 : F) < Z2.re) :
    ComplexExt.inv Z1 + ComplexExt.inv Z2 ≠ ComplexExt.zero ∧
    (0 : F) < (ComplexExt.inv (ComplexExt.inv Z1 + ComplexExt.inv Z2)).re := by
  have hY1 : (0 : F) < (ComplexExt.inv Z1).re :=
    (m175_imm_strict_positive_real_inversion_iff Z1).mp h1
  have hY2 : (0 : F) < (ComplexExt.inv Z2).re :=
    (m175_imm_strict_positive_real_inversion_iff Z2).mp h2
  have hY : (0 : F) < (ComplexExt.inv Z1 + ComplexExt.inv Z2).re := add_pos hY1 hY2
  refine ⟨?_, (m175_imm_strict_positive_real_inversion_iff _).mp hY⟩
  intro h0
  exact ne_of_gt hY (congrArg ComplexExt.re h0)

/-- **Theorem 8.7 (`m175_imm_parallel_product_over_sum_identity`)**:
    Universal complex parallel product-over-sum law: whenever `Z1 ≠ 0`, `Z2 ≠ 0`, and `Z1 + Z2 ≠ 0`,
    `(Z1⁻¹ + Z2⁻¹)⁻¹ = (Z1 * Z2) / (Z1 + Z2)`. -/
theorem m175_imm_parallel_product_over_sum_identity
    (Z1 Z2 : ComplexExt F)
    (hZ1 : Z1 ≠ ComplexExt.zero)
    (hZ2 : Z2 ≠ ComplexExt.zero)
    (hsum : Z1 + Z2 ≠ ComplexExt.zero) :
    ComplexExt.inv (ComplexExt.inv Z1 + ComplexExt.inv Z2) = (Z1 * Z2) / (Z1 + Z2) := by
  have hid : (ComplexExt.inv Z1 + ComplexExt.inv Z2) * (Z1 * Z2) = Z1 + Z2 :=
    p08_inv_sum_mul_prod hZ1 hZ2
  have hY_ne : ComplexExt.inv Z1 + ComplexExt.inv Z2 ≠ ComplexExt.zero := by
    intro h0
    apply hsum
    rw [← hid, h0, p08_czero_mul]
  apply p08_cinv_eq_of_mul_eq_one hY_ne
  show (ComplexExt.inv Z1 + ComplexExt.inv Z2) * ((Z1 * Z2) * ComplexExt.inv (Z1 + Z2)) =
       ComplexExt.one
  rw [← p08_cmul_assoc, hid]
  exact p08_mul_inv_cancel hsum

/-- **Theorem 8.8 (`m175_imm_series_rlc_resonance_pure_real_iff`)**:
    Series `RLC` complex resonance theorem: for `Z_ser = ⟨R, ω * L - 1 / (ω * C)⟩` with
    `ω > 0, L > 0, C > 0`, `Im(Z_ser) = 0 ↔ ω² (L * C) = 1 ↔ ω² = 1 / (L * C)`, and at resonance
    reactive energies cancel so `Z_ser = ofReal R`. -/
theorem m175_imm_series_rlc_resonance_pure_real_iff
    (R ω L C : F) (hω : (0 : F) < ω) (hL : (0 : F) < L) (hC : (0 : F) < C) :
    ((⟨R, ω * L - 1 / (ω * C)⟩ : ComplexExt F).im = 0 ↔ sq ω * (L * C) = 1) ∧
    (sq ω * (L * C) = 1 ↔ sq ω = 1 / (L * C)) ∧
    (sq ω * (L * C) = 1 → (⟨R, ω * L - 1 / (ω * C)⟩ : ComplexExt F) = ComplexExt.ofReal R) := by
  have hωC_ne : ω * C ≠ 0 := ne_of_gt (OrderedField.mul_pos hω hC)
  have hLC_ne : L * C ≠ 0 := ne_of_gt (OrderedField.mul_pos hL hC)
  have h_prod : (ω * C) * (ω * L) = sq ω * (L * C) := by
    unfold sq
    rw [mul_mul_mul_comm ω C ω L, mul_comm C L]
  have h_res_iff : (⟨R, ω * L - 1 / (ω * C)⟩ : ComplexExt F).im = 0 ↔ sq ω * (L * C) = 1 := by
    constructor
    · intro him
      have h_eq_div : ω * L = 1 / (ω * C) := sub_eq_zero_iff.mp him
      have h_mul_eq : (ω * C) * (ω * L) = 1 := (eq_div_iff_mul_eq hωC_ne).mp h_eq_div
      rw [h_prod] at h_mul_eq
      exact h_mul_eq
    · intro hres
      apply sub_eq_zero_iff.mpr
      apply (eq_div_iff_mul_eq hωC_ne).mpr
      rw [h_prod]
      exact hres
  refine ⟨h_res_iff, ?_, ?_⟩
  · constructor
    · intro hres
      apply (eq_div_iff_mul_eq hLC_ne).mpr
      rw [mul_comm (L * C) (sq ω)]
      exact hres
    · intro hdiv
      have hmul : (L * C) * sq ω = 1 := (eq_div_iff_mul_eq hLC_ne).mp hdiv
      rw [mul_comm (L * C) (sq ω)] at hmul
      exact hmul
  · intro hres
    exact ComplexExt.ext rfl (h_res_iff.mpr hres)

/-- **Theorem 8.9 (`m175_imm_parallel_rlc_tank_antiresonance_iff`)**:
    Parallel `RLC` tank complex admittance & antiresonance duality: for shunt resistance `R > 0`,
    shunt inductance `L > 0`, and shunt capacitance `C > 0` at `ω > 0`, the total parallel tank
    admittance `Y_tank = (ofReal R)⁻¹ + ⟨0, ω * L⟩⁻¹ + ⟨0, -(1 / (ω * C))⟩⁻¹` equals
    `⟨1 / R, ω * C - 1 / (ω * L)⟩`, has zero susceptance iff `ω² (L * C) = 1`, and at antiresonance
    inverts to the pure real tank impedance `Y_tank⁻¹ = ofReal R`. -/
theorem m175_imm_parallel_rlc_tank_antiresonance_iff
    (R ω L C : F)
    (hR : (0 : F) < R) (hω : (0 : F) < ω) (hL : (0 : F) < L) (hC : (0 : F) < C) :
    let Y_tank :=
      (ComplexExt.inv (ComplexExt.ofReal R) + ComplexExt.inv ⟨0, ω * L⟩) +
      ComplexExt.inv ⟨0, -(1 / (ω * C))⟩
    Y_tank = ⟨1 / R, ω * C - 1 / (ω * L)⟩ ∧
    (Y_tank.im = 0 ↔ sq ω * (L * C) = 1) ∧
    (sq ω * (L * C) = 1 → ComplexExt.inv Y_tank = ComplexExt.ofReal R) := by
  intro Y_tank
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hωL_ne : ω * L ≠ 0 := ne_of_gt (OrderedField.mul_pos hω hL)
  have hωC_ne : ω * C ≠ 0 := ne_of_gt (OrderedField.mul_pos hω hC)
  have hXC_ne : -(1 / (ω * C)) ≠ 0 := by
    intro h0
    exact p08_one_div_ne_zero hωC_ne (eq_zero_of_neg_eq_zero h0)
  have h_inv_C : ComplexExt.inv (⟨0, -(1 / (ω * C))⟩ : ComplexExt F) = ⟨0, ω * C⟩ := by
    apply p08_cinv_eq_of_mul_eq_one (p08_pure_imag_ne_zero hXC_ne)
    apply ComplexExt.ext
    · show (0 : F) * 0 - (-(1 / (ω * C))) * (ω * C) = 1
      rw [zero_mul, neg_mul, sub_eq_add_neg, zero_add, neg_neg, div_mul_cancel 1 hωC_ne]
    · show (0 : F) * (ω * C) + (-(1 / (ω * C))) * 0 = 0
      rw [zero_mul, mul_zero, add_zero]
  have hY_eq : Y_tank = ⟨1 / R, ω * C - 1 / (ω * L)⟩ := by
    show (ComplexExt.inv (ComplexExt.ofReal R) + ComplexExt.inv ⟨0, ω * L⟩) +
         ComplexExt.inv ⟨0, -(1 / (ω * C))⟩ = ⟨1 / R, ω * C - 1 / (ω * L)⟩
    rw [p08_inv_ofReal hR_ne, p08_inv_pure_imag hωL_ne, h_inv_C]
    apply ComplexExt.ext
    · show (1 / R + 0) + 0 = 1 / R
      rw [add_zero, add_zero]
    · show (0 + (-(1 / (ω * L)))) + ω * C = ω * C - 1 / (ω * L)
      rw [zero_add, add_comm, ← sub_eq_add_neg]
  have h_prod : (ω * L) * (ω * C) = sq ω * (L * C) := by
    unfold sq
    exact mul_mul_mul_comm ω L ω C
  have h_im_iff : Y_tank.im = 0 ↔ sq ω * (L * C) = 1 := by
    rw [hY_eq]
    constructor
    · intro him
      have h1 : (ω * L) * (ω * C) = 1 :=
        (eq_div_iff_mul_eq hωL_ne).mp (sub_eq_zero_iff.mp him)
      rw [h_prod] at h1
      exact h1
    · intro hres
      apply sub_eq_zero_iff.mpr
      apply (eq_div_iff_mul_eq hωL_ne).mpr
      rw [h_prod]
      exact hres
  refine ⟨hY_eq, h_im_iff, ?_⟩
  intro hres
  have hY_real : Y_tank = ComplexExt.ofReal (1 / R) := by
    have him0 : Y_tank.im = 0 := h_im_iff.mpr hres
    rw [hY_eq] at him0 ⊢
    exact ComplexExt.ext rfl him0
  rw [hY_real]
  apply p08_cinv_eq_of_mul_eq_one (p08_ofReal_ne_zero (p08_one_div_ne_zero hR_ne))
  rw [p08_ofReal_mul, div_mul_cancel 1 hR_ne]
  rfl

/-- **Theorem 8.10 (`m175_imm_rl_rc_constant_resistance_zobel_twin`)**:
    Complex Zobel constant-resistance parallel twin identity across all nonzero reactances `X ≠ 0`
    and nonzero resistances `R ≠ 0`:
    `⟨R, X⟩⁻¹ + ⟨R, -(R² / X)⟩⁻¹ = ofReal (1 / R)` and `(⟨R, X⟩⁻¹ + ⟨R, -(R² / X)⟩⁻¹)⁻¹ = ofReal R`. -/
theorem m175_imm_rl_rc_constant_resistance_zobel_twin
    (R X : F) (hR : R ≠ 0) (hX : X ≠ 0) :
    ComplexExt.inv ⟨R, X⟩ + ComplexExt.inv ⟨R, -(sq R / X)⟩ = ComplexExt.ofReal (1 / R) ∧
    ComplexExt.inv (ComplexExt.inv ⟨R, X⟩ + ComplexExt.inv ⟨R, -(sq R / X)⟩) = ComplexExt.ofReal R := by
  let Z1 : ComplexExt F := ⟨R, X⟩
  let Z2 : ComplexExt F := ⟨R, -(sq R / X)⟩
  have hZ1 : Z1 ≠ ComplexExt.zero := fun h0 => hR (congrArg ComplexExt.re h0)
  have hZ2 : Z2 ≠ ComplexExt.zero := fun h0 => hR (congrArg ComplexExt.re h0)
  have hZ12 : Z1 * Z2 ≠ ComplexExt.zero := p08_cmul_ne_zero hZ1 hZ2
  have h_prod_eq : Z1 * Z2 = ComplexExt.ofReal R * (Z1 + Z2) := by
    apply ComplexExt.ext
    · show R * R - X * (-(sq R / X)) = R * (R + R) - 0 * (X + (-(sq R / X)))
      rw [mul_neg, sub_eq_add_neg, neg_neg, mul_div_cancel_left (sq R) hX,
          zero_mul, sub_zero, mul_add]
      rfl
    · show R * (-(sq R / X)) + X * R = R * (X + (-(sq R / X))) + 0 * (R + R)
      rw [zero_mul, add_zero, mul_add, mul_comm X R, add_comm]
  have h_adm : ComplexExt.inv Z1 + ComplexExt.inv Z2 = ComplexExt.ofReal (1 / R) := by
    apply p08_ceq_of_cmul_right_cancel hZ12
    calc (ComplexExt.inv Z1 + ComplexExt.inv Z2) * (Z1 * Z2)
      _ = Z1 + Z2 := p08_inv_sum_mul_prod hZ1 hZ2
      _ = ComplexExt.one * (Z1 + Z2) := (p08_cone_mul _).symm
      _ = (ComplexExt.ofReal (1 / R) * ComplexExt.ofReal R) * (Z1 + Z2) := by
          rw [p08_ofReal_mul, div_mul_cancel 1 hR]
          rfl
      _ = ComplexExt.ofReal (1 / R) * (ComplexExt.ofReal R * (Z1 + Z2)) := p08_cmul_assoc _ _ _
      _ = ComplexExt.ofReal (1 / R) * (Z1 * Z2) := by rw [← h_prod_eq]
  refine ⟨h_adm, ?_⟩
  rw [h_adm]
  apply p08_cinv_eq_of_mul_eq_one (p08_ofReal_ne_zero (p08_one_div_ne_zero hR))
  rw [p08_ofReal_mul, div_mul_cancel 1 hR]
  rfl

/-- **Theorem 8.11 (`m175_imm_zobel_rl_rc_matched_all_frequency_network`)**:
    Physical matched `R-L || R-C` Zobel bridge (`L = R² * C`): for EVERY angular frequency `ω > 0`,
    `R > 0`, and `C > 0`, the frequency-dependent inductive branch `⟨R, ω * L⟩` and capacitive
    branch `⟨R, -(1 / (ω * C))⟩` combine in parallel to a frequency-independent pure real
    admittance `ofReal (1 / R)` and pure real driving-point impedance `ofReal R`. -/
theorem m175_imm_zobel_rl_rc_matched_all_frequency_network
    (R ω L C : F)
    (hR : (0 : F) < R) (hω : (0 : F) < ω) (hC : (0 : F) < C)
    (hMatch : L = sq R * C) :
    ComplexExt.inv ⟨R, ω * L⟩ + ComplexExt.inv ⟨R, -(1 / (ω * C))⟩ = ComplexExt.ofReal (1 / R) ∧
    ComplexExt.inv (ComplexExt.inv ⟨R, ω * L⟩ + ComplexExt.inv ⟨R, -(1 / (ω * C))⟩) =
      ComplexExt.ofReal R := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hL_pos : (0 : F) < L := by
    rw [hMatch]
    exact OrderedField.mul_pos (sq_pos_of_ne_zero hR_ne) hC
  have hωL_ne : ω * L ≠ 0 := ne_of_gt (OrderedField.mul_pos hω hL_pos)
  have hωC_ne : ω * C ≠ 0 := ne_of_gt (OrderedField.mul_pos hω hC)
  have h_cap_eq : sq R / (ω * L) = 1 / (ω * C) := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hωL_ne).mpr
    calc (ω * L) * (1 / (ω * C))
      _ = (sq R * (ω * C)) * (1 / (ω * C)) := by
          rw [hMatch, mul_comm ω (sq R * C), mul_assoc (sq R) C ω, mul_comm C ω]
      _ = sq R * ((ω * C) * (1 / (ω * C))) := mul_assoc (sq R) (ω * C) _
      _ = sq R * 1 := by rw [mul_div_cancel_left 1 hωC_ne]
      _ = sq R := mul_one _
  have hz := m175_imm_rl_rc_constant_resistance_zobel_twin R (ω * L) hR_ne hωL_ne
  rw [h_cap_eq] at hz
  exact hz

/-- **Theorem 8.12 (`m175_imm_boucherot_lcl_complex_gyrator`)**:
    Symmetric resonant Boucherot `L-C-L` T-network constant-current source & complex gyrator:
    for series inductive arms `Z_L = ⟨0, X⟩` and shunt capacitive arm `Z_C = ⟨0, -X⟩` (`X ≠ 0`)
    terminated in ANY complex load `Z_load : ComplexExt F`, solving KVL/KCL yields:
    1. `V_in = ⟨0, X⟩ * I_load` and `I_load = ofReal (-(1 / X)) * I * V_in` **completely independent
       of `Z_load`** (even at dead short `Z_load = 0`!),
    2. `I_in = (Z_load / ⟨0, -X⟩) * I_load = -((Z_load / ⟨0, X⟩) * I_load) = (Z_load * V_in) / ofReal (sq X)`,
    3. At dead short (`Z_load = 0`), input current vanishes (`I_in = 0`) while load current stays
       regulated at `(-j / X) V_in`,
    4. For any nonzero load (`Z_load ≠ 0`), driving-point voltage/current obey exact gyrator
       impedance inversion `V_in = (ofReal (sq X) / Z_load) * I_in` (`Z_in = X² / Z_load`). -/
theorem m175_imm_boucherot_lcl_complex_gyrator
    (X : F) (hX : X ≠ 0)
    (Z_load V_in V_mid I_in I_load : ComplexExt F)
    (h_kvl_in  : V_in = (⟨0, X⟩ : ComplexExt F) * I_in + V_mid)
    (h_shunt   : V_mid = (⟨0, -X⟩ : ComplexExt F) * (I_in - I_load))
    (h_kvl_out : V_mid = ((⟨0, X⟩ : ComplexExt F) + Z_load) * I_load) :
    V_in = (⟨0, X⟩ : ComplexExt F) * I_load ∧
    I_load = ComplexExt.ofReal (-(1 / X)) * ComplexExt.I * V_in ∧
    I_in = (Z_load / (⟨0, -X⟩ : ComplexExt F)) * I_load ∧
    I_in = -((Z_load / (⟨0, X⟩ : ComplexExt F)) * I_load) ∧
    (Z_load = ComplexExt.zero → I_in = ComplexExt.zero) ∧
    (Z_load ≠ ComplexExt.zero → V_in = (ComplexExt.ofReal (sq X) / Z_load) * I_in) := by
  have hZL_ZC_zero : (⟨0, X⟩ : ComplexExt F) + ⟨0, -X⟩ = ComplexExt.zero := by
    apply ComplexExt.ext
    · exact add_zero 0
    · exact add_neg_cancel X
  have hneg_ZC : -((⟨0, -X⟩ : ComplexExt F)) = ⟨0, X⟩ := by
    apply ComplexExt.ext
    · exact neg_zero
    · exact neg_neg X
  have h_shunt_exp :
      (⟨0, -X⟩ : ComplexExt F) * (I_in - I_load) =
      (⟨0, -X⟩ : ComplexExt F) * I_in + (⟨0, X⟩ : ComplexExt F) * I_load := by
    calc (⟨0, -X⟩ : ComplexExt F) * (I_in - I_load)
      _ = (⟨0, -X⟩ : ComplexExt F) * (I_in + (-I_load)) := by rw [p08_csub_eq_add_neg]
      _ = (⟨0, -X⟩ : ComplexExt F) * I_in + (⟨0, -X⟩ : ComplexExt F) * (-I_load) :=
          p08_cmul_add _ _ _
      _ = (⟨0, -X⟩ : ComplexExt F) * I_in + (⟨0, X⟩ : ComplexExt F) * I_load := by
          rw [p08_cmul_neg, ← p08_cneg_mul, hneg_ZC]
  have h_vin_eq : V_in = (⟨0, X⟩ : ComplexExt F) * I_load := by
    calc V_in
      _ = (⟨0, X⟩ : ComplexExt F) * I_in + ((⟨0, -X⟩ : ComplexExt F) * I_in + (⟨0, X⟩ : ComplexExt F) * I_load) := by
          rw [h_kvl_in, h_shunt, h_shunt_exp]
      _ = (((⟨0, X⟩ : ComplexExt F) + ⟨0, -X⟩) * I_in) + (⟨0, X⟩ : ComplexExt F) * I_load := by
          rw [← p08_cadd_assoc, ← p08_cadd_mul]
      _ = (⟨0, X⟩ : ComplexExt F) * I_load := by
          rw [hZL_ZC_zero, p08_czero_mul, p08_czero_add]
  have h_gyr_coeff :
      ComplexExt.ofReal (-(1 / X)) * ComplexExt.I = ComplexExt.inv (⟨0, X⟩ : ComplexExt F) := by
    rw [p08_inv_pure_imag hX]
    apply ComplexExt.ext
    · show (-(1 / X)) * 0 - 0 * 1 = 0
      rw [mul_zero, zero_mul, sub_zero]
    · show (-(1 / X)) * 1 + 0 * 0 = -(1 / X)
      rw [mul_one, zero_mul, add_zero]
  have h_iload_eq : I_load = ComplexExt.ofReal (-(1 / X)) * ComplexExt.I * V_in := by
    calc I_load
      _ = (ComplexExt.inv (⟨0, X⟩ : ComplexExt F) * ⟨0, X⟩) * I_load := by
          rw [p08_inv_mul_cancel (p08_pure_imag_ne_zero hX), p08_cone_mul]
      _ = ComplexExt.inv (⟨0, X⟩ : ComplexExt F) * ((⟨0, X⟩ : ComplexExt F) * I_load) :=
          p08_cmul_assoc _ _ _
      _ = ComplexExt.ofReal (-(1 / X)) * ComplexExt.I * V_in := by
          rw [← h_vin_eq, ← h_gyr_coeff]
  have hnegX_ne : -X ≠ 0 := fun h0 => hX (eq_zero_of_neg_eq_zero h0)
  have hZC_ne : (⟨0, -X⟩ : ComplexExt F) ≠ ComplexExt.zero := p08_pure_imag_ne_zero hnegX_ne
  have h_zc_iin : (⟨0, -X⟩ : ComplexExt F) * I_in = Z_load * I_load := by
    apply p08_cadd_left_cancel (a := (⟨0, X⟩ : ComplexExt F) * I_load)
    calc (⟨0, X⟩ : ComplexExt F) * I_load + (⟨0, -X⟩ : ComplexExt F) * I_in
      _ = (⟨0, -X⟩ : ComplexExt F) * I_in + (⟨0, X⟩ : ComplexExt F) * I_load := p08_cadd_comm _ _
      _ = V_mid := by rw [← h_shunt_exp, ← h_shunt]
      _ = (⟨0, X⟩ : ComplexExt F) * I_load + Z_load * I_load := by
          rw [h_kvl_out, p08_cadd_mul]
  have h_iin_zc : I_in = (Z_load / (⟨0, -X⟩ : ComplexExt F)) * I_load := by
    calc I_in
      _ = (ComplexExt.inv (⟨0, -X⟩ : ComplexExt F) * ⟨0, -X⟩) * I_in := by
          rw [p08_inv_mul_cancel hZC_ne, p08_cone_mul]
      _ = ComplexExt.inv (⟨0, -X⟩ : ComplexExt F) * (Z_load * I_load) := by
          rw [p08_cmul_assoc, h_zc_iin]
      _ = (Z_load * ComplexExt.inv (⟨0, -X⟩ : ComplexExt F)) * I_load := by
          rw [← p08_cmul_assoc, p08_cmul_comm (ComplexExt.inv ⟨0, -X⟩) Z_load]
      _ = (Z_load / (⟨0, -X⟩ : ComplexExt F)) * I_load := rfl
  have h_inv_neg :
      ComplexExt.inv (⟨0, -X⟩ : ComplexExt F) = -(ComplexExt.inv (⟨0, X⟩ : ComplexExt F)) := by
    apply p08_cinv_eq_of_mul_eq_one hZC_ne
    calc (⟨0, -X⟩ : ComplexExt F) * (-(ComplexExt.inv (⟨0, X⟩ : ComplexExt F)))
      _ = -((⟨0, -X⟩ : ComplexExt F) * ComplexExt.inv (⟨0, X⟩ : ComplexExt F)) := p08_cmul_neg _ _
      _ = ((-((⟨0, -X⟩ : ComplexExt F))) * ComplexExt.inv (⟨0, X⟩ : ComplexExt F)) :=
          (p08_cneg_mul _ _).symm
      _ = ComplexExt.one := by rw [hneg_ZC, p08_mul_inv_cancel (p08_pure_imag_ne_zero hX)]
  have h_iin_neg_zl : I_in = -((Z_load / (⟨0, X⟩ : ComplexExt F)) * I_load) := by
    calc I_in
      _ = (Z_load * ComplexExt.inv (⟨0, -X⟩ : ComplexExt F)) * I_load := h_iin_zc
      _ = -((Z_load * ComplexExt.inv (⟨0, X⟩ : ComplexExt F)) * I_load) := by
          rw [h_inv_neg, p08_cmul_neg, p08_cneg_mul]
      _ = -((Z_load / (⟨0, X⟩ : ComplexExt F)) * I_load) := rfl
  have h_zc_zl_sq :
      (⟨0, -X⟩ : ComplexExt F) * ⟨0, X⟩ = ComplexExt.ofReal (sq X) := by
    apply ComplexExt.ext
    · show (0 : F) * 0 - (-X) * X = sq X
      unfold sq
      rw [zero_mul, neg_mul, sub_eq_add_neg, zero_add, neg_neg]
    · show (0 : F) * X + (-X) * 0 = 0
      rw [zero_mul, mul_zero, add_zero]
  refine ⟨h_vin_eq, h_iload_eq, h_iin_zc, h_iin_neg_zl, ?_, ?_⟩
  · intro hshort
    rw [h_iin_zc, hshort]
    show (ComplexExt.zero * ComplexExt.inv (⟨0, -X⟩ : ComplexExt F)) * I_load = ComplexExt.zero
    rw [p08_czero_mul, p08_czero_mul]
  · intro hZload_ne
    have h_sq_iin : ComplexExt.ofReal (sq X) * I_in = Z_load * V_in := by
      calc ComplexExt.ofReal (sq X) * I_in
        _ = ((⟨0, -X⟩ : ComplexExt F) * ⟨0, X⟩) * I_in := by rw [← h_zc_zl_sq]
        _ = (⟨0, X⟩ : ComplexExt F) * ((⟨0, -X⟩ : ComplexExt F) * I_in) := by
            rw [p08_cmul_comm (⟨0, -X⟩ : ComplexExt F) ⟨0, X⟩, p08_cmul_assoc]
        _ = (⟨0, X⟩ : ComplexExt F) * (Z_load * I_load) := by rw [h_zc_iin]
        _ = Z_load * ((⟨0, X⟩ : ComplexExt F) * I_load) := by
            rw [← p08_cmul_assoc, p08_cmul_comm (⟨0, X⟩ : ComplexExt F) Z_load, p08_cmul_assoc]
        _ = Z_load * V_in := by rw [← h_vin_eq]
    calc V_in
      _ = (ComplexExt.inv Z_load * Z_load) * V_in := by
          rw [p08_inv_mul_cancel hZload_ne, p08_cone_mul]
      _ = ComplexExt.inv Z_load * (ComplexExt.ofReal (sq X) * I_in) := by
          rw [p08_cmul_assoc, ← h_sq_iin]
      _ = (ComplexExt.ofReal (sq X) * ComplexExt.inv Z_load) * I_in := by
          rw [← p08_cmul_assoc, p08_cmul_comm (ComplexExt.inv Z_load) (ComplexExt.ofReal (sq X))]
      _ = (ComplexExt.ofReal (sq X) / Z_load) * I_in := rfl

/-- **Theorem 8.13 (`m175_imm_boucherot_lcl_witness_and_passivity`)**:
    Constructive existence witness & Brune passivity preservation for the Boucherot `L-C-L` gyrator:
    1. At physical resonance `ω² (L * C) = 1` (`ω > 0, L > 0, C > 0`), `X = ω * L ≠ 0` and the
       capacitive arm impedance `⟨0, -(1 / (ω * C))⟩` equals `⟨0, -X⟩`,
    2. For EVERY `(V_in, Z_load)` (including dead short `Z_load = 0`), explicit branch phasors
       `(V_mid, I_in, I_load)` constructively satisfy all three Boucherot T-network KVL/KCL laws,
    3. Whenever `Z_load` is strictly passive (`Re(Z_load) > 0`), the inverted Boucherot driving-point
       impedance `Z_in = ofReal (sq X) / Z_load` is strictly passive (`Re(Z_in) > 0`). -/
theorem m175_imm_boucherot_lcl_witness_and_passivity
    (ω L C : F) (hω : (0 : F) < ω) (hL : (0 : F) < L) (hC : (0 : F) < C)
    (h_res : sq ω * (L * C) = 1)
    (V_in Z_load : ComplexExt F) :
    let X := ω * L
    let I_load := ComplexExt.ofReal (-(1 / X)) * ComplexExt.I * V_in
    let I_in := (Z_load * V_in) / ComplexExt.ofReal (sq X)
    let V_mid := ((⟨0, X⟩ : ComplexExt F) + Z_load) * I_load
    X ≠ 0 ∧
    (⟨0, -(1 / (ω * C))⟩ : ComplexExt F) = ⟨0, -X⟩ ∧
    V_in = (⟨0, X⟩ : ComplexExt F) * I_in + V_mid ∧
    V_mid = (⟨0, -X⟩ : ComplexExt F) * (I_in - I_load) ∧
    V_mid = ((⟨0, X⟩ : ComplexExt F) + Z_load) * I_load ∧
    ((0 : F) < Z_load.re → (0 : F) < (ComplexExt.ofReal (sq X) / Z_load).re) := by
  intro X I_load I_in V_mid
  have hX_pos : (0 : F) < X := OrderedField.mul_pos hω hL
  have hX_ne : X ≠ 0 := ne_of_gt hX_pos
  have hsqX_pos : (0 : F) < sq X := sq_pos_of_ne_zero hX_ne
  have hsqX_ne : sq X ≠ 0 := ne_of_gt hsqX_pos
  have h_cap_X : 1 / (ω * C) = X := by
    have h0 := ((m175_imm_series_rlc_resonance_pure_real_iff 0 ω L C hω hL hC).1).mpr h_res
    exact (sub_eq_zero_iff.mp h0).symm
  have h_cap_arm : (⟨0, -(1 / (ω * C))⟩ : ComplexExt F) = ⟨0, -X⟩ := by
    rw [h_cap_X]
  have h_gyr_coeff :
      ComplexExt.ofReal (-(1 / X)) * ComplexExt.I = ComplexExt.inv (⟨0, X⟩ : ComplexExt F) := by
    rw [p08_inv_pure_imag hX_ne]
    apply ComplexExt.ext
    · show (-(1 / X)) * 0 - 0 * 1 = 0
      rw [mul_zero, zero_mul, sub_zero]
    · show (-(1 / X)) * 1 + 0 * 0 = -(1 / X)
      rw [mul_one, zero_mul, add_zero]
  have h_zl_iload : (⟨0, X⟩ : ComplexExt F) * I_load = V_in := by
    show (⟨0, X⟩ : ComplexExt F) * (ComplexExt.ofReal (-(1 / X)) * ComplexExt.I * V_in) = V_in
    rw [h_gyr_coeff, ← p08_cmul_assoc, p08_mul_inv_cancel (p08_pure_imag_ne_zero hX_ne), p08_cone_mul]
  have h_zc_zl_sq :
      (⟨0, -X⟩ : ComplexExt F) * ⟨0, X⟩ = ComplexExt.ofReal (sq X) := by
    apply ComplexExt.ext
    · show (0 : F) * 0 - (-X) * X = sq X
      unfold sq
      rw [zero_mul, neg_mul, sub_eq_add_neg, zero_add, neg_neg]
    · show (0 : F) * X + (-X) * 0 = 0
      rw [zero_mul, mul_zero, add_zero]
  have h_zc_iin : (⟨0, -X⟩ : ComplexExt F) * I_in = Z_load * I_load := by
    apply p08_ceq_of_cmul_right_cancel (p08_pure_imag_ne_zero hX_ne)
    calc ((⟨0, -X⟩ : ComplexExt F) * I_in) * ⟨0, X⟩
      _ = I_in * ((⟨0, -X⟩ : ComplexExt F) * ⟨0, X⟩) := by
          rw [p08_cmul_comm (⟨0, -X⟩ : ComplexExt F) I_in, p08_cmul_assoc]
      _ = ((Z_load * V_in) * ComplexExt.inv (ComplexExt.ofReal (sq X))) * ComplexExt.ofReal (sq X) := by
          rw [h_zc_zl_sq]
          rfl
      _ = Z_load * V_in := by
          rw [p08_cmul_assoc, p08_inv_mul_cancel (p08_ofReal_ne_zero hsqX_ne), p08_cmul_one]
      _ = Z_load * ((⟨0, X⟩ : ComplexExt F) * I_load) := by rw [← h_zl_iload]
      _ = (Z_load * I_load) * ⟨0, X⟩ := by
          rw [p08_cmul_comm (⟨0, X⟩ : ComplexExt F) I_load, ← p08_cmul_assoc]
  have hneg_ZC : -((⟨0, -X⟩ : ComplexExt F)) = ⟨0, X⟩ := by
    apply ComplexExt.ext
    · exact neg_zero
    · exact neg_neg X
  have h_shunt_ok : V_mid = (⟨0, -X⟩ : ComplexExt F) * (I_in - I_load) := by
    calc V_mid
      _ = (⟨0, X⟩ : ComplexExt F) * I_load + Z_load * I_load := p08_cadd_mul _ _ _
      _ = (⟨0, -X⟩ : ComplexExt F) * I_in + (⟨0, X⟩ : ComplexExt F) * I_load := by
          rw [h_zc_iin, p08_cadd_comm]
      _ = (⟨0, -X⟩ : ComplexExt F) * I_in + (⟨0, -X⟩ : ComplexExt F) * (-I_load) := by
          rw [p08_cmul_neg, ← p08_cneg_mul, hneg_ZC]
      _ = (⟨0, -X⟩ : ComplexExt F) * (I_in - I_load) := by
          rw [← p08_cmul_add, ← p08_csub_eq_add_neg]
  have hZL_ZC_zero : (⟨0, X⟩ : ComplexExt F) + ⟨0, -X⟩ = ComplexExt.zero := by
    apply ComplexExt.ext
    · exact add_zero 0
    · exact add_neg_cancel X
  have h_kvl_in_ok : V_in = (⟨0, X⟩ : ComplexExt F) * I_in + V_mid := by
    calc V_in
      _ = ComplexExt.zero * I_in + (⟨0, X⟩ : ComplexExt F) * I_load := by
          rw [p08_czero_mul, p08_czero_add, h_zl_iload]
      _ = ((⟨0, X⟩ : ComplexExt F) + ⟨0, -X⟩) * I_in + (⟨0, X⟩ : ComplexExt F) * I_load := by
          rw [hZL_ZC_zero]
      _ = (⟨0, X⟩ : ComplexExt F) * I_in + ((⟨0, -X⟩ : ComplexExt F) * I_in + (⟨0, X⟩ : ComplexExt F) * I_load) := by
          rw [p08_cadd_mul, p08_cadd_assoc]
      _ = (⟨0, X⟩ : ComplexExt F) * I_in + V_mid := by
          rw [h_zc_iin, p08_cadd_comm (Z_load * I_load) _, ← p08_cadd_mul]
  refine ⟨hX_ne, h_cap_arm, h_kvl_in_ok, h_shunt_ok, rfl, ?_⟩
  intro hZ_re_pos
  have hY_re_pos : (0 : F) < (ComplexExt.inv Z_load).re :=
    (m175_imm_strict_positive_real_inversion_iff Z_load).mp hZ_re_pos
  have h_re_eq : (ComplexExt.ofReal (sq X) / Z_load).re = sq X * (ComplexExt.inv Z_load).re := by
    show sq X * (ComplexExt.inv Z_load).re - 0 * (ComplexExt.inv Z_load).im =
         sq X * (ComplexExt.inv Z_load).re
    rw [zero_mul, sub_zero]
  rw [h_re_eq]
  exact OrderedField.mul_pos hsqX_pos hY_re_pos

end M175ComplexImmittanceAndBoucherot


/-! ### Source Segment: `part09_complex_cayley_smith.lean` -/

/-! ### Part 9: Complex Cayley/Möbius Scattering Reflection (`Γ = (Z - Z₀)/(Z + Z₀)`), Exact Smith-Chart Power Identity (`1 - |Γ|² = 4 Z₀ Re(Z) / |Z + Z₀|²`) & 3-Way Bidirectional Passivity/Unitarity/Amplification Trichotomy -/

section M175ComplexCayleyScatteringSmithChart

/-! #### Private Scalar (`OrderedField F`) Algebraic & Order Helpers (`p09_...`) -/

private theorem p09_two_mul {F : Type u} [OrderedField F] (x : F) : (2 : F) * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem p09_two_mul_two {F : Type u} [OrderedField F] : (2 : F) * 2 = 4 := by
  show (2 : F) * 2 = (1 + 1) + (1 + 1)
  rw [p09_two_mul]
  rfl

private theorem p09_zero_sub {F : Type u} [OrderedField F] (a : F) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem p09_sub_neg {F : Type u} [OrderedField F] (a b : F) : a - (-b) = a + b := by
  rw [sub_eq_add_neg, neg_neg]

private theorem p09_add_sub_add_right {F : Type u} [OrderedField F] (a b c : F) :
    (a + c) - (b + c) = a - b := by
  rw [← sub_add_sub_comm, sub_self, add_zero]

private theorem p09_diff_of_sq {F : Type u} [OrderedField F] (a b : F) :
    sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  apply Eq.symm
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem p09_sq_add_sub_sq_sub {F : Type u} [OrderedField F] (r s : F) :
    sq (r + s) - sq (r - s) = 4 * s * r := by
  have h_sub : (r + s) - (r - s) = 2 * s := by
    calc (r + s) - (r - s)
      _ = (r + s) - (r + (-s)) := by rw [sub_eq_add_neg r s]
      _ = (r - r) + (s - (-s)) := (sub_add_sub_comm r r s (-s)).symm
      _ = s + s := by rw [sub_self, zero_add, p09_sub_neg]
      _ = 2 * s := (p09_two_mul s).symm
  have h_add : (r + s) + (r - s) = 2 * r := by
    calc (r + s) + (r - s)
      _ = (r + s) + (r + (-s)) := by rw [sub_eq_add_neg r s]
      _ = (r + r) + (s + (-s)) := add_add_add_comm r s r (-s)
      _ = r + r := by rw [add_neg_cancel, add_zero]
      _ = 2 * r := (p09_two_mul r).symm
  calc sq (r + s) - sq (r - s)
    _ = ((r + s) - (r - s)) * ((r + s) + (r - s)) := p09_diff_of_sq (r + s) (r - s)
    _ = (2 * s) * (2 * r) := by rw [h_sub, h_add]
    _ = (2 * 2) * (s * r) := mul_mul_mul_comm 2 s 2 r
    _ = 4 * (s * r) := by rw [p09_two_mul_two]
    _ = 4 * s * r := (mul_assoc 4 s r).symm

private theorem p09_div_self {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem p09_zero_div {F : Type u} [OrderedField F] (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem p09_add_div {F : Type u} [OrderedField F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem p09_sub_div {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem p09_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private theorem p09_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]

private theorem p09_lt_one_iff_sub_pos {F : Type u} [OrderedField F] (g : F) :
    g < 1 ↔ (0 : F) < 1 - g := by
  constructor
  · intro h
    have h1 := OrderedField.add_lt_add_left h (-g)
    rw [neg_add_cancel, add_comm (-g) 1, ← sub_eq_add_neg] at h1
    exact h1
  · intro h
    have h1 := OrderedField.add_lt_add_left h g
    rw [add_zero, add_comm g (1 - g), sub_add_cancel] at h1
    exact h1

private theorem p09_eq_one_iff_sub_eq_zero {F : Type u} [OrderedField F] (g : F) :
    g = 1 ↔ 1 - g = 0 := by
  constructor
  · intro h
    rw [h, sub_self]
  · intro h
    exact ((sub_eq_zero_iff (a := (1 : F)) (b := g)).mp h).symm

private theorem p09_one_lt_iff_sub_neg {F : Type u} [OrderedField F] (g : F) :
    1 < g ↔ 1 - g < 0 := by
  constructor
  · intro h
    have h1 := OrderedField.add_lt_add_left h (-g)
    rw [neg_add_cancel, add_comm (-g) 1, ← sub_eq_add_neg] at h1
    exact h1
  · intro h
    have h1 := OrderedField.add_lt_add_left h g
    rw [add_zero, add_comm g (1 - g), sub_add_cancel] at h1
    exact h1

private theorem p09_neg_iff_neg_pos {F : Type u} [OrderedField F] (x : F) :
    x < 0 ↔ (0 : F) < -x := by
  constructor
  · exact neg_pos_of_neg
  · intro h
    have h1 := OrderedField.add_lt_add_left h x
    rw [add_zero, add_neg_cancel] at h1
    exact h1

private theorem p09_mul_pos_iff_of_pos_left {F : Type u} [OrderedField F]
    {k r : F} (hk : (0 : F) < k) :
    (0 : F) < k * r ↔ (0 : F) < r := by
  constructor
  · intro hkr
    have hinv : (0 : F) < inv k := inv_pos hk
    have hm : (0 : F) < inv k * (k * r) := OrderedField.mul_pos hinv hkr
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt hk), one_mul] at hm
    exact hm
  · intro hr
    exact OrderedField.mul_pos hk hr

private theorem p09_mul_eq_zero_iff_of_pos_left {F : Type u} [OrderedField F]
    {k r : F} (hk : (0 : F) < k) :
    k * r = 0 ↔ r = 0 := by
  constructor
  · intro hkr
    calc r
      _ = 1 * r := (one_mul r).symm
      _ = (inv k * k) * r := by rw [inv_mul_cancel (ne_of_gt hk)]
      _ = inv k * (k * r) := mul_assoc (inv k) k r
      _ = 0 := by rw [hkr, mul_zero]
  · intro hr
    rw [hr, mul_zero]

private theorem p09_mul_neg_iff_of_pos_left {F : Type u} [OrderedField F]
    {k r : F} (hk : (0 : F) < k) :
    k * r < 0 ↔ r < 0 := by
  have h_neg_mul : -(k * r) = k * (-r) := (mul_neg k r).symm
  constructor
  · intro hkr
    have h1 : (0 : F) < -(k * r) := (p09_neg_iff_neg_pos (k * r)).mp hkr
    rw [h_neg_mul] at h1
    have h2 : (0 : F) < -r := (p09_mul_pos_iff_of_pos_left hk).mp h1
    exact (p09_neg_iff_neg_pos r).mpr h2
  · intro hr
    have h1 : (0 : F) < -r := (p09_neg_iff_neg_pos r).mp hr
    have h2 : (0 : F) < k * (-r) := (p09_mul_pos_iff_of_pos_left hk).mpr h1
    rw [← h_neg_mul] at h2
    exact (p09_neg_iff_neg_pos (k * r)).mpr h2

private theorem p09_brahmagupta_scalar {F : Type u} [OrderedField F] (a b c d : F) :
    sq (a * c - b * d) + sq (a * d + b * c) = (sq a + sq b) * (sq c + sq d) := by
  unfold sq
  have h_cross : (a * c) * (b * d) = (a * d) * (b * c) := by
    calc (a * c) * (b * d)
      _ = (a * b) * (c * d) := mul_mul_mul_comm a c b d
      _ = (a * b) * (d * c) := by rw [mul_comm c d]
      _ = (a * d) * (b * c) := (mul_mul_mul_comm a d b c).symm
  have h_sub_sq : ∀ x y : F, (x - y) * (x - y) = (x * x - y * x) + (y * y - x * y) := by
    intro x y
    calc (x - y) * (x - y)
      _ = (x - y) * (x + (-y)) := by rw [← sub_eq_add_neg]
      _ = (x - y) * x + (x - y) * (-y) := mul_add (x - y) x (-y)
      _ = (x * x - y * x) + (y * y - x * y) := by
          rw [sub_mul x y x, mul_neg (x - y) y, sub_mul x y y, neg_sub]
  have h_add_sq : ∀ x y : F, (x + y) * (x + y) = (y * x + x * x) + (x * y + y * y) := by
    intro x y
    calc (x + y) * (x + y)
      _ = (x + y) * x + (x + y) * y := mul_add (x + y) x y
      _ = (x * x + y * x) + (x * y + y * y) := by rw [add_mul, add_mul]
      _ = (y * x + x * x) + (x * y + y * y) := by rw [add_comm (x * x) (y * x)]
  have h_cancel_mid : ∀ u m v : F, (u - m) + (m + v) = u + v := by
    intro u m v
    rw [← add_assoc, sub_add_cancel]
  have h_m1 : (b * d) * (a * c) = (b * c) * (a * d) := by
    rw [mul_comm (b * d) (a * c), h_cross, mul_comm (a * d) (b * c)]
  calc (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c)
    _ = (((a * c) * (a * c) - (b * d) * (a * c)) + ((b * d) * (b * d) - (a * c) * (b * d))) +
        (((b * c) * (a * d) + (a * d) * (a * d)) + ((a * d) * (b * c) + (b * c) * (b * c))) := by
        rw [h_sub_sq (a * c) (b * d), h_add_sq (a * d) (b * c)]
    _ = (((a * c) * (a * c) - (b * c) * (a * d)) + ((b * c) * (a * d) + (a * d) * (a * d))) +
        (((b * d) * (b * d) - (a * d) * (b * c)) + ((a * d) * (b * c) + (b * c) * (b * c))) := by
        rw [h_m1, h_cross]
        exact add_add_add_comm _ _ _ _
    _ = ((a * c) * (a * c) + (a * d) * (a * d)) +
        ((b * d) * (b * d) + (b * c) * (b * c)) := by
        rw [h_cancel_mid, h_cancel_mid]
    _ = ((a * a) * (c * c) + (a * a) * (d * d)) +
        ((b * b) * (c * c) + (b * b) * (d * d)) := by
        rw [mul_mul_mul_comm a c a c, mul_mul_mul_comm a d a d,
            mul_mul_mul_comm b d b d, mul_mul_mul_comm b c b c,
            add_comm ((b * b) * (d * d)) ((b * b) * (c * c))]
    _ = (a * a) * (c * c + d * d) + (b * b) * (c * c + d * d) := by
        rw [← mul_add, ← mul_add]
    _ = (a * a + b * b) * (c * c + d * d) := (add_mul (a * a) (b * b) (c * c + d * d)).symm

/-! #### Private Constructive Field & Norm Helpers on `ComplexExt F` (`p09_...`) -/

private theorem p09_normSq_zero {F : Type u} [OrderedField F] :
    ComplexExt.normSq (ComplexExt.zero : ComplexExt F) = 0 := by
  unfold ComplexExt.normSq ComplexExt.zero sq
  dsimp
  rw [mul_zero, add_zero]

private theorem p09_normSq_one {F : Type u} [OrderedField F] :
    ComplexExt.normSq (ComplexExt.one : ComplexExt F) = 1 := by
  unfold ComplexExt.normSq ComplexExt.one sq
  dsimp
  rw [mul_one, mul_zero, add_zero]

private theorem p09_normSq_pos_of_ne_zero {F : Type u} [OrderedField F]
    {z : ComplexExt F} (hz : z ≠ ComplexExt.zero) :
    (0 : F) < ComplexExt.normSq z := by
  unfold ComplexExt.normSq
  cases OrderedField.lt_trichotomy 0 z.re with
  | inl hre_pos =>
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hre_pos)) (sq_nonneg z.im)
  | inr hre_rest =>
    cases hre_rest with
    | inl hre_zero =>
      cases OrderedField.lt_trichotomy 0 z.im with
      | inl him_pos =>
        exact add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero (ne_of_gt him_pos))
      | inr him_rest =>
        cases him_rest with
        | inl him_zero =>
          have h_eq : z = ComplexExt.zero := ComplexExt.ext hre_zero.symm him_zero.symm
          exact False.elim (hz h_eq)
        | inr him_neg =>
          have him_ne : z.im ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ him_neg)
          exact add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero him_ne)
    | inr hre_neg =>
      have hre_ne : z.re ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hre_neg)
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hre_ne) (sq_nonneg z.im)

private theorem p09_normSq_ne_zero {F : Type u} [OrderedField F]
    {z : ComplexExt F} (hz : z ≠ ComplexExt.zero) :
    ComplexExt.normSq z ≠ 0 :=
  ne_of_gt (p09_normSq_pos_of_ne_zero hz)

private theorem p09_normSq_mul {F : Type u} [OrderedField F]
    (z w : ComplexExt F) :
    ComplexExt.normSq (z * w) = ComplexExt.normSq z * ComplexExt.normSq w :=
  p09_brahmagupta_scalar z.re z.im w.re w.im

private theorem p09_mul_inv_cancel {F : Type u} [OrderedField F]
    {z : ComplexExt F} (hz : z ≠ ComplexExt.zero) :
    z * ComplexExt.inv z = ComplexExt.one := by
  have hD : ComplexExt.normSq z ≠ 0 := p09_normSq_ne_zero hz
  apply ComplexExt.ext
  · show z.re * (z.re / ComplexExt.normSq z) - z.im * ((-z.im) / ComplexExt.normSq z) = 1
    calc z.re * (z.re / ComplexExt.normSq z) - z.im * ((-z.im) / ComplexExt.normSq z)
      _ = (z.re * z.re) / ComplexExt.normSq z - (z.im * (-z.im)) / ComplexExt.normSq z := by
          rw [← p09_mul_div_assoc, ← p09_mul_div_assoc]
      _ = (z.re * z.re) / ComplexExt.normSq z - (-((z.im * z.im) / ComplexExt.normSq z)) := by
          rw [mul_neg, p09_neg_div]
      _ = (z.re * z.re + z.im * z.im) / ComplexExt.normSq z := by
          rw [p09_sub_neg, ← p09_add_div]
      _ = ComplexExt.normSq z / ComplexExt.normSq z := rfl
      _ = 1 := p09_div_self hD
  · show z.re * ((-z.im) / ComplexExt.normSq z) + z.im * (z.re / ComplexExt.normSq z) = 0
    calc z.re * ((-z.im) / ComplexExt.normSq z) + z.im * (z.re / ComplexExt.normSq z)
      _ = (z.re * (-z.im) + z.im * z.re) / ComplexExt.normSq z := by
          rw [← p09_mul_div_assoc, ← p09_mul_div_assoc, ← p09_add_div]
      _ = (-(z.re * z.im) + z.re * z.im) / ComplexExt.normSq z := by
          rw [mul_neg, mul_comm z.im z.re]
      _ = (0 : F) / ComplexExt.normSq z := by rw [neg_add_cancel]
      _ = 0 := p09_zero_div _

private theorem p09_normSq_inv {F : Type u} [OrderedField F]
    {z : ComplexExt F} (hz : z ≠ ComplexExt.zero) :
    ComplexExt.normSq (ComplexExt.inv z) = inv (ComplexExt.normSq z) := by
  have hD : ComplexExt.normSq z ≠ 0 := p09_normSq_ne_zero hz
  apply eq_of_mul_right_cancel hD
  calc ComplexExt.normSq (ComplexExt.inv z) * ComplexExt.normSq z
    _ = ComplexExt.normSq z * ComplexExt.normSq (ComplexExt.inv z) := mul_comm _ _
    _ = ComplexExt.normSq (z * ComplexExt.inv z) := (p09_normSq_mul z (ComplexExt.inv z)).symm
    _ = ComplexExt.normSq (ComplexExt.one : ComplexExt F) := by rw [p09_mul_inv_cancel hz]
    _ = 1 := p09_normSq_one
    _ = inv (ComplexExt.normSq z) * ComplexExt.normSq z := (inv_mul_cancel hD).symm

private theorem p09_cext_add_comm {F : Type u} [OrderedField F]
    (z w : ComplexExt F) : z + w = w + z :=
  ComplexExt.ext (add_comm z.re w.re) (add_comm z.im w.im)

private theorem p09_cext_sub_eq_add_neg {F : Type u} [OrderedField F]
    (z w : ComplexExt F) : z - w = z + (-w) :=
  ComplexExt.ext (sub_eq_add_neg z.re w.re) (sub_eq_add_neg z.im w.im)

private theorem p09_cext_neg_sub {F : Type u} [OrderedField F]
    (z w : ComplexExt F) : -(z - w) = w - z :=
  ComplexExt.ext (neg_sub z.re w.re) (neg_sub z.im w.im)

private theorem p09_cext_sub_self {F : Type u} [OrderedField F]
    (z : ComplexExt F) : z - z = ComplexExt.zero :=
  ComplexExt.ext (sub_self z.re) (sub_self z.im)

private theorem p09_cext_add_sub_add {F : Type u} [OrderedField F]
    (a b : ComplexExt F) : (a + b) + (a - b) = a + a := by
  apply ComplexExt.ext
  · show (a.re + b.re) + (a.re - b.re) = a.re + a.re
    rw [sub_eq_add_neg a.re b.re, add_add_add_comm, add_neg_cancel, add_zero]
  · show (a.im + b.im) + (a.im - b.im) = a.im + a.im
    rw [sub_eq_add_neg a.im b.im, add_add_add_comm, add_neg_cancel, add_zero]

private theorem p09_cext_add_sub_sub {F : Type u} [OrderedField F]
    (a b : ComplexExt F) : (a + b) - (a - b) = b + b := by
  apply ComplexExt.ext
  · show (a.re + b.re) - (a.re - b.re) = b.re + b.re
    rw [sub_eq_add_neg a.re b.re, ← sub_add_sub_comm, sub_self, zero_add, p09_sub_neg]
  · show (a.im + b.im) - (a.im - b.im) = b.im + b.im
    rw [sub_eq_add_neg a.im b.im, ← sub_add_sub_comm, sub_self, zero_add, p09_sub_neg]

private theorem p09_mul_comm {F : Type u} [OrderedField F]
    (z w : ComplexExt F) : z * w = w * z := by
  apply ComplexExt.ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [mul_comm z.re w.re, mul_comm z.im w.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [mul_comm z.re w.im, mul_comm z.im w.re, add_comm]

private theorem p09_inv_mul_cancel {F : Type u} [OrderedField F]
    {z : ComplexExt F} (hz : z ≠ ComplexExt.zero) :
    ComplexExt.inv z * z = ComplexExt.one := by
  rw [p09_mul_comm, p09_mul_inv_cancel hz]

private theorem p09_mul_one {F : Type u} [OrderedField F]
    (z : ComplexExt F) : z * ComplexExt.one = z := by
  apply ComplexExt.ext
  · show z.re * 1 - z.im * 0 = z.re
    rw [mul_one, mul_zero, sub_zero]
  · show z.re * 0 + z.im * 1 = z.im
    rw [mul_zero, mul_one, zero_add]

private theorem p09_one_mul {F : Type u} [OrderedField F]
    (z : ComplexExt F) : ComplexExt.one * z = z := by
  rw [p09_mul_comm, p09_mul_one]

private theorem p09_mul_zero {F : Type u} [OrderedField F]
    (z : ComplexExt F) : z * ComplexExt.zero = ComplexExt.zero := by
  apply ComplexExt.ext
  · show z.re * 0 - z.im * 0 = 0
    rw [mul_zero, mul_zero, sub_self]
  · show z.re * 0 + z.im * 0 = 0
    rw [mul_zero, mul_zero, add_zero]

private theorem p09_zero_mul {F : Type u} [OrderedField F]
    (z : ComplexExt F) : ComplexExt.zero * z = ComplexExt.zero := by
  rw [p09_mul_comm, p09_mul_zero]

private theorem p09_neg_mul {F : Type u} [OrderedField F]
    (z w : ComplexExt F) : (-z) * w = -(z * w) := by
  apply ComplexExt.ext
  · show (-z.re) * w.re - (-z.im) * w.im = -(z.re * w.re - z.im * w.im)
    rw [neg_mul, neg_mul, sub_eq_add_neg (-(z.re * w.re)), neg_neg,
        sub_eq_add_neg (z.re * w.re), neg_add, neg_neg]
  · show (-z.re) * w.im + (-z.im) * w.re = -(z.re * w.im + z.im * w.re)
    rw [neg_mul, neg_mul, ← neg_add]

private theorem p09_mul_neg {F : Type u} [OrderedField F]
    (z w : ComplexExt F) : z * (-w) = -(z * w) := by
  rw [p09_mul_comm z (-w), p09_neg_mul, p09_mul_comm w z]

private theorem p09_left_distrib {F : Type u} [OrderedField F]
    (u v w : ComplexExt F) : u * (v + w) = u * v + u * w := by
  apply ComplexExt.ext
  · show u.re * (v.re + w.re) - u.im * (v.im + w.im) =
         (u.re * v.re - u.im * v.im) + (u.re * w.re - u.im * w.im)
    rw [mul_add, mul_add]
    exact (sub_add_sub_comm _ _ _ _).symm
  · show u.re * (v.im + w.im) + u.im * (v.re + w.re) =
         (u.re * v.im + u.im * v.re) + (u.re * w.im + u.im * w.re)
    rw [mul_add, mul_add]
    exact add_add_add_comm _ _ _ _

private theorem p09_right_distrib {F : Type u} [OrderedField F]
    (u v w : ComplexExt F) : (u + v) * w = u * w + v * w := by
  rw [p09_mul_comm (u + v) w, p09_left_distrib, p09_mul_comm w u, p09_mul_comm w v]

private theorem p09_mul_sub {F : Type u} [OrderedField F]
    (u v w : ComplexExt F) : u * (v - w) = u * v - u * w := by
  rw [p09_cext_sub_eq_add_neg v w, p09_left_distrib, p09_mul_neg, ← p09_cext_sub_eq_add_neg]

private theorem p09_sub_mul {F : Type u} [OrderedField F]
    (u v w : ComplexExt F) : (u - v) * w = u * w - v * w := by
  rw [p09_cext_sub_eq_add_neg u v, p09_right_distrib, p09_neg_mul, ← p09_cext_sub_eq_add_neg]

private theorem p09_mul_assoc {F : Type u} [OrderedField F]
    (u v w : ComplexExt F) : (u * v) * w = u * (v * w) := by
  have h_re_rearr : ∀ a b c d : F, (a - b) - (c + d) = (a - c) - (d + b) := by
    intro a b c d
    rw [sub_eq_add_neg (a - b), sub_eq_add_neg a b, neg_add,
        add_add_add_comm a (-b) (-c) (-d), add_comm (-b) (-d),
        ← neg_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have h_im_rearr : ∀ a b c d : F, (a - b) + (c + d) = (a + c) + (d - b) := by
    intro a b c d
    rw [sub_eq_add_neg a b, add_add_add_comm a (-b) c d,
        add_comm (-b) d, ← sub_eq_add_neg d b]
  apply ComplexExt.ext
  · show (u.re * v.re - u.im * v.im) * w.re - (u.re * v.im + u.im * v.re) * w.im =
         u.re * (v.re * w.re - v.im * w.im) - u.im * (v.re * w.im + v.im * w.re)
    rw [sub_mul, add_mul, mul_sub, mul_add,
        ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact h_re_rearr _ _ _ _
  · show (u.re * v.re - u.im * v.im) * w.im + (u.re * v.im + u.im * v.re) * w.re =
         u.re * (v.re * w.im + v.im * w.re) + u.im * (v.re * w.re - v.im * w.im)
    rw [sub_mul, add_mul, mul_add, mul_sub,
        ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact h_im_rearr _ _ _ _

private theorem p09_div_eq_mul_inv {F : Type u} [OrderedField F]
    (z w : ComplexExt F) : z / w = z * ComplexExt.inv w := rfl

private theorem p09_div_mul_cancel {F : Type u} [OrderedField F]
    (a : ComplexExt F) {b : ComplexExt F} (hb : b ≠ ComplexExt.zero) :
    (a / b) * b = a := by
  calc (a / b) * b
    _ = (a * ComplexExt.inv b) * b := rfl
    _ = a * (ComplexExt.inv b * b) := p09_mul_assoc a (ComplexExt.inv b) b
    _ = a * ComplexExt.one := by rw [p09_inv_mul_cancel hb]
    _ = a := p09_mul_one a

private theorem p09_div_eq_of_eq_mul {F : Type u} [OrderedField F]
    {a b c : ComplexExt F} (hb : b ≠ ComplexExt.zero) (h : a = c * b) :
    a / b = c := by
  calc a / b
    _ = (c * b) * ComplexExt.inv b := by rw [p09_div_eq_mul_inv, h]
    _ = c * (b * ComplexExt.inv b) := p09_mul_assoc c b (ComplexExt.inv b)
    _ = c * ComplexExt.one := by rw [p09_mul_inv_cancel hb]
    _ = c := p09_mul_one c

private theorem p09_eq_of_mul_right_cancel {F : Type u} [OrderedField F]
    {a b k : ComplexExt F} (hk : k ≠ ComplexExt.zero) (h : a * k = b * k) :
    a = b := by
  calc a
    _ = a * ComplexExt.one := (p09_mul_one a).symm
    _ = a * (k * ComplexExt.inv k) := by rw [p09_mul_inv_cancel hk]
    _ = (a * k) * ComplexExt.inv k := (p09_mul_assoc a k (ComplexExt.inv k)).symm
    _ = (b * k) * ComplexExt.inv k := by rw [h]
    _ = b * (k * ComplexExt.inv k) := p09_mul_assoc b k (ComplexExt.inv k)
    _ = b * ComplexExt.one := by rw [p09_mul_inv_cancel hk]
    _ = b := p09_mul_one b

private theorem p09_mul_ne_zero {F : Type u} [OrderedField F]
    {z w : ComplexExt F} (hz : z ≠ ComplexExt.zero) (hw : w ≠ ComplexExt.zero) :
    z * w ≠ ComplexExt.zero := by
  intro hzw
  have hpos : (0 : F) < ComplexExt.normSq (z * w) := by
    rw [p09_normSq_mul]
    exact OrderedField.mul_pos (p09_normSq_pos_of_ne_zero hz) (p09_normSq_pos_of_ne_zero hw)
  rw [hzw, p09_normSq_zero] at hpos
  exact OrderedField.lt_irrefl 0 hpos

private theorem p09_mul_div_assoc_cext {F : Type u} [OrderedField F]
    (a b c : ComplexExt F) : (a * b) / c = a * (b / c) :=
  p09_mul_assoc a b (ComplexExt.inv c)

/-! #### Public Definitions & Zero-Axiom Theorems (`m175_smith_...`) -/

/-- **Complex Cayley / Möbius Scattering Reflection Coefficient (`Γ`)**:
    Maps complex load impedance `Z : ComplexExt F` against real reference impedance `Z0 : F`
    into the Smith-chart scattering plane via `Γ = (Z - Z₀) / (Z + Z₀)`. -/
def m175_smith_gamma {F : Type u} [OrderedField F] (Z : ComplexExt F) (Z0 : F) : ComplexExt F :=
  (Z - ComplexExt.ofReal Z0) / (Z + ComplexExt.ofReal Z0)

/-- **Theorem 9.1 (`m175_smith_denom_pos_and_ne_zero_of_passive`)**:
    For strictly positive reference impedance `0 < Z0` and any passive load `0 ≤ Z.re`,
    the Cayley denominator `Z + Z0` has strictly positive real part, strictly positive
    squared modulus `normSq (Z + Z0) > 0`, and is constructively nonzero (`Z + Z0 ≠ 0`). -/
theorem m175_smith_denom_pos_and_ne_zero_of_passive {F : Type u} [OrderedField F]
    (Z : ComplexExt F) (Z0 : F) (hZ0 : (0 : F) < Z0) (hZ : (0 : F) ≤ Z.re) :
    (0 : F) < (Z + ComplexExt.ofReal Z0).re ∧
    (0 : F) < ComplexExt.normSq (Z + ComplexExt.ofReal Z0) ∧
    Z + ComplexExt.ofReal Z0 ≠ ComplexExt.zero := by
  have hre : (0 : F) < (Z + ComplexExt.ofReal Z0).re :=
    add_pos_of_nonneg_of_pos hZ hZ0
  have hnorm : (0 : F) < ComplexExt.normSq (Z + ComplexExt.ofReal Z0) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hre))
      (sq_nonneg (Z + ComplexExt.ofReal Z0).im)
  have hne : Z + ComplexExt.ofReal Z0 ≠ ComplexExt.zero := by
    intro hzero
    have hre0 : (Z + ComplexExt.ofReal Z0).re = 0 := congrArg ComplexExt.re hzero
    exact ne_of_gt hre hre0
  exact ⟨hre, hnorm, hne⟩

/-- **Theorem 9.2 (`m175_smith_normSq_diff_identity`)**:
    Universal algebraic polarization identity across the Cayley numerator and denominator:
    `|Z + Z₀|² - |Z - Z₀|² = 4 Z₀ Re(Z)` for all `Z : ComplexExt F` and `Z0 : F`. -/
theorem m175_smith_normSq_diff_identity {F : Type u} [OrderedField F]
    (Z : ComplexExt F) (Z0 : F) :
    ComplexExt.normSq (Z + ComplexExt.ofReal Z0) -
      ComplexExt.normSq (Z - ComplexExt.ofReal Z0) =
    4 * Z0 * Z.re := by
  show (sq (Z.re + Z0) + sq (Z.im + 0)) - (sq (Z.re - Z0) + sq (Z.im - 0)) = 4 * Z0 * Z.re
  rw [add_zero Z.im, sub_zero Z.im,
      p09_add_sub_add_right (sq (Z.re + Z0)) (sq (Z.re - Z0)) (sq Z.im)]
  exact p09_sq_add_sub_sq_sub Z.re Z0

/-- **Theorem 9.3 (`m175_smith_normSq_gamma_eq_quotient`)**:
    Multiplicativity of `ComplexExt.normSq` across division yields exact quotient power scaling
    `|Γ|² = |Z - Z₀|² / |Z + Z₀|²` whenever `Z + Z₀ ≠ 0`. -/
theorem m175_smith_normSq_gamma_eq_quotient {F : Type u} [OrderedField F]
    (Z : ComplexExt F) (Z0 : F)
    (h_denom : Z + ComplexExt.ofReal Z0 ≠ ComplexExt.zero) :
    ComplexExt.normSq (m175_smith_gamma Z Z0) =
      ComplexExt.normSq (Z - ComplexExt.ofReal Z0) /
        ComplexExt.normSq (Z + ComplexExt.ofReal Z0) := by
  unfold m175_smith_gamma
  calc ComplexExt.normSq ((Z - ComplexExt.ofReal Z0) * ComplexExt.inv (Z + ComplexExt.ofReal Z0))
    _ = ComplexExt.normSq (Z - ComplexExt.ofReal Z0) *
          ComplexExt.normSq (ComplexExt.inv (Z + ComplexExt.ofReal Z0)) :=
        p09_normSq_mul _ _
    _ = ComplexExt.normSq (Z - ComplexExt.ofReal Z0) *
          inv (ComplexExt.normSq (Z + ComplexExt.ofReal Z0)) := by
        rw [p09_normSq_inv h_denom]
    _ = ComplexExt.normSq (Z - ComplexExt.ofReal Z0) /
          ComplexExt.normSq (Z + ComplexExt.ofReal Z0) :=
        (div_eq_mul_inv _ _).symm

/-- **Theorem 9.4 (`m175_smith_one_sub_normSq_gamma_master_identity`)**:
    **Master Smith-Chart Absorbed Power Identity**:
    `1 - |Γ|² = (4 Z₀ Re(Z)) / |Z + Z₀|²` whenever `Z + Z₀ ≠ 0`. -/
theorem m175_smith_one_sub_normSq_gamma_master_identity {F : Type u} [OrderedField F]
    (Z : ComplexExt F) (Z0 : F)
    (h_denom : Z + ComplexExt.ofReal Z0 ≠ ComplexExt.zero) :
    1 - ComplexExt.normSq (m175_smith_gamma Z Z0) =
      (4 * Z0 * Z.re) / ComplexExt.normSq (Z + ComplexExt.ofReal Z0) := by
  have hD : ComplexExt.normSq (Z + ComplexExt.ofReal Z0) ≠ 0 :=
    p09_normSq_ne_zero h_denom
  calc 1 - ComplexExt.normSq (m175_smith_gamma Z Z0)
    _ = ComplexExt.normSq (Z + ComplexExt.ofReal Z0) /
          ComplexExt.normSq (Z + ComplexExt.ofReal Z0) -
        ComplexExt.normSq (Z - ComplexExt.ofReal Z0) /
          ComplexExt.normSq (Z + ComplexExt.ofReal Z0) := by
        rw [p09_div_self hD, m175_smith_normSq_gamma_eq_quotient Z Z0 h_denom]
    _ = (ComplexExt.normSq (Z + ComplexExt.ofReal Z0) -
          ComplexExt.normSq (Z - ComplexExt.ofReal Z0)) /
          ComplexExt.normSq (Z + ComplexExt.ofReal Z0) :=
        (p09_sub_div _ _ _).symm
    _ = (4 * Z0 * Z.re) / ComplexExt.normSq (Z + ComplexExt.ofReal Z0) := by
        rw [m175_smith_normSq_diff_identity Z Z0]

/-- **Theorem 9.5 (`m175_smith_passivity_unitarity_amplification_trichotomy_iff`)**:
    **Exact 3-Way Bidirectional Smith-Chart Energy Trichotomy** (for `0 < Z0`, `Z + Z₀ ≠ 0`):
    1. **Strict Passivity (Open Unit Disk)**: `|Γ|² < 1 ↔ 0 < Re(Z)`,
    2. **Lossless Unitarity (Unit Circle)**: `|Γ|² = 1 ↔ Re(Z) = 0`,
    3. **Reflection Amplification (Exterior of Unit Disk)**: `1 < |Γ|² ↔ Re(Z) < 0`. -/
theorem m175_smith_passivity_unitarity_amplification_trichotomy_iff
    {F : Type u} [OrderedField F]
    (Z : ComplexExt F) (Z0 : F)
    (hZ0 : (0 : F) < Z0)
    (h_denom : Z + ComplexExt.ofReal Z0 ≠ ComplexExt.zero) :
    (ComplexExt.normSq (m175_smith_gamma Z Z0) < 1 ↔ (0 : F) < Z.re) ∧
    (ComplexExt.normSq (m175_smith_gamma Z Z0) = 1 ↔ Z.re = 0) ∧
    (1 < ComplexExt.normSq (m175_smith_gamma Z Z0) ↔ Z.re < 0) := by
  let D : F := ComplexExt.normSq (Z + ComplexExt.ofReal Z0)
  have hD_pos : (0 : F) < D := p09_normSq_pos_of_ne_zero h_denom
  let k : F := (4 * Z0) * inv D
  have hk_pos : (0 : F) < k :=
    OrderedField.mul_pos (OrderedField.mul_pos four_pos hZ0) (inv_pos hD_pos)
  have h_master : 1 - ComplexExt.normSq (m175_smith_gamma Z Z0) = k * Z.re := by
    calc 1 - ComplexExt.normSq (m175_smith_gamma Z Z0)
      _ = (4 * Z0 * Z.re) / D := m175_smith_one_sub_normSq_gamma_master_identity Z Z0 h_denom
      _ = ((4 * Z0) * Z.re) * inv D := div_eq_mul_inv _ D
      _ = (4 * Z0) * (Z.re * inv D) := mul_assoc (4 * Z0) Z.re (inv D)
      _ = (4 * Z0) * (inv D * Z.re) := by rw [mul_comm Z.re (inv D)]
      _ = ((4 * Z0) * inv D) * Z.re := (mul_assoc (4 * Z0) (inv D) Z.re).symm
  have h_pos_iff : 1 - ComplexExt.normSq (m175_smith_gamma Z Z0) > 0 ↔ (0 : F) < k * Z.re := by
    constructor
    · intro h
      rw [← h_master]
      exact h
    · intro h
      rw [h_master]
      exact h
  have h_zero_iff : 1 - ComplexExt.normSq (m175_smith_gamma Z Z0) = 0 ↔ k * Z.re = 0 := by
    constructor
    · intro h
      rw [← h_master]
      exact h
    · intro h
      rw [h_master]
      exact h
  have h_neg_iff : 1 - ComplexExt.normSq (m175_smith_gamma Z Z0) < 0 ↔ k * Z.re < 0 := by
    constructor
    · intro h
      rw [← h_master]
      exact h
    · intro h
      rw [h_master]
      exact h
  exact ⟨(p09_lt_one_iff_sub_pos _).trans (h_pos_iff.trans (p09_mul_pos_iff_of_pos_left hk_pos)),
         (p09_eq_one_iff_sub_eq_zero _).trans (h_zero_iff.trans (p09_mul_eq_zero_iff_of_pos_left hk_pos)),
         (p09_one_lt_iff_sub_neg _).trans (h_neg_iff.trans (p09_mul_neg_iff_of_pos_left hk_pos))⟩

/-- **Theorem 9.6 (`m175_smith_matched_open_short_reactance_special_cases`)**:
    Exact cardinal landmarks on the Smith chart for `0 < Z0`:
    - Matched load `Z = Z₀` maps to origin `Γ = 0`,
    - Short circuit `Z = 0` maps to `Γ = -1`,
    - Normalized inductive reactance `Z = +j Z₀` maps to `+j` (`ComplexExt.I`),
    - Normalized capacitive reactance `Z = -j Z₀` maps to `-j` (`-ComplexExt.I`). -/
theorem m175_smith_matched_open_short_reactance_special_cases
    {F : Type u} [OrderedField F] (Z0 : F) (hZ0 : (0 : F) < Z0) :
    m175_smith_gamma (ComplexExt.ofReal Z0) Z0 = ComplexExt.zero ∧
    m175_smith_gamma ComplexExt.zero Z0 = -ComplexExt.one ∧
    m175_smith_gamma ⟨0, Z0⟩ Z0 = ComplexExt.I ∧
    m175_smith_gamma ⟨0, -Z0⟩ Z0 = -ComplexExt.I := by
  have h1 : m175_smith_gamma (ComplexExt.ofReal Z0) Z0 = ComplexExt.zero := by
    have hd : ComplexExt.ofReal Z0 + ComplexExt.ofReal Z0 ≠ ComplexExt.zero :=
      (m175_smith_denom_pos_and_ne_zero_of_passive (ComplexExt.ofReal Z0) Z0 hZ0 (le_of_lt hZ0)).2.2
    unfold m175_smith_gamma
    apply p09_div_eq_of_eq_mul hd
    rw [p09_cext_sub_self, p09_zero_mul]
  have h2 : m175_smith_gamma ComplexExt.zero Z0 = -ComplexExt.one := by
    have hd : ComplexExt.zero + ComplexExt.ofReal Z0 ≠ ComplexExt.zero :=
      (m175_smith_denom_pos_and_ne_zero_of_passive ComplexExt.zero Z0 hZ0 (le_refl 0)).2.2
    unfold m175_smith_gamma
    apply p09_div_eq_of_eq_mul hd
    apply ComplexExt.ext
    · show (0 : F) - Z0 = (-1) * (0 + Z0) - (-0) * (0 + 0)
      rw [p09_zero_sub, zero_add, add_zero, neg_zero, mul_zero, sub_zero, neg_mul, one_mul]
    · show (0 : F) - 0 = (-1) * (0 + 0) + (-0) * (0 + Z0)
      rw [sub_self, add_zero, zero_add, neg_zero, mul_zero, zero_mul, add_zero]
  have h3 : m175_smith_gamma ⟨0, Z0⟩ Z0 = ComplexExt.I := by
    have hd : (⟨0, Z0⟩ : ComplexExt F) + ComplexExt.ofReal Z0 ≠ ComplexExt.zero :=
      (m175_smith_denom_pos_and_ne_zero_of_passive ⟨0, Z0⟩ Z0 hZ0 (le_refl 0)).2.2
    unfold m175_smith_gamma
    apply p09_div_eq_of_eq_mul hd
    apply ComplexExt.ext
    · show (0 : F) - Z0 = 0 * (0 + Z0) - 1 * (Z0 + 0)
      rw [zero_mul, add_zero, one_mul]
    · show Z0 - 0 = 0 * (Z0 + 0) + 1 * (0 + Z0)
      rw [sub_zero, zero_mul, zero_add, zero_add, one_mul]
  have h4 : m175_smith_gamma ⟨0, -Z0⟩ Z0 = -ComplexExt.I := by
    have hd : (⟨0, -Z0⟩ : ComplexExt F) + ComplexExt.ofReal Z0 ≠ ComplexExt.zero :=
      (m175_smith_denom_pos_and_ne_zero_of_passive ⟨0, -Z0⟩ Z0 hZ0 (le_refl 0)).2.2
    unfold m175_smith_gamma
    apply p09_div_eq_of_eq_mul hd
    apply ComplexExt.ext
    · show (0 : F) - Z0 = (-0) * (0 + Z0) - (-1) * (-Z0 + 0)
      rw [p09_zero_sub, neg_zero, zero_mul, add_zero, neg_mul_neg, one_mul, p09_zero_sub]
    · show -Z0 - 0 = (-0) * (-Z0 + 0) + (-1) * (0 + Z0)
      rw [sub_zero, neg_zero, zero_mul, zero_add, zero_add, neg_mul, one_mul]
  exact ⟨h1, h2, h3, h4⟩

/-- **Theorem 9.7 (`m175_smith_conjugate_symmetry_and_admittance_negation`)**:
    Hermitian conjugate reflection symmetry `Γ(Z*) = Γ(Z)*` and exact `180°` Smith-chart
    impedance-to-admittance rotation `Γ(Z⁻¹, Z₀⁻¹) = -Γ(Z, Z₀)` (`Γ_Y = -Γ_Z`). -/
theorem m175_smith_conjugate_symmetry_and_admittance_negation
    {F : Type u} [OrderedField F]
    (Z : ComplexExt F) (Z0 : F)
    (h_denom : Z + ComplexExt.ofReal Z0 ≠ ComplexExt.zero) :
    m175_smith_gamma (ComplexExt.conj Z) Z0 = ComplexExt.conj (m175_smith_gamma Z Z0) ∧
    (Z ≠ ComplexExt.zero → Z0 ≠ 0 →
      m175_smith_gamma (ComplexExt.inv Z) (1 / Z0) = -(m175_smith_gamma Z Z0)) := by
  have h_conj : m175_smith_gamma (ComplexExt.conj Z) Z0 =
      ComplexExt.conj (m175_smith_gamma Z Z0) := by
    have h_conj_mul : ∀ u v : ComplexExt F,
        ComplexExt.conj (u * v) = ComplexExt.conj u * ComplexExt.conj v := by
      intro u v
      apply ComplexExt.ext
      · show u.re * v.re - u.im * v.im = u.re * v.re - (-u.im) * (-v.im)
        rw [neg_mul_neg]
      · show -(u.re * v.im + u.im * v.re) = u.re * (-v.im) + (-u.im) * v.re
        rw [neg_add, mul_neg, neg_mul]
    have h_norm_conj : ∀ w : ComplexExt F,
        ComplexExt.normSq (ComplexExt.conj w) = ComplexExt.normSq w := by
      intro w
      show sq w.re + sq (-w.im) = sq w.re + sq w.im
      unfold sq
      rw [neg_mul_neg]
    have h_inv_conj : ∀ w : ComplexExt F,
        ComplexExt.inv (ComplexExt.conj w) = ComplexExt.conj (ComplexExt.inv w) := by
      intro w
      apply ComplexExt.ext
      · show w.re / ComplexExt.normSq (ComplexExt.conj w) = w.re / ComplexExt.normSq w
        rw [h_norm_conj]
      · show (-(-w.im)) / ComplexExt.normSq (ComplexExt.conj w) =
             -((-w.im) / ComplexExt.normSq w)
        rw [h_norm_conj, p09_neg_div]
    have h_num : ComplexExt.conj Z - ComplexExt.ofReal Z0 =
        ComplexExt.conj (Z - ComplexExt.ofReal Z0) := by
      apply ComplexExt.ext
      · rfl
      · show (-Z.im) - 0 = -(Z.im - 0)
        rw [sub_zero, sub_zero]
    have h_den : ComplexExt.conj Z + ComplexExt.ofReal Z0 =
        ComplexExt.conj (Z + ComplexExt.ofReal Z0) := by
      apply ComplexExt.ext
      · rfl
      · show (-Z.im) + 0 = -(Z.im + 0)
        rw [add_zero, add_zero]
    unfold m175_smith_gamma
    show (ComplexExt.conj Z - ComplexExt.ofReal Z0) *
           ComplexExt.inv (ComplexExt.conj Z + ComplexExt.ofReal Z0) =
         ComplexExt.conj ((Z - ComplexExt.ofReal Z0) *
           ComplexExt.inv (Z + ComplexExt.ofReal Z0))
    rw [h_num, h_den, h_inv_conj, h_conj_mul]
  refine ⟨h_conj, ?_⟩
  intro hZ hZ0
  let z0 : ComplexExt F := ComplexExt.ofReal Z0
  let y0 : ComplexExt F := ComplexExt.ofReal (1 / Z0)
  have hz0_ne : z0 ≠ ComplexExt.zero := by
    intro h
    exact hZ0 (congrArg ComplexExt.re h)
  have hy0_mul_z0 : y0 * z0 = ComplexExt.one := by
    apply ComplexExt.ext
    · show (1 / Z0) * Z0 - 0 * 0 = 1
      rw [mul_zero, sub_zero, div_mul_cancel 1 hZ0]
    · show (1 / Z0) * 0 + 0 * Z0 = 0
      rw [mul_zero, zero_mul, add_zero]
  have h_prod_ne : Z * z0 ≠ ComplexExt.zero := p09_mul_ne_zero hZ hz0_ne
  have h_den_scaled : (ComplexExt.inv Z + y0) * (Z * z0) = Z + z0 := by
    calc (ComplexExt.inv Z + y0) * (Z * z0)
      _ = ComplexExt.inv Z * (Z * z0) + y0 * (Z * z0) := p09_right_distrib _ _ _
      _ = (ComplexExt.inv Z * Z) * z0 + (y0 * z0) * Z := by
          rw [← p09_mul_assoc (ComplexExt.inv Z) Z z0, p09_mul_comm Z z0,
              ← p09_mul_assoc y0 z0 Z]
      _ = ComplexExt.one * z0 + ComplexExt.one * Z := by
          rw [p09_inv_mul_cancel hZ, hy0_mul_z0]
      _ = Z + z0 := by rw [p09_one_mul, p09_one_mul, p09_cext_add_comm]
  have h_num_scaled : (ComplexExt.inv Z - y0) * (Z * z0) = -(Z - z0) := by
    calc (ComplexExt.inv Z - y0) * (Z * z0)
      _ = ComplexExt.inv Z * (Z * z0) - y0 * (Z * z0) := p09_sub_mul _ _ _
      _ = (ComplexExt.inv Z * Z) * z0 - (y0 * z0) * Z := by
          rw [← p09_mul_assoc (ComplexExt.inv Z) Z z0, p09_mul_comm Z z0,
              ← p09_mul_assoc y0 z0 Z]
      _ = z0 - Z := by rw [p09_inv_mul_cancel hZ, hy0_mul_z0, p09_one_mul, p09_one_mul]
      _ = -(Z - z0) := (p09_cext_neg_sub Z z0).symm
  have h_yden_ne : ComplexExt.inv Z + y0 ≠ ComplexExt.zero := by
    intro hzero
    apply h_denom
    rw [← h_den_scaled, hzero, p09_zero_mul]
  unfold m175_smith_gamma
  apply p09_div_eq_of_eq_mul h_yden_ne
  apply p09_eq_of_mul_right_cancel h_prod_ne
  calc (ComplexExt.inv Z - y0) * (Z * z0)
    _ = -(Z - z0) := h_num_scaled
    _ = -(((Z - z0) / (Z + z0)) * (Z + z0)) := by rw [p09_div_mul_cancel (Z - z0) h_denom]
    _ = (-((Z - z0) / (Z + z0))) * (Z + z0) := (p09_neg_mul _ _).symm
    _ = (-((Z - z0) / (Z + z0))) * ((ComplexExt.inv Z + y0) * (Z * z0)) := by rw [h_den_scaled]
    _ = ((-((Z - z0) / (Z + z0))) * (ComplexExt.inv Z + y0)) * (Z * z0) :=
        (p09_mul_assoc _ _ _).symm

/-- **Theorem 9.8 (`m175_smith_inverse_cayley_reconstruction`)**:
    **Exact Bijective Inverse Cayley / Möbius Reconstruction**:
    For `Z0 ≠ 0` and `Z + Z₀ ≠ 0`, `Γ = m175_smith_gamma Z Z0` strictly avoids `+1`
    (`1 - Γ ≠ 0`) and reconstructs the exact load impedance via `Z₀ (1 + Γ) / (1 - Γ) = Z`. -/
theorem m175_smith_inverse_cayley_reconstruction {F : Type u} [OrderedField F]
    (Z : ComplexExt F) (Z0 : F)
    (hZ0 : Z0 ≠ 0)
    (h_denom : Z + ComplexExt.ofReal Z0 ≠ ComplexExt.zero) :
    ComplexExt.one - m175_smith_gamma Z Z0 ≠ ComplexExt.zero ∧
    ComplexExt.ofReal Z0 *
      ((ComplexExt.one + m175_smith_gamma Z Z0) /
        (ComplexExt.one - m175_smith_gamma Z Z0)) = Z := by
  let z0 : ComplexExt F := ComplexExt.ofReal Z0
  let Γ : ComplexExt F := m175_smith_gamma Z Z0
  have h_gamma_mul : Γ * (Z + z0) = Z - z0 :=
    p09_div_mul_cancel (Z - z0) h_denom
  have h_one_sub_mul : (ComplexExt.one - Γ) * (Z + z0) = z0 + z0 := by
    calc (ComplexExt.one - Γ) * (Z + z0)
      _ = ComplexExt.one * (Z + z0) - Γ * (Z + z0) := p09_sub_mul _ _ _
      _ = (Z + z0) - (Z - z0) := by rw [p09_one_mul, h_gamma_mul]
      _ = z0 + z0 := p09_cext_add_sub_sub Z z0
  have h_one_add_mul : (ComplexExt.one + Γ) * (Z + z0) = Z + Z := by
    calc (ComplexExt.one + Γ) * (Z + z0)
      _ = ComplexExt.one * (Z + z0) + Γ * (Z + z0) := p09_right_distrib _ _ _
      _ = (Z + z0) + (Z - z0) := by rw [p09_one_mul, h_gamma_mul]
      _ = Z + Z := p09_cext_add_sub_add Z z0
  have h_one_sub_ne : ComplexExt.one - Γ ≠ ComplexExt.zero := by
    intro hzero
    have h2z0 : z0 + z0 = ComplexExt.zero := by
      rw [← h_one_sub_mul, hzero, p09_zero_mul]
    have hre : Z0 + Z0 = 0 := congrArg ComplexExt.re h2z0
    rw [← p09_two_mul Z0] at hre
    exact mul_ne_zero two_ne_zero hZ0 hre
  have h_recon : z0 * ((ComplexExt.one + Γ) / (ComplexExt.one - Γ)) = Z := by
    rw [← p09_mul_div_assoc_cext z0 (ComplexExt.one + Γ) (ComplexExt.one - Γ)]
    apply p09_div_eq_of_eq_mul h_one_sub_ne
    apply p09_eq_of_mul_right_cancel h_denom
    calc (z0 * (ComplexExt.one + Γ)) * (Z + z0)
      _ = z0 * ((ComplexExt.one + Γ) * (Z + z0)) := p09_mul_assoc _ _ _
      _ = z0 * (Z + Z) := by rw [h_one_add_mul]
      _ = z0 * Z + z0 * Z := p09_left_distrib z0 Z Z
      _ = Z * z0 + Z * z0 := by rw [p09_mul_comm z0 Z]
      _ = Z * (z0 + z0) := (p09_left_distrib Z z0 z0).symm
      _ = Z * ((ComplexExt.one - Γ) * (Z + z0)) := by rw [h_one_sub_mul]
      _ = (Z * (ComplexExt.one - Γ)) * (Z + z0) := (p09_mul_assoc _ _ _).symm
  exact ⟨h_one_sub_ne, h_recon⟩

/-- **Theorem 9.9 (`m175_smith_inverse_cayley_roundtrip_and_resistance_reactance`)**:
    **Converse Cayley Bijection & Exact Smith-Chart Resistance/Reactance Circle Coordinates**:
    For any reflection coefficient `Γ : ComplexExt F` with `1 - Γ ≠ 0` and `Z0 ≠ 0`,
    reconstructing `Z = Z₀ (1 + Γ) / (1 - Γ)` yields:
    1. `Z + Z₀ ≠ 0` and exact roundtrip inversion `m175_smith_gamma Z Z0 = Γ`,
    2. Exact Smith-chart resistance coordinate `Z.re = (Z0 * (1 - |Γ|²)) / |1 - Γ|²`,
    3. Exact Smith-chart reactance coordinate `Z.im = (2 * Z0 * Γ.im) / |1 - Γ|²`. -/
theorem m175_smith_inverse_cayley_roundtrip_and_resistance_reactance
    {F : Type u} [OrderedField F]
    (Γ : ComplexExt F) (Z0 : F)
    (hZ0 : Z0 ≠ 0)
    (h_one_sub : ComplexExt.one - Γ ≠ ComplexExt.zero) :
    let Z := ComplexExt.ofReal Z0 * ((ComplexExt.one + Γ) / (ComplexExt.one - Γ))
    Z + ComplexExt.ofReal Z0 ≠ ComplexExt.zero ∧
    m175_smith_gamma Z Z0 = Γ ∧
    Z.re = (Z0 * (1 - ComplexExt.normSq Γ)) / ComplexExt.normSq (ComplexExt.one - Γ) ∧
    Z.im = (2 * Z0 * Γ.im) / ComplexExt.normSq (ComplexExt.one - Γ) := by
  let z0 : ComplexExt F := ComplexExt.ofReal Z0
  let Z : ComplexExt F := z0 * ((ComplexExt.one + Γ) / (ComplexExt.one - Γ))
  have h_Z_mul : Z * (ComplexExt.one - Γ) = z0 * (ComplexExt.one + Γ) := by
    calc (z0 * ((ComplexExt.one + Γ) / (ComplexExt.one - Γ))) * (ComplexExt.one - Γ)
      _ = z0 * (((ComplexExt.one + Γ) / (ComplexExt.one - Γ)) * (ComplexExt.one - Γ)) :=
          p09_mul_assoc _ _ _
      _ = z0 * (ComplexExt.one + Γ) := by rw [p09_div_mul_cancel _ h_one_sub]
  have h_den_mul : (Z + z0) * (ComplexExt.one - Γ) = z0 + z0 := by
    calc (Z + z0) * (ComplexExt.one - Γ)
      _ = Z * (ComplexExt.one - Γ) + z0 * (ComplexExt.one - Γ) := p09_right_distrib _ _ _
      _ = z0 * (ComplexExt.one + Γ) + z0 * (ComplexExt.one - Γ) := by rw [h_Z_mul]
      _ = z0 * ((ComplexExt.one + Γ) + (ComplexExt.one - Γ)) := (p09_left_distrib _ _ _).symm
      _ = z0 * (ComplexExt.one + ComplexExt.one) := by rw [p09_cext_add_sub_add]
      _ = z0 + z0 := by rw [p09_left_distrib, p09_mul_one]
  have h_num_mul : (Z - z0) * (ComplexExt.one - Γ) = Γ * (z0 + z0) := by
    calc (Z - z0) * (ComplexExt.one - Γ)
      _ = Z * (ComplexExt.one - Γ) - z0 * (ComplexExt.one - Γ) := p09_sub_mul _ _ _
      _ = z0 * (ComplexExt.one + Γ) - z0 * (ComplexExt.one - Γ) := by rw [h_Z_mul]
      _ = z0 * ((ComplexExt.one + Γ) - (ComplexExt.one - Γ)) := (p09_mul_sub _ _ _).symm
      _ = z0 * (Γ + Γ) := by rw [p09_cext_add_sub_sub]
      _ = z0 * Γ + z0 * Γ := p09_left_distrib z0 Γ Γ
      _ = Γ * z0 + Γ * z0 := by rw [p09_mul_comm z0 Γ]
      _ = Γ * (z0 + z0) := (p09_left_distrib Γ z0 z0).symm
  have h_denom : Z + z0 ≠ ComplexExt.zero := by
    intro hzero
    have h2z0 : z0 + z0 = ComplexExt.zero := by
      rw [← h_den_mul, hzero, p09_zero_mul]
    have hre : Z0 + Z0 = 0 := congrArg ComplexExt.re h2z0
    rw [← p09_two_mul Z0] at hre
    exact mul_ne_zero two_ne_zero hZ0 hre
  have h_roundtrip : m175_smith_gamma Z Z0 = Γ := by
    unfold m175_smith_gamma
    apply p09_div_eq_of_eq_mul h_denom
    apply p09_eq_of_mul_right_cancel h_one_sub
    calc (Z - z0) * (ComplexExt.one - Γ)
      _ = Γ * (z0 + z0) := h_num_mul
      _ = Γ * ((Z + z0) * (ComplexExt.one - Γ)) := by rw [h_den_mul]
      _ = (Γ * (Z + z0)) * (ComplexExt.one - Γ) := (p09_mul_assoc _ _ _).symm
  let D : F := ComplexExt.normSq (ComplexExt.one - Γ)
  have h_re : Z.re = (Z0 * (1 - ComplexExt.normSq Γ)) / D := by
    have h_quot_re : ((ComplexExt.one + Γ) / (ComplexExt.one - Γ)).re =
        (1 - ComplexExt.normSq Γ) / D := by
      show (1 + Γ.re) * ((1 - Γ.re) / D) - (0 + Γ.im) * ((-(0 - Γ.im)) / D) =
           (1 - (sq Γ.re + sq Γ.im)) / D
      rw [zero_add Γ.im, p09_zero_sub Γ.im, neg_neg Γ.im,
          ← p09_mul_div_assoc, ← p09_mul_div_assoc, ← p09_sub_div]
      have h_top : (1 + Γ.re) * (1 - Γ.re) - Γ.im * Γ.im = 1 - (sq Γ.re + sq Γ.im) := by
        calc (1 + Γ.re) * (1 - Γ.re) - Γ.im * Γ.im
          _ = (1 - Γ.re) * (1 + Γ.re) - sq Γ.im := by
              rw [mul_comm (1 + Γ.re) (1 - Γ.re)]
              rfl
          _ = (sq 1 - sq Γ.re) - sq Γ.im := by rw [← p09_diff_of_sq 1 Γ.re]
          _ = (1 - sq Γ.re) - sq Γ.im := by unfold sq; rw [mul_one]
          _ = 1 - (sq Γ.re + sq Γ.im) := by
              rw [sub_eq_add_neg (1 - sq Γ.re), sub_eq_add_neg 1 (sq Γ.re),
                  add_assoc, ← neg_add, ← sub_eq_add_neg]
      rw [h_top]
    show Z0 * ((ComplexExt.one + Γ) / (ComplexExt.one - Γ)).re -
           0 * ((ComplexExt.one + Γ) / (ComplexExt.one - Γ)).im =
         (Z0 * (1 - ComplexExt.normSq Γ)) / D
    rw [zero_mul, sub_zero, h_quot_re, ← p09_mul_div_assoc]
  have h_im : Z.im = (2 * Z0 * Γ.im) / D := by
    have h_quot_im : ((ComplexExt.one + Γ) / (ComplexExt.one - Γ)).im =
        (2 * Γ.im) / D := by
      show (1 + Γ.re) * ((-(0 - Γ.im)) / D) + (0 + Γ.im) * ((1 - Γ.re) / D) =
           (2 * Γ.im) / D
      rw [zero_add Γ.im, p09_zero_sub Γ.im, neg_neg Γ.im,
          ← p09_mul_div_assoc, ← p09_mul_div_assoc, ← p09_add_div]
      have h_top : (1 + Γ.re) * Γ.im + Γ.im * (1 - Γ.re) = 2 * Γ.im := by
        calc (1 + Γ.re) * Γ.im + Γ.im * (1 - Γ.re)
          _ = Γ.im * (1 + Γ.re) + Γ.im * (1 - Γ.re) := by rw [mul_comm (1 + Γ.re) Γ.im]
          _ = Γ.im * ((1 + Γ.re) + (1 - Γ.re)) := (mul_add _ _ _).symm
          _ = Γ.im * 2 := by
              rw [sub_eq_add_neg 1 Γ.re, add_add_add_comm 1 Γ.re 1 (-Γ.re),
                  add_neg_cancel, add_zero]
              rfl
          _ = 2 * Γ.im := mul_comm Γ.im 2
      rw [h_top]
    show Z0 * ((ComplexExt.one + Γ) / (ComplexExt.one - Γ)).im +
           0 * ((ComplexExt.one + Γ) / (ComplexExt.one - Γ)).re =
         (2 * Z0 * Γ.im) / D
    rw [zero_mul, add_zero, h_quot_im, ← p09_mul_div_assoc,
        ← mul_assoc Z0 2 Γ.im, mul_comm Z0 2]
  exact ⟨h_denom, h_roundtrip, h_re, h_im⟩

/-- **Theorem 9.10 (`m175_smith_travelling_wave_scattering_and_power_balance`)**:
    **1-Port Travelling-Wave Scattering & Kurokawa–Poynting Power Balance**:
    For terminal phasors `(V, I_cur)` and real reference impedance `Z0`:
    1. Universal wave-power polarization:
       `|V + Z₀ I|² - |V - Z₀ I|² = 4 Z₀ Re(V I*)`,
    2. Under terminal Ohm's law `V = Z * I_cur` and `Z + Z₀ ≠ 0`, reflected wave equals
       `Γ` times incident wave: `V - Z₀ I = Γ (V + Z₀ I)`,
    3. Under `V = Z * I_cur`, net absorbed wave power equals `4 Z₀ Re(Z) |I|²`. -/
theorem m175_smith_travelling_wave_scattering_and_power_balance
    {F : Type u} [OrderedField F]
    (V I_cur Z : ComplexExt F) (Z0 : F) :
    (ComplexExt.normSq (V + ComplexExt.ofReal Z0 * I_cur) -
       ComplexExt.normSq (V - ComplexExt.ofReal Z0 * I_cur) =
     4 * Z0 * (V * ComplexExt.conj I_cur).re) ∧
    (V = Z * I_cur → Z + ComplexExt.ofReal Z0 ≠ ComplexExt.zero →
       V - ComplexExt.ofReal Z0 * I_cur =
         m175_smith_gamma Z Z0 * (V + ComplexExt.ofReal Z0 * I_cur)) ∧
    (V = Z * I_cur →
       ComplexExt.normSq (V + ComplexExt.ofReal Z0 * I_cur) -
         ComplexExt.normSq (V - ComplexExt.ofReal Z0 * I_cur) =
       4 * Z0 * Z.re * ComplexExt.normSq I_cur) := by
  let z0 : ComplexExt F := ComplexExt.ofReal Z0
  have h_wave_pow :
      ComplexExt.normSq (V + z0 * I_cur) - ComplexExt.normSq (V - z0 * I_cur) =
      4 * Z0 * (V * ComplexExt.conj I_cur).re := by
    have hz0I_re : (z0 * I_cur).re = Z0 * I_cur.re := by
      show Z0 * I_cur.re - 0 * I_cur.im = Z0 * I_cur.re
      rw [zero_mul, sub_zero]
    have hz0I_im : (z0 * I_cur).im = Z0 * I_cur.im := by
      show Z0 * I_cur.im + 0 * I_cur.re = Z0 * I_cur.im
      rw [zero_mul, add_zero]
    have h_conj_re : (V * ComplexExt.conj I_cur).re = V.re * I_cur.re + V.im * I_cur.im := by
      show V.re * I_cur.re - V.im * (-I_cur.im) = V.re * I_cur.re + V.im * I_cur.im
      rw [mul_neg, p09_sub_neg]
    show (sq (V.re + (z0 * I_cur).re) + sq (V.im + (z0 * I_cur).im)) -
         (sq (V.re - (z0 * I_cur).re) + sq (V.im - (z0 * I_cur).im)) =
         4 * Z0 * (V * ComplexExt.conj I_cur).re
    rw [hz0I_re, hz0I_im, h_conj_re,
        ← sub_add_sub_comm (sq (V.re + Z0 * I_cur.re)) (sq (V.re - Z0 * I_cur.re))
          (sq (V.im + Z0 * I_cur.im)) (sq (V.im - Z0 * I_cur.im)),
        p09_sq_add_sub_sq_sub V.re (Z0 * I_cur.re),
        p09_sq_add_sub_sq_sub V.im (Z0 * I_cur.im)]
    calc 4 * (Z0 * I_cur.re) * V.re + 4 * (Z0 * I_cur.im) * V.im
      _ = (4 * Z0) * (I_cur.re * V.re) + (4 * Z0) * (I_cur.im * V.im) := by
          rw [← mul_assoc 4 Z0 I_cur.re, mul_assoc (4 * Z0) I_cur.re V.re,
              ← mul_assoc 4 Z0 I_cur.im, mul_assoc (4 * Z0) I_cur.im V.im]
      _ = 4 * Z0 * (V.re * I_cur.re + V.im * I_cur.im) := by
          rw [mul_comm I_cur.re V.re, mul_comm I_cur.im V.im, ← mul_add]
  have h_scatter : V = Z * I_cur → Z + z0 ≠ ComplexExt.zero →
      V - z0 * I_cur = m175_smith_gamma Z Z0 * (V + z0 * I_cur) := by
    intro h_ohm h_denom
    unfold m175_smith_gamma
    rw [h_ohm, ← p09_sub_mul Z z0 I_cur, ← p09_right_distrib Z z0 I_cur,
        ← p09_mul_assoc ((Z - z0) / (Z + z0)) (Z + z0) I_cur,
        p09_div_mul_cancel (Z - z0) h_denom]
  have h_diss : V = Z * I_cur →
      ComplexExt.normSq (V + z0 * I_cur) - ComplexExt.normSq (V - z0 * I_cur) =
      4 * Z0 * Z.re * ComplexExt.normSq I_cur := by
    intro h_ohm
    have h_ic : I_cur * ComplexExt.conj I_cur = ComplexExt.ofReal (ComplexExt.normSq I_cur) := by
      apply ComplexExt.ext
      · show I_cur.re * I_cur.re - I_cur.im * (-I_cur.im) = sq I_cur.re + sq I_cur.im
        rw [mul_neg, p09_sub_neg]
        rfl
      · show I_cur.re * (-I_cur.im) + I_cur.im * I_cur.re = 0
        rw [mul_neg, mul_comm I_cur.im I_cur.re, neg_add_cancel]
    have h_vic_re : ((Z * I_cur) * ComplexExt.conj I_cur).re =
        Z.re * ComplexExt.normSq I_cur := by
      rw [p09_mul_assoc Z I_cur (ComplexExt.conj I_cur), h_ic]
      show Z.re * ComplexExt.normSq I_cur - Z.im * 0 = Z.re * ComplexExt.normSq I_cur
      rw [mul_zero, sub_zero]
    rw [h_wave_pow, h_ohm, h_vic_re, ← mul_assoc (4 * Z0) Z.re (ComplexExt.normSq I_cur)]
  exact ⟨h_wave_pow, h_scatter, h_diss⟩

end M175ComplexCayleyScatteringSmithChart


/-! ### Source Segment: `part10_concrete_bench_witness.lean` -/

/-! ### Part 10: Concrete Gaussian-Rational Field `ℚ(i)` Multiplicative Inverse, 50-Ohm RF Smith-Chart 5-Regime & 3-Node AC Phasor Hardware Bench Witnesses -/

section M175GaussianRationalBenchWitness

variable {F : Type u} [OrderedField F]

/-- Canonical constructive natural-number embedding `ℕ → F` into any `[OrderedField F]`,
    enabling closed-form Gaussian-rational `ℚ(i)` hardware witnesses with zero `OfNat` gaps
    and zero axioms. -/
def m175_bench_natF : Nat → F
  | 0 => 0
  | n + 1 => m175_bench_natF n + 1

private theorem p10_natF_zero : (m175_bench_natF 0 : F) = 0 := rfl

private theorem p10_natF_one : (m175_bench_natF 1 : F) = 1 := by
  show (0 : F) + 1 = 1
  exact zero_add 1

private theorem p10_natF_two : (m175_bench_natF 2 : F) = 2 := by
  show ((0 : F) + 1) + 1 = 2
  rw [zero_add]
  rfl

private theorem p10_natF_three : (m175_bench_natF 3 : F) = 3 := by
  show (((0 : F) + 1) + 1) + 1 = 3
  rw [zero_add]
  rfl

private theorem p10_natF_four : (m175_bench_natF 4 : F) = 4 := by
  show ((((0 : F) + 1) + 1) + 1) + 1 = 4
  rw [zero_add]
  show ((1 : F) + 1 + 1) + 1 = (1 + 1) + (1 + 1)
  exact add_assoc (1 + 1) 1 1

private theorem p10_natF_add : ∀ (m n : Nat),
    (m175_bench_natF (m + n) : F) = m175_bench_natF m + m175_bench_natF n
  | m, 0 => (add_zero (m175_bench_natF m)).symm
  | m, n + 1 => by
    show m175_bench_natF (m + n) + 1 = m175_bench_natF m + (m175_bench_natF n + 1)
    rw [p10_natF_add m n, add_assoc]

private theorem p10_natF_mul : ∀ (m n : Nat),
    (m175_bench_natF (m * n) : F) = m175_bench_natF m * m175_bench_natF n
  | m, 0 => (mul_zero (m175_bench_natF m)).symm
  | m, n + 1 => by
    show (m175_bench_natF (m * n + m) : F) = m175_bench_natF m * (m175_bench_natF n + 1)
    rw [p10_natF_add (m * n) m, p10_natF_mul m n, mul_add, mul_one]

private theorem p10_natF_sq (n : Nat) :
    sq (m175_bench_natF n : F) = m175_bench_natF (n * n) := by
  unfold sq
  exact (p10_natF_mul n n).symm

private theorem p10_natF_sub_ge (m n : Nat) :
    (m175_bench_natF (m + n) : F) - m175_bench_natF n = m175_bench_natF m := by
  rw [p10_natF_add m n, add_sub_cancel]

private theorem p10_natF_sub_le (m n : Nat) :
    (m175_bench_natF n : F) - m175_bench_natF (m + n) = -(m175_bench_natF m) := by
  rw [← neg_sub (m175_bench_natF (m + n)) (m175_bench_natF n), p10_natF_sub_ge m n]

private theorem p10_natF_neg_add_ge (m n : Nat) :
    -(m175_bench_natF n : F) + m175_bench_natF (m + n) = m175_bench_natF m := by
  rw [add_comm, ← sub_eq_add_neg, p10_natF_sub_ge m n]

private theorem p10_natF_neg_add_le (m n : Nat) :
    -(m175_bench_natF (m + n) : F) + m175_bench_natF n = -(m175_bench_natF m) := by
  rw [add_comm, ← sub_eq_add_neg, p10_natF_sub_le m n]

private theorem p10_natF_pos : ∀ (n : Nat), (0 : F) < m175_bench_natF (n + 1)
  | 0 => by
    rw [p10_natF_one]
    exact OrderedField.zero_lt_one
  | n + 1 => by
    show (0 : F) < m175_bench_natF (n + 1) + 1
    exact add_pos (p10_natF_pos n) OrderedField.zero_lt_one

private theorem p10_natF_ne_zero (n : Nat) : (m175_bench_natF (n + 1) : F) ≠ 0 :=
  ne_of_gt (p10_natF_pos (F := F) n)

private theorem p10_natF_lt (m k : Nat) :
    (m175_bench_natF m : F) < m175_bench_natF (m + (k + 1)) := by
  have h := OrderedField.add_lt_add_left (p10_natF_pos (F := F) k) (m175_bench_natF m : F)
  rw [add_zero, ← p10_natF_add m (k + 1)] at h
  exact h

private theorem p10_zero_sub (a : F) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem p10_sub_neg (a b : F) : a - (-b) = a + b := by
  rw [sub_eq_add_neg, neg_neg]

private theorem p10_neg_sub_pos (a b : F) : (-a) - b = -(a + b) := by
  rw [sub_eq_add_neg, ← neg_add]

private theorem p10_neg_add_neg (a b : F) : (-a) + (-b) = -(a + b) :=
  (neg_add a b).symm

private theorem p10_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem p10_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem p10_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem p10_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private theorem p10_div_add_div_same (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem p10_div_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]

private theorem p10_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem p10_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem p10_div_mul_cancel_right (a b k : F) (hb : b ≠ 0) (hk : k ≠ 0) :
    (a * k) / (b * k) = a / b := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hk)).mpr
  calc (b * k) * (a / b)
    _ = (k * b) * (a / b) := by rw [mul_comm b k]
    _ = k * (b * (a / b)) := mul_assoc k b (a / b)
    _ = k * a := by rw [mul_div_cancel_left a hb]
    _ = a * k := mul_comm k a

private theorem p10_natF_div_cancel (a b k : Nat)
    (hb : (m175_bench_natF b : F) ≠ 0) (hk : (m175_bench_natF k : F) ≠ 0) :
    (m175_bench_natF (a * k) : F) / m175_bench_natF (b * k) =
      m175_bench_natF a / m175_bench_natF b := by
  rw [p10_natF_mul a k, p10_natF_mul b k, p10_div_mul_cancel_right _ _ _ hb hk]

private theorem p10_div_lt_one {a b : F} (hb : (0 : F) < b) (hab : a < b) : a / b < 1 := by
  have hdiff : (0 : F) < b - a := by
    have h1 := OrderedField.add_lt_add_left hab (-a)
    rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
    exact h1
  have hprod : (0 : F) < (b - a) * inv b := OrderedField.mul_pos hdiff (inv_pos hb)
  rw [sub_mul, mul_inv_cancel (ne_of_gt hb), ← div_eq_mul_inv] at hprod
  have hlt := OrderedField.add_lt_add_left hprod (a / b)
  rw [add_zero, add_comm (a / b) (1 - a / b), sub_add_cancel] at hlt
  exact hlt

private theorem p10_half_add_half : (1 : F) / 2 + 1 / 2 = 1 := by
  rw [p10_div_add_div_same]
  exact p10_div_self two_ne_zero

private theorem p10_one_sub_half : (1 : F) - 1 / 2 = 1 / 2 := by
  apply add_right_cancel (c := (1 : F) / 2)
  rw [sub_add_cancel, p10_half_add_half]

private theorem p10_one_add_half : (1 : F) + 1 / 2 = 3 / 2 := by
  calc (1 : F) + 1 / 2
    _ = 2 / 2 + 1 / 2 := by rw [p10_div_self two_ne_zero]
    _ = (2 + 1) / 2 := p10_div_add_div_same 2 1 2
    _ = 3 / 2 := rfl

private theorem p10_sq_half : sq ((1 : F) / 2) = 1 / 4 := by
  unfold sq
  rw [p10_div_mul_div 1 2 1 2 two_ne_zero two_ne_zero, mul_one]
  have h22 : (2 : F) * 2 = 4 := by
    rw [← p10_natF_two, ← p10_natF_mul 2 2, p10_natF_four]
  rw [h22]

private theorem p10_quarter_add_quarter : (1 : F) / 4 + 1 / 4 = 1 / 2 := by
  rw [p10_div_add_div_same]
  show (2 : F) / 4 = 1 / 2
  rw [← p10_natF_two, ← p10_natF_four]
  have h := p10_natF_div_cancel (F := F) 1 2 2 (p10_natF_ne_zero 1) (p10_natF_ne_zero 1)
  rw [p10_natF_one] at h
  exact h

private theorem p10_complex_mul_comm (z w : ComplexExt F) : z * w = w * z := by
  apply ComplexExt.ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [mul_comm z.re w.re, mul_comm z.im w.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [mul_comm z.re w.im, mul_comm z.im w.re, add_comm]

private theorem p10_complex_mul_assoc (u v w : ComplexExt F) : (u * v) * w = u * (v * w) := by
  apply ComplexExt.ext
  · show (u.re * v.re - u.im * v.im) * w.re - (u.re * v.im + u.im * v.re) * w.im =
      u.re * (v.re * w.re - v.im * w.im) - u.im * (v.re * w.im + v.im * w.re)
    calc (u.re * v.re - u.im * v.im) * w.re - (u.re * v.im + u.im * v.re) * w.im
      _ = ((u.re * v.re) * w.re + (-((u.im * v.im) * w.re))) +
          ((-((u.re * v.im) * w.im)) + (-((u.im * v.re) * w.im))) := by
          rw [sub_mul, add_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      _ = ((u.re * v.re) * w.re + (-((u.re * v.im) * w.im))) +
          ((-((u.im * v.im) * w.re)) + (-((u.im * v.re) * w.im))) :=
          add_add_add_comm _ _ _ _
      _ = (u.re * (v.re * w.re) - u.re * (v.im * w.im)) -
          (u.im * (v.im * w.re) + u.im * (v.re * w.im)) := by
          rw [mul_assoc u.re v.re w.re, mul_assoc u.re v.im w.im,
              mul_assoc u.im v.im w.re, mul_assoc u.im v.re w.im,
              ← sub_eq_add_neg, ← neg_add, ← sub_eq_add_neg]
      _ = u.re * (v.re * w.re - v.im * w.im) - u.im * (v.re * w.im + v.im * w.re) := by
          rw [← mul_sub, ← mul_add, add_comm (v.im * w.re) (v.re * w.im)]
  · show (u.re * v.re - u.im * v.im) * w.im + (u.re * v.im + u.im * v.re) * w.re =
      u.re * (v.re * w.im + v.im * w.re) + u.im * (v.re * w.re - v.im * w.im)
    calc (u.re * v.re - u.im * v.im) * w.im + (u.re * v.im + u.im * v.re) * w.re
      _ = ((u.re * v.re) * w.im + (-((u.im * v.im) * w.im))) +
          ((u.re * v.im) * w.re + (u.im * v.re) * w.re) := by
          rw [sub_mul, add_mul, sub_eq_add_neg]
      _ = ((u.re * v.re) * w.im + (u.re * v.im) * w.re) +
          ((-((u.im * v.im) * w.im)) + (u.im * v.re) * w.re) :=
          add_add_add_comm _ _ _ _
      _ = (u.re * (v.re * w.im) + u.re * (v.im * w.re)) +
          (u.im * (v.re * w.re) - u.im * (v.im * w.im)) := by
          rw [mul_assoc u.re v.re w.im, mul_assoc u.re v.im w.re,
              mul_assoc u.im v.im w.im, mul_assoc u.im v.re w.re,
              add_comm (-(u.im * (v.im * w.im))) (u.im * (v.re * w.re)),
              ← sub_eq_add_neg]
      _ = u.re * (v.re * w.im + v.im * w.re) + u.im * (v.re * w.re - v.im * w.im) := by
          rw [← mul_add, ← mul_sub]

private theorem p10_complex_mul_one (z : ComplexExt F) : z * ComplexExt.one = z := by
  apply ComplexExt.ext
  · show z.re * 1 - z.im * 0 = z.re
    rw [mul_one, mul_zero, sub_zero]
  · show z.re * 0 + z.im * 1 = z.im
    rw [mul_zero, mul_one, zero_add]

private theorem p10_complex_mul_inv (z : ComplexExt F) (h : ComplexExt.normSq z ≠ 0) :
    z * ComplexExt.inv z = ComplexExt.one := by
  apply ComplexExt.ext
  · show z.re * (z.re / ComplexExt.normSq z) - z.im * ((-z.im) / ComplexExt.normSq z) = 1
    rw [← p10_mul_div_assoc, ← p10_mul_div_assoc, p10_div_sub_div_same,
        mul_neg, p10_sub_neg]
    show ComplexExt.normSq z / ComplexExt.normSq z = 1
    exact p10_div_self h
  · show z.re * ((-z.im) / ComplexExt.normSq z) + z.im * (z.re / ComplexExt.normSq z) = 0
    rw [← p10_mul_div_assoc, ← p10_mul_div_assoc, p10_div_add_div_same,
        mul_neg, mul_comm z.im z.re, neg_add_cancel, p10_zero_div]

private theorem p10_complex_inv_mul (z : ComplexExt F) (h : ComplexExt.normSq z ≠ 0) :
    ComplexExt.inv z * z = ComplexExt.one := by
  rw [p10_complex_mul_comm, p10_complex_mul_inv z h]

private theorem p10_complex_normSq_inv (z : ComplexExt F) (h : ComplexExt.normSq z ≠ 0) :
    ComplexExt.normSq (ComplexExt.inv z) = 1 / ComplexExt.normSq z := by
  unfold ComplexExt.normSq ComplexExt.inv sq
  dsimp
  rw [p10_div_mul_div _ _ _ _ h h, p10_div_mul_div _ _ _ _ h h,
      neg_mul_neg, p10_div_add_div_same]
  change ComplexExt.normSq z / (ComplexExt.normSq z * ComplexExt.normSq z) =
    1 / ComplexExt.normSq z
  calc ComplexExt.normSq z / (ComplexExt.normSq z * ComplexExt.normSq z)
    _ = (1 * ComplexExt.normSq z) / (ComplexExt.normSq z * ComplexExt.normSq z) := by
        rw [one_mul]
    _ = 1 / ComplexExt.normSq z := p10_div_mul_cancel_right 1 (ComplexExt.normSq z) _ h h

private theorem p10_complex_div_eq_of_mul_eq (num den q : ComplexExt F)
    (hden : ComplexExt.normSq den ≠ 0) (hmul : q * den = num) :
    num / den = q :=
  calc num / den
    _ = num * ComplexExt.inv den := rfl
    _ = (q * den) * ComplexExt.inv den := by rw [← hmul]
    _ = q * (den * ComplexExt.inv den) := p10_complex_mul_assoc q den (ComplexExt.inv den)
    _ = q * ComplexExt.one := by rw [p10_complex_mul_inv den hden]
    _ = q := p10_complex_mul_one q

private theorem p10_normSq_ne_zero_of_re_ne_zero {z : ComplexExt F} (h : z.re ≠ 0) :
    ComplexExt.normSq z ≠ 0 :=
  ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg z.im))

/-- **Theorem 10.1 (`m175_bench_gaussian_pythagorean_inverses`)**:
    Closed-form Gaussian-rational `ℚ(i)` multiplicative inverses, two-sided unit cancellations,
    and inverse norm-squared identities valid in EVERY `[OrderedField F]` for:
    - Pythagorean `(3, 4, 5)` witness `z34 = 3 + 4i` (`|z34|² = 25`, `z34⁻¹ = 3/25 - (4/25)i`)
    - Half-quadrant unit-step witness `z11 = 1 + i` (`|z11|² = 2`, `z11⁻¹ = 1/2 - (1/2)i`)
    - Pythagorean `(5, 12, 13)` witness `z5_12 = 5 + 12i` (`|z5_12|² = 169`, `z5_12⁻¹ = 5/169 - (12/169)i`). -/
theorem m175_bench_gaussian_pythagorean_inverses :
    let z34 : ComplexExt F := ⟨3, 4⟩
    let z11 : ComplexExt F := ⟨1, 1⟩
    let z5_12 : ComplexExt F := ⟨m175_bench_natF 5, m175_bench_natF 12⟩
    ComplexExt.normSq z34 = m175_bench_natF 25 ∧
    ComplexExt.inv z34 = ⟨3 / m175_bench_natF 25, -(4 / m175_bench_natF 25)⟩ ∧
    z34 * ComplexExt.inv z34 = ComplexExt.one ∧
    ComplexExt.inv z34 * z34 = ComplexExt.one ∧
    ComplexExt.normSq (ComplexExt.inv z34) = 1 / m175_bench_natF 25 ∧
    ComplexExt.normSq z11 = 2 ∧
    ComplexExt.inv z11 = ⟨1 / 2, -(1 / 2)⟩ ∧
    z11 * ComplexExt.inv z11 = ComplexExt.one ∧
    ComplexExt.inv z11 * z11 = ComplexExt.one ∧
    ComplexExt.normSq (ComplexExt.inv z11) = 1 / 2 ∧
    ComplexExt.normSq z5_12 = m175_bench_natF 169 ∧
    ComplexExt.inv z5_12 =
      ⟨m175_bench_natF 5 / m175_bench_natF 169, -(m175_bench_natF 12 / m175_bench_natF 169)⟩ ∧
    z5_12 * ComplexExt.inv z5_12 = ComplexExt.one ∧
    ComplexExt.inv z5_12 * z5_12 = ComplexExt.one ∧
    ComplexExt.normSq (ComplexExt.inv z5_12) = 1 / m175_bench_natF 169 := by
  intro z34 z11 z5_12
  have hn34 : ComplexExt.normSq z34 = m175_bench_natF 25 := by
    show sq (3 : F) + sq (4 : F) = m175_bench_natF 25
    rw [← p10_natF_three, ← p10_natF_four, p10_natF_sq 3, p10_natF_sq 4, ← p10_natF_add 9 16]
  have h25_ne : (m175_bench_natF 25 : F) ≠ 0 := p10_natF_ne_zero 24
  have hn34_ne : ComplexExt.normSq z34 ≠ 0 := by
    rw [hn34]
    exact h25_ne
  have hinv34 : ComplexExt.inv z34 = ⟨3 / m175_bench_natF 25, -(4 / m175_bench_natF 25)⟩ := by
    apply ComplexExt.ext
    · show (3 : F) / ComplexExt.normSq z34 = 3 / m175_bench_natF 25
      rw [hn34]
    · show (-(4 : F)) / ComplexExt.normSq z34 = -(4 / m175_bench_natF 25)
      rw [hn34, p10_neg_div]
  have hn11 : ComplexExt.normSq z11 = 2 := by
    show sq (1 : F) + sq (1 : F) = 2
    unfold sq
    rw [mul_one]
    rfl
  have hn11_ne : ComplexExt.normSq z11 ≠ 0 := by
    rw [hn11]
    exact two_ne_zero
  have hinv11 : ComplexExt.inv z11 = ⟨1 / 2, -(1 / 2)⟩ := by
    apply ComplexExt.ext
    · show (1 : F) / ComplexExt.normSq z11 = 1 / 2
      rw [hn11]
    · show (-(1 : F)) / ComplexExt.normSq z11 = -(1 / 2)
      rw [hn11, p10_neg_div]
  have hn5_12 : ComplexExt.normSq z5_12 = m175_bench_natF 169 := by
    show sq (m175_bench_natF 5 : F) + sq (m175_bench_natF 12 : F) = m175_bench_natF 169
    rw [p10_natF_sq 5, p10_natF_sq 12, ← p10_natF_add 25 144]
  have h169_ne : (m175_bench_natF 169 : F) ≠ 0 := p10_natF_ne_zero 168
  have hn5_12_ne : ComplexExt.normSq z5_12 ≠ 0 := by
    rw [hn5_12]
    exact h169_ne
  have hinv5_12 : ComplexExt.inv z5_12 =
      ⟨m175_bench_natF 5 / m175_bench_natF 169, -(m175_bench_natF 12 / m175_bench_natF 169)⟩ := by
    apply ComplexExt.ext
    · show m175_bench_natF 5 / ComplexExt.normSq z5_12 = m175_bench_natF 5 / m175_bench_natF 169
      rw [hn5_12]
    · show (-m175_bench_natF 12) / ComplexExt.normSq z5_12 =
        -(m175_bench_natF 12 / m175_bench_natF 169)
      rw [hn5_12, p10_neg_div]
  refine ⟨hn34, hinv34, p10_complex_mul_inv z34 hn34_ne, p10_complex_inv_mul z34 hn34_ne, ?_,
    hn11, hinv11, p10_complex_mul_inv z11 hn11_ne, p10_complex_inv_mul z11 hn11_ne, ?_,
    hn5_12, hinv5_12, p10_complex_mul_inv z5_12 hn5_12_ne, p10_complex_inv_mul z5_12 hn5_12_ne, ?_⟩
  · rw [p10_complex_normSq_inv z34 hn34_ne, hn34]
  · rw [p10_complex_normSq_inv z11 hn11_ne, hn11]
  · rw [p10_complex_normSq_inv z5_12 hn5_12_ne, hn5_12]

/-- **Theorem 10.2 (`m175_bench_50ohm_rf_smith_chart_five_regimes`)**:
    50-Ohm RF Smith-chart scattering witness across all 5 passive/lossless/active regimes in
    EVERY `[OrderedField F]` (`Z0 = 50 Ω`, `Γ(Z) = (Z - Z0) / (Z + Z0)`):
    1. Matched (`Z = 50 Ω`): `Γ = 0`, `|Γ|² = 0 < 1`
    2. Lossless Inductive (`Z = j 50 Ω`): `Γ = i = ⟨0, 1⟩`, `|Γ|² = 1`
    3. Lossy Resistive (`Z = 150 Ω`, `3:1` VSWR): `Γ = 1/2`, `|Γ|² = 1/4 < 1`
    4. Reactive Mismatch (`Z = 50 + j 100 Ω`): `Γ = 1/2 + (1/2)i`, `|Γ|² = 1/2 < 1` (`3 dB` return loss),
       with exact inverse Cayley recovery `Z0 * ((1 + Γ) / (1 - Γ)) = 50 + j 100 Ω`
    5. Active Linvill NIC (`Z = -25 Ω`): `Γ = -3`, `|Γ|² = 9 > 1` (`9×` reflected power gain). -/
theorem m175_bench_50ohm_rf_smith_chart_five_regimes :
    let Z0 : F := m175_bench_natF 50
    let Z_match : ComplexExt F := ⟨m175_bench_natF 50, 0⟩
    let G_match : ComplexExt F :=
      (Z_match - ComplexExt.ofReal Z0) / (Z_match + ComplexExt.ofReal Z0)
    let Z_ind : ComplexExt F := ⟨0, m175_bench_natF 50⟩
    let G_ind : ComplexExt F :=
      (Z_ind - ComplexExt.ofReal Z0) / (Z_ind + ComplexExt.ofReal Z0)
    let Z_res : ComplexExt F := ⟨m175_bench_natF 150, 0⟩
    let G_res : ComplexExt F :=
      (Z_res - ComplexExt.ofReal Z0) / (Z_res + ComplexExt.ofReal Z0)
    let Z_react : ComplexExt F := ⟨m175_bench_natF 50, m175_bench_natF 100⟩
    let G_react : ComplexExt F :=
      (Z_react - ComplexExt.ofReal Z0) / (Z_react + ComplexExt.ofReal Z0)
    let Z_nic : ComplexExt F := ⟨-(m175_bench_natF 25), 0⟩
    let G_nic : ComplexExt F :=
      (Z_nic - ComplexExt.ofReal Z0) / (Z_nic + ComplexExt.ofReal Z0)
    G_match = ⟨0, 0⟩ ∧
    ComplexExt.normSq G_match = 0 ∧
    ComplexExt.normSq G_match < 1 ∧
    G_ind = ⟨0, 1⟩ ∧
    G_ind = ComplexExt.I ∧
    ComplexExt.normSq G_ind = 1 ∧
    G_res = ⟨1 / 2, 0⟩ ∧
    ComplexExt.normSq G_res = 1 / 4 ∧
    ComplexExt.normSq G_res < 1 ∧
    G_react = ⟨1 / 2, 1 / 2⟩ ∧
    ComplexExt.normSq G_react = 1 / 2 ∧
    ComplexExt.normSq G_react < 1 ∧
    ComplexExt.ofReal Z0 * ((ComplexExt.one + G_react) / (ComplexExt.one - G_react)) = Z_react ∧
    G_nic = ⟨-(3 : F), 0⟩ ∧
    ComplexExt.normSq G_nic = m175_bench_natF 9 ∧
    (1 : F) < ComplexExt.normSq G_nic := by
  intro Z0 Z_match G_match Z_ind G_ind Z_res G_res Z_react G_react Z_nic G_nic
  -- Regime 1: Matched Z = 50
  have hG1 : G_match = ⟨0, 0⟩ := by
    apply p10_complex_div_eq_of_mul_eq
    · apply p10_normSq_ne_zero_of_re_ne_zero
      show m175_bench_natF 50 + m175_bench_natF 50 ≠ 0
      rw [← p10_natF_add 50 50]
      exact p10_natF_ne_zero 99
    · apply ComplexExt.ext
      · show (0 : F) * (m175_bench_natF 50 + m175_bench_natF 50) - 0 * (0 + 0) =
          m175_bench_natF 50 - m175_bench_natF 50
        rw [zero_mul, zero_mul, sub_zero, sub_self]
      · show (0 : F) * (0 + 0) + 0 * (m175_bench_natF 50 + m175_bench_natF 50) = 0 - 0
        rw [zero_mul, zero_mul, add_zero, sub_self]
  have hn1 : ComplexExt.normSq G_match = 0 := by
    rw [hG1]
    show sq (0 : F) + sq (0 : F) = 0
    unfold sq
    rw [mul_zero, add_zero]
  -- Regime 2: Lossless inductive Z = j 50
  have hG2 : G_ind = ⟨0, 1⟩ := by
    apply p10_complex_div_eq_of_mul_eq
    · apply p10_normSq_ne_zero_of_re_ne_zero
      show (0 : F) + m175_bench_natF 50 ≠ 0
      rw [zero_add]
      exact p10_natF_ne_zero 49
    · apply ComplexExt.ext
      · show (0 : F) * (0 + m175_bench_natF 50) - 1 * (m175_bench_natF 50 + 0) =
          0 - m175_bench_natF 50
        rw [zero_mul, one_mul, add_zero]
      · show (0 : F) * (m175_bench_natF 50 + 0) + 1 * (0 + m175_bench_natF 50) =
          m175_bench_natF 50 - 0
        rw [zero_mul, one_mul, zero_add, zero_add, sub_zero]
  have hn2 : ComplexExt.normSq G_ind = 1 := by
    rw [hG2]
    show sq (0 : F) + sq (1 : F) = 1
    unfold sq
    rw [mul_zero, mul_one, zero_add]
  -- Regime 3: Lossy resistive Z = 150
  have hG3 : G_res = ⟨1 / 2, 0⟩ := by
    apply p10_complex_div_eq_of_mul_eq
    · apply p10_normSq_ne_zero_of_re_ne_zero
      show m175_bench_natF 150 + m175_bench_natF 50 ≠ 0
      rw [← p10_natF_add 150 50]
      exact p10_natF_ne_zero 199
    · apply ComplexExt.ext
      · show (1 / 2 : F) * (m175_bench_natF 150 + m175_bench_natF 50) - 0 * (0 + 0) =
          m175_bench_natF 150 - m175_bench_natF 50
        rw [zero_mul, sub_zero, ← p10_natF_add 150 50, p10_natF_sub_ge 100 50]
        have h200 : (m175_bench_natF 200 : F) = m175_bench_natF 100 * 2 := by
          rw [← p10_natF_two, ← p10_natF_mul 100 2]
        rw [h200, mul_comm (1 / 2 : F) _, mul_assoc, mul_div_cancel_left 1 two_ne_zero, mul_one]
      · show (1 / 2 : F) * (0 + 0) + 0 * (m175_bench_natF 150 + m175_bench_natF 50) = 0 - 0
        rw [add_zero, mul_zero, zero_mul, add_zero, sub_self]
  have hn3 : ComplexExt.normSq G_res = 1 / 4 := by
    rw [hG3]
    show sq ((1 : F) / 2) + sq (0 : F) = 1 / 4
    rw [p10_sq_half]
    unfold sq
    rw [mul_zero, add_zero]
  -- Regime 4: Reactive mismatch Z = 50 + j 100
  have hhalf_100 : (1 / 2 : F) * m175_bench_natF 100 = m175_bench_natF 50 := by
    have h100 : (m175_bench_natF 100 : F) = m175_bench_natF 50 * 2 := by
      rw [← p10_natF_two, ← p10_natF_mul 50 2]
    rw [h100, mul_comm (1 / 2 : F) _, mul_assoc, mul_div_cancel_left 1 two_ne_zero, mul_one]
  have hG4 : G_react = ⟨1 / 2, 1 / 2⟩ := by
    apply p10_complex_div_eq_of_mul_eq
    · apply p10_normSq_ne_zero_of_re_ne_zero
      show m175_bench_natF 50 + m175_bench_natF 50 ≠ 0
      rw [← p10_natF_add 50 50]
      exact p10_natF_ne_zero 99
    · apply ComplexExt.ext
      · show (1 / 2 : F) * (m175_bench_natF 50 + m175_bench_natF 50) -
            (1 / 2 : F) * (m175_bench_natF 100 + 0) =
          m175_bench_natF 50 - m175_bench_natF 50
        rw [← p10_natF_add 50 50, add_zero, sub_self, sub_self]
      · show (1 / 2 : F) * (m175_bench_natF 100 + 0) +
            (1 / 2 : F) * (m175_bench_natF 50 + m175_bench_natF 50) =
          m175_bench_natF 100 - 0
        rw [add_zero, ← p10_natF_add 50 50, hhalf_100, ← p10_natF_add 50 50, sub_zero]
  have hn4 : ComplexExt.normSq G_react = 1 / 2 := by
    rw [hG4]
    show sq ((1 : F) / 2) + sq ((1 : F) / 2) = 1 / 2
    rw [p10_sq_half, p10_quarter_add_quarter]
  have hcayley4 :
      ComplexExt.ofReal Z0 * ((ComplexExt.one + G_react) / (ComplexExt.one - G_react)) = Z_react := by
    have hquot : (ComplexExt.one + G_react) / (ComplexExt.one - G_react) = ⟨1, 2⟩ := by
      rw [hG4]
      apply p10_complex_div_eq_of_mul_eq
      · apply p10_normSq_ne_zero_of_re_ne_zero
        show (1 : F) - 1 / 2 ≠ 0
        rw [p10_one_sub_half]
        exact ne_of_gt (div_pos OrderedField.zero_lt_one two_pos)
      · apply ComplexExt.ext
        · show (1 : F) * (1 - 1 / 2) - 2 * (0 - 1 / 2) = 1 + 1 / 2
          rw [one_mul, p10_one_sub_half, p10_zero_sub, mul_neg, p10_sub_neg,
              mul_div_cancel_left 1 two_ne_zero, add_comm, p10_one_add_half, ← p10_one_add_half]
        · show (1 : F) * (0 - 1 / 2) + 2 * (1 - 1 / 2) = 0 + 1 / 2
          rw [one_mul, p10_zero_sub, p10_one_sub_half, mul_div_cancel_left 1 two_ne_zero,
              zero_add, add_comm, ← sub_eq_add_neg, p10_one_sub_half]
    rw [hquot]
    apply ComplexExt.ext
    · show m175_bench_natF 50 * 1 - 0 * 2 = m175_bench_natF 50
      rw [mul_one, zero_mul, sub_zero]
    · show m175_bench_natF 50 * 2 + 0 * 1 = m175_bench_natF 100
      rw [zero_mul, add_zero, ← p10_natF_two, ← p10_natF_mul 50 2]
  -- Regime 5: Active Linvill NIC Z = -25
  have hG5 : G_nic = ⟨-(3 : F), 0⟩ := by
    apply p10_complex_div_eq_of_mul_eq
    · apply p10_normSq_ne_zero_of_re_ne_zero
      show -(m175_bench_natF 25 : F) + m175_bench_natF 50 ≠ 0
      rw [p10_natF_neg_add_ge 25 25]
      exact p10_natF_ne_zero 24
    · apply ComplexExt.ext
      · show (-(3 : F)) * (-(m175_bench_natF 25) + m175_bench_natF 50) - 0 * (0 + 0) =
          -(m175_bench_natF 25) - m175_bench_natF 50
        rw [zero_mul, sub_zero, p10_natF_neg_add_ge 25 25, neg_mul,
            ← p10_natF_three, ← p10_natF_mul 3 25, p10_neg_sub_pos, ← p10_natF_add 25 50]
      · show (-(3 : F)) * (0 + 0) + 0 * (-(m175_bench_natF 25) + m175_bench_natF 50) = 0 - 0
        rw [add_zero, mul_zero, zero_mul, add_zero, sub_self]
  have hn5 : ComplexExt.normSq G_nic = m175_bench_natF 9 := by
    rw [hG5]
    show sq (-(3 : F)) + sq (0 : F) = m175_bench_natF 9
    rw [p10_sq_neg, ← p10_natF_three, p10_natF_sq 3]
    unfold sq
    rw [mul_zero, add_zero]
  refine ⟨hG1, hn1, ?_, hG2, hG2, hn2, hG3, hn3, ?_, hG4, hn4, ?_, hcayley4, hG5, hn5, ?_⟩
  · rw [hn1]
    exact OrderedField.zero_lt_one
  · rw [hn3]
    apply p10_div_lt_one four_pos
    rw [← p10_natF_one, ← p10_natF_four]
    exact p10_natF_lt 1 2
  · rw [hn4]
    apply p10_div_lt_one two_pos
    rw [← p10_natF_one, ← p10_natF_two]
    exact p10_natF_lt 1 0
  · rw [hn5, ← p10_natF_one]
    exact p10_natF_lt 1 7

/-- **Theorem 10.3 (`m175_bench_underdamped_rlc_complex_poles_witness`)**:
    Underdamped series `RLC` characteristic polynomial `P(s) = s² + 6 s + 25` (`α = 3`, `ω_d = 4`,
    `ω_0² = 25`): strictly positive (`P(s) = (s + 3)² + 16 > 0`, hence root-free) on every real/ordered
    scalar `s : F`, while splitting completely over `ComplexExt F` at the conjugate pole pair
    `s_plus = -3 + 4i`, `s_minus = -3 - 4i` with `s_plus * s_minus = 25` and `s_plus + s_minus = -6`. -/
theorem m175_bench_underdamped_rlc_complex_poles_witness :
    let s_plus : ComplexExt F := ⟨-(3 : F), 4⟩
    let s_minus : ComplexExt F := ⟨-(3 : F), -(4 : F)⟩
    (∀ s : F, sq s + m175_bench_natF 6 * s + m175_bench_natF 25 = sq (s + 3) + m175_bench_natF 16) ∧
    (∀ s : F, (0 : F) < sq s + m175_bench_natF 6 * s + m175_bench_natF 25) ∧
    (∀ s : F, sq s + m175_bench_natF 6 * s + m175_bench_natF 25 ≠ 0) ∧
    s_plus * s_plus + ComplexExt.ofReal (m175_bench_natF 6) * s_plus +
      ComplexExt.ofReal (m175_bench_natF 25) = ComplexExt.zero ∧
    s_minus * s_minus + ComplexExt.ofReal (m175_bench_natF 6) * s_minus +
      ComplexExt.ofReal (m175_bench_natF 25) = ComplexExt.zero ∧
    ComplexExt.conj s_plus = s_minus ∧
    s_plus + s_minus = ComplexExt.ofReal (-(m175_bench_natF 6)) ∧
    s_plus * s_minus = ComplexExt.ofReal (m175_bench_natF 25) := by
  intro s_plus s_minus
  have hcomp : ∀ s : F,
      sq s + m175_bench_natF 6 * s + m175_bench_natF 25 = sq (s + 3) + m175_bench_natF 16 := by
    intro s
    have hsq : sq (s + 3) = sq s + m175_bench_natF 6 * s + m175_bench_natF 9 := by
      unfold sq
      calc (s + 3) * (s + 3)
        _ = (s * s + s * 3) + (3 * s + 3 * 3) := by rw [add_mul, mul_add, mul_add]
        _ = (s * s + (3 * s + 3 * s)) + 3 * 3 := by
            rw [mul_comm s 3, add_assoc (s * s) (3 * s) (3 * s + 3 * 3),
                ← add_assoc (3 * s) (3 * s) (3 * 3), ← add_assoc (s * s) _ (3 * 3)]
        _ = s * s + m175_bench_natF 6 * s + m175_bench_natF 9 := by
            rw [← add_mul 3 3 s, ← p10_natF_three, ← p10_natF_add 3 3, ← p10_natF_mul 3 3]
    rw [hsq, add_assoc (sq s + m175_bench_natF 6 * s) (m175_bench_natF 9) (m175_bench_natF 16),
        ← p10_natF_add 9 16]
  have hpos : ∀ s : F, (0 : F) < sq s + m175_bench_natF 6 * s + m175_bench_natF 25 := by
    intro s
    rw [hcomp s]
    exact add_pos_of_nonneg_of_pos (sq_nonneg (s + 3)) (p10_natF_pos 15)
  refine ⟨hcomp, hpos, fun s => ne_of_gt (hpos s), ?_, ?_, rfl, ?_, ?_⟩
  · apply ComplexExt.ext
    · show ((-(3 : F)) * (-(3 : F)) - 4 * 4) + (m175_bench_natF 6 * (-(3 : F)) - 0 * 4) +
          m175_bench_natF 25 = 0
      rw [neg_mul_neg, mul_neg, zero_mul, sub_zero, ← p10_natF_three, ← p10_natF_four,
          ← p10_natF_mul 3 3, ← p10_natF_mul 4 4, ← p10_natF_mul 6 3,
          p10_natF_sub_le 7 9, p10_neg_add_neg, ← p10_natF_add 7 18, neg_add_cancel]
    · show ((-(3 : F)) * 4 + 4 * (-(3 : F))) + (m175_bench_natF 6 * 4 + 0 * (-(3 : F))) + 0 = 0
      rw [neg_mul, mul_neg, zero_mul, add_zero, add_zero, ← p10_natF_three, ← p10_natF_four,
          ← p10_natF_mul 3 4, ← p10_natF_mul 4 3, ← p10_natF_mul 6 4,
          p10_neg_add_neg, ← p10_natF_add 12 12, neg_add_cancel]
  · apply ComplexExt.ext
    · show ((-(3 : F)) * (-(3 : F)) - (-(4 : F)) * (-(4 : F))) +
          (m175_bench_natF 6 * (-(3 : F)) - 0 * (-(4 : F))) + m175_bench_natF 25 = 0
      rw [neg_mul_neg, neg_mul_neg, mul_neg, zero_mul, sub_zero, ← p10_natF_three, ← p10_natF_four,
          ← p10_natF_mul 3 3, ← p10_natF_mul 4 4, ← p10_natF_mul 6 3,
          p10_natF_sub_le 7 9, p10_neg_add_neg, ← p10_natF_add 7 18, neg_add_cancel]
    · show ((-(3 : F)) * (-(4 : F)) + (-(4 : F)) * (-(3 : F))) +
          (m175_bench_natF 6 * (-(4 : F)) + 0 * (-(3 : F))) + 0 = 0
      rw [neg_mul_neg, neg_mul_neg, mul_neg, zero_mul, add_zero, add_zero,
          ← p10_natF_three, ← p10_natF_four, ← p10_natF_mul 3 4, ← p10_natF_mul 4 3,
          ← p10_natF_mul 6 4, ← p10_natF_add 12 12, add_neg_cancel]
  · apply ComplexExt.ext
    · show (-(3 : F)) + (-(3 : F)) = -(m175_bench_natF 6)
      rw [p10_neg_add_neg, ← p10_natF_three, ← p10_natF_add 3 3]
    · show (4 : F) + (-(4 : F)) = 0
      exact add_neg_cancel 4
  · apply ComplexExt.ext
    · show (-(3 : F)) * (-(3 : F)) - 4 * (-(4 : F)) = m175_bench_natF 25
      rw [neg_mul_neg, mul_neg, p10_sub_neg, ← p10_natF_three, ← p10_natF_four,
          ← p10_natF_mul 3 3, ← p10_natF_mul 4 4, ← p10_natF_add 9 16]
    · show (-(3 : F)) * (-(4 : F)) + 4 * (-(3 : F)) = 0
      rw [neg_mul_neg, mul_neg, mul_comm 3 4, add_neg_cancel]

/-- **Theorem 10.4 (`m175_bench_zobel_and_boucherot_ac_witness`)**:
    50-Ohm Zobel constant-resistance `RL || RC` compensator (`Z_RL = 50 + j 100 Ω`,
    `Z_RC = 50 - j 25 Ω`, `X_L * X_C = 100 * 25 = 50²`) & Boucherot complex reactive-power
    cancellation under `V_src = 50 V`:
    - Exact admittance cancellation: `Z_RL⁻¹ + Z_RC⁻¹ = ⟨1/50, 0⟩`
    - Exact parallel input impedance: `(Z_RL⁻¹ + Z_RC⁻¹)⁻¹ = ⟨50, 0⟩` (`50 Ω`, zero reactance)
    - Driven by `V_src = ⟨50, 0⟩`: `S_RL = ⟨10, 20⟩` (`10 W + j 20 VAR`), `S_RC = ⟨40, -20⟩`
      (`40 W - j 20 VAR`), and `S_RL + S_RC = ⟨50, 0⟩` (`50 W` active, `0 VAR` net reactive). -/
theorem m175_bench_zobel_and_boucherot_ac_witness :
    let Z_RL : ComplexExt F := ⟨m175_bench_natF 50, m175_bench_natF 100⟩
    let Z_RC : ComplexExt F := ⟨m175_bench_natF 50, -(m175_bench_natF 25)⟩
    let V_src : ComplexExt F := ⟨m175_bench_natF 50, 0⟩
    let I_RL : ComplexExt F := V_src * ComplexExt.inv Z_RL
    let I_RC : ComplexExt F := V_src * ComplexExt.inv Z_RC
    let S_RL : ComplexExt F := V_src * ComplexExt.conj I_RL
    let S_RC : ComplexExt F := V_src * ComplexExt.conj I_RC
    m175_bench_natF 100 * m175_bench_natF 25 = sq (m175_bench_natF 50 : F) ∧
    ComplexExt.inv Z_RL + ComplexExt.inv Z_RC = ⟨1 / m175_bench_natF 50, 0⟩ ∧
    ComplexExt.inv (ComplexExt.inv Z_RL + ComplexExt.inv Z_RC) = ⟨m175_bench_natF 50, 0⟩ ∧
    I_RL + I_RC = ComplexExt.one ∧
    S_RL = ⟨m175_bench_natF 10, m175_bench_natF 20⟩ ∧
    S_RC = ⟨m175_bench_natF 40, -(m175_bench_natF 20)⟩ ∧
    S_RL + S_RC = ⟨m175_bench_natF 50, 0⟩ ∧
    S_RL + S_RC = V_src * ComplexExt.conj (I_RL + I_RC) := by
  intro Z_RL Z_RC V_src I_RL I_RC S_RL S_RC
  have hzobel_prod : m175_bench_natF 100 * m175_bench_natF 25 = sq (m175_bench_natF 50 : F) := by
    rw [p10_natF_sq 50, ← p10_natF_mul 100 25]
  have hn_RL : ComplexExt.normSq Z_RL = m175_bench_natF 12500 := by
    show sq (m175_bench_natF 50 : F) + sq (m175_bench_natF 100 : F) = m175_bench_natF 12500
    rw [p10_natF_sq 50, p10_natF_sq 100, ← p10_natF_add 2500 10000]
  have hn_RC : ComplexExt.normSq Z_RC = m175_bench_natF 3125 := by
    show sq (m175_bench_natF 50 : F) + sq (-(m175_bench_natF 25 : F)) = m175_bench_natF 3125
    rw [p10_sq_neg, p10_natF_sq 50, p10_natF_sq 25, ← p10_natF_add 2500 625]
  have h250_ne : (m175_bench_natF 250 : F) ≠ 0 := p10_natF_ne_zero 249
  have h50_ne : (m175_bench_natF 50 : F) ≠ 0 := p10_natF_ne_zero 49
  have h25_ne : (m175_bench_natF 25 : F) ≠ 0 := p10_natF_ne_zero 24
  have h125_ne : (m175_bench_natF 125 : F) ≠ 0 := p10_natF_ne_zero 124
  have h5_ne : (m175_bench_natF 5 : F) ≠ 0 := p10_natF_ne_zero 4
  have hinv_RL : ComplexExt.inv Z_RL =
      ⟨1 / m175_bench_natF 250, -(2 / m175_bench_natF 250)⟩ := by
    apply ComplexExt.ext
    · show m175_bench_natF 50 / ComplexExt.normSq Z_RL = 1 / m175_bench_natF 250
      rw [hn_RL]
      have h := p10_natF_div_cancel (F := F) 1 250 50 h250_ne h50_ne
      rw [p10_natF_one] at h
      exact h
    · show (-m175_bench_natF 100) / ComplexExt.normSq Z_RL = -(2 / m175_bench_natF 250)
      rw [hn_RL, p10_neg_div]
      have h := p10_natF_div_cancel (F := F) 2 250 50 h250_ne h50_ne
      rw [p10_natF_two] at h
      rw [h]
  have hinv_RC : ComplexExt.inv Z_RC =
      ⟨4 / m175_bench_natF 250, 2 / m175_bench_natF 250⟩ := by
    apply ComplexExt.ext
    · show m175_bench_natF 50 / ComplexExt.normSq Z_RC = 4 / m175_bench_natF 250
      rw [hn_RC]
      have h1 := p10_natF_div_cancel (F := F) 2 125 25 h125_ne h25_ne
      have h2 := p10_natF_div_cancel (F := F) 2 125 2 h125_ne (p10_natF_ne_zero 1)
      rw [h1, ← h2, p10_natF_four]
    · show (-(-(m175_bench_natF 25))) / ComplexExt.normSq Z_RC = 2 / m175_bench_natF 250
      rw [neg_neg, hn_RC]
      have h1 := p10_natF_div_cancel (F := F) 1 125 25 h125_ne h25_ne
      have h2 := p10_natF_div_cancel (F := F) 1 125 2 h125_ne (p10_natF_ne_zero 1)
      rw [h1, ← h2, p10_natF_two]
  have h1_add_4 : (1 : F) + 4 = m175_bench_natF 5 := by
    rw [← p10_natF_one, ← p10_natF_four, ← p10_natF_add 1 4]
  have hY_sum : ComplexExt.inv Z_RL + ComplexExt.inv Z_RC = ⟨1 / m175_bench_natF 50, 0⟩ := by
    rw [hinv_RL, hinv_RC]
    apply ComplexExt.ext
    · show (1 : F) / m175_bench_natF 250 + 4 / m175_bench_natF 250 = 1 / m175_bench_natF 50
      rw [p10_div_add_div_same, h1_add_4]
      have h := p10_natF_div_cancel (F := F) 1 50 5 h50_ne h5_ne
      rw [p10_natF_one] at h
      exact h
    · show -(2 / m175_bench_natF 250) + 2 / m175_bench_natF 250 = 0
      exact neg_add_cancel _
  have hZ_eq : ComplexExt.inv (ComplexExt.inv Z_RL + ComplexExt.inv Z_RC) =
      ⟨m175_bench_natF 50, 0⟩ := by
    rw [hY_sum]
    have hnorm : ComplexExt.normSq (⟨(1 : F) / m175_bench_natF 50, 0⟩ : ComplexExt F) =
        (1 : F) / (m175_bench_natF 50 * m175_bench_natF 50) := by
      show sq ((1 : F) / m175_bench_natF 50) + sq (0 : F) =
        (1 : F) / (m175_bench_natF 50 * m175_bench_natF 50)
      unfold sq
      rw [mul_zero, add_zero, p10_div_mul_div (1 : F) _ (1 : F) _ h50_ne h50_ne, mul_one]
    have hnorm_ne : (1 : F) / (m175_bench_natF 50 * m175_bench_natF 50) ≠ 0 :=
      ne_of_gt (div_pos OrderedField.zero_lt_one
        (OrderedField.mul_pos (p10_natF_pos 49) (p10_natF_pos 49)))
    apply ComplexExt.ext
    · show ((1 : F) / m175_bench_natF 50) /
          ComplexExt.normSq (⟨(1 : F) / m175_bench_natF 50, 0⟩ : ComplexExt F) = m175_bench_natF 50
      rw [hnorm]
      apply Eq.symm
      apply (eq_div_iff_mul_eq hnorm_ne).mpr
      calc ((1 : F) / (m175_bench_natF 50 * m175_bench_natF 50)) * m175_bench_natF 50
        _ = m175_bench_natF 50 * ((1 : F) / (m175_bench_natF 50 * m175_bench_natF 50)) :=
            mul_comm _ _
        _ = (m175_bench_natF 50 * (1 : F)) / (m175_bench_natF 50 * m175_bench_natF 50) :=
            (p10_mul_div_assoc _ _ _).symm
        _ = ((1 : F) * m175_bench_natF 50) / (m175_bench_natF 50 * m175_bench_natF 50) := by
            rw [mul_comm (m175_bench_natF 50) (1 : F)]
        _ = (1 : F) / m175_bench_natF 50 :=
            p10_div_mul_cancel_right (1 : F) (m175_bench_natF 50) (m175_bench_natF 50) h50_ne h50_ne
    · show (-(0 : F)) /
          ComplexExt.normSq (⟨1 / m175_bench_natF 50, 0⟩ : ComplexExt F) = 0
      rw [neg_zero, p10_zero_div]
  have hI_RL : I_RL = ⟨1 / m175_bench_natF 5, -(2 / m175_bench_natF 5)⟩ := by
    dsimp [I_RL, V_src]
    rw [hinv_RL]
    apply ComplexExt.ext
    · show m175_bench_natF 50 * (1 / m175_bench_natF 250) -
          0 * (-(2 / m175_bench_natF 250)) = 1 / m175_bench_natF 5
      rw [zero_mul, sub_zero, ← p10_mul_div_assoc, mul_one]
      have h := p10_natF_div_cancel (F := F) 1 5 50 h5_ne h50_ne
      rw [p10_natF_one] at h
      exact h
    · show m175_bench_natF 50 * (-(2 / m175_bench_natF 250)) +
          0 * (1 / m175_bench_natF 250) = -(2 / m175_bench_natF 5)
      rw [zero_mul, add_zero, mul_neg, ← p10_mul_div_assoc]
      have h50_2 : m175_bench_natF 50 * (2 : F) = m175_bench_natF 100 := by
        rw [← p10_natF_two, ← p10_natF_mul 50 2]
      rw [h50_2]
      have h := p10_natF_div_cancel (F := F) 2 5 50 h5_ne h50_ne
      rw [p10_natF_two] at h
      rw [h]
  have hI_RC : I_RC = ⟨4 / m175_bench_natF 5, 2 / m175_bench_natF 5⟩ := by
    dsimp [I_RC, V_src]
    rw [hinv_RC]
    apply ComplexExt.ext
    · show m175_bench_natF 50 * (4 / m175_bench_natF 250) -
          0 * (2 / m175_bench_natF 250) = 4 / m175_bench_natF 5
      rw [zero_mul, sub_zero, ← p10_mul_div_assoc]
      have h50_4 : m175_bench_natF 50 * (4 : F) = m175_bench_natF 200 := by
        rw [← p10_natF_four, ← p10_natF_mul 50 4]
      rw [h50_4]
      have h := p10_natF_div_cancel (F := F) 4 5 50 h5_ne h50_ne
      rw [p10_natF_four] at h
      exact h
    · show m175_bench_natF 50 * (2 / m175_bench_natF 250) +
          0 * (4 / m175_bench_natF 250) = 2 / m175_bench_natF 5
      rw [zero_mul, add_zero, ← p10_mul_div_assoc]
      have h50_2 : m175_bench_natF 50 * (2 : F) = m175_bench_natF 100 := by
        rw [← p10_natF_two, ← p10_natF_mul 50 2]
      rw [h50_2]
      have h := p10_natF_div_cancel (F := F) 2 5 50 h5_ne h50_ne
      rw [p10_natF_two] at h
      exact h
  have hI_sum : I_RL + I_RC = ComplexExt.one := by
    rw [hI_RL, hI_RC]
    apply ComplexExt.ext
    · show (1 : F) / m175_bench_natF 5 + 4 / m175_bench_natF 5 = 1
      rw [p10_div_add_div_same, h1_add_4]
      exact p10_div_self h5_ne
    · show -(2 / m175_bench_natF 5) + 2 / m175_bench_natF 5 = 0
      exact neg_add_cancel _
  have h50_eq : (m175_bench_natF 50 : F) = m175_bench_natF 10 * m175_bench_natF 5 := by
    rw [← p10_natF_mul 10 5]
  have hS_RL : S_RL = ⟨m175_bench_natF 10, m175_bench_natF 20⟩ := by
    dsimp [S_RL, V_src]
    rw [hI_RL]
    apply ComplexExt.ext
    · show m175_bench_natF 50 * (1 / m175_bench_natF 5) -
          0 * (-(-(2 / m175_bench_natF 5))) = m175_bench_natF 10
      rw [zero_mul, sub_zero, h50_eq, ← p10_mul_div_assoc, mul_one,
          mul_div_cancel_right _ h5_ne]
    · show m175_bench_natF 50 * (-(-(2 / m175_bench_natF 5))) +
          0 * (1 / m175_bench_natF 5) = m175_bench_natF 20
      rw [zero_mul, add_zero, neg_neg, h50_eq, ← p10_mul_div_assoc,
          mul_comm (m175_bench_natF 10 * m175_bench_natF 5) 2, ← mul_assoc,
          mul_div_cancel_right _ h5_ne, ← p10_natF_two, ← p10_natF_mul 2 10]
  have hS_RC : S_RC = ⟨m175_bench_natF 40, -(m175_bench_natF 20)⟩ := by
    dsimp [S_RC, V_src]
    rw [hI_RC]
    apply ComplexExt.ext
    · show m175_bench_natF 50 * (4 / m175_bench_natF 5) -
          0 * (-(2 / m175_bench_natF 5)) = m175_bench_natF 40
      rw [zero_mul, sub_zero, h50_eq, ← p10_mul_div_assoc,
          mul_comm (m175_bench_natF 10 * m175_bench_natF 5) 4, ← mul_assoc,
          mul_div_cancel_right _ h5_ne, ← p10_natF_four, ← p10_natF_mul 4 10]
    · show m175_bench_natF 50 * (-(2 / m175_bench_natF 5)) +
          0 * (4 / m175_bench_natF 5) = -(m175_bench_natF 20)
      rw [zero_mul, add_zero, mul_neg, h50_eq, ← p10_mul_div_assoc,
          mul_comm (m175_bench_natF 10 * m175_bench_natF 5) 2, ← mul_assoc,
          mul_div_cancel_right _ h5_ne, ← p10_natF_two, ← p10_natF_mul 2 10]
  have hS_sum : S_RL + S_RC = ⟨m175_bench_natF 50, 0⟩ := by
    rw [hS_RL, hS_RC]
    apply ComplexExt.ext
    · show m175_bench_natF 10 + m175_bench_natF 40 = m175_bench_natF 50
      rw [← p10_natF_add 10 40]
    · show m175_bench_natF 20 + (-(m175_bench_natF 20)) = 0
      exact add_neg_cancel _
  refine ⟨hzobel_prod, hY_sum, hZ_eq, hI_sum, hS_RL, hS_RC, hS_sum, ?_⟩
  rw [hS_sum, hI_sum]
  apply ComplexExt.ext
  · show m175_bench_natF 50 = m175_bench_natF 50 * 1 - 0 * (-(0 : F))
    rw [mul_one, zero_mul, sub_zero]
  · show (0 : F) = m175_bench_natF 50 * (-(0 : F)) + 0 * 1
    rw [neg_zero, mul_zero, zero_mul, add_zero]

/-- **Theorem 10.5 (`m175_bench_three_branch_complex_phasor_tellegen_poynting_master_witness`)**:
    Master 3-node, 2-loop, 4-branch AC complex phasor circuit witness valid in EVERY `[OrderedField F]`:
    - Node potentials: `Φ_0 = 0`, `Φ_1 = 10`, `Φ_2 = 4 - 2i`
    - Branch voltages: `V_01 = Φ_0 - Φ_1 = -10`, `V_12 = Φ_1 - Φ_2 = 6 + 2i`, `V_20 = Φ_2 - Φ_0 = 4 - 2i`
    - Passive branch impedances: `Z_12 = 2 + 2i Ω`, `Z_A = 1 - 3i Ω`, `Z_B = 8/5 + (6/5)i Ω`
    - Branch currents: `I_01 = 2 - i`, `I_12 = 2 - i`, `I_A = 1 + i`, `I_B = 1 - 2i`
    Proves exact complex Ohm's law on every passive branch, exact complex KCL at every node (`0, 1, 2`),
    exact complex KVL on every branch and mesh, exact Sesquilinear Complex Tellegen orthogonality
    `∑_e V_e * conj(I_e) = 0`, and exact Complex Poynting active/reactive power conservation
    `⟨10, 0⟩ * conj ⟨2, -1⟩ = ⟨10, 10⟩ + ⟨2, -6⟩ + ⟨8, 6⟩ = ⟨20, 10⟩` (`20 W` active + `10 VAR` reactive). -/
theorem m175_bench_three_branch_complex_phasor_tellegen_poynting_master_witness :
    let Phi_0 : ComplexExt F := ⟨0, 0⟩
    let Phi_1 : ComplexExt F := ⟨m175_bench_natF 10, 0⟩
    let Phi_2 : ComplexExt F := ⟨4, -(2 : F)⟩
    let V_01 : ComplexExt F := ⟨-(m175_bench_natF 10), 0⟩
    let V_12 : ComplexExt F := ⟨m175_bench_natF 6, 2⟩
    let V_20 : ComplexExt F := ⟨4, -(2 : F)⟩
    let Z_12 : ComplexExt F := ⟨2, 2⟩
    let Z_A : ComplexExt F := ⟨1, -(3 : F)⟩
    let Z_B : ComplexExt F := ⟨m175_bench_natF 8 / m175_bench_natF 5,
                               m175_bench_natF 6 / m175_bench_natF 5⟩
    let I_01 : ComplexExt F := ⟨2, -(1 : F)⟩
    let I_12 : ComplexExt F := ⟨2, -(1 : F)⟩
    let I_A : ComplexExt F := ⟨1, 1⟩
    let I_B : ComplexExt F := ⟨1, -(2 : F)⟩
    -- KVL coboundary & 2-loop cycle laws
    V_01 = Phi_0 - Phi_1 ∧
    V_12 = Phi_1 - Phi_2 ∧
    V_20 = Phi_2 - Phi_0 ∧
    V_01 + V_12 + V_20 = ComplexExt.zero ∧
    V_12 + V_20 = Phi_1 ∧
    -- Complex KCL at all 3 nodes (node 1, node 2, node 0)
    I_12 - I_01 = ComplexExt.zero ∧
    I_12 = I_A + I_B ∧
    (I_A + I_B) - I_12 = ComplexExt.zero ∧
    I_01 - (I_A + I_B) = ComplexExt.zero ∧
    -- Constitutive complex Ohm's law on all 3 passive branches
    Z_12 * I_12 = V_12 ∧
    Z_A * I_A = V_20 ∧
    Z_B * I_B = V_20 ∧
    -- Individual branch complex powers
    V_12 * ComplexExt.conj I_12 = ⟨m175_bench_natF 10, m175_bench_natF 10⟩ ∧
    V_20 * ComplexExt.conj I_A = ⟨2, -(m175_bench_natF 6)⟩ ∧
    V_20 * ComplexExt.conj I_B = ⟨m175_bench_natF 8, m175_bench_natF 6⟩ ∧
    -- Exact Sesquilinear Complex Tellegen theorem & Complex Poynting balance (20 W + j 10 VAR)
    V_01 * ComplexExt.conj I_01 + V_12 * ComplexExt.conj I_12 +
      V_20 * ComplexExt.conj I_A + V_20 * ComplexExt.conj I_B = ComplexExt.zero ∧
    Phi_1 * ComplexExt.conj I_01 =
      V_12 * ComplexExt.conj I_12 + V_20 * ComplexExt.conj I_A + V_20 * ComplexExt.conj I_B ∧
    Phi_1 * ComplexExt.conj I_01 = ⟨m175_bench_natF 20, m175_bench_natF 10⟩ ∧
    Z_12.re * ComplexExt.normSq I_12 + Z_A.re * ComplexExt.normSq I_A +
      Z_B.re * ComplexExt.normSq I_B = m175_bench_natF 20 := by
  intro Phi_0 Phi_1 Phi_2 V_01 V_12 V_20 Z_12 Z_A Z_B I_01 I_12 I_A I_B
  have hV01 : V_01 = Phi_0 - Phi_1 := by
    apply ComplexExt.ext
    · show -(m175_bench_natF 10 : F) = 0 - m175_bench_natF 10
      exact (p10_zero_sub _).symm
    · show (0 : F) = 0 - 0
      exact (sub_self 0).symm
  have hV12 : V_12 = Phi_1 - Phi_2 := by
    apply ComplexExt.ext
    · show (m175_bench_natF 6 : F) = m175_bench_natF 10 - 4
      rw [← p10_natF_four, p10_natF_sub_ge 6 4]
    · show (2 : F) = 0 - (-(2 : F))
      rw [p10_zero_sub, neg_neg]
  have hV20 : V_20 = Phi_2 - Phi_0 := by
    apply ComplexExt.ext
    · show (4 : F) = 4 - 0
      exact (sub_zero 4).symm
    · show -(2 : F) = -(2 : F) - 0
      exact (sub_zero _).symm
  have hV12_20 : V_12 + V_20 = Phi_1 := by
    apply ComplexExt.ext
    · show m175_bench_natF 6 + (4 : F) = m175_bench_natF 10
      rw [← p10_natF_four, ← p10_natF_add 6 4]
    · show (2 : F) + (-(2 : F)) = 0
      exact add_neg_cancel 2
  have hloop : V_01 + V_12 + V_20 = ComplexExt.zero := by
    apply ComplexExt.ext
    · show (-(m175_bench_natF 10 : F) + m175_bench_natF 6) + 4 = 0
      rw [add_assoc, ← p10_natF_four, ← p10_natF_add 6 4, neg_add_cancel]
    · show ((0 : F) + 2) + (-(2 : F)) = 0
      rw [zero_add, add_neg_cancel]
  have hkcl1 : I_12 - I_01 = ComplexExt.zero := by
    apply ComplexExt.ext
    · exact sub_self 2
    · exact sub_self (-(1 : F))
  have hkcl_split : I_12 = I_A + I_B := by
    apply ComplexExt.ext
    · rfl
    · show -(1 : F) = 1 + (-(2 : F))
      rw [← p10_natF_one, ← p10_natF_two, add_comm, p10_natF_neg_add_le 1 1]
  have hkcl2 : (I_A + I_B) - I_12 = ComplexExt.zero := by
    rw [← hkcl_split]
    exact hkcl1
  have hkcl0 : I_01 - (I_A + I_B) = ComplexExt.zero := by
    rw [← hkcl_split]
    exact hkcl1
  have hohm12 : Z_12 * I_12 = V_12 := by
    apply ComplexExt.ext
    · show (2 : F) * 2 - 2 * (-(1 : F)) = m175_bench_natF 6
      rw [mul_neg, mul_one, p10_sub_neg, ← p10_natF_two, ← p10_natF_mul 2 2, ← p10_natF_add 4 2]
    · show (2 : F) * (-(1 : F)) + 2 * 2 = 2
      rw [mul_neg, mul_one, ← p10_natF_two, ← p10_natF_mul 2 2, p10_natF_neg_add_ge 2 2]
  have hohmA : Z_A * I_A = V_20 := by
    apply ComplexExt.ext
    · show (1 : F) * 1 - (-(3 : F)) * 1 = 4
      rw [mul_one, mul_one, p10_sub_neg, ← p10_natF_one, ← p10_natF_three,
          ← p10_natF_add 1 3, p10_natF_four]
    · show (1 : F) * 1 + (-(3 : F)) * 1 = -(2 : F)
      rw [mul_one, mul_one, ← p10_natF_one, ← p10_natF_three,
          add_comm, p10_natF_neg_add_le 2 1, p10_natF_two]
  have h5_ne : (m175_bench_natF 5 : F) ≠ 0 := p10_natF_ne_zero 4
  have hohmB : Z_B * I_B = V_20 := by
    apply ComplexExt.ext
    · show (m175_bench_natF 8 / m175_bench_natF 5) * 1 -
          (m175_bench_natF 6 / m175_bench_natF 5) * (-(2 : F)) = 4
      rw [mul_one, mul_neg, p10_sub_neg, mul_comm _ (2 : F), ← p10_mul_div_assoc,
          ← p10_natF_two, ← p10_natF_mul 2 6, p10_div_add_div_same, ← p10_natF_add 8 12]
      have h20 : (m175_bench_natF 20 : F) = 4 * m175_bench_natF 5 := by
        rw [← p10_natF_four, ← p10_natF_mul 4 5]
      rw [h20, mul_div_cancel_right _ h5_ne]
    · show (m175_bench_natF 8 / m175_bench_natF 5) * (-(2 : F)) +
          (m175_bench_natF 6 / m175_bench_natF 5) * 1 = -(2 : F)
      rw [mul_one, mul_neg, mul_comm _ (2 : F), ← p10_mul_div_assoc,
          ← p10_natF_two, ← p10_natF_mul 2 8, ← p10_neg_div, p10_div_add_div_same,
          p10_natF_neg_add_le 10 6, p10_neg_div]
      have h10 : (m175_bench_natF 10 : F) = m175_bench_natF 2 * m175_bench_natF 5 := by
        rw [← p10_natF_mul 2 5]
      rw [h10, mul_div_cancel_right _ h5_ne]
  have hS12 : V_12 * ComplexExt.conj I_12 = ⟨m175_bench_natF 10, m175_bench_natF 10⟩ := by
    apply ComplexExt.ext
    · show m175_bench_natF 6 * (2 : F) - 2 * (-(-(1 : F))) = m175_bench_natF 10
      rw [neg_neg, mul_one, ← p10_natF_two, ← p10_natF_mul 6 2, p10_natF_sub_ge 10 2]
    · show m175_bench_natF 6 * (-(-(1 : F))) + 2 * 2 = m175_bench_natF 10
      rw [neg_neg, mul_one, ← p10_natF_two, ← p10_natF_mul 2 2, ← p10_natF_add 6 4]
  have hSA : V_20 * ComplexExt.conj I_A = ⟨2, -(m175_bench_natF 6)⟩ := by
    apply ComplexExt.ext
    · show (4 : F) * 1 - (-(2 : F)) * (-(1 : F)) = 2
      rw [mul_one, neg_mul_neg, mul_one, ← p10_natF_four, ← p10_natF_two, p10_natF_sub_ge 2 2]
    · show (4 : F) * (-(1 : F)) + (-(2 : F)) * 1 = -(m175_bench_natF 6)
      rw [mul_neg, mul_one, mul_one, p10_neg_add_neg, ← p10_natF_four, ← p10_natF_two,
          ← p10_natF_add 4 2]
  have hSB : V_20 * ComplexExt.conj I_B = ⟨m175_bench_natF 8, m175_bench_natF 6⟩ := by
    apply ComplexExt.ext
    · show (4 : F) * 1 - (-(2 : F)) * (-(-(2 : F))) = m175_bench_natF 8
      rw [mul_one, neg_neg, neg_mul, p10_sub_neg, ← p10_natF_four, ← p10_natF_two,
          ← p10_natF_mul 2 2, ← p10_natF_add 4 4]
    · show (4 : F) * (-(-(2 : F))) + (-(2 : F)) * 1 = m175_bench_natF 6
      rw [neg_neg, mul_one, ← sub_eq_add_neg, ← p10_natF_four, ← p10_natF_two,
          ← p10_natF_mul 4 2, p10_natF_sub_ge 6 2]
  have hS_src : Phi_1 * ComplexExt.conj I_01 = ⟨m175_bench_natF 20, m175_bench_natF 10⟩ := by
    apply ComplexExt.ext
    · show m175_bench_natF 10 * (2 : F) - 0 * (-(-(1 : F))) = m175_bench_natF 20
      rw [zero_mul, sub_zero, ← p10_natF_two, ← p10_natF_mul 10 2]
    · show m175_bench_natF 10 * (-(-(1 : F))) + 0 * 2 = m175_bench_natF 10
      rw [neg_neg, mul_one, zero_mul, add_zero]
  have hS01 : V_01 * ComplexExt.conj I_01 =
      ⟨-(m175_bench_natF 20), -(m175_bench_natF 10)⟩ := by
    apply ComplexExt.ext
    · show (-(m175_bench_natF 10 : F)) * 2 - 0 * (-(-(1 : F))) = -(m175_bench_natF 20)
      rw [zero_mul, sub_zero, neg_mul, ← p10_natF_two, ← p10_natF_mul 10 2]
    · show (-(m175_bench_natF 10 : F)) * (-(-(1 : F))) + 0 * 2 = -(m175_bench_natF 10)
      rw [neg_neg, mul_one, zero_mul, add_zero]
  have hS_passive : V_12 * ComplexExt.conj I_12 + V_20 * ComplexExt.conj I_A +
      V_20 * ComplexExt.conj I_B = ⟨m175_bench_natF 20, m175_bench_natF 10⟩ := by
    rw [hS12, hSA, hSB]
    apply ComplexExt.ext
    · show (m175_bench_natF 10 + (2 : F)) + m175_bench_natF 8 = m175_bench_natF 20
      rw [← p10_natF_two, ← p10_natF_add 10 2, ← p10_natF_add 12 8]
    · show (m175_bench_natF 10 + (-(m175_bench_natF 6))) + m175_bench_natF 6 = m175_bench_natF 10
      rw [add_assoc, neg_add_cancel, add_zero]
  have htellegen : V_01 * ComplexExt.conj I_01 + V_12 * ComplexExt.conj I_12 +
      V_20 * ComplexExt.conj I_A + V_20 * ComplexExt.conj I_B = ComplexExt.zero := by
    rw [hS01, hS12, hSA, hSB]
    apply ComplexExt.ext
    · show ((-(m175_bench_natF 20 : F) + m175_bench_natF 10) + 2) + m175_bench_natF 8 = 0
      rw [add_assoc (-(m175_bench_natF 20 : F)) (m175_bench_natF 10) 2,
          add_assoc (-(m175_bench_natF 20 : F)) _ (m175_bench_natF 8),
          ← p10_natF_two, ← p10_natF_add 10 2, ← p10_natF_add 12 8, neg_add_cancel]
    · show ((-(m175_bench_natF 10 : F) + m175_bench_natF 10) + (-(m175_bench_natF 6))) +
          m175_bench_natF 6 = 0
      rw [neg_add_cancel, zero_add, neg_add_cancel]
  have hactive_joule : Z_12.re * ComplexExt.normSq I_12 + Z_A.re * ComplexExt.normSq I_A +
      Z_B.re * ComplexExt.normSq I_B = m175_bench_natF 20 := by
    have hn12 : ComplexExt.normSq I_12 = m175_bench_natF 5 := by
      show sq (2 : F) + sq (-(1 : F)) = m175_bench_natF 5
      rw [p10_sq_neg, ← p10_natF_two, ← p10_natF_one, p10_natF_sq 2, p10_natF_sq 1,
          ← p10_natF_add 4 1]
    have hnA : ComplexExt.normSq I_A = 2 := by
      show sq (1 : F) + sq (1 : F) = 2
      unfold sq
      rw [mul_one]
      rfl
    have hnB : ComplexExt.normSq I_B = m175_bench_natF 5 := by
      show sq (1 : F) + sq (-(2 : F)) = m175_bench_natF 5
      rw [p10_sq_neg, ← p10_natF_one, ← p10_natF_two, p10_natF_sq 1, p10_natF_sq 2,
          ← p10_natF_add 1 4]
    show (2 : F) * ComplexExt.normSq I_12 + 1 * ComplexExt.normSq I_A +
        (m175_bench_natF 8 / m175_bench_natF 5) * ComplexExt.normSq I_B = m175_bench_natF 20
    rw [hn12, hnA, hnB, one_mul, div_mul_cancel _ h5_ne,
        ← p10_natF_two, ← p10_natF_mul 2 5, ← p10_natF_add 10 2, ← p10_natF_add 12 8]
  exact ⟨hV01, hV12, hV20, hloop, hV12_20, hkcl1, hkcl_split, hkcl2, hkcl0,
    hohm12, hohmA, hohmB, hS12, hSA, hSB, htellegen, hS_src.trans hS_passive.symm,
    hS_src, hactive_joule⟩

/-- **Theorem 10.6 (`m175_bench_conjugate_impedance_max_power_transfer_witness`)**:
    Gaussian-integer AC Maximum Power Transfer bench witness valid in EVERY `[OrderedField F]`
    for source `V_oc = 150 V`, `Z_src = 3 + 4i Ω`:
    - Conjugate-matched load `Z_match = conj(Z_src) = 3 - 4i Ω`: `I_match = ⟨25, 0⟩`,
      delivered active load power `P_match = 1875 W = |V_oc|² / (4 R_src)`
    - Unconjugated identical-impedance load `Z_same = 3 + 4i Ω`: `I_same = ⟨9, -12⟩`,
      delivered active load power `P_same = 675 W < P_match`
    - Reactance-cancelled resistive-mismatch load `Z_over = 7 - 4i Ω`: `I_over = ⟨15, 0⟩`,
      delivered active load power `P_over = 1575 W < P_match`. -/
theorem m175_bench_conjugate_impedance_max_power_transfer_witness :
    let V_oc : ComplexExt F := ⟨m175_bench_natF 150, 0⟩
    let Z_src : ComplexExt F := ⟨3, 4⟩
    let Z_match : ComplexExt F := ComplexExt.conj Z_src
    let Z_same : ComplexExt F := ⟨3, 4⟩
    let Z_over : ComplexExt F := ⟨m175_bench_natF 7, -(4 : F)⟩
    let I_match : ComplexExt F := V_oc / (Z_src + Z_match)
    let I_same : ComplexExt F := V_oc / (Z_src + Z_same)
    let I_over : ComplexExt F := V_oc / (Z_src + Z_over)
    let P_match : F := ((Z_match * I_match) * ComplexExt.conj I_match).re
    let P_same : F := ((Z_same * I_same) * ComplexExt.conj I_same).re
    let P_over : F := ((Z_over * I_over) * ComplexExt.conj I_over).re
    I_match = ⟨m175_bench_natF 25, 0⟩ ∧
    I_same = ⟨m175_bench_natF 9, -(m175_bench_natF 12)⟩ ∧
    I_over = ⟨m175_bench_natF 15, 0⟩ ∧
    P_match = m175_bench_natF 1875 ∧
    P_same = m175_bench_natF 675 ∧
    P_over = m175_bench_natF 1575 ∧
    P_same < P_match ∧
    P_over < P_match := by
  intro V_oc Z_src Z_match Z_same Z_over I_match I_same I_over P_match P_same P_over
  have hI_match : I_match = ⟨m175_bench_natF 25, 0⟩ := by
    apply p10_complex_div_eq_of_mul_eq
    · apply p10_normSq_ne_zero_of_re_ne_zero
      show (3 : F) + 3 ≠ 0
      rw [← p10_natF_three, ← p10_natF_add 3 3]
      exact p10_natF_ne_zero 5
    · apply ComplexExt.ext
      · show m175_bench_natF 25 * ((3 : F) + 3) - 0 * ((4 : F) + (-(4 : F))) = m175_bench_natF 150
        rw [zero_mul, sub_zero, ← p10_natF_three, ← p10_natF_add 3 3, ← p10_natF_mul 25 6]
      · show m175_bench_natF 25 * ((4 : F) + (-(4 : F))) + 0 * ((3 : F) + 3) = 0
        rw [add_neg_cancel, mul_zero, zero_mul, add_zero]
  have hI_same : I_same = ⟨m175_bench_natF 9, -(m175_bench_natF 12)⟩ := by
    apply p10_complex_div_eq_of_mul_eq
    · apply p10_normSq_ne_zero_of_re_ne_zero
      show (3 : F) + 3 ≠ 0
      rw [← p10_natF_three, ← p10_natF_add 3 3]
      exact p10_natF_ne_zero 5
    · apply ComplexExt.ext
      · show m175_bench_natF 9 * ((3 : F) + 3) -
            (-(m175_bench_natF 12)) * ((4 : F) + 4) = m175_bench_natF 150
        rw [neg_mul, p10_sub_neg, ← p10_natF_three, ← p10_natF_four,
            ← p10_natF_add 3 3, ← p10_natF_add 4 4,
            ← p10_natF_mul 9 6, ← p10_natF_mul 12 8, ← p10_natF_add 54 96]
      · show m175_bench_natF 9 * ((4 : F) + 4) +
            (-(m175_bench_natF 12)) * ((3 : F) + 3) = 0
        rw [neg_mul, ← p10_natF_three, ← p10_natF_four, ← p10_natF_add 4 4, ← p10_natF_add 3 3,
            ← p10_natF_mul 9 8, ← p10_natF_mul 12 6, add_neg_cancel]
  have hI_over : I_over = ⟨m175_bench_natF 15, 0⟩ := by
    apply p10_complex_div_eq_of_mul_eq
    · apply p10_normSq_ne_zero_of_re_ne_zero
      show (3 : F) + m175_bench_natF 7 ≠ 0
      rw [← p10_natF_three, ← p10_natF_add 3 7]
      exact p10_natF_ne_zero 9
    · apply ComplexExt.ext
      · show m175_bench_natF 15 * ((3 : F) + m175_bench_natF 7) -
            0 * ((4 : F) + (-(4 : F))) = m175_bench_natF 150
        rw [zero_mul, sub_zero, ← p10_natF_three, ← p10_natF_add 3 7, ← p10_natF_mul 15 10]
      · show m175_bench_natF 15 * ((4 : F) + (-(4 : F))) +
            0 * ((3 : F) + m175_bench_natF 7) = 0
        rw [add_neg_cancel, mul_zero, zero_mul, add_zero]
  have hP_match : P_match = m175_bench_natF 1875 := by
    dsimp [P_match]
    rw [hI_match]
    show ((3 : F) * m175_bench_natF 25 - (-(4 : F)) * 0) * m175_bench_natF 25 -
        ((3 : F) * 0 + (-(4 : F)) * m175_bench_natF 25) * (-(0 : F)) = m175_bench_natF 1875
    rw [mul_zero, sub_zero, neg_zero, mul_zero, sub_zero, ← p10_natF_three,
        ← p10_natF_mul 3 25, ← p10_natF_mul 75 25]
  have hP_same : P_same = m175_bench_natF 675 := by
    dsimp [P_same]
    rw [hI_same]
    show ((3 : F) * m175_bench_natF 9 - 4 * (-(m175_bench_natF 12))) * m175_bench_natF 9 -
        ((3 : F) * (-(m175_bench_natF 12)) + 4 * m175_bench_natF 9) *
          (-(-(m175_bench_natF 12))) = m175_bench_natF 675
    rw [mul_neg 4, p10_sub_neg, mul_neg 3, neg_neg, ← p10_natF_three, ← p10_natF_four,
        ← p10_natF_mul 3 9, ← p10_natF_mul 4 12, ← p10_natF_add 27 48,
        ← p10_natF_mul 3 12, ← p10_natF_mul 4 9, neg_add_cancel, zero_mul, sub_zero,
        ← p10_natF_mul 75 9]
  have hP_over : P_over = m175_bench_natF 1575 := by
    dsimp [P_over]
    rw [hI_over]
    show (m175_bench_natF 7 * m175_bench_natF 15 - (-(4 : F)) * 0) * m175_bench_natF 15 -
        (m175_bench_natF 7 * 0 + (-(4 : F)) * m175_bench_natF 15) * (-(0 : F)) =
        m175_bench_natF 1575
    rw [mul_zero, sub_zero, neg_zero, mul_zero, sub_zero,
        ← p10_natF_mul 7 15, ← p10_natF_mul 105 15]
  refine ⟨hI_match, hI_same, hI_over, hP_match, hP_same, hP_over, ?_, ?_⟩
  · rw [hP_same, hP_match]
    exact p10_natF_lt 675 1199
  · rw [hP_over, hP_match]
    exact p10_natF_lt 1575 299

end M175GaussianRationalBenchWitness

end M175NonOrderedFieldAndComplexExtModule


section M175Wave2StockAndBruneLemmas

private theorem w2_m175_real_parallelogram {F : Type u} [OrderedField F] (a b : F) :
    sq (a + b) + sq (a - b) = 2 * (sq a + sq b) := by
  have hplus : sq (a + b) = sq a + 2 * a * b + sq b := by
    unfold sq
    rw [mul_add, add_mul, add_mul, mul_comm b a]
    have ht : (2 : F) = 1 + 1 := rfl
    rw [ht, add_mul, one_mul, add_mul]
    rw [add_assoc (a * a), ← add_assoc (a * b) (a * b) (b * b), ← add_assoc (a * a)]
  have hminus : sq (a - b) = sq a - 2 * a * b + sq b := by
    unfold sq
    rw [mul_sub, sub_mul, sub_mul, mul_comm b a, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    have ht : (2 : F) = 1 + 1 := rfl
    rw [ht, add_mul, one_mul, add_mul, neg_add]
    rw [add_assoc (a * a), ← add_assoc (-(a * b)) (-(a * b)) (b * b), ← add_assoc (a * a)]
  rw [hplus, hminus]
  calc (sq a + 2 * a * b + sq b) + (sq a - 2 * a * b + sq b)
    _ = ((sq a + 2 * a * b) + (sq a + -(2 * a * b))) + (sq b + sq b) := by
        rw [sub_eq_add_neg, add_add_add_comm]
    _ = ((sq a + sq a) + (2 * a * b + -(2 * a * b))) + (sq b + sq b) := by
        rw [add_add_add_comm (sq a) (2 * a * b) (sq a) (-(2 * a * b))]
    _ = (sq a + sq a) + (sq b + sq b) := by
        rw [add_neg_cancel, add_zero]
    _ = (sq a + sq b) + (sq a + sq b) := by
        rw [add_add_add_comm]
    _ = 2 * (sq a + sq b) := by
        have ht : (2 : F) = 1 + 1 := rfl
        rw [ht, add_mul, one_mul]

/-- Parallelogram identity on `ComplexExt F` (Brune power-wave energy orthogonality). -/
theorem m175_complex_parallelogram_identity {F : Type u} [OrderedField F]
    (z w : ComplexExt F) :
    ComplexExt.normSq (z + w) + ComplexExt.normSq (z - w) =
      2 * (ComplexExt.normSq z + ComplexExt.normSq w) := by
  change (sq (z.re + w.re) + sq (z.im + w.im)) + (sq (z.re - w.re) + sq (z.im - w.im)) =
    2 * ((sq z.re + sq z.im) + (sq w.re + sq w.im))
  rw [add_add_add_comm, w2_m175_real_parallelogram z.re w.re,
      w2_m175_real_parallelogram z.im w.im, ← mul_add, add_add_add_comm]

/-- Zero-division exact numerator identity for the real part of a parallel
    combination `Z1 || Z2 = (Z1 * Z2) / (Z1 + Z2)` of complex impedances. -/
theorem m175_brune_parallel_re_numerator_identity {F : Type u} [OrderedField F]
    (Z1 Z2 : ComplexExt F) :
    ((Z1 * Z2) * ComplexExt.conj (Z1 + Z2)).re =
      Z1.re * ComplexExt.normSq Z2 + Z2.re * ComplexExt.normSq Z1 := by
  change (Z1.re * Z2.re - Z1.im * Z2.im) * (Z1.re + Z2.re) -
         (Z1.re * Z2.im + Z1.im * Z2.re) * (-(Z1.im + Z2.im)) =
         Z1.re * (sq Z2.re + sq Z2.im) + Z2.re * (sq Z1.re + sq Z1.im)
  unfold sq
  rw [sub_eq_add_neg, mul_neg, neg_neg, sub_mul, mul_add, mul_add, mul_add,
      add_mul, add_mul, mul_add, mul_add]
  have h1 : Z1.re * Z2.re * Z1.re = Z2.re * (Z1.re * Z1.re) := by
    rw [mul_comm Z1.re Z2.re, mul_assoc]
  have h2 : Z1.re * Z2.re * Z2.re = Z1.re * (Z2.re * Z2.re) := by
    rw [mul_assoc]
  have h3 : Z1.im * Z2.im * Z1.re = Z1.re * (Z1.im * Z2.im) := by
    rw [mul_comm]
  have h4 : Z1.im * Z2.im * Z2.re = Z2.re * (Z1.im * Z2.im) := by
    rw [mul_comm]
  have h5 : Z1.re * Z2.im * Z1.im = Z1.re * (Z1.im * Z2.im) := by
    rw [mul_assoc, mul_comm Z2.im Z1.im]
  have h6 : Z1.re * Z2.im * Z2.im = Z1.re * (Z2.im * Z2.im) := by
    rw [mul_assoc]
  have h7 : Z1.im * Z2.re * Z1.im = Z2.re * (Z1.im * Z1.im) := by
    rw [mul_comm Z1.im Z2.re, mul_assoc]
  have h8 : Z1.im * Z2.re * Z2.im = Z2.re * (Z1.im * Z2.im) := by
    rw [mul_comm Z1.im Z2.re, mul_assoc]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, sub_eq_add_neg, neg_add]
  let A := Z2.re * (Z1.re * Z1.re)
  let B := Z1.re * (Z2.re * Z2.re)
  let C := Z1.re * (Z1.im * Z2.im)
  let D := Z2.re * (Z1.im * Z2.im)
  let E := Z1.re * (Z2.im * Z2.im)
  let G := Z2.re * (Z1.im * Z1.im)
  calc (A + B) + (-C + -D) + ((C + G) + (E + D))
    _ = ((A + B) + (-C + -D)) + ((C + D) + (E + G)) := by
        congr 1
        rw [add_add_add_comm C G E D, add_comm G D, add_add_add_comm C E D G]
    _ = ((A + B) + (E + G)) + ((-C + -D) + (C + D)) := by
        rw [add_assoc (A + B), add_comm (-C + -D) (C + D + (E + G)),
            add_assoc (C + D) (E + G) (-C + -D),
            add_comm (C + D) ((E + G) + (-C + -D)),
            add_assoc (E + G) (-C + -D) (C + D),
            ← add_assoc (A + B) (E + G)]
    _ = (A + B) + (E + G) := by
        rw [add_add_add_comm (-C) (-D) C D, neg_add_cancel, neg_add_cancel, add_zero, add_zero]
    _ = (B + E) + (A + G) := by
        rw [add_comm A B, add_add_add_comm B A E G]
    _ = Z1.re * (Z2.re * Z2.re + Z2.im * Z2.im) +
        Z2.re * (Z1.re * Z1.re + Z1.im * Z1.im) := by
        rw [← mul_add, ← mul_add]
    _ = _ := by
        rw [mul_add, mul_add]

/-- Parallel combination of two passive complex stock impedances preserves
    passivity in the exact Cayley/Brune numerator. -/
theorem m175_brune_parallel_passive_numerator_nonneg {F : Type u} [OrderedField F]
    (Z1 Z2 : ComplexExt F) (h1 : (0 : F) ≤ Z1.re) (h2 : (0 : F) ≤ Z2.re) :
    (0 : F) ≤ ((Z1 * Z2) * ComplexExt.conj (Z1 + Z2)).re := by
  rw [m175_brune_parallel_re_numerator_identity]
  exact add_nonneg (mul_nonneg h1 (add_nonneg (sq_nonneg Z2.re) (sq_nonneg Z2.im)))
                   (mul_nonneg h2 (add_nonneg (sq_nonneg Z1.re) (sq_nonneg Z1.im)))

/-- Difference of cubes factorization in any `NonOrderedField K`. -/
theorem m175_nonordered_sub_cubes {K : Type u} [NonOrderedField K] (a b : K) :
    a * a * a - b * b * b = (a - b) * (a * a + a * b + b * b) := by
  rw [NonOrderedField.sub_mul, NonOrderedField.mul_add, NonOrderedField.mul_add,
      NonOrderedField.mul_add, NonOrderedField.mul_add]
  have h1 : b * (a * a) = a * (a * b) := by
    rw [NonOrderedField.mul_comm b (a * a), NonOrderedField.mul_assoc]
  have h2 : b * (a * b) = a * (b * b) := by
    rw [NonOrderedField.mul_comm b (a * b), NonOrderedField.mul_assoc,
        NonOrderedField.mul_comm b b]
  rw [h1, h2]
  have ha1 : a * (a * a) = a * a * a := (NonOrderedField.mul_assoc a a a).symm
  have hb1 : b * (b * b) = b * b * b := (NonOrderedField.mul_assoc b b b).symm
  rw [ha1, hb1, NonOrderedField.sub_eq_add_neg, NonOrderedField.sub_eq_add_neg,
      NonOrderedField.neg_add, NonOrderedField.neg_add]
  let A := a * a * a
  let B := a * (a * b)
  let C := a * (b * b)
  let D := b * b * b
  calc A + -D
    _ = (A + -D) + ((B + -B) + (C + -C)) := by
        rw [NonOrderedField.add_neg_cancel, NonOrderedField.add_neg_cancel,
            NonOrderedField.add_zero, NonOrderedField.add_zero]
    _ = (A + (B + C)) + ((-B + -C) + -D) := by
        have hBC : (B + -B) + (C + -C) = (B + C) + (-B + -C) := by
          rw [NonOrderedField.add_assoc B (-B), NonOrderedField.add_comm (-B) (C + -C),
              NonOrderedField.add_assoc C (-C) (-B), ← NonOrderedField.add_assoc B C,
              NonOrderedField.add_comm (-C) (-B)]
        rw [hBC, NonOrderedField.add_assoc A (-D),
            NonOrderedField.add_comm (-D) ((B + C) + (-B + -C)),
            NonOrderedField.add_assoc (B + C) (-B + -C) (-D),
            ← NonOrderedField.add_assoc A (B + C)]
    _ = (A + B + C) + (-B + -C + -D) := by
        rw [← NonOrderedField.add_assoc A B C]

/-- Direct series-RL stock component scattering identity bridging `OrderedField`
    component values `(R, X = ωL)` to the Smith chart power-loss factor `1 - |Γ|²`. -/
theorem m175_series_rl_smith_loss_factor {F : Type u} [OrderedField F]
    (R X Z0 : F) (hZ0 : (0 : F) < Z0) (hR : (0 : F) ≤ R) :
    1 - ComplexExt.normSq (m175_smith_gamma ⟨R, X⟩ Z0) =
      (4 * Z0 * R) / (sq (R + Z0) + sq X) := by
  have hd : (⟨R, X⟩ : ComplexExt F) + ComplexExt.ofReal Z0 ≠ ComplexExt.zero :=
    (m175_smith_denom_pos_and_ne_zero_of_passive ⟨R, X⟩ Z0 hZ0 hR).2.2
  have hm := m175_smith_one_sub_normSq_gamma_master_identity ⟨R, X⟩ Z0 hd
  have hden : ComplexExt.normSq (⟨R, X⟩ + ComplexExt.ofReal Z0) = sq (R + Z0) + sq X := by
    change sq (R + Z0) + sq (X + 0) = sq (R + Z0) + sq X
    rw [add_zero]
  rw [hm, hden]

end M175Wave2StockAndBruneLemmas

end AxiomaticCircuits

-- ============================================================================
-- MODULE 175 ZERO-AXIOM KERNEL AUDIT (`#print axioms` ON EVERY PUBLIC THEOREM)
-- ============================================================================
#print axioms AxiomaticCircuits.ComplexExt.ext
#print axioms AxiomaticCircuits.NonOrderedField.sub_eq_add_neg
#print axioms AxiomaticCircuits.NonOrderedField.div_eq_mul_inv
#print axioms AxiomaticCircuits.NonOrderedField.mul_add
#print axioms AxiomaticCircuits.NonOrderedField.add_mul
#print axioms AxiomaticCircuits.NonOrderedField.add_left_cancel
#print axioms AxiomaticCircuits.NonOrderedField.add_right_cancel
#print axioms AxiomaticCircuits.NonOrderedField.eq_neg_of_add_eq_zero
#print axioms AxiomaticCircuits.NonOrderedField.neg_zero
#print axioms AxiomaticCircuits.NonOrderedField.neg_neg
#print axioms AxiomaticCircuits.NonOrderedField.eq_zero_of_neg_eq_zero
#print axioms AxiomaticCircuits.NonOrderedField.sub_zero
#print axioms AxiomaticCircuits.NonOrderedField.zero_sub
#print axioms AxiomaticCircuits.NonOrderedField.sub_self
#print axioms AxiomaticCircuits.NonOrderedField.sub_eq_zero_iff
#print axioms AxiomaticCircuits.NonOrderedField.add_add_add_comm
#print axioms AxiomaticCircuits.NonOrderedField.neg_add
#print axioms AxiomaticCircuits.NonOrderedField.neg_sub
#print axioms AxiomaticCircuits.NonOrderedField.sub_add_sub_comm
#print axioms AxiomaticCircuits.NonOrderedField.sub_add_cancel
#print axioms AxiomaticCircuits.NonOrderedField.add_sub_cancel
#print axioms AxiomaticCircuits.NonOrderedField.sub_add_sub_cancel
#print axioms AxiomaticCircuits.NonOrderedField.mul_zero
#print axioms AxiomaticCircuits.NonOrderedField.zero_mul
#print axioms AxiomaticCircuits.NonOrderedField.mul_neg
#print axioms AxiomaticCircuits.NonOrderedField.neg_mul
#print axioms AxiomaticCircuits.NonOrderedField.neg_mul_neg
#print axioms AxiomaticCircuits.NonOrderedField.mul_sub
#print axioms AxiomaticCircuits.NonOrderedField.sub_mul
#print axioms AxiomaticCircuits.NonOrderedField.mul_mul_mul_comm
#print axioms AxiomaticCircuits.NonOrderedField.sq_neg
#print axioms AxiomaticCircuits.NonOrderedField.bilinear_four_term_identity
#print axioms AxiomaticCircuits.NonOrderedField.sq_sub_sq
#print axioms AxiomaticCircuits.NonOrderedField.add_sq
#print axioms AxiomaticCircuits.NonOrderedField.sub_sq
#print axioms AxiomaticCircuits.NonOrderedField.mul_ite_zero
#print axioms AxiomaticCircuits.NonOrderedField.one_ne_zero
#print axioms AxiomaticCircuits.NonOrderedField.mul_ne_zero
#print axioms AxiomaticCircuits.NonOrderedField.eq_of_mul_left_cancel
#print axioms AxiomaticCircuits.NonOrderedField.eq_of_mul_right_cancel
#print axioms AxiomaticCircuits.NonOrderedField.eq_zero_of_mul_eq_zero_left
#print axioms AxiomaticCircuits.NonOrderedField.eq_zero_of_mul_eq_zero_right
#print axioms AxiomaticCircuits.NonOrderedField.eq_inv_of_mul_eq_one
#print axioms AxiomaticCircuits.NonOrderedField.inv_one
#print axioms AxiomaticCircuits.NonOrderedField.inv_ne_zero
#print axioms AxiomaticCircuits.NonOrderedField.inv_inv
#print axioms AxiomaticCircuits.NonOrderedField.inv_neg
#print axioms AxiomaticCircuits.NonOrderedField.inv_mul_distrib
#print axioms AxiomaticCircuits.NonOrderedField.mul_div_cancel_left
#print axioms AxiomaticCircuits.NonOrderedField.div_mul_cancel
#print axioms AxiomaticCircuits.NonOrderedField.mul_div_cancel_right
#print axioms AxiomaticCircuits.NonOrderedField.div_self
#print axioms AxiomaticCircuits.NonOrderedField.zero_div
#print axioms AxiomaticCircuits.NonOrderedField.div_one
#print axioms AxiomaticCircuits.NonOrderedField.eq_div_iff_mul_eq
#print axioms AxiomaticCircuits.NonOrderedField.div_eq_div_iff
#print axioms AxiomaticCircuits.NonOrderedField.div_add_div_same
#print axioms AxiomaticCircuits.NonOrderedField.div_sub_div_same
#print axioms AxiomaticCircuits.NonOrderedField.div_add_div
#print axioms AxiomaticCircuits.NonOrderedField.div_sub_div
#print axioms AxiomaticCircuits.NonOrderedField.div_mul_div
#print axioms AxiomaticCircuits.NonOrderedField.div_div
#print axioms AxiomaticCircuits.NonOrderedField.inv_div
#print axioms AxiomaticCircuits.NonOrderedField.det2x2_mul
#print axioms AxiomaticCircuits.NonOrderedField.cramer_2x2_solution_satisfies
#print axioms AxiomaticCircuits.NonOrderedField.cramer_2x2_unique
#print axioms AxiomaticCircuits.NonOrderedField.mobius_compose_numerator_denominator
#print axioms AxiomaticCircuits.m175_nof_finSum_congr
#print axioms AxiomaticCircuits.m175_nof_finSum_zero
#print axioms AxiomaticCircuits.m175_nof_finSum_add
#print axioms AxiomaticCircuits.m175_nof_finSum_neg
#print axioms AxiomaticCircuits.m175_nof_finSum_sub
#print axioms AxiomaticCircuits.m175_nof_mul_finSum
#print axioms AxiomaticCircuits.m175_nof_finSum_mul
#print axioms AxiomaticCircuits.m175_nof_finSum_comm
#print axioms AxiomaticCircuits.m175_nof_finSum_ite_eq
#print axioms AxiomaticCircuits.m175_nof_dot_comm
#print axioms AxiomaticCircuits.m175_nof_dot_add_left
#print axioms AxiomaticCircuits.m175_nof_dot_add_right
#print axioms AxiomaticCircuits.m175_nof_dot_sub_left
#print axioms AxiomaticCircuits.m175_nof_dot_zero_right
#print axioms AxiomaticCircuits.m175_nof_divergence_add
#print axioms AxiomaticCircuits.m175_nof_coboundary_const_zero
#print axioms AxiomaticCircuits.m175_nof_finSum_divergence_zero
#print axioms AxiomaticCircuits.m175_nof_emergent_global_charge_conservation
#print axioms AxiomaticCircuits.m175_nof_emergent_kcl
#print axioms AxiomaticCircuits.m175_nof_discrete_green_gauss
#print axioms AxiomaticCircuits.m175_nof_emergent_faraday_tellegen
#print axioms AxiomaticCircuits.m175_nof_emergent_faraday_loop_law
#print axioms AxiomaticCircuits.m175_nof_pure_kvl_tellegen_orthogonality
#print axioms AxiomaticCircuits.m175_nof_finSum_eq_ordered_finSum
#print axioms AxiomaticCircuits.m175_nof_dot_eq_ordered_dot
#print axioms AxiomaticCircuits.m175_nof_divergence_eq_ordered_divergence
#print axioms AxiomaticCircuits.m175_nof_coboundary_eq_ordered_coboundary
#print axioms AxiomaticCircuits.ComplexExt.re_add
#print axioms AxiomaticCircuits.ComplexExt.im_add
#print axioms AxiomaticCircuits.ComplexExt.re_neg
#print axioms AxiomaticCircuits.ComplexExt.im_neg
#print axioms AxiomaticCircuits.ComplexExt.re_sub
#print axioms AxiomaticCircuits.ComplexExt.im_sub
#print axioms AxiomaticCircuits.ComplexExt.re_mul
#print axioms AxiomaticCircuits.ComplexExt.im_mul
#print axioms AxiomaticCircuits.ComplexExt.re_smul
#print axioms AxiomaticCircuits.ComplexExt.im_smul
#print axioms AxiomaticCircuits.ComplexExt.sub_def
#print axioms AxiomaticCircuits.ComplexExt.add_assoc
#print axioms AxiomaticCircuits.ComplexExt.add_comm
#print axioms AxiomaticCircuits.ComplexExt.zero_add
#print axioms AxiomaticCircuits.ComplexExt.add_zero
#print axioms AxiomaticCircuits.ComplexExt.neg_add_cancel
#print axioms AxiomaticCircuits.ComplexExt.add_neg_cancel
#print axioms AxiomaticCircuits.ComplexExt.mul_assoc
#print axioms AxiomaticCircuits.ComplexExt.mul_comm
#print axioms AxiomaticCircuits.ComplexExt.one_mul
#print axioms AxiomaticCircuits.ComplexExt.mul_one
#print axioms AxiomaticCircuits.ComplexExt.left_distrib
#print axioms AxiomaticCircuits.ComplexExt.right_distrib
#print axioms AxiomaticCircuits.ComplexExt.zero_ne_one
#print axioms AxiomaticCircuits.ComplexExt.neg_zero
#print axioms AxiomaticCircuits.ComplexExt.neg_neg
#print axioms AxiomaticCircuits.ComplexExt.mul_zero
#print axioms AxiomaticCircuits.ComplexExt.zero_mul
#print axioms AxiomaticCircuits.ComplexExt.mul_neg
#print axioms AxiomaticCircuits.ComplexExt.neg_mul
#print axioms AxiomaticCircuits.ComplexExt.sub_self
#print axioms AxiomaticCircuits.ComplexExt.I_mul_I
#print axioms AxiomaticCircuits.ComplexExt.I_mul_I_add_one
#print axioms AxiomaticCircuits.ComplexExt.I_pow_three
#print axioms AxiomaticCircuits.ComplexExt.I_pow_four
#print axioms AxiomaticCircuits.ComplexExt.decomp_re_im
#print axioms AxiomaticCircuits.ComplexExt.ofReal_zero
#print axioms AxiomaticCircuits.ComplexExt.ofReal_one
#print axioms AxiomaticCircuits.ComplexExt.ofReal_add
#print axioms AxiomaticCircuits.ComplexExt.ofReal_neg
#print axioms AxiomaticCircuits.ComplexExt.ofReal_sub
#print axioms AxiomaticCircuits.ComplexExt.ofReal_mul
#print axioms AxiomaticCircuits.ComplexExt.ofReal_inj
#print axioms AxiomaticCircuits.ComplexExt.conj_zero
#print axioms AxiomaticCircuits.ComplexExt.conj_one
#print axioms AxiomaticCircuits.ComplexExt.conj_I
#print axioms AxiomaticCircuits.ComplexExt.conj_ofReal
#print axioms AxiomaticCircuits.ComplexExt.conj_conj
#print axioms AxiomaticCircuits.ComplexExt.conj_add
#print axioms AxiomaticCircuits.ComplexExt.conj_neg
#print axioms AxiomaticCircuits.ComplexExt.conj_sub
#print axioms AxiomaticCircuits.ComplexExt.conj_mul
#print axioms AxiomaticCircuits.ComplexExt.add_conj
#print axioms AxiomaticCircuits.ComplexExt.sub_conj
#print axioms AxiomaticCircuits.ComplexExt.normSq_zero
#print axioms AxiomaticCircuits.ComplexExt.normSq_one
#print axioms AxiomaticCircuits.ComplexExt.normSq_I
#print axioms AxiomaticCircuits.ComplexExt.normSq_ofReal
#print axioms AxiomaticCircuits.ComplexExt.normSq_conj
#print axioms AxiomaticCircuits.ComplexExt.normSq_neg
#print axioms AxiomaticCircuits.ComplexExt.normSq_nonneg
#print axioms AxiomaticCircuits.ComplexExt.normSq_pos_of_ne_zero
#print axioms AxiomaticCircuits.ComplexExt.normSq_ne_zero_of_ne_zero
#print axioms AxiomaticCircuits.ComplexExt.normSq_eq_zero_iff
#print axioms AxiomaticCircuits.ComplexExt.mul_conj_eq_ofReal_normSq
#print axioms AxiomaticCircuits.ComplexExt.conj_mul_eq_ofReal_normSq
#print axioms AxiomaticCircuits.ComplexExt.normSq_mul
#print axioms AxiomaticCircuits.ComplexExt.div_def
#print axioms AxiomaticCircuits.ComplexExt.inv_eq_conj_smul_inv_normSq
#print axioms AxiomaticCircuits.ComplexExt.mul_inv_cancel
#print axioms AxiomaticCircuits.ComplexExt.inv_mul_cancel
#print axioms AxiomaticCircuits.ComplexExt.inv_zero
#print axioms AxiomaticCircuits.ComplexExt.inv_one
#print axioms AxiomaticCircuits.ComplexExt.inv_I
#print axioms AxiomaticCircuits.ComplexExt.inv_ofReal
#print axioms AxiomaticCircuits.ComplexExt.conj_inv
#print axioms AxiomaticCircuits.ComplexExt.normSq_inv
#print axioms AxiomaticCircuits.ComplexExt.inv_ne_zero
#print axioms AxiomaticCircuits.ComplexExt.inv_inv
#print axioms AxiomaticCircuits.ComplexExt.inv_neg
#print axioms AxiomaticCircuits.ComplexExt.inv_mul_distrib
#print axioms AxiomaticCircuits.ComplexExt.div_self
#print axioms AxiomaticCircuits.ComplexExt.div_one
#print axioms AxiomaticCircuits.ComplexExt.zero_div
#print axioms AxiomaticCircuits.ComplexExt.mul_div_cancel_left
#print axioms AxiomaticCircuits.ComplexExt.div_mul_cancel
#print axioms AxiomaticCircuits.ComplexExt.mul_div_cancel_right
#print axioms AxiomaticCircuits.m175_order_no_sum_of_squares_eq_neg_one_in_ordered_field
#print axioms AxiomaticCircuits.m175_order_two_squares_sum_ne_neg_one_in_ordered_field
#print axioms AxiomaticCircuits.m175_order_complex_ext_no_pointwise_compatible_ordered_field
#print axioms AxiomaticCircuits.m175_order_complex_ext_no_compatible_ordered_field
#print axioms AxiomaticCircuits.m175_rlc_quad_underdamped_no_real_pole
#print axioms AxiomaticCircuits.m175_rlc_quad_complex_poly_def
#print axioms AxiomaticCircuits.m175_rlc_quad_negative_discriminant_and_no_embedded_real_root
#print axioms AxiomaticCircuits.m175_rlc_quad_vieta_sum_product_and_pole_separation
#print axioms AxiomaticCircuits.m175_rlc_quad_conjugate_poles_factorization
#print axioms AxiomaticCircuits.m175_rlc_quad_both_conjugate_poles_are_exact_roots
#print axioms AxiomaticCircuits.m175_rlc_quad_resolvent_partial_fraction_decomposition
#print axioms AxiomaticCircuits.m175_rlc_quad_resolvent_exact_inverse_partial_fractions
#print axioms AxiomaticCircuits.m175_rlc_quad_quality_factor_pole_angle_invariant
#print axioms AxiomaticCircuits.m175_phasor_finSumC_re_im
#print axioms AxiomaticCircuits.m175_phasor_finSumC_conj
#print axioms AxiomaticCircuits.m175_phasor_finSumC_add_sub
#print axioms AxiomaticCircuits.m175_phasor_finSumC_comm
#print axioms AxiomaticCircuits.m175_phasor_divergenceC_coboundaryC_re_im
#print axioms AxiomaticCircuits.m175_phasor_global_charge_conservationC
#print axioms AxiomaticCircuits.m175_phasor_conj_commutes_with_divergenceC
#print axioms AxiomaticCircuits.m175_phasor_kcl_conj_invariance
#print axioms AxiomaticCircuits.m175_phasor_hermitian_dot_conj_symm
#print axioms AxiomaticCircuits.m175_phasor_hermitian_green_gauss
#print axioms AxiomaticCircuits.m175_phasor_sesquilinear_tellegen_orthogonality
#print axioms AxiomaticCircuits.m175_phasor_faraday_emf_tellegen
#print axioms AxiomaticCircuits.m175_phasor_apparent_power_normSq_multiplicative
#print axioms AxiomaticCircuits.m175_phasor_admittance_branch_complex_power
#print axioms AxiomaticCircuits.m175_phasor_impedance_branch_complex_power
#print axioms AxiomaticCircuits.m175_phasor_complex_poynting_network_balance
#print axioms AxiomaticCircuits.m175_phasor_impedance_poynting_network_balance
#print axioms AxiomaticCircuits.m175_phasor_undriven_passive_conductive_extinction
#print axioms AxiomaticCircuits.m175_phasor_two_state_quasi_power_reciprocity
#print axioms AxiomaticCircuits.m175_imm_conductance_susceptance_from_impedance
#print axioms AxiomaticCircuits.m175_imm_inv_involutive_and_normSq_reciprocal
#print axioms AxiomaticCircuits.m175_imm_strict_positive_real_inversion_iff
#print axioms AxiomaticCircuits.m175_imm_nonneg_real_passivity_inversion_iff
#print axioms AxiomaticCircuits.m175_imm_reactance_susceptance_opposite_sign_iff
#print axioms AxiomaticCircuits.m175_imm_parallel_sum_preserve_strict_passivity
#print axioms AxiomaticCircuits.m175_imm_parallel_product_over_sum_identity
#print axioms AxiomaticCircuits.m175_imm_series_rlc_resonance_pure_real_iff
#print axioms AxiomaticCircuits.m175_imm_parallel_rlc_tank_antiresonance_iff
#print axioms AxiomaticCircuits.m175_imm_rl_rc_constant_resistance_zobel_twin
#print axioms AxiomaticCircuits.m175_imm_zobel_rl_rc_matched_all_frequency_network
#print axioms AxiomaticCircuits.m175_imm_boucherot_lcl_complex_gyrator
#print axioms AxiomaticCircuits.m175_imm_boucherot_lcl_witness_and_passivity
#print axioms AxiomaticCircuits.m175_smith_denom_pos_and_ne_zero_of_passive
#print axioms AxiomaticCircuits.m175_smith_normSq_diff_identity
#print axioms AxiomaticCircuits.m175_smith_normSq_gamma_eq_quotient
#print axioms AxiomaticCircuits.m175_smith_one_sub_normSq_gamma_master_identity
#print axioms AxiomaticCircuits.m175_smith_passivity_unitarity_amplification_trichotomy_iff
#print axioms AxiomaticCircuits.m175_smith_matched_open_short_reactance_special_cases
#print axioms AxiomaticCircuits.m175_smith_conjugate_symmetry_and_admittance_negation
#print axioms AxiomaticCircuits.m175_smith_inverse_cayley_reconstruction
#print axioms AxiomaticCircuits.m175_smith_inverse_cayley_roundtrip_and_resistance_reactance
#print axioms AxiomaticCircuits.m175_smith_travelling_wave_scattering_and_power_balance
#print axioms AxiomaticCircuits.m175_bench_gaussian_pythagorean_inverses
#print axioms AxiomaticCircuits.m175_bench_50ohm_rf_smith_chart_five_regimes
#print axioms AxiomaticCircuits.m175_bench_underdamped_rlc_complex_poles_witness
#print axioms AxiomaticCircuits.m175_bench_zobel_and_boucherot_ac_witness
#print axioms AxiomaticCircuits.m175_bench_three_branch_complex_phasor_tellegen_poynting_master_witness
#print axioms AxiomaticCircuits.m175_bench_conjugate_impedance_max_power_transfer_witness
#print axioms AxiomaticCircuits.m175_complex_parallelogram_identity
#print axioms AxiomaticCircuits.m175_brune_parallel_re_numerator_identity
#print axioms AxiomaticCircuits.m175_brune_parallel_passive_numerator_nonneg
#print axioms AxiomaticCircuits.m175_nonordered_sub_cubes
#print axioms AxiomaticCircuits.m175_series_rl_smith_loss_factor
