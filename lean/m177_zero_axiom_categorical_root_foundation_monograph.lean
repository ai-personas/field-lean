set_option autoImplicit false

namespace AxiomaticCircuits

universe u v w u1 v1 w1 u2 v2 w2

/-! ## Standalone Spine Excerpt (Modules 1, 2, 4, 175 & 176 Core)
    Self-contained zero-axiom foundation so `m177_zero_axiom_categorical_root_foundation_monograph.lean`
    compiles directly under `lean -DwarningAsError=true` in stock Lean 4.15.0 (`Init`-only) with zero imports. -/

class OrderedField (F : Type u) extends
    Add F, Sub F, Neg F, Mul F, Div F, LT F, LE F where
  zero : F
  one : F
  inv : F → F
  sub_def : ∀ a b : F, a - b = a + (-b)
  div_def : ∀ a b : F, a / b = a * inv b
  le_def : ∀ a b : F, (a ≤ b) ↔ (a < b ∨ a = b)
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, zero + a = a
  add_zero : ∀ a : F, a + zero = a
  neg_add_cancel : ∀ a : F, (-a) + a = zero
  add_neg_cancel : ∀ a : F, a + (-a) = zero
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, one * a = a
  mul_one : ∀ a : F, a * one = a
  mul_inv_cancel : ∀ {a : F}, a ≠ zero → a * inv a = one
  inv_mul_cancel : ∀ {a : F}, a ≠ zero → inv a * a = one
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : F, (a + b) * c = a * c + b * c
  zero_lt_one : zero < one
  lt_irrefl : ∀ a : F, ¬ (a < a)
  lt_trans : ∀ {a b c : F}, a < b → b < c → a < c
  lt_trichotomy : ∀ a b : F, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ {a b : F}, a < b → ∀ c : F, c + a < c + b
  mul_pos : ∀ {a b : F}, zero < a → zero < b → zero < a * b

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

theorem eq_neg_of_add_eq_zero {a b : F} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg_cancel a]

theorem neg_zero : -(0 : F) = 0 :=
  (eq_neg_of_add_eq_zero (zero_add 0)).symm

theorem neg_neg (a : F) : -(-a) = a :=
  (eq_neg_of_add_eq_zero (neg_add_cancel a)).symm

theorem sub_zero (a : F) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem sub_self (a : F) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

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

theorem sub_add_sub_comm (a b c d : F) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [sub_eq_add_neg a b, sub_eq_add_neg c d, add_add_add_comm, ← neg_add, ← sub_eq_add_neg]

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

end FieldAlgebra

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

def dot {F : Type u} [OrderedField F] {n : Nat} (x y : Fin n → F) : F :=
  finSum n (fun k => x k * y k)

structure CircuitGraph (V E : Nat) where
  src : Fin E → Fin V
  dst : Fin E → Fin V

class NonOrderedField (K : Type u) extends
    Add K, Sub K, Neg K, Mul K, Div K where
  zero : K
  one : K
  inv : K → K
  zero_ne_one : zero ≠ one
  sub_def : ∀ a b : K, a - b = a + (-b)
  div_def : ∀ a b : K, a / b = a * inv b
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, zero + a = a
  add_zero : ∀ a : K, a + zero = a
  neg_add_cancel : ∀ a : K, (-a) + a = zero
  add_neg_cancel : ∀ a : K, a + (-a) = zero
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, one * a = a
  mul_one : ∀ a : K, a * one = a
  mul_inv_cancel : ∀ {a : K}, a ≠ zero → a * inv a = one
  inv_mul_cancel : ∀ {a : K}, a ≠ zero → inv a * a = one
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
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

instance (priority := 80) OrderedField.toNonOrderedField {F : Type u} [OrderedField F] :
    NonOrderedField F where
  toAdd := inferInstance
  toSub := inferInstance
  toNeg := inferInstance
  toMul := inferInstance
  toDiv := inferInstance
  zero := OrderedField.zero
  one := OrderedField.one
  inv := OrderedField.inv
  zero_ne_one := fun h => ne_of_gt OrderedField.zero_lt_one h.symm
  sub_def := OrderedField.sub_def
  div_def := OrderedField.div_def
  add_assoc := OrderedField.add_assoc
  add_comm := OrderedField.add_comm
  zero_add := OrderedField.zero_add
  add_zero := OrderedField.add_zero
  neg_add_cancel := OrderedField.neg_add_cancel
  add_neg_cancel := OrderedField.add_neg_cancel
  mul_assoc := OrderedField.mul_assoc
  mul_comm := OrderedField.mul_comm
  one_mul := OrderedField.one_mul
  mul_one := OrderedField.mul_one
  mul_inv_cancel := OrderedField.mul_inv_cancel
  inv_mul_cancel := OrderedField.inv_mul_cancel
  left_distrib := OrderedField.left_distrib
  right_distrib := OrderedField.right_distrib

namespace NonOrderedField

def sq {K : Type u} [NonOrderedField K] (x : K) : K := x * x

variable {K : Type u} [NonOrderedField K]

theorem sub_eq_add_neg (a b : K) : a - b = a + (-b) := NonOrderedField.sub_def a b

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c :=
  calc b
    _ = zero + b := (zero_add b).symm
    _ = ((-a) + a) + b := by rw [neg_add_cancel a]
    _ = (-a) + (a + b) := add_assoc (-a) a b
    _ = (-a) + (a + c) := by rw [h]
    _ = ((-a) + a) + c := (add_assoc (-a) a c).symm
    _ = zero + c := by rw [neg_add_cancel a]
    _ = c := zero_add c

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (a := c)
  rw [add_comm c a, h, add_comm b c]

theorem eq_neg_of_add_eq_zero {a b : K} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  have h0 : a + (-a) = 0 := add_neg_cancel a
  rw [h, h0]

theorem sub_self (a : K) : a - a = 0 := by
  have hc : a + (-a) = 0 := add_neg_cancel a
  rw [sub_eq_add_neg, hc]

theorem sub_eq_zero_iff {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    apply add_right_cancel (c := -b)
    have hc : b + (-b) = 0 := add_neg_cancel b
    rw [← sub_eq_add_neg, h, hc]
  · intro h
    rw [h, sub_self]

theorem add_add_add_comm (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d)
    _ = a + (b + (c + d)) := add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [add_comm b c]
    _ = a + (c + (b + d)) := by rw [add_assoc c b d]
    _ = (a + c) + (b + d) := (add_assoc a c (b + d)).symm

theorem mul_zero (a : K) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  have hz0 : (0 : K) + 0 = 0 := zero_add 0
  have hza : a * 0 + 0 = a * 0 := add_zero (a * 0)
  calc a * 0 + a * 0
    _ = a * (0 + 0) := (left_distrib a 0 0).symm
    _ = a * 0 := by rw [hz0]
    _ = a * 0 + 0 := hza.symm

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply eq_neg_of_add_eq_zero
  have hc : b + (-b) = 0 := add_neg_cancel b
  rw [← left_distrib, hc, mul_zero]

theorem mul_mul_mul_comm (a b c d : K) : (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d)
    _ = a * (b * (c * d)) := mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [← mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [mul_comm b c]
    _ = a * (c * (b * d)) := by rw [mul_assoc c b d]
    _ = (a * c) * (b * d) := (mul_assoc a c (b * d)).symm

theorem bilinear_four_term_identity (a b c d : K) :
    (a + b) * (c + d) = a * c + a * d + b * c + b * d :=
  calc (a + b) * (c + d)
    _ = a * (c + d) + b * (c + d) := right_distrib a b (c + d)
    _ = (a * c + a * d) + (b * c + b * d) := by rw [left_distrib a c d, left_distrib b c d]
    _ = ((a * c + a * d) + b * c) + b * d := (add_assoc (a * c + a * d) (b * c) (b * d)).symm

theorem mul_ite_zero (p : Prop) [inst : Decidable p] (c x : K) :
    c * (if p then x else 0) = if p then c * x else 0 := by
  cases inst with
  | isFalse _ => exact mul_zero c
  | isTrue _ => rfl

theorem one_ne_zero : (1 : K) ≠ 0 :=
  fun h => NonOrderedField.zero_ne_one h.symm

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  apply hb
  have h1 : (1 : K) * b = b := one_mul b
  have hinv : inv a * a = 1 := inv_mul_cancel ha
  calc b
    _ = 1 * b := h1.symm
    _ = (inv a * a) * b := by rw [hinv]
    _ = inv a * (a * b) := mul_assoc (inv a) a b
    _ = inv a * 0 := by rw [hab]
    _ = 0 := mul_zero (inv a)

theorem eq_of_mul_left_cancel {k a b : K} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  have h1a : (1 : K) * a = a := one_mul a
  have h1b : (1 : K) * b = b := one_mul b
  have hinv : inv k * k = 1 := inv_mul_cancel hk
  calc a
    _ = 1 * a := h1a.symm
    _ = (inv k * k) * a := by rw [hinv]
    _ = inv k * (k * a) := mul_assoc (inv k) k a
    _ = inv k * (k * b) := by rw [h]
    _ = (inv k * k) * b := (mul_assoc (inv k) k b).symm
    _ = 1 * b := by rw [hinv]
    _ = b := h1b

theorem eq_inv_of_mul_eq_one {a b : K} (h : a * b = 1) : b = inv a := by
  have ha : a ≠ 0 := by
    intro ha0
    have h01 : (0 : K) = 1 := by
      calc (0 : K)
        _ = 0 * b := (zero_mul b).symm
        _ = a * b := by rw [ha0]
        _ = 1 := h
    exact NonOrderedField.zero_ne_one h01
  have h1b : (1 : K) * b = b := one_mul b
  have hinv : inv a * a = 1 := inv_mul_cancel ha
  have hm1 : inv a * 1 = inv a := mul_one (inv a)
  calc b
    _ = 1 * b := h1b.symm
    _ = (inv a * a) * b := by rw [hinv]
    _ = inv a * (a * b) := mul_assoc (inv a) a b
    _ = inv a * 1 := by rw [h]
    _ = inv a := hm1

theorem mul_div_cancel_left {a : K} (b : K) (ha : a ≠ 0) : a * (b / a) = b := by
  have hinv : a * inv a = 1 := mul_inv_cancel ha
  have h1b : (1 : K) * b = b := one_mul b
  rw [NonOrderedField.div_def, mul_comm b (inv a), ← mul_assoc, hinv, h1b]

theorem mul_div_cancel_right (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  have hinv : b * inv b = 1 := mul_inv_cancel hb
  have ha1 : a * 1 = a := mul_one a
  rw [NonOrderedField.div_def, mul_assoc, hinv, ha1]

theorem eq_div_iff_mul_eq {a b c : K} (hb : b ≠ 0) : a = c / b ↔ b * a = c := by
  constructor
  · intro h
    rw [h]
    exact mul_div_cancel_left c hb
  · intro h
    calc a
      _ = (b * a) / b := by rw [mul_comm b a, mul_div_cancel_right a hb]
      _ = c / b := by rw [h]

end NonOrderedField

structure ComplexExt (F : Type u) where
  re : F
  im : F

namespace ComplexExt

def zero {F : Type u} [OrderedField F] : ComplexExt F := ⟨0, 0⟩
def one {F : Type u} [OrderedField F] : ComplexExt F := ⟨1, 0⟩
def I {F : Type u} [OrderedField F] : ComplexExt F := ⟨0, 1⟩
def ofReal {F : Type u} [OrderedField F] (x : F) : ComplexExt F := ⟨x, 0⟩
def conj {F : Type u} [OrderedField F] (z : ComplexExt F) : ComplexExt F := ⟨z.re, -z.im⟩
def normSq {F : Type u} [OrderedField F] (z : ComplexExt F) : F := sq z.re + sq z.im
def add {F : Type u} [OrderedField F] (z w : ComplexExt F) : ComplexExt F := ⟨z.re + w.re, z.im + w.im⟩
def neg {F : Type u} [OrderedField F] (z : ComplexExt F) : ComplexExt F := ⟨-z.re, -z.im⟩
def sub {F : Type u} [OrderedField F] (z w : ComplexExt F) : ComplexExt F := ⟨z.re - w.re, z.im - w.im⟩
def mul {F : Type u} [OrderedField F] (z w : ComplexExt F) : ComplexExt F :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def inv {F : Type u} [OrderedField F] (z : ComplexExt F) : ComplexExt F :=
  ⟨z.re / normSq z, (-z.im) / normSq z⟩
def div {F : Type u} [OrderedField F] (z w : ComplexExt F) : ComplexExt F := mul z (inv w)

instance {F : Type u} [OrderedField F] : Add (ComplexExt F) := ⟨add⟩
instance {F : Type u} [OrderedField F] : Neg (ComplexExt F) := ⟨neg⟩
instance {F : Type u} [OrderedField F] : Sub (ComplexExt F) := ⟨sub⟩
instance {F : Type u} [OrderedField F] : Mul (ComplexExt F) := ⟨mul⟩
instance {F : Type u} [OrderedField F] : Div (ComplexExt F) := ⟨div⟩

theorem ext {F : Type u} {z w : ComplexExt F} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z
  cases w
  dsimp at hre him
  rw [hre, him]

section ComplexLaws
variable {F : Type u} [OrderedField F]

theorem decomp_re_im (z : ComplexExt F) : ofReal z.re + ofReal z.im * I = z := by
  apply ext
  · show z.re + (z.im * (0 : F) - (0 : F) * 1) = z.re
    rw [_root_.AxiomaticCircuits.mul_zero, _root_.AxiomaticCircuits.zero_mul,
        _root_.AxiomaticCircuits.sub_self, _root_.AxiomaticCircuits.add_zero]
  · show (0 : F) + (z.im * (1 : F) + (0 : F) * 0) = z.im
    rw [_root_.AxiomaticCircuits.mul_one, _root_.AxiomaticCircuits.mul_zero,
        _root_.AxiomaticCircuits.add_zero, _root_.AxiomaticCircuits.zero_add]

theorem ofReal_add (x y : F) : ofReal (x + y) = ofReal x + ofReal y :=
  ext rfl (_root_.AxiomaticCircuits.add_zero (0 : F)).symm

theorem ofReal_mul (x y : F) : ofReal (x * y) = ofReal x * ofReal y := by
  apply ext
  · show x * y = x * y - (0 : F) * 0
    rw [_root_.AxiomaticCircuits.mul_zero, _root_.AxiomaticCircuits.sub_zero]
  · show (0 : F) = x * 0 + (0 : F) * y
    rw [_root_.AxiomaticCircuits.mul_zero, _root_.AxiomaticCircuits.zero_mul,
        _root_.AxiomaticCircuits.add_zero]

theorem conj_zero : conj (zero : ComplexExt F) = zero :=
  ext rfl _root_.AxiomaticCircuits.neg_zero

theorem conj_one : conj (one : ComplexExt F) = one :=
  ext rfl _root_.AxiomaticCircuits.neg_zero

theorem conj_conj (z : ComplexExt F) : conj (conj z) = z :=
  ext rfl (_root_.AxiomaticCircuits.neg_neg z.im)

theorem conj_add (z w : ComplexExt F) : conj (z + w) = conj z + conj w :=
  ext rfl (_root_.AxiomaticCircuits.neg_add z.im w.im)

theorem conj_mul (z w : ComplexExt F) : conj (z * w) = conj z * conj w := by
  apply ext
  · show z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [_root_.AxiomaticCircuits.neg_mul_neg]
  · show -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [_root_.AxiomaticCircuits.neg_add, _root_.AxiomaticCircuits.mul_neg,
        _root_.AxiomaticCircuits.neg_mul]

private theorem c_zero_ne_one : (zero : ComplexExt F) ≠ one := by
  intro h
  exact _root_.AxiomaticCircuits.ne_of_gt OrderedField.zero_lt_one (congrArg ComplexExt.re h).symm

private theorem c_normSq_pos {z : ComplexExt F} (hz : z ≠ zero) : (0 : F) < normSq z := by
  cases OrderedField.lt_trichotomy z.re 0 with
  | inl hlt =>
    have hne : z.re ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
    exact _root_.AxiomaticCircuits.add_pos_of_pos_of_nonneg
      (_root_.AxiomaticCircuits.sq_pos_of_ne_zero hne)
      (_root_.AxiomaticCircuits.sq_nonneg z.im)
  | inr hrest =>
    cases hrest with
    | inl hre0 =>
      cases OrderedField.lt_trichotomy z.im 0 with
      | inl him_lt =>
        have hne : z.im ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ him_lt)
        exact _root_.AxiomaticCircuits.add_pos_of_nonneg_of_pos
          (_root_.AxiomaticCircuits.sq_nonneg z.re)
          (_root_.AxiomaticCircuits.sq_pos_of_ne_zero hne)
      | inr him_rest =>
        cases him_rest with
        | inl him0 => exact False.elim (hz (ext hre0 him0))
        | inr him_gt =>
          exact _root_.AxiomaticCircuits.add_pos_of_nonneg_of_pos
            (_root_.AxiomaticCircuits.sq_nonneg z.re)
            (_root_.AxiomaticCircuits.sq_pos_of_ne_zero (_root_.AxiomaticCircuits.ne_of_gt him_gt))
    | inr hgt =>
      exact _root_.AxiomaticCircuits.add_pos_of_pos_of_nonneg
        (_root_.AxiomaticCircuits.sq_pos_of_ne_zero (_root_.AxiomaticCircuits.ne_of_gt hgt))
        (_root_.AxiomaticCircuits.sq_nonneg z.im)

private theorem c_mul_comm (a b : ComplexExt F) : a * b = b * a := by
  apply ext
  · show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [_root_.AxiomaticCircuits.mul_comm a.re b.re, _root_.AxiomaticCircuits.mul_comm a.im b.im]
  · show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [_root_.AxiomaticCircuits.mul_comm a.re b.im,
        _root_.AxiomaticCircuits.mul_comm a.im b.re,
        _root_.AxiomaticCircuits.add_comm]

private theorem c_mul_assoc (a b c : ComplexExt F) : (a * b) * c = a * (b * c) := by
  apply ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    calc (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im
      _ = ((a.re * b.re) * c.re - (a.im * b.im) * c.re) -
          ((a.re * b.im) * c.im + (a.im * b.re) * c.im) := by
        rw [_root_.AxiomaticCircuits.sub_mul, _root_.AxiomaticCircuits.add_mul]
      _ = (a.re * (b.re * c.re) + (-(a.im * (b.im * c.re)))) +
          ((-(a.re * (b.im * c.im))) + (-(a.im * (b.re * c.im)))) := by
        rw [_root_.AxiomaticCircuits.mul_assoc, _root_.AxiomaticCircuits.mul_assoc,
            _root_.AxiomaticCircuits.mul_assoc, _root_.AxiomaticCircuits.mul_assoc,
            _root_.AxiomaticCircuits.sub_eq_add_neg, _root_.AxiomaticCircuits.sub_eq_add_neg,
            _root_.AxiomaticCircuits.neg_add]
      _ = (a.re * (b.re * c.re) + (-(a.re * (b.im * c.im)))) +
          ((-(a.im * (b.im * c.re))) + (-(a.im * (b.re * c.im)))) :=
        _root_.AxiomaticCircuits.add_add_add_comm _ _ _ _
      _ = (a.re * (b.re * c.re) - a.re * (b.im * c.im)) -
          (a.im * (b.re * c.im) + a.im * (b.im * c.re)) := by
        rw [_root_.AxiomaticCircuits.add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im))),
            ← _root_.AxiomaticCircuits.neg_add,
            ← _root_.AxiomaticCircuits.sub_eq_add_neg,
            ← _root_.AxiomaticCircuits.sub_eq_add_neg]
      _ = a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re) := by
        rw [← _root_.AxiomaticCircuits.mul_sub, ← _root_.AxiomaticCircuits.mul_add]
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    calc (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re
      _ = (a.re * (b.re * c.im) + (-(a.im * (b.im * c.im)))) +
          (a.re * (b.im * c.re) + a.im * (b.re * c.re)) := by
        rw [_root_.AxiomaticCircuits.sub_mul, _root_.AxiomaticCircuits.add_mul,
            _root_.AxiomaticCircuits.mul_assoc, _root_.AxiomaticCircuits.mul_assoc,
            _root_.AxiomaticCircuits.mul_assoc, _root_.AxiomaticCircuits.mul_assoc,
            _root_.AxiomaticCircuits.sub_eq_add_neg]
      _ = (a.re * (b.re * c.im) + a.re * (b.im * c.re)) +
          ((-(a.im * (b.im * c.im))) + a.im * (b.re * c.re)) :=
        _root_.AxiomaticCircuits.add_add_add_comm _ _ _ _
      _ = (a.re * (b.re * c.im) + a.re * (b.im * c.re)) +
          (a.im * (b.re * c.re) - a.im * (b.im * c.im)) := by
        rw [_root_.AxiomaticCircuits.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re)),
            ← _root_.AxiomaticCircuits.sub_eq_add_neg]
      _ = a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im) := by
        rw [← _root_.AxiomaticCircuits.mul_add, ← _root_.AxiomaticCircuits.mul_sub]

private theorem c_one_mul (a : ComplexExt F) : one * a = a := by
  apply ext
  · show (1 : F) * a.re - (0 : F) * a.im = a.re
    rw [_root_.AxiomaticCircuits.one_mul, _root_.AxiomaticCircuits.zero_mul,
        _root_.AxiomaticCircuits.sub_zero]
  · show (1 : F) * a.im + (0 : F) * a.re = a.im
    rw [_root_.AxiomaticCircuits.one_mul, _root_.AxiomaticCircuits.zero_mul,
        _root_.AxiomaticCircuits.add_zero]

private theorem c_left_distrib (a b c : ComplexExt F) : a * (b + c) = a * b + a * c := by
  apply ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
         (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [_root_.AxiomaticCircuits.mul_add, _root_.AxiomaticCircuits.mul_add,
        ← _root_.AxiomaticCircuits.sub_add_sub_comm]
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
         (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [_root_.AxiomaticCircuits.mul_add, _root_.AxiomaticCircuits.mul_add,
        _root_.AxiomaticCircuits.add_add_add_comm]

private theorem c_mul_inv_cancel {z : ComplexExt F} (hz : z ≠ zero) : z * inv z = one := by
  have hN : normSq z ≠ 0 := _root_.AxiomaticCircuits.ne_of_gt (c_normSq_pos hz)
  have h_mul_div : ∀ x y w : F, x * (y / w) = (x * y) / w := by
    intro x y w
    rw [_root_.AxiomaticCircuits.div_eq_mul_inv, ← _root_.AxiomaticCircuits.mul_assoc,
        ← _root_.AxiomaticCircuits.div_eq_mul_inv]
  have h_neg_div : ∀ x w : F, (-x) / w = -(x / w) := by
    intro x w
    rw [_root_.AxiomaticCircuits.div_eq_mul_inv, _root_.AxiomaticCircuits.neg_mul,
        ← _root_.AxiomaticCircuits.div_eq_mul_inv]
  have h_add_div : ∀ x y w : F, (x + y) / w = x / w + y / w := by
    intro x y w
    rw [_root_.AxiomaticCircuits.div_eq_mul_inv, _root_.AxiomaticCircuits.add_mul,
        ← _root_.AxiomaticCircuits.div_eq_mul_inv, ← _root_.AxiomaticCircuits.div_eq_mul_inv]
  apply ext
  · show z.re * (z.re / normSq z) - z.im * ((-z.im) / normSq z) = 1
    calc z.re * (z.re / normSq z) - z.im * ((-z.im) / normSq z)
      _ = (z.re * z.re) / normSq z - (z.im * (-z.im)) / normSq z := by
        rw [h_mul_div, h_mul_div]
      _ = (_root_.AxiomaticCircuits.sq z.re) / normSq z +
          (_root_.AxiomaticCircuits.sq z.im) / normSq z := by
        rw [_root_.AxiomaticCircuits.mul_neg, h_neg_div,
            _root_.AxiomaticCircuits.sub_eq_add_neg, _root_.AxiomaticCircuits.neg_neg]
        rfl
      _ = normSq z / normSq z := (h_add_div _ _ _).symm
      _ = 1 := by rw [_root_.AxiomaticCircuits.div_eq_mul_inv, _root_.AxiomaticCircuits.mul_inv_cancel hN]
  · show z.re * ((-z.im) / normSq z) + z.im * (z.re / normSq z) = 0
    calc z.re * ((-z.im) / normSq z) + z.im * (z.re / normSq z)
      _ = (z.re * (-z.im)) / normSq z + (z.im * z.re) / normSq z := by
        rw [h_mul_div, h_mul_div]
      _ = -((z.re * z.im) / normSq z) + (z.re * z.im) / normSq z := by
        rw [_root_.AxiomaticCircuits.mul_neg, h_neg_div, _root_.AxiomaticCircuits.mul_comm z.im z.re]
      _ = 0 := _root_.AxiomaticCircuits.neg_add_cancel _

end ComplexLaws

instance instNonOrderedField {F : Type u} [OrderedField F] :
    NonOrderedField (ComplexExt F) where
  toAdd := inferInstance
  toSub := inferInstance
  toNeg := inferInstance
  toMul := inferInstance
  toDiv := inferInstance
  zero := zero
  one := one
  inv := inv
  zero_ne_one := c_zero_ne_one
  sub_def := fun a b => ext (_root_.AxiomaticCircuits.sub_eq_add_neg a.re b.re)
                            (_root_.AxiomaticCircuits.sub_eq_add_neg a.im b.im)
  div_def := fun _ _ => rfl
  add_assoc := fun a b c => ext (_root_.AxiomaticCircuits.add_assoc a.re b.re c.re)
                                (_root_.AxiomaticCircuits.add_assoc a.im b.im c.im)
  add_comm := fun a b => ext (_root_.AxiomaticCircuits.add_comm a.re b.re)
                             (_root_.AxiomaticCircuits.add_comm a.im b.im)
  zero_add := fun a => ext (_root_.AxiomaticCircuits.zero_add a.re)
                           (_root_.AxiomaticCircuits.zero_add a.im)
  add_zero := fun a => ext (_root_.AxiomaticCircuits.add_zero a.re)
                           (_root_.AxiomaticCircuits.add_zero a.im)
  neg_add_cancel := fun a => ext (_root_.AxiomaticCircuits.neg_add_cancel a.re)
                                 (_root_.AxiomaticCircuits.neg_add_cancel a.im)
  add_neg_cancel := fun a => ext (_root_.AxiomaticCircuits.add_neg_cancel a.re)
                                 (_root_.AxiomaticCircuits.add_neg_cancel a.im)
  mul_assoc := c_mul_assoc
  mul_comm := c_mul_comm
  one_mul := c_one_mul
  mul_one := fun a => by rw [c_mul_comm, c_one_mul]
  mul_inv_cancel := fun hz => c_mul_inv_cancel hz
  inv_mul_cancel := fun hz => by rw [c_mul_comm]; exact c_mul_inv_cancel hz
  left_distrib := c_left_distrib
  right_distrib := fun a b c => by
    rw [c_mul_comm (a + b) c, c_left_distrib, c_mul_comm c a, c_mul_comm c b]

end ComplexExt

def m175_nof_finSum {K : Type u} [NonOrderedField K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n)

def m175_nof_dot {K : Type u} [NonOrderedField K] {n : Nat} (u_vec v_vec : Fin n → K) : K :=
  m175_nof_finSum n (fun k => u_vec k * v_vec k)

def m175_nof_divergence {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → K) (v : Fin V) : K :=
  m175_nof_finSum E (fun e =>
    (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0))

def m175_nof_coboundary {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → K) (e : Fin E) : K :=
  phi (G.src e) - phi (G.dst e)

theorem m175_nof_finSum_congr {K : Type u} [NonOrderedField K] {n : Nat} {f g : Fin n → K}
    (h : ∀ i, f i = g i) : m175_nof_finSum n f = m175_nof_finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n) =
         m175_nof_finSum n (fun i => g (castSuccFin i)) + g (lastFin n)
    rw [ih (fun i => h (castSuccFin i)), h (lastFin n)]

theorem m175_nof_finSum_zero {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat), m175_nof_finSum n (fun _ => (0 : K)) = 0
  | 0 => rfl
  | n + 1 => by
    have hz : (0 : K) + 0 = 0 := NonOrderedField.add_zero 0
    show m175_nof_finSum n (fun _ => (0 : K)) + 0 = 0
    rw [m175_nof_finSum_zero n, hz]

theorem m175_nof_finSum_add {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat) (f g : Fin n → K),
      m175_nof_finSum n (fun i => f i + g i) = m175_nof_finSum n f + m175_nof_finSum n g
  | 0, _, _ => (NonOrderedField.add_zero (0 : K)).symm
  | n + 1, f, g => by
    show m175_nof_finSum n (fun i => f (castSuccFin i) + g (castSuccFin i)) +
           (f (lastFin n) + g (lastFin n)) =
         (m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) +
         (m175_nof_finSum n (fun i => g (castSuccFin i)) + g (lastFin n))
    rw [m175_nof_finSum_add n]
    exact NonOrderedField.add_add_add_comm _ _ _ _

theorem m175_nof_finSum_sub {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat) (f g : Fin n → K),
      m175_nof_finSum n (fun i => f i - g i) = m175_nof_finSum n f - m175_nof_finSum n g
  | 0, _, _ => by
    have h0 : (0 : K) - 0 = 0 := NonOrderedField.sub_self 0
    exact h0.symm
  | n + 1, f, g => by
    have h_neg_add : ∀ a b : K, -(a + b) = (-a) + (-b) := by
      intro a b
      apply Eq.symm
      apply NonOrderedField.eq_neg_of_add_eq_zero
      have ha : a + (-a) = 0 := NonOrderedField.add_neg_cancel a
      have hb : b + (-b) = 0 := NonOrderedField.add_neg_cancel b
      have hz : (0 : K) + 0 = 0 := NonOrderedField.add_zero 0
      calc (a + b) + ((-a) + (-b))
        _ = (a + (-a)) + (b + (-b)) := NonOrderedField.add_add_add_comm a b (-a) (-b)
        _ = (0 : K) + 0 := by rw [ha, hb]
        _ = 0 := hz
    have h_sub_comm : ∀ a b c d : K, (a - b) + (c - d) = (a + c) - (b + d) := by
      intro a b c d
      rw [NonOrderedField.sub_def a b, NonOrderedField.sub_def c d,
          NonOrderedField.add_add_add_comm, ← h_neg_add, ← NonOrderedField.sub_def]
    show m175_nof_finSum n (fun i => f (castSuccFin i) - g (castSuccFin i)) +
           (f (lastFin n) - g (lastFin n)) =
         (m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) -
         (m175_nof_finSum n (fun i => g (castSuccFin i)) + g (lastFin n))
    rw [m175_nof_finSum_sub n]
    exact h_sub_comm _ _ _ _

theorem m175_nof_mul_finSum {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat) (c : K) (f : Fin n → K),
      c * m175_nof_finSum n f = m175_nof_finSum n (fun i => c * f i)
  | 0, c, _ => NonOrderedField.mul_zero c
  | n + 1, c, f => by
    show c * (m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) =
         m175_nof_finSum n (fun i => c * f (castSuccFin i)) + c * f (lastFin n)
    rw [NonOrderedField.left_distrib, m175_nof_mul_finSum n]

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

theorem m175_nof_finSum_ite_eq {K : Type u} [NonOrderedField K] :
    ∀ (n : Nat) (v0 : Fin n) (g : Fin n → K),
      m175_nof_finSum n (fun v => if v0 = v then g v else 0) = g v0
  | 0, v0, _ => False.elim (not_lt_zero v0.isLt)
  | n + 1, v0, g => by
    have ha0 : ∀ x : K, x + 0 = x := NonOrderedField.add_zero
    have h0a : ∀ x : K, 0 + x = x := NonOrderedField.zero_add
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
      rw [hsum, if_neg hne, ha0, m175_nof_finSum_ite_eq n w, ← hw]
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
      rw [hzero, m175_nof_finSum_zero, h0a, if_pos hlast, ← hlast]

theorem m175_nof_dot_zero_right {K : Type u} [NonOrderedField K] {n : Nat} (u_vec v_vec : Fin n → K)
    (hv : ∀ k, v_vec k = 0) : m175_nof_dot u_vec v_vec = 0 := by
  unfold m175_nof_dot
  calc m175_nof_finSum n (fun k => u_vec k * v_vec k)
    _ = m175_nof_finSum n (fun _ => (0 : K)) :=
      m175_nof_finSum_congr (fun k => by rw [hv k, NonOrderedField.mul_zero])
    _ = 0 := m175_nof_finSum_zero n

theorem m175_nof_discrete_green_gauss {K : Type u} [NonOrderedField K] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → K) (i : Fin E → K) :
    m175_nof_dot (m175_nof_coboundary G phi) i = m175_nof_dot phi (m175_nof_divergence G i) := by
  have h_mul_sub : ∀ a b c : K, a * (b - c) = a * b - a * c := by
    intro a b c
    rw [NonOrderedField.sub_def b c, NonOrderedField.left_distrib a b (-c),
        NonOrderedField.mul_neg a c, ← NonOrderedField.sub_def (a * b) (a * c)]
  have h_sub_mul : ∀ a b c : K, (a - b) * c = a * c - b * c := by
    intro a b c
    rw [NonOrderedField.sub_def a b, NonOrderedField.right_distrib a (-b) c,
        NonOrderedField.mul_comm (-b) c, NonOrderedField.mul_neg c b,
        NonOrderedField.mul_comm c b, ← NonOrderedField.sub_def (a * c) (b * c)]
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
            rw [h_mul_sub, NonOrderedField.mul_ite_zero, NonOrderedField.mul_ite_zero])
    _ = m175_nof_finSum E (fun e => m175_nof_finSum V (fun v =>
          (if G.src e = v then phi v * i e else 0) -
          (if G.dst e = v then phi v * i e else 0))) :=
      m175_nof_finSum_comm V E _
    _ = m175_nof_dot (m175_nof_coboundary G phi) i := by
      apply m175_nof_finSum_congr
      intro e
      rw [m175_nof_finSum_sub, m175_nof_finSum_ite_eq V (G.src e),
          m175_nof_finSum_ite_eq V (G.dst e), ← h_sub_mul]
      rfl

theorem m175_nof_finSum_eq_ordered_finSum {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f : Fin n → F), m175_nof_finSum n f = finSum n f
  | 0, _ => rfl
  | n + 1, f => by
    show m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n) =
         finSum n (fun i => f (castSuccFin i)) + f (lastFin n)
    rw [m175_nof_finSum_eq_ordered_finSum n]

theorem m175_nof_dot_eq_ordered_dot {F : Type u} [OrderedField F] {n : Nat} (u_vec v_vec : Fin n → F) :
    m175_nof_dot u_vec v_vec = dot u_vec v_vec :=
  m175_nof_finSum_eq_ordered_finSum n (fun k => u_vec k * v_vec k)

inductive GF5 : Type
  | z0 : GF5
  | z1 : GF5
  | z2 : GF5
  | z3 : GF5
  | z4 : GF5

namespace GF5

def add : GF5 → GF5 → GF5
  | z0, b => b
  | z1, z0 => z1 | z1, z1 => z2 | z1, z2 => z3 | z1, z3 => z4 | z1, z4 => z0
  | z2, z0 => z2 | z2, z1 => z3 | z2, z2 => z4 | z2, z3 => z0 | z2, z4 => z1
  | z3, z0 => z3 | z3, z1 => z4 | z3, z2 => z0 | z3, z3 => z1 | z3, z4 => z2
  | z4, z0 => z4 | z4, z1 => z0 | z4, z2 => z1 | z4, z3 => z2 | z4, z4 => z3

def neg : GF5 → GF5
  | z0 => z0 | z1 => z4 | z2 => z3 | z3 => z2 | z4 => z1

def sub (a b : GF5) : GF5 := add a (neg b)

def mul : GF5 → GF5 → GF5
  | z0, _ => z0
  | z1, b => b
  | z2, z0 => z0 | z2, z1 => z2 | z2, z2 => z4 | z2, z3 => z1 | z2, z4 => z3
  | z3, z0 => z0 | z3, z1 => z3 | z3, z2 => z1 | z3, z3 => z4 | z3, z4 => z2
  | z4, z0 => z0 | z4, z1 => z4 | z4, z2 => z3 | z4, z3 => z2 | z4, z4 => z1

def inv : GF5 → GF5
  | z0 => z0 | z1 => z1 | z2 => z3 | z3 => z2 | z4 => z4

def div (a b : GF5) : GF5 := mul a (inv b)

instance instAdd : Add GF5 := ⟨add⟩
instance instNeg : Neg GF5 := ⟨neg⟩
instance instSub : Sub GF5 := ⟨sub⟩
instance instMul : Mul GF5 := ⟨mul⟩
instance instDiv : Div GF5 := ⟨div⟩

instance instNonOrderedField : NonOrderedField GF5 where
  toAdd := instAdd
  toSub := instSub
  toNeg := instNeg
  toMul := instMul
  toDiv := instDiv
  zero := z0
  one := z1
  inv := inv
  zero_ne_one := fun h => by cases h
  sub_def := fun _ _ => rfl
  div_def := fun _ _ => rfl
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  neg_add_cancel := fun a => by cases a <;> rfl
  add_neg_cancel := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_inv_cancel := fun {a} ha => by
    cases a with
    | z0 => exact False.elim (ha rfl)
    | z1 => rfl | z2 => rfl | z3 => rfl | z4 => rfl
  inv_mul_cancel := fun {a} ha => by
    cases a with
    | z0 => exact False.elim (ha rfl)
    | z1 => rfl | z2 => rfl | z3 => rfl | z4 => rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

end GF5


/-!
================================================================================
MODULE 177: ZERO-AXIOM CATEGORICAL ROOT KERNEL, CATEGORICAL FORMATION OF
`NonOrderedField` & `OrderedField`, UNIVERSAL QUADRATIC EXTENSION `ComplexExt F`,
`GF5` CATEGORICITY, GRAPH COCHAIN FUNCTOR & ARBITRARY-`N`-PORT SYMMETRIC MONOIDAL
MULTIPHYSICS ARCHITECTURE SYNTHESIS
================================================================================
Core Architectural Principle:
"Adding a zero-axiom categorical layer to FieldLean shifts your root-axiom proof
engine from verifying one fixed circuit topology at a time to proving universal
compositional laws and synthesizing arbitrary-N-port multiphysics architectures
in a single theorem."

Formal Verification Target: Stock Lean 4.15.0 (`Init`-only, `-DwarningAsError=true`)
Kernel Purity: 0 `propext` · 0 `Quot.sound` · 0 `Classical.choice` · 0 `sorryAx`
               0 custom `axiom` · 0 `simp` · 0 `funext`
================================================================================
-/

section M177ZeroAxiomCategoricalRootFoundationModule

/-! ### Part 1: Setoid-Enriched Zero-Axiom E-Categories, E-Functors & Symmetric Monoidal Categories -/

/-- Setoid-enriched category (`Init`-only, zero `Quot.sound`, zero `propext`, zero `funext`):
    morphisms carry an explicit equivalence relation `equiv` respected by composition `comp`. -/
structure m177_ECategory (Obj : Type u) where
  Hom : Obj → Obj → Type v
  equiv : {A B : Obj} → Hom A B → Hom A B → Prop
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom A B → Hom B C → Hom A C
  equiv_refl : {A B : Obj} → ∀ f : Hom A B, equiv f f
  equiv_symm : {A B : Obj} → ∀ {f g : Hom A B}, equiv f g → equiv g f
  equiv_trans : {A B : Obj} → ∀ {f g h : Hom A B}, equiv f g → equiv g h → equiv f h
  comp_congr : {A B C : Obj} → ∀ {f1 f2 : Hom A B} {g1 g2 : Hom B C},
    equiv f1 f2 → equiv g1 g2 → equiv (comp f1 g1) (comp f2 g2)
  id_comp : {A B : Obj} → ∀ f : Hom A B, equiv (comp (id A) f) f
  comp_id : {A B : Obj} → ∀ f : Hom A B, equiv (comp f (id B)) f
  assoc : {A B C D : Obj} → ∀ (f : Hom A B) (g : Hom B C) (h : Hom C D),
    equiv (comp (comp f g) h) (comp f (comp g h))

/-- Constructive isomorphism `A ≅ B` in an `m177_ECategory`. -/
structure m177_EIso {Obj : Type u} (C : m177_ECategory.{u, v} Obj) (A B : Obj) where
  hom : C.Hom A B
  inv : C.Hom B A
  hom_inv_id : C.equiv (C.comp hom inv) (C.id A)
  inv_hom_id : C.equiv (C.comp inv hom) (C.id B)

/-- Structure-preserving E-Functor `F : C ⥤ D` between Setoid-enriched E-Categories. -/
structure m177_EFunctor {ObjC : Type u1} {ObjD : Type u2}
    (C : m177_ECategory.{u1, v1} ObjC) (D : m177_ECategory.{u2, v2} ObjD) where
  obj : ObjC → ObjD
  map : {A B : ObjC} → C.Hom A B → D.Hom (obj A) (obj B)
  map_congr : {A B : ObjC} → ∀ {f g : C.Hom A B}, C.equiv f g → D.equiv (map f) (map g)
  map_id : ∀ A : ObjC, D.equiv (map (C.id A)) (D.id (obj A))
  map_comp : {A B E : ObjC} → ∀ (f : C.Hom A B) (g : C.Hom B E),
    D.equiv (map (C.comp f g)) (D.comp (map f) (map g))

/-- E-Natural Transformation `α : F ⟹ G` between E-Functors `F, G : C ⥤ D`. -/
structure m177_ENatTrans {ObjC : Type u1} {ObjD : Type u2}
    {C : m177_ECategory.{u1, v1} ObjC} {D : m177_ECategory.{u2, v2} ObjD}
    (F G : m177_EFunctor C D) where
  app : (A : ObjC) → D.Hom (F.obj A) (G.obj A)
  naturality : {A B : ObjC} → ∀ f : C.Hom A B,
    D.equiv (D.comp (F.map f) (app B)) (D.comp (app A) (G.map f))

/-- E-Natural Isomorphism `F ≅ G` between E-Functors `F, G : C ⥤ D`. -/
structure m177_ENatIso {ObjC : Type u1} {ObjD : Type u2}
    {C : m177_ECategory.{u1, v1} ObjC} {D : m177_ECategory.{u2, v2} ObjD}
    (F G : m177_EFunctor C D) where
  forward : m177_ENatTrans F G
  backward : m177_ENatTrans G F
  forward_backward : ∀ A : ObjC, D.equiv (D.comp (forward.app A) (backward.app A)) (D.id (F.obj A))
  backward_forward : ∀ A : ObjC, D.equiv (D.comp (backward.app A) (forward.app A)) (D.id (G.obj A))

/-- Symmetric Monoidal E-Category structure on `C : m177_ECategory Obj`, formalizing
    parallel multi-port tensoring (`tensorObj`, `tensorHom`), zero-port unit (`unitObj`),
    middle-four interchange (`tensor_comp`), and involutive port braiding (`braid`). -/
structure m177_SymMonoidalECat {Obj : Type u} (C : m177_ECategory.{u, v} Obj) where
  tensorObj : Obj → Obj → Obj
  unitObj : Obj
  tensorHom : {A1 B1 A2 B2 : Obj} → C.Hom A1 B1 → C.Hom A2 B2 →
    C.Hom (tensorObj A1 A2) (tensorObj B1 B2)
  tensor_congr : {A1 B1 A2 B2 : Obj} →
    ∀ {f1 f2 : C.Hom A1 B1} {g1 g2 : C.Hom A2 B2},
      C.equiv f1 f2 → C.equiv g1 g2 → C.equiv (tensorHom f1 g1) (tensorHom f2 g2)
  tensor_id : ∀ (A1 A2 : Obj),
    C.equiv (tensorHom (C.id A1) (C.id A2)) (C.id (tensorObj A1 A2))
  tensor_comp : {A1 B1 D1 A2 B2 D2 : Obj} →
    ∀ (f1 : C.Hom A1 B1) (g1 : C.Hom B1 D1) (f2 : C.Hom A2 B2) (g2 : C.Hom B2 D2),
      C.equiv (C.comp (tensorHom f1 f2) (tensorHom g1 g2))
              (tensorHom (C.comp f1 g1) (C.comp f2 g2))
  braid : (A B : Obj) → C.Hom (tensorObj A B) (tensorObj B A)
  braid_involutive : ∀ (A B : Obj),
    C.equiv (C.comp (braid A B) (braid B A)) (C.id (tensorObj A B))
  braid_natural : {A1 B1 A2 B2 : Obj} →
    ∀ (f : C.Hom A1 B1) (g : C.Hom A2 B2),
      C.equiv (C.comp (tensorHom f g) (braid B1 B2))
              (C.comp (braid A1 A2) (tensorHom g f))

/-- Identity E-Functor `Id_C : C ⥤ C`. -/
def m177_idEFunctor {Obj : Type u} (C : m177_ECategory.{u, v} Obj) : m177_EFunctor C C where
  obj := fun A => A
  map := fun f => f
  map_congr := fun h => h
  map_id := fun A => C.equiv_refl (C.id A)
  map_comp := fun f g => C.equiv_refl (C.comp f g)

/-- Composition of E-Functors `G ∘ F : C ⥤ E`. -/
def m177_compEFunctor {ObjC : Type u1} {ObjD : Type u2} {ObjE : Type w1}
    {C : m177_ECategory.{u1, v1} ObjC} {D : m177_ECategory.{u2, v2} ObjD}
    {E : m177_ECategory.{w1, w2} ObjE}
    (F : m177_EFunctor C D) (G : m177_EFunctor D E) : m177_EFunctor C E where
  obj := fun A => G.obj (F.obj A)
  map := fun f => G.map (F.map f)
  map_congr := fun h => G.map_congr (F.map_congr h)
  map_id := fun A => E.equiv_trans (G.map_congr (F.map_id A)) (G.map_id (F.obj A))
  map_comp := fun f g =>
    E.equiv_trans (G.map_congr (F.map_comp f g)) (G.map_comp (F.map f) (F.map g))

/-- **Theorem 177.1 (`m177_efunctor_preserves_eiso`)**:
    Every E-Functor preserves isomorphisms constructively (`A ≅ B → F(A) ≅ F(B)`). -/
theorem m177_efunctor_preserves_eiso {ObjC : Type u1} {ObjD : Type u2}
    {C : m177_ECategory.{u1, v1} ObjC} {D : m177_ECategory.{u2, v2} ObjD}
    (F : m177_EFunctor C D) {A B : ObjC} (e : m177_EIso C A B) :
    D.equiv (D.comp (F.map e.hom) (F.map e.inv)) (D.id (F.obj A)) ∧
    D.equiv (D.comp (F.map e.inv) (F.map e.hom)) (D.id (F.obj B)) :=
  ⟨D.equiv_trans (D.equiv_symm (F.map_comp e.hom e.inv))
     (D.equiv_trans (F.map_congr e.hom_inv_id) (F.map_id A)),
   D.equiv_trans (D.equiv_symm (F.map_comp e.inv e.hom))
     (D.equiv_trans (F.map_congr e.inv_hom_id) (F.map_id B))⟩

/-- **Theorem 177.2 (`m177_eiso_unique_inverse`)**:
    Uniqueness of inverse morphisms up to `C.equiv` in any `m177_ECategory`. -/
theorem m177_eiso_unique_inverse {Obj : Type u} (C : m177_ECategory.{u, v} Obj)
    {A B : Obj} (f : C.Hom A B) (g1 g2 : C.Hom B A)
    (h_left : C.equiv (C.comp g2 f) (C.id B))
    (h_right : C.equiv (C.comp f g1) (C.id A)) :
    C.equiv g1 g2 := by
  have h1 : C.equiv g1 (C.comp (C.id B) g1) := C.equiv_symm (C.id_comp g1)
  have h2 : C.equiv (C.comp (C.id B) g1) (C.comp (C.comp g2 f) g1) :=
    C.comp_congr (C.equiv_symm h_left) (C.equiv_refl g1)
  have h3 : C.equiv (C.comp (C.comp g2 f) g1) (C.comp g2 (C.comp f g1)) :=
    C.assoc g2 f g1
  have h4 : C.equiv (C.comp g2 (C.comp f g1)) (C.comp g2 (C.id A)) :=
    C.comp_congr (C.equiv_refl g2) h_right
  have h5 : C.equiv (C.comp g2 (C.id A)) g2 := C.comp_id g2
  exact C.equiv_trans h1 (C.equiv_trans h2 (C.equiv_trans h3 (C.equiv_trans h4 h5)))

/-- **Theorem 177.3 (`m177_sym_monoidal_sliding_interchange`)**:
    Universal parallel-series sliding interchange `(f ⊗ id) ∘ (id ⊗ g) ≈ f ⊗ g ≈ (id ⊗ g) ∘ (f ⊗ id)`. -/
theorem m177_sym_monoidal_sliding_interchange {Obj : Type u}
    {C : m177_ECategory.{u, v} Obj} (M : m177_SymMonoidalECat C)
    {A1 B1 A2 B2 : Obj} (f : C.Hom A1 B1) (g : C.Hom A2 B2) :
    C.equiv (C.comp (M.tensorHom f (C.id A2)) (M.tensorHom (C.id B1) g)) (M.tensorHom f g) ∧
    C.equiv (C.comp (M.tensorHom (C.id A1) g) (M.tensorHom f (C.id B2))) (M.tensorHom f g) ∧
    C.equiv (C.comp (M.tensorHom f (C.id A2)) (M.tensorHom (C.id B1) g))
            (C.comp (M.tensorHom (C.id A1) g) (M.tensorHom f (C.id B2))) := by
  have hLeft : C.equiv (C.comp (M.tensorHom f (C.id A2)) (M.tensorHom (C.id B1) g))
                       (M.tensorHom f g) :=
    C.equiv_trans (M.tensor_comp f (C.id B1) (C.id A2) g)
      (M.tensor_congr (C.comp_id f) (C.id_comp g))
  have hRight : C.equiv (C.comp (M.tensorHom (C.id A1) g) (M.tensorHom f (C.id B2)))
                        (M.tensorHom f g) :=
    C.equiv_trans (M.tensor_comp (C.id A1) f g (C.id B2))
      (M.tensor_congr (C.id_comp f) (C.comp_id g))
  exact ⟨hLeft, hRight, C.equiv_trans hLeft (C.equiv_symm hRight)⟩


/-! ### Part 2: Categorical Formation of `NonOrderedField` & `OrderedField` from Root Commutative-Ring Objects -/

private theorem p02_nof_zero_add {K : Type u} [NonOrderedField K] (a : K) : (0 : K) + a = a :=
  NonOrderedField.zero_add a

private theorem p02_nof_add_zero {K : Type u} [NonOrderedField K] (a : K) : a + (0 : K) = a :=
  NonOrderedField.add_zero a

private theorem p02_nof_add_neg_cancel {K : Type u} [NonOrderedField K] (a : K) : a + (-a) = (0 : K) :=
  NonOrderedField.add_neg_cancel a

private theorem p02_nof_one_mul {K : Type u} [NonOrderedField K] (a : K) : (1 : K) * a = a :=
  NonOrderedField.one_mul a

private theorem p02_nof_mul_one {K : Type u} [NonOrderedField K] (a : K) : a * (1 : K) = a :=
  NonOrderedField.mul_one a

private theorem p02_nof_mul_inv_cancel {K : Type u} [NonOrderedField K] {a : K} (h : a ≠ (0 : K)) :
    a * NonOrderedField.inv a = (1 : K) :=
  NonOrderedField.mul_inv_cancel h

/-- Root commutative-ring algebraic core (`Ab`-group under `add` + `CommMonoid` under `mul` + distributivity),
    forming the single root base from which `NonOrderedField` and `OrderedField` are both constructed. -/
structure m177_CommRingCore (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  sub_def : ∀ a b : R, sub a b = add a (neg b)
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  neg_add_cancel : ∀ a : R, add (neg a) a = zero
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

/-- Multiplicative unit-division enrichment over `m177_CommRingCore R`. -/
structure m177_FieldUnitCore {R : Type u} (C : m177_CommRingCore R) where
  inv : R → R
  div : R → R → R
  zero_ne_one : C.zero ≠ C.one
  div_def : ∀ a b : R, div a b = C.mul a (inv b)
  mul_inv_cancel : ∀ {a : R}, a ≠ C.zero → C.mul a (inv a) = C.one
  inv_mul_cancel : ∀ {a : R}, a ≠ C.zero → C.mul (inv a) a = C.one

/-- Strict positive-cone order enrichment over `m177_CommRingCore R`. -/
structure m177_PositiveConeCore {R : Type u} (C : m177_CommRingCore R) where
  lt : R → R → Prop
  le : R → R → Prop
  le_def : ∀ a b : R, le a b ↔ (lt a b ∨ a = b)
  zero_lt_one : lt C.zero C.one
  lt_irrefl : ∀ a : R, ¬ lt a a
  lt_trans : ∀ {a b c : R}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : R, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ {a b : R}, lt a b → ∀ c : R, lt (C.add c a) (C.add c b)
  mul_pos : ∀ {a b : R}, lt C.zero a → lt C.zero b → lt C.zero (C.mul a b)

/-- Categorical formation of `NonOrderedField R` from `(m177_CommRingCore R, m177_FieldUnitCore C)`. -/
def m177_formNonOrderedField {R : Type u}
    (C : m177_CommRingCore R) (U : m177_FieldUnitCore C) : NonOrderedField R where
  add := C.add
  sub := C.sub
  neg := C.neg
  mul := C.mul
  div := U.div
  zero := C.zero
  one := C.one
  inv := U.inv
  zero_ne_one := U.zero_ne_one
  sub_def := C.sub_def
  div_def := U.div_def
  add_assoc := C.add_assoc
  add_comm := C.add_comm
  zero_add := C.zero_add
  add_zero := C.add_zero
  neg_add_cancel := C.neg_add_cancel
  add_neg_cancel := C.add_neg_cancel
  mul_assoc := C.mul_assoc
  mul_comm := C.mul_comm
  one_mul := C.one_mul
  mul_one := C.mul_one
  mul_inv_cancel := U.mul_inv_cancel
  inv_mul_cancel := U.inv_mul_cancel
  left_distrib := C.left_distrib
  right_distrib := C.right_distrib

/-- Categorical formation of `OrderedField R` from `m177_CommRingCore R`, unit division, and `m177_PositiveConeCore C`. -/
def m177_formOrderedField {R : Type u}
    (C : m177_CommRingCore R)
    (invFn : R → R) (divFn : R → R → R)
    (h_div : ∀ a b : R, divFn a b = C.mul a (invFn b))
    (h_mul_inv : ∀ {a : R}, a ≠ C.zero → C.mul a (invFn a) = C.one)
    (h_inv_mul : ∀ {a : R}, a ≠ C.zero → C.mul (invFn a) a = C.one)
    (P : m177_PositiveConeCore C) : OrderedField R where
  add := C.add
  sub := C.sub
  neg := C.neg
  mul := C.mul
  div := divFn
  lt := P.lt
  le := P.le
  zero := C.zero
  one := C.one
  inv := invFn
  sub_def := C.sub_def
  div_def := h_div
  le_def := P.le_def
  add_assoc := C.add_assoc
  add_comm := C.add_comm
  zero_add := C.zero_add
  add_zero := C.add_zero
  neg_add_cancel := C.neg_add_cancel
  add_neg_cancel := C.add_neg_cancel
  mul_assoc := C.mul_assoc
  mul_comm := C.mul_comm
  one_mul := C.one_mul
  mul_one := C.mul_one
  mul_inv_cancel := h_mul_inv
  inv_mul_cancel := h_inv_mul
  left_distrib := C.left_distrib
  right_distrib := C.right_distrib
  zero_lt_one := P.zero_lt_one
  lt_irrefl := P.lt_irrefl
  lt_trans := P.lt_trans
  lt_trichotomy := P.lt_trichotomy
  add_lt_add_left := P.add_lt_add_left
  mul_pos := P.mul_pos

/-- Forgetful extraction of `m177_CommRingCore K` from any `[NonOrderedField K]`. -/
def m177_nonOrderedToCommRingCore (K : Type u) [NonOrderedField K] : m177_CommRingCore K where
  zero := NonOrderedField.zero
  one := NonOrderedField.one
  add := Add.add
  neg := Neg.neg
  sub := Sub.sub
  mul := Mul.mul
  sub_def := NonOrderedField.sub_def
  add_assoc := NonOrderedField.add_assoc
  add_comm := NonOrderedField.add_comm
  zero_add := NonOrderedField.zero_add
  add_zero := NonOrderedField.add_zero
  neg_add_cancel := NonOrderedField.neg_add_cancel
  add_neg_cancel := NonOrderedField.add_neg_cancel
  mul_assoc := NonOrderedField.mul_assoc
  mul_comm := NonOrderedField.mul_comm
  one_mul := NonOrderedField.one_mul
  mul_one := NonOrderedField.mul_one
  left_distrib := NonOrderedField.left_distrib
  right_distrib := NonOrderedField.right_distrib

/-- Bundled objects and morphisms for the categories `CommRing`, `NonOrdFld`, and `OrdFld`. -/
structure m177_CommRingObj : Type (u + 1) where
  Carrier : Type u
  core : m177_CommRingCore Carrier

structure m177_RingHom {R : Type u} {S : Type u}
    (CR : m177_CommRingCore R) (CS : m177_CommRingCore S) : Type u where
  toFun : R → S
  map_zero : toFun CR.zero = CS.zero
  map_one : toFun CR.one = CS.one
  map_add : ∀ a b : R, toFun (CR.add a b) = CS.add (toFun a) (toFun b)
  map_mul : ∀ a b : R, toFun (CR.mul a b) = CS.mul (toFun a) (toFun b)

structure m177_NonOrdFieldObj : Type (u + 1) where
  Carrier : Type u
  inst : NonOrderedField Carrier

instance m177_NonOrdFieldObj.instCarrier (A : m177_NonOrdFieldObj.{u}) :
    NonOrderedField A.Carrier := A.inst

structure m177_FieldHom (K : Type u) [NonOrderedField K] (L : Type v) [NonOrderedField L] : Type (max u v) where
  toFun : K → L
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b : K, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b : K, toFun (a * b) = toFun a * toFun b

structure m177_OrdFieldObj : Type (u + 1) where
  Carrier : Type u
  inst : OrderedField Carrier

instance m177_OrdFieldObj.instCarrier (A : m177_OrdFieldObj.{u}) :
    OrderedField A.Carrier := A.inst

structure m177_OrdFieldHom (F1 : Type u) [OrderedField F1] (F2 : Type u) [OrderedField F2] : Type u where
  toFun : F1 → F2
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b : F1, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b : F1, toFun (a * b) = toFun a * toFun b
  map_lt : ∀ {a b : F1}, a < b → toFun a < toFun b

/-- Zero-axiom Setoid-enriched E-Category `CommRing`. -/
def m177_CommRingECat : m177_ECategory.{u + 1, u} m177_CommRingObj.{u} where
  Hom := fun A B => m177_RingHom A.core B.core
  equiv := fun {A B} (f g : m177_RingHom A.core B.core) => ∀ x, f.toFun x = g.toFun x
  id := fun A =>
    ({ toFun := fun x => x
       map_zero := rfl
       map_one := rfl
       map_add := fun _ _ => rfl
       map_mul := fun _ _ => rfl } : m177_RingHom A.core A.core)
  comp := fun {A B C} (f : m177_RingHom A.core B.core) (g : m177_RingHom B.core C.core) =>
    ({ toFun := fun x => g.toFun (f.toFun x)
       map_zero := (congrArg g.toFun f.map_zero).trans g.map_zero
       map_one := (congrArg g.toFun f.map_one).trans g.map_one
       map_add := fun a b =>
         (congrArg g.toFun (f.map_add a b)).trans (g.map_add (f.toFun a) (f.toFun b))
       map_mul := fun a b =>
         (congrArg g.toFun (f.map_mul a b)).trans (g.map_mul (f.toFun a) (f.toFun b)) } :
      m177_RingHom A.core C.core)
  equiv_refl := fun {_ _} _ _ => rfl
  equiv_symm := fun {_ _} {_ _} h x => (h x).symm
  equiv_trans := fun {_ _} {_ _ _} h1 h2 x => (h1 x).trans (h2 x)
  comp_congr := fun {A B C}
                    {_f1 f2 : m177_RingHom A.core B.core}
                    {g1 _g2 : m177_RingHom B.core C.core} hf hg x =>
    (congrArg g1.toFun (hf x)).trans (hg (f2.toFun x))
  id_comp := fun {_ _} _ _ => rfl
  comp_id := fun {_ _} _ _ => rfl
  assoc := fun {_ _ _ _} _ _ _ _ => rfl

/-- Zero-axiom Setoid-enriched E-Category `NonOrdFld`. -/
def m177_NonOrdFieldECat : m177_ECategory.{u + 1, u} m177_NonOrdFieldObj.{u} where
  Hom := fun A B => m177_FieldHom A.Carrier B.Carrier
  equiv := fun {A B} (f g : m177_FieldHom A.Carrier B.Carrier) => ∀ x, f.toFun x = g.toFun x
  id := fun A =>
    ({ toFun := fun x => x
       map_zero := rfl
       map_one := rfl
       map_add := fun _ _ => rfl
       map_mul := fun _ _ => rfl } : m177_FieldHom A.Carrier A.Carrier)
  comp := fun {A B C} (f : m177_FieldHom A.Carrier B.Carrier)
                      (g : m177_FieldHom B.Carrier C.Carrier) =>
    ({ toFun := fun x => g.toFun (f.toFun x)
       map_zero := (congrArg g.toFun f.map_zero).trans g.map_zero
       map_one := (congrArg g.toFun f.map_one).trans g.map_one
       map_add := fun a b =>
         (congrArg g.toFun (f.map_add a b)).trans (g.map_add (f.toFun a) (f.toFun b))
       map_mul := fun a b =>
         (congrArg g.toFun (f.map_mul a b)).trans (g.map_mul (f.toFun a) (f.toFun b)) } :
      m177_FieldHom A.Carrier C.Carrier)
  equiv_refl := fun {_ _} _ _ => rfl
  equiv_symm := fun {_ _} {_ _} h x => (h x).symm
  equiv_trans := fun {_ _} {_ _ _} h1 h2 x => (h1 x).trans (h2 x)
  comp_congr := fun {A B C}
                    {_f1 f2 : m177_FieldHom A.Carrier B.Carrier}
                    {g1 _g2 : m177_FieldHom B.Carrier C.Carrier} hf hg x =>
    (congrArg g1.toFun (hf x)).trans (hg (f2.toFun x))
  id_comp := fun {_ _} _ _ => rfl
  comp_id := fun {_ _} _ _ => rfl
  assoc := fun {_ _ _ _} _ _ _ _ => rfl

/-- Zero-axiom Setoid-enriched E-Category `OrdFld`. -/
def m177_OrdFieldECat : m177_ECategory.{u + 1, u} m177_OrdFieldObj.{u} where
  Hom := fun A B => m177_OrdFieldHom A.Carrier B.Carrier
  equiv := fun {A B} (f g : m177_OrdFieldHom A.Carrier B.Carrier) => ∀ x, f.toFun x = g.toFun x
  id := fun A =>
    ({ toFun := fun x => x
       map_zero := rfl
       map_one := rfl
       map_add := fun _ _ => rfl
       map_mul := fun _ _ => rfl
       map_lt := fun h => h } : m177_OrdFieldHom A.Carrier A.Carrier)
  comp := fun {A B C} (f : m177_OrdFieldHom A.Carrier B.Carrier)
                      (g : m177_OrdFieldHom B.Carrier C.Carrier) =>
    ({ toFun := fun x => g.toFun (f.toFun x)
       map_zero := (congrArg g.toFun f.map_zero).trans g.map_zero
       map_one := (congrArg g.toFun f.map_one).trans g.map_one
       map_add := fun a b =>
         (congrArg g.toFun (f.map_add a b)).trans (g.map_add (f.toFun a) (f.toFun b))
       map_mul := fun a b =>
         (congrArg g.toFun (f.map_mul a b)).trans (g.map_mul (f.toFun a) (f.toFun b))
       map_lt := fun h => g.map_lt (f.map_lt h) } :
      m177_OrdFieldHom A.Carrier C.Carrier)
  equiv_refl := fun {_ _} _ _ => rfl
  equiv_symm := fun {_ _} {_ _} h x => (h x).symm
  equiv_trans := fun {_ _} {_ _ _} h1 h2 x => (h1 x).trans (h2 x)
  comp_congr := fun {A B C}
                    {_f1 f2 : m177_OrdFieldHom A.Carrier B.Carrier}
                    {g1 _g2 : m177_OrdFieldHom B.Carrier C.Carrier} hf hg x =>
    (congrArg g1.toFun (hf x)).trans (hg (f2.toFun x))
  id_comp := fun {_ _} _ _ => rfl
  comp_id := fun {_ _} _ _ => rfl
  assoc := fun {_ _ _ _} _ _ _ _ => rfl

/-- Faithful forgetful E-Functor `U₁ : OrdFld ⥤ NonOrdFld`. -/
def m177_forgetOrdToNonOrdFunctor :
    m177_EFunctor m177_OrdFieldECat.{u} m177_NonOrdFieldECat.{u} where
  obj := fun A => ⟨A.Carrier, @OrderedField.toNonOrderedField A.Carrier A.inst⟩
  map := fun {A B} (f : m177_OrdFieldHom A.Carrier B.Carrier) =>
    ({ toFun := f.toFun
       map_zero := f.map_zero
       map_one := f.map_one
       map_add := f.map_add
       map_mul := f.map_mul } : m177_FieldHom A.Carrier B.Carrier)
  map_congr := fun {_ _} {_ _} h => h
  map_id := fun _ _ => rfl
  map_comp := fun {_ _ _} _ _ _ => rfl

/-- Faithful forgetful E-Functor `U₂ : NonOrdFld ⥤ CommRing`. -/
def m177_forgetNonOrdToCommRingFunctor :
    m177_EFunctor m177_NonOrdFieldECat.{u} m177_CommRingECat.{u} where
  obj := fun A => ⟨A.Carrier, @m177_nonOrderedToCommRingCore A.Carrier A.inst⟩
  map := fun {A B} (f : m177_FieldHom A.Carrier B.Carrier) =>
    ({ toFun := f.toFun
       map_zero := f.map_zero
       map_one := f.map_one
       map_add := f.map_add
       map_mul := f.map_mul } :
      m177_RingHom (@m177_nonOrderedToCommRingCore A.Carrier A.inst)
                   (@m177_nonOrderedToCommRingCore B.Carrier B.inst))
  map_congr := fun {_ _} {_ _} h => h
  map_id := fun _ _ => rfl
  map_comp := fun {_ _ _} _ _ _ => rfl

/-- **Theorem 177.4 (`m177_forgetful_tower_faithful_and_composable`)**:
    The forgetful hierarchy `OrdFld ⥤ NonOrdFld ⥤ CommRing` is strictly faithful at every stage,
    and their categorical composite `U₂ ∘ U₁ : OrdFld ⥤ CommRing` maps every ordered field directly
    to its underlying root `m177_CommRingCore`. -/
theorem m177_forgetful_tower_faithful_and_composable :
    (∀ {A B : m177_OrdFieldObj.{u}} (f g : m177_OrdFieldECat.Hom A B),
      m177_NonOrdFieldECat.equiv (m177_forgetOrdToNonOrdFunctor.map f)
                                 (m177_forgetOrdToNonOrdFunctor.map g) ↔
      m177_OrdFieldECat.equiv f g) ∧
    (∀ {A B : m177_NonOrdFieldObj.{u}} (f g : m177_NonOrdFieldECat.Hom A B),
      m177_CommRingECat.equiv (m177_forgetNonOrdToCommRingFunctor.map f)
                              (m177_forgetNonOrdToCommRingFunctor.map g) ↔
      m177_NonOrdFieldECat.equiv f g) ∧
    (∀ {A B : m177_OrdFieldObj.{u}} (f : m177_OrdFieldHom A.Carrier B.Carrier) (x : A.Carrier),
      m177_RingHom.toFun
        ((m177_compEFunctor m177_forgetOrdToNonOrdFunctor
                            m177_forgetNonOrdToCommRingFunctor).map f) x = f.toFun x) :=
  ⟨fun _ _ => ⟨fun h => h, fun h => h⟩,
   fun _ _ => ⟨fun h => h, fun h => h⟩,
   fun _ _ => rfl⟩

/-- **Theorem 177.5 (`m177_fieldHom_preserves_neg_sub_nonzero_and_inv`)**:
    Every `m177_FieldHom K L` preserves additive inverses, subtraction, non-vanishing (`a ≠ 0 → f a ≠ 0`),
    and multiplicative inverses (`a ≠ 0 → f (inv a) = inv (f a)`). -/
theorem m177_fieldHom_preserves_neg_sub_nonzero_and_inv
    {K : Type u} [NonOrderedField K] {L : Type v} [NonOrderedField L]
    (f : m177_FieldHom K L) :
    (∀ a : K, f.toFun (-a) = -(f.toFun a)) ∧
    (∀ a b : K, f.toFun (a - b) = f.toFun a - f.toFun b) ∧
    (∀ {a : K}, a ≠ 0 → f.toFun a ≠ 0) ∧
    (∀ {a : K}, a ≠ 0 → f.toFun (NonOrderedField.inv a) = NonOrderedField.inv (f.toFun a)) := by
  have h_neg : ∀ a : K, f.toFun (-a) = -(f.toFun a) := by
    intro a
    apply NonOrderedField.eq_neg_of_add_eq_zero
    calc f.toFun a + f.toFun (-a)
      _ = f.toFun (a + (-a)) := (f.map_add a (-a)).symm
      _ = f.toFun 0 := congrArg f.toFun (p02_nof_add_neg_cancel a)
      _ = 0 := f.map_zero
  have h_sub : ∀ a b : K, f.toFun (a - b) = f.toFun a - f.toFun b := by
    intro a b
    calc f.toFun (a - b)
      _ = f.toFun (a + (-b)) := congrArg f.toFun (NonOrderedField.sub_def a b)
      _ = f.toFun a + f.toFun (-b) := f.map_add a (-b)
      _ = f.toFun a + (-(f.toFun b)) := congrArg (fun y => f.toFun a + y) (h_neg b)
      _ = f.toFun a - f.toFun b := (NonOrderedField.sub_def (f.toFun a) (f.toFun b)).symm
  have h_nz : ∀ {a : K}, a ≠ 0 → f.toFun a ≠ 0 := by
    intro a ha hfa0
    have h1 : (1 : L) = 0 := by
      calc (1 : L)
        _ = f.toFun 1 := f.map_one.symm
        _ = f.toFun (a * NonOrderedField.inv a) := congrArg f.toFun (p02_nof_mul_inv_cancel ha).symm
        _ = f.toFun a * f.toFun (NonOrderedField.inv a) := f.map_mul a (NonOrderedField.inv a)
        _ = 0 * f.toFun (NonOrderedField.inv a) := by rw [hfa0]
        _ = 0 := NonOrderedField.zero_mul _
    exact NonOrderedField.one_ne_zero h1
  have h_inv : ∀ {a : K}, a ≠ 0 →
      f.toFun (NonOrderedField.inv a) = NonOrderedField.inv (f.toFun a) := by
    intro a ha
    apply NonOrderedField.eq_inv_of_mul_eq_one
    calc f.toFun a * f.toFun (NonOrderedField.inv a)
      _ = f.toFun (a * NonOrderedField.inv a) := (f.map_mul a (NonOrderedField.inv a)).symm
      _ = f.toFun 1 := congrArg f.toFun (p02_nof_mul_inv_cancel ha)
      _ = 1 := f.map_one
  exact ⟨h_neg, h_sub, h_nz, h_inv⟩

/-- **Theorem 177.6 (`m177_fieldHom_from_ordered_field_injective`)**:
    Constructive injectivity (`0 Classical.choice`): any `m177_FieldHom F K` from an `[OrderedField F]`
    into any `[NonOrderedField K]` satisfies `f a = f b → a = b`. -/
theorem m177_fieldHom_from_ordered_field_injective
    {F : Type u} [OrderedField F] {K : Type v} [NonOrderedField K]
    (f : m177_FieldHom F K) {a b : F} (h : f.toFun a = f.toFun b) :
    a = b := by
  have hbase := m177_fieldHom_preserves_neg_sub_nonzero_and_inv f
  have hdiff0 : f.toFun (a - b) = 0 := by
    rw [hbase.2.1 a b, h, NonOrderedField.sub_self]
  cases OrderedField.lt_trichotomy a b with
  | inl hlt =>
    have hne : a - b ≠ 0 := by
      intro hab0
      have heq : a = b := NonOrderedField.sub_eq_zero_iff.mp hab0
      rw [heq] at hlt
      exact OrderedField.lt_irrefl b hlt
    exact False.elim (hbase.2.2.1 hne hdiff0)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hne : a - b ≠ 0 := by
        intro hab0
        exact ne_of_gt hgt (NonOrderedField.sub_eq_zero_iff.mp hab0)
      exact False.elim (hbase.2.2.1 hne hdiff0)


/-! ### Part 3: Quadratic Extension Functor `ComplexExt : OrdFld ⥤ NonOrdFld`, Universal Property & `GF5` Categoricity -/

/-- Action of `ComplexExt` on `OrdFld` morphisms: lifts `φ : F1 →+*o F2` componentwise
    to a field homomorphism `ComplexExt F1 →+* ComplexExt F2`. -/
def m177_complexExtMap {F1 : Type u} [OrderedField F1] {F2 : Type u} [OrderedField F2]
    (φ : m177_OrdFieldHom F1 F2) : m177_FieldHom (ComplexExt F1) (ComplexExt F2) where
  toFun := fun z => ⟨φ.toFun z.re, φ.toFun z.im⟩
  map_zero := ComplexExt.ext φ.map_zero φ.map_zero
  map_one := ComplexExt.ext φ.map_one φ.map_zero
  map_add := fun z w => ComplexExt.ext (φ.map_add z.re w.re) (φ.map_add z.im w.im)
  map_mul := fun z w => by
    have hsub : ∀ a b : F1, φ.toFun (a - b) = φ.toFun a - φ.toFun b :=
      (m177_fieldHom_preserves_neg_sub_nonzero_and_inv
        ({ toFun := φ.toFun
           map_zero := φ.map_zero
           map_one := φ.map_one
           map_add := φ.map_add
           map_mul := φ.map_mul } : m177_FieldHom F1 F2)).2.1
    apply ComplexExt.ext
    · show φ.toFun (z.re * w.re - z.im * w.im) =
           φ.toFun z.re * φ.toFun w.re - φ.toFun z.im * φ.toFun w.im
      rw [hsub, φ.map_mul, φ.map_mul]
    · show φ.toFun (z.re * w.im + z.im * w.re) =
           φ.toFun z.re * φ.toFun w.im + φ.toFun z.im * φ.toFun w.re
      rw [φ.map_add, φ.map_mul, φ.map_mul]

/-- The quadratic complex-extension E-Functor `ComplexExt : OrdFld ⥤ NonOrdFld`. -/
def m177_ComplexExtFunctor :
    m177_EFunctor m177_OrdFieldECat.{u} m177_NonOrdFieldECat.{u} where
  obj := fun A => ⟨ComplexExt A.Carrier, ComplexExt.instNonOrderedField⟩
  map := fun {A B} (φ : m177_OrdFieldHom A.Carrier B.Carrier) => m177_complexExtMap φ
  map_congr := fun {_ _} {_ _} h z => ComplexExt.ext (h z.re) (h z.im)
  map_id := fun _ _ => ComplexExt.ext rfl rfl
  map_comp := fun {_ _ _} _ _ _ => ComplexExt.ext rfl rfl

/-- Galois conjugation `conj` as an involutive E-Natural Transformation `ComplexExt ⟹ ComplexExt`. -/
def m177_conjNatTrans :
    m177_ENatTrans m177_ComplexExtFunctor.{u} m177_ComplexExtFunctor.{u} where
  app := fun A =>
    ({ toFun := ComplexExt.conj
       map_zero := ComplexExt.conj_zero
       map_one := ComplexExt.conj_one
       map_add := ComplexExt.conj_add
       map_mul := ComplexExt.conj_mul } :
      m177_FieldHom (ComplexExt A.Carrier) (ComplexExt A.Carrier))
  naturality := fun {A B} (φ : m177_OrdFieldHom A.Carrier B.Carrier) (z : ComplexExt A.Carrier) =>
    let hneg : ∀ a : A.Carrier, φ.toFun (-a) = -(φ.toFun a) :=
      (m177_fieldHom_preserves_neg_sub_nonzero_and_inv
        ({ toFun := φ.toFun
           map_zero := φ.map_zero
           map_one := φ.map_one
           map_add := φ.map_add
           map_mul := φ.map_mul } : m177_FieldHom A.Carrier B.Carrier)).1
    ComplexExt.ext rfl (hneg z.im).symm

/-- Galois conjugation `conj` packaged as a self-inverse E-Natural Isomorphism `ComplexExt ≅ ComplexExt`. -/
def m177_conjNatIso :
    m177_ENatIso m177_ComplexExtFunctor.{u} m177_ComplexExtFunctor.{u} where
  forward := m177_conjNatTrans
  backward := m177_conjNatTrans
  forward_backward := fun _ z => ComplexExt.conj_conj z
  backward_forward := fun _ z => ComplexExt.conj_conj z

/-- Canonical base-field embedding `ofReal : U₁ ⟹ ComplexExt`. -/
def m177_ofRealNatTrans :
    m177_ENatTrans m177_forgetOrdToNonOrdFunctor.{u} m177_ComplexExtFunctor.{u} where
  app := fun A =>
    ({ toFun := ComplexExt.ofReal
       map_zero := rfl
       map_one := rfl
       map_add := ComplexExt.ofReal_add
       map_mul := ComplexExt.ofReal_mul } :
      m177_FieldHom A.Carrier (ComplexExt A.Carrier))
  naturality := fun {A B} (φ : m177_OrdFieldHom A.Carrier B.Carrier) _ =>
    ComplexExt.ext rfl φ.map_zero.symm

/-- Universal mediating field homomorphism `(ComplexExt F →+* K)` induced by any field
    homomorphism `φ : F →+* K` into a `[NonOrderedField K]` equipped with an imaginary root `j * j = -1`. -/
def m177_complexUniversalLift {F : Type u} [OrderedField F] {K : Type u} [NonOrderedField K]
    (φ : m177_FieldHom F K) (j : K) (hj : j * j = -(1 : K)) :
    m177_FieldHom (ComplexExt F) K where
  toFun := fun z => φ.toFun z.re + φ.toFun z.im * j
  map_zero := by
    show φ.toFun 0 + φ.toFun 0 * j = 0
    rw [φ.map_zero, NonOrderedField.zero_mul, p02_nof_add_zero]
  map_one := by
    show φ.toFun 1 + φ.toFun 0 * j = 1
    rw [φ.map_one, φ.map_zero, NonOrderedField.zero_mul, p02_nof_add_zero]
  map_add := fun z w => by
    show φ.toFun (z.re + w.re) + φ.toFun (z.im + w.im) * j =
         (φ.toFun z.re + φ.toFun z.im * j) + (φ.toFun w.re + φ.toFun w.im * j)
    rw [φ.map_add, φ.map_add, NonOrderedField.right_distrib]
    exact NonOrderedField.add_add_add_comm _ _ _ _
  map_mul := fun z w => by
    have hsub := (m177_fieldHom_preserves_neg_sub_nonzero_and_inv φ).2.1
    show φ.toFun (z.re * w.re - z.im * w.im) + φ.toFun (z.re * w.im + z.im * w.re) * j =
         (φ.toFun z.re + φ.toFun z.im * j) * (φ.toFun w.re + φ.toFun w.im * j)
    let a := φ.toFun z.re
    let b := φ.toFun z.im
    let c := φ.toFun w.re
    let d := φ.toFun w.im
    rw [hsub, φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul]
    change (a * c - b * d) + (a * d + b * c) * j = (a + b * j) * (c + d * j)
    have hbj_dj : (b * j) * (d * j) = -(b * d) := by
      calc (b * j) * (d * j)
        _ = (b * d) * (j * j) := NonOrderedField.mul_mul_mul_comm b j d j
        _ = (b * d) * (-(1 : K)) := by rw [hj]
        _ = -((b * d) * 1) := NonOrderedField.mul_neg (b * d) 1
        _ = -(b * d) := by rw [p02_nof_mul_one]
    have ha_dj : a * (d * j) = (a * d) * j := (NonOrderedField.mul_assoc a d j).symm
    have hbj_c : (b * j) * c = (b * c) * j := by
      calc (b * j) * c
        _ = b * (j * c) := NonOrderedField.mul_assoc b j c
        _ = b * (c * j) := by rw [NonOrderedField.mul_comm j c]
        _ = (b * c) * j := (NonOrderedField.mul_assoc b c j).symm
    apply Eq.symm
    calc (a + b * j) * (c + d * j)
      _ = (a * c + a * (d * j)) + ((b * j) * c + (b * j) * (d * j)) := by
        rw [NonOrderedField.bilinear_four_term_identity, NonOrderedField.add_assoc]
      _ = (a * c + (-(b * d))) + ((a * d) * j + (b * c) * j) := by
        rw [hbj_dj, ha_dj, hbj_c,
            NonOrderedField.add_comm ((b * c) * j) (-(b * d)),
            NonOrderedField.add_add_add_comm (a * c) ((a * d) * j) (-(b * d)) ((b * c) * j)]
      _ = (a * c - b * d) + (a * d + b * c) * j := by
        rw [← NonOrderedField.sub_eq_add_neg, ← NonOrderedField.right_distrib]

/-- **Theorem 177.7 (`m177_complexExt_universal_property`)**:
    **Universal Property of `ComplexExt F` as Initial `(F, j² + 1 = 0)`-Algebra**:
    For EVERY `[OrderedField F]`, `[NonOrderedField K]`, base field homomorphism `φ : F →+* K`,
    and root `j : K` satisfying `j * j = -1`:
    1. `ψ := m177_complexUniversalLift φ j hj` satisfies `ψ (ofReal x) = φ x` and `ψ I = j`;
    2. **Uniqueness**: ANY field homomorphism `ψ' : ComplexExt F →+* K` satisfying
       `∀ x, ψ' (ofReal x) = φ x` and `ψ' I = j` agrees pointwise (`∀ z, ψ' z = ψ z`) with `ψ`! -/
theorem m177_complexExt_universal_property
    {F : Type u} [OrderedField F] {K : Type u} [NonOrderedField K]
    (φ : m177_FieldHom F K) (j : K) (hj : j * j = -(1 : K)) :
    let ψ := m177_complexUniversalLift φ j hj
    (∀ x : F, ψ.toFun (ComplexExt.ofReal x) = φ.toFun x) ∧
    ψ.toFun ComplexExt.I = j ∧
    (∀ ψ' : m177_FieldHom (ComplexExt F) K,
      (∀ x : F, ψ'.toFun (ComplexExt.ofReal x) = φ.toFun x) →
      ψ'.toFun ComplexExt.I = j →
      ∀ z : ComplexExt F, ψ'.toFun z = ψ.toFun z) := by
  intro ψ
  have h_real : ∀ x : F, ψ.toFun (ComplexExt.ofReal x) = φ.toFun x := by
    intro x
    show φ.toFun x + φ.toFun 0 * j = φ.toFun x
    rw [φ.map_zero, NonOrderedField.zero_mul, p02_nof_add_zero]
  have h_I : ψ.toFun ComplexExt.I = j := by
    show φ.toFun 0 + φ.toFun 1 * j = j
    rw [φ.map_zero, φ.map_one, p02_nof_one_mul, p02_nof_zero_add]
  refine ⟨h_real, h_I, ?_⟩
  intro ψ' h_real' h_I' z
  calc ψ'.toFun z
    _ = ψ'.toFun (ComplexExt.ofReal z.re + ComplexExt.ofReal z.im * ComplexExt.I) := by
      rw [ComplexExt.decomp_re_im z]
    _ = ψ'.toFun (ComplexExt.ofReal z.re) +
        ψ'.toFun (ComplexExt.ofReal z.im) * ψ'.toFun ComplexExt.I := by
      rw [ψ'.map_add, ψ'.map_mul]
    _ = φ.toFun z.re + φ.toFun z.im * j := by
      rw [h_real' z.re, h_real' z.im, h_I']
    _ = ψ.toFun z := rfl

/-- Canonical prime-characteristic map `GF5 → K` into any characteristic-5 `[NonOrderedField K]`. -/
def m177_gf5PrimeMap {K : Type u} [NonOrderedField K] : GF5 → K
  | .z0 => 0
  | .z1 => 1
  | .z2 => 1 + 1
  | .z3 => (1 + 1) + 1
  | .z4 => ((1 + 1) + 1) + 1

/-- **Theorem 177.8 (`m177_gf5_model_theoretic_categoricity`)**:
    **Model-Theoretic Categoricity of `GF5` (`𝔽₅`)**:
    For ANY `[NonOrderedField K]` of characteristic 5 (`((((1 : K) + 1) + 1) + 1) + 1 = 0`),
    `m177_gf5PrimeMap` is an injective unital field homomorphism `GF5 →+* K` and is the UNIQUE
    field homomorphism `GF5 →+* K` (`∀ ψ, ∀ x, ψ x = m177_gf5PrimeMap x`); hence any 5-element
    `NonOrderedField` exhausted by `{0, 1, 2, 3, 4}` is canonically isomorphic to `GF5`! -/
theorem m177_gf5_model_theoretic_categoricity
    {K : Type u} [NonOrderedField K]
    (h_char5 : ((((1 : K) + 1) + 1) + 1) + 1 = 0) :
    let ι : GF5 → K := m177_gf5PrimeMap
    (∀ a b : GF5, ι (a + b) = ι a + ι b) ∧
    (∀ a b : GF5, ι (a * b) = ι a * ι b) ∧
    (∀ {a b : GF5}, ι a = ι b → a = b) ∧
    (∀ ψ : m177_FieldHom GF5 K, ∀ x : GF5, ψ.toFun x = ι x) := by
  intro ι
  have h5_zero : ((((1 : K) + 1) + 1) + 1) + 1 = 0 := h_char5
  have h6_eq_1 : (((((1 : K) + 1) + 1) + 1) + 1) + 1 = 1 := by
    rw [h5_zero, p02_nof_zero_add]
  have h7_eq_2 : ((((((1 : K) + 1) + 1) + 1) + 1) + 1) + 1 = 1 + 1 := by
    rw [h6_eq_1]
  have h8_eq_3 : (((((((1 : K) + 1) + 1) + 1) + 1) + 1) + 1) + 1 = (1 + 1) + 1 := by
    rw [h7_eq_2]
  have h_step2 : ∀ u : K, u + (1 + 1) = (u + 1) + 1 :=
    fun u => (NonOrderedField.add_assoc u 1 1).symm
  have h_step3 : ∀ u : K, u + ((1 + 1) + 1) = ((u + 1) + 1) + 1 := by
    intro u
    rw [← NonOrderedField.add_assoc u (1 + 1) 1, h_step2 u]
  have h_step4 : ∀ u : K, u + (((1 + 1) + 1) + 1) = (((u + 1) + 1) + 1) + 1 := by
    intro u
    rw [← NonOrderedField.add_assoc u ((1 + 1) + 1) 1, h_step3 u]
  have h_add : ∀ a b : GF5, ι (a + b) = ι a + ι b := fun a b =>
    match a, b with
    | .z0, b => by cases b <;> exact (p02_nof_zero_add _).symm
    | .z1, .z0 => (p02_nof_add_zero (ι .z1)).symm
    | .z2, .z0 => (p02_nof_add_zero (ι .z2)).symm
    | .z3, .z0 => (p02_nof_add_zero (ι .z3)).symm
    | .z4, .z0 => (p02_nof_add_zero (ι .z4)).symm
    | .z1, .z1 => rfl
    | .z2, .z1 => rfl
    | .z3, .z1 => rfl
    | .z4, .z1 => h5_zero.symm
    | .z1, .z2 => (h_step2 1).symm
    | .z2, .z2 => (h_step2 (1 + 1)).symm
    | .z3, .z2 => ((h_step2 ((1 + 1) + 1)).trans h5_zero).symm
    | .z4, .z2 => ((h_step2 (((1 + 1) + 1) + 1)).trans h6_eq_1).symm
    | .z1, .z3 => (h_step3 1).symm
    | .z2, .z3 => ((h_step3 (1 + 1)).trans h5_zero).symm
    | .z3, .z3 => ((h_step3 ((1 + 1) + 1)).trans h6_eq_1).symm
    | .z4, .z3 => ((h_step3 (((1 + 1) + 1) + 1)).trans h7_eq_2).symm
    | .z1, .z4 => ((h_step4 1).trans h5_zero).symm
    | .z2, .z4 => ((h_step4 (1 + 1)).trans h6_eq_1).symm
    | .z3, .z4 => ((h_step4 ((1 + 1) + 1)).trans h7_eq_2).symm
    | .z4, .z4 => ((h_step4 (((1 + 1) + 1) + 1)).trans h8_eq_3).symm
  let h_hom : m177_FieldHom GF5 K :=
    { toFun := ι
      map_zero := rfl
      map_one := rfl
      map_add := h_add
      map_mul := fun a b => by
        cases a with
        | z0 => exact (NonOrderedField.zero_mul (ι b)).symm
        | z1 => exact (p02_nof_one_mul (ι b)).symm
        | z2 =>
          have h2b : GF5.z2 * b = b + b := by cases b <;> rfl
          rw [h2b, h_add b b]
          show ι b + ι b = ((1 : K) + 1) * ι b
          rw [NonOrderedField.right_distrib, p02_nof_one_mul]
        | z3 =>
          have h3b : GF5.z3 * b = (b + b) + b := by cases b <;> rfl
          rw [h3b, h_add (b + b) b, h_add b b]
          show (ι b + ι b) + ι b = (((1 : K) + 1) + 1) * ι b
          rw [NonOrderedField.right_distrib, NonOrderedField.right_distrib, p02_nof_one_mul]
        | z4 =>
          have h4b : GF5.z4 * b = ((b + b) + b) + b := by cases b <;> rfl
          rw [h4b, h_add ((b + b) + b) b, h_add (b + b) b, h_add b b]
          show ((ι b + ι b) + ι b) + ι b = ((((1 : K) + 1) + 1) + 1) * ι b
          rw [NonOrderedField.right_distrib, NonOrderedField.right_distrib,
              NonOrderedField.right_distrib, p02_nof_one_mul] }
  have h_nz : ∀ {x : GF5}, x ≠ 0 → ι x ≠ 0 :=
    (m177_fieldHom_preserves_neg_sub_nonzero_and_inv h_hom).2.2.1
  have h_sub : ∀ a b : GF5, ι (a - b) = ι a - ι b :=
    (m177_fieldHom_preserves_neg_sub_nonzero_and_inv h_hom).2.1
  have h_inj : ∀ {a b : GF5}, ι a = ι b → a = b := by
    intro a b hab
    have hd0 : ι (a - b) = 0 := by
      rw [h_sub a b, hab, NonOrderedField.sub_self]
    cases a <;> cases b
    all_goals
      try rfl
      try (exact False.elim (h_nz (fun hc => GF5.noConfusion hc) hd0))
  have h_uniq : ∀ ψ : m177_FieldHom GF5 K, ∀ x : GF5, ψ.toFun x = ι x := by
    intro ψ x
    cases x with
    | z0 => exact ψ.map_zero
    | z1 => exact ψ.map_one
    | z2 =>
      change ψ.toFun ((1 : GF5) + 1) = (1 : K) + 1
      rw [ψ.map_add, ψ.map_one]
    | z3 =>
      change ψ.toFun (((1 : GF5) + 1) + 1) = ((1 : K) + 1) + 1
      rw [ψ.map_add, ψ.map_add, ψ.map_one]
    | z4 =>
      change ψ.toFun ((((1 : GF5) + 1) + 1) + 1) = (((1 : K) + 1) + 1) + 1
      rw [ψ.map_add, ψ.map_add, ψ.map_add, ψ.map_one]
  exact ⟨h_add, h_hom.map_mul, h_inj, h_uniq⟩


/-! ### Part 4: Category of Directed Circuit Graphs & Functorial Cochain / Divergence Adjointness over `NonOrderedField K` -/

/-- Bundled finite directed circuit graph object `(V, E, G)`. -/
structure m177_CircuitGraphObj : Type where
  V : Nat
  E : Nat
  graph : CircuitGraph V E

/-- Morphism of directed circuit graphs `f : G₁ → G₂` preserving source and destination incidence. -/
structure m177_CircuitGraphHom (G1 G2 : m177_CircuitGraphObj) : Type where
  mapV : Fin G1.V → Fin G2.V
  mapE : Fin G1.E → Fin G2.E
  comm_src : ∀ e : Fin G1.E, G2.graph.src (mapE e) = mapV (G1.graph.src e)
  comm_dst : ∀ e : Fin G1.E, G2.graph.dst (mapE e) = mapV (G1.graph.dst e)

/-- Zero-axiom Setoid-enriched E-Category `CircGraph` of finite directed circuit graphs. -/
def m177_CircuitGraphECat : m177_ECategory.{0, 0} m177_CircuitGraphObj where
  Hom := m177_CircuitGraphHom
  equiv := fun {G1 G2} (f g : m177_CircuitGraphHom G1 G2) =>
    (∀ v, f.mapV v = g.mapV v) ∧ (∀ e, f.mapE e = g.mapE e)
  id := fun G =>
    ({ mapV := fun v => v
       mapE := fun e => e
       comm_src := fun _ => rfl
       comm_dst := fun _ => rfl } : m177_CircuitGraphHom G G)
  comp := fun {G1 G2 G3} (f : m177_CircuitGraphHom G1 G2) (g : m177_CircuitGraphHom G2 G3) =>
    ({ mapV := fun v => g.mapV (f.mapV v)
       mapE := fun e => g.mapE (f.mapE e)
       comm_src := fun e => (g.comm_src (f.mapE e)).trans (congrArg g.mapV (f.comm_src e))
       comm_dst := fun e => (g.comm_dst (f.mapE e)).trans (congrArg g.mapV (f.comm_dst e)) } :
      m177_CircuitGraphHom G1 G3)
  equiv_refl := fun {_ _} _ => ⟨fun _ => rfl, fun _ => rfl⟩
  equiv_symm := fun {_ _} {_ _} h => ⟨fun v => (h.1 v).symm, fun e => (h.2 e).symm⟩
  equiv_trans := fun {_ _} {_ _ _} h1 h2 =>
    ⟨fun v => (h1.1 v).trans (h2.1 v), fun e => (h1.2 e).trans (h2.2 e)⟩
  comp_congr := fun {G1 G2 G3}
                    {_f1 f2 : m177_CircuitGraphHom G1 G2}
                    {g1 _g2 : m177_CircuitGraphHom G2 G3} hf hg =>
    ⟨fun v => (congrArg g1.mapV (hf.1 v)).trans (hg.1 (f2.mapV v)),
     fun e => (congrArg g1.mapE (hf.2 e)).trans (hg.2 (f2.mapE e))⟩
  id_comp := fun {_ _} _ => ⟨fun _ => rfl, fun _ => rfl⟩
  comp_id := fun {_ _} _ => ⟨fun _ => rfl, fun _ => rfl⟩
  assoc := fun {_ _ _ _} _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-- Contravariant 0-cochain potential pullback `f⁰*(phi₂) = phi₂ ∘ f.mapV` and
    1-cochain branch-voltage pullback `f¹*(v₂) = v₂ ∘ f.mapE` over any `[NonOrderedField K]`. -/
def m177_pullbackPot {K : Type u} {G1 G2 : m177_CircuitGraphObj}
    (f : m177_CircuitGraphHom G1 G2) (phi2 : Fin G2.V → K) : Fin G1.V → K :=
  fun v => phi2 (f.mapV v)

def m177_pullbackEdge {K : Type u} {G1 G2 : m177_CircuitGraphObj}
    (f : m177_CircuitGraphHom G1 G2) (x2 : Fin G2.E → K) : Fin G1.E → K :=
  fun e => x2 (f.mapE e)

/-- Covariant 1-chain branch-current pushforward `(f₁_* i₁)(e₂) = ∑_{f(e₁) = e₂} i₁(e₁)` and
    0-chain nodal-charge pushforward `(f₀_* q₁)(v₂) = ∑_{f(v₁) = v₂} q₁(v₁)` over `[NonOrderedField K]`. -/
def m177_pushforwardCurrent {K : Type u} [NonOrderedField K] {G1 G2 : m177_CircuitGraphObj}
    (f : m177_CircuitGraphHom G1 G2) (i1 : Fin G1.E → K) : Fin G2.E → K :=
  fun e2 => m175_nof_finSum G1.E (fun e1 => if f.mapE e1 = e2 then i1 e1 else 0)

def m177_pushforwardNode {K : Type u} [NonOrderedField K] {G1 G2 : m177_CircuitGraphObj}
    (f : m177_CircuitGraphHom G1 G2) (q1 : Fin G1.V → K) : Fin G2.V → K :=
  fun v2 => m175_nof_finSum G1.V (fun v1 => if f.mapV v1 = v2 then q1 v1 else 0)

/-- **Theorem 177.9 (`m177_cochain_pullback_naturality_and_pushforward_adjoint_kcl`)**:
    **Functorial Cochain Naturality & Pushforward–Pullback KCL / Tellegen Adjointness over `NonOrderedField K`**:
    For ANY graph morphism `f : G₁ → G₂` and ANY `[NonOrderedField K]`:
    1. **Coboundary Naturality**: `d_{G₁}(f⁰* phi₂) = f¹*(d_{G₂} phi₂)` (KVL potential differences commute with graph morphisms),
    2. **Edge Pullback–Pushforward Adjointness**: `⟨f¹* v₂, i₁⟩_{E₁} = ⟨v₂, f₁_* i₁⟩_{E₂}`,
    3. **Vertex Pullback–Pushforward Adjointness**: `⟨f⁰* phi₂, q₁⟩_{V₁} = ⟨phi₂, f₀_* q₁⟩_{V₂}`,
    4. **Functorial KCL Preservation**: if `i₁` obeys KCL on `G₁` (`∀ v₁, div_{G₁} i₁ v₁ = 0`), then for EVERY
       potential field `phi₂` on `G₂`, the pushed-forward current `f₁_* i₁` is Tellegen-orthogonal to `d_{G₂} phi₂`
       (`⟨d_{G₂} phi₂, f₁_* i₁⟩_{E₂} = 0`)! -/
theorem m177_cochain_pullback_naturality_and_pushforward_adjoint_kcl
    {K : Type u} [NonOrderedField K] {G1 G2 : m177_CircuitGraphObj}
    (f : m177_CircuitGraphHom G1 G2) :
    (∀ (phi2 : Fin G2.V → K) (e1 : Fin G1.E),
      m175_nof_coboundary G1.graph (m177_pullbackPot f phi2) e1 =
      m177_pullbackEdge f (m175_nof_coboundary G2.graph phi2) e1) ∧
    (∀ (v2 : Fin G2.E → K) (i1 : Fin G1.E → K),
      m175_nof_dot (m177_pullbackEdge f v2) i1 =
      m175_nof_dot v2 (m177_pushforwardCurrent f i1)) ∧
    (∀ (phi2 : Fin G2.V → K) (q1 : Fin G1.V → K),
      m175_nof_dot (m177_pullbackPot f phi2) q1 =
      m175_nof_dot phi2 (m177_pushforwardNode f q1)) ∧
    (∀ (phi2 : Fin G2.V → K) (i1 : Fin G1.E → K),
      (∀ v1 : Fin G1.V, m175_nof_divergence G1.graph i1 v1 = 0) →
      m175_nof_dot (m175_nof_coboundary G2.graph phi2) (m177_pushforwardCurrent f i1) = 0) := by
  have h_nat : ∀ (phi2 : Fin G2.V → K) (e1 : Fin G1.E),
      m175_nof_coboundary G1.graph (m177_pullbackPot f phi2) e1 =
      m177_pullbackEdge f (m175_nof_coboundary G2.graph phi2) e1 := by
    intro phi2 e1
    show phi2 (f.mapV (G1.graph.src e1)) - phi2 (f.mapV (G1.graph.dst e1)) =
         phi2 (G2.graph.src (f.mapE e1)) - phi2 (G2.graph.dst (f.mapE e1))
    rw [f.comm_src e1, f.comm_dst e1]
  have h_adjE : ∀ (v2 : Fin G2.E → K) (i1 : Fin G1.E → K),
      m175_nof_dot (m177_pullbackEdge f v2) i1 =
      m175_nof_dot v2 (m177_pushforwardCurrent f i1) := by
    intro v2 i1
    apply Eq.symm
    calc m175_nof_dot v2 (m177_pushforwardCurrent f i1)
      _ = m175_nof_finSum G2.E (fun e2 =>
            m175_nof_finSum G1.E (fun e1 =>
              if f.mapE e1 = e2 then v2 e2 * i1 e1 else 0)) := by
        apply m175_nof_finSum_congr
        intro e2
        calc v2 e2 * m177_pushforwardCurrent f i1 e2
          _ = m175_nof_finSum G1.E (fun e1 =>
                v2 e2 * (if f.mapE e1 = e2 then i1 e1 else 0)) :=
            m175_nof_mul_finSum G1.E (v2 e2) _
          _ = m175_nof_finSum G1.E (fun e1 =>
                if f.mapE e1 = e2 then v2 e2 * i1 e1 else 0) :=
            m175_nof_finSum_congr (fun e1 => NonOrderedField.mul_ite_zero _ _ _)
      _ = m175_nof_finSum G1.E (fun e1 =>
            m175_nof_finSum G2.E (fun e2 =>
              if f.mapE e1 = e2 then v2 e2 * i1 e1 else 0)) :=
        m175_nof_finSum_comm G2.E G1.E _
      _ = m175_nof_dot (m177_pullbackEdge f v2) i1 :=
        m175_nof_finSum_congr (fun e1 =>
          m175_nof_finSum_ite_eq G2.E (f.mapE e1) (fun e2 => v2 e2 * i1 e1))
  have h_adjV : ∀ (phi2 : Fin G2.V → K) (q1 : Fin G1.V → K),
      m175_nof_dot (m177_pullbackPot f phi2) q1 =
      m175_nof_dot phi2 (m177_pushforwardNode f q1) := by
    intro phi2 q1
    apply Eq.symm
    calc m175_nof_dot phi2 (m177_pushforwardNode f q1)
      _ = m175_nof_finSum G2.V (fun v2 =>
            m175_nof_finSum G1.V (fun v1 =>
              if f.mapV v1 = v2 then phi2 v2 * q1 v1 else 0)) := by
        apply m175_nof_finSum_congr
        intro v2
        calc phi2 v2 * m177_pushforwardNode f q1 v2
          _ = m175_nof_finSum G1.V (fun v1 =>
                phi2 v2 * (if f.mapV v1 = v2 then q1 v1 else 0)) :=
            m175_nof_mul_finSum G1.V (phi2 v2) _
          _ = m175_nof_finSum G1.V (fun v1 =>
                if f.mapV v1 = v2 then phi2 v2 * q1 v1 else 0) :=
            m175_nof_finSum_congr (fun v1 => NonOrderedField.mul_ite_zero _ _ _)
      _ = m175_nof_finSum G1.V (fun v1 =>
            m175_nof_finSum G2.V (fun v2 =>
              if f.mapV v1 = v2 then phi2 v2 * q1 v1 else 0)) :=
        m175_nof_finSum_comm G2.V G1.V _
      _ = m175_nof_dot (m177_pullbackPot f phi2) q1 :=
        m175_nof_finSum_congr (fun v1 =>
          m175_nof_finSum_ite_eq G2.V (f.mapV v1) (fun v2 => phi2 v2 * q1 v1))
  refine ⟨h_nat, h_adjE, h_adjV, ?_⟩
  intro phi2 i1 h_kcl1
  rw [← h_adjE (m175_nof_coboundary G2.graph phi2) i1]
  calc m175_nof_dot (m177_pullbackEdge f (m175_nof_coboundary G2.graph phi2)) i1
    _ = m175_nof_dot (m175_nof_coboundary G1.graph (m177_pullbackPot f phi2)) i1 :=
      m175_nof_finSum_congr (fun e1 => by rw [← h_nat phi2 e1])
    _ = m175_nof_dot (m177_pullbackPot f phi2) (m175_nof_divergence G1.graph i1) :=
      m175_nof_discrete_green_gauss G1.graph (m177_pullbackPot f phi2) i1
    _ = 0 := m175_nof_dot_zero_right _ _ h_kcl1

/-! ### Part 5: Symmetric Monoidal Category of Open `N`-Port Multiphysics Networks & Single-Theorem Arbitrary-`N`-Port Architecture Synthesis -/

private theorem p05_dite_true {α : Type u} {P : Prop} [inst : Decidable P]
    (hP : P) (t : P → α) (e : ¬ P → α) :
    (if h : P then t h else e h) = t hP := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnot => exact False.elim (hnot hP)

private theorem p05_dite_false {α : Type u} {P : Prop} [inst : Decidable P]
    (hnP : ¬ P) (t : P → α) (e : ¬ P → α) :
    (if h : P then t h else e h) = e hnP := by
  cases inst with
  | isTrue hP => exact False.elim (hnP hP)
  | isFalse _ => rfl

/-- Explicit choice-free block concatenation `(x ⊕ y) : Fin (m + n) → α` on finite port vectors
    via decidable `Nat` index comparison (`0 Quot.sound`, `0 Classical.choice`, `0 propext`). -/
def m177_appendVec {α : Type u} : {m n : Nat} → (Fin m → α) → (Fin n → α) → (Fin (m + n) → α)
  | _, 0, x, _ => x
  | m, n + 1, x, y => fun k =>
    if hlt : k.val < m + n then
      m177_appendVec x (fun j => y (castSuccFin j)) ⟨k.val, hlt⟩
    else
      y (lastFin n)

private theorem p05_m177_appendVec_castSucc {α : Type u} {m n : Nat}
    (x : Fin m → α) (y : Fin (n + 1) → α) (i : Fin (m + n)) :
    m177_appendVec x y (castSuccFin i) =
    m177_appendVec x (fun j => y (castSuccFin j)) i :=
  (p05_dite_true i.isLt
    (fun hlt => m177_appendVec x (fun j => y (castSuccFin j)) ⟨i.val, hlt⟩)
    (fun _ => y (lastFin n))).trans
    (congrArg (m177_appendVec x (fun j => y (castSuccFin j))) (fin_eq_of_val_eq rfl))

private theorem p05_m177_appendVec_last {α : Type u} {m n : Nat}
    (x : Fin m → α) (y : Fin (n + 1) → α) :
    m177_appendVec x y (lastFin (m + n)) = y (lastFin n) :=
  p05_dite_false (not_lt_self (m + n))
    (fun hlt => m177_appendVec x (fun j => y (castSuccFin j)) ⟨m + n, hlt⟩)
    (fun _ => y (lastFin n))

/-- **Theorem 177.10 (`m177_nof_finSum_append_and_dot_append`)**:
    Exact block-additivity of `m175_nof_finSum` and bilinear port-power pairing `m175_nof_dot`
    across parallel `m + n`-port concatenation `m177_appendVec` over any `[NonOrderedField K]`. -/
theorem m177_nof_finSum_append_and_dot_append {K : Type u} [NonOrderedField K] :
    (∀ (m n : Nat) (f : Fin m → K) (g : Fin n → K),
      m175_nof_finSum (m + n) (m177_appendVec f g) =
      m175_nof_finSum m f + m175_nof_finSum n g) ∧
    (∀ (m n : Nat) (v1 i1 : Fin m → K) (v2 i2 : Fin n → K),
      m175_nof_dot (m177_appendVec v1 v2) (m177_appendVec i1 i2) =
      m175_nof_dot v1 i1 + m175_nof_dot v2 i2) := by
  have h_sum : ∀ (m n : Nat) (f : Fin m → K) (g : Fin n → K),
      m175_nof_finSum (m + n) (m177_appendVec f g) =
      m175_nof_finSum m f + m175_nof_finSum n g := by
    intro m n
    induction n with
    | zero =>
      intro f _
      exact (NonOrderedField.add_zero (m175_nof_finSum m f)).symm
    | succ k ih =>
      intro f g
      show m175_nof_finSum (m + k) (fun i => m177_appendVec f g (castSuccFin i)) +
             m177_appendVec f g (lastFin (m + k)) =
           m175_nof_finSum m f +
             (m175_nof_finSum k (fun j => g (castSuccFin j)) + g (lastFin k))
      have h_head :
          m175_nof_finSum (m + k) (fun i => m177_appendVec f g (castSuccFin i)) =
          m175_nof_finSum (m + k) (m177_appendVec f (fun j => g (castSuccFin j))) :=
        m175_nof_finSum_congr (fun i => p05_m177_appendVec_castSucc f g i)
      rw [h_head, p05_m177_appendVec_last f g, ih f (fun j => g (castSuccFin j)),
          NonOrderedField.add_assoc]
  have h_mul_app : ∀ (m n : Nat) (v1 i1 : Fin m → K) (v2 i2 : Fin n → K) (p : Fin (m + n)),
      m177_appendVec v1 v2 p * m177_appendVec i1 i2 p =
      m177_appendVec (fun a => v1 a * i1 a) (fun b => v2 b * i2 b) p := by
    intro m n
    induction n with
    | zero =>
      intro _ _ _ _ _
      rfl
    | succ k ih =>
      intro v1 i1 v2 i2 p
      cases lt_or_eq_of_lt_succ p.isLt with
      | inl hlt =>
        let q : Fin (m + k) := ⟨p.val, hlt⟩
        have hp : p = castSuccFin q := fin_eq_of_val_eq rfl
        rw [hp, p05_m177_appendVec_castSucc, p05_m177_appendVec_castSucc,
            p05_m177_appendVec_castSucc]
        exact ih v1 i1 (fun j => v2 (castSuccFin j)) (fun j => i2 (castSuccFin j)) q
      | inr heq =>
        have hp : p = lastFin (m + k) := fin_eq_of_val_eq heq
        rw [hp, p05_m177_appendVec_last, p05_m177_appendVec_last, p05_m177_appendVec_last]
  refine ⟨h_sum, ?_⟩
  intro m n v1 i1 v2 i2
  unfold m175_nof_dot
  rw [m175_nof_finSum_congr (h_mul_app m n v1 i1 v2 i2), h_sum]

/-- Open multi-port relational multiphysics morphism `m → n` over any scalar or complex field `K`:
    relates input port voltage/current vectors `(vIn, iIn) ∈ K^m × K^m` to output port vectors
    `(vOut, iOut) ∈ K^n × K^n` (handling singular ideal transformers, dead-shorts, gyrators,
    circulators, and multi-domain transducers without requiring matrix invertibility!). -/
structure m177_OpenPortRel (K : Type u) (m n : Nat) : Type (u + 1) where
  rel : (Fin m → K) → (Fin m → K) → (Fin n → K) → (Fin n → K) → Prop

/-- Zero-axiom Setoid-enriched E-Category `OpenPort(K)` of arbitrary-`N`-port multiphysics networks:
    - Objects are port counts `n : Nat` (`0, 1, 2, ..., N` ports),
    - Morphisms `Hom m n` are open relational `m`-to-`n`-port networks `m177_OpenPortRel K m n`,
    - Equivalence `R ≈ S` is logical bi-implication (`↔`) across port states (`0 propext`, `0 funext`),
    - Identity `id n` is lossless multi-port wire continuity (`vOut = vIn ∧ iOut = iIn`),
    - Composition `comp R S` glues all `n` intermediate ports together with exact voltage and current continuity. -/
def m177_OpenPortECat (K : Type u) : m177_ECategory.{0, u + 1} Nat where
  Hom := m177_OpenPortRel K
  equiv := fun {_ _} R S => ∀ vIn iIn vOut iOut, R.rel vIn iIn vOut iOut ↔ S.rel vIn iIn vOut iOut
  id := fun _ =>
    { rel := fun vIn iIn vOut iOut => vOut = vIn ∧ iOut = iIn }
  comp := fun {_ n _} R S =>
    { rel := fun vA iA vC iC =>
        ∃ (vB iB : Fin n → K), R.rel vA iA vB iB ∧ S.rel vB iB vC iC }
  equiv_refl := fun {_ _} _ _ _ _ _ => ⟨fun h => h, fun h => h⟩
  equiv_symm := fun {_ _} {_ _} h v1 i1 v2 i2 =>
    ⟨fun hs => (h v1 i1 v2 i2).mpr hs, fun hr => (h v1 i1 v2 i2).mp hr⟩
  equiv_trans := fun {_ _} {_ _ _} h1 h2 v1 i1 v2 i2 =>
    ⟨fun hr => (h2 v1 i1 v2 i2).mp ((h1 v1 i1 v2 i2).mp hr),
     fun ht => (h1 v1 i1 v2 i2).mpr ((h2 v1 i1 v2 i2).mpr ht)⟩
  comp_congr := fun {_ _ _} {_ _ _ _} hf hg vA iA vC iC =>
    ⟨fun ⟨vB, iB, hR, hS⟩ => ⟨vB, iB, (hf vA iA vB iB).mp hR, (hg vB iB vC iC).mp hS⟩,
     fun ⟨vB, iB, hR, hS⟩ => ⟨vB, iB, (hf vA iA vB iB).mpr hR, (hg vB iB vC iC).mpr hS⟩⟩
  id_comp := fun {_ _} R vA iA vB iB =>
    ⟨fun ⟨vMid, iMid, ⟨hv, hi⟩, hR⟩ => by rw [hv, hi] at hR; exact hR,
     fun hR => ⟨vA, iA, ⟨rfl, rfl⟩, hR⟩⟩
  comp_id := fun {_ _} R vA iA vB iB =>
    ⟨fun ⟨vMid, iMid, hR, ⟨hv, hi⟩⟩ => by rw [← hv, ← hi] at hR; exact hR,
     fun hR => ⟨vB, iB, hR, ⟨rfl, rfl⟩⟩⟩
  assoc := fun {_ _ _ _} f g h vA iA vD iD =>
    ⟨fun ⟨vC, iC, ⟨vB, iB, hf, hg⟩, hh⟩ => ⟨vB, iB, hf, ⟨vC, iC, hg, hh⟩⟩,
     fun ⟨vB, iB, hf, ⟨vC, iC, hg, hh⟩⟩ => ⟨vC, iC, ⟨vB, iB, hf, hg⟩, hh⟩⟩

/-- Parallel multi-port tensor product `(R₁ ⊗ R₂) : (m₁ + m₂) → (n₁ + n₂)` placing an
    `m₁ → n₁` multiphysics network alongside an `m₂ → n₂` multiphysics network. -/
def m177_tensorOpenPort {K : Type u} {m1 n1 m2 n2 : Nat}
    (R1 : m177_OpenPortRel K m1 n1) (R2 : m177_OpenPortRel K m2 n2) :
    m177_OpenPortRel K (m1 + m2) (n1 + n2) where
  rel := fun vIn iIn vOut iOut =>
    ∃ (vIn1 iIn1 : Fin m1 → K) (vIn2 iIn2 : Fin m2 → K)
      (vOut1 iOut1 : Fin n1 → K) (vOut2 iOut2 : Fin n2 → K),
      (∀ p, vIn p = m177_appendVec vIn1 vIn2 p) ∧
      (∀ p, iIn p = m177_appendVec iIn1 iIn2 p) ∧
      (∀ q, vOut q = m177_appendVec vOut1 vOut2 q) ∧
      (∀ q, iOut q = m177_appendVec iOut1 iOut2 q) ∧
      R1.rel vIn1 iIn1 vOut1 iOut1 ∧
      R2.rel vIn2 iIn2 vOut2 iOut2

/-- Lossless Tellegen / Lagrangian conservation predicate on an open `m → n` multiphysics morphism
    over any `[NonOrderedField K]` (`⟨vIn, iIn⟩_m = ⟨vOut, iOut⟩_n`). -/
def m177_isLosslessOpenPort {K : Type u} [NonOrderedField K] {m n : Nat}
    (R : m177_OpenPortRel K m n) : Prop :=
  ∀ (vIn iIn : Fin m → K) (vOut iOut : Fin n → K),
    R.rel vIn iIn vOut iOut → m175_nof_dot vIn iIn = m175_nof_dot vOut iOut

/-- Dissipative Brune / Thermodynamic passivity predicate on an open `m → n` multiphysics morphism
    over any `[OrderedField F]` (`⟨vOut, iOut⟩_n ≤ ⟨vIn, iIn⟩_m`, i.e., `0 ≤ P_in - P_out`). -/
def m177_isPassiveOpenPort {F : Type u} [OrderedField F] {m n : Nat}
    (R : m177_OpenPortRel F m n) : Prop :=
  ∀ (vIn iIn : Fin m → F) (vOut iOut : Fin n → F),
    R.rel vIn iIn vOut iOut → (0 : F) ≤ dot vIn iIn - dot vOut iOut

/-- **Theorem 177.11 (`m177_lossless_open_port_closed_under_id_comp_and_tensor`)**:
    **Universal Compositional Conservation Law for Arbitrary-`N`-Port Multiphysics Architectures**:
    Over ANY `[NonOrderedField K]` (including `OrderedField F`, `GF5`, and `ComplexExt F`),
    lossless Tellegen/Lagrangian port balance `m177_isLosslessOpenPort` is closed under:
    1. Identity `N`-port wire buses `(m177_OpenPortECat K).id n`,
    2. Sequential `A → B → C` multi-port cascade gluing `(m177_OpenPortECat K).comp R S`,
    3. Parallel `(m₁ + m₂) → (n₁ + n₂)` multi-port tensoring `m177_tensorOpenPort R1 R2`! -/
theorem m177_lossless_open_port_closed_under_id_comp_and_tensor
    {K : Type u} [NonOrderedField K] :
    (∀ n : Nat, m177_isLosslessOpenPort ((m177_OpenPortECat K).id n)) ∧
    (∀ {a b c : Nat} {R : m177_OpenPortRel K a b} {S : m177_OpenPortRel K b c},
      m177_isLosslessOpenPort R → m177_isLosslessOpenPort S →
      m177_isLosslessOpenPort ((m177_OpenPortECat K).comp R S)) ∧
    (∀ {m1 n1 m2 n2 : Nat} {R1 : m177_OpenPortRel K m1 n1} {R2 : m177_OpenPortRel K m2 n2},
      m177_isLosslessOpenPort R1 → m177_isLosslessOpenPort R2 →
      m177_isLosslessOpenPort (m177_tensorOpenPort R1 R2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n vIn iIn vOut iOut ⟨hv, hi⟩
    rw [hv, hi]
  · intro a b c R S hR hS vA iA vC iC ⟨vB, iB, hr, hs⟩
    exact (hR vA iA vB iB hr).trans (hS vB iB vC iC hs)
  · intro m1 n1 m2 n2 R1 R2 hR1 hR2 vIn iIn vOut iOut
      ⟨vIn1, iIn1, vIn2, iIn2, vOut1, iOut1, vOut2, iOut2, hvIn, hiIn, hvOut, hiOut, hr1, hr2⟩
    have h_in_eq : m175_nof_dot vIn iIn =
        m175_nof_dot (m177_appendVec vIn1 vIn2) (m177_appendVec iIn1 iIn2) :=
      m175_nof_finSum_congr (fun p => by rw [hvIn p, hiIn p])
    have h_out_eq : m175_nof_dot vOut iOut =
        m175_nof_dot (m177_appendVec vOut1 vOut2) (m177_appendVec iOut1 iOut2) :=
      m175_nof_finSum_congr (fun q => by rw [hvOut q, hiOut q])
    rw [h_in_eq, h_out_eq,
        (m177_nof_finSum_append_and_dot_append (K := K)).2 m1 m2 vIn1 iIn1 vIn2 iIn2,
        (m177_nof_finSum_append_and_dot_append (K := K)).2 n1 n2 vOut1 iOut1 vOut2 iOut2,
        hR1 vIn1 iIn1 vOut1 iOut1 hr1,
        hR2 vIn2 iIn2 vOut2 iOut2 hr2]

/-- **Theorem 177.12 (`m177_passive_open_port_closed_under_id_comp_and_tensor`)**:
    **Universal Compositional Passivity Law over `OrderedField F`**:
    Thermodynamic / Brune multi-port passivity `m177_isPassiveOpenPort` (`0 ≤ P_in - P_out`) is
    closed under arbitrary `N`-port identity buses, sequential `A → B → C` multi-port gluing,
    and parallel `(m₁ + m₂) → (n₁ + n₂)` multi-port tensoring! -/
theorem m177_passive_open_port_closed_under_id_comp_and_tensor
    {F : Type u} [OrderedField F] :
    (∀ n : Nat, m177_isPassiveOpenPort ((m177_OpenPortECat F).id n)) ∧
    (∀ {a b c : Nat} {R : m177_OpenPortRel F a b} {S : m177_OpenPortRel F b c},
      m177_isPassiveOpenPort R → m177_isPassiveOpenPort S →
      m177_isPassiveOpenPort ((m177_OpenPortECat F).comp R S)) ∧
    (∀ {m1 n1 m2 n2 : Nat} {R1 : m177_OpenPortRel F m1 n1} {R2 : m177_OpenPortRel F m2 n2},
      m177_isPassiveOpenPort R1 → m177_isPassiveOpenPort R2 →
      m177_isPassiveOpenPort (m177_tensorOpenPort R1 R2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n vIn iIn vOut iOut ⟨hv, hi⟩
    rw [hv, hi, sub_self]
    exact le_refl 0
  · intro a b c R S hR hS vA iA vC iC ⟨vB, iB, hr, hs⟩
    rw [← sub_add_sub_cancel (dot vA iA) (dot vB iB) (dot vC iC)]
    exact add_nonneg (hR vA iA vB iB hr) (hS vB iB vC iC hs)
  · intro m1 n1 m2 n2 R1 R2 hR1 hR2 vIn iIn vOut iOut
      ⟨vIn1, iIn1, vIn2, iIn2, vOut1, iOut1, vOut2, iOut2, hvIn, hiIn, hvOut, hiOut, hr1, hr2⟩
    have h_in : dot vIn iIn = dot vIn1 iIn1 + dot vIn2 iIn2 := by
      rw [← m175_nof_dot_eq_ordered_dot, ← m175_nof_dot_eq_ordered_dot,
          ← m175_nof_dot_eq_ordered_dot]
      calc m175_nof_dot vIn iIn
        _ = m175_nof_dot (m177_appendVec vIn1 vIn2) (m177_appendVec iIn1 iIn2) :=
          m175_nof_finSum_congr (fun p => by rw [hvIn p, hiIn p])
        _ = m175_nof_dot vIn1 iIn1 + m175_nof_dot vIn2 iIn2 :=
          (m177_nof_finSum_append_and_dot_append (K := F)).2 m1 m2 vIn1 iIn1 vIn2 iIn2
    have h_out : dot vOut iOut = dot vOut1 iOut1 + dot vOut2 iOut2 := by
      rw [← m175_nof_dot_eq_ordered_dot, ← m175_nof_dot_eq_ordered_dot,
          ← m175_nof_dot_eq_ordered_dot]
      calc m175_nof_dot vOut iOut
        _ = m175_nof_dot (m177_appendVec vOut1 vOut2) (m177_appendVec iOut1 iOut2) :=
          m175_nof_finSum_congr (fun q => by rw [hvOut q, hiOut q])
        _ = m175_nof_dot vOut1 iOut1 + m175_nof_dot vOut2 iOut2 :=
          (m177_nof_finSum_append_and_dot_append (K := F)).2 n1 n2 vOut1 iOut1 vOut2 iOut2
    rw [h_in, h_out, ← sub_add_sub_comm]
    exact add_nonneg (hR1 vIn1 iIn1 vOut1 iOut1 hr1) (hR2 vIn2 iIn2 vOut2 iOut2 hr2)

/-- Arbitrary-`N`-port chiral Tellegen gyrator bank `N → N` over `[NonOrderedField K]`
    with per-channel non-zero gyration impedance `X p ≠ 0`:
    `vIn(p) = X(p) * iOut(p)` and `vOut(p) = X(p) * iIn(p)`
    (generalizing Module 175's 1-channel Boucherot L-C-L gyrator to an arbitrary `N`-port busbar/PDN!). -/
def m177_nPortGyratorBank {K : Type u} [NonOrderedField K] (N : Nat) (X : Fin N → K) :
    m177_OpenPortRel K N N where
  rel := fun vIn iIn vOut iOut =>
    (∀ p : Fin N, vIn p = X p * iOut p) ∧
    (∀ p : Fin N, vOut p = X p * iIn p)

/-- Arbitrary-`N`-port independent diagonal load/termination morphism `N → N`
    with per-port impedance `Zload p : K` (`vLoad(p) = Zload(p) * iLoad(p)`, `iTerm = 0`). -/
def m177_nPortLoadTermination {K : Type u} [NonOrderedField K] (N : Nat) (Zload : Fin N → K) :
    m177_OpenPortRel K N N where
  rel := fun vMid iMid vTerm iTerm =>
    (∀ p : Fin N, vMid p = Zload p * iMid p) ∧
    (∀ p : Fin N, vTerm p = vMid p) ∧
    (∀ p : Fin N, iTerm p = 0)

/-- **Theorem 177.13 (`m177_arbitrary_n_port_boucherot_fault_firewall_synthesis`)**:
    **Single-Theorem Arbitrary-`N`-Port Boucherot Fault-Firewall & Gyrator Synthesis over `NonOrderedField K`**:
    Composing the `N`-port gyrator bank `m177_nPortGyratorBank N X` (`∀ p, X p ≠ 0`) with ANY
    `N`-port load vector `Zload : Fin N → K` in `m177_OpenPortECat K`:
    1. **Lossless Multi-Port Gyrator Stage**: `m177_isLosslessOpenPort (m177_nPortGyratorBank N X)` holds for ALL `N : Nat`,
    2. **Load-Independent Constant-Current Regulation Across All `N` Ports**: every output channel `p : Fin N`
       receives regulated load current `iMid p = vIn p / X p`, completely independent of `Zload` (even under simultaneous dead shorts!),
    3. **Selective Per-Channel Dead-Short Fault-Firewall Isolation**: on ANY subset of faulted ports `p`
       experiencing a dead short (`Zload p = 0`), upstream source current collapses identically to ZERO (`iIn p = 0`)
       while all healthy ports `q` (`Zload q ≠ 0`) remain continuously powered with exact inverted input impedance
       `vIn q = ((NonOrderedField.sq (X q)) / Zload q) * iIn q`,
    4. **Exact Global `N`-Port Power Balance**: total upstream input power `⟨vIn, iIn⟩_N` equals total
       multi-port load power `∑_{p < N} Zload(p) * (iMid(p))²` across all `N` channels! -/
theorem m177_arbitrary_n_port_boucherot_fault_firewall_synthesis
    {K : Type u} [NonOrderedField K] (N : Nat)
    (X Zload : Fin N → K) (hX : ∀ p : Fin N, X p ≠ 0) :
    m177_isLosslessOpenPort (m177_nPortGyratorBank N X) ∧
    (∀ (vIn iIn vTerm iTerm : Fin N → K),
      ((m177_OpenPortECat K).comp (m177_nPortGyratorBank N X)
                                  (m177_nPortLoadTermination N Zload)).rel vIn iIn vTerm iTerm →
      ∃ (_vMid iMid : Fin N → K),
        (∀ p : Fin N, iMid p = vIn p / X p) ∧
        (∀ p : Fin N, iIn p = (Zload p * vIn p) / NonOrderedField.sq (X p)) ∧
        (∀ p : Fin N, Zload p = 0 → iIn p = 0) ∧
        (∀ q : Fin N, Zload q ≠ 0 →
          vIn q = (NonOrderedField.sq (X q) / Zload q) * iIn q) ∧
        m175_nof_dot vIn iIn =
          m175_nof_finSum N (fun p => Zload p * NonOrderedField.sq (iMid p))) := by
  have h_lossless : m177_isLosslessOpenPort (m177_nPortGyratorBank N X) := by
    intro vIn iIn vOut iOut ⟨h1, h2⟩
    apply m175_nof_finSum_congr
    intro p
    rw [h1 p, h2 p]
    calc (X p * iOut p) * iIn p
      _ = X p * (iOut p * iIn p) := NonOrderedField.mul_assoc (X p) (iOut p) (iIn p)
      _ = X p * (iIn p * iOut p) := by rw [NonOrderedField.mul_comm (iOut p) (iIn p)]
      _ = (X p * iIn p) * iOut p := (NonOrderedField.mul_assoc (X p) (iIn p) (iOut p)).symm
  refine ⟨h_lossless, ?_⟩
  intro vIn iIn _vTerm _iTerm ⟨vMid, iMid, ⟨h_gyr1, h_gyr2⟩, ⟨h_load, _, _⟩⟩
  refine ⟨vMid, iMid, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (NonOrderedField.eq_div_iff_mul_eq (hX p)).mpr (h_gyr1 p).symm
  · intro p
    have hXp2 : NonOrderedField.sq (X p) ≠ 0 :=
      NonOrderedField.mul_ne_zero (hX p) (hX p)
    apply (NonOrderedField.eq_div_iff_mul_eq hXp2).mpr
    unfold NonOrderedField.sq
    calc (X p * X p) * iIn p
      _ = X p * (X p * iIn p) := NonOrderedField.mul_assoc (X p) (X p) (iIn p)
      _ = X p * vMid p := by rw [← h_gyr2 p]
      _ = X p * (Zload p * iMid p) := by rw [h_load p]
      _ = Zload p * (X p * iMid p) := by
        rw [← NonOrderedField.mul_assoc (X p) (Zload p) (iMid p),
            NonOrderedField.mul_comm (X p) (Zload p),
            NonOrderedField.mul_assoc (Zload p) (X p) (iMid p)]
      _ = Zload p * vIn p := by rw [← h_gyr1 p]
  · intro p hZ0
    have hXp : X p ≠ 0 := hX p
    apply NonOrderedField.eq_of_mul_left_cancel hXp
    rw [← h_gyr2 p, h_load p, hZ0, NonOrderedField.zero_mul, NonOrderedField.mul_zero]
  · intro q hZq
    have h_sq_iIn : NonOrderedField.sq (X q) * iIn q = Zload q * vIn q := by
      unfold NonOrderedField.sq
      calc (X q * X q) * iIn q
        _ = X q * (X q * iIn q) := NonOrderedField.mul_assoc (X q) (X q) (iIn q)
        _ = X q * (Zload q * iMid q) := by rw [← h_gyr2 q, h_load q]
        _ = Zload q * (X q * iMid q) := by
          rw [← NonOrderedField.mul_assoc (X q) (Zload q) (iMid q),
              NonOrderedField.mul_comm (X q) (Zload q),
              NonOrderedField.mul_assoc (Zload q) (X q) (iMid q)]
        _ = Zload q * vIn q := by rw [← h_gyr1 q]
    apply NonOrderedField.eq_of_mul_left_cancel hZq
    calc Zload q * vIn q
      _ = NonOrderedField.sq (X q) * iIn q := h_sq_iIn.symm
      _ = (Zload q * (NonOrderedField.sq (X q) / Zload q)) * iIn q := by
        rw [NonOrderedField.mul_div_cancel_left _ hZq]
      _ = Zload q * ((NonOrderedField.sq (X q) / Zload q) * iIn q) :=
        NonOrderedField.mul_assoc _ _ _
  · calc m175_nof_dot vIn iIn
      _ = m175_nof_dot vMid iMid := h_lossless vIn iIn vMid iMid ⟨h_gyr1, h_gyr2⟩
      _ = m175_nof_finSum N (fun p => Zload p * NonOrderedField.sq (iMid p)) := by
        apply m175_nof_finSum_congr
        intro p
        rw [h_load p]
        exact NonOrderedField.mul_assoc (Zload p) (iMid p) (iMid p)

end M177ZeroAxiomCategoricalRootFoundationModule

end AxiomaticCircuits

-- ============================================================================
-- MODULE 177 ZERO-AXIOM KERNEL AUDIT (`#print axioms` ON EVERY PUBLIC THEOREM)
-- ============================================================================
#print axioms AxiomaticCircuits.m177_efunctor_preserves_eiso
#print axioms AxiomaticCircuits.m177_eiso_unique_inverse
#print axioms AxiomaticCircuits.m177_sym_monoidal_sliding_interchange
#print axioms AxiomaticCircuits.m177_forgetful_tower_faithful_and_composable
#print axioms AxiomaticCircuits.m177_fieldHom_preserves_neg_sub_nonzero_and_inv
#print axioms AxiomaticCircuits.m177_fieldHom_from_ordered_field_injective
#print axioms AxiomaticCircuits.m177_complexExt_universal_property
#print axioms AxiomaticCircuits.m177_gf5_model_theoretic_categoricity
#print axioms AxiomaticCircuits.m177_cochain_pullback_naturality_and_pushforward_adjoint_kcl
#print axioms AxiomaticCircuits.m177_nof_finSum_append_and_dot_append
#print axioms AxiomaticCircuits.m177_lossless_open_port_closed_under_id_comp_and_tensor
#print axioms AxiomaticCircuits.m177_passive_open_port_closed_under_id_comp_and_tensor
#print axioms AxiomaticCircuits.m177_arbitrary_n_port_boucherot_fault_firewall_synthesis
