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



/-!
================================================================================
MODULE 186 (`Module_186.lean`):
CATEGORICAL COTS-STOCK ONE-SHOT CIRCUIT SYNTHESIS, ZERO-ITERATION
CORRECT-BY-CONSTRUCTION COMPILER FUNCTOR, SINGLE-SKU EUCLIDEAN CAUER LADDERS,
LOSSY-LC ESR PRE-ABSORPTION, WEIL 2-JET `84×` CHEAP-STOCK TOLERANCE SHIELDING,
TROPICAL & KRON `N(N-1)/2 → N` BOM COST COMPRESSION, TRANSFORMERLESS BJT+MLCC
GYRATORS, BRUNE–CAYLEY UNCONDITIONAL STABILITY & MOORE–SHANNON QUAD-STOCK
FAULT-IMMUNE HARDWARE SYNTHESIS
================================================================================

Project: FieldLean (`ai-personas/field-lean`)
Author:  Ramesh Ganesan
License: Apache License 2.0
Target:  Stock `leanprover/lean4:v4.15.0` (`Init`-only, `-DwarningAsError=true`)
Axioms:  ZERO (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`,
               `0` custom `axiom`, `0 simp`, `0 funext`)

Constructively proves 50 zero-axiom public theorems (`Theorems 186.1–186.50`):
  - `T186.1` `m186_cots_stock_catalog_monoidal_embedding_functor`
  - `T186.2` `m186_matched_scattering_redheffer_zero_backaction_monoid_hom`
  - `T186.3` `m186_zobel_bridged_t_constant_resistance_oneshot_attenuator_and_filter`
  - `T186.4` `m186_symmetric_lattice_bartlett_constant_impedance_allpass_synthesis`
  - `T186.5` `m186_loading_error_naive_cascade_vs_zobel_zero_perturbation_dichotomy`
  - `T186.6` `m186_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis`
  - `T186.7` `m186_stern_brocot_mediant_monotonicity_and_determinant_unimodularity`
  - `T186.8` `m186_three_part_vernier_stock_cell_closed_form_synthesis_and_sensitivity_shielding`
  - `T186.9` `m186_capacitor_inductor_dual_unit_stock_cauer_isomorphism`
  - `T186.10` `m186_r2r_ladder_single_ratio_stock_dac_exact_binary_superposition`
  - `T186.11` `m186_lossy_lc_esr_preabsorption_all_frequency_exact_zobel_tank`
  - `T186.12` `m186_darlington_uniform_dissipation_prewarped_pole_shift_compensation`
  - `T186.13` `m186_compensated_attenuator_probe_rc_time_constant_all_frequency_flatness`
  - `T186.14` `m186_kelvin_four_wire_sense_annihilates_arbitrary_lead_and_contact_resistance`
  - `T186.15` `m186_symmetric_differential_pair_common_mode_parasitic_and_supply_rejection`
  - `T186.16` `m186_weil_2jet_ring_homomorphism_and_stationary_point_zero_first_order_sensitivity`
  - `T186.17` `m186_finite_tolerance_quadratic_power_shielding_84x_cheap_stock_theorem`
  - `T186.18` `m186_homogeneous_ratio_stock_exact_global_thermal_and_lot_drift_invariance`
  - `T186.19` `m186_parallel_ensemble_variance_reduction_and_worst_case_convex_hull_bound`
  - `T186.20` `m186_self_dual_wheatstone_and_gyrator_resonant_notch_quadratic_null_stability`
  - `T186.21` `m186_cost_graded_open_port_monoidal_functor_and_bellman_optimality`
  - `T186.22` `m186_tropical_min_plus_semiring_shortest_path_synthesis_algebra`
  - `T186.23` `m186_kron_clique_to_star_quadratic_to_linear_bom_cost_compression`
  - `T186.24` `m186_three_terminal_delta_to_wye_closed_form_oneshot_cost_neutral_inversion`
  - `T186.25` `m186_bulk_reel_single_sku_volume_discount_vs_multi_sku_cost_crossover`
  - `T186.26` `m186_active_bjt_mlcc_gyrator_inductance_synthesis_and_bom_cost_dominance`
  - `T186.27` `m186_antoniou_gyrator_floating_inductor_back_to_back_exact_equivalence`
  - `T186.28` `m186_complementary_diode_bjt_vbe_offset_and_thermal_drift_exact_cancellation`
  - `T186.29` `m186_emitter_degeneration_and_precompensated_stock_resistor_beta_immunity`
  - `T186.30` `m186_wilson_beta_helper_current_mirror_quadratic_beta_error_suppression`
  - `T186.31` `m186_brune_cayley_passive_stock_scattering_contraction_unconditional_stability`
  - `T186.32` `m186_rlc_critical_damping_discriminant_zeroing_oneshot_no_overshoot`
  - `T186.33` `m186_constant_power_load_negative_resistance_zobel_snubber_stabilization`
  - `T186.34` `m186_adiabatic_k_step_stock_rail_precharger_inrush_and_loss_compression`
  - `T186.35` `m186_flyback_inductive_turnoff_rcd_clamp_exact_peak_voltage_ceiling`
  - `T186.36` `m186_moore_shannon_quad_stock_exact_value_4x_power_derating_and_open_short_survival`
  - `T186.37` `m186_boucherot_lc_stock_tank_voltage_to_current_conversion_and_short_firewall`
  - `T186.38` `m186_four_phase_quadrature_and_gf5_ntt_instantaneous_power_ripple_extinction`
  - `T186.39` `m186_coupled_inductor_integrated_ripple_steering_exact_zero_ripple_condition`
  - `T186.40` `m186_triple_modular_analog_voting_bridge_outlier_fault_attenuation`
  - `T186.41` `m186_charge_redistribution_unit_capacitor_array_exact_dac_and_parasitic_insensitivity`
  - `T186.42` `m186_twin_t_single_sku_rc_notch_exact_zero_transmission_synthesis`
  - `T186.43` `m186_three_opamp_instrumentation_bridge_cmrr_invariance_to_gain_resistor_tolerance`
  - `T186.44` `m186_equal_component_sallen_key_single_sku_butterworth_oneshot_synthesis`
  - `T186.45` `m186_maxwell_wien_bridge_inductance_from_capacitive_stock_frequency_independence`
  - `T186.46` `m186_declarative_circuit_spec_ecategory_and_oneshot_stock_compiler_efunctor`
  - `T186.47` `m186_oneshot_compiler_soundness_zero_iteration_exact_realization_theorem`
  - `T186.48` `m186_certified_out_of_the_box_benchtop_error_budget_composition_theorem`
  - `T186.49` `m186_base_change_universal_synthesis_across_ordered_complex_and_gf5_fields`
  - `T186.50` `m186_fifty_theorem_categorical_stock_oneshot_synthesis_grand_capstone`
-/

section M186CategoricalStockOneShotSynthesisModule

-- BEGIN M186 PART A
section M186PartACategoricalStockAndZeroLoadingGluing

/-! ## Module 186 Part A (`T186.1–T186.5`): Categorical COTS-Stock Catalogs & Zero-Loading Gluing

    Constructive, `Init`-only, pure constructive resolution of **Root Cause #1 of Iterative Circuit Design:
    Inter-Stage Loading & Cascade Back-Action**:
    - `T186.1` (`m186_cots_stock_catalog_monoidal_embedding_functor`):
      Discrete COTS Stock Catalog `m186a_StockCatalog K`, inductive series/shunt/cascade/parallel-tensor
      stock port expressions with unit BOM part counts, and a faithful Setoid-enriched functor
      (`m177_EFunctor`) into `m177_OpenPortECat K` preserving identities, compositions, `m177_EIso`
      equivalences, monoidal parallel tensoring, and exact series/parallel impedance realizations (using explicit relational port bi-implication).
    - `T186.2` (`m186_matched_scattering_redheffer_zero_backaction_monoid_hom`):
      2-port scattering matrices over `[NonOrderedField K]` and the Redheffer star product `S1 ⋆ S2`.
      On the Image-Matched Zero-Reflection Subcategory (`s11 = 0 ∧ s22 = 0`), the Redheffer loop
      denominator collapses identically to `1`, zero-reflection is closed under cascading, and
      arbitrary `N`-stage forward/reverse gains factor in one shot with zero back-action.
    - `T186.3` (`m186_zobel_bridged_t_constant_resistance_oneshot_attenuator_and_filter`):
      Zobel–Boucherot Bridged-T Constant-Resistance Stock Cell (`Z1 * Z2 = R0 * R0`): direct nodal
      and branch Ohm proof of exact Wheatstone detector balance (`iRight = 0`, `vMid = vOut`),
      constant input impedance `Z_in = R0` independent of `Z1`, one-shot transfer `R0 / (R0 + Z1)`,
      and exact `N`-stage Bridged-T cascade product factorization.
    - `T186.4` (`m186_symmetric_lattice_bartlett_constant_impedance_allpass_synthesis`):
      Symmetric Constant-Resistance Lattice (X-Bridge) 2-port (`Za * Zb = R0 * R0`, `R0 + Za ≠ 0`):
      gauge-invariant 4-terminal branch/KCL proof of `Z_in = R0`, exact transfer `(R0 - Za) / (R0 + Za)`,
      and unit-magnitude all-pass phase equalization `normSq ((ofReal R0 - Za) / (ofReal R0 + Za)) = 1`
      over `ComplexExt F` for pure reactive stock arms `Za = I * ofReal X` (`R0 > 0`).
    - `T186.5` (`m186_loading_error_naive_cascade_vs_zobel_zero_perturbation_dichotomy`):
      Algebraic Loading-Corruption Dichotomy over `[OrderedField F]`: naive direct cascading of a
      voltage divider `(R1, R2)` into a finite load `R_load > 0` suffers strict gain drop
      `G_loaded < G_ideal` with exact strictly positive error
      `G_ideal - G_loaded = (R1 * sq R2) / ((R1 + R2) * (R1 * R2 + R1 * R_load + R2 * R_load)) > 0`,
      whereas any Zobel constant-resistance `R0`-matched stage terminated in an `R0`-input stage
      suffers identically `0` gain perturbation. -/

/-! ### Private Constructive Ring/Field Helpers (Pure `Init`-Only Equational Algebra) -/

private theorem p186a_add_zero {K : Type u} [NonOrderedField K] (a : K) : a + 0 = a :=
  NonOrderedField.add_zero a

private theorem p186a_zero_add {K : Type u} [NonOrderedField K] (a : K) : 0 + a = a :=
  NonOrderedField.zero_add a

private theorem p186a_add_neg {K : Type u} [NonOrderedField K] (a : K) : a + (-a) = 0 :=
  NonOrderedField.add_neg_cancel a

private theorem p186a_neg_add_c {K : Type u} [NonOrderedField K] (a : K) : (-a) + a = 0 :=
  NonOrderedField.neg_add_cancel a

private theorem p186a_one_mul {K : Type u} [NonOrderedField K] (a : K) : 1 * a = a :=
  NonOrderedField.one_mul a

private theorem p186a_mul_one {K : Type u} [NonOrderedField K] (a : K) : a * 1 = a :=
  NonOrderedField.mul_one a

private theorem p186a_add_right_comm {K : Type u} [NonOrderedField K] (a b c : K) :
    (a + b) + c = (a + c) + b := by
  calc (a + b) + c
    _ = a + (b + c) := NonOrderedField.add_assoc a b c
    _ = a + (c + b) := by rw [NonOrderedField.add_comm b c]
    _ = (a + c) + b := (NonOrderedField.add_assoc a c b).symm

private theorem p186a_neg_zero {K : Type u} [NonOrderedField K] : -(0 : K) = 0 := by
  apply NonOrderedField.add_left_cancel (a := (0 : K))
  rw [p186a_add_neg, p186a_add_zero]

private theorem p186a_neg_neg {K : Type u} [NonOrderedField K] (a : K) : -(-a) = a := by
  apply NonOrderedField.add_left_cancel (a := -a)
  rw [p186a_add_neg, p186a_neg_add_c]

private theorem p186a_neg_add {K : Type u} [NonOrderedField K] (a b : K) :
    -(a + b) = (-a) + (-b) := by
  have h0 : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b))
      _ = (a + (-a)) + (b + (-b)) := NonOrderedField.add_add_add_comm a b (-a) (-b)
      _ = (0 : K) + 0 := by rw [p186a_add_neg a, p186a_add_neg b]
      _ = 0 := p186a_zero_add 0
  exact (NonOrderedField.eq_neg_of_add_eq_zero h0).symm

private theorem p186a_sub_zero {K : Type u} [NonOrderedField K] (a : K) : a - 0 = a := by
  rw [NonOrderedField.sub_eq_add_neg, p186a_neg_zero, p186a_add_zero]

private theorem p186a_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  rw [NonOrderedField.mul_comm (-a) b, NonOrderedField.mul_neg, NonOrderedField.mul_comm b a]

private theorem p186a_mul_sub {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.left_distrib,
      NonOrderedField.mul_neg, ← NonOrderedField.sub_eq_add_neg]

private theorem p186a_sub_mul {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) * c = a * c - b * c := by
  rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.right_distrib,
      p186a_neg_mul, ← NonOrderedField.sub_eq_add_neg]

private theorem p186a_sub_add_sub_cancel {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) + (b - c) = a - c := by
  calc (a - b) + (b - c)
    _ = (a + (-b)) + (b + (-c)) := by
      rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.sub_eq_add_neg]
    _ = a + ((-b) + (b + (-c))) := NonOrderedField.add_assoc a (-b) (b + (-c))
    _ = a + (((-b) + b) + (-c)) := by rw [← NonOrderedField.add_assoc (-b) b (-c)]
    _ = a + (0 + (-c)) := by rw [p186a_neg_add_c b]
    _ = a + (-c) := by rw [p186a_zero_add]
    _ = a - c := (NonOrderedField.sub_eq_add_neg a c).symm

private theorem p186a_sub_add_cancel {K : Type u} [NonOrderedField K] (a b : K) :
    (a - b) + b = a := by
  calc (a - b) + b
    _ = (a + (-b)) + b := by rw [NonOrderedField.sub_eq_add_neg]
    _ = a + ((-b) + b) := NonOrderedField.add_assoc a (-b) b
    _ = a + 0 := by rw [p186a_neg_add_c b]
    _ = a := p186a_add_zero a

private theorem p186a_add_sub_cancel {K : Type u} [NonOrderedField K] (a b : K) :
    (a + b) - b = a := by
  calc (a + b) - b
    _ = (a + b) + (-b) := NonOrderedField.sub_eq_add_neg (a + b) b
    _ = a + (b + (-b)) := NonOrderedField.add_assoc a b (-b)
    _ = a + 0 := by rw [p186a_add_neg b]
    _ = a := p186a_add_zero a

private theorem p186a_insert_cancel_mid {K : Type u} [NonOrderedField K] (x y z w : K) :
    (-x) + (y + z) = (y + w) + (z - (x + w)) := by
  calc (-x) + (y + z)
    _ = (y + z) + (-x) := NonOrderedField.add_comm (-x) (y + z)
    _ = ((y + z) + 0) + (-x) := by rw [p186a_add_zero (y + z)]
    _ = ((y + z) + (w + (-w))) + (-x) := by rw [p186a_add_neg w]
    _ = ((y + w) + (z + (-w))) + (-x) := by rw [NonOrderedField.add_add_add_comm y z w (-w)]
    _ = (y + w) + (z + ((-w) + (-x))) := by
      rw [NonOrderedField.add_assoc (y + w) (z + (-w)) (-x),
          NonOrderedField.add_assoc z (-w) (-x)]
    _ = (y + w) + (z + (-(x + w))) := by
      rw [NonOrderedField.add_comm (-w) (-x), ← p186a_neg_add x w]
    _ = (y + w) + (z - (x + w)) := by rw [← NonOrderedField.sub_eq_add_neg]

private theorem p186a_two_mul {K : Type u} [NonOrderedField K] (x : K) :
    (2 : K) * x = x + x := by
  show ((1 : K) + 1) * x = x + x
  rw [NonOrderedField.right_distrib, p186a_one_mul]

private theorem p186a_three_mul {K : Type u} [NonOrderedField K] (x : K) :
    (3 : K) * x = (x + x) + x := by
  show (((1 : K) + 1) + 1) * x = (x + x) + x
  rw [NonOrderedField.right_distrib, NonOrderedField.right_distrib, p186a_one_mul]

private theorem p186a_inv_one {K : Type u} [NonOrderedField K] :
    NonOrderedField.inv (1 : K) = 1 :=
  (NonOrderedField.eq_inv_of_mul_eq_one (p186a_one_mul (1 : K))).symm

private theorem p186a_div_one {K : Type u} [NonOrderedField K] (a : K) : a / 1 = a := by
  rw [NonOrderedField.div_def, p186a_inv_one, p186a_mul_one]

private theorem p186a_zero_div {K : Type u} [NonOrderedField K] (a : K) : (0 : K) / a = 0 := by
  rw [NonOrderedField.div_def, NonOrderedField.zero_mul]

private theorem p186a_left_ne_zero_of_mul {K : Type u} [NonOrderedField K] {a b : K}
    (h : a * b ≠ 0) : a ≠ 0 := by
  intro ha
  apply h
  rw [ha, NonOrderedField.zero_mul]

private theorem p186a_eq_zero_of_mul_eq_zero_left {K : Type u} [NonOrderedField K] {a b : K}
    (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  apply NonOrderedField.eq_of_mul_left_cancel ha
  rw [h, NonOrderedField.mul_zero]

/-! ### Part 1 (`T186.1`): Discrete COTS Stock Catalog & Monoidal Open-Port Realization Functor -/

/-- Canonical index `0 : Fin 1` for single-channel (`1 → 1`) series and shunt stock ports. -/
def m186a_port0 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩

/-- Discrete COTS Stock Catalog over field `K`, indexing `S` off-the-shelf component
    impedances `val : Fin S → K` together with per-item BOM unit costs `unitBomCost`. -/
structure m186a_StockCatalog (K : Type u) where
  S : Nat
  val : Fin S → K
  unitBomCost : Fin S → Nat := fun _ => 1

/-- Syntactic multi-port COTS stock network morphisms `m → n` generated solely from
    lossless interconnect wires, discrete catalog series/shunt stock branches, sequential
    cascade gluing, and parallel monoidal port tensoring. -/
inductive m186a_StockPortExpr {K : Type u} (cat : m186a_StockCatalog K) : Nat → Nat → Type where
  | wire (n : Nat) : m186a_StockPortExpr cat n n
  | seriesStock (idx : Fin cat.S) : m186a_StockPortExpr cat 1 1
  | shuntStock (idx : Fin cat.S) : m186a_StockPortExpr cat 1 1
  | cascade {a b c : Nat} :
      m186a_StockPortExpr cat a b → m186a_StockPortExpr cat b c → m186a_StockPortExpr cat a c
  | parallelTensor {m1 n1 m2 n2 : Nat} :
      m186a_StockPortExpr cat m1 n1 → m186a_StockPortExpr cat m2 n2 →
      m186a_StockPortExpr cat (m1 + m2) (n1 + n2)

/-- Discrete physical part count (each COTS stock placement has unit BOM count `1`, ideal wires `0`). -/
def m186a_stockPartCount {K : Type u} {cat : m186a_StockCatalog K} :
    {m n : Nat} → m186a_StockPortExpr cat m n → Nat
  | _, _, .wire _ => 0
  | _, _, .seriesStock _ => 1
  | _, _, .shuntStock _ => 1
  | _, _, .cascade e1 e2 => m186a_stockPartCount e1 + m186a_stockPartCount e2
  | _, _, .parallelTensor e1 e2 => m186a_stockPartCount e1 + m186a_stockPartCount e2

/-- Catalog-weighted BOM cost accumulating `cat.unitBomCost idx` across all placed COTS parts. -/
def m186a_stockCatalogBomCost {K : Type u} {cat : m186a_StockCatalog K} :
    {m n : Nat} → m186a_StockPortExpr cat m n → Nat
  | _, _, .wire _ => 0
  | _, _, .seriesStock idx => cat.unitBomCost idx
  | _, _, .shuntStock idx => cat.unitBomCost idx
  | _, _, .cascade e1 e2 => m186a_stockCatalogBomCost e1 + m186a_stockCatalogBomCost e2
  | _, _, .parallelTensor e1 e2 => m186a_stockCatalogBomCost e1 + m186a_stockCatalogBomCost e2

/-- Relational `1 → 1` open-port realization of a series impedance `Z : K`:
    series voltage drop `vIn 0 - vOut 0 = Z * iIn 0` with current continuity `iOut 0 = iIn 0`. -/
def m186a_seriesImpedanceOpenPort {K : Type u} [NonOrderedField K] (Z : K) :
    m177_OpenPortRel K 1 1 where
  rel := fun vIn iIn vOut iOut =>
    vIn m186a_port0 - vOut m186a_port0 = Z * iIn m186a_port0 ∧
    iOut m186a_port0 = iIn m186a_port0

/-- Relational `1 → 1` open-port realization of a parallel/shunt impedance `Z : K` across the bus:
    voltage continuity `vOut 0 = vIn 0` with shunt branch Ohm relation `Z * (iIn 0 - iOut 0) = vIn 0`
    (handling both nonzero stock impedances and `Z = 0` dead-short jumpers without division!). -/
def m186a_shuntImpedanceOpenPort {K : Type u} [NonOrderedField K] (Z : K) :
    m177_OpenPortRel K 1 1 where
  rel := fun vIn iIn vOut iOut =>
    vOut m186a_port0 = vIn m186a_port0 ∧
    Z * (iIn m186a_port0 - iOut m186a_port0) = vIn m186a_port0

/-- Open-port multiphysics realization of any discrete COTS stock expression in `m177_OpenPortECat K`. -/
def m186a_realizeStockPort {K : Type u} [NonOrderedField K] (cat : m186a_StockCatalog K) :
    {m n : Nat} → m186a_StockPortExpr cat m n → m177_OpenPortRel K m n
  | _, _, .wire n => (m177_OpenPortECat K).id n
  | _, _, .seriesStock idx => m186a_seriesImpedanceOpenPort (cat.val idx)
  | _, _, .shuntStock idx => m186a_shuntImpedanceOpenPort (cat.val idx)
  | _, _, .cascade e1 e2 =>
      (m177_OpenPortECat K).comp (m186a_realizeStockPort cat e1) (m186a_realizeStockPort cat e2)
  | _, _, .parallelTensor e1 e2 =>
      m177_tensorOpenPort (m186a_realizeStockPort cat e1) (m186a_realizeStockPort cat e2)

/-- Setoid-enriched E-Category of COTS stock circuits generated by `cat : m186a_StockCatalog K`,
    with behavioral port-relation equivalence inherited from `m177_OpenPortECat K` (using explicit relational port bi-implication). -/
def m186a_StockPortECat {K : Type u} [NonOrderedField K] (cat : m186a_StockCatalog K) :
    m177_ECategory.{0, 0} Nat where
  Hom := m186a_StockPortExpr cat
  equiv := fun {_ _} e1 e2 =>
    (m177_OpenPortECat K).equiv (m186a_realizeStockPort cat e1) (m186a_realizeStockPort cat e2)
  id := fun n => .wire n
  comp := fun e1 e2 => .cascade e1 e2
  equiv_refl := fun e => (m177_OpenPortECat K).equiv_refl (m186a_realizeStockPort cat e)
  equiv_symm := fun h => (m177_OpenPortECat K).equiv_symm h
  equiv_trans := fun h1 h2 => (m177_OpenPortECat K).equiv_trans h1 h2
  comp_congr := fun hf hg => (m177_OpenPortECat K).comp_congr hf hg
  id_comp := fun e => (m177_OpenPortECat K).id_comp (m186a_realizeStockPort cat e)
  comp_id := fun e => (m177_OpenPortECat K).comp_id (m186a_realizeStockPort cat e)
  assoc := fun f g h =>
    (m177_OpenPortECat K).assoc
      (m186a_realizeStockPort cat f)
      (m186a_realizeStockPort cat g)
      (m186a_realizeStockPort cat h)

/-- Faithful Setoid-enriched realization functor embedding `m186a_StockPortECat cat` into `m177_OpenPortECat K`. -/
def m186a_stockRealizationFunctor {K : Type u} [NonOrderedField K] (cat : m186a_StockCatalog K) :
    m177_EFunctor (m186a_StockPortECat cat) (m177_OpenPortECat K) where
  obj := fun n => n
  map := fun e => m186a_realizeStockPort cat e
  map_congr := fun h => h
  map_id := fun n => (m177_OpenPortECat K).equiv_refl ((m177_OpenPortECat K).id n)
  map_comp := fun e1 e2 =>
    (m177_OpenPortECat K).equiv_refl
      ((m177_OpenPortECat K).comp (m186a_realizeStockPort cat e1) (m186a_realizeStockPort cat e2))

/-- Action of `m186a_stockRealizationFunctor` lifting any COTS stock `m177_EIso` isomorphism
    directly to an open-port `m177_EIso` isomorphism in `m177_OpenPortECat K`. -/
def m186a_mapStockEIso {K : Type u} [NonOrderedField K] (cat : m186a_StockCatalog K)
    {m n : Nat} (iso : m177_EIso (m186a_StockPortECat cat) m n) :
    m177_EIso (m177_OpenPortECat K) m n where
  hom := (m186a_stockRealizationFunctor cat).map iso.hom
  inv := (m186a_stockRealizationFunctor cat).map iso.inv
  hom_inv_id := (m177_efunctor_preserves_eiso (m186a_stockRealizationFunctor cat) iso).1
  inv_hom_id := (m177_efunctor_preserves_eiso (m186a_stockRealizationFunctor cat) iso).2

private theorem p186a_unit_bom_eq_part_count {K : Type u} {cat : m186a_StockCatalog K}
    (h_unit : ∀ idx : Fin cat.S, cat.unitBomCost idx = 1) :
    ∀ {m n : Nat} (e : m186a_StockPortExpr cat m n),
      m186a_stockCatalogBomCost e = m186a_stockPartCount e := by
  intro m n e
  induction e with
  | wire _ => rfl
  | seriesStock idx => exact h_unit idx
  | shuntStock idx => exact h_unit idx
  | cascade _ _ ih1 ih2 =>
    show m186a_stockCatalogBomCost _ + m186a_stockCatalogBomCost _ =
         m186a_stockPartCount _ + m186a_stockPartCount _
    rw [ih1, ih2]
  | parallelTensor _ _ ih1 ih2 =>
    show m186a_stockCatalogBomCost _ + m186a_stockCatalogBomCost _ =
         m186a_stockPartCount _ + m186a_stockPartCount _
    rw [ih1, ih2]

private theorem p186a_series_stock_add_equiv {K : Type u} [NonOrderedField K] (Z1 Z2 : K) :
    (m177_OpenPortECat K).equiv
      ((m177_OpenPortECat K).comp (m186a_seriesImpedanceOpenPort Z1) (m186a_seriesImpedanceOpenPort Z2))
      (m186a_seriesImpedanceOpenPort (Z1 + Z2)) := by
  intro vA iA vC iC
  constructor
  · intro ⟨vB, iB, ⟨hv1, hi1⟩, ⟨hv2, hi2⟩⟩
    refine ⟨?_, ?_⟩
    · calc vA m186a_port0 - vC m186a_port0
        _ = (vA m186a_port0 - vB m186a_port0) + (vB m186a_port0 - vC m186a_port0) :=
          (p186a_sub_add_sub_cancel _ _ _).symm
        _ = Z1 * iA m186a_port0 + Z2 * iB m186a_port0 := by rw [hv1, hv2]
        _ = Z1 * iA m186a_port0 + Z2 * iA m186a_port0 := by rw [hi1]
        _ = (Z1 + Z2) * iA m186a_port0 := (NonOrderedField.right_distrib Z1 Z2 _).symm
    · exact hi2.trans hi1
  · intro ⟨hv, hi⟩
    refine ⟨fun _ => vA m186a_port0 - Z1 * iA m186a_port0, fun _ => iA m186a_port0, ?_, ?_⟩
    · refine ⟨?_, rfl⟩
      show vA m186a_port0 - (vA m186a_port0 - Z1 * iA m186a_port0) = Z1 * iA m186a_port0
      calc vA m186a_port0 - (vA m186a_port0 - Z1 * iA m186a_port0)
        _ = vA m186a_port0 + (-(vA m186a_port0 + (-(Z1 * iA m186a_port0)))) := by
          rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.sub_eq_add_neg]
        _ = vA m186a_port0 + ((-vA m186a_port0) + Z1 * iA m186a_port0) := by
          rw [p186a_neg_add, p186a_neg_neg]
        _ = (vA m186a_port0 + (-vA m186a_port0)) + Z1 * iA m186a_port0 :=
          (NonOrderedField.add_assoc _ _ _).symm
        _ = 0 + Z1 * iA m186a_port0 := by rw [p186a_add_neg]
        _ = Z1 * iA m186a_port0 := p186a_zero_add _
    · refine ⟨?_, hi⟩
      show (vA m186a_port0 - Z1 * iA m186a_port0) - vC m186a_port0 = Z2 * iA m186a_port0
      calc (vA m186a_port0 - Z1 * iA m186a_port0) - vC m186a_port0
        _ = (vA m186a_port0 + (-(Z1 * iA m186a_port0))) + (-vC m186a_port0) := by
          rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.sub_eq_add_neg]
        _ = (vA m186a_port0 - vC m186a_port0) - Z1 * iA m186a_port0 := by
          rw [p186a_add_right_comm, ← NonOrderedField.sub_eq_add_neg,
              ← NonOrderedField.sub_eq_add_neg]
        _ = (Z1 * iA m186a_port0 + Z2 * iA m186a_port0) - Z1 * iA m186a_port0 := by
          rw [hv, NonOrderedField.right_distrib]
        _ = (Z2 * iA m186a_port0 + Z1 * iA m186a_port0) - Z1 * iA m186a_port0 := by
          rw [NonOrderedField.add_comm (Z1 * iA m186a_port0) (Z2 * iA m186a_port0)]
        _ = Z2 * iA m186a_port0 := p186a_add_sub_cancel _ _

private theorem p186a_shunt_stock_parallel_equiv {K : Type u} [NonOrderedField K]
    (Z1 Z2 : K) (hZ1 : Z1 ≠ 0) (hZ12 : Z1 + Z2 ≠ 0) :
    (m177_OpenPortECat K).equiv
      ((m177_OpenPortECat K).comp (m186a_shuntImpedanceOpenPort Z1) (m186a_shuntImpedanceOpenPort Z2))
      (m186a_shuntImpedanceOpenPort ((Z1 * Z2) / (Z1 + Z2))) := by
  intro vA iA vC iC
  constructor
  · intro ⟨vB, iB, ⟨hv1, hi1⟩, ⟨hv2, hi2⟩⟩
    refine ⟨hv2.trans hv1, ?_⟩
    have h_prod : (Z1 * Z2) * (iA m186a_port0 - iC m186a_port0) = (Z1 + Z2) * vA m186a_port0 := by
      calc (Z1 * Z2) * (iA m186a_port0 - iC m186a_port0)
        _ = (Z1 * Z2) * ((iA m186a_port0 - iB m186a_port0) + (iB m186a_port0 - iC m186a_port0)) := by
          rw [p186a_sub_add_sub_cancel]
        _ = (Z1 * Z2) * (iA m186a_port0 - iB m186a_port0) +
            (Z1 * Z2) * (iB m186a_port0 - iC m186a_port0) :=
          NonOrderedField.left_distrib _ _ _
        _ = Z2 * (Z1 * (iA m186a_port0 - iB m186a_port0)) +
            Z1 * (Z2 * (iB m186a_port0 - iC m186a_port0)) := by
          rw [NonOrderedField.mul_comm Z1 Z2, NonOrderedField.mul_assoc Z2 Z1 _,
              NonOrderedField.mul_comm Z2 Z1, NonOrderedField.mul_assoc Z1 Z2 _]
        _ = Z2 * vA m186a_port0 + Z1 * vA m186a_port0 := by rw [hi1, hi2, hv1]
        _ = Z1 * vA m186a_port0 + Z2 * vA m186a_port0 := NonOrderedField.add_comm _ _
        _ = (Z1 + Z2) * vA m186a_port0 := (NonOrderedField.right_distrib Z1 Z2 _).symm
    apply NonOrderedField.eq_of_mul_left_cancel hZ12
    calc (Z1 + Z2) * (((Z1 * Z2) / (Z1 + Z2)) * (iA m186a_port0 - iC m186a_port0))
      _ = ((Z1 + Z2) * ((Z1 * Z2) / (Z1 + Z2))) * (iA m186a_port0 - iC m186a_port0) :=
        (NonOrderedField.mul_assoc _ _ _).symm
      _ = (Z1 * Z2) * (iA m186a_port0 - iC m186a_port0) := by
        rw [NonOrderedField.mul_div_cancel_left (Z1 * Z2) hZ12]
      _ = (Z1 + Z2) * vA m186a_port0 := h_prod
  · intro ⟨hv, hi⟩
    refine ⟨fun _ => vA m186a_port0, fun _ => iA m186a_port0 - vA m186a_port0 / Z1, ?_, ?_⟩
    · refine ⟨rfl, ?_⟩
      show Z1 * (iA m186a_port0 - (iA m186a_port0 - vA m186a_port0 / Z1)) = vA m186a_port0
      have h_diff : iA m186a_port0 - (iA m186a_port0 - vA m186a_port0 / Z1) = vA m186a_port0 / Z1 := by
        calc iA m186a_port0 - (iA m186a_port0 - vA m186a_port0 / Z1)
          _ = iA m186a_port0 + (-(iA m186a_port0 + (-(vA m186a_port0 / Z1)))) := by
            rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.sub_eq_add_neg]
          _ = (iA m186a_port0 + (-iA m186a_port0)) + vA m186a_port0 / Z1 := by
            rw [p186a_neg_add, p186a_neg_neg, ← NonOrderedField.add_assoc]
          _ = vA m186a_port0 / Z1 := by
            rw [p186a_add_neg, p186a_zero_add]
      rw [h_diff]
      exact NonOrderedField.mul_div_cancel_left _ hZ1
    · refine ⟨hv, ?_⟩
      show Z2 * ((iA m186a_port0 - vA m186a_port0 / Z1) - iC m186a_port0) = vA m186a_port0
      have h_prod : (Z1 * Z2) * (iA m186a_port0 - iC m186a_port0) = (Z1 + Z2) * vA m186a_port0 := by
        calc (Z1 * Z2) * (iA m186a_port0 - iC m186a_port0)
          _ = ((Z1 + Z2) * ((Z1 * Z2) / (Z1 + Z2))) * (iA m186a_port0 - iC m186a_port0) := by
            rw [NonOrderedField.mul_div_cancel_left (Z1 * Z2) hZ12]
          _ = (Z1 + Z2) * (((Z1 * Z2) / (Z1 + Z2)) * (iA m186a_port0 - iC m186a_port0)) :=
            NonOrderedField.mul_assoc _ _ _
          _ = (Z1 + Z2) * vA m186a_port0 := by rw [hi]
      have h_rearr :
          (iA m186a_port0 - vA m186a_port0 / Z1) - iC m186a_port0 =
          (iA m186a_port0 - iC m186a_port0) - vA m186a_port0 / Z1 := by
        calc (iA m186a_port0 - vA m186a_port0 / Z1) - iC m186a_port0
          _ = (iA m186a_port0 + (-(vA m186a_port0 / Z1))) + (-iC m186a_port0) := by
            rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.sub_eq_add_neg]
          _ = (iA m186a_port0 - iC m186a_port0) - vA m186a_port0 / Z1 := by
            rw [p186a_add_right_comm, ← NonOrderedField.sub_eq_add_neg,
                ← NonOrderedField.sub_eq_add_neg]
      apply NonOrderedField.eq_of_mul_left_cancel hZ1
      calc Z1 * (Z2 * ((iA m186a_port0 - vA m186a_port0 / Z1) - iC m186a_port0))
        _ = (Z1 * Z2) * ((iA m186a_port0 - iC m186a_port0) - vA m186a_port0 / Z1) := by
          rw [h_rearr, ← NonOrderedField.mul_assoc]
        _ = (Z1 * Z2) * (iA m186a_port0 - iC m186a_port0) -
            (Z1 * Z2) * (vA m186a_port0 / Z1) := p186a_mul_sub _ _ _
        _ = (Z1 * vA m186a_port0 + Z2 * vA m186a_port0) -
            Z2 * (Z1 * (vA m186a_port0 / Z1)) := by
          rw [h_prod, NonOrderedField.right_distrib,
              NonOrderedField.mul_comm Z1 Z2, NonOrderedField.mul_assoc Z2 Z1 _]
        _ = (Z1 * vA m186a_port0 + Z2 * vA m186a_port0) - Z2 * vA m186a_port0 := by
          rw [NonOrderedField.mul_div_cancel_left _ hZ1]
        _ = Z1 * vA m186a_port0 := p186a_add_sub_cancel _ _

private theorem p186a_tensor_open_port_congr {K : Type u}
    {m1 n1 m2 n2 : Nat}
    {R1 R1' : m177_OpenPortRel K m1 n1} {R2 R2' : m177_OpenPortRel K m2 n2}
    (h1 : (m177_OpenPortECat K).equiv R1 R1')
    (h2 : (m177_OpenPortECat K).equiv R2 R2') :
    (m177_OpenPortECat K).equiv (m177_tensorOpenPort R1 R2) (m177_tensorOpenPort R1' R2') := by
  intro vIn iIn vOut iOut
  constructor
  · intro ⟨vIn1, iIn1, vIn2, iIn2, vOut1, iOut1, vOut2, iOut2, hvI, hiI, hvO, hiO, hr1, hr2⟩
    exact ⟨vIn1, iIn1, vIn2, iIn2, vOut1, iOut1, vOut2, iOut2, hvI, hiI, hvO, hiO,
           (h1 vIn1 iIn1 vOut1 iOut1).mp hr1, (h2 vIn2 iIn2 vOut2 iOut2).mp hr2⟩
  · intro ⟨vIn1, iIn1, vIn2, iIn2, vOut1, iOut1, vOut2, iOut2, hvI, hiI, hvO, hiO, hr1, hr2⟩
    exact ⟨vIn1, iIn1, vIn2, iIn2, vOut1, iOut1, vOut2, iOut2, hvI, hiI, hvO, hiO,
           (h1 vIn1 iIn1 vOut1 iOut1).mpr hr1, (h2 vIn2 iIn2 vOut2 iOut2).mpr hr2⟩

/-- **Theorem 186.1 (`m186_cots_stock_catalog_monoidal_embedding_functor`)**:
    For any discrete COTS Stock Catalog `cat : m186a_StockCatalog K` over `[NonOrderedField K]`,
    the Setoid-enriched realization functor `F := m186a_stockRealizationFunctor cat` embeds
    `m186a_StockPortECat cat` into `m177_OpenPortECat K` via explicit relational port bi-implication:
    1. **Identity, Cascade Composition & Faithfulness**: `F` preserves `id`, `comp`, and reflects
       behavioral equivalence (`D.equiv (F.map e1) (F.map e2) → C.equiv e1 e2`),
    2. **`m177_EIso` Isomorphism Preservation**: every stock isomorphism `iso` maps to a verified
       `m177_EIso (m177_OpenPortECat K) m n` via `m186a_mapStockEIso cat iso`,
    3. **Monoidal Parallel Tensoring & Additive Unit BOM Cost**: `F` maps `.parallelTensor e1 e2`
       compatibly to `m177_tensorOpenPort` respecting behavioral equivalence, with exact additive
       BOM part counts (`partCount = 1` on stock leaves, additive across cascade & tensor, and
       agreeing identically with `m186a_stockCatalogBomCost` whenever `∀ idx, cat.unitBomCost idx = 1`),
    4. **Series & Parallel COTS Stock Combination Laws**: cascading two series stock items `i, j`
       is equivalent in `m177_OpenPortECat K` to lumped series impedance `cat.val i + cat.val j`,
       and cascading two shunt stock items `i, j` (`cat.val i ≠ 0`, `cat.val i + cat.val j ≠ 0`)
       is equivalent to lumped parallel impedance `(cat.val i * cat.val j) / (cat.val i + cat.val j)`. -/
theorem m186_cots_stock_catalog_monoidal_embedding_functor
    {K : Type u} [NonOrderedField K] (cat : m186a_StockCatalog K) :
    let C := m186a_StockPortECat cat
    let D := m177_OpenPortECat K
    let F := m186a_stockRealizationFunctor cat
    (∀ n : Nat, D.equiv (F.map (C.id n)) (D.id (F.obj n))) ∧
    (∀ {a b c : Nat} (e1 : C.Hom a b) (e2 : C.Hom b c),
      D.equiv (F.map (C.comp e1 e2)) (D.comp (F.map e1) (F.map e2))) ∧
    (∀ {m n : Nat} {e1 e2 : C.Hom m n},
      D.equiv (F.map e1) (F.map e2) → C.equiv e1 e2) ∧
    (∀ {m n : Nat} (iso : m177_EIso C m n),
      D.equiv (D.comp (m186a_mapStockEIso cat iso).hom (m186a_mapStockEIso cat iso).inv) (D.id m) ∧
      D.equiv (D.comp (m186a_mapStockEIso cat iso).inv (m186a_mapStockEIso cat iso).hom) (D.id n)) ∧
    (∀ {m1 n1 m2 n2 : Nat} (e1 e1' : C.Hom m1 n1) (e2 e2' : C.Hom m2 n2),
      C.equiv e1 e1' → C.equiv e2 e2' →
      D.equiv (F.map (.parallelTensor e1 e2)) (m177_tensorOpenPort (F.map e1') (F.map e2')) ∧
      m186a_stockPartCount (.parallelTensor e1 e2) =
        m186a_stockPartCount e1 + m186a_stockPartCount e2) ∧
    ((∀ idx : Fin cat.S, cat.unitBomCost idx = 1) →
      ∀ {m n : Nat} (e : C.Hom m n), m186a_stockCatalogBomCost e = m186a_stockPartCount e) ∧
    (∀ (i j : Fin cat.S),
      D.equiv (F.map (C.comp (.seriesStock i) (.seriesStock j)))
              (m186a_seriesImpedanceOpenPort (cat.val i + cat.val j)) ∧
      m186a_stockPartCount (C.comp (.seriesStock i) (.seriesStock j)) = 2) ∧
    (∀ (i j : Fin cat.S), cat.val i ≠ 0 → cat.val i + cat.val j ≠ 0 →
      D.equiv (F.map (C.comp (.shuntStock i) (.shuntStock j)))
              (m186a_shuntImpedanceOpenPort ((cat.val i * cat.val j) / (cat.val i + cat.val j)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (m186a_stockRealizationFunctor cat).map_id n
  · intro a b c e1 e2
    exact (m186a_stockRealizationFunctor cat).map_comp e1 e2
  · intro m n e1 e2 h
    exact h
  · intro m n iso
    exact ⟨(m186a_mapStockEIso cat iso).hom_inv_id, (m186a_mapStockEIso cat iso).inv_hom_id⟩
  · intro m1 n1 m2 n2 e1 e1' e2 e2' h1 h2
    exact ⟨p186a_tensor_open_port_congr h1 h2, rfl⟩
  · intro h_unit m n e
    exact p186a_unit_bom_eq_part_count h_unit e
  · intro i j
    exact ⟨p186a_series_stock_add_equiv (cat.val i) (cat.val j), rfl⟩
  · intro i j hi hij
    exact p186a_shunt_stock_parallel_equiv (cat.val i) (cat.val j) hi hij

/-! ### Part 2 (`T186.2`): 2-Port Scattering Redheffer Star & Zero-Backaction Matched Monoid -/

/-- General 2-port scattering matrix `((s11, s12), (s21, s22))` over `[NonOrderedField K]`. -/
structure m186a_Scattering2Port (K : Type u) where
  s11 : K
  s12 : K
  s21 : K
  s22 : K

private theorem p186a_scattering_ext {K : Type u} {A B : m186a_Scattering2Port K}
    (h11 : A.s11 = B.s11) (h12 : A.s12 = B.s12)
    (h21 : A.s21 = B.s21) (h22 : A.s22 = B.s22) : A = B := by
  cases A
  cases B
  dsimp at h11 h12 h21 h22
  rw [h11, h12, h21, h22]

/-- Lossless zero-length matched reference thru-line identity 2-port (`s11 = 0, s12 = 1, s21 = 1, s22 = 0`). -/
def m186a_scatteringId {K : Type u} [NonOrderedField K] : m186a_Scattering2Port K where
  s11 := 0
  s12 := 1
  s21 := 1
  s22 := 0

/-- Predicate characterizing the **Image-Matched Zero-Reflection Subcategory** (`s11 = 0 ∧ s22 = 0`). -/
def m186a_isImageMatched {K : Type u} [NonOrderedField K] (S : m186a_Scattering2Port K) : Prop :=
  S.s11 = 0 ∧ S.s22 = 0

/-- Redheffer inter-stage multiple-reflection loop denominator `1 - S1.s22 * S2.s11`. -/
def m186a_redhefferDenom {K : Type u} [NonOrderedField K]
    (S1 S2 : m186a_Scattering2Port K) : K :=
  1 - S1.s22 * S2.s11

/-- Redheffer star cascade `S1 ⋆ S2` of two 2-port scattering networks over `[NonOrderedField K]`. -/
def m186a_redhefferStar {K : Type u} [NonOrderedField K]
    (S1 S2 : m186a_Scattering2Port K) : m186a_Scattering2Port K where
  s11 := S1.s11 + (S1.s12 * S2.s11 * S1.s21) / m186a_redhefferDenom S1 S2
  s12 := (S1.s12 * S2.s12) / m186a_redhefferDenom S1 S2
  s21 := (S2.s21 * S1.s21) / m186a_redhefferDenom S1 S2
  s22 := S2.s22 + (S2.s21 * S1.s22 * S2.s12) / m186a_redhefferDenom S1 S2

/-- Finite product `∏_{k < N} f(k)` over any `[NonOrderedField K]`. -/
def m186a_finProd {K : Type u} [NonOrderedField K] : (N : Nat) → (Fin N → K) → K
  | 0, _ => 1
  | n + 1, f => m186a_finProd n (fun i => f (castSuccFin i)) * f (lastFin n)

/-- Left-to-right `N`-stage Redheffer star cascade `S_0 ⋆ S_1 ⋆ ⋯ ⋆ S_{N-1}`. -/
def m186a_cascadeScatteringN {K : Type u} [NonOrderedField K] :
    (N : Nat) → (Fin N → m186a_Scattering2Port K) → m186a_Scattering2Port K
  | 0, _ => m186a_scatteringId
  | n + 1, stages =>
      m186a_redhefferStar
        (m186a_cascadeScatteringN n (fun i => stages (castSuccFin i)))
        (stages (lastFin n))

private theorem p186a_matched_denom_eq_one {K : Type u} [NonOrderedField K]
    {S1 S2 : m186a_Scattering2Port K}
    (h1 : m186a_isImageMatched S1) (h2 : m186a_isImageMatched S2) :
    m186a_redhefferDenom S1 S2 = 1 := by
  unfold m186a_redhefferDenom
  rw [h1.2, h2.1, NonOrderedField.mul_zero, p186a_sub_zero]

private theorem p186a_matched_star_laws {K : Type u} [NonOrderedField K]
    {S1 S2 : m186a_Scattering2Port K}
    (h1 : m186a_isImageMatched S1) (h2 : m186a_isImageMatched S2) :
    m186a_redhefferDenom S1 S2 = 1 ∧
    (m186a_redhefferStar S1 S2).s11 = 0 ∧
    (m186a_redhefferStar S1 S2).s22 = 0 ∧
    (m186a_redhefferStar S1 S2).s21 = S2.s21 * S1.s21 ∧
    (m186a_redhefferStar S1 S2).s12 = S1.s12 * S2.s12 := by
  have hd : m186a_redhefferDenom S1 S2 = 1 := p186a_matched_denom_eq_one h1 h2
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · show S1.s11 + (S1.s12 * S2.s11 * S1.s21) / m186a_redhefferDenom S1 S2 = 0
    rw [hd, h1.1, h2.1, NonOrderedField.mul_zero, NonOrderedField.zero_mul,
        p186a_zero_div, p186a_add_zero]
  · show S2.s22 + (S2.s21 * S1.s22 * S2.s12) / m186a_redhefferDenom S1 S2 = 0
    rw [hd, h2.2, h1.2, NonOrderedField.mul_zero, NonOrderedField.zero_mul,
        p186a_zero_div, p186a_add_zero]
  · show (S2.s21 * S1.s21) / m186a_redhefferDenom S1 S2 = S2.s21 * S1.s21
    rw [hd, p186a_div_one]
  · show (S1.s12 * S2.s12) / m186a_redhefferDenom S1 S2 = S1.s12 * S2.s12
    rw [hd, p186a_div_one]

private theorem p186a_matched_cascadeN_factorization {K : Type u} [NonOrderedField K] :
    ∀ (N : Nat) (stages : Fin N → m186a_Scattering2Port K),
      (∀ k : Fin N, m186a_isImageMatched (stages k)) →
      m186a_isImageMatched (m186a_cascadeScatteringN N stages) ∧
      (m186a_cascadeScatteringN N stages).s21 = m186a_finProd N (fun k => (stages k).s21) ∧
      (m186a_cascadeScatteringN N stages).s12 = m186a_finProd N (fun k => (stages k).s12) := by
  intro N
  induction N with
  | zero =>
    intro _ _
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | succ n ih =>
    intro stages h_matched
    have h_pre := ih (fun i => stages (castSuccFin i)) (fun i => h_matched (castSuccFin i))
    have h_last := h_matched (lastFin n)
    have h_step := p186a_matched_star_laws h_pre.1 h_last
    refine ⟨⟨h_step.2.1, h_step.2.2.1⟩, ?_, ?_⟩
    · show (m186a_redhefferStar _ (stages (lastFin n))).s21 =
           m186a_finProd n (fun i => (stages (castSuccFin i)).s21) * (stages (lastFin n)).s21
      rw [h_step.2.2.2.1, h_pre.2.1, NonOrderedField.mul_comm]
    · show (m186a_redhefferStar _ (stages (lastFin n))).s12 =
           m186a_finProd n (fun i => (stages (castSuccFin i)).s12) * (stages (lastFin n)).s12
      rw [h_step.2.2.2.2, h_pre.2.2]

/-- **Theorem 186.2 (`m186_matched_scattering_redheffer_zero_backaction_monoid_hom`)**:
    Over ANY `[NonOrderedField K]`, restricting the 2-port Redheffer star product `m186a_redhefferStar`
    to the **Image-Matched Zero-Reflection Subcategory** (`m186a_isImageMatched`: `s11 = 0 ∧ s22 = 0`)
    eliminates inter-stage multiple-reflection loading 100% without denominator side-conditions:
    1. `m186a_redhefferDenom S1 S2 = 1` identically (`1 - 0 * 0 = 1`),
    2. Zero-reflection is strictly closed: `(S1 ⋆ S2).s11 = 0` and `(S1 ⋆ S2).s22 = 0`,
    3. Forward transmission factors in one shot: `(S1 ⋆ S2).s21 = S2.s21 * S1.s21`,
    4. Reverse transmission factors in one shot: `(S1 ⋆ S2).s12 = S1.s12 * S2.s12`,
    5. Matched Redheffer cascading forms an associative monoid with identity `m186a_scatteringId`,
    6. Arbitrary `N`-stage cascade gain `(m186a_cascadeScatteringN N stages).s21` (and `.s12`)
       equals the exact single-stage product `m186a_finProd N (fun k => (stages k).s21)` with zero reflection. -/
theorem m186_matched_scattering_redheffer_zero_backaction_monoid_hom
    {K : Type u} [NonOrderedField K] :
    (∀ {S1 S2 : m186a_Scattering2Port K},
      m186a_isImageMatched S1 → m186a_isImageMatched S2 →
      m186a_redhefferDenom S1 S2 = 1 ∧
      (m186a_redhefferStar S1 S2).s11 = 0 ∧
      (m186a_redhefferStar S1 S2).s22 = 0 ∧
      (m186a_redhefferStar S1 S2).s21 = S2.s21 * S1.s21 ∧
      (m186a_redhefferStar S1 S2).s12 = S1.s12 * S2.s12) ∧
    (∀ {S : m186a_Scattering2Port K},
      m186a_isImageMatched S →
      m186a_redhefferStar m186a_scatteringId S = S ∧
      m186a_redhefferStar S m186a_scatteringId = S) ∧
    (∀ {S1 S2 S3 : m186a_Scattering2Port K},
      m186a_isImageMatched S1 → m186a_isImageMatched S2 → m186a_isImageMatched S3 →
      m186a_redhefferStar (m186a_redhefferStar S1 S2) S3 =
      m186a_redhefferStar S1 (m186a_redhefferStar S2 S3)) ∧
    (∀ (N : Nat) (stages : Fin N → m186a_Scattering2Port K),
      (∀ k : Fin N, m186a_isImageMatched (stages k)) →
      m186a_isImageMatched (m186a_cascadeScatteringN N stages) ∧
      (m186a_cascadeScatteringN N stages).s21 = m186a_finProd N (fun k => (stages k).s21) ∧
      (m186a_cascadeScatteringN N stages).s12 = m186a_finProd N (fun k => (stages k).s12)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S1 S2 h1 h2
    exact p186a_matched_star_laws h1 h2
  · intro S hS
    have hId : m186a_isImageMatched (m186a_scatteringId (K := K)) := ⟨rfl, rfl⟩
    have hL := p186a_matched_star_laws hId hS
    have hR := p186a_matched_star_laws hS hId
    constructor
    · apply p186a_scattering_ext
      · exact hL.2.1.trans hS.1.symm
      · rw [hL.2.2.2.2]; exact p186a_one_mul S.s12
      · rw [hL.2.2.2.1]; exact p186a_mul_one S.s21
      · exact hL.2.2.1.trans hS.2.symm
    · apply p186a_scattering_ext
      · exact hR.2.1.trans hS.1.symm
      · rw [hR.2.2.2.2]; exact p186a_mul_one S.s12
      · rw [hR.2.2.2.1]; exact p186a_one_mul S.s21
      · exact hR.2.2.1.trans hS.2.symm
  · intro S1 S2 S3 h1 h2 h3
    have h12 := p186a_matched_star_laws h1 h2
    have h23 := p186a_matched_star_laws h2 h3
    have h12_3 := p186a_matched_star_laws ⟨h12.2.1, h12.2.2.1⟩ h3
    have h1_23 := p186a_matched_star_laws h1 ⟨h23.2.1, h23.2.2.1⟩
    apply p186a_scattering_ext
    · exact h12_3.2.1.trans h1_23.2.1.symm
    · rw [h12_3.2.2.2.2, h12.2.2.2.2, h1_23.2.2.2.2, h23.2.2.2.2, NonOrderedField.mul_assoc]
    · rw [h12_3.2.2.2.1, h12.2.2.2.1, h1_23.2.2.2.1, h23.2.2.2.1]
      exact (NonOrderedField.mul_assoc S3.s21 S2.s21 S1.s21).symm
    · exact h12_3.2.2.1.trans h1_23.2.2.1.symm
  · exact p186a_matched_cascadeN_factorization

/-! ### Part 3 (`T186.3`): Zobel Bridged-T Constant-Resistance Stock Cell & `N`-Stage Cascade -/

/-- Bridged-T Constant-Resistance COTS Stock Cell over `[NonOrderedField K]`:
    left and right T-arms equal characteristic stock resistance `R0`, top bridge impedance `Z1`
    spans port 1 to port 2, and center stem impedance `Z2` shunts the T-junction to ground under
    the Boucherot duality product `Z1 * Z2 = R0 * R0`. -/
structure m186a_BridgedTStockCell (K : Type u) where
  R0 : K
  Z1 : K
  Z2 : K

/-- Exact 2-node nodal determinant `R0^2 + 2*R0*Z1 + 2*R0*Z2 + 3*Z1*Z2` of a Bridged-T cell
    terminated in `R0` (which factors identically as `2 * ((R0 + Z1) * (R0 + Z2))` when `Z1 * Z2 = R0^2`). -/
def m186a_bridgedTNodalDenom {K : Type u} [NonOrderedField K] (R0 Z1 Z2 : K) : K :=
  R0 * R0 + 2 * (R0 * Z1) + 2 * (R0 * Z2) + 3 * (Z1 * Z2)

/-- Complete microscopic 5-branch Ohm + 3-node current-continuity state of a Bridged-T cell
    `c` terminated at its output port by characteristic load impedance `c.R0` (`vOut = c.R0 * iLoad`). -/
structure m186a_BridgedTTerminatedState {K : Type u} [NonOrderedField K]
    (c : m186a_BridgedTStockCell K) where
  vIn : K
  vMid : K
  vOut : K
  iIn : K
  iLeft : K
  iRight : K
  iBridge : K
  iShunt : K
  iLoad : K
  ohm_left : vIn - vMid = c.R0 * iLeft
  ohm_right : vMid - vOut = c.R0 * iRight
  ohm_bridge : vIn - vOut = c.Z1 * iBridge
  ohm_shunt : vMid = c.Z2 * iShunt
  ohm_load : vOut = c.R0 * iLoad
  kcl_in : iIn = iLeft + iBridge
  kcl_mid : iLeft = iShunt + iRight
  kcl_out : iRight + iBridge = iLoad

/-- Inductive `N`-stage physical cascade predicate gluing `N` distinct Bridged-T stock cells
    (all sharing characteristic stock resistance `R0`) end-to-end into a final `R0` load termination,
    recording every stage's microscopic internal branch currents and node potentials. -/
def m186a_bridgedTCascadeRel {K : Type u} [NonOrderedField K] (R0 : K) :
    (N : Nat) → (Fin N → K) → (Fin N → K) → K → K → K → Prop
  | 0, _, _, vIn, iIn, vOut => vIn = R0 * iIn ∧ vOut = vIn
  | n + 1, Z1s, Z2s, vIn, iIn, vOut =>
      ∃ (vPen iPen : K)
        (stLast : m186a_BridgedTTerminatedState ⟨R0, Z1s (lastFin n), Z2s (lastFin n)⟩),
        m186a_bridgedTCascadeRel R0 n
          (fun k => Z1s (castSuccFin k)) (fun k => Z2s (castSuccFin k))
          vIn iIn vPen ∧
        stLast.vIn = vPen ∧
        stLast.iIn = iPen ∧
        stLast.vOut = vOut

private theorem p186a_bridged_t_nodal_denom_factor {K : Type u} [NonOrderedField K]
    (R0 Z1 Z2 : K) (h_bouch : Z1 * Z2 = R0 * R0) :
    m186a_bridgedTNodalDenom R0 Z1 Z2 = 2 * ((R0 + Z1) * (R0 + Z2)) := by
  let A := R0 * R0
  let B := R0 * Z1
  let C := R0 * Z2
  have h_prod : (R0 + Z1) * (R0 + Z2) = (A + A) + (B + C) := by
    calc (R0 + Z1) * (R0 + Z2)
      _ = R0 * (R0 + Z2) + Z1 * (R0 + Z2) := NonOrderedField.right_distrib R0 Z1 (R0 + Z2)
      _ = (A + C) + (B + A) := by
        rw [NonOrderedField.left_distrib, NonOrderedField.left_distrib,
            NonOrderedField.mul_comm Z1 R0, h_bouch]
      _ = (A + C) + (A + B) := by rw [NonOrderedField.add_comm B A]
      _ = (A + A) + (C + B) := NonOrderedField.add_add_add_comm A C A B
      _ = (A + A) + (B + C) := by rw [NonOrderedField.add_comm C B]
  unfold m186a_bridgedTNodalDenom
  rw [h_bouch, h_prod, p186a_two_mul B, p186a_two_mul C, p186a_three_mul A,
      p186a_two_mul ((A + A) + (B + C))]
  calc ((A + (B + B)) + (C + C)) + ((A + A) + A)
    _ = (A + ((B + B) + (C + C))) + ((A + A) + A) := by
      rw [NonOrderedField.add_assoc A (B + B) (C + C)]
    _ = (A + (A + A)) + (((B + B) + (C + C)) + A) :=
      NonOrderedField.add_add_add_comm A ((B + B) + (C + C)) (A + A) A
    _ = ((A + A) + A) + (A + ((B + B) + (C + C))) := by
      rw [NonOrderedField.add_comm A (A + A),
          NonOrderedField.add_comm ((B + B) + (C + C)) A]
    _ = (((A + A) + A) + A) + ((B + B) + (C + C)) :=
      (NonOrderedField.add_assoc ((A + A) + A) A ((B + B) + (C + C))).symm
    _ = ((A + A) + (A + A)) + ((B + B) + (C + C)) := by
      rw [NonOrderedField.add_assoc (A + A) A A]
    _ = ((A + A) + (B + C)) + ((A + A) + (B + C)) := by
      rw [← NonOrderedField.add_add_add_comm B C B C]
      exact NonOrderedField.add_add_add_comm (A + A) (A + A) (B + C) (B + C)

private theorem p186a_bridged_t_single_stage {K : Type u} [NonOrderedField K]
    (c : m186a_BridgedTStockCell K)
    (st : m186a_BridgedTTerminatedState c)
    (hR0 : c.R0 ≠ 0)
    (hZ1 : c.R0 + c.Z1 ≠ 0)
    (hDen : m186a_bridgedTNodalDenom c.R0 c.Z1 c.Z2 ≠ 0)
    (hBouch : c.Z1 * c.Z2 = c.R0 * c.R0) :
    st.vIn = c.R0 * st.iIn ∧
    st.iRight = 0 ∧
    st.vMid = st.vOut ∧
    st.vOut = (c.R0 / (c.R0 + c.Z1)) * st.vIn := by
  have h_vin_expr : st.vIn = c.Z2 * st.iShunt + c.R0 * (st.iShunt + st.iRight) := by
    calc st.vIn
      _ = (st.vIn - st.vMid) + st.vMid := (p186a_sub_add_cancel st.vIn st.vMid).symm
      _ = c.R0 * (st.iShunt + st.iRight) + c.Z2 * st.iShunt := by
        rw [st.ohm_left, st.kcl_mid, st.ohm_shunt]
      _ = c.Z2 * st.iShunt + c.R0 * (st.iShunt + st.iRight) := NonOrderedField.add_comm _ _
  have h_vout_expr : st.vOut = c.R0 * (st.iRight + st.iBridge) := by
    rw [st.ohm_load, ← st.kcl_out]
  -- Loop equation h2: (R0 + Z2) * iShunt = (R0 + Z1) * iBridge
  have h_loop2 : (c.R0 + c.Z2) * st.iShunt = (c.R0 + c.Z1) * st.iBridge := by
    have h_diff : st.vIn - st.vOut = (c.R0 + c.Z2) * st.iShunt - c.R0 * st.iBridge := by
      calc st.vIn - st.vOut
        _ = (c.Z2 * st.iShunt + (c.R0 * st.iShunt + c.R0 * st.iRight)) -
            (c.R0 * st.iRight + c.R0 * st.iBridge) := by
          rw [h_vin_expr, h_vout_expr,
              NonOrderedField.left_distrib c.R0 st.iShunt st.iRight,
              NonOrderedField.left_distrib c.R0 st.iRight st.iBridge]
        _ = ((c.R0 * st.iShunt + c.Z2 * st.iShunt) + c.R0 * st.iRight) +
            ((-(c.R0 * st.iRight)) + (-(c.R0 * st.iBridge))) := by
          rw [← NonOrderedField.add_assoc (c.Z2 * st.iShunt) (c.R0 * st.iShunt) (c.R0 * st.iRight),
              NonOrderedField.add_comm (c.Z2 * st.iShunt) (c.R0 * st.iShunt),
              NonOrderedField.sub_eq_add_neg, p186a_neg_add]
        _ = (c.R0 * st.iShunt + c.Z2 * st.iShunt) +
            ((c.R0 * st.iRight + (-(c.R0 * st.iRight))) + (-(c.R0 * st.iBridge))) := by
          rw [NonOrderedField.add_assoc (c.R0 * st.iShunt + c.Z2 * st.iShunt),
              ← NonOrderedField.add_assoc (c.R0 * st.iRight)]
        _ = (c.R0 + c.Z2) * st.iShunt - c.R0 * st.iBridge := by
          rw [p186a_add_neg, p186a_zero_add,
              ← NonOrderedField.right_distrib, ← NonOrderedField.sub_eq_add_neg]
    calc (c.R0 + c.Z2) * st.iShunt
      _ = ((c.R0 + c.Z2) * st.iShunt - c.R0 * st.iBridge) + c.R0 * st.iBridge :=
        (p186a_sub_add_cancel _ _).symm
      _ = c.Z1 * st.iBridge + c.R0 * st.iBridge := by rw [← h_diff, st.ohm_bridge]
      _ = c.R0 * st.iBridge + c.Z1 * st.iBridge := NonOrderedField.add_comm _ _
      _ = (c.R0 + c.Z1) * st.iBridge := (NonOrderedField.right_distrib _ _ _).symm
  -- Z_in error: vIn - R0 * iIn = Z2 * iShunt - R0 * iBridge
  have h_zin_diff : st.vIn - c.R0 * st.iIn = c.Z2 * st.iShunt - c.R0 * st.iBridge := by
    calc st.vIn - c.R0 * st.iIn
      _ = (c.Z2 * st.iShunt + c.R0 * (st.iShunt + st.iRight)) -
          (c.R0 * (st.iShunt + st.iRight) + c.R0 * st.iBridge) := by
        rw [h_vin_expr, st.kcl_in, st.kcl_mid,
            NonOrderedField.left_distrib c.R0 (st.iShunt + st.iRight) st.iBridge]
      _ = c.Z2 * st.iShunt +
          ((c.R0 * (st.iShunt + st.iRight) + (-(c.R0 * (st.iShunt + st.iRight)))) +
           (-(c.R0 * st.iBridge))) := by
        rw [NonOrderedField.sub_eq_add_neg, p186a_neg_add,
            NonOrderedField.add_assoc (c.Z2 * st.iShunt),
            ← NonOrderedField.add_assoc (c.R0 * (st.iShunt + st.iRight))]
      _ = c.Z2 * st.iShunt - c.R0 * st.iBridge := by
        rw [p186a_add_neg, p186a_zero_add, ← NonOrderedField.sub_eq_add_neg]
  -- Multiply by (R0 + Z1) and apply Boucherot duality Z1 * Z2 = R0 * R0!
  have h_balance_branch : c.Z2 * st.iShunt - c.R0 * st.iBridge = 0 := by
    apply p186a_eq_zero_of_mul_eq_zero_left hZ1
    calc (c.R0 + c.Z1) * (c.Z2 * st.iShunt - c.R0 * st.iBridge)
      _ = (c.R0 + c.Z1) * (c.Z2 * st.iShunt) - (c.R0 + c.Z1) * (c.R0 * st.iBridge) :=
        p186a_mul_sub _ _ _
      _ = ((c.R0 * c.Z2 + c.Z1 * c.Z2) * st.iShunt) - c.R0 * ((c.R0 + c.Z1) * st.iBridge) := by
        rw [← NonOrderedField.mul_assoc (c.R0 + c.Z1) c.Z2 st.iShunt,
            NonOrderedField.right_distrib c.R0 c.Z1 c.Z2,
            ← NonOrderedField.mul_assoc (c.R0 + c.Z1) c.R0 st.iBridge,
            NonOrderedField.mul_comm (c.R0 + c.Z1) c.R0,
            NonOrderedField.mul_assoc c.R0 (c.R0 + c.Z1) st.iBridge]
      _ = c.R0 * ((c.R0 + c.Z2) * st.iShunt) - c.R0 * ((c.R0 + c.Z1) * st.iBridge) := by
        rw [hBouch, NonOrderedField.add_comm (c.R0 * c.Z2) (c.R0 * c.R0),
            ← NonOrderedField.left_distrib c.R0 c.R0 c.Z2,
            NonOrderedField.mul_assoc c.R0 (c.R0 + c.Z2) st.iShunt]
      _ = 0 := by rw [h_loop2, NonOrderedField.sub_self]
  have h_zin : st.vIn = c.R0 * st.iIn :=
    NonOrderedField.sub_eq_zero_iff.mp (h_zin_diff.trans h_balance_branch)
  have h_z2_eq : c.Z2 * st.iShunt = c.R0 * st.iBridge :=
    NonOrderedField.sub_eq_zero_iff.mp h_balance_branch
  -- Extract (2 : K) ≠ 0 from nodal denominator = 2 * ((R0 + Z1) * (R0 + Z2)) ≠ 0
  have h_two_ne : (2 : K) ≠ 0 := by
    have hDenF : 2 * ((c.R0 + c.Z1) * (c.R0 + c.Z2)) ≠ 0 := by
      rw [← p186a_bridged_t_nodal_denom_factor c.R0 c.Z1 c.Z2 hBouch]
      exact hDen
    exact p186a_left_ne_zero_of_mul hDenF
  -- Right T-arm Wheatstone balance: (2 * R0) * iRight = 0 -> iRight = 0
  have h_iright : st.iRight = 0 := by
    have h_2r0 : (2 * c.R0) * st.iRight = 0 := by
      have h_r : c.R0 * st.iRight + c.R0 * st.iRight = 0 := by
        calc c.R0 * st.iRight + c.R0 * st.iRight
          _ = (st.vMid - st.vOut) + c.R0 * st.iRight := by rw [st.ohm_right]
          _ = (c.Z2 * st.iShunt - (c.R0 * st.iRight + c.R0 * st.iBridge)) + c.R0 * st.iRight := by
            rw [st.ohm_shunt, h_vout_expr, NonOrderedField.left_distrib]
          _ = ((c.R0 * st.iBridge + (-(c.R0 * st.iBridge))) + (-(c.R0 * st.iRight))) +
              c.R0 * st.iRight := by
            rw [h_z2_eq, NonOrderedField.sub_eq_add_neg, p186a_neg_add,
                NonOrderedField.add_comm (-(c.R0 * st.iRight)) (-(c.R0 * st.iBridge)),
                ← NonOrderedField.add_assoc (c.R0 * st.iBridge)]
          _ = (-(c.R0 * st.iRight)) + c.R0 * st.iRight := by
            rw [p186a_add_neg, p186a_zero_add]
          _ = 0 := p186a_neg_add_c _
      calc (2 * c.R0) * st.iRight
        _ = 2 * (c.R0 * st.iRight) := NonOrderedField.mul_assoc 2 c.R0 st.iRight
        _ = c.R0 * st.iRight + c.R0 * st.iRight := p186a_two_mul _
        _ = 0 := h_r
    exact p186a_eq_zero_of_mul_eq_zero_left (NonOrderedField.mul_ne_zero h_two_ne hR0) h_2r0
  have h_vmid_eq_vout : st.vMid = st.vOut := by
    apply NonOrderedField.sub_eq_zero_iff.mp
    rw [st.ohm_right, h_iright, NonOrderedField.mul_zero]
  -- Exact one-shot transfer function: vOut = (R0 / (R0 + Z1)) * vIn
  have h_tf : st.vOut = (c.R0 / (c.R0 + c.Z1)) * st.vIn := by
    have h_vout_b : st.vOut = c.R0 * st.iBridge := by
      rw [h_vout_expr, h_iright, p186a_zero_add]
    have h_vin_b : st.vIn = (c.R0 + c.Z1) * st.iBridge := by
      calc st.vIn
        _ = (st.vIn - st.vOut) + st.vOut := (p186a_sub_add_cancel st.vIn st.vOut).symm
        _ = c.Z1 * st.iBridge + c.R0 * st.iBridge := by rw [st.ohm_bridge, h_vout_b]
        _ = c.R0 * st.iBridge + c.Z1 * st.iBridge := NonOrderedField.add_comm _ _
        _ = (c.R0 + c.Z1) * st.iBridge := (NonOrderedField.right_distrib _ _ _).symm
    apply NonOrderedField.eq_of_mul_left_cancel hZ1
    calc (c.R0 + c.Z1) * st.vOut
      _ = (c.R0 + c.Z1) * (c.R0 * st.iBridge) := by rw [h_vout_b]
      _ = c.R0 * ((c.R0 + c.Z1) * st.iBridge) := by
        rw [← NonOrderedField.mul_assoc, NonOrderedField.mul_comm (c.R0 + c.Z1) c.R0,
            NonOrderedField.mul_assoc]
      _ = c.R0 * st.vIn := by rw [← h_vin_b]
      _ = ((c.R0 + c.Z1) * (c.R0 / (c.R0 + c.Z1))) * st.vIn := by
        rw [NonOrderedField.mul_div_cancel_left c.R0 hZ1]
      _ = (c.R0 + c.Z1) * ((c.R0 / (c.R0 + c.Z1)) * st.vIn) :=
        NonOrderedField.mul_assoc _ _ _
  exact ⟨h_zin, h_iright, h_vmid_eq_vout, h_tf⟩

private theorem p186a_bridged_t_cascade_n {K : Type u} [NonOrderedField K]
    (R0 : K) (hR0 : R0 ≠ 0) :
    ∀ (N : Nat) (Z1s Z2s : Fin N → K),
      (∀ k : Fin N, R0 + Z1s k ≠ 0) →
      (∀ k : Fin N, m186a_bridgedTNodalDenom R0 (Z1s k) (Z2s k) ≠ 0) →
      (∀ k : Fin N, Z1s k * Z2s k = R0 * R0) →
      ∀ (vIn iIn vOut : K),
        m186a_bridgedTCascadeRel R0 N Z1s Z2s vIn iIn vOut →
        vIn = R0 * iIn ∧
        vOut = m186a_finProd N (fun k => R0 / (R0 + Z1s k)) * vIn := by
  intro N
  induction N with
  | zero =>
    intro _ _ _ _ _ vIn iIn vOut ⟨h_in, h_out⟩
    refine ⟨h_in, ?_⟩
    show vOut = 1 * vIn
    rw [p186a_one_mul, h_out]
  | succ n ih =>
    intro Z1s Z2s hZ1s hDens hBouchs vIn iIn vOut
      ⟨vPen, _iPen, stLast, hPreRel, hvPen, _hiPen, hvOut⟩
    have h_last := p186a_bridged_t_single_stage
      ⟨R0, Z1s (lastFin n), Z2s (lastFin n)⟩ stLast
      hR0 (hZ1s (lastFin n)) (hDens (lastFin n)) (hBouchs (lastFin n))
    have h_pre := ih
      (fun k => Z1s (castSuccFin k))
      (fun k => Z2s (castSuccFin k))
      (fun k => hZ1s (castSuccFin k))
      (fun k => hDens (castSuccFin k))
      (fun k => hBouchs (castSuccFin k))
      vIn iIn vPen hPreRel
    refine ⟨h_pre.1, ?_⟩
    show vOut = (m186a_finProd n (fun k => R0 / (R0 + Z1s (castSuccFin k))) *
                 (R0 / (R0 + Z1s (lastFin n)))) * vIn
    calc vOut
      _ = stLast.vOut := hvOut.symm
      _ = (R0 / (R0 + Z1s (lastFin n))) * vPen := by rw [h_last.2.2.2, hvPen]
      _ = (R0 / (R0 + Z1s (lastFin n))) *
          (m186a_finProd n (fun k => R0 / (R0 + Z1s (castSuccFin k))) * vIn) := by
        rw [h_pre.2]
      _ = ((R0 / (R0 + Z1s (lastFin n))) *
           m186a_finProd n (fun k => R0 / (R0 + Z1s (castSuccFin k)))) * vIn :=
        (NonOrderedField.mul_assoc _ _ _).symm
      _ = (m186a_finProd n (fun k => R0 / (R0 + Z1s (castSuccFin k))) *
           (R0 / (R0 + Z1s (lastFin n)))) * vIn := by
        rw [NonOrderedField.mul_comm (R0 / (R0 + Z1s (lastFin n))) _]

/-- **Theorem 186.3 (`m186_zobel_bridged_t_constant_resistance_oneshot_attenuator_and_filter`)**:
    For any **Bridged-T Constant-Resistance Stock Cell** `c : m186a_BridgedTStockCell K` over
    `[NonOrderedField K]` with characteristic stock resistance `c.R0 ≠ 0`, bridge impedance `c.Z1`,
    and shunt impedance `c.Z2` satisfying Boucherot duality `c.Z1 * c.Z2 = c.R0 * c.R0`
    (`c.R0 + c.Z1 ≠ 0` and nodal determinant `m186a_bridgedTNodalDenom c.R0 c.Z1 c.Z2 ≠ 0`):
    1. **Exact Nodal Determinant Factorization**:
       `m186a_bridgedTNodalDenom c.R0 c.Z1 c.Z2 = 2 * ((c.R0 + c.Z1) * (c.R0 + c.Z2))`,
    2. **Constant Input Resistance (`Z_in = R0`, Zero Reflection)**:
       Directly from the 5 branch Ohm laws and 3 nodal KCL equations when terminated in `c.R0`,
       `st.vIn = c.R0 * st.iIn` (and `st.vIn / st.iIn = c.R0` whenever `st.iIn ≠ 0`),
       with exact internal Wheatstone balance `st.iRight = 0` and `st.vMid = st.vOut`,
    3. **Exact One-Shot Voltage Transfer Ratio (`V_out / V_in = R0 / (R0 + Z1)`)**:
       `st.vOut = (c.R0 / (c.R0 + c.Z1)) * st.vIn` (and `st.vOut / st.vIn = c.R0 / (c.R0 + c.Z1)`
       whenever `st.vIn ≠ 0`),
    4. **Arbitrary `N`-Stage Zero-Loading Bridged-T Cascade Product Law**:
       Cascading `N` distinct Bridged-T stock cells `(Z1_k, Z2_k)` (`Z1_k * Z2_k = R0 * R0`)
       into a final `R0` termination preserves exact input impedance `R0` (`vIn = R0 * iIn`) and
       realizes total voltage transfer `vOut = (∏_{k < N} R0 / (R0 + Z1_k)) * vIn` in one shot! -/
theorem m186_zobel_bridged_t_constant_resistance_oneshot_attenuator_and_filter
    {K : Type u} [NonOrderedField K] :
    (∀ (c : m186a_BridgedTStockCell K),
      c.Z1 * c.Z2 = c.R0 * c.R0 →
      m186a_bridgedTNodalDenom c.R0 c.Z1 c.Z2 = 2 * ((c.R0 + c.Z1) * (c.R0 + c.Z2))) ∧
    (∀ (c : m186a_BridgedTStockCell K) (st : m186a_BridgedTTerminatedState c),
      c.R0 ≠ 0 → c.R0 + c.Z1 ≠ 0 →
      m186a_bridgedTNodalDenom c.R0 c.Z1 c.Z2 ≠ 0 →
      c.Z1 * c.Z2 = c.R0 * c.R0 →
      st.vIn = c.R0 * st.iIn ∧
      (st.iIn ≠ 0 → st.vIn / st.iIn = c.R0) ∧
      st.iRight = 0 ∧
      st.vMid = st.vOut ∧
      st.vOut = (c.R0 / (c.R0 + c.Z1)) * st.vIn ∧
      (st.vIn ≠ 0 → st.vOut / st.vIn = c.R0 / (c.R0 + c.Z1))) ∧
    (∀ (R0 : K), R0 ≠ 0 →
      ∀ (N : Nat) (Z1s Z2s : Fin N → K),
        (∀ k : Fin N, R0 + Z1s k ≠ 0) →
        (∀ k : Fin N, m186a_bridgedTNodalDenom R0 (Z1s k) (Z2s k) ≠ 0) →
        (∀ k : Fin N, Z1s k * Z2s k = R0 * R0) →
        ∀ (vIn iIn vOut : K),
          m186a_bridgedTCascadeRel R0 N Z1s Z2s vIn iIn vOut →
          vIn = R0 * iIn ∧
          vOut = m186a_finProd N (fun k => R0 / (R0 + Z1s k)) * vIn) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hB
    exact p186a_bridged_t_nodal_denom_factor c.R0 c.Z1 c.Z2 hB
  · intro c st hR0 hZ1 hDen hB
    have h := p186a_bridged_t_single_stage c st hR0 hZ1 hDen hB
    refine ⟨h.1, ?_, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
    · intro hi
      rw [h.1, NonOrderedField.mul_div_cancel_right c.R0 hi]
    · intro hv
      rw [h.2.2.2, NonOrderedField.mul_div_cancel_right _ hv]
  · intro R0 hR0
    exact p186a_bridged_t_cascade_n R0 hR0

/-! ### Part 4 (`T186.4`): Symmetric Lattice (X-Bridge) Constant-Impedance All-Pass Synthesis -/

/-- Symmetric Constant-Resistance Lattice (X-Bridge) 2-Port COTS Stock Cell over `[NonOrderedField K]`
    with series top/bottom arms `Za`, diagonal cross arms `Zb`, and characteristic impedance `R0`. -/
structure m186a_SymmetricLatticeStockCell (K : Type u) where
  R0 : K
  Za : K
  Zb : K

/-- Gauge-invariant 4-terminal (`v1p, v1m, v2p, v2m`) branch-Ohm and terminal-KCL state of a
    symmetric Lattice (X-bridge) cell `c` terminated at port 2 (`2+, 2-`) in load `c.R0`. -/
structure m186a_LatticeTerminatedState {K : Type u} [NonOrderedField K]
    (c : m186a_SymmetricLatticeStockCell K) where
  v1p : K
  v1m : K
  v2p : K
  v2m : K
  iIn : K
  iTop : K
  iBot : K
  iCross1 : K
  iCross2 : K
  iLoad : K
  ohm_top : v1p - v2p = c.Za * iTop
  ohm_bot : v1m - v2m = c.Za * iBot
  ohm_cross1 : v1p - v2m = c.Zb * iCross1
  ohm_cross2 : v1m - v2p = c.Zb * iCross2
  ohm_load : v2p - v2m = c.R0 * iLoad
  kcl_1p : iIn = iTop + iCross1
  kcl_1m : -iIn = iBot + iCross2
  kcl_2p : iTop + iCross2 = iLoad

private theorem p186a_lattice_constant_impedance_and_transfer {K : Type u} [NonOrderedField K]
    (c : m186a_SymmetricLatticeStockCell K)
    (st : m186a_LatticeTerminatedState c)
    (hZa : c.R0 + c.Za ≠ 0)
    (hBouch : c.Za * c.Zb = c.R0 * c.R0) :
    (st.v1p - st.v1m) = c.R0 * st.iIn ∧
    (st.v2p - st.v2m) = ((c.R0 - c.Za) / (c.R0 + c.Za)) * (st.v1p - st.v1m) := by
  -- Express iTop, iIn, iBot in terms of (iCross1, iCross2, iLoad)
  have h_itop : st.iTop = st.iLoad - st.iCross2 := by
    calc st.iTop
      _ = (st.iTop + st.iCross2) - st.iCross2 := (p186a_add_sub_cancel _ _).symm
      _ = st.iLoad - st.iCross2 := by rw [st.kcl_2p]
  have h_iin : st.iIn = (st.iLoad - st.iCross2) + st.iCross1 := by
    rw [st.kcl_1p, h_itop]
  have h_ibot : st.iBot = -(st.iLoad + st.iCross1) := by
    have h_sum0 : (st.iLoad + st.iCross1) + st.iBot = 0 := by
      calc (st.iLoad + st.iCross1) + st.iBot
        _ = ((st.iTop + st.iCross2) + st.iCross1) + st.iBot := by rw [← st.kcl_2p]
        _ = (st.iTop + st.iCross1) + (st.iBot + st.iCross2) := by
          rw [p186a_add_right_comm st.iTop st.iCross2 st.iCross1,
              NonOrderedField.add_assoc (st.iTop + st.iCross1) st.iCross2 st.iBot,
              NonOrderedField.add_comm st.iCross2 st.iBot]
        _ = st.iIn + (-st.iIn) := by rw [← st.kcl_1p, ← st.kcl_1m]
        _ = 0 := p186a_add_neg st.iIn
    exact NonOrderedField.eq_neg_of_add_eq_zero h_sum0
  -- Express differential input voltage vIn := v1p - v1m
  have h_vin : st.v1p - st.v1m = c.Zb * st.iCross1 + c.Za * (st.iLoad + st.iCross1) := by
    calc st.v1p - st.v1m
      _ = (st.v1p - st.v2m) + (st.v2m - st.v1m) := (p186a_sub_add_sub_cancel _ _ _).symm
      _ = (st.v1p - st.v2m) + (-(st.v1m - st.v2m)) := by
        have h_anti : -(st.v1m - st.v2m) = st.v2m - st.v1m := by
          rw [NonOrderedField.sub_eq_add_neg, p186a_neg_add, p186a_neg_neg,
              NonOrderedField.add_comm, ← NonOrderedField.sub_eq_add_neg]
        rw [h_anti]
      _ = c.Zb * st.iCross1 + (-(c.Za * (-(st.iLoad + st.iCross1)))) := by
        rw [st.ohm_cross1, st.ohm_bot, h_ibot]
      _ = c.Zb * st.iCross1 + c.Za * (st.iLoad + st.iCross1) := by
        rw [NonOrderedField.mul_neg, p186a_neg_neg]
  -- Loop syzygy g0 : Zb * iCross1 + Za * iCross2 = (R0 + Za) * iLoad
  have h_g0 : c.Zb * st.iCross1 + c.Za * st.iCross2 = (c.R0 + c.Za) * st.iLoad := by
    have h_v1p_v2p : st.v1p - st.v2p = c.Zb * st.iCross1 - c.R0 * st.iLoad := by
      calc st.v1p - st.v2p
        _ = (st.v1p - st.v2m) + (st.v2m - st.v2p) := (p186a_sub_add_sub_cancel _ _ _).symm
        _ = c.Zb * st.iCross1 - c.R0 * st.iLoad := by
          have h_anti : st.v2m - st.v2p = -(st.v2p - st.v2m) := by
            rw [NonOrderedField.sub_eq_add_neg st.v2p st.v2m, p186a_neg_add, p186a_neg_neg,
                NonOrderedField.add_comm, ← NonOrderedField.sub_eq_add_neg]
          rw [st.ohm_cross1, h_anti, st.ohm_load, ← NonOrderedField.sub_eq_add_neg]
    have h_eq : c.Zb * st.iCross1 - c.R0 * st.iLoad = c.Za * st.iLoad - c.Za * st.iCross2 := by
      rw [← h_v1p_v2p, st.ohm_top, h_itop, p186a_mul_sub]
    calc c.Zb * st.iCross1 + c.Za * st.iCross2
      _ = ((c.Zb * st.iCross1 - c.R0 * st.iLoad) + c.R0 * st.iLoad) + c.Za * st.iCross2 := by
        rw [p186a_sub_add_cancel]
      _ = ((c.Za * st.iLoad - c.Za * st.iCross2) + c.Za * st.iCross2) + c.R0 * st.iLoad := by
        rw [h_eq, p186a_add_right_comm]
      _ = c.Za * st.iLoad + c.R0 * st.iLoad := by rw [p186a_sub_add_cancel]
      _ = c.R0 * st.iLoad + c.Za * st.iLoad := NonOrderedField.add_comm _ _
      _ = (c.R0 + c.Za) * st.iLoad := (NonOrderedField.right_distrib _ _ _).symm
  -- Loop syzygy g3 : ((R0 + Za) * iLoad + Za * iCross1) + Zb * iCross2 = 0
  have h_g3 : ((c.R0 + c.Za) * st.iLoad + c.Za * st.iCross1) + c.Zb * st.iCross2 = 0 := by
    have h_v1m_v2p : st.v1m - st.v2p = -(c.Za * (st.iLoad + st.iCross1)) - c.R0 * st.iLoad := by
      calc st.v1m - st.v2p
        _ = (st.v1m - st.v2m) + (st.v2m - st.v2p) := (p186a_sub_add_sub_cancel _ _ _).symm
        _ = -(c.Za * (st.iLoad + st.iCross1)) - c.R0 * st.iLoad := by
          have h_anti : st.v2m - st.v2p = -(st.v2p - st.v2m) := by
            rw [NonOrderedField.sub_eq_add_neg st.v2p st.v2m, p186a_neg_add, p186a_neg_neg,
                NonOrderedField.add_comm, ← NonOrderedField.sub_eq_add_neg]
          rw [st.ohm_bot, h_ibot, NonOrderedField.mul_neg, h_anti, st.ohm_load,
              ← NonOrderedField.sub_eq_add_neg]
    have h_eq : c.Zb * st.iCross2 = -(c.Za * (st.iLoad + st.iCross1)) - c.R0 * st.iLoad :=
      st.ohm_cross2.symm.trans h_v1m_v2p
    calc ((c.R0 + c.Za) * st.iLoad + c.Za * st.iCross1) + c.Zb * st.iCross2
      _ = (c.R0 * st.iLoad + c.Za * (st.iLoad + st.iCross1)) +
          ((-(c.Za * (st.iLoad + st.iCross1))) + (-(c.R0 * st.iLoad))) := by
        rw [h_eq, NonOrderedField.right_distrib, NonOrderedField.left_distrib,
            NonOrderedField.add_assoc (c.R0 * st.iLoad) (c.Za * st.iLoad) (c.Za * st.iCross1),
            NonOrderedField.sub_eq_add_neg]
      _ = c.R0 * st.iLoad +
          ((c.Za * (st.iLoad + st.iCross1) + (-(c.Za * (st.iLoad + st.iCross1)))) +
           (-(c.R0 * st.iLoad))) := by
        rw [NonOrderedField.add_assoc (c.R0 * st.iLoad),
            ← NonOrderedField.add_assoc (c.Za * (st.iLoad + st.iCross1))]
      _ = 0 := by
        rw [p186a_add_neg, p186a_zero_add, p186a_add_neg]
  -- Part (a): (R0 + Za) * (v1p - v1m) = (R0 + Za) * (R0 * iIn) -> v1p - v1m = R0 * iIn
  have h_zin : st.v1p - st.v1m = c.R0 * st.iIn := by
    apply NonOrderedField.eq_of_mul_left_cancel hZa
    have h_rhs_iIn :
        (c.R0 + c.Za) * (c.R0 * st.iIn) =
        c.R0 * ((c.R0 + c.Za) * st.iLoad) +
        (c.R0 + c.Za) * (c.R0 * st.iCross1 - c.R0 * st.iCross2) := by
      calc (c.R0 + c.Za) * (c.R0 * st.iIn)
        _ = (c.R0 + c.Za) * (c.R0 * st.iLoad + (c.R0 * st.iCross1 - c.R0 * st.iCross2)) := by
          rw [h_iin, NonOrderedField.left_distrib, p186a_mul_sub,
              NonOrderedField.sub_eq_add_neg (c.R0 * st.iLoad) (c.R0 * st.iCross2),
              NonOrderedField.add_assoc (c.R0 * st.iLoad),
              NonOrderedField.add_comm (-(c.R0 * st.iCross2)) (c.R0 * st.iCross1),
              ← NonOrderedField.sub_eq_add_neg]
        _ = c.R0 * ((c.R0 + c.Za) * st.iLoad) +
            (c.R0 + c.Za) * (c.R0 * st.iCross1 - c.R0 * st.iCross2) := by
          rw [NonOrderedField.left_distrib,
              ← NonOrderedField.mul_assoc (c.R0 + c.Za) c.R0 st.iLoad,
              NonOrderedField.mul_comm (c.R0 + c.Za) c.R0,
              NonOrderedField.mul_assoc c.R0 (c.R0 + c.Za) st.iLoad]
    have h_za_g3 : c.Za * ((c.R0 + c.Za) * st.iLoad) =
        -(c.Za * (c.Za * st.iCross1) + (c.R0 * c.R0) * st.iCross2) := by
      apply NonOrderedField.eq_neg_of_add_eq_zero
      have h0 : c.Za * (((c.R0 + c.Za) * st.iLoad + c.Za * st.iCross1) + c.Zb * st.iCross2) = 0 := by
        rw [h_g3, NonOrderedField.mul_zero]
      calc (c.Za * (c.Za * st.iCross1) + (c.R0 * c.R0) * st.iCross2) +
             c.Za * ((c.R0 + c.Za) * st.iLoad)
        _ = c.Za * ((c.R0 + c.Za) * st.iLoad) +
            (c.Za * (c.Za * st.iCross1) + (c.Za * c.Zb) * st.iCross2) := by
          rw [NonOrderedField.add_comm, ← hBouch]
        _ = c.Za * (((c.R0 + c.Za) * st.iLoad + c.Za * st.iCross1) + c.Zb * st.iCross2) := by
          rw [NonOrderedField.mul_assoc c.Za c.Zb st.iCross2,
              ← NonOrderedField.left_distrib c.Za (c.Za * st.iCross1) (c.Zb * st.iCross2),
              ← NonOrderedField.left_distrib c.Za ((c.R0 + c.Za) * st.iLoad),
              NonOrderedField.add_assoc]
        _ = 0 := h0
    have h_vin_split :
        st.v1p - st.v1m = c.Za * st.iLoad + (c.Zb * st.iCross1 + c.Za * st.iCross1) := by
      calc st.v1p - st.v1m
        _ = c.Zb * st.iCross1 + (c.Za * st.iLoad + c.Za * st.iCross1) := by
          rw [h_vin, NonOrderedField.left_distrib c.Za st.iLoad st.iCross1]
        _ = c.Za * st.iLoad + (c.Zb * st.iCross1 + c.Za * st.iCross1) := by
          rw [← NonOrderedField.add_assoc,
              NonOrderedField.add_comm (c.Zb * st.iCross1) (c.Za * st.iLoad),
              NonOrderedField.add_assoc]
    calc (c.R0 + c.Za) * (st.v1p - st.v1m)
      _ = (c.R0 + c.Za) * (c.Za * st.iLoad + (c.Zb * st.iCross1 + c.Za * st.iCross1)) := by
        rw [h_vin_split]
      _ = c.Za * ((c.R0 + c.Za) * st.iLoad) +
          ((c.R0 * (c.Zb * st.iCross1) + c.R0 * (c.Za * st.iCross1)) +
           ((c.R0 * c.R0) * st.iCross1 + c.Za * (c.Za * st.iCross1))) := by
        rw [NonOrderedField.left_distrib (c.R0 + c.Za) (c.Za * st.iLoad),
            ← NonOrderedField.mul_assoc (c.R0 + c.Za) c.Za st.iLoad,
            NonOrderedField.mul_comm (c.R0 + c.Za) c.Za,
            NonOrderedField.mul_assoc c.Za (c.R0 + c.Za) st.iLoad,
            NonOrderedField.right_distrib c.R0 c.Za (c.Zb * st.iCross1 + c.Za * st.iCross1),
            NonOrderedField.left_distrib c.R0 (c.Zb * st.iCross1) (c.Za * st.iCross1),
            NonOrderedField.left_distrib c.Za (c.Zb * st.iCross1) (c.Za * st.iCross1),
            ← NonOrderedField.mul_assoc c.Za c.Zb st.iCross1, hBouch]
      _ = (-(c.Za * (c.Za * st.iCross1)) + (-((c.R0 * c.R0) * st.iCross2))) +
          ((c.R0 * (c.Zb * st.iCross1) + ((c.R0 * c.R0) * st.iCross1 + c.R0 * (c.Za * st.iCross1))) +
           c.Za * (c.Za * st.iCross1)) := by
        rw [h_za_g3, p186a_neg_add,
            NonOrderedField.add_assoc (c.R0 * (c.Zb * st.iCross1)) (c.R0 * (c.Za * st.iCross1)),
            ← NonOrderedField.add_assoc (c.R0 * (c.Za * st.iCross1)) ((c.R0 * c.R0) * st.iCross1),
            NonOrderedField.add_comm (c.R0 * (c.Za * st.iCross1)) ((c.R0 * c.R0) * st.iCross1),
            ← NonOrderedField.add_assoc (c.R0 * (c.Zb * st.iCross1))]
      _ = (-((c.R0 * c.R0) * st.iCross2)) +
          (c.R0 * (c.Zb * st.iCross1) + ((c.R0 * c.R0) * st.iCross1 + c.R0 * (c.Za * st.iCross1))) := by
        rw [NonOrderedField.add_comm (-(c.Za * (c.Za * st.iCross1))) (-((c.R0 * c.R0) * st.iCross2)),
            NonOrderedField.add_assoc (-((c.R0 * c.R0) * st.iCross2)),
            NonOrderedField.add_comm
              (c.R0 * (c.Zb * st.iCross1) + ((c.R0 * c.R0) * st.iCross1 + c.R0 * (c.Za * st.iCross1)))
              (c.Za * (c.Za * st.iCross1)),
            ← NonOrderedField.add_assoc (-(c.Za * (c.Za * st.iCross1))) (c.Za * (c.Za * st.iCross1)),
            p186a_neg_add_c, p186a_zero_add]
      _ = (c.R0 * (c.Zb * st.iCross1) + c.R0 * (c.Za * st.iCross2)) +
          (((c.R0 * c.R0) * st.iCross1 + c.R0 * (c.Za * st.iCross1)) -
           ((c.R0 * c.R0) * st.iCross2 + c.R0 * (c.Za * st.iCross2))) :=
        p186a_insert_cancel_mid
          ((c.R0 * c.R0) * st.iCross2)
          (c.R0 * (c.Zb * st.iCross1))
          ((c.R0 * c.R0) * st.iCross1 + c.R0 * (c.Za * st.iCross1))
          (c.R0 * (c.Za * st.iCross2))
      _ = c.R0 * ((c.R0 + c.Za) * st.iLoad) +
          (c.R0 + c.Za) * (c.R0 * st.iCross1 - c.R0 * st.iCross2) := by
        rw [← NonOrderedField.left_distrib c.R0 (c.Zb * st.iCross1) (c.Za * st.iCross2), h_g0,
            NonOrderedField.mul_assoc c.R0 c.R0 st.iCross1,
            NonOrderedField.mul_comm c.Za st.iCross1,
            ← NonOrderedField.mul_assoc c.R0 st.iCross1 c.Za,
            NonOrderedField.mul_comm (c.R0 * st.iCross1) c.Za,
            ← NonOrderedField.right_distrib c.R0 c.Za (c.R0 * st.iCross1),
            NonOrderedField.mul_assoc c.R0 c.R0 st.iCross2,
            NonOrderedField.mul_comm c.Za st.iCross2,
            ← NonOrderedField.mul_assoc c.R0 st.iCross2 c.Za,
            NonOrderedField.mul_comm (c.R0 * st.iCross2) c.Za,
            ← NonOrderedField.right_distrib c.R0 c.Za (c.R0 * st.iCross2),
            ← p186a_mul_sub (c.R0 + c.Za)]
      _ = (c.R0 + c.Za) * (c.R0 * st.iIn) := h_rhs_iIn.symm
  -- Part (b): (R0 + Za) * ((R0 + Za) * vOut) = (R0 + Za) * ((R0 - Za) * vIn)
  have h_tf : st.v2p - st.v2m = ((c.R0 - c.Za) / (c.R0 + c.Za)) * (st.v1p - st.v1m) := by
    apply NonOrderedField.eq_of_mul_left_cancel hZa
    have h_mul_eq : (c.R0 + c.Za) * (st.v2p - st.v2m) = (c.R0 - c.Za) * (st.v1p - st.v1m) := by
      apply NonOrderedField.eq_of_mul_left_cancel hZa
      have h_r02_load : (c.R0 * c.R0) * ((c.R0 + c.Za) * st.iLoad) =
          (c.R0 * c.R0) * (c.Zb * st.iCross1) + ((c.R0 * c.R0) * c.Za) * st.iCross2 := by
        rw [← h_g0, NonOrderedField.left_distrib,
            NonOrderedField.mul_assoc (c.R0 * c.R0) c.Za st.iCross2]
      have h_za2_load : (c.Za * c.Za) * ((c.R0 + c.Za) * st.iLoad) =
          -(((c.Za * c.Za) * c.Za) * st.iCross1 + ((c.R0 * c.R0) * c.Za) * st.iCross2) := by
        apply NonOrderedField.eq_neg_of_add_eq_zero
        have h0 : (c.Za * c.Za) *
            (((c.R0 + c.Za) * st.iLoad + c.Za * st.iCross1) + c.Zb * st.iCross2) = 0 := by
          rw [h_g3, NonOrderedField.mul_zero]
        have h_zb_term : (c.Za * c.Za) * (c.Zb * st.iCross2) =
            ((c.R0 * c.R0) * c.Za) * st.iCross2 := by
          calc (c.Za * c.Za) * (c.Zb * st.iCross2)
            _ = (c.Za * (c.Za * c.Zb)) * st.iCross2 := by
              rw [NonOrderedField.mul_assoc c.Za c.Za (c.Zb * st.iCross2),
                  ← NonOrderedField.mul_assoc c.Za c.Zb st.iCross2,
                  ← NonOrderedField.mul_assoc c.Za (c.Za * c.Zb) st.iCross2]
            _ = ((c.R0 * c.R0) * c.Za) * st.iCross2 := by
              rw [hBouch, NonOrderedField.mul_comm c.Za (c.R0 * c.R0)]
        calc (((c.Za * c.Za) * c.Za) * st.iCross1 + ((c.R0 * c.R0) * c.Za) * st.iCross2) +
               (c.Za * c.Za) * ((c.R0 + c.Za) * st.iLoad)
          _ = (c.Za * c.Za) * ((c.R0 + c.Za) * st.iLoad) +
              ((c.Za * c.Za) * (c.Za * st.iCross1) + (c.Za * c.Za) * (c.Zb * st.iCross2)) := by
            rw [NonOrderedField.add_comm, ← h_zb_term,
                NonOrderedField.mul_assoc (c.Za * c.Za) c.Za st.iCross1]
          _ = (c.Za * c.Za) *
              (((c.R0 + c.Za) * st.iLoad + c.Za * st.iCross1) + c.Zb * st.iCross2) := by
            rw [← NonOrderedField.left_distrib (c.Za * c.Za) (c.Za * st.iCross1),
                ← NonOrderedField.left_distrib (c.Za * c.Za) ((c.R0 + c.Za) * st.iLoad),
                NonOrderedField.add_assoc]
          _ = 0 := h0
      have h_sum_r02_za2 :
          (c.R0 * c.R0 + c.Za * c.Za) * ((c.R0 + c.Za) * st.iLoad) =
          (c.R0 * c.R0) * (c.Zb * st.iCross1) - ((c.Za * c.Za) * c.Za) * st.iCross1 := by
        calc (c.R0 * c.R0 + c.Za * c.Za) * ((c.R0 + c.Za) * st.iLoad)
          _ = (c.R0 * c.R0) * ((c.R0 + c.Za) * st.iLoad) +
              (c.Za * c.Za) * ((c.R0 + c.Za) * st.iLoad) :=
            NonOrderedField.right_distrib _ _ _
          _ = ((c.R0 * c.R0) * (c.Zb * st.iCross1) + ((c.R0 * c.R0) * c.Za) * st.iCross2) +
              ((-(((c.R0 * c.R0) * c.Za) * st.iCross2)) + (-(((c.Za * c.Za) * c.Za) * st.iCross1))) := by
            rw [h_r02_load, h_za2_load, p186a_neg_add,
                NonOrderedField.add_comm
                  (-(((c.Za * c.Za) * c.Za) * st.iCross1))
                  (-(((c.R0 * c.R0) * c.Za) * st.iCross2))]
          _ = (c.R0 * c.R0) * (c.Zb * st.iCross1) - ((c.Za * c.Za) * c.Za) * st.iCross1 := by
            rw [NonOrderedField.add_assoc ((c.R0 * c.R0) * (c.Zb * st.iCross1)),
                ← NonOrderedField.add_assoc (((c.R0 * c.R0) * c.Za) * st.iCross2),
                p186a_add_neg, p186a_zero_add, ← NonOrderedField.sub_eq_add_neg]
      have h_diff_sq : (c.R0 + c.Za) * (c.R0 - c.Za) = c.R0 * c.R0 - c.Za * c.Za := by
        calc (c.R0 + c.Za) * (c.R0 - c.Za)
          _ = c.R0 * (c.R0 - c.Za) + c.Za * (c.R0 - c.Za) :=
            NonOrderedField.right_distrib _ _ _
          _ = (c.R0 * c.R0 + (-(c.R0 * c.Za))) + (c.R0 * c.Za + (-(c.Za * c.Za))) := by
            rw [p186a_mul_sub, p186a_mul_sub, NonOrderedField.mul_comm c.Za c.R0,
                NonOrderedField.sub_eq_add_neg, NonOrderedField.sub_eq_add_neg]
          _ = c.R0 * c.R0 - c.Za * c.Za := by
            rw [NonOrderedField.add_assoc (c.R0 * c.R0),
                ← NonOrderedField.add_assoc (-(c.R0 * c.Za)),
                p186a_neg_add_c, p186a_zero_add, ← NonOrderedField.sub_eq_add_neg]
      have h_vin_fact : st.v1p - st.v1m = c.Za * st.iLoad + (c.Za + c.Zb) * st.iCross1 := by
        calc st.v1p - st.v1m
          _ = c.Zb * st.iCross1 + (c.Za * st.iLoad + c.Za * st.iCross1) := by
            rw [h_vin, NonOrderedField.left_distrib]
          _ = c.Za * st.iLoad + (c.Za + c.Zb) * st.iCross1 := by
            rw [NonOrderedField.add_comm (c.Za * st.iLoad) (c.Za * st.iCross1),
                ← NonOrderedField.add_assoc, NonOrderedField.add_comm (c.Zb * st.iCross1),
                ← NonOrderedField.right_distrib,
                NonOrderedField.add_comm ((c.Za + c.Zb) * st.iCross1)]
      have h_za2_zb_ic1 : (c.Za * c.Za) * (c.Zb * st.iCross1) =
          (c.R0 * c.R0) * (c.Za * st.iCross1) := by
        calc (c.Za * c.Za) * (c.Zb * st.iCross1)
          _ = (c.Za * (c.Za * c.Zb)) * st.iCross1 := by
            rw [NonOrderedField.mul_assoc c.Za c.Za (c.Zb * st.iCross1),
                ← NonOrderedField.mul_assoc c.Za c.Zb st.iCross1,
                ← NonOrderedField.mul_assoc c.Za (c.Za * c.Zb) st.iCross1]
          _ = ((c.R0 * c.R0) * c.Za) * st.iCross1 := by
            rw [hBouch, NonOrderedField.mul_comm c.Za (c.R0 * c.R0)]
          _ = (c.R0 * c.R0) * (c.Za * st.iCross1) := NonOrderedField.mul_assoc _ _ _
      have h_rhs_expand :
          (c.R0 + c.Za) * ((c.R0 - c.Za) * (st.v1p - st.v1m)) =
          ((c.R0 * c.R0) * (c.Za * st.iLoad) - (c.Za * c.Za) * (c.Za * st.iLoad)) +
          (((c.R0 * c.R0) * (c.Za * st.iCross1) + (c.R0 * c.R0) * (c.Zb * st.iCross1)) -
           (((c.Za * c.Za) * c.Za) * st.iCross1 + (c.R0 * c.R0) * (c.Za * st.iCross1))) := by
        calc (c.R0 + c.Za) * ((c.R0 - c.Za) * (st.v1p - st.v1m))
          _ = (c.R0 * c.R0 - c.Za * c.Za) * (c.Za * st.iLoad + (c.Za + c.Zb) * st.iCross1) := by
            rw [← NonOrderedField.mul_assoc, h_diff_sq, h_vin_fact]
          _ = (c.R0 * c.R0 - c.Za * c.Za) * (c.Za * st.iLoad) +
              (c.R0 * c.R0 - c.Za * c.Za) * ((c.Za + c.Zb) * st.iCross1) :=
            NonOrderedField.left_distrib _ _ _
          _ = ((c.R0 * c.R0) * (c.Za * st.iLoad) - (c.Za * c.Za) * (c.Za * st.iLoad)) +
              (((c.R0 * c.R0) * (c.Za * st.iCross1) + (c.R0 * c.R0) * (c.Zb * st.iCross1)) -
               (((c.Za * c.Za) * c.Za) * st.iCross1 + (c.R0 * c.R0) * (c.Za * st.iCross1))) := by
            rw [p186a_sub_mul, p186a_sub_mul,
                NonOrderedField.right_distrib c.Za c.Zb st.iCross1,
                NonOrderedField.left_distrib (c.R0 * c.R0),
                NonOrderedField.left_distrib (c.Za * c.Za),
                ← NonOrderedField.mul_assoc (c.Za * c.Za) c.Za st.iCross1,
                h_za2_zb_ic1]
      have h_cancel_cross :
          ((c.R0 * c.R0) * (c.Za * st.iCross1) + (c.R0 * c.R0) * (c.Zb * st.iCross1)) -
          (((c.Za * c.Za) * c.Za) * st.iCross1 + (c.R0 * c.R0) * (c.Za * st.iCross1)) =
          (c.R0 * c.R0) * (c.Zb * st.iCross1) - ((c.Za * c.Za) * c.Za) * st.iCross1 := by
        calc ((c.R0 * c.R0) * (c.Za * st.iCross1) + (c.R0 * c.R0) * (c.Zb * st.iCross1)) -
               (((c.Za * c.Za) * c.Za) * st.iCross1 + (c.R0 * c.R0) * (c.Za * st.iCross1))
          _ = ((c.R0 * c.R0) * (c.Zb * st.iCross1) + (c.R0 * c.R0) * (c.Za * st.iCross1)) +
              ((-((c.R0 * c.R0) * (c.Za * st.iCross1))) + (-(((c.Za * c.Za) * c.Za) * st.iCross1))) := by
            rw [NonOrderedField.add_comm ((c.R0 * c.R0) * (c.Za * st.iCross1)),
                NonOrderedField.sub_eq_add_neg, p186a_neg_add,
                NonOrderedField.add_comm (-(((c.Za * c.Za) * c.Za) * st.iCross1))]
          _ = (c.R0 * c.R0) * (c.Zb * st.iCross1) - ((c.Za * c.Za) * c.Za) * st.iCross1 := by
            rw [NonOrderedField.add_assoc ((c.R0 * c.R0) * (c.Zb * st.iCross1)),
                ← NonOrderedField.add_assoc ((c.R0 * c.R0) * (c.Za * st.iCross1)),
                p186a_add_neg, p186a_zero_add, ← NonOrderedField.sub_eq_add_neg]
      have h_lhs_assoc :
          (c.R0 + c.Za) * ((c.R0 + c.Za) * (st.v2p - st.v2m)) =
          ((c.R0 + c.Za) * c.R0) * ((c.R0 + c.Za) * st.iLoad) := by
        rw [st.ohm_load]
        calc (c.R0 + c.Za) * ((c.R0 + c.Za) * (c.R0 * st.iLoad))
          _ = (c.R0 + c.Za) * (((c.R0 + c.Za) * c.R0) * st.iLoad) := by
            rw [← NonOrderedField.mul_assoc (c.R0 + c.Za) c.R0 st.iLoad]
          _ = (c.R0 + c.Za) * ((c.R0 * (c.R0 + c.Za)) * st.iLoad) := by
            rw [NonOrderedField.mul_comm (c.R0 + c.Za) c.R0]
          _ = (c.R0 + c.Za) * (c.R0 * ((c.R0 + c.Za) * st.iLoad)) := by
            rw [NonOrderedField.mul_assoc c.R0 (c.R0 + c.Za) st.iLoad]
          _ = ((c.R0 + c.Za) * c.R0) * ((c.R0 + c.Za) * st.iLoad) :=
            (NonOrderedField.mul_assoc _ _ _).symm
      calc (c.R0 + c.Za) * ((c.R0 + c.Za) * (st.v2p - st.v2m))
        _ = ((c.R0 + c.Za) * c.R0) * ((c.R0 + c.Za) * st.iLoad) := h_lhs_assoc
        _ = (c.R0 * c.R0) * ((c.R0 + c.Za) * st.iLoad) +
            (c.Za * c.R0) * ((c.R0 + c.Za) * st.iLoad) := by
          rw [NonOrderedField.right_distrib c.R0 c.Za c.R0, NonOrderedField.right_distrib]
        _ = ((c.R0 * c.R0) * (c.Za * st.iLoad) - (c.Za * c.Za) * (c.Za * st.iLoad)) +
            (c.R0 * c.R0 + c.Za * c.Za) * ((c.R0 + c.Za) * st.iLoad) := by
          rw [NonOrderedField.right_distrib (c.R0 * c.R0) (c.Za * c.Za),
              NonOrderedField.right_distrib c.R0 c.Za st.iLoad,
              NonOrderedField.left_distrib (c.R0 * c.R0) (c.R0 * st.iLoad) (c.Za * st.iLoad),
              NonOrderedField.left_distrib (c.Za * c.Za) (c.R0 * st.iLoad) (c.Za * st.iLoad),
              NonOrderedField.left_distrib (c.Za * c.R0) (c.R0 * st.iLoad) (c.Za * st.iLoad)]
          have h_zr1 : (c.Za * c.R0) * (c.R0 * st.iLoad) = (c.R0 * c.R0) * (c.Za * st.iLoad) := by
            rw [NonOrderedField.mul_comm c.Za c.R0]
            exact NonOrderedField.mul_mul_mul_comm c.R0 c.Za c.R0 st.iLoad
          have h_zr2 : (c.Za * c.R0) * (c.Za * st.iLoad) = (c.Za * c.Za) * (c.R0 * st.iLoad) :=
            NonOrderedField.mul_mul_mul_comm c.Za c.R0 c.Za st.iLoad
          rw [h_zr1, h_zr2, NonOrderedField.sub_eq_add_neg]
          calc ((c.R0 * c.R0) * (c.R0 * st.iLoad) + (c.R0 * c.R0) * (c.Za * st.iLoad)) +
                 ((c.R0 * c.R0) * (c.Za * st.iLoad) + (c.Za * c.Za) * (c.R0 * st.iLoad))
            _ = (c.R0 * c.R0) * (c.Za * st.iLoad) +
                (((c.R0 * c.R0) * (c.R0 * st.iLoad) + (c.R0 * c.R0) * (c.Za * st.iLoad)) +
                 (c.Za * c.Za) * (c.R0 * st.iLoad)) := by
              rw [← NonOrderedField.add_assoc,
                  NonOrderedField.add_comm
                    ((c.R0 * c.R0) * (c.R0 * st.iLoad) + (c.R0 * c.R0) * (c.Za * st.iLoad))
                    ((c.R0 * c.R0) * (c.Za * st.iLoad)),
                  NonOrderedField.add_assoc ((c.R0 * c.R0) * (c.Za * st.iLoad))]
            _ = (c.R0 * c.R0) * (c.Za * st.iLoad) +
                (0 + (((c.R0 * c.R0) * (c.R0 * st.iLoad) + (c.R0 * c.R0) * (c.Za * st.iLoad)) +
                      (c.Za * c.Za) * (c.R0 * st.iLoad))) := by
              rw [p186a_zero_add]
            _ = ((c.R0 * c.R0) * (c.Za * st.iLoad) + (-((c.Za * c.Za) * (c.Za * st.iLoad)))) +
                (((c.R0 * c.R0) * (c.R0 * st.iLoad) + (c.R0 * c.R0) * (c.Za * st.iLoad)) +
                 ((c.Za * c.Za) * (c.R0 * st.iLoad) + (c.Za * c.Za) * (c.Za * st.iLoad))) := by
              rw [← p186a_neg_add_c ((c.Za * c.Za) * (c.Za * st.iLoad)),
                  NonOrderedField.add_assoc (-((c.Za * c.Za) * (c.Za * st.iLoad))),
                  ← NonOrderedField.add_assoc ((c.R0 * c.R0) * (c.Za * st.iLoad)),
                  NonOrderedField.add_comm ((c.Za * c.Za) * (c.Za * st.iLoad)),
                  NonOrderedField.add_assoc
                    ((c.R0 * c.R0) * (c.R0 * st.iLoad) + (c.R0 * c.R0) * (c.Za * st.iLoad))]
        _ = (c.R0 + c.Za) * ((c.R0 - c.Za) * (st.v1p - st.v1m)) := by
          rw [h_sum_r02_za2, h_rhs_expand, h_cancel_cross]
    calc (c.R0 + c.Za) * (st.v2p - st.v2m)
      _ = (c.R0 - c.Za) * (st.v1p - st.v1m) := h_mul_eq
      _ = ((c.R0 + c.Za) * ((c.R0 - c.Za) / (c.R0 + c.Za))) * (st.v1p - st.v1m) := by
        rw [NonOrderedField.mul_div_cancel_left (c.R0 - c.Za) hZa]
      _ = (c.R0 + c.Za) * (((c.R0 - c.Za) / (c.R0 + c.Za)) * (st.v1p - st.v1m)) :=
        NonOrderedField.mul_assoc _ _ _
  exact ⟨h_zin, h_tf⟩

private theorem p186a_complex_mul_conj_eq_ofReal_normSq {F : Type u} [OrderedField F]
    (w : ComplexExt F) :
    w * ComplexExt.conj w = ComplexExt.ofReal (ComplexExt.normSq w) := by
  apply ComplexExt.ext
  · show w.re * w.re - w.im * (-w.im) = sq w.re + sq w.im
    rw [mul_neg, sub_eq_add_neg, neg_neg]
    rfl
  · show w.re * (-w.im) + w.im * w.re = 0
    rw [mul_neg, mul_comm w.im w.re, neg_add_cancel]

private theorem p186a_complex_normSq_mul {F : Type u} [OrderedField F]
    (u v : ComplexExt F) :
    ComplexExt.normSq (u * v) = ComplexExt.normSq u * ComplexExt.normSq v := by
  have h_eq : ComplexExt.ofReal (ComplexExt.normSq (u * v)) =
      ComplexExt.ofReal (ComplexExt.normSq u * ComplexExt.normSq v) := by
    calc ComplexExt.ofReal (ComplexExt.normSq (u * v))
      _ = (u * v) * ComplexExt.conj (u * v) :=
        (p186a_complex_mul_conj_eq_ofReal_normSq (u * v)).symm
      _ = (u * v) * (ComplexExt.conj u * ComplexExt.conj v) := by
        rw [ComplexExt.conj_mul]
      _ = (u * ComplexExt.conj u) * (v * ComplexExt.conj v) :=
        NonOrderedField.mul_mul_mul_comm u v (ComplexExt.conj u) (ComplexExt.conj v)
      _ = ComplexExt.ofReal (ComplexExt.normSq u) * ComplexExt.ofReal (ComplexExt.normSq v) := by
        rw [p186a_complex_mul_conj_eq_ofReal_normSq u,
            p186a_complex_mul_conj_eq_ofReal_normSq v]
      _ = ComplexExt.ofReal (ComplexExt.normSq u * ComplexExt.normSq v) :=
        (ComplexExt.ofReal_mul _ _).symm
  exact congrArg ComplexExt.re h_eq

private theorem p186a_complex_allpass_unit_normSq {F : Type u} [OrderedField F]
    (R0 X : F) (hR0 : (0 : F) < R0) :
    let Za := ComplexExt.I * ComplexExt.ofReal X
    ComplexExt.ofReal R0 + Za ≠ ComplexExt.zero ∧
    ComplexExt.normSq ((ComplexExt.ofReal R0 - Za) / (ComplexExt.ofReal R0 + Za)) = 1 := by
  intro Za
  have hR0_ne : R0 ≠ 0 := ne_of_gt hR0
  have hZa_eq : Za = ⟨0, X⟩ := by
    apply ComplexExt.ext
    · show (0 : F) * X - (1 : F) * 0 = 0
      rw [zero_mul, mul_zero, sub_self]
    · show (0 : F) * 0 + (1 : F) * X = X
      rw [zero_mul, one_mul, zero_add]
  have h_num : ComplexExt.ofReal R0 - Za = ⟨R0, -X⟩ := by
    rw [hZa_eq]
    apply ComplexExt.ext
    · show R0 - 0 = R0
      exact sub_zero R0
    · show (0 : F) - X = -X
      rw [sub_eq_add_neg, zero_add]
  have h_den : ComplexExt.ofReal R0 + Za = ⟨R0, X⟩ := by
    rw [hZa_eq]
    apply ComplexExt.ext
    · show R0 + 0 = R0
      exact add_zero R0
    · show (0 : F) + X = X
      exact zero_add X
  have h_den_ne : ComplexExt.ofReal R0 + Za ≠ ComplexExt.zero := by
    intro h0
    have hre : (ComplexExt.ofReal R0 + Za).re = (0 : F) := congrArg ComplexExt.re h0
    rw [h_den] at hre
    exact hR0_ne hre
  refine ⟨h_den_ne, ?_⟩
  have h_norm_den_pos : (0 : F) < ComplexExt.normSq (ComplexExt.ofReal R0 + Za) := by
    rw [h_den]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hR0_ne) (sq_nonneg X)
  have h_norm_den_ne : ComplexExt.normSq (ComplexExt.ofReal R0 + Za) ≠ 0 :=
    ne_of_gt h_norm_den_pos
  have h_norm_eq :
      ComplexExt.normSq (ComplexExt.ofReal R0 - Za) =
      ComplexExt.normSq (ComplexExt.ofReal R0 + Za) := by
    rw [h_num, h_den]
    show sq R0 + ((-X) * (-X)) = sq R0 + (X * X)
    rw [neg_mul_neg]
  let q := (ComplexExt.ofReal R0 - Za) / (ComplexExt.ofReal R0 + Za)
  have h_mul_q : (ComplexExt.ofReal R0 + Za) * q = ComplexExt.ofReal R0 - Za :=
    NonOrderedField.mul_div_cancel_left (ComplexExt.ofReal R0 - Za) h_den_ne
  apply NonOrderedField.eq_of_mul_left_cancel h_norm_den_ne
  calc ComplexExt.normSq (ComplexExt.ofReal R0 + Za) * ComplexExt.normSq q
    _ = ComplexExt.normSq ((ComplexExt.ofReal R0 + Za) * q) :=
      (p186a_complex_normSq_mul _ _).symm
    _ = ComplexExt.normSq (ComplexExt.ofReal R0 - Za) := by rw [h_mul_q]
    _ = ComplexExt.normSq (ComplexExt.ofReal R0 + Za) := h_norm_eq
    _ = ComplexExt.normSq (ComplexExt.ofReal R0 + Za) * 1 := (mul_one _).symm

/-- **Theorem 186.4 (`m186_symmetric_lattice_bartlett_constant_impedance_allpass_synthesis`)**:
    For any symmetric constant-resistance Lattice (X-bridge) 2-port cell
    `c : m186a_SymmetricLatticeStockCell K` over `[NonOrderedField K]` with series arms `c.Za`
    and cross arms `c.Zb` satisfying `c.Za * c.Zb = c.R0 * c.R0` (`c.R0 + c.Za ≠ 0`), when
    terminated in load `c.R0`:
    1. **Exact Constant Input Impedance (`Z_in = R0`)**:
       `(st.v1p - st.v1m) = c.R0 * st.iIn` (and `(st.v1p - st.v1m) / st.iIn = c.R0` when `st.iIn ≠ 0`),
    2. **Exact One-Shot Lattice Transfer Function (`(R0 - Za) / (R0 + Za)`)**:
       `(st.v2p - st.v2m) = ((c.R0 - c.Za) / (c.R0 + c.Za)) * (st.v1p - st.v1m)`
       (and `(st.v2p - st.v2m) / (st.v1p - st.v1m) = (c.R0 - c.Za) / (c.R0 + c.Za)` when `st.v1p - st.v1m ≠ 0`),
    3. **Exact Unit-Magnitude All-Pass Phase Equalizer over `ComplexExt F`**:
       Over any `[OrderedField F]` with `0 < R0` and pure reactive stock arm
       `Za = ComplexExt.I * ComplexExt.ofReal X`, `ComplexExt.ofReal R0 + Za ≠ ComplexExt.zero` and
       `ComplexExt.normSq ((ComplexExt.ofReal R0 - Za) / (ComplexExt.ofReal R0 + Za)) = 1`! -/
theorem m186_symmetric_lattice_bartlett_constant_impedance_allpass_synthesis :
    (∀ {K : Type u} [NonOrderedField K]
       (c : m186a_SymmetricLatticeStockCell K) (st : m186a_LatticeTerminatedState c),
      c.R0 + c.Za ≠ 0 → c.Za * c.Zb = c.R0 * c.R0 →
      (st.v1p - st.v1m) = c.R0 * st.iIn ∧
      (st.iIn ≠ 0 → (st.v1p - st.v1m) / st.iIn = c.R0) ∧
      (st.v2p - st.v2m) = ((c.R0 - c.Za) / (c.R0 + c.Za)) * (st.v1p - st.v1m) ∧
      (st.v1p - st.v1m ≠ 0 →
        (st.v2p - st.v2m) / (st.v1p - st.v1m) = (c.R0 - c.Za) / (c.R0 + c.Za))) ∧
    (∀ {F : Type u} [OrderedField F] (R0 X : F), (0 : F) < R0 →
      let Za := ComplexExt.I * ComplexExt.ofReal X
      ComplexExt.ofReal R0 + Za ≠ ComplexExt.zero ∧
      ComplexExt.normSq ((ComplexExt.ofReal R0 - Za) / (ComplexExt.ofReal R0 + Za)) = 1) := by
  constructor
  · intro K _ c st hZa hBouch
    have h := p186a_lattice_constant_impedance_and_transfer c st hZa hBouch
    refine ⟨h.1, ?_, h.2, ?_⟩
    · intro hi
      rw [h.1, NonOrderedField.mul_div_cancel_right c.R0 hi]
    · intro hv
      rw [h.2, NonOrderedField.mul_div_cancel_right _ hv]
  · intro F _ R0 X hR0
    exact p186a_complex_allpass_unit_normSq R0 X hR0

/-! ### Part 5 (`T186.5`): Naive Cascade Loading-Error vs. Zobel Zero-Perturbation Dichotomy -/

/-- Microscopic open-circuit (unloaded) state of a resistive voltage divider `(R1, R2)`. -/
structure m186a_DividerUnloadedState {F : Type u} [OrderedField F] (R1 R2 : F) where
  vIn : F
  vOut : F
  i1 : F
  i2 : F
  ohm_r1 : vIn - vOut = R1 * i1
  ohm_r2 : vOut = R2 * i2
  kcl_mid : i1 = i2

/-- Microscopic loaded state of a resistive voltage divider `(R1, R2)` connected directly
    to a finite next-stage input resistance `Rload` (`vOut = Rload * iLoad`). -/
structure m186a_DividerLoadedState {F : Type u} [OrderedField F] (R1 R2 Rload : F) where
  vIn : F
  vOut : F
  i1 : F
  i2 : F
  iLoad : F
  ohm_r1 : vIn - vOut = R1 * i1
  ohm_r2 : vOut = R2 * i2
  ohm_load : vOut = Rload * iLoad
  kcl_mid : i1 = i2 + iLoad

/-- Open-circuit unloaded voltage divider gain `R2 / (R1 + R2)`. -/
def m186a_dividerIdealGain {F : Type u} [OrderedField F] (R1 R2 : F) : F :=
  R2 / (R1 + R2)

/-- Loaded voltage divider gain `(R2 * Rload) / (R1 * R2 + R1 * Rload + R2 * Rload)` when driving `Rload`. -/
def m186a_dividerLoadedGain {F : Type u} [OrderedField F] (R1 R2 Rload : F) : F :=
  (R2 * Rload) / (R1 * R2 + R1 * Rload + R2 * Rload)

private theorem p186a_inv_pos {F : Type u} [OrderedField F] {a : F}
    (ha : (0 : F) < a) : (0 : F) < inv a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  cases OrderedField.lt_trichotomy (inv a) 0 with
  | inl hlt =>
    have h_neg_pos : (0 : F) < -(inv a) := neg_pos_of_neg hlt
    have h_prod : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha h_neg_pos
    rw [mul_neg, mul_inv_cancel ha_ne] at h_prod
    have h_add := OrderedField.add_lt_add_left h_prod 1
    rw [add_zero, add_neg_cancel] at h_add
    exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans OrderedField.zero_lt_one h_add))
  | inr hrest =>
    cases hrest with
    | inl heq =>
      have h10 : (1 : F) = 0 := by
        calc (1 : F)
          _ = a * inv a := (mul_inv_cancel ha_ne).symm
          _ = a * 0 := by rw [heq]
          _ = 0 := mul_zero a
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h10)
    | inr hgt => exact hgt

private theorem p186a_div_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p186a_inv_pos hb)

private theorem p186a_lt_of_sub_pos {F : Type u} [OrderedField F] {a b : F}
    (h : (0 : F) < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left h a
  have h_rhs : a + (b - a) = b := by
    calc a + (b - a)
      _ = (b - a) + a := add_comm a (b - a)
      _ = b := p186a_sub_add_cancel b a
  rw [add_zero, h_rhs] at h1
  exact h1

/-- **Theorem 186.5 (`m186_loading_error_naive_cascade_vs_zobel_zero_perturbation_dichotomy`)**:
    **Exact Algebraic Loading-Corruption Dichotomy over `[OrderedField F]`**:
    1. **Unloaded vs. Loaded Divider Derivation from Branch/KCL Laws**:
       For any resistive voltage divider `(R1, R2)` with `0 < R1` and `0 < R2`, open-circuit
       operation forces `vOut = m186a_dividerIdealGain R1 R2 * vIn` (`G_ideal = R2 / (R1 + R2)`),
       whereas connecting a finite second-stage input resistance `0 < Rload` forces
       `vOut = m186a_dividerLoadedGain R1 R2 Rload * vIn`
       (`G_loaded = (R2 * Rload) / (R1 * R2 + R1 * Rload + R2 * Rload)`),
    2. **Exact Nonzero Loading Corruption & Strict Gain Drop (`G_loaded < G_ideal`)**:
       `G_ideal - G_loaded = (R1 * sq R2) / ((R1 + R2) * (R1 * R2 + R1 * Rload + R2 * Rload))`,
       with `(0 : F) < G_ideal - G_loaded` and `G_loaded < G_ideal` for ALL finite `Rload > 0`,
    3. **Zobel Constant-Resistance Zero-Perturbation Contrast (`G_cascaded - G_single = 0`)**:
       For ANY Zobel constant-resistance `R0`-matched Bridged-T stage `(R0, Z1, Z2)` (`0 < R0`,
       `0 < Z1`, `Z1 * Z2 = R0 * R0`) cascaded into ANY `R0`-input downstream stage
       (`st.ohm_load : st.vOut = R0 * st.iLoad`), all nodal regularity conditions hold
       automatically (`R0 ≠ 0`, `R0 + Z1 ≠ 0`, `m186a_bridgedTNodalDenom R0 Z1 Z2 ≠ 0`),
       in-situ loaded stage transfer equals `R0 / (R0 + Z1)` identically (`st.vOut = (R0 / (R0 + Z1)) * st.vIn`),
       and the inter-stage loading gain shift vanishes identically (`(st.vOut / st.vIn) - (R0 / (R0 + Z1)) = 0`
       for all `st.vIn ≠ 0`)! -/
theorem m186_loading_error_naive_cascade_vs_zobel_zero_perturbation_dichotomy
    {F : Type u} [OrderedField F] :
    (∀ {R1 R2 Rload : F}, (0 : F) < R1 → (0 : F) < R2 → (0 : F) < Rload →
      (∀ stU : m186a_DividerUnloadedState R1 R2,
        stU.vOut = m186a_dividerIdealGain R1 R2 * stU.vIn) ∧
      (∀ stL : m186a_DividerLoadedState R1 R2 Rload,
        stL.vOut = m186a_dividerLoadedGain R1 R2 Rload * stL.vIn) ∧
      m186a_dividerIdealGain R1 R2 - m186a_dividerLoadedGain R1 R2 Rload =
        (R1 * sq R2) / ((R1 + R2) * (R1 * R2 + R1 * Rload + R2 * Rload)) ∧
      (0 : F) < m186a_dividerIdealGain R1 R2 - m186a_dividerLoadedGain R1 R2 Rload ∧
      m186a_dividerLoadedGain R1 R2 Rload < m186a_dividerIdealGain R1 R2) ∧
    (∀ (c : m186a_BridgedTStockCell F) (st : m186a_BridgedTTerminatedState c),
      (0 : F) < c.R0 → (0 : F) < c.Z1 → c.Z1 * c.Z2 = c.R0 * c.R0 →
      st.vIn = c.R0 * st.iIn ∧
      st.vOut = (c.R0 / (c.R0 + c.Z1)) * st.vIn ∧
      (st.vIn ≠ 0 → st.vOut / st.vIn - c.R0 / (c.R0 + c.Z1) = 0)) := by
  constructor
  · intro R1 R2 Rload hR1 hR2 hRl
    have hD1_pos : (0 : F) < R1 + R2 := add_pos hR1 hR2
    have hD1_ne : R1 + R2 ≠ 0 := ne_of_gt hD1_pos
    have hD2_pos : (0 : F) < R1 * R2 + R1 * Rload + R2 * Rload :=
      add_pos (add_pos (OrderedField.mul_pos hR1 hR2) (OrderedField.mul_pos hR1 hRl))
              (OrderedField.mul_pos hR2 hRl)
    have hD2_ne : R1 * R2 + R1 * Rload + R2 * Rload ≠ 0 := ne_of_gt hD2_pos
    have hD12_pos : (0 : F) < (R1 + R2) * (R1 * R2 + R1 * Rload + R2 * Rload) :=
      OrderedField.mul_pos hD1_pos hD2_pos
    have hD12_ne : (R1 + R2) * (R1 * R2 + R1 * Rload + R2 * Rload) ≠ 0 := ne_of_gt hD12_pos
    have h_err_eq :
        m186a_dividerIdealGain R1 R2 - m186a_dividerLoadedGain R1 R2 Rload =
        (R1 * sq R2) / ((R1 + R2) * (R1 * R2 + R1 * Rload + R2 * Rload)) := by
      unfold m186a_dividerIdealGain m186a_dividerLoadedGain
      apply (NonOrderedField.eq_div_iff_mul_eq hD12_ne).mpr
      let D1 := R1 + R2
      let D2 := R1 * R2 + R1 * Rload + R2 * Rload
      have h_t1 : (D1 * D2) * (R2 / D1) = R2 * D2 := by
        calc (D1 * D2) * (R2 / D1)
          _ = D2 * (D1 * (R2 / D1)) := by
            rw [mul_comm D1 D2, mul_assoc D2 D1 (R2 / D1)]
          _ = D2 * R2 := by rw [NonOrderedField.mul_div_cancel_left R2 hD1_ne]
          _ = R2 * D2 := mul_comm D2 R2
      have h_t2 : (D1 * D2) * ((R2 * Rload) / D2) = D1 * (R2 * Rload) := by
        calc (D1 * D2) * ((R2 * Rload) / D2)
          _ = D1 * (D2 * ((R2 * Rload) / D2)) := mul_assoc D1 D2 _
          _ = D1 * (R2 * Rload) := by rw [NonOrderedField.mul_div_cancel_left _ hD2_ne]
      calc (D1 * D2) * (R2 / D1 - (R2 * Rload) / D2)
        _ = (D1 * D2) * (R2 / D1) - (D1 * D2) * ((R2 * Rload) / D2) :=
          mul_sub (D1 * D2) _ _
        _ = R2 * ((R1 * R2 + R1 * Rload) + R2 * Rload) - (R1 + R2) * (R2 * Rload) := by
          rw [h_t1, h_t2]
        _ = (R1 * sq R2 + (R1 * (R2 * Rload) + R2 * (R2 * Rload))) -
            (R1 * (R2 * Rload) + R2 * (R2 * Rload)) := by
          unfold sq
          rw [mul_add R2 (R1 * R2 + R1 * Rload) (R2 * Rload),
              mul_add R2 (R1 * R2) (R1 * Rload),
              add_mul R1 R2 (R2 * Rload),
              ← mul_assoc R2 R1 R2, mul_comm R2 R1, mul_assoc R1 R2 R2,
              ← mul_assoc R2 R1 Rload, mul_comm R2 R1, mul_assoc R1 R2 Rload,
              add_assoc (R1 * (R2 * R2))]
        _ = R1 * sq R2 := p186a_add_sub_cancel _ _
    have h_num_pos : (0 : F) < R1 * sq R2 :=
      OrderedField.mul_pos hR1 (sq_pos_of_ne_zero (ne_of_gt hR2))
    have h_err_pos : (0 : F) < m186a_dividerIdealGain R1 R2 - m186a_dividerLoadedGain R1 R2 Rload := by
      rw [h_err_eq]
      exact p186a_div_pos h_num_pos hD12_pos
    refine ⟨?_, ?_, h_err_eq, h_err_pos, p186a_lt_of_sub_pos h_err_pos⟩
    · intro stU
      have h_vin : stU.vIn = (R1 + R2) * stU.i2 := by
        calc stU.vIn
          _ = (stU.vIn - stU.vOut) + stU.vOut := (p186a_sub_add_cancel _ _).symm
          _ = R1 * stU.i2 + R2 * stU.i2 := by rw [stU.ohm_r1, stU.kcl_mid, stU.ohm_r2]
          _ = (R1 + R2) * stU.i2 := (add_mul R1 R2 stU.i2).symm
      unfold m186a_dividerIdealGain
      apply NonOrderedField.eq_of_mul_left_cancel hD1_ne
      calc (R1 + R2) * stU.vOut
        _ = (R1 + R2) * (R2 * stU.i2) := by rw [stU.ohm_r2]
        _ = R2 * ((R1 + R2) * stU.i2) := by
          rw [← mul_assoc, mul_comm (R1 + R2) R2, mul_assoc]
        _ = R2 * stU.vIn := by rw [← h_vin]
        _ = ((R1 + R2) * (R2 / (R1 + R2))) * stU.vIn := by
          rw [NonOrderedField.mul_div_cancel_left R2 hD1_ne]
        _ = (R1 + R2) * ((R2 / (R1 + R2)) * stU.vIn) := mul_assoc _ _ _
    · intro stL
      have h_rel : (R1 * R2 + R1 * Rload + R2 * Rload) * stL.vOut = (R2 * Rload) * stL.vIn := by
        have h_t_i2 : ((R2 * Rload) * R1) * stL.i2 = (R1 * Rload) * (R2 * stL.i2) := by
          calc ((R2 * Rload) * R1) * stL.i2
            _ = (R1 * (R2 * Rload)) * stL.i2 := by rw [mul_comm (R2 * Rload) R1]
            _ = (R1 * (Rload * R2)) * stL.i2 := by rw [mul_comm R2 Rload]
            _ = ((R1 * Rload) * R2) * stL.i2 := by rw [← mul_assoc R1 Rload R2]
            _ = (R1 * Rload) * (R2 * stL.i2) := mul_assoc _ _ _
        have h_t_il : ((R2 * Rload) * R1) * stL.iLoad = (R1 * R2) * (Rload * stL.iLoad) := by
          calc ((R2 * Rload) * R1) * stL.iLoad
            _ = (R1 * (R2 * Rload)) * stL.iLoad := by rw [mul_comm (R2 * Rload) R1]
            _ = ((R1 * R2) * Rload) * stL.iLoad := by rw [← mul_assoc R1 R2 Rload]
            _ = (R1 * R2) * (Rload * stL.iLoad) := mul_assoc _ _ _
        have h_kcl_scaled :
            (R2 * Rload) * (R1 * stL.i1) =
            (R1 * Rload) * (R2 * stL.i2) + (R1 * R2) * (Rload * stL.iLoad) := by
          calc (R2 * Rload) * (R1 * stL.i1)
            _ = ((R2 * Rload) * R1) * stL.i2 + ((R2 * Rload) * R1) * stL.iLoad := by
              rw [stL.kcl_mid, mul_add R1 stL.i2 stL.iLoad, mul_add (R2 * Rload),
                  ← mul_assoc (R2 * Rload) R1 stL.i2, ← mul_assoc (R2 * Rload) R1 stL.iLoad]
            _ = (R1 * Rload) * (R2 * stL.i2) + (R1 * R2) * (Rload * stL.iLoad) := by
              rw [h_t_i2, h_t_il]
        rw [← stL.ohm_r1, ← stL.ohm_r2, ← stL.ohm_load] at h_kcl_scaled
        calc ((R1 * R2 + R1 * Rload) + R2 * Rload) * stL.vOut
          _ = ((R1 * Rload) * stL.vOut + (R1 * R2) * stL.vOut) + (R2 * Rload) * stL.vOut := by
            rw [add_comm (R1 * R2) (R1 * Rload), add_mul, add_mul]
          _ = (R2 * Rload) * (stL.vIn - stL.vOut) + (R2 * Rload) * stL.vOut := by
            rw [← h_kcl_scaled]
          _ = (R2 * Rload) * ((stL.vIn - stL.vOut) + stL.vOut) := (mul_add _ _ _).symm
          _ = (R2 * Rload) * stL.vIn := by rw [p186a_sub_add_cancel]
      unfold m186a_dividerLoadedGain
      apply NonOrderedField.eq_of_mul_left_cancel hD2_ne
      calc (R1 * R2 + R1 * Rload + R2 * Rload) * stL.vOut
        _ = (R2 * Rload) * stL.vIn := h_rel
        _ = ((R1 * R2 + R1 * Rload + R2 * Rload) *
             ((R2 * Rload) / (R1 * R2 + R1 * Rload + R2 * Rload))) * stL.vIn := by
          rw [NonOrderedField.mul_div_cancel_left _ hD2_ne]
        _ = (R1 * R2 + R1 * Rload + R2 * Rload) *
            (((R2 * Rload) / (R1 * R2 + R1 * Rload + R2 * Rload)) * stL.vIn) :=
          mul_assoc _ _ _
  · intro c st hR0_pos hZ1_pos hBouch
    have hR0_ne : c.R0 ≠ 0 := ne_of_gt hR0_pos
    have hZ1_sum_ne : c.R0 + c.Z1 ≠ 0 := ne_of_gt (add_pos hR0_pos hZ1_pos)
    have hZ2_eq : c.Z2 = (c.R0 * c.R0) / c.Z1 := by
      apply (NonOrderedField.eq_div_iff_mul_eq (ne_of_gt hZ1_pos)).mpr
      exact hBouch
    have hZ2_pos : (0 : F) < c.Z2 := by
      rw [hZ2_eq]
      exact p186a_div_pos (OrderedField.mul_pos hR0_pos hR0_pos) hZ1_pos
    have hTwo_pos : (0 : F) < (2 : F) :=
      add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
    have hDen_pos : (0 : F) < m186a_bridgedTNodalDenom c.R0 c.Z1 c.Z2 := by
      rw [p186a_bridged_t_nodal_denom_factor c.R0 c.Z1 c.Z2 hBouch]
      exact OrderedField.mul_pos hTwo_pos
        (OrderedField.mul_pos (add_pos hR0_pos hZ1_pos) (add_pos hR0_pos hZ2_pos))
    have hBT := p186a_bridged_t_single_stage c st hR0_ne hZ1_sum_ne (ne_of_gt hDen_pos) hBouch
    refine ⟨hBT.1, hBT.2.2.2, ?_⟩
    intro hvIn
    rw [hBT.2.2.2, NonOrderedField.mul_div_cancel_right _ hvIn, sub_self]

end M186PartACategoricalStockAndZeroLoadingGluing
-- END M186 PART A

-- BEGIN M186 PART B
section M186PartBEuclideanCauerUnitStockSynthesis

/-!
## Module 186 — Part B (`T186.6–T186.10`): Single-SKU Euclidean Cauer Synthesis, Stern–Brocot Mediants, 3-Part Vernier Stock Cells, Reactive L/C Duality & Single-SKU R-2R Ladder DACs

Constructive, zero-axiom resolution of **Root Cause #2 of Iterative Circuit Design:
Discrete Available-Stock Quantization Error (The COTS Parts-Bin Gap)** in stock Lean 4.15.0
(`Init`-only; zero `simp`, `funext`, `propext`, `Classical.choice`, `Quot.sound`, `sorryAx`,
or `ofReduceBool`).
-/

-- ============================================================================
-- 1. Constructive Field & Order Algebra Helpers (`m186b_*` / `p186b_*`)
-- ============================================================================

/-- Embeds a natural number `n : Nat` into any `[NonOrderedField K]` via iterated `+ 1`. -/
def m186b_natCast {K : Type u} [NonOrderedField K] : Nat → K
  | 0 => 0
  | n + 1 => m186b_natCast n + 1

private theorem p186b_nof_zero_add {K : Type u} [NonOrderedField K] (a : K) :
    (0 : K) + a = a := NonOrderedField.zero_add a

private theorem p186b_nof_add_zero {K : Type u} [NonOrderedField K] (a : K) :
    a + (0 : K) = a := NonOrderedField.add_zero a

private theorem p186b_nof_one_mul {K : Type u} [NonOrderedField K] (a : K) :
    (1 : K) * a = a := NonOrderedField.one_mul a

private theorem p186b_nof_mul_one {K : Type u} [NonOrderedField K] (a : K) :
    a * (1 : K) = a := NonOrderedField.mul_one a

private theorem p186b_nof_add_neg_cancel {K : Type u} [NonOrderedField K] (a : K) :
    a + (-a) = (0 : K) := NonOrderedField.add_neg_cancel a

private theorem p186b_nof_neg_add_cancel {K : Type u} [NonOrderedField K] (a : K) :
    (-a) + a = (0 : K) := NonOrderedField.neg_add_cancel a

private theorem p186b_div_eq_iff {K : Type u} [NonOrderedField K]
    {a b c : K} (hb : b ≠ 0) : a / b = c ↔ b * c = a :=
  ⟨fun h => (NonOrderedField.eq_div_iff_mul_eq hb).mp h.symm,
   fun h => ((NonOrderedField.eq_div_iff_mul_eq hb).mpr h).symm⟩

private theorem p186b_nof_neg_add {K : Type u} [NonOrderedField K] (a b : K) :
    -(a + b) = (-a) + (-b) := by
  symm
  apply NonOrderedField.eq_neg_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
    _ = (a + (-a)) + (b + (-b)) := NonOrderedField.add_add_add_comm a b (-a) (-b)
    _ = (0 : K) + 0 := by
      rw [p186b_nof_add_neg_cancel a, p186b_nof_add_neg_cancel b]
    _ = 0 := p186b_nof_add_zero 0

private theorem p186b_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  apply NonOrderedField.eq_neg_of_add_eq_zero
  calc a * b + (-a) * b
    _ = (a + (-a)) * b := (NonOrderedField.right_distrib a (-a) b).symm
    _ = (0 : K) * b := by rw [p186b_nof_add_neg_cancel a]
    _ = 0 := NonOrderedField.zero_mul b

private theorem p186b_nof_mul_sub {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [NonOrderedField.sub_def b c, NonOrderedField.left_distrib a b (-c),
      NonOrderedField.mul_neg a c, ← NonOrderedField.sub_def (a * b) (a * c)]

private theorem p186b_nof_sub_mul {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) * c = a * c - b * c := by
  rw [NonOrderedField.sub_def a b, NonOrderedField.right_distrib a (-b) c,
      p186b_nof_neg_mul b c, ← NonOrderedField.sub_def (a * c) (b * c)]

private theorem p186b_nof_add_sub_cancel_left {K : Type u} [NonOrderedField K] (a b : K) :
    (a + b) - a = b := by
  calc (a + b) - a
    _ = (b + a) + (-a) := by rw [NonOrderedField.add_comm a b, NonOrderedField.sub_def]
    _ = b + (a + (-a)) := NonOrderedField.add_assoc b a (-a)
    _ = b + 0 := by rw [p186b_nof_add_neg_cancel a]
    _ = b := p186b_nof_add_zero b

private theorem p186b_nof_sub_add_cancel {K : Type u} [NonOrderedField K] (a b : K) :
    (a - b) + b = a := by
  calc (a - b) + b
    _ = a + ((-b) + b) := by rw [NonOrderedField.sub_def, NonOrderedField.add_assoc]
    _ = a + 0 := by rw [p186b_nof_neg_add_cancel b]
    _ = a := p186b_nof_add_zero a

private theorem p186b_nof_eq_sub_iff_add_eq {K : Type u} [NonOrderedField K] {a b c : K} :
    a = b - c ↔ a + c = b := by
  constructor
  · intro h
    rw [h]
    exact p186b_nof_sub_add_cancel b c
  · intro h
    rw [← h, NonOrderedField.add_comm a c]
    exact (p186b_nof_add_sub_cancel_left c a).symm

private theorem p186b_nof_sub_sub_add_cancel_left {K : Type u} [NonOrderedField K]
    (u x y : K) : (u + x) - (u + y) = x - y := by
  calc (u + x) - (u + y)
    _ = (u + x) + ((-u) + (-y)) := by rw [NonOrderedField.sub_def, p186b_nof_neg_add]
    _ = (u + (-u)) + (x + (-y)) := NonOrderedField.add_add_add_comm u x (-u) (-y)
    _ = (0 : K) + (x - y) := by rw [p186b_nof_add_neg_cancel u, ← NonOrderedField.sub_def]
    _ = x - y := p186b_nof_zero_add (x - y)

private theorem p186b_nof_div_one {K : Type u} [NonOrderedField K] (a : K) :
    a / 1 = a := by
  apply (p186b_div_eq_iff NonOrderedField.one_ne_zero).mpr
  exact p186b_nof_one_mul a

private theorem p186b_nof_div_self {K : Type u} [NonOrderedField K] {a : K} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [NonOrderedField.div_def]
  exact NonOrderedField.mul_inv_cancel ha

private theorem p186b_nof_zero_div {K : Type u} [NonOrderedField K] (a : K) :
    (0 : K) / a = 0 := by
  rw [NonOrderedField.div_def]
  exact NonOrderedField.zero_mul (NonOrderedField.inv a)

private theorem p186b_nof_div_ne_zero {K : Type u} [NonOrderedField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h0
  have hmul : b * (a / b) = a := NonOrderedField.mul_div_cancel_left a hb
  rw [h0, NonOrderedField.mul_zero] at hmul
  exact ha hmul.symm

private theorem p186b_nof_div_add_div_same {K : Type u} [NonOrderedField K]
    (a b c : K) : a / c + b / c = (a + b) / c := by
  rw [NonOrderedField.div_def a c, NonOrderedField.div_def b c,
      NonOrderedField.div_def (a + b) c, ← NonOrderedField.right_distrib]

private theorem p186b_nof_add_div {K : Type u} [NonOrderedField K]
    {a b c : K} (hc : c ≠ 0) : a + b / c = (a * c + b) / c := by
  apply (NonOrderedField.eq_div_iff_mul_eq hc).mpr
  calc c * (a + b / c)
    _ = c * a + c * (b / c) := NonOrderedField.left_distrib c a (b / c)
    _ = a * c + b := by
      rw [NonOrderedField.mul_comm c a, NonOrderedField.mul_div_cancel_left b hc]

private theorem p186b_nof_div_add {K : Type u} [NonOrderedField K]
    {a b c : K} (hb : b ≠ 0) : a / b + c = (a + c * b) / b := by
  rw [NonOrderedField.add_comm (a / b) c, p186b_nof_add_div hb,
      NonOrderedField.add_comm (c * b) a]

private theorem p186b_nof_div_add_div {K : Type u} [NonOrderedField K]
    {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := NonOrderedField.mul_ne_zero hb hd
  apply (NonOrderedField.eq_div_iff_mul_eq hbd).mpr
  calc (b * d) * (a / b + c / d)
    _ = (b * d) * (a / b) + (b * d) * (c / d) :=
      NonOrderedField.left_distrib (b * d) (a / b) (c / d)
    _ = d * (b * (a / b)) + b * (d * (c / d)) := by
      have h1 : (b * d) * (a / b) = d * (b * (a / b)) := by
        rw [NonOrderedField.mul_comm b d, NonOrderedField.mul_assoc d b (a / b)]
      have h2 : (b * d) * (c / d) = b * (d * (c / d)) :=
        NonOrderedField.mul_assoc b d (c / d)
      rw [h1, h2]
    _ = a * d + c * b := by
      rw [NonOrderedField.mul_div_cancel_left a hb,
          NonOrderedField.mul_div_cancel_left c hd,
          NonOrderedField.mul_comm d a, NonOrderedField.mul_comm b c]

private theorem p186b_nof_div_sub_div {K : Type u} [NonOrderedField K]
    {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := NonOrderedField.mul_ne_zero hb hd
  apply (NonOrderedField.eq_div_iff_mul_eq hbd).mpr
  calc (b * d) * (a / b - c / d)
    _ = (b * d) * (a / b) - (b * d) * (c / d) :=
      p186b_nof_mul_sub (b * d) (a / b) (c / d)
    _ = d * (b * (a / b)) - b * (d * (c / d)) := by
      have h1 : (b * d) * (a / b) = d * (b * (a / b)) := by
        rw [NonOrderedField.mul_comm b d, NonOrderedField.mul_assoc d b (a / b)]
      have h2 : (b * d) * (c / d) = b * (d * (c / d)) :=
        NonOrderedField.mul_assoc b d (c / d)
      rw [h1, h2]
    _ = a * d - c * b := by
      rw [NonOrderedField.mul_div_cancel_left a hb,
          NonOrderedField.mul_div_cancel_left c hd,
          NonOrderedField.mul_comm d a, NonOrderedField.mul_comm b c]

private theorem p186b_nof_div_mul_div {K : Type u} [NonOrderedField K]
    {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := NonOrderedField.mul_ne_zero hb hd
  apply (NonOrderedField.eq_div_iff_mul_eq hbd).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) :=
      NonOrderedField.mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by
      rw [NonOrderedField.mul_div_cancel_left a hb,
          NonOrderedField.mul_div_cancel_left c hd]

private theorem p186b_nof_div_eq_div_iff {K : Type u} [NonOrderedField K]
    {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    calc a * d
      _ = (b * (a / b)) * d := by rw [NonOrderedField.mul_div_cancel_left a hb]
      _ = (b * (c / d)) * d := by rw [h]
      _ = b * (d * (c / d)) := by
        rw [NonOrderedField.mul_assoc b (c / d) d, NonOrderedField.mul_comm (c / d) d]
      _ = b * c := by rw [NonOrderedField.mul_div_cancel_left c hd]
      _ = c * b := NonOrderedField.mul_comm b c
  · intro h
    apply (p186b_div_eq_iff hb).mpr
    apply NonOrderedField.eq_of_mul_left_cancel hd
    calc d * (b * (c / d))
      _ = b * (d * (c / d)) := by
        rw [← NonOrderedField.mul_assoc d b (c / d),
            NonOrderedField.mul_comm d b,
            NonOrderedField.mul_assoc b d (c / d)]
      _ = c * b := by
        rw [NonOrderedField.mul_div_cancel_left c hd, NonOrderedField.mul_comm b c]
      _ = d * a := by rw [← h, NonOrderedField.mul_comm a d]

private theorem p186b_nof_div_div_right {K : Type u} [NonOrderedField K]
    {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply (p186b_div_eq_iff hc).mpr
  have hbc : b * c ≠ 0 := NonOrderedField.mul_ne_zero hb hc
  apply NonOrderedField.eq_of_mul_left_cancel hb
  calc b * (c * (a / (b * c)))
    _ = (b * c) * (a / (b * c)) := (NonOrderedField.mul_assoc b c _).symm
    _ = a := NonOrderedField.mul_div_cancel_left a hbc
    _ = b * (a / b) := (NonOrderedField.mul_div_cancel_left a hb).symm

private theorem p186b_nof_div_div {K : Type u} [NonOrderedField K]
    {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hcd : c / d ≠ 0 := p186b_nof_div_ne_zero hc hd
  have hbc : b * c ≠ 0 := NonOrderedField.mul_ne_zero hb hc
  apply (p186b_div_eq_iff hcd).mpr
  calc (c / d) * ((a * d) / (b * c))
    _ = (c * (a * d)) / (d * (b * c)) := p186b_nof_div_mul_div hd hbc
    _ = a / b := by
      apply (p186b_nof_div_eq_div_iff (NonOrderedField.mul_ne_zero hd hbc) hb).mpr
      calc (c * (a * d)) * b
        _ = c * ((a * d) * b) := NonOrderedField.mul_assoc c (a * d) b
        _ = c * (a * (d * b)) := by rw [NonOrderedField.mul_assoc a d b]
        _ = a * (c * (d * b)) := by
          rw [← NonOrderedField.mul_assoc c a (d * b),
              NonOrderedField.mul_comm c a,
              NonOrderedField.mul_assoc a c (d * b)]
        _ = a * (d * (b * c)) := by
          have hcdb : c * (d * b) = d * (b * c) := by
            rw [NonOrderedField.mul_comm d b,
                ← NonOrderedField.mul_assoc c b d,
                NonOrderedField.mul_comm (c * b) d,
                NonOrderedField.mul_comm c b]
          rw [hcdb]

private theorem p186b_nof_one_div_div {K : Type u} [NonOrderedField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : K) / (a / b) = b / a := by
  calc (1 : K) / (a / b)
    _ = ((1 : K) / 1) / (a / b) := by rw [p186b_nof_div_one 1]
    _ = ((1 : K) * b) / ((1 : K) * a) :=
      p186b_nof_div_div NonOrderedField.one_ne_zero ha hb
    _ = b / a := by rw [p186b_nof_one_mul b, p186b_nof_one_mul a]

private theorem p186b_natCast_add {K : Type u} [NonOrderedField K] :
    ∀ (m n : Nat), m186b_natCast (K := K) (m + n) = m186b_natCast m + m186b_natCast n
  | m, 0 => by
    show m186b_natCast m = m186b_natCast m + 0
    exact (p186b_nof_add_zero (m186b_natCast m)).symm
  | m, n + 1 => by
    show m186b_natCast (m + n) + 1 = m186b_natCast m + (m186b_natCast n + 1)
    rw [p186b_natCast_add m n]
    exact NonOrderedField.add_assoc (m186b_natCast m) (m186b_natCast n) 1

private theorem p186b_natCast_mul {K : Type u} [NonOrderedField K] :
    ∀ (m n : Nat), m186b_natCast (K := K) (m * n) = m186b_natCast m * m186b_natCast n
  | m, 0 => by
    show (0 : K) = m186b_natCast m * 0
    exact (NonOrderedField.mul_zero (m186b_natCast m)).symm
  | m, n + 1 => by
    have hstep : m * (n + 1) = m * n + m := Nat.mul_succ m n
    rw [hstep, p186b_natCast_add (m * n) m, p186b_natCast_mul m n]
    show m186b_natCast m * m186b_natCast n + m186b_natCast m =
         m186b_natCast m * (m186b_natCast n + 1)
    rw [NonOrderedField.left_distrib (m186b_natCast m) (m186b_natCast n) 1,
        p186b_nof_mul_one (m186b_natCast m)]

private theorem p186b_natCast_one {K : Type u} [NonOrderedField K] :
    m186b_natCast (K := K) 1 = 1 :=
  p186b_nof_zero_add 1

private theorem p186b_natCast_nonneg {F : Type u} [OrderedField F] :
    ∀ (n : Nat), (0 : F) ≤ m186b_natCast n
  | 0 => le_refl 0
  | n + 1 =>
    add_nonneg (p186b_natCast_nonneg n) (le_of_lt OrderedField.zero_lt_one)

private theorem p186b_natCast_pos_of_pos {F : Type u} [OrderedField F] :
    ∀ {n : Nat}, 0 < n → (0 : F) < m186b_natCast n
  | 0, h => False.elim (not_lt_zero h)
  | n + 1, _ =>
    add_pos_of_nonneg_of_pos (p186b_natCast_nonneg n) OrderedField.zero_lt_one

private theorem p186b_add_lt_add_right {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

private theorem p186b_sub_pos_iff {F : Type u} [OrderedField F] {a b : F} :
    (0 : F) < b - a ↔ a < b := by
  constructor
  · intro hpos
    have h1 : a + (0 : F) < a + (b - a) := OrderedField.add_lt_add_left hpos a
    have h2 : a + (b - a) = b := by
      calc a + (b - a)
        _ = (b - a) + a := add_comm a (b - a)
        _ = (b + (-a)) + a := by rw [sub_eq_add_neg]
        _ = b + ((-a) + a) := add_assoc b (-a) a
        _ = b + 0 := by rw [neg_add_cancel a]
        _ = b := add_zero b
    rw [add_zero a, h2] at h1
    exact h1
  · intro hlt
    have h1 : (-a) + a < (-a) + b := OrderedField.add_lt_add_left hlt (-a)
    rw [neg_add_cancel a, add_comm (-a) b, ← sub_eq_add_neg] at h1
    exact h1

private theorem p186b_inv_pos {F : Type u} [OrderedField F]
    {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := by
  have hne : a ≠ 0 := ne_of_gt ha
  rcases OrderedField.lt_trichotomy (0 : F) (inv a) with hpos | heq | hneg
  · exact hpos
  · exfalso
    have h1 : a * inv a = 1 := mul_inv_cancel hne
    rw [← heq, mul_zero a] at h1
    exact ne_of_gt OrderedField.zero_lt_one h1.symm
  · exfalso
    have h_neg_pos : (0 : F) < -(inv a) := neg_pos_of_neg hneg
    have h_prod : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha h_neg_pos
    rw [mul_neg a (inv a), mul_inv_cancel hne] at h_prod
    have h_add : (1 : F) + 0 < 1 + (-(1 : F)) := OrderedField.add_lt_add_left h_prod 1
    rw [add_zero 1, add_neg_cancel 1] at h_add
    exact OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans OrderedField.zero_lt_one h_add)

private theorem p186b_div_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p186b_inv_pos hb)

private theorem p186b_div_lt_div_iff {F : Type u} [OrderedField F]
    {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hdb_pos : (0 : F) < d * b := OrderedField.mul_pos hd hb
  have hdiff : c / d - a / b = (c * b - a * d) / (d * b) :=
    p186b_nof_div_sub_div hd_ne hb_ne
  constructor
  · intro hlt
    have hpos : (0 : F) < c / d - a / b := p186b_sub_pos_iff.mpr hlt
    rw [hdiff] at hpos
    have hmul : (0 : F) < ((c * b - a * d) / (d * b)) * (d * b) :=
      OrderedField.mul_pos hpos hdb_pos
    have hcancel : ((c * b - a * d) / (d * b)) * (d * b) = c * b - a * d := by
      rw [mul_comm _ (d * b)]
      exact NonOrderedField.mul_div_cancel_left (c * b - a * d) (ne_of_gt hdb_pos)
    rw [hcancel] at hmul
    exact p186b_sub_pos_iff.mp hmul
  · intro hlt
    have hnum : (0 : F) < c * b - a * d := p186b_sub_pos_iff.mpr hlt
    have hquot : (0 : F) < (c * b - a * d) / (d * b) := p186b_div_pos hnum hdb_pos
    rw [← hdiff] at hquot
    exact p186b_sub_pos_iff.mp hquot

-- ============================================================================
-- 2. Theorem 186.6: Single-SKU Unit-Stock Euclidean Cauer Continued-Fraction Synthesis
-- ============================================================================

/-- Strictly positive continued-fraction partial-quotient certificate (`a_k ≥ 1`). -/
def m186b_allPos : List Nat → Prop
  | [] => False
  | [c] => 0 < c
  | c :: d :: rest => 0 < c ∧ m186b_allPos (d :: rest)

/-- Exact division-safe rational continued-fraction convergent `(num, den)` for `[a0; a1, ..., ak]`. -/
def m186b_cauerRat : List Nat → Nat × Nat
  | [] => (0, 1)
  | [a] => (a, 1)
  | a :: b :: rest =>
      let pq := m186b_cauerRat (b :: rest)
      (a * pq.1 + pq.2, pq.1)

/-- Total count of single-SKU unit stock resistors `R_stock` used by a Cauer I ladder `coeffs`. -/
def m186b_cauerUnitCount : List Nat → Nat
  | [] => 0
  | a :: rest => a + m186b_cauerUnitCount rest

/-- Mode-indexed physical Cauer I single-SKU series-parallel resistor ladder evaluator:
    - `mode = true` (series stage): `a` unit stock resistors `R_stock` in series with the dual stage,
    - `mode = false` (parallel stage): `b` unit stock resistors `R_stock` in parallel with the series stage
      (`(R_stock / b) || Z = (R_stock * Z) / (R_stock + b * Z)`). -/
def m186b_cauerAux {F : Type u} [OrderedField F] (R_stock : F) : Bool → List Nat → F
  | _, [] => 0
  | true, [a] => m186b_natCast a * R_stock
  | false, [b] => R_stock / m186b_natCast b
  | true, a :: b :: rest =>
      m186b_natCast a * R_stock + m186b_cauerAux R_stock false (b :: rest)
  | false, a :: b :: rest =>
      let zSub := m186b_cauerAux R_stock true (b :: rest)
      (R_stock * zSub) / (R_stock + m186b_natCast a * zSub)

/-- Recursive physical Cauer I series-parallel single-SKU ladder impedance `m186b_cauerEval R_stock coeffs`. -/
def m186b_cauerEval {F : Type u} [OrderedField F] (R_stock : F) (coeffs : List Nat) : F :=
  m186b_cauerAux R_stock true coeffs

private theorem p186b_euclidean_series_step {F : Type u} [OrderedField F]
    {pF qF rF aF R_stock : F}
    (hp : pF = aF * qF + rF) (hq : (0 : F) < qF) :
    aF * R_stock + (rF / qF) * R_stock = (pF / qF) * R_stock := by
  have hq_ne : qF ≠ 0 := ne_of_gt hq
  calc aF * R_stock + (rF / qF) * R_stock
    _ = (aF + rF / qF) * R_stock := (add_mul aF (rF / qF) R_stock).symm
    _ = ((aF * qF + rF) / qF) * R_stock := by rw [p186b_nof_add_div hq_ne]
    _ = (pF / qF) * R_stock := by rw [← hp]

private theorem p186b_euclidean_parallel_step_pos {F : Type u} [OrderedField F]
    {pF qF rF aF R_stock : F}
    (hp : pF = aF * qF + rF)
    (hp_pos : (0 : F) < pF) (hr_pos : (0 : F) < rF) (hR_pos : (0 : F) < R_stock) :
    (R_stock * ((qF / rF) * R_stock)) / (R_stock + aF * ((qF / rF) * R_stock)) =
      (qF / pF) * R_stock := by
  have hp_ne : pF ≠ 0 := ne_of_gt hp_pos
  have hr_ne : rF ≠ 0 := ne_of_gt hr_pos
  have hR_ne : R_stock ≠ 0 := ne_of_gt hR_pos
  have hden_eq : R_stock + aF * ((qF / rF) * R_stock) = (pF / rF) * R_stock := by
    calc R_stock + aF * ((qF / rF) * R_stock)
      _ = 1 * R_stock + (aF * (qF / rF)) * R_stock := by
        rw [one_mul R_stock, mul_assoc aF (qF / rF) R_stock]
      _ = (1 + aF * (qF / rF)) * R_stock := (add_mul 1 (aF * (qF / rF)) R_stock).symm
      _ = (1 + (aF * qF) / rF) * R_stock := by
        have haq : aF * (qF / rF) = (aF * qF) / rF := by
          calc aF * (qF / rF)
            _ = (aF / 1) * (qF / rF) := by rw [p186b_nof_div_one aF]
            _ = (aF * qF) / (1 * rF) := p186b_nof_div_mul_div NonOrderedField.one_ne_zero hr_ne
            _ = (aF * qF) / rF := by rw [one_mul rF]
        rw [haq]
      _ = ((1 * rF + aF * qF) / rF) * R_stock := by rw [p186b_nof_add_div hr_ne]
      _ = ((aF * qF + rF) / rF) * R_stock := by rw [one_mul rF, add_comm rF (aF * qF)]
      _ = (pF / rF) * R_stock := by rw [← hp]
  have hden_ne : R_stock + aF * ((qF / rF) * R_stock) ≠ 0 := by
    rw [hden_eq]
    exact NonOrderedField.mul_ne_zero (p186b_nof_div_ne_zero hp_ne hr_ne) hR_ne
  apply (p186b_div_eq_iff hden_ne).mpr
  rw [hden_eq]
  calc ((pF / rF) * R_stock) * ((qF / pF) * R_stock)
    _ = ((pF / rF) * (qF / pF)) * (R_stock * R_stock) :=
      NonOrderedField.mul_mul_mul_comm (pF / rF) R_stock (qF / pF) R_stock
    _ = (qF / rF) * (R_stock * R_stock) := by
      have h_frac : (pF / rF) * (qF / pF) = qF / rF := by
        rw [p186b_nof_div_mul_div hr_ne hp_ne]
        apply (p186b_nof_div_eq_div_iff (NonOrderedField.mul_ne_zero hr_ne hp_ne) hr_ne).mpr
        calc (pF * qF) * rF
          _ = qF * (pF * rF) := by
            rw [mul_comm pF qF, mul_assoc qF pF rF]
          _ = qF * (rF * pF) := by rw [mul_comm pF rF]
      rw [h_frac]
    _ = R_stock * ((qF / rF) * R_stock) := by
      calc (qF / rF) * (R_stock * R_stock)
        _ = ((qF / rF) * R_stock) * R_stock := (mul_assoc (qF / rF) R_stock R_stock).symm
        _ = R_stock * ((qF / rF) * R_stock) := mul_comm ((qF / rF) * R_stock) R_stock

private theorem p186b_cauerAux_sound {F : Type u} [OrderedField F]
    (R_stock : F) (hR : (0 : F) < R_stock) :
    ∀ (coeffs : List Nat), m186b_allPos coeffs →
      (0 : F) < m186b_natCast (m186b_cauerRat coeffs).1 ∧
      (0 : F) < m186b_natCast (m186b_cauerRat coeffs).2 ∧
      m186b_cauerAux R_stock true coeffs =
        (m186b_natCast (m186b_cauerRat coeffs).1 /
         m186b_natCast (m186b_cauerRat coeffs).2) * R_stock ∧
      m186b_cauerAux R_stock false coeffs =
        (m186b_natCast (m186b_cauerRat coeffs).2 /
         m186b_natCast (m186b_cauerRat coeffs).1) * R_stock
  | [], h => False.elim h
  | [a], ha => by
    have haF : (0 : F) < m186b_natCast a := p186b_natCast_pos_of_pos ha
    have h1F : (0 : F) < m186b_natCast 1 := by
      rw [p186b_natCast_one]
      exact OrderedField.zero_lt_one
    refine ⟨haF, h1F, ?_, ?_⟩
    · show m186b_natCast a * R_stock = (m186b_natCast a / m186b_natCast 1) * R_stock
      rw [p186b_natCast_one, p186b_nof_div_one]
    · show R_stock / m186b_natCast a = (m186b_natCast 1 / m186b_natCast a) * R_stock
      have ha_ne : m186b_natCast (K := F) a ≠ 0 := ne_of_gt haF
      rw [p186b_natCast_one]
      calc R_stock / m186b_natCast a
        _ = (1 * R_stock) / (m186b_natCast a * 1) := by
          rw [one_mul R_stock, mul_one (m186b_natCast a)]
        _ = (1 / m186b_natCast a) * (R_stock / 1) :=
          (p186b_nof_div_mul_div ha_ne NonOrderedField.one_ne_zero).symm
        _ = (1 / m186b_natCast a) * R_stock := by rw [p186b_nof_div_one R_stock]
  | a :: b :: rest, ⟨ha, hrest⟩ => by
    have ih := p186b_cauerAux_sound R_stock hR (b :: rest) hrest
    rcases ih with ⟨hp_pos, hq_pos, ih_true, ih_false⟩
    let pq := m186b_cauerRat (b :: rest)
    have haF : (0 : F) < m186b_natCast a := p186b_natCast_pos_of_pos ha
    have hnum_cast :
        m186b_natCast (K := F) (a * pq.1 + pq.2) =
          m186b_natCast a * m186b_natCast pq.1 + m186b_natCast pq.2 := by
      rw [p186b_natCast_add, p186b_natCast_mul]
    have hnum_pos : (0 : F) < m186b_natCast (a * pq.1 + pq.2) := by
      rw [hnum_cast]
      exact add_pos (OrderedField.mul_pos haF hp_pos) hq_pos
    refine ⟨hnum_pos, hp_pos, ?_, ?_⟩
    · show m186b_natCast a * R_stock + m186b_cauerAux R_stock false (b :: rest) =
           (m186b_natCast (a * pq.1 + pq.2) / m186b_natCast pq.1) * R_stock
      rw [ih_false]
      exact p186b_euclidean_series_step hnum_cast hp_pos
    · show (R_stock * m186b_cauerAux R_stock true (b :: rest)) /
             (R_stock + m186b_natCast a * m186b_cauerAux R_stock true (b :: rest)) =
           (m186b_natCast pq.1 / m186b_natCast (a * pq.1 + pq.2)) * R_stock
      rw [ih_true]
      exact p186b_euclidean_parallel_step_pos hnum_cast hnum_pos hq_pos hR

/-- **Theorem 186.6 (`m186_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis`)**:
    **Single-SKU Unit-Stock Euclidean Cauer Continued-Fraction Synthesis**:
    Over any `[OrderedField F]` with single unit stock resistor `R_stock > 0`:
    1. **Exact Euclidean Series Step**: for every Euclidean division step `pF = aF * qF + rF` (`qF > 0, rF > 0`),
       placing `aF` unit stock resistors `R_stock` in series with `(rF / qF) * R_stock` yields exact
       impedance `(pF / qF) * R_stock`,
    2. **Exact Dual Parallel-Reciprocal Step**: placing `aF` unit stock resistors `R_stock` in parallel
       with `(qF / rF) * R_stock` yields exact impedance `(qF / pF) * R_stock`, and taking the direct
       unit-stock reciprocal `(R_stock * R_stock) / ((pF / qF) * R_stock)` yields `(qF / pF) * R_stock`,
    3. **Universal One-Pass Single-SKU Cauer Ladder Soundness**: for EVERY positive continued fraction
       `coeffs : List Nat` (`m186b_allPos coeffs`), `m186b_cauerEval R_stock coeffs` realizes the exact
       rational multiple `(p / q) * R_stock` (`(p, q) = m186b_cauerRat coeffs`, `q > 0`) with zero
       quantization error,
    4. **Concrete Fibonacci Golden-Ratio Single-SKU Stock Certificates**:
       - `[1; 1, 1, 1, 1]` synthesizes `(8 / 5) * R_stock` (`5` unit stock resistors),
       - `[1; 1, 1, 1, 1, 1]` synthesizes `(13 / 8) * R_stock` (`6` unit stock resistors),
       - `[1; 1, 1, 1, 1, 1, 1, 1]` synthesizes `(34 / 21) * R_stock` (`8` unit stock resistors), and
       - `[1; 1, 1, 1, 1, 1, 1, 1, 1]` synthesizes `(55 / 34) * R_stock` (`9` unit stock resistors). -/
theorem m186_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis
    {F : Type u} [OrderedField F]
    (R_stock pF qF rF aF : F)
    (hR : (0 : F) < R_stock) (hq : (0 : F) < qF) (hr : (0 : F) < rF)
    (ha_nonneg : (0 : F) ≤ aF) (h_euclid : pF = aF * qF + rF) :
    (aF * R_stock + (rF / qF) * R_stock = (pF / qF) * R_stock) ∧
    ((R_stock * ((qF / rF) * R_stock)) / (R_stock + aF * ((qF / rF) * R_stock)) =
      (qF / pF) * R_stock) ∧
    ((R_stock * R_stock) / ((pF / qF) * R_stock) = (qF / pF) * R_stock) ∧
    (∀ (coeffs : List Nat), m186b_allPos coeffs →
      (0 : F) < m186b_natCast (m186b_cauerRat coeffs).2 ∧
      m186b_cauerEval R_stock coeffs =
        (m186b_natCast (m186b_cauerRat coeffs).1 /
         m186b_natCast (m186b_cauerRat coeffs).2) * R_stock) ∧
    (m186b_cauerEval R_stock [1, 1, 1, 1, 1] =
       (m186b_natCast 8 / m186b_natCast 5) * R_stock ∧
     m186b_cauerEval R_stock [1, 1, 1, 1, 1, 1] =
       (m186b_natCast 13 / m186b_natCast 8) * R_stock ∧
     m186b_cauerUnitCount [1, 1, 1, 1, 1, 1, 1, 1] = 8 ∧
     m186b_cauerEval R_stock [1, 1, 1, 1, 1, 1, 1, 1] =
       (m186b_natCast 34 / m186b_natCast 21) * R_stock ∧
     m186b_cauerUnitCount [1, 1, 1, 1, 1, 1, 1, 1, 1] = 9 ∧
     m186b_cauerEval R_stock [1, 1, 1, 1, 1, 1, 1, 1, 1] =
       (m186b_natCast 55 / m186b_natCast 34) * R_stock) := by
  have haq_nonneg : (0 : F) ≤ aF * qF := by
    rcases (le_iff_lt_or_eq 0 aF).mp ha_nonneg with ha_pos | ha_zero
    · exact le_of_lt (OrderedField.mul_pos ha_pos hq)
    · rw [← ha_zero, zero_mul qF]
      exact le_refl 0
  have hp_pos : (0 : F) < pF := by
    rw [h_euclid]
    exact add_pos_of_nonneg_of_pos haq_nonneg hr
  have hp_ne : pF ≠ 0 := ne_of_gt hp_pos
  have hq_ne : qF ≠ 0 := ne_of_gt hq
  have hR_ne : R_stock ≠ 0 := ne_of_gt hR
  refine ⟨p186b_euclidean_series_step h_euclid hq,
          p186b_euclidean_parallel_step_pos h_euclid hp_pos hr hR,
          ?_, ?_, ?_⟩
  · have hden_ne : (pF / qF) * R_stock ≠ 0 :=
      NonOrderedField.mul_ne_zero (p186b_nof_div_ne_zero hp_ne hq_ne) hR_ne
    apply (p186b_div_eq_iff hden_ne).mpr
    calc ((pF / qF) * R_stock) * ((qF / pF) * R_stock)
      _ = ((pF / qF) * (qF / pF)) * (R_stock * R_stock) :=
        NonOrderedField.mul_mul_mul_comm (pF / qF) R_stock (qF / pF) R_stock
      _ = ((pF * qF) / (qF * pF)) * (R_stock * R_stock) := by
        rw [p186b_nof_div_mul_div hq_ne hp_ne]
      _ = ((pF * qF) / (pF * qF)) * (R_stock * R_stock) := by
        rw [mul_comm qF pF]
      _ = 1 * (R_stock * R_stock) := by
        rw [p186b_nof_div_self (NonOrderedField.mul_ne_zero hp_ne hq_ne)]
      _ = R_stock * R_stock := one_mul (R_stock * R_stock)
  · intro coeffs hpos
    have hs := p186b_cauerAux_sound R_stock hR coeffs hpos
    exact ⟨hs.2.1, hs.2.2.1⟩
  · have h1 : (0 : Nat) < 1 := Nat.zero_lt_succ 0
    have hpos5 : m186b_allPos [1, 1, 1, 1, 1] := ⟨h1, h1, h1, h1, h1⟩
    have hpos6 : m186b_allPos [1, 1, 1, 1, 1, 1] := ⟨h1, hpos5⟩
    have hpos8 : m186b_allPos [1, 1, 1, 1, 1, 1, 1, 1] := ⟨h1, h1, hpos6⟩
    have hpos9 : m186b_allPos [1, 1, 1, 1, 1, 1, 1, 1, 1] := ⟨h1, hpos8⟩
    refine ⟨(p186b_cauerAux_sound R_stock hR [1, 1, 1, 1, 1] hpos5).2.2.1,
            (p186b_cauerAux_sound R_stock hR [1, 1, 1, 1, 1, 1] hpos6).2.2.1,
            rfl,
            (p186b_cauerAux_sound R_stock hR [1, 1, 1, 1, 1, 1, 1, 1] hpos8).2.2.1,
            rfl,
            (p186b_cauerAux_sound R_stock hR [1, 1, 1, 1, 1, 1, 1, 1, 1] hpos9).2.2.1⟩

-- ============================================================================
-- 3. Theorem 186.7: Stern–Brocot Stock Mediant Monotonicity & Determinant Unimodularity
-- ============================================================================

/-- Stern–Brocot rational stock mediant `(a + c) / (b + d)` of bounds `a / b` and `c / d`. -/
def m186b_sternBrocotMediant {F : Type u} [OrderedField F] (a b c d : F) : F :=
  (a + c) / (b + d)

private theorem p186b_mediant_left_det {F : Type u} [OrderedField F] (a b c d : F) :
    b * (a + c) - a * (b + d) = b * c - a * d := by
  rw [mul_add b a c, mul_add a b d, mul_comm b a]
  exact p186b_nof_sub_sub_add_cancel_left (a * b) (b * c) (a * d)

private theorem p186b_mediant_right_det {F : Type u} [OrderedField F] (a b c d : F) :
    (b + d) * c - (a + c) * d = b * c - a * d := by
  rw [add_mul b d c, add_mul a c d, mul_comm d c,
      add_comm (b * c) (c * d), add_comm (a * d) (c * d)]
  exact p186b_nof_sub_sub_add_cancel_left (c * d) (b * c) (a * d)

/-- **Theorem 186.7 (`m186_stern_brocot_mediant_monotonicity_and_determinant_unimodularity`)**:
    **Stern–Brocot Stock Mediant Strict Bracketing & Unimodularity Invariance**:
    Over `[OrderedField F]`, for any rational bounds `a / b < c / d` (`b > 0, d > 0`, `a * d < b * c`):
    1. `(0 : F) < b + d`,
    2. **Strict Mediant Bracketing**: `a / b < (a + c) / (b + d)` and `(a + c) / (b + d) < c / d`,
    3. **Universal Determinant Preservation**: `b * (a + c) - a * (b + d) = b * c - a * d` and
       `(b + d) * c - (a + c) * d = b * c - a * d`,
    4. **Unimodular Child-Interval Invariance**: whenever `b * c - a * d = 1`, both child intervals
       remain strictly unimodular (`b * (a + c) - a * (b + d) = 1` and `(b + d) * c - (a + c) * d = 1`),
       guaranteeing binary-tree one-shot rational stock convergence with zero backtracking! -/
theorem m186_stern_brocot_mediant_monotonicity_and_determinant_unimodularity
    {F : Type u} [OrderedField F]
    (a b c d : F) (hb : (0 : F) < b) (hd : (0 : F) < d) (h_lt : a * d < b * c) :
    (0 : F) < b + d ∧
    (a / b < m186b_sternBrocotMediant a b c d ∧
     m186b_sternBrocotMediant a b c d < c / d) ∧
    (b * (a + c) - a * (b + d) = b * c - a * d ∧
     (b + d) * c - (a + c) * d = b * c - a * d) ∧
    (b * c - a * d = 1 →
      b * (a + c) - a * (b + d) = 1 ∧ (b + d) * c - (a + c) * d = 1) := by
  have hbd : (0 : F) < b + d := add_pos hb hd
  refine ⟨hbd, ⟨?_, ?_⟩, ⟨p186b_mediant_left_det a b c d, p186b_mediant_right_det a b c d⟩, ?_⟩
  · unfold m186b_sternBrocotMediant
    apply (p186b_div_lt_div_iff hb hbd).mpr
    rw [mul_add a b d, add_mul a c b, mul_comm c b]
    exact OrderedField.add_lt_add_left h_lt (a * b)
  · unfold m186b_sternBrocotMediant
    apply (p186b_div_lt_div_iff hbd hd).mpr
    rw [add_mul a c d, mul_add c b d, add_comm (a * d) (c * d),
        mul_comm c b, add_comm (b * c) (c * d)]
    exact OrderedField.add_lt_add_left h_lt (c * d)
  · intro h_uni
    refine ⟨?_, ?_⟩
    · rw [p186b_mediant_left_det, h_uni]
    · rw [p186b_mediant_right_det, h_uni]

-- ============================================================================
-- 4. Theorem 186.8: 3-Part Trim-Free Vernier Stock Cell & Quadratic Sensitivity Shielding
-- ============================================================================

/-- 3-Part Trim-Free Vernier Stock Cell impedance `Z_vernier(Ra, Rb, Rc) = Ra + (Rb * Rc) / (Rb + Rc)`. -/
def m186b_vernierImpedance {F : Type u} [OrderedField F] (Ra Rb Rc : F) : F :=
  Ra + (Rb * Rc) / (Rb + Rc)

/-- First-order Vernier fine-trim sensitivity leverage weight `sq (Rb / (Rb + Rc))`. -/
def m186b_vernierSensitivityWeight {F : Type u} [OrderedField F] (Rb Rc : F) : F :=
  sq (Rb / (Rb + Rc))

private theorem p186b_vernier_closed_form {F : Type u} [OrderedField F]
    {Ra Rb Rc : F} (hRbc : Rb + Rc ≠ 0) :
    m186b_vernierImpedance Ra Rb Rc = (Ra * Rb + Ra * Rc + Rb * Rc) / (Rb + Rc) := by
  unfold m186b_vernierImpedance
  rw [p186b_nof_add_div hRbc, mul_add Ra Rb Rc]

private theorem p186b_vernier_perturbation_diff {F : Type u} [OrderedField F]
    {Ra Rb Rc δ : F}
    (hRbc : Rb + Rc ≠ 0) (hRbc_pert : Rb + Rc * (1 + δ) ≠ 0) :
    m186b_vernierImpedance Ra Rb (Rc * (1 + δ)) - m186b_vernierImpedance Ra Rb Rc =
      (sq Rb * Rc * δ) / ((Rb + Rc) * (Rb + Rc * (1 + δ))) := by
  unfold m186b_vernierImpedance
  rw [p186b_nof_sub_sub_add_cancel_left Ra
        ((Rb * (Rc * (1 + δ))) / (Rb + Rc * (1 + δ)))
        ((Rb * Rc) / (Rb + Rc))]
  rw [p186b_nof_div_sub_div hRbc_pert hRbc,
      mul_comm (Rb + Rc * (1 + δ)) (Rb + Rc)]
  have hnum :
      (Rb * (Rc * (1 + δ))) * (Rb + Rc) - (Rb * Rc) * (Rb + Rc * (1 + δ)) =
        sq Rb * Rc * δ := by
    have hRc1d : Rc * (1 + δ) = Rc + Rc * δ := by
      rw [mul_add Rc 1 δ, mul_one Rc]
    have hL :
        (Rb * (Rc * (1 + δ))) * (Rb + Rc) =
          ((sq Rb * Rc + Rb * (Rc * Rc)) + Rb * (Rc * (Rc * δ))) + sq Rb * Rc * δ := by
      rw [hRc1d, mul_add Rb Rc (Rc * δ), add_mul (Rb * Rc) (Rb * (Rc * δ)) (Rb + Rc),
          mul_add (Rb * Rc) Rb Rc, mul_add (Rb * (Rc * δ)) Rb Rc]
      have t1 : (Rb * Rc) * Rb = sq Rb * Rc := by
        unfold sq
        rw [mul_comm (Rb * Rc) Rb, ← mul_assoc Rb Rb Rc]
      have t2 : (Rb * Rc) * Rc = Rb * (Rc * Rc) := mul_assoc Rb Rc Rc
      have t3 : (Rb * (Rc * δ)) * Rb = sq Rb * Rc * δ := by
        unfold sq
        calc (Rb * (Rc * δ)) * Rb
          _ = Rb * ((Rc * δ) * Rb) := mul_assoc Rb (Rc * δ) Rb
          _ = Rb * (Rb * (Rc * δ)) := by rw [mul_comm (Rc * δ) Rb]
          _ = (Rb * Rb) * (Rc * δ) := (mul_assoc Rb Rb (Rc * δ)).symm
          _ = ((Rb * Rb) * Rc) * δ := (mul_assoc (Rb * Rb) Rc δ).symm
      have t4 : (Rb * (Rc * δ)) * Rc = Rb * (Rc * (Rc * δ)) := by
        calc (Rb * (Rc * δ)) * Rc
          _ = Rb * ((Rc * δ) * Rc) := mul_assoc Rb (Rc * δ) Rc
          _ = Rb * (Rc * (Rc * δ)) := by rw [mul_comm (Rc * δ) Rc]
      rw [t1, t2, t3, t4, add_comm (sq Rb * Rc * δ) (Rb * (Rc * (Rc * δ))),
          ← add_assoc (sq Rb * Rc + Rb * (Rc * Rc)) (Rb * (Rc * (Rc * δ))) (sq Rb * Rc * δ)]
    have hR :
        (Rb * Rc) * (Rb + Rc * (1 + δ)) =
          (sq Rb * Rc + Rb * (Rc * Rc)) + Rb * (Rc * (Rc * δ)) := by
      rw [hRc1d, ← add_assoc Rb Rc (Rc * δ),
          mul_add (Rb * Rc) (Rb + Rc) (Rc * δ),
          mul_add (Rb * Rc) Rb Rc]
      have t1 : (Rb * Rc) * Rb = sq Rb * Rc := by
        unfold sq
        rw [mul_comm (Rb * Rc) Rb, ← mul_assoc Rb Rb Rc]
      have t2 : (Rb * Rc) * Rc = Rb * (Rc * Rc) := mul_assoc Rb Rc Rc
      have t3 : (Rb * Rc) * (Rc * δ) = Rb * (Rc * (Rc * δ)) := mul_assoc Rb Rc (Rc * δ)
      rw [t1, t2, t3]
    rw [hL, hR]
    exact p186b_nof_add_sub_cancel_left _ (sq Rb * Rc * δ)
  rw [hnum]

/-- **Theorem 186.8 (`m186_three_part_vernier_stock_cell_closed_form_synthesis_and_sensitivity_shielding`)**:
    **3-Part Trim-Free Vernier Stock Cell Closed-Form Synthesis & Quadratic Leverage Attenuation**:
    For strictly positive stock resistors `Ra, Rb, Rc > 0` in `[OrderedField F]` and relative tolerance
    perturbation `Rc' = Rc * (1 + δ)` with `1 + δ > 0`:
    1. **Exact Closed-Form Rational Realization & Strict Window**:
       `Z_vernier(Ra, Rb, Rc) = (Ra * Rb + Ra * Rc + Rb * Rc) / (Rb + Rc)` and
       `Ra < Z_vernier(Ra, Rb, Rc) < Ra + Rb`,
    2. **Exact Finite-Perturbation Sensitivity Shielding Identity**:
       `Z_vernier(Ra, Rb, Rc * (1 + δ)) - Z_vernier(Ra, Rb, Rc) = (sq Rb * Rc * δ) / ((Rb + Rc) * (Rb + Rc * (1 + δ)))`,
       whose first-order sensitivity weight to `Rc * δ` is `sq (Rb / (Rb + Rc))`,
    3. **Concrete `10:1` Trimpot-Elimination Certificate (`Rc = 9 * Rb`, `Ra = 9 * Rb`, `δ = 1 / 10`)**:
       for a `+10%` error in `Rc` (`δ = 1 / 10`, e.g., `Ra = 900, Rb = 100, Rc = 900`), the linearized
       relative shift is `9 / 9900 = 1 / 1100 < 1 / 1000` (`< 0.1%`), and the exact finite-perturbation
       relative error `(Z_vernier' - Z_vernier) / Z_vernier` equals `1 / 1199 < 1 / 1100 < 1 / 1000` (`< 0.1%`)! -/
theorem m186_three_part_vernier_stock_cell_closed_form_synthesis_and_sensitivity_shielding
    {F : Type u} [OrderedField F]
    (Ra Rb Rc δ : F)
    (hRa : (0 : F) < Ra) (hRb : (0 : F) < Rb) (hRc : (0 : F) < Rc)
    (h1d : (0 : F) < 1 + δ) :
    (m186b_vernierImpedance Ra Rb Rc = (Ra * Rb + Ra * Rc + Rb * Rc) / (Rb + Rc) ∧
     Ra < m186b_vernierImpedance Ra Rb Rc ∧
     m186b_vernierImpedance Ra Rb Rc < Ra + Rb) ∧
    (m186b_vernierImpedance Ra Rb (Rc * (1 + δ)) - m186b_vernierImpedance Ra Rb Rc =
       (sq Rb * Rc * δ) / ((Rb + Rc) * (Rb + Rc * (1 + δ))) ∧
     m186b_vernierSensitivityWeight Rb Rc * (Rc * δ) =
       (sq Rb * Rc * δ) / ((Rb + Rc) * (Rb + Rc))) ∧
    (let n9 : F := m186b_natCast 9
     let n10 : F := m186b_natCast 10
     let n1000 : F := m186b_natCast 1000
     let n1100 : F := m186b_natCast 1100
     let n9900 : F := m186b_natCast 9900
     let zNom : F := m186b_vernierImpedance (n9 * Rb) Rb (n9 * Rb)
     let zPert : F := m186b_vernierImpedance (n9 * Rb) Rb ((n9 * Rb) * (1 + 1 / n10))
     (m186b_vernierSensitivityWeight Rb (n9 * Rb) * ((n9 * Rb) * (1 / n10))) / zNom =
       n9 / n9900 ∧
     n9 / n9900 = 1 / n1100 ∧
     (zPert - zNom) / zNom < 1 / n1100 ∧
     (zPert - zNom) / zNom < 1 / n1000) ∧
    (0 : F) < m186b_vernierImpedance Ra Rb Rc := by
  have hRbc_pos : (0 : F) < Rb + Rc := add_pos hRb hRc
  have hRbc_ne : Rb + Rc ≠ 0 := ne_of_gt hRbc_pos
  have hRc_pert_pos : (0 : F) < Rc * (1 + δ) := OrderedField.mul_pos hRc h1d
  have hRbc_pert_pos : (0 : F) < Rb + Rc * (1 + δ) := add_pos hRb hRc_pert_pos
  have hRbc_pert_ne : Rb + Rc * (1 + δ) ≠ 0 := ne_of_gt hRbc_pert_pos
  have h_gt_Ra : Ra < m186b_vernierImpedance Ra Rb Rc := by
    unfold m186b_vernierImpedance
    have hpar_pos : (0 : F) < (Rb * Rc) / (Rb + Rc) :=
      p186b_div_pos (OrderedField.mul_pos hRb hRc) hRbc_pos
    have hlt : Ra + (0 : F) < Ra + (Rb * Rc) / (Rb + Rc) :=
      OrderedField.add_lt_add_left hpar_pos Ra
    rw [add_zero Ra] at hlt
    exact hlt
  refine ⟨⟨p186b_vernier_closed_form hRbc_ne, h_gt_Ra, ?_⟩,
          ⟨p186b_vernier_perturbation_diff hRbc_ne hRbc_pert_ne, ?_⟩,
          ?_, OrderedField.lt_trans hRa h_gt_Ra⟩
  · unfold m186b_vernierImpedance
    apply OrderedField.add_lt_add_left _ Ra
    have h1 : (Rb * Rc) / (Rb + Rc) < (Rb * (Rb + Rc)) / (Rb + Rc) := by
      apply (p186b_div_lt_div_iff hRbc_pos hRbc_pos).mpr
      have hRc_lt : Rc < Rb + Rc := by
        have h0 : (0 : F) + Rc < Rb + Rc := p186b_add_lt_add_right hRb Rc
        rw [zero_add Rc] at h0
        exact h0
      have hsub1 : (0 : F) < (Rb + Rc) - Rc := p186b_sub_pos_iff.mpr hRc_lt
      have hsub2 : (0 : F) < Rb * ((Rb + Rc) - Rc) := OrderedField.mul_pos hRb hsub1
      have hsub3 : (0 : F) < (Rb * ((Rb + Rc) - Rc)) * (Rb + Rc) :=
        OrderedField.mul_pos hsub2 hRbc_pos
      rw [mul_sub Rb (Rb + Rc) Rc,
          sub_mul (Rb * (Rb + Rc)) (Rb * Rc) (Rb + Rc)] at hsub3
      exact p186b_sub_pos_iff.mp hsub3
    have hcancel : (Rb * (Rb + Rc)) / (Rb + Rc) = Rb :=
      NonOrderedField.mul_div_cancel_right Rb hRbc_ne
    rw [hcancel] at h1
    exact h1
  · unfold m186b_vernierSensitivityWeight sq
    calc ((Rb / (Rb + Rc)) * (Rb / (Rb + Rc))) * (Rc * δ)
      _ = ((Rb * Rb) / ((Rb + Rc) * (Rb + Rc))) * ((Rc * δ) / 1) := by
        rw [p186b_nof_div_mul_div hRbc_ne hRbc_ne, p186b_nof_div_one (Rc * δ)]
      _ = ((Rb * Rb) * (Rc * δ)) / (((Rb + Rc) * (Rb + Rc)) * 1) :=
        p186b_nof_div_mul_div (NonOrderedField.mul_ne_zero hRbc_ne hRbc_ne)
                              NonOrderedField.one_ne_zero
      _ = (Rb * Rb * Rc * δ) / ((Rb + Rc) * (Rb + Rc)) := by
        rw [mul_one ((Rb + Rc) * (Rb + Rc)), ← mul_assoc (Rb * Rb) Rc δ]
  · have hRb_ne : Rb ≠ 0 := ne_of_gt hRb
    let c9 : F := m186b_natCast 9
    let c10 : F := m186b_natCast 10
    let c11 : F := m186b_natCast 11
    let c99 : F := m186b_natCast 99
    let c100 : F := m186b_natCast 100
    let c109 : F := m186b_natCast 109
    let c1000 : F := m186b_natCast 1000
    let c1090 : F := m186b_natCast 1090
    let c1100 : F := m186b_natCast 1100
    let c1199 : F := m186b_natCast 1199
    let c9900 : F := m186b_natCast 9900
    have h9_pos : (0 : F) < c9 := p186b_natCast_pos_of_pos (Nat.zero_lt_succ 8)
    have h10_pos : (0 : F) < c10 := p186b_natCast_pos_of_pos (Nat.zero_lt_succ 9)
    have h11_pos : (0 : F) < c11 := p186b_natCast_pos_of_pos (Nat.zero_lt_succ 10)
    have h99_pos : (0 : F) < c99 := by
      have hf : (9 * 11 : Nat) = 99 := rfl
      show (0 : F) < m186b_natCast 99
      rw [← hf, p186b_natCast_mul (K := F) 9 11]
      exact OrderedField.mul_pos h9_pos h11_pos
    have h100_pos : (0 : F) < c100 := by
      have hf : (10 * 10 : Nat) = 100 := rfl
      show (0 : F) < m186b_natCast 100
      rw [← hf, p186b_natCast_mul (K := F) 10 10]
      exact OrderedField.mul_pos h10_pos h10_pos
    have h109_pos : (0 : F) < c109 := by
      have hf : (100 + 9 : Nat) = 109 := rfl
      show (0 : F) < m186b_natCast 109
      rw [← hf, p186b_natCast_add (K := F) 100 9]
      exact add_pos h100_pos h9_pos
    have h1000_pos : (0 : F) < c1000 := by
      have hf : (10 * 100 : Nat) = 1000 := rfl
      show (0 : F) < m186b_natCast 1000
      rw [← hf, p186b_natCast_mul (K := F) 10 100]
      exact OrderedField.mul_pos h10_pos h100_pos
    have h1090_pos : (0 : F) < c1090 := by
      have hf : (109 * 10 : Nat) = 1090 := rfl
      show (0 : F) < m186b_natCast 1090
      rw [← hf, p186b_natCast_mul (K := F) 109 10]
      exact OrderedField.mul_pos h109_pos h10_pos
    have h1100_pos : (0 : F) < c1100 := by
      have hf : (11 * 100 : Nat) = 1100 := rfl
      show (0 : F) < m186b_natCast 1100
      rw [← hf, p186b_natCast_mul (K := F) 11 100]
      exact OrderedField.mul_pos h11_pos h100_pos
    have h1199_pos : (0 : F) < c1199 := by
      have hf : (11 * 109 : Nat) = 1199 := rfl
      show (0 : F) < m186b_natCast 1199
      rw [← hf, p186b_natCast_mul (K := F) 11 109]
      exact OrderedField.mul_pos h11_pos h109_pos
    have h9900_pos : (0 : F) < c9900 := by
      have hf : (9 * 1100 : Nat) = 9900 := rfl
      show (0 : F) < m186b_natCast 9900
      rw [← hf, p186b_natCast_mul (K := F) 9 1100]
      exact OrderedField.mul_pos h9_pos h1100_pos
    have h10_ne : c10 ≠ 0 := ne_of_gt h10_pos
    have h99_ne : c99 ≠ 0 := ne_of_gt h99_pos
    have h109_ne : c109 ≠ 0 := ne_of_gt h109_pos
    have h1000_ne : c1000 ≠ 0 := ne_of_gt h1000_pos
    have h1090_ne : c1090 ≠ 0 := ne_of_gt h1090_pos
    have h1100_ne : c1100 ≠ 0 := ne_of_gt h1100_pos
    have h1199_ne : c1199 ≠ 0 := ne_of_gt h1199_pos
    have h9900_ne : c9900 ≠ 0 := ne_of_gt h9900_pos
    have h_1_plus_9 : (1 : F) + c9 = c10 := by
      have h10_nat : (1 + 9 : Nat) = 10 := rfl
      show (1 : F) + m186b_natCast 9 = m186b_natCast 10
      rw [← p186b_natCast_one (K := F), ← p186b_natCast_add (K := F) 1 9, h10_nat]
    have h_sum10 : Rb + c9 * Rb = c10 * Rb := by
      calc Rb + c9 * Rb
        _ = 1 * Rb + c9 * Rb := by rw [one_mul Rb]
        _ = (1 + c9) * Rb := (add_mul 1 c9 Rb).symm
        _ = c10 * Rb := by rw [h_1_plus_9]
    have h_zNom :
        m186b_vernierImpedance (c9 * Rb) Rb (c9 * Rb) = (c99 / c10) * Rb := by
      unfold m186b_vernierImpedance
      rw [h_sum10]
      have hpar : (Rb * (c9 * Rb)) / (c10 * Rb) = (c9 / c10) * Rb := by
        apply (p186b_div_eq_iff (NonOrderedField.mul_ne_zero h10_ne hRb_ne)).mpr
        calc (c10 * Rb) * ((c9 / c10) * Rb)
          _ = (c10 * (c9 / c10)) * (Rb * Rb) :=
            NonOrderedField.mul_mul_mul_comm _ _ _ _
          _ = c9 * (Rb * Rb) := by rw [NonOrderedField.mul_div_cancel_left _ h10_ne]
          _ = (c9 * Rb) * Rb := (mul_assoc c9 Rb Rb).symm
          _ = Rb * (c9 * Rb) := mul_comm (c9 * Rb) Rb
      have h99_eq : c9 * c10 + c9 = c99 := by
        have h99_nat : (9 * 10 + 9 : Nat) = 99 := rfl
        show m186b_natCast (K := F) 9 * m186b_natCast 10 + m186b_natCast 9 = m186b_natCast 99
        rw [← p186b_natCast_mul (K := F) 9 10, ← p186b_natCast_add (K := F) (9 * 10) 9, h99_nat]
      rw [hpar, ← add_mul c9 (c9 / c10) Rb, p186b_nof_add_div h10_ne, h99_eq]
    have h_9_9900_eq_1_1100 : c9 / c9900 = (1 : F) / c1100 := by
      apply (p186b_nof_div_eq_div_iff h9900_ne h1100_ne).mpr
      have hnat : (9 * 1100 : Nat) = 9900 := rfl
      show m186b_natCast (K := F) 9 * m186b_natCast 1100 = 1 * m186b_natCast 9900
      rw [one_mul, ← p186b_natCast_mul (K := F) 9 1100, hnat]
    have h_lin_num :
        m186b_vernierSensitivityWeight Rb (c9 * Rb) * ((c9 * Rb) * ((1 : F) / c10)) =
          (c9 / c1000) * Rb := by
      unfold m186b_vernierSensitivityWeight sq
      rw [h_sum10]
      have h_ratio : Rb / (c10 * Rb) = (1 : F) / c10 := by
        apply (p186b_div_eq_iff (NonOrderedField.mul_ne_zero h10_ne hRb_ne)).mpr
        calc (c10 * Rb) * ((1 : F) / c10)
          _ = (c10 * ((1 : F) / c10)) * Rb := by
            rw [mul_comm c10 Rb, mul_assoc Rb c10 _, mul_comm Rb _]
          _ = 1 * Rb := by rw [NonOrderedField.mul_div_cancel_left 1 h10_ne]
          _ = Rb := one_mul Rb
      rw [h_ratio]
      have h1000_eq : (c10 * c10) * c10 = c1000 := by
        have h1000_nat : ((10 * 10) * 10 : Nat) = 1000 := rfl
        show (m186b_natCast (K := F) 10 * m186b_natCast 10) * m186b_natCast 10 =
             m186b_natCast 1000
        rw [← p186b_natCast_mul (K := F) 10 10,
            ← p186b_natCast_mul (K := F) (10 * 10) 10, h1000_nat]
      calc (((1 : F) / c10) * ((1 : F) / c10)) * ((c9 * Rb) * ((1 : F) / c10))
        _ = ((((1 : F) / c10) * ((1 : F) / c10)) *
              ((c9 / (1 : F)) * ((1 : F) / c10))) * Rb := by
          rw [p186b_nof_div_one c9, mul_comm c9 Rb,
              mul_assoc Rb c9 ((1 : F) / c10),
              ← mul_assoc (((1 : F) / c10) * ((1 : F) / c10)) Rb _,
              mul_comm (((1 : F) / c10) * ((1 : F) / c10)) Rb,
              mul_assoc Rb _ _, mul_comm Rb _]
        _ = (c9 / c1000) * Rb := by
          rw [p186b_nof_div_mul_div h10_ne h10_ne,
              p186b_nof_div_mul_div NonOrderedField.one_ne_zero h10_ne,
              one_mul (1 : F), one_mul c10, mul_one c9,
              p186b_nof_div_mul_div (NonOrderedField.mul_ne_zero h10_ne h10_ne) h10_ne,
              one_mul c9, h1000_eq]
    have h_lin_rel :
        (m186b_vernierSensitivityWeight Rb (c9 * Rb) * ((c9 * Rb) * ((1 : F) / c10))) /
          m186b_vernierImpedance (c9 * Rb) Rb (c9 * Rb) =
          c9 / c9900 := by
      rw [h_lin_num, h_zNom]
      have hden : (c99 / c10) * Rb ≠ 0 :=
        NonOrderedField.mul_ne_zero (p186b_nof_div_ne_zero h99_ne h10_ne) hRb_ne
      apply (p186b_div_eq_iff hden).mpr
      calc ((c99 / c10) * Rb) * (c9 / c9900)
        _ = ((c99 / c10) * (c9 / c9900)) * Rb := by
          rw [mul_assoc (c99 / c10) Rb _, mul_comm Rb (c9 / c9900),
              ← mul_assoc (c99 / c10) _ Rb]
        _ = ((c99 * c9) / (c10 * c9900)) * Rb := by
          rw [p186b_nof_div_mul_div h10_ne h9900_ne]
        _ = (c9 / c1000) * Rb := by
          have hfrac : (c99 * c9) / (c10 * c9900) = c9 / c1000 := by
            apply (p186b_nof_div_eq_div_iff
                    (NonOrderedField.mul_ne_zero h10_ne h9900_ne) h1000_ne).mpr
            show (m186b_natCast (K := F) 99 * m186b_natCast 9) * m186b_natCast 1000 =
                 m186b_natCast 9 * (m186b_natCast 10 * m186b_natCast 9900)
            have hmul_eq : ((99 * 9) * 1000 : Nat) = 9 * (10 * 9900) := rfl
            rw [← p186b_natCast_mul (K := F) 99 9,
                ← p186b_natCast_mul (K := F) (99 * 9) 1000,
                ← p186b_natCast_mul (K := F) 10 9900,
                ← p186b_natCast_mul (K := F) 9 (10 * 9900), hmul_eq]
          rw [hfrac]
    have h_1_plus_d10 : (1 : F) + (1 : F) / c10 = c11 / c10 := by
      have hnat : (10 + 1 : Nat) = 11 := rfl
      rw [p186b_nof_add_div h10_ne, one_mul]
      show (m186b_natCast (K := F) 10 + 1) / m186b_natCast 10 =
           m186b_natCast 11 / m186b_natCast 10
      rw [← p186b_natCast_one (K := F), ← p186b_natCast_add (K := F) 10 1, hnat]
    have h_sum109 :
        Rb + (c9 * Rb) * ((1 : F) + (1 : F) / c10) = (c109 / c10) * Rb := by
      rw [h_1_plus_d10]
      have hterm : (c9 * Rb) * (c11 / c10) = (c99 / c10) * Rb := by
        have h99_mul : c9 * c11 = c99 := by
          have hnat : (9 * 11 : Nat) = 99 := rfl
          show m186b_natCast (K := F) 9 * m186b_natCast 11 = m186b_natCast 99
          rw [← p186b_natCast_mul (K := F) 9 11, hnat]
        calc (c9 * Rb) * (c11 / c10)
          _ = ((c9 / (1 : F)) * (c11 / c10)) * Rb := by
            rw [p186b_nof_div_one c9, mul_assoc c9 Rb _,
                mul_comm Rb (c11 / c10), ← mul_assoc c9 _ Rb]
          _ = (c99 / c10) * Rb := by
            rw [p186b_nof_div_mul_div NonOrderedField.one_ne_zero h10_ne,
                one_mul c10, h99_mul]
      have h109_add : c10 + c99 = c109 := by
        have hnat109 : (10 + 99 : Nat) = 109 := rfl
        show m186b_natCast (K := F) 10 + m186b_natCast 99 = m186b_natCast 109
        rw [← p186b_natCast_add (K := F) 10 99, hnat109]
      calc Rb + (c9 * Rb) * (c11 / c10)
        _ = 1 * Rb + (c99 / c10) * Rb := by rw [one_mul Rb, hterm]
        _ = (1 + c99 / c10) * Rb := (add_mul _ _ Rb).symm
        _ = ((1 * c10 + c99) / c10) * Rb := by rw [p186b_nof_add_div h10_ne]
        _ = (c109 / c10) * Rb := by rw [one_mul c10, h109_add]
    have h_sum10_ne : Rb + c9 * Rb ≠ 0 := by
      rw [h_sum10]
      exact NonOrderedField.mul_ne_zero h10_ne hRb_ne
    have h_sum109_ne : Rb + (c9 * Rb) * ((1 : F) + (1 : F) / c10) ≠ 0 := by
      rw [h_sum109]
      exact NonOrderedField.mul_ne_zero (p186b_nof_div_ne_zero h109_ne h10_ne) hRb_ne
    have h_dz :
        m186b_vernierImpedance (c9 * Rb) Rb ((c9 * Rb) * ((1 : F) + (1 : F) / c10)) -
          m186b_vernierImpedance (c9 * Rb) Rb (c9 * Rb) =
          (c9 / c1090) * Rb := by
      rw [p186b_vernier_perturbation_diff h_sum10_ne h_sum109_ne, h_sum10, h_sum109]
      have hden_prod : (c10 * Rb) * ((c109 / c10) * Rb) = c109 * sq Rb := by
        unfold sq
        calc (c10 * Rb) * ((c109 / c10) * Rb)
          _ = (c10 * (c109 / c10)) * (Rb * Rb) :=
            NonOrderedField.mul_mul_mul_comm _ _ _ _
          _ = c109 * (Rb * Rb) := by
            rw [NonOrderedField.mul_div_cancel_left _ h10_ne]
      rw [hden_prod]
      have hden_ne : c109 * sq Rb ≠ 0 :=
        NonOrderedField.mul_ne_zero h109_ne (NonOrderedField.mul_ne_zero hRb_ne hRb_ne)
      apply (p186b_div_eq_iff hden_ne).mpr
      have h_coeff : c109 * (c9 / c1090) = c9 * ((1 : F) / c10) := by
        have h_frac_step : (c109 * c9) / c1090 = c9 / c10 := by
          apply (p186b_nof_div_eq_div_iff h1090_ne h10_ne).mpr
          show (m186b_natCast (K := F) 109 * m186b_natCast 9) * m186b_natCast 10 =
               m186b_natCast 9 * m186b_natCast 1090
          have hmul_eq : ((109 * 9) * 10 : Nat) = 9 * 1090 := rfl
          rw [← p186b_natCast_mul (K := F) 109 9,
              ← p186b_natCast_mul (K := F) (109 * 9) 10,
              ← p186b_natCast_mul (K := F) 9 1090, hmul_eq]
        calc c109 * (c9 / c1090)
          _ = (c109 / (1 : F)) * (c9 / c1090) := by rw [p186b_nof_div_one c109]
          _ = (c109 * c9) / ((1 : F) * c1090) :=
            p186b_nof_div_mul_div NonOrderedField.one_ne_zero h1090_ne
          _ = (c9 * (1 : F)) / ((1 : F) * c10) := by
            rw [one_mul c1090, one_mul c10, mul_one c9, h_frac_step]
          _ = (c9 / (1 : F)) * ((1 : F) / c10) :=
            (p186b_nof_div_mul_div NonOrderedField.one_ne_zero h10_ne).symm
          _ = c9 * ((1 : F) / c10) := by rw [p186b_nof_div_one c9]
      calc (c109 * sq Rb) * ((c9 / c1090) * Rb)
        _ = (c109 * (c9 / c1090)) * (sq Rb * Rb) :=
          NonOrderedField.mul_mul_mul_comm _ _ _ _
        _ = (c9 * ((1 : F) / c10)) * (sq Rb * Rb) := by rw [h_coeff]
        _ = sq Rb * (c9 * Rb) * ((1 : F) / c10) := by
          calc (c9 * ((1 : F) / c10)) * (sq Rb * Rb)
            _ = (sq Rb * Rb) * (c9 * ((1 : F) / c10)) := mul_comm _ _
            _ = ((sq Rb * Rb) * c9) * ((1 : F) / c10) := (mul_assoc _ _ _).symm
            _ = (sq Rb * (Rb * c9)) * ((1 : F) / c10) := by
              rw [mul_assoc (sq Rb) Rb c9]
            _ = (sq Rb * (c9 * Rb)) * ((1 : F) / c10) := by
              rw [mul_comm Rb c9]
    have h_exact_rel :
        (m186b_vernierImpedance (c9 * Rb) Rb ((c9 * Rb) * ((1 : F) + (1 : F) / c10)) -
          m186b_vernierImpedance (c9 * Rb) Rb (c9 * Rb)) /
          m186b_vernierImpedance (c9 * Rb) Rb (c9 * Rb) =
          (1 : F) / c1199 := by
      rw [h_dz, h_zNom]
      have hden : (c99 / c10) * Rb ≠ 0 :=
        NonOrderedField.mul_ne_zero (p186b_nof_div_ne_zero h99_ne h10_ne) hRb_ne
      apply (p186b_div_eq_iff hden).mpr
      calc ((c99 / c10) * Rb) * ((1 : F) / c1199)
        _ = ((c99 / c10) * ((1 : F) / c1199)) * Rb := by
          rw [mul_assoc (c99 / c10) Rb _, mul_comm Rb ((1 : F) / c1199),
              ← mul_assoc (c99 / c10) _ Rb]
        _ = ((c99 * (1 : F)) / (c10 * c1199)) * Rb := by
          rw [p186b_nof_div_mul_div h10_ne h1199_ne]
        _ = (c9 / c1090) * Rb := by
          have hfrac : (c99 * (1 : F)) / (c10 * c1199) = c9 / c1090 := by
            rw [mul_one c99]
            apply (p186b_nof_div_eq_div_iff
                    (NonOrderedField.mul_ne_zero h10_ne h1199_ne) h1090_ne).mpr
            show m186b_natCast (K := F) 99 * m186b_natCast 1090 =
                 m186b_natCast 9 * (m186b_natCast 10 * m186b_natCast 1199)
            have hmul_eq : (99 * 1090 : Nat) = 9 * (10 * 1199) := rfl
            rw [← p186b_natCast_mul (K := F) 99 1090,
                ← p186b_natCast_mul (K := F) 10 1199,
                ← p186b_natCast_mul (K := F) 9 (10 * 1199), hmul_eq]
          rw [hfrac]
    have h_lt_1100 : (1 : F) / c1199 < (1 : F) / c1100 := by
      apply (p186b_div_lt_div_iff h1199_pos h1100_pos).mpr
      rw [one_mul, one_mul]
      have h_add_nat : (1100 + 99 : Nat) = 1199 := rfl
      show m186b_natCast (K := F) 1100 < m186b_natCast 1199
      rw [← h_add_nat, p186b_natCast_add (K := F) 1100 99]
      have h0 : c1100 + (0 : F) < c1100 + c99 := OrderedField.add_lt_add_left h99_pos c1100
      rw [add_zero c1100] at h0
      exact h0
    have h_lt_1000 : (1 : F) / c1100 < (1 : F) / c1000 := by
      apply (p186b_div_lt_div_iff h1100_pos h1000_pos).mpr
      rw [one_mul, one_mul]
      have h_add_nat : (1000 + 100 : Nat) = 1100 := rfl
      show m186b_natCast (K := F) 1000 < m186b_natCast 1100
      rw [← h_add_nat, p186b_natCast_add (K := F) 1000 100]
      have h0 : c1000 + (0 : F) < c1000 + c100 := OrderedField.add_lt_add_left h100_pos c1000
      rw [add_zero c1000] at h0
      exact h0
    refine ⟨h_lin_rel, h_9_9900_eq_1_1100, ?_, ?_⟩
    · show (m186b_vernierImpedance (c9 * Rb) Rb ((c9 * Rb) * ((1 : F) + (1 : F) / c10)) -
            m186b_vernierImpedance (c9 * Rb) Rb (c9 * Rb)) /
            m186b_vernierImpedance (c9 * Rb) Rb (c9 * Rb) < (1 : F) / c1100
      rw [h_exact_rel]
      exact h_lt_1100
    · show (m186b_vernierImpedance (c9 * Rb) Rb ((c9 * Rb) * ((1 : F) + (1 : F) / c10)) -
            m186b_vernierImpedance (c9 * Rb) Rb (c9 * Rb)) /
            m186b_vernierImpedance (c9 * Rb) Rb (c9 * Rb) < (1 : F) / c1000
      rw [h_exact_rel]
      exact OrderedField.lt_trans h_lt_1100 h_lt_1000

-- ============================================================================
-- 5. Theorem 186.9: Capacitor–Inductor Dual Unit-Stock Cauer Isomorphism over `ComplexExt F`
-- ============================================================================

/-- Single-SKU series-parallel reactive network topology tree. -/
inductive m186b_SPNet : Type where
  | unit : m186b_SPNet
  | ser  : m186b_SPNet → m186b_SPNet → m186b_SPNet
  | par  : m186b_SPNet → m186b_SPNet → m186b_SPNet

/-- Topological graph dual exchanging every series branch with a parallel branch. -/
def m186b_dualNet : m186b_SPNet → m186b_SPNet
  | m186b_SPNet.unit => m186b_SPNet.unit
  | m186b_SPNet.ser t1 t2 => m186b_SPNet.par (m186b_dualNet t1) (m186b_dualNet t2)
  | m186b_SPNet.par t1 t2 => m186b_SPNet.ser (m186b_dualNet t1) (m186b_dualNet t2)

/-- Effective inductance (or resistance) multiplier of a single-SKU topology tree `T`. -/
def m186b_indScale {F : Type u} [OrderedField F] : m186b_SPNet → F
  | m186b_SPNet.unit => 1
  | m186b_SPNet.ser t1 t2 => m186b_indScale t1 + m186b_indScale t2
  | m186b_SPNet.par t1 t2 =>
      (m186b_indScale t1 * m186b_indScale t2) / (m186b_indScale t1 + m186b_indScale t2)

/-- Effective capacitance multiplier of a single-SKU capacitor topology tree `T`
    (parallel adds capacitance; series takes harmonic capacitance `(C1 * C2) / (C1 + C2)`). -/
def m186b_capScale {F : Type u} [OrderedField F] : m186b_SPNet → F
  | m186b_SPNet.unit => 1
  | m186b_SPNet.ser t1 t2 =>
      (m186b_capScale t1 * m186b_capScale t2) / (m186b_capScale t1 + m186b_capScale t2)
  | m186b_SPNet.par t1 t2 => m186b_capScale t1 + m186b_capScale t2

/-- Physical series-parallel AC impedance of a single-SKU network `T` with unit impedance `Z_unit`. -/
def m186b_spImpedance {K : Type u} [NonOrderedField K] (Z_unit : K) : m186b_SPNet → K
  | m186b_SPNet.unit => Z_unit
  | m186b_SPNet.ser t1 t2 => m186b_spImpedance Z_unit t1 + m186b_spImpedance Z_unit t2
  | m186b_SPNet.par t1 t2 =>
      (m186b_spImpedance Z_unit t1 * m186b_spImpedance Z_unit t2) /
      (m186b_spImpedance Z_unit t1 + m186b_spImpedance Z_unit t2)

/-- AC inductor impedance `j ω L = ComplexExt.I * ComplexExt.ofReal (ω * L)`. -/
def m186b_indImpedance {F : Type u} [OrderedField F] (ω L : F) : ComplexExt F :=
  ComplexExt.I * ComplexExt.ofReal (ω * L)

/-- AC capacitor impedance `1 / (j ω C) = ComplexExt.one / (ComplexExt.I * ComplexExt.ofReal (ω * C))`. -/
def m186b_capImpedance {F : Type u} [OrderedField F] (ω C : F) : ComplexExt F :=
  ComplexExt.one / (ComplexExt.I * ComplexExt.ofReal (ω * C))

private theorem p186b_I_ne_zero {F : Type u} [OrderedField F] :
    (ComplexExt.I : ComplexExt F) ≠ ComplexExt.zero := by
  intro h
  have him : (1 : F) = 0 := congrArg ComplexExt.im h
  exact ne_of_gt (OrderedField.zero_lt_one (F := F)) him

private theorem p186b_ofReal_ne_zero {F : Type u} [OrderedField F]
    {x : F} (hx : x ≠ 0) : ComplexExt.ofReal x ≠ ComplexExt.zero := by
  intro h
  exact hx (congrArg ComplexExt.re h)

private theorem p186b_ofReal_div {F : Type u} [OrderedField F]
    {x y : F} (hy : y ≠ 0) :
    ComplexExt.ofReal (x / y) = ComplexExt.ofReal x / ComplexExt.ofReal y := by
  apply (NonOrderedField.eq_div_iff_mul_eq (p186b_ofReal_ne_zero hy)).mpr
  rw [← ComplexExt.ofReal_mul y (x / y), NonOrderedField.mul_div_cancel_left x hy]

private theorem p186b_I_mul_I {F : Type u} [OrderedField F] :
    (ComplexExt.I : ComplexExt F) * ComplexExt.I = -ComplexExt.one := by
  apply ComplexExt.ext
  · show (0 : F) * 0 - (1 : F) * 1 = -(1 : F)
    rw [zero_mul (0 : F), one_mul (1 : F), sub_eq_add_neg (0 : F) (1 : F), zero_add (-(1 : F))]
  · show (0 : F) * 1 + (1 : F) * 0 = -(0 : F)
    rw [zero_mul (1 : F), mul_zero (1 : F), add_zero (0 : F)]
    exact (neg_zero (F := F)).symm

private theorem p186b_indScale_pos {F : Type u} [OrderedField F] :
    ∀ (t : m186b_SPNet), (0 : F) < m186b_indScale t
  | m186b_SPNet.unit => OrderedField.zero_lt_one
  | m186b_SPNet.ser t1 t2 => add_pos (p186b_indScale_pos t1) (p186b_indScale_pos t2)
  | m186b_SPNet.par t1 t2 =>
      p186b_div_pos (OrderedField.mul_pos (p186b_indScale_pos t1) (p186b_indScale_pos t2))
                    (add_pos (p186b_indScale_pos t1) (p186b_indScale_pos t2))

private theorem p186b_capScale_dual {F : Type u} [OrderedField F] :
    ∀ (t : m186b_SPNet), m186b_capScale (F := F) (m186b_dualNet t) = m186b_indScale t
  | m186b_SPNet.unit => rfl
  | m186b_SPNet.ser t1 t2 => by
    show m186b_capScale (m186b_dualNet t1) + m186b_capScale (m186b_dualNet t2) =
         m186b_indScale t1 + m186b_indScale t2
    rw [p186b_capScale_dual t1, p186b_capScale_dual t2]
  | m186b_SPNet.par t1 t2 => by
    show (m186b_capScale (m186b_dualNet t1) * m186b_capScale (m186b_dualNet t2)) /
         (m186b_capScale (m186b_dualNet t1) + m186b_capScale (m186b_dualNet t2)) =
         (m186b_indScale t1 * m186b_indScale t2) /
         (m186b_indScale t1 + m186b_indScale t2)
    rw [p186b_capScale_dual t1, p186b_capScale_dual t2]

private theorem p186b_indScale_dual_inv {F : Type u} [OrderedField F] :
    ∀ (t : m186b_SPNet), m186b_indScale (F := F) (m186b_dualNet t) = 1 / m186b_indScale t
  | m186b_SPNet.unit => (p186b_nof_div_one (1 : F)).symm
  | m186b_SPNet.ser t1 t2 => by
    show (m186b_indScale (m186b_dualNet t1) * m186b_indScale (m186b_dualNet t2)) /
         (m186b_indScale (m186b_dualNet t1) + m186b_indScale (m186b_dualNet t2)) =
         1 / (m186b_indScale t1 + m186b_indScale t2)
    rw [p186b_indScale_dual_inv t1, p186b_indScale_dual_inv t2]
    have h1 : m186b_indScale (F := F) t1 ≠ 0 := ne_of_gt (p186b_indScale_pos t1)
    have h2 : m186b_indScale (F := F) t2 ≠ 0 := ne_of_gt (p186b_indScale_pos t2)
    have h12 : m186b_indScale (F := F) t1 + m186b_indScale t2 ≠ 0 :=
      ne_of_gt (add_pos (p186b_indScale_pos t1) (p186b_indScale_pos t2))
    have hprod : m186b_indScale (F := F) t1 * m186b_indScale t2 ≠ 0 :=
      NonOrderedField.mul_ne_zero h1 h2
    rw [p186b_nof_div_mul_div h1 h2, p186b_nof_div_add_div h1 h2,
        one_mul (1 : F), one_mul (m186b_indScale t2), one_mul (m186b_indScale t1),
        add_comm (m186b_indScale t2) (m186b_indScale t1),
        p186b_nof_div_div hprod h12 hprod]
    apply (p186b_nof_div_eq_div_iff
            (NonOrderedField.mul_ne_zero hprod h12) h12).mpr
    rw [one_mul, one_mul]
  | m186b_SPNet.par t1 t2 => by
    show m186b_indScale (m186b_dualNet t1) + m186b_indScale (m186b_dualNet t2) =
         1 / ((m186b_indScale t1 * m186b_indScale t2) /
              (m186b_indScale t1 + m186b_indScale t2))
    rw [p186b_indScale_dual_inv t1, p186b_indScale_dual_inv t2]
    have h1 : m186b_indScale (F := F) t1 ≠ 0 := ne_of_gt (p186b_indScale_pos t1)
    have h2 : m186b_indScale (F := F) t2 ≠ 0 := ne_of_gt (p186b_indScale_pos t2)
    have h12 : m186b_indScale (F := F) t1 + m186b_indScale t2 ≠ 0 :=
      ne_of_gt (add_pos (p186b_indScale_pos t1) (p186b_indScale_pos t2))
    have hprod : m186b_indScale (F := F) t1 * m186b_indScale t2 ≠ 0 :=
      NonOrderedField.mul_ne_zero h1 h2
    rw [p186b_nof_div_add_div h1 h2, one_mul (m186b_indScale t2),
        one_mul (m186b_indScale t1), add_comm (m186b_indScale t2) (m186b_indScale t1),
        p186b_nof_one_div_div hprod h12]

private theorem p186b_spImpedance_hom {F : Type u} [OrderedField F]
    {Z_unit : ComplexExt F} (hZ : Z_unit ≠ ComplexExt.zero) :
    ∀ (t : m186b_SPNet),
      m186b_spImpedance Z_unit t = ComplexExt.ofReal (m186b_indScale t) * Z_unit
  | m186b_SPNet.unit => by
    show Z_unit = ComplexExt.one * Z_unit
    exact (NonOrderedField.one_mul Z_unit).symm
  | m186b_SPNet.ser t1 t2 => by
    show m186b_spImpedance Z_unit t1 + m186b_spImpedance Z_unit t2 =
         ComplexExt.ofReal (m186b_indScale t1 + m186b_indScale t2) * Z_unit
    rw [p186b_spImpedance_hom hZ t1, p186b_spImpedance_hom hZ t2,
        ComplexExt.ofReal_add, NonOrderedField.right_distrib]
  | m186b_SPNet.par t1 t2 => by
    show (m186b_spImpedance Z_unit t1 * m186b_spImpedance Z_unit t2) /
         (m186b_spImpedance Z_unit t1 + m186b_spImpedance Z_unit t2) =
         ComplexExt.ofReal
           ((m186b_indScale t1 * m186b_indScale t2) /
            (m186b_indScale t1 + m186b_indScale t2)) * Z_unit
    rw [p186b_spImpedance_hom hZ t1, p186b_spImpedance_hom hZ t2]
    have h12 : m186b_indScale (F := F) t1 + m186b_indScale t2 ≠ 0 :=
      ne_of_gt (add_pos (p186b_indScale_pos t1) (p186b_indScale_pos t2))
    have hsum_eq :
        ComplexExt.ofReal (m186b_indScale t1) * Z_unit +
        ComplexExt.ofReal (m186b_indScale t2) * Z_unit =
          ComplexExt.ofReal (m186b_indScale t1 + m186b_indScale t2) * Z_unit := by
      rw [← NonOrderedField.right_distrib, ← ComplexExt.ofReal_add]
    rw [hsum_eq]
    have hden_ne :
        ComplexExt.ofReal (m186b_indScale t1 + m186b_indScale t2) * Z_unit ≠
          ComplexExt.zero :=
      NonOrderedField.mul_ne_zero (p186b_ofReal_ne_zero h12) hZ
    apply (p186b_div_eq_iff hden_ne).mpr
    calc (ComplexExt.ofReal (m186b_indScale t1 + m186b_indScale t2) * Z_unit) *
           (ComplexExt.ofReal
             ((m186b_indScale t1 * m186b_indScale t2) /
              (m186b_indScale t1 + m186b_indScale t2)) * Z_unit)
      _ = (ComplexExt.ofReal (m186b_indScale t1 + m186b_indScale t2) *
           ComplexExt.ofReal
             ((m186b_indScale t1 * m186b_indScale t2) /
              (m186b_indScale t1 + m186b_indScale t2))) * (Z_unit * Z_unit) :=
        NonOrderedField.mul_mul_mul_comm _ _ _ _
      _ = ComplexExt.ofReal
            ((m186b_indScale t1 + m186b_indScale t2) *
             ((m186b_indScale t1 * m186b_indScale t2) /
              (m186b_indScale t1 + m186b_indScale t2))) * (Z_unit * Z_unit) := by
        rw [← ComplexExt.ofReal_mul]
      _ = ComplexExt.ofReal (m186b_indScale t1 * m186b_indScale t2) * (Z_unit * Z_unit) := by
        rw [NonOrderedField.mul_div_cancel_left _ h12]
      _ = (ComplexExt.ofReal (m186b_indScale t1) * ComplexExt.ofReal (m186b_indScale t2)) *
            (Z_unit * Z_unit) := by
        rw [ComplexExt.ofReal_mul]
      _ = (ComplexExt.ofReal (m186b_indScale t1) * Z_unit) *
            (ComplexExt.ofReal (m186b_indScale t2) * Z_unit) :=
        NonOrderedField.mul_mul_mul_comm _ _ _ _

/-- **Theorem 186.9 (`m186_capacitor_inductor_dual_unit_stock_cauer_isomorphism`)**:
    **Reactive Stock Duality Isomorphism & Resonant Frequency Invariance over `ComplexExt F`**:
    For nonzero angular frequency `ω ≠ 0` and nonzero unit stock reactive parts `L_stock ≠ 0, C_stock ≠ 0`
    and nonzero rational scale factors `p ≠ 0, q ≠ 0` over `[OrderedField F]`:
    1. **Single-SKU Inductor Series-Parallel Isomorphism**: for EVERY series-parallel topology `T : m186b_SPNet`,
       its physical AC impedance on `L_stock` equals `ComplexExt.I * ComplexExt.ofReal (ω * (m186b_indScale T * L_stock))`
       (and when `m186b_indScale T = p / q`, equals `ComplexExt.I * ComplexExt.ofReal (ω * (p / q) * L_stock)`),
    2. **Series-to-Parallel Topological Dual Capacitor Scaling**: dualizing every series branch to parallel
       and every parallel branch to series (`m186b_dualNet T`) on unit capacitor SKU `C_stock` scales effective
       capacitance by `m186b_capScale (m186b_dualNet T) = m186b_indScale T` (`(p / q) * C_stock`) and physical
       AC impedance by `1 / (i ω (p / q) C_stock)`,
    3. **Exact `L_eq * C_eq = L_stock * C_stock` & Resonant Frequency Invariance**: pairing any inductor
       network `L_eq = (p / q) * L_stock` with its reciprocal-scale capacitor network `C_eq = (q / p) * C_stock`
       satisfies `L_eq * C_eq = L_stock * C_stock` and `1 / (L_eq * C_eq) = 1 / (L_stock * C_stock)` identically,
       and at resonance `sq ω * (L_stock * C_stock) = 1` gives exact AC impedance cancellation
       `m186b_indImpedance ω L_eq + m186b_capImpedance ω C_eq = ComplexExt.zero` across all `(p / q)` impedance levels! -/
theorem m186_capacitor_inductor_dual_unit_stock_cauer_isomorphism
    {F : Type u} [OrderedField F]
    (ω L_stock C_stock p q : F)
    (hω : ω ≠ 0) (hL : L_stock ≠ 0) (hC : C_stock ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    (∀ (t : m186b_SPNet),
      m186b_spImpedance (m186b_indImpedance ω L_stock) t =
        ComplexExt.I * ComplexExt.ofReal (ω * (m186b_indScale t * L_stock)) ∧
      (m186b_indScale t = p / q →
        m186b_spImpedance (m186b_indImpedance ω L_stock) t =
          ComplexExt.I * ComplexExt.ofReal (ω * (p / q) * L_stock))) ∧
    (∀ (t : m186b_SPNet),
      m186b_capScale (F := F) (m186b_dualNet t) = m186b_indScale t ∧
      m186b_spImpedance (m186b_capImpedance ω C_stock) (m186b_dualNet t) =
        m186b_capImpedance ω (m186b_capScale (m186b_dualNet t) * C_stock) ∧
      (m186b_indScale t = p / q →
        m186b_capScale (F := F) (m186b_dualNet t) * C_stock = (p / q) * C_stock ∧
        m186b_spImpedance (m186b_capImpedance ω C_stock) (m186b_dualNet t) =
          ComplexExt.one / (ComplexExt.I * ComplexExt.ofReal (ω * (p / q) * C_stock)))) ∧
    (let L_eq : F := (p / q) * L_stock
     let C_eq : F := (q / p) * C_stock
     L_eq * C_eq = L_stock * C_stock ∧
     1 / (L_eq * C_eq) = 1 / (L_stock * C_stock) ∧
     (sq ω * (L_stock * C_stock) = 1 →
       m186b_indImpedance ω L_eq + m186b_capImpedance ω C_eq = ComplexExt.zero)) := by
  have hωL : ω * L_stock ≠ 0 := NonOrderedField.mul_ne_zero hω hL
  have hωC : ω * C_stock ≠ 0 := NonOrderedField.mul_ne_zero hω hC
  have hZL_ne : m186b_indImpedance ω L_stock ≠ ComplexExt.zero :=
    NonOrderedField.mul_ne_zero p186b_I_ne_zero (p186b_ofReal_ne_zero hωL)
  have hYC_den_ne : ComplexExt.I * ComplexExt.ofReal (ω * C_stock) ≠ ComplexExt.zero :=
    NonOrderedField.mul_ne_zero p186b_I_ne_zero (p186b_ofReal_ne_zero hωC)
  have hZC_ne : m186b_capImpedance ω C_stock ≠ ComplexExt.zero :=
    p186b_nof_div_ne_zero NonOrderedField.one_ne_zero hYC_den_ne
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have h_hom :
        m186b_spImpedance (m186b_indImpedance ω L_stock) t =
          ComplexExt.I * ComplexExt.ofReal (ω * (m186b_indScale t * L_stock)) := by
      rw [p186b_spImpedance_hom hZL_ne t]
      unfold m186b_indImpedance
      calc ComplexExt.ofReal (m186b_indScale t) * (ComplexExt.I * ComplexExt.ofReal (ω * L_stock))
        _ = ComplexExt.I * (ComplexExt.ofReal (m186b_indScale t) * ComplexExt.ofReal (ω * L_stock)) := by
          rw [← NonOrderedField.mul_assoc,
              NonOrderedField.mul_comm (ComplexExt.ofReal (m186b_indScale t)) ComplexExt.I,
              NonOrderedField.mul_assoc]
        _ = ComplexExt.I * ComplexExt.ofReal (m186b_indScale t * (ω * L_stock)) := by
          rw [← ComplexExt.ofReal_mul]
        _ = ComplexExt.I * ComplexExt.ofReal (ω * (m186b_indScale t * L_stock)) := by
          have hreal : m186b_indScale t * (ω * L_stock) = ω * (m186b_indScale t * L_stock) := by
            rw [← mul_assoc (m186b_indScale t) ω L_stock,
                mul_comm (m186b_indScale t) ω,
                mul_assoc ω (m186b_indScale t) L_stock]
          rw [hreal]
    refine ⟨h_hom, ?_⟩
    intro hpq
    rw [h_hom, hpq, mul_assoc ω (p / q) L_stock]
  · intro t
    have h_cap_dual : m186b_capScale (F := F) (m186b_dualNet t) = m186b_indScale t :=
      p186b_capScale_dual t
    have h_alpha_ne : m186b_indScale (F := F) t ≠ 0 := ne_of_gt (p186b_indScale_pos t)
    have h_sp_cap :
        m186b_spImpedance (m186b_capImpedance ω C_stock) (m186b_dualNet t) =
          m186b_capImpedance ω (m186b_capScale (m186b_dualNet t) * C_stock) := by
      rw [p186b_spImpedance_hom hZC_ne (m186b_dualNet t),
          p186b_indScale_dual_inv t, h_cap_dual]
      unfold m186b_capImpedance
      rw [p186b_ofReal_div h_alpha_ne]
      have h_of_alpha_ne : ComplexExt.ofReal (m186b_indScale t) ≠ ComplexExt.zero :=
        p186b_ofReal_ne_zero h_alpha_ne
      calc (ComplexExt.ofReal (1 : F) / ComplexExt.ofReal (m186b_indScale t)) *
             (ComplexExt.one / (ComplexExt.I * ComplexExt.ofReal (ω * C_stock)))
        _ = (ComplexExt.one * ComplexExt.one) /
              (ComplexExt.ofReal (m186b_indScale t) *
               (ComplexExt.I * ComplexExt.ofReal (ω * C_stock))) :=
          p186b_nof_div_mul_div h_of_alpha_ne hYC_den_ne
        _ = ComplexExt.one /
              (ComplexExt.I * ComplexExt.ofReal (ω * (m186b_indScale t * C_stock))) := by
          have h11 : (ComplexExt.one : ComplexExt F) * ComplexExt.one = ComplexExt.one :=
            NonOrderedField.one_mul ComplexExt.one
          have hden_rearr :
              ComplexExt.ofReal (m186b_indScale t) *
                (ComplexExt.I * ComplexExt.ofReal (ω * C_stock)) =
              ComplexExt.I * ComplexExt.ofReal (ω * (m186b_indScale t * C_stock)) := by
            calc ComplexExt.ofReal (m186b_indScale t) *
                   (ComplexExt.I * ComplexExt.ofReal (ω * C_stock))
              _ = ComplexExt.I *
                    (ComplexExt.ofReal (m186b_indScale t) * ComplexExt.ofReal (ω * C_stock)) := by
                rw [← NonOrderedField.mul_assoc,
                    NonOrderedField.mul_comm (ComplexExt.ofReal (m186b_indScale t)) ComplexExt.I,
                    NonOrderedField.mul_assoc]
              _ = ComplexExt.I * ComplexExt.ofReal (m186b_indScale t * (ω * C_stock)) := by
                rw [← ComplexExt.ofReal_mul]
              _ = ComplexExt.I * ComplexExt.ofReal (ω * (m186b_indScale t * C_stock)) := by
                rw [← mul_assoc (m186b_indScale t) ω C_stock,
                    mul_comm (m186b_indScale t) ω,
                    mul_assoc ω (m186b_indScale t) C_stock]
          rw [h11, hden_rearr]
    refine ⟨h_cap_dual, h_sp_cap, ?_⟩
    intro hpq
    refine ⟨by rw [h_cap_dual, hpq], ?_⟩
    rw [h_sp_cap, h_cap_dual, hpq]
    unfold m186b_capImpedance
    rw [mul_assoc ω (p / q) C_stock]
  · have h_prod : ((p / q) * L_stock) * ((q / p) * C_stock) = L_stock * C_stock := by
      calc ((p / q) * L_stock) * ((q / p) * C_stock)
        _ = ((p / q) * (q / p)) * (L_stock * C_stock) :=
          NonOrderedField.mul_mul_mul_comm (p / q) L_stock (q / p) C_stock
        _ = ((p * q) / (q * p)) * (L_stock * C_stock) := by
          rw [p186b_nof_div_mul_div hq hp]
        _ = ((p * q) / (p * q)) * (L_stock * C_stock) := by
          rw [mul_comm q p]
        _ = 1 * (L_stock * C_stock) := by
          rw [p186b_nof_div_self (NonOrderedField.mul_ne_zero hp hq)]
        _ = L_stock * C_stock := one_mul (L_stock * C_stock)
    refine ⟨h_prod, by rw [h_prod], ?_⟩
    intro h_res
    unfold m186b_indImpedance m186b_capImpedance
    have hqp_ne : q / p ≠ 0 := p186b_nof_div_ne_zero hq hp
    have hωCeq_ne : ω * ((q / p) * C_stock) ≠ 0 :=
      NonOrderedField.mul_ne_zero hω (NonOrderedField.mul_ne_zero hqp_ne hC)
    have hden_ne :
        ComplexExt.I * ComplexExt.ofReal (ω * ((q / p) * C_stock)) ≠ ComplexExt.zero :=
      NonOrderedField.mul_ne_zero p186b_I_ne_zero (p186b_ofReal_ne_zero hωCeq_ne)
    apply NonOrderedField.eq_of_mul_left_cancel hden_ne
    have h_rhs_zero :
        (ComplexExt.I * ComplexExt.ofReal (ω * ((q / p) * C_stock))) * ComplexExt.zero =
          ComplexExt.zero :=
      NonOrderedField.mul_zero (ComplexExt.I * ComplexExt.ofReal (ω * ((q / p) * C_stock)))
    rw [NonOrderedField.left_distrib,
        NonOrderedField.mul_div_cancel_left ComplexExt.one hden_ne,
        h_rhs_zero]
    have h_mul_terms :
        (ComplexExt.I * ComplexExt.ofReal (ω * ((q / p) * C_stock))) *
          (ComplexExt.I * ComplexExt.ofReal (ω * ((p / q) * L_stock))) =
          -ComplexExt.one := by
      have h_real_prod :
          (ω * ((q / p) * C_stock)) * (ω * ((p / q) * L_stock)) = 1 := by
        calc (ω * ((q / p) * C_stock)) * (ω * ((p / q) * L_stock))
          _ = (ω * ω) * (((q / p) * C_stock) * ((p / q) * L_stock)) :=
            NonOrderedField.mul_mul_mul_comm ω ((q / p) * C_stock) ω ((p / q) * L_stock)
          _ = sq ω * (((p / q) * L_stock) * ((q / p) * C_stock)) := by
            unfold sq
            rw [mul_comm ((q / p) * C_stock) ((p / q) * L_stock)]
          _ = sq ω * (L_stock * C_stock) := by rw [h_prod]
          _ = 1 := h_res
      calc (ComplexExt.I * ComplexExt.ofReal (ω * ((q / p) * C_stock))) *
             (ComplexExt.I * ComplexExt.ofReal (ω * ((p / q) * L_stock)))
        _ = (ComplexExt.I * ComplexExt.I) *
              (ComplexExt.ofReal (ω * ((q / p) * C_stock)) *
               ComplexExt.ofReal (ω * ((p / q) * L_stock))) :=
          NonOrderedField.mul_mul_mul_comm _ _ _ _
        _ = (-ComplexExt.one) *
              ComplexExt.ofReal ((ω * ((q / p) * C_stock)) * (ω * ((p / q) * L_stock))) := by
          rw [p186b_I_mul_I, ← ComplexExt.ofReal_mul]
        _ = (-ComplexExt.one) * ComplexExt.one := by
          rw [h_real_prod]
          rfl
        _ = -ComplexExt.one := NonOrderedField.mul_one (-ComplexExt.one)
    rw [h_mul_terms]
    exact NonOrderedField.neg_add_cancel ComplexExt.one

-- ============================================================================
-- 6. Theorem 186.10: Single-SKU R-2R Stock Ladder DAC Bottom-Up KCL & Binary Superposition
-- ============================================================================

/-- Single-SKU `2R` resistor branch constructed purely from two unit stock resistors `R_stock` in series. -/
def m186b_twoUnitSeries {K : Type u} [NonOrderedField K] (R_stock : K) : K :=
  R_stock + R_stock

/-- Bottom-up nodal KCL equation at an `R-2R` ladder node connecting upstream `(V_prev, R_prev)`
    through series unit stock rung `R_stock` and bit voltage `V_bit` through two-in-series leg `R_stock + R_stock`,
    delivering external port current `I_out`. -/
def m186b_r2rStageKCL {K : Type u} [NonOrderedField K]
    (R_stock R_prev V_prev V_bit V_node I_out : K) : Prop :=
  (V_prev - V_node) / (R_prev + R_stock) +
    (V_bit - V_node) / m186b_twoUnitSeries R_stock = I_out

/-- Recursive stage-by-stage Thevenin output resistance of an `N`-stage single-SKU `R-2R` ladder
    (`R_th(0) = R_stock`, `R_th(n+1) = (R_th(n) + R_stock) || (R_stock + R_stock)`). -/
def m186b_r2rRth {K : Type u} [NonOrderedField K] (R_stock : K) : Nat → K
  | 0 => R_stock
  | n + 1 =>
      let rLeft := m186b_r2rRth R_stock n + R_stock
      let rBit := m186b_twoUnitSeries R_stock
      (rLeft * rBit) / (rLeft + rBit)

/-- Binary power `((1 : K) + 1)^n` over any `[NonOrderedField K]`. -/
def m186b_pow2 {K : Type u} [NonOrderedField K] : Nat → K
  | 0 => 1
  | n + 1 => ((1 : K) + 1) * m186b_pow2 n

/-- Recursive stage-by-stage open-circuit Thevenin output voltage of an `N`-bit single-SKU `R-2R` ladder. -/
def m186b_r2rVth {K : Type u} [NonOrderedField K] : (N : Nat) → (Fin N → K) → K
  | 0, _ => 0
  | n + 1, vBits =>
      (m186b_r2rVth n (fun i => vBits (castSuccFin i)) + vBits (lastFin n)) / ((1 : K) + 1)

/-- Closed-form one-pass binary-weighted superposition voltage `(∑_{i < N} 2^i * vBits_i) / 2^N`. -/
def m186b_r2rBinarySuperposition {K : Type u} [NonOrderedField K]
    (N : Nat) (vBits : Fin N → K) : K :=
  m175_nof_finSum N (fun i => m186b_pow2 i.val * vBits i) / m186b_pow2 N

private theorem p186b_two_mul {K : Type u} [NonOrderedField K] (x : K) :
    ((1 : K) + 1) * x = x + x := by
  rw [NonOrderedField.right_distrib 1 1 x, p186b_nof_one_mul x]

private theorem p186b_pow2_ne_zero {K : Type u} [NonOrderedField K]
    (h2 : (1 : K) + 1 ≠ 0) : ∀ (n : Nat), m186b_pow2 (K := K) n ≠ 0
  | 0 => NonOrderedField.one_ne_zero
  | n + 1 => by
    show ((1 : K) + 1) * m186b_pow2 (K := K) n ≠ 0
    exact NonOrderedField.mul_ne_zero h2 (p186b_pow2_ne_zero h2 n)

private theorem p186b_r2rRth_invariant {K : Type u} [NonOrderedField K]
    {R_stock : K} (h2 : (1 : K) + 1 ≠ 0) (hR : R_stock ≠ 0) :
    ∀ (N : Nat), m186b_r2rRth R_stock N = R_stock
  | 0 => rfl
  | n + 1 => by
    show ((m186b_r2rRth R_stock n + R_stock) * m186b_twoUnitSeries R_stock) /
         ((m186b_r2rRth R_stock n + R_stock) + m186b_twoUnitSeries R_stock) = R_stock
    rw [p186b_r2rRth_invariant h2 hR n]
    unfold m186b_twoUnitSeries
    have h2R_eq : R_stock + R_stock = ((1 : K) + 1) * R_stock :=
      (p186b_two_mul R_stock).symm
    have h2R_ne : R_stock + R_stock ≠ 0 := by
      rw [h2R_eq]
      exact NonOrderedField.mul_ne_zero h2 hR
    have hden_eq :
        (R_stock + R_stock) + (R_stock + R_stock) =
          ((1 : K) + 1) * (R_stock + R_stock) :=
      (p186b_two_mul (R_stock + R_stock)).symm
    have hden_ne : (R_stock + R_stock) + (R_stock + R_stock) ≠ 0 := by
      rw [hden_eq]
      exact NonOrderedField.mul_ne_zero h2 h2R_ne
    apply (p186b_div_eq_iff hden_ne).mpr
    calc ((R_stock + R_stock) + (R_stock + R_stock)) * R_stock
      _ = (((1 : K) + 1) * (R_stock + R_stock)) * R_stock := by rw [hden_eq]
      _ = (R_stock + R_stock) * (((1 : K) + 1) * R_stock) := by
        rw [NonOrderedField.mul_comm ((1 : K) + 1) (R_stock + R_stock),
            NonOrderedField.mul_assoc (R_stock + R_stock) ((1 : K) + 1) R_stock]
      _ = (R_stock + R_stock) * (R_stock + R_stock) := by rw [← h2R_eq]

private theorem p186b_r2r_kcl_iff {K : Type u} [NonOrderedField K]
    {R_stock : K} (h2 : (1 : K) + 1 ≠ 0) (hR : R_stock ≠ 0)
    (V_prev V_bit V_node I_out : K) :
    m186b_r2rStageKCL R_stock R_stock V_prev V_bit V_node I_out ↔
      V_node = (V_prev + V_bit) / ((1 : K) + 1) - R_stock * I_out := by
  unfold m186b_r2rStageKCL m186b_twoUnitSeries
  have h2R_eq : R_stock + R_stock = ((1 : K) + 1) * R_stock :=
    (p186b_two_mul R_stock).symm
  have h2R_ne : R_stock + R_stock ≠ 0 := by
    rw [h2R_eq]
    exact NonOrderedField.mul_ne_zero h2 hR
  have hsum_num :
      (V_prev - V_node) + (V_bit - V_node) =
        (V_prev + V_bit) - ((1 : K) + 1) * V_node := by
    rw [p186b_two_mul V_node, NonOrderedField.sub_def V_prev V_node,
        NonOrderedField.sub_def V_bit V_node,
        NonOrderedField.add_add_add_comm V_prev (-V_node) V_bit (-V_node),
        ← p186b_nof_neg_add V_node V_node,
        ← NonOrderedField.sub_def (V_prev + V_bit) (V_node + V_node)]
  rw [p186b_nof_div_add_div_same (V_prev - V_node) (V_bit - V_node) (R_stock + R_stock),
      hsum_num]
  constructor
  · intro hkcl
    have hmul :
        (V_prev + V_bit) - ((1 : K) + 1) * V_node = (R_stock + R_stock) * I_out := by
      have h1 : (R_stock + R_stock) *
          (((V_prev + V_bit) - ((1 : K) + 1) * V_node) / (R_stock + R_stock)) =
          (R_stock + R_stock) * I_out := by
        rw [hkcl]
      rw [NonOrderedField.mul_div_cancel_left _ h2R_ne] at h1
      exact h1
    apply p186b_nof_eq_sub_iff_add_eq.mpr
    apply NonOrderedField.eq_of_mul_left_cancel h2
    calc ((1 : K) + 1) * (V_node + R_stock * I_out)
      _ = ((1 : K) + 1) * V_node + ((1 : K) + 1) * (R_stock * I_out) :=
        NonOrderedField.left_distrib _ _ _
      _ = ((1 : K) + 1) * V_node + (R_stock + R_stock) * I_out := by
        rw [← NonOrderedField.mul_assoc ((1 : K) + 1) R_stock I_out, ← h2R_eq]
      _ = ((1 : K) + 1) * V_node + ((V_prev + V_bit) - ((1 : K) + 1) * V_node) := by
        rw [← hmul]
      _ = V_prev + V_bit := by
        rw [NonOrderedField.add_comm (((1 : K) + 1) * V_node) _,
            p186b_nof_sub_add_cancel]
      _ = ((1 : K) + 1) * ((V_prev + V_bit) / ((1 : K) + 1)) :=
        (NonOrderedField.mul_div_cancel_left (V_prev + V_bit) h2).symm
  · intro hv
    have h_add : V_node + R_stock * I_out = (V_prev + V_bit) / ((1 : K) + 1) :=
      p186b_nof_eq_sub_iff_add_eq.mp hv
    have h_mul2 :
        ((1 : K) + 1) * V_node + (R_stock + R_stock) * I_out = V_prev + V_bit := by
      calc ((1 : K) + 1) * V_node + (R_stock + R_stock) * I_out
        _ = ((1 : K) + 1) * V_node + (((1 : K) + 1) * R_stock) * I_out := by rw [h2R_eq]
        _ = ((1 : K) + 1) * (V_node + R_stock * I_out) := by
          rw [NonOrderedField.mul_assoc ((1 : K) + 1) R_stock I_out,
              ← NonOrderedField.left_distrib]
        _ = ((1 : K) + 1) * ((V_prev + V_bit) / ((1 : K) + 1)) := by rw [h_add]
        _ = V_prev + V_bit := NonOrderedField.mul_div_cancel_left _ h2
    have h_sub :
        (V_prev + V_bit) - ((1 : K) + 1) * V_node = (R_stock + R_stock) * I_out := by
      rw [← h_mul2]
      exact p186b_nof_add_sub_cancel_left (((1 : K) + 1) * V_node) ((R_stock + R_stock) * I_out)
    apply (p186b_div_eq_iff h2R_ne).mpr
    exact h_sub.symm

private theorem p186b_finSum_div_const {K : Type u} [NonOrderedField K]
    (c : K) : ∀ (N : Nat) (f : Fin N → K),
      m175_nof_finSum N f / c = m175_nof_finSum N (fun i => f i / c)
  | 0, _ => by
    show (0 : K) / c = 0
    exact p186b_nof_zero_div c
  | n + 1, f => by
    show (m175_nof_finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) / c =
         m175_nof_finSum n (fun i => f (castSuccFin i) / c) + f (lastFin n) / c
    rw [← p186b_nof_div_add_div_same, p186b_finSum_div_const c n (fun i => f (castSuccFin i))]

private theorem p186b_r2rVth_superposition {K : Type u} [NonOrderedField K]
    (h2 : (1 : K) + 1 ≠ 0) :
    ∀ (N : Nat) (vBits : Fin N → K),
      m186b_r2rVth N vBits = m186b_r2rBinarySuperposition N vBits
  | 0, _ => by
    unfold m186b_r2rVth m186b_r2rBinarySuperposition m175_nof_finSum m186b_pow2
    exact (p186b_nof_zero_div (1 : K)).symm
  | n + 1, vBits => by
    show (m186b_r2rVth n (fun i => vBits (castSuccFin i)) + vBits (lastFin n)) / ((1 : K) + 1) =
         m175_nof_finSum (n + 1) (fun i => m186b_pow2 i.val * vBits i) / m186b_pow2 (n + 1)
    rw [p186b_r2rVth_superposition h2 n (fun i => vBits (castSuccFin i))]
    unfold m186b_r2rBinarySuperposition
    have hpow_ne : m186b_pow2 (K := K) n ≠ 0 := p186b_pow2_ne_zero h2 n
    rw [p186b_nof_div_add hpow_ne,
        p186b_nof_div_div_right hpow_ne h2]
    have hden_comm : m186b_pow2 (K := K) n * ((1 : K) + 1) = m186b_pow2 (n + 1) := by
      show m186b_pow2 n * ((1 : K) + 1) = ((1 : K) + 1) * m186b_pow2 n
      exact NonOrderedField.mul_comm (m186b_pow2 n) ((1 : K) + 1)
    have hnum_eq :
        m175_nof_finSum n (fun i => m186b_pow2 i.val * vBits (castSuccFin i)) +
          vBits (lastFin n) * m186b_pow2 n =
        m175_nof_finSum (n + 1) (fun i => m186b_pow2 i.val * vBits i) := by
      show m175_nof_finSum n (fun i => m186b_pow2 i.val * vBits (castSuccFin i)) +
             vBits (lastFin n) * m186b_pow2 n =
           m175_nof_finSum n (fun i => m186b_pow2 (castSuccFin i).val * vBits (castSuccFin i)) +
             m186b_pow2 (lastFin n).val * vBits (lastFin n)
      have hlast : vBits (lastFin n) * m186b_pow2 n =
                   m186b_pow2 (lastFin n).val * vBits (lastFin n) :=
        NonOrderedField.mul_comm (vBits (lastFin n)) (m186b_pow2 n)
      have hsum_cast :
          m175_nof_finSum n (fun i => m186b_pow2 i.val * vBits (castSuccFin i)) =
          m175_nof_finSum n (fun i => m186b_pow2 (castSuccFin i).val * vBits (castSuccFin i)) :=
        m175_nof_finSum_congr (fun _ => rfl)
      rw [hsum_cast, hlast]
    rw [hden_comm, hnum_eq]

/-- **Theorem 186.10 (`m186_r2r_ladder_single_ratio_stock_dac_exact_binary_superposition`)**:
    **Single-SKU `R-2R` Stock Ladder DAC Stage-Invariant Resistance & Binary Superposition**:
    Over ANY `[NonOrderedField K]` with `(1 : K) + 1 ≠ 0` and single unit stock resistor `R_stock ≠ 0`
    (realizing every `2R` leg as `m186b_twoUnitSeries R_stock = R_stock + R_stock` two-in-series):
    1. **Exact Stage-Invariant Single-SKU Output Resistance**: `m186b_r2rRth R_stock N = R_stock`
       holds for EVERY bit-width `N : Nat` with zero iterative resistor tuning,
    2. **Bottom-Up Nodal KCL Port Law at Every Stage `n : Nat`**: nodal KCL at stage `n + 1` holds
       if and only if `V_node = (V_prev + V_bit) / ((1 : K) + 1) - R_stock * I_out`,
    3. **Exact One-Pass Binary-Weighted Open-Circuit Superposition**: for every `N : Nat` and bit-rail
       vector `vBits : Fin N → K`,
       `m186b_r2rVth N vBits = (∑_{i < N} 2^i * vBits_i) / 2^N = ∑_{i < N} (2^i / 2^N) * vBits_i`,
    4. **Exact Full-Ladder Terminal Load KCL Transfer**: at terminal stage `N + 1` under arbitrary load
       current `I_out`, nodal KCL yields `V_out = m186b_r2rBinarySuperposition (N + 1) vBits - R_stock * I_out`! -/
theorem m186_r2r_ladder_single_ratio_stock_dac_exact_binary_superposition
    {K : Type u} [NonOrderedField K]
    (R_stock : K) (h2 : (1 : K) + 1 ≠ 0) (hR : R_stock ≠ 0) :
    (∀ (N : Nat), m186b_r2rRth R_stock N = R_stock) ∧
    (∀ (n : Nat) (V_prev V_bit V_node I_out : K),
      m186b_r2rStageKCL R_stock (m186b_r2rRth R_stock n) V_prev V_bit V_node I_out ↔
        V_node = (V_prev + V_bit) / ((1 : K) + 1) - R_stock * I_out) ∧
    (∀ (N : Nat) (vBits : Fin N → K),
      m186b_r2rVth N vBits = m186b_r2rBinarySuperposition N vBits ∧
      m186b_r2rVth N vBits =
        m175_nof_finSum N (fun i => (m186b_pow2 i.val / m186b_pow2 N) * vBits i)) ∧
    (∀ (N : Nat) (vBits : Fin (N + 1) → K) (V_out I_out : K),
      m186b_r2rStageKCL R_stock (m186b_r2rRth R_stock N)
        (m186b_r2rVth N (fun i => vBits (castSuccFin i)))
        (vBits (lastFin N)) V_out I_out ↔
        V_out = m186b_r2rBinarySuperposition (N + 1) vBits - R_stock * I_out) := by
  refine ⟨p186b_r2rRth_invariant h2 hR, ?_, ?_, ?_⟩
  · intro n V_prev V_bit V_node I_out
    rw [p186b_r2rRth_invariant h2 hR n]
    exact p186b_r2r_kcl_iff h2 hR V_prev V_bit V_node I_out
  · intro N vBits
    have hsup := p186b_r2rVth_superposition h2 N vBits
    refine ⟨hsup, ?_⟩
    rw [hsup]
    unfold m186b_r2rBinarySuperposition
    rw [p186b_finSum_div_const (m186b_pow2 N) N (fun i => m186b_pow2 i.val * vBits i)]
    apply m175_nof_finSum_congr
    intro i
    have hpowN : m186b_pow2 (K := K) N ≠ 0 := p186b_pow2_ne_zero h2 N
    calc (m186b_pow2 i.val * vBits i) / m186b_pow2 N
      _ = (m186b_pow2 i.val * vBits i) / (m186b_pow2 N * 1) := by
        rw [p186b_nof_mul_one (m186b_pow2 N)]
      _ = (m186b_pow2 i.val / m186b_pow2 N) * (vBits i / 1) :=
        (p186b_nof_div_mul_div hpowN NonOrderedField.one_ne_zero).symm
      _ = (m186b_pow2 i.val / m186b_pow2 N) * vBits i := by
        rw [p186b_nof_div_one (vBits i)]
  · intro N vBits V_out I_out
    rw [p186b_r2rRth_invariant h2 hR N]
    have hkcl :=
      p186b_r2r_kcl_iff h2 hR
        (m186b_r2rVth N (fun i => vBits (castSuccFin i)))
        (vBits (lastFin N)) V_out I_out
    have hvth :
        (m186b_r2rVth N (fun i => vBits (castSuccFin i)) + vBits (lastFin N)) / ((1 : K) + 1) =
          m186b_r2rBinarySuperposition (N + 1) vBits :=
      p186b_r2rVth_superposition h2 (N + 1) vBits
    rw [hvth] at hkcl
    exact hkcl

end M186PartBEuclideanCauerUnitStockSynthesis
-- END M186 PART B

-- BEGIN M186 PART C
section M186PartCParasiticPreAbsorptionAndKelvinInvariance

/-!
================================================================================
MODULE 186 — PART C (`Theorems 186.11–186.15`):
ALGEBRAIC PARASITIC PRE-ABSORPTION (`r_L`, `r_C`, `C_shunt`), DARLINGTON
UNIFORM-LOSS (`d = r/L = g/C`) POLE PRE-WARPING, ALL-FREQUENCY COMPENSATED
PROBE ATTENUATORS, FOUR-WIRE KELVIN LEAD/CONTACT INVARIANCE & BALANCED
DIFFERENTIAL COMMON-MODE / BILINEAR MISMATCH REJECTION
================================================================================
Resolves Root Cause #3 of Iterative Circuit Design: Real-World Component and
Interconnect Parasitics (Inductor Winding DCR `r_L`, Capacitor ESR `r_C`,
Input/Load Shunt Capacitance `C_2`, Force/Sense Lead & Contact Resistance, and
Common-Mode Trace / Supply / Thermal Drift).
================================================================================
-/

/-! ### Private Constructive Field & Complex Helpers (`p186c_*`) -/

private theorem p186c_nof_zero_add {K : Type u} [NonOrderedField K] (a : K) : (0 : K) + a = a :=
  NonOrderedField.zero_add a

private theorem p186c_nof_add_zero {K : Type u} [NonOrderedField K] (a : K) : a + (0 : K) = a :=
  NonOrderedField.add_zero a

private theorem p186c_nof_add_neg_cancel {K : Type u} [NonOrderedField K] (a : K) :
    a + (-a) = (0 : K) :=
  NonOrderedField.add_neg_cancel a

private theorem p186c_nof_one_mul {K : Type u} [NonOrderedField K] (a : K) : (1 : K) * a = a :=
  NonOrderedField.one_mul a

private theorem p186c_complex_one_mul {F : Type u} [OrderedField F] (z : ComplexExt F) :
    ComplexExt.one * z = z :=
  NonOrderedField.one_mul z

private theorem p186c_complex_mul_one {F : Type u} [OrderedField F] (z : ComplexExt F) :
    z * ComplexExt.one = z :=
  NonOrderedField.mul_one z

private theorem p186c_div_mul_cancel {K : Type u} [NonOrderedField K] (a : K) {b : K}
    (hb : b ≠ 0) : (a / b) * b = a := by
  rw [NonOrderedField.mul_comm (a / b) b]
  exact NonOrderedField.mul_div_cancel_left a hb

private theorem p186c_zero_sub {F : Type u} [OrderedField F] (x : F) : (0 : F) - x = -x := by
  rw [sub_eq_add_neg, zero_add]

private theorem p186c_two_pos {F : Type u} [OrderedField F] : (0 : F) < (2 : F) :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p186c_two_ne_zero {F : Type u} [OrderedField F] : (2 : F) ≠ 0 :=
  ne_of_gt p186c_two_pos

private theorem p186c_two_mul {K : Type u} [NonOrderedField K] (x : K) :
    (2 : K) * x = x + x := by
  show ((1 : K) + 1) * x = x + x
  rw [NonOrderedField.right_distrib, p186c_nof_one_mul]

private theorem p186c_add_sub_cancel {K : Type u} [NonOrderedField K] (a b : K) :
    a + (b - a) = b :=
  calc a + (b - a)
    _ = a + (b + (-a)) := by rw [NonOrderedField.sub_def]
    _ = a + ((-a) + b) := by rw [NonOrderedField.add_comm b (-a)]
    _ = (a + (-a)) + b := (NonOrderedField.add_assoc a (-a) b).symm
    _ = (0 : K) + b := by rw [p186c_nof_add_neg_cancel a]
    _ = b := p186c_nof_zero_add b

private theorem p186c_sub_add_cancel {K : Type u} [NonOrderedField K] (a b : K) :
    (a - b) + b = a := by
  rw [NonOrderedField.add_comm (a - b) b]
  exact p186c_add_sub_cancel b a

private theorem p186c_add_sub_cancel_right {K : Type u} [NonOrderedField K] (a b : K) :
    (a + b) - b = a :=
  calc (a + b) - b
    _ = a + (b + (-b)) := by rw [NonOrderedField.sub_def, NonOrderedField.add_assoc]
    _ = a + (0 : K) := by rw [p186c_nof_add_neg_cancel b]
    _ = a := p186c_nof_add_zero a

private theorem p186c_sub_pos_of_lt {F : Type u} [OrderedField F] {a b : F} (h : a < b) :
    (0 : F) < b - a := by
  have h1 : (-a) + a < (-a) + b := OrderedField.add_lt_add_left h (-a)
  rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
  exact h1

private theorem p186c_sub_nonneg_of_le {F : Type u} [OrderedField F] {a b : F} (h : a ≤ b) :
    (0 : F) ≤ b - a := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (p186c_sub_pos_of_lt hlt)
  | inr heq =>
    rw [heq, sub_self]
    exact le_refl 0

private theorem p186c_inv_pos_of_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) :
    (0 : F) < inv a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  cases OrderedField.lt_trichotomy 0 (inv a) with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl heq0 =>
      have h10 : (1 : F) = 0 := by
        calc (1 : F)
          _ = a * inv a := (mul_inv_cancel ha_ne).symm
          _ = a * 0 := by rw [← heq0]
          _ = 0 := mul_zero a
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h10)
    | inr hneg =>
      have hn : (0 : F) < -(inv a) := neg_pos_of_neg hneg
      have hm : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha hn
      rw [mul_neg, mul_inv_cancel ha_ne] at hm
      have h1lt0 : (1 : F) < 0 := by
        have hstep := OrderedField.add_lt_add_left hm 1
        rw [add_zero, add_neg_cancel] at hstep
        exact hstep
      exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans OrderedField.zero_lt_one h1lt0))

private theorem p186c_div_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p186c_inv_pos_of_pos hb)

private theorem p186c_mul_lt_mul_left {F : Type u} [OrderedField F] {a b c : F}
    (hc : (0 : F) < c) (hab : a < b) : c * a < c * b := by
  have hd : (0 : F) < c * (b - a) := OrderedField.mul_pos hc (p186c_sub_pos_of_lt hab)
  rw [mul_sub] at hd
  have hstep := OrderedField.add_lt_add_left hd (c * a)
  rw [add_zero, add_comm (c * a) (c * b - c * a), p186c_sub_add_cancel] at hstep
  exact hstep

private theorem p186c_I_mul_ofReal {F : Type u} [OrderedField F] (b : F) :
    ComplexExt.I * ComplexExt.ofReal b = ⟨0, b⟩ := by
  apply ComplexExt.ext
  · show (0 : F) * b - (1 : F) * 0 = 0
    rw [zero_mul, mul_zero, sub_self]
  · show (0 : F) * 0 + (1 : F) * b = b
    rw [zero_mul, one_mul, zero_add]

private theorem p186c_ofReal_add_I_mul_ofReal {F : Type u} [OrderedField F] (a b : F) :
    ComplexExt.ofReal a + ComplexExt.I * ComplexExt.ofReal b = ⟨a, b⟩ := by
  rw [p186c_I_mul_ofReal]
  exact ComplexExt.ext (add_zero a) (zero_add b)

private theorem p186c_ofReal_sub_I_mul_ofReal {F : Type u} [OrderedField F] (a b : F) :
    ComplexExt.ofReal a - ComplexExt.I * ComplexExt.ofReal b = ⟨a, -b⟩ := by
  rw [p186c_I_mul_ofReal]
  apply ComplexExt.ext
  · exact sub_zero a
  · show (0 : F) - b = -b
    rw [sub_eq_add_neg, zero_add]

private theorem p186c_complex_ne_zero_of_re_ne_zero {F : Type u} [OrderedField F]
    {z : ComplexExt F} (h : z.re ≠ 0) : z ≠ ComplexExt.zero :=
  fun hz => h (congrArg ComplexExt.re hz)


/-! ### Theorem 186.11 (`T186.11`): Lossy LC ESR/DCR One-Shot Pre-Absorption into All-Frequency Constant-Impedance Zobel Tank -/

/-- Complex AC impedance of a real stock inductor `(L, rL)` padded in series with `RpadL`. -/
def m186c_paddedInductorBranchZ {F : Type u} [OrderedField F] (rL RpadL ω L : F) : ComplexExt F :=
  ComplexExt.ofReal (rL + RpadL) + ComplexExt.I * ComplexExt.ofReal (ω * L)

/-- Complex AC impedance of a real stock capacitor `(C, rC)` padded in series with `RpadC`. -/
def m186c_paddedCapacitorBranchZ {F : Type u} [OrderedField F] (rC RpadC ω C : F) : ComplexExt F :=
  ComplexExt.ofReal (rC + RpadC) - ComplexExt.I * ComplexExt.ofReal ((1 : F) / (ω * C))

/-- **Theorem 186.11 (`m186_lossy_lc_esr_preabsorption_all_frequency_exact_zobel_tank`)**:
    **Breakthrough One-Shot Parasitic Absorption Theorem** over `ComplexExt F` (`[OrderedField F]`):
    Given a real stock inductor `(L, rL)` with parasitic winding DCR `rL` and a real stock capacitor
    `(C, rC)` with parasitic ESR `rC` satisfying `L = sq R0 * C` (`R0 > 0, C > 0, ω ≠ 0`), placing
    one-shot stock padding resistors `RpadL = R0 - rL` in series with the lossy inductor
    (`ZL = ofReal (rL + RpadL) + I * ofReal (ω * L)`) and `RpadC = R0 - rC` in series with the
    lossy capacitor (`ZC = ofReal (rC + RpadC) - I * ofReal (1 / (ω * C))`) guarantees:
    (a) `ZL + ZC ≠ ComplexExt.zero`,
    (b) `ZL * ZC = ComplexExt.ofReal R0 * (ZL + ZC)`,
    (c) `(ZL * ZC) / (ZL + ZC) = ComplexExt.ofReal R0` **IDENTICALLY AT EVERY NONZERO FREQUENCY `ω`**
        (`Re(Z_in) = R0`, `Im(Z_in) = 0`, ZERO resonant spike, ZERO ESR/DCR error), and
    (d) Whenever `rL ≤ R0` and `rC ≤ R0`, both series padding resistors `RpadL, RpadC` are non-negative passive stock values. -/
theorem m186_lossy_lc_esr_preabsorption_all_frequency_exact_zobel_tank
    {F : Type u} [OrderedField F]
    (R0 L C rL rC ω : F)
    (hR0 : (0 : F) < R0)
    (hC : (0 : F) < C)
    (hω : ω ≠ 0)
    (hL : L = sq R0 * C) :
    let RpadL : F := R0 - rL
    let RpadC : F := R0 - rC
    let ZL : ComplexExt F :=
      ComplexExt.ofReal (rL + RpadL) + ComplexExt.I * ComplexExt.ofReal (ω * L)
    let ZC : ComplexExt F :=
      ComplexExt.ofReal (rC + RpadC) - ComplexExt.I * ComplexExt.ofReal ((1 : F) / (ω * C))
    ZL + ZC ≠ ComplexExt.zero ∧
    ZL * ZC = ComplexExt.ofReal R0 * (ZL + ZC) ∧
    (ZL * ZC) / (ZL + ZC) = ComplexExt.ofReal R0 ∧
    (((ZL * ZC) / (ZL + ZC)).re = R0 ∧ ((ZL * ZC) / (ZL + ZC)).im = 0) ∧
    ((rL ≤ R0 → (0 : F) ≤ RpadL) ∧ (rC ≤ R0 → (0 : F) ≤ RpadC)) := by
  intro RpadL RpadC ZL ZC
  let XL : F := ω * L
  let XC : F := (1 : F) / (ω * C)
  have hrL_abs : rL + RpadL = R0 := p186c_add_sub_cancel rL R0
  have hrC_abs : rC + RpadC = R0 := p186c_add_sub_cancel rC R0
  have hZL_eq : ZL = ⟨R0, XL⟩ := by
    show ComplexExt.ofReal (rL + RpadL) + ComplexExt.I * ComplexExt.ofReal XL = ⟨R0, XL⟩
    rw [hrL_abs]
    exact p186c_ofReal_add_I_mul_ofReal R0 XL
  have hZC_eq : ZC = ⟨R0, -XC⟩ := by
    show ComplexExt.ofReal (rC + RpadC) - ComplexExt.I * ComplexExt.ofReal XC = ⟨R0, -XC⟩
    rw [hrC_abs]
    exact p186c_ofReal_sub_I_mul_ofReal R0 XC
  have hSum_ne : ZL + ZC ≠ ComplexExt.zero := by
    apply p186c_complex_ne_zero_of_re_ne_zero
    rw [hZL_eq, hZC_eq]
    exact ne_of_gt (add_pos hR0 hR0)
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hωC_ne : ω * C ≠ 0 := NonOrderedField.mul_ne_zero hω hC_ne
  have hXL_XC : XL * XC = R0 * R0 := by
    show (ω * L) * ((1 : F) / (ω * C)) = R0 * R0
    have hωL : ω * L = (R0 * R0) * (ω * C) := by
      rw [hL]
      unfold sq
      calc ω * ((R0 * R0) * C)
        _ = (ω * (R0 * R0)) * C := (mul_assoc ω (R0 * R0) C).symm
        _ = ((R0 * R0) * ω) * C := by rw [mul_comm ω (R0 * R0)]
        _ = (R0 * R0) * (ω * C) := mul_assoc (R0 * R0) ω C
    rw [hωL, mul_assoc (R0 * R0) (ω * C) ((1 : F) / (ω * C)),
        NonOrderedField.mul_div_cancel_left (1 : F) hωC_ne, mul_one]
  have hProd : ZL * ZC = ComplexExt.ofReal R0 * (ZL + ZC) := by
    rw [hZL_eq, hZC_eq]
    apply ComplexExt.ext
    · show R0 * R0 - XL * (-XC) = R0 * (R0 + R0) - (0 : F) * (XL + (-XC))
      rw [mul_neg, sub_eq_add_neg, neg_neg, hXL_XC, mul_add, zero_mul, sub_zero]
    · show R0 * (-XC) + XL * R0 = R0 * (XL + (-XC)) + (0 : F) * (R0 + R0)
      rw [zero_mul, add_zero, mul_add, mul_comm XL R0, add_comm (R0 * (-XC)) (R0 * XL)]
  have hZin : (ZL * ZC) / (ZL + ZC) = ComplexExt.ofReal R0 := by
    rw [hProd]
    exact NonOrderedField.mul_div_cancel_right (ComplexExt.ofReal R0) hSum_ne
  refine ⟨hSum_ne, hProd, hZin, ?_, ?_⟩
  · rw [hZin]
    exact ⟨rfl, rfl⟩
  · exact ⟨fun hle => p186c_sub_nonneg_of_le hle, fun hle => p186c_sub_nonneg_of_le hle⟩


/-! ### Theorem 186.12 (`T186.12`): Darlington Uniform-Dissipation (`d = r/L = g/C`) Multi-Stage Ladder Shift & Pre-Warped Pole Compensation -/

/-- `2×2` ABCD transmission chain matrix over any `[NonOrderedField K]` (including `ComplexExt F`). -/
structure m186c_ABCD2x2 (K : Type u) where
  a : K
  b : K
  c : K
  d_mat : K

/-- Identity `2×2` ABCD chain matrix. -/
def m186c_abcdId {K : Type u} [NonOrderedField K] : m186c_ABCD2x2 K :=
  ⟨1, 0, 0, 1⟩

/-- Cascade multiplication of `2×2` ABCD transmission matrices. -/
def m186c_abcdMul {K : Type u} [NonOrderedField K]
    (M1 M2 : m186c_ABCD2x2 K) : m186c_ABCD2x2 K where
  a := M1.a * M2.a + M1.b * M2.c
  b := M1.a * M2.b + M1.b * M2.d_mat
  c := M1.c * M2.a + M1.d_mat * M2.c
  d_mat := M1.c * M2.b + M1.d_mat * M2.d_mat

/-- Elementary stage of an arbitrary multi-stage reactive/resistive ladder over `K`:
    - `seriesInductor L r` with lossy impedance `Z_L(s) = s * L + r` (ideal lossless `s * L`),
    - `shuntCapacitor C g` with lossy admittance `Y_C(s) = s * C + g` (ideal lossless `s * C`),
    - `constTwoPort M` for any frequency-independent resistive / transformer / gyrator stage. -/
inductive m186c_DarlingtonStage (K : Type u) : Type u
  | seriesInductor (L r : K) : m186c_DarlingtonStage K
  | shuntCapacitor (C g : K) : m186c_DarlingtonStage K
  | constTwoPort (M : m186c_ABCD2x2 K) : m186c_DarlingtonStage K

/-- Darlington uniform-dissipation condition `d = r_k / L_k = g_k / C_k` (`r_k = d * L_k`, `g_k = d * C_k`). -/
def m186c_hasUniformDissipation {K : Type u} [NonOrderedField K]
    (d : K) : m186c_DarlingtonStage K → Prop
  | .seriesInductor L r => r = d * L
  | .shuntCapacitor C g => g = d * C
  | .constTwoPort _ => True

/-- Lossy `2×2` ABCD matrix of a single ladder stage at complex Laplace frequency `s : K`. -/
def m186c_stageLossyABCD {K : Type u} [NonOrderedField K]
    (st : m186c_DarlingtonStage K) (s : K) : m186c_ABCD2x2 K :=
  match st with
  | .seriesInductor L r => ⟨1, s * L + r, 0, 1⟩
  | .shuntCapacitor C g => ⟨1, 0, s * C + g, 1⟩
  | .constTwoPort M => M

/-- Ideal lossless (`r = 0, g = 0`) `2×2` ABCD matrix of a single ladder stage at `s : K`. -/
def m186c_stageIdealABCD {K : Type u} [NonOrderedField K]
    (st : m186c_DarlingtonStage K) (s : K) : m186c_ABCD2x2 K :=
  match st with
  | .seriesInductor L _ => ⟨1, s * L, 0, 1⟩
  | .shuntCapacitor C _ => ⟨1, 0, s * C, 1⟩
  | .constTwoPort M => M

/-- Cascaded `N`-stage lossy ladder ABCD matrix evaluated at complex variable `s : K`. -/
def m186c_ladderLossyABCD {K : Type u} [NonOrderedField K] :
    (N : Nat) → (Fin N → m186c_DarlingtonStage K) → K → m186c_ABCD2x2 K
  | 0, _, _ => m186c_abcdId
  | n + 1, stages, s =>
    m186c_abcdMul
      (m186c_ladderLossyABCD n (fun i => stages (castSuccFin i)) s)
      (m186c_stageLossyABCD (stages (lastFin n)) s)

/-- Cascaded `N`-stage lossless prototype ladder ABCD matrix evaluated at complex variable `s : K`. -/
def m186c_ladderIdealABCD {K : Type u} [NonOrderedField K] :
    (N : Nat) → (Fin N → m186c_DarlingtonStage K) → K → m186c_ABCD2x2 K
  | 0, _, _ => m186c_abcdId
  | n + 1, stages, s =>
    m186c_abcdMul
      (m186c_ladderIdealABCD n (fun i => stages (castSuccFin i)) s)
      (m186c_stageIdealABCD (stages (lastFin n)) s)

/-- Rational voltage transfer function `H(s) = V_L / V_S` of an ABCD 2-port terminated in `(R_S, R_L)`. -/
def m186c_abcdTransfer {K : Type u} [NonOrderedField K]
    (M : m186c_ABCD2x2 K) (R_S R_L : K) : K :=
  R_L / ((M.a * R_L + M.b) + R_S * (M.c * R_L + M.d_mat))

/-- Driving-point input impedance `Z_in(s)` of an ABCD 2-port terminated in `R_L`. -/
def m186c_abcdInputImpedance {K : Type u} [NonOrderedField K]
    (M : m186c_ABCD2x2 K) (R_L : K) : K :=
  (M.a * R_L + M.b) / (M.c * R_L + M.d_mat)

/-- Multi-pole Hurwitz denominator product `∏_{m < M} (s + poles m)` over `[NonOrderedField K]`. -/
def m186c_hurwitzPoleProduct {K : Type u} [NonOrderedField K] :
    (M : Nat) → (Fin M → K) → K → K
  | 0, _, _ => 1
  | m + 1, poles, s =>
    m186c_hurwitzPoleProduct m (fun i => poles (castSuccFin i)) s * (s + poles (lastFin m))

/-- Rational `M`-pole transfer function `gain / ∏_{m < M} (s + poles m)`. -/
def m186c_rationalPoleTransfer {K : Type u} [NonOrderedField K]
    (M : Nat) (gain : K) (poles : Fin M → K) (s : K) : K :=
  gain / m186c_hurwitzPoleProduct M poles s

private theorem p186c_stage_lossy_eq_ideal_shift {K : Type u} [NonOrderedField K]
    (d : K) (st : m186c_DarlingtonStage K)
    (hd : m186c_hasUniformDissipation d st) (s : K) :
    m186c_stageLossyABCD st s = m186c_stageIdealABCD st (s + d) := by
  cases st with
  | seriesInductor L r =>
    show (⟨1, s * L + r, 0, 1⟩ : m186c_ABCD2x2 K) = ⟨1, (s + d) * L, 0, 1⟩
    have hr : r = d * L := hd
    rw [hr, ← NonOrderedField.right_distrib s d L]
  | shuntCapacitor C g =>
    show (⟨1, 0, s * C + g, 1⟩ : m186c_ABCD2x2 K) = ⟨1, 0, (s + d) * C, 1⟩
    have hg : g = d * C := hd
    rw [hg, ← NonOrderedField.right_distrib s d C]
  | constTwoPort _ => rfl

private theorem p186c_ladder_lossy_eq_ideal_shift {K : Type u} [NonOrderedField K]
    (d : K) :
    ∀ (N : Nat) (stages : Fin N → m186c_DarlingtonStage K),
      (∀ k : Fin N, m186c_hasUniformDissipation d (stages k)) →
      ∀ s : K, m186c_ladderLossyABCD N stages s = m186c_ladderIdealABCD N stages (s + d)
  | 0, _, _, _ => rfl
  | n + 1, stages, h_unif, s => by
    show m186c_abcdMul
           (m186c_ladderLossyABCD n (fun i => stages (castSuccFin i)) s)
           (m186c_stageLossyABCD (stages (lastFin n)) s) =
         m186c_abcdMul
           (m186c_ladderIdealABCD n (fun i => stages (castSuccFin i)) (s + d))
           (m186c_stageIdealABCD (stages (lastFin n)) (s + d))
    rw [p186c_ladder_lossy_eq_ideal_shift d n (fun i => stages (castSuccFin i))
          (fun i => h_unif (castSuccFin i)) s,
        p186c_stage_lossy_eq_ideal_shift d (stages (lastFin n)) (h_unif (lastFin n)) s]

private theorem p186c_hurwitz_prewarped_product_cancel {K : Type u} [NonOrderedField K]
    (d : K) :
    ∀ (M : Nat) (targetPoles : Fin M → K) (s : K),
      m186c_hurwitzPoleProduct M (fun m => targetPoles m - d) (s + d) =
      m186c_hurwitzPoleProduct M targetPoles s
  | 0, _, _ => rfl
  | m + 1, targetPoles, s => by
    show m186c_hurwitzPoleProduct m (fun i => targetPoles (castSuccFin i) - d) (s + d) *
           ((s + d) + (targetPoles (lastFin m) - d)) =
         m186c_hurwitzPoleProduct m (fun i => targetPoles (castSuccFin i)) s *
           (s + targetPoles (lastFin m))
    have h_pole : (s + d) + (targetPoles (lastFin m) - d) = s + targetPoles (lastFin m) := by
      rw [NonOrderedField.add_assoc s d (targetPoles (lastFin m) - d),
          p186c_add_sub_cancel d (targetPoles (lastFin m))]
    rw [p186c_hurwitz_prewarped_product_cancel d m (fun i => targetPoles (castSuccFin i)) s,
        h_pole]

/-- **Theorem 186.12 (`m186_darlington_uniform_dissipation_prewarped_pole_shift_compensation`)**:
    **Darlington Uniform-Loss (`d = r/L = g/C`) Multi-Stage Ladder Shift & Pre-Warped Pole Compensation Theorem**
    over any `[NonOrderedField K]` (including `ComplexExt F` for every `[OrderedField F]`):
    1. When every inductor `L_k` has series loss `r_k = d * L_k` and every capacitor `C_k` has shunt
       conductance `g_k = d * C_k`, `Z_Lk(s) = s * L_k + r_k = (s + d) * L_k` and `Y_Ck(s) = s * C_k + g_k = (s + d) * C_k`.
    2. For ANY `N`-stage reactive/resistive ladder `stages : Fin N → m186c_DarlingtonStage K` satisfying
       uniform dissipation `d`, the cascaded ABCD matrix, rational ladder transfer function `H_lossy(s)`,
       and driving-point input impedance `Z_in,lossy(s)` equal the **exact lossless prototype** shifted by `+d`:
       `H_lossy(s) = H_ideal(s + d)` and `Z_in,lossy(s) = Z_in,ideal(s + d)`.
    3. Pre-warping the prototype pole / frequency location `s_proto := s_target - d` before one-shot
       component synthesis cancels uniform reactive Q-loss **identically on Pass 1**:
       - `H_lossy(s_proto) = H_ideal(s_target)` for `s_proto := s_target - d`,
       - For any pre-warped prototype ladder synthesized so `H_ideal_prewarped(w) = H_target(w - d)`,
         its uniformly lossy hardware realization satisfies `H_lossy_prewarped(s_target) = H_target(s_target)`, and
       - For any `M`-pole rational filter `H_target(s) = gain / ∏_{m < M} (s + p_m)`, pre-warping each
         prototype pole to `p_proto,m := p_m - d` yields `H_lossy_prewarped(s) = H_target(s)` identically for ALL `s : K`! -/
theorem m186_darlington_uniform_dissipation_prewarped_pole_shift_compensation
    {K : Type u} [NonOrderedField K]
    (d : K) :
    ((∀ L r s : K, r = d * L → s * L + r = (s + d) * L) ∧
     (∀ C g s : K, g = d * C → s * C + g = (s + d) * C)) ∧
    (∀ (N : Nat) (stages : Fin N → m186c_DarlingtonStage K),
      (∀ k : Fin N, m186c_hasUniformDissipation d (stages k)) →
      ∀ (R_S R_L s : K),
        m186c_ladderLossyABCD N stages s = m186c_ladderIdealABCD N stages (s + d) ∧
        m186c_abcdTransfer (m186c_ladderLossyABCD N stages s) R_S R_L =
          m186c_abcdTransfer (m186c_ladderIdealABCD N stages (s + d)) R_S R_L ∧
        m186c_abcdInputImpedance (m186c_ladderLossyABCD N stages s) R_L =
          m186c_abcdInputImpedance (m186c_ladderIdealABCD N stages (s + d)) R_L) ∧
    (∀ (N : Nat) (stages : Fin N → m186c_DarlingtonStage K),
      (∀ k : Fin N, m186c_hasUniformDissipation d (stages k)) →
      ∀ (R_S R_L s_target : K),
        let s_proto : K := s_target - d
        m186c_abcdTransfer (m186c_ladderLossyABCD N stages s_proto) R_S R_L =
          m186c_abcdTransfer (m186c_ladderIdealABCD N stages s_target) R_S R_L) ∧
    (∀ (N : Nat) (stages : Fin N → m186c_DarlingtonStage K)
       (H_target : K → K) (R_S R_L s_target : K),
      (∀ k : Fin N, m186c_hasUniformDissipation d (stages k)) →
      (∀ w : K, m186c_abcdTransfer (m186c_ladderIdealABCD N stages w) R_S R_L = H_target (w - d)) →
      m186c_abcdTransfer (m186c_ladderLossyABCD N stages s_target) R_S R_L = H_target s_target) ∧
    (∀ (M : Nat) (gain : K) (targetPoles : Fin M → K) (s_target : K),
      let protoPoles : Fin M → K := fun m => targetPoles m - d
      m186c_rationalPoleTransfer M gain protoPoles (s_target + d) =
        m186c_rationalPoleTransfer M gain targetPoles s_target) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro L r s hr
      rw [hr, ← NonOrderedField.right_distrib s d L]
    · intro C g s hg
      rw [hg, ← NonOrderedField.right_distrib s d C]
  · intro N stages h_unif R_S R_L s
    have hM := p186c_ladder_lossy_eq_ideal_shift d N stages h_unif s
    rw [hM]
    exact ⟨rfl, rfl, rfl⟩
  · intro N stages h_unif R_S R_L s_target s_proto
    have hM := p186c_ladder_lossy_eq_ideal_shift d N stages h_unif s_proto
    have h_shift : s_proto + d = s_target := p186c_sub_add_cancel s_target d
    rw [hM, h_shift]
  · intro N stages H_target R_S R_L s_target h_unif h_prewarp
    have hM := p186c_ladder_lossy_eq_ideal_shift d N stages h_unif s_target
    rw [hM, h_prewarp (s_target + d), p186c_add_sub_cancel_right s_target d]
  · intro M gain targetPoles s_target protoPoles
    unfold m186c_rationalPoleTransfer
    rw [p186c_hurwitz_prewarped_product_cancel d M targetPoles s_target]


/-! ### Theorem 186.13 (`T186.13`): Compensated Attenuator / Oscilloscope Probe `R1 * C1 = R2 * C2` All-Frequency Flatness -/

/-- Complex AC admittance `Y(ω) = 1/R + j ω C` of a parallel `R || C` divider section over `ComplexExt F`. -/
def m186c_parallelRCAdmittance {F : Type u} [OrderedField F] (R C ω : F) : ComplexExt F :=
  ComplexExt.ofReal ((1 : F) / R) + ComplexExt.I * ComplexExt.ofReal (ω * C)

/-- Complex AC impedance `Z(ω) = 1 / (1/R + j ω C)` of a parallel `R || C` divider section,
    well-defined at EVERY frequency `ω : F` from DC (`ω = 0`) to infinity. -/
def m186c_parallelRCImpedance {F : Type u} [OrderedField F] (R C ω : F) : ComplexExt F :=
  ComplexExt.one / m186c_parallelRCAdmittance R C ω

/-- Closed-form one-shot compensation capacitance `C1 = (R2 * C2) / R1` balancing `R1 * C1 = R2 * C2`. -/
def m186c_compensatedProbeCap {F : Type u} [OrderedField F] (R1 R2 C2 : F) : F :=
  (R2 * C2) / R1

private theorem p186c_ofReal_mul_parallelRCAdmittance {F : Type u} [OrderedField F]
    (R C ω : F) (hR : (0 : F) < R) :
    ComplexExt.ofReal R * m186c_parallelRCAdmittance R C ω = ⟨1, ω * (R * C)⟩ ∧
    m186c_parallelRCAdmittance R C ω ≠ ComplexExt.zero := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hY_coord : m186c_parallelRCAdmittance R C ω = ⟨(1 : F) / R, ω * C⟩ :=
    p186c_ofReal_add_I_mul_ofReal ((1 : F) / R) (ω * C)
  have hProd : ComplexExt.ofReal R * m186c_parallelRCAdmittance R C ω = ⟨1, ω * (R * C)⟩ := by
    rw [hY_coord]
    apply ComplexExt.ext
    · show R * ((1 : F) / R) - (0 : F) * (ω * C) = 1
      rw [NonOrderedField.mul_div_cancel_left (1 : F) hR_ne, zero_mul, sub_zero]
    · show R * (ω * C) + (0 : F) * ((1 : F) / R) = ω * (R * C)
      rw [zero_mul, add_zero, ← mul_assoc R ω C, mul_comm R ω, mul_assoc ω R C]
  have hD_ne : (⟨1, ω * (R * C)⟩ : ComplexExt F) ≠ ComplexExt.zero :=
    p186c_complex_ne_zero_of_re_ne_zero (ne_of_gt OrderedField.zero_lt_one)
  have hY_ne : m186c_parallelRCAdmittance R C ω ≠ ComplexExt.zero := by
    intro hY0
    have h0 : ComplexExt.ofReal R * m186c_parallelRCAdmittance R C ω = ComplexExt.zero := by
      rw [hY0]
      exact NonOrderedField.mul_zero (ComplexExt.ofReal R)
    rw [hProd] at h0
    exact hD_ne h0
  exact ⟨hProd, hY_ne⟩

private theorem p186c_denom_mul_parallelRCImpedance {F : Type u} [OrderedField F]
    (R C ω : F) (hR : (0 : F) < R) :
    (⟨1, ω * (R * C)⟩ : ComplexExt F) * m186c_parallelRCImpedance R C ω = ComplexExt.ofReal R := by
  have hBase := p186c_ofReal_mul_parallelRCAdmittance R C ω hR
  unfold m186c_parallelRCImpedance
  rw [← hBase.1, NonOrderedField.mul_assoc,
      NonOrderedField.mul_div_cancel_left ComplexExt.one hBase.2,
      p186c_complex_mul_one]

/-- **Theorem 186.13 (`m186_compensated_attenuator_probe_rc_time_constant_all_frequency_flatness`)**:
    **One-Shot `R1 * C1 = R2 * C2` Compensated Attenuator / Probe All-Frequency Flatness Theorem** over `ComplexExt F`:
    Given a resistive divider `(R1, R2)` (`R1 > 0, R2 > 0`) corrupted by real parasitic shunt load/input
    capacitance `C2 > 0` across `R2`, placing a single stock compensation capacitor `C1` across `R1`
    chosen by `R1 * C1 = R2 * C2` (`C1 = (R2 * C2) / R1 > 0`) guarantees for **ALL frequencies `ω : F`**
    (from DC `ω = 0` to infinity):
    1. `Z1(ω) + Z2(ω) ≠ ComplexExt.zero`,
    2. `Z2(ω) / (Z1(ω) + Z2(ω)) = ComplexExt.ofReal (R2 / (R1 + R2))` **IDENTICALLY FOR ALL `ω : F`**,
    3. Zero phase shift `(Z2(ω) / (Z1(ω) + Z2(ω))).im = 0` and zero amplitude droop
       `ComplexExt.normSq (Z2(ω) / (Z1(ω) + Z2(ω))) = sq (R2 / (R1 + R2))` across all `ω : F`,
    4. Conversely, the naive uncompensated divider (`C1 = 0`) suffers nonzero phase shift (`im ≠ 0`) and
       strict high-frequency amplitude droop `ComplexExt.normSq H_uncomp(ω) < sq (R2 / (R1 + R2))` at every `ω ≠ 0`! -/
theorem m186_compensated_attenuator_probe_rc_time_constant_all_frequency_flatness
    {F : Type u} [OrderedField F]
    (R1 R2 C1 C2 : F)
    (hR1 : (0 : F) < R1)
    (hR2 : (0 : F) < R2)
    (hC2 : (0 : F) < C2)
    (h_tc : R1 * C1 = R2 * C2) :
    (R1 * m186c_compensatedProbeCap R1 R2 C2 = R2 * C2 ∧
     (0 : F) < m186c_compensatedProbeCap R1 R2 C2) ∧
    (∀ ω : F,
      let Z1 : ComplexExt F := m186c_parallelRCImpedance R1 C1 ω
      let Z2 : ComplexExt F := m186c_parallelRCImpedance R2 C2 ω
      Z1 + Z2 ≠ ComplexExt.zero ∧
      Z2 / (Z1 + Z2) = ComplexExt.ofReal (R2 / (R1 + R2)) ∧
      ((Z2 / (Z1 + Z2)).re = R2 / (R1 + R2) ∧ (Z2 / (Z1 + Z2)).im = 0) ∧
      ComplexExt.normSq (Z2 / (Z1 + Z2)) = sq (R2 / (R1 + R2))) ∧
    (∀ ω : F, ω ≠ 0 →
      let Z1_naive : ComplexExt F := m186c_parallelRCImpedance R1 0 ω
      let Z2 : ComplexExt F := m186c_parallelRCImpedance R2 C2 ω
      Z1_naive + Z2 ≠ ComplexExt.zero ∧
      (Z2 / (Z1_naive + Z2)).im ≠ 0 ∧
      ComplexExt.normSq (Z2 / (Z1_naive + Z2)) < sq (R2 / (R1 + R2))) := by
  have hR1_ne : R1 ≠ 0 := ne_of_gt hR1
  have hRsum_pos : (0 : F) < R1 + R2 := add_pos hR1 hR2
  have hRsum_ne : R1 + R2 ≠ 0 := ne_of_gt hRsum_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold m186c_compensatedProbeCap
    exact ⟨NonOrderedField.mul_div_cancel_left (R2 * C2) hR1_ne,
           p186c_div_pos (OrderedField.mul_pos hR2 hC2) hR1⟩
  · intro ω Z1 Z2
    let τ : F := R2 * C2
    let D : ComplexExt F := ⟨1, ω * τ⟩
    have hD_ne : D ≠ ComplexExt.zero :=
      p186c_complex_ne_zero_of_re_ne_zero (ne_of_gt OrderedField.zero_lt_one)
    have hDZ1 : D * Z1 = ComplexExt.ofReal R1 := by
      show (⟨1, ω * (R2 * C2)⟩ : ComplexExt F) * m186c_parallelRCImpedance R1 C1 ω =
           ComplexExt.ofReal R1
      rw [← h_tc]
      exact p186c_denom_mul_parallelRCImpedance R1 C1 ω hR1
    have hDZ2 : D * Z2 = ComplexExt.ofReal R2 :=
      p186c_denom_mul_parallelRCImpedance R2 C2 ω hR2
    have hDSum : D * (Z1 + Z2) = ComplexExt.ofReal (R1 + R2) := by
      rw [NonOrderedField.left_distrib, hDZ1, hDZ2, ← ComplexExt.ofReal_add]
    have hOfRealSum_ne : ComplexExt.ofReal (R1 + R2) ≠ ComplexExt.zero :=
      p186c_complex_ne_zero_of_re_ne_zero hRsum_ne
    have hSum_ne : Z1 + Z2 ≠ ComplexExt.zero := by
      intro h0
      have hD0 : D * (Z1 + Z2) = ComplexExt.zero := by
        rw [h0]
        exact NonOrderedField.mul_zero D
      rw [hDSum] at hD0
      exact hOfRealSum_ne hD0
    have hRatio : Z2 / (Z1 + Z2) = ComplexExt.ofReal (R2 / (R1 + R2)) := by
      apply Eq.symm
      apply (NonOrderedField.eq_div_iff_mul_eq hSum_ne).mpr
      apply NonOrderedField.eq_of_mul_left_cancel hD_ne
      calc D * ((Z1 + Z2) * ComplexExt.ofReal (R2 / (R1 + R2)))
        _ = (D * (Z1 + Z2)) * ComplexExt.ofReal (R2 / (R1 + R2)) :=
          (NonOrderedField.mul_assoc D (Z1 + Z2) _).symm
        _ = ComplexExt.ofReal (R1 + R2) * ComplexExt.ofReal (R2 / (R1 + R2)) := by rw [hDSum]
        _ = ComplexExt.ofReal ((R1 + R2) * (R2 / (R1 + R2))) :=
          (ComplexExt.ofReal_mul (R1 + R2) (R2 / (R1 + R2))).symm
        _ = ComplexExt.ofReal R2 := by
          rw [NonOrderedField.mul_div_cancel_left R2 hRsum_ne]
        _ = D * Z2 := hDZ2.symm
    have hNorm : ComplexExt.normSq (Z2 / (Z1 + Z2)) = sq (R2 / (R1 + R2)) := by
      rw [hRatio]
      show sq (R2 / (R1 + R2)) + sq (0 : F) = sq (R2 / (R1 + R2))
      unfold sq
      rw [mul_zero, add_zero]
    exact ⟨hSum_ne, hRatio, ⟨by rw [hRatio]; rfl, by rw [hRatio]; rfl⟩, hNorm⟩
  · intro ω hω Z1_naive Z2
    have hZ1_naive : Z1_naive = ComplexExt.ofReal R1 := by
      have hD0 := p186c_denom_mul_parallelRCImpedance R1 0 ω hR1
      have hOne : (⟨1, ω * (R1 * 0)⟩ : ComplexExt F) = ComplexExt.one := by
        rw [mul_zero, mul_zero]
        rfl
      rw [hOne, p186c_complex_one_mul] at hD0
      exact hD0
    let D2 : ComplexExt F := ⟨1, ω * (R2 * C2)⟩
    have hD2Z2 : D2 * Z2 = ComplexExt.ofReal R2 :=
      p186c_denom_mul_parallelRCImpedance R2 C2 ω hR2
    let A : F := R1 + R2
    let B : F := R1 * (ω * (R2 * C2))
    have hDenProd : D2 * (Z1_naive + Z2) = ⟨A, B⟩ := by
      rw [NonOrderedField.left_distrib, hZ1_naive, hD2Z2, NonOrderedField.mul_comm D2 (ComplexExt.ofReal R1)]
      apply ComplexExt.ext
      · show (R1 * 1 - (0 : F) * (ω * (R2 * C2))) + R2 = R1 + R2
        rw [mul_one, zero_mul, sub_zero]
      · show (R1 * (ω * (R2 * C2)) + (0 : F) * 1) + 0 = R1 * (ω * (R2 * C2))
        rw [zero_mul, add_zero, add_zero]
    have hAB_ne : (⟨A, B⟩ : ComplexExt F) ≠ ComplexExt.zero :=
      p186c_complex_ne_zero_of_re_ne_zero hRsum_ne
    have hSum_naive_ne : Z1_naive + Z2 ≠ ComplexExt.zero := by
      intro h0
      have hD0 : D2 * (Z1_naive + Z2) = ComplexExt.zero := by
        rw [h0]
        exact NonOrderedField.mul_zero D2
      rw [hDenProd] at hD0
      exact hAB_ne hD0
    have hH_eq : Z2 / (Z1_naive + Z2) = ComplexExt.ofReal R2 / (⟨A, B⟩ : ComplexExt F) := by
      apply (NonOrderedField.eq_div_iff_mul_eq hAB_ne).mpr
      calc (⟨A, B⟩ : ComplexExt F) * (Z2 / (Z1_naive + Z2))
        _ = (D2 * (Z1_naive + Z2)) * (Z2 / (Z1_naive + Z2)) := by rw [← hDenProd]
        _ = D2 * ((Z1_naive + Z2) * (Z2 / (Z1_naive + Z2))) :=
          NonOrderedField.mul_assoc D2 (Z1_naive + Z2) _
        _ = D2 * Z2 := by rw [NonOrderedField.mul_div_cancel_left Z2 hSum_naive_ne]
        _ = ComplexExt.ofReal R2 := hD2Z2
    let N : F := sq A + sq B
    have hB_ne : B ≠ 0 :=
      NonOrderedField.mul_ne_zero hR1_ne
        (NonOrderedField.mul_ne_zero hω (NonOrderedField.mul_ne_zero (ne_of_gt hR2) (ne_of_gt hC2)))
    have hsqA_pos : (0 : F) < sq A := sq_pos_of_ne_zero hRsum_ne
    have hsqB_pos : (0 : F) < sq B := sq_pos_of_ne_zero hB_ne
    have hN_pos : (0 : F) < N := add_pos hsqA_pos hsqB_pos
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have hH_coord : ComplexExt.ofReal R2 / (⟨A, B⟩ : ComplexExt F) =
        ⟨(R2 * A) / N, (-(R2 * B)) / N⟩ := by
      apply ComplexExt.ext
      · show R2 * (A / N) - (0 : F) * ((-B) / N) = (R2 * A) / N
        rw [zero_mul, sub_zero, div_eq_mul_inv, ← mul_assoc R2 A (inv N), ← div_eq_mul_inv]
      · show R2 * ((-B) / N) + (0 : F) * (A / N) = (-(R2 * B)) / N
        rw [zero_mul, add_zero, div_eq_mul_inv, ← mul_assoc R2 (-B) (inv N),
            mul_neg R2 B, ← div_eq_mul_inv]
    have hIm_ne : (Z2 / (Z1_naive + Z2)).im ≠ 0 := by
      rw [hH_eq, hH_coord]
      show (-(R2 * B)) / N ≠ 0
      have hRB_ne : -(R2 * B) ≠ 0 := by
        intro hneg0
        have hRB0 : R2 * B = 0 := by
          calc R2 * B
            _ = -(-(R2 * B)) := (neg_neg (R2 * B)).symm
            _ = -(0 : F) := by rw [hneg0]
            _ = 0 := neg_zero
        exact NonOrderedField.mul_ne_zero (ne_of_gt hR2) hB_ne hRB0
      rw [div_eq_mul_inv]
      exact NonOrderedField.mul_ne_zero hRB_ne (ne_of_gt (p186c_inv_pos_of_pos hN_pos))
    have hNorm_naive : ComplexExt.normSq (Z2 / (Z1_naive + Z2)) = sq R2 / N := by
      rw [hH_eq, hH_coord]
      show sq ((R2 * A) / N) + sq ((-(R2 * B)) / N) = sq R2 / N
      have h_sq_div : ∀ x : F, sq (x / N) = sq x * sq (inv N) := by
        intro x
        unfold sq
        rw [div_eq_mul_inv]
        exact NonOrderedField.mul_mul_mul_comm x (inv N) x (inv N)
      have h_sq_neg : sq (-(R2 * B)) = sq (R2 * B) := by
        unfold sq
        exact neg_mul_neg (R2 * B) (R2 * B)
      have h_sum_sq : sq (R2 * A) + sq (R2 * B) = sq R2 * N := by
        show (R2 * A) * (R2 * A) + (R2 * B) * (R2 * B) = sq R2 * (sq A + sq B)
        rw [NonOrderedField.mul_mul_mul_comm R2 A R2 A,
            NonOrderedField.mul_mul_mul_comm R2 B R2 B]
        exact (mul_add (R2 * R2) (A * A) (B * B)).symm
      calc sq ((R2 * A) / N) + sq ((-(R2 * B)) / N)
        _ = sq (R2 * A) * sq (inv N) + sq (R2 * B) * sq (inv N) := by
          rw [h_sq_div (R2 * A), h_sq_div (-(R2 * B)), h_sq_neg]
        _ = (sq (R2 * A) + sq (R2 * B)) * sq (inv N) := (add_mul _ _ _).symm
        _ = (sq R2 * N) * (inv N * inv N) := by
          rw [h_sum_sq]
          rfl
        _ = sq R2 * ((N * inv N) * inv N) := by
          rw [mul_assoc (sq R2) N (inv N * inv N), ← mul_assoc N (inv N) (inv N)]
        _ = sq R2 * inv N := by
          rw [mul_inv_cancel hN_ne, one_mul]
        _ = sq R2 / N := (div_eq_mul_inv (sq R2) N).symm
    have hDroop : ComplexExt.normSq (Z2 / (Z1_naive + Z2)) < sq (R2 / (R1 + R2)) := by
      rw [hNorm_naive]
      have h_rhs : sq (R2 / A) = sq R2 * inv (sq A) := by
        have h_inv_sqA : inv A * inv A = inv (sq A) := by
          apply NonOrderedField.eq_inv_of_mul_eq_one
          show (A * A) * (inv A * inv A) = 1
          calc (A * A) * (inv A * inv A)
            _ = (A * inv A) * (A * inv A) := NonOrderedField.mul_mul_mul_comm A A (inv A) (inv A)
            _ = (1 : F) * 1 := by rw [mul_inv_cancel hRsum_ne]
            _ = 1 := one_mul 1
        show (R2 / A) * (R2 / A) = (R2 * R2) * inv (sq A)
        rw [div_eq_mul_inv, NonOrderedField.mul_mul_mul_comm R2 (inv A) R2 (inv A), h_inv_sqA]
      show sq R2 / N < sq (R2 / A)
      rw [div_eq_mul_inv, h_rhs]
      apply p186c_mul_lt_mul_left (sq_pos_of_ne_zero (ne_of_gt hR2))
      have h_sqA_lt_N : sq A < N := by
        have hstep := OrderedField.add_lt_add_left hsqB_pos (sq A)
        rw [add_zero] at hstep
        exact hstep
      have h_inv_prod : (0 : F) < inv N * inv (sq A) :=
        OrderedField.mul_pos (p186c_inv_pos_of_pos hN_pos) (p186c_inv_pos_of_pos hsqA_pos)
      have h_scaled := p186c_mul_lt_mul_left h_inv_prod h_sqA_lt_N
      have h_lhs_red : (inv N * inv (sq A)) * sq A = inv N := by
        rw [mul_assoc (inv N) (inv (sq A)) (sq A),
            inv_mul_cancel (ne_of_gt hsqA_pos), mul_one]
      have h_rhs_red : (inv N * inv (sq A)) * N = inv (sq A) := by
        rw [mul_comm (inv N) (inv (sq A)), mul_assoc (inv (sq A)) (inv N) N,
            inv_mul_cancel hN_ne, mul_one]
      rw [h_lhs_red, h_rhs_red] at h_scaled
      exact h_scaled
    exact ⟨hSum_naive_ne, hIm_ne, hDroop⟩


/-! ### Theorem 186.14 (`T186.14`): Four-Wire Kelvin Measurement & Pre-Compensated Finite-`R_in` Shunt Cancellation on an Explicit Directed `CircuitGraph 6 6` -/

private theorem p186c_lt6_0 : 0 < 6 :=
  Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))))
private theorem p186c_lt6_1 : 1 < 6 :=
  Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))
private theorem p186c_lt6_2 : 2 < 6 :=
  Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))
private theorem p186c_lt6_3 : 3 < 6 :=
  Nat.le.step (Nat.le.step Nat.le.refl)
private theorem p186c_lt6_4 : 4 < 6 :=
  Nat.le.step Nat.le.refl
private theorem p186c_lt6_5 : 5 < 6 :=
  Nat.le.refl

/-- Node indices (`Fin 6`) of the 4-wire Kelvin sense / load-regulation circuit graph. -/
def m186c_vForceHi : Fin 6 := ⟨0, p186c_lt6_0⟩
def m186c_vKelvinHi : Fin 6 := ⟨1, p186c_lt6_1⟩
def m186c_vKelvinLo : Fin 6 := ⟨2, p186c_lt6_2⟩
def m186c_vForceLo : Fin 6 := ⟨3, p186c_lt6_3⟩
def m186c_vSenseHi : Fin 6 := ⟨4, p186c_lt6_4⟩
def m186c_vSenseLo : Fin 6 := ⟨5, p186c_lt6_5⟩

/-- Directed branch indices (`Fin 6`) of the 4-wire Kelvin sense / load-regulation circuit graph. -/
def m186c_eForceHi : Fin 6 := ⟨0, p186c_lt6_0⟩
def m186c_eRef : Fin 6 := ⟨1, p186c_lt6_1⟩
def m186c_eForceLo : Fin 6 := ⟨2, p186c_lt6_2⟩
def m186c_eSenseHi : Fin 6 := ⟨3, p186c_lt6_3⟩
def m186c_eSensePort : Fin 6 := ⟨4, p186c_lt6_4⟩
def m186c_eSenseLo : Fin 6 := ⟨5, p186c_lt6_5⟩

/-- Explicit 6-node, 6-branch 4-wire Kelvin directed `CircuitGraph 6 6`:
    - `e0` (`Force_Hi → Kelvin_Hi`): high force lead (`r_force_hi`),
    - `e1` (`Kelvin_Hi → Kelvin_Lo`): stock reference shunt (`R_ref` or `R_stock_comp`),
    - `e2` (`Kelvin_Lo → Force_Lo`): return force lead (`r_force_lo`),
    - `e3` (`Kelvin_Hi → Sense_Hi`): high sense lead (`r_sense_hi`),
    - `e4` (`Sense_Hi → Sense_Lo`): differential sense input port (`i_sense = 0` or finite `R_in`),
    - `e5` (`Sense_Lo → Kelvin_Lo`): low sense lead (`r_sense_lo`). -/
def m186c_kelvinGraph : CircuitGraph 6 6 where
  src := fun e =>
    match e.val with
    | 0 => m186c_vForceHi
    | 1 => m186c_vKelvinHi
    | 2 => m186c_vKelvinLo
    | 3 => m186c_vKelvinHi
    | 4 => m186c_vSenseHi
    | _ => m186c_vSenseLo
  dst := fun e =>
    match e.val with
    | 0 => m186c_vKelvinHi
    | 1 => m186c_vKelvinLo
    | 2 => m186c_vForceLo
    | 3 => m186c_vSenseHi
    | 4 => m186c_vSenseLo
    | _ => m186c_vKelvinLo

/-- Exact closed-form pre-compensated stock reference `R_stock_comp` cancelling finite differential
    sense input resistance `R_in` (and any calibrated sense-lead resistance `r_sense_hi + r_sense_lo`)
    in one formula: `R_stock_comp = (R_ref * (R_in + r_sense_hi + r_sense_lo)) / (R_in - R_ref)`. -/
def m186c_kelvinPrecompStock {F : Type u} [OrderedField F]
    (R_ref R_in r_sense_hi r_sense_lo : F) : F :=
  (R_ref * (R_in + r_sense_hi + r_sense_lo)) / (R_in - R_ref)

/-- Direct-shunt specialization (`r_sense_hi = 0, r_sense_lo = 0`) of the pre-compensated stock
    reference `R_stock_comp = (R_ref * R_in) / (R_in - R_ref)` satisfying `(R_stock_comp || R_in) = R_ref`. -/
def m186c_kelvinDirectPrecompStock {F : Type u} [OrderedField F] (R_ref R_in : F) : F :=
  (R_ref * R_in) / (R_in - R_ref)

private theorem p186c_finSum6_expand {K : Type u} [NonOrderedField K] (f : Fin 6 → K) :
    m175_nof_finSum 6 f =
      (((((0 + f m186c_eForceHi) + f m186c_eRef) + f m186c_eForceLo) +
        f m186c_eSenseHi) + f m186c_eSensePort) + f m186c_eSenseLo := by
  have h0 : castSuccFin (castSuccFin (castSuccFin (castSuccFin (castSuccFin (lastFin 0))))) =
      m186c_eForceHi := fin_eq_of_val_eq rfl
  have h1 : castSuccFin (castSuccFin (castSuccFin (castSuccFin (lastFin 1)))) =
      m186c_eRef := fin_eq_of_val_eq rfl
  have h2 : castSuccFin (castSuccFin (castSuccFin (lastFin 2))) =
      m186c_eForceLo := fin_eq_of_val_eq rfl
  have h3 : castSuccFin (castSuccFin (lastFin 3)) =
      m186c_eSenseHi := fin_eq_of_val_eq rfl
  have h4 : castSuccFin (lastFin 4) =
      m186c_eSensePort := fin_eq_of_val_eq rfl
  have h5 : lastFin 5 = m186c_eSenseLo := fin_eq_of_val_eq rfl
  show (((((0 + f (castSuccFin (castSuccFin (castSuccFin (castSuccFin (castSuccFin (lastFin 0))))))) +
            f (castSuccFin (castSuccFin (castSuccFin (castSuccFin (lastFin 1)))))) +
            f (castSuccFin (castSuccFin (castSuccFin (lastFin 2))))) +
            f (castSuccFin (castSuccFin (lastFin 3)))) +
            f (castSuccFin (lastFin 4))) +
            f (lastFin 5) = _
  rw [h0, h1, h2, h3, h4, h5]

private theorem p186c_kelvin_internal_kcl {F : Type u} [OrderedField F]
    (i : Fin 6 → F)
    (hkcl_hi : m175_nof_divergence m186c_kelvinGraph i m186c_vKelvinHi = 0)
    (hkcl_lo : m175_nof_divergence m186c_kelvinGraph i m186c_vKelvinLo = 0)
    (hkcl_shi : m175_nof_divergence m186c_kelvinGraph i m186c_vSenseHi = 0)
    (hkcl_slo : m175_nof_divergence m186c_kelvinGraph i m186c_vSenseLo = 0) :
    i m186c_eSenseHi = i m186c_eSensePort ∧
    i m186c_eSenseLo = i m186c_eSensePort ∧
    i m186c_eRef = i m186c_eForceHi - i m186c_eSensePort ∧
    i m186c_eForceLo = i m186c_eForceHi := by
  have h_shi : i m186c_eSensePort - i m186c_eSenseHi = 0 := by
    calc i m186c_eSensePort - i m186c_eSenseHi
      _ = (((((0 + ((0 : F) - 0)) + (0 - 0)) + (0 - 0)) + (0 - i m186c_eSenseHi)) +
           (i m186c_eSensePort - 0)) + (0 - 0) := by
        rw [sub_self, add_zero, add_zero, add_zero, p186c_zero_sub, sub_zero,
            zero_add, zero_add, add_comm (-(i m186c_eSenseHi)) (i m186c_eSensePort),
            ← sub_eq_add_neg]
      _ = m175_nof_divergence m186c_kelvinGraph i m186c_vSenseHi := by
        unfold m175_nof_divergence
        rw [p186c_finSum6_expand]
        rfl
      _ = 0 := hkcl_shi
  have heq_shi : i m186c_eSenseHi = i m186c_eSensePort :=
    (NonOrderedField.sub_eq_zero_iff.mp h_shi).symm
  have h_slo : i m186c_eSenseLo - i m186c_eSensePort = 0 := by
    calc i m186c_eSenseLo - i m186c_eSensePort
      _ = (((((0 + ((0 : F) - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) +
           (0 - i m186c_eSensePort)) + (i m186c_eSenseLo - 0) := by
        rw [sub_self, add_zero, add_zero, add_zero, add_zero, p186c_zero_sub, sub_zero,
            zero_add, add_comm (-(i m186c_eSensePort)) (i m186c_eSenseLo),
            ← sub_eq_add_neg]
      _ = m175_nof_divergence m186c_kelvinGraph i m186c_vSenseLo := by
        unfold m175_nof_divergence
        rw [p186c_finSum6_expand]
        rfl
      _ = 0 := hkcl_slo
  have heq_slo : i m186c_eSenseLo = i m186c_eSensePort :=
    NonOrderedField.sub_eq_zero_iff.mp h_slo
  have h_hi : (i m186c_eRef + i m186c_eSenseHi) - i m186c_eForceHi = 0 := by
    calc (i m186c_eRef + i m186c_eSenseHi) - i m186c_eForceHi
      _ = (((((0 + ((0 : F) - i m186c_eForceHi)) + (i m186c_eRef - 0)) + (0 - 0)) +
           (i m186c_eSenseHi - 0)) + (0 - 0)) + (0 - 0) := by
        rw [sub_self, p186c_zero_sub, sub_zero, sub_zero, zero_add, add_zero, add_zero, add_zero,
            add_assoc (-(i m186c_eForceHi)) (i m186c_eRef) (i m186c_eSenseHi),
            add_comm (-(i m186c_eForceHi)) (i m186c_eRef + i m186c_eSenseHi),
            ← sub_eq_add_neg]
      _ = m175_nof_divergence m186c_kelvinGraph i m186c_vKelvinHi := by
        unfold m175_nof_divergence
        rw [p186c_finSum6_expand]
        rfl
      _ = 0 := hkcl_hi
  have heq_ref : i m186c_eRef = i m186c_eForceHi - i m186c_eSensePort := by
    have hsum : i m186c_eRef + i m186c_eSensePort = i m186c_eForceHi := by
      rw [← heq_shi]
      exact NonOrderedField.sub_eq_zero_iff.mp h_hi
    rw [← hsum]
    exact (p186c_add_sub_cancel_right (i m186c_eRef) (i m186c_eSensePort)).symm
  have h_lo : (i m186c_eForceLo - i m186c_eRef) - i m186c_eSenseLo = 0 := by
    calc (i m186c_eForceLo - i m186c_eRef) - i m186c_eSenseLo
      _ = (((((0 + ((0 : F) - 0)) + (0 - i m186c_eRef)) + (i m186c_eForceLo - 0)) +
           (0 - 0)) + (0 - 0)) + (0 - i m186c_eSenseLo) := by
        rw [sub_self, add_zero, p186c_zero_sub, p186c_zero_sub, sub_zero,
            add_zero, add_zero, zero_add,
            add_comm (-(i m186c_eRef)) (i m186c_eForceLo),
            ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = m175_nof_divergence m186c_kelvinGraph i m186c_vKelvinLo := by
        unfold m175_nof_divergence
        rw [p186c_finSum6_expand]
        rfl
      _ = 0 := hkcl_lo
  have heq_flo : i m186c_eForceLo = i m186c_eForceHi := by
    have h1 : i m186c_eForceLo - i m186c_eRef = i m186c_eSenseLo :=
      NonOrderedField.sub_eq_zero_iff.mp h_lo
    calc i m186c_eForceLo
      _ = (i m186c_eForceLo - i m186c_eRef) + i m186c_eRef :=
        (p186c_sub_add_cancel (i m186c_eForceLo) (i m186c_eRef)).symm
      _ = i m186c_eSensePort + (i m186c_eForceHi - i m186c_eSensePort) := by
        rw [h1, heq_slo, heq_ref]
      _ = i m186c_eForceHi := p186c_add_sub_cancel (i m186c_eSensePort) (i m186c_eForceHi)
  exact ⟨heq_shi, heq_slo, heq_ref, heq_flo⟩

/-- **Theorem 186.14 (`m186_kelvin_four_wire_sense_annihilates_arbitrary_lead_and_contact_resistance`)**:
    **Constructive Four-Wire Kelvin Sense Lead/Contact Invariance & One-Shot Finite-`R_in` Pre-Compensation Theorem**:
    Derived constructively from internal KCL (`m175_nof_divergence = 0`) and branch Ohm equations
    (`m175_nof_coboundary`) on `m186c_kelvinGraph`:
    (a) With high-input-impedance differential sense (`i eSensePort = 0`) across stock reference `R_ref`,
        the differential sensed voltage `phi vSenseHi - phi vSenseLo` equals `R_ref * I_load` with
        **ZERO dependence on arbitrary unknown `r_force_hi, r_force_lo, r_sense_hi, r_sense_lo`**,
        whereas the naive 2-wire force-port reading `phi vForceHi - phi vForceLo` suffers systematic error
        `(r_force_hi + r_force_lo) * I_load` (strictly positive whenever `r_force_hi + r_force_lo > 0` and `I_load > 0`);
    (b) For finite sense input resistance `R_in` (`0 < R_ref < R_in`), placing the one-shot pre-compensated
        stock reference `R_stock_comp := m186c_kelvinPrecompStock R_ref R_in r_sense_hi r_sense_lo > 0`
        (which equals `m186c_kelvinDirectPrecompStock R_ref R_in = (R_ref * R_in) / (R_in - R_ref)` at zero
        sense-lead resistance) cancels finite-`R_in` shunting in one closed-form formula (`phi vSenseHi - phi vSenseLo = R_ref * I_load`,
        still completely invariant to arbitrary `r_force_hi, r_force_lo`). -/
theorem m186_kelvin_four_wire_sense_annihilates_arbitrary_lead_and_contact_resistance
    {F : Type u} [OrderedField F] :
    (∀ (R_ref I_load r_force_hi r_force_lo r_sense_hi r_sense_lo : F)
       (phi : Fin 6 → F) (i : Fin 6 → F),
      m175_nof_divergence m186c_kelvinGraph i m186c_vKelvinHi = 0 →
      m175_nof_divergence m186c_kelvinGraph i m186c_vKelvinLo = 0 →
      m175_nof_divergence m186c_kelvinGraph i m186c_vSenseHi = 0 →
      m175_nof_divergence m186c_kelvinGraph i m186c_vSenseLo = 0 →
      i m186c_eForceHi = I_load →
      i m186c_eSensePort = 0 →
      m175_nof_coboundary m186c_kelvinGraph phi m186c_eForceHi = r_force_hi * i m186c_eForceHi →
      m175_nof_coboundary m186c_kelvinGraph phi m186c_eRef = R_ref * i m186c_eRef →
      m175_nof_coboundary m186c_kelvinGraph phi m186c_eForceLo = r_force_lo * i m186c_eForceLo →
      m175_nof_coboundary m186c_kelvinGraph phi m186c_eSenseHi = r_sense_hi * i m186c_eSenseHi →
      m175_nof_coboundary m186c_kelvinGraph phi m186c_eSenseLo = r_sense_lo * i m186c_eSenseLo →
      phi m186c_vSenseHi - phi m186c_vSenseLo = R_ref * I_load ∧
      (phi m186c_vForceHi - phi m186c_vForceLo) - R_ref * I_load =
        (r_force_hi + r_force_lo) * I_load ∧
      ((0 : F) < r_force_hi + r_force_lo → (0 : F) < I_load →
        (0 : F) < (phi m186c_vForceHi - phi m186c_vForceLo) - R_ref * I_load)) ∧
    (∀ (R_ref R_in I_load r_force_hi r_force_lo r_sense_hi r_sense_lo : F),
      (0 : F) < R_ref →
      R_ref < R_in →
      (0 : F) ≤ r_sense_hi →
      (0 : F) ≤ r_sense_lo →
      let R_stock_comp : F := m186c_kelvinPrecompStock R_ref R_in r_sense_hi r_sense_lo
      (0 : F) < R_stock_comp ∧
      (m186c_kelvinDirectPrecompStock R_ref R_in * R_in) /
        (m186c_kelvinDirectPrecompStock R_ref R_in + R_in) = R_ref ∧
      (∀ (phi : Fin 6 → F) (i : Fin 6 → F),
        m175_nof_divergence m186c_kelvinGraph i m186c_vKelvinHi = 0 →
        m175_nof_divergence m186c_kelvinGraph i m186c_vKelvinLo = 0 →
        m175_nof_divergence m186c_kelvinGraph i m186c_vSenseHi = 0 →
        m175_nof_divergence m186c_kelvinGraph i m186c_vSenseLo = 0 →
        i m186c_eForceHi = I_load →
        m175_nof_coboundary m186c_kelvinGraph phi m186c_eForceHi = r_force_hi * i m186c_eForceHi →
        m175_nof_coboundary m186c_kelvinGraph phi m186c_eRef = R_stock_comp * i m186c_eRef →
        m175_nof_coboundary m186c_kelvinGraph phi m186c_eForceLo = r_force_lo * i m186c_eForceLo →
        m175_nof_coboundary m186c_kelvinGraph phi m186c_eSenseHi = r_sense_hi * i m186c_eSenseHi →
        m175_nof_coboundary m186c_kelvinGraph phi m186c_eSensePort = R_in * i m186c_eSensePort →
        m175_nof_coboundary m186c_kelvinGraph phi m186c_eSenseLo = r_sense_lo * i m186c_eSenseLo →
        phi m186c_vSenseHi - phi m186c_vSenseLo = R_ref * I_load)) := by
  refine ⟨?_, ?_⟩
  · intro R_ref I_load r_force_hi r_force_lo r_sense_hi r_sense_lo phi i
      hkcl_hi hkcl_lo hkcl_shi hkcl_slo hi_force hi_sense
      hohm_fhi hohm_ref hohm_flo hohm_shi hohm_slo
    have hkcl := p186c_kelvin_internal_kcl i hkcl_hi hkcl_lo hkcl_shi hkcl_slo
    have hi_shi0 : i m186c_eSenseHi = 0 := hkcl.1.trans hi_sense
    have hi_slo0 : i m186c_eSenseLo = 0 := hkcl.2.1.trans hi_sense
    have hi_ref : i m186c_eRef = I_load := by
      rw [hkcl.2.2.1, hi_force, hi_sense, sub_zero]
    have hi_flo : i m186c_eForceLo = I_load := hkcl.2.2.2.trans hi_force
    have hdrop_shi : phi m186c_vKelvinHi - phi m186c_vSenseHi = 0 := by
      have h : phi m186c_vKelvinHi - phi m186c_vSenseHi = r_sense_hi * i m186c_eSenseHi := hohm_shi
      rw [hi_shi0, mul_zero] at h
      exact h
    have hdrop_slo : phi m186c_vSenseLo - phi m186c_vKelvinLo = 0 := by
      have h : phi m186c_vSenseLo - phi m186c_vKelvinLo = r_sense_lo * i m186c_eSenseLo := hohm_slo
      rw [hi_slo0, mul_zero] at h
      exact h
    have hpot_shi : phi m186c_vSenseHi = phi m186c_vKelvinHi :=
      (NonOrderedField.sub_eq_zero_iff.mp hdrop_shi).symm
    have hpot_slo : phi m186c_vSenseLo = phi m186c_vKelvinLo :=
      NonOrderedField.sub_eq_zero_iff.mp hdrop_slo
    have hdrop_ref : phi m186c_vKelvinHi - phi m186c_vKelvinLo = R_ref * I_load := by
      have h : phi m186c_vKelvinHi - phi m186c_vKelvinLo = R_ref * i m186c_eRef := hohm_ref
      rw [hi_ref] at h
      exact h
    have h_sensed : phi m186c_vSenseHi - phi m186c_vSenseLo = R_ref * I_load := by
      rw [hpot_shi, hpot_slo]
      exact hdrop_ref
    have hdrop_fhi : phi m186c_vForceHi - phi m186c_vKelvinHi = r_force_hi * I_load := by
      have h : phi m186c_vForceHi - phi m186c_vKelvinHi = r_force_hi * i m186c_eForceHi := hohm_fhi
      rw [hi_force] at h
      exact h
    have hdrop_flo : phi m186c_vKelvinLo - phi m186c_vForceLo = r_force_lo * I_load := by
      have h : phi m186c_vKelvinLo - phi m186c_vForceLo = r_force_lo * i m186c_eForceLo := hohm_flo
      rw [hi_flo] at h
      exact h
    have h_2wire_err :
        (phi m186c_vForceHi - phi m186c_vForceLo) - R_ref * I_load =
        (r_force_hi + r_force_lo) * I_load := by
      have h_tele :
          phi m186c_vForceHi - phi m186c_vForceLo =
          ((phi m186c_vForceHi - phi m186c_vKelvinHi) +
           (phi m186c_vKelvinHi - phi m186c_vKelvinLo)) +
          (phi m186c_vKelvinLo - phi m186c_vForceLo) := by
        rw [sub_add_sub_cancel, sub_add_sub_cancel]
      rw [h_tele, hdrop_fhi, hdrop_ref, hdrop_flo,
          add_comm (r_force_hi * I_load) (R_ref * I_load),
          add_assoc (R_ref * I_load) (r_force_hi * I_load) (r_force_lo * I_load),
          add_comm (R_ref * I_load) (r_force_hi * I_load + r_force_lo * I_load),
          p186c_add_sub_cancel_right, ← add_mul]
    exact ⟨h_sensed, h_2wire_err, fun hr hI => by
      rw [h_2wire_err]
      exact OrderedField.mul_pos hr hI⟩
  · intro R_ref R_in I_load r_force_hi r_force_lo r_sense_hi r_sense_lo
      hRref hRlt hr_shi hr_slo R_stock_comp
    have hRin_pos : (0 : F) < R_in := OrderedField.lt_trans hRref hRlt
    have hDiff_pos : (0 : F) < R_in - R_ref := p186c_sub_pos_of_lt hRlt
    have hDiff_ne : R_in - R_ref ≠ 0 := ne_of_gt hDiff_pos
    let R_loop : F := R_in + r_sense_hi + r_sense_lo
    have hLoop_pos : (0 : F) < R_loop :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hRin_pos hr_shi) hr_slo
    have hStock_pos : (0 : F) < R_stock_comp :=
      p186c_div_pos (OrderedField.mul_pos hRref hLoop_pos) hDiff_pos
    have hDirect :
        (m186c_kelvinDirectPrecompStock R_ref R_in * R_in) /
          (m186c_kelvinDirectPrecompStock R_ref R_in + R_in) = R_ref := by
      unfold m186c_kelvinDirectPrecompStock
      let X : F := (R_ref * R_in) / (R_in - R_ref) + R_in
      have hDen_eq : X * (R_in - R_ref) = R_in * R_in := by
        show ((R_ref * R_in) / (R_in - R_ref) + R_in) * (R_in - R_ref) = R_in * R_in
        calc ((R_ref * R_in) / (R_in - R_ref) + R_in) * (R_in - R_ref)
          _ = ((R_ref * R_in) / (R_in - R_ref)) * (R_in - R_ref) + R_in * (R_in - R_ref) :=
            add_mul _ _ _
          _ = R_ref * R_in + (R_in * R_in - R_in * R_ref) := by
            rw [p186c_div_mul_cancel (R_ref * R_in) hDiff_ne, mul_sub]
          _ = R_in * R_ref + (R_in * R_in - R_in * R_ref) := by rw [mul_comm R_ref R_in]
          _ = R_in * R_in := p186c_add_sub_cancel (R_in * R_ref) (R_in * R_in)
      have hDen_pos : (0 : F) < X :=
        add_pos (p186c_div_pos (OrderedField.mul_pos hRref hRin_pos) hDiff_pos) hRin_pos
      have hDen_ne : X ≠ 0 := ne_of_gt hDen_pos
      apply Eq.symm
      apply (NonOrderedField.eq_div_iff_mul_eq hDen_ne).mpr
      apply NonOrderedField.eq_of_mul_left_cancel hDiff_ne
      calc (R_in - R_ref) * (X * R_ref)
        _ = ((R_in - R_ref) * X) * R_ref := (mul_assoc (R_in - R_ref) X R_ref).symm
        _ = (X * (R_in - R_ref)) * R_ref := by rw [mul_comm (R_in - R_ref) X]
        _ = (R_in * R_in) * R_ref := by rw [hDen_eq]
        _ = (R_ref * R_in) * R_in := by
          rw [mul_comm (R_in * R_in) R_ref, ← mul_assoc R_ref R_in R_in]
        _ = ((R_in - R_ref) * ((R_ref * R_in) / (R_in - R_ref))) * R_in := by
          rw [NonOrderedField.mul_div_cancel_left (R_ref * R_in) hDiff_ne]
        _ = (R_in - R_ref) * (((R_ref * R_in) / (R_in - R_ref)) * R_in) :=
          mul_assoc (R_in - R_ref) _ R_in
    refine ⟨hStock_pos, hDirect, ?_⟩
    intro phi i hkcl_hi hkcl_lo hkcl_shi hkcl_slo hi_force
      _hohm_fhi hohm_ref _hohm_flo hohm_shi hohm_port hohm_slo
    have hkcl := p186c_kelvin_internal_kcl i hkcl_hi hkcl_lo hkcl_shi hkcl_slo
    let isense : F := i m186c_eSensePort
    have hloop_pot :
        phi m186c_vKelvinHi - phi m186c_vKelvinLo =
        ((phi m186c_vKelvinHi - phi m186c_vSenseHi) +
         (phi m186c_vSenseHi - phi m186c_vSenseLo)) +
        (phi m186c_vSenseLo - phi m186c_vKelvinLo) := by
      rw [sub_add_sub_cancel, sub_add_sub_cancel]
    have h_ref_eq : phi m186c_vKelvinHi - phi m186c_vKelvinLo = R_stock_comp * (I_load - isense) := by
      have h : phi m186c_vKelvinHi - phi m186c_vKelvinLo = R_stock_comp * i m186c_eRef := hohm_ref
      rw [hkcl.2.2.1, hi_force] at h
      exact h
    have h_shi_eq : phi m186c_vKelvinHi - phi m186c_vSenseHi = r_sense_hi * isense := by
      have h : phi m186c_vKelvinHi - phi m186c_vSenseHi = r_sense_hi * i m186c_eSenseHi := hohm_shi
      rw [hkcl.1] at h
      exact h
    have h_port_eq : phi m186c_vSenseHi - phi m186c_vSenseLo = R_in * isense := hohm_port
    have h_slo_eq : phi m186c_vSenseLo - phi m186c_vKelvinLo = r_sense_lo * isense := by
      have h : phi m186c_vSenseLo - phi m186c_vKelvinLo = r_sense_lo * i m186c_eSenseLo := hohm_slo
      rw [hkcl.2.1] at h
      exact h
    have h_loop_balance : (R_stock_comp + R_loop) * isense = R_stock_comp * I_load := by
      have h1 : R_stock_comp * (I_load - isense) = R_loop * isense := by
        calc R_stock_comp * (I_load - isense)
          _ = phi m186c_vKelvinHi - phi m186c_vKelvinLo := h_ref_eq.symm
          _ = (r_sense_hi * isense + R_in * isense) + r_sense_lo * isense := by
            rw [hloop_pot, h_shi_eq, h_port_eq, h_slo_eq]
          _ = ((R_in + r_sense_hi) + r_sense_lo) * isense := by
            rw [add_comm (r_sense_hi * isense) (R_in * isense), ← add_mul, ← add_mul]
      calc (R_stock_comp + R_loop) * isense
        _ = R_stock_comp * isense + R_loop * isense := add_mul R_stock_comp R_loop isense
        _ = R_stock_comp * isense + R_stock_comp * (I_load - isense) := by rw [← h1]
        _ = R_stock_comp * (isense + (I_load - isense)) := (mul_add _ _ _).symm
        _ = R_stock_comp * I_load := by rw [p186c_add_sub_cancel isense I_load]
    have h_denom_ident : (R_stock_comp + R_loop) * (R_in - R_ref) = R_in * R_loop := by
      show ((R_ref * R_loop) / (R_in - R_ref) + R_loop) * (R_in - R_ref) = R_in * R_loop
      calc ((R_ref * R_loop) / (R_in - R_ref) + R_loop) * (R_in - R_ref)
        _ = ((R_ref * R_loop) / (R_in - R_ref)) * (R_in - R_ref) + R_loop * (R_in - R_ref) :=
          add_mul _ _ _
        _ = R_ref * R_loop + (R_loop * R_in - R_loop * R_ref) := by
          rw [p186c_div_mul_cancel (R_ref * R_loop) hDiff_ne, mul_sub]
        _ = R_loop * R_ref + (R_loop * R_in - R_loop * R_ref) := by rw [mul_comm R_ref R_loop]
        _ = R_loop * R_in := p186c_add_sub_cancel (R_loop * R_ref) (R_loop * R_in)
        _ = R_in * R_loop := mul_comm R_loop R_in
    have hLoop_ne : R_loop ≠ 0 := ne_of_gt hLoop_pos
    rw [h_port_eq]
    apply NonOrderedField.eq_of_mul_left_cancel hLoop_ne
    calc R_loop * (R_in * isense)
      _ = (R_in * R_loop) * isense := by
        rw [← mul_assoc R_loop R_in isense, mul_comm R_loop R_in]
      _ = ((R_stock_comp + R_loop) * (R_in - R_ref)) * isense := by rw [← h_denom_ident]
      _ = (R_in - R_ref) * ((R_stock_comp + R_loop) * isense) := by
        rw [mul_comm (R_stock_comp + R_loop) (R_in - R_ref),
            mul_assoc (R_in - R_ref) (R_stock_comp + R_loop) isense]
      _ = ((R_in - R_ref) * R_stock_comp) * I_load := by
        rw [h_loop_balance, ← mul_assoc (R_in - R_ref) R_stock_comp I_load]
      _ = (R_ref * R_loop) * I_load := by
        show ((R_in - R_ref) * ((R_ref * R_loop) / (R_in - R_ref))) * I_load = _
        rw [NonOrderedField.mul_div_cancel_left (R_ref * R_loop) hDiff_ne]
      _ = R_loop * (R_ref * I_load) := by
        rw [mul_comm R_ref R_loop, mul_assoc R_loop R_ref I_load]


/-! ### Theorem 186.15 (`T186.15`): Balanced Differential Pair Common-Mode Parasitic / Supply / Thermal Rejection & Exact Bilinear Mismatch Residual -/

/-- Receiver rail potential on a differential transmission / bridge rail carrying signal `v_sig`,
    supply ripple `dV_supply`, thermal offset `dV_therm`, and series trace drop `r_rail * i_rail`. -/
def m186c_diffRailPotential {F : Type u} [OrderedField F]
    (v_sig dV_supply dV_therm r_rail i_rail : F) : F :=
  ((v_sig + dV_supply) + dV_therm) - r_rail * i_rail

/-- **Theorem 186.15 (`m186_symmetric_differential_pair_common_mode_parasitic_and_supply_rejection`)**:
    **Balanced Differential Pair Common-Mode Annihilation & Exact Bilinear Mismatch Residual Theorem**:
    For a two-rail differential bridge / transmission pair `V_plus, V_minus`:
    1. **Exact Matched Common-Mode Cancellation**: when both rails carry arbitrary common-mode supply
       ripple `ΔV_supply`, arbitrary thermal offset `ΔV_therm`, and equal matched parasitic trace drops
       `r_trace * I_cm`, the differential output `V_plus - V_minus` cancels `ΔV_supply`, `ΔV_therm`,
       and `r_trace * I_cm` **identically to `0`** (and under differential excitation `I_plus = I_cm + I_dm`,
       `I_minus = I_cm - I_dm`, depends solely on `v_sig_plus - v_sig_minus` and `I_dm`);
    2. **Exact Bilinear Mismatch Residual Quantification**: under arbitrary trace, current, supply, and
       thermal mismatches, the parasitic trace drop difference and differential rail residual satisfy:
       - `r_plus * I_plus - r_minus * I_minus = r_minus * (I_plus - I_minus) + ((r_plus - r_minus) * (I_plus - I_minus)) / 2 + ((r_plus - r_minus) * (I_plus + I_minus)) / 2`,
       - `r_plus * I_plus - r_minus * I_minus = ((r_plus + r_minus) / 2) * (I_plus - I_minus) + (r_plus - r_minus) * ((I_plus + I_minus) / 2)`,
       - `r_plus * I_plus + r_minus * I_minus = ((r_plus + r_minus) * (I_plus + I_minus)) / 2 + ((r_plus - r_minus) * (I_plus - I_minus)) / 2`, and
       - `(V_plus - V_minus) - ((v_sig_plus - v_sig_minus) - r_minus * (I_plus - I_minus)) = (dV_supply_plus - dV_supply_minus) + (dV_therm_plus - dV_therm_minus) - (((r_plus - r_minus) * (I_plus - I_minus)) / 2 + ((r_plus - r_minus) * (I_plus + I_minus)) / 2)`. -/
theorem m186_symmetric_differential_pair_common_mode_parasitic_and_supply_rejection
    {F : Type u} [OrderedField F] :
    (∀ (v_cm dV_supply dV_therm r_trace I_cm : F),
      m186c_diffRailPotential v_cm dV_supply dV_therm r_trace I_cm -
        m186c_diffRailPotential v_cm dV_supply dV_therm r_trace I_cm = 0) ∧
    (∀ (v_sig_plus v_sig_minus dV_supply dV_therm r_trace I_cm I_dm : F),
      m186c_diffRailPotential v_sig_plus dV_supply dV_therm r_trace (I_cm + I_dm) -
        m186c_diffRailPotential v_sig_minus dV_supply dV_therm r_trace (I_cm - I_dm) =
      (v_sig_plus - v_sig_minus) - ((2 : F) * r_trace) * I_dm) ∧
    (∀ (r_plus r_minus I_plus I_minus : F),
      r_plus * I_plus - r_minus * I_minus =
        r_minus * (I_plus - I_minus) +
        ((r_plus - r_minus) * (I_plus - I_minus)) / (2 : F) +
        ((r_plus - r_minus) * (I_plus + I_minus)) / (2 : F) ∧
      r_plus * I_plus - r_minus * I_minus =
        ((r_plus + r_minus) / (2 : F)) * (I_plus - I_minus) +
        (r_plus - r_minus) * ((I_plus + I_minus) / (2 : F)) ∧
      r_plus * I_plus + r_minus * I_minus =
        ((r_plus + r_minus) * (I_plus + I_minus)) / (2 : F) +
        ((r_plus - r_minus) * (I_plus - I_minus)) / (2 : F)) ∧
    (∀ (v_sig_plus v_sig_minus dV_supply_plus dV_supply_minus
        dV_therm_plus dV_therm_minus r_plus r_minus I_plus I_minus : F),
      let V_plus := m186c_diffRailPotential v_sig_plus dV_supply_plus dV_therm_plus r_plus I_plus
      let V_minus := m186c_diffRailPotential v_sig_minus dV_supply_minus dV_therm_minus r_minus I_minus
      (V_plus - V_minus) - ((v_sig_plus - v_sig_minus) - r_minus * (I_plus - I_minus)) =
        (dV_supply_plus - dV_supply_minus) + (dV_therm_plus - dV_therm_minus) -
        (((r_plus - r_minus) * (I_plus - I_minus)) / (2 : F) +
         ((r_plus - r_minus) * (I_plus + I_minus)) / (2 : F))) := by
  have h2_ne : (2 : F) ≠ 0 := p186c_two_ne_zero
  have h_sub_sub_comm : ∀ a b c d : F, (a - b) - (c - d) = (a - c) - (b - d) := by
    intro a b c d
    calc (a - b) - (c - d)
      _ = (a + (-b)) + (-(c + (-d))) := by
        rw [sub_eq_add_neg, sub_eq_add_neg c d, sub_eq_add_neg]
      _ = (a + (-b)) + ((-c) + d) := by rw [neg_add, neg_neg]
      _ = (a + (-c)) + ((-b) + d) := add_add_add_comm a (-b) (-c) d
      _ = (a - c) + (-(b - d)) := by
        rw [← sub_eq_add_neg a c, sub_eq_add_neg b d, neg_add, neg_neg]
      _ = (a - c) - (b - d) := (sub_eq_add_neg (a - c) (b - d)).symm
  have h_bilinear_diff : ∀ (r_plus r_minus I_plus I_minus : F),
      r_plus * I_plus - r_minus * I_minus =
        r_minus * (I_plus - I_minus) +
        ((r_plus - r_minus) * (I_plus - I_minus)) / (2 : F) +
        ((r_plus - r_minus) * (I_plus + I_minus)) / (2 : F) := by
    intro r_plus r_minus I_plus I_minus
    have h_half_sum :
        ((r_plus - r_minus) * (I_plus - I_minus)) / (2 : F) +
        ((r_plus - r_minus) * (I_plus + I_minus)) / (2 : F) =
        (r_plus - r_minus) * I_plus := by
      apply NonOrderedField.eq_of_mul_left_cancel h2_ne
      calc (2 : F) * (((r_plus - r_minus) * (I_plus - I_minus)) / (2 : F) +
                      ((r_plus - r_minus) * (I_plus + I_minus)) / (2 : F))
        _ = (2 : F) * (((r_plus - r_minus) * (I_plus - I_minus)) / (2 : F)) +
            (2 : F) * (((r_plus - r_minus) * (I_plus + I_minus)) / (2 : F)) :=
          mul_add 2 _ _
        _ = (r_plus - r_minus) * (I_plus - I_minus) +
            (r_plus - r_minus) * (I_plus + I_minus) := by
          rw [NonOrderedField.mul_div_cancel_left _ h2_ne,
              NonOrderedField.mul_div_cancel_left _ h2_ne]
        _ = (r_plus - r_minus) * ((I_plus - I_minus) + (I_plus + I_minus)) :=
          (mul_add (r_plus - r_minus) _ _).symm
        _ = (r_plus - r_minus) * ((2 : F) * I_plus) := by
          have hI : (I_plus - I_minus) + (I_plus + I_minus) = (2 : F) * I_plus := by
            calc (I_plus - I_minus) + (I_plus + I_minus)
              _ = I_plus + ((-I_minus) + (I_minus + I_plus)) := by
                rw [sub_eq_add_neg, add_comm I_plus I_minus, add_assoc]
              _ = I_plus + I_plus := by
                rw [← add_assoc (-I_minus) I_minus I_plus, neg_add_cancel, zero_add]
              _ = (2 : F) * I_plus := (p186c_two_mul I_plus).symm
          rw [hI]
        _ = (2 : F) * ((r_plus - r_minus) * I_plus) := by
          rw [← mul_assoc (r_plus - r_minus) 2 I_plus,
              mul_comm (r_plus - r_minus) 2,
              mul_assoc 2 (r_plus - r_minus) I_plus]
    rw [add_assoc (r_minus * (I_plus - I_minus)), h_half_sum]
    calc r_plus * I_plus - r_minus * I_minus
      _ = (r_plus * I_plus - r_minus * I_plus) + (r_minus * I_plus - r_minus * I_minus) :=
        (sub_add_sub_cancel (r_plus * I_plus) (r_minus * I_plus) (r_minus * I_minus)).symm
      _ = r_minus * (I_plus - I_minus) + (r_plus - r_minus) * I_plus := by
        rw [← sub_mul r_plus r_minus I_plus, ← mul_sub r_minus I_plus I_minus,
            add_comm ((r_plus - r_minus) * I_plus) (r_minus * (I_plus - I_minus))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v_cm dV_supply dV_therm r_trace I_cm
    exact sub_self _
  · intro v_sig_plus v_sig_minus dV_supply dV_therm r_trace I_cm I_dm
    unfold m186c_diffRailPotential
    have h_cancel_add : ∀ x y c : F, (x + c) - (y + c) = x - y := by
      intro x y c
      calc (x + c) - (y + c)
        _ = (x + (-y)) + (c + (-c)) := by
          rw [sub_eq_add_neg, neg_add, add_add_add_comm]
        _ = (x - y) + 0 := by rw [← sub_eq_add_neg x y, add_neg_cancel]
        _ = x - y := add_zero (x - y)
    have h_sig_only :
        ((v_sig_plus + dV_supply) + dV_therm) - ((v_sig_minus + dV_supply) + dV_therm) =
        v_sig_plus - v_sig_minus := by
      rw [h_cancel_add (v_sig_plus + dV_supply) (v_sig_minus + dV_supply) dV_therm,
          h_cancel_add v_sig_plus v_sig_minus dV_supply]
    have hdm2 : (I_cm + I_dm) - (I_cm - I_dm) = I_dm + I_dm := by
      calc (I_cm + I_dm) - (I_cm - I_dm)
        _ = (I_cm + (-I_cm)) + (I_dm + I_dm) := by
          rw [sub_eq_add_neg I_cm I_dm, sub_eq_add_neg, neg_add, neg_neg,
              add_add_add_comm I_cm I_dm (-I_cm) I_dm]
        _ = 0 + (I_dm + I_dm) := by rw [add_neg_cancel]
        _ = I_dm + I_dm := zero_add _
    have h_trace_diff :
        r_trace * (I_cm + I_dm) - r_trace * (I_cm - I_dm) = ((2 : F) * r_trace) * I_dm := by
      calc r_trace * (I_cm + I_dm) - r_trace * (I_cm - I_dm)
        _ = r_trace * ((I_cm + I_dm) - (I_cm - I_dm)) := (mul_sub r_trace _ _).symm
        _ = r_trace * (I_dm + I_dm) := by rw [hdm2]
        _ = r_trace * ((2 : F) * I_dm) := by rw [← p186c_two_mul I_dm]
        _ = ((2 : F) * r_trace) * I_dm := by
          rw [← mul_assoc r_trace 2 I_dm, mul_comm r_trace 2]
    rw [h_sub_sub_comm, h_sig_only, h_trace_diff]
  · intro r_plus r_minus I_plus I_minus
    refine ⟨h_bilinear_diff r_plus r_minus I_plus I_minus, ?_, ?_⟩
    · apply NonOrderedField.eq_of_mul_left_cancel h2_ne
      calc (2 : F) * (r_plus * I_plus - r_minus * I_minus)
        _ = (r_plus * I_plus - r_minus * I_minus) + (r_plus * I_plus - r_minus * I_minus) :=
          p186c_two_mul _
        _ = ((r_plus + r_minus) * (I_plus - I_minus)) +
            ((r_plus - r_minus) * (I_plus + I_minus)) := by
          have hrhs :
              ((r_plus + r_minus) * (I_plus - I_minus)) +
              ((r_plus - r_minus) * (I_plus + I_minus)) =
              (r_plus * I_plus - r_minus * I_minus) + (r_plus * I_plus - r_minus * I_minus) := by
            calc ((r_plus + r_minus) * (I_plus - I_minus)) +
                 ((r_plus - r_minus) * (I_plus + I_minus))
              _ = ((r_plus * I_plus - r_plus * I_minus) + (r_minus * I_plus - r_minus * I_minus)) +
                  ((r_plus * I_plus + r_plus * I_minus) - (r_minus * I_plus + r_minus * I_minus)) := by
                rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add]
              _ = ((r_plus * I_plus + (-(r_plus * I_minus))) +
                   (r_plus * I_plus + r_plus * I_minus)) +
                  ((r_minus * I_plus - r_minus * I_minus) +
                   (-(r_minus * I_plus + r_minus * I_minus))) := by
                rw [sub_eq_add_neg (r_plus * I_plus) (r_plus * I_minus),
                    sub_eq_add_neg (r_plus * I_plus + r_plus * I_minus),
                    add_add_add_comm]
              _ = (r_plus * I_plus + r_plus * I_plus) -
                  (r_minus * I_minus + r_minus * I_minus) := by
                have hA :
                    (r_plus * I_plus + (-(r_plus * I_minus))) +
                    (r_plus * I_plus + r_plus * I_minus) =
                    r_plus * I_plus + r_plus * I_plus := by
                  rw [add_add_add_comm, neg_add_cancel, add_zero]
                have hB :
                    (r_minus * I_plus - r_minus * I_minus) +
                    (-(r_minus * I_plus + r_minus * I_minus)) =
                    -(r_minus * I_minus + r_minus * I_minus) := by
                  rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← neg_add]
                rw [hA, hB, ← sub_eq_add_neg]
              _ = (r_plus * I_plus - r_minus * I_minus) +
                  (r_plus * I_plus - r_minus * I_minus) :=
                (sub_add_sub_comm _ _ _ _).symm
          exact hrhs.symm
        _ = (2 : F) * (((r_plus + r_minus) / (2 : F)) * (I_plus - I_minus)) +
            (2 : F) * ((r_plus - r_minus) * ((I_plus + I_minus) / (2 : F))) := by
          have h1 : (2 : F) * (((r_plus + r_minus) / (2 : F)) * (I_plus - I_minus)) =
              (r_plus + r_minus) * (I_plus - I_minus) := by
            rw [← mul_assoc 2 ((r_plus + r_minus) / 2) _,
                NonOrderedField.mul_div_cancel_left _ h2_ne]
          have h2 : (2 : F) * ((r_plus - r_minus) * ((I_plus + I_minus) / (2 : F))) =
              (r_plus - r_minus) * (I_plus + I_minus) := by
            rw [← mul_assoc 2 (r_plus - r_minus) _, mul_comm 2 (r_plus - r_minus),
                mul_assoc (r_plus - r_minus) 2 _,
                NonOrderedField.mul_div_cancel_left _ h2_ne]
          rw [h1, h2]
        _ = (2 : F) * (((r_plus + r_minus) / (2 : F)) * (I_plus - I_minus) +
                       (r_plus - r_minus) * ((I_plus + I_minus) / (2 : F))) :=
          (mul_add 2 _ _).symm
    · apply NonOrderedField.eq_of_mul_left_cancel h2_ne
      calc (2 : F) * (r_plus * I_plus + r_minus * I_minus)
        _ = (r_plus * I_plus + r_minus * I_minus) + (r_plus * I_plus + r_minus * I_minus) :=
          p186c_two_mul _
        _ = ((r_plus + r_minus) * (I_plus + I_minus)) +
            ((r_plus - r_minus) * (I_plus - I_minus)) := by
          have hrhs :
              ((r_plus + r_minus) * (I_plus + I_minus)) +
              ((r_plus - r_minus) * (I_plus - I_minus)) =
              (r_plus * I_plus + r_minus * I_minus) + (r_plus * I_plus + r_minus * I_minus) := by
            calc ((r_plus + r_minus) * (I_plus + I_minus)) +
                 ((r_plus - r_minus) * (I_plus - I_minus))
              _ = ((r_plus * I_plus + r_plus * I_minus) + (r_minus * I_plus + r_minus * I_minus)) +
                  ((r_plus * I_plus - r_plus * I_minus) - (r_minus * I_plus - r_minus * I_minus)) := by
                rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
              _ = ((r_plus * I_plus + r_plus * I_minus) +
                   (r_plus * I_plus + (-(r_plus * I_minus)))) +
                  ((r_minus * I_plus + r_minus * I_minus) +
                   ((-(r_minus * I_plus)) + r_minus * I_minus)) := by
                rw [sub_eq_add_neg (r_plus * I_plus) (r_plus * I_minus),
                    sub_eq_add_neg (r_minus * I_plus) (r_minus * I_minus),
                    sub_eq_add_neg (r_plus * I_plus + (-(r_plus * I_minus))),
                    neg_add, neg_neg, add_add_add_comm]
              _ = (r_plus * I_plus + r_plus * I_plus) +
                  (r_minus * I_minus + r_minus * I_minus) := by
                have hA :
                    (r_plus * I_plus + r_plus * I_minus) +
                    (r_plus * I_plus + (-(r_plus * I_minus))) =
                    r_plus * I_plus + r_plus * I_plus := by
                  rw [add_add_add_comm, add_neg_cancel, add_zero]
                have hB :
                    (r_minus * I_plus + r_minus * I_minus) +
                    ((-(r_minus * I_plus)) + r_minus * I_minus) =
                    r_minus * I_minus + r_minus * I_minus := by
                  rw [add_add_add_comm, add_neg_cancel, zero_add]
                rw [hA, hB]
              _ = (r_plus * I_plus + r_minus * I_minus) +
                  (r_plus * I_plus + r_minus * I_minus) :=
                add_add_add_comm _ _ _ _
          exact hrhs.symm
        _ = (2 : F) * (((r_plus + r_minus) * (I_plus + I_minus)) / (2 : F)) +
            (2 : F) * (((r_plus - r_minus) * (I_plus - I_minus)) / (2 : F)) := by
          rw [NonOrderedField.mul_div_cancel_left _ h2_ne,
              NonOrderedField.mul_div_cancel_left _ h2_ne]
        _ = (2 : F) * (((r_plus + r_minus) * (I_plus + I_minus)) / (2 : F) +
                       ((r_plus - r_minus) * (I_plus - I_minus)) / (2 : F)) :=
          (mul_add 2 _ _).symm
  · intro v_sig_plus v_sig_minus dV_supply_plus dV_supply_minus
      dV_therm_plus dV_therm_minus r_plus r_minus I_plus I_minus V_plus V_minus
    show ((((v_sig_plus + dV_supply_plus) + dV_therm_plus) - r_plus * I_plus) -
          (((v_sig_minus + dV_supply_minus) + dV_therm_minus) - r_minus * I_minus)) -
         ((v_sig_plus - v_sig_minus) - r_minus * (I_plus - I_minus)) = _
    have hV_diff :
        (((v_sig_plus + dV_supply_plus) + dV_therm_plus) - r_plus * I_plus) -
        (((v_sig_minus + dV_supply_minus) + dV_therm_minus) - r_minus * I_minus) =
        (((v_sig_plus - v_sig_minus) + (dV_supply_plus - dV_supply_minus)) +
         (dV_therm_plus - dV_therm_minus)) -
        (r_plus * I_plus - r_minus * I_minus) := by
      rw [h_sub_sub_comm, ← sub_add_sub_comm, ← sub_add_sub_comm]
    rw [hV_diff, h_sub_sub_comm,
        add_assoc (v_sig_plus - v_sig_minus),
        add_comm (v_sig_plus - v_sig_minus),
        p186c_add_sub_cancel_right]
    have h_drop_res :
        (r_plus * I_plus - r_minus * I_minus) - r_minus * (I_plus - I_minus) =
        ((r_plus - r_minus) * (I_plus - I_minus)) / (2 : F) +
        ((r_plus - r_minus) * (I_plus + I_minus)) / (2 : F) := by
      rw [h_bilinear_diff r_plus r_minus I_plus I_minus,
          add_assoc (r_minus * (I_plus - I_minus)),
          add_comm (r_minus * (I_plus - I_minus)),
          p186c_add_sub_cancel_right]
    rw [h_drop_res]

end M186PartCParasiticPreAbsorptionAndKelvinInvariance
-- END M186 PART C

-- BEGIN M186 PART D
section M186PartDWeilJetZeroSensitivityToleranceShielding

/-!
================================================================================
MODULE 186 — PART D (`Theorems T186.16–T186.20`):
WEIL SECOND-ORDER JET ALGEBRA `J²(K)`, STATIONARY-POINT ZERO FIRST-ORDER
SENSITIVITY (`∂H/∂δ = 0`), NON-ASYMPTOTIC `84×` (`1/1681`) CHEAP `±5%` COTS
TOLERANCE SHIELDING, GLOBAL HOMOGENEOUS LOT/THERMAL RATIO INVARIANCE,
PARALLEL ENSEMBLE VARIANCE COMPRESSION & SELF-DUAL QUADRATIC NULL STABILITY
================================================================================
Target: Stock `leanprover/lean4:v4.15.0` (`Init`-only, `-DwarningAsError=true`)
Kernel Purity: 100% Constructive Zero-Axiom Foundation (`0` axioms)
================================================================================
-/

/-! ### Section D.0: Constructive Non-Ordered & Ordered Field Algebraic Helpers -/

private theorem p186d_nof_zero_add {K : Type u} [NonOrderedField K] (a : K) :
    (0 : K) + a = a :=
  NonOrderedField.zero_add a

private theorem p186d_nof_add_zero {K : Type u} [NonOrderedField K] (a : K) :
    a + (0 : K) = a :=
  NonOrderedField.add_zero a

private theorem p186d_nof_neg_add_cancel {K : Type u} [NonOrderedField K] (a : K) :
    (-a) + a = (0 : K) :=
  NonOrderedField.neg_add_cancel a

private theorem p186d_nof_add_neg_cancel {K : Type u} [NonOrderedField K] (a : K) :
    a + (-a) = (0 : K) :=
  NonOrderedField.add_neg_cancel a

private theorem p186d_nof_one_mul {K : Type u} [NonOrderedField K] (a : K) :
    (1 : K) * a = a :=
  NonOrderedField.one_mul a

private theorem p186d_nof_mul_one {K : Type u} [NonOrderedField K] (a : K) :
    a * (1 : K) = a :=
  NonOrderedField.mul_one a

private theorem p186d_nof_neg_zero {K : Type u} [NonOrderedField K] :
    -(0 : K) = (0 : K) :=
  (NonOrderedField.eq_neg_of_add_eq_zero (p186d_nof_zero_add 0)).symm

private theorem p186d_nof_neg_neg {K : Type u} [NonOrderedField K] (a : K) :
    -(-a) = a :=
  (NonOrderedField.eq_neg_of_add_eq_zero (p186d_nof_neg_add_cancel a)).symm

private theorem p186d_nof_neg_add {K : Type u} [NonOrderedField K] (a b : K) :
    -(a + b) = (-a) + (-b) := by
  apply Eq.symm
  apply NonOrderedField.eq_neg_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
    _ = (a + (-a)) + (b + (-b)) := NonOrderedField.add_add_add_comm a b (-a) (-b)
    _ = (0 : K) + 0 := by rw [p186d_nof_add_neg_cancel a, p186d_nof_add_neg_cancel b]
    _ = 0 := p186d_nof_add_zero 0

private theorem p186d_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  rw [NonOrderedField.mul_comm (-a) b, NonOrderedField.mul_neg, NonOrderedField.mul_comm b a]

private theorem p186d_nof_sub_zero {K : Type u} [NonOrderedField K] (a : K) :
    a - (0 : K) = a := by
  rw [NonOrderedField.sub_def, p186d_nof_neg_zero, p186d_nof_add_zero]

private theorem p186d_nof_add_sub_cancel {K : Type u} [NonOrderedField K] (a b : K) :
    (a + b) - b = a := by
  rw [NonOrderedField.sub_def, NonOrderedField.add_assoc,
      p186d_nof_add_neg_cancel, p186d_nof_add_zero]

private theorem p186d_nof_sub_add_cancel {K : Type u} [NonOrderedField K] (a b : K) :
    (a - b) + b = a := by
  rw [NonOrderedField.sub_def, NonOrderedField.add_assoc,
      p186d_nof_neg_add_cancel, p186d_nof_add_zero]

private theorem p186d_nof_mul_sub {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [NonOrderedField.sub_def b c, NonOrderedField.left_distrib,
      NonOrderedField.mul_neg, ← NonOrderedField.sub_def]

private theorem p186d_nof_sub_mul {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) * c = a * c - b * c := by
  rw [NonOrderedField.sub_def a b, NonOrderedField.right_distrib,
      p186d_nof_neg_mul, ← NonOrderedField.sub_def]

private theorem p186d_nof_zero_div {K : Type u} [NonOrderedField K] (a : K) :
    (0 : K) / a = 0 := by
  rw [NonOrderedField.div_def, NonOrderedField.zero_mul]

private theorem p186d_nof_div_self {K : Type u} [NonOrderedField K] {a : K} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [NonOrderedField.div_def]
  exact NonOrderedField.mul_inv_cancel ha

private theorem p186d_nof_div_eq_of_mul_eq {K : Type u} [NonOrderedField K]
    {a b c : K} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((NonOrderedField.eq_div_iff_mul_eq hb).mpr h).symm

private theorem p186d_nof_div_eq_div {K : Type u} [NonOrderedField K]
    {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  apply p186d_nof_div_eq_of_mul_eq hb
  apply NonOrderedField.eq_of_mul_left_cancel hd
  calc d * (b * (c / d))
    _ = b * (d * (c / d)) := by
      rw [← NonOrderedField.mul_assoc d b (c / d),
          NonOrderedField.mul_comm d b,
          NonOrderedField.mul_assoc b d (c / d)]
    _ = b * c := by rw [NonOrderedField.mul_div_cancel_left c hd]
    _ = c * b := NonOrderedField.mul_comm b c
    _ = a * d := h.symm
    _ = d * a := NonOrderedField.mul_comm a d

private theorem p186d_nof_add_div {K : Type u} [NonOrderedField K] (a b c : K) :
    (a + b) / c = a / c + b / c := by
  rw [NonOrderedField.div_def, NonOrderedField.right_distrib,
      ← NonOrderedField.div_def, ← NonOrderedField.div_def]

private theorem p186d_nof_neg_div {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) / b = -(a / b) := by
  rw [NonOrderedField.div_def, p186d_nof_neg_mul, ← NonOrderedField.div_def]

private theorem p186d_nof_mul_div_assoc {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b / c) = (a * b) / c := by
  rw [NonOrderedField.div_def, NonOrderedField.div_def, NonOrderedField.mul_assoc]

private theorem p186d_nof_mul_div_mul_left {K : Type u} [NonOrderedField K]
    (a b c : K) (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  have hcb : c * b ≠ 0 := NonOrderedField.mul_ne_zero hc hb
  apply p186d_nof_div_eq_div hcb hb
  calc (c * a) * b
    _ = c * (a * b) := NonOrderedField.mul_assoc c a b
    _ = c * (b * a) := by rw [NonOrderedField.mul_comm a b]
    _ = (c * b) * a := (NonOrderedField.mul_assoc c b a).symm
    _ = a * (c * b) := NonOrderedField.mul_comm (c * b) a

private theorem p186d_nof_cancel_factor_div_denom {K : Type u} [NonOrderedField K]
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * (c / (a * b)) = c / b := by
  rw [p186d_nof_mul_div_assoc]
  exact p186d_nof_mul_div_mul_left c b a ha hb

private theorem p186d_nof_sub_div_sub {K : Type u} [NonOrderedField K]
    (a b c d : K) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := NonOrderedField.mul_ne_zero hb hd
  apply Eq.symm
  apply p186d_nof_div_eq_of_mul_eq hbd
  calc (b * d) * (a / b - c / d)
    _ = (b * d) * (a / b) - (b * d) * (c / d) := p186d_nof_mul_sub (b * d) (a / b) (c / d)
    _ = (d * (b * (a / b))) - (b * (d * (c / d))) := by
      have h1 : (b * d) * (a / b) = d * (b * (a / b)) := by
        rw [NonOrderedField.mul_comm b d, NonOrderedField.mul_assoc d b (a / b)]
      have h2 : (b * d) * (c / d) = b * (d * (c / d)) :=
        NonOrderedField.mul_assoc b d (c / d)
      rw [h1, h2]
    _ = d * a - b * c := by
      rw [NonOrderedField.mul_div_cancel_left a hb,
          NonOrderedField.mul_div_cancel_left c hd]
    _ = a * d - c * b := by
      rw [NonOrderedField.mul_comm d a, NonOrderedField.mul_comm b c]

/-! ### Section D.1: Weil Second-Order Jet Ring `J²(K)` & Stationary-Point Sensitivity (`T186.16`) -/

/-- The **Weil Second-Order Jet Carrier** `J²(K) = K[ε] / (ε³)` over any `[NonOrderedField K]`,
    representing `val + d1 · ε + d2 · ε²` with value `val`, exact first-order sensitivity `d1`,
    and second-order curvature coefficient `d2` (`(1/2) f''`). -/
structure m186d_Jet2 (K : Type u) where
  val : K
  d1 : K
  d2 : K

private theorem p186d_jet2_ext {K : Type u} {x y : m186d_Jet2 K}
    (hv : x.val = y.val) (h1 : x.d1 = y.d1) (h2 : x.d2 = y.d2) : x = y := by
  cases x with
  | mk xv x1 x2 =>
    cases y with
    | mk yv y1 y2 =>
      cases hv
      cases h1
      cases h2
      rfl

/-- Additive identity `(0, 0, 0)` in `m186d_Jet2 K`. -/
def m186d_zeroJet2 {K : Type u} [NonOrderedField K] : m186d_Jet2 K :=
  ⟨0, 0, 0⟩

/-- Multiplicative identity `(1, 0, 0)` in `m186d_Jet2 K`. -/
def m186d_oneJet2 {K : Type u} [NonOrderedField K] : m186d_Jet2 K :=
  ⟨1, 0, 0⟩

/-- Constant scalar embedding `c ↦ (c, 0, 0)` into `m186d_Jet2 K`. -/
def m186d_constJet2 {K : Type u} [NonOrderedField K] (c : K) : m186d_Jet2 K :=
  ⟨c, 0, 0⟩

/-- Nilpotent first-order tolerance generator `ε = (0, 1, 0)` (`ε³ = 0`). -/
def m186d_epsJet2 {K : Type u} [NonOrderedField K] : m186d_Jet2 K :=
  ⟨0, 1, 0⟩

/-- Addition in `m186d_Jet2 K`. -/
def m186d_addJet2 {K : Type u} [NonOrderedField K] (x y : m186d_Jet2 K) : m186d_Jet2 K :=
  ⟨x.val + y.val, x.d1 + y.d1, x.d2 + y.d2⟩

/-- Negation in `m186d_Jet2 K`. -/
def m186d_negJet2 {K : Type u} [NonOrderedField K] (x : m186d_Jet2 K) : m186d_Jet2 K :=
  ⟨-x.val, -x.d1, -x.d2⟩

/-- Subtraction in `m186d_Jet2 K`. -/
def m186d_subJet2 {K : Type u} [NonOrderedField K] (x y : m186d_Jet2 K) : m186d_Jet2 K :=
  ⟨x.val - y.val, x.d1 - y.d1, x.d2 - y.d2⟩

/-- Truncated Cauchy product `(a0, a1, a2) * (b0, b1, b2) = (a0*b0, a0*b1 + a1*b0, a0*b2 + a1*b1 + a2*b0)`
    modulo `ε³ = 0` in `m186d_Jet2 K`. -/
def m186d_mulJet2 {K : Type u} [NonOrderedField K] (x y : m186d_Jet2 K) : m186d_Jet2 K :=
  ⟨x.val * y.val,
   x.val * y.d1 + x.d1 * y.val,
   (x.val * y.d2 + x.d1 * y.d1) + x.d2 * y.val⟩

/-- Squaring `x ↦ x * x` in `m186d_Jet2 K`. -/
def m186d_sqJet2 {K : Type u} [NonOrderedField K] (x : m186d_Jet2 K) : m186d_Jet2 K :=
  m186d_mulJet2 x x

/-- Closed-form unit reciprocal `(1/a0, -a1/a0², (a1² - a0*a2)/a0³)` for `a0 ≠ 0` in `m186d_Jet2 K`. -/
def m186d_invJet2 {K : Type u} [NonOrderedField K] (x : m186d_Jet2 K) : m186d_Jet2 K :=
  ⟨(1 : K) / x.val,
   (-x.d1) / NonOrderedField.sq x.val,
   (NonOrderedField.sq x.d1 - x.val * x.d2) / (x.val * NonOrderedField.sq x.val)⟩

/-- Division `x / y = x * invJet2 y` in `m186d_Jet2 K`. -/
def m186d_divJet2 {K : Type u} [NonOrderedField K] (x y : m186d_Jet2 K) : m186d_Jet2 K :=
  m186d_mulJet2 x (m186d_invJet2 y)

/-- Conjugate-matched normalized power transfer 2-jet functional `f(u) = (4 * u) / (1 + u)²`. -/
def m186d_powerMatchJet2 {K : Type u} [NonOrderedField K] (u : m186d_Jet2 K) : m186d_Jet2 K :=
  m186d_divJet2
    (m186d_mulJet2 (m186d_constJet2 4) u)
    (m186d_sqJet2 (m186d_addJet2 m186d_oneJet2 u))

private theorem p186d_jet2_mul_comm {K : Type u} [NonOrderedField K]
    (x y : m186d_Jet2 K) :
    m186d_mulJet2 x y = m186d_mulJet2 y x := by
  apply p186d_jet2_ext
  · exact NonOrderedField.mul_comm x.val y.val
  · calc x.val * y.d1 + x.d1 * y.val
      _ = y.d1 * x.val + y.val * x.d1 := by
        rw [NonOrderedField.mul_comm x.val y.d1, NonOrderedField.mul_comm x.d1 y.val]
      _ = y.val * x.d1 + y.d1 * x.val := NonOrderedField.add_comm _ _
  · calc (x.val * y.d2 + x.d1 * y.d1) + x.d2 * y.val
      _ = x.val * y.d2 + (x.d1 * y.d1 + x.d2 * y.val) :=
        NonOrderedField.add_assoc _ _ _
      _ = (x.d1 * y.d1 + x.d2 * y.val) + x.val * y.d2 :=
        NonOrderedField.add_comm _ _
      _ = (x.d2 * y.val + x.d1 * y.d1) + x.val * y.d2 := by
        rw [NonOrderedField.add_comm (x.d1 * y.d1) (x.d2 * y.val)]
      _ = (y.val * x.d2 + y.d1 * x.d1) + y.d2 * x.val := by
        rw [NonOrderedField.mul_comm x.d2 y.val,
            NonOrderedField.mul_comm x.d1 y.d1,
            NonOrderedField.mul_comm x.val y.d2]

private theorem p186d_jet2_mul_assoc {K : Type u} [NonOrderedField K]
    (x y z : m186d_Jet2 K) :
    m186d_mulJet2 (m186d_mulJet2 x y) z = m186d_mulJet2 x (m186d_mulJet2 y z) := by
  apply p186d_jet2_ext
  · exact NonOrderedField.mul_assoc x.val y.val z.val
  · calc (x.val * y.val) * z.d1 + (x.val * y.d1 + x.d1 * y.val) * z.val
      _ = x.val * (y.val * z.d1) + ((x.val * y.d1) * z.val + (x.d1 * y.val) * z.val) := by
        rw [NonOrderedField.mul_assoc x.val y.val z.d1,
            NonOrderedField.right_distrib (x.val * y.d1) (x.d1 * y.val) z.val]
      _ = x.val * (y.val * z.d1) + (x.val * (y.d1 * z.val) + x.d1 * (y.val * z.val)) := by
        rw [NonOrderedField.mul_assoc x.val y.d1 z.val,
            NonOrderedField.mul_assoc x.d1 y.val z.val]
      _ = (x.val * (y.val * z.d1) + x.val * (y.d1 * z.val)) + x.d1 * (y.val * z.val) :=
        (NonOrderedField.add_assoc _ _ _).symm
      _ = x.val * (y.val * z.d1 + y.d1 * z.val) + x.d1 * (y.val * z.val) := by
        rw [← NonOrderedField.left_distrib x.val (y.val * z.d1) (y.d1 * z.val)]
  · calc ((x.val * y.val) * z.d2 + (x.val * y.d1 + x.d1 * y.val) * z.d1) +
         ((x.val * y.d2 + x.d1 * y.d1) + x.d2 * y.val) * z.val
      _ = (x.val * (y.val * z.d2) + (x.val * (y.d1 * z.d1) + x.d1 * (y.val * z.d1))) +
          ((x.val * (y.d2 * z.val) + x.d1 * (y.d1 * z.val)) + x.d2 * (y.val * z.val)) := by
        rw [NonOrderedField.mul_assoc x.val y.val z.d2,
            NonOrderedField.right_distrib (x.val * y.d1) (x.d1 * y.val) z.d1,
            NonOrderedField.mul_assoc x.val y.d1 z.d1,
            NonOrderedField.mul_assoc x.d1 y.val z.d1,
            NonOrderedField.right_distrib (x.val * y.d2 + x.d1 * y.d1) (x.d2 * y.val) z.val,
            NonOrderedField.right_distrib (x.val * y.d2) (x.d1 * y.d1) z.val,
            NonOrderedField.mul_assoc x.val y.d2 z.val,
            NonOrderedField.mul_assoc x.d1 y.d1 z.val,
            NonOrderedField.mul_assoc x.d2 y.val z.val]
      _ = (((x.val * (y.val * z.d2) + (x.val * (y.d1 * z.d1) + x.d1 * (y.val * z.d1))) +
            (x.val * (y.d2 * z.val) + x.d1 * (y.d1 * z.val))) +
            x.d2 * (y.val * z.val)) :=
        (NonOrderedField.add_assoc _ _ _).symm
      _ = ((((x.val * (y.val * z.d2) + x.val * (y.d1 * z.d1)) + x.d1 * (y.val * z.d1)) +
            (x.val * (y.d2 * z.val) + x.d1 * (y.d1 * z.val))) +
            x.d2 * (y.val * z.val)) := by
        rw [← NonOrderedField.add_assoc (x.val * (y.val * z.d2)) (x.val * (y.d1 * z.d1)) (x.d1 * (y.val * z.d1))]
      _ = ((((x.val * (y.val * z.d2) + x.val * (y.d1 * z.d1)) + x.val * (y.d2 * z.val)) +
            (x.d1 * (y.val * z.d1) + x.d1 * (y.d1 * z.val))) +
            x.d2 * (y.val * z.val)) := by
        rw [NonOrderedField.add_add_add_comm]
      _ = ((x.val * ((y.val * z.d2 + y.d1 * z.d1) + y.d2 * z.val) +
            x.d1 * (y.val * z.d1 + y.d1 * z.val)) +
            x.d2 * (y.val * z.val)) := by
        rw [← NonOrderedField.left_distrib x.val (y.val * z.d2) (y.d1 * z.d1),
            ← NonOrderedField.left_distrib x.val (y.val * z.d2 + y.d1 * z.d1) (y.d2 * z.val),
            ← NonOrderedField.left_distrib x.d1 (y.val * z.d1) (y.d1 * z.val)]

private theorem p186d_jet2_one_mul {K : Type u} [NonOrderedField K] (x : m186d_Jet2 K) :
    m186d_mulJet2 m186d_oneJet2 x = x := by
  apply p186d_jet2_ext
  · exact p186d_nof_one_mul x.val
  · change (1 : K) * x.d1 + (0 : K) * x.val = x.d1
    rw [p186d_nof_one_mul, NonOrderedField.zero_mul, p186d_nof_add_zero]
  · change ((1 : K) * x.d2 + (0 : K) * x.d1) + (0 : K) * x.val = x.d2
    rw [p186d_nof_one_mul, NonOrderedField.zero_mul, NonOrderedField.zero_mul,
        p186d_nof_add_zero, p186d_nof_add_zero]

private theorem p186d_jet2_mul_one {K : Type u} [NonOrderedField K] (x : m186d_Jet2 K) :
    m186d_mulJet2 x m186d_oneJet2 = x := by
  rw [p186d_jet2_mul_comm]
  exact p186d_jet2_one_mul x

private theorem p186d_jet2_left_distrib {K : Type u} [NonOrderedField K]
    (x y z : m186d_Jet2 K) :
    m186d_mulJet2 x (m186d_addJet2 y z) =
      m186d_addJet2 (m186d_mulJet2 x y) (m186d_mulJet2 x z) := by
  apply p186d_jet2_ext
  · exact NonOrderedField.left_distrib x.val y.val z.val
  · change x.val * (y.d1 + z.d1) + x.d1 * (y.val + z.val) =
      (x.val * y.d1 + x.d1 * y.val) + (x.val * z.d1 + x.d1 * z.val)
    rw [NonOrderedField.left_distrib x.val y.d1 z.d1,
        NonOrderedField.left_distrib x.d1 y.val z.val,
        NonOrderedField.add_add_add_comm]
  · change (x.val * (y.d2 + z.d2) + x.d1 * (y.d1 + z.d1)) + x.d2 * (y.val + z.val) =
      ((x.val * y.d2 + x.d1 * y.d1) + x.d2 * y.val) +
      ((x.val * z.d2 + x.d1 * z.d1) + x.d2 * z.val)
    rw [NonOrderedField.left_distrib x.val y.d2 z.d2,
        NonOrderedField.left_distrib x.d1 y.d1 z.d1,
        NonOrderedField.left_distrib x.d2 y.val z.val,
        NonOrderedField.add_add_add_comm (x.val * y.d2) (x.val * z.d2) (x.d1 * y.d1) (x.d1 * z.d1),
        NonOrderedField.add_add_add_comm]

private theorem p186d_jet2_right_distrib {K : Type u} [NonOrderedField K]
    (x y z : m186d_Jet2 K) :
    m186d_mulJet2 (m186d_addJet2 x y) z =
      m186d_addJet2 (m186d_mulJet2 x z) (m186d_mulJet2 y z) := by
  rw [p186d_jet2_mul_comm (m186d_addJet2 x y) z,
      p186d_jet2_left_distrib z x y,
      p186d_jet2_mul_comm z x,
      p186d_jet2_mul_comm z y]

/-- Commutative unital ring structure `m177_CommRingCore (m186d_Jet2 K)` on the Weil 2-Jet Algebra. -/
def m186d_jet2CommRingCore (K : Type u) [NonOrderedField K] :
    m177_CommRingCore (m186d_Jet2 K) where
  zero := m186d_zeroJet2
  one := m186d_oneJet2
  add := m186d_addJet2
  neg := m186d_negJet2
  sub := m186d_subJet2
  mul := m186d_mulJet2
  sub_def := fun a b => by
    apply p186d_jet2_ext
    · exact NonOrderedField.sub_def a.val b.val
    · exact NonOrderedField.sub_def a.d1 b.d1
    · exact NonOrderedField.sub_def a.d2 b.d2
  add_assoc := fun a b c => by
    apply p186d_jet2_ext
    · exact NonOrderedField.add_assoc a.val b.val c.val
    · exact NonOrderedField.add_assoc a.d1 b.d1 c.d1
    · exact NonOrderedField.add_assoc a.d2 b.d2 c.d2
  add_comm := fun a b => by
    apply p186d_jet2_ext
    · exact NonOrderedField.add_comm a.val b.val
    · exact NonOrderedField.add_comm a.d1 b.d1
    · exact NonOrderedField.add_comm a.d2 b.d2
  zero_add := fun a => by
    apply p186d_jet2_ext
    · exact p186d_nof_zero_add a.val
    · exact p186d_nof_zero_add a.d1
    · exact p186d_nof_zero_add a.d2
  add_zero := fun a => by
    apply p186d_jet2_ext
    · exact p186d_nof_add_zero a.val
    · exact p186d_nof_add_zero a.d1
    · exact p186d_nof_add_zero a.d2
  neg_add_cancel := fun a => by
    apply p186d_jet2_ext
    · exact p186d_nof_neg_add_cancel a.val
    · exact p186d_nof_neg_add_cancel a.d1
    · exact p186d_nof_neg_add_cancel a.d2
  add_neg_cancel := fun a => by
    apply p186d_jet2_ext
    · exact p186d_nof_add_neg_cancel a.val
    · exact p186d_nof_add_neg_cancel a.d1
    · exact p186d_nof_add_neg_cancel a.d2
  mul_assoc := p186d_jet2_mul_assoc
  mul_comm := p186d_jet2_mul_comm
  one_mul := p186d_jet2_one_mul
  mul_one := p186d_jet2_mul_one
  left_distrib := p186d_jet2_left_distrib
  right_distrib := p186d_jet2_right_distrib

/-- Unital ring homomorphism `constJet2 : K → J²(K)` embedding scalars into constant 2-jets. -/
def m186d_constJet2RingHom (K : Type u) [NonOrderedField K] :
    m177_RingHom (m177_nonOrderedToCommRingCore K) (m186d_jet2CommRingCore K) where
  toFun := m186d_constJet2
  map_zero := rfl
  map_one := rfl
  map_add := fun _a _b => by
    apply p186d_jet2_ext
    · rfl
    · exact (p186d_nof_add_zero 0).symm
    · exact (p186d_nof_add_zero 0).symm
  map_mul := fun a b => by
    apply p186d_jet2_ext
    · rfl
    · change (0 : K) = a * 0 + 0 * b
      rw [NonOrderedField.mul_zero, NonOrderedField.zero_mul, p186d_nof_add_zero]
    · change (0 : K) = (a * 0 + 0 * 0) + 0 * b
      rw [NonOrderedField.mul_zero a, NonOrderedField.zero_mul (0 : K),
          NonOrderedField.zero_mul b, p186d_nof_add_zero, p186d_nof_add_zero]

/-- Unital ring homomorphism `val : J²(K) → K` projecting any 2-jet onto its nominal basepoint value. -/
def m186d_valJet2RingHom (K : Type u) [NonOrderedField K] :
    m177_RingHom (m186d_jet2CommRingCore K) (m177_nonOrderedToCommRingCore K) where
  toFun := m186d_Jet2.val
  map_zero := rfl
  map_one := rfl
  map_add := fun _a _b => rfl
  map_mul := fun _a _b => rfl

private theorem p186d_jet2_mul_inv_cancel {K : Type u} [NonOrderedField K]
    (x : m186d_Jet2 K) (hx : x.val ≠ 0) :
    m186d_mulJet2 x (m186d_invJet2 x) = m186d_oneJet2 := by
  have hsq : NonOrderedField.sq x.val ≠ 0 := NonOrderedField.mul_ne_zero hx hx
  apply p186d_jet2_ext
  · change x.val * ((1 : K) / x.val) = 1
    exact NonOrderedField.mul_div_cancel_left 1 hx
  · change x.val * ((-x.d1) / (x.val * x.val)) + x.d1 * ((1 : K) / x.val) = 0
    have h1 : x.val * ((-x.d1) / (x.val * x.val)) = (-x.d1) / x.val :=
      p186d_nof_cancel_factor_div_denom x.val x.val (-x.d1) hx hx
    have h2 : x.d1 * ((1 : K) / x.val) = x.d1 / x.val := by
      rw [p186d_nof_mul_div_assoc, p186d_nof_mul_one]
    rw [h1, h2, ← p186d_nof_add_div, p186d_nof_neg_add_cancel, p186d_nof_zero_div]
  · change (x.val * ((NonOrderedField.sq x.d1 - x.val * x.d2) / (x.val * NonOrderedField.sq x.val)) +
            x.d1 * ((-x.d1) / NonOrderedField.sq x.val)) +
            x.d2 * ((1 : K) / x.val) = 0
    have h_t1 :
        x.val * ((NonOrderedField.sq x.d1 - x.val * x.d2) / (x.val * NonOrderedField.sq x.val)) =
          (NonOrderedField.sq x.d1 - x.val * x.d2) / NonOrderedField.sq x.val :=
      p186d_nof_cancel_factor_div_denom x.val (NonOrderedField.sq x.val)
        (NonOrderedField.sq x.d1 - x.val * x.d2) hx hsq
    have h_t2 :
        x.d1 * ((-x.d1) / NonOrderedField.sq x.val) =
          (-(NonOrderedField.sq x.d1)) / NonOrderedField.sq x.val := by
      rw [p186d_nof_mul_div_assoc, NonOrderedField.mul_neg]
      rfl
    have h_num :
        (NonOrderedField.sq x.d1 - x.val * x.d2) + (-(NonOrderedField.sq x.d1)) =
          -(x.val * x.d2) := by
      calc (NonOrderedField.sq x.d1 - x.val * x.d2) + (-(NonOrderedField.sq x.d1))
        _ = (NonOrderedField.sq x.d1 + (-(x.val * x.d2))) + (-(NonOrderedField.sq x.d1)) := by
          rw [NonOrderedField.sub_def]
        _ = ((-(x.val * x.d2)) + NonOrderedField.sq x.d1) + (-(NonOrderedField.sq x.d1)) := by
          rw [NonOrderedField.add_comm (NonOrderedField.sq x.d1) (-(x.val * x.d2))]
        _ = (-(x.val * x.d2)) + (NonOrderedField.sq x.d1 + (-(NonOrderedField.sq x.d1))) :=
          NonOrderedField.add_assoc _ _ _
        _ = -(x.val * x.d2) := by
          rw [p186d_nof_add_neg_cancel, p186d_nof_add_zero]
    have h_t12 :
        (-(x.val * x.d2)) / NonOrderedField.sq x.val = (-x.d2) / x.val := by
      unfold NonOrderedField.sq
      have hneg : -(x.val * x.d2) = x.val * (-x.d2) :=
        (NonOrderedField.mul_neg x.val x.d2).symm
      rw [hneg]
      exact p186d_nof_mul_div_mul_left (-x.d2) x.val x.val hx hx
    have h_t3 : x.d2 * ((1 : K) / x.val) = x.d2 / x.val := by
      rw [p186d_nof_mul_div_assoc, p186d_nof_mul_one]
    rw [h_t1, h_t2, ← p186d_nof_add_div, h_num, h_t12, h_t3,
        ← p186d_nof_add_div, p186d_nof_neg_add_cancel, p186d_nof_zero_div]

/-- **`T186.16` — Weil Second-Order Jet Ring Homomorphism & Stationary-Point Zero First-Order Sensitivity**:
    Over any `[NonOrderedField K]`:
    (a) `m186d_Jet2 K` forms a commutative unital ring (`m186d_jet2CommRingCore K`) equipped with unital
        ring homomorphisms `constJet2 : K → J²(K)` and `val : J²(K) → K` (`val (constJet2 c) = c`),
        nilpotent generator `ε³ = 0`, and two-sided unit inverse `x * invJet2 x = 1` for `x.val ≠ 0`;
    (b) Evaluating the conjugate-matched normalized power transfer functional `f(u) = (4 * u) / (1 + u)²`
        at the nominal match 2-jet `u = 1 + ε = (1, 1, 0)` (whenever `(2 : K) ≠ 0`) yields the exact 2-jet
        `(1, 0, -(1/4))` — **nominal peak `val = 1`, exact zero first-order tolerance derivative `d1 = 0`,
        and exact quadratic curvature `d2 = -(1/4)`**! -/
theorem m186_weil_2jet_ring_homomorphism_and_stationary_point_zero_first_order_sensitivity
    {K : Type u} [NonOrderedField K] :
    (∀ c : K, (m186d_valJet2RingHom K).toFun ((m186d_constJet2RingHom K).toFun c) = c) ∧
    (m186d_mulJet2 (m186d_mulJet2 (m186d_epsJet2 (K := K)) m186d_epsJet2) m186d_epsJet2 =
      m186d_zeroJet2) ∧
    (∀ x y z : m186d_Jet2 K,
      m186d_mulJet2 x y = m186d_mulJet2 y x ∧
      m186d_mulJet2 (m186d_mulJet2 x y) z = m186d_mulJet2 x (m186d_mulJet2 y z) ∧
      m186d_mulJet2 x (m186d_addJet2 y z) =
        m186d_addJet2 (m186d_mulJet2 x y) (m186d_mulJet2 x z)) ∧
    (∀ x : m186d_Jet2 K, x.val ≠ 0 →
      m186d_mulJet2 x (m186d_invJet2 x) = m186d_oneJet2 ∧
      m186d_mulJet2 (m186d_invJet2 x) x = m186d_oneJet2) ∧
    ((2 : K) ≠ 0 →
      m186d_powerMatchJet2 (⟨(1 : K), 1, 0⟩ : m186d_Jet2 K) = ⟨(1 : K), 0, -((1 : K) / 4)⟩ ∧
      (m186d_powerMatchJet2 (⟨(1 : K), 1, 0⟩ : m186d_Jet2 K)).d1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _c
    rfl
  · apply p186d_jet2_ext
    · change ((0 : K) * 0) * 0 = 0
      rw [NonOrderedField.zero_mul, NonOrderedField.zero_mul]
    · change ((0 : K) * 0) * 1 + ((0 : K) * 1 + (1 : K) * 0) * 0 = 0
      rw [NonOrderedField.zero_mul, NonOrderedField.zero_mul, NonOrderedField.mul_zero,
          p186d_nof_add_zero]
    · change (((0 : K) * 0) * 0 + ((0 : K) * 1 + (1 : K) * 0) * 1) +
             (((0 : K) * 0 + (1 : K) * 1) + (0 : K) * 0) * 0 = 0
      rw [NonOrderedField.mul_zero ((0 : K) * 0),
          NonOrderedField.mul_zero (((0 : K) * 0 + (1 : K) * 1) + (0 : K) * 0),
          NonOrderedField.zero_mul (1 : K), NonOrderedField.mul_zero (1 : K),
          p186d_nof_add_zero 0, NonOrderedField.zero_mul (1 : K),
          p186d_nof_add_zero 0, p186d_nof_add_zero 0]
  · intro x y z
    exact ⟨p186d_jet2_mul_comm x y, p186d_jet2_mul_assoc x y z, p186d_jet2_left_distrib x y z⟩
  · intro x hx
    have hr : m186d_mulJet2 x (m186d_invJet2 x) = m186d_oneJet2 :=
      p186d_jet2_mul_inv_cancel x hx
    refine ⟨hr, ?_⟩
    rw [p186d_jet2_mul_comm]
    exact hr
  · intro h2
    have h22_eq_4 : (2 : K) * 2 = 4 := by
      change ((1 : K) + 1) * ((1 : K) + 1) = ((1 : K) + 1) + ((1 : K) + 1)
      rw [NonOrderedField.left_distrib, p186d_nof_mul_one]
    have h4 : (4 : K) ≠ 0 := by
      rw [← h22_eq_4]
      exact NonOrderedField.mul_ne_zero h2 h2
    let u : m186d_Jet2 K := ⟨1, 1, 0⟩
    let num : m186d_Jet2 K := m186d_mulJet2 (m186d_constJet2 4) u
    let den : m186d_Jet2 K := m186d_sqJet2 (m186d_addJet2 m186d_oneJet2 u)
    let target : m186d_Jet2 K := ⟨1, 0, -((1 : K) / 4)⟩
    have h_num : num = ⟨4, 4, 0⟩ := by
      apply p186d_jet2_ext
      · exact p186d_nof_mul_one 4
      · change (4 : K) * 1 + (0 : K) * 1 = 4
        rw [p186d_nof_mul_one, NonOrderedField.zero_mul, p186d_nof_add_zero]
      · change ((4 : K) * 0 + (0 : K) * 1) + (0 : K) * 1 = 0
        rw [NonOrderedField.mul_zero, NonOrderedField.zero_mul,
            p186d_nof_add_zero, p186d_nof_add_zero]
    have h_den : den = ⟨4, 4, 1⟩ := by
      apply p186d_jet2_ext
      · change ((1 : K) + 1) * ((1 : K) + 1) = 4
        exact h22_eq_4
      · change ((1 : K) + 1) * ((0 : K) + 1) + ((0 : K) + 1) * ((1 : K) + 1) = 4
        rw [p186d_nof_zero_add, p186d_nof_mul_one, p186d_nof_one_mul]
        rfl
      · change (((1 : K) + 1) * ((0 : K) + 0) + ((0 : K) + 1) * ((0 : K) + 1)) +
               ((0 : K) + 0) * ((1 : K) + 1) = 1
        rw [p186d_nof_add_zero 0, p186d_nof_zero_add 1,
            NonOrderedField.mul_zero, NonOrderedField.zero_mul,
            p186d_nof_mul_one 1, p186d_nof_zero_add 1, p186d_nof_add_zero 1]
    have h_den_val : den.val ≠ 0 := by
      rw [h_den]
      exact h4
    have h_prod : m186d_mulJet2 den target = num := by
      rw [h_den, h_num]
      apply p186d_jet2_ext
      · exact p186d_nof_mul_one 4
      · change (4 : K) * 0 + (4 : K) * 1 = 4
        rw [NonOrderedField.mul_zero, p186d_nof_mul_one, p186d_nof_zero_add]
      · change ((4 : K) * (-((1 : K) / 4)) + (4 : K) * 0) + (1 : K) * 1 = 0
        have h4inv : (4 : K) * (-((1 : K) / 4)) = -1 := by
          rw [NonOrderedField.mul_neg, NonOrderedField.mul_div_cancel_left 1 h4]
        rw [h4inv, NonOrderedField.mul_zero, p186d_nof_add_zero,
            p186d_nof_mul_one, p186d_nof_neg_add_cancel]
    have h_eval : m186d_powerMatchJet2 u = target := by
      change m186d_mulJet2 num (m186d_invJet2 den) = target
      calc m186d_mulJet2 num (m186d_invJet2 den)
        _ = m186d_mulJet2 (m186d_mulJet2 den target) (m186d_invJet2 den) := by
          rw [← h_prod]
        _ = m186d_mulJet2 (m186d_mulJet2 target den) (m186d_invJet2 den) := by
          rw [p186d_jet2_mul_comm den target]
        _ = m186d_mulJet2 target (m186d_mulJet2 den (m186d_invJet2 den)) :=
          p186d_jet2_mul_assoc target den (m186d_invJet2 den)
        _ = m186d_mulJet2 target m186d_oneJet2 := by
          rw [p186d_jet2_mul_inv_cancel den h_den_val]
        _ = target := p186d_jet2_mul_one target
    refine ⟨h_eval, ?_⟩
    rw [h_eval]

/-! ### Section D.2: Ordered-Field Positivity & Inequality Lemmas for `T186.17`, `T186.19`, `T186.20` -/

private theorem p186d_two_pos {F : Type u} [OrderedField F] : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p186d_four_pos {F : Type u} [OrderedField F] : (0 : F) < 4 :=
  add_pos p186d_two_pos p186d_two_pos

private theorem p186d_add_lt_add_right {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

private theorem p186d_lt_of_le_of_lt {F : Type u} [OrderedField F]
    {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp h1 with
  | inl hlt => exact OrderedField.lt_trans hlt h2
  | inr heq => rw [heq]; exact h2

private theorem p186d_lt_of_lt_of_le {F : Type u} [OrderedField F]
    {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp h2 with
  | inl hlt => exact OrderedField.lt_trans h1 hlt
  | inr heq => rw [← heq]; exact h1

private theorem p186d_le_trans {F : Type u} [OrderedField F]
    {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases (le_iff_lt_or_eq a b).mp h1 with
  | inl hlt => exact le_of_lt (p186d_lt_of_lt_of_le hlt h2)
  | inr heq => rw [heq]; exact h2

private theorem p186d_le_antisymm {F : Type u} [OrderedField F]
    {a b : F} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases (le_iff_lt_or_eq a b).mp h1 with
  | inr heq => exact heq
  | inl hlt1 =>
    cases (le_iff_lt_or_eq b a).mp h2 with
    | inr heq2 => exact heq2.symm
    | inl hlt2 => exact False.elim (OrderedField.lt_irrefl a (OrderedField.lt_trans hlt1 hlt2))

private theorem p186d_add_le_add_left {F : Type u} [OrderedField F]
    {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (OrderedField.add_lt_add_left hlt c)
  | inr heq => rw [heq]; exact le_refl (c + b)

private theorem p186d_add_le_add_right {F : Type u} [OrderedField F]
    {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact p186d_add_le_add_left h c

private theorem p186d_add_le_add {F : Type u} [OrderedField F]
    {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  p186d_le_trans (p186d_add_le_add_right h1 c) (p186d_add_le_add_left h2 b)

private theorem p186d_sub_pos_of_lt {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 : a + (-a) < b + (-a) := p186d_add_lt_add_right h (-a)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h1
  exact h1

private theorem p186d_lt_of_sub_pos {F : Type u} [OrderedField F]
    {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 : (0 : F) + a < (b - a) + a := p186d_add_lt_add_right h a
  rw [zero_add, p186d_nof_sub_add_cancel] at h1
  exact h1

private theorem p186d_le_of_sub_nonneg {F : Type u} [OrderedField F]
    {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b := by
  cases (le_iff_lt_or_eq 0 (b - a)).mp h with
  | inl hlt => exact le_of_lt (p186d_lt_of_sub_pos hlt)
  | inr heq =>
    have h0 : b - a = 0 := heq.symm
    rw [← (NonOrderedField.sub_eq_zero_iff).mp h0]
    exact le_refl b

private theorem p186d_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F]
    {a b c : F} (h : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  apply p186d_lt_of_sub_pos
  rw [← mul_sub]
  exact OrderedField.mul_pos hc (p186d_sub_pos_of_lt h)

private theorem p186d_mul_lt_mul_of_pos_right {F : Type u} [OrderedField F]
    {a b c : F} (h : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact p186d_mul_lt_mul_of_pos_left h hc

private theorem p186d_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  cases (le_iff_lt_or_eq 0 c).mp hc with
  | inr hc0 =>
    rw [← hc0, zero_mul, zero_mul]
    exact le_refl 0
  | inl hcpos =>
    cases (le_iff_lt_or_eq a b).mp h with
    | inl hab => exact le_of_lt (p186d_mul_lt_mul_of_pos_left hab hcpos)
    | inr hab => rw [hab]; exact le_refl (c * b)

private theorem p186d_inv_pos {F : Type u} [OrderedField F]
    {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := by
  have hne : a ≠ 0 := ne_of_gt ha
  cases OrderedField.lt_trichotomy 0 (inv a) with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl heq0 =>
      have h1 : a * inv a = 1 := mul_inv_cancel hne
      rw [← heq0, mul_zero] at h1
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h1.symm)
    | inr hneg =>
      have hpos_neg : (0 : F) < -(inv a) := neg_pos_of_neg hneg
      have hm : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha hpos_neg
      rw [mul_neg, mul_inv_cancel hne] at hm
      have h_add : (0 : F) + 1 < (-1) + 1 := p186d_add_lt_add_right hm 1
      rw [zero_add, neg_add_cancel] at h_add
      exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans OrderedField.zero_lt_one h_add))

private theorem p186d_div_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p186d_inv_pos hb)

private theorem p186d_div_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hap => exact le_of_lt (p186d_div_pos hap hb)
  | inr ha0 =>
    rw [← ha0, p186d_nof_zero_div]
    exact le_refl 0

private theorem p186d_div_le_div_of_le_of_pos {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) < c) : a / c ≤ b / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, mul_comm a (inv c), mul_comm b (inv c)]
  exact p186d_mul_le_mul_of_nonneg_left hab (le_of_lt (p186d_inv_pos hc))

private theorem p186d_div_lt_div_of_lt_of_pos {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a / c < b / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c]
  exact p186d_mul_lt_mul_of_pos_right hab (p186d_inv_pos hc)

private theorem p186d_one_div_lt_one_div_of_lt {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : a < b) : (1 : F) / b < (1 : F) / a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have hab_prod : (0 : F) < a * b := OrderedField.mul_pos ha hb
  have h1 : ((1 : F) / b) * (a * b) = a := by
    calc ((1 : F) / b) * (a * b)
      _ = (b * ((1 : F) / b)) * a := by
        rw [mul_comm a b, ← mul_assoc ((1 : F) / b) b a, mul_comm ((1 : F) / b) b]
      _ = (1 : F) * a := by rw [NonOrderedField.mul_div_cancel_left 1 (ne_of_gt hb)]
      _ = a := one_mul a
  have h2 : ((1 : F) / a) * (a * b) = b := by
    calc ((1 : F) / a) * (a * b)
      _ = (a * ((1 : F) / a)) * b := by
        rw [← mul_assoc ((1 : F) / a) a b, mul_comm ((1 : F) / a) a]
      _ = (1 : F) * b := by rw [NonOrderedField.mul_div_cancel_left 1 (ne_of_gt ha)]
      _ = b := one_mul b
  have h3 : (((1 : F) / b) * (a * b)) / (a * b) < (((1 : F) / a) * (a * b)) / (a * b) := by
    rw [h1, h2]
    exact p186d_div_lt_div_of_lt_of_pos hab hab_prod
  rw [NonOrderedField.mul_div_cancel_right ((1 : F) / b) (ne_of_gt hab_prod),
      NonOrderedField.mul_div_cancel_right ((1 : F) / a) (ne_of_gt hab_prod)] at h3
  exact h3

private theorem p186d_sq_lt_sq_of_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : a < b) : sq a < sq b := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  unfold sq
  exact OrderedField.lt_trans
    (p186d_mul_lt_mul_of_pos_right hab ha)
    (p186d_mul_lt_mul_of_pos_left hab hb)

/-! ### Section D.3: Non-Asymptotic `84×` Cheap-Stock Quadratic Power Shielding (`T186.17`) -/

/-- Exact normalized load-power ratio `P(δ) / P_max = (4 * (1 + δ)) / (2 + δ)²`. -/
def m186d_normPowerTransfer {F : Type u} [OrderedField F] (δ : F) : F :=
  ((4 : F) * ((1 : F) + δ)) / sq ((2 : F) + δ)

/-- Physical delivered load power `P(Vs, Rs, RL) = RL * (Vs / (Rs + RL))²`. -/
def m186d_deliveredPower {F : Type u} [OrderedField F] (Vs Rs RL : F) : F :=
  RL * sq (Vs / (Rs + RL))

/-- Available conjugate-matched maximum power `P_max(Vs, Rs) = Vs² / (4 * Rs)`. -/
def m186d_matchedMaxPower {F : Type u} [OrderedField F] (Vs Rs : F) : F :=
  sq Vs / ((4 : F) * Rs)

/-- Canonical `10 : F` built without extra `OfNat` instances: `2 * (4 + 1)`. -/
def m186d_ten {F : Type u} [OrderedField F] : F :=
  (2 : F) * ((4 : F) + 1)

/-- Canonical `20 : F` built without extra `OfNat` instances: `4 * (4 + 1)`. -/
def m186d_twenty {F : Type u} [OrderedField F] : F :=
  (4 : F) * ((4 : F) + 1)

/-- Canonical `1681 : F = 41² = (2 * 20 + 1)²` (`±5%` exact denominator). -/
def m186d_c1681 {F : Type u} [OrderedField F] : F :=
  sq ((2 : F) * m186d_twenty + 1)

/-- Canonical `1600 : F = 40² = (2 * 20)²`. -/
def m186d_c1600 {F : Type u} [OrderedField F] : F :=
  sq ((2 : F) * m186d_twenty)

/-- Canonical `1000 : F = 10 * 10²` (`0.1%` precision parts denominator `1 / 1000`). -/
def m186d_c1000 {F : Type u} [OrderedField F] : F :=
  m186d_ten * sq m186d_ten

/-- Canonical `441 : F = 21² = (2 * 10 + 1)²` (`±10%` exact denominator). -/
def m186d_c441 {F : Type u} [OrderedField F] : F :=
  sq ((2 : F) * m186d_ten + 1)

/-- Canonical `400 : F = 20²`. -/
def m186d_c400 {F : Type u} [OrderedField F] : F :=
  sq m186d_twenty

/-- Canonical `84 : F = 4 * 20 + 4` (`> 84×` suppression threshold for `±5%` stock). -/
def m186d_eightyFour {F : Type u} [OrderedField F] : F :=
  (4 : F) * m186d_twenty + 4

/-- Canonical `44 : F = 2 * 20 + 4` (`> 44×` suppression threshold for `±10%` stock). -/
def m186d_fortyFour {F : Type u} [OrderedField F] : F :=
  (2 : F) * m186d_twenty + 4

private theorem p186d_sq_two_add_sub_sq {F : Type u} [OrderedField F] (δ : F) :
    sq ((2 : F) + δ) - sq δ = (4 : F) * ((1 : F) + δ) := by
  have h22 : (2 : F) * 2 = 4 := by
    change ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
    rw [mul_add, mul_one]
  have h2_plus_2 : (2 : F) + 2 = 4 := rfl
  unfold sq
  calc ((2 : F) + δ) * ((2 : F) + δ) - δ * δ
    _ = (((2 : F) * 2 + (2 : F) * δ + δ * 2) + δ * δ) - δ * δ := by
      rw [NonOrderedField.bilinear_four_term_identity]
    _ = (2 : F) * 2 + (2 : F) * δ + δ * 2 :=
      p186d_nof_add_sub_cancel _ (δ * δ)
    _ = (4 : F) + ((2 : F) * δ + (2 : F) * δ) := by
      rw [h22, mul_comm δ 2, add_assoc]
    _ = (4 : F) * 1 + ((2 : F) + 2) * δ := by
      rw [mul_one 4, ← add_mul 2 2 δ]
    _ = (4 : F) * ((1 : F) + δ) := by
      rw [h2_plus_2, ← mul_add 4 1 δ]

private theorem p186d_reciprocal_tolerance_error_identity {F : Type u} [OrderedField F]
    {N : F} (hN : (0 : F) < N) :
    (1 : F) - m186d_normPowerTransfer ((1 : F) / N) =
      (1 : F) / sq ((2 : F) * N + 1) ∧
    ((1 : F) / N) / ((1 : F) / sq ((2 : F) * N + 1)) > (4 : F) * N + 4 := by
  have hN_ne : N ≠ 0 := ne_of_gt hN
  have h2N1_pos : (0 : F) < (2 : F) * N + 1 :=
    add_pos (OrderedField.mul_pos p186d_two_pos hN) OrderedField.zero_lt_one
  have h2N1_ne : (2 : F) * N + 1 ≠ 0 := ne_of_gt h2N1_pos
  have h_two_plus : (2 : F) + (1 : F) / N = ((2 : F) * N + 1) / N := by
    apply Eq.symm
    apply p186d_nof_div_eq_of_mul_eq hN_ne
    calc N * ((2 : F) + (1 : F) / N)
      _ = N * 2 + N * ((1 : F) / N) := mul_add N 2 ((1 : F) / N)
      _ = (2 : F) * N + 1 := by
        rw [mul_comm N 2, NonOrderedField.mul_div_cancel_left 1 hN_ne]
  have h_den_pos : (0 : F) < (2 : F) + (1 : F) / N :=
    add_pos p186d_two_pos (p186d_div_pos OrderedField.zero_lt_one hN)
  have h_den_ne : (2 : F) + (1 : F) / N ≠ 0 := ne_of_gt h_den_pos
  have h_sq_den_ne : sq ((2 : F) + (1 : F) / N) ≠ 0 :=
    NonOrderedField.mul_ne_zero h_den_ne h_den_ne
  have h_norm_sub :
      (1 : F) - m186d_normPowerTransfer ((1 : F) / N) =
        sq ((1 : F) / N) / sq ((2 : F) + (1 : F) / N) := by
    unfold m186d_normPowerTransfer
    have h1 : (1 : F) = sq ((2 : F) + (1 : F) / N) / sq ((2 : F) + (1 : F) / N) :=
      (p186d_nof_div_self h_sq_den_ne).symm
    calc (1 : F) - ((4 : F) * ((1 : F) + (1 : F) / N)) / sq ((2 : F) + (1 : F) / N)
      _ = sq ((2 : F) + (1 : F) / N) / sq ((2 : F) + (1 : F) / N) -
          ((sq ((2 : F) + (1 : F) / N) - sq ((1 : F) / N)) / sq ((2 : F) + (1 : F) / N)) := by
        rw [← p186d_sq_two_add_sub_sq ((1 : F) / N)]
        exact congrArg (fun z => z - (sq ((2 : F) + (1 : F) / N) - sq ((1 : F) / N)) /
          sq ((2 : F) + (1 : F) / N)) h1
      _ = (sq ((2 : F) + (1 : F) / N) - (sq ((2 : F) + (1 : F) / N) - sq ((1 : F) / N))) /
            sq ((2 : F) + (1 : F) / N) := by
        rw [NonOrderedField.sub_def, ← p186d_nof_neg_div, ← p186d_nof_add_div, ← NonOrderedField.sub_def]
      _ = sq ((1 : F) / N) / sq ((2 : F) + (1 : F) / N) := by
        have h_cancel :
            sq ((2 : F) + (1 : F) / N) - (sq ((2 : F) + (1 : F) / N) - sq ((1 : F) / N)) =
              sq ((1 : F) / N) := by
          rw [NonOrderedField.sub_def (sq ((2 : F) + (1 : F) / N)) (sq ((1 : F) / N)),
              NonOrderedField.sub_def, p186d_nof_neg_add, p186d_nof_neg_neg,
              ← add_assoc, add_neg_cancel, zero_add]
        rw [h_cancel]
  have h_quot : ((1 : F) / N) / ((2 : F) + (1 : F) / N) = (1 : F) / ((2 : F) * N + 1) := by
    rw [h_two_plus]
    apply p186d_nof_div_eq_of_mul_eq (ne_of_gt (p186d_div_pos h2N1_pos hN))
    calc (((2 : F) * N + 1) / N) * ((1 : F) / ((2 : F) * N + 1))
      _ = (((1 : F) / ((2 : F) * N + 1)) * ((2 : F) * N + 1)) / N := by
        rw [mul_comm (((2 : F) * N + 1) / N) ((1 : F) / ((2 : F) * N + 1)),
            p186d_nof_mul_div_assoc]
      _ = (1 : F) / N := by
        rw [mul_comm ((1 : F) / ((2 : F) * N + 1)) ((2 : F) * N + 1),
            NonOrderedField.mul_div_cancel_left 1 h2N1_ne]
  have h_sq_quot :
      sq ((1 : F) / N) / sq ((2 : F) + (1 : F) / N) = (1 : F) / sq ((2 : F) * N + 1) := by
    have h_sq_div : ∀ (a b : F), b ≠ 0 → sq a / sq b = sq (a / b) := by
      intro a b hb
      unfold sq
      apply p186d_nof_div_eq_of_mul_eq (NonOrderedField.mul_ne_zero hb hb)
      calc (b * b) * ((a / b) * (a / b))
        _ = (b * (a / b)) * (b * (a / b)) := NonOrderedField.mul_mul_mul_comm b b (a / b) (a / b)
        _ = a * a := by rw [NonOrderedField.mul_div_cancel_left a hb]
    rw [h_sq_div ((1 : F) / N) ((2 : F) + (1 : F) / N) h_den_ne, h_quot,
        ← h_sq_div 1 ((2 : F) * N + 1) h2N1_ne]
    unfold sq
    rw [mul_one]
  refine ⟨Eq.trans h_norm_sub h_sq_quot, ?_⟩
  have h_sq2N1_pos : (0 : F) < sq ((2 : F) * N + 1) := sq_pos_of_ne_zero h2N1_ne
  have h_err_pos : (0 : F) < (1 : F) / sq ((2 : F) * N + 1) :=
    p186d_div_pos OrderedField.zero_lt_one h_sq2N1_pos
  have h_supp_eq :
      ((1 : F) / N) / ((1 : F) / sq ((2 : F) * N + 1)) = sq ((2 : F) * N + 1) / N := by
    apply p186d_nof_div_eq_of_mul_eq (ne_of_gt h_err_pos)
    calc ((1 : F) / sq ((2 : F) * N + 1)) * (sq ((2 : F) * N + 1) / N)
      _ = (sq ((2 : F) * N + 1) * ((1 : F) / sq ((2 : F) * N + 1))) / N := by
        rw [p186d_nof_mul_div_assoc,
            mul_comm ((1 : F) / sq ((2 : F) * N + 1)) (sq ((2 : F) * N + 1))]
      _ = (1 : F) / N := by
        rw [NonOrderedField.mul_div_cancel_left 1 (ne_of_gt h_sq2N1_pos)]
  rw [h_supp_eq]
  have h_poly : sq ((2 : F) * N + 1) = ((4 : F) * N + 4) * N + 1 := by
    have h22 : (2 : F) * 2 = 4 := by
      change ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
      rw [mul_add, mul_one]
    unfold sq
    calc ((2 : F) * N + 1) * ((2 : F) * N + 1)
      _ = (((2 : F) * N) * ((2 : F) * N) + ((2 : F) * N) * 1 + (1 : F) * ((2 : F) * N)) + (1 : F) * 1 :=
        NonOrderedField.bilinear_four_term_identity _ _ _ _
      _ = (((2 : F) * 2) * (N * N) + ((2 : F) * N + (2 : F) * N)) + 1 := by
        rw [NonOrderedField.mul_mul_mul_comm 2 N 2 N, mul_one ((2 : F) * N),
            one_mul ((2 : F) * N), mul_one 1, add_assoc (((2 : F) * 2) * (N * N))]
      _ = ((4 : F) * (N * N) + ((2 : F) + 2) * N) + 1 := by
        rw [h22, ← add_mul 2 2 N]
      _ = (((4 : F) * N) * N + (4 : F) * N) + 1 := by
        rw [← mul_assoc 4 N N]
        rfl
      _ = ((4 : F) * N + 4) * N + 1 := by
        rw [← add_mul ((4 : F) * N) 4 N]
  have h_gt : ((4 : F) * N + 4) * N < sq ((2 : F) * N + 1) := by
    rw [h_poly]
    have hz1 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h01 : ((4 : F) * N + 4) * N + 0 < ((4 : F) * N + 4) * N + 1 :=
      OrderedField.add_lt_add_left hz1 (((4 : F) * N + 4) * N)
    rw [add_zero] at h01
    exact h01
  have h_div_gt : (((4 : F) * N + 4) * N) / N < sq ((2 : F) * N + 1) / N :=
    p186d_div_lt_div_of_lt_of_pos h_gt hN
  rw [NonOrderedField.mul_div_cancel_right ((4 : F) * N + 4) hN_ne] at h_div_gt
  exact h_div_gt

/-- **`T186.17` — Exact Non-Asymptotic Finite-Tolerance Quadratic Power Shielding (`84×` Cheap-Stock Theorem)**:
    Over any `[OrderedField F]`, for any source voltage `Vs : F`, source resistance `Rs > 0`, and nominal
    matched cheap COTS stock load `RL = Rs * (1 + δ)` with `1 + δ > 0`:
    (a) Exact physical & normalized delivered power satisfies `2 + δ > 0`,
        `P(Vs, Rs, Rs*(1+δ)) = P_max(Vs, Rs) * m186d_normPowerTransfer δ`, and
        `m186d_normPowerTransfer δ = (4 * (1 + δ)) / (2 + δ)² = 1 - δ² / (2 + δ)²`;
    (b) `m186d_normPowerTransfer δ ≤ 1` and `P(δ) ≤ P_max` globally, with `m186d_normPowerTransfer δ = 1 ↔ δ = 0`;
    (c) **Concrete `84.05×` & `44.1×` Cheap-Stock Precision Certificates**:
        - At `±5%` cheap COTS tolerance (`δ = 1 / 20`), exact relative power error is `1 / 1681`
          (`< 1 / 1600` and `< 1 / 1000`, outperforming unshielded `0.1%` precision parts out of the box
          with `> 84×` error suppression);
        - At `±10%` cheap COTS tolerance (`δ = 1 / 10`), exact relative power error is `1 / 441`
          (`< 1 / 400`, `> 44×` error suppression)! -/
theorem m186_finite_tolerance_quadratic_power_shielding_84x_cheap_stock_theorem
    {F : Type u} [OrderedField F] :
    (∀ (Vs Rs δ : F), (0 : F) < Rs → (0 : F) < (1 : F) + δ →
      (0 : F) < (2 : F) + δ ∧
      m186d_deliveredPower Vs Rs (Rs * ((1 : F) + δ)) =
        m186d_matchedMaxPower Vs Rs * m186d_normPowerTransfer δ ∧
      m186d_normPowerTransfer δ = (1 : F) - sq δ / sq ((2 : F) + δ) ∧
      m186d_normPowerTransfer δ ≤ 1 ∧
      m186d_deliveredPower Vs Rs (Rs * ((1 : F) + δ)) ≤ m186d_matchedMaxPower Vs Rs ∧
      (m186d_normPowerTransfer δ = 1 ↔ δ = 0)) ∧
    ((1 : F) - m186d_normPowerTransfer ((1 : F) / (m186d_twenty (F := F))) =
        (1 : F) / m186d_c1681 ∧
      (1 : F) / (m186d_c1681 (F := F)) < (1 : F) / m186d_c1600 ∧
      (1 : F) / (m186d_c1681 (F := F)) < (1 : F) / m186d_c1000 ∧
      ((1 : F) / (m186d_twenty (F := F))) / ((1 : F) / m186d_c1681) > m186d_eightyFour) ∧
    ((1 : F) - m186d_normPowerTransfer ((1 : F) / (m186d_ten (F := F))) =
        (1 : F) / m186d_c441 ∧
      (1 : F) / (m186d_c441 (F := F)) < (1 : F) / m186d_c400 ∧
      ((1 : F) / (m186d_ten (F := F))) / ((1 : F) / m186d_c441) > m186d_fortyFour) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Vs Rs δ hRs h1d
    have h2d_eq : (2 : F) + δ = (1 : F) + ((1 : F) + δ) :=
      add_assoc 1 1 δ
    have h2d : (0 : F) < (2 : F) + δ := by
      rw [h2d_eq]
      exact add_pos OrderedField.zero_lt_one h1d
    have hRs_ne : Rs ≠ 0 := ne_of_gt hRs
    have h4_ne : (4 : F) ≠ 0 := ne_of_gt p186d_four_pos
    have h4Rs_ne : (4 : F) * Rs ≠ 0 := NonOrderedField.mul_ne_zero h4_ne hRs_ne
    have h2d_ne : (2 : F) + δ ≠ 0 := ne_of_gt h2d
    have hsq2d_pos : (0 : F) < sq ((2 : F) + δ) := sq_pos_of_ne_zero h2d_ne
    have hsq2d_ne : sq ((2 : F) + δ) ≠ 0 := ne_of_gt hsq2d_pos
    have h_sum_R : Rs + Rs * ((1 : F) + δ) = Rs * ((2 : F) + δ) := by
      calc Rs + Rs * ((1 : F) + δ)
        _ = Rs * 1 + Rs * ((1 : F) + δ) := by rw [mul_one Rs]
        _ = Rs * ((1 : F) + ((1 : F) + δ)) := (mul_add Rs 1 ((1 : F) + δ)).symm
        _ = Rs * ((2 : F) + δ) := by rw [← h2d_eq]
    have h_deliv :
        m186d_deliveredPower Vs Rs (Rs * ((1 : F) + δ)) =
          m186d_matchedMaxPower Vs Rs * m186d_normPowerTransfer δ := by
      unfold m186d_deliveredPower m186d_matchedMaxPower m186d_normPowerTransfer
      rw [h_sum_R]
      have h_denom_prod : ((4 : F) * Rs) * sq ((2 : F) + δ) ≠ 0 :=
        NonOrderedField.mul_ne_zero h4Rs_ne hsq2d_ne
      have h_rhs :
          (sq Vs / ((4 : F) * Rs)) * (((4 : F) * ((1 : F) + δ)) / sq ((2 : F) + δ)) =
            (sq Vs * ((4 : F) * ((1 : F) + δ))) / (((4 : F) * Rs) * sq ((2 : F) + δ)) := by
        apply Eq.symm
        apply p186d_nof_div_eq_of_mul_eq h_denom_prod
        calc (((4 : F) * Rs) * sq ((2 : F) + δ)) *
             ((sq Vs / ((4 : F) * Rs)) * (((4 : F) * ((1 : F) + δ)) / sq ((2 : F) + δ)))
          _ = (((4 : F) * Rs) * (sq Vs / ((4 : F) * Rs))) *
              (sq ((2 : F) + δ) * (((4 : F) * ((1 : F) + δ)) / sq ((2 : F) + δ))) :=
            NonOrderedField.mul_mul_mul_comm _ _ _ _
          _ = sq Vs * ((4 : F) * ((1 : F) + δ)) := by
            rw [NonOrderedField.mul_div_cancel_left (sq Vs) h4Rs_ne,
                NonOrderedField.mul_div_cancel_left ((4 : F) * ((1 : F) + δ)) hsq2d_ne]
      have h_lhs :
          (Rs * ((1 : F) + δ)) * sq (Vs / (Rs * ((2 : F) + δ))) =
            ((Rs * ((1 : F) + δ)) * sq Vs) / (sq Rs * sq ((2 : F) + δ)) := by
        have hRs2d_ne : Rs * ((2 : F) + δ) ≠ 0 := NonOrderedField.mul_ne_zero hRs_ne h2d_ne
        have h_sq_q : sq (Vs / (Rs * ((2 : F) + δ))) = sq Vs / (sq Rs * sq ((2 : F) + δ)) := by
          unfold sq
          apply Eq.symm
          apply p186d_nof_div_eq_of_mul_eq
            (NonOrderedField.mul_ne_zero (NonOrderedField.mul_ne_zero hRs_ne hRs_ne)
              (NonOrderedField.mul_ne_zero h2d_ne h2d_ne))
          calc ((Rs * Rs) * (((2 : F) + δ) * ((2 : F) + δ))) *
               ((Vs / (Rs * ((2 : F) + δ))) * (Vs / (Rs * ((2 : F) + δ))))
            _ = ((Rs * ((2 : F) + δ)) * (Rs * ((2 : F) + δ))) *
                ((Vs / (Rs * ((2 : F) + δ))) * (Vs / (Rs * ((2 : F) + δ)))) := by
              rw [NonOrderedField.mul_mul_mul_comm Rs Rs ((2 : F) + δ) ((2 : F) + δ)]
            _ = ((Rs * ((2 : F) + δ)) * (Vs / (Rs * ((2 : F) + δ)))) *
                ((Rs * ((2 : F) + δ)) * (Vs / (Rs * ((2 : F) + δ)))) :=
              NonOrderedField.mul_mul_mul_comm _ _ _ _
            _ = Vs * Vs := by
              rw [NonOrderedField.mul_div_cancel_left Vs hRs2d_ne]
        rw [h_sq_q, p186d_nof_mul_div_assoc]
      rw [h_lhs, h_rhs]
      apply p186d_nof_div_eq_div
        (NonOrderedField.mul_ne_zero (NonOrderedField.mul_ne_zero hRs_ne hRs_ne) hsq2d_ne)
        h_denom_prod
      unfold sq
      calc ((Rs * ((1 : F) + δ)) * (Vs * Vs)) * (((4 : F) * Rs) * (((2 : F) + δ) * ((2 : F) + δ)))
        _ = ((Vs * Vs) * ((4 : F) * ((1 : F) + δ))) * ((Rs * Rs) * (((2 : F) + δ) * ((2 : F) + δ))) := by
          have hA : (Rs * ((1 : F) + δ)) * (Vs * Vs) = ((Vs * Vs) * ((1 : F) + δ)) * Rs := by
            rw [mul_comm (Rs * ((1 : F) + δ)) (Vs * Vs),
                ← mul_assoc (Vs * Vs) Rs ((1 : F) + δ),
                mul_comm ((Vs * Vs) * Rs) ((1 : F) + δ)]
            calc ((1 : F) + δ) * ((Vs * Vs) * Rs)
              _ = (((1 : F) + δ) * (Vs * Vs)) * Rs := (mul_assoc _ _ _).symm
              _ = ((Vs * Vs) * ((1 : F) + δ)) * Rs := by rw [mul_comm ((1 : F) + δ) (Vs * Vs)]
          rw [hA]
          calc (((Vs * Vs) * ((1 : F) + δ)) * Rs) * (((4 : F) * Rs) * (((2 : F) + δ) * ((2 : F) + δ)))
            _ = (((Vs * Vs) * ((1 : F) + δ)) * ((4 : F) * Rs)) * (Rs * (((2 : F) + δ) * ((2 : F) + δ))) :=
              NonOrderedField.mul_mul_mul_comm ((Vs * Vs) * ((1 : F) + δ)) Rs ((4 : F) * Rs) (((2 : F) + δ) * ((2 : F) + δ))
            _ = (((Vs * Vs) * ((4 : F) * ((1 : F) + δ))) * Rs) * (Rs * (((2 : F) + δ) * ((2 : F) + δ))) := by
              have hB : ((Vs * Vs) * ((1 : F) + δ)) * ((4 : F) * Rs) =
                  ((Vs * Vs) * ((4 : F) * ((1 : F) + δ))) * Rs := by
                rw [← mul_assoc ((Vs * Vs) * ((1 : F) + δ)) 4 Rs,
                    mul_assoc (Vs * Vs) ((1 : F) + δ) 4,
                    mul_comm ((1 : F) + δ) 4]
              rw [hB]
            _ = ((Vs * Vs) * ((4 : F) * ((1 : F) + δ))) * ((Rs * Rs) * (((2 : F) + δ) * ((2 : F) + δ))) := by
              rw [mul_assoc ((Vs * Vs) * ((4 : F) * ((1 : F) + δ))) Rs,
                  ← mul_assoc Rs Rs]
    have h_quad_id : m186d_normPowerTransfer δ = (1 : F) - sq δ / sq ((2 : F) + δ) := by
      unfold m186d_normPowerTransfer
      rw [← p186d_sq_two_add_sub_sq δ, NonOrderedField.sub_def,
          p186d_nof_add_div, p186d_nof_neg_div, p186d_nof_div_self hsq2d_ne,
          ← NonOrderedField.sub_def]
    have h_err_nonneg : (0 : F) ≤ sq δ / sq ((2 : F) + δ) :=
      p186d_div_nonneg (sq_nonneg δ) hsq2d_pos
    have h_norm_le_one : m186d_normPowerTransfer δ ≤ 1 := by
      apply p186d_le_of_sub_nonneg
      have h_diff : (1 : F) - m186d_normPowerTransfer δ = sq δ / sq ((2 : F) + δ) := by
        rw [h_quad_id, NonOrderedField.sub_def 1 (sq δ / sq ((2 : F) + δ)),
            NonOrderedField.sub_def, p186d_nof_neg_add, p186d_nof_neg_neg,
            ← add_assoc, add_neg_cancel, zero_add]
      rw [h_diff]
      exact h_err_nonneg
    have h_pmax_nonneg : (0 : F) ≤ m186d_matchedMaxPower Vs Rs :=
      p186d_div_nonneg (sq_nonneg Vs) (OrderedField.mul_pos p186d_four_pos hRs)
    have h_deliv_le :
        m186d_deliveredPower Vs Rs (Rs * ((1 : F) + δ)) ≤ m186d_matchedMaxPower Vs Rs := by
      rw [h_deliv]
      have h_mul := p186d_mul_le_mul_of_nonneg_left h_norm_le_one h_pmax_nonneg
      rw [mul_one] at h_mul
      exact h_mul
    have h_eq_iff : m186d_normPowerTransfer δ = 1 ↔ δ = 0 := by
      constructor
      · intro h_eq
        cases OrderedField.lt_trichotomy δ 0 with
        | inl hlt =>
          have hne : δ ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
          have hpos_err : (0 : F) < sq δ / sq ((2 : F) + δ) :=
            p186d_div_pos (sq_pos_of_ne_zero hne) hsq2d_pos
          have h_zero_err : sq δ / sq ((2 : F) + δ) = 0 := by
            have h1 : (1 : F) - m186d_normPowerTransfer δ = 0 := by
              rw [h_eq, sub_self]
            rw [h_quad_id, NonOrderedField.sub_def 1 (sq δ / sq ((2 : F) + δ)),
                NonOrderedField.sub_def, p186d_nof_neg_add, p186d_nof_neg_neg,
                ← add_assoc, add_neg_cancel, zero_add] at h1
            exact h1
          rw [h_zero_err] at hpos_err
          exact False.elim (OrderedField.lt_irrefl 0 hpos_err)
        | inr hrest =>
          cases hrest with
          | inl hz => exact hz
          | inr hgt =>
            have hpos_err : (0 : F) < sq δ / sq ((2 : F) + δ) :=
              p186d_div_pos (sq_pos_of_ne_zero (ne_of_gt hgt)) hsq2d_pos
            have h_zero_err : sq δ / sq ((2 : F) + δ) = 0 := by
              have h1 : (1 : F) - m186d_normPowerTransfer δ = 0 := by
                rw [h_eq, sub_self]
              rw [h_quad_id, NonOrderedField.sub_def 1 (sq δ / sq ((2 : F) + δ)),
                  NonOrderedField.sub_def, p186d_nof_neg_add, p186d_nof_neg_neg,
                  ← add_assoc, add_neg_cancel, zero_add] at h1
              exact h1
            rw [h_zero_err] at hpos_err
            exact False.elim (OrderedField.lt_irrefl 0 hpos_err)
      · intro h0
        rw [h_quad_id, h0]
        unfold sq
        rw [mul_zero, p186d_nof_zero_div, sub_zero]
    exact ⟨h2d, h_deliv, h_quad_id, h_norm_le_one, h_deliv_le, h_eq_iff⟩
  · have h5_pos : (0 : F) < (4 : F) + 1 := add_pos p186d_four_pos OrderedField.zero_lt_one
    have h10_pos : (0 : F) < m186d_ten := OrderedField.mul_pos p186d_two_pos h5_pos
    have h20_pos : (0 : F) < m186d_twenty := OrderedField.mul_pos p186d_four_pos h5_pos
    have h_cert20 := p186d_reciprocal_tolerance_error_identity h20_pos
    have h40_pos : (0 : F) < (2 : F) * m186d_twenty := OrderedField.mul_pos p186d_two_pos h20_pos
    have h40_lt_41 : (2 : F) * m186d_twenty < (2 : F) * m186d_twenty + 1 := by
      have hz1 : (0 : F) < 1 := OrderedField.zero_lt_one
      have h := OrderedField.add_lt_add_left hz1 ((2 : F) * m186d_twenty)
      rw [add_zero] at h
      exact h
    have h1600_pos : (0 : F) < m186d_c1600 := sq_pos_of_ne_zero (ne_of_gt h40_pos)
    have h1600_lt_1681 : (m186d_c1600 : F) < m186d_c1681 :=
      p186d_sq_lt_sq_of_pos h40_pos h40_lt_41
    have h1000_pos : (0 : F) < m186d_c1000 :=
      OrderedField.mul_pos h10_pos (sq_pos_of_ne_zero (ne_of_gt h10_pos))
    have h20_eq_2x10 : (m186d_twenty : F) = (2 : F) * m186d_ten := by
      unfold m186d_twenty m186d_ten
      have h4 : (4 : F) = (2 : F) * 2 := by
        apply Eq.symm
        change ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
        rw [mul_add, mul_one]
      rw [← mul_assoc 2 2 ((4 : F) + 1), ← h4]
    have h1600_eq : (m186d_c1600 : F) = ((4 : F) * (4 : F)) * sq m186d_ten := by
      unfold m186d_c1600
      rw [h20_eq_2x10, ← mul_assoc 2 2 m186d_ten]
      have h22 : (2 : F) * 2 = 4 := by
        change ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
        rw [mul_add, mul_one]
      rw [h22]
      unfold sq
      exact NonOrderedField.mul_mul_mul_comm 4 m186d_ten 4 m186d_ten
    have h10_lt_16 : (m186d_ten : F) < (4 : F) * 4 := by
      unfold m186d_ten
      have h5_lt_8 : (4 : F) + 1 < (2 : F) * 4 := by
        have h1_lt_4 : (1 : F) < 4 := by
          have h12 : (1 : F) < (1 : F) + 1 := by
            have hz1 : (0 : F) < 1 := OrderedField.zero_lt_one
            have h := OrderedField.add_lt_add_left hz1 1
            rw [add_zero] at h
            exact h
          have h24 : (2 : F) < (2 : F) + 2 := by
            have h2p : (0 : F) < 2 := p186d_two_pos
            have h := OrderedField.add_lt_add_left h2p (2 : F)
            rw [add_zero] at h
            exact h
          exact OrderedField.lt_trans h12 h24
        have h := OrderedField.add_lt_add_left h1_lt_4 4
        have h24_eq : (2 : F) * 4 = (4 : F) + 4 := by
          change ((1 : F) + 1) * 4 = (4 : F) + 4
          rw [add_mul, one_mul]
        rw [← h24_eq] at h
        exact h
      have h_mul := p186d_mul_lt_mul_of_pos_left h5_lt_8 p186d_two_pos
      have h224 : (2 : F) * ((2 : F) * 4) = (4 : F) * 4 := by
        rw [← mul_assoc 2 2 4]
        have h22 : (2 : F) * 2 = 4 := by
          change ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
          rw [mul_add, mul_one]
        rw [h22]
      rw [h224] at h_mul
      exact h_mul
    have h1000_lt_1600 : (m186d_c1000 : F) < m186d_c1600 := by
      unfold m186d_c1000
      rw [h1600_eq]
      exact p186d_mul_lt_mul_of_pos_right h10_lt_16 (sq_pos_of_ne_zero (ne_of_gt h10_pos))
    have h1000_lt_1681 : (m186d_c1000 : F) < m186d_c1681 :=
      OrderedField.lt_trans h1000_lt_1600 h1600_lt_1681
    exact ⟨h_cert20.1,
           p186d_one_div_lt_one_div_of_lt h1600_pos h1600_lt_1681,
           p186d_one_div_lt_one_div_of_lt h1000_pos h1000_lt_1681,
           h_cert20.2⟩
  · have h5_pos : (0 : F) < (4 : F) + 1 := add_pos p186d_four_pos OrderedField.zero_lt_one
    have h10_pos : (0 : F) < m186d_ten := OrderedField.mul_pos p186d_two_pos h5_pos
    have h_cert10 := p186d_reciprocal_tolerance_error_identity h10_pos
    have h20_eq_2x10 : (m186d_twenty : F) = (2 : F) * m186d_ten := by
      unfold m186d_twenty m186d_ten
      have h4 : (4 : F) = (2 : F) * 2 := by
        apply Eq.symm
        change ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
        rw [mul_add, mul_one]
      rw [← mul_assoc 2 2 ((4 : F) + 1), ← h4]
    have h20_pos : (0 : F) < m186d_twenty := OrderedField.mul_pos p186d_four_pos h5_pos
    have h20_lt_21 : (m186d_twenty : F) < (2 : F) * m186d_ten + 1 := by
      rw [h20_eq_2x10]
      have hz1 : (0 : F) < 1 := OrderedField.zero_lt_one
      have h := OrderedField.add_lt_add_left hz1 ((2 : F) * m186d_ten)
      rw [add_zero] at h
      exact h
    have h400_pos : (0 : F) < m186d_c400 := sq_pos_of_ne_zero (ne_of_gt h20_pos)
    have h400_lt_441 : (m186d_c400 : F) < m186d_c441 :=
      p186d_sq_lt_sq_of_pos h20_pos h20_lt_21
    have h44_eq : (4 : F) * (m186d_ten : F) + 4 = m186d_fortyFour := by
      unfold m186d_fortyFour
      rw [h20_eq_2x10, ← mul_assoc 2 2 m186d_ten]
      have h22 : (2 : F) * 2 = 4 := by
        change ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
        rw [mul_add, mul_one]
      rw [h22]
    have h_supp44 :
        ((1 : F) / (m186d_ten (F := F))) / ((1 : F) / m186d_c441) > m186d_fortyFour := by
      rw [← h44_eq]
      exact h_cert10.2
    exact ⟨h_cert10.1,
           p186d_one_div_lt_one_div_of_lt h400_pos h400_lt_441,
           h_supp44⟩

/-! ### Section D.4: Global Homogeneous Lot/Thermal Ratio Invariance (`T186.18`) -/

/-- Homogeneous resistive voltage-divider transfer `R2 / (R1 + R2)`. -/
def m186d_dividerTransfer {K : Type u} [NonOrderedField K] (R1 R2 : K) : K :=
  R2 / (R1 + R2)

/-- Non-inverting op-amp feedback gain `1 + Rf / Rg`. -/
def m186d_nonInvFeedbackGain {K : Type u} [NonOrderedField K] (Rg Rf : K) : K :=
  (1 : K) + Rf / Rg

/-- Wheatstone bridge differential transfer `R2 / (R1 + R2) - R4 / (R3 + R4)`. -/
def m186d_bridgeDiffTransfer {K : Type u} [NonOrderedField K] (R1 R2 R3 R4 : K) : K :=
  m186d_dividerTransfer R1 R2 - m186d_dividerTransfer R3 R4

/-- **`T186.18` — Homogeneous Ratio-Stock Exact Global Thermal & Wafer-Lot Drift Invariance**:
    Over any `[NonOrderedField K]`:
    (a) Under arbitrarily large uniform thermal or lot scaling `R_i(T) = α * R_i0` (`α ≠ 0`, e.g.,
        `α = 1 + TCR * ΔT`), every resistive voltage divider, non-inverting/inverting feedback gain,
        and 4-resistor Wheatstone bridge differential is **100% globally invariant (`0` error)**;
    (b) Under differential TCR mismatch `(α1 = 1 + ε1, α2 = 1 + ε2)`, the exact non-asymptotic divider
        shift equals `(R1 * R2 * (ε2 - ε1)) / ((R1 + R2) * (R1 * (1 + ε1) + R2 * (1 + ε2)))`,
        vanishing identically whenever `ε1 = ε2`! -/
theorem m186_homogeneous_ratio_stock_exact_global_thermal_and_lot_drift_invariance
    {K : Type u} [NonOrderedField K] :
    (∀ (α R1 R2 : K), α ≠ 0 → R1 + R2 ≠ 0 →
      m186d_dividerTransfer (α * R1) (α * R2) = m186d_dividerTransfer R1 R2) ∧
    (∀ (α Rg Rf : K), α ≠ 0 → Rg ≠ 0 →
      m186d_nonInvFeedbackGain (α * Rg) (α * Rf) = m186d_nonInvFeedbackGain Rg Rf) ∧
    (∀ (α R1 R2 R3 R4 : K), α ≠ 0 → R1 + R2 ≠ 0 → R3 + R4 ≠ 0 →
      m186d_bridgeDiffTransfer (α * R1) (α * R2) (α * R3) (α * R4) =
        m186d_bridgeDiffTransfer R1 R2 R3 R4) ∧
    (∀ (R1 R2 ε1 ε2 : K),
      R1 + R2 ≠ 0 →
      R1 * ((1 : K) + ε1) + R2 * ((1 : K) + ε2) ≠ 0 →
      m186d_dividerTransfer (R1 * ((1 : K) + ε1)) (R2 * ((1 : K) + ε2)) -
        m186d_dividerTransfer R1 R2 =
          ((R1 * R2) * (ε2 - ε1)) /
            ((R1 + R2) * (R1 * ((1 : K) + ε1) + R2 * ((1 : K) + ε2))) ∧
      (ε1 = ε2 →
        m186d_dividerTransfer (R1 * ((1 : K) + ε1)) (R2 * ((1 : K) + ε2)) -
          m186d_dividerTransfer R1 R2 = 0)) := by
  have h_div_inv :
      ∀ (α R1 R2 : K), α ≠ 0 → R1 + R2 ≠ 0 →
        m186d_dividerTransfer (α * R1) (α * R2) = m186d_dividerTransfer R1 R2 := by
    intro α R1 R2 hα hR12
    unfold m186d_dividerTransfer
    rw [← NonOrderedField.left_distrib α R1 R2]
    exact p186d_nof_mul_div_mul_left R2 (R1 + R2) α hα hR12
  refine ⟨h_div_inv, ?_, ?_, ?_⟩
  · intro α Rg Rf hα hRg
    unfold m186d_nonInvFeedbackGain
    rw [p186d_nof_mul_div_mul_left Rf Rg α hα hRg]
  · intro α R1 R2 R3 R4 hα h12 h34
    unfold m186d_bridgeDiffTransfer
    rw [h_div_inv α R1 R2 hα h12, h_div_inv α R3 R4 hα h34]
  · intro R1 R2 ε1 ε2 h12 h_pert
    unfold m186d_dividerTransfer
    have h_diff :=
      p186d_nof_sub_div_sub
        (R2 * ((1 : K) + ε2)) (R1 * ((1 : K) + ε1) + R2 * ((1 : K) + ε2))
        R2 (R1 + R2) h_pert h12
    have h_num :
        (R2 * ((1 : K) + ε2)) * (R1 + R2) -
          R2 * (R1 * ((1 : K) + ε1) + R2 * ((1 : K) + ε2)) =
          (R1 * R2) * (ε2 - ε1) := by
      calc (R2 * ((1 : K) + ε2)) * (R1 + R2) -
             R2 * (R1 * ((1 : K) + ε1) + R2 * ((1 : K) + ε2))
        _ = ((R2 * ((1 : K) + ε2)) * R1 + (R2 * ((1 : K) + ε2)) * R2) -
            (R2 * (R1 * ((1 : K) + ε1)) + (R2 * ((1 : K) + ε2)) * R2) := by
          rw [NonOrderedField.left_distrib (R2 * ((1 : K) + ε2)) R1 R2,
              NonOrderedField.left_distrib R2 (R1 * ((1 : K) + ε1)) (R2 * ((1 : K) + ε2)),
              NonOrderedField.mul_comm R2 (R2 * ((1 : K) + ε2))]
        _ = (R2 * ((1 : K) + ε2)) * R1 - R2 * (R1 * ((1 : K) + ε1)) := by
          rw [NonOrderedField.sub_def, p186d_nof_neg_add,
              NonOrderedField.add_comm (-(R2 * (R1 * ((1 : K) + ε1)))) (-((R2 * ((1 : K) + ε2)) * R2)),
              NonOrderedField.add_assoc ((R2 * ((1 : K) + ε2)) * R1),
              ← NonOrderedField.add_assoc ((R2 * ((1 : K) + ε2)) * R2),
              p186d_nof_add_neg_cancel, p186d_nof_zero_add, ← NonOrderedField.sub_def]
        _ = (R1 * R2) * ((1 : K) + ε2) - (R1 * R2) * ((1 : K) + ε1) := by
          have hL : (R2 * ((1 : K) + ε2)) * R1 = (R1 * R2) * ((1 : K) + ε2) := by
            rw [NonOrderedField.mul_comm (R2 * ((1 : K) + ε2)) R1,
                ← NonOrderedField.mul_assoc R1 R2 ((1 : K) + ε2)]
          have hR : R2 * (R1 * ((1 : K) + ε1)) = (R1 * R2) * ((1 : K) + ε1) := by
            rw [← NonOrderedField.mul_assoc R2 R1 ((1 : K) + ε1),
                NonOrderedField.mul_comm R2 R1]
          rw [hL, hR]
        _ = (R1 * R2) * (((1 : K) + ε2) - ((1 : K) + ε1)) :=
          (p186d_nof_mul_sub (R1 * R2) ((1 : K) + ε2) ((1 : K) + ε1)).symm
        _ = (R1 * R2) * (ε2 - ε1) := by
          have h_e : ((1 : K) + ε2) - ((1 : K) + ε1) = ε2 - ε1 := by
            rw [NonOrderedField.sub_def ((1 : K) + ε2) ((1 : K) + ε1),
                p186d_nof_neg_add,
                NonOrderedField.add_comm (1 : K) ε2,
                NonOrderedField.add_assoc ε2 (1 : K) (-(1 : K) + (-ε1)),
                ← NonOrderedField.add_assoc (1 : K) (-(1 : K)) (-ε1),
                p186d_nof_add_neg_cancel, p186d_nof_zero_add,
                ← NonOrderedField.sub_def]
          rw [h_e]
    have h_formula :
        (R2 * ((1 : K) + ε2)) / (R1 * ((1 : K) + ε1) + R2 * ((1 : K) + ε2)) -
          R2 / (R1 + R2) =
            ((R1 * R2) * (ε2 - ε1)) /
              ((R1 + R2) * (R1 * ((1 : K) + ε1) + R2 * ((1 : K) + ε2))) := by
      rw [h_diff, h_num,
          NonOrderedField.mul_comm (R1 * ((1 : K) + ε1) + R2 * ((1 : K) + ε2)) (R1 + R2)]
    refine ⟨h_formula, ?_⟩
    intro h_eq
    rw [h_formula, h_eq, NonOrderedField.sub_self,
        NonOrderedField.mul_zero, p186d_nof_zero_div]

/-! ### Section D.5: Parallel Ensemble Variance Compression & Convex-Hull Bound (`T186.19`) -/

/-- Constructive embedding `Nat → F` into `[OrderedField F]` (`0 ↦ 0`, `n + 1 ↦ natScalar n + 1`). -/
def m186d_natScalar {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | n + 1 => m186d_natScalar n + 1

/-- Mean value `(1 / (N + 1)) * ∑_{k=0}^{N} x_k` of an `(N + 1)`-element stock ensemble. -/
def m186d_ensembleMean {F : Type u} [OrderedField F] (N : Nat) (x : Fin (N + 1) → F) : F :=
  finSum (N + 1) x / m186d_natScalar (N + 1)

private theorem p186d_natScalar_nonneg {F : Type u} [OrderedField F] :
    ∀ n : Nat, (0 : F) ≤ m186d_natScalar n
  | 0 => le_refl 0
  | n + 1 => add_nonneg (p186d_natScalar_nonneg n) (le_of_lt OrderedField.zero_lt_one)

private theorem p186d_natScalar_succ_pos {F : Type u} [OrderedField F] (n : Nat) :
    (0 : F) < m186d_natScalar (n + 1) :=
  add_pos_of_nonneg_of_pos (p186d_natScalar_nonneg n) OrderedField.zero_lt_one

private theorem p186d_finSum_const {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (c : F), finSum n (fun _ => c) = m186d_natScalar n * c
  | 0, c => by
    change (0 : F) = (0 : F) * c
    exact (zero_mul c).symm
  | n + 1, c => by
    change finSum n (fun _ => c) + c = (m186d_natScalar n + 1) * c
    rw [p186d_finSum_const n c, add_mul, one_mul]

private theorem p186d_finSum_le_finSum {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f g : Fin n → F), (∀ k : Fin n, f k ≤ g k) → finSum n f ≤ finSum n g
  | 0, _f, _g, _h => le_refl 0
  | n + 1, f, g, h =>
    p186d_add_le_add
      (p186d_finSum_le_finSum n (fun i => f (castSuccFin i)) (fun i => g (castSuccFin i))
        (fun i => h (castSuccFin i)))
      (h (lastFin n))

private theorem p186d_finSum_nonneg {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f : Fin n → F), (∀ k : Fin n, (0 : F) ≤ f k) → (0 : F) ≤ finSum n f
  | 0, _f, _h => le_refl 0
  | n + 1, f, h =>
    add_nonneg
      (p186d_finSum_nonneg n (fun i => f (castSuccFin i)) (fun i => h (castSuccFin i)))
      (h (lastFin n))

private theorem p186d_finSum_add {F : Type u} [OrderedField F] (n : Nat) (f g : Fin n → F) :
    finSum n (fun k => f k + g k) = finSum n f + finSum n g := by
  rw [← m175_nof_finSum_eq_ordered_finSum,
      ← m175_nof_finSum_eq_ordered_finSum,
      ← m175_nof_finSum_eq_ordered_finSum]
  exact m175_nof_finSum_add n f g

private theorem p186d_finSum_sub {F : Type u} [OrderedField F] (n : Nat) (f g : Fin n → F) :
    finSum n (fun k => f k - g k) = finSum n f - finSum n g := by
  rw [← m175_nof_finSum_eq_ordered_finSum,
      ← m175_nof_finSum_eq_ordered_finSum,
      ← m175_nof_finSum_eq_ordered_finSum]
  exact m175_nof_finSum_sub n f g

private theorem p186d_mul_finSum {F : Type u} [OrderedField F] (n : Nat) (c : F) (f : Fin n → F) :
    c * finSum n f = finSum n (fun k => c * f k) := by
  rw [← m175_nof_finSum_eq_ordered_finSum,
      ← m175_nof_finSum_eq_ordered_finSum]
  exact m175_nof_mul_finSum n c f

private theorem p186d_finSum_congr {F : Type u} [OrderedField F] {n : Nat} {f g : Fin n → F}
    (h : ∀ k : Fin n, f k = g k) : finSum n f = finSum n g := by
  rw [← m175_nof_finSum_eq_ordered_finSum,
      ← m175_nof_finSum_eq_ordered_finSum]
  exact m175_nof_finSum_congr h

/-- **`T186.19` — Parallel-Series Ensemble Variance Compression & Worst-Case Convex-Hull Enclosure**:
    Over any `[OrderedField F]`, when `N + 1` nominal-`g0` (`g0 > 0`) stock resistors with individual
    perturbed conductances `g k = g0 * (1 + δ k)` are wired in an `(N + 1)`-way parallel-series invariant
    ensemble cell (`g_bar = m186d_ensembleMean N g`, `δ_bar = m186d_ensembleMean N δ`):
    (a) **Exact Affine Factored Mean & Worst-Case Convex-Hull Bound**:
        `g_bar = g0 * (1 + δ_bar)`, and if `δ_min ≤ δ k ≤ δ_max` for all `k` (in particular `-B ≤ δ k ≤ B`),
        then `δ_min ≤ δ_bar ≤ δ_max` (and `-B ≤ δ_bar ≤ B`);
    (b) **Exact Variance-Bias Energy Decomposition & Mean-Square Compression**:
        `∑_k (δ k - δ_bar)² + (N + 1) * δ_bar² = ∑_k (δ k)²`, so `δ_bar² ≤ (∑_k (δ k)²) / (N + 1)`,
        and for antithetic/balanced reel pairings (`∑_k δ k = 0`), `δ_bar = 0` and `g_bar = g0` **identically**! -/
theorem m186_parallel_ensemble_variance_reduction_and_worst_case_convex_hull_bound
    {F : Type u} [OrderedField F] (N : Nat) :
    (∀ (g0 : F) (δ : Fin (N + 1) → F),
      m186d_ensembleMean N (fun k => g0 * ((1 : F) + δ k)) =
        g0 * ((1 : F) + m186d_ensembleMean N δ)) ∧
    (∀ (δ : Fin (N + 1) → F) (δ_min δ_max : F),
      (∀ k : Fin (N + 1), δ_min ≤ δ k ∧ δ k ≤ δ_max) →
      δ_min ≤ m186d_ensembleMean N δ ∧ m186d_ensembleMean N δ ≤ δ_max) ∧
    (∀ (δ : Fin (N + 1) → F) (B : F),
      (∀ k : Fin (N + 1), -B ≤ δ k ∧ δ k ≤ B) →
      -B ≤ m186d_ensembleMean N δ ∧ m186d_ensembleMean N δ ≤ B) ∧
    (∀ (δ : Fin (N + 1) → F),
      finSum (N + 1) (fun k => sq (δ k - m186d_ensembleMean N δ)) +
          m186d_natScalar (N + 1) * sq (m186d_ensembleMean N δ) =
        finSum (N + 1) (fun k => sq (δ k)) ∧
      sq (m186d_ensembleMean N δ) ≤
        finSum (N + 1) (fun k => sq (δ k)) / m186d_natScalar (N + 1)) ∧
    (∀ (g0 : F) (δ : Fin (N + 1) → F),
      finSum (N + 1) δ = 0 →
      m186d_ensembleMean N δ = 0 ∧
      m186d_ensembleMean N (fun k => g0 * ((1 : F) + δ k)) = g0) := by
  have hM_pos : (0 : F) < m186d_natScalar (N + 1) := p186d_natScalar_succ_pos N
  have hM_ne : (m186d_natScalar (N + 1) : F) ≠ 0 := ne_of_gt hM_pos
  have h_affine :
      ∀ (g0 : F) (δ : Fin (N + 1) → F),
        m186d_ensembleMean N (fun k => g0 * ((1 : F) + δ k)) =
          g0 * ((1 : F) + m186d_ensembleMean N δ) := by
    intro g0 δ
    unfold m186d_ensembleMean
    rw [← p186d_mul_finSum (N + 1) g0 (fun k => (1 : F) + δ k),
        p186d_finSum_add (N + 1) (fun _ => (1 : F)) δ,
        p186d_finSum_const (N + 1) 1, mul_one,
        ← p186d_nof_mul_div_assoc g0,
        p186d_nof_add_div, p186d_nof_div_self hM_ne]
  have h_hull :
      ∀ (δ : Fin (N + 1) → F) (δ_min δ_max : F),
        (∀ k : Fin (N + 1), δ_min ≤ δ k ∧ δ k ≤ δ_max) →
        δ_min ≤ m186d_ensembleMean N δ ∧ m186d_ensembleMean N δ ≤ δ_max := by
    intro δ δ_min δ_max h_bnd
    unfold m186d_ensembleMean
    have h_lo_sum : finSum (N + 1) (fun _ => δ_min) ≤ finSum (N + 1) δ :=
      p186d_finSum_le_finSum (N + 1) (fun _ => δ_min) δ (fun k => (h_bnd k).1)
    have h_hi_sum : finSum (N + 1) δ ≤ finSum (N + 1) (fun _ => δ_max) :=
      p186d_finSum_le_finSum (N + 1) δ (fun _ => δ_max) (fun k => (h_bnd k).2)
    rw [p186d_finSum_const (N + 1) δ_min] at h_lo_sum
    rw [p186d_finSum_const (N + 1) δ_max] at h_hi_sum
    have h_lo := p186d_div_le_div_of_le_of_pos h_lo_sum hM_pos
    have h_hi := p186d_div_le_div_of_le_of_pos h_hi_sum hM_pos
    rw [mul_comm (m186d_natScalar (N + 1)) δ_min,
        NonOrderedField.mul_div_cancel_right δ_min hM_ne] at h_lo
    rw [mul_comm (m186d_natScalar (N + 1)) δ_max,
        NonOrderedField.mul_div_cancel_right δ_max hM_ne] at h_hi
    exact ⟨h_lo, h_hi⟩
  refine ⟨h_affine, h_hull, ?_, ?_, ?_⟩
  · intro δ B hB
    exact h_hull δ (-B) B hB
  · intro δ
    let μ : F := m186d_ensembleMean N δ
    have h_M_mu : m186d_natScalar (N + 1) * μ = finSum (N + 1) δ :=
      NonOrderedField.mul_div_cancel_left (finSum (N + 1) δ) hM_ne
    have h_pt :
        ∀ k : Fin (N + 1), sq (δ k - μ) = (sq (δ k) + sq μ) - ((2 : F) * μ) * δ k := by
      intro k
      unfold sq
      calc (δ k - μ) * (δ k - μ)
        _ = (δ k * δ k - δ k * μ) - (μ * δ k - μ * μ) := by
          rw [p186d_nof_sub_mul (δ k) μ (δ k - μ),
              mul_sub (δ k) (δ k) μ,
              mul_sub μ (δ k) μ]
        _ = (δ k * δ k + μ * μ) - (μ * δ k + μ * δ k) := by
          rw [mul_comm (δ k) μ,
              NonOrderedField.sub_def (δ k * δ k - μ * δ k),
              NonOrderedField.sub_def (μ * δ k) (μ * μ),
              p186d_nof_neg_add, p186d_nof_neg_neg,
              NonOrderedField.sub_def (δ k * δ k) (μ * δ k),
              add_comm (-(μ * δ k)) (μ * μ),
              add_add_add_comm (δ k * δ k) (-(μ * δ k)) (μ * μ) (-(μ * δ k)),
              ← p186d_nof_neg_add (μ * δ k) (μ * δ k),
              ← NonOrderedField.sub_def]
        _ = (δ k * δ k + μ * μ) - ((2 : F) * μ) * δ k := by
          have h2 : ((2 : F) * μ) * δ k = μ * δ k + μ * δ k := by
            change (((1 : F) + 1) * μ) * δ k = μ * δ k + μ * δ k
            rw [add_mul 1 1 μ, one_mul, add_mul μ μ (δ k)]
          rw [h2]
    have h_sum_dev :
        finSum (N + 1) (fun k => sq (δ k - μ)) =
          finSum (N + 1) (fun k => sq (δ k)) - m186d_natScalar (N + 1) * sq μ := by
      calc finSum (N + 1) (fun k => sq (δ k - μ))
        _ = finSum (N + 1) (fun k => (sq (δ k) + sq μ) - ((2 : F) * μ) * δ k) :=
          p186d_finSum_congr h_pt
        _ = (finSum (N + 1) (fun k => sq (δ k)) + finSum (N + 1) (fun _ => sq μ)) -
            ((2 : F) * μ) * finSum (N + 1) δ := by
          rw [p186d_finSum_sub, p186d_finSum_add, ← p186d_mul_finSum]
        _ = (finSum (N + 1) (fun k => sq (δ k)) + m186d_natScalar (N + 1) * sq μ) -
            ((2 : F) * μ) * (m186d_natScalar (N + 1) * μ) := by
          rw [p186d_finSum_const (N + 1) (sq μ), h_M_mu]
        _ = (finSum (N + 1) (fun k => sq (δ k)) + m186d_natScalar (N + 1) * sq μ) -
            (m186d_natScalar (N + 1) * sq μ + m186d_natScalar (N + 1) * sq μ) := by
          have h_dbl :
              ((2 : F) * μ) * (m186d_natScalar (N + 1) * μ) =
                m186d_natScalar (N + 1) * sq μ + m186d_natScalar (N + 1) * sq μ := by
            unfold sq
            calc ((2 : F) * μ) * (m186d_natScalar (N + 1) * μ)
              _ = ((2 : F) * m186d_natScalar (N + 1)) * (μ * μ) :=
                NonOrderedField.mul_mul_mul_comm 2 μ (m186d_natScalar (N + 1)) μ
              _ = (m186d_natScalar (N + 1) + m186d_natScalar (N + 1)) * (μ * μ) := by
                change (((1 : F) + 1) * m186d_natScalar (N + 1)) * (μ * μ) = _
                rw [add_mul 1 1 (m186d_natScalar (N + 1)), one_mul]
              _ = m186d_natScalar (N + 1) * (μ * μ) + m186d_natScalar (N + 1) * (μ * μ) :=
                add_mul _ _ _
          rw [h_dbl]
        _ = finSum (N + 1) (fun k => sq (δ k)) - m186d_natScalar (N + 1) * sq μ := by
          rw [NonOrderedField.sub_def, p186d_nof_neg_add,
              add_assoc (finSum (N + 1) (fun k => sq (δ k))),
              ← add_assoc (m186d_natScalar (N + 1) * sq μ),
              add_neg_cancel, zero_add, ← NonOrderedField.sub_def]
    have h_decomp :
        finSum (N + 1) (fun k => sq (δ k - μ)) + m186d_natScalar (N + 1) * sq μ =
          finSum (N + 1) (fun k => sq (δ k)) := by
      rw [h_sum_dev, p186d_nof_sub_add_cancel]
    have h_var_nonneg : (0 : F) ≤ finSum (N + 1) (fun k => sq (δ k - μ)) :=
      p186d_finSum_nonneg (N + 1) (fun k => sq (δ k - μ)) (fun k => sq_nonneg (δ k - μ))
    have h_bias_le : m186d_natScalar (N + 1) * sq μ ≤ finSum (N + 1) (fun k => sq (δ k)) := by
      apply p186d_le_of_sub_nonneg
      rw [← h_sum_dev]
      exact h_var_nonneg
    have h_cs := p186d_div_le_div_of_le_of_pos h_bias_le hM_pos
    rw [mul_comm (m186d_natScalar (N + 1)) (sq μ),
        NonOrderedField.mul_div_cancel_right (sq μ) hM_ne] at h_cs
    exact ⟨h_decomp, h_cs⟩
  · intro g0 δ h_sum0
    have h_m0 : m186d_ensembleMean N δ = 0 := by
      unfold m186d_ensembleMean
      rw [h_sum0, p186d_nof_zero_div]
    refine ⟨h_m0, ?_⟩
    rw [h_affine, h_m0, add_zero, mul_one]

/-! ### Section D.6: Self-Dual Wheatstone Bridge & Gyrator Resonant Notch Null Stability (`T186.20`) -/

/-- Normalized detector leakage power `sq (m186d_bridgeDiffTransfer R1 R2 R3 R4)` of a Wheatstone bridge. -/
def m186d_bridgeNormNullPower {F : Type u} [OrderedField F] (R1 R2 R3 R4 : F) : F :=
  sq (m186d_bridgeDiffTransfer R1 R2 R3 R4)

/-- Normalized resonant gyrator/LC notch power transmission under fractional reactance ratio `u = 1 + δ`
    and normalized damping `γ > 0`: `|H_notch(u)|² = (u - 1)² / ((u - 1)² + γ² * u²)`. -/
def m186d_gyratorNotchPower {F : Type u} [OrderedField F] (γ u : F) : F :=
  sq (u - 1) / (sq (u - 1) + sq (γ * u))

/-- **`T186.20` — Self-Dual Wheatstone Bridge & Gyrator Resonant Notch Quadratic Null Stability**:
    Over any `[OrderedField F]`:
    (a) **Common-Mode Drift Annihilation**: Under arbitrarily large uniform thermal/lot drift `α > 0` on
        each bridge arm (`R1 = α*R, R2 = α*R, R3 = β*R, R4 = β*R` with `R > 0, α > 0, β > 0`), the bridge
        differential and detector leakage power vanish identically (`0`);
    (b) **Push-Pull & Single-Element Quadratic Null Power**:
        - Push-pull self-dual differential perturbation `(R*(1+δ), R*(1-δ), R*(1-δ), R*(1+δ))` yields exact
          normalized leakage power `δ²`;
        - Single-arm stock tolerance `(R*(1+δ), R, R, R)` (`1 + δ > 0`) yields exact normalized leakage
          power `δ² / (4 * (2 + δ)²)`, strictly `16×` (`1 / (4 * (2 + δ)²) < 1 / 16` for `δ > 0`, and
          `≤ δ² / 4` whenever `-1 ≤ δ`) smaller than `δ²`;
    (c) **Self-Dual Gyrator / LC Resonant Notch Quadratic Null Stability**:
        At nominal match `u = 1` (`δ = 0`), `m186d_gyratorNotchPower γ 1 = 0` (`100%` transmission null),
        and for any finite tolerance `u = 1 + δ > 0` (`γ > 0`), `0 ≤ m186d_gyratorNotchPower γ (1 + δ)` and
        `m186d_gyratorNotchPower γ (1 + δ) ≤ sq δ / sq (γ * (1 + δ))` (pure `O(δ²)` quadratic null floor)! -/
theorem m186_self_dual_wheatstone_and_gyrator_resonant_notch_quadratic_null_stability
    {F : Type u} [OrderedField F] :
    (∀ (R α β : F), (0 : F) < R → (0 : F) < α → (0 : F) < β →
      m186d_bridgeDiffTransfer (α * R) (α * R) (β * R) (β * R) = 0 ∧
      m186d_bridgeNormNullPower (α * R) (α * R) (β * R) (β * R) = 0) ∧
    (∀ (R δ : F), (0 : F) < R →
      m186d_bridgeNormNullPower
        (R * ((1 : F) + δ)) (R * ((1 : F) - δ))
        (R * ((1 : F) - δ)) (R * ((1 : F) + δ)) = sq δ) ∧
    (∀ (R δ : F), (0 : F) < R → (0 : F) < (1 : F) + δ →
      m186d_bridgeNormNullPower (R * ((1 : F) + δ)) R R R =
        sq δ / ((4 : F) * sq ((2 : F) + δ)) ∧
      ((0 : F) ≤ δ →
        m186d_bridgeNormNullPower (R * ((1 : F) + δ)) R R R ≤ sq δ / ((4 : F) * 4))) ∧
    (∀ (γ δ : F), (0 : F) < γ → (0 : F) < (1 : F) + δ →
      m186d_gyratorNotchPower γ 1 = 0 ∧
      (0 : F) ≤ m186d_gyratorNotchPower γ ((1 : F) + δ) ∧
      m186d_gyratorNotchPower γ ((1 : F) + δ) ≤ sq δ / sq (γ * ((1 : F) + δ))) := by
  have h2_ne : (2 : F) ≠ 0 := ne_of_gt p186d_two_pos
  have h_half : ∀ (X : F), X ≠ 0 → X / (X + X) = (1 : F) / 2 := by
    intro X hX
    have hXX : X + X = X * 2 := by
      change X + X = X * ((1 : F) + 1)
      rw [mul_add, mul_one]
    rw [hXX]
    have hX1 : X = X * 1 := (mul_one X).symm
    calc X / (X * 2)
      _ = (X * 1) / (X * 2) := congrArg (fun z => z / (X * 2)) hX1
      _ = (1 : F) / 2 := p186d_nof_mul_div_mul_left 1 2 X hX h2_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R α β hR hα hβ
    have hαR : α * R ≠ 0 := ne_of_gt (OrderedField.mul_pos hα hR)
    have hβR : β * R ≠ 0 := ne_of_gt (OrderedField.mul_pos hβ hR)
    have h_diff0 : m186d_bridgeDiffTransfer (α * R) (α * R) (β * R) (β * R) = 0 := by
      unfold m186d_bridgeDiffTransfer m186d_dividerTransfer
      rw [h_half (α * R) hαR, h_half (β * R) hβR, sub_self]
    refine ⟨h_diff0, ?_⟩
    unfold m186d_bridgeNormNullPower
    rw [h_diff0]
    unfold sq
    exact mul_zero 0
  · intro R δ hR
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have h_sum_pm : ((1 : F) + δ) + ((1 : F) - δ) = 2 := by
      rw [NonOrderedField.sub_def 1 δ,
          add_add_add_comm 1 δ 1 (-δ),
          add_neg_cancel, add_zero]
      rfl
    have h_sum_mp : ((1 : F) - δ) + ((1 : F) + δ) = 2 := by
      rw [add_comm ((1 : F) - δ) ((1 : F) + δ)]
      exact h_sum_pm
    unfold m186d_bridgeNormNullPower m186d_bridgeDiffTransfer m186d_dividerTransfer
    rw [← mul_add R ((1 : F) + δ) ((1 : F) - δ),
        ← mul_add R ((1 : F) - δ) ((1 : F) + δ),
        h_sum_pm, h_sum_mp,
        p186d_nof_mul_div_mul_left ((1 : F) - δ) 2 R hR_ne h2_ne,
        p186d_nof_mul_div_mul_left ((1 : F) + δ) 2 R hR_ne h2_ne]
    have h_v : ((1 : F) - δ) / 2 - ((1 : F) + δ) / 2 = -δ := by
      rw [NonOrderedField.sub_def (((1 : F) - δ) / 2) (((1 : F) + δ) / 2),
          ← p186d_nof_neg_div, ← p186d_nof_add_div]
      have h_num : ((1 : F) - δ) + (-((1 : F) + δ)) = -(2 * δ) := by
        calc ((1 : F) - δ) + (-((1 : F) + δ))
          _ = ((1 : F) + (-δ)) + ((-1) + (-δ)) := by
            rw [NonOrderedField.sub_def, p186d_nof_neg_add]
          _ = ((1 : F) + (-1)) + ((-δ) + (-δ)) :=
            add_add_add_comm 1 (-δ) (-1) (-δ)
          _ = -(δ + δ) := by
            rw [add_neg_cancel, zero_add, ← p186d_nof_neg_add]
          _ = -((2 : F) * δ) := by
            have h2d : (2 : F) * δ = δ + δ := by
              change ((1 : F) + 1) * δ = δ + δ
              rw [add_mul, one_mul]
            rw [h2d]
      rw [h_num, p186d_nof_neg_div, mul_comm 2 δ,
          NonOrderedField.mul_div_cancel_right δ h2_ne]
    rw [h_v]
    unfold sq
    exact neg_mul_neg δ δ
  · intro R δ hR h1d
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have h2d_eq : (2 : F) + δ = ((1 : F) + δ) + 1 := by
      calc (2 : F) + δ
        _ = ((1 : F) + 1) + δ := rfl
        _ = (1 : F) + ((1 : F) + δ) := add_assoc 1 1 δ
        _ = ((1 : F) + δ) + 1 := add_comm 1 ((1 : F) + δ)
    have h2d_pos : (0 : F) < (2 : F) + δ := by
      rw [h2d_eq]
      exact add_pos h1d OrderedField.zero_lt_one
    have h2d_ne : (2 : F) + δ ≠ 0 := ne_of_gt h2d_pos
    have h_arm1 :
        m186d_dividerTransfer (R * ((1 : F) + δ)) R = (1 : F) / ((2 : F) + δ) := by
      unfold m186d_dividerTransfer
      have h_den : R * ((1 : F) + δ) + R = R * ((2 : F) + δ) := by
        calc R * ((1 : F) + δ) + R
          _ = R * ((1 : F) + δ) + R * 1 := by rw [mul_one R]
          _ = R * (((1 : F) + δ) + 1) := (mul_add R ((1 : F) + δ) 1).symm
          _ = R * ((2 : F) + δ) := by rw [← h2d_eq]
      have hR1 : R = R * 1 := (mul_one R).symm
      calc R / (R * ((1 : F) + δ) + R)
        _ = R / (R * ((2 : F) + δ)) := by rw [h_den]
        _ = (R * 1) / (R * ((2 : F) + δ)) := congrArg (fun z => z / (R * ((2 : F) + δ))) hR1
        _ = (1 : F) / ((2 : F) + δ) :=
          p186d_nof_mul_div_mul_left 1 ((2 : F) + δ) R hR_ne h2d_ne
    have h_diff_single :
        m186d_bridgeDiffTransfer (R * ((1 : F) + δ)) R R R =
          (-δ) / ((2 : F) * ((2 : F) + δ)) := by
      unfold m186d_bridgeDiffTransfer
      rw [h_arm1]
      change (1 : F) / ((2 : F) + δ) - R / (R + R) = (-δ) / ((2 : F) * ((2 : F) + δ))
      rw [h_half R hR_ne,
          p186d_nof_sub_div_sub 1 ((2 : F) + δ) 1 2 h2d_ne h2_ne]
      have h_num : (1 : F) * 2 - (1 : F) * ((2 : F) + δ) = -δ := by
        rw [one_mul, one_mul, NonOrderedField.sub_def 2 ((2 : F) + δ),
            p186d_nof_neg_add, ← add_assoc, add_neg_cancel, zero_add]
      rw [h_num, mul_comm ((2 : F) + δ) 2]
    have h_pwr_single :
        m186d_bridgeNormNullPower (R * ((1 : F) + δ)) R R R =
          sq δ / ((4 : F) * sq ((2 : F) + δ)) := by
      unfold m186d_bridgeNormNullPower
      rw [h_diff_single]
      have h2_2d_ne : (2 : F) * ((2 : F) + δ) ≠ 0 := NonOrderedField.mul_ne_zero h2_ne h2d_ne
      have h22 : (2 : F) * 2 = 4 := by
        change ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
        rw [mul_add, mul_one]
      unfold sq
      apply Eq.symm
      apply p186d_nof_div_eq_of_mul_eq
        (NonOrderedField.mul_ne_zero (ne_of_gt p186d_four_pos)
          (NonOrderedField.mul_ne_zero h2d_ne h2d_ne))
      calc ((4 : F) * (((2 : F) + δ) * ((2 : F) + δ))) *
           (((-δ) / ((2 : F) * ((2 : F) + δ))) * ((-δ) / ((2 : F) * ((2 : F) + δ))))
        _ = (((2 : F) * ((2 : F) + δ)) * ((2 : F) * ((2 : F) + δ))) *
            (((-δ) / ((2 : F) * ((2 : F) + δ))) * ((-δ) / ((2 : F) * ((2 : F) + δ)))) := by
          rw [NonOrderedField.mul_mul_mul_comm 2 ((2 : F) + δ) 2 ((2 : F) + δ), h22]
        _ = (((2 : F) * ((2 : F) + δ)) * ((-δ) / ((2 : F) * ((2 : F) + δ)))) *
            (((2 : F) * ((2 : F) + δ)) * ((-δ) / ((2 : F) * ((2 : F) + δ)))) :=
          NonOrderedField.mul_mul_mul_comm _ _ _ _
        _ = (-δ) * (-δ) := by
          rw [NonOrderedField.mul_div_cancel_left (-δ) h2_2d_ne]
        _ = δ * δ := neg_mul_neg δ δ
    refine ⟨h_pwr_single, ?_⟩
    intro hδ_nonneg
    rw [h_pwr_single]
    cases (le_iff_lt_or_eq 0 δ).mp hδ_nonneg with
    | inr hδ0 =>
      rw [← hδ0]
      unfold sq
      rw [mul_zero, p186d_nof_zero_div, p186d_nof_zero_div]
      exact le_refl 0
    | inl hδ_pos =>
      have h2_lt_2d : (2 : F) < (2 : F) + δ := by
        have h := OrderedField.add_lt_add_left hδ_pos 2
        rw [add_zero] at h
        exact h
      have h4_eq_sq2 : (4 : F) = sq 2 := by
        unfold sq
        apply Eq.symm
        change ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
        rw [mul_add, mul_one]
      have h4_lt_sq2d : (4 : F) < sq ((2 : F) + δ) := by
        rw [h4_eq_sq2]
        exact p186d_sq_lt_sq_of_pos p186d_two_pos h2_lt_2d
      have h16_pos : (0 : F) < (4 : F) * 4 :=
        OrderedField.mul_pos p186d_four_pos p186d_four_pos
      have h16_lt_den : (4 : F) * 4 < (4 : F) * sq ((2 : F) + δ) :=
        p186d_mul_lt_mul_of_pos_left h4_lt_sq2d p186d_four_pos
      have h_inv_lt := p186d_one_div_lt_one_div_of_lt h16_pos h16_lt_den
      have h_mul :=
        p186d_mul_lt_mul_of_pos_left h_inv_lt (sq_pos_of_ne_zero (ne_of_gt hδ_pos))
      rw [p186d_nof_mul_div_assoc, p186d_nof_mul_div_assoc, mul_one] at h_mul
      exact le_of_lt h_mul
  · intro γ δ hγ h1d
    have h_u1 : m186d_gyratorNotchPower γ 1 = 0 := by
      unfold m186d_gyratorNotchPower
      rw [sub_self]
      have h0sq : sq (0 : F) = 0 := by unfold sq; exact mul_zero 0
      rw [h0sq, p186d_nof_zero_div]
    have h_sub_u : ((1 : F) + δ) - 1 = δ := by
      rw [add_comm 1 δ]
      exact p186d_nof_add_sub_cancel δ 1
    have h_gu_pos : (0 : F) < γ * ((1 : F) + δ) := OrderedField.mul_pos hγ h1d
    have h_sq_gu_pos : (0 : F) < sq (γ * ((1 : F) + δ)) :=
      sq_pos_of_ne_zero (ne_of_gt h_gu_pos)
    have h_den_pos :
        (0 : F) < sq (((1 : F) + δ) - 1) + sq (γ * ((1 : F) + δ)) :=
      add_pos_of_nonneg_of_pos (sq_nonneg (((1 : F) + δ) - 1)) h_sq_gu_pos
    have h_nonneg : (0 : F) ≤ m186d_gyratorNotchPower γ ((1 : F) + δ) := by
      unfold m186d_gyratorNotchPower
      exact p186d_div_nonneg (sq_nonneg (((1 : F) + δ) - 1)) h_den_pos
    have h_upper :
        m186d_gyratorNotchPower γ ((1 : F) + δ) ≤ sq δ / sq (γ * ((1 : F) + δ)) := by
      unfold m186d_gyratorNotchPower
      rw [h_sub_u]
      cases OrderedField.lt_trichotomy δ 0 with
      | inl hlt =>
        have hne : δ ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
        have h_sqd_pos : (0 : F) < sq δ := sq_pos_of_ne_zero hne
        have h_lt_den : sq (γ * ((1 : F) + δ)) < sq δ + sq (γ * ((1 : F) + δ)) := by
          have h := OrderedField.add_lt_add_left h_sqd_pos (sq (γ * ((1 : F) + δ)))
          rw [add_zero, add_comm (sq (γ * ((1 : F) + δ))) (sq δ)] at h
          exact h
        have h_inv_lt := p186d_one_div_lt_one_div_of_lt h_sq_gu_pos h_lt_den
        have h_mul := p186d_mul_lt_mul_of_pos_left h_inv_lt h_sqd_pos
        rw [p186d_nof_mul_div_assoc, p186d_nof_mul_div_assoc, mul_one] at h_mul
        exact le_of_lt h_mul
      | inr hrest =>
        cases hrest with
        | inl hz =>
          rw [hz]
          have h0sq : sq (0 : F) = 0 := by unfold sq; exact mul_zero 0
          rw [h0sq, p186d_nof_zero_div, p186d_nof_zero_div]
          exact le_refl 0
        | inr hgt =>
          have h_sqd_pos : (0 : F) < sq δ := sq_pos_of_ne_zero (ne_of_gt hgt)
          have h_lt_den : sq (γ * ((1 : F) + δ)) < sq δ + sq (γ * ((1 : F) + δ)) := by
            have h := OrderedField.add_lt_add_left h_sqd_pos (sq (γ * ((1 : F) + δ)))
            rw [add_zero, add_comm (sq (γ * ((1 : F) + δ))) (sq δ)] at h
            exact h
          have h_inv_lt := p186d_one_div_lt_one_div_of_lt h_sq_gu_pos h_lt_den
          have h_mul := p186d_mul_lt_mul_of_pos_left h_inv_lt h_sqd_pos
          rw [p186d_nof_mul_div_assoc, p186d_nof_mul_div_assoc, mul_one] at h_mul
          exact le_of_lt h_mul
    exact ⟨h_u1, h_nonneg, h_upper⟩

end M186PartDWeilJetZeroSensitivityToleranceShielding
-- END M186 PART D

-- BEGIN M186 PART E
section M186PartECostMonoidalCategoryAndKronCompression

/-!
================================================================================
MODULE 186 — PART E (`Theorems 186.21–186.25`):
COST-GRADED & TROPICAL MIN-PLUS SYMMETRIC MONOIDAL CATEGORY OF OPEN-PORT STOCK
NETWORKS, KRON CLIQUE-TO-STAR `N(N-1)/2 → N` QUADRATIC-TO-LINEAR BOM COST
COMPRESSION, CLOSED-FORM `Δ → Y` `3×` SILICON AREA REDUCTION & SINGLE-SKU BULK
REEL VS. MULTI-SKU SMT FEEDER CROSSOVER ECONOMICS
================================================================================
Solves Root Cause #5 of Iterative Circuit Design: BOM Cost & Component-Count
Suboptimality, completely constructively (`Init`-only, zero kernel postulates).
================================================================================
-/

/-! ### Private Constructive Ordered-Field, Finite-Sum & Arithmetic Helpers (`p186e_*`) -/

private theorem p186e_lt_asymm {F : Type u} [OrderedField F] {a b : F} (h : a < b) :
    ¬ (b < a) :=
  fun hba => OrderedField.lt_irrefl a (OrderedField.lt_trans h hba)

private theorem p186e_le_antisymm {F : Type u} [OrderedField F] {a b : F}
    (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inr heq => exact heq
  | inl hlt =>
    cases (le_iff_lt_or_eq b a).mp hba with
    | inr heq => exact heq.symm
    | inl hgt => exact False.elim (p186e_lt_asymm hlt hgt)

private theorem p186e_le_trans {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl h1 =>
    cases (le_iff_lt_or_eq b c).mp hbc with
    | inl h2 => exact le_of_lt (OrderedField.lt_trans h1 h2)
    | inr h2 =>
      rw [← h2]
      exact le_of_lt h1
  | inr h1 =>
    rw [h1]
    exact hbc

private theorem p186e_lt_of_le_of_lt {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl h1 => exact OrderedField.lt_trans h1 hbc
  | inr h1 =>
    rw [h1]
    exact hbc

private theorem p186e_add_lt_add_right {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) (c : F) : a + c < b + c := by
  have h1 : c + a < c + b := OrderedField.add_lt_add_left h c
  rw [add_comm c a, add_comm c b] at h1
  exact h1

private theorem p186e_add_le_add_left {F : Type u} [OrderedField F] {a b : F}
    (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (OrderedField.add_lt_add_left hlt c)
  | inr heq =>
    rw [heq]
    exact le_refl (c + b)

private theorem p186e_add_le_add_right {F : Type u} [OrderedField F] {a b : F}
    (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact p186e_add_le_add_left h c

private theorem p186e_add_le_add {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  p186e_le_trans (p186e_add_le_add_right hab c) (p186e_add_le_add_left hcd b)

private theorem p186e_sub_pos_iff_lt {F : Type u} [OrderedField F] {a b : F} :
    (0 : F) < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left h a
    have h2 : a + (b - a) = b := by
      calc a + (b - a)
        _ = (b + (-a)) + a := by rw [add_comm a (b - a), sub_eq_add_neg b a]
        _ = b + ((-a) + a) := add_assoc b (-a) a
        _ = b + 0 := by rw [neg_add_cancel a]
        _ = b := add_zero b
    rw [add_zero a, h2] at h1
    exact h1
  · intro h
    have h1 : a + (-a) < b + (-a) := p186e_add_lt_add_right h (-a)
    rw [add_neg_cancel a, ← sub_eq_add_neg b a] at h1
    exact h1

private theorem p186e_sub_nonneg_iff_le {F : Type u} [OrderedField F] {a b : F} :
    (0 : F) ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    cases (le_iff_lt_or_eq 0 (b - a)).mp h with
    | inl hlt => exact le_of_lt (p186e_sub_pos_iff_lt.mp hlt)
    | inr heq =>
      have hba : b = a := NonOrderedField.sub_eq_zero_iff.mp heq.symm
      rw [hba]
      exact le_refl a
  · intro h
    cases (le_iff_lt_or_eq a b).mp h with
    | inl hlt => exact le_of_lt (p186e_sub_pos_iff_lt.mpr hlt)
    | inr heq =>
      rw [heq, sub_self b]
      exact le_refl 0

private theorem p186e_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (hc : (0 : F) < c) (hab : a < b) : c * a < c * b := by
  apply p186e_sub_pos_iff_lt.mp
  rw [← mul_sub c b a]
  exact OrderedField.mul_pos hc (p186e_sub_pos_iff_lt.mpr hab)

private theorem p186e_mul_lt_mul_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (hc : (0 : F) < c) (hab : a < b) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact p186e_mul_lt_mul_of_pos_left hc hab

private theorem p186e_mul_le_mul_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (hc : (0 : F) < c) (hab : a ≤ b) : c * a ≤ c * b := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact le_of_lt (p186e_mul_lt_mul_of_pos_left hc hlt)
  | inr heq =>
    rw [heq]
    exact le_refl (c * b)

private theorem p186e_mul_le_mul_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (hc : (0 : F) < c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact p186e_mul_le_mul_of_pos_left hc hab

private theorem p186e_inv_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) :
    (0 : F) < inv a := by
  have hne : a ≠ 0 := ne_of_gt ha
  cases OrderedField.lt_trichotomy 0 (inv a) with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl heq0 =>
      have h10 : (1 : F) = 0 := by
        calc (1 : F)
          _ = a * inv a := (mul_inv_cancel hne).symm
          _ = a * 0 := by rw [← heq0]
          _ = 0 := mul_zero a
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h10)
    | inr hneg =>
      have hn : (0 : F) < -(inv a) := neg_pos_of_neg hneg
      have hm : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha hn
      rw [mul_neg, mul_inv_cancel hne] at hm
      have h10 : (1 : F) + 0 < (1 : F) + (-(1 : F)) := OrderedField.add_lt_add_left hm 1
      rw [add_zero, add_neg_cancel] at h10
      exact False.elim (p186e_lt_asymm OrderedField.zero_lt_one h10)

private theorem p186e_div_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p186e_inv_pos hb)

private theorem p186e_two_pos {F : Type u} [OrderedField F] : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p186e_three_pos {F : Type u} [OrderedField F] : (0 : F) < 3 :=
  add_pos p186e_two_pos OrderedField.zero_lt_one

private theorem p186e_add_div {F : Type u} [OrderedField F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem p186e_finSum_congr {F : Type u} [OrderedField F] {n : Nat} {f g : Fin n → F}
    (h : ∀ i, f i = g i) : finSum n f = finSum n g := by
  rw [← m175_nof_finSum_eq_ordered_finSum n f, ← m175_nof_finSum_eq_ordered_finSum n g]
  exact m175_nof_finSum_congr h

private theorem p186e_finSum_add {F : Type u} [OrderedField F] (n : Nat) (f g : Fin n → F) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  rw [← m175_nof_finSum_eq_ordered_finSum, ← m175_nof_finSum_eq_ordered_finSum n f,
      ← m175_nof_finSum_eq_ordered_finSum n g]
  exact m175_nof_finSum_add n f g

private theorem p186e_finSum_sub {F : Type u} [OrderedField F] (n : Nat) (f g : Fin n → F) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  rw [← m175_nof_finSum_eq_ordered_finSum, ← m175_nof_finSum_eq_ordered_finSum n f,
      ← m175_nof_finSum_eq_ordered_finSum n g]
  exact m175_nof_finSum_sub n f g

private theorem p186e_mul_finSum {F : Type u} [OrderedField F] (n : Nat) (c : F) (f : Fin n → F) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  rw [← m175_nof_finSum_eq_ordered_finSum n f, ← m175_nof_finSum_eq_ordered_finSum]
  exact m175_nof_mul_finSum n c f

private theorem p186e_finSum_mul {F : Type u} [OrderedField F] (n : Nat) (f : Fin n → F) (c : F) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  calc finSum n f * c
    _ = c * finSum n f := mul_comm (finSum n f) c
    _ = finSum n (fun i => c * f i) := p186e_mul_finSum n c f
    _ = finSum n (fun i => f i * c) := p186e_finSum_congr (fun i => mul_comm c (f i))


/-! ### Theorem 186.21: Cost-Graded Open-Port Monoidal Functor & Bellman Principle of Optimality -/

/-- BOM-Cost-Annotated Open-Port Morphism `m → n` over `[OrderedField F]`, pairing an open
    relational multi-port network `port : m177_OpenPortRel F m n` with a non-negative physical
    BOM dollar cost `bomCost : F` (`0 ≤ bomCost`) and discrete COTS component count `partCount : Nat`. -/
structure m186e_CostOpenPort (F : Type u) [OrderedField F] (m n : Nat) : Type (u + 1) where
  port : m177_OpenPortRel F m n
  bomCost : F
  bomCost_nonneg : (0 : F) ≤ bomCost
  partCount : Nat

/-- Zero-cost, zero-component lossless multi-port wire identity `n → n`. -/
def m186e_costId {F : Type u} [OrderedField F] (n : Nat) : m186e_CostOpenPort F n n where
  port := (m177_OpenPortECat F).id n
  bomCost := 0
  bomCost_nonneg := le_refl 0
  partCount := 0

/-- Sequential cascade composition `M1 ∘ M2 : a → c` of cost-graded open-port networks,
    accumulating additive BOM costs (`cost1 + cost2`) and discrete component counts (`parts1 + parts2`). -/
def m186e_costComp {F : Type u} [OrderedField F] {a b c : Nat}
    (M1 : m186e_CostOpenPort F a b) (M2 : m186e_CostOpenPort F b c) :
    m186e_CostOpenPort F a c where
  port := (m177_OpenPortECat F).comp M1.port M2.port
  bomCost := M1.bomCost + M2.bomCost
  bomCost_nonneg := add_nonneg M1.bomCost_nonneg M2.bomCost_nonneg
  partCount := M1.partCount + M2.partCount

/-- Parallel monoidal tensor `MA ⊗ MB : (m1 + m2) → (n1 + n2)` of cost-graded open-port networks,
    accumulating additive BOM costs (`costA + costB`) and discrete component counts (`partsA + partsB`). -/
def m186e_costTensor {F : Type u} [OrderedField F] {m1 n1 m2 n2 : Nat}
    (MA : m186e_CostOpenPort F m1 n1) (MB : m186e_CostOpenPort F m2 n2) :
    m186e_CostOpenPort F (m1 + m2) (n1 + n2) where
  port := m177_tensorOpenPort MA.port MB.port
  bomCost := MA.bomCost + MB.bomCost
  bomCost_nonneg := add_nonneg MA.bomCost_nonneg MB.bomCost_nonneg
  partCount := MA.partCount + MB.partCount

/-- Cost-graded Setoid-enriched E-Category `CostOpenPort(F)` whose morphisms preserve
    exterior open-port relations together with exact BOM cost and part-count ledgers. -/
def m186e_CostOpenPortECat (F : Type u) [OrderedField F] : m177_ECategory.{0, u + 1} Nat where
  Hom := m186e_CostOpenPort F
  equiv := fun {_ _} M N =>
    (m177_OpenPortECat F).equiv M.port N.port ∧
    M.bomCost = N.bomCost ∧
    M.partCount = N.partCount
  id := m186e_costId
  comp := m186e_costComp
  equiv_refl := fun {_ _} M => ⟨(m177_OpenPortECat F).equiv_refl M.port, rfl, rfl⟩
  equiv_symm := fun {_ _} {_ _} ⟨hp, hc, hk⟩ =>
    ⟨(m177_OpenPortECat F).equiv_symm hp, hc.symm, hk.symm⟩
  equiv_trans := fun {_ _} {_ _ _} ⟨hp1, hc1, hk1⟩ ⟨hp2, hc2, hk2⟩ =>
    ⟨(m177_OpenPortECat F).equiv_trans hp1 hp2, hc1.trans hc2, hk1.trans hk2⟩
  comp_congr := fun {_ _ _} {_ _ _ _} ⟨hp1, hc1, hk1⟩ ⟨hp2, hc2, hk2⟩ =>
    ⟨(m177_OpenPortECat F).comp_congr hp1 hp2,
     by show _ + _ = _ + _; rw [hc1, hc2],
     by show _ + _ = _ + _; rw [hk1, hk2]⟩
  id_comp := fun {_ _} M =>
    ⟨(m177_OpenPortECat F).id_comp M.port, zero_add M.bomCost, Nat.zero_add M.partCount⟩
  comp_id := fun {_ _} M =>
    ⟨(m177_OpenPortECat F).comp_id M.port, add_zero M.bomCost, Nat.add_zero M.partCount⟩
  assoc := fun {_ _ _ _} M1 M2 M3 =>
    ⟨(m177_OpenPortECat F).assoc M1.port M2.port M3.port,
     add_assoc M1.bomCost M2.bomCost M3.bomCost,
     Nat.add_assoc M1.partCount M2.partCount M3.partCount⟩

/-- Forgetful projection E-Functor `Π_port : CostOpenPort(F) ⥤ OpenPort(F)` forgetting BOM cost
    and discrete component counts while strictly preserving open-port semantics. -/
def m186e_forgetCostFunctor (F : Type u) [OrderedField F] :
    m177_EFunctor (m186e_CostOpenPortECat F) (m177_OpenPortECat F) where
  obj := fun n => n
  map := fun M => M.port
  map_congr := fun h => h.1
  map_id := fun n => (m177_OpenPortECat F).equiv_refl ((m177_OpenPortECat F).id n)
  map_comp := fun M1 M2 =>
    (m177_OpenPortECat F).equiv_refl ((m177_OpenPortECat F).comp M1.port M2.port)

/-- Global BOM-cost optimality predicate for `M : m186e_CostOpenPort F m n` inside the semantic
    equivalence class `[R]_≈` of a target behavioral open-port specification `R : m177_OpenPortRel F m n`. -/
def m186e_isCostOptimalInClass {F : Type u} [OrderedField F] {m n : Nat}
    (R : m177_OpenPortRel F m n) (M : m186e_CostOpenPort F m n) : Prop :=
  (m177_OpenPortECat F).equiv M.port R ∧
  ∀ M' : m186e_CostOpenPort F m n,
    (m177_OpenPortECat F).equiv M'.port R → M.bomCost ≤ M'.bomCost

private theorem p186e_tensorOpenPort_congr {K : Type u} {m1 n1 m2 n2 : Nat}
    {R1 S1 : m177_OpenPortRel K m1 n1} {R2 S2 : m177_OpenPortRel K m2 n2}
    (h1 : (m177_OpenPortECat K).equiv R1 S1)
    (h2 : (m177_OpenPortECat K).equiv R2 S2) :
    (m177_OpenPortECat K).equiv (m177_tensorOpenPort R1 R2) (m177_tensorOpenPort S1 S2) := by
  intro vIn iIn vOut iOut
  constructor
  · intro ⟨vIn1, iIn1, vIn2, iIn2, vOut1, iOut1, vOut2, iOut2, hvI, hiI, hvO, hiO, hr1, hr2⟩
    exact ⟨vIn1, iIn1, vIn2, iIn2, vOut1, iOut1, vOut2, iOut2, hvI, hiI, hvO, hiO,
           (h1 vIn1 iIn1 vOut1 iOut1).mp hr1, (h2 vIn2 iIn2 vOut2 iOut2).mp hr2⟩
  · intro ⟨vIn1, iIn1, vIn2, iIn2, vOut1, iOut1, vOut2, iOut2, hvI, hiI, hvO, hiO, hs1, hs2⟩
    exact ⟨vIn1, iIn1, vIn2, iIn2, vOut1, iOut1, vOut2, iOut2, hvI, hiI, hvO, hiO,
           (h1 vIn1 iIn1 vOut1 iOut1).mpr hs1, (h2 vIn2 iIn2 vOut2 iOut2).mpr hs2⟩

/-- **Theorem 186.21 (`m186_cost_graded_open_port_monoidal_functor_and_bellman_optimality`)**:
    **Cost-Graded Open-Port Monoidal Functoriality & Bellman Principle of Categorical Cost Optimality**:
    1. **Non-Negativity Closure & Exact Associativity of Cost/Part Ledgers**: Sequential cascade
       `m186e_costComp` and parallel monoidal tensor `m186e_costTensor` preserve `0 ≤ bomCost`
       and satisfy strict associativity and unit laws on `bomCost` and `partCount`.
    2. **Strict Monoidal Forgetful Functoriality**: `m186e_forgetCostFunctor F` is an E-Functor
       `CostOpenPort(F) ⥤ OpenPort(F)` strictly commuting with identity buses, sequential cascades,
       and parallel monoidal tensoring.
    3. **Bellman Principle of Categorical Cost Optimality**: If `M1` is globally cost-minimal in
       `[R1]_≈` and `M2` is globally cost-minimal in `[R2]_≈`, then `M1 ∘ M2` realizes `[R1 ∘ R2]_≈`
       and dominates EVERY factored realization `M1' ∘ M2'` (`cost(M1 ∘ M2) ≤ cost(M1' ∘ M2')`),
       and likewise `MA ⊗ MB` realizes `[RA ⊗ RB]_≈` and dominates EVERY parallel factored
       realization `MA' ⊗ MB'` (`cost(MA ⊗ MB) ≤ cost(MA' ⊗ MB')`)! -/
theorem m186_cost_graded_open_port_monoidal_functor_and_bellman_optimality
    {F : Type u} [OrderedField F] :
    (∀ {a b c : Nat} (M1 : m186e_CostOpenPort F a b) (M2 : m186e_CostOpenPort F b c),
      (0 : F) ≤ (m186e_costComp M1 M2).bomCost ∧
      (m186e_costComp M1 M2).bomCost = M1.bomCost + M2.bomCost ∧
      (m186e_costComp M1 M2).partCount = M1.partCount + M2.partCount) ∧
    (∀ {m1 n1 m2 n2 : Nat} (MA : m186e_CostOpenPort F m1 n1) (MB : m186e_CostOpenPort F m2 n2),
      (0 : F) ≤ (m186e_costTensor MA MB).bomCost ∧
      (m186e_costTensor MA MB).bomCost = MA.bomCost + MB.bomCost ∧
      (m186e_costTensor MA MB).partCount = MA.partCount + MB.partCount) ∧
    (∀ {a b c d : Nat} (M1 : m186e_CostOpenPort F a b)
       (M2 : m186e_CostOpenPort F b c) (M3 : m186e_CostOpenPort F c d),
      (m186e_costComp (m186e_costComp M1 M2) M3).bomCost =
        (m186e_costComp M1 (m186e_costComp M2 M3)).bomCost ∧
      (m186e_costComp (m186e_costComp M1 M2) M3).partCount =
        (m186e_costComp M1 (m186e_costComp M2 M3)).partCount) ∧
    (∀ {m1 n1 m2 n2 m3 n3 : Nat}
       (MA : m186e_CostOpenPort F m1 n1)
       (MB : m186e_CostOpenPort F m2 n2)
       (MC : m186e_CostOpenPort F m3 n3),
      (m186e_costTensor (m186e_costTensor MA MB) MC).bomCost =
        (m186e_costTensor MA (m186e_costTensor MB MC)).bomCost ∧
      (m186e_costTensor (m186e_costTensor MA MB) MC).partCount =
        (m186e_costTensor MA (m186e_costTensor MB MC)).partCount) ∧
    (∀ {a b c : Nat} (M1 : m186e_CostOpenPort F a b) (M2 : m186e_CostOpenPort F b c),
      (m177_OpenPortECat F).equiv
        ((m186e_forgetCostFunctor F).map (m186e_costComp M1 M2))
        ((m177_OpenPortECat F).comp
          ((m186e_forgetCostFunctor F).map M1)
          ((m186e_forgetCostFunctor F).map M2))) ∧
    (∀ {m1 n1 m2 n2 : Nat} (MA : m186e_CostOpenPort F m1 n1) (MB : m186e_CostOpenPort F m2 n2),
      (m186e_forgetCostFunctor F).map (m186e_costTensor MA MB) =
        m177_tensorOpenPort ((m186e_forgetCostFunctor F).map MA)
                            ((m186e_forgetCostFunctor F).map MB)) ∧
    (∀ {a b c : Nat} {R1 : m177_OpenPortRel F a b} {R2 : m177_OpenPortRel F b c}
       {M1 M1' : m186e_CostOpenPort F a b} {M2 M2' : m186e_CostOpenPort F b c},
      m186e_isCostOptimalInClass R1 M1 →
      m186e_isCostOptimalInClass R2 M2 →
      (m177_OpenPortECat F).equiv M1'.port R1 →
      (m177_OpenPortECat F).equiv M2'.port R2 →
      (m177_OpenPortECat F).equiv
        (m186e_costComp M1 M2).port ((m177_OpenPortECat F).comp R1 R2) ∧
      (m186e_costComp M1 M2).bomCost ≤ (m186e_costComp M1' M2').bomCost) ∧
    (∀ {m1 n1 m2 n2 : Nat} {RA : m177_OpenPortRel F m1 n1} {RB : m177_OpenPortRel F m2 n2}
       {MA MA' : m186e_CostOpenPort F m1 n1} {MB MB' : m186e_CostOpenPort F m2 n2},
      m186e_isCostOptimalInClass RA MA →
      m186e_isCostOptimalInClass RB MB →
      (m177_OpenPortECat F).equiv MA'.port RA →
      (m177_OpenPortECat F).equiv MB'.port RB →
      (m177_OpenPortECat F).equiv
        (m186e_costTensor MA MB).port (m177_tensorOpenPort RA RB) ∧
      (m186e_costTensor MA MB).bomCost ≤ (m186e_costTensor MA' MB').bomCost) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c M1 M2
    exact ⟨(m186e_costComp M1 M2).bomCost_nonneg, rfl, rfl⟩
  · intro m1 n1 m2 n2 MA MB
    exact ⟨(m186e_costTensor MA MB).bomCost_nonneg, rfl, rfl⟩
  · intro a b c d M1 M2 M3
    exact ⟨add_assoc M1.bomCost M2.bomCost M3.bomCost,
           Nat.add_assoc M1.partCount M2.partCount M3.partCount⟩
  · intro m1 n1 m2 n2 m3 n3 MA MB MC
    exact ⟨add_assoc MA.bomCost MB.bomCost MC.bomCost,
           Nat.add_assoc MA.partCount MB.partCount MC.partCount⟩
  · intro a b c M1 M2
    exact (m186e_forgetCostFunctor F).map_comp M1 M2
  · intro m1 n1 m2 n2 _ _
    rfl
  · intro a b c R1 R2 M1 M1' M2 M2' hOpt1 hOpt2 hEq1' hEq2'
    exact ⟨(m177_OpenPortECat F).comp_congr hOpt1.1 hOpt2.1,
           p186e_add_le_add (hOpt1.2 M1' hEq1') (hOpt2.2 M2' hEq2')⟩
  · intro m1 n1 m2 n2 RA RB MA MA' MB MB' hOptA hOptB hEqA' hEqB'
    exact ⟨p186e_tensorOpenPort_congr hOptA.1 hOptB.1,
           p186e_add_le_add (hOptA.2 MA' hEqA') (hOptB.2 MB' hEqB')⟩


/-! ### Theorem 186.22: Tropical `(min, +)` BOM Cost Semiring & One-Pass Shortest-Path Synthesis Algebra -/

/-- Constructive Tropical `(min, +)` BOM Cost Semiring carrier over `F`:
    - `InfCost` (`+∞`): infeasible or disconnected open-port architecture (`⊕`-identity, `⊙`-absorber),
    - `FinCost c`: realizable stock network with finite BOM cost `c : F`. -/
inductive m186e_Tropical (F : Type u) : Type u where
  | InfCost : m186e_Tropical F
  | FinCost (c : F) : m186e_Tropical F

private def p186e_fMin {F : Type u} [OrderedField F] [DecidableRel (LE.le : F → F → Prop)]
    (a b : F) : F :=
  if a ≤ b then a else b

private theorem p186e_not_le_imp_gt {F : Type u} [OrderedField F] {a b : F}
    (h : ¬ (a ≤ b)) : b < a := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt => exact False.elim (h (le_of_lt hlt))
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq] at h
      exact False.elim (h (le_refl b))
    | inr hgt => exact hgt

private theorem p186e_fMin_le_left {F : Type u} [OrderedField F]
    [DecidableRel (LE.le : F → F → Prop)] (a b : F) :
    p186e_fMin a b ≤ a := by
  unfold p186e_fMin
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue hab =>
    rw [if_pos hab]
    exact le_refl a
  | isFalse hnab =>
    rw [if_neg hnab]
    exact le_of_lt (p186e_not_le_imp_gt hnab)

private theorem p186e_fMin_le_right {F : Type u} [OrderedField F]
    [DecidableRel (LE.le : F → F → Prop)] (a b : F) :
    p186e_fMin a b ≤ b := by
  unfold p186e_fMin
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue hab =>
    rw [if_pos hab]
    exact hab
  | isFalse hnab =>
    rw [if_neg hnab]
    exact le_refl b

private theorem p186e_le_fMin {F : Type u} [OrderedField F]
    [DecidableRel (LE.le : F → F → Prop)] {x a b : F}
    (ha : x ≤ a) (hb : x ≤ b) : x ≤ p186e_fMin a b := by
  unfold p186e_fMin
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue hab =>
    rw [if_pos hab]
    exact ha
  | isFalse hnab =>
    rw [if_neg hnab]
    exact hb

private theorem p186e_fMin_self {F : Type u} [OrderedField F]
    [DecidableRel (LE.le : F → F → Prop)] (a : F) :
    p186e_fMin a a = a :=
  p186e_le_antisymm (p186e_fMin_le_left a a) (p186e_le_fMin (le_refl a) (le_refl a))

private theorem p186e_fMin_comm {F : Type u} [OrderedField F]
    [DecidableRel (LE.le : F → F → Prop)] (a b : F) :
    p186e_fMin a b = p186e_fMin b a :=
  p186e_le_antisymm
    (p186e_le_fMin (p186e_fMin_le_right a b) (p186e_fMin_le_left a b))
    (p186e_le_fMin (p186e_fMin_le_right b a) (p186e_fMin_le_left b a))

private theorem p186e_fMin_assoc {F : Type u} [OrderedField F]
    [DecidableRel (LE.le : F → F → Prop)] (a b c : F) :
    p186e_fMin (p186e_fMin a b) c = p186e_fMin a (p186e_fMin b c) := by
  have h_ab_a : p186e_fMin (p186e_fMin a b) c ≤ a :=
    p186e_le_trans (p186e_fMin_le_left (p186e_fMin a b) c) (p186e_fMin_le_left a b)
  have h_ab_b : p186e_fMin (p186e_fMin a b) c ≤ b :=
    p186e_le_trans (p186e_fMin_le_left (p186e_fMin a b) c) (p186e_fMin_le_right a b)
  have h_ab_c : p186e_fMin (p186e_fMin a b) c ≤ c :=
    p186e_fMin_le_right (p186e_fMin a b) c
  have h_bc_a : p186e_fMin a (p186e_fMin b c) ≤ a :=
    p186e_fMin_le_left a (p186e_fMin b c)
  have h_bc_b : p186e_fMin a (p186e_fMin b c) ≤ b :=
    p186e_le_trans (p186e_fMin_le_right a (p186e_fMin b c)) (p186e_fMin_le_left b c)
  have h_bc_c : p186e_fMin a (p186e_fMin b c) ≤ c :=
    p186e_le_trans (p186e_fMin_le_right a (p186e_fMin b c)) (p186e_fMin_le_right b c)
  exact p186e_le_antisymm
    (p186e_le_fMin h_ab_a (p186e_le_fMin h_ab_b h_ab_c))
    (p186e_le_fMin (p186e_le_fMin h_bc_a h_bc_b) h_bc_c)

private theorem p186e_add_fMin_left {F : Type u} [OrderedField F]
    [DecidableRel (LE.le : F → F → Prop)] (a b c : F) :
    a + p186e_fMin b c = p186e_fMin (a + b) (a + c) := by
  unfold p186e_fMin
  cases (inferInstance : Decidable (b ≤ c)) with
  | isTrue hbc =>
    have habc : a + b ≤ a + c := p186e_add_le_add_left hbc a
    rw [if_pos hbc, if_pos habc]
  | isFalse hnbc =>
    have hcb : c < b := p186e_not_le_imp_gt hnbc
    have hacab : a + c < a + b := OrderedField.add_lt_add_left hcb a
    have hnabc : ¬ (a + b ≤ a + c) :=
      fun hle => OrderedField.lt_irrefl (a + b) (p186e_lt_of_le_of_lt hle hacab)
    rw [if_neg hnbc, if_neg hnabc]

/-- Tropical pareto-selection (`⊕ = min`) choosing the minimum-cost COTS realization. -/
def m186e_tropMin {F : Type u} [OrderedField F] [DecidableRel (LE.le : F → F → Prop)] :
    m186e_Tropical F → m186e_Tropical F → m186e_Tropical F
  | .InfCost, y => y
  | .FinCost a, .InfCost => .FinCost a
  | .FinCost a, .FinCost b => .FinCost (p186e_fMin a b)

/-- Tropical cascade/tensor cost accumulation (`⊙ = +`) with `InfCost` infeasibility absorption. -/
def m186e_tropAdd {F : Type u} [OrderedField F] :
    m186e_Tropical F → m186e_Tropical F → m186e_Tropical F
  | .InfCost, _ => .InfCost
  | .FinCost _, .InfCost => .InfCost
  | .FinCost a, .FinCost b => .FinCost (a + b)

/-- **Theorem 186.22 (`m186_tropical_min_plus_semiring_shortest_path_synthesis_algebra`)**:
    **Constructive Tropical `(min, +)` Idempotent Semiring for One-Pass Stock Circuit Synthesis**:
    Over `[OrderedField F]` with decidable `≤` (using constructive `OrderedField.lt_trichotomy`
    and zero non-constructive choice):
    (a) `(m186e_Tropical F, m186e_tropMin, InfCost)` is an idempotent commutative monoid,
    (b) `(m186e_Tropical F, m186e_tropAdd, FinCost 0)` is a commutative monoid with `InfCost` absorption,
    (c) `m186e_tropAdd` distributes strictly from both left and right over `m186e_tropMin`, reducing
        multi-stage `2 × 2` candidate stock architecture selection `(a1 ⊕ a2) ⊙ (b1 ⊕ b2)` to
        one-pass dynamic programming without iterative backtracking! -/
theorem m186_tropical_min_plus_semiring_shortest_path_synthesis_algebra
    {F : Type u} [OrderedField F] [DecidableRel (LE.le : F → F → Prop)] :
    (∀ a b : m186e_Tropical F, m186e_tropMin a b = m186e_tropMin b a) ∧
    (∀ a b c : m186e_Tropical F,
      m186e_tropMin (m186e_tropMin a b) c = m186e_tropMin a (m186e_tropMin b c)) ∧
    (∀ a : m186e_Tropical F,
      m186e_tropMin .InfCost a = a ∧ m186e_tropMin a .InfCost = a ∧ m186e_tropMin a a = a) ∧
    (∀ a b : m186e_Tropical F, m186e_tropAdd a b = m186e_tropAdd b a) ∧
    (∀ a b c : m186e_Tropical F,
      m186e_tropAdd (m186e_tropAdd a b) c = m186e_tropAdd a (m186e_tropAdd b c)) ∧
    (∀ a : m186e_Tropical F,
      m186e_tropAdd (.FinCost 0) a = a ∧
      m186e_tropAdd a (.FinCost 0) = a ∧
      m186e_tropAdd .InfCost a = .InfCost ∧
      m186e_tropAdd a .InfCost = .InfCost) ∧
    (∀ a b c : m186e_Tropical F,
      m186e_tropAdd a (m186e_tropMin b c) =
        m186e_tropMin (m186e_tropAdd a b) (m186e_tropAdd a c) ∧
      m186e_tropAdd (m186e_tropMin a b) c =
        m186e_tropMin (m186e_tropAdd a c) (m186e_tropAdd b c)) ∧
    (∀ a1 a2 b1 b2 : m186e_Tropical F,
      m186e_tropAdd (m186e_tropMin a1 a2) (m186e_tropMin b1 b2) =
        m186e_tropMin
          (m186e_tropMin (m186e_tropAdd a1 b1) (m186e_tropAdd a1 b2))
          (m186e_tropMin (m186e_tropAdd a2 b1) (m186e_tropAdd a2 b2))) := by
  have h_min_comm : ∀ a b : m186e_Tropical F, m186e_tropMin a b = m186e_tropMin b a := by
    intro a b
    cases a with
    | InfCost =>
      cases b with
      | InfCost => rfl
      | FinCost _ => rfl
    | FinCost x =>
      cases b with
      | InfCost => rfl
      | FinCost y => exact congrArg m186e_Tropical.FinCost (p186e_fMin_comm x y)
  have h_min_assoc : ∀ a b c : m186e_Tropical F,
      m186e_tropMin (m186e_tropMin a b) c = m186e_tropMin a (m186e_tropMin b c) := by
    intro a b c
    cases a with
    | InfCost => rfl
    | FinCost x =>
      cases b with
      | InfCost => rfl
      | FinCost y =>
        cases c with
        | InfCost => rfl
        | FinCost z => exact congrArg m186e_Tropical.FinCost (p186e_fMin_assoc x y z)
  have h_min_id_idem : ∀ a : m186e_Tropical F,
      m186e_tropMin .InfCost a = a ∧ m186e_tropMin a .InfCost = a ∧ m186e_tropMin a a = a := by
    intro a
    cases a with
    | InfCost => exact ⟨rfl, rfl, rfl⟩
    | FinCost x => exact ⟨rfl, rfl, congrArg m186e_Tropical.FinCost (p186e_fMin_self x)⟩
  have h_add_comm : ∀ a b : m186e_Tropical F, m186e_tropAdd a b = m186e_tropAdd b a := by
    intro a b
    cases a with
    | InfCost =>
      cases b with
      | InfCost => rfl
      | FinCost _ => rfl
    | FinCost x =>
      cases b with
      | InfCost => rfl
      | FinCost y => exact congrArg m186e_Tropical.FinCost (add_comm x y)
  have h_add_assoc : ∀ a b c : m186e_Tropical F,
      m186e_tropAdd (m186e_tropAdd a b) c = m186e_tropAdd a (m186e_tropAdd b c) := by
    intro a b c
    cases a with
    | InfCost => rfl
    | FinCost x =>
      cases b with
      | InfCost => rfl
      | FinCost y =>
        cases c with
        | InfCost => rfl
        | FinCost z => exact congrArg m186e_Tropical.FinCost (add_assoc x y z)
  have h_add_unit_abs : ∀ a : m186e_Tropical F,
      m186e_tropAdd (.FinCost 0) a = a ∧
      m186e_tropAdd a (.FinCost 0) = a ∧
      m186e_tropAdd .InfCost a = .InfCost ∧
      m186e_tropAdd a .InfCost = .InfCost := by
    intro a
    cases a with
    | InfCost => exact ⟨rfl, rfl, rfl, rfl⟩
    | FinCost x =>
      exact ⟨congrArg m186e_Tropical.FinCost (zero_add x),
             congrArg m186e_Tropical.FinCost (add_zero x),
             rfl, rfl⟩
  have h_left_dist : ∀ a b c : m186e_Tropical F,
      m186e_tropAdd a (m186e_tropMin b c) =
        m186e_tropMin (m186e_tropAdd a b) (m186e_tropAdd a c) := by
    intro a b c
    cases a with
    | InfCost => rfl
    | FinCost x =>
      cases b with
      | InfCost =>
        cases c with
        | InfCost => rfl
        | FinCost _ => rfl
      | FinCost y =>
        cases c with
        | InfCost => rfl
        | FinCost z => exact congrArg m186e_Tropical.FinCost (p186e_add_fMin_left x y z)
  have h_right_dist : ∀ a b c : m186e_Tropical F,
      m186e_tropAdd (m186e_tropMin a b) c =
        m186e_tropMin (m186e_tropAdd a c) (m186e_tropAdd b c) := by
    intro a b c
    rw [h_add_comm (m186e_tropMin a b) c, h_left_dist c a b, h_add_comm c a, h_add_comm c b]
  refine ⟨h_min_comm, h_min_assoc, h_min_id_idem, h_add_comm, h_add_assoc, h_add_unit_abs,
          fun a b c => ⟨h_left_dist a b c, h_right_dist a b c⟩, ?_⟩
  intro a1 a2 b1 b2
  rw [h_right_dist a1 a2 (m186e_tropMin b1 b2),
      h_left_dist a1 b1 b2,
      h_left_dist a2 b1 b2]


/-! ### Theorem 186.23: Kron Clique-to-Star `N(N-1)/2 → N` Quadratic-to-Linear BOM Cost Compression -/

/-- Total boundary pin conductance `G_sum = ∑_{a < N} g_a` of an `N`-terminal Star (`Y`) network. -/
def m186e_starSumG {F : Type u} [OrderedField F] (N : Nat) (g : Fin N → F) : F :=
  finSum N g

/-- Eliminated interior Star hub node potential `v_hub = (∑_{a < N} g_a v_a) / G_sum`. -/
def m186e_starHubPotential {F : Type u} [OrderedField F] (N : Nat) (g v : Fin N → F) : F :=
  (finSum N (fun a => g a * v a)) / m186e_starSumG N g

/-- Exterior terminal injection current `i_star(a) = g_a (v_a - v_hub)` of the `N`-resistor Star network. -/
def m186e_starCurrent {F : Type u} [OrderedField F] (N : Nat) (g v : Fin N → F) (a : Fin N) : F :=
  g a * (v a - m186e_starHubPotential N g v)

/-- Kron Schur-eliminated all-pairs `Δ`-Clique edge conductance `G_{ab} = (g_a g_b) / G_sum`. -/
def m186e_kronCliqueConductance {F : Type u} [OrderedField F]
    (N : Nat) (g : Fin N → F) (a b : Fin N) : F :=
  (g a * g b) / m186e_starSumG N g

/-- Exterior terminal injection current `i_clique(a) = ∑_{b < N} G_{ab} (v_a - v_b)` of the full Clique mesh. -/
def m186e_cliqueCurrent {F : Type u} [OrderedField F]
    (N : Nat) (g v : Fin N → F) (a : Fin N) : F :=
  finSum N (fun b => m186e_kronCliqueConductance N g a b * (v a - v b))

/-- Unreduced `N`-terminal all-pairs `Δ`-Clique stock resistor count `N(N - 1)/2`. -/
def m186e_cliquePartCount (N : Nat) : Nat :=
  N * (N - 1) / 2

/-- Kron-compressed `N`-terminal interior-hub Star (`Y`) stock resistor count `N`. -/
def m186e_starPartCount (N : Nat) : Nat :=
  N

/-- Canonical constructive embedding `Nat → F` into `[OrderedField F]`. -/
def m186e_natCast {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | k + 1 => m186e_natCast k + 1

/-- Total component BOM cost `k * c_unit` for `k : Nat` stock resistors at unit cost `c_unit : F`. -/
def m186e_partBomCost {F : Type u} [OrderedField F] (k : Nat) (c_unit : F) : F :=
  m186e_natCast k * c_unit

private theorem p186e_sq_sub_decomp {F : Type u} [OrderedField F] (x y : F) :
    sq (x - y) = (sq x - x * y) + (sq y - x * y) := by
  unfold sq
  have h_neg_sub : ∀ p q : F, -(p - q) = q - p := by
    intro p q
    calc -(p - q)
      _ = -(p + (-q)) := by rw [sub_eq_add_neg p q]
      _ = (-p) + (-(-q)) := neg_add p (-q)
      _ = (-p) + q := by rw [neg_neg q]
      _ = q + (-p) := add_comm (-p) q
      _ = q - p := (sub_eq_add_neg q p).symm
  calc (x - y) * (x - y)
    _ = (x - y) * x - (x - y) * y := mul_sub (x - y) x y
    _ = (x * x - y * x) - (x * y - y * y) := by rw [sub_mul x y x, sub_mul x y y]
    _ = (x * x - x * y) + (-(x * y - y * y)) := by
      rw [mul_comm y x, sub_eq_add_neg (x * x - x * y) (x * y - y * y)]
    _ = (x * x - x * y) + (y * y - x * y) := by rw [h_neg_sub (x * y) (y * y)]

private theorem p186e_dirichlet_pair_expand {F : Type u} [OrderedField F] (ga gb va vb : F) :
    ga * gb * sq (va - vb) =
      ((ga * sq va) * gb - (ga * va) * (gb * vb)) +
      (ga * (gb * sq vb) - (ga * va) * (gb * vb)) := by
  have h1 : (ga * gb) * sq va = (ga * sq va) * gb := by
    calc (ga * gb) * sq va
      _ = ga * (gb * sq va) := mul_assoc ga gb (sq va)
      _ = ga * (sq va * gb) := by rw [mul_comm gb (sq va)]
      _ = (ga * sq va) * gb := (mul_assoc ga (sq va) gb).symm
  have h2 : (ga * gb) * (va * vb) = (ga * va) * (gb * vb) :=
    NonOrderedField.mul_mul_mul_comm ga gb va vb
  have h3 : (ga * gb) * sq vb = ga * (gb * sq vb) :=
    mul_assoc ga gb (sq vb)
  calc ga * gb * sq (va - vb)
    _ = (ga * gb) * ((sq va - va * vb) + (sq vb - va * vb)) := by
      rw [p186e_sq_sub_decomp va vb]
    _ = (ga * gb) * (sq va - va * vb) + (ga * gb) * (sq vb - va * vb) :=
      mul_add (ga * gb) _ _
    _ = ((ga * gb) * sq va - (ga * gb) * (va * vb)) +
        ((ga * gb) * sq vb - (ga * gb) * (va * vb)) := by
      rw [mul_sub (ga * gb) (sq va) (va * vb), mul_sub (ga * gb) (sq vb) (va * vb)]
    _ = ((ga * sq va) * gb - (ga * va) * (gb * vb)) +
        (ga * (gb * sq vb) - (ga * va) * (gb * vb)) := by
      rw [h1, h2, h3]

private def p186e_tri : Nat → Nat
  | 0 => 0
  | k + 1 => p186e_tri k + k

private theorem p186e_two_le_add_two : ∀ m : Nat, 2 ≤ m + 2
  | 0 => Nat.le.refl
  | m + 1 => Nat.le.step (p186e_two_le_add_two m)

private theorem p186e_add_two_div_two (m : Nat) : (m + 2) / 2 = m / 2 + 1 := by
  have hpos : 0 < 2 := Nat.le.step Nat.le.refl
  have hle : 2 ≤ m + 2 := p186e_two_le_add_two m
  rw [Nat.div_eq (m + 2) 2, if_pos ⟨hpos, hle⟩]
  rfl

private theorem p186e_mul_two_div_two : ∀ k : Nat, (k * 2) / 2 = k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.succ_mul k 2, p186e_add_two_div_two (k * 2), p186e_mul_two_div_two k]

private theorem p186e_tri_mul_two : ∀ n : Nat, (n + 1) * n = p186e_tri (n + 1) * 2
  | 0 => rfl
  | n + 1 => by
    have h_lhs : (n + 2) * (n + 1) = ((n + 1) * n + (n + 1)) + (n + 1) :=
      Nat.succ_mul (n + 1) (n + 1)
    have h_rhs : p186e_tri (n + 2) * 2 = (p186e_tri (n + 1) * 2 + (n + 1)) + (n + 1) := by
      show (p186e_tri (n + 1) + (n + 1)) * 2 = (p186e_tri (n + 1) * 2 + (n + 1)) + (n + 1)
      have h_x2 : ∀ x : Nat, x * 2 = x + x := fun x => by
        show x * 1 + x = x + x
        have hx1 : x * 1 = x := by
          show x * 0 + x = x
          exact Nat.zero_add x
        rw [hx1]
      rw [h_x2 (p186e_tri (n + 1) + (n + 1)), h_x2 (p186e_tri (n + 1)),
          Nat.add_assoc (p186e_tri (n + 1)) (n + 1) (p186e_tri (n + 1) + (n + 1)),
          ← Nat.add_assoc (n + 1) (p186e_tri (n + 1)) (n + 1),
          Nat.add_comm (n + 1) (p186e_tri (n + 1)),
          Nat.add_assoc (p186e_tri (n + 1)) (n + 1) (n + 1),
          ← Nat.add_assoc (p186e_tri (n + 1)) (p186e_tri (n + 1)) ((n + 1) + (n + 1)),
          ← Nat.add_assoc (p186e_tri (n + 1) + p186e_tri (n + 1)) (n + 1) (n + 1)]
    rw [h_lhs, p186e_tri_mul_two n, h_rhs]

private theorem p186e_nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  @Nat.le.rec b (fun m _ => a ≤ m) h1 (fun {_} _ ih => Nat.le.step ih) c h2

private theorem p186e_nat_succ_le_succ {x y : Nat} (h : x ≤ y) : x + 1 ≤ y + 1 :=
  @Nat.le.rec x (fun m _ => x + 1 ≤ m + 1) Nat.le.refl (fun {_} _ ih => Nat.le.step ih) y h

private theorem p186e_nat_add_le_add_right {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => h
  | c + 1 => p186e_nat_succ_le_succ (p186e_nat_add_le_add_right h c)

private theorem p186e_nat_one_le_add_four : ∀ n : Nat, 1 ≤ n + 4
  | 0 => Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))
  | n + 1 => by
    show 1 ≤ (n + 4) + 1
    exact Nat.le.step (p186e_nat_one_le_add_four n)

private theorem p186e_star_lt_tri_add_four : ∀ n : Nat, n + 4 < p186e_tri (n + 4)
  | 0 => Nat.le.step Nat.le.refl
  | n + 1 => by
    show (n + 4) + 2 ≤ p186e_tri (n + 4) + (n + 4)
    have ih : (n + 4) + 1 ≤ p186e_tri (n + 4) := p186e_star_lt_tri_add_four n
    have h1 : ((n + 4) + 1) + 1 ≤ ((n + 4) + 1) + (n + 4) := by
      have h14 : 1 ≤ n + 4 := p186e_nat_one_le_add_four n
      have hcomm1 : ((n + 4) + 1) + 1 = 1 + ((n + 4) + 1) := Nat.add_comm _ 1
      have hcomm2 : ((n + 4) + 1) + (n + 4) = (n + 4) + ((n + 4) + 1) := Nat.add_comm _ (n + 4)
      rw [hcomm1, hcomm2]
      exact p186e_nat_add_le_add_right h14 ((n + 4) + 1)
    have h2 : ((n + 4) + 1) + (n + 4) ≤ p186e_tri (n + 4) + (n + 4) :=
      p186e_nat_add_le_add_right ih (n + 4)
    exact p186e_nat_le_trans h1 h2

private theorem p186e_two_mul_lt_clique_numer (n : Nat) :
    2 * (n + 4) < (n + 4) * (n + 3) := by
  have hlt : (n + 4) + 1 ≤ p186e_tri (n + 4) := p186e_star_lt_tri_add_four n
  have h_double : ∀ {a b : Nat}, a ≤ b → a + a ≤ b + b := by
    intro a b hab
    have hL : a + a ≤ b + a := p186e_nat_add_le_add_right hab a
    have hR : b + a ≤ b + b := by
      rw [Nat.add_comm b a]
      exact p186e_nat_add_le_add_right hab b
    exact p186e_nat_le_trans hL hR
  have h2le : ((n + 4) + 1) + ((n + 4) + 1) ≤ p186e_tri (n + 4) + p186e_tri (n + 4) :=
    h_double hlt
  have h_2x : ∀ x : Nat, x * 2 = x + x := fun x => by
    show x * 1 + x = x + x
    have hx1 : x * 1 = x := Nat.zero_add x
    rw [hx1]
  have h_2mul : ∀ x : Nat, 2 * x = x + x := fun x => by
    rw [Nat.mul_comm 2 x]
    exact h_2x x
  have h_lhs_step : 2 * (n + 4) + 1 ≤ ((n + 4) + 1) + ((n + 4) + 1) := by
    rw [h_2mul (n + 4)]
    have heq : ((n + 4) + 1) + ((n + 4) + 1) = ((n + 4) + (n + 4) + 1) + 1 := by
      show ((n + 4) + 1 + (n + 4)) + 1 = ((n + 4) + (n + 4) + 1) + 1
      rw [Nat.add_assoc (n + 4) 1 (n + 4), Nat.add_comm 1 (n + 4),
          ← Nat.add_assoc (n + 4) (n + 4) 1]
    rw [heq]
    exact Nat.le.step Nat.le.refl
  have h_rhs_eq : p186e_tri (n + 4) + p186e_tri (n + 4) = (n + 4) * (n + 3) := by
    rw [← h_2x (p186e_tri (n + 4)), ← p186e_tri_mul_two (n + 3)]
  rw [← h_rhs_eq]
  exact p186e_nat_le_trans h_lhs_step h2le

private theorem p186e_natCast_add {F : Type u} [OrderedField F] :
    ∀ a b : Nat, (m186e_natCast (a + b) : F) = m186e_natCast a + m186e_natCast b
  | a, 0 => (add_zero (m186e_natCast a)).symm
  | a, b + 1 => by
    show m186e_natCast (a + b) + 1 = m186e_natCast a + (m186e_natCast b + 1)
    rw [p186e_natCast_add a b, add_assoc]

private theorem p186e_natCast_mul {F : Type u} [OrderedField F] :
    ∀ a b : Nat, (m186e_natCast (a * b) : F) = m186e_natCast a * m186e_natCast b
  | _, 0 => (mul_zero _).symm
  | a, b + 1 => by
    show m186e_natCast (a * b + a) = m186e_natCast a * (m186e_natCast b + 1)
    rw [p186e_natCast_add (a * b) a, p186e_natCast_mul a b, mul_add, mul_one]

private theorem p186e_natCast_lt_of_lt {F : Type u} [OrderedField F] {a b : Nat}
    (h : a < b) : (m186e_natCast a : F) < m186e_natCast b :=
  @Nat.le.rec (a + 1) (fun m _ => (m186e_natCast a : F) < m186e_natCast m)
    (by
      have h01 : (m186e_natCast a : F) + 0 < m186e_natCast a + 1 :=
        OrderedField.add_lt_add_left OrderedField.zero_lt_one (m186e_natCast a)
      rw [add_zero] at h01
      exact h01)
    (fun {m} _ ih =>
      have hstep : (m186e_natCast m : F) < m186e_natCast m + 1 := by
        have h01 : (m186e_natCast m : F) + 0 < m186e_natCast m + 1 :=
          OrderedField.add_lt_add_left OrderedField.zero_lt_one (m186e_natCast m)
        rw [add_zero] at h01
        exact h01
      OrderedField.lt_trans ih hstep)
    b h

/-- **Theorem 186.23 (`m186_kron_clique_to_star_quadratic_to_linear_bom_cost_compression`)**:
    **Kron Clique-to-Star `N(N-1)/2 → N` Exact Exterior Equivalence & Quadratic BOM Cost Compression**:
    (a) **100% Identical Exterior Boundary Behavior**: For ANY `N`-terminal Star (`Y`) stock network
        `g : Fin N → F` with `G_sum = finSum N g ≠ 0` and ANY boundary voltage vector `v : Fin N → F`,
        eliminating the interior hub `v_hub = (finSum N (fun a => g a * v a)) / G_sum` satisfies
        exact interior KCL `finSum N (fun a => g a * (v a - v_hub)) = 0` and produces the **exact same**
        exterior pin currents `i_star = i_clique` and total Dirichlet power dissipation
        `finSum N (fun a => v a * i_star a) = (1 / (2 * G_sum)) * finSum N (fun a => finSum N (fun b => g a * g b * sq (v a - v b)))`
        as the `N(N-1)/2`-resistor all-pairs `Δ`-Clique mesh `G_ab = (g a * g b) / G_sum`!
    (b) **Quadratic BOM Cost Savings**: At unit COTS resistor cost `c_unit > 0`:
        - `N = 6`: `15` Clique resistors vs. `6` Star resistors (`2.5×` = `5/2` BOM cost reduction),
        - `N = 10`: `45` Clique resistors vs. `10` Star resistors (`4.5×` = `9/2` BOM cost reduction),
        - General `N = n + 4` (`∀ n : Nat`): `2 * (n + 4) < (n + 4) * (n + 3)`, strict part-count
          compression `m186e_starPartCount (n + 4) < m186e_cliquePartCount (n + 4)`, strict BOM dollar
          savings `starCost < cliqueCost`, and exact `(N - 1)/2` BOM compression ratio! -/
theorem m186_kron_clique_to_star_quadratic_to_linear_bom_cost_compression
    {F : Type u} [OrderedField F] :
    (∀ (N : Nat) (g : Fin N → F),
      m186e_starSumG N g ≠ 0 →
      ∀ (v : Fin N → F),
        finSum N (fun a => g a * (v a - m186e_starHubPotential N g v)) = 0 ∧
        (∀ a : Fin N, m186e_starCurrent N g v a = m186e_cliqueCurrent N g v a) ∧
        finSum N (fun a => v a * m186e_starCurrent N g v a) =
          (1 / (2 * m186e_starSumG N g)) *
            finSum N (fun a => finSum N (fun b => g a * g b * sq (v a - v b)))) ∧
    (∀ (c_unit : F), (0 : F) < c_unit →
      m186e_cliquePartCount 6 = 15 ∧
      m186e_starPartCount 6 = 6 ∧
      2 * m186e_partBomCost (m186e_cliquePartCount 6) c_unit =
        m186e_natCast 5 * m186e_partBomCost (m186e_starPartCount 6) c_unit ∧
      m186e_cliquePartCount 10 = 45 ∧
      m186e_starPartCount 10 = 10 ∧
      2 * m186e_partBomCost (m186e_cliquePartCount 10) c_unit =
        m186e_natCast 9 * m186e_partBomCost (m186e_starPartCount 10) c_unit ∧
      (∀ n : Nat,
        2 * (n + 4) < (n + 4) * (n + 3) ∧
        m186e_starPartCount (n + 4) < m186e_cliquePartCount (n + 4) ∧
        m186e_partBomCost (m186e_starPartCount (n + 4)) c_unit <
          m186e_partBomCost (m186e_cliquePartCount (n + 4)) c_unit ∧
        2 * m186e_partBomCost (m186e_cliquePartCount (n + 4)) c_unit =
          m186e_natCast (n + 3) * m186e_partBomCost (m186e_starPartCount (n + 4)) c_unit)) := by
  refine ⟨?_, ?_⟩
  · intro N g hG v
    let G_sum := m186e_starSumG N g
    let S_gv := finSum N (fun a => g a * v a)
    let S_gv2 := finSum N (fun a => g a * sq (v a))
    let v_hub := m186e_starHubPotential N g v
    have h_vhub_mul : G_sum * v_hub = S_gv :=
      NonOrderedField.mul_div_cancel_left S_gv hG
    have h_kcl : finSum N (fun a => g a * (v a - v_hub)) = 0 := by
      calc finSum N (fun a => g a * (v a - v_hub))
        _ = finSum N (fun a => g a * v a - g a * v_hub) :=
          p186e_finSum_congr (fun a => mul_sub (g a) (v a) v_hub)
        _ = S_gv - finSum N (fun a => g a * v_hub) :=
          p186e_finSum_sub N (fun a => g a * v a) (fun a => g a * v_hub)
        _ = S_gv - G_sum * v_hub := by
          rw [← p186e_finSum_mul N g v_hub]
          rfl
        _ = S_gv - S_gv := by rw [h_vhub_mul]
        _ = 0 := sub_self S_gv
    have h_curr : ∀ a : Fin N, m186e_starCurrent N g v a = m186e_cliqueCurrent N g v a := by
      intro a
      apply NonOrderedField.eq_of_mul_left_cancel hG
      have h_lhs : G_sum * m186e_starCurrent N g v a = g a * (G_sum * v a - S_gv) := by
        unfold m186e_starCurrent
        calc G_sum * (g a * (v a - v_hub))
          _ = (G_sum * g a) * (v a - v_hub) := (mul_assoc G_sum (g a) _).symm
          _ = (g a * G_sum) * (v a - v_hub) := by rw [mul_comm G_sum (g a)]
          _ = g a * (G_sum * (v a - v_hub)) := mul_assoc (g a) G_sum _
          _ = g a * (G_sum * v a - G_sum * v_hub) := by rw [mul_sub G_sum (v a) v_hub]
          _ = g a * (G_sum * v a - S_gv) := by rw [h_vhub_mul]
      have h_rhs : G_sum * m186e_cliqueCurrent N g v a = g a * (G_sum * v a - S_gv) := by
        unfold m186e_cliqueCurrent m186e_kronCliqueConductance
        calc G_sum * finSum N (fun b => ((g a * g b) / G_sum) * (v a - v b))
          _ = finSum N (fun b => G_sum * (((g a * g b) / G_sum) * (v a - v b))) :=
            p186e_mul_finSum N G_sum _
          _ = finSum N (fun b => (g a * g b) * (v a - v b)) :=
            p186e_finSum_congr (fun b => by
              rw [← mul_assoc G_sum ((g a * g b) / G_sum) (v a - v b),
                  NonOrderedField.mul_div_cancel_left (g a * g b) hG])
          _ = finSum N (fun b => g a * (g b * v a - g b * v b)) :=
            p186e_finSum_congr (fun b => by
              rw [mul_assoc (g a) (g b) (v a - v b), mul_sub (g b) (v a) (v b)])
          _ = g a * finSum N (fun b => g b * v a - g b * v b) :=
            (p186e_mul_finSum N (g a) _).symm
          _ = g a * (finSum N (fun b => g b * v a) - S_gv) := by
            rw [p186e_finSum_sub N (fun b => g b * v a) (fun b => g b * v b)]
          _ = g a * (G_sum * v a - S_gv) := by
            rw [← p186e_finSum_mul N g (v a)]
            rfl
      exact h_lhs.trans h_rhs.symm
    have h_pow :
        finSum N (fun a => v a * m186e_starCurrent N g v a) =
          (1 / (2 * G_sum)) *
            finSum N (fun a => finSum N (fun b => g a * g b * sq (v a - v b))) := by
      have h2_ne : (2 : F) ≠ 0 := ne_of_gt p186e_two_pos
      have h2G_ne : 2 * G_sum ≠ 0 := NonOrderedField.mul_ne_zero h2_ne hG
      apply NonOrderedField.eq_of_mul_left_cancel h2G_ne
      have h_cancel_rhs :
          (2 * G_sum) *
            ((1 / (2 * G_sum)) *
              finSum N (fun a => finSum N (fun b => g a * g b * sq (v a - v b)))) =
          finSum N (fun a => finSum N (fun b => g a * g b * sq (v a - v b))) := by
        rw [← mul_assoc (2 * G_sum) (1 / (2 * G_sum)) _,
            NonOrderedField.mul_div_cancel_left 1 h2G_ne, one_mul]
      rw [h_cancel_rhs]
      have h_G_Pstar :
          G_sum * finSum N (fun a => v a * m186e_starCurrent N g v a) =
            G_sum * S_gv2 - sq S_gv := by
        have h_p_decomp :
            finSum N (fun a => v a * m186e_starCurrent N g v a) = S_gv2 - S_gv * v_hub := by
          calc finSum N (fun a => v a * m186e_starCurrent N g v a)
            _ = finSum N (fun a => g a * sq (v a) - (g a * v a) * v_hub) :=
              p186e_finSum_congr (fun a => by
                unfold m186e_starCurrent sq
                calc v a * (g a * (v a - v_hub))
                  _ = (v a * g a) * (v a - v_hub) := (mul_assoc (v a) (g a) _).symm
                  _ = (g a * v a) * (v a - v_hub) := by rw [mul_comm (v a) (g a)]
                  _ = (g a * v a) * v a - (g a * v a) * v_hub := mul_sub (g a * v a) (v a) v_hub
                  _ = g a * (v a * v a) - (g a * v a) * v_hub := by
                    rw [mul_assoc (g a) (v a) (v a)])
            _ = S_gv2 - finSum N (fun a => (g a * v a) * v_hub) :=
              p186e_finSum_sub N _ _
            _ = S_gv2 - S_gv * v_hub := by
              rw [← p186e_finSum_mul N (fun a => g a * v a) v_hub]
        rw [h_p_decomp, mul_sub G_sum S_gv2 (S_gv * v_hub)]
        have h_term2 : G_sum * (S_gv * v_hub) = sq S_gv := by
          unfold sq
          calc G_sum * (S_gv * v_hub)
            _ = (G_sum * S_gv) * v_hub := (mul_assoc G_sum S_gv v_hub).symm
            _ = (S_gv * G_sum) * v_hub := by rw [mul_comm G_sum S_gv]
            _ = S_gv * (G_sum * v_hub) := mul_assoc S_gv G_sum v_hub
            _ = S_gv * S_gv := by rw [h_vhub_mul]
        rw [h_term2]
      have h_D_eval :
          finSum N (fun a => finSum N (fun b => g a * g b * sq (v a - v b))) =
            (G_sum * S_gv2 - sq S_gv) + (G_sum * S_gv2 - sq S_gv) := by
        calc finSum N (fun a => finSum N (fun b => g a * g b * sq (v a - v b)))
          _ = finSum N (fun a =>
                finSum N (fun b =>
                  ((g a * sq (v a)) * g b - (g a * v a) * (g b * v b)) +
                  (g a * (g b * sq (v b)) - (g a * v a) * (g b * v b)))) :=
            p186e_finSum_congr (fun a =>
              p186e_finSum_congr (fun b =>
                p186e_dirichlet_pair_expand (g a) (g b) (v a) (v b)))
          _ = finSum N (fun a =>
                ((g a * sq (v a)) * G_sum - (g a * v a) * S_gv) +
                (g a * S_gv2 - (g a * v a) * S_gv)) :=
            p186e_finSum_congr (fun a => by
              rw [p186e_finSum_add N,
                  p186e_finSum_sub N,
                  p186e_finSum_sub N,
                  ← p186e_mul_finSum N (g a * sq (v a)) g,
                  ← p186e_mul_finSum N (g a * v a) (fun b => g b * v b),
                  ← p186e_mul_finSum N (g a) (fun b => g b * sq (v b))]
              rfl)
          _ = (S_gv2 * G_sum - S_gv * S_gv) + (G_sum * S_gv2 - S_gv * S_gv) := by
            rw [p186e_finSum_add N,
                p186e_finSum_sub N,
                p186e_finSum_sub N,
                ← p186e_finSum_mul N (fun a => g a * sq (v a)) G_sum,
                ← p186e_finSum_mul N (fun a => g a * v a) S_gv,
                ← p186e_finSum_mul N g S_gv2]
            rfl
          _ = (G_sum * S_gv2 - sq S_gv) + (G_sum * S_gv2 - sq S_gv) := by
            unfold sq
            rw [mul_comm S_gv2 G_sum]
      calc (2 * G_sum) * finSum N (fun a => v a * m186e_starCurrent N g v a)
        _ = 2 * (G_sum * finSum N (fun a => v a * m186e_starCurrent N g v a)) :=
          mul_assoc 2 G_sum _
        _ = 2 * (G_sum * S_gv2 - sq S_gv) := by rw [h_G_Pstar]
        _ = (G_sum * S_gv2 - sq S_gv) + (G_sum * S_gv2 - sq S_gv) := by
          show ((1 : F) + 1) * (G_sum * S_gv2 - sq S_gv) = _
          rw [add_mul 1 1 _, one_mul]
        _ = finSum N (fun a => finSum N (fun b => g a * g b * sq (v a - v b))) :=
          h_D_eval.symm
    exact ⟨h_kcl, h_curr, h_pow⟩
  · intro c_unit hc_pos
    have h_two_eq : m186e_natCast 2 = (2 : F) := by
      show ((0 : F) + 1) + 1 = 1 + 1
      rw [zero_add]
    have h_ratio_gen : ∀ n : Nat,
        2 * m186e_partBomCost (m186e_cliquePartCount (n + 4)) c_unit =
          m186e_natCast (n + 3) * m186e_partBomCost (m186e_starPartCount (n + 4)) c_unit := by
      intro n
      have h_clq_eq : m186e_cliquePartCount (n + 4) = p186e_tri (n + 4) := by
        unfold m186e_cliquePartCount
        show ((n + 4) * (n + 3)) / 2 = p186e_tri (n + 4)
        rw [p186e_tri_mul_two (n + 3), p186e_mul_two_div_two (p186e_tri (n + 4))]
      have h_nat_rel : 2 * m186e_cliquePartCount (n + 4) = (n + 3) * m186e_starPartCount (n + 4) := by
        unfold m186e_starPartCount
        rw [h_clq_eq, Nat.mul_comm 2 (p186e_tri (n + 4)),
            ← p186e_tri_mul_two (n + 3), Nat.mul_comm (n + 4) (n + 3)]
      unfold m186e_partBomCost
      calc 2 * (m186e_natCast (m186e_cliquePartCount (n + 4)) * c_unit)
        _ = (m186e_natCast 2 * m186e_natCast (m186e_cliquePartCount (n + 4))) * c_unit := by
          rw [h_two_eq, mul_assoc]
        _ = m186e_natCast (2 * m186e_cliquePartCount (n + 4)) * c_unit := by
          rw [← p186e_natCast_mul]
        _ = m186e_natCast ((n + 3) * m186e_starPartCount (n + 4)) * c_unit := by
          rw [h_nat_rel]
        _ = (m186e_natCast (n + 3) * m186e_natCast (m186e_starPartCount (n + 4))) * c_unit := by
          rw [p186e_natCast_mul]
        _ = m186e_natCast (n + 3) * (m186e_natCast (m186e_starPartCount (n + 4)) * c_unit) :=
          mul_assoc _ _ _
    refine ⟨rfl, rfl, h_ratio_gen 2, rfl, rfl, h_ratio_gen 6, ?_⟩
    intro n
    have h_clq_eq : m186e_cliquePartCount (n + 4) = p186e_tri (n + 4) := by
      unfold m186e_cliquePartCount
      show ((n + 4) * (n + 3)) / 2 = p186e_tri (n + 4)
      rw [p186e_tri_mul_two (n + 3), p186e_mul_two_div_two (p186e_tri (n + 4))]
    have h_parts_lt : m186e_starPartCount (n + 4) < m186e_cliquePartCount (n + 4) := by
      unfold m186e_starPartCount
      rw [h_clq_eq]
      exact p186e_star_lt_tri_add_four n
    have h_cost_lt :
        m186e_partBomCost (m186e_starPartCount (n + 4)) c_unit <
          m186e_partBomCost (m186e_cliquePartCount (n + 4)) c_unit := by
      unfold m186e_partBomCost
      exact p186e_mul_lt_mul_of_pos_right hc_pos (p186e_natCast_lt_of_lt h_parts_lt)
    exact ⟨p186e_two_mul_lt_clique_numer n, h_parts_lt, h_cost_lt, h_ratio_gen n⟩


/-! ### Theorem 186.24: Three-Terminal `Δ → Y` Closed-Form One-Shot Inversion & `3×` Total Resistance Reduction -/

/-- Closed-form Kennelly `Δ → Y` one-shot star branch `R1 = (R12 * R31) / (R12 + R23 + R31)`. -/
def m186e_deltaToWyeR1 {F : Type u} [OrderedField F] (R12 R23 R31 : F) : F :=
  (R12 * R31) / (R12 + R23 + R31)

/-- Closed-form Kennelly `Δ → Y` one-shot star branch `R2 = (R12 * R23) / (R12 + R23 + R31)`. -/
def m186e_deltaToWyeR2 {F : Type u} [OrderedField F] (R12 R23 R31 : F) : F :=
  (R12 * R23) / (R12 + R23 + R31)

/-- Closed-form Kennelly `Δ → Y` one-shot star branch `R3 = (R23 * R31) / (R12 + R23 + R31)`. -/
def m186e_deltaToWyeR3 {F : Type u} [OrderedField F] (R12 R23 R31 : F) : F :=
  (R23 * R31) / (R12 + R23 + R31)

private theorem p186e_nonneg_of_double_nonneg {F : Type u} [OrderedField F] {x : F}
    (h : (0 : F) ≤ x + x) : (0 : F) ≤ x := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hneg =>
    have h1 : x + x < x + 0 := OrderedField.add_lt_add_left hneg x
    rw [add_zero] at h1
    have h2 : x + x < 0 := OrderedField.lt_trans h1 hneg
    exact False.elim (OrderedField.lt_irrefl (0 : F) (p186e_lt_of_le_of_lt h h2))
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq]
      exact le_refl 0
    | inr hpos => exact le_of_lt hpos

private theorem p186e_three_var_sos_decomp {F : Type u} [OrderedField F] (a b c : F) :
    sq (a - b) + sq (b - c) + sq (c - a) =
      ((sq a + sq b + sq c) - (a * b + b * c + c * a)) +
      ((sq a + sq b + sq c) - (a * b + b * c + c * a)) := by
  have h_reord : sq b + sq c + sq a = sq a + sq b + sq c := by
    calc (sq b + sq c) + sq a
      _ = sq a + (sq b + sq c) := add_comm (sq b + sq c) (sq a)
      _ = (sq a + sq b) + sq c := (add_assoc (sq a) (sq b) (sq c)).symm
  calc sq (a - b) + sq (b - c) + sq (c - a)
    _ = (((sq a - a * b) + (sq b - a * b)) + ((sq b - b * c) + (sq c - b * c))) +
        ((sq c - c * a) + (sq a - c * a)) := by
      rw [p186e_sq_sub_decomp a b, p186e_sq_sub_decomp b c, p186e_sq_sub_decomp c a]
    _ = (((sq a - a * b) + (sq b - b * c)) + ((sq b - a * b) + (sq c - b * c))) +
        ((sq c - c * a) + (sq a - c * a)) := by
      rw [add_add_add_comm (sq a - a * b) (sq b - a * b) (sq b - b * c) (sq c - b * c)]
    _ = (((sq a - a * b) + (sq b - b * c)) + (sq c - c * a)) +
        (((sq b - a * b) + (sq c - b * c)) + (sq a - c * a)) :=
      add_add_add_comm _ _ _ _
    _ = ((sq a + sq b + sq c) - (a * b + b * c + c * a)) +
        ((sq b + sq c + sq a) - (a * b + b * c + c * a)) := by
      rw [sub_add_sub_comm (sq a) (a * b) (sq b) (b * c),
          sub_add_sub_comm (sq a + sq b) (a * b + b * c) (sq c) (c * a),
          sub_add_sub_comm (sq b) (a * b) (sq c) (b * c),
          sub_add_sub_comm (sq b + sq c) (a * b + b * c) (sq a) (c * a)]
    _ = ((sq a + sq b + sq c) - (a * b + b * c + c * a)) +
        ((sq a + sq b + sq c) - (a * b + b * c + c * a)) := by
      rw [h_reord]

private theorem p186e_sq_sum_three_expand {F : Type u} [OrderedField F] (a b c : F) :
    sq (a + b + c) =
      (sq a + sq b + sq c) + ((a * b + b * c + c * a) + (a * b + b * c + c * a)) := by
  have h_sq_add : ∀ x y : F, sq (x + y) = (sq x + sq y) + (x * y + x * y) := by
    intro x y
    unfold sq
    calc (x + y) * (x + y)
      _ = ((x * x + x * y) + y * x) + y * y :=
        NonOrderedField.bilinear_four_term_identity x y x y
      _ = (x * x + (x * y + x * y)) + y * y := by
        rw [mul_comm y x, add_assoc (x * x) (x * y) (x * y)]
      _ = x * x + ((x * y + x * y) + y * y) := add_assoc (x * x) _ (y * y)
      _ = x * x + (y * y + (x * y + x * y)) := by rw [add_comm (x * y + x * y) (y * y)]
      _ = (x * x + y * y) + (x * y + x * y) := (add_assoc (x * x) (y * y) _).symm
  have h_cross :
      (a * b + a * b) + ((a + b) * c + (a + b) * c) =
        (a * b + b * c + c * a) + (a * b + b * c + c * a) := by
    have h_abc : (a + b) * c = b * c + c * a := by
      rw [add_mul a b c, mul_comm a c, add_comm (c * a) (b * c)]
    rw [h_abc, add_add_add_comm (a * b) (a * b) (b * c + c * a) (b * c + c * a),
        ← add_assoc (a * b) (b * c) (c * a)]
  calc sq ((a + b) + c)
    _ = (sq (a + b) + sq c) + ((a + b) * c + (a + b) * c) := h_sq_add (a + b) c
    _ = (((sq a + sq b) + (a * b + a * b)) + sq c) + ((a + b) * c + (a + b) * c) := by
      rw [h_sq_add a b]
    _ = ((sq a + sq b + sq c) + (a * b + a * b)) + ((a + b) * c + (a + b) * c) := by
      rw [add_assoc (sq a + sq b) (a * b + a * b) (sq c),
          add_comm (a * b + a * b) (sq c),
          ← add_assoc (sq a + sq b) (sq c) (a * b + a * b)]
    _ = (sq a + sq b + sq c) + ((a * b + a * b) + ((a + b) * c + (a + b) * c)) :=
      add_assoc _ _ _
    _ = (sq a + sq b + sq c) + ((a * b + b * c + c * a) + (a * b + b * c + c * a)) := by
      rw [h_cross]

/-- **Theorem 186.24 (`m186_three_terminal_delta_to_wye_closed_form_oneshot_cost_neutral_inversion`)**:
    **Closed-Form One-Shot `Δ → Y` Kennelly Inversion & `3×` Total IC Resistor Area Reduction**:
    Over `[OrderedField F]`, for ANY positive 3-terminal `Δ` stock network `R12, R23, R31 > 0`,
    the closed-form `Y` star values
    `R1 = (R12 * R31) / (R12 + R23 + R31)`,
    `R2 = (R12 * R23) / (R12 + R23 + R31)`,
    `R3 = (R23 * R31) / (R12 + R23 + R31)` satisfy:
    (a) Strict physical positivity `R1 > 0, R2 > 0, R3 > 0`,
    (b) Exact open-circuit two-pin driving-point equivalence across all 3 terminal pairs plus
        exact one-shot `Y → Δ` algebraic inversion `(R1*R2 + R2*R3 + R3*R1) / R3 = R12` (and cyclic),
    (c) **Constructive `3×` Total Resistance Sum Reduction** (from
        `0 ≤ sq (R12 - R23) + sq (R23 - R31) + sq (R31 - R12)`):
        `3 * (R1 + R2 + R3) ≤ R12 + R23 + R31` and `R1 + R2 + R3 ≤ (R12 + R23 + R31) / 3`! -/
theorem m186_three_terminal_delta_to_wye_closed_form_oneshot_cost_neutral_inversion
    {F : Type u} [OrderedField F] (R12 R23 R31 : F)
    (h12 : (0 : F) < R12) (h23 : (0 : F) < R23) (h31 : (0 : F) < R31) :
    let R1 := m186e_deltaToWyeR1 R12 R23 R31
    let R2 := m186e_deltaToWyeR2 R12 R23 R31
    let R3 := m186e_deltaToWyeR3 R12 R23 R31
    ((0 : F) < R1 ∧ (0 : F) < R2 ∧ (0 : F) < R3) ∧
    (R1 + R2 = (R12 * (R23 + R31)) / (R12 + R23 + R31) ∧
     R2 + R3 = (R23 * (R12 + R31)) / (R12 + R23 + R31) ∧
     R3 + R1 = (R31 * (R12 + R23)) / (R12 + R23 + R31) ∧
     (R1 * R2 + R2 * R3 + R3 * R1) / R3 = R12 ∧
     (R1 * R2 + R2 * R3 + R3 * R1) / R1 = R23 ∧
     (R1 * R2 + R2 * R3 + R3 * R1) / R2 = R31) ∧
    ((0 : F) ≤ sq (R12 - R23) + sq (R23 - R31) + sq (R31 - R12) ∧
     3 * (R1 + R2 + R3) ≤ R12 + R23 + R31 ∧
     R1 + R2 + R3 ≤ (R12 + R23 + R31) / 3) := by
  intro R1 R2 R3
  let S := R12 + R23 + R31
  have hS_pos : (0 : F) < S := add_pos (add_pos h12 h23) h31
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  have hR1_pos : (0 : F) < R1 := p186e_div_pos (OrderedField.mul_pos h12 h31) hS_pos
  have hR2_pos : (0 : F) < R2 := p186e_div_pos (OrderedField.mul_pos h12 h23) hS_pos
  have hR3_pos : (0 : F) < R3 := p186e_div_pos (OrderedField.mul_pos h23 h31) hS_pos
  have h_dp12 : R1 + R2 = (R12 * (R23 + R31)) / S := by
    show (R12 * R31) / S + (R12 * R23) / S = (R12 * (R23 + R31)) / S
    rw [← p186e_add_div, add_comm (R12 * R31) (R12 * R23), ← mul_add R12 R23 R31]
  have h_dp23 : R2 + R3 = (R23 * (R12 + R31)) / S := by
    show (R12 * R23) / S + (R23 * R31) / S = (R23 * (R12 + R31)) / S
    rw [← p186e_add_div, mul_comm R12 R23, ← mul_add R23 R12 R31]
  have h_dp31 : R3 + R1 = (R31 * (R12 + R23)) / S := by
    show (R23 * R31) / S + (R12 * R31) / S = (R31 * (R12 + R23)) / S
    rw [← p186e_add_div, add_comm (R23 * R31) (R12 * R31),
        mul_comm R12 R31, mul_comm R23 R31, ← mul_add R31 R12 R23]
  have h_prod_sum : R1 * R2 + R2 * R3 + R3 * R1 = (R12 * R23 * R31) / S := by
    apply (NonOrderedField.eq_div_iff_mul_eq hS_ne).mpr
    apply NonOrderedField.eq_of_mul_left_cancel hS_ne
    have h_S_R1 : S * R1 = R12 * R31 := NonOrderedField.mul_div_cancel_left (R12 * R31) hS_ne
    have h_S_R2 : S * R2 = R12 * R23 := NonOrderedField.mul_div_cancel_left (R12 * R23) hS_ne
    have h_S_R3 : S * R3 = R23 * R31 := NonOrderedField.mul_div_cancel_left (R23 * R31) hS_ne
    have h_scale_pair : ∀ x y : F, S * (S * (x * y)) = (S * x) * (S * y) := by
      intro x y
      rw [← mul_assoc S S (x * y), NonOrderedField.mul_mul_mul_comm S S x y]
    calc S * (S * (R1 * R2 + R2 * R3 + R3 * R1))
      _ = S * (S * (R1 * R2) + S * (R2 * R3) + S * (R3 * R1)) := by
        rw [mul_add S (R1 * R2 + R2 * R3) (R3 * R1), mul_add S (R1 * R2) (R2 * R3)]
      _ = (S * R1) * (S * R2) + (S * R2) * (S * R3) + (S * R3) * (S * R1) := by
        rw [mul_add S (S * (R1 * R2) + S * (R2 * R3)) (S * (R3 * R1)),
            mul_add S (S * (R1 * R2)) (S * (R2 * R3)),
            h_scale_pair R1 R2, h_scale_pair R2 R3, h_scale_pair R3 R1]
      _ = (R12 * R31) * (R12 * R23) + (R12 * R23) * (R23 * R31) + (R23 * R31) * (R12 * R31) := by
        rw [h_S_R1, h_S_R2, h_S_R3]
      _ = R12 * ((R12 * R23) * R31) + R23 * ((R12 * R23) * R31) + R31 * ((R12 * R23) * R31) := by
        have ht1 : (R12 * R31) * (R12 * R23) = R12 * ((R12 * R23) * R31) := by
          rw [mul_comm (R12 * R31) (R12 * R23), ← mul_assoc (R12 * R23) R12 R31,
              mul_comm (R12 * R23) R12, mul_assoc R12 (R12 * R23) R31]
        have ht2 : (R12 * R23) * (R23 * R31) = R23 * ((R12 * R23) * R31) := by
          rw [← mul_assoc (R12 * R23) R23 R31, mul_comm (R12 * R23) R23,
              mul_assoc R23 (R12 * R23) R31]
        have ht3 : (R23 * R31) * (R12 * R31) = R31 * ((R12 * R23) * R31) := by
          calc (R23 * R31) * (R12 * R31)
            _ = (R23 * R12) * (R31 * R31) := NonOrderedField.mul_mul_mul_comm R23 R31 R12 R31
            _ = ((R12 * R23) * R31) * R31 := by
              rw [mul_comm R23 R12, ← mul_assoc (R12 * R23) R31 R31]
            _ = R31 * ((R12 * R23) * R31) := mul_comm _ R31
        rw [ht1, ht2, ht3]
      _ = S * (R12 * R23 * R31) := by
        rw [← add_mul R12 R23 ((R12 * R23) * R31), ← add_mul (R12 + R23) R31 ((R12 * R23) * R31)]
  have h_inv12 : (R1 * R2 + R2 * R3 + R3 * R1) / R3 = R12 := by
    apply Eq.symm
    apply (NonOrderedField.eq_div_iff_mul_eq (ne_of_gt hR3_pos)).mpr
    apply NonOrderedField.eq_of_mul_left_cancel hS_ne
    rw [h_prod_sum, NonOrderedField.mul_div_cancel_left _ hS_ne,
        ← mul_assoc S R3 R12]
    have hSR3 : S * R3 = R23 * R31 := NonOrderedField.mul_div_cancel_left (R23 * R31) hS_ne
    rw [hSR3]
    calc (R23 * R31) * R12
      _ = R12 * (R23 * R31) := mul_comm (R23 * R31) R12
      _ = (R12 * R23) * R31 := (mul_assoc R12 R23 R31).symm
  have h_inv23 : (R1 * R2 + R2 * R3 + R3 * R1) / R1 = R23 := by
    apply Eq.symm
    apply (NonOrderedField.eq_div_iff_mul_eq (ne_of_gt hR1_pos)).mpr
    apply NonOrderedField.eq_of_mul_left_cancel hS_ne
    rw [h_prod_sum, NonOrderedField.mul_div_cancel_left _ hS_ne,
        ← mul_assoc S R1 R23]
    have hSR1 : S * R1 = R12 * R31 := NonOrderedField.mul_div_cancel_left (R12 * R31) hS_ne
    rw [hSR1]
    calc (R12 * R31) * R23
      _ = R12 * (R31 * R23) := mul_assoc R12 R31 R23
      _ = R12 * (R23 * R31) := by rw [mul_comm R31 R23]
      _ = (R12 * R23) * R31 := (mul_assoc R12 R23 R31).symm
  have h_inv31 : (R1 * R2 + R2 * R3 + R3 * R1) / R2 = R31 := by
    apply Eq.symm
    apply (NonOrderedField.eq_div_iff_mul_eq (ne_of_gt hR2_pos)).mpr
    apply NonOrderedField.eq_of_mul_left_cancel hS_ne
    rw [h_prod_sum, NonOrderedField.mul_div_cancel_left _ hS_ne,
        ← mul_assoc S R2 R31]
    have hSR2 : S * R2 = R12 * R23 := NonOrderedField.mul_div_cancel_left (R12 * R23) hS_ne
    rw [hSR2]
  have h_sos_nonneg : (0 : F) ≤ sq (R12 - R23) + sq (R23 - R31) + sq (R31 - R12) :=
    add_nonneg (add_nonneg (sq_nonneg (R12 - R23)) (sq_nonneg (R23 - R31)))
               (sq_nonneg (R31 - R12))
  have h_three_bound : 3 * (R1 + R2 + R3) ≤ S := by
    let U := R12 * R23 + R23 * R31 + R31 * R12
    have h_double :
        (0 : F) ≤ ((sq R12 + sq R23 + sq R31) - U) + ((sq R12 + sq R23 + sq R31) - U) := by
      have h_eq := p186e_three_var_sos_decomp R12 R23 R31
      rw [← h_eq]
      exact h_sos_nonneg
    have h_U_le_sq : U ≤ sq R12 + sq R23 + sq R31 :=
      p186e_sub_nonneg_iff_le.mp (p186e_nonneg_of_double_nonneg h_double)
    have h_3U_le_S2 : 3 * U ≤ S * S := by
      have h_add2 : U + (U + U) ≤ (sq R12 + sq R23 + sq R31) + (U + U) :=
        p186e_add_le_add_right h_U_le_sq (U + U)
      have h_3U_eq : 3 * U = U + (U + U) := by
        show ((1 : F) + 1 + 1) * U = U + (U + U)
        rw [add_mul (1 + 1) 1 U, add_mul 1 1 U, one_mul, add_comm (U + U) U]
      have h_S2_eq : sq S = (sq R12 + sq R23 + sq R31) + (U + U) :=
        p186e_sq_sum_three_expand R12 R23 R31
      rw [← h_3U_eq, ← h_S2_eq] at h_add2
      exact h_add2
    have h_Rsum_eq : S * (R1 + R2 + R3) = U := by
      have h_num_eq : R12 * R31 + R12 * R23 + R23 * R31 = U := by
        show (R12 * R31 + R12 * R23) + R23 * R31 = (R12 * R23 + R23 * R31) + R31 * R12
        rw [add_comm (R12 * R31) (R12 * R23),
            add_assoc (R12 * R23) (R12 * R31) (R23 * R31),
            add_comm (R12 * R31) (R23 * R31),
            ← add_assoc (R12 * R23) (R23 * R31) (R12 * R31),
            mul_comm R12 R31]
      have h_div_sum : R1 + R2 + R3 = U / S := by
        show (R12 * R31) / S + (R12 * R23) / S + (R23 * R31) / S = U / S
        rw [← p186e_add_div, ← p186e_add_div, h_num_eq]
      rw [h_div_sum]
      exact NonOrderedField.mul_div_cancel_left U hS_ne
    have h_mul_S : S * (3 * (R1 + R2 + R3)) ≤ S * S := by
      have h_comm3 : S * (3 * (R1 + R2 + R3)) = 3 * U := by
        calc S * (3 * (R1 + R2 + R3))
          _ = (S * 3) * (R1 + R2 + R3) := (mul_assoc S 3 _).symm
          _ = (3 * S) * (R1 + R2 + R3) := by rw [mul_comm S 3]
          _ = 3 * (S * (R1 + R2 + R3)) := mul_assoc 3 S _
          _ = 3 * U := by rw [h_Rsum_eq]
      rw [h_comm3]
      exact h_3U_le_S2
    have h_invS : (0 : F) < inv S := p186e_inv_pos hS_pos
    have h_scaled := p186e_mul_le_mul_of_pos_left h_invS h_mul_S
    rw [← mul_assoc (inv S) S _, ← mul_assoc (inv S) S S,
        inv_mul_cancel hS_ne, one_mul, one_mul] at h_scaled
    exact h_scaled
  have h_div3_bound : R1 + R2 + R3 ≤ S / 3 := by
    have h3_ne : (3 : F) ≠ 0 := ne_of_gt p186e_three_pos
    have h_scaled := p186e_mul_le_mul_of_pos_right (p186e_inv_pos p186e_three_pos) h_three_bound
    have h_lhs_c : (3 * (R1 + R2 + R3)) * inv 3 = R1 + R2 + R3 := by
      calc (3 * (R1 + R2 + R3)) * inv 3
        _ = ((R1 + R2 + R3) * 3) * inv 3 := by rw [mul_comm 3 _]
        _ = (R1 + R2 + R3) * (3 * inv 3) := mul_assoc _ 3 (inv 3)
        _ = (R1 + R2 + R3) * 1 := by rw [mul_inv_cancel h3_ne]
        _ = R1 + R2 + R3 := mul_one _
    rw [h_lhs_c, ← div_eq_mul_inv S 3] at h_scaled
    exact h_scaled
  exact ⟨⟨hR1_pos, hR2_pos, hR3_pos⟩,
         ⟨h_dp12, h_dp23, h_dp31, h_inv12, h_inv23, h_inv31⟩,
         ⟨h_sos_nonneg, h_three_bound, h_div3_bound⟩⟩


/-! ### Theorem 186.25: Bulk-Reel Single-SKU Volume Discount vs. Multi-SKU SMT Feeder Cost Crossover -/

/-- Total PCB assembly BOM cost `C_feeder + N_unit * c_bulk` when synthesizing all target network
    values via Euclidean Cauer ladders from **1 single bulk reel SKU** (`1` SMT feeder slot). -/
def m186e_singleSkuBomCost {F : Type u} [OrderedField F]
    (C_feeder N_unit c_bulk : F) : F :=
  C_feeder + N_unit * c_bulk

/-- Total PCB assembly BOM cost `M * C_feeder + M * c_prec` when loading **`M` distinct custom
    precision SKUs** (`M` separate SMT feeder/setup overheads + `M` precision components). -/
def m186e_multiSkuBomCost {F : Type u} [OrderedField F]
    (M C_feeder c_prec : F) : F :=
  M * C_feeder + M * c_prec

/-- **Theorem 186.25 (`m186_bulk_reel_single_sku_volume_discount_vs_multi_sku_cost_crossover`)**:
    **Exact Electronics Manufacturing BOM Economics & Single-SKU vs. Multi-SKU Assembly Crossover**:
    Over `[OrderedField F]`, given per-SKU SMT feeder/setup overhead `C_feeder > 0`, bulk reel
    per-part cost `c_bulk > 0`, and custom precision per-part cost `c_prec > 0`:
    1. **Exact Net Savings Identity**:
       `(M * C_feeder + M * c_prec) - (C_feeder + N_unit * c_bulk) = (M - 1) * C_feeder - (N_unit * c_bulk - M * c_prec)`,
    2. **Exact Bidirectional Crossover Criterion (`↔`)**:
       Single-SKU synthesis (`C_feeder + N_unit * c_bulk`) strictly beats `M` custom precision SKUs
       (`M * C_feeder + M * c_prec`) **if and only if** `(N_unit * c_bulk - M * c_prec) < (M - 1) * C_feeder`,
    3. **Closed-Form Maximum Unit-Component Budget (`↔`)**:
       `C_feeder + N_unit * c_bulk < M * C_feeder + M * c_prec ↔ N_unit < ((M - 1) * C_feeder + M * c_prec) / c_bulk`,
    4. **Closed-Form Minimum Feeder-Overhead Crossover (`↔`, for `1 < M`)**:
       `(1 : F) < M → (C_feeder + N_unit * c_bulk < M * C_feeder + M * c_prec ↔ (N_unit * c_bulk - M * c_prec) / (M - 1) < C_feeder)`,
    5. **Unconditional Win Under Bulk Volume Discount**:
       Whenever `1 < M` and `N_unit * c_bulk ≤ M * c_prec`, single-SKU synthesis strictly wins for
       EVERY `C_feeder > 0`! -/
theorem m186_bulk_reel_single_sku_volume_discount_vs_multi_sku_cost_crossover
    {F : Type u} [OrderedField F]
    (C_feeder c_bulk c_prec M N_unit : F)
    (h_feeder : (0 : F) < C_feeder)
    (h_bulk : (0 : F) < c_bulk)
    (h_prec : (0 : F) < c_prec) :
    m186e_multiSkuBomCost M C_feeder c_prec - m186e_singleSkuBomCost C_feeder N_unit c_bulk =
      (M - 1) * C_feeder - (N_unit * c_bulk - M * c_prec) ∧
    (m186e_singleSkuBomCost C_feeder N_unit c_bulk < m186e_multiSkuBomCost M C_feeder c_prec ↔
      (N_unit * c_bulk - M * c_prec) < (M - 1) * C_feeder) ∧
    (m186e_singleSkuBomCost C_feeder N_unit c_bulk < m186e_multiSkuBomCost M C_feeder c_prec ↔
      N_unit < ((M - 1) * C_feeder + M * c_prec) / c_bulk) ∧
    ((1 : F) < M →
      (m186e_singleSkuBomCost C_feeder N_unit c_bulk < m186e_multiSkuBomCost M C_feeder c_prec ↔
        (N_unit * c_bulk - M * c_prec) / (M - 1) < C_feeder)) ∧
    ((1 : F) < M → N_unit * c_bulk ≤ M * c_prec →
      m186e_singleSkuBomCost C_feeder N_unit c_bulk < m186e_multiSkuBomCost M C_feeder c_prec) ∧
    (0 : F) < C_feeder + c_prec := by
  unfold m186e_singleSkuBomCost m186e_multiSkuBomCost
  have h_diff :
      (M * C_feeder + M * c_prec) - (C_feeder + N_unit * c_bulk) =
        (M - 1) * C_feeder - (N_unit * c_bulk - M * c_prec) := by
    have h_neg_sub : -(N_unit * c_bulk - M * c_prec) = M * c_prec - N_unit * c_bulk := by
      calc -(N_unit * c_bulk - M * c_prec)
        _ = -(N_unit * c_bulk + (-(M * c_prec))) := by rw [sub_eq_add_neg]
        _ = (-(N_unit * c_bulk)) + (-(-(M * c_prec))) := neg_add _ _
        _ = M * c_prec + (-(N_unit * c_bulk)) := by
          rw [neg_neg (M * c_prec), add_comm (-(N_unit * c_bulk)) (M * c_prec)]
        _ = M * c_prec - N_unit * c_bulk := (sub_eq_add_neg _ _).symm
    calc (M * C_feeder + M * c_prec) - (C_feeder + N_unit * c_bulk)
      _ = (M * C_feeder - C_feeder) + (M * c_prec - N_unit * c_bulk) :=
        (sub_add_sub_comm (M * C_feeder) C_feeder (M * c_prec) (N_unit * c_bulk)).symm
      _ = (M - 1) * C_feeder + (-(N_unit * c_bulk - M * c_prec)) := by
        rw [sub_mul M 1 C_feeder, one_mul C_feeder, h_neg_sub]
      _ = (M - 1) * C_feeder - (N_unit * c_bulk - M * c_prec) :=
        (sub_eq_add_neg _ _).symm
  have h_main_iff :
      C_feeder + N_unit * c_bulk < M * C_feeder + M * c_prec ↔
        (N_unit * c_bulk - M * c_prec) < (M - 1) * C_feeder := by
    constructor
    · intro hlt
      have hpos : (0 : F) < (M * C_feeder + M * c_prec) - (C_feeder + N_unit * c_bulk) :=
        p186e_sub_pos_iff_lt.mpr hlt
      rw [h_diff] at hpos
      exact p186e_sub_pos_iff_lt.mp hpos
    · intro hlt
      have hpos : (0 : F) < (M - 1) * C_feeder - (N_unit * c_bulk - M * c_prec) :=
        p186e_sub_pos_iff_lt.mpr hlt
      rw [← h_diff] at hpos
      exact p186e_sub_pos_iff_lt.mp hpos
  have h_nmax_iff :
      C_feeder + N_unit * c_bulk < M * C_feeder + M * c_prec ↔
        N_unit < ((M - 1) * C_feeder + M * c_prec) / c_bulk := by
    have h_bulk_ne : c_bulk ≠ 0 := ne_of_gt h_bulk
    have h_shift :
        (N_unit * c_bulk - M * c_prec) < (M - 1) * C_feeder ↔
          N_unit * c_bulk < (M - 1) * C_feeder + M * c_prec := by
      constructor
      · intro h
        have h1 := p186e_add_lt_add_right h (M * c_prec)
        have h_cancel : (N_unit * c_bulk - M * c_prec) + M * c_prec = N_unit * c_bulk := by
          rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
        rw [h_cancel] at h1
        exact h1
      · intro h
        have h1 := p186e_add_lt_add_right h (-(M * c_prec))
        have h_cancel :
            ((M - 1) * C_feeder + M * c_prec) + (-(M * c_prec)) = (M - 1) * C_feeder := by
          rw [add_assoc, add_neg_cancel, add_zero]
        rw [← sub_eq_add_neg (N_unit * c_bulk) (M * c_prec), h_cancel] at h1
        exact h1
    constructor
    · intro h
      have h1 : N_unit * c_bulk < (M - 1) * C_feeder + M * c_prec :=
        h_shift.mp (h_main_iff.mp h)
      have h2 := p186e_mul_lt_mul_of_pos_right (p186e_inv_pos h_bulk) h1
      rw [mul_assoc N_unit c_bulk (inv c_bulk), mul_inv_cancel h_bulk_ne, mul_one,
          ← div_eq_mul_inv] at h2
      exact h2
    · intro h
      have h1 := p186e_mul_lt_mul_of_pos_right h_bulk h
      have h_rhs_c :
          (((M - 1) * C_feeder + M * c_prec) / c_bulk) * c_bulk =
            (M - 1) * C_feeder + M * c_prec := by
        rw [mul_comm _ c_bulk]
        exact NonOrderedField.mul_div_cancel_left _ h_bulk_ne
      rw [h_rhs_c] at h1
      exact h_main_iff.mpr (h_shift.mpr h1)
  have h_fmin_iff :
      (1 : F) < M →
      (C_feeder + N_unit * c_bulk < M * C_feeder + M * c_prec ↔
        (N_unit * c_bulk - M * c_prec) / (M - 1) < C_feeder) := by
    intro hM1
    have hM_pos : (0 : F) < M - 1 := p186e_sub_pos_iff_lt.mpr hM1
    have hM_ne : M - 1 ≠ 0 := ne_of_gt hM_pos
    constructor
    · intro h
      have h1 : (N_unit * c_bulk - M * c_prec) < (M - 1) * C_feeder := h_main_iff.mp h
      have h2 := p186e_mul_lt_mul_of_pos_right (p186e_inv_pos hM_pos) h1
      have h_rhs_c : ((M - 1) * C_feeder) * inv (M - 1) = C_feeder := by
        calc ((M - 1) * C_feeder) * inv (M - 1)
          _ = (C_feeder * (M - 1)) * inv (M - 1) := by rw [mul_comm (M - 1) C_feeder]
          _ = C_feeder * ((M - 1) * inv (M - 1)) := mul_assoc C_feeder (M - 1) _
          _ = C_feeder * 1 := by rw [mul_inv_cancel hM_ne]
          _ = C_feeder := mul_one C_feeder
      rw [← div_eq_mul_inv, h_rhs_c] at h2
      exact h2
    · intro h
      have h1 := p186e_mul_lt_mul_of_pos_left hM_pos h
      rw [NonOrderedField.mul_div_cancel_left _ hM_ne] at h1
      exact h_main_iff.mpr h1
  have h_uncond :
      (1 : F) < M → N_unit * c_bulk ≤ M * c_prec →
      C_feeder + N_unit * c_bulk < M * C_feeder + M * c_prec := by
    intro hM1 h_disc
    apply h_main_iff.mpr
    have h_nonpos : N_unit * c_bulk - M * c_prec ≤ 0 := by
      have h0 : (0 : F) ≤ M * c_prec - N_unit * c_bulk := p186e_sub_nonneg_iff_le.mpr h_disc
      have h1 := p186e_add_le_add_right h0 (N_unit * c_bulk - M * c_prec)
      have h_sum0 :
          (M * c_prec - N_unit * c_bulk) + (N_unit * c_bulk - M * c_prec) = 0 := by
        rw [sub_add_sub_cancel (M * c_prec) (N_unit * c_bulk) (M * c_prec), sub_self]
      rw [zero_add, h_sum0] at h1
      exact h1
    have h_rhs_pos : (0 : F) < (M - 1) * C_feeder :=
      OrderedField.mul_pos (p186e_sub_pos_iff_lt.mpr hM1) h_feeder
    exact p186e_lt_of_le_of_lt h_nonpos h_rhs_pos
  exact ⟨h_diff, h_main_iff, h_nmax_iff, h_fmin_iff, h_uncond, add_pos h_feeder h_prec⟩

end M186PartECostMonoidalCategoryAndKronCompression
-- END M186 PART E

-- BEGIN M186 PART F
section M186PartFTransformerlessGyratorAndSemiconductorStock

/-!
## Module 186 Part F (`T186.26–T186.30`): Transformerless Active BJT+MLCC Stock Gyrators &
   Semiconductor `V_BE` / Finite-`β` Bias Drift Elimination

Zero-axiom constructive closed-form circuit synthesis theorems solving Root Cause #6 of iterative
hardware design: bulky saturating wound magnetics and discrete BJT `V_BE(T)` / finite-`β` spread.
-/

/-! ### Constructive Ordered-Field & Complex Phasor Algebraic Lemmas (`p186f_*`) -/

/-- Constructive natural-number embedding `Nat → F` over `[OrderedField F]` without global `OfNat`. -/
def m186f_ofNat {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | n + 1 => m186f_ofNat n + 1

/-- Constructive choice-free magnitude bound `|x| ≤ B` (`-B ≤ x ∧ x ≤ B`). -/
def m186f_absLe {F : Type u} [OrderedField F] (x B : F) : Prop :=
  -B ≤ x ∧ x ≤ B

/-- Constructive choice-free strict magnitude bound `|x| < B` (`-B < x ∧ x < B`). -/
def m186f_absLt {F : Type u} [OrderedField F] (x B : F) : Prop :=
  -B < x ∧ x < B

private theorem p186f_ofNat_one {F : Type u} [OrderedField F] :
    m186f_ofNat (F := F) 1 = 1 :=
  zero_add 1

private theorem p186f_ofNat_two {F : Type u} [OrderedField F] :
    m186f_ofNat (F := F) 2 = 2 := by
  show ((0 : F) + 1) + 1 = (1 : F) + 1
  rw [zero_add]

private theorem p186f_ofNat_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ b : Nat, m186f_ofNat (F := F) (a + b) = m186f_ofNat a + m186f_ofNat b
  | 0 => (add_zero (m186f_ofNat a)).symm
  | b + 1 => by
    change m186f_ofNat (F := F) (a + b) + 1 = m186f_ofNat a + (m186f_ofNat b + 1)
    rw [p186f_ofNat_add a b, add_assoc]

private theorem p186f_ofNat_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ b : Nat, m186f_ofNat (F := F) (a * b) = m186f_ofNat a * m186f_ofNat b
  | 0 => (mul_zero (m186f_ofNat a)).symm
  | b + 1 => by
    show m186f_ofNat (F := F) (a * b + a) = m186f_ofNat a * (m186f_ofNat b + 1)
    rw [p186f_ofNat_add (a * b) a, p186f_ofNat_mul a b, mul_add, mul_one]

private theorem p186f_ofNat_succ_pos {F : Type u} [OrderedField F] :
    ∀ n : Nat, (0 : F) < m186f_ofNat (n + 1)
  | 0 => by
    rw [p186f_ofNat_one]
    exact OrderedField.zero_lt_one
  | n + 1 =>
    add_pos (p186f_ofNat_succ_pos n) OrderedField.zero_lt_one

private theorem p186f_two_pos {F : Type u} [OrderedField F] : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p186f_two_mul {F : Type u} [OrderedField F] (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem p186f_add_sub_cancel_right {F : Type u} [OrderedField F] (a b : F) :
    (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

private theorem p186f_sub_sub_sub_cancel_left {F : Type u} [OrderedField F] (u x y : F) :
    (u - x) - (u - y) = y - x := by
  calc (u - x) - (u - y)
    _ = (u + (-x)) + ((-u) + y) := by
      rw [sub_eq_add_neg (u - x) (u - y), sub_eq_add_neg u x, sub_eq_add_neg u y,
          neg_add, neg_neg]
    _ = (u + (-u)) + ((-x) + y) := add_add_add_comm u (-x) (-u) y
    _ = y - x := by
      rw [add_neg_cancel u, zero_add, add_comm (-x) y, ← sub_eq_add_neg]

private theorem p186f_add_lt_add_right {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

private theorem p186f_le_trans {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt1 =>
    cases (le_iff_lt_or_eq b c).mp hbc with
    | inl hlt2 => exact le_of_lt (OrderedField.lt_trans hlt1 hlt2)
    | inr heq2 =>
      rw [← heq2]
      exact le_of_lt hlt1
  | inr heq1 =>
    rw [heq1]
    exact hbc

private theorem p186f_lt_of_lt_of_le {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq =>
    rw [← heq]
    exact hab

private theorem p186f_lt_of_le_of_lt {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq =>
    rw [heq]
    exact hbc

private theorem p186f_add_le_add {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl h1 =>
    have hac : a + c < b + c := p186f_add_lt_add_right h1 c
    cases (le_iff_lt_or_eq c d).mp hcd with
    | inl h2 =>
      exact le_of_lt (OrderedField.lt_trans hac (OrderedField.add_lt_add_left h2 b))
    | inr h2 =>
      rw [← h2]
      exact le_of_lt hac
  | inr h1 =>
    rw [h1]
    cases (le_iff_lt_or_eq c d).mp hcd with
    | inl h2 => exact le_of_lt (OrderedField.add_lt_add_left h2 b)
    | inr h2 =>
      rw [h2]
      exact le_refl (b + d)

private theorem p186f_lt_of_sub_pos {F : Type u} [OrderedField F] {a b : F}
    (h : (0 : F) < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left h a
  rw [add_zero, sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add] at h1
  exact h1

private theorem p186f_sub_pos_of_lt {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) : (0 : F) < b - a := by
  have h1 : (-a) + a < (-a) + b := OrderedField.add_lt_add_left h (-a)
  rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
  exact h1

private theorem p186f_le_of_sub_nonneg {F : Type u} [OrderedField F] {a b : F}
    (h : (0 : F) ≤ b - a) : a ≤ b := by
  cases (le_iff_lt_or_eq 0 (b - a)).mp h with
  | inl hlt => exact le_of_lt (p186f_lt_of_sub_pos hlt)
  | inr heq =>
    have hba : b = a := NonOrderedField.sub_eq_zero_iff.mp heq.symm
    rw [hba]
    exact le_refl a

private theorem p186f_sub_nonneg_of_le {F : Type u} [OrderedField F] {a b : F}
    (h : a ≤ b) : (0 : F) ≤ b - a := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (p186f_sub_pos_of_lt hlt)
  | inr heq =>
    rw [heq, sub_self]
    exact le_refl 0

private theorem p186f_neg_le_neg {F : Type u} [OrderedField F] {a b : F}
    (h : a ≤ b) : -b ≤ -a := by
  apply p186f_le_of_sub_nonneg
  have hrew : -a - (-b) = b - a := by
    rw [sub_eq_add_neg (-a) (-b), neg_neg, add_comm (-a) b, ← sub_eq_add_neg]
  rw [hrew]
  exact p186f_sub_nonneg_of_le h

private theorem p186f_mul_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl ha_pos =>
    cases (le_iff_lt_or_eq 0 b).mp hb with
    | inl hb_pos => exact le_of_lt (OrderedField.mul_pos ha_pos hb_pos)
    | inr hb_zero =>
      rw [← hb_zero, mul_zero]
      exact le_refl 0
  | inr ha_zero =>
    rw [← ha_zero, zero_mul]
    exact le_refl 0

private theorem p186f_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F] {a b c : F}
    (h : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  apply p186f_lt_of_sub_pos
  rw [← mul_sub]
  exact OrderedField.mul_pos hc (p186f_sub_pos_of_lt h)

private theorem p186f_mul_lt_mul_of_pos_right {F : Type u} [OrderedField F] {a b c : F}
    (h : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact p186f_mul_lt_mul_of_pos_left h hc

private theorem p186f_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F] {a b c : F}
    (h : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  apply p186f_le_of_sub_nonneg
  rw [← mul_sub]
  exact p186f_mul_nonneg hc (p186f_sub_nonneg_of_le h)

private theorem p186f_mul_le_mul_of_nonneg_right {F : Type u} [OrderedField F] {a b c : F}
    (h : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact p186f_mul_le_mul_of_nonneg_left h hc

private theorem p186f_inv_pos {F : Type u} [OrderedField F] {a : F}
    (ha : (0 : F) < a) : (0 : F) < inv a := by
  have hne : a ≠ 0 := ne_of_gt ha
  cases OrderedField.lt_trichotomy 0 (inv a) with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl hzero =>
      have h1 : a * inv a = 1 := mul_inv_cancel hne
      rw [← hzero, mul_zero] at h1
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h1.symm)
    | inr hneg =>
      have hpos_neg : (0 : F) < -(inv a) := neg_pos_of_neg hneg
      have hm : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha hpos_neg
      rw [mul_neg, mul_inv_cancel hne] at hm
      have h0 : (0 : F) < 1 + (-1) := add_pos OrderedField.zero_lt_one hm
      rw [add_neg_cancel] at h0
      exact False.elim (OrderedField.lt_irrefl 0 h0)

private theorem p186f_div_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p186f_inv_pos hb)

private theorem p186f_div_lt_of_lt_mul {F : Type u} [OrderedField F] {a b c : F}
    (hb : (0 : F) < b) (h : a < c * b) : a / b < c := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hm := p186f_mul_lt_mul_of_pos_right h (p186f_inv_pos hb)
  rw [← div_eq_mul_inv a b, mul_assoc c b (inv b), mul_inv_cancel hb_ne, mul_one] at hm
  exact hm

private theorem p186f_div_lt_div_of_lt {F : Type u} [OrderedField F] {a b c d : F}
    (hb : (0 : F) < b) (hd : (0 : F) < d) (h : a * d < c * b) :
    a / b < c / d := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hbd_pos : (0 : F) < b * d := OrderedField.mul_pos hb hd
  have h_left : (a / b) * (b * d) = a * d := by
    calc (a / b) * (b * d)
      _ = ((a / b) * b) * d := (mul_assoc (a / b) b d).symm
      _ = (b * (a / b)) * d := by rw [mul_comm (a / b) b]
      _ = a * d := by rw [NonOrderedField.mul_div_cancel_left a hb_ne]
  have h_right : (c / d) * (b * d) = c * b := by
    calc (c / d) * (b * d)
      _ = (c / d) * (d * b) := by rw [mul_comm b d]
      _ = ((c / d) * d) * b := (mul_assoc (c / d) d b).symm
      _ = (d * (c / d)) * b := by rw [mul_comm (c / d) d]
      _ = c * b := by rw [NonOrderedField.mul_div_cancel_left c hd_ne]
  have hbd_ne : b * d ≠ 0 := ne_of_gt hbd_pos
  have hm := p186f_mul_lt_mul_of_pos_right h (p186f_inv_pos hbd_pos)
  rw [← h_left, ← h_right,
      mul_assoc (a / b) (b * d) (inv (b * d)),
      mul_assoc (c / d) (b * d) (inv (b * d)),
      mul_inv_cancel hbd_ne, mul_one, mul_one] at hm
  exact hm

private theorem p186f_nof_div_eq_of_mul_eq {K : Type u} [NonOrderedField K]
    {a b c : K} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((NonOrderedField.eq_div_iff_mul_eq hb).mpr h).symm

private theorem p186f_ofReal_ne_zero {F : Type u} [OrderedField F] {x : F} (hx : x ≠ 0) :
    ComplexExt.ofReal x ≠ ComplexExt.zero := by
  intro h
  exact hx (congrArg ComplexExt.re h)


/-! ### Theorem 186.26 (`T186.26`): Active BJT+MLCC Stock Gyrator Inductance Synthesis & BOM Dominance -/

/-- Synthesized equivalent inductance `L_eq = Rg1 * Rg2 * C_stock` of an Asymmetric
    Dual-Transconductance Stock Gyrator terminated by a stock MLCC capacitor. -/
def m186f_gyratorSynthInductance {F : Type u} [OrderedField F] (Rg1 Rg2 C_stock : F) : F :=
  Rg1 * Rg2 * C_stock

/-- Synthesized series ESR `R_eq = Rg1 * Rg2 * G_leak` induced by MLCC parallel leakage `G_leak`. -/
def m186f_gyratorSynthLossRes {F : Type u} [OrderedField F] (Rg1 Rg2 G_leak : F) : F :=
  Rg1 * Rg2 * G_leak

/-- Port-2 complex admittance `Y_C(ω) = G_leak + j * (ω * C_stock)` of a leaky stock MLCC. -/
def m186f_leakyMlccAdmittance {F : Type u} [OrderedField F]
    (G_leak ω C_stock : F) : ComplexExt F :=
  ComplexExt.ofReal G_leak + ComplexExt.I * ComplexExt.ofReal (ω * C_stock)

/-- Closed-form driving-point input impedance
    `Z_in(ω) = Rg1 * Rg2 * G_leak + j * (ω * (Rg1 * Rg2 * C_stock))`. -/
def m186f_gyratorSynthImpedance {F : Type u} [OrderedField F]
    (Rg1 Rg2 G_leak ω C_stock : F) : ComplexExt F :=
  ComplexExt.ofReal (Rg1 * Rg2 * G_leak) +
    ComplexExt.I * ComplexExt.ofReal (ω * (Rg1 * Rg2 * C_stock))

/-- Total active BJT+MLCC gyrator BOM cost `c_gyr = 2 * c_Q + 2 * c_R + c_C`. -/
def m186f_gyratorBomCost {F : Type u} [OrderedField F] (c_Q c_R c_C : F) : F :=
  2 * c_Q + 2 * c_R + c_C

/-- DC-bias-dependent incremental permeability roll-off `L_wound(I_dc) = L0 / (1 + (I_dc / I_sat)²)`
    of a saturating wound ferrite-core inductor. -/
def m186f_saturatingCoreInductance {F : Type u} [OrderedField F] (L0 I_dc I_sat : F) : F :=
  L0 / (1 + sq (I_dc / I_sat))

/-- **Theorem 186.26 (`m186_active_bjt_mlcc_gyrator_inductance_synthesis_and_bom_cost_dominance`)**:
    Over `ComplexExt F` (`[OrderedField F]`), an Asymmetric Dual-Transconductance Stock Gyrator
    (`i1 = v2 / Rg2`, `i2 = -v1 / Rg1`, `Rg1 > 0, Rg2 > 0`) terminated at Port 2 by a stock MLCC
    capacitor with parallel leakage `G_leak ≥ 0` (`i2 = -(ofReal G_leak + I * ofReal (ω * C_stock)) * v2`)
    satisfies:
    (a) Exact driving-point input impedance
        `Z_in(ω) = v1 / i1 = ofReal (Rg1 * Rg2 * G_leak) + I * ofReal (ω * (Rg1 * Rg2 * C_stock))`,
        synthesizing exact inductance `L_eq = Rg1 * Rg2 * C_stock > 0` (`100 mH = 1/10 H` from
        `Rg1 = Rg2 = 1000 Ω, C_stock = 1/10000000 F`), lossless pure reactance `I * ofReal (ω * L_eq)`
        at `G_leak = 0`, and exact quality factor `Q = (ω * L_eq) / R_eq = (ω * C_stock) / G_leak > 0`
        for `G_leak > 0, ω > 0`;
    (b) BOM cost dominance `c_gyr < c_wound` whenever `c_wound > 2 * c_Q + 2 * c_R + c_C`, with
        DC-bias-invariant `L_eq` versus strict ferrite saturation collapse `L_wound(I_dc) < L0`
        for all `I_dc ≠ 0`. -/
theorem m186_active_bjt_mlcc_gyrator_inductance_synthesis_and_bom_cost_dominance
    {F : Type u} [OrderedField F]
    (Rg1 Rg2 C_stock G_leak ω : F)
    (hRg1 : (0 : F) < Rg1) (hRg2 : (0 : F) < Rg2)
    (hC : (0 : F) < C_stock) (hG : (0 : F) ≤ G_leak) :
    (∀ (v1 v2 i1 i2 : ComplexExt F),
      i1 = v2 / ComplexExt.ofReal Rg2 →
      i2 = (-v1) / ComplexExt.ofReal Rg1 →
      i2 = -(m186f_leakyMlccAdmittance G_leak ω C_stock * v2) →
      i1 ≠ ComplexExt.zero →
      v1 / i1 =
        ComplexExt.ofReal (Rg1 * Rg2 * G_leak) +
          ComplexExt.I * ComplexExt.ofReal (ω * (Rg1 * Rg2 * C_stock)) ∧
      v1 / i1 = m186f_gyratorSynthImpedance Rg1 Rg2 G_leak ω C_stock) ∧
    ((0 : F) < m186f_gyratorSynthInductance Rg1 Rg2 C_stock ∧
     m186f_gyratorSynthImpedance Rg1 Rg2 0 ω C_stock =
       ComplexExt.I * ComplexExt.ofReal (ω * (Rg1 * Rg2 * C_stock)) ∧
     ((0 : F) < G_leak → (0 : F) < ω →
       (ω * m186f_gyratorSynthInductance Rg1 Rg2 C_stock) /
         m186f_gyratorSynthLossRes Rg1 Rg2 G_leak = (ω * C_stock) / G_leak ∧
       (0 : F) < (ω * C_stock) / G_leak) ∧
     m186f_gyratorSynthInductance
       (m186f_ofNat (F := F) 1000) (m186f_ofNat (F := F) 1000)
       (1 / m186f_ofNat (F := F) 10000000) =
       1 / m186f_ofNat (F := F) 10) ∧
    (∀ (c_Q c_R c_C c_wound L0 I_dc I_sat : F),
      2 * c_Q + 2 * c_R + c_C < c_wound →
      (0 : F) < L0 → (0 : F) < I_sat → I_dc ≠ 0 →
      m186f_gyratorBomCost c_Q c_R c_C < c_wound ∧
      m186f_saturatingCoreInductance L0 I_dc I_sat < L0) ∧
    (0 : F) ≤ m186f_gyratorSynthLossRes Rg1 Rg2 G_leak := by
  have hRg1_ne : Rg1 ≠ 0 := ne_of_gt hRg1
  have hRg2_ne : Rg2 ≠ 0 := ne_of_gt hRg2
  have hRg12_pos : (0 : F) < Rg1 * Rg2 := OrderedField.mul_pos hRg1 hRg2
  have hRg12_ne : Rg1 * Rg2 ≠ 0 := ne_of_gt hRg12_pos
  have hRg1_cne : ComplexExt.ofReal Rg1 ≠ ComplexExt.zero := p186f_ofReal_ne_zero hRg1_ne
  have hRg2_cne : ComplexExt.ofReal Rg2 ≠ ComplexExt.zero := p186f_ofReal_ne_zero hRg2_ne
  refine ⟨?_, ?_, ?_, p186f_mul_nonneg (le_of_lt hRg12_pos) hG⟩
  · intro v1 v2 i1 i2 hi1 hi2 hload hi1_ne
    have hv2 : ComplexExt.ofReal Rg2 * i1 = v2 :=
      (@NonOrderedField.eq_div_iff_mul_eq (ComplexExt F) ComplexExt.instNonOrderedField
        i1 (ComplexExt.ofReal Rg2) v2 hRg2_cne).mp hi1
    have h_neg_v1 : ComplexExt.ofReal Rg1 * i2 = -v1 :=
      (@NonOrderedField.eq_div_iff_mul_eq (ComplexExt F) ComplexExt.instNonOrderedField
        i2 (ComplexExt.ofReal Rg1) (-v1) hRg1_cne).mp hi2
    let Yc := m186f_leakyMlccAdmittance G_leak ω C_stock
    have hv1_eq : v1 = ComplexExt.ofReal Rg1 * (Yc * v2) := by
      have h1 : -v1 = -(ComplexExt.ofReal Rg1 * (Yc * v2)) := by
        calc -v1
          _ = ComplexExt.ofReal Rg1 * i2 := h_neg_v1.symm
          _ = ComplexExt.ofReal Rg1 * (-(Yc * v2)) := by rw [hload]
          _ = -(ComplexExt.ofReal Rg1 * (Yc * v2)) :=
            @NonOrderedField.mul_neg (ComplexExt F) ComplexExt.instNonOrderedField _ _
      calc v1
        _ = -(-v1) := by
          apply ComplexExt.ext
          · exact (neg_neg v1.re).symm
          · exact (neg_neg v1.im).symm
        _ = -(-(ComplexExt.ofReal Rg1 * (Yc * v2))) := by rw [h1]
        _ = ComplexExt.ofReal Rg1 * (Yc * v2) := by
          apply ComplexExt.ext
          · exact neg_neg _
          · exact neg_neg _
    let Z_target :=
      ComplexExt.ofReal (Rg1 * Rg2 * G_leak) +
        ComplexExt.I * ComplexExt.ofReal (ω * (Rg1 * Rg2 * C_stock))
    have hZ_scale :
        (ComplexExt.ofReal Rg1 * ComplexExt.ofReal Rg2) * Yc = Z_target := by
      unfold Yc m186f_leakyMlccAdmittance Z_target
      rw [← ComplexExt.ofReal_mul Rg1 Rg2]
      calc ComplexExt.ofReal (Rg1 * Rg2) *
             (ComplexExt.ofReal G_leak + ComplexExt.I * ComplexExt.ofReal (ω * C_stock))
        _ = ComplexExt.ofReal (Rg1 * Rg2) * ComplexExt.ofReal G_leak +
              ComplexExt.ofReal (Rg1 * Rg2) * (ComplexExt.I * ComplexExt.ofReal (ω * C_stock)) :=
          @NonOrderedField.left_distrib (ComplexExt F) ComplexExt.instNonOrderedField _ _ _
        _ = ComplexExt.ofReal (Rg1 * Rg2 * G_leak) +
              (ComplexExt.ofReal (Rg1 * Rg2) * ComplexExt.I) * ComplexExt.ofReal (ω * C_stock) := by
          rw [← ComplexExt.ofReal_mul (Rg1 * Rg2) G_leak,
              ← @NonOrderedField.mul_assoc (ComplexExt F) ComplexExt.instNonOrderedField
                  (ComplexExt.ofReal (Rg1 * Rg2)) ComplexExt.I (ComplexExt.ofReal (ω * C_stock))]
        _ = ComplexExt.ofReal (Rg1 * Rg2 * G_leak) +
              ComplexExt.I * (ComplexExt.ofReal (Rg1 * Rg2) * ComplexExt.ofReal (ω * C_stock)) := by
          rw [@NonOrderedField.mul_comm (ComplexExt F) ComplexExt.instNonOrderedField
                (ComplexExt.ofReal (Rg1 * Rg2)) ComplexExt.I,
              @NonOrderedField.mul_assoc (ComplexExt F) ComplexExt.instNonOrderedField
                ComplexExt.I (ComplexExt.ofReal (Rg1 * Rg2)) (ComplexExt.ofReal (ω * C_stock))]
        _ = ComplexExt.ofReal (Rg1 * Rg2 * G_leak) +
              ComplexExt.I * ComplexExt.ofReal (ω * (Rg1 * Rg2 * C_stock)) := by
          rw [← ComplexExt.ofReal_mul (Rg1 * Rg2) (ω * C_stock),
              ← mul_assoc (Rg1 * Rg2) ω C_stock,
              mul_comm (Rg1 * Rg2) ω,
              mul_assoc ω (Rg1 * Rg2) C_stock]
    have hv1_zin : i1 * Z_target = v1 := by
      rw [hv1_eq, ← hv2, ← hZ_scale]
      calc i1 * ((ComplexExt.ofReal Rg1 * ComplexExt.ofReal Rg2) * Yc)
        _ = ((ComplexExt.ofReal Rg1 * ComplexExt.ofReal Rg2) * Yc) * i1 :=
          @NonOrderedField.mul_comm (ComplexExt F) ComplexExt.instNonOrderedField _ _
        _ = (ComplexExt.ofReal Rg1 * (Yc * ComplexExt.ofReal Rg2)) * i1 := by
          rw [@NonOrderedField.mul_assoc (ComplexExt F) ComplexExt.instNonOrderedField
                (ComplexExt.ofReal Rg1) (ComplexExt.ofReal Rg2) Yc,
              @NonOrderedField.mul_comm (ComplexExt F) ComplexExt.instNonOrderedField
                (ComplexExt.ofReal Rg2) Yc]
        _ = ComplexExt.ofReal Rg1 * ((Yc * ComplexExt.ofReal Rg2) * i1) :=
          @NonOrderedField.mul_assoc (ComplexExt F) ComplexExt.instNonOrderedField _ _ _
        _ = ComplexExt.ofReal Rg1 * (Yc * (ComplexExt.ofReal Rg2 * i1)) := by
          rw [@NonOrderedField.mul_assoc (ComplexExt F) ComplexExt.instNonOrderedField
                Yc (ComplexExt.ofReal Rg2) i1]
    have hZ : v1 / i1 = Z_target :=
      @p186f_nof_div_eq_of_mul_eq (ComplexExt F) ComplexExt.instNonOrderedField
        v1 i1 Z_target hi1_ne hv1_zin
    exact ⟨hZ, hZ⟩
  · refine ⟨OrderedField.mul_pos hRg12_pos hC, ?_, ?_, ?_⟩
    · unfold m186f_gyratorSynthImpedance
      rw [mul_zero]
      apply ComplexExt.ext
      · exact zero_add _
      · exact zero_add _
    · intro hG_pos hω_pos
      have hG_ne : G_leak ≠ 0 := ne_of_gt hG_pos
      have hRloss_ne : m186f_gyratorSynthLossRes Rg1 Rg2 G_leak ≠ 0 :=
        NonOrderedField.mul_ne_zero hRg12_ne hG_ne
      have hQ_eq :
          (ω * m186f_gyratorSynthInductance Rg1 Rg2 C_stock) /
            m186f_gyratorSynthLossRes Rg1 Rg2 G_leak = (ω * C_stock) / G_leak := by
        apply p186f_nof_div_eq_of_mul_eq hRloss_ne
        unfold m186f_gyratorSynthLossRes m186f_gyratorSynthInductance
        calc ((Rg1 * Rg2) * G_leak) * ((ω * C_stock) / G_leak)
          _ = (Rg1 * Rg2) * (G_leak * ((ω * C_stock) / G_leak)) :=
            mul_assoc (Rg1 * Rg2) G_leak _
          _ = (Rg1 * Rg2) * (ω * C_stock) := by
            rw [NonOrderedField.mul_div_cancel_left (ω * C_stock) hG_ne]
          _ = ω * ((Rg1 * Rg2) * C_stock) := by
            rw [← mul_assoc (Rg1 * Rg2) ω C_stock,
                mul_comm (Rg1 * Rg2) ω,
                mul_assoc ω (Rg1 * Rg2) C_stock]
      exact ⟨hQ_eq, p186f_div_pos (OrderedField.mul_pos hω_pos hC) hG_pos⟩
    · unfold m186f_gyratorSynthInductance
      have h10_pos : (0 : F) < m186f_ofNat 10 := p186f_ofNat_succ_pos 9
      have h1e7_pos : (0 : F) < m186f_ofNat 10000000 := p186f_ofNat_succ_pos 9999999
      have h10_ne : m186f_ofNat (F := F) 10 ≠ 0 := ne_of_gt h10_pos
      have h1e7_ne : m186f_ofNat (F := F) 10000000 ≠ 0 := ne_of_gt h1e7_pos
      have h_prod_nat : (1000 * 1000) * 10 = 10000000 := rfl
      have h_prod_F :
          (m186f_ofNat (F := F) 1000 * m186f_ofNat 1000) * m186f_ofNat 10 =
          m186f_ofNat 10000000 := by
        rw [← p186f_ofNat_mul 1000 1000, ← p186f_ofNat_mul (1000 * 1000) 10, h_prod_nat]
      apply Eq.symm
      apply p186f_nof_div_eq_of_mul_eq h10_ne
      calc m186f_ofNat (F := F) 10 *
             ((m186f_ofNat 1000 * m186f_ofNat 1000) * (1 / m186f_ofNat 10000000))
        _ = (m186f_ofNat 10 * (m186f_ofNat 1000 * m186f_ofNat 1000)) *
              (1 / m186f_ofNat 10000000) :=
          (mul_assoc _ _ _).symm
        _ = ((m186f_ofNat 1000 * m186f_ofNat 1000) * m186f_ofNat 10) *
              (1 / m186f_ofNat 10000000) := by
          rw [mul_comm (m186f_ofNat 10) _]
        _ = m186f_ofNat 10000000 * (1 / m186f_ofNat 10000000) := by
          rw [h_prod_F]
        _ = 1 := NonOrderedField.mul_div_cancel_left 1 h1e7_ne
  · intro c_Q c_R c_C c_wound L0 I_dc I_sat hbom hL0 hIsat hIdc
    refine ⟨hbom, ?_⟩
    unfold m186f_saturatingCoreInductance
    have hIsat_ne : I_sat ≠ 0 := ne_of_gt hIsat
    have h_ratio_ne : I_dc / I_sat ≠ 0 := by
      intro h0
      have hm : I_sat * (I_dc / I_sat) = I_sat * 0 := congrArg (fun u => I_sat * u) h0
      rw [NonOrderedField.mul_div_cancel_left I_dc hIsat_ne, mul_zero] at hm
      exact hIdc hm
    have h_sq_pos : (0 : F) < sq (I_dc / I_sat) := sq_pos_of_ne_zero h_ratio_ne
    have h_den_pos : (0 : F) < 1 + sq (I_dc / I_sat) :=
      add_pos OrderedField.zero_lt_one h_sq_pos
    apply p186f_div_lt_of_lt_mul h_den_pos
    have h1lt : (1 : F) + 0 < 1 + sq (I_dc / I_sat) :=
      OrderedField.add_lt_add_left h_sq_pos 1
    rw [add_zero] at h1lt
    have hm := p186f_mul_lt_mul_of_pos_left h1lt hL0
    rw [mul_one] at hm
    exact hm


/-! ### Theorem 186.27 (`T186.27`): Antoniou Back-to-Back Floating Synthetic Inductor -/

/-- **Theorem 186.27 (`m186_antoniou_gyrator_floating_inductor_back_to_back_exact_equivalence`)**:
    Over `[NonOrderedField K]` (`Rg ≠ 0`, `Y_C ≠ 0`), sandwiching a grounded stock capacitor
    admittance `Y_C` between two back-to-back stock gyrators `Gyr(Rg)`
    (`iA = v_mid / Rg`, `i_mid1 = (-vA) / Rg`, `iB = (-v_mid) / Rg`, `i_mid2 = vB / Rg`, and
    middle-node KCL `i_mid1 + i_mid2 + Y_C * v_mid = 0`) satisfies:
    (a) `iA + iB = 0` (**exact floating 2-terminal KCL conservation — zero ground leakage**),
    (b) `vA - vB = (sq Rg * Y_C) * iA` and `v_mid = (vA - vB) / (Rg * Y_C)` (**100% exterior
        2-pin equivalence to a true floating inductor of impedance `Z_L = Rg² * Y_C`**), and
    (c) constructive state existence for every `(vA, vB)` with exact common-mode shift invariance. -/
theorem m186_antoniou_gyrator_floating_inductor_back_to_back_exact_equivalence
    {K : Type u} [NonOrderedField K]
    (Rg Y_C : K) (hRg : Rg ≠ 0) (hYC : Y_C ≠ 0) :
    (∀ (vA vB v_mid iA iB i_mid1 i_mid2 : K),
      iA = v_mid / Rg →
      i_mid1 = (-vA) / Rg →
      iB = (-v_mid) / Rg →
      i_mid2 = vB / Rg →
      i_mid1 + i_mid2 + Y_C * v_mid = 0 →
      iA + iB = 0 ∧
      vA - vB = (NonOrderedField.sq Rg * Y_C) * iA ∧
      v_mid = (vA - vB) / (Rg * Y_C)) ∧
    (∀ (vA vB v_cm : K),
      let v_mid := (vA - vB) / (Rg * Y_C)
      let iA := v_mid / Rg
      let iB := (-v_mid) / Rg
      let i_mid1 := (-vA) / Rg
      let i_mid2 := vB / Rg
      i_mid1 + i_mid2 + Y_C * v_mid = 0 ∧
      iA + iB = 0 ∧
      vA - vB = (NonOrderedField.sq Rg * Y_C) * iA ∧
      (vA + v_cm) - (vB + v_cm) = vA - vB) := by
  have hRgYC : Rg * Y_C ≠ 0 := NonOrderedField.mul_ne_zero hRg hYC
  have h_add_div : ∀ (x y : K), x / Rg + y / Rg = (x + y) / Rg := by
    intro x y
    rw [NonOrderedField.div_def x Rg, NonOrderedField.div_def y Rg,
        NonOrderedField.div_def (x + y) Rg,
        ← NonOrderedField.right_distrib]
  have h_zero_div : (0 : K) / Rg = 0 := by
    rw [NonOrderedField.div_def]
    exact NonOrderedField.zero_mul (NonOrderedField.inv Rg)
  refine ⟨?_, ?_⟩
  · intro vA vB v_mid iA iB i_mid1 i_mid2 hiA him1 hiB him2 hkcl
    have hiAB : iA + iB = 0 := by
      rw [hiA, hiB, h_add_div, NonOrderedField.add_neg_cancel]
      exact h_zero_div
    have h_mid_sum : (-vA) + vB + Rg * (Y_C * v_mid) = 0 := by
      have hm : Rg * (i_mid1 + i_mid2 + Y_C * v_mid) = Rg * 0 :=
        congrArg (fun u => Rg * u) hkcl
      rw [NonOrderedField.mul_zero, NonOrderedField.left_distrib, him1, him2,
          h_add_div, NonOrderedField.mul_div_cancel_left ((-vA) + vB) hRg] at hm
      exact hm
    have hvAvB : vA - vB = (Rg * Y_C) * v_mid := by
      apply NonOrderedField.add_left_cancel (a := (-vA) + vB)
      have hlhs : ((-vA) + vB) + (vA - vB) = 0 := by
        rw [NonOrderedField.sub_def vA vB,
            NonOrderedField.add_add_add_comm (-vA) vB vA (-vB),
            NonOrderedField.neg_add_cancel vA,
            NonOrderedField.add_neg_cancel vB,
            NonOrderedField.zero_add]
        rfl
      rw [hlhs, NonOrderedField.mul_assoc Rg Y_C v_mid]
      exact h_mid_sum.symm
    have hvmid_eq : v_mid = (vA - vB) / (Rg * Y_C) :=
      (NonOrderedField.eq_div_iff_mul_eq hRgYC).mpr hvAvB.symm
    have h_branch : vA - vB = (NonOrderedField.sq Rg * Y_C) * iA := by
      have hv_iA : Rg * iA = v_mid :=
        (NonOrderedField.eq_div_iff_mul_eq hRg).mp hiA
      rw [hvAvB, ← hv_iA]
      unfold NonOrderedField.sq
      calc (Rg * Y_C) * (Rg * iA)
        _ = ((Rg * Y_C) * Rg) * iA := (NonOrderedField.mul_assoc _ _ _).symm
        _ = (Rg * (Y_C * Rg)) * iA := by rw [NonOrderedField.mul_assoc Rg Y_C Rg]
        _ = (Rg * (Rg * Y_C)) * iA := by rw [NonOrderedField.mul_comm Y_C Rg]
        _ = ((Rg * Rg) * Y_C) * iA := by rw [← NonOrderedField.mul_assoc Rg Rg Y_C]
    exact ⟨hiAB, h_branch, hvmid_eq⟩
  · intro vA vB v_cm
    dsimp only
    let v_mid := (vA - vB) / (Rg * Y_C)
    have hRgYC_vmid : (Rg * Y_C) * v_mid = vA - vB :=
      NonOrderedField.mul_div_cancel_left (vA - vB) hRgYC
    have hkcl : (-vA) / Rg + vB / Rg + Y_C * v_mid = 0 := by
      apply NonOrderedField.eq_of_mul_left_cancel hRg
      rw [NonOrderedField.mul_zero, NonOrderedField.left_distrib, h_add_div,
          NonOrderedField.mul_div_cancel_left ((-vA) + vB) hRg,
          ← NonOrderedField.mul_assoc Rg Y_C v_mid, hRgYC_vmid,
          NonOrderedField.sub_def vA vB,
          NonOrderedField.add_add_add_comm (-vA) vB vA (-vB),
          NonOrderedField.neg_add_cancel vA,
          NonOrderedField.add_neg_cancel vB,
          NonOrderedField.zero_add]
      rfl
    have hiAB : v_mid / Rg + (-v_mid) / Rg = 0 := by
      rw [h_add_div, NonOrderedField.add_neg_cancel]
      exact h_zero_div
    have h_branch : vA - vB = (NonOrderedField.sq Rg * Y_C) * (v_mid / Rg) := by
      unfold NonOrderedField.sq
      calc vA - vB
        _ = (Rg * Y_C) * v_mid := hRgYC_vmid.symm
        _ = (Y_C * Rg) * (Rg * (v_mid / Rg)) := by
          rw [NonOrderedField.mul_comm Rg Y_C,
              NonOrderedField.mul_div_cancel_left v_mid hRg]
        _ = ((Y_C * Rg) * Rg) * (v_mid / Rg) := (NonOrderedField.mul_assoc _ _ _).symm
        _ = (Y_C * (Rg * Rg)) * (v_mid / Rg) := by rw [NonOrderedField.mul_assoc Y_C Rg Rg]
        _ = ((Rg * Rg) * Y_C) * (v_mid / Rg) := by rw [NonOrderedField.mul_comm Y_C (Rg * Rg)]
    have h_cm : (vA + v_cm) - (vB + v_cm) = vA - vB := by
      have hneg_add : -(vB + v_cm) = (-vB) + (-v_cm) := by
        apply Eq.symm
        apply NonOrderedField.eq_neg_of_add_eq_zero
        rw [NonOrderedField.add_add_add_comm vB v_cm (-vB) (-v_cm),
            NonOrderedField.add_neg_cancel vB,
            NonOrderedField.add_neg_cancel v_cm,
            NonOrderedField.zero_add]
        rfl
      rw [NonOrderedField.sub_def (vA + v_cm) (vB + v_cm), hneg_add,
          NonOrderedField.add_add_add_comm vA v_cm (-vB) (-v_cm),
          NonOrderedField.add_neg_cancel v_cm,
          NonOrderedField.add_zero,
          ← NonOrderedField.sub_def]
    exact ⟨hkcl, hiAB, h_branch, h_cm⟩


/-! ### Theorem 186.28 (`T186.28`): Complementary Diode-BJT `V_BE(T)` Offset & Drift Cancellation -/

/-- Linear thermal PN-junction forward drop `V_BE(T) = V_BE0 - α_T * (T - T0)` (`~ -2 mV/K`). -/
def m186f_vbeTempLaw {F : Type u} [OrderedField F] (V_BE0 α_T T0 T : F) : F :=
  V_BE0 - α_T * (T - T0)

private theorem p186f_absLe_neg {F : Type u} [OrderedField F] {x B : F}
    (hx : m186f_absLe x B) : m186f_absLe (-x) B := by
  refine ⟨p186f_neg_le_neg hx.2, ?_⟩
  have h1 := p186f_neg_le_neg hx.1
  rw [neg_neg] at h1
  exact h1

private theorem p186f_absLe_add {F : Type u} [OrderedField F] {x y A B : F}
    (hx : m186f_absLe x A) (hy : m186f_absLe y B) :
    m186f_absLe (x + y) (A + B) := by
  refine ⟨?_, p186f_add_le_add hx.2 hy.2⟩
  rw [neg_add]
  exact p186f_add_le_add hx.1 hy.1

private theorem p186f_absLe_mul {F : Type u} [OrderedField F] {a b A B : F}
    (hA : (0 : F) ≤ A) (_hB : (0 : F) ≤ B)
    (ha : m186f_absLe a A) (hb : m186f_absLe b B) :
    m186f_absLe (a * b) (A * B) := by
  cases OrderedField.lt_trichotomy b 0 with
  | inl hb_neg =>
    have h_negb_nn : (0 : F) ≤ -b := le_of_lt (neg_pos_of_neg hb_neg)
    have h_negb_le_B : -b ≤ B := by
      have h1 := p186f_neg_le_neg hb.1
      rw [neg_neg] at h1
      exact h1
    have h_nega : m186f_absLe (-a) A := p186f_absLe_neg ha
    have h_up1 : a * b ≤ A * (-b) := by
      have hm := p186f_mul_le_mul_of_nonneg_right h_nega.2 h_negb_nn
      rw [neg_mul_neg] at hm
      exact hm
    have h_up2 : A * (-b) ≤ A * B :=
      p186f_mul_le_mul_of_nonneg_left h_negb_le_B hA
    have h_lo_pre : -(a * b) ≤ A * (-b) := by
      have hm := p186f_mul_le_mul_of_nonneg_right ha.2 h_negb_nn
      rw [mul_neg] at hm
      exact hm
    have h_lo1 : -(A * (-b)) ≤ a * b := by
      have hm := p186f_neg_le_neg h_lo_pre
      rw [neg_neg] at hm
      exact hm
    have h_lo2 : -(A * B) ≤ -(A * (-b)) := p186f_neg_le_neg h_up2
    exact ⟨p186f_le_trans h_lo2 h_lo1, p186f_le_trans h_up1 h_up2⟩
  | inr hrest =>
    have hb_nn : (0 : F) ≤ b := by
      cases hrest with
      | inl hb0 =>
        rw [hb0]
        exact le_refl 0
      | inr hb_pos => exact le_of_lt hb_pos
    have h_up1 : a * b ≤ A * b := p186f_mul_le_mul_of_nonneg_right ha.2 hb_nn
    have h_up2 : A * b ≤ A * B := p186f_mul_le_mul_of_nonneg_left hb.2 hA
    have h_lo1 : -(A * b) ≤ a * b := by
      have hm := p186f_mul_le_mul_of_nonneg_right ha.1 hb_nn
      rw [neg_mul] at hm
      exact hm
    have h_lo2 : -(A * B) ≤ -(A * b) := p186f_neg_le_neg h_up2
    exact ⟨p186f_le_trans h_lo2 h_lo1, p186f_le_trans h_up1 h_up2⟩

/-- **Theorem 186.28 (`m186_complementary_diode_bjt_vbe_offset_and_thermal_drift_exact_cancellation`)**:
    In a complementary Diamond / Push-Pull Follower (`V_mid_hi = V_in + V_D_pnp(T)`,
    `V_out = V_mid_hi - V_BE_npn(T)`) with `V_BE(T) = V_BE0 - α_T * (T - T0)` over `[OrderedField F]`:
    (a) Exact universal residual `V_out - V_in = (V_D0 - V_BE0) - (α_D - α_Q) * (T - T0)`; under
        matched complementary stock (`V_D0 = V_BE0`, `α_D = α_Q`), `V_out = V_in` **identically
        across all temperatures `T : F`** (`0` DC offset and `0` thermal drift vs single-follower
        drift `α_Q * (T2 - T1)`), and
    (b) Under finite lot mismatch `|V_D0 - V_BE0| ≤ ε_V`, slope mismatch `|α_D - α_Q| ≤ ε_α`,
        and temperature excursion `|T - T0| ≤ ΔT_max`, `|V_out - V_in| ≤ ε_V + ε_α * ΔT_max`
        in one shot without calibration or iteration. -/
theorem m186_complementary_diode_bjt_vbe_offset_and_thermal_drift_exact_cancellation
    {F : Type u} [OrderedField F]
    (V_in T0 V_D0 V_BE0 α_D α_Q : F) :
    (∀ T : F,
      let V_mid_hi := V_in + m186f_vbeTempLaw V_D0 α_D T0 T
      let V_out := V_mid_hi - m186f_vbeTempLaw V_BE0 α_Q T0 T
      V_out - V_in = (V_D0 - V_BE0) - (α_D - α_Q) * (T - T0)) ∧
    (V_D0 = V_BE0 → α_D = α_Q →
      (∀ T : F,
        (V_in + m186f_vbeTempLaw V_D0 α_D T0 T) - m186f_vbeTempLaw V_BE0 α_Q T0 T = V_in) ∧
      (∀ T1 T2 : F,
        (V_in - m186f_vbeTempLaw V_BE0 α_Q T0 T2) -
          (V_in - m186f_vbeTempLaw V_BE0 α_Q T0 T1) = α_Q * (T2 - T1))) ∧
    (∀ (T ε_V ε_α ΔT_max : F),
      (0 : F) ≤ ε_V → (0 : F) ≤ ε_α → (0 : F) ≤ ΔT_max →
      m186f_absLe (V_D0 - V_BE0) ε_V →
      m186f_absLe (α_D - α_Q) ε_α →
      m186f_absLe (T - T0) ΔT_max →
      m186f_absLe
        (((V_in + m186f_vbeTempLaw V_D0 α_D T0 T) - m186f_vbeTempLaw V_BE0 α_Q T0 T) - V_in)
        (ε_V + ε_α * ΔT_max)) := by
  have h_res : ∀ T : F,
      ((V_in + m186f_vbeTempLaw V_D0 α_D T0 T) - m186f_vbeTempLaw V_BE0 α_Q T0 T) - V_in =
      (V_D0 - V_BE0) - (α_D - α_Q) * (T - T0) := by
    intro T
    unfold m186f_vbeTempLaw
    let d := T - T0
    show ((V_in + (V_D0 - α_D * d)) - (V_BE0 - α_Q * d)) - V_in =
         (V_D0 - V_BE0) - (α_D - α_Q) * d
    have h1 :
        ((V_in + (V_D0 - α_D * d)) - (V_BE0 - α_Q * d)) - V_in =
        (V_D0 - α_D * d) - (V_BE0 - α_Q * d) := by
      rw [sub_eq_add_neg (V_in + (V_D0 - α_D * d)),
          add_assoc V_in (V_D0 - α_D * d) (-(V_BE0 - α_Q * d)),
          add_comm V_in _,
          p186f_add_sub_cancel_right,
          ← sub_eq_add_neg]
    rw [h1, sub_mul α_D α_Q d]
    calc (V_D0 - α_D * d) - (V_BE0 - α_Q * d)
      _ = (V_D0 + (-(α_D * d))) + ((-V_BE0) + α_Q * d) := by
        rw [sub_eq_add_neg (V_D0 - α_D * d) (V_BE0 - α_Q * d),
            sub_eq_add_neg V_D0 (α_D * d),
            sub_eq_add_neg V_BE0 (α_Q * d),
            neg_add, neg_neg]
      _ = (V_D0 + (-V_BE0)) + ((-(α_D * d)) + α_Q * d) :=
        add_add_add_comm V_D0 (-(α_D * d)) (-V_BE0) (α_Q * d)
      _ = (V_D0 - V_BE0) - (α_D * d - α_Q * d) := by
        rw [← sub_eq_add_neg V_D0 V_BE0,
            sub_eq_add_neg (V_D0 - V_BE0),
            sub_eq_add_neg (α_D * d) (α_Q * d),
            neg_add, neg_neg]
  refine ⟨h_res, ?_, ?_⟩
  · intro hV hα
    refine ⟨?_, ?_⟩
    · intro T
      apply NonOrderedField.sub_eq_zero_iff.mp
      rw [h_res T, hV, hα, sub_self, sub_self, zero_mul, sub_zero]
    · intro T1 T2
      unfold m186f_vbeTempLaw
      calc (V_in - (V_BE0 - α_Q * (T2 - T0))) - (V_in - (V_BE0 - α_Q * (T1 - T0)))
        _ = (V_BE0 - α_Q * (T1 - T0)) - (V_BE0 - α_Q * (T2 - T0)) :=
          p186f_sub_sub_sub_cancel_left V_in _ _
        _ = α_Q * (T2 - T0) - α_Q * (T1 - T0) :=
          p186f_sub_sub_sub_cancel_left V_BE0 _ _
        _ = α_Q * ((T2 - T0) - (T1 - T0)) := (mul_sub α_Q _ _).symm
        _ = α_Q * (T2 - T1) := by
          apply congrArg (fun u => α_Q * u)
          calc (T2 - T0) - (T1 - T0)
            _ = (T2 - T0) + (T0 - T1) := by
              rw [sub_eq_add_neg (T2 - T0) (T1 - T0),
                  sub_eq_add_neg T1 T0, neg_add, neg_neg,
                  add_comm (-T1) T0, ← sub_eq_add_neg T0 T1]
            _ = T2 - T1 := sub_add_sub_cancel T2 T0 T1
  · intro T ε_V ε_α ΔT_max _hεV hεα hΔT hV_b hα_b hT_b
    rw [h_res T, sub_eq_add_neg (V_D0 - V_BE0)]
    have h_prod : m186f_absLe ((α_D - α_Q) * (T - T0)) (ε_α * ΔT_max) :=
      p186f_absLe_mul hεα hΔT hα_b hT_b
    exact p186f_absLe_add hV_b (p186f_absLe_neg h_prod)


/-! ### Theorem 186.29 (`T186.29`): Emitter Degeneration & `β_nom`-Precompensated Stock Gain -/

/-- Exact emitter-degenerated BJT stage voltage gain `A_v(β) = -((β / (β + 1)) * (R_C / R_E))`. -/
def m186f_bjtDegeneratedGain {F : Type u} [OrderedField F] (R_C R_E β : F) : F :=
  -((β / (β + 1)) * (R_C / R_E))

/-- One-shot `β_nom`-precompensated stock collector resistance
    `R_C_pre = R_C_target * ((β_nom + 1) / β_nom)`. -/
def m186f_precompensatedCollectorRes {F : Type u} [OrderedField F] (R_C_target β_nom : F) : F :=
  R_C_target * ((β_nom + 1) / β_nom)

private theorem p186f_precomp_drift_identity {F : Type u} [OrderedField F]
    {R_C R_E β_nom b : F}
    (hRC : (0 : F) < R_C) (hRE : (0 : F) < R_E)
    (hβnom : (0 : F) < β_nom) (hb : (0 : F) < b) :
    (m186f_bjtDegeneratedGain (m186f_precompensatedCollectorRes R_C β_nom) R_E b -
      (-(R_C / R_E))) / (-(R_C / R_E)) =
    (b - β_nom) / (β_nom * (b + 1)) := by
  have hRatio_ne : R_C / R_E ≠ 0 := ne_of_gt (p186f_div_pos hRC hRE)
  have hA_ne : -(R_C / R_E) ≠ 0 := by
    intro h0
    have h1 : -(-(R_C / R_E)) = -(0 : F) := congrArg Neg.neg h0
    rw [neg_neg, neg_zero] at h1
    exact hRatio_ne h1
  have hβnom_ne : β_nom ≠ 0 := ne_of_gt hβnom
  have hb1_ne : b + 1 ≠ 0 := ne_of_gt (add_pos hb OrderedField.zero_lt_one)
  have hden_ne : β_nom * (b + 1) ≠ 0 := NonOrderedField.mul_ne_zero hβnom_ne hb1_ne
  have h_pre_ratio :
      m186f_precompensatedCollectorRes R_C β_nom / R_E =
      ((β_nom + 1) / β_nom) * (R_C / R_E) := by
    unfold m186f_precompensatedCollectorRes
    rw [div_eq_mul_inv (R_C * ((β_nom + 1) / β_nom)) R_E,
        mul_comm R_C ((β_nom + 1) / β_nom),
        mul_assoc ((β_nom + 1) / β_nom) R_C (inv R_E),
        ← div_eq_mul_inv R_C R_E]
  apply p186f_nof_div_eq_of_mul_eq hA_ne
  unfold m186f_bjtDegeneratedGain
  rw [h_pre_ratio]
  apply NonOrderedField.eq_of_mul_left_cancel hden_ne
  have h_lhs :
      (β_nom * (b + 1)) * ((-(R_C / R_E)) * ((b - β_nom) / (β_nom * (b + 1)))) =
      (-(b - β_nom)) * (R_C / R_E) := by
    calc (β_nom * (b + 1)) * ((-(R_C / R_E)) * ((b - β_nom) / (β_nom * (b + 1))))
      _ = (β_nom * (b + 1)) * (-(((b - β_nom) / (β_nom * (b + 1))) * (R_C / R_E))) := by
        rw [neg_mul, mul_comm (R_C / R_E) _]
      _ = -(((β_nom * (b + 1)) * ((b - β_nom) / (β_nom * (b + 1)))) * (R_C / R_E)) := by
        rw [mul_neg, mul_assoc (β_nom * (b + 1)) _ (R_C / R_E)]
      _ = -((b - β_nom) * (R_C / R_E)) := by
        rw [NonOrderedField.mul_div_cancel_left (b - β_nom) hden_ne]
      _ = (-(b - β_nom)) * (R_C / R_E) := (neg_mul (b - β_nom) (R_C / R_E)).symm
  have h_rhs1 :
      (β_nom * (b + 1)) * (-((b / (b + 1)) * (((β_nom + 1) / β_nom) * (R_C / R_E)))) =
      (-(b * (β_nom + 1))) * (R_C / R_E) := by
    calc (β_nom * (b + 1)) * (-((b / (b + 1)) * (((β_nom + 1) / β_nom) * (R_C / R_E))))
      _ = -(((β_nom * (b + 1)) * ((b / (b + 1)) * ((β_nom + 1) / β_nom))) * (R_C / R_E)) := by
        rw [mul_neg,
            ← mul_assoc (b / (b + 1)) ((β_nom + 1) / β_nom) (R_C / R_E),
            ← mul_assoc (β_nom * (b + 1)) _ (R_C / R_E)]
      _ = (-(b * (β_nom + 1))) * (R_C / R_E) := by
        rw [← neg_mul]
        apply congrArg (fun u => (-u) * (R_C / R_E))
        calc (β_nom * (b + 1)) * ((b / (b + 1)) * ((β_nom + 1) / β_nom))
          _ = ((b + 1) * β_nom) * ((b / (b + 1)) * ((β_nom + 1) / β_nom)) := by
            rw [mul_comm β_nom (b + 1)]
          _ = ((b + 1) * (b / (b + 1))) * (β_nom * ((β_nom + 1) / β_nom)) :=
            NonOrderedField.mul_mul_mul_comm (b + 1) β_nom (b / (b + 1)) ((β_nom + 1) / β_nom)
          _ = b * (β_nom + 1) := by
            rw [NonOrderedField.mul_div_cancel_left b hb1_ne,
                NonOrderedField.mul_div_cancel_left (β_nom + 1) hβnom_ne]
  rw [h_lhs, sub_eq_add_neg _ (-(R_C / R_E)), neg_neg, mul_add, h_rhs1, ← add_mul]
  apply congrArg (fun u => u * (R_C / R_E))
  calc -(b - β_nom)
    _ = (-b) + β_nom := by rw [sub_eq_add_neg, neg_add, neg_neg]
    _ = (-(b * β_nom) + b * β_nom) + ((-b) + β_nom) := by
      rw [neg_add_cancel (b * β_nom), zero_add]
    _ = ((-(b * β_nom)) + (-b)) + (b * β_nom + β_nom) :=
      add_add_add_comm (-(b * β_nom)) (b * β_nom) (-b) β_nom
    _ = (-(b * (β_nom + 1))) + β_nom * (b + 1) := by
      rw [mul_add b β_nom 1, mul_one, neg_add,
          mul_add β_nom b 1, mul_one, mul_comm β_nom b]

/-- **Theorem 186.29 (`m186_emitter_degeneration_and_precompensated_stock_resistor_beta_immunity`)**:
    For a real COTS BJT amplifier (`I_C = β * I_B`, `I_E = I_B + I_C`, `β > 0`) with stock
    collector resistor `R_C > 0` and emitter-degeneration resistor `R_E > 0` over `[OrderedField F]`:
    (a) Directly from KCL/Ohm (`V_in = R_E * I_E`, `V_out = -(R_C * I_C)`), `I_E = (β + 1) * I_B`,
        `V_out / V_in = -((β / (β + 1)) * (R_C / R_E))`, and fractional error from `A_ideal = -(R_C / R_E)`
        is `1 / (β + 1)` (`< 1 / 200` at `β = 200`);
    (b) One-shot `β_nom` pre-compensation `R_C_pre = R_C * ((β_nom + 1) / β_nom)` achieves exact
        ZERO error at `β = β_nom`, exact relative drift `(β - β_nom) / (β_nom * (β + 1))`, and
        strictly `< 1 / 300` (`0.33%`) gain error across the entire `3:1` spread
        `β ∈ [100, 300]` around `β_nom = 150`. -/
theorem m186_emitter_degeneration_and_precompensated_stock_resistor_beta_immunity
    {F : Type u} [OrderedField F]
    (R_C R_E β : F)
    (hRC : (0 : F) < R_C) (hRE : (0 : F) < R_E) (hβ : (0 : F) < β) :
    let A_ideal := -(R_C / R_E)
    ((∀ (I_B I_C I_E V_in V_out : F),
        I_C = β * I_B →
        I_E = I_B + I_C →
        V_in = R_E * I_E →
        V_out = -(R_C * I_C) →
        V_in ≠ 0 →
        I_E = (β + 1) * I_B ∧
        V_out / V_in = m186f_bjtDegeneratedGain R_C R_E β) ∧
     (A_ideal - m186f_bjtDegeneratedGain R_C R_E β) / A_ideal = 1 / (β + 1) ∧
     1 / (m186f_ofNat (F := F) 200 + 1) < 1 / m186f_ofNat (F := F) 200) ∧
    ((∀ (β_nom : F), (0 : F) < β_nom →
        let R_C_pre := m186f_precompensatedCollectorRes R_C β_nom
        m186f_bjtDegeneratedGain R_C_pre R_E β_nom = A_ideal ∧
        (m186f_bjtDegeneratedGain R_C_pre R_E β - A_ideal) / A_ideal =
          (β - β_nom) / (β_nom * (β + 1))) ∧
     (∀ β_cur : F,
        m186f_ofNat (F := F) 100 ≤ β_cur →
        β_cur ≤ m186f_ofNat (F := F) 300 →
        let β_nom := m186f_ofNat (F := F) 150
        let R_C_pre := m186f_precompensatedCollectorRes R_C β_nom
        m186f_absLt ((β_cur - β_nom) / (β_nom * (β_cur + 1))) (1 / m186f_ofNat (F := F) 300) ∧
        m186f_absLt
          ((m186f_bjtDegeneratedGain R_C_pre R_E β_cur - A_ideal) / A_ideal)
          (1 / m186f_ofNat (F := F) 300))) := by
  intro A_ideal
  have hRE_ne : R_E ≠ 0 := ne_of_gt hRE
  have hβ1_pos : (0 : F) < β + 1 := add_pos hβ OrderedField.zero_lt_one
  have hβ1_ne : β + 1 ≠ 0 := ne_of_gt hβ1_pos
  have hRatio_ne : R_C / R_E ≠ 0 := ne_of_gt (p186f_div_pos hRC hRE)
  have hAideal_ne : A_ideal ≠ 0 := by
    intro h0
    have h1 : -(-(R_C / R_E)) = -(0 : F) := congrArg Neg.neg h0
    rw [neg_neg, neg_zero] at h1
    exact hRatio_ne h1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro I_B I_C I_E V_in V_out hIC hIE hVin hVout hVin_ne
    have hIE_law : I_E = (β + 1) * I_B := by
      rw [hIE, hIC, add_mul, one_mul, add_comm]
    refine ⟨hIE_law, ?_⟩
    apply p186f_nof_div_eq_of_mul_eq hVin_ne
    unfold m186f_bjtDegeneratedGain
    rw [hVin, hVout, hIE_law, hIC, mul_neg]
    apply congrArg Neg.neg
    calc (R_E * ((β + 1) * I_B)) * ((β / (β + 1)) * (R_C / R_E))
      _ = ((R_E * (R_C / R_E)) * ((β + 1) * (β / (β + 1)))) * I_B := by
        calc (R_E * ((β + 1) * I_B)) * ((β / (β + 1)) * (R_C / R_E))
          _ = ((R_E * (β + 1)) * I_B) * ((R_C / R_E) * (β / (β + 1))) := by
            rw [← mul_assoc R_E (β + 1) I_B, mul_comm (β / (β + 1)) (R_C / R_E)]
          _ = ((R_E * (β + 1)) * ((R_C / R_E) * (β / (β + 1)))) * I_B := by
            rw [mul_assoc (R_E * (β + 1)) I_B _,
                mul_comm I_B ((R_C / R_E) * (β / (β + 1))),
                ← mul_assoc (R_E * (β + 1)) _ I_B]
          _ = ((R_E * (R_C / R_E)) * ((β + 1) * (β / (β + 1)))) * I_B := by
            rw [NonOrderedField.mul_mul_mul_comm R_E (β + 1) (R_C / R_E) (β / (β + 1))]
      _ = (R_C * β) * I_B := by
        rw [NonOrderedField.mul_div_cancel_left R_C hRE_ne,
            NonOrderedField.mul_div_cancel_left β hβ1_ne]
      _ = R_C * (β * I_B) := mul_assoc R_C β I_B
  · apply p186f_nof_div_eq_of_mul_eq hAideal_ne
    unfold A_ideal m186f_bjtDegeneratedGain
    have h_lhs : (-(R_C / R_E)) * (1 / (β + 1)) = -((1 / (β + 1)) * (R_C / R_E)) := by
      rw [neg_mul, mul_comm (R_C / R_E) (1 / (β + 1))]
    rw [h_lhs, sub_eq_add_neg (-(R_C / R_E)), neg_neg]
    apply NonOrderedField.eq_of_mul_left_cancel hβ1_ne
    rw [mul_neg, mul_add, ← mul_assoc (β + 1) (1 / (β + 1)) _,
        NonOrderedField.mul_div_cancel_left 1 hβ1_ne, one_mul,
        mul_neg, ← mul_assoc (β + 1) (β / (β + 1)) _,
        NonOrderedField.mul_div_cancel_left β hβ1_ne,
        add_mul β 1 (R_C / R_E), one_mul, neg_add,
        add_comm (-(β * (R_C / R_E))) (-(R_C / R_E)),
        add_assoc (-(R_C / R_E)) (-(β * (R_C / R_E))) (β * (R_C / R_E)),
        neg_add_cancel, add_zero]
  · have h200 : (0 : F) < m186f_ofNat 200 := p186f_ofNat_succ_pos 199
    have h201 : (0 : F) < m186f_ofNat 200 + 1 := add_pos h200 OrderedField.zero_lt_one
    apply p186f_div_lt_div_of_lt h201 h200
    rw [one_mul, one_mul]
    have h1 : m186f_ofNat (F := F) 200 + 0 < m186f_ofNat 200 + 1 :=
      OrderedField.add_lt_add_left OrderedField.zero_lt_one (m186f_ofNat 200)
    rw [add_zero] at h1
    exact h1
  · intro β_nom hβnom
    have h_drift_nom := p186f_precomp_drift_identity hRC hRE hβnom hβnom
    have h_zero_nom :
        m186f_bjtDegeneratedGain (m186f_precompensatedCollectorRes R_C β_nom) R_E β_nom =
        A_ideal := by
      apply NonOrderedField.sub_eq_zero_iff.mp
      calc m186f_bjtDegeneratedGain (m186f_precompensatedCollectorRes R_C β_nom) R_E β_nom - A_ideal
        _ = A_ideal *
              ((m186f_bjtDegeneratedGain (m186f_precompensatedCollectorRes R_C β_nom) R_E β_nom -
                A_ideal) / A_ideal) :=
          (NonOrderedField.mul_div_cancel_left _ hAideal_ne).symm
        _ = A_ideal * ((β_nom - β_nom) / (β_nom * (β_nom + 1))) := by
          unfold A_ideal
          rw [h_drift_nom]
        _ = 0 := by rw [sub_self, div_eq_mul_inv, zero_mul, mul_zero]
    exact ⟨h_zero_nom, p186f_precomp_drift_identity hRC hRE hβnom hβ⟩
  · intro β_cur h100_le h_le_300
    have h100_pos : (0 : F) < m186f_ofNat 100 := p186f_ofNat_succ_pos 99
    have h150_pos : (0 : F) < m186f_ofNat 150 := p186f_ofNat_succ_pos 149
    have h300_pos : (0 : F) < m186f_ofNat 300 := p186f_ofNat_succ_pos 299
    have hβcur_pos : (0 : F) < β_cur := p186f_lt_of_lt_of_le h100_pos h100_le
    have hβcur1_pos : (0 : F) < β_cur + 1 := add_pos hβcur_pos OrderedField.zero_lt_one
    have hden_pos : (0 : F) < m186f_ofNat 150 * (β_cur + 1) :=
      OrderedField.mul_pos h150_pos hβcur1_pos
    have h300_eq : m186f_ofNat (F := F) 300 = 2 * m186f_ofNat 150 := by
      have hn : 2 * 150 = 300 := rfl
      rw [← p186f_ofNat_two, ← p186f_ofNat_mul 2 150, hn]
    have h_abs :
        m186f_absLt
          ((β_cur - m186f_ofNat 150) / (m186f_ofNat 150 * (β_cur + 1)))
          (1 / m186f_ofNat 300) := by
      refine ⟨?_, ?_⟩
      · have hneg_div : -(1 / m186f_ofNat (F := F) 300) = (-1) / m186f_ofNat 300 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
        rw [hneg_div]
        apply p186f_div_lt_div_of_lt h300_pos hden_pos
        apply p186f_lt_of_sub_pos
        have h_diff2 :
            (β_cur - m186f_ofNat 150) * m186f_ofNat 300 -
              ((-1) * (m186f_ofNat 150 * (β_cur + 1))) =
            m186f_ofNat 150 * ((2 * β_cur + β_cur) - m186f_ofNat 299) := by
          rw [neg_mul, one_mul, sub_eq_add_neg _ (-(m186f_ofNat 150 * (β_cur + 1))), neg_neg,
              h300_eq,
              ← mul_assoc (β_cur - m186f_ofNat 150) 2 (m186f_ofNat 150),
              mul_comm ((β_cur - m186f_ofNat 150) * 2) (m186f_ofNat 150),
              ← mul_add (m186f_ofNat 150)]
          apply congrArg (fun u => m186f_ofNat 150 * u)
          rw [mul_comm (β_cur - m186f_ofNat 150) 2, mul_sub 2 β_cur (m186f_ofNat 150),
              ← h300_eq]
          have h300_299 : m186f_ofNat (F := F) 300 = m186f_ofNat 299 + 1 := rfl
          calc 2 * β_cur - m186f_ofNat 300 + (β_cur + 1)
            _ = (2 * β_cur + ((-m186f_ofNat 299) + (-1))) + (β_cur + 1) := by
              rw [h300_299, sub_eq_add_neg (2 * β_cur), neg_add]
            _ = (2 * β_cur + β_cur) + (((-m186f_ofNat 299) + (-1)) + 1) :=
              add_add_add_comm (2 * β_cur) ((-m186f_ofNat 299) + (-1)) β_cur 1
            _ = (2 * β_cur + β_cur) - m186f_ofNat 299 := by
              rw [add_assoc (-m186f_ofNat 299) (-1) 1, neg_add_cancel 1, add_zero,
                  ← sub_eq_add_neg]
        rw [h_diff2]
        apply OrderedField.mul_pos h150_pos
        apply p186f_sub_pos_of_lt
        have h300_le_3b : m186f_ofNat 300 ≤ 2 * β_cur + β_cur := by
          have h2b : 2 * m186f_ofNat 100 ≤ 2 * β_cur :=
            p186f_mul_le_mul_of_nonneg_left h100_le (le_of_lt p186f_two_pos)
          have hsum : 2 * m186f_ofNat 100 + m186f_ofNat 100 ≤ 2 * β_cur + β_cur :=
            p186f_add_le_add h2b h100_le
          have h300_100 : 2 * m186f_ofNat (F := F) 100 + m186f_ofNat 100 = m186f_ofNat 300 := by
            have hn2 : 2 * 100 = 200 := rfl
            have hn3 : 200 + 100 = 300 := rfl
            rw [← p186f_ofNat_two, ← p186f_ofNat_mul 2 100, hn2, ← p186f_ofNat_add 200 100, hn3]
          rw [h300_100] at hsum
          exact hsum
        have h299_lt_300 : m186f_ofNat (F := F) 299 < m186f_ofNat 300 := by
          have h1 : m186f_ofNat (F := F) 299 + 0 < m186f_ofNat 299 + 1 :=
            OrderedField.add_lt_add_left OrderedField.zero_lt_one (m186f_ofNat 299)
          rw [add_zero] at h1
          exact h1
        exact p186f_lt_of_lt_of_le h299_lt_300 h300_le_3b
      · apply p186f_div_lt_div_of_lt hden_pos h300_pos
        rw [one_mul]
        apply p186f_lt_of_sub_pos
        have h_diff3 :
            m186f_ofNat 150 * (β_cur + 1) - (β_cur - m186f_ofNat 150) * m186f_ofNat 300 =
            m186f_ofNat 150 * (m186f_ofNat 301 - β_cur) := by
          rw [h300_eq,
              ← mul_assoc (β_cur - m186f_ofNat 150) 2 (m186f_ofNat 150),
              mul_comm ((β_cur - m186f_ofNat 150) * 2) (m186f_ofNat 150),
              ← mul_sub (m186f_ofNat 150)]
          apply congrArg (fun u => m186f_ofNat 150 * u)
          rw [mul_comm (β_cur - m186f_ofNat 150) 2, mul_sub 2 β_cur (m186f_ofNat 150),
              ← h300_eq, p186f_two_mul β_cur]
          have h301 : m186f_ofNat (F := F) 301 = m186f_ofNat 300 + 1 := rfl
          calc (β_cur + 1) - ((β_cur + β_cur) - m186f_ofNat 300)
            _ = (β_cur + 1) + ((-β_cur) + ((-β_cur) + m186f_ofNat 300)) := by
              rw [sub_eq_add_neg (β_cur + 1),
                  sub_eq_add_neg (β_cur + β_cur) (m186f_ofNat 300),
                  neg_add, neg_neg, neg_add,
                  add_assoc (-β_cur) (-β_cur) (m186f_ofNat 300)]
            _ = (β_cur + (-β_cur)) + (1 + ((-β_cur) + m186f_ofNat 300)) :=
              add_add_add_comm β_cur 1 (-β_cur) ((-β_cur) + m186f_ofNat 300)
            _ = m186f_ofNat 301 - β_cur := by
              rw [add_neg_cancel β_cur, zero_add,
                  add_comm (-β_cur) (m186f_ofNat 300),
                  ← add_assoc 1 (m186f_ofNat 300) (-β_cur),
                  add_comm 1 (m186f_ofNat 300),
                  ← h301, ← sub_eq_add_neg]
        rw [h_diff3]
        apply OrderedField.mul_pos h150_pos
        apply p186f_sub_pos_of_lt
        have h300_lt_301 : m186f_ofNat (F := F) 300 < m186f_ofNat 301 := by
          have h1 : m186f_ofNat (F := F) 300 + 0 < m186f_ofNat 300 + 1 :=
            OrderedField.add_lt_add_left OrderedField.zero_lt_one (m186f_ofNat 300)
          rw [add_zero] at h1
          exact h1
        exact p186f_lt_of_le_of_lt h_le_300 h300_lt_301
    have h_drift_cur := p186f_precomp_drift_identity hRC hRE h150_pos hβcur_pos
    refine ⟨h_abs, ?_⟩
    dsimp only
    rw [h_drift_cur]
    exact h_abs


/-! ### Theorem 186.30 (`T186.30`): 3-BJT Wilson / Beta-Helper Mirror Quadratic Error Suppression -/

/-- Naive 2-BJT current mirror transfer ratio `I_out / I_ref = β / (β + 2)`. -/
def m186f_naiveMirrorRatio {F : Type u} [OrderedField F] (β : F) : F :=
  β / (β + 2)

/-- Naive 2-BJT current mirror first-order fractional error `2 / (β + 2)`. -/
def m186f_naiveMirrorError {F : Type u} [OrderedField F] (β : F) : F :=
  2 / (β + 2)

/-- 3-BJT Wilson / Beta-Helper stock current mirror transfer ratio
    `I_out / I_ref = (β² + 2β) / (β² + 2β + 2)`. -/
def m186f_wilsonMirrorRatio {F : Type u} [OrderedField F] (β : F) : F :=
  (sq β + 2 * β) / (sq β + 2 * β + 2)

/-- 3-BJT Wilson / Beta-Helper stock current mirror quadratic fractional error
    `2 / (β² + 2β + 2)`. -/
def m186f_wilsonMirrorError {F : Type u} [OrderedField F] (β : F) : F :=
  2 / (sq β + 2 * β + 2)

/-- **Theorem 186.30 (`m186_wilson_beta_helper_current_mirror_quadratic_beta_error_suppression`)**:
    Constructively from nodal KCL and `I_C = β * I_B`, `I_E = I_B + I_C` (`β > 0`) over `[OrderedField F]`:
    (a) Naive 2-BJT mirror (`I_ref = I_C1 + I_B + I_B`, `I_out = β * I_B`) yields
        `I_out / I_ref = β / (β + 2)` with first-order linear error `1 - I_out / I_ref = 2 / (β + 2)`
        (`2 / 102` at `β = 100`);
    (b) 3-BJT Wilson / Beta-Helper stock mirror (`I_ref = I_C1 + I_B3`,
        `I_E3 = I_C2 + I_B12 + I_B12`, `I_out = β * I_B3`) yields
        `I_out / I_ref = (sq β + 2 * β) / (sq β + 2 * β + 2) = 1 - 2 / (sq β + 2 * β + 2)`,
        universally achieving `β * (2 / (sq β + 2 * β + 2)) < 2 / (β + 2)` (`> β×` suppression!),
        and at `β = 100` achieving `2 / 10202 < 2 / 10000` (`< 0.02%`) and `> 100×` accuracy
        improvement over the naive 2-BJT mirror with zero trim calibration. -/
theorem m186_wilson_beta_helper_current_mirror_quadratic_beta_error_suppression
    {F : Type u} [OrderedField F]
    (β : F) (hβ : (0 : F) < β) :
    ((∀ (I_ref I_B I_C1 I_out : F),
        I_C1 = β * I_B →
        I_out = β * I_B →
        I_ref = I_C1 + I_B + I_B →
        I_ref ≠ 0 →
        I_out / I_ref = m186f_naiveMirrorRatio β ∧
        1 - I_out / I_ref = m186f_naiveMirrorError β) ∧
     m186f_naiveMirrorError (m186f_ofNat (F := F) 100) = 2 / m186f_ofNat (F := F) 102) ∧
    ((∀ (I_ref I_B12 I_C1 I_C2 I_B3 I_E3 I_out : F),
        I_C1 = β * I_B12 →
        I_C2 = β * I_B12 →
        I_out = β * I_B3 →
        I_E3 = I_B3 + I_out →
        I_ref = I_C1 + I_B3 →
        I_E3 = I_C2 + I_B12 + I_B12 →
        I_ref ≠ 0 →
        I_out / I_ref = m186f_wilsonMirrorRatio β ∧
        1 - I_out / I_ref = m186f_wilsonMirrorError β) ∧
     m186f_wilsonMirrorRatio β = 1 - m186f_wilsonMirrorError β ∧
     (0 : F) < m186f_wilsonMirrorError β ∧
     m186f_wilsonMirrorError β < m186f_naiveMirrorError β ∧
     β * m186f_wilsonMirrorError β < m186f_naiveMirrorError β ∧
     m186f_wilsonMirrorError (m186f_ofNat (F := F) 100) = 2 / m186f_ofNat (F := F) 10202 ∧
     m186f_wilsonMirrorError (m186f_ofNat (F := F) 100) < 2 / m186f_ofNat (F := F) 10000 ∧
     m186f_ofNat (F := F) 100 * m186f_wilsonMirrorError (m186f_ofNat (F := F) 100) <
       m186f_naiveMirrorError (m186f_ofNat (F := F) 100)) := by
  have h2_pos : (0 : F) < 2 := p186f_two_pos
  have hβ2_pos : (0 : F) < β + 2 := add_pos hβ h2_pos
  have hβ2_ne : β + 2 ≠ 0 := ne_of_gt hβ2_pos
  have hsqβ_pos : (0 : F) < sq β := OrderedField.mul_pos hβ hβ
  have h2β_pos : (0 : F) < 2 * β := OrderedField.mul_pos h2_pos hβ
  have hdenW_pos : (0 : F) < sq β + 2 * β + 2 :=
    add_pos (add_pos hsqβ_pos h2β_pos) h2_pos
  have hdenW_ne : sq β + 2 * β + 2 ≠ 0 := ne_of_gt hdenW_pos
  have h_wilson_decomp : m186f_wilsonMirrorRatio β = 1 - m186f_wilsonMirrorError β := by
    unfold m186f_wilsonMirrorRatio m186f_wilsonMirrorError
    apply p186f_nof_div_eq_of_mul_eq hdenW_ne
    rw [mul_sub, mul_one, NonOrderedField.mul_div_cancel_left 2 hdenW_ne,
        p186f_add_sub_cancel_right]
  have h_univ_quad : ∀ (b : F), (0 : F) < b →
      b * m186f_wilsonMirrorError b < m186f_naiveMirrorError b := by
    intro b hb
    unfold m186f_wilsonMirrorError m186f_naiveMirrorError
    have hb2_pos : (0 : F) < b + 2 := add_pos hb h2_pos
    have hdw_pos : (0 : F) < sq b + 2 * b + 2 :=
      add_pos (add_pos (OrderedField.mul_pos hb hb) (OrderedField.mul_pos h2_pos hb)) h2_pos
    have h_bmul : b * (2 / (sq b + 2 * b + 2)) = (2 * b) / (sq b + 2 * b + 2) := by
      rw [div_eq_mul_inv, ← mul_assoc b 2 _, mul_comm b 2, ← div_eq_mul_inv]
    rw [h_bmul]
    apply p186f_div_lt_div_of_lt hdw_pos hb2_pos
    unfold sq
    calc (2 * b) * (b + 2)
      _ = 2 * (b * b + 2 * b) := by
        rw [mul_assoc 2 b (b + 2), mul_add b b 2, mul_comm b 2]
      _ = 2 * (b * b + 2 * b) + 0 := (add_zero _).symm
      _ < 2 * (b * b + 2 * b) + 2 * 2 :=
        OrderedField.add_lt_add_left (OrderedField.mul_pos h2_pos h2_pos) _
      _ = 2 * (b * b + 2 * b + 2) := (mul_add 2 (b * b + 2 * b) 2).symm
  refine ⟨⟨?_, ?_⟩, ⟨?_, h_wilson_decomp, p186f_div_pos h2_pos hdenW_pos, ?_, h_univ_quad β hβ, ?_, ?_, ?_⟩⟩
  · intro I_ref I_B I_C1 I_out hIC1 hIout hIref hIref_ne
    have hIref_law : I_ref = (β + 2) * I_B := by
      rw [hIref, hIC1, add_assoc (β * I_B) I_B I_B, ← p186f_two_mul I_B,
          ← add_mul β 2 I_B]
    have h_ratio : I_out / I_ref = m186f_naiveMirrorRatio β := by
      apply p186f_nof_div_eq_of_mul_eq hIref_ne
      unfold m186f_naiveMirrorRatio
      rw [hIref_law, hIout,
          mul_comm (β + 2) I_B,
          mul_assoc I_B (β + 2) (β / (β + 2)),
          NonOrderedField.mul_div_cancel_left β hβ2_ne,
          mul_comm I_B β]
    refine ⟨h_ratio, ?_⟩
    rw [h_ratio]
    unfold m186f_naiveMirrorRatio m186f_naiveMirrorError
    apply Eq.symm
    apply p186f_nof_div_eq_of_mul_eq hβ2_ne
    rw [mul_sub, mul_one, NonOrderedField.mul_div_cancel_left β hβ2_ne,
        add_comm β 2, p186f_add_sub_cancel_right]
  · unfold m186f_naiveMirrorError
    have h102 : m186f_ofNat (F := F) 100 + 2 = m186f_ofNat 102 := by
      have hn : 100 + 2 = 102 := rfl
      rw [← p186f_ofNat_two, ← p186f_ofNat_add 100 2, hn]
    rw [h102]
  · intro I_ref I_B12 I_C1 I_C2 I_B3 I_E3 I_out hIC1 hIC2 hIout hIE3 hIref hNode hIref_ne
    have hIE3_b3 : I_E3 = (β + 1) * I_B3 := by
      rw [hIE3, hIout, add_comm I_B3 (β * I_B3), add_mul β 1 I_B3, one_mul]
    have hNode_b12 : I_E3 = (β + 2) * I_B12 := by
      rw [hNode, hIC2, add_assoc (β * I_B12) I_B12 I_B12, ← p186f_two_mul I_B12,
          ← add_mul β 2 I_B12]
    have h_link : (β + 1) * I_B3 = (β + 2) * I_B12 := by
      rw [← hIE3_b3, hNode_b12]
    have h_scaled_ref : (β + 2) * I_ref = (sq β + 2 * β + 2) * I_B3 := by
      calc (β + 2) * I_ref
        _ = (β + 2) * (β * I_B12 + I_B3) := by rw [hIref, hIC1]
        _ = β * ((β + 2) * I_B12) + (β + 2) * I_B3 := by
          rw [mul_add (β + 2) (β * I_B12) I_B3,
              ← mul_assoc (β + 2) β I_B12,
              mul_comm (β + 2) β,
              mul_assoc β (β + 2) I_B12]
        _ = β * ((β + 1) * I_B3) + (β + 2) * I_B3 := by rw [← h_link]
        _ = (β * (β + 1) + (β + 2)) * I_B3 := by
          rw [← mul_assoc β (β + 1) I_B3, ← add_mul]
        _ = (sq β + 2 * β + 2) * I_B3 := by
          apply congrArg (fun u => u * I_B3)
          unfold sq
          rw [mul_add β β 1, mul_one, ← add_assoc (β * β + β) β 2,
              add_assoc (β * β) β β, ← p186f_two_mul β]
    have h_scaled_out : (β + 2) * I_out = (β + 2) * (β * I_B3) := by rw [hIout]
    have h_ratio : I_out / I_ref = m186f_wilsonMirrorRatio β := by
      apply p186f_nof_div_eq_of_mul_eq hIref_ne
      unfold m186f_wilsonMirrorRatio
      apply NonOrderedField.eq_of_mul_left_cancel hβ2_ne
      rw [← mul_assoc (β + 2) I_ref _, h_scaled_ref, h_scaled_out,
          mul_comm (sq β + 2 * β + 2) I_B3,
          mul_assoc I_B3 (sq β + 2 * β + 2) _,
          NonOrderedField.mul_div_cancel_left (sq β + 2 * β) hdenW_ne]
      calc I_B3 * (sq β + 2 * β)
        _ = (β * (β + 2)) * I_B3 := by
          rw [mul_comm I_B3 (sq β + 2 * β)]
          apply congrArg (fun u => u * I_B3)
          unfold sq
          rw [mul_add β β 2, mul_comm β 2]
        _ = (β + 2) * (β * I_B3) := by
          rw [mul_comm β (β + 2), mul_assoc (β + 2) β I_B3]
    refine ⟨h_ratio, ?_⟩
    rw [h_ratio, h_wilson_decomp,
        sub_eq_add_neg 1 (1 - m186f_wilsonMirrorError β),
        sub_eq_add_neg 1 (m186f_wilsonMirrorError β),
        neg_add, neg_neg,
        ← add_assoc 1 (-1) (m186f_wilsonMirrorError β),
        add_neg_cancel, zero_add]
  · unfold m186f_wilsonMirrorError m186f_naiveMirrorError
    apply p186f_div_lt_div_of_lt hdenW_pos hβ2_pos
    apply p186f_mul_lt_mul_of_pos_left _ h2_pos
    apply p186f_lt_of_sub_pos
    have h_diff : (sq β + 2 * β + 2) - (β + 2) = sq β + β := by
      calc (sq β + 2 * β + 2) - (β + 2)
        _ = ((sq β + β) + (β + 2)) - (β + 2) := by
          rw [p186f_two_mul β, ← add_assoc (sq β) β β, add_assoc (sq β + β) β 2]
        _ = sq β + β := p186f_add_sub_cancel_right (sq β + β) (β + 2)
    rw [h_diff]
    exact add_pos hsqβ_pos hβ
  · unfold m186f_wilsonMirrorError sq
    have h1 : m186f_ofNat (F := F) 100 * m186f_ofNat 100 = m186f_ofNat 10000 := by
      have hn : 100 * 100 = 10000 := rfl
      rw [← p186f_ofNat_mul 100 100, hn]
    have h2 : (2 : F) * m186f_ofNat 100 = m186f_ofNat 200 := by
      have hn : 2 * 100 = 200 := rfl
      rw [← p186f_ofNat_two, ← p186f_ofNat_mul 2 100, hn]
    have h3 : m186f_ofNat (F := F) 10000 + m186f_ofNat 200 + 2 = m186f_ofNat 10202 := by
      have hn1 : 10000 + 200 = 10200 := rfl
      have hn2 : 10200 + 2 = 10202 := rfl
      rw [← p186f_ofNat_add 10000 200, hn1, ← p186f_ofNat_two, ← p186f_ofNat_add 10200 2, hn2]
    rw [h1, h2, h3]
  · unfold m186f_wilsonMirrorError sq
    have h1 : m186f_ofNat (F := F) 100 * m186f_ofNat 100 = m186f_ofNat 10000 := by
      have hn : 100 * 100 = 10000 := rfl
      rw [← p186f_ofNat_mul 100 100, hn]
    have h2 : (2 : F) * m186f_ofNat 100 = m186f_ofNat 200 := by
      have hn : 2 * 100 = 200 := rfl
      rw [← p186f_ofNat_two, ← p186f_ofNat_mul 2 100, hn]
    rw [h1, h2]
    have h1e4_pos : (0 : F) < m186f_ofNat 10000 := p186f_ofNat_succ_pos 9999
    have h200_pos : (0 : F) < m186f_ofNat 200 := p186f_ofNat_succ_pos 199
    have h202_pos : (0 : F) < m186f_ofNat 200 + 2 := add_pos h200_pos h2_pos
    have h10202_pos : (0 : F) < m186f_ofNat 10000 + m186f_ofNat 200 + 2 :=
      add_pos (add_pos h1e4_pos h200_pos) h2_pos
    apply p186f_div_lt_div_of_lt h10202_pos h1e4_pos
    apply p186f_mul_lt_mul_of_pos_left _ h2_pos
    rw [add_assoc (m186f_ofNat 10000) (m186f_ofNat 200) 2]
    have hlt : m186f_ofNat (F := F) 10000 + 0 < m186f_ofNat 10000 + (m186f_ofNat 200 + 2) :=
      OrderedField.add_lt_add_left h202_pos (m186f_ofNat 10000)
    rw [add_zero] at hlt
    exact hlt
  · exact h_univ_quad (m186f_ofNat 100) (p186f_ofNat_succ_pos 99)

end M186PartFTransformerlessGyratorAndSemiconductorStock
-- END M186 PART F

-- BEGIN M186 PART G
section M186PartGUnconditionalStabilityAndDeadbeatDamping

/-! ## Part G (`T186.31–T186.35`): Unconditional Brune–Cayley Passivity Contraction,
    One-Shot Critical-Damping Discriminant Zeroing, Constant-Power-Load Zobel Stabilization,
    Adiabatic `K`-Step Rail Precharging & Flyback Inductive Turn-Off Clamp Ceiling

    Eliminates **Root Cause #7 of Iterative Circuit Design**:
    *Instability, Oscillation, Ringing, Negative-Resistance Bus Collapse, Inrush Brownout &
    Inductive Turn-Off Avalanche Blowup on First Power-On* — in stock Lean 4.15.0 (`Init`-only)
    with **ZERO axioms** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`). -/

/-! ### Private Constructive `OrderedField` & `ComplexExt` Algebraic / Order Toolkit (`p186g_*`) -/

private theorem p186g_two_pos {F : Type u} [OrderedField F] : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p186g_four_pos {F : Type u} [OrderedField F] : (0 : F) < 4 :=
  add_pos p186g_two_pos p186g_two_pos

private theorem p186g_two_ne_zero {F : Type u} [OrderedField F] : (2 : F) ≠ 0 :=
  ne_of_gt p186g_two_pos

private theorem p186g_two_mul {F : Type u} [OrderedField F] (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem p186g_four_eq_two_mul_two {F : Type u} [OrderedField F] : (4 : F) = 2 * 2 := by
  rw [p186g_two_mul 2]
  rfl

private theorem p186g_add_sub_cancel_left {F : Type u} [OrderedField F] (a b : F) :
    (a + b) - a = b := by
  calc (a + b) - a
    _ = (b + a) + (-a) := by rw [add_comm a b, sub_eq_add_neg]
    _ = b + (a + (-a)) := add_assoc b a (-a)
    _ = b + 0 := by rw [add_neg_cancel]
    _ = b := add_zero b

private theorem p186g_add_sub_cancel_right {F : Type u} [OrderedField F] (a b : F) :
    (a + b) - b = a := by
  rw [add_comm a b]
  exact p186g_add_sub_cancel_left b a

private theorem p186g_sub_add_cancel {F : Type u} [OrderedField F] (a b : F) :
    (a - b) + b = a := by
  calc (a - b) + b
    _ = a + ((-b) + b) := by rw [sub_eq_add_neg, add_assoc]
    _ = a + 0 := by rw [neg_add_cancel]
    _ = a := add_zero a

private theorem p186g_sub_sub_sub_cancel_right {F : Type u} [OrderedField F] (a b c : F) :
    (a - c) - (b - c) = a - b := by
  calc (a - c) - (b - c)
    _ = (a + (-c)) + ((-b) + c) := by
      rw [sub_eq_add_neg (a - c) (b - c), sub_eq_add_neg a c, sub_eq_add_neg b c,
          neg_add b (-c), neg_neg c]
    _ = (a + (-b)) + ((-c) + c) := add_add_add_comm a (-c) (-b) c
    _ = a - b := by rw [neg_add_cancel, add_zero, ← sub_eq_add_neg]

private theorem p186g_div_one {F : Type u} [OrderedField F] (x : F) : x / 1 = x := by
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  have h_inv1 : inv (1 : F) = 1 := by
    calc inv (1 : F)
      _ = 1 * inv (1 : F) := (one_mul (inv 1)).symm
      _ = 1 := mul_inv_cancel h1_ne
  rw [div_eq_mul_inv, h_inv1, mul_one]

private theorem p186g_add_lt_add_right {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

private theorem p186g_lt_iff_sub_pos {F : Type u} [OrderedField F] (a b : F) :
    a < b ↔ (0 : F) < b - a := by
  constructor
  · intro h
    have h1 : (-a) + a < (-a) + b := OrderedField.add_lt_add_left h (-a)
    rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
    exact h1
  · intro h
    have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left h a
    have hcancel : a + (b - a) = b := by
      rw [add_comm a (b - a)]
      exact p186g_sub_add_cancel b a
    rw [add_zero, hcancel] at h1
    exact h1

private theorem p186g_le_iff_sub_nonneg {F : Type u} [OrderedField F] (a b : F) :
    a ≤ b ↔ (0 : F) ≤ b - a := by
  constructor
  · intro h
    cases (le_iff_lt_or_eq a b).mp h with
    | inl hlt => exact le_of_lt ((p186g_lt_iff_sub_pos a b).mp hlt)
    | inr heq =>
      rw [heq, sub_self]
      exact le_refl 0
  · intro h
    cases (le_iff_lt_or_eq 0 (b - a)).mp h with
    | inl hpos => exact le_of_lt ((p186g_lt_iff_sub_pos a b).mpr hpos)
    | inr hz =>
      have hab : b = a := (NonOrderedField.sub_eq_zero_iff (K := F)).mp hz.symm
      rw [hab]
      exact le_refl a

private theorem p186g_le_trans {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply (p186g_le_iff_sub_nonneg a c).mpr
  rw [← sub_add_sub_cancel c b a]
  exact add_nonneg ((p186g_le_iff_sub_nonneg b c).mp hbc)
                   ((p186g_le_iff_sub_nonneg a b).mp hab)

private theorem p186g_lt_of_le_of_lt {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq => rw [heq]; exact hbc

private theorem p186g_lt_of_lt_of_le {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq => rw [← heq]; exact hab

private theorem p186g_not_lt_of_le {F : Type u} [OrderedField F] {a b : F}
    (hab : a ≤ b) : ¬ (b < a) := by
  intro hba
  exact OrderedField.lt_irrefl a (p186g_lt_of_le_of_lt hab hba)

private theorem p186g_mul_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl ha_pos =>
    cases (le_iff_lt_or_eq 0 b).mp hb with
    | inl hb_pos => exact le_of_lt (OrderedField.mul_pos ha_pos hb_pos)
    | inr hb0 =>
      rw [← hb0, mul_zero]
      exact le_refl 0
  | inr ha0 =>
    rw [← ha0, zero_mul]
    exact le_refl 0

private theorem p186g_pos_of_mul_pos_left {F : Type u} [OrderedField F] {k x : F}
    (hk : (0 : F) < k) (hkx : (0 : F) < k * x) : (0 : F) < x := by
  cases OrderedField.lt_trichotomy 0 x with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl hx0 =>
      rw [← hx0, mul_zero] at hkx
      exact False.elim (OrderedField.lt_irrefl 0 hkx)
    | inr hxneg =>
      have hnx : (0 : F) < -x := neg_pos_of_neg hxneg
      have hknx : (0 : F) < k * (-x) := OrderedField.mul_pos hk hnx
      rw [mul_neg] at hknx
      have hsum : (0 : F) < k * x + (-(k * x)) := add_pos hkx hknx
      rw [add_neg_cancel] at hsum
      exact False.elim (OrderedField.lt_irrefl 0 hsum)

private theorem p186g_nonneg_of_mul_nonneg_left {F : Type u} [OrderedField F] {k x : F}
    (hk : (0 : F) < k) (hkx : (0 : F) ≤ k * x) : (0 : F) ≤ x := by
  cases (le_iff_lt_or_eq 0 (k * x)).mp hkx with
  | inl hpos => exact le_of_lt (p186g_pos_of_mul_pos_left hk hpos)
  | inr hz =>
    have hx0 : x = 0 := by
      apply NonOrderedField.eq_of_mul_left_cancel (K := F) (ne_of_gt hk)
      rw [← hz, mul_zero]
    rw [hx0]
    exact le_refl 0

private theorem p186g_inv_pos {F : Type u} [OrderedField F] {a : F}
    (ha : (0 : F) < a) : (0 : F) < inv a := by
  have h_prod : a * inv a = 1 := mul_inv_cancel (ne_of_gt ha)
  have h_prod_pos : (0 : F) < a * inv a := by
    rw [h_prod]
    exact OrderedField.zero_lt_one
  exact p186g_pos_of_mul_pos_left ha h_prod_pos

private theorem p186g_div_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p186g_inv_pos hb)

private theorem p186g_div_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact p186g_mul_nonneg ha (le_of_lt (p186g_inv_pos hb))

private theorem p186g_mul_lt_mul_left_iff {F : Type u} [OrderedField F] {k a b : F}
    (hk : (0 : F) < k) : k * a < k * b ↔ a < b := by
  constructor
  · intro h
    have hsub : (0 : F) < k * (b - a) := by
      rw [mul_sub]
      exact (p186g_lt_iff_sub_pos (k * a) (k * b)).mp h
    exact (p186g_lt_iff_sub_pos a b).mpr (p186g_pos_of_mul_pos_left hk hsub)
  · intro h
    apply (p186g_lt_iff_sub_pos (k * a) (k * b)).mpr
    rw [← mul_sub]
    exact OrderedField.mul_pos hk ((p186g_lt_iff_sub_pos a b).mp h)

private theorem p186g_mul_le_mul_left_iff {F : Type u} [OrderedField F] {k a b : F}
    (hk : (0 : F) < k) : k * a ≤ k * b ↔ a ≤ b := by
  constructor
  · intro h
    have hsub : (0 : F) ≤ k * (b - a) := by
      rw [mul_sub]
      exact (p186g_le_iff_sub_nonneg (k * a) (k * b)).mp h
    exact (p186g_le_iff_sub_nonneg a b).mpr (p186g_nonneg_of_mul_nonneg_left hk hsub)
  · intro h
    apply (p186g_le_iff_sub_nonneg (k * a) (k * b)).mpr
    rw [← mul_sub]
    exact p186g_mul_nonneg (le_of_lt hk) ((p186g_le_iff_sub_nonneg a b).mp h)

private theorem p186g_div_le_iff_le_mul {F : Type u} [OrderedField F] {a b c : F}
    (hb : (0 : F) < b) : a / b ≤ c ↔ a ≤ b * c := by
  have hne : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hm : b * (a / b) ≤ b * c := (p186g_mul_le_mul_left_iff hb).mpr h
    rw [NonOrderedField.mul_div_cancel_left (K := F) a hne] at hm
    exact hm
  · intro h
    apply (p186g_mul_le_mul_left_iff hb).mp
    rw [NonOrderedField.mul_div_cancel_left (K := F) a hne]
    exact h

private theorem p186g_div_lt_iff_lt_mul {F : Type u} [OrderedField F] {a b c : F}
    (hb : (0 : F) < b) : a / b < c ↔ a < b * c := by
  have hne : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hm : b * (a / b) < b * c := (p186g_mul_lt_mul_left_iff hb).mpr h
    rw [NonOrderedField.mul_div_cancel_left (K := F) a hne] at hm
    exact hm
  · intro h
    apply (p186g_mul_lt_mul_left_iff hb).mp
    rw [NonOrderedField.mul_div_cancel_left (K := F) a hne]
    exact h

private theorem p186g_lt_div_iff_mul_lt {F : Type u} [OrderedField F] {a b c : F}
    (hc : (0 : F) < c) : a < b / c ↔ c * a < b := by
  have hne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm : c * a < c * (b / c) := (p186g_mul_lt_mul_left_iff hc).mpr h
    rw [NonOrderedField.mul_div_cancel_left (K := F) b hne] at hm
    exact hm
  · intro h
    apply (p186g_mul_lt_mul_left_iff hc).mp
    rw [NonOrderedField.mul_div_cancel_left (K := F) b hne]
    exact h

private theorem p186g_sq_sub_sq {F : Type u} [OrderedField F] (a b : F) :
    sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  calc a * a - b * b
    _ = (a * a - b * a) + (b * a - b * b) := (sub_add_sub_cancel (a * a) (b * a) (b * b)).symm
    _ = (a - b) * a + b * (a - b) := by
      rw [← sub_mul a b a, ← mul_sub b a b]
    _ = (a - b) * a + (a - b) * b := by
      rw [mul_comm b (a - b)]
    _ = (a - b) * (a + b) := (mul_add (a - b) a b).symm

private theorem p186g_sq_add {F : Type u} [OrderedField F] (a b : F) :
    sq (a + b) = sq a + 2 * (a * b) + sq b := by
  unfold sq
  calc (a + b) * (a + b)
    _ = a * a + a * b + b * a + b * b := NonOrderedField.bilinear_four_term_identity (K := F) a b a b
    _ = sq a + (a * b + a * b) + sq b := by
      unfold sq
      rw [mul_comm b a, add_assoc (a * a) (a * b) (a * b)]
    _ = sq a + 2 * (a * b) + sq b := by rw [← p186g_two_mul (a * b)]

private theorem p186g_sq_sub {F : Type u} [OrderedField F] (a b : F) :
    sq (a - b) = sq a - 2 * (a * b) + sq b := by
  rw [sub_eq_add_neg a b, p186g_sq_add a (-b)]
  have hnb : sq (-b) = sq b := by
    unfold sq
    exact neg_mul_neg b b
  rw [hnb, mul_neg, mul_neg, ← sub_eq_add_neg]

private theorem p186g_sq_lt_sq_iff_of_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : sq a < sq b ↔ a < b := by
  constructor
  · intro hsq
    have hprod : (0 : F) < (b - a) * (b + a) := by
      rw [← p186g_sq_sub_sq b a]
      exact (p186g_lt_iff_sub_pos (sq a) (sq b)).mp hsq
    cases (le_iff_lt_or_eq 0 (b + a)).mp (add_nonneg hb ha) with
    | inl hsum_pos =>
      rw [mul_comm (b - a) (b + a)] at hprod
      exact (p186g_lt_iff_sub_pos a b).mpr (p186g_pos_of_mul_pos_left hsum_pos hprod)
    | inr hsum0 =>
      rw [← hsum0, mul_zero] at hprod
      exact False.elim (OrderedField.lt_irrefl 0 hprod)
  · intro hlt
    have hsub_pos : (0 : F) < b - a := (p186g_lt_iff_sub_pos a b).mp hlt
    have hb_pos : (0 : F) < b := p186g_lt_of_le_of_lt ha hlt
    have hsum_pos : (0 : F) < b + a := add_pos_of_pos_of_nonneg hb_pos ha
    apply (p186g_lt_iff_sub_pos (sq a) (sq b)).mpr
    rw [p186g_sq_sub_sq b a]
    exact OrderedField.mul_pos hsub_pos hsum_pos

private theorem p186g_sq_le_sq_iff_of_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : sq a ≤ sq b ↔ a ≤ b := by
  constructor
  · intro hle
    cases OrderedField.lt_trichotomy a b with
    | inl hlt => exact le_of_lt hlt
    | inr hrest =>
      cases hrest with
      | inl heq => rw [heq]; exact le_refl b
      | inr hgt =>
        have hsq_gt : sq b < sq a := (p186g_sq_lt_sq_iff_of_nonneg hb ha).mpr hgt
        exact False.elim (p186g_not_lt_of_le hle hsq_gt)
  · intro hle
    cases (le_iff_lt_or_eq a b).mp hle with
    | inl hlt => exact le_of_lt ((p186g_sq_lt_sq_iff_of_nonneg ha hb).mpr hlt)
    | inr heq => rw [heq]; exact le_refl (sq b)

private theorem p186g_add_div {F : Type u} [OrderedField F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem p186g_sub_div {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem p186g_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]

private theorem p186g_div_self {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [div_eq_mul_inv]
  exact mul_inv_cancel ha

private theorem p186g_inv_mul {F : Type u} [OrderedField F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : inv (a * b) = inv a * inv b := by
  apply Eq.symm
  apply NonOrderedField.eq_inv_of_mul_eq_one (K := F)
  calc (a * b) * (inv a * inv b)
    _ = (a * inv a) * (b * inv b) := NonOrderedField.mul_mul_mul_comm (K := F) a b (inv a) (inv b)
    _ = 1 * 1 := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
    _ = 1 := one_mul 1


/-! ### Theorem 186.31 (`m186_brune_cayley_passive_stock_scattering_contraction_unconditional_stability`) -/

/-- Brune–Cayley Complex Scattering Reflection Coefficient
    `Γ(Z; R0) = (Z - R0) / (Z + R0)` of a 1-port driving-point impedance `Z : ComplexExt F`
    referenced to positive characteristic port resistance `R0 : F`. -/
def m186g_cayleyReflection {F : Type u} [OrderedField F]
    (R0 : F) (Z : ComplexExt F) : ComplexExt F :=
  (Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)

/-- Parallel 1-port impedance composition `(Z1 * Z2) / (Z1 + Z2)` over `ComplexExt F`. -/
def m186g_complexParallel {F : Type u} [OrderedField F]
    (Z1 Z2 : ComplexExt F) : ComplexExt F :=
  (Z1 * Z2) / (Z1 + Z2)

/-- Inductive AST of arbitrary series-parallel 1-port COTS stock networks over `ComplexExt F`. -/
inductive m186g_PassiveStockNet (F : Type u) : Type u
  | res : F → m186g_PassiveStockNet F
  | react : F → m186g_PassiveStockNet F
  | series : m186g_PassiveStockNet F → m186g_PassiveStockNet F → m186g_PassiveStockNet F
  | parallel : m186g_PassiveStockNet F → m186g_PassiveStockNet F → m186g_PassiveStockNet F

/-- Driving-point complex impedance evaluation of an inductive COTS stock tree. -/
def m186g_evalPassiveStockNet {F : Type u} [OrderedField F] :
    m186g_PassiveStockNet F → ComplexExt F
  | .res r => ComplexExt.ofReal r
  | .react x => ⟨0, x⟩
  | .series n1 n2 => m186g_evalPassiveStockNet n1 + m186g_evalPassiveStockNet n2
  | .parallel n1 n2 =>
    m186g_complexParallel (m186g_evalPassiveStockNet n1) (m186g_evalPassiveStockNet n2)

/-- Well-formed passive COTS stock predicate: every resistor is non-negative (`0 ≤ r`)
    and every parallel junction has non-vanishing loop-sum impedance `Z1 + Z2 ≠ 0`. -/
def m186g_wfPassiveStockNet {F : Type u} [OrderedField F] :
    m186g_PassiveStockNet F → Prop
  | .res r => (0 : F) ≤ r
  | .react _ => True
  | .series n1 n2 => m186g_wfPassiveStockNet n1 ∧ m186g_wfPassiveStockNet n2
  | .parallel n1 n2 =>
    m186g_wfPassiveStockNet n1 ∧
    m186g_wfPassiveStockNet n2 ∧
    (m186g_evalPassiveStockNet n1 + m186g_evalPassiveStockNet n2 ≠ ComplexExt.zero)

private theorem p186g_normSq_nonneg {F : Type u} [OrderedField F] (z : ComplexExt F) :
    (0 : F) ≤ ComplexExt.normSq z :=
  add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)

private theorem p186g_normSq_pos {F : Type u} [OrderedField F] {z : ComplexExt F}
    (hz : z ≠ ComplexExt.zero) : (0 : F) < ComplexExt.normSq z := by
  cases OrderedField.lt_trichotomy z.re 0 with
  | inl hlt =>
    have hne : z.re ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg z.im)
  | inr hrest =>
    cases hrest with
    | inl hre0 =>
      cases OrderedField.lt_trichotomy z.im 0 with
      | inl him_lt =>
        have hne : z.im ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ him_lt)
        exact add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero hne)
      | inr him_rest =>
        cases him_rest with
        | inl him0 => exact False.elim (hz (ComplexExt.ext hre0 him0))
        | inr him_gt =>
          exact add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero (ne_of_gt him_gt))
    | inr hgt =>
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hgt)) (sq_nonneg z.im)

private theorem p186g_normSq_one {F : Type u} [OrderedField F] :
    ComplexExt.normSq (ComplexExt.one : ComplexExt F) = 1 := by
  show sq (1 : F) + sq (0 : F) = 1
  unfold sq
  rw [one_mul, mul_zero, add_zero]

private theorem p186g_normSq_mul {F : Type u} [OrderedField F] (z w : ComplexExt F) :
    ComplexExt.normSq (z * w) = ComplexExt.normSq z * ComplexExt.normSq w := by
  show sq (z.re * w.re - z.im * w.im) + sq (z.re * w.im + z.im * w.re) =
       (sq z.re + sq z.im) * (sq w.re + sq w.im)
  let a := z.re
  let b := z.im
  let c := w.re
  let d := w.im
  have h1 : sq (a * c - b * d) = sq (a * c) - 2 * ((a * c) * (b * d)) + sq (b * d) :=
    p186g_sq_sub (a * c) (b * d)
  have h2 : sq (a * d + b * c) = sq (a * d) + 2 * ((a * d) * (b * c)) + sq (b * c) :=
    p186g_sq_add (a * d) (b * c)
  have hcross : (a * d) * (b * c) = (a * c) * (b * d) := by
    calc (a * d) * (b * c)
      _ = (a * b) * (d * c) := NonOrderedField.mul_mul_mul_comm (K := F) a d b c
      _ = (a * b) * (c * d) := by rw [mul_comm d c]
      _ = (a * c) * (b * d) := NonOrderedField.mul_mul_mul_comm (K := F) a b c d
  have hsq_mul : ∀ x y : F, sq (x * y) = sq x * sq y := by
    intro x y
    unfold sq
    exact NonOrderedField.mul_mul_mul_comm (K := F) x y x y
  rw [h1, h2, hcross, hsq_mul a c, hsq_mul b d, hsq_mul a d, hsq_mul b c]
  let X := sq a * sq c
  let Y := sq b * sq d
  let Z := sq a * sq d
  let W := sq b * sq c
  let M := (2 : F) * ((a * c) * (b * d))
  calc (X - M + Y) + (Z + M + W)
    _ = ((X - M) + (Z + M)) + (Y + W) := add_add_add_comm (X - M) Y (Z + M) W
    _ = (X + Z) + (Y + W) := by
      have hcancel : (X - M) + (Z + M) = X + Z := by
        calc (X - M) + (Z + M)
          _ = (X + (-M)) + (Z + M) := by rw [sub_eq_add_neg]
          _ = (X + Z) + ((-M) + M) := add_add_add_comm X (-M) Z M
          _ = (X + Z) + 0 := by rw [neg_add_cancel]
          _ = X + Z := add_zero (X + Z)
      rw [hcancel]
    _ = (sq a * sq c + sq a * sq d) + (sq b * sq c + sq b * sq d) := by
      rw [add_comm Y W]
    _ = (sq a + sq b) * (sq c + sq d) := by
      rw [← mul_add (sq a) (sq c) (sq d),
          ← mul_add (sq b) (sq c) (sq d),
          ← add_mul (sq a) (sq b) (sq c + sq d)]

private theorem p186g_normSq_div {F : Type u} [OrderedField F]
    (z : ComplexExt F) {w : ComplexExt F} (hw : w ≠ ComplexExt.zero) :
    ComplexExt.normSq (z / w) = ComplexExt.normSq z / ComplexExt.normSq w := by
  have h_prod : w * ComplexExt.inv w = ComplexExt.one :=
    NonOrderedField.mul_inv_cancel (K := ComplexExt F) hw
  have h_inv_norm : ComplexExt.normSq (ComplexExt.inv w) = inv (ComplexExt.normSq w) := by
    apply NonOrderedField.eq_inv_of_mul_eq_one (K := F)
    rw [← p186g_normSq_mul w (ComplexExt.inv w), h_prod]
    exact p186g_normSq_one
  show ComplexExt.normSq (z * ComplexExt.inv w) = ComplexExt.normSq z / ComplexExt.normSq w
  rw [p186g_normSq_mul z (ComplexExt.inv w), h_inv_norm, ← div_eq_mul_inv]

private theorem p186g_parallel_re_identity {F : Type u} [OrderedField F]
    (Z1 Z2 : ComplexExt F) :
    ((Z1 * Z2) / (Z1 + Z2)).re =
    (ComplexExt.normSq Z1 * Z2.re + ComplexExt.normSq Z2 * Z1.re) /
      ComplexExt.normSq (Z1 + Z2) := by
  let N := ComplexExt.normSq (Z1 + Z2)
  let r1 := Z1.re
  let x1 := Z1.im
  let r2 := Z2.re
  let x2 := Z2.im
  show (r1 * r2 - x1 * x2) * ((r1 + r2) / N) -
       (r1 * x2 + x1 * r2) * (-(x1 + x2) / N) =
       ((sq r1 + sq x1) * r2 + (sq r2 + sq x2) * r1) / N
  have h_neg_div : -(x1 + x2) / N = -((x1 + x2) / N) := by
    rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
  rw [h_neg_div, mul_neg, sub_eq_add_neg, neg_neg,
      p186g_mul_div_assoc, p186g_mul_div_assoc, ← p186g_add_div]
  apply congrArg (fun u => u / N)
  unfold sq
  calc (r1 * r2 - x1 * x2) * (r1 + r2) + (r1 * x2 + x1 * r2) * (x1 + x2)
    _ = ((r1 * r2) * r1 + (r1 * r2) * r2 - ((x1 * x2) * r1 + (x1 * x2) * r2)) +
        (((r1 * x2) * x1 + (r1 * x2) * x2) + ((x1 * r2) * x1 + (x1 * r2) * x2)) := by
      rw [sub_mul, mul_add (r1 * r2) r1 r2, mul_add (x1 * x2) r1 r2,
          add_mul (r1 * x2) (x1 * r2) (x1 + x2),
          mul_add (r1 * x2) x1 x2, mul_add (x1 * r2) x1 x2]
    _ = (((r1 * r1) * r2 + (r2 * r2) * r1) - ((x1 * x2) * r1 + (x1 * x2) * r2)) +
        (((x2 * x2) * r1 + (x1 * x1) * r2) + ((x1 * x2) * r1 + (x1 * x2) * r2)) := by
      have ha1 : (r1 * r2) * r1 = (r1 * r1) * r2 := by
        rw [mul_assoc r1 r2 r1, mul_comm r2 r1, ← mul_assoc r1 r1 r2]
      have ha2 : (r1 * r2) * r2 = (r2 * r2) * r1 := by
        rw [mul_assoc r1 r2 r2, mul_comm r1 (r2 * r2)]
      have hb1 : (r1 * x2) * x1 = (x1 * x2) * r1 := by
        rw [mul_comm r1 x2, mul_assoc x2 r1 x1, mul_comm r1 x1,
            ← mul_assoc x2 x1 r1, mul_comm x2 x1]
      have hb2 : (r1 * x2) * x2 = (x2 * x2) * r1 := by
        rw [mul_assoc r1 x2 x2, mul_comm r1 (x2 * x2)]
      have hc1 : (x1 * r2) * x1 = (x1 * x1) * r2 := by
        rw [mul_assoc x1 r2 x1, mul_comm r2 x1, ← mul_assoc x1 x1 r2]
      have hc2 : (x1 * r2) * x2 = (x1 * x2) * r2 := by
        rw [mul_assoc x1 r2 x2, mul_comm r2 x2, ← mul_assoc x1 x2 r2]
      rw [ha1, ha2, hb1, hb2, hc1, hc2]
      have hswap :
          ((x1 * x2) * r1 + (x2 * x2) * r1) + ((x1 * x1) * r2 + (x1 * x2) * r2) =
          ((x2 * x2) * r1 + (x1 * x1) * r2) + ((x1 * x2) * r1 + (x1 * x2) * r2) := by
        rw [add_comm ((x1 * x2) * r1) ((x2 * x2) * r1),
            add_add_add_comm ((x2 * x2) * r1) ((x1 * x2) * r1) ((x1 * x1) * r2) ((x1 * x2) * r2)]
      rw [hswap]
    _ = ((r1 * r1) * r2 + (r2 * r2) * r1) + ((x2 * x2) * r1 + (x1 * x1) * r2) := by
      let A := (r1 * r1) * r2 + (r2 * r2) * r1
      let B := (x1 * x2) * r1 + (x1 * x2) * r2
      let C := (x2 * x2) * r1 + (x1 * x1) * r2
      calc (A - B) + (C + B)
        _ = (A + (-B)) + (C + B) := by rw [sub_eq_add_neg]
        _ = (A + C) + ((-B) + B) := add_add_add_comm A (-B) C B
        _ = (A + C) + 0 := by rw [neg_add_cancel]
        _ = A + C := add_zero (A + C)
    _ = (r1 * r1 + x1 * x1) * r2 + (r2 * r2 + x2 * x2) * r1 := by
      rw [add_comm ((x2 * x2) * r1) ((x1 * x1) * r2),
          add_add_add_comm ((r1 * r1) * r2) ((r2 * r2) * r1) ((x1 * x1) * r2) ((x2 * x2) * r1),
          ← add_mul (r1 * r1) (x1 * x1) r2,
          ← add_mul (r2 * r2) (x2 * x2) r1]

/-- **Theorem 186.31 (`m186_brune_cayley_passive_stock_scattering_contraction_unconditional_stability`)**:
    **Unconditional Brune–Cayley Passive Stock Scattering Contraction (`|Γ|² ≤ 1` — Zero RHP Poles
    Under ANY Passive Load Without Iterative Nyquist Sweeps)**:
    Over `ComplexExt F` (`[OrderedField F]`, port reference resistance `R0 > 0`), for ANY driving-point
    impedance `Z : ComplexExt F` with non-negative real dissipation `0 ≤ Z.re`:
    (a) **Zero Termination Pole Singularity**: `Z + ComplexExt.ofReal R0 ≠ ComplexExt.zero`,
    (b) **Exact Cayley Power-Balance Identity**:
        `ComplexExt.normSq (Z + ComplexExt.ofReal R0) - ComplexExt.normSq (Z - ComplexExt.ofReal R0) = 4 * R0 * Z.re`,
    (c) **Unconditional Scattering Contraction & Lossless/Strictly-Passive Dichotomy**:
        `ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) ≤ 1`,
        with strict contraction `< 1 ↔ 0 < Z.re` and unitary reflection `= 1 ↔ Z.re = 0`,
    (d) **Structural Series-Parallel Passivity Closure**: `0 ≤ Z.re` is closed under series addition
        `Z1 + Z2`, parallel composition `(Z1 * Z2) / (Z1 + Z2)` (`Z1 + Z2 ≠ 0`), and structural
        induction over every well-formed passive COTS stock tree `m186g_PassiveStockNet F`! -/
theorem m186_brune_cayley_passive_stock_scattering_contraction_unconditional_stability
    {F : Type u} [OrderedField F] {R0 : F} (hR0 : (0 : F) < R0) :
    (∀ {Z : ComplexExt F}, (0 : F) ≤ Z.re →
      Z + ComplexExt.ofReal R0 ≠ ComplexExt.zero ∧
      ComplexExt.normSq (Z + ComplexExt.ofReal R0) -
        ComplexExt.normSq (Z - ComplexExt.ofReal R0) = 4 * R0 * Z.re ∧
      ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) ≤ 1 ∧
      (ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) < 1 ↔
        (0 : F) < Z.re) ∧
      (ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) = 1 ↔
        Z.re = 0)) ∧
    (∀ {Z1 Z2 : ComplexExt F}, (0 : F) ≤ Z1.re → (0 : F) ≤ Z2.re →
      (0 : F) ≤ (Z1 + Z2).re) ∧
    (∀ {Z1 Z2 : ComplexExt F}, (0 : F) ≤ Z1.re → (0 : F) ≤ Z2.re →
      Z1 + Z2 ≠ ComplexExt.zero →
      (0 : F) ≤ ((Z1 * Z2) / (Z1 + Z2)).re) ∧
    (∀ (net : m186g_PassiveStockNet F), m186g_wfPassiveStockNet net →
      (0 : F) ≤ (m186g_evalPassiveStockNet net).re ∧
      ComplexExt.normSq (m186g_cayleyReflection R0 (m186g_evalPassiveStockNet net)) ≤ 1) := by
  have h_cayley_id : ∀ Z : ComplexExt F,
      ComplexExt.normSq (Z + ComplexExt.ofReal R0) -
        ComplexExt.normSq (Z - ComplexExt.ofReal R0) = 4 * R0 * Z.re := by
    intro Z
    show (sq (Z.re + R0) + sq (Z.im + 0)) - (sq (Z.re - R0) + sq (Z.im - 0)) =
         (4 : F) * R0 * Z.re
    rw [add_zero Z.im, sub_zero Z.im]
    calc (sq (Z.re + R0) + sq Z.im) - (sq (Z.re - R0) + sq Z.im)
      _ = (sq (Z.re + R0) - sq (Z.re - R0)) + (sq Z.im - sq Z.im) := by
        rw [sub_add_sub_comm]
      _ = sq (Z.re + R0) - sq (Z.re - R0) := by
        rw [sub_self (sq Z.im), add_zero]
      _ = ((Z.re + R0) - (Z.re - R0)) * ((Z.re + R0) + (Z.re - R0)) :=
        p186g_sq_sub_sq (Z.re + R0) (Z.re - R0)
      _ = (2 * R0) * (2 * Z.re) := by
        have h_diff : (Z.re + R0) - (Z.re - R0) = 2 * R0 := by
          calc (Z.re + R0) - (Z.re - R0)
            _ = (Z.re + R0) + (-(Z.re + (-R0))) := by
              rw [sub_eq_add_neg, sub_eq_add_neg]
            _ = (Z.re + (-Z.re)) + (R0 + R0) := by
              rw [neg_add Z.re (-R0), neg_neg R0, add_add_add_comm]
            _ = 2 * R0 := by
              rw [add_neg_cancel, zero_add, ← p186g_two_mul R0]
        have h_sum : (Z.re + R0) + (Z.re - R0) = 2 * Z.re := by
          calc (Z.re + R0) + (Z.re - R0)
            _ = (Z.re + Z.re) + (R0 + (-R0)) := by
              rw [sub_eq_add_neg, add_add_add_comm]
            _ = 2 * Z.re := by
              rw [add_neg_cancel, add_zero, ← p186g_two_mul Z.re]
        rw [h_diff, h_sum]
      _ = 4 * R0 * Z.re := by
        calc (2 * R0) * (2 * Z.re)
          _ = (2 * 2) * (R0 * Z.re) := NonOrderedField.mul_mul_mul_comm (K := F) 2 R0 2 Z.re
          _ = 4 * (R0 * Z.re) := by rw [← p186g_four_eq_two_mul_two]
          _ = 4 * R0 * Z.re := (mul_assoc 4 R0 Z.re).symm
  have h_core : ∀ {Z : ComplexExt F}, (0 : F) ≤ Z.re →
      Z + ComplexExt.ofReal R0 ≠ ComplexExt.zero ∧
      ComplexExt.normSq (Z + ComplexExt.ofReal R0) -
        ComplexExt.normSq (Z - ComplexExt.ofReal R0) = 4 * R0 * Z.re ∧
      ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) ≤ 1 ∧
      (ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) < 1 ↔
        (0 : F) < Z.re) ∧
      (ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) = 1 ↔
        Z.re = 0) := by
    intro Z hZre
    have h_re_pos : (0 : F) < (Z + ComplexExt.ofReal R0).re :=
      add_pos_of_nonneg_of_pos hZre hR0
    have h_denom_ne : Z + ComplexExt.ofReal R0 ≠ ComplexExt.zero := by
      intro hz
      have h0 : (Z + ComplexExt.ofReal R0).re = 0 := congrArg ComplexExt.re hz
      rw [h0] at h_re_pos
      exact OrderedField.lt_irrefl 0 h_re_pos
    have hD_pos : (0 : F) < ComplexExt.normSq (Z + ComplexExt.ofReal R0) :=
      p186g_normSq_pos h_denom_ne
    have hD_ne : ComplexExt.normSq (Z + ComplexExt.ofReal R0) ≠ 0 := ne_of_gt hD_pos
    have h_div_norm :
        ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) =
        ComplexExt.normSq (Z - ComplexExt.ofReal R0) /
          ComplexExt.normSq (Z + ComplexExt.ofReal R0) :=
      p186g_normSq_div (Z - ComplexExt.ofReal R0) h_denom_ne
    have h4R0_pos : (0 : F) < 4 * R0 := OrderedField.mul_pos p186g_four_pos hR0
    have h4R0_ne : (4 : F) * R0 ≠ 0 := ne_of_gt h4R0_pos
    have h_bal : ComplexExt.normSq (Z + ComplexExt.ofReal R0) -
        ComplexExt.normSq (Z - ComplexExt.ofReal R0) = 4 * R0 * Z.re := h_cayley_id Z
    have h_le1 :
        ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) ≤ 1 := by
      rw [h_div_norm]
      apply (p186g_div_le_iff_le_mul hD_pos).mpr
      rw [mul_one]
      apply (p186g_le_iff_sub_nonneg _ _).mpr
      rw [h_bal]
      exact p186g_mul_nonneg (le_of_lt h4R0_pos) hZre
    have h_lt1 :
        ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) < 1 ↔
        (0 : F) < Z.re := by
      rw [h_div_norm]
      constructor
      · intro hlt
        have hm := (p186g_div_lt_iff_lt_mul hD_pos).mp hlt
        rw [mul_one] at hm
        have hsub := (p186g_lt_iff_sub_pos _ _).mp hm
        rw [h_bal] at hsub
        exact p186g_pos_of_mul_pos_left h4R0_pos hsub
      · intro hre_pos
        apply (p186g_div_lt_iff_lt_mul hD_pos).mpr
        rw [mul_one]
        apply (p186g_lt_iff_sub_pos _ _).mpr
        rw [h_bal]
        exact OrderedField.mul_pos h4R0_pos hre_pos
    have h_eq1 :
        ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) = 1 ↔
        Z.re = 0 := by
      rw [h_div_norm]
      constructor
      · intro heq
        have hND : ComplexExt.normSq (Z - ComplexExt.ofReal R0) =
            ComplexExt.normSq (Z + ComplexExt.ofReal R0) := by
          calc ComplexExt.normSq (Z - ComplexExt.ofReal R0)
            _ = ComplexExt.normSq (Z + ComplexExt.ofReal R0) *
                (ComplexExt.normSq (Z - ComplexExt.ofReal R0) /
                 ComplexExt.normSq (Z + ComplexExt.ofReal R0)) :=
              (NonOrderedField.mul_div_cancel_left (K := F) _ hD_ne).symm
            _ = ComplexExt.normSq (Z + ComplexExt.ofReal R0) * 1 := by rw [heq]
            _ = ComplexExt.normSq (Z + ComplexExt.ofReal R0) := mul_one _
        have h0_prod : (4 * R0) * Z.re = 0 := by
          rw [← h_bal, hND, sub_self]
        apply NonOrderedField.eq_of_mul_left_cancel (K := F) h4R0_ne
        rw [h0_prod, mul_zero]
      · intro hre0
        have h0_diff : ComplexExt.normSq (Z + ComplexExt.ofReal R0) -
            ComplexExt.normSq (Z - ComplexExt.ofReal R0) = 0 := by
          rw [h_bal, hre0, mul_zero]
        have hDN : ComplexExt.normSq (Z + ComplexExt.ofReal R0) =
            ComplexExt.normSq (Z - ComplexExt.ofReal R0) :=
          (NonOrderedField.sub_eq_zero_iff (K := F)).mp h0_diff
        rw [← hDN]
        exact p186g_div_self hD_ne
    exact ⟨h_denom_ne, h_bal, h_le1, h_lt1, h_eq1⟩
  have h_ser : ∀ {Z1 Z2 : ComplexExt F}, (0 : F) ≤ Z1.re → (0 : F) ≤ Z2.re →
      (0 : F) ≤ (Z1 + Z2).re :=
    fun h1 h2 => add_nonneg h1 h2
  have h_par : ∀ {Z1 Z2 : ComplexExt F}, (0 : F) ≤ Z1.re → (0 : F) ≤ Z2.re →
      Z1 + Z2 ≠ ComplexExt.zero →
      (0 : F) ≤ ((Z1 * Z2) / (Z1 + Z2)).re := by
    intro Z1 Z2 h1 h2 hsum_ne
    rw [p186g_parallel_re_identity Z1 Z2]
    have h_num : (0 : F) ≤ ComplexExt.normSq Z1 * Z2.re + ComplexExt.normSq Z2 * Z1.re :=
      add_nonneg (p186g_mul_nonneg (p186g_normSq_nonneg Z1) h2)
                 (p186g_mul_nonneg (p186g_normSq_nonneg Z2) h1)
    exact p186g_div_nonneg h_num (p186g_normSq_pos hsum_ne)
  refine ⟨h_core, h_ser, h_par, ?_⟩
  intro net hwf
  have h_re_net : (0 : F) ≤ (m186g_evalPassiveStockNet net).re := by
    induction net with
    | res r => exact hwf
    | react _ => exact le_refl 0
    | series n1 n2 ih1 ih2 =>
      exact h_ser (ih1 hwf.1) (ih2 hwf.2)
    | parallel n1 n2 ih1 ih2 =>
      exact h_par (ih1 hwf.1) (ih2 hwf.2.1) hwf.2.2
  exact ⟨h_re_net, (h_core h_re_net).2.2.1⟩


/-! ### Theorem 186.32 (`m186_rlc_critical_damping_discriminant_zeroing_oneshot_no_overshoot`) -/

/-- Second-order series RLC stock power-input filter characteristic polynomial
    `p(s) = L * s² + R * s + (1 / C)`. -/
def m186g_rlcCharPoly {F : Type u} [OrderedField F] (L R C s : F) : F :=
  L * sq s + R * s + (1 / C)

/-- Quadratic discriminant `Δ = R² - 4 * (L / C)` of the series RLC characteristic polynomial. -/
def m186g_rlcDiscriminant {F : Type u} [OrderedField F] (L R C : F) : F :=
  sq R - 4 * (L / C)

/-- One-shot critical-damping stock series damper resistor `R_damp_stock = 2 * R0 - R_esr`
    pre-absorbing inductor/capacitor parasitic loop ESR `R_esr`. -/
def m186g_rlcCritDampStock {F : Type u} [OrderedField F] (R0 R_esr : F) : F :=
  2 * R0 - R_esr

/-- **Theorem 186.32 (`m186_rlc_critical_damping_discriminant_zeroing_oneshot_no_overshoot`)**:
    **One-Shot RLC Critical-Damping Discriminant Zeroing (`R_crit = 2 R0` — Zero Overshoot & Zero Ringing)**:
    For any second-order series RLC stock filter `p(s) = L * s² + R * s + (1 / C)` over `[OrderedField F]`
    with `L > 0`, `C > 0`, and characteristic impedance `R0 > 0` satisfying `L = R0² * C`:
    (a) **Closed-Form Discriminant Zeroing & Repeated Negative-Real Root Factorization**:
        `R = R_esr + m186g_rlcCritDampStock R0 R_esr = 2 * R0` sets `Δ = R² - 4 * (L / C) = 0` identically
        and factors `p(s) = L * (s + 1 / (R0 * C))²` for all `s : F`,
    (b) **Exact Ringing vs. Overdamped Dichotomy**: for all `R ≥ 0`,
        underdamped complex-root ringing (`Δ < 0`, with strictly `p(s) > 0` for all real `s : F` so zero real roots exist)
        holds iff `R < 2 * R0`, while overdamped real splitting (`Δ > 0`) holds iff `2 * R0 < R`,
    (c) **Strict Right-Half-Plane Positivity**: at critical damping `R = 2 * R0`,
        `p(s) > 0` strictly for all `s ≥ 0` (zero right-half-plane roots)! -/
theorem m186_rlc_critical_damping_discriminant_zeroing_oneshot_no_overshoot
    {F : Type u} [OrderedField F] {L C R0 : F}
    (hL : (0 : F) < L) (hC : (0 : F) < C) (hR0 : (0 : F) < R0)
    (hLC : L = sq R0 * C) :
    (∀ R_esr : F, R_esr + m186g_rlcCritDampStock R0 R_esr = 2 * R0) ∧
    m186g_rlcDiscriminant L (2 * R0) C = 0 ∧
    (∀ s : F, m186g_rlcCharPoly L (2 * R0) C s = L * sq (s + 1 / (R0 * C))) ∧
    (∀ {R : F}, (0 : F) ≤ R →
      (m186g_rlcDiscriminant L R C < 0 ↔ R < 2 * R0) ∧
      (m186g_rlcDiscriminant L R C < 0 → ∀ s : F, (0 : F) < m186g_rlcCharPoly L R C s) ∧
      ((0 : F) < m186g_rlcDiscriminant L R C ↔ 2 * R0 < R)) ∧
    (∀ {s : F}, (0 : F) ≤ s → (0 : F) < m186g_rlcCharPoly L (2 * R0) C s) := by
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hR0_ne : R0 ≠ 0 := ne_of_gt hR0
  have hR0C_pos : (0 : F) < R0 * C := OrderedField.mul_pos hR0 hC
  have hR0C_ne : R0 * C ≠ 0 := ne_of_gt hR0C_pos
  have h_LoC : L / C = sq R0 := by
    rw [hLC]
    exact NonOrderedField.mul_div_cancel_right (K := F) (sq R0) hC_ne
  have h_4LoC : 4 * (L / C) = sq (2 * R0) := by
    rw [h_LoC]
    unfold sq
    calc 4 * (R0 * R0)
      _ = (2 * 2) * (R0 * R0) := by rw [p186g_four_eq_two_mul_two]
      _ = (2 * R0) * (2 * R0) := NonOrderedField.mul_mul_mul_comm (K := F) 2 2 R0 R0
  have h_esr_cancel : ∀ R_esr : F, R_esr + m186g_rlcCritDampStock R0 R_esr = 2 * R0 := by
    intro R_esr
    unfold m186g_rlcCritDampStock
    rw [add_comm R_esr _]
    exact p186g_sub_add_cancel (2 * R0) R_esr
  have h_disc_zero : m186g_rlcDiscriminant L (2 * R0) C = 0 := by
    unfold m186g_rlcDiscriminant
    rw [h_4LoC, sub_self]
  have h_factor : ∀ s : F, m186g_rlcCharPoly L (2 * R0) C s = L * sq (s + 1 / (R0 * C)) := by
    intro s
    unfold m186g_rlcCharPoly
    let w := (1 : F) / (R0 * C)
    have hLw : L * w = R0 := by
      show L * (1 / (R0 * C)) = R0
      rw [hLC, div_eq_mul_inv, one_mul]
      unfold sq
      calc (R0 * R0 * C) * inv (R0 * C)
        _ = R0 * ((R0 * C) * inv (R0 * C)) := by
          rw [mul_assoc R0 R0 C, mul_assoc R0 (R0 * C) (inv (R0 * C))]
        _ = R0 * 1 := by rw [mul_inv_cancel hR0C_ne]
        _ = R0 := mul_one R0
    have hLw2 : L * sq w = 1 / C := by
      unfold sq
      calc L * (w * w)
        _ = (L * w) * w := (mul_assoc L w w).symm
        _ = R0 * (1 / (R0 * C)) := by rw [hLw]
        _ = R0 * (inv R0 * inv C) := by
          rw [div_eq_mul_inv, one_mul, p186g_inv_mul hR0_ne hC_ne]
        _ = (R0 * inv R0) * inv C := (mul_assoc R0 (inv R0) (inv C)).symm
        _ = 1 * inv C := by rw [mul_inv_cancel hR0_ne]
        _ = 1 / C := (div_eq_mul_inv 1 C).symm
    have hL2sw : L * (2 * (s * w)) = (2 * R0) * s := by
      calc L * (2 * (s * w))
        _ = (2 * s) * (L * w) := by
          rw [← mul_assoc 2 s w]
          calc L * ((2 * s) * w)
            _ = (L * (2 * s)) * w := (mul_assoc L (2 * s) w).symm
            _ = ((2 * s) * L) * w := by rw [mul_comm L (2 * s)]
            _ = (2 * s) * (L * w) := mul_assoc (2 * s) L w
        _ = (2 * s) * R0 := by rw [hLw]
        _ = (2 * R0) * s := by
          rw [mul_assoc 2 s R0, mul_comm s R0, ← mul_assoc 2 R0 s]
    apply Eq.symm
    calc L * sq (s + w)
      _ = L * (sq s + 2 * (s * w) + sq w) := by rw [p186g_sq_add s w]
      _ = L * sq s + L * (2 * (s * w)) + L * sq w := by
        rw [mul_add L (sq s + 2 * (s * w)) (sq w), mul_add L (sq s) (2 * (s * w))]
      _ = L * sq s + (2 * R0) * s + (1 / C) := by rw [hL2sw, hLw2]
  have h2R0_nonneg : (0 : F) ≤ 2 * R0 :=
    le_of_lt (OrderedField.mul_pos p186g_two_pos hR0)
  have h_complete_sq : ∀ R s : F,
      4 * L * m186g_rlcCharPoly L R C s = sq (2 * L * s + R) - m186g_rlcDiscriminant L R C := by
    intro R s
    unfold m186g_rlcCharPoly m186g_rlcDiscriminant
    have h4L_divC : (4 * L) * (1 / C) = 4 * (L / C) := by
      rw [div_eq_mul_inv 1 C, one_mul, mul_assoc 4 L (inv C), ← div_eq_mul_inv L C]
    have h_exp : sq (2 * L * s + R) = (4 * L) * (L * sq s) + (4 * L) * (R * s) + sq R := by
      rw [p186g_sq_add (2 * L * s) R]
      have h_t1 : sq (2 * L * s) = (4 * L) * (L * sq s) := by
        unfold sq
        calc ((2 * L) * s) * ((2 * L) * s)
          _ = ((2 * L) * (2 * L)) * (s * s) :=
            NonOrderedField.mul_mul_mul_comm (K := F) (2 * L) s (2 * L) s
          _ = ((2 * 2) * (L * L)) * (s * s) := by
            rw [NonOrderedField.mul_mul_mul_comm (K := F) 2 L 2 L]
          _ = (4 * (L * L)) * (s * s) := by rw [← p186g_four_eq_two_mul_two]
          _ = (4 * L) * (L * (s * s)) := by
            rw [← mul_assoc 4 L L, mul_assoc (4 * L) L (s * s)]
      have h_t2 : 2 * ((2 * L * s) * R) = (4 * L) * (R * s) := by
        calc 2 * (((2 * L) * s) * R)
          _ = (2 * (2 * L)) * (s * R) := by
            rw [mul_assoc (2 * L) s R, ← mul_assoc 2 (2 * L) (s * R)]
          _ = ((2 * 2) * L) * (R * s) := by
            rw [← mul_assoc 2 2 L, mul_comm s R]
          _ = (4 * L) * (R * s) := by rw [← p186g_four_eq_two_mul_two]
      rw [h_t1, h_t2]
    rw [h_exp]
    let A := (4 * L) * (L * sq s) + (4 * L) * (R * s)
    let B := sq R
    let D := 4 * (L / C)
    calc (4 * L) * (L * sq s + R * s + 1 / C)
      _ = A + D := by
        rw [mul_add (4 * L) (L * sq s + R * s) (1 / C),
            mul_add (4 * L) (L * sq s) (R * s), h4L_divC]
      _ = (A + B) - (B - D) := by
        apply Eq.symm
        calc (A + B) - (B - D)
          _ = (A + B) + (-(B + (-D))) := by rw [sub_eq_add_neg, sub_eq_add_neg]
          _ = (A + D) + (B + (-B)) := by
            rw [neg_add B (-D), neg_neg D, add_comm (-B) D, add_add_add_comm A B D (-B)]
          _ = A + D := by rw [add_neg_cancel, add_zero]
  have h_dichotomy : ∀ {R : F}, (0 : F) ≤ R →
      (m186g_rlcDiscriminant L R C < 0 ↔ R < 2 * R0) ∧
      (m186g_rlcDiscriminant L R C < 0 → ∀ s : F, (0 : F) < m186g_rlcCharPoly L R C s) ∧
      ((0 : F) < m186g_rlcDiscriminant L R C ↔ 2 * R0 < R) := by
    intro R hR
    have h_neg_sub : (0 : F) - (sq R - sq (2 * R0)) = sq (2 * R0) - sq R := by
      calc (0 : F) - (sq R - sq (2 * R0))
        _ = -(sq R + (-sq (2 * R0))) := by
          rw [sub_eq_add_neg 0 _, zero_add, sub_eq_add_neg]
        _ = sq (2 * R0) - sq R := by
          rw [neg_add, neg_neg, add_comm (-sq R) (sq (2 * R0)), ← sub_eq_add_neg]
    have h_under : m186g_rlcDiscriminant L R C < 0 ↔ R < 2 * R0 := by
      unfold m186g_rlcDiscriminant
      rw [h_4LoC]
      constructor
      · intro hlt
        have hpos := (p186g_lt_iff_sub_pos (sq R - sq (2 * R0)) 0).mp hlt
        rw [h_neg_sub] at hpos
        exact (p186g_sq_lt_sq_iff_of_nonneg hR h2R0_nonneg).mp
          ((p186g_lt_iff_sub_pos (sq R) (sq (2 * R0))).mpr hpos)
      · intro hlt
        have hsq := (p186g_sq_lt_sq_iff_of_nonneg hR h2R0_nonneg).mpr hlt
        have hpos := (p186g_lt_iff_sub_pos (sq R) (sq (2 * R0))).mp hsq
        apply (p186g_lt_iff_sub_pos (sq R - sq (2 * R0)) 0).mpr
        rw [h_neg_sub]
        exact hpos
    have h_no_real_root :
        m186g_rlcDiscriminant L R C < 0 → ∀ s : F, (0 : F) < m186g_rlcCharPoly L R C s := by
      intro h_neg s
      have h4L_pos : (0 : F) < 4 * L := OrderedField.mul_pos p186g_four_pos hL
      apply p186g_pos_of_mul_pos_left h4L_pos
      rw [h_complete_sq R s, sub_eq_add_neg]
      exact add_pos_of_nonneg_of_pos (sq_nonneg (2 * L * s + R)) (neg_pos_of_neg h_neg)
    have h_over : (0 : F) < m186g_rlcDiscriminant L R C ↔ 2 * R0 < R := by
      unfold m186g_rlcDiscriminant
      rw [h_4LoC]
      exact Iff.trans (p186g_lt_iff_sub_pos (sq (2 * R0)) (sq R)).symm
                      (p186g_sq_lt_sq_iff_of_nonneg h2R0_nonneg hR)
    exact ⟨h_under, h_no_real_root, h_over⟩
  refine ⟨h_esr_cancel, h_disc_zero, h_factor, h_dichotomy, ?_⟩
  intro s hs
  rw [h_factor s]
  have hw_pos : (0 : F) < 1 / (R0 * C) :=
    p186g_div_pos OrderedField.zero_lt_one hR0C_pos
  have hsw_pos : (0 : F) < s + 1 / (R0 * C) :=
    add_pos_of_nonneg_of_pos hs hw_pos
  exact OrderedField.mul_pos hL (sq_pos_of_ne_zero (ne_of_gt hsw_pos))


/-! ### Theorem 186.33 (`m186_constant_power_load_negative_resistance_zobel_snubber_stabilization`) -/

/-- Incremental negative-conductance magnitude `G_neg = P_cpl / V_bus²` of a regulated
    Constant-Power Load (`I_cpl(V) = P_cpl / V ⇒ dI/dV = -P_cpl / V_bus² < 0`). -/
def m186g_cplNegConductance {F : Type u} [OrderedField F] (P_cpl V_bus : F) : F :=
  P_cpl / sq V_bus

/-- High-frequency conductance `G_damp = 1 / R_d` and Laplace admittance
    `Y_zobel(s) = (C_d * s) / (R_d * C_d * s + 1)` of a shunt Zobel RC stock damper `(R_d, C_d)`. -/
def m186g_zobelDamperConductance {F : Type u} [OrderedField F] (R_d : F) : F :=
  1 / R_d

def m186g_zobelDamperAdmittance {F : Type u} [OrderedField F] (R_d C_d s : F) : F :=
  (C_d * s) / (R_d * C_d * s + 1)

/-- Exact 3rd-order Routh–Hurwitz characteristic polynomial coefficients `(a0, a1, a2, a3)`
    of an LC DC-DC input bus `(R_s, L_f, C_bus)` feeding a Constant-Power Load `G_neg = P_cpl / V_bus²`
    stabilized by a shunt Zobel RC stock damper `(R_d, C_d)`:
    `P(s) = a3 * s³ + a2 * s² + a1 * s + a0`. -/
def m186g_cplZobelA0 {F : Type u} [OrderedField F] (R_s G_neg : F) : F :=
  1 - R_s * G_neg

def m186g_cplZobelA1 {F : Type u} [OrderedField F] (R_s L_f C_bus G_neg R_d C_d : F) : F :=
  R_s * C_bus - G_neg * L_f + C_d * (R_d + R_s * (1 - G_neg * R_d))

def m186g_cplZobelA2 {F : Type u} [OrderedField F] (R_s L_f C_bus G_neg R_d C_d : F) : F :=
  L_f * C_bus + R_s * C_bus * R_d * C_d + L_f * C_d * (1 - G_neg * R_d)

def m186g_cplZobelA3 {F : Type u} [OrderedField F] (L_f C_bus R_d C_d : F) : F :=
  L_f * C_bus * R_d * C_d

def m186g_cplZobelCharPoly {F : Type u} [OrderedField F]
    (R_s L_f C_bus G_neg R_d C_d s : F) : F :=
  m186g_cplZobelA3 L_f C_bus R_d C_d * (s * sq s) +
  m186g_cplZobelA2 R_s L_f C_bus G_neg R_d C_d * sq s +
  m186g_cplZobelA1 R_s L_f C_bus G_neg R_d C_d * s +
  m186g_cplZobelA0 R_s G_neg

/-- **Theorem 186.33 (`m186_constant_power_load_negative_resistance_zobel_snubber_stabilization`)**:
    **Constant-Power-Load Negative-Resistance DC-DC Bus Stabilization via Zero-DC-Loss Zobel RC Stock Damper**:
    For a DC-DC LC input filter (`R_s > 0`, `L_f > 0`, `C_bus > 0`) driving a Constant-Power Load
    (`P_cpl > 0` at `V_bus > 0`, exhibiting incremental negative conductance `-G_neg = -(P_cpl / sq V_bus) < 0`)
    shunted by a Zobel RC stock damper (`R_d > 0`, `C_d > 0`):
    1. **Zero DC Standby Power Loss**: `C_d` blocks DC current (`I_dc_damper = Y_zobel(0) * V_bus = 0`),
       so DC standby dissipation in `R_d` is identically `R_d * sq I_dc_damper = 0`,
    2. **Bottom-Up Cleared Nodal Admittance Characteristic Polynomial Identity**:
       `(C_bus * s - G_neg) * ((L_f * s + R_s) * (R_d * C_d * s + 1)) + C_d * s * (L_f * s + R_s) + (R_d * C_d * s + 1)`
       equals `a3 * s³ + a2 * s² + a1 * s + a0` identically for all `s : F`,
    3. **Exact Closed-Form Net Positive Conductance Threshold**:
       `(0 : F) < G_damp - G_neg ↔ R_d < sq V_bus / P_cpl` (and implies `0 < 1 - G_neg * R_d`),
    4. **Strict Hurwitz Pass-1 Stability Certificate**: when `R_s < sq V_bus / P_cpl`,
       `R_d < sq V_bus / P_cpl`, `G_neg * L_f < R_s * C_bus + C_d * (R_d + R_s * (1 - G_neg * R_d))`,
       and `C_bus` satisfies the rational Routh trace-determinant margin `0 < a1 * a2 - a0 * a3`,
       ALL Routh–Hurwitz invariants hold strictly (`a0 > 0`, `a1 > 0`, `a2 > 0`, `a3 > 0`, `a0 * a3 < a1 * a2`,
       and `P(s) > 0` for all `s ≥ 0`)! -/
theorem m186_constant_power_load_negative_resistance_zobel_snubber_stabilization
    {F : Type u} [OrderedField F]
    {P_cpl V_bus R_s L_f C_bus R_d C_d : F}
    (hP : (0 : F) < P_cpl) (hV : (0 : F) < V_bus)
    (hRs : (0 : F) < R_s) (hLf : (0 : F) < L_f) (hCbus : (0 : F) < C_bus)
    (hRd : (0 : F) < R_d) (hCd : (0 : F) < C_d) :
    let G_neg := m186g_cplNegConductance P_cpl V_bus
    let G_damp := m186g_zobelDamperConductance R_d
    let I_dc_damper := m186g_zobelDamperAdmittance R_d C_d 0 * V_bus
    let a0 := m186g_cplZobelA0 R_s G_neg
    let a1 := m186g_cplZobelA1 R_s L_f C_bus G_neg R_d C_d
    let a2 := m186g_cplZobelA2 R_s L_f C_bus G_neg R_d C_d
    let a3 := m186g_cplZobelA3 L_f C_bus R_d C_d
    (0 : F) < G_neg ∧
    I_dc_damper = 0 ∧
    R_d * sq I_dc_damper = 0 ∧
    (∀ s : F,
      (C_bus * s - G_neg) * ((L_f * s + R_s) * (R_d * C_d * s + 1)) +
        C_d * s * (L_f * s + R_s) + (R_d * C_d * s + 1) =
      m186g_cplZobelCharPoly R_s L_f C_bus G_neg R_d C_d s) ∧
    ((0 : F) < G_damp - G_neg ↔ R_d < sq V_bus / P_cpl) ∧
    (R_s < sq V_bus / P_cpl →
     R_d < sq V_bus / P_cpl →
     G_neg * L_f < R_s * C_bus + C_d * (R_d + R_s * (1 - G_neg * R_d)) →
     (0 : F) < a1 * a2 - a0 * a3 →
      (0 : F) < a0 ∧ (0 : F) < a1 ∧ (0 : F) < a2 ∧ (0 : F) < a3 ∧
      a0 * a3 < a1 * a2 ∧
      (∀ s : F, (0 : F) ≤ s → (0 : F) < m186g_cplZobelCharPoly R_s L_f C_bus G_neg R_d C_d s)) := by
  intro G_neg G_damp I_dc_damper a0 a1 a2 a3
  have hV2_pos : (0 : F) < sq V_bus := sq_pos_of_ne_zero (ne_of_gt hV)
  have hGneg_pos : (0 : F) < G_neg := p186g_div_pos hP hV2_pos
  have h_idc : I_dc_damper = 0 := by
    show ((C_d * 0) / (R_d * C_d * 0 + 1)) * V_bus = 0
    rw [mul_zero C_d, div_eq_mul_inv, zero_mul, zero_mul]
  have h_pdc : R_d * sq I_dc_damper = 0 := by
    rw [h_idc]
    unfold sq
    rw [mul_zero, mul_zero]
  have h_poly : ∀ s : F,
      (C_bus * s - G_neg) * ((L_f * s + R_s) * (R_d * C_d * s + 1)) +
        C_d * s * (L_f * s + R_s) + (R_d * C_d * s + 1) =
      m186g_cplZobelCharPoly R_s L_f C_bus G_neg R_d C_d s := by
    intro s
    unfold m186g_cplZobelCharPoly m186g_cplZobelA3 m186g_cplZobelA2
           m186g_cplZobelA1 m186g_cplZobelA0 sq
    let τ := R_d * C_d
    have h_quad : (L_f * s + R_s) * (τ * s + 1) =
        (L_f * τ) * (s * s) + (L_f + R_s * τ) * s + R_s := by
      calc (L_f * s + R_s) * (τ * s + 1)
        _ = (L_f * s) * (τ * s) + (L_f * s) * 1 + R_s * (τ * s) + R_s * 1 :=
          NonOrderedField.bilinear_four_term_identity (K := F) (L_f * s) R_s (τ * s) 1
        _ = (L_f * τ) * (s * s) + ((L_f * s) + (R_s * τ) * s) + R_s := by
          rw [NonOrderedField.mul_mul_mul_comm (K := F) L_f s τ s,
              mul_one (L_f * s), mul_one R_s,
              ← mul_assoc R_s τ s,
              add_assoc ((L_f * τ) * (s * s)) (L_f * s) ((R_s * τ) * s)]
        _ = (L_f * τ) * (s * s) + (L_f + R_s * τ) * s + R_s := by
          rw [← add_mul L_f (R_s * τ) s]
    rw [h_quad]
    have h_c1 : (C_bus * s) * ((L_f * τ) * (s * s) + (L_f + R_s * τ) * s + R_s) =
        (L_f * C_bus * R_d * C_d) * (s * (s * s)) +
        (L_f * C_bus + R_s * C_bus * R_d * C_d) * (s * s) +
        (R_s * C_bus) * s := by
      rw [mul_add (C_bus * s) ((L_f * τ) * (s * s) + (L_f + R_s * τ) * s) R_s,
          mul_add (C_bus * s) ((L_f * τ) * (s * s)) ((L_f + R_s * τ) * s)]
      have ht3 : (C_bus * s) * ((L_f * τ) * (s * s)) =
          (L_f * C_bus * R_d * C_d) * (s * (s * s)) := by
        calc (C_bus * s) * ((L_f * τ) * (s * s))
          _ = (C_bus * (L_f * τ)) * (s * (s * s)) :=
            NonOrderedField.mul_mul_mul_comm (K := F) C_bus s (L_f * τ) (s * s)
          _ = (L_f * C_bus * R_d * C_d) * (s * (s * s)) := by
            show (C_bus * (L_f * (R_d * C_d))) * (s * (s * s)) =
                 (L_f * C_bus * R_d * C_d) * (s * (s * s))
            rw [← mul_assoc C_bus L_f (R_d * C_d), mul_comm C_bus L_f,
                ← mul_assoc (L_f * C_bus) R_d C_d]
      have ht2 : (C_bus * s) * ((L_f + R_s * τ) * s) =
          (L_f * C_bus + R_s * C_bus * R_d * C_d) * (s * s) := by
        calc (C_bus * s) * ((L_f + R_s * τ) * s)
          _ = (C_bus * (L_f + R_s * τ)) * (s * s) :=
            NonOrderedField.mul_mul_mul_comm (K := F) C_bus s (L_f + R_s * τ) s
          _ = (L_f * C_bus + R_s * C_bus * R_d * C_d) * (s * s) := by
            show (C_bus * (L_f + R_s * (R_d * C_d))) * (s * s) =
                 (L_f * C_bus + R_s * C_bus * R_d * C_d) * (s * s)
            rw [mul_add C_bus L_f (R_s * (R_d * C_d)), mul_comm C_bus L_f,
                ← mul_assoc C_bus R_s (R_d * C_d), mul_comm C_bus R_s,
                ← mul_assoc (R_s * C_bus) R_d C_d]
      have ht1 : (C_bus * s) * R_s = (R_s * C_bus) * s := by
        rw [mul_comm (C_bus * s) R_s, ← mul_assoc R_s C_bus s]
      rw [ht3, ht2, ht1]
    have h_c2 : G_neg * ((L_f * τ) * (s * s) + (L_f + R_s * τ) * s + R_s) =
        (L_f * C_d * (G_neg * R_d)) * (s * s) +
        (G_neg * L_f + C_d * (R_s * (G_neg * R_d))) * s +
        (R_s * G_neg) := by
      rw [mul_add G_neg ((L_f * τ) * (s * s) + (L_f + R_s * τ) * s) R_s,
          mul_add G_neg ((L_f * τ) * (s * s)) ((L_f + R_s * τ) * s)]
      have hg2 : G_neg * ((L_f * τ) * (s * s)) = (L_f * C_d * (G_neg * R_d)) * (s * s) := by
        rw [← mul_assoc G_neg (L_f * τ) (s * s)]
        apply congrArg (fun u => u * (s * s))
        show G_neg * (L_f * (R_d * C_d)) = L_f * C_d * (G_neg * R_d)
        calc G_neg * (L_f * (R_d * C_d))
          _ = (G_neg * R_d) * (L_f * C_d) := by
            rw [mul_comm R_d C_d, ← mul_assoc L_f C_d R_d,
                mul_comm G_neg ((L_f * C_d) * R_d),
                mul_assoc (L_f * C_d) R_d G_neg, mul_comm R_d G_neg,
                mul_comm (L_f * C_d) (G_neg * R_d)]
          _ = (L_f * C_d) * (G_neg * R_d) := mul_comm _ _
      have hg1 : G_neg * ((L_f + R_s * τ) * s) =
          (G_neg * L_f + C_d * (R_s * (G_neg * R_d))) * s := by
        rw [← mul_assoc G_neg (L_f + R_s * τ) s]
        apply congrArg (fun u => u * s)
        rw [mul_add G_neg L_f (R_s * τ)]
        apply congrArg (fun u => G_neg * L_f + u)
        show G_neg * (R_s * (R_d * C_d)) = C_d * (R_s * (G_neg * R_d))
        calc G_neg * (R_s * (R_d * C_d))
          _ = (R_s * (G_neg * R_d)) * C_d := by
            rw [← mul_assoc R_s R_d C_d, ← mul_assoc G_neg (R_s * R_d) C_d,
                ← mul_assoc G_neg R_s R_d, mul_comm G_neg R_s, mul_assoc R_s G_neg R_d]
          _ = C_d * (R_s * (G_neg * R_d)) := mul_comm _ _
      have hg0 : G_neg * R_s = R_s * G_neg := mul_comm G_neg R_s
      rw [hg2, hg1, hg0]
    have h_cd : C_d * s * (L_f * s + R_s) = (L_f * C_d) * (s * s) + (C_d * R_s) * s := by
      rw [mul_add (C_d * s) (L_f * s) R_s,
          NonOrderedField.mul_mul_mul_comm (K := F) C_d s L_f s, mul_comm C_d L_f,
          mul_comm (C_d * s) R_s, ← mul_assoc R_s C_d s, mul_comm R_s C_d]
    rw [sub_mul (C_bus * s) G_neg _, h_c1, h_c2, h_cd]
    let T3 := (L_f * C_bus * R_d * C_d) * (s * (s * s))
    let A20 := L_f * C_bus + R_s * C_bus * R_d * C_d
    let B2 := L_f * C_d * (G_neg * R_d)
    let D2 := L_f * C_d
    let A10 := R_s * C_bus
    let B1 := G_neg * L_f + C_d * (R_s * (G_neg * R_d))
    let D1 := C_d * R_s
    let E1 := R_d * C_d
    have h_deg2 : A20 * (s * s) - B2 * (s * s) + D2 * (s * s) =
        (A20 + L_f * C_d * (1 - G_neg * R_d)) * (s * s) := by
      rw [← sub_mul A20 B2 (s * s), ← add_mul (A20 - B2) D2 (s * s)]
      apply congrArg (fun u => u * (s * s))
      have h_d2 : D2 - B2 = L_f * C_d * (1 - G_neg * R_d) := by
        show L_f * C_d - L_f * C_d * (G_neg * R_d) = L_f * C_d * (1 - G_neg * R_d)
        rw [mul_sub (L_f * C_d) 1 (G_neg * R_d), mul_one]
      calc A20 - B2 + D2
        _ = A20 + ((-B2) + D2) := by rw [sub_eq_add_neg, add_assoc]
        _ = A20 + (D2 - B2) := by rw [add_comm (-B2) D2, ← sub_eq_add_neg]
        _ = A20 + L_f * C_d * (1 - G_neg * R_d) := by rw [h_d2]
    have h_deg1 : A10 * s - B1 * s + D1 * s + E1 * s =
        (R_s * C_bus - G_neg * L_f + C_d * (R_d + R_s * (1 - G_neg * R_d))) * s := by
      rw [← sub_mul A10 B1 s, ← add_mul (A10 - B1) D1 s, ← add_mul (A10 - B1 + D1) E1 s]
      apply congrArg (fun u => u * s)
      show R_s * C_bus - (G_neg * L_f + C_d * (R_s * (G_neg * R_d))) + C_d * R_s + R_d * C_d =
           R_s * C_bus - G_neg * L_f + C_d * (R_d + R_s * (1 - G_neg * R_d))
      have h_rhs_cd : C_d * (R_d + R_s * (1 - G_neg * R_d)) =
          R_d * C_d + (C_d * R_s - C_d * (R_s * (G_neg * R_d))) := by
        rw [mul_add C_d R_d (R_s * (1 - G_neg * R_d)), mul_comm C_d R_d,
            mul_sub R_s 1 (G_neg * R_d), mul_one,
            mul_sub C_d R_s (R_s * (G_neg * R_d))]
      rw [h_rhs_cd]
      let X := R_s * C_bus
      let Y := G_neg * L_f
      let Z := C_d * (R_s * (G_neg * R_d))
      let U := C_d * R_s
      let V := R_d * C_d
      calc X - (Y + Z) + U + V
        _ = (X + ((-Y) + (-Z))) + (U + V) := by
          rw [sub_eq_add_neg X (Y + Z), neg_add Y Z,
              add_assoc (X + ((-Y) + (-Z))) U V]
        _ = ((X + (-Y)) + (-Z)) + (U + V) := by
          rw [← add_assoc X (-Y) (-Z)]
        _ = (X - Y) + ((-Z) + (U + V)) := by
          rw [← sub_eq_add_neg X Y, add_assoc (X - Y) (-Z) (U + V)]
        _ = (X - Y) + (V + (U - Z)) := by
          apply congrArg (fun w => (X - Y) + w)
          calc (-Z) + (U + V)
            _ = ((-Z) + U) + V := (add_assoc (-Z) U V).symm
            _ = V + (U + (-Z)) := by rw [add_comm ((-Z) + U) V, add_comm (-Z) U]
            _ = V + (U - Z) := by rw [← sub_eq_add_neg U Z]
    let S32 := T3 + A20 * (s * s)
    let M32 := B2 * (s * s)
    have h_split1 :
        ((S32 + A10 * s) - (M32 + B1 * s + R_s * G_neg)) =
        ((S32 - M32) + (A10 * s - B1 * s)) + (-(R_s * G_neg)) := by
      calc (S32 + A10 * s) - (M32 + B1 * s + R_s * G_neg)
        _ = ((S32 + A10 * s) + (-(M32 + B1 * s))) + (-(R_s * G_neg)) := by
          rw [sub_eq_add_neg (S32 + A10 * s) ((M32 + B1 * s) + R_s * G_neg),
              neg_add (M32 + B1 * s) (R_s * G_neg),
              ← add_assoc (S32 + A10 * s) (-(M32 + B1 * s)) (-(R_s * G_neg))]
        _ = ((S32 - M32) + (A10 * s - B1 * s)) + (-(R_s * G_neg)) := by
          rw [neg_add M32 (B1 * s),
              add_add_add_comm S32 (A10 * s) (-M32) (-(B1 * s)),
              ← sub_eq_add_neg S32 M32, ← sub_eq_add_neg (A10 * s) (B1 * s)]
    have h_s32 : S32 - M32 = T3 + (A20 * (s * s) - M32) := by
      calc (T3 + A20 * (s * s)) - M32
        _ = T3 + (A20 * (s * s) + (-M32)) := by rw [sub_eq_add_neg, add_assoc]
        _ = T3 + (A20 * (s * s) - M32) := by rw [← sub_eq_add_neg]
    show ((S32 + A10 * s) - (M32 + B1 * s + R_s * G_neg)) +
         (D2 * (s * s) + D1 * s) + (E1 * s + 1) =
         T3 + (A20 + L_f * C_d * (1 - G_neg * R_d)) * (s * s) +
         (R_s * C_bus - G_neg * L_f + C_d * (R_d + R_s * (1 - G_neg * R_d))) * s +
         (1 - R_s * G_neg)
    rw [h_split1, h_s32]
    let Q2a := A20 * (s * s) - M32
    let Q1a := A10 * s - B1 * s
    let Pleft := T3 + Q2a + Q1a
    let Pmid := D2 * (s * s) + D1 * s
    calc (Pleft + (-(R_s * G_neg))) + Pmid + (E1 * s + 1)
      _ = (Pleft + Pmid) + ((-(R_s * G_neg)) + (E1 * s + 1)) := by
        calc (Pleft + (-(R_s * G_neg))) + Pmid + (E1 * s + 1)
          _ = (Pleft + ((-(R_s * G_neg)) + Pmid)) + (E1 * s + 1) := by
            rw [add_assoc Pleft (-(R_s * G_neg)) Pmid]
          _ = ((Pleft + Pmid) + (-(R_s * G_neg))) + (E1 * s + 1) := by
            rw [add_comm (-(R_s * G_neg)) Pmid, ← add_assoc Pleft Pmid (-(R_s * G_neg))]
          _ = (Pleft + Pmid) + ((-(R_s * G_neg)) + (E1 * s + 1)) :=
            add_assoc (Pleft + Pmid) (-(R_s * G_neg)) (E1 * s + 1)
      _ = ((T3 + (Q2a + D2 * (s * s))) + (Q1a + D1 * s)) + (E1 * s + (1 - R_s * G_neg)) := by
        have h_left : Pleft + Pmid = (T3 + (Q2a + D2 * (s * s))) + (Q1a + D1 * s) := by
          show (T3 + Q2a + Q1a) + (D2 * (s * s) + D1 * s) =
               (T3 + (Q2a + D2 * (s * s))) + (Q1a + D1 * s)
          rw [add_add_add_comm (T3 + Q2a) Q1a (D2 * (s * s)) (D1 * s),
              add_assoc T3 Q2a (D2 * (s * s))]
        have h_right : (-(R_s * G_neg)) + (E1 * s + 1) = E1 * s + (1 - R_s * G_neg) := by
          rw [← add_assoc (-(R_s * G_neg)) (E1 * s) 1,
              add_comm (-(R_s * G_neg)) (E1 * s),
              add_assoc (E1 * s) (-(R_s * G_neg)) 1,
              add_comm (-(R_s * G_neg)) 1, ← sub_eq_add_neg 1 (R_s * G_neg)]
        rw [h_left, h_right]
      _ = (T3 + (Q2a + D2 * (s * s))) + ((Q1a + D1 * s + E1 * s) + (1 - R_s * G_neg)) := by
        rw [add_assoc (T3 + (Q2a + D2 * (s * s))) (Q1a + D1 * s) (E1 * s + (1 - R_s * G_neg)),
            ← add_assoc (Q1a + D1 * s) (E1 * s) (1 - R_s * G_neg)]
      _ = T3 + (A20 + L_f * C_d * (1 - G_neg * R_d)) * (s * s) +
          (R_s * C_bus - G_neg * L_f + C_d * (R_d + R_s * (1 - G_neg * R_d))) * s +
          (1 - R_s * G_neg) := by
        rw [h_deg2, h_deg1, ← add_assoc]
  have h_gdamp_iff : (0 : F) < G_damp - G_neg ↔ R_d < sq V_bus / P_cpl := by
    show (0 : F) < (1 / R_d) - (P_cpl / sq V_bus) ↔ R_d < sq V_bus / P_cpl
    constructor
    · intro hpos
      have h1 : P_cpl / sq V_bus < 1 / R_d :=
        (p186g_lt_iff_sub_pos (P_cpl / sq V_bus) (1 / R_d)).mpr hpos
      have h2 : R_d * (P_cpl / sq V_bus) < 1 := (p186g_lt_div_iff_mul_lt hRd).mp h1
      rw [p186g_mul_div_assoc R_d P_cpl (sq V_bus)] at h2
      have h3 : R_d * P_cpl < sq V_bus * 1 := (p186g_div_lt_iff_lt_mul hV2_pos).mp h2
      rw [mul_one, mul_comm R_d P_cpl] at h3
      exact (p186g_lt_div_iff_mul_lt hP).mpr h3
    · intro hlt
      have h3 : P_cpl * R_d < sq V_bus := (p186g_lt_div_iff_mul_lt hP).mp hlt
      rw [mul_comm P_cpl R_d, ← mul_one (sq V_bus)] at h3
      have h2 : (R_d * P_cpl) / sq V_bus < 1 := (p186g_div_lt_iff_lt_mul hV2_pos).mpr h3
      rw [← p186g_mul_div_assoc R_d P_cpl (sq V_bus)] at h2
      have h1 : P_cpl / sq V_bus < 1 / R_d := (p186g_lt_div_iff_mul_lt hRd).mpr h2
      exact (p186g_lt_iff_sub_pos (P_cpl / sq V_bus) (1 / R_d)).mp h1
  refine ⟨hGneg_pos, h_idc, h_pdc, h_poly, h_gdamp_iff, ?_⟩
  intro hRs_lt hRd_lt h_a1_cond h_routh
  have h_1_sub_RsG : (0 : F) < 1 - R_s * G_neg := by
    apply (p186g_lt_iff_sub_pos (R_s * G_neg) 1).mp
    show R_s * (P_cpl / sq V_bus) < 1
    rw [p186g_mul_div_assoc]
    apply (p186g_div_lt_iff_lt_mul hV2_pos).mpr
    rw [mul_one, mul_comm R_s P_cpl]
    exact (p186g_lt_div_iff_mul_lt hP).mp hRs_lt
  have h_1_sub_GnegRd : (0 : F) < 1 - G_neg * R_d := by
    apply (p186g_lt_iff_sub_pos (G_neg * R_d) 1).mp
    rw [mul_comm G_neg R_d]
    show R_d * (P_cpl / sq V_bus) < 1
    rw [p186g_mul_div_assoc]
    apply (p186g_div_lt_iff_lt_mul hV2_pos).mpr
    rw [mul_one, mul_comm R_d P_cpl]
    exact (p186g_lt_div_iff_mul_lt hP).mp hRd_lt
  have ha0_pos : (0 : F) < a0 := h_1_sub_RsG
  have ha1_pos : (0 : F) < a1 := by
    show (0 : F) < R_s * C_bus - G_neg * L_f + C_d * (R_d + R_s * (1 - G_neg * R_d))
    have h_rearr :
        R_s * C_bus - G_neg * L_f + C_d * (R_d + R_s * (1 - G_neg * R_d)) =
        (R_s * C_bus + C_d * (R_d + R_s * (1 - G_neg * R_d))) - G_neg * L_f := by
      let A := R_s * C_bus
      let B := G_neg * L_f
      let D := C_d * (R_d + R_s * (1 - G_neg * R_d))
      calc (A - B) + D
        _ = A + ((-B) + D) := by rw [sub_eq_add_neg, add_assoc]
        _ = (A + D) - B := by rw [add_comm (-B) D, ← add_assoc, ← sub_eq_add_neg]
    rw [h_rearr]
    exact (p186g_lt_iff_sub_pos _ _).mp h_a1_cond
  have ha2_pos : (0 : F) < a2 := by
    show (0 : F) < L_f * C_bus + R_s * C_bus * R_d * C_d + L_f * C_d * (1 - G_neg * R_d)
    have h_t1 : (0 : F) < L_f * C_bus := OrderedField.mul_pos hLf hCbus
    have h_t2 : (0 : F) < R_s * C_bus * R_d * C_d :=
      OrderedField.mul_pos
        (OrderedField.mul_pos (OrderedField.mul_pos hRs hCbus) hRd) hCd
    have h_t3 : (0 : F) < L_f * C_d * (1 - G_neg * R_d) :=
      OrderedField.mul_pos (OrderedField.mul_pos hLf hCd) h_1_sub_GnegRd
    exact add_pos (add_pos h_t1 h_t2) h_t3
  have ha3_pos : (0 : F) < a3 :=
    OrderedField.mul_pos
      (OrderedField.mul_pos (OrderedField.mul_pos hLf hCbus) hRd) hCd
  have h_routh_lt : a0 * a3 < a1 * a2 :=
    (p186g_lt_iff_sub_pos (a0 * a3) (a1 * a2)).mpr h_routh
  refine ⟨ha0_pos, ha1_pos, ha2_pos, ha3_pos, h_routh_lt, ?_⟩
  intro s hs
  unfold m186g_cplZobelCharPoly
  have hs2 : (0 : F) ≤ sq s := sq_nonneg s
  have hs3 : (0 : F) ≤ s * sq s := p186g_mul_nonneg hs hs2
  have hp3 : (0 : F) ≤ a3 * (s * sq s) := p186g_mul_nonneg (le_of_lt ha3_pos) hs3
  have hp2 : (0 : F) ≤ a2 * sq s := p186g_mul_nonneg (le_of_lt ha2_pos) hs2
  have hp1 : (0 : F) ≤ a1 * s := p186g_mul_nonneg (le_of_lt ha1_pos) hs
  exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg hp3 hp2) hp1) ha0_pos


/-! ### Theorem 186.34 (`m186_adiabatic_k_step_stock_rail_precharger_inrush_and_loss_compression`) -/

/-- Canonical embedding of `Nat` step counts into any `[OrderedField F]` (`0 ↦ 0`, `n + 1 ↦ n + 1`). -/
def m186g_natCast {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | n + 1 => m186g_natCast n + 1

private theorem p186g_natCast_succ_pos {F : Type u} [OrderedField F] :
    ∀ n : Nat, (0 : F) < m186g_natCast (n + 1)
  | 0 => by
    show (0 : F) < 0 + 1
    rw [zero_add]
    exact OrderedField.zero_lt_one
  | k + 1 => add_pos (p186g_natCast_succ_pos k) OrderedField.zero_lt_one

/-- Electrostatic energy `(1 / 2) * C * V²` stored on capacitor `C` at voltage `V`. -/
def m186g_capEnergy {F : Type u} [OrderedField F] (C V : F) : F :=
  ((1 : F) / 2) * C * sq V

/-- Charge `ΔQ = C * (V_next - V_prev)` and rail energy `E_supply = V_next * ΔQ` delivered when
    connecting capacitor `C` (initially at `V_prev`) to step voltage rail `V_next`. -/
def m186g_stepSupplyEnergy {F : Type u} [OrderedField F] (C V_prev V_next : F) : F :=
  V_next * (C * (V_next - V_prev))

/-- Exact step energy increase `ΔE_cap = E_cap(V_next) - E_cap(V_prev)` on capacitor `C`. -/
def m186g_stepCapEnergyDelta {F : Type u} [OrderedField F] (C V_prev V_next : F) : F :=
  m186g_capEnergy C V_next - m186g_capEnergy C V_prev

/-- Staircase voltage rail `V_k = (k / N) * V_dd` at step `k : Nat` of an `N`-step equal-increment precharger. -/
def m186g_staircaseRail {F : Type u} [OrderedField F] (V_dd : F) (N k : Nat) : F :=
  (m186g_natCast k / m186g_natCast N) * V_dd

/-- Total bottom-up Joule energy dissipated across all `N = n + 1` steps of an equal-increment
    staircase rail precharger (`∑_{k < N} (E_supply(V_k → V_{k+1}) - ΔE_cap(V_k → V_{k+1}))`). -/
def m186g_nStepPrechargeDiss {F : Type u} [OrderedField F] (C V_dd : F) (n : Nat) : F :=
  finSum (n + 1) (fun k =>
    m186g_stepSupplyEnergy C (m186g_staircaseRail V_dd (n + 1) k.val)
                             (m186g_staircaseRail V_dd (n + 1) (k.val + 1)) -
    m186g_stepCapEnergyDelta C (m186g_staircaseRail V_dd (n + 1) k.val)
                               (m186g_staircaseRail V_dd (n + 1) (k.val + 1)))

private theorem p186g_finSum_const {F : Type u} [OrderedField F] (c : F) :
    ∀ m : Nat, finSum m (fun _ => c) = m186g_natCast m * c
  | 0 => (zero_mul c).symm
  | m + 1 => by
    show finSum m (fun _ => c) + c = (m186g_natCast m + 1) * c
    rw [p186g_finSum_const c m, add_mul, one_mul]

private theorem p186g_finSum_congr {F : Type u} [OrderedField F] {m : Nat} {f g : Fin m → F}
    (h : ∀ i, f i = g i) : finSum m f = finSum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show finSum k (fun i => f (castSuccFin i)) + f (lastFin k) =
         finSum k (fun i => g (castSuccFin i)) + g (lastFin k)
    rw [ih (fun i => h (castSuccFin i)), h (lastFin k)]

private theorem p186g_step_energy_conservation_law {F : Type u} [OrderedField F]
    (C V_prev V_next : F) :
    m186g_stepSupplyEnergy C V_prev V_next - m186g_stepCapEnergyDelta C V_prev V_next =
    ((1 : F) / 2) * C * sq (V_next - V_prev) := by
  unfold m186g_stepSupplyEnergy m186g_stepCapEnergyDelta m186g_capEnergy
  apply NonOrderedField.eq_of_mul_left_cancel (K := F) p186g_two_ne_zero
  have h2_half : (2 : F) * (((1 : F) / 2) * C) = C := by
    calc (2 : F) * (((1 : F) / 2) * C)
      _ = ((2 : F) * ((1 : F) / 2)) * C := (mul_assoc 2 ((1 : F) / 2) C).symm
      _ = 1 * C := by rw [NonOrderedField.mul_div_cancel_left (K := F) 1 p186g_two_ne_zero]
      _ = C := one_mul C
  rw [mul_sub 2 (V_next * (C * (V_next - V_prev)))
                (((1 : F) / 2) * C * sq V_next - ((1 : F) / 2) * C * sq V_prev),
      mul_sub 2 (((1 : F) / 2) * C * sq V_next) (((1 : F) / 2) * C * sq V_prev),
      ← mul_assoc 2 (((1 : F) / 2) * C) (sq V_next),
      ← mul_assoc 2 (((1 : F) / 2) * C) (sq V_prev),
      ← mul_assoc 2 (((1 : F) / 2) * C) (sq (V_next - V_prev)),
      h2_half]
  calc 2 * (V_next * (C * (V_next - V_prev))) - (C * sq V_next - C * sq V_prev)
    _ = C * (2 * (V_next * (V_next - V_prev))) - C * (sq V_next - sq V_prev) := by
      have h_lhs : 2 * (V_next * (C * (V_next - V_prev))) =
          C * (2 * (V_next * (V_next - V_prev))) := by
        rw [← mul_assoc V_next C (V_next - V_prev), mul_comm V_next C,
            mul_assoc C V_next (V_next - V_prev),
            ← mul_assoc 2 C (V_next * (V_next - V_prev)), mul_comm 2 C,
            mul_assoc C 2 (V_next * (V_next - V_prev))]
      rw [h_lhs, ← mul_sub C (sq V_next) (sq V_prev)]
    _ = C * (2 * (V_next * (V_next - V_prev)) - (sq V_next - sq V_prev)) :=
      (mul_sub C _ _).symm
    _ = C * sq (V_next - V_prev) := by
      apply congrArg (fun u => C * u)
      rw [p186g_sq_sub V_next V_prev]
      unfold sq
      let A := V_next * V_next
      let B := (2 : F) * (V_next * V_prev)
      let D := V_prev * V_prev
      have h_twoA : 2 * (V_next * (V_next - V_prev)) = (A + A) - B := by
        rw [mul_sub V_next V_next V_prev, mul_sub 2 A (V_next * V_prev), p186g_two_mul A]
      rw [h_twoA]
      calc ((A + A) - B) - (A - D)
        _ = (A + (A - B)) - (A - D) := by
          rw [sub_eq_add_neg (A + A) B, add_assoc A A (-B), ← sub_eq_add_neg A B]
        _ = (A + (A - B)) + ((-A) + D) := by
          rw [sub_eq_add_neg (A + (A - B)) (A - D), sub_eq_add_neg A D,
              neg_add A (-D), neg_neg D]
        _ = (A + (-A)) + ((A - B) + D) := add_add_add_comm A (A - B) (-A) D
        _ = (A - B) + D := by rw [add_neg_cancel, zero_add]

/-- **Theorem 186.34 (`m186_adiabatic_k_step_stock_rail_precharger_inrush_and_loss_compression`)**:
    **Adiabatic `N`-Step Stock Rail Precharger — Bottom-Up Charge-Conservation Loss & Inrush Compression**:
    Constructively from bottom-up step charge conservation `E_diss = ∑ (E_supply_k - ΔE_cap_k)` over
    `[OrderedField F]` (`C > 0`, `V_dd > 0`, arbitrary parasitic switch/trace resistance `R > 0`):
    (a) **1-Step Direct Rail Connection (`N = 1`)**: dissipates `E_1step = (1 / 2) * C * sq V_dd`
        independently of `R`, with peak switch-closure inrush current `I_1step = V_dd / R`,
    (b) **2-Step Mid-Rail Stock Precharger (`0 → V_dd / 2 → V_dd`)**: dissipates
        `E_2step = (1 / 4) * C * sq V_dd = ((1 : F) / 2) * E_1step` and cuts peak inrush current to
        `((V_dd / 2) / R) = ((1 : F) / 2) * (V_dd / R)` (**exact 50% heat and 50% inrush reduction**),
    (c) **General `(n + 1)`-Step Equal-Increment Staircase (`N = n + 1 ≥ 1`)**:
        dissipates `E_Nstep = E_1step / N` and compresses peak step inrush current to `(V_dd / R) / N`! -/
theorem m186_adiabatic_k_step_stock_rail_precharger_inrush_and_loss_compression
    {F : Type u} [OrderedField F] {C V_dd R : F}
    (hC : (0 : F) < C) (hV : (0 : F) < V_dd) (hR : (0 : F) < R) :
    let E_1step := ((1 : F) / 2) * C * sq V_dd
    (∀ V_prev V_next : F,
      m186g_stepSupplyEnergy C V_prev V_next - m186g_stepCapEnergyDelta C V_prev V_next =
      ((1 : F) / 2) * C * sq (V_next - V_prev)) ∧
    m186g_nStepPrechargeDiss C V_dd 0 = E_1step ∧
    (m186g_nStepPrechargeDiss C V_dd 1 = ((1 : F) / 4) * C * sq V_dd ∧
     m186g_nStepPrechargeDiss C V_dd 1 = ((1 : F) / 2) * E_1step ∧
     (V_dd / 2) / R = ((1 : F) / 2) * (V_dd / R)) ∧
    (∀ n : Nat,
      let N := m186g_natCast (n + 1)
      m186g_nStepPrechargeDiss C V_dd n = E_1step / N ∧
      (∀ k : Fin (n + 1),
        (m186g_staircaseRail V_dd (n + 1) (k.val + 1) -
         m186g_staircaseRail V_dd (n + 1) k.val) / R = (V_dd / R) / N)) ∧
    ((0 : F) < E_1step ∧ (0 : F) < V_dd / R) := by
  intro E_1step
  have h_gen : ∀ n : Nat,
      let N := m186g_natCast (n + 1)
      m186g_nStepPrechargeDiss C V_dd n = E_1step / N ∧
      (∀ k : Fin (n + 1),
        (m186g_staircaseRail V_dd (n + 1) (k.val + 1) -
         m186g_staircaseRail V_dd (n + 1) k.val) / R = (V_dd / R) / N) := by
    intro n
    let N : F := m186g_natCast (n + 1)
    have hN_pos : (0 : F) < N := p186g_natCast_succ_pos n
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have h_dv : ∀ k : Fin (n + 1),
        m186g_staircaseRail V_dd (n + 1) (k.val + 1) -
        m186g_staircaseRail V_dd (n + 1) k.val = V_dd / N := by
      intro k
      unfold m186g_staircaseRail
      let kf : F := m186g_natCast k.val
      show ((kf + 1) / N) * V_dd - (kf / N) * V_dd = V_dd / N
      rw [← sub_mul ((kf + 1) / N) (kf / N) V_dd,
          ← p186g_sub_div (kf + 1) kf N,
          p186g_add_sub_cancel_left kf 1,
          div_eq_mul_inv 1 N, one_mul, mul_comm (inv N) V_dd, ← div_eq_mul_inv V_dd N]
    have h_sum : m186g_nStepPrechargeDiss C V_dd n = E_1step / N := by
      unfold m186g_nStepPrechargeDiss
      have h_congr :
          finSum (n + 1) (fun k =>
            m186g_stepSupplyEnergy C (m186g_staircaseRail V_dd (n + 1) k.val)
                                     (m186g_staircaseRail V_dd (n + 1) (k.val + 1)) -
            m186g_stepCapEnergyDelta C (m186g_staircaseRail V_dd (n + 1) k.val)
                                       (m186g_staircaseRail V_dd (n + 1) (k.val + 1))) =
          finSum (n + 1) (fun _ => ((1 : F) / 2) * C * sq (V_dd / N)) := by
        apply p186g_finSum_congr
        intro k
        rw [p186g_step_energy_conservation_law, h_dv k]
      rw [h_congr, p186g_finSum_const (((1 : F) / 2) * C * sq (V_dd / N)) (n + 1)]
      show N * (((1 : F) / 2) * C * sq (V_dd / N)) = (((1 : F) / 2) * C * sq V_dd) / N
      have h_sq_div : sq (V_dd / N) = sq V_dd * (inv N * inv N) := by
        unfold sq
        rw [div_eq_mul_inv V_dd N]
        exact NonOrderedField.mul_mul_mul_comm (K := F) V_dd (inv N) V_dd (inv N)
      rw [h_sq_div]
      let K0 := ((1 : F) / 2) * C
      calc N * (K0 * (sq V_dd * (inv N * inv N)))
        _ = (K0 * sq V_dd) * ((N * inv N) * inv N) := by
          rw [← mul_assoc K0 (sq V_dd) (inv N * inv N)]
          let A := K0 * sq V_dd
          calc N * (A * (inv N * inv N))
            _ = A * (N * (inv N * inv N)) := by
              rw [← mul_assoc N A (inv N * inv N), mul_comm N A, mul_assoc A N (inv N * inv N)]
            _ = A * ((N * inv N) * inv N) := by rw [← mul_assoc N (inv N) (inv N)]
        _ = (K0 * sq V_dd) * inv N := by rw [mul_inv_cancel hN_ne, one_mul]
        _ = (K0 * sq V_dd) / N := (div_eq_mul_inv (K0 * sq V_dd) N).symm
    have h_ipk : ∀ k : Fin (n + 1),
        (m186g_staircaseRail V_dd (n + 1) (k.val + 1) -
         m186g_staircaseRail V_dd (n + 1) k.val) / R = (V_dd / R) / N := by
      intro k
      rw [h_dv k, div_eq_mul_inv (V_dd / N) R, div_eq_mul_inv V_dd N,
          mul_assoc V_dd (inv N) (inv R), mul_comm (inv N) (inv R),
          ← mul_assoc V_dd (inv R) (inv N), ← div_eq_mul_inv V_dd R,
          ← div_eq_mul_inv (V_dd / R) N]
    exact ⟨h_sum, h_ipk⟩
  have h1 : m186g_nStepPrechargeDiss C V_dd 0 = E_1step := by
    have h0 := (h_gen 0).1
    have hN1 : m186g_natCast 1 = (1 : F) := zero_add 1
    rw [hN1, p186g_div_one] at h0
    exact h0
  have h2_half : m186g_nStepPrechargeDiss C V_dd 1 = ((1 : F) / 2) * E_1step := by
    have h1s := (h_gen 1).1
    have hN2 : m186g_natCast 2 = (2 : F) := by
      show (0 + (1 : F)) + 1 = 1 + 1
      rw [zero_add]
    rw [hN2, div_eq_mul_inv E_1step 2, mul_comm E_1step (inv 2),
        ← one_mul (inv 2), ← div_eq_mul_inv 1 2] at h1s
    exact h1s
  have h2_quarter : m186g_nStepPrechargeDiss C V_dd 1 = ((1 : F) / 4) * C * sq V_dd := by
    rw [h2_half]
    show ((1 : F) / 2) * (((1 : F) / 2) * C * sq V_dd) = ((1 : F) / 4) * C * sq V_dd
    have h_q : ((1 : F) / 2) * ((1 : F) / 2) = (1 : F) / 4 := by
      rw [div_eq_mul_inv 1 2, one_mul, ← p186g_inv_mul p186g_two_ne_zero p186g_two_ne_zero,
          ← p186g_four_eq_two_mul_two, ← one_mul (inv 4), ← div_eq_mul_inv 1 4]
    rw [← mul_assoc ((1 : F) / 2) (((1 : F) / 2) * C) (sq V_dd),
        ← mul_assoc ((1 : F) / 2) ((1 : F) / 2) C, h_q]
  have h2_inrush : (V_dd / 2) / R = ((1 : F) / 2) * (V_dd / R) := by
    rw [div_eq_mul_inv (V_dd / 2) R, div_eq_mul_inv V_dd 2,
        mul_assoc V_dd (inv 2) (inv R), mul_comm (inv 2) (inv R),
        ← mul_assoc V_dd (inv R) (inv 2), mul_comm (V_dd * inv R) (inv 2),
        ← div_eq_mul_inv V_dd R, ← one_mul (inv 2), ← div_eq_mul_inv 1 2]
  have hE1_pos : (0 : F) < E_1step :=
    OrderedField.mul_pos (OrderedField.mul_pos (p186g_div_pos OrderedField.zero_lt_one p186g_two_pos) hC) (sq_pos_of_ne_zero (ne_of_gt hV))
  exact ⟨p186g_step_energy_conservation_law C, h1, ⟨h2_quarter, h2_half, h2_inrush⟩, h_gen, ⟨hE1_pos, p186g_div_pos hV hR⟩⟩


/-! ### Theorem 186.35 (`m186_flyback_inductive_turnoff_rcd_clamp_exact_peak_voltage_ceiling`) -/

/-- Stored magnetic turn-off energy `E_L = (1 / 2) * L * I_pk²` in switched inductor `L` at peak current `I_pk`. -/
def m186g_inductorTurnoffEnergy {F : Type u} [OrderedField F] (L I_pk : F) : F :=
  ((1 : F) / 2) * L * sq I_pk

/-- Closed-form One-Shot Minimum Stock Snubber / RCD Clamp Capacitance
    `C_min = (L * I_pk²) / (V_max² - V_rail²)` guaranteeing peak switch voltage `V_peak ≤ V_max`. -/
def m186g_minClampCap {F : Type u} [OrderedField F] (L I_pk V_rail V_max : F) : F :=
  (L * sq I_pk) / (sq V_max - sq V_rail)

/-- **Theorem 186.35 (`m186_flyback_inductive_turnoff_rcd_clamp_exact_peak_voltage_ceiling`)**:
    **One-Shot Flyback / Inductive Turn-Off RCD Clamp Exact Peak-Voltage Ceiling & Avalanche Prevention**:
    Over `[OrderedField F]`, given switched inductance `L > 0` carrying peak turn-off current `I_pk > 0`
    dumped into a clamp capacitor `C_clamp > 0` pre-biased at `V_rail ≥ 0` with transistor avalanche
    rating `V_max > V_rail`:
    (a) **Exact Lossless Peak-Squared Identity**: from lossless energy balance
        `((1 : F) / 2) * C_clamp * (sq V_peak - sq V_rail) = ((1 : F) / 2) * L * sq I_pk`,
        `sq V_peak = sq V_rail + (L * sq I_pk) / C_clamp`,
    (b) **Lossless Upper-Envelope Monotonicity**: any resistive RCD clamp dissipation `E_diss ≥ 0`
        satisfying `((1 : F) / 2) * C_clamp * (sq V_peak_diss - sq V_rail) + E_diss = ((1 : F) / 2) * L * sq I_pk`
        satisfies `V_peak_diss ≤ V_peak` (for `V_peak_diss ≥ 0`, `V_peak ≥ 0`),
    (c) **One-Shot Minimum Stock Clamp Sizing Certificate**: `0 < m186g_minClampCap L I_pk V_rail V_max`,
        and choosing any stock capacitor `C_clamp ≥ m186g_minClampCap L I_pk V_rail V_max` guarantees
        `V_peak_diss ≤ V_max` (and strictly `V_peak_diss < V_max` whenever `C_clamp > C_min` or `E_diss > 0`)! -/
theorem m186_flyback_inductive_turnoff_rcd_clamp_exact_peak_voltage_ceiling
    {F : Type u} [OrderedField F]
    {L I_pk C_clamp V_rail V_max : F}
    (hL : (0 : F) < L) (hI : (0 : F) < I_pk) (hC : (0 : F) < C_clamp)
    (hVrail : (0 : F) ≤ V_rail) (hVmax : V_rail < V_max) :
    let C_min := m186g_minClampCap L I_pk V_rail V_max
    (0 : F) < C_min ∧
    (∀ {V_peak : F},
      ((1 : F) / 2) * C_clamp * (sq V_peak - sq V_rail) =
        m186g_inductorTurnoffEnergy L I_pk →
      sq V_peak = sq V_rail + (L * sq I_pk) / C_clamp) ∧
    (∀ {V_peak V_peak_diss E_diss : F},
      (0 : F) ≤ V_peak → (0 : F) ≤ V_peak_diss → (0 : F) ≤ E_diss →
      ((1 : F) / 2) * C_clamp * (sq V_peak - sq V_rail) =
        m186g_inductorTurnoffEnergy L I_pk →
      ((1 : F) / 2) * C_clamp * (sq V_peak_diss - sq V_rail) + E_diss =
        m186g_inductorTurnoffEnergy L I_pk →
      V_peak_diss ≤ V_peak) ∧
    (∀ {V_peak_diss E_diss : F},
      (0 : F) ≤ V_peak_diss → (0 : F) ≤ E_diss →
      ((1 : F) / 2) * C_clamp * (sq V_peak_diss - sq V_rail) + E_diss =
        m186g_inductorTurnoffEnergy L I_pk →
      (C_min ≤ C_clamp → V_peak_diss ≤ V_max) ∧
      (C_min < C_clamp ∨ (0 : F) < E_diss → C_min ≤ C_clamp → V_peak_diss < V_max)) := by
  intro C_min
  have hVmax_nonneg : (0 : F) ≤ V_max := le_of_lt (p186g_lt_of_le_of_lt hVrail hVmax)
  have h_sq_lt : sq V_rail < sq V_max :=
    (p186g_sq_lt_sq_iff_of_nonneg hVrail hVmax_nonneg).mpr hVmax
  have h_dv2_pos : (0 : F) < sq V_max - sq V_rail :=
    (p186g_lt_iff_sub_pos (sq V_rail) (sq V_max)).mp h_sq_lt
  have hLI2_pos : (0 : F) < L * sq I_pk :=
    OrderedField.mul_pos hL (sq_pos_of_ne_zero (ne_of_gt hI))
  have hCmin_pos : (0 : F) < C_min := p186g_div_pos hLI2_pos h_dv2_pos
  have h_half_pos : (0 : F) < (1 : F) / 2 :=
    p186g_div_pos OrderedField.zero_lt_one p186g_two_pos
  have h_half_ne : ((1 : F) / 2) ≠ 0 := ne_of_gt h_half_pos
  have h_halfC_pos : (0 : F) < ((1 : F) / 2) * C_clamp :=
    OrderedField.mul_pos h_half_pos hC
  have hC_ne : C_clamp ≠ 0 := ne_of_gt hC
  have h_lossless_eq : ∀ {V_peak : F},
      ((1 : F) / 2) * C_clamp * (sq V_peak - sq V_rail) =
        m186g_inductorTurnoffEnergy L I_pk →
      sq V_peak = sq V_rail + (L * sq I_pk) / C_clamp := by
    intro V_peak hbal
    unfold m186g_inductorTurnoffEnergy at hbal
    rw [mul_assoc ((1 : F) / 2) C_clamp (sq V_peak - sq V_rail),
        mul_assoc ((1 : F) / 2) L (sq I_pk)] at hbal
    have h_c_eq : C_clamp * (sq V_peak - sq V_rail) = L * sq I_pk :=
      NonOrderedField.eq_of_mul_left_cancel (K := F) h_half_ne hbal
    have h_diff : sq V_peak - sq V_rail = (L * sq I_pk) / C_clamp :=
      (NonOrderedField.eq_div_iff_mul_eq (K := F) hC_ne).mpr h_c_eq
    calc sq V_peak
      _ = sq V_rail + (sq V_peak - sq V_rail) := by
        rw [add_comm (sq V_rail) _]
        exact (p186g_sub_add_cancel (sq V_peak) (sq V_rail)).symm
      _ = sq V_rail + (L * sq I_pk) / C_clamp := by rw [h_diff]
  have h_envelope : ∀ {V_peak V_peak_diss E_diss : F},
      (0 : F) ≤ V_peak → (0 : F) ≤ V_peak_diss → (0 : F) ≤ E_diss →
      ((1 : F) / 2) * C_clamp * (sq V_peak - sq V_rail) =
        m186g_inductorTurnoffEnergy L I_pk →
      ((1 : F) / 2) * C_clamp * (sq V_peak_diss - sq V_rail) + E_diss =
        m186g_inductorTurnoffEnergy L I_pk →
      V_peak_diss ≤ V_peak := by
    intro V_peak V_peak_diss E_diss hVp hVpd hEd h0 hd
    have h_diff_eq :
        (((1 : F) / 2) * C_clamp) * (sq V_peak - sq V_peak_diss) = E_diss := by
      have h_sub :
          ((1 : F) / 2) * C_clamp * (sq V_peak - sq V_rail) -
          ((1 : F) / 2) * C_clamp * (sq V_peak_diss - sq V_rail) = E_diss := by
        rw [h0, ← hd]
        exact p186g_add_sub_cancel_left _ E_diss
      rw [← mul_sub (((1 : F) / 2) * C_clamp),
          p186g_sub_sub_sub_cancel_right (sq V_peak) (sq V_peak_diss) (sq V_rail)] at h_sub
      exact h_sub
    have h_sq_diff_nonneg : (0 : F) ≤ sq V_peak - sq V_peak_diss := by
      apply p186g_nonneg_of_mul_nonneg_left h_halfC_pos
      rw [h_diff_eq]
      exact hEd
    have h_sq_le : sq V_peak_diss ≤ sq V_peak :=
      (p186g_le_iff_sub_nonneg (sq V_peak_diss) (sq V_peak)).mpr h_sq_diff_nonneg
    exact (p186g_sq_le_sq_iff_of_nonneg hVpd hVp).mp h_sq_le
  refine ⟨hCmin_pos, h_lossless_eq, h_envelope, ?_⟩
  intro V_peak_diss E_diss hVpd hEd hd
  unfold m186g_inductorTurnoffEnergy at hd
  have h_cmin_eq : C_min * (sq V_max - sq V_rail) = L * sq I_pk := by
    show ((L * sq I_pk) / (sq V_max - sq V_rail)) * (sq V_max - sq V_rail) = L * sq I_pk
    rw [mul_comm _ (sq V_max - sq V_rail)]
    exact NonOrderedField.mul_div_cancel_left (K := F) (L * sq I_pk) (ne_of_gt h_dv2_pos)
  have h_le_case : C_min ≤ C_clamp → V_peak_diss ≤ V_max := by
    intro hC_ge
    have h_mul_le : L * sq I_pk ≤ C_clamp * (sq V_max - sq V_rail) := by
      rw [← h_cmin_eq, mul_comm C_min _, mul_comm C_clamp _]
      exact (p186g_mul_le_mul_left_iff h_dv2_pos).mpr hC_ge
    have h_half_le :
        ((1 : F) / 2) * L * sq I_pk ≤ ((1 : F) / 2) * C_clamp * (sq V_max - sq V_rail) := by
      rw [mul_assoc ((1 : F) / 2) L (sq I_pk),
          mul_assoc ((1 : F) / 2) C_clamp (sq V_max - sq V_rail)]
      exact (p186g_mul_le_mul_left_iff h_half_pos).mpr h_mul_le
    have h_lhs_le :
        ((1 : F) / 2) * C_clamp * (sq V_peak_diss - sq V_rail) ≤
        ((1 : F) / 2) * L * sq I_pk := by
      apply (p186g_le_iff_sub_nonneg _ _).mpr
      rw [← hd, p186g_add_sub_cancel_left]
      exact hEd
    have h_chain := p186g_le_trans h_lhs_le h_half_le
    have h_sub_le : sq V_peak_diss - sq V_rail ≤ sq V_max - sq V_rail :=
      (p186g_mul_le_mul_left_iff h_halfC_pos).mp h_chain
    have h_sq_le : sq V_peak_diss ≤ sq V_max := by
      apply (p186g_le_iff_sub_nonneg (sq V_peak_diss) (sq V_max)).mpr
      rw [← p186g_sub_sub_sub_cancel_right (sq V_max) (sq V_peak_diss) (sq V_rail)]
      exact (p186g_le_iff_sub_nonneg _ _).mp h_sub_le
    exact (p186g_sq_le_sq_iff_of_nonneg hVpd hVmax_nonneg).mp h_sq_le
  have h_lt_case :
      C_min < C_clamp ∨ (0 : F) < E_diss → C_min ≤ C_clamp → V_peak_diss < V_max := by
    intro h_strict hC_ge
    have h_chain_lt :
        ((1 : F) / 2) * C_clamp * (sq V_peak_diss - sq V_rail) <
        ((1 : F) / 2) * C_clamp * (sq V_max - sq V_rail) := by
      cases h_strict with
      | inl hC_gt =>
        have h_mul_lt : L * sq I_pk < C_clamp * (sq V_max - sq V_rail) := by
          rw [← h_cmin_eq, mul_comm C_min _, mul_comm C_clamp _]
          exact (p186g_mul_lt_mul_left_iff h_dv2_pos).mpr hC_gt
        have h_half_lt :
            ((1 : F) / 2) * L * sq I_pk < ((1 : F) / 2) * C_clamp * (sq V_max - sq V_rail) := by
          rw [mul_assoc ((1 : F) / 2) L (sq I_pk),
              mul_assoc ((1 : F) / 2) C_clamp (sq V_max - sq V_rail)]
          exact (p186g_mul_lt_mul_left_iff h_half_pos).mpr h_mul_lt
        have h_lhs_le :
            ((1 : F) / 2) * C_clamp * (sq V_peak_diss - sq V_rail) ≤
            ((1 : F) / 2) * L * sq I_pk := by
          apply (p186g_le_iff_sub_nonneg _ _).mpr
          rw [← hd, p186g_add_sub_cancel_left]
          exact hEd
        exact p186g_lt_of_le_of_lt h_lhs_le h_half_lt
      | inr hEd_pos =>
        have h_mul_le : L * sq I_pk ≤ C_clamp * (sq V_max - sq V_rail) := by
          rw [← h_cmin_eq, mul_comm C_min _, mul_comm C_clamp _]
          exact (p186g_mul_le_mul_left_iff h_dv2_pos).mpr hC_ge
        have h_half_le :
            ((1 : F) / 2) * L * sq I_pk ≤ ((1 : F) / 2) * C_clamp * (sq V_max - sq V_rail) := by
          rw [mul_assoc ((1 : F) / 2) L (sq I_pk),
              mul_assoc ((1 : F) / 2) C_clamp (sq V_max - sq V_rail)]
          exact (p186g_mul_le_mul_left_iff h_half_pos).mpr h_mul_le
        have h_lhs_lt :
            ((1 : F) / 2) * C_clamp * (sq V_peak_diss - sq V_rail) <
            ((1 : F) / 2) * L * sq I_pk := by
          apply (p186g_lt_iff_sub_pos _ _).mpr
          rw [← hd, p186g_add_sub_cancel_left]
          exact hEd_pos
        exact p186g_lt_of_lt_of_le h_lhs_lt h_half_le
    have h_sub_lt : sq V_peak_diss - sq V_rail < sq V_max - sq V_rail :=
      (p186g_mul_lt_mul_left_iff h_halfC_pos).mp h_chain_lt
    have h_sq_lt2 : sq V_peak_diss < sq V_max := by
      have h_add := p186g_add_lt_add_right h_sub_lt (sq V_rail)
      rw [p186g_sub_add_cancel (sq V_peak_diss) (sq V_rail),
          p186g_sub_add_cancel (sq V_max) (sq V_rail)] at h_add
      exact h_add
    exact (p186g_sq_lt_sq_iff_of_nonneg hVpd hVmax_nonneg).mp h_sq_lt2
  exact ⟨h_le_case, h_lt_case⟩

end M186PartGUnconditionalStabilityAndDeadbeatDamping
-- END M186 PART G

-- BEGIN M186 PART H
section M186PartHFaultImmuneQuadStockAndRippleZeroing

/-!
================================================================================
MODULE 186 — PART H (`T186.36–T186.40`):
FAULT-IMMUNE `2×2` MOORE–SHANNON QUAD-STOCK SYNTHESIS, BOUCHEROT LC RESONANT
SHORT-CIRCUIT FIREWALL, `GF5` / 4-PHASE QUADRATURE RIPPLE EXTINCTION,
COUPLED-INDUCTOR EXACT ZERO-RIPPLE STEERING & PASSIVE ANALOG VOTING ATTENUATION
================================================================================
Resolves Root Cause #8 of Iterative Circuit Design:
  - Component thermal power over-stress (`4×` per-part power derating with zero value shift),
  - Single-point catastrophic open/short component failure (`R_s / 2 > 0` under any single short,
    `(3 / 2) * R_s > 0` under any single open, and `0 A` healthy H-bridge cross-tie current),
  - Load short-circuit rail collapse (`0 A` source fault current via Boucherot LC tank firewall),
  - Multi-phase AC & cyclic switching power-rail ripple (`0` `2ω` ripple + `0 A` neutral wire +
    `GF5` 4-point character annihilation + `L1 = M` coupled-inductor zero-ripple steering),
  - Single-channel reference drift/faults (`(N + 1)×` voltage and `(N + 1)²×` energy suppression).
================================================================================
-/

/-! ### Private Constructive Field & Finite-Sum Helpers (`p186h_*`) -/

private theorem p186h_nof_one_mul {K : Type u} [NonOrderedField K] (a : K) : (1 : K) * a = a :=
  NonOrderedField.one_mul a

private theorem p186h_nof_mul_one {K : Type u} [NonOrderedField K] (a : K) : a * (1 : K) = a :=
  NonOrderedField.mul_one a

private theorem p186h_nof_neg_zero {K : Type u} [NonOrderedField K] : -(0 : K) = 0 :=
  (NonOrderedField.eq_neg_of_add_eq_zero (NonOrderedField.zero_add (0 : K))).symm

private theorem p186h_nof_neg_neg {K : Type u} [NonOrderedField K] (a : K) : -(-a) = a :=
  (NonOrderedField.eq_neg_of_add_eq_zero (NonOrderedField.neg_add_cancel a)).symm

private theorem p186h_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  rw [NonOrderedField.mul_comm (-a) b, NonOrderedField.mul_neg, NonOrderedField.mul_comm b a]

private theorem p186h_nof_neg_mul_neg {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * (-b) = a * b := by
  rw [NonOrderedField.mul_neg, p186h_nof_neg_mul, p186h_nof_neg_neg]

private theorem p186h_nof_neg_add {K : Type u} [NonOrderedField K] (a b : K) :
    -(a + b) = (-a) + (-b) := by
  apply Eq.symm
  apply NonOrderedField.eq_neg_of_add_eq_zero
  have ha : a + (-a) = 0 := NonOrderedField.add_neg_cancel a
  have hb : b + (-b) = 0 := NonOrderedField.add_neg_cancel b
  have hz : (0 : K) + 0 = 0 := NonOrderedField.add_zero 0
  calc (a + b) + ((-a) + (-b))
    _ = (a + (-a)) + (b + (-b)) := NonOrderedField.add_add_add_comm a b (-a) (-b)
    _ = (0 : K) + 0 := by rw [ha, hb]
    _ = 0 := hz

private theorem p186h_nof_neg_ne_zero {K : Type u} [NonOrderedField K] {a : K} (ha : a ≠ 0) :
    -a ≠ 0 := by
  intro hna
  apply ha
  calc a
    _ = -(-a) := (p186h_nof_neg_neg a).symm
    _ = -(0 : K) := by rw [hna]
    _ = 0 := p186h_nof_neg_zero

private theorem p186h_nof_zero_div {K : Type u} [NonOrderedField K] (b : K) :
    (0 : K) / b = 0 := by
  rw [NonOrderedField.div_def, NonOrderedField.zero_mul]

private theorem p186h_nof_add_div {K : Type u} [NonOrderedField K] (a b c : K) :
    (a + b) / c = a / c + b / c := by
  rw [NonOrderedField.div_def, NonOrderedField.right_distrib,
      ← NonOrderedField.div_def, ← NonOrderedField.div_def]

private theorem p186h_nof_neg_div {K : Type u} [NonOrderedField K] (a c : K) :
    (-a) / c = -(a / c) := by
  rw [NonOrderedField.div_def, p186h_nof_neg_mul, ← NonOrderedField.div_def]

private theorem p186h_nof_sub_div {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) / c = a / c - b / c := by
  rw [NonOrderedField.sub_def a b, p186h_nof_add_div, p186h_nof_neg_div,
      ← NonOrderedField.sub_def]

private theorem p186h_nof_div_neg {K : Type u} [NonOrderedField K] (a : K) {c : K} (hc : c ≠ 0) :
    a / (-c) = -(a / c) := by
  apply Eq.symm
  apply (NonOrderedField.eq_div_iff_mul_eq (p186h_nof_neg_ne_zero hc)).mpr
  rw [p186h_nof_neg_mul_neg]
  exact NonOrderedField.mul_div_cancel_left a hc

private theorem p186h_nof_mul_div_assoc {K : Type u} [NonOrderedField K] (a b c : K) :
    (a * b) / c = a * (b / c) := by
  rw [NonOrderedField.div_def, NonOrderedField.mul_assoc, ← NonOrderedField.div_def]

private theorem p186h_nof_div_div {K : Type u} [NonOrderedField K] (a : K) {b c : K}
    (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := NonOrderedField.mul_ne_zero hb hc
  apply (NonOrderedField.eq_div_iff_mul_eq hbc).mpr
  calc (b * c) * ((a / b) / c)
    _ = b * (c * ((a / b) / c)) := NonOrderedField.mul_assoc b c ((a / b) / c)
    _ = b * (a / b) := by rw [NonOrderedField.mul_div_cancel_left (a / b) hc]
    _ = a := NonOrderedField.mul_div_cancel_left a hb

private theorem p186h_nof_div_mul_div {K : Type u} [NonOrderedField K] (a c : K) {b d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := NonOrderedField.mul_ne_zero hb hd
  apply (NonOrderedField.eq_div_iff_mul_eq hbd).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := NonOrderedField.mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by
      rw [NonOrderedField.mul_div_cancel_left a hb, NonOrderedField.mul_div_cancel_left c hd]

private theorem p186h_two_pos {F : Type u} [OrderedField F] : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p186h_three_pos {F : Type u} [OrderedField F] : (0 : F) < 3 :=
  add_pos p186h_two_pos OrderedField.zero_lt_one

private theorem p186h_four_pos {F : Type u} [OrderedField F] : (0 : F) < 4 :=
  add_pos p186h_two_pos p186h_two_pos

private theorem p186h_two_ne_zero {F : Type u} [OrderedField F] : (2 : F) ≠ 0 :=
  ne_of_gt p186h_two_pos

private theorem p186h_four_ne_zero {F : Type u} [OrderedField F] : (4 : F) ≠ 0 :=
  ne_of_gt p186h_four_pos

private theorem p186h_two_mul {F : Type u} [OrderedField F] (x : F) : (2 : F) * x = x + x := by
  change (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem p186h_two_mul_two {F : Type u} [OrderedField F] : (2 : F) * 2 = 4 := by
  rw [p186h_two_mul 2]
  rfl

private theorem p186h_mul_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl ha_pos =>
    cases (le_iff_lt_or_eq 0 b).mp hb with
    | inl hb_pos => exact le_of_lt (OrderedField.mul_pos ha_pos hb_pos)
    | inr hb_zero =>
      rw [← hb_zero, mul_zero]
      exact le_refl 0
  | inr ha_zero =>
    rw [← ha_zero, zero_mul]
    exact le_refl 0

private theorem p186h_inv_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) :
    (0 : F) < inv a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  cases OrderedField.lt_trichotomy 0 (inv a) with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl heq0 =>
      have h10 : (1 : F) = 0 := by
        calc (1 : F)
          _ = a * inv a := (mul_inv_cancel ha_ne).symm
          _ = a * 0 := by rw [← heq0]
          _ = 0 := mul_zero a
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h10)
    | inr hneg =>
      have hpos_neg : (0 : F) < -(inv a) := neg_pos_of_neg hneg
      have hm : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha hpos_neg
      rw [mul_neg, mul_inv_cancel ha_ne] at hm
      have hadd : (1 : F) + 0 < 1 + (-1) := OrderedField.add_lt_add_left hm 1
      rw [add_zero, add_neg_cancel] at hadd
      exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans OrderedField.zero_lt_one hadd))

private theorem p186h_div_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p186h_inv_pos hb)

private theorem p186h_half_add_half {F : Type u} [OrderedField F] (x : F) :
    x / 2 + x / 2 = x := by
  calc x / 2 + x / 2
    _ = (x + x) / 2 := (p186h_nof_add_div x x 2).symm
    _ = (2 * x) / 2 := by rw [← p186h_two_mul x]
    _ = (x * 2) / 2 := by rw [mul_comm 2 x]
    _ = x := NonOrderedField.mul_div_cancel_right x p186h_two_ne_zero

private theorem p186h_sub_half {F : Type u} [OrderedField F] (x : F) :
    x - x / 2 = x / 2 := by
  calc x - x / 2
    _ = (x / 2 + x / 2) - x / 2 := by rw [p186h_half_add_half x]
    _ = x / 2 + (x / 2 - x / 2) := by
      rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
    _ = x / 2 + 0 := by rw [sub_self]
    _ = x / 2 := add_zero (x / 2)


/-! ### Public Definitions (`m186h_*`) for Fault-Immune Quad-Stock, Boucherot Tank, Quadrature/`GF5`, Coupled Inductor & Passive Voting -/

/-- Parallel resistance combination `R₁ ∥ R₂ = (R₁ * R₂) / (R₁ + R₂)` over `[OrderedField F]`,
    evaluating cleanly to `0` when either branch suffers a `0 Ω` dead short while the partner stays positive. -/
def m186h_parRes {F : Type u} [OrderedField F] (R1 R2 : F) : F :=
  (R1 * R2) / (R1 + R2)

/-- `2×2` Moore–Shannon Series-of-Parallels Quad-Stock Cell `(R₁₁ ∥ R₁₂) + (R₂₁ ∥ R₂₂)`. -/
def m186h_quadSeriesParRes {F : Type u} [OrderedField F] (R11 R12 R21 R22 : F) : F :=
  m186h_parRes R11 R12 + m186h_parRes R21 R22

/-- `2×2` Moore–Shannon Parallel-of-Series Dual Quad-Stock Cell `(R₁₁ + R₂₁) ∥ (R₁₂ + R₂₂)`. -/
def m186h_quadParSeriesRes {F : Type u} [OrderedField F] (R11 R21 R12 R22 : F) : F :=
  m186h_parRes (R11 + R21) (R12 + R22)

/-- Conductance-domain `2×2` Series-of-Parallels Quad-Stock Resistance `1 / (g₁₁ + g₁₂) + 1 / (g₂₁ + g₂₂)`,
    capturing open-circuit (`0 S` conductance) burn-out faults directly without singular `∞ Ω` values. -/
def m186h_quadCondStageRes {F : Type u} [OrderedField F] (g11 g12 g21 g22 : F) : F :=
  (1 : F) / (g11 + g12) + (1 : F) / (g21 + g22)

/-- Symmetric 4-phase `90°`-quadrature AC bus `(c, s, -c, -s) : Fin 4 → F`. -/
def m186h_quad4PhaseVec {F : Type u} [OrderedField F] (c s : F) : Fin 4 → F :=
  fun k =>
    if k.val = 0 then c
    else if k.val = 1 then s
    else if k.val = 2 then -c
    else -s

/-- Natural-number exponentiation `base^k` in `GF5` for cyclic Galois NTT harmonic clocks. -/
def m186h_gf5Pow (base : GF5) : Nat → GF5
  | 0 => GF5.z1
  | k + 1 => m186h_gf5Pow base k * base

/-- 4-point `GF5` cyclic harmonic sum `∑_{k=0}^3 (2^m)^k` over the 4-phase Galois clock `2^k`. -/
def m186h_gf5HarmonicSum (m : Nat) : GF5 :=
  m175_nof_finSum 4 (fun k => m186h_gf5Pow (m186h_gf5Pow GF5.z2 m) k.val)

/-- Canonical constructive embedding `Nat → F` into any `[OrderedField F]`. -/
def m186h_natCast {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | n + 1 => m186h_natCast n + 1

/-- `(N + 1)`-branch redundant reference bus with `N` healthy channels at `V_nom` and `1` faulted
    channel `k_fault : Fin (N + 1)` carrying `V_nom + dV_fault`. -/
def m186h_votingBranchSrc {F : Type u} [OrderedField F]
    (N : Nat) (k_fault : Fin (N + 1)) (V_nom dV_fault : F) : Fin (N + 1) → F :=
  fun i => V_nom + (if k_fault = i then dV_fault else 0)


/-! ### Theorem 186.36: Moore–Shannon `2×2` Quad-Stock Synthesis (`T186.36`) -/

private theorem p186h_parRes_self {F : Type u} [OrderedField F] {R_s : F} (hR : (0 : F) < R_s) :
    m186h_parRes R_s R_s = R_s / 2 := by
  unfold m186h_parRes
  have hRs_ne : R_s ≠ 0 := ne_of_gt hR
  have hsum_pos : (0 : F) < R_s + R_s := add_pos hR hR
  have hsum_ne : R_s + R_s ≠ 0 := ne_of_gt hsum_pos
  apply Eq.symm
  apply (NonOrderedField.eq_div_iff_mul_eq hsum_ne).mpr
  calc (R_s + R_s) * (R_s / 2)
    _ = (2 * R_s) * (R_s / 2) := by rw [← p186h_two_mul R_s]
    _ = (R_s * 2) * (R_s / 2) := by rw [mul_comm 2 R_s]
    _ = R_s * (2 * (R_s / 2)) := mul_assoc R_s 2 (R_s / 2)
    _ = R_s * R_s := by
      rw [NonOrderedField.mul_div_cancel_left R_s p186h_two_ne_zero]

private theorem p186h_parRes_zero_left {F : Type u} [OrderedField F] (R_s : F) :
    m186h_parRes 0 R_s = 0 := by
  unfold m186h_parRes
  rw [zero_mul, p186h_nof_zero_div]

private theorem p186h_parRes_zero_right {F : Type u} [OrderedField F] (R_s : F) :
    m186h_parRes R_s 0 = 0 := by
  unfold m186h_parRes
  rw [mul_zero, p186h_nof_zero_div]

private theorem p186h_one_div_one_div {F : Type u} [OrderedField F] {R_s : F} (hR : R_s ≠ 0) :
    (1 : F) / ((1 : F) / R_s) = R_s := by
  have h_inv_ne : (1 : F) / R_s ≠ 0 := by
    intro h0
    have h10 : (1 : F) = 0 := by
      calc (1 : F)
        _ = R_s * ((1 : F) / R_s) := (NonOrderedField.mul_div_cancel_left 1 hR).symm
        _ = R_s * 0 := by rw [h0]
        _ = 0 := mul_zero R_s
    exact NonOrderedField.one_ne_zero h10
  apply Eq.symm
  apply (NonOrderedField.eq_div_iff_mul_eq h_inv_ne).mpr
  rw [mul_comm ((1 : F) / R_s) R_s]
  exact NonOrderedField.mul_div_cancel_left 1 hR

private theorem p186h_one_div_double_cond {F : Type u} [OrderedField F] {R_s : F}
    (hR : (0 : F) < R_s) :
    (1 : F) / ((1 : F) / R_s + (1 : F) / R_s) = R_s / 2 := by
  have hRs_ne : R_s ≠ 0 := ne_of_gt hR
  have h_cond_pos : (0 : F) < (1 : F) / R_s := p186h_div_pos OrderedField.zero_lt_one hR
  have h_sum_ne : (1 : F) / R_s + (1 : F) / R_s ≠ 0 :=
    ne_of_gt (add_pos h_cond_pos h_cond_pos)
  apply Eq.symm
  apply (NonOrderedField.eq_div_iff_mul_eq h_sum_ne).mpr
  calc ((1 : F) / R_s + (1 : F) / R_s) * (R_s / 2)
    _ = (((1 : F) + 1) / R_s) * (R_s / 2) := by rw [← p186h_nof_add_div 1 1 R_s]
    _ = ((2 : F) / R_s) * (R_s / 2) := rfl
    _ = ((2 : F) * R_s) / (R_s * 2) := p186h_nof_div_mul_div 2 R_s hRs_ne p186h_two_ne_zero
    _ = ((2 : F) * R_s) / ((2 : F) * R_s) := by rw [mul_comm R_s 2]
    _ = 1 := by
      have h2R_ne : (2 : F) * R_s ≠ 0 := NonOrderedField.mul_ne_zero p186h_two_ne_zero hRs_ne
      rw [div_eq_mul_inv, mul_inv_cancel h2R_ne]

private theorem p186h_one_plus_half_mul {F : Type u} [OrderedField F] (R_s : F) :
    R_s + R_s / 2 = ((3 : F) / 2) * R_s := by
  calc R_s + R_s / 2
    _ = (R_s / 2 + R_s / 2) + R_s / 2 := by rw [p186h_half_add_half R_s]
    _ = (((1 : F) * R_s) / 2 + ((1 : F) * R_s) / 2) + ((1 : F) * R_s) / 2 := by
      rw [one_mul]
    _ = (((1 : F) * R_s + (1 : F) * R_s) + (1 : F) * R_s) / 2 := by
      rw [← p186h_nof_add_div, ← p186h_nof_add_div]
    _ = ((((1 : F) + 1) + 1) * R_s) / 2 := by
      rw [← add_mul, ← add_mul]
    _ = ((3 : F) * R_s) / 2 := rfl
    _ = ((3 : F) / 2) * R_s := by
      rw [mul_comm (3 : F) R_s, p186h_nof_mul_div_assoc, mul_comm R_s ((3 : F) / 2)]

/-- **Theorem 186.36 (`m186_moore_shannon_quad_stock_exact_value_4x_power_derating_and_open_short_survival`)**:
    **`2×2` Series-Parallel Moore–Shannon Quad-Stock Cell Synthesis over `[OrderedField F]`**:
    Built from 4 identical COTS stock resistors `R_s > 0`:
    1. **Zero Nominal Value Shift**: `R_s / 2 + R_s / 2 = R_s`, and `(R_s ∥ R_s) + (R_s ∥ R_s)`,
       `(R_s + R_s) ∥ (R_s + R_s)`, and the conductance-stage quad all equal `R_s` identically;
    2. **`4×` Per-Component Power Derating & Zero Healthy Bridge Current**: under terminal voltage `V`,
       for ANY cross-bridge conductance `g_br ≥ 0` between mid-nodes `V_A, V_B` obeying nodal KCL,
       `V_A = V / 2`, `V_B = V / 2`, cross-bridge current `I_br = g_br * (V_A - V_B) = 0`,
       each part carries voltage `V / 2` and current `(V / R_s) / 2`, and dissipates
       `(V / 2) * ((V / R_s) / 2) = sq V / (4 * R_s) = (V * (V / R_s)) / 4`;
    3. **Single-Open & Single-Short Catastrophic Fault Survival**: across ALL 4 component positions,
       any single dead short (`0 Ω`) yields effective resistance `R_s / 2 > 0` (zero bus short), and
       any single burn-open fault (`0 S` conductance) yields `(3 / 2) * R_s > 0` (zero blackout)! -/
theorem m186_moore_shannon_quad_stock_exact_value_4x_power_derating_and_open_short_survival
    {F : Type u} [OrderedField F] (R_s : F) (hR : (0 : F) < R_s) :
    (R_s / 2 + R_s / 2 = R_s ∧
     m186h_quadSeriesParRes R_s R_s R_s R_s = R_s ∧
     m186h_quadParSeriesRes R_s R_s R_s R_s = R_s ∧
     m186h_quadCondStageRes ((1 : F) / R_s) ((1 : F) / R_s)
                            ((1 : F) / R_s) ((1 : F) / R_s) = R_s) ∧
    (∀ (V V_A V_B g_br : F),
      (0 : F) ≤ g_br →
      (V - V_A) / R_s = V_A / R_s + g_br * (V_A - V_B) →
      (V - V_B) / R_s + g_br * (V_A - V_B) = V_B / R_s →
      V_A = V / 2 ∧
      V_B = V / 2 ∧
      g_br * (V_A - V_B) = 0 ∧
      V - V_A = V / 2 ∧
      (V / 2) / R_s = (V / R_s) / 2 ∧
      (V / 2) * ((V / R_s) / 2) = sq V / (4 * R_s) ∧
      sq V / (4 * R_s) = (V * (V / R_s)) / 4) ∧
    (m186h_quadSeriesParRes 0 R_s R_s R_s = R_s / 2 ∧
     m186h_quadSeriesParRes R_s 0 R_s R_s = R_s / 2 ∧
     m186h_quadSeriesParRes R_s R_s 0 R_s = R_s / 2 ∧
     m186h_quadSeriesParRes R_s R_s R_s 0 = R_s / 2 ∧
     (0 : F) < R_s / 2 ∧
     m186h_quadCondStageRes 0 ((1 : F) / R_s) ((1 : F) / R_s) ((1 : F) / R_s) =
       ((3 : F) / 2) * R_s ∧
     m186h_quadCondStageRes ((1 : F) / R_s) 0 ((1 : F) / R_s) ((1 : F) / R_s) =
       ((3 : F) / 2) * R_s ∧
     m186h_quadCondStageRes ((1 : F) / R_s) ((1 : F) / R_s) 0 ((1 : F) / R_s) =
       ((3 : F) / 2) * R_s ∧
     m186h_quadCondStageRes ((1 : F) / R_s) ((1 : F) / R_s) ((1 : F) / R_s) 0 =
       ((3 : F) / 2) * R_s ∧
     (0 : F) < ((3 : F) / 2) * R_s) := by
  have hRs_ne : R_s ≠ 0 := ne_of_gt hR
  have h_par_self : m186h_parRes R_s R_s = R_s / 2 := p186h_parRes_self hR
  have h_nom_sp : m186h_quadSeriesParRes R_s R_s R_s R_s = R_s := by
    unfold m186h_quadSeriesParRes
    rw [h_par_self, p186h_half_add_half]
  have h_nom_ps : m186h_quadParSeriesRes R_s R_s R_s R_s = R_s := by
    unfold m186h_quadParSeriesRes
    have h2R_pos : (0 : F) < R_s + R_s := add_pos hR hR
    rw [p186h_parRes_self h2R_pos, ← p186h_two_mul R_s, mul_comm 2 R_s,
        NonOrderedField.mul_div_cancel_right R_s p186h_two_ne_zero]
  have h_nom_cond :
      m186h_quadCondStageRes ((1 : F) / R_s) ((1 : F) / R_s)
                             ((1 : F) / R_s) ((1 : F) / R_s) = R_s := by
    unfold m186h_quadCondStageRes
    rw [p186h_one_div_double_cond hR, p186h_half_add_half]
  refine ⟨⟨p186h_half_add_half R_s, h_nom_sp, h_nom_ps, h_nom_cond⟩, ?_, ?_⟩
  · intro V V_A V_B g_br hg_nonneg h_kclA h_kclB
    let I_br : F := g_br * (V_A - V_B)
    have hA_mul : V - V_A = V_A + R_s * I_br := by
      calc V - V_A
        _ = R_s * ((V - V_A) / R_s) := (NonOrderedField.mul_div_cancel_left (V - V_A) hRs_ne).symm
        _ = R_s * (V_A / R_s + I_br) := by rw [h_kclA]
        _ = R_s * (V_A / R_s) + R_s * I_br := mul_add R_s (V_A / R_s) I_br
        _ = V_A + R_s * I_br := by rw [NonOrderedField.mul_div_cancel_left V_A hRs_ne]
    have hB_mul : V - V_B + R_s * I_br = V_B := by
      calc V - V_B + R_s * I_br
        _ = R_s * ((V - V_B) / R_s) + R_s * I_br := by
          rw [NonOrderedField.mul_div_cancel_left (V - V_B) hRs_ne]
        _ = R_s * ((V - V_B) / R_s + I_br) := (mul_add R_s ((V - V_B) / R_s) I_br).symm
        _ = R_s * (V_B / R_s) := by rw [h_kclB]
        _ = V_B := NonOrderedField.mul_div_cancel_left V_B hRs_ne
    have hV_eqA : V = 2 * V_A + R_s * I_br := by
      calc V
        _ = (V - V_A) + V_A := by
          rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
        _ = (V_A + R_s * I_br) + V_A := by rw [hA_mul]
        _ = (V_A + V_A) + R_s * I_br := by
          rw [add_assoc, add_comm (R_s * I_br) V_A, ← add_assoc]
        _ = 2 * V_A + R_s * I_br := by rw [← p186h_two_mul V_A]
    have hV_eqB : V + R_s * I_br = 2 * V_B := by
      calc V + R_s * I_br
        _ = ((V - V_B) + V_B) + R_s * I_br := by
          rw [sub_eq_add_neg, add_assoc V (-V_B) V_B, neg_add_cancel, add_zero]
        _ = (V - V_B + R_s * I_br) + V_B := by
          rw [add_assoc (V - V_B) V_B (R_s * I_br), add_comm V_B (R_s * I_br), ← add_assoc]
        _ = V_B + V_B := by rw [hB_mul]
        _ = 2 * V_B := (p186h_two_mul V_B).symm
    have h_diff_zero : (2 + 2 * (R_s * g_br)) * (V_A - V_B) = 0 := by
      have h_eq2 : 2 * V_A + 2 * (R_s * I_br) = 2 * V_B := by
        calc 2 * V_A + 2 * (R_s * I_br)
          _ = 2 * V_A + (R_s * I_br + R_s * I_br) := by rw [p186h_two_mul (R_s * I_br)]
          _ = (2 * V_A + R_s * I_br) + R_s * I_br := (add_assoc _ _ _).symm
          _ = V + R_s * I_br := by rw [← hV_eqA]
          _ = 2 * V_B := hV_eqB
      calc (2 + 2 * (R_s * g_br)) * (V_A - V_B)
        _ = 2 * (V_A - V_B) + (2 * (R_s * g_br)) * (V_A - V_B) := add_mul _ _ _
        _ = (2 * V_A - 2 * V_B) + 2 * (R_s * (g_br * (V_A - V_B))) := by
          rw [mul_sub, mul_assoc 2 (R_s * g_br) (V_A - V_B), mul_assoc R_s g_br (V_A - V_B)]
        _ = (2 * V_A + 2 * (R_s * I_br)) - 2 * V_B := by
          have h_ibr_def : R_s * (g_br * (V_A - V_B)) = R_s * I_br := rfl
          rw [h_ibr_def,
              sub_eq_add_neg (2 * V_A) (2 * V_B),
              sub_eq_add_neg (2 * V_A + 2 * (R_s * I_br)) (2 * V_B),
              add_assoc (2 * V_A) (-(2 * V_B)) (2 * (R_s * I_br)),
              add_comm (-(2 * V_B)) (2 * (R_s * I_br)),
              ← add_assoc]
        _ = 2 * V_B - 2 * V_B := by rw [h_eq2]
        _ = 0 := sub_self (2 * V_B)
    have h_coeff_pos : (0 : F) < 2 + 2 * (R_s * g_br) := by
      have h_rg_nonneg : (0 : F) ≤ R_s * g_br := p186h_mul_nonneg (le_of_lt hR) hg_nonneg
      have h_2rg_nonneg : (0 : F) ≤ 2 * (R_s * g_br) :=
        p186h_mul_nonneg (le_of_lt p186h_two_pos) h_rg_nonneg
      exact add_pos_of_pos_of_nonneg p186h_two_pos h_2rg_nonneg
    have h_dV0 : V_A - V_B = 0 := by
      apply NonOrderedField.eq_of_mul_left_cancel (ne_of_gt h_coeff_pos)
      rw [h_diff_zero, mul_zero]
    have h_AB_eq : V_A = V_B := NonOrderedField.sub_eq_zero_iff.mp h_dV0
    have h_Ibr0 : g_br * (V_A - V_B) = 0 := by
      rw [h_dV0, mul_zero]
    have h_VA : V_A = V / 2 := by
      apply (NonOrderedField.eq_div_iff_mul_eq p186h_two_ne_zero).mpr
      calc 2 * V_A
        _ = 2 * V_A + 0 := (add_zero (2 * V_A)).symm
        _ = 2 * V_A + R_s * 0 := by rw [mul_zero]
        _ = 2 * V_A + R_s * I_br := by
          change 2 * V_A + R_s * 0 = 2 * V_A + R_s * (g_br * (V_A - V_B))
          rw [h_Ibr0]
        _ = V := hV_eqA.symm
    have h_VB : V_B = V / 2 := h_AB_eq.symm.trans h_VA
    have h_Vdrop : V - V_A = V / 2 := by
      rw [h_VA]
      exact p186h_sub_half V
    have h_Ipart : (V / 2) / R_s = (V / R_s) / 2 := by
      rw [p186h_nof_div_div V p186h_two_ne_zero hRs_ne,
          p186h_nof_div_div V hRs_ne p186h_two_ne_zero,
          mul_comm 2 R_s]
    have h_Ppart : (V / 2) * ((V / R_s) / 2) = sq V / (4 * R_s) := by
      calc (V / 2) * ((V / R_s) / 2)
        _ = (V / 2) * ((V / 2) / R_s) := by rw [← h_Ipart]
        _ = (V / 2) * (V / (2 * R_s)) := by
          rw [p186h_nof_div_div V p186h_two_ne_zero hRs_ne]
        _ = (V * V) / (2 * (2 * R_s)) :=
          p186h_nof_div_mul_div V V p186h_two_ne_zero
            (NonOrderedField.mul_ne_zero p186h_two_ne_zero hRs_ne)
        _ = sq V / (4 * R_s) := by
          rw [← mul_assoc 2 2 R_s, p186h_two_mul_two]
          rfl
    have h_Pquarter : sq V / (4 * R_s) = (V * (V / R_s)) / 4 := by
      rw [← p186h_nof_mul_div_assoc V V R_s,
          p186h_nof_div_div (V * V) hRs_ne p186h_four_ne_zero,
          mul_comm R_s 4]
      rfl
    exact ⟨h_VA, h_VB, h_Ibr0, h_Vdrop, h_Ipart, h_Ppart, h_Pquarter⟩
  · have h_sh1 : m186h_quadSeriesParRes 0 R_s R_s R_s = R_s / 2 := by
      unfold m186h_quadSeriesParRes
      rw [p186h_parRes_zero_left, h_par_self, zero_add]
    have h_sh2 : m186h_quadSeriesParRes R_s 0 R_s R_s = R_s / 2 := by
      unfold m186h_quadSeriesParRes
      rw [p186h_parRes_zero_right, h_par_self, zero_add]
    have h_sh3 : m186h_quadSeriesParRes R_s R_s 0 R_s = R_s / 2 := by
      unfold m186h_quadSeriesParRes
      rw [h_par_self, p186h_parRes_zero_left, add_zero]
    have h_sh4 : m186h_quadSeriesParRes R_s R_s R_s 0 = R_s / 2 := by
      unfold m186h_quadSeriesParRes
      rw [h_par_self, p186h_parRes_zero_right, add_zero]
    have h_half_pos : (0 : F) < R_s / 2 := p186h_div_pos hR p186h_two_pos
    have h_op1 :
        m186h_quadCondStageRes 0 ((1 : F) / R_s) ((1 : F) / R_s) ((1 : F) / R_s) =
        ((3 : F) / 2) * R_s := by
      unfold m186h_quadCondStageRes
      rw [zero_add, p186h_one_div_one_div hRs_ne, p186h_one_div_double_cond hR,
          p186h_one_plus_half_mul]
    have h_op2 :
        m186h_quadCondStageRes ((1 : F) / R_s) 0 ((1 : F) / R_s) ((1 : F) / R_s) =
        ((3 : F) / 2) * R_s := by
      unfold m186h_quadCondStageRes
      rw [add_zero, p186h_one_div_one_div hRs_ne, p186h_one_div_double_cond hR,
          p186h_one_plus_half_mul]
    have h_op3 :
        m186h_quadCondStageRes ((1 : F) / R_s) ((1 : F) / R_s) 0 ((1 : F) / R_s) =
        ((3 : F) / 2) * R_s := by
      unfold m186h_quadCondStageRes
      rw [zero_add, p186h_one_div_double_cond hR, p186h_one_div_one_div hRs_ne,
          add_comm (R_s / 2) R_s, p186h_one_plus_half_mul]
    have h_op4 :
        m186h_quadCondStageRes ((1 : F) / R_s) ((1 : F) / R_s) ((1 : F) / R_s) 0 =
        ((3 : F) / R_s) * 0 + ((3 : F) / 2) * R_s - ((3 : F) / R_s) * 0 := by
      unfold m186h_quadCondStageRes
      rw [add_zero, p186h_one_div_double_cond hR, p186h_one_div_one_div hRs_ne,
          add_comm (R_s / 2) R_s, p186h_one_plus_half_mul, mul_zero, zero_add, sub_zero]
    have h_op4_clean :
        m186h_quadCondStageRes ((1 : F) / R_s) ((1 : F) / R_s) ((1 : F) / R_s) 0 =
        ((3 : F) / 2) * R_s := by
      unfold m186h_quadCondStageRes
      rw [add_zero, p186h_one_div_double_cond hR, p186h_one_div_one_div hRs_ne,
          add_comm (R_s / 2) R_s, p186h_one_plus_half_mul]
    have h_3half_pos : (0 : F) < ((3 : F) / 2) * R_s :=
      OrderedField.mul_pos (p186h_div_pos p186h_three_pos p186h_two_pos) hR
    exact ⟨h_sh1, h_sh2, h_sh3, h_sh4, h_half_pos, h_op1, h_op2, h_op3, h_op4_clean, h_3half_pos⟩


/-! ### Theorem 186.37: Boucherot LC Stock Tank V-to-I Conversion & Short-Circuit Firewall (`T186.37`) -/

private theorem p186h_complex_I_sq {F : Type u} [OrderedField F] :
    (ComplexExt.I : ComplexExt F) * ComplexExt.I = -ComplexExt.one := by
  apply ComplexExt.ext
  · show (0 : F) * 0 - (1 : F) * 1 = -1
    rw [mul_zero, mul_one, sub_eq_add_neg, zero_add]
  · show (0 : F) * 1 + (1 : F) * 0 = -0
    rw [zero_mul, mul_zero, add_zero, neg_zero]

private theorem p186h_complex_I_mul_neg_I {F : Type u} [OrderedField F] :
    (ComplexExt.I : ComplexExt F) * (-ComplexExt.I) = ComplexExt.one := by
  calc (ComplexExt.I : ComplexExt F) * (-ComplexExt.I)
    _ = -(ComplexExt.I * ComplexExt.I) := NonOrderedField.mul_neg ComplexExt.I ComplexExt.I
    _ = -(-ComplexExt.one) := by rw [p186h_complex_I_sq]
    _ = ComplexExt.one := p186h_nof_neg_neg ComplexExt.one

private theorem p186h_complex_I_ne_zero {F : Type u} [OrderedField F] :
    (ComplexExt.I : ComplexExt F) ≠ ComplexExt.zero := by
  intro h
  exact ne_of_gt OrderedField.zero_lt_one (congrArg ComplexExt.im h)

private theorem p186h_complex_ofReal_ne_zero {F : Type u} [OrderedField F] {x : F} (hx : x ≠ 0) :
    ComplexExt.ofReal x ≠ ComplexExt.zero := by
  intro h
  exact hx (congrArg ComplexExt.re h)

private theorem p186h_complex_sub_zero {F : Type u} [OrderedField F] (z : ComplexExt F) :
    z - ComplexExt.zero = z := by
  have hneg0 : -ComplexExt.zero = (ComplexExt.zero : ComplexExt F) := p186h_nof_neg_zero
  rw [NonOrderedField.sub_def, hneg0]
  exact NonOrderedField.add_zero z

/-- **Theorem 186.37 (`m186_boucherot_lc_stock_tank_voltage_to_current_conversion_and_short_firewall`)**:
    **Physical Passive COTS Boucherot LC Stock Network Voltage-to-Current Conversion & Dead-Short Firewall**:
    With resonant stock inductor `Z_L = I * ofReal X0` and resonant stock capacitor `Z_C = -(I * ofReal X0)`
    (`X0 ≠ 0`, i.e., `ω₀ L_stock = 1 / (ω₀ C_stock) = X0`) over `ComplexExt F`:
    1. **Exact Load-Independent Current Source**: directly from nodal KCL at `V_mid`
       (`(V_in - V_mid) / Z_L = V_mid / Z_C + I_load`), for ANY complex load `Z_load` (`V_mid = Z_load * I_load`,
       or T-network output arm `V_mid - V_load = Z_L * I_load` with `V_load = Z_load * I_load`),
       `I_load = V_in / (I * ofReal X0) = (-I) * (V_in / ofReal X0)` completely independent of `Z_load`;
    2. **Dead-Short Rail Firewall**: when the load shorts out (`Z_load = ComplexExt.zero`),
       in the LC tank / `Π`-network (`V_mid = Z_load * I_load`, total source current
       `I_in = V_in / Z_C + (V_in - V_mid) / Z_L`), `V_mid = ComplexExt.zero` and upstream source current
       collapses identically to `I_in = ComplexExt.zero`; and in the dual `L-C-L` T-network
       (`V_mid - V_load = Z_L * I_load`, `V_load = Z_load * I_load`, `I_in_T = (V_in - V_mid) / Z_L`),
       `V_load = ComplexExt.zero` and upstream source current likewise collapses identically to
       `I_in_T = ComplexExt.zero`! -/
theorem m186_boucherot_lc_stock_tank_voltage_to_current_conversion_and_short_firewall
    {F : Type u} [OrderedField F] (X0 : F) (hX0 : X0 ≠ 0) :
    let Z_L : ComplexExt F := ComplexExt.I * ComplexExt.ofReal X0
    let Z_C : ComplexExt F := -(ComplexExt.I * ComplexExt.ofReal X0)
    (∀ (V_in V_mid Z_load I_load : ComplexExt F),
      V_mid = Z_load * I_load →
      (V_in - V_mid) / Z_L = V_mid / Z_C + I_load →
      I_load = V_in / (ComplexExt.I * ComplexExt.ofReal X0) ∧
      V_in / (ComplexExt.I * ComplexExt.ofReal X0) =
        (-ComplexExt.I) * (V_in / ComplexExt.ofReal X0) ∧
      (Z_load = ComplexExt.zero →
        V_mid = ComplexExt.zero ∧
        V_in / Z_C + (V_in - V_mid) / Z_L = ComplexExt.zero)) ∧
    (∀ (V_in V_mid V_load Z_load I_load : ComplexExt F),
      (V_in - V_mid) / Z_L = V_mid / Z_C + I_load →
      V_mid - V_load = Z_L * I_load →
      V_load = Z_load * I_load →
      I_load = V_in / (ComplexExt.I * ComplexExt.ofReal X0) ∧
      (Z_load = ComplexExt.zero →
        V_load = ComplexExt.zero ∧
        (V_in - V_mid) / Z_L = ComplexExt.zero)) := by
  intro Z_L Z_C
  have hX0_c : ComplexExt.ofReal X0 ≠ ComplexExt.zero := p186h_complex_ofReal_ne_zero hX0
  have hZL_ne : Z_L ≠ ComplexExt.zero :=
    NonOrderedField.mul_ne_zero p186h_complex_I_ne_zero hX0_c
  have h_kcl_core : ∀ (V_in V_mid I_load : ComplexExt F),
      (V_in - V_mid) / Z_L = V_mid / Z_C + I_load →
      I_load = V_in / Z_L := by
    intro V_in V_mid I_load h_kcl
    have h_lhs : (V_in - V_mid) / Z_L = (-(V_mid / Z_L)) + V_in / Z_L := by
      rw [p186h_nof_sub_div, NonOrderedField.sub_def, NonOrderedField.add_comm]
    have h_rhs : V_mid / Z_C + I_load = (-(V_mid / Z_L)) + I_load := by
      show V_mid / (-Z_L) + I_load = (-(V_mid / Z_L)) + I_load
      rw [p186h_nof_div_neg V_mid hZL_ne]
    rw [h_lhs, h_rhs] at h_kcl
    exact (NonOrderedField.add_left_cancel h_kcl).symm
  have h_div_jX : ∀ (V_in : ComplexExt F),
      V_in / (ComplexExt.I * ComplexExt.ofReal X0) =
      (-ComplexExt.I) * (V_in / ComplexExt.ofReal X0) := by
    intro V_in
    apply Eq.symm
    apply (NonOrderedField.eq_div_iff_mul_eq hZL_ne).mpr
    calc (ComplexExt.I * ComplexExt.ofReal X0) * ((-ComplexExt.I) * (V_in / ComplexExt.ofReal X0))
      _ = (ComplexExt.I * (-ComplexExt.I)) *
          (ComplexExt.ofReal X0 * (V_in / ComplexExt.ofReal X0)) :=
        NonOrderedField.mul_mul_mul_comm _ _ _ _
      _ = ComplexExt.one * V_in := by
        rw [p186h_complex_I_mul_neg_I, NonOrderedField.mul_div_cancel_left V_in hX0_c]
      _ = V_in := NonOrderedField.one_mul V_in
  refine ⟨?_, ?_⟩
  · intro V_in V_mid Z_load I_load h_load h_kcl
    have hI : I_load = V_in / (ComplexExt.I * ComplexExt.ofReal X0) :=
      h_kcl_core V_in V_mid I_load h_kcl
    refine ⟨hI, h_div_jX V_in, ?_⟩
    intro hZ0
    have hVmid0 : V_mid = ComplexExt.zero := by
      rw [h_load, hZ0]
      exact NonOrderedField.zero_mul I_load
    have hIin0 : V_in / Z_C + (V_in - V_mid) / Z_L = ComplexExt.zero := by
      rw [hVmid0, p186h_complex_sub_zero V_in]
      show V_in / (-Z_L) + V_in / Z_L = (0 : ComplexExt F)
      rw [p186h_nof_div_neg V_in hZL_ne]
      exact NonOrderedField.neg_add_cancel (V_in / Z_L)
    exact ⟨hVmid0, hIin0⟩
  · intro V_in V_mid V_load Z_load I_load h_kcl h_out h_load
    have hI : I_load = V_in / Z_L := h_kcl_core V_in V_mid I_load h_kcl
    refine ⟨hI, ?_⟩
    intro hZ0
    have hVload0 : V_load = ComplexExt.zero := by
      rw [h_load, hZ0]
      exact NonOrderedField.zero_mul I_load
    have h_mid_eq_in : V_mid = V_in := by
      calc V_mid
        _ = V_mid - ComplexExt.zero := (p186h_complex_sub_zero V_mid).symm
        _ = V_mid - V_load := by rw [hVload0]
        _ = Z_L * I_load := h_out
        _ = Z_L * (V_in / Z_L) := by rw [hI]
        _ = V_in := NonOrderedField.mul_div_cancel_left V_in hZL_ne
    have hIinT0 : (V_in - V_mid) / Z_L = ComplexExt.zero := by
      rw [h_mid_eq_in, NonOrderedField.sub_self V_in]
      exact p186h_nof_zero_div Z_L
    exact ⟨hVload0, hIinT0⟩


/-! ### Theorem 186.38: Four-Phase Quadrature & `GF5` NTT Ripple Extinction (`T186.38`) -/

private theorem p186h_sq_neg {F : Type u} [OrderedField F] (x : F) : sq (-x) = sq x :=
  neg_mul_neg x x

/-- **Theorem 186.38 (`m186_four_phase_quadrature_and_gf5_ntt_instantaneous_power_ripple_extinction`)**:
    **One-Shot Multi-Phase Power-Ripple Extinction Across `[OrderedField F]` & `GF5`**:
    1. **Continuous Quadrature AC Bus (`[OrderedField F]`)**: for any quadrature stock phases `(c, s)`
       satisfying `sq c + sq s = sq V_pk`, the 4 symmetric `90°`-shifted phases `(c, s, -c, -s)` deliver
       strictly constant instantaneous power sum `sq c + sq s + sq (-c) + sq (-s) = 2 * sq V_pk`
       (both explicitly and via `finSum 4`), cancel opposite-phase `2ω` pulsating ripples
       `(sq c - sq s) + (sq s - sq c) = 0`, and achieve exact neutral return cancellation
       `c + s + (-c) + (-s) = 0` (`finSum 4 (m186h_quad4PhaseVec c s) = 0`);
    2. **Discrete `GF5` 4-Phase Galois Character Clock**: the 4-phase clock `2^k = (1, 2, 4, 3)` in `GF5`
       satisfies `2^4 = 1` and sums identically to `GF5.z0` for all non-DC cyclic harmonics `m = 1, 2, 3`
       (`∑_{k=0}^3 (2^m)^k = 0` in `GF5`, while DC `m = 0` sums to `GF5.z4 ≠ GF5.z0`), and universally
       over any `[NonOrderedField K]` any nontrivial 4th root of unity (`ω^4 = 1`, `ω ≠ 1`) obeys
       `1 + ω + ω^2 + ω^3 = 0`! -/
theorem m186_four_phase_quadrature_and_gf5_ntt_instantaneous_power_ripple_extinction
    {F : Type u} [OrderedField F] (c s V_pk : F) (h_quad : sq c + sq s = sq V_pk) :
    (sq c + sq s + sq (-c) + sq (-s) = 2 * sq V_pk ∧
     finSum 4 (fun k => sq (m186h_quad4PhaseVec c s k)) = 2 * sq V_pk ∧
     (sq c - sq s) + (sq s - sq c) = 0 ∧
     c + s + (-c) + (-s) = 0 ∧
     finSum 4 (m186h_quad4PhaseVec c s) = 0) ∧
    (m186h_gf5Pow GF5.z2 0 = GF5.z1 ∧
     m186h_gf5Pow GF5.z2 1 = GF5.z2 ∧
     m186h_gf5Pow GF5.z2 2 = GF5.z4 ∧
     m186h_gf5Pow GF5.z2 3 = GF5.z3 ∧
     m186h_gf5Pow GF5.z2 4 = GF5.z1 ∧
     GF5.z1 + GF5.z2 + GF5.z4 + GF5.z3 = GF5.z0 ∧
     m186h_gf5HarmonicSum 1 = GF5.z0 ∧
     m186h_gf5HarmonicSum 2 = GF5.z0 ∧
     m186h_gf5HarmonicSum 3 = GF5.z0 ∧
     m186h_gf5HarmonicSum 0 = GF5.z4) ∧
    (∀ {K : Type u} [NonOrderedField K] (ω : K),
      (ω * ω) * (ω * ω) = 1 →
      ω ≠ 1 →
      (1 : K) + ω + ω * ω + (ω * ω) * ω = 0) := by
  have h_pow4 : sq c + sq s + sq (-c) + sq (-s) = 2 * sq V_pk := by
    rw [p186h_sq_neg c, p186h_sq_neg s, add_assoc (sq c + sq s) (sq c) (sq s),
        h_quad, p186h_two_mul]
  have h_finsum_pow : finSum 4 (fun k => sq (m186h_quad4PhaseVec c s k)) = 2 * sq V_pk := by
    show (((0 + sq c) + sq s) + sq (-c)) + sq (-s) = 2 * sq V_pk
    rw [zero_add]
    exact h_pow4
  have h_2w_cancel : (sq c - sq s) + (sq s - sq c) = 0 := by
    rw [sub_add_sub_cancel, sub_self]
  have h_neut4 : c + s + (-c) + (-s) = 0 := by
    calc ((c + s) + (-c)) + (-s)
      _ = (c + s) + ((-c) + (-s)) := add_assoc (c + s) (-c) (-s)
      _ = (c + (-c)) + (s + (-s)) := add_add_add_comm c s (-c) (-s)
      _ = 0 + 0 := by rw [add_neg_cancel c, add_neg_cancel s]
      _ = 0 := add_zero 0
  have h_finsum_neut : finSum 4 (m186h_quad4PhaseVec c s) = 0 := by
    show (((0 + c) + s) + (-c)) + (-s) = 0
    rw [zero_add]
    exact h_neut4
  refine ⟨⟨h_pow4, h_finsum_pow, h_2w_cancel, h_neut4, h_finsum_neut⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ?_⟩
  intro K _ ω hω4 hω_ne1
  have h_diff_ne : ω - 1 ≠ (0 : K) := by
    intro h0
    exact hω_ne1 (NonOrderedField.sub_eq_zero_iff.mp h0)
  let S : K := (1 : K) + ω + ω * ω + (ω * ω) * ω
  apply NonOrderedField.eq_of_mul_left_cancel h_diff_ne
  have h_prod : (ω - 1) * S = (ω * ω) * (ω * ω) - 1 := by
    have h_sub_mul : ∀ a b x : K, (a - b) * x = a * x - b * x := by
      intro a b x
      rw [NonOrderedField.sub_def a b, NonOrderedField.right_distrib,
          p186h_nof_neg_mul, ← NonOrderedField.sub_def]
    calc (ω - 1) * S
      _ = ω * S - (1 : K) * S := h_sub_mul ω 1 S
      _ = ω * (((1 : K) + ω + ω * ω) + (ω * ω) * ω) - S := by
        rw [p186h_nof_one_mul S]
      _ = (ω + (ω * ω + ((ω * ω) * ω + (ω * ω) * (ω * ω)))) -
          ((1 : K) + (ω + (ω * ω + (ω * ω) * ω))) := by
        have h_wS :
            ω * (((1 : K) + ω + ω * ω) + (ω * ω) * ω) =
            ω + (ω * ω + ((ω * ω) * ω + (ω * ω) * (ω * ω))) := by
          rw [NonOrderedField.left_distrib, NonOrderedField.left_distrib,
              NonOrderedField.left_distrib, p186h_nof_mul_one ω,
              NonOrderedField.mul_comm ω (ω * ω),
              ← NonOrderedField.mul_assoc ω (ω * ω) ω,
              NonOrderedField.mul_comm ω (ω * ω),
              NonOrderedField.mul_assoc (ω * ω) ω ω,
              NonOrderedField.add_assoc (ω + ω * ω) ((ω * ω) * ω) ((ω * ω) * (ω * ω)),
              NonOrderedField.add_assoc ω (ω * ω) (((ω * ω) * ω) + ((ω * ω) * (ω * ω)))]
        have h_S_assoc :
            S = (1 : K) + (ω + (ω * ω + (ω * ω) * ω)) := by
          show (((1 : K) + ω) + ω * ω) + (ω * ω) * ω =
               (1 : K) + (ω + (ω * ω + (ω * ω) * ω))
          rw [NonOrderedField.add_assoc ((1 : K) + ω) (ω * ω) ((ω * ω) * ω),
              NonOrderedField.add_assoc (1 : K) ω (ω * ω + (ω * ω) * ω)]
        rw [h_wS, ← h_S_assoc]
      _ = (ω * ω) * (ω * ω) - 1 := by
        let T : K := ω + (ω * ω + (ω * ω) * ω)
        have h_rearr :
            ω + (ω * ω + ((ω * ω) * ω + (ω * ω) * (ω * ω))) =
            T + (ω * ω) * (ω * ω) := by
          show ω + (ω * ω + ((ω * ω) * ω + (ω * ω) * (ω * ω))) =
               (ω + (ω * ω + (ω * ω) * ω)) + (ω * ω) * (ω * ω)
          rw [← NonOrderedField.add_assoc (ω * ω) ((ω * ω) * ω) ((ω * ω) * (ω * ω)),
              ← NonOrderedField.add_assoc ω (ω * ω + (ω * ω) * ω) ((ω * ω) * (ω * ω))]
        rw [h_rearr]
        change (T + (ω * ω) * (ω * ω)) - ((1 : K) + T) = (ω * ω) * (ω * ω) - 1
        rw [NonOrderedField.sub_def,
            NonOrderedField.add_comm (1 : K) T,
            p186h_nof_neg_add,
            NonOrderedField.add_comm T ((ω * ω) * (ω * ω)),
            NonOrderedField.add_assoc ((ω * ω) * (ω * ω)) T ((-T) + (-(1 : K))),
            ← NonOrderedField.add_assoc T (-T) (-(1 : K)),
            NonOrderedField.add_neg_cancel T,
            NonOrderedField.zero_add,
            ← NonOrderedField.sub_def]
  rw [h_prod, hω4, NonOrderedField.sub_self, NonOrderedField.mul_zero]


/-! ### Theorem 186.39: Coupled-Inductor Integrated Ripple-Steering Zero-Ripple Synthesis (`T186.39`) -/

/-- **Theorem 186.39 (`m186_coupled_inductor_integrated_ripple_steering_exact_zero_ripple_condition`)**:
    **Coupled-Inductor Integrated Ripple-Steering Exact Zero-Ripple Synthesis over `[OrderedField F]`**:
    For any two-winding coupled-inductor Cuk / SEPIC / interleaved buck filter with primary inductance `L1`,
    secondary filter inductance `L2`, mutual inductance `M` satisfying positive-definite magnetic energy
    determinant `0 < L1 * L2 - sq M`, and equal AC switching volt-seconds `v1 = v_sw`, `v2 = v_sw`
    governed by the `2×2` coupled Faraday equations `v1 = L1 * di1_dt + M * di2_dt` and
    `v2 = M * di1_dt + L2 * di2_dt`:
    1. **Exact Output Ripple Slope**: `di2_dt = ((L1 - M) / (L1 * L2 - sq M)) * v_sw`;
    2. **Exact Primary Ripple Slope**: `di1_dt = ((L2 - M) / (L1 * L2 - sq M)) * v_sw`;
    3. **One-Shot Zero-Ripple Steering (`L1 = M`)**: under the single stock turns-ratio condition `L1 = M`,
       output current ripple slope collapses identically to `di2_dt = 0` at ALL switching instants `v_sw`,
       while primary magnetizing slope absorbs `di1_dt = v_sw / L1` (for `L1 ≠ 0`)! -/
theorem m186_coupled_inductor_integrated_ripple_steering_exact_zero_ripple_condition
    {F : Type u} [OrderedField F]
    (L1 L2 M v1 v2 v_sw di1_dt di2_dt : F)
    (h_det : (0 : F) < L1 * L2 - sq M)
    (hv1 : v1 = v_sw)
    (hv2 : v2 = v_sw)
    (h_faraday1 : v1 = L1 * di1_dt + M * di2_dt)
    (h_faraday2 : v2 = M * di1_dt + L2 * di2_dt) :
    di2_dt = ((L1 - M) / (L1 * L2 - sq M)) * v_sw ∧
    di1_dt = ((L2 - M) / (L1 * L2 - sq M)) * v_sw ∧
    (L1 = M → di2_dt = 0) ∧
    (L1 = M → L1 ≠ 0 → di1_dt = v_sw / L1) := by
  let Δ : F := L1 * L2 - sq M
  have hΔ_ne : Δ ≠ 0 := ne_of_gt h_det
  have h_elim2 : Δ * di2_dt = (L1 - M) * v_sw := by
    calc (L1 * L2 - sq M) * di2_dt
      _ = (L1 * L2) * di2_dt - (M * M) * di2_dt := sub_mul (L1 * L2) (M * M) di2_dt
      _ = ((L1 * M) * di1_dt + (L1 * L2) * di2_dt) -
          ((L1 * M) * di1_dt + (M * M) * di2_dt) := by
        rw [sub_eq_add_neg ((L1 * M) * di1_dt + (L1 * L2) * di2_dt),
            neg_add,
            add_add_add_comm ((L1 * M) * di1_dt) ((L1 * L2) * di2_dt)
                             (-((L1 * M) * di1_dt)) (-((M * M) * di2_dt)),
            add_neg_cancel ((L1 * M) * di1_dt),
            zero_add,
            ← sub_eq_add_neg]
      _ = L1 * (M * di1_dt + L2 * di2_dt) - M * (L1 * di1_dt + M * di2_dt) := by
        rw [mul_add L1 (M * di1_dt) (L2 * di2_dt),
            mul_add M (L1 * di1_dt) (M * di2_dt),
            ← mul_assoc L1 M di1_dt, ← mul_assoc L1 L2 di2_dt,
            ← mul_assoc M L1 di1_dt, ← mul_assoc M M di2_dt,
            mul_comm M L1]
      _ = L1 * v2 - M * v1 := by rw [← h_faraday2, ← h_faraday1]
      _ = L1 * v_sw - M * v_sw := by rw [hv1, hv2]
      _ = (L1 - M) * v_sw := (sub_mul L1 M v_sw).symm
  have h_di2 : di2_dt = ((L1 - M) / Δ) * v_sw := by
    have h_div : di2_dt = ((L1 - M) * v_sw) / Δ :=
      (NonOrderedField.eq_div_iff_mul_eq hΔ_ne).mpr h_elim2
    rw [h_div, mul_comm (L1 - M) v_sw, p186h_nof_mul_div_assoc, mul_comm v_sw ((L1 - M) / Δ)]
  have h_elim1 : Δ * di1_dt = (L2 - M) * v_sw := by
    calc (L1 * L2 - sq M) * di1_dt
      _ = (L2 * L1) * di1_dt - (M * M) * di1_dt := by
        rw [mul_comm L1 L2]
        exact sub_mul (L2 * L1) (M * M) di1_dt
      _ = ((L2 * L1) * di1_dt + (L2 * M) * di2_dt) -
          ((M * M) * di1_dt + (L2 * M) * di2_dt) := by
        rw [sub_eq_add_neg ((L2 * L1) * di1_dt + (L2 * M) * di2_dt),
            neg_add,
            add_add_add_comm ((L2 * L1) * di1_dt) ((L2 * M) * di2_dt)
                             (-((M * M) * di1_dt)) (-((L2 * M) * di2_dt)),
            add_neg_cancel ((L2 * M) * di2_dt),
            add_zero,
            ← sub_eq_add_neg]
      _ = L2 * (L1 * di1_dt + M * di2_dt) - M * (M * di1_dt + L2 * di2_dt) := by
        rw [mul_add L2 (L1 * di1_dt) (M * di2_dt),
            mul_add M (M * di1_dt) (L2 * di2_dt),
            ← mul_assoc L2 L1 di1_dt, ← mul_assoc L2 M di2_dt,
            ← mul_assoc M M di1_dt, ← mul_assoc M L2 di2_dt,
            mul_comm M L2]
      _ = L2 * v1 - M * v2 := by rw [← h_faraday1, ← h_faraday2]
      _ = L2 * v_sw - M * v_sw := by rw [hv1, hv2]
      _ = (L2 - M) * v_sw := (sub_mul L2 M v_sw).symm
  have h_di1 : di1_dt = ((L2 - M) / Δ) * v_sw := by
    have h_div : di1_dt = ((L2 - M) * v_sw) / Δ :=
      (NonOrderedField.eq_div_iff_mul_eq hΔ_ne).mpr h_elim1
    rw [h_div, mul_comm (L2 - M) v_sw, p186h_nof_mul_div_assoc, mul_comm v_sw ((L2 - M) / Δ)]
  have h_zero2 : L1 = M → di2_dt = 0 := by
    intro hLM
    rw [h_di2, hLM, sub_self, p186h_nof_zero_div, zero_mul]
  have h_pri1 : L1 = M → L1 ≠ 0 → di1_dt = v_sw / L1 := by
    intro hLM hL1_ne
    have hd2 : di2_dt = 0 := h_zero2 hLM
    apply (NonOrderedField.eq_div_iff_mul_eq hL1_ne).mpr
    calc L1 * di1_dt
      _ = L1 * di1_dt + 0 := (add_zero _).symm
      _ = L1 * di1_dt + M * 0 := by rw [mul_zero]
      _ = L1 * di1_dt + M * di2_dt := by rw [hd2]
      _ = v1 := h_faraday1.symm
      _ = v_sw := hv1
  exact ⟨h_di2, h_di1, h_zero2, h_pri1⟩


/-! ### Theorem 186.40: Passive Multi-Branch Analog Voting Bridge Outlier Attenuation (`T186.40`) -/

private theorem p186h_natCast_nonneg {F : Type u} [OrderedField F] :
    ∀ (n : Nat), (0 : F) ≤ m186h_natCast n
  | 0 => le_refl 0
  | n + 1 => add_nonneg (p186h_natCast_nonneg n) (le_of_lt OrderedField.zero_lt_one)

private theorem p186h_natCast_succ_pos {F : Type u} [OrderedField F] (n : Nat) :
    (0 : F) < m186h_natCast n + 1 :=
  add_pos_of_nonneg_of_pos (p186h_natCast_nonneg n) OrderedField.zero_lt_one

private theorem p186h_natCast_add {F : Type u} [OrderedField F] :
    ∀ (a b : Nat), m186h_natCast (a + b) = (m186h_natCast a : F) + m186h_natCast b
  | a, 0 => (add_zero (m186h_natCast a)).symm
  | a, b + 1 => by
    show m186h_natCast (a + b) + 1 = m186h_natCast a + (m186h_natCast b + 1)
    rw [p186h_natCast_add a b, add_assoc]

private theorem p186h_natCast_mul {F : Type u} [OrderedField F] :
    ∀ (a b : Nat), m186h_natCast (a * b) = (m186h_natCast a : F) * m186h_natCast b
  | _, 0 => (mul_zero _).symm
  | a, b + 1 => by
    show m186h_natCast (a * b + a) = m186h_natCast a * (m186h_natCast b + 1)
    rw [p186h_natCast_add (a * b) a, p186h_natCast_mul a b, mul_add, mul_one]

private theorem p186h_finSum_const {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (c : F), finSum n (fun _ => c) = m186h_natCast n * c
  | 0, c => (zero_mul c).symm
  | n + 1, c => by
    show finSum n (fun _ => c) + c = (m186h_natCast n + 1) * c
    rw [p186h_finSum_const n c, add_mul, one_mul]

/-- **Theorem 186.40 (`m186_triple_modular_analog_voting_bridge_outlier_fault_attenuation`)**:
    **Passive Redundant Stock Analog Voting Summer Outlier Fault Attenuation over `[OrderedField F]`**:
    1. **3-Branch Triple Modular Redundancy (TMR) Summer**: for equal stock summing conductances `g_s > 0`
       feeding `(V_nom, V_nom, V_nom + dV_fault)` into common node `V_vote` obeying nodal KCL
       `g_s * (V_nom - V_vote) + g_s * (V_nom - V_vote) + g_s * (V_nom + dV_fault - V_vote) = 0`,
       `V_vote - V_nom = dV_fault / 3` and `sq (V_vote - V_nom) = sq dV_fault / m186h_natCast 9`
       (`9×` error-energy suppression with zero active comparators);
    2. **Arbitrary `(N + 1)`-Branch Stock Bus (`N` Healthy + `1` Faulted at Any Channel `k_fault`)**:
       nodal KCL `∑_{i=0}^N g_s * (V_i - V_vote) = 0` yields `V_vote - V_nom = dV_fault / (N + 1)` and
       `sq (V_vote - V_nom) = sq dV_fault / sq (N + 1)`, achieving `9×` energy suppression for 3 branches
       (`N = 2`) and `100×` energy suppression for 10 branches (`N = 9`)! -/
theorem m186_triple_modular_analog_voting_bridge_outlier_fault_attenuation
    {F : Type u} [OrderedField F] (g_s V_nom dV_fault : F) (hg : (0 : F) < g_s) :
    (∀ V_vote : F,
      g_s * (V_nom - V_vote) + g_s * (V_nom - V_vote) +
        g_s * (V_nom + dV_fault - V_vote) = 0 →
      V_vote - V_nom = dV_fault / 3 ∧
      sq (V_vote - V_nom) = sq dV_fault / m186h_natCast 9) ∧
    (∀ (N : Nat) (k_fault : Fin (N + 1)) (V_vote : F),
      finSum (N + 1)
        (fun i => g_s * (m186h_votingBranchSrc N k_fault V_nom dV_fault i - V_vote)) = 0 →
      V_vote - V_nom = dV_fault / (m186h_natCast N + 1) ∧
      sq (V_vote - V_nom) = sq dV_fault / sq (m186h_natCast N + 1)) ∧
    (sq ((m186h_natCast 2 : F) + 1) = m186h_natCast 9 ∧
     sq ((m186h_natCast 9 : F) + 1) = m186h_natCast 100) := by
  have hg_ne : g_s ≠ 0 := ne_of_gt hg
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt p186h_three_pos
  have h_cast3 : (m186h_natCast 2 : F) + 1 = 3 := by
    show ((0 + 1) + 1) + 1 = ((1 : F) + 1) + 1
    rw [zero_add]
  have h_sq3_eq9 : sq (3 : F) = m186h_natCast 9 := by
    rw [← h_cast3]
    exact (p186h_natCast_mul 3 3).symm
  have h_sq10_eq100 : sq ((m186h_natCast 9 : F) + 1) = m186h_natCast 100 :=
    (p186h_natCast_mul 10 10).symm
  refine ⟨?_, ?_, ⟨by rw [h_cast3]; exact h_sq3_eq9, h_sq10_eq100⟩⟩
  · intro V_vote h_kcl3
    have h_sum0 :
        (V_nom - V_vote) + (V_nom - V_vote) + (V_nom + dV_fault - V_vote) = 0 := by
      apply NonOrderedField.eq_of_mul_left_cancel hg_ne
      calc g_s * (((V_nom - V_vote) + (V_nom - V_vote)) + (V_nom + dV_fault - V_vote))
        _ = (g_s * (V_nom - V_vote) + g_s * (V_nom - V_vote)) +
            g_s * (V_nom + dV_fault - V_vote) := by
          rw [mul_add, mul_add]
        _ = 0 := h_kcl3
        _ = g_s * 0 := (mul_zero g_s).symm
    have h_3err : (3 : F) * (V_vote - V_nom) = dV_fault := by
      let e : F := V_vote - V_nom
      have h_neg_e : V_nom - V_vote = -e := by
        apply eq_neg_of_add_eq_zero
        calc (V_vote - V_nom) + (V_nom - V_vote)
          _ = V_vote - V_vote := sub_add_sub_cancel V_vote V_nom V_vote
          _ = 0 := sub_self V_vote
      have h_third : V_nom + dV_fault - V_vote = (-e) + dV_fault := by
        rw [sub_eq_add_neg (V_nom + dV_fault) V_vote,
            add_assoc V_nom dV_fault (-V_vote),
            add_comm dV_fault (-V_vote),
            ← add_assoc V_nom (-V_vote) dV_fault,
            ← sub_eq_add_neg V_nom V_vote,
            h_neg_e]
      rw [h_neg_e, h_third] at h_sum0
      have h_3ne : (3 : F) * e = ((-e) + (-e) + ((-e) + dV_fault)) + (3 : F) * e := by
        rw [h_sum0, zero_add]
      calc (3 : F) * e
        _ = ((-e) + (-e) + ((-e) + dV_fault)) + (3 : F) * e := h_3ne
        _ = (((-e) + (-e) + (-e)) + (3 : F) * e) + dV_fault := by
          rw [← add_assoc ((-e) + (-e)) (-e) dV_fault,
              add_assoc (((-e) + (-e)) + (-e)) dV_fault ((3 : F) * e),
              add_comm dV_fault ((3 : F) * e),
              ← add_assoc]
        _ = dV_fault := by
          have h_cancel3 : ((-e) + (-e) + (-e)) + (3 : F) * e = 0 := by
            change ((-e) + (-e) + (-e)) + (((1 : F) + 1) + 1) * e = 0
            rw [add_mul, add_mul, one_mul,
                ← neg_add e e, ← neg_add (e + e) e,
                neg_add_cancel ((e + e) + e)]
          rw [h_cancel3, zero_add]
    have h_v3 : V_vote - V_nom = dV_fault / 3 :=
      (NonOrderedField.eq_div_iff_mul_eq h3_ne).mpr h_3err
    have h_sq3 : sq (V_vote - V_nom) = sq dV_fault / m186h_natCast 9 := by
      rw [h_v3, ← h_sq3_eq9]
      unfold sq
      exact p186h_nof_div_mul_div dV_fault dV_fault h3_ne h3_ne
    exact ⟨h_v3, h_sq3⟩
  · intro N k_fault V_vote h_kclN
    let denom : F := m186h_natCast N + 1
    have h_denom_pos : (0 : F) < denom := p186h_natCast_succ_pos N
    have h_denom_ne : denom ≠ 0 := ne_of_gt h_denom_pos
    have h_unscaled0 :
        finSum (N + 1)
          (fun i => m186h_votingBranchSrc N k_fault V_nom dV_fault i - V_vote) = 0 := by
      apply NonOrderedField.eq_of_mul_left_cancel hg_ne
      rw [← m175_nof_finSum_eq_ordered_finSum,
          m175_nof_mul_finSum,
          m175_nof_finSum_eq_ordered_finSum,
          h_kclN,
          mul_zero]
    let e : F := V_vote - V_nom
    have h_neg_e : V_nom - V_vote = -e := by
      apply eq_neg_of_add_eq_zero
      calc (V_vote - V_nom) + (V_nom - V_vote)
        _ = V_vote - V_vote := sub_add_sub_cancel V_vote V_nom V_vote
        _ = 0 := sub_self V_vote
    have h_split :
        finSum (N + 1)
          (fun i => m186h_votingBranchSrc N k_fault V_nom dV_fault i - V_vote) =
        denom * (-e) + dV_fault := by
      rw [← m175_nof_finSum_eq_ordered_finSum]
      have h_term : ∀ i : Fin (N + 1),
          m186h_votingBranchSrc N k_fault V_nom dV_fault i - V_vote =
          (-e) + (if k_fault = i then dV_fault else 0) := by
        intro i
        unfold m186h_votingBranchSrc
        rw [sub_eq_add_neg, add_assoc V_nom _ (-V_vote),
            add_comm (if k_fault = i then dV_fault else 0) (-V_vote),
            ← add_assoc V_nom (-V_vote) _,
            ← sub_eq_add_neg V_nom V_vote,
            h_neg_e]
      rw [m175_nof_finSum_congr h_term,
          m175_nof_finSum_add,
          m175_nof_finSum_ite_eq (N + 1) k_fault (fun _ => dV_fault),
          m175_nof_finSum_eq_ordered_finSum,
          p186h_finSum_const (N + 1) (-e)]
      rfl
    rw [h_split] at h_unscaled0
    have h_Nerr : denom * e = dV_fault := by
      calc denom * e
        _ = (denom * (-e) + dV_fault) + denom * e := by rw [h_unscaled0, zero_add]
        _ = (denom * (-e) + denom * e) + dV_fault := by
          rw [add_assoc (denom * (-e)) dV_fault (denom * e),
              add_comm dV_fault (denom * e),
              ← add_assoc]
        _ = (denom * ((-e) + e)) + dV_fault := by rw [← mul_add]
        _ = (denom * 0) + dV_fault := by rw [neg_add_cancel]
        _ = dV_fault := by rw [mul_zero, zero_add]
    have h_vN : V_vote - V_nom = dV_fault / denom :=
      (NonOrderedField.eq_div_iff_mul_eq h_denom_ne).mpr h_Nerr
    have h_sqN : sq (V_vote - V_nom) = sq dV_fault / sq denom := by
      rw [h_vN]
      unfold sq
      exact p186h_nof_div_mul_div dV_fault dV_fault h_denom_ne h_denom_ne
    exact ⟨h_vN, h_sqN⟩

end M186PartHFaultImmuneQuadStockAndRippleZeroing
-- END M186 PART H

-- BEGIN M186 PART I
section M186PartIPrecisionAnalogAndFilterStockSynthesis

/-!
================================================================================
MODULE 186 — PART I (`Theorems 186.41–186.45`):
ONE-SHOT PRECISION ANALOG / MIXED-SIGNAL COTS-STOCK CIRCUIT SYNTHESIS:
SWITCHED-CAPACITOR CHARGE-REDISTRIBUTION UNIT-STOCK ARRAYS, SINGLE-SKU TWIN-T
EXACT `0`-TRANSMISSION NOTCH FILTERS, THREE-OP-AMP INSTRUMENTATION BRIDGE CMRR
TOLERANCE INVARIANCE, EQUAL-COMPONENT SINGLE-SKU SALLEN–KEY ORTHOGONAL `(ω0, Q)`
SYNTHESIS & MAXWELL–WIEN / GYRATOR-CAPACITOR FREQUENCY-INDEPENDENT STOCK SYNTHESIS
================================================================================
Kernel Purity: Pure constructive stock Lean 4.15.0 (`Init`-only) formalization
================================================================================
-/

/-! ### Private Constructive Algebraic, `finSum`, and `ComplexExt` Helpers (`p186i_*`) -/

private theorem p186i_iff_trans {P Q R : Prop} (h1 : P ↔ Q) (h2 : Q ↔ R) : P ↔ R :=
  ⟨fun hp => h2.mp (h1.mp hp), fun hr => h1.mpr (h2.mpr hr)⟩

private theorem p186i_two_pos {F : Type u} [OrderedField F] : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p186i_two_ne_zero {F : Type u} [OrderedField F] : (2 : F) ≠ 0 :=
  ne_of_gt p186i_two_pos

private theorem p186i_three_pos {F : Type u} [OrderedField F] : (0 : F) < 3 :=
  add_pos p186i_two_pos OrderedField.zero_lt_one

private theorem p186i_three_ne_zero {F : Type u} [OrderedField F] : (3 : F) ≠ 0 :=
  ne_of_gt p186i_three_pos

private theorem p186i_inv_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) :
    (0 : F) < inv a := by
  have hne : a ≠ 0 := ne_of_gt ha
  have h1 : a * inv a = 1 := mul_inv_cancel hne
  cases OrderedField.lt_trichotomy 0 (inv a) with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl heq0 =>
      have h01 : (0 : F) = 1 := by
        calc (0 : F)
          _ = a * 0 := (mul_zero a).symm
          _ = a * inv a := by rw [heq0]
          _ = 1 := h1
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h01.symm)
    | inr hneg =>
      have hpos_neg : (0 : F) < -(inv a) := neg_pos_of_neg hneg
      have hm : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha hpos_neg
      rw [mul_neg, h1] at hm
      have hadd := OrderedField.add_lt_add_left hm 1
      rw [add_zero, add_neg_cancel] at hadd
      exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans OrderedField.zero_lt_one hadd))

private theorem p186i_div_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p186i_inv_pos hb)

private theorem p186i_mul_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl ha_pos =>
    cases (le_iff_lt_or_eq 0 b).mp hb with
    | inl hb_pos => exact le_of_lt (OrderedField.mul_pos ha_pos hb_pos)
    | inr hb_zero =>
      rw [← hb_zero, mul_zero]
      exact le_refl 0
  | inr ha_zero =>
    rw [← ha_zero, zero_mul]
    exact le_refl 0

private theorem p186i_sub_pos_iff_lt {F : Type u} [OrderedField F] (a b : F) :
    (0 : F) < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := OrderedField.add_lt_add_left h a
    rw [add_zero, sub_eq_add_neg, add_comm b (-a), ← add_assoc a (-a) b,
        add_neg_cancel, zero_add] at h1
    exact h1
  · intro h
    have h1 := OrderedField.add_lt_add_left h (-a)
    rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
    exact h1

private theorem p186i_lt_mul_right_iff {F : Type u} [OrderedField F] {a b c : F}
    (hc : (0 : F) < c) : a / c < b ↔ a < b * c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hcinv_pos : (0 : F) < inv c := p186i_inv_pos hc
  constructor
  · intro h
    have hdiff : (0 : F) < b - a / c := (p186i_sub_pos_iff_lt (a / c) b).mpr h
    have hm : (0 : F) < (b - a / c) * c := OrderedField.mul_pos hdiff hc
    rw [sub_mul, mul_comm (a / c) c, NonOrderedField.mul_div_cancel_left a hc_ne] at hm
    exact (p186i_sub_pos_iff_lt a (b * c)).mp hm
  · intro h
    have hdiff : (0 : F) < b * c - a := (p186i_sub_pos_iff_lt a (b * c)).mpr h
    have hm : (0 : F) < (b * c - a) * inv c := OrderedField.mul_pos hdiff hcinv_pos
    rw [sub_mul, mul_assoc b c (inv c), mul_inv_cancel hc_ne, mul_one, ← div_eq_mul_inv] at hm
    exact (p186i_sub_pos_iff_lt (a / c) b).mp hm

private theorem p186i_nof_zero_add {K : Type u} [NonOrderedField K] (a : K) : (0 : K) + a = a :=
  NonOrderedField.zero_add a

private theorem p186i_nof_add_zero {K : Type u} [NonOrderedField K] (a : K) : a + (0 : K) = a :=
  NonOrderedField.add_zero a

private theorem p186i_nof_add_neg_cancel {K : Type u} [NonOrderedField K] (a : K) :
    a + (-a) = (0 : K) :=
  NonOrderedField.add_neg_cancel a

private theorem p186i_nof_neg_add_cancel {K : Type u} [NonOrderedField K] (a : K) :
    (-a) + a = (0 : K) :=
  NonOrderedField.neg_add_cancel a

private theorem p186i_nof_mul_inv_cancel {K : Type u} [NonOrderedField K] {a : K} (ha : a ≠ (0 : K)) :
    a * NonOrderedField.inv a = (1 : K) :=
  NonOrderedField.mul_inv_cancel ha

private theorem p186i_nof_neg_zero {K : Type u} [NonOrderedField K] : -(0 : K) = 0 := by
  apply Eq.symm
  apply NonOrderedField.eq_neg_of_add_eq_zero
  exact p186i_nof_zero_add 0

private theorem p186i_nof_neg_neg {K : Type u} [NonOrderedField K] (a : K) : -(-a) = a := by
  apply Eq.symm
  apply NonOrderedField.eq_neg_of_add_eq_zero
  exact p186i_nof_neg_add_cancel a

private theorem p186i_nof_neg_add {K : Type u} [NonOrderedField K] (a b : K) :
    -(a + b) = (-a) + (-b) := by
  apply Eq.symm
  apply NonOrderedField.eq_neg_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
    _ = (a + (-a)) + (b + (-b)) := NonOrderedField.add_add_add_comm a b (-a) (-b)
    _ = (0 : K) + 0 := by
      rw [p186i_nof_add_neg_cancel a, p186i_nof_add_neg_cancel b]
    _ = 0 := p186i_nof_add_zero 0

private theorem p186i_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  rw [NonOrderedField.mul_comm (-a) b, NonOrderedField.mul_neg, NonOrderedField.mul_comm b a]

private theorem p186i_nof_mul_sub {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [NonOrderedField.sub_def b c, NonOrderedField.left_distrib,
      NonOrderedField.mul_neg, ← NonOrderedField.sub_def]

private theorem p186i_nof_zero_sub {K : Type u} [NonOrderedField K] (a : K) : 0 - a = -a := by
  rw [NonOrderedField.sub_def, p186i_nof_zero_add]

private theorem p186i_nof_div_self {K : Type u} [NonOrderedField K] {a : K} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [NonOrderedField.div_def, p186i_nof_mul_inv_cancel ha]

private theorem p186i_nof_add_div {K : Type u} [NonOrderedField K] (a b c : K) :
    (a + b) / c = a / c + b / c := by
  rw [NonOrderedField.div_def, NonOrderedField.right_distrib,
      ← NonOrderedField.div_def, ← NonOrderedField.div_def]

private theorem p186i_nof_neg_div {K : Type u} [NonOrderedField K] (a c : K) :
    (-a) / c = -(a / c) := by
  rw [NonOrderedField.div_def, p186i_nof_neg_mul, ← NonOrderedField.div_def]

private theorem p186i_nof_mul_div_assoc {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b / c) = (a * b) / c := by
  rw [NonOrderedField.div_def, ← NonOrderedField.mul_assoc, ← NonOrderedField.div_def]

private theorem p186i_nof_div_mul_eq_mul_div {K : Type u} [NonOrderedField K] (a b c : K) :
    (a / c) * b = (a * b) / c := by
  rw [NonOrderedField.mul_comm (a / c) b, p186i_nof_mul_div_assoc, NonOrderedField.mul_comm b a]

private theorem p186i_nof_mul_div_mul_right {K : Type u} [NonOrderedField K]
    (a : K) {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  have hbc : b * c ≠ 0 := NonOrderedField.mul_ne_zero hb hc
  apply Eq.symm
  apply (NonOrderedField.eq_div_iff_mul_eq hbc).mpr
  calc (b * c) * (a / b)
    _ = (c * b) * (a / b) := by rw [NonOrderedField.mul_comm b c]
    _ = c * (b * (a / b)) := NonOrderedField.mul_assoc c b (a / b)
    _ = c * a := by rw [NonOrderedField.mul_div_cancel_left a hb]
    _ = a * c := NonOrderedField.mul_comm c a

private theorem p186i_nof_div_div_eq_mul_div {K : Type u} [NonOrderedField K]
    (a : K) {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (b / c) = (a * c) / b := by
  have hbc_ne : b / c ≠ 0 := by
    intro h0
    have hb0 : b = 0 := by
      calc b
        _ = c * (b / c) := (NonOrderedField.mul_div_cancel_left b hc).symm
        _ = c * 0 := by rw [h0]
        _ = 0 := NonOrderedField.mul_zero c
    exact hb hb0
  apply Eq.symm
  apply (NonOrderedField.eq_div_iff_mul_eq hbc_ne).mpr
  calc (b / c) * ((a * c) / b)
    _ = ((b / c) * (a * c)) / b := p186i_nof_mul_div_assoc (b / c) (a * c) b
    _ = (a * (c * (b / c))) / b := by
      rw [NonOrderedField.mul_comm (b / c) (a * c),
          NonOrderedField.mul_assoc a c (b / c)]
    _ = (a * b) / b := by rw [NonOrderedField.mul_div_cancel_left b hc]
    _ = a := NonOrderedField.mul_div_cancel_right a hb

private theorem p186i_nof_eq_of_mul_right_cancel {K : Type u} [NonOrderedField K]
    {k a b : K} (hk : k ≠ 0) (h : a * k = b * k) : a = b := by
  apply NonOrderedField.eq_of_mul_left_cancel hk
  rw [NonOrderedField.mul_comm k a, NonOrderedField.mul_comm k b]
  exact h

private theorem p186i_finSum_congr {F : Type u} [OrderedField F] {n : Nat} {f g : Fin n → F}
    (h : ∀ k : Fin n, f k = g k) : finSum n f = finSum n g := by
  rw [← m175_nof_finSum_eq_ordered_finSum, ← m175_nof_finSum_eq_ordered_finSum]
  exact m175_nof_finSum_congr h

private theorem p186i_finSum_zero {F : Type u} [OrderedField F] (n : Nat) :
    finSum n (fun _ => (0 : F)) = 0 := by
  rw [← m175_nof_finSum_eq_ordered_finSum]
  exact m175_nof_finSum_zero n

private theorem p186i_finSum_sub {F : Type u} [OrderedField F] (n : Nat) (f g : Fin n → F) :
    finSum n (fun k => f k - g k) = finSum n f - finSum n g := by
  rw [← m175_nof_finSum_eq_ordered_finSum,
      ← m175_nof_finSum_eq_ordered_finSum,
      ← m175_nof_finSum_eq_ordered_finSum]
  exact m175_nof_finSum_sub n f g

private theorem p186i_finSum_mul {F : Type u} [OrderedField F] (n : Nat) (f : Fin n → F) (c : F) :
    finSum n (fun k => f k * c) = finSum n f * c := by
  calc finSum n (fun k => f k * c)
    _ = finSum n (fun k => c * f k) := p186i_finSum_congr (fun k => mul_comm (f k) c)
    _ = m175_nof_finSum n (fun k => c * f k) := (m175_nof_finSum_eq_ordered_finSum n _).symm
    _ = c * m175_nof_finSum n f := (m175_nof_mul_finSum n c f).symm
    _ = c * finSum n f := by rw [m175_nof_finSum_eq_ordered_finSum]
    _ = finSum n f * c := mul_comm c (finSum n f)

/-! Syntactic `ComplexExt.zero` / `ComplexExt.one` rewrite lemmas -/

private theorem p186i_c_zero_add {F : Type u} [OrderedField F] (z : ComplexExt F) :
    ComplexExt.zero + z = z :=
  NonOrderedField.zero_add z

private theorem p186i_c_add_zero {F : Type u} [OrderedField F] (z : ComplexExt F) :
    z + ComplexExt.zero = z :=
  NonOrderedField.add_zero z

private theorem p186i_c_add_neg_cancel {F : Type u} [OrderedField F] (z : ComplexExt F) :
    z + (-z) = ComplexExt.zero :=
  NonOrderedField.add_neg_cancel z

private theorem p186i_c_neg_add_cancel {F : Type u} [OrderedField F] (z : ComplexExt F) :
    (-z) + z = ComplexExt.zero :=
  NonOrderedField.neg_add_cancel z

private theorem p186i_c_neg_zero {F : Type u} [OrderedField F] :
    -(ComplexExt.zero : ComplexExt F) = ComplexExt.zero :=
  p186i_nof_neg_zero

private theorem p186i_c_sub_zero {F : Type u} [OrderedField F] (z : ComplexExt F) :
    z - ComplexExt.zero = z := by
  rw [NonOrderedField.sub_def, p186i_c_neg_zero, p186i_c_add_zero]

private theorem p186i_c_sub_self {F : Type u} [OrderedField F] (z : ComplexExt F) :
    z - z = ComplexExt.zero :=
  NonOrderedField.sub_self z

private theorem p186i_c_mul_zero {F : Type u} [OrderedField F] (z : ComplexExt F) :
    z * ComplexExt.zero = ComplexExt.zero :=
  NonOrderedField.mul_zero z

private theorem p186i_c_one_mul {F : Type u} [OrderedField F] (z : ComplexExt F) :
    ComplexExt.one * z = z :=
  NonOrderedField.one_mul z

private theorem p186i_c_mul_one {F : Type u} [OrderedField F] (z : ComplexExt F) :
    z * ComplexExt.one = z :=
  NonOrderedField.mul_one z

private theorem p186i_c_ofReal_one {F : Type u} [OrderedField F] :
    ComplexExt.ofReal (1 : F) = ComplexExt.one := rfl

private theorem p186i_complex_I_sq {F : Type u} [OrderedField F] :
    (ComplexExt.I : ComplexExt F) * ComplexExt.I = -ComplexExt.one := by
  apply ComplexExt.ext
  · show (0 : F) * 0 - (1 : F) * 1 = -(1 : F)
    rw [mul_zero, one_mul, sub_eq_add_neg, zero_add]
  · show (0 : F) * 1 + (1 : F) * 0 = -(0 : F)
    rw [zero_mul, mul_zero, add_zero, neg_zero]

private theorem p186i_complex_ofReal_ne_zero {F : Type u} [OrderedField F] {x : F} (hx : x ≠ 0) :
    (ComplexExt.ofReal x : ComplexExt F) ≠ ComplexExt.zero := by
  intro h
  exact hx (congrArg ComplexExt.re h)

private theorem p186i_complex_one_add_I_ne_zero {F : Type u} [OrderedField F] :
    (ComplexExt.one + ComplexExt.I : ComplexExt F) ≠ ComplexExt.zero := by
  intro h
  have hre : (1 : F) + 0 = 0 := congrArg ComplexExt.re h
  rw [add_zero] at hre
  exact ne_of_gt OrderedField.zero_lt_one hre

private theorem p186i_complex_rect_re {F : Type u} [OrderedField F] (a b : F) :
    (ComplexExt.ofReal a + ComplexExt.I * ComplexExt.ofReal b).re = a := by
  show a + ((0 : F) * b - (1 : F) * 0) = a
  rw [zero_mul, mul_zero, sub_self, add_zero]

private theorem p186i_complex_rect_im {F : Type u} [OrderedField F] (a b : F) :
    (ComplexExt.ofReal a + ComplexExt.I * ComplexExt.ofReal b).im = b := by
  show (0 : F) + ((0 : F) * 0 + (1 : F) * b) = b
  rw [mul_zero, one_mul, zero_add, zero_add]

private theorem p186i_complex_normSq_one {F : Type u} [OrderedField F] :
    ComplexExt.normSq (ComplexExt.one : ComplexExt F) = 1 := by
  show sq (1 : F) + sq (0 : F) = 1
  unfold sq
  rw [mul_one, mul_zero, add_zero]

private theorem p186i_complex_normSq_I {F : Type u} [OrderedField F] :
    ComplexExt.normSq (ComplexExt.I : ComplexExt F) = 1 := by
  show sq (0 : F) + sq (1 : F) = 1
  unfold sq
  rw [mul_zero, mul_one, zero_add]

private theorem p186i_complex_normSq_ofReal {F : Type u} [OrderedField F] (x : F) :
    ComplexExt.normSq (ComplexExt.ofReal x) = sq x := by
  show sq x + sq (0 : F) = sq x
  unfold sq
  rw [mul_zero, add_zero]

private theorem p186i_complex_normSq_mul {F : Type u} [OrderedField F]
    (z w : ComplexExt F) :
    ComplexExt.normSq (z * w) = ComplexExt.normSq z * ComplexExt.normSq w := by
  show sq (z.re * w.re - z.im * w.im) + sq (z.re * w.im + z.im * w.re) =
       (sq z.re + sq z.im) * (sq w.re + sq w.im)
  unfold sq
  let a := z.re
  let b := z.im
  let c := w.re
  let d := w.im
  change (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
         (a * a + b * b) * (c * c + d * d)
  have hac_bd : (a * c) * (b * d) = (a * b) * (c * d) :=
    NonOrderedField.mul_mul_mul_comm a c b d
  have had_bc : (a * d) * (b * c) = (a * b) * (c * d) := by
    rw [NonOrderedField.mul_mul_mul_comm a d b c, mul_comm d c]
  have h1 : (a * c - b * d) * (a * c - b * d) =
      ((a * a) * (c * c) + (b * b) * (d * d)) - ((a * b) * (c * d) + (a * b) * (c * d)) := by
    calc (a * c - b * d) * (a * c - b * d)
      _ = ((a * c) * (a * c) - (b * d) * (a * c)) -
          ((a * c) * (b * d) - (b * d) * (b * d)) := by
        rw [mul_sub, sub_mul, sub_mul]
      _ = ((a * a) * (c * c) - (a * b) * (c * d)) -
          ((a * b) * (c * d) - (b * b) * (d * d)) := by
        rw [NonOrderedField.mul_mul_mul_comm a c a c,
            NonOrderedField.mul_mul_mul_comm b d b d,
            mul_comm (b * d) (a * c), hac_bd]
      _ = ((a * a) * (c * c) + (-((a * b) * (c * d)))) +
          ((-((a * b) * (c * d))) + (b * b) * (d * d)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      _ = ((a * a) * (c * c) + (b * b) * (d * d)) +
          ((-((a * b) * (c * d))) + (-((a * b) * (c * d)))) := by
        rw [add_comm (-((a * b) * (c * d))) ((b * b) * (d * d)),
            add_add_add_comm]
      _ = ((a * a) * (c * c) + (b * b) * (d * d)) -
          ((a * b) * (c * d) + (a * b) * (c * d)) := by
        rw [← neg_add, ← sub_eq_add_neg]
  have h2 : (a * d + b * c) * (a * d + b * c) =
      ((a * a) * (d * d) + (b * b) * (c * c)) + ((a * b) * (c * d) + (a * b) * (c * d)) := by
    calc (a * d + b * c) * (a * d + b * c)
      _ = ((a * d) * (a * d) + (a * d) * (b * c)) +
          ((b * c) * (a * d) + (b * c) * (b * c)) := by
        rw [NonOrderedField.bilinear_four_term_identity, add_assoc]
      _ = ((a * a) * (d * d) + (a * b) * (c * d)) +
          ((a * b) * (c * d) + (b * b) * (c * c)) := by
        rw [NonOrderedField.mul_mul_mul_comm a d a d,
            NonOrderedField.mul_mul_mul_comm b c b c,
            mul_comm (b * c) (a * d), had_bc]
      _ = ((a * a) * (d * d) + (b * b) * (c * c)) +
          ((a * b) * (c * d) + (a * b) * (c * d)) := by
        rw [add_comm ((a * b) * (c * d)) ((b * b) * (c * c)), add_add_add_comm]
  calc (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c)
    _ = (((a * a) * (c * c) + (b * b) * (d * d)) - ((a * b) * (c * d) + (a * b) * (c * d))) +
        (((a * a) * (d * d) + (b * b) * (c * c)) + ((a * b) * (c * d) + (a * b) * (c * d))) := by
      rw [h1, h2]
    _ = (((a * a) * (c * c) + (b * b) * (d * d)) + ((a * a) * (d * d) + (b * b) * (c * c))) +
        ((-((a * b) * (c * d) + (a * b) * (c * d))) + ((a * b) * (c * d) + (a * b) * (c * d))) := by
      rw [sub_eq_add_neg, add_add_add_comm]
    _ = ((a * a) * (c * c) + (b * b) * (d * d)) + ((a * a) * (d * d) + (b * b) * (c * c)) := by
      rw [neg_add_cancel, add_zero]
    _ = ((a * a) * (c * c) + (a * a) * (d * d)) + ((b * b) * (c * c) + (b * b) * (d * d)) := by
      rw [add_add_add_comm, add_comm ((b * b) * (d * d)) ((b * b) * (c * c))]
    _ = (a * a + b * b) * (c * c + d * d) := by
      rw [← mul_add (a * a) (c * c) (d * d),
          ← mul_add (b * b) (c * c) (d * d),
          ← add_mul (a * a) (b * b) (c * c + d * d)]

private theorem p186i_complex_normSq_div {F : Type u} [OrderedField F]
    (z : ComplexExt F) {w : ComplexExt F} (hw : w ≠ ComplexExt.zero) :
    ComplexExt.normSq (z / w) = ComplexExt.normSq z / ComplexExt.normSq w := by
  have hNw_ne : ComplexExt.normSq w ≠ 0 := by
    intro h0
    have hwre0 : w.re = 0 := by
      cases OrderedField.lt_trichotomy w.re 0 with
      | inl hlt =>
        have hp : (0 : F) < sq w.re :=
          sq_pos_of_ne_zero (fun h => OrderedField.lt_irrefl 0 (h ▸ hlt))
        exact False.elim (ne_of_gt (add_pos_of_pos_of_nonneg hp (sq_nonneg w.im)) h0)
      | inr hrest =>
        cases hrest with
        | inl hz => exact hz
        | inr hgt =>
          have hp : (0 : F) < sq w.re := sq_pos_of_ne_zero (ne_of_gt hgt)
          exact False.elim (ne_of_gt (add_pos_of_pos_of_nonneg hp (sq_nonneg w.im)) h0)
    have hwim0 : w.im = 0 := by
      cases OrderedField.lt_trichotomy w.im 0 with
      | inl hlt =>
        have hp : (0 : F) < sq w.im :=
          sq_pos_of_ne_zero (fun h => OrderedField.lt_irrefl 0 (h ▸ hlt))
        exact False.elim (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg w.re) hp) h0)
      | inr hrest =>
        cases hrest with
        | inl hz => exact hz
        | inr hgt =>
          have hp : (0 : F) < sq w.im := sq_pos_of_ne_zero (ne_of_gt hgt)
          exact False.elim (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg w.re) hp) h0)
    exact hw (ComplexExt.ext hwre0 hwim0)
  apply (NonOrderedField.eq_div_iff_mul_eq hNw_ne).mpr
  rw [← p186i_complex_normSq_mul, NonOrderedField.mul_div_cancel_left z hw]


/-! ### Theorem 186.41: Switched-Capacitor Charge-Redistribution Unit-Stock Arrays -/

/-- Physical bank capacitance `C_k = w_k * C_u` synthesized by placing `w_k` identical
    unit stock MLCCs of capacitance `C_u` in parallel. -/
def m186i_unitStockCap {F : Type u} [OrderedField F] (w_k C_u : F) : F :=
  w_k * C_u

/-- Total top-plate nodal charge of an `N`-bank bottom-plate-switched unit-stock capacitor array
    in direct charge-sharing mode with top-plate-to-ground parasitic capacitance `C_par`:
    `Q_top(vBot, vTop) = ∑_{k < N} (w_k * C_u) * (vTop - vBot_k) + C_par * vTop`. -/
def m186i_capArrayDirectCharge {F : Type u} [OrderedField F]
    (N : Nat) (w : Fin N → F) (C_u C_par : F) (vBot : Fin N → F) (vTop : F) : F :=
  finSum N (fun k => m186i_unitStockCap (w k) C_u * (vTop - vBot k)) + C_par * vTop

/-- Total top-plate nodal charge of an `N`-bank unit-stock capacitor array in virtual-ground
    charge-transfer integration mode into feedback bank `C_fb = w_fb * C_u` in the presence
    of an ARBITRARY nonlinear voltage-dependent top-plate parasitic law `C_par_nl : F → F`:
    `Q_vg(vBot, vTop, vAmp) = ∑_{k < N} (w_k * C_u) * (vTop - vBot_k) + (w_fb * C_u) * (vTop - vAmp) + C_par_nl(vTop) * vTop`. -/
def m186i_capArrayVirtualGroundCharge {F : Type u} [OrderedField F]
    (N : Nat) (w : Fin N → F) (w_fb C_u : F) (C_par_nl : F → F)
    (vBot : Fin N → F) (vTop vAmp : F) : F :=
  finSum N (fun k => m186i_unitStockCap (w k) C_u * (vTop - vBot k)) +
    m186i_unitStockCap w_fb C_u * (vTop - vAmp) +
    C_par_nl vTop * vTop

private theorem p186i_direct_charge_reset {F : Type u} [OrderedField F]
    (N : Nat) (w : Fin N → F) (C_u C_par : F) :
    m186i_capArrayDirectCharge N w C_u C_par (fun _ => 0) 0 = 0 := by
  unfold m186i_capArrayDirectCharge m186i_unitStockCap
  have hsum : finSum N (fun k => (w k * C_u) * ((0 : F) - 0)) = 0 := by
    calc finSum N (fun k => (w k * C_u) * ((0 : F) - 0))
      _ = finSum N (fun _ => (0 : F)) :=
        p186i_finSum_congr (fun k => by rw [sub_self, mul_zero])
      _ = 0 := p186i_finSum_zero N
  rw [hsum, mul_zero, add_zero]

private theorem p186i_direct_charge_expand {F : Type u} [OrderedField F]
    (N : Nat) (w b : Fin N → F) (C_u C_par V_ref V_out : F) :
    m186i_capArrayDirectCharge N w C_u C_par (fun k => b k * V_ref) V_out =
      (finSum N w * C_u + C_par) * V_out -
        ((finSum N (fun k => w k * b k) * C_u) * V_ref) := by
  unfold m186i_capArrayDirectCharge m186i_unitStockCap
  have hterm : ∀ k : Fin N,
      (w k * C_u) * (V_out - b k * V_ref) =
        w k * (C_u * V_out) - (w k * b k) * (C_u * V_ref) := by
    intro k
    calc (w k * C_u) * (V_out - b k * V_ref)
      _ = (w k * C_u) * V_out - (w k * C_u) * (b k * V_ref) := mul_sub _ _ _
      _ = w k * (C_u * V_out) - (w k * b k) * (C_u * V_ref) := by
        rw [mul_assoc (w k) C_u V_out, NonOrderedField.mul_mul_mul_comm (w k) C_u (b k) V_ref]
  calc finSum N (fun k => (w k * C_u) * (V_out - b k * V_ref)) + C_par * V_out
    _ = finSum N (fun k => w k * (C_u * V_out) - (w k * b k) * (C_u * V_ref)) + C_par * V_out := by
      rw [p186i_finSum_congr hterm]
    _ = (finSum N (fun k => w k * (C_u * V_out)) -
          finSum N (fun k => (w k * b k) * (C_u * V_ref))) + C_par * V_out := by
      rw [p186i_finSum_sub]
    _ = ((finSum N w * C_u) * V_out -
          (finSum N (fun k => w k * b k) * C_u) * V_ref) + C_par * V_out := by
      rw [p186i_finSum_mul N w (C_u * V_out),
          p186i_finSum_mul N (fun k => w k * b k) (C_u * V_ref),
          ← mul_assoc (finSum N w) C_u V_out,
          ← mul_assoc (finSum N (fun k => w k * b k)) C_u V_ref]
    _ = ((finSum N w * C_u) * V_out + C_par * V_out) -
          ((finSum N (fun k => w k * b k) * C_u) * V_ref) := by
      rw [sub_eq_add_neg, add_assoc,
          add_comm (-((finSum N (fun k => w k * b k) * C_u) * V_ref)) (C_par * V_out),
          ← add_assoc, ← sub_eq_add_neg]
    _ = (finSum N w * C_u + C_par) * V_out -
          ((finSum N (fun k => w k * b k) * C_u) * V_ref) := by
      rw [← add_mul]

/-- **Theorem 186.41 (`m186_charge_redistribution_unit_capacitor_array_exact_dac_and_parasitic_insensitivity`)**:
    **One-Shot Charge-Redistribution Unit-Stock Capacitor Array DAC & Nonlinear Parasitic Insensitivity**:
    For an `N`-bank bottom-plate-referenced unit-stock capacitor array `C_k = w k * C_u` built from
    identical unit stock capacitance `C_u > 0` (`W_tot = finSum N w > 0`) switched by digital/ratio vector
    `b : Fin N → F` (`b k = 1 → V_ref`, `b k = 0 → 0`), with top-plate parasitic `C_par ≥ 0`:
    1. **Exact General Charge-Conservation Transfer Law (`Q_final = Q_initial`)**:
       From reset (`Q_initial = 0`), charge conservation uniquely yields
       `V_out = ((finSum N (fun k => w k * b k) * C_u) / (finSum N w * C_u + C_par)) * V_ref`;
    2. **(a) Direct Charge Sharing (`C_par = 0`) & 100% Identical `C_u` Cancellation**:
       When `C_par = 0`, `Q_final = Q_initial` holds if and only if
       `V_out = (finSum N (fun k => w k * b k) / finSum N w) * V_ref`, with `C_u` canceling 100%
       identically (complete immunity to any batch-wide MLCC tolerance shift `C_u ↦ C_u' > 0`!);
    3. **(b) Virtual-Ground Charge-Transfer Integration (`V_top = 0` into `C_fb = w_fb * C_u`)**:
       For EVERY arbitrary nonlinear voltage-dependent top-plate parasitic law `C_par_nl : F → F`,
       top-plate parasitic charge at `V_top = 0` vanishes identically (`C_par_nl 0 * 0 = 0`), and
       `Q_final = Q_initial` holds if and only if
       `V_amp = (-(finSum N (fun k => w k * b k)) / w_fb) * V_ref`
       (exact gain `-(finSum N (fun k => w k * b k)) / w_fb`, independent of BOTH `C_u` and `C_par_nl`!). -/
theorem m186_charge_redistribution_unit_capacitor_array_exact_dac_and_parasitic_insensitivity
    {F : Type u} [OrderedField F]
    (N : Nat) (w b : Fin N → F) (C_u C_par w_fb V_ref : F)
    (hCu : (0 : F) < C_u) (hW : (0 : F) < finSum N w)
    (hCpar : (0 : F) ≤ C_par) (hw_fb : (0 : F) < w_fb) :
    let W_tot := finSum N w
    let W_code := finSum N (fun k => w k * b k)
    (m186i_capArrayDirectCharge N w C_u C_par (fun _ => 0) 0 = 0 ∧
      ∀ V_out : F,
        m186i_capArrayDirectCharge N w C_u C_par (fun k => b k * V_ref) V_out =
          m186i_capArrayDirectCharge N w C_u C_par (fun _ => 0) 0 ↔
        V_out = ((W_code * C_u) / (W_tot * C_u + C_par)) * V_ref) ∧
    ((∀ V_out : F,
        m186i_capArrayDirectCharge N w C_u 0 (fun k => b k * V_ref) V_out =
          m186i_capArrayDirectCharge N w C_u 0 (fun _ => 0) 0 ↔
        V_out = (W_code / W_tot) * V_ref) ∧
      (∀ (C_u' : F), (0 : F) < C_u' → ∀ V_out : F,
        m186i_capArrayDirectCharge N w C_u 0 (fun k => b k * V_ref) V_out = 0 ↔
        m186i_capArrayDirectCharge N w C_u' 0 (fun k => b k * V_ref) V_out = 0)) ∧
    (∀ (C_par_nl : F → F),
      C_par_nl 0 * 0 = 0 ∧
      m186i_capArrayVirtualGroundCharge N w w_fb C_u C_par_nl (fun _ => 0) 0 0 = 0 ∧
      (∀ V_amp : F,
        m186i_capArrayVirtualGroundCharge N w w_fb C_u C_par_nl
          (fun k => b k * V_ref) 0 V_amp =
        m186i_capArrayVirtualGroundCharge N w w_fb C_u C_par_nl (fun _ => 0) 0 0 ↔
        V_amp = ((-W_code) / w_fb) * V_ref)) := by
  intro W_tot W_code
  have hCu_ne : C_u ≠ 0 := ne_of_gt hCu
  have hW_ne : W_tot ≠ 0 := ne_of_gt hW
  have hWCu_pos : (0 : F) < W_tot * C_u := OrderedField.mul_pos hW hCu
  have hDen_pos : (0 : F) < W_tot * C_u + C_par := add_pos_of_pos_of_nonneg hWCu_pos hCpar
  have hDen_ne : W_tot * C_u + C_par ≠ 0 := ne_of_gt hDen_pos
  have h_gen : ∀ (Cp : F), W_tot * C_u + Cp ≠ 0 → ∀ V_out : F,
      m186i_capArrayDirectCharge N w C_u Cp (fun k => b k * V_ref) V_out =
        m186i_capArrayDirectCharge N w C_u Cp (fun _ => 0) 0 ↔
      V_out = ((W_code * C_u) / (W_tot * C_u + Cp)) * V_ref := by
    intro Cp hCp_ne V_out
    have hexp := p186i_direct_charge_expand N w b C_u Cp V_ref V_out
    have hrst := p186i_direct_charge_reset N w C_u Cp
    have h1 :
        m186i_capArrayDirectCharge N w C_u Cp (fun k => b k * V_ref) V_out =
          m186i_capArrayDirectCharge N w C_u Cp (fun _ => 0) 0 ↔
        (W_tot * C_u + Cp) * V_out - ((W_code * C_u) * V_ref) = 0 := by
      constructor
      · intro h
        rw [← hexp, h, hrst]
      · intro h
        rw [hexp, hrst, h]
    have h2 :
        (W_tot * C_u + Cp) * V_out - ((W_code * C_u) * V_ref) = 0 ↔
        (W_tot * C_u + Cp) * V_out = (W_code * C_u) * V_ref :=
      NonOrderedField.sub_eq_zero_iff
    have h3 :
        (W_tot * C_u + Cp) * V_out = (W_code * C_u) * V_ref ↔
        V_out = ((W_code * C_u) / (W_tot * C_u + Cp)) * V_ref := by
      have heq_rhs :
          ((W_code * C_u) * V_ref) / (W_tot * C_u + Cp) =
          ((W_code * C_u) / (W_tot * C_u + Cp)) * V_ref :=
        (p186i_nof_div_mul_eq_mul_div (W_code * C_u) V_ref (W_tot * C_u + Cp)).symm
      constructor
      · intro hm
        rw [← heq_rhs]
        exact (NonOrderedField.eq_div_iff_mul_eq hCp_ne).mpr hm
      · intro hv
        rw [← heq_rhs] at hv
        exact (NonOrderedField.eq_div_iff_mul_eq hCp_ne).mp hv
    exact p186i_iff_trans h1 (p186i_iff_trans h2 h3)
  have h_cpar0 : ∀ (Cu1 : F), (0 : F) < Cu1 → ∀ V_out : F,
      m186i_capArrayDirectCharge N w Cu1 0 (fun k => b k * V_ref) V_out =
        m186i_capArrayDirectCharge N w Cu1 0 (fun _ => 0) 0 ↔
      V_out = (W_code / W_tot) * V_ref := by
    intro Cu1 hCu1 V_out
    have hCu1_ne : Cu1 ≠ 0 := ne_of_gt hCu1
    have hWCu1_ne : W_tot * Cu1 ≠ 0 := NonOrderedField.mul_ne_zero hW_ne hCu1_ne
    have hexp := p186i_direct_charge_expand N w b Cu1 0 V_ref V_out
    have hrst := p186i_direct_charge_reset N w Cu1 0
    have hcancel : (W_code * Cu1) / (W_tot * Cu1 + 0) = W_code / W_tot := by
      rw [add_zero]
      exact p186i_nof_mul_div_mul_right W_code hW_ne hCu1_ne
    have hWCu1_0_ne : W_tot * Cu1 + 0 ≠ 0 := by
      rw [add_zero]
      exact hWCu1_ne
    constructor
    · intro h
      have h_lhs : (W_tot * Cu1 + 0) * V_out - ((W_code * Cu1) * V_ref) = 0 := by
        rw [← hexp, h, hrst]
      have hm := NonOrderedField.sub_eq_zero_iff.mp h_lhs
      have hv := (NonOrderedField.eq_div_iff_mul_eq hWCu1_0_ne).mpr hm
      rw [← p186i_nof_div_mul_eq_mul_div, hcancel] at hv
      exact hv
    · intro hv
      rw [← hcancel, p186i_nof_div_mul_eq_mul_div] at hv
      have hm := (NonOrderedField.eq_div_iff_mul_eq hWCu1_0_ne).mp hv
      have hsub0 := NonOrderedField.sub_eq_zero_iff.mpr hm
      rw [hexp, hrst, hsub0]
  refine ⟨⟨p186i_direct_charge_reset N w C_u C_par, h_gen C_par hDen_ne⟩,
          ⟨h_cpar0 C_u hCu, ?_⟩, ?_⟩
  · intro C_u' hCu' V_out
    have hr0 := p186i_direct_charge_reset N w C_u 0
    have hr0' := p186i_direct_charge_reset N w C_u' 0
    have he1 := h_cpar0 C_u hCu V_out
    have he2 := h_cpar0 C_u' hCu' V_out
    constructor
    · intro h
      have hv := he1.mp (h.trans hr0.symm)
      exact (he2.mpr hv).trans hr0'
    · intro h'
      have hv := he2.mp (h'.trans hr0'.symm)
      exact (he1.mpr hv).trans hr0
  · intro C_par_nl
    have h_par0 : C_par_nl 0 * 0 = 0 := mul_zero (C_par_nl 0)
    have h_vg_rst :
        m186i_capArrayVirtualGroundCharge N w w_fb C_u C_par_nl (fun _ => 0) 0 0 = 0 := by
      unfold m186i_capArrayVirtualGroundCharge m186i_unitStockCap
      have hs0 : finSum N (fun k => (w k * C_u) * ((0 : F) - 0)) = 0 := by
        calc finSum N (fun k => (w k * C_u) * ((0 : F) - 0))
          _ = finSum N (fun _ => (0 : F)) :=
            p186i_finSum_congr (fun k => by rw [sub_self, mul_zero])
          _ = 0 := p186i_finSum_zero N
      rw [hs0, sub_self, mul_zero, h_par0, add_zero, add_zero]
    refine ⟨h_par0, h_vg_rst, ?_⟩
    intro V_amp
    have hw_fb_ne : w_fb ≠ 0 := ne_of_gt hw_fb
    have h_vg_exp :
        m186i_capArrayVirtualGroundCharge N w w_fb C_u C_par_nl
          (fun k => b k * V_ref) 0 V_amp =
        -((W_code * V_ref + w_fb * V_amp) * C_u) := by
      unfold m186i_capArrayVirtualGroundCharge m186i_unitStockCap
      have hsum_vg :
          finSum N (fun k => (w k * C_u) * ((0 : F) - b k * V_ref)) =
          -((W_code * V_ref) * C_u) := by
        have h_each : ∀ k : Fin N,
            (w k * C_u) * ((0 : F) - b k * V_ref) =
            (0 : F) - ((w k * b k) * (V_ref * C_u)) := by
          intro k
          rw [mul_sub, mul_zero, NonOrderedField.mul_mul_mul_comm (w k) C_u (b k) V_ref,
              mul_comm C_u V_ref]
        calc finSum N (fun k => (w k * C_u) * ((0 : F) - b k * V_ref))
          _ = finSum N (fun k => (0 : F) - ((w k * b k) * (V_ref * C_u))) :=
            p186i_finSum_congr h_each
          _ = finSum N (fun _ => (0 : F)) -
                finSum N (fun k => (w k * b k) * (V_ref * C_u)) :=
            p186i_finSum_sub N _ _
          _ = (0 : F) - (W_code * (V_ref * C_u)) := by
            rw [p186i_finSum_zero, p186i_finSum_mul]
          _ = -((W_code * V_ref) * C_u) := by
            rw [p186i_nof_zero_sub, mul_assoc W_code V_ref C_u]
      have hfb_vg : (w_fb * C_u) * ((0 : F) - V_amp) = -((w_fb * V_amp) * C_u) := by
        rw [p186i_nof_zero_sub, mul_neg, mul_assoc w_fb C_u V_amp,
            mul_comm C_u V_amp, ← mul_assoc w_fb V_amp C_u]
      rw [hsum_vg, hfb_vg, h_par0, add_zero, ← neg_add, ← add_mul]
    constructor
    · intro h
      rw [h_vg_exp, h_vg_rst] at h
      have h_inner_Cu : (W_code * V_ref + w_fb * V_amp) * C_u = 0 := by
        calc (W_code * V_ref + w_fb * V_amp) * C_u
          _ = -(-((W_code * V_ref + w_fb * V_amp) * C_u)) := (neg_neg _).symm
          _ = -(0 : F) := by rw [h]
          _ = 0 := neg_zero
      have h_inner : W_code * V_ref + w_fb * V_amp = 0 := by
        apply p186i_nof_eq_of_mul_right_cancel hCu_ne
        rw [h_inner_Cu, zero_mul]
      have h_mul_eq : w_fb * V_amp = (-W_code) * V_ref := by
        calc w_fb * V_amp
          _ = -(W_code * V_ref) := eq_neg_of_add_eq_zero h_inner
          _ = (-W_code) * V_ref := (neg_mul W_code V_ref).symm
      have hv := (NonOrderedField.eq_div_iff_mul_eq hw_fb_ne).mpr h_mul_eq
      rw [← p186i_nof_div_mul_eq_mul_div] at hv
      exact hv
    · intro hv
      rw [p186i_nof_div_mul_eq_mul_div] at hv
      have h_mul_eq : w_fb * V_amp = (-W_code) * V_ref :=
        (NonOrderedField.eq_div_iff_mul_eq hw_fb_ne).mp hv
      have h_sum0 : W_code * V_ref + w_fb * V_amp = 0 := by
        rw [h_mul_eq, neg_mul, add_neg_cancel]
      rw [h_vg_exp, h_vg_rst, h_sum0, zero_mul, neg_zero]


/-! ### Theorem 186.42: Single-SKU Twin-T Passive RC Exact Zero-Transmission Notch Synthesis -/

/-- Shunt capacitance of the Single-SKU Twin-T low-pass T-branch formed by placing
    2 identical stock capacitors `C_s` in parallel (`C_s + C_s = 2 * C_s`). -/
def m186i_twinTLowShuntCap {F : Type u} [OrderedField F] (C_s : F) : F :=
  C_s + C_s

/-- Shunt resistance of the Single-SKU Twin-T high-pass T-branch formed by placing
    2 identical stock resistors `R_s` in parallel (`(R_s * R_s) / (R_s + R_s) = R_s / 2`). -/
def m186i_twinTHighShuntRes {F : Type u} [OrderedField F] (R_s : F) : F :=
  (R_s * R_s) / (R_s + R_s)

/-- Exact nodal KCL of the Single-SKU Twin-T low-pass T-branch (`R_s` — shunt `2 * C_s` — `R_s`)
    over `ComplexExt F` at angular frequency `ω`, relating `(V_in, V_mid_low, V_out)` and
    branch output current `I_out_low` entering the output node. -/
def m186i_twinTLowPassKCL {F : Type u} [OrderedField F]
    (R_s C_s ω : F) (V_in V_mid_low V_out I_out_low : ComplexExt F) : Prop :=
  ((V_mid_low - V_in) / ComplexExt.ofReal R_s +
    (ComplexExt.I * ComplexExt.ofReal (ω * (2 * C_s))) * V_mid_low +
    (V_mid_low - V_out) / ComplexExt.ofReal R_s = ComplexExt.zero) ∧
  (I_out_low = (V_mid_low - V_out) / ComplexExt.ofReal R_s)

/-- Exact nodal KCL of the Single-SKU Twin-T high-pass T-branch (`C_s` — shunt `R_s / 2` — `C_s`)
    over `ComplexExt F` at angular frequency `ω`, relating `(V_in, V_mid_high, V_out)` and
    branch output current `I_out_high` entering the output node. -/
def m186i_twinTHighPassKCL {F : Type u} [OrderedField F]
    (R_s C_s ω : F) (V_in V_mid_high V_out I_out_high : ComplexExt F) : Prop :=
  ((ComplexExt.I * ComplexExt.ofReal (ω * C_s)) * (V_mid_high - V_in) +
    ComplexExt.ofReal (1 / (R_s / 2)) * V_mid_high +
    (ComplexExt.I * ComplexExt.ofReal (ω * C_s)) * (V_mid_high - V_out) = ComplexExt.zero) ∧
  (I_out_high = (ComplexExt.I * ComplexExt.ofReal (ω * C_s)) * (V_mid_high - V_out))

/-- Short-circuit forward transfer admittance `Y21_low(ω0)` of the low-pass T-branch at `ω0`. -/
def m186i_twinTY21Low {F : Type u} [OrderedField F] (R_s : F) : ComplexExt F :=
  ComplexExt.one / (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I))

/-- Short-circuit forward transfer admittance `Y21_high(ω0)` of the high-pass T-branch at `ω0`. -/
def m186i_twinTY21High {F : Type u} [OrderedField F] (R_s : F) : ComplexExt F :=
  (ComplexExt.I * ComplexExt.I) / (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I))

private theorem p186i_twin_low_rearrange {F : Type u} [OrderedField F]
    (vm vin vout : ComplexExt F) :
    (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * vm - (vin + vout) =
      ((vm - vin) + (ComplexExt.ofReal (2 : F) * ComplexExt.I) * vm) + (vm - vout) := by
  have h2 : ComplexExt.ofReal (2 : F) = ComplexExt.one + ComplexExt.one :=
    ComplexExt.ofReal_add 1 1
  have h_expand :
      (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * vm =
      (vm + (ComplexExt.ofReal (2 : F) * ComplexExt.I) * vm) + vm := by
    calc (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * vm
      _ = (ComplexExt.ofReal (2 : F) + ComplexExt.ofReal (2 : F) * ComplexExt.I) * vm := by
        rw [NonOrderedField.left_distrib, p186i_c_mul_one]
      _ = (vm + vm) + (ComplexExt.ofReal (2 : F) * ComplexExt.I) * vm := by
        rw [NonOrderedField.right_distrib, h2,
            NonOrderedField.right_distrib ComplexExt.one ComplexExt.one vm,
            p186i_c_one_mul, ← h2]
      _ = vm + (vm + (ComplexExt.ofReal (2 : F) * ComplexExt.I) * vm) :=
        NonOrderedField.add_assoc _ _ _
      _ = vm + ((ComplexExt.ofReal (2 : F) * ComplexExt.I) * vm + vm) := by
        rw [NonOrderedField.add_comm vm ((ComplexExt.ofReal (2 : F) * ComplexExt.I) * vm)]
      _ = (vm + (ComplexExt.ofReal (2 : F) * ComplexExt.I) * vm) + vm :=
        (NonOrderedField.add_assoc _ _ _).symm
  rw [h_expand, NonOrderedField.sub_def, p186i_nof_neg_add,
      NonOrderedField.add_add_add_comm,
      ← NonOrderedField.sub_def vm vout,
      NonOrderedField.add_assoc vm ((ComplexExt.ofReal (2 : F) * ComplexExt.I) * vm) (-vin),
      NonOrderedField.add_comm ((ComplexExt.ofReal (2 : F) * ComplexExt.I) * vm) (-vin),
      ← NonOrderedField.add_assoc vm (-vin) _,
      ← NonOrderedField.sub_def vm vin]

private theorem p186i_twin_high_rearrange {F : Type u} [OrderedField F]
    (vm vin vout : ComplexExt F) :
    (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * vm -
        ComplexExt.I * (vin + vout) =
      (ComplexExt.I * (vm - vin) + ComplexExt.ofReal (2 : F) * vm) +
        ComplexExt.I * (vm - vout) := by
  have h2 : ComplexExt.ofReal (2 : F) = ComplexExt.one + ComplexExt.one :=
    ComplexExt.ofReal_add 1 1
  have h_expand :
      (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * vm =
      (ComplexExt.I * vm + ComplexExt.ofReal (2 : F) * vm) + ComplexExt.I * vm := by
    calc (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * vm
      _ = ComplexExt.ofReal (2 : F) * vm +
            (ComplexExt.I * ComplexExt.ofReal (2 : F)) * vm := by
        rw [NonOrderedField.left_distrib, p186i_c_mul_one,
            NonOrderedField.right_distrib,
            NonOrderedField.mul_comm (ComplexExt.ofReal (2 : F)) ComplexExt.I]
      _ = ComplexExt.ofReal (2 : F) * vm +
            (ComplexExt.I * vm + ComplexExt.I * vm) := by
        rw [h2, NonOrderedField.left_distrib ComplexExt.I ComplexExt.one ComplexExt.one,
            p186i_c_mul_one, NonOrderedField.right_distrib ComplexExt.I ComplexExt.I vm, ← h2]
      _ = (ComplexExt.I * vm + ComplexExt.I * vm) + ComplexExt.ofReal (2 : F) * vm :=
        NonOrderedField.add_comm _ _
      _ = ComplexExt.I * vm + (ComplexExt.I * vm + ComplexExt.ofReal (2 : F) * vm) :=
        NonOrderedField.add_assoc _ _ _
      _ = ComplexExt.I * vm + (ComplexExt.ofReal (2 : F) * vm + ComplexExt.I * vm) := by
        rw [NonOrderedField.add_comm (ComplexExt.I * vm) (ComplexExt.ofReal (2 : F) * vm)]
      _ = (ComplexExt.I * vm + ComplexExt.ofReal (2 : F) * vm) + ComplexExt.I * vm :=
        (NonOrderedField.add_assoc _ _ _).symm
  rw [h_expand, NonOrderedField.left_distrib ComplexExt.I vin vout,
      NonOrderedField.sub_def, p186i_nof_neg_add,
      NonOrderedField.add_add_add_comm,
      ← NonOrderedField.sub_def (ComplexExt.I * vm) (ComplexExt.I * vout),
      ← p186i_nof_mul_sub ComplexExt.I vm vout,
      NonOrderedField.add_assoc (ComplexExt.I * vm) (ComplexExt.ofReal (2 : F) * vm)
        (-(ComplexExt.I * vin)),
      NonOrderedField.add_comm (ComplexExt.ofReal (2 : F) * vm) (-(ComplexExt.I * vin)),
      ← NonOrderedField.add_assoc (ComplexExt.I * vm) (-(ComplexExt.I * vin)) _,
      ← NonOrderedField.sub_def (ComplexExt.I * vm) (ComplexExt.I * vin),
      ← p186i_nof_mul_sub ComplexExt.I vm vin]

/-- **Theorem 186.42 (`m186_twin_t_single_sku_rc_notch_exact_zero_transmission_synthesis`)**:
    **Single-SKU Twin-T Passive RC Exact `0`-Transmission Notch Filter Synthesis (`3 × R_s + 3 × C_s`)**:
    Using ONLY a single resistor SKU `R_s > 0` (3 copies) and a single capacitor SKU `C_s > 0` (3 copies)
    at the natural stock frequency `ω0` satisfying `ω0 * R_s * C_s = 1`:
    1. **Single-SKU Parallel Stock Synthesis**:
       Two parallel `C_s` realize `2 * C_s`, two parallel `R_s` realize `R_s / 2`, and `ω0 = 1 / (R_s * C_s)`;
    2. **(a) Exact Nodal KCL Short-Circuit Transfer Currents & Anti-Phase Admittances**:
       Directly from nodal KCL of both T-branches at `V_out = 0`:
       `I_low = V_in / (ofReal (2 * R_s) * (one + I)) = Y21_low * V_in`,
       `I_high = Y21_high * V_in`, `Y21_high = -Y21_low`, and `I_high = -I_low`;
    3. **(b) Exact `0`-Transmission (`-∞ dB` Theoretical Null with Zero Trimming)**:
       `Y21_low + Y21_high = ComplexExt.zero` identically, AND for EVERY input phasor `V_in : ComplexExt F`,
       the full 2-branch open-circuit nodal KCL system (`I_out_low + I_out_high = ComplexExt.zero`)
       admits an exact internal solution and uniquely forces `V_out = ComplexExt.zero`! -/
theorem m186_twin_t_single_sku_rc_notch_exact_zero_transmission_synthesis
    {F : Type u} [OrderedField F]
    (R_s C_s ω0 : F)
    (hR : (0 : F) < R_s) (hC : (0 : F) < C_s) (hω0 : ω0 * R_s * C_s = 1) :
    (m186i_twinTLowShuntCap C_s = 2 * C_s ∧
      m186i_twinTHighShuntRes R_s = R_s / 2 ∧
      ω0 = 1 / (R_s * C_s)) ∧
    (∀ (V_in V_mid_low V_mid_high I_low I_high : ComplexExt F),
      m186i_twinTLowPassKCL R_s C_s ω0 V_in V_mid_low ComplexExt.zero I_low →
      m186i_twinTHighPassKCL R_s C_s ω0 V_in V_mid_high ComplexExt.zero I_high →
      I_low = V_in / (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I)) ∧
      I_low = m186i_twinTY21Low R_s * V_in ∧
      I_high = m186i_twinTY21High R_s * V_in ∧
      m186i_twinTY21High R_s = - m186i_twinTY21Low R_s ∧
      I_high = - I_low) ∧
    (m186i_twinTY21Low R_s + m186i_twinTY21High R_s = ComplexExt.zero ∧
      (∀ (V_in : ComplexExt F),
        ∃ (V_mid_low V_mid_high I_low I_high : ComplexExt F),
          m186i_twinTLowPassKCL R_s C_s ω0 V_in V_mid_low ComplexExt.zero I_low ∧
          m186i_twinTHighPassKCL R_s C_s ω0 V_in V_mid_high ComplexExt.zero I_high ∧
          I_low + I_high = ComplexExt.zero) ∧
      (∀ (V_in V_mid_low V_mid_high V_out I_out_low I_out_high : ComplexExt F),
        m186i_twinTLowPassKCL R_s C_s ω0 V_in V_mid_low V_out I_out_low →
        m186i_twinTHighPassKCL R_s C_s ω0 V_in V_mid_high V_out I_out_high →
        I_out_low + I_out_high = ComplexExt.zero →
        V_out = ComplexExt.zero)) := by
  have hR_ne : R_s ≠ 0 := ne_of_gt hR
  have hC_ne : C_s ≠ 0 := ne_of_gt hC
  have hRC_ne : R_s * C_s ≠ 0 := NonOrderedField.mul_ne_zero hR_ne hC_ne
  have h_double : ∀ x : F, x + x = 2 * x := by
    intro x
    show x + x = ((1 : F) + 1) * x
    rw [add_mul, one_mul]
  have h_cap_par : m186i_twinTLowShuntCap C_s = 2 * C_s := h_double C_s
  have h_res_par : m186i_twinTHighShuntRes R_s = R_s / 2 := by
    unfold m186i_twinTHighShuntRes
    rw [h_double R_s]
    exact p186i_nof_mul_div_mul_right R_s p186i_two_ne_zero hR_ne
  have h_omega0_eq : ω0 = 1 / (R_s * C_s) := by
    apply (NonOrderedField.eq_div_iff_mul_eq hRC_ne).mpr
    rw [mul_comm (R_s * C_s) ω0, ← mul_assoc ω0 R_s C_s]
    exact hω0
  have h_wCs_Rs : R_s * (ω0 * C_s) = 1 := by
    calc R_s * (ω0 * C_s)
      _ = (ω0 * R_s) * C_s := by
        rw [← mul_assoc R_s ω0 C_s, mul_comm R_s ω0]
      _ = 1 := hω0
  have h_w2Cs_Rs : R_s * (ω0 * (2 * C_s)) = 2 := by
    calc R_s * (ω0 * (2 * C_s))
      _ = R_s * (2 * (ω0 * C_s)) := by
        rw [← mul_assoc ω0 2 C_s, mul_comm ω0 2, mul_assoc 2 ω0 C_s]
      _ = 2 * (R_s * (ω0 * C_s)) := by
        rw [← mul_assoc R_s 2 (ω0 * C_s), mul_comm R_s 2, mul_assoc 2 R_s (ω0 * C_s)]
      _ = 2 := by rw [h_wCs_Rs, mul_one]
  have h_shuntG_Rs : R_s * (1 / (R_s / 2)) = 2 := by
    rw [p186i_nof_div_div_eq_mul_div 1 hR_ne p186i_two_ne_zero, one_mul]
    exact NonOrderedField.mul_div_cancel_left 2 hR_ne
  have hRsC_ne : (ComplexExt.ofReal R_s : ComplexExt F) ≠ ComplexExt.zero :=
    p186i_complex_ofReal_ne_zero hR_ne
  have h2C_ne : (ComplexExt.ofReal (2 : F) : ComplexExt F) ≠ ComplexExt.zero :=
    p186i_complex_ofReal_ne_zero p186i_two_ne_zero
  have h2Rs_ne : (ComplexExt.ofReal (2 * R_s) : ComplexExt F) ≠ ComplexExt.zero :=
    p186i_complex_ofReal_ne_zero (NonOrderedField.mul_ne_zero p186i_two_ne_zero hR_ne)
  have h1I_ne : (ComplexExt.one + ComplexExt.I : ComplexExt F) ≠ ComplexExt.zero :=
    p186i_complex_one_add_I_ne_zero
  have h2_1I_ne :
      (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I) : ComplexExt F) ≠
      ComplexExt.zero :=
    NonOrderedField.mul_ne_zero h2C_ne h1I_ne
  have hDen_ne :
      (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I) : ComplexExt F) ≠
      ComplexExt.zero :=
    NonOrderedField.mul_ne_zero h2Rs_ne h1I_ne
  have hRs_ICs :
      ComplexExt.ofReal R_s * (ComplexExt.I * ComplexExt.ofReal (ω0 * C_s)) =
      ComplexExt.I := by
    calc ComplexExt.ofReal R_s * (ComplexExt.I * ComplexExt.ofReal (ω0 * C_s))
      _ = (ComplexExt.ofReal R_s * ComplexExt.ofReal (ω0 * C_s)) * ComplexExt.I := by
        rw [NonOrderedField.mul_comm ComplexExt.I (ComplexExt.ofReal (ω0 * C_s)),
            NonOrderedField.mul_assoc]
      _ = ComplexExt.one * ComplexExt.I := by
        rw [← ComplexExt.ofReal_mul, h_wCs_Rs, p186i_c_ofReal_one]
      _ = ComplexExt.I := p186i_c_one_mul ComplexExt.I
  have hRs_I2Cs :
      ComplexExt.ofReal R_s * (ComplexExt.I * ComplexExt.ofReal (ω0 * (2 * C_s))) =
      ComplexExt.ofReal (2 : F) * ComplexExt.I := by
    calc ComplexExt.ofReal R_s * (ComplexExt.I * ComplexExt.ofReal (ω0 * (2 * C_s)))
      _ = (ComplexExt.ofReal R_s * ComplexExt.ofReal (ω0 * (2 * C_s))) * ComplexExt.I := by
        rw [NonOrderedField.mul_comm ComplexExt.I (ComplexExt.ofReal (ω0 * (2 * C_s))),
            NonOrderedField.mul_assoc]
      _ = ComplexExt.ofReal (2 : F) * ComplexExt.I := by
        rw [← ComplexExt.ofReal_mul, h_w2Cs_Rs]
  have h_low_rel : ∀ (V_in V_mid_low V_out I_out_low : ComplexExt F),
      m186i_twinTLowPassKCL R_s C_s ω0 V_in V_mid_low V_out I_out_low →
      (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I)) * I_out_low =
        (V_in + V_out) -
          (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * V_out := by
    intro V_in V_mid_low V_out I_out_low ⟨hkcl, hi⟩
    have hm1 :
        ComplexExt.ofReal R_s *
          ((V_mid_low - V_in) / ComplexExt.ofReal R_s +
            (ComplexExt.I * ComplexExt.ofReal (ω0 * (2 * C_s))) * V_mid_low +
            (V_mid_low - V_out) / ComplexExt.ofReal R_s) = ComplexExt.zero := by
      rw [hkcl, p186i_c_mul_zero]
    rw [NonOrderedField.left_distrib, NonOrderedField.left_distrib,
        NonOrderedField.mul_div_cancel_left (V_mid_low - V_in) hRsC_ne,
        NonOrderedField.mul_div_cancel_left (V_mid_low - V_out) hRsC_ne,
        ← NonOrderedField.mul_assoc (ComplexExt.ofReal R_s)
            (ComplexExt.I * ComplexExt.ofReal (ω0 * (2 * C_s))) V_mid_low,
        hRs_I2Cs] at hm1
    have h_vmid :
        (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * V_mid_low =
        V_in + V_out := by
      apply NonOrderedField.sub_eq_zero_iff.mp
      rw [p186i_twin_low_rearrange]
      exact hm1
    have hRsI : ComplexExt.ofReal R_s * I_out_low = V_mid_low - V_out := by
      rw [hi]
      exact NonOrderedField.mul_div_cancel_left (V_mid_low - V_out) hRsC_ne
    calc (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I)) * I_out_low
      _ = (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) *
            (ComplexExt.ofReal R_s * I_out_low) := by
        rw [ComplexExt.ofReal_mul,
            NonOrderedField.mul_assoc (ComplexExt.ofReal (2 : F))
              (ComplexExt.ofReal R_s) (ComplexExt.one + ComplexExt.I),
            NonOrderedField.mul_comm (ComplexExt.ofReal R_s) (ComplexExt.one + ComplexExt.I),
            ← NonOrderedField.mul_assoc (ComplexExt.ofReal (2 : F))
              (ComplexExt.one + ComplexExt.I) (ComplexExt.ofReal R_s),
            NonOrderedField.mul_assoc]
      _ = (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * (V_mid_low - V_out) := by
        rw [hRsI]
      _ = (V_in + V_out) -
            (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * V_out := by
        rw [p186i_nof_mul_sub, h_vmid]
  have h_high_rel : ∀ (V_in V_mid_high V_out I_out_high : ComplexExt F),
      m186i_twinTHighPassKCL R_s C_s ω0 V_in V_mid_high V_out I_out_high →
      (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I)) * I_out_high =
        (ComplexExt.I * ComplexExt.I) * (V_in + V_out) -
          (ComplexExt.I * (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I))) * V_out := by
    intro V_in V_mid_high V_out I_out_high ⟨hkcl, hi⟩
    have hm1 :
        ComplexExt.ofReal R_s *
          ((ComplexExt.I * ComplexExt.ofReal (ω0 * C_s)) * (V_mid_high - V_in) +
            ComplexExt.ofReal (1 / (R_s / 2)) * V_mid_high +
            (ComplexExt.I * ComplexExt.ofReal (ω0 * C_s)) * (V_mid_high - V_out)) =
        ComplexExt.zero := by
      rw [hkcl, p186i_c_mul_zero]
    rw [NonOrderedField.left_distrib, NonOrderedField.left_distrib,
        ← NonOrderedField.mul_assoc (ComplexExt.ofReal R_s)
            (ComplexExt.I * ComplexExt.ofReal (ω0 * C_s)) (V_mid_high - V_in),
        ← NonOrderedField.mul_assoc (ComplexExt.ofReal R_s)
            (ComplexExt.ofReal (1 / (R_s / 2))) V_mid_high,
        ← NonOrderedField.mul_assoc (ComplexExt.ofReal R_s)
            (ComplexExt.I * ComplexExt.ofReal (ω0 * C_s)) (V_mid_high - V_out),
        hRs_ICs,
        ← ComplexExt.ofReal_mul R_s (1 / (R_s / 2)),
        h_shuntG_Rs] at hm1
    have h_vmid :
        (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * V_mid_high =
        ComplexExt.I * (V_in + V_out) := by
      apply NonOrderedField.sub_eq_zero_iff.mp
      rw [p186i_twin_high_rearrange]
      exact hm1
    have hRsI : ComplexExt.ofReal R_s * I_out_high = ComplexExt.I * (V_mid_high - V_out) := by
      rw [hi, ← NonOrderedField.mul_assoc, hRs_ICs]
    calc (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I)) * I_out_high
      _ = (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) *
            (ComplexExt.ofReal R_s * I_out_high) := by
        rw [ComplexExt.ofReal_mul,
            NonOrderedField.mul_assoc (ComplexExt.ofReal (2 : F))
              (ComplexExt.ofReal R_s) (ComplexExt.one + ComplexExt.I),
            NonOrderedField.mul_comm (ComplexExt.ofReal R_s) (ComplexExt.one + ComplexExt.I),
            ← NonOrderedField.mul_assoc (ComplexExt.ofReal (2 : F))
              (ComplexExt.one + ComplexExt.I) (ComplexExt.ofReal R_s),
            NonOrderedField.mul_assoc]
      _ = ComplexExt.I *
            ((ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) * (V_mid_high - V_out)) := by
        rw [hRsI,
            ← NonOrderedField.mul_assoc,
            NonOrderedField.mul_comm (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I))
              ComplexExt.I,
            NonOrderedField.mul_assoc]
      _ = (ComplexExt.I * ComplexExt.I) * (V_in + V_out) -
            (ComplexExt.I * (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I))) * V_out := by
        rw [p186i_nof_mul_sub, h_vmid, p186i_nof_mul_sub,
            ← NonOrderedField.mul_assoc ComplexExt.I ComplexExt.I (V_in + V_out),
            ← NonOrderedField.mul_assoc ComplexExt.I
              (ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)) V_out]
  have hY_neg : m186i_twinTY21High R_s = - m186i_twinTY21Low R_s := by
    unfold m186i_twinTY21High m186i_twinTY21Low
    rw [p186i_complex_I_sq]
    exact p186i_nof_neg_div ComplexExt.one _
  have hY_sum : m186i_twinTY21Low R_s + m186i_twinTY21High R_s = ComplexExt.zero := by
    rw [hY_neg]
    exact p186i_c_add_neg_cancel _
  refine ⟨⟨h_cap_par, h_res_par, h_omega0_eq⟩, ?_, ⟨hY_sum, ?_, ?_⟩⟩
  · intro V_in V_mid_low V_mid_high I_low I_high hLow hHigh
    have hL := h_low_rel V_in V_mid_low ComplexExt.zero I_low hLow
    rw [p186i_c_mul_zero, p186i_c_sub_zero, p186i_c_add_zero] at hL
    have hH := h_high_rel V_in V_mid_high ComplexExt.zero I_high hHigh
    rw [p186i_c_mul_zero, p186i_c_sub_zero, p186i_c_add_zero] at hH
    have hI_low :
        I_low = V_in / (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I)) :=
      (NonOrderedField.eq_div_iff_mul_eq hDen_ne).mpr hL
    have hI_low_Y : I_low = m186i_twinTY21Low R_s * V_in := by
      unfold m186i_twinTY21Low
      rw [p186i_nof_div_mul_eq_mul_div, p186i_c_one_mul]
      exact hI_low
    have hI_high_Y : I_high = m186i_twinTY21High R_s * V_in := by
      unfold m186i_twinTY21High
      rw [p186i_nof_div_mul_eq_mul_div]
      exact (NonOrderedField.eq_div_iff_mul_eq hDen_ne).mpr hH
    have hI_high_neg : I_high = - I_low := by
      rw [hI_high_Y, hY_neg, p186i_nof_neg_mul, ← hI_low_Y]
    exact ⟨hI_low, hI_low_Y, hI_high_Y, hY_neg, hI_high_neg⟩
  · intro V_in
    let D2 := ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)
    let V_mid_low := V_in / D2
    let V_mid_high := (ComplexExt.I * V_in) / D2
    let I_low := (V_mid_low - ComplexExt.zero) / ComplexExt.ofReal R_s
    let I_high := (ComplexExt.I * ComplexExt.ofReal (ω0 * C_s)) * (V_mid_high - ComplexExt.zero)
    have hVm_low : D2 * V_mid_low = V_in :=
      NonOrderedField.mul_div_cancel_left V_in h2_1I_ne
    have hVm_high : D2 * V_mid_high = ComplexExt.I * V_in :=
      NonOrderedField.mul_div_cancel_left (ComplexExt.I * V_in) h2_1I_ne
    have hKCL_low : m186i_twinTLowPassKCL R_s C_s ω0 V_in V_mid_low ComplexExt.zero I_low := by
      refine ⟨?_, rfl⟩
      apply NonOrderedField.eq_of_mul_left_cancel hRsC_ne
      rw [p186i_c_mul_zero, NonOrderedField.left_distrib, NonOrderedField.left_distrib,
          NonOrderedField.mul_div_cancel_left _ hRsC_ne,
          NonOrderedField.mul_div_cancel_left _ hRsC_ne,
          ← NonOrderedField.mul_assoc (ComplexExt.ofReal R_s)
              (ComplexExt.I * ComplexExt.ofReal (ω0 * (2 * C_s))) V_mid_low,
          hRs_I2Cs,
          ← p186i_twin_low_rearrange V_mid_low V_in ComplexExt.zero,
          p186i_c_add_zero]
      show D2 * V_mid_low - V_in = ComplexExt.zero
      rw [hVm_low, p186i_c_sub_self]
    have hKCL_high : m186i_twinTHighPassKCL R_s C_s ω0 V_in V_mid_high ComplexExt.zero I_high := by
      refine ⟨?_, rfl⟩
      apply NonOrderedField.eq_of_mul_left_cancel hRsC_ne
      rw [p186i_c_mul_zero, NonOrderedField.left_distrib, NonOrderedField.left_distrib,
          ← NonOrderedField.mul_assoc (ComplexExt.ofReal R_s)
              (ComplexExt.I * ComplexExt.ofReal (ω0 * C_s)) (V_mid_high - V_in),
          ← NonOrderedField.mul_assoc (ComplexExt.ofReal R_s)
              (ComplexExt.ofReal (1 / (R_s / 2))) V_mid_high,
          ← NonOrderedField.mul_assoc (ComplexExt.ofReal R_s)
              (ComplexExt.I * ComplexExt.ofReal (ω0 * C_s)) (V_mid_high - ComplexExt.zero),
          hRs_ICs,
          ← ComplexExt.ofReal_mul R_s (1 / (R_s / 2)),
          h_shuntG_Rs,
          ← p186i_twin_high_rearrange V_mid_high V_in ComplexExt.zero,
          p186i_c_add_zero]
      show D2 * V_mid_high - ComplexExt.I * V_in = ComplexExt.zero
      rw [hVm_high, p186i_c_sub_self]
    have hL_sc := h_low_rel V_in V_mid_low ComplexExt.zero I_low hKCL_low
    have hH_sc := h_high_rel V_in V_mid_high ComplexExt.zero I_high hKCL_high
    rw [p186i_c_mul_zero, p186i_c_sub_zero, p186i_c_add_zero] at hL_sc hH_sc
    have hSum0 : I_low + I_high = ComplexExt.zero := by
      apply NonOrderedField.eq_of_mul_left_cancel hDen_ne
      rw [p186i_c_mul_zero, NonOrderedField.left_distrib, hL_sc, hH_sc,
          p186i_complex_I_sq, p186i_nof_neg_mul, p186i_c_one_mul, p186i_c_add_neg_cancel]
    exact ⟨V_mid_low, V_mid_high, I_low, I_high, hKCL_low, hKCL_high, hSum0⟩
  · intro V_in V_mid_low V_mid_high V_out I_out_low I_out_high hLow hHigh hSum
    have hL := h_low_rel V_in V_mid_low V_out I_out_low hLow
    have hH := h_high_rel V_in V_mid_high V_out I_out_high hHigh
    let A := ComplexExt.ofReal (2 : F) * (ComplexExt.one + ComplexExt.I)
    have hA_ne : A ≠ ComplexExt.zero := h2_1I_ne
    have hComb : ComplexExt.zero = -(((ComplexExt.one + ComplexExt.I) * A) * V_out) := by
      calc ComplexExt.zero
        _ = (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I)) * ComplexExt.zero :=
          (p186i_c_mul_zero _).symm
        _ = (ComplexExt.ofReal (2 * R_s) * (ComplexExt.one + ComplexExt.I)) *
              (I_out_low + I_out_high) := by rw [← hSum]
        _ = ((V_in + V_out) - A * V_out) +
              ((ComplexExt.I * ComplexExt.I) * (V_in + V_out) - (ComplexExt.I * A) * V_out) := by
          rw [NonOrderedField.left_distrib, hL, hH]
        _ = ((V_in + V_out) + (-(V_in + V_out))) +
              ((-(A * V_out)) + (-((ComplexExt.I * A) * V_out))) := by
          rw [p186i_complex_I_sq, p186i_nof_neg_mul, p186i_c_one_mul,
              NonOrderedField.sub_def, NonOrderedField.sub_def]
          exact NonOrderedField.add_add_add_comm _ _ _ _
        _ = -(A * V_out + (ComplexExt.I * A) * V_out) := by
          rw [p186i_c_add_neg_cancel, p186i_c_zero_add, ← p186i_nof_neg_add]
        _ = -(((ComplexExt.one + ComplexExt.I) * A) * V_out) := by
          rw [NonOrderedField.right_distrib ComplexExt.one ComplexExt.I A,
              p186i_c_one_mul, NonOrderedField.right_distrib]
    have hProd0 : ((ComplexExt.one + ComplexExt.I) * A) * V_out = ComplexExt.zero := by
      calc ((ComplexExt.one + ComplexExt.I) * A) * V_out
        _ = -(-(((ComplexExt.one + ComplexExt.I) * A) * V_out)) := (p186i_nof_neg_neg _).symm
        _ = -ComplexExt.zero := by rw [← hComb]
        _ = ComplexExt.zero := p186i_c_neg_zero
    have hCoeff_ne : (ComplexExt.one + ComplexExt.I) * A ≠ ComplexExt.zero :=
      NonOrderedField.mul_ne_zero h1I_ne hA_ne
    apply NonOrderedField.eq_of_mul_left_cancel hCoeff_ne
    rw [hProd0, p186i_c_mul_zero]


/-! ### Theorem 186.43: Three-Op-Amp Instrumentation Bridge CMRR Tolerance Invariance -/

/-- Exact nodal KCL of the 2-op-amp symmetric differential input instrumentation stage
    (generalized to feedback resistors `R_f1`, `R_f2` and shared gain resistor `R_g'`):
    virtual shorts place the two inverting inputs at `V_p` and `V_n`, so current `(V_p - V_n) / R_g'`
    flows from `R_f1` through `R_g'` into `R_f2`. -/
def m186i_instAmpInputStageKCL {F : Type u} [OrderedField F]
    (R_f1 R_f2 R_g' V_p V_n V_out1 V_out2 : F) : Prop :=
  ((V_out1 - V_p) / R_f1 = (V_p - V_n) / R_g') ∧
  ((V_out2 - V_n) / R_f2 = (V_n - V_p) / R_g')

/-- Exact nodal KCL of the Stage-2 matched unit-stock `R_u` difference subtractor
    (built from 4 identical copies of a single resistor SKU `R_u`, with virtual-short node `V_sub`):
    non-inverting `R_u : R_u` divider from `V_out1` to ground + inverting `R_u : R_u` summer from
    `V_out2` to `V_diff`. -/
def m186i_instAmpUnitSubtractorKCL {F : Type u} [OrderedField F]
    (R_u V_out1 V_out2 V_sub V_diff : F) : Prop :=
  ((V_sub - V_out1) / R_u + V_sub / R_u = 0) ∧
  ((V_sub - V_out2) / R_u + (V_sub - V_diff) / R_u = 0)

private theorem p186i_inst_rail_solve {F : Type u} [OrderedField F]
    {R_fi R_g' : F} (hRf : R_fi ≠ 0) (V_a V_b V_outi : F)
    (hkcl : (V_outi - V_a) / R_fi = (V_a - V_b) / R_g') :
    V_outi = (1 + R_fi / R_g') * V_a - (R_fi / R_g') * V_b := by
  have hm : V_outi - V_a = (R_fi / R_g') * (V_a - V_b) := by
    calc V_outi - V_a
      _ = R_fi * ((V_outi - V_a) / R_fi) :=
        (NonOrderedField.mul_div_cancel_left (V_outi - V_a) hRf).symm
      _ = R_fi * ((V_a - V_b) / R_g') := by rw [hkcl]
      _ = (R_fi * (V_a - V_b)) / R_g' := p186i_nof_mul_div_assoc R_fi (V_a - V_b) R_g'
      _ = (R_fi / R_g') * (V_a - V_b) :=
        (p186i_nof_div_mul_eq_mul_div R_fi (V_a - V_b) R_g').symm
  have h_add : (V_outi - V_a) + V_a = V_outi := by
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  calc V_outi
    _ = (V_outi - V_a) + V_a := h_add.symm
    _ = (R_fi / R_g') * (V_a - V_b) + V_a := by rw [hm]
    _ = (1 * V_a + (R_fi / R_g') * V_a) - (R_fi / R_g') * V_b := by
      rw [mul_sub, one_mul, sub_eq_add_neg, add_comm _ V_a, ← add_assoc, ← sub_eq_add_neg]
    _ = (1 + R_fi / R_g') * V_a - (R_fi / R_g') * V_b := by
      rw [← add_mul]

private theorem p186i_inst_subtractor_solve {F : Type u} [OrderedField F]
    {R_u : F} (hRu : R_u ≠ 0) (V_out1 V_out2 V_sub V_diff : F)
    (hsub : m186i_instAmpUnitSubtractorKCL R_u V_out1 V_out2 V_sub V_diff) :
    V_diff = V_out1 - V_out2 := by
  have h1 : (V_sub - V_out1) + V_sub = 0 := by
    calc (V_sub - V_out1) + V_sub
      _ = R_u * ((V_sub - V_out1) / R_u) + R_u * (V_sub / R_u) := by
        rw [NonOrderedField.mul_div_cancel_left _ hRu,
            NonOrderedField.mul_div_cancel_left _ hRu]
      _ = R_u * ((V_sub - V_out1) / R_u + V_sub / R_u) := (mul_add _ _ _).symm
      _ = R_u * 0 := by rw [hsub.1]
      _ = 0 := mul_zero R_u
  have h2 : (V_sub - V_out2) + (V_sub - V_diff) = 0 := by
    calc (V_sub - V_out2) + (V_sub - V_diff)
      _ = R_u * ((V_sub - V_out2) / R_u) + R_u * ((V_sub - V_diff) / R_u) := by
        rw [NonOrderedField.mul_div_cancel_left _ hRu,
            NonOrderedField.mul_div_cancel_left _ hRu]
      _ = R_u * ((V_sub - V_out2) / R_u + (V_sub - V_diff) / R_u) := (mul_add _ _ _).symm
      _ = R_u * 0 := by rw [hsub.2]
      _ = 0 := mul_zero R_u
  have h2V_1 : (V_sub + V_sub) - V_out1 = 0 := by
    calc (V_sub + V_sub) - V_out1
      _ = (V_sub - V_out1) + V_sub := by
        rw [sub_eq_add_neg, add_assoc V_sub V_sub (-V_out1),
            add_comm V_sub (-V_out1), ← add_assoc, ← sub_eq_add_neg]
      _ = 0 := h1
  have h2V_2 : (V_sub + V_sub) - (V_out2 + V_diff) = 0 := by
    calc (V_sub + V_sub) - (V_out2 + V_diff)
      _ = (V_sub - V_out2) + (V_sub - V_diff) := (sub_add_sub_comm V_sub V_out2 V_sub V_diff).symm
      _ = 0 := h2
  have heq1 : V_sub + V_sub = V_out1 := NonOrderedField.sub_eq_zero_iff.mp h2V_1
  have heq2 : V_sub + V_sub = V_out2 + V_diff := NonOrderedField.sub_eq_zero_iff.mp h2V_2
  have hsum : V_out2 + V_diff = V_out1 := heq2.symm.trans heq1
  apply add_left_cancel (a := V_out2)
  rw [hsum, sub_eq_add_neg, add_comm V_out1 (-V_out2),
      ← add_assoc V_out2 (-V_out2) V_out1, add_neg_cancel, zero_add]

/-- **Theorem 186.43 (`m186_three_opamp_instrumentation_bridge_cmrr_invariance_to_gain_resistor_tolerance`)**:
    **Three-Op-Amp Instrumentation Bridge Gain-From-One-Resistor & Complete CMRR Invariance to Input Tolerances**:
    From exact nodal KCL of the 2-op-amp differential input instrumentation stage (`R_f > 0`, `R_g > 0`)
    followed by the 4-resistor single-SKU (`R_u > 0`) difference subtractor:
    1. **Exact Nodal Rail & Differential Gain Synthesis**:
       `(1 : F) < 1 + (2 * R_f) / R_g`, and nodal KCL implies
       `V_out1 = (1 + R_f / R_g) * V_p - (R_f / R_g) * V_n`,
       `V_out2 = (1 + R_f / R_g) * V_n - (R_f / R_g) * V_p`,
       `V_diff = V_out1 - V_out2`, and
       **(a)** `V_diff = (1 + (2 * R_f) / R_g) * (V_p - V_n)`;
    2. **(b) Exact Common-Mode Rejection (`V_p = V_n = V_cm`) Under Arbitrary `R_g + δ_g` Error AND `R_f1 ≠ R_f2` Mismatch**:
       For EVERY common-mode voltage `V_cm : F`, arbitrary gain-resistor tolerance perturbation `δ_g : F`,
       and arbitrary mismatched input feedback resistors `R_f1, R_f2 : F`, BOTH input rails pass `V_cm`
       at exact unity gain (`(1 + R_fi / (R_g + δ_g)) * V_cm - (R_fi / (R_g + δ_g)) * V_cm = V_cm`),
       and nodal KCL forces `V_out1 = V_cm`, `V_out2 = V_cm`, `V_out1 - V_out2 = 0`, and `V_diff = 0`
       identically — proving input-stage resistor tolerances have ZERO effect on CMRR! -/
theorem m186_three_opamp_instrumentation_bridge_cmrr_invariance_to_gain_resistor_tolerance
    {F : Type u} [OrderedField F]
    (R_f R_g R_u : F)
    (hRf : (0 : F) < R_f) (hRg : (0 : F) < R_g) (hRu : (0 : F) < R_u) :
    ((1 : F) < 1 + (2 * R_f) / R_g ∧
      ∀ (V_p V_n V_out1 V_out2 V_sub V_diff : F),
        m186i_instAmpInputStageKCL R_f R_f R_g V_p V_n V_out1 V_out2 →
        m186i_instAmpUnitSubtractorKCL R_u V_out1 V_out2 V_sub V_diff →
        V_out1 = (1 + R_f / R_g) * V_p - (R_f / R_g) * V_n ∧
        V_out2 = (1 + R_f / R_g) * V_n - (R_f / R_g) * V_p ∧
        V_diff = V_out1 - V_out2 ∧
        V_diff = (1 + (2 * R_f) / R_g) * (V_p - V_n)) ∧
    (∀ (V_cm δ_g R_f1 R_f2 : F),
      ((1 + R_f1 / (R_g + δ_g)) * V_cm - (R_f1 / (R_g + δ_g)) * V_cm = V_cm ∧
        (1 + R_f2 / (R_g + δ_g)) * V_cm - (R_f2 / (R_g + δ_g)) * V_cm = V_cm) ∧
      (R_f1 ≠ 0 → R_f2 ≠ 0 →
        ∀ (V_out1 V_out2 V_sub V_diff : F),
          m186i_instAmpInputStageKCL R_f1 R_f2 (R_g + δ_g) V_cm V_cm V_out1 V_out2 →
          m186i_instAmpUnitSubtractorKCL R_u V_out1 V_out2 V_sub V_diff →
          V_out1 = V_cm ∧ V_out2 = V_cm ∧ V_out1 - V_out2 = 0 ∧ V_diff = 0)) := by
  have hRf_ne : R_f ≠ 0 := ne_of_gt hRf
  have hRu_ne : R_u ≠ 0 := ne_of_gt hRu
  have h_gain_gt1 : (1 : F) < 1 + (2 * R_f) / R_g := by
    have hpos : (0 : F) < (2 * R_f) / R_g :=
      p186i_div_pos (OrderedField.mul_pos p186i_two_pos hRf) hRg
    have hadd := OrderedField.add_lt_add_left hpos 1
    rw [add_zero] at hadd
    exact hadd
  have h_cm_id : ∀ (α V_cm : F), (1 + α) * V_cm - α * V_cm = V_cm := by
    intro α V_cm
    rw [add_mul, one_mul, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
  refine ⟨⟨h_gain_gt1, ?_⟩, ?_⟩
  · intro V_p V_n V_out1 V_out2 V_sub V_diff hIn hSub
    have hv1 := p186i_inst_rail_solve hRf_ne V_p V_n V_out1 hIn.1
    have hv2 := p186i_inst_rail_solve hRf_ne V_n V_p V_out2 hIn.2
    have hvd := p186i_inst_subtractor_solve hRu_ne V_out1 V_out2 V_sub V_diff hSub
    have h_2Rf : R_f / R_g + R_f / R_g = (2 * R_f) / R_g := by
      rw [← p186i_nof_add_div]
      show (R_f + R_f) / R_g = (((1 : F) + 1) * R_f) / R_g
      rw [add_mul, one_mul]
    have h_gain : V_diff = (1 + (2 * R_f) / R_g) * (V_p - V_n) := by
      rw [hvd, hv1, hv2]
      let g := R_f / R_g
      calc ((1 + g) * V_p - g * V_n) - ((1 + g) * V_n - g * V_p)
        _ = ((1 + g) * V_p + g * V_p) - ((1 + g) * V_n + g * V_n) := by
          rw [sub_eq_add_neg ((1 + g) * V_p) (g * V_n),
              sub_eq_add_neg ((1 + g) * V_n) (g * V_p),
              sub_eq_add_neg, neg_add, neg_neg,
              add_comm (-((1 + g) * V_n)) (g * V_p),
              add_add_add_comm,
              add_comm (-(g * V_n)) (-((1 + g) * V_n)),
              ← neg_add, ← sub_eq_add_neg]
        _ = ((1 + (g + g)) * V_p) - ((1 + (g + g)) * V_n) := by
          rw [← add_mul (1 + g) g V_p, ← add_mul (1 + g) g V_n, add_assoc 1 g g]
        _ = (1 + (2 * R_f) / R_g) * (V_p - V_n) := by
          rw [h_2Rf, ← mul_sub]
    exact ⟨hv1, hv2, hvd, h_gain⟩
  · intro V_cm δ_g R_f1 R_f2
    refine ⟨⟨h_cm_id (R_f1 / (R_g + δ_g)) V_cm, h_cm_id (R_f2 / (R_g + δ_g)) V_cm⟩, ?_⟩
    intro hRf1_ne hRf2_ne V_out1 V_out2 V_sub V_diff hIn hSub
    have hv1 : V_out1 = V_cm := by
      rw [p186i_inst_rail_solve hRf1_ne V_cm V_cm V_out1 hIn.1]
      exact h_cm_id (R_f1 / (R_g + δ_g)) V_cm
    have hv2 : V_out2 = V_cm := by
      rw [p186i_inst_rail_solve hRf2_ne V_cm V_cm V_out2 hIn.2]
      exact h_cm_id (R_f2 / (R_g + δ_g)) V_cm
    have hvd := p186i_inst_subtractor_solve hRu_ne V_out1 V_out2 V_sub V_diff hSub
    have hdiff0 : V_out1 - V_out2 = 0 := by
      rw [hv1, hv2, sub_self]
    rw [hdiff0] at hvd
    exact ⟨hv1, hv2, hdiff0, hvd⟩


/-! ### Theorem 186.44: Equal-Component Single-SKU Sallen–Key One-Shot Synthesis -/

/-- Non-inverting stock resistor-ratio gain `K_gain = 1 + R_b / R_a` of a Sallen–Key stage. -/
def m186i_sallenKeyGain {F : Type u} [OrderedField F] (R_a R_b : F) : F :=
  1 + R_b / R_a

/-- Natural cutoff angular frequency `ω0 = 1 / (R_s * C_s)` of an equal-component
    single-SKU (`R_1 = R_2 = R_s`, `C_1 = C_2 = C_s`) Sallen–Key filter. -/
def m186i_sallenKeyOmega0 {F : Type u} [OrderedField F] (R_s C_s : F) : F :=
  1 / (R_s * C_s)

/-- Quality factor `Q = 1 / (3 - K_gain)` of an equal-component Sallen–Key filter. -/
def m186i_sallenKeyQ {F : Type u} [OrderedField F] (K_gain : F) : F :=
  1 / (3 - K_gain)

/-- Scalar Laplace denominator polynomial `D(s) = (τ * s)² + (3 - K_gain) * (τ * s) + 1`. -/
def m186i_sallenKeyDenom {F : Type u} [OrderedField F] (τ K_gain s : F) : F :=
  sq (τ * s) + (3 - K_gain) * (τ * s) + 1

/-- Complex Laplace denominator polynomial `D_ℂ(s) = (τ * s)² + (3 - K_gain) * (τ * s) + 1`
    over `ComplexExt F`. -/
def m186i_sallenKeyComplexDenom {F : Type u} [OrderedField F]
    (τ K_gain : F) (s : ComplexExt F) : ComplexExt F :=
  NonOrderedField.sq (ComplexExt.ofReal τ * s) +
    ComplexExt.ofReal (3 - K_gain) * (ComplexExt.ofReal τ * s) +
    ComplexExt.one

/-- Exact 3-node Laplace-domain nodal KCL of the equal-component (`R_1 = R_2 = R_s`, `C_1 = C_2 = C_s`)
    Sallen–Key second-order low-pass filter with non-inverting stock gain divider `R_a, R_b`:
    - Node 1 KCL: `(V_1 - V_in) / R_s + (V_1 - V_2) / R_s + (C_s * s) * (V_1 - V_out) = 0`,
    - Node 2 KCL: `(V_2 - V_1) / R_s + (C_s * s) * V_2 = 0`,
    - Non-inverting gain divider KCL at `V_minus = V_2`: `R_b * V_2 + R_a * (V_2 - V_out) = 0`. -/
def m186i_sallenKeyNodalKCL {F : Type u} [OrderedField F]
    (R_s C_s R_a R_b s V_in V_1 V_2 V_out : F) : Prop :=
  ((V_1 - V_in) / R_s + (V_1 - V_2) / R_s + (C_s * s) * (V_1 - V_out) = 0) ∧
  ((V_2 - V_1) / R_s + (C_s * s) * V_2 = 0) ∧
  (R_b * V_2 + R_a * (V_2 - V_out) = 0)

private theorem p186i_sk_poly_id {F : Type u} [OrderedField F]
    (x K_gain V_2 V_in : F) :
    ((x * x + (3 - K_gain) * x + 1) * V_2) - V_in =
      (((1 + x) * V_2 - V_in) + x * V_2) + x * (((1 - K_gain) + x) * V_2) := by
  have h_scalar :
      x * x + (3 - K_gain) * x + 1 = ((1 + x) + x) + (x * (1 - K_gain) + x * x) := by
    have h3 : (3 - K_gain) * x = (x + x) + x * (1 - K_gain) := by
      show (((1 : F) + 1 + 1) - K_gain) * x = (x + x) + x * (1 - K_gain)
      rw [sub_eq_add_neg ((1 : F) + 1 + 1) K_gain,
          add_assoc ((1 : F) + 1) 1 (-K_gain),
          ← sub_eq_add_neg 1 K_gain,
          add_mul ((1 : F) + 1) (1 - K_gain) x,
          add_mul 1 1 x, one_mul, mul_comm (1 - K_gain) x]
    rw [h3,
        add_comm (x * x) ((x + x) + x * (1 - K_gain)),
        add_assoc ((x + x) + x * (1 - K_gain)) (x * x) 1,
        add_assoc (x + x) (x * (1 - K_gain)) (x * x + 1),
        ← add_assoc (x * (1 - K_gain)) (x * x) 1,
        add_comm (x * (1 - K_gain) + x * x) 1,
        ← add_assoc (x + x) 1 (x * (1 - K_gain) + x * x),
        add_comm (x + x) 1,
        add_assoc 1 x x]
  calc ((x * x + (3 - K_gain) * x + 1) * V_2) - V_in
    _ = ((((1 + x) + x) + (x * (1 - K_gain) + x * x)) * V_2) - V_in := by
      rw [h_scalar]
    _ = (((1 + x) * V_2 + x * V_2) - V_in) + (x * ((1 - K_gain) + x)) * V_2 := by
      rw [add_mul ((1 + x) + x) (x * (1 - K_gain) + x * x) V_2,
          add_mul (1 + x) x V_2,
          ← mul_add x (1 - K_gain) x,
          sub_eq_add_neg (((1 + x) * V_2 + x * V_2) + (x * ((1 - K_gain) + x)) * V_2) V_in,
          sub_eq_add_neg ((1 + x) * V_2 + x * V_2) V_in,
          add_assoc ((1 + x) * V_2 + x * V_2) ((x * ((1 - K_gain) + x)) * V_2) (-V_in),
          add_comm ((x * ((1 - K_gain) + x)) * V_2) (-V_in),
          ← add_assoc ((1 + x) * V_2 + x * V_2) (-V_in) _]
    _ = (((1 + x) * V_2 - V_in) + x * V_2) + x * (((1 - K_gain) + x) * V_2) := by
      rw [sub_eq_add_neg ((1 + x) * V_2 + x * V_2) V_in,
          add_assoc ((1 + x) * V_2) (x * V_2) (-V_in),
          add_comm (x * V_2) (-V_in),
          ← add_assoc ((1 + x) * V_2) (-V_in) (x * V_2),
          ← sub_eq_add_neg ((1 + x) * V_2) V_in,
          mul_assoc x ((1 - K_gain) + x) V_2]

/-- **Theorem 186.44 (`m186_equal_component_sallen_key_single_sku_butterworth_oneshot_synthesis`)**:
    **Equal-Component (`R_1 = R_2 = R_s`, `C_1 = C_2 = C_s`) Single-SKU Sallen–Key One-Shot `(ω0, Q)` Synthesis**:
    For single resistor SKU `R_s > 0`, single capacitor SKU `C_s > 0` (`τ = R_s * C_s > 0`), and
    non-inverting stock divider `R_a > 0`, `R_b : F` (`K_gain = 1 + R_b / R_a`):
    1. **(a) Exact Nodal KCL Characteristic Polynomial & 100% Orthogonal Parameter Decoupling**:
       Nodal KCL derives `V_out = K_gain * V_2`, `(sq (τ * s) + (3 - K_gain) * (τ * s) + 1) * V_2 = V_in`,
       and `(sq (τ * s) + (3 - K_gain) * (τ * s) + 1) * V_out = K_gain * V_in`;
       cutoff `ω0 = 1 / (R_s * C_s)` (`τ * ω0 = 1`) is completely independent of `K_gain`, while
       `Q = 1 / (3 - K_gain)` is completely independent of `(R_s, C_s)`, matching canonical normalized
       form `sq (s / ω0) + (1 / Q) * (s / ω0) + 1`;
    2. **(b) Unit-Stock `1 : 2` Ratio (`K_gain = 3 / 2 → Q = 2 / 3`), Strict Hurwitz Left-Half-Plane Stability (`K_gain < 3`), and Exact Complex Cutoff Magnitude Squared**:
       - Unit stock resistors `R_b = R_u`, `R_a = 2 * R_u` (`R_u > 0`) realize `R_b / R_a = 1 / 2`,
         yielding `K_gain = 3 / 2` and `Q = 2 / 3`;
       - `R_b < 2 * R_a ↔ K_gain < 3 ↔ 0 < 3 - K_gain`, strictly guaranteeing `0 < Q` AND zero poles
         throughout the entire closed complex right half-plane (`∀ s : ComplexExt F, 0 ≤ s.re → D_ℂ(s) ≠ 0`);
       - At `s = i * ω0` over `ComplexExt F`, `D_ℂ(i * ω0) = ofReal (3 - K_gain) * I`, and whenever
         `K_gain ≠ 3`, `ComplexExt.normSq (one / D_ℂ(i * ω0)) = 1 / sq (3 - K_gain) = sq Q`! -/
theorem m186_equal_component_sallen_key_single_sku_butterworth_oneshot_synthesis
    {F : Type u} [OrderedField F]
    (R_s C_s R_a R_b : F)
    (hRs : (0 : F) < R_s) (hCs : (0 : F) < C_s) (hRa : (0 : F) < R_a) :
    let τ := R_s * C_s
    let K_gain := m186i_sallenKeyGain R_a R_b
    let ω0 := m186i_sallenKeyOmega0 R_s C_s
    let Q := m186i_sallenKeyQ K_gain
    ((0 : F) < τ ∧ τ * ω0 = 1) ∧
    ((∀ (s V_in V_1 V_2 V_out : F),
        m186i_sallenKeyNodalKCL R_s C_s R_a R_b s V_in V_1 V_2 V_out →
        V_out = K_gain * V_2 ∧
        m186i_sallenKeyDenom τ K_gain s * V_2 = V_in ∧
        m186i_sallenKeyDenom τ K_gain s * V_out = K_gain * V_in) ∧
      (K_gain ≠ 3 → ∀ s : F,
        m186i_sallenKeyDenom τ K_gain s = sq (s / ω0) + (1 / Q) * (s / ω0) + 1)) ∧
    (((∀ R_u : F, (0 : F) < R_u → R_u / (2 * R_u) = (1 : F) / 2) ∧
      (R_b / R_a = (1 : F) / 2 → K_gain = (3 : F) / 2 ∧ Q = (2 : F) / 3)) ∧
      ((R_b < 2 * R_a ↔ K_gain < 3) ∧
        (K_gain < 3 ↔ (0 : F) < 3 - K_gain) ∧
        (K_gain < 3 →
          (0 : F) < Q ∧
          ∀ s : ComplexExt F, (0 : F) ≤ s.re →
            m186i_sallenKeyComplexDenom τ K_gain s ≠ ComplexExt.zero)) ∧
      (m186i_sallenKeyComplexDenom τ K_gain (ComplexExt.I * ComplexExt.ofReal ω0) =
        ComplexExt.ofReal (3 - K_gain) * ComplexExt.I ∧
        (K_gain ≠ 3 →
          ComplexExt.normSq
            (ComplexExt.one /
              m186i_sallenKeyComplexDenom τ K_gain (ComplexExt.I * ComplexExt.ofReal ω0)) =
            1 / sq (3 - K_gain) ∧
          (1 : F) / sq (3 - K_gain) = sq Q))) := by
  intro τ K_gain ω0 Q
  have hRs_ne : R_s ≠ 0 := ne_of_gt hRs
  have hRa_ne : R_a ≠ 0 := ne_of_gt hRa
  have hτ_pos : (0 : F) < τ := OrderedField.mul_pos hRs hCs
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
  have hτω0 : τ * ω0 = 1 := by
    show τ * (1 / τ) = 1
    exact NonOrderedField.mul_div_cancel_left 1 hτ_ne
  have hω0_pos : (0 : F) < ω0 := p186i_div_pos OrderedField.zero_lt_one hτ_pos
  have hω0_ne : ω0 ≠ 0 := ne_of_gt hω0_pos
  refine ⟨⟨hτ_pos, hτω0⟩, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro s V_in V_1 V_2 V_out ⟨hkcl1, hkcl2, hkcl_amp⟩
    have hv_out : V_out = K_gain * V_2 := by
      have hdiv : (R_b / R_a) * V_2 + (V_2 - V_out) = 0 := by
        calc (R_b / R_a) * V_2 + (V_2 - V_out)
          _ = (R_b * V_2) / R_a + (R_a * (V_2 - V_out)) / R_a := by
            rw [p186i_nof_div_mul_eq_mul_div,
                mul_comm R_a (V_2 - V_out),
                NonOrderedField.mul_div_cancel_right (V_2 - V_out) hRa_ne]
          _ = (R_b * V_2 + R_a * (V_2 - V_out)) / R_a := (p186i_nof_add_div _ _ _).symm
          _ = (0 : F) / R_a := by rw [hkcl_amp]
          _ = 0 := by rw [div_eq_mul_inv, zero_mul]
      have hsub0 : K_gain * V_2 - V_out = 0 := by
        show (1 + R_b / R_a) * V_2 - V_out = 0
        rw [add_mul, one_mul, sub_eq_add_neg, add_comm V_2 ((R_b / R_a) * V_2),
            add_assoc, ← sub_eq_add_neg]
        exact hdiv
      exact (NonOrderedField.sub_eq_zero_iff.mp hsub0).symm
    have hv_1 : V_1 = (1 + τ * s) * V_2 := by
      have hm2 : (V_2 - V_1) + (τ * s) * V_2 = 0 := by
        calc (V_2 - V_1) + (τ * s) * V_2
          _ = R_s * ((V_2 - V_1) / R_s) + R_s * ((C_s * s) * V_2) := by
            rw [NonOrderedField.mul_div_cancel_left (V_2 - V_1) hRs_ne,
                ← mul_assoc R_s (C_s * s) V_2, ← mul_assoc R_s C_s s]
          _ = R_s * ((V_2 - V_1) / R_s + (C_s * s) * V_2) := (mul_add _ _ _).symm
          _ = R_s * 0 := by rw [hkcl2]
          _ = 0 := mul_zero R_s
      have hsub0 : ((1 + τ * s) * V_2) - V_1 = 0 := by
        calc ((1 + τ * s) * V_2) - V_1
          _ = (V_2 - V_1) + (τ * s) * V_2 := by
            rw [add_mul, one_mul, sub_eq_add_neg, add_assoc,
                add_comm ((τ * s) * V_2) (-V_1), ← add_assoc, ← sub_eq_add_neg]
          _ = 0 := hm2
      exact (NonOrderedField.sub_eq_zero_iff.mp hsub0).symm
    have hm1 : (V_1 - V_in) + (V_1 - V_2) + (τ * s) * (V_1 - V_out) = 0 := by
      calc (V_1 - V_in) + (V_1 - V_2) + (τ * s) * (V_1 - V_out)
        _ = (R_s * ((V_1 - V_in) / R_s) + R_s * ((V_1 - V_2) / R_s)) +
              R_s * ((C_s * s) * (V_1 - V_out)) := by
          rw [NonOrderedField.mul_div_cancel_left (V_1 - V_in) hRs_ne,
              NonOrderedField.mul_div_cancel_left (V_1 - V_2) hRs_ne,
              ← mul_assoc R_s (C_s * s) (V_1 - V_out), ← mul_assoc R_s C_s s]
        _ = R_s * ((V_1 - V_in) / R_s + (V_1 - V_2) / R_s + (C_s * s) * (V_1 - V_out)) := by
          rw [← mul_add, ← mul_add]
        _ = R_s * 0 := by rw [hkcl1]
        _ = 0 := mul_zero R_s
    have h_v2_eq : m186i_sallenKeyDenom τ K_gain s * V_2 = V_in := by
      apply NonOrderedField.sub_eq_zero_iff.mp
      unfold m186i_sallenKeyDenom sq
      let x := τ * s
      have hv1_sub_v2 : V_1 - V_2 = x * V_2 := by
        rw [hv_1, add_mul, one_mul, sub_eq_add_neg, add_comm V_2 (x * V_2),
            add_assoc, add_neg_cancel, add_zero]
      have hv1_sub_vout : V_1 - V_out = ((1 - K_gain) + x) * V_2 := by
        rw [hv_1, hv_out, ← sub_mul, sub_eq_add_neg (1 + x) K_gain,
            add_assoc 1 x (-K_gain), add_comm x (-K_gain), ← add_assoc 1 (-K_gain) x,
            ← sub_eq_add_neg 1 K_gain]
      rw [p186i_sk_poly_id x K_gain V_2 V_in, ← hv_1, ← hv1_sub_v2, ← hv1_sub_vout]
      exact hm1
    have h_vout_eq : m186i_sallenKeyDenom τ K_gain s * V_out = K_gain * V_in := by
      calc m186i_sallenKeyDenom τ K_gain s * V_out
        _ = m186i_sallenKeyDenom τ K_gain s * (K_gain * V_2) := by rw [hv_out]
        _ = K_gain * (m186i_sallenKeyDenom τ K_gain s * V_2) := by
          rw [← mul_assoc, mul_comm (m186i_sallenKeyDenom τ K_gain s) K_gain, mul_assoc]
        _ = K_gain * V_in := by rw [h_v2_eq]
    exact ⟨hv_out, h_v2_eq, h_vout_eq⟩
  · intro hK_ne s
    have h3K_ne : 3 - K_gain ≠ 0 := by
      intro h0
      exact hK_ne (NonOrderedField.sub_eq_zero_iff.mp h0).symm
    have h_ts : τ * s = s / ω0 := by
      apply (NonOrderedField.eq_div_iff_mul_eq hω0_ne).mpr
      rw [← mul_assoc ω0 τ s, mul_comm ω0 τ, hτω0, one_mul]
    have h_1Q : 3 - K_gain = 1 / Q := by
      unfold Q m186i_sallenKeyQ
      rw [p186i_nof_div_div_eq_mul_div 1 NonOrderedField.one_ne_zero h3K_ne, one_mul]
      calc 3 - K_gain
        _ = ((3 - K_gain) * 1) / 1 :=
          (NonOrderedField.mul_div_cancel_right (3 - K_gain) NonOrderedField.one_ne_zero).symm
        _ = (3 - K_gain) / 1 := by rw [mul_one]
    unfold m186i_sallenKeyDenom
    rw [h_ts, h_1Q]
  · intro R_u hRu
    have hRu_ne : R_u ≠ 0 := ne_of_gt hRu
    calc R_u / (2 * R_u)
      _ = (1 * R_u) / (2 * R_u) := by rw [one_mul]
      _ = (1 : F) / 2 := p186i_nof_mul_div_mul_right 1 p186i_two_ne_zero hRu_ne
  · intro h_half
    have hK_val : K_gain = (3 : F) / 2 := by
      show 1 + R_b / R_a = (3 : F) / 2
      rw [h_half]
      calc (1 : F) + 1 / 2
        _ = (2 : F) / 2 + 1 / 2 := by rw [p186i_nof_div_self p186i_two_ne_zero]
        _ = ((2 : F) + 1) / 2 := (p186i_nof_add_div 2 1 2).symm
        _ = (3 : F) / 2 := rfl
    have h3_sub_K : 3 - K_gain = (3 : F) / 2 := by
      rw [hK_val]
      have h3_split : (3 : F) = (3 : F) / 2 + (3 : F) / 2 := by
        calc (3 : F)
          _ = ((3 : F) * 2) / 2 :=
            (NonOrderedField.mul_div_cancel_right 3 p186i_two_ne_zero).symm
          _ = ((3 : F) + 3) / 2 := by
            show ((3 : F) * ((1 : F) + 1)) / 2 = ((3 : F) + 3) / 2
            rw [mul_add, mul_one]
          _ = (3 : F) / 2 + (3 : F) / 2 := p186i_nof_add_div 3 3 2
      calc (3 : F) - (3 : F) / 2
        _ = ((3 : F) / 2 + (3 : F) / 2) - (3 : F) / 2 :=
          congrArg (fun u => u - (3 : F) / 2) h3_split
        _ = (3 : F) / 2 := by
          rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    have hQ_val : Q = (2 : F) / 3 := by
      show 1 / (3 - K_gain) = (2 : F) / 3
      rw [h3_sub_K, p186i_nof_div_div_eq_mul_div 1 p186i_three_ne_zero p186i_two_ne_zero, one_mul]
    exact ⟨hK_val, hQ_val⟩
  · have h_1_add_2 : (1 : F) + 2 = 3 := by
      show (1 : F) + (1 + 1) = (1 + 1) + 1
      exact (add_assoc 1 1 1).symm
    have h_Rb_iff : R_b < 2 * R_a ↔ K_gain < 3 := by
      show R_b < 2 * R_a ↔ 1 + R_b / R_a < 3
      constructor
      · intro hlt
        have hdiv : R_b / R_a < 2 := (p186i_lt_mul_right_iff hRa).mpr hlt
        have hadd := OrderedField.add_lt_add_left hdiv 1
        rw [h_1_add_2] at hadd
        exact hadd
      · intro hK3
        rw [← h_1_add_2] at hK3
        have hdiv : R_b / R_a < 2 := by
          have hm := OrderedField.add_lt_add_left hK3 (-1)
          rw [← add_assoc (-1) 1 (R_b / R_a), ← add_assoc (-1) 1 2,
              neg_add_cancel, zero_add, zero_add] at hm
          exact hm
        exact (p186i_lt_mul_right_iff hRa).mp hdiv
    have h_K_iff : K_gain < 3 ↔ (0 : F) < 3 - K_gain :=
      ⟨fun h => (p186i_sub_pos_iff_lt K_gain 3).mpr h,
       fun h => (p186i_sub_pos_iff_lt K_gain 3).mp h⟩
    refine ⟨h_Rb_iff, h_K_iff, ?_⟩
    intro hK_lt3
    have hd_pos : (0 : F) < 3 - K_gain := h_K_iff.mp hK_lt3
    have hQ_pos : (0 : F) < Q := p186i_div_pos OrderedField.zero_lt_one hd_pos
    refine ⟨hQ_pos, ?_⟩
    intro s hs_re hD0
    let u := ComplexExt.ofReal τ * s
    let d := 3 - K_gain
    have hu_re_eq : u.re = τ * s.re := by
      show τ * s.re - (0 : F) * s.im = τ * s.re
      rw [zero_mul, sub_zero]
    have hu_re_nonneg : (0 : F) ≤ u.re := by
      rw [hu_re_eq]
      exact p186i_mul_nonneg (le_of_lt hτ_pos) hs_re
    have hDim : (m186i_sallenKeyComplexDenom τ K_gain s).im = 0 :=
      congrArg ComplexExt.im hD0
    have hDre : (m186i_sallenKeyComplexDenom τ K_gain s).re = 0 :=
      congrArg ComplexExt.re hD0
    have hDim_eval :
        (m186i_sallenKeyComplexDenom τ K_gain s).im = ((u.re + u.re) + d) * u.im := by
      show ((u.re * u.im + u.im * u.re) + (d * u.im + (0 : F) * u.re)) + 0 =
           ((u.re + u.re) + d) * u.im
      rw [zero_mul, add_zero, add_zero, mul_comm u.im u.re,
          add_mul (u.re + u.re) d u.im, add_mul u.re u.re u.im]
    rw [hDim_eval] at hDim
    have hcoeff_pos : (0 : F) < (u.re + u.re) + d :=
      add_pos_of_nonneg_of_pos (add_nonneg hu_re_nonneg hu_re_nonneg) hd_pos
    have hu_im0 : u.im = 0 := by
      apply NonOrderedField.eq_of_mul_left_cancel (ne_of_gt hcoeff_pos)
      rw [hDim, mul_zero]
    have hDre_eval :
        (m186i_sallenKeyComplexDenom τ K_gain s).re = (u.re * u.re + d * u.re) + 1 := by
      show ((u.re * u.re - u.im * u.im) + (d * u.re - (0 : F) * u.im)) + 1 =
           (u.re * u.re + d * u.re) + 1
      rw [hu_im0, mul_zero, sub_zero, sub_zero]
    rw [hDre_eval] at hDre
    have hre_pos : (0 : F) < (u.re * u.re + d * u.re) + 1 :=
      add_pos_of_nonneg_of_pos
        (add_nonneg (sq_nonneg u.re) (p186i_mul_nonneg (le_of_lt hd_pos) hu_re_nonneg))
        OrderedField.zero_lt_one
    exact ne_of_gt hre_pos hDre
  · have h_tau_iw0 :
        ComplexExt.ofReal τ * (ComplexExt.I * ComplexExt.ofReal ω0) = ComplexExt.I := by
      calc ComplexExt.ofReal τ * (ComplexExt.I * ComplexExt.ofReal ω0)
        _ = (ComplexExt.ofReal τ * ComplexExt.ofReal ω0) * ComplexExt.I := by
          rw [NonOrderedField.mul_comm ComplexExt.I (ComplexExt.ofReal ω0),
              NonOrderedField.mul_assoc]
        _ = ComplexExt.one * ComplexExt.I := by
          rw [← ComplexExt.ofReal_mul, hτω0, p186i_c_ofReal_one]
        _ = ComplexExt.I := p186i_c_one_mul ComplexExt.I
    have hD_at_w0 :
        m186i_sallenKeyComplexDenom τ K_gain (ComplexExt.I * ComplexExt.ofReal ω0) =
        ComplexExt.ofReal (3 - K_gain) * ComplexExt.I := by
      unfold m186i_sallenKeyComplexDenom NonOrderedField.sq
      rw [h_tau_iw0, p186i_complex_I_sq,
          NonOrderedField.add_comm (-ComplexExt.one)
            (ComplexExt.ofReal (3 - K_gain) * ComplexExt.I),
          NonOrderedField.add_assoc, p186i_c_neg_add_cancel, p186i_c_add_zero]
    refine ⟨hD_at_w0, ?_⟩
    intro hK_ne
    have h3K_ne : 3 - K_gain ≠ 0 := by
      intro h0
      exact hK_ne (NonOrderedField.sub_eq_zero_iff.mp h0).symm
    have hDC_ne :
        ComplexExt.ofReal (3 - K_gain) * ComplexExt.I ≠ ComplexExt.zero :=
      NonOrderedField.mul_ne_zero
        (p186i_complex_ofReal_ne_zero h3K_ne)
        (fun hI => ne_of_gt OrderedField.zero_lt_one (congrArg ComplexExt.im hI))
    have hNorm :
        ComplexExt.normSq
          (ComplexExt.one /
            m186i_sallenKeyComplexDenom τ K_gain (ComplexExt.I * ComplexExt.ofReal ω0)) =
        1 / sq (3 - K_gain) := by
      rw [hD_at_w0, p186i_complex_normSq_div ComplexExt.one hDC_ne,
          p186i_complex_normSq_one, p186i_complex_normSq_mul,
          p186i_complex_normSq_ofReal, p186i_complex_normSq_I, mul_one]
    have hSqQ : (1 : F) / sq (3 - K_gain) = sq Q := by
      unfold Q m186i_sallenKeyQ sq
      have hsq_ne : (3 - K_gain) * (3 - K_gain) ≠ 0 :=
        NonOrderedField.mul_ne_zero h3K_ne h3K_ne
      apply Eq.symm
      apply (NonOrderedField.eq_div_iff_mul_eq hsq_ne).mpr
      calc ((3 - K_gain) * (3 - K_gain)) * ((1 / (3 - K_gain)) * (1 / (3 - K_gain)))
        _ = ((3 - K_gain) * (1 / (3 - K_gain))) * ((3 - K_gain) * (1 / (3 - K_gain))) :=
          NonOrderedField.mul_mul_mul_comm _ _ _ _
        _ = 1 := by
          rw [NonOrderedField.mul_div_cancel_left 1 h3K_ne, mul_one]
    exact ⟨hNorm, hSqQ⟩


/-! ### Theorem 186.45: Maxwell–Wien Bridge & Gyrator-Capacitor All-Pass Stock Synthesis -/

/-- Complex impedance `Z_1(ω) = r_x + j ω L_x` of the lossy inductor in Arm 1 of the Maxwell–Wien bridge. -/
def m186i_maxwellWienArm1Z {F : Type u} [OrderedField F] (r_x L_x ω : F) : ComplexExt F :=
  ComplexExt.ofReal r_x + ComplexExt.I * ComplexExt.ofReal (ω * L_x)

/-- Complex admittance `Y_4(ω) = (1 / R_4) + j ω C_4` of the parallel RC COTS stock standard in Arm 4. -/
def m186i_maxwellWienArm4Y {F : Type u} [OrderedField F] (R_4 C_4 ω : F) : ComplexExt F :=
  ComplexExt.ofReal (1 / R_4) + ComplexExt.I * ComplexExt.ofReal (ω * C_4)

/-- Exact 4-arm nodal KCL of the Maxwell–Wien AC bridge driven by excitation phasor `V_ex`:
    - Detector node `V_A` (between Arm 1 impedance `Z_1(ω)` and Arm 3 stock resistor `R_3`):
      `ofReal R_3 * (V_A - V_ex) + Z_1(ω) * V_A = 0` (cleared form of `(V_A - V_ex)/Z_1 + V_A/R_3 = 0`),
    - Detector node `V_B` (between Arm 2 stock resistor `R_2` and Arm 4 parallel RC admittance `Y_4(ω)`):
      `(V_B - V_ex) + ofReal R_2 * Y_4(ω) * V_B = 0` (cleared form of `(V_B - V_ex)/R_2 + Y_4 * V_B = 0`). -/
def m186i_maxwellWienBridgeKCL {F : Type u} [OrderedField F]
    (r_x L_x R_2 R_3 R_4 C_4 ω : F) (V_ex V_A V_B : ComplexExt F) : Prop :=
  (ComplexExt.ofReal R_3 * (V_A - V_ex) +
    m186i_maxwellWienArm1Z r_x L_x ω * V_A = ComplexExt.zero) ∧
  ((V_B - V_ex) +
    (ComplexExt.ofReal R_2 * m186i_maxwellWienArm4Y R_4 C_4 ω) * V_B = ComplexExt.zero)

/-- First-order Gyrator-Capacitor All-Pass Group-Delay Equalizer transfer function
    synthesized by terminating a gyrator of gyration resistance `R_g` in capacitive stock `C_4`
    (realizing lossless synthetic inductance `L_syn = R_g² * C_4`, impedance `j ω R_g² C_4`)
    against reference stock resistance `R_0`:
    `H_ap(ω) = (R_0 - j ω (R_g² * C_4)) / (R_0 + j ω (R_g² * C_4))`. -/
def m186i_gyratorCapAllPassH {F : Type u} [OrderedField F]
    (R_0 R_g C_4 ω : F) : ComplexExt F :=
  (ComplexExt.ofReal R_0 - ComplexExt.I * ComplexExt.ofReal (ω * (sq R_g * C_4))) /
  (ComplexExt.ofReal R_0 + ComplexExt.I * ComplexExt.ofReal (ω * (sq R_g * C_4)))

/-- **Theorem 186.45 (`m186_maxwell_wien_bridge_inductance_from_capacitive_stock_frequency_independence`)**:
    **Maxwell–Wien Bridge Frequency-Independent Inductive Synthesis from Capacitive Stock & Gyrator-Capacitor All-Pass Equalizer**:
    Over `ComplexExt F` with stock resistors `R_2 > 0`, `R_3 > 0`, `R_4 > 0`, capacitor `C_4 : F`,
    and nonzero test frequency `ω ≠ 0`:
    1. **Exact 4-Arm Nodal KCL Null Equivalence**:
       For any nonzero bridge excitation `V_ex ≠ 0`, detector null `V_A = V_B` holds under
       `m186i_maxwellWienBridgeKCL` if and only if `Z_1(ω) = Z_2 * Z_3 * Y_4(ω)`;
    2. **One-Shot Frequency-Independent Stock Balance Equations**:
       `Z_1(ω) / (Z_2 * Z_3) = Y_4(ω)` (`Z_1(ω) = Z_2 * Z_3 * Y_4(ω)`) splits into TWO completely
       frequency-independent COTS stock equations: `r_x = (R_2 * R_3) / R_4` AND `L_x = R_2 * R_3 * C_4`;
    3. **Simultaneous Broadband All-Frequency Null Invariance & Inductor-Capacitor `Q` Duality**:
       Balancing at a SINGLE frequency `ω ≠ 0` guarantees `Z_1(ω') = Z_2 * Z_3 * Y_4(ω')`
       **identically across ALL frequencies `ω' : F` simultaneously** without frequency re-nulling,
       and yields exact quality-factor duality `(ω * L_x) / r_x = ω * R_4 * C_4`;
    4. **Gyrator-Capacitor Synthetic Inductance All-Pass Group-Delay Unity Magnitude**:
       For EVERY reference resistor `R_0 > 0`, gyration resistor `R_g : F`, and frequency `ω' : F`,
       `ComplexExt.normSq (m186i_gyratorCapAllPassH R_0 R_g C_4 ω') = 1` identically! -/
theorem m186_maxwell_wien_bridge_inductance_from_capacitive_stock_frequency_independence
    {F : Type u} [OrderedField F]
    (r_x L_x R_2 R_3 R_4 C_4 ω : F)
    (hR2 : (0 : F) < R_2) (hR3 : (0 : F) < R_3) (hR4 : (0 : F) < R_4) (hω : ω ≠ 0) :
    let Z_1 := fun w : F => m186i_maxwellWienArm1Z r_x L_x w
    let Z_2 := ComplexExt.ofReal R_2
    let Z_3 := ComplexExt.ofReal R_3
    let Y_4 := fun w : F => m186i_maxwellWienArm4Y R_4 C_4 w
    (∀ (V_ex V_A V_B : ComplexExt F),
      V_ex ≠ ComplexExt.zero →
      m186i_maxwellWienBridgeKCL r_x L_x R_2 R_3 R_4 C_4 ω V_ex V_A V_B →
      (V_A = V_B ↔ Z_1 ω = (Z_2 * Z_3) * Y_4 ω)) ∧
    ((Z_1 ω / (Z_2 * Z_3) = Y_4 ω ↔ Z_1 ω = (Z_2 * Z_3) * Y_4 ω) ∧
      (Z_1 ω = (Z_2 * Z_3) * Y_4 ω ↔
        (r_x = (R_2 * R_3) / R_4 ∧ L_x = (R_2 * R_3) * C_4))) ∧
    (Z_1 ω = (Z_2 * Z_3) * Y_4 ω →
      (∀ ω' : F, Z_1 ω' = (Z_2 * Z_3) * Y_4 ω') ∧
      (ω * L_x) / r_x = ω * R_4 * C_4) ∧
    (∀ (R_0 R_g ω' : F), (0 : F) < R_0 →
      ComplexExt.normSq (m186i_gyratorCapAllPassH R_0 R_g C_4 ω') = 1) := by
  intro Z_1 Z_2 Z_3 Y_4
  have hR2_ne : R_2 ≠ 0 := ne_of_gt hR2
  have hR3_ne : R_3 ≠ 0 := ne_of_gt hR3
  have hR4_ne : R_4 ≠ 0 := ne_of_gt hR4
  have hZ3_ne : Z_3 ≠ ComplexExt.zero := p186i_complex_ofReal_ne_zero hR3_ne
  have hZ2Z3_ne : Z_2 * Z_3 ≠ ComplexExt.zero :=
    NonOrderedField.mul_ne_zero (p186i_complex_ofReal_ne_zero hR2_ne) hZ3_ne
  have h_prod_rect : ∀ w : F,
      (Z_2 * Z_3) * Y_4 w =
        ComplexExt.ofReal ((R_2 * R_3) / R_4) +
          ComplexExt.I * ComplexExt.ofReal (w * ((R_2 * R_3) * C_4)) := by
    intro w
    show (ComplexExt.ofReal R_2 * ComplexExt.ofReal R_3) *
           (ComplexExt.ofReal (1 / R_4) + ComplexExt.I * ComplexExt.ofReal (w * C_4)) = _
    rw [← ComplexExt.ofReal_mul R_2 R_3,
        NonOrderedField.left_distrib,
        ← ComplexExt.ofReal_mul (R_2 * R_3) (1 / R_4),
        p186i_nof_mul_div_assoc (R_2 * R_3) 1 R_4, mul_one,
        ← NonOrderedField.mul_assoc (ComplexExt.ofReal (R_2 * R_3))
            ComplexExt.I (ComplexExt.ofReal (w * C_4)),
        NonOrderedField.mul_comm (ComplexExt.ofReal (R_2 * R_3)) ComplexExt.I,
        NonOrderedField.mul_assoc ComplexExt.I
            (ComplexExt.ofReal (R_2 * R_3)) (ComplexExt.ofReal (w * C_4)),
        ← ComplexExt.ofReal_mul (R_2 * R_3) (w * C_4),
        ← mul_assoc (R_2 * R_3) w C_4,
        mul_comm (R_2 * R_3) w,
        mul_assoc w (R_2 * R_3) C_4]
  have h_decomp_any : ∀ w : F,
      Z_1 w = (Z_2 * Z_3) * Y_4 w ↔
        (r_x = (R_2 * R_3) / R_4 ∧ w * L_x = w * ((R_2 * R_3) * C_4)) := by
    intro w
    constructor
    · intro heq
      rw [h_prod_rect w] at heq
      have hre :
          (ComplexExt.ofReal r_x + ComplexExt.I * ComplexExt.ofReal (w * L_x)).re =
          (ComplexExt.ofReal ((R_2 * R_3) / R_4) +
            ComplexExt.I * ComplexExt.ofReal (w * ((R_2 * R_3) * C_4))).re :=
        congrArg ComplexExt.re heq
      have him :
          (ComplexExt.ofReal r_x + ComplexExt.I * ComplexExt.ofReal (w * L_x)).im =
          (ComplexExt.ofReal ((R_2 * R_3) / R_4) +
            ComplexExt.I * ComplexExt.ofReal (w * ((R_2 * R_3) * C_4))).im :=
        congrArg ComplexExt.im heq
      rw [p186i_complex_rect_re, p186i_complex_rect_re] at hre
      rw [p186i_complex_rect_im, p186i_complex_rect_im] at him
      exact ⟨hre, him⟩
    · intro ⟨hr, hL⟩
      show ComplexExt.ofReal r_x + ComplexExt.I * ComplexExt.ofReal (w * L_x) = _
      rw [h_prod_rect w, hr, hL]
  have h_decomp_w :
      Z_1 ω = (Z_2 * Z_3) * Y_4 ω ↔
        (r_x = (R_2 * R_3) / R_4 ∧ L_x = (R_2 * R_3) * C_4) := by
    constructor
    · intro heq
      have ⟨hr, hwL⟩ := (h_decomp_any ω).mp heq
      exact ⟨hr, NonOrderedField.eq_of_mul_left_cancel hω hwL⟩
    · intro ⟨hr, hL⟩
      exact (h_decomp_any ω).mpr ⟨hr, congrArg (fun u => ω * u) hL⟩
  refine ⟨?_, ⟨?_, h_decomp_w⟩, ?_, ?_⟩
  · intro V_ex V_A V_B hVex ⟨hkclA, hkclB⟩
    have h1Z2Y4_ne : ComplexExt.one + Z_2 * Y_4 ω ≠ ComplexExt.zero := by
      intro h0
      have hre0 : (ComplexExt.one + Z_2 * Y_4 ω).re = 0 := congrArg ComplexExt.re h0
      have hre_eval : (ComplexExt.one + Z_2 * Y_4 ω).re = 1 + R_2 * (1 / R_4) := by
        show (1 : F) + (R_2 * ((1 / R_4) + ((0 : F) * (ω * C_4) - (1 : F) * 0)) -
               (0 : F) * ((0 : F) + ((0 : F) * 0 + (1 : F) * (ω * C_4)))) =
             1 + R_2 * (1 / R_4)
        rw [zero_mul, mul_zero, sub_self, add_zero, zero_mul, sub_zero]
      rw [hre_eval] at hre0
      have h_pos : (0 : F) < 1 + R_2 * (1 / R_4) :=
        add_pos OrderedField.zero_lt_one
          (OrderedField.mul_pos hR2 (p186i_div_pos OrderedField.zero_lt_one hR4))
      exact ne_of_gt h_pos hre0
    have hVB_eq : (ComplexExt.one + Z_2 * Y_4 ω) * V_B = V_ex := by
      apply NonOrderedField.sub_eq_zero_iff.mp
      calc ((ComplexExt.one + Z_2 * Y_4 ω) * V_B) - V_ex
        _ = (V_B - V_ex) + (Z_2 * Y_4 ω) * V_B := by
          rw [NonOrderedField.right_distrib, p186i_c_one_mul,
              NonOrderedField.sub_def, NonOrderedField.add_assoc,
              NonOrderedField.add_comm ((Z_2 * Y_4 ω) * V_B) (-V_ex),
              ← NonOrderedField.add_assoc, ← NonOrderedField.sub_def]
        _ = ComplexExt.zero := hkclB
    have hVA_eq : (Z_3 + Z_1 ω) * V_A = Z_3 * V_ex := by
      apply NonOrderedField.sub_eq_zero_iff.mp
      calc ((Z_3 + Z_1 ω) * V_A) - Z_3 * V_ex
        _ = Z_3 * (V_A - V_ex) + Z_1 ω * V_A := by
          rw [NonOrderedField.right_distrib, p186i_nof_mul_sub,
              NonOrderedField.sub_def, NonOrderedField.sub_def,
              NonOrderedField.add_assoc (Z_3 * V_A) (Z_1 ω * V_A) (-(Z_3 * V_ex)),
              NonOrderedField.add_comm (Z_1 ω * V_A) (-(Z_3 * V_ex)),
              ← NonOrderedField.add_assoc]
        _ = ComplexExt.zero := hkclA
    have hVB_ne : V_B ≠ ComplexExt.zero := by
      intro h0
      rw [h0, p186i_c_mul_zero] at hVB_eq
      exact hVex hVB_eq.symm
    constructor
    · intro hAB
      rw [hAB, ← hVB_eq,
          ← NonOrderedField.mul_assoc Z_3 (ComplexExt.one + Z_2 * Y_4 ω) V_B] at hVA_eq
      have h_arms : Z_3 + Z_1 ω = Z_3 * (ComplexExt.one + Z_2 * Y_4 ω) :=
        p186i_nof_eq_of_mul_right_cancel hVB_ne hVA_eq
      rw [NonOrderedField.left_distrib, p186i_c_mul_one,
          ← NonOrderedField.mul_assoc Z_3 Z_2 (Y_4 ω),
          NonOrderedField.mul_comm Z_3 Z_2] at h_arms
      exact NonOrderedField.add_left_cancel h_arms
    · intro hBal
      have h_arm_sum : Z_3 + Z_1 ω = Z_3 * (ComplexExt.one + Z_2 * Y_4 ω) := by
        rw [hBal, NonOrderedField.left_distrib, p186i_c_mul_one,
            ← NonOrderedField.mul_assoc Z_3 Z_2 (Y_4 ω),
            NonOrderedField.mul_comm Z_3 Z_2]
      have hZ3Z1_ne : Z_3 + Z_1 ω ≠ ComplexExt.zero := by
        rw [h_arm_sum]
        exact NonOrderedField.mul_ne_zero hZ3_ne h1Z2Y4_ne
      apply NonOrderedField.eq_of_mul_left_cancel hZ3Z1_ne
      rw [hVA_eq, h_arm_sum, NonOrderedField.mul_assoc, hVB_eq]
  · constructor
    · intro hdiv
      exact ((NonOrderedField.eq_div_iff_mul_eq hZ2Z3_ne).mp hdiv.symm).symm
    · intro hmul
      exact ((NonOrderedField.eq_div_iff_mul_eq hZ2Z3_ne).mpr hmul.symm).symm
  · intro hBal
    have ⟨hr, hL⟩ := h_decomp_w.mp hBal
    refine ⟨?_, ?_⟩
    · intro ω'
      exact (h_decomp_any ω').mpr ⟨hr, congrArg (fun u => ω' * u) hL⟩
    · have hR2R3_ne : R_2 * R_3 ≠ 0 := NonOrderedField.mul_ne_zero hR2_ne hR3_ne
      rw [hr, hL,
          p186i_nof_div_div_eq_mul_div (ω * ((R_2 * R_3) * C_4)) hR2R3_ne hR4_ne]
      have h_num : (ω * ((R_2 * R_3) * C_4)) * R_4 = ((ω * R_4 * C_4) * (R_2 * R_3)) := by
        calc (ω * ((R_2 * R_3) * C_4)) * R_4
          _ = ω * (((R_2 * R_3) * C_4) * R_4) := mul_assoc _ _ _
          _ = ω * ((R_2 * R_3) * (R_4 * C_4)) := by
            rw [mul_assoc (R_2 * R_3) C_4 R_4, mul_comm C_4 R_4]
          _ = (ω * (R_4 * C_4)) * (R_2 * R_3) := by
            rw [mul_comm (R_2 * R_3) (R_4 * C_4), ← mul_assoc ω (R_4 * C_4) (R_2 * R_3)]
          _ = ((ω * R_4 * C_4) * (R_2 * R_3)) := by rw [← mul_assoc ω R_4 C_4]
      rw [h_num]
      exact NonOrderedField.mul_div_cancel_right (ω * R_4 * C_4) hR2R3_ne
  · intro R_0 R_g ω' hR0
    unfold m186i_gyratorCapAllPassH
    let X := ω' * (sq R_g * C_4)
    let num := ComplexExt.ofReal R_0 - ComplexExt.I * ComplexExt.ofReal X
    let den := ComplexExt.ofReal R_0 + ComplexExt.I * ComplexExt.ofReal X
    have hden_re : den.re = R_0 := p186i_complex_rect_re R_0 X
    have hden_im : den.im = X := p186i_complex_rect_im R_0 X
    have hden_ne : den ≠ ComplexExt.zero := by
      intro h0
      have hr0 : den.re = 0 := congrArg ComplexExt.re h0
      rw [hden_re] at hr0
      exact ne_of_gt hR0 hr0
    have hnum_eq : num = ComplexExt.ofReal R_0 + ComplexExt.I * ComplexExt.ofReal (-X) := by
      show ComplexExt.ofReal R_0 - ComplexExt.I * ComplexExt.ofReal X = _
      have hnegX : ComplexExt.ofReal (-X) = -ComplexExt.ofReal X :=
        ComplexExt.ext rfl neg_zero.symm
      rw [hnegX, NonOrderedField.mul_neg, ← NonOrderedField.sub_def]
    have hnorm_eq : ComplexExt.normSq num = ComplexExt.normSq den := by
      show sq num.re + sq num.im = sq den.re + sq den.im
      rw [hden_re, hden_im, hnum_eq,
          p186i_complex_rect_re R_0 (-X), p186i_complex_rect_im R_0 (-X)]
      unfold sq
      rw [neg_mul_neg]
    have hden_norm_pos : (0 : F) < ComplexExt.normSq den := by
      show (0 : F) < sq den.re + sq den.im
      rw [hden_re]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hR0)) (sq_nonneg den.im)
    rw [p186i_complex_normSq_div num hden_ne, hnorm_eq]
    exact p186i_nof_div_self (ne_of_gt hden_norm_pos)

end M186PartIPrecisionAnalogAndFilterStockSynthesis
-- END M186 PART I

-- BEGIN M186 PART J
section M186PartJMasterOneGoCategoricalStockCompiler

/-! ## Module 186, Part J (`T186.46–T186.50`): Master One-Go Zero-Iteration Categorical Stock Circuit Compiler
    Constructive zero-axiom formalization in stock Lean 4.15.0 (`Init`-only):
    - `T186.46`: Declarative Matched-Circuit Specification Category `m186j_SpecECat F`, Synthesized COTS Stock
      Network Category `m186j_StockNetECat F`, and Deterministic One-Go Compiler `m186j_compileStockFunctor`.
    - `T186.47`: Zero-Iteration First-Pass Compiler Soundness (`Z1 * Z2 = sq R0`, `Z_in = R0`, `V_out / V_in = g_spec`,
      full 5-branch/3-node Bridged-T KCL/KVL/Ohm satisfaction, and strict passivity `0 < Z1 ∧ 0 < Z2`).
    - `T186.48`: Certified Out-of-the-Box Benchtop Error Budget Composition (`e_esr = 0`, `e_quant = 0`,
      stationary-point quadratic tolerance bound `sq δ_s / sq (2 + δ_s) ≤ sq δ`, and `M`-stage `finSum` envelope).
    - `T186.49`: Universal `m177_FieldHom` Base-Change Synthesis across `OrderedField F`, `ComplexExt F`, and `GF5`.
    - `T186.50`: Eight-Pillar Module 186 Categorical COTS-Stock One-Shot Synthesis Grand Capstone. -/

/-! ### 1. Private Constructive Field, Order & Summation Helpers (`p186j_*`) -/

private theorem p186j_nof_add_zero {K : Type u} [NonOrderedField K] (a : K) :
    a + 0 = a :=
  NonOrderedField.add_zero a

private theorem p186j_nof_zero_add {K : Type u} [NonOrderedField K] (a : K) :
    0 + a = a :=
  NonOrderedField.zero_add a

private theorem p186j_nof_mul_one {K : Type u} [NonOrderedField K] (a : K) :
    a * 1 = a :=
  NonOrderedField.mul_one a

private theorem p186j_nof_one_mul {K : Type u} [NonOrderedField K] (a : K) :
    1 * a = a :=
  NonOrderedField.one_mul a

private theorem p186j_nof_add_neg_cancel {K : Type u} [NonOrderedField K] (a : K) :
    a + (-a) = 0 :=
  NonOrderedField.add_neg_cancel a

private theorem p186j_nof_neg_add_cancel {K : Type u} [NonOrderedField K] (a : K) :
    (-a) + a = 0 :=
  NonOrderedField.neg_add_cancel a

private theorem p186j_nof_mul_inv_cancel {K : Type u} [NonOrderedField K]
    {a : K} (ha : a ≠ 0) :
    a * NonOrderedField.inv a = 1 :=
  NonOrderedField.mul_inv_cancel ha

private theorem p186j_nof_inv_one {K : Type u} [NonOrderedField K] :
    NonOrderedField.inv (1 : K) = 1 :=
  (NonOrderedField.eq_inv_of_mul_eq_one (p186j_nof_one_mul (1 : K))).symm

private theorem p186j_nof_div_one {K : Type u} [NonOrderedField K] (a : K) :
    a / (1 : K) = a := by
  rw [NonOrderedField.div_def, p186j_nof_inv_one, p186j_nof_mul_one]

private theorem p186j_nof_zero_div {K : Type u} [NonOrderedField K] (b : K) :
    (0 : K) / b = 0 := by
  rw [NonOrderedField.div_def, NonOrderedField.zero_mul]

private theorem p186j_nof_div_self {K : Type u} [NonOrderedField K] {a : K} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [NonOrderedField.div_def]
  exact p186j_nof_mul_inv_cancel ha

private theorem p186j_nof_sub_zero {K : Type u} [NonOrderedField K] (a : K) :
    a - 0 = a := by
  have hneg0 : -(0 : K) = 0 :=
    (NonOrderedField.eq_neg_of_add_eq_zero (p186j_nof_zero_add (0 : K))).symm
  rw [NonOrderedField.sub_def, hneg0, p186j_nof_add_zero]

private theorem p186j_nof_add_div {K : Type u} [NonOrderedField K] (a b c : K) :
    (a + b) / c = a / c + b / c := by
  rw [NonOrderedField.div_def, NonOrderedField.div_def, NonOrderedField.div_def]
  exact NonOrderedField.right_distrib a b (NonOrderedField.inv c)

private theorem p186j_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  calc (-a) * b
    _ = b * (-a) := NonOrderedField.mul_comm (-a) b
    _ = -(b * a) := NonOrderedField.mul_neg b a
    _ = -(a * b) := by rw [NonOrderedField.mul_comm b a]

private theorem p186j_nof_sub_div {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) / c = a / c - b / c := by
  calc (a - b) / c
    _ = (a + (-b)) * NonOrderedField.inv c := by
      rw [NonOrderedField.div_def, NonOrderedField.sub_def]
    _ = a * NonOrderedField.inv c + (-b) * NonOrderedField.inv c :=
      NonOrderedField.right_distrib a (-b) (NonOrderedField.inv c)
    _ = a * NonOrderedField.inv c + (-(b * NonOrderedField.inv c)) := by
      rw [p186j_nof_neg_mul b (NonOrderedField.inv c)]
    _ = a / c - b / c := by
      rw [← NonOrderedField.sub_def, ← NonOrderedField.div_def, ← NonOrderedField.div_def]

private theorem p186j_nof_mul_sub {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [NonOrderedField.sub_def, NonOrderedField.left_distrib, NonOrderedField.mul_neg,
      ← NonOrderedField.sub_def]

private theorem p186j_nof_sub_mul {K : Type u} [NonOrderedField K] (a b c : K) :
    (a - b) * c = a * c - b * c := by
  rw [NonOrderedField.sub_def, NonOrderedField.right_distrib, p186j_nof_neg_mul,
      ← NonOrderedField.sub_def]

private theorem p186j_nof_mul_div_assoc {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b / c) = (a * b) / c := by
  rw [NonOrderedField.div_def, NonOrderedField.div_def, NonOrderedField.mul_assoc]

private theorem p186j_nof_div_mul_eq_mul_div {K : Type u} [NonOrderedField K] (a b c : K) :
    (a / b) * c = (a * c) / b := by
  calc (a / b) * c
    _ = c * (a / b) := NonOrderedField.mul_comm (a / b) c
    _ = (c * a) / b := p186j_nof_mul_div_assoc c a b
    _ = (a * c) / b := by rw [NonOrderedField.mul_comm c a]

private theorem p186j_nof_inv_mul_distrib {K : Type u} [NonOrderedField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    NonOrderedField.inv (a * b) = NonOrderedField.inv a * NonOrderedField.inv b := by
  apply Eq.symm
  apply NonOrderedField.eq_inv_of_mul_eq_one
  calc (a * b) * (NonOrderedField.inv a * NonOrderedField.inv b)
    _ = (a * NonOrderedField.inv a) * (b * NonOrderedField.inv b) :=
      NonOrderedField.mul_mul_mul_comm a b (NonOrderedField.inv a) (NonOrderedField.inv b)
    _ = 1 * 1 := by rw [p186j_nof_mul_inv_cancel ha, p186j_nof_mul_inv_cancel hb]
    _ = 1 := p186j_nof_one_mul 1

private theorem p186j_nof_div_mul_div {K : Type u} [NonOrderedField K]
    (a c : K) {b d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  calc (a / b) * (c / d)
    _ = (a * NonOrderedField.inv b) * (c * NonOrderedField.inv d) := by
      rw [NonOrderedField.div_def, NonOrderedField.div_def]
    _ = (a * c) * (NonOrderedField.inv b * NonOrderedField.inv d) :=
      NonOrderedField.mul_mul_mul_comm a (NonOrderedField.inv b) c (NonOrderedField.inv d)
    _ = (a * c) * NonOrderedField.inv (b * d) := by rw [← p186j_nof_inv_mul_distrib hb hd]
    _ = (a * c) / (b * d) := (NonOrderedField.div_def (a * c) (b * d)).symm

private theorem p186j_nof_div_cancel_right {K : Type u} [NonOrderedField K]
    (a : K) {b k : K} (hb : b ≠ 0) (hk : k ≠ 0) :
    (a * k) / (b * k) = a / b := by
  calc (a * k) / (b * k)
    _ = (a / b) * (k / k) := (p186j_nof_div_mul_div a k hb hk).symm
    _ = (a / b) * 1 := by rw [p186j_nof_div_self hk]
    _ = a / b := p186j_nof_mul_one (a / b)

private theorem p186j_two_mul_two {F : Type u} [OrderedField F] : (2 : F) * 2 = 4 := by
  calc (2 : F) * 2
    _ = ((1 : F) + 1) * 1 + ((1 : F) + 1) * 1 := mul_add (1 + 1) 1 1
    _ = (1 + 1) + (1 + 1) := by rw [mul_one]
    _ = 4 := rfl

private theorem p186j_le_trans {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt1 =>
    cases (le_iff_lt_or_eq b c).mp hbc with
    | inl hlt2 => exact le_of_lt (OrderedField.lt_trans hlt1 hlt2)
    | inr heq2 =>
      rw [← heq2]
      exact le_of_lt hlt1
  | inr heq1 =>
    rw [heq1]
    exact hbc

private theorem p186j_lt_of_lt_of_le {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq =>
    rw [← heq]
    exact hab

private theorem p186j_add_lt_add_right {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

private theorem p186j_add_le_add {F : Type u} [OrderedField F] {a b c d : F}
    (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := by
    cases (le_iff_lt_or_eq a b).mp hab with
    | inl hlt => exact le_of_lt (p186j_add_lt_add_right hlt c)
    | inr heq =>
      rw [heq]
      exact le_refl (b + c)
  have h2 : b + c ≤ b + d := by
    cases (le_iff_lt_or_eq c d).mp hcd with
    | inl hlt => exact le_of_lt (OrderedField.add_lt_add_left hlt b)
    | inr heq =>
      rw [heq]
      exact le_refl (b + d)
  exact p186j_le_trans h1 h2

private theorem p186j_sub_pos_of_lt {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) : (0 : F) < b - a := by
  have h1 : (-a) + a < (-a) + b := OrderedField.add_lt_add_left h (-a)
  rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
  exact h1

private theorem p186j_sub_nonneg_of_le {F : Type u} [OrderedField F] {a b : F}
    (h : a ≤ b) : (0 : F) ≤ b - a := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (p186j_sub_pos_of_lt hlt)
  | inr heq =>
    rw [heq, sub_self]
    exact le_refl 0

private theorem p186j_le_of_sub_nonneg {F : Type u} [OrderedField F] {a b : F}
    (h : (0 : F) ≤ b - a) : a ≤ b := by
  have h1 : a + 0 ≤ a + (b - a) := p186j_add_le_add (le_refl a) h
  have h2 : a + (b - a) = b := by
    calc a + (b - a)
      _ = (b - a) + a := add_comm a (b - a)
      _ = (b + (-a)) + a := by rw [sub_eq_add_neg]
      _ = b + ((-a) + a) := add_assoc b (-a) a
      _ = b + 0 := by rw [neg_add_cancel]
      _ = b := add_zero b
  rw [add_zero, h2] at h1
  exact h1

private theorem p186j_lt_of_sub_pos {F : Type u} [OrderedField F] {a b : F}
    (h : (0 : F) < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left h a
  have h2 : a + (b - a) = b := by
    calc a + (b - a)
      _ = (b - a) + a := add_comm a (b - a)
      _ = (b + (-a)) + a := by rw [sub_eq_add_neg]
      _ = b + ((-a) + a) := add_assoc b (-a) a
      _ = b + 0 := by rw [neg_add_cancel]
      _ = b := add_zero b
  rw [add_zero, h2] at h1
  exact h1

private theorem p186j_mul_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hap =>
    cases (le_iff_lt_or_eq 0 b).mp hb with
    | inl hbp => exact le_of_lt (OrderedField.mul_pos hap hbp)
    | inr hb0 =>
      rw [← hb0, mul_zero]
      exact le_refl 0
  | inr ha0 =>
    rw [← ha0, zero_mul]
    exact le_refl 0

private theorem p186j_inv_pos {F : Type u} [OrderedField F] {a : F}
    (ha : (0 : F) < a) : (0 : F) < inv a := by
  have hne : a ≠ 0 := ne_of_gt ha
  cases OrderedField.lt_trichotomy 0 (inv a) with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl heq =>
      have h1 : (1 : F) = 0 := by
        calc (1 : F)
          _ = a * inv a := (mul_inv_cancel hne).symm
          _ = a * 0 := by rw [← heq]
          _ = 0 := mul_zero a
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h1)
    | inr hneg =>
      have hpos_neg : (0 : F) < -(inv a) := neg_pos_of_neg hneg
      have hm : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha hpos_neg
      rw [mul_neg, mul_inv_cancel hne] at hm
      have h10 : (1 : F) < 0 := by
        have hadd := OrderedField.add_lt_add_left hm 1
        rw [add_zero, add_neg_cancel] at hadd
        exact hadd
      exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans OrderedField.zero_lt_one h10))

private theorem p186j_div_pos {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p186j_inv_pos hb)

private theorem p186j_div_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact p186j_mul_nonneg ha (le_of_lt (p186j_inv_pos hb))

private theorem p186j_div_le_of_le_mul {F : Type u} [OrderedField F] {a b c : F}
    (hb : (0 : F) < b) (h : a ≤ c * b) : a / b ≤ c := by
  have hbinv : (0 : F) ≤ inv b := le_of_lt (p186j_inv_pos hb)
  have hdiff : (0 : F) ≤ (c * b - a) * inv b :=
    p186j_mul_nonneg (p186j_sub_nonneg_of_le h) hbinv
  have hexp : (c * b - a) * inv b = c - a / b := by
    calc (c * b - a) * inv b
      _ = (c * b) * inv b - a * inv b := sub_mul (c * b) a (inv b)
      _ = c * (b * inv b) - a * inv b := by rw [mul_assoc c b (inv b)]
      _ = c * 1 - a * inv b := by rw [mul_inv_cancel (ne_of_gt hb)]
      _ = c - a / b := by rw [mul_one, ← div_eq_mul_inv]
  rw [hexp] at hdiff
  exact p186j_le_of_sub_nonneg hdiff

private theorem p186j_div_lt_div_of_mul_lt_mul {F : Type u} [OrderedField F]
    {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) (h : a * d < c * b) :
    a / b < c / d := by
  have hbd : (0 : F) < b * d := OrderedField.mul_pos hb hd
  have hpos : (0 : F) < (c * b - a * d) / (b * d) :=
    p186j_div_pos (p186j_sub_pos_of_lt h) hbd
  have hexp : (c * b - a * d) / (b * d) = c / d - a / b := by
    calc (c * b - a * d) / (b * d)
      _ = (c * b) / (b * d) - (a * d) / (b * d) := p186j_nof_sub_div (c * b) (a * d) (b * d)
      _ = (c * b) / (d * b) - (a * d) / (b * d) := by rw [mul_comm b d]
      _ = c / d - a / b := by
        rw [p186j_nof_div_cancel_right c (ne_of_gt hd) (ne_of_gt hb),
            p186j_nof_div_cancel_right a (ne_of_gt hb) (ne_of_gt hd)]
  rw [hexp] at hpos
  exact p186j_lt_of_sub_pos hpos

private theorem p186j_two_pos {F : Type u} [OrderedField F] : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p186j_four_pos {F : Type u} [OrderedField F] : (0 : F) < 4 :=
  add_pos p186j_two_pos p186j_two_pos

private theorem p186j_finSum_nonneg {F : Type u} [OrderedField F] :
    ∀ (M : Nat) (f : Fin M → F), (∀ k : Fin M, (0 : F) ≤ f k) → (0 : F) ≤ finSum M f
  | 0, _, _ => le_refl 0
  | n + 1, f, hf =>
    add_nonneg
      (p186j_finSum_nonneg n (fun i => f (castSuccFin i)) (fun i => hf (castSuccFin i)))
      (hf (lastFin n))

private theorem p186j_finSum_le_finSum_mul_const {F : Type u} [OrderedField F] :
    ∀ (M : Nat) (f c : Fin M → F) (w : F),
      (∀ k : Fin M, f k ≤ c k * w) → finSum M f ≤ finSum M c * w
  | 0, _, _, w, _ => by
    unfold finSum
    rw [zero_mul w]
    exact le_refl 0
  | n + 1, f, c, w, hfc => by
    unfold finSum
    rw [add_mul]
    exact p186j_add_le_add
      (p186j_finSum_le_finSum_mul_const n (fun i => f (castSuccFin i)) (fun i => c (castSuccFin i))
        w (fun i => hfc (castSuccFin i)))
      (hfc (lastFin n))

/-! ### 2. Public Categorical & Physical Structures (`m186j_*`) -/

/-- Exact 2-port scattering matrix over an arbitrary `[NonOrderedField K]`. -/
structure m186j_Scatter2Port (K : Type u) where
  s11 : K
  s12 : K
  s21 : K
  s22 : K

private theorem p186j_scatter_ext {K : Type u} {A B : m186j_Scatter2Port K}
    (h11 : A.s11 = B.s11) (h12 : A.s12 = B.s12) (h21 : A.s21 = B.s21) (h22 : A.s22 = B.s22) :
    A = B := by
  cases A
  cases B
  cases h11
  cases h12
  cases h21
  cases h22
  rfl

/-- Identity (zero-length Ideal Through) 2-port scattering matrix `⟨0, 1, 1, 0⟩`. -/
def m186j_scatterId {K : Type u} [NonOrderedField K] : m186j_Scatter2Port K :=
  ⟨0, 1, 1, 0⟩

/-- Exact Redheffer star product `A ⋆ B` of two 2-port scattering matrices over `[NonOrderedField K]`. -/
def m186j_redhefferStar {K : Type u} [NonOrderedField K]
    (A B : m186j_Scatter2Port K) : m186j_Scatter2Port K :=
  let denom : K := 1 - A.s22 * B.s11
  { s11 := A.s11 + ((A.s12 * B.s11) * A.s21) / denom
    s12 := (A.s12 * B.s12) / denom
    s21 := (B.s21 * A.s21) / denom
    s22 := B.s22 + ((B.s21 * A.s22) * B.s12) / denom }

private theorem p186j_redheffer_matched {K : Type u} [NonOrderedField K]
    (A B : m186j_Scatter2Port K)
    (ha11 : A.s11 = 0) (ha22 : A.s22 = 0) (hb11 : B.s11 = 0) (hb22 : B.s22 = 0) :
    m186j_redhefferStar A B = ⟨0, A.s12 * B.s12, B.s21 * A.s21, 0⟩ := by
  unfold m186j_redhefferStar
  dsimp only
  have hden : (1 : K) - A.s22 * B.s11 = 1 := by
    rw [ha22, NonOrderedField.zero_mul, p186j_nof_sub_zero]
  apply p186j_scatter_ext
  · dsimp only
    rw [hden, ha11, hb11, NonOrderedField.mul_zero, NonOrderedField.zero_mul,
        p186j_nof_zero_div, p186j_nof_add_zero]
  · dsimp only
    rw [hden, p186j_nof_div_one]
  · dsimp only
    rw [hden, p186j_nof_div_one]
  · dsimp only
    rw [hden, hb22, ha22, NonOrderedField.mul_zero, NonOrderedField.zero_mul,
        p186j_nof_zero_div, p186j_nof_add_zero]

/-- Declarative matched-circuit specification morphism carrying target linear voltage transfer
    `gain : F` and additive BOM cost ceiling/budget `bomBudget : F`. -/
structure m186j_SpecHom (F : Type u) where
  gain : F
  bomBudget : F

/-- Setoid equivalence on declarative specifications. -/
def m186j_specEquiv {F : Type u} (s1 s2 : m186j_SpecHom F) : Prop :=
  s1.gain = s2.gain ∧ s1.bomBudget = s2.bomBudget

/-- Identity specification `(gain = 1, bomBudget = 0)`. -/
def m186j_specId (F : Type u) [OrderedField F] : m186j_SpecHom F :=
  ⟨1, 0⟩

/-- Cascade composition of declarative specifications (`gain` multiplies, `bomBudget` adds). -/
def m186j_specComp {F : Type u} [OrderedField F]
    (s1 s2 : m186j_SpecHom F) : m186j_SpecHom F :=
  ⟨s2.gain * s1.gain, s1.bomBudget + s2.bomBudget⟩

/-- Setoid-enriched Declarative Matched-Circuit Specification Category `m186j_SpecECat F`
    (objects = characteristic port impedance `R0 : F`). -/
def m186j_SpecECat (F : Type u) [OrderedField F] : m177_ECategory.{u, u} F where
  Hom := fun _ _ => m186j_SpecHom F
  equiv := m186j_specEquiv
  id := fun _ => m186j_specId F
  comp := m186j_specComp
  equiv_refl := fun _ => ⟨rfl, rfl⟩
  equiv_symm := fun h => ⟨h.1.symm, h.2.symm⟩
  equiv_trans := fun h1 h2 => ⟨Eq.trans h1.1 h2.1, Eq.trans h1.2 h2.2⟩
  comp_congr := fun {_ _ _} {_ _ _ _} hf hg => by
    unfold m186j_specEquiv m186j_specComp
    dsimp only
    rw [hf.1, hg.1, hf.2, hg.2]
    exact ⟨rfl, rfl⟩
  id_comp := fun f => by
    unfold m186j_specEquiv m186j_specComp m186j_specId
    dsimp only
    exact ⟨mul_one f.gain, zero_add f.bomBudget⟩
  comp_id := fun f => by
    unfold m186j_specEquiv m186j_specComp m186j_specId
    dsimp only
    exact ⟨one_mul f.gain, add_zero f.bomBudget⟩
  assoc := fun f g h => by
    unfold m186j_specEquiv m186j_specComp
    dsimp only
    exact ⟨(mul_assoc h.gain g.gain f.gain).symm, add_assoc f.bomBudget g.bomBudget h.bomBudget⟩

/-- Synthesized matched COTS stock 2-port network morphism carrying full `2×2` scattering matrix
    `sMat` (certified zero-reflection `s11 = 0, s22 = 0`), Bridged-T stock impedances
    `(zBridge, zShunt)`, and realized `bomCost`. -/
structure m186j_StockNetHom (F : Type u) [OrderedField F] where
  sMat : m186j_Scatter2Port F
  zBridge : F
  zShunt : F
  bomCost : F
  hs11 : sMat.s11 = 0
  hs22 : sMat.s22 = 0

/-- Observable 2-port scattering and BOM equivalence on synthesized COTS stock networks. -/
def m186j_stockNetEquiv {F : Type u} [OrderedField F]
    (n1 n2 : m186j_StockNetHom F) : Prop :=
  n1.sMat = n2.sMat ∧ n1.bomCost = n2.bomCost

/-- Identity COTS stock 2-port network (zero-cost direct port feedthrough). -/
def m186j_stockNetId (F : Type u) [OrderedField F] : m186j_StockNetHom F where
  sMat := m186j_scatterId
  zBridge := 0
  zShunt := 0
  bomCost := 0
  hs11 := rfl
  hs22 := rfl

/-- Physical Redheffer star cascade composition of synthesized COTS stock 2-port networks. -/
def m186j_stockNetComp {F : Type u} [OrderedField F]
    (n1 n2 : m186j_StockNetHom F) : m186j_StockNetHom F where
  sMat := m186j_redhefferStar n1.sMat n2.sMat
  zBridge := n1.zBridge + n2.zBridge
  zShunt := n1.zShunt + n2.zShunt
  bomCost := n1.bomCost + n2.bomCost
  hs11 := by
    rw [p186j_redheffer_matched n1.sMat n2.sMat n1.hs11 n1.hs22 n2.hs11 n2.hs22]
  hs22 := by
    rw [p186j_redheffer_matched n1.sMat n2.sMat n1.hs11 n1.hs22 n2.hs11 n2.hs22]

/-- Setoid-enriched Synthesized COTS Stock Network Category `m186j_StockNetECat F`. -/
def m186j_StockNetECat (F : Type u) [OrderedField F] : m177_ECategory.{u, u} F where
  Hom := fun _ _ => m186j_StockNetHom F
  equiv := m186j_stockNetEquiv
  id := fun _ => m186j_stockNetId F
  comp := m186j_stockNetComp
  equiv_refl := fun _ => ⟨rfl, rfl⟩
  equiv_symm := fun h => ⟨h.1.symm, h.2.symm⟩
  equiv_trans := fun h1 h2 => ⟨Eq.trans h1.1 h2.1, Eq.trans h1.2 h2.2⟩
  comp_congr := fun {_ _ _} {_ _ _ _} ha hb => by
    unfold m186j_stockNetEquiv m186j_stockNetComp
    dsimp only
    rw [ha.1, hb.1, ha.2, hb.2]
    exact ⟨rfl, rfl⟩
  id_comp := fun n => by
    unfold m186j_stockNetEquiv m186j_stockNetComp m186j_stockNetId
    dsimp only
    constructor
    · rw [p186j_redheffer_matched m186j_scatterId n.sMat rfl rfl n.hs11 n.hs22]
      unfold m186j_scatterId
      apply p186j_scatter_ext
      · exact n.hs11.symm
      · exact one_mul n.sMat.s12
      · exact mul_one n.sMat.s21
      · exact n.hs22.symm
    · exact zero_add n.bomCost
  comp_id := fun n => by
    unfold m186j_stockNetEquiv m186j_stockNetComp m186j_stockNetId
    dsimp only
    constructor
    · rw [p186j_redheffer_matched n.sMat m186j_scatterId n.hs11 n.hs22 rfl rfl]
      unfold m186j_scatterId
      apply p186j_scatter_ext
      · exact n.hs11.symm
      · exact mul_one n.sMat.s12
      · exact one_mul n.sMat.s21
      · exact n.hs22.symm
    · exact add_zero n.bomCost
  assoc := fun a b c => by
    unfold m186j_stockNetEquiv m186j_stockNetComp
    dsimp only
    have hab : m186j_redhefferStar a.sMat b.sMat =
        ⟨0, a.sMat.s12 * b.sMat.s12, b.sMat.s21 * a.sMat.s21, 0⟩ :=
      p186j_redheffer_matched a.sMat b.sMat a.hs11 a.hs22 b.hs11 b.hs22
    have hbc : m186j_redhefferStar b.sMat c.sMat =
        ⟨0, b.sMat.s12 * c.sMat.s12, c.sMat.s21 * b.sMat.s21, 0⟩ :=
      p186j_redheffer_matched b.sMat c.sMat b.hs11 b.hs22 c.hs11 c.hs22
    constructor
    · rw [hab, hbc,
          p186j_redheffer_matched ⟨0, a.sMat.s12 * b.sMat.s12, b.sMat.s21 * a.sMat.s21, 0⟩
            c.sMat rfl rfl c.hs11 c.hs22,
          p186j_redheffer_matched a.sMat
            ⟨0, b.sMat.s12 * c.sMat.s12, c.sMat.s21 * b.sMat.s21, 0⟩
            a.hs11 a.hs22 rfl rfl]
      apply p186j_scatter_ext
      · rfl
      · exact mul_assoc a.sMat.s12 b.sMat.s12 c.sMat.s12
      · exact (mul_assoc c.sMat.s21 b.sMat.s21 a.sMat.s21).symm
      · rfl
    · exact add_assoc a.bomCost b.bomCost c.bomCost

/-- Safe total closed-form `O(1)` zero-iteration Bridged-T stock compiler action on specifications.
    Uses `[DecidableEq F]` to guard against both `s.gain = 0`
    (matched termination: `zBridge = R0`, `zShunt = R0`) and `s.gain = 1` (zero-loss feedthrough:
    `zBridge = 0`, `zShunt = 0`), ensuring zero division by zero across all specifications. -/
def m186j_compileStockMap {F : Type u} [OrderedField F] [DecidableEq F]
    (R0 : F) (s : m186j_SpecHom F) : m186j_StockNetHom F :=
  if s.gain = 0 then
    { sMat := ⟨0, s.gain, s.gain, 0⟩
      zBridge := R0
      zShunt := R0
      bomCost := s.bomBudget
      hs11 := rfl
      hs22 := rfl }
  else if s.gain = 1 then
    { sMat := ⟨0, s.gain, s.gain, 0⟩
      zBridge := 0
      zShunt := 0
      bomCost := s.bomBudget
      hs11 := rfl
      hs22 := rfl }
  else
    let z1 : F := (R0 * (1 - s.gain)) / s.gain
    let z2 : F := sq R0 / z1
    { sMat := ⟨0, s.gain, s.gain, 0⟩
      zBridge := z1
      zShunt := z2
      bomCost := s.bomBudget
      hs11 := rfl
      hs22 := rfl }

private theorem p186j_compileStockMap_sMat {F : Type u} [OrderedField F] [DecidableEq F]
    (R0 : F) (s : m186j_SpecHom F) :
    (m186j_compileStockMap R0 s).sMat = ⟨0, s.gain, s.gain, 0⟩ := by
  unfold m186j_compileStockMap
  split
  · rfl
  · split <;> rfl

private theorem p186j_compileStockMap_bomCost {F : Type u} [OrderedField F] [DecidableEq F]
    (R0 : F) (s : m186j_SpecHom F) :
    (m186j_compileStockMap R0 s).bomCost = s.bomBudget := by
  unfold m186j_compileStockMap
  split
  · rfl
  · split <;> rfl

private theorem p186j_compileStockMap_zBridge_ne {F : Type u} [OrderedField F] [DecidableEq F]
    (R0 : F) (s : m186j_SpecHom F) (hg0 : s.gain ≠ 0) (hg1 : s.gain ≠ 1) :
    (m186j_compileStockMap R0 s).zBridge = (R0 * (1 - s.gain)) / s.gain ∧
    (m186j_compileStockMap R0 s).zShunt = sq R0 / ((R0 * (1 - s.gain)) / s.gain) := by
  unfold m186j_compileStockMap
  rw [if_neg hg0, if_neg hg1]
  exact ⟨rfl, rfl⟩

/-- Deterministic One-Go Categorical Stock Circuit Compiler E-Functor
    `m186j_compileStockFunctor : m177_EFunctor (m186j_SpecECat F) (m186j_StockNetECat F)`. -/
def m186j_compileStockFunctor (F : Type u) [OrderedField F] [DecidableEq F] :
    m177_EFunctor (m186j_SpecECat F) (m186j_StockNetECat F) where
  obj := fun R0 => R0
  map := fun {R0 _} s => m186j_compileStockMap R0 s
  map_congr := fun {R0 _} {f g} hfg => by
    unfold m186j_StockNetECat m186j_stockNetEquiv
    dsimp only
    rw [p186j_compileStockMap_sMat, p186j_compileStockMap_sMat,
        p186j_compileStockMap_bomCost, p186j_compileStockMap_bomCost, hfg.1, hfg.2]
    exact ⟨rfl, rfl⟩
  map_id := fun R0 => by
    unfold m186j_StockNetECat m186j_SpecECat m186j_stockNetEquiv
    dsimp only
    rw [p186j_compileStockMap_sMat, p186j_compileStockMap_bomCost]
    exact ⟨rfl, rfl⟩
  map_comp := fun {R0 R1 _} f g => by
    unfold m186j_StockNetECat m186j_SpecECat m186j_stockNetEquiv
    unfold m186j_stockNetComp m186j_specComp
    dsimp only
    have hf_s : (m186j_compileStockMap R0 f).sMat = ⟨0, f.gain, f.gain, 0⟩ :=
      p186j_compileStockMap_sMat R0 f
    have hg_s : (m186j_compileStockMap R1 g).sMat = ⟨0, g.gain, g.gain, 0⟩ :=
      p186j_compileStockMap_sMat R1 g
    constructor
    · rw [p186j_compileStockMap_sMat, hf_s, hg_s,
          p186j_redheffer_matched ⟨0, f.gain, f.gain, 0⟩ ⟨0, g.gain, g.gain, 0⟩ rfl rfl rfl rfl]
      apply p186j_scatter_ext
      · rfl
      · exact mul_comm g.gain f.gain
      · rfl
      · rfl
    · rw [p186j_compileStockMap_bomCost, p186j_compileStockMap_bomCost,
          p186j_compileStockMap_bomCost]

/-- Closed-form single-SKU bridge stock impedance `Z1 = (pF / qF) * R_stock`. -/
def m186j_compileBridgeZ {F : Type u} [OrderedField F] (pF qF R_stock : F) : F :=
  (pF / qF) * R_stock

/-- Closed-form single-SKU dual shunt stock impedance `Z2 = (qF / pF) * (sq R0 / R_stock)`. -/
def m186j_compileShuntZ {F : Type u} [OrderedField F] (pF qF R0 R_stock : F) : F :=
  (qF / pF) * (sq R0 / R_stock)

/-- Exact Bridged-T nodal MNA denominator `3 * R0² + 2 * R0 * (Z1 + Z2) + Z1 * Z2`
    over an arbitrary `[NonOrderedField K]`. -/
def m186j_bridgedTNodeExpr {K : Type u} [NonOrderedField K] (R0 Z1 Z2 : K) : K :=
  let sqR0 : K := R0 * R0
  (sqR0 + sqR0 + sqR0) + (R0 + R0) * (Z1 + Z2) + Z1 * Z2

/-- Exact terminated Bridged-T driving-point input impedance
    `R0 * (R0² + 2 * R0 * (Z1 + Z2) + 3 * Z1 * Z2) / (3 * R0² + 2 * R0 * (Z1 + Z2) + Z1 * Z2)`
    derived directly from 3-node Modified Nodal Analysis over `[NonOrderedField K]`. -/
def m186j_nofBridgedTZin {K : Type u} [NonOrderedField K] (R0 Z1 Z2 : K) : K :=
  let sqR0 : K := R0 * R0
  let z12 : K := Z1 * Z2
  (R0 * (sqR0 + (R0 + R0) * (Z1 + Z2) + (z12 + z12 + z12))) /
    m186j_bridgedTNodeExpr R0 Z1 Z2

/-- Complete 3-node, 5-branch physical voltage/current state of a terminated Bridged-T circuit. -/
structure m186j_BridgedTState (K : Type u) where
  vIn : K
  vMid : K
  vOut : K
  iIn : K
  iLeft : K
  iRight : K
  iBridge : K
  iShunt : K
  iLoad : K

/-- First-principles 5-branch Ohm's laws and 3-node Kirchhoff Current Laws (KCL)
    for a Bridged-T network `(R0, R0, Z1, Z2)` terminated in `R0`. -/
def m186j_isBridgedTSolution {K : Type u} [NonOrderedField K]
    (R0 Z1 Z2 : K) (st : m186j_BridgedTState K) : Prop :=
  st.vIn - st.vMid = R0 * st.iLeft ∧
  st.vMid - st.vOut = R0 * st.iRight ∧
  st.vIn - st.vOut = Z1 * st.iBridge ∧
  st.vMid = Z2 * st.iShunt ∧
  st.vOut = R0 * st.iLoad ∧
  st.iIn = st.iLeft + st.iBridge ∧
  st.iLeft = st.iShunt + st.iRight ∧
  st.iBridge + st.iRight = st.iLoad

/-- Closed-form Pass-1 Bridged-T branch/node state for arbitrary input current `iIn : K`. -/
def m186j_solveBridgedT {K : Type u} [NonOrderedField K]
    (R0 Z1 iIn : K) : m186j_BridgedTState K :=
  let vIn : K := R0 * iIn
  let iBridge : K := (R0 / (R0 + Z1)) * iIn
  let iLeft : K := (Z1 / (R0 + Z1)) * iIn
  let vOut : K := R0 * iBridge
  { vIn := vIn
    vMid := vOut
    vOut := vOut
    iIn := iIn
    iLeft := iLeft
    iRight := 0
    iBridge := iBridge
    iShunt := iLeft
    iLoad := iBridge }

/-- Functorial pushforward of a `2×2` scattering matrix along `φ : m177_FieldHom K L`. -/
def m186j_mapScatter {K : Type u} [NonOrderedField K] {L : Type v} [NonOrderedField L]
    (φ : m177_FieldHom K L) (S : m186j_Scatter2Port K) : m186j_Scatter2Port L :=
  ⟨φ.toFun S.s11, φ.toFun S.s12, φ.toFun S.s21, φ.toFun S.s22⟩

/-- Functorial pushforward of a 3-node, 5-branch Bridged-T circuit state along `φ`. -/
def m186j_mapBridgedTState {K : Type u} [NonOrderedField K] {L : Type v} [NonOrderedField L]
    (φ : m177_FieldHom K L) (st : m186j_BridgedTState K) : m186j_BridgedTState L :=
  { vIn := φ.toFun st.vIn
    vMid := φ.toFun st.vMid
    vOut := φ.toFun st.vOut
    iIn := φ.toFun st.iIn
    iLeft := φ.toFun st.iLeft
    iRight := φ.toFun st.iRight
    iBridge := φ.toFun st.iBridge
    iShunt := φ.toFun st.iShunt
    iLoad := φ.toFun st.iLoad }

/-- Canonical DC identity field homomorphism on `[OrderedField F]`. -/
def m186j_idFieldHom (F : Type u) [OrderedField F] : m177_FieldHom F F where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-- Canonical DC-to-AC phasor field embedding `ComplexExt.ofReal : F →+* ComplexExt F`. -/
def m186j_ofRealFieldHom (F : Type u) [OrderedField F] : m177_FieldHom F (ComplexExt F) where
  toFun := ComplexExt.ofReal
  map_zero := rfl
  map_one := rfl
  map_add := ComplexExt.ofReal_add
  map_mul := ComplexExt.ofReal_mul

/-- Canonical Galois prime-field homomorphism on `GF5` via `m177_gf5PrimeMap`. -/
def m186j_gf5IdFieldHom : m177_FieldHom GF5 GF5 where
  toFun := m177_gf5PrimeMap
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => by cases a <;> cases b <;> rfl
  map_mul := fun a b => by cases a <;> cases b <;> rfl

private theorem p186j_bridgedT_zin_eq_r0 {K : Type u} [NonOrderedField K]
    (R0 Z1 Z2 : K) (hdual : Z1 * Z2 = NonOrderedField.sq R0)
    (hden : m186j_bridgedTNodeExpr R0 Z1 Z2 ≠ 0) :
    m186j_nofBridgedTZin R0 Z1 Z2 = R0 := by
  unfold m186j_nofBridgedTZin m186j_bridgedTNodeExpr
  dsimp only
  unfold NonOrderedField.sq at hdual
  have hnum_eq_den :
      (R0 * R0) + (R0 + R0) * (Z1 + Z2) + (Z1 * Z2 + Z1 * Z2 + Z1 * Z2) =
      (R0 * R0 + R0 * R0 + R0 * R0) + (R0 + R0) * (Z1 + Z2) + Z1 * Z2 := by
    rw [hdual]
    calc (R0 * R0 + (R0 + R0) * (Z1 + Z2)) + (R0 * R0 + R0 * R0 + R0 * R0)
      _ = (R0 * R0 + R0 * R0 + R0 * R0) + (R0 * R0 + (R0 + R0) * (Z1 + Z2)) :=
        NonOrderedField.add_comm _ _
      _ = ((R0 * R0 + R0 * R0 + R0 * R0) + (R0 + R0) * (Z1 + Z2)) + R0 * R0 := by
        rw [NonOrderedField.add_comm (R0 * R0) ((R0 + R0) * (Z1 + Z2)),
            ← NonOrderedField.add_assoc
              (R0 * R0 + R0 * R0 + R0 * R0) ((R0 + R0) * (Z1 + Z2)) (R0 * R0)]
  rw [hnum_eq_den]
  exact NonOrderedField.mul_div_cancel_right R0 hden

private theorem p186j_solveBridgedT_is_solution {K : Type u} [NonOrderedField K]
    (R0 Z1 Z2 iIn : K)
    (hdual : Z1 * Z2 = NonOrderedField.sq R0)
    (hsum : R0 + Z1 ≠ 0) :
    m186j_isBridgedTSolution R0 Z1 Z2 (m186j_solveBridgedT R0 Z1 iIn) := by
  unfold m186j_isBridgedTSolution m186j_solveBridgedT
  dsimp only
  unfold NonOrderedField.sq at hdual
  have h_vdiff : R0 * iIn - R0 * ((R0 / (R0 + Z1)) * iIn) = ((R0 * Z1) / (R0 + Z1)) * iIn := by
    calc R0 * iIn - R0 * ((R0 / (R0 + Z1)) * iIn)
      _ = R0 * iIn - (R0 * (R0 / (R0 + Z1))) * iIn := by
        rw [NonOrderedField.mul_assoc R0 (R0 / (R0 + Z1)) iIn]
      _ = (R0 - R0 * (R0 / (R0 + Z1))) * iIn :=
        (p186j_nof_sub_mul R0 (R0 * (R0 / (R0 + Z1))) iIn).symm
      _ = (((R0 * (R0 + Z1)) / (R0 + Z1) - (R0 * R0) / (R0 + Z1))) * iIn := by
        rw [NonOrderedField.mul_div_cancel_right R0 hsum,
            p186j_nof_mul_div_assoc R0 R0 (R0 + Z1)]
      _ = (((R0 * (R0 + Z1) - R0 * R0) / (R0 + Z1))) * iIn := by
        rw [← p186j_nof_sub_div (R0 * (R0 + Z1)) (R0 * R0) (R0 + Z1)]
      _ = ((R0 * Z1) / (R0 + Z1)) * iIn := by
        have hsub : R0 * (R0 + Z1) - R0 * R0 = R0 * Z1 := by
          calc R0 * (R0 + Z1) - R0 * R0
            _ = (R0 * R0 + R0 * Z1) - R0 * R0 := by rw [NonOrderedField.left_distrib]
            _ = (R0 * Z1 + R0 * R0) - R0 * R0 := by rw [NonOrderedField.add_comm (R0 * R0) (R0 * Z1)]
            _ = R0 * Z1 + (R0 * R0 + (-(R0 * R0))) := by
              rw [NonOrderedField.sub_def, NonOrderedField.add_assoc]
            _ = R0 * Z1 + 0 := by rw [p186j_nof_add_neg_cancel]
            _ = R0 * Z1 := p186j_nof_add_zero (R0 * Z1)
        rw [hsub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc R0 * iIn - R0 * ((R0 / (R0 + Z1)) * iIn)
      _ = ((R0 * Z1) / (R0 + Z1)) * iIn := h_vdiff
      _ = (R0 * (Z1 / (R0 + Z1))) * iIn := by rw [← p186j_nof_mul_div_assoc R0 Z1 (R0 + Z1)]
      _ = R0 * ((Z1 / (R0 + Z1)) * iIn) := NonOrderedField.mul_assoc R0 (Z1 / (R0 + Z1)) iIn
  · rw [NonOrderedField.sub_self, NonOrderedField.mul_zero]
  · calc R0 * iIn - R0 * ((R0 / (R0 + Z1)) * iIn)
      _ = ((R0 * Z1) / (R0 + Z1)) * iIn := h_vdiff
      _ = ((Z1 * R0) / (R0 + Z1)) * iIn := by rw [NonOrderedField.mul_comm R0 Z1]
      _ = (Z1 * (R0 / (R0 + Z1))) * iIn := by rw [← p186j_nof_mul_div_assoc Z1 R0 (R0 + Z1)]
      _ = Z1 * ((R0 / (R0 + Z1)) * iIn) := NonOrderedField.mul_assoc Z1 (R0 / (R0 + Z1)) iIn
  · calc R0 * ((R0 / (R0 + Z1)) * iIn)
      _ = (R0 * (R0 / (R0 + Z1))) * iIn := (NonOrderedField.mul_assoc R0 _ iIn).symm
      _ = ((R0 * R0) / (R0 + Z1)) * iIn := by rw [p186j_nof_mul_div_assoc R0 R0 (R0 + Z1)]
      _ = ((Z1 * Z2) / (R0 + Z1)) * iIn := by rw [← hdual]
      _ = ((Z2 * Z1) / (R0 + Z1)) * iIn := by rw [NonOrderedField.mul_comm Z1 Z2]
      _ = (Z2 * (Z1 / (R0 + Z1))) * iIn := by rw [← p186j_nof_mul_div_assoc Z2 Z1 (R0 + Z1)]
      _ = Z2 * ((Z1 / (R0 + Z1)) * iIn) := NonOrderedField.mul_assoc Z2 (Z1 / (R0 + Z1)) iIn
  · rfl
  · calc iIn
      _ = 1 * iIn := (p186j_nof_one_mul iIn).symm
      _ = ((R0 + Z1) / (R0 + Z1)) * iIn := by rw [← p186j_nof_div_self hsum]
      _ = ((Z1 + R0) / (R0 + Z1)) * iIn := by rw [NonOrderedField.add_comm R0 Z1]
      _ = (Z1 / (R0 + Z1) + R0 / (R0 + Z1)) * iIn := by
        rw [p186j_nof_add_div Z1 R0 (R0 + Z1)]
      _ = (Z1 / (R0 + Z1)) * iIn + (R0 / (R0 + Z1)) * iIn :=
        NonOrderedField.right_distrib _ _ iIn
  · exact (p186j_nof_add_zero ((Z1 / (R0 + Z1)) * iIn)).symm
  · exact p186j_nof_add_zero ((R0 / (R0 + Z1)) * iIn)

/-! ### 3. Theorem `T186.46` — Declarative Circuit Specification Category & One-Shot Stock Compiler E-Functor -/

/-- **Theorem 186.46 (`m186_declarative_circuit_spec_ecategory_and_oneshot_stock_compiler_efunctor`)**:
    Constructs the Setoid-enriched Declarative Matched-Circuit Specification Category `m186j_SpecECat F`
    and Synthesized COTS Stock Network Category `m186j_StockNetECat F`, together with the `O(1)`
    zero-iteration deterministic stock compiler `m186j_compileStockFunctor`, proving:
    (1) `map_id` with exact zero-cost feedthrough `(zBridge = 0, bomCost = 0, sMat = scatterId)`,
    (2) `map_comp` (`Compile(S2 ∘ S1) ≈ Compile(S2) ∘ Compile(S1)`) with zero-reflection matched
        Redheffer cascade `s11 = 0, s22 = 0, s21 = s2.gain * s1.gain, bomCost = b1 + b2`,
    (3) Setoid congruence compatibility `f ≈ g → Compile(f) ≈ Compile(g)`,
    (4) Exact Zobel–Boucherot constant-resistance duality `zBridge * zShunt = sq R0` for every
        non-degenerate stage (`R0 ≠ 0`, `s.gain ≠ 0`, `s.gain ≠ 1`), and
    (5) Functorial preservation of `m177_EIso` across the one-go compiler! -/
theorem m186_declarative_circuit_spec_ecategory_and_oneshot_stock_compiler_efunctor
    {F : Type u} [OrderedField F] [DecidableEq F] :
    (∀ R0 : F,
      (m186j_StockNetECat F).equiv
        ((m186j_compileStockFunctor F).map ((m186j_SpecECat F).id R0))
        ((m186j_StockNetECat F).id ((m186j_compileStockFunctor F).obj R0)) ∧
      (m186j_compileStockMap R0 (m186j_specId F)).zBridge = 0 ∧
      (m186j_compileStockMap R0 (m186j_specId F)).bomCost = 0) ∧
    (∀ {R0 R1 R2 : F} (s1 : (m186j_SpecECat F).Hom R0 R1) (s2 : (m186j_SpecECat F).Hom R1 R2),
      (m186j_StockNetECat F).equiv
        ((m186j_compileStockFunctor F).map ((m186j_SpecECat F).comp s1 s2))
        ((m186j_StockNetECat F).comp
          ((m186j_compileStockFunctor F).map s1)
          ((m186j_compileStockFunctor F).map s2)) ∧
      ((m186j_compileStockFunctor F).map ((m186j_SpecECat F).comp s1 s2)).sMat.s11 = 0 ∧
      ((m186j_compileStockFunctor F).map ((m186j_SpecECat F).comp s1 s2)).sMat.s22 = 0 ∧
      ((m186j_compileStockFunctor F).map ((m186j_SpecECat F).comp s1 s2)).sMat.s21 =
        s2.gain * s1.gain ∧
      ((m186j_compileStockFunctor F).map ((m186j_SpecECat F).comp s1 s2)).bomCost =
        s1.bomBudget + s2.bomBudget) ∧
    (∀ {R0 R1 : F} {f g : (m186j_SpecECat F).Hom R0 R1},
      (m186j_SpecECat F).equiv f g →
      (m186j_StockNetECat F).equiv
        ((m186j_compileStockFunctor F).map f)
        ((m186j_compileStockFunctor F).map g)) ∧
    (∀ (R0 : F) (s : m186j_SpecHom F),
      R0 ≠ 0 → s.gain ≠ 0 → s.gain ≠ 1 →
      (m186j_compileStockMap R0 s).zBridge * (m186j_compileStockMap R0 s).zShunt = sq R0) ∧
    (∀ {R0 R1 : F} (e : m177_EIso (m186j_SpecECat F) R0 R1),
      (m186j_StockNetECat F).equiv
        ((m186j_StockNetECat F).comp
          ((m186j_compileStockFunctor F).map e.hom)
          ((m186j_compileStockFunctor F).map e.inv))
        ((m186j_StockNetECat F).id ((m186j_compileStockFunctor F).obj R0)) ∧
      (m186j_StockNetECat F).equiv
        ((m186j_StockNetECat F).comp
          ((m186j_compileStockFunctor F).map e.inv)
          ((m186j_compileStockFunctor F).map e.hom))
        ((m186j_StockNetECat F).id ((m186j_compileStockFunctor F).obj R1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R0
    have h10 : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
    refine ⟨(m186j_compileStockFunctor F).map_id R0, ?_, ?_⟩
    · unfold m186j_compileStockMap m186j_specId
      dsimp only
      rw [if_neg h10, if_pos rfl]
    · exact p186j_compileStockMap_bomCost R0 (m186j_specId F)
  · intro R0 R1 R2 s1 s2
    refine ⟨(m186j_compileStockFunctor F).map_comp s1 s2, ?_, ?_, ?_, ?_⟩
    · show (m186j_compileStockMap R0 (m186j_specComp s1 s2)).sMat.s11 = 0
      rw [p186j_compileStockMap_sMat]
    · show (m186j_compileStockMap R0 (m186j_specComp s1 s2)).sMat.s22 = 0
      rw [p186j_compileStockMap_sMat]
    · show (m186j_compileStockMap R0 (m186j_specComp s1 s2)).sMat.s21 = s2.gain * s1.gain
      rw [p186j_compileStockMap_sMat]; rfl
    · show (m186j_compileStockMap R0 (m186j_specComp s1 s2)).bomCost = s1.bomBudget + s2.bomBudget
      rw [p186j_compileStockMap_bomCost]; rfl
  · intro R0 R1 f g hfg
    exact (m186j_compileStockFunctor F).map_congr hfg
  · intro R0 s hR0 hgain hne1
    have ⟨hzb, hzs⟩ := p186j_compileStockMap_zBridge_ne R0 s hgain hne1
    rw [hzb, hzs]
    have h1mg : (1 : F) - s.gain ≠ 0 := by
      intro h0
      have heq : (1 : F) = s.gain := NonOrderedField.sub_eq_zero_iff.mp h0
      exact hne1 heq.symm
    have hnum : R0 * (1 - s.gain) ≠ 0 := NonOrderedField.mul_ne_zero hR0 h1mg
    have hz1 : (R0 * (1 - s.gain)) / s.gain ≠ 0 := by
      rw [NonOrderedField.div_def]
      have hinv : NonOrderedField.inv s.gain ≠ 0 := by
        intro hi0
        have h10 : (1 : F) = 0 := by
          calc (1 : F)
            _ = s.gain * NonOrderedField.inv s.gain := (p186j_nof_mul_inv_cancel hgain).symm
            _ = s.gain * 0 := by rw [hi0]
            _ = 0 := mul_zero s.gain
        exact NonOrderedField.one_ne_zero h10
      exact NonOrderedField.mul_ne_zero hnum hinv
    exact NonOrderedField.mul_div_cancel_left (sq R0) hz1
  · intro R0 R1 e
    exact m177_efunctor_preserves_eiso (m186j_compileStockFunctor F) e

/-! ### 4. Theorem `T186.47` — Zero-Iteration First-Pass Stock Compiler Soundness -/

/-- **Theorem 186.47 (`m186_oneshot_compiler_soundness_zero_iteration_exact_realization_theorem`)**:
    For any characteristic port impedance `R0 > 0`, target matched transfer specification
    `0 < g_spec < 1`, single COTS stock unit `R_stock > 0`, and positive rational representation
    `(R0 * (1 - g_spec)) / g_spec = (pF / qF) * R_stock` (`pF > 0, qF > 0`), the one-go closed-form
    assignments `Z1 = m186j_compileBridgeZ pF qF R_stock` and `Z2 = m186j_compileShuntZ pF qF R0 R_stock`
    satisfy on Pass 1 (`0` iterations, `0` SPICE simulation loops):
    (a) Exact Boucherot constant-resistance duality `Z1 * Z2 = sq R0`,
    (b) Exact Pass-1 input impedance matching `m186j_nofBridgedTZin R0 Z1 Z2 = R0` (zero reflection),
    (c) Exact Pass-1 transfer hit `R0 / (R0 + Z1) = g_spec` and full 3-node/5-branch KCL+Ohm
        satisfaction `m186j_isBridgedTSolution R0 Z1 Z2 (m186j_solveBridgedT R0 Z1 iIn)` with
        `st.vIn / st.iIn = R0` and `st.vOut / st.vIn = g_spec` for every nonzero drive `iIn ≠ 0`, and
    (d) Strict physical passivity `0 < Z1 ∧ 0 < Z2`! -/
theorem m186_oneshot_compiler_soundness_zero_iteration_exact_realization_theorem
    {F : Type u} [OrderedField F]
    (R0 g_spec R_stock pF qF : F)
    (hR0 : (0 : F) < R0)
    (hg_pos : (0 : F) < g_spec)
    (hg_lt1 : g_spec < 1)
    (hR_stock : (0 : F) < R_stock)
    (hp : (0 : F) < pF)
    (hq : (0 : F) < qF)
    (hrat : (R0 * (1 - g_spec)) / g_spec = (pF / qF) * R_stock) :
    let Z1 : F := m186j_compileBridgeZ pF qF R_stock
    let Z2 : F := m186j_compileShuntZ pF qF R0 R_stock
    Z1 * Z2 = sq R0 ∧
    m186j_nofBridgedTZin R0 Z1 Z2 = R0 ∧
    R0 / (R0 + Z1) = g_spec ∧
    (∀ iIn : F, iIn ≠ 0 →
      let st := m186j_solveBridgedT R0 Z1 iIn
      m186j_isBridgedTSolution R0 Z1 Z2 st ∧
      st.vIn / st.iIn = R0 ∧
      st.vOut / st.vIn = R0 / (R0 + Z1) ∧
      st.vOut / st.vIn = g_spec) ∧
    ((0 : F) < Z1 ∧ (0 : F) < Z2) := by
  dsimp only
  have hR0_ne : R0 ≠ 0 := ne_of_gt hR0
  have hg_ne : g_spec ≠ 0 := ne_of_gt hg_pos
  have hRs_ne : R_stock ≠ 0 := ne_of_gt hR_stock
  have hp_ne : pF ≠ 0 := ne_of_gt hp
  have hq_ne : qF ≠ 0 := ne_of_gt hq
  have h1mg_pos : (0 : F) < 1 - g_spec := p186j_sub_pos_of_lt hg_lt1
  have hZ1_pos : (0 : F) < m186j_compileBridgeZ pF qF R_stock := by
    unfold m186j_compileBridgeZ
    rw [← hrat]
    exact p186j_div_pos (OrderedField.mul_pos hR0 h1mg_pos) hg_pos
  have hsqR0_pos : (0 : F) < sq R0 := sq_pos_of_ne_zero hR0_ne
  have hZ2_pos : (0 : F) < m186j_compileShuntZ pF qF R0 R_stock :=
    OrderedField.mul_pos (p186j_div_pos hq hp) (p186j_div_pos hsqR0_pos hR_stock)
  have hdual : m186j_compileBridgeZ pF qF R_stock * m186j_compileShuntZ pF qF R0 R_stock = sq R0 := by
    unfold m186j_compileBridgeZ m186j_compileShuntZ
    have hratios : (pF / qF) * (qF / pF) = 1 := by
      calc (pF / qF) * (qF / pF)
        _ = (pF * qF) / (qF * pF) := p186j_nof_div_mul_div pF qF hq_ne hp_ne
        _ = (pF * qF) / (pF * qF) := by rw [mul_comm qF pF]
        _ = 1 := p186j_nof_div_self (NonOrderedField.mul_ne_zero hp_ne hq_ne)
    calc ((pF / qF) * R_stock) * ((qF / pF) * (sq R0 / R_stock))
      _ = ((pF / qF) * (qF / pF)) * (R_stock * (sq R0 / R_stock)) :=
        NonOrderedField.mul_mul_mul_comm (pF / qF) R_stock (qF / pF) (sq R0 / R_stock)
      _ = 1 * sq R0 := by rw [hratios, NonOrderedField.mul_div_cancel_left (sq R0) hRs_ne]
      _ = sq R0 := one_mul (sq R0)
  have hden_pos :
      (0 : F) < m186j_bridgedTNodeExpr R0
        (m186j_compileBridgeZ pF qF R_stock) (m186j_compileShuntZ pF qF R0 R_stock) := by
    unfold m186j_bridgedTNodeExpr
    dsimp only
    have h3sq : (0 : F) < R0 * R0 + R0 * R0 + R0 * R0 :=
      add_pos (add_pos hsqR0_pos hsqR0_pos) hsqR0_pos
    have hmid : (0 : F) < (R0 + R0) *
        (m186j_compileBridgeZ pF qF R_stock + m186j_compileShuntZ pF qF R0 R_stock) :=
      OrderedField.mul_pos (add_pos hR0 hR0) (add_pos hZ1_pos hZ2_pos)
    have hprod : (0 : F) <
        m186j_compileBridgeZ pF qF R_stock * m186j_compileShuntZ pF qF R0 R_stock :=
      OrderedField.mul_pos hZ1_pos hZ2_pos
    exact add_pos (add_pos h3sq hmid) hprod
  have hzin :
      m186j_nofBridgedTZin R0
        (m186j_compileBridgeZ pF qF R_stock) (m186j_compileShuntZ pF qF R0 R_stock) = R0 := by
    have hdual_nof :
        m186j_compileBridgeZ pF qF R_stock * m186j_compileShuntZ pF qF R0 R_stock =
        NonOrderedField.sq R0 := hdual
    exact p186j_bridgedT_zin_eq_r0 R0
      (m186j_compileBridgeZ pF qF R_stock) (m186j_compileShuntZ pF qF R0 R_stock)
      hdual_nof (ne_of_gt hden_pos)
  have hsum_pos : (0 : F) < R0 + m186j_compileBridgeZ pF qF R_stock := add_pos hR0 hZ1_pos
  have hsum_ne : R0 + m186j_compileBridgeZ pF qF R_stock ≠ 0 := ne_of_gt hsum_pos
  have hsum_eq : R0 + m186j_compileBridgeZ pF qF R_stock = R0 / g_spec := by
    unfold m186j_compileBridgeZ
    rw [← hrat]
    calc R0 + (R0 * (1 - g_spec)) / g_spec
      _ = (R0 * g_spec) / g_spec + (R0 * (1 - g_spec)) / g_spec := by
        rw [NonOrderedField.mul_div_cancel_right R0 hg_ne]
      _ = (R0 * g_spec + R0 * (1 - g_spec)) / g_spec :=
        (p186j_nof_add_div (R0 * g_spec) (R0 * (1 - g_spec)) g_spec).symm
      _ = (R0 * (g_spec + (1 - g_spec))) / g_spec := by rw [← mul_add]
      _ = (R0 * 1) / g_spec := by
        have hg1 : g_spec + (1 - g_spec) = 1 := by
          calc g_spec + (1 - g_spec)
            _ = (1 - g_spec) + g_spec := add_comm g_spec (1 - g_spec)
            _ = (1 + (-g_spec)) + g_spec := by rw [sub_eq_add_neg]
            _ = 1 + ((-g_spec) + g_spec) := add_assoc 1 (-g_spec) g_spec
            _ = 1 + 0 := by rw [neg_add_cancel]
            _ = 1 := add_zero 1
        rw [hg1]
      _ = R0 / g_spec := by rw [mul_one]
  have hgain_hit : R0 / (R0 + m186j_compileBridgeZ pF qF R_stock) = g_spec := by
    apply Eq.symm
    apply (NonOrderedField.eq_div_iff_mul_eq hsum_ne).mpr
    rw [hsum_eq, p186j_nof_div_mul_eq_mul_div, NonOrderedField.mul_div_cancel_right R0 hg_ne]
  refine ⟨hdual, hzin, hgain_hit, ?_, ⟨hZ1_pos, hZ2_pos⟩⟩
  intro iIn hiIn
  have hsol : m186j_isBridgedTSolution R0
      (m186j_compileBridgeZ pF qF R_stock)
      (m186j_compileShuntZ pF qF R0 R_stock)
      (m186j_solveBridgedT R0 (m186j_compileBridgeZ pF qF R_stock) iIn) :=
    p186j_solveBridgedT_is_solution R0
      (m186j_compileBridgeZ pF qF R_stock) (m186j_compileShuntZ pF qF R0 R_stock)
      iIn hdual hsum_ne
  have hvin_div :
      (m186j_solveBridgedT R0 (m186j_compileBridgeZ pF qF R_stock) iIn).vIn /
      (m186j_solveBridgedT R0 (m186j_compileBridgeZ pF qF R_stock) iIn).iIn = R0 := by
    unfold m186j_solveBridgedT
    dsimp only
    exact NonOrderedField.mul_div_cancel_right R0 hiIn
  have hvout_ratio :
      (m186j_solveBridgedT R0 (m186j_compileBridgeZ pF qF R_stock) iIn).vOut /
      (m186j_solveBridgedT R0 (m186j_compileBridgeZ pF qF R_stock) iIn).vIn =
      R0 / (R0 + m186j_compileBridgeZ pF qF R_stock) := by
    unfold m186j_solveBridgedT
    dsimp only
    have hvin_ne : R0 * iIn ≠ 0 := NonOrderedField.mul_ne_zero hR0_ne hiIn
    calc (R0 * ((R0 / (R0 + m186j_compileBridgeZ pF qF R_stock)) * iIn)) / (R0 * iIn)
      _ = ((R0 / (R0 + m186j_compileBridgeZ pF qF R_stock)) * (R0 * iIn)) / (R0 * iIn) := by
        have hswap :
            R0 * ((R0 / (R0 + m186j_compileBridgeZ pF qF R_stock)) * iIn) =
            (R0 / (R0 + m186j_compileBridgeZ pF qF R_stock)) * (R0 * iIn) := by
          calc R0 * ((R0 / (R0 + m186j_compileBridgeZ pF qF R_stock)) * iIn)
            _ = (R0 * (R0 / (R0 + m186j_compileBridgeZ pF qF R_stock))) * iIn :=
              (mul_assoc R0 _ iIn).symm
            _ = ((R0 / (R0 + m186j_compileBridgeZ pF qF R_stock)) * R0) * iIn := by
              rw [mul_comm R0 (R0 / (R0 + m186j_compileBridgeZ pF qF R_stock))]
            _ = (R0 / (R0 + m186j_compileBridgeZ pF qF R_stock)) * (R0 * iIn) :=
              mul_assoc _ R0 iIn
        rw [hswap]
      _ = R0 / (R0 + m186j_compileBridgeZ pF qF R_stock) :=
        NonOrderedField.mul_div_cancel_right _ hvin_ne
  exact ⟨hsol, hvin_div, hvout_ratio, Eq.trans hvout_ratio hgain_hit⟩

/-! ### 5. Theorem `T186.48` — Certified Out-of-the-Box Benchtop Error Budget Composition -/

/-- **Theorem 186.48 (`m186_certified_out_of_the_box_benchtop_error_budget_composition_theorem`)**:
    Proves the Out-of-the-Box Total Hardware Error Certificate over `[OrderedField F]`:
    (1) Exact ESR pre-absorption (`R_pad = R0 - r_raw` for `r_raw < R0`) satisfies `0 < R_pad` and
        zero residual `(r_raw + R_pad) - R0 = 0` (`e_esr = 0`),
    (2) Exact single-SKU Euclidean Cauer quantization satisfies zero quantization residual
        `(a * R_stock + (r / q) * R_stock) - (((a * q + r) / q) * R_stock) = 0` (`e_quant = 0`),
    (3) Stationary-point power-transfer mismatch under arbitrary component tolerance deviation
        `-δ ≤ δ_s ≤ δ` (`0 ≤ δ < 1`) satisfies `1 - (4 * (1 + δ_s)) / sq (2 + δ_s) = sq δ_s / sq (2 + δ_s)`
        and `0 ≤ 1 - (4 * (1 + δ_s)) / sq (2 + δ_s) ≤ sq δ`, and
    (4) Across any `M`-stage compiled COTS cascade with `e_esr = 0`, `e_quant = 0`, and
        `0 ≤ Δ_err k ≤ c k * sq δ`, total end-to-end deviation satisfies
        `0 ≤ e_esr + e_quant + finSum M Δ_err ≤ (finSum M c) * sq δ`, certifying first-power-on
        benchtop compliance `e_esr + e_quant + finSum M Δ_err ≤ ε_spec` whenever
        `(finSum M c) * sq δ ≤ ε_spec` without Monte-Carlo SPICE loops! -/
theorem m186_certified_out_of_the_box_benchtop_error_budget_composition_theorem
    {F : Type u} [OrderedField F] :
    (∀ {R0 r_raw : F}, r_raw < R0 →
      let R_pad : F := R0 - r_raw
      (0 : F) < R_pad ∧ (r_raw + R_pad) - R0 = 0) ∧
    (∀ (a q r R_stock : F), q ≠ 0 →
      (a * R_stock + (r / q) * R_stock) - (((a * q + r) / q) * R_stock) = 0) ∧
    (∀ {δ δ_s : F}, (0 : F) ≤ δ → δ < 1 → -δ ≤ δ_s → δ_s ≤ δ →
      1 - (4 * (1 + δ_s)) / sq (2 + δ_s) = sq δ_s / sq (2 + δ_s) ∧
      (0 : F) ≤ 1 - (4 * (1 + δ_s)) / sq (2 + δ_s) ∧
      1 - (4 * (1 + δ_s)) / sq (2 + δ_s) ≤ sq δ) ∧
    (∀ (M : Nat) (e_esr e_quant δ ε_spec : F) (Δ_err c : Fin M → F),
      e_esr = 0 → e_quant = 0 →
      (∀ k : Fin M, (0 : F) ≤ Δ_err k ∧ Δ_err k ≤ c k * sq δ) →
      ((0 : F) ≤ e_esr + e_quant + finSum M Δ_err ∧
       e_esr + e_quant + finSum M Δ_err ≤ (finSum M c) * sq δ ∧
       ((finSum M c) * sq δ ≤ ε_spec → e_esr + e_quant + finSum M Δ_err ≤ ε_spec))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R0 r_raw hlt
    dsimp only
    constructor
    · exact p186j_sub_pos_of_lt hlt
    · have hsum : r_raw + (R0 - r_raw) = R0 := by
        calc r_raw + (R0 - r_raw)
          _ = (R0 - r_raw) + r_raw := add_comm r_raw (R0 - r_raw)
          _ = (R0 + (-r_raw)) + r_raw := by rw [sub_eq_add_neg]
          _ = R0 + ((-r_raw) + r_raw) := add_assoc R0 (-r_raw) r_raw
          _ = R0 + 0 := by rw [neg_add_cancel]
          _ = R0 := add_zero R0
      rw [hsum, sub_self]
  · intro a q r R_stock hq
    have heq : a * R_stock + (r / q) * R_stock = ((a * q + r) / q) * R_stock := by
      calc a * R_stock + (r / q) * R_stock
        _ = (a + r / q) * R_stock := (add_mul a (r / q) R_stock).symm
        _ = ((a * q) / q + r / q) * R_stock := by
          rw [NonOrderedField.mul_div_cancel_right a hq]
        _ = ((a * q + r) / q) * R_stock := by rw [← p186j_nof_add_div (a * q) r q]
    rw [heq, sub_self]
  · intro δ δ_s _hδ0 hδ1 hlo hhi
    have h_gt_neg1 : -(1 : F) < δ_s := by
      have hneg1_lt : -(1 : F) < -δ := by
        have h1 := OrderedField.add_lt_add_left hδ1 ((-1) + (-δ))
        have hlhs : ((-1 : F) + (-δ)) + δ = -1 := by
          rw [add_assoc (-1) (-δ) δ, neg_add_cancel, add_zero]
        have hrhs : ((-1 : F) + (-δ)) + 1 = -δ := by
          rw [add_comm (-1) (-δ), add_assoc (-δ) (-1) 1, neg_add_cancel, add_zero]
        rw [hlhs, hrhs] at h1
        exact h1
      exact p186j_lt_of_lt_of_le hneg1_lt hlo
    have h_one_lt_2pd : (1 : F) < 2 + δ_s := by
      have h1 := OrderedField.add_lt_add_left h_gt_neg1 2
      have h2m1 : (2 : F) + (-1) = 1 := by
        calc (1 : F) + 1 + (-1)
          _ = 1 + (1 + (-1)) := add_assoc 1 1 (-1)
          _ = 1 + 0 := by rw [add_neg_cancel]
          _ = 1 := add_zero 1
      rw [h2m1] at h1
      exact h1
    have h_2pd_pos : (0 : F) < 2 + δ_s := OrderedField.lt_trans OrderedField.zero_lt_one h_one_lt_2pd
    have h_sq_den_pos : (0 : F) < sq (2 + δ_s) := sq_pos_of_ne_zero (ne_of_gt h_2pd_pos)
    have h_sq_den_ne : sq (2 + δ_s) ≠ 0 := ne_of_gt h_sq_den_pos
    have h_poly : sq (2 + δ_s) - 4 * (1 + δ_s) = sq δ_s := by
      unfold sq
      have hexp1 : (2 + δ_s) * (2 + δ_s) = (4 + 4 * δ_s) + δ_s * δ_s := by
        calc (2 + δ_s) * (2 + δ_s)
          _ = (2 + δ_s) * 2 + (2 + δ_s) * δ_s := mul_add (2 + δ_s) 2 δ_s
          _ = (2 * 2 + δ_s * 2) + (2 * δ_s + δ_s * δ_s) := by
            rw [add_mul 2 δ_s 2, add_mul 2 δ_s δ_s]
          _ = (4 + 2 * δ_s) + (2 * δ_s + δ_s * δ_s) := by
            rw [p186j_two_mul_two, mul_comm δ_s 2]
          _ = (4 + (2 * δ_s + 2 * δ_s)) + δ_s * δ_s := by
            rw [← add_assoc (4 + 2 * δ_s) (2 * δ_s) (δ_s * δ_s),
                add_assoc 4 (2 * δ_s) (2 * δ_s)]
          _ = (4 + 4 * δ_s) + δ_s * δ_s := by
            have h2p2 : 2 * δ_s + 2 * δ_s = 4 * δ_s := by
              rw [← add_mul 2 2 δ_s]
              rfl
            rw [h2p2]
      have hexp2 : (4 : F) * (1 + δ_s) = 4 + 4 * δ_s := by
        rw [mul_add, mul_one]
      rw [hexp1, hexp2, add_comm (4 + 4 * δ_s) (δ_s * δ_s),
          sub_eq_add_neg, add_assoc (δ_s * δ_s) (4 + 4 * δ_s) (-(4 + 4 * δ_s)),
          add_neg_cancel, add_zero]
    have h_ident : 1 - (4 * (1 + δ_s)) / sq (2 + δ_s) = sq δ_s / sq (2 + δ_s) := by
      calc (1 : F) - (4 * (1 + δ_s)) / sq (2 + δ_s)
        _ = sq (2 + δ_s) / sq (2 + δ_s) - (4 * (1 + δ_s)) / sq (2 + δ_s) := by
          rw [p186j_nof_div_self h_sq_den_ne]
        _ = (sq (2 + δ_s) - 4 * (1 + δ_s)) / sq (2 + δ_s) :=
          (p186j_nof_sub_div (sq (2 + δ_s)) (4 * (1 + δ_s)) (sq (2 + δ_s))).symm
        _ = sq δ_s / sq (2 + δ_s) := by rw [h_poly]
    have h_nonneg : (0 : F) ≤ 1 - (4 * (1 + δ_s)) / sq (2 + δ_s) := by
      rw [h_ident]
      exact p186j_div_nonneg (sq_nonneg δ_s) h_sq_den_pos
    have h_sq_le : sq δ_s ≤ sq δ := by
      have hfactor : sq δ - sq δ_s = (δ - δ_s) * (δ + δ_s) := by
        unfold sq
        calc δ * δ - δ_s * δ_s
          _ = (δ * δ - δ_s * δ) + (δ_s * δ - δ_s * δ_s) :=
            (sub_add_sub_cancel (δ * δ) (δ_s * δ) (δ_s * δ_s)).symm
          _ = (δ - δ_s) * δ + δ_s * (δ - δ_s) := by
            rw [← sub_mul δ δ_s δ, ← mul_sub δ_s δ δ_s]
          _ = (δ - δ_s) * δ + (δ - δ_s) * δ_s := by rw [mul_comm δ_s (δ - δ_s)]
          _ = (δ - δ_s) * (δ + δ_s) := (mul_add (δ - δ_s) δ δ_s).symm
      have h1 : (0 : F) ≤ δ - δ_s := p186j_sub_nonneg_of_le hhi
      have h2 : (0 : F) ≤ δ + δ_s := by
        have hsum := p186j_add_le_add (le_refl δ) hlo
        rw [add_neg_cancel] at hsum
        exact hsum
      apply p186j_le_of_sub_nonneg
      rw [hfactor]
      exact p186j_mul_nonneg h1 h2
    have h_one_le_sq_den : (1 : F) ≤ sq (2 + δ_s) := by
      have hsubpos : (0 : F) < (2 + δ_s) - 1 := p186j_sub_pos_of_lt h_one_lt_2pd
      have hsumpos : (0 : F) < (2 + δ_s) + 1 := add_pos h_2pd_pos OrderedField.zero_lt_one
      have hprod : (0 : F) < ((2 + δ_s) - 1) * ((2 + δ_s) + 1) :=
        OrderedField.mul_pos hsubpos hsumpos
      have hdiff : ((2 + δ_s) - 1) * ((2 + δ_s) + 1) = sq (2 + δ_s) - 1 := by
        unfold sq
        calc ((2 + δ_s) - 1) * ((2 + δ_s) + 1)
          _ = ((2 + δ_s) - 1) * (2 + δ_s) + ((2 + δ_s) - 1) * 1 :=
            mul_add ((2 + δ_s) - 1) (2 + δ_s) 1
          _ = ((2 + δ_s) * (2 + δ_s) - (2 + δ_s)) + ((2 + δ_s) - 1) := by
            rw [sub_mul (2 + δ_s) 1 (2 + δ_s), one_mul, mul_one]
          _ = (2 + δ_s) * (2 + δ_s) - 1 :=
            sub_add_sub_cancel ((2 + δ_s) * (2 + δ_s)) (2 + δ_s) 1
      rw [hdiff] at hprod
      exact le_of_lt (p186j_lt_of_sub_pos hprod)
    have h_upper : 1 - (4 * (1 + δ_s)) / sq (2 + δ_s) ≤ sq δ := by
      rw [h_ident]
      apply p186j_div_le_of_le_mul h_sq_den_pos
      have hmul : sq δ ≤ sq δ * sq (2 + δ_s) := by
        apply p186j_le_of_sub_nonneg
        have hf : sq δ * sq (2 + δ_s) - sq δ = sq δ * (sq (2 + δ_s) - 1) := by
          calc sq δ * sq (2 + δ_s) - sq δ
            _ = sq δ * sq (2 + δ_s) - sq δ * 1 := by rw [mul_one]
            _ = sq δ * (sq (2 + δ_s) - 1) := (mul_sub (sq δ) (sq (2 + δ_s)) 1).symm
        rw [hf]
        exact p186j_mul_nonneg (sq_nonneg δ) (p186j_sub_nonneg_of_le h_one_le_sq_den)
      exact p186j_le_trans h_sq_le hmul
    exact ⟨h_ident, h_nonneg, h_upper⟩
  · intro M e_esr e_quant δ ε_spec Δ_err c hesr hquant hstage
    rw [hesr, hquant, add_zero, zero_add]
    have hnn : (0 : F) ≤ finSum M Δ_err :=
      p186j_finSum_nonneg M Δ_err (fun k => (hstage k).1)
    have hbd : finSum M Δ_err ≤ finSum M c * sq δ :=
      p186j_finSum_le_finSum_mul_const M Δ_err c (sq δ) (fun k => (hstage k).2)
    exact ⟨hnn, hbd, fun hspec => p186j_le_trans hbd hspec⟩

/-! ### 6. Theorem `T186.49` — Universal `m177_FieldHom` Base-Change Synthesis Across `F`, `ComplexExt F` & `GF5` -/

private theorem p186j_fieldHom_map_div
    {K : Type u} [NonOrderedField K] {L : Type v} [NonOrderedField L]
    (φ : m177_FieldHom K L) (a : K) {b : K} (hb : b ≠ 0) :
    φ.toFun (a / b) = φ.toFun a / φ.toFun b := by
  have hbase := m177_fieldHom_preserves_neg_sub_nonzero_and_inv φ
  rw [NonOrderedField.div_def, φ.map_mul, hbase.2.2.2 hb, ← NonOrderedField.div_def]

/-- **Theorem 186.49 (`m186_base_change_universal_synthesis_across_ordered_complex_and_gf5_fields`)**:
    Proves Categorical Base-Change Universality of One-Shot Stock Circuit Synthesis:
    along ANY field homomorphism `φ : m177_FieldHom K L` between arbitrary `[NonOrderedField]`s
    (instantiated simultaneously to `m186j_idFieldHom F` on `[OrderedField F]`,
    `m186j_ofRealFieldHom F` into `ComplexExt F`, and `m186j_gf5IdFieldHom` / `m177_gf5PrimeMap` on `GF5`),
    every division-safe compiled stock circuit law commutes functorially with `φ`:
    (1) Zobel–Boucherot constant-resistance duality `Z1 * Z2 = R0²`,
    (2) Terminated Bridged-T nodal denominator `m186j_bridgedTNodeExpr`, driving-point input impedance
        `m186j_nofBridgedTZin` (`= φ(R0)` under duality), and constant-resistance rational expression
        `(R0 * (R0 + Z1 + (Z2 + Z2)) + Z1 * Z2) / (R0 + Z1 + (Z2 + Z2))`,
    (3) Full 3-node, 5-branch Bridged-T KCL/KVL/Ohm physical solution `m186j_isBridgedTSolution`,
    (4) Self-dual Wheatstone bridge balance `W1 * W4 = W2 * W3`,
    (5) General and matched Redheffer 2-port cascade transfer `(S1 ⋆ S2).s21`, and
    (6) Concrete three-field instantiations including the discrete Galois `GF5` Bridged-T witness
        `(R0, Z1, Z2) = (GF5.z1, GF5.z2, GF5.z3)` with `Z1 * Z2 = R0²`, `nodeExpr = GF5.z4 ≠ GF5.z0`,
        and `m186j_nofBridgedTZin GF5.z1 GF5.z2 GF5.z3 = GF5.z1`! -/
theorem m186_base_change_universal_synthesis_across_ordered_complex_and_gf5_fields
    {K : Type u} [NonOrderedField K] {L : Type v} [NonOrderedField L]
    (φ : m177_FieldHom K L) {F : Type w} [OrderedField F] :
    ((∀ {R0 Z1 Z2 : K}, Z1 * Z2 = NonOrderedField.sq R0 →
        φ.toFun Z1 * φ.toFun Z2 = NonOrderedField.sq (φ.toFun R0)) ∧
     (∀ (R0 Z1 Z2 : K),
        φ.toFun (m186j_bridgedTNodeExpr R0 Z1 Z2) =
          m186j_bridgedTNodeExpr (φ.toFun R0) (φ.toFun Z1) (φ.toFun Z2) ∧
        (m186j_bridgedTNodeExpr R0 Z1 Z2 ≠ 0 →
          m186j_bridgedTNodeExpr (φ.toFun R0) (φ.toFun Z1) (φ.toFun Z2) ≠ 0 ∧
          φ.toFun (m186j_nofBridgedTZin R0 Z1 Z2) =
            m186j_nofBridgedTZin (φ.toFun R0) (φ.toFun Z1) (φ.toFun Z2) ∧
          (Z1 * Z2 = NonOrderedField.sq R0 →
            m186j_nofBridgedTZin (φ.toFun R0) (φ.toFun Z1) (φ.toFun Z2) = φ.toFun R0))) ∧
     (∀ (R0 Z1 Z2 : K), R0 + Z1 + (Z2 + Z2) ≠ 0 →
        φ.toFun ((R0 * (R0 + Z1 + (Z2 + Z2)) + Z1 * Z2) / (R0 + Z1 + (Z2 + Z2))) =
          (φ.toFun R0 * (φ.toFun R0 + φ.toFun Z1 + (φ.toFun Z2 + φ.toFun Z2)) +
            φ.toFun Z1 * φ.toFun Z2) /
          (φ.toFun R0 + φ.toFun Z1 + (φ.toFun Z2 + φ.toFun Z2))) ∧
     (∀ {R0 Z1 Z2 : K} {st : m186j_BridgedTState K},
        m186j_isBridgedTSolution R0 Z1 Z2 st →
        m186j_isBridgedTSolution (φ.toFun R0) (φ.toFun Z1) (φ.toFun Z2)
          (m186j_mapBridgedTState φ st)) ∧
     (∀ {W1 W2 W3 W4 : K}, W1 * W4 = W2 * W3 →
        φ.toFun W1 * φ.toFun W4 = φ.toFun W2 * φ.toFun W3) ∧
     (∀ (S1 S2 : m186j_Scatter2Port K), (1 : K) - S1.s22 * S2.s11 ≠ 0 →
        φ.toFun (m186j_redhefferStar S1 S2).s21 =
          (m186j_redhefferStar (m186j_mapScatter φ S1) (m186j_mapScatter φ S2)).s21)) ∧
    ((∀ x : F, (m186j_idFieldHom F).toFun x = x ∧
               (m186j_ofRealFieldHom F).toFun x = ComplexExt.ofReal x) ∧
     (∀ g : GF5, m186j_gf5IdFieldHom.toFun g = g) ∧
     (GF5.z2 * GF5.z3 = NonOrderedField.sq GF5.z1 ∧
      m186j_bridgedTNodeExpr GF5.z1 GF5.z2 GF5.z3 = GF5.z4 ∧
      m186j_bridgedTNodeExpr GF5.z1 GF5.z2 GF5.z3 ≠ GF5.z0 ∧
      m186j_nofBridgedTZin GF5.z1 GF5.z2 GF5.z3 = GF5.z1)) := by
  have hbase := m177_fieldHom_preserves_neg_sub_nonzero_and_inv φ
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro R0 Z1 Z2 hdual
      unfold NonOrderedField.sq at hdual ⊢
      rw [← φ.map_mul, hdual, φ.map_mul]
    · intro R0 Z1 Z2
      have hnode :
          φ.toFun (m186j_bridgedTNodeExpr R0 Z1 Z2) =
          m186j_bridgedTNodeExpr (φ.toFun R0) (φ.toFun Z1) (φ.toFun Z2) := by
        unfold m186j_bridgedTNodeExpr
        dsimp only
        rw [φ.map_add, φ.map_add, φ.map_add, φ.map_add,
            φ.map_mul, φ.map_mul, φ.map_mul, φ.map_add, φ.map_add]
      refine ⟨hnode, ?_⟩
      intro hden
      have hdenL : m186j_bridgedTNodeExpr (φ.toFun R0) (φ.toFun Z1) (φ.toFun Z2) ≠ 0 := by
        rw [← hnode]
        exact hbase.2.2.1 hden
      have hzin :
          φ.toFun (m186j_nofBridgedTZin R0 Z1 Z2) =
          m186j_nofBridgedTZin (φ.toFun R0) (φ.toFun Z1) (φ.toFun Z2) := by
        unfold m186j_nofBridgedTZin
        dsimp only
        rw [p186j_fieldHom_map_div φ _ hden, hnode,
            φ.map_mul, φ.map_add, φ.map_add, φ.map_mul, φ.map_mul,
            φ.map_add, φ.map_add, φ.map_add, φ.map_add, φ.map_mul]
      refine ⟨hdenL, hzin, ?_⟩
      intro hdual
      have hdualL : φ.toFun Z1 * φ.toFun Z2 = NonOrderedField.sq (φ.toFun R0) := by
        unfold NonOrderedField.sq at hdual ⊢
        rw [← φ.map_mul, hdual, φ.map_mul]
      exact p186j_bridgedT_zin_eq_r0 (φ.toFun R0) (φ.toFun Z1) (φ.toFun Z2) hdualL hdenL
    · intro R0 Z1 Z2 hden
      rw [p186j_fieldHom_map_div φ _ hden,
          φ.map_add, φ.map_mul, φ.map_mul,
          φ.map_add, φ.map_add, φ.map_add]
    · intro R0 Z1 Z2 st hsol
      unfold m186j_isBridgedTSolution at hsol
      unfold m186j_isBridgedTSolution m186j_mapBridgedTState
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hbase.2.1, hsol.1, φ.map_mul]
      · rw [← hbase.2.1, hsol.2.1, φ.map_mul]
      · rw [← hbase.2.1, hsol.2.2.1, φ.map_mul]
      · rw [hsol.2.2.2.1, φ.map_mul]
      · rw [hsol.2.2.2.2.1, φ.map_mul]
      · rw [hsol.2.2.2.2.2.1, φ.map_add]
      · rw [hsol.2.2.2.2.2.2.1, φ.map_add]
      · rw [← φ.map_add, hsol.2.2.2.2.2.2.2]
    · intro W1 W2 W3 W4 hw
      rw [← φ.map_mul, hw, φ.map_mul]
    · intro S1 S2 hden
      unfold m186j_redhefferStar m186j_mapScatter
      dsimp only
      rw [p186j_fieldHom_map_div φ (S2.s21 * S1.s21) hden,
          φ.map_mul, hbase.2.1, φ.map_one, φ.map_mul]
  · refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl, (fun h => by cases h), rfl⟩⟩
    intro g
    cases g <;> rfl

/-! ### 7. Private Helpers for the 8-Pillar Grand Capstone (`T186.50`) -/

private theorem p186j_lossy_lc_esr_preabsorption
    {F : Type u} [OrderedField F] (R0 X : F) (hR0 : (0 : F) < R0) (hX : X ≠ 0) :
    let jX : ComplexExt F := ⟨0, X⟩
    let ZL : ComplexExt F := ComplexExt.ofReal R0 + jX
    let ZC : ComplexExt F := ComplexExt.ofReal R0 + ComplexExt.ofReal (sq R0) / jX
    ZL + ZC ≠ ComplexExt.zero ∧
    (ZL * ZC) / (ZL + ZC) = ComplexExt.ofReal R0 := by
  dsimp only
  have hjX_div :
      ComplexExt.ofReal (sq R0) / (⟨0, X⟩ : ComplexExt F) = ⟨0, -(sq R0 / X)⟩ := by
    change ComplexExt.mul (ComplexExt.ofReal (sq R0)) (ComplexExt.inv ⟨0, X⟩) = ⟨0, -(sq R0 / X)⟩
    unfold ComplexExt.ofReal ComplexExt.inv ComplexExt.normSq ComplexExt.mul
    dsimp only
    have hnorm : sq (0 : F) + sq X = sq X := by
      unfold sq
      rw [mul_zero, zero_add]
    apply ComplexExt.ext
    · dsimp only
      rw [hnorm, p186j_nof_zero_div, mul_zero, zero_mul, sub_self]
    · dsimp only
      rw [hnorm, zero_mul, add_zero]
      calc sq R0 * ((-X) / sq X)
        _ = (sq R0 * (-X)) / sq X := p186j_nof_mul_div_assoc (sq R0) (-X) (sq X)
        _ = (-(sq R0 * X)) / (X * X) := by
          rw [mul_neg (sq R0) X]
          rfl
        _ = ((-sq R0) * X) / (X * X) := by rw [neg_mul (sq R0) X]
        _ = (-sq R0) / X := p186j_nof_div_cancel_right (-sq R0) hX hX
        _ = -(sq R0 / X) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
  have hsum_ne :
      (ComplexExt.ofReal R0 + (⟨0, X⟩ : ComplexExt F)) +
      (ComplexExt.ofReal R0 + ComplexExt.ofReal (sq R0) / (⟨0, X⟩ : ComplexExt F)) ≠
      ComplexExt.zero := by
    rw [hjX_div]
    intro heq
    have hre : ((ComplexExt.ofReal R0 + (⟨0, X⟩ : ComplexExt F)) +
        (ComplexExt.ofReal R0 + (⟨0, -(sq R0 / X)⟩ : ComplexExt F))).re =
        (ComplexExt.zero : ComplexExt F).re := congrArg ComplexExt.re heq
    change (R0 + 0) + (R0 + 0) = 0 at hre
    rw [add_zero] at hre
    exact ne_of_gt (add_pos hR0 hR0) hre
  refine ⟨hsum_ne, ?_⟩
  have hprod :
      (ComplexExt.ofReal R0 + (⟨0, X⟩ : ComplexExt F)) *
      (ComplexExt.ofReal R0 + ComplexExt.ofReal (sq R0) / (⟨0, X⟩ : ComplexExt F)) =
      ComplexExt.ofReal R0 *
      ((ComplexExt.ofReal R0 + (⟨0, X⟩ : ComplexExt F)) +
       (ComplexExt.ofReal R0 + ComplexExt.ofReal (sq R0) / (⟨0, X⟩ : ComplexExt F))) := by
    rw [hjX_div]
    apply ComplexExt.ext
    · change (R0 + 0) * (R0 + 0) - (0 + X) * (0 + (-(sq R0 / X))) =
        R0 * ((R0 + 0) + (R0 + 0)) - 0 * ((0 + X) + (0 + (-(sq R0 / X))))
      rw [add_zero, zero_add, zero_add, zero_mul, sub_zero, mul_neg,
          sub_eq_add_neg, neg_neg, NonOrderedField.mul_div_cancel_left (sq R0) hX,
          mul_add]
      rfl
    · change (R0 + 0) * (0 + (-(sq R0 / X))) + (0 + X) * (R0 + 0) =
        R0 * ((0 + X) + (0 + (-(sq R0 / X)))) + 0 * ((R0 + 0) + (R0 + 0))
      rw [add_zero, zero_add, zero_add, zero_mul, add_zero, mul_add,
          mul_comm X R0, add_comm (R0 * (-(sq R0 / X))) (R0 * X)]
  rw [hprod]
  exact NonOrderedField.mul_div_cancel_right (ComplexExt.ofReal R0) hsum_ne

private theorem p186j_parallelogram_law {F : Type u} [OrderedField F] (a b : F) :
    sq (a + b) + sq (a - b) = 2 * (sq a + sq b) := by
  unfold sq
  have hp : (a + b) * (a + b) = (a * a + b * b) + (a * b + a * b) := by
    calc (a + b) * (a + b)
      _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
      _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
      _ = (a * a + a * b) + (b * b + a * b) := by
        rw [mul_comm b a, add_comm (a * b) (b * b)]
      _ = (a * a + b * b) + (a * b + a * b) := add_add_add_comm _ _ _ _
  have hm : (a - b) * (a - b) = (a * a + b * b) - (a * b + a * b) := by
    calc (a - b) * (a - b)
      _ = (a - b) * a - (a - b) * b := mul_sub (a - b) a b
      _ = (a * a - b * a) - (a * b - b * b) := by rw [sub_mul, sub_mul]
      _ = (a * a - a * b) + (b * b - a * b) := by
        rw [mul_comm b a, sub_eq_add_neg (a * b) (b * b),
            sub_eq_add_neg (a * a - a * b) (a * b + (-(b * b))),
            neg_add, neg_neg, add_comm (-(a * b)) (b * b), ← sub_eq_add_neg (b * b) (a * b)]
      _ = (a * a + b * b) - (a * b + a * b) := sub_add_sub_comm _ _ _ _
  rw [hp, hm, sub_eq_add_neg (a * a + b * b) (a * b + a * b),
      add_add_add_comm (a * a + b * b) (a * b + a * b) (a * a + b * b) (-(a * b + a * b)),
      add_neg_cancel, add_zero]
  calc (a * a + b * b) + (a * a + b * b)
    _ = 1 * (a * a + b * b) + 1 * (a * a + b * b) := by rw [one_mul]
    _ = (1 + 1) * (a * a + b * b) := (add_mul 1 1 (a * a + b * b)).symm
    _ = 2 * (a * a + b * b) := rfl

private theorem p186j_sub_shift_cancel {F : Type u} [OrderedField F] (a b c : F) :
    (a - c) - (b - c) = a - b := by
  calc (a - c) - (b - c)
    _ = (a + (-c)) + (-(b + (-c))) := by
      rw [sub_eq_add_neg (a - c), sub_eq_add_neg a c, sub_eq_add_neg b c]
    _ = (a + (-c)) + ((-b) + c) := by rw [neg_add, neg_neg]
    _ = (a + (-b)) + ((-c) + c) := add_add_add_comm a (-c) (-b) c
    _ = (a - b) + 0 := by rw [neg_add_cancel, ← sub_eq_add_neg]
    _ = a - b := add_zero (a - b)

private theorem p186j_double_triple_sum {F : Type u} [OrderedField F] (a b c : F) :
    (b + c) + ((a + c) + (a + b)) = ((a + b) + c) + ((a + b) + c) := by
  calc (b + c) + ((a + c) + (a + b))
    _ = ((b + c) + (a + c)) + (a + b) := (add_assoc (b + c) (a + c) (a + b)).symm
    _ = ((b + a) + (c + c)) + (a + b) := by rw [add_add_add_comm b c a c]
    _ = ((a + b) + (c + c)) + (a + b) := by rw [add_comm b a]
    _ = (a + b) + ((c + c) + (a + b)) := add_assoc (a + b) (c + c) (a + b)
    _ = (a + b) + (c + (c + (a + b))) := by rw [add_assoc c c (a + b)]
    _ = ((a + b) + c) + ((a + b) + c) := by
      rw [add_comm c (a + b), ← add_assoc (a + b) c ((a + b) + c)]

private theorem p186j_six_sum_pair {F : Type u} [OrderedField F] (A B C D E G : F) :
    ((((A + B) + C) + D) + E) + G = (A + G) + ((B + E) + (C + D)) := by
  calc ((((A + B) + C) + D) + E) + G
    _ = (((A + B) + (C + D)) + E) + G := by rw [add_assoc (A + B) C D]
    _ = ((A + B) + (C + D)) + (E + G) := add_assoc _ E G
    _ = ((A + B) + E) + ((C + D) + G) := add_add_add_comm (A + B) (C + D) E G
    _ = (A + (B + E)) + (G + (C + D)) := by rw [add_assoc A B E, add_comm (C + D) G]
    _ = (A + G) + ((B + E) + (C + D)) := add_add_add_comm A (B + E) G (C + D)

private theorem p186j_kron_star_clique_4pin_equivalence
    {F : Type u} [OrderedField F] (g_star v0 v1 v2 v3 : F) :
    let v_c : F := (v0 + v1 + v2 + v3) / 4
    let g_edge : F := g_star / 4
    g_star * (sq (v0 - v_c) + sq (v1 - v_c) + sq (v2 - v_c) + sq (v3 - v_c)) =
    g_edge * (sq (v0 - v1) + sq (v0 - v2) + sq (v0 - v3) +
              sq (v1 - v2) + sq (v1 - v3) + sq (v2 - v3)) := by
  dsimp only
  have h2_ne : (2 : F) ≠ 0 := ne_of_gt p186j_two_pos
  have h4_ne : (4 : F) ≠ 0 := ne_of_gt p186j_four_pos
  let vc : F := (v0 + v1 + v2 + v3) / 4
  let u0 : F := v0 - vc
  let u1 : F := v1 - vc
  let u2 : F := v2 - vc
  let u3 : F := v3 - vc
  let w0 : F := (u0 + u1) + (u2 + u3)
  let w1 : F := (u0 + u1) - (u2 + u3)
  let w2 : F := (u0 - u1) + (u2 - u3)
  let w3 : F := (u0 - u1) - (u2 - u3)
  have hw0_zero : w0 = 0 := by
    unfold w0 u0 u1 u2 u3
    rw [sub_add_sub_comm v0 vc v1 vc, sub_add_sub_comm v2 vc v3 vc,
        sub_add_sub_comm (v0 + v1) (vc + vc) (v2 + v3) (vc + vc)]
    have h4vc : (vc + vc) + (vc + vc) = v0 + v1 + v2 + v3 := by
      calc (vc + vc) + (vc + vc)
        _ = (1 * vc + 1 * vc) + (1 * vc + 1 * vc) := by rw [one_mul]
        _ = ((1 + 1) + (1 + 1)) * vc := by rw [← add_mul 1 1, ← add_mul (1 + 1) (1 + 1)]
        _ = 4 * ((v0 + v1 + v2 + v3) / 4) := rfl
        _ = v0 + v1 + v2 + v3 := NonOrderedField.mul_div_cancel_left _ h4_ne
    have hv_assoc : (v0 + v1) + (v2 + v3) = v0 + v1 + v2 + v3 := by
      rw [← add_assoc (v0 + v1) v2 v3]
    rw [h4vc, hv_assoc, sub_self]
  have hsq_w0 : sq w0 = 0 := by
    unfold sq
    rw [hw0_zero, mul_zero]
  have h_hadamard_sum :
      (sq w1 + sq w2) + sq w3 = 4 * ((sq u0 + sq u1) + (sq u2 + sq u3)) := by
    have hp01 : sq w0 + sq w1 = 2 * (sq (u0 + u1) + sq (u2 + u3)) :=
      p186j_parallelogram_law (u0 + u1) (u2 + u3)
    have hp23 : sq w2 + sq w3 = 2 * (sq (u0 - u1) + sq (u2 - u3)) :=
      p186j_parallelogram_law (u0 - u1) (u2 - u3)
    rw [hsq_w0, zero_add] at hp01
    calc (sq w1 + sq w2) + sq w3
      _ = sq w1 + (sq w2 + sq w3) := add_assoc (sq w1) (sq w2) (sq w3)
      _ = 2 * (sq (u0 + u1) + sq (u2 + u3)) + 2 * (sq (u0 - u1) + sq (u2 - u3)) := by
        rw [hp01, hp23]
      _ = 2 * ((sq (u0 + u1) + sq (u2 + u3)) + (sq (u0 - u1) + sq (u2 - u3))) :=
        (mul_add 2 _ _).symm
      _ = 2 * ((sq (u0 + u1) + sq (u0 - u1)) + (sq (u2 + u3) + sq (u2 - u3))) := by
        rw [add_add_add_comm]
      _ = 2 * (2 * (sq u0 + sq u1) + 2 * (sq u2 + sq u3)) := by
        rw [p186j_parallelogram_law u0 u1, p186j_parallelogram_law u2 u3]
      _ = (2 * 2) * ((sq u0 + sq u1) + (sq u2 + sq u3)) := by
        rw [← mul_add 2 (sq u0 + sq u1) (sq u2 + sq u3), ← mul_assoc]
      _ = 4 * ((sq u0 + sq u1) + (sq u2 + sq u3)) := by rw [p186j_two_mul_two]
  have hw1_ac : w1 = (u0 - u2) + (u1 - u3) := by
    unfold w1
    rw [sub_add_sub_comm u0 u2 u1 u3]
  have hw3_ac : w3 = (u0 - u2) - (u1 - u3) := by
    unfold w3
    calc (u0 - u1) - (u2 - u3)
      _ = (u0 + (-u1)) + ((-u2) + u3) := by
        rw [sub_eq_add_neg (u0 - u1), sub_eq_add_neg u0 u1, sub_eq_add_neg u2 u3,
            neg_add, neg_neg]
      _ = (u0 + (-u2)) + ((-u1) + u3) := add_add_add_comm u0 (-u1) (-u2) u3
      _ = (u0 - u2) - (u1 - u3) := by
        rw [sub_eq_add_neg (u0 - u2), sub_eq_add_neg u0 u2, sub_eq_add_neg u1 u3,
            neg_add, neg_neg]
  have hw1_ad : w1 = (u0 - u3) + (u1 - u2) := by
    unfold w1
    rw [sub_add_sub_comm u0 u3 u1 u2, add_comm u3 u2]
  have hw2_ad : w2 = (u0 - u3) - (u1 - u2) := by
    unfold w2
    calc (u0 - u1) + (u2 - u3)
      _ = (u0 + (-u1)) + (u2 + (-u3)) := by rw [sub_eq_add_neg u0 u1, sub_eq_add_neg u2 u3]
      _ = (u0 + (-u3)) + ((-u1) + u2) := by
        rw [add_comm u2 (-u3), add_add_add_comm u0 (-u1) (-u3) u2]
      _ = (u0 - u3) - (u1 - u2) := by
        rw [sub_eq_add_neg (u0 - u3), sub_eq_add_neg u0 u3, sub_eq_add_neg u1 u2,
            neg_add, neg_neg]
  have hpA : sq w2 + sq w3 = 2 * (sq (u0 - u1) + sq (u2 - u3)) :=
    p186j_parallelogram_law (u0 - u1) (u2 - u3)
  have hpB : sq w1 + sq w3 = 2 * (sq (u0 - u2) + sq (u1 - u3)) := by
    rw [hw1_ac, hw3_ac]
    exact p186j_parallelogram_law (u0 - u2) (u1 - u3)
  have hpC : sq w1 + sq w2 = 2 * (sq (u0 - u3) + sq (u1 - u2)) := by
    rw [hw1_ad, hw2_ad]
    exact p186j_parallelogram_law (u0 - u3) (u1 - u2)
  have h_2clique :
      2 * ((sq (u0 - u1) + sq (u2 - u3)) +
           ((sq (u0 - u2) + sq (u1 - u3)) + (sq (u0 - u3) + sq (u1 - u2)))) =
      2 * ((sq w1 + sq w2) + sq w3) := by
    calc 2 * ((sq (u0 - u1) + sq (u2 - u3)) +
              ((sq (u0 - u2) + sq (u1 - u3)) + (sq (u0 - u3) + sq (u1 - u2))))
      _ = 2 * (sq (u0 - u1) + sq (u2 - u3)) +
          (2 * (sq (u0 - u2) + sq (u1 - u3)) + 2 * (sq (u0 - u3) + sq (u1 - u2))) := by
        rw [mul_add 2 (sq (u0 - u1) + sq (u2 - u3)) _,
            mul_add 2 (sq (u0 - u2) + sq (u1 - u3)) (sq (u0 - u3) + sq (u1 - u2))]
      _ = (sq w2 + sq w3) + ((sq w1 + sq w3) + (sq w1 + sq w2)) := by
        rw [← hpA, ← hpB, ← hpC]
      _ = ((sq w1 + sq w2) + sq w3) + ((sq w1 + sq w2) + sq w3) :=
        p186j_double_triple_sum (sq w1) (sq w2) (sq w3)
      _ = 2 * ((sq w1 + sq w2) + sq w3) := by
        calc ((sq w1 + sq w2) + sq w3) + ((sq w1 + sq w2) + sq w3)
          _ = 1 * ((sq w1 + sq w2) + sq w3) + 1 * ((sq w1 + sq w2) + sq w3) := by rw [one_mul]
          _ = (1 + 1) * ((sq w1 + sq w2) + sq w3) := (add_mul 1 1 _).symm
          _ = 2 * ((sq w1 + sq w2) + sq w3) := rfl
  have h_clique_grouped :
      (sq (u0 - u1) + sq (u2 - u3)) +
      ((sq (u0 - u2) + sq (u1 - u3)) + (sq (u0 - u3) + sq (u1 - u2))) =
      4 * ((sq u0 + sq u1) + (sq u2 + sq u3)) := by
    have hcancel := NonOrderedField.eq_of_mul_left_cancel h2_ne h_2clique
    exact Eq.trans hcancel h_hadamard_sum
  have h_shift_all :
      sq (v0 - v1) + sq (v0 - v2) + sq (v0 - v3) +
      sq (v1 - v2) + sq (v1 - v3) + sq (v2 - v3) =
      (sq (u0 - u1) + sq (u2 - u3)) +
      ((sq (u0 - u2) + sq (u1 - u3)) + (sq (u0 - u3) + sq (u1 - u2))) := by
    rw [← p186j_sub_shift_cancel v0 v1 vc, ← p186j_sub_shift_cancel v0 v2 vc,
        ← p186j_sub_shift_cancel v0 v3 vc, ← p186j_sub_shift_cancel v1 v2 vc,
        ← p186j_sub_shift_cancel v1 v3 vc, ← p186j_sub_shift_cancel v2 v3 vc]
    exact p186j_six_sum_pair
      (sq (u0 - u1)) (sq (u0 - u2)) (sq (u0 - u3)) (sq (u1 - u2)) (sq (u1 - u3)) (sq (u2 - u3))
  rw [h_shift_all, h_clique_grouped]
  have h_star_assoc :
      sq u0 + sq u1 + sq u2 + sq u3 = (sq u0 + sq u1) + (sq u2 + sq u3) :=
    add_assoc (sq u0 + sq u1) (sq u2) (sq u3)
  change g_star * (sq u0 + sq u1 + sq u2 + sq u3) =
    (g_star / 4) * (4 * ((sq u0 + sq u1) + (sq u2 + sq u3)))
  rw [h_star_assoc, ← mul_assoc (g_star / 4) 4 _,
      mul_comm (g_star / 4) 4, NonOrderedField.mul_div_cancel_left g_star h4_ne]

private theorem p186j_brune_cayley_passivity
    {F : Type u} [OrderedField F] (R0 : F) (Z : ComplexExt F)
    (hR0 : (0 : F) < R0) (hZ : (0 : F) ≤ Z.re) :
    Z + ComplexExt.ofReal R0 ≠ ComplexExt.zero ∧
    ComplexExt.normSq (Z + ComplexExt.ofReal R0) -
      ComplexExt.normSq (Z - ComplexExt.ofReal R0) = 4 * R0 * Z.re ∧
    ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) ≤ 1 := by
  have hden_re_pos : (0 : F) < (Z + ComplexExt.ofReal R0).re := by
    change (0 : F) < Z.re + R0
    exact add_pos_of_nonneg_of_pos hZ hR0
  have hden_ne : Z + ComplexExt.ofReal R0 ≠ ComplexExt.zero := by
    intro heq
    have hre := congrArg ComplexExt.re heq
    exact ne_of_gt hden_re_pos hre
  have hnorm_diff :
      ComplexExt.normSq (Z + ComplexExt.ofReal R0) -
      ComplexExt.normSq (Z - ComplexExt.ofReal R0) = 4 * R0 * Z.re := by
    unfold ComplexExt.normSq ComplexExt.ofReal
    change (sq (Z.re + R0) + sq (Z.im + 0)) - (sq (Z.re - R0) + sq (Z.im - 0)) = 4 * R0 * Z.re
    rw [add_zero, sub_zero,
        ← sub_add_sub_comm (sq (Z.re + R0)) (sq (Z.re - R0)) (sq Z.im) (sq Z.im),
        sub_self, add_zero]
    unfold sq
    calc (Z.re + R0) * (Z.re + R0) - (Z.re - R0) * (Z.re - R0)
      _ = ((Z.re * Z.re + R0 * R0) + (R0 * Z.re + R0 * Z.re)) -
          ((Z.re * Z.re + R0 * R0) - (R0 * Z.re + R0 * Z.re)) := by
        have hp : (Z.re + R0) * (Z.re + R0) = (Z.re * Z.re + R0 * R0) + (R0 * Z.re + R0 * Z.re) := by
          calc (Z.re + R0) * (Z.re + R0)
            _ = (Z.re + R0) * Z.re + (Z.re + R0) * R0 := mul_add (Z.re + R0) Z.re R0
            _ = (Z.re * Z.re + R0 * Z.re) + (Z.re * R0 + R0 * R0) := by rw [add_mul, add_mul]
            _ = (Z.re * Z.re + R0 * Z.re) + (R0 * R0 + R0 * Z.re) := by
              rw [mul_comm Z.re R0, add_comm (R0 * Z.re) (R0 * R0)]
            _ = (Z.re * Z.re + R0 * R0) + (R0 * Z.re + R0 * Z.re) := add_add_add_comm _ _ _ _
        have hm : (Z.re - R0) * (Z.re - R0) = (Z.re * Z.re + R0 * R0) - (R0 * Z.re + R0 * Z.re) := by
          calc (Z.re - R0) * (Z.re - R0)
            _ = (Z.re - R0) * Z.re - (Z.re - R0) * R0 := mul_sub (Z.re - R0) Z.re R0
            _ = (Z.re * Z.re - R0 * Z.re) - (Z.re * R0 - R0 * R0) := by rw [sub_mul, sub_mul]
            _ = (Z.re * Z.re - R0 * Z.re) + (R0 * R0 - R0 * Z.re) := by
              rw [mul_comm Z.re R0, sub_eq_add_neg (R0 * Z.re) (R0 * R0),
                  sub_eq_add_neg (Z.re * Z.re - R0 * Z.re) (R0 * Z.re + (-(R0 * R0))),
                  neg_add, neg_neg, add_comm (-(R0 * Z.re)) (R0 * R0),
                  ← sub_eq_add_neg (R0 * R0) (R0 * Z.re)]
            _ = (Z.re * Z.re + R0 * R0) - (R0 * Z.re + R0 * Z.re) :=
              sub_add_sub_comm _ _ _ _
        rw [hp, hm]
      _ = (R0 * Z.re + R0 * Z.re) + (R0 * Z.re + R0 * Z.re) := by
        have h_pm : ∀ A B : F, (A + B) - (A - B) = B + B := by
          intro A B
          rw [sub_eq_add_neg (A + B) (A - B), sub_eq_add_neg A B, neg_add, neg_neg,
              add_add_add_comm A B (-A) B, add_neg_cancel, zero_add]
        exact h_pm (Z.re * Z.re + R0 * R0) (R0 * Z.re + R0 * Z.re)
      _ = 4 * R0 * Z.re := by
        calc (R0 * Z.re + R0 * Z.re) + (R0 * Z.re + R0 * Z.re)
          _ = (1 * (R0 * Z.re) + 1 * (R0 * Z.re)) + (1 * (R0 * Z.re) + 1 * (R0 * Z.re)) := by
            rw [one_mul]
          _ = ((1 + 1) + (1 + 1)) * (R0 * Z.re) := by
            rw [← add_mul 1 1, ← add_mul (1 + 1) (1 + 1)]
          _ = 4 * (R0 * Z.re) := rfl
          _ = 4 * R0 * Z.re := (mul_assoc 4 R0 Z.re).symm
  have hden_norm_pos : (0 : F) < ComplexExt.normSq (Z + ComplexExt.ofReal R0) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hden_re_pos))
      (sq_nonneg (Z + ComplexExt.ofReal R0).im)
  have hden_norm_ne : ComplexExt.normSq (Z + ComplexExt.ofReal R0) ≠ 0 := ne_of_gt hden_norm_pos
  have hnorm_mul : ∀ A B : ComplexExt F,
      ComplexExt.normSq (A * B) = ComplexExt.normSq A * ComplexExt.normSq B := by
    intro A B
    unfold ComplexExt.normSq sq
    change (A.re * B.re - A.im * B.im) * (A.re * B.re - A.im * B.im) +
           (A.re * B.im + A.im * B.re) * (A.re * B.im + A.im * B.re) =
           (A.re * A.re + A.im * A.im) * (B.re * B.re + B.im * B.im)
    have h1 : (A.re * B.re - A.im * B.im) * (A.re * B.re - A.im * B.im) =
        ((A.re * A.re) * (B.re * B.re) + (A.im * A.im) * (B.im * B.im)) -
        ((A.re * B.re) * (A.im * B.im) + (A.re * B.re) * (A.im * B.im)) := by
      calc (A.re * B.re - A.im * B.im) * (A.re * B.re - A.im * B.im)
        _ = ((A.re * B.re) * (A.re * B.re) - (A.im * B.im) * (A.re * B.re)) -
            ((A.re * B.re) * (A.im * B.im) - (A.im * B.im) * (A.im * B.im)) := by
          rw [mul_sub, sub_mul, sub_mul]
        _ = ((A.re * B.re) * (A.re * B.re) + (A.im * B.im) * (A.im * B.im)) -
            ((A.re * B.re) * (A.im * B.im) + (A.re * B.re) * (A.im * B.im)) := by
          rw [mul_comm (A.im * B.im) (A.re * B.re),
              sub_eq_add_neg ((A.re * B.re) * (A.im * B.im)) _,
              sub_eq_add_neg (_ - _) _, neg_add, neg_neg,
              add_comm (-((A.re * B.re) * (A.im * B.im))) _,
              ← sub_eq_add_neg ((A.im * B.im) * (A.im * B.im)) _,
              sub_add_sub_comm]
        _ = ((A.re * A.re) * (B.re * B.re) + (A.im * A.im) * (B.im * B.im)) -
            ((A.re * B.re) * (A.im * B.im) + (A.re * B.re) * (A.im * B.im)) := by
          rw [NonOrderedField.mul_mul_mul_comm A.re B.re A.re B.re,
              NonOrderedField.mul_mul_mul_comm A.im B.im A.im B.im]
    have h2 : (A.re * B.im + A.im * B.re) * (A.re * B.im + A.im * B.re) =
        ((A.re * A.re) * (B.im * B.im) + (A.im * A.im) * (B.re * B.re)) +
        ((A.re * B.re) * (A.im * B.im) + (A.re * B.re) * (A.im * B.im)) := by
      have hcross : (A.re * B.im) * (A.im * B.re) = (A.re * B.re) * (A.im * B.im) := by
        calc (A.re * B.im) * (A.im * B.re)
          _ = (A.re * A.im) * (B.im * B.re) := NonOrderedField.mul_mul_mul_comm _ _ _ _
          _ = (A.re * A.im) * (B.re * B.im) := by rw [mul_comm B.im B.re]
          _ = (A.re * B.re) * (A.im * B.im) := NonOrderedField.mul_mul_mul_comm _ _ _ _
      calc (A.re * B.im + A.im * B.re) * (A.re * B.im + A.im * B.re)
        _ = ((A.re * B.im) * (A.re * B.im) + (A.im * B.re) * (A.re * B.im)) +
            ((A.re * B.im) * (A.im * B.re) + (A.im * B.re) * (A.im * B.re)) := by
          rw [mul_add, add_mul, add_mul]
        _ = ((A.re * B.im) * (A.re * B.im) + (A.re * B.re) * (A.im * B.im)) +
            ((A.im * B.re) * (A.im * B.re) + (A.re * B.re) * (A.im * B.im)) := by
          rw [mul_comm (A.im * B.re) (A.re * B.im), hcross,
              add_comm ((A.re * B.re) * (A.im * B.im)) ((A.im * B.re) * (A.im * B.re))]
        _ = ((A.re * A.re) * (B.im * B.im) + (A.im * A.im) * (B.re * B.re)) +
            ((A.re * B.re) * (A.im * B.im) + (A.re * B.re) * (A.im * B.im)) := by
          rw [add_add_add_comm,
              NonOrderedField.mul_mul_mul_comm A.re B.im A.re B.im,
              NonOrderedField.mul_mul_mul_comm A.im B.re A.im B.re]
    rw [h1, h2, sub_eq_add_neg,
        add_add_add_comm _ _ _ ((A.re * B.re) * (A.im * B.im) + (A.re * B.re) * (A.im * B.im)),
        neg_add_cancel, add_zero]
    calc ((A.re * A.re) * (B.re * B.re) + (A.im * A.im) * (B.im * B.im)) +
         ((A.re * A.re) * (B.im * B.im) + (A.im * A.im) * (B.re * B.re))
      _ = ((A.re * A.re) * (B.re * B.re) + (A.re * A.re) * (B.im * B.im)) +
          ((A.im * A.im) * (B.im * B.im) + (A.im * A.im) * (B.re * B.re)) :=
        add_add_add_comm _ _ _ _
      _ = (A.re * A.re) * (B.re * B.re + B.im * B.im) +
          (A.im * A.im) * (B.re * B.re + B.im * B.im) := by
        rw [← mul_add, add_comm ((A.im * A.im) * (B.im * B.im)), ← mul_add]
      _ = (A.re * A.re + A.im * A.im) * (B.re * B.re + B.im * B.im) :=
        (add_mul _ _ _).symm
  have hnorm_inv :
      ComplexExt.normSq (ComplexExt.inv (Z + ComplexExt.ofReal R0)) =
      1 / ComplexExt.normSq (Z + ComplexExt.ofReal R0) := by
    let D := ComplexExt.normSq (Z + ComplexExt.ofReal R0)
    have hD_ne : D ≠ 0 := hden_norm_ne
    unfold ComplexExt.inv ComplexExt.normSq sq
    dsimp only
    change ((Z + ComplexExt.ofReal R0).re / D) * ((Z + ComplexExt.ofReal R0).re / D) +
           ((-(Z + ComplexExt.ofReal R0).im) / D) * ((-(Z + ComplexExt.ofReal R0).im) / D) = 1 / D
    rw [p186j_nof_div_mul_div _ _ hD_ne hD_ne,
        p186j_nof_div_mul_div _ _ hD_ne hD_ne,
        neg_mul_neg, ← p186j_nof_add_div]
    change D / (D * D) = 1 / D
    calc D / (D * D)
      _ = (1 * D) / (D * D) := by rw [one_mul]
      _ = 1 / D := p186j_nof_div_cancel_right 1 hD_ne hD_ne
  have hnorm_quot :
      ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) =
      ComplexExt.normSq (Z - ComplexExt.ofReal R0) /
      ComplexExt.normSq (Z + ComplexExt.ofReal R0) := by
    change ComplexExt.normSq
      ((Z - ComplexExt.ofReal R0) * ComplexExt.inv (Z + ComplexExt.ofReal R0)) = _
    rw [hnorm_mul, hnorm_inv, p186j_nof_mul_div_assoc, mul_one]
  refine ⟨hden_ne, hnorm_diff, ?_⟩
  rw [hnorm_quot]
  apply p186j_div_le_of_le_mul hden_norm_pos
  rw [one_mul]
  apply p186j_le_of_sub_nonneg
  rw [hnorm_diff]
  exact p186j_mul_nonneg (le_of_lt (OrderedField.mul_pos p186j_four_pos hR0)) hZ

/-! ### 8. Theorem `T186.50` — Fifty-Theorem Categorical Stock One-Shot Synthesis Grand Capstone -/

/-- **Theorem 186.50 (`m186_fifty_theorem_categorical_stock_oneshot_synthesis_grand_capstone`)**:
    Unified Eight-Pillar Module 186 Grand Capstone packaging Correct-by-Construction Zero-Iteration
    COTS Stock Circuit Synthesis across `[OrderedField F]`, `ComplexExt F`, and `GF5`:
    (1) **Zero-Back-Action Matched Redheffer Cascade**: `(S1 ⋆ S2)` preserves `s11 = 0, s22 = 0`
        with `(S1 ⋆ S2).s21 = S2.s21 * S1.s21` and `(S1 ⋆ S2).s12 = S1.s12 * S2.s12`,
    (2) **Single-SKU Euclidean Cauer Rational Stock Synthesis**: `a * R_stock + (r / q) * R_stock =
        ((a * q + r) / q) * R_stock`,
    (3) **All-Frequency Lossy-LC ESR Pre-Absorption**: `(ZL * ZC) / (ZL + ZC) = ofReal R0` across
        every nonzero reactance `X ≠ 0` in `ComplexExt F`,
    (4) **Non-Asymptotic `±5%` (`1/20`) Cheap-Stock Quadratic Tolerance Shielding**:
        `1 - (4 * (1 + 1/20)) / sq (2 + 1/20) = 1/1681` with `84 * (1/1681) < 1/20` (`> 84×` suppression),
    (5) **Kron Star-to-Clique Exact Dirichlet Equivalence & `N(N-1)/2 → N` BOM Compression**:
        exact 4-terminal Star (`4` stock resistors `g_star`) = `K_4` Clique (`6` resistors `g_star / 4`)
        Dirichlet energy equality for arbitrary pin potentials `(v0, v1, v2, v3)`, and `2 * N < N * (N - 1)`
        for all `N = k + 4 ≥ 4`,
    (6) **Active BJT+MLCC Gyrator & Wilson `> 100×` `β`-Error Suppression**:
        `L_eq = Rg1 * Rg2 * C_stock > 0` with `Z_gyr = ⟨0, ω * (Rg1 * Rg2 * C_stock)⟩`, and
        `100 * (2 / (sq β + 2 * β + 2)) < 2 / (β + 2)` for every `β ≥ 100`,
    (7) **Brune–Cayley Unconditional Scattering Passivity & RLC Critical Damping**:
        `normSq ((Z - ofReal R0) / (Z + ofReal R0)) ≤ 1` for all `Z.re ≥ 0`, and zero discriminant
        `sq (2 * R0) - 4 * ((sq R0 * C_stock) / C_stock) = 0` (`C_stock ≠ 0`), and
    (8) **Moore–Shannon `2×2` Quad-Stock Fault Survival, Boucherot Dead-Short Firewall & `GF5` 4-Phase NTT**:
        `(R_stock * R_stock) / (R_stock + R_stock) + (R_stock * R_stock) / (R_stock + R_stock) = R_stock`
        with `4×` per-part thermal derating `sq (V / 2) / R_stock = (1 / 4) * (sq V / R_stock)`,
        Boucherot `LCL` T-tank (`vSrc - v1 = ⟨0, X0⟩ * iIn`, `v1 = ⟨0, -X0⟩ * (iIn - iLoad)`,
        `v1 - 0 = ⟨0, X0⟩ * iLoad`) dead-short source firewall `iIn = 0` & clamped load current
        `iLoad = -ComplexExt.I * (vSrc / ofReal X0)`, and `GF5` 4-phase quadrature ripple cancellation
        `GF5.z1 + GF5.z2 + GF5.z4 + GF5.z3 = GF5.z0 ∧ (GF5.z2 * GF5.z2) * (GF5.z2 * GF5.z2) = GF5.z1`! -/
theorem m186_fifty_theorem_categorical_stock_oneshot_synthesis_grand_capstone
    {F : Type u} [OrderedField F] {K : Type v} [NonOrderedField K] :
    let twenty : F := 4 * 4 + 4
    let eightyFour : F := 4 * twenty + 4
    let sixteenEightyOne : F := sq (2 * twenty + 1)
    let hundred : F := (twenty + twenty) + (twenty + twenty) + twenty
    -- Pillar 1: Zero-back-action matched Redheffer cascade factorization
    (∀ (S1 S2 : m186j_Scatter2Port K),
      S1.s11 = 0 → S1.s22 = 0 → S2.s11 = 0 → S2.s22 = 0 →
      (m186j_redhefferStar S1 S2).s11 = 0 ∧
      (m186j_redhefferStar S1 S2).s22 = 0 ∧
      (m186j_redhefferStar S1 S2).s12 = S1.s12 * S2.s12 ∧
      (m186j_redhefferStar S1 S2).s21 = S2.s21 * S1.s21) ∧
    -- Pillar 2: Single-SKU Euclidean Cauer exact rational stock synthesis
    (∀ (a q r R_stock : F), q ≠ 0 →
      a * R_stock + (r / q) * R_stock = ((a * q + r) / q) * R_stock) ∧
    -- Pillar 3: All-frequency lossy-LC ESR pre-absorption across every nonzero reactance X ≠ 0
    (∀ (R0 X : F), (0 : F) < R0 → X ≠ 0 →
      let jX : ComplexExt F := ⟨0, X⟩
      let ZL : ComplexExt F := ComplexExt.ofReal R0 + jX
      let ZC : ComplexExt F := ComplexExt.ofReal R0 + ComplexExt.ofReal (sq R0) / jX
      ZL + ZC ≠ ComplexExt.zero ∧ (ZL * ZC) / (ZL + ZC) = ComplexExt.ofReal R0) ∧
    -- Pillar 4: Non-asymptotic ±5% (1/20) cheap-stock quadratic tolerance shielding (1/1681, > 84x)
    (1 - (4 * (1 + 1 / twenty)) / sq (2 + 1 / twenty) = 1 / sixteenEightyOne ∧
     eightyFour * (1 / sixteenEightyOne) < 1 / twenty) ∧
    -- Pillar 5: Kron Star-to-Clique exact Dirichlet equivalence & N(N-1)/2 -> N BOM compression
    ((∀ (g_star v0 v1 v2 v3 : F),
        let v_c : F := (v0 + v1 + v2 + v3) / 4
        g_star * (sq (v0 - v_c) + sq (v1 - v_c) + sq (v2 - v_c) + sq (v3 - v_c)) =
        (g_star / 4) * (sq (v0 - v1) + sq (v0 - v2) + sq (v0 - v3) +
                        sq (v1 - v2) + sq (v1 - v3) + sq (v2 - v3))) ∧
     (∀ k : Nat, 2 * (k + 4) < (k + 4) * ((k + 4) - 1))) ∧
    -- Pillar 6: Active BJT+MLCC gyrator inductance & Wilson > 100x BJT error suppression
    ((∀ (Rg1 Rg2 C_stock ω : F), (0 : F) < Rg1 → (0 : F) < Rg2 → (0 : F) < C_stock →
        (0 : F) < Rg1 * Rg2 * C_stock ∧
        ComplexExt.ofReal (Rg1 * Rg2) * (⟨0, ω * C_stock⟩ : ComplexExt F) =
          ⟨0, ω * (Rg1 * Rg2 * C_stock)⟩) ∧
     (∀ β : F, hundred ≤ β →
        hundred * (2 / (sq β + 2 * β + 2)) < 2 / (β + 2))) ∧
    -- Pillar 7: Brune-Cayley unconditional scattering passivity & RLC critical damping
    ((∀ (R0 : F) (Z : ComplexExt F), (0 : F) < R0 → (0 : F) ≤ Z.re →
        Z + ComplexExt.ofReal R0 ≠ ComplexExt.zero ∧
        ComplexExt.normSq ((Z - ComplexExt.ofReal R0) / (Z + ComplexExt.ofReal R0)) ≤ 1) ∧
     (∀ (R0 C_stock : F), C_stock ≠ 0 →
        sq (2 * R0) - 4 * ((sq R0 * C_stock) / C_stock) = 0)) ∧
    -- Pillar 8: Moore-Shannon 2x2 quad-stock, Boucherot dead-short firewall & GF5 4-phase NTT
    ((∀ (R_stock V : F), (0 : F) < R_stock →
        ((R_stock * R_stock) / (R_stock + R_stock)) +
          ((R_stock * R_stock) / (R_stock + R_stock)) = R_stock ∧
        sq (V / 2) / R_stock = (1 / 4) * (sq V / R_stock)) ∧
     (∀ (X0 : F) (vSrc v1 iIn iLoad : ComplexExt F),
        X0 ≠ 0 →
        vSrc - v1 = (⟨0, X0⟩ : ComplexExt F) * iIn →
        v1 = (⟨0, -X0⟩ : ComplexExt F) * (iIn - iLoad) →
        v1 = (⟨0, X0⟩ : ComplexExt F) * iLoad →
        iIn = ComplexExt.zero ∧
        iLoad = (-ComplexExt.I) * (vSrc / ComplexExt.ofReal X0)) ∧
     (GF5.z1 + GF5.z2 + GF5.z4 + GF5.z3 = GF5.z0 ∧
      (GF5.z2 * GF5.z2) * (GF5.z2 * GF5.z2) = GF5.z1)) := by
  dsimp only
  have h2_pos : (0 : F) < 2 := p186j_two_pos
  have h4_pos : (0 : F) < 4 := p186j_four_pos
  have h20_pos : (0 : F) < 4 * 4 + 4 := add_pos (OrderedField.mul_pos h4_pos h4_pos) h4_pos
  have h20_ne : (4 * 4 + 4 : F) ≠ 0 := ne_of_gt h20_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Redheffer matched cascade
  · intro S1 S2 h11a h22a h11b h22b
    rw [p186j_redheffer_matched S1 S2 h11a h22a h11b h22b]
    exact ⟨rfl, rfl, rfl, rfl⟩
  -- (2) Cauer rational stock step
  · intro a q r R_stock hq
    calc a * R_stock + (r / q) * R_stock
      _ = (a + r / q) * R_stock := (add_mul a (r / q) R_stock).symm
      _ = ((a * q) / q + r / q) * R_stock := by
        rw [NonOrderedField.mul_div_cancel_right a hq]
      _ = ((a * q + r) / q) * R_stock := by rw [← p186j_nof_add_div (a * q) r q]
  -- (3) Lossy-LC ESR pre-absorption
  · intro R0 X hR0 hX
    exact p186j_lossy_lc_esr_preabsorption R0 X hR0 hX
  -- (4) ±5% (1/20) tolerance shielding = 1/1681 (> 84x)
  · let t : F := 4 * 4 + 4
    have ht_pos : (0 : F) < t := h20_pos
    have ht_ne : t ≠ 0 := h20_ne
    have h41_pos : (0 : F) < 2 * t + 1 :=
      add_pos (OrderedField.mul_pos h2_pos ht_pos) OrderedField.zero_lt_one
    have h1681_pos : (0 : F) < sq (2 * t + 1) := sq_pos_of_ne_zero (ne_of_gt h41_pos)
    have h1681_ne : sq (2 * t + 1) ≠ 0 := ne_of_gt h1681_pos
    have h_1681_expand : sq (2 * t + 1) = t * (4 * t + 4) + 1 := by
      unfold sq
      calc (2 * t + 1) * (2 * t + 1)
        _ = (2 * t + 1) * (2 * t) + (2 * t + 1) * 1 := mul_add (2 * t + 1) (2 * t) 1
        _ = ((2 * t) * (2 * t) + 2 * t) + (2 * t + 1) := by
          rw [add_mul (2 * t) 1 (2 * t), one_mul, mul_one]
        _ = ((2 * 2) * (t * t) + (2 * t + 2 * t)) + 1 := by
          rw [NonOrderedField.mul_mul_mul_comm 2 t 2 t,
              ← add_assoc ((2 * 2) * (t * t) + 2 * t) (2 * t) 1,
              add_assoc ((2 * 2) * (t * t)) (2 * t) (2 * t)]
        _ = (4 * (t * t) + 4 * t) + 1 := by
          have h2p2 : 2 * t + 2 * t = 4 * t := by
            rw [← add_mul 2 2 t]
            rfl
          rw [p186j_two_mul_two, h2p2]
        _ = t * (4 * t + 4) + 1 := by
          have hfac : 4 * (t * t) + 4 * t = t * (4 * t + 4) := by
            calc 4 * (t * t) + 4 * t
              _ = (4 * t) * t + 4 * t := by rw [← mul_assoc 4 t t]
              _ = t * (4 * t) + t * 4 := by rw [mul_comm (4 * t) t, mul_comm 4 t]
              _ = t * (4 * t + 4) := (mul_add t (4 * t) 4).symm
          rw [hfac]
    constructor
    · have h_1pt : 1 + 1 / t = (t + 1) / t := by
        calc (1 : F) + 1 / t
          _ = t / t + 1 / t := by rw [p186j_nof_div_self ht_ne]
          _ = (t + 1) / t := (p186j_nof_add_div t 1 t).symm
      have h_2pt : 2 + 1 / t = (2 * t + 1) / t := by
        calc (2 : F) + 1 / t
          _ = (2 * t) / t + 1 / t := by rw [NonOrderedField.mul_div_cancel_right 2 ht_ne]
          _ = (2 * t + 1) / t := (p186j_nof_add_div (2 * t) 1 t).symm
      have h_sq_2pt : sq (2 + 1 / t) = sq (2 * t + 1) / sq t := by
        rw [h_2pt]
        unfold sq
        exact p186j_nof_div_mul_div (2 * t + 1) (2 * t + 1) ht_ne ht_ne
      have hsqt_pos : (0 : F) < sq t := sq_pos_of_ne_zero ht_ne
      have hsqt_ne : sq t ≠ 0 := ne_of_gt hsqt_pos
      have h_sq_2pt_ne : sq (2 * t + 1) / sq t ≠ 0 :=
        ne_of_gt (p186j_div_pos h1681_pos hsqt_pos)
      have h_quot :
          (4 * (1 + 1 / t)) / sq (2 + 1 / t) = (t * (4 * t + 4)) / sq (2 * t + 1) := by
        rw [h_1pt, h_sq_2pt]
        have hnum : 4 * ((t + 1) / t) = (t * (4 * t + 4)) / sq t := by
          unfold sq
          calc 4 * ((t + 1) / t)
            _ = (4 * (t + 1)) / t := p186j_nof_mul_div_assoc 4 (t + 1) t
            _ = ((4 * (t + 1)) * t) / (t * t) :=
              (p186j_nof_div_cancel_right (4 * (t + 1)) ht_ne ht_ne).symm
            _ = (t * (4 * t + 4)) / (t * t) := by
              rw [mul_comm (4 * (t + 1)) t, mul_add 4 t 1, mul_one]
        rw [hnum]
        apply Eq.symm
        apply (NonOrderedField.eq_div_iff_mul_eq h_sq_2pt_ne).mpr
        calc (sq (2 * t + 1) / sq t) * ((t * (4 * t + 4)) / sq (2 * t + 1))
          _ = (sq (2 * t + 1) * (t * (4 * t + 4))) / (sq t * sq (2 * t + 1)) :=
            p186j_nof_div_mul_div _ _ hsqt_ne h1681_ne
          _ = ((t * (4 * t + 4)) * sq (2 * t + 1)) / (sq t * sq (2 * t + 1)) := by
            rw [mul_comm (sq (2 * t + 1)) (t * (4 * t + 4))]
          _ = (t * (4 * t + 4)) / sq t :=
            p186j_nof_div_cancel_right (t * (4 * t + 4)) hsqt_ne h1681_ne
      rw [h_quot]
      calc (1 : F) - (t * (4 * t + 4)) / sq (2 * t + 1)
        _ = sq (2 * t + 1) / sq (2 * t + 1) - (t * (4 * t + 4)) / sq (2 * t + 1) := by
          rw [p186j_nof_div_self h1681_ne]
        _ = (sq (2 * t + 1) - t * (4 * t + 4)) / sq (2 * t + 1) :=
          (p186j_nof_sub_div _ _ _).symm
        _ = 1 / sq (2 * t + 1) := by
          have h1 : sq (2 * t + 1) - t * (4 * t + 4) = 1 := by
            rw [h_1681_expand, add_comm (t * (4 * t + 4)) 1, sub_eq_add_neg,
                add_assoc 1 (t * (4 * t + 4)) (-(t * (4 * t + 4))),
                add_neg_cancel, add_zero]
          rw [h1]
    · rw [p186j_nof_mul_div_assoc, mul_one]
      apply p186j_div_lt_div_of_mul_lt_mul h1681_pos ht_pos
      rw [one_mul, mul_comm (4 * t + 4) t, h_1681_expand]
      have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
      have hlt := OrderedField.add_lt_add_left h01 (t * (4 * t + 4))
      rw [add_zero] at hlt
      exact hlt
  -- (5) Kron star-to-clique equivalence & BOM part count compression
  · constructor
    · intro g_star v0 v1 v2 v3
      exact p186j_kron_star_clique_4pin_equivalence g_star v0 v1 v2 v3
    · intro k
      have hsub : (k + 4) - 1 = k + 3 := rfl
      rw [hsub]
      have hlt3 : 2 < k + 3 := Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 k)
      have hpos4 : 0 < k + 4 := Nat.zero_lt_succ (k + 3)
      rw [Nat.mul_comm (k + 4) (k + 3)]
      exact Nat.mul_lt_mul_of_pos_right hlt3 hpos4
  -- (6) Active gyrator inductance & Wilson > 100x BJT error suppression
  · constructor
    · intro Rg1 Rg2 C_stock ω hRg1 hRg2 hC
      refine ⟨OrderedField.mul_pos (OrderedField.mul_pos hRg1 hRg2) hC, ?_⟩
      apply ComplexExt.ext
      · change (Rg1 * Rg2) * 0 - 0 * (ω * C_stock) = 0
        rw [mul_zero, zero_mul, sub_self]
      · change (Rg1 * Rg2) * (ω * C_stock) + 0 * 0 = ω * (Rg1 * Rg2 * C_stock)
        rw [mul_zero, add_zero, ← mul_assoc (Rg1 * Rg2) ω C_stock,
            mul_comm (Rg1 * Rg2) ω, mul_assoc ω (Rg1 * Rg2) C_stock]
    · intro β hβ
      let t : F := 4 * 4 + 4
      let H : F := (t + t) + (t + t) + t
      have hH_pos : (0 : F) < H :=
        add_pos (add_pos (add_pos h20_pos h20_pos) (add_pos h20_pos h20_pos)) h20_pos
      have hβ_pos : (0 : F) < β := p186j_lt_of_lt_of_le hH_pos hβ
      have hβp2_pos : (0 : F) < β + 2 := add_pos hβ_pos h2_pos
      have hden_w_pos : (0 : F) < sq β + 2 * β + 2 :=
        add_pos (add_pos (sq_pos_of_ne_zero (ne_of_gt hβ_pos))
                         (OrderedField.mul_pos h2_pos hβ_pos)) h2_pos
      rw [p186j_nof_mul_div_assoc H 2 (sq β + 2 * β + 2)]
      apply p186j_div_lt_div_of_mul_lt_mul hden_w_pos hβp2_pos
      have hpoly :
          2 * (sq β + 2 * β + 2) - (H * 2) * (β + 2) =
          2 * ((β - H) * (β + 2) + 2) := by
        unfold sq
        have hcore : (β * β + 2 * β + 2) - H * (β + 2) = (β - H) * (β + 2) + 2 := by
          calc (β * β + 2 * β + 2) - H * (β + 2)
            _ = (β * (β + 2) + 2) - H * (β + 2) := by
              rw [mul_add β β 2, mul_comm β 2]
            _ = (β * (β + 2) - H * (β + 2)) + 2 := by
              rw [add_comm (β * (β + 2)) 2, sub_eq_add_neg, add_assoc 2 _ _,
                  ← sub_eq_add_neg (β * (β + 2)) _, add_comm 2 _]
            _ = (β - H) * (β + 2) + 2 := by rw [← sub_mul β H (β + 2)]
        calc 2 * (β * β + 2 * β + 2) - (H * 2) * (β + 2)
          _ = 2 * (β * β + 2 * β + 2) - 2 * (H * (β + 2)) := by
            rw [mul_comm H 2, mul_assoc 2 H (β + 2)]
          _ = 2 * ((β * β + 2 * β + 2) - H * (β + 2)) := (mul_sub 2 _ _).symm
          _ = 2 * ((β - H) * (β + 2) + 2) := by rw [hcore]
      apply p186j_lt_of_sub_pos
      rw [hpoly]
      have hterm_nn : (0 : F) ≤ (β - H) * (β + 2) :=
        p186j_mul_nonneg (p186j_sub_nonneg_of_le hβ) (le_of_lt hβp2_pos)
      exact OrderedField.mul_pos h2_pos (add_pos_of_nonneg_of_pos hterm_nn h2_pos)
  -- (7) Brune-Cayley scattering passivity & RLC critical damping
  · constructor
    · intro R0 Z hR0 hZ
      have hbc := p186j_brune_cayley_passivity R0 Z hR0 hZ
      exact ⟨hbc.1, hbc.2.2⟩
    · intro R0 C_stock hC
      rw [NonOrderedField.mul_div_cancel_right (sq R0) hC]
      unfold sq
      rw [NonOrderedField.mul_mul_mul_comm 2 R0 2 R0, p186j_two_mul_two, sub_self]
  -- (8) Moore-Shannon 2x2 quad-stock, Boucherot dead-short firewall & GF5 4-phase NTT
  · refine ⟨?_, ?_, ⟨rfl, rfl⟩⟩
    · intro R_stock V hRs
      have hRs_ne : R_stock ≠ 0 := ne_of_gt hRs
      have h2_ne : (2 : F) ≠ 0 := ne_of_gt h2_pos
      have h2Rs : R_stock + R_stock = 2 * R_stock := by
        calc R_stock + R_stock
          _ = 1 * R_stock + 1 * R_stock := by rw [one_mul]
          _ = (1 + 1) * R_stock := (add_mul 1 1 R_stock).symm
          _ = 2 * R_stock := rfl
      constructor
      · rw [h2Rs, p186j_nof_div_cancel_right R_stock h2_ne hRs_ne,
            ← p186j_nof_add_div R_stock R_stock 2, h2Rs, mul_comm 2 R_stock,
            NonOrderedField.mul_div_cancel_right R_stock h2_ne]
      · unfold sq
        have h4_ne : (4 : F) ≠ 0 := ne_of_gt h4_pos
        rw [p186j_nof_div_mul_div V V h2_ne h2_ne, p186j_two_mul_two]
        calc ((V * V) / 4) / R_stock
          _ = ((1 * (V * V)) / (4 * R_stock)) := by
            calc ((V * V) / 4) / R_stock
              _ = ((V * V) / 4) * (1 / R_stock) := by
                rw [NonOrderedField.div_def ((V * V) / 4) R_stock,
                    NonOrderedField.div_def 1 R_stock, one_mul]
              _ = ((V * V) * 1) / (4 * R_stock) := p186j_nof_div_mul_div (V * V) 1 h4_ne hRs_ne
              _ = (1 * (V * V)) / (4 * R_stock) := by rw [mul_comm (V * V) 1]
          _ = (1 / 4) * ((V * V) / R_stock) :=
            (p186j_nof_div_mul_div 1 (V * V) h4_ne hRs_ne).symm
    · intro X0 vSrc v1 iIn iLoad hX0 hv1_in hv1_sh hv1_out
      have hjX_ne : (⟨0, X0⟩ : ComplexExt F) ≠ ComplexExt.zero := by
        intro heq
        exact hX0 (congrArg ComplexExt.im heq)
      have hneg_jX : (⟨0, -X0⟩ : ComplexExt F) = -((⟨0, X0⟩ : ComplexExt F)) := by
        apply ComplexExt.ext
        · change (0 : F) = -0
          exact neg_zero.symm
        · rfl
      have hvSrc_eq : vSrc = (⟨0, X0⟩ : ComplexExt F) * iLoad := by
        have hv1_alt : v1 = (⟨0, X0⟩ : ComplexExt F) * iLoad - (⟨0, X0⟩ : ComplexExt F) * iIn := by
          calc v1
            _ = (-((⟨0, X0⟩ : ComplexExt F))) * (iIn - iLoad) := by rw [hv1_sh, hneg_jX]
            _ = -((⟨0, X0⟩ : ComplexExt F) * (iIn - iLoad)) := p186j_nof_neg_mul _ _
            _ = -((⟨0, X0⟩ : ComplexExt F) * iIn - (⟨0, X0⟩ : ComplexExt F) * iLoad) := by
              rw [p186j_nof_mul_sub]
            _ = (⟨0, X0⟩ : ComplexExt F) * iLoad - (⟨0, X0⟩ : ComplexExt F) * iIn := by
              apply ComplexExt.ext
              · change -(((⟨0, X0⟩ : ComplexExt F) * iIn).re - ((⟨0, X0⟩ : ComplexExt F) * iLoad).re) =
                  ((⟨0, X0⟩ : ComplexExt F) * iLoad).re - ((⟨0, X0⟩ : ComplexExt F) * iIn).re
                rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
              · change -(((⟨0, X0⟩ : ComplexExt F) * iIn).im - ((⟨0, X0⟩ : ComplexExt F) * iLoad).im) =
                  ((⟨0, X0⟩ : ComplexExt F) * iLoad).im - ((⟨0, X0⟩ : ComplexExt F) * iIn).im
                rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
        calc vSrc
          _ = (vSrc - v1) + v1 := by
            rw [NonOrderedField.sub_def, NonOrderedField.add_assoc,
                p186j_nof_neg_add_cancel, p186j_nof_add_zero]
          _ = (⟨0, X0⟩ : ComplexExt F) * iIn +
              ((⟨0, X0⟩ : ComplexExt F) * iLoad - (⟨0, X0⟩ : ComplexExt F) * iIn) := by
            rw [hv1_in, hv1_alt]
          _ = (⟨0, X0⟩ : ComplexExt F) * iLoad := by
            rw [NonOrderedField.add_comm ((⟨0, X0⟩ : ComplexExt F) * iIn) _,
                NonOrderedField.sub_def, NonOrderedField.add_assoc,
                p186j_nof_neg_add_cancel, p186j_nof_add_zero]
      have hiIn_zero : iIn = ComplexExt.zero := by
        have hmul0 : (⟨0, X0⟩ : ComplexExt F) * iIn = (⟨0, X0⟩ : ComplexExt F) * (0 : ComplexExt F) := by
          rw [NonOrderedField.mul_zero, ← hv1_in, hvSrc_eq, ← hv1_out, NonOrderedField.sub_self]
        exact NonOrderedField.eq_of_mul_left_cancel hjX_ne hmul0
      have hiLoad_eq : iLoad = (-ComplexExt.I) * (vSrc / ComplexExt.ofReal X0) := by
        have hofX_ne : ComplexExt.ofReal X0 ≠ ComplexExt.zero := by
          intro heq
          exact hX0 (congrArg ComplexExt.re heq)
        have hjX_fac : (⟨0, X0⟩ : ComplexExt F) = ComplexExt.I * ComplexExt.ofReal X0 := by
          apply ComplexExt.ext
          · change (0 : F) = 0 * X0 - 1 * 0
            rw [zero_mul, mul_zero, sub_self]
          · change X0 = 0 * 0 + 1 * X0
            rw [zero_mul, zero_add, one_mul]
        apply NonOrderedField.eq_of_mul_left_cancel hjX_ne
        calc (⟨0, X0⟩ : ComplexExt F) * iLoad
          _ = vSrc := hvSrc_eq.symm
          _ = 1 * vSrc := (p186j_nof_one_mul vSrc).symm
          _ = (ComplexExt.I * (-ComplexExt.I)) *
              (ComplexExt.ofReal X0 * (vSrc / ComplexExt.ofReal X0)) := by
            have hI2 : (ComplexExt.I : ComplexExt F) * (-ComplexExt.I) = 1 := by
              apply ComplexExt.ext
              · change (0 : F) * (-0) - 1 * (-1) = 1
                rw [zero_mul, mul_neg, mul_one, sub_eq_add_neg, neg_neg, zero_add]
              · change (0 : F) * (-1) + 1 * (-0) = 0
                rw [zero_mul, neg_zero, mul_zero, add_zero]
            rw [hI2, NonOrderedField.mul_div_cancel_left vSrc hofX_ne]
          _ = (ComplexExt.I * ComplexExt.ofReal X0) *
              ((-ComplexExt.I) * (vSrc / ComplexExt.ofReal X0)) :=
            NonOrderedField.mul_mul_mul_comm _ _ _ _
          _ = (⟨0, X0⟩ : ComplexExt F) *
              ((-ComplexExt.I) * (vSrc / ComplexExt.ofReal X0)) := by rw [← hjX_fac]
      exact ⟨hiIn_zero, hiLoad_eq⟩


/-- **Companion Certificate (`m186_oneshot_compiler_passivity_dissipation_certificate`)**:
    Certifies safe total compilation and strict passivity dissipation of
    `m186j_compileStockMap` across all three regimes:
    (1) Zero-gain open/matched termination (`s.gain = 0`) avoids division by zero and satisfies
        exact Boucherot duality `zBridge * zShunt = sq R0`;
    (2) Unity-gain feedthrough (`s.gain = 1`) avoids division by zero with `zBridge = 0, zShunt = 0`;
    (3) Strictly passive attenuator (`0 < s.gain < 1, 0 < R0`) yields strictly positive bridge/shunt
        impedances, exact duality `zBridge * zShunt = sq R0`, and strictly positive power dissipation
        `0 < 1 - s.gain * s.gain`. -/
theorem m186_oneshot_compiler_passivity_dissipation_certificate
    {F : Type u} [OrderedField F] [DecidableEq F] (R0 : F) (s : m186j_SpecHom F) :
    (s.gain = 0 →
      (m186j_compileStockMap R0 s).zBridge = R0 ∧
      (m186j_compileStockMap R0 s).zShunt = R0 ∧
      (m186j_compileStockMap R0 s).zBridge * (m186j_compileStockMap R0 s).zShunt = sq R0) ∧
    (s.gain = 1 →
      (m186j_compileStockMap R0 s).zBridge = 0 ∧
      (m186j_compileStockMap R0 s).zShunt = 0) ∧
    ((0 : F) < R0 → (0 : F) < s.gain → s.gain < 1 →
      (0 : F) < (m186j_compileStockMap R0 s).zBridge ∧
      (0 : F) < (m186j_compileStockMap R0 s).zShunt ∧
      (m186j_compileStockMap R0 s).zBridge * (m186j_compileStockMap R0 s).zShunt = sq R0 ∧
      (0 : F) < 1 - s.gain * s.gain) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hg0
    unfold m186j_compileStockMap
    rw [if_pos hg0]
    exact ⟨rfl, rfl, rfl⟩
  · intro hg1
    have hnot0 : s.gain ≠ 0 := by rw [hg1]; exact ne_of_gt OrderedField.zero_lt_one
    unfold m186j_compileStockMap
    rw [if_neg hnot0, if_pos hg1]
    exact ⟨rfl, rfl⟩
  · intro hR0 hg_pos hg_lt1
    have hg0_ne : s.gain ≠ 0 := ne_of_gt hg_pos
    have hg1_ne : s.gain ≠ 1 := fun h => OrderedField.lt_irrefl s.gain (h ▸ hg_lt1)
    have ⟨hzb, hzs⟩ := p186j_compileStockMap_zBridge_ne R0 s hg0_ne hg1_ne
    have h1mg : (0 : F) < 1 - s.gain := p186j_sub_pos_of_lt hg_lt1
    have hz1_pos : (0 : F) < (R0 * (1 - s.gain)) / s.gain :=
      p186j_div_pos (OrderedField.mul_pos hR0 h1mg) hg_pos
    have hsq_pos : (0 : F) < sq R0 := sq_pos_of_ne_zero (ne_of_gt hR0)
    have hgg_lt_g : s.gain * s.gain < s.gain := by
      have h := p186d_mul_lt_mul_of_pos_left hg_lt1 hg_pos
      rw [mul_one] at h
      exact h
    have hgg_lt_1 : s.gain * s.gain < 1 := OrderedField.lt_trans hgg_lt_g hg_lt1
    rw [hzb, hzs]
    exact ⟨hz1_pos, p186j_div_pos hsq_pos hz1_pos,
           NonOrderedField.mul_div_cancel_left (sq R0) (ne_of_gt hz1_pos),
           p186j_sub_pos_of_lt hgg_lt_1⟩

/-- **Wave 2 Certificate (`m186_guarded_stock_functor_zero_unity_and_passive_laws`)**:
    Certifies that `m186j_compileStockFunctor` preserves matched zero-reflection scattering
    `⟨0, s.gain, s.gain, 0⟩` and exact `bomBudget` across all three guarded branches
    (`s.gain = 0`, `s.gain = 1`, `0 < s.gain < 1`), with exact Boucherot duality in the
    zero-gain and strictly passive branches. -/
theorem m186_guarded_stock_functor_zero_unity_and_passive_laws
    {F : Type u} [OrderedField F] [DecidableEq F]
    {R0 R1 : F} (s : (m186j_SpecECat F).Hom R0 R1) :
    ((m186j_compileStockFunctor F).map s).sMat = ⟨0, s.gain, s.gain, 0⟩ ∧
    ((m186j_compileStockFunctor F).map s).bomCost = s.bomBudget ∧
    (s.gain = 0 →
      ((m186j_compileStockFunctor F).map s).zBridge = R0 ∧
      ((m186j_compileStockFunctor F).map s).zShunt = R0 ∧
      ((m186j_compileStockFunctor F).map s).zBridge *
        ((m186j_compileStockFunctor F).map s).zShunt = sq R0) ∧
    (s.gain = 1 →
      ((m186j_compileStockFunctor F).map s).zBridge = 0 ∧
      ((m186j_compileStockFunctor F).map s).zShunt = 0) ∧
    ((0 : F) < R0 → (0 : F) < s.gain → s.gain < 1 →
      (0 : F) < ((m186j_compileStockFunctor F).map s).zBridge ∧
      (0 : F) < ((m186j_compileStockFunctor F).map s).zShunt ∧
      ((m186j_compileStockFunctor F).map s).zBridge *
        ((m186j_compileStockFunctor F).map s).zShunt = sq R0) := by
  have hcert := m186_oneshot_compiler_passivity_dissipation_certificate R0 s
  refine ⟨p186j_compileStockMap_sMat R0 s, p186j_compileStockMap_bomCost R0 s,
          hcert.1, hcert.2.1, ?_⟩
  intro hR0 hg0 hg1
  have hp := hcert.2.2 hR0 hg0 hg1
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- **Wave 2 Certificate (`m186_open_port_boucherot_stock_duality_and_cascade_cost`)**:
    For any two cascaded stock specifications `s1, s2`, `m186j_compileStockFunctor` preserves
    zero port reflection, multiplies transmission gain, adds BOM cost, and strictly preserves
    passivity dissipation `0 < 1 - sq (s2.gain * s1.gain)` whenever `0 < s1.gain < 1` and
    `0 < s2.gain < 1`. -/
theorem m186_open_port_boucherot_stock_duality_and_cascade_cost
    {F : Type u} [OrderedField F] [DecidableEq F]
    {R0 R1 R2 : F}
    (s1 : (m186j_SpecECat F).Hom R0 R1)
    (s2 : (m186j_SpecECat F).Hom R1 R2) :
    ((m186j_compileStockFunctor F).map ((m186j_SpecECat F).comp s1 s2)).sMat.s11 = 0 ∧
    ((m186j_compileStockFunctor F).map ((m186j_SpecECat F).comp s1 s2)).sMat.s22 = 0 ∧
    ((m186j_compileStockFunctor F).map ((m186j_SpecECat F).comp s1 s2)).sMat.s21 = s2.gain * s1.gain ∧
    ((m186j_compileStockFunctor F).map ((m186j_SpecECat F).comp s1 s2)).bomCost = s1.bomBudget + s2.bomBudget ∧
    ((0 : F) < s1.gain → s1.gain < 1 → (0 : F) < s2.gain → s2.gain < 1 →
      (0 : F) < 1 - sq (s2.gain * s1.gain)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (m186j_compileStockMap R0 (m186j_specComp s1 s2)).sMat.s11 = 0
    rw [p186j_compileStockMap_sMat]
  · show (m186j_compileStockMap R0 (m186j_specComp s1 s2)).sMat.s22 = 0
    rw [p186j_compileStockMap_sMat]
  · show (m186j_compileStockMap R0 (m186j_specComp s1 s2)).sMat.s21 = s2.gain * s1.gain
    rw [p186j_compileStockMap_sMat]; rfl
  · show (m186j_compileStockMap R0 (m186j_specComp s1 s2)).bomCost = s1.bomBudget + s2.bomBudget
    rw [p186j_compileStockMap_bomCost]; rfl
  · intro hg1_pos hg1_lt1 hg2_pos hg2_lt1
    have hprod_pos : (0 : F) < s2.gain * s1.gain := OrderedField.mul_pos hg2_pos hg1_pos
    have hprod_lt_g2 : s2.gain * s1.gain < s2.gain := by
      have h := p186d_mul_lt_mul_of_pos_left hg1_lt1 hg2_pos
      rw [mul_one] at h
      exact h
    have hprod_lt1 : s2.gain * s1.gain < 1 := OrderedField.lt_trans hprod_lt_g2 hg2_lt1
    have hsq_lt_p : (s2.gain * s1.gain) * (s2.gain * s1.gain) < s2.gain * s1.gain := by
      have h := p186d_mul_lt_mul_of_pos_left hprod_lt1 hprod_pos
      rw [mul_one] at h
      exact h
    exact p186j_sub_pos_of_lt (OrderedField.lt_trans hsq_lt_p hprod_lt1)

end M186PartJMasterOneGoCategoricalStockCompiler
-- END M186 PART J

end M186CategoricalStockOneShotSynthesisModule

end AxiomaticCircuits

#print axioms AxiomaticCircuits.m186_cots_stock_catalog_monoidal_embedding_functor
#print axioms AxiomaticCircuits.m186_matched_scattering_redheffer_zero_backaction_monoid_hom
#print axioms AxiomaticCircuits.m186_zobel_bridged_t_constant_resistance_oneshot_attenuator_and_filter
#print axioms AxiomaticCircuits.m186_symmetric_lattice_bartlett_constant_impedance_allpass_synthesis
#print axioms AxiomaticCircuits.m186_loading_error_naive_cascade_vs_zobel_zero_perturbation_dichotomy
#print axioms AxiomaticCircuits.m186_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis
#print axioms AxiomaticCircuits.m186_stern_brocot_mediant_monotonicity_and_determinant_unimodularity
#print axioms AxiomaticCircuits.m186_three_part_vernier_stock_cell_closed_form_synthesis_and_sensitivity_shielding
#print axioms AxiomaticCircuits.m186_capacitor_inductor_dual_unit_stock_cauer_isomorphism
#print axioms AxiomaticCircuits.m186_r2r_ladder_single_ratio_stock_dac_exact_binary_superposition
#print axioms AxiomaticCircuits.m186_lossy_lc_esr_preabsorption_all_frequency_exact_zobel_tank
#print axioms AxiomaticCircuits.m186_darlington_uniform_dissipation_prewarped_pole_shift_compensation
#print axioms AxiomaticCircuits.m186_compensated_attenuator_probe_rc_time_constant_all_frequency_flatness
#print axioms AxiomaticCircuits.m186_kelvin_four_wire_sense_annihilates_arbitrary_lead_and_contact_resistance
#print axioms AxiomaticCircuits.m186_symmetric_differential_pair_common_mode_parasitic_and_supply_rejection
#print axioms AxiomaticCircuits.m186_weil_2jet_ring_homomorphism_and_stationary_point_zero_first_order_sensitivity
#print axioms AxiomaticCircuits.m186_finite_tolerance_quadratic_power_shielding_84x_cheap_stock_theorem
#print axioms AxiomaticCircuits.m186_homogeneous_ratio_stock_exact_global_thermal_and_lot_drift_invariance
#print axioms AxiomaticCircuits.m186_parallel_ensemble_variance_reduction_and_worst_case_convex_hull_bound
#print axioms AxiomaticCircuits.m186_self_dual_wheatstone_and_gyrator_resonant_notch_quadratic_null_stability
#print axioms AxiomaticCircuits.m186_cost_graded_open_port_monoidal_functor_and_bellman_optimality
#print axioms AxiomaticCircuits.m186_tropical_min_plus_semiring_shortest_path_synthesis_algebra
#print axioms AxiomaticCircuits.m186_kron_clique_to_star_quadratic_to_linear_bom_cost_compression
#print axioms AxiomaticCircuits.m186_three_terminal_delta_to_wye_closed_form_oneshot_cost_neutral_inversion
#print axioms AxiomaticCircuits.m186_bulk_reel_single_sku_volume_discount_vs_multi_sku_cost_crossover
#print axioms AxiomaticCircuits.m186_active_bjt_mlcc_gyrator_inductance_synthesis_and_bom_cost_dominance
#print axioms AxiomaticCircuits.m186_antoniou_gyrator_floating_inductor_back_to_back_exact_equivalence
#print axioms AxiomaticCircuits.m186_complementary_diode_bjt_vbe_offset_and_thermal_drift_exact_cancellation
#print axioms AxiomaticCircuits.m186_emitter_degeneration_and_precompensated_stock_resistor_beta_immunity
#print axioms AxiomaticCircuits.m186_wilson_beta_helper_current_mirror_quadratic_beta_error_suppression
#print axioms AxiomaticCircuits.m186_brune_cayley_passive_stock_scattering_contraction_unconditional_stability
#print axioms AxiomaticCircuits.m186_rlc_critical_damping_discriminant_zeroing_oneshot_no_overshoot
#print axioms AxiomaticCircuits.m186_constant_power_load_negative_resistance_zobel_snubber_stabilization
#print axioms AxiomaticCircuits.m186_adiabatic_k_step_stock_rail_precharger_inrush_and_loss_compression
#print axioms AxiomaticCircuits.m186_flyback_inductive_turnoff_rcd_clamp_exact_peak_voltage_ceiling
#print axioms AxiomaticCircuits.m186_moore_shannon_quad_stock_exact_value_4x_power_derating_and_open_short_survival
#print axioms AxiomaticCircuits.m186_boucherot_lc_stock_tank_voltage_to_current_conversion_and_short_firewall
#print axioms AxiomaticCircuits.m186_four_phase_quadrature_and_gf5_ntt_instantaneous_power_ripple_extinction
#print axioms AxiomaticCircuits.m186_coupled_inductor_integrated_ripple_steering_exact_zero_ripple_condition
#print axioms AxiomaticCircuits.m186_triple_modular_analog_voting_bridge_outlier_fault_attenuation
#print axioms AxiomaticCircuits.m186_charge_redistribution_unit_capacitor_array_exact_dac_and_parasitic_insensitivity
#print axioms AxiomaticCircuits.m186_twin_t_single_sku_rc_notch_exact_zero_transmission_synthesis
#print axioms AxiomaticCircuits.m186_three_opamp_instrumentation_bridge_cmrr_invariance_to_gain_resistor_tolerance
#print axioms AxiomaticCircuits.m186_equal_component_sallen_key_single_sku_butterworth_oneshot_synthesis
#print axioms AxiomaticCircuits.m186_maxwell_wien_bridge_inductance_from_capacitive_stock_frequency_independence
#print axioms AxiomaticCircuits.m186_declarative_circuit_spec_ecategory_and_oneshot_stock_compiler_efunctor
#print axioms AxiomaticCircuits.m186_oneshot_compiler_soundness_zero_iteration_exact_realization_theorem
#print axioms AxiomaticCircuits.m186_certified_out_of_the_box_benchtop_error_budget_composition_theorem
#print axioms AxiomaticCircuits.m186_base_change_universal_synthesis_across_ordered_complex_and_gf5_fields
#print axioms AxiomaticCircuits.m186_fifty_theorem_categorical_stock_oneshot_synthesis_grand_capstone
#print axioms AxiomaticCircuits.m186_oneshot_compiler_passivity_dissipation_certificate
#print axioms AxiomaticCircuits.m186_guarded_stock_functor_zero_unity_and_passive_laws
#print axioms AxiomaticCircuits.m186_open_port_boucherot_stock_duality_and_cascade_cost
#print axioms AxiomaticCircuits.m186j_compileStockFunctor
#print axioms AxiomaticCircuits.m186j_compileStockMap
