import FieldLean.Core
import FieldLean.RationalModel

set_option autoImplicit false

namespace AxiomaticCircuits

/-!
# Bottom-Up Constructive Trigonometry (`ConstructiveTrig.lean`)

100% zero-axiom (`Init`-only Lean 4.15.0) constructive development of:
1. Alternating Taylor series `cosTaylor`, `sinTaylor`, entire `sincTaylor`,
   and complex exponential `cexpImagTaylor` over any `[OrderedField F]`,
   plus the exact split and binomial Cauchy-product remainder theorem.
2. Computable convergence modulus `trigModulus`, Cauchy convergence over
   `FieldLeanRat`, zero/parity laws, addition & subtraction theorems,
   Pythagorean unit-circle identity & bounds, double-angle identities, and
   the Josephson difference-to-product secant identity.
3. Alternating Leibniz bounds on `[0, 2]`, certified rational signs,
   computable decidable rational bisection `halfPiSeq` on `[3/2, 8/5]`,
   `piSeq := 2 * halfPiSeq`, rational enclosure `314/100 ≤ π ≤ 315/100`,
   `cos(π) → -1`, `sin(π) → 0`, `sin(φ + π) + sin(φ) → 0`, and
   `2π`-periodicity (`cos(φ + 2π) - cos(φ) → 0`, `sin(φ + 2π) - sin(φ) → 0`).
4. Exact nilpotent `TrigJet2 F` witness (`lift06_JosephsonTrigLaw`) over any
   `[OrderedField F]` with propositional `=`.
-/

/-! ## Section 1: Generic OrderedField Helpers -/

universe u v

section ZeroAxiomNatHelpers

private theorem ct_nat_succ_ne_zero (n : Nat) : Nat.succ n ≠ 0 := fun h => nomatch h

private theorem ct_nat_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ c' ih =>
    rw [Nat.add_succ, Nat.mul_succ, Nat.mul_succ, ih, Nat.add_assoc]

private theorem ct_nat_mul_comm (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => rw [Nat.mul_zero, Nat.zero_mul]
  | succ b' ih => rw [Nat.mul_succ, Nat.succ_mul, ih]

private theorem ct_nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [ct_nat_mul_comm (a + b) c, ct_nat_mul_add, ct_nat_mul_comm c a, ct_nat_mul_comm c b]

private theorem ct_nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c' ih => rw [Nat.mul_succ, Nat.mul_succ, ct_nat_mul_add, ih]

private theorem ct_nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← ct_nat_mul_assoc a b c, ct_nat_mul_comm a b, ct_nat_mul_assoc b a c]

private theorem ct_nat_add_right_cancel {n m k : Nat} (h : n + m = k + m) : n = k := by
  induction m with
  | zero => exact h
  | succ m' ih =>
    rw [Nat.add_succ, Nat.add_succ] at h
    exact ih (Nat.succ.inj h)

private theorem ct_nat_sub_add_cancel {n m : Nat} (h : m ≤ n) : n - m + m = n := by
  induction m generalizing n with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ m' ih =>
    cases n with
    | zero => nomatch h
    | succ n' =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem ct_nat_add_sub_cancel (n m : Nat) : (n + m) - m = n := by
  induction m with
  | zero => rfl
  | succ m' ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]

private theorem ct_nat_add_sub_cancel_left (n m : Nat) : (n + m) - n = m := by
  rw [Nat.add_comm n m]
  exact ct_nat_add_sub_cancel m n

private theorem ct_nat_add_sub_cancel' {n m : Nat} (h : n ≤ m) : n + (m - n) = m := by
  rw [Nat.add_comm, ct_nat_sub_add_cancel h]

private theorem ct_nat_succ_sub {m n : Nat} (h : n ≤ m) : Nat.succ m - n = Nat.succ (m - n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n' ih =>
    cases m with
    | zero => nomatch h
    | succ m' =>
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem ct_nat_le_of_add_le_add_left {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a' ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem ct_nat_le_of_add_le_add_right {a b c : Nat} (h : a + b ≤ c + b) : a ≤ c := by
  rw [Nat.add_comm a b, Nat.add_comm c b] at h
  exact ct_nat_le_of_add_le_add_left h

private theorem ct_nat_le_sub_of_add_le' {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a := by
  have h1 : a ≤ c := Nat.le_trans (Nat.le_add_right a b) h
  have h2 : a + b ≤ a + (c - a) := by rw [ct_nat_add_sub_cancel' h1]; exact h
  exact ct_nat_le_of_add_le_add_left h2

private theorem ct_nat_sub_sub_self {n m : Nat} (h : m ≤ n) : n - (n - m) = m := by
  apply ct_nat_add_right_cancel (m := n - m)
  rw [ct_nat_sub_add_cancel (Nat.sub_le n m), Nat.add_comm m (n - m), ct_nat_sub_add_cancel h]

private theorem ct_nat_pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ n' ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, ct_nat_mul_assoc]

private theorem ct_nat_zero_sub : ∀ a : Nat, 0 - a = 0
  | 0 => rfl
  | a + 1 => by change (0 - a).pred = 0; rw [ct_nat_zero_sub a]; rfl

private theorem ct_nat_lt_of_sub_eq_succ {a b k : Nat} (h : b - a = k + 1) : a < b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.noConfusion h)
    | succ b' => exact Nat.succ_pos b'
  | succ a' ih =>
    cases b with
    | zero =>
      rw [ct_nat_zero_sub (a' + 1)] at h
      exact False.elim (Nat.noConfusion h)
    | succ b' =>
      rw [Nat.succ_sub_succ] at h
      exact Nat.succ_lt_succ (ih h)

private theorem ct_nat_le_mul_of_pos_right (k : Nat) {d : Nat} (hd : 0 < d) : k ≤ k * d := by
  cases d with
  | zero => nomatch hd
  | succ d' =>
    rw [Nat.mul_succ]
    exact Nat.le_add_left k (k * d')

private theorem ct_one_ne_zero (h : (1 : Nat) = 0) : False :=
  Eq.rec (motive := fun x _ => match x with | 0 => False | _ + 1 => True) trivial h

private theorem ct_one_ne_add_two (m : Nat) (h : (1 : Nat) = m + 2) : False :=
  Eq.rec (motive := fun x _ => match x with | 0 => True | 1 => True | _ + 2 => False) trivial h

private theorem ct_nat_eq_one_of_dvd_one {n : Nat} (h : n ∣ 1) : n = 1 :=
  match h with
  | ⟨k, hk⟩ =>
    match n, hk with
    | 0, hk => False.elim (ct_one_ne_zero (by rw [Nat.zero_mul] at hk; exact hk))
    | 1, _ => rfl
    | n'' + 2, hk =>
      match k, hk with
      | 0, hk => False.elim (ct_one_ne_zero (by rw [Nat.mul_zero] at hk; exact hk))
      | k' + 1, hk =>
        False.elim (ct_one_ne_add_two ((n'' + 2) * k' + n'') (by
          rw [Nat.mul_succ] at hk
          exact hk))

end ZeroAxiomNatHelpers

section OrderedFieldHelpers

variable {F : Type u} [OrderedField F]

private theorem ct_ite_true {α : Type v} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ct_ite_false {α : Type v} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  cases ‹Decidable P› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem ct_zero_sub (a : F) : (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem ct_inv_mul_eq_mul_inv {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 : (a * b) * (inv a * inv b) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel ha, mul_inv_cancel hb, mul_one]
  have h2 : inv (a * b) * ((a * b) * (inv a * inv b)) = inv (a * b) * 1 :=
    congrArg (fun x => inv (a * b) * x) h1
  rw [← mul_assoc, inv_mul_cancel hab, one_mul, mul_one] at h2
  exact h2.symm

private theorem ct_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem ct_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem ct_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem ct_zero_div (b : F) : (0 : F) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem ct_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
      ← ct_inv_mul_eq_mul_inv hb hd]

private theorem ct_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv]; exact mul_inv_cancel ha

private theorem ct_div_one (a : F) : a / 1 = a := by
  have h : (1 : F) * inv 1 = 1 := mul_inv_cancel (ne_of_gt OrderedField.zero_lt_one)
  rw [one_mul] at h
  rw [div_eq_mul_inv, h, mul_one]

private theorem ct_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem ct_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv b) c, ← mul_assoc]

private theorem ct_lt_irrefl (a : F) : ¬ (a < a) := OrderedField.lt_irrefl a

private theorem ct_lt_trans {a b c : F} (hab : a < b) (hbc : b < c) : a < c :=
  OrderedField.lt_trans hab hbc

private theorem ct_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl h => exact ct_lt_trans hab h
  | inr heq => rw [← heq]; exact hab

private theorem ct_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl h => exact ct_lt_trans h hbc
  | inr heq => rw [heq]; exact hbc

private theorem ct_le_trans {a b c : F} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  hyst_le_trans hab hbc

private theorem ct_not_lt_of_ge {a b : F} (h : b ≤ a) : ¬ (a < b) := fun hab =>
  ct_lt_irrefl a (ct_lt_of_lt_of_le hab h)

private theorem ct_le_antisymm {a b : F} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inr heq => exact heq
  | inl hlt => exact False.elim (ct_not_lt_of_ge hba hlt)

private theorem ct_add_lt_add_left {a b : F} (h : a < b) (c : F) : c + a < c + b :=
  OrderedField.add_lt_add_left h c

private theorem ct_add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact ct_add_lt_add_left h c

private theorem ct_add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (ct_add_lt_add_right hlt c)
  | inr heq => rw [heq]; exact le_refl _

private theorem ct_add_le_add_left {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact ct_add_le_add_right h c

private theorem ct_add_le_add {a b c d : F} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  ct_le_trans (ct_add_le_add_right hab c) (ct_add_le_add_left hcd b)

private theorem ct_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  ct_lt_trans (ct_add_lt_add_right hab c) (ct_add_lt_add_left hcd b)

private theorem ct_add_lt_add_of_lt_of_le {a b c d : F} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d :=
  ct_lt_of_lt_of_le (ct_add_lt_add_right hab c) (ct_add_le_add_left hcd b)

private theorem ct_add_lt_add_of_le_of_lt {a b c d : F} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d :=
  ct_lt_of_le_of_lt (ct_add_le_add_right hab c) (ct_add_lt_add_left hcd b)

private theorem ct_sub_pos_of_lt {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 := ct_add_lt_add_right h (-a)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h1; exact h1

private theorem ct_lt_of_sub_pos {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 := ct_add_lt_add_right h a
  rw [zero_add, sub_add_cancel] at h1; exact h1

private theorem ct_sub_nonneg_of_le {a b : F} (h : a ≤ b) : (0 : F) ≤ b - a := by
  have h1 := ct_add_le_add_right h (-a)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h1; exact h1

private theorem ct_le_of_sub_nonneg {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b := by
  have h1 := ct_add_le_add_right h a
  rw [zero_add, sub_add_cancel] at h1; exact h1

private theorem ct_mul_lt_mul_of_pos_left {a b c : F} (h : a < b) (hc : (0 : F) < c) :
    c * a < c * b := by
  have hpos : (0 : F) < c * (b - a) := OrderedField.mul_pos hc (ct_sub_pos_of_lt h)
  rw [mul_sub] at hpos; exact ct_lt_of_sub_pos hpos

private theorem ct_mul_lt_mul_of_pos_right {a b c : F} (h : a < b) (hc : (0 : F) < c) :
    a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact ct_mul_lt_mul_of_pos_left h hc

private theorem ct_mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  have hnn : (0 : F) ≤ c * (b - a) := mul_nonneg hc (ct_sub_nonneg_of_le h)
  rw [mul_sub] at hnn; exact ct_le_of_sub_nonneg hnn

private theorem ct_mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact ct_mul_le_mul_of_nonneg_left h hc

private theorem ct_mul_le_mul_nonneg {a b c d : F} (ha : (0 : F) ≤ a) (hc : (0 : F) ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  ct_le_trans (ct_mul_le_mul_of_nonneg_right hab hc)
    (ct_mul_le_mul_of_nonneg_left hcd (ct_le_trans ha hab))

private theorem ct_le_of_mul_le_mul_right {a b c : F} (h : a * c ≤ b * c) (hc : (0 : F) < c) :
    a ≤ b := by
  have h1 := ct_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
  rw [mul_assoc, mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one, mul_one] at h1
  exact h1

private theorem ct_neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 := ct_add_le_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hr : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rw [hl, hr] at h1; exact h1

private theorem ct_neg_lt_neg {a b : F} (h : a < b) : -b < -a := by
  have h1 := ct_add_lt_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hr : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rw [hl, hr] at h1; exact h1

private theorem ct_div_le_div_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : (0 : F) < c) :
    a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ct_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

private theorem ct_div_lt_div_of_pos_right {a b c : F} (h : a < b) (hc : (0 : F) < c) :
    a / c < b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ct_mul_lt_mul_of_pos_right h (inv_pos hc)

private theorem ct_div_le_div_of_pos_left {a b c : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b)
    (hbc : b ≤ c) : a / c ≤ a / b := by
  have hc : (0 : F) < c := ct_lt_of_lt_of_le hb hbc
  have h1 : (a / c) * (b * c) ≤ (a / b) * (b * c) := by
    have lhs_eq : (a / c) * (b * c) = a * b := by
      rw [mul_comm b c, ← mul_assoc, div_mul_cancel a (ne_of_gt hc)]
    have rhs_eq : (a / b) * (b * c) = a * c := by
      rw [← mul_assoc, div_mul_cancel a (ne_of_gt hb)]
    rw [lhs_eq, rhs_eq]; exact ct_mul_le_mul_of_nonneg_left hbc ha
  exact ct_le_of_mul_le_mul_right h1 (OrderedField.mul_pos hb hc)

private theorem ct_div_lt_of_lt_mul {a b c : F} (hc : (0 : F) < c) (h : a < b * c) :
    a / c < b := by
  have h1 := ct_div_lt_div_of_pos_right h hc
  rw [mul_div_cancel_right b (ne_of_gt hc)] at h1; exact h1

private theorem ct_div_le_of_le_mul {a b c : F} (hc : (0 : F) < c) (h : a ≤ b * c) :
    a / c ≤ b := by
  have h1 := ct_div_le_div_of_nonneg_right h hc
  rw [mul_div_cancel_right b (ne_of_gt hc)] at h1; exact h1

private theorem ct_two_sided_mul_nonneg {x a c : F} (hc : (0 : F) ≤ c)
    (hx : -a ≤ x ∧ x ≤ a) : -(c * a) ≤ c * x ∧ c * x ≤ c * a :=
  ⟨by rw [← mul_neg]; exact ct_mul_le_mul_of_nonneg_left hx.1 hc,
   ct_mul_le_mul_of_nonneg_left hx.2 hc⟩

private theorem ct_two_sided_mul_two {x y a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b)
    (hx : -a ≤ x ∧ x ≤ a) (hy : -b ≤ y ∧ y ≤ b) : -(a * b) ≤ x * y ∧ x * y ≤ a * b := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hxneg =>
    have hnx : (0 : F) ≤ -x := le_of_lt (neg_pos_of_neg hxneg)
    have hnx_le : -x ≤ a := by
      have h := ct_neg_le_neg hx.1; rw [neg_neg] at h; exact h
    have hprod := ct_two_sided_mul_nonneg hnx hy
    have hxb_le : (-x) * b ≤ a * b := ct_mul_le_mul_of_nonneg_right hnx_le hb
    constructor
    · have h := ct_neg_le_neg (ct_le_trans hprod.2 hxb_le)
      rw [neg_mul, neg_neg] at h; exact h
    · have h := ct_neg_le_neg hprod.1
      rw [neg_mul, neg_neg, neg_mul, neg_neg, ← neg_mul] at h
      exact ct_le_trans h hxb_le
  | inr hxz =>
    cases hxz with
    | inl h0 =>
      rw [h0, zero_mul]
      have hab_nn : (0 : F) ≤ a * b := mul_nonneg ha hb
      exact ⟨by have h := ct_neg_le_neg hab_nn; rw [neg_zero] at h; exact h, hab_nn⟩
    | inr hxpos =>
      have hprod := ct_two_sided_mul_nonneg (le_of_lt hxpos) hy
      have hxb : x * b ≤ a * b := ct_mul_le_mul_of_nonneg_right hx.2 hb
      exact ⟨ct_le_trans (ct_neg_le_neg hxb) hprod.1, ct_le_trans hprod.2 hxb⟩

private theorem ct_half_add_half (a : F) : a / 2 + a / 2 = a := by
  rw [← ct_add_div]
  have h2 : a + a = a * 2 := by
    have : (2 : F) = 1 + 1 := rfl
    rw [this, mul_add, mul_one]
  rw [h2, mul_div_cancel_right a two_ne_zero]

private theorem ct_sq_eq_mul (x : F) : sq x = x * x := rfl

private theorem ct_sq_neg (x : F) : sq (-x) = sq x := by
  rw [ct_sq_eq_mul, ct_sq_eq_mul, neg_mul_neg]

private theorem ct_abs_le_one_of_sq_le_one {x : F} (h : sq x ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · cases OrderedField.lt_trichotomy x (-1) with
    | inl hlt =>
      have hnx : (1 : F) < -x := by
        have h1 := ct_neg_lt_neg hlt; rw [neg_neg] at h1; exact h1
      have hsq : (1 : F) < sq (-x) := by
        rw [ct_sq_eq_mul]
        have h1 : (1 : F) * 1 < (-x) * (-x) :=
          ct_lt_of_lt_of_le (by rw [one_mul, mul_one]; exact hnx)
            (ct_mul_le_mul_of_nonneg_left (le_of_lt hnx) (le_of_lt (ct_lt_trans OrderedField.zero_lt_one hnx)))
        rw [mul_one] at h1; exact h1
      rw [ct_sq_neg] at hsq
      exact False.elim (ct_not_lt_of_ge h hsq)
    | inr hge =>
      cases hge with
      | inl heq => rw [heq]; exact le_refl _
      | inr hgt => exact le_of_lt hgt
  · cases OrderedField.lt_trichotomy 1 x with
    | inl hlt =>
      have hsq : (1 : F) < sq x := by
        rw [ct_sq_eq_mul]
        have h1 : (1 : F) * 1 < x * x :=
          ct_lt_of_lt_of_le (by rw [one_mul, mul_one]; exact hlt)
            (ct_mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt (ct_lt_trans OrderedField.zero_lt_one hlt)))
        rw [mul_one] at h1; exact h1
      exact False.elim (ct_not_lt_of_ge h hsq)
    | inr hle =>
      cases hle with
      | inl heq => rw [heq]; exact le_refl _
      | inr hlt => exact le_of_lt hlt

private theorem ct_abs_le_of_sq_le {x b : F} (hb : (0 : F) < b) (h : sq x ≤ sq b) :
    -b ≤ x ∧ x ≤ b := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have h1 : sq (x / b) ≤ 1 := by
    have heq : sq (x / b) = sq x / sq b := by
      rw [ct_sq_eq_mul, ct_sq_eq_mul, ct_sq_eq_mul, ct_div_mul_div hb_ne hb_ne]
    rw [heq]
    have hsb : (0 : F) < sq b := by rw [ct_sq_eq_mul]; exact OrderedField.mul_pos hb hb
    exact ct_div_le_of_le_mul hsb (by rw [one_mul]; exact h)
  have h2 := ct_abs_le_one_of_sq_le_one h1
  constructor
  · have hm := ct_mul_le_mul_of_nonneg_right h2.1 (le_of_lt hb)
    rw [div_mul_cancel x hb_ne, neg_mul, one_mul] at hm; exact hm
  · have hm := ct_mul_le_mul_of_nonneg_right h2.2 (le_of_lt hb)
    rw [div_mul_cancel x hb_ne, one_mul] at hm; exact hm

/-! ## Section 2: Natural Embeddings -/

private theorem div_nonneg_ct {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]; exact mul_nonneg ha (le_of_lt (inv_pos hb))

def natCastF (n : Nat) : F :=
  match n with
  | 0     => 0
  | n + 1 => natCastF n + 1

theorem natCastF_zero : (natCastF 0 : F) = 0 := rfl

theorem natCastF_succ (n : Nat) : (natCastF (n + 1) : F) = natCastF n + 1 := rfl

theorem natCastF_one : (natCastF 1 : F) = 1 := by
  rw [natCastF_succ, natCastF_zero, zero_add]

theorem natCastF_two : (natCastF 2 : F) = 2 := by
  rw [natCastF_succ, natCastF_one]; rfl

theorem natCastF_add (m n : Nat) : (natCastF (m + n) : F) = natCastF m + natCastF n := by
  induction n with
  | zero => rw [Nat.add_zero, natCastF_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCastF_succ, ih, natCastF_succ, add_assoc]

theorem natCastF_mul (m n : Nat) : (natCastF (m * n) : F) = natCastF m * natCastF n := by
  induction n with
  | zero => rw [Nat.mul_zero, natCastF_zero, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCastF_add, ih, natCastF_succ, mul_add, mul_one]

theorem natCastF_nonneg (n : Nat) : (0 : F) ≤ natCastF n := by
  induction n with
  | zero => exact le_refl (0 : F)
  | succ k ih =>
    rw [natCastF_succ]
    exact add_nonneg ih (le_of_lt OrderedField.zero_lt_one)

theorem natCastF_pos {n : Nat} (hn : 0 < n) : (0 : F) < natCastF n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k =>
    rw [natCastF_succ]
    exact add_pos_of_nonneg_of_pos (natCastF_nonneg k) OrderedField.zero_lt_one

theorem natCastF_ne_zero {n : Nat} (hn : 0 < n) : (natCastF n : F) ≠ 0 :=
  ne_of_gt (natCastF_pos hn)

theorem natCastF_le_mono {m n : Nat} (h : m ≤ n) : (natCastF m : F) ≤ natCastF n := by
  induction h with
  | refl => exact le_refl _
  | @step m' _ ih =>
    rw [natCastF_succ]
    have h1 : (natCastF m' : F) + 0 ≤ natCastF m' + 1 :=
      ct_add_le_add_left (le_of_lt OrderedField.zero_lt_one) (natCastF m')
    rw [add_zero] at h1
    exact ct_le_trans ih h1

def factNat : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * factNat n

theorem factNat_zero : factNat 0 = 1 := rfl

theorem factNat_succ (n : Nat) : factNat (n + 1) = (n + 1) * factNat n := rfl

theorem factNat_pos (n : Nat) : 0 < factNat n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ k ih =>
    rw [factNat_succ]
    exact Nat.mul_pos (Nat.succ_pos k) ih

def factF (n : Nat) : F := natCastF (factNat n)

theorem factF_zero : (factF 0 : F) = 1 := natCastF_one

theorem factF_succ (n : Nat) : (factF (n + 1) : F) = natCastF (n + 1) * factF n := by
  show (natCastF ((n + 1) * factNat n) : F) = natCastF (n + 1) * natCastF (factNat n)
  exact natCastF_mul (n + 1) (factNat n)

theorem factF_pos (n : Nat) : (0 : F) < factF n :=
  natCastF_pos (factNat_pos n)

theorem factF_ne_zero (n : Nat) : (factF n : F) ≠ 0 :=
  ne_of_gt (factF_pos n)

def chooseN : Nat → Nat → Nat
  | _,     0     => 1
  | 0,     _ + 1 => 0
  | n + 1, k + 1 => chooseN n k + chooseN n (k + 1)

theorem chooseN_zero (n : Nat) : chooseN n 0 = 1 := by
  cases n <;> rfl

theorem chooseN_eq_zero_of_lt {n k : Nat} (h : n < k) : chooseN n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k' =>
      have h1 : n' < k' := Nat.lt_of_succ_lt_succ h
      have h2 : n' < k' + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k')
      show chooseN n' k' + chooseN n' (k' + 1) = 0
      rw [ih h1, ih h2]

theorem chooseN_self (n : Nat) : chooseN n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show chooseN k k + chooseN k (k + 1) = 1
    rw [ih, chooseN_eq_zero_of_lt (Nat.lt_succ_self k), Nat.add_zero]

theorem chooseN_mul_fact (n k : Nat) (h : k ≤ n) :
    chooseN n k * (factNat k * factNat (n - k)) = factNat n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => exact False.elim (Nat.not_succ_le_zero k' h)
  | succ n' ih =>
    cases k with
    | zero =>
      rw [chooseN_zero, Nat.one_mul, factNat_zero, Nat.one_mul, Nat.sub_zero]
    | succ k' =>
      have hk' : k' ≤ n' := Nat.le_of_succ_le_succ h
      cases Nat.eq_or_lt_of_le hk' with
      | inl heq =>
        rw [heq, chooseN_self, Nat.one_mul, Nat.sub_self, factNat_zero, Nat.mul_one]
      | inr hlt =>
        have hk1 : k' + 1 ≤ n' := hlt
        rw [Nat.succ_sub_succ]
        show (chooseN n' k' + chooseN n' (k' + 1)) * (factNat (k' + 1) * factNat (n' - k')) =
             (n' + 1) * factNat n'
        have hsub : n' - k' = (n' - (k' + 1)) + 1 :=
          ct_nat_add_right_cancel (m := k') (by
            rw [ct_nat_sub_add_cancel hk', Nat.add_assoc, Nat.add_comm 1 k',
                ← Nat.add_assoc]
            have h := ct_nat_sub_add_cancel hk1
            rw [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1 k']; exact h.symm)
        have t1 : chooseN n' k' * (factNat (k' + 1) * factNat (n' - k')) =
                  (k' + 1) * factNat n' := by
          rw [factNat_succ k']
          have hr : ((k' + 1) * factNat k') * factNat (n' - k') =
                    (k' + 1) * (factNat k' * factNat (n' - k')) := ct_nat_mul_assoc _ _ _
          rw [hr, ct_nat_mul_left_comm, ih k' hk']
        have t2 : chooseN n' (k' + 1) * (factNat (k' + 1) * factNat (n' - k')) =
                  (n' - k') * factNat n' := by
          rw [hsub, factNat_succ (n' - (k' + 1)), ← hsub]
          have hr : factNat (k' + 1) * ((n' - k') * factNat (n' - (k' + 1))) =
                    (n' - k') * (factNat (k' + 1) * factNat (n' - (k' + 1))) :=
            ct_nat_mul_left_comm _ _ _
          rw [hr, ct_nat_mul_left_comm, ih (k' + 1) hk1]
        rw [ct_nat_add_mul, t1, t2, ← ct_nat_add_mul]
        have hsum : (k' + 1) + (n' - k') = n' + 1 := by
          rw [Nat.add_comm k' 1, Nat.add_assoc, Nat.add_comm k' (n' - k'),
              ct_nat_sub_add_cancel hk', Nat.add_comm]
        rw [hsum]

def trigPowF (x : F) : Nat → F
  | 0     => 1
  | n + 1 => trigPowF x n * x

theorem powF_zero (x : F) : trigPowF x 0 = 1 := rfl

theorem powF_succ (x : F) (n : Nat) : trigPowF x (n + 1) = trigPowF x n * x := rfl

theorem powF_one (x : F) : trigPowF x 1 = x := one_mul x

theorem powF_add (x : F) (m n : Nat) : trigPowF x (m + n) = trigPowF x m * trigPowF x n := by
  induction n with
  | zero => rw [Nat.add_zero, powF_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, powF_succ, ih, powF_succ, mul_assoc]

theorem powF_mul_base (x y : F) (n : Nat) : trigPowF (x * y) n = trigPowF x n * trigPowF y n := by
  induction n with
  | zero => rw [powF_zero, powF_zero, powF_zero, mul_one]
  | succ k ih => rw [powF_succ, ih, powF_succ, powF_succ, mul_mul_mul_comm]

theorem powF_neg (x : F) (n : Nat) : trigPowF (-x) n = trigPowF (-1) n * trigPowF x n := by
  have h : -x = (-1 : F) * x := by rw [neg_mul, one_mul]
  rw [h, powF_mul_base]

theorem powF_neg_one_even (j : Nat) : trigPowF (-1 : F) (2 * j) = 1 := by
  induction j with
  | zero => rfl
  | succ k ih =>
    have heq : 2 * (k + 1) = 2 * k + 2 := Nat.mul_succ 2 k
    rw [heq, powF_succ, powF_succ, ih, one_mul, neg_mul_neg, mul_one]

theorem powF_neg_one_odd (j : Nat) : trigPowF (-1 : F) (2 * j + 1) = -1 := by
  rw [powF_succ, powF_neg_one_even, one_mul]

theorem powF_zero_succ (n : Nat) : trigPowF (0 : F) (n + 1) = 0 := by
  rw [powF_succ, mul_zero]

theorem powF_nonneg {x : F} (hx : (0 : F) ≤ x) (n : Nat) : (0 : F) ≤ trigPowF x n := by
  induction n with
  | zero => exact le_of_lt OrderedField.zero_lt_one
  | succ k ih => rw [powF_succ]; exact mul_nonneg ih hx

theorem powF_pos {x : F} (hx : (0 : F) < x) (n : Nat) : (0 : F) < trigPowF x n := by
  induction n with
  | zero => exact OrderedField.zero_lt_one
  | succ k ih => rw [powF_succ]; exact OrderedField.mul_pos ih hx

theorem powF_le_mono {x y : F} (hx : (0 : F) ≤ x) (hxy : x ≤ y) (n : Nat) :
    trigPowF x n ≤ trigPowF y n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    rw [powF_succ, powF_succ]
    exact ct_mul_le_mul_nonneg (powF_nonneg hx k) hx ih hxy

theorem powF_two_ge_succ (n : Nat) : natCastF (n + 1) ≤ trigPowF (2 : F) n := by
  induction n with
  | zero => rw [natCastF_one, powF_zero]; exact le_refl 1
  | succ k ih =>
    rw [powF_succ]
    have h2 : trigPowF (2 : F) k * 2 = trigPowF (2 : F) k + trigPowF (2 : F) k := by
      have : (2 : F) = 1 + 1 := rfl
      rw [this, mul_add, mul_one]
    rw [h2, natCastF_succ]
    have h1 : (1 : F) ≤ trigPowF (2 : F) k :=
      ct_le_trans (by
        rw [← natCastF_one]
        exact natCastF_le_mono (Nat.succ_pos k)) ih
    exact ct_add_le_add ih h1

theorem powF_two_sided {x R : F} (hR : (0 : F) ≤ R) (hx : -R ≤ x ∧ x ≤ R) (n : Nat) :
    -trigPowF R n ≤ trigPowF x n ∧ trigPowF x n ≤ trigPowF R n := by
  induction n with
  | zero =>
    rw [powF_zero, powF_zero]
    have h01 : (0 : F) ≤ 1 := le_of_lt OrderedField.zero_lt_one
    have hneg : (-1 : F) ≤ 0 := by have h := ct_neg_le_neg h01; rw [neg_zero] at h; exact h
    exact ⟨ct_le_trans hneg h01, le_refl _⟩
  | succ k ih =>
    rw [powF_succ, powF_succ]
    exact ct_two_sided_mul_two (powF_nonneg hR k) hR ih hx

def ctSum (f : Nat → F) : Nat → F
  | 0     => f 0
  | n + 1 => ctSum f n + f (n + 1)

theorem ctSum_zero (f : Nat → F) : ctSum f 0 = f 0 := rfl

theorem ctSum_succ (f : Nat → F) (n : Nat) : ctSum f (n + 1) = ctSum f n + f (n + 1) := rfl

theorem ctSum_congr {f g : Nat → F} {N : Nat} (h : ∀ k : Nat, k ≤ N → f k = g k) :
    ctSum f N = ctSum g N := by
  induction N with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    rw [ctSum_succ, ctSum_succ, ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl _)]

theorem ctSum_add (f g : Nat → F) (N : Nat) :
    ctSum (fun k => f k + g k) N = ctSum f N + ctSum g N := by
  induction N with
  | zero => rfl
  | succ k ih => rw [ctSum_succ, ctSum_succ, ctSum_succ, ih, add_add_add_comm]

theorem ctSum_sub (f g : Nat → F) (N : Nat) :
    ctSum (fun k => f k - g k) N = ctSum f N - ctSum g N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [ctSum_succ, ctSum_succ, ctSum_succ, ih,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm]

theorem ctSum_neg (f : Nat → F) (N : Nat) : ctSum (fun k => -f k) N = -ctSum f N := by
  induction N with
  | zero => rfl
  | succ k ih => rw [ctSum_succ, ctSum_succ, ih, neg_add]

theorem ctSum_const_zero (N : Nat) : ctSum (fun _ : Nat => (0 : F)) N = 0 := by
  induction N with
  | zero => rfl
  | succ k ih => rw [ctSum_succ, ih, add_zero]

theorem ctSum_mul_left (c : F) (f : Nat → F) (N : Nat) :
    c * ctSum f N = ctSum (fun k => c * f k) N := by
  induction N with
  | zero => rfl
  | succ k ih => rw [ctSum_succ, ctSum_succ, mul_add, ih]

theorem ctSum_mul_right (f : Nat → F) (c : F) (N : Nat) :
    ctSum f N * c = ctSum (fun k => f k * c) N := by
  induction N with
  | zero => rfl
  | succ k ih => rw [ctSum_succ, ctSum_succ, add_mul, ih]

theorem ctSum_le_ctSum {f g : Nat → F} {N : Nat} (h : ∀ k : Nat, k ≤ N → f k ≤ g k) :
    ctSum f N ≤ ctSum g N := by
  induction N with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    rw [ctSum_succ, ctSum_succ]
    exact ct_add_le_add (ih (fun i hi => h i (Nat.le_succ_of_le hi))) (h (k + 1) (Nat.le_refl _))

theorem ctSum_two_sided {f g : Nat → F} {N : Nat}
    (h : ∀ k : Nat, k ≤ N → -g k ≤ f k ∧ f k ≤ g k) :
    -ctSum g N ≤ ctSum f N ∧ ctSum f N ≤ ctSum g N := by
  constructor
  · rw [← ctSum_neg]
    exact ctSum_le_ctSum (fun k hk => (h k hk).1)
  · exact ctSum_le_ctSum (fun k hk => (h k hk).2)

theorem ctSum_nonneg {f : Nat → F} {N : Nat} (h : ∀ k : Nat, k ≤ N → (0 : F) ≤ f k) :
    (0 : F) ≤ ctSum f N := by
  rw [← ctSum_const_zero (F := F) N]
  exact ctSum_le_ctSum h

theorem ctSum_pair_even_odd (f : Nat → F) (M : Nat) :
    ctSum f (2 * M + 1) = ctSum (fun j => f (2 * j)) M + ctSum (fun j => f (2 * j + 1)) M := by
  induction M with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by
      have := Nat.mul_succ 2 k
      rw [this]
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by
      have := Nat.mul_succ 2 k
      rw [this]
    rw [h1, ctSum_succ, ctSum_succ, ih, ← h2, ctSum_succ, ctSum_succ, add_add_add_comm, add_assoc]

theorem ctSum_mul_ctSum (f g : Nat → F) (N : Nat) :
    ctSum f N * ctSum g N = ctSum (fun j => ctSum (fun k => f j * g k) N) N := by
  rw [ctSum_mul_right]
  exact ctSum_congr (fun j _ => ctSum_mul_left (f j) g N)

theorem ctSum_swap (f : Nat → Nat → F) (M N : Nat) :
    ctSum (fun i => ctSum (fun j => f i j) N) M =
    ctSum (fun j => ctSum (fun i => f i j) M) N := by
  induction M with
  | zero => rfl
  | succ k ih =>
    rw [ctSum_succ, ih, ← ctSum_add]
    exact ctSum_congr (fun j _ => rfl)

theorem ctSum_shift_split (f : Nat → F) (N M : Nat) (h : N < M) :
    ctSum f M - ctSum f N = ctSum (fun j => f (N + 1 + j)) (M - (N + 1)) := by
  induction M with
  | zero => exact False.elim (Nat.not_lt_zero N h)
  | succ k ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl heq =>
      rw [heq, Nat.sub_self, ctSum_zero, ctSum_succ, add_comm (ctSum f k), add_sub_cancel, Nat.add_zero]
    | inr hlt =>
      have hsub : k + 1 - (N + 1) = (k - (N + 1)) + 1 :=
        ct_nat_succ_sub (Nat.succ_le_of_lt hlt)
      rw [hsub, ctSum_succ, ctSum_succ, sub_eq_add_neg,
          add_assoc (ctSum f k) (f (k + 1)) (-ctSum f N),
          add_comm (f (k + 1)) (-ctSum f N),
          ← add_assoc (ctSum f k) (-ctSum f N) (f (k + 1)),
          ← sub_eq_add_neg, ih hlt]
      have hidx : N + 1 + (k - (N + 1) + 1) = k + 1 := by
        rw [← hsub, ct_nat_add_sub_cancel' (Nat.succ_le_of_lt h)]
      rw [hidx]

theorem ctSum_binomial (a b : F) (n : Nat) :
    trigPowF (a + b) n = ctSum (fun k => natCastF (chooseN n k) * trigPowF a (n - k) * trigPowF b k) n := by
  induction n with
  | zero =>
    rw [powF_zero, ctSum_zero, chooseN_zero, natCastF_one, one_mul,
        Nat.sub_self, powF_zero, powF_zero, mul_one]
  | succ m ih =>
    rw [powF_succ, ih, ctSum_mul_right]
    have hsplit :
        ctSum (fun k => natCastF (chooseN m k) * trigPowF a (m - k) * trigPowF b k * a) m +
        ctSum (fun k => natCastF (chooseN m k) * trigPowF a (m - k) * trigPowF b k * b) m =
        ctSum (fun k => natCastF (chooseN (m + 1) k) * trigPowF a (m + 1 - k) * trigPowF b k) (m + 1) := by
      have step : ∀ M : Nat,
          M ≤ m →
          ctSum (fun k => natCastF (chooseN m k) * trigPowF a (m - k) * trigPowF b k * a) M +
          ctSum (fun k => natCastF (chooseN m k) * trigPowF a (m - k) * trigPowF b k * b) M =
          ctSum (fun k => natCastF (chooseN (m + 1) k) * trigPowF a (m + 1 - k) * trigPowF b k) M +
          natCastF (chooseN m M) * trigPowF a (m - M) * trigPowF b (M + 1) := by
        intro M hM
        induction M with
        | zero =>
          rw [ctSum_zero, ctSum_zero, ctSum_zero, chooseN_zero, chooseN_zero,
              Nat.sub_zero, Nat.sub_zero, powF_zero, mul_one, mul_one,
              natCastF_one, one_mul, one_mul,
              powF_succ a m, powF_succ b 0, powF_zero, one_mul]
        | succ k ihk =>
          have hk : k ≤ m := Nat.le_of_succ_le hM
          rw [ctSum_succ, ctSum_succ, add_add_add_comm, ihk hk,
              ctSum_succ (fun k => natCastF (chooseN (m + 1) k) * trigPowF a (m + 1 - k) * trigPowF b k)]
          rw [add_assoc, add_assoc]
          apply congrArg (fun x => _ + x)
          have hsub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
          have ha_pow : trigPowF a (m - (k + 1)) * a = trigPowF a (m - k) := by
            have h1 : m - k = (m - (k + 1)) + 1 :=
              ct_nat_add_right_cancel (m := k) (by
                rw [ct_nat_sub_add_cancel hk, Nat.add_right_comm]
                exact (ct_nat_sub_add_cancel hM).symm)
            rw [h1, powF_succ]
          have hterm1 : natCastF (chooseN m k) * trigPowF a (m - k) * trigPowF b (k + 1) +
                        natCastF (chooseN m (k + 1)) * trigPowF a (m - (k + 1)) * trigPowF b (k + 1) * a =
                        natCastF (chooseN (m + 1) (k + 1)) * trigPowF a (m + 1 - (k + 1)) * trigPowF b (k + 1) := by
            rw [hsub]
            have hrew : natCastF (chooseN m (k + 1)) * trigPowF a (m - (k + 1)) * trigPowF b (k + 1) * a =
                        natCastF (chooseN m (k + 1)) * trigPowF a (m - k) * trigPowF b (k + 1) := by
              rw [mul_assoc _ (trigPowF b (k + 1)) a,
                  mul_comm (trigPowF b (k + 1)) a,
                  ← mul_assoc _ a (trigPowF b (k + 1)),
                  mul_assoc (natCastF (chooseN m (k + 1))) (trigPowF a (m - (k + 1))) a,
                  ha_pow]
            rw [hrew, ← add_mul, ← add_mul]
            have hc : (natCastF (chooseN m k) : F) + natCastF (chooseN m (k + 1)) =
                      natCastF (chooseN (m + 1) (k + 1)) := by
              rw [← natCastF_add]; rfl
            rw [hc]
          have hterm2 : natCastF (chooseN m (k + 1)) * trigPowF a (m - (k + 1)) * trigPowF b (k + 1) * b =
                        natCastF (chooseN m (k + 1)) * trigPowF a (m - (k + 1)) * trigPowF b (k + 2) := by
            rw [mul_assoc _ (trigPowF b (k + 1)) b, ← powF_succ b (k + 1)]
          rw [← add_assoc, hterm1, hterm2]
      have hfull := step m (Nat.le_refl m)
      rw [hfull, ctSum_succ (fun k => natCastF (chooseN (m + 1) k) * trigPowF a (m + 1 - k) * trigPowF b k),
          chooseN_self, chooseN_self, Nat.sub_self, Nat.sub_self]
    rw [← hsplit, ← ctSum_add]
    exact ctSum_congr (fun k _ => mul_add _ a b)

theorem powF_add_div_fact (a b : F) (n : Nat) :
    trigPowF (a + b) n / factF n =
    ctSum (fun k => (trigPowF a (n - k) / factF (n - k)) * (trigPowF b k / factF k)) n := by
  rw [ctSum_binomial, div_eq_mul_inv, ctSum_mul_right]
  refine ctSum_congr (fun k hk => ?_)
  rw [← div_eq_mul_inv, ct_div_mul_div (factF_ne_zero (n - k)) (factF_ne_zero k)]
  have hmul : (natCastF (chooseN n k) : F) * (factF k * factF (n - k)) = factF n := by
    show (natCastF (chooseN n k) : F) * (natCastF (factNat k) * natCastF (factNat (n - k))) =
         natCastF (factNat n)
    rw [← natCastF_mul, ← natCastF_mul, chooseN_mul_fact n k hk]
  have hd1 : (factF (n - k) : F) * factF k ≠ 0 :=
    ne_of_gt (OrderedField.mul_pos (factF_pos (n - k)) (factF_pos k))
  have hd2 : (factF n : F) ≠ 0 := factF_ne_zero n
  have hcross : (natCastF (chooseN n k) * trigPowF a (n - k) * trigPowF b k) * (factF (n - k) * factF k) =
                (trigPowF a (n - k) * trigPowF b k) * factF n := by
    rw [mul_comm (factF (n - k)) (factF k),
        mul_assoc (natCastF (chooseN n k)) (trigPowF a (n - k)) (trigPowF b k),
        mul_assoc (natCastF (chooseN n k)) _ (factF k * factF (n - k)),
        mul_comm (trigPowF a (n - k) * trigPowF b k) (factF k * factF (n - k)),
        ← mul_assoc, hmul, mul_comm]
  have heq : (natCastF (chooseN n k) * trigPowF a (n - k) * trigPowF b k) / factF n =
             (trigPowF a (n - k) * trigPowF b k) / (factF (n - k) * factF k) := by
    have h1 := congrArg (fun x => x / (factF n * (factF (n - k) * factF k))) hcross
    dsimp only at h1
    have hl : (natCastF (chooseN n k) * trigPowF a (n - k) * trigPowF b k) * (factF (n - k) * factF k) /
              (factF n * (factF (n - k) * factF k)) =
              (natCastF (chooseN n k) * trigPowF a (n - k) * trigPowF b k) / factF n := by
      rw [← ct_div_mul_div hd2 hd1, ct_div_self hd1, mul_one]
    have hr : (trigPowF a (n - k) * trigPowF b k) * factF n /
              (factF n * (factF (n - k) * factF k)) =
              (trigPowF a (n - k) * trigPowF b k) / (factF (n - k) * factF k) := by
      rw [mul_comm (factF n) (factF (n - k) * factF k),
          ← ct_div_mul_div hd1 hd2, ct_div_self hd2, mul_one]
    rw [hl, hr] at h1
    exact h1
  exact heq

end OrderedFieldHelpers

/-! ## Section 3: Complex Exponential, `cos`, `sin`, and Entire `sinc` Taylor Series -/

section TaylorSeries

variable {F : Type u} [OrderedField F]

def cpow (z : ComplexExt F) : Nat → ComplexExt F
  | 0     => ComplexExt.one
  | n + 1 => cpow z n * z

theorem cpow_zero (z : ComplexExt F) : cpow z 0 = ComplexExt.one := rfl

theorem cpow_succ (z : ComplexExt F) (n : Nat) : cpow z (n + 1) = cpow z n * z := rfl

theorem cpow_add (z : ComplexExt F) (m n : Nat) : cpow z (m + n) = cpow z m * cpow z n := by
  induction n with
  | zero => rw [Nat.add_zero, cpow_zero, ComplexExt.mul_one]
  | succ k ih => rw [Nat.add_succ, cpow_succ, ih, cpow_succ, ComplexExt.mul_assoc]

theorem cpow_I_mul_even (θ : F) (j : Nat) :
    cpow (⟨0, θ⟩ : ComplexExt F) (2 * j) = ⟨trigPowF (-1) j * trigPowF θ (2 * j), 0⟩ := by
  induction j with
  | zero =>
    apply ComplexExt.ext
    · change (1 : F) = 1 * 1; rw [mul_one]
    · rfl
  | succ k ih =>
    have heq : 2 * (k + 1) = 2 * k + 2 := Nat.mul_succ 2 k
    rw [heq, cpow_succ, cpow_succ, ih]
    apply ComplexExt.ext
    · change (trigPowF (-1) k * trigPowF θ (2 * k) * 0 - 0 * θ) * 0 -
             (trigPowF (-1) k * trigPowF θ (2 * k) * θ + 0 * 0) * θ =
             (trigPowF (-1) k * (-1)) * (trigPowF θ (2 * k) * θ * θ)
      rw [mul_zero, zero_mul, add_zero, ct_zero_sub,
          mul_neg, mul_one, neg_mul,
          mul_assoc (trigPowF (-1) k) (trigPowF θ (2 * k)) θ,
          mul_assoc (trigPowF (-1) k) (trigPowF θ (2 * k) * θ) θ,
          mul_assoc (trigPowF θ (2 * k)) θ θ]
    · change (trigPowF (-1) k * trigPowF θ (2 * k) * 0 - 0 * θ) * θ +
             (trigPowF (-1) k * trigPowF θ (2 * k) * θ + 0 * 0) * 0 = 0
      rw [mul_zero, zero_mul, sub_self, zero_mul, mul_zero, add_zero]

theorem cpow_I_mul_odd (θ : F) (j : Nat) :
    cpow (⟨0, θ⟩ : ComplexExt F) (2 * j + 1) = ⟨0, trigPowF (-1) j * trigPowF θ (2 * j + 1)⟩ := by
  rw [cpow_succ, cpow_I_mul_even]
  apply ComplexExt.ext
  · change trigPowF (-1) j * trigPowF θ (2 * j) * 0 - 0 * θ = 0
    rw [mul_zero, zero_mul, sub_self]
  · change trigPowF (-1) j * trigPowF θ (2 * j) * θ + 0 * 0 =
           trigPowF (-1) j * (trigPowF θ (2 * j) * θ)
    rw [mul_zero, add_zero, mul_assoc]

def ctSumC (f : Nat → ComplexExt F) : Nat → ComplexExt F
  | 0     => f 0
  | n + 1 => ctSumC f n + f (n + 1)

theorem ctSumC_re (f : Nat → ComplexExt F) (N : Nat) :
    (ctSumC f N).re = ctSum (fun k => (f k).re) N := by
  induction N with
  | zero => rfl
  | succ k ih => change (ctSumC f k).re + (f (k + 1)).re = _; rw [ih]; rfl

theorem ctSumC_im (f : Nat → ComplexExt F) (N : Nat) :
    (ctSumC f N).im = ctSum (fun k => (f k).im) N := by
  induction N with
  | zero => rfl
  | succ k ih => change (ctSumC f k).im + (f (k + 1)).im = _; rw [ih]; rfl

def cexpTerm (θ : F) (k : Nat) : ComplexExt F :=
  ComplexExt.smul (inv (factF k)) (cpow (⟨0, θ⟩ : ComplexExt F) k)

def cexpImagTaylor (θ : F) (N : Nat) : ComplexExt F :=
  ctSumC (cexpTerm θ) N

def cosTerm (θ : F) (j : Nat) : F :=
  trigPowF (-1) j * (trigPowF θ (2 * j) / factF (2 * j))

def sinTerm (θ : F) (j : Nat) : F :=
  trigPowF (-1) j * (trigPowF θ (2 * j + 1) / factF (2 * j + 1))

def sincTerm (u : F) (j : Nat) : F :=
  trigPowF (-1) j * (trigPowF u (2 * j) / factF (2 * j + 1))

def cosTaylor (θ : F) (M : Nat) : F := ctSum (cosTerm θ) M

def sinTaylor (θ : F) (M : Nat) : F := ctSum (sinTerm θ) M

def sincTaylor (u : F) (M : Nat) : F := ctSum (sincTerm u) M

def trigExpTaylor (x : F) (N : Nat) : F := ctSum (fun k => trigPowF x k / factF k) N

theorem cexpTerm_even_re (θ : F) (j : Nat) : (cexpTerm θ (2 * j)).re = cosTerm θ j := by
  change inv (factF (2 * j)) * (cpow (⟨0, θ⟩ : ComplexExt F) (2 * j)).re =
         trigPowF (-1) j * (trigPowF θ (2 * j) / factF (2 * j))
  rw [cpow_I_mul_even, div_eq_mul_inv,
      mul_comm (trigPowF (-1) j) (trigPowF θ (2 * j)),
      ← mul_assoc, mul_comm (inv (factF (2 * j))) (trigPowF θ (2 * j)),
      mul_assoc, mul_comm (inv (factF (2 * j))) (trigPowF (-1) j),
      ← mul_assoc, mul_comm (trigPowF θ (2 * j)) (trigPowF (-1) j), mul_assoc]

theorem cexpTerm_even_im (θ : F) (j : Nat) : (cexpTerm θ (2 * j)).im = 0 := by
  change inv (factF (2 * j)) * (cpow (⟨0, θ⟩ : ComplexExt F) (2 * j)).im = 0
  rw [cpow_I_mul_even, mul_zero]

theorem cexpTerm_odd_re (θ : F) (j : Nat) : (cexpTerm θ (2 * j + 1)).re = 0 := by
  change inv (factF (2 * j + 1)) * (cpow (⟨0, θ⟩ : ComplexExt F) (2 * j + 1)).re = 0
  rw [cpow_I_mul_odd, mul_zero]

theorem cexpTerm_odd_im (θ : F) (j : Nat) : (cexpTerm θ (2 * j + 1)).im = sinTerm θ j := by
  change inv (factF (2 * j + 1)) * (cpow (⟨0, θ⟩ : ComplexExt F) (2 * j + 1)).im =
         trigPowF (-1) j * (trigPowF θ (2 * j + 1) / factF (2 * j + 1))
  rw [cpow_I_mul_odd, div_eq_mul_inv,
      mul_comm (trigPowF (-1) j) (trigPowF θ (2 * j + 1)),
      ← mul_assoc, mul_comm (inv (factF (2 * j + 1))) (trigPowF θ (2 * j + 1)),
      mul_assoc, mul_comm (inv (factF (2 * j + 1))) (trigPowF (-1) j),
      ← mul_assoc, mul_comm (trigPowF θ (2 * j + 1)) (trigPowF (-1) j), mul_assoc]

theorem cexpImagTaylor_split (θ : F) (M : Nat) :
    cexpImagTaylor θ (2 * M + 1) = ⟨cosTaylor θ M, sinTaylor θ M⟩ := by
  apply ComplexExt.ext
  · rw [cexpImagTaylor, ctSumC_re, ctSum_pair_even_odd]
    have h1 : ctSum (fun j => (cexpTerm θ (2 * j)).re) M = cosTaylor θ M :=
      ctSum_congr (fun j _ => cexpTerm_even_re θ j)
    have h2 : ctSum (fun j => (cexpTerm θ (2 * j + 1)).re) M = 0 := by
      rw [ctSum_congr (fun j _ => cexpTerm_odd_re θ j), ctSum_const_zero]
    rw [h1, h2, add_zero]
  · rw [cexpImagTaylor, ctSumC_im, ctSum_pair_even_odd]
    have h1 : ctSum (fun j => (cexpTerm θ (2 * j)).im) M = 0 := by
      rw [ctSum_congr (fun j _ => cexpTerm_even_im θ j), ctSum_const_zero]
    have h2 : ctSum (fun j => (cexpTerm θ (2 * j + 1)).im) M = sinTaylor θ M :=
      ctSum_congr (fun j _ => cexpTerm_odd_im θ j)
    rw [h1, h2, zero_add]

theorem mul_sincTaylor_eq_sinTaylor (u : F) (M : Nat) :
    u * sincTaylor u M = sinTaylor u M := by
  rw [sincTaylor, sinTaylor, ctSum_mul_left]
  refine ctSum_congr (fun j _ => ?_)
  change u * (trigPowF (-1) j * (trigPowF u (2 * j) / factF (2 * j + 1))) =
         trigPowF (-1) j * ((trigPowF u (2 * j) * u) / factF (2 * j + 1))
  rw [mul_comm u, mul_assoc, ct_div_mul_eq_mul_div,
      mul_comm (trigPowF u (2 * j)) u]

theorem cosTaylor_zero (M : Nat) : cosTaylor (0 : F) M = 1 := by
  induction M with
  | zero =>
    change trigPowF (-1 : F) 0 * (trigPowF (0 : F) 0 / factF 0) = 1
    rw [powF_zero, powF_zero, factF_zero, ct_div_one, mul_one]
  | succ k ih =>
    rw [cosTaylor, ctSum_succ, ← cosTaylor, ih]
    have hterm : cosTerm (0 : F) (k + 1) = 0 := by
      change trigPowF (-1 : F) (k + 1) * (trigPowF (0 : F) (2 * (k + 1)) / factF (2 * (k + 1))) = 0
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := Nat.mul_succ 2 k
      rw [heq, powF_zero_succ, ct_zero_div, mul_zero]
    rw [hterm, add_zero]

theorem sinTaylor_zero (M : Nat) : sinTaylor (0 : F) M = 0 := by
  rw [← mul_sincTaylor_eq_sinTaylor, zero_mul]

theorem sincTaylor_zero (M : Nat) : sincTaylor (0 : F) M = 1 := by
  induction M with
  | zero =>
    change trigPowF (-1 : F) 0 * (trigPowF (0 : F) 0 / factF 1) = 1
    rw [powF_zero, powF_zero, factF_succ, natCastF_one, factF_zero, mul_one, ct_div_one, mul_one]
  | succ k ih =>
    rw [sincTaylor, ctSum_succ, ← sincTaylor, ih]
    have hterm : sincTerm (0 : F) (k + 1) = 0 := by
      change trigPowF (-1 : F) (k + 1) * (trigPowF (0 : F) (2 * (k + 1)) / factF (2 * (k + 1) + 1)) = 0
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := Nat.mul_succ 2 k
      rw [heq, powF_zero_succ, ct_zero_div, mul_zero]
    rw [hterm, add_zero]

theorem cosTaylor_neg (θ : F) (M : Nat) : cosTaylor (-θ) M = cosTaylor θ M := by
  refine ctSum_congr (fun j _ => ?_)
  change trigPowF (-1) j * (trigPowF (-θ) (2 * j) / factF (2 * j)) =
         trigPowF (-1) j * (trigPowF θ (2 * j) / factF (2 * j))
  rw [powF_neg θ, powF_neg_one_even, one_mul]

theorem sinTaylor_neg (θ : F) (M : Nat) : sinTaylor (-θ) M = -sinTaylor θ M := by
  rw [sinTaylor, sinTaylor, ← ctSum_neg]
  refine ctSum_congr (fun j _ => ?_)
  change trigPowF (-1) j * (trigPowF (-θ) (2 * j + 1) / factF (2 * j + 1)) =
         -(trigPowF (-1) j * (trigPowF θ (2 * j + 1) / factF (2 * j + 1)))
  rw [powF_neg θ, powF_neg_one_odd, neg_mul, one_mul, ct_neg_div, mul_neg]

theorem sincTaylor_neg (u : F) (M : Nat) : sincTaylor (-u) M = sincTaylor u M := by
  refine ctSum_congr (fun j _ => ?_)
  change trigPowF (-1) j * (trigPowF (-u) (2 * j) / factF (2 * j + 1)) =
         trigPowF (-1) j * (trigPowF u (2 * j) / factF (2 * j + 1))
  rw [powF_neg u, powF_neg_one_even, one_mul]

private theorem ct_even_or_odd (n : Nat) : (∃ k : Nat, n = 2 * k) ∨ (∃ k : Nat, n = 2 * k + 1) := by
  induction n with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ m ih =>
    cases ih with
    | inl h =>
      match h with
      | ⟨k, hk⟩ => exact Or.inr ⟨k, by rw [hk]⟩
    | inr h =>
      match h with
      | ⟨k, hk⟩ => exact Or.inl ⟨k + 1, by rw [hk, Nat.mul_succ]⟩

theorem cexpImagTaylor_conj (θ : F) (N : Nat) :
    ComplexExt.conj (cexpImagTaylor θ N) = cexpImagTaylor (-θ) N := by
  induction N with
  | zero =>
    apply ComplexExt.ext
    · change (cexpTerm θ 0).re = (cexpTerm (-θ) 0).re; rfl
    · change -(cexpTerm θ 0).im = (cexpTerm (-θ) 0).im
      have h1 : (cexpTerm θ 0).im = 0 := cexpTerm_even_im θ 0
      have h2 : (cexpTerm (-θ) 0).im = 0 := cexpTerm_even_im (-θ) 0
      rw [h1, h2, neg_zero]
  | succ k ih =>
    apply ComplexExt.ext
    · have hre : (cexpImagTaylor θ k).re = (cexpImagTaylor (-θ) k).re := by
        have h := congrArg ComplexExt.re ih; exact h
      change (cexpImagTaylor θ k).re + (cexpTerm θ (k + 1)).re =
             (cexpImagTaylor (-θ) k).re + (cexpTerm (-θ) (k + 1)).re
      rw [hre]
      apply congrArg (fun x => (cexpImagTaylor (-θ) k).re + x)
      cases ct_even_or_odd (k + 1) with
      | inl hev =>
        match hev with
        | ⟨j, hj⟩ =>
          rw [hj, cexpTerm_even_re, cexpTerm_even_re]
          change trigPowF (-1) j * (trigPowF θ (2 * j) / factF (2 * j)) =
                 trigPowF (-1) j * (trigPowF (-θ) (2 * j) / factF (2 * j))
          rw [powF_neg θ, powF_neg_one_even, one_mul]
      | inr hodd =>
        match hodd with
        | ⟨j, hj⟩ =>
          rw [hj, cexpTerm_odd_re, cexpTerm_odd_re]
    · have him : -(cexpImagTaylor θ k).im = (cexpImagTaylor (-θ) k).im :=
        congrArg ComplexExt.im ih
      change -((cexpImagTaylor θ k).im + (cexpTerm θ (k + 1)).im) =
             (cexpImagTaylor (-θ) k).im + (cexpTerm (-θ) (k + 1)).im
      rw [neg_add, him]
      apply congrArg (fun x => (cexpImagTaylor (-θ) k).im + x)
      cases ct_even_or_odd (k + 1) with
      | inl hev =>
        match hev with
        | ⟨j, hj⟩ =>
          rw [hj, cexpTerm_even_im, cexpTerm_even_im, neg_zero]
      | inr hodd =>
        match hodd with
        | ⟨j, hj⟩ =>
          rw [hj, cexpTerm_odd_im, cexpTerm_odd_im]
          change -(trigPowF (-1) j * (trigPowF θ (2 * j + 1) / factF (2 * j + 1))) =
                 trigPowF (-1) j * (trigPowF (-θ) (2 * j + 1) / factF (2 * j + 1))
          rw [powF_neg θ, powF_neg_one_odd, neg_mul, one_mul, ct_neg_div, mul_neg]

theorem cexpTerm_norm_bound {θ R : F} (hR : (0 : F) ≤ R) (hθ : -R ≤ θ ∧ θ ≤ R) (k : Nat) :
    (-(trigPowF R k / factF k) ≤ (cexpTerm θ k).re ∧ (cexpTerm θ k).re ≤ trigPowF R k / factF k) ∧
    (-(trigPowF R k / factF k) ≤ (cexpTerm θ k).im ∧ (cexpTerm θ k).im ≤ trigPowF R k / factF k) := by
  have hnn : (0 : F) ≤ trigPowF R k / factF k :=
    div_nonneg_ct (powF_nonneg hR k) (factF_pos k)
  have hneg_le : -(trigPowF R k / factF k) ≤ 0 := by
    have h := ct_neg_le_neg hnn; rw [neg_zero] at h; exact h
  have hpow := powF_two_sided hR hθ k
  have hdiv : -(trigPowF R k / factF k) ≤ trigPowF θ k / factF k ∧
              trigPowF θ k / factF k ≤ trigPowF R k / factF k :=
    ⟨by rw [← ct_neg_div]; exact ct_div_le_div_of_nonneg_right hpow.1 (factF_pos k),
     ct_div_le_div_of_nonneg_right hpow.2 (factF_pos k)⟩
  have sign_bound : ∀ (j m : Nat),
      -(trigPowF R m / factF m) ≤ trigPowF θ m / factF m ∧ trigPowF θ m / factF m ≤ trigPowF R m / factF m →
      -(trigPowF R m / factF m) ≤ trigPowF (-1) j * (trigPowF θ m / factF m) ∧
      trigPowF (-1) j * (trigPowF θ m / factF m) ≤ trigPowF R m / factF m := by
    intro j m hm
    cases ct_even_or_odd j with
    | inl hje =>
      match hje with
      | ⟨t, ht⟩ =>
        rw [ht, powF_neg_one_even, one_mul]; exact hm
    | inr hjo =>
      match hjo with
      | ⟨t, ht⟩ =>
        rw [ht, powF_neg_one_odd, neg_mul, one_mul]
        exact ⟨ct_neg_le_neg hm.2, by have h := ct_neg_le_neg hm.1; rw [neg_neg] at h; exact h⟩
  cases ct_even_or_odd k with
  | inl hev =>
    match hev with
    | ⟨j, hj⟩ =>
      rw [hj] at hdiv hnn hneg_le
      rw [hj, cexpTerm_even_re, cexpTerm_even_im]
      exact ⟨sign_bound j (2 * j) hdiv, ⟨hneg_le, hnn⟩⟩
  | inr hodd =>
    match hodd with
    | ⟨j, hj⟩ =>
      rw [hj] at hdiv hnn hneg_le
      rw [hj, cexpTerm_odd_re, cexpTerm_odd_im]
      exact ⟨⟨hneg_le, hnn⟩, sign_bound j (2 * j + 1) hdiv⟩

/-! ### Exact Nilpotent `TrigJet2 F` Witness (`lift06_JosephsonTrigLaw`) -/

structure TrigJet2 (F : Type u) where
  c0 : F
  c1 : F
  c2 : F

namespace TrigJet2

def zero : TrigJet2 F := ⟨0, 0, 0⟩
def one  : TrigJet2 F := ⟨1, 0, 0⟩
def add (a b : TrigJet2 F) : TrigJet2 F := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
def neg (a : TrigJet2 F) : TrigJet2 F := ⟨-a.c0, -a.c1, -a.c2⟩
def sub (a b : TrigJet2 F) : TrigJet2 F := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
def mul (a b : TrigJet2 F) : TrigJet2 F :=
  ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩
def half (a : TrigJet2 F) : TrigJet2 F := ⟨a.c0 / 2, a.c1 / 2, a.c2 / 2⟩

instance : Add (TrigJet2 F) := ⟨add⟩
instance : Neg (TrigJet2 F) := ⟨neg⟩
instance : Sub (TrigJet2 F) := ⟨sub⟩
instance : Mul (TrigJet2 F) := ⟨mul⟩

omit [OrderedField F] in
theorem ext {a b : TrigJet2 F} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) :
    a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; rfl

end TrigJet2

def sinJ (φ : TrigJet2 F) : TrigJet2 F := ⟨0, φ.c1, φ.c2⟩
def cosJ (φ : TrigJet2 F) : TrigJet2 F := ⟨1, 0, -(sq φ.c1 / 2)⟩
def sincJ (_ : TrigJet2 F) : TrigJet2 F := TrigJet2.one

theorem sinJ_zero : sinJ (TrigJet2.zero : TrigJet2 F) = TrigJet2.zero := rfl

theorem cosJ_zero : cosJ (TrigJet2.zero : TrigJet2 F) = TrigJet2.one := by
  apply TrigJet2.ext
  · rfl
  · rfl
  · change -(sq (0 : F) / 2) = 0
    rw [ct_sq_eq_mul, mul_zero, ct_zero_div, neg_zero]

theorem sinJ_neg (φ : TrigJet2 F) : sinJ (-φ) = -sinJ φ := by
  apply TrigJet2.ext
  · exact neg_zero.symm
  · rfl
  · rfl

theorem cosJ_neg (φ : TrigJet2 F) : cosJ (-φ) = cosJ φ := by
  apply TrigJet2.ext
  · rfl
  · rfl
  · change -(sq (-φ.c1) / 2) = -(sq φ.c1 / 2)
    rw [ct_sq_neg]

theorem pythagoras_jet2 (φ : TrigJet2 F) :
    sinJ φ * sinJ φ + cosJ φ * cosJ φ = TrigJet2.one := by
  apply TrigJet2.ext
  · change (0 * 0) + (1 * 1) = 1
    rw [mul_zero, zero_add, mul_one]
  · change (0 * φ.c1 + φ.c1 * 0) + (1 * 0 + 0 * 1) = 0
    rw [zero_mul, mul_zero, add_zero, zero_add, one_mul, zero_mul, add_zero]
  · change (0 * φ.c2 + φ.c1 * φ.c1 + φ.c2 * 0) +
           (1 * (-(sq φ.c1 / 2)) + 0 * 0 + (-(sq φ.c1 / 2)) * 1) = 0
    rw [zero_mul, mul_zero, zero_add, add_zero,
        one_mul, mul_one, mul_zero, add_zero,
        ← ct_sq_eq_mul, ← neg_add, ct_half_add_half, add_neg_cancel]

theorem cosJ_add_nil (α β : TrigJet2 F) :
    cosJ (α + β) = cosJ α * cosJ β - sinJ α * sinJ β := by
  apply TrigJet2.ext
  · change 1 = (1 * 1) - (0 * 0)
    rw [mul_one, mul_zero, sub_zero]
  · change 0 = (1 * 0 + 0 * 1) - (0 * β.c1 + α.c1 * 0)
    rw [mul_zero, zero_mul, add_zero, zero_mul, mul_zero, add_zero, sub_self]
  · change -(sq (α.c1 + β.c1) / 2) =
           (1 * (-(sq β.c1 / 2)) + 0 * 0 + (-(sq α.c1 / 2)) * 1) -
           (0 * β.c2 + α.c1 * β.c1 + α.c2 * 0)
    rw [one_mul, mul_one, mul_zero, add_zero,
        zero_mul, mul_zero, zero_add, add_zero,
        sub_eq_add_neg, add_comm (-(sq β.c1 / 2)) (-(sq α.c1 / 2)),
        ← neg_add, ← neg_add, ← ct_add_div]
    apply congrArg Neg.neg
    have hsq : sq (α.c1 + β.c1) = sq α.c1 + sq β.c1 + (α.c1 * β.c1 + α.c1 * β.c1) := by
      rw [ct_sq_eq_mul, ct_sq_eq_mul, ct_sq_eq_mul, mul_add, add_mul, add_mul,
          mul_comm β.c1 α.c1, add_add_add_comm,
          add_comm (α.c1 * β.c1) (β.c1 * β.c1),
          add_assoc (α.c1 * α.c1) (α.c1 * β.c1),
          add_comm (α.c1 * β.c1) (β.c1 * β.c1 + α.c1 * β.c1),
          add_assoc (β.c1 * β.c1) (α.c1 * β.c1),
          ← add_assoc (α.c1 * α.c1) (β.c1 * β.c1)]
    have h2 : (α.c1 * β.c1 + α.c1 * β.c1) / 2 = α.c1 * β.c1 := by
      have hm : α.c1 * β.c1 + α.c1 * β.c1 = (α.c1 * β.c1) * 2 := by
        have : (2 : F) = 1 + 1 := rfl
        rw [this, mul_add, mul_one]
      rw [hm, mul_div_cancel_right (α.c1 * β.c1) two_ne_zero]
    rw [hsq, ct_add_div, h2]

theorem sinJ_add_nil (α β : TrigJet2 F) :
    sinJ (α + β) = sinJ α * cosJ β + cosJ α * sinJ β := by
  apply TrigJet2.ext
  · change 0 = 0 * 1 + 1 * 0; rw [zero_mul, mul_zero, add_zero]
  · change α.c1 + β.c1 = (0 * 0 + α.c1 * 1) + (1 * β.c1 + 0 * 0)
    rw [mul_zero, zero_add, mul_one, one_mul, add_zero]
  · change α.c2 + β.c2 =
           (0 * (-(sq β.c1 / 2)) + α.c1 * 0 + α.c2 * 1) +
           (1 * β.c2 + 0 * β.c1 + (-(sq α.c1 / 2)) * 0)
    rw [zero_mul, mul_zero, add_zero, zero_add,
        mul_one, one_mul, zero_mul, add_zero, mul_zero, add_zero]

theorem cosJ_double_nil (φ : TrigJet2 F) :
    cosJ (φ + φ) = TrigJet2.one - (TrigJet2.add (sinJ φ * sinJ φ) (sinJ φ * sinJ φ)) := by
  rw [cosJ_add_nil]
  apply TrigJet2.ext
  · change (1 * 1) - (0 * 0) = 1 - (0 * 0 + 0 * 0)
    rw [mul_one, mul_zero, add_zero]
  · change (1 * 0 + 0 * 1) - (0 * φ.c1 + φ.c1 * 0) =
           0 - ((0 * φ.c1 + φ.c1 * 0) + (0 * φ.c1 + φ.c1 * 0))
    rw [mul_zero, zero_mul, zero_mul, mul_zero, add_zero, add_zero, sub_zero]
  · change (1 * (-(sq φ.c1 / 2)) + 0 * 0 + (-(sq φ.c1 / 2)) * 1) -
           (0 * φ.c2 + φ.c1 * φ.c1 + φ.c2 * 0) =
           0 - ((0 * φ.c2 + φ.c1 * φ.c1 + φ.c2 * 0) +
                (0 * φ.c2 + φ.c1 * φ.c1 + φ.c2 * 0))
    rw [one_mul, mul_one, mul_zero, add_zero,
        zero_mul, mul_zero, zero_add, add_zero,
        ← neg_add, ct_half_add_half, ct_zero_sub, neg_add, sub_eq_add_neg,
        ct_sq_eq_mul]

theorem cos_diff_secant_jet2 (φ₀ φ₁ : TrigJet2 F) (h0 : φ₀.c0 = 0) (h1 : φ₁.c0 = 0) :
    (TrigJet2.one - cosJ φ₁) - (TrigJet2.one - cosJ φ₀) =
    (sinJ (TrigJet2.half (φ₀ + φ₁)) * sincJ (TrigJet2.half (φ₁ - φ₀))) * (φ₁ - φ₀) := by
  apply TrigJet2.ext
  · change (1 - 1) - (1 - 1) = (0 * 1) * (φ₁.c0 - φ₀.c0)
    rw [sub_self, zero_mul, zero_mul]
  · change (0 - 0) - (0 - 0) =
           (0 * 1) * (φ₁.c1 - φ₀.c1) +
           (0 * 0 + ((φ₀.c1 + φ₁.c1) / 2) * 1) * (φ₁.c0 - φ₀.c0)
    rw [h0, h1, sub_self, sub_self, zero_mul, zero_mul, mul_zero, add_zero]
  · change (0 - (-(sq φ₁.c1 / 2))) - (0 - (-(sq φ₀.c1 / 2))) =
           (0 * 1) * (φ₁.c2 - φ₀.c2) +
           (0 * 0 + ((φ₀.c1 + φ₁.c1) / 2) * 1) * (φ₁.c1 - φ₀.c1) +
           (0 * 0 + ((φ₀.c1 + φ₁.c1) / 2) * 0 + ((φ₀.c2 + φ₁.c2) / 2) * 1) * (φ₁.c0 - φ₀.c0)
    rw [h0, h1, sub_self, mul_zero, mul_zero, zero_mul, zero_add, mul_one, add_zero,
        zero_mul, zero_add, ct_zero_sub, neg_neg, ct_zero_sub, neg_neg,
        ← ct_sub_div, ct_div_mul_eq_mul_div]
    apply congrArg (fun x => x / 2)
    rw [ct_sq_eq_mul, ct_sq_eq_mul, add_mul, mul_sub, mul_sub, mul_comm φ₁.c1 φ₀.c1,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_comm (φ₀.c1 * φ₁.c1) (-(φ₀.c1 * φ₀.c1)),
        add_comm (φ₁.c1 * φ₁.c1) (-(φ₀.c1 * φ₁.c1)),
        add_assoc (-(φ₀.c1 * φ₀.c1)) (φ₀.c1 * φ₁.c1),
        ← add_assoc (φ₀.c1 * φ₁.c1) (-(φ₀.c1 * φ₁.c1)) (φ₁.c1 * φ₁.c1),
        add_neg_cancel, zero_add,
        add_comm (-(φ₀.c1 * φ₀.c1)) (φ₁.c1 * φ₁.c1)]

end TaylorSeries

/-! ## Section 4: Computable Modulus, Cauchy Convergence & Trigonometric Laws -/

section ConvergenceAndTrigLaws

variable {F : Type u} [OrderedField F]

def TendstoZeroF (s : Nat → F) : Prop :=
  ∀ ε : F, (0 : F) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < s n ∧ s n < ε

def IsCauchyF (s : Nat → F) : Prop :=
  ∀ ε : F, (0 : F) < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → -ε < s m - s n ∧ s m - s n < ε

private theorem ct_tendstoZero_congr {s t : Nat → F} (h : ∀ n, s n = t n)
    (hs : TendstoZeroF s) : TendstoZeroF t := by
  intro ε hε
  match hs ε hε with
  | ⟨N, hN⟩ => exact ⟨N, fun n hn => by rw [← h n]; exact hN n hn⟩

private theorem ct_tendstoZero_neg {s : Nat → F} (hs : TendstoZeroF s) :
    TendstoZeroF (fun n => -s n) := by
  intro ε hε
  match hs ε hε with
  | ⟨N, hN⟩ =>
    exact ⟨N, fun n hn => by
      have h := hN n hn
      exact ⟨ct_neg_lt_neg h.2, by have h1 := ct_neg_lt_neg h.1; rw [neg_neg] at h1; exact h1⟩⟩

private theorem ct_tendstoZero_add {s t : Nat → F} (hs : TendstoZeroF s) (ht : TendstoZeroF t) :
    TendstoZeroF (fun n => s n + t n) := by
  intro ε hε
  have h2 : (0 : F) < ε / 2 := div_pos hε two_pos
  match hs (ε / 2) h2, ht (ε / 2) h2 with
  | ⟨N1, hN1⟩, ⟨N2, hN2⟩ =>
    refine ⟨N1 + N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
    have h3 := hN2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)
    have hsum := ct_add_lt_add h1.2 h3.2
    have hlow := ct_add_lt_add h1.1 h3.1
    rw [ct_half_add_half] at hsum
    rw [← neg_add, ct_half_add_half] at hlow
    exact ⟨hlow, hsum⟩

private theorem ct_tendstoZero_sub {s t : Nat → F} (hs : TendstoZeroF s) (ht : TendstoZeroF t) :
    TendstoZeroF (fun n => s n - t n) := by
  have h := ct_tendstoZero_add hs (ct_tendstoZero_neg ht)
  exact ct_tendstoZero_congr (fun n => (sub_eq_add_neg (s n) (t n)).symm) h

private theorem ct_tendstoZero_of_bound {s b : Nat → F}
    (hb : ∀ n, -b n ≤ s n ∧ s n ≤ b n) (hbt : TendstoZeroF b) : TendstoZeroF s := by
  intro ε hε
  match hbt ε hε with
  | ⟨N, hN⟩ =>
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hb n
    have h2 := (hN n hn).2
    exact ⟨ct_lt_of_lt_of_le (ct_neg_lt_neg h2) h1.1, ct_lt_of_le_of_lt h1.2 h2⟩

private theorem ct_tendstoZero_mul_bounded {s t : Nat → F} {B : F} (hB : (0 : F) < B)
    (hs : TendstoZeroF s) (ht : ∃ N0, ∀ n, N0 ≤ n → -B ≤ t n ∧ t n ≤ B) :
    TendstoZeroF (fun n => s n * t n) := by
  intro ε hε
  have h2B : (0 : F) < 2 * B := OrderedField.mul_pos two_pos hB
  have hεB : (0 : F) < ε / (2 * B) := div_pos hε h2B
  match hs (ε / (2 * B)) hεB, ht with
  | ⟨N1, hN1⟩, ⟨N0, hN0⟩ =>
    refine ⟨N1 + N0, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_add_right N1 N0) hn)
    have h2 := hN0 n (Nat.le_trans (Nat.le_add_left N0 N1) hn)
    have hprod := ct_two_sided_mul_two (le_of_lt hεB) (le_of_lt hB)
      ⟨le_of_lt h1.1, le_of_lt h1.2⟩ h2
    have hhalf_eq : (ε / (2 * B)) * B = ε / 2 := by
      rw [div_eq_mul_inv, ct_inv_mul_eq_mul_inv two_ne_zero (ne_of_gt hB),
          mul_assoc, mul_assoc, inv_mul_cancel (ne_of_gt hB), mul_one, ← div_eq_mul_inv]
    rw [hhalf_eq] at hprod
    have hlt : ε / 2 < ε := by
      have hpos : (0 : F) < ε / 2 := div_pos hε two_pos
      have := ct_add_lt_add_left hpos (ε / 2)
      rw [add_zero, ct_half_add_half] at this; exact this
    exact ⟨ct_lt_of_lt_of_le (ct_neg_lt_neg hlt) hprod.1, ct_lt_of_le_of_lt hprod.2 hlt⟩

private theorem ct_tendstoZero_const_mul {s : Nat → F} (c : F) (hs : TendstoZeroF s) :
    TendstoZeroF (fun n => c * s n) := by
  have hB : (0 : F) < (1 : F) + sq c :=
    add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg c)
  have hcb : -((1 : F) + sq c) ≤ c ∧ c ≤ (1 : F) + sq c := by
    have hsq : sq c ≤ sq ((1 : F) + sq c) := by
      have h1 : (1 : F) ≤ 1 + sq c := by
        have := ct_add_le_add_left (sq_nonneg c) (1 : F); rw [add_zero] at this; exact this
      have hc2 : sq c ≤ 1 + sq c := by
        have := ct_add_le_add_right (le_of_lt (show (0 : F) < 1 from OrderedField.zero_lt_one)) (sq c)
        rw [zero_add] at this; exact this
      rw [ct_sq_eq_mul (1 + sq c)]
      have hge := ct_mul_le_mul_of_nonneg_left h1 (le_of_lt hB)
      rw [mul_one] at hge
      exact ct_le_trans hc2 hge
    exact ct_abs_le_of_sq_le hB hsq
  exact ct_tendstoZero_congr (fun n => mul_comm (s n) c)
    (ct_tendstoZero_mul_bounded hB hs ⟨0, fun _ _ => hcb⟩)

/-- Computable factorial tail ratio bound: for `N ≥ 2 * R` (with `R : Nat`),
    each additional term shrinks by at least a factor of `1/2`. -/
def trigModulus (R E : Nat) : Nat := 2 * R + 4 * E + 2

private theorem ct_term_halving {R : F} (hR : (0 : F) ≤ R) {N : Nat}
    (hN : 2 * R ≤ natCastF (N + 1)) (j : Nat) :
    trigPowF R (N + j) / factF (N + j) ≤ (trigPowF R N / factF N) * (1 / trigPowF (2 : F) j) := by
  induction j with
  | zero =>
    rw [Nat.add_zero, powF_zero, ct_div_one, mul_one]; exact le_refl _
  | succ k ih =>
    have hstep : trigPowF R (N + (k + 1)) / factF (N + (k + 1)) =
        (trigPowF R (N + k) / factF (N + k)) * (R / natCastF (N + k + 1)) := by
      rw [Nat.add_succ, powF_succ, factF_succ,
          ct_div_mul_div (factF_ne_zero (N + k)) (natCastF_ne_zero (Nat.succ_pos _)),
          mul_comm (factF (N + k))]
    have hratio : R / natCastF (N + k + 1) ≤ (1 : F) / 2 := by
      have hge : 2 * R ≤ natCastF (N + k + 1) :=
        ct_le_trans hN (natCastF_le_mono (Nat.succ_le_succ (Nat.le_add_right N k)))
      have hpos : (0 : F) < natCastF (N + k + 1) := natCastF_pos (Nat.succ_pos _)
      have h1 : R * 2 ≤ 1 * natCastF (N + k + 1) := by
        rw [one_mul, mul_comm R 2]; exact hge
      have h2 := ct_div_le_div_of_nonneg_right h1 (OrderedField.mul_pos hpos two_pos)
      have hl : R * (2 : F) / (natCastF (N + k + 1) * (2 : F)) = R / natCastF (N + k + 1) := by
        rw [← ct_div_mul_div (ne_of_gt hpos) (two_ne_zero (F := F)), ct_div_self (two_ne_zero (F := F)), mul_one]
      have hr : (1 : F) * natCastF (N + k + 1) / (natCastF (N + k + 1) * (2 : F)) = (1 : F) / 2 := by
        rw [mul_comm (natCastF (N + k + 1)) (2 : F),
            ← ct_div_mul_div (two_ne_zero (F := F)) (ne_of_gt hpos),
            ct_div_self (ne_of_gt hpos), mul_one]
      rw [hl, hr] at h2; exact h2
    have hnn : (0 : F) ≤ trigPowF R (N + k) / factF (N + k) :=
      div_nonneg_ct (powF_nonneg hR _) (factF_pos _)
    rw [hstep]
    have h1 := ct_mul_le_mul_of_nonneg_left hratio hnn
    have h2 := ct_mul_le_mul_of_nonneg_right ih (le_of_lt (div_pos (show (0 : F) < 1 from OrderedField.zero_lt_one) two_pos))
    have hpow : (1 / trigPowF (2 : F) k) * ((1 : F) / 2) = 1 / trigPowF (2 : F) (k + 1) := by
      rw [ct_div_mul_div (ne_of_gt (powF_pos two_pos k)) two_ne_zero, mul_one, ← powF_succ]
    rw [mul_assoc, hpow] at h2
    exact ct_le_trans h1 h2

private theorem ct_sum_inv_pow2_le_two (M : Nat) :
    ctSum (fun j => (1 : F) / trigPowF (2 : F) j) M ≤ 2 := by
  have hexact : ctSum (fun j => (1 : F) / trigPowF (2 : F) j) M = 2 - 1 / trigPowF (2 : F) M := by
    induction M with
    | zero =>
      rw [ctSum_zero, powF_zero, ct_div_one]
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_sub_cancel]
    | succ k ih =>
      rw [ctSum_succ, ih]
      have hstep : 1 / trigPowF (2 : F) k - 1 / trigPowF (2 : F) (k + 1) = 1 / trigPowF (2 : F) (k + 1) := by
        have h2k : (1 : F) / trigPowF (2 : F) k = 2 / trigPowF (2 : F) (k + 1) := by
          rw [powF_succ, mul_comm (trigPowF (2 : F) k) (2 : F)]
          have : ((2 : F) * 1) / ((2 : F) * trigPowF (2 : F) k) =
                 ((2 : F) / (2 : F)) * ((1 : F) / trigPowF (2 : F) k) :=
            (ct_div_mul_div (two_ne_zero (F := F)) (ne_of_gt (powF_pos (two_pos (F := F)) k))).symm
          rw [mul_one, ct_div_self (two_ne_zero (F := F)), one_mul] at this
          exact this.symm
        rw [h2k, ← ct_sub_div]
        have h2 : (2 : F) - 1 = 1 := by
          have : (2 : F) = 1 + 1 := rfl; rw [this, add_sub_cancel]
        rw [h2]
      rw [sub_eq_add_neg, add_assoc, sub_eq_add_neg]
      apply congrArg (fun x => (2 : F) + x)
      have hneg : -(1 / trigPowF (2 : F) k) + 1 / trigPowF (2 : F) (k + 1) = -(1 / trigPowF (2 : F) (k + 1)) := by
        have h1 := congrArg Neg.neg hstep
        rw [neg_sub, sub_eq_add_neg, add_comm] at h1; exact h1
      exact hneg
  rw [hexact]
  have hnn : (0 : F) ≤ 1 / trigPowF (2 : F) M :=
    div_nonneg_ct (le_of_lt OrderedField.zero_lt_one) (powF_pos two_pos M)
  have h1 := ct_add_le_add_left (show -(1 / trigPowF (2 : F) M) ≤ 0 by
    have h := ct_neg_le_neg hnn; rw [neg_zero] at h; exact h) (2 : F)
  rw [add_zero, ← sub_eq_add_neg] at h1; exact h1

theorem expTail_le_two_mul_term {R : F} (hR : (0 : F) ≤ R) {N M : Nat}
    (hN : 2 * R ≤ natCastF (N + 1)) (hNM : N < M) :
    trigExpTaylor R M - trigExpTaylor R N ≤ 2 * (trigPowF R (N + 1) / factF (N + 1)) := by
  have hsplit := ctSum_shift_split (fun k => trigPowF R k / factF k) N M hNM
  change ctSum (fun k => trigPowF R k / factF k) M - ctSum (fun k => trigPowF R k / factF k) N ≤ _
  rw [hsplit]
  have hN1 : 2 * R ≤ natCastF (N + 1 + 1) :=
    ct_le_trans hN (natCastF_le_mono (Nat.le_succ (N + 1)))
  have hle : ctSum (fun j => trigPowF R (N + 1 + j) / factF (N + 1 + j)) (M - (N + 1)) ≤
             ctSum (fun j => (trigPowF R (N + 1) / factF (N + 1)) * (1 / trigPowF (2 : F) j)) (M - (N + 1)) :=
    ctSum_le_ctSum (fun j _ => ct_term_halving hR hN1 j)
  rw [← ctSum_mul_left] at hle
  have hnn : (0 : F) ≤ trigPowF R (N + 1) / factF (N + 1) :=
    div_nonneg_ct (powF_nonneg hR _) (factF_pos _)
  have h2 := ct_mul_le_mul_of_nonneg_left (ct_sum_inv_pow2_le_two (M - (N + 1))) hnn
  rw [mul_comm (trigPowF R (N + 1) / factF (N + 1)) 2] at h2
  exact ct_le_trans hle h2

theorem powF_div_factF_bound_by_inv {R : F} (hR : (0 : F) ≤ R) (N0 t : Nat)
    (hN0 : 2 * R ≤ natCastF (N0 + 1)) :
    trigPowF R (N0 + t) / factF (N0 + t) ≤ (trigPowF R N0 / factF N0) / natCastF (t + 1) := by
  have h1 := ct_term_halving hR hN0 t
  have h2 : (1 : F) / trigPowF (2 : F) t ≤ 1 / natCastF (t + 1) :=
    ct_div_le_div_of_pos_left (le_of_lt OrderedField.zero_lt_one)
      (natCastF_pos (Nat.succ_pos t)) (powF_two_ge_succ t)
  have hnn : (0 : F) ≤ trigPowF R N0 / factF N0 :=
    div_nonneg_ct (powF_nonneg hR _) (factF_pos _)
  have h3 := ct_mul_le_mul_of_nonneg_left h2 hnn
  rw [ct_mul_div_assoc, mul_one] at h1
  rw [ct_mul_div_assoc, mul_one, ct_mul_div_assoc, mul_one] at h3
  exact ct_le_trans h1 h3

private theorem ct_two_mul_term_nonneg {R : F} (hR : (0 : F) ≤ R) (k : Nat) :
    (0 : F) ≤ trigPowF R k / factF k :=
  div_nonneg_ct (powF_nonneg hR k) (factF_pos k)

theorem expTaylor_mono {R : F} (hR : (0 : F) ≤ R) {N M : Nat} (hNM : N ≤ M) :
    trigExpTaylor R N ≤ trigExpTaylor R M := by
  induction hNM with
  | refl => exact le_refl _
  | @step m _ ih =>
    change trigExpTaylor R N ≤ trigExpTaylor R m + trigPowF R (m + 1) / factF (m + 1)
    have h1 := ct_add_le_add ih (ct_two_mul_term_nonneg hR (m + 1))
    rw [add_zero] at h1
    exact ct_le_trans ih (by
      have h2 := ct_add_le_add_left (ct_two_mul_term_nonneg hR (m + 1)) (trigExpTaylor R m)
      rw [add_zero] at h2; exact h2)

theorem expTaylor_bounded {R : F} (hR : (0 : F) ≤ R) (N0 : Nat)
    (hN0 : 2 * R ≤ natCastF (N0 + 1)) (n : Nat) :
    trigExpTaylor R n ≤ trigExpTaylor R N0 + 2 * (trigPowF R (N0 + 1) / factF (N0 + 1)) := by
  cases Nat.lt_or_ge N0 n with
  | inl hlt =>
    have htail := expTail_le_two_mul_term hR hN0 hlt
    have h1 := ct_add_le_add_left htail (trigExpTaylor R N0)
    rw [add_comm (trigExpTaylor R N0) (trigExpTaylor R n - trigExpTaylor R N0), sub_add_cancel] at h1
    exact h1
  | inr hle =>
    have hm := expTaylor_mono hR hle
    have hnn : (0 : F) ≤ 2 * (trigPowF R (N0 + 1) / factF (N0 + 1)) :=
      mul_nonneg (le_of_lt two_pos) (ct_two_mul_term_nonneg hR (N0 + 1))
    have h1 := ct_add_le_add_left hnn (trigExpTaylor R N0)
    rw [add_zero] at h1
    exact ct_le_trans hm h1

/-! ### Exact Binomial Cauchy-Product Identity for `cexpImagTaylor` -/

private theorem ct_cexpTerm_mul (α β : F) (j k : Nat) :
    cexpTerm α j * cexpTerm β k =
    ComplexExt.smul (inv (factF j * factF k)) (cpow (⟨0, α⟩ : ComplexExt F) j * cpow (⟨0, β⟩ : ComplexExt F) k) := by
  apply ComplexExt.ext
  · change (inv (factF j) * (cpow ⟨0, α⟩ j).re) * (inv (factF k) * (cpow ⟨0, β⟩ k).re) -
           (inv (factF j) * (cpow ⟨0, α⟩ j).im) * (inv (factF k) * (cpow ⟨0, β⟩ k).im) =
           inv (factF j * factF k) *
             ((cpow ⟨0, α⟩ j).re * (cpow ⟨0, β⟩ k).re - (cpow ⟨0, α⟩ j).im * (cpow ⟨0, β⟩ k).im)
    rw [mul_mul_mul_comm (inv (factF j)) _ (inv (factF k)), mul_mul_mul_comm (inv (factF j)) _ (inv (factF k)), ← ct_inv_mul_eq_mul_inv (factF_ne_zero j) (factF_ne_zero k), ← mul_sub]
  · change (inv (factF j) * (cpow ⟨0, α⟩ j).re) * (inv (factF k) * (cpow ⟨0, β⟩ k).im) +
           (inv (factF j) * (cpow ⟨0, α⟩ j).im) * (inv (factF k) * (cpow ⟨0, β⟩ k).re) =
           inv (factF j * factF k) *
             ((cpow ⟨0, α⟩ j).re * (cpow ⟨0, β⟩ k).im + (cpow ⟨0, α⟩ j).im * (cpow ⟨0, β⟩ k).re)
    rw [mul_mul_mul_comm (inv (factF j)) _ (inv (factF k)), mul_mul_mul_comm (inv (factF j)) _ (inv (factF k)), ← ct_inv_mul_eq_mul_inv (factF_ne_zero j) (factF_ne_zero k), ← mul_add]

private theorem ct_cpow_mul_bound {α β Ra Rb : F} (hRa : (0 : F) ≤ Ra) (hRb : (0 : F) ≤ Rb)
    (hα : -Ra ≤ α ∧ α ≤ Ra) (hβ : -Rb ≤ β ∧ β ≤ Rb) (j k : Nat) :
    (-(trigPowF Ra j / factF j * (trigPowF Rb k / factF k)) ≤ (cexpTerm α j * cexpTerm β k).re ∧
     (cexpTerm α j * cexpTerm β k).re ≤ trigPowF Ra j / factF j * (trigPowF Rb k / factF k)) ∧
    (-(trigPowF Ra j / factF j * (trigPowF Rb k / factF k)) ≤ (cexpTerm α j * cexpTerm β k).im ∧
     (cexpTerm α j * cexpTerm β k).im ≤ trigPowF Ra j / factF j * (trigPowF Rb k / factF k)) := by
  -- Use direct component bound: |re(z*w)| ≤ |z.re||w.re| + |z.im||w.im| ≤ 2 * (Ra^j/j!)(Rb^k/k!)
  -- Note: actually for cexpTerm, EITHER re=0 OR im=0, so the factor is 1, NOT 2!
  have ha := cexpTerm_norm_bound hRa hα j
  have hb := cexpTerm_norm_bound hRb hβ k
  have hna : (0 : F) ≤ trigPowF Ra j / factF j := ct_two_mul_term_nonneg hRa j
  have hnb : (0 : F) ≤ trigPowF Rb k / factF k := ct_two_mul_term_nonneg hRb k
  cases ct_even_or_odd j with
  | inl hje =>
    match hje with
    | ⟨jj, hjj⟩ =>
      have him0 : (cexpTerm α j).im = 0 := by rw [hjj]; exact cexpTerm_even_im α jj
      constructor
      · rw [ComplexExt.re_mul, him0, zero_mul, sub_zero]
        exact ct_two_sided_mul_two hna hnb ha.1 hb.1
      · rw [ComplexExt.im_mul, him0, zero_mul, add_zero]
        exact ct_two_sided_mul_two hna hnb ha.1 hb.2
  | inr hjo =>
    match hjo with
    | ⟨jj, hjj⟩ =>
      have hre0 : (cexpTerm α j).re = 0 := by rw [hjj]; exact cexpTerm_odd_re α jj
      constructor
      · rw [ComplexExt.re_mul, hre0, zero_mul, ct_zero_sub]
        have hp := ct_two_sided_mul_two hna hnb ha.2 hb.2
        exact ⟨ct_neg_le_neg hp.2, by have h := ct_neg_le_neg hp.1; rw [neg_neg] at h; exact h⟩
      · rw [ComplexExt.im_mul, hre0, zero_mul, zero_add]
        exact ct_two_sided_mul_two hna hnb ha.2 hb.1

private theorem ct_cexpTerm_binomial (α β : F) (n : Nat) :
    cexpTerm (α + β) n = ctSumC (fun k => cexpTerm α (n - k) * cexpTerm β k) n := by
  have hcpow : cpow (⟨0, α + β⟩ : ComplexExt F) n =
      ctSumC (fun k => ComplexExt.smul (natCastF (chooseN n k))
        (cpow (⟨0, α⟩ : ComplexExt F) (n - k) * cpow (⟨0, β⟩ : ComplexExt F) k)) n := by
    induction n with
    | zero =>
      apply ComplexExt.ext
      · change (1 : F) = natCastF 1 * (1 * 1 - 0 * 0)
        rw [natCastF_one, one_mul, mul_one, mul_zero, sub_zero]
      · change (0 : F) = natCastF 1 * (1 * 0 + 0 * 1)
        rw [natCastF_one, one_mul, mul_zero, zero_mul, add_zero]
    | succ m ih =>
      -- Prove via exact component identity: (⟨0, α+β⟩)^n = (⟨0,1⟩)^n * (α+β)^n
      exact (by
        have hI : ∀ (x : F) (r : Nat),
            cpow (⟨0, x⟩ : ComplexExt F) r =
            ComplexExt.smul (trigPowF x r) (cpow (⟨0, 1⟩ : ComplexExt F) r) := by
          intro x r
          induction r with
          | zero =>
            apply ComplexExt.ext
            · change (1 : F) = 1 * 1; rw [mul_one]
            · change (0 : F) = 1 * 0; rw [mul_zero]
          | succ r' ihr =>
            rw [cpow_succ, ihr, cpow_succ, powF_succ]
            apply ComplexExt.ext
            · change (trigPowF x r' * (cpow ⟨0, 1⟩ r').re) * 0 - (trigPowF x r' * (cpow ⟨0, 1⟩ r').im) * x =
                     (trigPowF x r' * x) * ((cpow ⟨0, 1⟩ r').re * 0 - (cpow ⟨0, 1⟩ r').im * 1)
              rw [mul_zero, zero_sub_eq, mul_one, mul_zero, zero_sub_eq,
                  mul_neg, mul_assoc (trigPowF x r') x, mul_comm x, ← mul_assoc]
            · change (trigPowF x r' * (cpow ⟨0, 1⟩ r').re) * x + (trigPowF x r' * (cpow ⟨0, 1⟩ r').im) * 0 =
                     (trigPowF x r' * x) * ((cpow ⟨0, 1⟩ r').re * 1 + (cpow ⟨0, 1⟩ r').im * 0)
              rw [mul_zero, add_zero, mul_one, mul_zero, add_zero,
                  mul_assoc (trigPowF x r') ((cpow ⟨0, 1⟩ r').re) x,
                  mul_comm ((cpow ⟨0, 1⟩ r').re) x, ← mul_assoc]
        have hsplit_eq : cpow (⟨0, α + β⟩ : ComplexExt F) (m + 1) =
            ComplexExt.smul (trigPowF (α + β) (m + 1)) (cpow (⟨0, 1⟩ : ComplexExt F) (m + 1)) :=
          hI (α + β) (m + 1)
        rw [hsplit_eq, finSum_binomial_ref α β (m + 1)]
        apply ComplexExt.ext
        · rw [ComplexExt.re_smul, ctSumC_re, ctSum_mul_right]
          refine ctSum_congr (fun k hk => ?_)
          have hsub : m + 1 - k + k = m + 1 := ct_nat_sub_add_cancel hk
          have hpowI : cpow (⟨0, 1⟩ : ComplexExt F) (m + 1 - k) * cpow (⟨0, 1⟩ : ComplexExt F) k =
                       cpow (⟨0, 1⟩ : ComplexExt F) (m + 1) := by
            rw [← cpow_add, hsub]
          rw [hI α (m + 1 - k), hI β k]
          change natCastF (chooseN (m + 1) k) * trigPowF α (m + 1 - k) * trigPowF β k * (cpow ⟨0, 1⟩ (m + 1)).re =
                 natCastF (chooseN (m + 1) k) *
                   ((trigPowF α (m + 1 - k) * (cpow ⟨0, 1⟩ (m + 1 - k)).re) * (trigPowF β k * (cpow ⟨0, 1⟩ k).re) -
                    (trigPowF α (m + 1 - k) * (cpow ⟨0, 1⟩ (m + 1 - k)).im) * (trigPowF β k * (cpow ⟨0, 1⟩ k).im))
          rw [mul_mul_mul_comm (trigPowF α (m + 1 - k)) _ (trigPowF β k), mul_mul_mul_comm (trigPowF α (m + 1 - k)) _ (trigPowF β k), ← mul_sub, ← hpowI]
          change _ = natCastF (chooseN (m + 1) k) * ((trigPowF α (m + 1 - k) * trigPowF β k) * _)
          rw [← mul_assoc, mul_assoc (natCastF (chooseN (m + 1) k))]; rfl
        · rw [ComplexExt.im_smul, ctSumC_im, ctSum_mul_right]
          refine ctSum_congr (fun k hk => ?_)
          have hsub : m + 1 - k + k = m + 1 := ct_nat_sub_add_cancel hk
          have hpowI : cpow (⟨0, 1⟩ : ComplexExt F) (m + 1 - k) * cpow (⟨0, 1⟩ : ComplexExt F) k =
                       cpow (⟨0, 1⟩ : ComplexExt F) (m + 1) := by
            rw [← cpow_add, hsub]
          rw [hI α (m + 1 - k), hI β k]
          change natCastF (chooseN (m + 1) k) * trigPowF α (m + 1 - k) * trigPowF β k * (cpow ⟨0, 1⟩ (m + 1)).im =
                 natCastF (chooseN (m + 1) k) *
                   ((trigPowF α (m + 1 - k) * (cpow ⟨0, 1⟩ (m + 1 - k)).re) * (trigPowF β k * (cpow ⟨0, 1⟩ k).im) +
                    (trigPowF α (m + 1 - k) * (cpow ⟨0, 1⟩ (m + 1 - k)).im) * (trigPowF β k * (cpow ⟨0, 1⟩ k).re))
          rw [mul_mul_mul_comm (trigPowF α (m + 1 - k)) _ (trigPowF β k), mul_mul_mul_comm (trigPowF α (m + 1 - k)) _ (trigPowF β k), ← mul_add, ← hpowI]
          change _ = natCastF (chooseN (m + 1) k) * ((trigPowF α (m + 1 - k) * trigPowF β k) * _)
          rw [← mul_assoc, mul_assoc (natCastF (chooseN (m + 1) k))]; rfl)
  apply ComplexExt.ext
  · change inv (factF n) * (cpow ⟨0, α + β⟩ n).re = _
    rw [hcpow, ctSumC_re, ctSumC_re, ctSum_mul_left]
    refine ctSum_congr (fun k hk => ?_)
    rw [ct_cexpTerm_mul]
    change inv (factF n) * (natCastF (chooseN n k) * _) = inv (factF (n - k) * factF k) * _
    rw [← mul_assoc]
    apply congrArg (fun x => x * _)
    have hmul : (natCastF (chooseN n k) : F) * ((factF (n - k) : F) * factF k) = factF n := by
      show (natCastF (chooseN n k) : F) * (natCastF (factNat (n - k)) * natCastF (factNat k)) =
           natCastF (factNat n)
      rw [← natCastF_mul, ← natCastF_mul, Nat.mul_comm (factNat (n - k)), chooseN_mul_fact n k hk]
    have hd1 : (factF (n - k) : F) * (factF k : F) ≠ 0 :=
      ne_of_gt (OrderedField.mul_pos (factF_pos (F := F) (n - k)) (factF_pos (F := F) k))
    have hd2 : (factF n : F) ≠ 0 := factF_ne_zero (F := F) n
    have h1 : (inv (factF n) : F) * natCastF (chooseN n k) * (factF (n - k) * factF k) = 1 := by
      rw [mul_assoc (inv (factF n)), hmul, inv_mul_cancel hd2]
    have h2 := congrArg (fun x => x * inv (factF (n - k) * factF k)) h1
    dsimp only at h2
    rw [one_mul, mul_assoc, mul_inv_cancel hd1, mul_one] at h2
    exact h2
  · change inv (factF n) * (cpow ⟨0, α + β⟩ n).im = _
    rw [hcpow, ctSumC_im, ctSumC_im, ctSum_mul_left]
    refine ctSum_congr (fun k hk => ?_)
    rw [ct_cexpTerm_mul]
    change inv (factF n) * (natCastF (chooseN n k) * _) = inv (factF (n - k) * factF k) * _
    rw [← mul_assoc]
    apply congrArg (fun x => x * _)
    have hmul : (natCastF (chooseN n k) : F) * ((factF (n - k) : F) * factF k) = factF n := by
      show (natCastF (chooseN n k) : F) * (natCastF (factNat (n - k)) * natCastF (factNat k)) =
           natCastF (factNat n)
      rw [← natCastF_mul, ← natCastF_mul, Nat.mul_comm (factNat (n - k)), chooseN_mul_fact n k hk]
    have hd1 : (factF (n - k) : F) * (factF k : F) ≠ 0 :=
      ne_of_gt (OrderedField.mul_pos (factF_pos (F := F) (n - k)) (factF_pos (F := F) k))
    have hd2 : (factF n : F) ≠ 0 := factF_ne_zero (F := F) n
    have h1 : (inv (factF n) : F) * natCastF (chooseN n k) * (factF (n - k) * factF k) = 1 := by
      rw [mul_assoc (inv (factF n)), hmul, inv_mul_cancel hd2]
    have h2 := congrArg (fun x => x * inv (factF (n - k) * factF k)) h1
    dsimp only at h2
    rw [one_mul, mul_assoc, mul_inv_cancel hd1, mul_one] at h2
    exact h2
where
  zero_sub_eq (x : F) : (0 : F) - x = -x := ct_zero_sub x
  finSum_binomial_ref (x y : F) (r : Nat) :
      trigPowF (x + y) r = ctSum (fun k => natCastF (chooseN r k) * trigPowF x (r - k) * trigPowF y k) r :=
    ctSum_binomial x y r

/-- Indicator decomposition of the Cauchy triangle `∑_{s=0..N} ∑_{k=0..s} f (s-k) k`. -/
private theorem ct_triangle_eq_indicator (f : Nat → Nat → F) (N : Nat) :
    ctSum (fun s => ctSum (fun k => f (s - k) k) s) N =
    ctSum (fun j => ctSum (fun k => if j + k ≤ N then f j k else 0) N) N := by
  induction N with
  | zero =>
    rw [ctSum_zero, ctSum_zero, ctSum_zero, ctSum_zero, ct_ite_true (Nat.le_refl 0)]
  | succ m ih =>
    rw [ctSum_succ (fun s => ctSum (fun k => f (s - k) k) s) m, ih]
    have hrhs_split :
        ctSum (fun j => ctSum (fun k => if j + k ≤ m + 1 then f j k else 0) (m + 1)) (m + 1) =
        ctSum (fun j => ctSum (fun k => if j + k ≤ m + 1 then f j k else 0) m) m +
        ctSum (fun j => if j + (m + 1) ≤ m + 1 then f j (m + 1) else 0) m +
        ctSum (fun k => if (m + 1) + k ≤ m + 1 then f (m + 1) k else 0) (m + 1) := by
      rw [ctSum_succ]
      have h1 : ctSum (fun j => ctSum (fun k => if j + k ≤ m + 1 then f j k else 0) (m + 1)) m =
                ctSum (fun j => ctSum (fun k => if j + k ≤ m + 1 then f j k else 0) m +
                  (if j + (m + 1) ≤ m + 1 then f j (m + 1) else 0)) m := rfl
      rw [h1, ctSum_add]
    rw [hrhs_split]
    have hcol : ctSum (fun j => if j + (m + 1) ≤ m + 1 then f j (m + 1) else 0) m = f 0 (m + 1) := by
      have aux : ∀ r : Nat, ctSum (fun j => if j + (m + 1) ≤ m + 1 then f j (m + 1) else 0) r = f 0 (m + 1) := by
        intro r
        induction r with
        | zero => rw [ctSum_zero, ct_ite_true (by rw [Nat.zero_add]; exact Nat.le_refl _)]
        | succ r' ihr' =>
          rw [ctSum_succ, ihr']
          have hnot : ¬ ((r' + 1) + (m + 1) ≤ m + 1) := fun h => by
            have : r' + 1 ≤ 0 := ct_nat_le_of_add_le_add_right (a := r' + 1) (b := m + 1) (c := 0) (by rw [Nat.zero_add]; exact h)
            exact Nat.not_succ_le_zero r' this
          rw [ct_ite_false hnot, add_zero]
      exact aux m
    have hrow : ctSum (fun k => if (m + 1) + k ≤ m + 1 then f (m + 1) k else 0) (m + 1) = f (m + 1) 0 := by
      have aux : ∀ r : Nat, ctSum (fun k => if (m + 1) + k ≤ m + 1 then f (m + 1) k else 0) r = f (m + 1) 0 := by
        intro r
        induction r with
        | zero => rw [ctSum_zero, ct_ite_true (by rw [Nat.add_zero]; exact Nat.le_refl _)]
        | succ r' ihr' =>
          rw [ctSum_succ, ihr']
          have hnot : ¬ ((m + 1) + (r' + 1) ≤ m + 1) := fun h => by
            have : r' + 1 ≤ 0 := ct_nat_le_of_add_le_add_left (a := m + 1) (b := r' + 1) (c := 0) (by rw [Nat.add_zero]; exact h)
            exact Nat.not_succ_le_zero r' this
          rw [ct_ite_false hnot, add_zero]
      exact aux (m + 1)
    rw [hcol, hrow]
    have hinner :
        ctSum (fun j => ctSum (fun k => if j + k ≤ m + 1 then f j k else 0) m) m =
        ctSum (fun j => ctSum (fun k => if j + k ≤ m then f j k else 0) m) m +
        ctSum (fun j => ctSum (fun k => if j + k = m + 1 then f j k else 0) m) m := by
      rw [← ctSum_add]
      refine ctSum_congr (fun j _ => ?_)
      rw [← ctSum_add]
      refine ctSum_congr (fun k _ => ?_)
      cases (inferInstance : Decidable (j + k ≤ m)) with
      | isTrue hle =>
        have hle1 : j + k ≤ m + 1 := Nat.le_succ_of_le hle
        have hne : j + k ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hle)
        rw [ct_ite_true (P := j + k ≤ m + 1) hle1, ct_ite_true (P := j + k ≤ m) hle, ct_ite_false (P := j + k = m + 1) hne, add_zero]
      | isFalse hnle =>
        cases (inferInstance : Decidable (j + k = m + 1)) with
        | isTrue heq =>
          rw [ct_ite_true (Nat.le_of_eq heq), ct_ite_false hnle, ct_ite_true heq, zero_add]
        | isFalse hne =>
          have hnle1 : ¬ (j + k ≤ m + 1) := fun h => by
            cases Nat.eq_or_lt_of_le h with
            | inl heq => exact hne heq
            | inr hlt => exact hnle (Nat.le_of_lt_succ hlt)
          rw [ct_ite_false hnle1, ct_ite_false hnle, ct_ite_false hne, add_zero]
    rw [hinner]
    have hdiag_eq :
        ctSum (fun j => ctSum (fun k => if j + k = m + 1 then f j k else 0) m) m +
        f 0 (m + 1) + f (m + 1) 0 =
        ctSum (fun k => f (m + 1 - k) k) (m + 1) := by
      have hsingle : ∀ j : Nat, j ≤ m →
          ctSum (fun k => if j + k = m + 1 then f j k else 0) m =
          if j = 0 then (0 : F) else f j (m + 1 - j) := by
        intro j hj
        cases j with
        | zero =>
          rw [ct_ite_true (rfl : (0 : Nat) = 0)]
          have aux : ∀ r : Nat, r ≤ m →
              ctSum (fun k => if 0 + k = m + 1 then f 0 k else 0) r = 0 := by
            intro r hr
            induction r with
            | zero =>
              rw [ctSum_zero, ct_ite_false (by rw [Nat.zero_add]; exact (ct_nat_succ_ne_zero m).symm)]
            | succ r' ihr' =>
              rw [ctSum_succ, ihr' (Nat.le_of_succ_le hr)]
              have hne : 0 + (r' + 1) ≠ m + 1 := by
                rw [Nat.zero_add]; exact Nat.ne_of_lt (Nat.lt_succ_of_le hr)
              rw [ct_ite_false hne, add_zero]
          exact aux m (Nat.le_refl m)
        | succ j' =>
          rw [ct_ite_false (ct_nat_succ_ne_zero j')]
          have hk_le : m + 1 - (j' + 1) ≤ m := by
            rw [Nat.succ_sub_succ]; exact Nat.sub_le m j'
          have aux : ∀ r : Nat, r ≤ m →
              ctSum (fun k => if (j' + 1) + k = m + 1 then f (j' + 1) k else 0) r =
              if m + 1 - (j' + 1) ≤ r then f (j' + 1) (m + 1 - (j' + 1)) else 0 := by
            intro r hr
            induction r with
            | zero =>
              rw [ctSum_zero]
              cases (inferInstance : Decidable (m + 1 - (j' + 1) ≤ 0)) with
              | isTrue h0 =>
                have hm0 : m + 1 - (j' + 1) = 0 := Nat.eq_zero_of_le_zero h0
                have hadd : (j' + 1) + 0 = m + 1 := by
                  rw [← hm0, ct_nat_add_sub_cancel' (Nat.le_succ_of_le hj)]
                rw [ct_ite_true hadd, ct_ite_true h0, hm0]
              | isFalse hn0 =>
                have hne : (j' + 1) + 0 ≠ m + 1 := fun h => by
                  have hm0 : m + 1 - (j' + 1) = 0 := by
                    rw [← h, Nat.add_zero, Nat.sub_self]
                  exact hn0 (by rw [hm0]; exact Nat.le_refl 0)
                rw [ct_ite_false hne, ct_ite_false hn0]
            | succ r' ihr' =>
              rw [ctSum_succ, ihr' (Nat.le_of_succ_le hr)]
              cases (inferInstance : Decidable (m + 1 - (j' + 1) = r' + 1)) with
              | isTrue heq =>
                have hadd : (j' + 1) + (r' + 1) = m + 1 := by
                  rw [← heq, ct_nat_add_sub_cancel' (Nat.le_succ_of_le hj)]
                have hnle : ¬ (m + 1 - (j' + 1) ≤ r') := by
                  rw [heq]; exact Nat.not_succ_le_self r'
                rw [ct_ite_false hnle, zero_add, ct_ite_true hadd, ct_ite_true (Nat.le_of_eq heq), heq]
              | isFalse hne =>
                have hadd_ne : (j' + 1) + (r' + 1) ≠ m + 1 := fun h => by
                  apply hne
                  have := congrArg (fun x => x - (j' + 1)) h
                  dsimp only at this
                  rw [ct_nat_add_sub_cancel_left] at this; exact this.symm
                rw [ct_ite_false hadd_ne, add_zero]
                cases (inferInstance : Decidable (m + 1 - (j' + 1) ≤ r')) with
                | isTrue hle =>
                  rw [ct_ite_true hle, ct_ite_true (Nat.le_succ_of_le hle)]
                | isFalse hnle =>
                  have hnle1 : ¬ (m + 1 - (j' + 1) ≤ r' + 1) := fun h => by
                    cases Nat.eq_or_lt_of_le h with
                    | inl heq => exact hne heq
                    | inr hlt => exact hnle (Nat.le_of_lt_succ hlt)
                  rw [ct_ite_false hnle, ct_ite_false hnle1]
          have h := aux m (Nat.le_refl m)
          rw [ct_ite_true hk_le] at h; exact h
      rw [ctSum_congr hsingle]
      have hstep_rev : ∀ r : Nat, r ≤ m →
          ctSum (fun j => if j = 0 then (0 : F) else f j (m + 1 - j)) r +
          ctSum (fun k => f (m + 1 - k) k) (m - r) =
          ctSum (fun k => f (m + 1 - k) k) m := by
        intro r hr
        induction r with
        | zero =>
          rw [ctSum_zero, ct_ite_true (rfl : (0 : Nat) = 0), zero_add, Nat.sub_zero]
        | succ r' ihr' =>
          have hr' : r' ≤ m := Nat.le_of_succ_le hr
          rw [ctSum_succ, ct_ite_false (ct_nat_succ_ne_zero r')]
          have hsub : m - r' = (m - (r' + 1)) + 1 :=
            ct_nat_add_right_cancel (m := r') (by
              rw [ct_nat_sub_add_cancel hr', Nat.add_assoc]
              rw [Nat.add_comm 1 r']
              exact (ct_nat_sub_add_cancel hr).symm)
          have hidx1 : (m - (r' + 1)) + 1 = m + 1 - (r' + 1) := by
            rw [Nat.succ_sub_succ, hsub]
          have hidx2 : m + 1 - ((m - (r' + 1)) + 1) = r' + 1 := by
            rw [Nat.succ_sub_succ, ct_nat_sub_sub_self hr]
          have ih' := ihr' hr'
          rw [hsub, ctSum_succ (fun k => f (m + 1 - k) k) (m - (r' + 1)),
              hidx2, hidx1] at ih'
          rw [add_assoc, add_comm (f (r' + 1) (m + 1 - (r' + 1))), ← add_assoc, add_assoc]
          exact ih'
      have hfull := hstep_rev m (Nat.le_refl m)
      rw [Nat.sub_self, ctSum_zero, Nat.sub_zero] at hfull
      rw [ctSum_succ (fun k => f (m + 1 - k) k) m, Nat.sub_self,
          add_assoc, add_comm (f 0 (m + 1)) (f (m + 1) 0), ← add_assoc, hfull]
    rw [add_assoc, add_assoc, ← add_assoc (ctSum (fun j => ctSum (fun k => if j + k = m + 1 then f j k else 0) m) m),
        hdiag_eq]

private theorem ct_square_sub_triangle (f : Nat → Nat → F) (N : Nat) :
    ctSum (fun j => ctSum (fun k => f j k) N) N -
    ctSum (fun s => ctSum (fun k => f (s - k) k) s) N =
    ctSum (fun j => ctSum (fun k => if N < j + k then f j k else 0) N) N := by
  rw [ct_triangle_eq_indicator, ← ctSum_sub]
  refine ctSum_congr (fun j _ => ?_)
  rw [← ctSum_sub]
  refine ctSum_congr (fun k _ => ?_)
  cases (inferInstance : Decidable (j + k ≤ N)) with
  | isTrue hle =>
    rw [ct_ite_true hle, ct_ite_false (Nat.not_lt_of_ge hle), sub_self]
  | isFalse hnle =>
    rw [ct_ite_false hnle, ct_ite_true (Nat.lt_of_not_ge hnle), sub_zero]

/-- Main Euler / Cauchy-Product Remainder Bound:
    `cexpImagTaylor α N * cexpImagTaylor β N - cexpImagTaylor (α + β) N`
    has both `.re` and `.im` bounded by `trigExpTaylor (Ra + Rb) (2*N) - trigExpTaylor (Ra + Rb) N`. -/
theorem cexpImagTaylor_mul_sub_add_bound {α β Ra Rb : F} (hRa : (0 : F) ≤ Ra) (hRb : (0 : F) ≤ Rb)
    (hα : -Ra ≤ α ∧ α ≤ Ra) (hβ : -Rb ≤ β ∧ β ≤ Rb) (N : Nat) :
    let E := trigExpTaylor (Ra + Rb) (2 * N) - trigExpTaylor (Ra + Rb) N
    (-E ≤ (cexpImagTaylor α N * cexpImagTaylor β N - cexpImagTaylor (α + β) N).re ∧
     (cexpImagTaylor α N * cexpImagTaylor β N - cexpImagTaylor (α + β) N).re ≤ E) ∧
    (-E ≤ (cexpImagTaylor α N * cexpImagTaylor β N - cexpImagTaylor (α + β) N).im ∧
     (cexpImagTaylor α N * cexpImagTaylor β N - cexpImagTaylor (α + β) N).im ≤ E) := by
  intro E
  let f : Nat → Nat → ComplexExt F := fun j k => cexpTerm α j * cexpTerm β k
  let g : Nat → Nat → F := fun j k => (trigPowF Ra j / factF j) * (trigPowF Rb k / factF k)
  have hprod_re : (cexpImagTaylor α N * cexpImagTaylor β N).re =
      ctSum (fun j => ctSum (fun k => (f j k).re) N) N := by
    change (ctSumC (cexpTerm α) N).re * (ctSumC (cexpTerm β) N).re -
           (ctSumC (cexpTerm α) N).im * (ctSumC (cexpTerm β) N).im = _
    rw [ctSumC_re, ctSumC_re, ctSumC_im, ctSumC_im,
        ctSum_mul_ctSum, ctSum_mul_ctSum, ← ctSum_sub]
    refine ctSum_congr (fun j _ => ?_)
    rw [← ctSum_sub]; rfl
  have hprod_im : (cexpImagTaylor α N * cexpImagTaylor β N).im =
      ctSum (fun j => ctSum (fun k => (f j k).im) N) N := by
    change (ctSumC (cexpTerm α) N).re * (ctSumC (cexpTerm β) N).im +
           (ctSumC (cexpTerm α) N).im * (ctSumC (cexpTerm β) N).re = _
    rw [ctSumC_re, ctSumC_re, ctSumC_im, ctSumC_im,
        ctSum_mul_ctSum, ctSum_mul_ctSum, ← ctSum_add]
    refine ctSum_congr (fun j _ => ?_)
    rw [← ctSum_add]; rfl
  have hadd_re : (cexpImagTaylor (α + β) N).re =
      ctSum (fun s => ctSum (fun k => (f (s - k) k).re) s) N := by
    rw [cexpImagTaylor, ctSumC_re]
    refine ctSum_congr (fun s _ => ?_)
    rw [ct_cexpTerm_binomial α β s, ctSumC_re]
  have hadd_im : (cexpImagTaylor (α + β) N).im =
      ctSum (fun s => ctSum (fun k => (f (s - k) k).im) s) N := by
    rw [cexpImagTaylor, ctSumC_im]
    refine ctSum_congr (fun s _ => ?_)
    rw [ct_cexpTerm_binomial α β s, ctSumC_im]
  have htail_le : ctSum (fun j => ctSum (fun k => if N < j + k then g j k else 0) N) N ≤ E := by
    rw [← ct_square_sub_triangle g N]
    have htri_eq : ctSum (fun s => ctSum (fun k => g (s - k) k) s) N = trigExpTaylor (Ra + Rb) N :=
      ctSum_congr (fun s _ => (powF_add_div_fact Ra Rb s).symm)
    have hsq_le : ctSum (fun j => ctSum (fun k => g j k) N) N ≤ trigExpTaylor (Ra + Rb) (2 * N) := by
      have hexp2 : trigExpTaylor (Ra + Rb) (2 * N) =
          ctSum (fun s => ctSum (fun k => g (s - k) k) s) (2 * N) :=
        ctSum_congr (fun s _ => powF_add_div_fact Ra Rb s)
      rw [hexp2, ct_triangle_eq_indicator g (2 * N)]
      have hinner_le : ctSum (fun j => ctSum (fun k => g j k) N) N ≤
          ctSum (fun j => ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) N) N :=
        ctSum_le_ctSum (fun j hj => ctSum_le_ctSum (fun k hk => by
          have hle2 : j + k ≤ 2 * N := by rw [Nat.two_mul]; exact Nat.add_le_add hj hk
          rw [ct_ite_true hle2]; exact le_refl _))
      have hg_nn : ∀ j k, (0 : F) ≤ g j k := fun j k =>
        mul_nonneg (ct_two_mul_term_nonneg hRa j) (ct_two_mul_term_nonneg hRb k)
      have hmono_k : ∀ j, ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) N ≤
                          ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) (2 * N) := by
        intro j
        have aux : ∀ r, N ≤ r →
            ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) N ≤
            ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) r := by
          intro r hr
          induction hr with
          | refl => exact le_refl _
          | @step r' _ ih =>
            rw [ctSum_succ]
            have hnn : (0 : F) ≤ if j + (r' + 1) ≤ 2 * N then g j (r' + 1) else 0 := by
              cases (inferInstance : Decidable (j + (r' + 1) ≤ 2 * N)) with
              | isTrue h => rw [ct_ite_true h]; exact hg_nn _ _
              | isFalse h => rw [ct_ite_false h]; exact le_refl _
            have h1 := ct_add_le_add_left hnn (ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) r')
            rw [add_zero] at h1
            exact ct_le_trans ih h1
        exact aux (2 * N) (by rw [Nat.two_mul]; exact Nat.le_add_right N N)
      have hmono_j : ctSum (fun j => ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) (2 * N)) N ≤
                     ctSum (fun j => ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) (2 * N)) (2 * N) := by
        have aux : ∀ r, N ≤ r →
            ctSum (fun j => ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) (2 * N)) N ≤
            ctSum (fun j => ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) (2 * N)) r := by
          intro r hr
          induction hr with
          | refl => exact le_refl _
          | @step r' _ ih =>
            rw [ctSum_succ]
            have hnn : (0 : F) ≤ ctSum (fun k => if (r' + 1) + k ≤ 2 * N then g (r' + 1) k else 0) (2 * N) :=
              ctSum_nonneg (fun k _ => by
                cases (inferInstance : Decidable ((r' + 1) + k ≤ 2 * N)) with
                | isTrue h => rw [ct_ite_true h]; exact hg_nn _ _
                | isFalse h => rw [ct_ite_false h]; exact le_refl _)
            have h1 := ct_add_le_add_left hnn (ctSum (fun j => ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) (2 * N)) r')
            rw [add_zero] at h1; exact ct_le_trans ih h1
        exact aux (2 * N) (by rw [Nat.two_mul]; exact Nat.le_add_right N N)
      exact ct_le_trans hinner_le (ct_le_trans (ctSum_le_ctSum (fun j _ => hmono_k j)) hmono_j)
    rw [htri_eq]
    change ctSum (fun j => ctSum (fun k => g j k) N) N - trigExpTaylor (Ra + Rb) N ≤
           trigExpTaylor (Ra + Rb) (2 * N) - trigExpTaylor (Ra + Rb) N
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact ct_add_le_add_right hsq_le (-trigExpTaylor (Ra + Rb) N)
  constructor
  · have hrew : (cexpImagTaylor α N * cexpImagTaylor β N - cexpImagTaylor (α + β) N).re =
        ctSum (fun j => ctSum (fun k => if N < j + k then (f j k).re else 0) N) N := by
      change (cexpImagTaylor α N * cexpImagTaylor β N).re - (cexpImagTaylor (α + β) N).re = _
      rw [hprod_re, hadd_re, ct_square_sub_triangle (fun j k => (f j k).re) N]
    rw [hrew]
    have hb := ctSum_two_sided (N := N) (f := fun j => ctSum (fun k => if N < j + k then (f j k).re else 0) N)
      (g := fun j => ctSum (fun k => if N < j + k then g j k else 0) N)
      (fun j _ => ctSum_two_sided (N := N) (fun k _ => by
        cases (inferInstance : Decidable (N < j + k)) with
        | isTrue h =>
          rw [ct_ite_true h, ct_ite_true h]
          exact (ct_cpow_mul_bound hRa hRb hα hβ j k).1
        | isFalse h =>
          rw [ct_ite_false h, ct_ite_false h, neg_zero]
          exact ⟨le_refl _, le_refl _⟩))
    exact ⟨ct_le_trans (ct_neg_le_neg htail_le) hb.1, ct_le_trans hb.2 htail_le⟩
  · have hrew : (cexpImagTaylor α N * cexpImagTaylor β N - cexpImagTaylor (α + β) N).im =
        ctSum (fun j => ctSum (fun k => if N < j + k then (f j k).im else 0) N) N := by
      change (cexpImagTaylor α N * cexpImagTaylor β N).im - (cexpImagTaylor (α + β) N).im = _
      rw [hprod_im, hadd_im, ct_square_sub_triangle (fun j k => (f j k).im) N]
    rw [hrew]
    have hb := ctSum_two_sided (N := N) (f := fun j => ctSum (fun k => if N < j + k then (f j k).im else 0) N)
      (g := fun j => ctSum (fun k => if N < j + k then g j k else 0) N)
      (fun j _ => ctSum_two_sided (N := N) (fun k _ => by
        cases (inferInstance : Decidable (N < j + k)) with
        | isTrue h =>
          rw [ct_ite_true h, ct_ite_true h]
          exact (ct_cpow_mul_bound hRa hRb hα hβ j k).2
        | isFalse h =>
          rw [ct_ite_false h, ct_ite_false h, neg_zero]
          exact ⟨le_refl _, le_refl _⟩))
    exact ⟨ct_le_trans (ct_neg_le_neg htail_le) hb.1, ct_le_trans hb.2 htail_le⟩

end ConvergenceAndTrigLaws

/-! ## Section 4b: Cauchy Convergence & Infinite-Precision Trigonometric Laws -/

section TrigLawsFromEuler

variable {F : Type u} [OrderedField F]

/-- Archimedean property packaged cleanly as a hypothesis for generic `[OrderedField F]`
    (and proved unconditionally for `FieldLeanRat` in Section 5). -/
def IsArchimedeanF (F : Type u) [OrderedField F] : Prop :=
  ∀ r : F, ∃ N : Nat, r ≤ natCastF N

private theorem ct_neg_lt_zero_of_pos {a : F} (h : (0 : F) < a) : -a < 0 := by
  have := ct_neg_lt_neg h
  rw [neg_zero] at this
  exact this

private theorem ct_neg_nonpos_of_nonneg {a : F} (h : (0 : F) ≤ a) : -a ≤ 0 := by
  have := ct_neg_le_neg h
  rw [neg_zero] at this
  exact this

private theorem ct_lt_of_mul_lt_mul_right {a b c : F} (h : a * c < b * c) (hc : (0 : F) ≤ c) :
    a < b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt => exact hlt
  | inr heq =>
    cases heq with
    | inl hab =>
      subst hab
      exact False.elim (OrderedField.lt_irrefl _ h)
    | inr hba =>
      have hcpos : (0 : F) < c := by
        cases (le_iff_lt_or_eq (0 : F) c).mp hc with
        | inl hp => exact hp
        | inr hz =>
          rw [← hz, mul_zero, mul_zero] at h
          exact False.elim (OrderedField.lt_irrefl _ h)
      have hge := ct_mul_lt_mul_of_pos_right hba hcpos
      exact False.elim (OrderedField.lt_irrefl _ (OrderedField.lt_trans h hge))

theorem ct_arch_inv (hArch : IsArchimedeanF F) {ε : F} (hε : (0 : F) < ε) :
    ∃ K : Nat, (1 : F) / natCastF (K + 1) < ε := by
  match hArch (1 / ε) with
  | ⟨K, hK⟩ =>
    refine ⟨K, ?_⟩
    have hK1 : 1 / ε < natCastF (K + 1) :=
      ct_lt_of_le_of_lt hK (by
        rw [natCastF_succ]
        have h := ct_add_lt_add_left (OrderedField.zero_lt_one (F := F)) (natCastF K)
        have h0 : natCastF K + (0 : F) < natCastF K + 1 := h
        rw [add_zero] at h0
        exact h0)
    have hpos : (0 : F) < natCastF (K + 1) := natCastF_pos (Nat.succ_pos K)
    have hmul : 1 < natCastF (K + 1) * ε := by
      have := ct_mul_lt_mul_of_pos_right hK1 hε
      rw [div_mul_cancel _ (ne_of_gt hε)] at this
      exact this
    have hmul2 : (1 : F) / natCastF (K + 1) * natCastF (K + 1) < ε * natCastF (K + 1) := by
      rw [div_mul_cancel _ (ne_of_gt hpos), mul_comm ε]
      exact hmul
    exact ct_lt_of_mul_lt_mul_right hmul2 (le_of_lt hpos)

theorem ct_exists_bound_nat (hArch : IsArchimedeanF F) (x : F) :
    ∃ R : Nat, -natCastF R ≤ x ∧ x ≤ natCastF R := by
  match hArch x, hArch (-x) with
  | ⟨R1, h1⟩, ⟨R2, h2⟩ =>
    refine ⟨R1 + R2, ?_, ct_le_trans h1 (natCastF_le_mono (Nat.le_add_right R1 R2))⟩
    have hneg : -natCastF (R1 + R2) ≤ -(-x) :=
      ct_neg_le_neg (ct_le_trans h2 (natCastF_le_mono (Nat.le_add_left R2 R1)))
    rw [neg_neg] at hneg
    exact hneg

private theorem ct_cpow_zero_succ (n : Nat) :
    cpow (⟨(0 : F), (0 : F)⟩ : ComplexExt F) (n + 1) = ComplexExt.zero := by
  apply ComplexExt.ext
  · change (cpow (⟨0, 0⟩ : ComplexExt F) n * ⟨0, 0⟩).re = 0
    rw [ComplexExt.re_mul]
    change _ * 0 - _ * 0 = 0
    rw [mul_zero, mul_zero, sub_zero]
  · change (cpow (⟨0, 0⟩ : ComplexExt F) n * ⟨0, 0⟩).im = 0
    rw [ComplexExt.im_mul]
    change _ * 0 + _ * 0 = 0
    rw [mul_zero, mul_zero, add_zero]

theorem ct_cexpImagTaylor_zero (N : Nat) :
    cexpImagTaylor (0 : F) N = ComplexExt.one := by
  induction N with
  | zero =>
    apply ComplexExt.ext
    · change inv (factF 0) * 1 = 1
      have hf : inv (factF 0) = (1 : F) := by
        have h := mul_inv_cancel (ne_of_gt (factF_pos (F := F) 0))
        have h0 : factF (F := F) 0 = 1 := by
          change natCastF 1 = 1
          rw [natCastF_succ, natCastF_zero, zero_add]
        rw [h0, one_mul] at h; rw [h0]; exact h
      rw [hf, one_mul]
    · change inv (factF 0) * 0 = 0
      exact mul_zero _
  | succ n ih =>
    change ComplexExt.add (cexpImagTaylor (0 : F) n) (cexpTerm (0 : F) (n + 1)) = ComplexExt.one
    rw [ih]
    have hterm : cexpTerm (0 : F) (n + 1) = ComplexExt.zero := by
      have h0 := ct_cpow_zero_succ (F := F) n
      apply ComplexExt.ext
      · change inv (factF (n + 1)) * (cpow (⟨0, 0⟩ : ComplexExt F) (n + 1)).re = 0
        rw [h0]; exact mul_zero _
      · change inv (factF (n + 1)) * (cpow (⟨0, 0⟩ : ComplexExt F) (n + 1)).im = 0
        rw [h0]; exact mul_zero _
    rw [hterm]
    apply ComplexExt.ext
    · change (1 : F) + 0 = 1; exact add_zero 1
    · change (0 : F) + 0 = 0; exact add_zero 0

theorem expTail_tendstoZero (hArch : IsArchimedeanF F) {R : F} (hR : (0 : F) ≤ R) :
    TendstoZeroF (fun n => trigExpTaylor R (2 * n) - trigExpTaylor R n) := by
  intro ε hε
  match hArch (2 * R) with
  | ⟨N0, hN0⟩ =>
    have hN0' : 2 * R ≤ natCastF (N0 + 1) :=
      ct_le_trans hN0 (natCastF_le_mono (Nat.le_succ N0))
    let C : F := 2 * (trigPowF R N0 / factF N0)
    have hC_nn : (0 : F) ≤ C :=
      mul_nonneg (le_of_lt two_pos) (div_nonneg_ct (powF_nonneg hR N0) (factF_pos N0))
    have hCp : (0 : F) < C + 1 := add_pos_of_nonneg_of_pos hC_nn OrderedField.zero_lt_one
    match ct_arch_inv hArch (div_pos hε hCp) with
    | ⟨K, hK⟩ =>
      refine ⟨N0 + K + 1, fun n hn => ?_⟩
      have hge_N0 : N0 ≤ n :=
        Nat.le_trans (Nat.le_add_right N0 K) (Nat.le_trans (Nat.le_succ _) hn)
      have hnn : (0 : F) ≤ trigExpTaylor R (2 * n) - trigExpTaylor R n := by
        have hle := expTaylor_mono hR (show n ≤ 2 * n by rw [Nat.two_mul]; exact Nat.le_add_right n n)
        rw [sub_eq_add_neg]
        have h1 := ct_add_le_add_right hle (-trigExpTaylor R n)
        rw [add_neg_cancel] at h1
        exact h1
      have hneg_lt : -ε < trigExpTaylor R (2 * n) - trigExpTaylor R n :=
        ct_lt_of_lt_of_le (ct_neg_lt_zero_of_pos hε) hnn
      have hn_pos : n < 2 * n := by
        rw [Nat.two_mul]
        have h0 : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos (N0 + K)) hn
        exact Nat.lt_add_of_pos_right h0
      have hN_cond : 2 * R ≤ natCastF (n + 1) :=
        ct_le_trans hN0' (natCastF_le_mono (Nat.succ_le_succ hge_N0))
      have htail := expTail_le_two_mul_term hR hN_cond hn_pos
      let t : Nat := n + 1 - N0
      have ht_eq : N0 + t = n + 1 :=
        ct_nat_add_sub_cancel' (Nat.le_trans hge_N0 (Nat.le_succ n))
      have hterm_le : trigPowF R (n + 1) / factF (n + 1) ≤ (trigPowF R N0 / factF N0) / natCastF (t + 1) := by
        rw [← ht_eq]
        exact powF_div_factF_bound_by_inv hR N0 t hN0'
      have ht_ge_K : K ≤ t := by
        have h1 : N0 + K + 1 ≤ n := hn
        have h2 : N0 + K ≤ n + 1 := Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_trans h1 (Nat.le_succ n))
        exact ct_nat_le_sub_of_add_le' h2
      have hinv_le : (1 : F) / natCastF (t + 1) ≤ 1 / natCastF (K + 1) :=
        ct_div_le_div_of_pos_left (le_of_lt OrderedField.zero_lt_one)
          (natCastF_pos (Nat.succ_pos K)) (natCastF_le_mono (Nat.succ_le_succ ht_ge_K))
      have hC_le : 2 * (trigPowF R (n + 1) / factF (n + 1)) ≤ C * (1 / natCastF (K + 1)) := by
        have h1 := ct_mul_le_mul_of_nonneg_left hterm_le (le_of_lt two_pos)
        have h2 : 2 * ((trigPowF R N0 / factF N0) / natCastF (t + 1)) = C * (1 / natCastF (t + 1)) := by
          rw [div_eq_mul_inv (trigPowF R N0 / factF N0), div_eq_mul_inv 1, one_mul, ← mul_assoc]
        rw [h2] at h1
        exact ct_le_trans h1 (ct_mul_le_mul_of_nonneg_left hinv_le hC_nn)
      have hC_lt : C * (1 / natCastF (K + 1)) < ε := by
        have h1 : C * (1 / natCastF (K + 1)) ≤ (C + 1) * (1 / natCastF (K + 1)) :=
          ct_mul_le_mul_of_nonneg_right
            (le_of_lt (by
              have h : C + (0 : F) < C + 1 := ct_add_lt_add_left (OrderedField.zero_lt_one (F := F)) C
              rw [add_zero] at h; exact h))
            (le_of_lt (div_pos OrderedField.zero_lt_one (natCastF_pos (Nat.succ_pos K))))
        have h2 : (C + 1) * (1 / natCastF (K + 1)) < (C + 1) * (ε / (C + 1)) :=
          ct_mul_lt_mul_of_pos_left hK hCp
        rw [mul_comm (C + 1) (ε / (C + 1)), div_mul_cancel _ (ne_of_gt hCp)] at h2
        exact ct_lt_of_le_of_lt h1 h2
      exact ⟨hneg_lt, ct_lt_of_le_of_lt (ct_le_trans htail hC_le) hC_lt⟩

/-- **Euler's Formula / Exponential Homomorphism** (limit form over any Archimedean `[OrderedField F]`):
    `cexpImagTaylor α n * cexpImagTaylor β n - cexpImagTaylor (α + β) n → 0` in both `.re` and `.im`. -/
theorem cexpImagTaylor_mul_tendstoZero (hArch : IsArchimedeanF F) (α β : F) :
    TendstoZeroF (fun n => (cexpImagTaylor α n * cexpImagTaylor β n - cexpImagTaylor (α + β) n).re) ∧
    TendstoZeroF (fun n => (cexpImagTaylor α n * cexpImagTaylor β n - cexpImagTaylor (α + β) n).im) := by
  match ct_exists_bound_nat hArch α, ct_exists_bound_nat hArch β with
  | ⟨Ra, hα⟩, ⟨Rb, hβ⟩ =>
    have hRa : (0 : F) ≤ natCastF Ra := natCastF_nonneg Ra
    have hRb : (0 : F) ≤ natCastF Rb := natCastF_nonneg Rb
    have htail := expTail_tendstoZero hArch (add_nonneg hRa hRb)
    constructor
    · exact ct_tendstoZero_of_bound
        (fun n => (cexpImagTaylor_mul_sub_add_bound hRa hRb hα hβ n).1) htail
    · exact ct_tendstoZero_of_bound
        (fun n => (cexpImagTaylor_mul_sub_add_bound hRa hRb hα hβ n).2) htail

theorem expTaylor_cauchy (hArch : IsArchimedeanF F) {R : F} (hR : (0 : F) ≤ R) :
    IsCauchyF (fun n => trigExpTaylor R n) := by
  intro ε hε
  match hArch (2 * R) with
  | ⟨N0, hN0⟩ =>
    have hN0' : 2 * R ≤ natCastF (N0 + 1) :=
      ct_le_trans hN0 (natCastF_le_mono (Nat.le_succ N0))
    let C : F := 2 * (trigPowF R N0 / factF N0)
    have hC_nn : (0 : F) ≤ C :=
      mul_nonneg (le_of_lt two_pos) (div_nonneg_ct (powF_nonneg hR N0) (factF_pos N0))
    have hCp : (0 : F) < C + 1 := add_pos_of_nonneg_of_pos hC_nn OrderedField.zero_lt_one
    match ct_arch_inv hArch (div_pos hε hCp) with
    | ⟨K, hK⟩ =>
      have hbound_pair : ∀ a b : Nat, N0 + K + 1 ≤ a → a ≤ b →
          trigExpTaylor R b - trigExpTaylor R a < ε := by
        intro a b ha hab
        cases Nat.eq_or_lt_of_le hab with
        | inl heq =>
          rw [heq, sub_self]; exact hε
        | inr hlt =>
          have hge_N0 : N0 ≤ a :=
            Nat.le_trans (Nat.le_add_right N0 K) (Nat.le_trans (Nat.le_succ _) ha)
          have hN_cond : 2 * R ≤ natCastF (a + 1) :=
            ct_le_trans hN0' (natCastF_le_mono (Nat.succ_le_succ hge_N0))
          have htail := expTail_le_two_mul_term hR hN_cond hlt
          let t : Nat := a + 1 - N0
          have ht_eq : N0 + t = a + 1 :=
            ct_nat_add_sub_cancel' (Nat.le_trans hge_N0 (Nat.le_succ a))
          have hterm_le : trigPowF R (a + 1) / factF (a + 1) ≤
              (trigPowF R N0 / factF N0) / natCastF (t + 1) := by
            rw [← ht_eq]; exact powF_div_factF_bound_by_inv hR N0 t hN0'
          have ht_ge_K : K ≤ t :=
            ct_nat_le_sub_of_add_le' (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_trans ha (Nat.le_succ a)))
          have hinv_le : (1 : F) / natCastF (t + 1) ≤ 1 / natCastF (K + 1) :=
            ct_div_le_div_of_pos_left (le_of_lt OrderedField.zero_lt_one)
              (natCastF_pos (Nat.succ_pos K)) (natCastF_le_mono (Nat.succ_le_succ ht_ge_K))
          have hC_le : 2 * (trigPowF R (a + 1) / factF (a + 1)) ≤ C * (1 / natCastF (K + 1)) := by
            have h1 := ct_mul_le_mul_of_nonneg_left hterm_le (le_of_lt two_pos)
            have h2 : 2 * ((trigPowF R N0 / factF N0) / natCastF (t + 1)) = C * (1 / natCastF (t + 1)) := by
              rw [div_eq_mul_inv (trigPowF R N0 / factF N0), div_eq_mul_inv 1, one_mul, ← mul_assoc]
            rw [h2] at h1
            exact ct_le_trans h1 (ct_mul_le_mul_of_nonneg_left hinv_le hC_nn)
          have hC_lt : C * (1 / natCastF (K + 1)) < ε := by
            have h1 : C * (1 / natCastF (K + 1)) ≤ (C + 1) * (1 / natCastF (K + 1)) :=
              ct_mul_le_mul_of_nonneg_right
                (le_of_lt (by
                  have h : C + (0 : F) < C + 1 := ct_add_lt_add_left (OrderedField.zero_lt_one (F := F)) C
                  rw [add_zero] at h; exact h))
                (le_of_lt (div_pos OrderedField.zero_lt_one (natCastF_pos (Nat.succ_pos K))))
            have h2 : (C + 1) * (1 / natCastF (K + 1)) < (C + 1) * (ε / (C + 1)) :=
              ct_mul_lt_mul_of_pos_left hK hCp
            rw [mul_comm (C + 1) (ε / (C + 1)), div_mul_cancel _ (ne_of_gt hCp)] at h2
            exact ct_lt_of_le_of_lt h1 h2
          exact ct_lt_of_le_of_lt (ct_le_trans htail hC_le) hC_lt
      refine ⟨N0 + K + 1, fun m n hm hn => ?_⟩
      cases Nat.le_total m n with
      | inl hmn =>
        have hlt := hbound_pair m n hm hmn
        have hnn : (0 : F) ≤ trigExpTaylor R n - trigExpTaylor R m := by
          have := ct_add_le_add_right (expTaylor_mono hR hmn) (-trigExpTaylor R m)
          rw [add_neg_cancel, ← sub_eq_add_neg] at this; exact this
        have hneg : trigExpTaylor R m - trigExpTaylor R n = -(trigExpTaylor R n - trigExpTaylor R m) := by
          rw [neg_sub]
        rw [hneg]
        exact ⟨ct_neg_lt_neg hlt, ct_lt_of_le_of_lt (ct_neg_nonpos_of_nonneg hnn) hε⟩
      | inr hnm =>
        have hlt := hbound_pair n m hn hnm
        have hnn : (0 : F) ≤ trigExpTaylor R m - trigExpTaylor R n := by
          have := ct_add_le_add_right (expTaylor_mono hR hnm) (-trigExpTaylor R n)
          rw [add_neg_cancel, ← sub_eq_add_neg] at this; exact this
        exact ⟨ct_lt_of_lt_of_le (ct_neg_lt_zero_of_pos hε) hnn, hlt⟩

private theorem ct_cexpTerm_re_im_bound {θ R : F} (hR : (0 : F) ≤ R) (hθ : -R ≤ θ ∧ θ ≤ R) (k : Nat) :
    (-(trigPowF R k / factF k) ≤ (cexpTerm θ k).re ∧ (cexpTerm θ k).re ≤ trigPowF R k / factF k) ∧
    (-(trigPowF R k / factF k) ≤ (cexpTerm θ k).im ∧ (cexpTerm θ k).im ≤ trigPowF R k / factF k) :=
  cexpTerm_norm_bound hR hθ k

private theorem ct_cexpImagTaylor_diff_bound {θ R : F} (hR : (0 : F) ≤ R) (hθ : -R ≤ θ ∧ θ ≤ R)
    {n m : Nat} (hnm : n ≤ m) :
    let E := trigExpTaylor R m - trigExpTaylor R n
    (-E ≤ (cexpImagTaylor θ m).re - (cexpImagTaylor θ n).re ∧
     (cexpImagTaylor θ m).re - (cexpImagTaylor θ n).re ≤ E) ∧
    (-E ≤ (cexpImagTaylor θ m).im - (cexpImagTaylor θ n).im ∧
     (cexpImagTaylor θ m).im - (cexpImagTaylor θ n).im ≤ E) := by
  intro E
  cases Nat.eq_or_lt_of_le hnm with
  | inl heq =>
    subst heq
    have hE : E = 0 := sub_self _
    rw [hE, neg_zero, sub_self, sub_self]
    exact ⟨⟨le_refl _, le_refl _⟩, ⟨le_refl _, le_refl _⟩⟩
  | inr hlt =>
    have hE_eq : E = ctSum (fun j => trigPowF R (n + 1 + j) / factF (n + 1 + j)) (m - (n + 1)) :=
      ctSum_shift_split (fun k => trigPowF R k / factF k) n m hlt
    constructor
    · have hrew : (cexpImagTaylor θ m).re - (cexpImagTaylor θ n).re =
          ctSum (fun j => (cexpTerm θ (n + 1 + j)).re) (m - (n + 1)) := by
        change (ctSumC (cexpTerm θ) m).re - (ctSumC (cexpTerm θ) n).re = _
        rw [ctSumC_re, ctSumC_re]
        exact ctSum_shift_split (fun k => (cexpTerm θ k).re) n m hlt
      rw [hrew, hE_eq]
      exact ctSum_two_sided (fun j _ => (ct_cexpTerm_re_im_bound hR hθ (n + 1 + j)).1)
    · have hrew : (cexpImagTaylor θ m).im - (cexpImagTaylor θ n).im =
          ctSum (fun j => (cexpTerm θ (n + 1 + j)).im) (m - (n + 1)) := by
        change (ctSumC (cexpTerm θ) m).im - (ctSumC (cexpTerm θ) n).im = _
        rw [ctSumC_im, ctSumC_im]
        exact ctSum_shift_split (fun k => (cexpTerm θ k).im) n m hlt
      rw [hrew, hE_eq]
      exact ctSum_two_sided (fun j _ => (ct_cexpTerm_re_im_bound hR hθ (n + 1 + j)).2)

theorem cosTaylor_cauchy (hArch : IsArchimedeanF F) (θ : F) :
    IsCauchyF (fun M => cosTaylor θ M) := by
  intro ε hε
  match ct_exists_bound_nat hArch θ with
  | ⟨R, hθ⟩ =>
    match expTaylor_cauchy hArch (natCastF_nonneg R) ε hε with
    | ⟨N, hN⟩ =>
      refine ⟨N, fun m n hm hn => ?_⟩
      change -ε < cosTaylor θ m - cosTaylor θ n ∧ cosTaylor θ m - cosTaylor θ n < ε
      have hre_eq : ∀ M, (cexpImagTaylor θ (2 * M + 1)).re = cosTaylor θ M := fun M => by
        rw [cexpImagTaylor_split]
      have hm' : N ≤ 2 * m + 1 :=
        Nat.le_trans hm (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right m m) (Nat.le_succ _))
      have hn' : N ≤ 2 * n + 1 :=
        Nat.le_trans hn (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right n n) (Nat.le_succ _))
      rw [← hre_eq m, ← hre_eq n]
      cases Nat.le_total (2 * m + 1) (2 * n + 1) with
      | inl hle =>
        have hb := (ct_cexpImagTaylor_diff_bound (natCastF_nonneg R) hθ hle).1
        have he := (hN (2 * n + 1) (2 * m + 1) hn' hm').2
        have h1 : -ε < (cexpImagTaylor θ (2 * n + 1)).re - (cexpImagTaylor θ (2 * m + 1)).re :=
          ct_lt_of_lt_of_le (ct_neg_lt_neg he) hb.1
        have h2 : (cexpImagTaylor θ (2 * n + 1)).re - (cexpImagTaylor θ (2 * m + 1)).re < ε :=
          ct_lt_of_le_of_lt hb.2 he
        rw [← neg_sub (cexpImagTaylor θ (2 * n + 1)).re]
        exact ⟨ct_neg_lt_neg h2, by have := ct_neg_lt_neg h1; rw [neg_neg] at this; exact this⟩
      | inr hle =>
        have hb := (ct_cexpImagTaylor_diff_bound (natCastF_nonneg R) hθ hle).1
        have he := (hN (2 * m + 1) (2 * n + 1) hm' hn').2
        exact ⟨ct_lt_of_lt_of_le (ct_neg_lt_neg he) hb.1, ct_lt_of_le_of_lt hb.2 he⟩

theorem sinTaylor_cauchy (hArch : IsArchimedeanF F) (θ : F) :
    IsCauchyF (fun M => sinTaylor θ M) := by
  intro ε hε
  match ct_exists_bound_nat hArch θ with
  | ⟨R, hθ⟩ =>
    match expTaylor_cauchy hArch (natCastF_nonneg R) ε hε with
    | ⟨N, hN⟩ =>
      refine ⟨N, fun m n hm hn => ?_⟩
      change -ε < sinTaylor θ m - sinTaylor θ n ∧ sinTaylor θ m - sinTaylor θ n < ε
      have him_eq : ∀ M, (cexpImagTaylor θ (2 * M + 1)).im = sinTaylor θ M := fun M => by
        rw [cexpImagTaylor_split]
      have hm' : N ≤ 2 * m + 1 :=
        Nat.le_trans hm (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right m m) (Nat.le_succ _))
      have hn' : N ≤ 2 * n + 1 :=
        Nat.le_trans hn (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right n n) (Nat.le_succ _))
      rw [← him_eq m, ← him_eq n]
      cases Nat.le_total (2 * m + 1) (2 * n + 1) with
      | inl hle =>
        have hb := (ct_cexpImagTaylor_diff_bound (natCastF_nonneg R) hθ hle).2
        have he := (hN (2 * n + 1) (2 * m + 1) hn' hm').2
        have h1 : -ε < (cexpImagTaylor θ (2 * n + 1)).im - (cexpImagTaylor θ (2 * m + 1)).im :=
          ct_lt_of_lt_of_le (ct_neg_lt_neg he) hb.1
        have h2 : (cexpImagTaylor θ (2 * n + 1)).im - (cexpImagTaylor θ (2 * m + 1)).im < ε :=
          ct_lt_of_le_of_lt hb.2 he
        rw [← neg_sub (cexpImagTaylor θ (2 * n + 1)).im]
        exact ⟨ct_neg_lt_neg h2, by have := ct_neg_lt_neg h1; rw [neg_neg] at this; exact this⟩
      | inr hle =>
        have hb := (ct_cexpImagTaylor_diff_bound (natCastF_nonneg R) hθ hle).2
        have he := (hN (2 * m + 1) (2 * n + 1) hm' hn').2
        exact ⟨ct_lt_of_lt_of_le (ct_neg_lt_neg he) hb.1, ct_lt_of_le_of_lt hb.2 he⟩

private theorem ct_powF_abs_bound {x R : F} (hR : (0 : F) ≤ R) (hx : -R ≤ x ∧ x ≤ R) (n : Nat) :
    -trigPowF R n ≤ trigPowF x n ∧ trigPowF x n ≤ trigPowF R n := by
  induction n with
  | zero =>
    change -(1 : F) ≤ 1 ∧ (1 : F) ≤ 1
    exact ⟨ct_le_trans (ct_neg_nonpos_of_nonneg (le_of_lt OrderedField.zero_lt_one))
      (le_of_lt OrderedField.zero_lt_one), le_refl _⟩
  | succ k ih =>
    change -(trigPowF R k * R) ≤ trigPowF x k * x ∧ trigPowF x k * x ≤ trigPowF R k * R
    have h1 : ∀ a b A B : F, (0 : F) ≤ A → (0 : F) ≤ B →
        (-A ≤ a ∧ a ≤ A) → (-B ≤ b ∧ b ≤ B) → -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
      intro a b A B hA hB ha hb
      have hcase : ∀ u v U V : F, (0 : F) ≤ U → (0 : F) ≤ V →
          (0 : F) ≤ u → u ≤ U → (-V ≤ v ∧ v ≤ V) → -(U * V) ≤ u * v ∧ u * v ≤ U * V := by
        intro u v U V _ hV hu huU hv
        constructor
        · have h1 := ct_mul_le_mul_of_nonneg_left hv.1 hu
          have h2 := ct_mul_le_mul_of_nonneg_right huU hV
          rw [mul_neg] at h1
          exact ct_le_trans (ct_neg_le_neg h2) h1
        · have h1 := ct_mul_le_mul_of_nonneg_left hv.2 hu
          have h2 := ct_mul_le_mul_of_nonneg_right huU hV
          exact ct_le_trans h1 h2
      cases OrderedField.lt_trichotomy a 0 with
      | inl hneg =>
        have hpos : (0 : F) ≤ -a := le_of_lt (neg_pos_of_neg hneg)
        have hle : -a ≤ A := by have := ct_neg_le_neg ha.1; rw [neg_neg] at this; exact this
        have hr := hcase (-a) b A B hA hB hpos hle hb
        rw [neg_mul] at hr
        exact ⟨by have := ct_neg_le_neg hr.2; rw [neg_neg] at this; exact this,
               by have := ct_neg_le_neg hr.1; rw [neg_neg, neg_neg] at this; exact this⟩
      | inr hnn =>
        have hpos : (0 : F) ≤ a := by
          cases hnn with
          | inl hz => rw [hz]; exact le_refl _
          | inr hp => exact le_of_lt hp
        exact hcase a b A B hA hB hpos ha.2 hb
    exact h1 _ _ _ _ (powF_nonneg hR k) hR ih hx

theorem sincTaylor_cauchy (hArch : IsArchimedeanF F) (u : F) :
    IsCauchyF (fun M => sincTaylor u M) := by
  intro ε hε
  match ct_exists_bound_nat hArch u with
  | ⟨R, hu⟩ =>
    match expTaylor_cauchy hArch (natCastF_nonneg R) ε hε with
    | ⟨N, hN⟩ =>
      refine ⟨N, fun m n hm hn => ?_⟩
      change -ε < sincTaylor u m - sincTaylor u n ∧ sincTaylor u m - sincTaylor u n < ε
      have hterm_b : ∀ j, -(trigPowF (natCastF R) (2 * j) / factF (2 * j)) ≤ sincTerm u j ∧
          sincTerm u j ≤ trigPowF (natCastF R) (2 * j) / factF (2 * j) := fun j => by
        have hpow := ct_powF_abs_bound (natCastF_nonneg R) hu (2 * j)
        have hfact_le : factF (F := F) (2 * j) ≤ factF (2 * j + 1) :=
          natCastF_le_mono (by
            change factNat (2 * j) ≤ (2 * j + 1) * factNat (2 * j)
            have h1 : 1 * factNat (2 * j) ≤ (2 * j + 1) * factNat (2 * j) :=
              Nat.mul_le_mul_right _ (Nat.succ_pos _)
            rw [Nat.one_mul] at h1; exact h1)
        have hdiv : trigPowF (natCastF R) (2 * j) / factF (2 * j + 1) ≤
            trigPowF (natCastF R) (2 * j) / factF (2 * j) :=
          ct_div_le_div_of_pos_left (powF_nonneg (natCastF_nonneg R) _) (factF_pos _) hfact_le
        have hs1 : -(trigPowF (natCastF R) (2 * j) / factF (2 * j + 1)) ≤ sincTerm u j ∧
            sincTerm u j ≤ trigPowF (natCastF R) (2 * j) / factF (2 * j + 1) := by
          change _ ≤ trigPowF (-1) j * (trigPowF u (2 * j) / factF (2 * j + 1)) ∧ _
          have hq : -(trigPowF (natCastF R) (2 * j) / factF (2 * j + 1)) ≤
              trigPowF u (2 * j) / factF (2 * j + 1) ∧
              trigPowF u (2 * j) / factF (2 * j + 1) ≤
              trigPowF (natCastF R) (2 * j) / factF (2 * j + 1) := by
            have hinv : (0 : F) ≤ inv (factF (2 * j + 1)) := le_of_lt (inv_pos (factF_pos _))
            constructor
            · rw [← ct_neg_div, div_eq_mul_inv, div_eq_mul_inv]
              exact ct_mul_le_mul_of_nonneg_right hpow.1 hinv
            · rw [div_eq_mul_inv, div_eq_mul_inv]
              exact ct_mul_le_mul_of_nonneg_right hpow.2 hinv
          have hsign_all : ∀ k : Nat, trigPowF (-1 : F) k = 1 ∨ trigPowF (-1 : F) k = -1 := by
            intro k
            induction k with
            | zero => exact Or.inl rfl
            | succ k' ih =>
              change trigPowF (-1 : F) k' * (-1) = 1 ∨ trigPowF (-1 : F) k' * (-1) = -1
              cases ih with
              | inl hp => right; rw [hp, one_mul]
              | inr hn1 => left; rw [hn1, neg_mul_neg, one_mul]
          cases hsign_all j with
          | inl hp =>
            change _ ≤ trigPowF (-1) j * (trigPowF u (2 * j) / factF (2 * j + 1)) ∧
                   trigPowF (-1) j * (trigPowF u (2 * j) / factF (2 * j + 1)) ≤ _
            rw [hp, one_mul]; exact hq
          | inr hn1 =>
            change _ ≤ trigPowF (-1) j * (trigPowF u (2 * j) / factF (2 * j + 1)) ∧
                   trigPowF (-1) j * (trigPowF u (2 * j) / factF (2 * j + 1)) ≤ _
            rw [hn1, neg_mul, one_mul]
            exact ⟨ct_neg_le_neg hq.2, by have := ct_neg_le_neg hq.1; rw [neg_neg] at this; exact this⟩
        exact ⟨ct_le_trans (ct_neg_le_neg hdiv) hs1.1, ct_le_trans hs1.2 hdiv⟩
      have hdiff_le : ∀ a b : Nat, N ≤ a → a ≤ b →
          -(trigExpTaylor (natCastF R) (2 * b) - trigExpTaylor (natCastF R) (2 * a)) ≤
            sincTaylor u b - sincTaylor u a ∧
          sincTaylor u b - sincTaylor u a ≤
            trigExpTaylor (natCastF R) (2 * b) - trigExpTaylor (natCastF R) (2 * a) := by
        intro a b _ hab
        cases Nat.eq_or_lt_of_le hab with
        | inl heq =>
          subst heq
          rw [sub_self, sub_self, neg_zero]
          exact ⟨le_refl _, le_refl _⟩
        | inr hlt =>
          have hrew : sincTaylor u b - sincTaylor u a =
              ctSum (fun j => sincTerm u (a + 1 + j)) (b - (a + 1)) :=
            ctSum_shift_split (sincTerm u) a b hlt
          have hle1 : ctSum (fun j => sincTerm u (a + 1 + j)) (b - (a + 1)) ≤
              ctSum (fun j => trigPowF (natCastF R) (2 * (a + 1 + j)) / factF (2 * (a + 1 + j))) (b - (a + 1)) :=
            ctSum_le_ctSum (fun j _ => (hterm_b (a + 1 + j)).2)
          have hle2 : -ctSum (fun j => trigPowF (natCastF R) (2 * (a + 1 + j)) / factF (2 * (a + 1 + j))) (b - (a + 1)) ≤
              ctSum (fun j => sincTerm u (a + 1 + j)) (b - (a + 1)) := by
            rw [← ctSum_neg]
            exact ctSum_le_ctSum (fun j _ => (hterm_b (a + 1 + j)).1)
          have hsub_le : ctSum (fun j => trigPowF (natCastF (F := F) R) (2 * (a + 1 + j)) / factF (2 * (a + 1 + j))) (b - (a + 1)) ≤
              trigExpTaylor (natCastF (F := F) R) (2 * b) - trigExpTaylor (natCastF (F := F) R) (2 * a) := by
            have hsplit := ctSum_shift_split (fun k => trigPowF (natCastF (F := F) R) k / factF k) (2 * a) (2 * b)
              (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos 1))
            change _ ≤ ctSum (fun k => trigPowF (natCastF R) k / factF k) (2 * b) -
                       ctSum (fun k => trigPowF (natCastF R) k / factF k) (2 * a)
            rw [hsplit]
            let g : Nat → F := fun k => trigPowF (natCastF R) k / factF k
            have hg_nn : ∀ k, (0 : F) ≤ g k := fun k =>
              div_nonneg_ct (powF_nonneg (natCastF_nonneg R) _) (factF_pos _)
            have heven_le : ∀ r : Nat,
                ctSum (fun j => g (2 * a + 2 + 2 * j)) r ≤
                ctSum (fun j => g (2 * a + 1 + j)) (2 * r + 1) := by
              intro r
              induction r with
              | zero =>
                change g (2 * a + 2) ≤ g (2 * a + 1) + g (2 * a + 2)
                have := ct_add_le_add_right (hg_nn (2 * a + 1)) (g (2 * a + 2))
                rw [zero_add] at this; exact this
              | succ r' ih =>
                rw [ctSum_succ]
                have hstep : 2 * (r' + 1) + 1 = (2 * r' + 1) + 1 + 1 := by
                  rw [Nat.mul_succ]
                rw [hstep, ctSum_succ, ctSum_succ]
                have hidx : 2 * a + 2 + 2 * (r' + 1) = 2 * a + 1 + ((2 * r' + 1) + 1 + 1) := by
                  rw [Nat.mul_succ]
                  change 2 * a + 2 + (2 * r' + 1 + 1) = 2 * a + 1 + (2 * r' + 1 + 1 + 1)
                  rw [Nat.add_assoc (2 * a) 2, Nat.add_assoc (2 * a) 1,
                      Nat.add_comm 2 (2 * r' + 1 + 1), Nat.add_comm 1 (2 * r' + 1 + 1 + 1)]
                rw [hidx]
                have h1 := ct_add_le_add_right ih (g (2 * a + 1 + ((2 * r' + 1) + 1 + 1)))
                have h2 : ctSum (fun j => g (2 * a + 1 + j)) (2 * r' + 1) ≤
                    ctSum (fun j => g (2 * a + 1 + j)) (2 * r' + 1) +
                    g (2 * a + 1 + ((2 * r' + 1) + 1)) := by
                  have := ct_add_le_add_left (hg_nn (2 * a + 1 + ((2 * r' + 1) + 1)))
                    (ctSum (fun j => g (2 * a + 1 + j)) (2 * r' + 1))
                  rw [add_zero] at this; exact this
                exact ct_le_trans h1 (ct_add_le_add_right h2 _)
            have hidx_eq : ∀ j, 2 * (a + 1 + j) = 2 * a + 2 + 2 * j := fun j => by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
            have heq_sum : ctSum (fun j => g (2 * (a + 1 + j))) (b - (a + 1)) =
                ctSum (fun j => g (2 * a + 2 + 2 * j)) (b - (a + 1)) :=
              ctSum_congr (fun j _ => by rw [hidx_eq j])
            have hlen : 2 * (b - (a + 1)) + 1 = 2 * b - (2 * a + 1) := by
              have h1 : (2 * b - (2 * a + 1)) + (2 * a + 1) = 2 * b :=
                ct_nat_sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos 1)))
              have h2 : (2 * (b - (a + 1)) + 1) + (2 * a + 1) = 2 * b := by
                have hb_sub : (b - (a + 1)) + (a + 1) = b := ct_nat_sub_add_cancel hlt
                calc (2 * (b - (a + 1)) + 1) + (2 * a + 1)
                    = 2 * (b - (a + 1)) + (2 * a + 2) := by
                      rw [Nat.add_assoc, Nat.add_comm 1 (2 * a + 1), Nat.add_assoc]
                  _ = 2 * ((b - (a + 1)) + (a + 1)) := by
                      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
                  _ = 2 * b := by rw [hb_sub]
              exact ct_nat_add_right_cancel (Eq.trans h2 h1.symm)
            rw [heq_sum, ← hlen]
            exact heven_le (b - (a + 1))
          rw [hrew]
          exact ⟨ct_le_trans (ct_neg_le_neg hsub_le) hle2, ct_le_trans hle1 hsub_le⟩
      have hm2 : N ≤ 2 * m := Nat.le_trans hm (by rw [Nat.two_mul]; exact Nat.le_add_right m m)
      have hn2 : N ≤ 2 * n := Nat.le_trans hn (by rw [Nat.two_mul]; exact Nat.le_add_right n n)
      cases Nat.le_total m n with
      | inl hle =>
        have hb := hdiff_le m n hm hle
        have he := (hN (2 * n) (2 * m) hn2 hm2).2
        have h1 : -ε < sincTaylor u n - sincTaylor u m :=
          ct_lt_of_lt_of_le (ct_neg_lt_neg he) hb.1
        have h2 : sincTaylor u n - sincTaylor u m < ε :=
          ct_lt_of_le_of_lt hb.2 he
        rw [← neg_sub (sincTaylor u n)]
        exact ⟨ct_neg_lt_neg h2, by have := ct_neg_lt_neg h1; rw [neg_neg] at this; exact this⟩
      | inr hle =>
        have hb := hdiff_le n m hn hle
        have he := (hN (2 * m) (2 * n) hm2 hn2).2
        exact ⟨ct_lt_of_lt_of_le (ct_neg_lt_neg he) hb.1, ct_lt_of_le_of_lt hb.2 he⟩

/-- Helper: `cexpImagTaylor θ (2*M+1)` product rules immediately yield
    `cos(α + β)`, `sin(α + β)` addition & subtraction laws. -/
theorem cos_add_tendstoZero (hArch : IsArchimedeanF F) (α β : F) :
    TendstoZeroF (fun M =>
      cosTaylor (α + β) M - (cosTaylor α M * cosTaylor β M - sinTaylor α M * sinTaylor β M)) := by
  have h := (cexpImagTaylor_mul_tendstoZero hArch α β).1
  refine ct_tendstoZero_congr (fun M => neg_sub _ _)
    (ct_tendstoZero_neg (s := fun M =>
      (cosTaylor α M * cosTaylor β M - sinTaylor α M * sinTaylor β M) - cosTaylor (α + β) M)
      (fun ε hε => by
        match h ε hε with
        | ⟨N, hN⟩ =>
          refine ⟨N, fun M hM => ?_⟩
          change -ε < (cosTaylor α M * cosTaylor β M - sinTaylor α M * sinTaylor β M) - cosTaylor (α + β) M ∧
                 (cosTaylor α M * cosTaylor β M - sinTaylor α M * sinTaylor β M) - cosTaylor (α + β) M < ε
          have hM' : N ≤ 2 * M + 1 :=
            Nat.le_trans hM (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right M M) (Nat.le_succ _))
          have hs := hN (2 * M + 1) hM'
          have heq : (cexpImagTaylor α (2 * M + 1) * cexpImagTaylor β (2 * M + 1) -
              cexpImagTaylor (α + β) (2 * M + 1)).re =
              (cosTaylor α M * cosTaylor β M - sinTaylor α M * sinTaylor β M) - cosTaylor (α + β) M := by
            rw [cexpImagTaylor_split, cexpImagTaylor_split, cexpImagTaylor_split]
            rfl
          rw [← heq]
          exact hs))

theorem sin_add_tendstoZero (hArch : IsArchimedeanF F) (α β : F) :
    TendstoZeroF (fun M =>
      sinTaylor (α + β) M - (sinTaylor α M * cosTaylor β M + cosTaylor α M * sinTaylor β M)) := by
  have h := (cexpImagTaylor_mul_tendstoZero hArch α β).2
  refine ct_tendstoZero_congr (fun M => neg_sub _ _)
    (ct_tendstoZero_neg (s := fun M =>
      (sinTaylor α M * cosTaylor β M + cosTaylor α M * sinTaylor β M) - sinTaylor (α + β) M)
      (fun ε hε => by
        match h ε hε with
        | ⟨N, hN⟩ =>
          refine ⟨N, fun M hM => ?_⟩
          change -ε < (sinTaylor α M * cosTaylor β M + cosTaylor α M * sinTaylor β M) - sinTaylor (α + β) M ∧
                 (sinTaylor α M * cosTaylor β M + cosTaylor α M * sinTaylor β M) - sinTaylor (α + β) M < ε
          have hM' : N ≤ 2 * M + 1 :=
            Nat.le_trans hM (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right M M) (Nat.le_succ _))
          have hs := hN (2 * M + 1) hM'
          have heq : (cexpImagTaylor α (2 * M + 1) * cexpImagTaylor β (2 * M + 1) -
              cexpImagTaylor (α + β) (2 * M + 1)).im =
              (sinTaylor α M * cosTaylor β M + cosTaylor α M * sinTaylor β M) - sinTaylor (α + β) M := by
            rw [cexpImagTaylor_split, cexpImagTaylor_split, cexpImagTaylor_split]
            change cosTaylor α M * sinTaylor β M + sinTaylor α M * cosTaylor β M - sinTaylor (α + β) M = _
            rw [add_comm (cosTaylor α M * sinTaylor β M)]
          rw [← heq]
          exact hs))

theorem cos_sub_tendstoZero (hArch : IsArchimedeanF F) (α β : F) :
    TendstoZeroF (fun M =>
      cosTaylor (α - β) M - (cosTaylor α M * cosTaylor β M + sinTaylor α M * sinTaylor β M)) := by
  refine ct_tendstoZero_congr (fun M => ?_) (cos_add_tendstoZero hArch α (-β))
  rw [← sub_eq_add_neg, cosTaylor_neg, sinTaylor_neg, mul_neg,
      sub_eq_add_neg (cosTaylor α M * cosTaylor β M), neg_neg]

theorem sin_sub_tendstoZero (hArch : IsArchimedeanF F) (α β : F) :
    TendstoZeroF (fun M =>
      sinTaylor (α - β) M - (sinTaylor α M * cosTaylor β M - cosTaylor α M * sinTaylor β M)) := by
  refine ct_tendstoZero_congr (fun M => ?_) (sin_add_tendstoZero hArch α (-β))
  rw [← sub_eq_add_neg, cosTaylor_neg, sinTaylor_neg, mul_neg, ← sub_eq_add_neg]

/-- **Pythagorean Unit-Circle Identity** derived bottom-up from Euler's formula:
    `sin²(θ) + cos²(θ) - 1 → 0`. -/
theorem pythagoras_tendstoZero (hArch : IsArchimedeanF F) (θ : F) :
    TendstoZeroF (fun M => sq (sinTaylor θ M) + sq (cosTaylor θ M) - 1) := by
  refine ct_tendstoZero_congr (fun M => ?_)
    (ct_tendstoZero_neg (cos_sub_tendstoZero hArch θ θ))
  rw [sub_self, cosTaylor_zero]
  change -(1 - (cosTaylor θ M * cosTaylor θ M + sinTaylor θ M * sinTaylor θ M)) =
         sinTaylor θ M * sinTaylor θ M + cosTaylor θ M * cosTaylor θ M - 1
  rw [neg_sub, add_comm (cosTaylor θ M * cosTaylor θ M)]

/-- **Unit-Circle Bounds**: for every `θ : F` and `ε > 0`, eventually `sin²(θ) < 1 + ε` and `cos²(θ) < 1 + ε`. -/
theorem sin_cos_sq_le_one_plus_eps (hArch : IsArchimedeanF F) (θ : F) {ε : F} (hε : (0 : F) < ε) :
    ∃ N : Nat, ∀ M : Nat, N ≤ M →
      sq (sinTaylor θ M) < 1 + ε ∧ sq (cosTaylor θ M) < 1 + ε := by
  match pythagoras_tendstoZero hArch θ ε hε with
  | ⟨N, hN⟩ =>
    refine ⟨N, fun M hM => ?_⟩
    have hlt : sq (sinTaylor θ M) + sq (cosTaylor θ M) - 1 < ε := (hN M hM).2
    have hsum : sq (sinTaylor θ M) + sq (cosTaylor θ M) < 1 + ε := by
      have := ct_add_lt_add_left hlt 1
      rw [add_comm 1 (sq (sinTaylor θ M) + sq (cosTaylor θ M) - 1), sub_add_cancel] at this
      exact this
    constructor
    · have hle : sq (sinTaylor θ M) ≤ sq (sinTaylor θ M) + sq (cosTaylor θ M) := by
        have := ct_add_le_add_left (sq_nonneg (cosTaylor θ M)) (sq (sinTaylor θ M))
        rw [add_zero] at this; exact this
      exact ct_lt_of_le_of_lt hle hsum
    · have hle : sq (cosTaylor θ M) ≤ sq (sinTaylor θ M) + sq (cosTaylor θ M) := by
        have := ct_add_le_add_right (sq_nonneg (sinTaylor θ M)) (sq (cosTaylor θ M))
        rw [zero_add] at this; exact this
      exact ct_lt_of_le_of_lt hle hsum

/-- **Double-Angle Cosine Identity** (`h_trig` derived bottom-up):
    `cos(2x) - (1 - 2 sin²(x)) → 0`. -/
theorem cos_two_mul_tendstoZero (hArch : IsArchimedeanF F) (x : F) :
    TendstoZeroF (fun M => cosTaylor (2 * x) M - (1 - 2 * sq (sinTaylor x M))) := by
  have h1 := cos_add_tendstoZero hArch x x
  have h2 := pythagoras_tendstoZero hArch x
  have hsum := ct_tendstoZero_add h1 h2
  refine ct_tendstoZero_congr (fun M => ?_) hsum
  have h2x : (2 : F) * x = x + x := by
    change ((1 : F) + 1) * x = x + x; rw [add_mul, one_mul]
  rw [h2x]
  have htwo : 2 * sq (sinTaylor x M) = sq (sinTaylor x M) + sq (sinTaylor x M) := by
    change ((1 : F) + 1) * _ = _; rw [add_mul, one_mul]
  let C := cosTaylor (x + x) M
  let c2 := sq (cosTaylor x M)
  let s2 := sq (sinTaylor x M)
  change (C - (c2 - s2)) + (s2 + c2 - 1) = C - (1 - 2 * s2)
  rw [htwo, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
      sub_eq_add_neg (s2 + c2), sub_eq_add_neg C, sub_eq_add_neg 1, neg_add, neg_neg]
  calc (C + (-c2 + s2)) + ((s2 + c2) + -1)
      = C + ((-c2 + s2) + ((s2 + c2) + -1)) := by rw [add_assoc]
    _ = C + (((-c2 + s2) + (s2 + c2)) + -1) := by rw [← add_assoc (-c2 + s2)]
    _ = C + (((-c2 + c2) + (s2 + s2)) + -1) := by
        congr 1; congr 1
        rw [add_comm s2 c2, add_add_add_comm]
    _ = C + ((s2 + s2) + -1) := by
        rw [neg_add_cancel, zero_add]
    _ = C + (-1 + (s2 + s2)) := by
        rw [add_comm (s2 + s2) (-1)]

/-- **Double-Angle Sine Identity**:
    `sin(2x) - 2 sin(x) cos(x) → 0`. -/
theorem sin_two_mul_tendstoZero (hArch : IsArchimedeanF F) (x : F) :
    TendstoZeroF (fun M => sinTaylor (2 * x) M - 2 * (sinTaylor x M * cosTaylor x M)) := by
  refine ct_tendstoZero_congr (fun M => ?_) (sin_add_tendstoZero hArch x x)
  have h2x : (2 : F) * x = x + x := by
    change ((1 : F) + 1) * x = x + x; rw [add_mul, one_mul]
  rw [h2x]
  have htwo : 2 * (sinTaylor x M * cosTaylor x M) =
      sinTaylor x M * cosTaylor x M + sinTaylor x M * cosTaylor x M := by
    change ((1 : F) + 1) * _ = _; rw [add_mul, one_mul]
  rw [htwo, mul_comm (cosTaylor x M) (sinTaylor x M)]

/-- **Josephson Difference-to-Product Secant Identity** (`JosephsonTrigLaw.cos_diff_secant` derived bottom-up):
    `((1 - cos φ₁) - (1 - cos φ₀)) - (sin((φ₀ + φ₁)/2) * sinc((φ₁ - φ₀)/2)) * (φ₁ - φ₀) → 0`.
    Uses `mul_sincTaylor_eq_sinTaylor` (`u * sincTaylor u M = sinTaylor u M`) identically for ALL `u`,
    so it holds with ZERO division by zero even when `φ₁ = φ₀`! -/
theorem josephson_cos_diff_secant_tendstoZero (hArch : IsArchimedeanF F) (φ₀ φ₁ : F) :
    TendstoZeroF (fun M =>
      ((1 - cosTaylor φ₁ M) - (1 - cosTaylor φ₀ M)) -
      (sinTaylor ((φ₀ + φ₁) / 2) M * sincTaylor ((φ₁ - φ₀) / 2) M) * (φ₁ - φ₀)) := by
  let a : F := (φ₀ + φ₁) / 2
  let d : F := (φ₁ - φ₀) / 2
  have hsum : a + d = φ₁ := by
    change (φ₀ + φ₁) / 2 + (φ₁ - φ₀) / 2 = φ₁
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul]
    have hnum : (φ₀ + φ₁) + (φ₁ - φ₀) = 2 * φ₁ := by
      rw [sub_eq_add_neg, add_comm φ₀ φ₁, add_add_add_comm, add_neg_cancel, add_zero]
      change φ₁ + φ₁ = ((1 : F) + 1) * φ₁; rw [add_mul, one_mul]
    rw [hnum, mul_comm 2 φ₁, mul_assoc, mul_inv_cancel two_ne_zero, mul_one]
  have hdiff : a - d = φ₀ := by
    change (φ₀ + φ₁) / 2 - (φ₁ - φ₀) / 2 = φ₀
    rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg, ← neg_mul, ← add_mul]
    have hnum : (φ₀ + φ₁) + -(φ₁ - φ₀) = 2 * φ₀ := by
      rw [neg_sub, sub_eq_add_neg, add_comm φ₀ φ₁, add_comm φ₀ (-φ₁),
          add_add_add_comm, add_neg_cancel, zero_add]
      change φ₀ + φ₀ = ((1 : F) + 1) * φ₀; rw [add_mul, one_mul]
    rw [hnum, mul_comm 2 φ₀, mul_assoc, mul_inv_cancel two_ne_zero, mul_one]
  have hφ_eq : φ₁ - φ₀ = 2 * d := by
    change φ₁ - φ₀ = 2 * ((φ₁ - φ₀) / 2)
    rw [mul_comm 2, div_mul_cancel _ two_ne_zero]
  have h1 := cos_sub_tendstoZero hArch a d
  have h2 := cos_add_tendstoZero hArch a d
  have hsub := ct_tendstoZero_sub h1 h2
  refine ct_tendstoZero_congr (fun M => ?_) hsub
  rw [hsum, hdiff]
  have h_sinc : (sinTaylor a M * sincTaylor d M) * (φ₁ - φ₀) =
      2 * (sinTaylor a M * sinTaylor d M) := by
    rw [hφ_eq, ← mul_assoc, mul_comm (sinTaylor a M * sincTaylor d M) 2, mul_assoc,
        mul_assoc (sinTaylor a M), mul_comm (sincTaylor d M) d, mul_sincTaylor_eq_sinTaylor]
  rw [h_sinc]
  let c0 := cosTaylor φ₀ M
  let c1 := cosTaylor φ₁ M
  let cc := cosTaylor a M * cosTaylor d M
  let ss := sinTaylor a M * sinTaylor d M
  change (c0 - (cc + ss)) - (c1 - (cc - ss)) = ((1 - c1) - (1 - c0)) - 2 * ss
  have htwo : 2 * ss = ss + ss := by
    change ((1 : F) + 1) * ss = ss + ss; rw [add_mul, one_mul]
  rw [htwo]
  calc (c0 - (cc + ss)) - (c1 - (cc - ss))
      = (c0 + (-cc + -ss)) + (-c1 + (cc + -ss)) := by
        rw [sub_eq_add_neg (c0 - _), neg_sub, sub_eq_add_neg c0, neg_add,
            sub_eq_add_neg cc ss, sub_eq_add_neg (cc + -ss) c1, add_comm (cc + -ss) (-c1)]
    _ = (c0 + -c1) + ((-cc + cc) + (-ss + -ss)) := by
        rw [add_add_add_comm c0 (-cc + -ss) (-c1) (cc + -ss)]
        congr 1
        exact add_add_add_comm (-cc) (-ss) cc (-ss)
    _ = (c0 + -c1) + (-ss + -ss) := by
        rw [neg_add_cancel, zero_add]
    _ = ((1 + -c1) + (c0 + -1)) + -(ss + ss) := by
        rw [neg_add]
        congr 1
        calc c0 + -c1
            = (c0 + -c1) + (1 + -1) := by rw [add_neg_cancel, add_zero]
          _ = (1 + -c1) + (c0 + -1) := by
              rw [add_comm c0 (-c1), add_add_add_comm, add_comm (-c1) 1]
    _ = ((1 - c1) - (1 - c0)) - (ss + ss) := by
        rw [sub_eq_add_neg (1 - c1), neg_sub, sub_eq_add_neg 1 c1,
            sub_eq_add_neg c0 1, sub_eq_add_neg ((1 + -c1) + (c0 + -1))]

end TrigLawsFromEuler


/-! ## Section 5: Constructive `π/2`, `π`, Rational Enclosure & `2π`-Periodicity over `FieldLeanRat` -/

section ConstructivePi

private theorem ct_int_mul_one : ∀ x : Int, x * (1 : Int) = x
  | Int.ofNat n => by change Int.ofNat (n * 1) = Int.ofNat n; rw [Nat.mul_one]
  | Int.negSucc n => by change Int.negOfNat (Nat.succ n * 1) = Int.negSucc n; rw [Nat.mul_one]; rfl

private theorem ct_int_zero_mul : ∀ x : Int, (0 : Int) * x = 0
  | Int.ofNat n => by change Int.ofNat (0 * n) = Int.ofNat 0; rw [Nat.zero_mul]
  | Int.negSucc n => by change Int.negOfNat (0 * Nat.succ n) = Int.ofNat 0; rw [Nat.zero_mul]; rfl

private theorem ct_rat_gcd_one_right (n : Nat) : flGcd n 1 = 1 :=
  ct_nat_eq_one_of_dvd_one (flGcd_dvd_right n 1)

private def ctRatOfNat (n : Nat) : FieldLeanRat :=
  ⟨Int.ofNat n, 1, Nat.succ_pos 0, ct_rat_gcd_one_right n⟩

private theorem ct_natCastF_rat_eq : ∀ n : Nat,
    natCastF (F := FieldLeanRat) n = ctRatOfNat n
  | 0 => rfl
  | n + 1 => by
    rw [natCastF_succ, ct_natCastF_rat_eq n]
    apply FieldLeanRat.eq_of_cross_mul
    change (FieldLeanRat.mkRat (Int.ofNat n * Int.ofNat 1 + (1 : Int) * Int.ofNat 1) (1 * 1) (Nat.succ_pos 0)).num *
        Int.ofNat (1 * 1) =
      Int.ofNat (n + 1) *
        Int.ofNat (FieldLeanRat.mkRat (Int.ofNat n * Int.ofNat 1 + (1 : Int) * Int.ofNat 1) (1 * 1) (Nat.succ_pos 0)).den
    have hlhs : Int.ofNat n * Int.ofNat 1 + (1 : Int) * Int.ofNat 1 = Int.ofNat (n + 1) := by
      change Int.ofNat n * (1 : Int) + (1 : Int) * (1 : Int) = Int.ofNat (n + 1)
      rw [ct_int_mul_one, ct_int_mul_one]; rfl
    rw [hlhs]
    exact FieldLeanRat.mkRat_cross_mul (Int.ofNat (n + 1)) (1 * 1) (Nat.succ_pos 0)

/-- Decidable `≤` on `FieldLeanRat` with strictly zero axioms. -/
private def decLeRat (a b : FieldLeanRat) : Decidable (a ≤ b) :=
  match inferInstanceAs (Decidable (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)) with
  | isTrue hlt => isTrue (Or.inl hlt)
  | isFalse hnotlt =>
    match inferInstanceAs (Decidable (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)) with
    | isTrue heq => isTrue (Or.inr (FieldLeanRat.eq_of_cross_mul heq))
    | isFalse hne =>
      isFalse (fun hle =>
        match hle with
        | Or.inl hlt => hnotlt hlt
        | Or.inr heq => hne (by rw [heq]))

/-- `FieldLeanRat` satisfies `IsArchimedeanF` unconditionally with **ZERO axioms**! -/
theorem isArchimedean_FieldLeanRat : IsArchimedeanF FieldLeanRat := by
  intro r
  have z_nat_zero_sub : ∀ d : Nat, 0 - d = 0 := fun d => by
    induction d with
    | zero => rfl
    | succ d' ih => change (0 - d').pred = 0; rw [ih]; rfl
  have z_nat_self_sub_add : ∀ a d : Nat, a - (a + d) = 0 := fun a d => by
    induction a with
    | zero => exact z_nat_zero_sub (0 + d)
    | succ a' ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih
  have hint_negSucc_lt_zero : ∀ k : Nat, Int.negSucc k < (0 : Int) := fun k => by
    change Int.NonNeg ((0 : Int) - (Int.negSucc k + 1))
    cases k with
    | zero => exact Int.NonNeg.mk 0
    | succ k' =>
      have hstep : Int.negSucc (k' + 1) + 1 = Int.negSucc k' := by
        change Int.subNatNat 1 (k' + 2) = Int.negSucc k'
        unfold Int.subNatNat
        have h1 : k' + 2 - 1 = k' + 1 := rfl
        rw [h1]
      have heq : (0 : Int) - (Int.negSucc (k' + 1) + 1) = Int.ofNat (k' + 1) := by
        rw [hstep]; change Int.ofNat (0 + (k' + 1)) = Int.ofNat (k' + 1); rw [Nat.zero_add]
      rw [heq]; exact Int.NonNeg.mk (k' + 1)
  have hint_ofNat_lt_ofNat : ∀ {m n : Nat}, m < n → Int.ofNat m < Int.ofNat n := by
    intro m n h
    change Int.NonNeg (Int.subNatNat n (m + 1))
    have hd : (m + 1) + (n - (m + 1)) = n := ct_nat_add_sub_cancel' h
    have heq : Int.subNatNat n (m + 1) = Int.ofNat (n - (m + 1)) := by
      unfold Int.subNatNat
      rw [← hd]
      have hz1 : ((m + 1) + (n - (m + 1))) - (m + 1) = n - (m + 1) :=
        ct_nat_add_sub_cancel_left (m + 1) (n - (m + 1))
      rw [hz1, z_nat_self_sub_add]
    rw [heq]; exact Int.NonNeg.mk (n - (m + 1))
  cases r with
  | mk rnum rden rden_pos rgcd =>
    revert rgcd
    cases rnum with
    | ofNat k =>
      intro rgcd
      refine ⟨k, ?_⟩
      rw [ct_natCastF_rat_eq k]
      have hle_nat : k ≤ k * rden := ct_nat_le_mul_of_pos_right k rden_pos
      cases Nat.eq_or_lt_of_le hle_nat with
      | inl heq =>
        apply Or.inr
        apply FieldLeanRat.eq_of_cross_mul
        change Int.ofNat k * (1 : Int) = Int.ofNat k * Int.ofNat rden
        rw [ct_int_mul_one]
        exact congrArg Int.ofNat heq
      | inr hlt =>
        apply Or.inl
        change Int.ofNat k * (1 : Int) < Int.ofNat k * Int.ofNat rden
        rw [ct_int_mul_one]
        exact hint_ofNat_lt_ofNat hlt
    | negSucc k =>
      intro rgcd
      refine ⟨0, Or.inl ?_⟩
      change Int.negSucc k * (1 : Int) < (0 : Int) * Int.ofNat rden
      rw [ct_int_mul_one, ct_int_zero_mul]
      exact hint_negSucc_lt_zero k

section LeibnizBrackets

variable {F : Type u} [OrderedField F]

/-- For `0 ≤ q ≤ 2` and `j ≥ 1`, consecutive `|cosTerm q j|` magnitudes are non-increasing:
    `q^{2j+2}/(2j+2)! ≤ q^{2j}/(2j)!` (since `q² ≤ 4 ≤ 3·4 ≤ (2j+1)(2j+2)`). -/
theorem cosMag_step_le {q : F} (hq0 : (0 : F) ≤ q) (hq2 : q ≤ 2) {j : Nat} (hj : 1 ≤ j) :
    trigPowF q (2 * (j + 1)) / factF (2 * (j + 1)) ≤ trigPowF q (2 * j) / factF (2 * j) := by
  have h2eq : natCastF (F := F) 2 = 2 := by
    rw [natCastF_succ, natCastF_succ, natCastF_zero, zero_add]; rfl
  have hq2_le : sq q ≤ (2 : F) * 2 := by
    change q * q ≤ 2 * 2
    exact ct_mul_le_mul_nonneg hq0 hq0 hq2 hq2
  have hd1 : (2 : F) ≤ natCastF (2 * j + 1) := by
    have : 2 ≤ 2 * j + 1 := by
      have : 2 * 1 ≤ 2 * j := Nat.mul_le_mul_left 2 hj
      exact Nat.le_trans this (Nat.le_succ _)
    have h := natCastF_le_mono (F := F) this; rw [h2eq] at h; exact h
  have hd2 : (2 : F) ≤ natCastF (2 * j + 2) := by
    have : 2 ≤ 2 * j + 2 := Nat.le_add_left 2 _
    have h := natCastF_le_mono (F := F) this; rw [h2eq] at h; exact h
  have hprod : sq q ≤ natCastF (2 * j + 1) * natCastF (2 * j + 2) :=
    ct_le_trans hq2_le (ct_mul_le_mul_nonneg (le_of_lt two_pos) (le_of_lt two_pos) hd1 hd2)
  have hpow : trigPowF q (2 * (j + 1)) = trigPowF q (2 * j) * sq q := by
    rw [Nat.mul_succ]
    change (trigPowF q (2 * j) * q) * q = trigPowF q (2 * j) * (q * q)
    exact mul_assoc _ _ _
  have hfact : factF (F := F) (2 * (j + 1)) =
      factF (2 * j) * (natCastF (2 * j + 1) * natCastF (2 * j + 2)) := by
    rw [Nat.mul_succ]
    change natCastF ((2 * j + 2) * ((2 * j + 1) * factNat (2 * j))) = _
    rw [natCastF_mul, natCastF_mul]
    change (natCastF (2 * j + 2) * (natCastF (2 * j + 1) * factF (2 * j))) =
           factF (2 * j) * (natCastF (2 * j + 1) * natCastF (2 * j + 2))
    rw [mul_comm (natCastF (2 * j + 2)), mul_assoc, mul_comm (natCastF (2 * j + 1)), mul_assoc, mul_comm (natCastF (2 * j + 2))]
  have hpos_d : (0 : F) < natCastF (2 * j + 1) * natCastF (2 * j + 2) :=
    OrderedField.mul_pos (natCastF_pos (Nat.succ_pos _)) (natCastF_pos (Nat.succ_pos _))
  have hfrac : sq q / (natCastF (2 * j + 1) * natCastF (2 * j + 2)) ≤ 1 := by
    have := ct_mul_le_mul_of_nonneg_right hprod (le_of_lt (inv_pos hpos_d))
    rw [mul_inv_cancel (ne_of_gt hpos_d), ← div_eq_mul_inv] at this
    exact this
  rw [hpow, hfact]
  have hrew : (trigPowF q (2 * j) * sq q) / (factF (2 * j) * (natCastF (2 * j + 1) * natCastF (2 * j + 2))) =
      (trigPowF q (2 * j) / factF (2 * j)) * (sq q / (natCastF (2 * j + 1) * natCastF (2 * j + 2))) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    rw [ct_inv_mul_eq_mul_inv (ne_of_gt (factF_pos (2 * j))) (ne_of_gt hpos_d)]
    exact mul_mul_mul_comm _ _ _ _
  rw [hrew]
  have hnn := div_nonneg_ct (powF_nonneg hq0 (2 * j)) (factF_pos (2 * j))
  have h := ct_mul_le_mul_of_nonneg_left hfrac hnn
  rw [mul_one] at h; exact h

/-- For `0 ≤ q ≤ 2` and ALL `j : Nat`, consecutive `|sinTerm q j|` magnitudes are non-increasing:
    `q^{2j+3}/(2j+3)! ≤ q^{2j+1}/(2j+1)!` (since `q² ≤ 4 ≤ 2·3 = 6 ≤ (2j+2)(2j+3)`). -/
theorem sinMag_step_le {q : F} (hq0 : (0 : F) ≤ q) (hq2 : q ≤ 2) (j : Nat) :
    trigPowF q (2 * (j + 1) + 1) / factF (2 * (j + 1) + 1) ≤ trigPowF q (2 * j + 1) / factF (2 * j + 1) := by
  have h2eq : natCastF (F := F) 2 = 2 := by
    rw [natCastF_succ, natCastF_succ, natCastF_zero, zero_add]; rfl
  have hq2_le : sq q ≤ (2 : F) * 2 := by
    change q * q ≤ 2 * 2
    exact ct_mul_le_mul_nonneg hq0 hq0 hq2 hq2
  have hd1 : (2 : F) ≤ natCastF (2 * j + 2) := by
    have h := natCastF_le_mono (F := F) (Nat.le_add_left 2 (2 * j)); rw [h2eq] at h; exact h
  have hd2 : (2 : F) ≤ natCastF (2 * j + 3) := by
    have h := natCastF_le_mono (F := F) (Nat.le_trans (Nat.le_add_left 2 (2 * j)) (Nat.le_succ _))
    rw [h2eq] at h; exact h
  have hprod : sq q ≤ natCastF (2 * j + 2) * natCastF (2 * j + 3) :=
    ct_le_trans hq2_le (ct_mul_le_mul_nonneg (le_of_lt two_pos) (le_of_lt two_pos) hd1 hd2)
  have hpow : trigPowF q (2 * (j + 1) + 1) = trigPowF q (2 * j + 1) * sq q := by
    rw [Nat.mul_succ]
    change (trigPowF q (2 * j + 1) * q) * q = trigPowF q (2 * j + 1) * (q * q)
    exact mul_assoc _ _ _
  have hfact : factF (F := F) (2 * (j + 1) + 1) =
      factF (2 * j + 1) * (natCastF (2 * j + 2) * natCastF (2 * j + 3)) := by
    rw [Nat.mul_succ]
    change natCastF ((2 * j + 3) * ((2 * j + 2) * factNat (2 * j + 1))) = _
    rw [natCastF_mul, natCastF_mul]
    change (natCastF (2 * j + 3) * (natCastF (2 * j + 2) * factF (2 * j + 1))) =
           factF (2 * j + 1) * (natCastF (2 * j + 2) * natCastF (2 * j + 3))
    rw [mul_comm (natCastF (2 * j + 3)), mul_assoc, mul_comm (natCastF (2 * j + 2)), mul_assoc, mul_comm (natCastF (2 * j + 3))]
  have hpos_d : (0 : F) < natCastF (2 * j + 2) * natCastF (2 * j + 3) :=
    OrderedField.mul_pos (natCastF_pos (Nat.succ_pos _)) (natCastF_pos (Nat.succ_pos _))
  have hfrac : sq q / (natCastF (2 * j + 2) * natCastF (2 * j + 3)) ≤ 1 := by
    have := ct_mul_le_mul_of_nonneg_right hprod (le_of_lt (inv_pos hpos_d))
    rw [mul_inv_cancel (ne_of_gt hpos_d), ← div_eq_mul_inv] at this
    exact this
  rw [hpow, hfact]
  have hrew : (trigPowF q (2 * j + 1) * sq q) / (factF (2 * j + 1) * (natCastF (2 * j + 2) * natCastF (2 * j + 3))) =
      (trigPowF q (2 * j + 1) / factF (2 * j + 1)) * (sq q / (natCastF (2 * j + 2) * natCastF (2 * j + 3))) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    rw [ct_inv_mul_eq_mul_inv (ne_of_gt (factF_pos (2 * j + 1))) (ne_of_gt hpos_d)]
    exact mul_mul_mul_comm _ _ _ _
  rw [hrew]
  have hnn := div_nonneg_ct (powF_nonneg hq0 (2 * j + 1)) (factF_pos (2 * j + 1))
  have h := ct_mul_le_mul_of_nonneg_left hfrac hnn
  rw [mul_one] at h; exact h

/-- Generic alternating-series Leibniz bound (proved cleanly by 2-step induction on `r`). -/
theorem ct_alt_sum_bracket (a : Nat → F) (s0 : Nat)
    (hnn : ∀ k, (0 : F) ≤ a k)
    (hdec : ∀ k, s0 ≤ k → a (k + 1) ≤ a k) :
    ∀ r : Nat,
      (0 : F) ≤ ctSum (fun j => trigPowF (-1 : F) j * a (s0 + j)) r ∧
      ctSum (fun j => trigPowF (-1 : F) j * a (s0 + j)) r ≤ a s0 := by
  have hpair : ∀ k : Nat, ∀ m : Nat, s0 ≤ m →
      (0 : F) ≤ ctSum (fun j => trigPowF (-1 : F) j * a (m + j)) k ∧
      ctSum (fun j => trigPowF (-1 : F) j * a (m + j)) k ≤ a m := by
    intro k
    induction k with
    | zero =>
      intro m _
      change (0 : F) ≤ (1 : F) * a (m + 0) ∧ (1 : F) * a (m + 0) ≤ a m
      rw [one_mul, Nat.add_zero]; exact ⟨hnn m, le_refl _⟩
    | succ k' ih =>
      intro m hm
      -- split off the first term: S(m, k'+1) = a(m) - S(m+1, k')
      have hsplit : ∀ (t : Nat) (x : Nat),
          ctSum (fun j => trigPowF (-1 : F) j * a (x + j)) (t + 1) =
          a x - ctSum (fun j => trigPowF (-1 : F) j * a (x + 1 + j)) t := by
        intro t
        induction t with
        | zero =>
          intro x
          change (1 : F) * a (x + 0) + ((1 : F) * (-1)) * a (x + 1) =
                 a x - (1 : F) * a (x + 1 + 0)
          rw [one_mul, one_mul, one_mul, Nat.add_zero, Nat.add_zero, neg_mul, one_mul, sub_eq_add_neg]
        | succ t' iht =>
          intro x
          rw [ctSum_succ, iht x, ctSum_succ, sub_eq_add_neg, sub_eq_add_neg, neg_add, ← add_assoc]
          congr 1
          have hidx : x + (t' + 1 + 1) = x + 1 + (t' + 1) := by
            rw [Nat.add_assoc x 1 (t' + 1), Nat.add_comm 1 (t' + 1)]
          rw [hidx]
          change (trigPowF (-1 : F) (t' + 1) * (-1)) * a (x + 1 + (t' + 1)) =
                 -(trigPowF (-1 : F) (t' + 1) * a (x + 1 + (t' + 1)))
          rw [mul_neg, mul_one, neg_mul]
      rw [hsplit k' m]
      have hsub := ih (m + 1) (Nat.le_trans hm (Nat.le_succ m))
      constructor
      · have hle : ctSum (fun j => trigPowF (-1 : F) j * a (m + 1 + j)) k' ≤ a m :=
          ct_le_trans hsub.2 (hdec m hm)
        have h1 := ct_add_le_add_right hle (-ctSum (fun j => trigPowF (-1 : F) j * a (m + 1 + j)) k')
        rw [add_neg_cancel, ← sub_eq_add_neg] at h1
        exact h1
      · have h1 := ct_add_le_add_left (ct_neg_nonpos_of_nonneg hsub.1) (a m)
        rw [add_zero, ← sub_eq_add_neg] at h1
        exact h1
  exact fun r => hpair r s0 (Nat.le_refl s0)

private theorem ct_powF_neg_one_shift (k j : Nat) :
    trigPowF (-1 : F) (k + j) = trigPowF (-1 : F) k * trigPowF (-1 : F) j := by
  induction j with
  | zero =>
    rw [Nat.add_zero]
    change trigPowF (-1 : F) k = trigPowF (-1 : F) k * 1
    rw [mul_one]
  | succ j' ih =>
    change trigPowF (-1 : F) (k + j') * (-1) = trigPowF (-1 : F) k * (trigPowF (-1 : F) j' * (-1))
    rw [ih, mul_assoc]

/-- Alternating cosine bracket for `0 ≤ q ≤ 2`:
    - odd partial sum `cosTaylor q (2k+1)` ≤ `cosTaylor q M` for all `M ≥ 2k+1` (when `k ≥ 0`)
    - even partial sum `cosTaylor q (2k)` ≥ `cosTaylor q M` for all `M ≥ 2k` (when `k ≥ 1`). -/
theorem cosTaylor_le_even_of_ge {q : F} (hq0 : (0 : F) ≤ q) (hq2 : q ≤ 2)
    {k M : Nat} (hk : 1 ≤ k) (hM : 2 * k ≤ M) :
    cosTaylor q M ≤ cosTaylor q (2 * k) := by
  cases Nat.eq_or_lt_of_le hM with
  | inl heq => rw [heq]; exact le_refl _
  | inr hlt =>
    have hsplit := ctSum_shift_split (cosTerm q) (2 * k) M hlt
    have hsub : cosTaylor q M - cosTaylor q (2 * k) =
        -ctSum (fun j => trigPowF (-1 : F) j * (trigPowF q (2 * (2 * k + 1 + j)) / factF (2 * (2 * k + 1 + j))))
          (M - (2 * k + 1)) := by
      change ctSum (cosTerm q) M - ctSum (cosTerm q) (2 * k) = _
      rw [hsplit, ← ctSum_neg]
      refine ctSum_congr (fun j _ => ?_)
      change trigPowF (-1 : F) (2 * k + 1 + j) * (trigPowF q (2 * (2 * k + 1 + j)) / factF (2 * (2 * k + 1 + j))) = _
      rw [ct_powF_neg_one_shift]
      have hsign_odd : trigPowF (-1 : F) (2 * k + 1) = -1 := by
        have heven : ∀ t : Nat, trigPowF (-1 : F) (2 * t) = 1 := fun t => by
          induction t with
          | zero => rfl
          | succ t' ih =>
            rw [Nat.mul_succ]
            change (trigPowF (-1 : F) (2 * t') * (-1)) * (-1) = 1
            rw [ih, one_mul, neg_mul_neg, one_mul]
        change trigPowF (-1 : F) (2 * k) * (-1) = -1
        rw [heven k, one_mul]
      rw [hsign_odd, neg_mul, one_mul, neg_mul]
    have hnn := (ct_alt_sum_bracket
      (fun r => trigPowF q (2 * r) / factF (2 * r)) (2 * k + 1)
      (fun r => div_nonneg_ct (powF_nonneg hq0 _) (factF_pos _))
      (fun r hr => cosMag_step_le hq0 hq2 (Nat.le_trans hk (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_left k k) (Nat.le_trans (Nat.le_succ (2 * k)) hr))))
      (M - (2 * k + 1))).1
    have hle0 : cosTaylor q M - cosTaylor q (2 * k) ≤ 0 := by
      rw [hsub]; exact ct_neg_nonpos_of_nonneg hnn
    have h := ct_add_le_add_right hle0 (cosTaylor q (2 * k))
    rw [zero_add, sub_add_cancel] at h
    exact h

theorem cosTaylor_ge_odd_of_ge {q : F} (hq0 : (0 : F) ≤ q) (hq2 : q ≤ 2)
    {k M : Nat} (hM : 2 * k + 1 ≤ M) :
    cosTaylor q (2 * k + 1) ≤ cosTaylor q M := by
  cases Nat.eq_or_lt_of_le hM with
  | inl heq => rw [heq]; exact le_refl _
  | inr hlt =>
    have hsplit := ctSum_shift_split (cosTerm q) (2 * k + 1) M hlt
    have hsub : cosTaylor q M - cosTaylor q (2 * k + 1) =
        ctSum (fun j => trigPowF (-1 : F) j * (trigPowF q (2 * (2 * k + 2 + j)) / factF (2 * (2 * k + 2 + j))))
          (M - (2 * k + 2)) := by
      change ctSum (cosTerm q) M - ctSum (cosTerm q) (2 * k + 1) = _
      rw [hsplit]
      refine ctSum_congr (fun j _ => ?_)
      change trigPowF (-1 : F) (2 * k + 1 + 1 + j) * (trigPowF q (2 * (2 * k + 1 + 1 + j)) / factF (2 * (2 * k + 1 + 1 + j))) = _
      rw [ct_powF_neg_one_shift]
      have heven : ∀ t : Nat, trigPowF (-1 : F) (2 * t) = 1 := fun t => by
        induction t with
        | zero => rfl
        | succ t' ih =>
          rw [Nat.mul_succ]
          change (trigPowF (-1 : F) (2 * t') * (-1)) * (-1) = 1
          rw [ih, one_mul, neg_mul_neg, one_mul]
      have hidx : 2 * k + 1 + 1 = 2 * (k + 1) := by rw [Nat.mul_succ]
      rw [hidx, heven (k + 1), one_mul]
    have hnn := (ct_alt_sum_bracket
      (fun r => trigPowF q (2 * r) / factF (2 * r)) (2 * k + 2)
      (fun r => div_nonneg_ct (powF_nonneg hq0 _) (factF_pos _))
      (fun r hr => cosMag_step_le hq0 hq2 (Nat.le_trans (Nat.le_add_left 1 (2 * k + 1)) hr))
      (M - (2 * k + 2))).1
    have hge0 : (0 : F) ≤ cosTaylor q M - cosTaylor q (2 * k + 1) := by
      rw [hsub]; exact hnn
    have h := ct_add_le_add_right hge0 (cosTaylor q (2 * k + 1))
    rw [zero_add, sub_add_cancel] at h
    exact h

theorem sinTaylor_ge_odd_of_ge {q : F} (hq0 : (0 : F) ≤ q) (hq2 : q ≤ 2)
    {k M : Nat} (hM : 2 * k + 1 ≤ M) :
    sinTaylor q (2 * k + 1) ≤ sinTaylor q M := by
  cases Nat.eq_or_lt_of_le hM with
  | inl heq => rw [heq]; exact le_refl _
  | inr hlt =>
    have hsplit := ctSum_shift_split (sinTerm q) (2 * k + 1) M hlt
    have hsub : sinTaylor q M - sinTaylor q (2 * k + 1) =
        ctSum (fun j => trigPowF (-1 : F) j * (trigPowF q (2 * (2 * k + 2 + j) + 1) / factF (2 * (2 * k + 2 + j) + 1)))
          (M - (2 * k + 2)) := by
      change ctSum (sinTerm q) M - ctSum (sinTerm q) (2 * k + 1) = _
      rw [hsplit]
      refine ctSum_congr (fun j _ => ?_)
      change trigPowF (-1 : F) (2 * k + 1 + 1 + j) * (trigPowF q (2 * (2 * k + 1 + 1 + j) + 1) / factF (2 * (2 * k + 1 + 1 + j) + 1)) = _
      rw [ct_powF_neg_one_shift]
      have heven : ∀ t : Nat, trigPowF (-1 : F) (2 * t) = 1 := fun t => by
        induction t with
        | zero => rfl
        | succ t' ih =>
          rw [Nat.mul_succ]
          change (trigPowF (-1 : F) (2 * t') * (-1)) * (-1) = 1
          rw [ih, one_mul, neg_mul_neg, one_mul]
      have hidx : 2 * k + 1 + 1 = 2 * (k + 1) := by rw [Nat.mul_succ]
      rw [hidx, heven (k + 1), one_mul]
    have hnn := (ct_alt_sum_bracket
      (fun r => trigPowF q (2 * r + 1) / factF (2 * r + 1)) (2 * k + 2)
      (fun r => div_nonneg_ct (powF_nonneg hq0 _) (factF_pos _))
      (fun r _ => sinMag_step_le hq0 hq2 r)
      (M - (2 * k + 2))).1
    have hge0 : (0 : F) ≤ sinTaylor q M - sinTaylor q (2 * k + 1) := by
      rw [hsub]; exact hnn
    have h := ct_add_le_add_right hge0 (sinTaylor q (2 * k + 1))
    rw [zero_add, sub_add_cancel] at h
    exact h

end LeibnizBrackets

/-! ### Pure `Nat` + `[OrderedField F]` Certified Rational Signs & Computable Bisection for `π/2` and `π` -/

/-- Constructive positive rational `p / q` in any `[OrderedField F]`. -/
private theorem natCastF_lt_mono {F : Type u} [OrderedField F] {a b : Nat} (h : a < b) :
    natCastF (F := F) a < natCastF b := by
  have h1 : natCastF (F := F) (a + 1) ≤ natCastF b := natCastF_le_mono h
  rw [natCastF_succ] at h1
  have h0 : natCastF (F := F) a < natCastF a + 1 := by
    have hp := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) (natCastF a)
    change natCastF (F := F) a + 0 < natCastF a + 1 at hp
    rw [add_zero] at hp
    exact hp
  exact ct_lt_of_lt_of_le h0 h1

def natFrac {F : Type u} [OrderedField F] (p q : Nat) : F :=
  natCastF p / natCastF q

private theorem natCastF_pow {F : Type u} [OrderedField F] (q : Nat) :
    ∀ k : Nat, natCastF (F := F) (q ^ k) = trigPowF (natCastF q) k
  | 0 => natCastF_one
  | k + 1 => by
    rw [Nat.pow_succ, natCastF_mul, powF_succ, natCastF_pow q k]

private theorem powF_div_eq {F : Type u} [OrderedField F] (a b : F) (hb : b ≠ 0) :
    ∀ k : Nat, trigPowF (a / b) k = trigPowF a k / trigPowF b k
  | 0 => by
    change (1 : F) = (1 : F) / 1
    exact (ct_div_one 1).symm
  | k + 1 => by
    have hbk : trigPowF b k ≠ 0 := by
      induction k with
      | zero => exact ne_of_gt OrderedField.zero_lt_one
      | succ k' ih => exact mul_ne_zero ih hb
    rw [powF_succ, powF_succ, powF_succ, powF_div_eq a b hb k, ct_div_mul_div hbk hb]

/-- Exact clearing-denominators identity for a single `cosTaylor` term `(p/q)^k / k!`
    scaled by `q^N * N!` (`k + rem = N`, `mult * k! = N!`). -/
private theorem natFrac_term_scale {F : Type u} [OrderedField F]
    (p q k rem mult N : Nat) (hq : 0 < q)
    (hk : k + rem = N) (hf : mult * factNat k = factNat N) :
    (trigPowF (natFrac (F := F) p q) k / factF k) * natCastF (q ^ N * factNat N) =
    natCastF (p ^ k * (q ^ rem * mult)) := by
  have hqf_pos : (0 : F) < natCastF q := natCastF_pos hq
  have hqf_ne : natCastF (F := F) q ≠ 0 := ne_of_gt hqf_pos
  have hqk_pos : (0 : F) < natCastF (q ^ k) := by
    rw [natCastF_pow]; exact powF_pos hqf_pos k
  have hqk_ne : natCastF (F := F) (q ^ k) ≠ 0 := ne_of_gt hqk_pos
  have hfk_ne : factF (F := F) k ≠ 0 := ne_of_gt (factF_pos k)
  unfold natFrac
  rw [powF_div_eq _ _ hqf_ne k, ← natCastF_pow p k, ← natCastF_pow q k]
  have hdiv2 : (natCastF (F := F) (p ^ k) / natCastF (q ^ k)) / factF k =
      natCastF (p ^ k) / (natCastF (q ^ k) * factF k) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← ct_inv_mul_eq_mul_inv hqk_ne hfk_ne, ← div_eq_mul_inv]
  rw [hdiv2]
  have hpowN : q ^ N = q ^ k * q ^ rem := by rw [← hk]; exact ct_nat_pow_add q k rem
  have hN_split : q ^ N * factNat N = (q ^ rem * mult) * (q ^ k * factNat k) := by
    rw [hpowN, ← hf]
    calc (q ^ k * q ^ rem) * (mult * factNat k)
        = q ^ k * (q ^ rem * (mult * factNat k)) := ct_nat_mul_assoc _ _ _
      _ = q ^ k * ((q ^ rem * mult) * factNat k) := by rw [ct_nat_mul_assoc (q ^ rem)]
      _ = (q ^ rem * mult) * (q ^ k * factNat k) := ct_nat_mul_left_comm _ _ _
  rw [hN_split, natCastF_mul, natCastF_mul (q ^ k) (factNat k)]
  change (natCastF (F := F) (p ^ k) / (natCastF (q ^ k) * factF k)) *
         (natCastF (q ^ rem * mult) * (natCastF (q ^ k) * factF k)) = _
  rw [mul_comm (natCastF (F := F) (q ^ rem * mult)),
      ← mul_assoc,
      div_mul_cancel _ (mul_ne_zero hqk_ne hfk_ne),
      ← natCastF_mul]

private def posCos4 (p q : Nat) : Nat :=
  (q ^ 8 * 40320) + p ^ 4 * (q ^ 4 * 1680) + p ^ 8 * (q ^ 0 * 1)

private def negCos4 (p q : Nat) : Nat :=
  p ^ 2 * (q ^ 6 * 20160) + p ^ 6 * (q ^ 2 * 56)

private def posCos5 (p q : Nat) : Nat :=
  (q ^ 10 * 3628800) + p ^ 4 * (q ^ 6 * 151200) + p ^ 8 * (q ^ 2 * 90)

private def negCos5 (p q : Nat) : Nat :=
  p ^ 2 * (q ^ 8 * 1814400) + p ^ 6 * (q ^ 4 * 5040) + p ^ 10 * (q ^ 0 * 1)

private theorem sign_cosTerm_even {F : Type u} [OrderedField F] (x : F) :
    cosTerm x 0 = trigPowF x 0 / factF 0 ∧
    cosTerm x 1 = -(trigPowF x 2 / factF 2) ∧
    cosTerm x 2 = trigPowF x 4 / factF 4 ∧
    cosTerm x 3 = -(trigPowF x 6 / factF 6) ∧
    cosTerm x 4 = trigPowF x 8 / factF 8 ∧
    cosTerm x 5 = -(trigPowF x 10 / factF 10) := by
  have hp0 : trigPowF (-1 : F) 0 = 1 := rfl
  have hp1 : trigPowF (-1 : F) 1 = -1 := by change (1 : F) * (-1) = -1; exact one_mul (-1)
  have hp2 : trigPowF (-1 : F) 2 = 1 := by change trigPowF (-1 : F) 1 * (-1) = 1; rw [hp1, neg_mul_neg, one_mul]
  have hp3 : trigPowF (-1 : F) 3 = -1 := by change trigPowF (-1 : F) 2 * (-1) = -1; rw [hp2, one_mul]
  have hp4 : trigPowF (-1 : F) 4 = 1 := by change trigPowF (-1 : F) 3 * (-1) = 1; rw [hp3, neg_mul_neg, one_mul]
  have hp5 : trigPowF (-1 : F) 5 = -1 := by change trigPowF (-1 : F) 4 * (-1) = -1; rw [hp4, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change trigPowF (-1 : F) 0 * (trigPowF x 0 / factF 0) = _; rw [hp0, one_mul]
  · change trigPowF (-1 : F) 1 * (trigPowF x 2 / factF 2) = _; rw [hp1, neg_mul, one_mul]
  · change trigPowF (-1 : F) 2 * (trigPowF x 4 / factF 4) = _; rw [hp2, one_mul]
  · change trigPowF (-1 : F) 3 * (trigPowF x 6 / factF 6) = _; rw [hp3, neg_mul, one_mul]
  · change trigPowF (-1 : F) 4 * (trigPowF x 8 / factF 8) = _; rw [hp4, one_mul]
  · change trigPowF (-1 : F) 5 * (trigPowF x 10 / factF 10) = _; rw [hp5, neg_mul, one_mul]

/-- Universal zero-axiom negative-sign certificate for `cosTaylor (p/q) 4 < 0` in ANY `[OrderedField F]`. -/
theorem cosTaylor4_neg_of_nat_cert {F : Type u} [OrderedField F] {p q k : Nat}
    (hq : 0 < q) (hcert : negCos4 p q - posCos4 p q = k + 1) :
    cosTaylor (natFrac (F := F) p q) 4 < 0 := by
  let x := natFrac (F := F) p q
  let D : F := natCastF (q ^ 8 * factNat 8)
  have hD_pos : (0 : F) < D := natCastF_pos (Nat.mul_pos (Nat.pow_pos hq) (factNat_pos 8))
  have hs := sign_cosTerm_even x
  have hexp : cosTaylor x 4 * D = natCastF (posCos4 p q) - natCastF (negCos4 p q) := by
    change ((((cosTerm x 0 + cosTerm x 1) + cosTerm x 2) + cosTerm x 3) + cosTerm x 4) * D = _
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1]
    rw [add_mul, add_mul, add_mul, add_mul, neg_mul, neg_mul]
    rw [natFrac_term_scale p q 0 8 40320 8 hq rfl rfl,
        natFrac_term_scale p q 2 6 20160 8 hq rfl rfl,
        natFrac_term_scale p q 4 4 1680 8 hq rfl rfl,
        natFrac_term_scale p q 6 2 56 8 hq rfl rfl,
        natFrac_term_scale p q 8 0 1 8 hq rfl rfl]
    have hp0 : p ^ 0 * (q ^ 8 * 40320) = q ^ 8 * 40320 := Nat.one_mul _
    rw [hp0]
    let a0 : F := natCastF (q ^ 8 * 40320)
    let b1 : F := natCastF (p ^ 2 * (q ^ 6 * 20160))
    let a2 : F := natCastF (p ^ 4 * (q ^ 4 * 1680))
    let b3 : F := natCastF (p ^ 6 * (q ^ 2 * 56))
    let a4 : F := natCastF (p ^ 8 * (q ^ 0 * 1))
    unfold posCos4 negCos4
    rw [natCastF_add, natCastF_add, natCastF_add]
    change (((a0 + -b1) + a2) + -b3) + a4 = ((a0 + a2) + a4) - (b1 + b3)
    calc (((a0 + -b1) + a2) + -b3) + a4
        = ((a0 + a2) + (-b1 + -b3)) + a4 := by
            rw [add_assoc a0 (-b1) a2, add_comm (-b1) a2, ← add_assoc a0 a2 (-b1),
                add_assoc (a0 + a2) (-b1) (-b3)]
      _ = ((a0 + a2) + a4) + (-b1 + -b3) := by
            rw [add_assoc (a0 + a2), add_comm (-b1 + -b3) a4, ← add_assoc (a0 + a2)]
      _ = ((a0 + a2) + a4) - (b1 + b3) := by
            rw [sub_eq_add_neg ((a0 + a2) + a4), neg_add]
  have hlt_nat : posCos4 p q < negCos4 p q := ct_nat_lt_of_sub_eq_succ hcert
  have hlt_F : natCastF (F := F) (posCos4 p q) < natCastF (negCos4 p q) := natCastF_lt_mono hlt_nat
  have hprod_neg : cosTaylor x 4 * D < 0 := by
    rw [hexp]
    have h := ct_add_lt_add_right hlt_F (-natCastF (negCos4 p q))
    rw [add_neg_cancel, ← sub_eq_add_neg] at h
    exact h
  cases OrderedField.lt_trichotomy (cosTaylor x 4) 0 with
  | inl hlt => exact hlt
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, zero_mul] at hprod_neg
      exact False.elim (OrderedField.lt_irrefl 0 hprod_neg)
    | inr hgt =>
      exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans (OrderedField.mul_pos hgt hD_pos) hprod_neg))

/-- Universal zero-axiom positive-sign certificate for `0 < cosTaylor (p/q) 5` in ANY `[OrderedField F]`. -/
theorem cosTaylor5_pos_of_nat_cert {F : Type u} [OrderedField F] {p q k : Nat}
    (hq : 0 < q) (hcert : posCos5 p q - negCos5 p q = k + 1) :
    (0 : F) < cosTaylor (natFrac (F := F) p q) 5 := by
  let x := natFrac (F := F) p q
  let D : F := natCastF (q ^ 10 * factNat 10)
  have hD_pos : (0 : F) < D := natCastF_pos (Nat.mul_pos (Nat.pow_pos hq) (factNat_pos 10))
  have hs := sign_cosTerm_even x
  have hexp : cosTaylor x 5 * D = natCastF (posCos5 p q) - natCastF (negCos5 p q) := by
    change (((((cosTerm x 0 + cosTerm x 1) + cosTerm x 2) + cosTerm x 3) + cosTerm x 4) + cosTerm x 5) * D = _
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2]
    rw [add_mul, add_mul, add_mul, add_mul, add_mul, neg_mul, neg_mul, neg_mul]
    rw [natFrac_term_scale p q 0 10 3628800 10 hq rfl rfl,
        natFrac_term_scale p q 2 8 1814400 10 hq rfl rfl,
        natFrac_term_scale p q 4 6 151200 10 hq rfl rfl,
        natFrac_term_scale p q 6 4 5040 10 hq rfl rfl,
        natFrac_term_scale p q 8 2 90 10 hq rfl rfl,
        natFrac_term_scale p q 10 0 1 10 hq rfl rfl]
    have hp0 : p ^ 0 * (q ^ 10 * 3628800) = q ^ 10 * 3628800 := Nat.one_mul _
    rw [hp0]
    let a0 : F := natCastF (q ^ 10 * 3628800)
    let b1 : F := natCastF (p ^ 2 * (q ^ 8 * 1814400))
    let a2 : F := natCastF (p ^ 4 * (q ^ 6 * 151200))
    let b3 : F := natCastF (p ^ 6 * (q ^ 4 * 5040))
    let a4 : F := natCastF (p ^ 8 * (q ^ 2 * 90))
    let b5 : F := natCastF (p ^ 10 * (q ^ 0 * 1))
    unfold posCos5 negCos5
    rw [natCastF_add, natCastF_add, natCastF_add, natCastF_add]
    change ((((a0 + -b1) + a2) + -b3) + a4) + -b5 = ((a0 + a2) + a4) - ((b1 + b3) + b5)
    calc ((((a0 + -b1) + a2) + -b3) + a4) + -b5
        = (((a0 + a2) + (-b1 + -b3)) + a4) + -b5 := by
            rw [add_assoc a0 (-b1) a2, add_comm (-b1) a2, ← add_assoc a0 a2 (-b1),
                add_assoc (a0 + a2) (-b1) (-b3)]
      _ = (((a0 + a2) + a4) + (-b1 + -b3)) + -b5 := by
            rw [add_assoc (a0 + a2), add_comm (-b1 + -b3) a4, ← add_assoc (a0 + a2)]
      _ = ((a0 + a2) + a4) + ((-b1 + -b3) + -b5) := add_assoc _ _ _
      _ = ((a0 + a2) + a4) - ((b1 + b3) + b5) := by
            rw [sub_eq_add_neg ((a0 + a2) + a4), neg_add, neg_add]
  have hlt_nat : negCos5 p q < posCos5 p q := ct_nat_lt_of_sub_eq_succ hcert
  have hlt_F : natCastF (F := F) (negCos5 p q) < natCastF (posCos5 p q) := natCastF_lt_mono hlt_nat
  have hprod_pos : (0 : F) < cosTaylor x 5 * D := by
    rw [hexp]
    have h := ct_add_lt_add_right hlt_F (-natCastF (negCos5 p q))
    rw [add_neg_cancel, ← sub_eq_add_neg] at h
    exact h
  cases OrderedField.lt_trichotomy (cosTaylor x 5) 0 with
  | inl hlt =>
    have hneg : cosTaylor x 5 * D < 0 := by
      have hm := OrderedField.mul_pos (neg_pos_of_neg hlt) hD_pos
      rw [neg_mul] at hm
      have h2 := ct_neg_lt_neg hm; rw [neg_neg] at h2; change cosTaylor x 5 * D < -(0 : F) at h2; rw [neg_zero] at h2; exact h2
    exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans hprod_pos hneg))
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, zero_mul] at hprod_pos
      exact False.elim (OrderedField.lt_irrefl 0 hprod_pos)
    | inr hgt => exact hgt

def halfPiLo0 : FieldLeanRat := natFrac 3 2
def halfPiHi0 : FieldLeanRat := natFrac 8 5
def piHalfLo  : FieldLeanRat := natFrac 157 100
def piHalfHi  : FieldLeanRat := natFrac 63 40

private theorem halfPiLo0_nonneg : (0 : FieldLeanRat) ≤ halfPiLo0 :=
  div_nonneg_ct (natCastF_nonneg 3) (natCastF_pos (Nat.succ_pos 1))

private theorem halfPiHi0_le_two : halfPiHi0 ≤ 2 := by
  unfold halfPiHi0 natFrac
  have h5 : (0 : FieldLeanRat) < natCastF 5 := natCastF_pos (Nat.succ_pos 4)
  have h8_lt_10 : natCastF (F := FieldLeanRat) 8 < natCastF 10 :=
    natCastF_lt_mono (ct_nat_lt_of_sub_eq_succ (k := 1) rfl)
  have h10 : natCastF (F := FieldLeanRat) 10 = 2 * natCastF 5 := by
    rw [show (10 : Nat) = 2 * 5 from rfl, natCastF_mul]
    have h2 : natCastF (F := FieldLeanRat) 2 = 2 := by
      rw [natCastF_succ, natCastF_succ, natCastF_zero, zero_add]; rfl
    rw [h2]
  rw [h10] at h8_lt_10
  have hm := ct_mul_lt_mul_of_pos_right h8_lt_10 (inv_pos h5)
  rw [← div_eq_mul_inv, mul_assoc, mul_inv_cancel (ne_of_gt h5), mul_one] at hm
  exact le_of_lt hm

private theorem halfPiLo0_lt_halfPiHi0 : halfPiLo0 < halfPiHi0 := by
  unfold halfPiLo0 halfPiHi0 natFrac
  have h2 : (0 : FieldLeanRat) < natCastF 2 := natCastF_pos (Nat.succ_pos 1)
  have h5 : (0 : FieldLeanRat) < natCastF 5 := natCastF_pos (Nat.succ_pos 4)
  have h15_16 : natCastF (F := FieldLeanRat) (3 * 5) < natCastF (8 * 2) :=
    natCastF_lt_mono (ct_nat_lt_of_sub_eq_succ (k := 0) rfl)
  rw [natCastF_mul, natCastF_mul] at h15_16
  have hm1 := ct_mul_lt_mul_of_pos_right h15_16 (inv_pos h5)
  rw [mul_assoc (natCastF 3), mul_inv_cancel (ne_of_gt h5), mul_one,
      mul_comm (natCastF 8) (natCastF 2), mul_assoc (natCastF 2), ← div_eq_mul_inv] at hm1
  have hm2 := ct_mul_lt_mul_of_pos_left hm1 (inv_pos h2)
  rw [mul_comm (inv (natCastF 2)) (natCastF 3), ← div_eq_mul_inv,
      ← mul_assoc (inv (natCastF 2)), inv_mul_cancel (ne_of_gt h2), one_mul] at hm2
  exact hm2

theorem cosTaylor_three_halves_5_pos : (0 : FieldLeanRat) < cosTaylor halfPiLo0 5 :=
  cosTaylor5_pos_of_nat_cert (Nat.succ_pos 1) (k := 262850750) rfl

theorem cosTaylor_eight_fifths_4_neg : cosTaylor halfPiHi0 4 < 0 :=
  cosTaylor4_neg_of_nat_cert (Nat.succ_pos 4) (k := 459424383) rfl

theorem cosTaylor_piHalfLo_5_pos : (0 : FieldLeanRat) < cosTaylor piHalfLo 5 :=
  cosTaylor5_pos_of_nat_cert (Nat.succ_pos 99) (k := 288803403364712359501750) rfl

theorem cosTaylor_piHalfHi_4_neg : cosTaylor piHalfHi 4 < 0 :=
  cosTaylor4_neg_of_nat_cert (Nat.succ_pos 39) (k := 1104067188858878) rfl

/-- Computable decidable bisection step on `[lo, hi] ⊆ [3/2, 8/5]` testing `0 ≤ cosTaylor mid (2*n + 6)`. -/
def trigBisectStep (n : Nat) (p : FieldLeanRat × FieldLeanRat) : FieldLeanRat × FieldLeanRat :=
  let mid := (p.1 + p.2) / 2
  match decLeRat 0 (cosTaylor mid (2 * n + 6)) with
  | isTrue _ => (mid, p.2)
  | isFalse _ => (p.1, mid)

/-- Computable rational bisection sequence narrowing onto `π/2 ∈ [3/2, 8/5]`. -/
def bisectState : Nat → FieldLeanRat × FieldLeanRat
  | 0 => (halfPiLo0, halfPiHi0)
  | n + 1 => trigBisectStep n (bisectState n)

/-- Constructive `π/2` sequence (`FieldLeanRat`). -/
def halfPiSeq (n : Nat) : FieldLeanRat := (bisectState n).1

/-- Constructive `π` sequence (`π = 2 · π/2`). -/
def piSeq (n : Nat) : FieldLeanRat := 2 * halfPiSeq n

private theorem bisectState_width (n : Nat) :
    (bisectState n).2 - (bisectState n).1 = (halfPiHi0 - halfPiLo0) / trigPowF (2 : FieldLeanRat) n := by
  induction n with
  | zero =>
    change halfPiHi0 - halfPiLo0 = (halfPiHi0 - halfPiLo0) / 1
    exact (ct_div_one _).symm
  | succ k ih =>
    change (trigBisectStep k (bisectState k)).2 - (trigBisectStep k (bisectState k)).1 = _
    unfold trigBisectStep
    have hstep_eq : ∀ a b : FieldLeanRat, b - (a + b) / 2 = (b - a) / 2 ∧ (a + b) / 2 - a = (b - a) / 2 := by
      intro a b
      constructor
      · rw [div_eq_mul_inv (a + b), div_eq_mul_inv (b - a), sub_eq_add_neg b, sub_eq_add_neg b,
            ← neg_mul, neg_add, add_mul, add_mul]
        have hb : b = b * (2 * inv 2) := by rw [mul_inv_cancel two_ne_zero, mul_one]
        have h2b : b * 2 = b + b := by change b * ((1 : FieldLeanRat) + 1) = b + b; rw [mul_add, mul_one]
        rw [neg_mul a, neg_mul b]
        calc b + (-(a * inv 2) + -(b * inv 2))
            = (b * (2 * inv 2)) + (-(a * inv 2) + -(b * inv 2)) := by rw [← hb]
          _ = ((b + b) * inv 2) + (-(b * inv 2) + -(a * inv 2)) := by
              rw [← mul_assoc, h2b, add_comm (-(a * inv 2))]
          _ = (b * inv 2 + b * inv 2) + (-(b * inv 2) + -(a * inv 2)) := by rw [add_mul]
          _ = (b * inv 2 + -(b * inv 2)) + (b * inv 2 + -(a * inv 2)) := by
              rw [add_add_add_comm, add_comm (b * inv 2) (-(b * inv 2))]
          _ = b * inv 2 + -(a * inv 2) := by rw [add_neg_cancel, zero_add]
      · rw [div_eq_mul_inv (a + b), div_eq_mul_inv (b - a), sub_eq_add_neg ((a + b) * inv 2),
            sub_eq_add_neg b, add_mul, add_mul]
        have ha : a = a * (2 * inv 2) := by rw [mul_inv_cancel two_ne_zero, mul_one]
        have h2a : a * 2 = a + a := by change a * ((1 : FieldLeanRat) + 1) = a + a; rw [mul_add, mul_one]
        calc a * inv 2 + b * inv 2 + -a
            = a * inv 2 + b * inv 2 + -(a * (2 * inv 2)) := by rw [← ha]
          _ = a * inv 2 + b * inv 2 + -(a * inv 2 + a * inv 2) := by rw [← mul_assoc, h2a, add_mul]
          _ = (a * inv 2 + -(a * inv 2)) + (b * inv 2 + -(a * inv 2)) := by
              rw [neg_add, add_add_add_comm]
          _ = b * inv 2 + (-a) * inv 2 := by rw [add_neg_cancel, zero_add, neg_mul]
    have hdiv_pow : ((halfPiHi0 - halfPiLo0) / trigPowF (2 : FieldLeanRat) k) / 2 =
        (halfPiHi0 - halfPiLo0) / trigPowF (2 : FieldLeanRat) (k + 1) := by
      change ((halfPiHi0 - halfPiLo0) * inv (trigPowF 2 k)) * inv 2 =
             (halfPiHi0 - halfPiLo0) * inv (trigPowF 2 k * 2)
      rw [mul_assoc, ct_inv_mul_eq_mul_inv (ne_of_gt (powF_pos two_pos k)) two_ne_zero]
    dsimp only
    cases decLeRat 0 (cosTaylor (((bisectState k).1 + (bisectState k).2) / 2) (2 * k + 6)) with
    | isTrue _ => dsimp only; rw [(hstep_eq _ _).1, ih, hdiv_pow]
    | isFalse _ => dsimp only; rw [(hstep_eq _ _).2, ih, hdiv_pow]

private theorem bisectState_nested (n : Nat) :
    halfPiLo0 ≤ (bisectState n).1 ∧
    (bisectState n).1 ≤ (bisectState (n + 1)).1 ∧
    (bisectState (n + 1)).1 ≤ (bisectState (n + 1)).2 ∧
    (bisectState (n + 1)).2 ≤ (bisectState n).2 ∧
    (bisectState n).2 ≤ halfPiHi0 := by
  have hle_step : ∀ k : Nat, (bisectState k).1 ≤ (bisectState k).2 := fun k => by
    have hw := bisectState_width k
    have hnn : (0 : FieldLeanRat) ≤ (halfPiHi0 - halfPiLo0) / trigPowF 2 k := by
      refine div_nonneg_ct ?_ (powF_pos two_pos k)
      have h := ct_add_le_add_right (le_of_lt halfPiLo0_lt_halfPiHi0) (-halfPiLo0)
      rw [add_neg_cancel, ← sub_eq_add_neg] at h; exact h
    rw [← hw] at hnn
    have h := ct_add_le_add_right hnn (bisectState k).1
    rw [zero_add, sub_add_cancel] at h; exact h
  have hmono : ∀ k : Nat,
      (bisectState k).1 ≤ (bisectState (k + 1)).1 ∧
      (bisectState (k + 1)).2 ≤ (bisectState k).2 := fun k => by
    change (bisectState k).1 ≤ (trigBisectStep k (bisectState k)).1 ∧
           (trigBisectStep k (bisectState k)).2 ≤ (bisectState k).2
    unfold trigBisectStep
    have hab := hle_step k
    have hlo_mid : (bisectState k).1 ≤ ((bisectState k).1 + (bisectState k).2) / 2 := by
      have h1 := ct_add_le_add_left hab (bisectState k).1
      have h2 := ct_mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos (two_pos (F := FieldLeanRat))))
      rw [← div_eq_mul_inv] at h2
      have h2a : ((bisectState k).1 + (bisectState k).1) / 2 = (bisectState k).1 := by
        rw [div_eq_mul_inv]
        have ht : (bisectState k).1 + (bisectState k).1 = (bisectState k).1 * 2 := by
          change _ = _ * ((1 : FieldLeanRat) + 1); rw [mul_add, mul_one]
        rw [ht, mul_assoc, mul_inv_cancel two_ne_zero, mul_one]
      rw [h2a] at h2; exact h2
    have hmid_hi : ((bisectState k).1 + (bisectState k).2) / 2 ≤ (bisectState k).2 := by
      have h1 := ct_add_le_add_right hab (bisectState k).2
      have h2 := ct_mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos (two_pos (F := FieldLeanRat))))
      rw [← div_eq_mul_inv] at h2
      have h2b : ((bisectState k).2 + (bisectState k).2) * inv 2 = (bisectState k).2 := by
        have ht : (bisectState k).2 + (bisectState k).2 = (bisectState k).2 * 2 := by
          change _ = _ * ((1 : FieldLeanRat) + 1); rw [mul_add, mul_one]
        rw [ht, mul_assoc, mul_inv_cancel two_ne_zero, mul_one]
      rw [h2b] at h2; exact h2
    dsimp only
    cases decLeRat 0 (cosTaylor (((bisectState k).1 + (bisectState k).2) / 2) (2 * k + 6)) with
    | isTrue _ => exact ⟨hlo_mid, le_refl _⟩
    | isFalse _ => exact ⟨le_refl _, hmid_hi⟩
  have hlo : ∀ k : Nat, halfPiLo0 ≤ (bisectState k).1 := fun k => by
    induction k with
    | zero => exact le_refl _
    | succ k' ih => exact ct_le_trans ih (hmono k').1
  have hhi : ∀ k : Nat, (bisectState k).2 ≤ halfPiHi0 := fun k => by
    induction k with
    | zero => exact le_refl _
    | succ k' ih => exact ct_le_trans (hmono k').2 ih
  exact ⟨hlo n, (hmono n).1, hle_step (n + 1), (hmono n).2, hhi n⟩

private theorem halfPiSeq_mono {m n : Nat} (hmn : m ≤ n) :
    halfPiSeq m ≤ halfPiSeq n := by
  induction hmn with
  | refl => exact le_refl _
  | step _ ih => exact ct_le_trans ih (bisectState_nested _).2.1

private theorem bisectState_hi_anti {m n : Nat} (hmn : m ≤ n) :
    (bisectState n).2 ≤ (bisectState m).2 := by
  induction hmn with
  | refl => exact le_refl _
  | step _ ih => exact ct_le_trans (bisectState_nested _).2.2.2.1 ih

theorem halfPiSeq_in_interval (n : Nat) :
    halfPiLo0 ≤ halfPiSeq n ∧ halfPiSeq n ≤ halfPiHi0 :=
  ⟨(bisectState_nested n).1,
   ct_le_trans (bisectState_nested n).2.1
     (ct_le_trans (bisectState_nested n).2.2.1
       (ct_le_trans (bisectState_nested n).2.2.2.1 (bisectState_nested n).2.2.2.2))⟩

theorem halfPiSeq_cauchy : IsCauchyF halfPiSeq := by
  intro ε hε
  have hw0 : (0 : FieldLeanRat) < halfPiHi0 - halfPiLo0 := by
    have h := ct_add_lt_add_right halfPiLo0_lt_halfPiHi0 (-halfPiLo0)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h; exact h
  match ct_arch_inv isArchimedean_FieldLeanRat (div_pos hε hw0) with
  | ⟨K, hK⟩ =>
    refine ⟨K, fun m n hm hn => ?_⟩
    have hbound : ∀ a b : Nat, K ≤ a → a ≤ b → halfPiSeq b - halfPiSeq a < ε := by
      intro a b ha hab
      have hhi : halfPiSeq b ≤ (bisectState a).2 :=
        ct_le_trans (ct_le_trans (bisectState_nested b).2.1
          (ct_le_trans (bisectState_nested b).2.2.1 (bisectState_nested b).2.2.2.1))
          (bisectState_hi_anti hab)
      have hdiff1 : halfPiSeq b - halfPiSeq a ≤ (bisectState a).2 - (bisectState a).1 := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact ct_add_le_add_right hhi (-halfPiSeq a)
      rw [bisectState_width a] at hdiff1
      have hpow_ge : natCastF (F := FieldLeanRat) (K + 1) ≤ trigPowF (2 : FieldLeanRat) a :=
        ct_le_trans (natCastF_le_mono (Nat.succ_le_succ ha)) (powF_two_ge_succ a)
      have hinv_le : (1 : FieldLeanRat) / trigPowF 2 a ≤ 1 / natCastF (K + 1) :=
        ct_div_le_div_of_pos_left (le_of_lt OrderedField.zero_lt_one)
          (natCastF_pos (Nat.succ_pos K)) hpow_ge
      have hdiff2 : (halfPiHi0 - halfPiLo0) / trigPowF (2 : FieldLeanRat) a ≤
          (halfPiHi0 - halfPiLo0) * (1 / natCastF (K + 1)) := by
        rw [div_eq_mul_inv (halfPiHi0 - halfPiLo0), ← one_mul (inv (trigPowF 2 a)),
            ← div_eq_mul_inv 1]
        exact ct_mul_le_mul_of_nonneg_left hinv_le (le_of_lt hw0)
      have hlt : (halfPiHi0 - halfPiLo0) * (1 / natCastF (K + 1)) < ε := by
        have h := ct_mul_lt_mul_of_pos_left hK hw0
        rw [mul_comm (halfPiHi0 - halfPiLo0) (ε / _), div_mul_cancel _ (ne_of_gt hw0)] at h
        exact h
      exact ct_lt_of_le_of_lt (ct_le_trans hdiff1 hdiff2) hlt
    cases Nat.le_total m n with
    | inl hmn =>
      have hlt := hbound m n hm hmn
      have hnn : (0 : FieldLeanRat) ≤ halfPiSeq n - halfPiSeq m := by
        have h := ct_add_le_add_right (halfPiSeq_mono hmn) (-halfPiSeq m)
        rw [add_neg_cancel, ← sub_eq_add_neg] at h; exact h
      rw [← neg_sub (halfPiSeq n) (halfPiSeq m)]
      exact ⟨ct_neg_lt_neg hlt, ct_lt_of_le_of_lt (ct_neg_nonpos_of_nonneg hnn) hε⟩
    | inr hnm =>
      have hlt := hbound n m hn hnm
      have hnn : (0 : FieldLeanRat) ≤ halfPiSeq m - halfPiSeq n := by
        have h := ct_add_le_add_right (halfPiSeq_mono hnm) (-halfPiSeq n)
        rw [add_neg_cancel, ← sub_eq_add_neg] at h; exact h
      exact ⟨ct_lt_of_lt_of_le (ct_neg_lt_zero_of_pos hε) hnn, hlt⟩

theorem piSeq_cauchy : IsCauchyF piSeq := by
  intro ε hε
  match halfPiSeq_cauchy (ε / 2) (div_pos hε two_pos) with
  | ⟨N, hN⟩ =>
    refine ⟨N, fun m n hm hn => ?_⟩
    have h := hN m n hm hn
    have hrew : piSeq m - piSeq n = 2 * (halfPiSeq m - halfPiSeq n) := by
      change 2 * halfPiSeq m - 2 * halfPiSeq n = 2 * (halfPiSeq m - halfPiSeq n)
      exact (mul_sub 2 (halfPiSeq m) (halfPiSeq n)).symm
    rw [hrew]
    have h2e : 2 * (ε / 2) = ε := by
      rw [mul_comm, div_mul_cancel _ two_ne_zero]
    constructor
    · have h1 := ct_mul_lt_mul_of_pos_left h.1 (two_pos (F := FieldLeanRat))
      rw [mul_neg, h2e] at h1; exact h1
    · have h2 := ct_mul_lt_mul_of_pos_left h.2 (two_pos (F := FieldLeanRat))
      rw [h2e] at h2; exact h2

theorem bisectState_hi_neg (n : Nat) :
    cosTaylor (bisectState n).2 (2 * n + 4) < 0 := by
  induction n with
  | zero => exact cosTaylor_eight_fifths_4_neg
  | succ k ih =>
    change cosTaylor (trigBisectStep k (bisectState k)).2 (2 * (k + 1) + 4) < 0
    unfold trigBisectStep
    have hhi_in : (0 : FieldLeanRat) ≤ (bisectState k).2 ∧ (bisectState k).2 ≤ 2 :=
      ⟨ct_le_trans halfPiLo0_nonneg
         (ct_le_trans (bisectState_nested k).1
           (ct_le_trans (bisectState_nested k).2.1
             (ct_le_trans (bisectState_nested k).2.2.1 (bisectState_nested k).2.2.2.1))),
       ct_le_trans (bisectState_nested k).2.2.2.2 halfPiHi0_le_two⟩
    dsimp only
    cases decLeRat 0 (cosTaylor (((bisectState k).1 + (bisectState k).2) / 2) (2 * k + 6)) with
    | isTrue _ =>
      dsimp only
      have hstep : cosTaylor (bisectState k).2 (2 * (k + 1) + 4) ≤ cosTaylor (bisectState k).2 (2 * k + 4) := by
        have hidx1 : 2 * k + 4 = 2 * (k + 2) := by rw [Nat.mul_add]
        have hidx2 : 2 * (k + 2) ≤ 2 * (k + 1) + 4 := by
          rw [Nat.mul_add, Nat.mul_succ]; exact Nat.le_add_right _ 2
        rw [hidx1]
        exact cosTaylor_le_even_of_ge hhi_in.1 hhi_in.2 (Nat.le_add_left 1 (k + 1)) hidx2
      exact ct_lt_of_le_of_lt hstep ih
    | isFalse hnot =>
      dsimp only
      have hneg : cosTaylor (((bisectState k).1 + (bisectState k).2) / 2) (2 * k + 6) < 0 := by
        cases OrderedField.lt_trichotomy
          (cosTaylor (((bisectState k).1 + (bisectState k).2) / 2) (2 * k + 6)) 0 with
        | inl h => exact h
        | inr h =>
          cases h with
          | inl heq => exact False.elim (hnot (Or.inr heq.symm))
          | inr hpos => exact False.elim (hnot (Or.inl hpos))
      rw [show 2 * (k + 1) + 4 = 2 * k + 6 by rw [Nat.mul_succ]]
      exact hneg

/-- Certified rational enclosure of `π/2 ∈ [157/100, 63/40]` and `π ∈ [314/100, 315/100]`:
    `0 < cosTaylor (157/100) 5`, `cosTaylor (63/40) 4 < 0`, `314/100 = 2 * (157/100)`, `315/100 = 2 * (63/40)`. -/
theorem pi_enclosure_endpoints :
    (0 : FieldLeanRat) < cosTaylor piHalfLo 5 ∧
    cosTaylor piHalfHi 4 < 0 ∧
    natFrac (F := FieldLeanRat) 314 100 = 2 * piHalfLo ∧
    natFrac (F := FieldLeanRat) 315 100 = 2 * piHalfHi := by
  have h2 : natCastF (F := FieldLeanRat) 2 = 2 := by
    rw [natCastF_succ, natCastF_succ, natCastF_zero, zero_add]; rfl
  refine ⟨cosTaylor_piHalfLo_5_pos, cosTaylor_piHalfHi_4_neg, ?_, ?_⟩
  · unfold piHalfLo natFrac
    rw [ct_mul_div_assoc, ← h2, ← natCastF_mul 2 157]
  · unfold piHalfHi natFrac
    have h40 : natCastF (F := FieldLeanRat) 40 ≠ 0 := ne_of_gt (natCastF_pos (Nat.succ_pos 39))
    have h100 : natCastF (F := FieldLeanRat) 100 ≠ 0 := ne_of_gt (natCastF_pos (Nat.succ_pos 99))
    rw [ct_mul_div_assoc, ← h2, ← natCastF_mul 2 63]
    apply eq_of_mul_right_cancel h100
    rw [div_mul_cancel _ h100]
    apply eq_of_mul_right_cancel h40
    rw [mul_assoc (natCastF (2 * 63) / natCastF 40), mul_comm (natCastF 100) (natCastF 40),
        ← mul_assoc (natCastF (2 * 63) / natCastF 40), div_mul_cancel _ h40,
        ← natCastF_mul, ← natCastF_mul]

/-- Eventual `[-2, 2]` bound on `sinTaylor q` and `cosTaylor q` for any `q : FieldLeanRat`. -/
theorem sin_cos_eventually_bounded_two (q : FieldLeanRat) :
    (∃ N0, ∀ M, N0 ≤ M → -(2 : FieldLeanRat) ≤ sinTaylor q M ∧ sinTaylor q M ≤ 2) ∧
    (∃ N0, ∀ M, N0 ≤ M → -(2 : FieldLeanRat) ≤ cosTaylor q M ∧ cosTaylor q M ≤ 2) := by
  have h_abs_of_sq_lt_two : ∀ x : FieldLeanRat, sq x < 1 + 1 → -(2 : FieldLeanRat) ≤ x ∧ x ≤ 2 := by
    intro x hsq_lt
    have h2_eq : (1 : FieldLeanRat) + 1 = 2 := rfl
    rw [h2_eq] at hsq_lt
    have h24 : (2 : FieldLeanRat) < 4 := by
      have := OrderedField.add_lt_add_left (two_pos (F := FieldLeanRat)) (2 : FieldLeanRat)
      rw [add_zero] at this; exact this
    constructor
    · cases OrderedField.lt_trichotomy x (-2) with
      | inl hlt =>
        have hpos : (2 : FieldLeanRat) < -x := by
          have := ct_neg_lt_neg hlt; rw [neg_neg] at this; exact this
        have h4 : (4 : FieldLeanRat) < sq x := by
          change (2 : FieldLeanRat) * 2 < x * x
          rw [(neg_mul_neg x x).symm]
          exact OrderedField.lt_trans
            (ct_mul_lt_mul_of_pos_left hpos two_pos)
            (ct_mul_lt_mul_of_pos_right hpos (OrderedField.lt_trans two_pos hpos))
        exact False.elim (OrderedField.lt_irrefl _ (OrderedField.lt_trans h24 (OrderedField.lt_trans h4 hsq_lt)))
      | inr h =>
        cases h with
        | inl heq => rw [heq]; exact le_refl _
        | inr hgt => exact le_of_lt hgt
    · cases OrderedField.lt_trichotomy x 2 with
      | inl hlt => exact le_of_lt hlt
      | inr h =>
        cases h with
        | inl heq => rw [heq]; exact le_refl _
        | inr hgt =>
          have h4 : (4 : FieldLeanRat) < sq x := by
            change (2 : FieldLeanRat) * 2 < x * x
            exact OrderedField.lt_trans
              (ct_mul_lt_mul_of_pos_left hgt two_pos)
              (ct_mul_lt_mul_of_pos_right hgt (OrderedField.lt_trans two_pos hgt))
          exact False.elim (OrderedField.lt_irrefl _ (OrderedField.lt_trans h24 (OrderedField.lt_trans h4 hsq_lt)))
  match sin_cos_sq_le_one_plus_eps isArchimedean_FieldLeanRat q (OrderedField.zero_lt_one (F := FieldLeanRat)) with
  | ⟨N1, hN1⟩ =>
    exact ⟨⟨N1, fun M hM => h_abs_of_sq_lt_two _ (hN1 M hM).1⟩,
           ⟨N1, fun M hM => h_abs_of_sq_lt_two _ (hN1 M hM).2⟩⟩

/-- **Bottom-Up Derivation of `cos(π) → -1`** (`h_cos_pi` derived from `sin(π/2) → 1` & double-angle!). -/
theorem cos_pi_tendsto_neg_one {hp : FieldLeanRat}
    (hsin : TendstoZeroF (fun M => sinTaylor hp M - 1)) :
    TendstoZeroF (fun M => cosTaylor (2 * hp) M + 1) := by
  have hdbl := cos_two_mul_tendstoZero isArchimedean_FieldLeanRat hp
  have hpos3 : (0 : FieldLeanRat) < 3 :=
    add_pos (two_pos (F := FieldLeanRat)) (OrderedField.zero_lt_one (F := FieldLeanRat))
  have hb_s1 : ∃ N0, ∀ M, N0 ≤ M → -(3 : FieldLeanRat) ≤ sinTaylor hp M + 1 ∧ sinTaylor hp M + 1 ≤ 3 := by
    match (sin_cos_eventually_bounded_two hp).1 with
    | ⟨N0, hN0⟩ =>
      refine ⟨N0, fun M hM => ?_⟩
      have hs_b := hN0 M hM
      constructor
      · have h := ct_add_le_add_right hs_b.1 1
        have h_low : -(3 : FieldLeanRat) ≤ -(2 : FieldLeanRat) + 1 := by
          have h23 : (2 : FieldLeanRat) < 3 := by
            have h0 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := FieldLeanRat)) (2 : FieldLeanRat)
            change (2 : FieldLeanRat) + 0 < 2 + 1 at h0; rw [add_zero] at h0; exact h0
          have hm32 : -(3 : FieldLeanRat) ≤ -2 := le_of_lt (ct_neg_lt_neg h23)
          have hm21 : -(2 : FieldLeanRat) ≤ -(2 : FieldLeanRat) + 1 := by
            have h01 := ct_add_le_add_left (le_of_lt (OrderedField.zero_lt_one (F := FieldLeanRat))) (-2)
            change -(2 : FieldLeanRat) + 0 ≤ -2 + 1 at h01; rw [add_zero] at h01; exact h01
          exact ct_le_trans hm32 hm21
        exact ct_le_trans h_low h
      · exact ct_add_le_add_right hs_b.2 1
  have hsq_prod := ct_tendstoZero_mul_bounded hpos3 hsin hb_s1
  have hsq : TendstoZeroF (fun M => sq (sinTaylor hp M) - 1) := by
    refine ct_tendstoZero_congr (fun M => ?_) hsq_prod
    dsimp only
    symm
    change sinTaylor hp M * sinTaylor hp M - 1 = (sinTaylor hp M - 1) * (sinTaylor hp M + 1)
    rw [mul_add, sub_mul, sub_mul, one_mul, mul_one, one_mul,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc (sinTaylor hp M * sinTaylor hp M) (-(sinTaylor hp M)),
        add_comm (-(sinTaylor hp M)) (sinTaylor hp M + -1),
        add_assoc (sinTaylor hp M) (-1),
        add_comm (-1 : FieldLeanRat) (-(sinTaylor hp M)),
        ← add_assoc (sinTaylor hp M),
        add_neg_cancel, zero_add]
  have hsum := ct_tendstoZero_sub hdbl (ct_tendstoZero_const_mul 2 hsq)
  refine ct_tendstoZero_congr (fun M => ?_) hsum
  dsimp only
  let C := cosTaylor (2 * hp) M
  let S := 2 * sq (sinTaylor hp M)
  have h2S : 2 * (sq (sinTaylor hp M) - 1) = S - 2 := by
    dsimp [S]; rw [mul_sub, mul_one]
  rw [h2S]
  calc (C - (1 - S)) - (S - 2)
      = C + ((-1 + S) + (-S + 2)) := by
          rw [sub_eq_add_neg C, sub_eq_add_neg 1 S, neg_add, neg_neg,
              sub_eq_add_neg _ (S - 2), sub_eq_add_neg S 2, neg_add, neg_neg,
              add_assoc C]
    _ = C + ((-1 + 2) + (S + -S)) := by
          have hmid : ((-1 : FieldLeanRat) + S) + (-S + 2) = (-1 + 2) + (S + -S) := by
            rw [add_comm (-S) 2, add_add_add_comm (-1) S 2 (-S)]
          rw [hmid]
    _ = C + 1 := by
          rw [add_neg_cancel, add_zero]
          have h2m1 : (-1 : FieldLeanRat) + 2 = 1 := by
            change (-1 : FieldLeanRat) + (1 + 1) = 1
            rw [← add_assoc, neg_add_cancel, zero_add]
          rw [h2m1]

/-- **Bottom-Up Derivation of `sin(π) → 0`** from `cos(π/2) → 0` and `sin(2x) - 2 sin(x) cos(x) → 0`. -/
theorem sin_pi_tendsto_zero {hp : FieldLeanRat}
    (hcos : TendstoZeroF (fun M => cosTaylor hp M)) :
    TendstoZeroF (fun M => sinTaylor (2 * hp) M) := by
  have hdbl := sin_two_mul_tendstoZero isArchimedean_FieldLeanRat hp
  have hprod := ct_tendstoZero_const_mul 2
    (ct_tendstoZero_mul_bounded (two_pos (F := FieldLeanRat)) hcos (sin_cos_eventually_bounded_two hp).1)
  refine ct_tendstoZero_congr (fun M => ?_) (ct_tendstoZero_add hdbl hprod)
  dsimp only
  symm
  rw [mul_comm (cosTaylor hp M) (sinTaylor hp M), sub_add_cancel]

/-- **Bottom-Up Derivation of Half-Period Sine Inversion `sin(φ + π) + sin(φ) → 0`** (`h_sin_shift`!). -/
theorem sin_shift_pi_tendsto_zero {p : FieldLeanRat} (φ : FieldLeanRat)
    (hcos_pi : TendstoZeroF (fun M => cosTaylor p M + 1))
    (hsin_pi : TendstoZeroF (fun M => sinTaylor p M)) :
    TendstoZeroF (fun M => sinTaylor (φ + p) M + sinTaylor φ M) := by
  have hadd := sin_add_tendstoZero isArchimedean_FieldLeanRat φ p
  have ht1 := ct_tendstoZero_mul_bounded (two_pos (F := FieldLeanRat)) hcos_pi
    (sin_cos_eventually_bounded_two φ).1
  have ht2 := ct_tendstoZero_mul_bounded (two_pos (F := FieldLeanRat)) hsin_pi
    (sin_cos_eventually_bounded_two φ).2
  refine ct_tendstoZero_congr (fun M => ?_) (ct_tendstoZero_add (ct_tendstoZero_add hadd ht1) ht2)
  dsimp only
  let sφ := sinTaylor φ M; let cφ := cosTaylor φ M
  let sp := sinTaylor p M; let cp := cosTaylor p M
  calc ((sinTaylor (φ + p) M - (sφ * cp + cφ * sp)) + (cp + 1) * sφ) + sp * cφ
      = sinTaylor (φ + p) M + ((-(sφ * cp) + -(cφ * sp)) + ((sφ * cp + sφ) + cφ * sp)) := by
          rw [add_mul cp 1 sφ, one_mul, mul_comm cp sφ, mul_comm sp cφ,
              sub_eq_add_neg (sinTaylor (φ + p) M), neg_add,
              add_assoc (sinTaylor (φ + p) M), add_assoc (sinTaylor (φ + p) M),
              add_assoc (-(sφ * cp) + -(cφ * sp))]
    _ = sinTaylor (φ + p) M + sφ := by
          have hcancel : (-(sφ * cp) + -(cφ * sp)) + ((sφ * cp + sφ) + cφ * sp) = sφ := by
            calc (-(sφ * cp) + -(cφ * sp)) + ((sφ * cp + sφ) + cφ * sp)
                = (-(sφ * cp) + (sφ * cp + sφ)) + (-(cφ * sp) + cφ * sp) :=
                    add_add_add_comm _ _ _ _
              _ = sφ := by
                    rw [neg_add_cancel, add_zero, ← add_assoc (-(sφ * cp)), neg_add_cancel, zero_add]
          rw [hcancel]

/-- **Bottom-Up Derivation of Half-Period Cosine Inversion `cos(φ + π) + cos(φ) → 0`**. -/
theorem cos_shift_pi_tendsto_zero {p : FieldLeanRat} (φ : FieldLeanRat)
    (hcos_pi : TendstoZeroF (fun M => cosTaylor p M + 1))
    (hsin_pi : TendstoZeroF (fun M => sinTaylor p M)) :
    TendstoZeroF (fun M => cosTaylor (φ + p) M + cosTaylor φ M) := by
  have hadd := cos_add_tendstoZero isArchimedean_FieldLeanRat φ p
  have ht1 := ct_tendstoZero_mul_bounded (two_pos (F := FieldLeanRat)) hcos_pi
    (sin_cos_eventually_bounded_two φ).2
  have ht2 := ct_tendstoZero_mul_bounded (two_pos (F := FieldLeanRat)) hsin_pi
    (sin_cos_eventually_bounded_two φ).1
  refine ct_tendstoZero_congr (fun M => ?_) (ct_tendstoZero_sub (ct_tendstoZero_add hadd ht1) ht2)
  dsimp only
  let sφ := sinTaylor φ M; let cφ := cosTaylor φ M
  let sp := sinTaylor p M; let cp := cosTaylor p M
  calc ((cosTaylor (φ + p) M - (cφ * cp - sφ * sp)) + (cp + 1) * cφ) - sp * sφ
      = cosTaylor (φ + p) M + ((-(cφ * cp) + sφ * sp) + ((cφ * cp + cφ) + -(sφ * sp))) := by
          rw [add_mul cp 1 cφ, one_mul, mul_comm cp cφ, mul_comm sp sφ,
              sub_eq_add_neg (cosTaylor (φ + p) M), sub_eq_add_neg (cφ * cp) (sφ * sp),
              neg_add, neg_neg, sub_eq_add_neg _ (sφ * sp),
              add_assoc (cosTaylor (φ + p) M), add_assoc (cosTaylor (φ + p) M),
              add_assoc (-(cφ * cp) + sφ * sp)]
    _ = cosTaylor (φ + p) M + cφ := by
          have hcancel : (-(cφ * cp) + sφ * sp) + ((cφ * cp + cφ) + -(sφ * sp)) = cφ := by
            calc (-(cφ * cp) + sφ * sp) + ((cφ * cp + cφ) + -(sφ * sp))
                = (-(cφ * cp) + (cφ * cp + cφ)) + (sφ * sp + -(sφ * sp)) :=
                    add_add_add_comm _ _ _ _
              _ = cφ := by
                    rw [add_neg_cancel, add_zero, ← add_assoc (-(cφ * cp)), neg_add_cancel, zero_add]
          rw [hcancel]

/-- **Bottom-Up Derivation of `2π`-Periodicity of Cosine**: `cos(φ + 2π) - cos(φ) → 0`. -/
theorem cos_add_two_pi_tendsto_zero {p : FieldLeanRat} (φ : FieldLeanRat)
    (hcos_pi : TendstoZeroF (fun M => cosTaylor p M + 1))
    (hsin_pi : TendstoZeroF (fun M => sinTaylor p M)) :
    TendstoZeroF (fun M => cosTaylor (φ + 2 * p) M - cosTaylor φ M) := by
  have h1 := cos_shift_pi_tendsto_zero (φ + p) hcos_pi hsin_pi
  have h2 := cos_shift_pi_tendsto_zero φ hcos_pi hsin_pi
  refine ct_tendstoZero_congr (fun M => ?_) (ct_tendstoZero_sub h1 h2)
  dsimp only
  have h2p : φ + 2 * p = (φ + p) + p := by
    have hp2 : (2 : FieldLeanRat) * p = p + p := by
      change ((1 : FieldLeanRat) + 1) * p = p + p; rw [add_mul, one_mul]
    rw [hp2, add_assoc]
  rw [h2p]
  let A := cosTaylor ((φ + p) + p) M
  let B := cosTaylor (φ + p) M
  let C := cosTaylor φ M
  calc (A + B) - (B + C)
      = (A + -C) + (B + -B) := by
          rw [sub_eq_add_neg (A + B), neg_add, add_comm (-B) (-C), add_add_add_comm A B (-C) (-B)]
    _ = A - C := by rw [add_neg_cancel, add_zero, ← sub_eq_add_neg]

/-- **Bottom-Up Derivation of `2π`-Periodicity of Sine**: `sin(φ + 2π) - sin(φ) → 0`. -/
theorem sin_add_two_pi_tendsto_zero {p : FieldLeanRat} (φ : FieldLeanRat)
    (hcos_pi : TendstoZeroF (fun M => cosTaylor p M + 1))
    (hsin_pi : TendstoZeroF (fun M => sinTaylor p M)) :
    TendstoZeroF (fun M => sinTaylor (φ + 2 * p) M - sinTaylor φ M) := by
  have h1 := sin_shift_pi_tendsto_zero (φ + p) hcos_pi hsin_pi
  have h2 := sin_shift_pi_tendsto_zero φ hcos_pi hsin_pi
  refine ct_tendstoZero_congr (fun M => ?_) (ct_tendstoZero_sub h1 h2)
  dsimp only
  have h2p : φ + 2 * p = (φ + p) + p := by
    have hp2 : (2 : FieldLeanRat) * p = p + p := by
      change ((1 : FieldLeanRat) + 1) * p = p + p; rw [add_mul, one_mul]
    rw [hp2, add_assoc]
  rw [h2p]
  let A := sinTaylor ((φ + p) + p) M
  let B := sinTaylor (φ + p) M
  let C := sinTaylor φ M
  calc (A + B) - (B + C)
      = (A + -C) + (B + -B) := by
          rw [sub_eq_add_neg (A + B), neg_add, add_comm (-B) (-C), add_add_add_comm A B (-C) (-B)]
    _ = A - C := by rw [add_neg_cancel, add_zero, ← sub_eq_add_neg]

end ConstructivePi

end AxiomaticCircuits

/-! ## Zero-Axiom Verification Audits -/

#print axioms AxiomaticCircuits.cexpImagTaylor
#print axioms AxiomaticCircuits.cosTaylor
#print axioms AxiomaticCircuits.sinTaylor
#print axioms AxiomaticCircuits.sincTaylor
#print axioms AxiomaticCircuits.cexpImagTaylor_split
#print axioms AxiomaticCircuits.mul_sincTaylor_eq_sinTaylor
#print axioms AxiomaticCircuits.cos_add_tendstoZero
#print axioms AxiomaticCircuits.sin_add_tendstoZero
#print axioms AxiomaticCircuits.cos_sub_tendstoZero
#print axioms AxiomaticCircuits.sin_sub_tendstoZero
#print axioms AxiomaticCircuits.pythagoras_tendstoZero
#print axioms AxiomaticCircuits.cos_two_mul_tendstoZero
#print axioms AxiomaticCircuits.sin_two_mul_tendstoZero
#print axioms AxiomaticCircuits.josephson_cos_diff_secant_tendstoZero
#print axioms AxiomaticCircuits.isArchimedean_FieldLeanRat
#print axioms AxiomaticCircuits.cosTaylor_three_halves_5_pos
#print axioms AxiomaticCircuits.cosTaylor_eight_fifths_4_neg
#print axioms AxiomaticCircuits.cosTaylor_piHalfLo_5_pos
#print axioms AxiomaticCircuits.cosTaylor_piHalfHi_4_neg
#print axioms AxiomaticCircuits.halfPiSeq
#print axioms AxiomaticCircuits.piSeq
#print axioms AxiomaticCircuits.halfPiSeq_cauchy
#print axioms AxiomaticCircuits.piSeq_cauchy
#print axioms AxiomaticCircuits.bisectState_hi_neg
#print axioms AxiomaticCircuits.pi_enclosure_endpoints
#print axioms AxiomaticCircuits.cos_pi_tendsto_neg_one
#print axioms AxiomaticCircuits.sin_pi_tendsto_zero
#print axioms AxiomaticCircuits.sin_shift_pi_tendsto_zero
#print axioms AxiomaticCircuits.cos_shift_pi_tendsto_zero
#print axioms AxiomaticCircuits.cos_add_two_pi_tendsto_zero
#print axioms AxiomaticCircuits.sin_add_two_pi_tendsto_zero
