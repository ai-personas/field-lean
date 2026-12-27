import FieldLean.Core.Functors.CayleyDicksonAndJets
import FieldLean.Algebra.OrderedAndFiniteFields
import FieldLean.Analysis.RationalModel
import FieldLean.Analysis.CauchyReal
import FieldLean.Analysis.ExponentialHyperbolic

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
5. Continuum `CauchyReal` functions and constants (`realHalfPi`, `realPi`,
   `realCos`, `realSin`, `realSinc`, `realSincHalfDiff`), `RealJosephsonTrigLaw`
   (`realJosephsonTrigLaw_witness`), `real_pythagoras`,
   `real_josephson_cos_diff_secant`, `realCos_pi_neg_one`, and `realSin_pi_zero`.
-/

/-! ## Section 1: Generic OrderedField Helpers -/

universe u v

section ZeroAxiomNatHelpers







private theorem ct_nat_add_right_cancel {n m k : Nat} (h : n + m = k + m) : n = k := by
  induction m with
  | zero => exact h
  | succ m' ih =>
    rw [Nat.add_succ, Nat.add_succ] at h
    exact ih (Nat.succ.inj h)





private theorem ct_nat_succ_sub {m n : Nat} (h : n ≤ m) : Nat.succ m - n = Nat.succ (m - n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n' ih =>
    cases m with
    | zero => nomatch h
    | succ m' =>
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)


private theorem ct_nat_le_of_add_le_add_right {a b c : Nat} (h : a + b ≤ c + b) : a ≤ c := by
  rw [Nat.add_comm a b, Nat.add_comm c b] at h
  exact _root_.FieldLean.Core.shared_482_ct_nat_le_of_add_le_add_left h

private theorem ct_nat_le_sub_of_add_le' {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a := by
  have h1 : a ≤ c := Nat.le_trans (Nat.le_add_right a b) h
  have h2 : a + b ≤ a + (c - a) := by rw [_root_.AxiomaticCircuits.z_nat_add_sub_cancel' h1]; exact h
  exact _root_.FieldLean.Core.shared_482_ct_nat_le_of_add_le_add_left h2

private theorem ct_nat_sub_sub_self {n m : Nat} (h : m ≤ n) : n - (n - m) = m := by
  apply ct_nat_add_right_cancel (m := n - m)
  rw [_root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.sub_le n m), Nat.add_comm m (n - m), _root_.AxiomaticCircuits.nat_sub_add_cancel h]



private theorem ct_nat_lt_of_sub_eq_succ {a b k : Nat} (h : b - a = k + 1) : a < b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.noConfusion h)
    | succ b' => exact Nat.succ_pos b'
  | succ a' ih =>
    cases b with
    | zero =>
      rw [_root_.FieldLean.Core.shared_334_uNat_zero_sub (a' + 1)] at h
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

private theorem ct_one_ne_add_two (m : Nat) (h : (1 : Nat) = m + 2) : False :=
  Eq.rec (motive := fun x _ => match x with | 0 => True | 1 => True | _ + 2 => False) trivial h


end ZeroAxiomNatHelpers

section OrderedFieldHelpers

variable {F : Type u} [OrderedField F]

private theorem ct_mul_le_mul_nonneg {a b c d : F} (ha : (0 : F) ≤ a) (hc : (0 : F) ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  _root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hab hc)
    (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hcd (_root_.AxiomaticCircuits.hyst_le_trans ha hab))







private theorem ct_div_lt_of_lt_mul {a b c : F} (hc : (0 : F) < c) (h : a < b * c) :
    a / c < b := by
  have h1 := _root_.AxiomaticCircuits.ord_div_lt_div_right h hc
  rw [mul_div_cancel_right b (ne_of_gt hc)] at h1; exact h1

private theorem ct_div_le_of_le_mul {a b c : F} (hc : (0 : F) < c) (h : a ≤ b * c) :
    a / c ≤ b := by
  have h1 := _root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right h hc
  rw [mul_div_cancel_right b (ne_of_gt hc)] at h1; exact h1

private theorem ct_two_sided_mul_nonneg {x a c : F} (hc : (0 : F) ≤ c)
    (hx : -a ≤ x ∧ x ≤ a) : -(c * a) ≤ c * x ∧ c * x ≤ c * a :=
  ⟨by rw [← mul_neg]; exact _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hx.1 hc,
   _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hx.2 hc⟩

private theorem ct_two_sided_mul_two {x y a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b)
    (hx : -a ≤ x ∧ x ≤ a) (hy : -b ≤ y ∧ y ≤ b) : -(a * b) ≤ x * y ∧ x * y ≤ a * b := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hxneg =>
    have hnx : (0 : F) ≤ -x := le_of_lt (neg_pos_of_neg hxneg)
    have hnx_le : -x ≤ a := by
      have h := _root_.AxiomaticCircuits.hyst_neg_le_neg hx.1; rw [neg_neg] at h; exact h
    have hprod := ct_two_sided_mul_nonneg hnx hy
    have hxb_le : (-x) * b ≤ a * b := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hnx_le hb
    constructor
    · have h := _root_.AxiomaticCircuits.hyst_neg_le_neg (_root_.AxiomaticCircuits.hyst_le_trans hprod.2 hxb_le)
      rw [neg_mul, neg_neg] at h; exact h
    · have h := _root_.AxiomaticCircuits.hyst_neg_le_neg hprod.1
      rw [neg_mul, neg_neg, neg_mul, neg_neg, ← neg_mul] at h
      exact _root_.AxiomaticCircuits.hyst_le_trans h hxb_le
  | inr hxz =>
    cases hxz with
    | inl h0 =>
      rw [h0, zero_mul]
      have hab_nn : (0 : F) ≤ a * b := mul_nonneg ha hb
      exact ⟨by have h := _root_.AxiomaticCircuits.hyst_neg_le_neg hab_nn; rw [neg_zero] at h; exact h, hab_nn⟩
    | inr hxpos =>
      have hprod := ct_two_sided_mul_nonneg (le_of_lt hxpos) hy
      have hxb : x * b ≤ a * b := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hx.2 hb
      exact ⟨_root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.hyst_neg_le_neg hxb) hprod.1, _root_.AxiomaticCircuits.hyst_le_trans hprod.2 hxb⟩


private theorem ct_sq_eq_mul (x : F) : sq x = x * x := rfl


private theorem ct_abs_le_one_of_sq_le_one {x : F} (h : sq x ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · cases OrderedField.lt_trichotomy x (-1) with
    | inl hlt =>
      have hnx : (1 : F) < -x := by
        have h1 := _root_.AxiomaticCircuits.ord_neg_lt_neg hlt; rw [neg_neg] at h1; exact h1
      have hsq : (1 : F) < sq (-x) := by
        rw [ct_sq_eq_mul]
        have h1 : (1 : F) * 1 < (-x) * (-x) :=
          _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (by rw [one_mul, mul_one]; exact hnx)
            (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left (le_of_lt hnx) (le_of_lt (_root_.AxiomaticCircuits.OrderedField.lt_trans OrderedField.zero_lt_one hnx)))
        rw [mul_one] at h1; exact h1
      rw [_root_.AxiomaticCircuits.shared_490_p06_sq_neg] at hsq
      exact False.elim (_root_.AxiomaticCircuits.shared_513_not_lt_of_ge h hsq)
    | inr hge =>
      cases hge with
      | inl heq => rw [heq]; exact le_refl _
      | inr hgt => exact le_of_lt hgt
  · cases OrderedField.lt_trichotomy 1 x with
    | inl hlt =>
      have hsq : (1 : F) < sq x := by
        rw [ct_sq_eq_mul]
        have h1 : (1 : F) * 1 < x * x :=
          _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (by rw [one_mul, mul_one]; exact hlt)
            (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt (_root_.AxiomaticCircuits.OrderedField.lt_trans OrderedField.zero_lt_one hlt)))
        rw [mul_one] at h1; exact h1
      exact False.elim (_root_.AxiomaticCircuits.shared_513_not_lt_of_ge h hsq)
    | inr hle =>
      cases hle with
      | inl heq => rw [heq]; exact le_refl _
      | inr hlt => exact le_of_lt hlt

private theorem ct_abs_le_of_sq_le {x b : F} (hb : (0 : F) < b) (h : sq x ≤ sq b) :
    -b ≤ x ∧ x ≤ b := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have h1 : sq (x / b) ≤ 1 := by
    have heq : sq (x / b) = sq x / sq b := by
      rw [ct_sq_eq_mul, ct_sq_eq_mul, ct_sq_eq_mul, (fun {_dx0} [_dx1 : _] {_dx2} {_dx3} {_dx4} {_dx5} _dx6 _dx7 => @_root_.AxiomaticCircuits.ord_div_eq_div_mul_div _dx0 _dx1 _dx2 _dx3 _dx4 _dx5 _dx6 _dx7) hb_ne hb_ne]
    rw [heq]
    have hsb : (0 : F) < sq b := by rw [ct_sq_eq_mul]; exact OrderedField.mul_pos hb hb
    exact ct_div_le_of_le_mul hsb (by rw [one_mul]; exact h)
  have h2 := ct_abs_le_one_of_sq_le_one h1
  constructor
  · have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right h2.1 (le_of_lt hb)
    rw [div_mul_cancel x hb_ne, neg_mul, one_mul] at hm; exact hm
  · have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right h2.2 (le_of_lt hb)
    rw [div_mul_cancel x hb_ne, one_mul] at hm; exact hm

/-! ## Section 2: Natural Embeddings -/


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
      _root_.AxiomaticCircuits.OrderedField.add_le_add_left (le_of_lt OrderedField.zero_lt_one) (natCastF m')
    rw [add_zero] at h1
    exact _root_.AxiomaticCircuits.hyst_le_trans ih h1

/-- Factorial on `Nat`, canonically unified onto `natFact` (`FieldLean.Core.uFact`). -/
abbrev factNat : Nat → Nat := natFact

def factF (n : Nat) : F := natCastF (factNat n)

theorem factF_zero : (factF 0 : F) = 1 := natCastF_one

theorem factF_succ (n : Nat) : (factF (n + 1) : F) = natCastF (n + 1) * factF n := by
  show (natCastF ((n + 1) * factNat n) : F) = natCastF (n + 1) * natCastF (factNat n)
  exact natCastF_mul (n + 1) (factNat n)

theorem factF_pos (n : Nat) : (0 : F) < factF n :=
  natCastF_pos (natFact_pos n)

theorem factF_ne_zero (n : Nat) : (factF n : F) ≠ 0 :=
  ne_of_gt (factF_pos n)

/-- Binomial coefficient on `Nat`, canonically unified onto `natChoose` (`FieldLean.Core.uChoose`). -/
abbrev chooseN : Nat → Nat → Nat := natChoose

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
      _root_.AxiomaticCircuits.hyst_le_trans (by
        rw [← natCastF_one]
        exact natCastF_le_mono (Nat.succ_pos k)) ih
    exact _root_.AxiomaticCircuits.hyst_add_le_add ih h1

theorem powF_two_sided {x R : F} (hR : (0 : F) ≤ R) (hx : -R ≤ x ∧ x ≤ R) (n : Nat) :
    -trigPowF R n ≤ trigPowF x n ∧ trigPowF x n ≤ trigPowF R n := by
  induction n with
  | zero =>
    rw [powF_zero, powF_zero]
    have h01 : (0 : F) ≤ 1 := le_of_lt OrderedField.zero_lt_one
    have hneg : (-1 : F) ≤ 0 := by have h := _root_.AxiomaticCircuits.hyst_neg_le_neg h01; rw [neg_zero] at h; exact h
    exact ⟨_root_.AxiomaticCircuits.hyst_le_trans hneg h01, le_refl _⟩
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
    exact _root_.AxiomaticCircuits.hyst_add_le_add (ih (fun i hi => h i (Nat.le_succ_of_le hi))) (h (k + 1) (Nat.le_refl _))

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
        rw [← hsub, _root_.AxiomaticCircuits.z_nat_add_sub_cancel' (Nat.succ_le_of_lt h)]
      rw [hidx]

theorem ctSum_binomial (a b : F) (n : Nat) :
    trigPowF (a + b) n = ctSum (fun k => natCastF (chooseN n k) * trigPowF a (n - k) * trigPowF b k) n := by
  induction n with
  | zero =>
    unfold chooseN
    rw [powF_zero, ctSum_zero, natChoose_zero, natCastF_one, one_mul,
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
          unfold chooseN
          rw [ctSum_zero, ctSum_zero, ctSum_zero, natChoose_zero, natChoose_zero,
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
                rw [_root_.AxiomaticCircuits.nat_sub_add_cancel hk, Nat.add_right_comm]
                exact (_root_.AxiomaticCircuits.nat_sub_add_cancel hM).symm)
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
      rw [hfull, ctSum_succ (fun k => natCastF (chooseN (m + 1) k) * trigPowF a (m + 1 - k) * trigPowF b k)]
      unfold chooseN
      rw [natChoose_self, natChoose_self, Nat.sub_self, Nat.sub_self]
    rw [← hsplit, ← ctSum_add]
    exact ctSum_congr (fun k _ => mul_add _ a b)

theorem powF_add_div_fact (a b : F) (n : Nat) :
    trigPowF (a + b) n / factF n =
    ctSum (fun k => (trigPowF a (n - k) / factF (n - k)) * (trigPowF b k / factF k)) n := by
  rw [ctSum_binomial, div_eq_mul_inv, ctSum_mul_right]
  refine ctSum_congr (fun k hk => ?_)
  rw [← div_eq_mul_inv, (fun {_dx0} [_dx1 : _] {_dx2} {_dx3} {_dx4} {_dx5} _dx6 _dx7 => @_root_.AxiomaticCircuits.ord_div_eq_div_mul_div _dx0 _dx1 _dx2 _dx3 _dx4 _dx5 _dx6 _dx7) (factF_ne_zero (n - k)) (factF_ne_zero k)]
  have hmul : (natCastF (chooseN n k) : F) * (factF k * factF (n - k)) = factF n := by
    show (natCastF (natChoose n k) : F) * (natCastF (natFact k) * natCastF (natFact (n - k))) =
         natCastF (natFact n)
    rw [← natCastF_mul, ← natCastF_mul, natChoose_mul_fact n k hk]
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
      rw [← (fun {_dx0} [_dx1 : _] {_dx2} {_dx3} {_dx4} {_dx5} _dx6 _dx7 => @_root_.AxiomaticCircuits.ord_div_eq_div_mul_div _dx0 _dx1 _dx2 _dx3 _dx4 _dx5 _dx6 _dx7) hd2 hd1, _root_.AxiomaticCircuits.ord_div_self hd1, mul_one]
    have hr : (trigPowF a (n - k) * trigPowF b k) * factF n /
              (factF n * (factF (n - k) * factF k)) =
              (trigPowF a (n - k) * trigPowF b k) / (factF (n - k) * factF k) := by
      rw [mul_comm (factF n) (factF (n - k) * factF k),
          ← (fun {_dx0} [_dx1 : _] {_dx2} {_dx3} {_dx4} {_dx5} _dx6 _dx7 => @_root_.AxiomaticCircuits.ord_div_eq_div_mul_div _dx0 _dx1 _dx2 _dx3 _dx4 _dx5 _dx6 _dx7) hd1 hd2, _root_.AxiomaticCircuits.ord_div_self hd2, mul_one]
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
      rw [mul_zero, zero_mul, add_zero, _root_.AxiomaticCircuits.NonOrderedField.zero_sub,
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
  rw [mul_comm u, mul_assoc, _root_.AxiomaticCircuits.shared_518_div_mul_eq_mul_div,
      mul_comm (trigPowF u (2 * j)) u]

theorem cosTaylor_zero (M : Nat) : cosTaylor (0 : F) M = 1 := by
  induction M with
  | zero =>
    change trigPowF (-1 : F) 0 * (trigPowF (0 : F) 0 / factF 0) = 1
    rw [powF_zero, powF_zero, factF_zero, _root_.AxiomaticCircuits.ord_div_one, mul_one]
  | succ k ih =>
    rw [cosTaylor, ctSum_succ, ← cosTaylor, ih]
    have hterm : cosTerm (0 : F) (k + 1) = 0 := by
      change trigPowF (-1 : F) (k + 1) * (trigPowF (0 : F) (2 * (k + 1)) / factF (2 * (k + 1))) = 0
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := Nat.mul_succ 2 k
      rw [heq, powF_zero_succ, _root_.AxiomaticCircuits.ord_zero_div, mul_zero]
    rw [hterm, add_zero]

theorem sinTaylor_zero (M : Nat) : sinTaylor (0 : F) M = 0 := by
  rw [← mul_sincTaylor_eq_sinTaylor, zero_mul]

theorem sincTaylor_zero (M : Nat) : sincTaylor (0 : F) M = 1 := by
  induction M with
  | zero =>
    change trigPowF (-1 : F) 0 * (trigPowF (0 : F) 0 / factF 1) = 1
    rw [powF_zero, powF_zero, factF_succ, natCastF_one, factF_zero, mul_one, _root_.AxiomaticCircuits.ord_div_one, mul_one]
  | succ k ih =>
    rw [sincTaylor, ctSum_succ, ← sincTaylor, ih]
    have hterm : sincTerm (0 : F) (k + 1) = 0 := by
      change trigPowF (-1 : F) (k + 1) * (trigPowF (0 : F) (2 * (k + 1)) / factF (2 * (k + 1) + 1)) = 0
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := Nat.mul_succ 2 k
      rw [heq, powF_zero_succ, _root_.AxiomaticCircuits.ord_zero_div, mul_zero]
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
  rw [powF_neg θ, powF_neg_one_odd, neg_mul, one_mul, _root_.AxiomaticCircuits.ord_neg_div, mul_neg]

theorem sincTaylor_neg (u : F) (M : Nat) : sincTaylor (-u) M = sincTaylor u M := by
  refine ctSum_congr (fun j _ => ?_)
  change trigPowF (-1) j * (trigPowF (-u) (2 * j) / factF (2 * j + 1)) =
         trigPowF (-1) j * (trigPowF u (2 * j) / factF (2 * j + 1))
  rw [powF_neg u, powF_neg_one_even, one_mul]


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
      cases _root_.AxiomaticCircuits.shared_707_ar_nat_mod2 (k + 1) with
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
      cases _root_.AxiomaticCircuits.shared_707_ar_nat_mod2 (k + 1) with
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
          rw [powF_neg θ, powF_neg_one_odd, neg_mul, one_mul, _root_.AxiomaticCircuits.ord_neg_div, mul_neg]

theorem cexpTerm_norm_bound {θ R : F} (hR : (0 : F) ≤ R) (hθ : -R ≤ θ ∧ θ ≤ R) (k : Nat) :
    (-(trigPowF R k / factF k) ≤ (cexpTerm θ k).re ∧ (cexpTerm θ k).re ≤ trigPowF R k / factF k) ∧
    (-(trigPowF R k / factF k) ≤ (cexpTerm θ k).im ∧ (cexpTerm θ k).im ≤ trigPowF R k / factF k) := by
  have hnn : (0 : F) ≤ trigPowF R k / factF k :=
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hR k) (factF_pos k)
  have hneg_le : -(trigPowF R k / factF k) ≤ 0 := by
    have h := _root_.AxiomaticCircuits.hyst_neg_le_neg hnn; rw [neg_zero] at h; exact h
  have hpow := powF_two_sided hR hθ k
  have hdiv : -(trigPowF R k / factF k) ≤ trigPowF θ k / factF k ∧
              trigPowF θ k / factF k ≤ trigPowF R k / factF k :=
    ⟨by rw [← _root_.AxiomaticCircuits.ord_neg_div]; exact _root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right hpow.1 (factF_pos k),
     _root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right hpow.2 (factF_pos k)⟩
  have sign_bound : ∀ (j m : Nat),
      -(trigPowF R m / factF m) ≤ trigPowF θ m / factF m ∧ trigPowF θ m / factF m ≤ trigPowF R m / factF m →
      -(trigPowF R m / factF m) ≤ trigPowF (-1) j * (trigPowF θ m / factF m) ∧
      trigPowF (-1) j * (trigPowF θ m / factF m) ≤ trigPowF R m / factF m := by
    intro j m hm
    cases _root_.AxiomaticCircuits.shared_707_ar_nat_mod2 j with
    | inl hje =>
      match hje with
      | ⟨t, ht⟩ =>
        rw [ht, powF_neg_one_even, one_mul]; exact hm
    | inr hjo =>
      match hjo with
      | ⟨t, ht⟩ =>
        rw [ht, powF_neg_one_odd, neg_mul, one_mul]
        exact ⟨_root_.AxiomaticCircuits.hyst_neg_le_neg hm.2, by have h := _root_.AxiomaticCircuits.hyst_neg_le_neg hm.1; rw [neg_neg] at h; exact h⟩
  cases _root_.AxiomaticCircuits.shared_707_ar_nat_mod2 k with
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

abbrev TrigJet2 (F : Type u) : Type u := FieldLean.Core.UJet2 F

abbrev TrigJet2.c0 {F : Type u} (j : TrigJet2 F) : F := j.val
abbrev TrigJet2.c1 {F : Type u} (j : TrigJet2 F) : F := j.d1
abbrev TrigJet2.c2 {F : Type u} (j : TrigJet2 F) : F := j.d2

namespace TrigJet2

omit [OrderedField F] in
def zero {F : Type u} [NonOrderedField F] : TrigJet2 F := ⟨0, 0, 0⟩

omit [OrderedField F] in
def one  {F : Type u} [NonOrderedField F] : TrigJet2 F := ⟨1, 0, 0⟩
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

end TrigJet2

omit [OrderedField F] in
def sinJ {F : Type u} [NonOrderedField F] (φ : TrigJet2 F) : TrigJet2 F := ⟨0, φ.c1, φ.c2⟩
def cosJ (φ : TrigJet2 F) : TrigJet2 F := ⟨1, 0, -(sq φ.c1 / 2)⟩
omit [OrderedField F] in
def sincJ {F : Type u} [NonOrderedField F] (_ : TrigJet2 F) : TrigJet2 F := TrigJet2.one

omit [OrderedField F] in
theorem sinJ_zero {K : Type u} [NonOrderedField K] :
    sinJ (TrigJet2.zero : TrigJet2 K) = TrigJet2.zero := rfl

theorem cosJ_zero : cosJ (TrigJet2.zero : TrigJet2 F) = TrigJet2.one := by
  apply FieldLean.Core.UJet2.ext
  · rfl
  · rfl
  · change -(sq (0 : F) / 2) = 0
    rw [ct_sq_eq_mul, mul_zero, _root_.AxiomaticCircuits.ord_zero_div, neg_zero]

theorem sinJ_neg (φ : TrigJet2 F) : sinJ (-φ) = -sinJ φ := by
  apply FieldLean.Core.UJet2.ext
  · exact neg_zero.symm
  · rfl
  · rfl

theorem cosJ_neg (φ : TrigJet2 F) : cosJ (-φ) = cosJ φ := by
  apply FieldLean.Core.UJet2.ext
  · rfl
  · rfl
  · change -(sq (-φ.c1) / 2) = -(sq φ.c1 / 2)
    rw [_root_.AxiomaticCircuits.shared_490_p06_sq_neg]

theorem pythagoras_jet2 (φ : TrigJet2 F) :
    sinJ φ * sinJ φ + cosJ φ * cosJ φ = TrigJet2.one := by
  apply FieldLean.Core.UJet2.ext
  · change (0 * 0) + (1 * 1) = 1
    rw [mul_zero, zero_add, mul_one]
  · change (0 * φ.c1 + φ.c1 * 0) + (1 * 0 + 0 * 1) = 0
    rw [zero_mul, mul_zero, add_zero, zero_add, one_mul, zero_mul, add_zero]
  · change (0 * φ.c2 + φ.c1 * φ.c1 + φ.c2 * 0) +
           (1 * (-(sq φ.c1 / 2)) + 0 * 0 + (-(sq φ.c1 / 2)) * 1) = 0
    rw [zero_mul, mul_zero, zero_add, add_zero,
        one_mul, mul_one, mul_zero, add_zero,
        ← ct_sq_eq_mul, ← neg_add, _root_.AxiomaticCircuits.shared_844_ecg_div_mul_two_half, add_neg_cancel]

theorem cosJ_add_nil (α β : TrigJet2 F) :
    cosJ (α + β) = cosJ α * cosJ β - sinJ α * sinJ β := by
  apply FieldLean.Core.UJet2.ext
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
        ← neg_add, ← neg_add, ← _root_.AxiomaticCircuits.ComplexExt.shared_296_p05_add_div]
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
    rw [hsq, _root_.AxiomaticCircuits.ComplexExt.shared_296_p05_add_div, h2]

theorem sinJ_add_nil (α β : TrigJet2 F) :
    sinJ (α + β) = sinJ α * cosJ β + cosJ α * sinJ β := by
  apply FieldLean.Core.UJet2.ext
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
  apply FieldLean.Core.UJet2.ext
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
        ← neg_add, _root_.AxiomaticCircuits.shared_844_ecg_div_mul_two_half, _root_.AxiomaticCircuits.NonOrderedField.zero_sub, neg_add, sub_eq_add_neg,
        ct_sq_eq_mul]

theorem cos_diff_secant_jet2 (φ₀ φ₁ : TrigJet2 F) (h0 : φ₀.c0 = 0) (h1 : φ₁.c0 = 0) :
    (TrigJet2.one - cosJ φ₁) - (TrigJet2.one - cosJ φ₀) =
    (sinJ (TrigJet2.half (φ₀ + φ₁)) * sincJ (TrigJet2.half (φ₁ - φ₀))) * (φ₁ - φ₀) := by
  apply FieldLean.Core.UJet2.ext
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
        zero_mul, zero_add, _root_.AxiomaticCircuits.NonOrderedField.zero_sub, neg_neg, _root_.AxiomaticCircuits.NonOrderedField.zero_sub, neg_neg,
        ← _root_.AxiomaticCircuits.shared_565_p09_sub_div, _root_.AxiomaticCircuits.shared_518_div_mul_eq_mul_div]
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
      exact ⟨_root_.AxiomaticCircuits.ord_neg_lt_neg h.2, by have h1 := _root_.AxiomaticCircuits.ord_neg_lt_neg h.1; rw [neg_neg] at h1; exact h1⟩⟩

private theorem ct_tendstoZero_add {s t : Nat → F} (hs : TendstoZeroF s) (ht : TendstoZeroF t) :
    TendstoZeroF (fun n => s n + t n) := by
  intro ε hε
  have h2 : (0 : F) < ε / 2 := div_pos hε two_pos
  match hs (ε / 2) h2, ht (ε / 2) h2 with
  | ⟨N1, hN1⟩, ⟨N2, hN2⟩ =>
    refine ⟨N1 + N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
    have h3 := hN2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)
    have hsum := _root_.AxiomaticCircuits.shared_944_add_lt_add h1.2 h3.2
    have hlow := _root_.AxiomaticCircuits.shared_944_add_lt_add h1.1 h3.1
    rw [_root_.AxiomaticCircuits.shared_844_ecg_div_mul_two_half] at hsum
    rw [← neg_add, _root_.AxiomaticCircuits.shared_844_ecg_div_mul_two_half] at hlow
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
    exact ⟨_root_.AxiomaticCircuits.ord_lt_of_lt_of_le (_root_.AxiomaticCircuits.ord_neg_lt_neg h2) h1.1, _root_.AxiomaticCircuits.ord_lt_of_le_of_lt h1.2 h2⟩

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
      rw [div_eq_mul_inv, _root_.AxiomaticCircuits.shared_701_inv_mul two_ne_zero (ne_of_gt hB),
          mul_assoc, mul_assoc, inv_mul_cancel (ne_of_gt hB), mul_one, ← div_eq_mul_inv]
    rw [hhalf_eq] at hprod
    have hlt : ε / 2 < ε := by
      have hpos : (0 : F) < ε / 2 := div_pos hε two_pos
      have := _root_.AxiomaticCircuits.OrderedField.add_lt_add_left hpos (ε / 2)
      rw [add_zero, _root_.AxiomaticCircuits.shared_844_ecg_div_mul_two_half] at this; exact this
    exact ⟨_root_.AxiomaticCircuits.ord_lt_of_lt_of_le (_root_.AxiomaticCircuits.ord_neg_lt_neg hlt) hprod.1, _root_.AxiomaticCircuits.ord_lt_of_le_of_lt hprod.2 hlt⟩

private theorem ct_tendstoZero_const_mul {s : Nat → F} (c : F) (hs : TendstoZeroF s) :
    TendstoZeroF (fun n => c * s n) := by
  have hB : (0 : F) < (1 : F) + sq c :=
    add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg c)
  have hcb : -((1 : F) + sq c) ≤ c ∧ c ≤ (1 : F) + sq c := by
    have hsq : sq c ≤ sq ((1 : F) + sq c) := by
      have h1 : (1 : F) ≤ 1 + sq c := by
        have := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (sq_nonneg c) (1 : F); rw [add_zero] at this; exact this
      have hc2 : sq c ≤ 1 + sq c := by
        have := _root_.AxiomaticCircuits.ord_add_le_add_right (le_of_lt (show (0 : F) < 1 from OrderedField.zero_lt_one)) (sq c)
        rw [zero_add] at this; exact this
      rw [ct_sq_eq_mul (1 + sq c)]
      have hge := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left h1 (le_of_lt hB)
      rw [mul_one] at hge
      exact _root_.AxiomaticCircuits.hyst_le_trans hc2 hge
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
    rw [Nat.add_zero, powF_zero, _root_.AxiomaticCircuits.ord_div_one, mul_one]; exact le_refl _
  | succ k ih =>
    have hstep : trigPowF R (N + (k + 1)) / factF (N + (k + 1)) =
        (trigPowF R (N + k) / factF (N + k)) * (R / natCastF (N + k + 1)) := by
      rw [Nat.add_succ, powF_succ, factF_succ,
          (fun {_dx0} [_dx1 : _] {_dx2} {_dx3} {_dx4} {_dx5} _dx6 _dx7 => @_root_.AxiomaticCircuits.ord_div_eq_div_mul_div _dx0 _dx1 _dx2 _dx3 _dx4 _dx5 _dx6 _dx7) (factF_ne_zero (N + k)) (natCastF_ne_zero (Nat.succ_pos _)),
          mul_comm (factF (N + k))]
    have hratio : R / natCastF (N + k + 1) ≤ (1 : F) / 2 := by
      have hge : 2 * R ≤ natCastF (N + k + 1) :=
        _root_.AxiomaticCircuits.hyst_le_trans hN (natCastF_le_mono (Nat.succ_le_succ (Nat.le_add_right N k)))
      have hpos : (0 : F) < natCastF (N + k + 1) := natCastF_pos (Nat.succ_pos _)
      have h1 : R * 2 ≤ 1 * natCastF (N + k + 1) := by
        rw [one_mul, mul_comm R 2]; exact hge
      have h2 := _root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right h1 (OrderedField.mul_pos hpos two_pos)
      have hl : R * (2 : F) / (natCastF (N + k + 1) * (2 : F)) = R / natCastF (N + k + 1) := by
        rw [← (fun {_dx0} [_dx1 : _] {_dx2} {_dx3} {_dx4} {_dx5} _dx6 _dx7 => @_root_.AxiomaticCircuits.ord_div_eq_div_mul_div _dx0 _dx1 _dx2 _dx3 _dx4 _dx5 _dx6 _dx7) (ne_of_gt hpos) (two_ne_zero (F := F)), _root_.AxiomaticCircuits.ord_div_self (two_ne_zero (F := F)), mul_one]
      have hr : (1 : F) * natCastF (N + k + 1) / (natCastF (N + k + 1) * (2 : F)) = (1 : F) / 2 := by
        rw [mul_comm (natCastF (N + k + 1)) (2 : F),
            ← (fun {_dx0} [_dx1 : _] {_dx2} {_dx3} {_dx4} {_dx5} _dx6 _dx7 => @_root_.AxiomaticCircuits.ord_div_eq_div_mul_div _dx0 _dx1 _dx2 _dx3 _dx4 _dx5 _dx6 _dx7) (two_ne_zero (F := F)) (ne_of_gt hpos),
            _root_.AxiomaticCircuits.ord_div_self (ne_of_gt hpos), mul_one]
      rw [hl, hr] at h2; exact h2
    have hnn : (0 : F) ≤ trigPowF R (N + k) / factF (N + k) :=
      _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hR _) (factF_pos _)
    rw [hstep]
    have h1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hratio hnn
    have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right ih (le_of_lt (div_pos (show (0 : F) < 1 from OrderedField.zero_lt_one) two_pos))
    have hpow : (1 / trigPowF (2 : F) k) * ((1 : F) / 2) = 1 / trigPowF (2 : F) (k + 1) := by
      rw [(fun {_dx0} [_dx1 : _] {_dx2} {_dx3} {_dx4} {_dx5} _dx6 _dx7 => @_root_.AxiomaticCircuits.ord_div_eq_div_mul_div _dx0 _dx1 _dx2 _dx3 _dx4 _dx5 _dx6 _dx7) (ne_of_gt (powF_pos two_pos k)) two_ne_zero, mul_one, ← powF_succ]
    rw [mul_assoc, hpow] at h2
    exact _root_.AxiomaticCircuits.hyst_le_trans h1 h2

private theorem ct_sum_inv_pow2_le_two (M : Nat) :
    ctSum (fun j => (1 : F) / trigPowF (2 : F) j) M ≤ 2 := by
  have hexact : ctSum (fun j => (1 : F) / trigPowF (2 : F) j) M = 2 - 1 / trigPowF (2 : F) M := by
    induction M with
    | zero =>
      rw [ctSum_zero, powF_zero, _root_.AxiomaticCircuits.ord_div_one]
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_sub_cancel]
    | succ k ih =>
      rw [ctSum_succ, ih]
      have hstep : 1 / trigPowF (2 : F) k - 1 / trigPowF (2 : F) (k + 1) = 1 / trigPowF (2 : F) (k + 1) := by
        have h2k : (1 : F) / trigPowF (2 : F) k = 2 / trigPowF (2 : F) (k + 1) := by
          rw [powF_succ, mul_comm (trigPowF (2 : F) k) (2 : F)]
          have : ((2 : F) * 1) / ((2 : F) * trigPowF (2 : F) k) =
                 ((2 : F) / (2 : F)) * ((1 : F) / trigPowF (2 : F) k) :=
            ((fun {_dx0} [_dx1 : _] {_dx2} {_dx3} {_dx4} {_dx5} _dx6 _dx7 => @_root_.AxiomaticCircuits.ord_div_eq_div_mul_div _dx0 _dx1 _dx2 _dx3 _dx4 _dx5 _dx6 _dx7) (two_ne_zero (F := F)) (ne_of_gt (powF_pos (two_pos (F := F)) k))).symm
          rw [mul_one, _root_.AxiomaticCircuits.ord_div_self (two_ne_zero (F := F)), one_mul] at this
          exact this.symm
        rw [h2k, ← _root_.AxiomaticCircuits.shared_565_p09_sub_div]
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
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (le_of_lt OrderedField.zero_lt_one) (powF_pos two_pos M)
  have h1 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (show -(1 / trigPowF (2 : F) M) ≤ 0 by
    have h := _root_.AxiomaticCircuits.hyst_neg_le_neg hnn; rw [neg_zero] at h; exact h) (2 : F)
  rw [add_zero, ← sub_eq_add_neg] at h1; exact h1

theorem expTail_le_two_mul_term {R : F} (hR : (0 : F) ≤ R) {N M : Nat}
    (hN : 2 * R ≤ natCastF (N + 1)) (hNM : N < M) :
    trigExpTaylor R M - trigExpTaylor R N ≤ 2 * (trigPowF R (N + 1) / factF (N + 1)) := by
  have hsplit := ctSum_shift_split (fun k => trigPowF R k / factF k) N M hNM
  change ctSum (fun k => trigPowF R k / factF k) M - ctSum (fun k => trigPowF R k / factF k) N ≤ _
  rw [hsplit]
  have hN1 : 2 * R ≤ natCastF (N + 1 + 1) :=
    _root_.AxiomaticCircuits.hyst_le_trans hN (natCastF_le_mono (Nat.le_succ (N + 1)))
  have hle : ctSum (fun j => trigPowF R (N + 1 + j) / factF (N + 1 + j)) (M - (N + 1)) ≤
             ctSum (fun j => (trigPowF R (N + 1) / factF (N + 1)) * (1 / trigPowF (2 : F) j)) (M - (N + 1)) :=
    ctSum_le_ctSum (fun j _ => ct_term_halving hR hN1 j)
  rw [← ctSum_mul_left] at hle
  have hnn : (0 : F) ≤ trigPowF R (N + 1) / factF (N + 1) :=
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hR _) (factF_pos _)
  have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left (ct_sum_inv_pow2_le_two (M - (N + 1))) hnn
  rw [mul_comm (trigPowF R (N + 1) / factF (N + 1)) 2] at h2
  exact _root_.AxiomaticCircuits.hyst_le_trans hle h2

theorem powF_div_factF_bound_by_inv {R : F} (hR : (0 : F) ≤ R) (N0 t : Nat)
    (hN0 : 2 * R ≤ natCastF (N0 + 1)) :
    trigPowF R (N0 + t) / factF (N0 + t) ≤ (trigPowF R N0 / factF N0) / natCastF (t + 1) := by
  have h1 := ct_term_halving hR hN0 t
  have h2 : (1 : F) / trigPowF (2 : F) t ≤ 1 / natCastF (t + 1) :=
    _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (le_of_lt OrderedField.zero_lt_one)
      (natCastF_pos (Nat.succ_pos t)) (powF_two_ge_succ t)
  have hnn : (0 : F) ≤ trigPowF R N0 / factF N0 :=
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hR _) (factF_pos _)
  have h3 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left h2 hnn
  rw [_root_.AxiomaticCircuits.ord_mul_div_assoc, mul_one] at h1
  rw [_root_.AxiomaticCircuits.ord_mul_div_assoc, mul_one, _root_.AxiomaticCircuits.ord_mul_div_assoc, mul_one] at h3
  exact _root_.AxiomaticCircuits.hyst_le_trans h1 h3

private theorem ct_two_mul_term_nonneg {R : F} (hR : (0 : F) ≤ R) (k : Nat) :
    (0 : F) ≤ trigPowF R k / factF k :=
  _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hR k) (factF_pos k)

theorem expTaylor_mono {R : F} (hR : (0 : F) ≤ R) {N M : Nat} (hNM : N ≤ M) :
    trigExpTaylor R N ≤ trigExpTaylor R M := by
  induction hNM with
  | refl => exact le_refl _
  | @step m _ ih =>
    change trigExpTaylor R N ≤ trigExpTaylor R m + trigPowF R (m + 1) / factF (m + 1)
    have h1 := _root_.AxiomaticCircuits.hyst_add_le_add ih (ct_two_mul_term_nonneg hR (m + 1))
    rw [add_zero] at h1
    exact _root_.AxiomaticCircuits.hyst_le_trans ih (by
      have h2 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (ct_two_mul_term_nonneg hR (m + 1)) (trigExpTaylor R m)
      rw [add_zero] at h2; exact h2)

theorem expTaylor_bounded {R : F} (hR : (0 : F) ≤ R) (N0 : Nat)
    (hN0 : 2 * R ≤ natCastF (N0 + 1)) (n : Nat) :
    trigExpTaylor R n ≤ trigExpTaylor R N0 + 2 * (trigPowF R (N0 + 1) / factF (N0 + 1)) := by
  cases Nat.lt_or_ge N0 n with
  | inl hlt =>
    have htail := expTail_le_two_mul_term hR hN0 hlt
    have h1 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left htail (trigExpTaylor R N0)
    rw [add_comm (trigExpTaylor R N0) (trigExpTaylor R n - trigExpTaylor R N0), sub_add_cancel] at h1
    exact h1
  | inr hle =>
    have hm := expTaylor_mono hR hle
    have hnn : (0 : F) ≤ 2 * (trigPowF R (N0 + 1) / factF (N0 + 1)) :=
      mul_nonneg (le_of_lt two_pos) (ct_two_mul_term_nonneg hR (N0 + 1))
    have h1 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left hnn (trigExpTaylor R N0)
    rw [add_zero] at h1
    exact _root_.AxiomaticCircuits.hyst_le_trans hm h1

/-! ### Exact Binomial Cauchy-Product Identity for `cexpImagTaylor` -/

private theorem ct_cexpTerm_mul (α β : F) (j k : Nat) :
    cexpTerm α j * cexpTerm β k =
    ComplexExt.smul (inv (factF j * factF k)) (cpow (⟨0, α⟩ : ComplexExt F) j * cpow (⟨0, β⟩ : ComplexExt F) k) := by
  apply ComplexExt.ext
  · change (inv (factF j) * (cpow ⟨0, α⟩ j).re) * (inv (factF k) * (cpow ⟨0, β⟩ k).re) -
           (inv (factF j) * (cpow ⟨0, α⟩ j).im) * (inv (factF k) * (cpow ⟨0, β⟩ k).im) =
           inv (factF j * factF k) *
             ((cpow ⟨0, α⟩ j).re * (cpow ⟨0, β⟩ k).re - (cpow ⟨0, α⟩ j).im * (cpow ⟨0, β⟩ k).im)
    rw [mul_mul_mul_comm (inv (factF j)) _ (inv (factF k)), mul_mul_mul_comm (inv (factF j)) _ (inv (factF k)), ← _root_.AxiomaticCircuits.shared_701_inv_mul (factF_ne_zero j) (factF_ne_zero k), ← mul_sub]
  · change (inv (factF j) * (cpow ⟨0, α⟩ j).re) * (inv (factF k) * (cpow ⟨0, β⟩ k).im) +
           (inv (factF j) * (cpow ⟨0, α⟩ j).im) * (inv (factF k) * (cpow ⟨0, β⟩ k).re) =
           inv (factF j * factF k) *
             ((cpow ⟨0, α⟩ j).re * (cpow ⟨0, β⟩ k).im + (cpow ⟨0, α⟩ j).im * (cpow ⟨0, β⟩ k).re)
    rw [mul_mul_mul_comm (inv (factF j)) _ (inv (factF k)), mul_mul_mul_comm (inv (factF j)) _ (inv (factF k)), ← _root_.AxiomaticCircuits.shared_701_inv_mul (factF_ne_zero j) (factF_ne_zero k), ← mul_add]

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
  cases _root_.AxiomaticCircuits.shared_707_ar_nat_mod2 j with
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
      · rw [ComplexExt.re_mul, hre0, zero_mul, _root_.AxiomaticCircuits.NonOrderedField.zero_sub]
        have hp := ct_two_sided_mul_two hna hnb ha.2 hb.2
        exact ⟨_root_.AxiomaticCircuits.hyst_neg_le_neg hp.2, by have h := _root_.AxiomaticCircuits.hyst_neg_le_neg hp.1; rw [neg_neg] at h; exact h⟩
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
              rw [mul_zero, _root_.AxiomaticCircuits.NonOrderedField.zero_sub, mul_one, mul_zero, _root_.AxiomaticCircuits.NonOrderedField.zero_sub,
                  mul_neg, mul_assoc (trigPowF x r') x, mul_comm x, ← mul_assoc]
            · change (trigPowF x r' * (cpow ⟨0, 1⟩ r').re) * x + (trigPowF x r' * (cpow ⟨0, 1⟩ r').im) * 0 =
                     (trigPowF x r' * x) * ((cpow ⟨0, 1⟩ r').re * 1 + (cpow ⟨0, 1⟩ r').im * 0)
              rw [mul_zero, add_zero, mul_one, mul_zero, add_zero,
                  mul_assoc (trigPowF x r') ((cpow ⟨0, 1⟩ r').re) x,
                  mul_comm ((cpow ⟨0, 1⟩ r').re) x, ← mul_assoc]
        have hsplit_eq : cpow (⟨0, α + β⟩ : ComplexExt F) (m + 1) =
            ComplexExt.smul (trigPowF (α + β) (m + 1)) (cpow (⟨0, 1⟩ : ComplexExt F) (m + 1)) :=
          hI (α + β) (m + 1)
        rw [hsplit_eq, ctSum_binomial α β (m + 1)]
        apply ComplexExt.ext
        · rw [ComplexExt.re_smul, ctSumC_re, ctSum_mul_right]
          refine ctSum_congr (fun k hk => ?_)
          have hsub : m + 1 - k + k = m + 1 := _root_.AxiomaticCircuits.nat_sub_add_cancel hk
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
          have hsub : m + 1 - k + k = m + 1 := _root_.AxiomaticCircuits.nat_sub_add_cancel hk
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
      show (natCastF (natChoose n k) : F) * (natCastF (natFact (n - k)) * natCastF (natFact k)) =
           natCastF (natFact n)
      rw [← natCastF_mul, ← natCastF_mul, Nat.mul_comm (natFact (n - k)), natChoose_mul_fact n k hk]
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
      show (natCastF (natChoose n k) : F) * (natCastF (natFact (n - k)) * natCastF (natFact k)) =
           natCastF (natFact n)
      rw [← natCastF_mul, ← natCastF_mul, Nat.mul_comm (natFact (n - k)), natChoose_mul_fact n k hk]
    have hd1 : (factF (n - k) : F) * (factF k : F) ≠ 0 :=
      ne_of_gt (OrderedField.mul_pos (factF_pos (F := F) (n - k)) (factF_pos (F := F) k))
    have hd2 : (factF n : F) ≠ 0 := factF_ne_zero (F := F) n
    have h1 : (inv (factF n) : F) * natCastF (chooseN n k) * (factF (n - k) * factF k) = 1 := by
      rw [mul_assoc (inv (factF n)), hmul, inv_mul_cancel hd2]
    have h2 := congrArg (fun x => x * inv (factF (n - k) * factF k)) h1
    dsimp only at h2
    rw [one_mul, mul_assoc, mul_inv_cancel hd1, mul_one] at h2
    exact h2

/-- Indicator decomposition of the Cauchy triangle `∑_{s=0..N} ∑_{k=0..s} f (s-k) k`. -/
private theorem ct_triangle_eq_indicator (f : Nat → Nat → F) (N : Nat) :
    ctSum (fun s => ctSum (fun k => f (s - k) k) s) N =
    ctSum (fun j => ctSum (fun k => if j + k ≤ N then f j k else 0) N) N := by
  induction N with
  | zero =>
    rw [ctSum_zero, ctSum_zero, ctSum_zero, ctSum_zero, _root_.FieldLean.Core.uIte_pos (Nat.le_refl 0)]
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
        | zero => rw [ctSum_zero, _root_.FieldLean.Core.uIte_pos (by rw [Nat.zero_add]; exact Nat.le_refl _)]
        | succ r' ihr' =>
          rw [ctSum_succ, ihr']
          have hnot : ¬ ((r' + 1) + (m + 1) ≤ m + 1) := fun h => by
            have : r' + 1 ≤ 0 := ct_nat_le_of_add_le_add_right (a := r' + 1) (b := m + 1) (c := 0) (by rw [Nat.zero_add]; exact h)
            exact Nat.not_succ_le_zero r' this
          rw [_root_.FieldLean.Core.uIte_neg hnot, add_zero]
      exact aux m
    have hrow : ctSum (fun k => if (m + 1) + k ≤ m + 1 then f (m + 1) k else 0) (m + 1) = f (m + 1) 0 := by
      have aux : ∀ r : Nat, ctSum (fun k => if (m + 1) + k ≤ m + 1 then f (m + 1) k else 0) r = f (m + 1) 0 := by
        intro r
        induction r with
        | zero => rw [ctSum_zero, _root_.FieldLean.Core.uIte_pos (by rw [Nat.add_zero]; exact Nat.le_refl _)]
        | succ r' ihr' =>
          rw [ctSum_succ, ihr']
          have hnot : ¬ ((m + 1) + (r' + 1) ≤ m + 1) := fun h => by
            have : r' + 1 ≤ 0 := _root_.FieldLean.Core.shared_482_ct_nat_le_of_add_le_add_left (a := m + 1) (b := r' + 1) (c := 0) (by rw [Nat.add_zero]; exact h)
            exact Nat.not_succ_le_zero r' this
          rw [_root_.FieldLean.Core.uIte_neg hnot, add_zero]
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
        rw [_root_.FieldLean.Core.uIte_pos (P := j + k ≤ m + 1) hle1, _root_.FieldLean.Core.uIte_pos (P := j + k ≤ m) hle, _root_.FieldLean.Core.uIte_neg (P := j + k = m + 1) hne, add_zero]
      | isFalse hnle =>
        cases (inferInstance : Decidable (j + k = m + 1)) with
        | isTrue heq =>
          rw [_root_.FieldLean.Core.uIte_pos (Nat.le_of_eq heq), _root_.FieldLean.Core.uIte_neg hnle, _root_.FieldLean.Core.uIte_pos heq, zero_add]
        | isFalse hne =>
          have hnle1 : ¬ (j + k ≤ m + 1) := fun h => by
            cases Nat.eq_or_lt_of_le h with
            | inl heq => exact hne heq
            | inr hlt => exact hnle (Nat.le_of_lt_succ hlt)
          rw [_root_.FieldLean.Core.uIte_neg hnle1, _root_.FieldLean.Core.uIte_neg hnle, _root_.FieldLean.Core.uIte_neg hne, add_zero]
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
          rw [_root_.FieldLean.Core.uIte_pos (rfl : (0 : Nat) = 0)]
          have aux : ∀ r : Nat, r ≤ m →
              ctSum (fun k => if 0 + k = m + 1 then f 0 k else 0) r = 0 := by
            intro r hr
            induction r with
            | zero =>
              rw [ctSum_zero, _root_.FieldLean.Core.uIte_neg (by rw [Nat.zero_add]; exact (_root_.AxiomaticCircuits.z_nat_succ_ne_zero m).symm)]
            | succ r' ihr' =>
              rw [ctSum_succ, ihr' (Nat.le_of_succ_le hr)]
              have hne : 0 + (r' + 1) ≠ m + 1 := by
                rw [Nat.zero_add]; exact Nat.ne_of_lt (Nat.lt_succ_of_le hr)
              rw [_root_.FieldLean.Core.uIte_neg hne, add_zero]
          exact aux m (Nat.le_refl m)
        | succ j' =>
          rw [_root_.FieldLean.Core.uIte_neg (_root_.AxiomaticCircuits.z_nat_succ_ne_zero j')]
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
                  rw [← hm0, _root_.AxiomaticCircuits.z_nat_add_sub_cancel' (Nat.le_succ_of_le hj)]
                rw [_root_.FieldLean.Core.uIte_pos hadd, _root_.FieldLean.Core.uIte_pos h0, hm0]
              | isFalse hn0 =>
                have hne : (j' + 1) + 0 ≠ m + 1 := fun h => by
                  have hm0 : m + 1 - (j' + 1) = 0 := by
                    rw [← h, Nat.add_zero, Nat.sub_self]
                  exact hn0 (by rw [hm0]; exact Nat.le_refl 0)
                rw [_root_.FieldLean.Core.uIte_neg hne, _root_.FieldLean.Core.uIte_neg hn0]
            | succ r' ihr' =>
              rw [ctSum_succ, ihr' (Nat.le_of_succ_le hr)]
              cases (inferInstance : Decidable (m + 1 - (j' + 1) = r' + 1)) with
              | isTrue heq =>
                have hadd : (j' + 1) + (r' + 1) = m + 1 := by
                  rw [← heq, _root_.AxiomaticCircuits.z_nat_add_sub_cancel' (Nat.le_succ_of_le hj)]
                have hnle : ¬ (m + 1 - (j' + 1) ≤ r') := by
                  rw [heq]; exact Nat.not_succ_le_self r'
                rw [_root_.FieldLean.Core.uIte_neg hnle, zero_add, _root_.FieldLean.Core.uIte_pos hadd, _root_.FieldLean.Core.uIte_pos (Nat.le_of_eq heq), heq]
              | isFalse hne =>
                have hadd_ne : (j' + 1) + (r' + 1) ≠ m + 1 := fun h => by
                  apply hne
                  have := congrArg (fun x => x - (j' + 1)) h
                  dsimp only at this
                  rw [_root_.FieldLean.Core.shared_976_spec14_add_sub_cancel_left_za] at this; exact this.symm
                rw [_root_.FieldLean.Core.uIte_neg hadd_ne, add_zero]
                cases (inferInstance : Decidable (m + 1 - (j' + 1) ≤ r')) with
                | isTrue hle =>
                  rw [_root_.FieldLean.Core.uIte_pos hle, _root_.FieldLean.Core.uIte_pos (Nat.le_succ_of_le hle)]
                | isFalse hnle =>
                  have hnle1 : ¬ (m + 1 - (j' + 1) ≤ r' + 1) := fun h => by
                    cases Nat.eq_or_lt_of_le h with
                    | inl heq => exact hne heq
                    | inr hlt => exact hnle (Nat.le_of_lt_succ hlt)
                  rw [_root_.FieldLean.Core.uIte_neg hnle, _root_.FieldLean.Core.uIte_neg hnle1]
          have h := aux m (Nat.le_refl m)
          rw [_root_.FieldLean.Core.uIte_pos hk_le] at h; exact h
      rw [ctSum_congr hsingle]
      have hstep_rev : ∀ r : Nat, r ≤ m →
          ctSum (fun j => if j = 0 then (0 : F) else f j (m + 1 - j)) r +
          ctSum (fun k => f (m + 1 - k) k) (m - r) =
          ctSum (fun k => f (m + 1 - k) k) m := by
        intro r hr
        induction r with
        | zero =>
          rw [ctSum_zero, _root_.FieldLean.Core.uIte_pos (rfl : (0 : Nat) = 0), zero_add, Nat.sub_zero]
        | succ r' ihr' =>
          have hr' : r' ≤ m := Nat.le_of_succ_le hr
          rw [ctSum_succ, _root_.FieldLean.Core.uIte_neg (_root_.AxiomaticCircuits.z_nat_succ_ne_zero r')]
          have hsub : m - r' = (m - (r' + 1)) + 1 :=
            ct_nat_add_right_cancel (m := r') (by
              rw [_root_.AxiomaticCircuits.nat_sub_add_cancel hr', Nat.add_assoc]
              rw [Nat.add_comm 1 r']
              exact (_root_.AxiomaticCircuits.nat_sub_add_cancel hr).symm)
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
    rw [_root_.FieldLean.Core.uIte_pos hle, _root_.FieldLean.Core.uIte_neg (Nat.not_lt_of_ge hle), sub_self]
  | isFalse hnle =>
    rw [_root_.FieldLean.Core.uIte_neg hnle, _root_.FieldLean.Core.uIte_pos (Nat.lt_of_not_ge hnle), sub_zero]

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
          rw [_root_.FieldLean.Core.uIte_pos hle2]; exact le_refl _))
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
              | isTrue h => rw [_root_.FieldLean.Core.uIte_pos h]; exact hg_nn _ _
              | isFalse h => rw [_root_.FieldLean.Core.uIte_neg h]; exact le_refl _
            have h1 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left hnn (ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) r')
            rw [add_zero] at h1
            exact _root_.AxiomaticCircuits.hyst_le_trans ih h1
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
                | isTrue h => rw [_root_.FieldLean.Core.uIte_pos h]; exact hg_nn _ _
                | isFalse h => rw [_root_.FieldLean.Core.uIte_neg h]; exact le_refl _)
            have h1 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left hnn (ctSum (fun j => ctSum (fun k => if j + k ≤ 2 * N then g j k else 0) (2 * N)) r')
            rw [add_zero] at h1; exact _root_.AxiomaticCircuits.hyst_le_trans ih h1
        exact aux (2 * N) (by rw [Nat.two_mul]; exact Nat.le_add_right N N)
      exact _root_.AxiomaticCircuits.hyst_le_trans hinner_le (_root_.AxiomaticCircuits.hyst_le_trans (ctSum_le_ctSum (fun j _ => hmono_k j)) hmono_j)
    rw [htri_eq]
    change ctSum (fun j => ctSum (fun k => g j k) N) N - trigExpTaylor (Ra + Rb) N ≤
           trigExpTaylor (Ra + Rb) (2 * N) - trigExpTaylor (Ra + Rb) N
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact _root_.AxiomaticCircuits.ord_add_le_add_right hsq_le (-trigExpTaylor (Ra + Rb) N)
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
          rw [_root_.FieldLean.Core.uIte_pos h, _root_.FieldLean.Core.uIte_pos h]
          exact (ct_cpow_mul_bound hRa hRb hα hβ j k).1
        | isFalse h =>
          rw [_root_.FieldLean.Core.uIte_neg h, _root_.FieldLean.Core.uIte_neg h, neg_zero]
          exact ⟨le_refl _, le_refl _⟩))
    exact ⟨_root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.hyst_neg_le_neg htail_le) hb.1, _root_.AxiomaticCircuits.hyst_le_trans hb.2 htail_le⟩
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
          rw [_root_.FieldLean.Core.uIte_pos h, _root_.FieldLean.Core.uIte_pos h]
          exact (ct_cpow_mul_bound hRa hRb hα hβ j k).2
        | isFalse h =>
          rw [_root_.FieldLean.Core.uIte_neg h, _root_.FieldLean.Core.uIte_neg h, neg_zero]
          exact ⟨le_refl _, le_refl _⟩))
    exact ⟨_root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.hyst_neg_le_neg htail_le) hb.1, _root_.AxiomaticCircuits.hyst_le_trans hb.2 htail_le⟩

end ConvergenceAndTrigLaws

/-! ## Section 4b: Cauchy Convergence & Infinite-Precision Trigonometric Laws -/

section TrigLawsFromEuler

variable {F : Type u} [OrderedField F]

/-- Archimedean property packaged cleanly as a hypothesis for generic `[OrderedField F]`
    (and proved unconditionally for `FieldLeanRat` in Section 5). -/
def IsArchimedeanF (F : Type u) [OrderedField F] : Prop :=
  ∀ r : F, ∃ N : Nat, r ≤ natCastF N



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
      have hge := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hba hcpos
      exact False.elim (OrderedField.lt_irrefl _ (OrderedField.lt_trans h hge))

theorem ct_arch_inv (hArch : IsArchimedeanF F) {ε : F} (hε : (0 : F) < ε) :
    ∃ K : Nat, (1 : F) / natCastF (K + 1) < ε := by
  match hArch (1 / ε) with
  | ⟨K, hK⟩ =>
    refine ⟨K, ?_⟩
    have hK1 : 1 / ε < natCastF (K + 1) :=
      _root_.AxiomaticCircuits.ord_lt_of_le_of_lt hK (by
        rw [natCastF_succ]
        have h := _root_.AxiomaticCircuits.OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) (natCastF K)
        have h0 : natCastF K + (0 : F) < natCastF K + 1 := h
        rw [add_zero] at h0
        exact h0)
    have hpos : (0 : F) < natCastF (K + 1) := natCastF_pos (Nat.succ_pos K)
    have hmul : 1 < natCastF (K + 1) * ε := by
      have := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hK1 hε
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
    refine ⟨R1 + R2, ?_, _root_.AxiomaticCircuits.hyst_le_trans h1 (natCastF_le_mono (Nat.le_add_right R1 R2))⟩
    have hneg : -natCastF (R1 + R2) ≤ -(-x) :=
      _root_.AxiomaticCircuits.hyst_neg_le_neg (_root_.AxiomaticCircuits.hyst_le_trans h2 (natCastF_le_mono (Nat.le_add_left R2 R1)))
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
      _root_.AxiomaticCircuits.hyst_le_trans hN0 (natCastF_le_mono (Nat.le_succ N0))
    let C : F := 2 * (trigPowF R N0 / factF N0)
    have hC_nn : (0 : F) ≤ C :=
      mul_nonneg (le_of_lt two_pos) (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hR N0) (factF_pos N0))
    have hCp : (0 : F) < C + 1 := add_pos_of_nonneg_of_pos hC_nn OrderedField.zero_lt_one
    match ct_arch_inv hArch (div_pos hε hCp) with
    | ⟨K, hK⟩ =>
      refine ⟨N0 + K + 1, fun n hn => ?_⟩
      have hge_N0 : N0 ≤ n :=
        Nat.le_trans (Nat.le_add_right N0 K) (Nat.le_trans (Nat.le_succ _) hn)
      have hnn : (0 : F) ≤ trigExpTaylor R (2 * n) - trigExpTaylor R n := by
        have hle := expTaylor_mono hR (show n ≤ 2 * n by rw [Nat.two_mul]; exact Nat.le_add_right n n)
        rw [sub_eq_add_neg]
        have h1 := _root_.AxiomaticCircuits.ord_add_le_add_right hle (-trigExpTaylor R n)
        rw [add_neg_cancel] at h1
        exact h1
      have hneg_lt : -ε < trigExpTaylor R (2 * n) - trigExpTaylor R n :=
        _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (_root_.AxiomaticCircuits.shared_284_p08_neg_lt_zero_of_pos hε) hnn
      have hn_pos : n < 2 * n := by
        rw [Nat.two_mul]
        have h0 : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos (N0 + K)) hn
        exact Nat.lt_add_of_pos_right h0
      have hN_cond : 2 * R ≤ natCastF (n + 1) :=
        _root_.AxiomaticCircuits.hyst_le_trans hN0' (natCastF_le_mono (Nat.succ_le_succ hge_N0))
      have htail := expTail_le_two_mul_term hR hN_cond hn_pos
      let t : Nat := n + 1 - N0
      have ht_eq : N0 + t = n + 1 :=
        _root_.AxiomaticCircuits.z_nat_add_sub_cancel' (Nat.le_trans hge_N0 (Nat.le_succ n))
      have hterm_le : trigPowF R (n + 1) / factF (n + 1) ≤ (trigPowF R N0 / factF N0) / natCastF (t + 1) := by
        rw [← ht_eq]
        exact powF_div_factF_bound_by_inv hR N0 t hN0'
      have ht_ge_K : K ≤ t := by
        have h1 : N0 + K + 1 ≤ n := hn
        have h2 : N0 + K ≤ n + 1 := Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_trans h1 (Nat.le_succ n))
        exact ct_nat_le_sub_of_add_le' h2
      have hinv_le : (1 : F) / natCastF (t + 1) ≤ 1 / natCastF (K + 1) :=
        _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (le_of_lt OrderedField.zero_lt_one)
          (natCastF_pos (Nat.succ_pos K)) (natCastF_le_mono (Nat.succ_le_succ ht_ge_K))
      have hC_le : 2 * (trigPowF R (n + 1) / factF (n + 1)) ≤ C * (1 / natCastF (K + 1)) := by
        have h1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hterm_le (le_of_lt two_pos)
        have h2 : 2 * ((trigPowF R N0 / factF N0) / natCastF (t + 1)) = C * (1 / natCastF (t + 1)) := by
          rw [div_eq_mul_inv (trigPowF R N0 / factF N0), div_eq_mul_inv 1, one_mul, ← mul_assoc]
        rw [h2] at h1
        exact _root_.AxiomaticCircuits.hyst_le_trans h1 (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hinv_le hC_nn)
      have hC_lt : C * (1 / natCastF (K + 1)) < ε := by
        have h1 : C * (1 / natCastF (K + 1)) ≤ (C + 1) * (1 / natCastF (K + 1)) :=
          _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right
            (le_of_lt (by
              have h : C + (0 : F) < C + 1 := _root_.AxiomaticCircuits.OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) C
              rw [add_zero] at h; exact h))
            (le_of_lt (div_pos OrderedField.zero_lt_one (natCastF_pos (Nat.succ_pos K))))
        have h2 : (C + 1) * (1 / natCastF (K + 1)) < (C + 1) * (ε / (C + 1)) :=
          _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hK hCp
        rw [mul_comm (C + 1) (ε / (C + 1)), div_mul_cancel _ (ne_of_gt hCp)] at h2
        exact _root_.AxiomaticCircuits.ord_lt_of_le_of_lt h1 h2
      exact ⟨hneg_lt, _root_.AxiomaticCircuits.ord_lt_of_le_of_lt (_root_.AxiomaticCircuits.hyst_le_trans htail hC_le) hC_lt⟩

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
      _root_.AxiomaticCircuits.hyst_le_trans hN0 (natCastF_le_mono (Nat.le_succ N0))
    let C : F := 2 * (trigPowF R N0 / factF N0)
    have hC_nn : (0 : F) ≤ C :=
      mul_nonneg (le_of_lt two_pos) (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hR N0) (factF_pos N0))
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
            _root_.AxiomaticCircuits.hyst_le_trans hN0' (natCastF_le_mono (Nat.succ_le_succ hge_N0))
          have htail := expTail_le_two_mul_term hR hN_cond hlt
          let t : Nat := a + 1 - N0
          have ht_eq : N0 + t = a + 1 :=
            _root_.AxiomaticCircuits.z_nat_add_sub_cancel' (Nat.le_trans hge_N0 (Nat.le_succ a))
          have hterm_le : trigPowF R (a + 1) / factF (a + 1) ≤
              (trigPowF R N0 / factF N0) / natCastF (t + 1) := by
            rw [← ht_eq]; exact powF_div_factF_bound_by_inv hR N0 t hN0'
          have ht_ge_K : K ≤ t :=
            ct_nat_le_sub_of_add_le' (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_trans ha (Nat.le_succ a)))
          have hinv_le : (1 : F) / natCastF (t + 1) ≤ 1 / natCastF (K + 1) :=
            _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (le_of_lt OrderedField.zero_lt_one)
              (natCastF_pos (Nat.succ_pos K)) (natCastF_le_mono (Nat.succ_le_succ ht_ge_K))
          have hC_le : 2 * (trigPowF R (a + 1) / factF (a + 1)) ≤ C * (1 / natCastF (K + 1)) := by
            have h1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hterm_le (le_of_lt two_pos)
            have h2 : 2 * ((trigPowF R N0 / factF N0) / natCastF (t + 1)) = C * (1 / natCastF (t + 1)) := by
              rw [div_eq_mul_inv (trigPowF R N0 / factF N0), div_eq_mul_inv 1, one_mul, ← mul_assoc]
            rw [h2] at h1
            exact _root_.AxiomaticCircuits.hyst_le_trans h1 (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hinv_le hC_nn)
          have hC_lt : C * (1 / natCastF (K + 1)) < ε := by
            have h1 : C * (1 / natCastF (K + 1)) ≤ (C + 1) * (1 / natCastF (K + 1)) :=
              _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right
                (le_of_lt (by
                  have h : C + (0 : F) < C + 1 := _root_.AxiomaticCircuits.OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) C
                  rw [add_zero] at h; exact h))
                (le_of_lt (div_pos OrderedField.zero_lt_one (natCastF_pos (Nat.succ_pos K))))
            have h2 : (C + 1) * (1 / natCastF (K + 1)) < (C + 1) * (ε / (C + 1)) :=
              _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hK hCp
            rw [mul_comm (C + 1) (ε / (C + 1)), div_mul_cancel _ (ne_of_gt hCp)] at h2
            exact _root_.AxiomaticCircuits.ord_lt_of_le_of_lt h1 h2
          exact _root_.AxiomaticCircuits.ord_lt_of_le_of_lt (_root_.AxiomaticCircuits.hyst_le_trans htail hC_le) hC_lt
      refine ⟨N0 + K + 1, fun m n hm hn => ?_⟩
      cases Nat.le_total m n with
      | inl hmn =>
        have hlt := hbound_pair m n hm hmn
        have hnn : (0 : F) ≤ trigExpTaylor R n - trigExpTaylor R m := by
          have := _root_.AxiomaticCircuits.ord_add_le_add_right (expTaylor_mono hR hmn) (-trigExpTaylor R m)
          rw [add_neg_cancel, ← sub_eq_add_neg] at this; exact this
        have hneg : trigExpTaylor R m - trigExpTaylor R n = -(trigExpTaylor R n - trigExpTaylor R m) := by
          rw [neg_sub]
        rw [hneg]
        exact ⟨_root_.AxiomaticCircuits.ord_neg_lt_neg hlt, _root_.AxiomaticCircuits.ord_lt_of_le_of_lt (_root_.AxiomaticCircuits.pvPn_neg_nonpos_of_nonneg hnn) hε⟩
      | inr hnm =>
        have hlt := hbound_pair n m hn hnm
        have hnn : (0 : F) ≤ trigExpTaylor R m - trigExpTaylor R n := by
          have := _root_.AxiomaticCircuits.ord_add_le_add_right (expTaylor_mono hR hnm) (-trigExpTaylor R n)
          rw [add_neg_cancel, ← sub_eq_add_neg] at this; exact this
        exact ⟨_root_.AxiomaticCircuits.ord_lt_of_lt_of_le (_root_.AxiomaticCircuits.shared_284_p08_neg_lt_zero_of_pos hε) hnn, hlt⟩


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
      exact ctSum_two_sided (fun j _ => (_root_.AxiomaticCircuits.cexpTerm_norm_bound hR hθ (n + 1 + j)).1)
    · have hrew : (cexpImagTaylor θ m).im - (cexpImagTaylor θ n).im =
          ctSum (fun j => (cexpTerm θ (n + 1 + j)).im) (m - (n + 1)) := by
        change (ctSumC (cexpTerm θ) m).im - (ctSumC (cexpTerm θ) n).im = _
        rw [ctSumC_im, ctSumC_im]
        exact ctSum_shift_split (fun k => (cexpTerm θ k).im) n m hlt
      rw [hrew, hE_eq]
      exact ctSum_two_sided (fun j _ => (_root_.AxiomaticCircuits.cexpTerm_norm_bound hR hθ (n + 1 + j)).2)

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
          _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (_root_.AxiomaticCircuits.ord_neg_lt_neg he) hb.1
        have h2 : (cexpImagTaylor θ (2 * n + 1)).re - (cexpImagTaylor θ (2 * m + 1)).re < ε :=
          _root_.AxiomaticCircuits.ord_lt_of_le_of_lt hb.2 he
        rw [← neg_sub (cexpImagTaylor θ (2 * n + 1)).re]
        exact ⟨_root_.AxiomaticCircuits.ord_neg_lt_neg h2, by have := _root_.AxiomaticCircuits.ord_neg_lt_neg h1; rw [neg_neg] at this; exact this⟩
      | inr hle =>
        have hb := (ct_cexpImagTaylor_diff_bound (natCastF_nonneg R) hθ hle).1
        have he := (hN (2 * m + 1) (2 * n + 1) hm' hn').2
        exact ⟨_root_.AxiomaticCircuits.ord_lt_of_lt_of_le (_root_.AxiomaticCircuits.ord_neg_lt_neg he) hb.1, _root_.AxiomaticCircuits.ord_lt_of_le_of_lt hb.2 he⟩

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
          _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (_root_.AxiomaticCircuits.ord_neg_lt_neg he) hb.1
        have h2 : (cexpImagTaylor θ (2 * n + 1)).im - (cexpImagTaylor θ (2 * m + 1)).im < ε :=
          _root_.AxiomaticCircuits.ord_lt_of_le_of_lt hb.2 he
        rw [← neg_sub (cexpImagTaylor θ (2 * n + 1)).im]
        exact ⟨_root_.AxiomaticCircuits.ord_neg_lt_neg h2, by have := _root_.AxiomaticCircuits.ord_neg_lt_neg h1; rw [neg_neg] at this; exact this⟩
      | inr hle =>
        have hb := (ct_cexpImagTaylor_diff_bound (natCastF_nonneg R) hθ hle).2
        have he := (hN (2 * m + 1) (2 * n + 1) hm' hn').2
        exact ⟨_root_.AxiomaticCircuits.ord_lt_of_lt_of_le (_root_.AxiomaticCircuits.ord_neg_lt_neg he) hb.1, _root_.AxiomaticCircuits.ord_lt_of_le_of_lt hb.2 he⟩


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
        have hpow := _root_.AxiomaticCircuits.powF_two_sided (natCastF_nonneg R) hu (2 * j)
        have hfact_le : factF (F := F) (2 * j) ≤ factF (2 * j + 1) :=
          natCastF_le_mono (by
            change factNat (2 * j) ≤ (2 * j + 1) * factNat (2 * j)
            have h1 : 1 * factNat (2 * j) ≤ (2 * j + 1) * factNat (2 * j) :=
              Nat.mul_le_mul_right _ (Nat.succ_pos _)
            rw [Nat.one_mul] at h1; exact h1)
        have hdiv : trigPowF (natCastF R) (2 * j) / factF (2 * j + 1) ≤
            trigPowF (natCastF R) (2 * j) / factF (2 * j) :=
          _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (powF_nonneg (natCastF_nonneg R) _) (factF_pos _) hfact_le
        have hs1 : -(trigPowF (natCastF R) (2 * j) / factF (2 * j + 1)) ≤ sincTerm u j ∧
            sincTerm u j ≤ trigPowF (natCastF R) (2 * j) / factF (2 * j + 1) := by
          change _ ≤ trigPowF (-1) j * (trigPowF u (2 * j) / factF (2 * j + 1)) ∧ _
          have hq : -(trigPowF (natCastF R) (2 * j) / factF (2 * j + 1)) ≤
              trigPowF u (2 * j) / factF (2 * j + 1) ∧
              trigPowF u (2 * j) / factF (2 * j + 1) ≤
              trigPowF (natCastF R) (2 * j) / factF (2 * j + 1) := by
            have hinv : (0 : F) ≤ inv (factF (2 * j + 1)) := le_of_lt (inv_pos (factF_pos _))
            constructor
            · rw [← _root_.AxiomaticCircuits.ord_neg_div, div_eq_mul_inv, div_eq_mul_inv]
              exact _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hpow.1 hinv
            · rw [div_eq_mul_inv, div_eq_mul_inv]
              exact _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hpow.2 hinv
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
            exact ⟨_root_.AxiomaticCircuits.hyst_neg_le_neg hq.2, by have := _root_.AxiomaticCircuits.hyst_neg_le_neg hq.1; rw [neg_neg] at this; exact this⟩
        exact ⟨_root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.hyst_neg_le_neg hdiv) hs1.1, _root_.AxiomaticCircuits.hyst_le_trans hs1.2 hdiv⟩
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
              _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg (natCastF_nonneg R) _) (factF_pos _)
            have heven_le : ∀ r : Nat,
                ctSum (fun j => g (2 * a + 2 + 2 * j)) r ≤
                ctSum (fun j => g (2 * a + 1 + j)) (2 * r + 1) := by
              intro r
              induction r with
              | zero =>
                change g (2 * a + 2) ≤ g (2 * a + 1) + g (2 * a + 2)
                have := _root_.AxiomaticCircuits.ord_add_le_add_right (hg_nn (2 * a + 1)) (g (2 * a + 2))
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
                have h1 := _root_.AxiomaticCircuits.ord_add_le_add_right ih (g (2 * a + 1 + ((2 * r' + 1) + 1 + 1)))
                have h2 : ctSum (fun j => g (2 * a + 1 + j)) (2 * r' + 1) ≤
                    ctSum (fun j => g (2 * a + 1 + j)) (2 * r' + 1) +
                    g (2 * a + 1 + ((2 * r' + 1) + 1)) := by
                  have := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (hg_nn (2 * a + 1 + ((2 * r' + 1) + 1)))
                    (ctSum (fun j => g (2 * a + 1 + j)) (2 * r' + 1))
                  rw [add_zero] at this; exact this
                exact _root_.AxiomaticCircuits.hyst_le_trans h1 (_root_.AxiomaticCircuits.ord_add_le_add_right h2 _)
            have hidx_eq : ∀ j, 2 * (a + 1 + j) = 2 * a + 2 + 2 * j := fun j => by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
            have heq_sum : ctSum (fun j => g (2 * (a + 1 + j))) (b - (a + 1)) =
                ctSum (fun j => g (2 * a + 2 + 2 * j)) (b - (a + 1)) :=
              ctSum_congr (fun j _ => by rw [hidx_eq j])
            have hlen : 2 * (b - (a + 1)) + 1 = 2 * b - (2 * a + 1) := by
              have h1 : (2 * b - (2 * a + 1)) + (2 * a + 1) = 2 * b :=
                _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos 1)))
              have h2 : (2 * (b - (a + 1)) + 1) + (2 * a + 1) = 2 * b := by
                have hb_sub : (b - (a + 1)) + (a + 1) = b := _root_.AxiomaticCircuits.nat_sub_add_cancel hlt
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
          exact ⟨_root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.hyst_neg_le_neg hsub_le) hle2, _root_.AxiomaticCircuits.hyst_le_trans hle1 hsub_le⟩
      have hm2 : N ≤ 2 * m := Nat.le_trans hm (by rw [Nat.two_mul]; exact Nat.le_add_right m m)
      have hn2 : N ≤ 2 * n := Nat.le_trans hn (by rw [Nat.two_mul]; exact Nat.le_add_right n n)
      cases Nat.le_total m n with
      | inl hle =>
        have hb := hdiff_le m n hm hle
        have he := (hN (2 * n) (2 * m) hn2 hm2).2
        have h1 : -ε < sincTaylor u n - sincTaylor u m :=
          _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (_root_.AxiomaticCircuits.ord_neg_lt_neg he) hb.1
        have h2 : sincTaylor u n - sincTaylor u m < ε :=
          _root_.AxiomaticCircuits.ord_lt_of_le_of_lt hb.2 he
        rw [← neg_sub (sincTaylor u n)]
        exact ⟨_root_.AxiomaticCircuits.ord_neg_lt_neg h2, by have := _root_.AxiomaticCircuits.ord_neg_lt_neg h1; rw [neg_neg] at this; exact this⟩
      | inr hle =>
        have hb := hdiff_le n m hn hle
        have he := (hN (2 * m) (2 * n) hm2 hn2).2
        exact ⟨_root_.AxiomaticCircuits.ord_lt_of_lt_of_le (_root_.AxiomaticCircuits.ord_neg_lt_neg he) hb.1, _root_.AxiomaticCircuits.ord_lt_of_le_of_lt hb.2 he⟩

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
      have := _root_.AxiomaticCircuits.OrderedField.add_lt_add_left hlt 1
      rw [add_comm 1 (sq (sinTaylor θ M) + sq (cosTaylor θ M) - 1), sub_add_cancel] at this
      exact this
    constructor
    · have hle : sq (sinTaylor θ M) ≤ sq (sinTaylor θ M) + sq (cosTaylor θ M) := by
        have := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (sq_nonneg (cosTaylor θ M)) (sq (sinTaylor θ M))
        rw [add_zero] at this; exact this
      exact _root_.AxiomaticCircuits.ord_lt_of_le_of_lt hle hsum
    · have hle : sq (cosTaylor θ M) ≤ sq (sinTaylor θ M) + sq (cosTaylor θ M) := by
        have := _root_.AxiomaticCircuits.ord_add_le_add_right (sq_nonneg (sinTaylor θ M)) (sq (cosTaylor θ M))
        rw [zero_add] at this; exact this
      exact _root_.AxiomaticCircuits.ord_lt_of_le_of_lt hle hsum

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




private theorem ct_natCastF_rat_eq : ∀ n : Nat,
    natCastF (F := FieldLeanRat) n = ratOfNat n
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
      rw [_root_.AxiomaticCircuits.shared_81_ct_int_mul_one, _root_.AxiomaticCircuits.shared_81_ct_int_mul_one]; rfl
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
    have hd : (m + 1) + (n - (m + 1)) = n := _root_.AxiomaticCircuits.z_nat_add_sub_cancel' h
    have heq : Int.subNatNat n (m + 1) = Int.ofNat (n - (m + 1)) := by
      unfold Int.subNatNat
      rw [← hd]
      have hz1 : ((m + 1) + (n - (m + 1))) - (m + 1) = n - (m + 1) :=
        _root_.FieldLean.Core.shared_976_spec14_add_sub_cancel_left_za (m + 1) (n - (m + 1))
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
        rw [_root_.AxiomaticCircuits.shared_81_ct_int_mul_one]
        exact congrArg Int.ofNat heq
      | inr hlt =>
        apply Or.inl
        change Int.ofNat k * (1 : Int) < Int.ofNat k * Int.ofNat rden
        rw [_root_.AxiomaticCircuits.shared_81_ct_int_mul_one]
        exact hint_ofNat_lt_ofNat hlt
    | negSucc k =>
      intro rgcd
      refine ⟨0, Or.inl ?_⟩
      change Int.negSucc k * (1 : Int) < (0 : Int) * Int.ofNat rden
      rw [_root_.AxiomaticCircuits.shared_81_ct_int_mul_one, _root_.AxiomaticCircuits.shared_359_fl_int_zero_mul]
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
    _root_.AxiomaticCircuits.hyst_le_trans hq2_le (ct_mul_le_mul_nonneg (le_of_lt two_pos) (le_of_lt two_pos) hd1 hd2)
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
    have := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hprod (le_of_lt (inv_pos hpos_d))
    rw [mul_inv_cancel (ne_of_gt hpos_d), ← div_eq_mul_inv] at this
    exact this
  rw [hpow, hfact]
  have hrew : (trigPowF q (2 * j) * sq q) / (factF (2 * j) * (natCastF (2 * j + 1) * natCastF (2 * j + 2))) =
      (trigPowF q (2 * j) / factF (2 * j)) * (sq q / (natCastF (2 * j + 1) * natCastF (2 * j + 2))) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    rw [_root_.AxiomaticCircuits.shared_701_inv_mul (ne_of_gt (factF_pos (2 * j))) (ne_of_gt hpos_d)]
    exact mul_mul_mul_comm _ _ _ _
  rw [hrew]
  have hnn := _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hq0 (2 * j)) (factF_pos (2 * j))
  have h := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hfrac hnn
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
    _root_.AxiomaticCircuits.hyst_le_trans hq2_le (ct_mul_le_mul_nonneg (le_of_lt two_pos) (le_of_lt two_pos) hd1 hd2)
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
    have := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hprod (le_of_lt (inv_pos hpos_d))
    rw [mul_inv_cancel (ne_of_gt hpos_d), ← div_eq_mul_inv] at this
    exact this
  rw [hpow, hfact]
  have hrew : (trigPowF q (2 * j + 1) * sq q) / (factF (2 * j + 1) * (natCastF (2 * j + 2) * natCastF (2 * j + 3))) =
      (trigPowF q (2 * j + 1) / factF (2 * j + 1)) * (sq q / (natCastF (2 * j + 2) * natCastF (2 * j + 3))) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    rw [_root_.AxiomaticCircuits.shared_701_inv_mul (ne_of_gt (factF_pos (2 * j + 1))) (ne_of_gt hpos_d)]
    exact mul_mul_mul_comm _ _ _ _
  rw [hrew]
  have hnn := _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hq0 (2 * j + 1)) (factF_pos (2 * j + 1))
  have h := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hfrac hnn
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
          _root_.AxiomaticCircuits.hyst_le_trans hsub.2 (hdec m hm)
        have h1 := _root_.AxiomaticCircuits.ord_add_le_add_right hle (-ctSum (fun j => trigPowF (-1 : F) j * a (m + 1 + j)) k')
        rw [add_neg_cancel, ← sub_eq_add_neg] at h1
        exact h1
      · have h1 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (_root_.AxiomaticCircuits.pvPn_neg_nonpos_of_nonneg hsub.1) (a m)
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
      (fun r => _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hq0 _) (factF_pos _))
      (fun r hr => cosMag_step_le hq0 hq2 (Nat.le_trans hk (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_left k k) (Nat.le_trans (Nat.le_succ (2 * k)) hr))))
      (M - (2 * k + 1))).1
    have hle0 : cosTaylor q M - cosTaylor q (2 * k) ≤ 0 := by
      rw [hsub]; exact _root_.AxiomaticCircuits.pvPn_neg_nonpos_of_nonneg hnn
    have h := _root_.AxiomaticCircuits.ord_add_le_add_right hle0 (cosTaylor q (2 * k))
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
      (fun r => _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hq0 _) (factF_pos _))
      (fun r hr => cosMag_step_le hq0 hq2 (Nat.le_trans (Nat.le_add_left 1 (2 * k + 1)) hr))
      (M - (2 * k + 2))).1
    have hge0 : (0 : F) ≤ cosTaylor q M - cosTaylor q (2 * k + 1) := by
      rw [hsub]; exact hnn
    have h := _root_.AxiomaticCircuits.ord_add_le_add_right hge0 (cosTaylor q (2 * k + 1))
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
      (fun r => _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg hq0 _) (factF_pos _))
      (fun r _ => sinMag_step_le hq0 hq2 r)
      (M - (2 * k + 2))).1
    have hge0 : (0 : F) ≤ sinTaylor q M - sinTaylor q (2 * k + 1) := by
      rw [hsub]; exact hnn
    have h := _root_.AxiomaticCircuits.ord_add_le_add_right hge0 (sinTaylor q (2 * k + 1))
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
  exact _root_.AxiomaticCircuits.ord_lt_of_lt_of_le h0 h1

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
    exact (_root_.AxiomaticCircuits.ord_div_one 1).symm
  | k + 1 => by
    have hbk : trigPowF b k ≠ 0 := by
      induction k with
      | zero => exact ne_of_gt OrderedField.zero_lt_one
      | succ k' ih => exact mul_ne_zero ih hb
    rw [powF_succ, powF_succ, powF_succ, powF_div_eq a b hb k, (fun {_dx0} [_dx1 : _] {_dx2} {_dx3} {_dx4} {_dx5} _dx6 _dx7 => @_root_.AxiomaticCircuits.ord_div_eq_div_mul_div _dx0 _dx1 _dx2 _dx3 _dx4 _dx5 _dx6 _dx7) hbk hb]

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
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← _root_.AxiomaticCircuits.shared_701_inv_mul hqk_ne hfk_ne, ← div_eq_mul_inv]
  rw [hdiv2]
  have hpowN : q ^ N = q ^ k * q ^ rem := by rw [← hk]; exact _root_.FieldLean.Core.shared_155_ct_nat_pow_add q k rem
  have hN_split : q ^ N * factNat N = (q ^ rem * mult) * (q ^ k * factNat k) := by
    rw [hpowN, ← hf]
    calc (q ^ k * q ^ rem) * (mult * factNat k)
        = q ^ k * (q ^ rem * (mult * factNat k)) := _root_.FieldLean.Core.uNat_mul_assoc_aux _ _ _
      _ = q ^ k * ((q ^ rem * mult) * factNat k) := by rw [_root_.FieldLean.Core.uNat_mul_assoc_aux (q ^ rem)]
      _ = (q ^ rem * mult) * (q ^ k * factNat k) := _root_.AxiomaticCircuits.shared_78_ct_nat_mul_left_comm _ _ _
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
  have hD_pos : (0 : F) < D := natCastF_pos (Nat.mul_pos (Nat.pow_pos hq) (natFact_pos 8))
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
    have h := _root_.AxiomaticCircuits.shared_819_p01_add_lt_add_right hlt_F (-natCastF (negCos4 p q))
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
  have hD_pos : (0 : F) < D := natCastF_pos (Nat.mul_pos (Nat.pow_pos hq) (natFact_pos 10))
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
    have h := _root_.AxiomaticCircuits.shared_819_p01_add_lt_add_right hlt_F (-natCastF (negCos5 p q))
    rw [add_neg_cancel, ← sub_eq_add_neg] at h
    exact h
  cases OrderedField.lt_trichotomy (cosTaylor x 5) 0 with
  | inl hlt =>
    have hneg : cosTaylor x 5 * D < 0 := by
      have hm := OrderedField.mul_pos (neg_pos_of_neg hlt) hD_pos
      rw [neg_mul] at hm
      have h2 := _root_.AxiomaticCircuits.ord_neg_lt_neg hm; rw [neg_neg] at h2; change cosTaylor x 5 * D < -(0 : F) at h2; rw [neg_zero] at h2; exact h2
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
  _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (natCastF_nonneg 3) (natCastF_pos (Nat.succ_pos 1))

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
  have hm := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right h8_lt_10 (inv_pos h5)
  rw [← div_eq_mul_inv, mul_assoc, mul_inv_cancel (ne_of_gt h5), mul_one] at hm
  exact le_of_lt hm

private theorem halfPiLo0_lt_halfPiHi0 : halfPiLo0 < halfPiHi0 := by
  unfold halfPiLo0 halfPiHi0 natFrac
  have h2 : (0 : FieldLeanRat) < natCastF 2 := natCastF_pos (Nat.succ_pos 1)
  have h5 : (0 : FieldLeanRat) < natCastF 5 := natCastF_pos (Nat.succ_pos 4)
  have h15_16 : natCastF (F := FieldLeanRat) (3 * 5) < natCastF (8 * 2) :=
    natCastF_lt_mono (ct_nat_lt_of_sub_eq_succ (k := 0) rfl)
  rw [natCastF_mul, natCastF_mul] at h15_16
  have hm1 := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right h15_16 (inv_pos h5)
  rw [mul_assoc (natCastF 3), mul_inv_cancel (ne_of_gt h5), mul_one,
      mul_comm (natCastF 8) (natCastF 2), mul_assoc (natCastF 2), ← div_eq_mul_inv] at hm1
  have hm2 := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hm1 (inv_pos h2)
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

/-! ### Quantitative `FieldLeanRat` Lipschitz Bounds for `cosTaylor`, `sinTaylor`, `sincTaylor` -/

private theorem ct_ratAbs_le_of_two_sided {a b : FieldLeanRat}
    (h1 : -b ≤ a) (h2 : a ≤ b) : ratAbs a ≤ b := by
  unfold ratAbs
  cases instDecidableLtFieldLeanRat a 0 with
  | isTrue _ =>
    have := _root_.AxiomaticCircuits.hyst_neg_le_neg h1
    rw [neg_neg] at this
    exact this
  | isFalse _ => exact h2

private theorem ct_ratAbs_trigPowF {a : FieldLeanRat} :
    ∀ m : Nat, ratAbs (trigPowF a m) = trigPowF (ratAbs a) m
  | 0 => by
    change ratAbs (1 : FieldLeanRat) = 1
    exact ratAbs_of_nonneg (le_of_lt OrderedField.zero_lt_one)
  | m + 1 => by
    change ratAbs (trigPowF a m * a) = trigPowF (ratAbs a) m * ratAbs a
    rw [ratAbs_mul, ct_ratAbs_trigPowF m]

private theorem ct_ratAbs_trigPowF_NegOne :
    ∀ m : Nat, ratAbs (trigPowF (-1 : FieldLeanRat) m) = 1
  | 0 => ratAbs_of_nonneg (le_of_lt OrderedField.zero_lt_one)
  | m + 1 => by
    change ratAbs (trigPowF (-1 : FieldLeanRat) m * (-1)) = 1
    rw [ratAbs_mul, ct_ratAbs_trigPowF_NegOne m, one_mul, ratAbs_neg]
    exact ratAbs_of_nonneg (le_of_lt OrderedField.zero_lt_one)

private theorem ct_mul_le_mul_rat {a b c d : FieldLeanRat}
    (hac : a ≤ c) (hbd : b ≤ d) (hb : (0 : FieldLeanRat) ≤ b) (hc : (0 : FieldLeanRat) ≤ c) :
    a * b ≤ c * d :=
  _root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hac hb) (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hbd hc)

private theorem ct_trigPowF_lip {R a b : FieldLeanRat}
    (hR : (0 : FieldLeanRat) ≤ R) (ha : ratAbs a ≤ R) (hb : ratAbs b ≤ R) :
    ∀ m : Nat,
      ratAbs (trigPowF a (m + 1) - trigPowF b (m + 1)) ≤
        (natCastF (m + 1) * trigPowF R m) * ratAbs (a - b)
  | 0 => by
    change ratAbs ((1 : FieldLeanRat) * a - (1 : FieldLeanRat) * b) ≤
      (natCastF (F := FieldLeanRat) 1 * 1) * ratAbs (a - b)
    have h1 : natCastF (F := FieldLeanRat) 1 * 1 = 1 := by rw [natCastF_one, mul_one]
    rw [one_mul a, one_mul b, h1, one_mul (ratAbs (a - b))]
    exact le_refl (ratAbs (a - b))
  | m + 1 => by
    have ih := ct_trigPowF_lip hR ha hb m
    have hsplit : trigPowF a (m + 2) - trigPowF b (m + 2) =
        trigPowF a (m + 1) * (a - b) + (trigPowF a (m + 1) - trigPowF b (m + 1)) * b := by
      change trigPowF a (m + 1) * a - trigPowF b (m + 1) * b = _
      rw [mul_sub, sub_mul, sub_eq_add_neg (trigPowF a (m + 1) * a) (trigPowF a (m + 1) * b),
          sub_eq_add_neg (trigPowF a (m + 1) * b) (trigPowF b (m + 1) * b),
          add_assoc (trigPowF a (m + 1) * a), ← add_assoc (-(trigPowF a (m + 1) * b)),
          neg_add_cancel, zero_add, ← sub_eq_add_neg]
    rw [hsplit]
    have htri := ratAbs_add_le (trigPowF a (m + 1) * (a - b))
      ((trigPowF a (m + 1) - trigPowF b (m + 1)) * b)
    have hpow_le : ∀ x : FieldLeanRat, ratAbs x ≤ R → ∀ k : Nat, trigPowF (ratAbs x) k ≤ trigPowF R k := by
      intro x hx k
      induction k with
      | zero => exact le_refl 1
      | succ k' ihk =>
        change trigPowF (ratAbs x) k' * ratAbs x ≤ trigPowF R k' * R
        exact ct_mul_le_mul_rat ihk hx (ratAbs_nonneg x) (powF_nonneg hR k')
    have ht1 : ratAbs (trigPowF a (m + 1) * (a - b)) ≤ trigPowF R (m + 1) * ratAbs (a - b) := by
      rw [ratAbs_mul, ct_ratAbs_trigPowF]
      exact _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right (hpow_le a ha (m + 1)) (ratAbs_nonneg _)
    have ht2 : ratAbs ((trigPowF a (m + 1) - trigPowF b (m + 1)) * b) ≤
        ((natCastF (m + 1) * trigPowF R m) * R) * ratAbs (a - b) := by
      rw [ratAbs_mul]
      have h1 := ct_mul_le_mul_rat ih hb (ratAbs_nonneg b)
        (mul_nonneg (mul_nonneg (natCastF_nonneg (m + 1)) (powF_nonneg hR m)) (ratAbs_nonneg _))
      have hrew : ((natCastF (m + 1) * trigPowF R m) * ratAbs (a - b)) * R =
          ((natCastF (m + 1) * trigPowF R m) * R) * ratAbs (a - b) := by
        rw [mul_assoc (natCastF (m + 1) * trigPowF R m), mul_comm (ratAbs (a - b)) R, ← mul_assoc]
      rwa [hrew] at h1
    have hcomb : trigPowF R (m + 1) * ratAbs (a - b) +
        ((natCastF (m + 1) * trigPowF R m) * R) * ratAbs (a - b) =
        (natCastF (m + 2) * trigPowF R (m + 1)) * ratAbs (a - b) := by
      rw [mul_assoc (natCastF (m + 1)) (trigPowF R m) R, ← powF_succ, ← add_mul]
      congr 1
      have h1 : trigPowF R (m + 1) + natCastF (m + 1) * trigPowF R (m + 1) =
          (natCastF (m + 1) + 1) * trigPowF R (m + 1) := by
        rw [add_mul, one_mul, add_comm]
      rw [h1, ← natCastF_succ]
    exact _root_.AxiomaticCircuits.hyst_le_trans htri (by rw [← hcomb]; exact _root_.AxiomaticCircuits.hyst_add_le_add ht1 ht2)

private theorem ct_pow_div_fact_lip {R a b : FieldLeanRat}
    (hR : (0 : FieldLeanRat) ≤ R) (ha : ratAbs a ≤ R) (hb : ratAbs b ≤ R) (m : Nat) :
    ratAbs (trigPowF a (m + 1) / factF (m + 1) - trigPowF b (m + 1) / factF (m + 1)) ≤
      (trigPowF R m / factF m) * ratAbs (a - b) := by
  have hf_pos : (0 : FieldLeanRat) < factF (m + 1) := factF_pos (m + 1)
  have hsub : trigPowF a (m + 1) / factF (m + 1) - trigPowF b (m + 1) / factF (m + 1) =
      (trigPowF a (m + 1) - trigPowF b (m + 1)) * inv (factF (m + 1)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]
  rw [hsub, ratAbs_mul, ratAbs_of_nonneg (le_of_lt (inv_pos hf_pos))]
  have h1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right (ct_trigPowF_lip hR ha hb m) (le_of_lt (inv_pos hf_pos))
  have hcancel : ((natCastF (F := FieldLeanRat) (m + 1) * trigPowF R m) * ratAbs (a - b)) *
      inv (factF (m + 1)) = (trigPowF R m / factF m) * ratAbs (a - b) := by
    have hfs : factF (F := FieldLeanRat) (m + 1) = natCastF (m + 1) * factF m := factF_succ m
    have hm1_ne : natCastF (F := FieldLeanRat) (m + 1) ≠ 0 := ne_of_gt (natCastF_pos (Nat.succ_pos m))
    have hfm_ne : factF (F := FieldLeanRat) m ≠ 0 := factF_ne_zero m
    rw [hfs, _root_.AxiomaticCircuits.shared_701_inv_mul hm1_ne hfm_ne,
        mul_comm ((natCastF (m + 1) * trigPowF R m) * ratAbs (a - b)),
        ← mul_assoc, ← mul_assoc, mul_assoc (inv (natCastF (m + 1))) (inv (factF m)) (natCastF (m + 1)),
        mul_comm (inv (factF m)) (natCastF (m + 1)),
        ← mul_assoc (inv (natCastF (m + 1))), inv_mul_cancel hm1_ne, one_mul,
        mul_comm (inv (factF m)) (trigPowF R m), ← div_eq_mul_inv]
  rwa [hcancel] at h1

theorem realCosTaylor_lip {R a b : FieldLeanRat}
    (hR : (0 : FieldLeanRat) ≤ R) (ha : ratAbs a ≤ R) (hb : ratAbs b ≤ R) :
    ∀ M : Nat, ratAbs (cosTaylor a M - cosTaylor b M) ≤ trigExpTaylor R (2 * M) * ratAbs (a - b)
  | 0 => by
    change ratAbs (cosTerm a 0 - cosTerm b 0) ≤ (trigPowF R 0 / factF 0) * ratAbs (a - b)
    have h0 : ∀ x : FieldLeanRat, cosTerm x 0 = 1 := fun x => by
      change 1 * (1 / factF 0) = 1
      rw [one_mul, show factF (F := FieldLeanRat) 0 = 1 from natCastF_one, _root_.AxiomaticCircuits.ord_div_one]
    rw [h0 a, h0 b, sub_self, ratAbs_zero]
    exact mul_nonneg (ct_two_mul_term_nonneg hR 0) (ratAbs_nonneg _)
  | M + 1 => by
    have ih := realCosTaylor_lip hR ha hb M
    have hsplit : cosTaylor a (M + 1) - cosTaylor b (M + 1) =
        (cosTaylor a M - cosTaylor b M) + (cosTerm a (M + 1) - cosTerm b (M + 1)) := by
      change (cosTaylor a M + cosTerm a (M + 1)) - (cosTaylor b M + cosTerm b (M + 1)) = _
      rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [hsplit]
    have htri := ratAbs_add_le (cosTaylor a M - cosTaylor b M) (cosTerm a (M + 1) - cosTerm b (M + 1))
    have hterm : ratAbs (cosTerm a (M + 1) - cosTerm b (M + 1)) ≤
        (trigPowF R (2 * M + 1) / factF (2 * M + 1)) * ratAbs (a - b) := by
      have hm : cosTerm a (M + 1) - cosTerm b (M + 1) =
          trigPowF (-1 : FieldLeanRat) (M + 1) *
            (trigPowF a ((2 * M + 1) + 1) / factF ((2 * M + 1) + 1) -
             trigPowF b ((2 * M + 1) + 1) / factF ((2 * M + 1) + 1)) := by
        unfold cosTerm
        rw [Nat.mul_succ, ← mul_sub]
      rw [hm, ratAbs_mul, ct_ratAbs_trigPowF_NegOne, one_mul]
      exact ct_pow_div_fact_lip hR ha hb (2 * M + 1)
    have hexp_step : trigExpTaylor R (2 * M) + trigPowF R (2 * M + 1) / factF (2 * M + 1) ≤
        trigExpTaylor R (2 * (M + 1)) := by
      rw [Nat.mul_succ]
      change trigExpTaylor R (2 * M) + trigPowF R (2 * M + 1) / factF (2 * M + 1) ≤
        (trigExpTaylor R (2 * M) + trigPowF R (2 * M + 1) / factF (2 * M + 1)) +
          trigPowF R (2 * M + 2) / factF (2 * M + 2)
      have h := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (ct_two_mul_term_nonneg hR (2 * M + 2))
        (trigExpTaylor R (2 * M) + trigPowF R (2 * M + 1) / factF (2 * M + 1))
      rwa [add_zero] at h
    have hsum := _root_.AxiomaticCircuits.hyst_add_le_add ih hterm
    rw [← add_mul] at hsum
    exact _root_.AxiomaticCircuits.hyst_le_trans htri (_root_.AxiomaticCircuits.hyst_le_trans hsum (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hexp_step (ratAbs_nonneg _)))
theorem realSinTaylor_lip {R a b : FieldLeanRat}
    (hR : (0 : FieldLeanRat) ≤ R) (ha : ratAbs a ≤ R) (hb : ratAbs b ≤ R) :
    ∀ M : Nat, ratAbs (sinTaylor a M - sinTaylor b M) ≤ trigExpTaylor R (2 * M) * ratAbs (a - b)
  | 0 => by
    change ratAbs (sinTerm a 0 - sinTerm b 0) ≤ (trigPowF R 0 / factF 0) * ratAbs (a - b)
    have h1 := ct_pow_div_fact_lip hR ha hb 0
    have hs0 : sinTerm a 0 - sinTerm b 0 = trigPowF a 1 / factF 1 - trigPowF b 1 / factF 1 := by
      unfold sinTerm; change 1 * _ - 1 * _ = _; rw [one_mul, one_mul]
    rwa [hs0]
  | M + 1 => by
    have ih := realSinTaylor_lip hR ha hb M
    have hsplit : sinTaylor a (M + 1) - sinTaylor b (M + 1) =
        (sinTaylor a M - sinTaylor b M) + (sinTerm a (M + 1) - sinTerm b (M + 1)) := by
      change (sinTaylor a M + sinTerm a (M + 1)) - (sinTaylor b M + sinTerm b (M + 1)) = _
      rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [hsplit]
    have htri := ratAbs_add_le (sinTaylor a M - sinTaylor b M) (sinTerm a (M + 1) - sinTerm b (M + 1))
    have hterm : ratAbs (sinTerm a (M + 1) - sinTerm b (M + 1)) ≤
        (trigPowF R (2 * M + 2) / factF (2 * M + 2)) * ratAbs (a - b) := by
      have hm : sinTerm a (M + 1) - sinTerm b (M + 1) =
          trigPowF (-1 : FieldLeanRat) (M + 1) *
            (trigPowF a ((2 * M + 2) + 1) / factF ((2 * M + 2) + 1) -
             trigPowF b ((2 * M + 2) + 1) / factF ((2 * M + 2) + 1)) := by
        unfold sinTerm
        rw [Nat.mul_succ, ← mul_sub]
      rw [hm, ratAbs_mul, ct_ratAbs_trigPowF_NegOne, one_mul]
      exact ct_pow_div_fact_lip hR ha hb (2 * M + 2)
    have hexp_step : trigExpTaylor R (2 * M) + trigPowF R (2 * M + 2) / factF (2 * M + 2) ≤
        trigExpTaylor R (2 * (M + 1)) := by
      rw [Nat.mul_succ]
      change trigExpTaylor R (2 * M) + trigPowF R (2 * M + 2) / factF (2 * M + 2) ≤
        (trigExpTaylor R (2 * M) + trigPowF R (2 * M + 1) / factF (2 * M + 1)) +
          trigPowF R (2 * M + 2) / factF (2 * M + 2)
      have h := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (ct_two_mul_term_nonneg hR (2 * M + 1)) (trigExpTaylor R (2 * M))
      rw [add_zero] at h
      exact _root_.AxiomaticCircuits.ord_add_le_add_right h _
    have hsum := _root_.AxiomaticCircuits.hyst_add_le_add ih hterm
    rw [← add_mul] at hsum
    exact _root_.AxiomaticCircuits.hyst_le_trans htri (_root_.AxiomaticCircuits.hyst_le_trans hsum (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hexp_step (ratAbs_nonneg _)))
private theorem ct_sincTaylor_lip {R a b : FieldLeanRat}
    (hR : (0 : FieldLeanRat) ≤ R) (ha : ratAbs a ≤ R) (hb : ratAbs b ≤ R) :
    ∀ M : Nat, ratAbs (sincTaylor a M - sincTaylor b M) ≤ trigExpTaylor R (2 * M) * ratAbs (a - b)
  | 0 => by
    change ratAbs (sincTerm a 0 - sincTerm b 0) ≤ (trigPowF R 0 / factF 0) * ratAbs (a - b)
    have h0 : ∀ x : FieldLeanRat, sincTerm x 0 = 1 := fun x => by
      change 1 * (1 / factF 1) = 1
      have hf1 : factF (F := FieldLeanRat) 1 = 1 := by
        rw [factF_succ, natCastF_one, one_mul]; exact natCastF_one
      rw [one_mul, hf1, _root_.AxiomaticCircuits.ord_div_one]
    rw [h0 a, h0 b, sub_self, ratAbs_zero]
    exact mul_nonneg (ct_two_mul_term_nonneg hR 0) (ratAbs_nonneg _)
  | M + 1 => by
    have ih := ct_sincTaylor_lip hR ha hb M
    have hsplit : sincTaylor a (M + 1) - sincTaylor b (M + 1) =
        (sincTaylor a M - sincTaylor b M) + (sincTerm a (M + 1) - sincTerm b (M + 1)) := by
      change (sincTaylor a M + sincTerm a (M + 1)) - (sincTaylor b M + sincTerm b (M + 1)) = _
      rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [hsplit]
    have htri := ratAbs_add_le (sincTaylor a M - sincTaylor b M) (sincTerm a (M + 1) - sincTerm b (M + 1))
    have hterm : ratAbs (sincTerm a (M + 1) - sincTerm b (M + 1)) ≤
        (trigPowF R (2 * M + 1) / factF (2 * M + 1)) * ratAbs (a - b) := by
      have hm : sincTerm a (M + 1) - sincTerm b (M + 1) =
          (trigPowF (-1 : FieldLeanRat) (M + 1) * inv (natCastF (2 * M + 3))) *
            (trigPowF a ((2 * M + 1) + 1) / factF ((2 * M + 1) + 1) -
             trigPowF b ((2 * M + 1) + 1) / factF ((2 * M + 1) + 1)) := by
        unfold sincTerm
        rw [Nat.mul_succ]
        have hfs : factF (F := FieldLeanRat) (2 * M + 2 + 1) =
            natCastF (2 * M + 3) * factF (2 * M + 2) := factF_succ (2 * M + 2)
        have h1ne : natCastF (F := FieldLeanRat) (2 * M + 3) ≠ 0 :=
          ne_of_gt (natCastF_pos (Nat.succ_pos _))
        have h2ne : factF (F := FieldLeanRat) (2 * M + 2) ≠ 0 := factF_ne_zero _
        rw [div_eq_mul_inv (trigPowF a _), div_eq_mul_inv (trigPowF b _), hfs,
            _root_.AxiomaticCircuits.shared_701_inv_mul h1ne h2ne,
            ← mul_assoc (trigPowF a _), mul_comm (trigPowF a _) (inv (natCastF (2 * M + 3))),
            mul_assoc (inv (natCastF (2 * M + 3))), ← div_eq_mul_inv (trigPowF a _),
            ← mul_assoc (trigPowF b _), mul_comm (trigPowF b _) (inv (natCastF (2 * M + 3))),
            mul_assoc (inv (natCastF (2 * M + 3))), ← div_eq_mul_inv (trigPowF b _),
            ← mul_assoc (trigPowF (-1 : FieldLeanRat) (M + 1)),
            ← mul_assoc (trigPowF (-1 : FieldLeanRat) (M + 1)),
            ← mul_sub]
      rw [hm, ratAbs_mul, ratAbs_mul, ct_ratAbs_trigPowF_NegOne, one_mul]
      have hpos3 : (0 : FieldLeanRat) < natCastF (2 * M + 3) := natCastF_pos (Nat.succ_pos _)
      rw [ratAbs_of_nonneg (le_of_lt (inv_pos hpos3))]
      have hinv_le1 : inv (natCastF (F := FieldLeanRat) (2 * M + 3)) ≤ 1 := by
        have hge1 : (1 : FieldLeanRat) ≤ natCastF (2 * M + 3) := by
          rw [← natCastF_one]; exact natCastF_le_mono (Nat.succ_le_succ (Nat.zero_le _))
        have hm1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hge1 (le_of_lt (inv_pos hpos3))
        rwa [mul_one, inv_mul_cancel (ne_of_gt hpos3)] at hm1
      have h1 := ct_mul_le_mul_rat hinv_le1 (ct_pow_div_fact_lip hR ha hb (2 * M + 1))
        (ratAbs_nonneg _) (le_of_lt OrderedField.zero_lt_one)
      rwa [one_mul] at h1
    have hexp_step : trigExpTaylor R (2 * M) + trigPowF R (2 * M + 1) / factF (2 * M + 1) ≤
        trigExpTaylor R (2 * (M + 1)) := by
      rw [Nat.mul_succ]
      change trigExpTaylor R (2 * M) + trigPowF R (2 * M + 1) / factF (2 * M + 1) ≤
        (trigExpTaylor R (2 * M) + trigPowF R (2 * M + 1) / factF (2 * M + 1)) +
          trigPowF R (2 * M + 2) / factF (2 * M + 2)
      have h := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (ct_two_mul_term_nonneg hR (2 * M + 2))
        (trigExpTaylor R (2 * M) + trigPowF R (2 * M + 1) / factF (2 * M + 1))
      rwa [add_zero] at h
    have hsum := _root_.AxiomaticCircuits.hyst_add_le_add ih hterm
    rw [← add_mul] at hsum
    exact _root_.AxiomaticCircuits.hyst_le_trans htri (_root_.AxiomaticCircuits.hyst_le_trans hsum (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hexp_step (ratAbs_nonneg _)))

/-! ### Certified Fixed-Degree Bisection for `π/2 ∈ [3/2, 8/5]` & `π` -/

/-- Fixed-degree decidable bisection step on `[lo, hi] ⊆ [3/2, 8/5]` testing `0 ≤ cosTaylor mid D`. -/
def bisectFixedStep (D : Nat) (p : FieldLeanRat × FieldLeanRat) : FieldLeanRat × FieldLeanRat :=
  let mid := (p.1 + p.2) / 2
  match decLeRat 0 (cosTaylor mid D) with
  | isTrue _ => (mid, p.2)
  | isFalse _ => (p.1, mid)

/-- `k` steps of bisection of the fixed degree-`D` Taylor polynomial `cosTaylor · D` on `[3/2, 8/5]`. -/
def bisectFixed (D : Nat) : Nat → FieldLeanRat × FieldLeanRat
  | 0 => (halfPiLo0, halfPiHi0)
  | k + 1 => bisectFixedStep D (bisectFixed D k)

/-- Step-indexed bisection step testing `cosTaylor mid (2 * n + 4)`. -/
def trigBisectStep (n : Nat) (p : FieldLeanRat × FieldLeanRat) : FieldLeanRat × FieldLeanRat :=
  bisectFixedStep (2 * n + 4) p

/-- Computable rational bisection sequence narrowing onto `π/2 ∈ [3/2, 8/5]`:
    at stage `n`, performs `n` bisection steps on `cosTaylor · (2 * n + 4)`, simultaneously
    maintaining `0 ≤ cosTaylor lo_n (2 * n + 4)` and `cosTaylor hi_n (2 * n + 4) < 0`. -/
def bisectState (n : Nat) : FieldLeanRat × FieldLeanRat :=
  bisectFixed (2 * n + 4) n

/-- Constructive `π/2` sequence (`FieldLeanRat`). -/
def halfPiSeq (n : Nat) : FieldLeanRat := (bisectState n).1

/-- Constructive `π` sequence (`π = 2 · π/2`). -/
def piSeq (n : Nat) : FieldLeanRat := 2 * halfPiSeq n

private theorem bisectFixed_width (D : Nat) :
    ∀ k : Nat, (bisectFixed D k).2 - (bisectFixed D k).1 =
      (halfPiHi0 - halfPiLo0) / trigPowF (2 : FieldLeanRat) k
  | 0 => by
    change halfPiHi0 - halfPiLo0 = (halfPiHi0 - halfPiLo0) / 1
    exact (_root_.AxiomaticCircuits.ord_div_one _).symm
  | k + 1 => by
    have ih := bisectFixed_width D k
    change (bisectFixedStep D (bisectFixed D k)).2 - (bisectFixedStep D (bisectFixed D k)).1 = _
    unfold bisectFixedStep
    have hstep_eq : ∀ a b : FieldLeanRat,
        b - (a + b) / 2 = (b - a) / 2 ∧ (a + b) / 2 - a = (b - a) / 2 := by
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
      rw [mul_assoc, _root_.AxiomaticCircuits.shared_701_inv_mul (ne_of_gt (powF_pos two_pos k)) two_ne_zero]
    dsimp only
    cases decLeRat 0 (cosTaylor (((bisectFixed D k).1 + (bisectFixed D k).2) / 2) D) with
    | isTrue _ => dsimp only; rw [(hstep_eq _ _).1, ih, hdiv_pow]
    | isFalse _ => dsimp only; rw [(hstep_eq _ _).2, ih, hdiv_pow]

private theorem bisectState_width (n : Nat) :
    (bisectState n).2 - (bisectState n).1 = (halfPiHi0 - halfPiLo0) / trigPowF (2 : FieldLeanRat) n :=
  bisectFixed_width (2 * n + 4) n

private theorem bisectFixed_in_interval (D : Nat) :
    ∀ k : Nat, halfPiLo0 ≤ (bisectFixed D k).1 ∧
      (bisectFixed D k).1 ≤ (bisectFixed D k).2 ∧
      (bisectFixed D k).2 ≤ halfPiHi0
  | 0 => ⟨le_refl _, le_of_lt halfPiLo0_lt_halfPiHi0, le_refl _⟩
  | k + 1 => by
    have ⟨hlo, hab, hhi⟩ := bisectFixed_in_interval D k
    change halfPiLo0 ≤ (bisectFixedStep D (bisectFixed D k)).1 ∧
           (bisectFixedStep D (bisectFixed D k)).1 ≤ (bisectFixedStep D (bisectFixed D k)).2 ∧
           (bisectFixedStep D (bisectFixed D k)).2 ≤ halfPiHi0
    unfold bisectFixedStep
    have hlo_mid : (bisectFixed D k).1 ≤ ((bisectFixed D k).1 + (bisectFixed D k).2) / 2 := by
      have h1 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left hab (bisectFixed D k).1
      have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos (two_pos (F := FieldLeanRat))))
      rw [← div_eq_mul_inv] at h2
      have h2a : ((bisectFixed D k).1 + (bisectFixed D k).1) / 2 = (bisectFixed D k).1 := by
        rw [div_eq_mul_inv]
        have ht : (bisectFixed D k).1 + (bisectFixed D k).1 = (bisectFixed D k).1 * 2 := by
          change _ = _ * ((1 : FieldLeanRat) + 1); rw [mul_add, mul_one]
        rw [ht, mul_assoc, mul_inv_cancel two_ne_zero, mul_one]
      rwa [h2a] at h2
    have hmid_hi : ((bisectFixed D k).1 + (bisectFixed D k).2) / 2 ≤ (bisectFixed D k).2 := by
      have h1 := _root_.AxiomaticCircuits.ord_add_le_add_right hab (bisectFixed D k).2
      have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos (two_pos (F := FieldLeanRat))))
      rw [← div_eq_mul_inv] at h2
      have h2b : ((bisectFixed D k).2 + (bisectFixed D k).2) * inv 2 = (bisectFixed D k).2 := by
        have ht : (bisectFixed D k).2 + (bisectFixed D k).2 = (bisectFixed D k).2 * 2 := by
          change _ = _ * ((1 : FieldLeanRat) + 1); rw [mul_add, mul_one]
        rw [ht, mul_assoc, mul_inv_cancel two_ne_zero, mul_one]
      rwa [div_eq_mul_inv, h2b] at h2
    dsimp only
    cases decLeRat 0 (cosTaylor (((bisectFixed D k).1 + (bisectFixed D k).2) / 2) D) with
    | isTrue _ => exact ⟨_root_.AxiomaticCircuits.hyst_le_trans hlo hlo_mid, hmid_hi, hhi⟩
    | isFalse _ => exact ⟨hlo, hlo_mid, _root_.AxiomaticCircuits.hyst_le_trans hmid_hi hhi⟩

private theorem bisectFixed_signs (D : Nat)
    (hlo0 : (0 : FieldLeanRat) ≤ cosTaylor halfPiLo0 D)
    (hhi0 : cosTaylor halfPiHi0 D < 0) :
    ∀ k : Nat, (0 : FieldLeanRat) ≤ cosTaylor (bisectFixed D k).1 D ∧
      cosTaylor (bisectFixed D k).2 D < 0
  | 0 => ⟨hlo0, hhi0⟩
  | k + 1 => by
    have ⟨hlo, hhi⟩ := bisectFixed_signs D hlo0 hhi0 k
    change (0 : FieldLeanRat) ≤ cosTaylor (bisectFixedStep D (bisectFixed D k)).1 D ∧
           cosTaylor (bisectFixedStep D (bisectFixed D k)).2 D < 0
    unfold bisectFixedStep
    dsimp only
    cases decLeRat 0 (cosTaylor (((bisectFixed D k).1 + (bisectFixed D k).2) / 2) D) with
    | isTrue hpos => exact ⟨hpos, hhi⟩
    | isFalse hnot =>
      have hneg : cosTaylor (((bisectFixed D k).1 + (bisectFixed D k).2) / 2) D < 0 := by
        cases OrderedField.lt_trichotomy
          (cosTaylor (((bisectFixed D k).1 + (bisectFixed D k).2) / 2) D) 0 with
        | inl h => exact h
        | inr h =>
          cases h with
          | inl heq => exact False.elim (hnot (Or.inr heq.symm))
          | inr hp => exact False.elim (hnot (Or.inl hp))
      exact ⟨hlo, hneg⟩

private theorem ct_cosTaylor_succ {F : Type u} [OrderedField F] (x : F) (M : Nat) :
    cosTaylor x (M + 1) = cosTaylor x M + cosTerm x (M + 1) := rfl

private theorem ct_halfPiLo0_cos_nonneg (n : Nat) :
    (0 : FieldLeanRat) ≤ cosTaylor halfPiLo0 (2 * n + 4) := by
  have h0_le : (0 : FieldLeanRat) ≤ halfPiLo0 := halfPiLo0_nonneg
  have hle_2 : halfPiLo0 ≤ 2 :=
    _root_.AxiomaticCircuits.hyst_le_trans (le_of_lt halfPiLo0_lt_halfPiHi0) halfPiHi0_le_two
  cases n with
  | zero =>
    have h5 : (0 : FieldLeanRat) < cosTaylor halfPiLo0 5 := cosTaylor_three_halves_5_pos
    have h45 : cosTaylor halfPiLo0 5 ≤ cosTaylor halfPiLo0 4 := by
      rw [ct_cosTaylor_succ halfPiLo0 4, (sign_cosTerm_even halfPiLo0).2.2.2.2.2]
      have hnn : (0 : FieldLeanRat) ≤ trigPowF halfPiLo0 10 / factF 10 :=
        _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg h0_le 10) (factF_pos 10)
      have hneg : -(trigPowF halfPiLo0 10 / factF 10) ≤ 0 := _root_.AxiomaticCircuits.pvPn_neg_nonpos_of_nonneg hnn
      have h := _root_.AxiomaticCircuits.OrderedField.add_le_add_left hneg (cosTaylor halfPiLo0 4)
      rwa [add_zero] at h
    exact le_of_lt (_root_.AxiomaticCircuits.ord_lt_of_lt_of_le h5 h45)
  | succ m =>
    have h5_le : 2 * 2 + 1 ≤ 2 * (m + 1) + 4 := by
      rw [Nat.mul_succ 2 m, Nat.add_assoc (2 * m) 2 4]
      exact Nat.le_trans (Nat.le_succ 5) (Nat.le_add_left 6 (2 * m))
    exact _root_.AxiomaticCircuits.hyst_le_trans (le_of_lt cosTaylor_three_halves_5_pos)
      (cosTaylor_ge_odd_of_ge (k := 2) h0_le hle_2 h5_le)

private theorem ct_halfPiHi0_cos_neg (n : Nat) :
    cosTaylor halfPiHi0 (2 * n + 4) < 0 := by
  have h0_le : (0 : FieldLeanRat) ≤ halfPiHi0 :=
    _root_.AxiomaticCircuits.hyst_le_trans halfPiLo0_nonneg (le_of_lt halfPiLo0_lt_halfPiHi0)
  have h4_le : 2 * 2 ≤ 2 * n + 4 := Nat.le_add_left 4 (2 * n)
  exact _root_.AxiomaticCircuits.ord_lt_of_le_of_lt
    (cosTaylor_le_even_of_ge h0_le halfPiHi0_le_two (Nat.succ_le_succ (Nat.zero_le 1)) h4_le)
    cosTaylor_eight_fifths_4_neg

theorem bisectState_hi_neg (n : Nat) :
    cosTaylor (bisectState n).2 (2 * n + 4) < 0 :=
  (bisectFixed_signs (2 * n + 4) (ct_halfPiLo0_cos_nonneg n) (ct_halfPiHi0_cos_neg n) n).2

private theorem bisectState_lo_nonneg (n : Nat) :
    (0 : FieldLeanRat) ≤ cosTaylor (bisectState n).1 (2 * n + 4) :=
  (bisectFixed_signs (2 * n + 4) (ct_halfPiLo0_cos_nonneg n) (ct_halfPiHi0_cos_neg n) n).1

theorem halfPiSeq_in_interval (n : Nat) :
    halfPiLo0 ≤ halfPiSeq n ∧ halfPiSeq n ≤ halfPiHi0 := by
  have ⟨h1, h2, h3⟩ := bisectFixed_in_interval (2 * n + 4) n
  exact ⟨h1, _root_.AxiomaticCircuits.hyst_le_trans h2 h3⟩

private theorem ct_one_le_two : (1 : FieldLeanRat) ≤ 2 := by
  have h := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (le_of_lt (OrderedField.zero_lt_one (F := FieldLeanRat))) 1
  change (1 : FieldLeanRat) + 0 ≤ 1 + 1 at h
  rwa [add_zero] at h

private theorem ct_one_lt_two : (1 : FieldLeanRat) < 2 := by
  have h := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := FieldLeanRat)) 1
  change (1 : FieldLeanRat) + 0 < 1 + 1 at h
  rwa [add_zero] at h

private theorem ct_trigExpTaylor_succ {F : Type u} [OrderedField F] (x : F) (N : Nat) :
    trigExpTaylor x (N + 1) = trigExpTaylor x N + trigPowF x (N + 1) / factF (N + 1) := rfl

private theorem ct_trigExpTaylor_two_le_ten (m : Nat) :
    trigExpTaylor (2 : FieldLeanRat) m ≤ natCastF 10 := by
  have hN0 : (2 : FieldLeanRat) * 2 ≤ natCastF (3 + 1) := by
    rw [← natCastF_two, ← natCastF_mul]; exact le_refl _
  have hb := expTaylor_bounded (le_of_lt (two_pos (F := FieldLeanRat))) 3 hN0 m
  have h_term_ub : ∀ k : Nat, k ≤ 4 →
      trigPowF (2 : FieldLeanRat) k / factF k ≤ natCastF 2 := by
    intro k hk
    have hfk_pos : (0 : FieldLeanRat) < factF k := factF_pos k
    have hpow_eq : trigPowF (2 : FieldLeanRat) k = natCastF (2 ^ k) := by
      rw [← natCastF_two, ← natCastF_pow]
    have hnat : 2 ^ k ≤ 2 * factNat k := by
      cases k with
      | zero => decide
      | succ k1 =>
        cases k1 with
        | zero => decide
        | succ k2 =>
          cases k2 with
          | zero => decide
          | succ k3 =>
            cases k3 with
            | zero => decide
            | succ k4 =>
              cases k4 with
              | zero => decide
              | succ k5 =>
                exact False.elim (Nat.not_succ_le_zero k5
                  (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
                    (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)))))
    have hleF : trigPowF (2 : FieldLeanRat) k ≤ natCastF 2 * factF k := by
      rw [hpow_eq]; unfold factF; rw [← natCastF_mul]; exact natCastF_le_mono hnat
    have hm1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hleF (le_of_lt (inv_pos hfk_pos))
    rwa [← div_eq_mul_inv, mul_assoc, mul_inv_cancel (ne_of_gt hfk_pos), mul_one] at hm1
  have ht0 := h_term_ub 0 (Nat.zero_le 4)
  have ht1 := h_term_ub 1 (by decide)
  have ht2 := h_term_ub 2 (by decide)
  have ht3 := h_term_ub 3 (by decide)
  have ht4 : trigPowF (2 : FieldLeanRat) 4 / factF 4 ≤ natCastF 1 := by
    have hf4_pos : (0 : FieldLeanRat) < factF 4 := factF_pos 4
    have hpow4 : trigPowF (2 : FieldLeanRat) 4 = natCastF (2 ^ 4) := by
      rw [← natCastF_two, ← natCastF_pow]
    have hleF : trigPowF (2 : FieldLeanRat) 4 ≤ natCastF 1 * factF 4 := by
      rw [hpow4]; unfold factF; rw [← natCastF_mul]
      exact natCastF_le_mono (by decide : 2 ^ 4 ≤ 1 * factNat 4)
    have hm1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hleF (le_of_lt (inv_pos hf4_pos))
    rwa [← div_eq_mul_inv, mul_assoc, mul_inv_cancel (ne_of_gt hf4_pos), mul_one] at hm1
  have hexp3 : trigExpTaylor (2 : FieldLeanRat) 3 ≤ natCastF 8 := by
    rw [ct_trigExpTaylor_succ, ct_trigExpTaylor_succ, ct_trigExpTaylor_succ]
    change (trigPowF 2 0 / factF 0 + trigPowF 2 1 / factF 1 + trigPowF 2 2 / factF 2) +
      trigPowF 2 3 / factF 3 ≤ natCastF 8
    have hs := _root_.AxiomaticCircuits.hyst_add_le_add (_root_.AxiomaticCircuits.hyst_add_le_add (_root_.AxiomaticCircuits.hyst_add_le_add ht0 ht1) ht2) ht3
    rw [← natCastF_add, ← natCastF_add, ← natCastF_add] at hs
    exact hs
  have h2t4 : (2 : FieldLeanRat) * (trigPowF 2 4 / factF 4) ≤ natCastF 2 := by
    have hm1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left ht4 (le_of_lt (two_pos (F := FieldLeanRat)))
    rw [← natCastF_two, ← natCastF_mul] at hm1
    exact hm1
  have h10 := _root_.AxiomaticCircuits.hyst_add_le_add hexp3 h2t4
  rw [← natCastF_add] at h10
  exact _root_.AxiomaticCircuits.hyst_le_trans hb h10

/-- Quantitative uniform zero-convergence of `cosTaylor (halfPiSeq n) M` for all `M ≥ 2 * n + 5`. -/
private theorem halfPiSeq_cosTaylor_abs_le (n M : Nat) (hM : 2 * n + 5 ≤ M) :
    ratAbs (cosTaylor (halfPiSeq n) M) ≤ (1 : FieldLeanRat) / trigPowF 2 n := by
  let lo := (bisectState n).1
  let hi := (bisectState n).2
  have ⟨hlo_iv, hlo_hi, hhi_iv⟩ := bisectFixed_in_interval (2 * n + 4) n
  have hlo0 : (0 : FieldLeanRat) ≤ lo := _root_.AxiomaticCircuits.hyst_le_trans halfPiLo0_nonneg hlo_iv
  have hlo2 : lo ≤ 2 := _root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.hyst_le_trans hlo_hi hhi_iv) halfPiHi0_le_two
  have hhi0 : (0 : FieldLeanRat) ≤ hi := _root_.AxiomaticCircuits.hyst_le_trans hlo0 hlo_hi
  have hhi2 : hi ≤ 2 := _root_.AxiomaticCircuits.hyst_le_trans hhi_iv halfPiHi0_le_two
  have hge_odd : cosTaylor lo (2 * (n + 2) + 1) ≤ cosTaylor lo M :=
    cosTaylor_ge_odd_of_ge hlo0 hlo2 hM
  have hodd_split : cosTaylor lo (2 * (n + 2) + 1) =
      cosTaylor lo (2 * n + 4) - trigPowF lo (4 * n + 10) / factF (4 * n + 10) := by
    change cosTaylor lo (2 * n + 4) + cosTerm lo (2 * (n + 2) + 1) = _
    unfold cosTerm
    have hsign : trigPowF (-1 : FieldLeanRat) (2 * (n + 2) + 1) = -1 := by
      have hev : ∀ t : Nat, trigPowF (-1 : FieldLeanRat) (2 * t) = 1 := fun t => by
        induction t with
        | zero => rfl
        | succ t' ih =>
          rw [Nat.mul_succ]
          change (trigPowF (-1 : FieldLeanRat) (2 * t') * (-1)) * (-1) = 1
          rw [ih, one_mul, neg_mul_neg, one_mul]
      change trigPowF (-1 : FieldLeanRat) (2 * (n + 2)) * (-1) = -1
      rw [hev (n + 2), one_mul]
    have hidx : 2 * (2 * (n + 2) + 1) = 4 * n + 10 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← _root_.FieldLean.Core.uNat_mul_assoc_aux 2 2 n, Nat.add_assoc]
    rw [hsign, hidx, neg_mul, one_mul, ← sub_eq_add_neg]
  have hterm_ub : trigPowF lo (4 * n + 10) / factF (4 * n + 10) ≤
      (1 : FieldLeanRat) / trigPowF 2 n := by
    have hpow_le : trigPowF lo (4 * n + 10) ≤ trigPowF 2 (4 * n + 10) := by
      have : ∀ k : Nat, trigPowF lo k ≤ trigPowF 2 k := fun k => by
        induction k with
        | zero => exact le_refl 1
        | succ k' ih => exact ct_mul_le_mul_rat ih hlo2 hlo0 (powF_nonneg (le_of_lt two_pos) k')
      exact this (4 * n + 10)
    have h1 : trigPowF lo (4 * n + 10) / factF (4 * n + 10) ≤
        trigPowF (2 : FieldLeanRat) (3 + (4 * n + 7)) / factF (3 + (4 * n + 7)) := by
      have heq : 3 + (4 * n + 7) = 4 * n + 10 := by
        rw [Nat.add_comm 3, Nat.add_assoc]
      rw [heq]
      exact _root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right hpow_le (factF_pos _)
    have hN0 : (2 : FieldLeanRat) * 2 ≤ natCastF (3 + 1) := by
      have heq : (2 : FieldLeanRat) * 2 = natCastF 4 := by decide
      rw [heq]; exact le_refl _
    have h2 := ct_term_halving (le_of_lt (two_pos (F := FieldLeanRat))) hN0 (4 * n + 7)
    have h3fact : trigPowF (2 : FieldLeanRat) 3 / factF 3 ≤ 2 := by
      have hv : trigPowF (2 : FieldLeanRat) 3 / factF 3 =
          FieldLeanRat.mkRat 4 3 (Nat.succ_pos 2) := by decide
      have hr : (2 : FieldLeanRat) = FieldLeanRat.mkRat 2 1 (Nat.succ_pos 0) := by decide
      rw [hv, hr]; exact Or.inl (Int.NonNeg.mk 1)
    have hpow_mono : trigPowF (2 : FieldLeanRat) (n + 1) ≤ trigPowF 2 (4 * n + 7) := by
      have hle_exp : n + 1 ≤ 4 * n + 7 :=
        Nat.add_le_add (by
          have := Nat.mul_le_mul_right n (by decide : 1 ≤ 4)
          rwa [Nat.one_mul] at this) (by decide : 1 ≤ 7)
      have : ∀ a b : Nat, a ≤ b → trigPowF (2 : FieldLeanRat) a ≤ trigPowF 2 b := by
        intro a b hab
        induction hab with
        | refl => exact le_refl _
        | @step m _ ih =>
          change trigPowF (2 : FieldLeanRat) a ≤ trigPowF 2 m * 2
          have h2ge1 : (1 : FieldLeanRat) ≤ 2 := ct_one_le_two
          have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left h2ge1 (powF_nonneg (le_of_lt two_pos) m)
          rw [mul_one] at hm
          exact _root_.AxiomaticCircuits.hyst_le_trans ih hm
      exact this _ _ hle_exp
    have hinv_le : (1 : FieldLeanRat) / trigPowF 2 (4 * n + 7) ≤ 1 / trigPowF 2 (n + 1) :=
      _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (le_of_lt OrderedField.zero_lt_one)
        (powF_pos two_pos (n + 1)) hpow_mono
    have h3 := ct_mul_le_mul_rat h3fact hinv_le
      (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg (le_of_lt OrderedField.zero_lt_one) (powF_pos two_pos _))
      (le_of_lt two_pos)
    have hcancel2 : (2 : FieldLeanRat) * (1 / trigPowF 2 (n + 1)) = 1 / trigPowF 2 n := by
      change 2 * (1 / (trigPowF 2 n * 2)) = 1 / trigPowF 2 n
      rw [div_eq_mul_inv 1, one_mul, div_eq_mul_inv 1, one_mul,
          _root_.AxiomaticCircuits.shared_701_inv_mul (ne_of_gt (powF_pos two_pos n)) two_ne_zero,
          mul_comm (inv (trigPowF 2 n)) (inv 2), ← mul_assoc, mul_inv_cancel two_ne_zero, one_mul]
    rw [hcancel2] at h3
    exact _root_.AxiomaticCircuits.hyst_le_trans h1 (_root_.AxiomaticCircuits.hyst_le_trans h2 h3)
  have hlo_cos_ge : -((1 : FieldLeanRat) / trigPowF 2 n) ≤ cosTaylor lo M := by
    have h0 := bisectState_lo_nonneg n
    have h1 := _root_.AxiomaticCircuits.hyst_add_le_add h0 (_root_.AxiomaticCircuits.hyst_neg_le_neg hterm_ub)
    rw [zero_add, ← sub_eq_add_neg] at h1
    exact _root_.AxiomaticCircuits.hyst_le_trans h1 (by rwa [← hodd_split])
  have hhi_neg_M : cosTaylor hi M ≤ 0 := by
    have hM_ev : 2 * (n + 2) ≤ M :=
      Nat.le_trans (Nat.le_succ (2 * n + 4)) hM
    exact le_of_lt (_root_.AxiomaticCircuits.ord_lt_of_le_of_lt
      (cosTaylor_le_even_of_ge hhi0 hhi2 (Nat.succ_le_succ (Nat.zero_le _)) hM_ev)
      (bisectState_hi_neg n))
  have hlo_abs : ratAbs lo ≤ 2 := by rw [ratAbs_of_nonneg hlo0]; exact hlo2
  have hhi_abs : ratAbs hi ≤ 2 := by rw [ratAbs_of_nonneg hhi0]; exact hhi2
  have hlip := _root_.AxiomaticCircuits.realCosTaylor_lip (le_of_lt (two_pos (F := FieldLeanRat))) hlo_abs hhi_abs M
  have hwidth : ratAbs (lo - hi) = (halfPiHi0 - halfPiLo0) / trigPowF 2 n := by
    rw [ratAbs_sub_comm]
    have hnn : (0 : FieldLeanRat) ≤ hi - lo := by
      have hle : lo ≤ hi := hlo_hi
      have := _root_.AxiomaticCircuits.ord_add_le_add_right hle (-lo); rwa [add_neg_cancel, ← sub_eq_add_neg] at this
    rw [ratAbs_of_nonneg hnn]
    exact bisectState_width n
  have hten_tenth : natCastF (F := FieldLeanRat) 10 * ((halfPiHi0 - halfPiLo0) / trigPowF 2 n) =
      (1 : FieldLeanRat) / trigPowF 2 n := by
    have hw10 : natCastF (F := FieldLeanRat) 10 * (halfPiHi0 - halfPiLo0) = 1 := by
      unfold halfPiHi0 halfPiLo0 natFrac; decide
    rw [div_eq_mul_inv, ← mul_assoc, hw10, ← div_eq_mul_inv]
  have hdiff_le : cosTaylor lo M - cosTaylor hi M ≤ (1 : FieldLeanRat) / trigPowF 2 n := by
    have h1 := _root_.AxiomaticCircuits.hyst_le_trans (le_ratAbs_self _) hlip
    have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right (ct_trigExpTaylor_two_le_ten (2 * M)) (ratAbs_nonneg (lo - hi))
    rw [hwidth] at h1
    rw [hwidth, hten_tenth] at h2
    exact _root_.AxiomaticCircuits.hyst_le_trans h1 h2
  have hlo_cos_le : cosTaylor lo M ≤ (1 : FieldLeanRat) / trigPowF 2 n := by
    have h1 := _root_.AxiomaticCircuits.hyst_add_le_add hdiff_le hhi_neg_M
    rwa [sub_add_cancel, add_zero] at h1
  exact ct_ratAbs_le_of_two_sided hlo_cos_ge hlo_cos_le

/-- Secant lower bound on `[3/2, 8/5]`: for `3/2 ≤ a ≤ b ≤ 8/5` and any `M ≥ 1`,
    `(b - a) / 4 ≤ (sinTaylor ((a + b) / 2) M * sincTaylor ((b - a) / 2) M) * (b - a)`. -/
private theorem ct_secant_quarter_lb {a b : FieldLeanRat}
    (ha : halfPiLo0 ≤ a) (hab : a ≤ b) (hb : b ≤ halfPiHi0) {M : Nat} (hM : 1 ≤ M) :
    (b - a) / 4 ≤ (sinTaylor ((a + b) / 2) M * sincTaylor ((b - a) / 2) M) * (b - a) := by
  let u := (a + b) / 2
  let d := (b - a) / 2
  have hba_eq : b - a = 2 * d := by
    change b - a = 2 * ((b - a) / 2)
    rw [mul_comm 2, div_mul_cancel _ two_ne_zero]
  have hsinc_eq : (sinTaylor u M * sincTaylor d M) * (b - a) =
      2 * (sinTaylor u M * sinTaylor d M) := by
    rw [hba_eq, ← mul_assoc, mul_comm (sinTaylor u M * sincTaylor d M) 2, mul_assoc,
        mul_assoc (sinTaylor u M), mul_comm (sincTaylor d M) d, mul_sincTaylor_eq_sinTaylor]
  rw [hsinc_eq]
  have hu_lo : halfPiLo0 ≤ u := by
    have h1 := _root_.AxiomaticCircuits.hyst_add_le_add ha (_root_.AxiomaticCircuits.hyst_le_trans ha hab)
    have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos (two_pos (F := FieldLeanRat))))
    have hlo2 : (halfPiLo0 + halfPiLo0) * inv 2 = halfPiLo0 := by
      have : halfPiLo0 + halfPiLo0 = halfPiLo0 * 2 := by
        change _ = _ * ((1 : FieldLeanRat) + 1); rw [mul_add, mul_one]
      rw [this, mul_assoc, mul_inv_cancel two_ne_zero, mul_one]
    rwa [hlo2, ← div_eq_mul_inv] at h2
  have hu_hi : u ≤ halfPiHi0 := by
    have h1 := _root_.AxiomaticCircuits.hyst_add_le_add (_root_.AxiomaticCircuits.hyst_le_trans hab hb) hb
    have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos (two_pos (F := FieldLeanRat))))
    have hhi2 : (halfPiHi0 + halfPiHi0) * inv 2 = halfPiHi0 := by
      have : halfPiHi0 + halfPiHi0 = halfPiHi0 * 2 := by
        change _ = _ * ((1 : FieldLeanRat) + 1); rw [mul_add, mul_one]
      rw [this, mul_assoc, mul_inv_cancel two_ne_zero, mul_one]
    rwa [hhi2, ← div_eq_mul_inv] at h2
  have hu0 : (0 : FieldLeanRat) ≤ u := _root_.AxiomaticCircuits.hyst_le_trans halfPiLo0_nonneg hu_lo
  have hu2 : u ≤ 2 := _root_.AxiomaticCircuits.hyst_le_trans hu_hi halfPiHi0_le_two
  have hba_nn : (0 : FieldLeanRat) ≤ b - a := by
    have := _root_.AxiomaticCircuits.ord_add_le_add_right hab (-a); rwa [add_neg_cancel, ← sub_eq_add_neg] at this
  have hd0 : (0 : FieldLeanRat) ≤ d := _root_.AxiomaticCircuits.shared_715_p05_div_nonneg hba_nn two_pos
  have hd1 : d ≤ 1 := by
    have hba_le : b - a ≤ halfPiHi0 - halfPiLo0 := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact _root_.AxiomaticCircuits.hyst_add_le_add hb (_root_.AxiomaticCircuits.hyst_neg_le_neg ha)
    have h1 : (halfPiHi0 - halfPiLo0) / 2 ≤ 1 := by
      have hv : (halfPiHi0 - halfPiLo0) / 2 = FieldLeanRat.mkRat 1 20 (Nat.succ_pos 19) := by
        unfold halfPiHi0 halfPiLo0 natFrac; decide
      rw [hv]; exact Or.inl (Int.NonNeg.mk 18)
    exact _root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right hba_le two_pos) h1
  have hd2 : d ≤ 2 := _root_.AxiomaticCircuits.hyst_le_trans hd1 (le_of_lt ct_one_lt_two)
  have hsin_u : (1 : FieldLeanRat) / 2 ≤ sinTaylor u M := by
    have h1 := sinTaylor_ge_odd_of_ge hu0 hu2 (k := 0) hM
    have hsin1 : sinTaylor u 1 = u - trigPowF u 3 / factF 3 := by
      change sinTerm u 0 + sinTerm u 1 = _
      unfold sinTerm
      have hp1 : trigPowF (-1 : FieldLeanRat) 1 = -1 := one_mul (-1)
      have hf1 : factF (F := FieldLeanRat) 1 = 1 := by
        rw [factF_succ, natCastF_one, one_mul]; exact natCastF_one
      change 1 * (trigPowF u 1 / factF 1) + trigPowF (-1) 1 * (trigPowF u 3 / factF 3) = _
      rw [one_mul, powF_succ, powF_zero, one_mul, hf1, _root_.AxiomaticCircuits.ord_div_one, hp1, neg_mul, one_mul,
          ← sub_eq_add_neg]
    have hu3 : trigPowF u 3 ≤ trigPowF halfPiHi0 3 := by
      have hu2_le : trigPowF u 2 ≤ trigPowF halfPiHi0 2 :=
        ct_mul_le_mul_rat (ct_mul_le_mul_rat (le_refl 1) hu_hi hu0 (le_of_lt OrderedField.zero_lt_one))
          hu_hi hu0 (powF_nonneg (_root_.AxiomaticCircuits.hyst_le_trans hu0 hu_hi) 1)
      exact ct_mul_le_mul_rat hu2_le hu_hi hu0 (powF_nonneg (_root_.AxiomaticCircuits.hyst_le_trans hu0 hu_hi) 2)
    have hlb : halfPiLo0 - trigPowF halfPiHi0 3 / factF 3 ≤ sinTaylor u 1 := by
      rw [hsin1, sub_eq_add_neg, sub_eq_add_neg]
      exact _root_.AxiomaticCircuits.hyst_add_le_add hu_lo (_root_.AxiomaticCircuits.hyst_neg_le_neg (_root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right hu3 (factF_pos 3)))
    have hnum : (1 : FieldLeanRat) / 2 ≤ halfPiLo0 - trigPowF halfPiHi0 3 / factF 3 := by
      have hcube_le1 : trigPowF halfPiHi0 3 / factF 3 ≤ 1 := by
        unfold halfPiHi0 natFrac
        have h5_pos : (0 : FieldLeanRat) < natCastF 5 := natCastF_pos (Nat.succ_pos 4)
        have h53_pos : (0 : FieldLeanRat) < trigPowF (natCastF 5) 3 := powF_pos h5_pos 3
        have hf3_pos : (0 : FieldLeanRat) < factF 3 := factF_pos 3
        have hden_pos : (0 : FieldLeanRat) < trigPowF (natCastF 5) 3 * factF 3 :=
          OrderedField.mul_pos h53_pos hf3_pos
        rw [powF_div_eq _ _ (ne_of_gt h5_pos) 3]
        have hdiv2 : (trigPowF (natCastF (F := FieldLeanRat) 8) 3 / trigPowF (natCastF 5) 3) / factF 3 =
            trigPowF (natCastF 8) 3 / (trigPowF (natCastF 5) 3 * factF 3) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
              ← _root_.AxiomaticCircuits.shared_701_inv_mul (ne_of_gt h53_pos) (ne_of_gt hf3_pos), ← div_eq_mul_inv]
        rw [hdiv2]
        have hle_nat : trigPowF (natCastF (F := FieldLeanRat) 8) 3 ≤
            trigPowF (natCastF 5) 3 * factF 3 := by
          rw [← natCastF_pow 8 3, ← natCastF_pow 5 3]; unfold factF; rw [← natCastF_mul]
          exact natCastF_le_mono (by decide : 8 ^ 3 ≤ 5 ^ 3 * factNat 3)
        have hm1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hle_nat (le_of_lt (inv_pos hden_pos))
        rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_gt hden_pos)] at hm1
      have hlo_eq : halfPiLo0 = (1 : FieldLeanRat) / 2 + 1 := by
        unfold halfPiLo0 natFrac
        have h2_ne : (2 : FieldLeanRat) ≠ 0 := two_ne_zero
        rw [natCastF_two]
        have h3 : natCastF (F := FieldLeanRat) 3 = 1 + 2 := by
          rw [natCastF_succ, natCastF_succ, natCastF_succ, natCastF_zero, zero_add]
          change ((1 : FieldLeanRat) + 1) + 1 = 1 + (1 + 1)
          exact add_assoc 1 1 1
        rw [h3, div_eq_mul_inv (1 + 2), add_mul, ← div_eq_mul_inv 1 2, mul_inv_cancel h2_ne]
      rw [hlo_eq, sub_eq_add_neg]
      have hsub := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (_root_.AxiomaticCircuits.hyst_neg_le_neg hcube_le1) ((1 : FieldLeanRat) / 2 + 1)
      rwa [add_assoc, add_neg_cancel, add_zero] at hsub
    exact _root_.AxiomaticCircuits.hyst_le_trans hnum (_root_.AxiomaticCircuits.hyst_le_trans hlb h1)
  have hsin_d : d * ((1 : FieldLeanRat) / 2) ≤ sinTaylor d M := by
    have h1 := sinTaylor_ge_odd_of_ge hd0 hd2 (k := 0) hM
    have hsin1 : sinTaylor d 1 = d * (1 - (d * d) / factF 3) := by
      change sinTerm d 0 + sinTerm d 1 = _
      unfold sinTerm
      have hp1 : trigPowF (-1 : FieldLeanRat) 1 = -1 := one_mul (-1)
      have hf1 : factF (F := FieldLeanRat) 1 = 1 := by
        rw [factF_succ, natCastF_one, one_mul]; exact natCastF_one
      change 1 * (trigPowF d 1 / factF 1) + trigPowF (-1) 1 * (trigPowF d 3 / factF 3) = _
      rw [one_mul, powF_succ, powF_zero, one_mul, hf1, _root_.AxiomaticCircuits.ord_div_one, hp1, neg_mul, one_mul,
          mul_sub, mul_one]
      have hd3 : trigPowF d 3 = d * (d * d) := by
        change ((1 * d) * d) * d = d * (d * d); rw [one_mul, mul_assoc]
      rw [hd3, div_eq_mul_inv (d * (d * d)), div_eq_mul_inv (d * d), mul_assoc d (d * d),
          ← sub_eq_add_neg]
    have hd_sq : d * d ≤ 1 := by
      have hm := ct_mul_le_mul_rat hd1 hd1 hd0 (le_of_lt OrderedField.zero_lt_one)
      rwa [one_mul] at hm
    have h56 : (1 : FieldLeanRat) / 2 ≤ 1 - (d * d) / factF 3 := by
      have hdiv : (d * d) / factF 3 ≤ (1 : FieldLeanRat) / factF 3 :=
        _root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right hd_sq (factF_pos 3)
      have hsub := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (_root_.AxiomaticCircuits.hyst_neg_le_neg hdiv) 1
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hsub
      have hv : (1 : FieldLeanRat) / 2 ≤ 1 - (1 : FieldLeanRat) / factF 3 := by
        have hr : (1 : FieldLeanRat) - (1 : FieldLeanRat) / factF 3 =
            FieldLeanRat.mkRat 5 6 (Nat.succ_pos 5) := by decide
        have hl : (1 : FieldLeanRat) / 2 = FieldLeanRat.mkRat 1 2 (Nat.succ_pos 1) := by decide
        rw [hr, hl]; exact Or.inl (Int.NonNeg.mk 3)
      exact _root_.AxiomaticCircuits.hyst_le_trans hv hsub
    rw [hsin1] at h1
    exact _root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left h56 hd0) h1
  have hprod := ct_mul_le_mul_rat hsin_u hsin_d
    (mul_nonneg hd0 (le_of_lt (div_pos OrderedField.zero_lt_one two_pos)))
    (_root_.AxiomaticCircuits.hyst_le_trans (le_of_lt (div_pos OrderedField.zero_lt_one two_pos)) hsin_u)
  have hmul2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hprod (le_of_lt (two_pos (F := FieldLeanRat)))
  have hlhs : (2 : FieldLeanRat) * ((1 / 2) * (d * (1 / 2))) = (b - a) / 4 := by
    dsimp only [d]
    rw [← mul_assoc 2 (1 / 2), mul_comm 2 (1 / 2), div_mul_cancel _ two_ne_zero, one_mul,
        div_eq_mul_inv (b - a) 2, div_eq_mul_inv 1 2, one_mul, mul_assoc (b - a),
        ← _root_.AxiomaticCircuits.shared_701_inv_mul two_ne_zero two_ne_zero]
    have h22 : (2 : FieldLeanRat) * 2 = 4 := by decide
    rw [h22, ← div_eq_mul_inv]
  rwa [hlhs] at hmul2

theorem shared_503_ct_telescope (a b c : FieldLeanRat) : (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg a b, sub_eq_add_neg b c, add_assoc a (-b) (b + -c),
      ← add_assoc (-b) b (-c), neg_add_cancel, zero_add, ← sub_eq_add_neg]

private theorem ct_sub_sub_sub_cancel_right (x y z : FieldLeanRat) :
    (x - z) - (y - z) = x - y := by
  rw [sub_eq_add_neg (x - z) (y - z), neg_sub y z]
  exact _root_.AxiomaticCircuits.shared_503_ct_telescope x z y

private theorem ct_one_sub_sub_one_sub (a b : FieldLeanRat) :
    (1 - a) - (1 - b) = b - a := by
  rw [sub_eq_add_neg (1 - a) (1 - b), neg_sub 1 b, add_comm (1 - a) (b - 1)]
  exact _root_.AxiomaticCircuits.shared_503_ct_telescope b 1 a

/-- Quantitative Cauchy rate of `halfPiSeq`: for `m, n ≥ k + 4`,
    `ratAbs (halfPiSeq m - halfPiSeq n) ≤ (1 : FieldLeanRat) / trigPowF 2 k`. -/
private theorem halfPiSeq_diff_pow2 (k m n : Nat) (hm : k + 4 ≤ m) (hn : k + 4 ≤ n) :
    ratAbs (halfPiSeq m - halfPiSeq n) ≤ (1 : FieldLeanRat) / trigPowF 2 k := by
  have hpair : ∀ p q : Nat, k + 4 ≤ p → k + 4 ≤ q → halfPiSeq p ≤ halfPiSeq q →
      halfPiSeq q - halfPiSeq p ≤ (1 : FieldLeanRat) / trigPowF 2 k := by
    intro p q hp hq hpq
    let a := halfPiSeq p
    let b := halfPiSeq q
    have ha_iv := halfPiSeq_in_interval p
    have hb_iv := halfPiSeq_in_interval q
    let eight : FieldLeanRat := natCastF 8
    let sixteen : FieldLeanRat := natCastF 16
    let ε : FieldLeanRat := ((1 : FieldLeanRat) / eight) * ((1 : FieldLeanRat) / trigPowF 2 k)
    have h8_pos : (0 : FieldLeanRat) < eight := natCastF_pos (Nat.succ_pos 7)
    have hε : (0 : FieldLeanRat) < ε :=
      OrderedField.mul_pos (div_pos OrderedField.zero_lt_one h8_pos)
        (div_pos OrderedField.zero_lt_one (powF_pos two_pos k))
    match josephson_cos_diff_secant_tendstoZero isArchimedean_FieldLeanRat a b ε hε with
    | ⟨N_sec, hN_sec⟩ =>
      let M := natMax (natMax N_sec 1) (natMax (2 * p + 5) (2 * q + 5))
      have hM_sec : N_sec ≤ M := Nat.le_trans (le_natMax_left _ _) (le_natMax_left _ _)
      have hM_1 : 1 ≤ M := Nat.le_trans (le_natMax_right _ _) (le_natMax_left _ _)
      have hM_p : 2 * p + 5 ≤ M := Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _)
      have hM_q : 2 * q + 5 ≤ M := Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _)
      have hsec_lb := ct_secant_quarter_lb ha_iv.1 hpq hb_iv.2 hM_1
      have hsec_err := (hN_sec M hM_sec).1
      dsimp only at hsec_err
      have h1mb : (1 - cosTaylor b M) - (1 - cosTaylor a M) = cosTaylor a M - cosTaylor b M :=
        ct_one_sub_sub_one_sub (cosTaylor b M) (cosTaylor a M)
      rw [h1mb] at hsec_err
      have hsec_ub : (sinTaylor ((a + b) / 2) M * sincTaylor ((b - a) / 2) M) * (b - a) ≤
          (cosTaylor a M - cosTaylor b M) + ε := by
        let S := (sinTaylor ((a + b) / 2) M * sincTaylor ((b - a) / 2) M) * (b - a)
        let C := cosTaylor a M - cosTaylor b M
        change -ε < C - S at hsec_err
        have h1 := OrderedField.add_lt_add_left hsec_err (S + ε)
        have hl : (S + ε) + -ε = S := by rw [add_assoc, add_neg_cancel, add_zero]
        have hr : (S + ε) + (C - S) = C + ε := by
          rw [sub_eq_add_neg, add_comm S ε, add_assoc ε S,
              ← add_assoc S C (-S), add_comm S C, add_assoc C S (-S), add_neg_cancel, add_zero,
              add_comm ε C]
        rw [hl, hr] at h1
        exact le_of_lt h1
      have hpow_mono : ∀ r s : Nat, r ≤ s →
          (1 : FieldLeanRat) / trigPowF 2 s ≤ (1 : FieldLeanRat) / trigPowF 2 r := by
        intro r s hrs
        apply _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (le_of_lt OrderedField.zero_lt_one) (powF_pos two_pos r)
        induction hrs with
        | refl => exact le_refl _
        | @step t _ ih =>
          change trigPowF (2 : FieldLeanRat) r ≤ trigPowF 2 t * 2
          have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left ct_one_le_two (powF_nonneg (le_of_lt two_pos) t)
          rw [mul_one] at hm
          exact _root_.AxiomaticCircuits.hyst_le_trans ih hm
      have h16_eq : (1 : FieldLeanRat) / trigPowF 2 (k + 4) =
          ((1 : FieldLeanRat) / sixteen) * (1 / trigPowF 2 k) := by
        have hp4 : trigPowF (2 : FieldLeanRat) (k + 4) = sixteen * trigPowF 2 k := by
          change (((trigPowF 2 k * 2) * 2) * 2) * 2 = sixteen * trigPowF 2 k
          rw [mul_assoc (trigPowF 2 k), mul_assoc (trigPowF 2 k), mul_assoc (trigPowF 2 k),
              mul_comm (trigPowF 2 k)]
          have hv : (((2 : FieldLeanRat) * 2) * 2) * 2 = sixteen := by
            dsimp only [sixteen]
            rw [← natCastF_two, ← natCastF_mul, ← natCastF_mul, ← natCastF_mul]
          rw [hv]
        have h16_ne : sixteen ≠ 0 := ne_of_gt (natCastF_pos (Nat.succ_pos 15))
        rw [hp4, div_eq_mul_inv 1, one_mul, div_eq_mul_inv 1, one_mul, div_eq_mul_inv 1, one_mul,
            _root_.AxiomaticCircuits.shared_701_inv_mul h16_ne (ne_of_gt (powF_pos two_pos k))]
      have hcos_a : cosTaylor a M ≤ ((1 : FieldLeanRat) / sixteen) * (1 / trigPowF 2 k) := by
        have h1 := _root_.AxiomaticCircuits.hyst_le_trans (le_ratAbs_self _) (halfPiSeq_cosTaylor_abs_le p M hM_p)
        have h2 := hpow_mono (k + 4) p hp
        rw [h16_eq] at h2
        exact _root_.AxiomaticCircuits.hyst_le_trans h1 h2
      have hcos_b : -cosTaylor b M ≤ ((1 : FieldLeanRat) / sixteen) * (1 / trigPowF 2 k) := by
        have h1 : -cosTaylor b M ≤ ratAbs (cosTaylor b M) := by
          rw [← ratAbs_neg]; exact le_ratAbs_self _
        have h2 := _root_.AxiomaticCircuits.hyst_le_trans h1 (halfPiSeq_cosTaylor_abs_le q M hM_q)
        have h3 := hpow_mono (k + 4) q hq
        rw [h16_eq] at h3
        exact _root_.AxiomaticCircuits.hyst_le_trans h2 h3
      have hquarter : (b - a) / 4 ≤ ((1 : FieldLeanRat) / 4) * (1 / trigPowF 2 k) := by
        have hsum := _root_.AxiomaticCircuits.hyst_add_le_add (_root_.AxiomaticCircuits.hyst_add_le_add hcos_a hcos_b) (le_refl ε)
        rw [← sub_eq_add_neg (cosTaylor a M)] at hsum
        have hcomb : ((1 : FieldLeanRat) / sixteen) * (1 / trigPowF 2 k) +
            ((1 : FieldLeanRat) / sixteen) * (1 / trigPowF 2 k) + ε =
            ((1 : FieldLeanRat) / 4) * (1 / trigPowF 2 k) := by
          dsimp only [ε, eight, sixteen]
          rw [← add_mul, ← add_mul]
          have hv : (1 : FieldLeanRat) / natCastF 16 + 1 / natCastF 16 + 1 / natCastF 8 = 1 / 4 := by
            decide
          rw [hv]
        rw [hcomb] at hsum
        exact _root_.AxiomaticCircuits.hyst_le_trans hsec_lb (_root_.AxiomaticCircuits.hyst_le_trans hsec_ub hsum)
      have h4pos : (0 : FieldLeanRat) < 4 :=
        add_pos (two_pos (F := FieldLeanRat)) (two_pos (F := FieldLeanRat))
      have hm4 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hquarter (le_of_lt h4pos)
      rw [mul_comm 4 ((b - a) / 4), div_mul_cancel _ (ne_of_gt h4pos),
          ← mul_assoc 4 (1 / 4), mul_comm 4 (1 / 4), div_mul_cancel _ (ne_of_gt h4pos), one_mul] at hm4
      exact hm4
  cases OrderedField.lt_trichotomy (halfPiSeq m) (halfPiSeq n) with
  | inl hlt =>
    have hnn : (0 : FieldLeanRat) ≤ halfPiSeq n - halfPiSeq m := by
      have := _root_.AxiomaticCircuits.ord_add_le_add_right (le_of_lt hlt) (-halfPiSeq m)
      rwa [add_neg_cancel, ← sub_eq_add_neg] at this
    rw [ratAbs_sub_comm, ratAbs_of_nonneg hnn]
    exact hpair m n hm hn (le_of_lt hlt)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, sub_self, ratAbs_zero]
      exact _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (le_of_lt OrderedField.zero_lt_one) (powF_pos two_pos k)
    | inr hgt =>
      have hnn : (0 : FieldLeanRat) ≤ halfPiSeq m - halfPiSeq n := by
        have := _root_.AxiomaticCircuits.ord_add_le_add_right (le_of_lt hgt) (-halfPiSeq n)
        rwa [add_neg_cancel, ← sub_eq_add_neg] at this
      rw [ratAbs_of_nonneg hnn]
      exact hpair n m hn hm (le_of_lt hgt)

theorem halfPiSeq_cauchy : IsCauchyF halfPiSeq := by
  intro ε hε
  match ct_arch_inv isArchimedean_FieldLeanRat hε with
  | ⟨K, hK⟩ =>
    refine ⟨K + 4, fun m n hm hn => ?_⟩
    have habs := halfPiSeq_diff_pow2 K m n hm hn
    have hinv_le : (1 : FieldLeanRat) / trigPowF 2 K ≤ 1 / natCastF (K + 1) :=
      _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (le_of_lt OrderedField.zero_lt_one)
        (natCastF_pos (Nat.succ_pos K)) (powF_two_ge_succ K)
    have hle := _root_.AxiomaticCircuits.hyst_le_trans habs hinv_le
    have hhi : halfPiSeq m - halfPiSeq n < ε :=
      _root_.AxiomaticCircuits.ord_lt_of_le_of_lt (_root_.AxiomaticCircuits.hyst_le_trans (le_ratAbs_self _) hle) hK
    have hlo : -ε < halfPiSeq m - halfPiSeq n := by
      have h1 : -(halfPiSeq m - halfPiSeq n) < ε :=
        _root_.AxiomaticCircuits.ord_lt_of_le_of_lt (_root_.AxiomaticCircuits.hyst_le_trans (by rw [← ratAbs_neg]; exact le_ratAbs_self _) hle) hK
      have h2 := _root_.AxiomaticCircuits.ord_neg_lt_neg h1
      rwa [neg_neg] at h2
    exact ⟨hlo, hhi⟩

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
    · have h1 := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left h.1 (two_pos (F := FieldLeanRat))
      rw [mul_neg, h2e] at h1; exact h1
    · have h2 := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left h.2 (two_pos (F := FieldLeanRat))
      rw [h2e] at h2; exact h2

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
    rw [_root_.AxiomaticCircuits.ord_mul_div_assoc, ← h2, ← natCastF_mul 2 157]
  · unfold piHalfHi natFrac
    have h40 : natCastF (F := FieldLeanRat) 40 ≠ 0 := ne_of_gt (natCastF_pos (Nat.succ_pos 39))
    have h100 : natCastF (F := FieldLeanRat) 100 ≠ 0 := ne_of_gt (natCastF_pos (Nat.succ_pos 99))
    rw [_root_.AxiomaticCircuits.ord_mul_div_assoc, ← h2, ← natCastF_mul 2 63]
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
          have := _root_.AxiomaticCircuits.ord_neg_lt_neg hlt; rw [neg_neg] at this; exact this
        have h4 : (4 : FieldLeanRat) < sq x := by
          change (2 : FieldLeanRat) * 2 < x * x
          rw [(neg_mul_neg x x).symm]
          exact OrderedField.lt_trans
            (_root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hpos two_pos)
            (_root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hpos (OrderedField.lt_trans two_pos hpos))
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
              (_root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hgt two_pos)
              (_root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hgt (OrderedField.lt_trans two_pos hgt))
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
      · have h := _root_.AxiomaticCircuits.ord_add_le_add_right hs_b.1 1
        have h_low : -(3 : FieldLeanRat) ≤ -(2 : FieldLeanRat) + 1 := by
          have h23 : (2 : FieldLeanRat) < 3 := by
            have h0 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := FieldLeanRat)) (2 : FieldLeanRat)
            change (2 : FieldLeanRat) + 0 < 2 + 1 at h0; rw [add_zero] at h0; exact h0
          have hm32 : -(3 : FieldLeanRat) ≤ -2 := le_of_lt (_root_.AxiomaticCircuits.ord_neg_lt_neg h23)
          have hm21 : -(2 : FieldLeanRat) ≤ -(2 : FieldLeanRat) + 1 := by
            have h01 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (le_of_lt (OrderedField.zero_lt_one (F := FieldLeanRat))) (-2)
            change -(2 : FieldLeanRat) + 0 ≤ -2 + 1 at h01; rw [add_zero] at h01; exact h01
          exact _root_.AxiomaticCircuits.hyst_le_trans hm32 hm21
        exact _root_.AxiomaticCircuits.hyst_le_trans h_low h
      · exact _root_.AxiomaticCircuits.ord_add_le_add_right hs_b.2 1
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

/-! ### Continuum `CauchyReal` Constants `realHalfPi` and `realPi` -/

private theorem ct_natCastF_eq_ratNatCast : ∀ n : Nat,
    natCastF (F := FieldLeanRat) n = ratNatCast n
  | 0 => rfl
  | n + 1 => by
    change natCastF (F := FieldLeanRat) n + 1 = ratNatCast n + 1
    rw [ct_natCastF_eq_ratNatCast n]

private theorem ct_inv_natCastF_eq_invSucc (k : Nat) :
    (1 : FieldLeanRat) / natCastF (k + 1) = invSucc k := by
  rw [div_eq_mul_inv, one_mul, ct_natCastF_eq_ratNatCast, invSucc_eq_inv]

/-- Genuine continuum `π/2 : CauchyReal` from certified bisection `halfPiSeq`, with linear modulus `k + 4`. -/
def realHalfPi : CauchyReal where
  seq := halfPiSeq
  mod := fun k => k + 4
  cauchy := fun k m n hm hn => by
    have habs := halfPiSeq_diff_pow2 k m n hm hn
    have hinv_le : (1 : FieldLeanRat) / trigPowF 2 k ≤ 1 / natCastF (k + 1) :=
      _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (le_of_lt OrderedField.zero_lt_one)
        (natCastF_pos (Nat.succ_pos k)) (powF_two_ge_succ k)
    rw [ct_inv_natCastF_eq_invSucc] at hinv_le
    exact _root_.AxiomaticCircuits.hyst_le_trans habs hinv_le

/-- Genuine continuum `π : CauchyReal` from certified bisection `piSeq = 2 * halfPiSeq`, with linear modulus `k + 5`. -/
def realPi : CauchyReal where
  seq := piSeq
  mod := fun k => k + 5
  cauchy := fun k m n hm hn => by
    have hm1 : (k + 1) + 4 ≤ m := hm
    have hn1 : (k + 1) + 4 ≤ n := hn
    have habs := halfPiSeq_diff_pow2 (k + 1) m n hm1 hn1
    have hrew : piSeq m - piSeq n = 2 * (halfPiSeq m - halfPiSeq n) := by
      change 2 * halfPiSeq m - 2 * halfPiSeq n = 2 * (halfPiSeq m - halfPiSeq n)
      exact (mul_sub 2 (halfPiSeq m) (halfPiSeq n)).symm
    rw [hrew, ratAbs_mul, ratAbs_of_nonneg (le_of_lt (two_pos (F := FieldLeanRat)))]
    have hmul := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left habs (le_of_lt (two_pos (F := FieldLeanRat)))
    have hcancel2 : (2 : FieldLeanRat) * (1 / trigPowF 2 (k + 1)) = 1 / trigPowF 2 k := by
      change 2 * (1 / (trigPowF 2 k * 2)) = 1 / trigPowF 2 k
      rw [div_eq_mul_inv 1, one_mul, div_eq_mul_inv 1, one_mul,
          _root_.AxiomaticCircuits.shared_701_inv_mul (ne_of_gt (powF_pos two_pos k)) two_ne_zero,
          mul_comm (inv (trigPowF 2 k)) (inv 2), ← mul_assoc, mul_inv_cancel two_ne_zero, one_mul]
    rw [hcancel2] at hmul
    have hinv_le : (1 : FieldLeanRat) / trigPowF 2 k ≤ invSucc k := by
      rw [← ct_inv_natCastF_eq_invSucc]
      exact _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (le_of_lt OrderedField.zero_lt_one)
        (natCastF_pos (Nat.succ_pos k)) (powF_two_ge_succ k)
    exact _root_.AxiomaticCircuits.hyst_le_trans hmul hinv_le

/-- Exact identity `realPi ≈ᵣ 2 * realHalfPi`. -/
theorem realPi_eq_two_mul_realHalfPi :
    realPi ≈ᵣ realMul (realOfRat (ratNatCast 2)) realHalfPi := by
  intro k
  refine ⟨0, fun n _ => ?_⟩
  change ratAbs (2 * halfPiSeq n - ratNatCast 2 * halfPiSeq n) ≤ invSucc k
  have h2 : (2 : FieldLeanRat) = ratNatCast 2 := by
    rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_zero, zero_add]
    rfl
  rw [h2, sub_self, ratAbs_zero]
  exact invSucc_nonneg k

/-! ### Continuum Trigonometric Functions `realCos`, `realSin`, `realSinc` & `RealJosephsonTrigLaw` -/

private def ct_expUpperRat (B : Nat) : FieldLeanRat :=
  trigExpTaylor (natCastF B) (2 * B) +
    2 * (trigPowF (natCastF B) (2 * B + 1) / factF (2 * B + 1))

private def ct_lipNat (B : Nat) : Nat :=
  (rat_archimedean (ct_expUpperRat B)).1 + 1

private theorem ct_lipNat_pos (B : Nat) : 0 < ct_lipNat B := Nat.succ_pos _

private theorem ct_trigExpTaylor_le_lipNat (B M : Nat) :
    trigExpTaylor (natCastF (F := FieldLeanRat) B) M ≤ ratNatCast (ct_lipNat B) := by
  have hN0 : 2 * natCastF (F := FieldLeanRat) B ≤ natCastF (2 * B + 1) := by
    have h2 : (2 : FieldLeanRat) = natCastF 2 := by
      rw [natCastF_succ, natCastF_succ, natCastF_zero, zero_add]; rfl
    rw [h2, ← natCastF_mul]
    exact natCastF_le_mono (Nat.le_succ (2 * B))
  have hb := expTaylor_bounded (natCastF_nonneg B) (2 * B) hN0 M
  exact _root_.AxiomaticCircuits.hyst_le_trans hb (_root_.AxiomaticCircuits.hyst_le_trans (le_ratAbs_self _) (rat_archimedean (ct_expUpperRat B)).2)

private def ct_tailConst (B : Nat) : Nat :=
  (rat_archimedean (2 * (trigPowF (natCastF B) (2 * B) / factF (2 * B)))).1 + 1

private theorem ct_tailConst_pos (B : Nat) : 0 < ct_tailConst B := Nat.succ_pos _

private def ct_deg (B k : Nat) : Nat :=
  2 * B + ct_tailConst B * (k + 1) + 2

private theorem ct_deg_mono (B : Nat) {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    ct_deg B k₁ ≤ ct_deg B k₂ :=
  Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left (ct_tailConst B) (Nat.succ_le_succ hk)) (2 * B)) 2

private theorem ct_expTail_le_invSucc (B k p q : Nat)
    (hp : ct_deg B k ≤ p) (hpq : p ≤ q) :
    trigExpTaylor (natCastF (F := FieldLeanRat) B) q -
      trigExpTaylor (natCastF B) p ≤ invSucc k := by
  cases Nat.eq_or_lt_of_le hpq with
  | inl heq =>
    rw [heq, sub_self]; exact invSucc_nonneg k
  | inr hlt =>
    let R : FieldLeanRat := natCastF B
    have hR : (0 : FieldLeanRat) ≤ R := natCastF_nonneg B
    have h2 : (2 : FieldLeanRat) = natCastF 2 := by
      rw [natCastF_succ, natCastF_succ, natCastF_zero, zero_add]; rfl
    have h2B_le_p : 2 * B ≤ p :=
      Nat.le_trans (Nat.le_add_right (2 * B) (ct_tailConst B * (k + 1)))
        (Nat.le_trans (Nat.le_add_right _ 2) hp)
    have hN0 : 2 * R ≤ natCastF (2 * B + 1) := by
      dsimp only [R]; rw [h2, ← natCastF_mul]
      exact natCastF_le_mono (Nat.le_succ (2 * B))
    have hp_cond : 2 * R ≤ natCastF (p + 1) :=
      _root_.AxiomaticCircuits.hyst_le_trans hN0 (natCastF_le_mono (Nat.succ_le_succ h2B_le_p))
    have htail := expTail_le_two_mul_term hR hp_cond hlt
    let t := p + 1 - 2 * B
    have ht_eq : 2 * B + t = p + 1 :=
      _root_.AxiomaticCircuits.z_nat_add_sub_cancel' (Nat.le_trans h2B_le_p (Nat.le_succ p))
    have hterm_le : trigPowF R (p + 1) / factF (p + 1) ≤
        (trigPowF R (2 * B) / factF (2 * B)) / natCastF (t + 1) := by
      rw [← ht_eq]
      exact powF_div_factF_bound_by_inv hR (2 * B) t hN0
    have hmul2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hterm_le (le_of_lt (two_pos (F := FieldLeanRat)))
    have hrew : (2 : FieldLeanRat) * ((trigPowF R (2 * B) / factF (2 * B)) / natCastF (t + 1)) =
        (2 * (trigPowF R (2 * B) / factF (2 * B))) / natCastF (t + 1) := by
      let X := trigPowF R (2 * B) / factF (2 * B)
      let Y := natCastF (F := FieldLeanRat) (t + 1)
      change (2 : FieldLeanRat) * (X / Y) = (2 * X) / Y
      rw [div_eq_mul_inv X Y, div_eq_mul_inv (2 * X) Y, ← mul_assoc]
    rw [hrew] at hmul2
    have hC_ub : (2 : FieldLeanRat) * (trigPowF R (2 * B) / factF (2 * B)) ≤
        natCastF (ct_tailConst B) := by
      rw [ct_natCastF_eq_ratNatCast]
      exact _root_.AxiomaticCircuits.hyst_le_trans (le_ratAbs_self _) (rat_archimedean _).2
    have ht_ge : ct_tailConst B * (k + 1) ≤ t + 1 := by
      have h1 : 2 * B + ct_tailConst B * (k + 1) ≤ p + 1 :=
        Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans hp (Nat.le_succ p))
      exact Nat.le_trans (ct_nat_le_sub_of_add_le' h1) (Nat.le_succ t)
    have hdiv1 := _root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right hC_ub (natCastF_pos (Nat.succ_pos t))
    have hdiv2 := _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le
      (natCastF_nonneg (F := FieldLeanRat) (ct_tailConst B))
      (natCastF_pos (Nat.mul_pos (ct_tailConst_pos B) (Nat.succ_pos k)))
      (natCastF_le_mono ht_ge)
    have hcancel : natCastF (F := FieldLeanRat) (ct_tailConst B) /
        natCastF (ct_tailConst B * (k + 1)) = invSucc k := by
      have hC_ne : natCastF (F := FieldLeanRat) (ct_tailConst B) ≠ 0 :=
        ne_of_gt (natCastF_pos (ct_tailConst_pos B))
      have hk_ne : natCastF (F := FieldLeanRat) (k + 1) ≠ 0 :=
        ne_of_gt (natCastF_pos (Nat.succ_pos k))
      rw [natCastF_mul, div_eq_mul_inv, _root_.AxiomaticCircuits.shared_701_inv_mul hC_ne hk_ne,
          ← mul_assoc, mul_inv_cancel hC_ne, one_mul, ct_natCastF_eq_ratNatCast, invSucc_eq_inv]
    rw [hcancel] at hdiv2
    exact _root_.AxiomaticCircuits.hyst_le_trans htail (_root_.AxiomaticCircuits.hyst_le_trans hmul2 (_root_.AxiomaticCircuits.hyst_le_trans hdiv1 hdiv2))

private theorem ct_cosTaylor_trunc_diff {B k d₁ d₂ : Nat} {a : FieldLeanRat}
    (ha : ratAbs a ≤ natCastF B) (hd₁ : ct_deg B k ≤ d₁) (hd₂ : ct_deg B k ≤ d₂) :
    ratAbs (cosTaylor a d₁ - cosTaylor a d₂) ≤ invSucc k := by
  have ha_bounds : -natCastF B ≤ a ∧ a ≤ natCastF B := ratAbs_le_iff.mp ha
  have hpair : ∀ p q : Nat, ct_deg B k ≤ p → p ≤ q →
      ratAbs (cosTaylor a q - cosTaylor a p) ≤ invSucc k := by
    intro p q hp hpq
    have hle : 2 * p + 1 ≤ 2 * q + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hpq)
    have hb := (ct_cexpImagTaylor_diff_bound (natCastF_nonneg B) ha_bounds hle).1
    have hre : ∀ M, (cexpImagTaylor a (2 * M + 1)).re = cosTaylor a M := fun M => by
      rw [cexpImagTaylor_split]
    rw [hre q, hre p] at hb
    have hp_ge : ct_deg B k ≤ 2 * p + 1 :=
      Nat.le_trans hp (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right p p) (Nat.le_succ _))
    have htail := ct_expTail_le_invSucc B k (2 * p + 1) (2 * q + 1) hp_ge hle
    exact _root_.AxiomaticCircuits.hyst_le_trans (ct_ratAbs_le_of_two_sided hb.1 hb.2) htail
  cases Nat.le_total d₁ d₂ with
  | inl hle => rw [ratAbs_sub_comm]; exact hpair d₁ d₂ hd₁ hle
  | inr hle => exact hpair d₂ d₁ hd₂ hle

private theorem ct_sinTaylor_trunc_diff {B k d₁ d₂ : Nat} {a : FieldLeanRat}
    (ha : ratAbs a ≤ natCastF B) (hd₁ : ct_deg B k ≤ d₁) (hd₂ : ct_deg B k ≤ d₂) :
    ratAbs (sinTaylor a d₁ - sinTaylor a d₂) ≤ invSucc k := by
  have ha_bounds : -natCastF B ≤ a ∧ a ≤ natCastF B := ratAbs_le_iff.mp ha
  have hpair : ∀ p q : Nat, ct_deg B k ≤ p → p ≤ q →
      ratAbs (sinTaylor a q - sinTaylor a p) ≤ invSucc k := by
    intro p q hp hpq
    have hle : 2 * p + 1 ≤ 2 * q + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hpq)
    have hb := (ct_cexpImagTaylor_diff_bound (natCastF_nonneg B) ha_bounds hle).2
    have him : ∀ M, (cexpImagTaylor a (2 * M + 1)).im = sinTaylor a M := fun M => by
      rw [cexpImagTaylor_split]
    rw [him q, him p] at hb
    have hp_ge : ct_deg B k ≤ 2 * p + 1 :=
      Nat.le_trans hp (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right p p) (Nat.le_succ _))
    have htail := ct_expTail_le_invSucc B k (2 * p + 1) (2 * q + 1) hp_ge hle
    exact _root_.AxiomaticCircuits.hyst_le_trans (ct_ratAbs_le_of_two_sided hb.1 hb.2) htail
  cases Nat.le_total d₁ d₂ with
  | inl hle => rw [ratAbs_sub_comm]; exact hpair d₁ d₂ hd₁ hle
  | inr hle => exact hpair d₂ d₁ hd₂ hle

private theorem ct_sincTaylor_trunc_diff {B k d₁ d₂ : Nat} {a : FieldLeanRat}
    (ha : ratAbs a ≤ natCastF B) (hd₁ : ct_deg B k ≤ d₁) (hd₂ : ct_deg B k ≤ d₂) :
    ratAbs (sincTaylor a d₁ - sincTaylor a d₂) ≤ invSucc k := by
  have hterm_b : ∀ j : Nat,
      ratAbs (sincTerm a j) ≤ trigPowF (natCastF B) (2 * j) / factF (2 * j) := fun j => by
    unfold sincTerm
    rw [ratAbs_mul, ct_ratAbs_trigPowF_NegOne, one_mul,
        div_eq_mul_inv, ratAbs_mul, ct_ratAbs_trigPowF,
        ratAbs_of_nonneg (le_of_lt (inv_pos (factF_pos (2 * j + 1))))]
    have hpow_le : trigPowF (ratAbs a) (2 * j) ≤ trigPowF (natCastF B) (2 * j) := by
      have : ∀ m : Nat, trigPowF (ratAbs a) m ≤ trigPowF (natCastF B) m := fun m => by
        induction m with
        | zero => exact le_refl 1
        | succ m' ih =>
          exact ct_mul_le_mul_rat ih ha (ratAbs_nonneg a) (powF_nonneg (natCastF_nonneg B) m')
      exact this (2 * j)
    have hfact_le : factF (F := FieldLeanRat) (2 * j) ≤ factF (2 * j + 1) := by
      rw [factF_succ]
      have hge1 : (1 : FieldLeanRat) ≤ natCastF (2 * j + 1) := by
        rw [← natCastF_one]; exact natCastF_le_mono (Nat.succ_le_succ (Nat.zero_le _))
      have h := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hge1 (le_of_lt (factF_pos (2 * j)))
      rwa [one_mul] at h
    rw [← div_eq_mul_inv]
    exact _root_.AxiomaticCircuits.hyst_le_trans
      (_root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right hpow_le (factF_pos (2 * j + 1)))
      (_root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (powF_nonneg (natCastF_nonneg B) (2 * j)) (factF_pos (2 * j)) hfact_le)
  have hpair : ∀ p q : Nat, ct_deg B k ≤ p → p ≤ q →
      ratAbs (sincTaylor a q - sincTaylor a p) ≤ invSucc k := by
    intro p q hp hpq
    cases Nat.eq_or_lt_of_le hpq with
    | inl heq => rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg k
    | inr hlt =>
      have hrew : sincTaylor a q - sincTaylor a p =
          ctSum (fun j => sincTerm a (p + 1 + j)) (q - (p + 1)) :=
        ctSum_shift_split (sincTerm a) p q hlt
      rw [hrew]
      have hsum_abs : ∀ r : Nat,
          ratAbs (ctSum (fun j => sincTerm a (p + 1 + j)) r) ≤
          ctSum (fun j => trigPowF (natCastF B) (2 * (p + 1 + j)) / factF (2 * (p + 1 + j))) r := by
        intro r
        induction r with
        | zero => exact hterm_b (p + 1)
        | succ r' ih =>
          rw [ctSum_succ, ctSum_succ]
          exact _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add ih (hterm_b (p + 1 + (r' + 1))))
      have hsub_le : ctSum (fun j => trigPowF (natCastF (F := FieldLeanRat) B) (2 * (p + 1 + j)) /
            factF (2 * (p + 1 + j))) (q - (p + 1)) ≤
          trigExpTaylor (natCastF B) (2 * q) - trigExpTaylor (natCastF B) (2 * p) := by
        have hsplit := ctSum_shift_split
          (fun m => trigPowF (natCastF (F := FieldLeanRat) B) m / factF m) (2 * p) (2 * q)
          (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos 1))
        change _ ≤ ctSum (fun m => trigPowF (natCastF B) m / factF m) (2 * q) -
                   ctSum (fun m => trigPowF (natCastF B) m / factF m) (2 * p)
        rw [hsplit]
        let g : Nat → FieldLeanRat := fun m => trigPowF (natCastF B) m / factF m
        have hg_nn : ∀ m, (0 : FieldLeanRat) ≤ g m := fun m =>
          _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (powF_nonneg (natCastF_nonneg B) _) (factF_pos _)
        have heven_le : ∀ r : Nat,
            ctSum (fun j => g (2 * p + 2 + 2 * j)) r ≤
            ctSum (fun j => g (2 * p + 1 + j)) (2 * r + 1) := by
          intro r
          induction r with
          | zero =>
            change g (2 * p + 2) ≤ g (2 * p + 1) + g (2 * p + 2)
            have := _root_.AxiomaticCircuits.ord_add_le_add_right (hg_nn (2 * p + 1)) (g (2 * p + 2))
            rw [zero_add] at this; exact this
          | succ r' ih =>
            rw [ctSum_succ, show 2 * (r' + 1) + 1 = (2 * r' + 1) + 1 + 1 by rw [Nat.mul_succ],
                ctSum_succ, ctSum_succ]
            have hidx : 2 * p + 2 + 2 * (r' + 1) = 2 * p + 1 + ((2 * r' + 1) + 1 + 1) := by
              rw [Nat.mul_succ]
              change 2 * p + 2 + (2 * r' + 1 + 1) = 2 * p + 1 + (2 * r' + 1 + 1 + 1)
              rw [Nat.add_assoc (2 * p) 2, Nat.add_assoc (2 * p) 1,
                  Nat.add_comm 2 (2 * r' + 1 + 1), Nat.add_comm 1 (2 * r' + 1 + 1 + 1)]
            rw [hidx]
            have h1 := _root_.AxiomaticCircuits.ord_add_le_add_right ih (g (2 * p + 1 + ((2 * r' + 1) + 1 + 1)))
            have h2 : ctSum (fun j => g (2 * p + 1 + j)) (2 * r' + 1) ≤
                ctSum (fun j => g (2 * p + 1 + j)) (2 * r' + 1) +
                g (2 * p + 1 + ((2 * r' + 1) + 1)) := by
              have := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (hg_nn (2 * p + 1 + ((2 * r' + 1) + 1)))
                (ctSum (fun j => g (2 * p + 1 + j)) (2 * r' + 1))
              rw [add_zero] at this; exact this
            exact _root_.AxiomaticCircuits.hyst_le_trans h1 (_root_.AxiomaticCircuits.ord_add_le_add_right h2 _)
        have heq_sum : ctSum (fun j => g (2 * (p + 1 + j))) (q - (p + 1)) =
            ctSum (fun j => g (2 * p + 2 + 2 * j)) (q - (p + 1)) :=
          ctSum_congr (fun j _ => by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one])
        have hlen : 2 * (q - (p + 1)) + 1 = 2 * q - (2 * p + 1) := by
          have h1 : (2 * q - (2 * p + 1)) + (2 * p + 1) = 2 * q :=
            _root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos 1)))
          have h2 : (2 * (q - (p + 1)) + 1) + (2 * p + 1) = 2 * q := by
            have hq_sub : (q - (p + 1)) + (p + 1) = q := _root_.AxiomaticCircuits.nat_sub_add_cancel hlt
            calc (2 * (q - (p + 1)) + 1) + (2 * p + 1)
                = 2 * (q - (p + 1)) + (2 * p + 2) := by
                  rw [Nat.add_assoc, Nat.add_comm 1 (2 * p + 1), Nat.add_assoc]
              _ = 2 * ((q - (p + 1)) + (p + 1)) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
              _ = 2 * q := by rw [hq_sub]
          exact ct_nat_add_right_cancel (Eq.trans h2 h1.symm)
        rw [heq_sum, ← hlen]
        exact heven_le (q - (p + 1))
      have hp2 : ct_deg B k ≤ 2 * p :=
        Nat.le_trans hp (by rw [Nat.two_mul]; exact Nat.le_add_right p p)
      have htail := ct_expTail_le_invSucc B k (2 * p) (2 * q) hp2 (Nat.mul_le_mul_left 2 hpq)
      exact _root_.AxiomaticCircuits.hyst_le_trans (hsum_abs _) (_root_.AxiomaticCircuits.hyst_le_trans hsub_le htail)
  cases Nat.le_total d₁ d₂ with
  | inl hle => rw [ratAbs_sub_comm]; exact hpair d₁ d₂ hd₁ hle
  | inr hle => exact hpair d₂ d₁ hd₂ hle

private def ct_monoIdx (x : CauchyReal) (L : Nat) : Nat → Nat
  | 0 => natMax (x.mod 0) (x.mod (L - 1))
  | k + 1 => natMax (k + 1) (natMax (ct_monoIdx x L k) (x.mod (L * (k + 2) - 1)))

private theorem ct_monoIdx_ge_self (x : CauchyReal) (L : Nat) :
    ∀ k : Nat, k ≤ ct_monoIdx x L k
  | 0 => Nat.zero_le _
  | _ + 1 => le_natMax_left _ _

private theorem ct_monoIdx_ge_mod0 (x : CauchyReal) (L : Nat) :
    ∀ k : Nat, x.mod 0 ≤ ct_monoIdx x L k
  | 0 => le_natMax_left _ _
  | k + 1 => Nat.le_trans (ct_monoIdx_ge_mod0 x L k) (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _))

private theorem ct_monoIdx_ge_mod (x : CauchyReal) (L : Nat) :
    ∀ k : Nat, x.mod (L * (k + 1) - 1) ≤ ct_monoIdx x L k
  | 0 => by
    change x.mod (L * 1 - 1) ≤ natMax (x.mod 0) (x.mod (L - 1))
    rw [Nat.mul_one]; exact le_natMax_right _ _
  | _ + 1 => Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _)

private theorem ct_monoIdx_mono (x : CauchyReal) (L : Nat) {m n : Nat} (hmn : m ≤ n) :
    ct_monoIdx x L m ≤ ct_monoIdx x L n := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    rw [hm]; exact Nat.le_refl _
  | succ n' ih =>
    cases Nat.lt_or_eq_of_le hmn with
    | inl hlt =>
      exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt))
        (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _))
    | inr heq => rw [heq]; exact Nat.le_refl _

private theorem ct_ratNatCast_mul_invSucc (m k : Nat) (hm : 0 < m) :
    ratNatCast m * invSucc (m * (k + 1) - 1) = invSucc k := by
  have hm_pred : (m - 1) + 1 = m := _root_.AxiomaticCircuits.nat_sub_add_cancel hm
  rw [← hm_pred]
  exact invSucc_mul_eq

/-- Genuine continuum real cosine `realCos : CauchyReal → CauchyReal` from `cosTaylor`. -/
def realCos (x : CauchyReal) : CauchyReal :=
  mkRegularCauchy
    (fun n => cosTaylor (x.seq (ct_monoIdx x (ct_lipNat (realBound x)) (2 * n + 1)))
                        (ct_deg (realBound x) (2 * n + 1)))
    (fun k => k)
    (fun k m n hm hn => by
      let B := realBound x
      let L := ct_lipNat B
      let idx := fun j => ct_monoIdx x L (2 * j + 1)
      let deg := fun j => ct_deg B (2 * j + 1)
      have hkm : 2 * k + 1 ≤ 2 * m + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hm)
      have hkn : 2 * k + 1 ≤ 2 * n + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hn)
      have hbm : ratAbs (x.seq (idx m)) ≤ natCastF B := by
        rw [ct_natCastF_eq_ratNatCast]
        exact realBound_spec x (idx m) (ct_monoIdx_ge_mod0 x L (2 * m + 1))
      have hbn : ratAbs (x.seq (idx n)) ≤ natCastF B := by
        rw [ct_natCastF_eq_ratNatCast]
        exact realBound_spec x (idx n) (ct_monoIdx_ge_mod0 x L (2 * n + 1))
      have h1 : ratAbs (cosTaylor (x.seq (idx m)) (deg m) - cosTaylor (x.seq (idx m)) (deg n)) ≤
          invSucc (2 * k + 1) :=
        ct_cosTaylor_trunc_diff hbm (ct_deg_mono B hkm) (ct_deg_mono B hkn)
      have hdiff : ratAbs (x.seq (idx m) - x.seq (idx n)) ≤ invSucc (L * (2 * k + 2) - 1) :=
        x.cauchy (L * (2 * k + 2) - 1) (idx m) (idx n)
          (Nat.le_trans (ct_monoIdx_ge_mod x L (2 * k + 1)) (ct_monoIdx_mono x L hkm))
          (Nat.le_trans (ct_monoIdx_ge_mod x L (2 * k + 1)) (ct_monoIdx_mono x L hkn))
      have h2 : ratAbs (cosTaylor (x.seq (idx m)) (deg n) - cosTaylor (x.seq (idx n)) (deg n)) ≤
          invSucc (2 * k + 1) := by
        have hlip := _root_.AxiomaticCircuits.realCosTaylor_lip (natCastF_nonneg B) hbm hbn (deg n)
        have hub := ct_mul_le_mul_rat (ct_trigExpTaylor_le_lipNat B (2 * deg n)) hdiff
          (ratAbs_nonneg _) (ratNatCast_nonneg L)
        rw [ct_ratNatCast_mul_invSucc L (2 * k + 1) (ct_lipNat_pos B)] at hub
        exact _root_.AxiomaticCircuits.hyst_le_trans hlip hub
      have htri := ratAbs_sub_le (cosTaylor (x.seq (idx m)) (deg m))
        (cosTaylor (x.seq (idx m)) (deg n)) (cosTaylor (x.seq (idx n)) (deg n))
      have hsum := _root_.AxiomaticCircuits.hyst_add_le_add h1 h2
      rw [invSucc_add_invSucc_eq k] at hsum
      exact _root_.AxiomaticCircuits.hyst_le_trans htri hsum)

/-- Genuine continuum real sine `realSin : CauchyReal → CauchyReal` from `sinTaylor`. -/
def realSin (x : CauchyReal) : CauchyReal :=
  mkRegularCauchy
    (fun n => sinTaylor (x.seq (ct_monoIdx x (ct_lipNat (realBound x)) (2 * n + 1)))
                        (ct_deg (realBound x) (2 * n + 1)))
    (fun k => k)
    (fun k m n hm hn => by
      let B := realBound x
      let L := ct_lipNat B
      let idx := fun j => ct_monoIdx x L (2 * j + 1)
      let deg := fun j => ct_deg B (2 * j + 1)
      have hkm : 2 * k + 1 ≤ 2 * m + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hm)
      have hkn : 2 * k + 1 ≤ 2 * n + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hn)
      have hbm : ratAbs (x.seq (idx m)) ≤ natCastF B := by
        rw [ct_natCastF_eq_ratNatCast]
        exact realBound_spec x (idx m) (ct_monoIdx_ge_mod0 x L (2 * m + 1))
      have hbn : ratAbs (x.seq (idx n)) ≤ natCastF B := by
        rw [ct_natCastF_eq_ratNatCast]
        exact realBound_spec x (idx n) (ct_monoIdx_ge_mod0 x L (2 * n + 1))
      have h1 : ratAbs (sinTaylor (x.seq (idx m)) (deg m) - sinTaylor (x.seq (idx m)) (deg n)) ≤
          invSucc (2 * k + 1) :=
        ct_sinTaylor_trunc_diff hbm (ct_deg_mono B hkm) (ct_deg_mono B hkn)
      have hdiff : ratAbs (x.seq (idx m) - x.seq (idx n)) ≤ invSucc (L * (2 * k + 2) - 1) :=
        x.cauchy (L * (2 * k + 2) - 1) (idx m) (idx n)
          (Nat.le_trans (ct_monoIdx_ge_mod x L (2 * k + 1)) (ct_monoIdx_mono x L hkm))
          (Nat.le_trans (ct_monoIdx_ge_mod x L (2 * k + 1)) (ct_monoIdx_mono x L hkn))
      have h2 : ratAbs (sinTaylor (x.seq (idx m)) (deg n) - sinTaylor (x.seq (idx n)) (deg n)) ≤
          invSucc (2 * k + 1) := by
        have hlip := _root_.AxiomaticCircuits.realSinTaylor_lip (natCastF_nonneg B) hbm hbn (deg n)
        have hub := ct_mul_le_mul_rat (ct_trigExpTaylor_le_lipNat B (2 * deg n)) hdiff
          (ratAbs_nonneg _) (ratNatCast_nonneg L)
        rw [ct_ratNatCast_mul_invSucc L (2 * k + 1) (ct_lipNat_pos B)] at hub
        exact _root_.AxiomaticCircuits.hyst_le_trans hlip hub
      have htri := ratAbs_sub_le (sinTaylor (x.seq (idx m)) (deg m))
        (sinTaylor (x.seq (idx m)) (deg n)) (sinTaylor (x.seq (idx n)) (deg n))
      have hsum := _root_.AxiomaticCircuits.hyst_add_le_add h1 h2
      rw [invSucc_add_invSucc_eq k] at hsum
      exact _root_.AxiomaticCircuits.hyst_le_trans htri hsum)

/-- Genuine continuum real cardinal sine `realSinc : CauchyReal → CauchyReal` from `sincTaylor`. -/
def realSinc (x : CauchyReal) : CauchyReal :=
  mkRegularCauchy
    (fun n => sincTaylor (x.seq (ct_monoIdx x (ct_lipNat (realBound x)) (2 * n + 1)))
                         (ct_deg (realBound x) (2 * n + 1)))
    (fun k => k)
    (fun k m n hm hn => by
      let B := realBound x
      let L := ct_lipNat B
      let idx := fun j => ct_monoIdx x L (2 * j + 1)
      let deg := fun j => ct_deg B (2 * j + 1)
      have hkm : 2 * k + 1 ≤ 2 * m + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hm)
      have hkn : 2 * k + 1 ≤ 2 * n + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hn)
      have hbm : ratAbs (x.seq (idx m)) ≤ natCastF B := by
        rw [ct_natCastF_eq_ratNatCast]
        exact realBound_spec x (idx m) (ct_monoIdx_ge_mod0 x L (2 * m + 1))
      have hbn : ratAbs (x.seq (idx n)) ≤ natCastF B := by
        rw [ct_natCastF_eq_ratNatCast]
        exact realBound_spec x (idx n) (ct_monoIdx_ge_mod0 x L (2 * n + 1))
      have h1 : ratAbs (sincTaylor (x.seq (idx m)) (deg m) - sincTaylor (x.seq (idx m)) (deg n)) ≤
          invSucc (2 * k + 1) :=
        ct_sincTaylor_trunc_diff hbm (ct_deg_mono B hkm) (ct_deg_mono B hkn)
      have hdiff : ratAbs (x.seq (idx m) - x.seq (idx n)) ≤ invSucc (L * (2 * k + 2) - 1) :=
        x.cauchy (L * (2 * k + 2) - 1) (idx m) (idx n)
          (Nat.le_trans (ct_monoIdx_ge_mod x L (2 * k + 1)) (ct_monoIdx_mono x L hkm))
          (Nat.le_trans (ct_monoIdx_ge_mod x L (2 * k + 1)) (ct_monoIdx_mono x L hkn))
      have h2 : ratAbs (sincTaylor (x.seq (idx m)) (deg n) - sincTaylor (x.seq (idx n)) (deg n)) ≤
          invSucc (2 * k + 1) := by
        have hlip := ct_sincTaylor_lip (natCastF_nonneg B) hbm hbn (deg n)
        have hub := ct_mul_le_mul_rat (ct_trigExpTaylor_le_lipNat B (2 * deg n)) hdiff
          (ratAbs_nonneg _) (ratNatCast_nonneg L)
        rw [ct_ratNatCast_mul_invSucc L (2 * k + 1) (ct_lipNat_pos B)] at hub
        exact _root_.AxiomaticCircuits.hyst_le_trans hlip hub
      have htri := ratAbs_sub_le (sincTaylor (x.seq (idx m)) (deg m))
        (sincTaylor (x.seq (idx m)) (deg n)) (sincTaylor (x.seq (idx n)) (deg n))
      have hsum := _root_.AxiomaticCircuits.hyst_add_le_add h1 h2
      rw [invSucc_add_invSucc_eq k] at hsum
      exact _root_.AxiomaticCircuits.hyst_le_trans htri hsum)

/-- Half-difference cardinal sine `sinc((φ₁ - φ₀) / 2)` over `CauchyReal`. -/
def realSincHalfDiff (φ₀ φ₁ : CauchyReal) : CauchyReal :=
  realSinc (realMul (realOfRat (inv (ratNatCast 2))) (realSub φ₁ φ₀))

private def ct_evalStart (x : CauchyReal) (k : Nat) : Nat :=
  let L := ct_lipNat (realBound x)
  natMax k (natMax (x.mod 0) (x.mod (L * (2 * k + 2) - 1)))

private theorem ct_realCos_approx (x : CauchyReal) (k n D : Nat)
    (hn : ct_evalStart x k ≤ n) (hD : ct_deg (realBound x) (2 * k + 1) ≤ D) :
    ratAbs ((realCos x).seq n - cosTaylor (x.seq n) D) ≤ invSucc k := by
  let B := realBound x
  let L := ct_lipNat B
  let idx := ct_monoIdx x L (2 * n + 1)
  let dn := ct_deg B (2 * n + 1)
  have hnk : k ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hrest := Nat.le_trans (le_natMax_right _ _) hn
  have hn0 : x.mod 0 ≤ n := Nat.le_trans (le_natMax_left _ _) hrest
  have hnL : x.mod (L * (2 * k + 2) - 1) ≤ n := Nat.le_trans (le_natMax_right _ _) hrest
  have hidx_ge_n : n ≤ idx :=
    Nat.le_trans (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right n n) (Nat.le_succ _))
      (ct_monoIdx_ge_self x L (2 * n + 1))
  have hb_idx : ratAbs (x.seq idx) ≤ natCastF B := by
    rw [ct_natCastF_eq_ratNatCast]; exact realBound_spec x idx (ct_monoIdx_ge_mod0 x L _)
  have hb_n : ratAbs (x.seq n) ≤ natCastF B := by
    rw [ct_natCastF_eq_ratNatCast]; exact realBound_spec x n hn0
  have hdn : ct_deg B (2 * k + 1) ≤ dn :=
    ct_deg_mono B (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hnk))
  have h1 : ratAbs (cosTaylor (x.seq idx) dn - cosTaylor (x.seq idx) D) ≤ invSucc (2 * k + 1) :=
    ct_cosTaylor_trunc_diff hb_idx hdn hD
  have hdiff : ratAbs (x.seq idx - x.seq n) ≤ invSucc (L * (2 * k + 2) - 1) :=
    x.cauchy _ idx n (Nat.le_trans hnL hidx_ge_n) hnL
  have h2 : ratAbs (cosTaylor (x.seq idx) D - cosTaylor (x.seq n) D) ≤ invSucc (2 * k + 1) := by
    have hlip := _root_.AxiomaticCircuits.realCosTaylor_lip (natCastF_nonneg B) hb_idx hb_n D
    have hub := ct_mul_le_mul_rat (ct_trigExpTaylor_le_lipNat B (2 * D)) hdiff
      (ratAbs_nonneg _) (ratNatCast_nonneg L)
    rw [ct_ratNatCast_mul_invSucc L (2 * k + 1) (ct_lipNat_pos B)] at hub
    exact _root_.AxiomaticCircuits.hyst_le_trans hlip hub
  have htri := ratAbs_sub_le (cosTaylor (x.seq idx) dn) (cosTaylor (x.seq idx) D) (cosTaylor (x.seq n) D)
  have hsum := _root_.AxiomaticCircuits.hyst_add_le_add h1 h2
  rw [invSucc_add_invSucc_eq k] at hsum
  exact _root_.AxiomaticCircuits.hyst_le_trans htri hsum

private theorem ct_realSin_approx (x : CauchyReal) (k n D : Nat)
    (hn : ct_evalStart x k ≤ n) (hD : ct_deg (realBound x) (2 * k + 1) ≤ D) :
    ratAbs ((realSin x).seq n - sinTaylor (x.seq n) D) ≤ invSucc k := by
  let B := realBound x
  let L := ct_lipNat B
  let idx := ct_monoIdx x L (2 * n + 1)
  let dn := ct_deg B (2 * n + 1)
  have hnk : k ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hrest := Nat.le_trans (le_natMax_right _ _) hn
  have hn0 : x.mod 0 ≤ n := Nat.le_trans (le_natMax_left _ _) hrest
  have hnL : x.mod (L * (2 * k + 2) - 1) ≤ n := Nat.le_trans (le_natMax_right _ _) hrest
  have hidx_ge_n : n ≤ idx :=
    Nat.le_trans (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right n n) (Nat.le_succ _))
      (ct_monoIdx_ge_self x L (2 * n + 1))
  have hb_idx : ratAbs (x.seq idx) ≤ natCastF B := by
    rw [ct_natCastF_eq_ratNatCast]; exact realBound_spec x idx (ct_monoIdx_ge_mod0 x L _)
  have hb_n : ratAbs (x.seq n) ≤ natCastF B := by
    rw [ct_natCastF_eq_ratNatCast]; exact realBound_spec x n hn0
  have hdn : ct_deg B (2 * k + 1) ≤ dn :=
    ct_deg_mono B (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hnk))
  have h1 : ratAbs (sinTaylor (x.seq idx) dn - sinTaylor (x.seq idx) D) ≤ invSucc (2 * k + 1) :=
    ct_sinTaylor_trunc_diff hb_idx hdn hD
  have hdiff : ratAbs (x.seq idx - x.seq n) ≤ invSucc (L * (2 * k + 2) - 1) :=
    x.cauchy _ idx n (Nat.le_trans hnL hidx_ge_n) hnL
  have h2 : ratAbs (sinTaylor (x.seq idx) D - sinTaylor (x.seq n) D) ≤ invSucc (2 * k + 1) := by
    have hlip := _root_.AxiomaticCircuits.realSinTaylor_lip (natCastF_nonneg B) hb_idx hb_n D
    have hub := ct_mul_le_mul_rat (ct_trigExpTaylor_le_lipNat B (2 * D)) hdiff
      (ratAbs_nonneg _) (ratNatCast_nonneg L)
    rw [ct_ratNatCast_mul_invSucc L (2 * k + 1) (ct_lipNat_pos B)] at hub
    exact _root_.AxiomaticCircuits.hyst_le_trans hlip hub
  have htri := ratAbs_sub_le (sinTaylor (x.seq idx) dn) (sinTaylor (x.seq idx) D) (sinTaylor (x.seq n) D)
  have hsum := _root_.AxiomaticCircuits.hyst_add_le_add h1 h2
  rw [invSucc_add_invSucc_eq k] at hsum
  exact _root_.AxiomaticCircuits.hyst_le_trans htri hsum

private theorem ct_realSinc_approx (x : CauchyReal) (k n D : Nat)
    (hn : ct_evalStart x k ≤ n) (hD : ct_deg (realBound x) (2 * k + 1) ≤ D) :
    ratAbs ((realSinc x).seq n - sincTaylor (x.seq n) D) ≤ invSucc k := by
  let B := realBound x
  let L := ct_lipNat B
  let idx := ct_monoIdx x L (2 * n + 1)
  let dn := ct_deg B (2 * n + 1)
  have hnk : k ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hrest := Nat.le_trans (le_natMax_right _ _) hn
  have hn0 : x.mod 0 ≤ n := Nat.le_trans (le_natMax_left _ _) hrest
  have hnL : x.mod (L * (2 * k + 2) - 1) ≤ n := Nat.le_trans (le_natMax_right _ _) hrest
  have hidx_ge_n : n ≤ idx :=
    Nat.le_trans (Nat.le_trans (by rw [Nat.two_mul]; exact Nat.le_add_right n n) (Nat.le_succ _))
      (ct_monoIdx_ge_self x L (2 * n + 1))
  have hb_idx : ratAbs (x.seq idx) ≤ natCastF B := by
    rw [ct_natCastF_eq_ratNatCast]; exact realBound_spec x idx (ct_monoIdx_ge_mod0 x L _)
  have hb_n : ratAbs (x.seq n) ≤ natCastF B := by
    rw [ct_natCastF_eq_ratNatCast]; exact realBound_spec x n hn0
  have hdn : ct_deg B (2 * k + 1) ≤ dn :=
    ct_deg_mono B (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hnk))
  have h1 : ratAbs (sincTaylor (x.seq idx) dn - sincTaylor (x.seq idx) D) ≤ invSucc (2 * k + 1) :=
    ct_sincTaylor_trunc_diff hb_idx hdn hD
  have hdiff : ratAbs (x.seq idx - x.seq n) ≤ invSucc (L * (2 * k + 2) - 1) :=
    x.cauchy _ idx n (Nat.le_trans hnL hidx_ge_n) hnL
  have h2 : ratAbs (sincTaylor (x.seq idx) D - sincTaylor (x.seq n) D) ≤ invSucc (2 * k + 1) := by
    have hlip := ct_sincTaylor_lip (natCastF_nonneg B) hb_idx hb_n D
    have hub := ct_mul_le_mul_rat (ct_trigExpTaylor_le_lipNat B (2 * D)) hdiff
      (ratAbs_nonneg _) (ratNatCast_nonneg L)
    rw [ct_ratNatCast_mul_invSucc L (2 * k + 1) (ct_lipNat_pos B)] at hub
    exact _root_.AxiomaticCircuits.hyst_le_trans hlip hub
  have htri := ratAbs_sub_le (sincTaylor (x.seq idx) dn) (sincTaylor (x.seq idx) D) (sincTaylor (x.seq n) D)
  have hsum := _root_.AxiomaticCircuits.hyst_add_le_add h1 h2
  rw [invSucc_add_invSucc_eq k] at hsum
  exact _root_.AxiomaticCircuits.hyst_le_trans htri hsum



theorem realSin_zero : realSin realZero ≈ᵣ realZero :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs (sinTaylor (0 : FieldLeanRat) _ - 0) ≤ invSucc k
    rw [sinTaylor_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realCos_zero : realCos realZero ≈ᵣ realOne :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs (cosTaylor (0 : FieldLeanRat) _ - 1) ≤ invSucc k
    rw [cosTaylor_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realSincHalfDiff_diag (φ : CauchyReal) : realSincHalfDiff φ φ ≈ᵣ realOne := by
  intro k
  let z := realMul (realOfRat (inv (ratNatCast 2))) (realSub φ φ)
  refine ⟨ct_evalStart z k, fun n hn => ?_⟩
  have hz_n : z.seq n = 0 := by
    change inv (ratNatCast 2) * (φ.seq n + -(φ.seq n)) = 0
    rw [add_neg_cancel, mul_zero]
  let D := ct_deg (realBound z) (2 * k + 1)
  have hap := ct_realSinc_approx z k n D hn (Nat.le_refl D)
  have hs0 : sincTaylor (0 : FieldLeanRat) D = 1 := by
    induction D with
    | zero =>
      change 1 * (1 / factF 1) = 1
      have hf1 : factF (F := FieldLeanRat) 1 = 1 := by
        rw [factF_succ, natCastF_one, one_mul]; exact natCastF_one
      rw [one_mul, hf1, _root_.AxiomaticCircuits.ord_div_one]
    | succ m ih =>
      change sincTaylor (0 : FieldLeanRat) m + sincTerm 0 (m + 1) = 1
      have hz : sincTerm (0 : FieldLeanRat) (m + 1) = 0 := by
        unfold sincTerm
        rw [Nat.mul_succ 2 m, powF_succ (0 : FieldLeanRat) (2 * m + 1),
            mul_zero, div_eq_mul_inv, zero_mul, mul_zero]
      rw [ih, hz, add_zero]
  change ratAbs ((realSinc z).seq n - 1) ≤ invSucc k
  rwa [hz_n, hs0] at hap

private theorem ct_sq_diff_le_five {a b : FieldLeanRat}
    (hb : ratAbs b ≤ 2) (hab : ratAbs (a - b) ≤ 1) :
    ratAbs (a * a - b * b) ≤ ratNatCast 5 * ratAbs (a - b) := by
  have hfac : a * a - b * b = (a - b) * (a + b) := by
    rw [sub_mul, mul_add, mul_add, mul_comm b a, sub_eq_add_neg (a * a + a * b), neg_add,
        add_assoc (a * a), ← add_assoc (a * b), add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have hapb : a + b = (a - b) + (b + b) := by
    rw [sub_eq_add_neg, add_assoc, ← add_assoc (-b) b b, neg_add_cancel, zero_add]
  have hab_sum : ratAbs (a + b) ≤ ratNatCast 5 := by
    rw [hapb]
    have h1 := ratAbs_add_le (a - b) (b + b)
    have h2 := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le b b) (_root_.AxiomaticCircuits.hyst_add_le_add hb hb)
    have h5 : (1 : FieldLeanRat) + (2 + 2) = ratNatCast 5 := by decide
    rw [← h5]
    exact _root_.AxiomaticCircuits.hyst_le_trans h1 (_root_.AxiomaticCircuits.hyst_add_le_add hab h2)
  rw [hfac, ratAbs_mul, mul_comm]
  exact _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hab_sum (ratAbs_nonneg _)

/-- **Continuum Pythagorean Unit-Circle Identity**: `sin²(φ) + cos²(φ) ≈ᵣ 1`. -/
theorem real_pythagoras (φ : CauchyReal) :
    realAdd (realMul (realSin φ) (realSin φ)) (realMul (realCos φ) (realCos φ)) ≈ᵣ realOne := by
  intro k
  let m4 := 4 * k + 3
  let j_err := 5 * (m4 + 1) - 1
  refine ⟨ct_evalStart φ j_err, fun n hn => ?_⟩
  let q := φ.seq n
  match (sin_cos_eventually_bounded_two q).1,
        (sin_cos_eventually_bounded_two q).2,
        pythagoras_tendstoZero isArchimedean_FieldLeanRat q (invSucc m4) (invSucc_pos m4) with
  | ⟨Ns, hNs⟩, ⟨Nc, hNc⟩, ⟨Np, hNp⟩ =>
    let D := natMax (natMax Ns Nc) (natMax Np (ct_deg (realBound φ) (2 * j_err + 1)))
    have hDs : Ns ≤ D := Nat.le_trans (le_natMax_left _ _) (le_natMax_left _ _)
    have hDc : Nc ≤ D := Nat.le_trans (le_natMax_right _ _) (le_natMax_left _ _)
    have hDp : Np ≤ D := Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _)
    have hDdeg : ct_deg (realBound φ) (2 * j_err + 1) ≤ D :=
      Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _)
    have hs_ap := ct_realSin_approx φ j_err n D hn hDdeg
    have hc_ap := ct_realCos_approx φ j_err n D hn hDdeg
    have hs_b := ct_ratAbs_le_of_two_sided (hNs D hDs).1 (hNs D hDs).2
    have hc_b := ct_ratAbs_le_of_two_sided (hNc D hDc).1 (hNc D hDc).2
    have hj_le1 : invSucc j_err ≤ 1 := by
      have h0 : invSucc 0 = 1 := by decide
      rw [← h0]; exact invSucc_le_invSucc (Nat.zero_le _)
    have h5_cancel : ratNatCast 5 * invSucc j_err = invSucc m4 :=
      ct_ratNatCast_mul_invSucc 5 m4 (Nat.succ_pos 4)
    have hds : ratAbs ((realSin φ).seq n * (realSin φ).seq n - sinTaylor q D * sinTaylor q D) ≤
        invSucc m4 := by
      have hm5 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hs_ap (ratNatCast_nonneg 5)
      rw [h5_cancel] at hm5
      exact _root_.AxiomaticCircuits.hyst_le_trans (ct_sq_diff_le_five hs_b (_root_.AxiomaticCircuits.hyst_le_trans hs_ap hj_le1)) hm5
    have hdc : ratAbs ((realCos φ).seq n * (realCos φ).seq n - cosTaylor q D * cosTaylor q D) ≤
        invSucc m4 := by
      have hm5 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hc_ap (ratNatCast_nonneg 5)
      rw [h5_cancel] at hm5
      exact _root_.AxiomaticCircuits.hyst_le_trans (ct_sq_diff_le_five hc_b (_root_.AxiomaticCircuits.hyst_le_trans hc_ap hj_le1)) hm5
    have hpyth : ratAbs ((sinTaylor q D * sinTaylor q D + cosTaylor q D * cosTaylor q D) - 1) ≤ invSucc m4 :=
      ct_ratAbs_le_of_two_sided (le_of_lt (hNp D hDp).1) (le_of_lt (hNp D hDp).2)
    change ratAbs (((realSin φ).seq n * (realSin φ).seq n + (realCos φ).seq n * (realCos φ).seq n) - 1) ≤ invSucc k
    let S1 := (realSin φ).seq n * (realSin φ).seq n
    let C1 := (realCos φ).seq n * (realCos φ).seq n
    let S2 := sinTaylor q D * sinTaylor q D
    let C2 := cosTaylor q D * cosTaylor q D
    have hdecomp : (S1 + C1) - 1 = ((S1 - S2) + (C1 - C2)) + ((S2 + C2) - 1) := by
      rw [sub_eq_add_neg S1, sub_eq_add_neg C1, add_add_add_comm S1 (-S2) C1 (-C2),
          sub_eq_add_neg (S2 + C2),
          ← add_assoc ((S1 + C1) + (-S2 + -C2)) (S2 + C2) (-1),
          add_assoc (S1 + C1) (-S2 + -C2) (S2 + C2),
          ← neg_add S2 C2, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    rw [hdecomp]
    have htri := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _)
      (_root_.AxiomaticCircuits.hyst_add_le_add (_root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add hds hdc)) hpyth)
    have h4 : (invSucc m4 + invSucc m4) + invSucc m4 ≤ invSucc k := by
      have hnn := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (invSucc_nonneg m4) ((invSucc m4 + invSucc m4) + invSucc m4)
      rw [add_zero] at hnn
      have hsum4 : ((invSucc m4 + invSucc m4) + invSucc m4) + invSucc m4 = invSucc k :=
        invSucc_add4_eq k
      rwa [hsum4] at hnn
    exact _root_.AxiomaticCircuits.hyst_le_trans htri h4

private theorem ct_ring_prod_diff (sm1 sd1 sm2 sd2 dq : FieldLeanRat) :
    (sm1 * sd1) * dq - (sm2 * sd2) * dq =
      (sm1 * dq) * (sd1 - sd2) + (sd2 * dq) * (sm1 - sm2) := by
  have h1 : (sm1 * dq) * (sd1 - sd2) = (sm1 * sd1) * dq - (sm1 * sd2) * dq := by
    rw [mul_sub,
        mul_assoc sm1 dq sd1, mul_comm dq sd1, ← mul_assoc sm1 sd1 dq,
        mul_assoc sm1 dq sd2, mul_comm dq sd2, ← mul_assoc sm1 sd2 dq]
  have h2 : (sd2 * dq) * (sm1 - sm2) = (sm1 * sd2) * dq - (sm2 * sd2) * dq := by
    rw [mul_sub,
        mul_comm (sd2 * dq) sm1, ← mul_assoc sm1 sd2 dq,
        mul_comm (sd2 * dq) sm2, ← mul_assoc sm2 sd2 dq]
  rw [h1, h2]
  exact (_root_.AxiomaticCircuits.shared_503_ct_telescope ((sm1 * sd1) * dq) ((sm1 * sd2) * dq) ((sm2 * sd2) * dq)).symm

private theorem ct_ring_jos_master (c0_1 c1_1 c0_2 c1_2 sm1 sd1 q0 q1 R2 : FieldLeanRat) :
    ((1 + -c1_1) + -(1 + -c0_1)) - ((sm1 * sd1) * (q1 + -q0)) =
      ((c0_1 - c0_2) - (c1_1 - c1_2)) +
      ((((1 - c1_2) - (1 - c0_2)) - R2) - ((sm1 * sd1) * (q1 - q0) - R2)) := by
  have h1 : (1 + -c1_1) + -(1 + -c0_1) = c0_1 - c1_1 := by
    rw [← sub_eq_add_neg 1 c1_1, ← sub_eq_add_neg 1 c0_1,
        ← sub_eq_add_neg (1 - c1_1) (1 - c0_1)]
    exact ct_one_sub_sub_one_sub c1_1 c0_1
  have h2 : (1 - c1_2) - (1 - c0_2) = c0_2 - c1_2 := ct_one_sub_sub_one_sub c1_2 c0_2
  have h3 : (sm1 * sd1) * (q1 + -q0) = (sm1 * sd1) * (q1 - q0) := by
    rw [← sub_eq_add_neg q1 q0]
  rw [h1, h2, h3, ct_sub_sub_sub_cancel_right (c0_2 - c1_2) ((sm1 * sd1) * (q1 - q0)) R2]
  let A := c0_1 - c0_2
  let B := c1_1 - c1_2
  let C := c0_2 - c1_2
  let R1 := (sm1 * sd1) * (q1 - q0)
  change (c0_1 - c1_1) - R1 = (A - B) + (C - R1)
  have hAC : (A - B) + C = c0_1 - c1_1 := by
    have hshift : (A - B) + C = (A + C) - B := by
      rw [sub_eq_add_neg A B, add_assoc A (-B) C, add_comm (-B) C,
          ← add_assoc A C (-B), ← sub_eq_add_neg (A + C) B]
    rw [hshift]
    have htel : A + C = c0_1 - c1_2 := _root_.AxiomaticCircuits.shared_503_ct_telescope c0_1 c0_2 c1_2
    rw [htel]
    exact ct_sub_sub_sub_cancel_right c0_1 c1_1 c1_2
  have hassoc : (A - B) + (C - R1) = ((A - B) + C) - R1 := by
    rw [sub_eq_add_neg C R1, ← add_assoc (A - B) C (-R1), ← sub_eq_add_neg ((A - B) + C) R1]
  rw [hassoc, hAC]

private theorem ct_ring_cos_pi (cp c2q s2 c2 : FieldLeanRat) :
    cp - (-1) = ((cp - c2q) + (c2q - (1 - 2 * s2))) +
      ((-(2 * ((s2 + c2) - 1))) + 2 * c2) := by
  have hleft : (cp - c2q) + (c2q - (1 - 2 * s2)) = cp - (1 - 2 * s2) :=
    _root_.AxiomaticCircuits.shared_503_ct_telescope cp c2q (1 - 2 * s2)
  have hright : (-(2 * ((s2 + c2) - 1))) + 2 * c2 = (1 - 2 * s2) - (-1) := by
    have hm : (2 : FieldLeanRat) * ((s2 + c2) - 1) = (2 * s2 + 2 * c2) - 2 := by
      rw [mul_sub, mul_add, mul_one]
    have hn : -(((2 : FieldLeanRat) * s2 + 2 * c2) - 2) = (2 - 2 * s2) - 2 * c2 := by
      rw [neg_sub, sub_eq_add_neg 2 (2 * s2 + 2 * c2), neg_add,
          ← add_assoc 2 (-(2 * s2)) (-(2 * c2)),
          ← sub_eq_add_neg 2 (2 * s2), ← sub_eq_add_neg (2 - 2 * s2) (2 * c2)]
    rw [hm, hn, sub_add_cancel (2 - 2 * s2) (2 * c2)]
    have h2 : (2 : FieldLeanRat) - 2 * s2 = (1 - 2 * s2) - (-1) := by
      rw [sub_eq_add_neg (1 - 2 * s2) (-1), neg_neg, sub_eq_add_neg 1 (2 * s2),
          add_assoc 1 (-(2 * s2)) 1, add_comm (-(2 * s2)) 1, ← add_assoc 1 1 (-(2 * s2))]
      change (2 : FieldLeanRat) - 2 * s2 = 2 + -(2 * s2)
      exact sub_eq_add_neg 2 (2 * s2)
    exact h2
  rw [hleft, hright]
  exact (_root_.AxiomaticCircuits.shared_503_ct_telescope cp (1 - 2 * s2) (-1)).symm

/-- **Continuum Josephson Difference-to-Product Secant Identity** over `CauchyReal`. -/
theorem real_josephson_cos_diff_secant (φ₀ φ₁ : CauchyReal) :
    realSub (realSub realOne (realCos φ₁)) (realSub realOne (realCos φ₀)) ≈ᵣ
      realMul (realMul (realSin (realMul (realOfRat (inv (ratNatCast 2))) (realAdd φ₀ φ₁)))
                       (realSincHalfDiff φ₀ φ₁))
              (realSub φ₁ φ₀) := by
  intro k
  let hhalf := realOfRat (inv (ratNatCast 2))
  let mid := realMul hhalf (realAdd φ₀ φ₁)
  let hdiff := realMul hhalf (realSub φ₁ φ₀)
  let B_all := realBound φ₀ + realBound φ₁ + 1
  let m8 := 8 * (k + 1) - 1
  let C_fac := 3 * B_all + 4
  let C_scale := C_fac * (m8 + 1) - 1
  let N := natMax (natMax (φ₀.mod 0) (φ₁.mod 0))
    (natMax (natMax (ct_evalStart φ₀ m8) (ct_evalStart φ₁ m8))
            (natMax (ct_evalStart mid C_scale) (ct_evalStart hdiff C_scale)))
  refine ⟨N, fun n hn => ?_⟩
  have hn_0 := Nat.le_trans (le_natMax_left _ _) hn
  have hn_r := Nat.le_trans (le_natMax_right _ _) hn
  have hn_a := Nat.le_trans (le_natMax_left _ _) hn_r
  have hn_b := Nat.le_trans (le_natMax_right _ _) hn_r
  have hn_φ0_0 : φ₀.mod 0 ≤ n := Nat.le_trans (le_natMax_left _ _) hn_0
  have hn_φ1_0 : φ₁.mod 0 ≤ n := Nat.le_trans (le_natMax_right _ _) hn_0
  have hn_e0 : ct_evalStart φ₀ m8 ≤ n := Nat.le_trans (le_natMax_left _ _) hn_a
  have hn_e1 : ct_evalStart φ₁ m8 ≤ n := Nat.le_trans (le_natMax_right _ _) hn_a
  have hn_em : ct_evalStart mid C_scale ≤ n := Nat.le_trans (le_natMax_left _ _) hn_b
  have hn_ed : ct_evalStart hdiff C_scale ≤ n := Nat.le_trans (le_natMax_right _ _) hn_b
  let q₀ := φ₀.seq n
  let q₁ := φ₁.seq n
  have hmid_seq : mid.seq n = (q₀ + q₁) / 2 := by
    change inv (ratNatCast 2) * (q₀ + q₁) = (q₀ + q₁) / 2
    have h2 : ratNatCast 2 = (2 : FieldLeanRat) := by decide
    rw [h2, mul_comm, ← div_eq_mul_inv]
  have hhdiff_seq : hdiff.seq n = (q₁ - q₀) / 2 := by
    change inv (ratNatCast 2) * (q₁ + -q₀) = (q₁ - q₀) / 2
    have h2 : ratNatCast 2 = (2 : FieldLeanRat) := by decide
    rw [h2, mul_comm, ← sub_eq_add_neg, ← div_eq_mul_inv]
  have hdiff_bound : ratAbs (q₁ - q₀) ≤ ratNatCast B_all := by
    have hb0 : ratAbs q₀ ≤ ratNatCast (realBound φ₀) := realBound_spec φ₀ n hn_φ0_0
    have hb1 : ratAbs q₁ ≤ ratNatCast (realBound φ₁) := realBound_spec φ₁ n hn_φ1_0
    have h1 : ratAbs (q₁ - q₀) ≤ ratNatCast (realBound φ₁) + ratNatCast (realBound φ₀) := by
      rw [sub_eq_add_neg]
      have ht := ratAbs_add_le q₁ (-q₀)
      rw [ratAbs_neg] at ht
      exact _root_.AxiomaticCircuits.hyst_le_trans ht (_root_.AxiomaticCircuits.hyst_add_le_add hb1 hb0)
    rw [add_comm (ratNatCast (realBound φ₁)), ← ratNatCast_add] at h1
    exact _root_.AxiomaticCircuits.hyst_le_trans h1 (ratNatCast_le_mono (Nat.le_succ _))
  match (sin_cos_eventually_bounded_two ((q₀ + q₁) / 2)).1,
        (sin_cos_eventually_bounded_two ((q₁ - q₀) / 2)).1,
        josephson_cos_diff_secant_tendstoZero isArchimedean_FieldLeanRat q₀ q₁
          (invSucc m8) (invSucc_pos m8) with
  | ⟨Nsm, hNsm⟩, ⟨Nsd, hNsd⟩, ⟨Nj, hNj⟩ =>
    let D_hi := natMax (natMax (ct_deg (realBound φ₀) (2 * m8 + 1)) (ct_deg (realBound φ₁) (2 * m8 + 1)))
                       (natMax (ct_deg (realBound mid) (2 * C_scale + 1)) (ct_deg (realBound hdiff) (2 * C_scale + 1)))
    let D := natMax (natMax Nsm (natMax Nsd Nj)) D_hi
    have hDsm : Nsm ≤ D := Nat.le_trans (le_natMax_left _ _) (le_natMax_left _ _)
    have hDsd : Nsd ≤ D := Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) (le_natMax_left _ _))
    have hDj : Nj ≤ D := Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) (le_natMax_left _ _))
    have hDr : D_hi ≤ D := le_natMax_right _ _
    have hD0 : ct_deg (realBound φ₀) (2 * m8 + 1) ≤ D :=
      Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_left _ _) hDr)
    have hD1 : ct_deg (realBound φ₁) (2 * m8 + 1) ≤ D :=
      Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_left _ _) hDr)
    have hDm : ct_deg (realBound mid) (2 * C_scale + 1) ≤ D :=
      Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hDr)
    have hDd : ct_deg (realBound hdiff) (2 * C_scale + 1) ≤ D :=
      Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hDr)
    have hc0 := ct_realCos_approx φ₀ m8 n D hn_e0 hD0
    have hc1 := ct_realCos_approx φ₁ m8 n D hn_e1 hD1
    have hsm := ct_realSin_approx mid C_scale n D hn_em hDm
    have hsd := ct_realSinc_approx hdiff C_scale n D hn_ed hDd
    rw [hmid_seq] at hsm
    rw [hhdiff_seq] at hsd
    have hjos : ratAbs (((1 - cosTaylor q₁ D) - (1 - cosTaylor q₀ D)) -
        (sinTaylor ((q₀ + q₁) / 2) D * sincTaylor ((q₁ - q₀) / 2) D) * (q₁ - q₀)) ≤ invSucc m8 :=
      ct_ratAbs_le_of_two_sided (le_of_lt (hNj D hDj).1) (le_of_lt (hNj D hDj).2)
    let sm1 := (realSin mid).seq n
    let sd1 := (realSinc hdiff).seq n
    let sm2 := sinTaylor ((q₀ + q₁) / 2) D
    let sd2 := sincTaylor ((q₁ - q₀) / 2) D
    have hsm2_b : ratAbs sm2 ≤ 2 := ct_ratAbs_le_of_two_sided (hNsm D hDsm).1 (hNsm D hDsm).2
    have hsd_sin_b : ratAbs (sinTaylor ((q₁ - q₀) / 2) D) ≤ 2 :=
      ct_ratAbs_le_of_two_sided (hNsd D hDsd).1 (hNsd D hDsd).2
    have hC_le1 : invSucc C_scale ≤ 1 := by
      have h0 : invSucc 0 = 1 := by decide
      rw [← h0]; exact invSucc_le_invSucc (Nat.zero_le _)
    have hsm1_b : ratAbs sm1 ≤ ratNatCast 3 := by
      have h1 : sm1 = (sm1 - sm2) + sm2 := (sub_add_cancel sm1 sm2).symm
      rw [h1]
      have h2 := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add (_root_.AxiomaticCircuits.hyst_le_trans hsm hC_le1) hsm2_b)
      have h3 : (1 : FieldLeanRat) + 2 = ratNatCast 3 := by decide
      rwa [h3] at h2
    have hsd2_mul_b : ratAbs (sd2 * (q₁ - q₀)) ≤ ratNatCast 4 := by
      let dh := (q₁ - q₀) / 2
      have hq_eq : q₁ - q₀ = 2 * dh := by
        dsimp only [dh]; rw [mul_comm 2, div_mul_cancel _ two_ne_zero]
      have hrew : sd2 * (q₁ - q₀) = 2 * sinTaylor ((q₁ - q₀) / 2) D := by
        calc sd2 * (q₁ - q₀)
            = sd2 * (2 * dh) := by rw [hq_eq]
          _ = 2 * (dh * sd2) := by
              rw [← mul_assoc, mul_comm sd2 2, mul_assoc, mul_comm sd2 dh]
          _ = 2 * sinTaylor ((q₁ - q₀) / 2) D := by
              dsimp only [dh, sd2]; rw [mul_sincTaylor_eq_sinTaylor]
      rw [hrew, ratAbs_mul, ratAbs_of_nonneg (le_of_lt (two_pos (F := FieldLeanRat)))]
      have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hsd_sin_b (le_of_lt (two_pos (F := FieldLeanRat)))
      have h22 : (2 : FieldLeanRat) * 2 = ratNatCast 4 := by decide
      rwa [h22] at hm
    have hC_cancel : ratNatCast C_fac * invSucc C_scale = invSucc m8 :=
      ct_ratNatCast_mul_invSucc C_fac m8 (Nat.succ_pos _)
    have hprod_diff : ratAbs ((sm1 * sd1) * (q₁ - q₀) - (sm2 * sd2) * (q₁ - q₀)) ≤
        invSucc m8 + invSucc m8 := by
      have hsplit : (sm1 * sd1) * (q₁ - q₀) - (sm2 * sd2) * (q₁ - q₀) =
          (sm1 * (q₁ - q₀)) * (sd1 - sd2) + (sd2 * (q₁ - q₀)) * (sm1 - sm2) :=
        ct_ring_prod_diff sm1 sd1 sm2 sd2 (q₁ - q₀)
      rw [hsplit]
      have ha : ratAbs ((sm1 * (q₁ - q₀)) * (sd1 - sd2)) ≤ invSucc m8 := by
        rw [ratAbs_mul, ratAbs_mul]
        have h1 := ct_mul_le_mul_rat (ct_mul_le_mul_rat hsm1_b hdiff_bound (ratAbs_nonneg _) (ratNatCast_nonneg 3))
          hsd (ratAbs_nonneg _) (mul_nonneg (ratNatCast_nonneg 3) (ratNatCast_nonneg B_all))
        rw [← ratNatCast_mul] at h1
        have hle_C : ratNatCast (3 * B_all) ≤ ratNatCast C_fac :=
          ratNatCast_le_mono (Nat.le_add_right (3 * B_all) 4)
        have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hle_C (invSucc_nonneg C_scale)
        rw [hC_cancel] at h2
        exact _root_.AxiomaticCircuits.hyst_le_trans h1 h2
      have hb : ratAbs ((sd2 * (q₁ - q₀)) * (sm1 - sm2)) ≤ invSucc m8 := by
        rw [ratAbs_mul]
        have h1 := ct_mul_le_mul_rat hsd2_mul_b hsm (ratAbs_nonneg _) (ratNatCast_nonneg 4)
        have hle_C : ratNatCast 4 ≤ ratNatCast C_fac :=
          ratNatCast_le_mono (Nat.le_add_left 4 (3 * B_all))
        have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hle_C (invSucc_nonneg C_scale)
        rw [hC_cancel] at h2
        exact _root_.AxiomaticCircuits.hyst_le_trans h1 h2
      exact _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add ha hb)
    -- Combine LHS diff, jos diff, and RHS diff (total 5 copies of invSucc m8 ≤ 6 copies ≤ invSucc k)
    let c0_1 := (realCos φ₀).seq n
    let c1_1 := (realCos φ₁).seq n
    let c0_2 := cosTaylor q₀ D
    let c1_2 := cosTaylor q₁ D
    let R1 := (sm1 * sd1) * (q₁ - q₀)
    let R2 := (sm2 * sd2) * (q₁ - q₀)
    change ratAbs (((1 + -c1_1) + -(1 + -c0_1)) - ((sm1 * sd1) * (q₁ + -q₀))) ≤ invSucc k
    have hlhs_simp : ((1 + -c1_1) + -(1 + -c0_1)) - ((sm1 * sd1) * (q₁ + -q₀)) =
        ((c0_1 - c0_2) - (c1_1 - c1_2)) +
        ((((1 - c1_2) - (1 - c0_2)) - R2) - (R1 - R2)) :=
      ct_ring_jos_master c0_1 c1_1 c0_2 c1_2 sm1 sd1 q₀ q₁ R2
    rw [hlhs_simp]
    have h_c : ratAbs ((c0_1 - c0_2) - (c1_1 - c1_2)) ≤ invSucc m8 + invSucc m8 := by
      rw [sub_eq_add_neg]
      have ht := ratAbs_add_le (c0_1 - c0_2) (-(c1_1 - c1_2))
      rw [ratAbs_neg] at ht
      exact _root_.AxiomaticCircuits.hyst_le_trans ht (_root_.AxiomaticCircuits.hyst_add_le_add hc0 hc1)
    have h_jr : ratAbs ((((1 - c1_2) - (1 - c0_2)) - R2) - (R1 - R2)) ≤
        (invSucc m8 + invSucc m8) + (invSucc m8 + invSucc m8) := by
      rw [sub_eq_add_neg]
      have ht := ratAbs_add_le (((1 - c1_2) - (1 - c0_2)) - R2) (-(R1 - R2))
      rw [ratAbs_neg] at ht
      have hj2 : ratAbs (((1 - c1_2) - (1 - c0_2)) - R2) ≤ invSucc m8 + invSucc m8 := by
        have hnn := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (invSucc_nonneg m8) (invSucc m8)
        rw [add_zero] at hnn
        exact _root_.AxiomaticCircuits.hyst_le_trans hjos hnn
      exact _root_.AxiomaticCircuits.hyst_le_trans ht (_root_.AxiomaticCircuits.hyst_add_le_add hj2 hprod_diff)
    have htot := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add h_c h_jr)
    have hrearr : (invSucc m8 + invSucc m8) + ((invSucc m8 + invSucc m8) + (invSucc m8 + invSucc m8)) =
        (((invSucc m8 + invSucc m8) + (invSucc m8 + invSucc m8)) + (invSucc m8 + invSucc m8)) := by
      rw [add_comm (invSucc m8 + invSucc m8) _]
    rw [hrearr] at htot
    exact _root_.AxiomaticCircuits.hyst_le_trans htot (_root_.AxiomaticCircuits.shared_677_cae_invSucc_6_le_8 k)

private theorem ct_invSucc_3_le_4 (k : Nat) :
    let e := invSucc (4 * (k + 1) - 1)
    (e + e) + e ≤ invSucc k := by
  intro e
  have hm2 : 0 < 2 * (k + 1) := Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos k)
  have h4_2 : e + e = invSucc (2 * (k + 1) - 1) := by
    have h := _root_.AxiomaticCircuits.shared_367_ct_invSucc_double_eq (2 * (k + 1)) hm2
    have heq : 2 * (2 * (k + 1)) = 4 * (k + 1) := by rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux]
    rwa [heq] at h
  have h2_1 : invSucc (2 * (k + 1) - 1) + invSucc (2 * (k + 1) - 1) = invSucc k :=
    _root_.AxiomaticCircuits.shared_367_ct_invSucc_double_eq (k + 1) (Nat.succ_pos k)
  have h1_le_2 : e ≤ invSucc (2 * (k + 1) - 1) := by
    have hnn := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (invSucc_nonneg (4 * (k + 1) - 1)) e
    rw [add_zero, h4_2] at hnn
    exact hnn
  rw [h4_2]
  have hsum := _root_.AxiomaticCircuits.hyst_add_le_add (le_refl (invSucc (2 * (k + 1) - 1))) h1_le_2
  rwa [h2_1] at hsum

/-- **Setoid Congruence of `realCos`**: `x ≈ᵣ y → realCos x ≈ᵣ realCos y`. -/
theorem realCos_congr {x y : CauchyReal} (hxy : x ≈ᵣ y) : realCos x ≈ᵣ realCos y := by
  intro k
  let m4 := 4 * (k + 1) - 1
  let B := natMax (realBound x) (realBound y)
  let L := ct_lipNat B
  let j_xy := L * (m4 + 1) - 1
  let D := natMax (ct_deg (realBound x) (2 * m4 + 1)) (ct_deg (realBound y) (2 * m4 + 1))
  rcases hxy j_xy with ⟨Nxy, hNxy⟩
  let N0 := natMax (natMax (ct_evalStart x m4) (ct_evalStart y m4))
                   (natMax Nxy (natMax (x.mod 0) (y.mod 0)))
  refine ⟨N0, fun n hn => ?_⟩
  have hn_l := Nat.le_trans (le_natMax_left _ _) hn
  have hn_r := Nat.le_trans (le_natMax_right _ _) hn
  have hn_ex : ct_evalStart x m4 ≤ n := Nat.le_trans (le_natMax_left _ _) hn_l
  have hn_ey : ct_evalStart y m4 ≤ n := Nat.le_trans (le_natMax_right _ _) hn_l
  have hn_Nxy : Nxy ≤ n := Nat.le_trans (le_natMax_left _ _) hn_r
  have hn_x0 : x.mod 0 ≤ n := Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hn_r)
  have hn_y0 : y.mod 0 ≤ n := Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hn_r)
  have h1 : ratAbs ((realCos x).seq n - cosTaylor (x.seq n) D) ≤ invSucc m4 :=
    ct_realCos_approx x m4 n D hn_ex (le_natMax_left _ _)
  have h3_rev : ratAbs ((realCos y).seq n - cosTaylor (y.seq n) D) ≤ invSucc m4 :=
    ct_realCos_approx y m4 n D hn_ey (le_natMax_right _ _)
  have h3 : ratAbs (cosTaylor (y.seq n) D - (realCos y).seq n) ≤ invSucc m4 := by
    rw [ratAbs_sub_comm]; exact h3_rev
  have hbx : ratAbs (x.seq n) ≤ natCastF B := by
    have hspec := realBound_spec x n hn_x0
    rw [← ct_natCastF_eq_ratNatCast] at hspec
    exact _root_.AxiomaticCircuits.hyst_le_trans hspec (natCastF_le_mono (le_natMax_left _ _))
  have hby : ratAbs (y.seq n) ≤ natCastF B := by
    have hspec := realBound_spec y n hn_y0
    rw [← ct_natCastF_eq_ratNatCast] at hspec
    exact _root_.AxiomaticCircuits.hyst_le_trans hspec (natCastF_le_mono (le_natMax_right _ _))
  have h2 : ratAbs (cosTaylor (x.seq n) D - cosTaylor (y.seq n) D) ≤ invSucc m4 := by
    have hlip := _root_.AxiomaticCircuits.realCosTaylor_lip (natCastF_nonneg B) hbx hby D
    have hub := ct_mul_le_mul_rat (ct_trigExpTaylor_le_lipNat B (2 * D)) (hNxy n hn_Nxy)
      (ratAbs_nonneg _) (ratNatCast_nonneg L)
    rw [ct_ratNatCast_mul_invSucc L m4 (ct_lipNat_pos B)] at hub
    exact _root_.AxiomaticCircuits.hyst_le_trans hlip hub
  have h12 := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_sub_le ((realCos x).seq n) (cosTaylor (x.seq n) D) (cosTaylor (y.seq n) D))
    (_root_.AxiomaticCircuits.hyst_add_le_add h1 h2)
  have h123 := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_sub_le ((realCos x).seq n) (cosTaylor (y.seq n) D) ((realCos y).seq n))
    (_root_.AxiomaticCircuits.hyst_add_le_add h12 h3)
  exact _root_.AxiomaticCircuits.hyst_le_trans h123 (ct_invSucc_3_le_4 k)

/-- **Setoid Congruence of `realSin`**: `x ≈ᵣ y → realSin x ≈ᵣ realSin y`. -/
theorem realSin_congr {x y : CauchyReal} (hxy : x ≈ᵣ y) : realSin x ≈ᵣ realSin y := by
  intro k
  let m4 := 4 * (k + 1) - 1
  let B := natMax (realBound x) (realBound y)
  let L := ct_lipNat B
  let j_xy := L * (m4 + 1) - 1
  let D := natMax (ct_deg (realBound x) (2 * m4 + 1)) (ct_deg (realBound y) (2 * m4 + 1))
  rcases hxy j_xy with ⟨Nxy, hNxy⟩
  let N0 := natMax (natMax (ct_evalStart x m4) (ct_evalStart y m4))
                   (natMax Nxy (natMax (x.mod 0) (y.mod 0)))
  refine ⟨N0, fun n hn => ?_⟩
  have hn_l := Nat.le_trans (le_natMax_left _ _) hn
  have hn_r := Nat.le_trans (le_natMax_right _ _) hn
  have hn_ex : ct_evalStart x m4 ≤ n := Nat.le_trans (le_natMax_left _ _) hn_l
  have hn_ey : ct_evalStart y m4 ≤ n := Nat.le_trans (le_natMax_right _ _) hn_l
  have hn_Nxy : Nxy ≤ n := Nat.le_trans (le_natMax_left _ _) hn_r
  have hn_x0 : x.mod 0 ≤ n := Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hn_r)
  have hn_y0 : y.mod 0 ≤ n := Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hn_r)
  have h1 : ratAbs ((realSin x).seq n - sinTaylor (x.seq n) D) ≤ invSucc m4 :=
    ct_realSin_approx x m4 n D hn_ex (le_natMax_left _ _)
  have h3_rev : ratAbs ((realSin y).seq n - sinTaylor (y.seq n) D) ≤ invSucc m4 :=
    ct_realSin_approx y m4 n D hn_ey (le_natMax_right _ _)
  have h3 : ratAbs (sinTaylor (y.seq n) D - (realSin y).seq n) ≤ invSucc m4 := by
    rw [ratAbs_sub_comm]; exact h3_rev
  have hbx : ratAbs (x.seq n) ≤ natCastF B := by
    have hspec := realBound_spec x n hn_x0
    rw [← ct_natCastF_eq_ratNatCast] at hspec
    exact _root_.AxiomaticCircuits.hyst_le_trans hspec (natCastF_le_mono (le_natMax_left _ _))
  have hby : ratAbs (y.seq n) ≤ natCastF B := by
    have hspec := realBound_spec y n hn_y0
    rw [← ct_natCastF_eq_ratNatCast] at hspec
    exact _root_.AxiomaticCircuits.hyst_le_trans hspec (natCastF_le_mono (le_natMax_right _ _))
  have h2 : ratAbs (sinTaylor (x.seq n) D - sinTaylor (y.seq n) D) ≤ invSucc m4 := by
    have hlip := _root_.AxiomaticCircuits.realSinTaylor_lip (natCastF_nonneg B) hbx hby D
    have hub := ct_mul_le_mul_rat (ct_trigExpTaylor_le_lipNat B (2 * D)) (hNxy n hn_Nxy)
      (ratAbs_nonneg _) (ratNatCast_nonneg L)
    rw [ct_ratNatCast_mul_invSucc L m4 (ct_lipNat_pos B)] at hub
    exact _root_.AxiomaticCircuits.hyst_le_trans hlip hub
  have h12 := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_sub_le ((realSin x).seq n) (sinTaylor (x.seq n) D) (sinTaylor (y.seq n) D))
    (_root_.AxiomaticCircuits.hyst_add_le_add h1 h2)
  have h123 := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_sub_le ((realSin x).seq n) (sinTaylor (y.seq n) D) ((realSin y).seq n))
    (_root_.AxiomaticCircuits.hyst_add_le_add h12 h3)
  exact _root_.AxiomaticCircuits.hyst_le_trans h123 (ct_invSucc_3_le_4 k)

/-- **Setoid Congruence of `realSinc`**: `x ≈ᵣ y → realSinc x ≈ᵣ realSinc y`. -/
theorem realSinc_congr {x y : CauchyReal} (hxy : x ≈ᵣ y) : realSinc x ≈ᵣ realSinc y := by
  intro k
  let m4 := 4 * (k + 1) - 1
  let B := natMax (realBound x) (realBound y)
  let L := ct_lipNat B
  let j_xy := L * (m4 + 1) - 1
  let D := natMax (ct_deg (realBound x) (2 * m4 + 1)) (ct_deg (realBound y) (2 * m4 + 1))
  rcases hxy j_xy with ⟨Nxy, hNxy⟩
  let N0 := natMax (natMax (ct_evalStart x m4) (ct_evalStart y m4))
                   (natMax Nxy (natMax (x.mod 0) (y.mod 0)))
  refine ⟨N0, fun n hn => ?_⟩
  have hn_l := Nat.le_trans (le_natMax_left _ _) hn
  have hn_r := Nat.le_trans (le_natMax_right _ _) hn
  have hn_ex : ct_evalStart x m4 ≤ n := Nat.le_trans (le_natMax_left _ _) hn_l
  have hn_ey : ct_evalStart y m4 ≤ n := Nat.le_trans (le_natMax_right _ _) hn_l
  have hn_Nxy : Nxy ≤ n := Nat.le_trans (le_natMax_left _ _) hn_r
  have hn_x0 : x.mod 0 ≤ n := Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hn_r)
  have hn_y0 : y.mod 0 ≤ n := Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hn_r)
  have h1 : ratAbs ((realSinc x).seq n - sincTaylor (x.seq n) D) ≤ invSucc m4 :=
    ct_realSinc_approx x m4 n D hn_ex (le_natMax_left _ _)
  have h3_rev : ratAbs ((realSinc y).seq n - sincTaylor (y.seq n) D) ≤ invSucc m4 :=
    ct_realSinc_approx y m4 n D hn_ey (le_natMax_right _ _)
  have h3 : ratAbs (sincTaylor (y.seq n) D - (realSinc y).seq n) ≤ invSucc m4 := by
    rw [ratAbs_sub_comm]; exact h3_rev
  have hbx : ratAbs (x.seq n) ≤ natCastF B := by
    have hspec := realBound_spec x n hn_x0
    rw [← ct_natCastF_eq_ratNatCast] at hspec
    exact _root_.AxiomaticCircuits.hyst_le_trans hspec (natCastF_le_mono (le_natMax_left _ _))
  have hby : ratAbs (y.seq n) ≤ natCastF B := by
    have hspec := realBound_spec y n hn_y0
    rw [← ct_natCastF_eq_ratNatCast] at hspec
    exact _root_.AxiomaticCircuits.hyst_le_trans hspec (natCastF_le_mono (le_natMax_right _ _))
  have h2 : ratAbs (sincTaylor (x.seq n) D - sincTaylor (y.seq n) D) ≤ invSucc m4 := by
    have hlip := ct_sincTaylor_lip (natCastF_nonneg B) hbx hby D
    have hub := ct_mul_le_mul_rat (ct_trigExpTaylor_le_lipNat B (2 * D)) (hNxy n hn_Nxy)
      (ratAbs_nonneg _) (ratNatCast_nonneg L)
    rw [ct_ratNatCast_mul_invSucc L m4 (ct_lipNat_pos B)] at hub
    exact _root_.AxiomaticCircuits.hyst_le_trans hlip hub
  have h12 := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_sub_le ((realSinc x).seq n) (sincTaylor (x.seq n) D) (sincTaylor (y.seq n) D))
    (_root_.AxiomaticCircuits.hyst_add_le_add h1 h2)
  have h123 := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_sub_le ((realSinc x).seq n) (sincTaylor (y.seq n) D) ((realSinc y).seq n))
    (_root_.AxiomaticCircuits.hyst_add_le_add h12 h3)
  exact _root_.AxiomaticCircuits.hyst_le_trans h123 (ct_invSucc_3_le_4 k)

/-- **Setoid Congruence of `realSincHalfDiff`**:
    `φ₀ ≈ᵣ φ₀' → φ₁ ≈ᵣ φ₁' → realSincHalfDiff φ₀ φ₁ ≈ᵣ realSincHalfDiff φ₀' φ₁'`. -/
theorem realSincHalfDiff_congr {φ₀ φ₀' φ₁ φ₁' : CauchyReal}
    (h0 : φ₀ ≈ᵣ φ₀') (h1 : φ₁ ≈ᵣ φ₁') :
    realSincHalfDiff φ₀ φ₁ ≈ᵣ realSincHalfDiff φ₀' φ₁' := by
  unfold realSincHalfDiff
  exact realSinc_congr (realMul_congr (realEquiv_refl _) (realSub_congr h1 h0))

/-- **Continuum `RealJosephsonTrigLaw` Structure** over `CauchyReal` (up to `≈ᵣ`),
    including full `RealEquiv` congruence laws for `sinJ`, `cosJ`, and `sincHalfDiff`. -/
structure RealJosephsonTrigLaw : Type where
  sinJ : CauchyReal → CauchyReal
  cosJ : CauchyReal → CauchyReal
  sincHalfDiff : CauchyReal → CauchyReal → CauchyReal
  sin_congr : ∀ {x y : CauchyReal}, x ≈ᵣ y → sinJ x ≈ᵣ sinJ y
  cos_congr : ∀ {x y : CauchyReal}, x ≈ᵣ y → cosJ x ≈ᵣ cosJ y
  sincHalfDiff_congr : ∀ {x₀ x₀' x₁ x₁' : CauchyReal},
    x₀ ≈ᵣ x₀' → x₁ ≈ᵣ x₁' → sincHalfDiff x₀ x₁ ≈ᵣ sincHalfDiff x₀' x₁'
  pythagoras : ∀ phi : CauchyReal,
    realAdd (realMul (sinJ phi) (sinJ phi)) (realMul (cosJ phi) (cosJ phi)) ≈ᵣ realOne
  sin_zero : sinJ realZero ≈ᵣ realZero
  cos_zero : cosJ realZero ≈ᵣ realOne
  sinc_diag : ∀ phi : CauchyReal, sincHalfDiff phi phi ≈ᵣ realOne
  cos_diff_secant : ∀ phi0 phi1 : CauchyReal,
    realSub (realSub realOne (cosJ phi1)) (realSub realOne (cosJ phi0)) ≈ᵣ
      realMul (realMul (sinJ (realMul (realOfRat (inv (ratNatCast 2))) (realAdd phi0 phi1)))
                       (sincHalfDiff phi0 phi1))
              (realSub phi1 phi0)

/-- **Bottom-Up Constructive Continuum `RealJosephsonTrigLaw` Witness** (`0` axioms). -/
def realJosephsonTrigLaw_witness : RealJosephsonTrigLaw where
  sinJ := realSin
  cosJ := realCos
  sincHalfDiff := realSincHalfDiff
  sin_congr := realSin_congr
  cos_congr := realCos_congr
  sincHalfDiff_congr := realSincHalfDiff_congr
  pythagoras := real_pythagoras
  sin_zero := realSin_zero
  cos_zero := realCos_zero
  sinc_diag := realSincHalfDiff_diag
  cos_diff_secant := real_josephson_cos_diff_secant

/-- **`cos(π) ≈ᵣ -1`** over `CauchyReal`, proved bottom-up from certified bisection `realPi` and `realCos`. -/
theorem realCos_pi_neg_one : realCos realPi ≈ᵣ realNeg realOne := by
  intro k
  let m8 := 8 * (k + 1) - 1
  let N := natMax (ct_evalStart realPi m8) (m8 + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn_e : ct_evalStart realPi m8 ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hn_m8 : m8 + 1 ≤ n := Nat.le_trans (le_natMax_right _ _) hn
  let q := halfPiSeq n
  match cos_two_mul_tendstoZero isArchimedean_FieldLeanRat q (invSucc m8) (invSucc_pos m8),
        pythagoras_tendstoZero isArchimedean_FieldLeanRat q (invSucc m8) (invSucc_pos m8) with
  | ⟨Nc2, hNc2⟩, ⟨Np, hNp⟩ =>
    let D := natMax (natMax Nc2 Np)
      (natMax (ct_deg (realBound realPi) (2 * m8 + 1)) (2 * n + 5))
    have hDc2 : Nc2 ≤ D := Nat.le_trans (le_natMax_left _ _) (le_natMax_left _ _)
    have hDp : Np ≤ D := Nat.le_trans (le_natMax_right _ _) (le_natMax_left _ _)
    have hDdeg : ct_deg (realBound realPi) (2 * m8 + 1) ≤ D :=
      Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _)
    have hDn : 2 * n + 5 ≤ D := Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _)
    have hap : ratAbs ((realCos realPi).seq n - cosTaylor (2 * q) D) ≤ invSucc m8 :=
      ct_realCos_approx realPi m8 n D hn_e hDdeg
    have hc2 : ratAbs (cosTaylor (2 * q) D - (1 - 2 * sq (sinTaylor q D))) ≤ invSucc m8 :=
      ct_ratAbs_le_of_two_sided (le_of_lt (hNc2 D hDc2).1) (le_of_lt (hNc2 D hDc2).2)
    have hpy : ratAbs (sq (sinTaylor q D) + sq (cosTaylor q D) - 1) ≤ invSucc m8 :=
      ct_ratAbs_le_of_two_sided (le_of_lt (hNp D hDp).1) (le_of_lt (hNp D hDp).2)
    have hcos_q : ratAbs (cosTaylor q D) ≤ invSucc m8 := by
      have h1 := halfPiSeq_cosTaylor_abs_le n D hDn
      have h2 : (1 : FieldLeanRat) / trigPowF 2 n ≤ 1 / natCastF (n + 1) :=
        _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (le_of_lt OrderedField.zero_lt_one)
          (natCastF_pos (Nat.succ_pos n)) (powF_two_ge_succ n)
      rw [ct_inv_natCastF_eq_invSucc] at h2
      exact _root_.AxiomaticCircuits.hyst_le_trans h1 (_root_.AxiomaticCircuits.hyst_le_trans h2 (invSucc_le_invSucc (Nat.le_of_succ_le hn_m8)))
    have hcos_q_sq : ratAbs (sq (cosTaylor q D)) ≤ invSucc m8 := by
      unfold sq
      rw [ratAbs_mul]
      have hm8_le1 : invSucc m8 ≤ 1 := by
        have h0 : invSucc 0 = 1 := by decide
        rw [← h0]; exact invSucc_le_invSucc (Nat.zero_le _)
      have h := ct_mul_le_mul_rat hcos_q (_root_.AxiomaticCircuits.hyst_le_trans hcos_q hm8_le1) (ratAbs_nonneg _) (invSucc_nonneg m8)
      rwa [mul_one] at h
    change ratAbs ((realCos realPi).seq n - (-1)) ≤ invSucc k
    let cp := (realCos realPi).seq n
    let c2q := cosTaylor (2 * q) D
    let s2 := sq (sinTaylor q D)
    let c2 := sq (cosTaylor q D)
    have hident : cp - (-1) =
        ((cp - c2q) + (c2q - (1 - 2 * s2))) +
        ((-(2 * ((s2 + c2) - 1))) + 2 * c2) :=
      ct_ring_cos_pi cp c2q s2 c2
    change ratAbs (cp - (-1)) ≤ invSucc k
    rw [hident]
    have htwo_abs : ∀ u : FieldLeanRat, ratAbs u ≤ invSucc m8 →
        ratAbs (2 * u) ≤ invSucc m8 + invSucc m8 := by
      intro u hu
      have h2u : (2 : FieldLeanRat) * u = u + u := by
        change ((1 : FieldLeanRat) + 1) * u = u + u; rw [add_mul, one_mul]
      rw [h2u]
      exact _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le u u) (_root_.AxiomaticCircuits.hyst_add_le_add hu hu)
    have hleft : ratAbs ((cp - c2q) + (c2q - (1 - 2 * s2))) ≤ invSucc m8 + invSucc m8 :=
      _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add hap hc2)
    have hright : ratAbs ((-(2 * ((s2 + c2) - 1))) + 2 * c2) ≤
        (invSucc m8 + invSucc m8) + (invSucc m8 + invSucc m8) := by
      have ht := ratAbs_add_le (-(2 * ((s2 + c2) - 1))) (2 * c2)
      rw [ratAbs_neg] at ht
      exact _root_.AxiomaticCircuits.hyst_le_trans ht (_root_.AxiomaticCircuits.hyst_add_le_add (htwo_abs _ hpy) (htwo_abs _ hcos_q_sq))
    have htot := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add hleft hright)
    have hrearr : (invSucc m8 + invSucc m8) + ((invSucc m8 + invSucc m8) + (invSucc m8 + invSucc m8)) =
        (((invSucc m8 + invSucc m8) + (invSucc m8 + invSucc m8)) + (invSucc m8 + invSucc m8)) := by
      rw [add_comm (invSucc m8 + invSucc m8) _]
    rw [hrearr] at htot
    exact _root_.AxiomaticCircuits.hyst_le_trans htot (_root_.AxiomaticCircuits.shared_677_cae_invSucc_6_le_8 k)

/-- **`sin(π) ≈ᵣ 0`** over `CauchyReal`, proved bottom-up from certified bisection `realPi` and `realSin`. -/
theorem realSin_pi_zero : realSin realPi ≈ᵣ realZero := by
  intro k
  let m8 := 8 * (k + 1) - 1
  let N := natMax (ct_evalStart realPi m8) (m8 + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn_e : ct_evalStart realPi m8 ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hn_m8 : m8 + 1 ≤ n := Nat.le_trans (le_natMax_right _ _) hn
  let q := halfPiSeq n
  match (sin_cos_eventually_bounded_two q).1,
        sin_two_mul_tendstoZero isArchimedean_FieldLeanRat q (invSucc m8) (invSucc_pos m8) with
  | ⟨Ns, hNs⟩, ⟨Ns2, hNs2⟩ =>
    let D := natMax (natMax Ns Ns2)
      (natMax (ct_deg (realBound realPi) (2 * m8 + 1)) (2 * n + 5))
    have hDs : Ns ≤ D := Nat.le_trans (le_natMax_left _ _) (le_natMax_left _ _)
    have hDs2 : Ns2 ≤ D := Nat.le_trans (le_natMax_right _ _) (le_natMax_left _ _)
    have hDdeg : ct_deg (realBound realPi) (2 * m8 + 1) ≤ D :=
      Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _)
    have hDn : 2 * n + 5 ≤ D := Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _)
    have hap : ratAbs ((realSin realPi).seq n - sinTaylor (2 * q) D) ≤ invSucc m8 :=
      ct_realSin_approx realPi m8 n D hn_e hDdeg
    have hs2 : ratAbs (sinTaylor (2 * q) D - 2 * (sinTaylor q D * cosTaylor q D)) ≤ invSucc m8 :=
      ct_ratAbs_le_of_two_sided (le_of_lt (hNs2 D hDs2).1) (le_of_lt (hNs2 D hDs2).2)
    have hsin_b : ratAbs (sinTaylor q D) ≤ 2 :=
      ct_ratAbs_le_of_two_sided (hNs D hDs).1 (hNs D hDs).2
    have hcos_q : ratAbs (cosTaylor q D) ≤ invSucc m8 := by
      have h1 := halfPiSeq_cosTaylor_abs_le n D hDn
      have h2 : (1 : FieldLeanRat) / trigPowF 2 n ≤ 1 / natCastF (n + 1) :=
        _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le (le_of_lt OrderedField.zero_lt_one)
          (natCastF_pos (Nat.succ_pos n)) (powF_two_ge_succ n)
      rw [ct_inv_natCastF_eq_invSucc] at h2
      exact _root_.AxiomaticCircuits.hyst_le_trans h1 (_root_.AxiomaticCircuits.hyst_le_trans h2 (invSucc_le_invSucc (Nat.le_of_succ_le hn_m8)))
    change ratAbs ((realSin realPi).seq n - 0) ≤ invSucc k
    rw [sub_zero]
    let sp := (realSin realPi).seq n
    let s2q := sinTaylor (2 * q) D
    let prod := 2 * (sinTaylor q D * cosTaylor q D)
    have hident : sp = ((sp - s2q) + (s2q - prod)) + prod := by
      rw [_root_.AxiomaticCircuits.shared_503_ct_telescope sp s2q prod, sub_add_cancel]
    change ratAbs sp ≤ invSucc k
    rw [hident]
    have hleft : ratAbs ((sp - s2q) + (s2q - prod)) ≤ invSucc m8 + invSucc m8 :=
      _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add hap hs2)
    have hprod_b : ratAbs prod ≤ (invSucc m8 + invSucc m8) + (invSucc m8 + invSucc m8) := by
      dsimp only [prod]
      rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg (le_of_lt (two_pos (F := FieldLeanRat)))]
      have h1 := ct_mul_le_mul_rat hsin_b hcos_q (ratAbs_nonneg _) (le_of_lt (two_pos (F := FieldLeanRat)))
      have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left h1 (le_of_lt (two_pos (F := FieldLeanRat)))
      have h4 : (2 : FieldLeanRat) * (2 * invSucc m8) =
          (invSucc m8 + invSucc m8) + (invSucc m8 + invSucc m8) := by
        have htwo : ∀ u : FieldLeanRat, (2 : FieldLeanRat) * u = u + u := fun u => by
          change ((1 : FieldLeanRat) + 1) * u = u + u; rw [add_mul, one_mul]
        rw [htwo (2 * invSucc m8), htwo (invSucc m8)]
      rwa [h4] at h2
    have htot := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add hleft hprod_b)
    have hrearr : (invSucc m8 + invSucc m8) + ((invSucc m8 + invSucc m8) + (invSucc m8 + invSucc m8)) =
        (((invSucc m8 + invSucc m8) + (invSucc m8 + invSucc m8)) + (invSucc m8 + invSucc m8)) := by
      rw [add_comm (invSucc m8 + invSucc m8) _]
    rw [hrearr] at htot
    exact _root_.AxiomaticCircuits.hyst_le_trans htot (_root_.AxiomaticCircuits.shared_677_cae_invSucc_6_le_8 k)


theorem shared_233_ct_add_left_comm (a b c : FieldLeanRat) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]





theorem _root_.AxiomaticCircuits.cdi_rat_inv_le_inv {a b : FieldLeanRat} (ha : (0 : FieldLeanRat) < a) (hab : a ≤ b) :
    inv b ≤ inv a := by
  have hb : (0 : FieldLeanRat) < b := _root_.AxiomaticCircuits.ord_lt_of_lt_of_le ha hab
  have h1 : inv a * (a * inv b) ≤ inv a * (b * inv b) :=
    _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left
      (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hb)))
      (le_of_lt (inv_pos ha))
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul,
      mul_inv_cancel (ne_of_gt hb), mul_one] at h1
  exact h1

theorem shared_546_ct_mul_self_nonneg (q : FieldLeanRat) : (0 : FieldLeanRat) ≤ q * q := by
  cases OrderedField.lt_trichotomy q 0 with
  | inl hneg =>
      have hpos : (0 : FieldLeanRat) ≤ -q := le_of_lt (neg_pos_of_neg hneg)
      have hm := mul_nonneg hpos hpos
      rwa [neg_mul, mul_neg, neg_neg] at hm
  | inr hrest =>
      cases hrest with
      | inl heq =>
          rw [heq, mul_zero]; exact le_refl 0
      | inr hpos =>
          exact mul_nonneg (le_of_lt hpos) (le_of_lt hpos)

private theorem ct_le_of_not_lt {a b : FieldLeanRat} (h : ¬ b < a) : a ≤ b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt => exact le_of_lt hlt
  | inr hrest =>
      cases hrest with
      | inl heq => rw [heq]; exact le_refl b
      | inr hgt => exact False.elim (h hgt)

private theorem ct_trigPowF_nonneg {q : FieldLeanRat} (hq : (0 : FieldLeanRat) ≤ q) :
    ∀ m : Nat, (0 : FieldLeanRat) ≤ trigPowF q m
  | 0 => le_of_lt OrderedField.zero_lt_one
  | m + 1 => mul_nonneg (ct_trigPowF_nonneg hq m) hq

private theorem ct_two_mul (e : FieldLeanRat) : (2 : FieldLeanRat) * e = e + e := by
  rw [← natCastF_two, natCastF_succ 1, natCastF_one, add_mul, one_mul]

private theorem ct_ratNatCast_two : ratNatCast 2 = (2 : FieldLeanRat) := by
  change (ratNatCast 1 + 1 : FieldLeanRat) = 1 + 1
  rw [ratNatCast_one]

private def ctRatSign (q : FieldLeanRat) : FieldLeanRat :=
  match instDecidableLtFieldLeanRat q 0 with
  | isTrue _ => -1
  | isFalse _ => 1

private theorem ctRatSign_abs (q : FieldLeanRat) : ratAbs (ctRatSign q) = 1 := by
  have h01 : (0 : FieldLeanRat) ≤ 1 := le_of_lt OrderedField.zero_lt_one
  unfold ctRatSign
  cases instDecidableLtFieldLeanRat q 0 with
  | isTrue _ => rw [ratAbs_neg]; exact ratAbs_of_nonneg h01
  | isFalse _ => exact ratAbs_of_nonneg h01

/-- Public export of `ct_deg` Taylor degree schedule for `ConstructiveCalculus`. -/
def realTrigDeg (B k : Nat) : Nat :=
  ct_deg B k

/-- Public export of `ct_evalStart` Cauchy index threshold for `ConstructiveCalculus`. -/
def realTrigEvalStart (x : CauchyReal) (k : Nat) : Nat :=
  ct_evalStart x k

/-- Public `cosTaylor` polynomial approximation theorem for `realCos`. -/
theorem realCos_taylor_approx (x : CauchyReal) (k n D : Nat)
    (hn : realTrigEvalStart x k ≤ n) (hD : realTrigDeg (realBound x) (2 * k + 1) ≤ D) :
    ratAbs ((realCos x).seq n - cosTaylor (x.seq n) D) ≤ invSucc k :=
  ct_realCos_approx x k n D hn hD

/-- Public `sinTaylor` polynomial approximation theorem for `realSin`. -/
theorem realSin_taylor_approx (x : CauchyReal) (k n D : Nat)
    (hn : realTrigEvalStart x k ≤ n) (hD : realTrigDeg (realBound x) (2 * k + 1) ≤ D) :
    ratAbs ((realSin x).seq n - sinTaylor (x.seq n) D) ≤ invSucc k :=
  ct_realSin_approx x k n D hn hD

/-- Public `sincTaylor` polynomial approximation theorem for `realSinc`. -/
theorem realSinc_taylor_approx (x : CauchyReal) (k n D : Nat)
    (hn : realTrigEvalStart x k ≤ n) (hD : realTrigDeg (realBound x) (2 * k + 1) ≤ D) :
    ratAbs ((realSinc x).seq n - sincTaylor (x.seq n) D) ≤ invSucc k :=
  ct_realSinc_approx x k n D hn hD



private theorem ct_inv_fact3_le_inv_two :
    inv (factF (F := FieldLeanRat) 3) ≤ inv (ratNatCast 2) := by
  have h26 : (ratNatCast 2 : FieldLeanRat) ≤ factF 3 := by
    rw [ct_ratNatCast_two, ← natCastF_two]
    exact natCastF_le_mono (by decide : 2 ≤ factNat 3)
  exact _root_.AxiomaticCircuits.cdi_rat_inv_le_inv (ratNatCast_pos 1) h26

private theorem ct_trigPowF_even_abs (q : FieldLeanRat) :
    ∀ m : Nat, trigPowF q (2 * m) = trigPowF (ratAbs q) (2 * m)
  | 0 => rfl
  | m + 1 => by
      have hsq : q * q = ratAbs q * ratAbs q := by
        rw [← ratAbs_mul, ratAbs_of_nonneg (_root_.AxiomaticCircuits.shared_546_ct_mul_self_nonneg q)]
      have hmul : 2 * (m + 1) = (2 * m + 1) + 1 := rfl
      rw [hmul, trigPowF, trigPowF, trigPowF, trigPowF,
          ct_trigPowF_even_abs q m, mul_assoc, mul_assoc, hsq]

private theorem ct_trigPowF_odd_neg (q : FieldLeanRat) :
    ∀ m : Nat, trigPowF (-q) (2 * m + 1) = -(trigPowF q (2 * m + 1))
  | 0 => by
      change (1 : FieldLeanRat) * (-q) = -(1 * q)
      rw [one_mul, one_mul]
  | m + 1 => by
      have hmul : 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 := rfl
      have h1 : trigPowF (-q) (((2 * m + 1) + 1) + 1) =
          (trigPowF (-q) (2 * m + 1) * (-q)) * (-q) := rfl
      have h2 : trigPowF q (((2 * m + 1) + 1) + 1) =
          (trigPowF q (2 * m + 1) * q) * q := rfl
      have hq2 : (-q) * (-q) = q * q := by rw [neg_mul, mul_neg, neg_neg]
      rw [hmul, h1, h2, ct_trigPowF_odd_neg q m, mul_assoc, hq2, neg_mul, mul_assoc]

private theorem ct_cosTerm_zero (q : FieldLeanRat) : cosTerm q 0 = 1 := by
  change (1 : FieldLeanRat) * ((1 : FieldLeanRat) / natCastF 1) = 1
  rw [one_mul, natCastF_one, div_eq_mul_inv, _root_.AxiomaticCircuits.cdi_rat_inv_one, mul_one]

private theorem ct_sinTerm_zero (q : FieldLeanRat) : sinTerm q 0 = q := by
  change (1 : FieldLeanRat) * (((1 : FieldLeanRat) * q) / natCastF 1) = q
  rw [one_mul, one_mul, natCastF_one, div_eq_mul_inv, _root_.AxiomaticCircuits.cdi_rat_inv_one, mul_one]

private theorem ct_cosTaylor_shift_one (q : FieldLeanRat) :
    ∀ r : Nat,
      cosTaylor q (1 + r) - 1 =
        -(ctSum (fun j =>
            trigPowF (-1 : FieldLeanRat) j *
              (trigPowF (ratAbs q) (2 * (1 + j)) / factF (2 * (1 + j)))) r)
  | 0 => by
      change (cosTerm q 0 + cosTerm q 1) - 1 =
        -(trigPowF (-1 : FieldLeanRat) 0 *
          (trigPowF (ratAbs q) (2 * 1) / factF (2 * 1)))
      rw [ct_cosTerm_zero, _root_.AxiomaticCircuits.shared_868_cae_add_sub_cancel_left]
      unfold cosTerm
      rw [ct_trigPowF_even_abs q 1]
      change ((1 : FieldLeanRat) * (-1)) * _ = -(1 * _)
      rw [one_mul, one_mul, neg_mul, one_mul]
  | r + 1 => by
      have ih := ct_cosTaylor_shift_one q r
      have hsucc : cosTaylor q (1 + (r + 1)) = cosTaylor q (1 + r) + cosTerm q (1 + (r + 1)) := rfl
      have hsum : ctSum (fun j =>
          trigPowF (-1 : FieldLeanRat) j *
            (trigPowF (ratAbs q) (2 * (1 + j)) / factF (2 * (1 + j)))) (r + 1) =
        ctSum (fun j =>
          trigPowF (-1 : FieldLeanRat) j *
            (trigPowF (ratAbs q) (2 * (1 + j)) / factF (2 * (1 + j)))) r +
        trigPowF (-1 : FieldLeanRat) (r + 1) *
          (trigPowF (ratAbs q) (2 * (1 + (r + 1))) / factF (2 * (1 + (r + 1)))) := rfl
      rw [hsucc, hsum, sub_eq_add_neg _ 1, _root_.AxiomaticCircuits.shared_311_cae_add_right_comm _ _ (-1), ← sub_eq_add_neg _ 1,
          ih, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev]
      have hterm : cosTerm q (1 + (r + 1)) =
          -(trigPowF (-1 : FieldLeanRat) (r + 1) *
            (trigPowF (ratAbs q) (2 * (1 + (r + 1))) / factF (2 * (1 + (r + 1))))) := by
        unfold cosTerm
        rw [ct_trigPowF_even_abs q (1 + (r + 1))]
        have hpow : trigPowF (-1 : FieldLeanRat) (1 + (r + 1)) =
            -(trigPowF (-1 : FieldLeanRat) (r + 1)) := by
          have h1 : 1 + (r + 1) = (r + 1) + 1 := Nat.add_comm 1 (r + 1)
          rw [h1, trigPowF, mul_neg, mul_one]
        rw [hpow, neg_mul]
      rw [hterm]

private theorem ct_sinTaylor_shift_one (q : FieldLeanRat) :
    ∀ r : Nat,
      sinTaylor q (1 + r) - q =
        -(ctRatSign q) *
          ctSum (fun j =>
            trigPowF (-1 : FieldLeanRat) j *
              (trigPowF (ratAbs q) (2 * (1 + j) + 1) / factF (2 * (1 + j) + 1))) r
  | 0 => by
      change (sinTerm q 0 + sinTerm q 1) - q =
        -(ctRatSign q) *
          (trigPowF (-1 : FieldLeanRat) 0 *
            (trigPowF (ratAbs q) (2 * 1 + 1) / factF (2 * 1 + 1)))
      rw [ct_sinTerm_zero, _root_.AxiomaticCircuits.shared_868_cae_add_sub_cancel_left]
      unfold sinTerm ctRatSign
      cases instDecidableLtFieldLeanRat q 0 with
      | isTrue hq =>
          rw [ratAbs_of_neg hq, ct_trigPowF_odd_neg q 1]
          change ((1 : FieldLeanRat) * (-1)) * (trigPowF q 3 / factF 3) =
            -(-1) * (1 * (-(trigPowF q 3) / factF 3))
          rw [one_mul, one_mul, neg_neg, one_mul, neg_mul, one_mul,
              div_eq_mul_inv, div_eq_mul_inv, neg_mul]
      | isFalse hq =>
          rw [ratAbs_of_nonneg (ct_le_of_not_lt hq)]
          change ((1 : FieldLeanRat) * (-1)) * (trigPowF q 3 / factF 3) =
            -(1 : FieldLeanRat) * (1 * (trigPowF q 3 / factF 3))
          rw [one_mul, one_mul]
  | r + 1 => by
      have ih := ct_sinTaylor_shift_one q r
      have hsucc : sinTaylor q (1 + (r + 1)) = sinTaylor q (1 + r) + sinTerm q (1 + (r + 1)) := rfl
      have hsum : ctSum (fun j =>
          trigPowF (-1 : FieldLeanRat) j *
            (trigPowF (ratAbs q) (2 * (1 + j) + 1) / factF (2 * (1 + j) + 1))) (r + 1) =
        ctSum (fun j =>
          trigPowF (-1 : FieldLeanRat) j *
            (trigPowF (ratAbs q) (2 * (1 + j) + 1) / factF (2 * (1 + j) + 1))) r +
        trigPowF (-1 : FieldLeanRat) (r + 1) *
          (trigPowF (ratAbs q) (2 * (1 + (r + 1)) + 1) / factF (2 * (1 + (r + 1)) + 1)) := rfl
      rw [hsucc, hsum, sub_eq_add_neg _ q, _root_.AxiomaticCircuits.shared_311_cae_add_right_comm _ _ (-q), ← sub_eq_add_neg _ q,
          ih, mul_add]
      have hterm : sinTerm q (1 + (r + 1)) =
          -(ctRatSign q) *
            (trigPowF (-1 : FieldLeanRat) (r + 1) *
              (trigPowF (ratAbs q) (2 * (1 + (r + 1)) + 1) / factF (2 * (1 + (r + 1)) + 1))) := by
        unfold sinTerm ctRatSign
        have hpow : trigPowF (-1 : FieldLeanRat) (1 + (r + 1)) =
            -(trigPowF (-1 : FieldLeanRat) (r + 1)) := by
          have h1 : 1 + (r + 1) = (r + 1) + 1 := Nat.add_comm 1 (r + 1)
          rw [h1, trigPowF, mul_neg, mul_one]
        rw [hpow]
        cases instDecidableLtFieldLeanRat q 0 with
        | isTrue hq =>
            dsimp only
            rw [ratAbs_of_neg hq, ct_trigPowF_odd_neg q (1 + (r + 1)),
                neg_neg, one_mul, div_eq_mul_inv, div_eq_mul_inv,
                neg_mul, neg_mul, mul_neg]
        | isFalse hq =>
            dsimp only
            rw [ratAbs_of_nonneg (ct_le_of_not_lt hq), neg_mul,
                neg_mul (1 : FieldLeanRat), one_mul]
      rw [hterm]

/-- Alternating Leibniz quadratic remainder for `cosTaylor` on `[-1, 1]`. -/
theorem cosTaylor_quad_rem_le {q : FieldLeanRat} (hq1 : ratAbs q ≤ 1) (r : Nat) :
    ratAbs (cosTaylor q (1 + r) - 1) ≤ (q * q) * inv (ratNatCast 2) := by
  let a := fun k : Nat => trigPowF (ratAbs q) (2 * k) / factF (2 * k)
  have hq0 : (0 : FieldLeanRat) ≤ ratAbs q := ratAbs_nonneg q
  have h01 : (0 : FieldLeanRat) ≤ 1 := le_of_lt OrderedField.zero_lt_one
  have hq2 : ratAbs q ≤ 2 := by
    have h12 : (1 : FieldLeanRat) ≤ 1 + 1 := by
      have hp := _root_.AxiomaticCircuits.OrderedField.add_le_add_left h01 1
      rwa [add_zero] at hp
    exact _root_.AxiomaticCircuits.hyst_le_trans hq1 h12
  have hnn : ∀ k : Nat, (0 : FieldLeanRat) ≤ a k :=
    fun k => _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (ct_trigPowF_nonneg hq0 (2 * k)) (factF_pos (2 * k))
  have hdec : ∀ k : Nat, 1 ≤ k → a (k + 1) ≤ a k :=
    fun _ hk => cosMag_step_le hq0 hq2 hk
  have hbr := ct_alt_sum_bracket a 1 hnn hdec r
  rw [ct_cosTaylor_shift_one q r, ratAbs_neg, ratAbs_of_nonneg hbr.1]
  have ha1 : a 1 = (q * q) * inv (ratNatCast 2) := by
    change ((1 * ratAbs q) * ratAbs q) / factF 2 = (q * q) * inv (ratNatCast 2)
    have hsq : ratAbs q * ratAbs q = q * q := by
      rw [← ratAbs_mul, ratAbs_of_nonneg (_root_.AxiomaticCircuits.shared_546_ct_mul_self_nonneg q)]
    have hf2 : factF (F := FieldLeanRat) 2 = ratNatCast 2 := by
      change natCastF 2 = ratNatCast 2
      rw [natCastF_two, ct_ratNatCast_two]
    rw [one_mul, hsq, hf2, div_eq_mul_inv]
  rw [ha1] at hbr
  exact hbr.2

/-- Alternating Leibniz quadratic remainder for `sinTaylor` on `[-1, 1]`. -/
theorem sinTaylor_quad_rem_le {q : FieldLeanRat} (hq1 : ratAbs q ≤ 1) (r : Nat) :
    ratAbs (sinTaylor q (1 + r) - q) ≤ (q * q) * inv (ratNatCast 2) := by
  let a := fun k : Nat => trigPowF (ratAbs q) (2 * k + 1) / factF (2 * k + 1)
  have hq0 : (0 : FieldLeanRat) ≤ ratAbs q := ratAbs_nonneg q
  have h01 : (0 : FieldLeanRat) ≤ 1 := le_of_lt OrderedField.zero_lt_one
  have hq2 : ratAbs q ≤ 2 := by
    have h12 : (1 : FieldLeanRat) ≤ 1 + 1 := by
      have hp := _root_.AxiomaticCircuits.OrderedField.add_le_add_left h01 1
      rwa [add_zero] at hp
    exact _root_.AxiomaticCircuits.hyst_le_trans hq1 h12
  have hnn : ∀ k : Nat, (0 : FieldLeanRat) ≤ a k :=
    fun k => _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (ct_trigPowF_nonneg hq0 (2 * k + 1)) (factF_pos (2 * k + 1))
  have hdec : ∀ k : Nat, 1 ≤ k → a (k + 1) ≤ a k :=
    fun k _ => sinMag_step_le hq0 hq2 k
  have hbr := ct_alt_sum_bracket a 1 hnn hdec r
  rw [ct_sinTaylor_shift_one q r, ratAbs_mul, ratAbs_neg, ctRatSign_abs q,
      one_mul, ratAbs_of_nonneg hbr.1]
  have ha1 : a 1 ≤ (q * q) * inv (ratNatCast 2) := by
    change (((1 * ratAbs q) * ratAbs q) * ratAbs q) / factF 3 ≤ (q * q) * inv (ratNatCast 2)
    rw [one_mul, div_eq_mul_inv]
    have hcube : (ratAbs q * ratAbs q) * ratAbs q ≤ ratAbs q * ratAbs q := by
      have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hq1 (mul_nonneg hq0 hq0)
      rwa [mul_one] at hm
    have h1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hcube (le_of_lt (inv_pos (factF_pos 3)))
    have h2 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left ct_inv_fact3_le_inv_two (mul_nonneg hq0 hq0)
    have hsq : ratAbs q * ratAbs q = q * q := by
      rw [← ratAbs_mul, ratAbs_of_nonneg (_root_.AxiomaticCircuits.shared_546_ct_mul_self_nonneg q)]
    rw [hsq] at h1 h2 ⊢
    exact _root_.AxiomaticCircuits.hyst_le_trans h1 h2
  exact _root_.AxiomaticCircuits.hyst_le_trans hbr.2 ha1

/-- Pointwise unit-clamped quadratic remainder for `realSin`: `|realSin h - h| ≤ᵣ (1/2) * h²`. -/
theorem realSin_quad_rem_of_unit_abs_seq (h : CauchyReal)
    (hh1 : ∀ m : Nat, ratAbs (h.seq m) ≤ 1) :
    realAbs (realSub (realSin h) h) ≤ᵣ
      realMul (realOfRat (inv (ratNatCast 2))) (realMul h h) := by
  intro k
  refine ⟨ct_evalStart h k, fun n hn => ?_⟩
  let D := natMax (ct_deg (realBound h) (2 * k + 1)) 1
  have hD : ct_deg (realBound h) (2 * k + 1) ≤ D := le_natMax_left _ _
  have hD1 : 1 ≤ D := le_natMax_right _ _
  have h_app := ct_realSin_approx h k n D hn hD
  have h_rem : ratAbs (sinTaylor (h.seq n) D - h.seq n) ≤
      (h.seq n * h.seq n) * inv (ratNatCast 2) := by
    have hsplit : 1 + (D - 1) = D := by
      rw [Nat.add_comm]
      exact _root_.AxiomaticCircuits.nat_sub_add_cancel hD1
    rw [← hsplit]
    exact sinTaylor_quad_rem_le (hh1 n) (D - 1)
  have h_tri : ratAbs ((realSin h).seq n - h.seq n) ≤
      ratAbs ((realSin h).seq n - sinTaylor (h.seq n) D) +
      ratAbs (sinTaylor (h.seq n) D - h.seq n) := by
    have heq : (realSin h).seq n - h.seq n =
        ((realSin h).seq n - sinTaylor (h.seq n) D) + (sinTaylor (h.seq n) D - h.seq n) := by
      rw [sub_eq_add_neg ((realSin h).seq n) (h.seq n),
          sub_eq_add_neg ((realSin h).seq n) (sinTaylor (h.seq n) D),
          sub_eq_add_neg (sinTaylor (h.seq n) D) (h.seq n),
          add_assoc ((realSin h).seq n),
          ← add_assoc (-(sinTaylor (h.seq n) D)) (sinTaylor (h.seq n) D),
          neg_add_cancel, zero_add]
    rw [heq]
    exact ratAbs_add_le _ _
  have hsum := _root_.AxiomaticCircuits.hyst_add_le_add h_app h_rem
  rw [add_comm (invSucc k), mul_comm (h.seq n * h.seq n)] at hsum
  exact _root_.AxiomaticCircuits.hyst_le_trans h_tri hsum

/-- Pointwise unit-clamped quadratic remainder for `realCos`: `|realCos h - 1| ≤ᵣ (1/2) * h²`. -/
theorem realCos_quad_rem_of_unit_abs_seq (h : CauchyReal)
    (hh1 : ∀ m : Nat, ratAbs (h.seq m) ≤ 1) :
    realAbs (realSub (realCos h) realOne) ≤ᵣ
      realMul (realOfRat (inv (ratNatCast 2))) (realMul h h) := by
  intro k
  refine ⟨ct_evalStart h k, fun n hn => ?_⟩
  let D := natMax (ct_deg (realBound h) (2 * k + 1)) 1
  have hD : ct_deg (realBound h) (2 * k + 1) ≤ D := le_natMax_left _ _
  have hD1 : 1 ≤ D := le_natMax_right _ _
  have h_app := ct_realCos_approx h k n D hn hD
  have h_rem : ratAbs (cosTaylor (h.seq n) D - 1) ≤
      (h.seq n * h.seq n) * inv (ratNatCast 2) := by
    have hsplit : 1 + (D - 1) = D := by
      rw [Nat.add_comm]
      exact _root_.AxiomaticCircuits.nat_sub_add_cancel hD1
    rw [← hsplit]
    exact cosTaylor_quad_rem_le (hh1 n) (D - 1)
  have h_tri : ratAbs ((realCos h).seq n - 1) ≤
      ratAbs ((realCos h).seq n - cosTaylor (h.seq n) D) +
      ratAbs (cosTaylor (h.seq n) D - 1) := by
    have heq : (realCos h).seq n - 1 =
        ((realCos h).seq n - cosTaylor (h.seq n) D) + (cosTaylor (h.seq n) D - 1) := by
      rw [sub_eq_add_neg ((realCos h).seq n) 1,
          sub_eq_add_neg ((realCos h).seq n) (cosTaylor (h.seq n) D),
          sub_eq_add_neg (cosTaylor (h.seq n) D) 1,
          add_assoc ((realCos h).seq n),
          ← add_assoc (-(cosTaylor (h.seq n) D)) (cosTaylor (h.seq n) D),
          neg_add_cancel, zero_add]
    rw [heq]
    exact ratAbs_add_le _ _
  have hsum := _root_.AxiomaticCircuits.hyst_add_le_add h_app h_rem
  rw [add_comm (invSucc k), mul_comm (h.seq n * h.seq n)] at hsum
  exact _root_.AxiomaticCircuits.hyst_le_trans h_tri hsum

/-- Symmetric product error decomposition requiring `≤ 2` bounds ONLY on Taylor approximations `a', b'`:
    `a * b - a' * b' = (a - a') * (b - b') + ((a - a') * b' + a' * (b - b'))`, bounded by `5 * e` when `e ≤ 1`. -/
private theorem ct_prod_diff_five_eps {a a' b b' e : FieldLeanRat}
    (he1 : e ≤ 1)
    (ha'_bd : ratAbs a' ≤ 2) (hb'_bd : ratAbs b' ≤ 2)
    (ha : ratAbs (a - a') ≤ e) (hb : ratAbs (b - b') ≤ e) :
    ratAbs (a * b - a' * b') ≤ e + ((e + e) + (e + e)) := by
  have hsplit : a * b - a' * b' =
      (a - a') * (b - b') + ((a - a') * b' + a' * (b - b')) := by
    have h1 : (a - a') * (b - b') + (a - a') * b' = (a - a') * b := by
      rw [← mul_add, sub_add_cancel]
    have h2 : (a - a') * b + a' * (b - b') = a * b - a' * b' := by
      rw [sub_mul, mul_sub, sub_eq_add_neg (a * b) (a' * b),
          sub_eq_add_neg (a' * b) (a' * b'),
          add_assoc (a * b) (-(a' * b)),
          ← add_assoc (-(a' * b)) (a' * b) (-(a' * b')),
          neg_add_cancel, zero_add, ← sub_eq_add_neg]
    rw [← add_assoc, h1, h2]
  rw [hsplit]
  have he0 : (0 : FieldLeanRat) ≤ e := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_nonneg (a - a')) ha
  have h_quad : ratAbs ((a - a') * (b - b')) ≤ e := by
    rw [ratAbs_mul]
    have hm := _root_.AxiomaticCircuits.hyst_le_trans
      (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right ha (ratAbs_nonneg (b - b')))
      (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hb he0)
    have hee : e * e ≤ e * 1 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left he1 he0
    rw [mul_one] at hee
    exact _root_.AxiomaticCircuits.hyst_le_trans hm hee
  have h1 : ratAbs ((a - a') * b') ≤ e + e := by
    rw [ratAbs_mul]
    have hm := _root_.AxiomaticCircuits.hyst_le_trans
      (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right ha (ratAbs_nonneg b'))
      (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hb'_bd he0)
    rw [mul_comm e 2, ct_two_mul e] at hm
    exact hm
  have h2 : ratAbs (a' * (b - b')) ≤ e + e := by
    rw [ratAbs_mul]
    have hm := _root_.AxiomaticCircuits.hyst_le_trans
      (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hb (ratAbs_nonneg a'))
      (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right ha'_bd he0)
    rwa [ct_two_mul e] at hm
  exact _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _)
    (_root_.AxiomaticCircuits.hyst_add_le_add h_quad (_root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add h1 h2)))

private theorem ct_twelve_invSucc16_le (k : Nat) :
    let e := invSucc (16 * (k + 1) - 1)
    (e + e) + ((e + ((e + e) + (e + e))) + (e + ((e + e) + (e + e)))) ≤ invSucc k := by
  intro e
  have h4e_nn : (0 : FieldLeanRat) ≤ (e + e) + (e + e) :=
    add_nonneg (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
               (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  have h16_eq : ((e + e) + ((e + ((e + e) + (e + e))) + (e + ((e + e) + (e + e))))) +
      ((e + e) + (e + e)) = invSucc k := by
    have hd1 : e + e = invSucc (8 * (k + 1) - 1) := by
      change invSucc (16 * (k + 1) - 1) + invSucc (16 * (k + 1) - 1) = invSucc (8 * (k + 1) - 1)
      have hm : 2 * (8 * (k + 1)) - 1 = 16 * (k + 1) - 1 := by
        rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux]
      rw [← hm]
      exact _root_.AxiomaticCircuits.shared_367_ct_invSucc_double_eq (8 * (k + 1)) (Nat.mul_pos (Nat.succ_pos 7) (Nat.succ_pos k))
    have hd2 : invSucc (8 * (k + 1) - 1) + invSucc (8 * (k + 1) - 1) = invSucc (4 * (k + 1) - 1) := by
      have hm : 2 * (4 * (k + 1)) - 1 = 8 * (k + 1) - 1 := by
        rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux]
      rw [← hm]
      exact _root_.AxiomaticCircuits.shared_367_ct_invSucc_double_eq (4 * (k + 1)) (Nat.mul_pos (Nat.succ_pos 3) (Nat.succ_pos k))
    have hd3 : invSucc (4 * (k + 1) - 1) + invSucc (4 * (k + 1) - 1) = invSucc (2 * (k + 1) - 1) := by
      have hm : 2 * (2 * (k + 1)) - 1 = 4 * (k + 1) - 1 := by
        rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux]
      rw [← hm]
      exact _root_.AxiomaticCircuits.shared_367_ct_invSucc_double_eq (2 * (k + 1)) (Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos k))
    have hd4 : invSucc (2 * (k + 1) - 1) + invSucc (2 * (k + 1) - 1) = invSucc k :=
      _root_.AxiomaticCircuits.shared_367_ct_invSucc_double_eq (k + 1) (Nat.succ_pos k)
    have h55 : (e + ((e + e) + (e + e))) + (e + ((e + e) + (e + e))) =
        (e + e) + (((e + e) + (e + e)) + ((e + e) + (e + e))) := by
      let e4 := (e + e) + (e + e)
      change (e + e4) + (e + e4) = (e + e) + (e4 + e4)
      rw [add_assoc e e4 (e + e4), ← add_assoc e4 e e4, add_comm e4 e,
          add_assoc e e4 e4, ← add_assoc e e (e4 + e4)]
    have hrearr16 : ((e + e) + ((e + ((e + e) + (e + e))) + (e + ((e + e) + (e + e))))) +
        ((e + e) + (e + e)) =
        (((e + e) + (e + e)) + ((e + e) + (e + e))) +
        (((e + e) + (e + e)) + ((e + e) + (e + e))) := by
      rw [h55]
      let e2 := e + e
      let e4 := e2 + e2
      change (e2 + (e2 + (e4 + e4))) + e4 = (e4 + e4) + (e4 + e4)
      rw [← add_assoc e2 e2 (e4 + e4)]
      change (e4 + (e4 + e4)) + e4 = (e4 + e4) + (e4 + e4)
      rw [add_assoc e4 (e4 + e4) e4, add_comm (e4 + e4) e4, ← add_assoc e4 e4 (e4 + e4)]
    rw [hrearr16, hd1, hd2, hd3, hd4]
  have hpad := _root_.AxiomaticCircuits.OrderedField.add_le_add_left h4e_nn
    ((e + e) + ((e + ((e + e) + (e + e))) + (e + ((e + e) + (e + e)))))
  rw [add_zero, h16_eq] at hpad
  exact hpad

private theorem ct_ring_cos_decomp (C Ct P1 Pt1 P2 Pt2 : FieldLeanRat) :
    C - (P1 - P2) = ((C - Ct) + (Ct - (Pt1 - Pt2))) + (-(P1 - Pt1) + (P2 - Pt2)) := by
  have h1 : (C - Ct) + (Ct - (Pt1 - Pt2)) = C - (Pt1 - Pt2) := by
    rw [sub_eq_add_neg C Ct, sub_eq_add_neg Ct (Pt1 - Pt2),
        add_assoc C (-Ct), ← add_assoc (-Ct) Ct, neg_add_cancel, zero_add, ← sub_eq_add_neg]
  have h2 : -(Pt1 - Pt2) + (-(P1 - Pt1) + (P2 - Pt2)) = -(P1 - P2) := by
    rw [sub_eq_add_neg Pt1 Pt2, sub_eq_add_neg P1 Pt1, sub_eq_add_neg P2 Pt2,
        _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg, neg_neg,
        add_comm (-Pt1) Pt2, add_assoc Pt2 (-Pt1),
        ← add_assoc (-Pt1) (-P1 + Pt1), add_comm (-P1) Pt1,
        ← add_assoc (-Pt1) Pt1 (-P1), neg_add_cancel, zero_add,
        add_comm (-P1) (P2 + -Pt2),
        ← add_assoc Pt2 (P2 + -Pt2) (-P1), add_comm P2 (-Pt2),
        ← add_assoc Pt2 (-Pt2) P2, add_neg_cancel, zero_add,
        add_comm P2 (-P1), sub_eq_add_neg P1 P2, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev, neg_neg]
  rw [h1, sub_eq_add_neg C (Pt1 - Pt2), add_assoc C, h2, ← sub_eq_add_neg]

private theorem ct_ring_sin_decomp (S St P1 Pt1 P2 Pt2 : FieldLeanRat) :
    S - (P1 + P2) = ((S - St) + (St - (Pt1 + Pt2))) + (-(P1 - Pt1) + -(P2 - Pt2)) := by
  have h1 : (S - St) + (St - (Pt1 + Pt2)) = S - (Pt1 + Pt2) := by
    rw [sub_eq_add_neg S St, sub_eq_add_neg St (Pt1 + Pt2),
        add_assoc S (-St), ← add_assoc (-St) St, neg_add_cancel, zero_add, ← sub_eq_add_neg]
  have h2 : -(Pt1 + Pt2) + (-(P1 - Pt1) + -(P2 - Pt2)) = -(P1 + P2) := by
    rw [sub_eq_add_neg P1 Pt1, sub_eq_add_neg P2 Pt2,
        _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev Pt1 Pt2, _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev P1 (-Pt1), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev P2 (-Pt2),
        neg_neg, neg_neg,
        add_assoc (-Pt1) (-Pt2), ← add_assoc (-Pt2) (-P1 + Pt1),
        add_comm (-Pt2) (-P1 + Pt1), add_assoc (-P1 + Pt1) (-Pt2) (-P2 + Pt2),
        add_comm (-P2) Pt2, ← add_assoc (-Pt2) Pt2 (-P2), neg_add_cancel, zero_add,
        ← add_assoc (-Pt1) (-P1 + Pt1) (-P2), add_comm (-P1) Pt1,
        ← add_assoc (-Pt1) Pt1 (-P1), neg_add_cancel, zero_add,
        ← _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev P1 P2]
  rw [h1, sub_eq_add_neg S (Pt1 + Pt2), add_assoc S, h2, ← sub_eq_add_neg]

/-- Constructive cosine angle-addition theorem on `CauchyReal`, lifted from `cos_add_tendstoZero` (`L2673`). -/
theorem realCos_add (x y : CauchyReal) :
    realCos (realAdd x y) ≈ᵣ
      realSub (realMul (realCos x) (realCos y)) (realMul (realSin x) (realSin y)) := by
  intro k
  let m16 := 16 * (k + 1) - 1
  let e := invSucc m16
  let Bsum := realBound (realAdd x y)
  let Bx := realBound x
  let By := realBound y
  let D0 := natMax (ct_deg Bsum (2 * m16 + 1))
              (natMax (ct_deg Bx (2 * m16 + 1)) (ct_deg By (2 * m16 + 1)))
  let N0 := natMax (ct_evalStart (realAdd x y) m16)
              (natMax (ct_evalStart x m16) (ct_evalStart y m16))
  refine ⟨N0, fun n hn => ?_⟩
  have hn_sum : ct_evalStart (realAdd x y) m16 ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hn_xy : natMax (ct_evalStart x m16) (ct_evalStart y m16) ≤ n :=
    Nat.le_trans (le_natMax_right _ _) hn
  have hn_x : ct_evalStart x m16 ≤ n := Nat.le_trans (le_natMax_left _ _) hn_xy
  have hn_y : ct_evalStart y m16 ≤ n := Nat.le_trans (le_natMax_right _ _) hn_xy
  obtain ⟨Nbx, hbx⟩ := (sin_cos_eventually_bounded_two (x.seq n)).2
  obtain ⟨Nbsx, hbsx⟩ := (sin_cos_eventually_bounded_two (x.seq n)).1
  obtain ⟨Nby, hby⟩ := (sin_cos_eventually_bounded_two (y.seq n)).2
  obtain ⟨Nbsy, hbsy⟩ := (sin_cos_eventually_bounded_two (y.seq n)).1
  obtain ⟨Dt, hDt⟩ :=
    cos_add_tendstoZero isArchimedean_FieldLeanRat (x.seq n) (y.seq n) e (invSucc_pos m16)
  let D := natMax (natMax D0 Dt) (natMax (natMax Nbx Nbsx) (natMax Nby Nbsy))
  have hD0 : D0 ≤ D := Nat.le_trans (le_natMax_left D0 Dt) (le_natMax_left _ _)
  have hD_sum : ct_deg Bsum (2 * m16 + 1) ≤ D := Nat.le_trans (le_natMax_left _ _) hD0
  have hD_x : ct_deg Bx (2 * m16 + 1) ≤ D :=
    Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hD0)
  have hD_y : ct_deg By (2 * m16 + 1) ≤ D :=
    Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hD0)
  have h_csum := ct_realCos_approx (realAdd x y) m16 n D hn_sum hD_sum
  have h_cx := ct_realCos_approx x m16 n D hn_x hD_x
  have h_cy := ct_realCos_approx y m16 n D hn_y hD_y
  have h_sx := ct_realSin_approx x m16 n D hn_x hD_x
  have h_sy := ct_realSin_approx y m16 n D hn_y hD_y
  have h_tay_pair := hDt D (Nat.le_trans (le_natMax_right D0 Dt) (le_natMax_left _ _))
  have h_tay : ratAbs (cosTaylor (x.seq n + y.seq n) D -
      (cosTaylor (x.seq n) D * cosTaylor (y.seq n) D -
       sinTaylor (x.seq n) D * sinTaylor (y.seq n) D)) ≤ e :=
    ratAbs_le_iff.mpr ⟨le_of_lt h_tay_pair.1, le_of_lt h_tay_pair.2⟩
  have hDb : natMax (natMax Nbx Nbsx) (natMax Nby Nbsy) ≤ D := le_natMax_right _ _
  have hcx_2 : ratAbs (cosTaylor (x.seq n) D) ≤ 2 :=
    ratAbs_le_iff.mpr (hbx D (Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_left _ _) hDb)))
  have hsx_2 : ratAbs (sinTaylor (x.seq n) D) ≤ 2 :=
    ratAbs_le_iff.mpr (hbsx D (Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_left _ _) hDb)))
  have hcy_2 : ratAbs (cosTaylor (y.seq n) D) ≤ 2 :=
    ratAbs_le_iff.mpr (hby D (Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hDb)))
  have hsy_2 : ratAbs (sinTaylor (y.seq n) D) ≤ 2 :=
    ratAbs_le_iff.mpr (hbsy D (Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hDb)))
  have he1 : e ≤ 1 := by
    have h1 : invSucc m16 ≤ invSucc 0 := invSucc_le_invSucc (Nat.zero_le m16)
    rwa [invSucc_eq_inv 0, ratNatCast_one, _root_.AxiomaticCircuits.cdi_rat_inv_one] at h1
  have hp_cc := ct_prod_diff_five_eps he1 hcx_2 hcy_2 h_cx h_cy
  have hp_ss := ct_prod_diff_five_eps he1 hsx_2 hsy_2 h_sx h_sy
  change ratAbs ((realCos (realAdd x y)).seq n -
    ((realCos x).seq n * (realCos y).seq n - (realSin x).seq n * (realSin y).seq n)) ≤ invSucc k
  rw [ct_ring_cos_decomp
        ((realCos (realAdd x y)).seq n) (cosTaylor (x.seq n + y.seq n) D)
        ((realCos x).seq n * (realCos y).seq n) (cosTaylor (x.seq n) D * cosTaylor (y.seq n) D)
        ((realSin x).seq n * (realSin y).seq n) (sinTaylor (x.seq n) D * sinTaylor (y.seq n) D)]
  have h_left := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add h_csum h_tay)
  have h_right : ratAbs (-(((realCos x).seq n * (realCos y).seq n -
      cosTaylor (x.seq n) D * cosTaylor (y.seq n) D)) +
      ((realSin x).seq n * (realSin y).seq n -
      sinTaylor (x.seq n) D * sinTaylor (y.seq n) D)) ≤
      (e + ((e + e) + (e + e))) + (e + ((e + e) + (e + e))) := by
    refine _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) ?_
    rw [ratAbs_neg]
    exact _root_.AxiomaticCircuits.hyst_add_le_add hp_cc hp_ss
  exact _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _)
    (_root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.hyst_add_le_add h_left h_right) (ct_twelve_invSucc16_le k))

/-- Constructive sine angle-addition theorem on `CauchyReal`, lifted from `sin_add_tendstoZero` (`L2697`). -/
theorem realSin_add (x y : CauchyReal) :
    realSin (realAdd x y) ≈ᵣ
      realAdd (realMul (realSin x) (realCos y)) (realMul (realCos x) (realSin y)) := by
  intro k
  let m16 := 16 * (k + 1) - 1
  let e := invSucc m16
  let Bsum := realBound (realAdd x y)
  let Bx := realBound x
  let By := realBound y
  let D0 := natMax (ct_deg Bsum (2 * m16 + 1))
              (natMax (ct_deg Bx (2 * m16 + 1)) (ct_deg By (2 * m16 + 1)))
  let N0 := natMax (ct_evalStart (realAdd x y) m16)
              (natMax (ct_evalStart x m16) (ct_evalStart y m16))
  refine ⟨N0, fun n hn => ?_⟩
  have hn_sum : ct_evalStart (realAdd x y) m16 ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hn_xy : natMax (ct_evalStart x m16) (ct_evalStart y m16) ≤ n :=
    Nat.le_trans (le_natMax_right _ _) hn
  have hn_x : ct_evalStart x m16 ≤ n := Nat.le_trans (le_natMax_left _ _) hn_xy
  have hn_y : ct_evalStart y m16 ≤ n := Nat.le_trans (le_natMax_right _ _) hn_xy
  obtain ⟨Nbx, hbx⟩ := (sin_cos_eventually_bounded_two (x.seq n)).2
  obtain ⟨Nbsx, hbsx⟩ := (sin_cos_eventually_bounded_two (x.seq n)).1
  obtain ⟨Nby, hby⟩ := (sin_cos_eventually_bounded_two (y.seq n)).2
  obtain ⟨Nbsy, hbsy⟩ := (sin_cos_eventually_bounded_two (y.seq n)).1
  obtain ⟨Dt, hDt⟩ :=
    sin_add_tendstoZero isArchimedean_FieldLeanRat (x.seq n) (y.seq n) e (invSucc_pos m16)
  let D := natMax (natMax D0 Dt) (natMax (natMax Nbx Nbsx) (natMax Nby Nbsy))
  have hD0 : D0 ≤ D := Nat.le_trans (le_natMax_left D0 Dt) (le_natMax_left _ _)
  have hD_sum : ct_deg Bsum (2 * m16 + 1) ≤ D := Nat.le_trans (le_natMax_left _ _) hD0
  have hD_x : ct_deg Bx (2 * m16 + 1) ≤ D :=
    Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hD0)
  have hD_y : ct_deg By (2 * m16 + 1) ≤ D :=
    Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hD0)
  have h_ssum := ct_realSin_approx (realAdd x y) m16 n D hn_sum hD_sum
  have h_sx := ct_realSin_approx x m16 n D hn_x hD_x
  have h_cy := ct_realCos_approx y m16 n D hn_y hD_y
  have h_cx := ct_realCos_approx x m16 n D hn_x hD_x
  have h_sy := ct_realSin_approx y m16 n D hn_y hD_y
  have h_tay_pair := hDt D (Nat.le_trans (le_natMax_right D0 Dt) (le_natMax_left _ _))
  have h_tay : ratAbs (sinTaylor (x.seq n + y.seq n) D -
      (sinTaylor (x.seq n) D * cosTaylor (y.seq n) D +
       cosTaylor (x.seq n) D * sinTaylor (y.seq n) D)) ≤ e :=
    ratAbs_le_iff.mpr ⟨le_of_lt h_tay_pair.1, le_of_lt h_tay_pair.2⟩
  have hDb : natMax (natMax Nbx Nbsx) (natMax Nby Nbsy) ≤ D := le_natMax_right _ _
  have hcx_2 : ratAbs (cosTaylor (x.seq n) D) ≤ 2 :=
    ratAbs_le_iff.mpr (hbx D (Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_left _ _) hDb)))
  have hsx_2 : ratAbs (sinTaylor (x.seq n) D) ≤ 2 :=
    ratAbs_le_iff.mpr (hbsx D (Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_left _ _) hDb)))
  have hcy_2 : ratAbs (cosTaylor (y.seq n) D) ≤ 2 :=
    ratAbs_le_iff.mpr (hby D (Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hDb)))
  have hsy_2 : ratAbs (sinTaylor (y.seq n) D) ≤ 2 :=
    ratAbs_le_iff.mpr (hbsy D (Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hDb)))
  have he1 : e ≤ 1 := by
    have h1 : invSucc m16 ≤ invSucc 0 := invSucc_le_invSucc (Nat.zero_le m16)
    rwa [invSucc_eq_inv 0, ratNatCast_one, _root_.AxiomaticCircuits.cdi_rat_inv_one] at h1
  have hp_sc := ct_prod_diff_five_eps he1 hsx_2 hcy_2 h_sx h_cy
  have hp_cs := ct_prod_diff_five_eps he1 hcx_2 hsy_2 h_cx h_sy
  change ratAbs ((realSin (realAdd x y)).seq n -
    ((realSin x).seq n * (realCos y).seq n + (realCos x).seq n * (realSin y).seq n)) ≤ invSucc k
  rw [ct_ring_sin_decomp
        ((realSin (realAdd x y)).seq n) (sinTaylor (x.seq n + y.seq n) D)
        ((realSin x).seq n * (realCos y).seq n) (sinTaylor (x.seq n) D * cosTaylor (y.seq n) D)
        ((realCos x).seq n * (realSin y).seq n) (cosTaylor (x.seq n) D * sinTaylor (y.seq n) D)]
  have h_left := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add h_ssum h_tay)
  have h_right : ratAbs (-((realSin x).seq n * (realCos y).seq n -
      sinTaylor (x.seq n) D * cosTaylor (y.seq n) D) +
      -((realCos x).seq n * (realSin y).seq n -
      cosTaylor (x.seq n) D * sinTaylor (y.seq n) D)) ≤
      (e + ((e + e) + (e + e))) + (e + ((e + e) + (e + e))) := by
    refine _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) ?_
    rw [ratAbs_neg, ratAbs_neg]
    exact _root_.AxiomaticCircuits.hyst_add_le_add hp_sc hp_cs
  exact _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _)
    (_root_.AxiomaticCircuits.hyst_le_trans (_root_.AxiomaticCircuits.hyst_add_le_add h_left h_right) (ct_twelve_invSucc16_le k))

/-! ## Double-Angle Range-Folding Reduction (`cosDoubleAngle`, `sinDoubleAngle`, `ratCosFast`, `ratSinFast`)

`factNat` and `chooseN` are canonically unified directly onto `natFact` (`FieldLean.Core.uFact`)
and `natChoose` (`FieldLean.Core.uChoose`). -/

/-- Exact double-angle cosine polynomial `2c² - 1`. -/
def cosDoubleAngle {F : Type u} [OrderedField F] (c : F) : F :=
  2 * (c * c) - 1

/-- Exact double-angle sine polynomial `2sc`. -/
def sinDoubleAngle {F : Type u} [OrderedField F] (s c : F) : F :=
  2 * (s * c)

/-- Single double-angle step `(cos θ, sin θ) ↦ (cos 2θ, sin 2θ)`. -/
def trigDoubleStep {F : Type u} [OrderedField F] (p : F × F) : F × F :=
  (cosDoubleAngle p.1, sinDoubleAngle p.2 p.1)

/-- Iterate `trigDoubleStep` `m` times (`θ ↦ 2^m θ`). -/
def trigRepeatDouble {F : Type u} [OrderedField F] (p : F × F) : Nat → F × F
  | 0 => p
  | m + 1 => trigDoubleStep (trigRepeatDouble p m)

/-- Exact polynomial factorization of the cosine double-angle error:
    `cosDoubleAngle c₁ - cosDoubleAngle c₂ = 2 * (c₁ - c₂) * (c₁ + c₂)`. -/
theorem cosDoubleAngle_sub_eq {F : Type u} [OrderedField F] (c₁ c₂ : F) :
    cosDoubleAngle c₁ - cosDoubleAngle c₂ = 2 * (c₁ - c₂) * (c₁ + c₂) := by
  unfold cosDoubleAngle
  have h1 : (2 * (c₁ * c₁) - 1) - (2 * (c₂ * c₂) - 1) = 2 * (c₁ * c₁ - c₂ * c₂) := by
    rw [sub_eq_add_neg (2 * (c₁ * c₁)), sub_eq_add_neg (2 * (c₂ * c₂)),
        sub_eq_add_neg (2 * (c₁ * c₁) + -1), neg_add, neg_neg,
        add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg, mul_sub]
  have h2 : c₁ * c₁ - c₂ * c₂ = (c₁ - c₂) * (c₁ + c₂) := by
    rw [sub_mul, mul_add, mul_add, mul_comm c₂ c₁,
        sub_eq_add_neg (c₁ * c₁ + c₁ * c₂), neg_add,
        ← add_assoc, add_assoc (c₁ * c₁), add_neg_cancel, add_zero, ← sub_eq_add_neg]
  rw [h1, h2, mul_assoc]

/-- Exact polynomial factorization of the sine double-angle error:
    `sinDoubleAngle s₁ c₁ - sinDoubleAngle s₂ c₂ = 2 * ((s₁ - s₂) * c₁ + s₂ * (c₁ - c₂))`. -/
theorem sinDoubleAngle_sub_eq {F : Type u} [OrderedField F] (s₁ c₁ s₂ c₂ : F) :
    sinDoubleAngle s₁ c₁ - sinDoubleAngle s₂ c₂ =
      2 * ((s₁ - s₂) * c₁ + s₂ * (c₁ - c₂)) := by
  unfold sinDoubleAngle
  rw [← mul_sub]
  congr 1
  rw [sub_mul, mul_sub,
      sub_eq_add_neg (s₁ * c₁) (s₂ * c₁), sub_eq_add_neg (s₂ * c₁) (s₂ * c₂),
      add_assoc (s₁ * c₁), ← add_assoc (-(s₂ * c₁)), neg_add_cancel, zero_add, ← sub_eq_add_neg]

/-- Pythagorean identity is preserved identically by double-angle steps:
    if `c² + s² = 1`, then `(cosDoubleAngle c)² + (sinDoubleAngle s c)² = 1`. -/
theorem pythagorean_preserved_by_doubleAngle {F : Type u} [OrderedField F] {c s : F}
    (h : c * c + s * s = 1) :
    cosDoubleAngle c * cosDoubleAngle c + sinDoubleAngle s c * sinDoubleAngle s c = 1 := by
  unfold cosDoubleAngle sinDoubleAngle
  have h2 : (2 : F) = 1 + 1 := rfl
  have h4_eq : (4 : F) = (2 : F) * (2 : F) := by
    change (2 : F) + 2 = 2 * (1 + 1)
    rw [mul_add, mul_one]
  have hsq_s : s * s = 1 - c * c := by
    have ht := congrArg (fun t => t - c * c) h
    dsimp only at ht
    rwa [add_comm (c * c) (s * s), sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero] at ht
  have hcos : (2 * (c * c) - 1) * (2 * (c * c) - 1) =
      4 * (c * c) * (c * c) - 4 * (c * c) + 1 := by
    rw [h4_eq, sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one]
    rw [sub_eq_add_neg (2 * (c * c) * (2 * (c * c))), sub_eq_add_neg (2 * (c * c) * (2 * (c * c)) + _),
        sub_eq_add_neg (2 * (c * c)) 1, neg_add, neg_neg]
    have h4 : (2 * (c * c)) * (2 * (c * c)) = (2 * 2) * (c * c) * (c * c) := by
      rw [mul_assoc 2, ← mul_assoc (c * c) 2 (c * c), mul_comm (c * c) 2,
          mul_assoc 2 (c * c) (c * c), ← mul_assoc 2 2, ← mul_assoc (2 * 2)]
    have h22 : 2 * (c * c) + 2 * (c * c) = (2 * 2) * (c * c) := by
      rw [← add_mul]
      exact congrArg (fun k => k * (c * c)) h4_eq
    calc (2 * (c * c)) * (2 * (c * c)) + -(2 * (c * c)) + (-(2 * (c * c)) + 1)
      _ = (2 * (c * c)) * (2 * (c * c)) + (-(2 * (c * c)) + -(2 * (c * c))) + 1 := by
            rw [← add_assoc, ← add_assoc]
      _ = (2 * 2) * (c * c) * (c * c) + -((2 * 2) * (c * c)) + 1 := by
            rw [h4, ← neg_add, h22]
      _ = (2 * 2) * (c * c) * (c * c) - (2 * 2) * (c * c) + 1 := by
            rw [← sub_eq_add_neg]
  have hsin : (2 * (s * c)) * (2 * (s * c)) = 4 * (c * c) - 4 * (c * c) * (c * c) := by
    rw [h4_eq]
    calc (2 * (s * c)) * (2 * (s * c))
      _ = (2 * 2) * ((s * c) * (s * c)) := by
            rw [mul_assoc 2, ← mul_assoc (s * c) 2 (s * c), mul_comm (s * c) 2,
                mul_assoc 2 (s * c) (s * c), ← mul_assoc 2 2]
      _ = (2 * 2) * ((s * s) * (c * c)) := by
            congr 1
            rw [mul_assoc s c (s * c), ← mul_assoc c s c, mul_comm c s,
                mul_assoc s c c, ← mul_assoc s s (c * c)]
      _ = (2 * 2) * ((1 - c * c) * (c * c)) := by rw [hsq_s]
      _ = (2 * 2) * (c * c - (c * c) * (c * c)) := by rw [sub_mul, one_mul]
      _ = (2 * 2) * (c * c) - (2 * 2) * (c * c) * (c * c) := by
            rw [mul_sub, ← mul_assoc (2 * 2) (c * c) (c * c)]
  rw [hcos, hsin]
  let A : F := 4 * (c * c) * (c * c)
  let B : F := 4 * (c * c)
  change A - B + 1 + (B - A) = 1
  rw [sub_eq_add_neg A B, sub_eq_add_neg B A]
  calc A + -B + 1 + (B + -A)
    _ = (A + -A) + (-B + B) + 1 := by
          rw [add_assoc (A + -B) 1 (B + -A), add_comm 1 (B + -A),
              ← add_assoc (A + -B), add_comm B (-A), add_add_add_comm]
    _ = 0 + 0 + 1 := by rw [add_neg_cancel, neg_add_cancel]
    _ = 1 := by rw [add_zero, zero_add]

/-- Concrete double-angle error bound for cosine on `FieldLeanRat`:
    if `|c₁| ≤ M`, `|c₂| ≤ M`, and `|c₁ - c₂| ≤ ε`, then
    `|cosDoubleAngle c₁ - cosDoubleAngle c₂| ≤ 4 * M * ε`. -/
theorem cosDoubleAngle_abs_err {c₁ c₂ M ε : FieldLeanRat}
    (hc₁ : ratAbs c₁ ≤ M) (hc₂ : ratAbs c₂ ≤ M) (hε : ratAbs (c₁ - c₂) ≤ ε) :
    ratAbs (cosDoubleAngle c₁ - cosDoubleAngle c₂) ≤ 4 * M * ε := by
  have h2_nn : (0 : FieldLeanRat) ≤ 2 := le_of_lt two_pos
  have h2_eq : (2 : FieldLeanRat) = 1 + 1 := rfl
  have h4_eq : (4 : FieldLeanRat) = 2 * 2 := by
    change (2 : FieldLeanRat) + 2 = 2 * (1 + 1)
    rw [mul_add, mul_one]
  have hsum : ratAbs (c₁ + c₂) ≤ 2 * M := by
    have ht := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le c₁ c₂) (_root_.AxiomaticCircuits.hyst_add_le_add hc₁ hc₂)
    rwa [show M + M = 2 * M by rw [h2_eq, add_mul, one_mul]] at ht
  rw [cosDoubleAngle_sub_eq, ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg h2_nn]
  have hstep1 : ratAbs (c₁ - c₂) * ratAbs (c₁ + c₂) ≤ ε * (2 * M) :=
    ct_mul_le_mul_nonneg (ratAbs_nonneg _) (ratAbs_nonneg _) hε hsum
  have hstep2 : 2 * (ratAbs (c₁ - c₂) * ratAbs (c₁ + c₂)) ≤ 2 * (ε * (2 * M)) :=
    _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hstep1 h2_nn
  calc 2 * ratAbs (c₁ - c₂) * ratAbs (c₁ + c₂)
    _ = 2 * (ratAbs (c₁ - c₂) * ratAbs (c₁ + c₂)) := mul_assoc _ _ _
    _ ≤ 2 * (ε * (2 * M)) := hstep2
    _ = (2 * 2) * M * ε := by
          rw [mul_comm ε (2 * M), ← mul_assoc 2 (2 * M), ← mul_assoc 2 2]
    _ = 4 * M * ε := by rw [← h4_eq]

/-- Concrete double-angle error bound for sine on `FieldLeanRat`:
    if `|c₁| ≤ M`, `|s₂| ≤ M`, `|s₁ - s₂| ≤ ε`, and `|c₁ - c₂| ≤ ε`, then
    `|sinDoubleAngle s₁ c₁ - sinDoubleAngle s₂ c₂| ≤ 4 * M * ε`. -/
theorem sinDoubleAngle_abs_err {s₁ c₁ s₂ c₂ M ε : FieldLeanRat}
    (hc₁ : ratAbs c₁ ≤ M) (hs₂ : ratAbs s₂ ≤ M)
    (hs_err : ratAbs (s₁ - s₂) ≤ ε) (hc_err : ratAbs (c₁ - c₂) ≤ ε) :
    ratAbs (sinDoubleAngle s₁ c₁ - sinDoubleAngle s₂ c₂) ≤ 4 * M * ε := by
  have h2_nn : (0 : FieldLeanRat) ≤ 2 := le_of_lt two_pos
  have h2_eq : (2 : FieldLeanRat) = 1 + 1 := rfl
  have h4_eq : (4 : FieldLeanRat) = 2 * 2 := by
    change (2 : FieldLeanRat) + 2 = 2 * (1 + 1)
    rw [mul_add, mul_one]
  rw [sinDoubleAngle_sub_eq, ratAbs_mul, ratAbs_of_nonneg h2_nn]
  have ht1 : ratAbs ((s₁ - s₂) * c₁) ≤ ε * M := by
    rw [ratAbs_mul]
    exact ct_mul_le_mul_nonneg (ratAbs_nonneg _) (ratAbs_nonneg _) hs_err hc₁
  have ht2 : ratAbs (s₂ * (c₁ - c₂)) ≤ M * ε := by
    rw [ratAbs_mul]
    exact ct_mul_le_mul_nonneg (ratAbs_nonneg _) (ratAbs_nonneg _) hs₂ hc_err
  have hsum : ratAbs ((s₁ - s₂) * c₁ + s₂ * (c₁ - c₂)) ≤ 2 * M * ε := by
    have ht := _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_add_le _ _) (_root_.AxiomaticCircuits.hyst_add_le_add ht1 ht2)
    rwa [mul_comm ε M, show M * ε + M * ε = 2 * M * ε by
      rw [← add_mul, show M + M = 2 * M by rw [h2_eq, add_mul, one_mul]]] at ht
  calc 2 * ratAbs ((s₁ - s₂) * c₁ + s₂ * (c₁ - c₂))
    _ ≤ 2 * (2 * M * ε) := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hsum h2_nn
    _ = 4 * M * ε := by rw [← mul_assoc 2 (2 * M) ε, ← mul_assoc 2 2 M, ← h4_eq]

/-- Range-folded rational cosine: scales `x` down by `2^halvings`, evaluates `cosTaylor`/`sinTaylor`
    of degree `deg`, and applies `halvings` double-angle steps. -/
def ratCosFast (x : FieldLeanRat) (halvings deg : Nat) : FieldLeanRat :=
  let s := x / natCastF (2 ^ halvings)
  (trigRepeatDouble (cosTaylor s deg, sinTaylor s deg) halvings).1

/-- Range-folded rational sine: scales `x` down by `2^halvings`, evaluates `cosTaylor`/`sinTaylor`
    of degree `deg`, and applies `halvings` double-angle steps. -/
def ratSinFast (x : FieldLeanRat) (halvings deg : Nat) : FieldLeanRat :=
  let s := x / natCastF (2 ^ halvings)
  (trigRepeatDouble (cosTaylor s deg, sinTaylor s deg) halvings).2

private theorem trigRepeatDouble_one_zero :
    ∀ m : Nat, trigRepeatDouble ((1 : FieldLeanRat), (0 : FieldLeanRat)) m = (1, 0)
  | 0 => rfl
  | m + 1 => by
    change trigDoubleStep (trigRepeatDouble (1, 0) m) = (1, 0)
    rw [trigRepeatDouble_one_zero m]
    unfold trigDoubleStep cosDoubleAngle sinDoubleAngle
    have h2_eq : (2 : FieldLeanRat) = 1 + 1 := rfl
    have h1 : (2 : FieldLeanRat) * (1 * 1) - 1 = 1 := by
      rw [mul_one, mul_one, h2_eq, sub_eq_add_neg, add_assoc,
          add_neg_cancel, add_zero]
    have h2 : (2 : FieldLeanRat) * ((0 : FieldLeanRat) * 1) = 0 := by
      rw [zero_mul, mul_zero]
    rw [h1, h2]

theorem ratCosFast_zero (halvings deg : Nat) :
    ratCosFast 0 halvings deg = 1 := by
  unfold ratCosFast
  dsimp only
  have hdiv : (0 : FieldLeanRat) / natCastF (2 ^ halvings) = 0 := by
    rw [div_eq_mul_inv, zero_mul]
  rw [hdiv, cosTaylor_zero, sinTaylor_zero, trigRepeatDouble_one_zero]

theorem ratSinFast_zero (halvings deg : Nat) :
    ratSinFast 0 halvings deg = 0 := by
  unfold ratSinFast
  dsimp only
  have hdiv : (0 : FieldLeanRat) / natCastF (2 ^ halvings) = 0 := by
    rw [div_eq_mul_inv, zero_mul]
  rw [hdiv, cosTaylor_zero, sinTaylor_zero, trigRepeatDouble_one_zero]

/-! ## Constructive Continuum Parity, `π/2`, Positivity & Cancellation Foundations (`0` Axioms) -/

/-- Even parity of continuum `realCos` from power-series parity `cosTaylor_neg`. -/
theorem realCos_neg (x : CauchyReal) : realCos (realNeg x) ≈ᵣ realCos x := by
  intro k
  let k2 := 2 * k + 1
  let N := natMax (ct_evalStart (realNeg x) k2) (ct_evalStart x k2)
  let D := natMax (ct_deg (realBound (realNeg x)) (2 * k2 + 1))
                  (ct_deg (realBound x) (2 * k2 + 1))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := ct_realCos_approx (realNeg x) k2 n D
    (Nat.le_trans (le_natMax_left _ _) hn) (le_natMax_left _ _)
  have h2 := ct_realCos_approx x k2 n D
    (Nat.le_trans (le_natMax_right _ _) hn) (le_natMax_right _ _)
  have hneg_eq : cosTaylor ((realNeg x).seq n) D = cosTaylor (x.seq n) D :=
    cosTaylor_neg (x.seq n) D
  rw [hneg_eq] at h1
  rw [ratAbs_sub_comm] at h2
  have htri := ratAbs_sub_le ((realCos (realNeg x)).seq n) (cosTaylor (x.seq n) D) ((realCos x).seq n)
  have hsum := _root_.AxiomaticCircuits.hyst_add_le_add h1 h2
  rw [invSucc_add_invSucc_eq k] at hsum
  exact _root_.AxiomaticCircuits.hyst_le_trans htri hsum

/-- Odd parity of continuum `realSin` from power-series parity `sinTaylor_neg`. -/
theorem realSin_neg (x : CauchyReal) : realSin (realNeg x) ≈ᵣ realNeg (realSin x) := by
  intro k
  let k2 := 2 * k + 1
  let N := natMax (ct_evalStart (realNeg x) k2) (ct_evalStart x k2)
  let D := natMax (ct_deg (realBound (realNeg x)) (2 * k2 + 1))
                  (ct_deg (realBound x) (2 * k2 + 1))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := ct_realSin_approx (realNeg x) k2 n D
    (Nat.le_trans (le_natMax_left _ _) hn) (le_natMax_left _ _)
  have h2 := ct_realSin_approx x k2 n D
    (Nat.le_trans (le_natMax_right _ _) hn) (le_natMax_right _ _)
  have hneg_eq : sinTaylor ((realNeg x).seq n) D = -sinTaylor (x.seq n) D :=
    sinTaylor_neg (x.seq n) D
  rw [hneg_eq] at h1
  have h2_neg : ratAbs ((-sinTaylor (x.seq n) D) - ((realNeg (realSin x)).seq n)) ≤ invSucc k2 := by
    change ratAbs ((-sinTaylor (x.seq n) D) - (-(realSin x).seq n)) ≤ invSucc k2
    have hsub_neg : (-sinTaylor (x.seq n) D) - (-(realSin x).seq n) =
        (realSin x).seq n - sinTaylor (x.seq n) D := by
      rw [sub_eq_add_neg (-sinTaylor (x.seq n) D) (-(realSin x).seq n),
          neg_neg, add_comm (-sinTaylor (x.seq n) D) ((realSin x).seq n), ← sub_eq_add_neg]
    rw [hsub_neg]
    exact h2
  have htri := ratAbs_sub_le ((realSin (realNeg x)).seq n)
    (-sinTaylor (x.seq n) D) ((realNeg (realSin x)).seq n)
  have hsum := _root_.AxiomaticCircuits.hyst_add_le_add h1 h2_neg
  rw [invSucc_add_invSucc_eq k] at hsum
  exact _root_.AxiomaticCircuits.hyst_le_trans htri hsum

/-- **`cos(π/2) ≈ᵣ 0`** proved bottom-up from certified bisection `realHalfPi` and `realCos`. -/
theorem realCos_halfPi_zero : realCos realHalfPi ≈ᵣ realZero := by
  intro k
  let k2 := 2 * k + 1
  let N := natMax (ct_evalStart realHalfPi k2) (k2 + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn_e : ct_evalStart realHalfPi k2 ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hn_k2 : k2 + 1 ≤ n := Nat.le_trans (le_natMax_right _ _) hn
  let D := natMax (ct_deg (realBound realHalfPi) (2 * k2 + 1)) (2 * n + 5)
  have hap : ratAbs ((realCos realHalfPi).seq n - cosTaylor (halfPiSeq n) D) ≤ invSucc k2 :=
    ct_realCos_approx realHalfPi k2 n D hn_e (le_natMax_left _ _)
  have hcos_q : ratAbs (cosTaylor (halfPiSeq n) D - 0) ≤ invSucc k2 := by
    rw [sub_zero]
    have h1 := halfPiSeq_cosTaylor_abs_le n D (le_natMax_right _ _)
    have h2 : (1 : FieldLeanRat) / trigPowF 2 n ≤ 1 / natCastF (n + 1) :=
      _root_.AxiomaticCircuits.shared_654_p188e_div_le_div_of_nonneg_of_le
        (le_of_lt OrderedField.zero_lt_one) (natCastF_pos (Nat.succ_pos n)) (powF_two_ge_succ n)
    rw [ct_inv_natCastF_eq_invSucc] at h2
    exact _root_.AxiomaticCircuits.hyst_le_trans h1
      (_root_.AxiomaticCircuits.hyst_le_trans h2 (invSucc_le_invSucc (Nat.le_of_succ_le hn_k2)))
  have htri := ratAbs_sub_le ((realCos realHalfPi).seq n) (cosTaylor (halfPiSeq n) D) 0
  have hsum := _root_.AxiomaticCircuits.hyst_add_le_add hap hcos_q
  rw [invSucc_add_invSucc_eq k] at hsum
  exact _root_.AxiomaticCircuits.hyst_le_trans htri hsum

/-- Constructive `RealPos (realSin realHalfPi)` witness from Leibniz lower bracket on `[3/2, 8/5]`. -/
def realSin_halfPi_pos : RealPos (realSin realHalfPi) where
  idx := 3
  start := ct_evalStart realHalfPi 3
  bound := fun n hn => by
    let D := natMax (ct_deg (realBound realHalfPi) 7) 1
    have hap : ratAbs ((realSin realHalfPi).seq n - sinTaylor (halfPiSeq n) D) ≤ invSucc 3 :=
      ct_realSin_approx realHalfPi 3 n D hn (le_natMax_left _ _)
    have ⟨hlo, hhi⟩ := halfPiSeq_in_interval n
    let u := halfPiSeq n
    have hu0 : (0 : FieldLeanRat) ≤ u := _root_.AxiomaticCircuits.hyst_le_trans halfPiLo0_nonneg hlo
    have hu2 : u ≤ 2 := _root_.AxiomaticCircuits.hyst_le_trans hhi halfPiHi0_le_two
    have hsin_u : (1 : FieldLeanRat) / 2 ≤ sinTaylor u D := by
      have h1 := sinTaylor_ge_odd_of_ge hu0 hu2 (k := 0) (M := D)
        (le_natMax_right (ct_deg (realBound realHalfPi) 7) 1)
      have hsin1 : sinTaylor u 1 = u - trigPowF u 3 / factF 3 := by
        change sinTerm u 0 + sinTerm u 1 = _
        unfold sinTerm
        have hp1 : trigPowF (-1 : FieldLeanRat) 1 = -1 := one_mul (-1)
        have hf1 : factF (F := FieldLeanRat) 1 = 1 := by
          rw [factF_succ, natCastF_one, one_mul]; exact natCastF_one
        change 1 * (trigPowF u 1 / factF 1) + trigPowF (-1) 1 * (trigPowF u 3 / factF 3) = _
        rw [one_mul, powF_succ, powF_zero, one_mul, hf1, _root_.AxiomaticCircuits.ord_div_one,
            hp1, neg_mul, one_mul, ← sub_eq_add_neg]
      have hu3 : trigPowF u 3 ≤ trigPowF halfPiHi0 3 := by
        have hu2_le : trigPowF u 2 ≤ trigPowF halfPiHi0 2 :=
          ct_mul_le_mul_rat (ct_mul_le_mul_rat (le_refl 1) hhi hu0 (le_of_lt OrderedField.zero_lt_one))
            hhi hu0 (powF_nonneg (_root_.AxiomaticCircuits.hyst_le_trans hu0 hhi) 1)
        exact ct_mul_le_mul_rat hu2_le hhi hu0 (powF_nonneg (_root_.AxiomaticCircuits.hyst_le_trans hu0 hhi) 2)
      have hlb : halfPiLo0 - trigPowF halfPiHi0 3 / factF 3 ≤ sinTaylor u 1 := by
        rw [hsin1, sub_eq_add_neg, sub_eq_add_neg]
        exact _root_.AxiomaticCircuits.hyst_add_le_add hlo
          (_root_.AxiomaticCircuits.hyst_neg_le_neg
            (_root_.AxiomaticCircuits.deadbt_div_le_div_of_nonneg_right hu3 (factF_pos 3)))
      have hnum : (1 : FieldLeanRat) / 2 ≤ halfPiLo0 - trigPowF halfPiHi0 3 / factF 3 := by
        have hv1 : (1 : FieldLeanRat) / 2 = FieldLeanRat.mkRat 1 2 (Nat.succ_pos 1) := by decide
        have hv2 : halfPiLo0 - trigPowF halfPiHi0 3 / factF 3 =
            FieldLeanRat.mkRat 613 750 (Nat.succ_pos 749) := by decide
        rw [hv1, hv2]
        exact Or.inl (Int.NonNeg.mk 475)
      exact _root_.AxiomaticCircuits.hyst_le_trans hnum (_root_.AxiomaticCircuits.hyst_le_trans hlb h1)
    rw [ratAbs_sub_comm] at hap
    have hdiff : sinTaylor u D - (realSin realHalfPi).seq n ≤ invSucc 3 := (ratAbs_le_iff.mp hap).2
    have hstep := _root_.AxiomaticCircuits.hyst_add_le_add hsin_u (_root_.AxiomaticCircuits.hyst_neg_le_neg hdiff)
    have hrew : sinTaylor u D + -(sinTaylor u D - (realSin realHalfPi).seq n) = (realSin realHalfPi).seq n := by
      rw [neg_sub, add_comm (sinTaylor u D), sub_add_cancel]
    have hval : (1 : FieldLeanRat) / 2 + -(invSucc 3) = invSucc 3 := by decide
    rw [hrew, hval] at hstep
    exact hstep

/-- Constructive `RealPos (realCos θ)` for any `θ : CauchyReal` with `∀ n, |θ.seq n| ≤ 1`. -/
def realCos_pos_of_unit_abs_seq (θ : CauchyReal)
    (h1 : ∀ n : Nat, ratAbs (θ.seq n) ≤ 1) : RealPos (realCos θ) where
  idx := 3
  start := ct_evalStart θ 3
  bound := fun n hn => by
    let D := natMax (ct_deg (realBound θ) 7) 1
    have hap : ratAbs ((realCos θ).seq n - cosTaylor (θ.seq n) D) ≤ invSucc 3 :=
      ct_realCos_approx θ 3 n D hn (le_natMax_left _ _)
    have hrem : ratAbs (cosTaylor (θ.seq n) D - 1) ≤
        (θ.seq n * θ.seq n) * inv (ratNatCast 2) := by
      have hsplit : 1 + (D - 1) = D := by
        rw [Nat.add_comm]
        exact _root_.AxiomaticCircuits.nat_sub_add_cancel (le_natMax_right _ _)
      rw [← hsplit]
      exact cosTaylor_quad_rem_le (h1 n) (D - 1)
    have hsq_le1 : θ.seq n * θ.seq n ≤ 1 := by
      have hsq : ratAbs (θ.seq n) * ratAbs (θ.seq n) = θ.seq n * θ.seq n := by
        rw [← ratAbs_mul, ratAbs_of_nonneg (_root_.AxiomaticCircuits.shared_546_ct_mul_self_nonneg _)]
      rw [← hsq]
      have hm := ct_mul_le_mul_rat (h1 n) (h1 n) (ratAbs_nonneg _) (le_of_lt OrderedField.zero_lt_one)
      rwa [mul_one] at hm
    have hhalf_nn : (0 : FieldLeanRat) ≤ inv (ratNatCast 2) :=
      le_of_lt (inv_pos (ratNatCast_pos 1))
    have hrem_half : ratAbs (1 - cosTaylor (θ.seq n) D) ≤ inv (ratNatCast 2) := by
      rw [ratAbs_sub_comm]
      have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hsq_le1 hhalf_nn
      rw [one_mul] at hm
      exact _root_.AxiomaticCircuits.hyst_le_trans hrem hm
    rw [ratAbs_sub_comm] at hap
    have htri := ratAbs_sub_le 1 (cosTaylor (θ.seq n) D) ((realCos θ).seq n)
    have htot := _root_.AxiomaticCircuits.hyst_le_trans htri
      (_root_.AxiomaticCircuits.hyst_add_le_add hrem_half hap)
    have hdiff : 1 - (realCos θ).seq n ≤ inv (ratNatCast 2) + invSucc 3 := (ratAbs_le_iff.mp htot).2
    have hstep := _root_.AxiomaticCircuits.OrderedField.add_le_add_left
      (_root_.AxiomaticCircuits.hyst_neg_le_neg hdiff) (1 : FieldLeanRat)
    have hrew : (1 : FieldLeanRat) + -(1 - (realCos θ).seq n) = (realCos θ).seq n := by
      rw [neg_sub, add_comm (1 : FieldLeanRat), sub_add_cancel]
    have hval : (1 : FieldLeanRat) + -(inv (ratNatCast 2) + invSucc 3) = invSucc 3 := by decide
    rw [hrew, hval] at hstep
    exact hstep

/-- Constructive `RealPos (4 * realCos θ - 1)` for any `θ` with `∀ n, |θ.seq n| ≤ 4/5` (covers `π/5`). -/
def realFourCos_sub_one_pos_of_four_fifths_seq (θ : CauchyReal)
    (h : ∀ n : Nat, ratAbs (θ.seq n) ≤ natFrac 4 5) :
    RealPos (realSub (realMul (realOfRat (ratNatCast 4)) (realCos θ)) realOne) where
  idx := 0
  start := ct_evalStart θ 9
  bound := fun n hn => by
    let D := natMax (ct_deg (realBound θ) 19) 1
    have hap : ratAbs ((realCos θ).seq n - cosTaylor (θ.seq n) D) ≤ invSucc 9 :=
      ct_realCos_approx θ 9 n D hn (le_natMax_left _ _)
    have h45_le1 : natFrac (F := FieldLeanRat) 4 5 ≤ 1 := by
      have hv1 : natFrac (F := FieldLeanRat) 4 5 = FieldLeanRat.mkRat 4 5 (Nat.succ_pos 4) := by decide
      have hv2 : (1 : FieldLeanRat) = FieldLeanRat.mkRat 1 1 (Nat.succ_pos 0) := by decide
      rw [hv1, hv2]
      exact Or.inl (Int.NonNeg.mk 0)
    have hq1 : ratAbs (θ.seq n) ≤ 1 := _root_.AxiomaticCircuits.hyst_le_trans (h n) h45_le1
    have hrem : ratAbs (cosTaylor (θ.seq n) D - 1) ≤
        (θ.seq n * θ.seq n) * inv (ratNatCast 2) := by
      have hsplit : 1 + (D - 1) = D := by
        rw [Nat.add_comm]
        exact _root_.AxiomaticCircuits.nat_sub_add_cancel (le_natMax_right _ _)
      rw [← hsplit]
      exact cosTaylor_quad_rem_le hq1 (D - 1)
    have h45_nn : (0 : FieldLeanRat) ≤ natFrac 4 5 :=
      _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_nonneg _) (h n)
    have hsq_le : θ.seq n * θ.seq n ≤ natFrac 4 5 * natFrac 4 5 := by
      have hsq : ratAbs (θ.seq n) * ratAbs (θ.seq n) = θ.seq n * θ.seq n := by
        rw [← ratAbs_mul, ratAbs_of_nonneg (_root_.AxiomaticCircuits.shared_546_ct_mul_self_nonneg _)]
      rw [← hsq]
      exact ct_mul_le_mul_rat (h n) (h n) (ratAbs_nonneg _) h45_nn
    have hhalf_nn : (0 : FieldLeanRat) ≤ inv (ratNatCast 2) :=
      le_of_lt (inv_pos (ratNatCast_pos 1))
    have hrem_bd : ratAbs (1 - cosTaylor (θ.seq n) D) ≤
        (natFrac 4 5 * natFrac 4 5) * inv (ratNatCast 2) := by
      rw [ratAbs_sub_comm]
      exact _root_.AxiomaticCircuits.hyst_le_trans hrem
        (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hsq_le hhalf_nn)
    rw [ratAbs_sub_comm] at hap
    have htri := ratAbs_sub_le 1 (cosTaylor (θ.seq n) D) ((realCos θ).seq n)
    have htot := _root_.AxiomaticCircuits.hyst_le_trans htri
      (_root_.AxiomaticCircuits.hyst_add_le_add hrem_bd hap)
    have hdiff : 1 - (realCos θ).seq n ≤
        (natFrac 4 5 * natFrac 4 5) * inv (ratNatCast 2) + invSucc 9 := (ratAbs_le_iff.mp htot).2
    have hstep := _root_.AxiomaticCircuits.OrderedField.add_le_add_left
      (_root_.AxiomaticCircuits.hyst_neg_le_neg hdiff) (1 : FieldLeanRat)
    have hrew : (1 : FieldLeanRat) + -(1 - (realCos θ).seq n) = (realCos θ).seq n := by
      rw [neg_sub, add_comm (1 : FieldLeanRat), sub_add_cancel]
    have hval : (1 : FieldLeanRat) + -((natFrac 4 5 * natFrac 4 5) * inv (ratNatCast 2) + invSucc 9) =
        FieldLeanRat.mkRat 29 50 (Nat.succ_pos 49) := by decide
    rw [hrew, hval] at hstep
    have h4_nn : (0 : FieldLeanRat) ≤ ratNatCast 4 := ratNatCast_nonneg 4
    have hm4 := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hstep h4_nn
    have hs1 := _root_.AxiomaticCircuits.ord_add_le_add_right hm4 (-(1 : FieldLeanRat))
    have hlb : invSucc 0 ≤ ratNatCast 4 * FieldLeanRat.mkRat 29 50 (Nat.succ_pos 49) + -1 := by
      have hv1 : invSucc 0 = FieldLeanRat.mkRat 1 1 (Nat.succ_pos 0) := by decide
      have hv2 : ratNatCast 4 * FieldLeanRat.mkRat 29 50 (Nat.succ_pos 49) + -1 =
          FieldLeanRat.mkRat 33 25 (Nat.succ_pos 24) := by decide
      rw [hv1, hv2]
      exact Or.inl (Int.NonNeg.mk 7)
    exact _root_.AxiomaticCircuits.hyst_le_trans hlb hs1

/-- Constructive `RealPos (realSin θ + 1)` for any `θ` with `∀ n, 0 ≤ θ.seq n ∧ θ.seq n ≤ 1`. -/
def realSin_add_one_pos_of_unit_nonneg_seq (θ : CauchyReal)
    (h0 : ∀ n : Nat, (0 : FieldLeanRat) ≤ θ.seq n)
    (h1 : ∀ n : Nat, θ.seq n ≤ 1) :
    RealPos (realAdd (realSin θ) realOne) where
  idx := 1
  start := ct_evalStart θ 3
  bound := fun n hn => by
    let D := natMax (ct_deg (realBound θ) 7) 1
    have hap : ratAbs ((realSin θ).seq n - sinTaylor (θ.seq n) D) ≤ invSucc 3 :=
      ct_realSin_approx θ 3 n D hn (le_natMax_left _ _)
    have hq_abs : ratAbs (θ.seq n) ≤ 1 := by
      rw [ratAbs_of_nonneg (h0 n)]
      exact h1 n
    have hrem : ratAbs (sinTaylor (θ.seq n) D - θ.seq n) ≤
        (θ.seq n * θ.seq n) * inv (ratNatCast 2) := by
      have hsplit : 1 + (D - 1) = D := by
        rw [Nat.add_comm]
        exact _root_.AxiomaticCircuits.nat_sub_add_cancel (le_natMax_right _ _)
      rw [← hsplit]
      exact sinTaylor_quad_rem_le hq_abs (D - 1)
    have hsq_le_q : (θ.seq n * θ.seq n) * inv (ratNatCast 2) ≤ θ.seq n := by
      have hm1 : θ.seq n * θ.seq n ≤ θ.seq n := by
        have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left (h1 n) (h0 n)
        rwa [mul_one] at hm
      have hhalf_le1 : inv (ratNatCast 2) ≤ 1 := by
        have hv1 : inv (ratNatCast 2) = FieldLeanRat.mkRat 1 2 (Nat.succ_pos 1) := by decide
        have hv2 : (1 : FieldLeanRat) = FieldLeanRat.mkRat 1 1 (Nat.succ_pos 0) := by decide
        rw [hv1, hv2]
        exact Or.inl (Int.NonNeg.mk 0)
      have hm2 := ct_mul_le_mul_rat hm1 hhalf_le1
        (le_of_lt (inv_pos (ratNatCast_pos 1))) (h0 n)
      rwa [mul_one] at hm2
    rw [ratAbs_sub_comm] at hrem
    have hsin_nn : (0 : FieldLeanRat) ≤ sinTaylor (θ.seq n) D := by
      have hd : θ.seq n - sinTaylor (θ.seq n) D ≤ θ.seq n :=
        _root_.AxiomaticCircuits.hyst_le_trans (ratAbs_le_iff.mp hrem).2 hsq_le_q
      have hs := _root_.AxiomaticCircuits.OrderedField.add_le_add_left
        (_root_.AxiomaticCircuits.hyst_neg_le_neg hd) (θ.seq n)
      have hrew : θ.seq n + -(θ.seq n - sinTaylor (θ.seq n) D) = sinTaylor (θ.seq n) D := by
        rw [neg_sub, add_comm (θ.seq n), sub_add_cancel]
      rwa [add_neg_cancel, hrew] at hs
    rw [ratAbs_sub_comm] at hap
    have hd2 : sinTaylor (θ.seq n) D - (realSin θ).seq n ≤ invSucc 3 := (ratAbs_le_iff.mp hap).2
    have hge : -(invSucc 3) ≤ (realSin θ).seq n := by
      have hs := _root_.AxiomaticCircuits.hyst_add_le_add hsin_nn
        (_root_.AxiomaticCircuits.hyst_neg_le_neg hd2)
      have hrew : sinTaylor (θ.seq n) D + -(sinTaylor (θ.seq n) D - (realSin θ).seq n) =
          (realSin θ).seq n := by
        rw [neg_sub, add_comm (sinTaylor (θ.seq n) D), sub_add_cancel]
      rwa [zero_add, hrew] at hs
    have hs1 := _root_.AxiomaticCircuits.ord_add_le_add_right hge (1 : FieldLeanRat)
    have hlb : invSucc 1 ≤ -(invSucc 3) + 1 := by
      have hv1 : invSucc 1 = FieldLeanRat.mkRat 1 2 (Nat.succ_pos 1) := by decide
      have hv2 : -(invSucc 3) + 1 = FieldLeanRat.mkRat 3 4 (Nat.succ_pos 3) := by decide
      rw [hv1, hv2]
      exact Or.inl (Int.NonNeg.mk 1)
    exact _root_.AxiomaticCircuits.hyst_le_trans hlb hs1

/-- Constructive left cancellation of a strictly positive `CauchyReal` factor:
    `RealPos a → realMul a b ≈ᵣ realZero → b ≈ᵣ realZero`. -/
theorem realMul_pos_cancel_left {a b : CauchyReal} (ha : RealPos a)
    (hab : realMul a b ≈ᵣ realZero) : b ≈ᵣ realZero := by
  let ia := realInvPos a ha
  have h1 : b ≈ᵣ realMul (realMul ia a) b :=
    realEquiv_trans (realEquiv_symm (realOne_mul b))
      (realMul_congr
        (realEquiv_symm (realEquiv_trans (realMul_comm ia a) (realMul_invPos_cancel a ha)))
        (realEquiv_refl b))
  have h2 : realMul ia (realMul a b) ≈ᵣ realZero :=
    realEquiv_trans (realMul_congr (realEquiv_refl ia) hab)
      (fun k => ⟨0, fun n _ => by
        change ratAbs (ia.seq n * 0 - 0) ≤ invSucc k
        rw [mul_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  exact realEquiv_trans h1 (realEquiv_trans (realMul_assoc ia a b) h2)

/-- Constructive zero-square radical law on `CauchyReal`:
    `realMul u u ≈ᵣ realZero → u ≈ᵣ realZero` (`0` axioms). -/
theorem realSq_eq_zero_imp {u : CauchyReal} (h : realMul u u ≈ᵣ realZero) : u ≈ᵣ realZero := by
  intro k
  let j := (k + 1) * (k + 1) - 1
  obtain ⟨N, hN⟩ := h j
  refine ⟨N, fun n hn => ?_⟩
  have hsq : ratAbs (u.seq n * u.seq n - 0) ≤ invSucc j := hN n hn
  rw [sub_zero, ← invSucc_mul_invSucc k k, ratAbs_mul] at hsq
  change ratAbs (u.seq n - 0) ≤ invSucc k
  rw [sub_zero]
  cases OrderedField.lt_trichotomy (ratAbs (u.seq n)) (invSucc k) with
  | inl hlt => exact le_of_lt hlt
  | inr hor =>
    cases hor with
    | inl heq => rw [heq]; exact le_refl _
    | inr hgt =>
      have h1 : invSucc k * invSucc k < ratAbs (u.seq n) * invSucc k :=
        _root_.AxiomaticCircuits.mul_lt_mul_of_pos_right hgt (invSucc_pos k)
      have h2 : ratAbs (u.seq n) * invSucc k < ratAbs (u.seq n) * ratAbs (u.seq n) :=
        _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hgt
          (OrderedField.lt_trans (invSucc_pos k) hgt)
      exact False.elim (OrderedField.lt_irrefl _
        (_root_.AxiomaticCircuits.ord_lt_of_lt_of_le (OrderedField.lt_trans h1 h2) hsq))

/-- **`sin(π/2) ≈ᵣ 1`** proved bottom-up from `real_pythagoras`, `realCos_halfPi_zero`,
    and `realSin_halfPi_pos`. -/
theorem realSin_halfPi_one : realSin realHalfPi ≈ᵣ realOne := by
  let s := realSin realHalfPi
  let c := realCos realHalfPi
  have hc2 : realMul c c ≈ᵣ realZero :=
    realEquiv_trans (realMul_congr realCos_halfPi_zero realCos_halfPi_zero)
      (fun k => ⟨0, fun _ _ => by
        change ratAbs ((0 : FieldLeanRat) * 0 - 0) ≤ invSucc k
        rw [mul_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  have hs2 : realMul s s ≈ᵣ realOne :=
    realEquiv_trans (realEquiv_symm (realAdd_zero (realMul s s)))
      (realEquiv_trans (realAdd_congr (realEquiv_refl _) (realEquiv_symm hc2))
        (real_pythagoras realHalfPi))
  have hfac : realMul (realAdd s realOne) (realSub s realOne) ≈ᵣ realSub (realMul s s) realOne :=
    fun k => ⟨0, fun n _ => by
      change ratAbs (((s.seq n + 1) * (s.seq n + -1)) - (s.seq n * s.seq n + -1)) ≤ invSucc k
      have hid : (s.seq n + 1) * (s.seq n + -1) = s.seq n * s.seq n + -1 := by
        rw [add_mul, one_mul, mul_add (s.seq n), mul_neg, mul_one,
            add_assoc (s.seq n * s.seq n), add_comm (-(s.seq n)) (s.seq n + -1),
            add_assoc (s.seq n) (-1) (-(s.seq n)), add_comm (-1 : FieldLeanRat) (-(s.seq n)),
            ← add_assoc (s.seq n) (-(s.seq n)) (-1), add_neg_cancel, zero_add]
      rw [hid, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hprod0 : realMul (realAdd s realOne) (realSub s realOne) ≈ᵣ realZero :=
    realEquiv_trans hfac
      (realEquiv_trans (realSub_congr hs2 (realEquiv_refl realOne))
        (realAdd_neg_cancel realOne))
  have hpos : RealPos (realAdd s realOne) :=
    ⟨realSin_halfPi_pos.idx, realSin_halfPi_pos.start, fun n hn => by
      show invSucc realSin_halfPi_pos.idx ≤ s.seq n + 1
      have h1 := realSin_halfPi_pos.bound n hn
      have h01 : (0 : FieldLeanRat) ≤ 1 := le_of_lt OrderedField.zero_lt_one
      have h2 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left h01 (s.seq n)
      rw [add_zero] at h2
      exact _root_.AxiomaticCircuits.hyst_le_trans h1 h2⟩
  have hsub0 : realSub s realOne ≈ᵣ realZero := realMul_pos_cancel_left hpos hprod0
  exact realEquiv_trans
    (fun k => ⟨0, fun n _ => by
      change ratAbs (s.seq n - ((s.seq n + -1) + 1)) ≤ invSucc k
      rw [add_assoc, neg_add_cancel, add_zero, sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩)
    (realEquiv_trans (realAdd_congr hsub0 (realEquiv_refl realOne)) (realZero_add realOne))


/-! ### Shared Canonical Lemmas (Zero-Duplication Kernel Promotion) -/
section SharedKernelDedup

theorem realMul_neg_right (x y : CauchyReal) :
    realMul x (realNeg y) ≈ᵣ realNeg (realMul x y) :=
  fun k => ⟨0, fun n _ => by
    change ratAbs (x.seq n * (-y.seq n) - -(x.seq n * y.seq n)) ≤ invSucc k
    rw [mul_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realNeg_add (x y : CauchyReal) :
    realNeg (realAdd x y) ≈ᵣ realAdd (realNeg x) (realNeg y) :=
  fun k => ⟨0, fun n _ => by
    change ratAbs ((-(x.seq n + y.seq n)) - ((-(x.seq n)) + (-(y.seq n)))) ≤ invSucc k
    rw [neg_add, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realNeg_zero : realNeg realZero ≈ᵣ realZero :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs (-(0 : FieldLeanRat) - 0) ≤ invSucc k
    rw [neg_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem shared_641_ce_realMul_rearr4 (a b c d : CauchyReal) :
    realMul (realMul a b) (realMul c d) ≈ᵣ realMul (realMul a c) (realMul b d) := by
  have h1 := realMul_assoc a b (realMul c d)
  have h2 := realEquiv_symm (realMul_assoc b c d)
  have h3 := realMul_comm b c
  have h4 := realMul_assoc c b d
  have h5 := realEquiv_symm (realMul_assoc a c (realMul b d))
  exact realEquiv_trans h1
    (realEquiv_trans (realMul_congr (realEquiv_refl a)
      (realEquiv_trans h2 (realEquiv_trans (realMul_congr h3 (realEquiv_refl d)) h4))) h5)

theorem realMul_neg_left (x y : CauchyReal) :
    realMul (realNeg x) y ≈ᵣ realNeg (realMul x y) :=
  fun k => ⟨0, fun n _ => by
    change ratAbs ((-x.seq n) * y.seq n - -(x.seq n * y.seq n)) ≤ invSucc k
    rw [neg_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

end SharedKernelDedup

end AxiomaticCircuits

/-! ## Zero-Axiom Verification Audits -/

