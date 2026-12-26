import FieldLean.Analysis.RationalModel

set_option autoImplicit false

namespace AxiomaticCircuits

/-!
================================================================================
Wave 2 — Slice 02: Bottom-Up Bishop–Bridges Constructive Real Numbers
(`Init`-only Lean 4.15.0, 100% zero-axiom: no `propext`, no `Quot.sound`,
no `Classical.choice`, no `funext`, no `sorryAx`).

Equality on `CauchyReal` is an explicit Setoid equivalence relation `RealEquiv`.
Positivity/apartness witnesses (`RealPos`, `RealApartZero`) live in `Type` so
reciprocal extraction in `realInv` is fully computable without `Classical.choice`.
================================================================================
-/

/-! ## Section 1: Zero-Axiom `Nat` / `Int` / `FieldLeanRat` Magnitude & Modulus Helpers -/

private theorem cr_nat_lt_of_not_le {a b : Nat} (h : ¬ a ≤ b) : b < a :=
  match Nat.lt_or_ge b a with
  | Or.inl hlt => hlt
  | Or.inr hle => False.elim (h hle)

def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases Nat.decLe a b with
  | isTrue h => exact h
  | isFalse _ => exact Nat.le_refl a

theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl b
  | isFalse h => exact Nat.le_of_lt (cr_nat_lt_of_not_le h)

def natMax3 (a b c : Nat) : Nat := natMax (natMax a b) c

theorem le_natMax3_1 (a b c : Nat) : a ≤ natMax3 a b c :=
  Nat.le_trans (le_natMax_left a b) (le_natMax_left (natMax a b) c)

theorem le_natMax3_2 (a b c : Nat) : b ≤ natMax3 a b c :=
  Nat.le_trans (le_natMax_right a b) (le_natMax_left (natMax a b) c)

theorem le_natMax3_3 (a b c : Nat) : c ≤ natMax3 a b c :=
  le_natMax_right (natMax a b) c

def natMax4 (a b c d : Nat) : Nat := natMax (natMax a b) (natMax c d)

theorem le_natMax4_1 (a b c d : Nat) : a ≤ natMax4 a b c d :=
  Nat.le_trans (le_natMax_left a b) (le_natMax_left (natMax a b) (natMax c d))

theorem le_natMax4_2 (a b c d : Nat) : b ≤ natMax4 a b c d :=
  Nat.le_trans (le_natMax_right a b) (le_natMax_left (natMax a b) (natMax c d))

theorem le_natMax4_3 (a b c d : Nat) : c ≤ natMax4 a b c d :=
  Nat.le_trans (le_natMax_left c d) (le_natMax_right (natMax a b) (natMax c d))

theorem le_natMax4_4 (a b c d : Nat) : d ≤ natMax4 a b c d :=
  Nat.le_trans (le_natMax_right c d) (le_natMax_right (natMax a b) (natMax c d))

private theorem cr_nat_le_two_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      change 2 ^ n * 2 = 2 ^ n + 2 ^ n
      rw [Nat.mul_succ, Nat.mul_one]
    have h1 : 1 ≤ 2 ^ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) ih
    rw [hpow]
    exact Nat.add_le_add ih h1



/-! ### Zero-Axiom `Decidable` Instances for `FieldLeanRat` Ordering -/

private def crIntDecLe (x y : Int) : Decidable (x ≤ y) :=
  match h : y - x with
  | Int.ofNat n => isTrue (by
      show Int.NonNeg (y - x)
      rw [h]
      exact Int.NonNeg.mk n)
  | Int.negSucc _ => isFalse (by
      intro hnn
      change Int.NonNeg (y - x) at hnn
      rw [h] at hnn
      exact nomatch hnn)

private def crIntDecLt (x y : Int) : Decidable (x < y) :=
  crIntDecLe (x + 1) y

def instDecidableLtFieldLeanRat (a b : FieldLeanRat) : Decidable (a < b) :=
  crIntDecLt (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)

def instDecidableLeFieldLeanRat (a b : FieldLeanRat) : Decidable (a ≤ b) :=
  match instDecidableLtFieldLeanRat a b with
  | isTrue h => isTrue (Or.inl h)
  | isFalse hlt =>
    match instDecidableEqFieldLeanRat a b with
    | isTrue heq => isTrue (Or.inr heq)
    | isFalse hne =>
      isFalse (fun hle =>
        match hle with
        | Or.inl h => hlt h
        | Or.inr h => hne h)


theorem shared_110_cr_nat_eq_one_of_dvd_one {d : Nat} (h : d ∣ 1) : d = 1 := by
  let ⟨k, hk⟩ := h
  cases d with
  | zero => rw [Nat.zero_mul] at hk; exact nomatch hk
  | succ d =>
    cases d with
    | zero => rfl
    | succ d =>
      cases k with
      | zero => rw [Nat.mul_zero] at hk; exact nomatch hk
      | succ k =>
        rw [Nat.mul_succ] at hk
        exact nomatch Nat.succ.inj hk




private theorem cr_nat_lt_of_sub_eq_succ {u v k : Nat} (h : u - v = k + 1) : v < u := by
  induction u generalizing v with
  | zero => rw [Nat.zero_sub] at h; exact nomatch h
  | succ u ih =>
    cases v with
    | zero => exact Nat.succ_pos u
    | succ v =>
      rw [Nat.succ_sub_succ] at h
      exact Nat.succ_lt_succ (ih h)

private theorem cr_int_ofNat_sub_ofNat (b a : Nat) :
    (Int.ofNat b : Int) - Int.ofNat a = Int.subNatNat b a := by
  cases a with
  | zero =>
    show Int.ofNat b + Int.ofNat 0 = Int.subNatNat b 0
    unfold Int.subNatNat
    rw [Nat.zero_sub, Nat.sub_zero]
    exact congrArg Int.ofNat (Nat.add_zero b)
  | succ a =>
    rfl

private theorem cr_int_ofNat_le_of_nat_le {a b : Nat} (h : a ≤ b) :
    (Int.ofNat a : Int) ≤ Int.ofNat b := by
  show Int.NonNeg (Int.ofNat b - Int.ofNat a)
  rw [cr_int_ofNat_sub_ofNat]
  unfold Int.subNatNat
  rw [_root_.AxiomaticCircuits.shared_165_fl_nat_sub_eq_zero_of_le h]
  exact Int.NonNeg.mk (b - a)

private theorem cr_nat_le_of_sub_eq_ofNat {a b n : Nat}
    (h : (Int.ofNat b : Int) - Int.ofNat a = Int.ofNat n) : a ≤ b := by
  rw [cr_int_ofNat_sub_ofNat] at h
  unfold Int.subNatNat at h
  cases hsub : a - b with
  | zero => exact _root_.FieldLean.Core.shared_921_cr_nat_le_of_sub_eq_zero hsub
  | succ m => rw [hsub] at h; exact nomatch h

private theorem cr_int_ofNat_le_iff (a b : Nat) :
    (Int.ofNat a : Int) ≤ Int.ofNat b ↔ a ≤ b :=
  Iff.intro
    (fun h => by
      cases hsub : (Int.ofNat b : Int) - Int.ofNat a with
      | ofNat n => exact cr_nat_le_of_sub_eq_ofNat hsub
      | negSucc _ =>
        change Int.NonNeg ((Int.ofNat b : Int) - Int.ofNat a) at h
        rw [hsub] at h
        exact nomatch h)
    cr_int_ofNat_le_of_nat_le

private theorem cr_int_le_of_not_lt {x y : Int} (h : ¬ y < x) : x ≤ y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      cases hsub : a - b with
      | zero => exact cr_int_ofNat_le_of_nat_le (_root_.FieldLean.Core.shared_921_cr_nat_le_of_sub_eq_zero hsub)
      | succ m =>
        have hlt : Int.ofNat b < Int.ofNat a := by
          show Int.NonNeg (Int.ofNat a - Int.ofNat (b + 1))
          rw [cr_int_ofNat_sub_ofNat]
          unfold Int.subNatNat
          rw [_root_.AxiomaticCircuits.shared_165_fl_nat_sub_eq_zero_of_le (cr_nat_lt_of_sub_eq_succ hsub)]
          exact Int.NonNeg.mk (a - (b + 1))
        exact False.elim (h hlt)
    | negSucc b =>
      have hlt : Int.negSucc b < Int.ofNat a := by
        show Int.NonNeg (Int.ofNat a - (Int.negSucc b + 1))
        cases b with
        | zero =>
          show Int.NonNeg (Int.ofNat a + Int.ofNat 0)
          have : Int.ofNat a + Int.ofNat 0 = Int.ofNat a := congrArg Int.ofNat (Nat.add_zero a)
          rw [this]
          exact Int.NonNeg.mk a
        | succ b =>
          show Int.NonNeg (Int.ofNat (a + (b + 1)))
          exact Int.NonNeg.mk (a + (b + 1))
      exact False.elim (h hlt)
  | negSucc a =>
    cases y with
    | ofNat b =>
      show Int.NonNeg (Int.ofNat (b + a + 1))
      exact Int.NonNeg.mk (b + a + 1)
    | negSucc b =>
      cases hsub : b - a with
      | zero =>
        show Int.NonNeg (Int.subNatNat (a + 1) (b + 1))
        unfold Int.subNatNat
        rw [Nat.succ_sub_succ, hsub]
        exact Int.NonNeg.mk ((a + 1) - (b + 1))
      | succ m =>
        have hlt : Int.negSucc b < Int.negSucc a := by
          cases b with
          | zero =>
            rw [Nat.zero_sub] at hsub
            exact nomatch hsub
          | succ b' =>
            show Int.NonNeg (Int.subNatNat (b' + 1) (a + 1))
            unfold Int.subNatNat
            rw [Nat.succ_sub_succ]
            have hle : a ≤ b' := Nat.le_of_lt_succ (cr_nat_lt_of_sub_eq_succ hsub)
            rw [_root_.AxiomaticCircuits.shared_165_fl_nat_sub_eq_zero_of_le hle, Nat.succ_sub_succ]
            exact Int.NonNeg.mk (b' - a)
        exact False.elim (h hlt)

private theorem cr_int_mul_one (x : Int) : x * Int.ofNat 1 = x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negSucc (Nat.mul_one n)

/-! ### Ordered-Field Auxiliary Lemmas (Generic over `[OrderedField F]`) -/

private theorem cr_le_trans {F : Type} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt1 =>
    cases (le_iff_lt_or_eq b c).mp hbc with
    | inl hlt2 => exact le_of_lt (OrderedField.lt_trans hlt1 hlt2)
    | inr heq2 => rw [← heq2]; exact le_of_lt hlt1
  | inr heq1 =>
    rw [heq1]; exact hbc


instance : Trans (α := FieldLeanRat) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨cr_le_trans⟩
instance : Trans (α := FieldLeanRat) (· ≤ ·) (· = ·) (· ≤ ·) := ⟨fun h he => he ▸ h⟩
instance : Trans (α := FieldLeanRat) (· = ·) (· ≤ ·) (· ≤ ·) := ⟨fun he h => he.symm ▸ h⟩

private theorem cr_inv_one {F : Type} [OrderedField F] : inv (1 : F) = 1 := by
  have h := mul_inv_cancel (ne_of_gt (OrderedField.zero_lt_one (F := F)))
  change (1 : F) * inv 1 = 1 at h
  rw [one_mul] at h
  exact h

private theorem cr_two_eq_one_add_one {F : Type} [OrderedField F] : (2 : F) = 1 + 1 := rfl

private theorem cr_le_antisymm {F : Type} [OrderedField F] {a b : F}
    (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt1 =>
    cases (le_iff_lt_or_eq b a).mp hba with
    | inl hlt2 => exact False.elim (OrderedField.lt_irrefl a (OrderedField.lt_trans hlt1 hlt2))
    | inr heq2 => exact heq2.symm
  | inr heq1 => exact heq1

private theorem cr_lt_of_lt_of_le {F : Type} [OrderedField F] {a b c : F}
    (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq => rw [← heq]; exact hab

private theorem cr_lt_of_le_of_lt {F : Type} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq => rw [heq]; exact hbc

private theorem cr_not_lt_of_le {F : Type} [OrderedField F] {a b : F}
    (hab : a ≤ b) : ¬ b < a := by
  intro hba
  exact OrderedField.lt_irrefl a (cr_lt_of_le_of_lt hab hba)

private theorem cr_le_of_not_lt {F : Type} [OrderedField F] {a b : F}
    (h : ¬ b < a) : a ≤ b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt => exact le_of_lt hlt
  | inr hor =>
    cases hor with
    | inl heq => rw [heq]; exact le_refl b
    | inr hgt => exact False.elim (h hgt)

private theorem cr_add_le_add_left {F : Type} [OrderedField F] {a b : F}
    (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (OrderedField.add_lt_add_left hlt c)
  | inr heq => rw [heq]; exact le_refl _

private theorem cr_add_le_add {F : Type} [OrderedField F] {a b c d : F}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have step1 : a + c ≤ a + d := cr_add_le_add_left h2 a
  have step2 : a + d ≤ b + d := by
    rw [add_comm a d, add_comm b d]
    exact cr_add_le_add_left h1 d
  exact cr_le_trans step1 step2

private theorem cr_neg_le_neg {F : Type} [OrderedField F] {a b : F}
    (h : a ≤ b) : -b ≤ -a := by
  have h1 := cr_add_le_add_left h (-a + -b)
  have hl : (-a + -b) + a = -b := by
    calc (-a + -b) + a
      _ = (-b + -a) + a := by rw [add_comm (-a) (-b)]
      _ = -b + (-a + a) := add_assoc (-b) (-a) a
      _ = -b + 0 := by rw [neg_add_cancel]
      _ = -b := add_zero (-b)
  have hr : (-a + -b) + b = -a := by
    calc (-a + -b) + b
      _ = -a + (-b + b) := add_assoc (-a) (-b) b
      _ = -a + 0 := by rw [neg_add_cancel]
      _ = -a := add_zero (-a)
  rw [hl, hr] at h1
  exact h1

private theorem cr_neg_lt_neg {F : Type} [OrderedField F] {a b : F}
    (h : a < b) : -b < -a := by
  have h1 := OrderedField.add_lt_add_left h (-a + -b)
  have hl : (-a + -b) + a = -b := by
    calc (-a + -b) + a
      _ = (-b + -a) + a := by rw [add_comm (-a) (-b)]
      _ = -b + (-a + a) := add_assoc (-b) (-a) a
      _ = -b + 0 := by rw [neg_add_cancel]
      _ = -b := add_zero (-b)
  have hr : (-a + -b) + b = -a := by
    calc (-a + -b) + b
      _ = -a + (-b + b) := add_assoc (-a) (-b) b
      _ = -a + 0 := by rw [neg_add_cancel]
      _ = -a := add_zero (-a)
  rw [hl, hr] at h1
  exact h1

private theorem cr_le_of_sub_nonneg {F : Type} [OrderedField F] {a b : F}
    (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := cr_add_le_add_left h a
  rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1
  exact h1

private theorem cr_sub_nonneg_of_le {F : Type} [OrderedField F] {a b : F}
    (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := cr_add_le_add_left h (-a)
  rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
  exact h1

private theorem cr_mul_lt_mul_of_pos_left {F : Type} [OrderedField F] {a b c : F}
    (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hsub : 0 < b - a := by
    have h1 := OrderedField.add_lt_add_left h (-a)
    rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
    exact h1
  have hpos : 0 < c * (b - a) := OrderedField.mul_pos hc hsub
  rw [mul_sub] at hpos
  have h1 := OrderedField.add_lt_add_left hpos (c * a)
  rw [add_zero, add_comm (c * a) (c * b - c * a), sub_add_cancel] at h1
  exact h1

private theorem cr_mul_le_mul_of_nonneg_left {F : Type} [OrderedField F] {a b c : F}
    (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hsub : 0 ≤ b - a := cr_sub_nonneg_of_le h
  have hnn : 0 ≤ c * (b - a) := mul_nonneg hc hsub
  rw [mul_sub] at hnn
  exact cr_le_of_sub_nonneg hnn

private theorem cr_mul_le_mul_of_nonneg_right {F : Type} [OrderedField F] {a b c : F}
    (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact cr_mul_le_mul_of_nonneg_left h hc

private theorem cr_mul_le_mul {F : Type} [OrderedField F] {a b c d : F}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) : a * c ≤ b * d :=
  cr_le_trans (cr_mul_le_mul_of_nonneg_left hcd ha)
              (cr_mul_le_mul_of_nonneg_right hab hd)

private theorem cr_inv_inv {F : Type} [OrderedField F] {a : F} (ha : a ≠ 0) :
    inv (inv a) = a := by
  have hia : inv a ≠ 0 := by
    intro h0
    have h1 : a * inv a = 1 := mul_inv_cancel ha
    rw [h0, mul_zero] at h1
    exact ne_of_gt (OrderedField.zero_lt_one (F := F)) h1.symm
  calc inv (inv a)
    _ = inv (inv a) * 1 := (mul_one _).symm
    _ = inv (inv a) * (inv a * a) := by rw [inv_mul_cancel ha]
    _ = (inv (inv a) * inv a) * a := (mul_assoc _ _ _).symm
    _ = 1 * a := by rw [inv_mul_cancel hia]
    _ = a := one_mul _

private theorem cr_inv_le_inv {F : Type} [OrderedField F] {a b : F}
    (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := cr_lt_of_lt_of_le ha hab
  have hia : 0 < inv a := inv_pos ha
  have hib : 0 < inv b := inv_pos hb
  have h1 : a * (inv a * inv b) ≤ b * (inv a * inv b) :=
    cr_mul_le_mul_of_nonneg_right hab (le_of_lt (OrderedField.mul_pos hia hib))
  have hl : a * (inv a * inv b) = inv b := by
    rw [← mul_assoc, mul_inv_cancel (ne_of_gt ha), one_mul]
  have hr : b * (inv a * inv b) = inv a := by
    rw [mul_comm (inv a) (inv b), ← mul_assoc, mul_inv_cancel (ne_of_gt hb), one_mul]
  rw [hl, hr] at h1
  exact h1

private theorem cr_inv_mul_inv {F : Type} [OrderedField F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := by
    intro h0
    have h1 : inv a * (a * b) = inv a * 0 := congrArg (fun z => inv a * z) h0
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact hb h1
  calc inv (a * b)
    _ = inv (a * b) * 1 := (mul_one _).symm
    _ = inv (a * b) * ((a * b) * (inv a * inv b)) := by
          congr 1
          rw [mul_mul_mul_comm, mul_inv_cancel ha, mul_inv_cancel hb, mul_one]
    _ = (inv (a * b) * (a * b)) * (inv a * inv b) := (mul_assoc _ _ _).symm
    _ = 1 * (inv a * inv b) := by rw [inv_mul_cancel hab]
    _ = inv a * inv b := one_mul _

private theorem cr_inv_neg {F : Type} [OrderedField F] {a : F} (ha : a ≠ 0) :
    inv (-a) = -inv a := by
  have hna : -a ≠ 0 := fun h0 => ha (eq_zero_of_neg_eq_zero h0)
  calc inv (-a)
    _ = inv (-a) * 1 := (mul_one _).symm
    _ = inv (-a) * ((-a) * (-inv a)) := by
          congr 1
          rw [neg_mul_neg, mul_inv_cancel ha]
    _ = (inv (-a) * (-a)) * (-inv a) := (mul_assoc _ _ _).symm
    _ = 1 * (-inv a) := by rw [inv_mul_cancel hna]
    _ = -inv a := one_mul _

/-! ### `ratAbs`, `ratMax`, `ratNatCast`, `invSucc` -/

def ratAbs (q : FieldLeanRat) : FieldLeanRat :=
  match instDecidableLtFieldLeanRat q 0 with
  | isTrue _ => -q
  | isFalse _ => q

def ratMax (a b : FieldLeanRat) : FieldLeanRat :=
  match instDecidableLeFieldLeanRat a b with
  | isTrue _ => b
  | isFalse _ => a

def ratNatCast : Nat → FieldLeanRat
  | 0 => 0
  | n + 1 => ratNatCast n + 1

def invSucc (n : Nat) : FieldLeanRat :=
  1 / ratNatCast (n + 1)

theorem ratAbs_of_neg {q : FieldLeanRat} (hq : q < 0) : ratAbs q = -q := by
  unfold ratAbs
  cases instDecidableLtFieldLeanRat q 0 with
  | isTrue _ => rfl
  | isFalse h => exact False.elim (h hq)

theorem ratAbs_of_nonneg {q : FieldLeanRat} (hq : 0 ≤ q) : ratAbs q = q := by
  unfold ratAbs
  cases instDecidableLtFieldLeanRat q 0 with
  | isTrue h => exact False.elim (cr_not_lt_of_le hq h)
  | isFalse _ => rfl

theorem ratAbs_nonneg (q : FieldLeanRat) : 0 ≤ ratAbs q := by
  unfold ratAbs
  cases instDecidableLtFieldLeanRat q 0 with
  | isTrue h => exact le_of_lt (neg_pos_of_neg h)
  | isFalse h => exact cr_le_of_not_lt h

theorem ratAbs_neg (q : FieldLeanRat) : ratAbs (-q) = ratAbs q := by
  cases OrderedField.lt_trichotomy q 0 with
  | inl hlt =>
    rw [ratAbs_of_neg hlt, ratAbs_of_nonneg (le_of_lt (neg_pos_of_neg hlt))]
  | inr hor =>
    cases hor with
    | inl heq => rw [heq, neg_zero]
    | inr hgt =>
      have hneg : -q < 0 := by
        have h := cr_neg_lt_neg hgt
        rw [neg_zero] at h
        exact h
      rw [ratAbs_of_neg hneg, neg_neg, ratAbs_of_nonneg (le_of_lt hgt)]

theorem ratAbs_zero : ratAbs 0 = 0 :=
  ratAbs_of_nonneg (le_refl 0)

theorem ratAbs_eq_zero_iff {q : FieldLeanRat} : ratAbs q = 0 ↔ q = 0 := by
  constructor
  · intro h
    unfold ratAbs at h
    cases hd : instDecidableLtFieldLeanRat q 0 with
    | isTrue _ => rw [hd] at h; exact eq_zero_of_neg_eq_zero h
    | isFalse _ => rw [hd] at h; exact h
  · intro h; rw [h]; exact ratAbs_zero

theorem le_ratAbs_self (q : FieldLeanRat) : q ≤ ratAbs q := by
  unfold ratAbs
  cases instDecidableLtFieldLeanRat q 0 with
  | isTrue h => exact cr_le_trans (le_of_lt h) (le_of_lt (neg_pos_of_neg h))
  | isFalse _ => exact le_refl q

theorem neg_ratAbs_le (q : FieldLeanRat) : -ratAbs q ≤ q := by
  have h := le_ratAbs_self (-q)
  rw [ratAbs_neg] at h
  have h2 := cr_neg_le_neg h
  rw [neg_neg] at h2
  exact h2

theorem ratAbs_le_iff {a b : FieldLeanRat} :
    ratAbs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    exact ⟨cr_le_trans (cr_neg_le_neg h) (neg_ratAbs_le a),
           cr_le_trans (le_ratAbs_self a) h⟩
  · intro ⟨hlo, hhi⟩
    unfold ratAbs
    cases instDecidableLtFieldLeanRat a 0 with
    | isTrue _ =>
      have h1 := cr_neg_le_neg hlo
      rw [neg_neg] at h1
      exact h1
    | isFalse _ => exact hhi

theorem ratAbs_add_le (a b : FieldLeanRat) :
    ratAbs (a + b) ≤ ratAbs a + ratAbs b := by
  apply ratAbs_le_iff.mpr
  constructor
  · rw [neg_add]
    exact cr_add_le_add (neg_ratAbs_le a) (neg_ratAbs_le b)
  · exact cr_add_le_add (le_ratAbs_self a) (le_ratAbs_self b)

theorem ratAbs_sub_comm (a b : FieldLeanRat) :
    ratAbs (a - b) = ratAbs (b - a) := by
  rw [← neg_sub a b, ratAbs_neg]

theorem ratAbs_sub_le (a b c : FieldLeanRat) :
    ratAbs (a - c) ≤ ratAbs (a - b) + ratAbs (b - c) := by
  rw [← sub_add_sub_cancel a b c]
  exact ratAbs_add_le (a - b) (b - c)

theorem ratAbs_sub_ratAbs_le (a b : FieldLeanRat) :
    ratAbs (ratAbs a - ratAbs b) ≤ ratAbs (a - b) := by
  apply ratAbs_le_iff.mpr
  constructor
  · have htri := ratAbs_add_le a (b - a)
    have heq : a + (b - a) = b := by rw [add_comm, sub_add_cancel]
    rw [heq] at htri
    have hstep := cr_add_le_add htri (le_refl (-ratAbs b - ratAbs (b - a)))
    have hr : (ratAbs a + ratAbs (b - a)) + (-ratAbs b - ratAbs (b - a)) = ratAbs a - ratAbs b := by
      rw [sub_eq_add_neg (ratAbs a), sub_eq_add_neg (-ratAbs b),
          add_add_add_comm, add_neg_cancel, add_zero]
    have hl : ratAbs b + (-ratAbs b - ratAbs (b - a)) = -ratAbs (b - a) := by
      rw [sub_eq_add_neg (-ratAbs b), ← add_assoc, add_neg_cancel, zero_add]
    rw [hl, hr] at hstep
    rw [ratAbs_sub_comm b a] at hstep
    exact hstep
  · have htri := ratAbs_add_le b (a - b)
    have heq : b + (a - b) = a := by rw [add_comm, sub_add_cancel]
    rw [heq] at htri
    have hstep := cr_add_le_add htri (le_refl (-ratAbs b))
    have hl : (ratAbs b + ratAbs (a - b)) + -ratAbs b = ratAbs (a - b) := by
      rw [add_comm (ratAbs b), add_assoc, add_neg_cancel, add_zero]
    have hr : ratAbs a + -ratAbs b = ratAbs a - ratAbs b := (sub_eq_add_neg (ratAbs a) (ratAbs b)).symm
    rw [hl, hr] at hstep
    exact hstep

theorem ratAbs_mul (a b : FieldLeanRat) :
    ratAbs (a * b) = ratAbs a * ratAbs b := by
  cases OrderedField.lt_trichotomy a 0 with
  | inl ha =>
    cases OrderedField.lt_trichotomy b 0 with
    | inl hb =>
      have hab : 0 ≤ a * b := by
        rw [← neg_mul_neg a b]
        exact le_of_lt (OrderedField.mul_pos (neg_pos_of_neg ha) (neg_pos_of_neg hb))
      rw [ratAbs_of_nonneg hab, ratAbs_of_neg ha, ratAbs_of_neg hb, neg_mul_neg]
    | inr hbo =>
      cases hbo with
      | inl hb0 => rw [hb0, mul_zero, ratAbs_zero, mul_zero]
      | inr hb =>
        have h0 : 0 < (-a) * b := OrderedField.mul_pos (neg_pos_of_neg ha) hb
        rw [neg_mul] at h0
        have hab_lt : a * b < 0 := by
          have := cr_neg_lt_neg h0
          rw [neg_neg, neg_zero] at this
          exact this
        rw [ratAbs_of_neg hab_lt, ratAbs_of_neg ha, ratAbs_of_nonneg (le_of_lt hb), neg_mul]
  | inr hao =>
    cases hao with
    | inl ha0 => rw [ha0, zero_mul, ratAbs_zero, zero_mul]
    | inr ha =>
      cases OrderedField.lt_trichotomy b 0 with
      | inl hb =>
        have h0 : 0 < a * (-b) := OrderedField.mul_pos ha (neg_pos_of_neg hb)
        rw [mul_neg] at h0
        have hab_lt : a * b < 0 := by
          have := cr_neg_lt_neg h0
          rw [neg_neg, neg_zero] at this
          exact this
        rw [ratAbs_of_neg hab_lt, ratAbs_of_nonneg (le_of_lt ha), ratAbs_of_neg hb, mul_neg]
      | inr hbo =>
        cases hbo with
        | inl hb0 => rw [hb0, mul_zero, ratAbs_zero, mul_zero]
        | inr hb =>
          have hab : 0 ≤ a * b := le_of_lt (OrderedField.mul_pos ha hb)
          rw [ratAbs_of_nonneg hab, ratAbs_of_nonneg (le_of_lt ha), ratAbs_of_nonneg (le_of_lt hb)]

theorem ratAbs_inv {a : FieldLeanRat} (ha : a ≠ 0) :
    ratAbs (inv a) = inv (ratAbs a) := by
  cases OrderedField.lt_trichotomy a 0 with
  | inl hlt =>
    have hina : 0 < inv (-a) := inv_pos (neg_pos_of_neg hlt)
    rw [cr_inv_neg ha] at hina
    have hia_lt : inv a < 0 := by
      have := cr_neg_lt_neg hina
      rw [neg_neg, neg_zero] at this
      exact this
    rw [ratAbs_of_neg hia_lt, ratAbs_of_neg hlt, cr_inv_neg ha]
  | inr hor =>
    cases hor with
    | inl heq => exact False.elim (ha heq)
    | inr hgt =>
      rw [ratAbs_of_nonneg (le_of_lt (inv_pos hgt)), ratAbs_of_nonneg (le_of_lt hgt)]

theorem le_ratMax_left (a b : FieldLeanRat) : a ≤ ratMax a b := by
  unfold ratMax
  cases instDecidableLeFieldLeanRat a b with
  | isTrue h => exact h
  | isFalse _ => exact le_refl a

theorem le_ratMax_right (a b : FieldLeanRat) : b ≤ ratMax a b := by
  unfold ratMax
  cases instDecidableLeFieldLeanRat a b with
  | isTrue _ => exact le_refl b
  | isFalse h =>
    cases OrderedField.lt_trichotomy a b with
    | inl hlt => exact False.elim (h (le_of_lt hlt))
    | inr hor =>
      cases hor with
      | inl heq => exact False.elim (h (Or.inr heq))
      | inr hgt => exact le_of_lt hgt

theorem ratMax_le_iff {a b c : FieldLeanRat} :
    ratMax a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  constructor
  · intro h
    exact ⟨cr_le_trans (le_ratMax_left a b) h, cr_le_trans (le_ratMax_right a b) h⟩
  · intro ⟨ha, hb⟩
    unfold ratMax
    cases instDecidableLeFieldLeanRat a b with
    | isTrue _ => exact hb
    | isFalse _ => exact ha

theorem ratMax_zero_sub_le (a b : FieldLeanRat) :
    ratAbs (ratMax 0 a - ratMax 0 b) ≤ ratAbs (a - b) := by
  apply ratAbs_le_iff.mpr
  constructor
  · have h1 : ratMax 0 b ≤ ratMax 0 a + ratAbs (a - b) := by
      apply ratMax_le_iff.mpr
      constructor
      · exact cr_add_le_add (le_ratMax_left 0 a) (ratAbs_nonneg (a - b))
      · have hba : b ≤ a + ratAbs (a - b) := by
          have h := le_ratAbs_self (b - a)
          rw [ratAbs_sub_comm] at h
          have h' := cr_add_le_add_left h a
          rw [add_comm a (b - a), sub_add_cancel] at h'
          exact h'
        exact cr_le_trans hba (cr_add_le_add (le_ratMax_right 0 a) (le_refl _))
    have h2 := cr_add_le_add_left h1 (-ratMax 0 b + -ratAbs (a - b))
    have hl : (-ratMax 0 b + -ratAbs (a - b)) + ratMax 0 b = -ratAbs (a - b) := by
      calc (-ratMax 0 b + -ratAbs (a - b)) + ratMax 0 b
        _ = (-ratAbs (a - b) + -ratMax 0 b) + ratMax 0 b := by rw [add_comm (-ratMax 0 b)]
        _ = -ratAbs (a - b) + (-ratMax 0 b + ratMax 0 b) := add_assoc _ _ _
        _ = -ratAbs (a - b) + 0 := by rw [neg_add_cancel]
        _ = -ratAbs (a - b) := add_zero _
    have hr : (-ratMax 0 b + -ratAbs (a - b)) + (ratMax 0 a + ratAbs (a - b)) =
        ratMax 0 a - ratMax 0 b := by
      calc (-ratMax 0 b + -ratAbs (a - b)) + (ratMax 0 a + ratAbs (a - b))
        _ = (-ratMax 0 b + ratMax 0 a) + (-ratAbs (a - b) + ratAbs (a - b)) :=
            add_add_add_comm _ _ _ _
        _ = (-ratMax 0 b + ratMax 0 a) + 0 := by rw [neg_add_cancel]
        _ = -ratMax 0 b + ratMax 0 a := add_zero _
        _ = ratMax 0 a + -ratMax 0 b := add_comm _ _
        _ = ratMax 0 a - ratMax 0 b := (sub_eq_add_neg _ _).symm
    rw [hl, hr] at h2
    exact h2
  · have h1 : ratMax 0 a ≤ ratMax 0 b + ratAbs (a - b) := by
      apply ratMax_le_iff.mpr
      constructor
      · exact cr_add_le_add (le_ratMax_left 0 b) (ratAbs_nonneg (a - b))
      · have hab : a ≤ b + ratAbs (a - b) := by
          have h := le_ratAbs_self (a - b)
          have h' := cr_add_le_add_left h b
          rw [add_comm b (a - b), sub_add_cancel] at h'
          exact h'
        exact cr_le_trans hab (cr_add_le_add (le_ratMax_right 0 b) (le_refl _))
    have h2 := cr_add_le_add_left h1 (-ratMax 0 b)
    have hr : -ratMax 0 b + (ratMax 0 b + ratAbs (a - b)) = ratAbs (a - b) := by
      rw [← add_assoc, neg_add_cancel, zero_add]
    rw [add_comm (-ratMax 0 b) (ratMax 0 a), ← sub_eq_add_neg, hr] at h2
    exact h2

/-! ### `ratNatCast` and `invSucc` Properties -/

theorem ratNatCast_zero : ratNatCast 0 = 0 := rfl
theorem ratNatCast_one : ratNatCast 1 = 1 := zero_add 1

theorem ratNatCast_succ (n : Nat) : ratNatCast (n + 1) = ratNatCast n + 1 := rfl

theorem ratNatCast_add (a b : Nat) : ratNatCast (a + b) = ratNatCast a + ratNatCast b := by
  induction b with
  | zero => rw [Nat.add_zero, ratNatCast_zero, add_zero]
  | succ b ih =>
    rw [Nat.add_succ, ratNatCast_succ, ih, ratNatCast_succ, add_assoc]

theorem ratNatCast_mul (a b : Nat) : ratNatCast (a * b) = ratNatCast a * ratNatCast b := by
  induction b with
  | zero => rw [Nat.mul_zero, ratNatCast_zero, mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, ratNatCast_add, ih, ratNatCast_succ, mul_add, mul_one]

theorem ratNatCast_nonneg (n : Nat) : 0 ≤ ratNatCast n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [ratNatCast_succ]
    exact add_nonneg ih (le_of_lt OrderedField.zero_lt_one)

theorem ratNatCast_pos (n : Nat) : 0 < ratNatCast (n + 1) := by
  rw [ratNatCast_succ]
  exact add_pos_of_nonneg_of_pos (ratNatCast_nonneg n) OrderedField.zero_lt_one

theorem ratNatCast_ne_zero (n : Nat) : ratNatCast (n + 1) ≠ 0 :=
  ne_of_gt (ratNatCast_pos n)

theorem ratNatCast_le_mono {a b : Nat} (h : a ≤ b) : ratNatCast a ≤ ratNatCast b := by
  induction h with
  | refl => exact le_refl _
  | @step m _ ih =>
    rw [ratNatCast_succ]
    have h1 := cr_add_le_add_left (le_of_lt (OrderedField.zero_lt_one (F := FieldLeanRat))) (ratNatCast m)
    rw [OrderedField.add_zero] at h1
    exact cr_le_trans ih h1

theorem shared_656_fl_nat_gcd_one_right (n : Nat) : flGcd n 1 = 1 :=
  _root_.AxiomaticCircuits.shared_110_cr_nat_eq_one_of_dvd_one (flGcd_dvd_right n 1)

/-- Canonical zero-axiom `Nat → FieldLeanRat` direct fraction constructor `n / 1`. -/
def ratOfNat (n : Nat) : FieldLeanRat :=
  ⟨Int.ofNat n, 1, Nat.succ_pos 0, _root_.AxiomaticCircuits.shared_656_fl_nat_gcd_one_right n⟩

private abbrev ratOfNatDirect (n : Nat) : FieldLeanRat := ratOfNat n

private theorem ratNatCast_eq_direct (n : Nat) : ratNatCast n = ratOfNatDirect n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ratNatCast_succ, ih]
    show FieldLeanRat.add (ratOfNatDirect n) FieldLeanRat.one = ratOfNatDirect (n + 1)
    apply FieldLeanRat.eq_of_cross_mul
    have hmk := FieldLeanRat.mkRat_cross_mul
      ((ratOfNatDirect n).num * Int.ofNat FieldLeanRat.one.den +
       FieldLeanRat.one.num * Int.ofNat (ratOfNatDirect n).den)
      ((ratOfNatDirect n).den * FieldLeanRat.one.den)
      (_root_.AxiomaticCircuits.m192s17_nat_mul_pos (ratOfNatDirect n).den_pos FieldLeanRat.one.den_pos)
    change (FieldLeanRat.add (ratOfNatDirect n) FieldLeanRat.one).num * Int.ofNat 1 =
           Int.ofNat (n + 1) * Int.ofNat (FieldLeanRat.add (ratOfNatDirect n) FieldLeanRat.one).den
    change (FieldLeanRat.add (ratOfNatDirect n) FieldLeanRat.one).num * Int.ofNat (1 * 1) =
           (Int.ofNat n * Int.ofNat 1 + Int.ofNat 1 * Int.ofNat 1) *
             Int.ofNat (FieldLeanRat.add (ratOfNatDirect n) FieldLeanRat.one).den at hmk
    have hnum : Int.ofNat n * Int.ofNat 1 + Int.ofNat 1 * Int.ofNat 1 = Int.ofNat (n + 1) := by
      rw [cr_int_mul_one, cr_int_mul_one]
      rfl
    rw [hnum] at hmk
    exact hmk


private theorem cr_int_negSucc_lt_zero (n : Nat) : Int.negSucc n < 0 := by
  change (0 - (Int.negSucc n + 1)).NonNeg
  cases n with
  | zero => exact Int.NonNeg.mk 0
  | succ k =>
    have h1 : Int.negSucc (k + 1) + 1 = Int.subNatNat 1 (k + 2) := rfl
    have h2 : Int.subNatNat 1 (k + 2) = Int.negSucc k := by
      unfold Int.subNatNat
      have hs : (k + 2) - 1 = k + 1 := rfl
      rw [hs]
    have h3 : (0 : Int) - Int.negSucc k = Int.ofNat (k + 1) := by
      change Int.ofNat (0 + (k + 1)) = Int.ofNat (k + 1)
      rw [Nat.zero_add]
    rw [h1, h2, h3]
    exact Int.NonNeg.mk (k + 1)

private theorem cr_int_ofNat_le_antisymm {x y : Nat}
    (hxy : Int.ofNat x ≤ Int.ofNat y) (hyx : Int.ofNat y ≤ Int.ofNat x) :
    Int.ofNat x = Int.ofNat y := by
  have h1 : x ≤ y := (cr_int_ofNat_le_iff x y).mp hxy
  have h2 : y ≤ x := (cr_int_ofNat_le_iff y x).mp hyx
  exact congrArg Int.ofNat (Nat.le_antisymm h1 h2)

def rat_archimedean (q : FieldLeanRat) :
    Σ' B : Nat, ratAbs q ≤ ratNatCast (B + 1) := by
  let a := ratAbs q
  refine ⟨a.num.natAbs, ?_⟩
  have ha_nn : 0 ≤ a := ratAbs_nonneg q
  have hnum_eq : a.num = Int.ofNat a.num.natAbs := by
    cases hn : a.num with
    | ofNat m => rfl
    | negSucc m =>
      have hlt : a < 0 := by
        show a.num * Int.ofNat 1 < 0 * Int.ofNat a.den
        rw [hn, cr_int_mul_one, _root_.AxiomaticCircuits.shared_359_fl_int_zero_mul]
        exact cr_int_negSucc_lt_zero m
      exact False.elim (cr_not_lt_of_le ha_nn hlt)
  have hnat : a.num.natAbs * 1 ≤ (a.num.natAbs + 1) * a.den := by
    calc a.num.natAbs * 1
      _ ≤ (a.num.natAbs + 1) * 1 := Nat.mul_le_mul_right 1 (Nat.le_succ _)
      _ ≤ (a.num.natAbs + 1) * a.den := Nat.mul_le_mul_left _ a.den_pos
  have hbound : a.num * Int.ofNat 1 ≤ Int.ofNat (a.num.natAbs + 1) * Int.ofNat a.den := by
    rw [hnum_eq]
    exact (cr_int_ofNat_le_iff _ _).mpr hnat
  rw [ratNatCast_eq_direct (a.num.natAbs + 1)]
  cases hlt_dec : crIntDecLt (a.num * Int.ofNat 1) (Int.ofNat (a.num.natAbs + 1) * Int.ofNat a.den) with
  | isTrue hlt => exact Or.inl hlt
  | isFalse hnotlt =>
    refine Or.inr (FieldLeanRat.eq_of_cross_mul ?_)
    have hge : Int.ofNat (a.num.natAbs + 1) * Int.ofNat a.den ≤ a.num * Int.ofNat 1 :=
      cr_int_le_of_not_lt hnotlt
    change a.num * Int.ofNat 1 = Int.ofNat (a.num.natAbs + 1) * Int.ofNat a.den
    rw [hnum_eq] at hbound hge ⊢
    exact cr_int_ofNat_le_antisymm hbound hge

theorem invSucc_eq_inv (n : Nat) : invSucc n = inv (ratNatCast (n + 1)) := by
  unfold invSucc
  rw [div_eq_mul_inv, one_mul]

theorem invSucc_pos (n : Nat) : 0 < invSucc n := by
  rw [invSucc_eq_inv]
  exact inv_pos (ratNatCast_pos n)

theorem invSucc_nonneg (n : Nat) : 0 ≤ invSucc n :=
  le_of_lt (invSucc_pos n)

theorem invSucc_le_invSucc {n m : Nat} (h : n ≤ m) : invSucc m ≤ invSucc n := by
  rw [invSucc_eq_inv, invSucc_eq_inv]
  exact cr_inv_le_inv (ratNatCast_pos n) (ratNatCast_le_mono (Nat.succ_le_succ h))

theorem invSucc_mul_eq {m k : Nat} :
    ratNatCast (m + 1) * invSucc ((m + 1) * (k + 1) - 1) = invSucc k := by
  have hidx : (m + 1) * (k + 1) - 1 + 1 = (m + 1) * (k + 1) :=
    _root_.AxiomaticCircuits.nat_sub_add_cancel (_root_.AxiomaticCircuits.m192s17_nat_mul_pos (Nat.succ_pos m) (Nat.succ_pos k))
  rw [invSucc_eq_inv, invSucc_eq_inv, hidx, ratNatCast_mul,
      cr_inv_mul_inv (ratNatCast_ne_zero m) (ratNatCast_ne_zero k),
      ← mul_assoc, mul_inv_cancel (ratNatCast_ne_zero m), one_mul]

theorem invSucc_add_invSucc_eq (k : Nat) :
    invSucc (2 * k + 1) + invSucc (2 * k + 1) = invSucc k := by
  have hm := invSucc_mul_eq (m := 1) (k := k)
  rw [ratNatCast_succ, ratNatCast_one, add_mul, one_mul] at hm
  exact hm

theorem invSucc_add3_eq (k : Nat) :
    invSucc (3 * k + 2) + invSucc (3 * k + 2) + invSucc (3 * k + 2) = invSucc k := by
  have hm := invSucc_mul_eq (m := 2) (k := k)
  have hidx : (2 + 1) * (k + 1) - 1 = 3 * k + 2 := by
    change 3 * (k + 1) - 1 = 3 * k + 2
    rw [Nat.mul_succ]
    rfl
  rw [hidx, ratNatCast_succ, ratNatCast_succ, ratNatCast_one, add_mul, add_mul, one_mul] at hm
  exact hm

theorem invSucc_add4_eq (k : Nat) :
    invSucc (4 * k + 3) + invSucc (4 * k + 3) + invSucc (4 * k + 3) + invSucc (4 * k + 3) =
      invSucc k := by
  have hm := invSucc_mul_eq (m := 3) (k := k)
  have hidx : (3 + 1) * (k + 1) - 1 = 4 * k + 3 := by
    change 4 * (k + 1) - 1 = 4 * k + 3
    rw [Nat.mul_succ]
    rfl
  rw [hidx, ratNatCast_succ, ratNatCast_succ, ratNatCast_succ, ratNatCast_one,
      add_mul, add_mul, add_mul, one_mul] at hm
  exact hm

theorem invSucc_mul_invSucc (a b : Nat) :
    invSucc a * invSucc b = invSucc ((a + 1) * (b + 1) - 1) := by
  have hidx : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) :=
    _root_.AxiomaticCircuits.nat_sub_add_cancel (_root_.AxiomaticCircuits.m192s17_nat_mul_pos (Nat.succ_pos a) (Nat.succ_pos b))
  rw [invSucc_eq_inv, invSucc_eq_inv, invSucc_eq_inv, hidx, ratNatCast_mul,
      cr_inv_mul_inv (ratNatCast_ne_zero a) (ratNatCast_ne_zero b)]

/-! ## Section 2: Bishop–Bridges Regular Cauchy Sequences (`CauchyReal`) -/

/-- A constructive real number represented as a rational Cauchy sequence with an explicit
computable modulus of convergence `mod : Nat → Nat`. -/
structure CauchyReal where
  seq : Nat → FieldLeanRat
  mod : Nat → Nat
  cauchy : ∀ (k m n : Nat), mod k ≤ m → mod k ≤ n →
    ratAbs (seq m - seq n) ≤ invSucc k

/-- Reusable constructor helper for downstream analysis modules (`exp`, `sin`, `cos`, etc.). -/
def mkRegularCauchy (seq : Nat → FieldLeanRat) (mod : Nat → Nat)
    (cauchy : ∀ (k m n : Nat), mod k ≤ m → mod k ≤ n →
      ratAbs (seq m - seq n) ≤ invSucc k) : CauchyReal :=
  ⟨seq, mod, cauchy⟩

theorem cauchy_tail (x : CauchyReal) (k n : Nat) (hn : x.mod k ≤ n) :
    ratAbs (x.seq n - x.seq (x.mod k)) ≤ invSucc k :=
  x.cauchy k n (x.mod k) hn (Nat.le_refl _)

/-- Constructive uniform magnitude bound for a `CauchyReal`. -/
def realBound (x : CauchyReal) : Nat :=
  (rat_archimedean (x.seq (x.mod 0))).1 + 2

theorem realBound_pos (x : CauchyReal) : 0 < realBound x :=
  Nat.succ_pos _

theorem realBound_spec (x : CauchyReal) (n : Nat) (hn : x.mod 0 ≤ n) :
    ratAbs (x.seq n) ≤ ratNatCast (realBound x) := by
  have h1 : ratAbs (x.seq n - x.seq (x.mod 0)) ≤ invSucc 0 := cauchy_tail x 0 n hn
  have hinv0 : invSucc 0 = 1 := by
    rw [invSucc_eq_inv, ratNatCast_one, cr_inv_one]
  rw [hinv0] at h1
  have h2 : ratAbs (x.seq n) ≤ ratAbs (x.seq (x.mod 0)) + ratAbs (x.seq n - x.seq (x.mod 0)) := by
    have heq : x.seq n = x.seq (x.mod 0) + (x.seq n - x.seq (x.mod 0)) := by
      rw [add_comm, sub_add_cancel]
    conv => lhs; rw [heq]
    exact ratAbs_add_le _ _
  have h3 := (rat_archimedean (x.seq (x.mod 0))).2
  calc ratAbs (x.seq n)
    _ ≤ ratAbs (x.seq (x.mod 0)) + ratAbs (x.seq n - x.seq (x.mod 0)) := h2
    _ ≤ ratNatCast ((rat_archimedean (x.seq (x.mod 0))).1 + 1) + 1 := cr_add_le_add h3 h1
    _ = ratNatCast (realBound x) := rfl

/-! ## Section 3: Setoid Equality, Embedding of `FieldLeanRat`, & Ordered-Field Algebra -/

/-- Bishop–Bridges constructive equality (Setoid equivalence, zero `Quot.sound`). -/
def RealEquiv (x y : CauchyReal) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (x.seq n - y.seq n) ≤ invSucc k

infix:50 " ≈ᵣ " => RealEquiv

theorem realEquiv_refl (x : CauchyReal) : x ≈ᵣ x := fun k =>
  ⟨0, fun n _ => by
    rw [sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

theorem realEquiv_symm {x y : CauchyReal} (h : x ≈ᵣ y) : y ≈ᵣ x := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => by
    rw [ratAbs_sub_comm]
    exact hN n hn⟩

theorem realEquiv_trans {x y z : CauchyReal} (hxy : x ≈ᵣ y) (hyz : y ≈ᵣ z) : x ≈ᵣ z := fun k =>
  let ⟨N1, h1⟩ := hxy (2 * k + 1)
  let ⟨N2, h2⟩ := hyz (2 * k + 1)
  ⟨natMax N1 N2, fun n hn =>
    calc ratAbs (x.seq n - z.seq n)
      _ ≤ ratAbs (x.seq n - y.seq n) + ratAbs (y.seq n - z.seq n) :=
          ratAbs_sub_le _ _ _
      _ ≤ invSucc (2 * k + 1) + invSucc (2 * k + 1) :=
          cr_add_le_add (h1 n (Nat.le_trans (le_natMax_left N1 N2) hn))
                        (h2 n (Nat.le_trans (le_natMax_right N1 N2) hn))
      _ = invSucc k := invSucc_add_invSucc_eq k⟩

/-- Embedding of `FieldLeanRat` into `CauchyReal`. -/
def realOfRat (q : FieldLeanRat) : CauchyReal :=
  ⟨fun _ => q, fun _ => 0, fun k _ _ _ _ => by
    rw [sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

def realZero : CauchyReal := realOfRat 0
def realOne  : CauchyReal := realOfRat 1

theorem realOfRat_equiv_iff (p q : FieldLeanRat) :
    realOfRat p ≈ᵣ realOfRat q ↔ p = q := by
  constructor
  · intro h
    cases OrderedField.lt_trichotomy 0 (ratAbs (p - q)) with
    | inl hpos =>
      let ⟨B, hB⟩ := rat_archimedean (inv (ratAbs (p - q)))
      let ⟨N, hN⟩ := h (B + 1)
      have hle : ratAbs (p - q) ≤ invSucc (B + 1) := hN N (Nat.le_refl N)
      have hlt_inv : inv (ratAbs (p - q)) < ratNatCast (B + 2) := by
        have h1 : ratNatCast (B + 1) < ratNatCast (B + 2) := by
          rw [ratNatCast_succ]
          have htmp := OrderedField.add_lt_add_left OrderedField.zero_lt_one (ratNatCast (B + 1))
          rw [OrderedField.add_zero] at htmp
          exact htmp
        exact cr_lt_of_le_of_lt (cr_le_trans (le_ratAbs_self _) hB) h1
      have hinv_le : invSucc (B + 1) < ratAbs (p - q) := by
        rw [invSucc_eq_inv]
        have h1 := cr_inv_le_inv (inv_pos hpos) (le_of_lt hlt_inv)
        rw [cr_inv_inv (ne_of_gt hpos)] at h1
        cases (le_iff_lt_or_eq (inv (ratNatCast (B + 2))) (ratAbs (p - q))).mp h1 with
        | inl hlt => exact hlt
        | inr heq =>
          have heq' : ratNatCast (B + 2) = inv (ratAbs (p - q)) := by
            have := congrArg inv heq
            rw [cr_inv_inv (ratNatCast_ne_zero (B + 1))] at this
            exact this
          exact False.elim (OrderedField.lt_irrefl _ (heq' ▸ hlt_inv))
      exact False.elim (OrderedField.lt_irrefl _ (cr_lt_of_lt_of_le hinv_le hle))
    | inr hor =>
      cases hor with
      | inl heq => exact sub_eq_zero_iff.mp (ratAbs_eq_zero_iff.mp heq.symm)
      | inr hneg => exact False.elim (cr_not_lt_of_le (ratAbs_nonneg (p - q)) hneg)
  · intro h; rw [h]; exact realEquiv_refl _

/-! ### Ring Operations (`realAdd`, `realNeg`, `realSub`, `realMul`) -/

def realAdd (x y : CauchyReal) : CauchyReal where
  seq := fun n => x.seq n + y.seq n
  mod := fun k => natMax (x.mod (2 * k + 1)) (y.mod (2 * k + 1))
  cauchy := fun k m n hm hn => by
    show ratAbs ((x.seq m + y.seq m) - (x.seq n + y.seq n)) ≤ invSucc k
    rw [← sub_add_sub_comm]
    calc ratAbs ((x.seq m - x.seq n) + (y.seq m - y.seq n))
      _ ≤ ratAbs (x.seq m - x.seq n) + ratAbs (y.seq m - y.seq n) := ratAbs_add_le _ _
      _ ≤ invSucc (2 * k + 1) + invSucc (2 * k + 1) :=
          cr_add_le_add
            (x.cauchy _ m n (Nat.le_trans (le_natMax_left _ _) hm)
                            (Nat.le_trans (le_natMax_left _ _) hn))
            (y.cauchy _ m n (Nat.le_trans (le_natMax_right _ _) hm)
                            (Nat.le_trans (le_natMax_right _ _) hn))
      _ = invSucc k := invSucc_add_invSucc_eq k

def realNeg (x : CauchyReal) : CauchyReal where
  seq := fun n => -(x.seq n)
  mod := x.mod
  cauchy := fun k m n hm hn => by
    have heq : -(x.seq m) - -(x.seq n) = -(x.seq m - x.seq n) := by
      rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, neg_add, neg_neg]
    rw [heq, ratAbs_neg]
    exact x.cauchy k m n hm hn

def realSub (x y : CauchyReal) : CauchyReal :=
  realAdd x (realNeg y)

/-- Constructive absolute value on `CauchyReal`. -/
def realAbs (x : CauchyReal) : CauchyReal where
  seq := fun n => ratAbs (x.seq n)
  mod := x.mod
  cauchy := fun k m n hm hn =>
    cr_le_trans (ratAbs_sub_ratAbs_le (x.seq m) (x.seq n)) (x.cauchy k m n hm hn)

private def mulScale (x y : CauchyReal) (k : Nat) : Nat :=
  (realBound x + realBound y) * (k + 1) - 1

def realMul (x y : CauchyReal) : CauchyReal where
  seq := fun n => x.seq n * y.seq n
  mod := fun k => natMax4 (x.mod 0) (y.mod 0)
                          (x.mod (mulScale x y k)) (y.mod (mulScale x y k))
  cauchy := fun k m n hm hn => by
    let M := realBound x + realBound y
    have hM_pos : 0 < M := Nat.add_pos_left (realBound_pos x) (realBound y)
    have hM_pred : (M - 1) + 1 = M := _root_.AxiomaticCircuits.nat_sub_add_cancel hM_pos
    have hxm : ratAbs (x.seq m) ≤ ratNatCast (realBound x) :=
      realBound_spec x m (Nat.le_trans (le_natMax4_1 _ _ _ _) hm)
    have hyn : ratAbs (y.seq n) ≤ ratNatCast (realBound y) :=
      realBound_spec y n (Nat.le_trans (le_natMax4_2 _ _ _ _) hn)
    have hdx : ratAbs (x.seq m - x.seq n) ≤ invSucc (mulScale x y k) :=
      x.cauchy _ m n (Nat.le_trans (le_natMax4_3 _ _ _ _) hm)
                     (Nat.le_trans (le_natMax4_3 _ _ _ _) hn)
    have hdy : ratAbs (y.seq m - y.seq n) ≤ invSucc (mulScale x y k) :=
      y.cauchy _ m n (Nat.le_trans (le_natMax4_4 _ _ _ _) hm)
                     (Nat.le_trans (le_natMax4_4 _ _ _ _) hn)
    have heq : x.seq m * y.seq m - x.seq n * y.seq n =
        x.seq m * (y.seq m - y.seq n) + (x.seq m - x.seq n) * y.seq n := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
    rw [heq]
    calc ratAbs (x.seq m * (y.seq m - y.seq n) + (x.seq m - x.seq n) * y.seq n)
      _ ≤ ratAbs (x.seq m * (y.seq m - y.seq n)) + ratAbs ((x.seq m - x.seq n) * y.seq n) :=
          ratAbs_add_le _ _
      _ = ratAbs (x.seq m) * ratAbs (y.seq m - y.seq n) +
          ratAbs (x.seq m - x.seq n) * ratAbs (y.seq n) := by
          rw [ratAbs_mul, ratAbs_mul]
      _ ≤ ratNatCast (realBound x) * invSucc (mulScale x y k) +
          invSucc (mulScale x y k) * ratNatCast (realBound y) :=
          cr_add_le_add
            (cr_mul_le_mul hxm hdy (ratAbs_nonneg _) (invSucc_nonneg _))
            (cr_mul_le_mul hdx hyn (ratAbs_nonneg _) (ratNatCast_nonneg _))
      _ = (ratNatCast (realBound x) + ratNatCast (realBound y)) * invSucc (mulScale x y k) := by
          rw [mul_comm (invSucc _) (ratNatCast (realBound y)), ← add_mul]
      _ = ratNatCast ((M - 1) + 1) * invSucc (((M - 1) + 1) * (k + 1) - 1) := by
          rw [← ratNatCast_add, hM_pred]
          rfl
      _ = invSucc k := invSucc_mul_eq

/-! ### Congruence of Ring Operations wrt `RealEquiv` -/

theorem realAdd_congr {x₁ x₂ y₁ y₂ : CauchyReal} (hx : x₁ ≈ᵣ x₂) (hy : y₁ ≈ᵣ y₂) :
    realAdd x₁ y₁ ≈ᵣ realAdd x₂ y₂ := fun k =>
  let ⟨N1, h1⟩ := hx (2 * k + 1)
  let ⟨N2, h2⟩ := hy (2 * k + 1)
  ⟨natMax N1 N2, fun n hn => by
    show ratAbs ((x₁.seq n + y₁.seq n) - (x₂.seq n + y₂.seq n)) ≤ invSucc k
    rw [← sub_add_sub_comm]
    calc ratAbs ((x₁.seq n - x₂.seq n) + (y₁.seq n - y₂.seq n))
      _ ≤ ratAbs (x₁.seq n - x₂.seq n) + ratAbs (y₁.seq n - y₂.seq n) := ratAbs_add_le _ _
      _ ≤ invSucc (2 * k + 1) + invSucc (2 * k + 1) :=
          cr_add_le_add (h1 n (Nat.le_trans (le_natMax_left N1 N2) hn))
                        (h2 n (Nat.le_trans (le_natMax_right N1 N2) hn))
      _ = invSucc k := invSucc_add_invSucc_eq k⟩

theorem realNeg_congr {x₁ x₂ : CauchyReal} (hx : x₁ ≈ᵣ x₂) :
    realNeg x₁ ≈ᵣ realNeg x₂ := fun k =>
  let ⟨N, hN⟩ := hx k
  ⟨N, fun n hn => by
    show ratAbs (-(x₁.seq n) - -(x₂.seq n)) ≤ invSucc k
    have heq : -(x₁.seq n) - -(x₂.seq n) = -(x₁.seq n - x₂.seq n) := by
      rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, neg_add, neg_neg]
    rw [heq, ratAbs_neg]
    exact hN n hn⟩

theorem realSub_congr {x₁ x₂ y₁ y₂ : CauchyReal} (hx : x₁ ≈ᵣ x₂) (hy : y₁ ≈ᵣ y₂) :
    realSub x₁ y₁ ≈ᵣ realSub x₂ y₂ :=
  realAdd_congr hx (realNeg_congr hy)

theorem realMul_congr {x₁ x₂ y₁ y₂ : CauchyReal} (hx : x₁ ≈ᵣ x₂) (hy : y₁ ≈ᵣ y₂) :
    realMul x₁ y₁ ≈ᵣ realMul x₂ y₂ := fun k =>
  let M := realBound x₁ + realBound y₂
  let sc := M * (k + 1) - 1
  let ⟨N1, h1⟩ := hx sc
  let ⟨N2, h2⟩ := hy sc
  ⟨natMax4 (x₁.mod 0) (y₂.mod 0) N1 N2, fun n hn => by
    have hM_pos : 0 < M := Nat.add_pos_left (realBound_pos x₁) (realBound y₂)
    have hM_pred : (M - 1) + 1 = M := _root_.AxiomaticCircuits.nat_sub_add_cancel hM_pos
    have hx1 : ratAbs (x₁.seq n) ≤ ratNatCast (realBound x₁) :=
      realBound_spec x₁ n (Nat.le_trans (le_natMax4_1 _ _ _ _) hn)
    have hy2 : ratAbs (y₂.seq n) ≤ ratNatCast (realBound y₂) :=
      realBound_spec y₂ n (Nat.le_trans (le_natMax4_2 _ _ _ _) hn)
    have hdx : ratAbs (x₁.seq n - x₂.seq n) ≤ invSucc sc :=
      h1 n (Nat.le_trans (le_natMax4_3 _ _ _ _) hn)
    have hdy : ratAbs (y₁.seq n - y₂.seq n) ≤ invSucc sc :=
      h2 n (Nat.le_trans (le_natMax4_4 _ _ _ _) hn)
    show ratAbs (x₁.seq n * y₁.seq n - x₂.seq n * y₂.seq n) ≤ invSucc k
    have heq : x₁.seq n * y₁.seq n - x₂.seq n * y₂.seq n =
        x₁.seq n * (y₁.seq n - y₂.seq n) + (x₁.seq n - x₂.seq n) * y₂.seq n := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
    rw [heq]
    calc ratAbs (x₁.seq n * (y₁.seq n - y₂.seq n) + (x₁.seq n - x₂.seq n) * y₂.seq n)
      _ ≤ ratAbs (x₁.seq n * (y₁.seq n - y₂.seq n)) + ratAbs ((x₁.seq n - x₂.seq n) * y₂.seq n) :=
          ratAbs_add_le _ _
      _ = ratAbs (x₁.seq n) * ratAbs (y₁.seq n - y₂.seq n) +
          ratAbs (x₁.seq n - x₂.seq n) * ratAbs (y₂.seq n) := by
          rw [ratAbs_mul, ratAbs_mul]
      _ ≤ ratNatCast (realBound x₁) * invSucc sc + invSucc sc * ratNatCast (realBound y₂) :=
          cr_add_le_add
            (cr_mul_le_mul hx1 hdy (ratAbs_nonneg _) (invSucc_nonneg _))
            (cr_mul_le_mul hdx hy2 (ratAbs_nonneg _) (ratNatCast_nonneg _))
      _ = (ratNatCast (realBound x₁) + ratNatCast (realBound y₂)) * invSucc sc := by
          rw [mul_comm (invSucc sc) (ratNatCast (realBound y₂)), ← add_mul]
      _ = ratNatCast ((M - 1) + 1) * invSucc (((M - 1) + 1) * (k + 1) - 1) := by
          rw [← ratNatCast_add, hM_pred]
      _ = invSucc k := invSucc_mul_eq⟩

/-! ### Commutative Ring Laws on `CauchyReal` (up to `≈ᵣ`) -/

theorem realAdd_assoc (x y z : CauchyReal) :
    realAdd (realAdd x y) z ≈ᵣ realAdd x (realAdd y z) := fun k =>
  ⟨0, fun n _ => by
    show ratAbs (((x.seq n + y.seq n) + z.seq n) - (x.seq n + (y.seq n + z.seq n))) ≤ invSucc k
    rw [add_assoc, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

theorem realAdd_comm (x y : CauchyReal) : realAdd x y ≈ᵣ realAdd y x := fun k =>
  ⟨0, fun n _ => by
    show ratAbs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) ≤ invSucc k
    rw [add_comm (x.seq n) (y.seq n), sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

theorem realZero_add (x : CauchyReal) : realAdd realZero x ≈ᵣ x := fun k =>
  ⟨0, fun n _ => by
    show ratAbs ((0 + x.seq n) - x.seq n) ≤ invSucc k
    rw [zero_add, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

theorem realAdd_zero (x : CauchyReal) : realAdd x realZero ≈ᵣ x :=
  realEquiv_trans (realAdd_comm x realZero) (realZero_add x)

theorem realNeg_add_cancel (x : CauchyReal) : realAdd (realNeg x) x ≈ᵣ realZero := fun k =>
  ⟨0, fun n _ => by
    show ratAbs ((-(x.seq n) + x.seq n) - 0) ≤ invSucc k
    rw [neg_add_cancel, sub_zero, ratAbs_zero]
    exact invSucc_nonneg k⟩

theorem realAdd_neg_cancel (x : CauchyReal) : realAdd x (realNeg x) ≈ᵣ realZero :=
  realEquiv_trans (realAdd_comm x (realNeg x)) (realNeg_add_cancel x)

theorem realMul_assoc (x y z : CauchyReal) :
    realMul (realMul x y) z ≈ᵣ realMul x (realMul y z) := fun k =>
  ⟨0, fun n _ => by
    show ratAbs (((x.seq n * y.seq n) * z.seq n) - (x.seq n * (y.seq n * z.seq n))) ≤ invSucc k
    rw [mul_assoc, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

theorem realMul_comm (x y : CauchyReal) : realMul x y ≈ᵣ realMul y x := fun k =>
  ⟨0, fun n _ => by
    show ratAbs ((x.seq n * y.seq n) - (y.seq n * x.seq n)) ≤ invSucc k
    rw [mul_comm (x.seq n) (y.seq n), sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

theorem realOne_mul (x : CauchyReal) : realMul realOne x ≈ᵣ x := fun k =>
  ⟨0, fun n _ => by
    show ratAbs ((1 * x.seq n) - x.seq n) ≤ invSucc k
    rw [one_mul, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

theorem realMul_one (x : CauchyReal) : realMul x realOne ≈ᵣ x :=
  realEquiv_trans (realMul_comm x realOne) (realOne_mul x)

theorem realLeft_distrib (x y z : CauchyReal) :
    realMul x (realAdd y z) ≈ᵣ realAdd (realMul x y) (realMul x z) := fun k =>
  ⟨0, fun n _ => by
    show ratAbs ((x.seq n * (y.seq n + z.seq n)) -
                 (x.seq n * y.seq n + x.seq n * z.seq n)) ≤ invSucc k
    rw [mul_add, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

theorem realRight_distrib (x y z : CauchyReal) :
    realMul (realAdd x y) z ≈ᵣ realAdd (realMul x z) (realMul y z) :=
  realEquiv_trans (realMul_comm (realAdd x y) z)
    (realEquiv_trans (realLeft_distrib z x y)
      (realAdd_congr (realMul_comm z x) (realMul_comm z y)))

/-! ### Constructive Order (`RealLe`), Positivity (`RealPos : Type`), & Apartness -/

def RealLe (x y : CauchyReal) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → x.seq n ≤ y.seq n + invSucc k

infix:50 " ≤ᵣ " => RealLe

/-- Constructive positivity witness in `Type` so `realInv` extracts `idx`/`start` without
`Classical.choice`. -/
structure RealPos (x : CauchyReal) : Type where
  idx : Nat
  start : Nat
  bound : ∀ n : Nat, start ≤ n → invSucc idx ≤ x.seq n

def RealApartZero (x : CauchyReal) : Type :=
  Sum (RealPos x) (RealPos (realNeg x))

def RealLt (x y : CauchyReal) : Type :=
  RealPos (realSub y x)

infix:50 " <ᵣ " => RealLt

theorem realLe_refl (x : CauchyReal) : x ≤ᵣ x := fun k =>
  ⟨0, fun n _ => by
    have h := cr_add_le_add_left (invSucc_nonneg k) (x.seq n)
    rw [add_zero] at h
    exact h⟩

theorem realLe_trans {x y z : CauchyReal} (hxy : x ≤ᵣ y) (hyz : y ≤ᵣ z) : x ≤ᵣ z := fun k =>
  let ⟨N1, h1⟩ := hxy (2 * k + 1)
  let ⟨N2, h2⟩ := hyz (2 * k + 1)
  ⟨natMax N1 N2, fun n hn => by
    have hx := h1 n (Nat.le_trans (le_natMax_left N1 N2) hn)
    have hy := h2 n (Nat.le_trans (le_natMax_right N1 N2) hn)
    calc x.seq n
      _ ≤ y.seq n + invSucc (2 * k + 1) := hx
      _ ≤ (z.seq n + invSucc (2 * k + 1)) + invSucc (2 * k + 1) :=
          cr_add_le_add hy (le_refl _)
      _ = z.seq n + (invSucc (2 * k + 1) + invSucc (2 * k + 1)) := add_assoc _ _ _
      _ = z.seq n + invSucc k := by rw [invSucc_add_invSucc_eq]⟩

theorem realLe_antisymm {x y : CauchyReal} (hxy : x ≤ᵣ y) (hyx : y ≤ᵣ x) : x ≈ᵣ y := fun k =>
  let ⟨N1, h1⟩ := hxy k
  let ⟨N2, h2⟩ := hyx k
  ⟨natMax N1 N2, fun n hn => by
    have hle1 := h1 n (Nat.le_trans (le_natMax_left N1 N2) hn)
    have hle2 := h2 n (Nat.le_trans (le_natMax_right N1 N2) hn)
    apply ratAbs_le_iff.mpr
    constructor
    · have htmp := cr_add_le_add_left hle2 (-y.seq n + -invSucc k)
      have hl : (-y.seq n + -invSucc k) + y.seq n = -invSucc k := by
        calc (-y.seq n + -invSucc k) + y.seq n
          _ = (-invSucc k + -y.seq n) + y.seq n := by rw [add_comm (-y.seq n)]
          _ = -invSucc k + (-y.seq n + y.seq n) := add_assoc _ _ _
          _ = -invSucc k + 0 := by rw [neg_add_cancel]
          _ = -invSucc k := add_zero _
      have hr : (-y.seq n + -invSucc k) + (x.seq n + invSucc k) = x.seq n - y.seq n := by
        calc (-y.seq n + -invSucc k) + (x.seq n + invSucc k)
          _ = (-y.seq n + x.seq n) + (-invSucc k + invSucc k) := add_add_add_comm _ _ _ _
          _ = (-y.seq n + x.seq n) + 0 := by rw [neg_add_cancel]
          _ = -y.seq n + x.seq n := add_zero _
          _ = x.seq n - y.seq n := by rw [add_comm, ← sub_eq_add_neg]
      rw [hl, hr] at htmp
      exact htmp
    · have htmp := cr_add_le_add_left hle1 (-y.seq n)
      rw [add_comm (-y.seq n) (x.seq n), ← sub_eq_add_neg,
          ← add_assoc, neg_add_cancel, zero_add] at htmp
      exact htmp⟩

theorem realLe_of_equiv {x y : CauchyReal} (h : x ≈ᵣ y) : x ≤ᵣ y := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => by
    have hb := (ratAbs_le_iff.mp (hN n hn)).2
    have htmp := cr_add_le_add_left hb (y.seq n)
    rw [add_comm (y.seq n) (x.seq n - y.seq n), sub_add_cancel] at htmp
    exact htmp⟩

theorem realLe_congr {x₁ x₂ y₁ y₂ : CauchyReal}
    (hx : x₁ ≈ᵣ x₂) (hy : y₁ ≈ᵣ y₂) (hle : x₁ ≤ᵣ y₁) : x₂ ≤ᵣ y₂ :=
  realLe_trans (realLe_of_equiv (realEquiv_symm hx))
    (realLe_trans hle (realLe_of_equiv hy))

/-- Representation-extensional upper-bound comparison: if `x ≈ᵣ y`, any rational upper bound
    on `x` is also an upper bound on `y`, independent of representation bounds `realBound x` vs
    `realBound y`. -/
theorem realLe_bound_congr {x y : CauchyReal} (hx : x ≈ᵣ y) {b : FieldLeanRat}
    (hxb : x ≤ᵣ realOfRat b) : y ≤ᵣ realOfRat b :=
  realLe_congr hx (realEquiv_refl (realOfRat b)) hxb

theorem realOfRat_le_iff (p q : FieldLeanRat) :
    realOfRat p ≤ᵣ realOfRat q ↔ p ≤ q := by
  constructor
  · intro h
    cases OrderedField.lt_trichotomy p q with
    | inl hlt => exact le_of_lt hlt
    | inr hor =>
      cases hor with
      | inl heq => rw [heq]; exact le_refl q
      | inr hgt =>
        have hpos : 0 < p - q := by
          have h1 := OrderedField.add_lt_add_left hgt (-q)
          rw [neg_add_cancel, add_comm (-q) p, ← sub_eq_add_neg] at h1
          exact h1
        let ⟨B, hB⟩ := rat_archimedean (inv (p - q))
        let ⟨N, hN⟩ := h (B + 1)
        have hle : p ≤ q + invSucc (B + 1) := hN N (Nat.le_refl N)
        have hsub : p - q ≤ invSucc (B + 1) := by
          have htmp := cr_add_le_add_left hle (-q)
          rw [add_comm (-q) p, ← sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add] at htmp
          exact htmp
        have hlt_inv : inv (p - q) < ratNatCast (B + 2) := by
          have h1 : ratNatCast (B + 1) < ratNatCast (B + 2) := by
            rw [ratNatCast_succ]
            have htmp := OrderedField.add_lt_add_left OrderedField.zero_lt_one (ratNatCast (B + 1))
            rw [OrderedField.add_zero] at htmp
            exact htmp
          exact cr_lt_of_le_of_lt (cr_le_trans (le_ratAbs_self _) hB) h1
        have hinv_lt : invSucc (B + 1) < p - q := by
          rw [invSucc_eq_inv]
          have h1 := cr_inv_le_inv (inv_pos hpos) (le_of_lt hlt_inv)
          rw [cr_inv_inv (ne_of_gt hpos)] at h1
          cases (le_iff_lt_or_eq (inv (ratNatCast (B + 2))) (p - q)).mp h1 with
          | inl hlt => exact hlt
          | inr heq =>
            have heq' : ratNatCast (B + 2) = inv (p - q) := by
              have := congrArg inv heq
              rw [cr_inv_inv (ratNatCast_ne_zero (B + 1))] at this
              exact this
            exact False.elim (OrderedField.lt_irrefl _ (heq' ▸ hlt_inv))
        exact False.elim (OrderedField.lt_irrefl _ (cr_lt_of_lt_of_le hinv_lt hsub))
  · intro h k
    exact ⟨0, fun _ _ => cr_le_trans h (by
      have := cr_add_le_add_left (invSucc_nonneg k) q
      rw [add_zero] at this
      exact this)⟩

def realZero_lt_one : realZero <ᵣ realOne :=
  ⟨0, 0, fun _ _ => by
    show invSucc 0 ≤ 1 + (-0)
    rw [neg_zero, add_zero, invSucc_eq_inv, ratNatCast_one, cr_inv_one]
    exact le_refl 1⟩

theorem realLt_irrefl {x : CauchyReal} (h : x <ᵣ x) : False := by
  have hb : invSucc h.idx ≤ x.seq h.start + -(x.seq h.start) := h.bound h.start (Nat.le_refl _)
  rw [add_neg_cancel] at hb
  exact cr_not_lt_of_le hb (invSucc_pos h.idx)

def realLt_trans {x y z : CauchyReal} (hxy : x <ᵣ y) (hyz : y <ᵣ z) : x <ᵣ z :=
  ⟨hxy.idx, natMax hxy.start hyz.start, fun n hn => by
    have h1 : invSucc hxy.idx ≤ y.seq n + -(x.seq n) :=
      hxy.bound n (Nat.le_trans (le_natMax_left _ _) hn)
    have h2 : invSucc hyz.idx ≤ z.seq n + -(y.seq n) :=
      hyz.bound n (Nat.le_trans (le_natMax_right _ _) hn)
    have h2_nn : 0 ≤ z.seq n + -(y.seq n) := cr_le_trans (invSucc_nonneg hyz.idx) h2
    have hsum : invSucc hxy.idx + 0 ≤ (z.seq n + -(y.seq n)) + (y.seq n + -(x.seq n)) := by
      rw [add_comm (invSucc hxy.idx) 0]
      exact cr_add_le_add h2_nn h1
    rw [add_zero] at hsum
    have heq : (z.seq n + -(y.seq n)) + (y.seq n + -(x.seq n)) = z.seq n + -(x.seq n) := by
      calc (z.seq n + -(y.seq n)) + (y.seq n + -(x.seq n))
        _ = z.seq n + (-(y.seq n) + (y.seq n + -(x.seq n))) := add_assoc _ _ _
        _ = z.seq n + ((-(y.seq n) + y.seq n) + -(x.seq n)) := by rw [← add_assoc (-(y.seq n))]
        _ = z.seq n + (0 + -(x.seq n)) := by rw [neg_add_cancel]
        _ = z.seq n + -(x.seq n) := by rw [zero_add]
    rw [heq] at hsum
    exact hsum⟩

theorem realAdd_le_add {x₁ y₁ x₂ y₂ : CauchyReal} (h1 : x₁ ≤ᵣ y₁) (h2 : x₂ ≤ᵣ y₂) :
    realAdd x₁ x₂ ≤ᵣ realAdd y₁ y₂ := fun k =>
  let ⟨N1, hN1⟩ := h1 (2 * k + 1)
  let ⟨N2, hN2⟩ := h2 (2 * k + 1)
  ⟨natMax N1 N2, fun n hn => by
    show x₁.seq n + x₂.seq n ≤ (y₁.seq n + y₂.seq n) + invSucc k
    rw [← invSucc_add_invSucc_eq k, ← add_add_add_comm]
    exact cr_add_le_add
      (hN1 n (Nat.le_trans (le_natMax_left N1 N2) hn))
      (hN2 n (Nat.le_trans (le_natMax_right N1 N2) hn))⟩

def realMul_pos {x y : CauchyReal} (hx : RealPos x) (hy : RealPos y) :
    RealPos (realMul x y) :=
  ⟨(hx.idx + 1) * (hy.idx + 1) - 1, natMax hx.start hy.start, fun n hn => by
    show invSucc ((hx.idx + 1) * (hy.idx + 1) - 1) ≤ x.seq n * y.seq n
    rw [← invSucc_mul_invSucc hx.idx hy.idx]
    exact cr_mul_le_mul
      (hx.bound n (Nat.le_trans (le_natMax_left _ _) hn))
      (hy.bound n (Nat.le_trans (le_natMax_right _ _) hn))
      (invSucc_nonneg hx.idx)
      (cr_le_trans (invSucc_nonneg hy.idx) (hy.bound n (Nat.le_trans (le_natMax_right _ _) hn)))⟩

theorem realSq_nonneg (x : CauchyReal) : realZero ≤ᵣ realMul x x := fun k =>
  ⟨0, fun n _ => by
    show 0 ≤ x.seq n * x.seq n + invSucc k
    exact add_nonneg (sq_nonneg (x.seq n)) (invSucc_nonneg k)⟩

def realPos_of_rat_pos {q : FieldLeanRat} (hq : 0 < q) : RealPos (realOfRat q) :=
  let ⟨B, hB⟩ := rat_archimedean (inv q)
  ⟨B, 0, fun _ _ => by
    show invSucc B ≤ q
    rw [invSucc_eq_inv]
    have hinv_le : inv q ≤ ratNatCast (B + 1) := cr_le_trans (le_ratAbs_self _) hB
    have h1 := cr_inv_le_inv (inv_pos hq) hinv_le
    rw [cr_inv_inv (ne_of_gt hq)] at h1
    exact h1⟩

/-! ### Constructive Multiplicative Inverse `realInv` -/

private def invScale (hx_idx k : Nat) : Nat :=
  (hx_idx + 1) * (hx_idx + 1) * (k + 1) - 1

def realInvPos (x : CauchyReal) (hx : RealPos x) : CauchyReal where
  seq := fun n => inv (x.seq (natMax hx.start n))
  mod := fun k => natMax hx.start (x.mod (invScale hx.idx k))
  cauchy := fun k m n hm hn => by
    have hsm : hx.start ≤ natMax hx.start m := le_natMax_left hx.start m
    have hsn : hx.start ≤ natMax hx.start n := le_natMax_left hx.start n
    have hcm : x.mod (invScale hx.idx k) ≤ natMax hx.start m :=
      Nat.le_trans (Nat.le_trans (le_natMax_right _ _) hm) (le_natMax_right _ _)
    have hcn : x.mod (invScale hx.idx k) ≤ natMax hx.start n :=
      Nat.le_trans (Nat.le_trans (le_natMax_right _ _) hn) (le_natMax_right _ _)
    have hxm_lb : invSucc hx.idx ≤ x.seq (natMax hx.start m) := hx.bound _ hsm
    have hxn_lb : invSucc hx.idx ≤ x.seq (natMax hx.start n) := hx.bound _ hsn
    have hxm_pos : 0 < x.seq (natMax hx.start m) := cr_lt_of_lt_of_le (invSucc_pos _) hxm_lb
    have hxn_pos : 0 < x.seq (natMax hx.start n) := cr_lt_of_lt_of_le (invSucc_pos _) hxn_lb
    have hdiff : inv (x.seq (natMax hx.start m)) - inv (x.seq (natMax hx.start n)) =
        (x.seq (natMax hx.start n) - x.seq (natMax hx.start m)) *
        (inv (x.seq (natMax hx.start m)) * inv (x.seq (natMax hx.start n))) := by
      rw [sub_mul,
          mul_comm (inv (x.seq (natMax hx.start m))) (inv (x.seq (natMax hx.start n))),
          ← mul_assoc, mul_inv_cancel (ne_of_gt hxn_pos), one_mul,
          mul_comm (inv (x.seq (natMax hx.start n))) (inv (x.seq (natMax hx.start m))),
          ← mul_assoc, mul_inv_cancel (ne_of_gt hxm_pos), one_mul]
    have him_le : inv (x.seq (natMax hx.start m)) ≤ ratNatCast (hx.idx + 1) := by
      have h1 := cr_inv_le_inv (invSucc_pos hx.idx) hxm_lb
      rw [invSucc_eq_inv, cr_inv_inv (ratNatCast_ne_zero hx.idx)] at h1
      exact h1
    have hin_le : inv (x.seq (natMax hx.start n)) ≤ ratNatCast (hx.idx + 1) := by
      have h1 := cr_inv_le_inv (invSucc_pos hx.idx) hxn_lb
      rw [invSucc_eq_inv, cr_inv_inv (ratNatCast_ne_zero hx.idx)] at h1
      exact h1
    let M := (hx.idx + 1) * (hx.idx + 1)
    have hM_pos : 0 < M := _root_.AxiomaticCircuits.m192s17_nat_mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hM_pred : (M - 1) + 1 = M := _root_.AxiomaticCircuits.nat_sub_add_cancel hM_pos
    rw [hdiff, ratAbs_mul, ratAbs_mul,
        ratAbs_of_nonneg (le_of_lt (inv_pos hxm_pos)),
        ratAbs_of_nonneg (le_of_lt (inv_pos hxn_pos))]
    calc ratAbs (x.seq (natMax hx.start n) - x.seq (natMax hx.start m)) *
         (inv (x.seq (natMax hx.start m)) * inv (x.seq (natMax hx.start n)))
      _ ≤ invSucc (invScale hx.idx k) * (ratNatCast (hx.idx + 1) * ratNatCast (hx.idx + 1)) :=
          cr_mul_le_mul
            (x.cauchy _ _ _ hcn hcm)
            (cr_mul_le_mul him_le hin_le (le_of_lt (inv_pos hxm_pos)) (ratNatCast_nonneg _))
            (ratAbs_nonneg _)
            (mul_nonneg (ratNatCast_nonneg _) (ratNatCast_nonneg _))
      _ = ratNatCast M * invSucc (M * (k + 1) - 1) := by
          rw [mul_comm, ← ratNatCast_mul]
          rfl
      _ = ratNatCast ((M - 1) + 1) * invSucc (((M - 1) + 1) * (k + 1) - 1) := by
          rw [hM_pred]
      _ = invSucc k := invSucc_mul_eq

def realInv (x : CauchyReal) (hx : RealApartZero x) : CauchyReal :=
  match hx with
  | Sum.inl hp => realInvPos x hp
  | Sum.inr hn => realNeg (realInvPos (realNeg x) hn)

theorem realMul_invPos_cancel (x : CauchyReal) (hx : RealPos x) :
    realMul x (realInvPos x hx) ≈ᵣ realOne := fun k =>
  ⟨hx.start, fun n hn => by
    have hmax : natMax hx.start n = n := by
      unfold natMax
      cases Nat.decLe hx.start n with
      | isTrue _ => rfl
      | isFalse h => exact False.elim (h hn)
    have hpos : 0 < x.seq n := cr_lt_of_lt_of_le (invSucc_pos hx.idx) (hx.bound n hn)
    show ratAbs (x.seq n * inv (x.seq (natMax hx.start n)) - 1) ≤ invSucc k
    rw [hmax, mul_inv_cancel (ne_of_gt hpos), sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

theorem realMul_inv_cancel (x : CauchyReal) (hx : RealApartZero x) :
    realMul x (realInv x hx) ≈ᵣ realOne := by
  cases hx with
  | inl hp => exact realMul_invPos_cancel x hp
  | inr hn =>
    have h1 := realMul_invPos_cancel (realNeg x) hn
    intro k
    let ⟨N, hN⟩ := h1 k
    refine ⟨N, fun n hge => ?_⟩
    show ratAbs (x.seq n * -(inv (-(x.seq (natMax hn.start n)))) - 1) ≤ invSucc k
    have heq : x.seq n * -(inv (-(x.seq (natMax hn.start n)))) =
        -(x.seq n) * inv (-(x.seq (natMax hn.start n))) := by
      rw [mul_neg, neg_mul]
    rw [heq]
    exact hN n hge

/-! ## Section 4: Cauchy Completeness (`realLim`) & Constructive Square Root (`realSqrt`) -/

/-- A sequence of constructive reals `f : Nat → CauchyReal` with computable modulus `M`. -/
def RealCauchySeq (f : Nat → CauchyReal) (M : Nat → Nat) : Prop :=
  ∀ (k p q : Nat), M k ≤ p → M k ≤ q →
    realSub (f p) (f q) ≤ᵣ realOfRat (invSucc k) ∧
    realSub (f q) (f p) ≤ᵣ realOfRat (invSucc k)

/-- Diagonal Cauchy limit of a constructively Cauchy sequence of reals. -/
def realLim (f : Nat → CauchyReal) (M : Nat → Nat) (hf : RealCauchySeq f M) : CauchyReal where
  seq := fun n => (f n).seq ((f n).mod (2 * n + 1))
  mod := fun k => natMax (M (4 * k + 3)) (4 * k + 3)
  cauchy := fun k m n hm hn => by
    have hm_M : M (4 * k + 3) ≤ m := Nat.le_trans (le_natMax_left _ _) hm
    have hn_M : M (4 * k + 3) ≤ n := Nat.le_trans (le_natMax_left _ _) hn
    have hm_k : 4 * k + 3 ≤ m := Nat.le_trans (le_natMax_right _ _) hm
    have hn_k : 4 * k + 3 ≤ n := Nat.le_trans (le_natMax_right _ _) hn
    have h2m : 4 * k + 3 ≤ 2 * m + 1 :=
      Nat.le_trans hm_k (by
        rw [Nat.two_mul]
        exact Nat.le_trans (Nat.le_add_right m m) (Nat.le_succ _))
    have h2n : 4 * k + 3 ≤ 2 * n + 1 :=
      Nat.le_trans hn_k (by
        rw [Nat.two_mul]
        exact Nat.le_trans (Nat.le_add_right n n) (Nat.le_succ _))
    have hpair := hf (4 * k + 3) m n hm_M hn_M
    let ⟨N1, hN1⟩ := hpair.1 (4 * k + 3)
    let ⟨N2, hN2⟩ := hpair.2 (4 * k + 3)
    let r := natMax4 N1 N2 ((f m).mod (2 * m + 1)) ((f n).mod (2 * n + 1))
    have hmr : ratAbs ((f m).seq ((f m).mod (2 * m + 1)) - (f m).seq r) ≤ invSucc (4 * k + 3) :=
      cr_le_trans ((f m).cauchy _ _ r (Nat.le_refl _) (le_natMax4_3 _ _ _ _)) (invSucc_le_invSucc h2m)
    have hrn' : ratAbs ((f n).seq r - (f n).seq ((f n).mod (2 * n + 1))) ≤ invSucc (4 * k + 3) :=
      cr_le_trans ((f n).cauchy _ r _ (le_natMax4_4 _ _ _ _) (Nat.le_refl _)) (invSucc_le_invSucc h2n)
    have hmid : ratAbs ((f m).seq r - (f n).seq r) ≤ invSucc (4 * k + 3) + invSucc (4 * k + 3) := by
      have ha : (f m).seq r + -((f n).seq r) ≤ invSucc (4 * k + 3) + invSucc (4 * k + 3) :=
        hN1 r (le_natMax4_1 _ _ _ _)
      have hb : (f n).seq r + -((f m).seq r) ≤ invSucc (4 * k + 3) + invSucc (4 * k + 3) :=
        hN2 r (le_natMax4_2 _ _ _ _)
      apply ratAbs_le_iff.mpr
      constructor
      · rw [sub_eq_add_neg]
        have htmp := cr_neg_le_neg hb
        rw [neg_add ((f n).seq r), neg_neg, add_comm (-((f n).seq r))] at htmp
        exact htmp
      · rw [sub_eq_add_neg]; exact ha
    calc ratAbs ((f m).seq ((f m).mod (2 * m + 1)) - (f n).seq ((f n).mod (2 * n + 1)))
      _ ≤ ratAbs ((f m).seq ((f m).mod (2 * m + 1)) - (f m).seq r) +
          ratAbs ((f m).seq r - (f n).seq ((f n).mod (2 * n + 1))) := ratAbs_sub_le _ _ _
      _ ≤ ratAbs ((f m).seq ((f m).mod (2 * m + 1)) - (f m).seq r) +
          (ratAbs ((f m).seq r - (f n).seq r) +
           ratAbs ((f n).seq r - (f n).seq ((f n).mod (2 * n + 1)))) :=
          cr_add_le_add (le_refl _) (ratAbs_sub_le _ _ _)
      _ ≤ invSucc (4 * k + 3) +
          ((invSucc (4 * k + 3) + invSucc (4 * k + 3)) + invSucc (4 * k + 3)) :=
          cr_add_le_add hmr (cr_add_le_add hmid hrn')
      _ = invSucc (4 * k + 3) + invSucc (4 * k + 3) + invSucc (4 * k + 3) + invSucc (4 * k + 3) := by
          rw [← add_assoc, ← add_assoc]
      _ = invSucc k := invSucc_add4_eq k

theorem realLim_tendsto (f : Nat → CauchyReal) (M : Nat → Nat) (hf : RealCauchySeq f M) :
    ∀ k : Nat, ∀ p : Nat, natMax (M (4 * k + 3)) (4 * k + 3) ≤ p →
      realSub (f p) (realLim f M hf) ≤ᵣ realOfRat (invSucc k) ∧
      realSub (realLim f M hf) (f p) ≤ᵣ realOfRat (invSucc k) := by
  intro k p hp
  have hp_M : M (4 * k + 3) ≤ p := Nat.le_trans (le_natMax_left _ _) hp
  have hp_k : 4 * k + 3 ≤ p := Nat.le_trans (le_natMax_right _ _) hp
  have h2p : 4 * k + 3 ≤ 2 * p + 1 :=
    Nat.le_trans hp_k (by rw [Nat.two_mul]; exact Nat.le_trans (Nat.le_add_right p p) (Nat.le_succ _))
  let L := realLim f M hf
  have hstep : ∀ (j : Nat), ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ratAbs ((f p).seq n - L.seq n) ≤ invSucc k + invSucc j := by
    intro j
    let N := natMax3 (M (4 * k + 3)) (4 * k + 3) ((f p).mod (2 * j + 1))
    refine ⟨N, fun n hn => ?_⟩
    have hn_M : M (4 * k + 3) ≤ n := Nat.le_trans (le_natMax3_1 _ _ _) hn
    have hn_k : 4 * k + 3 ≤ n := Nat.le_trans (le_natMax3_2 _ _ _) hn
    have hn_fp : (f p).mod (2 * j + 1) ≤ n := Nat.le_trans (le_natMax3_3 _ _ _) hn
    have h2n : 4 * k + 3 ≤ 2 * n + 1 :=
      Nat.le_trans hn_k (by rw [Nat.two_mul]; exact Nat.le_trans (Nat.le_add_right n n) (Nat.le_succ _))
    let ⟨N1, hN1⟩ := (hf (4 * k + 3) p n hp_M hn_M).1 (4 * k + 3)
    let ⟨N2, hN2⟩ := (hf (4 * k + 3) p n hp_M hn_M).2 (4 * k + 3)
    let r := natMax4 N1 N2 (natMax n ((f p).mod (2 * j + 1))) ((f n).mod (2 * n + 1))
    have hfp_r : (f p).mod (2 * j + 1) ≤ r :=
      Nat.le_trans (le_natMax_right n _) (le_natMax4_3 _ _ _ _)
    have h1 : ratAbs ((f p).seq n - (f p).seq r) ≤ invSucc (2 * j + 1) :=
      (f p).cauchy (2 * j + 1) n r hn_fp hfp_r
    have h2 : ratAbs ((f p).seq r - (f n).seq r) ≤ invSucc (4 * k + 3) + invSucc (4 * k + 3) := by
      have ha : (f p).seq r + -((f n).seq r) ≤ invSucc (4 * k + 3) + invSucc (4 * k + 3) :=
        hN1 r (le_natMax4_1 _ _ _ _)
      have hb : (f n).seq r + -((f p).seq r) ≤ invSucc (4 * k + 3) + invSucc (4 * k + 3) :=
        hN2 r (le_natMax4_2 _ _ _ _)
      apply ratAbs_le_iff.mpr
      constructor
      · rw [sub_eq_add_neg]
        have htmp := cr_neg_le_neg hb
        rw [neg_add ((f n).seq r), neg_neg, add_comm (-((f n).seq r))] at htmp
        exact htmp
      · rw [sub_eq_add_neg]; exact ha
    have h3 : ratAbs ((f n).seq r - L.seq n) ≤ invSucc (4 * k + 3) :=
      cr_le_trans ((f n).cauchy (2 * n + 1) r ((f n).mod (2 * n + 1))
                    (le_natMax4_4 _ _ _ _) (Nat.le_refl _))
                  (invSucc_le_invSucc h2n)
    have h4 : invSucc (2 * j + 1) ≤ invSucc j :=
      invSucc_le_invSucc (by rw [Nat.two_mul]; exact Nat.le_trans (Nat.le_add_right j j) (Nat.le_succ _))
    have hsum_k : invSucc (4 * k + 3) + invSucc (4 * k + 3) + invSucc (4 * k + 3) ≤ invSucc k := by
      rw [← invSucc_add4_eq k]
      have := cr_add_le_add_left (invSucc_nonneg (4 * k + 3))
                (invSucc (4 * k + 3) + invSucc (4 * k + 3) + invSucc (4 * k + 3))
      rw [add_zero] at this
      exact this
    calc ratAbs ((f p).seq n - L.seq n)
      _ ≤ ratAbs ((f p).seq n - (f p).seq r) + ratAbs ((f p).seq r - L.seq n) := ratAbs_sub_le _ _ _
      _ ≤ ratAbs ((f p).seq n - (f p).seq r) +
          (ratAbs ((f p).seq r - (f n).seq r) + ratAbs ((f n).seq r - L.seq n)) :=
          cr_add_le_add (le_refl _) (ratAbs_sub_le _ _ _)
      _ ≤ invSucc (2 * j + 1) +
          ((invSucc (4 * k + 3) + invSucc (4 * k + 3)) + invSucc (4 * k + 3)) :=
          cr_add_le_add h1 (cr_add_le_add h2 h3)
      _ ≤ invSucc j + invSucc k := cr_add_le_add h4 hsum_k
      _ = invSucc k + invSucc j := add_comm _ _
  constructor
  · intro j
    let ⟨N, hN⟩ := hstep j
    refine ⟨N, fun n hn => ?_⟩
    show (f p).seq n + -(L.seq n) ≤ invSucc k + invSucc j
    rw [← sub_eq_add_neg]
    exact (ratAbs_le_iff.mp (hN n hn)).2
  · intro j
    let ⟨N, hN⟩ := hstep j
    refine ⟨N, fun n hn => ?_⟩
    show L.seq n + -((f p).seq n) ≤ invSucc k + invSucc j
    rw [← sub_eq_add_neg]
    have h := hN n hn
    rw [ratAbs_sub_comm] at h
    exact (ratAbs_le_iff.mp h).2

/-! ### Constructive Real Square Root (`realSqrt`) via Bisection -/

private theorem cr_sq_diff_le {a b d : FieldLeanRat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hsq : ratAbs (a * a - b * b) ≤ d * d) : ratAbs (a - b) ≤ d := by
  have helper : ∀ {u v : FieldLeanRat}, 0 ≤ u → u ≤ v →
      v * v - u * u ≤ d * d → v - u ≤ d := by
    intro u v hu huv hvu
    have hdiff_nn : 0 ≤ v - u := cr_sub_nonneg_of_le huv
    have hle_sum : v - u ≤ v + u := by
      have htmp := cr_add_le_add_left (cr_add_le_add hu hu) (v - u)
      have hr : (v - u) + (u + u) = v + u := by
        rw [← add_assoc, sub_add_cancel]
      have hz : (0 : FieldLeanRat) + 0 = 0 := add_zero 0
      rw [hz, add_zero, hr] at htmp
      exact htmp
    have hsq_le : (v - u) * (v - u) ≤ d * d := by
      have hfac : (v - u) * (v + u) = v * v - u * u := by
        rw [sub_mul, mul_add, mul_add, mul_comm v u,
            sub_eq_add_neg, neg_add, ← add_assoc, add_assoc (v * v), add_neg_cancel, add_zero,
            ← sub_eq_add_neg]
      exact cr_le_trans (cr_mul_le_mul_of_nonneg_left hle_sum hdiff_nn) (hfac ▸ hvu)
    apply cr_le_of_not_lt
    intro hlt
    have h1 : d * d < (v - u) * d := by
      cases (le_iff_lt_or_eq 0 d).mp hd with
      | inl hd_pos =>
        rw [mul_comm d d, mul_comm (v - u) d]
        exact cr_mul_lt_mul_of_pos_left hlt hd_pos
      | inr hd0 =>
        rw [← hd0] at hlt hsq_le
        rw [mul_zero] at hsq_le
        exact False.elim (OrderedField.lt_irrefl 0
          (cr_lt_of_lt_of_le (OrderedField.mul_pos hlt hlt) hsq_le))
    have h2 : (v - u) * d < (v - u) * (v - u) :=
      cr_mul_lt_mul_of_pos_left hlt (cr_lt_of_le_of_lt hd hlt)
    exact cr_not_lt_of_le hsq_le (OrderedField.lt_trans h1 h2)
  cases OrderedField.lt_trichotomy a b with
  | inl hlt =>
    rw [ratAbs_sub_comm, ratAbs_of_nonneg (cr_sub_nonneg_of_le (le_of_lt hlt))]
    have h := (ratAbs_le_iff.mp hsq).1
    have hvu : b * b - a * a ≤ d * d := by
      have htmp := cr_neg_le_neg h
      rw [neg_neg, neg_sub] at htmp
      exact htmp
    exact helper ha (le_of_lt hlt) hvu
  | inr hor =>
    cases hor with
    | inl heq => rw [heq, sub_self, ratAbs_zero]; exact hd
    | inr hgt =>
      rw [ratAbs_of_nonneg (cr_sub_nonneg_of_le (le_of_lt hgt))]
      exact helper hb (le_of_lt hgt) (ratAbs_le_iff.mp hsq).2

/-- One step of constructive bisection for `√t`. -/
def bisectStep (t lo hi : FieldLeanRat) : FieldLeanRat × FieldLeanRat :=
  let mid := (lo + hi) / 2
  match instDecidableLeFieldLeanRat (mid * mid) t with
  | isTrue _ => (mid, hi)
  | isFalse _ => (lo, mid)

/-- `n` steps of constructive bisection for `√t` starting on `[lo, hi]`. -/
def bisect (t lo hi : FieldLeanRat) : Nat → FieldLeanRat × FieldLeanRat
  | 0 => (lo, hi)
  | n + 1 =>
    let p := bisect t lo hi n
    bisectStep t p.1 p.2

private theorem bisect_invariant (t lo hi : FieldLeanRat)
    (hlo_nn : 0 ≤ lo) (hlo_le : lo ≤ hi)
    (hlo_sq : lo * lo ≤ t) (hhi_sq : t ≤ hi * hi) :
    ∀ n : Nat,
      0 ≤ (bisect t lo hi n).1 ∧
      (bisect t lo hi n).1 ≤ (bisect t lo hi n).2 ∧
      (bisect t lo hi n).2 ≤ hi ∧
      (bisect t lo hi n).1 * (bisect t lo hi n).1 ≤ t ∧
      t ≤ (bisect t lo hi n).2 * (bisect t lo hi n).2 ∧
      (bisect t lo hi n).2 - (bisect t lo hi n).1 =
        (hi - lo) * inv (ratNatCast (2 ^ n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨hlo_nn, hlo_le, le_refl hi, hlo_sq, hhi_sq, ?_⟩
    show hi - lo = (hi - lo) * inv (ratNatCast 1)
    rw [ratNatCast_one, cr_inv_one, mul_one]
  | succ n ih =>
    let p := bisect t lo hi n
    have hp_nn : 0 ≤ p.1 := ih.1
    have hp_le : p.1 ≤ p.2 := ih.2.1
    have hp_hi_le : p.2 ≤ hi := ih.2.2.1
    have hp_lo : p.1 * p.1 ≤ t := ih.2.2.2.1
    have hp_hi : t ≤ p.2 * p.2 := ih.2.2.2.2.1
    have hp_gap : p.2 - p.1 = (hi - lo) * inv (ratNatCast (2 ^ n)) := ih.2.2.2.2.2
    let mid := (p.1 + p.2) / 2
    have h2pos : (0 : FieldLeanRat) < 2 := two_pos
    have h2ne : (2 : FieldLeanRat) ≠ 0 := two_ne_zero
    have hlo_mid : p.1 ≤ mid := by
      show p.1 ≤ (p.1 + p.2) * inv 2
      have h := cr_mul_le_mul_of_nonneg_right (cr_add_le_add_left hp_le p.1) (le_of_lt (inv_pos h2pos))
      have hl : (p.1 + p.1) * inv 2 = p.1 := by
        conv => lhs; arg 1; rw [← one_mul p.1]
        rw [← add_mul, ← cr_two_eq_one_add_one, mul_comm (2 : FieldLeanRat) p.1, mul_assoc,
            mul_inv_cancel h2ne, mul_one]
      rw [hl] at h
      exact h
    have hmid_hi : mid ≤ p.2 := by
      show (p.1 + p.2) * inv 2 ≤ p.2
      have h := cr_mul_le_mul_of_nonneg_right (cr_add_le_add_left hp_le p.2) (le_of_lt (inv_pos h2pos))
      rw [add_comm p.2 p.1] at h
      have hr : (p.2 + p.2) * inv 2 = p.2 := by
        conv => lhs; arg 1; rw [← one_mul p.2]
        rw [← add_mul, ← cr_two_eq_one_add_one, mul_comm (2 : FieldLeanRat) p.2, mul_assoc,
            mul_inv_cancel h2ne, mul_one]
      rw [hr] at h
      exact h
    have hhalf_eq : (p.2 - p.1) * inv 2 = (hi - lo) * inv (ratNatCast (2 ^ (n + 1))) := by
      rw [hp_gap, mul_assoc]
      congr 1
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := rfl
      have hpn_ne : ratNatCast (2 ^ n) ≠ 0 := by
        have hp : 0 < 2 ^ n := _root_.AxiomaticCircuits.ee_two_pow_pos n
        have : 2 ^ n = (2 ^ n - 1) + 1 := (_root_.AxiomaticCircuits.nat_sub_add_cancel hp).symm
        rw [this]; exact ratNatCast_ne_zero _
      have h2_eq : ratNatCast 2 = (2 : FieldLeanRat) := by
        rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_zero, zero_add, ← cr_two_eq_one_add_one]
      rw [hpow, ratNatCast_mul, h2_eq, cr_inv_mul_inv hpn_ne h2ne]
    have hhi_mid : p.2 - mid = (p.2 - p.1) * inv 2 := by
      show p.2 - (p.1 + p.2) * inv 2 = (p.2 - p.1) * inv 2
      have hp2 : p.2 = (p.2 + p.2) * inv 2 := by
        symm
        conv => lhs; arg 1; rw [← one_mul p.2]
        rw [← add_mul, ← cr_two_eq_one_add_one, mul_comm (2 : FieldLeanRat) p.2, mul_assoc,
            mul_inv_cancel h2ne, mul_one]
      conv => lhs; arg 1; rw [hp2]
      rw [← sub_mul]
      congr 1
      calc (p.2 + p.2) - (p.1 + p.2)
        _ = (p.2 + p.2) + (-(p.1) + -(p.2)) := by rw [sub_eq_add_neg, neg_add]
        _ = (p.2 + -(p.1)) + (p.2 + -(p.2)) := add_add_add_comm _ _ _ _
        _ = (p.2 + -(p.1)) + 0 := by rw [add_neg_cancel]
        _ = p.2 - p.1 := by rw [add_zero, ← sub_eq_add_neg]
    have hmid_lo : mid - p.1 = (p.2 - p.1) * inv 2 := by
      show (p.1 + p.2) * inv 2 - p.1 = (p.2 - p.1) * inv 2
      have hp1 : p.1 = (p.1 + p.1) * inv 2 := by
        symm
        conv => lhs; arg 1; rw [← one_mul p.1]
        rw [← add_mul, ← cr_two_eq_one_add_one, mul_comm (2 : FieldLeanRat) p.1, mul_assoc,
            mul_inv_cancel h2ne, mul_one]
      conv => lhs; arg 2; rw [hp1]
      rw [← sub_mul]
      congr 1
      calc (p.1 + p.2) - (p.1 + p.1)
        _ = (p.1 + p.2) + (-(p.1) + -(p.1)) := by rw [sub_eq_add_neg, neg_add]
        _ = (p.1 + -(p.1)) + (p.2 + -(p.1)) := add_add_add_comm _ _ _ _
        _ = 0 + (p.2 + -(p.1)) := by rw [add_neg_cancel]
        _ = p.2 - p.1 := by rw [zero_add, ← sub_eq_add_neg]
    change 0 ≤ (bisectStep t p.1 p.2).1 ∧
           (bisectStep t p.1 p.2).1 ≤ (bisectStep t p.1 p.2).2 ∧
           (bisectStep t p.1 p.2).2 ≤ hi ∧
           (bisectStep t p.1 p.2).1 * (bisectStep t p.1 p.2).1 ≤ t ∧
           t ≤ (bisectStep t p.1 p.2).2 * (bisectStep t p.1 p.2).2 ∧
           (bisectStep t p.1 p.2).2 - (bisectStep t p.1 p.2).1 =
             (hi - lo) * inv (ratNatCast (2 ^ (n + 1)))
    unfold bisectStep
    dsimp only []
    cases hdec : instDecidableLeFieldLeanRat (mid * mid) t with
    | isTrue hsq =>
      dsimp only []
      exact ⟨cr_le_trans hp_nn hlo_mid, hmid_hi, hp_hi_le, hsq, hp_hi, hhi_mid.trans hhalf_eq⟩
    | isFalse hnot =>
      dsimp only []
      have hsq_hi : t ≤ mid * mid := cr_le_of_not_lt (fun hlt => hnot (le_of_lt hlt))
      exact ⟨hp_nn, hlo_mid, cr_le_trans hmid_hi hp_hi_le, hp_lo, hsq_hi, hmid_lo.trans hhalf_eq⟩

private theorem bisect_sq_error (t B : FieldLeanRat) (Bn : Nat)
    (hB_eq : B = ratNatCast Bn) (hBn_pos : 0 < Bn)
    (ht_nn : 0 ≤ t) (ht_le : t ≤ B * B) (n : Nat) :
    ratAbs ((bisect t 0 B (2 * Bn * Bn * (n + 1))).1 *
            (bisect t 0 B (2 * Bn * Bn * (n + 1))).1 - t) ≤ invSucc n := by
  let m := 2 * Bn * Bn * (n + 1)
  have hB_nn : 0 ≤ B := hB_eq ▸ ratNatCast_nonneg Bn
  have hinv := bisect_invariant t 0 B (le_refl 0) hB_nn (by rw [zero_mul]; exact ht_nn) ht_le m
  have hlo_le : (bisect t 0 B m).1 ≤ (bisect t 0 B m).2 := hinv.2.1
  have hhi_le_B : (bisect t 0 B m).2 ≤ B := hinv.2.2.1
  have hlo_sq : (bisect t 0 B m).1 * (bisect t 0 B m).1 ≤ t := hinv.2.2.2.1
  have hhi_sq : t ≤ (bisect t 0 B m).2 * (bisect t 0 B m).2 := hinv.2.2.2.2.1
  have hgap : (bisect t 0 B m).2 - (bisect t 0 B m).1 = B * inv (ratNatCast (2 ^ m)) := by
    have := hinv.2.2.2.2.2
    rw [sub_zero] at this
    exact this
  have hsum_le : (bisect t 0 B m).2 + (bisect t 0 B m).1 ≤ 2 * B := by
    have h2B : 2 * B = B + B := by rw [cr_two_eq_one_add_one, add_mul, one_mul]
    rw [h2B]
    exact cr_add_le_add hhi_le_B (cr_le_trans hlo_le hhi_le_B)
  have hsq_gap : t - (bisect t 0 B m).1 * (bisect t 0 B m).1 ≤
      (bisect t 0 B m).2 * (bisect t 0 B m).2 - (bisect t 0 B m).1 * (bisect t 0 B m).1 :=
    cr_add_le_add hhi_sq (le_refl _)
  rw [ratAbs_sub_comm, ratAbs_of_nonneg (cr_sub_nonneg_of_le hlo_sq)]
  have hfac : (bisect t 0 B m).2 * (bisect t 0 B m).2 -
      (bisect t 0 B m).1 * (bisect t 0 B m).1 =
      ((bisect t 0 B m).2 - (bisect t 0 B m).1) *
      ((bisect t 0 B m).2 + (bisect t 0 B m).1) := by
    rw [sub_mul, mul_add, mul_add, mul_comm (bisect t 0 B m).2 (bisect t 0 B m).1]
    rw [sub_eq_add_neg ((bisect t 0 B m).2 * (bisect t 0 B m).2 + _)]
    rw [neg_add ((bisect t 0 B m).1 * (bisect t 0 B m).2)]
    rw [← add_assoc, add_assoc ((bisect t 0 B m).2 * (bisect t 0 B m).2),
        add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have hpow_ge : m + 1 ≤ 2 ^ m := cr_nat_le_two_pow m
  have hinv_le : inv (ratNatCast (2 ^ m)) ≤ invSucc m := by
    rw [invSucc_eq_inv]
    exact cr_inv_le_inv (ratNatCast_pos m) (ratNatCast_le_mono hpow_ge)
  have hm_ge : 2 * Bn * Bn * (n + 1) ≤ m + 1 := Nat.le_succ m
  have hinv_le2 : invSucc m ≤ inv (ratNatCast (2 * Bn * Bn * (n + 1))) := by
    rw [invSucc_eq_inv]
    have hpos : 0 < 2 * Bn * Bn * (n + 1) :=
      _root_.AxiomaticCircuits.m192s17_nat_mul_pos (_root_.AxiomaticCircuits.m192s17_nat_mul_pos (_root_.AxiomaticCircuits.m192s17_nat_mul_pos (Nat.succ_pos 1) hBn_pos) hBn_pos) (Nat.succ_pos n)
    have hp : 2 * Bn * Bn * (n + 1) = (2 * Bn * Bn * (n + 1) - 1) + 1 :=
      (_root_.AxiomaticCircuits.nat_sub_add_cancel hpos).symm
    rw [hp]
    exact cr_inv_le_inv (ratNatCast_pos _) (ratNatCast_le_mono (hp ▸ hm_ge))
  have h2BB_ne : ratNatCast (2 * Bn * Bn) ≠ 0 := by
    have hpos : 0 < 2 * Bn * Bn :=
      _root_.AxiomaticCircuits.m192s17_nat_mul_pos (_root_.AxiomaticCircuits.m192s17_nat_mul_pos (Nat.succ_pos 1) hBn_pos) hBn_pos
    have : 2 * Bn * Bn = (2 * Bn * Bn - 1) + 1 := (_root_.AxiomaticCircuits.nat_sub_add_cancel hpos).symm
    rw [this]; exact ratNatCast_ne_zero _
  calc t - (bisect t 0 B m).1 * (bisect t 0 B m).1
    _ ≤ ((bisect t 0 B m).2 - (bisect t 0 B m).1) *
        ((bisect t 0 B m).2 + (bisect t 0 B m).1) := hfac ▸ hsq_gap
    _ ≤ (B * inv (ratNatCast (2 ^ m))) * (2 * B) :=
        cr_mul_le_mul (hgap ▸ le_refl _) hsum_le (cr_sub_nonneg_of_le hlo_le)
          (mul_nonneg (le_of_lt two_pos) hB_nn)
    _ ≤ (B * inv (ratNatCast (2 * Bn * Bn * (n + 1)))) * (2 * B) :=
        cr_mul_le_mul_of_nonneg_right
          (cr_mul_le_mul_of_nonneg_left (cr_le_trans hinv_le hinv_le2) hB_nn)
          (mul_nonneg (le_of_lt two_pos) hB_nn)
    _ = ratNatCast (2 * Bn * Bn) * (inv (ratNatCast (2 * Bn * Bn)) * invSucc n) := by
        rw [ratNatCast_mul, cr_inv_mul_inv h2BB_ne (ratNatCast_ne_zero n), invSucc_eq_inv,
            hB_eq, ratNatCast_mul, ratNatCast_mul]
        have h2 : ratNatCast 2 = (2 : FieldLeanRat) := by
          rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_zero, zero_add, ← cr_two_eq_one_add_one]
        rw [h2]
        rw [mul_assoc (ratNatCast Bn)]
        calc ratNatCast Bn * (inv (2 * ratNatCast Bn * ratNatCast Bn) * inv (ratNatCast (n + 1)) * (2 * ratNatCast Bn))
          _ = ratNatCast Bn * ((2 * ratNatCast Bn) * (inv (2 * ratNatCast Bn * ratNatCast Bn) * inv (ratNatCast (n + 1)))) := by
                rw [mul_comm (inv (2 * ratNatCast Bn * ratNatCast Bn) * inv (ratNatCast (n + 1))) (2 * ratNatCast Bn)]
          _ = (ratNatCast Bn * (2 * ratNatCast Bn)) * (inv (2 * ratNatCast Bn * ratNatCast Bn) * inv (ratNatCast (n + 1))) :=
                (mul_assoc _ _ _).symm
          _ = (2 * ratNatCast Bn * ratNatCast Bn) * (inv (2 * ratNatCast Bn * ratNatCast Bn) * inv (ratNatCast (n + 1))) := by
                rw [mul_comm (ratNatCast Bn) (2 * ratNatCast Bn)]
    _ = invSucc n := by
        rw [← mul_assoc, mul_inv_cancel h2BB_ne, one_mul]

private def sqrtBn (x : CauchyReal) : Nat := realBound x + 1
private def monoMod (m : Nat → Nat) : Nat → Nat
  | 0 => m 0
  | n + 1 => natMax (monoMod m n) (m (n + 1))

private theorem monoMod_ge (m : Nat → Nat) {j n : Nat} (h : j ≤ n) :
    m j ≤ monoMod m n := by
  induction n with
  | zero =>
    have : j = 0 := Nat.eq_zero_of_le_zero h
    rw [this]; exact Nat.le_refl _
  | succ n ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq =>
      rw [heq]; exact le_natMax_right _ _
    | inr hlt =>
      exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt)) (le_natMax_left _ _)

private def sqrtIdx (x : CauchyReal) (n : Nat) : Nat :=
  monoMod x.mod (3 * n + 2)
private def sqrtTarget (x : CauchyReal) (n : Nat) : FieldLeanRat :=
  ratMax 0 (x.seq (sqrtIdx x n))
private def sqrtSteps (x : CauchyReal) (n : Nat) : Nat :=
  2 * sqrtBn x * sqrtBn x * (3 * n + 2 + 1)

private theorem sqrtTarget_le_sq (x : CauchyReal) (n : Nat) :
    sqrtTarget x n ≤ ratNatCast (sqrtBn x) * ratNatCast (sqrtBn x) := by
  have hBn_pos : 0 < sqrtBn x := Nat.succ_pos _
  have hB_ge1 : (1 : FieldLeanRat) ≤ ratNatCast (sqrtBn x) := by
    rw [← ratNatCast_one]
    exact ratNatCast_le_mono hBn_pos
  have hB_le_sq : ratNatCast (sqrtBn x) ≤ ratNatCast (sqrtBn x) * ratNatCast (sqrtBn x) := by
    have := cr_mul_le_mul_of_nonneg_left hB_ge1 (ratNatCast_nonneg (sqrtBn x))
    rw [mul_one] at this
    exact this
  apply ratMax_le_iff.mpr
  constructor
  · exact mul_nonneg (ratNatCast_nonneg (sqrtBn x)) (ratNatCast_nonneg (sqrtBn x))
  · have hb : ratAbs (x.seq (sqrtIdx x n)) ≤ ratNatCast (realBound x) :=
      realBound_spec x (sqrtIdx x n) (monoMod_ge x.mod (Nat.zero_le _))
    have hrb : ratNatCast (realBound x) ≤ ratNatCast (sqrtBn x) :=
      ratNatCast_le_mono (Nat.le_succ _)
    exact cr_le_trans (le_ratAbs_self _) (cr_le_trans hb (cr_le_trans hrb hB_le_sq))

private theorem sqrtIdx_diff_le (x : CauchyReal) (p q j : Nat)
    (hp : x.mod j ≤ sqrtIdx x p) (hq : x.mod j ≤ sqrtIdx x q) :
    ratAbs (sqrtTarget x p - sqrtTarget x q) ≤ invSucc j :=
  cr_le_trans (ratMax_zero_sub_le _ _) (x.cauchy j (sqrtIdx x p) (sqrtIdx x q) hp hq)

/-- Constructive real square root via bisection. -/
def realSqrt (x : CauchyReal) (_hx : realZero ≤ᵣ x) : CauchyReal where
  seq := fun n => (bisect (sqrtTarget x n) 0 (ratNatCast (sqrtBn x)) (sqrtSteps x n)).1
  mod := fun k => natMax (3 * (k + 1) * (k + 1) - 1) (x.mod (3 * (k + 1) * (k + 1) - 1))
  cauchy := fun k p q hp hq => by
    let Bn := sqrtBn x
    let j := 3 * (k + 1) * (k + 1) - 1
    have hBn_pos : 0 < Bn := Nat.succ_pos _
    have hp_j : j ≤ 3 * p + 2 :=
      Nat.le_trans (Nat.le_trans (le_natMax_left j _) hp)
        (Nat.le_trans (by rw [Nat.mul_comm 3 p]; exact Nat.le_mul_of_pos_right p (Nat.succ_pos 2))
                      (Nat.le_add_right _ 2))
    have hq_j : j ≤ 3 * q + 2 :=
      Nat.le_trans (Nat.le_trans (le_natMax_left j _) hq)
        (Nat.le_trans (by rw [Nat.mul_comm 3 q]; exact Nat.le_mul_of_pos_right q (Nat.succ_pos 2))
                      (Nat.le_add_right _ 2))
    have hp_mod : x.mod j ≤ sqrtIdx x p := monoMod_ge x.mod hp_j
    have hq_mod : x.mod j ≤ sqrtIdx x q := monoMod_ge x.mod hq_j
    have hsq_p := bisect_sq_error (sqrtTarget x p) (ratNatCast Bn) Bn rfl hBn_pos
                    (le_ratMax_left 0 _) (sqrtTarget_le_sq x p) (3 * p + 2)
    have hsq_q := bisect_sq_error (sqrtTarget x q) (ratNatCast Bn) Bn rfl hBn_pos
                    (le_ratMax_left 0 _) (sqrtTarget_le_sq x q) (3 * q + 2)
    have htpq : ratAbs (sqrtTarget x p - sqrtTarget x q) ≤ invSucc j :=
      sqrtIdx_diff_le x p q j hp_mod hq_mod
    have hsq_pq :
        ratAbs ((bisect (sqrtTarget x p) 0 (ratNatCast Bn) (sqrtSteps x p)).1 *
                (bisect (sqrtTarget x p) 0 (ratNatCast Bn) (sqrtSteps x p)).1 -
                (bisect (sqrtTarget x q) 0 (ratNatCast Bn) (sqrtSteps x q)).1 *
                (bisect (sqrtTarget x q) 0 (ratNatCast Bn) (sqrtSteps x q)).1) ≤
        invSucc k * invSucc k := by
      rw [invSucc_mul_invSucc]
      have hsum : invSucc (3 * p + 2) + invSucc j + invSucc (3 * q + 2) ≤
          invSucc ((k + 1) * (k + 1) - 1) := by
        have h3 := invSucc_add3_eq ((k + 1) * (k + 1) - 1)
        have hidx : 3 * ((k + 1) * (k + 1) - 1) + 2 = j := by
          have hkpos : 0 < (k + 1) * (k + 1) := _root_.AxiomaticCircuits.m192s17_nat_mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
          have hsub : (k + 1) * (k + 1) - 1 + 1 = (k + 1) * (k + 1) := _root_.AxiomaticCircuits.nat_sub_add_cancel hkpos
          have hma : ∀ a b c : Nat, a * b * c = a * (b * c) := fun a b c => by
            induction c with
            | zero => rfl
            | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]
          change 3 * ((k + 1) * (k + 1) - 1) + 2 = 3 * (k + 1) * (k + 1) - 1
          rw [hma, ← hsub, Nat.mul_succ]
          rfl
        rw [hidx] at h3
        rw [← h3]
        exact cr_add_le_add (cr_add_le_add (invSucc_le_invSucc hp_j) (le_refl _))
                            (invSucc_le_invSucc hq_j)
      calc ratAbs _
        _ ≤ ratAbs (_ - sqrtTarget x p) + ratAbs (sqrtTarget x p - _) := ratAbs_sub_le _ _ _
        _ ≤ ratAbs (_ - sqrtTarget x p) + (ratAbs (sqrtTarget x p - sqrtTarget x q) +
            ratAbs (sqrtTarget x q - _)) := cr_add_le_add (le_refl _) (ratAbs_sub_le _ _ _)
        _ ≤ invSucc (3 * p + 2) + (invSucc j + invSucc (3 * q + 2)) :=
            cr_add_le_add hsq_p (cr_add_le_add htpq (by rw [ratAbs_sub_comm]; exact hsq_q))
        _ = invSucc (3 * p + 2) + invSucc j + invSucc (3 * q + 2) := (add_assoc _ _ _).symm
        _ ≤ invSucc ((k + 1) * (k + 1) - 1) := hsum
    have hnn_p := (bisect_invariant (sqrtTarget x p) 0 (ratNatCast Bn) (le_refl 0)
                    (ratNatCast_nonneg Bn) (by rw [zero_mul]; exact le_ratMax_left 0 _)
                    (sqrtTarget_le_sq x p) (sqrtSteps x p)).1
    have hnn_q := (bisect_invariant (sqrtTarget x q) 0 (ratNatCast Bn) (le_refl 0)
                    (ratNatCast_nonneg Bn) (by rw [zero_mul]; exact le_ratMax_left 0 _)
                    (sqrtTarget_le_sq x q) (sqrtSteps x q)).1
    exact cr_sq_diff_le hnn_p hnn_q (invSucc_nonneg k) hsq_pq

theorem realSqrt_nonneg (x : CauchyReal) (hx : realZero ≤ᵣ x) :
    realZero ≤ᵣ realSqrt x hx := fun k =>
  ⟨0, fun n _ => by
    have hnn := (bisect_invariant (sqrtTarget x n) 0 (ratNatCast (sqrtBn x)) (le_refl 0)
                  (ratNatCast_nonneg (sqrtBn x)) (by rw [zero_mul]; exact le_ratMax_left 0 _)
                  (sqrtTarget_le_sq x n) (sqrtSteps x n)).1
    exact cr_le_trans hnn (by
      have := cr_add_le_add_left (invSucc_nonneg k) ((realSqrt x hx).seq n)
      rw [add_zero] at this
      exact this)⟩

theorem realSqrt_mul_self (x : CauchyReal) (hx : realZero ≤ᵣ x) :
    realMul (realSqrt x hx) (realSqrt x hx) ≈ᵣ x := fun k => by
  let ⟨Nneg, hNneg⟩ := hx (3 * k + 2)
  let N := natMax3 (3 * k + 2) Nneg (x.mod (3 * k + 2))
  refine ⟨N, fun n hn => ?_⟩
  have hn_k : 3 * k + 2 ≤ n := Nat.le_trans (le_natMax3_1 _ _ _) hn
  have hn_neg : Nneg ≤ n := Nat.le_trans (le_natMax3_2 _ _ _) hn
  have hn_mod : x.mod (3 * k + 2) ≤ n := Nat.le_trans (le_natMax3_3 _ _ _) hn
  have hsq := bisect_sq_error (sqrtTarget x n) (ratNatCast (sqrtBn x)) (sqrtBn x) rfl
                (Nat.succ_pos _) (le_ratMax_left 0 _) (sqrtTarget_le_sq x n) (3 * n + 2)
  have hsq' : ratAbs ((realSqrt x hx).seq n * (realSqrt x hx).seq n - sqrtTarget x n) ≤
      invSucc (3 * k + 2) :=
    cr_le_trans hsq (invSucc_le_invSucc (Nat.le_trans hn_k
      (Nat.le_trans (by rw [Nat.mul_comm 3 n]; exact Nat.le_mul_of_pos_right n (Nat.succ_pos 2))
                    (Nat.le_add_right _ 2))))
  have hmax_sub : ratAbs (sqrtTarget x n - x.seq n) ≤
      ratAbs (sqrtTarget x n - ratMax 0 (x.seq n)) + ratAbs (ratMax 0 (x.seq n) - x.seq n) :=
    ratAbs_sub_le _ _ _
  have h1 : ratAbs (sqrtTarget x n - ratMax 0 (x.seq n)) ≤ invSucc (3 * k + 2) :=
    cr_le_trans (ratMax_zero_sub_le _ _)
      (x.cauchy (3 * k + 2) (sqrtIdx x n) n
        (monoMod_ge x.mod (Nat.le_trans hn_k
          (Nat.le_trans (by rw [Nat.mul_comm 3 n]; exact Nat.le_mul_of_pos_right n (Nat.succ_pos 2))
                        (Nat.le_add_right _ 2))))
        hn_mod)
  have h2 : ratAbs (ratMax 0 (x.seq n) - x.seq n) ≤ invSucc (3 * k + 2) := by
    have hxn_lb : 0 ≤ x.seq n + invSucc (3 * k + 2) := hNneg n hn_neg
    apply ratAbs_le_iff.mpr
    constructor
    · have := cr_sub_nonneg_of_le (le_ratMax_right 0 (x.seq n))
      exact cr_le_trans (by
        have h := cr_neg_le_neg (invSucc_nonneg (3 * k + 2))
        rw [neg_zero] at h
        exact h) this
    · have hmax_le : ratMax 0 (x.seq n) ≤ x.seq n + invSucc (3 * k + 2) := by
        apply ratMax_le_iff.mpr
        constructor
        · exact hxn_lb
        · have h := cr_add_le_add_left (invSucc_nonneg (3 * k + 2)) (x.seq n)
          rw [add_zero] at h
          exact h
      have htmp := cr_add_le_add_left hmax_le (-(x.seq n))
      rw [add_comm (-(x.seq n)) (ratMax 0 (x.seq n)), ← sub_eq_add_neg,
          ← add_assoc, neg_add_cancel, zero_add] at htmp
      exact htmp
  calc ratAbs ((realSqrt x hx).seq n * (realSqrt x hx).seq n - x.seq n)
    _ ≤ ratAbs ((realSqrt x hx).seq n * (realSqrt x hx).seq n - sqrtTarget x n) +
        ratAbs (sqrtTarget x n - x.seq n) := ratAbs_sub_le _ _ _
    _ ≤ ratAbs ((realSqrt x hx).seq n * (realSqrt x hx).seq n - sqrtTarget x n) +
        (ratAbs (sqrtTarget x n - ratMax 0 (x.seq n)) + ratAbs (ratMax 0 (x.seq n) - x.seq n)) :=
        cr_add_le_add (le_refl _) hmax_sub
    _ ≤ invSucc (3 * k + 2) + (invSucc (3 * k + 2) + invSucc (3 * k + 2)) :=
        cr_add_le_add hsq' (cr_add_le_add h1 h2)
    _ = invSucc (3 * k + 2) + invSucc (3 * k + 2) + invSucc (3 * k + 2) := (add_assoc _ _ _).symm
    _ = invSucc k := invSucc_add3_eq k

/-- Constructive Pythagorean theorem on `CauchyReal` (bottom-up `h_pyth` with zero postulation!). -/
theorem realPyth_sq (G Omega : CauchyReal) :
    let sumSq := realAdd (realMul G G) (realMul Omega Omega)
    let hnn : realZero ≤ᵣ sumSq :=
      realLe_congr (realAdd_zero realZero) (realEquiv_refl sumSq)
        (realAdd_le_add (realSq_nonneg G) (realSq_nonneg Omega))
    let kappa := realSqrt sumSq hnn
    realMul kappa kappa ≈ᵣ sumSq :=
  realSqrt_mul_self _ _

/-! ## Logarithmic Binary Interval Bisection (`realSqrtFast`) -/

/-- Structurally recursive integer halving `⌊n / 2⌋` (zero axioms). -/
private def crDiv2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => crDiv2 n + 1

private theorem crDiv2_le_succ : ∀ n : Nat, crDiv2 (n + 1) ≤ n
  | 0 => Nat.le_refl 0
  | 1 => Nat.le_refl 1
  | n + 2 => by
    change crDiv2 (n + 1) + 1 ≤ n + 2
    exact Nat.succ_le_succ (Nat.le_trans (crDiv2_le_succ n) (Nat.le_succ n))

private theorem cr_le_two_mul_crDiv2_succ : ∀ n : Nat, n < 2 * (crDiv2 n + 1)
  | 0 => Nat.succ_pos 1
  | 1 => Nat.succ_lt_succ (Nat.succ_pos 0)
  | n + 2 => by
    change n + 2 < 2 * (crDiv2 n + 1 + 1)
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_right (cr_le_two_mul_crDiv2_succ n) 2

/-- Structurally recursive binary bit-length `⌈log₂(n + 1)⌉` using fuel `k` (zero axioms). -/
def natBitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 => natBitLenAux k (crDiv2 (n + 1)) + 1

/-- Binary bit-length of `n`: satisfies `n < 2 ^ natBitLen n` and `n ≤ 2 ^ natBitLen n`. -/
def natBitLen (n : Nat) : Nat := natBitLenAux n n

private theorem natBitLenAux_bound : ∀ (k n : Nat), n ≤ k → n < 2 ^ natBitLenAux k n
  | 0, 0, _ => Nat.succ_pos 0
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, _ => Nat.succ_pos 0
  | k + 1, n + 1, h => by
    have hhalf_le : crDiv2 (n + 1) ≤ k :=
      Nat.le_trans (crDiv2_le_succ n) (Nat.le_of_succ_le_succ h)
    have ih := natBitLenAux_bound k (crDiv2 (n + 1)) hhalf_le
    change n + 1 < 2 ^ (natBitLenAux k (crDiv2 (n + 1)) + 1)
    have hpow : 2 ^ (natBitLenAux k (crDiv2 (n + 1)) + 1) =
        2 ^ natBitLenAux k (crDiv2 (n + 1)) * 2 := rfl
    rw [hpow]
    have hstep : 2 * (crDiv2 (n + 1) + 1) ≤ 2 ^ natBitLenAux k (crDiv2 (n + 1)) * 2 := by
      rw [Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left 2 ih
    exact Nat.lt_of_lt_of_le (cr_le_two_mul_crDiv2_succ (n + 1)) hstep

theorem nat_lt_two_pow_bitLen (n : Nat) : n < 2 ^ natBitLen n :=
  natBitLenAux_bound n n (Nat.le_refl n)

theorem nat_le_two_pow_bitLen (n : Nat) : n ≤ 2 ^ natBitLen n :=
  Nat.le_of_lt (nat_lt_two_pow_bitLen n)


private theorem cr_two_pow_add : ∀ a b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | a, 0 => by rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | a, b + 1 => by
    rw [Nat.add_succ, Nat.pow_succ, cr_two_pow_add a b, Nat.pow_succ, _root_.FieldLean.Core.uNat_mul_assoc_aux]


private theorem cr_two_mul_sq_le_two_pow (Bn : Nat) :
    2 * Bn * Bn ≤ 2 ^ (2 * natBitLen Bn + 1) := by
  let L := natBitLen Bn
  have hB : Bn ≤ 2 ^ L := nat_le_two_pow_bitLen Bn
  have hsq : Bn * Bn ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hB hB
  have hpow : 2 ^ (2 * L + 1) = 2 * (2 ^ L * 2 ^ L) := by
    have h2L : 2 * L = L + L := by rw [Nat.succ_mul, Nat.one_mul]
    rw [h2L, Nat.pow_succ, cr_two_pow_add L L, Nat.mul_comm _ 2]
  rw [hpow, _root_.FieldLean.Core.uNat_mul_assoc_aux]
  exact Nat.mul_le_mul_left 2 hsq

/-- Logarithmic bisection step count: `2 * ⌈log₂(sqrtBn x + 1)⌉ + 1 + (3 * n + 3)` steps,
    replacing the `O(B² · n)` step count in `sqrtSteps` with `O(log B + n)`. -/
def sqrtStepsFast (x : CauchyReal) (n : Nat) : Nat :=
  2 * natBitLen (sqrtBn x) + 1 + (3 * n + 2 + 1)

private theorem bisect_sq_error_fast (t B : FieldLeanRat) (Bn : Nat)
    (hB_eq : B = ratNatCast Bn)
    (ht_nn : 0 ≤ t) (ht_le : t ≤ B * B) (n : Nat) :
    ratAbs ((bisect t 0 B (2 * natBitLen Bn + 1 + (n + 1))).1 *
            (bisect t 0 B (2 * natBitLen Bn + 1 + (n + 1))).1 - t) ≤ invSucc n := by
  let P := 2 * natBitLen Bn + 1
  let m := P + (n + 1)
  have hB_nn : 0 ≤ B := hB_eq ▸ ratNatCast_nonneg Bn
  have hinv := bisect_invariant t 0 B (le_refl 0) hB_nn (by rw [zero_mul]; exact ht_nn) ht_le m
  have hlo_le : (bisect t 0 B m).1 ≤ (bisect t 0 B m).2 := hinv.2.1
  have hhi_le_B : (bisect t 0 B m).2 ≤ B := hinv.2.2.1
  have hlo_sq : (bisect t 0 B m).1 * (bisect t 0 B m).1 ≤ t := hinv.2.2.2.1
  have hhi_sq : t ≤ (bisect t 0 B m).2 * (bisect t 0 B m).2 := hinv.2.2.2.2.1
  have hgap : (bisect t 0 B m).2 - (bisect t 0 B m).1 = B * inv (ratNatCast (2 ^ m)) := by
    have := hinv.2.2.2.2.2
    rw [sub_zero] at this
    exact this
  have hsum_le : (bisect t 0 B m).2 + (bisect t 0 B m).1 ≤ 2 * B := by
    have h2B : 2 * B = B + B := by rw [cr_two_eq_one_add_one, add_mul, one_mul]
    rw [h2B]
    exact cr_add_le_add hhi_le_B (cr_le_trans hlo_le hhi_le_B)
  have hsq_gap : t - (bisect t 0 B m).1 * (bisect t 0 B m).1 ≤
      (bisect t 0 B m).2 * (bisect t 0 B m).2 - (bisect t 0 B m).1 * (bisect t 0 B m).1 :=
    cr_add_le_add hhi_sq (le_refl _)
  rw [ratAbs_sub_comm, ratAbs_of_nonneg (cr_sub_nonneg_of_le hlo_sq)]
  have hfac : (bisect t 0 B m).2 * (bisect t 0 B m).2 -
      (bisect t 0 B m).1 * (bisect t 0 B m).1 =
      ((bisect t 0 B m).2 - (bisect t 0 B m).1) *
      ((bisect t 0 B m).2 + (bisect t 0 B m).1) := by
    rw [sub_mul, mul_add, mul_add, mul_comm (bisect t 0 B m).2 (bisect t 0 B m).1]
    rw [sub_eq_add_neg ((bisect t 0 B m).2 * (bisect t 0 B m).2 + _)]
    rw [neg_add ((bisect t 0 B m).1 * (bisect t 0 B m).2)]
    rw [← add_assoc, add_assoc ((bisect t 0 B m).2 * (bisect t 0 B m).2),
        add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have hpow_P_ne : ratNatCast (2 ^ P) ≠ 0 := by
    have hp : 0 < 2 ^ P := _root_.AxiomaticCircuits.ee_two_pow_pos P
    have : 2 ^ P = (2 ^ P - 1) + 1 := (_root_.AxiomaticCircuits.nat_sub_add_cancel hp).symm
    rw [this]; exact ratNatCast_ne_zero _
  have hpow_n_ne : ratNatCast (2 ^ (n + 1)) ≠ 0 := by
    have hp : 0 < 2 ^ (n + 1) := _root_.AxiomaticCircuits.ee_two_pow_pos (n + 1)
    have : 2 ^ (n + 1) = (2 ^ (n + 1) - 1) + 1 := (_root_.AxiomaticCircuits.nat_sub_add_cancel hp).symm
    rw [this]; exact ratNatCast_ne_zero _
  have h2BB_le_P : ratNatCast (2 * Bn * Bn) ≤ ratNatCast (2 ^ P) :=
    ratNatCast_le_mono (cr_two_mul_sq_le_two_pow Bn)
  have h2BB_eq : B * (2 * B) = ratNatCast (2 * Bn * Bn) := by
    have h2 : ratNatCast 2 = (2 : FieldLeanRat) := by
      rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_zero, zero_add, ← cr_two_eq_one_add_one]
    rw [hB_eq, ratNatCast_mul, ratNatCast_mul, h2]
    calc ratNatCast Bn * (2 * ratNatCast Bn)
      _ = (2 * ratNatCast Bn) * ratNatCast Bn := mul_comm _ _
  have hpow_n_ge : n + 1 ≤ 2 ^ (n + 1) :=
    Nat.le_trans (Nat.le_succ (n + 1)) (cr_nat_le_two_pow (n + 1))
  have hinv_n : inv (ratNatCast (2 ^ (n + 1))) ≤ invSucc n := by
    rw [invSucc_eq_inv]
    exact cr_inv_le_inv (ratNatCast_pos n) (ratNatCast_le_mono hpow_n_ge)
  have hP_pos : (0 : FieldLeanRat) < ratNatCast (2 ^ P) := by
    have hp : 0 < 2 ^ P := _root_.AxiomaticCircuits.ee_two_pow_pos P
    have : 2 ^ P = (2 ^ P - 1) + 1 := (_root_.AxiomaticCircuits.nat_sub_add_cancel hp).symm
    rw [this]; exact ratNatCast_pos _
  have hcancel_P : ratNatCast (2 * Bn * Bn) * inv (ratNatCast (2 ^ P)) ≤ 1 := by
    have h := cr_mul_le_mul_of_nonneg_right h2BB_le_P (le_of_lt (inv_pos hP_pos))
    rwa [mul_inv_cancel hpow_P_ne] at h
  have h_inv_n_nn : (0 : FieldLeanRat) ≤ inv (ratNatCast (2 ^ (n + 1))) := by
    have hp : 0 < 2 ^ (n + 1) := _root_.AxiomaticCircuits.ee_two_pow_pos (n + 1)
    have : 2 ^ (n + 1) = (2 ^ (n + 1) - 1) + 1 := (_root_.AxiomaticCircuits.nat_sub_add_cancel hp).symm
    rw [this]; exact le_of_lt (inv_pos (ratNatCast_pos _))
  calc t - (bisect t 0 B m).1 * (bisect t 0 B m).1
    _ ≤ ((bisect t 0 B m).2 - (bisect t 0 B m).1) *
        ((bisect t 0 B m).2 + (bisect t 0 B m).1) := hfac ▸ hsq_gap
    _ ≤ (B * inv (ratNatCast (2 ^ m))) * (2 * B) :=
        cr_mul_le_mul (hgap ▸ le_refl _) hsum_le (cr_sub_nonneg_of_le hlo_le)
          (mul_nonneg (le_of_lt two_pos) hB_nn)
    _ = (B * (2 * B)) * inv (ratNatCast (2 ^ m)) := by
        rw [mul_assoc B, mul_comm (inv (ratNatCast (2 ^ m))) (2 * B), ← mul_assoc]
    _ = (ratNatCast (2 * Bn * Bn) * inv (ratNatCast (2 ^ P))) *
          inv (ratNatCast (2 ^ (n + 1))) := by
        rw [h2BB_eq, show m = P + (n + 1) from rfl, cr_two_pow_add P (n + 1),
            ratNatCast_mul (2 ^ P) (2 ^ (n + 1)), cr_inv_mul_inv hpow_P_ne hpow_n_ne, ← mul_assoc]
    _ ≤ 1 * inv (ratNatCast (2 ^ (n + 1))) :=
        cr_mul_le_mul_of_nonneg_right hcancel_P h_inv_n_nn
    _ = inv (ratNatCast (2 ^ (n + 1))) := one_mul _
    _ ≤ invSucc n := hinv_n

/-- Fast constructive real square root using logarithmic binary interval bisection
    (`2 * ⌈log₂(B)⌉ + 1 + (3 * n + 3)` steps instead of `2 * B² * (3 * n + 3)`). -/
def realSqrtFast (x : CauchyReal) (_hx : realZero ≤ᵣ x) : CauchyReal where
  seq := fun n => (bisect (sqrtTarget x n) 0 (ratNatCast (sqrtBn x)) (sqrtStepsFast x n)).1
  mod := fun k => natMax (3 * (k + 1) * (k + 1) - 1) (x.mod (3 * (k + 1) * (k + 1) - 1))
  cauchy := fun k p q hp hq => by
    let Bn := sqrtBn x
    let j := 3 * (k + 1) * (k + 1) - 1
    have hp_j : j ≤ 3 * p + 2 :=
      Nat.le_trans (Nat.le_trans (le_natMax_left j _) hp)
        (Nat.le_trans (by rw [Nat.mul_comm 3 p]; exact Nat.le_mul_of_pos_right p (Nat.succ_pos 2))
                      (Nat.le_add_right _ 2))
    have hq_j : j ≤ 3 * q + 2 :=
      Nat.le_trans (Nat.le_trans (le_natMax_left j _) hq)
        (Nat.le_trans (by rw [Nat.mul_comm 3 q]; exact Nat.le_mul_of_pos_right q (Nat.succ_pos 2))
                      (Nat.le_add_right _ 2))
    have hp_mod : x.mod j ≤ sqrtIdx x p := monoMod_ge x.mod hp_j
    have hq_mod : x.mod j ≤ sqrtIdx x q := monoMod_ge x.mod hq_j
    have hsq_p := bisect_sq_error_fast (sqrtTarget x p) (ratNatCast Bn) Bn rfl
                    (le_ratMax_left 0 _) (sqrtTarget_le_sq x p) (3 * p + 2)
    have hsq_q := bisect_sq_error_fast (sqrtTarget x q) (ratNatCast Bn) Bn rfl
                    (le_ratMax_left 0 _) (sqrtTarget_le_sq x q) (3 * q + 2)
    have htpq : ratAbs (sqrtTarget x p - sqrtTarget x q) ≤ invSucc j :=
      sqrtIdx_diff_le x p q j hp_mod hq_mod
    have hsq_pq :
        ratAbs ((bisect (sqrtTarget x p) 0 (ratNatCast Bn) (sqrtStepsFast x p)).1 *
                (bisect (sqrtTarget x p) 0 (ratNatCast Bn) (sqrtStepsFast x p)).1 -
                (bisect (sqrtTarget x q) 0 (ratNatCast Bn) (sqrtStepsFast x q)).1 *
                (bisect (sqrtTarget x q) 0 (ratNatCast Bn) (sqrtStepsFast x q)).1) ≤
        invSucc k * invSucc k := by
      rw [invSucc_mul_invSucc]
      have hsum : invSucc (3 * p + 2) + invSucc j + invSucc (3 * q + 2) ≤
          invSucc ((k + 1) * (k + 1) - 1) := by
        have h3 := invSucc_add3_eq ((k + 1) * (k + 1) - 1)
        have hidx : 3 * ((k + 1) * (k + 1) - 1) + 2 = j := by
          have hkpos : 0 < (k + 1) * (k + 1) := _root_.AxiomaticCircuits.m192s17_nat_mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
          have hsub : (k + 1) * (k + 1) - 1 + 1 = (k + 1) * (k + 1) := _root_.AxiomaticCircuits.nat_sub_add_cancel hkpos
          have hma : ∀ a b c : Nat, a * b * c = a * (b * c) := fun a b c => by
            induction c with
            | zero => rfl
            | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]
          change 3 * ((k + 1) * (k + 1) - 1) + 2 = 3 * (k + 1) * (k + 1) - 1
          rw [hma, ← hsub, Nat.mul_succ]
          rfl
        rw [hidx] at h3
        rw [← h3]
        exact cr_add_le_add (cr_add_le_add (invSucc_le_invSucc hp_j) (le_refl _))
                            (invSucc_le_invSucc hq_j)
      calc ratAbs _
        _ ≤ ratAbs (_ - sqrtTarget x p) + ratAbs (sqrtTarget x p - _) := ratAbs_sub_le _ _ _
        _ ≤ ratAbs (_ - sqrtTarget x p) + (ratAbs (sqrtTarget x p - sqrtTarget x q) +
            ratAbs (sqrtTarget x q - _)) := cr_add_le_add (le_refl _) (ratAbs_sub_le _ _ _)
        _ ≤ invSucc (3 * p + 2) + (invSucc j + invSucc (3 * q + 2)) :=
            cr_add_le_add hsq_p (cr_add_le_add htpq (by rw [ratAbs_sub_comm]; exact hsq_q))
        _ = invSucc (3 * p + 2) + invSucc j + invSucc (3 * q + 2) := (add_assoc _ _ _).symm
        _ ≤ invSucc ((k + 1) * (k + 1) - 1) := hsum
    have hnn_p := (bisect_invariant (sqrtTarget x p) 0 (ratNatCast Bn) (le_refl 0)
                    (ratNatCast_nonneg Bn) (by rw [zero_mul]; exact le_ratMax_left 0 _)
                    (sqrtTarget_le_sq x p) (sqrtStepsFast x p)).1
    have hnn_q := (bisect_invariant (sqrtTarget x q) 0 (ratNatCast Bn) (le_refl 0)
                    (ratNatCast_nonneg Bn) (by rw [zero_mul]; exact le_ratMax_left 0 _)
                    (sqrtTarget_le_sq x q) (sqrtStepsFast x q)).1
    exact cr_sq_diff_le hnn_p hnn_q (invSucc_nonneg k) hsq_pq

theorem realSqrtFast_nonneg (x : CauchyReal) (hx : realZero ≤ᵣ x) :
    realZero ≤ᵣ realSqrtFast x hx := fun k =>
  ⟨0, fun n _ => by
    have hnn := (bisect_invariant (sqrtTarget x n) 0 (ratNatCast (sqrtBn x)) (le_refl 0)
                  (ratNatCast_nonneg (sqrtBn x)) (by rw [zero_mul]; exact le_ratMax_left 0 _)
                  (sqrtTarget_le_sq x n) (sqrtStepsFast x n)).1
    exact cr_le_trans hnn (by
      have := cr_add_le_add_left (invSucc_nonneg k) ((realSqrtFast x hx).seq n)
      rw [add_zero] at this
      exact this)⟩

theorem realSqrtFast_mul_self (x : CauchyReal) (hx : realZero ≤ᵣ x) :
    realMul (realSqrtFast x hx) (realSqrtFast x hx) ≈ᵣ x := fun k => by
  let ⟨Nneg, hNneg⟩ := hx (3 * k + 2)
  let N := natMax3 (3 * k + 2) Nneg (x.mod (3 * k + 2))
  refine ⟨N, fun n hn => ?_⟩
  have hn_k : 3 * k + 2 ≤ n := Nat.le_trans (le_natMax3_1 _ _ _) hn
  have hn_neg : Nneg ≤ n := Nat.le_trans (le_natMax3_2 _ _ _) hn
  have hn_mod : x.mod (3 * k + 2) ≤ n := Nat.le_trans (le_natMax3_3 _ _ _) hn
  have hsq := bisect_sq_error_fast (sqrtTarget x n) (ratNatCast (sqrtBn x)) (sqrtBn x) rfl
                (le_ratMax_left 0 _) (sqrtTarget_le_sq x n) (3 * n + 2)
  have hsq' : ratAbs ((realSqrtFast x hx).seq n * (realSqrtFast x hx).seq n - sqrtTarget x n) ≤
      invSucc (3 * k + 2) :=
    cr_le_trans hsq (invSucc_le_invSucc (Nat.le_trans hn_k
      (Nat.le_trans (by rw [Nat.mul_comm 3 n]; exact Nat.le_mul_of_pos_right n (Nat.succ_pos 2))
                    (Nat.le_add_right _ 2))))
  have hmax_sub : ratAbs (sqrtTarget x n - x.seq n) ≤
      ratAbs (sqrtTarget x n - ratMax 0 (x.seq n)) + ratAbs (ratMax 0 (x.seq n) - x.seq n) :=
    ratAbs_sub_le _ _ _
  have h1 : ratAbs (sqrtTarget x n - ratMax 0 (x.seq n)) ≤ invSucc (3 * k + 2) :=
    cr_le_trans (ratMax_zero_sub_le _ _)
      (x.cauchy (3 * k + 2) (sqrtIdx x n) n
        (monoMod_ge x.mod (Nat.le_trans hn_k
          (Nat.le_trans (by rw [Nat.mul_comm 3 n]; exact Nat.le_mul_of_pos_right n (Nat.succ_pos 2))
                        (Nat.le_add_right _ 2))))
        hn_mod)
  have h2 : ratAbs (ratMax 0 (x.seq n) - x.seq n) ≤ invSucc (3 * k + 2) := by
    have hxn_lb : 0 ≤ x.seq n + invSucc (3 * k + 2) := hNneg n hn_neg
    apply ratAbs_le_iff.mpr
    constructor
    · have := cr_sub_nonneg_of_le (le_ratMax_right 0 (x.seq n))
      exact cr_le_trans (by
        have h := cr_neg_le_neg (invSucc_nonneg (3 * k + 2))
        rw [neg_zero] at h
        exact h) this
    · have hmax_le : ratMax 0 (x.seq n) ≤ x.seq n + invSucc (3 * k + 2) := by
        apply ratMax_le_iff.mpr
        constructor
        · exact hxn_lb
        · have h := cr_add_le_add_left (invSucc_nonneg (3 * k + 2)) (x.seq n)
          rw [add_zero] at h
          exact h
      have htmp := cr_add_le_add_left hmax_le (-(x.seq n))
      rw [add_comm (-(x.seq n)) (ratMax 0 (x.seq n)), ← sub_eq_add_neg,
          ← add_assoc, neg_add_cancel, zero_add] at htmp
      exact htmp
  calc ratAbs ((realSqrtFast x hx).seq n * (realSqrtFast x hx).seq n - x.seq n)
    _ ≤ ratAbs ((realSqrtFast x hx).seq n * (realSqrtFast x hx).seq n - sqrtTarget x n) +
        ratAbs (sqrtTarget x n - x.seq n) := ratAbs_sub_le _ _ _
    _ ≤ ratAbs ((realSqrtFast x hx).seq n * (realSqrtFast x hx).seq n - sqrtTarget x n) +
        (ratAbs (sqrtTarget x n - ratMax 0 (x.seq n)) + ratAbs (ratMax 0 (x.seq n) - x.seq n)) :=
        cr_add_le_add (le_refl _) hmax_sub
    _ ≤ invSucc (3 * k + 2) + (invSucc (3 * k + 2) + invSucc (3 * k + 2)) :=
        cr_add_le_add hsq' (cr_add_le_add h1 h2)
    _ = invSucc (3 * k + 2) + invSucc (3 * k + 2) + invSucc (3 * k + 2) := (add_assoc _ _ _).symm
    _ = invSucc k := invSucc_add3_eq k

/-- Constructive equivalence `realSqrtFast x hx ≈ᵣ realSqrt x hx` via `cr_sq_diff_le`. -/
theorem realSqrtFast_equiv_realSqrt (x : CauchyReal) (hx : realZero ≤ᵣ x) :
    realSqrtFast x hx ≈ᵣ realSqrt x hx := fun k => by
  let j := (k + 1) * (k + 1) - 1
  refine ⟨2 * j + 1, fun n hn => ?_⟩
  have hn_j : 2 * j + 1 ≤ 3 * n + 2 :=
    Nat.le_trans hn
      (Nat.le_trans (by rw [Nat.mul_comm 3 n]; exact Nat.le_mul_of_pos_right n (Nat.succ_pos 2))
                    (Nat.le_add_right _ 2))
  have hsq_fast := bisect_sq_error_fast (sqrtTarget x n) (ratNatCast (sqrtBn x)) (sqrtBn x) rfl
                     (le_ratMax_left 0 _) (sqrtTarget_le_sq x n) (3 * n + 2)
  have hsq_slow := bisect_sq_error (sqrtTarget x n) (ratNatCast (sqrtBn x)) (sqrtBn x) rfl
                     (Nat.succ_pos _) (le_ratMax_left 0 _) (sqrtTarget_le_sq x n) (3 * n + 2)
  have hj_eq : invSucc (2 * j + 1) + invSucc (2 * j + 1) = invSucc j := invSucc_add_invSucc_eq j
  have h_diff_sq :
      ratAbs ((realSqrtFast x hx).seq n * (realSqrtFast x hx).seq n -
              (realSqrt x hx).seq n * (realSqrt x hx).seq n) ≤ invSucc k * invSucc k := by
    rw [invSucc_mul_invSucc]
    have htri := ratAbs_sub_le
      ((realSqrtFast x hx).seq n * (realSqrtFast x hx).seq n)
      (sqrtTarget x n)
      ((realSqrt x hx).seq n * (realSqrt x hx).seq n)
    rw [ratAbs_sub_comm (sqrtTarget x n)] at htri
    have h_f : ratAbs ((realSqrtFast x hx).seq n * (realSqrtFast x hx).seq n - sqrtTarget x n) ≤
        invSucc (2 * j + 1) :=
      cr_le_trans hsq_fast (invSucc_le_invSucc hn_j)
    have h_s : ratAbs ((realSqrt x hx).seq n * (realSqrt x hx).seq n - sqrtTarget x n) ≤
        invSucc (2 * j + 1) :=
      cr_le_trans hsq_slow (invSucc_le_invSucc hn_j)
    exact cr_le_trans htri (hj_eq ▸ cr_add_le_add h_f h_s)
  have hnn_f := (bisect_invariant (sqrtTarget x n) 0 (ratNatCast (sqrtBn x)) (le_refl 0)
                  (ratNatCast_nonneg (sqrtBn x)) (by rw [zero_mul]; exact le_ratMax_left 0 _)
                  (sqrtTarget_le_sq x n) (sqrtStepsFast x n)).1
  have hnn_s := (bisect_invariant (sqrtTarget x n) 0 (ratNatCast (sqrtBn x)) (le_refl 0)
                  (ratNatCast_nonneg (sqrtBn x)) (by rw [zero_mul]; exact le_ratMax_left 0 _)
                  (sqrtTarget_le_sq x n) (sqrtSteps x n)).1
  exact cr_sq_diff_le hnn_f hnn_s (invSucc_nonneg k) h_diff_sq


/-! ### Wave 5: Setoid-Enriched Ordered Field (`SetoidOrderedField`) -/

universe u

/-- Constructive setoid-enriched ordered field parameterized by explicit equivalence `equiv`,
`Type`-valued positivity `pos`, apartness `apartZero`, strict order `lt`, and weak order `le`.
Avoids `Quot.sound`, `Classical.choice`, `propext`, and `funext`. -/
structure SetoidOrderedField (R : Type u) : Type (u + 1) where
  equiv : R → R → Prop
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  pos : R → Type
  apartZero : R → Type
  lt : R → R → Type
  le : R → R → Prop
  inv : (x : R) → apartZero x → R
  equiv_refl : ∀ x : R, equiv x x
  equiv_symm : ∀ {x y : R}, equiv x y → equiv y x
  equiv_trans : ∀ {x y z : R}, equiv x y → equiv y z → equiv x z
  add_congr : ∀ {x₁ x₂ y₁ y₂ : R}, equiv x₁ x₂ → equiv y₁ y₂ → equiv (add x₁ y₁) (add x₂ y₂)
  neg_congr : ∀ {x₁ x₂ : R}, equiv x₁ x₂ → equiv (neg x₁) (neg x₂)
  mul_congr : ∀ {x₁ x₂ y₁ y₂ : R}, equiv x₁ x₂ → equiv y₁ y₂ → equiv (mul x₁ y₁) (mul x₂ y₂)
  sub_def : ∀ x y : R, equiv (sub x y) (add x (neg y))
  add_assoc : ∀ x y z : R, equiv (add (add x y) z) (add x (add y z))
  add_comm : ∀ x y : R, equiv (add x y) (add y x)
  zero_add : ∀ x : R, equiv (add zero x) x
  add_zero : ∀ x : R, equiv (add x zero) x
  neg_add_cancel : ∀ x : R, equiv (add (neg x) x) zero
  add_neg_cancel : ∀ x : R, equiv (add x (neg x)) zero
  mul_assoc : ∀ x y z : R, equiv (mul (mul x y) z) (mul x (mul y z))
  mul_comm : ∀ x y : R, equiv (mul x y) (mul y x)
  one_mul : ∀ x : R, equiv (mul one x) x
  mul_one : ∀ x : R, equiv (mul x one) x
  left_distrib : ∀ x y z : R, equiv (mul x (add y z)) (add (mul x y) (mul x z))
  right_distrib : ∀ x y z : R, equiv (mul (add x y) z) (add (mul x z) (mul y z))
  mul_inv_cancel : ∀ (x : R) (hx : apartZero x), equiv (mul x (inv x hx)) one
  inv_mul_cancel : ∀ (x : R) (hx : apartZero x), equiv (mul (inv x hx) x) one
  le_refl : ∀ x : R, le x x
  le_trans : ∀ {x y z : R}, le x y → le y z → le x z
  le_antisymm : ∀ {x y : R}, le x y → le y x → equiv x y
  le_congr : ∀ {x₁ x₂ y₁ y₂ : R}, equiv x₁ x₂ → equiv y₁ y₂ → le x₁ y₁ → le x₂ y₂
  pos_congr : ∀ {a b : R}, equiv a b → pos a → Nonempty (pos b)
  lt_congr : ∀ {a b c d : R}, equiv a b → equiv c d → lt a c → Nonempty (lt b d)
  add_le_add : ∀ {x₁ y₁ x₂ y₂ : R}, le x₁ y₁ → le x₂ y₂ → le (add x₁ x₂) (add y₁ y₂)
  zero_lt_one : lt zero one
  lt_irrefl : ∀ {x : R}, lt x x → False
  lt_trans : ∀ {x y z : R}, lt x y → lt y z → lt x z
  mul_pos : ∀ {x y : R}, pos x → pos y → pos (mul x y)
  sq_nonneg : ∀ x : R, le zero (mul x x)

/-- Constructive positivity respects `RealEquiv` (returning `Nonempty (RealPos b)` to avoid
eliminating `∃` from `Prop` into `Type` without `Classical.choice`). -/
theorem realPos_congr {a b : CauchyReal} (h : a ≈ᵣ b) (ha : RealPos a) :
    Nonempty (RealPos b) := by
  let ⟨N, hN⟩ := h (2 * ha.idx + 1)
  refine ⟨⟨2 * ha.idx + 1, natMax ha.start N, fun n hn => ?_⟩⟩
  have h1 : invSucc ha.idx ≤ a.seq n :=
    ha.bound n (Nat.le_trans (le_natMax_left _ _) hn)
  have h2 : ratAbs (a.seq n - b.seq n) ≤ invSucc (2 * ha.idx + 1) :=
    hN n (Nat.le_trans (le_natMax_right _ _) hn)
  have hdiff : a.seq n - b.seq n ≤ invSucc (2 * ha.idx + 1) :=
    (ratAbs_le_iff.mp h2).2
  have hsum : invSucc ha.idx ≤ b.seq n + invSucc (2 * ha.idx + 1) := by
    have ht := cr_add_le_add_left hdiff (b.seq n)
    rw [add_comm (b.seq n) (a.seq n - b.seq n), sub_add_cancel] at ht
    exact cr_le_trans h1 ht
  have hsub := cr_add_le_add_left hsum (-(invSucc (2 * ha.idx + 1)))
  rw [add_comm (-(invSucc (2 * ha.idx + 1))) (b.seq n + invSucc (2 * ha.idx + 1)),
      add_assoc, add_neg_cancel, add_zero] at hsub
  have hhalf : invSucc (2 * ha.idx + 1) =
      invSucc ha.idx + -(invSucc (2 * ha.idx + 1)) := by
    have heq := invSucc_add_invSucc_eq ha.idx
    have ht := congrArg (fun t => t + -(invSucc (2 * ha.idx + 1))) heq
    dsimp only at ht
    rw [add_assoc, add_neg_cancel, add_zero] at ht
    exact ht
  rw [add_comm (-(invSucc (2 * ha.idx + 1))) (invSucc ha.idx), ← hhalf] at hsub
  exact hsub

/-- Constructive strict order `RealLt` respects `RealEquiv`. -/
theorem realLt_congr {a b c d : CauchyReal} (hab : a ≈ᵣ b) (hcd : c ≈ᵣ d)
    (hac : a <ᵣ c) : Nonempty (b <ᵣ d) :=
  realPos_congr (realAdd_congr hcd (realNeg_congr hab)) hac

/-- Genuine constructive `SetoidOrderedField` instance on Bishop–Bridges `CauchyReal`. -/
def instSetoidOrderedFieldCauchyReal : SetoidOrderedField CauchyReal where
  equiv := RealEquiv
  zero := realZero
  one := realOne
  add := realAdd
  neg := realNeg
  sub := realSub
  mul := realMul
  pos := RealPos
  apartZero := RealApartZero
  lt := RealLt
  le := RealLe
  inv := realInv
  equiv_refl := realEquiv_refl
  equiv_symm := realEquiv_symm
  equiv_trans := realEquiv_trans
  add_congr := realAdd_congr
  neg_congr := realNeg_congr
  mul_congr := realMul_congr
  sub_def := fun x y => realEquiv_refl (realSub x y)
  add_assoc := realAdd_assoc
  add_comm := realAdd_comm
  zero_add := realZero_add
  add_zero := realAdd_zero
  neg_add_cancel := realNeg_add_cancel
  add_neg_cancel := realAdd_neg_cancel
  mul_assoc := realMul_assoc
  mul_comm := realMul_comm
  one_mul := realOne_mul
  mul_one := realMul_one
  left_distrib := realLeft_distrib
  right_distrib := realRight_distrib
  mul_inv_cancel := realMul_inv_cancel
  inv_mul_cancel := fun x hx =>
    realEquiv_trans (realMul_comm (realInv x hx) x) (realMul_inv_cancel x hx)
  le_refl := realLe_refl
  le_trans := realLe_trans
  le_antisymm := realLe_antisymm
  le_congr := realLe_congr
  pos_congr := realPos_congr
  lt_congr := realLt_congr
  add_le_add := realAdd_le_add
  zero_lt_one := realZero_lt_one
  lt_irrefl := realLt_irrefl
  lt_trans := realLt_trans
  mul_pos := realMul_pos
  sq_nonneg := realSq_nonneg

/-- Strict `Eq`-equivalence `SetoidOrderedField` embedding of any `[OrderedField F]`. -/
def instSetoidOrderedFieldOfOrderedField (F : Type u) [OrderedField F] :
    SetoidOrderedField F where
  equiv := Eq
  zero := OrderedField.zero
  one := OrderedField.one
  add := fun x y => x + y
  neg := fun x => -x
  sub := fun x y => x - y
  mul := fun x y => x * y
  pos := fun x => PLift (OrderedField.zero < x)
  apartZero := fun x => PLift (x ≠ OrderedField.zero)
  lt := fun x y => PLift (x < y)
  le := fun x y => x ≤ y
  inv := fun x _ => OrderedField.inv x
  equiv_refl := fun _ => rfl
  equiv_symm := Eq.symm
  equiv_trans := Eq.trans
  add_congr := fun hx hy => by rw [hx, hy]
  neg_congr := fun hx => by rw [hx]
  mul_congr := fun hx hy => by rw [hx, hy]
  pos_congr := fun hab ha => by subst hab; exact ⟨ha⟩
  lt_congr := fun hab hcd hac => by subst hab; subst hcd; exact ⟨hac⟩
  sub_def := OrderedField.sub_def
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
  left_distrib := OrderedField.left_distrib
  right_distrib := OrderedField.right_distrib
  mul_inv_cancel := fun _ hx => OrderedField.mul_inv_cancel hx.down
  inv_mul_cancel := fun _ hx => OrderedField.inv_mul_cancel hx.down
  le_refl := fun x => (OrderedField.le_def x x).mpr (Or.inr rfl)
  le_trans := fun {x y z} hxy hyz =>
    match (OrderedField.le_def x y).mp hxy, (OrderedField.le_def y z).mp hyz with
    | Or.inl h1, Or.inl h2 => (OrderedField.le_def x z).mpr (Or.inl (OrderedField.lt_trans h1 h2))
    | Or.inl h1, Or.inr h2 => (OrderedField.le_def x z).mpr (Or.inl (h2 ▸ h1))
    | Or.inr h1, Or.inl h2 => (OrderedField.le_def x z).mpr (Or.inl (h1 ▸ h2))
    | Or.inr h1, Or.inr h2 => (OrderedField.le_def x z).mpr (Or.inr (Eq.trans h1 h2))
  le_antisymm := fun {x y} hxy hyx =>
    match (OrderedField.le_def x y).mp hxy, (OrderedField.le_def y x).mp hyx with
    | Or.inr h, _ => h
    | _, Or.inr h => h.symm
    | Or.inl h1, Or.inl h2 => False.elim (OrderedField.lt_irrefl x (OrderedField.lt_trans h1 h2))
  le_congr := fun {x₁ x₂ y₁ y₂} hx hy h => by
    subst hx; subst hy; exact h
  add_le_add := fun {x₁ y₁ x₂ y₂} h1 h2 => by
    have hadd_l : ∀ {a b : F} (c : F), a ≤ b → c + a ≤ c + b := fun {a b} c hab =>
      match (OrderedField.le_def a b).mp hab with
      | Or.inl h => (OrderedField.le_def _ _).mpr (Or.inl (OrderedField.add_lt_add_left h c))
      | Or.inr h => (OrderedField.le_def _ _).mpr (Or.inr (by rw [h]))
    have hstep1 : x₁ + x₂ ≤ y₁ + x₂ := by
      have := hadd_l x₂ h1
      rwa [OrderedField.add_comm x₂ x₁, OrderedField.add_comm x₂ y₁] at this
    have hstep2 : y₁ + x₂ ≤ y₁ + y₂ := hadd_l y₁ h2
    exact match (OrderedField.le_def _ _).mp hstep1, (OrderedField.le_def _ _).mp hstep2 with
      | Or.inl a, Or.inl b => (OrderedField.le_def _ _).mpr (Or.inl (OrderedField.lt_trans a b))
      | Or.inl a, Or.inr b => (OrderedField.le_def _ _).mpr (Or.inl (by dsimp only; rw [← b]; exact a))
      | Or.inr a, Or.inl b => (OrderedField.le_def _ _).mpr (Or.inl (by dsimp only; rw [a]; exact b))
      | Or.inr a, Or.inr b => (OrderedField.le_def _ _).mpr (Or.inr (Eq.trans a b))
  zero_lt_one := ⟨OrderedField.zero_lt_one⟩
  lt_irrefl := fun h => OrderedField.lt_irrefl _ h.down
  lt_trans := fun h1 h2 => ⟨OrderedField.lt_trans h1.down h2.down⟩
  mul_pos := fun h1 h2 => ⟨OrderedField.mul_pos h1.down h2.down⟩
  sq_nonneg := fun x =>
    match OrderedField.lt_trichotomy x OrderedField.zero with
    | Or.inl hx =>
      have hneg : OrderedField.zero < -x := by
        have h := OrderedField.add_lt_add_left hx (-x)
        rwa [OrderedField.neg_add_cancel, OrderedField.add_zero] at h
      have hsq : OrderedField.zero < (-x) * (-x) := OrderedField.mul_pos hneg hneg
      (OrderedField.le_def _ _).mpr (Or.inl (by rwa [neg_mul_neg] at hsq))
    | Or.inr (Or.inl hx) =>
      (OrderedField.le_def _ _).mpr (Or.inr (by dsimp only; rw [hx]; exact (zero_mul OrderedField.zero).symm))
    | Or.inr (Or.inr hx) =>
      (OrderedField.le_def _ _).mpr (Or.inl (OrderedField.mul_pos hx hx))


/-! ### Shared Canonical Lemmas (Zero-Duplication Kernel Promotion) -/
section SharedKernelDedup

theorem shared_78_ct_nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux a b c, _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux a b, _root_.FieldLean.Core.uNat_mul_assoc_aux b a c]

theorem shared_311_cae_add_right_comm (a b c : FieldLeanRat) : (a + b) + c = (a + c) + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem shared_367_ct_invSucc_double_eq (m : Nat) (hm : 0 < m) :
    invSucc (2 * m - 1) + invSucc (2 * m - 1) = invSucc (m - 1) := by
  have heq : 2 * (m - 1) + 1 = 2 * m - 1 := by
    apply Nat.succ.inj
    change 2 * (m - 1) + 1 + 1 = (2 * m - 1) + 1
    rw [_root_.AxiomaticCircuits.nat_sub_add_cancel (Nat.mul_pos (Nat.succ_pos 1) hm),
        Nat.add_assoc, show 1 + 1 = 2 from rfl,
        ← Nat.mul_succ 2 (m - 1)]
    change 2 * ((m - 1) + 1) = 2 * m
    rw [_root_.AxiomaticCircuits.nat_sub_add_cancel hm]
  have h := invSucc_add_invSucc_eq (m - 1)
  rwa [heq] at h

/-- Helper: `invSucc (8*k + 7) + ...` (6 copies) ≤ `invSucc k`. -/
theorem shared_677_cae_invSucc_6_le_8 (k : Nat) :
    let e := invSucc (8 * (k + 1) - 1)
    ((e + e) + (e + e)) + (e + e) ≤ invSucc k := by
  intro e
  have hm : 0 < 4 * (k + 1) := Nat.mul_pos (by decide : 0 < 4) (Nat.succ_pos k)
  have hm2 : 0 < 2 * (k + 1) := Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos k)
  have h8_4 : e + e = invSucc (4 * (k + 1) - 1) := by
    have h := _root_.AxiomaticCircuits.shared_367_ct_invSucc_double_eq (4 * (k + 1)) hm
    have heq : 2 * (4 * (k + 1)) = 8 * (k + 1) := by rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux]
    rwa [heq] at h
  have h4_2 : invSucc (4 * (k + 1) - 1) + invSucc (4 * (k + 1) - 1) = invSucc (2 * (k + 1) - 1) := by
    have h := _root_.AxiomaticCircuits.shared_367_ct_invSucc_double_eq (2 * (k + 1)) hm2
    have heq : 2 * (2 * (k + 1)) = 4 * (k + 1) := by rw [← _root_.FieldLean.Core.uNat_mul_assoc_aux]
    rwa [heq] at h
  have h2_1 : invSucc (2 * (k + 1) - 1) + invSucc (2 * (k + 1) - 1) = invSucc k :=
    _root_.AxiomaticCircuits.shared_367_ct_invSucc_double_eq (k + 1) (Nat.succ_pos k)
  have h2_le_4 : e + e ≤ invSucc (2 * (k + 1) - 1) := by
    rw [h8_4]
    have hnn := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (invSucc_nonneg (4 * (k + 1) - 1))
      (invSucc (4 * (k + 1) - 1))
    rw [add_zero, h4_2] at hnn
    exact hnn
  have h4_eq : (e + e) + (e + e) = invSucc (2 * (k + 1) - 1) := by rw [h8_4, h4_2]
  rw [h4_eq]
  have hsum := hyst_add_le_add (le_refl (invSucc (2 * (k + 1) - 1))) h2_le_4
  rwa [h2_1] at hsum

theorem shared_868_cae_add_sub_cancel_left (a b : FieldLeanRat) : (a + b) - a = b := by
  rw [sub_eq_add_neg, add_comm a b, add_assoc, add_neg_cancel, add_zero]

theorem shared_966_ct_neg_add_rev (a b : FieldLeanRat) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [add_comm a b, add_assoc b a (-a + -b), ← add_assoc a (-a) (-b),
        add_neg_cancel, zero_add, add_neg_cancel]
  have h2 := congrArg (fun t => -(a + b) + t) h
  dsimp only at h2
  rw [add_zero, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2.symm

theorem z_nat_succ_ne_zero (n : Nat) : Nat.succ n ≠ 0 := by
  intro h; cases h

theorem m178_rat_inv_one : inv (1 : FieldLeanRat) = 1 := by
  have h : (1 : FieldLeanRat) * inv 1 = 1 :=
    mul_inv_cancel (ne_of_gt (OrderedField.zero_lt_one (F := FieldLeanRat)))
  rwa [one_mul] at h

end SharedKernelDedup

end AxiomaticCircuits
