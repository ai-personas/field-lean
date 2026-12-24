import FieldLean.Core
import FieldLean.RationalModel
import FieldLean.ConstructiveReal

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-! ## Section 1: Bottom-Up Combinatorics, `fieldNatCast`, `fieldPow`, and `fieldSum` -/

/-- Bottom-up factorial on `Nat` (`Init`-only, zero axioms). -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos : ∀ n : Nat, 0 < natFact n
  | 0 => Nat.succ_pos 0
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (natFact_pos n)

/-- Bottom-up binomial coefficient on `Nat` via Pascal's recurrence. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → natChoose n k = 0
  | 0, k, h => by
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ _ => rfl
  | n + 1, k, h => by
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k' =>
      unfold natChoose
      have h1 : n < k' := Nat.lt_of_succ_lt_succ h
      have h2 : n < k' + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k')
      rw [natChoose_eq_zero_of_lt h1, natChoose_eq_zero_of_lt h2]

theorem natChoose_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold natChoose
    rw [natChoose_self n, natChoose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.add_zero]

private theorem z_nat_mul_add : ∀ (a b c : Nat), a * (b + c) = a * b + a * c
  | a, b, 0 => by rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero]
  | a, b, c + 1 => by
    rw [Nat.add_succ, Nat.mul_succ, Nat.mul_succ, z_nat_mul_add a b c, Nat.add_assoc]

private theorem z_nat_mul_comm : ∀ (a b : Nat), a * b = b * a
  | a, 0 => by rw [Nat.mul_zero, Nat.zero_mul]
  | a, b + 1 => by
    rw [Nat.mul_succ, Nat.succ_mul, z_nat_mul_comm a b]

private theorem z_nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [z_nat_mul_comm (a + b) c, z_nat_mul_add c a b, z_nat_mul_comm c a, z_nat_mul_comm c b]

private theorem z_nat_mul_assoc : ∀ (a b c : Nat), (a * b) * c = a * (b * c)
  | a, b, 0 => by rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | a, b, c + 1 => by
    rw [Nat.mul_succ, Nat.mul_succ, z_nat_mul_add, z_nat_mul_assoc a b c]

private theorem z_nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← z_nat_mul_assoc, z_nat_mul_comm a b, z_nat_mul_assoc]

private theorem z_nat_eq_one_of_dvd_one {n : Nat} (h : n ∣ 1) : n = 1 := by
  rcases h with ⟨k, hk⟩
  cases n with
  | zero => rw [Nat.zero_mul] at hk; exact False.elim (Nat.noConfusion hk)
  | succ n' =>
    cases k with
    | zero => rw [Nat.mul_zero] at hk; exact False.elim (Nat.noConfusion hk)
    | succ k' =>
      cases n' with
      | zero => rfl
      | succ n'' =>
        rw [Nat.mul_succ, Nat.succ_add] at hk
        exact False.elim (Nat.noConfusion (Nat.succ.inj hk))

theorem nat_sub_add_cancel : ∀ {n m : Nat}, m ≤ n → n - m + m = n
  | n, 0, _ => by rw [Nat.sub_zero, Nat.add_zero]
  | 0, m + 1, h => False.elim (Nat.not_succ_le_zero m h)
  | n + 1, m + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (nat_sub_add_cancel (Nat.le_of_succ_le_succ h))

theorem nat_add_sub_cancel : ∀ (n m : Nat), n + m - m = n
  | n, 0 => by rw [Nat.add_zero, Nat.sub_zero]
  | n, m + 1 => by
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact nat_add_sub_cancel n m

theorem z_nat_succ_sub : ∀ {m k : Nat}, k ≤ m → m + 1 - k = (m - k) + 1
  | m, 0, _ => by rw [Nat.sub_zero, Nat.sub_zero]
  | 0, k + 1, h => False.elim (Nat.not_succ_le_zero k h)
  | m + 1, k + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact z_nat_succ_sub (Nat.le_of_succ_le_succ h)

theorem z_nat_add_left_cancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact z_nat_add_left_cancel (Nat.succ.inj h)

theorem z_nat_add_sub_cancel' {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  rw [Nat.add_comm]; exact nat_sub_add_cancel h

theorem z_nat_sub_pos_of_lt {a b : Nat} (h : a < b) : 1 ≤ b - a := by
  have h1 : a + (b - a) = b := z_nat_add_sub_cancel' (Nat.le_of_lt h)
  cases hd : b - a with
  | zero =>
    rw [hd, Nat.add_zero] at h1
    exact False.elim (Nat.lt_irrefl b (h1 ▸ h))
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

theorem z_nat_succ_ne_zero (n : Nat) : Nat.succ n ≠ 0 := by
  intro h; cases h


theorem natChoose_mul_fact : ∀ (n k : Nat), k ≤ n →
    natChoose n k * (natFact k * natFact (n - k)) = natFact n
  | 0, 0, _ => rfl
  | 0, k + 1, h => False.elim (Nat.not_succ_le_zero k h)
  | n + 1, 0, _ => by
    unfold natChoose natFact
    rw [Nat.sub_zero, Nat.one_mul, Nat.one_mul]
  | n + 1, k + 1, h => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with
    | inr hlt =>
      have hk_le : k ≤ n := Nat.le_of_lt hlt
      have hk1_le : k + 1 ≤ n := hlt
      have ih1 := natChoose_mul_fact n k hk_le
      have ih2 := natChoose_mul_fact n (k + 1) hk1_le
      have hsub1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
      have hsub2 : n - k = (n - (k + 1)) + 1 := by
        have hsum : (n - (k + 1)) + (k + 1) = n := nat_sub_add_cancel hk1_le
        have hsum2 : (n - (k + 1)) + 1 + k = n := by
          rw [Nat.add_assoc, Nat.add_comm 1 k, hsum]
        calc n - k
          _ = ((n - (k + 1)) + 1 + k) - k := by rw [hsum2]
          _ = (n - (k + 1)) + 1 := nat_add_sub_cancel _ k
      unfold natChoose
      rw [hsub1, z_nat_add_mul]
      have ht1 : natChoose n k * (natFact (k + 1) * natFact (n - k)) =
          (k + 1) * natFact n := by
        calc natChoose n k * (natFact (k + 1) * natFact (n - k))
          _ = natChoose n k * (((k + 1) * natFact k) * natFact (n - k)) := rfl
          _ = (k + 1) * (natChoose n k * (natFact k * natFact (n - k))) := by
            rw [z_nat_mul_assoc (k + 1), z_nat_mul_left_comm (natChoose n k)]
          _ = (k + 1) * natFact n := by rw [ih1]
      have ht2 : natChoose n (k + 1) * (natFact (k + 1) * natFact (n - k)) =
          (n - k) * natFact n := by
        calc natChoose n (k + 1) * (natFact (k + 1) * natFact (n - k))
          _ = natChoose n (k + 1) * (natFact (k + 1) * ((n - k) * natFact (n - (k + 1)))) := by
            rw [hsub2]; rfl
          _ = (n - k) * (natChoose n (k + 1) * (natFact (k + 1) * natFact (n - (k + 1)))) := by
            rw [z_nat_mul_left_comm (natFact (k + 1)), z_nat_mul_left_comm (natChoose n (k + 1))]
          _ = (n - k) * natFact n := by rw [ih2]
      rw [ht1, ht2, ← z_nat_add_mul]
      have hkn : (k + 1) + (n - k) = n + 1 := by
        rw [Nat.add_comm (k + 1) (n - k), ← Nat.add_assoc, nat_sub_add_cancel hk_le]
      rw [hkn]
      rfl
    | inl heq =>
      rw [heq, natChoose_self (n + 1), Nat.sub_self, Nat.one_mul]
      unfold natFact
      rw [Nat.mul_one]

/-- Natural number power on `Nat` (`Init`-only). -/
def natPow (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => natPow b n * b

theorem nat_lt_two_pow : ∀ n : Nat, n < natPow 2 n
  | 0 => Nat.succ_pos 0
  | n + 1 => by
    unfold natPow
    have ih := nat_lt_two_pow n
    have h1 : n + 1 ≤ natPow 2 n := Nat.succ_le_of_lt ih
    have h2 : 0 < natPow 2 n := Nat.lt_of_le_of_lt (Nat.zero_le n) ih
    calc n + 1
      _ ≤ natPow 2 n := h1
      _ < natPow 2 n + natPow 2 n := Nat.lt_add_of_pos_right h2
      _ = natPow 2 n * 2 := by rw [Nat.mul_succ, Nat.mul_one]

theorem nat_le_two_pow (n : Nat) : n ≤ natPow 2 n :=
  Nat.le_of_lt (nat_lt_two_pow n)

theorem natPow_pos {b : Nat} (hb : 0 < b) : ∀ n : Nat, 0 < natPow b n
  | 0 => Nat.succ_pos 0
  | n + 1 => Nat.mul_pos (natPow_pos hb n) hb

/-- Constructive embedding `Nat → F` for any `[OrderedField F]`. -/
def fieldNatCast {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | n + 1 => fieldNatCast n + 1

/-- Computable Cauchy modulus for `expTaylor` with `|x| ≤ B` and tolerance `1 / (k + 1)`. -/
def expModulus (B k : Nat) : Nat :=
  2 * B + natPow B (2 * B) * (k + 1)

section OrderedFieldExpHelpers

variable {F : Type u} [OrderedField F]

theorem fieldNatCast_zero : fieldNatCast (F := F) 0 = 0 := rfl
theorem fieldNatCast_one : fieldNatCast (F := F) 1 = 1 := zero_add 1

theorem fieldNatCast_two : fieldNatCast (F := F) 2 = 2 := by
  change (0 + 1) + 1 = 1 + 1
  rw [zero_add]

theorem fieldNatCast_three : fieldNatCast (F := F) 3 = 3 := by
  change ((0 + 1) + 1) + 1 = (1 + 1) + 1
  rw [zero_add]

theorem fieldNatCast_add (a : Nat) : ∀ b : Nat,
    fieldNatCast (F := F) (a + b) = fieldNatCast a + fieldNatCast b
  | 0 => by rw [Nat.add_zero, fieldNatCast_zero, add_zero]
  | b + 1 => by
    change fieldNatCast (a + b) + 1 = fieldNatCast a + (fieldNatCast b + 1)
    rw [fieldNatCast_add a b, add_assoc]

theorem fieldNatCast_mul (a : Nat) : ∀ b : Nat,
    fieldNatCast (F := F) (a * b) = fieldNatCast a * fieldNatCast b
  | 0 => by rw [Nat.mul_zero, fieldNatCast_zero, mul_zero]
  | b + 1 => by
    rw [Nat.mul_succ, fieldNatCast_add, fieldNatCast_mul a b]
    change fieldNatCast a * fieldNatCast b + fieldNatCast a =
      fieldNatCast a * (fieldNatCast b + 1)
    rw [mul_add, mul_one]

theorem fieldNatCast_pos_succ : ∀ n : Nat, (0 : F) < fieldNatCast (F := F) (n + 1)
  | 0 => by
    rw [fieldNatCast_one]
    exact OrderedField.zero_lt_one
  | n + 1 => by
    change (0 : F) < fieldNatCast (F := F) (n + 1) + (1 : F)
    have h1 : (0 : F) < fieldNatCast (F := F) (n + 1) := fieldNatCast_pos_succ n
    have h2 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
    have h3 : fieldNatCast (F := F) (n + 1) + (0 : F) < fieldNatCast (F := F) (n + 1) + (1 : F) :=
      OrderedField.add_lt_add_left h2 (fieldNatCast (F := F) (n + 1))
    rw [add_zero] at h3
    exact OrderedField.lt_trans h1 h3

theorem fieldNatCast_pos_of_pos {n : Nat} (hn : 0 < n) : (0 : F) < fieldNatCast n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n' => exact fieldNatCast_pos_succ n'

theorem fieldNatCast_nonneg : ∀ n : Nat, (0 : F) ≤ fieldNatCast n
  | 0 => le_refl 0
  | n + 1 => le_of_lt (fieldNatCast_pos_succ n)

theorem fieldNatCast_ne_zero_of_pos {n : Nat} (hn : 0 < n) :
    fieldNatCast (F := F) n ≠ 0 :=
  ne_of_gt (fieldNatCast_pos_of_pos hn)

theorem fieldNatCast_fact_pos (n : Nat) : (0 : F) < fieldNatCast (natFact n) :=
  fieldNatCast_pos_of_pos (natFact_pos n)

theorem fieldNatCast_fact_ne_zero (n : Nat) : fieldNatCast (F := F) (natFact n) ≠ 0 :=
  ne_of_gt (fieldNatCast_fact_pos n)

theorem fieldNatCast_le_of_le {a b : Nat} (h : a ≤ b) :
    fieldNatCast (F := F) a ≤ fieldNatCast b := by
  have hd : a + (b - a) = b := z_nat_add_sub_cancel' h
  rw [← hd, fieldNatCast_add]
  have hn : (0 : F) ≤ fieldNatCast (b - a) := fieldNatCast_nonneg (b - a)
  exact hyst_sub_nonneg_iff.mp (by
    rw [add_comm (fieldNatCast a), sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    exact hn)

theorem fieldNatCast_lt_of_lt {a b : Nat} (h : a < b) :
    fieldNatCast (F := F) a < fieldNatCast b := by
  have h1 : a + 1 ≤ b := h
  have hle : fieldNatCast (F := F) (a + 1) ≤ fieldNatCast b := fieldNatCast_le_of_le h1
  have hlt : fieldNatCast (F := F) a < fieldNatCast (F := F) (a + 1) := by
    change fieldNatCast (F := F) a < fieldNatCast (F := F) a + (1 : F)
    have h0 : fieldNatCast (F := F) a + (0 : F) < fieldNatCast (F := F) a + (1 : F) :=
      OrderedField.add_lt_add_left OrderedField.zero_lt_one (fieldNatCast (F := F) a)
    rw [add_zero] at h0
    exact h0
  cases (le_iff_lt_or_eq _ _).mp hle with
  | inl hlt2 => exact OrderedField.lt_trans hlt hlt2
  | inr heq => rw [← heq]; exact hlt

/-- Additional elementary ordered-field helpers (`Init`-only, zero axioms). -/
private theorem ord_le_trans {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  hyst_le_trans h1 h2

theorem ord_lt_of_lt_of_le {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp h2 with
  | inl hlt => exact OrderedField.lt_trans h1 hlt
  | inr heq => rw [← heq]; exact h1

theorem ord_lt_of_le_of_lt {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp h1 with
  | inl hlt => exact OrderedField.lt_trans hlt h2
  | inr heq => rw [heq]; exact h2

private theorem ord_add_le_add_left {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (OrderedField.add_lt_add_left hlt c)
  | inr heq => rw [heq]; exact le_refl (c + b)

theorem ord_add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact ord_add_le_add_left h c

theorem ord_add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  ord_le_trans (ord_add_le_add_right h1 c) (ord_add_le_add_left h2 b)

theorem ord_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  cases (le_iff_lt_or_eq 0 c).mp hc with
  | inl hcpos =>
    cases (le_iff_lt_or_eq a b).mp hab with
    | inl hlt => exact le_of_lt (mul_lt_mul_of_pos_left hlt hcpos)
    | inr heq => rw [heq]; exact le_refl _
  | inr hcz =>
    rw [← hcz, zero_mul, zero_mul]
    exact le_refl 0

theorem ord_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact ord_mul_le_mul_of_nonneg_left hab hc

theorem ord_mul_le_mul_nonneg {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d)
    (ha : (0 : F) ≤ a) (hd : (0 : F) ≤ d) : a * c ≤ b * d :=
  ord_le_trans (ord_mul_le_mul_of_nonneg_left h2 ha) (ord_mul_le_mul_of_nonneg_right h1 hd)

theorem ord_neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  apply hyst_sub_nonneg_iff.mp
  rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
  exact hyst_sub_nonneg_iff.mpr h

theorem ord_neg_lt_neg {a b : F} (h : a < b) : -b < -a := by
  apply lt_of_sub_pos
  rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
  exact sub_pos_of_lt h

theorem ord_mul_left_cancel {a b c : F} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  calc b
    _ = 1 * b := (one_mul b).symm
    _ = (inv a * a) * b := by rw [inv_mul_cancel ha]
    _ = inv a * (a * b) := mul_assoc _ _ _
    _ = inv a * (a * c) := by rw [h]
    _ = (inv a * a) * c := (mul_assoc _ _ _).symm
    _ = 1 * c := by rw [inv_mul_cancel ha]
    _ = c := one_mul c

private theorem ord_inv_le_inv_of_pos {a b : F} (ha : (0 : F) < a) (hab : a ≤ b) :
    inv b ≤ inv a := by
  have hb : (0 : F) < b := ord_lt_of_lt_of_le ha hab
  have h1 : (0 : F) ≤ inv a * inv b := le_of_lt (OrderedField.mul_pos (inv_pos ha) (inv_pos hb))
  have h2 := ord_mul_le_mul_of_nonneg_left hab h1
  have hl : (inv a * inv b) * a = inv b := by
    rw [mul_assoc, mul_comm (inv b) a, ← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul]
  have hr : (inv a * inv b) * b = inv a := by
    rw [mul_assoc, inv_mul_cancel (ne_of_gt hb), mul_one]
  rw [hl, hr] at h2
  exact h2

theorem ord_inv_lt_inv_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    inv b < inv a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have h1 : (0 : F) < inv a * inv b := OrderedField.mul_pos (inv_pos ha) (inv_pos hb)
  have h2 := mul_lt_mul_of_pos_left hab h1
  have hl : (inv a * inv b) * a = inv b := by
    rw [mul_assoc, mul_comm (inv b) a, ← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul]
  have hr : (inv a * inv b) * b = inv a := by
    rw [mul_assoc, inv_mul_cancel (ne_of_gt hb), mul_one]
  rw [hl, hr] at h2
  exact h2

theorem ord_div_le_div_of_nonneg {a b c d : F} (hb : (0 : F) < b) (hbd : b ≤ d)
    (hac : a ≤ c) (ha : (0 : F) ≤ a) : a / d ≤ c / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ord_mul_le_mul_nonneg hac (ord_inv_le_inv_of_pos hb hbd) ha (le_of_lt (inv_pos hb))

private theorem ord_div_le_div_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) < c) :
    a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ord_mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hc))

theorem ord_div_lt_div_right {a b c : F} (hab : a < b) (hc : (0 : F) < c) :
    a / c < b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hab (inv_pos hc)

theorem ord_div_eq_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hinv : inv (b * d) = inv b * inv d := by
    have hbd_ne : b * d ≠ 0 := by
      intro h0
      have h1 : inv b * (b * d) = 0 := by rw [h0, mul_zero]
      rw [← mul_assoc, inv_mul_cancel hb, one_mul] at h1
      have h2 : inv d * d = 0 := by rw [h1, mul_zero]
      rw [inv_mul_cancel hd] at h2
      exact ne_of_gt (OrderedField.zero_lt_one (F := F)) h2
    apply ord_mul_left_cancel hbd_ne
    rw [mul_inv_cancel hbd_ne]
    symm
    calc (b * d) * (inv b * inv d)
      _ = (b * inv b) * (d * inv d) := by
        rw [mul_assoc b d, ← mul_assoc d (inv b), mul_comm d (inv b),
            mul_assoc (inv b), ← mul_assoc]
      _ = 1 * 1 := by rw [mul_inv_cancel hb, mul_inv_cancel hd]
      _ = 1 := mul_one 1
  rw [hinv]
  rw [mul_assoc a (inv b), ← mul_assoc (inv b) c, mul_comm (inv b) c, mul_assoc c (inv b), ← mul_assoc]

theorem ord_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

theorem ord_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

theorem ord_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

theorem ord_div_add_div_same (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

theorem ord_div_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg, sub_eq_add_neg, add_mul, neg_mul]

private theorem ord_div_mul_right (a b c : F) : (a / c) * b = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv c) b, ← mul_assoc]

theorem ord_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem ord_sub_add_cancel (a b : F) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem ord_add_sub_cancel_right (a b : F) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem ord_le_of_mul_le_mul_right {a b c : F} (hc : (0 : F) < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  have h1 := ord_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
  rw [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one,
      mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one] at h1
  exact h1

private theorem ord_sq_pos_of_ne_zero {x : F} (hx : x ≠ 0) : (0 : F) < sq x := by
  cases OrderedField.lt_trichotomy 0 x with
  | inl hpos => exact OrderedField.mul_pos hpos hpos
  | inr hor =>
    cases hor with
    | inl heq => exact False.elim (hx heq.symm)
    | inr hneg =>
      have hn : (0 : F) < -x := neg_pos_of_neg hneg
      have hm : (0 : F) < (-x) * (-x) := OrderedField.mul_pos hn hn
      rw [neg_mul_neg] at hm
      exact hm

theorem ord_pos_of_mul_pos_right {a b : F} (hb : (0 : F) < b) (h : (0 : F) < a * b) :
    (0 : F) < a := by
  have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
  rw [zero_mul, mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one] at h1
  exact h1

theorem ord_sub_le_sub_of_le {a b c d : F} (hab : a ≤ b) (hcd : c ≤ d) :
    a - d ≤ b - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ord_add_le_add hab (ord_neg_le_neg hcd)

theorem ord_div_one (a : F) : a / (1 : F) = a := by
  rw [div_eq_mul_inv]
  have h1 : inv (1 : F) = 1 := by
    have h : (1 : F) * inv (1 : F) = 1 := mul_inv_cancel (ne_of_gt OrderedField.zero_lt_one)
    rw [one_mul] at h; exact h
  rw [h1, mul_one]

/-- Field power `x^n` over any `[OrderedField F]`. -/
def fieldPow (x : F) : Nat → F
  | 0 => 1
  | n + 1 => fieldPow x n * x

theorem fieldPow_zero (x : F) : fieldPow x 0 = 1 := rfl
theorem fieldPow_succ (x : F) (n : Nat) : fieldPow x (n + 1) = fieldPow x n * x := rfl
theorem fieldPow_one (x : F) : fieldPow x 1 = x := one_mul x

theorem fieldPow_two (x : F) : fieldPow x 2 = sq x := by
  change (1 * x) * x = x * x
  rw [one_mul]

theorem fieldPow_zero_succ (n : Nat) : fieldPow (0 : F) (n + 1) = 0 :=
  mul_zero _

theorem fieldPow_add (x : F) (a : Nat) : ∀ b : Nat,
    fieldPow x (a + b) = fieldPow x a * fieldPow x b
  | 0 => by rw [Nat.add_zero, fieldPow_zero, mul_one]
  | b + 1 => by
    rw [Nat.add_succ, fieldPow_succ, fieldPow_add x a b, fieldPow_succ, mul_assoc]

theorem fieldPow_nonneg {x : F} (hx : (0 : F) ≤ x) : ∀ n : Nat, (0 : F) ≤ fieldPow x n
  | 0 => le_of_lt OrderedField.zero_lt_one
  | n + 1 => mul_nonneg (fieldPow_nonneg hx n) hx

theorem fieldPow_pos {x : F} (hx : (0 : F) < x) : ∀ n : Nat, (0 : F) < fieldPow x n
  | 0 => OrderedField.zero_lt_one
  | n + 1 => OrderedField.mul_pos (fieldPow_pos hx n) hx

theorem fieldPow_natCast (b : Nat) : ∀ n : Nat,
    fieldPow (fieldNatCast (F := F) b) n = fieldNatCast (natPow b n)
  | 0 => fieldNatCast_one.symm
  | n + 1 => by
    rw [fieldPow_succ, fieldPow_natCast b n]
    exact (fieldNatCast_mul (natPow b n) b).symm

theorem fieldPow_div (x y : F) (hy : y ≠ 0) : ∀ n : Nat,
    fieldPow (x / y) n = fieldPow x n / fieldPow y n
  | 0 => by rw [fieldPow_zero, fieldPow_zero, fieldPow_zero, ord_div_one]
  | n + 1 => by
    rw [fieldPow_succ, fieldPow_div x y hy n, fieldPow_succ, fieldPow_succ]
    have hyn : ∀ k : Nat, fieldPow y k ≠ 0 := by
      intro k
      induction k with
      | zero => exact ne_of_gt OrderedField.zero_lt_one
      | succ k' ihk =>
        intro hz
        have hz' : fieldPow y k' * y = 0 := hz
        have h1 : (fieldPow y k' * y) * inv y = 0 := by rw [hz', zero_mul]
        rw [mul_assoc, mul_inv_cancel hy, mul_one] at h1
        exact ihk h1
    exact ord_div_eq_div_mul_div (fieldPow x n) (fieldPow y n) x y (hyn n) hy

theorem fieldPow_le_fieldPow {x y : F} (hx : (0 : F) ≤ x) (hxy : x ≤ y) :
    ∀ n : Nat, fieldPow x n ≤ fieldPow y n
  | 0 => le_refl 1
  | n + 1 =>
    ord_mul_le_mul_nonneg (fieldPow_le_fieldPow hx hxy n) hxy
      (fieldPow_nonneg hx n) (ord_le_trans hx hxy)

theorem fieldPow_lt_fieldPow {x y : F} (hx : (0 : F) ≤ x) (hxy : x < y) :
    ∀ n : Nat, fieldPow x (n + 1) < fieldPow y (n + 1)
  | 0 => by rw [fieldPow_one, fieldPow_one]; exact hxy
  | n + 1 => by
    rw [fieldPow_succ, fieldPow_succ]
    have h1 : fieldPow x (n + 1) ≤ fieldPow y (n + 1) := le_of_lt (fieldPow_lt_fieldPow hx hxy n)
    have h3 : fieldPow x (n + 1) * x ≤ fieldPow y (n + 1) * x :=
      ord_mul_le_mul_of_nonneg_right h1 hx
    have h4 : fieldPow y (n + 1) * x < fieldPow y (n + 1) * y :=
      mul_lt_mul_of_pos_left hxy (ord_lt_of_le_of_lt (fieldPow_nonneg hx (n + 1)) (fieldPow_lt_fieldPow hx hxy n))
    exact ord_lt_of_le_of_lt h3 h4

theorem fieldPow_even_nonneg (x : F) : ∀ m : Nat, (0 : F) ≤ fieldPow x (2 * m)
  | 0 => le_of_lt OrderedField.zero_lt_one
  | m + 1 => by
    have h1 : 2 * (m + 1) = 2 * m + 2 := Nat.mul_succ 2 m
    rw [h1, fieldPow_add, fieldPow_two]
    exact mul_nonneg (fieldPow_even_nonneg x m) (sq_nonneg x)

theorem fieldPow_neg_even (x : F) : ∀ m : Nat, fieldPow (-x) (2 * m) = fieldPow x (2 * m)
  | 0 => rfl
  | m + 1 => by
    have h1 : 2 * (m + 1) = 2 * m + 2 := Nat.mul_succ 2 m
    rw [h1, fieldPow_add, fieldPow_add, fieldPow_neg_even x m, fieldPow_two, fieldPow_two]
    unfold sq
    rw [neg_mul_neg]

theorem fieldPow_neg_odd (x : F) (m : Nat) :
    fieldPow (-x) (2 * m + 1) = -fieldPow x (2 * m + 1) := by
  rw [fieldPow_succ, fieldPow_succ, fieldPow_neg_even x m, mul_neg]

/-- Finite sum `∑_{k=0}^N f k` over any `[OrderedField F]` (`Init`-only). -/
def fieldSum (f : Nat → F) : Nat → F
  | 0 => f 0
  | n + 1 => fieldSum f n + f (n + 1)

theorem fieldSum_zero_eq (f : Nat → F) : fieldSum f 0 = f 0 := rfl
theorem fieldSum_succ (f : Nat → F) (n : Nat) : fieldSum f (n + 1) = fieldSum f n + f (n + 1) := rfl

theorem fieldSum_add (f g : Nat → F) : ∀ n : Nat,
    fieldSum (fun k => f k + g k) n = fieldSum f n + fieldSum g n
  | 0 => rfl
  | n + 1 => by
    rw [fieldSum_succ, fieldSum_add f g n, fieldSum_succ, fieldSum_succ]
    calc (fieldSum f n + fieldSum g n) + (f (n + 1) + g (n + 1))
      _ = fieldSum f n + (fieldSum g n + (f (n + 1) + g (n + 1))) := add_assoc _ _ _
      _ = fieldSum f n + (f (n + 1) + (fieldSum g n + g (n + 1))) := by
        rw [← add_assoc (fieldSum g n), add_comm (fieldSum g n) (f (n + 1)), add_assoc]
      _ = (fieldSum f n + f (n + 1)) + (fieldSum g n + g (n + 1)) := (add_assoc _ _ _).symm

theorem fieldSum_neg (f : Nat → F) : ∀ n : Nat,
    fieldSum (fun k => -f k) n = -fieldSum f n
  | 0 => rfl
  | n + 1 => by rw [fieldSum_succ, fieldSum_neg f n, fieldSum_succ, neg_add]

theorem fieldSum_sub (f g : Nat → F) (n : Nat) :
    fieldSum (fun k => f k - g k) n = fieldSum f n - fieldSum g n := by
  have heq : fieldSum (fun k => f k - g k) n = fieldSum (fun k => f k + (-g k)) n := by
    induction n with
    | zero => exact sub_eq_add_neg _ _
    | succ n' ih => rw [fieldSum_succ, fieldSum_succ, ih, sub_eq_add_neg]
  rw [heq, fieldSum_add, fieldSum_neg, sub_eq_add_neg]

theorem fieldSum_mul_left (c : F) (f : Nat → F) : ∀ n : Nat,
    c * fieldSum f n = fieldSum (fun k => c * f k) n
  | 0 => rfl
  | n + 1 => by rw [fieldSum_succ, mul_add, fieldSum_mul_left c f n, fieldSum_succ]

theorem fieldSum_mul_right (c : F) (f : Nat → F) : ∀ n : Nat,
    fieldSum f n * c = fieldSum (fun k => f k * c) n
  | 0 => rfl
  | n + 1 => by rw [fieldSum_succ, add_mul, fieldSum_mul_right c f n, fieldSum_succ]

theorem fieldSum_congr {f g : Nat → F} : ∀ {n : Nat},
    (∀ k : Nat, k ≤ n → f k = g k) → fieldSum f n = fieldSum g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    rw [fieldSum_succ, fieldSum_succ,
        fieldSum_congr (fun k hk => h k (Nat.le_trans hk (Nat.le_succ n))),
        h (n + 1) (Nat.le_refl (n + 1))]

theorem fieldSum_const_zero : ∀ n : Nat, fieldSum (fun _ => (0 : F)) n = 0
  | 0 => rfl
  | n + 1 => by rw [fieldSum_succ, fieldSum_const_zero n, add_zero]

theorem fieldSum_nonneg {f : Nat → F} : ∀ {n : Nat},
    (∀ k : Nat, k ≤ n → (0 : F) ≤ f k) → (0 : F) ≤ fieldSum f n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    rw [fieldSum_succ]
    exact add_nonneg
      (fieldSum_nonneg (fun k hk => h k (Nat.le_trans hk (Nat.le_succ n))))
      (h (n + 1) (Nat.le_refl (n + 1)))

theorem fieldSum_le_fieldSum {f g : Nat → F} : ∀ {n : Nat},
    (∀ k : Nat, k ≤ n → f k ≤ g k) → fieldSum f n ≤ fieldSum g n
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    rw [fieldSum_succ, fieldSum_succ]
    exact ord_add_le_add
      (fieldSum_le_fieldSum (fun k hk => h k (Nat.le_trans hk (Nat.le_succ n))))
      (h (n + 1) (Nat.le_refl (n + 1)))

theorem fieldSum_mono_of_nonneg {f : Nat → F} (hpos : ∀ k : Nat, (0 : F) ≤ f k)
    {m n : Nat} (hmn : m ≤ n) : fieldSum f m ≤ fieldSum f n := by
  induction hmn with
  | refl => exact le_refl _
  | @step n' _ ih =>
    rw [fieldSum_succ]
    have hstep := ord_add_le_add_left (hpos (n' + 1)) (fieldSum f n')
    rw [add_zero] at hstep
    exact ord_le_trans ih hstep

theorem fieldSum_split_head (f : Nat → F) : ∀ n : Nat,
    fieldSum f (n + 1) = f 0 + fieldSum (fun k => f (k + 1)) n
  | 0 => rfl
  | n + 1 => by rw [fieldSum_succ, fieldSum_split_head f n, fieldSum_succ, add_assoc]

theorem fieldSum_add_range (f : Nat → F) (a : Nat) : ∀ d : Nat,
    fieldSum f (a + d) = fieldSum f a + (match d with | 0 => 0 | d' + 1 => fieldSum (fun k => f (a + 1 + k)) d')
  | 0 => by rw [Nat.add_zero, add_zero]
  | 1 => by
    show fieldSum f (a + 1) = fieldSum f a + f (a + 1 + 0)
    rw [fieldSum_succ, Nat.add_zero]
  | d + 2 => by
    have hprev := fieldSum_add_range f a (d + 1)
    show fieldSum f (a + (d + 1) + 1) = fieldSum f a + fieldSum (fun k => f (a + 1 + k)) (d + 1)
    rw [fieldSum_succ, hprev, fieldSum_succ, add_assoc]
    have hidx : a + 1 + (d + 1) = a + (d + 1) + 1 := by
      calc a + 1 + (d + 1) = a + (1 + (d + 1)) := Nat.add_assoc a 1 (d + 1)
        _ = a + ((d + 1) + 1) := by rw [Nat.add_comm 1 (d + 1)]
        _ = a + (d + 1) + 1 := (Nat.add_assoc a (d + 1) 1).symm
    rw [hidx]

theorem fieldSum_geom_half : ∀ d : Nat,
    fieldSum (fun k => fieldPow ((1 : F) / 2) (k + 1)) d =
    1 - fieldPow ((1 : F) / 2) (d + 1)
  | 0 => by
    rw [fieldSum_zero_eq, fieldPow_one]
    have h2 : (1 : F) - 1 / 2 = 1 / 2 := by
      apply add_right_cancel (c := (1 : F) / 2)
      rw [ord_sub_add_cancel, ord_div_add_div_same]
      have h11 : (1 : F) + 1 = 2 := rfl
      rw [h11, ord_div_self two_ne_zero]
    exact h2.symm
  | d + 1 => by
    rw [fieldSum_succ, fieldSum_geom_half d]
    have hhalf : fieldPow ((1 : F) / 2) (d + 2) =
        fieldPow ((1 : F) / 2) (d + 1) * ((1 : F) / 2) := rfl
    rw [hhalf]
    have hsplit : fieldPow ((1 : F) / 2) (d + 1) =
        fieldPow ((1 : F) / 2) (d + 1) * (1 / 2) + fieldPow ((1 : F) / 2) (d + 1) * (1 / 2) := by
      rw [← mul_add, ord_div_add_div_same]
      have h11 : (1 : F) + 1 = 2 := rfl
      rw [h11, ord_div_self two_ne_zero, mul_one]
    apply add_right_cancel (c := fieldPow ((1 : F) / 2) (d + 1) * (1 / 2))
    rw [ord_sub_add_cancel]
    calc (1 - fieldPow ((1 : F) / 2) (d + 1) +
            fieldPow ((1 : F) / 2) (d + 1) * (1 / 2)) +
            fieldPow ((1 : F) / 2) (d + 1) * (1 / 2)
      _ = (1 - fieldPow ((1 : F) / 2) (d + 1)) +
            (fieldPow ((1 : F) / 2) (d + 1) * (1 / 2) +
             fieldPow ((1 : F) / 2) (d + 1) * (1 / 2)) := add_assoc _ _ _
      _ = (1 - fieldPow ((1 : F) / 2) (d + 1)) + fieldPow ((1 : F) / 2) (d + 1) := by
        rw [← hsplit]
      _ = 1 := ord_sub_add_cancel _ _

section AbsFHelpers

variable [DecidableRel (fun a b : F => a < b)]

theorem absF_of_lt {x : F} (hx : x < 0) : absF x = -x := by
  unfold absF
  split
  · rfl
  · rename_i h; exact False.elim (h hx)

private theorem absF_of_ge {x : F} (hx : (0 : F) ≤ x) : absF x = x :=
  absF_of_nonneg hx

theorem neg_le_absF (x : F) : -x ≤ absF x := by
  unfold absF
  split
  · exact le_refl (-x)
  · rename_i h
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt => exact False.elim (h hlt)
    | inr hor =>
      cases hor with
      | inl heq => rw [heq, neg_zero]; exact le_refl 0
      | inr hgt =>
        have hn : -x < 0 := by have := ord_neg_lt_neg hgt; rw [neg_zero] at this; exact this
        exact ord_le_trans (le_of_lt hn) (le_of_lt hgt)

theorem le_absF (x : F) : x ≤ absF x := by
  unfold absF
  split
  · rename_i hlt
    exact ord_le_trans (le_of_lt hlt) (le_of_lt (neg_pos_of_neg hlt))
  · exact le_refl x

theorem ord_absF_le_iff {x b : F} : absF x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  constructor
  · intro h
    refine ⟨?_, ord_le_trans (le_absF x) h⟩
    have hn : -x ≤ b := ord_le_trans (neg_le_absF x) h
    have := ord_neg_le_neg hn
    rw [neg_neg] at this
    exact this
  · rintro ⟨h1, h2⟩
    unfold absF
    split
    · have := ord_neg_le_neg h1; rw [neg_neg] at this; exact this
    · exact h2

theorem absF_neg (x : F) : absF (-x) = absF x := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hlt =>
    rw [absF_of_lt hlt, absF_of_ge (le_of_lt (neg_pos_of_neg hlt))]
  | inr hor =>
    cases hor with
    | inl heq => rw [heq, neg_zero]
    | inr hgt =>
      have hn : -x < 0 := by have := ord_neg_lt_neg hgt; rw [neg_zero] at this; exact this
      rw [absF_of_lt hn, neg_neg, absF_of_ge (le_of_lt hgt)]

theorem absF_sub_comm (a b : F) : absF (a - b) = absF (b - a) := by
  rw [← neg_sub b a, absF_neg]

theorem absF_add_le (x y : F) : absF (x + y) ≤ absF x + absF y := by
  apply (ord_absF_le_iff).mpr
  constructor
  · rw [neg_add]
    have hx : -absF x ≤ x := by have := ord_neg_le_neg (neg_le_absF x); rw [neg_neg] at this; exact this
    have hy : -absF y ≤ y := by have := ord_neg_le_neg (neg_le_absF y); rw [neg_neg] at this; exact this
    exact ord_add_le_add hx hy
  · exact ord_add_le_add (le_absF x) (le_absF y)

theorem absF_mul (x y : F) : absF (x * y) = absF x * absF y := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hx =>
    cases OrderedField.lt_trichotomy y 0 with
    | inl hy =>
      rw [absF_of_lt hx, absF_of_lt hy, neg_mul_neg]
      exact absF_of_ge (le_of_lt (by
        have := OrderedField.mul_pos (neg_pos_of_neg hx) (neg_pos_of_neg hy)
        rw [neg_mul_neg] at this; exact this))
    | inr hor =>
      cases hor with
      | inl hy0 => rw [hy0, mul_zero, absF_of_ge (le_refl 0), mul_zero]
      | inr hy =>
        rw [absF_of_lt hx, absF_of_ge (le_of_lt hy), neg_mul]
        have hlt : x * y < 0 := by
          have := OrderedField.mul_pos (neg_pos_of_neg hx) hy
          rw [neg_mul] at this
          have h := ord_neg_lt_neg this; rw [neg_neg] at h
          have hz : -(0 : F) = 0 := neg_zero
          exact hz ▸ h
        exact absF_of_lt hlt
  | inr horx =>
    cases horx with
    | inl hx0 => rw [hx0, zero_mul, absF_of_ge (le_refl 0), zero_mul]
    | inr hx =>
      cases OrderedField.lt_trichotomy y 0 with
      | inl hy =>
        rw [absF_of_ge (le_of_lt hx), absF_of_lt hy, mul_neg]
        have hlt : x * y < 0 := by
          have := OrderedField.mul_pos hx (neg_pos_of_neg hy)
          rw [mul_neg] at this
          have h := ord_neg_lt_neg this; rw [neg_neg] at h
          have hz : -(0 : F) = 0 := neg_zero
          exact hz ▸ h
        exact absF_of_lt hlt
      | inr hory =>
        cases hory with
        | inl hy0 => rw [hy0, mul_zero, absF_of_ge (le_refl 0), mul_zero]
        | inr hy =>
          rw [absF_of_ge (le_of_lt hx), absF_of_ge (le_of_lt hy)]
          exact absF_of_ge (le_of_lt (OrderedField.mul_pos hx hy))

theorem absF_inv_of_pos {x : F} (hx : (0 : F) < x) : absF (inv x) = inv x :=
  absF_of_ge (le_of_lt (inv_pos hx))

theorem absF_div_of_pos {x y : F} (hy : (0 : F) < y) : absF (x / y) = absF x / y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, absF_mul, absF_inv_of_pos hy]

theorem absF_fieldPow (x : F) : ∀ n : Nat, absF (fieldPow x n) = fieldPow (absF x) n
  | 0 => absF_of_ge (le_of_lt OrderedField.zero_lt_one)
  | n + 1 => by rw [fieldPow_succ, fieldPow_succ, absF_mul, absF_fieldPow x n]

theorem absF_fieldSum_le (f : Nat → F) : ∀ n : Nat,
    absF (fieldSum f n) ≤ fieldSum (fun k => absF (f k)) n
  | 0 => le_refl _
  | n + 1 => by
    rw [fieldSum_succ, fieldSum_succ]
    exact ord_le_trans (absF_add_le _ _) (ord_add_le_add_right (absF_fieldSum_le f n) _)

end AbsFHelpers

/-! ## Section 2: Exact Exponential Taylor Series `expTaylor` over ANY `[OrderedField F]` -/

/-- `k`-th term of the exponential Taylor series: `x^k / k!`. -/
def expTerm (x : F) (k : Nat) : F :=
  fieldPow x k / fieldNatCast (natFact k)

/-- `N`-th partial sum of the exponential Taylor series: `∑_{k=0}^N x^k / k!`. -/
def expTaylor (x : F) (N : Nat) : F :=
  fieldSum (expTerm x) N

theorem expTerm_zero_idx (x : F) : expTerm x 0 = 1 := by
  unfold expTerm fieldPow natFact
  rw [fieldNatCast_one, ord_div_one]

theorem expTerm_one_idx (x : F) : expTerm x 1 = x := by
  unfold expTerm
  rw [fieldPow_one]
  have h1 : natFact 1 = 1 := rfl
  rw [h1, fieldNatCast_one, ord_div_one]

theorem expTerm_two_idx (x : F) : expTerm x 2 = sq x / 2 := by
  unfold expTerm
  rw [fieldPow_two]
  change sq x / fieldNatCast 2 = sq x / 2
  rw [fieldNatCast_two]

theorem expTerm_zero_base_succ (k : Nat) : expTerm (0 : F) (k + 1) = 0 := by
  unfold expTerm
  rw [fieldPow_zero_succ, ord_zero_div]

theorem expTerm_step (x : F) (k : Nat) :
    expTerm x (k + 1) = expTerm x k * (x / fieldNatCast (k + 1)) := by
  unfold expTerm
  rw [fieldPow_succ]
  have hfact : fieldNatCast (F := F) (natFact (k + 1)) =
      fieldNatCast (k + 1) * fieldNatCast (natFact k) :=
    fieldNatCast_mul (k + 1) (natFact k)
  rw [hfact, mul_comm (fieldNatCast (k + 1)) (fieldNatCast (natFact k))]
  exact (ord_div_eq_div_mul_div (fieldPow x k) (fieldNatCast (natFact k)) x (fieldNatCast (k + 1))
    (fieldNatCast_fact_ne_zero k) (fieldNatCast_ne_zero_of_pos (Nat.succ_pos k))).symm

theorem expTerm_nonneg {x : F} (hx : (0 : F) ≤ x) (k : Nat) :
    (0 : F) ≤ expTerm x k := by
  unfold expTerm
  rw [div_eq_mul_inv]
  exact mul_nonneg (fieldPow_nonneg hx k) (le_of_lt (inv_pos (fieldNatCast_fact_pos k)))

theorem expTerm_pos {x : F} (hx : (0 : F) < x) (k : Nat) :
    (0 : F) < expTerm x k := by
  unfold expTerm
  exact div_pos (fieldPow_pos hx k) (fieldNatCast_fact_pos k)

theorem expTerm_neg_even (x : F) (m : Nat) : expTerm (-x) (2 * m) = expTerm x (2 * m) := by
  unfold expTerm
  rw [fieldPow_neg_even]

theorem expTerm_neg_odd (x : F) (m : Nat) : expTerm (-x) (2 * m + 1) = -expTerm x (2 * m + 1) := by
  unfold expTerm
  rw [fieldPow_neg_odd, ord_neg_div]

theorem expTerm_even_nonneg (x : F) (m : Nat) : (0 : F) ≤ expTerm x (2 * m) := by
  unfold expTerm
  rw [div_eq_mul_inv]
  exact mul_nonneg (fieldPow_even_nonneg x m) (le_of_lt (inv_pos (fieldNatCast_fact_pos (2 * m))))

theorem expTerm_absF [DecidableRel (fun a b : F => a < b)] (x : F) (k : Nat) :
    absF (expTerm x k) = expTerm (absF x) k := by
  unfold expTerm
  rw [absF_div_of_pos (fieldNatCast_fact_pos k), absF_fieldPow]

theorem expTaylor_zero : ∀ N : Nat, expTaylor (0 : F) N = 1
  | 0 => expTerm_zero_idx 0
  | N + 1 => by
    unfold expTaylor
    rw [fieldSum_succ]
    change expTaylor (0 : F) N + expTerm (0 : F) (N + 1) = 1
    rw [expTaylor_zero N, expTerm_zero_base_succ N, add_zero]

theorem expTaylor_one_add_le {x : F} (hx : (0 : F) ≤ x) :
    ∀ N : Nat, 1 + x ≤ expTaylor x (N + 1)
  | 0 => by
    change 1 + x ≤ expTerm x 0 + expTerm x 1
    rw [expTerm_zero_idx, expTerm_one_idx]
    exact le_refl (1 + x)
  | N + 1 => by
    unfold expTaylor
    rw [fieldSum_succ]
    have hstep := ord_add_le_add_left (expTerm_nonneg hx (N + 2)) (expTaylor x (N + 1))
    rw [add_zero] at hstep
    exact ord_le_trans (expTaylor_one_add_le hx N) hstep

theorem expTaylor_one_add_lt {x : F} (hx : (0 : F) < x) :
    ∀ N : Nat, 1 + x < expTaylor x (N + 2)
  | 0 => by
    change 1 + x < (expTerm x 0 + expTerm x 1) + expTerm x 2
    rw [expTerm_zero_idx, expTerm_one_idx]
    have h := OrderedField.add_lt_add_left (expTerm_pos hx 2) (1 + x)
    rw [add_zero] at h
    exact h
  | N + 1 => by
    unfold expTaylor
    rw [fieldSum_succ]
    have hstep := ord_add_le_add_left (expTerm_nonneg (le_of_lt hx) (N + 3)) (expTaylor x (N + 2))
    rw [add_zero] at hstep
    exact ord_lt_of_lt_of_le (expTaylor_one_add_lt hx N) hstep

theorem expTaylor_pos_of_nonneg {x : F} (hx : (0 : F) ≤ x) :
    ∀ N : Nat, (0 : F) < expTaylor x N
  | 0 => by
    change (0 : F) < expTerm x 0
    rw [expTerm_zero_idx]
    exact OrderedField.zero_lt_one
  | N + 1 => by
    have h2 : (0 : F) < 1 + x := by
      have h := ord_add_le_add_left hx (1 : F)
      rw [add_zero] at h
      exact ord_lt_of_lt_of_le OrderedField.zero_lt_one h
    exact ord_lt_of_lt_of_le h2 (expTaylor_one_add_le hx N)

theorem expTaylor_strict_mono_nonneg {x y : F} (hx : (0 : F) ≤ x) (hxy : x < y) :
    ∀ N : Nat, expTaylor x (N + 1) < expTaylor y (N + 1)
  | 0 => by
    change expTerm x 0 + expTerm x 1 < expTerm y 0 + expTerm y 1
    rw [expTerm_zero_idx, expTerm_zero_idx, expTerm_one_idx, expTerm_one_idx]
    exact OrderedField.add_lt_add_left hxy 1
  | N + 1 => by
    unfold expTaylor
    rw [fieldSum_succ, fieldSum_succ]
    change expTaylor x (N + 1) + expTerm x (N + 2) < expTaylor y (N + 1) + expTerm y (N + 2)
    have h1 := expTaylor_strict_mono_nonneg hx hxy N
    have h2 : expTerm x (N + 2) ≤ expTerm y (N + 2) := by
      unfold expTerm
      exact ord_div_le_div_right (le_of_lt (fieldPow_lt_fieldPow hx hxy (N + 1))) (fieldNatCast_fact_pos (N + 2))
    exact ord_lt_of_lt_of_le
      (by rw [add_comm (expTaylor x (N + 1)), add_comm (expTaylor y (N + 1))]
          exact OrderedField.add_lt_add_left h1 (expTerm x (N + 2)))
      (ord_add_le_add_left h2 (expTaylor y (N + 1)))

theorem expTaylor_mono_nonneg {x y : F} (hx : (0 : F) ≤ x) (hxy : x ≤ y) :
    ∀ N : Nat, expTaylor x N ≤ expTaylor y N
  | 0 => by
    change expTerm x 0 ≤ expTerm y 0
    rw [expTerm_zero_idx, expTerm_zero_idx]
    exact le_refl 1
  | N + 1 => by
    unfold expTaylor
    rw [fieldSum_succ, fieldSum_succ]
    apply ord_add_le_add (expTaylor_mono_nonneg hx hxy N)
    unfold expTerm
    exact ord_div_le_div_right (fieldPow_le_fieldPow hx hxy (N + 1)) (fieldNatCast_fact_pos (N + 1))

theorem expTaylor_mono_deg {x : F} (hx : (0 : F) ≤ x) {m n : Nat} (hmn : m ≤ n) :
    expTaylor x m ≤ expTaylor x n :=
  fieldSum_mono_of_nonneg (expTerm_nonneg hx) hmn

/-! ### Exact Binomial Convolution Identity & Cauchy-Product Remainder -/

/-- Exact finite binomial convolution identity:
    `(x + y)^m / m! = ∑_{j=0}^m (x^j / j!) * (y^{m-j} / (m-j)!)`. -/
theorem expTerm_add_eq_conv (x y : F) : ∀ m : Nat,
    expTerm (x + y) m = fieldSum (fun j => expTerm x j * expTerm y (m - j)) m
  | 0 => by
    change expTerm (x + y) 0 = expTerm x 0 * expTerm y 0
    rw [expTerm_zero_idx, expTerm_zero_idx, expTerm_zero_idx, one_mul]
  | m + 1 => by
    have hm1_pos : (0 : F) < fieldNatCast (m + 1) := fieldNatCast_pos_succ m
    have hm1_ne : fieldNatCast (F := F) (m + 1) ≠ 0 := ne_of_gt hm1_pos
    apply ord_mul_left_cancel hm1_ne
    have hconv_step : ∀ (a : F) (k : Nat),
          fieldNatCast (k + 1) * expTerm a (k + 1) = a * expTerm a k := by
        intro a k
        rw [expTerm_step, ← mul_assoc, mul_comm (fieldNatCast (k + 1)) (expTerm a k),
            mul_assoc, mul_comm (fieldNatCast (k + 1)),
            div_mul_cancel _ (fieldNatCast_ne_zero_of_pos (Nat.succ_pos k)), mul_comm]
    have hl : fieldNatCast (m + 1) * expTerm (x + y) (m + 1) =
        (x + y) * expTerm (x + y) m := hconv_step (x + y) m
    have hr : fieldNatCast (m + 1) * fieldSum (fun j => expTerm x j * expTerm y (m + 1 - j)) (m + 1) =
        fieldSum (fun j => fieldNatCast j * expTerm x j * expTerm y (m + 1 - j)) (m + 1) +
        fieldSum (fun j => expTerm x j * (fieldNatCast (m + 1 - j) * expTerm y (m + 1 - j))) (m + 1) := by
      rw [fieldSum_mul_left, ← fieldSum_add]
      apply fieldSum_congr
      intro j hj
      have hsum_nat : j + (m + 1 - j) = m + 1 := by rw [Nat.add_comm j, nat_sub_add_cancel hj]
      calc fieldNatCast (m + 1) * (expTerm x j * expTerm y (m + 1 - j))
        _ = (fieldNatCast j + fieldNatCast (m + 1 - j)) * (expTerm x j * expTerm y (m + 1 - j)) := by
          rw [← fieldNatCast_add, hsum_nat]
        _ = fieldNatCast j * (expTerm x j * expTerm y (m + 1 - j)) +
            fieldNatCast (m + 1 - j) * (expTerm x j * expTerm y (m + 1 - j)) := add_mul _ _ _
        _ = fieldNatCast j * expTerm x j * expTerm y (m + 1 - j) +
            expTerm x j * (fieldNatCast (m + 1 - j) * expTerm y (m + 1 - j)) := by
          rw [← mul_assoc (fieldNatCast j), ← mul_assoc (fieldNatCast (m + 1 - j)),
              mul_comm (fieldNatCast (m + 1 - j)) (expTerm x j), mul_assoc (expTerm x j)]
    have hsum1 :
        fieldSum (fun j => fieldNatCast j * expTerm x j * expTerm y (m + 1 - j)) (m + 1) =
        x * fieldSum (fun j => expTerm x j * expTerm y (m - j)) m := by
      rw [fieldSum_split_head, fieldNatCast_zero, zero_mul, zero_mul, zero_add, fieldSum_mul_left]
      apply fieldSum_congr
      intro k _
      have hsub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
      rw [hsub, hconv_step x k, mul_assoc]
    have hsum2 :
        fieldSum (fun j => expTerm x j * (fieldNatCast (m + 1 - j) * expTerm y (m + 1 - j))) (m + 1) =
        y * fieldSum (fun j => expTerm x j * expTerm y (m - j)) m := by
      rw [fieldSum_succ, Nat.sub_self, fieldNatCast_zero, zero_mul, mul_zero, add_zero, fieldSum_mul_left]
      apply fieldSum_congr
      intro k hk
      have hsub : m + 1 - k = (m - k) + 1 := z_nat_succ_sub hk
      rw [hsub, hconv_step y (m - k), ← mul_assoc, mul_comm (expTerm x k) y, mul_assoc]
    rw [hl, hr, hsum1, hsum2, ← add_mul, ← expTerm_add_eq_conv x y m]

/-- Upper-triangle Cauchy remainder term: `f i j` if `N < i + j`, else `0`. -/
def cauchyRem (f : Nat → Nat → F) (N i j : Nat) : F :=
  if N < i + j then f i j else 0

theorem fieldSum_diag_eq_cauchy (f : Nat → Nat → F) : ∀ N : Nat,
    fieldSum (fun i => fieldSum (fun j => f i j) N) N =
    fieldSum (fun m => fieldSum (fun i => f i (m - i)) m) N +
    fieldSum (fun i => fieldSum (fun j => cauchyRem f N i j) N) N
  | 0 => by
    change f 0 0 = f 0 0 + (if 0 < 0 + 0 then f 0 0 else 0)
    have hif : (if 0 < 0 + 0 then f 0 0 else 0) = 0 := by
      split
      · rename_i ht; exact False.elim (Nat.lt_irrefl 0 ht)
      · rfl
    rw [hif, add_zero]
  | N + 1 => by
    have hsq_split :
        fieldSum (fun i => fieldSum (fun j => f i j) (N + 1)) (N + 1) =
        fieldSum (fun i => fieldSum (fun j => f i j) N) N +
        (fieldSum (fun i => f i (N + 1)) N + fieldSum (fun j => f (N + 1) j) (N + 1)) := by
      rw [fieldSum_succ]
      have hrow : fieldSum (fun i => fieldSum (fun j => f i j) (N + 1)) N =
          fieldSum (fun i => fieldSum (fun j => f i j) N) N +
          fieldSum (fun i => f i (N + 1)) N := by
        have hstep := fieldSum_congr (n := N)
          (f := fun i => fieldSum (fun j => f i j) (N + 1))
          (g := fun i => fieldSum (fun j => f i j) N + f i (N + 1))
          (fun _ _ => fieldSum_succ _ N)
        rw [hstep, fieldSum_add]
      rw [hrow, add_assoc]
    have hrem_split : ∀ i j : Nat, i ≤ N → j ≤ N →
        cauchyRem f N i j =
        (if i + j = N + 1 then f i j else 0) + cauchyRem f (N + 1) i j := by
      intro i j _ _
      unfold cauchyRem
      cases Nat.lt_or_ge N (i + j) with
      | inl hlt =>
        have h1 : (if N < i + j then f i j else 0) = f i j := by
          split
          · rfl
          · rename_i hn; exact False.elim (hn hlt)
        cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with
        | inl heq =>
          have h2 : (if i + j = N + 1 then f i j else 0) = f i j := by
            split
            · rfl
            · rename_i hn; exact False.elim (hn heq.symm)
          have h3 : (if N + 1 < i + j then f i j else 0) = 0 := by
            split
            · rename_i ht; exact False.elim (Nat.lt_irrefl _ (heq ▸ ht))
            · rfl
          rw [h1, h2, h3, add_zero]
        | inr hgt =>
          have h2 : (if i + j = N + 1 then f i j else 0) = 0 := by
            split
            · rename_i ht; exact False.elim (Nat.lt_irrefl _ (ht ▸ hgt))
            · rfl
          have h3 : (if N + 1 < i + j then f i j else 0) = f i j := by
            split
            · rfl
            · rename_i hn; exact False.elim (hn hgt)
          rw [h1, h2, h3, zero_add]
      | inr hle =>
        have h1 : (if N < i + j then f i j else 0) = 0 := by
          split
          · rename_i ht; exact False.elim (Nat.not_lt_of_ge hle ht)
          · rfl
        have h2 : (if i + j = N + 1 then f i j else 0) = 0 := by
          split
          · rename_i ht; exact False.elim (Nat.not_lt_of_ge hle (ht ▸ Nat.lt_succ_self N))
          · rfl
        have h3 : (if N + 1 < i + j then f i j else 0) = 0 := by
          split
          · rename_i ht; exact False.elim (Nat.not_lt_of_ge hle (Nat.lt_trans (Nat.lt_succ_self N) ht))
          · rfl
        rw [h1, h2, h3, zero_add]
    have hdiag_inner : ∀ i : Nat, i ≤ N →
        fieldSum (fun j => if i + j = N + 1 then f i j else 0) N =
        if i = 0 then 0 else f i (N + 1 - i) := by
      intro i hi
      cases i with
      | zero =>
        have hc : fieldSum (fun j => if 0 + j = N + 1 then f 0 j else 0) N =
            fieldSum (fun _ => (0 : F)) N := by
          apply fieldSum_congr
          intro j hj
          split
          · rename_i ht
            rw [Nat.zero_add] at ht
            exact False.elim (Nat.not_lt_of_ge hj (ht ▸ Nat.lt_succ_self N))
          · rfl
        rw [hc, fieldSum_const_zero]
        split
        · rfl
        · rename_i hn; exact False.elim (hn rfl)
      | succ i' =>
        have hif_rhs : (if i' + 1 = 0 then (0 : F) else f (i' + 1) (N + 1 - (i' + 1))) =
            f (i' + 1) (N - i') := by
          split
          · rename_i ht; exact False.elim (z_nat_succ_ne_zero i' ht)
          · rw [Nat.succ_sub_succ]
        rw [hif_rhs]
        have hle_i : i' ≤ N := Nat.le_of_succ_le hi
        have hsum_i : (i' + 1) + (N - i') = N + 1 := by
          calc (i' + 1) + (N - i') = (i' + (N - i')) + 1 := by
                rw [Nat.add_assoc, Nat.add_comm 1 (N - i'), ← Nat.add_assoc]
            _ = N + 1 := by rw [Nat.add_comm i' (N - i'), nat_sub_add_cancel hle_i]
        have hgen : ∀ n : Nat, (N - i') ≤ n →
            fieldSum (fun j => if (i' + 1) + j = N + 1 then f (i' + 1) j else 0) n =
            f (i' + 1) (N - i') := by
          intro n hn
          induction n with
          | zero =>
            have h0 : N - i' = 0 := Nat.eq_zero_of_le_zero hn
            change (if (i' + 1) + 0 = N + 1 then f (i' + 1) 0 else 0) = f (i' + 1) (N - i')
            rw [h0]
            rw [h0] at hsum_i
            split
            · rfl
            · rename_i hf; exact False.elim (hf hsum_i)
          | succ n' ih =>
            rw [fieldSum_succ]
            cases Nat.eq_or_lt_of_le hn with
            | inl heq =>
              have hprev : fieldSum (fun j => if (i' + 1) + j = N + 1 then f (i' + 1) j else 0) n' =
                  fieldSum (fun _ => (0 : F)) n' := by
                apply fieldSum_congr
                intro j hj
                split
                · rename_i ht
                  have hlt : j < N - i' := by rw [heq]; exact Nat.lt_succ_of_le hj
                  have hlt2 : (i' + 1) + j < N + 1 := by
                    rw [← hsum_i]; exact Nat.add_lt_add_left hlt (i' + 1)
                  exact False.elim (Nat.lt_irrefl _ (ht ▸ hlt2))
                · rfl
              rw [hprev, fieldSum_const_zero, zero_add]
              have hmatch : (i' + 1) + (n' + 1) = N + 1 := by rw [← heq]; exact hsum_i
              split
              · rw [heq]
              · rename_i hf; exact False.elim (hf hmatch)
            | inr hlt =>
              rw [ih (Nat.le_of_lt_succ hlt)]
              have hne : (i' + 1) + (n' + 1) ≠ N + 1 := by
                intro ht
                rw [← hsum_i] at ht
                exact Nat.lt_irrefl _ ((z_nat_add_left_cancel ht) ▸ hlt)
              split
              · rename_i ht; exact False.elim (hne ht)
              · exact add_zero _
        exact hgen N (Nat.sub_le N i')
    have hrem_N_split :
        fieldSum (fun i => fieldSum (fun j => cauchyRem f N i j) N) N =
        fieldSum (fun i => if i = 0 then 0 else f i (N + 1 - i)) N +
        fieldSum (fun i => fieldSum (fun j => cauchyRem f (N + 1) i j) N) N := by
      have h1 : fieldSum (fun i => fieldSum (fun j => cauchyRem f N i j) N) N =
          fieldSum (fun i =>
            fieldSum (fun j => if i + j = N + 1 then f i j else 0) N +
            fieldSum (fun j => cauchyRem f (N + 1) i j) N) N := by
        apply fieldSum_congr
        intro i hi
        rw [fieldSum_congr (fun j hj => hrem_split i j hi hj), fieldSum_add]
      rw [h1, fieldSum_add]
      apply congrArg (· + fieldSum (fun i => fieldSum (fun j => cauchyRem f (N + 1) i j) N) N)
      exact fieldSum_congr hdiag_inner
    have hrem_N1_split :
        fieldSum (fun i => fieldSum (fun j => cauchyRem f (N + 1) i j) (N + 1)) (N + 1) =
        fieldSum (fun i => fieldSum (fun j => cauchyRem f (N + 1) i j) N) N +
        (fieldSum (fun i => cauchyRem f (N + 1) i (N + 1)) N +
         fieldSum (fun j => cauchyRem f (N + 1) (N + 1) j) (N + 1)) := by
      rw [fieldSum_succ]
      have hrow : fieldSum (fun i => fieldSum (fun j => cauchyRem f (N + 1) i j) (N + 1)) N =
          fieldSum (fun i => fieldSum (fun j => cauchyRem f (N + 1) i j) N) N +
          fieldSum (fun i => cauchyRem f (N + 1) i (N + 1)) N := by
        have hstep := fieldSum_congr (n := N)
          (f := fun i => fieldSum (fun j => cauchyRem f (N + 1) i j) (N + 1))
          (g := fun i => fieldSum (fun j => cauchyRem f (N + 1) i j) N + cauchyRem f (N + 1) i (N + 1))
          (fun _ _ => fieldSum_succ _ N)
        rw [hstep, fieldSum_add]
      rw [hrow, add_assoc]
    have hcol_border :
        fieldSum (fun i => f i (N + 1)) N =
        f 0 (N + 1) + fieldSum (fun i => cauchyRem f (N + 1) i (N + 1)) N := by
      cases N with
      | zero =>
        change f 0 1 = f 0 1 + (if 1 < 0 + 1 then f 0 1 else 0)
        split
        · rename_i ht; exact False.elim (Nat.lt_irrefl 1 ht)
        · exact (add_zero _).symm
      | succ N' =>
        rw [fieldSum_split_head (fun i => f i (N' + 2)) N',
            fieldSum_split_head (fun i => cauchyRem f (N' + 2) i (N' + 2)) N']
        have h0 : cauchyRem f (N' + 2) 0 (N' + 2) = 0 := by
          unfold cauchyRem
          split
          · rename_i ht; rw [Nat.zero_add] at ht; exact False.elim (Nat.lt_irrefl _ ht)
          · rfl
        rw [h0, zero_add]
        apply congrArg (f 0 (N' + 2) + ·)
        apply fieldSum_congr
        intro k _
        unfold cauchyRem
        split
        · rfl
        · rename_i hn
          have hlt : N' + 2 < (k + 1) + (N' + 2) := by
            rw [Nat.add_comm (k + 1) (N' + 2)]
            exact Nat.lt_add_of_pos_right (Nat.succ_pos k)
          exact False.elim (hn hlt)
    have hrow_border :
        fieldSum (fun j => f (N + 1) j) (N + 1) =
        f (N + 1) 0 + fieldSum (fun j => cauchyRem f (N + 1) (N + 1) j) (N + 1) := by
      rw [fieldSum_split_head (fun j => f (N + 1) j) N,
          fieldSum_split_head (fun j => cauchyRem f (N + 1) (N + 1) j) N]
      have h0 : cauchyRem f (N + 1) (N + 1) 0 = 0 := by
        unfold cauchyRem
        split
        · rename_i ht; rw [Nat.add_zero] at ht; exact False.elim (Nat.lt_irrefl _ ht)
        · rfl
      rw [h0, zero_add]
      apply congrArg (f (N + 1) 0 + ·)
      apply fieldSum_congr
      intro k _
      unfold cauchyRem
      split
      · rfl
      · rename_i hn
        have hlt : N + 1 < (N + 1) + (k + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos k)
        exact False.elim (hn hlt)
    have hdiag_N1 :
        fieldSum (fun i => f i (N + 1 - i)) (N + 1) =
        fieldSum (fun i => if i = 0 then 0 else f i (N + 1 - i)) N + (f 0 (N + 1) + f (N + 1) 0) := by
      cases N with
      | zero =>
        change f 0 1 + f 1 0 = (if (0 : Nat) = 0 then 0 else f 0 1) + (f 0 1 + f 1 0)
        split
        · exact (zero_add _).symm
        · rename_i hn; exact False.elim (hn rfl)
      | succ N' =>
        rw [fieldSum_succ, Nat.sub_self,
            fieldSum_split_head (fun i => f i (N' + 2 - i)) N', Nat.sub_zero,
            fieldSum_split_head (fun i => if i = 0 then 0 else f i (N' + 2 - i)) N']
        have h0 : (if (0 : Nat) = 0 then (0 : F) else f 0 (N' + 2 - 0)) = 0 := by
          split
          · rfl
          · rename_i hn; exact False.elim (hn rfl)
        have htail :
            fieldSum (fun k => if k + 1 = 0 then (0 : F) else f (k + 1) (N' + 2 - (k + 1))) N' =
            fieldSum (fun k => f (k + 1) (N' + 2 - (k + 1))) N' := by
          apply fieldSum_congr
          intro k _
          split
          · rename_i ht; exact False.elim (z_nat_succ_ne_zero k ht)
          · rfl
        rw [h0, zero_add, htail]
        calc (f 0 (N' + 2) + fieldSum (fun k => f (k + 1) (N' + 2 - (k + 1))) N') + f (N' + 2) 0
          _ = fieldSum (fun k => f (k + 1) (N' + 2 - (k + 1))) N' + (f 0 (N' + 2) + f (N' + 2) 0) := by
            rw [add_comm (f 0 (N' + 2)), add_assoc]
    rw [hsq_split, fieldSum_diag_eq_cauchy f N, hrem_N_split, hcol_border, hrow_border,
        fieldSum_succ (fun m => fieldSum (fun i => f i (m - i)) m) N, hrem_N1_split, hdiag_N1]
    let S := fieldSum (fun m => fieldSum (fun i => f i (m - i)) m) N
    let D := fieldSum (fun i => if i = 0 then 0 else f i (N + 1 - i)) N
    let R := fieldSum (fun i => fieldSum (fun j => cauchyRem f (N + 1) i j) N) N
    let C := fieldSum (fun i => cauchyRem f (N + 1) i (N + 1)) N
    let W := fieldSum (fun j => cauchyRem f (N + 1) (N + 1) j) (N + 1)
    let a := f 0 (N + 1)
    let b := f (N + 1) 0
    calc (S + (D + R)) + ((a + C) + (b + W))
      _ = S + (D + (R + ((a + b) + (C + W)))) := by
        rw [add_assoc S (D + R), add_assoc D R]
        apply congrArg (S + ·)
        apply congrArg (D + ·)
        apply congrArg (R + ·)
        calc (a + C) + (b + W)
          _ = a + (C + (b + W)) := add_assoc a C (b + W)
          _ = a + (b + (C + W)) := by rw [← add_assoc C b W, add_comm C b, add_assoc]
          _ = (a + b) + (C + W) := (add_assoc a b (C + W)).symm
      _ = S + (D + ((a + b) + (R + (C + W)))) := by
        rw [← add_assoc R (a + b), add_comm R (a + b), add_assoc]
      _ = (S + (D + (a + b))) + (R + (C + W)) := by
        rw [← add_assoc D (a + b), ← add_assoc S]

/-- Exact Cauchy-product difference formula for `expTaylor`:
    `expTaylor x N * expTaylor y N - expTaylor (x + y) N = ∑_{i=0}^N ∑_{j=0, i+j>N}^N expTerm x i * expTerm y j`. -/
theorem expTaylor_mul_sub_add_eq_rem (x y : F) (N : Nat) :
    expTaylor x N * expTaylor y N - expTaylor (x + y) N =
    fieldSum (fun i => fieldSum (fun j => cauchyRem (fun i j => expTerm x i * expTerm y j) N i j) N) N := by
  have hprod : expTaylor x N * expTaylor y N =
      fieldSum (fun i => fieldSum (fun j => expTerm x i * expTerm y j) N) N := by
    unfold expTaylor
    rw [fieldSum_mul_right]
    apply fieldSum_congr
    intro i _
    exact fieldSum_mul_left (expTerm x i) (expTerm y) N
  have hdiag : fieldSum (fun m => fieldSum (fun i => expTerm x i * expTerm y (m - i)) m) N =
      expTaylor (x + y) N := by
    unfold expTaylor
    apply fieldSum_congr
    intro m _
    exact (expTerm_add_eq_conv x y m).symm
  rw [hprod, fieldSum_diag_eq_cauchy (fun i j => expTerm x i * expTerm y j) N, hdiag,
      add_comm (expTaylor (x + y) N), ord_add_sub_cancel_right]

/-- Lower-triangle filter: `f i j` if `i + j ≤ K`, else `0`. -/
def cauchyKeep (f : Nat → Nat → F) (K i j : Nat) : F :=
  if i + j ≤ K then f i j else 0

theorem cauchyRem_cauchyKeep_self (f : Nat → Nat → F) (K i j : Nat) :
    cauchyRem (cauchyKeep f K) K i j = 0 := by
  unfold cauchyRem cauchyKeep
  split
  · rename_i hlt
    split
    · rename_i hle; exact False.elim (Nat.not_lt_of_ge hle hlt)
    · rfl
  · rfl

theorem fieldSum_cauchyKeep_eq_diag (f : Nat → Nat → F) (K : Nat) :
    fieldSum (fun i => fieldSum (fun j => cauchyKeep f K i j) K) K =
    fieldSum (fun m => fieldSum (fun i => f i (m - i)) m) K := by
  rw [fieldSum_diag_eq_cauchy (cauchyKeep f K) K]
  have hrem : fieldSum (fun i => fieldSum (fun j => cauchyRem (cauchyKeep f K) K i j) K) K = 0 := by
    rw [fieldSum_congr (fun i _ => by
          rw [fieldSum_congr (fun j _ => cauchyRem_cauchyKeep_self f K i j), fieldSum_const_zero]),
        fieldSum_const_zero]
  rw [hrem, add_zero]
  apply fieldSum_congr
  intro m hm
  apply fieldSum_congr
  intro i hi
  unfold cauchyKeep
  have hle : i + (m - i) ≤ K := by rw [z_nat_add_sub_cancel' hi]; exact hm
  split
  · rfl
  · rename_i hn; exact False.elim (hn hle)

/-- For non-negative `u, v`, `expTaylor u N * expTaylor v N ≤ expTaylor (u + v) (2 * N)`. -/
theorem expTaylor_mul_le_expTaylor_double {u v : F} (hu : (0 : F) ≤ u) (hv : (0 : F) ≤ v) (N : Nat) :
    expTaylor u N * expTaylor v N ≤ expTaylor (u + v) (2 * N) := by
  let f : Nat → Nat → F := fun i j => expTerm u i * expTerm v j
  have hnn : ∀ i j : Nat, (0 : F) ≤ cauchyKeep f (2 * N) i j := by
    intro i j
    unfold cauchyKeep
    split
    · exact mul_nonneg (expTerm_nonneg hu i) (expTerm_nonneg hv j)
    · exact le_refl 0
  have hN_le : N ≤ 2 * N := by
    have h2 : 2 * N = N + N := by rw [Nat.succ_mul, Nat.one_mul]
    rw [h2]; exact Nat.le_add_right N N
  have hprod : expTaylor u N * expTaylor v N =
      fieldSum (fun i => fieldSum (fun j => cauchyKeep f (2 * N) i j) N) N := by
    unfold expTaylor
    rw [fieldSum_mul_right]
    apply fieldSum_congr
    intro i hi
    rw [fieldSum_mul_left]
    apply fieldSum_congr
    intro j hj
    unfold cauchyKeep
    have hle : i + j ≤ 2 * N := by
      have h2 : 2 * N = N + N := by rw [Nat.succ_mul, Nat.one_mul]
      rw [h2]; exact Nat.add_le_add hi hj
    split
    · rfl
    · rename_i hn; exact False.elim (hn hle)
  have hdiag : fieldSum (fun m => fieldSum (fun i => f i (m - i)) m) (2 * N) =
      expTaylor (u + v) (2 * N) := by
    unfold expTaylor
    apply fieldSum_congr
    intro m _
    exact (expTerm_add_eq_conv u v m).symm
  rw [hprod, ← hdiag, ← fieldSum_cauchyKeep_eq_diag f (2 * N)]
  exact ord_le_trans
    (fieldSum_le_fieldSum (fun i _ => fieldSum_mono_of_nonneg (hnn i) hN_le))
    (fieldSum_mono_of_nonneg (fun i => fieldSum_nonneg (fun j _ => hnn i j)) hN_le)

/-- General Cauchy-product error bound over any `[OrderedField F]` with `[DecidableRel]`:
    `|expTaylor (x + y) N - expTaylor x N * expTaylor y N| ≤ expTaylor (|x| + |y|) (2*N) - expTaylor (|x| + |y|) N`. -/
theorem expTaylor_add_sub_mul_abs_le [DecidableRel (fun a b : F => a < b)] (x y : F) (N : Nat) :
    absF (expTaylor (x + y) N - expTaylor x N * expTaylor y N) ≤
    expTaylor (absF x + absF y) (2 * N) - expTaylor (absF x + absF y) N := by
  rw [absF_sub_comm, expTaylor_mul_sub_add_eq_rem x y N]
  have h1 : absF (fieldSum (fun i => fieldSum (fun j => cauchyRem (fun i j => expTerm x i * expTerm y j) N i j) N) N) ≤
      fieldSum (fun i => fieldSum (fun j => cauchyRem (fun i j => expTerm (absF x) i * expTerm (absF y) j) N i j) N) N := by
    apply ord_le_trans (absF_fieldSum_le _ N)
    apply fieldSum_le_fieldSum
    intro i _
    apply ord_le_trans (absF_fieldSum_le _ N)
    apply fieldSum_le_fieldSum
    intro j _
    unfold cauchyRem
    split
    · rw [absF_mul, expTerm_absF, expTerm_absF]; exact le_refl _
    · rw [absF_of_ge (le_refl 0)]; exact le_refl 0
  rw [← expTaylor_mul_sub_add_eq_rem (absF x) (absF y) N] at h1
  exact ord_le_trans h1
    (ord_sub_le_sub_of_le
      (expTaylor_mul_le_expTaylor_double (absF_nonneg x) (absF_nonneg y) N)
      (le_refl _))

/-! ### Geometric Tail Bound & Computable Cauchy Modulus -/

theorem expTerm_geom_step {r : F} {B M : Nat} (hr0 : (0 : F) ≤ r) (hrB : r ≤ fieldNatCast B)
    (hM : 2 * B ≤ M) :
    ∀ d : Nat, expTerm r (M + d) ≤ expTerm r M * fieldPow ((1 : F) / 2) d
  | 0 => by rw [Nat.add_zero, fieldPow_zero, mul_one]; exact le_refl _
  | d + 1 => by
    rw [Nat.add_succ, expTerm_step, fieldPow_succ, ← mul_assoc]
    have hfrac : r / fieldNatCast (F := F) (M + d + 1) ≤ (1 : F) / 2 := by
      have hden_pos : (0 : F) < fieldNatCast (M + d + 1) := fieldNatCast_pos_succ (M + d)
      have h2B_le : fieldNatCast (F := F) (2 * B) ≤ fieldNatCast (M + d + 1) :=
        fieldNatCast_le_of_le (Nat.le_trans hM (Nat.le_trans (Nat.le_add_right M d) (Nat.le_succ _)))
      have hmul : r * 2 ≤ fieldNatCast (F := F) (M + d + 1) := by
        have h1 : r * 2 ≤ fieldNatCast (F := F) B * 2 :=
          ord_mul_le_mul_of_nonneg_right hrB (le_of_lt two_pos)
        have h2 : fieldNatCast (F := F) B * 2 = fieldNatCast (F := F) (2 * B) := by
          rw [mul_comm, ← fieldNatCast_two, ← fieldNatCast_mul]
        exact ord_le_trans h1 (h2 ▸ h2B_le)
      have := ord_mul_le_mul_of_nonneg_right hmul (le_of_lt (inv_pos (OrderedField.mul_pos two_pos hden_pos)))
      apply ord_le_of_mul_le_mul_right two_pos
      have h2d : (r / fieldNatCast (M + d + 1)) * 2 = (r * 2) / fieldNatCast (M + d + 1) :=
        ord_div_mul_right r 2 (fieldNatCast (M + d + 1))
      rw [h2d, div_mul_cancel 1 two_ne_zero]
      have h1 := ord_div_le_div_right hmul hden_pos
      rw [ord_div_self (ne_of_gt hden_pos)] at h1
      exact h1
    exact ord_mul_le_mul_nonneg
      (expTerm_geom_step hr0 hrB hM d) hfrac
      (expTerm_nonneg hr0 (M + d)) (le_of_lt (div_pos OrderedField.zero_lt_one two_pos))

theorem expTaylor_tail_le_term {r : F} {B M : Nat} (hr0 : (0 : F) ≤ r) (hrB : r ≤ fieldNatCast B)
    (hM : 2 * B ≤ M) (d : Nat) :
    expTaylor r (M + d) - expTaylor r M ≤ expTerm r M := by
  cases d with
  | zero => rw [Nat.add_zero, sub_self]; exact expTerm_nonneg hr0 M
  | succ d' =>
    unfold expTaylor
    rw [fieldSum_add_range (expTerm r) M (d' + 1)]
    rw [add_comm (fieldSum (expTerm r) M), ord_add_sub_cancel_right]
    have hsum : fieldSum (fun k => expTerm r (M + 1 + k)) d' ≤
        fieldSum (fun k => expTerm r M * fieldPow ((1 : F) / 2) (k + 1)) d' := by
      apply fieldSum_le_fieldSum
      intro k _
      have hidx : M + 1 + k = M + (k + 1) := by
        calc M + 1 + k = M + (1 + k) := Nat.add_assoc M 1 k
          _ = M + (k + 1) := by rw [Nat.add_comm 1 k]
      rw [hidx]
      exact expTerm_geom_step hr0 hrB hM (k + 1)
    rw [← fieldSum_mul_left, fieldSum_geom_half d'] at hsum
    have hle1 : (1 : F) - fieldPow ((1 : F) / 2) (d' + 1) ≤ 1 := by
      have hp := fieldPow_nonneg (le_of_lt (div_pos (OrderedField.zero_lt_one (F := F)) two_pos)) (d' + 1)
      have := ord_sub_le_sub_of_le (le_refl (1 : F)) hp
      rw [sub_zero] at this
      exact this
    have hmul := ord_mul_le_mul_of_nonneg_left hle1 (expTerm_nonneg hr0 M)
    rw [mul_one] at hmul
    exact ord_le_trans hsum hmul

theorem expTerm_base_bound (B : Nat) :
    expTerm (fieldNatCast (F := F) B) (2 * B) ≤ fieldNatCast (natPow B (2 * B)) := by
  unfold expTerm
  rw [fieldPow_natCast]
  have h1 : (1 : F) ≤ fieldNatCast (natFact (2 * B)) := by
    rw [← fieldNatCast_one]
    exact fieldNatCast_le_of_le (natFact_pos (2 * B))
  have hf_pos : (0 : F) < fieldNatCast (natFact (2 * B)) := fieldNatCast_fact_pos (2 * B)
  apply ord_le_of_mul_le_mul_right hf_pos
  rw [div_mul_cancel _ (ne_of_gt hf_pos)]
  have hmul := ord_mul_le_mul_of_nonneg_left h1 (fieldNatCast_nonneg (F := F) (natPow B (2 * B)))
  rw [mul_one] at hmul
  exact hmul

theorem expTerm_at_modulus_le (B k : Nat) :
    expTerm (fieldNatCast (F := F) B) (expModulus B k) ≤ 1 / fieldNatCast (k + 1) := by
  let s := natPow B (2 * B) * (k + 1)
  have hstep := expTerm_geom_step (r := fieldNatCast (F := F) B) (B := B) (M := 2 * B)
    (fieldNatCast_nonneg B) (le_refl _) (Nat.le_refl _) s
  change expTerm (fieldNatCast B) (2 * B + s) ≤ 1 / fieldNatCast (k + 1)
  have hpow : fieldPow ((1 : F) / 2) s = 1 / fieldNatCast (natPow 2 s) := by
    rw [fieldPow_div 1 2 two_ne_zero s]
    have h1 : ∀ n : Nat, fieldPow (1 : F) n = 1 := by
      intro n; induction n with
      | zero => rfl
      | succ n' ih => rw [fieldPow_succ, ih, one_mul]
    rw [h1 s, ← fieldNatCast_two, fieldPow_natCast]
  have hstep2 : expTerm (fieldNatCast (F := F) B) (2 * B + s) ≤
      fieldNatCast (natPow B (2 * B)) / fieldNatCast (natPow 2 s) := by
    rw [hpow, ord_mul_div_assoc, mul_one] at hstep
    exact ord_le_trans hstep
      (ord_div_le_div_right (expTerm_base_bound B) (fieldNatCast_pos_of_pos (natPow_pos (Nat.succ_pos 1) s)))
  have hs_le : s ≤ natPow 2 s := nat_le_two_pow s
  have hdiv : fieldNatCast (F := F) (natPow B (2 * B)) / fieldNatCast (natPow 2 s) ≤
      1 / fieldNatCast (k + 1) := by
    have hpos_k : (0 : F) < fieldNatCast (k + 1) := fieldNatCast_pos_succ k
    have hpos_2s : (0 : F) < fieldNatCast (natPow 2 s) := fieldNatCast_pos_of_pos (natPow_pos (Nat.succ_pos 1) s)
    apply ord_le_of_mul_le_mul_right hpos_2s
    rw [div_mul_cancel _ (ne_of_gt hpos_2s)]
    apply ord_le_of_mul_le_mul_right hpos_k
    rw [mul_assoc, mul_comm (fieldNatCast (natPow 2 s)) (fieldNatCast (k + 1)),
        ← mul_assoc, div_mul_cancel _ (ne_of_gt hpos_k), one_mul]
    rw [← fieldNatCast_mul]
    exact fieldNatCast_le_of_le hs_le
  exact ord_le_trans hstep2 hdiv

/-- General Cauchy bound for `expTaylor x` over any `[OrderedField F]` with `[DecidableRel]`. -/
theorem expTaylor_cauchy_bound [DecidableRel (fun a b : F => a < b)] {x : F} {B k m n : Nat}
    (hxB : absF x ≤ fieldNatCast B) (hm : expModulus B k ≤ m) (hn : expModulus B k ≤ n) :
    absF (expTaylor x m - expTaylor x n) ≤ 1 / fieldNatCast (k + 1) := by
  let M := expModulus B k
  have hM_le : 2 * B ≤ M := Nat.le_add_right _ _
  have htail_one : ∀ a : Nat, M ≤ a →
      absF (expTaylor x a - expTaylor x M) ≤ 1 / fieldNatCast (k + 1) := by
    intro a ha
    have hd : M + (a - M) = a := z_nat_add_sub_cancel' ha
    have hdiff_le : absF (expTaylor x a - expTaylor x M) ≤
        expTaylor (absF x) a - expTaylor (absF x) M := by
      cases Nat.eq_or_lt_of_le ha with
      | inl heq =>
        rw [heq, sub_self, sub_self, absF_of_ge (le_refl 0)]; exact le_refl 0
      | inr hlt =>
        rw [← hd]
        unfold expTaylor
        have hd_pos : 1 ≤ a - M := z_nat_sub_pos_of_lt hlt
        obtain ⟨d', hd'⟩ : ∃ d' : Nat, a - M = d' + 1 := ⟨a - M - 1, (nat_sub_add_cancel hd_pos).symm⟩
        rw [hd', fieldSum_add_range (expTerm x) M (d' + 1),
            fieldSum_add_range (expTerm (absF x)) M (d' + 1),
            add_comm (fieldSum (expTerm x) M), ord_add_sub_cancel_right,
            add_comm (fieldSum (expTerm (absF x)) M), ord_add_sub_cancel_right]
        apply ord_le_trans (absF_fieldSum_le _ d')
        apply fieldSum_le_fieldSum
        intro j _
        rw [expTerm_absF]
        exact le_refl _
    have htail_r : expTaylor (absF x) a - expTaylor (absF x) M ≤ expTerm (absF x) M := by
      rw [← hd]
      exact expTaylor_tail_le_term (absF_nonneg x) hxB hM_le (a - M)
    have hterm_mono : expTerm (absF x) M ≤ expTerm (fieldNatCast B) M := by
      unfold expTerm
      exact ord_div_le_div_right (fieldPow_le_fieldPow (absF_nonneg x) hxB M) (fieldNatCast_fact_pos M)
    exact ord_le_trans hdiff_le (ord_le_trans htail_r (ord_le_trans hterm_mono (expTerm_at_modulus_le B k)))
  have hM_le_m : M ≤ m := hm
  have hM_le_n : M ≤ n := hn
  have htri : ∀ a b : Nat, M ≤ a → a ≤ b →
      absF (expTaylor x b - expTaylor x a) ≤ 1 / fieldNatCast (k + 1) := by
    intro a b ha hab
    have hd_ab : a + (b - a) = b := z_nat_add_sub_cancel' hab
    cases Nat.eq_or_lt_of_le hab with
    | inl heq => rw [heq, sub_self, absF_of_ge (le_refl 0)]; exact le_of_lt (div_pos OrderedField.zero_lt_one (fieldNatCast_pos_succ k))
    | inr hlt =>
      have hd_pos : 1 ≤ b - a := z_nat_sub_pos_of_lt hlt
      obtain ⟨d', hd'⟩ : ∃ d' : Nat, b - a = d' + 1 := ⟨b - a - 1, (nat_sub_add_cancel hd_pos).symm⟩
      have hdiff_le : absF (expTaylor x b - expTaylor x a) ≤
          expTaylor (absF x) b - expTaylor (absF x) a := by
        rw [← hd_ab, hd']
        unfold expTaylor
        rw [fieldSum_add_range (expTerm x) a (d' + 1),
            fieldSum_add_range (expTerm (absF x)) a (d' + 1),
            add_comm (fieldSum (expTerm x) a), ord_add_sub_cancel_right,
            add_comm (fieldSum (expTerm (absF x)) a), ord_add_sub_cancel_right]
        apply ord_le_trans (absF_fieldSum_le _ d')
        apply fieldSum_le_fieldSum
        intro j _
        rw [expTerm_absF]
        exact le_refl _
      have hmono_M_a : expTaylor (absF x) M ≤ expTaylor (absF x) a :=
        expTaylor_mono_deg (absF_nonneg x) ha
      have hsub_le : expTaylor (absF x) b - expTaylor (absF x) a ≤
          expTaylor (absF x) b - expTaylor (absF x) M :=
        ord_sub_le_sub_of_le (le_refl _) hmono_M_a
      have hd_Mb : M + (b - M) = b := z_nat_add_sub_cancel' (Nat.le_trans ha hab)
      have htail_b : expTaylor (absF x) b - expTaylor (absF x) M ≤ expTerm (absF x) M := by
        rw [← hd_Mb]
        exact expTaylor_tail_le_term (absF_nonneg x) hxB hM_le (b - M)
      have hterm_mono : expTerm (absF x) M ≤ expTerm (fieldNatCast B) M := by
        unfold expTerm
        exact ord_div_le_div_right (fieldPow_le_fieldPow (absF_nonneg x) hxB M) (fieldNatCast_fact_pos M)
      exact ord_le_trans hdiff_le (ord_le_trans hsub_le (ord_le_trans htail_b (ord_le_trans hterm_mono (expTerm_at_modulus_le B k))))
  cases Nat.le_total m n with
  | inl hle =>
    rw [absF_sub_comm]
    exact htri m n hM_le_m hle
  | inr hle =>
    exact htri n m hM_le_n hle

/-- General addition-law convergence bound over any `[OrderedField F]` with `[DecidableRel]`. -/
theorem expTaylor_add_cauchy_bound [DecidableRel (fun a b : F => a < b)] {x y : F} {Bx By k N : Nat}
    (hxB : absF x ≤ fieldNatCast Bx) (hyB : absF y ≤ fieldNatCast By)
    (hN : expModulus (Bx + By) k ≤ N) :
    absF (expTaylor (x + y) N - expTaylor x N * expTaylor y N) ≤ 1 / fieldNatCast (k + 1) := by
  have hxy : absF (absF x + absF y) ≤ fieldNatCast (Bx + By) := by
    rw [absF_of_ge (add_nonneg (absF_nonneg x) (absF_nonneg y)), fieldNatCast_add]
    exact ord_add_le_add hxB hyB
  have h2N : expModulus (Bx + By) k ≤ 2 * N := by
    have h2 : 2 * N = N + N := by rw [Nat.succ_mul, Nat.one_mul]
    rw [h2]; exact Nat.le_trans hN (Nat.le_add_right N N)
  have h1 := expTaylor_add_sub_mul_abs_le x y N
  have h2 := expTaylor_cauchy_bound (x := absF x + absF y) (B := Bx + By) (k := k) (m := 2 * N) (n := N)
    hxy h2N hN
  exact ord_le_trans h1 (ord_le_trans (le_absF _) h2)

/-- Uniform upper bound on `expTaylor r N` for `0 ≤ r ≤ fieldNatCast B` and ALL `N : Nat`. -/
theorem expTaylor_upper_bound {r : F} {B : Nat} (hr0 : (0 : F) ≤ r) (hrB : r ≤ fieldNatCast B) (N : Nat) :
    expTaylor r N ≤ expTaylor (fieldNatCast B) (2 * B) + fieldNatCast (natPow B (2 * B)) := by
  cases Nat.le_total N (2 * B) with
  | inl hle =>
    have h1 := expTaylor_mono_deg hr0 hle
    have h2 := expTaylor_mono_nonneg hr0 hrB (2 * B)
    have h3 := ord_add_le_add_left (fieldNatCast_nonneg (F := F) (natPow B (2 * B))) (expTaylor (fieldNatCast B) (2 * B))
    rw [add_zero] at h3
    exact ord_le_trans h1 (ord_le_trans h2 h3)
  | inr hle =>
    have hd : 2 * B + (N - 2 * B) = N := z_nat_add_sub_cancel' hle
    have htail : expTaylor r N - expTaylor r (2 * B) ≤ expTerm r (2 * B) := by
      rw [← hd]; exact expTaylor_tail_le_term hr0 hrB (Nat.le_refl _) (N - 2 * B)
    have h1 : expTaylor r N ≤ expTaylor r (2 * B) + expTerm r (2 * B) := by
      have := ord_add_le_add_right htail (expTaylor r (2 * B))
      rw [ord_sub_add_cancel, add_comm (expTerm r (2 * B))] at this
      exact this
    have h2 := expTaylor_mono_nonneg hr0 hrB (2 * B)
    have h3 : expTerm r (2 * B) ≤ fieldNatCast (natPow B (2 * B)) := by
      have hm : expTerm r (2 * B) ≤ expTerm (fieldNatCast B) (2 * B) := by
        unfold expTerm
        exact ord_div_le_div_right (fieldPow_le_fieldPow hr0 hrB (2 * B)) (fieldNatCast_fact_pos (2 * B))
      exact ord_le_trans hm (expTerm_base_bound B)
    exact ord_le_trans h1 (ord_add_le_add h2 h3)

/-- Convex tangent bound for `-1 ≤ x < 0`: `1 + x + x²/3 ≤ expTaylor x N` for all `N ≥ 3`. -/
theorem expTaylor_convex_tangent_neg_unit {x : F} (hlo : -(1 : F) ≤ x) (hhi : x < 0) :
    ∀ N : Nat, 3 ≤ N → 1 + x + sq x / 3 ≤ expTaylor x N := by
  have hpair_nonneg : ∀ m : Nat, (0 : F) ≤ expTerm x (2 * m) + expTerm x (2 * m + 1) := by
    intro m
    rw [expTerm_step x (2 * m)]
    have hfac : expTerm x (2 * m) + expTerm x (2 * m) * (x / fieldNatCast (2 * m + 1)) =
        expTerm x (2 * m) * (1 + x / fieldNatCast (2 * m + 1)) := by
      rw [mul_add, mul_one]
    rw [hfac]
    apply mul_nonneg (expTerm_even_nonneg x m)
    have hden_pos : (0 : F) < fieldNatCast (2 * m + 1) := fieldNatCast_pos_succ (2 * m)
    have h1_le : (1 : F) ≤ fieldNatCast (2 * m + 1) := by
      rw [← fieldNatCast_one]
      exact fieldNatCast_le_of_le (Nat.succ_le_succ (Nat.zero_le _))
    have hneg_le : -(1 : F) ≤ x / fieldNatCast (2 * m + 1) := by
      have hx_div : -(1 : F) / fieldNatCast (2 * m + 1) ≤ x / fieldNatCast (2 * m + 1) :=
        ord_div_le_div_right hlo hden_pos
      have h_one_div : (1 : F) / fieldNatCast (2 * m + 1) ≤ 1 := by
        have h := ord_div_le_div_of_nonneg (a := (1 : F)) (b := (1 : F))
          (c := (1 : F)) (d := fieldNatCast (F := F) (2 * m + 1))
          OrderedField.zero_lt_one h1_le (le_refl 1) (le_of_lt OrderedField.zero_lt_one)
        rw [ord_div_one] at h; exact h
      have hneg_one_div : -(1 : F) ≤ -(1 : F) / fieldNatCast (2 * m + 1) := by
        rw [ord_neg_div]; exact ord_neg_le_neg h_one_div
      exact ord_le_trans hneg_one_div hx_div
    have hsum := ord_add_le_add_left hneg_le (1 : F)
    rw [add_neg_cancel] at hsum
    exact hsum
  have hbase : 1 + x + sq x / 3 ≤ expTaylor x 3 := by
    change 1 + x + sq x / 3 ≤ ((expTerm x 0 + expTerm x 1) + expTerm x 2) + expTerm x 3
    rw [expTerm_zero_idx, expTerm_one_idx, add_assoc (1 + x) (expTerm x 2) (expTerm x 3)]
    apply ord_add_le_add_left
    rw [expTerm_step x 2, expTerm_two_idx]
    have hfac : sq x / 2 + (sq x / 2) * (x / fieldNatCast 3) =
        (sq x / 2) * (1 + x / 3) := by
      rw [fieldNatCast_three, mul_add, mul_one]
    rw [hfac]
    have h1_x3 : (2 : F) / 3 ≤ 1 + x / 3 := by
      have hx3 : -(1 : F) / 3 ≤ x / 3 := ord_div_le_div_right hlo orderedField_three_pos
      have hsum := ord_add_le_add_left hx3 (1 : F)
      have h23 : (1 : F) + -(1 : F) / 3 = (2 : F) / 3 := by
        have h33 : (1 : F) = (3 : F) / 3 := (ord_div_self orderedField_three_ne_zero).symm
        calc (1 : F) + -(1 : F) / 3
          _ = (3 : F) / 3 - (1 : F) / 3 := by rw [← h33, ord_neg_div, ← sub_eq_add_neg]
          _ = ((3 : F) - 1) / 3 := ord_div_sub_div_same 3 1 3
          _ = (2 : F) / 3 := by
            have hsub : (3 : F) - 1 = 2 := by
              rw [orderedField_three_eq]
              exact ord_add_sub_cancel_right (2 : F) 1
            rw [hsub]
      rw [h23] at hsum
      exact hsum
    have hmul := ord_mul_le_mul_of_nonneg_left h1_x3
      (le_of_lt (div_pos (ord_sq_pos_of_ne_zero (fun (h : x = 0) => OrderedField.lt_irrefl (0 : F) (h ▸ hhi))) two_pos))
    have hsimp : (sq x / 2) * ((2 : F) / 3) = sq x / 3 := by
      rw [ord_div_eq_div_mul_div (sq x) 2 2 3 two_ne_zero orderedField_three_ne_zero,
          mul_comm (2 : F) 3, ← ord_div_eq_div_mul_div (sq x) 3 2 2 orderedField_three_ne_zero two_ne_zero,
          ord_div_self two_ne_zero, mul_one]
    rw [hsimp] at hmul
    exact hmul
  -- For any `N ≥ 3`, show `expTaylor x 3 ≤ expTaylor x N` by pairing `(2m, 2m+1)` terms!
  have htail_pair : ∀ m : Nat, 2 ≤ m → expTaylor x 3 ≤ expTaylor x (2 * m + 1) := by
    intro m hm
    induction m with
    | zero => exact False.elim (Nat.not_succ_le_zero 1 hm)
    | succ m' ih =>
      cases Nat.eq_or_lt_of_le hm with
      | inl heq =>
        have h2m1 : 2 * (m' + 1) + 1 = 5 := by rw [← heq]
        rw [h2m1]
        change expTaylor x 3 ≤ (expTaylor x 3 + expTerm x 4) + expTerm x 5
        rw [add_assoc]
        have hp := ord_add_le_add_left (hpair_nonneg 2) (expTaylor x 3)
        rw [add_zero] at hp
        exact hp
      | inr hlt =>
        have hm'_ge : 2 ≤ m' := Nat.le_of_lt_succ hlt
        have hprev := ih hm'_ge
        have hidx : 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 := by
          calc 2 * (m' + 1) + 1 = (2 * m' + 2) + 1 := by rw [Nat.mul_succ]
            _ = (2 * m' + 1) + 2 := by
              rw [Nat.add_assoc, Nat.add_comm 2 1, ← Nat.add_assoc]
        rw [hidx]
        change expTaylor x 3 ≤ (expTaylor x (2 * m' + 1) + expTerm x (2 * (m' + 1))) + expTerm x (2 * (m' + 1) + 1)
        rw [add_assoc]
        have hp := ord_add_le_add_left (hpair_nonneg (m' + 1)) (expTaylor x (2 * m' + 1))
        rw [add_zero] at hp
        exact ord_le_trans hprev hp
  intro N hN
  -- Check parity of `N`
  have hparity : ∀ n : Nat, ∃ k : Nat, n = 2 * k ∨ n = 2 * k + 1 := by
    intro n
    induction n with
    | zero => exact ⟨0, Or.inl rfl⟩
    | succ n' ihn =>
      rcases ihn with ⟨k, hk | hk⟩
      · exact ⟨k, Or.inr (by rw [hk])⟩
      · exact ⟨k + 1, Or.inl (by rw [hk, Nat.mul_succ])⟩
  rcases hparity N with ⟨k, hN_eq | hN_eq⟩
  · -- `N = 2k` with `3 ≤ 2k`, so `k ≥ 2`, and `expTaylor x (2k) = expTaylor x (2(k-1)+1) + expTerm x (2k)`
    have hk_ge : 2 ≤ k := by
      cases k with
      | zero =>
        rw [hN_eq] at hN
        exact False.elim (Nat.not_succ_le_zero 2 hN)
      | succ k' =>
        cases k' with
        | zero =>
          rw [hN_eq] at hN
          exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hN)))
        | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    rw [hN_eq]
    have hsplit : expTaylor x (2 * k) = expTaylor x (2 * (k - 1) + 1) + expTerm x (2 * k) := by
      have hk_eq : 2 * k = (2 * (k - 1) + 1) + 1 := by
        have hk1 : (k - 1) + 1 = k := nat_sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hk_ge)
        calc 2 * k = 2 * ((k - 1) + 1) := by rw [hk1]
          _ = 2 * (k - 1) + 2 := Nat.mul_succ 2 (k - 1)
          _ = (2 * (k - 1) + 1) + 1 := rfl
      rw [hk_eq]; rfl
    rw [hsplit]
    have hge3 : expTaylor x 3 ≤ expTaylor x (2 * (k - 1) + 1) := by
      cases Nat.eq_or_lt_of_le hk_ge with
      | inl heq => rw [← heq]; exact le_refl _
      | inr hlt =>
        have : 2 ≤ k - 1 := by
          cases k with
          | zero => exact False.elim (Nat.not_lt_zero _ hlt)
          | succ k' =>
            change 2 ≤ k'
            exact Nat.le_of_lt_succ hlt
        exact htail_pair (k - 1) this
    have heven := ord_add_le_add_left (expTerm_even_nonneg x k) (expTaylor x (2 * (k - 1) + 1))
    rw [add_zero] at heven
    exact ord_le_trans hbase (ord_le_trans hge3 heven)
  · -- `N = 2k + 1` with `3 ≤ 2k + 1`, so `k ≥ 1`
    rw [hN_eq]
    cases k with
    | zero =>
      rw [hN_eq] at hN
      exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ hN))
    | succ k' =>
      cases k' with
      | zero => exact hbase
      | succ k'' => exact ord_le_trans hbase (htail_pair (k'' + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

/-! ### Hyperbolic Partial Sums `coshTaylor`, `sinhTaylor`, `tanhTaylor` -/

def coshTaylor (x : F) (N : Nat) : F :=
  (expTaylor x N + expTaylor (-x) N) / 2

def sinhTaylor (x : F) (N : Nat) : F :=
  (expTaylor x N - expTaylor (-x) N) / 2

def tanhTaylor (x : F) (N : Nat) : F :=
  sinhTaylor x N / coshTaylor x N

theorem one_le_coshTaylor (x : F) : ∀ N : Nat, (1 : F) ≤ coshTaylor x N
  | 0 => by
    unfold coshTaylor expTaylor
    change 1 ≤ (expTerm x 0 + expTerm (-x) 0) / 2
    rw [expTerm_zero_idx, expTerm_zero_idx]
    have h11 : (1 : F) + 1 = 2 := rfl
    rw [h11, ord_div_self two_ne_zero]
    exact le_refl 1
  | N + 1 => by
    unfold coshTaylor
    rw [expTaylor, fieldSum_succ, expTaylor, fieldSum_succ]
    have havg : (fieldSum (expTerm x) N + expTerm x (N + 1) +
        (fieldSum (expTerm (-x)) N + expTerm (-x) (N + 1))) / 2 =
        coshTaylor x N + (expTerm x (N + 1) + expTerm (-x) (N + 1)) / 2 := by
      unfold coshTaylor expTaylor
      rw [ord_div_add_div_same]
      apply congrArg (· / 2)
      calc (fieldSum (expTerm x) N + expTerm x (N + 1)) +
              (fieldSum (expTerm (-x)) N + expTerm (-x) (N + 1))
        _ = fieldSum (expTerm x) N + (expTerm x (N + 1) +
              (fieldSum (expTerm (-x)) N + expTerm (-x) (N + 1))) := add_assoc _ _ _
        _ = fieldSum (expTerm x) N + (fieldSum (expTerm (-x)) N +
              (expTerm x (N + 1) + expTerm (-x) (N + 1))) := by
          rw [← add_assoc (expTerm x (N + 1)), add_comm (expTerm x (N + 1)), add_assoc]
        _ = (fieldSum (expTerm x) N + fieldSum (expTerm (-x)) N) +
              (expTerm x (N + 1) + expTerm (-x) (N + 1)) := (add_assoc _ _ _).symm
    rw [havg]
    have hterm_nn : (0 : F) ≤ (expTerm x (N + 1) + expTerm (-x) (N + 1)) / 2 := by
      have hparity : ∀ n : Nat, ∃ m : Nat, n = 2 * m ∨ n = 2 * m + 1 := by
        intro n
        induction n with
        | zero => exact ⟨0, Or.inl rfl⟩
        | succ n' ih =>
          rcases ih with ⟨m, hm | hm⟩
          · exact ⟨m, Or.inr (by rw [hm])⟩
          · exact ⟨m + 1, Or.inl (by rw [hm, Nat.mul_succ])⟩
      rcases hparity (N + 1) with ⟨m, heq | heq⟩
      · rw [heq, expTerm_neg_even, div_eq_mul_inv]
        exact mul_nonneg (add_nonneg (expTerm_even_nonneg x m) (expTerm_even_nonneg x m))
          (le_of_lt (inv_pos two_pos))
      · rw [heq, expTerm_neg_odd, add_neg_cancel, ord_zero_div]
        exact le_refl 0
    have hstep := ord_add_le_add_left hterm_nn (coshTaylor x N)
    rw [add_zero] at hstep
    exact ord_le_trans (one_le_coshTaylor x N) hstep

theorem coshTaylor_pos (x : F) (N : Nat) : (0 : F) < coshTaylor x N :=
  ord_lt_of_lt_of_le OrderedField.zero_lt_one (one_le_coshTaylor x N)

theorem coshTaylor_sq_sub_sinhTaylor_sq (x : F) (N : Nat) :
    sq (coshTaylor x N) - sq (sinhTaylor x N) = expTaylor x N * expTaylor (-x) N := by
  unfold sq coshTaylor sinhTaylor
  let a := expTaylor x N
  let b := expTaylor (-x) N
  rw [ord_div_eq_div_mul_div (a + b) 2 (a + b) 2 two_ne_zero two_ne_zero,
      ord_div_eq_div_mul_div (a - b) 2 (a - b) 2 two_ne_zero two_ne_zero,
      ord_div_sub_div_same]
  have hnum : (a + b) * (a + b) - (a - b) * (a - b) = (2 * 2) * (a * b) := by
    have h1 : (a + b) * (a + b) = a * a + (2 * (a * b) + b * b) := by
      rw [add_mul, mul_add, mul_add, mul_comm b a]
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_mul, one_mul, add_assoc]
      apply congrArg (a * a + ·)
      rw [← add_assoc, add_comm (a * b) (a * b), add_assoc]
    have h2 : (a - b) * (a - b) = a * a + (-(2 * (a * b)) + b * b) := by
      rw [sub_eq_add_neg, add_mul, mul_add, mul_add, mul_neg, neg_mul, neg_mul_neg, mul_comm b a]
      have htwo : (2 : F) = 1 + 1 := rfl
      rw [htwo, add_mul, one_mul, neg_add, add_assoc]
      apply congrArg (a * a + ·)
      rw [← add_assoc]
    rw [h1, h2, sub_eq_add_neg, neg_add, neg_add, neg_neg]
    calc (a * a + (2 * (a * b) + b * b)) + (-(a * a) + (2 * (a * b) + -(b * b)))
      _ = (a * a + -(a * a)) + ((b * b + -(b * b)) + (2 * (a * b) + 2 * (a * b))) := by
        have hswap : ∀ p q r s : F, (p + q) + (r + s) = (p + r) + (q + s) := by
          intro p q r s
          calc (p + q) + (r + s)
            _ = p + (q + (r + s)) := add_assoc p q (r + s)
            _ = p + (r + (q + s)) := by rw [← add_assoc q r s, add_comm q r, add_assoc]
            _ = (p + r) + (q + s) := (add_assoc p r (q + s)).symm
        calc (a * a + (2 * (a * b) + b * b)) + (-(a * a) + (2 * (a * b) + -(b * b)))
          _ = (a * a + -(a * a)) + ((2 * (a * b) + b * b) + (2 * (a * b) + -(b * b))) :=
            hswap _ _ _ _
          _ = (a * a + -(a * a)) + ((2 * (a * b) + 2 * (a * b)) + (b * b + -(b * b))) := by
            apply congrArg ((a * a + -(a * a)) + ·)
            exact hswap _ _ _ _
          _ = (a * a + -(a * a)) + ((b * b + -(b * b)) + (2 * (a * b) + 2 * (a * b))) := by
            rw [add_comm (2 * (a * b) + 2 * (a * b))]
      _ = 2 * (a * b) + 2 * (a * b) := by
        rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
      _ = (2 * 2) * (a * b) := by
        rw [← add_mul]
        apply congrArg (· * (a * b))
        have htwo : (2 : F) = 1 + 1 := rfl
        rw [htwo, add_mul, one_mul]
  have h4_ne : (2 : F) * 2 ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos two_pos)
  rw [hnum, mul_comm ((2 : F) * 2) (a * b), mul_div_cancel_right (a * b) h4_ne]

theorem tanhTaylor_bounds_of_pos {x : F} {N : Nat}
    (hp : (0 : F) < expTaylor x N) (hn : (0 : F) < expTaylor (-x) N) :
    -(1 : F) < tanhTaylor x N ∧ tanhTaylor x N < 1 := by
  have hc : (0 : F) < coshTaylor x N := coshTaylor_pos x N
  unfold tanhTaylor
  constructor
  · apply lt_of_sub_pos
    have heq : sinhTaylor x N / coshTaylor x N - (-(1 : F)) =
        (sinhTaylor x N + coshTaylor x N) / coshTaylor x N := by
      rw [sub_eq_add_neg, neg_neg, ← ord_div_self (ne_of_gt hc), ord_div_add_div_same]
    rw [heq]
    have hsum : sinhTaylor x N + coshTaylor x N = expTaylor x N := by
      unfold sinhTaylor coshTaylor
      rw [ord_div_add_div_same, sub_eq_add_neg, add_assoc (expTaylor x N),
          add_comm (-(expTaylor (-x) N)) (expTaylor x N + expTaylor (-x) N),
          add_assoc (expTaylor x N), add_neg_cancel, add_zero]
      have h2 : expTaylor x N + expTaylor x N = expTaylor x N * 2 := by
        have h11 : (2 : F) = 1 + 1 := rfl
        rw [h11, mul_add, mul_one]
      rw [h2, mul_div_cancel_right _ two_ne_zero]
    rw [hsum]
    exact div_pos hp hc
  · apply lt_of_sub_pos
    have heq : (1 : F) - sinhTaylor x N / coshTaylor x N =
        (coshTaylor x N - sinhTaylor x N) / coshTaylor x N := by
      rw [← ord_div_self (ne_of_gt hc), ord_div_sub_div_same]
    rw [heq]
    have hdiff : coshTaylor x N - sinhTaylor x N = expTaylor (-x) N := by
      unfold sinhTaylor coshTaylor
      rw [ord_div_sub_div_same, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
          add_assoc, ← add_assoc (expTaylor (-x) N), add_comm (expTaylor (-x) N) (-(expTaylor x N)),
          add_assoc (-(expTaylor x N)), ← add_assoc (expTaylor x N), add_neg_cancel, zero_add]
      have h2 : expTaylor (-x) N + expTaylor (-x) N = expTaylor (-x) N * 2 := by
        have h11 : (2 : F) = 1 + 1 := rfl
        rw [h11, mul_add, mul_one]
      rw [h2, mul_div_cancel_right _ two_ne_zero]
    rw [hdiff]
    exact div_pos hn hc

end OrderedFieldExpHelpers

/-! ## Section 3: Full Infinite-Precision Cauchy-Limit Exponential & Hyperbolics over `FieldLeanRat` -/

/-- Constructive `DecidableRel` for `<` on `FieldLeanRat` (zero axioms). -/
instance instDecidableLTFieldLeanRat : DecidableRel (fun a b : FieldLeanRat => a < b) :=
  fun a b => inferInstanceAs (Decidable (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den))

/-- Natural upper bound `|q| ≤ ratBound q` for any `q : FieldLeanRat`. -/
def ratBound (q : FieldLeanRat) : Nat := q.num.natAbs

private theorem fl_rat_gcd_one_right (n : Nat) : flGcd n 1 = 1 :=
  z_nat_eq_one_of_dvd_one (flGcd_dvd_right n 1)

private theorem z_int_mul_one : ∀ x : Int, x * (1 : Int) = x
  | Int.ofNat n => by change Int.ofNat (n * 1) = Int.ofNat n; rw [Nat.mul_one]
  | Int.negSucc n => by
    change Int.negOfNat (Nat.succ n * 1) = Int.negSucc n
    rw [Nat.mul_one]
    rfl

private theorem z_int_zero_mul : ∀ x : Int, (0 : Int) * x = 0
  | Int.ofNat n => by change Int.ofNat (0 * n) = Int.ofNat 0; rw [Nat.zero_mul]
  | Int.negSucc n => by change Int.negOfNat (0 * Nat.succ n) = Int.ofNat 0; rw [Nat.zero_mul]; rfl

def ratOfNat (n : Nat) : FieldLeanRat :=
  ⟨Int.ofNat n, 1, Nat.succ_pos 0, fl_rat_gcd_one_right n⟩

theorem fieldNatCast_rat_eq_ratOfNat : ∀ n : Nat,
    fieldNatCast (F := FieldLeanRat) n = ratOfNat n
  | 0 => rfl
  | n + 1 => by
    change fieldNatCast (F := FieldLeanRat) n + (1 : FieldLeanRat) = ratOfNat (n + 1)
    rw [fieldNatCast_rat_eq_ratOfNat n]
    apply FieldLeanRat.eq_of_cross_mul
    have hmk := FieldLeanRat.mkRat_cross_mul
      (Int.ofNat n * Int.ofNat 1 + (1 : Int) * Int.ofNat 1) (1 * 1) (Nat.succ_pos 0)
    change (FieldLeanRat.mkRat (Int.ofNat n * Int.ofNat 1 + (1 : Int) * Int.ofNat 1) (1 * 1) (Nat.succ_pos 0)).num *
        Int.ofNat 1 =
      Int.ofNat (n + 1) *
        Int.ofNat (FieldLeanRat.mkRat (Int.ofNat n * Int.ofNat 1 + (1 : Int) * Int.ofNat 1) (1 * 1) (Nat.succ_pos 0)).den
    have hlhs : Int.ofNat n * Int.ofNat 1 + (1 : Int) * Int.ofNat 1 = Int.ofNat (n + 1) := by
      change Int.ofNat n * (1 : Int) + (1 : Int) * (1 : Int) = Int.ofNat (n + 1)
      rw [z_int_mul_one, z_int_mul_one]; rfl
    exact hlhs ▸ hmk

theorem absF_rat_le_ratBound (q : FieldLeanRat) :
    absF q ≤ fieldNatCast (ratBound q) := by
  rw [fieldNatCast_rat_eq_ratOfNat]
  have z_nat_zero_sub : ∀ d : Nat, 0 - d = 0 := by
    intro d
    induction d with
    | zero => rfl
    | succ d' ih =>
      change (0 - d').pred = 0
      rw [ih]; rfl
  have z_nat_self_sub_add : ∀ a d : Nat, a - (a + d) = 0 := fun a d => by
    induction a with
    | zero => exact z_nat_zero_sub (0 + d)
    | succ a' ih =>
      rw [Nat.succ_add, Nat.succ_sub_succ]
      exact ih
  have hint_negSucc_lt_zero : ∀ k : Nat, Int.negSucc k < (0 : Int) := by
    intro k
    change Int.NonNeg ((0 : Int) - (Int.negSucc k + 1))
    cases k with
    | zero => exact Int.NonNeg.mk 0
    | succ k' =>
      have heq : (0 : Int) - (Int.negSucc (k' + 1) + 1) = Int.ofNat (k' + 1) := by
        have hstep : Int.negSucc (k' + 1) + 1 = Int.negSucc k' := by
          change Int.subNatNat 1 (k' + 2) = Int.negSucc k'
          unfold Int.subNatNat
          have h1 : k' + 2 - 1 = k' + 1 := rfl
          rw [h1]
        rw [hstep]
        change Int.ofNat (0 + (k' + 1)) = Int.ofNat (k' + 1)
        rw [Nat.zero_add]
      rw [heq]
      exact Int.NonNeg.mk (k' + 1)
  have hint_ofNat_lt_ofNat : ∀ {m n : Nat}, m < n → Int.ofNat m < Int.ofNat n := by
    intro m n h
    change Int.NonNeg (Int.subNatNat n (m + 1))
    have hd : (m + 1) + (n - (m + 1)) = n := z_nat_add_sub_cancel' h
    have heq : Int.subNatNat n (m + 1) = Int.ofNat (n - (m + 1)) := by
      unfold Int.subNatNat
      rw [← hd]
      have hz1 : (m + 1) + (n - (m + 1)) - (m + 1) = n - (m + 1) := by
        rw [Nat.add_comm]; exact nat_add_sub_cancel _ _
      rw [hz1, z_nat_self_sub_add]
    rw [heq]
    exact Int.NonNeg.mk (n - (m + 1))
  have hnonneg : ∀ (r : FieldLeanRat), (0 : FieldLeanRat) ≤ r →
      r ≤ ratOfNat r.num.natAbs := by
    intro r hr
    cases hrn : r.num with
    | ofNat k =>
      have hle_nat : k ≤ k * r.den := Nat.le_mul_of_pos_right k r.den_pos
      cases Nat.eq_or_lt_of_le hle_nat with
      | inl heq =>
        apply Or.inr
        apply FieldLeanRat.eq_of_cross_mul
        change r.num * (1 : Int) = Int.ofNat k * Int.ofNat r.den
        rw [hrn, z_int_mul_one]
        change Int.ofNat k = Int.ofNat (k * r.den)
        exact congrArg Int.ofNat heq
      | inr hlt =>
        apply Or.inl
        change r.num * (1 : Int) < Int.ofNat k * Int.ofNat r.den
        rw [hrn, z_int_mul_one]
        change Int.ofNat k < Int.ofNat (k * r.den)
        exact hint_ofNat_lt_ofNat hlt
    | negSucc k =>
      have hneg : r < (0 : FieldLeanRat) := by
        change r.num * (1 : Int) < (0 : Int) * Int.ofNat r.den
        rw [hrn, z_int_mul_one, z_int_zero_mul]
        exact hint_negSucc_lt_zero k
      exact False.elim (by
        rcases hr with hlt | heq
        · exact OrderedField.lt_irrefl _ (OrderedField.lt_trans hlt hneg)
        · rw [← heq] at hneg; exact OrderedField.lt_irrefl _ hneg)
  unfold absF
  split
  · rename_i hlt
    have hnn : (0 : FieldLeanRat) ≤ -q := le_of_lt (neg_pos_of_neg hlt)
    have hb : (-q).num.natAbs = q.num.natAbs := by
      change (-q.num).natAbs = q.num.natAbs
      exact Int.natAbs_neg q.num
    have hle := hnonneg (-q) hnn
    unfold ratBound
    rw [← hb]
    exact hle
  · rename_i hnlt
    have hnn : (0 : FieldLeanRat) ≤ q := by
      cases OrderedField.lt_trichotomy q 0 with
      | inl hl => exact False.elim (hnlt hl)
      | inr hor =>
        cases hor with
        | inl heq => rw [heq]; exact le_refl 0
        | inr hg => exact le_of_lt hg
    exact hnonneg q hnn

def ratExpLim (q : FieldLeanRat) : Nat → FieldLeanRat :=
  fun N => expTaylor q N

/-- Bottom-up Cauchy convergence of `ratExpLim q` with computable modulus `expModulus (ratBound q) k`. -/
theorem ratExpLim_cauchy (q : FieldLeanRat) (k m n : Nat)
    (hm : expModulus (ratBound q) k ≤ m) (hn : expModulus (ratBound q) k ≤ n) :
    absF (ratExpLim q m - ratExpLim q n) ≤ (1 : FieldLeanRat) / fieldNatCast (k + 1) :=
  expTaylor_cauchy_bound (absF_rat_le_ratBound q) hm hn

/-- Bottom-up Addition Law (Homomorphic Boltzmann Law) for `ratExpLim`. -/
theorem ratExpLim_add_cauchy (p q : FieldLeanRat) (k N : Nat)
    (hN : expModulus (ratBound p + ratBound q) k ≤ N) :
    absF (ratExpLim (p + q) N - ratExpLim p N * ratExpLim q N) ≤
      (1 : FieldLeanRat) / fieldNatCast (k + 1) :=
  expTaylor_add_cauchy_bound (absF_rat_le_ratBound p) (absF_rat_le_ratBound q) hN

/-- Bottom-up reciprocal law: `ratExpLim q N * ratExpLim (-q) N → 1`. -/
theorem ratExpLim_mul_neg_cauchy (q : FieldLeanRat) (k N : Nat)
    (hN : expModulus (ratBound q + ratBound (-q)) k ≤ N) :
    absF (ratExpLim q N * ratExpLim (-q) N - 1) ≤
      (1 : FieldLeanRat) / fieldNatCast (k + 1) := by
  have h := ratExpLim_add_cauchy q (-q) k N hN
  unfold ratExpLim at h ⊢
  rw [add_neg_cancel, expTaylor_zero, absF_sub_comm] at h
  exact h

/-- Bottom-up uniform positive lower bound on `expTaylor q N` for EVERY `q : FieldLeanRat`
    (including negative `q`, via `1 / expTaylor (-q) N`). -/
theorem ratExpLim_pos_lower_bound (q : FieldLeanRat) :
    ∃ (c : FieldLeanRat) (M : Nat), (0 : FieldLeanRat) < c ∧
      ∀ N : Nat, M ≤ N → c ≤ ratExpLim q N := by
  cases OrderedField.lt_trichotomy q 0 with
  | inr hor =>
    have hq0 : (0 : FieldLeanRat) ≤ q := by
      cases hor with
      | inl heq => rw [heq]; exact le_refl 0
      | inr hgt => exact le_of_lt hgt
    refine ⟨1, 1, OrderedField.zero_lt_one, ?_⟩
    intro N hN
    obtain ⟨N', rfl⟩ : ∃ N' : Nat, N = N' + 1 := ⟨N - 1, (nat_sub_add_cancel hN).symm⟩
    have h1 := expTaylor_one_add_le hq0 N'
    have h2 := ord_add_le_add_left hq0 (1 : FieldLeanRat)
    rw [add_zero] at h2
    exact ord_le_trans h2 h1
  | inl hlt =>
    have hneg_pos : (0 : FieldLeanRat) < -q := neg_pos_of_neg hlt
    let B := ratBound (-q)
    let U : FieldLeanRat := expTaylor (fieldNatCast B) (2 * B) + fieldNatCast (natPow B (2 * B))
    have hU_pos : (0 : FieldLeanRat) < U :=
      ord_lt_of_lt_of_le (expTaylor_pos_of_nonneg (fieldNatCast_nonneg B) (2 * B))
        (by have := ord_add_le_add_left (fieldNatCast_nonneg (F := FieldLeanRat) (natPow B (2 * B)))
              (expTaylor (fieldNatCast B) (2 * B))
            rw [add_zero] at this; exact this)
    let M := expModulus (ratBound q + ratBound (-q)) 1
    refine ⟨1 / (2 * U), M, div_pos OrderedField.zero_lt_one (OrderedField.mul_pos two_pos hU_pos), ?_⟩
    intro N hN
    have hrec := ratExpLim_mul_neg_cauchy q 1 N hN
    have hlow : (1 : FieldLeanRat) / 2 ≤ ratExpLim q N * ratExpLim (-q) N := by
      have h1 := (ord_absF_le_iff.mp hrec).1
      rw [fieldNatCast_two] at h1
      have hadd := ord_add_le_add_right h1 (1 : FieldLeanRat)
      rw [ord_sub_add_cancel] at hadd
      have hhalf : -(1 : FieldLeanRat) / 2 + 1 = (1 : FieldLeanRat) / 2 := by
        have h22 : (1 : FieldLeanRat) = 2 / 2 := (ord_div_self two_ne_zero).symm
        calc -(1 : FieldLeanRat) / 2 + 1
          _ = 1 - (1 : FieldLeanRat) / 2 := by rw [add_comm, ord_neg_div, ← sub_eq_add_neg]
          _ = (2 : FieldLeanRat) / 2 - 1 / 2 := by rw [← h22]
          _ = ((2 : FieldLeanRat) - 1) / 2 := ord_div_sub_div_same 2 1 2
          _ = (1 : FieldLeanRat) / 2 := by
            have hsub : (2 : FieldLeanRat) - 1 = 1 := by
              have : (2 : FieldLeanRat) = 1 + 1 := rfl
              rw [this, ord_add_sub_cancel_right]
            rw [hsub]
      rw [← hhalf]
      exact hadd
    have hnq_pos : (0 : FieldLeanRat) < ratExpLim (-q) N :=
      expTaylor_pos_of_nonneg (le_of_lt hneg_pos) N
    have hq_pos : (0 : FieldLeanRat) < ratExpLim q N :=
      ord_pos_of_mul_pos_right hnq_pos (ord_lt_of_lt_of_le (div_pos OrderedField.zero_lt_one two_pos) hlow)
    have hnq_le_U : ratExpLim (-q) N ≤ U := by
      have habs : absF (-q) ≤ fieldNatCast B := absF_rat_le_ratBound (-q)
      rw [absF_of_ge (le_of_lt hneg_pos)] at habs
      exact expTaylor_upper_bound (le_of_lt hneg_pos) habs N
    have hprod_le : (1 : FieldLeanRat) / 2 ≤ ratExpLim q N * U :=
      ord_le_trans hlow (ord_mul_le_mul_of_nonneg_left hnq_le_U (le_of_lt hq_pos))
    apply ord_le_of_mul_le_mul_right hU_pos
    have hsimp : (1 / (2 * U)) * U = (1 : FieldLeanRat) / 2 := by
      rw [ord_div_mul_right,
          ← ord_div_eq_div_mul_div 1 2 U U two_ne_zero (ne_of_gt hU_pos),
          ord_div_self (ne_of_gt hU_pos), mul_one]
    rw [hsimp]
    exact hprod_le

/-- Bottom-up convex tangent inequality (`1 + q < exp(q)` for EVERY `q ≠ 0` in `FieldLeanRat`). -/
theorem ratExpLim_convex_tangent {q : FieldLeanRat} (hq : q ≠ 0) :
    ∃ (c : FieldLeanRat) (M : Nat), (0 : FieldLeanRat) < c ∧
      ∀ N : Nat, M ≤ N → 1 + q + c ≤ ratExpLim q N := by
  cases OrderedField.lt_trichotomy 0 q with
  | inl hpos =>
    refine ⟨sq q / 2, 2, div_pos (ord_sq_pos_of_ne_zero hq) two_pos, ?_⟩
    intro N hN
    have h2 : 1 + q + sq q / 2 ≤ expTaylor q 2 := by
      change 1 + q + sq q / 2 ≤ (expTerm q 0 + expTerm q 1) + expTerm q 2
      rw [expTerm_zero_idx, expTerm_one_idx, expTerm_two_idx]
      exact le_refl _
    exact ord_le_trans h2 (expTaylor_mono_deg (le_of_lt hpos) hN)
  | inr hor =>
    cases hor with
    | inl heq => exact False.elim (hq heq.symm)
    | inr hneg =>
      cases OrderedField.lt_trichotomy q (-(1 : FieldLeanRat)) with
      | inl hlt_neg1 =>
        rcases ratExpLim_pos_lower_bound q with ⟨c0, M, hc0, hlow⟩
        refine ⟨c0, M, hc0, ?_⟩
        intro N hN
        have h1q_neg : 1 + q < 0 := by
          have h := OrderedField.add_lt_add_left hlt_neg1 (1 : FieldLeanRat)
          rw [add_neg_cancel] at h
          exact h
        have hstep := ord_add_le_add_right (le_of_lt h1q_neg) c0
        rw [zero_add] at hstep
        exact ord_le_trans hstep (hlow N hN)
      | inr hor2 =>
        have hge : -(1 : FieldLeanRat) ≤ q := by
          cases hor2 with
          | inl heq => rw [heq]; exact le_refl _
          | inr hgt => exact le_of_lt hgt
        refine ⟨sq q / 3, 3, div_pos (ord_sq_pos_of_ne_zero hq) orderedField_three_pos, ?_⟩
        intro N hN
        exact expTaylor_convex_tangent_neg_unit hge hneg N hN

/-- Bottom-up `cosh²(q) - sinh²(q) → 1` on `FieldLeanRat`. -/
theorem ratCosh_sq_sub_sinh_sq_cauchy (q : FieldLeanRat) (k N : Nat)
    (hN : expModulus (ratBound q + ratBound (-q)) k ≤ N) :
    absF (sq (coshTaylor q N) - sq (sinhTaylor q N) - 1) ≤
      (1 : FieldLeanRat) / fieldNatCast (k + 1) := by
  rw [coshTaylor_sq_sub_sinhTaylor_sq]
  exact ratExpLim_mul_neg_cauchy q k N hN

/-- Eventually `-1 < tanhTaylor q N < 1` for EVERY `q : FieldLeanRat`. -/
theorem ratTanh_bounds_eventually (q : FieldLeanRat) :
    ∃ M : Nat, ∀ N : Nat, M ≤ N →
      -(1 : FieldLeanRat) < tanhTaylor q N ∧ tanhTaylor q N < 1 := by
  rcases ratExpLim_pos_lower_bound q with ⟨c1, M1, hc1, h1⟩
  rcases ratExpLim_pos_lower_bound (-q) with ⟨c2, M2, hc2, h2⟩
  refine ⟨M1 + M2, ?_⟩
  intro N hN
  have hp : (0 : FieldLeanRat) < expTaylor q N :=
    ord_lt_of_lt_of_le hc1 (h1 N (Nat.le_trans (Nat.le_add_right M1 M2) hN))
  have hn : (0 : FieldLeanRat) < expTaylor (-q) N :=
    ord_lt_of_lt_of_le hc2 (h2 N (Nat.le_trans (Nat.le_add_left M2 M1) hN))
  exact tanhTaylor_bounds_of_pos hp hn

/-! ## Section 4: Concrete Bottom-Up Witnesses over ANY `[OrderedField F]` -/

section ConcreteWitnesses

variable {F : Type u} [OrderedField F] [DecidableRel (fun a b : F => a < b)]

/-- Constructive closed-form Brillouin/Langevin saturation sigmoid: `tanh_c(x) = x / (1 + |x|)`. -/
def constructiveBrillouinTanh (x : F) : F :=
  x / (1 + absF x)

theorem one_add_absF_pos (x : F) : (0 : F) < 1 + absF x := by
  have h := ord_add_le_add_left (absF_nonneg x) (1 : F)
  rw [add_zero] at h
  exact ord_lt_of_lt_of_le OrderedField.zero_lt_one h

/-- Bottom-up proof that `constructiveBrillouinTanh` satisfies `BrillouinTanhLaw` over ANY `[OrderedField F]`. -/
theorem constructiveBrillouinTanh_law :
    BrillouinTanhLaw (constructiveBrillouinTanh (F := F)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold constructiveBrillouinTanh
    exact ord_zero_div _
  · intro x y hxy
    unfold constructiveBrillouinTanh
    have hdx : (0 : F) < 1 + absF x := one_add_absF_pos x
    have hdy : (0 : F) < 1 + absF y := one_add_absF_pos y
    have hdenom : (0 : F) < (1 + absF x) * (1 + absF y) := OrderedField.mul_pos hdx hdy
    apply lt_of_sub_pos
    have hsub : y / (1 + absF y) - x / (1 + absF x) =
        (y * (1 + absF x) - x * (1 + absF y)) / ((1 + absF x) * (1 + absF y)) := by
      have h1 : y / (1 + absF y) = (y * (1 + absF x)) / ((1 + absF x) * (1 + absF y)) := by
        rw [mul_comm (1 + absF x), ← ord_div_eq_div_mul_div y (1 + absF y) (1 + absF x) (1 + absF x) (ne_of_gt hdy) (ne_of_gt hdx),
            ord_div_self (ne_of_gt hdx), mul_one]
      have h2 : x / (1 + absF x) = (x * (1 + absF y)) / ((1 + absF x) * (1 + absF y)) := by
        rw [← ord_div_eq_div_mul_div x (1 + absF x) (1 + absF y) (1 + absF y) (ne_of_gt hdx) (ne_of_gt hdy),
            ord_div_self (ne_of_gt hdy), mul_one]
      rw [h1, h2, ord_div_sub_div_same]
    rw [hsub]
    apply div_pos _ hdenom
    have hnum_pos : (0 : F) < y * (1 + absF x) - x * (1 + absF y) := by
      have hexp : y * (1 + absF x) - x * (1 + absF y) =
          (y - x) + (y * absF x - x * absF y) := by
        rw [mul_add, mul_add, mul_one, mul_one, sub_eq_add_neg, sub_eq_add_neg, neg_add]
        calc (y + y * absF x) + (-x + -(x * absF y))
          _ = y + (y * absF x + (-x + -(x * absF y))) := add_assoc _ _ _
          _ = y + (-x + (y * absF x + -(x * absF y))) := by
            rw [← add_assoc (y * absF x), add_comm (y * absF x) (-x), add_assoc]
          _ = (y + -x) + (y * absF x + -(x * absF y)) := (add_assoc _ _ _).symm
          _ = (y + -x) + (y * absF x - x * absF y) := by rw [← sub_eq_add_neg (y * absF x)]
      rw [hexp]
      have hdiff_pos : (0 : F) < y - x := sub_pos_of_lt hxy
      have hcross_nn : (0 : F) ≤ y * absF x - x * absF y := by
        cases OrderedField.lt_trichotomy x 0 with
        | inl hx =>
          cases OrderedField.lt_trichotomy y 0 with
          | inl hy =>
            rw [absF_of_lt hx, absF_of_lt hy, mul_neg, mul_neg, sub_eq_add_neg, neg_neg, mul_comm x y]
            rw [add_comm, add_neg_cancel]
            exact le_refl 0
          | inr hory =>
            have hy0 : (0 : F) ≤ y := by
              cases hory with
              | inl heq => rw [heq]; exact le_refl 0
              | inr hgt => exact le_of_lt hgt
            rw [absF_of_lt hx, absF_of_ge hy0, mul_neg, sub_eq_add_neg]
            exact add_nonneg (by
              rw [← mul_neg]; exact mul_nonneg hy0 (le_of_lt (neg_pos_of_neg hx)))
              (by rw [← neg_mul]; exact mul_nonneg (le_of_lt (neg_pos_of_neg hx)) hy0)
        | inr horx =>
          have hx0 : (0 : F) ≤ x := by
            cases horx with
            | inl heq => rw [heq]; exact le_refl 0
            | inr hgt => exact le_of_lt hgt
          have hy0 : (0 : F) ≤ y := ord_le_trans hx0 (le_of_lt hxy)
          rw [absF_of_ge hx0, absF_of_ge hy0, mul_comm y x, sub_self]
          exact le_refl 0
      exact ord_lt_of_lt_of_le hdiff_pos (by
        have := ord_add_le_add_left hcross_nn (y - x)
        rw [add_zero] at this; exact this)
    exact hnum_pos
  · intro x
    unfold constructiveBrillouinTanh
    have hd : (0 : F) < 1 + absF x := one_add_absF_pos x
    apply lt_of_sub_pos
    have heq : x / (1 + absF x) - (-(1 : F)) = (1 + (x + absF x)) / (1 + absF x) := by
      have hone : (1 : F) = (1 + absF x) / (1 + absF x) := (ord_div_self (ne_of_gt hd)).symm
      rw [sub_eq_add_neg, neg_neg]
      calc x / (1 + absF x) + 1
        _ = x / (1 + absF x) + (1 + absF x) / (1 + absF x) := by rw [← hone]
        _ = (x + (1 + absF x)) / (1 + absF x) := ord_div_add_div_same x (1 + absF x) (1 + absF x)
        _ = (1 + (x + absF x)) / (1 + absF x) := by
          apply congrArg (· / (1 + absF x))
          rw [add_comm 1 (absF x), ← add_assoc, add_comm (x + absF x) 1]
    rw [heq]
    apply div_pos _ hd
    have hx_nn : (0 : F) ≤ x + absF x := by
      have := ord_add_le_add_left (neg_le_absF x) x
      rw [add_neg_cancel] at this; exact this
    exact ord_lt_of_lt_of_le OrderedField.zero_lt_one (by
      have := ord_add_le_add_left hx_nn (1 : F)
      rw [add_zero] at this; exact this)
  · intro x
    unfold constructiveBrillouinTanh
    have hd : (0 : F) < 1 + absF x := one_add_absF_pos x
    apply lt_of_sub_pos
    have heq : (1 : F) - x / (1 + absF x) = (1 + (absF x - x)) / (1 + absF x) := by
      have hone : (1 : F) = (1 + absF x) / (1 + absF x) := (ord_div_self (ne_of_gt hd)).symm
      calc (1 : F) - x / (1 + absF x)
        _ = (1 + absF x) / (1 + absF x) - x / (1 + absF x) := by rw [← hone]
        _ = (1 + absF x - x) / (1 + absF x) := ord_div_sub_div_same (1 + absF x) x (1 + absF x)
        _ = (1 + (absF x - x)) / (1 + absF x) := by
          apply congrArg (· / (1 + absF x))
          rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    rw [heq]
    apply div_pos _ hd
    have hx_nn : (0 : F) ≤ absF x - x := hyst_sub_nonneg_iff.mpr (le_absF x)
    exact ord_lt_of_lt_of_le OrderedField.zero_lt_one (by
      have := ord_add_le_add_left hx_nn (1 : F)
      rw [add_zero] at this; exact this)

/-- Constructive piecewise quadratic Padé exponential over ANY `[OrderedField F]`:
    `exp_p(x) = if x < 0 then 1 / (1 - x + x²/2) else 1 + x + x²/2`. -/
def constructivePiecewiseExp (x : F) : F :=
  if x < 0 then 1 / (1 - x + sq x / 2) else 1 + x + sq x / 2

omit [DecidableRel (fun a b : F => a < b)] in
theorem quad_exp_pos_of_nonneg {x : F} (hx : (0 : F) ≤ x) :
    (0 : F) < 1 + x + sq x / 2 := by
  have h1 : (0 : F) < 1 + x :=
    ord_lt_of_lt_of_le OrderedField.zero_lt_one (by
      have := ord_add_le_add_left hx (1 : F); rw [add_zero] at this; exact this)
  have h2 : (0 : F) ≤ sq x / 2 := by
    rw [div_eq_mul_inv]; exact mul_nonneg (sq_nonneg x) (le_of_lt (inv_pos two_pos))
  exact ord_lt_of_lt_of_le h1 (by
    have := ord_add_le_add_left h2 (1 + x); rw [add_zero] at this; exact this)

omit [DecidableRel (fun a b : F => a < b)] in
theorem quad_exp_strict_mono_nonneg {x y : F} (hx : (0 : F) ≤ x) (hxy : x < y) :
    1 + x + sq x / 2 < 1 + y + sq y / 2 := by
  have h1 : 1 + x < 1 + y := OrderedField.add_lt_add_left hxy 1
  have hsq : sq x ≤ sq y := by
    unfold sq
    exact ord_mul_le_mul_nonneg (le_of_lt hxy) (le_of_lt hxy) hx (ord_le_trans hx (le_of_lt hxy))
  have h2 : sq x / 2 ≤ sq y / 2 := ord_div_le_div_right hsq two_pos
  exact ord_lt_of_lt_of_le
    (by rw [add_comm (1 + x), add_comm (1 + y)]
        exact OrderedField.add_lt_add_left h1 (sq x / 2))
    (ord_add_le_add_left h2 (1 + y))

theorem constructivePiecewiseExp_pos (x : F) :
    (0 : F) < constructivePiecewiseExp x := by
  unfold constructivePiecewiseExp
  split
  · rename_i hlt
    have hnx : (0 : F) ≤ -x := le_of_lt (neg_pos_of_neg hlt)
    have hden : (0 : F) < 1 - x + sq x / 2 := by
      have heq : 1 - x + sq x / 2 = 1 + (-x) + sq (-x) / 2 := by
        rw [sub_eq_add_neg]; unfold sq; rw [neg_mul_neg]
      rw [heq]; exact quad_exp_pos_of_nonneg hnx
    exact div_pos OrderedField.zero_lt_one hden
  · rename_i hn
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt => exact False.elim (hn hlt)
    | inr hor =>
      have hx : (0 : F) ≤ x := by
        cases hor with
        | inl heq => rw [heq]; exact le_refl 0
        | inr hgt => exact le_of_lt hgt
      exact quad_exp_pos_of_nonneg hx

/-- Bottom-up proof that `constructivePiecewiseExp` satisfies `BoltzmannExpLaw` over ANY `[OrderedField F]`. -/
theorem constructivePiecewiseExp_law :
    BoltzmannExpLaw (constructivePiecewiseExp (F := F)) := by
  refine ⟨?_, ?_⟩
  · unfold constructivePiecewiseExp
    split
    · rename_i hlt; exact False.elim (OrderedField.lt_irrefl 0 hlt)
    · unfold sq; rw [add_zero, mul_zero, ord_zero_div, add_zero]
  · intro x y hxy
    unfold constructivePiecewiseExp
    split
    · rename_i hx
      split
      · rename_i hy
        have hnx : (0 : F) ≤ -x := le_of_lt (neg_pos_of_neg hx)
        have hny : (0 : F) ≤ -y := le_of_lt (neg_pos_of_neg hy)
        have hny_lt : -y < -x := ord_neg_lt_neg hxy
        have hd_y : (0 : F) < 1 - y + sq y / 2 := by
          have heq : 1 - y + sq y / 2 = 1 + (-y) + sq (-y) / 2 := by
            rw [sub_eq_add_neg]; unfold sq; rw [neg_mul_neg]
          rw [heq]; exact quad_exp_pos_of_nonneg hny
        have hd_lt : 1 - y + sq y / 2 < 1 - x + sq x / 2 := by
          have h1 : 1 - y + sq y / 2 = 1 + (-y) + sq (-y) / 2 := by
            rw [sub_eq_add_neg]; unfold sq; rw [neg_mul_neg]
          have h2 : 1 - x + sq x / 2 = 1 + (-x) + sq (-x) / 2 := by
            rw [sub_eq_add_neg]; unfold sq; rw [neg_mul_neg]
          rw [h1, h2]
          exact quad_exp_strict_mono_nonneg hny hny_lt
        have h1 : (1 : F) / (1 - x + sq x / 2) = inv (1 - x + sq x / 2) := by
          rw [div_eq_mul_inv, one_mul]
        have h2 : (1 : F) / (1 - y + sq y / 2) = inv (1 - y + sq y / 2) := by
          rw [div_eq_mul_inv, one_mul]
        rw [h1, h2]
        exact ord_inv_lt_inv_of_pos hd_y hd_lt
      · rename_i hny
        have hnx : (0 : F) ≤ -x := le_of_lt (neg_pos_of_neg hx)
        have hden_gt : (1 : F) < 1 - x + sq x / 2 := by
          have h1 : 1 - x + sq x / 2 = 1 + (-x) + sq (-x) / 2 := by
            rw [sub_eq_add_neg]; unfold sq; rw [neg_mul_neg]
          rw [h1]
          have hpos : (0 : F) < -x := neg_pos_of_neg hx
          have h1x : (1 : F) < 1 + (-x) := by
            have := OrderedField.add_lt_add_left hpos (1 : F); rw [add_zero] at this; exact this
          have hsq : (0 : F) ≤ sq (-x) / 2 := by
            rw [div_eq_mul_inv]; exact mul_nonneg (sq_nonneg (-x)) (le_of_lt (inv_pos two_pos))
          exact ord_lt_of_lt_of_le h1x (by
            have := ord_add_le_add_left hsq (1 + (-x)); rw [add_zero] at this; exact this)
        have hleft_lt : 1 / (1 - x + sq x / 2) < 1 := by
          have h1 : (1 : F) / (1 - x + sq x / 2) = inv (1 - x + sq x / 2) := by
            rw [div_eq_mul_inv, one_mul]
          rw [h1]
          have hlt := ord_inv_lt_inv_of_pos OrderedField.zero_lt_one hden_gt
          have hi1 : inv (1 : F) = 1 := by
            have h : (1 : F) * inv (1 : F) = 1 :=
              mul_inv_cancel (ne_of_gt (OrderedField.zero_lt_one (F := F)))
            rw [one_mul] at h; exact h
          exact hi1 ▸ hlt
        have hy0 : (0 : F) ≤ y := by
          cases OrderedField.lt_trichotomy y 0 with
          | inl hl => exact False.elim (hny hl)
          | inr hor =>
            cases hor with
            | inl heq => rw [heq]; exact le_refl 0
            | inr hg => exact le_of_lt hg
        have hright_ge : (1 : F) ≤ 1 + y + sq y / 2 := by
          have hy_nn : (0 : F) ≤ y + sq y / 2 := add_nonneg hy0 (by
            rw [div_eq_mul_inv]; exact mul_nonneg (sq_nonneg y) (le_of_lt (inv_pos two_pos)))
          rw [add_assoc]
          have := ord_add_le_add_left hy_nn (1 : F); rw [add_zero] at this; exact this
        exact ord_lt_of_lt_of_le hleft_lt hright_ge
    · rename_i hnx
      split
      · rename_i hy
        exact False.elim (hnx (OrderedField.lt_trans hxy hy))
      · have hx0 : (0 : F) ≤ x := by
          cases OrderedField.lt_trichotomy x 0 with
          | inl hl => exact False.elim (hnx hl)
          | inr hor =>
            cases hor with
            | inl heq => rw [heq]; exact le_refl 0
            | inr hg => exact le_of_lt hg
        exact quad_exp_strict_mono_nonneg hx0 hxy

/-- Strict convex tangent inequality for `constructivePiecewiseExp`:
    `x ≠ 0 → 1 + x < constructivePiecewiseExp x` over ANY `[OrderedField F]`. -/
theorem constructivePiecewiseExp_strict_tangent {x : F} (hx : x ≠ 0) :
    1 + x < constructivePiecewiseExp x := by
  unfold constructivePiecewiseExp
  split
  · rename_i hlt
    have hden_pos : (0 : F) < 1 - x + sq x / 2 := by
      have heq : 1 - x + sq x / 2 = 1 + (-x) + sq (-x) / 2 := by
        rw [sub_eq_add_neg]; unfold sq; rw [neg_mul_neg]
      rw [heq]; exact quad_exp_pos_of_nonneg (le_of_lt (neg_pos_of_neg hlt))
    apply lt_of_sub_pos
    have hsub : 1 / (1 - x + sq x / 2) - (1 + x) =
        (1 - (1 + x) * (1 - x + sq x / 2)) / (1 - x + sq x / 2) := by
      have h1 : 1 + x = ((1 + x) * (1 - x + sq x / 2)) / (1 - x + sq x / 2) :=
        (mul_div_cancel_right (1 + x) (ne_of_gt hden_pos)).symm
      calc 1 / (1 - x + sq x / 2) - (1 + x)
        _ = 1 / (1 - x + sq x / 2) - ((1 + x) * (1 - x + sq x / 2)) / (1 - x + sq x / 2) := by
          rw [← h1]
        _ = (1 - (1 + x) * (1 - x + sq x / 2)) / (1 - x + sq x / 2) :=
          ord_div_sub_div_same 1 ((1 + x) * (1 - x + sq x / 2)) (1 - x + sq x / 2)
    rw [hsub]
    apply div_pos _ hden_pos
    -- Expand `1 - (1 + x)(1 - x + x²/2) = x²/2 * (1 - x) > 0` since `x < 0`!
    have hnum_eq : 1 - (1 + x) * (1 - x + sq x / 2) = (sq x / 2) * (1 - x) := by
      have hexp : (1 + x) * (1 - x + sq x / 2) = 1 - (sq x / 2) * (1 - x) := by
        have hmid : (1 + x) * (1 - x) = 1 - sq x := by
          rw [add_mul, one_mul, sub_eq_add_neg, mul_add, mul_one, mul_neg]
          rw [add_assoc 1 (-x), ← add_assoc (-x) x, neg_add_cancel, zero_add]
          rw [sub_eq_add_neg]; rfl
        rw [mul_add, hmid, add_mul, one_mul]
        have hhalf : sq x / 2 + sq x / 2 = sq x := by
          rw [ord_div_add_div_same]
          have h2 : sq x + sq x = sq x * 2 := by
            have h11 : (2 : F) = 1 + 1 := rfl; rw [h11, mul_add, mul_one]
          rw [h2, mul_div_cancel_right _ two_ne_zero]
        have hsq_half : (sq x / 2) * (1 - x) = sq x / 2 - (sq x / 2) * x := by
          rw [sub_eq_add_neg (1 : F) x, mul_add, mul_one, mul_neg, ← sub_eq_add_neg]
        rw [hsq_half]
        have hr : 1 - (sq x / 2 - (sq x / 2) * x) = 1 + (-(sq x / 2) + (sq x / 2) * x) := by
          rw [sub_eq_add_neg (1 : F), sub_eq_add_neg (sq x / 2), neg_add, neg_neg]
        have hl : (1 - sq x) + (sq x / 2 + x * (sq x / 2)) = 1 + (-(sq x / 2) + (sq x / 2) * x) := by
          have h1 : 1 - sq x = 1 + (-(sq x / 2) + -(sq x / 2)) := by
            have hneg : (1 : F) + -(sq x / 2 + sq x / 2) = (1 : F) + -sq x :=
              congrArg (fun t : F => (1 : F) + -t) hhalf
            rw [neg_add] at hneg
            exact (sub_eq_add_neg (1 : F) (sq x)).trans hneg.symm
          let h := sq x / 2
          calc (1 - sq x) + (h + x * h)
            _ = (1 + (-h + -h)) + (h + h * x) := by rw [h1, mul_comm x h]
            _ = 1 + ((-h + -h) + (h + h * x)) := add_assoc _ _ _
            _ = 1 + (-h + (-h + (h + h * x))) := by
              apply congrArg (1 + ·); exact add_assoc _ _ _
            _ = 1 + (-h + h * x) := by
              apply congrArg (1 + ·)
              apply congrArg (-h + ·)
              rw [← add_assoc (-h) h, neg_add_cancel, zero_add]
        exact hl.trans hr.symm
      rw [hexp, sub_eq_add_neg, neg_sub]
      calc (1 : F) + ((sq x / 2) * (1 - x) - 1)
        _ = ((sq x / 2) * (1 - x) - 1) + 1 := add_comm _ _
        _ = (sq x / 2) * (1 - x) := ord_sub_add_cancel _ _
    rw [hnum_eq]
    have h1x_pos : (0 : F) < 1 - x := by
      rw [sub_eq_add_neg]
      exact ord_lt_of_lt_of_le OrderedField.zero_lt_one (by
        have := ord_add_le_add_left (le_of_lt (neg_pos_of_neg hlt)) (1 : F)
        rw [add_zero] at this; exact this)
    exact OrderedField.mul_pos (div_pos (ord_sq_pos_of_ne_zero hx) two_pos) h1x_pos
  · apply lt_of_sub_pos
    rw [add_comm (1 + x), ord_add_sub_cancel_right]
    exact div_pos (ord_sq_pos_of_ne_zero hx) two_pos

/-- Concrete constructive Shockley diode over ANY `[OrderedField F]`. -/
def constructiveShockleyDiode (Is vt_inv : F) : F → F :=
  shockleyCurrent Is vt_inv (constructivePiecewiseExp (F := F))

/-- Bottom-up proof that `constructiveShockleyDiode` is a strict drift-diffusion diode. -/
theorem constructiveShockleyDiode_is_diode {Is vt_inv : F}
    (hIs : (0 : F) < Is) (hvt : (0 : F) < vt_inv) :
    IsDriftDiffusionDiode (constructiveShockleyDiode Is vt_inv) :=
  shockley_is_drift_diffusion_diode hIs hvt constructivePiecewiseExp_law

/-- Bottom-up strict passivity for `constructiveShockleyDiode` (`v ≠ 0 → 0 < v * i_D(v)`). -/
theorem constructiveShockleyDiode_strict_pos_power {Is vt_inv v : F}
    (hIs : (0 : F) < Is) (hvt : (0 : F) < vt_inv) (hv : v ≠ 0) :
    (0 : F) < v * constructiveShockleyDiode Is vt_inv v :=
  diode_strict_pos_power (constructiveShockleyDiode_is_diode hIs hvt) hv

/-- Bottom-up non-negative passivity for `constructiveShockleyDiode` (`∀ v, 0 ≤ v * i_D(v)`). -/
theorem constructiveShockleyDiode_nonneg_power {Is vt_inv : F}
    (hIs : (0 : F) < Is) (hvt : (0 : F) < vt_inv) (v : F) :
    (0 : F) ≤ v * constructiveShockleyDiode Is vt_inv v :=
  diode_nonneg_power (constructiveShockleyDiode_is_diode hIs hvt) v

end ConcreteWitnesses

/-! ### Exact 2-Jet Exponential Homomorphism over ANY `[NonOrderedField K]` -/

/-- Truncated polynomial ring `K[ε]/(ε³)` representing `c0 + c1 ε + c2 ε²`. -/
structure Jet2 (K : Type u) where
  c0 : K
  c1 : K
  c2 : K

namespace Jet2

variable {K : Type u} [NonOrderedField K]

def one : Jet2 K := ⟨1, 0, 0⟩

def mul (x y : Jet2 K) : Jet2 K :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩

/-- Nilpotent 2-jet element `a ε + b ε² ∈ (ε) ⊂ K[ε]/(ε³)`. -/
def nilAdd (u v : K × K) : K × K :=
  (u.1 + v.1, u.2 + v.2)

/-- Exact truncated exponential homomorphism `exp(a ε + b ε²) = 1 + a ε + (b + a²/2) ε²`. -/
def jet2ExpHom (u : K × K) : Jet2 K :=
  ⟨1, u.1, u.2 + (u.1 * u.1) / 2⟩

omit [NonOrderedField K] in
theorem ext {x y : Jet2 K} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

theorem jet2ExpHom_zero :
    jet2ExpHom ((0 : K), (0 : K)) = one := by
  apply ext
  · rfl
  · rfl
  · change NonOrderedField.zero + (NonOrderedField.zero * NonOrderedField.zero) / 2 = NonOrderedField.zero
    have hzmul : ∀ a : K, NonOrderedField.zero * a = NonOrderedField.zero := by
      intro a
      have h1 := NonOrderedField.right_distrib (NonOrderedField.zero) NonOrderedField.zero a
      rw [NonOrderedField.zero_add] at h1
      have h2 : NonOrderedField.zero * a + (-(NonOrderedField.zero * a)) =
          (NonOrderedField.zero * a + NonOrderedField.zero * a) + (-(NonOrderedField.zero * a)) :=
        congrArg (· + -(NonOrderedField.zero * a)) h1
      rw [NonOrderedField.add_neg_cancel, NonOrderedField.add_assoc,
          NonOrderedField.add_neg_cancel, NonOrderedField.add_zero] at h2
      exact h2.symm
    rw [NonOrderedField.zero_add, hzmul, NonOrderedField.div_def, hzmul]

theorem jet2ExpHom_add (h2 : (2 : K) ≠ 0) (u v : K × K) :
    jet2ExpHom (nilAdd u v) = mul (jet2ExpHom u) (jet2ExpHom v) := by
  apply ext
  · exact (NonOrderedField.one_mul 1).symm
  · change u.1 + v.1 = NonOrderedField.one * v.1 + u.1 * NonOrderedField.one
    rw [NonOrderedField.one_mul, NonOrderedField.mul_one, NonOrderedField.add_comm]
  · change (u.2 + v.2) + ((u.1 + v.1) * (u.1 + v.1)) / 2 =
      NonOrderedField.one * (v.2 + (v.1 * v.1) / 2) + u.1 * v.1 + (u.2 + (u.1 * u.1) / 2) * NonOrderedField.one
    rw [NonOrderedField.one_mul, NonOrderedField.mul_one]
    have hsq : ((u.1 + v.1) * (u.1 + v.1)) / 2 =
        (u.1 * u.1) / 2 + u.1 * v.1 + (v.1 * v.1) / 2 := by
      have hexp : (u.1 + v.1) * (u.1 + v.1) =
          u.1 * u.1 + (2 * (u.1 * v.1) + v.1 * v.1) := by
        rw [NonOrderedField.right_distrib, NonOrderedField.left_distrib, NonOrderedField.left_distrib,
            NonOrderedField.mul_comm v.1 u.1]
        have h11 : (2 : K) = NonOrderedField.one + NonOrderedField.one := rfl
        rw [h11, NonOrderedField.right_distrib, NonOrderedField.one_mul, NonOrderedField.add_assoc]
        apply congrArg (u.1 * u.1 + ·)
        rw [← NonOrderedField.add_assoc, NonOrderedField.add_comm (u.1 * v.1) (u.1 * v.1),
            NonOrderedField.add_assoc]
      rw [hexp, NonOrderedField.div_def, NonOrderedField.right_distrib, NonOrderedField.right_distrib]
      have hmid : (2 * (u.1 * v.1)) * NonOrderedField.inv 2 = u.1 * v.1 := by
        rw [NonOrderedField.mul_comm (2 : K), NonOrderedField.mul_assoc,
            NonOrderedField.mul_inv_cancel h2, NonOrderedField.mul_one]
      rw [hmid, ← NonOrderedField.add_assoc, ← NonOrderedField.div_def, ← NonOrderedField.div_def]
    rw [hsq]
    let a2 := (u.1 * u.1) / 2
    let b2 := (v.1 * v.1) / 2
    let ab := u.1 * v.1
    calc (u.2 + v.2) + (a2 + ab + b2)
      _ = v.2 + (b2 + (ab + (u.2 + a2))) := by
        rw [NonOrderedField.add_comm u.2 v.2, NonOrderedField.add_assoc]
        apply congrArg (v.2 + ·)
        calc u.2 + (a2 + ab + b2)
          _ = u.2 + (b2 + (a2 + ab)) := by rw [NonOrderedField.add_comm (a2 + ab) b2]
          _ = b2 + (u.2 + (a2 + ab)) := by
            rw [← NonOrderedField.add_assoc u.2 b2, NonOrderedField.add_comm u.2 b2, NonOrderedField.add_assoc]
          _ = b2 + (u.2 + (ab + a2)) := by rw [NonOrderedField.add_comm a2 ab]
          _ = b2 + (ab + (u.2 + a2)) := by
            rw [← NonOrderedField.add_assoc u.2 ab, NonOrderedField.add_comm u.2 ab, NonOrderedField.add_assoc]
      _ = (v.2 + b2) + ab + (u.2 + a2) := by
        rw [← NonOrderedField.add_assoc v.2 b2, ← NonOrderedField.add_assoc (v.2 + b2) ab]

end Jet2

/-! ## Section 11: Genuine `CauchyReal` Exponential, Hyperbolic & Shockley Diode Laws

Zero-axiom, zero-postulation continuum realization of `exp`, `cosh`, `sinh`, `tanh`,
and the Shockley drift-diffusion diode law over `CauchyReal` (with Bishop–Bridges
setoid equivalence `≈ᵣ`). No piecewise rational proxies are used.
-/

section CauchyRealTranscendentals

/-- Bridge lemma: `fieldNatCast n = ratNatCast n` over `FieldLeanRat`. -/
private theorem cae_fieldNatCast_eq_ratNatCast : ∀ n : Nat,
    fieldNatCast (F := FieldLeanRat) n = ratNatCast n
  | 0 => rfl
  | n + 1 => by
    change fieldNatCast (F := FieldLeanRat) n + 1 = ratNatCast n + 1
    rw [cae_fieldNatCast_eq_ratNatCast n]

/-- Bridge lemma: `absF q = ratAbs q` over `FieldLeanRat`. -/
private theorem cae_absF_eq_ratAbs (q : FieldLeanRat) : absF q = ratAbs q := by
  unfold absF ratAbs
  cases instDecidableLtFieldLeanRat q 0 with
  | isTrue h => exact if_pos h
  | isFalse h => exact if_neg h

/-- Bridge lemma: `(1 : FieldLeanRat) / fieldNatCast (k + 1) = invSucc k`. -/
private theorem cae_one_div_eq_invSucc (k : Nat) :
    (1 : FieldLeanRat) / fieldNatCast (k + 1) = invSucc k := by
  rw [div_eq_mul_inv, one_mul, cae_fieldNatCast_eq_ratNatCast, invSucc_eq_inv]

/-- `0 < 1` in `FieldLeanRat`. -/
private theorem cae_zero_lt_one : (0 : FieldLeanRat) < 1 :=
  OrderedField.zero_lt_one

/-- `inv 1 = 1` in `FieldLeanRat`. -/
private theorem cae_inv_one : inv (1 : FieldLeanRat) = 1 := by
  have h := mul_inv_cancel (a := (1 : FieldLeanRat)) (ne_of_gt cae_zero_lt_one)
  rwa [one_mul] at h

/-- `inv (a * b) = inv a * inv b` for nonzero `a, b` in `FieldLeanRat`. -/
private theorem cae_inv_mul {a b : FieldLeanRat} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := fun h => by
    have h' : inv a * (a * b) = inv a * 0 := congrArg (fun t => inv a * t) h
    rw [mul_zero, ← mul_assoc, inv_mul_cancel ha, one_mul] at h'
    exact hb h'
  apply ord_mul_left_cancel hab
  rw [mul_inv_cancel hab]
  symm
  calc (a * b) * (inv a * inv b)
      = a * (b * (inv a * inv b)) := mul_assoc a b _
    _ = a * (inv a * (b * inv b)) := by rw [← mul_assoc b, mul_comm b (inv a), mul_assoc (inv a)]
    _ = a * (inv a * 1) := by rw [mul_inv_cancel hb]
    _ = a * inv a := by rw [mul_one]
    _ = 1 := mul_inv_cancel ha

/-- Triangle inequality `|a - c| ≤ |a - b| + |b - c|`. -/
private theorem cae_absF_sub_le (a b c : FieldLeanRat) :
    absF (a - c) ≤ absF (a - b) + absF (b - c) := by
  rw [cae_absF_eq_ratAbs, cae_absF_eq_ratAbs, cae_absF_eq_ratAbs]
  exact ratAbs_sub_le a b c

/-- `absF 0 = 0`. -/
private theorem cae_absF_zero : absF (0 : FieldLeanRat) = 0 := by
  rw [cae_absF_eq_ratAbs]; exact ratAbs_zero

/-- `|a / c| = |a| / c` for `c > 0`. -/
private theorem cae_absF_div_pos (a : FieldLeanRat) {c : FieldLeanRat} (hc : (0 : FieldLeanRat) < c) :
    absF (a / c) = absF a / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, absF_mul,
      absF_of_nonneg (le_of_lt (inv_pos hc))]

/-- Algebraic telescoping bound: `|a^k - b^k| ≤ k * B^(k-1) * |a - b|` for `|a|, |b| ≤ B`. -/
private theorem cae_fieldPow_sub_abs_le {a b B : FieldLeanRat}
    (ha : absF a ≤ B) (hb : absF b ≤ B) :
    ∀ k : Nat, absF (fieldPow a k - fieldPow b k) ≤
      fieldNatCast k * fieldPow B (k - 1) * absF (a - b)
  | 0 => by
    rw [fieldPow_zero, fieldPow_zero, sub_self, cae_absF_zero, fieldNatCast_zero, zero_mul, zero_mul]
    exact le_refl 0
  | 1 => by
    rw [fieldPow_one, fieldPow_one, fieldNatCast_one, Nat.sub_self, fieldPow_zero, one_mul, one_mul]
    exact le_refl _
  | k + 2 => by
    have ih := cae_fieldPow_sub_abs_le ha hb (k + 1)
    have hB0 : (0 : FieldLeanRat) ≤ B := ord_le_trans (absF_nonneg a) ha
    have hsplit : fieldPow a (k + 2) - fieldPow b (k + 2) =
        (fieldPow a (k + 1) - fieldPow b (k + 1)) * a +
        fieldPow b (k + 1) * (a - b) := by
      rw [fieldPow_succ, fieldPow_succ, sub_mul, mul_sub,
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      calc fieldPow a (k + 1) * a + -(fieldPow b (k + 1) * b)
          = fieldPow a (k + 1) * a + (0 + -(fieldPow b (k + 1) * b)) := by rw [zero_add]
        _ = fieldPow a (k + 1) * a + ((-(fieldPow b (k + 1) * a) + fieldPow b (k + 1) * a) + -(fieldPow b (k + 1) * b)) := by
              rw [neg_add_cancel]
        _ = (fieldPow a (k + 1) * a + -(fieldPow b (k + 1) * a)) + (fieldPow b (k + 1) * a + -(fieldPow b (k + 1) * b)) := by
              rw [add_assoc (-(fieldPow b (k + 1) * a)), ← add_assoc (fieldPow a (k + 1) * a)]
    rw [hsplit]
    have htri := absF_add_le ((fieldPow a (k + 1) - fieldPow b (k + 1)) * a)
                             (fieldPow b (k + 1) * (a - b))
    rw [absF_mul, absF_mul] at htri
    have hpow_b : absF (fieldPow b (k + 1)) ≤ fieldPow B (k + 1) := by
      induction (k + 1) with
      | zero =>
        rw [fieldPow_zero, fieldPow_zero, absF_of_nonneg (le_of_lt cae_zero_lt_one)]
        exact le_refl 1
      | succ m ihm =>
        rw [fieldPow_succ, fieldPow_succ, absF_mul]
        exact ord_le_trans (ord_mul_le_mul_of_nonneg_right ihm (absF_nonneg b)) (ord_mul_le_mul_of_nonneg_left hb (fieldPow_nonneg hB0 m))
    have hterm1 : absF (fieldPow a (k + 1) - fieldPow b (k + 1)) * absF a ≤
        (fieldNatCast (k + 1) * fieldPow B k * absF (a - b)) * B :=
      ord_le_trans (ord_mul_le_mul_of_nonneg_right ih (absF_nonneg a))
        (ord_mul_le_mul_of_nonneg_left ha
          (mul_nonneg (mul_nonneg (fieldNatCast_nonneg (k + 1)) (fieldPow_nonneg hB0 k)) (absF_nonneg (a - b))))
    have hterm2 : absF (fieldPow b (k + 1)) * absF (a - b) ≤
        fieldPow B (k + 1) * absF (a - b) :=
      ord_mul_le_mul_of_nonneg_right hpow_b (absF_nonneg (a - b))
    have h1eq : (fieldNatCast (k + 1) * fieldPow B k * absF (a - b)) * B =
        fieldNatCast (k + 1) * fieldPow B (k + 1) * absF (a - b) := by
      rw [mul_assoc (fieldNatCast (k + 1) * fieldPow B k), mul_comm (absF (a - b)) B,
          ← mul_assoc (fieldNatCast (k + 1) * fieldPow B k),
          mul_assoc (fieldNatCast (k + 1)) (fieldPow B k) B, ← fieldPow_succ]
    have h2eq : fieldPow B (k + 1) * absF (a - b) =
        (1 : FieldLeanRat) * fieldPow B (k + 1) * absF (a - b) := by
      rw [one_mul]
    rw [h1eq] at hterm1
    rw [h2eq] at hterm2
    have hsum := ord_add_le_add hterm1 hterm2
    rw [← add_mul, ← add_mul] at hsum
    exact ord_le_trans htri hsum

/-- Termwise Lipschitz bound for `expTerm` on `[-B, B]`. -/
private theorem cae_expTerm_sub_abs_le {a b B : FieldLeanRat}
    (ha : absF a ≤ B) (hb : absF b ≤ B) (k : Nat) :
    absF (expTerm a (k + 1) - expTerm b (k + 1)) ≤
      expTerm B k * absF (a - b) := by
  unfold expTerm
  have hpos : (0 : FieldLeanRat) < fieldNatCast (natFact (k + 1)) := fieldNatCast_fact_pos (k + 1)
  rw [ord_div_sub_div_same, cae_absF_div_pos _ hpos]
  have hpow := cae_fieldPow_sub_abs_le ha hb (k + 1)
  have h1 := ord_div_le_div_right hpow hpos
  have hfact_eq : fieldNatCast (F := FieldLeanRat) (natFact (k + 1)) =
      fieldNatCast (k + 1) * fieldNatCast (natFact k) :=
    fieldNatCast_mul (k + 1) (natFact k)
  have hne : fieldNatCast (F := FieldLeanRat) (k + 1) ≠ 0 :=
    ne_of_gt (fieldNatCast_pos_succ k)
  have hfk_ne : fieldNatCast (F := FieldLeanRat) (natFact k) ≠ 0 :=
    ne_of_gt (fieldNatCast_fact_pos k)
  have hsimp : (fieldNatCast (k + 1) * fieldPow B k * absF (a - b)) /
      fieldNatCast (natFact (k + 1)) =
      (fieldPow B k / fieldNatCast (natFact k)) * absF (a - b) := by
    rw [hfact_eq, div_eq_mul_inv, div_eq_mul_inv, cae_inv_mul hne hfk_ne]
    have hrearr : (fieldNatCast (k + 1) * fieldPow B k * absF (a - b)) *
          (inv (fieldNatCast (k + 1)) * inv (fieldNatCast (natFact k))) =
        (fieldNatCast (k + 1) * inv (fieldNatCast (k + 1))) *
          ((fieldPow B k * inv (fieldNatCast (natFact k))) * absF (a - b)) := by
      calc (fieldNatCast (k + 1) * fieldPow B k * absF (a - b)) *
              (inv (fieldNatCast (k + 1)) * inv (fieldNatCast (natFact k)))
          = ((fieldNatCast (k + 1) * (fieldPow B k * absF (a - b))) *
              inv (fieldNatCast (k + 1))) * inv (fieldNatCast (natFact k)) := by
            rw [mul_assoc (fieldNatCast (k + 1)), ← mul_assoc _ (inv (fieldNatCast (k + 1)))]
        _ = (fieldNatCast (k + 1) * inv (fieldNatCast (k + 1))) *
              ((fieldPow B k * absF (a - b)) * inv (fieldNatCast (natFact k))) := by
            rw [mul_assoc (fieldNatCast (k + 1)), mul_comm (fieldPow B k * absF (a - b)) (inv (fieldNatCast (k + 1))),
                ← mul_assoc (fieldNatCast (k + 1)), mul_assoc]
        _ = (fieldNatCast (k + 1) * inv (fieldNatCast (k + 1))) *
              ((fieldPow B k * inv (fieldNatCast (natFact k))) * absF (a - b)) := by
            rw [mul_assoc (fieldPow B k), mul_comm (absF (a - b)) (inv (fieldNatCast (natFact k))),
                ← mul_assoc (fieldPow B k)]
    rw [hrearr, mul_inv_cancel hne, one_mul]
  exact hsimp ▸ h1

/-- Sharp uniform Lipschitz bound for `expTaylor` on `[-B, B]` for ALL degrees `N : Nat`. -/
theorem expTaylor_lipschitz_le {a b B : FieldLeanRat}
    (ha : absF a ≤ B) (hb : absF b ≤ B) :
    ∀ N : Nat, absF (expTaylor a (N + 1) - expTaylor b (N + 1)) ≤ expTaylor B N * absF (a - b)
  | 0 => by
    have hsplit : expTaylor a 1 - expTaylor b 1 = expTerm a 1 - expTerm b 1 := by
      have h0 : ∀ x : FieldLeanRat, expTaylor x 0 = 1 := fun x => by
        unfold expTaylor expTerm
        change fieldPow _ 0 / fieldNatCast 1 = 1
        rw [fieldPow_zero, fieldNatCast_one, ord_div_one]
      have ha1 : expTaylor a 1 = 1 + expTerm a 1 := by
        change expTaylor a 0 + expTerm a 1 = 1 + expTerm a 1; rw [h0 a]
      have hb1 : expTaylor b 1 = 1 + expTerm b 1 := by
        change expTaylor b 0 + expTerm b 1 = 1 + expTerm b 1; rw [h0 b]
      rw [ha1, hb1]
      calc (1 + expTerm a 1) - (1 + expTerm b 1)
          = (1 + expTerm a 1) + (-(1 : FieldLeanRat) + -(expTerm b 1)) := by
              rw [sub_eq_add_neg, neg_add]
        _ = (1 + -(1 : FieldLeanRat)) + (expTerm a 1 + -(expTerm b 1)) := by
              rw [add_assoc (1 : FieldLeanRat), ← add_assoc (expTerm a 1),
                  add_comm (expTerm a 1) (-(1 : FieldLeanRat)),
                  add_assoc (-(1 : FieldLeanRat)), ← add_assoc (1 : FieldLeanRat)]
        _ = expTerm a 1 - expTerm b 1 := by
              rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hsplit]
    exact cae_expTerm_sub_abs_le ha hb 0
  | N + 1 => by
    have ih := expTaylor_lipschitz_le ha hb N
    have hsplit : expTaylor a (N + 2) - expTaylor b (N + 2) =
        (expTaylor a (N + 1) - expTaylor b (N + 1)) + (expTerm a (N + 2) - expTerm b (N + 2)) := by
      change (expTaylor a (N + 1) + expTerm a (N + 2)) - (expTaylor b (N + 1) + expTerm b (N + 2)) = _
      rw [sub_eq_add_neg, neg_add, sub_eq_add_neg (expTaylor a (N + 1)), sub_eq_add_neg (expTerm a (N + 2)),
          add_assoc (expTaylor a (N + 1)), ← add_assoc (expTerm a (N + 2)),
          add_comm (expTerm a (N + 2)) (-expTaylor b (N + 1)),
          add_assoc (-expTaylor b (N + 1)), ← add_assoc (expTaylor a (N + 1))]
    rw [hsplit]
    have htri := absF_add_le (expTaylor a (N + 1) - expTaylor b (N + 1))
                             (expTerm a (N + 2) - expTerm b (N + 2))
    have ht := cae_expTerm_sub_abs_le ha hb (N + 1)
    have hsum := ord_add_le_add ih ht
    rw [← add_mul] at hsum
    exact ord_le_trans htri hsum

/-- Elementary integer upper bound on `exp(B)`: for any `B : Nat`,
    `expTaylor (fieldNatCast B) N ≤ fieldNatCast (expLipNat B)` for all `N`. -/
def expLipNat (B : Nat) : Nat :=
  (2 * B + 2) * natPow (B + 1) (2 * B) + 1

theorem expLipNat_pos (B : Nat) : 0 < expLipNat B :=
  Nat.succ_pos _

private theorem cae_natPow_pos {b : Nat} (hb : 0 < b) : ∀ n : Nat, 0 < natPow b n
  | 0 => Nat.succ_pos 0
  | n + 1 => Nat.mul_pos (cae_natPow_pos hb n) hb

private theorem cae_expTerm_le_pow_succ (B k : Nat) (hk : k ≤ 2 * B) :
    expTerm (fieldNatCast (F := FieldLeanRat) B) k ≤
      fieldNatCast (F := FieldLeanRat) (natPow (B + 1) (2 * B)) := by
  unfold expTerm
  have hfact_ge1 : (1 : FieldLeanRat) ≤ fieldNatCast (natFact k) := by
    have := fieldNatCast_le_of_le (F := FieldLeanRat) (natFact_pos k)
    rwa [fieldNatCast_one (F := FieldLeanRat)] at this
  have hdiv : fieldPow (fieldNatCast (F := FieldLeanRat) B) k / fieldNatCast (natFact k) ≤
      fieldPow (fieldNatCast (F := FieldLeanRat) B) k := by
    have hinv : inv (fieldNatCast (F := FieldLeanRat) (natFact k)) ≤ 1 := by
      have := ord_inv_le_inv_of_pos cae_zero_lt_one hfact_ge1
      rwa [cae_inv_one] at this
    rw [div_eq_mul_inv]
    have hpow_nn := fieldPow_nonneg (fieldNatCast_nonneg (F := FieldLeanRat) B) k
    have := ord_mul_le_mul_of_nonneg_left hinv hpow_nn
    rwa [mul_one] at this
  have hpow_mono : fieldPow (fieldNatCast (F := FieldLeanRat) B) k ≤
      fieldPow (fieldNatCast (F := FieldLeanRat) (B + 1)) (2 * B) := by
    have hle1 : fieldNatCast (F := FieldLeanRat) B ≤ fieldNatCast (B + 1) :=
      fieldNatCast_le_of_le (Nat.le_succ B)
    have h1 := fieldPow_le_fieldPow (fieldNatCast_nonneg B) hle1 k
    have hge1 : (1 : FieldLeanRat) ≤ fieldNatCast (F := FieldLeanRat) (B + 1) := by
      have := fieldNatCast_le_of_le (F := FieldLeanRat) (Nat.succ_pos B)
      rwa [fieldNatCast_one (F := FieldLeanRat)] at this
    have h2 : ∀ d : Nat, fieldPow (fieldNatCast (F := FieldLeanRat) (B + 1)) k ≤
        fieldPow (fieldNatCast (F := FieldLeanRat) (B + 1)) (k + d) := fun d => by
      induction d with
      | zero => exact le_refl _
      | succ d' ih =>
        rw [Nat.add_succ]
        have hstep : fieldPow (fieldNatCast (F := FieldLeanRat) (B + 1)) (k + d') ≤
            fieldPow (fieldNatCast (F := FieldLeanRat) (B + 1)) (k + d') * fieldNatCast (B + 1) := by
          have hp_nn := fieldPow_nonneg (fieldNatCast_nonneg (F := FieldLeanRat) (B + 1)) (k + d')
          have := ord_mul_le_mul_of_nonneg_left hge1 hp_nn
          rwa [mul_one] at this
        exact ord_le_trans ih hstep
    have heq : k + (2 * B - k) = 2 * B := z_nat_add_sub_cancel' hk
    have h3 := h2 (2 * B - k)
    rw [heq] at h3
    exact ord_le_trans h1 h3
  exact ord_le_trans hdiv (by rw [← fieldPow_natCast (F := FieldLeanRat) (B + 1) (2 * B)]; exact hpow_mono)

private theorem cae_expTaylor_le_expLipNat (B N : Nat) :
    expTaylor (fieldNatCast (F := FieldLeanRat) B) N ≤
      fieldNatCast (F := FieldLeanRat) (expLipNat B) := by
  have hub := expTaylor_upper_bound (fieldNatCast_nonneg (F := FieldLeanRat) B) (le_refl _) N
  have hsum : ∀ M : Nat, M ≤ 2 * B →
      expTaylor (fieldNatCast (F := FieldLeanRat) B) M ≤
        fieldNatCast (F := FieldLeanRat) ((M + 1) * natPow (B + 1) (2 * B)) := fun M hM => by
    induction M with
    | zero =>
      have h0 : expTaylor (fieldNatCast (F := FieldLeanRat) B) 0 = 1 := by
        unfold expTaylor expTerm
        change fieldPow _ 0 / fieldNatCast 1 = 1
        rw [fieldPow_zero, fieldNatCast_one, ord_div_one]
      rw [h0, Nat.one_mul]
      have := fieldNatCast_le_of_le (F := FieldLeanRat) (cae_natPow_pos (Nat.succ_pos B) (2 * B))
      rwa [fieldNatCast_one (F := FieldLeanRat)] at this
    | succ m ih =>
      have h1 := ih (Nat.le_of_succ_le hM)
      have h2 := cae_expTerm_le_pow_succ B (m + 1) hM
      have h3 := ord_add_le_add h1 h2
      have hcast : fieldNatCast (F := FieldLeanRat) ((m + 1) * natPow (B + 1) (2 * B)) +
          fieldNatCast (natPow (B + 1) (2 * B)) =
          fieldNatCast ((m + 2) * natPow (B + 1) (2 * B)) := by
        rw [← fieldNatCast_add]
        exact congrArg (fieldNatCast (F := FieldLeanRat))
          (Nat.succ_mul (m + 1) (natPow (B + 1) (2 * B))).symm
      rw [hcast] at h3
      exact h3
  have htail_le : fieldNatCast (F := FieldLeanRat) (natPow B (2 * B)) ≤
      fieldNatCast (natPow (B + 1) (2 * B)) := by
    apply fieldNatCast_le_of_le
    induction (2 * B) with
    | zero => exact Nat.le_refl 1
    | succ d ih => exact Nat.mul_le_mul ih (Nat.le_succ B)
  have h1 := ord_add_le_add (hsum (2 * B) (Nat.le_refl _)) htail_le
  have h2 : fieldNatCast (F := FieldLeanRat) ((2 * B + 1) * natPow (B + 1) (2 * B)) +
      fieldNatCast (natPow (B + 1) (2 * B)) ≤
      fieldNatCast (expLipNat B) := by
    rw [← fieldNatCast_add]
    apply fieldNatCast_le_of_le
    unfold expLipNat
    rw [Nat.succ_mul (2 * B + 1) (natPow (B + 1) (2 * B))]
    exact Nat.le_succ _
  exact ord_le_trans hub (ord_le_trans h1 h2)

/-- Pointwise Lipschitz bound for `ratExpLim` on `[-B, B]`. -/
private theorem cae_ratExpLim_lipschitz {a b : FieldLeanRat} {B : Nat}
    (ha : absF a ≤ fieldNatCast B) (hb : absF b ≤ fieldNatCast B) (N : Nat) :
    absF (ratExpLim a (N + 1) - ratExpLim b (N + 1)) ≤
      fieldNatCast (expLipNat B) * absF (a - b) := by
  have h1 := expTaylor_lipschitz_le ha hb N
  have h2 := cae_expTaylor_le_expLipNat B N
  exact ord_le_trans h1 (ord_mul_le_mul_of_nonneg_right h2 (absF_nonneg (a - b)))

private theorem cae_nat_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

private theorem cae_one_le_sub_one {n : Nat} (h : 2 ≤ n) : 1 ≤ n - 1 :=
  match n, h with
  | _ + 2, _ => Nat.succ_le_succ (Nat.zero_le _)

private theorem cae_natMax_choice (a b : Nat) : natMax a b = a ∨ natMax a b = b := by
  unfold natMax
  cases Nat.decLe a b with
  | isTrue _ => exact Or.inr rfl
  | isFalse _ => exact Or.inl rfl

private theorem cae_expLip_cancel (B k : Nat) :
    fieldNatCast (F := FieldLeanRat) (expLipNat B) *
      invSucc (expLipNat B * (k + 1) - 1) = (1 : FieldLeanRat) / fieldNatCast (k + 1) := by
  have hprod_pos : 0 < expLipNat B * (k + 1) := Nat.mul_pos (expLipNat_pos B) (Nat.succ_pos k)
  have hsub : expLipNat B * (k + 1) - 1 + 1 = expLipNat B * (k + 1) :=
    nat_sub_add_cancel hprod_pos
  rw [invSucc_eq_inv, hsub, ← cae_fieldNatCast_eq_ratNatCast, fieldNatCast_mul]
  have hLne : fieldNatCast (F := FieldLeanRat) (expLipNat B) ≠ 0 :=
    fieldNatCast_ne_zero_of_pos (expLipNat_pos B)
  have hkne : fieldNatCast (F := FieldLeanRat) (k + 1) ≠ 0 :=
    ne_of_gt (fieldNatCast_pos_succ k)
  rw [cae_inv_mul hLne hkne, ← mul_assoc, mul_inv_cancel hLne, one_mul, div_eq_mul_inv, one_mul]

/-- Monotonicity of `expModulus` (pure `Nat`, zero `omega`). -/
private theorem cae_expModulus_mono {B₁ B₂ k₁ k₂ : Nat} (hB : B₁ ≤ B₂) (hk : k₁ ≤ k₂) :
    expModulus B₁ k₁ ≤ expModulus B₂ k₂ := by
  unfold expModulus
  have h2B : 2 * B₁ ≤ 2 * B₂ := Nat.mul_le_mul_left 2 hB
  have hpow1 : natPow B₁ (2 * B₁) ≤ natPow B₂ (2 * B₁) := by
    induction (2 * B₁) with
    | zero => exact Nat.le_refl 1
    | succ d ih => exact Nat.mul_le_mul ih hB
  have hpow2 : natPow B₂ (2 * B₁) ≤ natPow B₂ (2 * B₂) := by
    cases Nat.eq_zero_or_pos B₂ with
    | inl hz =>
      subst hz
      have hB1z : B₁ = 0 := Nat.eq_zero_of_le_zero hB
      subst hB1z; exact Nat.le_refl 1
    | inr hp =>
      have hd : 2 * B₁ + (2 * B₂ - 2 * B₁) = 2 * B₂ := z_nat_add_sub_cancel' h2B
      rw [← hd]
      induction (2 * B₂ - 2 * B₁) with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        rw [Nat.add_succ]
        exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hp)
  exact Nat.add_le_add h2B (Nat.mul_le_mul (Nat.le_trans hpow1 hpow2) (Nat.succ_le_succ hk))

/-- Monotone cumulative index for evaluating a `CauchyReal` at precision `1 / (L * (k + 1))`. -/
private def cae_monoIdx (x : CauchyReal) (L : Nat) : Nat → Nat
  | 0 => natMax (x.mod 0) (x.mod (L - 1))
  | k + 1 => natMax (k + 1) (natMax (cae_monoIdx x L k) (x.mod (L * (k + 2) - 1)))

private theorem cae_monoIdx_ge_mod0 (x : CauchyReal) (L : Nat) :
    ∀ k : Nat, x.mod 0 ≤ cae_monoIdx x L k
  | 0 => le_natMax_left _ _
  | k + 1 => Nat.le_trans (cae_monoIdx_ge_mod0 x L k) (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _))

private theorem cae_monoIdx_ge_mod (x : CauchyReal) (L : Nat) :
    ∀ k : Nat, x.mod (L * (k + 1) - 1) ≤ cae_monoIdx x L k
  | 0 => by
    change x.mod (L * 1 - 1) ≤ natMax (x.mod 0) (x.mod (L - 1))
    rw [Nat.mul_one]
    exact le_natMax_right _ _
  | k + 1 => Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _)

private theorem cae_monoIdx_mono (x : CauchyReal) (L : Nat) {m n : Nat} (hmn : m ≤ n) :
    cae_monoIdx x L m ≤ cae_monoIdx x L n := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    rw [hm]; exact Nat.le_refl _
  | succ n' ih =>
    cases Nat.lt_or_eq_of_le hmn with
    | inl hlt => exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt)) (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _))
    | inr heq => rw [heq]; exact Nat.le_refl _

/-- Elementary `|expTaylor a N| ≤ expTaylor |a| N` for any `a : FieldLeanRat`. -/
private theorem cae_absF_expTaylor_le (a : FieldLeanRat) :
    ∀ N : Nat, absF (expTaylor a N) ≤ expTaylor (absF a) N
  | 0 => by
    have h0 : ∀ x : FieldLeanRat, expTaylor x 0 = 1 := fun x => by
      unfold expTaylor expTerm
      change fieldPow x 0 / fieldNatCast 1 = 1
      rw [fieldPow_zero, fieldNatCast_one, ord_div_one]
    rw [h0 a, h0 (absF a), absF_of_nonneg (le_of_lt cae_zero_lt_one)]
    exact le_refl 1
  | N + 1 => by
    have ih := cae_absF_expTaylor_le a N
    have hterm : absF (expTerm a (N + 1)) = expTerm (absF a) (N + 1) := by
      unfold expTerm
      rw [cae_absF_div_pos _ (fieldNatCast_fact_pos (N + 1))]
      have hpow : absF (fieldPow a (N + 1)) = fieldPow (absF a) (N + 1) := by
        induction (N + 1) with
        | zero =>
          rw [fieldPow_zero, fieldPow_zero, absF_of_nonneg (le_of_lt cae_zero_lt_one)]
        | succ m ihm =>
          rw [fieldPow_succ, fieldPow_succ, absF_mul, ihm]
      rw [hpow]
    change absF (expTaylor a N + expTerm a (N + 1)) ≤ expTaylor (absF a) N + expTerm (absF a) (N + 1)
    exact ord_le_trans (absF_add_le _ _) (ord_add_le_add ih (by rw [hterm]; exact le_refl _))

/-- Helper: `fieldNatCast n ≥ 1` whenever `1 ≤ n`. -/
private theorem cae_one_le_natCast {n : Nat} (hn : 1 ≤ n) :
    (1 : FieldLeanRat) ≤ fieldNatCast n := by
  have h := fieldNatCast_le_of_le (F := FieldLeanRat) hn
  rwa [fieldNatCast_one] at h

/-- Helper: `k ≤ expModulus B k` whenever `1 ≤ B`. -/
private theorem cae_le_expModulus {B : Nat} (hB : 1 ≤ B) (k : Nat) :
    k ≤ expModulus B k := by
  unfold expModulus
  have hp : 1 ≤ natPow B (2 * B) := cae_natPow_pos hB (2 * B)
  have h1 : k + 1 ≤ natPow B (2 * B) * (k + 1) := by
    have := Nat.mul_le_mul_right (k + 1) hp
    rwa [Nat.one_mul] at this
  exact Nat.le_trans (Nat.le_succ k) (Nat.le_trans h1 (Nat.le_add_left _ _))

/-- Evaluation degree `cae_deg B n` dominates `expModulus (B + B) (2 * n + 1)` and `2 * n + 1`. -/
private def cae_deg (B n : Nat) : Nat :=
  expModulus (B + B) (2 * n + 1) + 1

private theorem cae_deg_ge_expMod {B n : Nat} :
    expModulus B (2 * n + 1) ≤ cae_deg B n :=
  Nat.le_trans (cae_expModulus_mono (Nat.le_add_right B B) (Nat.le_refl _)) (Nat.le_succ _)

private theorem cae_deg_ge_doubleMod (B n : Nat) :
    expModulus (B + B) (2 * n + 1) ≤ cae_deg B n :=
  Nat.le_succ _

/-- `|x.seq idx| ≤ fieldNatCast (realBound x)`. -/
private theorem cae_realBound_absF (x : CauchyReal) (idx : Nat) (hidx : x.mod 0 ≤ idx) :
    absF (x.seq idx) ≤ fieldNatCast (realBound x) := by
  rw [cae_absF_eq_ratAbs, cae_fieldNatCast_eq_ratNatCast]
  exact realBound_spec x idx hidx

private theorem cae_monoIdx_ge_self (x : CauchyReal) (L : Nat) :
    ∀ k : Nat, k ≤ cae_monoIdx x L k
  | 0 => Nat.zero_le _
  | _ + 1 => le_natMax_left _ _

/-- Genuine continuum real exponential `realExp : CauchyReal → CauchyReal`.
    Evaluates `expTaylor` along the monotone-indexed rational sequence of `x`,
    with explicit computable modulus `fun k => 4 * k + 3`. No piecewise proxies used. -/
def realExp (x : CauchyReal) : CauchyReal :=
  mkRegularCauchy
    (fun n => ratExpLim (x.seq (cae_monoIdx x (expLipNat (realBound x)) (2 * n + 1)))
                        (cae_deg (realBound x) n))
    (fun k => 4 * k + 3)
    (fun k m n hm hn => by
      let B := realBound x
      let L := expLipNat B
      let idx := fun j => cae_monoIdx x L (2 * j + 1)
      let deg := fun j => cae_deg B j
      have hkm_base : k ≤ m := Nat.le_trans (Nat.le_add_right k (3 * k + 3)) (by
        have heq : k + (3 * k + 3) = 4 * k + 3 := by
          rw [← Nat.add_assoc, show k + 3 * k = 4 * k from by rw [Nat.succ_mul 3 k, Nat.add_comm]]
        rw [heq]; exact hm)
      have hkn_base : k ≤ n := Nat.le_trans (Nat.le_add_right k (3 * k + 3)) (by
        have heq : k + (3 * k + 3) = 4 * k + 3 := by
          rw [← Nat.add_assoc, show k + 3 * k = 4 * k from by rw [Nat.succ_mul 3 k, Nat.add_comm]]
        rw [heq]; exact hn)
      have hkm : 2 * k + 1 ≤ 2 * m + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hkm_base)
      have hkn : 2 * k + 1 ≤ 2 * n + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hkn_base)
      have hdeg_m : expModulus B (2 * k + 1) ≤ deg m :=
        Nat.le_trans (cae_expModulus_mono (Nat.le_refl B) hkm) cae_deg_ge_expMod
      have hdeg_n : expModulus B (2 * k + 1) ≤ deg n :=
        Nat.le_trans (cae_expModulus_mono (Nat.le_refl B) hkn) cae_deg_ge_expMod
      have hbm : absF (x.seq (idx m)) ≤ fieldNatCast B :=
        cae_realBound_absF x (idx m) (cae_monoIdx_ge_mod0 x L (2 * m + 1))
      have hbn : absF (x.seq (idx n)) ≤ fieldNatCast B :=
        cae_realBound_absF x (idx n) (cae_monoIdx_ge_mod0 x L (2 * n + 1))
      have h1 : absF (ratExpLim (x.seq (idx m)) (deg m) - ratExpLim (x.seq (idx m)) (deg n)) ≤
          invSucc (2 * k + 1) := by
        rw [← cae_one_div_eq_invSucc]
        exact expTaylor_cauchy_bound hbm hdeg_m hdeg_n
      have hdiff : absF (x.seq (idx m) - x.seq (idx n)) ≤
          invSucc (L * (2 * k + 2) - 1) := by
        rw [cae_absF_eq_ratAbs]
        exact x.cauchy (L * (2 * k + 2) - 1) (idx m) (idx n)
          (Nat.le_trans (cae_monoIdx_ge_mod x L (2 * k + 1)) (cae_monoIdx_mono x L hkm))
          (Nat.le_trans (cae_monoIdx_ge_mod x L (2 * k + 1)) (cae_monoIdx_mono x L hkn))
      have h2 : absF (ratExpLim (x.seq (idx m)) (deg n) - ratExpLim (x.seq (idx n)) (deg n)) ≤
          invSucc (2 * k + 1) := by
        have hlip := cae_ratExpLim_lipschitz hbm hbn (expModulus (B + B) (2 * n + 1))
        have hmul := ord_mul_le_mul_of_nonneg_left hdiff (fieldNatCast_nonneg (F := FieldLeanRat) L)
        rw [cae_expLip_cancel B (2 * k + 1), cae_one_div_eq_invSucc] at hmul
        exact ord_le_trans hlip hmul
      rw [← cae_absF_eq_ratAbs]
      have htri := cae_absF_sub_le (ratExpLim (x.seq (idx m)) (deg m))
                                   (ratExpLim (x.seq (idx m)) (deg n))
                                   (ratExpLim (x.seq (idx n)) (deg n))
      have hsum := ord_add_le_add h1 h2
      rw [invSucc_add_invSucc_eq k] at hsum
      exact ord_le_trans htri hsum)

/-- Helper: `|expTaylor a N * expTaylor (-a) N - 1|` bound. -/
private theorem cae_expTaylor_mul_neg_err {a : FieldLeanRat} {B k N : Nat}
    (ha : absF a ≤ fieldNatCast B) (hN : expModulus (B + B) k ≤ N) :
    absF (expTaylor a N * expTaylor (-a) N - 1) ≤ invSucc k := by
  have hna : absF (-a) ≤ fieldNatCast B := by rwa [absF_neg]
  have h := expTaylor_add_cauchy_bound ha hna hN
  rw [add_neg_cancel, expTaylor_zero, absF_sub_comm, cae_one_div_eq_invSucc] at h
  exact h

/-- Helper: `expTaylor` upper bound by `fieldNatCast (expLipNat B)` for all `|a| ≤ B`. -/
private theorem cae_expTaylor_abs_le_lip {a : FieldLeanRat} {B N : Nat}
    (ha : absF a ≤ fieldNatCast B) :
    absF (expTaylor a N) ≤ fieldNatCast (expLipNat B) :=
  ord_le_trans (cae_absF_expTaylor_le a N)
    (ord_le_trans (expTaylor_mono_nonneg (absF_nonneg a) ha N) (cae_expTaylor_le_expLipNat B N))

/-- Helper: `expTaylor (a/2) N` is uniformly bounded away from zero in absolute value. -/
private theorem cae_sq_expTaylor_half_lb {a : FieldLeanRat} {B N : Nat}
    (ha : absF a ≤ fieldNatCast B) (hN : expModulus (B + B) 1 ≤ N) :
    let L := expLipNat B
    let h := a * inv (fieldNatCast 2)
    invSucc (4 * L * L - 1) ≤ expTaylor h N * expTaylor h N := by
  let L := expLipNat B
  let h := a * inv (fieldNatCast 2)
  have hh_abs : absF h ≤ fieldNatCast B := by
    have h2pos : (0 : FieldLeanRat) < fieldNatCast 2 := fieldNatCast_pos_succ 1
    have h2ge1 : (1 : FieldLeanRat) ≤ fieldNatCast 2 := cae_one_le_natCast (Nat.le_succ 1)
    have hinv_le1 : inv (fieldNatCast (F := FieldLeanRat) 2) ≤ 1 := by
      have := ord_inv_le_inv_of_pos cae_zero_lt_one h2ge1
      rwa [cae_inv_one] at this
    rw [absF_mul, absF_of_nonneg (le_of_lt (inv_pos h2pos))]
    have := ord_mul_le_mul_of_nonneg_left hinv_le1 (absF_nonneg a)
    rw [mul_one] at this
    exact ord_le_trans this ha
  have hprod := cae_expTaylor_mul_neg_err hh_abs hN
  have hhalf_le : invSucc 1 ≤ absF (expTaylor h N * expTaylor (-h) N) := by
    have hneg := ((absF_le_iff _ _).mp hprod).1
    have h1 : (1 : FieldLeanRat) - invSucc 1 ≤ expTaylor h N * expTaylor (-h) N := by
      have := ord_add_le_add_right hneg 1
      rw [ord_sub_add_cancel, add_comm (-invSucc 1) 1, ← sub_eq_add_neg] at this
      exact this
    have heq : (1 : FieldLeanRat) - invSucc 1 = invSucc 1 := by
      have h2 := invSucc_add_invSucc_eq 0
      have h0 : invSucc 0 = (1 : FieldLeanRat) := by
        rw [invSucc_eq_inv, ratNatCast_one, cae_inv_one]
      rw [h0] at h2
      rw [← h2, add_comm, ord_add_sub_cancel_right]
    rw [heq] at h1
    exact ord_le_trans h1 (le_absF _)
  rw [absF_mul] at hhalf_le
  have hub := cae_expTaylor_abs_le_lip (N := N) (by rwa [absF_neg] : absF (-h) ≤ fieldNatCast B)
  have hlb_mul : invSucc 1 ≤ absF (expTaylor h N) * fieldNatCast L :=
    ord_le_trans hhalf_le (ord_mul_le_mul_of_nonneg_left hub (absF_nonneg _))
  have hLpos : (0 : FieldLeanRat) < fieldNatCast L := fieldNatCast_pos_of_pos (expLipNat_pos B)
  have h1L : invSucc (2 * L - 1) ≤ absF (expTaylor h N) := by
    have hdiv := ord_div_le_div_right hlb_mul hLpos
    have hrhs : (absF (expTaylor h N) * fieldNatCast L) / fieldNatCast L = absF (expTaylor h N) := by
      rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel (ne_of_gt hLpos), mul_one]
    have hlhs : invSucc 1 / fieldNatCast L = invSucc (2 * L - 1) := by
      have hpos : 0 < 2 * L := Nat.mul_pos (Nat.succ_pos 1) (expLipNat_pos B)
      rw [invSucc_eq_inv, invSucc_eq_inv, nat_sub_add_cancel hpos, div_eq_mul_inv,
          ← cae_fieldNatCast_eq_ratNatCast, ← cae_fieldNatCast_eq_ratNatCast, fieldNatCast_mul]
      exact (cae_inv_mul (ne_of_gt (fieldNatCast_pos_succ 1)) (ne_of_gt hLpos)).symm
    rwa [hrhs, hlhs] at hdiv
  have hsq : invSucc (2 * L - 1) * invSucc (2 * L - 1) ≤ absF (expTaylor h N) * absF (expTaylor h N) :=
    ord_mul_le_mul_nonneg h1L h1L (invSucc_nonneg _) (absF_nonneg _)
  have habs_sq : absF (expTaylor h N) * absF (expTaylor h N) = expTaylor h N * expTaylor h N := by
    rw [← absF_mul, absF_of_nonneg (by
      cases OrderedField.lt_trichotomy 0 (expTaylor h N) with
      | inl hp => exact le_of_lt (OrderedField.mul_pos hp hp)
      | inr hor =>
        cases hor with
        | inl hz => rw [← hz, zero_mul]; exact le_refl 0
        | inr hn =>
          have hneg : (0 : FieldLeanRat) < -(expTaylor h N) := by
            have := ord_neg_lt_neg hn; rwa [neg_zero] at this
          have hpos := OrderedField.mul_pos hneg hneg
          rw [neg_mul_neg] at hpos; exact le_of_lt hpos)]
  have hinv_sq : invSucc (2 * L - 1) * invSucc (2 * L - 1) = invSucc (4 * L * L - 1) := by
    rw [invSucc_mul_invSucc]
    congr 1
    have h2L : (2 * L - 1) + 1 = 2 * L := nat_sub_add_cancel (Nat.mul_pos (Nat.succ_pos 1) (expLipNat_pos B))
    rw [h2L]
    have heq : 2 * L * (2 * L) = 4 * L * L := by
      calc 2 * L * (2 * L) = (2 * L * 2) * L := (cae_nat_mul_assoc _ _ _).symm
        _ = (2 * 2 * L) * L := by rw [cae_nat_mul_assoc 2 L 2, Nat.mul_comm L 2, ← cae_nat_mul_assoc 2 2 L]
        _ = 4 * L * L := rfl
    rw [heq]
  rwa [habs_sq, hinv_sq] at hsq

/-- Uniform strict positivity of `expTaylor a N` for EVERY `a ∈ [-B, B]` via `a/2` squaring. -/
private theorem cae_expTaylor_pos_lb {a : FieldLeanRat} {B N : Nat}
    (ha : absF a ≤ fieldNatCast B)
    (hN : expModulus (B + B) (8 * expLipNat B * expLipNat B - 1) ≤ N) :
    invSucc (8 * expLipNat B * expLipNat B - 1) ≤ expTaylor a N := by
  let L := expLipNat B
  let K := 8 * L * L - 1
  have hLpos : 0 < L := expLipNat_pos B
  have h4pos : 0 < 4 * L * L := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 3) hLpos) hLpos
  have h8pos : 0 < 8 * L * L := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 7) hLpos) hLpos
  have h1_le_K : 1 ≤ K := by
    have : 2 ≤ 8 * L * L := by
      have hL1 : 1 ≤ L := hLpos
      have : 8 * 1 * 1 ≤ 8 * L * L := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hL1) hL1
      exact Nat.le_trans (by decide : 2 ≤ 8 * 1 * 1) this
    exact cae_one_le_sub_one this
  have hN1 : expModulus (B + B) 1 ≤ N :=
    Nat.le_trans (cae_expModulus_mono (Nat.le_refl _) h1_le_K) hN
  let h := a * inv (fieldNatCast 2)
  have hh_abs : absF h ≤ fieldNatCast B := by
    have h2pos : (0 : FieldLeanRat) < fieldNatCast 2 := fieldNatCast_pos_succ 1
    have hinv_le1 : inv (fieldNatCast (F := FieldLeanRat) 2) ≤ 1 := by
      have := ord_inv_le_inv_of_pos cae_zero_lt_one (cae_one_le_natCast (Nat.le_succ 1))
      rwa [cae_inv_one] at this
    rw [absF_mul, absF_of_nonneg (le_of_lt (inv_pos h2pos))]
    have := ord_mul_le_mul_of_nonneg_left hinv_le1 (absF_nonneg a)
    rw [mul_one] at this
    exact ord_le_trans this ha
  have hsq_lb := cae_sq_expTaylor_half_lb ha hN1
  have hhh : h + h = a := by
    change a * inv (fieldNatCast 2) + a * inv (fieldNatCast 2) = a
    have hhalf_sum : inv (fieldNatCast (F := FieldLeanRat) 2) + inv (fieldNatCast 2) = 1 := by
      have h := invSucc_add_invSucc_eq 0
      have h0 : invSucc 0 = 1 := by rw [invSucc_eq_inv, ratNatCast_one, cae_inv_one]
      rw [h0, invSucc_eq_inv, ← cae_fieldNatCast_eq_ratNatCast] at h
      exact h
    rw [← mul_add, hhalf_sum, mul_one]
  have hadd := expTaylor_add_cauchy_bound hh_abs hh_abs hN
  rw [hhh, cae_one_div_eq_invSucc] at hadd
  have hlo : expTaylor h N * expTaylor h N - invSucc K ≤ expTaylor a N := by
    have hneg := ((absF_le_iff _ _).mp hadd).1
    have := ord_add_le_add_right hneg (expTaylor h N * expTaylor h N)
    rw [ord_sub_add_cancel, add_comm (-invSucc K), ← sub_eq_add_neg] at this
    exact this
  have h2K : invSucc K + invSucc K = invSucc (4 * L * L - 1) := by
    have h := invSucc_add_invSucc_eq (4 * L * L - 1)
    have heq : 2 * (4 * L * L - 1) + 1 = K := by
      have h4 : (4 * L * L - 1) + 1 = 4 * L * L := nat_sub_add_cancel h4pos
      have h8 : (8 * L * L - 1) + 1 = 8 * L * L := nat_sub_add_cancel h8pos
      apply Nat.succ.inj
      change 2 * (4 * L * L - 1) + 1 + 1 = (8 * L * L - 1) + 1
      rw [h8, Nat.add_assoc, show 1 + 1 = 2 from rfl, ← Nat.mul_succ]
      change 2 * ((4 * L * L - 1) + 1) = 8 * L * L
      rw [h4]
      calc 2 * (4 * L * L) = 2 * (4 * (L * L)) := by rw [cae_nat_mul_assoc 4 L L]
        _ = 8 * (L * L) := by rw [← cae_nat_mul_assoc 2 4 (L * L)]
        _ = 8 * L * L := (cae_nat_mul_assoc 8 L L).symm
    rwa [heq] at h
  have hdiff_lb : invSucc K ≤ expTaylor h N * expTaylor h N - invSucc K := by
    have h := ord_sub_le_sub_of_le hsq_lb (le_refl (invSucc K))
    rw [← h2K, ord_add_sub_cancel_right] at h
    exact h
  exact ord_le_trans hdiff_lb hlo

/-- **`RealPos (realExp x)`** for every `x : CauchyReal`. -/
private theorem cae_le_two_mul_succ {k n : Nat} (h : k ≤ n) : k ≤ 2 * n + 1 :=
  Nat.le_trans h (Nat.le_trans (Nat.le_mul_of_pos_left n (Nat.succ_pos 1)) (Nat.le_succ _))

def realExp_pos (x : CauchyReal) : RealPos (realExp x) :=
  let B := realBound x
  let L := expLipNat B
  let K := 8 * L * L - 1
  ⟨K, K, fun n hn => by
    let idx := cae_monoIdx x L (2 * n + 1)
    have hbx : absF (x.seq idx) ≤ fieldNatCast B :=
      cae_realBound_absF x idx (cae_monoIdx_ge_mod0 x L (2 * n + 1))
    have hKn : K ≤ 2 * n + 1 := Nat.le_trans hn (cae_le_two_mul_succ (Nat.le_refl n))
    have hN : expModulus (B + B) K ≤ cae_deg B n :=
      Nat.le_trans (cae_expModulus_mono (Nat.le_refl _) hKn) (cae_deg_ge_doubleMod B n)
    exact cae_expTaylor_pos_lb hbx hN⟩

private theorem cae_invSucc_double_eq (m : Nat) (hm : 0 < m) :
    invSucc (2 * m - 1) + invSucc (2 * m - 1) = invSucc (m - 1) := by
  have heq : 2 * (m - 1) + 1 = 2 * m - 1 := by
    apply Nat.succ.inj
    change 2 * (m - 1) + 1 + 1 = (2 * m - 1) + 1
    rw [nat_sub_add_cancel (Nat.mul_pos (Nat.succ_pos 1) hm),
        Nat.add_assoc, show 1 + 1 = 2 from rfl,
        ← Nat.mul_succ 2 (m - 1)]
    change 2 * ((m - 1) + 1) = 2 * m
    rw [nat_sub_add_cancel hm]
  have h := invSucc_add_invSucc_eq (m - 1)
  rwa [heq] at h

private theorem cae_invSucc_3_le_4 (m : Nat) (hm : 0 < m) :
    invSucc (4 * m - 1) + (invSucc (4 * m - 1) + invSucc (4 * m - 1)) ≤ invSucc (m - 1) := by
  have h2m : 0 < 2 * m := Nat.mul_pos (Nat.succ_pos 1) hm
  have h4 : 2 * (2 * m) = 4 * m := (cae_nat_mul_assoc 2 2 m).symm
  have ha : invSucc (4 * m - 1) + invSucc (4 * m - 1) = invSucc (2 * m - 1) := by
    have h := cae_invSucc_double_eq (2 * m) h2m
    rwa [h4] at h
  have hb := cae_invSucc_double_eq m hm
  have hnn := ord_add_le_add_left (invSucc_nonneg (4 * m - 1))
    (invSucc (4 * m - 1) + (invSucc (4 * m - 1) + invSucc (4 * m - 1)))
  rw [add_zero] at hnn
  have h4eq : (invSucc (4 * m - 1) + (invSucc (4 * m - 1) + invSucc (4 * m - 1))) + invSucc (4 * m - 1) =
      invSucc (m - 1) := by
    calc (invSucc (4 * m - 1) + (invSucc (4 * m - 1) + invSucc (4 * m - 1))) + invSucc (4 * m - 1)
        = (invSucc (4 * m - 1) + invSucc (4 * m - 1)) + (invSucc (4 * m - 1) + invSucc (4 * m - 1)) := by
            rw [add_assoc (invSucc (4 * m - 1)), add_assoc (invSucc (4 * m - 1)),
                ← add_assoc (invSucc (4 * m - 1))]
      _ = invSucc (2 * m - 1) + invSucc (2 * m - 1) := by rw [ha]
      _ = invSucc (m - 1) := hb
  rwa [h4eq] at hnn

/-- Computable `Type`-valued equivalence certificate (explicit modulus `Σ' N : Nat`),
    allowing `RealPos` transfer in `Type` with zero `Classical.choice` or `Nonempty`. -/
private def RealEquivMod (x y : CauchyReal) : Type :=
  ∀ k : Nat, Σ' N : Nat, ∀ n : Nat, N ≤ n → ratAbs (x.seq n - y.seq n) ≤ invSucc k

private def cae_equivMod_of_seq_eq {x y : CauchyReal} (N₀ : Nat)
    (h : ∀ n : Nat, N₀ ≤ n → x.seq n = y.seq n) : RealEquivMod x y :=
  fun k => ⟨N₀, fun n hn => by
    rw [h n hn, sub_self, ratAbs_zero]
    exact invSucc_nonneg k⟩

private def cae_equivMod_symm {x y : CauchyReal} (h : RealEquivMod x y) : RealEquivMod y x :=
  fun k =>
    let ⟨N, hN⟩ := h k
    ⟨N, fun n hn => by rw [ratAbs_sub_comm]; exact hN n hn⟩

private def cae_equivMod_trans {x y z : CauchyReal}
    (hxy : RealEquivMod x y) (hyz : RealEquivMod y z) : RealEquivMod x z :=
  fun k =>
    let ⟨N1, h1⟩ := hxy (2 * k + 1)
    let ⟨N2, h2⟩ := hyz (2 * k + 1)
    ⟨natMax N1 N2, fun n hn => by
      have htri := ratAbs_sub_le (x.seq n) (y.seq n) (z.seq n)
      have hs := ord_add_le_add
        (h1 n (Nat.le_trans (le_natMax_left _ _) hn))
        (h2 n (Nat.le_trans (le_natMax_right _ _) hn))
      rw [invSucc_add_invSucc_eq k] at hs
      exact ord_le_trans htri hs⟩

private def cae_realSub_congr_mod {x₁ x₂ y₁ y₂ : CauchyReal}
    (hx : RealEquivMod x₁ x₂) (hy : RealEquivMod y₁ y₂) :
    RealEquivMod (realSub x₁ y₁) (realSub x₂ y₂) :=
  fun k =>
    let ⟨N1, h1⟩ := hx (2 * k + 1)
    let ⟨N2, h2⟩ := hy (2 * k + 1)
    ⟨natMax N1 N2, fun n hn => by
      change ratAbs ((x₁.seq n + -(y₁.seq n)) - (x₂.seq n + -(y₂.seq n))) ≤ invSucc k
      have hrew : (x₁.seq n + -(y₁.seq n)) - (x₂.seq n + -(y₂.seq n)) =
          (x₁.seq n - x₂.seq n) + -(y₁.seq n - y₂.seq n) := by
        rw [sub_eq_add_neg, neg_add, neg_neg, sub_eq_add_neg (x₁.seq n), sub_eq_add_neg (y₁.seq n),
            neg_add, neg_neg, add_add_add_comm]
      rw [hrew]
      have htri := ratAbs_add_le (x₁.seq n - x₂.seq n) (-(y₁.seq n - y₂.seq n))
      rw [ratAbs_neg] at htri
      have hs := ord_add_le_add
        (h1 n (Nat.le_trans (le_natMax_left _ _) hn))
        (h2 n (Nat.le_trans (le_natMax_right _ _) hn))
      rw [invSucc_add_invSucc_eq k] at hs
      exact ord_le_trans htri hs⟩

private def cae_realPos_of_equivMod {x y : CauchyReal}
    (hxy : RealEquivMod x y) (hx : RealPos x) : RealPos y :=
  let k := 2 * hx.idx + 1
  let ⟨N, hN⟩ := hxy k
  ⟨k, natMax hx.start N, fun n hn => by
    have h1 := hx.bound n (Nat.le_trans (le_natMax_left _ _) hn)
    have h2 := hN n (Nat.le_trans (le_natMax_right _ _) hn)
    have hhi : x.seq n - y.seq n ≤ invSucc k :=
      ((absF_le_iff _ _).mp (by rwa [cae_absF_eq_ratAbs])).2
    have hsum : invSucc k + invSucc k = invSucc hx.idx := invSucc_add_invSucc_eq hx.idx
    have hge : x.seq n - invSucc k ≤ y.seq n := by
      have := ord_add_le_add_right hhi (y.seq n - invSucc k)
      have hl : (x.seq n - y.seq n) + (y.seq n - invSucc k) = x.seq n - invSucc k := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y.seq n), neg_add_cancel,
            zero_add, ← sub_eq_add_neg]
      have hr : invSucc k + (y.seq n - invSucc k) = y.seq n := by
        rw [sub_eq_add_neg, add_comm (y.seq n), ← add_assoc, add_neg_cancel, zero_add]
      rwa [hl, hr] at this
    have hlb : invSucc k ≤ x.seq n - invSucc k := by
      have := ord_sub_le_sub_of_le h1 (le_refl (invSucc k))
      rw [← hsum, ord_add_sub_cancel_right] at this
      exact this
    exact ord_le_trans hlb hge⟩

private def realExp_congr_mod {x y : CauchyReal} (hxy : RealEquivMod x y) :
    RealEquivMod (realExp x) (realExp y) :=
  fun k =>
    let Bx := realBound x
    let By := realBound y
    let B := natMax Bx By
    let L := expLipNat B
    let Lx := expLipNat Bx
    let Ly := expLipNat By
    let m3 := 16 * k + 15
    let j_big := L * (m3 + 1) - 1
    let ⟨Nxy, hNxy⟩ := hxy j_big
    ⟨natMax m3 (natMax Nxy (natMax (x.mod j_big) (y.mod j_big))), fun n hn => by
      let ix := cae_monoIdx x Lx (2 * n + 1)
      let iy := cae_monoIdx y Ly (2 * n + 1)
      let dx := cae_deg Bx n
      let dy := cae_deg By n
      let D := natMax dx dy
      have hn_m3 : m3 ≤ n := Nat.le_trans (le_natMax_left _ _) hn
      have hn_rest := Nat.le_trans (le_natMax_right _ _) hn
      have hn_Nxy : Nxy ≤ n := Nat.le_trans (le_natMax_left _ _) hn_rest
      have hn_xmod : x.mod j_big ≤ n :=
        Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hn_rest)
      have hn_ymod : y.mod j_big ≤ n :=
        Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hn_rest)
      have hkn_m3 : m3 ≤ 2 * n + 1 := cae_le_two_mul_succ hn_m3
      have hkn_4 : 4 * k + 3 ≤ 2 * n + 1 := Nat.le_trans
        (Nat.add_le_add (Nat.mul_le_mul_right k (by decide : 4 ≤ 16)) (by decide : 3 ≤ 15)) hkn_m3
      have hbx_own : absF (x.seq ix) ≤ fieldNatCast Bx :=
        cae_realBound_absF x ix (cae_monoIdx_ge_mod0 x Lx _)
      have hby_own : absF (y.seq iy) ≤ fieldNatCast By :=
        cae_realBound_absF y iy (cae_monoIdx_ge_mod0 y Ly _)
      have hbx : absF (x.seq ix) ≤ fieldNatCast B :=
        ord_le_trans hbx_own (fieldNatCast_le_of_le (le_natMax_left Bx By))
      have hby : absF (y.seq iy) ≤ fieldNatCast B :=
        ord_le_trans hby_own (fieldNatCast_le_of_le (le_natMax_right Bx By))
      have hdx_ge : expModulus Bx (4 * k + 3) ≤ dx :=
        Nat.le_trans (cae_expModulus_mono (Nat.le_refl Bx) hkn_4) cae_deg_ge_expMod
      have hdy_ge : expModulus By (4 * k + 3) ≤ dy :=
        Nat.le_trans (cae_expModulus_mono (Nat.le_refl By) hkn_4) cae_deg_ge_expMod
      have h1 : absF (expTaylor (x.seq ix) dx - expTaylor (x.seq ix) D) ≤ invSucc (4 * k + 3) := by
        rw [← cae_one_div_eq_invSucc]
        exact expTaylor_cauchy_bound hbx_own hdx_ge (Nat.le_trans hdx_ge (le_natMax_left dx dy))
      have h3 : absF (expTaylor (y.seq iy) D - expTaylor (y.seq iy) dy) ≤ invSucc (4 * k + 3) := by
        rw [← cae_one_div_eq_invSucc]
        exact expTaylor_cauchy_bound hby_own (Nat.le_trans hdy_ge (le_natMax_right dx dy)) hdy_ge
      have hix_ge_n : n ≤ ix :=
        Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n)) (cae_monoIdx_ge_self x Lx (2 * n + 1))
      have hiy_ge_n : n ≤ iy :=
        Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n)) (cae_monoIdx_ge_self y Ly (2 * n + 1))
      let K := natMax ix iy
      have hdxK : absF (x.seq ix - x.seq K) ≤ invSucc j_big := by
        rw [cae_absF_eq_ratAbs]
        exact x.cauchy j_big ix K (Nat.le_trans hn_xmod hix_ge_n)
          (Nat.le_trans hn_xmod (Nat.le_trans hix_ge_n (le_natMax_left ix iy)))
      have hxyK : absF (x.seq K - y.seq K) ≤ invSucc j_big := by
        rw [cae_absF_eq_ratAbs]
        exact hNxy K (Nat.le_trans hn_Nxy (Nat.le_trans hix_ge_n (le_natMax_left ix iy)))
      have hdyK : absF (y.seq K - y.seq iy) ≤ invSucc j_big := by
        rw [cae_absF_eq_ratAbs]
        exact y.cauchy j_big K iy
          (Nat.le_trans hn_ymod (Nat.le_trans hiy_ge_n (le_natMax_right ix iy)))
          (Nat.le_trans hn_ymod hiy_ge_n)
      have hdiff : absF (x.seq ix - y.seq iy) ≤ invSucc (L * (4 * k + 4) - 1) := by
        have ht1 := cae_absF_sub_le (x.seq ix) (x.seq K) (y.seq iy)
        have ht2 := cae_absF_sub_le (x.seq K) (y.seq K) (y.seq iy)
        have hsum := ord_add_le_add hdxK (ord_add_le_add hxyK hdyK)
        have h3le4 : invSucc j_big + (invSucc j_big + invSucc j_big) ≤ invSucc (L * (4 * k + 4) - 1) := by
          have hm_pos : 0 < L * (4 * k + 4) := Nat.mul_pos (expLipNat_pos B) (Nat.succ_pos _)
          have hjb_eq : j_big = 4 * (L * (4 * k + 4)) - 1 := by
            show L * (16 * k + 15 + 1) - 1 = 4 * (L * (4 * k + 4)) - 1
            congr 1
            rw [← cae_nat_mul_assoc, Nat.mul_comm 4 L, cae_nat_mul_assoc]
            congr 1
            rw [Nat.mul_add, ← cae_nat_mul_assoc]
          rw [hjb_eq]
          exact cae_invSucc_3_le_4 (L * (4 * k + 4)) hm_pos
        exact ord_le_trans ht1 (ord_le_trans (ord_add_le_add_left ht2 _) (ord_le_trans hsum h3le4))
      have h2 : absF (expTaylor (x.seq ix) D - expTaylor (y.seq iy) D) ≤ invSucc (2 * k + 1) := by
        have hD_pos : 1 ≤ D := Nat.le_trans (by
          show 1 ≤ cae_deg Bx n
          unfold cae_deg
          exact Nat.succ_le_succ (Nat.zero_le _)) (le_natMax_left dx dy)
        have hDeq : D = (D - 1) + 1 := (nat_sub_add_cancel hD_pos).symm
        have hlip : absF (expTaylor (x.seq ix) D - expTaylor (y.seq iy) D) ≤
            fieldNatCast L * absF (x.seq ix - y.seq iy) := by
          rw [hDeq]; exact cae_ratExpLim_lipschitz hbx hby (D - 1)
        have hmul := ord_mul_le_mul_of_nonneg_left hdiff (fieldNatCast_nonneg (F := FieldLeanRat) L)
        rw [cae_expLip_cancel B (4 * k + 3), cae_one_div_eq_invSucc] at hmul
        exact ord_le_trans hlip (ord_le_trans hmul (invSucc_le_invSucc (
          Nat.add_le_add (Nat.mul_le_mul_right k (by decide : 2 ≤ 4)) (by decide : 1 ≤ 3))))
      rw [← cae_absF_eq_ratAbs]
      have h12 : absF (expTaylor (x.seq ix) dx - expTaylor (y.seq iy) D) ≤
          invSucc (4 * k + 3) + invSucc (2 * k + 1) :=
        ord_le_trans (cae_absF_sub_le _ (expTaylor (x.seq ix) D) _) (ord_add_le_add h1 h2)
      have h123 : absF (expTaylor (x.seq ix) dx - expTaylor (y.seq iy) dy) ≤
          (invSucc (4 * k + 3) + invSucc (2 * k + 1)) + invSucc (4 * k + 3) :=
        ord_le_trans (cae_absF_sub_le _ (expTaylor (y.seq iy) D) _) (ord_add_le_add h12 h3)
      have h13_eq : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by
        rw [Nat.mul_add, Nat.mul_one, ← cae_nat_mul_assoc]
      have h13_sum : invSucc (4 * k + 3) + invSucc (4 * k + 3) = invSucc (2 * k + 1) := by
        have h := invSucc_add_invSucc_eq (2 * k + 1); rwa [h13_eq] at h
      have hrearr : (invSucc (4 * k + 3) + invSucc (2 * k + 1)) + invSucc (4 * k + 3) =
          invSucc k := by
        rw [add_assoc (invSucc (4 * k + 3)), add_comm (invSucc (2 * k + 1)), ← add_assoc,
            h13_sum, invSucc_add_invSucc_eq k]
      rw [hrearr] at h123
      exact h123⟩

/-- **Setoid Congruence of `realExp`**: `x ≈ᵣ y → realExp x ≈ᵣ realExp y`. -/
theorem realExp_congr {x y : CauchyReal} (hxy : x ≈ᵣ y) : realExp x ≈ᵣ realExp y := by
  intro k
  let Bx := realBound x
  let By := realBound y
  let B := natMax Bx By
  let L := expLipNat B
  let Lx := expLipNat Bx
  let Ly := expLipNat By
  let m3 := 16 * k + 15
  let j_big := L * (m3 + 1) - 1
  rcases hxy j_big with ⟨Nxy, hNxy⟩
  refine ⟨natMax m3 (natMax Nxy (natMax (x.mod j_big) (y.mod j_big))), fun n hn => ?_⟩
  let ix := cae_monoIdx x Lx (2 * n + 1)
  let iy := cae_monoIdx y Ly (2 * n + 1)
  let dx := cae_deg Bx n
  let dy := cae_deg By n
  let D := natMax dx dy
  have hn_m3 : m3 ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hn_rest := Nat.le_trans (le_natMax_right _ _) hn
  have hn_Nxy : Nxy ≤ n := Nat.le_trans (le_natMax_left _ _) hn_rest
  have hn_xmod : x.mod j_big ≤ n :=
    Nat.le_trans (le_natMax_left _ _) (Nat.le_trans (le_natMax_right _ _) hn_rest)
  have hn_ymod : y.mod j_big ≤ n :=
    Nat.le_trans (le_natMax_right _ _) (Nat.le_trans (le_natMax_right _ _) hn_rest)
  have hkn_m3 : m3 ≤ 2 * n + 1 := cae_le_two_mul_succ hn_m3
  have hkn_4 : 4 * k + 3 ≤ 2 * n + 1 := Nat.le_trans
    (Nat.add_le_add (Nat.mul_le_mul_right k (by decide : 4 ≤ 16)) (by decide : 3 ≤ 15)) hkn_m3
  have hbx_own : absF (x.seq ix) ≤ fieldNatCast Bx := cae_realBound_absF x ix (cae_monoIdx_ge_mod0 x Lx _)
  have hby_own : absF (y.seq iy) ≤ fieldNatCast By := cae_realBound_absF y iy (cae_monoIdx_ge_mod0 y Ly _)
  have hbx : absF (x.seq ix) ≤ fieldNatCast B := ord_le_trans hbx_own (fieldNatCast_le_of_le (le_natMax_left Bx By))
  have hby : absF (y.seq iy) ≤ fieldNatCast B := ord_le_trans hby_own (fieldNatCast_le_of_le (le_natMax_right Bx By))
  have hdx_ge : expModulus Bx (4 * k + 3) ≤ dx := Nat.le_trans (cae_expModulus_mono (Nat.le_refl Bx) hkn_4) cae_deg_ge_expMod
  have hdy_ge : expModulus By (4 * k + 3) ≤ dy := Nat.le_trans (cae_expModulus_mono (Nat.le_refl By) hkn_4) cae_deg_ge_expMod
  have h1 : absF (expTaylor (x.seq ix) dx - expTaylor (x.seq ix) D) ≤ invSucc (4 * k + 3) := by
    rw [← cae_one_div_eq_invSucc]; exact expTaylor_cauchy_bound hbx_own hdx_ge (Nat.le_trans hdx_ge (le_natMax_left dx dy))
  have h3 : absF (expTaylor (y.seq iy) D - expTaylor (y.seq iy) dy) ≤ invSucc (4 * k + 3) := by
    rw [← cae_one_div_eq_invSucc]; exact expTaylor_cauchy_bound hby_own (Nat.le_trans hdy_ge (le_natMax_right dx dy)) hdy_ge
  have hix_ge_n : n ≤ ix := Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n)) (cae_monoIdx_ge_self x Lx (2 * n + 1))
  have hiy_ge_n : n ≤ iy := Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n)) (cae_monoIdx_ge_self y Ly (2 * n + 1))
  let K := natMax ix iy
  have hdxK : absF (x.seq ix - x.seq K) ≤ invSucc j_big := by
    rw [cae_absF_eq_ratAbs]
    exact x.cauchy j_big ix K (Nat.le_trans hn_xmod hix_ge_n) (Nat.le_trans hn_xmod (Nat.le_trans hix_ge_n (le_natMax_left ix iy)))
  have hxyK : absF (x.seq K - y.seq K) ≤ invSucc j_big := by
    rw [cae_absF_eq_ratAbs]
    exact hNxy K (Nat.le_trans hn_Nxy (Nat.le_trans hix_ge_n (le_natMax_left ix iy)))
  have hdyK : absF (y.seq K - y.seq iy) ≤ invSucc j_big := by
    rw [cae_absF_eq_ratAbs]
    exact y.cauchy j_big K iy (Nat.le_trans hn_ymod (Nat.le_trans hiy_ge_n (le_natMax_right ix iy))) (Nat.le_trans hn_ymod hiy_ge_n)
  have hdiff : absF (x.seq ix - y.seq iy) ≤ invSucc (L * (4 * k + 4) - 1) := by
    have ht1 := cae_absF_sub_le (x.seq ix) (x.seq K) (y.seq iy)
    have ht2 := cae_absF_sub_le (x.seq K) (y.seq K) (y.seq iy)
    have hsum := ord_add_le_add hdxK (ord_add_le_add hxyK hdyK)
    have h3le4 : invSucc j_big + (invSucc j_big + invSucc j_big) ≤ invSucc (L * (4 * k + 4) - 1) := by
      have hm_pos : 0 < L * (4 * k + 4) := Nat.mul_pos (expLipNat_pos B) (Nat.succ_pos _)
      have hjb_eq : j_big = 4 * (L * (4 * k + 4)) - 1 := by
        show L * (16 * k + 15 + 1) - 1 = 4 * (L * (4 * k + 4)) - 1
        congr 1
        rw [← cae_nat_mul_assoc, Nat.mul_comm 4 L, cae_nat_mul_assoc]
        congr 1
        rw [Nat.mul_add, ← cae_nat_mul_assoc]
      rw [hjb_eq]
      exact cae_invSucc_3_le_4 (L * (4 * k + 4)) hm_pos
    exact ord_le_trans ht1 (ord_le_trans (ord_add_le_add_left ht2 _) (ord_le_trans hsum h3le4))
  have h2 : absF (expTaylor (x.seq ix) D - expTaylor (y.seq iy) D) ≤ invSucc (2 * k + 1) := by
    have hD_pos : 1 ≤ D := Nat.le_trans (by
      show 1 ≤ cae_deg Bx n
      unfold cae_deg
      exact Nat.succ_le_succ (Nat.zero_le _)) (le_natMax_left dx dy)
    have hDeq : D = (D - 1) + 1 := (nat_sub_add_cancel hD_pos).symm
    have hlip : absF (expTaylor (x.seq ix) D - expTaylor (y.seq iy) D) ≤
        fieldNatCast L * absF (x.seq ix - y.seq iy) := by
      rw [hDeq]; exact cae_ratExpLim_lipschitz hbx hby (D - 1)
    have hmul := ord_mul_le_mul_of_nonneg_left hdiff (fieldNatCast_nonneg (F := FieldLeanRat) L)
    rw [cae_expLip_cancel B (4 * k + 3), cae_one_div_eq_invSucc] at hmul
    exact ord_le_trans hlip (ord_le_trans hmul (invSucc_le_invSucc (
      Nat.add_le_add (Nat.mul_le_mul_right k (by decide : 2 ≤ 4)) (by decide : 1 ≤ 3))))
  rw [← cae_absF_eq_ratAbs]
  have h12 : absF (expTaylor (x.seq ix) dx - expTaylor (y.seq iy) D) ≤
      invSucc (4 * k + 3) + invSucc (2 * k + 1) :=
    ord_le_trans (cae_absF_sub_le _ (expTaylor (x.seq ix) D) _) (ord_add_le_add h1 h2)
  have h123 : absF (expTaylor (x.seq ix) dx - expTaylor (y.seq iy) dy) ≤
      (invSucc (4 * k + 3) + invSucc (2 * k + 1)) + invSucc (4 * k + 3) :=
    ord_le_trans (cae_absF_sub_le _ (expTaylor (y.seq iy) D) _) (ord_add_le_add h12 h3)
  have h13_eq : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by
    rw [Nat.mul_add, Nat.mul_one, ← cae_nat_mul_assoc]
  have h13_sum : invSucc (4 * k + 3) + invSucc (4 * k + 3) = invSucc (2 * k + 1) := by
    have h := invSucc_add_invSucc_eq (2 * k + 1); rwa [h13_eq] at h
  have hrearr : (invSucc (4 * k + 3) + invSucc (2 * k + 1)) + invSucc (4 * k + 3) =
      invSucc k := by
    rw [add_assoc (invSucc (4 * k + 3)), add_comm (invSucc (2 * k + 1)), ← add_assoc,
        h13_sum, invSucc_add_invSucc_eq k]
  rw [hrearr] at h123
  exact h123

/-- **`realExp realZero ≈ᵣ realOne`**. -/
theorem realExp_zero : realExp realZero ≈ᵣ realOne := by
  intro k
  refine ⟨0, fun n _ => ?_⟩
  change ratAbs (expTaylor (0 : FieldLeanRat) (cae_deg (realBound realZero) n) - 1) ≤ invSucc k
  rw [expTaylor_zero, sub_self, ratAbs_zero]
  exact invSucc_nonneg k

/-- **Hyperbolic Cosine** `cosh(x) = (exp(x) + exp(-x)) / 2` over `CauchyReal`. -/
def realCosh (x : CauchyReal) : CauchyReal :=
  realMul (realOfRat (inv (ratNatCast 2))) (realAdd (realExp x) (realExp (realNeg x)))

/-- **Hyperbolic Sine** `sinh(x) = (exp(x) - exp(-x)) / 2` over `CauchyReal`. -/
def realSinh (x : CauchyReal) : CauchyReal :=
  realMul (realOfRat (inv (ratNatCast 2))) (realSub (realExp x) (realExp (realNeg x)))

private def cae_realAdd_pos {x y : CauchyReal} (hx : RealPos x) (hy : RealPos y) :
    RealPos (realAdd x y) :=
  ⟨hx.idx, natMax hx.start hy.start, fun n hn => by
    show invSucc hx.idx ≤ x.seq n + y.seq n
    have h1 := hx.bound n (Nat.le_trans (le_natMax_left _ _) hn)
    have h2 := ord_le_trans (invSucc_nonneg hy.idx) (hy.bound n (Nat.le_trans (le_natMax_right _ _) hn))
    have := ord_add_le_add h1 h2
    rwa [add_zero] at this⟩

/-- **Strict Positivity of `realCosh`**: `RealPos (realCosh x)` for every `x : CauchyReal`. -/
def realCosh_pos (x : CauchyReal) : RealPos (realCosh x) :=
  let h : CauchyReal := realOfRat (inv (ratNatCast 2))
  let hh : RealPos h := realPos_of_rat_pos (inv_pos (ratNatCast_pos 1))
  realMul_pos hh (cae_realAdd_pos (realExp_pos x) (realExp_pos (realNeg x)))

/-- **Unconditional Hyperbolic Tangent** `tanh(x) = sinh(x) / cosh(x)` over `CauchyReal`. -/
def realTanh (x : CauchyReal) : CauchyReal :=
  realMul (realSinh x) (realInvPos (realCosh x) (realCosh_pos x))

/-- **`realTanh realZero ≈ᵣ realZero`**. -/
theorem realTanh_zero : realTanh realZero ≈ᵣ realZero := by
  unfold realTanh realSinh
  have hneg : realNeg realZero ≈ᵣ realZero := fun k => ⟨0, fun _ _ => by
    change ratAbs (-(0 : FieldLeanRat) - 0) ≤ invSucc k
    rw [neg_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hsub : realSub (realExp realZero) (realExp (realNeg realZero)) ≈ᵣ realZero :=
    realEquiv_trans (realSub_congr (realEquiv_refl _) (realExp_congr hneg))
      (realAdd_neg_cancel _)
  have hmul : realMul (realOfRat (inv (ratNatCast 2)))
      (realSub (realExp realZero) (realExp (realNeg realZero))) ≈ᵣ realZero :=
    realEquiv_trans (realMul_congr (realEquiv_refl _) hsub) (fun k => ⟨0, fun _ _ => by
      change ratAbs ((inv (ratNatCast 2)) * 0 - 0) ≤ invSucc k
      rw [mul_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  exact realEquiv_trans (realMul_congr hmul (realEquiv_refl _)) (fun k => ⟨0, fun _ _ => by
    change ratAbs (0 * _ - 0) ≤ invSucc k
    rw [zero_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)

/-- Genuine continuum Drift-Diffusion / Shockley diode law structure over `CauchyReal`. -/
structure RealDriftDiffusionDiode (I : CauchyReal → CauchyReal) : Type where
  zero_current : I realZero ≈ᵣ realZero
  strict_mono : ∀ {v₁ v₂ : CauchyReal}, v₁ <ᵣ v₂ → I v₁ <ᵣ I v₂
  nonneg_power : ∀ v : CauchyReal, realZero ≤ᵣ realMul v (I v)

/-- Genuine continuum Shockley diode equation: `I(v) = Is * (exp(v * vt_inv) - 1)`. -/
def realShockleyCurrent (Is vt_inv : CauchyReal) (v : CauchyReal) : CauchyReal :=
  realMul Is (realSub (realExp (realMul v vt_inv)) realOne)

/-- Helper: `invSucc (m * (k + 1) - 1) * fieldNatCast m = invSucc k` for `m > 0`. -/
private theorem cae_invSucc_mul_eq (m k : Nat) (hm : 0 < m) :
    fieldNatCast (F := FieldLeanRat) m * invSucc (m * (k + 1) - 1) = invSucc k := by
  have hm_ne : fieldNatCast (F := FieldLeanRat) m ≠ 0 := by
    rw [show m = (m - 1) + 1 from (nat_sub_add_cancel hm).symm]
    exact ne_of_gt (fieldNatCast_pos_succ (m - 1))
  have hk_ne : fieldNatCast (F := FieldLeanRat) (k + 1) ≠ 0 :=
    ne_of_gt (fieldNatCast_pos_succ k)
  have hcast_eq : fieldNatCast (F := FieldLeanRat) ((m * (k + 1) - 1) + 1) =
      fieldNatCast m * fieldNatCast (k + 1) := by
    rw [nat_sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos k))]
    exact cae_fieldNatCast_mul m (k + 1)
  rw [invSucc_eq_inv, invSucc_eq_inv, ← cae_fieldNatCast_eq_ratNatCast,
      ← cae_fieldNatCast_eq_ratNatCast, hcast_eq, cae_inv_mul hm_ne hk_ne,
      ← mul_assoc, mul_inv_cancel hm_ne, one_mul]
where
  cae_fieldNatCast_mul : ∀ (a b : Nat),
      fieldNatCast (F := FieldLeanRat) (a * b) = fieldNatCast a * fieldNatCast b
    | a, 0 => by rw [Nat.mul_zero]; change (0 : FieldLeanRat) = fieldNatCast a * 0; rw [mul_zero]
    | a, b + 1 => by
      rw [Nat.mul_succ]
      have hadd : ∀ x y : Nat, fieldNatCast (F := FieldLeanRat) (x + y) =
          fieldNatCast x + fieldNatCast y := by
        intro x y; induction y with
        | zero => change fieldNatCast x = fieldNatCast x + 0; rw [add_zero]
        | succ y' ih =>
          change fieldNatCast (x + y') + 1 = fieldNatCast x + (fieldNatCast y' + 1)
          rw [ih, add_assoc]
      rw [hadd, cae_fieldNatCast_mul a b]
      change fieldNatCast a * fieldNatCast b + fieldNatCast a =
        fieldNatCast a * (fieldNatCast b + 1)
      rw [mul_add, mul_one]

/-- Helper: `invSucc (8*k + 7) + ...` (6 copies) ≤ `invSucc k`. -/
private theorem cae_invSucc_6_le_8 (k : Nat) :
    let e := invSucc (8 * (k + 1) - 1)
    ((e + e) + (e + e)) + (e + e) ≤ invSucc k := by
  intro e
  have hm : 0 < 4 * (k + 1) := Nat.mul_pos (by decide : 0 < 4) (Nat.succ_pos k)
  have hm2 : 0 < 2 * (k + 1) := Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos k)
  have h8_4 : e + e = invSucc (4 * (k + 1) - 1) := by
    have h := cae_invSucc_double_eq (4 * (k + 1)) hm
    have heq : 2 * (4 * (k + 1)) = 8 * (k + 1) := by rw [← cae_nat_mul_assoc]
    rwa [heq] at h
  have h4_2 : invSucc (4 * (k + 1) - 1) + invSucc (4 * (k + 1) - 1) = invSucc (2 * (k + 1) - 1) := by
    have h := cae_invSucc_double_eq (2 * (k + 1)) hm2
    have heq : 2 * (2 * (k + 1)) = 4 * (k + 1) := by rw [← cae_nat_mul_assoc]
    rwa [heq] at h
  have h2_1 : invSucc (2 * (k + 1) - 1) + invSucc (2 * (k + 1) - 1) = invSucc k :=
    cae_invSucc_double_eq (k + 1) (Nat.succ_pos k)
  have h2_le_4 : e + e ≤ invSucc (2 * (k + 1) - 1) := by
    rw [h8_4]
    have hnn := ord_add_le_add_left (invSucc_nonneg (4 * (k + 1) - 1))
      (invSucc (4 * (k + 1) - 1))
    rw [add_zero, h4_2] at hnn
    exact hnn
  have h4_eq : (e + e) + (e + e) = invSucc (2 * (k + 1) - 1) := by rw [h8_4, h4_2]
  rw [h4_eq]
  have hsum := ord_add_le_add (le_refl (invSucc (2 * (k + 1) - 1))) h2_le_4
  rwa [h2_1] at hsum

/-- Computable `Type`-valued Continuum Exponential Addition Law certificate. -/
private def realExp_add_mod (x y : CauchyReal) :
    RealEquivMod (realExp (realAdd x y)) (realMul (realExp x) (realExp y)) :=
  fun k =>
    let Bx := realBound x
    let By := realBound y
    let Bxy := realBound (realAdd x y)
    let B := natMax Bxy (natMax Bx By)
    let Lx := expLipNat Bx
    let Ly := expLipNat By
    let Lxy := expLipNat Bxy
    let L := expLipNat B
    let m := 8 * (k + 1) - 1
    let m_fac := L * (m + 1) - 1
    let M := L * L * (m + 1) - 1
    have hm_le_mfac : m ≤ m_fac := by
      have hL1 : 1 ≤ L := expLipNat_pos B
      have h1 : m + 1 ≤ L * (m + 1) := Nat.le_mul_of_pos_left (m + 1) hL1
      exact Nat.sub_le_sub_right h1 1
    ⟨natMax m_fac (natMax (natMax (x.mod M) (y.mod M)) (natMax (x.mod 0) (y.mod 0))), fun n hn => by
      let ix := cae_monoIdx x Lx (2 * n + 1)
      let iy := cae_monoIdx y Ly (2 * n + 1)
      let ixy := cae_monoIdx (realAdd x y) Lxy (2 * n + 1)
      let dx := cae_deg Bx n
      let dy := cae_deg By n
      let dxy := cae_deg Bxy n
      let D := natMax dxy (natMax dx dy)
      have hn_mfac : m_fac ≤ n := Nat.le_trans (le_natMax_left _ _) hn
      have hn_rest := Nat.le_trans (le_natMax_right _ _) hn
      have hn_M := Nat.le_trans (le_natMax_left _ _) hn_rest
      have hn_0 := Nat.le_trans (le_natMax_right _ _) hn_rest
      have hn_xmod : x.mod M ≤ n := Nat.le_trans (le_natMax_left _ _) hn_M
      have hn_ymod : y.mod M ≤ n := Nat.le_trans (le_natMax_right _ _) hn_M
      have hn_x0 : x.mod 0 ≤ n := Nat.le_trans (le_natMax_left _ _) hn_0
      have hn_y0 : y.mod 0 ≤ n := Nat.le_trans (le_natMax_right _ _) hn_0
      have hkn_mfac : m_fac ≤ 2 * n + 1 := cae_le_two_mul_succ hn_mfac
      have hkn_m : m ≤ 2 * n + 1 := Nat.le_trans hm_le_mfac hkn_mfac
      have hix_ge : n ≤ ix := Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n)) (cae_monoIdx_ge_self x Lx _)
      have hiy_ge : n ≤ iy := Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n)) (cae_monoIdx_ge_self y Ly _)
      have hixy_ge : n ≤ ixy := Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n)) (cae_monoIdx_ge_self (realAdd x y) Lxy _)
      have hbx_own : absF (x.seq ix) ≤ fieldNatCast Bx := cae_realBound_absF x ix (cae_monoIdx_ge_mod0 x Lx _)
      have hby_own : absF (y.seq iy) ≤ fieldNatCast By := cae_realBound_absF y iy (cae_monoIdx_ge_mod0 y Ly _)
      have hbxy_own : absF (x.seq ixy + y.seq ixy) ≤ fieldNatCast Bxy :=
        cae_realBound_absF (realAdd x y) ixy (cae_monoIdx_ge_mod0 (realAdd x y) Lxy _)
      have hBx_B : Bx ≤ B := Nat.le_trans (le_natMax_left Bx By) (le_natMax_right Bxy _)
      have hBy_B : By ≤ B := Nat.le_trans (le_natMax_right Bx By) (le_natMax_right Bxy _)
      have hbx : absF (x.seq ix) ≤ fieldNatCast B := ord_le_trans hbx_own (fieldNatCast_le_of_le hBx_B)
      have hby : absF (y.seq iy) ≤ fieldNatCast B := ord_le_trans hby_own (fieldNatCast_le_of_le hBy_B)
      have hbx_xy : absF (x.seq ixy) ≤ fieldNatCast B :=
        ord_le_trans (cae_realBound_absF x ixy (Nat.le_trans hn_x0 hixy_ge))
          (fieldNatCast_le_of_le hBx_B)
      have hby_xy : absF (y.seq ixy) ≤ fieldNatCast B :=
        ord_le_trans (cae_realBound_absF y ixy (Nat.le_trans hn_y0 hixy_ge))
          (fieldNatCast_le_of_le hBy_B)
      have hD_pos : 1 ≤ D := Nat.le_trans (by
        show 1 ≤ cae_deg Bxy n; unfold cae_deg; exact Nat.succ_le_succ (Nat.zero_le _)) (le_natMax_left dxy _)
      have hDeq : D = (D - 1) + 1 := (nat_sub_add_cancel hD_pos).symm
      have hdxy_ge : expModulus Bxy m ≤ dxy :=
        Nat.le_trans (cae_expModulus_mono (Nat.le_refl Bxy) hkn_m) cae_deg_ge_expMod
      have hdx_ge : expModulus Bx m_fac ≤ dx :=
        Nat.le_trans (cae_expModulus_mono (Nat.le_refl Bx) hkn_mfac) cae_deg_ge_expMod
      have hdy_ge : expModulus By m_fac ≤ dy :=
        Nat.le_trans (cae_expModulus_mono (Nat.le_refl By) hkn_mfac) cae_deg_ge_expMod
      have hD_ge_double : expModulus (B + B) m ≤ D := by
        have h1 : expModulus (Bxy + Bxy) m ≤ dxy :=
          Nat.le_trans (cae_expModulus_mono (Nat.le_refl _) hkn_m) (cae_deg_ge_doubleMod Bxy n)
        have h2 : expModulus (Bx + Bx) m ≤ dx :=
          Nat.le_trans (cae_expModulus_mono (Nat.le_refl _) hkn_m) (cae_deg_ge_doubleMod Bx n)
        have h3 : expModulus (By + By) m ≤ dy :=
          Nat.le_trans (cae_expModulus_mono (Nat.le_refl _) hkn_m) (cae_deg_ge_doubleMod By n)
        cases cae_natMax_choice Bxy (natMax Bx By) with
        | inl hBxy =>
          have hBeq : B = Bxy := hBxy
          rw [hBeq]; exact Nat.le_trans h1 (le_natMax_left _ _)
        | inr hrest =>
          cases cae_natMax_choice Bx By with
          | inl hBx =>
            have hBeq : B = Bx := Eq.trans hrest hBx
            rw [hBeq]; exact Nat.le_trans h2 (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _))
          | inr hBy =>
            have hBeq : B = By := Eq.trans hrest hBy
            rw [hBeq]; exact Nat.le_trans h3 (Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _))
      have hs1 : absF (expTaylor (x.seq ixy + y.seq ixy) dxy - expTaylor (x.seq ixy + y.seq ixy) D) ≤ invSucc m := by
        rw [← cae_one_div_eq_invSucc]
        exact expTaylor_cauchy_bound hbxy_own hdxy_ge (Nat.le_trans hdxy_ge (le_natMax_left _ _))
      have hs2 : absF (expTaylor (x.seq ixy + y.seq ixy) D - expTaylor (x.seq ixy) D * expTaylor (y.seq ixy) D) ≤ invSucc m := by
        rw [← cae_one_div_eq_invSucc]
        exact expTaylor_add_cauchy_bound hbx_xy hby_xy hD_ge_double
      have hL_cancel : fieldNatCast (F := FieldLeanRat) L * invSucc m_fac = invSucc m :=
        cae_invSucc_mul_eq L m (expLipNat_pos B)
      have hLL_cancel : fieldNatCast (F := FieldLeanRat) L * (fieldNatCast L * invSucc M) = invSucc m := by
        have hLpos : 0 < L := expLipNat_pos B
        have hLLpos : 0 < L * L := Nat.mul_pos hLpos hLpos
        have h := cae_invSucc_mul_eq (L * L) m hLLpos
        rw [fieldNatCast_mul, mul_assoc] at h
        exact h
      have hmul_le_mul : ∀ {a b c d : FieldLeanRat},
          a ≤ c → b ≤ d → (0 : FieldLeanRat) ≤ b → (0 : FieldLeanRat) ≤ c → a * b ≤ c * d :=
        fun hac hbd hb hc =>
          ord_le_trans (ord_mul_le_mul_of_nonneg_right hac hb) (ord_mul_le_mul_of_nonneg_left hbd hc)
      have hs3 : absF (expTaylor (x.seq ixy) D * expTaylor (y.seq ixy) D -
          expTaylor (x.seq ix) D * expTaylor (y.seq iy) D) ≤ invSucc m + invSucc m := by
        have hdx_M : absF (x.seq ixy - x.seq ix) ≤ invSucc M := by
          rw [cae_absF_eq_ratAbs]
          exact x.cauchy M ixy ix (Nat.le_trans hn_xmod hixy_ge) (Nat.le_trans hn_xmod hix_ge)
        have hdy_M : absF (y.seq ixy - y.seq iy) ≤ invSucc M := by
          rw [cae_absF_eq_ratAbs]
          exact y.cauchy M ixy iy (Nat.le_trans hn_ymod hixy_ge) (Nat.le_trans hn_ymod hiy_ge)
        have hlx : absF (expTaylor (x.seq ixy) D - expTaylor (x.seq ix) D) ≤ fieldNatCast L * invSucc M := by
          have hlip : absF (expTaylor (x.seq ixy) D - expTaylor (x.seq ix) D) ≤
              fieldNatCast L * absF (x.seq ixy - x.seq ix) := by
            rw [hDeq]; exact cae_ratExpLim_lipschitz hbx_xy hbx (D - 1)
          exact ord_le_trans hlip (ord_mul_le_mul_of_nonneg_left hdx_M (fieldNatCast_nonneg L))
        have hly : absF (expTaylor (y.seq ixy) D - expTaylor (y.seq iy) D) ≤ fieldNatCast L * invSucc M := by
          have hlip : absF (expTaylor (y.seq ixy) D - expTaylor (y.seq iy) D) ≤
              fieldNatCast L * absF (y.seq ixy - y.seq iy) := by
            rw [hDeq]; exact cae_ratExpLim_lipschitz hby_xy hby (D - 1)
          exact ord_le_trans hlip (ord_mul_le_mul_of_nonneg_left hdy_M (fieldNatCast_nonneg L))
        have hbyD : absF (expTaylor (y.seq ixy) D) ≤ fieldNatCast L := cae_expTaylor_abs_le_lip hby_xy
        have hbxD : absF (expTaylor (x.seq ix) D) ≤ fieldNatCast L := cae_expTaylor_abs_le_lip hbx
        have ha : absF ((expTaylor (x.seq ixy) D - expTaylor (x.seq ix) D) * expTaylor (y.seq ixy) D) ≤ invSucc m := by
          rw [absF_mul]
          calc absF (expTaylor (x.seq ixy) D - expTaylor (x.seq ix) D) * absF (expTaylor (y.seq ixy) D)
              ≤ (fieldNatCast L * invSucc M) * fieldNatCast L :=
                hmul_le_mul hlx hbyD (absF_nonneg _) (mul_nonneg (fieldNatCast_nonneg L) (invSucc_nonneg M))
            _ = fieldNatCast L * (fieldNatCast L * invSucc M) := mul_comm _ _
            _ = invSucc m := hLL_cancel
        have hb : absF (expTaylor (x.seq ix) D * (expTaylor (y.seq ixy) D - expTaylor (y.seq iy) D)) ≤ invSucc m := by
          rw [absF_mul]
          calc absF (expTaylor (x.seq ix) D) * absF (expTaylor (y.seq ixy) D - expTaylor (y.seq iy) D)
              ≤ fieldNatCast L * (fieldNatCast L * invSucc M) :=
                hmul_le_mul hbxD hly (absF_nonneg _) (fieldNatCast_nonneg L)
            _ = invSucc m := hLL_cancel
        have htri := cae_absF_sub_le (expTaylor (x.seq ixy) D * expTaylor (y.seq ixy) D)
          (expTaylor (x.seq ix) D * expTaylor (y.seq ixy) D)
          (expTaylor (x.seq ix) D * expTaylor (y.seq iy) D)
        rw [← sub_mul, ← mul_sub] at htri
        exact ord_le_trans htri (ord_add_le_add ha hb)
      have hs4 : absF (expTaylor (x.seq ix) D * expTaylor (y.seq iy) D -
          expTaylor (x.seq ix) dx * expTaylor (y.seq iy) dy) ≤ invSucc m + invSucc m := by
        have hbx_big : absF (expTaylor (x.seq ix) dx) ≤ fieldNatCast L := cae_expTaylor_abs_le_lip hbx
        have hby_big : absF (expTaylor (y.seq iy) D) ≤ fieldNatCast L := cae_expTaylor_abs_le_lip hby
        have hdx_err : absF (expTaylor (x.seq ix) D - expTaylor (x.seq ix) dx) ≤ invSucc m_fac := by
          rw [← cae_one_div_eq_invSucc]
          exact expTaylor_cauchy_bound hbx_own (Nat.le_trans hdx_ge (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _))) hdx_ge
        have hdy_err : absF (expTaylor (y.seq iy) D - expTaylor (y.seq iy) dy) ≤ invSucc m_fac := by
          rw [← cae_one_div_eq_invSucc]
          exact expTaylor_cauchy_bound hby_own (Nat.le_trans hdy_ge (Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _))) hdy_ge
        have ha : absF ((expTaylor (x.seq ix) D - expTaylor (x.seq ix) dx) * expTaylor (y.seq iy) D) ≤ invSucc m := by
          rw [absF_mul]
          calc absF (expTaylor (x.seq ix) D - expTaylor (x.seq ix) dx) * absF (expTaylor (y.seq iy) D)
              ≤ invSucc m_fac * fieldNatCast L :=
                hmul_le_mul hdx_err hby_big (absF_nonneg _) (invSucc_nonneg m_fac)
            _ = fieldNatCast L * invSucc m_fac := mul_comm _ _
            _ = invSucc m := hL_cancel
        have hb : absF (expTaylor (x.seq ix) dx * (expTaylor (y.seq iy) D - expTaylor (y.seq iy) dy)) ≤ invSucc m := by
          rw [absF_mul]
          calc absF (expTaylor (x.seq ix) dx) * absF (expTaylor (y.seq iy) D - expTaylor (y.seq iy) dy)
              ≤ fieldNatCast L * invSucc m_fac :=
                hmul_le_mul hbx_big hdy_err (absF_nonneg _) (fieldNatCast_nonneg L)
            _ = invSucc m := hL_cancel
        have htri := cae_absF_sub_le (expTaylor (x.seq ix) D * expTaylor (y.seq iy) D)
          (expTaylor (x.seq ix) dx * expTaylor (y.seq iy) D)
          (expTaylor (x.seq ix) dx * expTaylor (y.seq iy) dy)
        rw [← sub_mul, ← mul_sub] at htri
        exact ord_le_trans htri (ord_add_le_add ha hb)
      rw [← cae_absF_eq_ratAbs]
      have h12 := ord_le_trans (cae_absF_sub_le _ (expTaylor (x.seq ixy + y.seq ixy) D) _) (ord_add_le_add hs1 hs2)
      have h123 := ord_le_trans (cae_absF_sub_le _ (expTaylor (x.seq ixy) D * expTaylor (y.seq ixy) D) _) (ord_add_le_add h12 hs3)
      have h1234 := ord_le_trans (cae_absF_sub_le _ (expTaylor (x.seq ix) D * expTaylor (y.seq iy) D) _) (ord_add_le_add h123 hs4)
      exact ord_le_trans h1234 (cae_invSucc_6_le_8 k)⟩

/-- **Continuum Exponential Addition Law**: `exp(x + y) ≈ᵣ exp(x) * exp(y)`. -/
theorem realExp_add (x y : CauchyReal) :
    realExp (realAdd x y) ≈ᵣ realMul (realExp x) (realExp y) :=
  fun k => let ⟨N, hN⟩ := realExp_add_mod x y k; ⟨N, hN⟩

/-- Helper: `realOfRat q` preserves multiplication up to `≈ᵣ`. -/
private theorem cae_realOfRat_mul (p q : FieldLeanRat) :
    realMul (realOfRat p) (realOfRat q) ≈ᵣ realOfRat (p * q) :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs (p * q - p * q) ≤ invSucc k
    rw [sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

/-- Helper: `realExp (realNeg x) * realExp x ≈ᵣ realOne`. -/
theorem realExp_mul_neg (x : CauchyReal) :
    realMul (realExp x) (realExp (realNeg x)) ≈ᵣ realOne :=
  realEquiv_trans (realEquiv_symm (realExp_add x (realNeg x)))
    (realEquiv_trans (realExp_congr (realAdd_neg_cancel x)) realExp_zero)

/-- Helper: `realMul realZero x ≈ᵣ realZero` and `realMul x realZero ≈ᵣ realZero`. -/
private theorem cae_realZero_mul (x : CauchyReal) :
    realMul realZero x ≈ᵣ realZero :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs (0 * x.seq _ - 0) ≤ invSucc k
    rw [zero_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

private theorem cae_realMul_zero (x : CauchyReal) :
    realMul x realZero ≈ᵣ realZero :=
  realEquiv_trans (realMul_comm x realZero) (cae_realZero_mul x)

private theorem cae_realSub_self (x : CauchyReal) :
    realSub x x ≈ᵣ realZero :=
  realAdd_neg_cancel x

/-- **Continuum Hyperbolic Identity**: `cosh²(x) - sinh²(x) ≈ᵣ 1`. -/
theorem realCosh_sq_sub_sinh_sq (x : CauchyReal) :
    realSub (realMul (realCosh x) (realCosh x)) (realMul (realSinh x) (realSinh x)) ≈ᵣ realOne := by
  let h := realOfRat (inv (ratNatCast 2))
  let a := realExp x
  let b := realExp (realNeg x)
  have hh4 : realMul (realMul h h) (realOfRat (ratNatCast 4)) ≈ᵣ realOne := by
    refine realEquiv_trans (realMul_congr (cae_realOfRat_mul _ _) (realEquiv_refl _)) ?_
    refine realEquiv_trans (cae_realOfRat_mul _ _) ?_
    intro k; refine ⟨0, fun _ _ => ?_⟩
    change ratAbs ((inv (ratNatCast 2) * inv (ratNatCast 2)) * ratNatCast 4 - 1) ≤ invSucc k
    have h2ne : (ratNatCast 2 : FieldLeanRat) ≠ 0 := ne_of_gt (ratNatCast_pos 1)
    have h4eq : (ratNatCast 4 : FieldLeanRat) = ratNatCast 2 * ratNatCast 2 := by
      rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_succ, ratNatCast_succ, ratNatCast_zero]
      change (((0 + 1) + 1) + 1) + 1 = ((0 + 1) + 1) * ((0 + 1) + 1)
      rw [zero_add, mul_add, add_mul, mul_one, add_assoc]
    rw [h4eq, ← mul_assoc, mul_assoc (inv (ratNatCast 2)), inv_mul_cancel h2ne, mul_one,
        inv_mul_cancel h2ne, sub_self, ratAbs_zero]
    exact invSucc_nonneg k
  have hfactor : realSub (realMul (realCosh x) (realCosh x)) (realMul (realSinh x) (realSinh x)) ≈ᵣ
      realMul (realMul h h) (realSub (realMul (realAdd a b) (realAdd a b))
        (realMul (realSub a b) (realSub a b))) := by
    have h1 : realMul (realCosh x) (realCosh x) ≈ᵣ
        realMul (realMul h h) (realMul (realAdd a b) (realAdd a b)) :=
      realEquiv_trans (realMul_assoc h (realAdd a b) (realMul h (realAdd a b)))
        (realEquiv_trans (realMul_congr (realEquiv_refl _) (realEquiv_symm (realMul_assoc _ _ _)))
          (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_congr (realMul_comm _ _) (realEquiv_refl _)))
            (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_assoc _ _ _))
              (realEquiv_symm (realMul_assoc h h _)))))
    have h2 : realMul (realSinh x) (realSinh x) ≈ᵣ
        realMul (realMul h h) (realMul (realSub a b) (realSub a b)) :=
      realEquiv_trans (realMul_assoc h (realSub a b) (realMul h (realSub a b)))
        (realEquiv_trans (realMul_congr (realEquiv_refl _) (realEquiv_symm (realMul_assoc _ _ _)))
          (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_congr (realMul_comm _ _) (realEquiv_refl _)))
            (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_assoc _ _ _))
              (realEquiv_symm (realMul_assoc h h _)))))
    have hdist : ∀ u v w : CauchyReal,
        realMul u (realSub v w) ≈ᵣ realSub (realMul u v) (realMul u w) := by
      intro u v w
      unfold realSub
      exact realEquiv_trans (realLeft_distrib u v (realNeg w))
        (realAdd_congr (realEquiv_refl _) (fun k => ⟨0, fun n _ => by
          change ratAbs (u.seq n * -(w.seq n) - -(u.seq n * w.seq n)) ≤ invSucc k
          rw [mul_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩))
    exact realEquiv_trans (realSub_congr h1 h2) (realEquiv_symm (hdist _ _ _))
  have hdiff4 : realSub (realMul (realAdd a b) (realAdd a b))
      (realMul (realSub a b) (realSub a b)) ≈ᵣ
      realMul (realOfRat (ratNatCast 4)) (realMul a b) := by
    intro k
    refine ⟨0, fun n _ => ?_⟩
    let u := a.seq n
    let v := b.seq n
    change ratAbs ((u + v) * (u + v) - (u - v) * (u - v) - ratNatCast 4 * (u * v)) ≤ invSucc k
    have h4 : (ratNatCast 4 : FieldLeanRat) * (u * v) =
        ((u * v + u * v) + u * v) + u * v := by
      rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_succ, ratNatCast_succ, ratNatCast_zero,
          zero_add, add_mul, add_mul, add_mul, one_mul]
    have halg : (u + v) * (u + v) - (u - v) * (u - v) =
        ((u * v + u * v) + u * v) + u * v := by
      have hp : (u + v) * (u + v) = (u * u + v * v) + (u * v + u * v) := by
        rw [add_mul, mul_add, mul_add, mul_comm v u]
        calc (u * u + u * v) + (u * v + v * v)
            = u * u + (u * v + (u * v + v * v)) := add_assoc _ _ _
          _ = u * u + ((u * v + u * v) + v * v) := by rw [← add_assoc (u * v)]
          _ = u * u + (v * v + (u * v + u * v)) := by rw [add_comm (u * v + u * v) (v * v)]
          _ = (u * u + v * v) + (u * v + u * v) := (add_assoc _ _ _).symm
      have hm : (u - v) * (u - v) = (u * u + v * v) + -(u * v + u * v) := by
        rw [sub_eq_add_neg u v, add_mul, mul_add, mul_add, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg,
            mul_comm v u]
        calc (u * u + -(u * v)) + (-(u * v) + v * v)
            = u * u + (-(u * v) + (-(u * v) + v * v)) := add_assoc _ _ _
          _ = u * u + ((-(u * v) + -(u * v)) + v * v) := by rw [← add_assoc (-(u * v))]
          _ = u * u + (v * v + (-(u * v) + -(u * v))) := by rw [add_comm (-(u * v) + -(u * v)) (v * v)]
          _ = (u * u + v * v) + (-(u * v) + -(u * v)) := (add_assoc _ _ _).symm
          _ = (u * u + v * v) + -(u * v + u * v) := by rw [neg_add]
      rw [hp, hm, sub_eq_add_neg, neg_add, neg_neg]
      calc ((u * u + v * v) + (u * v + u * v)) + (-(u * u + v * v) + (u * v + u * v))
          = ((u * u + v * v) + -(u * u + v * v)) + ((u * v + u * v) + (u * v + u * v)) := by
              rw [add_assoc (u * u + v * v), add_comm (u * v + u * v) (-(u * u + v * v) + (u * v + u * v)),
                  add_assoc (-(u * u + v * v)), ← add_assoc (u * u + v * v)]
        _ = (u * v + u * v) + (u * v + u * v) := by rw [add_neg_cancel, zero_add]
        _ = ((u * v + u * v) + u * v) + u * v := (add_assoc _ _ _).symm
    rw [h4, halg, sub_self, ratAbs_zero]
    exact invSucc_nonneg k
  refine realEquiv_trans hfactor ?_
  refine realEquiv_trans (realMul_congr (realEquiv_refl _) hdiff4) ?_
  refine realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _)) ?_
  refine realEquiv_trans (realMul_congr hh4 (realExp_mul_neg x)) ?_
  exact realMul_one realOne

/-- **If `0 <ᵣ d`, then `1 <ᵣ realExp d`** (direct constructive `Type` witness from `expTaylor_one_add_le`). -/
def realExp_gt_one_of_pos {d : CauchyReal} (hd : RealPos d) : realOne <ᵣ realExp d :=
  let B := realBound d
  let L := expLipNat B
  ⟨hd.idx, hd.start, fun n hn => by
    let idx := cae_monoIdx d L (2 * n + 1)
    have hidx_ge : hd.start ≤ idx :=
      Nat.le_trans hn (Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n)) (cae_monoIdx_ge_self d L _))
    have hpos : invSucc hd.idx ≤ d.seq idx := hd.bound idx hidx_ge
    have hnn : (0 : FieldLeanRat) ≤ d.seq idx := ord_le_trans (invSucc_nonneg hd.idx) hpos
    have hlb : 1 + d.seq idx ≤ expTaylor (d.seq idx) (cae_deg B n) := by
      unfold cae_deg
      exact expTaylor_one_add_le hnn (expModulus (B + B) (2 * n + 1))
    change invSucc hd.idx ≤ expTaylor (d.seq idx) (cae_deg B n) - 1
    have := ord_sub_le_sub_of_le hlb (le_refl (1 : FieldLeanRat))
    rw [add_comm (1 : FieldLeanRat), ord_add_sub_cancel_right] at this
    exact ord_le_trans hpos this⟩

/-- **Computable `Type`-valued Strict Monotonicity of `realExp`**: `x <ᵣ y → realExp x <ᵣ realExp y`. -/
def realExp_lt_of_lt {x y : CauchyReal} (hxy : x <ᵣ y) : realExp x <ᵣ realExp y :=
  let d := realSub y x
  let hx_pos := realExp_pos x
  let hd_pos : RealPos (realSub (realExp d) realOne) := realExp_gt_one_of_pos hxy
  let hprod : RealPos (realMul (realExp x) (realSub (realExp d) realOne)) :=
    realMul_pos hx_pos hd_pos
  let hdist : RealEquivMod (realMul (realExp x) (realSub (realExp d) realOne))
      (realSub (realMul (realExp x) (realExp d)) (realExp x)) :=
    cae_equivMod_of_seq_eq 0 (fun n _ => by
      change (realExp x).seq n * ((realExp d).seq n + -(1 : FieldLeanRat)) =
        (realExp x).seq n * (realExp d).seq n + -((realExp x).seq n)
      rw [mul_add, mul_neg, mul_one])
  let hadd_eq : RealEquivMod (realAdd x d) y :=
    cae_equivMod_of_seq_eq 0 (fun n _ => by
      change x.seq n + (y.seq n + -(x.seq n)) = y.seq n
      rw [add_comm (y.seq n) (-(x.seq n)), ← add_assoc, add_neg_cancel, zero_add])
  let hmul_eq : RealEquivMod (realMul (realExp x) (realExp d)) (realExp y) :=
    cae_equivMod_trans (cae_equivMod_symm (realExp_add_mod x d)) (realExp_congr_mod hadd_eq)
  let hrefl_ex : RealEquivMod (realExp x) (realExp x) :=
    cae_equivMod_of_seq_eq 0 (fun _ _ => rfl)
  let heq : RealEquivMod (realMul (realExp x) (realSub (realExp d) realOne))
      (realSub (realExp y) (realExp x)) :=
    cae_equivMod_trans hdist (cae_realSub_congr_mod hmul_eq hrefl_ex)
  cae_realPos_of_equivMod heq hprod

/-- **Strict Monotonicity of `realExp`** (propositional `Nonempty` wrapper). -/
theorem realExp_strict_mono {x y : CauchyReal} (hxy : x <ᵣ y) :
    Nonempty (realExp x <ᵣ realExp y) :=
  ⟨realExp_lt_of_lt hxy⟩

/-- Strict positivity of `realInvPos z hz` for any `z` with `RealPos z`. -/
private def cae_realInvPos_pos (z : CauchyReal) (hz : RealPos z) :
    RealPos (realInvPos z hz) :=
  let B := realBound z
  ⟨B, natMax hz.start (z.mod 0), fun n hn => by
    let m := natMax hz.start n
    change invSucc B ≤ inv (z.seq m)
    have hsm : hz.start ≤ m := le_natMax_left hz.start n
    have hm0 : z.mod 0 ≤ m :=
      Nat.le_trans (Nat.le_trans (le_natMax_right _ _) hn) (le_natMax_right _ _)
    have hz_pos : (0 : FieldLeanRat) < z.seq m :=
      ord_lt_of_lt_of_le (invSucc_pos hz.idx) (hz.bound m hsm)
    have hz_ub : z.seq m ≤ ratNatCast (B + 1) := by
      have hb : z.seq m ≤ ratNatCast B :=
        ord_le_trans (le_ratAbs_self _) (realBound_spec z m hm0)
      exact ord_le_trans hb (ratNatCast_le_mono (Nat.le_succ B))
    rw [invSucc_eq_inv]
    exact ord_inv_le_inv_of_pos hz_pos hz_ub⟩

private theorem cae_tanh_diff_rat_id (h2 A B C D : FieldLeanRat)
    (h2_sum : h2 + h2 = 1)
    (hcy_ne : h2 * (A + C) ≠ 0)
    (hcx_ne : h2 * (B + D) ≠ 0) :
    (h2 * ((A + -B) * D + B * (D + -C))) * (inv (h2 * (A + C)) * inv (h2 * (B + D))) =
      (h2 * (A + -C)) * inv (h2 * (A + C)) + -((h2 * (B + -D)) * inv (h2 * (B + D))) := by
  have hpoly : (A + -C) * (B + D) + -((B + -D) * (A + C)) =
      ((A + -B) * D + B * (D + -C)) + ((A + -B) * D + B * (D + -C)) := by
    have hL1 : (A + -C) * (B + D) = (A * B + -(C * D)) + (A * D + -(C * B)) := by
      rw [add_mul, mul_add, mul_add, neg_mul, neg_mul]
      calc (A * B + A * D) + (-(C * B) + -(C * D))
          = (A * B + A * D) + (-(C * D) + -(C * B)) := by rw [add_comm (-(C * B)) (-(C * D))]
        _ = A * B + (A * D + (-(C * D) + -(C * B))) := add_assoc _ _ _
        _ = A * B + (-(C * D) + (A * D + -(C * B))) := by
              rw [← add_assoc (A * D), add_comm (A * D) (-(C * D)), add_assoc (-(C * D))]
        _ = (A * B + -(C * D)) + (A * D + -(C * B)) := (add_assoc _ _ _).symm
    have hL2 : (B + -D) * (A + C) = (A * B + -(C * D)) + -(A * D + -(C * B)) := by
      rw [add_mul, mul_add, mul_add, neg_mul, neg_mul, mul_comm B A, mul_comm D C,
          mul_comm D A, mul_comm B C, neg_add, neg_neg]
      calc (A * B + C * B) + (-(A * D) + -(C * D))
          = (A * B + C * B) + (-(C * D) + -(A * D)) := by rw [add_comm (-(A * D)) (-(C * D))]
        _ = (A * B + -(C * D)) + (C * B + -(A * D)) := add_add_add_comm _ _ _ _
        _ = (A * B + -(C * D)) + (-(A * D) + C * B) := by rw [add_comm (C * B)]
    have hR1 : (A + -B) * D + B * (D + -C) = A * D + -(C * B) := by
      rw [add_mul, neg_mul, mul_add, mul_neg, mul_comm B D, mul_comm B C, add_assoc (A * D),
          ← add_assoc (-(D * B)), neg_add_cancel, zero_add]
    rw [hL1, hL2, hR1, neg_add, neg_neg]
    calc ((A * B + -(C * D)) + (A * D + -(C * B))) + (-(A * B + -(C * D)) + (A * D + -(C * B)))
        = ((A * B + -(C * D)) + -(A * B + -(C * D))) + ((A * D + -(C * B)) + (A * D + -(C * B))) :=
            add_add_add_comm _ _ _ _
      _ = (A * D + -(C * B)) + (A * D + -(C * B)) := by rw [add_neg_cancel, zero_add]
  have hcore : h2 * ((A + -C) * (B + D) + -((B + -D) * (A + C))) =
      (A + -B) * D + B * (D + -C) := by
    rw [hpoly, mul_add, ← add_mul h2 h2, h2_sum, one_mul]
  have hpull : (h2 * (A + -C)) * (h2 * (B + D)) + -((h2 * (B + -D)) * (h2 * (A + C))) =
      h2 * ((A + -B) * D + B * (D + -C)) := by
    have hp1 : (h2 * (A + -C)) * (h2 * (B + D)) = (h2 * h2) * ((A + -C) * (B + D)) :=
      mul_mul_mul_comm _ _ _ _
    have hp2 : (h2 * (B + -D)) * (h2 * (A + C)) = (h2 * h2) * ((B + -D) * (A + C)) :=
      mul_mul_mul_comm _ _ _ _
    rw [hp1, hp2, ← mul_neg, ← mul_add, mul_assoc h2 h2, hcore]
  rw [← hpull, add_mul, neg_mul]
  have ht1 : ((h2 * (A + -C)) * (h2 * (B + D))) * (inv (h2 * (A + C)) * inv (h2 * (B + D))) =
      (h2 * (A + -C)) * inv (h2 * (A + C)) := by
    rw [mul_comm (inv (h2 * (A + C))) (inv (h2 * (B + D))),
        ← mul_assoc ((h2 * (A + -C)) * (h2 * (B + D))),
        mul_assoc (h2 * (A + -C)), mul_inv_cancel hcx_ne, mul_one]
  have ht2 : ((h2 * (B + -D)) * (h2 * (A + C))) * (inv (h2 * (A + C)) * inv (h2 * (B + D))) =
      (h2 * (B + -D)) * inv (h2 * (B + D)) := by
    rw [← mul_assoc ((h2 * (B + -D)) * (h2 * (A + C))),
        mul_assoc (h2 * (B + -D)), mul_inv_cancel hcy_ne, mul_one]
  rw [ht1, ht2]

/-- **Strict Monotonicity of `realTanh`**: `x <ᵣ y → realTanh x <ᵣ realTanh y` in `Type`. -/
def realTanh_strict_mono {x y : CauchyReal} (hxy : x <ᵣ y) :
    realTanh x <ᵣ realTanh y :=
  let ey := realExp y
  let ex := realExp x
  let emy := realExp (realNeg y)
  let emx := realExp (realNeg x)
  let hneg_lt : realNeg y <ᵣ realNeg x :=
    cae_realPos_of_equivMod
      (cae_equivMod_of_seq_eq 0 (fun n _ => by
        show y.seq n + -(x.seq n) = -(x.seq n) + -(-(y.seq n))
        rw [neg_neg, add_comm]))
      hxy
  let hpos_ey_ex : RealPos (realSub ey ex) := realExp_lt_of_lt hxy
  let hpos_emx_emy : RealPos (realSub emx emy) := realExp_lt_of_lt hneg_lt
  let hhalf : CauchyReal := realOfRat (inv (ratNatCast 2))
  let hhalf_pos : RealPos hhalf := realPos_of_rat_pos (inv_pos (ratNatCast_pos 1))
  let num : CauchyReal :=
    realMul hhalf (realAdd (realMul (realSub ey ex) emx) (realMul ex (realSub emx emy)))
  let hnum_pos : RealPos num :=
    realMul_pos hhalf_pos
      (cae_realAdd_pos
        (realMul_pos hpos_ey_ex (realExp_pos (realNeg x)))
        (realMul_pos (realExp_pos x) hpos_emx_emy))
  let cy := realCosh y
  let cx := realCosh x
  let hcy := realCosh_pos y
  let hcx := realCosh_pos x
  let invDen : CauchyReal := realMul (realInvPos cy hcy) (realInvPos cx hcx)
  let hden_pos : RealPos invDen :=
    realMul_pos (cae_realInvPos_pos cy hcy) (cae_realInvPos_pos cx hcx)
  let prod : CauchyReal := realMul num invDen
  let hprod_pos : RealPos prod := realMul_pos hnum_pos hden_pos
  let N₀ := natMax hcy.start hcx.start
  have h2_sum : inv (ratNatCast 2) + inv (ratNatCast 2) = (1 : FieldLeanRat) := by
    have hs := invSucc_add_invSucc_eq 0
    have h0 : invSucc 0 = 1 := by rw [invSucc_eq_inv, ratNatCast_one, cae_inv_one]
    rw [h0, invSucc_eq_inv] at hs
    exact hs
  have hseq : ∀ n : Nat, N₀ ≤ n → prod.seq n = (realSub (realTanh y) (realTanh x)).seq n := by
    intro n hn
    have hny : hcy.start ≤ n := Nat.le_trans (le_natMax_left _ _) hn
    have hnx : hcx.start ≤ n := Nat.le_trans (le_natMax_right _ _) hn
    have hmy : natMax hcy.start n = n := by
      unfold natMax
      cases Nat.decLe hcy.start n with
      | isTrue _ => rfl
      | isFalse hnot => exact False.elim (hnot hny)
    have hmx : natMax hcx.start n = n := by
      unfold natMax
      cases Nat.decLe hcx.start n with
      | isTrue _ => rfl
      | isFalse hnot => exact False.elim (hnot hnx)
    have hcy_ne : cy.seq n ≠ 0 :=
      ne_of_gt (ord_lt_of_lt_of_le (invSucc_pos hcy.idx) (hcy.bound n hny))
    have hcx_ne : cx.seq n ≠ 0 :=
      ne_of_gt (ord_lt_of_lt_of_le (invSucc_pos hcx.idx) (hcx.bound n hnx))
    have hlhs : prod.seq n =
        (inv (ratNatCast 2) * (((ey.seq n + -(ex.seq n)) * emx.seq n) +
          ex.seq n * (emx.seq n + -(emy.seq n)))) *
        (inv (cy.seq (natMax hcy.start n)) * inv (cx.seq (natMax hcx.start n))) := rfl
    have hrhs : (realSub (realTanh y) (realTanh x)).seq n =
        (inv (ratNatCast 2) * (ey.seq n + -(emy.seq n))) * inv (cy.seq (natMax hcy.start n)) +
        -((inv (ratNatCast 2) * (ex.seq n + -(emx.seq n))) * inv (cx.seq (natMax hcx.start n))) := rfl
    rw [hlhs, hrhs, hmy, hmx]
    exact cae_tanh_diff_rat_id (inv (ratNatCast 2)) (ey.seq n) (ex.seq n) (emy.seq n) (emx.seq n)
      h2_sum hcy_ne hcx_ne
  cae_realPos_of_equivMod (cae_equivMod_of_seq_eq N₀ hseq) hprod_pos

private theorem cae_shockley_diff_rat_id (i e2 e1 : FieldLeanRat) :
    i * (e2 + -e1) = i * (e2 + -1) + -(i * (e1 + -1)) := by
  rw [← mul_neg, ← mul_add]
  congr 1
  rw [neg_add, neg_neg, add_assoc e2 (-1), ← add_assoc (-1 : FieldLeanRat) (-e1) 1,
      add_comm (-1 : FieldLeanRat) (-e1), add_assoc (-e1), neg_add_cancel, add_zero]

/-- **Unconditional Constructive Shockley Diode Zero-Current Law** over `CauchyReal`. -/
theorem realShockleyCurrent_zero (Is vt_inv : CauchyReal) :
    realShockleyCurrent Is vt_inv realZero ≈ᵣ realZero := by
  unfold realShockleyCurrent
  have h0 : realMul realZero vt_inv ≈ᵣ realZero := cae_realZero_mul vt_inv
  have he : realExp (realMul realZero vt_inv) ≈ᵣ realOne :=
    realEquiv_trans (realExp_congr h0) realExp_zero
  have hs : realSub (realExp (realMul realZero vt_inv)) realOne ≈ᵣ realZero :=
    realEquiv_trans (realSub_congr he (realEquiv_refl realOne)) (cae_realSub_self realOne)
  exact realEquiv_trans (realMul_congr (realEquiv_refl Is) hs) (cae_realMul_zero Is)

/-- **Strict Monotonicity of `realShockleyCurrent`** in `Type` for `Is > 0`, `vt_inv > 0`. -/
def realShockleyCurrent_strict_mono (Is vt_inv : CauchyReal)
    (hIs : RealPos Is) (hvt : RealPos vt_inv)
    {v₁ v₂ : CauchyReal} (hv : v₁ <ᵣ v₂) :
    realShockleyCurrent Is vt_inv v₁ <ᵣ realShockleyCurrent Is vt_inv v₂ :=
  let hmul_pos : RealPos (realMul (realSub v₂ v₁) vt_inv) := realMul_pos hv hvt
  let hv_vt : realMul v₁ vt_inv <ᵣ realMul v₂ vt_inv :=
    cae_realPos_of_equivMod
      (cae_equivMod_of_seq_eq 0 (fun n _ => by
        show (v₂.seq n + -(v₁.seq n)) * vt_inv.seq n =
          v₂.seq n * vt_inv.seq n + -(v₁.seq n * vt_inv.seq n)
        rw [add_mul, neg_mul]))
      hmul_pos
  let hexp_lt : realExp (realMul v₁ vt_inv) <ᵣ realExp (realMul v₂ vt_inv) :=
    realExp_lt_of_lt hv_vt
  let hIs_mul : RealPos (realMul Is (realSub (realExp (realMul v₂ vt_inv)) (realExp (realMul v₁ vt_inv)))) :=
    realMul_pos hIs hexp_lt
  cae_realPos_of_equivMod
    (cae_equivMod_of_seq_eq 0 (fun n _ =>
      cae_shockley_diff_rat_id (Is.seq n)
        ((realExp (realMul v₂ vt_inv)).seq n)
        ((realExp (realMul v₁ vt_inv)).seq n)))
    hIs_mul

/-- **Passivity (`0 ≤ᵣ v * I(v)`) of `realShockleyCurrent`** for `Is > 0`, `vt_inv > 0`. -/
theorem realShockleyCurrent_nonneg_power (Is vt_inv : CauchyReal)
    (hIs : RealPos Is) (hvt : RealPos vt_inv) (v : CauchyReal) :
    realZero ≤ᵣ realMul v (realShockleyCurrent Is vt_inv v) := by
  intro k
  let z := realMul v vt_inv
  let Bv := realBound v
  let Bvt := realBound vt_inv
  let BIs := realBound Is
  let Bz := realBound z
  let Lz := expLipNat Bz
  let C := Bv * BIs * Lz * Bvt + Bv * BIs + 1
  have hC_pos : 0 < C := Nat.succ_pos _
  let j_err := C * (k + 1) - 1
  let N := natMax j_err
    (natMax (natMax hIs.start hvt.start)
      (natMax (natMax (v.mod 0) (vt_inv.mod 0))
        (natMax (Is.mod 0) (v.mod j_err))))
  refine ⟨N, fun n hn => ?_⟩
  have hn_j : j_err ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hn_r1 := Nat.le_trans (le_natMax_right _ _) hn
  have hn_pos := Nat.le_trans (le_natMax_left _ _) hn_r1
  have hn_r2 := Nat.le_trans (le_natMax_right _ _) hn_r1
  have hn_m0 := Nat.le_trans (le_natMax_left _ _) hn_r2
  have hn_m1 := Nat.le_trans (le_natMax_right _ _) hn_r2
  have hn_Is_s : hIs.start ≤ n := Nat.le_trans (le_natMax_left _ _) hn_pos
  have hn_vt_s : hvt.start ≤ n := Nat.le_trans (le_natMax_right _ _) hn_pos
  have hn_v0 : v.mod 0 ≤ n := Nat.le_trans (le_natMax_left _ _) hn_m0
  have hn_vt0 : vt_inv.mod 0 ≤ n := Nat.le_trans (le_natMax_right _ _) hn_m0
  have hn_Is0 : Is.mod 0 ≤ n := Nat.le_trans (le_natMax_left _ _) hn_m1
  have hn_vj : v.mod j_err ≤ n := Nat.le_trans (le_natMax_right _ _) hn_m1
  let idx := cae_monoIdx z Lz (2 * n + 1)
  let deg := cae_deg Bz n
  have hidx_ge_n : n ≤ idx :=
    Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n)) (cae_monoIdx_ge_self z Lz (2 * n + 1))
  let vn := v.seq n
  let In := Is.seq n
  let a := v.seq idx
  let b := vt_inv.seq idx
  let u := a * b
  let en := expTaylor u deg
  change (0 : FieldLeanRat) ≤ vn * (In * (en + -1)) + invSucc k
  have hIn_nn : (0 : FieldLeanRat) ≤ In :=
    ord_le_trans (invSucc_nonneg hIs.idx) (hIs.bound n hn_Is_s)
  have hb_pos : (0 : FieldLeanRat) < b :=
    ord_lt_of_lt_of_le (invSucc_pos hvt.idx) (hvt.bound idx (Nat.le_trans hn_vt_s hidx_ge_n))
  have hvn_abs : absF vn ≤ fieldNatCast Bv := cae_realBound_absF v n hn_v0
  have hIn_abs : absF In ≤ fieldNatCast BIs := cae_realBound_absF Is n hn_Is0
  have hb_abs : absF b ≤ fieldNatCast Bvt :=
    cae_realBound_absF vt_inv idx (Nat.le_trans hn_vt0 hidx_ge_n)
  have hu_abs : absF u ≤ fieldNatCast Bz :=
    cae_realBound_absF z idx (cae_monoIdx_ge_mod0 z Lz (2 * n + 1))
  have hva_diff : absF (a - vn) ≤ invSucc j_err := by
    rw [cae_absF_eq_ratAbs]
    exact v.cauchy j_err idx n (Nat.le_trans hn_vj hidx_ge_n) hn_vj
  have hC_cancel : fieldNatCast (F := FieldLeanRat) C * invSucc j_err = invSucc k :=
    cae_invSucc_mul_eq C k hC_pos
  have hmul_le_mul : ∀ {p q r s : FieldLeanRat},
      p ≤ r → q ≤ s → (0 : FieldLeanRat) ≤ q → (0 : FieldLeanRat) ≤ r → p * q ≤ r * s :=
    fun hpr hqs hq hr =>
      ord_le_trans (ord_mul_le_mul_of_nonneg_right hpr hq) (ord_mul_le_mul_of_nonneg_left hqs hr)
  have hsmall_u : absF u ≤ fieldNatCast Bvt * invSucc j_err →
      (0 : FieldLeanRat) ≤ vn * (In * (en + -1)) + invSucc k := by
    intro hu_sm
    have h0_abs : absF (0 : FieldLeanRat) ≤ fieldNatCast Bz := by
      rw [absF_of_nonneg (le_refl (0 : FieldLeanRat))]; exact fieldNatCast_nonneg Bz
    have hlip : absF (en - 1) ≤ fieldNatCast Lz * absF u := by
      have h1 : expTaylor (0 : FieldLeanRat) deg = 1 := expTaylor_zero deg
      have h2 := cae_ratExpLim_lipschitz hu_abs h0_abs (expModulus (Bz + Bz) (2 * n + 1))
      change absF (expTaylor u deg - expTaylor 0 deg) ≤ fieldNatCast Lz * absF (u - 0) at h2
      rwa [h1, sub_zero] at h2
    have hen1 : absF (en + -1) ≤ fieldNatCast Lz * (fieldNatCast Bvt * invSucc j_err) := by
      rw [← sub_eq_add_neg]
      exact ord_le_trans hlip (ord_mul_le_mul_of_nonneg_left hu_sm (fieldNatCast_nonneg Lz))
    have hprod_abs : absF (vn * (In * (en + -1))) ≤ invSucc k := by
      rw [absF_mul, absF_mul]
      have h1 := hmul_le_mul hIn_abs hen1 (absF_nonneg _) (fieldNatCast_nonneg BIs)
      have h2 := hmul_le_mul hvn_abs h1 (mul_nonneg (absF_nonneg _) (absF_nonneg _)) (fieldNatCast_nonneg Bv)
      have hrew : fieldNatCast (F := FieldLeanRat) Bv *
          (fieldNatCast BIs * (fieldNatCast Lz * (fieldNatCast Bvt * invSucc j_err))) =
          fieldNatCast (Bv * BIs * Lz * Bvt) * invSucc j_err := by
        rw [fieldNatCast_mul, fieldNatCast_mul, fieldNatCast_mul,
            mul_assoc, mul_assoc, mul_assoc]
      rw [hrew] at h2
      have hle_C : fieldNatCast (F := FieldLeanRat) (Bv * BIs * Lz * Bvt) ≤ fieldNatCast C :=
        fieldNatCast_le_of_le (Nat.le_trans (Nat.le_add_right _ (Bv * BIs)) (Nat.le_succ _))
      have h3 := ord_mul_le_mul_of_nonneg_right hle_C (invSucc_nonneg j_err)
      rw [hC_cancel] at h3
      exact ord_le_trans h2 h3
    have hlo : -invSucc k ≤ vn * (In * (en + -1)) := ((absF_le_iff _ _).mp hprod_abs).1
    have hadd := ord_add_le_add_right hlo (invSucc k)
    rwa [neg_add_cancel] at hadd
  cases OrderedField.lt_trichotomy 0 vn with
  | inl hvn_pos =>
    cases OrderedField.lt_trichotomy 0 a with
    | inl ha_pos =>
      have hu_nn : (0 : FieldLeanRat) ≤ u := le_of_lt (OrderedField.mul_pos ha_pos hb_pos)
      have hen_ge1 : (1 : FieldLeanRat) ≤ en := by
        have h1 := expTaylor_one_add_le hu_nn (expModulus (Bz + Bz) (2 * n + 1))
        have h0 : (1 : FieldLeanRat) ≤ 1 + u := by
          have := ord_add_le_add_left hu_nn 1; rwa [add_zero] at this
        exact ord_le_trans h0 h1
      have hen_sub_nn : (0 : FieldLeanRat) ≤ en + -1 := by
        have := ord_add_le_add_right hen_ge1 (-1); rwa [add_neg_cancel] at this
      exact add_nonneg (mul_nonneg (le_of_lt hvn_pos) (mul_nonneg hIn_nn hen_sub_nn)) (invSucc_nonneg k)
    | inr ha_rest =>
      cases ha_rest with
      | inl ha_zero =>
        have hu_zero : u = 0 := by dsimp only [u]; rw [← ha_zero, zero_mul]
        have hen_eq1 : en = 1 := by dsimp only [en]; rw [hu_zero]; exact expTaylor_zero deg
        rw [hen_eq1, add_neg_cancel, mul_zero, mul_zero, zero_add]
        exact invSucc_nonneg k
      | inr ha_neg =>
        have ha_abs : absF a ≤ invSucc j_err := by
          have hlo : -invSucc j_err ≤ a - vn := ((absF_le_iff _ _).mp hva_diff).1
          have h1 : -invSucc j_err ≤ a := by
            have hvn_nn : (0 : FieldLeanRat) ≤ vn := le_of_lt hvn_pos
            have := ord_add_le_add hlo hvn_nn
            rwa [add_zero, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
          rw [cae_absF_eq_ratAbs, ratAbs_of_neg ha_neg]
          have := ord_neg_le_neg h1; rwa [neg_neg] at this
        refine hsmall_u ?_
        rw [absF_mul, mul_comm (absF a) (absF b)]
        exact hmul_le_mul hb_abs ha_abs (absF_nonneg a) (fieldNatCast_nonneg Bvt)
  | inr hvn_rest =>
    cases hvn_rest with
    | inl hvn_zero =>
      rw [← hvn_zero, zero_mul, zero_add]; exact invSucc_nonneg k
    | inr hvn_neg =>
      cases OrderedField.lt_trichotomy a 0 with
      | inl ha_neg =>
        have hmu_pos : (0 : FieldLeanRat) < -u := by
          have : -u = (-a) * b := (neg_mul a b).symm
          rw [this]; exact OrderedField.mul_pos (by have := ord_neg_lt_neg ha_neg; rwa [neg_zero] at this) hb_pos
        have hexp_mu_ge1 : (1 : FieldLeanRat) ≤ expTaylor (-u) deg := by
          have h1 := expTaylor_one_add_le (le_of_lt hmu_pos) (expModulus (Bz + Bz) (2 * n + 1))
          have h0 : (1 : FieldLeanRat) ≤ 1 + -u := by
            have := ord_add_le_add_left (le_of_lt hmu_pos) 1; rwa [add_zero] at this
          exact ord_le_trans h0 h1
        have hen_ub : en + -1 ≤ invSucc j_err := by
          cases OrderedField.lt_trichotomy 0 en with
          | inl hen_pos =>
            have hle_prod : en ≤ en * expTaylor (-u) deg := by
              have := ord_mul_le_mul_of_nonneg_left hexp_mu_ge1 (le_of_lt hen_pos)
              rwa [mul_one] at this
            have hdeg_ge : expModulus (Bz + Bz) j_err ≤ deg :=
              Nat.le_trans (cae_expModulus_mono (Nat.le_refl _) (cae_le_two_mul_succ hn_j))
                (cae_deg_ge_doubleMod Bz n)
            have herr := ((absF_le_iff _ _).mp (cae_expTaylor_mul_neg_err hu_abs hdeg_ge)).2
            have h1 := ord_le_trans (ord_sub_le_sub_of_le hle_prod (le_refl (1 : FieldLeanRat))) herr
            rwa [sub_eq_add_neg] at h1
          | inr hen_np =>
            have hen_le0 : en ≤ 0 := by
              cases hen_np with
              | inl hz => rw [← hz]; exact le_refl (0 : FieldLeanRat)
              | inr hn_lt => exact le_of_lt hn_lt
            have hle_m1 : en + -1 ≤ 0 :=
              ord_le_trans (ord_add_le_add_right hen_le0 (-1)) (by
                rw [zero_add]
                have := ord_neg_le_neg (le_of_lt cae_zero_lt_one)
                rwa [neg_zero] at this)
            exact ord_le_trans hle_m1 (invSucc_nonneg j_err)
        have hmvn_pos : (0 : FieldLeanRat) ≤ -vn :=
          le_of_lt (by have := ord_neg_lt_neg hvn_neg; rwa [neg_zero] at this)
        have h1 : ((-vn) * In) * (en + -1) ≤ (fieldNatCast Bv * fieldNatCast BIs) * invSucc j_err := by
          have hm1 := ord_mul_le_mul_of_nonneg_left hen_ub (mul_nonneg hmvn_pos hIn_nn)
          have hm2 : (-vn) * In ≤ fieldNatCast Bv * fieldNatCast BIs := by
            have hv_le : -vn ≤ fieldNatCast Bv := by
              rw [← ratAbs_of_neg hvn_neg, ← cae_absF_eq_ratAbs]; exact hvn_abs
            have hi_le : In ≤ fieldNatCast BIs := by
              rw [← absF_of_nonneg hIn_nn]; exact hIn_abs
            exact hmul_le_mul hv_le hi_le hIn_nn (fieldNatCast_nonneg Bv)
          exact ord_le_trans hm1 (ord_mul_le_mul_of_nonneg_right hm2 (invSucc_nonneg j_err))
        have hle_C : fieldNatCast (F := FieldLeanRat) Bv * fieldNatCast BIs ≤ fieldNatCast C := by
          rw [← fieldNatCast_mul]
          exact fieldNatCast_le_of_le (Nat.le_trans (Nat.le_add_left (Bv * BIs) _) (Nat.le_succ _))
        have h2 := ord_le_trans h1 (ord_mul_le_mul_of_nonneg_right hle_C (invSucc_nonneg j_err))
        rw [hC_cancel] at h2
        have hrew : ((-vn) * In) * (en + -1) = -(vn * (In * (en + -1))) := by
          rw [neg_mul, neg_mul, mul_assoc]
        rw [hrew] at h2
        have h3 := ord_neg_le_neg h2
        rw [neg_neg] at h3
        have h4 := ord_add_le_add_right h3 (invSucc k)
        rwa [neg_add_cancel] at h4
      | inr ha_nn_cases =>
        have ha_nn : (0 : FieldLeanRat) ≤ a := by
          cases ha_nn_cases with
          | inl hz => rw [hz]; exact le_refl (0 : FieldLeanRat)
          | inr hp => exact le_of_lt hp
        have ha_abs : absF a ≤ invSucc j_err := by
          have hhi : a - vn ≤ invSucc j_err := ((absF_le_iff _ _).mp hva_diff).2
          have hvn_le0 : vn ≤ 0 := le_of_lt hvn_neg
          have h1 := ord_add_le_add hhi hvn_le0
          rw [add_zero, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
          rwa [absF_of_nonneg ha_nn]
        refine hsmall_u ?_
        rw [absF_mul, mul_comm (absF a) (absF b)]
        exact hmul_le_mul hb_abs ha_abs (absF_nonneg a) (fieldNatCast_nonneg Bvt)

/-- **Unconditional Constructive Continuum Shockley Diode Law Witness** (`RealDriftDiffusionDiode`)
    for any saturation current `Is > 0` and inverse thermal voltage `vt_inv > 0` over `CauchyReal`. -/
def realShockleyCurrent_is_diode (Is vt_inv : CauchyReal)
    (hIs : RealPos Is) (hvt : RealPos vt_inv) :
    RealDriftDiffusionDiode (realShockleyCurrent Is vt_inv) where
  zero_current := realShockleyCurrent_zero Is vt_inv
  strict_mono := realShockleyCurrent_strict_mono Is vt_inv hIs hvt
  nonneg_power := realShockleyCurrent_nonneg_power Is vt_inv hIs hvt


/-- Setoid congruence of `realInvPos` on strictly positive constructive reals. -/
theorem realInvPos_congr {x y : CauchyReal} (hx : RealPos x) (hy : RealPos y)
    (hxy : x ≈ᵣ y) : realInvPos x hx ≈ᵣ realInvPos y hy := by
  have h1 : realMul (realInvPos x hx) y ≈ᵣ realOne :=
    realEquiv_trans (realMul_congr (realEquiv_refl _) (realEquiv_symm hxy))
      (realEquiv_trans (realMul_comm _ _) (realMul_invPos_cancel x hx))
  have h2 : realMul (realInvPos x hx) (realMul y (realInvPos y hy)) ≈ᵣ realInvPos y hy :=
    realEquiv_trans (realEquiv_symm (realMul_assoc _ _ _))
      (realEquiv_trans (realMul_congr h1 (realEquiv_refl _)) (realOne_mul _))
  exact realEquiv_trans
    (realEquiv_symm (realEquiv_trans (realMul_congr (realEquiv_refl _) (realMul_invPos_cancel y hy))
      (realMul_one _))) h2

/-- **Setoid Congruence of `realCosh`**: `x ≈ᵣ y → realCosh x ≈ᵣ realCosh y`. -/
theorem realCosh_congr {x y : CauchyReal} (hxy : x ≈ᵣ y) : realCosh x ≈ᵣ realCosh y := by
  unfold realCosh
  exact realMul_congr (realEquiv_refl _)
    (realAdd_congr (realExp_congr hxy) (realExp_congr (realNeg_congr hxy)))

/-- **Setoid Congruence of `realSinh`**: `x ≈ᵣ y → realSinh x ≈ᵣ realSinh y`. -/
theorem realSinh_congr {x y : CauchyReal} (hxy : x ≈ᵣ y) : realSinh x ≈ᵣ realSinh y := by
  unfold realSinh
  exact realMul_congr (realEquiv_refl _)
    (realSub_congr (realExp_congr hxy) (realExp_congr (realNeg_congr hxy)))

/-- **Setoid Congruence of `realTanh`**: `x ≈ᵣ y → realTanh x ≈ᵣ realTanh y`. -/
theorem realTanh_congr {x y : CauchyReal} (hxy : x ≈ᵣ y) : realTanh x ≈ᵣ realTanh y := by
  unfold realTanh
  exact realMul_congr (realSinh_congr hxy)
    (realInvPos_congr (realCosh_pos x) (realCosh_pos y) (realCosh_congr hxy))

/-- **Setoid Congruence of `realShockleyCurrent`** in all arguments (`Is`, `vt_inv`, and `v`). -/
theorem realShockleyCurrent_congr {Is₁ Is₂ vt₁ vt₂ v₁ v₂ : CauchyReal}
    (hIs : Is₁ ≈ᵣ Is₂) (hvt : vt₁ ≈ᵣ vt₂) (hv : v₁ ≈ᵣ v₂) :
    realShockleyCurrent Is₁ vt₁ v₁ ≈ᵣ realShockleyCurrent Is₂ vt₂ v₂ := by
  unfold realShockleyCurrent
  exact realMul_congr hIs
    (realSub_congr (realExp_congr (realMul_congr hv hvt)) (realEquiv_refl realOne))

/-- **Constructive Strict Saturation Bounds of `realTanh`** in `Type`:
    computable `RealPos` witnesses for `-1 <ᵣ realTanh x` and `realTanh x <ᵣ 1`. -/
def realTanh_bounds (x : CauchyReal) :
    (realNeg realOne <ᵣ realTanh x) × (realTanh x <ᵣ realOne) :=
  let c := realCosh x
  let hc := realCosh_pos x
  let ic := realInvPos c hc
  let hic := cae_realInvPos_pos c hc
  let prodLo := realMul (realExp x) ic
  let prodHi := realMul (realExp (realNeg x)) ic
  let hlo_pos : RealPos prodLo := realMul_pos (realExp_pos x) hic
  let hhi_pos : RealPos prodHi := realMul_pos (realExp_pos (realNeg x)) hic
  have hhalf_two : ∀ a b : FieldLeanRat,
      inv (ratNatCast 2) * (a + b) + inv (ratNatCast 2) * (a + -b) = a := fun a b => by
    have h2ne : (ratNatCast 2 : FieldLeanRat) ≠ 0 := ne_of_gt (ratNatCast_pos 1)
    have hsum : (a + b) + (a + -b) = ratNatCast 2 * a := by
      change (a + b) + (a + -b) = ((0 : FieldLeanRat) + 1 + 1) * a
      rw [zero_add, add_mul, one_mul, add_add_add_comm a b a (-b), add_neg_cancel, add_zero]
    rw [← mul_add, hsum, ← mul_assoc, inv_mul_cancel h2ne, one_mul]
  have hhalf_diff : ∀ a b : FieldLeanRat,
      inv (ratNatCast 2) * (a + b) + -(inv (ratNatCast 2) * (a + -b)) = b := fun a b => by
    have h2ne : (ratNatCast 2 : FieldLeanRat) ≠ 0 := ne_of_gt (ratNatCast_pos 1)
    have hdiff : (a + b) - (a + -b) = ratNatCast 2 * b := by
      change (a + b) + -(a + -b) = ((0 : FieldLeanRat) + 1 + 1) * b
      rw [zero_add, add_mul, one_mul, neg_add, neg_neg,
          add_add_add_comm a b (-a) b, add_neg_cancel, zero_add]
    rw [← sub_eq_add_neg, ← mul_sub, hdiff, ← mul_assoc, inv_mul_cancel h2ne, one_mul]
  have hseq_lo : ∀ n : Nat, hc.start ≤ n →
      prodLo.seq n = (realSub (realTanh x) (realNeg realOne)).seq n := fun n hn => by
    have hm : natMax hc.start n = n := by
      unfold natMax
      cases Nat.decLe hc.start n with
      | isTrue _ => rfl
      | isFalse hnot => exact False.elim (hnot hn)
    have hc_ne : c.seq n ≠ 0 :=
      ne_of_gt (ord_lt_of_lt_of_le (invSucc_pos hc.idx) (hc.bound n hn))
    change (realExp x).seq n * inv (c.seq (natMax hc.start n)) =
      (realSinh x).seq n * inv (c.seq (natMax hc.start n)) + -(-(1 : FieldLeanRat))
    rw [hm, neg_neg, ← mul_inv_cancel hc_ne, add_comm _ (c.seq n * inv (c.seq n)), ← add_mul]
    exact congrArg (· * inv (c.seq n))
      (hhalf_two ((realExp x).seq n) ((realExp (realNeg x)).seq n)).symm
  have hseq_hi : ∀ n : Nat, hc.start ≤ n →
      prodHi.seq n = (realSub realOne (realTanh x)).seq n := fun n hn => by
    have hm : natMax hc.start n = n := by
      unfold natMax
      cases Nat.decLe hc.start n with
      | isTrue _ => rfl
      | isFalse hnot => exact False.elim (hnot hn)
    have hc_ne : c.seq n ≠ 0 :=
      ne_of_gt (ord_lt_of_lt_of_le (invSucc_pos hc.idx) (hc.bound n hn))
    change (realExp (realNeg x)).seq n * inv (c.seq (natMax hc.start n)) =
      (1 : FieldLeanRat) + -((realSinh x).seq n * inv (c.seq (natMax hc.start n)))
    rw [hm, ← mul_inv_cancel hc_ne, ← neg_mul, ← add_mul]
    exact congrArg (· * inv (c.seq n))
      (hhalf_diff ((realExp x).seq n) ((realExp (realNeg x)).seq n)).symm
  (cae_realPos_of_equivMod (cae_equivMod_of_seq_eq hc.start hseq_lo) hlo_pos,
   cae_realPos_of_equivMod (cae_equivMod_of_seq_eq hc.start hseq_hi) hhi_pos)


private theorem cae_add_right_comm (a b c : FieldLeanRat) : (a + b) + c = (a + c) + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

private theorem cae_add_sub_cancel_left (a b : FieldLeanRat) : (a + b) - a = b := by
  rw [sub_eq_add_neg, add_comm a b, add_assoc, add_neg_cancel, add_zero]

private theorem cae_neg_add_rev (a b : FieldLeanRat) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [add_comm a b, add_assoc b a (-a + -b), ← add_assoc a (-a) (-b),
        add_neg_cancel, zero_add, add_neg_cancel]
  have h2 := congrArg (fun t => -(a + b) + t) h
  dsimp only at h2
  rw [add_zero, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2.symm

private theorem cae_le_of_eq {a b : FieldLeanRat} (h : a = b) : a ≤ b := by
  rw [h]; exact le_refl b

private theorem cae_ratAbs_fieldPow (q : FieldLeanRat) :
    ∀ m : Nat, ratAbs (fieldPow q m) = fieldPow (ratAbs q) m
  | 0 => by
      change ratAbs (1 : FieldLeanRat) = 1
      exact ratAbs_of_nonneg (le_of_lt OrderedField.zero_lt_one)
  | m + 1 => by
      rw [fieldPow_succ, fieldPow_succ, ratAbs_mul, cae_ratAbs_fieldPow q m]

private theorem cae_natPow_pos_of_pos {b : Nat} (hb : 0 < b) :
    ∀ m : Nat, 0 < natPow b m
  | 0 => Nat.succ_pos 0
  | m + 1 => Nat.mul_pos (cae_natPow_pos_of_pos hb m) hb

private theorem cae_natPow_double_pos (B : Nat) : 1 ≤ natPow (B + B) (2 * (B + B)) := by
  cases B with
  | zero => exact Nat.le_refl 1
  | succ b => exact cae_natPow_pos_of_pos (Nat.add_pos_left (Nat.succ_pos b) _) _

/-- Public export of `cae_monoIdx` Cauchy index schedule for `ConstructiveCalculus`. -/
def realExpMonoIdx (x : CauchyReal) (L n : Nat) : Nat :=
  cae_monoIdx x L n

/-- Public export of `cae_deg` Taylor degree schedule for `ConstructiveCalculus`. -/
def realExpDeg (B n : Nat) : Nat :=
  cae_deg B n

/-- Definitional sequence equation for `(realExp x).seq n`. -/
theorem realExp_seq_eq (x : CauchyReal) (n : Nat) :
    (realExp x).seq n =
      ratExpLim (x.seq (realExpMonoIdx x (expLipNat (realBound x)) (2 * n + 1)))
                (realExpDeg (realBound x) n) :=
  rfl

/-- Index growth `m ≤ realExpMonoIdx x L m` proved directly from `cae_monoIdx` recursion. -/
theorem realExpMonoIdx_ge_self (x : CauchyReal) (L : Nat) :
    ∀ m : Nat, m ≤ realExpMonoIdx x L m
  | 0 => Nat.zero_le _
  | m + 1 => le_natMax_left (m + 1) _

/-- Degree lower bounds exported from `cae_deg`. -/
theorem realExpDeg_ge_self (B n : Nat) : n ≤ realExpDeg B n := by
  unfold realExpDeg cae_deg expModulus
  have h1 : n ≤ (2 * n + 1) + 1 :=
    Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n)) (Nat.le_succ _)
  have h2 : (2 * n + 1) + 1 ≤ natPow (B + B) (2 * (B + B)) * ((2 * n + 1) + 1) := by
    have hm := Nat.mul_le_mul_right ((2 * n + 1) + 1) (cae_natPow_double_pos B)
    rw [Nat.one_mul] at hm
    exact hm
  have h3 : natPow (B + B) (2 * (B + B)) * ((2 * n + 1) + 1) ≤
      2 * (B + B) + natPow (B + B) (2 * (B + B)) * ((2 * n + 1) + 1) :=
    Nat.le_add_left _ _
  exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_trans h3 (Nat.le_succ _))

theorem realExpDeg_ge_expModulus (B n : Nat) :
    expModulus B (2 * n + 1) ≤ realExpDeg B n :=
  cae_deg_ge_expMod

private theorem cae_ratAbs_expTerm (q : FieldLeanRat) (k : Nat) :
    ratAbs (expTerm q k) = expTerm (ratAbs q) k := by
  unfold expTerm
  rw [div_eq_mul_inv, div_eq_mul_inv, ratAbs_mul, cae_ratAbs_fieldPow,
      ratAbs_of_nonneg (le_of_lt (inv_pos (fieldNatCast_fact_pos k)))]

private theorem cae_expTaylor_two_eq (q : FieldLeanRat) :
    expTaylor q 2 = (1 + q) + expTerm q 2 := by
  change (expTerm q 0 + expTerm q 1) + expTerm q 2 = (1 + q) + expTerm q 2
  rw [expTerm_zero_idx, expTerm_one_idx]

/-- Termwise absolute-value domination for the degree-`≥ 2` Taylor tail of `expTaylor`:
    `ratAbs ((expTaylor q (2 + d) - 1) - q) ≤ (expTaylor (ratAbs q) (2 + d) - 1) - ratAbs q`. -/
theorem expTaylor_quad_tail_abs_le (q : FieldLeanRat) :
    ∀ d : Nat,
      ratAbs ((expTaylor q (2 + d) - 1) - q) ≤
        (expTaylor (ratAbs q) (2 + d) - 1) - ratAbs q
  | 0 => by
      have hq : (expTaylor q 2 - 1) - q = expTerm q 2 := by
        rw [cae_expTaylor_two_eq, add_assoc (1 : FieldLeanRat) q (expTerm q 2),
            cae_add_sub_cancel_left, cae_add_sub_cancel_left]
      have ha : (expTaylor (ratAbs q) 2 - 1) - ratAbs q = expTerm (ratAbs q) 2 := by
        rw [cae_expTaylor_two_eq, add_assoc (1 : FieldLeanRat) (ratAbs q) (expTerm (ratAbs q) 2),
            cae_add_sub_cancel_left, cae_add_sub_cancel_left]
      rw [hq, ha, cae_ratAbs_expTerm]
      exact le_refl _
  | d + 1 => by
      have ih := expTaylor_quad_tail_abs_le q d
      have hstep_q : (expTaylor q (2 + (d + 1)) - 1) - q =
          ((expTaylor q (2 + d) - 1) - q) + expTerm q (2 + (d + 1)) := by
        have hsucc : expTaylor q (2 + (d + 1)) = expTaylor q (2 + d) + expTerm q (2 + (d + 1)) :=
          rfl
        rw [hsucc, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            cae_add_right_comm _ (expTerm q (2 + (d + 1))) (-1),
            cae_add_right_comm _ (expTerm q (2 + (d + 1))) (-q)]
      have hstep_abs : (expTaylor (ratAbs q) (2 + (d + 1)) - 1) - ratAbs q =
          ((expTaylor (ratAbs q) (2 + d) - 1) - ratAbs q) + expTerm (ratAbs q) (2 + (d + 1)) := by
        have hsucc : expTaylor (ratAbs q) (2 + (d + 1)) =
            expTaylor (ratAbs q) (2 + d) + expTerm (ratAbs q) (2 + (d + 1)) := rfl
        rw [hsucc, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            cae_add_right_comm _ (expTerm (ratAbs q) (2 + (d + 1))) (-1),
            cae_add_right_comm _ (expTerm (ratAbs q) (2 + (d + 1))) (-(ratAbs q))]
      rw [hstep_q, hstep_abs, ← cae_ratAbs_expTerm q (2 + (d + 1))]
      exact ord_le_trans (ratAbs_add_le _ _)
        (ord_add_le_add_right ih (ratAbs (expTerm q (2 + (d + 1)))))

/-- Pointwise non-negative lower tangent bound `1 + d ≤ᵣ realExp d` for `∀ m, 0 ≤ d.seq m`. -/
theorem realExp_one_add_le_of_seq_nonneg (d : CauchyReal)
    (hd : ∀ m : Nat, (0 : FieldLeanRat) ≤ d.seq m) :
    realAdd realOne d ≤ᵣ realExp d := by
  intro k
  let L := expLipNat (realBound d)
  refine ⟨natMax (d.mod (2 * k + 1)) 1, fun n hn => ?_⟩
  have hnd : d.mod (2 * k + 1) ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hn1 : 1 ≤ n := Nat.le_trans (le_natMax_right _ _) hn
  let idx := realExpMonoIdx d L (2 * n + 1)
  have hidx : d.mod (2 * k + 1) ≤ idx :=
    Nat.le_trans hnd
      (Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n))
        (realExpMonoIdx_ge_self d L (2 * n + 1)))
  have hcauchy : ratAbs (d.seq n - d.seq idx) ≤ invSucc (2 * k + 1) :=
    d.cauchy (2 * k + 1) n idx hnd hidx
  have hdiff : d.seq n ≤ d.seq idx + invSucc (2 * k + 1) := by
    have hle := (ratAbs_le_iff.mp hcauchy).2
    have hadd := ord_add_le_add_right hle (d.seq idx)
    rw [ord_sub_add_cancel, add_comm (invSucc (2 * k + 1)) (d.seq idx)] at hadd
    exact hadd
  have hdeg_pos : 1 ≤ cae_deg (realBound d) n :=
    Nat.le_trans hn1 (realExpDeg_ge_self (realBound d) n)
  have h_taylor : 1 + d.seq idx ≤ expTaylor (d.seq idx) (cae_deg (realBound d) n) := by
    have hsub : (cae_deg (realBound d) n - 1) + 1 = cae_deg (realBound d) n :=
      nat_sub_add_cancel hdeg_pos
    rw [← hsub]
    exact expTaylor_one_add_le (hd idx) (cae_deg (realBound d) n - 1)
  have h1 : (1 : FieldLeanRat) + d.seq n ≤ (1 + d.seq idx) + invSucc (2 * k + 1) := by
    rw [add_assoc]
    exact ord_add_le_add_left hdiff 1
  have h2 : (1 + d.seq idx) + invSucc (2 * k + 1) ≤
      (realExp d).seq n + invSucc k :=
    ord_add_le_add h_taylor (invSucc_le_invSucc (cae_le_two_mul_succ (Nat.le_refl k)))
  exact ord_le_trans h1 h2

/-- Pointwise two-sided quadratic remainder `|realExp h - 1 - h| ≤ᵣ |h|²` for any `h : CauchyReal`
    with `∀ m, ratAbs (h.seq m) ≤ 1`, combining `expTaylor_quad_tail_abs_le` and `expTaylor_tail_le_term`. -/
theorem realExp_quad_rem_of_unit_abs_seq (h : CauchyReal)
    (hh1 : ∀ m : Nat, ratAbs (h.seq m) ≤ fieldNatCast 1) :
    realAbs (realSub (realSub (realExp h) realOne) h) ≤ᵣ
      realMul (realAbs h) (realAbs h) := by
  intro k
  let L := expLipNat (realBound h)
  refine ⟨natMax (h.mod (4 * k + 3)) 2, fun n hn => ?_⟩
  have hnh : h.mod (4 * k + 3) ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hn2 : 2 ≤ n := Nat.le_trans (le_natMax_right _ _) hn
  let idx := realExpMonoIdx h L (2 * n + 1)
  let D := cae_deg (realBound h) n
  have hD2 : 2 ≤ D := Nat.le_trans hn2 (realExpDeg_ge_self (realBound h) n)
  have hsplit : 2 + (D - 2) = D := by
    rw [Nat.add_comm]
    exact nat_sub_add_cancel hD2
  have habs_dom : ratAbs ((expTaylor (h.seq idx) D - 1) - h.seq idx) ≤
      (expTaylor (ratAbs (h.seq idx)) D - 1) - ratAbs (h.seq idx) := by
    rw [← hsplit]
    exact expTaylor_quad_tail_abs_le (h.seq idx) (D - 2)
  have htail := expTaylor_tail_le_term (ratAbs_nonneg (h.seq idx)) (hh1 idx) (Nat.le_refl 2) (D - 2)
  rw [hsplit] at htail
  have hexp2 : expTaylor (ratAbs (h.seq idx)) 2 + expTerm (ratAbs (h.seq idx)) 2 =
      (1 + ratAbs (h.seq idx)) + ratAbs (h.seq idx) * ratAbs (h.seq idx) := by
    rw [cae_expTaylor_two_eq, add_assoc]
    have hterm2 : expTerm (ratAbs (h.seq idx)) 2 =
        (ratAbs (h.seq idx) * ratAbs (h.seq idx)) * inv (ratNatCast 2) := by
      unfold expTerm
      have hpow2 : fieldPow (ratAbs (h.seq idx)) 2 = ratAbs (h.seq idx) * ratAbs (h.seq idx) := by
        change (1 * ratAbs (h.seq idx)) * ratAbs (h.seq idx) = _
        rw [one_mul]
      have hfact2 : (fieldNatCast (F := FieldLeanRat) (natFact 2)) = ratNatCast 2 := by
        change ((0 : FieldLeanRat) + 1) + 1 = (0 + 1) + 1
        rfl
      rw [hpow2, hfact2, div_eq_mul_inv]
    rw [hterm2, ← mul_add]
    have h2 : inv (ratNatCast 2) + inv (ratNatCast 2) = (1 : FieldLeanRat) := by
      have hh := invSucc_add_invSucc_eq 0
      rwa [invSucc_eq_inv 1, invSucc_eq_inv 0, ratNatCast_one, cae_inv_one] at hh
    rw [h2, mul_one]
  have hidx_bound : ratAbs (((realExp h).seq n - 1) - h.seq idx) ≤
      ratAbs (h.seq idx) * ratAbs (h.seq idx) := by
    have hle := ord_add_le_add_right htail (expTaylor (ratAbs (h.seq idx)) 2)
    rw [ord_sub_add_cancel, add_comm (expTerm (ratAbs (h.seq idx)) 2), hexp2] at hle
    have hsub1 := ord_sub_le_sub_of_le hle (le_refl 1)
    rw [add_assoc (1 : FieldLeanRat) (ratAbs (h.seq idx)),
        cae_add_sub_cancel_left] at hsub1
    have hsub2 := ord_sub_le_sub_of_le hsub1 (le_refl (ratAbs (h.seq idx)))
    rw [cae_add_sub_cancel_left] at hsub2
    exact ord_le_trans habs_dom hsub2
  have hidx_mod : h.mod (4 * k + 3) ≤ idx :=
    Nat.le_trans hnh
      (Nat.le_trans (cae_le_two_mul_succ (Nat.le_refl n))
        (realExpMonoIdx_ge_self h L (2 * n + 1)))
  have hc : ratAbs (h.seq idx - h.seq n) ≤ invSucc (4 * k + 3) :=
    h.cauchy (4 * k + 3) idx n hidx_mod hnh
  have hc_abs : ratAbs (ratAbs (h.seq idx) - ratAbs (h.seq n)) ≤ invSucc (4 * k + 3) :=
    ord_le_trans (ratAbs_sub_ratAbs_le (h.seq idx) (h.seq n)) hc
  have h_abs1 : ratAbs (h.seq idx) - ratAbs (h.seq n) ≤ invSucc (4 * k + 3) :=
    (ratAbs_le_iff.mp hc_abs).2
  have h_sq_diff : ratAbs (h.seq idx) * ratAbs (h.seq idx) -
      ratAbs (h.seq n) * ratAbs (h.seq n) ≤
      invSucc (4 * k + 3) + invSucc (4 * k + 3) := by
    let qi := ratAbs (h.seq idx)
    let qn := ratAbs (h.seq n)
    have hfactor : qi * qi - qn * qn = (qi - qn) * (qi + qn) := by
      rw [sub_mul, mul_add, mul_add, mul_comm qn qi,
          sub_eq_add_neg (qi * qi + qi * qn), cae_neg_add_rev, add_assoc (qi * qi),
          ← add_assoc (qi * qn) (-(qi * qn)), add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hfactor]
    have hsum_le2 : qi + qn ≤ fieldNatCast 1 + fieldNatCast 1 := ord_add_le_add (hh1 idx) (hh1 n)
    have hsum_nn : (0 : FieldLeanRat) ≤ qi + qn :=
      add_nonneg (ratAbs_nonneg (h.seq idx)) (ratAbs_nonneg (h.seq n))
    have hm1 := ord_mul_le_mul_of_nonneg_right h_abs1 hsum_nn
    have hm2 := ord_mul_le_mul_of_nonneg_left hsum_le2 (invSucc_nonneg (4 * k + 3))
    rw [fieldNatCast_one, mul_add (invSucc (4 * k + 3)) 1 1, mul_one] at hm2
    exact ord_le_trans hm1 hm2
  have h_tri : ratAbs (((realExp h).seq n - 1) - h.seq n) ≤
      ratAbs (((realExp h).seq n - 1) - h.seq idx) + ratAbs (h.seq idx - h.seq n) := by
    have hsplit_lin : ((realExp h).seq n - 1) - h.seq n =
        (((realExp h).seq n - 1) - h.seq idx) + (h.seq idx - h.seq n) := by
      rw [sub_eq_add_neg ((realExp h).seq n - 1) (h.seq n),
          sub_eq_add_neg ((realExp h).seq n - 1) (h.seq idx),
          sub_eq_add_neg (h.seq idx) (h.seq n),
          add_assoc ((realExp h).seq n - 1),
          ← add_assoc (-(h.seq idx)) (h.seq idx) (-(h.seq n)),
          neg_add_cancel, zero_add]
    rw [hsplit_lin]
    exact ratAbs_add_le _ _
  have htot := ord_le_trans h_tri (ord_add_le_add hidx_bound hc)
  have hsq_step : ratAbs (h.seq idx) * ratAbs (h.seq idx) + invSucc (4 * k + 3) ≤
      ratAbs (h.seq n) * ratAbs (h.seq n) +
        ((invSucc (4 * k + 3) + invSucc (4 * k + 3)) + invSucc (4 * k + 3)) := by
    have hs := ord_add_le_add_right
      (ord_add_le_add_right h_sq_diff (ratAbs (h.seq n) * ratAbs (h.seq n)))
      (invSucc (4 * k + 3))
    rw [ord_sub_add_cancel,
        add_comm (invSucc (4 * k + 3) + invSucc (4 * k + 3)) (ratAbs (h.seq n) * ratAbs (h.seq n)),
        add_assoc (ratAbs (h.seq n) * ratAbs (h.seq n))] at hs
    exact hs
  have h3_le_1 :
      (invSucc (4 * k + 3) + invSucc (4 * k + 3)) + invSucc (4 * k + 3) ≤ invSucc k := by
    have h4 := invSucc_add4_eq k
    have hpad := ord_add_le_add_left (invSucc_nonneg (4 * k + 3))
      ((invSucc (4 * k + 3) + invSucc (4 * k + 3)) + invSucc (4 * k + 3))
    rw [add_zero] at hpad
    exact ord_le_trans hpad (cae_le_of_eq h4)
  exact ord_le_trans htot
    (ord_le_trans hsq_step (ord_add_le_add_left h3_le_1 (ratAbs (h.seq n) * ratAbs (h.seq n))))

/-! ## Argument-Halving Range Reduction (`ratRepeatedSq`, `ratExpFast`, `realExpFast`) -/

/-- Repeated squaring `y^(2^m)` in `FieldLeanRat`, computing `2^m`-th powers in `m` multiplications. -/
def ratRepeatedSq (y : FieldLeanRat) : Nat → FieldLeanRat
  | 0 => y
  | m + 1 =>
    let z := ratRepeatedSq y m
    z * z

private theorem cae_natPow_two_eq_pow : ∀ m : Nat, natPow 2 m = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    change natPow 2 m * 2 = 2 ^ m * 2
    rw [cae_natPow_two_eq_pow m]

/-- Exact algebraic identity: `ratRepeatedSq y m = fieldPow y (natPow 2 m)`. -/
theorem ratRepeatedSq_eq_fieldPow (y : FieldLeanRat) : ∀ m : Nat,
    ratRepeatedSq y m = fieldPow y (natPow 2 m)
  | 0 => by
    change y = fieldPow y 1
    exact (fieldPow_one y).symm
  | m + 1 => by
    change ratRepeatedSq y m * ratRepeatedSq y m = fieldPow y (natPow 2 m * 2)
    rw [ratRepeatedSq_eq_fieldPow y m]
    have h2 : natPow 2 m * 2 = natPow 2 m + natPow 2 m := by
      rw [Nat.mul_comm, Nat.two_mul]
    rw [h2, fieldPow_add]

theorem ratRepeatedSq_one : ∀ m : Nat, ratRepeatedSq (1 : FieldLeanRat) m = 1
  | 0 => rfl
  | m + 1 => by
    change ratRepeatedSq (1 : FieldLeanRat) m * ratRepeatedSq (1 : FieldLeanRat) m = 1
    rw [ratRepeatedSq_one m, one_mul]

theorem ratRepeatedSq_nonneg {y : FieldLeanRat} (hy : (0 : FieldLeanRat) ≤ y) :
    ∀ m : Nat, (0 : FieldLeanRat) ≤ ratRepeatedSq y m
  | 0 => hy
  | m + 1 => by
    change (0 : FieldLeanRat) ≤ ratRepeatedSq y m * ratRepeatedSq y m
    exact mul_nonneg (ratRepeatedSq_nonneg hy m) (ratRepeatedSq_nonneg hy m)

/-- Number of argument-halvings needed so `|x / 2^m| ≤ 1` whenever `|x| ≤ B`. -/
def expHalvings (B : Nat) : Nat := natBitLen B

/-- Range-reduced rational exponential: computes `(expTaylor (x / 2^halvings) deg)^(2^halvings)`
    so large `|x|` reduces to `|x / 2^m| ≤ 1` and needs only `O(n)` Taylor terms. -/
def ratExpFast (x : FieldLeanRat) (halvings deg : Nat) : FieldLeanRat :=
  ratRepeatedSq (expTaylor (x / fieldNatCast (natPow 2 halvings)) deg) halvings

theorem ratExpFast_zero (halvings deg : Nat) :
    ratExpFast 0 halvings deg = 1 := by
  unfold ratExpFast
  have hdiv : (0 : FieldLeanRat) / fieldNatCast (natPow 2 halvings) = 0 := by
    rw [div_eq_mul_inv, zero_mul]
  rw [hdiv, expTaylor_zero, ratRepeatedSq_one]

private theorem za_sub_add_cancel {n : Nat} (h : 0 < n) : (n - 1) + 1 = n :=
  match n, h with | _ + 1, _ => rfl

theorem ratExpFast_nonneg_of_nonneg {x : FieldLeanRat} (hx : (0 : FieldLeanRat) ≤ x)
    (halvings deg : Nat) : (0 : FieldLeanRat) ≤ ratExpFast x halvings deg := by
  unfold ratExpFast
  apply ratRepeatedSq_nonneg
  have hden_pos : (0 : FieldLeanRat) < fieldNatCast (natPow 2 halvings) := by
    have hp := natPow_pos (Nat.succ_pos 1) halvings
    have hsplit : natPow 2 halvings = (natPow 2 halvings - 1) + 1 :=
      (za_sub_add_cancel hp).symm
    rw [hsplit]
    exact fieldNatCast_succ_pos _
  have hx_div : (0 : FieldLeanRat) ≤ x / fieldNatCast (natPow 2 halvings) := by
    rw [div_eq_mul_inv]
    exact mul_nonneg hx (le_of_lt (inv_pos hden_pos))
  exact le_of_lt (expTaylor_pos_of_nonneg hx_div deg)

/-- Range-reduction guarantee: for any `|x| ≤ B`, dividing by `2^(expHalvings B)` yields `≤ 1`. -/
theorem ratExpFast_scaled_abs_le_one {x : FieldLeanRat} {B : Nat}
    (hx : ratAbs x ≤ ratNatCast B) :
    ratAbs (x / fieldNatCast (natPow 2 (expHalvings B))) ≤ 1 := by
  let m := expHalvings B
  have hpow_pos_nat : 0 < 2 ^ m := by
    rw [← cae_natPow_two_eq_pow m]
    exact natPow_pos (Nat.succ_pos 1) m
  have hpow_eq : fieldNatCast (F := FieldLeanRat) (natPow 2 m) = ratNatCast (2 ^ m) := by
    rw [cae_natPow_two_eq_pow m]
    exact fieldNatCast_eq_ratNatCast (2 ^ m)
  have hpow_pos : (0 : FieldLeanRat) < ratNatCast (2 ^ m) := by
    have hs : 2 ^ m = (2 ^ m - 1) + 1 := (za_sub_add_cancel hpow_pos_nat).symm
    rw [hs]; exact ratNatCast_pos _
  have hpow_ne : ratNatCast (2 ^ m) ≠ 0 := ne_of_gt hpow_pos
  have hB_le : ratNatCast B ≤ ratNatCast (2 ^ m) :=
    ratNatCast_le_mono (nat_le_two_pow_bitLen B)
  rw [hpow_eq, div_eq_mul_inv, ratAbs_mul, ratAbs_of_nonneg (le_of_lt (inv_pos hpow_pos))]
  calc ratAbs x * inv (ratNatCast (2 ^ m))
    _ ≤ ratNatCast B * inv (ratNatCast (2 ^ m)) :=
        cr_mul_le_mul_of_nonneg_right hx (le_of_lt (inv_pos hpow_pos))
    _ ≤ ratNatCast (2 ^ m) * inv (ratNatCast (2 ^ m)) :=
        cr_mul_le_mul_of_nonneg_right hB_le (le_of_lt (inv_pos hpow_pos))
    _ = 1 := mul_inv_cancel hpow_ne

/-- Repeated squaring `y^(2^m)` on `CauchyReal`. -/
def realRepeatedSq (y : CauchyReal) : Nat → CauchyReal
  | 0 => y
  | m + 1 =>
    let z := realRepeatedSq y m
    realMul z z

theorem realRepeatedSq_congr {y₁ y₂ : CauchyReal} (hy : y₁ ≈ᵣ y₂) :
    ∀ m : Nat, realRepeatedSq y₁ m ≈ᵣ realRepeatedSq y₂ m
  | 0 => hy
  | m + 1 =>
    let ih := realRepeatedSq_congr hy m
    realMul_congr ih ih

private theorem cae_real_half_add_half (a : CauchyReal) :
    let h := realOfRat (inv (ratNatCast 2))
    realAdd (realMul a h) (realMul a h) ≈ᵣ a := fun k => by
  refine ⟨0, fun n _ => ?_⟩
  have h2_ne : (ratNatCast 2 : FieldLeanRat) ≠ 0 := by
    change ratNatCast (1 + 1) ≠ 0
    exact ratNatCast_ne_zero 1
  have h2_eq : (ratNatCast 2 : FieldLeanRat) = 1 + 1 := by
    rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_zero, zero_add]
  change ratAbs ((a.seq n * inv (ratNatCast 2) + a.seq n * inv (ratNatCast 2)) - a.seq n) ≤
    invSucc k
  have halg : a.seq n * inv (ratNatCast 2) + a.seq n * inv (ratNatCast 2) = a.seq n := by
    rw [← mul_add, ← mul_one (inv (ratNatCast 2)), mul_assoc, ← mul_add]
    rw [show inv (ratNatCast 2) + inv (ratNatCast 2) = (1 + 1) * inv (ratNatCast 2) by
      rw [add_mul, one_mul]]
    rw [← h2_eq, mul_inv_cancel h2_ne, mul_one]
  rw [halg, sub_self, ratAbs_zero]
  exact invSucc_nonneg k

/-- Algebraic scaling law for `realRepeatedSq ∘ realExp`:
    `(exp(x / 2^m))^(2^m) ≈ᵣ exp(x)`. -/
theorem realRepeatedSq_realExp : ∀ (m : Nat) (x : CauchyReal),
    realRepeatedSq (realExp (realMul x (realOfRat (inv (ratNatCast (2 ^ m)))))) m ≈ᵣ realExp x
  | 0, x => by
    apply realExp_congr
    have h1 : realOfRat (inv (ratNatCast (2 ^ 0))) ≈ᵣ realOne := fun k =>
      ⟨0, fun _ _ => by
        show ratAbs (inv (ratNatCast 1) - 1) ≤ invSucc k
        rw [ratNatCast_one, cr_inv_one, sub_self, ratAbs_zero]
        exact invSucc_nonneg k⟩
    exact realEquiv_trans (realMul_congr (realEquiv_refl x) h1) (realMul_one x)
  | m + 1, x => by
    let h := realOfRat (inv (ratNatCast 2))
    let xm := realMul x (realOfRat (inv (ratNatCast (2 ^ m))))
    have hsplit : realOfRat (inv (ratNatCast (2 ^ (m + 1)))) ≈ᵣ
        realMul (realOfRat (inv (ratNatCast (2 ^ m)))) h := fun k =>
      ⟨0, fun _ _ => by
        have hpm_ne : ratNatCast (2 ^ m) ≠ 0 := by
          have hp : 0 < 2 ^ m := by
            rw [← cae_natPow_two_eq_pow m]
            exact natPow_pos (Nat.succ_pos 1) m
          have hs : 2 ^ m = (2 ^ m - 1) + 1 := (za_sub_add_cancel hp).symm
          rw [hs]; exact ratNatCast_ne_zero _
        have h2_ne : (ratNatCast 2 : FieldLeanRat) ≠ 0 := by
          change ratNatCast (1 + 1) ≠ 0
          exact ratNatCast_ne_zero 1
        show ratAbs (inv (ratNatCast (2 ^ (m + 1))) -
          inv (ratNatCast (2 ^ m)) * inv (ratNatCast 2)) ≤ invSucc k
        have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := rfl
        rw [hpow, ratNatCast_mul, cr_inv_mul_inv hpm_ne h2_ne, sub_self, ratAbs_zero]
        exact invSucc_nonneg k⟩
    have harg : realMul x (realOfRat (inv (ratNatCast (2 ^ (m + 1))))) ≈ᵣ
        realMul xm h :=
      realEquiv_trans (realMul_congr (realEquiv_refl x) hsplit)
        (realEquiv_symm (realMul_assoc x _ h))
    have hdup : realMul (realExp (realMul x h)) (realExp (realMul x h)) ≈ᵣ realExp x :=
      realEquiv_trans (realEquiv_symm (realExp_add (realMul x h) (realMul x h)))
        (realExp_congr (cae_real_half_add_half x))
    have hreord : realRepeatedSq (realExp (realMul x (realOfRat (inv (ratNatCast (2 ^ (m + 1)))))))
        (m + 1) ≈ᵣ
        realMul (realExp (realMul x h)) (realExp (realMul x h)) := by
      have hm_eq := realRepeatedSq_realExp m (realMul x h)
      have hcomm : realMul x (realOfRat (inv (ratNatCast (2 ^ (m + 1))))) ≈ᵣ
          realMul (realMul x h) (realOfRat (inv (ratNatCast (2 ^ m)))) := by
        refine realEquiv_trans harg ?_
        exact realEquiv_trans (realMul_assoc x _ h)
          (realEquiv_trans (realMul_congr (realEquiv_refl x) (realMul_comm _ h))
            (realEquiv_symm (realMul_assoc x h _)))
      exact realMul_congr
        (realEquiv_trans (realRepeatedSq_congr (realExp_congr hcomm) m) hm_eq)
        (realEquiv_trans (realRepeatedSq_congr (realExp_congr hcomm) m) hm_eq)
    exact realEquiv_trans hreord hdup

/-- Range-reduced constructive real exponential: halves the argument `m = expHalvings (realBound x)`
    times so `|x / 2^m| ≤ 1`, evaluates `realExp` on the unit ball, and squares `m` times. -/
def realExpFast (x : CauchyReal) : CauchyReal :=
  let m := expHalvings (realBound x)
  realRepeatedSq (realExp (realMul x (realOfRat (inv (ratNatCast (2 ^ m)))))) m

/-- Constructive equivalence `realExpFast x ≈ᵣ realExp x` proved directly via `realExp_add`. -/
theorem realExpFast_equiv_realExp (x : CauchyReal) :
    realExpFast x ≈ᵣ realExp x :=
  realRepeatedSq_realExp (expHalvings (realBound x)) x

end CauchyRealTranscendentals

end AxiomaticCircuits

/-! ## Zero-Axiom Verification Audits -/

