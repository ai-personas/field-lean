import FieldLean.Algebra.OrderedAndFiniteFields
import FieldLean.Physics.CasimirLevitationAndEpSensors

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-! ## Section 1: Missing `OfNat F (nat_lit 3)` Instance for `[OrderedField F]` -/

instance {F : Type u} [OrderedField F] : OfNat F (nat_lit 3) where
  ofNat := (OrderedField.one + OrderedField.one) + OrderedField.one

theorem orderedField_three_eq {F : Type u} [OrderedField F] :
    (3 : F) = (1 : F) + 1 + 1 := rfl

theorem orderedField_three_pos {F : Type u} [OrderedField F] :
    (0 : F) < (3 : F) := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h12 : (1 : F) < 1 + 1 := by
    have h := OrderedField.add_lt_add_left h01 (1 : F)
    rw [add_zero] at h
    exact h
  have h02 : (0 : F) < 2 := OrderedField.lt_trans h01 h12
  have h23 : (2 : F) < 2 + 1 := by
    have h := OrderedField.add_lt_add_left h01 (2 : F)
    rw [add_zero] at h
    exact h
  exact OrderedField.lt_trans h02 h23

theorem orderedField_three_ne_zero {F : Type u} [OrderedField F] :
    (3 : F) ≠ 0 :=
  ne_of_gt orderedField_three_pos

/-! ## Section 2: Zero-Axiom `Nat` Helpers -/

private theorem fl_nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c :=
  calc (a + b) * c
    _ = c * (a + b) := Nat.mul_comm (a + b) c
    _ = c * a + c * b := Nat.mul_add c a b
    _ = a * c + c * b := by rw [Nat.mul_comm c a]
    _ = a * c + b * c := by rw [Nat.mul_comm c b]

private theorem fl_nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih =>
    rw [Nat.succ_mul, fl_nat_add_mul, ih, Nat.succ_mul]

private theorem fl_nat_add_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem fl_nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  apply fl_nat_add_left_cancel (a := c)
  rw [Nat.add_comm c a, h, Nat.add_comm b c]

private theorem fl_nat_eq_zero_of_add_eq_zero {a b : Nat} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  cases a with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨rfl, h⟩
  | succ a =>
    rw [Nat.succ_add] at h
    exact nomatch h

private theorem fl_nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact nomatch ha
  | succ a =>
    cases b with
    | zero => exact nomatch hb
    | succ b =>
      rw [Nat.mul_succ]
      exact Nat.succ_pos _

private theorem fl_nat_eq_zero_of_mul_eq_zero {a b : Nat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ a =>
    cases b with
    | zero => exact Or.inr rfl
    | succ b =>
      rw [Nat.mul_succ] at h
      exact nomatch h

private theorem fl_nat_mul_left_cancel {a b c : Nat} (ha : 0 < a) (h : a * b = a * c) : b = c := by
  induction b generalizing c with
  | zero =>
    rw [Nat.mul_zero] at h
    cases fl_nat_eq_zero_of_mul_eq_zero h.symm with
    | inl h0 =>
      rw [h0] at ha
      exact nomatch ha
    | inr hc => exact hc.symm
  | succ b ih =>
    cases c with
    | zero =>
      rw [Nat.mul_zero] at h
      cases fl_nat_eq_zero_of_mul_eq_zero h with
      | inl h0 =>
        rw [h0] at ha
        exact nomatch ha
      | inr hb => exact nomatch hb
    | succ c =>
      rw [Nat.mul_succ, Nat.mul_succ] at h
      have h' : a * b = a * c := fl_nat_add_right_cancel h
      exact congrArg Nat.succ (ih h')

private theorem fl_nat_mul_right_cancel {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  apply fl_nat_mul_left_cancel hc
  rw [Nat.mul_comm c a, h, Nat.mul_comm b c]

private theorem fl_nat_succ_sub_succ (a b : Nat) : Nat.succ a - Nat.succ b = a - b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    change Nat.pred (Nat.succ a - Nat.succ b) = Nat.pred (a - b)
    rw [ih a]

private theorem fl_nat_add_sub_cancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    change Nat.succ (a + b) - Nat.succ b = a
    rw [fl_nat_succ_sub_succ]
    exact ih

private theorem fl_nat_add_sub_cancel_left (a b : Nat) : (a + b) - a = b := by
  rw [Nat.add_comm]
  exact fl_nat_add_sub_cancel b a

private theorem fl_nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero =>
    rw [Nat.add_zero]
    rfl
  | succ b ih =>
    cases a with
    | zero => exact nomatch h
    | succ a =>
      rw [fl_nat_succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem fl_nat_le_of_sub_eq_zero {a b : Nat} (h : a - b = 0) : a ≤ b := by
  induction b generalizing a with
  | zero =>
    change a = 0 at h
    rw [h]
    exact Nat.le_refl 0
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      change Nat.succ a - Nat.succ b = 0 at h
      rw [fl_nat_succ_sub_succ] at h
      exact Nat.succ_le_succ (ih h)

private theorem fl_nat_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  induction c with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add]
    exact h
  | succ c ih =>
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_le_succ ih

private theorem fl_nat_lt_of_add_lt_add_left {a b c : Nat} (h : c + a < c + b) : a < b := by
  induction c with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ c ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem fl_nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  apply fl_nat_lt_of_add_lt_add_left (c := c)
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact h

private theorem fl_nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact fl_nat_add_lt_add_left h c

private theorem fl_nat_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  induction c with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ c ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem fl_nat_mul_lt_mul_of_pos_left {a b c : Nat} (ha : 0 < a) (h : b < c) :
    a * b < a * c := by
  cases a with
  | zero => exact nomatch ha
  | succ a =>
    clear ha
    induction a with
    | zero =>
      rw [Nat.one_mul, Nat.one_mul]
      exact h
    | succ a ih =>
      calc ((a + 1) + 1) * b
        _ = (a + 1) * b + b := Nat.succ_mul (a + 1) b
        _ < (a + 1) * c + b := fl_nat_add_lt_add_right ih b
        _ < (a + 1) * c + c := fl_nat_add_lt_add_left h ((a + 1) * c)
        _ = ((a + 1) + 1) * c := (Nat.succ_mul (a + 1) c).symm

private theorem fl_nat_mul_lt_mul_of_pos_right {a b c : Nat} (hc : 0 < c) (h : a < b) :
    a * c < b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact fl_nat_mul_lt_mul_of_pos_left hc h

private theorem fl_nat_lt_of_mul_lt_mul_right {a b c : Nat} (hc : 0 < c) (h : a * c < b * c) :
    a < b := by
  cases Nat.lt_or_ge a b with
  | inl hab => exact hab
  | inr hba =>
    cases Nat.eq_or_lt_of_le hba with
    | inl heq =>
      rw [heq] at h
      exact False.elim (Nat.lt_irrefl _ h)
    | inr hlt =>
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans h (fl_nat_mul_lt_mul_of_pos_right hc hlt)))

private theorem fl_nat_add_add_add_comm (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d)
    _ = a + (b + (c + d)) := Nat.add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [Nat.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [Nat.add_comm b c]
    _ = a + (c + (b + d)) := by rw [Nat.add_assoc c b d]
    _ = (a + c) + (b + d) := (Nat.add_assoc a c (b + d)).symm

private theorem fl_nat_eq_of_le_of_add_eq {a b k : Nat} (h : a + k = b) : a ≤ b := by
  induction k generalizing b with
  | zero =>
    rw [Nat.add_zero] at h
    rw [h]
    exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.add_succ] at h
    rw [← h]
    exact Nat.le_trans (ih rfl) (Nat.le_succ _)

private theorem fl_nat_le_of_dvd {d n : Nat} (hn : 0 < n) (h : d ∣ n) : d ≤ n := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero =>
    rw [Nat.mul_zero] at hk
    rw [hk] at hn
    exact nomatch hn
  | succ k =>
    rw [Nat.mul_succ] at hk
    rw [hk, Nat.add_comm]
    exact fl_nat_eq_of_le_of_add_eq rfl

private theorem fl_nat_dvd_antisymm {a b : Nat} (hab : a ∣ b) (hba : b ∣ a) : a = b := by
  cases a with
  | zero =>
    rcases hab with ⟨k, hk⟩
    rw [Nat.zero_mul] at hk
    exact hk.symm
  | succ a =>
    cases b with
    | zero =>
      rcases hba with ⟨k, hk⟩
      rw [Nat.zero_mul] at hk
      exact hk
    | succ b =>
      exact Nat.le_antisymm (fl_nat_le_of_dvd (Nat.succ_pos b) hab)
                            (fl_nat_le_of_dvd (Nat.succ_pos a) hba)

private theorem fl_nat_dvd_mul_right (d a b : Nat) (h : d ∣ a) : d ∣ a * b := by
  rcases h with ⟨k, hk⟩
  exact ⟨k * b, by rw [hk, fl_nat_mul_assoc]⟩

private theorem fl_nat_dvd_mul_left (d a b : Nat) (h : d ∣ b) : d ∣ a * b := by
  rw [Nat.mul_comm a b]
  exact fl_nat_dvd_mul_right d b a h

private theorem fl_nat_dvd_add {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b := by
  rcases ha with ⟨k1, hk1⟩
  rcases hb with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by rw [hk1, hk2, Nat.mul_add]⟩

private theorem fl_nat_dvd_of_dvd_add_left {d a b : Nat} (ha : d ∣ a) (hab : d ∣ a + b) : d ∣ b := by
  rcases ha with ⟨k1, hk1⟩
  rcases hab with ⟨k2, hk2⟩
  have hle : d * k1 ≤ d * k2 := by
    rw [← hk1, ← hk2]
    exact fl_nat_eq_of_le_of_add_eq rfl
  cases d with
  | zero =>
    rw [Nat.zero_mul] at hk1 hk2
    rw [hk1, Nat.zero_add] at hk2
    exact ⟨0, by rw [hk2, Nat.zero_mul]⟩
  | succ d =>
    have hk_le : k1 ≤ k2 := by
      cases Nat.lt_or_ge k2 k1 with
      | inr h => exact h
      | inl hlt =>
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
          (fl_nat_mul_lt_mul_of_pos_left (Nat.succ_pos d) hlt) hle))
    refine ⟨k2 - k1, ?_⟩
    apply fl_nat_add_left_cancel (a := (d + 1) * k1)
    rw [← Nat.mul_add, Nat.add_comm k1 (k2 - k1), fl_nat_sub_add_cancel hk_le, ← hk2, hk1]

private theorem fl_nat_le_add_right (a b : Nat) : a ≤ a + b :=
  fl_nat_eq_of_le_of_add_eq (a := a) (b := a + b) (k := b) rfl

private theorem fl_nat_mul_le_mul_left (d : Nat) {a b : Nat} (h : a ≤ b) : d * a ≤ d * b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.mul_succ]
    exact Nat.le_trans ih (fl_nat_le_add_right _ _)

private theorem fl_nat_div_add_mod_aux : ∀ (bound x y : Nat), x < bound →
    y * (x / y) + x % y = x := by
  intro bound
  induction bound with
  | zero =>
    intro x y hx
    exact nomatch hx
  | succ bound ih =>
    intro x y hx
    rw [Nat.div_eq x y, Nat.mod_eq x y]
    by_cases hcond : 0 < y ∧ y ≤ x
    · rw [if_pos hcond, if_pos hcond]
      have hsub_lt : x - y < bound := by
        have h1 : x - y < x := by
          cases y with
          | zero => exact nomatch hcond.1
          | succ y' =>
            have heq : (x - (y' + 1)) + (y' + 1) = x := fl_nat_sub_add_cancel hcond.2
            have hlt : x - (y' + 1) < (x - (y' + 1)) + (y' + 1) := by
              rw [Nat.add_succ]
              exact Nat.succ_le_succ (fl_nat_le_add_right (x - (y' + 1)) y')
            rw [heq] at hlt
            exact hlt
        exact Nat.lt_of_lt_of_le h1 (Nat.le_of_succ_le_succ hx)
      have hih := ih (x - y) y hsub_lt
      calc y * ((x - y) / y + 1) + (x - y) % y
        _ = (y * ((x - y) / y) + y) + (x - y) % y := by
          rw [Nat.mul_add, Nat.mul_one]
        _ = (y * ((x - y) / y) + (x - y) % y) + y := by
          rw [Nat.add_assoc, Nat.add_comm y ((x - y) % y), ← Nat.add_assoc]
        _ = (x - y) + y := by rw [hih]
        _ = x := fl_nat_sub_add_cancel hcond.2
    · rw [if_neg hcond, if_neg hcond, Nat.mul_zero, Nat.zero_add]

private theorem fl_nat_div_add_mod (x y : Nat) : y * (x / y) + x % y = x :=
  fl_nat_div_add_mod_aux (x + 1) x y (Nat.lt_succ_self x)

private theorem fl_nat_div_mul_cancel {d n : Nat} (hd : 0 < d) (h : d ∣ n) :
    d * (n / d) = n := by
  rcases h with ⟨k, hk⟩
  have hsum : d * (n / d) + n % d = d * k := by
    rw [fl_nat_div_add_mod n d, hk]
  have hlt : n % d < d := Nat.mod_lt n hd
  have hmod : n % d = 0 := by
    cases Nat.lt_or_ge (n / d) k with
    | inl hlt_q =>
      have h1 : d * (n / d) + d ≤ d * k := by
        rw [← Nat.mul_succ]
        exact fl_nat_mul_le_mul_left d hlt_q
      have h2 : d * (n / d) + n % d < d * (n / d) + d := fl_nat_add_lt_add_left hlt _
      rw [hsum] at h2
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h1))
    | inr hge_q =>
      have h1 : d * k ≤ d * (n / d) := fl_nat_mul_le_mul_left d hge_q
      have h2 : d * (n / d) ≤ d * k := by
        rw [← hsum]
        exact fl_nat_le_add_right _ _
      have heq_mul : d * (n / d) = d * k := Nat.le_antisymm h2 h1
      rw [heq_mul] at hsum
      exact fl_nat_add_left_cancel (by rw [hsum, Nat.add_zero])
  have hsum' := fl_nat_div_add_mod n d
  rw [hmod, Nat.add_zero] at hsum'
  exact hsum'

private theorem fl_nat_div_pos_of_dvd {d n : Nat} (hd : 0 < d) (hn : 0 < n) (h : d ∣ n) :
    0 < n / d := by
  have hmul := fl_nat_div_mul_cancel hd h
  cases hq : n / d with
  | zero =>
    rw [hq, Nat.mul_zero] at hmul
    rw [← hmul] at hn
    exact nomatch hn
  | succ q =>
    exact Nat.succ_pos q

/-! ## Section 3: Zero-Axiom `Int` Helpers (via `Int.subNatNat`) -/

private theorem fl_nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => rfl
    | succ a => exact nomatch h
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_sub _
    | succ a =>
      change Nat.succ a - Nat.succ b = 0
      rw [fl_nat_succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem fl_int_subNatNat_eq_iff (a b c d : Nat) :
    Int.subNatNat a b = Int.subNatNat c d ↔ a + d = c + b := by
  unfold Int.subNatNat
  cases h1 : b - a with
  | zero =>
    have hab : b ≤ a := fl_nat_le_of_sub_eq_zero h1
    have ha_eq : a = (a - b) + b := (fl_nat_sub_add_cancel hab).symm
    cases h2 : d - c with
    | zero =>
      have hcd : d ≤ c := fl_nat_le_of_sub_eq_zero h2
      have hc_eq : c = (c - d) + d := (fl_nat_sub_add_cancel hcd).symm
      constructor
      · intro heq
        have hsub : a - b = c - d := Int.ofNat.inj heq
        calc a + d
          _ = ((a - b) + b) + d := by rw [← ha_eq]
          _ = ((c - d) + b) + d := by rw [hsub]
          _ = ((c - d) + d) + b := by rw [Nat.add_assoc, Nat.add_comm b d, ← Nat.add_assoc]
          _ = c + b := by rw [← hc_eq]
      · intro heq
        apply congrArg Int.ofNat
        apply fl_nat_add_right_cancel (c := b + d)
        calc (a - b) + (b + d)
          _ = ((a - b) + b) + d := (Nat.add_assoc _ _ _).symm
          _ = a + d := by rw [← ha_eq]
          _ = c + b := heq
          _ = ((c - d) + d) + b := by rw [← hc_eq]
          _ = (c - d) + (b + d) := by rw [Nat.add_assoc, Nat.add_comm d b]
    | succ k2 =>
      have hlt2 : c < d := by
        cases Nat.lt_or_ge c d with
        | inl h => exact h
        | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h2; exact nomatch h2
      have hd_eq : d = c + (k2 + 1) := by
        have := fl_nat_sub_add_cancel (Nat.le_of_lt hlt2)
        rw [h2, Nat.add_comm] at this
        exact this.symm
      constructor
      · intro heq; exact nomatch heq
      · intro heq
        have hzero : (a - b) + (k2 + 1) = 0 := by
          apply fl_nat_add_left_cancel (a := c + b)
          rw [Nat.add_zero]
          calc (c + b) + ((a - b) + (k2 + 1))
            _ = (c + (a - b)) + (b + (k2 + 1)) := fl_nat_add_add_add_comm c b (a - b) (k2 + 1)
            _ = ((a - b) + c) + (b + (k2 + 1)) := by rw [Nat.add_comm c (a - b)]
            _ = ((a - b) + b) + (c + (k2 + 1)) := by
              rw [fl_nat_add_add_add_comm (a - b) c b (k2 + 1),
                  fl_nat_add_add_add_comm (a - b) b c (k2 + 1)]
            _ = a + d := by rw [← ha_eq, ← hd_eq]
            _ = c + b := heq
        exact nomatch (fl_nat_eq_zero_of_add_eq_zero hzero).2
  | succ k1 =>
    have hlt1 : a < b := by
      cases Nat.lt_or_ge a b with
      | inl h => exact h
      | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h1; exact nomatch h1
    have hb_eq : b = a + (k1 + 1) := by
      have : (b - a) + a = b := fl_nat_sub_add_cancel (Nat.le_of_lt hlt1)
      rw [h1, Nat.add_comm] at this
      exact this.symm
    cases h2 : d - c with
    | zero =>
      have hcd : d ≤ c := fl_nat_le_of_sub_eq_zero h2
      have hc_eq : c = (c - d) + d := (fl_nat_sub_add_cancel hcd).symm
      constructor
      · intro heq; exact nomatch heq
      · intro heq
        have hzero : (c - d) + (k1 + 1) = 0 := by
          apply fl_nat_add_left_cancel (a := a + d)
          rw [Nat.add_zero]
          calc (a + d) + ((c - d) + (k1 + 1))
            _ = (a + (c - d)) + (d + (k1 + 1)) := fl_nat_add_add_add_comm a d (c - d) (k1 + 1)
            _ = ((c - d) + a) + (d + (k1 + 1)) := by rw [Nat.add_comm a (c - d)]
            _ = ((c - d) + d) + (a + (k1 + 1)) := by
              rw [fl_nat_add_add_add_comm (c - d) a d (k1 + 1),
                  fl_nat_add_add_add_comm (c - d) d a (k1 + 1)]
            _ = c + b := by rw [← hc_eq, ← hb_eq]
            _ = a + d := heq.symm
        exact nomatch (fl_nat_eq_zero_of_add_eq_zero hzero).2
    | succ k2 =>
      have hlt2 : c < d := by
        cases Nat.lt_or_ge c d with
        | inl h => exact h
        | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h2; exact nomatch h2
      have hd_eq : d = c + (k2 + 1) := by
        have : (d - c) + c = d := fl_nat_sub_add_cancel (Nat.le_of_lt hlt2)
        rw [h2, Nat.add_comm] at this
        exact this.symm
      constructor
      · intro heq
        have hk : k1 = k2 := Int.negSucc.inj heq
        rw [hb_eq, hd_eq, hk]
        calc a + (c + (k2 + 1))
          _ = (a + c) + (k2 + 1) := (Nat.add_assoc a c (k2 + 1)).symm
          _ = (c + a) + (k2 + 1) := by rw [Nat.add_comm a c]
          _ = c + (a + (k2 + 1)) := Nat.add_assoc c a (k2 + 1)
      · intro heq
        rw [hb_eq, hd_eq] at heq
        have heq' : (a + c) + (k2 + 1) = (a + c) + (k1 + 1) := by
          calc (a + c) + (k2 + 1)
            _ = a + (c + (k2 + 1)) := Nat.add_assoc a c (k2 + 1)
            _ = c + (a + (k1 + 1)) := heq
            _ = (c + a) + (k1 + 1) := (Nat.add_assoc c a (k1 + 1)).symm
            _ = (a + c) + (k1 + 1) := by rw [Nat.add_comm c a]
        have hk : k2 = k1 := Nat.succ.inj (fl_nat_add_left_cancel heq')
        rw [hk]

private theorem fl_int_subNatNat_zero_right (n : Nat) : Int.subNatNat n 0 = Int.ofNat n := by
  unfold Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem fl_int_subNatNat_self (a : Nat) : Int.subNatNat a a = 0 := by
  unfold Int.subNatNat
  rw [Nat.sub_self]
  rfl

private theorem fl_int_subNatNat_of_add_eq (a b c d : Nat) (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d :=
  (fl_int_subNatNat_eq_iff a b c d).mpr h

private theorem fl_int_eq_subNatNat (z : Int) : ∃ a b : Nat, z = Int.subNatNat a b := by
  cases z with
  | ofNat n => exact ⟨n, 0, (fl_int_subNatNat_zero_right n).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

private theorem fl_int_subNatNat_add (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  unfold Int.subNatNat
  cases h1 : b - a with
  | zero =>
    have hab : b ≤ a := fl_nat_le_of_sub_eq_zero h1
    have ha_eq : a = (a - b) + b := (fl_nat_sub_add_cancel hab).symm
    cases h2 : d - c with
    | zero =>
      have hcd : d ≤ c := fl_nat_le_of_sub_eq_zero h2
      have hc_eq : c = (c - d) + d := (fl_nat_sub_add_cancel hcd).symm
      change Int.ofNat ((a - b) + (c - d)) = Int.subNatNat (a + c) (b + d)
      rw [← fl_int_subNatNat_zero_right]
      apply fl_int_subNatNat_of_add_eq
      rw [Nat.add_zero]
      calc ((a - b) + (c - d)) + (b + d)
        _ = ((a - b) + b) + ((c - d) + d) := fl_nat_add_add_add_comm _ _ _ _
        _ = a + c := by rw [← ha_eq, ← hc_eq]
    | succ k2 =>
      have hlt2 : c < d := by
        cases Nat.lt_or_ge c d with
        | inl h => exact h
        | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h2; exact nomatch h2
      have hd_eq : d = c + (k2 + 1) := by
        have := fl_nat_sub_add_cancel (Nat.le_of_lt hlt2)
        rw [h2, Nat.add_comm] at this
        exact this.symm
      change Int.subNatNat (a - b) (k2 + 1) = Int.subNatNat (a + c) (b + d)
      apply fl_int_subNatNat_of_add_eq
      calc (a - b) + (b + d)
        _ = (a - b) + (b + (c + (k2 + 1))) := by rw [hd_eq]
        _ = ((a - b) + b) + (c + (k2 + 1)) := (Nat.add_assoc _ _ _).symm
        _ = a + (c + (k2 + 1)) := by rw [← ha_eq]
        _ = (a + c) + (k2 + 1) := (Nat.add_assoc _ _ _).symm
  | succ k1 =>
    have hlt1 : a < b := by
      cases Nat.lt_or_ge a b with
      | inl h => exact h
      | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h1; exact nomatch h1
    have hb_eq : b = a + (k1 + 1) := by
      have := fl_nat_sub_add_cancel (Nat.le_of_lt hlt1)
      rw [h1, Nat.add_comm] at this
      exact this.symm
    cases h2 : d - c with
    | zero =>
      have hcd : d ≤ c := fl_nat_le_of_sub_eq_zero h2
      have hc_eq : c = (c - d) + d := (fl_nat_sub_add_cancel hcd).symm
      change Int.subNatNat (c - d) (k1 + 1) = Int.subNatNat (a + c) (b + d)
      apply fl_int_subNatNat_of_add_eq
      calc (c - d) + (b + d)
        _ = (c - d) + ((a + (k1 + 1)) + d) := by rw [hb_eq]
        _ = (c - d) + (d + (a + (k1 + 1))) := by rw [Nat.add_comm (a + (k1 + 1)) d]
        _ = ((c - d) + d) + (a + (k1 + 1)) := (Nat.add_assoc _ _ _).symm
        _ = c + (a + (k1 + 1)) := by rw [← hc_eq]
        _ = (c + a) + (k1 + 1) := (Nat.add_assoc _ _ _).symm
        _ = (a + c) + (k1 + 1) := by rw [Nat.add_comm c a]
    | succ k2 =>
      have hlt2 : c < d := by
        cases Nat.lt_or_ge c d with
        | inl h => exact h
        | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h2; exact nomatch h2
      have hd_eq : d = c + (k2 + 1) := by
        have := fl_nat_sub_add_cancel (Nat.le_of_lt hlt2)
        rw [h2, Nat.add_comm] at this
        exact this.symm
      change Int.negSucc (k1 + k2 + 1) = Int.subNatNat (a + c) (b + d)
      have heq_neg : Int.negSucc (k1 + k2 + 1) = Int.subNatNat 0 ((k1 + 1) + (k2 + 1)) := by
        unfold Int.subNatNat
        have h : (k1 + 1) + (k2 + 1) = (k1 + k2 + 1) + 1 := by
          calc (k1 + 1) + (k2 + 1)
            _ = k1 + (1 + (k2 + 1)) := Nat.add_assoc k1 1 (k2 + 1)
            _ = k1 + ((k2 + 1) + 1) := by rw [Nat.add_comm 1 (k2 + 1)]
            _ = (k1 + (k2 + 1)) + 1 := (Nat.add_assoc k1 (k2 + 1) 1).symm
            _ = (k1 + k2 + 1) + 1 := by rw [Nat.add_assoc k1 k2 1]
        rw [h]
        rfl
      rw [heq_neg]
      apply fl_int_subNatNat_of_add_eq
      rw [Nat.zero_add, hb_eq, hd_eq]
      exact fl_nat_add_add_add_comm a (k1 + 1) c (k2 + 1)

private theorem fl_int_subNatNat_neg (a b : Nat) :
    -Int.subNatNat a b = Int.subNatNat b a := by
  unfold Int.subNatNat
  cases h1 : b - a with
  | zero =>
    have hab : b ≤ a := fl_nat_le_of_sub_eq_zero h1
    cases h2 : a - b with
    | zero =>
      change -(Int.ofNat 0) = Int.ofNat 0
      rfl
    | succ k =>
      change -(Int.ofNat (k + 1)) = Int.negSucc k
      rfl
  | succ k =>
    have hlt : a < b := by
      cases Nat.lt_or_ge a b with
      | inl h => exact h
      | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h1; exact nomatch h1
    have h2 : a - b = 0 := fl_nat_sub_eq_zero_of_le (Nat.le_of_lt hlt)
    rw [h2]
    change -(Int.negSucc k) = Int.ofNat (k + 1)
    rfl

private theorem fl_int_subNatNat_mul (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  unfold Int.subNatNat
  cases h1 : b - a with
  | zero =>
    have hab : b ≤ a := fl_nat_le_of_sub_eq_zero h1
    have ha_eq : a = (a - b) + b := (fl_nat_sub_add_cancel hab).symm
    cases h2 : d - c with
    | zero =>
      have hcd : d ≤ c := fl_nat_le_of_sub_eq_zero h2
      have hc_eq : c = (c - d) + d := (fl_nat_sub_add_cancel hcd).symm
      change Int.ofNat ((a - b) * (c - d)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [← fl_int_subNatNat_zero_right]
      apply fl_int_subNatNat_of_add_eq
      rw [Nat.add_zero]
      have hmul_eq : ∀ p q : Nat,
          p * q + (((p + b) * d) + b * (q + d)) = (p + b) * (q + d) + b * d := by
        intro p q
        rw [fl_nat_add_mul p b (q + d), Nat.mul_add p q d, Nat.mul_add b q d, fl_nat_add_mul p b d]
        calc p * q + ((p * d + b * d) + (b * q + b * d))
          _ = (p * q + p * d) + (b * d + (b * q + b * d)) := by
            rw [Nat.add_assoc (p * d) (b * d) (b * q + b * d),
                ← Nat.add_assoc (p * q) (p * d) _]
          _ = ((p * q + p * d) + (b * q + b * d)) + b * d := by
            rw [Nat.add_comm (b * d) (b * q + b * d),
                ← Nat.add_assoc (p * q + p * d) (b * q + b * d) (b * d)]
      calc (a - b) * (c - d) + (a * d + b * c)
        _ = (a - b) * (c - d) + (((a - b) + b) * d + b * ((c - d) + d)) := by
          rw [← ha_eq, ← hc_eq]
        _ = ((a - b) + b) * ((c - d) + d) + b * d := hmul_eq (a - b) (c - d)
        _ = a * c + b * d := by rw [← ha_eq, ← hc_eq]
    | succ k2 =>
      have hlt2 : c < d := by
        cases Nat.lt_or_ge c d with
        | inl h => exact h
        | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h2; exact nomatch h2
      have hd_eq : d = c + (k2 + 1) := by
        have := fl_nat_sub_add_cancel (Nat.le_of_lt hlt2)
        rw [h2, Nat.add_comm] at this
        exact this.symm
      change Int.negOfNat ((a - b) * (k2 + 1)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      have hneg : Int.negOfNat ((a - b) * (k2 + 1)) = Int.subNatNat 0 ((a - b) * (k2 + 1)) := by
        unfold Int.negOfNat Int.subNatNat
        cases (a - b) * (k2 + 1) with
        | zero => rfl
        | succ m => rfl
      rw [hneg]
      apply fl_int_subNatNat_of_add_eq
      rw [Nat.zero_add]
      have hmul_eq : ∀ p q : Nat,
          (p + b) * c + b * (c + q) + p * q = (p + b) * (c + q) + b * c := by
        intro p q
        rw [fl_nat_add_mul p b (c + q), Nat.mul_add p c q, Nat.mul_add b c q, fl_nat_add_mul p b c]
        calc (p * c + b * c) + (b * c + b * q) + p * q
          _ = ((p * c + b * c) + (b * c + b * q)) + p * q := rfl
          _ = ((p * c + b * c) + (p * q + b * q)) + b * c := by
            rw [Nat.add_assoc (p * c + b * c) (b * c + b * q) (p * q),
                Nat.add_assoc (b * c) (b * q) (p * q),
                Nat.add_comm (b * c) (b * q + p * q),
                ← Nat.add_assoc (p * c + b * c) (b * q + p * q) (b * c),
                Nat.add_comm (b * q) (p * q)]
          _ = ((p * c + p * q) + (b * c + b * q)) + b * c := by
            rw [fl_nat_add_add_add_comm (p * c) (b * c) (p * q) (b * q)]
      symm
      calc (a * c + b * d) + (a - b) * (k2 + 1)
        _ = ((a - b) + b) * c + b * (c + (k2 + 1)) + (a - b) * (k2 + 1) := by
          rw [← ha_eq, ← hd_eq]
        _ = ((a - b) + b) * (c + (k2 + 1)) + b * c := hmul_eq (a - b) (k2 + 1)
        _ = a * d + b * c := by rw [← ha_eq, ← hd_eq]
  | succ k1 =>
    have hlt1 : a < b := by
      cases Nat.lt_or_ge a b with
      | inl h => exact h
      | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h1; exact nomatch h1
    have hb_eq : b = a + (k1 + 1) := by
      have := fl_nat_sub_add_cancel (Nat.le_of_lt hlt1)
      rw [h1, Nat.add_comm] at this
      exact this.symm
    cases h2 : d - c with
    | zero =>
      have hcd : d ≤ c := fl_nat_le_of_sub_eq_zero h2
      have hc_eq : c = (c - d) + d := (fl_nat_sub_add_cancel hcd).symm
      change Int.negOfNat ((k1 + 1) * (c - d)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      have hneg : Int.negOfNat ((k1 + 1) * (c - d)) = Int.subNatNat 0 ((k1 + 1) * (c - d)) := by
        unfold Int.negOfNat Int.subNatNat
        cases (k1 + 1) * (c - d) with
        | zero => rfl
        | succ m => rfl
      rw [hneg]
      apply fl_int_subNatNat_of_add_eq
      rw [Nat.zero_add]
      have hmul_eq : ∀ p q : Nat,
          a * (q + d) + (a + p) * d + p * q = a * d + (a + p) * (q + d) := by
        intro p q
        rw [Nat.mul_add a q d, fl_nat_add_mul a p d, fl_nat_add_mul a p (q + d), Nat.mul_add a q d, Nat.mul_add p q d]
        calc (a * q + a * d) + (a * d + p * d) + p * q
          _ = ((a * q + a * d) + (p * d + a * d)) + p * q := by
            rw [Nat.add_comm (a * d) (p * d)]
          _ = ((a * q + a * d) + (p * q + p * d)) + a * d := by
            rw [Nat.add_assoc (a * q + a * d) (p * d + a * d) (p * q),
                Nat.add_assoc (p * d) (a * d) (p * q),
                Nat.add_comm (a * d) (p * q),
                ← Nat.add_assoc (p * d) (p * q) (a * d),
                Nat.add_comm (p * d) (p * q),
                ← Nat.add_assoc (a * q + a * d) (p * q + p * d) (a * d)]
          _ = a * d + ((a * q + a * d) + (p * q + p * d)) := Nat.add_comm _ _
      symm
      calc (a * c + b * d) + (k1 + 1) * (c - d)
        _ = a * ((c - d) + d) + (a + (k1 + 1)) * d + (k1 + 1) * (c - d) := by
          rw [← hc_eq, ← hb_eq]
        _ = a * d + (a + (k1 + 1)) * ((c - d) + d) := hmul_eq (k1 + 1) (c - d)
        _ = a * d + b * c := by rw [← hc_eq, ← hb_eq]
    | succ k2 =>
      have hlt2 : c < d := by
        cases Nat.lt_or_ge c d with
        | inl h => exact h
        | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h2; exact nomatch h2
      have hd_eq : d = c + (k2 + 1) := by
        have := fl_nat_sub_add_cancel (Nat.le_of_lt hlt2)
        rw [h2, Nat.add_comm] at this
        exact this.symm
      change Int.ofNat ((k1 + 1) * (k2 + 1)) = Int.subNatNat (a * c + b * d) (a * d + b * c)
      rw [← fl_int_subNatNat_zero_right]
      apply fl_int_subNatNat_of_add_eq
      rw [Nat.add_zero]
      have hmul_eq : ∀ p q : Nat,
          p * q + (a * (c + q) + (a + p) * c) = a * c + (a + p) * (c + q) := by
        intro p q
        rw [Nat.mul_add a c q, fl_nat_add_mul a p c, fl_nat_add_mul a p (c + q), Nat.mul_add a c q, Nat.mul_add p c q]
        calc p * q + ((a * c + a * q) + (a * c + p * c))
          _ = ((a * c + a * q) + (a * c + p * c)) + p * q := Nat.add_comm _ _
          _ = ((a * c + a * c) + (a * q + p * c)) + p * q := by
            rw [fl_nat_add_add_add_comm (a * c) (a * q) (a * c) (p * c)]
          _ = (a * c + a * c) + ((a * q + p * c) + p * q) := Nat.add_assoc _ _ _
          _ = a * c + (a * c + ((a * q + p * c) + p * q)) := Nat.add_assoc _ _ _
          _ = a * c + ((a * c + a * q) + (p * c + p * q)) := by
            rw [Nat.add_assoc (a * q) (p * c) (p * q),
                ← Nat.add_assoc (a * c) (a * q) (p * c + p * q)]
      calc (k1 + 1) * (k2 + 1) + (a * d + b * c)
        _ = (k1 + 1) * (k2 + 1) + (a * (c + (k2 + 1)) + (a + (k1 + 1)) * c) := by
          rw [← hb_eq, ← hd_eq]
        _ = a * c + (a + (k1 + 1)) * (c + (k2 + 1)) := hmul_eq (k1 + 1) (k2 + 1)
        _ = a * c + b * d := by rw [← hb_eq, ← hd_eq]

private theorem fl_int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rcases fl_int_eq_subNatNat y with ⟨c, d, rfl⟩
  rcases fl_int_eq_subNatNat z with ⟨e, f, rfl⟩
  rw [fl_int_subNatNat_add, fl_int_subNatNat_add, fl_int_subNatNat_add, fl_int_subNatNat_add,
      Nat.add_assoc, Nat.add_assoc]

private theorem fl_int_add_comm (x y : Int) : x + y = y + x := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rcases fl_int_eq_subNatNat y with ⟨c, d, rfl⟩
  rw [fl_int_subNatNat_add, fl_int_subNatNat_add, Nat.add_comm a c, Nat.add_comm b d]

private theorem fl_int_zero_add (x : Int) : 0 + x = x := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  change Int.subNatNat 0 0 + Int.subNatNat a b = Int.subNatNat a b
  rw [fl_int_subNatNat_add, Nat.zero_add, Nat.zero_add]

private theorem fl_int_add_zero (x : Int) : x + 0 = x := by
  rw [fl_int_add_comm, fl_int_zero_add]

private theorem fl_int_neg_add_cancel (x : Int) : (-x) + x = 0 := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rw [fl_int_subNatNat_neg, fl_int_subNatNat_add, Nat.add_comm b a]
  exact fl_int_subNatNat_self (a + b)

private theorem fl_int_add_neg_cancel (x : Int) : x + (-x) = 0 := by
  rw [fl_int_add_comm, fl_int_neg_add_cancel]

private theorem fl_int_mul_comm (x y : Int) : x * y = y * x := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rcases fl_int_eq_subNatNat y with ⟨c, d, rfl⟩
  rw [fl_int_subNatNat_mul, fl_int_subNatNat_mul,
      Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c,
      Nat.add_comm (d * a) (c * b)]

private theorem fl_int_mul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rcases fl_int_eq_subNatNat y with ⟨c, d, rfl⟩
  rcases fl_int_eq_subNatNat z with ⟨e, f, rfl⟩
  rw [fl_int_subNatNat_mul, fl_int_subNatNat_mul, fl_int_subNatNat_mul, fl_int_subNatNat_mul]
  apply fl_int_subNatNat_of_add_eq
  rw [fl_nat_add_mul, fl_nat_add_mul, fl_nat_add_mul, fl_nat_add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      fl_nat_mul_assoc, fl_nat_mul_assoc, fl_nat_mul_assoc, fl_nat_mul_assoc,
      fl_nat_mul_assoc, fl_nat_mul_assoc, fl_nat_mul_assoc, fl_nat_mul_assoc]
  generalize a * (c * e) = t1
  generalize b * (d * e) = t2
  generalize a * (d * f) = t3
  generalize b * (c * f) = t4
  generalize a * (c * f) = u1
  generalize b * (d * f) = u2
  generalize a * (d * e) = u3
  generalize b * (c * e) = u4
  calc ((t1 + t2) + (t3 + t4)) + ((u1 + u3) + (u4 + u2))
    _ = ((t1 + t3) + (t2 + t4)) + ((u1 + u2) + (u3 + u4)) := by
      rw [fl_nat_add_add_add_comm t1 t2 t3 t4,
          fl_nat_add_add_add_comm u1 u3 u4 u2,
          Nat.add_comm u3 u2,
          fl_nat_add_add_add_comm u1 u4 u2 u3,
          Nat.add_comm u4 u3]
    _ = ((t1 + t3) + (t4 + t2)) + ((u1 + u2) + (u3 + u4)) := by
      rw [Nat.add_comm t2 t4]

private theorem fl_int_one_mul (x : Int) : (1 : Int) * x = x := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  change Int.subNatNat 1 0 * Int.subNatNat a b = Int.subNatNat a b
  rw [fl_int_subNatNat_mul, Nat.one_mul, Nat.zero_mul, Nat.add_zero,
      Nat.one_mul, Nat.zero_mul, Nat.add_zero]

private theorem fl_int_mul_one (x : Int) : x * (1 : Int) = x := by
  rw [fl_int_mul_comm, fl_int_one_mul]

private theorem fl_int_zero_mul (x : Int) : (0 : Int) * x = 0 := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  change Int.subNatNat 0 0 * Int.subNatNat a b = Int.subNatNat 0 0
  rw [fl_int_subNatNat_mul, Nat.zero_mul, Nat.zero_mul]

private theorem fl_int_mul_zero (x : Int) : x * (0 : Int) = 0 := by
  rw [fl_int_mul_comm, fl_int_zero_mul]

private theorem fl_int_mul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rcases fl_int_eq_subNatNat y with ⟨c, d, rfl⟩
  rcases fl_int_eq_subNatNat z with ⟨e, f, rfl⟩
  rw [fl_int_subNatNat_add, fl_int_subNatNat_mul, fl_int_subNatNat_mul, fl_int_subNatNat_mul,
      fl_int_subNatNat_add,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      fl_nat_add_add_add_comm (a * c) (a * e) (b * d) (b * f),
      fl_nat_add_add_add_comm (a * d) (a * f) (b * c) (b * e)]

private theorem fl_int_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [fl_int_mul_comm, fl_int_mul_add, fl_int_mul_comm z x, fl_int_mul_comm z y]

private theorem fl_int_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rcases fl_int_eq_subNatNat y with ⟨c, d, rfl⟩
  rw [fl_int_subNatNat_neg, fl_int_subNatNat_mul, fl_int_subNatNat_mul, fl_int_subNatNat_neg,
      Nat.add_comm (b * c) (a * d), Nat.add_comm (b * d) (a * c)]

private theorem fl_int_mul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [fl_int_mul_comm, fl_int_neg_mul, fl_int_mul_comm]

private theorem fl_int_sub_eq_add_neg (x y : Int) : x - y = x + (-y) := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rcases fl_int_eq_subNatNat y with ⟨c, d, rfl⟩
  rfl

private theorem fl_int_natAbs_mul (x y : Int) : (x * y).natAbs = x.natAbs * y.natAbs := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => rfl
    | negSucc b =>
      change (Int.negOfNat (a * (b + 1))).natAbs = a * (b + 1)
      unfold Int.negOfNat
      cases a * (b + 1) with
      | zero => rfl
      | succ m => rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      change (Int.negOfNat ((a + 1) * b)).natAbs = (a + 1) * b
      unfold Int.negOfNat
      cases (a + 1) * b with
      | zero => rfl
      | succ m => rfl
    | negSucc b => rfl

private theorem fl_int_natAbs_neg (x : Int) : (-x).natAbs = x.natAbs := by
  cases x with
  | ofNat a =>
    cases a with
    | zero => rfl
    | succ a => rfl
  | negSucc a => rfl

private theorem fl_int_natAbs_eq_zero {x : Int} (h : x.natAbs = 0) : x = 0 := by
  cases x with
  | ofNat a =>
    change a = 0 at h
    rw [h]
    rfl
  | negSucc a =>
    exact nomatch h

private theorem fl_int_ofNat_mul (a b : Nat) :
    Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl

private theorem fl_int_mul_right_cancel {x y z : Int} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
  have hsub : (x + (-y)) * z = 0 := by
    rw [fl_int_add_mul, fl_int_neg_mul, h, fl_int_add_neg_cancel]
  have habs : (x + (-y)).natAbs * z.natAbs = 0 := by
    rw [← fl_int_natAbs_mul, hsub]
    rfl
  cases fl_nat_eq_zero_of_mul_eq_zero habs with
  | inl hxy0 =>
    have hxy : x + (-y) = 0 := fl_int_natAbs_eq_zero hxy0
    calc x
      _ = x + 0 := (fl_int_add_zero x).symm
      _ = x + ((-y) + y) := by rw [fl_int_neg_add_cancel y]
      _ = (x + (-y)) + y := (fl_int_add_assoc x (-y) y).symm
      _ = 0 + y := by rw [hxy]
      _ = y := fl_int_zero_add y
  | inr hz0 =>
    exact False.elim (hz (fl_int_natAbs_eq_zero hz0))

private theorem fl_int_ediv_mul_cancel_of_dvd {n : Int} {d : Nat} (hd : 0 < d) (h : d ∣ n.natAbs) :
    (n.ediv (Int.ofNat d)) * Int.ofNat d = n := by
  cases n with
  | ofNat a =>
    change d ∣ a at h
    change Int.ofNat (a / d) * Int.ofNat d = Int.ofNat a
    rw [fl_int_ofNat_mul, Nat.mul_comm, fl_nat_div_mul_cancel hd h]
  | negSucc a =>
    change d ∣ a + 1 at h
    have hmul : d * ((a + 1) / d) = a + 1 := fl_nat_div_mul_cancel hd h
    have ha_div : a / d + 1 = (a + 1) / d := by
      have hsum : d * (a / d) + a % d = a := fl_nat_div_add_mod a d
      have hmod_lt : a % d < d := Nat.mod_lt a hd
      have heq : d * (a / d) + (a % d + 1) = d * ((a + 1) / d) := by
        calc d * (a / d) + (a % d + 1)
          _ = (d * (a / d) + a % d) + 1 := (Nat.add_assoc _ _ _).symm
          _ = a + 1 := by rw [hsum]
          _ = d * ((a + 1) / d) := hmul.symm
      have hlt_q : a / d < (a + 1) / d := by
        cases Nat.lt_or_ge (a / d) ((a + 1) / d) with
        | inl hlt => exact hlt
        | inr hge =>
          have hmul_le : d * ((a + 1) / d) ≤ d * (a / d) := fl_nat_mul_le_mul_left d hge
          rw [← heq] at hmul_le
          have hlt2 : d * (a / d) < d * (a / d) + (a % d + 1) := by
            rw [Nat.add_succ]
            exact Nat.succ_le_succ (fl_nat_le_add_right _ _)
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt2 hmul_le))
      have hge_q : (a + 1) / d ≤ a / d + 1 := by
        cases Nat.lt_or_ge (a / d + 1) ((a + 1) / d) with
        | inr hle => exact hle
        | inl hlt =>
          have h1 : d * (a / d + 1) < d * ((a + 1) / d) :=
            fl_nat_mul_lt_mul_of_pos_left hd hlt
          rw [Nat.mul_add, Nat.mul_one, ← heq] at h1
          have h2 : d * (a / d) + (a % d + 1) ≤ d * (a / d) + d := by
            have hle_m : a % d + 1 ≤ d := hmod_lt
            have haux : ∀ x y z : Nat, y ≤ z → x + y ≤ x + z := by
              intro x y z hyz
              induction hyz with
              | refl => exact Nat.le_refl _
              | step _ ih =>
                rw [Nat.add_succ]
                exact Nat.le_trans ih (Nat.le_succ _)
            exact haux (d * (a / d)) (a % d + 1) d hle_m
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2))
      exact Nat.le_antisymm hlt_q hge_q
    cases d with
    | zero => exact nomatch hd
    | succ d' =>
      change Int.negSucc (a / (d' + 1)) * Int.ofNat (d' + 1) = Int.negSucc a
      have hneg : Int.negSucc (a / (d' + 1)) * Int.ofNat (d' + 1) =
          Int.negOfNat ((a / (d' + 1) + 1) * (d' + 1)) := rfl
      rw [hneg, ha_div, Nat.mul_comm, hmul]
      rfl

private theorem fl_int_subNatNat_lt_iff (a b c d : Nat) :
    Int.subNatNat a b < Int.subNatNat c d ↔ a + d < c + b := by
  change Int.subNatNat a b + 1 ≤ Int.subNatNat c d ↔ a + d < c + b
  unfold Int.subNatNat
  cases h1 : b - a with
  | zero =>
    have hab : b ≤ a := fl_nat_le_of_sub_eq_zero h1
    have ha_eq : a = (a - b) + b := (fl_nat_sub_add_cancel hab).symm
    cases h2 : d - c with
    | zero =>
      have hcd : d ≤ c := fl_nat_le_of_sub_eq_zero h2
      have hc_eq : c = (c - d) + d := (fl_nat_sub_add_cancel hcd).symm
      constructor
      · intro h
        have h' : (a - b) + 1 ≤ c - d := by
          change Int.NonNeg (Int.subNatNat (c - d) ((a - b) + 1)) at h
          unfold Int.subNatNat at h
          cases hsub : ((a - b) + 1) - (c - d) with
          | zero => exact fl_nat_le_of_sub_eq_zero hsub
          | succ m =>
            rw [hsub] at h
            exact nomatch h
        have h1' : (a - b) + (b + d) < (c - d) + (b + d) :=
          fl_nat_add_lt_add_right h' (b + d)
        calc a + d
          _ = ((a - b) + b) + d := by rw [← ha_eq]
          _ = (a - b) + (b + d) := Nat.add_assoc _ _ _
          _ < (c - d) + (b + d) := h1'
          _ = (c - d) + (d + b) := by rw [Nat.add_comm b d]
          _ = ((c - d) + d) + b := (Nat.add_assoc _ _ _).symm
          _ = c + b := by rw [← hc_eq]
      · intro h
        have h' : a - b < c - d := by
          apply fl_nat_lt_of_add_lt_add_right (c := b + d)
          calc (a - b) + (b + d)
            _ = ((a - b) + b) + d := (Nat.add_assoc _ _ _).symm
            _ = a + d := by rw [← ha_eq]
            _ < c + b := h
            _ = ((c - d) + d) + b := by rw [← hc_eq]
            _ = (c - d) + (d + b) := Nat.add_assoc _ _ _
            _ = (c - d) + (b + d) := by rw [Nat.add_comm d b]
        change Int.NonNeg (Int.subNatNat (c - d) ((a - b) + 1))
        unfold Int.subNatNat
        rw [fl_nat_sub_eq_zero_of_le h']
        exact Int.NonNeg.mk _
    | succ k2 =>
      have hlt2 : c < d := by
        cases Nat.lt_or_ge c d with
        | inl h => exact h
        | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h2; exact nomatch h2
      have hd_eq : d = c + (k2 + 1) := by
        have := fl_nat_sub_add_cancel (Nat.le_of_lt hlt2)
        rw [h2, Nat.add_comm] at this
        exact this.symm
      constructor
      · intro h
        exact nomatch h
      · intro h
        rw [ha_eq, hd_eq] at h
        have h' : c + b < c + b := by
          calc c + b
            _ ≤ (c + b) + ((a - b) + (k2 + 1)) := fl_nat_le_add_right _ _
            _ = (c + (a - b)) + (b + (k2 + 1)) := fl_nat_add_add_add_comm c b (a - b) (k2 + 1)
            _ = ((a - b) + c) + (b + (k2 + 1)) := by rw [Nat.add_comm c (a - b)]
            _ = ((a - b) + b) + (c + (k2 + 1)) := by
              rw [fl_nat_add_add_add_comm (a - b) c b (k2 + 1),
                  fl_nat_add_add_add_comm (a - b) b c (k2 + 1)]
            _ < c + b := h
        exact False.elim (Nat.lt_irrefl _ h')
  | succ k1 =>
    have hlt1 : a < b := by
      cases Nat.lt_or_ge a b with
      | inl h => exact h
      | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h1; exact nomatch h1
    have hb_eq : b = a + (k1 + 1) := by
      have := fl_nat_sub_add_cancel (Nat.le_of_lt hlt1)
      rw [h1, Nat.add_comm] at this
      exact this.symm
    cases h2 : d - c with
    | zero =>
      have hcd : d ≤ c := fl_nat_le_of_sub_eq_zero h2
      have hc_eq : c = (c - d) + d := (fl_nat_sub_add_cancel hcd).symm
      constructor
      · intro _
        rw [hb_eq, hc_eq]
        calc a + d
          _ < (a + d) + ((c - d) + (k1 + 1)) := by
            rw [Nat.add_succ (c - d) k1, Nat.add_succ (a + d) ((c - d) + k1)]
            exact Nat.succ_le_succ (fl_nat_le_add_right _ _)
          _ = (a + (c - d)) + (d + (k1 + 1)) := fl_nat_add_add_add_comm a d (c - d) (k1 + 1)
          _ = ((c - d) + a) + (d + (k1 + 1)) := by rw [Nat.add_comm a (c - d)]
          _ = ((c - d) + d) + (a + (k1 + 1)) := by
            rw [fl_nat_add_add_add_comm (c - d) a d (k1 + 1),
                fl_nat_add_add_add_comm (c - d) d a (k1 + 1)]
      · intro _
        change Int.NonNeg (Int.ofNat (c - d) - (Int.negSucc k1 + 1))
        cases k1 with
        | zero =>
          change Int.NonNeg (Int.ofNat (c - d))
          exact Int.NonNeg.mk _
        | succ k1' =>
          change Int.NonNeg (Int.ofNat ((c - d) + (k1' + 1)))
          exact Int.NonNeg.mk _
    | succ k2 =>
      have hlt2 : c < d := by
        cases Nat.lt_or_ge c d with
        | inl h => exact h
        | inr hge => rw [fl_nat_sub_eq_zero_of_le hge] at h2; exact nomatch h2
      have hd_eq : d = c + (k2 + 1) := by
        have := fl_nat_sub_add_cancel (Nat.le_of_lt hlt2)
        rw [h2, Nat.add_comm] at this
        exact this.symm
      constructor
      · intro h
        have h' : k2 < k1 := by
          cases k1 with
          | zero =>
            change Int.negSucc k2 ≥ 0 at h
            exact nomatch h
          | succ k1' =>
            change Int.NonNeg (Int.subNatNat (k1' + 1) (k2 + 1)) at h
            unfold Int.subNatNat at h
            cases hsub : (k2 + 1) - (k1' + 1) with
            | zero =>
              have hle : k2 ≤ k1' := Nat.le_of_succ_le_succ (fl_nat_le_of_sub_eq_zero hsub)
              exact Nat.succ_le_succ hle
            | succ m =>
              rw [hsub] at h
              exact nomatch h
        rw [hb_eq, hd_eq]
        have h1' : (a + c) + (k2 + 1) < (a + c) + (k1 + 1) :=
          fl_nat_add_lt_add_left (Nat.succ_le_succ h') (a + c)
        calc a + (c + (k2 + 1))
          _ = (a + c) + (k2 + 1) := (Nat.add_assoc a c (k2 + 1)).symm
          _ < (a + c) + (k1 + 1) := h1'
          _ = (c + a) + (k1 + 1) := by rw [Nat.add_comm a c]
          _ = c + (a + (k1 + 1)) := Nat.add_assoc c a (k1 + 1)
      · intro h
        rw [hb_eq, hd_eq] at h
        have h1' : (a + c) + (k2 + 1) < (a + c) + (k1 + 1) := by
          calc (a + c) + (k2 + 1)
            _ = a + (c + (k2 + 1)) := Nat.add_assoc a c (k2 + 1)
            _ < c + (a + (k1 + 1)) := h
            _ = (c + a) + (k1 + 1) := (Nat.add_assoc c a (k1 + 1)).symm
            _ = (a + c) + (k1 + 1) := by rw [Nat.add_comm c a]
        have h' : k2 < k1 := Nat.le_of_succ_le_succ (fl_nat_lt_of_add_lt_add_left h1')
        cases k1 with
        | zero => exact nomatch h'
        | succ k1' =>
          change Int.NonNeg (Int.subNatNat (k1' + 1) (k2 + 1))
          unfold Int.subNatNat
          rw [fl_nat_sub_eq_zero_of_le (Nat.succ_le_succ (Nat.le_of_succ_le_succ h'))]
          exact Int.NonNeg.mk _

private theorem fl_int_lt_irrefl (x : Int) : ¬ (x < x) := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  exact fun h => Nat.lt_irrefl _ ((fl_int_subNatNat_lt_iff a b a b).mp h)

private theorem fl_int_lt_trans {x y z : Int} (h1 : x < y) (h2 : y < z) : x < z := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rcases fl_int_eq_subNatNat y with ⟨c, d, rfl⟩
  rcases fl_int_eq_subNatNat z with ⟨e, f, rfl⟩
  have h1 := (fl_int_subNatNat_lt_iff a b c d).mp h1
  have h2 := (fl_int_subNatNat_lt_iff c d e f).mp h2
  apply (fl_int_subNatNat_lt_iff a b e f).mpr
  apply fl_nat_lt_of_add_lt_add_right (c := c + d)
  calc (a + f) + (c + d)
    _ = (a + d) + (c + f) := by
      rw [fl_nat_add_add_add_comm a f c d, Nat.add_comm f d,
          ← fl_nat_add_add_add_comm a d c f]
    _ < (c + b) + (c + f) := fl_nat_add_lt_add_right h1 _
    _ < (c + b) + (e + d) := fl_nat_add_lt_add_left h2 _
    _ = (e + b) + (c + d) := by
      rw [fl_nat_add_add_add_comm c b e d, Nat.add_comm c e,
          ← fl_nat_add_add_add_comm e b c d]

private theorem fl_int_lt_trichotomy (x y : Int) : x < y ∨ x = y ∨ y < x := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rcases fl_int_eq_subNatNat y with ⟨c, d, rfl⟩
  cases Nat.lt_or_ge (a + d) (c + b) with
  | inl h => exact Or.inl ((fl_int_subNatNat_lt_iff a b c d).mpr h)
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact Or.inr (Or.inl ((fl_int_subNatNat_eq_iff a b c d).mpr heq.symm))
    | inr hlt => exact Or.inr (Or.inr ((fl_int_subNatNat_lt_iff c d a b).mpr hlt))

private theorem fl_int_add_lt_add_left {x y : Int} (h : x < y) (z : Int) : z + x < z + y := by
  rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
  rcases fl_int_eq_subNatNat y with ⟨c, d, rfl⟩
  rcases fl_int_eq_subNatNat z with ⟨e, f, rfl⟩
  rw [fl_int_subNatNat_add, fl_int_subNatNat_add]
  apply (fl_int_subNatNat_lt_iff (e + a) (f + b) (e + c) (f + d)).mpr
  have h := (fl_int_subNatNat_lt_iff a b c d).mp h
  have h1 := fl_nat_add_lt_add_left h (e + f)
  calc (e + a) + (f + d)
    _ = (e + f) + (a + d) := fl_nat_add_add_add_comm e a f d
    _ < (e + f) + (c + b) := h1
    _ = (e + c) + (f + b) := (fl_nat_add_add_add_comm e c f b).symm

private theorem fl_int_add_lt_add_right {x y : Int} (h : x < y) (z : Int) : x + z < y + z := by
  rw [fl_int_add_comm x z, fl_int_add_comm y z]
  exact fl_int_add_lt_add_left h z

private theorem fl_int_ofNat_lt_ofNat_iff (a b : Nat) :
    Int.ofNat a < Int.ofNat b ↔ a < b := by
  rw [← fl_int_subNatNat_zero_right a, ← fl_int_subNatNat_zero_right b]
  refine Iff.trans (fl_int_subNatNat_lt_iff a 0 b 0) ?_
  rw [Nat.add_zero, Nat.add_zero]

private theorem fl_int_mul_pos {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      have ha : 0 < a := (fl_int_ofNat_lt_ofNat_iff 0 a).mp hx
      have hb : 0 < b := (fl_int_ofNat_lt_ofNat_iff 0 b).mp hy
      exact (fl_int_ofNat_lt_ofNat_iff 0 (a * b)).mpr (fl_nat_mul_pos ha hb)
    | negSucc b =>
      exact nomatch hy
  | negSucc a =>
    exact nomatch hx

private theorem fl_int_mul_lt_mul_of_pos_right {x y : Int} {z : Int} (hz : 0 < z) (h : x < y) :
    x * z < y * z := by
  cases z with
  | negSucc _ => exact nomatch hz
  | ofNat d =>
    have hd : 0 < d := (fl_int_ofNat_lt_ofNat_iff 0 d).mp hz
    rcases fl_int_eq_subNatNat x with ⟨a, b, rfl⟩
    rcases fl_int_eq_subNatNat y with ⟨c, e, rfl⟩
    have h := (fl_int_subNatNat_lt_iff a b c e).mp h
    rw [← fl_int_subNatNat_zero_right d]
    rw [fl_int_subNatNat_mul, fl_int_subNatNat_mul,
        Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero,
        Nat.add_zero, Nat.zero_add, Nat.add_zero, Nat.zero_add]
    apply (fl_int_subNatNat_lt_iff (a * d) (b * d) (c * d) (e * d)).mpr
    rw [← fl_nat_add_mul, ← fl_nat_add_mul]
    exact fl_nat_mul_lt_mul_of_pos_right hd h

private theorem fl_int_lt_of_mul_lt_mul_right {x y : Int} {z : Int} (hz : 0 < z)
    (h : x * z < y * z) : x < y := by
  cases fl_int_lt_trichotomy x y with
  | inl hlt => exact hlt
  | inr hor =>
    cases hor with
    | inl heq =>
      rw [heq] at h
      exact False.elim (fl_int_lt_irrefl _ h)
    | inr hgt =>
      exact False.elim (fl_int_lt_irrefl _ (fl_int_lt_trans h (fl_int_mul_lt_mul_of_pos_right hz hgt)))

/-! ## Section 4: Zero-Axiom Structurally Recursive GCD & Bézout/Euclid -/

def flGcdAux : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | _ + 1, 0, n => n
  | k + 1, m, n => flGcdAux k (n % m) m

def flGcd (m n : Nat) : Nat := flGcdAux (m + 1) m n

private theorem flGcdAux_dvd_iff : ∀ (k m n d : Nat), m < k →
    (d ∣ flGcdAux k m n ↔ d ∣ m ∧ d ∣ n)
  | 0, _, _, _, hm => nomatch hm
  | _ + 1, 0, n, d, _ => by
    change d ∣ n ↔ d ∣ 0 ∧ d ∣ n
    exact ⟨fun hn => ⟨⟨0, (Nat.mul_zero d).symm⟩, hn⟩, fun h => h.2⟩
  | k + 1, m + 1, n, d, hm => by
    have hmod_lt : n % (m + 1) < m + 1 := Nat.mod_lt n (Nat.succ_pos m)
    have hmod_lt_k : n % (m + 1) < k := Nat.lt_of_lt_of_le hmod_lt (Nat.le_of_succ_le_succ hm)
    change d ∣ flGcdAux k (n % (m + 1)) (m + 1) ↔ d ∣ m + 1 ∧ d ∣ n
    apply Iff.trans (flGcdAux_dvd_iff k (n % (m + 1)) (m + 1) d hmod_lt_k)
    constructor
    · rintro ⟨hd_mod, hd_m⟩
      refine ⟨hd_m, ?_⟩
      rw [← fl_nat_div_add_mod n (m + 1)]
      exact fl_nat_dvd_add (fl_nat_dvd_mul_right d (m + 1) (n / (m + 1)) hd_m) hd_mod
    · rintro ⟨hd_m, hd_n⟩
      refine ⟨?_, hd_m⟩
      apply fl_nat_dvd_of_dvd_add_left (a := (m + 1) * (n / (m + 1)))
      · exact fl_nat_dvd_mul_right d (m + 1) (n / (m + 1)) hd_m
      · rw [fl_nat_div_add_mod n (m + 1)]
        exact hd_n

theorem flGcd_dvd_iff (m n d : Nat) : d ∣ flGcd m n ↔ d ∣ m ∧ d ∣ n :=
  flGcdAux_dvd_iff (m + 1) m n d (Nat.lt_succ_self m)

theorem flGcd_dvd_left (m n : Nat) : flGcd m n ∣ m :=
  ((flGcd_dvd_iff m n (flGcd m n)).mp ⟨1, (Nat.mul_one _).symm⟩).1

theorem flGcd_dvd_right (m n : Nat) : flGcd m n ∣ n :=
  ((flGcd_dvd_iff m n (flGcd m n)).mp ⟨1, (Nat.mul_one _).symm⟩).2

theorem fl_dvd_flGcd {m n d : Nat} (hm : d ∣ m) (hn : d ∣ n) : d ∣ flGcd m n :=
  (flGcd_dvd_iff m n d).mpr ⟨hm, hn⟩

theorem flGcd_pos_of_pos_right (m : Nat) {n : Nat} (hn : 0 < n) : 0 < flGcd m n := by
  cases hg : flGcd m n with
  | zero =>
    have hd : flGcd m n ∣ n := flGcd_dvd_right m n
    rw [hg] at hd
    rcases hd with ⟨k, hk⟩
    rw [Nat.zero_mul] at hk
    rw [hk] at hn
    exact nomatch hn
  | succ g => exact Nat.succ_pos g

private theorem flGcdAux_bezout : ∀ (k m n : Nat), m < k →
    ∃ x y : Int, x * Int.ofNat m + y * Int.ofNat n = Int.ofNat (flGcdAux k m n)
  | 0, _, _, hm => nomatch hm
  | _ + 1, 0, n, _ =>
    ⟨0, 1, by
      change (0 : Int) * 0 + 1 * Int.ofNat n = Int.ofNat n
      rw [fl_int_zero_mul, fl_int_zero_add, fl_int_one_mul]⟩
  | k + 1, m + 1, n, hm => by
    have hmod_lt : n % (m + 1) < m + 1 := Nat.mod_lt n (Nat.succ_pos m)
    have hmod_lt_k : n % (m + 1) < k := Nat.lt_of_lt_of_le hmod_lt (Nat.le_of_succ_le_succ hm)
    rcases flGcdAux_bezout k (n % (m + 1)) (m + 1) hmod_lt_k with ⟨x, y, hxy⟩
    refine ⟨y + (-(x * Int.ofNat (n / (m + 1)))), x, ?_⟩
    have hdiv : Int.ofNat (n % (m + 1)) =
        Int.ofNat n + (-(Int.ofNat (m + 1) * Int.ofNat (n / (m + 1)))) := by
      have hsum : (m + 1) * (n / (m + 1)) + n % (m + 1) = n := fl_nat_div_add_mod n (m + 1)
      have hsum_int : Int.ofNat ((m + 1) * (n / (m + 1))) + Int.ofNat (n % (m + 1)) = Int.ofNat n := by
        exact congrArg Int.ofNat hsum
      calc Int.ofNat (n % (m + 1))
        _ = 0 + Int.ofNat (n % (m + 1)) := (fl_int_zero_add _).symm
        _ = (-(Int.ofNat (m + 1) * Int.ofNat (n / (m + 1))) +
              Int.ofNat (m + 1) * Int.ofNat (n / (m + 1))) + Int.ofNat (n % (m + 1)) := by
          rw [fl_int_neg_add_cancel]
        _ = -(Int.ofNat (m + 1) * Int.ofNat (n / (m + 1))) +
              (Int.ofNat ((m + 1) * (n / (m + 1))) + Int.ofNat (n % (m + 1))) := by
          rw [fl_int_add_assoc, fl_int_ofNat_mul]
        _ = -(Int.ofNat (m + 1) * Int.ofNat (n / (m + 1))) + Int.ofNat n := by rw [hsum_int]
        _ = Int.ofNat n + (-(Int.ofNat (m + 1) * Int.ofNat (n / (m + 1)))) := fl_int_add_comm _ _
    change (y + (-(x * Int.ofNat (n / (m + 1))))) * Int.ofNat (m + 1) + x * Int.ofNat n =
      Int.ofNat (flGcdAux k (n % (m + 1)) (m + 1))
    rw [← hxy, hdiv, fl_int_mul_add, fl_int_add_mul, fl_int_neg_mul, fl_int_mul_neg]
    have hswap : (x * Int.ofNat (n / (m + 1))) * Int.ofNat (m + 1) =
        x * (Int.ofNat (m + 1) * Int.ofNat (n / (m + 1))) := by
      rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (n / (m + 1))) (Int.ofNat (m + 1))]
    rw [hswap]
    generalize x * Int.ofNat n = A
    generalize y * Int.ofNat (m + 1) = B
    generalize x * (Int.ofNat (m + 1) * Int.ofNat (n / (m + 1))) = C
    calc (B + (-C)) + A
      _ = B + ((-C) + A) := fl_int_add_assoc B (-C) A
      _ = B + (A + (-C)) := by rw [fl_int_add_comm (-C) A]
      _ = (A + (-C)) + B := fl_int_add_comm B (A + (-C))

private theorem fl_int_dvd_of_dvd_mul_of_flGcd_one {a b c : Nat}
    (hcop : flGcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  rcases flGcdAux_bezout (a + 1) a b (Nat.lt_succ_self a) with ⟨x, y, hxy⟩
  change x * Int.ofNat a + y * Int.ofNat b = Int.ofNat (flGcd a b) at hxy
  rw [hcop] at hxy
  have hxy' : x * Int.ofNat a + y * Int.ofNat b = (1 : Int) := hxy
  rcases hdvd with ⟨k, hk⟩
  have heq : Int.ofNat c = Int.ofNat a * (x * Int.ofNat c + y * Int.ofNat k) := by
    calc Int.ofNat c
      _ = (1 : Int) * Int.ofNat c := (fl_int_one_mul _).symm
      _ = (x * Int.ofNat a + y * Int.ofNat b) * Int.ofNat c := by rw [← hxy']
      _ = (x * Int.ofNat a) * Int.ofNat c + (y * Int.ofNat b) * Int.ofNat c := fl_int_add_mul _ _ _
      _ = Int.ofNat a * (x * Int.ofNat c) + y * Int.ofNat (b * c) := by
        rw [fl_int_mul_comm x (Int.ofNat a), fl_int_mul_assoc, fl_int_mul_assoc, fl_int_ofNat_mul]
      _ = Int.ofNat a * (x * Int.ofNat c) + y * (Int.ofNat a * Int.ofNat k) := by
        rw [hk, fl_int_ofNat_mul]
      _ = Int.ofNat a * (x * Int.ofNat c) + Int.ofNat a * (y * Int.ofNat k) := by
        rw [fl_int_mul_comm (Int.ofNat a) (Int.ofNat k),
            fl_int_mul_comm y (Int.ofNat k * Int.ofNat a),
            fl_int_mul_assoc (Int.ofNat k) (Int.ofNat a) y,
            fl_int_mul_comm (Int.ofNat a) y,
            ← fl_int_mul_assoc (Int.ofNat k) y (Int.ofNat a),
            fl_int_mul_comm (Int.ofNat k * y) (Int.ofNat a),
            fl_int_mul_comm (Int.ofNat k) y]
      _ = Int.ofNat a * (x * Int.ofNat c + y * Int.ofNat k) := (fl_int_mul_add _ _ _).symm
  have habs := congrArg Int.natAbs heq
  rw [fl_int_natAbs_mul] at habs
  exact ⟨(x * Int.ofNat c + y * Int.ofNat k).natAbs, habs⟩

theorem flGcd_div_eq_one (m n : Nat) (hn : 0 < n) :
    flGcd (m / flGcd m n) (n / flGcd m n) = 1 := by
  have hg_pos : 0 < flGcd m n := flGcd_pos_of_pos_right m hn
  have hgm : flGcd m n ∣ m := flGcd_dvd_left m n
  have hgn : flGcd m n ∣ n := flGcd_dvd_right m n
  have hq_pos : 0 < n / flGcd m n := fl_nat_div_pos_of_dvd hg_pos hn hgn
  have hh_pos : 0 < flGcd (m / flGcd m n) (n / flGcd m n) :=
    flGcd_pos_of_pos_right (m / flGcd m n) hq_pos
  have hhm : flGcd m n * flGcd (m / flGcd m n) (n / flGcd m n) ∣ m := by
    rcases flGcd_dvd_left (m / flGcd m n) (n / flGcd m n) with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : flGcd m n * (m / flGcd m n) = m := fl_nat_div_mul_cancel hg_pos hgm
    exact h1.symm.trans ((congrArg (fun x => flGcd m n * x) hk).trans (fl_nat_mul_assoc _ _ _).symm)
  have hhn : flGcd m n * flGcd (m / flGcd m n) (n / flGcd m n) ∣ n := by
    rcases flGcd_dvd_right (m / flGcd m n) (n / flGcd m n) with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : flGcd m n * (n / flGcd m n) = n := fl_nat_div_mul_cancel hg_pos hgn
    exact h1.symm.trans ((congrArg (fun x => flGcd m n * x) hk).trans (fl_nat_mul_assoc _ _ _).symm)
  have hgh_dvd_g : flGcd m n * flGcd (m / flGcd m n) (n / flGcd m n) ∣ flGcd m n :=
    fl_dvd_flGcd hhm hhn
  have hle : flGcd m n * flGcd (m / flGcd m n) (n / flGcd m n) ≤ flGcd m n * 1 := by
    rw [Nat.mul_one]
    exact fl_nat_le_of_dvd hg_pos hgh_dvd_g
  cases h : flGcd (m / flGcd m n) (n / flGcd m n) with
  | zero =>
    rw [h] at hh_pos
    exact nomatch hh_pos
  | succ h' =>
    cases h' with
    | zero => rfl
    | succ h'' =>
      rw [h] at hle
      have hlt : flGcd m n * 1 < flGcd m n * (h'' + 2) :=
        fl_nat_mul_lt_mul_of_pos_left hg_pos (Nat.succ_lt_succ (Nat.succ_pos h''))
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle))

/-! ## Section 5: Canonical Zero-Axiom Rationals `FieldLeanRat` -/

/-- Canonical reduced rational number (`Init`-only, quotient-free, zero axioms):
    `num / den` with `0 < den` and `flGcd num.natAbs den = 1`. -/
structure FieldLeanRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  reduced : flGcd num.natAbs den = 1

namespace FieldLeanRat

theorem ext {a b : FieldLeanRat} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  cases a with
  | mk na da hda hra =>
    cases b with
    | mk nb db hdb hrb =>
      cases hn
      cases hd
      have h1 : hda = hdb := Subsingleton.elim _ _
      have h2 : hra = hrb := Subsingleton.elim _ _
      cases h1
      cases h2
      rfl

theorem eq_of_cross_mul {a b : FieldLeanRat}
    (h : a.num * Int.ofNat b.den = b.num * Int.ofNat a.den) : a = b := by
  have habs := congrArg Int.natAbs h
  rw [fl_int_natAbs_mul, fl_int_natAbs_mul] at habs
  change a.num.natAbs * b.den = b.num.natAbs * a.den at habs
  have hda_dvd_db : a.den ∣ b.den := by
    have hdvd : a.den ∣ a.num.natAbs * b.den := ⟨b.num.natAbs, by rw [habs, Nat.mul_comm]⟩
    have hcop : flGcd a.den a.num.natAbs = 1 := by
      apply fl_nat_dvd_antisymm
      · have h1 := flGcd_dvd_left a.den a.num.natAbs
        have h2 := flGcd_dvd_right a.den a.num.natAbs
        have hd := fl_dvd_flGcd h2 h1
        rw [a.reduced] at hd
        exact hd
      · exact ⟨flGcd a.den a.num.natAbs, (Nat.one_mul _).symm⟩
    exact fl_int_dvd_of_dvd_mul_of_flGcd_one hcop hdvd
  have hdb_dvd_da : b.den ∣ a.den := by
    have hdvd : b.den ∣ b.num.natAbs * a.den := ⟨a.num.natAbs, by rw [← habs, Nat.mul_comm]⟩
    have hcop : flGcd b.den b.num.natAbs = 1 := by
      apply fl_nat_dvd_antisymm
      · have h1 := flGcd_dvd_left b.den b.num.natAbs
        have h2 := flGcd_dvd_right b.den b.num.natAbs
        have hd := fl_dvd_flGcd h2 h1
        rw [b.reduced] at hd
        exact hd
      · exact ⟨flGcd b.den b.num.natAbs, (Nat.one_mul _).symm⟩
    exact fl_int_dvd_of_dvd_mul_of_flGcd_one hcop hdvd
  have hden : a.den = b.den := fl_nat_dvd_antisymm hda_dvd_db hdb_dvd_da
  have hnum : a.num = b.num := by
    rw [← hden] at h
    have hden_ne_a : Int.ofNat a.den ≠ 0 := by
      intro h0
      have h0' : a.den = 0 := Int.ofNat.inj h0
      have hdp := a.den_pos
      rw [h0'] at hdp
      exact nomatch hdp
    exact fl_int_mul_right_cancel hden_ne_a h
  exact ext hnum hden

theorem eq_iff_cross_mul (a b : FieldLeanRat) :
    a = b ↔ a.num * Int.ofNat b.den = b.num * Int.ofNat a.den :=
  ⟨fun h => by rw [h], eq_of_cross_mul⟩

def mkRat (n : Int) (d : Nat) (hd : 0 < d) : FieldLeanRat :=
  let g := flGcd n.natAbs d
  have hg : 0 < g := flGcd_pos_of_pos_right n.natAbs hd
  have hgd : g ∣ d := flGcd_dvd_right n.natAbs d
  have hred : flGcd (n.ediv (Int.ofNat g)).natAbs (d / g) = 1 := by
    have hnat : (n.ediv (Int.ofNat g)).natAbs = n.natAbs / g := by
      have hmul_int : (n.ediv (Int.ofNat g)) * Int.ofNat g = n :=
        fl_int_ediv_mul_cancel_of_dvd hg (flGcd_dvd_left n.natAbs d)
      have habs := congrArg Int.natAbs hmul_int
      rw [fl_int_natAbs_mul] at habs
      have hdiv_nat : (n.natAbs / g) * g = n.natAbs := by
        rw [Nat.mul_comm]; exact fl_nat_div_mul_cancel hg (flGcd_dvd_left n.natAbs d)
      exact fl_nat_mul_right_cancel hg (habs.trans hdiv_nat.symm)
    rw [hnat]
    exact flGcd_div_eq_one n.natAbs d hd
  ⟨n.ediv (Int.ofNat g), d / g, fl_nat_div_pos_of_dvd hg hd hgd, hred⟩

theorem mkRat_cross_mul (n : Int) (d : Nat) (hd : 0 < d) :
    (mkRat n d hd).num * Int.ofNat d = n * Int.ofNat (mkRat n d hd).den := by
  let g := flGcd n.natAbs d
  have hg : 0 < g := flGcd_pos_of_pos_right n.natAbs hd
  have hn_eq : (n.ediv (Int.ofNat g)) * Int.ofNat g = n :=
    fl_int_ediv_mul_cancel_of_dvd hg (flGcd_dvd_left n.natAbs d)
  have hd_eq : Int.ofNat g * Int.ofNat (d / g) = Int.ofNat d := by
    rw [fl_int_ofNat_mul, fl_nat_div_mul_cancel hg (flGcd_dvd_right n.natAbs d)]
  change (n.ediv (Int.ofNat g)) * Int.ofNat d = n * Int.ofNat (d / g)
  calc (n.ediv (Int.ofNat g)) * Int.ofNat d
    _ = (n.ediv (Int.ofNat g)) * (Int.ofNat g * Int.ofNat (d / g)) := by rw [hd_eq]
    _ = ((n.ediv (Int.ofNat g)) * Int.ofNat g) * Int.ofNat (d / g) := (fl_int_mul_assoc _ _ _).symm
    _ = n * Int.ofNat (d / g) := by rw [hn_eq]

theorem eq_mkRat_of_cross_mul {a : FieldLeanRat} {n : Int} {d : Nat} (hd : 0 < d)
    (h : a.num * Int.ofNat d = n * Int.ofNat a.den) : a = mkRat n d hd := by
  apply eq_of_cross_mul
  have hmk := mkRat_cross_mul n d hd
  have hd_ne : Int.ofNat d ≠ 0 := by
    intro h0; rw [Int.ofNat.inj h0] at hd; exact nomatch hd
  apply fl_int_mul_right_cancel hd_ne
  calc (a.num * Int.ofNat (mkRat n d hd).den) * Int.ofNat d
    _ = (a.num * Int.ofNat d) * Int.ofNat (mkRat n d hd).den := by
      rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (mkRat n d hd).den) (Int.ofNat d),
          ← fl_int_mul_assoc]
    _ = (n * Int.ofNat a.den) * Int.ofNat (mkRat n d hd).den := by rw [h]
    _ = (n * Int.ofNat (mkRat n d hd).den) * Int.ofNat a.den := by
      rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat a.den) (Int.ofNat (mkRat n d hd).den),
          ← fl_int_mul_assoc]
    _ = ((mkRat n d hd).num * Int.ofNat d) * Int.ofNat a.den := by rw [← hmk]
    _ = ((mkRat n d hd).num * Int.ofNat a.den) * Int.ofNat d := by
      rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat d) (Int.ofNat a.den), ← fl_int_mul_assoc]

theorem mkRat_eq_mkRat {n1 n2 : Int} {d1 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (h : n1 * Int.ofNat d2 = n2 * Int.ofNat d1) : mkRat n1 d1 hd1 = mkRat n2 d2 hd2 := by
  apply eq_mkRat_of_cross_mul hd2
  have hmk1 := mkRat_cross_mul n1 d1 hd1
  have hd1_ne : Int.ofNat d1 ≠ 0 := by
    intro h0; rw [Int.ofNat.inj h0] at hd1; exact nomatch hd1
  apply fl_int_mul_right_cancel hd1_ne
  calc ((mkRat n1 d1 hd1).num * Int.ofNat d2) * Int.ofNat d1
    _ = ((mkRat n1 d1 hd1).num * Int.ofNat d1) * Int.ofNat d2 := by
      rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat d2) (Int.ofNat d1), ← fl_int_mul_assoc]
    _ = (n1 * Int.ofNat (mkRat n1 d1 hd1).den) * Int.ofNat d2 := by rw [hmk1]
    _ = (n1 * Int.ofNat d2) * Int.ofNat (mkRat n1 d1 hd1).den := by
      rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (mkRat n1 d1 hd1).den) (Int.ofNat d2),
          ← fl_int_mul_assoc]
    _ = (n2 * Int.ofNat d1) * Int.ofNat (mkRat n1 d1 hd1).den := by rw [h]
    _ = (n2 * Int.ofNat (mkRat n1 d1 hd1).den) * Int.ofNat d1 := by
      rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat d1) (Int.ofNat (mkRat n1 d1 hd1).den),
          ← fl_int_mul_assoc]

def zero : FieldLeanRat := ⟨0, 1, Nat.succ_pos 0, rfl⟩
def one  : FieldLeanRat := ⟨1, 1, Nat.succ_pos 0, rfl⟩

def add (a b : FieldLeanRat) : FieldLeanRat :=
  mkRat (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den)
        (a.den * b.den)
        (fl_nat_mul_pos a.den_pos b.den_pos)

def neg (a : FieldLeanRat) : FieldLeanRat :=
  ⟨-a.num, a.den, a.den_pos, by rw [fl_int_natAbs_neg]; exact a.reduced⟩

def sub (a b : FieldLeanRat) : FieldLeanRat := add a (neg b)

def mul (a b : FieldLeanRat) : FieldLeanRat :=
  mkRat (a.num * b.num) (a.den * b.den) (fl_nat_mul_pos a.den_pos b.den_pos)

def inv (a : FieldLeanRat) : FieldLeanRat :=
  match a.num with
  | Int.ofNat 0       => zero
  | Int.ofNat (n + 1) => mkRat (Int.ofNat a.den) (n + 1) (Nat.succ_pos n)
  | Int.negSucc n     => mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)

def div (a b : FieldLeanRat) : FieldLeanRat := mul a (inv b)

def lt (a b : FieldLeanRat) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

def le (a b : FieldLeanRat) : Prop := lt a b ∨ a = b

instance : Add FieldLeanRat := ⟨add⟩
instance : Sub FieldLeanRat := ⟨sub⟩
instance : Neg FieldLeanRat := ⟨neg⟩
instance : Mul FieldLeanRat := ⟨mul⟩
instance : Div FieldLeanRat := ⟨div⟩
instance : LT FieldLeanRat  := ⟨lt⟩
instance : LE FieldLeanRat  := ⟨le⟩

private theorem add_cross_mul (a b : FieldLeanRat) :
    (add a b).num * Int.ofNat (a.den * b.den) =
      (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (add a b).den :=
  mkRat_cross_mul _ _ (fl_nat_mul_pos a.den_pos b.den_pos)

private theorem mul_cross_mul (a b : FieldLeanRat) :
    (mul a b).num * Int.ofNat (a.den * b.den) =
      (a.num * b.num) * Int.ofNat (mul a b).den :=
  mkRat_cross_mul _ _ (fl_nat_mul_pos a.den_pos b.den_pos)

private theorem add_assoc_rat (a b c : FieldLeanRat) : add (add a b) c = add a (add b c) := by
  have hd_ab : 0 < a.den * b.den := fl_nat_mul_pos a.den_pos b.den_pos
  have hd_bc : 0 < b.den * c.den := fl_nat_mul_pos b.den_pos c.den_pos
  have hd_abc : 0 < (a.den * b.den) * c.den := fl_nat_mul_pos hd_ab c.den_pos
  have hd_abc' : 0 < a.den * (b.den * c.den) := fl_nat_mul_pos a.den_pos hd_bc
  have hl : add (add a b) c =
      mkRat ((a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat c.den +
             c.num * Int.ofNat (a.den * b.den))
            ((a.den * b.den) * c.den) hd_abc := by
    apply eq_mkRat_of_cross_mul hd_abc
    have h1 := add_cross_mul (add a b) c
    have h2 := add_cross_mul a b
    have hden_ab_ne : Int.ofNat (add a b).den ≠ 0 := by
      intro h0
      have hdp := (add a b).den_pos
      rw [Int.ofNat.inj h0] at hdp
      exact nomatch hdp
    apply fl_int_mul_right_cancel hden_ab_ne
    change ((add (add a b) c).num * (Int.ofNat (a.den * b.den) * Int.ofNat c.den)) *
        Int.ofNat (add a b).den =
      (((a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat c.den +
        c.num * Int.ofNat (a.den * b.den)) * Int.ofNat (add (add a b) c).den) *
        Int.ofNat (add a b).den
    have hstep1 : ((add (add a b) c).num * (Int.ofNat (a.den * b.den) * Int.ofNat c.den)) *
            Int.ofNat (add a b).den =
          ((add (add a b) c).num * Int.ofNat ((add a b).den * c.den)) *
            Int.ofNat (a.den * b.den) := by
      have ha1 : Int.ofNat (a.den * b.den) * Int.ofNat c.den * Int.ofNat (add a b).den =
          Int.ofNat ((add a b).den * c.den) * Int.ofNat (a.den * b.den) := by
        rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat c.den) (Int.ofNat (add a b).den),
            fl_int_mul_comm (Int.ofNat (a.den * b.den)) _, ← fl_int_ofNat_mul]
        exact congrArg (fun x => x * Int.ofNat (a.den * b.den)) (fl_int_ofNat_mul _ _).symm
      rw [fl_int_mul_assoc, ha1, ← fl_int_mul_assoc]
    calc ((add (add a b) c).num * (Int.ofNat (a.den * b.den) * Int.ofNat c.den)) *
            Int.ofNat (add a b).den
      _ = ((add (add a b) c).num * Int.ofNat ((add a b).den * c.den)) *
            Int.ofNat (a.den * b.den) := hstep1
      _ = (((add a b).num * Int.ofNat c.den + c.num * Int.ofNat (add a b).den) *
            Int.ofNat (add (add a b) c).den) * Int.ofNat (a.den * b.den) := by rw [h1]
      _ = (((add a b).num * Int.ofNat (a.den * b.den)) * Int.ofNat c.den +
            c.num * Int.ofNat (a.den * b.den) * Int.ofNat (add a b).den) *
            Int.ofNat (add (add a b) c).den := by
        rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (add (add a b) c).den) _,
            ← fl_int_mul_assoc, fl_int_add_mul]
        congr 1
        congr 1
        · rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat c.den) _, ← fl_int_mul_assoc]
        · rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (add a b).den) _, ← fl_int_mul_assoc]
      _ = ((((a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (add a b).den) *
            Int.ofNat c.den) + c.num * Int.ofNat (a.den * b.den) * Int.ofNat (add a b).den) *
            Int.ofNat (add (add a b) c).den := by rw [h2]
      _ = (((a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat c.den +
            c.num * Int.ofNat (a.den * b.den)) * Int.ofNat (add (add a b) c).den) *
            Int.ofNat (add a b).den := by
        rw [fl_int_mul_assoc _ (Int.ofNat (add (add a b) c).den) (Int.ofNat (add a b).den),
            fl_int_mul_comm (Int.ofNat (add (add a b) c).den) (Int.ofNat (add a b).den),
            ← fl_int_mul_assoc, fl_int_add_mul, fl_int_add_mul]
        congr 1
        rw [← fl_int_add_mul _ _ (Int.ofNat ((add a b).add c).den)]
        congr 1
        rw [← fl_int_add_mul _ _ (Int.ofNat (add a b).den),
            fl_int_mul_assoc (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den),
            fl_int_mul_comm (Int.ofNat (add a b).den) (Int.ofNat c.den),
            ← fl_int_mul_assoc,
            ← fl_int_add_mul _ _ (Int.ofNat (add a b).den)]
  have hr : add a (add b c) =
      mkRat (a.num * Int.ofNat (b.den * c.den) +
             (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat a.den)
            (a.den * (b.den * c.den)) hd_abc' := by
    apply eq_mkRat_of_cross_mul hd_abc'
    have h1 := add_cross_mul a (add b c)
    have h2 := add_cross_mul b c
    have hden_bc_ne : Int.ofNat (add b c).den ≠ 0 := by
      intro h0
      have hdp := (add b c).den_pos
      rw [Int.ofNat.inj h0] at hdp
      exact nomatch hdp
    apply fl_int_mul_right_cancel hden_bc_ne
    change ((add a (add b c)).num * (Int.ofNat a.den * Int.ofNat (b.den * c.den))) *
        Int.ofNat (add b c).den =
      ((a.num * Int.ofNat (b.den * c.den) +
        (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat a.den) *
        Int.ofNat (add a (add b c)).den) * Int.ofNat (add b c).den
    have hstep1 : ((add a (add b c)).num * (Int.ofNat a.den * Int.ofNat (b.den * c.den))) *
            Int.ofNat (add b c).den =
          ((add a (add b c)).num * Int.ofNat (a.den * (add b c).den)) *
            Int.ofNat (b.den * c.den) := by
      have ha1 : Int.ofNat a.den * Int.ofNat (b.den * c.den) * Int.ofNat (add b c).den =
          Int.ofNat (a.den * (add b c).den) * Int.ofNat (b.den * c.den) := by
        rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (b.den * c.den)) (Int.ofNat (add b c).den),
            ← fl_int_mul_assoc, ← fl_int_ofNat_mul]
        exact congrArg (fun x => x * Int.ofNat (b.den * c.den)) (fl_int_ofNat_mul _ _).symm
      rw [fl_int_mul_assoc, ha1, ← fl_int_mul_assoc]
    calc ((add a (add b c)).num * (Int.ofNat a.den * Int.ofNat (b.den * c.den))) *
            Int.ofNat (add b c).den
      _ = ((add a (add b c)).num * Int.ofNat (a.den * (add b c).den)) *
            Int.ofNat (b.den * c.den) := hstep1
      _ = ((a.num * Int.ofNat (add b c).den + (add b c).num * Int.ofNat a.den) *
            Int.ofNat (add a (add b c)).den) * Int.ofNat (b.den * c.den) := by rw [h1]
      _ = (a.num * Int.ofNat (b.den * c.den) * Int.ofNat (add b c).den +
            ((add b c).num * Int.ofNat (b.den * c.den)) * Int.ofNat a.den) *
            Int.ofNat (add a (add b c)).den := by
        rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (add a (add b c)).den) _,
            ← fl_int_mul_assoc, fl_int_add_mul]
        congr 1
        congr 1
        · rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (add b c).den) _, ← fl_int_mul_assoc]
        · rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat a.den) _, ← fl_int_mul_assoc]
      _ = (a.num * Int.ofNat (b.den * c.den) * Int.ofNat (add b c).den +
            ((b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat (add b c).den) *
            Int.ofNat a.den) * Int.ofNat (add a (add b c)).den := by rw [h2]
      _ = ((a.num * Int.ofNat (b.den * c.den) +
            (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat a.den) *
            Int.ofNat (add a (add b c)).den) * Int.ofNat (add b c).den := by
        rw [fl_int_mul_assoc _ (Int.ofNat (add a (add b c)).den) (Int.ofNat (add b c).den),
            fl_int_mul_comm (Int.ofNat (add a (add b c)).den) (Int.ofNat (add b c).den),
            ← fl_int_mul_assoc, fl_int_add_mul, fl_int_add_mul]
        congr 1
        rw [← fl_int_add_mul _ _ (Int.ofNat (a.add (b.add c)).den)]
        congr 1
        rw [← fl_int_add_mul _ _ (Int.ofNat (b.add c).den),
            fl_int_mul_assoc (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den),
            fl_int_mul_comm (Int.ofNat (b.add c).den) (Int.ofNat a.den),
            ← fl_int_mul_assoc,
            ← fl_int_add_mul _ _ (Int.ofNat (b.add c).den)]
  rw [hl, hr]
  apply mkRat_eq_mkRat
  have hden_eq : (a.den * b.den) * c.den = a.den * (b.den * c.den) := fl_nat_mul_assoc _ _ _
  rw [hden_eq]
  congr 1
  rw [fl_int_add_mul, fl_int_add_mul, fl_int_add_assoc,
      fl_int_mul_assoc a.num, fl_int_mul_assoc b.num, fl_int_mul_assoc c.num,
      ← fl_int_ofNat_mul, ← fl_int_ofNat_mul,
      fl_int_mul_assoc b.num,
      fl_int_mul_comm (Int.ofNat a.den) (Int.ofNat c.den),
      fl_int_mul_comm (Int.ofNat a.den) (Int.ofNat b.den)]

private theorem add_comm_rat (a b : FieldLeanRat) : add a b = add b a := by
  unfold add
  apply mkRat_eq_mkRat
  rw [fl_int_add_comm, Nat.mul_comm a.den b.den]

private theorem zero_add_rat (a : FieldLeanRat) : add zero a = a := by
  symm
  apply eq_mkRat_of_cross_mul (fl_nat_mul_pos (Nat.succ_pos 0) a.den_pos)
  change a.num * Int.ofNat (1 * a.den) = (0 * Int.ofNat a.den + a.num * Int.ofNat 1) * Int.ofNat a.den
  rw [Nat.one_mul, fl_int_zero_mul, fl_int_zero_add]
  change a.num * Int.ofNat a.den = a.num * (1 : Int) * Int.ofNat a.den
  rw [fl_int_mul_one]

private theorem add_zero_rat (a : FieldLeanRat) : add a zero = a := by
  rw [add_comm_rat, zero_add_rat]

private theorem neg_add_cancel_rat (a : FieldLeanRat) : add (neg a) a = zero := by
  symm
  apply eq_mkRat_of_cross_mul (fl_nat_mul_pos a.den_pos a.den_pos)
  change (0 : Int) * Int.ofNat (a.den * a.den) =
    ((-a.num) * Int.ofNat a.den + a.num * Int.ofNat a.den) * Int.ofNat 1
  rw [fl_int_zero_mul, ← fl_int_add_mul, fl_int_neg_add_cancel, fl_int_zero_mul]
  change (0 : Int) = (0 : Int) * (1 : Int)
  rw [fl_int_mul_one]

private theorem add_neg_cancel_rat (a : FieldLeanRat) : add a (neg a) = zero := by
  rw [add_comm_rat, neg_add_cancel_rat]

private theorem mul_comm_rat (a b : FieldLeanRat) : mul a b = mul b a := by
  unfold mul
  apply mkRat_eq_mkRat
  rw [fl_int_mul_comm a.num b.num, Nat.mul_comm a.den b.den]

private theorem mul_assoc_rat (a b c : FieldLeanRat) : mul (mul a b) c = mul a (mul b c) := by
  have hd_ab : 0 < a.den * b.den := fl_nat_mul_pos a.den_pos b.den_pos
  have hd_bc : 0 < b.den * c.den := fl_nat_mul_pos b.den_pos c.den_pos
  have hd_abc : 0 < (a.den * b.den) * c.den := fl_nat_mul_pos hd_ab c.den_pos
  have hd_abc' : 0 < a.den * (b.den * c.den) := fl_nat_mul_pos a.den_pos hd_bc
  have hl : mul (mul a b) c = mkRat ((a.num * b.num) * c.num) ((a.den * b.den) * c.den) hd_abc := by
    apply eq_mkRat_of_cross_mul hd_abc
    have h1 := mul_cross_mul (mul a b) c
    have h2 := mul_cross_mul a b
    have hden_ab_ne : Int.ofNat (mul a b).den ≠ 0 := by
      intro h0
      have hdp := (mul a b).den_pos
      rw [Int.ofNat.inj h0] at hdp
      exact nomatch hdp
    apply fl_int_mul_right_cancel hden_ab_ne
    calc ((mul (mul a b) c).num * Int.ofNat ((a.den * b.den) * c.den)) * Int.ofNat (mul a b).den
      _ = ((mul (mul a b) c).num * Int.ofNat ((mul a b).den * c.den)) * Int.ofNat (a.den * b.den) := by
        have ha1 : Int.ofNat (a.den * b.den) * Int.ofNat c.den * Int.ofNat (mul a b).den =
            Int.ofNat ((mul a b).den * c.den) * Int.ofNat (a.den * b.den) := by
          rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat c.den) (Int.ofNat (mul a b).den),
              fl_int_mul_comm (Int.ofNat (a.den * b.den)) _, ← fl_int_ofNat_mul]
          exact congrArg (fun x => x * Int.ofNat (a.den * b.den)) (fl_int_ofNat_mul _ _).symm
        rw [← fl_int_ofNat_mul (a.den * b.den) c.den, fl_int_mul_assoc, ha1, ← fl_int_mul_assoc]
      _ = (((mul a b).num * c.num) * Int.ofNat (mul (mul a b) c).den) * Int.ofNat (a.den * b.den) := by
        rw [h1]
      _ = (((mul a b).num * Int.ofNat (a.den * b.den)) * c.num) * Int.ofNat (mul (mul a b) c).den := by
        rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (mul (mul a b) c).den) _,
            ← fl_int_mul_assoc, fl_int_mul_assoc (mul a b).num,
            fl_int_mul_comm c.num (Int.ofNat (a.den * b.den)), ← fl_int_mul_assoc]
      _ = (((a.num * b.num) * Int.ofNat (mul a b).den) * c.num) * Int.ofNat (mul (mul a b) c).den := by
        rw [h2]
      _ = (((a.num * b.num) * c.num) * Int.ofNat (mul (mul a b) c).den) * Int.ofNat (mul a b).den := by
        rw [fl_int_mul_assoc (a.num * b.num) (Int.ofNat (mul a b).den) c.num,
            fl_int_mul_comm (Int.ofNat (mul a b).den) c.num,
            ← fl_int_mul_assoc (a.num * b.num) c.num (Int.ofNat (mul a b).den),
            fl_int_mul_assoc (a.num * b.num * c.num) (Int.ofNat (mul a b).den) _,
            fl_int_mul_comm (Int.ofNat (mul a b).den) _,
            ← fl_int_mul_assoc]
  have hr : mul a (mul b c) = mkRat (a.num * (b.num * c.num)) (a.den * (b.den * c.den)) hd_abc' := by
    apply eq_mkRat_of_cross_mul hd_abc'
    have h1 := mul_cross_mul a (mul b c)
    have h2 := mul_cross_mul b c
    have hden_bc_ne : Int.ofNat (mul b c).den ≠ 0 := by
      intro h0
      have hdp := (mul b c).den_pos
      rw [Int.ofNat.inj h0] at hdp
      exact nomatch hdp
    apply fl_int_mul_right_cancel hden_bc_ne
    calc ((mul a (mul b c)).num * Int.ofNat (a.den * (b.den * c.den))) * Int.ofNat (mul b c).den
      _ = ((mul a (mul b c)).num * Int.ofNat (a.den * (mul b c).den)) * Int.ofNat (b.den * c.den) := by
        have ha1 : Int.ofNat a.den * Int.ofNat (b.den * c.den) * Int.ofNat (mul b c).den =
            Int.ofNat (a.den * (mul b c).den) * Int.ofNat (b.den * c.den) := by
          rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (b.den * c.den)) (Int.ofNat (mul b c).den),
              ← fl_int_mul_assoc, ← fl_int_ofNat_mul]
          exact congrArg (fun x => x * Int.ofNat (b.den * c.den)) (fl_int_ofNat_mul _ _).symm
        rw [← fl_int_ofNat_mul a.den (b.den * c.den), fl_int_mul_assoc, ha1, ← fl_int_mul_assoc]
      _ = ((a.num * (mul b c).num) * Int.ofNat (mul a (mul b c)).den) * Int.ofNat (b.den * c.den) := by
        rw [h1]
      _ = (a.num * ((mul b c).num * Int.ofNat (b.den * c.den))) * Int.ofNat (mul a (mul b c)).den := by
        rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (mul a (mul b c)).den) _,
            ← fl_int_mul_assoc, fl_int_mul_assoc a.num]
      _ = (a.num * ((b.num * c.num) * Int.ofNat (mul b c).den)) * Int.ofNat (mul a (mul b c)).den := by
        rw [h2]
      _ = ((a.num * (b.num * c.num)) * Int.ofNat (mul a (mul b c)).den) * Int.ofNat (mul b c).den := by
        rw [fl_int_mul_assoc a.num (b.num * c.num * Int.ofNat (mul b c).den) _,
            fl_int_mul_assoc (b.num * c.num) (Int.ofNat (mul b c).den) _,
            fl_int_mul_comm (Int.ofNat (mul b c).den) _,
            ← fl_int_mul_assoc (b.num * c.num) _ (Int.ofNat (mul b c).den),
            ← fl_int_mul_assoc a.num (b.num * c.num * Int.ofNat (a.mul (b.mul c)).den) _,
            ← fl_int_mul_assoc a.num (b.num * c.num) _]
  rw [hl, hr]
  apply mkRat_eq_mkRat
  rw [fl_int_mul_assoc (a.num * b.num) c.num, fl_int_mul_assoc a.num b.num,
      fl_int_mul_assoc a.num (b.num * c.num), fl_int_mul_assoc b.num c.num, fl_nat_mul_assoc]

private theorem one_mul_rat (a : FieldLeanRat) : mul one a = a := by
  symm
  apply eq_mkRat_of_cross_mul (fl_nat_mul_pos (Nat.succ_pos 0) a.den_pos)
  change a.num * Int.ofNat (1 * a.den) = ((1 : Int) * a.num) * Int.ofNat a.den
  rw [Nat.one_mul, fl_int_one_mul]

private theorem mul_one_rat (a : FieldLeanRat) : mul a one = a := by
  rw [mul_comm_rat, one_mul_rat]

private theorem mul_inv_cancel_rat {a : FieldLeanRat} (ha : a ≠ zero) : mul a (inv a) = one := by
  symm
  have hnum_ne : a.num ≠ 0 := by
    intro h0
    apply ha
    apply eq_of_cross_mul
    change a.num * Int.ofNat 1 = (0 : Int) * Int.ofNat a.den
    rw [h0, fl_int_zero_mul, fl_int_zero_mul]
  unfold inv
  cases h : a.num with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hnum_ne h)
    | succ n =>
      have hd_pos : 0 < a.den * (mkRat (Int.ofNat a.den) (n + 1) (Nat.succ_pos n)).den :=
        fl_nat_mul_pos a.den_pos (mkRat (Int.ofNat a.den) (n + 1) (Nat.succ_pos n)).den_pos
      apply eq_mkRat_of_cross_mul hd_pos
      have hmk := mkRat_cross_mul (Int.ofNat a.den) (n + 1) (Nat.succ_pos n)
      change (1 : Int) * Int.ofNat (a.den * (mkRat (Int.ofNat a.den) (n + 1) (Nat.succ_pos n)).den) =
        (a.num * (mkRat (Int.ofNat a.den) (n + 1) (Nat.succ_pos n)).num) * Int.ofNat 1
      have h1 : (Int.ofNat (n + 1) * (mkRat (Int.ofNat a.den) (n + 1) (Nat.succ_pos n)).num) * Int.ofNat 1 =
          Int.ofNat (n + 1) * (mkRat (Int.ofNat a.den) (n + 1) (Nat.succ_pos n)).num :=
        fl_int_mul_one _
      rw [h, fl_int_one_mul, h1, fl_int_mul_comm (Int.ofNat (n + 1)), hmk,
          fl_int_ofNat_mul]
  | negSucc n =>
    have hd_pos : 0 < a.den * (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).den :=
      fl_nat_mul_pos a.den_pos (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).den_pos
    apply eq_mkRat_of_cross_mul hd_pos
    have hmk := mkRat_cross_mul (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)
    change (1 : Int) * Int.ofNat (a.den * (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).den) =
      (a.num * (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).num) * Int.ofNat 1
    have h1 : (Int.negSucc n * (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).num) * Int.ofNat 1 =
        Int.negSucc n * (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).num :=
      fl_int_mul_one _
    rw [h, fl_int_one_mul, h1]
    have hneg_eq : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [hneg_eq, fl_int_neg_mul]
    have hnn : -(-(Int.ofNat a.den * Int.ofNat (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).den)) =
        Int.ofNat (a.den * (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).den) := by
      rw [fl_int_ofNat_mul, ← fl_int_subNatNat_zero_right, fl_int_subNatNat_neg, fl_int_subNatNat_neg]
    calc Int.ofNat (a.den * (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).den)
      _ = -(-(Int.ofNat a.den * Int.ofNat (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).den)) :=
        hnn.symm
      _ = -((-(Int.ofNat a.den)) * Int.ofNat (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).den) := by
        rw [fl_int_neg_mul]
      _ = -((mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).num * Int.ofNat (n + 1)) := by
        rw [← hmk]
      _ = -(Int.ofNat (n + 1) * (mkRat (-(Int.ofNat a.den)) (n + 1) (Nat.succ_pos n)).num) := by
        rw [fl_int_mul_comm]

private theorem inv_mul_cancel_rat {a : FieldLeanRat} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm_rat]
  exact mul_inv_cancel_rat ha

private theorem left_distrib_rat (a b c : FieldLeanRat) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  have hd_bc : 0 < b.den * c.den := fl_nat_mul_pos b.den_pos c.den_pos
  have hd_l : 0 < a.den * (b.den * c.den) := fl_nat_mul_pos a.den_pos hd_bc
  have hd_ab : 0 < a.den * b.den := fl_nat_mul_pos a.den_pos b.den_pos
  have hd_ac : 0 < a.den * c.den := fl_nat_mul_pos a.den_pos c.den_pos
  have hd_r : 0 < (a.den * b.den) * (a.den * c.den) := fl_nat_mul_pos hd_ab hd_ac
  have hl : mul a (add b c) =
      mkRat (a.num * (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den))
            (a.den * (b.den * c.den)) hd_l := by
    apply eq_mkRat_of_cross_mul hd_l
    have h1 := mul_cross_mul a (add b c)
    have h2 := add_cross_mul b c
    have hden_bc_ne : Int.ofNat (add b c).den ≠ 0 := by
      intro h0
      have hdp := (add b c).den_pos
      rw [Int.ofNat.inj h0] at hdp
      exact nomatch hdp
    apply fl_int_mul_right_cancel hden_bc_ne
    calc ((mul a (add b c)).num * Int.ofNat (a.den * (b.den * c.den))) * Int.ofNat (add b c).den
      _ = ((mul a (add b c)).num * Int.ofNat (a.den * (add b c).den)) * Int.ofNat (b.den * c.den) := by
        have ha1 : Int.ofNat a.den * Int.ofNat (b.den * c.den) * Int.ofNat (add b c).den =
            Int.ofNat (a.den * (add b c).den) * Int.ofNat (b.den * c.den) := by
          rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (b.den * c.den)) (Int.ofNat (add b c).den),
              ← fl_int_mul_assoc, ← fl_int_ofNat_mul]
          exact congrArg (fun x => x * Int.ofNat (b.den * c.den)) (fl_int_ofNat_mul _ _).symm
        rw [← fl_int_ofNat_mul a.den (b.den * c.den), fl_int_mul_assoc, ha1, ← fl_int_mul_assoc]
      _ = ((a.num * (add b c).num) * Int.ofNat (mul a (add b c)).den) * Int.ofNat (b.den * c.den) := by
        rw [h1]
      _ = (a.num * ((add b c).num * Int.ofNat (b.den * c.den))) * Int.ofNat (mul a (add b c)).den := by
        rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (mul a (add b c)).den) _,
            ← fl_int_mul_assoc, fl_int_mul_assoc a.num]
      _ = (a.num * ((b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat (add b c).den)) *
            Int.ofNat (mul a (add b c)).den := by rw [h2]
      _ = ((a.num * (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den)) *
            Int.ofNat (mul a (add b c)).den) * Int.ofNat (add b c).den := by
        rw [fl_int_mul_assoc a.num ((b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat (add b c).den) _,
            fl_int_mul_assoc (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) (Int.ofNat (add b c).den) _,
            fl_int_mul_comm (Int.ofNat (add b c).den) _,
            ← fl_int_mul_assoc (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) _ (Int.ofNat (add b c).den),
            ← fl_int_mul_assoc a.num ((b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat (mul a (add b c)).den) _,
            ← fl_int_mul_assoc a.num (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) _]
  have hr : add (mul a b) (mul a c) =
      mkRat ((a.num * b.num) * Int.ofNat (a.den * c.den) +
             (a.num * c.num) * Int.ofNat (a.den * b.den))
            ((a.den * b.den) * (a.den * c.den)) hd_r := by
    apply eq_mkRat_of_cross_mul hd_r
    have h1 := add_cross_mul (mul a b) (mul a c)
    have h2 := mul_cross_mul a b
    have h3 := mul_cross_mul a c
    have hden_ne : Int.ofNat (mul a b).den * Int.ofNat (mul a c).den ≠ 0 := by
      intro h0
      have habs := congrArg Int.natAbs h0
      rw [fl_int_natAbs_mul] at habs
      cases fl_nat_eq_zero_of_mul_eq_zero habs with
      | inl h01 =>
        change (mul a b).den = 0 at h01
        have hdp := (mul a b).den_pos; rw [h01] at hdp; exact nomatch hdp
      | inr h02 =>
        change (mul a c).den = 0 at h02
        have hdp := (mul a c).den_pos; rw [h02] at hdp; exact nomatch hdp
    apply fl_int_mul_right_cancel hden_ne
    have hswap : Int.ofNat ((a.den * b.den) * (a.den * c.den)) *
        (Int.ofNat (mul a b).den * Int.ofNat (mul a c).den) =
      Int.ofNat ((mul a b).den * (mul a c).den) *
        (Int.ofNat (a.den * b.den) * Int.ofNat (a.den * c.den)) := by
      rw [← fl_int_ofNat_mul (mul a b).den (mul a c).den,
          ← fl_int_ofNat_mul (a.den * b.den) (a.den * c.den),
          fl_int_mul_comm]
    calc ((add (mul a b) (mul a c)).num * Int.ofNat ((a.den * b.den) * (a.den * c.den))) *
            (Int.ofNat (mul a b).den * Int.ofNat (mul a c).den)
      _ = ((add (mul a b) (mul a c)).num * Int.ofNat ((mul a b).den * (mul a c).den)) *
            (Int.ofNat (a.den * b.den) * Int.ofNat (a.den * c.den)) := by
        rw [fl_int_mul_assoc, hswap, ← fl_int_mul_assoc]
      _ = (((mul a b).num * Int.ofNat (mul a c).den + (mul a c).num * Int.ofNat (mul a b).den) *
            Int.ofNat (add (mul a b) (mul a c)).den) *
            (Int.ofNat (a.den * b.den) * Int.ofNat (a.den * c.den)) := by rw [h1]
      _ = (((mul a b).num * Int.ofNat (a.den * b.den)) * (Int.ofNat (a.den * c.den) * Int.ofNat (mul a c).den) +
            ((mul a c).num * Int.ofNat (a.den * c.den)) * (Int.ofNat (a.den * b.den) * Int.ofNat (mul a b).den)) *
            Int.ofNat (add (mul a b) (mul a c)).den := by
        rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat (add (mul a b) (mul a c)).den) _,
            ← fl_int_mul_assoc, fl_int_add_mul]
        congr 1
        congr 1
        · rw [fl_int_mul_assoc (mul a b).num, fl_int_mul_assoc (mul a b).num,
              fl_int_mul_comm (Int.ofNat (mul a c).den) (Int.ofNat (a.den * b.den) * Int.ofNat (a.den * c.den)),
              fl_int_mul_assoc (Int.ofNat (a.den * b.den))]
        · rw [fl_int_mul_assoc (mul a c).num, fl_int_mul_assoc (mul a c).num,
              fl_int_mul_comm (Int.ofNat (a.den * b.den)) (Int.ofNat (a.den * c.den)),
              fl_int_mul_comm (Int.ofNat (mul a b).den) (Int.ofNat (a.den * c.den) * Int.ofNat (a.den * b.den)),
              fl_int_mul_assoc (Int.ofNat (a.den * c.den))]
      _ = (((a.num * b.num) * Int.ofNat (mul a b).den) * (Int.ofNat (a.den * c.den) * Int.ofNat (mul a c).den) +
            ((a.num * c.num) * Int.ofNat (mul a c).den) * (Int.ofNat (a.den * b.den) * Int.ofNat (mul a b).den)) *
            Int.ofNat (add (mul a b) (mul a c)).den := by rw [h2, h3]
      _ = (((a.num * b.num) * Int.ofNat (a.den * c.den) + (a.num * c.num) * Int.ofNat (a.den * b.den)) *
            Int.ofNat (add (mul a b) (mul a c)).den) *
            (Int.ofNat (mul a b).den * Int.ofNat (mul a c).den) := by
        rw [fl_int_mul_assoc _ (Int.ofNat (add (mul a b) (mul a c)).den) _,
            fl_int_mul_comm (Int.ofNat (add (mul a b) (mul a c)).den) (Int.ofNat (mul a b).den * Int.ofNat (mul a c).den),
            ← fl_int_mul_assoc, fl_int_add_mul]
        congr 1
        rw [fl_int_add_mul]
        congr 1
        · calc (a.num * b.num * Int.ofNat (mul a b).den) * Int.ofNat (a.den * c.den) * Int.ofNat (mul a c).den * Int.ofNat (add (mul a b) (mul a c)).den
            _ = (a.num * b.num) * ((Int.ofNat (mul a b).den * (Int.ofNat (a.den * c.den) * Int.ofNat (mul a c).den)) * Int.ofNat (add (mul a b) (mul a c)).den) := by
              rw [fl_int_mul_assoc (a.num * b.num * Int.ofNat (mul a b).den),
                  fl_int_mul_assoc (a.num * b.num), fl_int_mul_assoc (a.num * b.num)]
            _ = (a.num * b.num) * ((Int.ofNat (a.den * c.den) * (Int.ofNat (mul a b).den * Int.ofNat (mul a c).den)) * Int.ofNat (add (mul a b) (mul a c)).den) := by
              rw [← fl_int_mul_assoc (Int.ofNat (mul a b).den) (Int.ofNat (a.den * c.den)),
                  fl_int_mul_comm (Int.ofNat (mul a b).den) (Int.ofNat (a.den * c.den)),
                  fl_int_mul_assoc (Int.ofNat (a.den * c.den))]
            _ = (a.num * b.num * Int.ofNat (a.den * c.den)) * (Int.ofNat (mul a b).den * Int.ofNat (mul a c).den * Int.ofNat (add (mul a b) (mul a c)).den) := by
              rw [fl_int_mul_assoc (Int.ofNat (a.den * c.den)), ← fl_int_mul_assoc (a.num * b.num)]
        · calc (a.num * c.num * Int.ofNat (mul a c).den) * (Int.ofNat (a.den * b.den) * Int.ofNat (mul a b).den) * Int.ofNat (add (mul a b) (mul a c)).den
            _ = (a.num * c.num) * ((Int.ofNat (mul a c).den * (Int.ofNat (a.den * b.den) * Int.ofNat (mul a b).den)) * Int.ofNat (add (mul a b) (mul a c)).den) := by
              rw [fl_int_mul_assoc (a.num * c.num), fl_int_mul_assoc (a.num * c.num)]
            _ = (a.num * c.num) * ((Int.ofNat (a.den * b.den) * (Int.ofNat (mul a b).den * Int.ofNat (mul a c).den)) * Int.ofNat (add (mul a b) (mul a c)).den) := by
              rw [fl_int_mul_comm (Int.ofNat (mul a c).den) (Int.ofNat (a.den * b.den) * Int.ofNat (mul a b).den),
                  fl_int_mul_assoc (Int.ofNat (a.den * b.den))]
            _ = (a.num * c.num * Int.ofNat (a.den * b.den)) * (Int.ofNat (mul a b).den * Int.ofNat (mul a c).den * Int.ofNat (add (mul a b) (mul a c)).den) := by
              rw [fl_int_mul_assoc (Int.ofNat (a.den * b.den)), ← fl_int_mul_assoc (a.num * c.num)]
  rw [hl, hr]
  apply mkRat_eq_mkRat
  rw [fl_int_mul_add, fl_int_add_mul, fl_int_add_mul]
  have hd_ab_of : Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den := (fl_int_ofNat_mul _ _).symm
  have hd_ac_of : Int.ofNat (a.den * c.den) = Int.ofNat a.den * Int.ofNat c.den := (fl_int_ofNat_mul _ _).symm
  have hd_bc_of : Int.ofNat (b.den * c.den) = Int.ofNat b.den * Int.ofNat c.den := (fl_int_ofNat_mul _ _).symm
  have hd_l_of : Int.ofNat (a.den * (b.den * c.den)) = Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den) := by
    rw [← fl_int_ofNat_mul, ← fl_int_ofNat_mul]
  have hd_r_of : Int.ofNat ((a.den * b.den) * (a.den * c.den)) =
      (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den) := by
    rw [← fl_int_ofNat_mul, ← fl_int_ofNat_mul, ← fl_int_ofNat_mul]
  rw [hd_ab_of, hd_ac_of, hd_l_of, hd_r_of]
  congr 1
  · have hswap1 : Int.ofNat c.den * ((Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den)) =
        (Int.ofNat a.den * Int.ofNat c.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
      have ha1 : Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den) =
          Int.ofNat a.den * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den) := by
        rw [fl_int_mul_assoc (Int.ofNat a.den), fl_int_mul_assoc (Int.ofNat a.den),
            fl_int_mul_comm (Int.ofNat b.den) (Int.ofNat a.den * Int.ofNat c.den),
            fl_int_mul_assoc (Int.ofNat a.den),
            fl_int_mul_comm (Int.ofNat c.den) (Int.ofNat b.den)]
      rw [ha1]
      calc Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den))
        _ = (Int.ofNat a.den * Int.ofNat a.den * Int.ofNat c.den) * (Int.ofNat b.den * Int.ofNat c.den) := by
          rw [← fl_int_mul_assoc (Int.ofNat c.den), fl_int_mul_comm (Int.ofNat c.den)]
        _ = (Int.ofNat a.den * Int.ofNat c.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
          rw [fl_int_mul_assoc (Int.ofNat a.den) (Int.ofNat a.den) (Int.ofNat c.den),
              fl_int_mul_comm (Int.ofNat a.den) (Int.ofNat c.den),
              ← fl_int_mul_assoc (Int.ofNat a.den) (Int.ofNat c.den) (Int.ofNat a.den)]
          rw [fl_int_mul_comm (Int.ofNat c.den) (Int.ofNat a.den)]
          exact fl_int_mul_assoc (Int.ofNat a.den * Int.ofNat c.den) (Int.ofNat a.den) (Int.ofNat b.den * Int.ofNat c.den)
    calc (a.num * (b.num * Int.ofNat c.den)) * ((Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den))
      _ = (a.num * b.num) * (Int.ofNat c.den * ((Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den))) := by
        rw [← fl_int_mul_assoc a.num b.num, fl_int_mul_assoc (a.num * b.num)]
      _ = (a.num * b.num) * ((Int.ofNat a.den * Int.ofNat c.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den))) := by
        rw [hswap1]
      _ = ((a.num * b.num) * (Int.ofNat a.den * Int.ofNat c.den)) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
        rw [← fl_int_mul_assoc]
  · have hswap2 : Int.ofNat b.den * ((Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den)) =
        (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
      have ha2 : Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den) =
          Int.ofNat a.den * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den) := by
        rw [fl_int_mul_assoc (Int.ofNat a.den), fl_int_mul_assoc (Int.ofNat a.den),
            fl_int_mul_comm (Int.ofNat b.den) (Int.ofNat a.den * Int.ofNat c.den),
            fl_int_mul_assoc (Int.ofNat a.den),
            fl_int_mul_comm (Int.ofNat c.den) (Int.ofNat b.den)]
      rw [ha2]
      calc Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den))
        _ = (Int.ofNat a.den * Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat b.den * Int.ofNat c.den) := by
          rw [← fl_int_mul_assoc (Int.ofNat b.den), fl_int_mul_comm (Int.ofNat b.den)]
        _ = (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
          rw [fl_int_mul_assoc (Int.ofNat a.den) (Int.ofNat a.den) (Int.ofNat b.den),
              fl_int_mul_comm (Int.ofNat a.den) (Int.ofNat b.den),
              ← fl_int_mul_assoc (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat a.den)]
          rw [fl_int_mul_comm (Int.ofNat b.den) (Int.ofNat a.den)]
          exact fl_int_mul_assoc (Int.ofNat a.den * Int.ofNat b.den) (Int.ofNat a.den) (Int.ofNat b.den * Int.ofNat c.den)
    calc (a.num * (c.num * Int.ofNat b.den)) * ((Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den))
      _ = (a.num * c.num) * (Int.ofNat b.den * ((Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den))) := by
        rw [← fl_int_mul_assoc a.num c.num, fl_int_mul_assoc (a.num * c.num)]
      _ = (a.num * c.num) * ((Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den))) := by
        rw [hswap2]
      _ = ((a.num * c.num) * (Int.ofNat a.den * Int.ofNat b.den)) * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
        rw [← fl_int_mul_assoc]

private theorem right_distrib_rat (a b c : FieldLeanRat) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm_rat (add a b) c, left_distrib_rat, mul_comm_rat c a, mul_comm_rat c b]

private theorem zero_lt_one_rat : lt zero one := by
  change (0 : Int) * Int.ofNat 1 < (1 : Int) * Int.ofNat 1
  rw [fl_int_zero_mul, fl_int_one_mul]
  exact (fl_int_ofNat_lt_ofNat_iff 0 1).mpr (Nat.succ_pos 0)

private theorem lt_irrefl_rat (a : FieldLeanRat) : ¬ lt a a :=
  fl_int_lt_irrefl _

private theorem lt_trans_rat {a b c : FieldLeanRat} (h1 : lt a b) (h2 : lt b c) : lt a c := by
  unfold lt at h1 h2 ⊢
  have hda_pos : (0 : Int) < Int.ofNat a.den := (fl_int_ofNat_lt_ofNat_iff 0 a.den).mpr a.den_pos
  have hdb_pos : (0 : Int) < Int.ofNat b.den := (fl_int_ofNat_lt_ofNat_iff 0 b.den).mpr b.den_pos
  have hdc_pos : (0 : Int) < Int.ofNat c.den := (fl_int_ofNat_lt_ofNat_iff 0 c.den).mpr c.den_pos
  apply fl_int_lt_of_mul_lt_mul_right hdb_pos
  have h1' : (a.num * Int.ofNat b.den) * Int.ofNat c.den <
      (b.num * Int.ofNat a.den) * Int.ofNat c.den :=
    fl_int_mul_lt_mul_of_pos_right hdc_pos h1
  have h2' : (b.num * Int.ofNat c.den) * Int.ofNat a.den <
      (c.num * Int.ofNat b.den) * Int.ofNat a.den :=
    fl_int_mul_lt_mul_of_pos_right hda_pos h2
  have heq1 : (a.num * Int.ofNat c.den) * Int.ofNat b.den = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by
    rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat c.den) (Int.ofNat b.den), ← fl_int_mul_assoc]
  have heq2 : (b.num * Int.ofNat a.den) * Int.ofNat c.den = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by
    rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← fl_int_mul_assoc]
  have heq3 : (c.num * Int.ofNat b.den) * Int.ofNat a.den = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    rw [fl_int_mul_assoc, fl_int_mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← fl_int_mul_assoc]
  rw [heq1]
  rw [heq2] at h1'
  rw [heq3] at h2'
  exact fl_int_lt_trans h1' h2'

private theorem lt_trichotomy_rat (a b : FieldLeanRat) : lt a b ∨ a = b ∨ lt b a := by
  unfold lt
  cases fl_int_lt_trichotomy (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den) with
  | inl h => exact Or.inl h
  | inr hor =>
    cases hor with
    | inl heq => exact Or.inr (Or.inl (eq_of_cross_mul heq))
    | inr hgt => exact Or.inr (Or.inr hgt)

private theorem add_lt_add_left_rat {a b : FieldLeanRat} (h : lt a b) (c : FieldLeanRat) :
    lt (add c a) (add c b) := by
  unfold lt at h ⊢
  have h1 := add_cross_mul c a
  have h2 := add_cross_mul c b
  have hd_pos : (0 : Int) < Int.ofNat (c.den * a.den) * Int.ofNat (c.den * b.den) :=
    fl_int_mul_pos
      ((fl_int_ofNat_lt_ofNat_iff 0 (c.den * a.den)).mpr (fl_nat_mul_pos c.den_pos a.den_pos))
      ((fl_int_ofNat_lt_ofNat_iff 0 (c.den * b.den)).mpr (fl_nat_mul_pos c.den_pos b.den_pos))
  apply fl_int_lt_of_mul_lt_mul_right hd_pos
  have hl : ((add c a).num * Int.ofNat (add c b).den) *
      (Int.ofNat (c.den * a.den) * Int.ofNat (c.den * b.den)) =
    ((c.num * Int.ofNat a.den + a.num * Int.ofNat c.den) * Int.ofNat (c.den * b.den)) *
      (Int.ofNat (add c a).den * Int.ofNat (add c b).den) := by
    calc ((add c a).num * Int.ofNat (add c b).den) *
            (Int.ofNat (c.den * a.den) * Int.ofNat (c.den * b.den))
      _ = ((add c a).num * Int.ofNat (c.den * a.den)) *
            (Int.ofNat (c.den * b.den) * Int.ofNat (add c b).den) := by
        rw [fl_int_mul_assoc (add c a).num,
            fl_int_mul_comm (Int.ofNat (add c b).den) (Int.ofNat (c.den * a.den) * Int.ofNat (c.den * b.den)),
            fl_int_mul_assoc (Int.ofNat (c.den * a.den)),
            ← fl_int_mul_assoc (add c a).num]
      _ = ((c.num * Int.ofNat a.den + a.num * Int.ofNat c.den) * Int.ofNat (add c a).den) *
            (Int.ofNat (c.den * b.den) * Int.ofNat (add c b).den) := by rw [h1]
      _ = ((c.num * Int.ofNat a.den + a.num * Int.ofNat c.den) * Int.ofNat (c.den * b.den)) *
            (Int.ofNat (add c a).den * Int.ofNat (add c b).den) := by
        rw [fl_int_mul_assoc, fl_int_mul_assoc,
            fl_int_mul_comm (Int.ofNat (add c a).den) (Int.ofNat (c.den * b.den) * Int.ofNat (add c b).den),
            fl_int_mul_assoc (Int.ofNat (c.den * b.den)),
            fl_int_mul_comm (Int.ofNat (add c b).den) (Int.ofNat (add c a).den)]
  have hr : ((add c b).num * Int.ofNat (add c a).den) *
      (Int.ofNat (c.den * a.den) * Int.ofNat (c.den * b.den)) =
    ((c.num * Int.ofNat b.den + b.num * Int.ofNat c.den) * Int.ofNat (c.den * a.den)) *
      (Int.ofNat (add c a).den * Int.ofNat (add c b).den) := by
    calc ((add c b).num * Int.ofNat (add c a).den) *
            (Int.ofNat (c.den * a.den) * Int.ofNat (c.den * b.den))
      _ = ((add c b).num * Int.ofNat (c.den * b.den)) *
            (Int.ofNat (c.den * a.den) * Int.ofNat (add c a).den) := by
        rw [fl_int_mul_assoc (add c b).num,
            fl_int_mul_comm (Int.ofNat (c.den * a.den)) (Int.ofNat (c.den * b.den)),
            fl_int_mul_comm (Int.ofNat (add c a).den) (Int.ofNat (c.den * b.den) * Int.ofNat (c.den * a.den)),
            fl_int_mul_assoc (Int.ofNat (c.den * b.den)),
            ← fl_int_mul_assoc (add c b).num]
      _ = ((c.num * Int.ofNat b.den + b.num * Int.ofNat c.den) * Int.ofNat (add c b).den) *
            (Int.ofNat (c.den * a.den) * Int.ofNat (add c a).den) := by rw [h2]
      _ = ((c.num * Int.ofNat b.den + b.num * Int.ofNat c.den) * Int.ofNat (c.den * a.den)) *
            (Int.ofNat (add c a).den * Int.ofNat (add c b).den) := by
        rw [fl_int_mul_assoc, fl_int_mul_assoc,
            fl_int_mul_comm (Int.ofNat (add c b).den) (Int.ofNat (c.den * a.den) * Int.ofNat (add c a).den),
            fl_int_mul_assoc (Int.ofNat (c.den * a.den))]
  rw [hl, hr]
  apply fl_int_mul_lt_mul_of_pos_right
    (fl_int_mul_pos
      ((fl_int_ofNat_lt_ofNat_iff 0 (add c a).den).mpr (add c a).den_pos)
      ((fl_int_ofNat_lt_ofNat_iff 0 (add c b).den).mpr (add c b).den_pos))
  rw [fl_int_add_mul, fl_int_add_mul, ← fl_int_ofNat_mul, ← fl_int_ofNat_mul]
  have hsame : (c.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat b.den) =
      (c.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat a.den) := by
    rw [fl_int_mul_assoc, fl_int_mul_assoc,
        fl_int_mul_comm (Int.ofNat a.den) (Int.ofNat c.den * Int.ofNat b.den),
        fl_int_mul_assoc (Int.ofNat c.den),
        fl_int_mul_comm (Int.ofNat b.den) (Int.ofNat a.den),
        ← fl_int_mul_assoc (Int.ofNat c.den) (Int.ofNat a.den) (Int.ofNat b.den),
        fl_int_mul_comm (Int.ofNat c.den * Int.ofNat a.den) (Int.ofNat b.den)]
  rw [hsame]
  apply fl_int_add_lt_add_left
  have hcc : (0 : Int) < Int.ofNat c.den * Int.ofNat c.den :=
    fl_int_mul_pos
      ((fl_int_ofNat_lt_ofNat_iff 0 c.den).mpr c.den_pos)
      ((fl_int_ofNat_lt_ofNat_iff 0 c.den).mpr c.den_pos)
  have hlt := fl_int_mul_lt_mul_of_pos_right hcc h
  have hl2 : (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat c.den) =
      (a.num * Int.ofNat c.den) * (Int.ofNat c.den * Int.ofNat b.den) := by
    rw [fl_int_mul_assoc, fl_int_mul_assoc,
        fl_int_mul_comm (Int.ofNat b.den) (Int.ofNat c.den * Int.ofNat c.den),
        fl_int_mul_assoc (Int.ofNat c.den)]
  have hr2 : (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat c.den) =
      (b.num * Int.ofNat c.den) * (Int.ofNat c.den * Int.ofNat a.den) := by
    rw [fl_int_mul_assoc, fl_int_mul_assoc,
        fl_int_mul_comm (Int.ofNat a.den) (Int.ofNat c.den * Int.ofNat c.den),
        fl_int_mul_assoc (Int.ofNat c.den)]
  rw [hl2, hr2] at hlt
  exact hlt

private theorem mul_pos_rat {a b : FieldLeanRat} (ha : lt zero a) (hb : lt zero b) :
    lt zero (mul a b) := by
  unfold lt at ha hb ⊢
  change (0 : Int) * Int.ofNat a.den < a.num * (1 : Int) at ha
  change (0 : Int) * Int.ofNat b.den < b.num * (1 : Int) at hb
  rw [fl_int_zero_mul, fl_int_mul_one] at ha hb
  change (0 : Int) * Int.ofNat (mul a b).den < (mul a b).num * (1 : Int)
  rw [fl_int_zero_mul, fl_int_mul_one]
  have hmk := mul_cross_mul a b
  apply fl_int_lt_of_mul_lt_mul_right
    ((fl_int_ofNat_lt_ofNat_iff 0 (a.den * b.den)).mpr (fl_nat_mul_pos a.den_pos b.den_pos))
  rw [fl_int_zero_mul, hmk]
  exact fl_int_mul_pos (fl_int_mul_pos ha hb)
    ((fl_int_ofNat_lt_ofNat_iff 0 (mul a b).den).mpr (mul a b).den_pos)

end FieldLeanRat

/-- Concrete zero-axiom `OrderedField` instance on `FieldLeanRat`. -/
instance instOrderedFieldRat : OrderedField FieldLeanRat where
  toAdd := inferInstance
  toSub := inferInstance
  toNeg := inferInstance
  toMul := inferInstance
  toDiv := inferInstance
  toLT  := inferInstance
  toLE  := inferInstance
  zero := FieldLeanRat.zero
  one  := FieldLeanRat.one
  inv  := FieldLeanRat.inv
  sub_def := fun _ _ => rfl
  div_def := fun _ _ => rfl
  le_def  := fun _ _ => Iff.rfl
  add_assoc := FieldLeanRat.add_assoc_rat
  add_comm  := FieldLeanRat.add_comm_rat
  zero_add  := FieldLeanRat.zero_add_rat
  add_zero  := FieldLeanRat.add_zero_rat
  neg_add_cancel := FieldLeanRat.neg_add_cancel_rat
  add_neg_cancel := FieldLeanRat.add_neg_cancel_rat
  mul_assoc := FieldLeanRat.mul_assoc_rat
  mul_comm  := FieldLeanRat.mul_comm_rat
  one_mul   := FieldLeanRat.one_mul_rat
  mul_one   := FieldLeanRat.mul_one_rat
  mul_inv_cancel := fun h => FieldLeanRat.mul_inv_cancel_rat h
  inv_mul_cancel := fun h => FieldLeanRat.inv_mul_cancel_rat h
  left_distrib  := FieldLeanRat.left_distrib_rat
  right_distrib := FieldLeanRat.right_distrib_rat
  zero_lt_one := FieldLeanRat.zero_lt_one_rat
  lt_irrefl   := FieldLeanRat.lt_irrefl_rat
  lt_trans    := fun h1 h2 => FieldLeanRat.lt_trans_rat h1 h2
  lt_trichotomy := FieldLeanRat.lt_trichotomy_rat
  add_lt_add_left := fun h c => FieldLeanRat.add_lt_add_left_rat h c
  mul_pos := fun ha hb => FieldLeanRat.mul_pos_rat ha hb

/-! ## Section 6: Concrete Non-Vacuity & Model-Instantiation Theorems -/

theorem field_lean_rat_zero_lt_one_third :
    (0 : FieldLeanRat) < (1 : FieldLeanRat) / 3 := by
  have h01 : (0 : FieldLeanRat) < 1 := OrderedField.zero_lt_one
  have h03 : (0 : FieldLeanRat) < 3 := orderedField_three_pos
  have h3_ne : (3 : FieldLeanRat) ≠ 0 := ne_of_gt h03
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos h01 (by
    cases OrderedField.lt_trichotomy (0 : FieldLeanRat) (inv 3) with
    | inl hpos => exact hpos
    | inr hor =>
      cases hor with
      | inl heq =>
        have h1 : (3 : FieldLeanRat) * inv 3 = 1 := mul_inv_cancel h3_ne
        rw [← heq, mul_zero] at h1
        exact False.elim (ne_of_gt h01 h1.symm)
      | inr hneg =>
        have hpos_neg : (0 : FieldLeanRat) < -(inv 3) := by
          have h := OrderedField.add_lt_add_left hneg (-(inv 3))
          rw [neg_add_cancel, add_zero] at h
          exact h
        have hmul_pos : (0 : FieldLeanRat) < (3 : FieldLeanRat) * (-(inv 3)) :=
          OrderedField.mul_pos h03 hpos_neg
        have hmul_eq : (3 : FieldLeanRat) * (-(inv 3)) = -((3 : FieldLeanRat) * inv 3) :=
          mul_neg 3 (inv 3)
        rw [hmul_eq, mul_inv_cancel h3_ne] at hmul_pos
        have h0_lt_neg1 : (0 : FieldLeanRat) < -(1 : FieldLeanRat) := hmul_pos
        have h1_lt_0 : (1 : FieldLeanRat) < 0 := by
          have h := OrderedField.add_lt_add_left h0_lt_neg1 (1 : FieldLeanRat)
          rw [add_zero, add_neg_cancel] at h
          exact h
        exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans h01 h1_lt_0)))

theorem field_lean_rat_complex_i_sq :
    (⟨0, 1⟩ : ComplexExt FieldLeanRat) * ⟨0, 1⟩ = -1 := by
  show (⟨(0 : FieldLeanRat) * 0 - 1 * 1, (0 : FieldLeanRat) * 1 + 1 * 0⟩ : ComplexExt FieldLeanRat) =
    ⟨-(1 : FieldLeanRat), -(0 : FieldLeanRat)⟩
  rw [zero_mul, one_mul, zero_mul, one_mul, add_zero, sub_eq_add_neg, zero_add, neg_zero]

instance instDecidableEqFieldLeanRat : DecidableEq FieldLeanRat := fun a b =>
  match inferInstanceAs (Decidable (a.num = b.num)), inferInstanceAs (Decidable (a.den = b.den)) with
  | isTrue hn, isTrue hd => isTrue (FieldLeanRat.ext hn hd)
  | isFalse hn, _ => isFalse (fun h => hn (congrArg FieldLeanRat.num h))
  | _, isFalse hd => isFalse (fun h => hd (congrArg FieldLeanRat.den h))

/-- Concrete ground carrier witness aliasing `instOrderedFieldRat` cleanly with zero axioms. -/
def instFormOrderedFieldRat : OrderedField FieldLeanRat :=
  instOrderedFieldRat

theorem field_lean_rat_formOrderedField_ground_witness :
    instFormOrderedFieldRat.toLT.lt
      instFormOrderedFieldRat.zero
      instFormOrderedFieldRat.one ∧
    instFormOrderedFieldRat.toAdd.add (1 : FieldLeanRat) (2 : FieldLeanRat) =
      (3 : FieldLeanRat) :=
  ⟨instFormOrderedFieldRat.zero_lt_one, rfl⟩

/-- Fast Euclidean division halving bound: for any `0 < m ≤ n`, `2 * (n % m) < n`.
    Each Euclidean step with `m ≤ n` therefore reduces the larger argument by more than half. -/
theorem flGcd_mod_halving {m n : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    2 * (n % m) < n := by
  have hmod_lt : n % m < m := Nat.mod_lt n hm
  have hdm : m * (n / m) + n % m = n := fl_nat_div_add_mod n m
  match hq : n / m with
  | 0 =>
    rw [hq, Nat.mul_zero, Nat.zero_add] at hdm
    exact False.elim (Nat.not_lt_of_ge hmn (hdm ▸ hmod_lt))
  | 1 =>
    rw [hq, Nat.mul_one] at hdm
    calc 2 * (n % m)
      _ = n % m + n % m := Nat.two_mul (n % m)
      _ < m + n % m := Nat.add_lt_add_right hmod_lt (n % m)
      _ = n := hdm
  | q + 2 =>
    have hle : m * (q + 2) ≤ n := by
      rw [← hdm, hq]
      exact Nat.le_add_right _ _
    have h2m_le : 2 * m ≤ m * (q + 2) := by
      rw [Nat.mul_comm 2 m]
      exact Nat.mul_le_mul_left m (Nat.le_add_left 2 q)
    calc 2 * (n % m)
      _ < 2 * m := Nat.mul_lt_mul_of_pos_left hmod_lt (Nat.succ_pos 1)
      _ ≤ m * (q + 2) := h2m_le
      _ ≤ n := hle

/-- Fuel-independence for `flGcdAux`: once the fuel strictly exceeds `m`, extra fuel does not
    change the computed GCD. -/
theorem flGcdAux_eq_of_lt_fuel : ∀ (k₁ k₂ m n : Nat), m < k₁ → m < k₂ →
    flGcdAux k₁ m n = flGcdAux k₂ m n
  | 0, _, _, _, h1, _ => nomatch h1
  | _, 0, _, _, _, h2 => nomatch h2
  | _ + 1, _ + 1, 0, _, _, _ => rfl
  | k₁ + 1, k₂ + 1, m + 1, n, h1, h2 => by
    have hmod_lt : n % (m + 1) < m + 1 := Nat.mod_lt n (Nat.succ_pos m)
    exact flGcdAux_eq_of_lt_fuel k₁ k₂ (n % (m + 1)) (m + 1)
      (Nat.lt_of_lt_of_le hmod_lt (Nat.le_of_succ_le_succ h1))
      (Nat.lt_of_lt_of_le hmod_lt (Nat.le_of_succ_le_succ h2))

/-- Exact Euclidean two-step termination bound: for `0 < m ≤ n`, after two Euclidean steps
    the new first argument is strictly less than `n / 2` (i.e. `2 * (n % m) < n`), so fuel
    `m + 1` always matches `flGcd m n`. -/
theorem flGcdAux_eq_flGcd_of_gt {k m n : Nat} (hk : m < k) :
    flGcdAux k m n = flGcd m n :=
  flGcdAux_eq_of_lt_fuel k (m + 1) m n hk (Nat.lt_succ_self m)

theorem field_lean_rat_ordered_field_nonvacuous :
    (∃ (_ : OrderedField FieldLeanRat)
       (_ : NonOrderedField (ComplexExt FieldLeanRat))
       (_ : NonOrderedField (m185_j_EisensteinExt FieldLeanRat)),
       (0 : FieldLeanRat) < (1 : FieldLeanRat) / 3 ∧
       (⟨0, 1⟩ : ComplexExt FieldLeanRat) * ⟨0, 1⟩ = -1 ∧
       (0 : FieldLeanRat) < (3 : FieldLeanRat)) :=
  ⟨inferInstance, inferInstance, inferInstance,
   field_lean_rat_zero_lt_one_third,
   field_lean_rat_complex_i_sq,
   orderedField_three_pos⟩

end AxiomaticCircuits



