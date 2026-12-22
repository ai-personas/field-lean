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
