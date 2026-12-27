import FieldLean.Core.Meta.TransferCalculus
import FieldLean.Core.Theories.Lattice

set_option autoImplicit false

/-!
# FieldLean.Core.Normalizers — Rule-1 Universal `CommSemiring` & `CommRing` Polynomial Normalizers

Zero-axiom, 100% structural-recursion, graded-lex carry-tree implementation of **Rule 1 (Initial /
Free Algebra Evaluation)** from the 5-Rule Theorem Transfer Calculus (`0` axioms, `0` `simp`,
`0` `funext`, `0` `WellFounded.fix`):

1. **Graded-Lex Monomial Ordering (`uMonomCmp`) & Multiplication Compatibility**:
   Compares total degree (`List.length`) first and breaks ties lexicographically, with a machine-checked
   proof (`uMonomMul_preserves_gradedLex_lt`) that `uMonomMul m` strictly preserves `uMonomCmp` for
   every sorted monomial `m`. Consequently, monomial-by-polynomial scaling (`uPosPolyScale`,
   `uSignedPolyScale`) runs in $O(|q|)$ monomial merges with zero comparisons!
2. **Universal `UCommSemiring` & `USetoidCommRing` Sparse Normalizers**:
   - Addition (`uPosPolyAdd`, `uSignedPolyAdd`): $O(|p| + |q|)$ monomial comparisons (each $O(d_{\max})$).
   - Monomial scaling (`uPosPolyScale`, `uSignedPolyScale`): $O(|q|)$ direct structural map.
   - Multiplication (`uPosPolyMul`, `uSignedPolyMul`): $O(|p| \cdot |q| \log |p|)$ monomial comparisons
     via structurally recursive binary carry-tree accumulation (`uMergeCarry` / `uFlushCarry`).
-/

namespace FieldLean.Core

universe u

/-! ## 1. Commutative Setoid Semiring Theory & Canonical Projections -/

/-- Commutative `USetoidSemiring` (`+` and `*` both commutative, no negation required). -/
structure UCommSemiring (S : SetoidCarrier.{u}) extends USetoidSemiring S : Type u where
  mul_comm : ∀ x y : S.Carrier, S.equiv (mul x y) (mul y x)

/-- Every `USetoidCommRing` is canonically a `UCommSemiring`. -/
def USetoidCommRing.toUCommSemiring {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    UCommSemiring S where
  toUSetoidSemiring := R.toUSetoidSemiring
  mul_comm          := R.mul_comm

/-- Concrete ground witness: Boolean Dioid `(Bool, ||, &&)` as a `UCommSemiring`. -/
def uBoolCommSemiring : UCommSemiring (DiscreteSetoid Bool) where
  toUSetoidSemiring := uBoolIdempSemiring.toUSetoidSemiring
  mul_comm          := fun a b => by cases a <;> cases b <;> rfl

/-- Four-term multiplicative inner swap `(a * b) * (c * d) ≈ (a * c) * (b * d)` in `UCommSemiring`. -/
theorem uCommSemiring_mul4_swap {S : SetoidCarrier.{u}} (R : UCommSemiring S)
    (a b c d : S.Carrier) :
    S.equiv (R.mul (R.mul a b) (R.mul c d)) (R.mul (R.mul a c) (R.mul b d)) :=
  have h1 := R.mul_assoc a b (R.mul c d)
  have h2 := S.symm (R.mul_assoc b c d)
  have h3 := R.mul_comm b c
  have h4 := R.mul_assoc c b d
  have h5 := S.symm (R.mul_assoc a c (R.mul b d))
  S.trans h1
    (S.trans (R.mul_congr (S.refl a)
      (S.trans h2 (S.trans (R.mul_congr h3 (S.refl d)) h4))) h5)

/-! ## 2. Single-Pass Structural Comparison & Linear Monomial Merge (`List Nat`) -/

/-- Pure structural `a ≤ b` test on `Nat` (immune to `Init` `decide`/`propext`). -/
def uNatLeBool : Nat → Nat → Bool
  | 0, _         => true
  | _ + 1, 0     => false
  | a + 1, b + 1 => uNatLeBool a b

theorem uNatLeBool_to_le : ∀ {a b : Nat}, uNatLeBool a b = true → a ≤ b
  | 0, b, _         => Nat.zero_le b
  | _ + 1, 0, h     => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (@uNatLeBool_to_le a b h)

theorem uNatLeBool_of_le : ∀ {a b : Nat}, a ≤ b → uNatLeBool a b = true
  | 0, _, _         => rfl
  | _ + 1, 0, h     => nomatch h
  | a + 1, b + 1, h => @uNatLeBool_of_le a b (Nat.le_of_succ_le_succ h)

/-- Single-pass structural 3-way comparison on `Nat`. -/
def uNatCmp : Nat → Nat → Ordering
  | 0, 0         => .eq
  | 0, _ + 1     => .lt
  | _ + 1, 0     => .gt
  | a + 1, b + 1 => uNatCmp a b

theorem uNatCmp_eq : ∀ {a b : Nat}, uNatCmp a b = .eq → a = b
  | 0, 0, _         => rfl
  | 0, _ + 1, h     => nomatch h
  | _ + 1, 0, h     => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (@uNatCmp_eq a b h)

/-- Standalone non-mutual inner merge step for $O(|m_1| + |m_2|)$ monomial multiplication. -/
def uMergeMonomStep (v : Nat) (vs : List Nat) (mulVs : List Nat → List Nat) :
    List Nat → List Nat
  | [] => v :: vs
  | w :: ws =>
    match uNatCmp v w with
    | .gt => w :: uMergeMonomStep v vs mulVs ws
    | _   => v :: mulVs (w :: ws)

/-- $O(|m_1| + |m_2|)$ pure structural merge of two sorted monomials (`0 _mutual`, `0 WellFounded.fix`). -/
def uMonomMul : List Nat → List Nat → List Nat
  | [], m2      => m2
  | v :: vs, m2 => uMergeMonomStep v vs (uMonomMul vs) m2

/-- Single-pass lexicographic comparison on sorted monomials `List Nat`. -/
def uMonomLexCmp : List Nat → List Nat → Ordering
  | [], []           => .eq
  | [], _ :: _       => .lt
  | _ :: _, []       => .gt
  | v :: vs, w :: ws =>
    match uNatCmp v w with
    | .lt => .lt
    | .gt => .gt
    | .eq => uMonomLexCmp vs ws

theorem uMonomLexCmp_eq : ∀ {m1 m2 : List Nat}, uMonomLexCmp m1 m2 = .eq → m1 = m2
  | [], [], _           => rfl
  | [], _ :: _, h       => nomatch h
  | _ :: _, [], h       => nomatch h
  | v :: vs, w :: ws, h => by
    unfold uMonomLexCmp at h
    cases hvw : uNatCmp v w with
    | lt => rw [hvw] at h; exact nomatch h
    | gt => rw [hvw] at h; exact nomatch h
    | eq =>
      rw [hvw] at h
      rw [uNatCmp_eq hvw, uMonomLexCmp_eq h]

/-- Graded-lexicographic monomial comparison: total degree (`length`) first, then lex. -/
def uMonomCmp (m1 m2 : List Nat) : Ordering :=
  match uNatCmp m1.length m2.length with
  | .lt => .lt
  | .gt => .gt
  | .eq => uMonomLexCmp m1 m2

theorem uMonomCmp_eq {m1 m2 : List Nat} (h : uMonomCmp m1 m2 = .eq) : m1 = m2 := by
  unfold uMonomCmp at h
  cases hlen : uNatCmp m1.length m2.length with
  | lt => rw [hlen] at h; exact nomatch h
  | gt => rw [hlen] at h; exact nomatch h
  | eq => rw [hlen] at h; exact uMonomLexCmp_eq h

/-- Single-variable sorted insertion into a monomial `List Nat`. -/
def uMonomInsert (v : Nat) : List Nat → List Nat
  | []      => [v]
  | w :: ws =>
    match uNatCmp v w with
    | .gt => w :: uMonomInsert v ws
    | _   => v :: w :: ws

theorem uNatCmp_lt_iff : ∀ {a b : Nat}, uNatCmp a b = .lt ↔ a < b
  | 0, 0         => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | 0, b + 1     => ⟨(fun _ => Nat.zero_lt_succ b), (fun _ => rfl)⟩
  | _ + 1, 0     => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | a + 1, b + 1 =>
    ⟨fun h => Nat.succ_lt_succ ((uNatCmp_lt_iff (a := a) (b := b)).mp h),
     fun h => (uNatCmp_lt_iff (a := a) (b := b)).mpr (Nat.lt_of_succ_lt_succ h)⟩

theorem uNatCmp_gt_iff : ∀ {a b : Nat}, uNatCmp a b = .gt ↔ b < a
  | 0, 0         => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | 0, _ + 1     => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | a + 1, 0     => ⟨(fun _ => Nat.zero_lt_succ a), (fun _ => rfl)⟩
  | a + 1, b + 1 =>
    ⟨fun h => Nat.succ_lt_succ ((uNatCmp_gt_iff (a := a) (b := b)).mp h),
     fun h => (uNatCmp_gt_iff (a := a) (b := b)).mpr (Nat.lt_of_succ_lt_succ h)⟩

theorem uNatCmp_refl : ∀ a : Nat, uNatCmp a a = .eq
  | 0     => rfl
  | a + 1 => uNatCmp_refl a

theorem uMonomInsert_length (v : Nat) : ∀ m : List Nat, (uMonomInsert v m).length = m.length + 1
  | []      => rfl
  | w :: ws => by
    unfold uMonomInsert
    cases uNatCmp v w with
    | lt => rfl
    | eq => rfl
    | gt => exact congrArg Nat.succ (uMonomInsert_length v ws)

theorem uMonomInsert_preserves_lex_lt (v : Nat) :
    ∀ {m1 m2 : List Nat},
      m1.length = m2.length →
      uMonomLexCmp m1 m2 = .lt →
      uMonomLexCmp (uMonomInsert v m1) (uMonomInsert v m2) = .lt
  | [], [], _, h => nomatch h
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen
  | a :: as, b :: bs, hlen, hlt => by
    have hlen' : as.length = bs.length := Nat.succ.inj hlen
    unfold uMonomLexCmp at hlt
    unfold uMonomInsert
    cases hab : uNatCmp a b with
    | gt => rw [hab] at hlt; exact nomatch hlt
    | eq =>
      rw [hab] at hlt
      have heq : a = b := uNatCmp_eq hab
      rw [heq]
      cases hvb : uNatCmp v b with
      | lt =>
        unfold uMonomLexCmp; rw [uNatCmp_refl v]; unfold uMonomLexCmp; rw [uNatCmp_refl b]; exact hlt
      | eq =>
        unfold uMonomLexCmp; rw [uNatCmp_refl v]; unfold uMonomLexCmp; rw [uNatCmp_refl b]; exact hlt
      | gt =>
        unfold uMonomLexCmp; rw [uNatCmp_refl b]; exact uMonomInsert_preserves_lex_lt v hlen' hlt
    | lt =>
      have hab_lt : a < b := uNatCmp_lt_iff.mp hab
      cases hva : uNatCmp v a with
      | lt =>
        have hvb : uNatCmp v b = .lt := uNatCmp_lt_iff.mpr (Nat.lt_trans (uNatCmp_lt_iff.mp hva) hab_lt)
        rw [hvb]; unfold uMonomLexCmp; rw [uNatCmp_refl v]; unfold uMonomLexCmp; rw [hab]
      | eq =>
        have hveq : v = a := uNatCmp_eq hva
        have hvb : uNatCmp v b = .lt := uNatCmp_lt_iff.mpr (hveq ▸ hab_lt)
        rw [hvb]; unfold uMonomLexCmp; rw [uNatCmp_refl v]; unfold uMonomLexCmp; rw [hab]
      | gt =>
        have hav_lt : a < v := uNatCmp_gt_iff.mp hva
        cases hvb : uNatCmp v b with
        | lt => unfold uMonomLexCmp; rw [uNatCmp_lt_iff.mpr hav_lt]
        | eq => unfold uMonomLexCmp; rw [uNatCmp_lt_iff.mpr hav_lt]
        | gt => unfold uMonomLexCmp; rw [hab]

theorem uMonomInsert_preserves_gradedLex_lt (v : Nat) {m1 m2 : List Nat}
    (h : uMonomCmp m1 m2 = .lt) :
    uMonomCmp (uMonomInsert v m1) (uMonomInsert v m2) = .lt := by
  unfold uMonomCmp at h ⊢
  rw [uMonomInsert_length v m1, uMonomInsert_length v m2]
  cases hlen : uNatCmp m1.length m2.length with
  | gt => rw [hlen] at h; exact nomatch h
  | lt =>
    have hlt' : uNatCmp (m1.length + 1) (m2.length + 1) = .lt := hlen
    rw [hlt']
  | eq =>
    rw [hlen] at h
    have hlen_eq : m1.length = m2.length := uNatCmp_eq hlen
    have heq' : uNatCmp (m1.length + 1) (m2.length + 1) = .eq := hlen
    rw [heq']
    exact uMonomInsert_preserves_lex_lt v hlen_eq h

def UAllGe (v : Nat) : List Nat → Prop
  | []      => True
  | w :: ws => v ≤ w ∧ UAllGe v ws

def UHeadGe (v : Nat) : List Nat → Prop
  | []     => True
  | w :: _ => v ≤ w

private theorem uMonomInsert_of_headGe {v : Nat} :
    ∀ {m : List Nat}, UHeadGe v m → uMonomInsert v m = v :: m
  | [], _ => rfl
  | w :: _, hvw => by
    unfold uMonomInsert
    cases h : uNatCmp v w with
    | lt => rfl
    | eq => rfl
    | gt => exact False.elim (Nat.not_lt_of_ge hvw (uNatCmp_gt_iff.mp h))

private theorem uMonomMul_allGe_cons {v w : Nat} {vs ws : List Nat}
    (hvs : UAllGe v vs) (hw : w < v) :
    uMonomMul vs (w :: ws) = w :: uMonomMul vs ws := by
  cases vs with
  | nil => rfl
  | cons u us =>
    have hwu : w < u := Nat.lt_of_lt_of_le hw hvs.1
    change (match uNatCmp u w with | .gt => w :: uMergeMonomStep u us (uMonomMul us) ws | _ => u :: uMonomMul us (w :: ws)) =
           w :: uMergeMonomStep u us (uMonomMul us) ws
    rw [uNatCmp_gt_iff.mpr hwu]

private theorem uMonomMul_headGe {v : Nat} :
    ∀ {m1 m2 : List Nat}, UHeadGe v m1 → UHeadGe v m2 → UHeadGe v (uMonomMul m1 m2)
  | [], _, _, hm2 => hm2
  | _ :: _, [], hvu, _ => hvu
  | u :: _, w :: _, hvu, hvw => by
    unfold uMonomMul uMergeMonomStep
    cases uNatCmp u w with
    | lt => exact hvu
    | eq => exact hvu
    | gt => exact hvw

private theorem uMonomMul_step_eq_insert {v : Nat} {vs : List Nat} (hvs : UAllGe v vs) :
    ∀ m2 : List Nat, uMonomMul (v :: vs) m2 = uMonomInsert v (uMonomMul vs m2)
  | [] => by
    have hmul_nil : ∀ l : List Nat, uMonomMul l [] = l
      | [] => rfl
      | _ :: _ => rfl
    rw [hmul_nil (v :: vs), hmul_nil vs]
    have hhd : UHeadGe v vs := match vs, hvs with | [], _ => trivial | _ :: _, ⟨h, _⟩ => h
    exact (uMonomInsert_of_headGe hhd).symm
  | w :: ws => by
    have hhd_vs : UHeadGe v vs := match vs, hvs with | [], _ => trivial | _ :: _, ⟨h, _⟩ => h
    change (match uNatCmp v w with | .gt => w :: uMergeMonomStep v vs (uMonomMul vs) ws | _ => v :: uMonomMul vs (w :: ws)) =
           uMonomInsert v (uMonomMul vs (w :: ws))
    cases hvw : uNatCmp v w with
    | lt =>
      have hvw_le : UHeadGe v (w :: ws) := Nat.le_of_lt (uNatCmp_lt_iff.mp hvw)
      exact (uMonomInsert_of_headGe (uMonomMul_headGe hhd_vs hvw_le)).symm
    | eq =>
      have hvw_le : UHeadGe v (w :: ws) := by change v ≤ w; rw [uNatCmp_eq hvw]; exact Nat.le_refl w
      exact (uMonomInsert_of_headGe (uMonomMul_headGe hhd_vs hvw_le)).symm
    | gt =>
      have hwv : w < v := uNatCmp_gt_iff.mp hvw
      rw [uMonomMul_allGe_cons hvs hwv]
      change w :: uMonomMul (v :: vs) ws =
             match uNatCmp v w with | .gt => w :: uMonomInsert v (uMonomMul vs ws) | _ => v :: w :: uMonomMul vs ws
      rw [hvw]
      exact congrArg (w :: ·) (uMonomMul_step_eq_insert hvs ws)

/-- Structural predicate certifying a monomial `List Nat` is sorted non-decreasingly. -/
def UIsSortedMonom : List Nat → Prop
  | []      => True
  | v :: vs => UAllGe v vs ∧ UIsSortedMonom vs

/-- **Graded-Lex Multiplication Compatibility (`uMonomMul_preserves_gradedLex_lt`)**:
    For every sorted monomial `m`, multiplication `uMonomMul m` strictly preserves `uMonomCmp`,
    certifying that `O(|q|)` direct-map scaling preserves strictly-sorted canonical normal forms! -/
theorem uMonomMul_preserves_gradedLex_lt :
    ∀ {m m1 m2 : List Nat},
      UIsSortedMonom m →
      uMonomCmp m1 m2 = .lt →
      uMonomCmp (uMonomMul m m1) (uMonomMul m m2) = .lt
  | [], _, _, _, h => h
  | v :: vs, m1, m2, ⟨hvs, hsort⟩, h => by
    rw [uMonomMul_step_eq_insert hvs m1, uMonomMul_step_eq_insert hvs m2]
    exact uMonomInsert_preserves_gradedLex_lt v (uMonomMul_preserves_gradedLex_lt hsort h)

/-- Structurally recursive binary carry-tree accumulator for $O(|p| \cdot |q| \log |p|)$ merge! -/
def uMergeCarry {α : Type} (add : α → α → α) : α → List (Option α) → List (Option α)
  | acc, []             => [some acc]
  | acc, none :: rest   => some acc :: rest
  | acc, some x :: rest => none :: uMergeCarry add (add x acc) rest

def uFlushCarry {α : Type} (zero : α) (add : α → α → α) : List (Option α) → α
  | []             => zero
  | none :: rest   => uFlushCarry zero add rest
  | some x :: rest => add x (uFlushCarry zero add rest)

theorem eval_uMergeCarry {α : Type} {S : SetoidCarrier.{u}} (M : USetoidCommMonoid S)
    (zero : α) (add : α → α → α) (eval : α → S.Carrier)
    (heval_add : ∀ x y, S.equiv (eval (add x y)) (M.add (eval x) (eval y))) :
    ∀ (a : α) (stk : List (Option α)),
      S.equiv (eval (uFlushCarry zero add (uMergeCarry add a stk)))
              (M.add (eval a) (eval (uFlushCarry zero add stk)))
  | a, [] => heval_add a zero
  | a, none :: rest => heval_add a (uFlushCarry zero add rest)
  | a, some x :: rest =>
    have ih := eval_uMergeCarry M zero add eval heval_add (add x a) rest
    let ex := eval x; let ea := eval a; let er := eval (uFlushCarry zero add rest)
    S.trans ih
      (S.trans (M.add_congr (S.trans (heval_add x a) (M.add_comm ex ea)) (S.refl er))
        (S.trans (M.add_assoc ea ex er)
          (M.add_congr (S.refl ea) (S.symm (heval_add x (uFlushCarry zero add rest))))))

/-- Evaluate a monomial `List Nat` in any `USetoidSemiring R`. -/
def evalUMonom {S : SetoidCarrier.{u}} (R : USetoidSemiring S) (ρ : Nat → S.Carrier) :
    List Nat → S.Carrier
  | []      => R.one
  | v :: vs => R.mul (ρ v) (evalUMonom R ρ vs)

theorem evalUMonom_congr {S : SetoidCarrier.{u}} (R : USetoidSemiring S)
    {ρ1 ρ2 : Nat → S.Carrier} (hρ : ∀ i, S.equiv (ρ1 i) (ρ2 i)) :
    ∀ m : List Nat, S.equiv (evalUMonom R ρ1 m) (evalUMonom R ρ2 m)
  | []      => S.refl R.one
  | v :: vs => R.mul_congr (hρ v) (evalUMonom_congr R hρ vs)

theorem evalUMonom_mul {S : SetoidCarrier.{u}} (R : UCommSemiring S)
    (ρ : Nat → S.Carrier) :
    ∀ (m1 m2 : List Nat),
      S.equiv (evalUMonom R.toUSetoidSemiring ρ (uMonomMul m1 m2))
              (R.mul (evalUMonom R.toUSetoidSemiring ρ m1) (evalUMonom R.toUSetoidSemiring ρ m2))
  | [], m2 => S.symm (R.one_mul (evalUMonom R.toUSetoidSemiring ρ m2))
  | v :: vs, m2 => by
    let RS := R.toUSetoidSemiring
    have ih_vs : ∀ l : List Nat,
        S.equiv (evalUMonom RS ρ (uMonomMul vs l))
                (R.mul (evalUMonom RS ρ vs) (evalUMonom RS ρ l)) :=
      evalUMonom_mul R ρ vs
    unfold uMonomMul
    induction m2 with
    | nil =>
      exact S.symm (R.mul_one (evalUMonom RS ρ (v :: vs)))
    | cons w ws ih_ws =>
      unfold uMergeMonomStep
      cases uNatCmp v w with
      | lt =>
        exact S.trans (R.mul_congr (S.refl (ρ v)) (ih_vs (w :: ws)))
                      (S.symm (R.mul_assoc (ρ v) _ _))
      | eq =>
        exact S.trans (R.mul_congr (S.refl (ρ v)) (ih_vs (w :: ws)))
                      (S.symm (R.mul_assoc (ρ v) _ _))
      | gt =>
        let ev1 := evalUMonom RS ρ (v :: vs)
        let ews := evalUMonom RS ρ ws
        exact S.trans (R.mul_congr (S.refl (ρ w)) ih_ws)
          (S.trans (S.symm (R.mul_assoc (ρ w) ev1 ews))
            (S.trans (R.mul_congr (R.mul_comm (ρ w) ev1) (S.refl ews))
                     (R.mul_assoc ev1 (ρ w) ews)))

/-! ## 3. Strictly Positive Natural Multipliers `unatCastPos` (`k ↦ k + 1`) -/

def unatCastPos {S : SetoidCarrier.{u}} (R : USetoidSemiring S) : Nat → S.Carrier
  | 0     => R.one
  | k + 1 => R.add (unatCastPos R k) R.one

theorem unatCastPos_add {S : SetoidCarrier.{u}} (R : USetoidSemiring S) (a : Nat) :
    ∀ b : Nat, S.equiv (unatCastPos R (a + b + 1)) (R.add (unatCastPos R a) (unatCastPos R b))
  | 0     => S.refl (R.add (unatCastPos R a) R.one)
  | b + 1 =>
    show S.equiv (R.add (unatCastPos R (a + b + 1)) R.one)
                 (R.add (unatCastPos R a) (R.add (unatCastPos R b) R.one))
    from S.trans (R.add_congr (unatCastPos_add R a b) (S.refl R.one))
                 (R.add_assoc (unatCastPos R a) (unatCastPos R b) R.one)

theorem unatCastPos_mul {S : SetoidCarrier.{u}} (R : USetoidSemiring S) (a : Nat) :
    ∀ b : Nat, S.equiv (unatCastPos R (a * b + a + b)) (R.mul (unatCastPos R a) (unatCastPos R b))
  | 0 => by
    change S.equiv (unatCastPos R (0 + a)) (R.mul (unatCastPos R a) R.one)
    rw [uNat_zero_add a]
    exact S.symm (R.mul_one (unatCastPos R a))
  | b + 1 => by
    have hidx : a * (b + 1) + a + (b + 1) = (a * b + a + b) + a + 1 := by
      rw [Nat.mul_succ]
      show ((a * b + a) + a + b) + 1 = ((a * b + a) + b + a) + 1
      apply congrArg Nat.succ
      rw [uNat_add_assoc (a * b + a) a b,
          uNat_add_comm a b,
          ← uNat_add_assoc (a * b + a) b a]
    rw [hidx]
    exact S.trans (unatCastPos_add R (a * b + a + b) a)
      (S.trans (R.add_congr (unatCastPos_mul R a b) (S.symm (R.mul_one (unatCastPos R a))))
               (S.symm (R.left_distrib (unatCastPos R a) (unatCastPos R b) R.one)))

/-! ## 4. Rule-1 Universal `UCommSemiring` Linear-Merge Normalizer ($\mathbb{N}[X_0, X_1, \dots]$) -/

def uMergePosStep (k1 : Nat) (m1 : List Nat) (ps : List (Nat × List Nat))
    (addPs : List (Nat × List Nat) → List (Nat × List Nat)) :
    List (Nat × List Nat) → List (Nat × List Nat)
  | [] => (k1, m1) :: ps
  | (k2, m2) :: qs =>
    match uMonomCmp m1 m2 with
    | .lt => (k1, m1) :: addPs ((k2, m2) :: qs)
    | .eq => (k1 + k2 + 1, m2) :: addPs qs
    | .gt => (k2, m2) :: uMergePosStep k1 m1 ps addPs qs

/-- $O(|p| + |q|)$ pure structural merge of sorted positive sparse polynomials! -/
def uPosPolyAdd : List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | [], q            => q
  | (k1, m1) :: ps, q => uMergePosStep k1 m1 ps (uPosPolyAdd ps) q

/-- $O(|q|)$ direct structural monomial scaling (zero comparisons via graded-lex compatibility!). -/
def uPosPolyScale (k : Nat) (m : List Nat) :
    List (Nat × List Nat) → List (Nat × List Nat)
  | []               => []
  | (k', m') :: rest => (k * k' + k + k', uMonomMul m m') :: uPosPolyScale k m rest

def uPosPolyMulAcc :
    List (Nat × List Nat) → List (Nat × List Nat) → List (Option (List (Nat × List Nat))) →
    List (Nat × List Nat)
  | [], _, stk           => uFlushCarry [] uPosPolyAdd stk
  | (k, m) :: ps, q, stk => uPosPolyMulAcc ps q (uMergeCarry uPosPolyAdd (uPosPolyScale k m q) stk)

/-- $O(|p| \cdot |q| \log |p|)$ carry-tree polynomial multiplication (100% structural recursion). -/
def uPosPolyMul (p q : List (Nat × List Nat)) : List (Nat × List Nat) :=
  uPosPolyMulAcc p q []

def evalUPosTerm {S : SetoidCarrier.{u}} (R : USetoidSemiring S) (ρ : Nat → S.Carrier)
    (k : Nat) (m : List Nat) : S.Carrier :=
  R.mul (unatCastPos R k) (evalUMonom R ρ m)

def evalUPosPoly {S : SetoidCarrier.{u}} (R : USetoidSemiring S) (ρ : Nat → S.Carrier) :
    List (Nat × List Nat) → S.Carrier
  | []             => R.zero
  | (k, m) :: rest => R.add (evalUPosTerm R ρ k m) (evalUPosPoly R ρ rest)

theorem evalUPosPoly_add {S : SetoidCarrier.{u}} (R : UCommSemiring S)
    (ρ : Nat → S.Carrier) :
    ∀ (p q : List (Nat × List Nat)),
      S.equiv (evalUPosPoly R.toUSetoidSemiring ρ (uPosPolyAdd p q))
              (R.add (evalUPosPoly R.toUSetoidSemiring ρ p) (evalUPosPoly R.toUSetoidSemiring ρ q))
  | [], q => S.symm (R.zero_add (evalUPosPoly R.toUSetoidSemiring ρ q))
  | (k1, m1) :: ps, q => by
    let RS := R.toUSetoidSemiring
    have ih_ps : ∀ l, S.equiv (evalUPosPoly RS ρ (uPosPolyAdd ps l))
                              (R.add (evalUPosPoly RS ρ ps) (evalUPosPoly RS ρ l)) :=
      evalUPosPoly_add R ρ ps
    unfold uPosPolyAdd
    induction q with
    | nil =>
      exact S.symm (R.add_zero (evalUPosPoly RS ρ ((k1, m1) :: ps)))
    | cons t2 qs ih_qs =>
      cases t2 with
      | mk k2 m2 =>
        unfold uMergePosStep
        cases hcmp : uMonomCmp m1 m2 with
        | lt =>
          exact S.trans (R.add_congr (S.refl _) (ih_ps ((k2, m2) :: qs)))
                        (S.symm (R.add_assoc _ _ _))
        | eq =>
          have hm : m1 = m2 := uMonomCmp_eq hcmp
          rw [hm]
          let em := evalUMonom RS ρ m2
          have hcoeff : S.equiv (evalUPosTerm RS ρ (k1 + k2 + 1) m2)
                                (R.add (evalUPosTerm RS ρ k1 m2) (evalUPosTerm RS ρ k2 m2)) :=
            S.trans (R.mul_congr (unatCastPos_add RS k1 k2) (S.refl em))
                    (R.right_distrib (unatCastPos RS k1) (unatCastPos RS k2) em)
          exact S.trans (R.add_congr hcoeff (ih_ps qs))
                        (uCommMonoid_add4_swap R.toUSetoidCommMonoid _ _ _ _)
        | gt =>
          let ep1 := evalUPosPoly RS ρ ((k1, m1) :: ps)
          let eqs := evalUPosPoly RS ρ qs
          let et2 := evalUPosTerm RS ρ k2 m2
          exact S.trans (R.add_congr (S.refl et2) ih_qs)
            (S.trans (S.symm (R.add_assoc et2 ep1 eqs))
              (S.trans (R.add_congr (R.add_comm et2 ep1) (S.refl eqs))
                       (R.add_assoc ep1 et2 eqs)))

theorem evalUPosPoly_scale {S : SetoidCarrier.{u}} (R : UCommSemiring S)
    (ρ : Nat → S.Carrier) (k : Nat) (m : List Nat) :
    ∀ q : List (Nat × List Nat),
      S.equiv (evalUPosPoly R.toUSetoidSemiring ρ (uPosPolyScale k m q))
              (R.mul (evalUPosTerm R.toUSetoidSemiring ρ k m) (evalUPosPoly R.toUSetoidSemiring ρ q))
  | [] => S.symm (R.mul_zero _)
  | (k', m') :: qs =>
    let RS := R.toUSetoidSemiring
    have hhead : S.equiv (evalUPosTerm RS ρ (k * k' + k + k') (uMonomMul m m'))
                         (R.mul (evalUPosTerm RS ρ k m) (evalUPosTerm RS ρ k' m')) :=
      S.trans (R.mul_congr (unatCastPos_mul RS k k') (evalUMonom_mul R ρ m m'))
              (uCommSemiring_mul4_swap R (unatCastPos RS k) (unatCastPos RS k')
                                         (evalUMonom RS ρ m) (evalUMonom RS ρ m'))
    S.trans (R.add_congr hhead (evalUPosPoly_scale R ρ k m qs))
            (S.symm (R.left_distrib _ _ _))

theorem evalUPosPoly_mulAcc {S : SetoidCarrier.{u}} (R : UCommSemiring S)
    (ρ : Nat → S.Carrier) :
    ∀ (p q : List (Nat × List Nat)) (stk : List (Option (List (Nat × List Nat)))),
      S.equiv (evalUPosPoly R.toUSetoidSemiring ρ (uPosPolyMulAcc p q stk))
              (R.add (R.mul (evalUPosPoly R.toUSetoidSemiring ρ p) (evalUPosPoly R.toUSetoidSemiring ρ q))
                     (evalUPosPoly R.toUSetoidSemiring ρ (uFlushCarry [] uPosPolyAdd stk)))
  | [], q, _ =>
    S.symm (S.trans (R.add_congr (R.zero_mul (evalUPosPoly R.toUSetoidSemiring ρ q)) (S.refl _))
                    (R.zero_add _))
  | (k, m) :: ps, q, stk =>
    let RS := R.toUSetoidSemiring
    let sc := uPosPolyScale k m q
    let eq := evalUPosPoly RS ρ q
    let eps := evalUPosPoly RS ρ ps
    let et := evalUPosTerm RS ρ k m
    let ef := evalUPosPoly RS ρ (uFlushCarry [] uPosPolyAdd stk)
    have ih := evalUPosPoly_mulAcc R ρ ps q (uMergeCarry uPosPolyAdd sc stk)
    have hcarry := eval_uMergeCarry R.toUSetoidCommMonoid [] uPosPolyAdd (evalUPosPoly RS ρ)
      (evalUPosPoly_add R ρ) sc stk
    S.trans ih
      (S.trans (R.add_congr (S.refl (R.mul eps eq))
                 (S.trans hcarry (R.add_congr (evalUPosPoly_scale R ρ k m q) (S.refl ef))))
        (S.trans (S.symm (R.add_assoc (R.mul eps eq) (R.mul et eq) ef))
          (R.add_congr
            (S.trans (R.add_comm (R.mul eps eq) (R.mul et eq)) (S.symm (R.right_distrib et eps eq)))
            (S.refl ef))))

theorem evalUPosPoly_mul {S : SetoidCarrier.{u}} (R : UCommSemiring S)
    (ρ : Nat → S.Carrier) (p q : List (Nat × List Nat)) :
    S.equiv (evalUPosPoly R.toUSetoidSemiring ρ (uPosPolyMul p q))
            (R.mul (evalUPosPoly R.toUSetoidSemiring ρ p) (evalUPosPoly R.toUSetoidSemiring ρ q)) :=
  S.trans (evalUPosPoly_mulAcc R ρ p q []) (R.add_zero _)

/-- Open syntactic polynomial AST over `UCommSemiring`. -/
inductive USemiringExpr : Type
  | zero : USemiringExpr
  | one  : USemiringExpr
  | var  : Nat → USemiringExpr
  | add  : USemiringExpr → USemiringExpr → USemiringExpr
  | mul  : USemiringExpr → USemiringExpr → USemiringExpr

def evalUSemiringExpr {S : SetoidCarrier.{u}} (R : USetoidSemiring S) (ρ : Nat → S.Carrier) :
    USemiringExpr → S.Carrier
  | .zero      => R.zero
  | .one       => R.one
  | .var i     => ρ i
  | .add e1 e2 => R.add (evalUSemiringExpr R ρ e1) (evalUSemiringExpr R ρ e2)
  | .mul e1 e2 => R.mul (evalUSemiringExpr R ρ e1) (evalUSemiringExpr R ρ e2)

def uNormSemiring : USemiringExpr → List (Nat × List Nat)
  | .zero      => []
  | .one       => [(0, [])]
  | .var i     => [(0, [i])]
  | .add e1 e2 => uPosPolyAdd (uNormSemiring e1) (uNormSemiring e2)
  | .mul e1 e2 => uPosPolyMul (uNormSemiring e1) (uNormSemiring e2)

theorem evalUPosPoly_uNormSemiring {S : SetoidCarrier.{u}} (R : UCommSemiring S)
    (ρ : Nat → S.Carrier) :
    ∀ e : USemiringExpr,
      S.equiv (evalUPosPoly R.toUSetoidSemiring ρ (uNormSemiring e))
              (evalUSemiringExpr R.toUSetoidSemiring ρ e)
  | .zero => S.refl R.zero
  | .one  => S.trans (R.add_zero (R.mul R.one R.one)) (R.mul_one R.one)
  | .var i =>
    S.trans (R.add_zero (R.mul R.one (R.mul (ρ i) R.one)))
      (S.trans (R.one_mul (R.mul (ρ i) R.one)) (R.mul_one (ρ i)))
  | .add e1 e2 =>
    S.trans (evalUPosPoly_add R ρ (uNormSemiring e1) (uNormSemiring e2))
            (R.add_congr (evalUPosPoly_uNormSemiring R ρ e1) (evalUPosPoly_uNormSemiring R ρ e2))
  | .mul e1 e2 =>
    S.trans (evalUPosPoly_mul R ρ (uNormSemiring e1) (uNormSemiring e2))
            (R.mul_congr (evalUPosPoly_uNormSemiring R ρ e1) (evalUPosPoly_uNormSemiring R ρ e2))

def UFreeCommSemiringSetoid : SetoidCarrier.{0} where
  Carrier := USemiringExpr
  equiv   := fun e1 e2 => uNormSemiring e1 = uNormSemiring e2
  refl    := fun _ => rfl
  symm    := Eq.symm
  trans   := Eq.trans

/-- **Rule-1 `FreeTheoryAlgebra` for `UCommSemiring`**! -/
def uCommSemiringFreeAlgebra :
    FreeTheoryAlgebra.{u, u, 0} Nat UFreeCommSemiringSetoid UCommSemiring where
  var  := USemiringExpr.var
  eval := fun {M} instM ρ =>
    { toFun := evalUSemiringExpr instM.toUSetoidSemiring ρ
      congr := fun {e1 e2} hnorm =>
        have h1 := evalUPosPoly_uNormSemiring instM ρ e1
        have h2 := evalUPosPoly_uNormSemiring instM ρ e2
        have hmid : M.equiv (evalUPosPoly instM.toUSetoidSemiring ρ (uNormSemiring e1))
                            (evalUPosPoly instM.toUSetoidSemiring ρ (uNormSemiring e2)) :=
          by rw [hnorm]; exact M.refl _
        M.trans (M.symm h1) (M.trans hmid h2) }
  eval_var := fun {M} _ ρ x => M.refl (ρ x)

/-- Pure structural variable assignment `List α → Nat → α` (`0 dite`, `0 instDecidableEqNat`)! -/
def uListEnv {α : Type u} (dflt : α) : List α → Nat → α
  | [], _          => dflt
  | x :: _, 0      => x
  | _ :: xs, i + 1 => uListEnv dflt xs i

/-- Direct Rule-1 decision theorem for open `UCommSemiring` equations. -/
theorem uCommSemiringNorm_decide {S : SetoidCarrier.{u}} (R : UCommSemiring S)
    (ρ : Nat → S.Carrier) (e1 e2 : USemiringExpr)
    (h_norm : uNormSemiring e1 = uNormSemiring e2) :
    S.equiv (evalUSemiringExpr R.toUSetoidSemiring ρ e1)
            (evalUSemiringExpr R.toUSetoidSemiring ρ e2) :=
  universal_open_equation_transfer uCommSemiringFreeAlgebra e1 e2 h_norm R ρ

/-! ## 5. Rule-1 Universal `USetoidCommRing` Linear-Merge Normalizer ($\mathbb{Z}[X_0, X_1, \dots]$) -/

def uSubSigned : Nat → Nat → Option (Bool × Nat)
  | 0, 0         => none
  | p + 1, 0     => some (false, p)
  | 0, n + 1     => some (true, n)
  | p + 1, n + 1 => uSubSigned p n

def evalUSignedCoeff {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (neg : Bool) (k : Nat) : S.Carrier :=
  if neg then R.neg (unatCastPos R.toUSetoidSemiring k)
  else unatCastPos R.toUSetoidSemiring k

theorem uSubSigned_sound {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    ∀ (p n : Nat),
      S.equiv (match uSubSigned p n with
               | none          => R.zero
               | some (neg, k) => evalUSignedCoeff R neg k)
              (R.add (unatCastPos R.toUSetoidSemiring p)
                     (R.neg (unatCastPos R.toUSetoidSemiring n)))
  | 0, 0 => S.symm (R.add_neg_cancel R.one)
  | p + 1, 0 =>
    let up := unatCastPos R.toUSetoidSemiring p
    S.symm (S.trans (R.add_assoc up R.one (R.neg R.one))
      (S.trans (R.add_congr (S.refl up) (R.add_neg_cancel R.one)) (R.add_zero up)))
  | 0, n + 1 =>
    let un := unatCastPos R.toUSetoidSemiring n
    S.symm (S.trans (R.add_congr (S.refl R.one)
        (S.trans (uRing_neg_add R.toUSetoidRing un R.one) (R.add_comm (R.neg un) (R.neg R.one))))
      (S.trans (S.symm (R.add_assoc R.one (R.neg R.one) (R.neg un)))
        (S.trans (R.add_congr (R.add_neg_cancel R.one) (S.refl (R.neg un)))
                 (R.zero_add (R.neg un)))))
  | p + 1, n + 1 =>
    let up := unatCastPos R.toUSetoidSemiring p
    let un := unatCastPos R.toUSetoidSemiring n
    have hcancel : S.equiv (R.add (R.add up R.one) (R.neg (R.add un R.one)))
                           (R.add up (R.neg un)) :=
      S.trans (R.add_congr (S.refl _) (uRing_neg_add R.toUSetoidRing un R.one))
        (S.trans (uCommMonoid_add4_swap R.toUSetoidCommMonoid up R.one (R.neg un) (R.neg R.one))
          (S.trans (R.add_congr (S.refl _) (R.add_neg_cancel R.one)) (R.add_zero _)))
    S.trans (uSubSigned_sound R p n) (S.symm hcancel)

def uAddSignedCoeff (s1 : Bool) (k1 : Nat) (s2 : Bool) (k2 : Nat) : Option (Bool × Nat) :=
  match s1, s2 with
  | false, false => some (false, k1 + k2 + 1)
  | true, true   => some (true, k1 + k2 + 1)
  | false, true  => uSubSigned k1 k2
  | true, false  => uSubSigned k2 k1

theorem uAddSignedCoeff_sound {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (s1 : Bool) (k1 : Nat) (s2 : Bool) (k2 : Nat) :
    S.equiv (match uAddSignedCoeff s1 k1 s2 k2 with
             | none          => R.zero
             | some (neg, k) => evalUSignedCoeff R neg k)
            (R.add (evalUSignedCoeff R s1 k1) (evalUSignedCoeff R s2 k2)) :=
  match s1, s2 with
  | false, false => unatCastPos_add R.toUSetoidSemiring k1 k2
  | true, true =>
    S.trans (R.neg_congr (unatCastPos_add R.toUSetoidSemiring k1 k2))
            (uRing_neg_add R.toUSetoidRing _ _)
  | false, true => uSubSigned_sound R k1 k2
  | true, false =>
    S.trans (uSubSigned_sound R k2 k1)
            (R.add_comm (unatCastPos R.toUSetoidSemiring k2)
                        (R.neg (unatCastPos R.toUSetoidSemiring k1)))

theorem evalUSignedCoeff_mul {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (s1 : Bool) (k1 : Nat) (s2 : Bool) (k2 : Nat) :
    S.equiv (evalUSignedCoeff R (xor s1 s2) (k1 * k2 + k1 + k2))
            (R.mul (evalUSignedCoeff R s1 k1) (evalUSignedCoeff R s2 k2)) :=
  let RS := R.toUSetoidSemiring
  let c1 := unatCastPos RS k1
  let c2 := unatCastPos RS k2
  let hm := unatCastPos_mul RS k1 k2
  match s1, s2 with
  | false, false => hm
  | false, true  => S.trans (R.neg_congr hm) (S.symm (uRing_mul_neg R.toUSetoidRing c1 c2))
  | true, false  => S.trans (R.neg_congr hm) (S.symm (uRing_neg_mul R.toUSetoidRing c1 c2))
  | true, true   => S.trans hm (S.symm (uRing_neg_mul_neg R.toUSetoidRing c1 c2))

def uMergeSigStep (s1 : Bool) (k1 : Nat) (m1 : List Nat) (ps : List (Bool × Nat × List Nat))
    (addPs : List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)) :
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)
  | [] => (s1, k1, m1) :: ps
  | (s2, k2, m2) :: qs =>
    match uMonomCmp m1 m2 with
    | .lt => (s1, k1, m1) :: addPs ((s2, k2, m2) :: qs)
    | .eq =>
      match uAddSignedCoeff s1 k1 s2 k2 with
      | none          => addPs qs
      | some (s', k') => (s', k', m2) :: addPs qs
    | .gt => (s2, k2, m2) :: uMergeSigStep s1 k1 m1 ps addPs qs

/-- $O(|p| + |q|)$ pure structural merge of sorted nonzero-signed sparse polynomials! -/
def uSignedPolyAdd :
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)
  | [], q                => q
  | (s1, k1, m1) :: ps, q => uMergeSigStep s1 k1 m1 ps (uSignedPolyAdd ps) q

def uSignedPolyNeg : List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)
  | []                  => []
  | (neg, k, m) :: rest => (!neg, k, m) :: uSignedPolyNeg rest

/-- $O(|q|)$ direct structural signed monomial scaling (zero comparisons via graded-lex!). -/
def uSignedPolyScale (neg : Bool) (k : Nat) (m : List Nat) :
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)
  | [] => []
  | (neg', k', m') :: rest =>
    (xor neg neg', k * k' + k + k', uMonomMul m m') :: uSignedPolyScale neg k m rest

def uSignedPolyMulAcc :
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat) →
    List (Option (List (Bool × Nat × List Nat))) → List (Bool × Nat × List Nat)
  | [], _, stk                => uFlushCarry [] uSignedPolyAdd stk
  | (neg, k, m) :: ps, q, stk =>
    uSignedPolyMulAcc ps q (uMergeCarry uSignedPolyAdd (uSignedPolyScale neg k m q) stk)

/-- $O(|p| \cdot |q| \log |p|)$ carry-tree signed polynomial multiplication (100% structural). -/
def uSignedPolyMul (p q : List (Bool × Nat × List Nat)) : List (Bool × Nat × List Nat) :=
  uSignedPolyMulAcc p q []

def evalUSignedTerm {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (ρ : Nat → S.Carrier)
    (neg : Bool) (k : Nat) (m : List Nat) : S.Carrier :=
  R.mul (evalUSignedCoeff R neg k) (evalUMonom R.toUSetoidSemiring ρ m)

def evalUSignedPoly {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (ρ : Nat → S.Carrier) :
    List (Bool × Nat × List Nat) → S.Carrier
  | []                  => R.zero
  | (neg, k, m) :: rest => R.add (evalUSignedTerm R ρ neg k m) (evalUSignedPoly R ρ rest)

theorem evalUSignedPoly_add {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (ρ : Nat → S.Carrier) :
    ∀ (p q : List (Bool × Nat × List Nat)),
      S.equiv (evalUSignedPoly R ρ (uSignedPolyAdd p q))
              (R.add (evalUSignedPoly R ρ p) (evalUSignedPoly R ρ q))
  | [], q => S.symm (R.zero_add (evalUSignedPoly R ρ q))
  | (s1, k1, m1) :: ps, q => by
    have ih_ps : ∀ l, S.equiv (evalUSignedPoly R ρ (uSignedPolyAdd ps l))
                              (R.add (evalUSignedPoly R ρ ps) (evalUSignedPoly R ρ l)) :=
      evalUSignedPoly_add R ρ ps
    unfold uSignedPolyAdd
    induction q with
    | nil =>
      exact S.symm (R.add_zero (evalUSignedPoly R ρ ((s1, k1, m1) :: ps)))
    | cons t2 qs ih_qs =>
      cases t2 with
      | mk s2 km2 =>
        cases km2 with
        | mk k2 m2 =>
          unfold uMergeSigStep
          cases hcmp : uMonomCmp m1 m2 with
          | lt =>
            exact S.trans (R.add_congr (S.refl _) (ih_ps ((s2, k2, m2) :: qs)))
                          (S.symm (R.add_assoc _ _ _))
          | eq =>
            have hm : m1 = m2 := uMonomCmp_eq hcmp
            rw [hm]
            let em := evalUMonom R.toUSetoidSemiring ρ m2
            have hcs := uAddSignedCoeff_sound R s1 k1 s2 k2
            cases hadd : uAddSignedCoeff s1 k1 s2 k2 with
            | none =>
              rw [hadd] at hcs
              have hzero : S.equiv R.zero
                  (R.add (evalUSignedTerm R ρ s1 k1 m2) (evalUSignedTerm R ρ s2 k2 m2)) :=
                S.trans (S.symm (R.zero_mul em))
                  (S.trans (R.mul_congr hcs (S.refl em))
                           (R.right_distrib (evalUSignedCoeff R s1 k1) (evalUSignedCoeff R s2 k2) em))
              exact S.trans (ih_ps qs)
                (S.trans (S.symm (R.zero_add _))
                  (S.trans (R.add_congr hzero (S.refl _))
                           (uCommMonoid_add4_swap R.toUSetoidCommMonoid _ _ _ _)))
            | some sk =>
              cases sk with
              | mk s' k' =>
                rw [hadd] at hcs
                have hcoeff : S.equiv (evalUSignedTerm R ρ s' k' m2)
                    (R.add (evalUSignedTerm R ρ s1 k1 m2) (evalUSignedTerm R ρ s2 k2 m2)) :=
                  S.trans (R.mul_congr hcs (S.refl em))
                    (R.right_distrib (evalUSignedCoeff R s1 k1) (evalUSignedCoeff R s2 k2) em)
                exact S.trans (R.add_congr hcoeff (ih_ps qs))
                              (uCommMonoid_add4_swap R.toUSetoidCommMonoid _ _ _ _)
          | gt =>
            let ep1 := evalUSignedPoly R ρ ((s1, k1, m1) :: ps)
            let eqs := evalUSignedPoly R ρ qs
            let et2 := evalUSignedTerm R ρ s2 k2 m2
            exact S.trans (R.add_congr (S.refl et2) ih_qs)
              (S.trans (S.symm (R.add_assoc et2 ep1 eqs))
                (S.trans (R.add_congr (R.add_comm et2 ep1) (S.refl eqs))
                         (R.add_assoc ep1 et2 eqs)))

theorem evalUSignedPoly_neg {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (ρ : Nat → S.Carrier) :
    ∀ p : List (Bool × Nat × List Nat),
      S.equiv (evalUSignedPoly R ρ (uSignedPolyNeg p))
              (R.neg (evalUSignedPoly R ρ p))
  | [] => S.symm (uRing_neg_zero R.toUSetoidRing)
  | (neg, k, m) :: rest =>
    let em := evalUMonom R.toUSetoidSemiring ρ m
    let c := unatCastPos R.toUSetoidSemiring k
    have hhead : S.equiv (evalUSignedTerm R ρ (!neg) k m)
                         (R.neg (evalUSignedTerm R ρ neg k m)) :=
      match neg with
      | false => uRing_neg_mul R.toUSetoidRing c em
      | true  =>
        S.symm (S.trans (R.neg_congr (uRing_neg_mul R.toUSetoidRing c em))
                        (uRing_neg_neg R.toUSetoidRing (R.mul c em)))
    S.trans (R.add_congr hhead (evalUSignedPoly_neg R ρ rest))
            (S.symm (uRing_neg_add R.toUSetoidRing _ _))

theorem evalUSignedPoly_scale {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (ρ : Nat → S.Carrier) (neg : Bool) (k : Nat) (m : List Nat) :
    ∀ q : List (Bool × Nat × List Nat),
      S.equiv (evalUSignedPoly R ρ (uSignedPolyScale neg k m q))
              (R.mul (evalUSignedTerm R ρ neg k m) (evalUSignedPoly R ρ q))
  | [] => S.symm (R.mul_zero _)
  | (neg', k', m') :: qs =>
    let CS := R.toUCommSemiring
    have hhead : S.equiv
        (evalUSignedTerm R ρ (xor neg neg') (k * k' + k + k') (uMonomMul m m'))
        (R.mul (evalUSignedTerm R ρ neg k m) (evalUSignedTerm R ρ neg' k' m')) :=
      S.trans
        (R.mul_congr (evalUSignedCoeff_mul R neg k neg' k') (evalUMonom_mul CS ρ m m'))
        (uCommSemiring_mul4_swap CS (evalUSignedCoeff R neg k) (evalUSignedCoeff R neg' k')
                                    (evalUMonom R.toUSetoidSemiring ρ m)
                                    (evalUMonom R.toUSetoidSemiring ρ m'))
    S.trans (R.add_congr hhead (evalUSignedPoly_scale R ρ neg k m qs))
            (S.symm (R.left_distrib _ _ _))

theorem evalUSignedPoly_mulAcc {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (ρ : Nat → S.Carrier) :
    ∀ (p q : List (Bool × Nat × List Nat)) (stk : List (Option (List (Bool × Nat × List Nat)))),
      S.equiv (evalUSignedPoly R ρ (uSignedPolyMulAcc p q stk))
              (R.add (R.mul (evalUSignedPoly R ρ p) (evalUSignedPoly R ρ q))
                     (evalUSignedPoly R ρ (uFlushCarry [] uSignedPolyAdd stk)))
  | [], q, _ =>
    S.symm (S.trans (R.add_congr (R.zero_mul (evalUSignedPoly R ρ q)) (S.refl _))
                    (R.zero_add _))
  | (neg, k, m) :: ps, q, stk =>
    let sc := uSignedPolyScale neg k m q
    let eq := evalUSignedPoly R ρ q
    let eps := evalUSignedPoly R ρ ps
    let et := evalUSignedTerm R ρ neg k m
    let ef := evalUSignedPoly R ρ (uFlushCarry [] uSignedPolyAdd stk)
    have ih := evalUSignedPoly_mulAcc R ρ ps q (uMergeCarry uSignedPolyAdd sc stk)
    have hcarry := eval_uMergeCarry R.toUSetoidCommMonoid [] uSignedPolyAdd (evalUSignedPoly R ρ)
      (evalUSignedPoly_add R ρ) sc stk
    S.trans ih
      (S.trans (R.add_congr (S.refl (R.mul eps eq))
                 (S.trans hcarry (R.add_congr (evalUSignedPoly_scale R ρ neg k m q) (S.refl ef))))
        (S.trans (S.symm (R.add_assoc (R.mul eps eq) (R.mul et eq) ef))
          (R.add_congr
            (S.trans (R.add_comm (R.mul eps eq) (R.mul et eq)) (S.symm (R.right_distrib et eps eq)))
            (S.refl ef))))

theorem evalUSignedPoly_mul {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (ρ : Nat → S.Carrier) (p q : List (Bool × Nat × List Nat)) :
    S.equiv (evalUSignedPoly R ρ (uSignedPolyMul p q))
            (R.mul (evalUSignedPoly R ρ p) (evalUSignedPoly R ρ q)) :=
  S.trans (evalUSignedPoly_mulAcc R ρ p q []) (R.add_zero _)

/-- Open syntactic polynomial AST over `USetoidCommRing`. -/
inductive URingExpr : Type
  | zero : URingExpr
  | one  : URingExpr
  | var  : Nat → URingExpr
  | add  : URingExpr → URingExpr → URingExpr
  | neg  : URingExpr → URingExpr
  | sub  : URingExpr → URingExpr → URingExpr
  | mul  : URingExpr → URingExpr → URingExpr

def evalURingExpr {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (ρ : Nat → S.Carrier) :
    URingExpr → S.Carrier
  | .zero      => R.zero
  | .one       => R.one
  | .var i     => ρ i
  | .add e1 e2 => R.add (evalURingExpr R ρ e1) (evalURingExpr R ρ e2)
  | .neg e     => R.neg (evalURingExpr R ρ e)
  | .sub e1 e2 => R.sub (evalURingExpr R ρ e1) (evalURingExpr R ρ e2)
  | .mul e1 e2 => R.mul (evalURingExpr R ρ e1) (evalURingExpr R ρ e2)

def uNormRing : URingExpr → List (Bool × Nat × List Nat)
  | .zero      => []
  | .one       => [(false, 0, [])]
  | .var i     => [(false, 0, [i])]
  | .add e1 e2 => uSignedPolyAdd (uNormRing e1) (uNormRing e2)
  | .neg e     => uSignedPolyNeg (uNormRing e)
  | .sub e1 e2 => uSignedPolyAdd (uNormRing e1) (uSignedPolyNeg (uNormRing e2))
  | .mul e1 e2 => uSignedPolyMul (uNormRing e1) (uNormRing e2)

theorem evalUSignedPoly_uNormRing {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (ρ : Nat → S.Carrier) :
    ∀ e : URingExpr,
      S.equiv (evalUSignedPoly R ρ (uNormRing e)) (evalURingExpr R ρ e)
  | .zero => S.refl R.zero
  | .one  => S.trans (R.add_zero (R.mul R.one R.one)) (R.mul_one R.one)
  | .var i =>
    S.trans (R.add_zero (R.mul R.one (R.mul (ρ i) R.one)))
      (S.trans (R.one_mul (R.mul (ρ i) R.one)) (R.mul_one (ρ i)))
  | .add e1 e2 =>
    S.trans (evalUSignedPoly_add R ρ (uNormRing e1) (uNormRing e2))
            (R.add_congr (evalUSignedPoly_uNormRing R ρ e1) (evalUSignedPoly_uNormRing R ρ e2))
  | .neg e =>
    S.trans (evalUSignedPoly_neg R ρ (uNormRing e))
            (R.neg_congr (evalUSignedPoly_uNormRing R ρ e))
  | .sub e1 e2 =>
    S.trans (evalUSignedPoly_add R ρ (uNormRing e1) (uSignedPolyNeg (uNormRing e2)))
      (S.trans
        (R.add_congr (evalUSignedPoly_uNormRing R ρ e1)
          (S.trans (evalUSignedPoly_neg R ρ (uNormRing e2))
                   (R.neg_congr (evalUSignedPoly_uNormRing R ρ e2))))
        (S.symm (R.sub_def (evalURingExpr R ρ e1) (evalURingExpr R ρ e2))))
  | .mul e1 e2 =>
    S.trans (evalUSignedPoly_mul R ρ (uNormRing e1) (uNormRing e2))
            (R.mul_congr (evalUSignedPoly_uNormRing R ρ e1) (evalUSignedPoly_uNormRing R ρ e2))

def UFreeCommRingSetoid : SetoidCarrier.{0} where
  Carrier := URingExpr
  equiv   := fun e1 e2 => uNormRing e1 = uNormRing e2
  refl    := fun _ => rfl
  symm    := Eq.symm
  trans   := Eq.trans

/-- **Rule-1 `FreeTheoryAlgebra` for `USetoidCommRing`**! -/
def uCommRingFreeAlgebra :
    FreeTheoryAlgebra.{u, u, 0} Nat UFreeCommRingSetoid USetoidCommRing where
  var  := URingExpr.var
  eval := fun {M} instM ρ =>
    { toFun := evalURingExpr instM ρ
      congr := fun {e1 e2} hnorm =>
        have h1 := evalUSignedPoly_uNormRing instM ρ e1
        have h2 := evalUSignedPoly_uNormRing instM ρ e2
        have hmid : M.equiv (evalUSignedPoly instM ρ (uNormRing e1))
                            (evalUSignedPoly instM ρ (uNormRing e2)) :=
          by rw [hnorm]; exact M.refl _
        M.trans (M.symm h1) (M.trans hmid h2) }
  eval_var := fun {M} _ ρ x => M.refl (ρ x)

/-- **One-line Rule-1 Universal Polynomial Theorem Prover (`uCommRingNorm_decide`)**! -/
theorem uCommRingNorm_decide {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (ρ : Nat → S.Carrier) (e1 e2 : URingExpr)
    (h_norm : uNormRing e1 = uNormRing e2) :
    S.equiv (evalURingExpr R ρ e1) (evalURingExpr R ρ e2) :=
  universal_open_equation_transfer uCommRingFreeAlgebra e1 e2 h_norm R ρ

/-! ## 5. Automatic `Init`-Only Named-Variable Reification Frontend (`u_ring_eq%`, `u_ring`) -/

/-- List-backed variable lookup reducing definitionally (`rfl`) on concrete variable indices. -/
def uEnvLookup {α : Type u} (dflt : α) : List α → Nat → α
  | [], _        => dflt
  | x :: _, 0    => x
  | _ :: xs, k + 1 => uEnvLookup dflt xs k

/-- Exact `Nat → URingExpr` numeral embedding (`0 ↦ .zero`, `1 ↦ .one`, `k+2 ↦ natCast (k+1) + 1`). -/
def URingExpr.natCast : Nat → URingExpr
  | 0     => .zero
  | 1     => .one
  | k + 2 => .add (URingExpr.natCast (k + 1)) .one

/-- Exact natural-number power on `URingExpr` (`a^2 ≡ a * a`, `a^3 ≡ (a * a) * a` definitionally). -/
def URingExpr.pow : URingExpr → Nat → URingExpr
  | _, 0     => .one
  | e, 1     => e
  | e, k + 2 => .mul (URingExpr.pow e (k + 1)) e

instance : Add URingExpr := ⟨URingExpr.add⟩
instance : Sub URingExpr := ⟨URingExpr.sub⟩
instance : Mul URingExpr := ⟨URingExpr.mul⟩
instance : Neg URingExpr := ⟨URingExpr.neg⟩
instance (n : Nat) : OfNat URingExpr n := ⟨URingExpr.natCast n⟩
instance : HPow URingExpr Nat URingExpr := ⟨URingExpr.pow⟩

/-- Recursive `Init`-only HOAS binder shadowing user variables `[x0, x1, ...]` as `URingExpr` ASTs. -/
syntax "uReifyRingStep% " "(" term ")" " [" ident,* "] " term : term
macro_rules
  | `(uReifyRingStep% ($_) [] $body) => `($body)
  | `(uReifyRingStep% ($idx) [$x:ident] $body) =>
    `((fun ($x : URingExpr) => $body) (URingExpr.var $idx))
  | `(uReifyRingStep% ($idx) [$x:ident, $xs:ident,*] $body) =>
    `((fun ($x : URingExpr) => uReifyRingStep% ($idx + 1) [$xs,*] $body) (URingExpr.var $idx))

/-- Zero-axiom `Init`-only named-variable ring reification & normalization macro (`0` `import Lean`). -/
macro "u_ring_eq% " R:term:max " [" xs:ident,* "] " lhs:term:51 " = " rhs:term:51 : term =>
  `(uCommRingNorm_decide $R (uEnvLookup ($R).zero [$xs,*])
      (uReifyRingStep% (0) [$xs,*] $lhs) (uReifyRingStep% (0) [$xs,*] $rhs) rfl)

/-- Zero-axiom `Init`-only named-variable ring normalization tactic (`u_ring R [a, b, ...] lhs = rhs`). -/
macro "u_ring " R:term:max " [" xs:ident,* "] " lhs:term:51 " = " rhs:term:51 : tactic =>
  `(tactic| exact u_ring_eq% $R [$xs,*] $lhs = $rhs)

/-- **Gauss's 3-Variable Cubic Factorization Identity (`uRing_gauss_cubic_identity`)**:
    Proved in **1 line** via automatic `Init`-only named-variable reification `u_ring`
    with zero hand-written `URingExpr` ASTs and strictly **zero axioms**! -/
theorem uRing_gauss_cubic_identity {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (a b c : S.Carrier) :
    let three := R.add (R.add R.one R.one) R.one
    S.equiv
      (R.sub (R.add (R.add (R.mul (R.mul a a) a) (R.mul (R.mul b b) b)) (R.mul (R.mul c c) c))
             (R.mul three (R.mul (R.mul a b) c)))
      (R.mul (R.add (R.add a b) c)
             (R.sub (R.sub (R.sub (R.add (R.add (R.mul a a) (R.mul b b)) (R.mul c c))
                                  (R.mul a b))
                           (R.mul b c))
                    (R.mul c a))) := by
  u_ring R [a, b, c]
    (a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c)) =
    ((a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a))

end FieldLean.Core
