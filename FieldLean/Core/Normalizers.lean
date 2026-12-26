import FieldLean.Core.Meta.TransferCalculus
import FieldLean.Core.Theories.Lattice

set_option autoImplicit false

/-!
# FieldLean.Core.Normalizers — Rule-1 Universal `CommSemiring` & `CommRing` Polynomial Normalizers

Zero-axiom, 100% structural-recursion, linear-merge implementation of **Rule 1 (Initial / Free
Algebra Evaluation)** from the 5-Rule Theorem Transfer Calculus (`0` axioms, `0` `simp`,
`0` `funext`, `0` `WellFounded.fix`):

1. **Universal `UCommSemiring` Multivariate Normalizer (`uCommSemiringFreeAlgebra`)**:
   Canonical sorted sparse polynomials in $\mathbb{N}[X_0, X_1, \dots]$ with $O(|p|+|q|)$ curried
   structural merge, instantiated as a `FreeTheoryAlgebra Nat UFreeCommSemiringSetoid UCommSemiring`.
2. **Universal `USetoidCommRing` Multivariate Normalizer (`uCommRingFreeAlgebra`)**:
   Canonical sorted nonzero-signed sparse polynomials in $\mathbb{Z}[X_0, X_1, \dots]$ with
   $O(|p|+|q|)$ curried structural merge, instantiated as a
   `FreeTheoryAlgebra Nat UFreeCommRingSetoid USetoidCommRing`.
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
def uMonomCmp : List Nat → List Nat → Ordering
  | [], []           => .eq
  | [], _ :: _       => .lt
  | _ :: _, []       => .gt
  | v :: vs, w :: ws =>
    match uNatCmp v w with
    | .lt => .lt
    | .gt => .gt
    | .eq => uMonomCmp vs ws

theorem uMonomCmp_eq : ∀ {m1 m2 : List Nat}, uMonomCmp m1 m2 = .eq → m1 = m2
  | [], [], _           => rfl
  | [], _ :: _, h       => nomatch h
  | _ :: _, [], h       => nomatch h
  | v :: vs, w :: ws, h => by
    unfold uMonomCmp at h
    cases hvw : uNatCmp v w with
    | lt => rw [hvw] at h; exact nomatch h
    | gt => rw [hvw] at h; exact nomatch h
    | eq =>
      rw [hvw] at h
      rw [uNatCmp_eq hvw, uMonomCmp_eq h]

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

def uPosPolyScale (k : Nat) (m : List Nat) :
    List (Nat × List Nat) → List (Nat × List Nat)
  | []               => []
  | (k', m') :: rest =>
    uPosPolyAdd [(k * k' + k + k', uMonomMul m m')] (uPosPolyScale k m rest)

def uPosPolyMul : List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | [], _           => []
  | (k, m) :: ps, q => uPosPolyAdd (uPosPolyScale k m q) (uPosPolyMul ps q)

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
    have hhead : S.equiv (evalUPosPoly RS ρ [(k * k' + k + k', uMonomMul m m')])
                         (R.mul (evalUPosTerm RS ρ k m) (evalUPosTerm RS ρ k' m')) :=
      S.trans (R.add_zero _)
        (S.trans (R.mul_congr (unatCastPos_mul RS k k') (evalUMonom_mul R ρ m m'))
                 (uCommSemiring_mul4_swap R (unatCastPos RS k) (unatCastPos RS k')
                                            (evalUMonom RS ρ m) (evalUMonom RS ρ m')))
    S.trans (evalUPosPoly_add R ρ [(k * k' + k + k', uMonomMul m m')] (uPosPolyScale k m qs))
      (S.trans (R.add_congr hhead (evalUPosPoly_scale R ρ k m qs))
               (S.symm (R.left_distrib _ _ _)))

theorem evalUPosPoly_mul {S : SetoidCarrier.{u}} (R : UCommSemiring S)
    (ρ : Nat → S.Carrier) :
    ∀ (p q : List (Nat × List Nat)),
      S.equiv (evalUPosPoly R.toUSetoidSemiring ρ (uPosPolyMul p q))
              (R.mul (evalUPosPoly R.toUSetoidSemiring ρ p) (evalUPosPoly R.toUSetoidSemiring ρ q))
  | [], q => S.symm (R.zero_mul (evalUPosPoly R.toUSetoidSemiring ρ q))
  | (k, m) :: ps, q =>
    S.trans (evalUPosPoly_add R ρ (uPosPolyScale k m q) (uPosPolyMul ps q))
      (S.trans (R.add_congr (evalUPosPoly_scale R ρ k m q) (evalUPosPoly_mul R ρ ps q))
               (S.symm (R.right_distrib _ _ _)))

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

def uSignedPolyScale (neg : Bool) (k : Nat) (m : List Nat) :
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)
  | [] => []
  | (neg', k', m') :: rest =>
    uSignedPolyAdd [(xor neg neg', k * k' + k + k', uMonomMul m m')]
      (uSignedPolyScale neg k m rest)

def uSignedPolyMul :
    List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat) → List (Bool × Nat × List Nat)
  | [], _                => []
  | (neg, k, m) :: ps, q => uSignedPolyAdd (uSignedPolyScale neg k m q) (uSignedPolyMul ps q)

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
        (evalUSignedPoly R ρ [(xor neg neg', k * k' + k + k', uMonomMul m m')])
        (R.mul (evalUSignedTerm R ρ neg k m) (evalUSignedTerm R ρ neg' k' m')) :=
      S.trans (R.add_zero _)
        (S.trans
          (R.mul_congr (evalUSignedCoeff_mul R neg k neg' k') (evalUMonom_mul CS ρ m m'))
          (uCommSemiring_mul4_swap CS (evalUSignedCoeff R neg k) (evalUSignedCoeff R neg' k')
                                      (evalUMonom R.toUSetoidSemiring ρ m)
                                      (evalUMonom R.toUSetoidSemiring ρ m')))
    S.trans
      (evalUSignedPoly_add R ρ [(xor neg neg', k * k' + k + k', uMonomMul m m')]
        (uSignedPolyScale neg k m qs))
      (S.trans (R.add_congr hhead (evalUSignedPoly_scale R ρ neg k m qs))
               (S.symm (R.left_distrib _ _ _)))

theorem evalUSignedPoly_mul {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (ρ : Nat → S.Carrier) :
    ∀ (p q : List (Bool × Nat × List Nat)),
      S.equiv (evalUSignedPoly R ρ (uSignedPolyMul p q))
              (R.mul (evalUSignedPoly R ρ p) (evalUSignedPoly R ρ q))
  | [], q => S.symm (R.zero_mul (evalUSignedPoly R ρ q))
  | (neg, k, m) :: ps, q =>
    S.trans (evalUSignedPoly_add R ρ (uSignedPolyScale neg k m q) (uSignedPolyMul ps q))
      (S.trans (R.add_congr (evalUSignedPoly_scale R ρ neg k m q) (evalUSignedPoly_mul R ρ ps q))
               (S.symm (R.right_distrib _ _ _)))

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

end FieldLean.Core
