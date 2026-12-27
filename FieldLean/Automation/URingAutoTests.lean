import FieldLean.Automation.URingAuto

set_option autoImplicit false

/-!
# FieldLean.Automation.URingAutoTests — Verification & Zero-Axiom Audit of `u_ring_auto` & `u_ring_rw`

Certifies both top-level reflective ring normalization (`by u_ring_auto`) and deep zero-axiom
Setoid subterm rewriting inside compound `Prop` and `Type v` goals (`by u_ring_rw [lhs => rhs]`),
verifying via `#print axioms` that **every** proved theorem and constructive witness depends on
**strictly zero axioms** and **zero `Lean.*` constants**.
-/

namespace FieldLean.Automation.Tests

open FieldLean.Core

universe u v

/-- Gauss's 3-variable cubic factorization identity proved with **1 word** (`by u_ring_auto`),
    with **right-associated** cubes `a * (a * a)` and local `let` numeral `three` — zero manual
    re-typing of LHS or RHS! -/
theorem uRingAuto_gauss_cubic_right_assoc {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (a b c : S.Carrier) :
    let three := R.add R.one (R.add R.one R.one)
    S.equiv
      (R.sub (R.add (R.mul a (R.mul a a)) (R.add (R.mul b (R.mul b b)) (R.mul c (R.mul c c))))
             (R.mul three (R.mul a (R.mul b c))))
      (R.mul (R.add a (R.add b c))
             (R.sub (R.add (R.mul a a) (R.add (R.mul b b) (R.mul c c)))
                    (R.add (R.mul a b) (R.add (R.mul b c) (R.mul c a))))) := by
  u_ring_auto

/-- Exact same left-associated Gauss cubic goal as `uRing_gauss_cubic_identity` for direct
    head-to-head elaboration/typecheck timing comparison (`u_ring` vs. `u_ring_auto`). -/
theorem uRingAuto_gauss_cubic_left_assoc {S : SetoidCarrier.{u}}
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
  u_ring_auto

/-- Brahmagupta–Fibonacci 4-variable two-square identity with arbitrary opaque subterm atoms. -/
theorem uRingAuto_brahmagupta_fibonacci {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (a b c d : S.Carrier) :
    S.equiv
      (R.mul (R.add (R.mul a a) (R.mul b b)) (R.add (R.mul c c) (R.mul d d)))
      (R.add (R.mul (R.sub (R.mul a c) (R.mul b d)) (R.sub (R.mul a c) (R.mul b d)))
             (R.mul (R.add (R.mul a d) (R.mul b c)) (R.add (R.mul a d) (R.mul b c)))) := by
  u_ring_auto

/-- `unatCast` numeral reification inside `u_ring_auto`: `(x + 2)^2 - x^2 = 4x + 4`. -/
theorem uRingAuto_unatCast_binomial {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (x : S.Carrier) :
    S.equiv
      (R.sub (R.mul (R.add x (unatCast R.toUSetoidSemiring 2))
                    (R.add x (unatCast R.toUSetoidSemiring 2)))
             (R.mul x x))
      (R.add (R.mul (unatCast R.toUSetoidSemiring 4) x)
             (unatCast R.toUSetoidSemiring 4)) := by
  u_ring_auto

/-- Constructive AM–GM square bound `0 ≤ (a + b)^2 - 4ab` inside ANY `USetoidOrderedField`
    proved via `u_ring_rw` subterm rewriting inside `F.le` (`0` trichotomy, `0` LPO, `0` axioms). -/
theorem uRingRw_orderedField_am_gm {S : SetoidCarrier.{u}}
    (F : USetoidOrderedField.{u, v} S) (a b : S.Carrier) :
    F.le F.zero
      (F.sub (F.mul (F.add a b) (F.add a b))
             (F.mul (unatCast F.toUSetoidSemiring 4) (F.mul a b))) := by
  u_ring_rw [F.sub (F.mul (F.add a b) (F.add a b))
                   (F.mul (unatCast F.toUSetoidSemiring 4) (F.mul a b)) =>
             F.mul (F.sub a b) (F.sub a b)]
  exact uOrderedField_sq_nonneg F (F.sub a b)

/-- Deep subterm rewrite inside `ExtPred.holds (f.toFun ...)` for any `ExtPred` and `SetoidMap`. -/
theorem uRingRw_extPred_setoidMap_subterm {S1 S2 : SetoidCarrier.{u}}
    (R : USetoidCommRing S1) (f : SetoidMap S1 S2) (P : ExtPred S2)
    (a b : S1.Carrier)
    (h : P.holds (f.toFun (R.sub (R.mul a a) (R.mul b b)))) :
    P.holds (f.toFun (R.mul (R.add a b) (R.sub a b))) := by
  u_ring_rw [R.mul (R.add a b) (R.sub a b) => R.sub (R.mul a a) (R.mul b b)]
  exact h

/-- Constructive `Type v`-valued strict positivity witness `0 < (a + b)^2 - 2ab` from `a # 0 ∨ b # 0`,
    rewriting inside `Type v` (impossible via `Quot.ind`) with strictly zero axioms. -/
def uRingRw_strict_pos_type_witness {S : SetoidCarrier.{u}}
    (F : USetoidOrderedField.{u, v} S) (a b : S.Carrier)
    (hab : PSum (F.apartZero a) (F.apartZero b)) :
    F.lt F.zero
      (F.sub (F.mul (F.add a b) (F.add a b))
             (F.mul (unatCast F.toUSetoidSemiring 2) (F.mul a b))) := by
  u_ring_rw [F.sub (F.mul (F.add a b) (F.add a b))
                   (F.mul (unatCast F.toUSetoidSemiring 2) (F.mul a b)) =>
             F.add (F.mul a a) (F.mul b b)]
  exact uOrderedField_sum_sq_pos F hab

/-- Compound conjunction + outer `SetoidMap.toFun` congruence closed in one `by u_ring_auto`. -/
theorem uRingAuto_compound_conj_and_map {S1 S2 : SetoidCarrier.{u}}
    (R : USetoidCommRing S1) (f : SetoidMap S1 S2) (a b : S1.Carrier) :
    S2.equiv (f.toFun (R.mul (R.add a b) (R.sub a b)))
             (f.toFun (R.sub (R.mul a a) (R.mul b b))) ∧
    S1.equiv (R.add (R.mul a b) (R.mul b a))
             (R.mul (unatCast R.toUSetoidSemiring 2) (R.mul a b)) := by
  u_ring_auto

#print axioms uRingAuto_gauss_cubic_right_assoc
#print axioms uRingAuto_gauss_cubic_left_assoc
#print axioms uRingAuto_brahmagupta_fibonacci
#print axioms uRingAuto_unatCast_binomial
#print axioms uRingRw_orderedField_am_gm
#print axioms uRingRw_extPred_setoidMap_subterm
#print axioms uRingRw_strict_pos_type_witness
#print axioms uRingAuto_compound_conj_and_map

end FieldLean.Automation.Tests
