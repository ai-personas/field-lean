import FieldLean.Tactics.URingAuto

set_option autoImplicit false

/-!
# FieldLean.Tactics.URingAutoTests — Verification & Zero-Axiom Audit of `u_ring_auto`

Proves benchmark ring identities via automatic `MetaM` goal reification (`by u_ring_auto`)
— including **right-associated** products and local `let` numerals that cannot be unified by
fixed left-associated syntax macros — and certifies via `#print axioms` that every proved
theorem depends on **strictly zero axioms** and **zero `Lean.*` constants**.
-/

namespace FieldLean.Tactics.Tests

open FieldLean.Core

universe u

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

#print axioms uRingAuto_gauss_cubic_right_assoc
#print axioms uRingAuto_gauss_cubic_left_assoc
#print axioms uRingAuto_brahmagupta_fibonacci
#print axioms uRingAuto_unatCast_binomial

end FieldLean.Tactics.Tests
