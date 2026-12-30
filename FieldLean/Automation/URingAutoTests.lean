import FieldLean.Automation.URingAuto
import FieldLean.Core.Functors.CayleyDicksonAndJets
import FieldLean.Core.DiracSheafTheory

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

/-- **Real-Scale Benchmark 1 — 8-Variable Euler 4-Square Identity** proved in **1 word** (`by u_ring_auto`),
    with local `let` bindings automatically zeta-expanded (`0` axioms, `0` manual AST construction). -/
theorem uRingAuto_euler_four_square {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (a1 a2 a3 a4 b1 b2 b3 b4 : S.Carrier) :
    let c1 := R.sub (R.sub (R.sub (R.mul a1 b1) (R.mul a2 b2)) (R.mul a3 b3)) (R.mul a4 b4)
    let c2 := R.sub (R.add (R.add (R.mul a1 b2) (R.mul a2 b1)) (R.mul a3 b4)) (R.mul a4 b3)
    let c3 := R.add (R.add (R.sub (R.mul a1 b3) (R.mul a2 b4)) (R.mul a3 b1)) (R.mul a4 b2)
    let c4 := R.add (R.sub (R.add (R.mul a1 b4) (R.mul a2 b3)) (R.mul a3 b2)) (R.mul a4 b1)
    let nA := R.add (R.add (R.add (R.mul a1 a1) (R.mul a2 a2)) (R.mul a3 a3)) (R.mul a4 a4)
    let nB := R.add (R.add (R.add (R.mul b1 b1) (R.mul b2 b2)) (R.mul b3 b3)) (R.mul b4 b4)
    let nC := R.add (R.add (R.add (R.mul c1 c1) (R.mul c2 c2)) (R.mul c3 c3)) (R.mul c4 c4)
    S.equiv nC (R.mul nA nB) := by
  u_ring_auto

/-- **Real-Scale Benchmark 2 — 18-Variable `3×3` Determinant Multiplicativity** (`det(A·B) ≈ det(A)·det(B)`)
    proved in **1 word** (`by u_ring_auto`) over any `USetoidCommRing R` (`0` axioms). -/
theorem uRingAuto_mat3_det_mul {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22
     b00 b01 b02 b10 b11 b12 b20 b21 b22 : S.Carrier) :
    let c00 := R.add (R.add (R.mul a00 b00) (R.mul a01 b10)) (R.mul a02 b20)
    let c01 := R.add (R.add (R.mul a00 b01) (R.mul a01 b11)) (R.mul a02 b21)
    let c02 := R.add (R.add (R.mul a00 b02) (R.mul a01 b12)) (R.mul a02 b22)
    let c10 := R.add (R.add (R.mul a10 b00) (R.mul a11 b10)) (R.mul a12 b20)
    let c11 := R.add (R.add (R.mul a10 b01) (R.mul a11 b11)) (R.mul a12 b21)
    let c12 := R.add (R.add (R.mul a10 b02) (R.mul a11 b12)) (R.mul a12 b22)
    let c20 := R.add (R.add (R.mul a20 b00) (R.mul a21 b10)) (R.mul a22 b20)
    let c21 := R.add (R.add (R.mul a20 b01) (R.mul a21 b11)) (R.mul a22 b21)
    let c22 := R.add (R.add (R.mul a20 b02) (R.mul a21 b12)) (R.mul a22 b22)
    let detA := R.add (R.sub (R.mul a00 (R.sub (R.mul a11 a22) (R.mul a12 a21)))
                             (R.mul a01 (R.sub (R.mul a10 a22) (R.mul a12 a20))))
                      (R.mul a02 (R.sub (R.mul a10 a21) (R.mul a11 a20)))
    let detB := R.add (R.sub (R.mul b00 (R.sub (R.mul b11 b22) (R.mul b12 b21)))
                             (R.mul b01 (R.sub (R.mul b10 b22) (R.mul b12 b20))))
                      (R.mul b02 (R.sub (R.mul b10 b21) (R.mul b11 b20)))
    let detC := R.add (R.sub (R.mul c00 (R.sub (R.mul c11 c22) (R.mul c12 c21)))
                             (R.mul c01 (R.sub (R.mul c10 c22) (R.mul c12 c20))))
                      (R.mul c02 (R.sub (R.mul c10 c21) (R.mul c11 c20)))
    S.equiv detC (R.mul detA detB) := by
  u_ring_auto

/-! ## Real `FieldLeanCore` Theorem Replays (Direct Carrier/Product Unfolding — 1 Word!)

Each replay below proves the **exact** theorem statement from `FieldLeanCore`
(`DiracSheafTheory.lean` and `CayleyDicksonAndJets.lean`) directly on the native
`UMat2` / `UMat3` / `UQuat` / `UOct` structures with **zero** hand-written `URingExpr`
AST helpers (`um2DetE`, `um3DetE`, `UQuatExpr`, `uoMulLoE`, etc.), demonstrating
exact before/after proof compression at strictly `0` axioms. -/

/-- Exact replay of `DiracSheafTheory.uMat2_det_mul_and_cramer` (Core: 17 L manual AST+proof -> 1 word). -/
theorem uRingAuto_coreReplay_mat2_det_cramer {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (A B : UMat2 S.Carrier) :
    S.equiv (uMat2Det R (uMat2Mul R A B)) (R.mul (uMat2Det R A) (uMat2Det R B)) ∧
    S.equiv (uMat2Mul R A (uMat2Adj R A)).m00 (uMat2Det R A) ∧
    S.equiv (uMat2Mul R A (uMat2Adj R A)).m01 R.zero ∧
    S.equiv (uMat2Mul R A (uMat2Adj R A)).m10 R.zero ∧
    S.equiv (uMat2Mul R A (uMat2Adj R A)).m11 (uMat2Det R A) := by
  u_ring_auto

/-- Exact replay of `DiracSheafTheory.uMat3_det_mul` on native `UMat3` (18 vars; Core: 25 L manual AST+proof -> 1 word). -/
theorem uRingAuto_coreReplay_mat3_det_mul {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (A B : UMat3 S.Carrier) :
    S.equiv (uMat3Det R (uMat3Mul R A B)) (R.mul (uMat3Det R A) (uMat3Det R B)) := by
  u_ring_auto

/-- Exact replay of `CayleyDicksonAndJets.uQuat_mul_conj_and_euler_four_square` on native `UQuat`
    (8 vars, 5 equations across `UQuatSetoid` + norm; Core: 7 L proof + 40 L `UQuatExpr` AST -> 1 word). -/
theorem uRingAuto_coreReplay_quat_euler4 {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a b : UQuat S.Carrier) :
    (UQuatSetoid S).equiv
      (uQuatMul R a (uQuatConj R a))
      ⟨uQuatNormSq R a, R.zero, R.zero, R.zero⟩ ∧
    S.equiv (uQuatNormSq R (uQuatMul R a b))
            (R.mul (uQuatNormSq R a) (uQuatNormSq R b)) := by
  u_ring_auto

/-- Exact replay of `CayleyDicksonAndJets.uOct_left_and_right_alternativity` on native `UOct`
    (16 vars, 24 `S.equiv` component equations across `UOctSetoid`; Core: 53 L manual AST+proof -> 1 word). -/
theorem uRingAuto_coreReplay_oct_alternativity {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x y : UOct S.Carrier) :
    (UOctSetoid S).equiv (uOctMul R (uOctMul R x x) y) (uOctMul R x (uOctMul R x y)) ∧
    (UOctSetoid S).equiv (uOctMul R (uOctMul R y x) x) (uOctMul R y (uOctMul R x x)) ∧
    (UOctSetoid S).equiv (uOctConj R (uOctMul R x y)) (uOctMul R (uOctConj R y) (uOctConj R x)) := by
  u_ring_auto

/-- Exact replay of `CayleyDicksonAndJets.uOct_degen_graves_eight_square` on native `UOct`
    (16 vars, 9 equations incl. 8-square norm; Core: 16 L manual AST+proof -> 1 word). -/
theorem uRingAuto_coreReplay_oct_degen_graves8 {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x y : UOct S.Carrier) :
    (UOctSetoid S).equiv
      (uOctMul R x (uOctConj R x))
      ⟨⟨uOctNormSq R x, R.zero, R.zero, R.zero⟩, (UQuatRing R).zero⟩ ∧
    S.equiv (uOctNormSq R (uOctMul R x y))
            (R.mul (uOctNormSq R x) (uOctNormSq R y)) := by
  u_ring_auto

/-- **User-Extensible `Type v` Setoid Rewriting (`u_ring_rw [lhs => rhs] with hCongr`)**:
    Rewrites inside an arbitrary user-defined `Type v` constructive predicate `P : S.Carrier → Type v`
    using a user-supplied zero-axiom congruence combinator `hCongr` (impossible via `Quot.ind`). -/
def uRingRw_user_congr_type_witness {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) (P : S.Carrier → Type v)
    (hCongr : ∀ {x y : S.Carrier}, S.equiv x y → P x → P y)
    (a b : S.Carrier)
    (hw : P (R.add (R.mul a a) (R.mul b b))) :
    P (R.sub (R.mul (R.add a b) (R.add a b))
             (R.mul (unatCast R.toUSetoidSemiring 2) (R.mul a b))) := by
  u_ring_rw [R.sub (R.mul (R.add a b) (R.add a b))
                   (R.mul (unatCast R.toUSetoidSemiring 2) (R.mul a b)) =>
             R.add (R.mul a a) (R.mul b b)] with hCongr
  exact hw

/-- **Constructive 2D Cauchy–Schwarz Inequality (`u_ring_rw` inside `USetoidOrderedField.le`)**:
    Proves `0 ≤ (a² + b²)(c² + d²) - (ac + bd)²` in 2 lines by rewriting the RHS to `(ad - bc)²`
    via `u_ring_rw` and closing with `uOrderedField_sq_nonneg` (`0` axioms, `0` trichotomy). -/
theorem uRingRw_cauchy_schwarz_2d {S : SetoidCarrier.{u}}
    (F : USetoidOrderedField.{u, v} S) (a b c d : S.Carrier) :
    F.le F.zero
      (F.sub (F.mul (F.add (F.mul a a) (F.mul b b)) (F.add (F.mul c c) (F.mul d d)))
             (F.mul (F.add (F.mul a c) (F.mul b d)) (F.add (F.mul a c) (F.mul b d)))) := by
  u_ring_rw [F.sub (F.mul (F.add (F.mul a a) (F.mul b b)) (F.add (F.mul c c) (F.mul d d)))
                   (F.mul (F.add (F.mul a c) (F.mul b d)) (F.add (F.mul a c) (F.mul b d))) =>
             F.mul (F.sub (F.mul a d) (F.mul b c)) (F.sub (F.mul a d) (F.mul b c))]
  exact uOrderedField_sq_nonneg F (F.sub (F.mul a d) (F.mul b c))

#print axioms uRingAuto_gauss_cubic_right_assoc
#print axioms uRingAuto_gauss_cubic_left_assoc
#print axioms uRingAuto_brahmagupta_fibonacci
#print axioms uRingAuto_unatCast_binomial
#print axioms uRingRw_orderedField_am_gm
#print axioms uRingRw_extPred_setoidMap_subterm
#print axioms uRingRw_strict_pos_type_witness
#print axioms uRingAuto_compound_conj_and_map
#print axioms uRingAuto_euler_four_square
#print axioms uRingAuto_mat3_det_mul
#print axioms uRingAuto_coreReplay_mat2_det_cramer
#print axioms uRingAuto_coreReplay_mat3_det_mul
#print axioms uRingAuto_coreReplay_quat_euler4
#print axioms uRingAuto_coreReplay_oct_alternativity
#print axioms uRingAuto_coreReplay_oct_degen_graves8
#print axioms uRingRw_user_congr_type_witness
#print axioms uRingRw_cauchy_schwarz_2d

end FieldLean.Automation.Tests
