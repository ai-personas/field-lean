import FieldLean.Analysis.RationalModel
import FieldLean.Analysis.QuadraticExtension
import FieldLean.Analysis.CauchyReal
import FieldLean.Analysis.ExponentialHyperbolic
import FieldLean.Analysis.TrigonometryPi
import FieldLean.Analysis.RiemannIntegralFTC
import FieldLean.Analysis.NonlinearMnaOde
import FieldLean.Analysis.ThermodynamicBounds

set_option autoImplicit false

universe u

/-!
# Constructive Quadratic Pell Units, Hyperbolic/Chebyshev Identities, FTC Quadrature, Differential Gronwall & Onsager Entropy Foundations

Zero-axiom constructive real and rational analysis spanning Brahmagupta-Pell unit closure in
`QuadExt`, hyperbolic addition and De Moivre power laws, Chebyshev and Dirichlet trigonometric
telescoping sums, constructive FTC integration by parts, Wronskian boundary identities, exact
trapezoidal/midpoint/Simpson `1/3` quadrature over `CauchyReal`, differential Gronwall exponential
bounds, Bregman-Legendre-Fenchel Young inequalities, Onsager-Schnakenberg detailed-balance entropy
production, Lagrange-Cauchy-Schwarz Gram identities, and homogeneous common-denominator rational
list summation (`0` axioms).
-/

namespace AxiomaticCircuits

/-- Galois conjugation on `QuadExt F d` is an involutive ring automorphism, sends `x * conj x`
    to `ofBase (norm x)`, and satisfies Brahmagupta–Fibonacci norm multiplicativity. -/
theorem quadExt_conj_ring_automorphism_and_brahmagupta_norm_mul
    {F : Type u} [OrderedField F] {d : F} [NonSquarePosClass F d] :
    (∀ x : QuadExt F d, QuadExt.conj (QuadExt.conj x) = x) ∧
    (∀ x y : QuadExt F d, QuadExt.conj (x + y) = QuadExt.conj x + QuadExt.conj y ∧
      QuadExt.conj (x * y) = QuadExt.conj x * QuadExt.conj y) ∧
    (∀ x : QuadExt F d, x * QuadExt.conj x = QuadExt.ofBase (QuadExt.norm x)) ∧
    (∀ x y : QuadExt F d, QuadExt.norm (x * y) = QuadExt.norm x * QuadExt.norm y) := by
  have h_invol : ∀ x : QuadExt F d, QuadExt.conj (QuadExt.conj x) = x := fun x =>
    QuadExt.ext rfl (by change -(-x.im) = x.im; rw [neg_neg])
  have h_hom : ∀ x y : QuadExt F d, QuadExt.conj (x + y) = QuadExt.conj x + QuadExt.conj y ∧
      QuadExt.conj (x * y) = QuadExt.conj x * QuadExt.conj y := fun x y =>
    ⟨QuadExt.ext rfl (by change -(x.im + y.im) = -x.im + -y.im; rw [neg_add]),
     QuadExt.conj_mul x y⟩
  have h_prod : ∀ x : QuadExt F d, x * QuadExt.conj x = QuadExt.ofBase (QuadExt.norm x) := fun x =>
    QuadExt.ext
      (by
        change x.re * x.re + d * (x.im * (-x.im)) = x.re * x.re - d * (x.im * x.im)
        rw [mul_neg, mul_neg, sub_eq_add_neg])
      (by change x.re * (-x.im) + x.im * x.re = 0; rw [mul_neg, mul_comm x.im x.re, neg_add_cancel])
  exact ⟨h_invol, h_hom, h_prod, fun x y => QuadExt.norm_mul x y⟩

/-- Pell norm-one unit predicate `N(u) = a² - d·b² = 1` on `QuadExt F d`. -/
def IsQuadExtPellUnit {F : Type u} [OrderedField F] {d : F} (u : QuadExt F d) : Prop := QuadExt.norm u = 1

/-- Natural number power `u^n` on `QuadExt F d`. -/
def quadExtPow {F : Type u} [OrderedField F] {d : F} (u : QuadExt F d) : Nat → QuadExt F d
  | 0 => QuadExt.one
  | n + 1 => QuadExt.mul (quadExtPow u n) u

/-- Pell norm-one units are closed under multiplication, Galois conjugation, and `quadExtPow`,
    satisfy `u ≠ 0` and `u⁻¹ = conj u`, and include universal Pell units for `d = 2` and `d = 3`. -/
theorem quadExt_pell_unit_group_closure_and_conjugate_inverse
    {F : Type u} [OrderedField F] {d : F} [hns : NonSquarePosClass F d] :
    (∀ u v : QuadExt F d, IsQuadExtPellUnit u → IsQuadExtPellUnit v → IsQuadExtPellUnit (u * v)) ∧
    (∀ u : QuadExt F d, IsQuadExtPellUnit u → IsQuadExtPellUnit (QuadExt.conj u) ∧
      (∀ n : Nat, IsQuadExtPellUnit (quadExtPow u n)) ∧ u ≠ 0 ∧ QuadExt.inv u = QuadExt.conj u) ∧
    IsQuadExtPellUnit (⟨(2 : F) + 1, 2⟩ : QuadExt F 2) ∧
    IsQuadExtPellUnit (⟨2, 1⟩ : QuadExt F ((2 : F) + 1)) := by
  have hneg0 : -(0 : F) = 0 := Eq.trans (Eq.symm (add_zero (-(0 : F)))) (neg_add_cancel (0 : F))
  have hnorm_one : QuadExt.norm (QuadExt.one : QuadExt F d) = 1 := by
    change (1 : F) * 1 - d * (0 * 0) = 1; rw [mul_one, mul_zero, mul_zero, sub_eq_add_neg, hneg0, add_zero]
  have h1_ne0 : (1 : F) ≠ 0 := fun h10 => by
    have hd0 : d = 0 := by
      calc d = (1 : F) * d := by rw [one_mul]
        _ = 0 := by rw [h10, zero_mul]
    exact OrderedField.lt_irrefl 0 (hd0 ▸ hns.proof.d_pos)
  have hdiv1 : ∀ a : F, a / 1 = a := fun a => by
    calc a / (1 : F) = (a * 1) / 1 := by rw [mul_one]
      _ = a := mul_div_cancel_right a h1_ne0
  have hmul_cl : ∀ u v : QuadExt F d, IsQuadExtPellUnit u → IsQuadExtPellUnit v → IsQuadExtPellUnit (u * v) :=
    fun u v hu hv => by
      unfold IsQuadExtPellUnit at hu hv ⊢
      exact Eq.trans (QuadExt.norm_mul u v) (by rw [hu, hv, mul_one])
  have hunit_props : ∀ u : QuadExt F d, IsQuadExtPellUnit u → IsQuadExtPellUnit (QuadExt.conj u) ∧
      (∀ n : Nat, IsQuadExtPellUnit (quadExtPow u n)) ∧ u ≠ 0 ∧ QuadExt.inv u = QuadExt.conj u := fun u hu => by
    unfold IsQuadExtPellUnit at hu
    have hconj : IsQuadExtPellUnit (QuadExt.conj u) := by
      change sq u.re - d * ((-u.im) * (-u.im)) = 1; rw [neg_mul_neg]; exact hu
    have hpow : ∀ n : Nat, IsQuadExtPellUnit (quadExtPow u n) := fun n => by
      induction n with
      | zero => exact hnorm_one
      | succ k ih =>
        have ih' : QuadExt.norm (quadExtPow u k) = 1 := ih
        exact Eq.trans (QuadExt.norm_mul (quadExtPow u k) u) (by rw [ih', hu, mul_one])
    have hne0 : u ≠ 0 := fun h0 => by
      have hn0 : QuadExt.norm (0 : QuadExt F d) = 0 := by
        change (0 : F) * 0 - d * (0 * 0) = 0; rw [mul_zero, mul_zero, sub_eq_add_neg, hneg0, add_zero]
      exact h1_ne0 (by rw [← hu, h0, hn0])
    have hinv : QuadExt.inv u = QuadExt.conj u := QuadExt.ext
      (by change u.re / QuadExt.norm u = u.re; rw [hu, hdiv1 u.re])
      (by change (-u.im) / QuadExt.norm u = -u.im; rw [hu, hdiv1 (-u.im)])
    exact ⟨hconj, hpow, hne0, hinv⟩
  have hsq1 : sq (1 : F) = 1 := by unfold sq; rw [mul_one]
  have hadd_r : ∀ a b : F, (a + b) - b = a := fun a b => by
    rw [sub_eq_add_neg, add_assoc a b (-b), add_neg_cancel b, add_zero a]
  have hadd_l : ∀ a b : F, (b + a) - b = a := fun a b => by rw [add_comm b a]; exact hadd_r a b
  have hsq11 : sq ((1 : F) + 1) = (1 + 2) + 1 := by
    calc sq ((1 : F) + 1) = (sq (1 : F) + (2 : F) * ((1 : F) * 1)) + sq (1 : F) := by
          rw [_root_.AxiomaticCircuits.shared_664_p01_add_sq]
      _ = (1 + 2) + 1 := by rw [hsq1, mul_one, mul_one]
  have h2 : (2 : F) = 1 + 1 := by
    have hrhs : sq ((1 : F) + 1) = (1 + (1 + 1)) + 1 := by
      unfold sq; rw [mul_add, mul_one, ← add_assoc (1 + 1) 1 1, add_assoc 1 1 1]
    have hstep := congrArg (fun t => t - (1 : F)) (Eq.trans (Eq.symm hsq11) hrhs)
    have heq1 : (1 : F) + 2 = 1 + (1 + 1) :=
      Eq.trans (Eq.symm (hadd_r (1 + 2) 1)) (Eq.trans hstep (hadd_r (1 + (1 + 1)) 1))
    exact Eq.trans (Eq.symm (hadd_l 2 1))
      (Eq.trans (congrArg (fun t => t - (1 : F)) heq1) (hadd_l (1 + 1) 1))
  have hpell2 : IsQuadExtPellUnit (⟨(2 : F) + 1, 2⟩ : QuadExt F 2) := by
    change sq ((2 : F) + 1) - (2 : F) * sq (2 : F) = 1
    have h_a : sq ((2 : F) + 1) = (sq (2 : F) + sq (2 : F)) + 1 := by
      calc sq ((2 : F) + 1) = (sq (2 : F) + (2 : F) * ((2 : F) * 1)) + sq (1 : F) := by
            rw [_root_.AxiomaticCircuits.shared_664_p01_add_sq]
        _ = (sq (2 : F) + sq (2 : F)) + 1 := by unfold sq; rw [mul_one, mul_one]
    have h_b : (2 : F) * sq (2 : F) = sq (2 : F) + sq (2 : F) :=
      Eq.trans (congrArg (fun t => t * sq (2 : F)) h2) (by dsimp only; rw [add_mul, one_mul])
    rw [h_a, h_b]; exact hadd_l 1 (sq (2 : F) + sq (2 : F))
  have hpell3 : IsQuadExtPellUnit (⟨2, 1⟩ : QuadExt F ((2 : F) + 1)) := by
    change sq (2 : F) - ((2 : F) + 1) * sq (1 : F) = 1
    have hsq2 : sq (2 : F) = ((2 : F) + 1) + 1 :=
      Eq.trans (congrArg sq h2) (Eq.trans hsq11 (by rw [add_comm (1 : F) 2]))
    rw [hsq2, hsq1, mul_one]; exact hadd_l 1 ((2 : F) + 1)
  exact ⟨hmul_cl, hunit_props, hpell2, hpell3⟩

end AxiomaticCircuits

namespace AxiomaticCircuits

/-- Constructive hyperbolic cosine and sine addition laws and double-angle identity over `CauchyReal`. -/
theorem realCosh_realSinh_addition_and_double_angle_identities (x y : CauchyReal) :
    (realCosh (realAdd x y) ≈ᵣ realAdd (realMul (realCosh x) (realCosh y)) (realMul (realSinh x) (realSinh y))) ∧
    (realSinh (realAdd x y) ≈ᵣ realAdd (realMul (realSinh x) (realCosh y)) (realMul (realCosh x) (realSinh y))) ∧
    (realCosh (realAdd x x) ≈ᵣ realAdd (realMul (realCosh x) (realCosh x)) (realMul (realSinh x) (realSinh x))) := by
  let h2 : FieldLeanRat := inv (ratNatCast 2)
  let hh : CauchyReal := realOfRat h2
  have h2_sum : h2 + h2 = (1 : FieldLeanRat) := by
    have hs := invSucc_add_invSucc_eq 0
    have h0 : invSucc 0 = 1 := by rw [invSucc_eq_inv, ratNatCast_one, _root_.AxiomaticCircuits.cdi_rat_inv_one]
    rw [h0, invSucc_eq_inv] at hs; exact hs
  have hc_alg : ∀ A B C D : FieldLeanRat,
      h2 * (A * C + B * D) = (h2 * (A + B)) * (h2 * (C + D)) + (h2 * (A + -B)) * (h2 * (C + -D)) := by
    intro A B C D
    have hp1 : (A + B) * (C + D) = (A * C + B * D) + (A * D + B * C) := by
      rw [add_mul, mul_add, mul_add, add_comm (B * C) (B * D)]; exact add_add_add_comm _ _ _ _
    have hp2 : (A + -B) * (C + -D) = (A * C + B * D) + -(A * D + B * C) := by
      rw [add_mul, mul_add, mul_add, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg,
          add_comm (-(B * C)) (B * D), neg_add]; exact add_add_add_comm _ _ _ _
    have hsum : (A + B) * (C + D) + (A + -B) * (C + -D) = (A * C + B * D) + (A * C + B * D) := by
      rw [hp1, hp2]
      calc ((A * C + B * D) + (A * D + B * C)) + ((A * C + B * D) + -(A * D + B * C))
          = ((A * C + B * D) + (A * C + B * D)) + ((A * D + B * C) + -(A * D + B * C)) := add_add_add_comm _ _ _ _
        _ = (A * C + B * D) + (A * C + B * D) := by rw [add_neg_cancel, add_zero]
    have hcore : h2 * ((A * C + B * D) + (A * C + B * D)) = A * C + B * D := by rw [mul_add, ← add_mul h2 h2, h2_sum, one_mul]
    have hm1 : (h2 * (A + B)) * (h2 * (C + D)) = (h2 * h2) * ((A + B) * (C + D)) := mul_mul_mul_comm _ _ _ _
    have hm2 : (h2 * (A + -B)) * (h2 * (C + -D)) = (h2 * h2) * ((A + -B) * (C + -D)) := mul_mul_mul_comm _ _ _ _
    rw [hm1, hm2, ← mul_add, hsum, mul_assoc h2 h2, hcore]
  have hs_alg : ∀ A B C D : FieldLeanRat,
      h2 * (A * C + -(B * D)) = (h2 * (A + -B)) * (h2 * (C + D)) + (h2 * (A + B)) * (h2 * (C + -D)) := by
    intro A B C D; have h := hc_alg A B C (-D)
    rw [mul_neg, neg_neg, add_comm ((h2 * (A + B)) * (h2 * (C + -D))) ((h2 * (A + -B)) * (h2 * (C + D)))] at h; exact h
  have hexp_neg_add : ∀ u v : CauchyReal,
      realExp (realNeg (realAdd u v)) ≈ᵣ realMul (realExp (realNeg u)) (realExp (realNeg v)) := by
    intro u v
    have hneg : realNeg (realAdd u v) ≈ᵣ realAdd (realNeg u) (realNeg v) := fun k => ⟨0, fun n _ => by
      change ratAbs (-(u.seq n + v.seq n) - (-(u.seq n) + -(v.seq n))) ≤ invSucc k
      rw [neg_add, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
    exact realEquiv_trans (realExp_congr hneg) (realExp_add (realNeg u) (realNeg v))
  have hcosh_add : ∀ u v : CauchyReal,
      realCosh (realAdd u v) ≈ᵣ realAdd (realMul (realCosh u) (realCosh v)) (realMul (realSinh u) (realSinh v)) := by
    intro u v
    refine realEquiv_trans (realMul_congr (realEquiv_refl hh) (realAdd_congr (realExp_add u v) (hexp_neg_add u v))) ?_
    intro k; refine ⟨0, fun n _ => ?_⟩
    let A := (realExp u).seq n; let B := (realExp (realNeg u)).seq n
    let C := (realExp v).seq n; let D := (realExp (realNeg v)).seq n
    change ratAbs (h2 * (A * C + B * D) -
      ((h2 * (A + B)) * (h2 * (C + D)) + (h2 * (A + -B)) * (h2 * (C + -D)))) ≤ invSucc k
    rw [← hc_alg A B C D, sub_self, ratAbs_zero]; exact invSucc_nonneg k
  have hsinh_add :
      realSinh (realAdd x y) ≈ᵣ realAdd (realMul (realSinh x) (realCosh y)) (realMul (realCosh x) (realSinh y)) := by
    refine realEquiv_trans (realMul_congr (realEquiv_refl hh) (realSub_congr (realExp_add x y) (hexp_neg_add x y))) ?_
    intro k; refine ⟨0, fun n _ => ?_⟩
    let A := (realExp x).seq n; let B := (realExp (realNeg x)).seq n
    let C := (realExp y).seq n; let D := (realExp (realNeg y)).seq n
    change ratAbs (h2 * (A * C + -(B * D)) -
      ((h2 * (A + -B)) * (h2 * (C + D)) + (h2 * (A + B)) * (h2 * (C + -D)))) ≤ invSucc k
    rw [← hs_alg A B C D, sub_self, ratAbs_zero]; exact invSucc_nonneg k
  exact ⟨hcosh_add x y, hsinh_add, hcosh_add x x⟩

/-- Constructive hyperbolic Pythagorean invariant and `realCosh` difference factorization over `CauchyReal`. -/
theorem realCosh_difference_factorization_and_pythagorean_invariant (x y : CauchyReal) :
    (realSub (realMul (realCosh x) (realCosh x)) (realMul (realSinh x) (realSinh x)) ≈ᵣ realOne) ∧
    (realSub (realCosh (realAdd x y)) (realCosh (realSub x y)) ≈ᵣ
      realMul (realAdd realOne realOne) (realMul (realSinh x) (realSinh y))) := by
  refine ⟨realCosh_sq_sub_sinh_sq x, ?_⟩
  let hh : CauchyReal := realOfRat (inv (ratNatCast 2))
  have hpos := (realCosh_realSinh_addition_and_double_angle_identities x y).1
  have hsub_add : realCosh (realSub x y) ≈ᵣ
      realAdd (realMul (realCosh x) (realCosh (realNeg y))) (realMul (realSinh x) (realSinh (realNeg y))) :=
    (realCosh_realSinh_addition_and_double_angle_identities x (realNeg y)).1
  have hnn : realNeg (realNeg y) ≈ᵣ y := fun k => ⟨0, fun n _ => by
    change ratAbs (-(-(y.seq n)) - y.seq n) ≤ invSucc k
    rw [neg_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hexp_nn : realExp (realNeg (realNeg y)) ≈ᵣ realExp y := realExp_congr hnn
  have hcosh_neg : realCosh (realNeg y) ≈ᵣ realCosh y :=
    realEquiv_trans (realMul_congr (realEquiv_refl hh) (realAdd_congr (realEquiv_refl _) hexp_nn))
      (fun k => ⟨0, fun n _ => by
        let h2 := inv (ratNatCast 2); let u := (realExp y).seq n; let v := (realExp (realNeg y)).seq n
        change ratAbs (h2 * (v + u) - h2 * (u + v)) ≤ invSucc k
        rw [add_comm v u, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  have hsinh_neg : realSinh (realNeg y) ≈ᵣ realNeg (realSinh y) :=
    realEquiv_trans (realMul_congr (realEquiv_refl hh) (realSub_congr (realEquiv_refl _) hexp_nn))
      (fun k => ⟨0, fun n _ => by
        let h2 := inv (ratNatCast 2); let u := (realExp y).seq n; let v := (realExp (realNeg y)).seq n
        change ratAbs (h2 * (v + -u) - -(h2 * (u + -v))) ≤ invSucc k
        have halg : -(h2 * (u + -v)) = h2 * (v + -u) := by rw [← mul_neg, neg_add, neg_neg, add_comm (-u) v]
        rw [halg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  have hneg : realCosh (realSub x y) ≈ᵣ
      realAdd (realMul (realCosh x) (realCosh y)) (realMul (realSinh x) (realNeg (realSinh y))) :=
    realEquiv_trans hsub_add
      (realAdd_congr (realMul_congr (realEquiv_refl _) hcosh_neg) (realMul_congr (realEquiv_refl _) hsinh_neg))
  refine realEquiv_trans (realSub_congr hpos hneg) ?_
  intro k; refine ⟨0, fun n _ => ?_⟩
  let P := (realCosh x).seq n * (realCosh y).seq n
  let sx := (realSinh x).seq n; let sy := (realSinh y).seq n
  change ratAbs (((P + sx * sy) + -(P + sx * -sy)) - ((1 : FieldLeanRat) + 1) * (sx * sy)) ≤ invSucc k
  have hdiff : (P + sx * sy) + -(P + sx * -sy) = ((1 : FieldLeanRat) + 1) * (sx * sy) := by
    rw [mul_neg, neg_add, neg_neg]
    calc (P + sx * sy) + (-P + sx * sy)
        = (P + -P) + (sx * sy + sx * sy) := add_add_add_comm _ _ _ _
      _ = sx * sy + sx * sy := by rw [add_neg_cancel, zero_add]
      _ = ((1 : FieldLeanRat) + 1) * (sx * sy) := by rw [add_mul, one_mul]
  rw [hdiff, sub_self, ratAbs_zero]; exact invSucc_nonneg k
end AxiomaticCircuits

namespace AxiomaticCircuits
/-- **Evenness of `realCosh`, Oddness of `realSinh`, and Hyperbolic Euler Decomposition**. -/
theorem realCosh_even_realSinh_odd_and_euler_decomposition (x : CauchyReal) :
    (realCosh (realNeg x) ≈ᵣ realCosh x) ∧
    (realSinh (realNeg x) ≈ᵣ realNeg (realSinh x)) ∧
    (realAdd (realCosh x) (realSinh x) ≈ᵣ realExp x) ∧
    (realSub (realCosh x) (realSinh x) ≈ᵣ realExp (realNeg x)) := by
  let c : FieldLeanRat := inv (ratNatCast 2); let h : CauchyReal := realOfRat c
  let ex : CauchyReal := realExp x; let emx : CauchyReal := realExp (realNeg x)
  have hc2 : c + c = (1 : FieldLeanRat) := by
    have h2_ne : (ratNatCast 2 : FieldLeanRat) ≠ 0 := by
      change ratNatCast (1 + 1) ≠ 0; exact ratNatCast_ne_zero 1
    calc c + c
        = (1 + 1) * c := by rw [add_mul, one_mul]
      _ = ratNatCast 2 * c := by rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_zero, zero_add]
      _ = 1 := mul_inv_cancel h2_ne
  have hneg_term : ∀ u v : FieldLeanRat, -(c * (u + -v)) = c * (-u + v) := fun u v => by
    calc -(c * (u + -v))
        = c * -(u + -v) := by rw [mul_neg]
      _ = c * (-u + v) := by rw [neg_add, neg_neg]
  have hneg_neg : realNeg (realNeg x) ≈ᵣ x := fun k => ⟨0, fun n _ => by
    change ratAbs (-(-(x.seq n)) - x.seq n) ≤ invSucc k
    rw [neg_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hexp_nn : realExp (realNeg (realNeg x)) ≈ᵣ ex := realExp_congr hneg_neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact realEquiv_trans
      (realMul_congr (realEquiv_refl h) (realAdd_congr (realEquiv_refl emx) hexp_nn))
      (fun k => ⟨0, fun n _ => by
        change ratAbs (c * (emx.seq n + ex.seq n) - c * (ex.seq n + emx.seq n)) ≤ invSucc k
        rw [add_comm (emx.seq n) (ex.seq n), sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  · exact realEquiv_trans
      (realMul_congr (realEquiv_refl h) (realSub_congr (realEquiv_refl emx) hexp_nn))
      (fun k => ⟨0, fun n _ => by
        let u := ex.seq n; let v := emx.seq n
        change ratAbs (c * (v + -u) - -(c * (u + -v))) ≤ invSucc k
        rw [hneg_term u v, add_comm (-u) v, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)
  · intro k; refine ⟨0, fun n _ => ?_⟩
    let u := ex.seq n; let v := emx.seq n
    change ratAbs ((c * (u + v) + c * (u + -v)) - u) ≤ invSucc k
    have halg : c * (u + v) + c * (u + -v) = u := by
      calc c * (u + v) + c * (u + -v)
          = c * ((u + v) + (u + -v)) := by rw [← mul_add]
        _ = c * (u + (v + (u + -v))) := by rw [add_assoc u v (u + -v)]
        _ = c * (u + ((u + -v) + v)) := by rw [add_comm v (u + -v)]
        _ = c * (u + (u + (-v + v))) := by rw [add_assoc u (-v) v]
        _ = c * (u + u) := by rw [neg_add_cancel, add_zero]
        _ = (c + c) * u := by rw [mul_add, ← add_mul]
        _ = u := by rw [hc2, one_mul]
    rw [halg, sub_self, ratAbs_zero]; exact invSucc_nonneg k
  · intro k; refine ⟨0, fun n _ => ?_⟩
    let u := ex.seq n; let v := emx.seq n
    change ratAbs ((c * (u + v) + -(c * (u + -v))) - v) ≤ invSucc k
    have halg : c * (u + v) + -(c * (u + -v)) = v := by
      calc c * (u + v) + -(c * (u + -v))
          = c * ((u + v) + (-u + v)) := by rw [hneg_term u v, ← mul_add]
        _ = c * (v + (u + (-u + v))) := by rw [add_comm u v, add_assoc v u (-u + v)]
        _ = c * (v + ((u + -u) + v)) := by rw [add_assoc u (-u) v]
        _ = c * (v + v) := by rw [add_neg_cancel, zero_add]
        _ = (c + c) * v := by rw [mul_add, ← add_mul]
        _ = v := by rw [hc2, one_mul]
    rw [halg, sub_self, ratAbs_zero]; exact invSucc_nonneg k

/-- Constructive natural-number scalar multiple `n • x` on `CauchyReal`. -/
def realNatMul (n : Nat) (x : CauchyReal) : CauchyReal :=
  match n with
  | 0 => realZero
  | m + 1 => realAdd (realNatMul m x) x

/-- Constructive natural-number power `z ^ n` on `CauchyReal`. -/
def realNatPow (z : CauchyReal) (n : Nat) : CauchyReal :=
  match n with
  | 0 => realOne
  | m + 1 => realMul (realNatPow z m) z

/-- **Constructive Hyperbolic De Moivre Power Identity** over `CauchyReal`. -/
theorem realHyperbolic_de_moivre_power_identity (n : Nat) (x : CauchyReal) :
    (realNatPow (realAdd (realCosh x) (realSinh x)) n ≈ᵣ
      realAdd (realCosh (realNatMul n x)) (realSinh (realNatMul n x))) ∧
    (realNatPow (realSub (realCosh x) (realSinh x)) n ≈ᵣ
      realSub (realCosh (realNatMul n x)) (realSinh (realNatMul n x))) := by
  have hpow_congr : ∀ {a b : CauchyReal}, a ≈ᵣ b → ∀ m : Nat, realNatPow a m ≈ᵣ realNatPow b m := by
    intro a b hab m; induction m with
    | zero => exact realEquiv_refl realOne
    | succ m ih => exact realMul_congr ih hab
  have hexp_natMul : ∀ (m : Nat) (y : CauchyReal), realNatPow (realExp y) m ≈ᵣ realExp (realNatMul m y) := by
    intro m y; induction m with
    | zero => exact realEquiv_symm realExp_zero
    | succ m ih =>
      exact realEquiv_trans (realMul_congr ih (realEquiv_refl (realExp y))) (realEquiv_symm (realExp_add (realNatMul m y) y))
  have hseq_neg : ∀ (m : Nat) (j : Nat), (realNatMul m (realNeg x)).seq j = -((realNatMul m x).seq j) := by
    intro m; induction m with
    | zero => intro j; change (0 : FieldLeanRat) = -(0 : FieldLeanRat); rw [neg_zero]
    | succ m ih =>
      intro j; change (realNatMul m (realNeg x)).seq j + -(x.seq j) = -((realNatMul m x).seq j + x.seq j)
      rw [ih j, neg_add]
  have hneg_natMul : realNatMul n (realNeg x) ≈ᵣ realNeg (realNatMul n x) := fun k => ⟨0, fun j _ => by
    change ratAbs ((realNatMul n (realNeg x)).seq j - -((realNatMul n x).seq j)) ≤ invSucc k
    rw [hseq_neg n j, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have heuler_x := realCosh_even_realSinh_odd_and_euler_decomposition x
  have heuler_nx := realCosh_even_realSinh_odd_and_euler_decomposition (realNatMul n x)
  exact ⟨realEquiv_trans (hpow_congr heuler_x.2.2.1 n)
      (realEquiv_trans (hexp_natMul n x) (realEquiv_symm heuler_nx.2.2.1)),
    realEquiv_trans (hpow_congr heuler_x.2.2.2 n) (realEquiv_trans (hexp_natMul n (realNeg x))
      (realEquiv_trans (realExp_congr hneg_natMul) (realEquiv_symm heuler_nx.2.2.2)))⟩
end AxiomaticCircuits

namespace AxiomaticCircuits

/-- Constructive integer-multiple angle `n · θ` on `CauchyReal`. -/
def multAngle : Nat → CauchyReal → CauchyReal
  | 0, _ => realZero
  | n + 1, θ => realAdd (multAngle n θ) θ

/-- Constructive finite trigonometric partial sum `∑_{k=0}^{N-1} f k` on `CauchyReal`. -/
def realTrigFinSum (f : Nat → CauchyReal) : Nat → CauchyReal
  | 0 => realZero
  | N + 1 => realAdd (realTrigFinSum f N) (f N)

/-- Constructive product-to-sum identities for `realCos` and `realSin` together with the
    Chebyshev three-term multiple-angle recurrence over `CauchyReal`. -/
theorem realCos_realSin_product_to_sum_and_chebyshev_recurrence (α β θ : CauchyReal) (n : Nat) :
    (realAdd (realCos (realAdd α β)) (realCos (realSub α β)) ≈ᵣ
      realMul (realAdd realOne realOne) (realMul (realCos α) (realCos β))) ∧
    (realSub (realSin (realAdd α β)) (realSin (realSub α β)) ≈ᵣ
      realMul (realAdd realOne realOne) (realMul (realCos α) (realSin β))) ∧
    (realCos (multAngle (n + 2) θ) ≈ᵣ realSub (realMul (realAdd realOne realOne)
      (realMul (realCos θ) (realCos (multAngle (n + 1) θ)))) (realCos (multAngle n θ))) := by
  have h_two_mul : ∀ w : FieldLeanRat, ((1 : FieldLeanRat) + 1) * w = w + w := fun w => by
    have hw1 : w * 1 = w := by rw [mul_one]
    rw [mul_comm ((1 : FieldLeanRat) + 1) w, mul_add, hw1]
  have h_cos_rat : ∀ u v : FieldLeanRat, (u - v) + (u - -v) = ((1 : FieldLeanRat) + 1) * u := fun u v => by
    have hsub2 : u - -v = u + v := by rw [sub_eq_add_neg u (-v), neg_neg]
    rw [sub_eq_add_neg u v, hsub2, add_add_add_comm, neg_add_cancel, add_zero, h_two_mul u]
  have h_sin_rat : ∀ u v : FieldLeanRat, (u + v) - (u + -v) = ((1 : FieldLeanRat) + 1) * v := fun u v => by
    have hneg : -(u + -v) = -u + v := by rw [neg_add, neg_neg]
    rw [sub_eq_add_neg (u + v) (u + -v), hneg, add_add_add_comm, add_neg_cancel, zero_add, h_two_mul v]
  have h_sub_eq : ∀ x y : CauchyReal, realSub x y ≈ᵣ realAdd x (realNeg y) := fun x y k => ⟨0, fun m _ => by
    change ratAbs ((x.seq m - y.seq m) - (x.seq m + -y.seq m)) ≤ invSucc k
    rw [sub_eq_add_neg (x.seq m) (y.seq m), sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h_add_sub_cancel : ∀ x y : CauchyReal, realSub (realAdd x y) y ≈ᵣ x := fun x y k => ⟨0, fun m _ => by
    have hrat : ∀ u v : FieldLeanRat, (u + v) - v = u :=
      fun u v => by rw [sub_eq_add_neg (u + v) v, add_assoc u v (-v), add_neg_cancel, add_zero]
    change ratAbs (((x.seq m + y.seq m) - y.seq m) - x.seq m) ≤ invSucc k
    rw [hrat (x.seq m) (y.seq m), sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h_cos_pts : ∀ x y : CauchyReal,
      realAdd (realCos (realAdd x y)) (realCos (realSub x y)) ≈ᵣ
        realMul (realAdd realOne realOne) (realMul (realCos x) (realCos y)) := by
    intro x y
    let cc := realMul (realCos x) (realCos y)
    let ss := realMul (realSin x) (realSin y)
    have h_csub : realCos (realSub x y) ≈ᵣ realSub cc (realNeg ss) :=
      realEquiv_trans (realCos_congr (h_sub_eq x y)) (realEquiv_trans (realCos_add x (realNeg y))
        (realSub_congr (realMul_congr (realEquiv_refl (realCos x)) (realCos_neg y))
          (realEquiv_trans (realMul_congr (realEquiv_refl (realSin x)) (realSin_neg y))
            (realMul_neg_right (realSin x) (realSin y)))))
    have h_ring : realAdd (realSub cc ss) (realSub cc (realNeg ss)) ≈ᵣ realMul (realAdd realOne realOne) cc :=
      fun k => ⟨0, fun m _ => by
        change ratAbs (((cc.seq m - ss.seq m) + (cc.seq m - -ss.seq m)) -
          (((1 : FieldLeanRat) + 1) * cc.seq m)) ≤ invSucc k
        rw [h_cos_rat (cc.seq m) (ss.seq m), sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
    exact realEquiv_trans (realAdd_congr (realCos_add x y) h_csub) h_ring
  refine ⟨h_cos_pts α β, ?_, ?_⟩
  · let sc := realMul (realSin α) (realCos β)
    let cs := realMul (realCos α) (realSin β)
    have h_ssub : realSin (realSub α β) ≈ᵣ realAdd sc (realNeg cs) :=
      realEquiv_trans (realSin_congr (h_sub_eq α β)) (realEquiv_trans (realSin_add α (realNeg β))
        (realAdd_congr (realMul_congr (realEquiv_refl (realSin α)) (realCos_neg β))
          (realEquiv_trans (realMul_congr (realEquiv_refl (realCos α)) (realSin_neg β))
            (realMul_neg_right (realCos α) (realSin β)))))
    have h_ring : realSub (realAdd sc cs) (realAdd sc (realNeg cs)) ≈ᵣ realMul (realAdd realOne realOne) cs :=
      fun k => ⟨0, fun m _ => by
        change ratAbs (((sc.seq m + cs.seq m) - (sc.seq m + -cs.seq m)) -
          (((1 : FieldLeanRat) + 1) * cs.seq m)) ≤ invSucc k
        rw [h_sin_rat (sc.seq m) (cs.seq m), sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
    exact realEquiv_trans (realSub_congr (realSin_add α β) h_ssub) h_ring
  · let c2 := realCos (multAngle (n + 2) θ)
    let c1 := realCos (multAngle (n + 1) θ)
    let c0 := realCos (multAngle n θ)
    let b := realCos (realSub (multAngle (n + 1) θ) θ)
    let two := realAdd realOne realOne
    have h_step2 : realSub (realAdd c2 b) b ≈ᵣ realSub (realMul two (realMul c1 (realCos θ))) c0 :=
      realSub_congr (h_cos_pts (multAngle (n + 1) θ) θ) (realCos_congr (h_add_sub_cancel (multAngle n θ) θ))
    have h_step3 : realSub (realMul two (realMul c1 (realCos θ))) c0 ≈ᵣ realSub (realMul two (realMul (realCos θ) c1)) c0 :=
      realSub_congr (realMul_congr (realEquiv_refl two) (realMul_comm c1 (realCos θ))) (realEquiv_refl c0)
    exact realEquiv_trans (realEquiv_symm (h_add_sub_cancel c2 b)) (realEquiv_trans h_step2 h_step3)

/-- Constructive Dirichlet trigonometric telescoping sum over `CauchyReal`:
    `∑_{k=0}^{N-1} 2 · sin δ · cos ((2k + 1) · δ) ≈ᵣ sin (2N · δ)`. -/
theorem realDirichlet_trigonometric_telescoping_sum (δ : CauchyReal) (N : Nat) :
    realTrigFinSum (fun k => realMul (realAdd realOne realOne)
      (realMul (realSin δ) (realCos (multAngle (2 * k + 1) δ)))) N ≈ᵣ
    realSin (multAngle (2 * N) δ) := by
  have h_add_sub_rat : ∀ u v : FieldLeanRat, (u + v) - v = u :=
    fun u v => by rw [sub_eq_add_neg (u + v) v, add_assoc u v (-v), add_neg_cancel, add_zero]
  have h_tele_rat : ∀ u v : FieldLeanRat, u + (v - u) = v :=
    fun u v => by rw [add_comm u (v - u), sub_add_cancel]
  induction N with
  | zero => exact realEquiv_symm realSin_zero
  | succ k ih =>
    let two := realAdd realOne realOne
    let α := multAngle (2 * k + 1) δ
    let s0 := realSin (multAngle (2 * k) δ)
    let s1 := realSin (multAngle (2 * (k + 1)) δ)
    have h_pts := (realCos_realSin_product_to_sum_and_chebyshev_recurrence α δ realZero 0).2.1
    have h_sub_2k : realSub α δ ≈ᵣ multAngle (2 * k) δ := fun q => ⟨0, fun m _ => by
      change ratAbs ((((multAngle (2 * k) δ).seq m + δ.seq m) - δ.seq m) -
        (multAngle (2 * k) δ).seq m) ≤ invSucc q
      rw [h_add_sub_rat ((multAngle (2 * k) δ).seq m) (δ.seq m), sub_self, ratAbs_zero]; exact invSucc_nonneg q⟩
    have h_term : realMul two (realMul (realSin δ) (realCos α)) ≈ᵣ realSub s1 s0 :=
      realEquiv_trans (realMul_congr (realEquiv_refl two) (realMul_comm (realSin δ) (realCos α)))
        (realEquiv_trans (realEquiv_symm h_pts) (realSub_congr (realEquiv_refl s1) (realSin_congr h_sub_2k)))
    have h_tele : realAdd s0 (realSub s1 s0) ≈ᵣ s1 := fun q => ⟨0, fun m _ => by
      change ratAbs ((s0.seq m + (s1.seq m - s0.seq m)) - s1.seq m) ≤ invSucc q
      rw [h_tele_rat (s0.seq m) (s1.seq m), sub_self, ratAbs_zero]; exact invSucc_nonneg q⟩
    exact realEquiv_trans (realAdd_congr ih h_term) h_tele

end AxiomaticCircuits

namespace AxiomaticCircuits
/-- Constructive Bishop–Bridges integration by parts on `[a, b]` (`a ≤ᵣ b`, `RealPos (b - a)`). -/
theorem ftc_constructive_integration_by_parts
    {f f' g g' : CauchyReal → CauchyReal} {a b : CauchyReal} {ωf ωg ωfg' ωf'g : Nat → Nat}
    (hab : a ≤ᵣ b) (hab_pos : RealPos (realSub b a))
    (hf : HasUniformDeriv f f' a b ωf) (hg : HasUniformDeriv g g' a b ωg)
    (hfg'_uc : UniformlyContinuousOn (fun x => realMul (f x) (g' x)) a b ωfg')
    (hf'g_uc : UniformlyContinuousOn (fun x => realMul (f' x) (g x)) a b ωf'g) :
    realAdd (constructiveIntegral (fun x => realMul (f x) (g' x)) a b hab hfg'_uc)
            (constructiveIntegral (fun x => realMul (f' x) (g x)) a b hab hf'g_uc) ≈ᵣ
    realSub (realMul (f b) (g b)) (realMul (f a) (g a)) := by
  have realOfRat_invSucc_le : ∀ {n m : Nat}, n ≤ m → realOfRat (invSucc m) ≤ᵣ realOfRat (invSucc n) :=
    fun h => (realOfRat_le_iff _ _).mpr (invSucc_le_invSucc h)
  have realOfRat_invSucc_half_add : ∀ k : Nat,
      realAdd (realOfRat (invSucc (2 * k + 1))) (realOfRat (invSucc (2 * k + 1))) ≈ᵣ realOfRat (invSucc k) :=
    fun k => _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => invSucc_add_invSucc_eq k)
  have hS_uc : UniformlyContinuousOn (fun x => realAdd (realMul (f' x) (g x)) (realMul (f x) (g' x)))
      a b (fun k => natMax (ωf'g (2 * k + 1)) (ωfg' (2 * k + 1))) := by
    intro k x y hax hxb hay hyb hxy
    have h1 := hf'g_uc (2 * k + 1) x y hax hxb hay hyb (realLe_trans hxy (realOfRat_invSucc_le (le_natMax_left _ _)))
    have h2 := hfg'_uc (2 * k + 1) x y hax hxb hay hyb (realLe_trans hxy (realOfRat_invSucc_le (le_natMax_right _ _)))
    have hre : realSub (realAdd (realMul (f' y) (g y)) (realMul (f y) (g' y))) (realAdd (realMul (f' x) (g x)) (realMul (f x) (g' x))) ≈ᵣ
               realAdd (realSub (realMul (f' y) (g y)) (realMul (f' x) (g x))) (realSub (realMul (f y) (g' y)) (realMul (f x) (g' x))) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let qy := (realMul (f' y) (g y)).seq n; let py := (realMul (f y) (g' y)).seq n
        let qx := (realMul (f' x) (g x)).seq n; let px := (realMul (f x) (g' x)).seq n
        change (qy + py) - (qx + px) = (qy - qx) + (py - px)
        rw [sub_eq_add_neg (qy + py) (qx + px), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev qx px,
            add_add_add_comm qy py (-qx) (-px), ← sub_eq_add_neg qy qx, ← sub_eq_add_neg py px]
    exact realLe_congr (realEquiv_symm (realAbs_congr hre)) (realOfRat_invSucc_half_add k)
      (realLe_trans (realAbs_add_le _ _) (realAdd_le_add h1 h2))
  have hSP_uc : UniformlyContinuousOn
      (fun x => realSub (realAdd (realMul (f' x) (g x)) (realMul (f x) (g' x))) (realMul (f x) (g' x))) a b ωf'g := by
    intro k x y hax hxb hay hyb hxy
    have hre : realSub (realSub (realAdd (realMul (f' y) (g y)) (realMul (f y) (g' y))) (realMul (f y) (g' y)))
                       (realSub (realAdd (realMul (f' x) (g x)) (realMul (f x) (g' x))) (realMul (f x) (g' x))) ≈ᵣ
               realSub (realMul (f' y) (g y)) (realMul (f' x) (g x)) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let qy := (realMul (f' y) (g y)).seq n; let py := (realMul (f y) (g' y)).seq n
        let qx := (realMul (f' x) (g x)).seq n; let px := (realMul (f x) (g' x)).seq n
        change ((qy + py) - py) - ((qx + px) - px) = qy - qx
        rw [sub_eq_add_neg (qy + py) py, add_assoc qy py (-py), add_neg_cancel, add_zero,
            sub_eq_add_neg (qx + px) px, add_assoc qx px (-px), add_neg_cancel, add_zero]
    exact realLe_congr (realEquiv_symm (realAbs_congr hre)) (realEquiv_refl _) (hf'g_uc k x y hax hxb hay hyb hxy)
  have hQ_eq := realEquiv_trans
    (constructiveIntegral_congr hab hf'g_uc hSP_uc fun x _ _ =>
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let qx := (realMul (f' x) (g x)).seq n; let px := (realMul (f x) (g' x)).seq n
        change qx = (qx + px) - px
        rw [sub_eq_add_neg (qx + px) px, add_assoc qx px (-px), add_neg_cancel, add_zero])
    (constructiveIntegral_sub hab hS_uc hfg'_uc hSP_uc)
  have hsum_eq := realEquiv_trans (realAdd_congr (realEquiv_refl _) hQ_eq)
    (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      let ip := (constructiveIntegral (fun x => realMul (f x) (g' x)) a b hab hfg'_uc).seq n
      let is := (constructiveIntegral (fun x => realAdd (realMul (f' x) (g x)) (realMul (f x) (g' x))) a b hab hS_uc).seq n
      change ip + (is - ip) = is
      rw [add_comm ip (is - ip), sub_add_cancel])
  exact realEquiv_trans hsum_eq (ftc_constructive hab (hasUniformDeriv_mul_auto hab_pos hf hg) hS_uc)

/-- Constructive Green–Lagrange Wronskian boundary integral identity on `[a, b]`. -/
theorem ftc_constructive_wronskian_boundary_integral_identity
    {f f' f'' g g' g'' : CauchyReal → CauchyReal} {a b : CauchyReal} {ωf ωf' ωg ωg' ωw : Nat → Nat}
    (hab : a ≤ᵣ b) (hab_pos : RealPos (realSub b a))
    (hf : HasUniformDeriv f f' a b ωf) (hf' : HasUniformDeriv f' f'' a b ωf')
    (hg : HasUniformDeriv g g' a b ωg) (hg' : HasUniformDeriv g' g'' a b ωg')
    (hw_uc : UniformlyContinuousOn (fun x => realSub (realMul (f x) (g'' x)) (realMul (f'' x) (g x))) a b ωw) :
    constructiveIntegral (fun x => realSub (realMul (f x) (g'' x)) (realMul (f'' x) (g x))) a b hab hw_uc ≈ᵣ
    realSub (realSub (realMul (f b) (g' b)) (realMul (f' b) (g b)))
            (realSub (realMul (f a) (g' a)) (realMul (f' a) (g a))) := by
  have realOfRat_invSucc_le : ∀ {n m : Nat}, n ≤ m → realOfRat (invSucc m) ≤ᵣ realOfRat (invSucc n) :=
    fun h => (realOfRat_le_iff _ _).mpr (invSucc_le_invSucc h)
  have realOfRat_invSucc_half_add : ∀ k : Nat,
      realAdd (realOfRat (invSucc (2 * k + 1))) (realOfRat (invSucc (2 * k + 1))) ≈ᵣ realOfRat (invSucc k) :=
    fun k => _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq (fun _ => invSucc_add_invSucc_eq k)
  have hsub_deriv : ∀ {U₁ U₁' U₂ U₂' : CauchyReal → CauchyReal} {ω₁ ω₂ : Nat → Nat},
      HasUniformDeriv U₁ U₁' a b ω₁ → HasUniformDeriv U₂ U₂' a b ω₂ →
      HasUniformDeriv (fun x => realSub (U₁ x) (U₂ x)) (fun x => realSub (U₁' x) (U₂' x)) a b
        (fun k => natMax (ω₁ (2 * k + 1)) (ω₂ (2 * k + 1))) := by
    intro U₁ U₁' U₂ U₂' ω₁ ω₂ h1 h2 k x y hax hxb hay hyb hxy
    have hd1 := h1 (2 * k + 1) x y hax hxb hay hyb (realLe_trans hxy (realOfRat_invSucc_le (le_natMax_left _ _)))
    have hd2 := h2 (2 * k + 1) x y hax hxb hay hyb (realLe_trans hxy (realOfRat_invSucc_le (le_natMax_right _ _)))
    have hrem : realSub (realSub (realSub (U₁ y) (U₂ y)) (realSub (U₁ x) (U₂ x))) (realMul (realSub (U₁' x) (U₂' x)) (realSub y x)) ≈ᵣ
                realSub (realSub (realSub (U₁ y) (U₁ x)) (realMul (U₁' x) (realSub y x))) (realSub (realSub (U₂ y) (U₂ x)) (realMul (U₂' x) (realSub y x))) :=
      _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let A := (U₁ y).seq n; let B := (U₂ y).seq n; let C := (U₁ x).seq n; let D := (U₂ x).seq n
        let du1 := (U₁' x).seq n; let du2 := (U₂' x).seq n; let dx := y.seq n - x.seq n
        change ((A - B) - (C - D)) - (du1 - du2) * dx = ((A - C) - du1 * dx) - ((B - D) - du2 * dx)
        have h12 : (A - B) - (C - D) = (A - C) + -(B - D) := by
          rw [sub_eq_add_neg (A - B) (C - D), sub_eq_add_neg A B, sub_eq_add_neg C D,
              _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev C (-D), add_add_add_comm A (-B) (-C) (- -D),
              ← _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev B (-D), ← sub_eq_add_neg A C, ← sub_eq_add_neg B D]
        have hmul : (du1 - du2) * dx = du1 * dx - du2 * dx := by
          rw [sub_eq_add_neg du1 du2, add_mul, neg_mul, ← sub_eq_add_neg]
        rw [hmul, h12, sub_eq_add_neg ((A - C) + -(B - D)) (du1 * dx - du2 * dx), sub_eq_add_neg (du1 * dx) (du2 * dx),
            _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev (du1 * dx) (-(du2 * dx)),
            add_add_add_comm (A - C) (-(B - D)) (-(du1 * dx)) (- -(du2 * dx)),
            ← _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev (B - D) (-(du2 * dx)),
            ← sub_eq_add_neg (A - C) (du1 * dx), ← sub_eq_add_neg (B - D) (du2 * dx),
            ← sub_eq_add_neg ((A - C) - du1 * dx) ((B - D) - du2 * dx)]
    have htri := realLe_congr (realEquiv_refl _) (realAdd_congr (realEquiv_refl _) (realAbs_neg _))
      (realAbs_add_le (realSub (realSub (U₁ y) (U₁ x)) (realMul (U₁' x) (realSub y x)))
                      (realNeg (realSub (realSub (U₂ y) (U₂ x)) (realMul (U₂' x) (realSub y x)))))
    have hhalf := realEquiv_trans
      (realEquiv_symm (realRight_distrib (realOfRat (invSucc (2 * k + 1)))
        (realOfRat (invSucc (2 * k + 1))) (realAbs (realSub y x))))
      (realMul_congr (realOfRat_invSucc_half_add k) (realEquiv_refl (realAbs (realSub y x))))
    exact realLe_congr (realEquiv_symm (realAbs_congr hrem)) hhalf (realLe_trans htri (realAdd_le_add hd1 hd2))
  have hraw := hsub_deriv (hasUniformDeriv_mul_auto hab_pos hf hg') (hasUniformDeriv_mul_auto hab_pos hf' hg)
  have hderiv_eq : ∀ x, a ≤ᵣ x → x ≤ᵣ b →
      realSub (realAdd (realMul (f' x) (g' x)) (realMul (f x) (g'' x))) (realAdd (realMul (f'' x) (g x)) (realMul (f' x) (g' x))) ≈ᵣ
      realSub (realMul (f x) (g'' x)) (realMul (f'' x) (g x)) := fun x _ _ =>
    _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      let p := (f' x).seq n * (g' x).seq n; let q := (f x).seq n * (g'' x).seq n; let r := (f'' x).seq n * (g x).seq n
      change (p + q) - (r + p) = q - r
      rw [add_comm r p, sub_eq_add_neg (p + q) (p + r), _root_.AxiomaticCircuits.shared_966_ct_neg_add_rev p r,
          add_add_add_comm p q (-p) (-r), add_neg_cancel, zero_add, ← sub_eq_add_neg q r]
  exact ftc_constructive hab (hasUniformDeriv_congr
    (fun x _ _ => realEquiv_refl (realSub (realMul (f x) (g' x)) (realMul (f' x) (g x)))) hderiv_eq hraw) hw_uc
end AxiomaticCircuits

namespace AxiomaticCircuits
/-- Constructive exactness of the trapezoidal and midpoint rules on affine `L(x) = m x + c`. -/
theorem ftc_constructive_affine_function_trapezoid_and_midpoint_exact (m c a b : CauchyReal) (hab : a ≤ᵣ b) :
    let L : CauchyReal → CauchyReal := fun x => realAdd (realMul m x) c
    let half : CauchyReal := realOfRat (inv (ratNatCast 2))
    ∃ (ω : Nat → Nat) (huc : UniformlyContinuousOn L a b ω),
      (constructiveIntegral L a b hab huc ≈ᵣ realMul (realMul (realSub b a) (realAdd (L a) (L b))) half) ∧
      (constructiveIntegral L a b hab huc ≈ᵣ realMul (realSub b a) (L (realMul (realAdd a b) half))) := by
  intro L half
  have huc_mx := hasUniformDeriv_uniformlyContinuousOn_of_bound (hasUniformDeriv_scale m (hasUniformDeriv_id a b)) (fun _ _ _ => realAbs_le_realBound _)
  have huc_c := const_uniformlyContinuousOn c a b; have huc_L := uniformlyContinuousOn_add huc_mx huc_c
  have hmx_dbl : ∀ x, a ≤ᵣ x → x ≤ᵣ b → realMul m x ≈ᵣ realMul (realMul m half) (realAdd x x) :=
    fun x _ _ => _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      have h2x : ratNatCast 2 * x.seq n = x.seq n + x.seq n := by rw [show (2 : Nat) = 1 + 1 by rfl, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one, add_mul, one_mul]
      change m.seq n * x.seq n = (m.seq n * inv (ratNatCast 2)) * (x.seq n + x.seq n)
      rw [← h2x, mul_assoc (m.seq n), ← mul_assoc (inv (ratNatCast 2)), inv_mul_cancel (ratNatCast_ne_zero 1), one_mul]
  have huc_s2x := uniformlyContinuousOn_congr hmx_dbl huc_mx
  let uc1 := const_uniformlyContinuousOn (realMul c realOne) a b; let ucs := const_uniformlyContinuousOn (realSub (realMul c realOne) realZero) a b
  have hI_c := realEquiv_trans (constructiveIntegral_congr hab huc_c ucs (fun _ _ _ => realEquiv_symm (realEquiv_trans (realSub_zero _) (realMul_one c))))
    (realEquiv_trans (constructiveIntegral_sub hab uc1 (const_uniformlyContinuousOn realZero a b) ucs)
      (realSub_congr (realEquiv_trans (constructiveIntegral_scale c hab (const_uniformlyContinuousOn realOne a b) uc1)
        (realMul_congr (realEquiv_refl c) (ftc_constructive_id hab))) (ftc_constructive_const c hab)))
  have hI_mid : constructiveIntegral L a b hab huc_L ≈ᵣ realMul (realSub b a) (L (realMul (realAdd a b) half)) :=
    realEquiv_trans (realEquiv_trans (constructiveIntegral_add hab huc_mx huc_c huc_L) (realAdd_congr
      (realEquiv_trans (constructiveIntegral_congr hab huc_mx huc_s2x hmx_dbl) (realEquiv_trans
        (constructiveIntegral_scale (realMul m half) hab (double_uniformlyContinuousOn a b) huc_s2x)
        (realMul_congr (realEquiv_refl _) (ftc_constructive_sq hab)))) hI_c))
      (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
        let mn := m.seq n; let cn := c.seq n; let an := a.seq n; let bn := b.seq n; let h2 := inv (ratNatCast 2)
        have hds : (bn - an) * (an + bn) = bn * bn - an * an := by rw [add_comm an bn, mul_add (bn - an) bn an, sub_mul, sub_mul, mul_comm an bn, _root_.AxiomaticCircuits.shared_503_ct_telescope]
        change (mn * h2) * (bn * bn - an * an) + (cn * (bn - an) - (cn - cn)) = (bn - an) * (mn * ((an + bn) * h2) + cn)
        rw [sub_self cn, sub_zero, mul_add (bn - an) (mn * ((an + bn) * h2)) cn, mul_comm (bn - an) cn, mul_comm (an + bn) h2,
            ← mul_assoc mn h2 (an + bn), ← mul_assoc (bn - an) (mn * h2) (an + bn), mul_comm (bn - an) (mn * h2), mul_assoc (mn * h2) (bn - an) (an + bn), hds])
  have hI_trap : constructiveIntegral L a b hab huc_L ≈ᵣ realMul (realMul (realSub b a) (realAdd (L a) (L b))) half :=
    realEquiv_trans hI_mid (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      let mn := m.seq n; let cn := c.seq n; let an := a.seq n; let bn := b.seq n
      have h2c : cn * ratNatCast 2 = cn + cn := by rw [show (2 : Nat) = 1 + 1 by rfl, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one, mul_add, mul_one]
      change (bn - an) * (mn * ((an + bn) * inv (ratNatCast 2)) + cn) = ((bn - an) * ((mn * an + cn) + (mn * bn + cn))) * inv (ratNatCast 2)
      rw [mul_assoc (bn - an) ((mn * an + cn) + (mn * bn + cn)) (inv (ratNatCast 2)), add_add_add_comm (mn * an) cn (mn * bn) cn, ← mul_add mn an bn,
          add_mul (mn * (an + bn)) (cn + cn) (inv (ratNatCast 2)), mul_assoc mn (an + bn) (inv (ratNatCast 2)), ← h2c,
          mul_assoc cn (ratNatCast 2) (inv (ratNatCast 2)), mul_inv_cancel (ratNatCast_ne_zero 1), mul_one])
  exact ⟨_, huc_L, hI_trap, hI_mid⟩

/-- Constructive exactness of Simpson's 1/3 quadrature rule on `P(x) = α x² + β x + γ`. -/
theorem ftc_constructive_quadratic_parabola_simpson_rule_exact (α β γ a b : CauchyReal) (hab : a ≤ᵣ b) :
    let P : CauchyReal → CauchyReal := fun x => realAdd (realAdd (realMul α (realMul x x)) (realMul β x)) γ
    let half : CauchyReal := realOfRat (inv (ratNatCast 2))
    let sixth : CauchyReal := realOfRat (inv (ratNatCast 6))
    ∃ (ω : Nat → Nat) (huc : UniformlyContinuousOn P a b ω),
      constructiveIntegral P a b hab huc ≈ᵣ realMul (realMul (realSub b a) sixth)
        (realAdd (realAdd (P a) (realMul (realOfNat 4) (P (realMul (realAdd a b) half)))) (P b)) := by
  intro P half sixth; let L := fun x => realAdd (realMul β x) γ; let third := realOfRat (inv (ratNatCast 3))
  obtain ⟨_, huc_L, htrap_L, hmid_L⟩ := ftc_constructive_affine_function_trapezoid_and_midpoint_exact β γ a b hab
  obtain ⟨ω_sq, huc_sq⟩ : ∃ ω, UniformlyContinuousOn (fun x => realMul x x) a b ω :=
    ⟨_, hasUniformDeriv_uniformlyContinuousOn_of_bound (hasUniformDeriv_sq a b) (fun _ hax hxb => uniformlyContinuousOn_bounded (double_uniformlyContinuousOn a b) hax hxb)⟩
  have huc_α2x := hasUniformDeriv_uniformlyContinuousOn_of_bound
    (hasUniformDeriv_scale α (hasUniformDeriv_add (hasUniformDeriv_id a b) (hasUniformDeriv_id a b))) (fun _ _ _ => realAbs_le_realBound _)
  have huc_αx2 := hasUniformDeriv_uniformlyContinuousOn_of_bound (hasUniformDeriv_scale α (hasUniformDeriv_sq a b)) (fun _ hax hxb => uniformlyContinuousOn_bounded huc_α2x hax hxb)
  have huc_QL := uniformlyContinuousOn_add huc_αx2 huc_L; have huc_P := uniformlyContinuousOn_congr (fun x _ _ => realEquiv_symm (realAdd_assoc (realMul α (realMul x x)) (realMul β x) γ)) huc_QL
  have hd_x3 := hasUniformDeriv_mul (ucBound_pos (fun x => realMul x x) a b ω_sq) (ucBound_pos (fun x => x) a b (fun k => k))
    (hasUniformDeriv_sq a b) (hasUniformDeriv_id a b) (id_uniformlyContinuousOn a b) (fun _ hax hxb => uniformlyContinuousOn_bounded huc_sq hax hxb)
    (fun _ hax hxb => uniformlyContinuousOn_bounded (id_uniformlyContinuousOn a b) hax hxb) (fun _ hax hxb => uniformlyContinuousOn_bounded (double_uniformlyContinuousOn a b) hax hxb)
  have hd_αx2 : HasUniformDeriv (fun x => realMul (realMul α third) (realMul (realMul x x) x)) (fun x => realMul α (realMul x x)) a b _ :=
    hasUniformDeriv_congr (fun _ _ _ => realEquiv_refl _) (fun x _ _ => _root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
      have h3x : ratNatCast 3 * (x.seq n * x.seq n) = (x.seq n + x.seq n) * x.seq n + (x.seq n * x.seq n) * 1 := by
        rw [show (3 : Nat) = (1 + 1) + 1 by rfl, ratNatCast_add, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one, add_mul, add_mul, one_mul, ← add_mul (x.seq n) (x.seq n) (x.seq n), mul_one (x.seq n * x.seq n)]
      change (α.seq n * inv (ratNatCast 3)) * ((x.seq n + x.seq n) * x.seq n + (x.seq n * x.seq n) * 1) = α.seq n * (x.seq n * x.seq n)
      rw [← h3x, mul_assoc (α.seq n), ← mul_assoc (inv (ratNatCast 3)), inv_mul_cancel (ratNatCast_ne_zero 2), one_mul]) (hasUniformDeriv_scale (realMul α third) hd_x3)
  have hIP := realEquiv_trans (constructiveIntegral_congr hab huc_P huc_QL (fun _ _ _ => realAdd_assoc _ _ _))
    (realEquiv_trans (constructiveIntegral_add hab huc_αx2 huc_L huc_QL) (realAdd_congr (ftc_constructive hab hd_αx2 huc_αx2)
      (realEquiv_trans (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
          let u := (constructiveIntegral L a b hab huc_L).seq n; change u = inv (ratNatCast 6) * (u * ratNatCast 2 + u * ratNatCast 4)
          rw [← mul_add u (ratNatCast 2) (ratNatCast 4), ← ratNatCast_add 2 4, mul_comm u (ratNatCast 6), ← mul_assoc (inv (ratNatCast 6)), inv_mul_cancel (ratNatCast_ne_zero 5), one_mul])
        (realMul_congr (realEquiv_refl sixth) (realAdd_congr (realMul_congr htrap_L (realEquiv_refl (realOfNat 2))) (realMul_congr hmid_L (realEquiv_refl (realOfNat 4))))))))
  refine ⟨_, huc_P, realEquiv_trans hIP (_root_.AxiomaticCircuits.shared_575_cc_realEquiv_of_seq_eq fun n => by
    let αn := α.seq n; let an := a.seq n; let bn := b.seq n; let h2 := inv (ratNatCast 2); let h3 := inv (ratNatCast 3); let h6 := inv (ratNatCast 6)
    let La := (L a).seq n; let Lm := (L (realMul (realAdd a b) half)).seq n; let Lb := (L b).seq n; let Qa := αn * (an * an); let Qm := αn * (((an + bn) * h2) * ((an + bn) * h2)); let Qb := αn * (bn * bn)
    let IQn := (αn * h3) * ((bn * bn) * bn) - (αn * h3) * ((an * an) * an); let ULn := (((bn - an) * (La + Lb)) * h2) * ratNatCast 2 + ((bn - an) * Lm) * ratNatCast 4
    let Sn := (((Qa + β.seq n * an) + γ.seq n) + ratNatCast 4 * ((Qm + β.seq n * ((an + bn) * h2)) + γ.seq n)) + ((Qb + β.seq n * bn) + γ.seq n)
    have h2m : ratNatCast 2 * ((an + bn) * h2) = an + bn := by rw [mul_comm (an + bn) h2, ← mul_assoc (ratNatCast 2) h2, mul_inv_cancel (ratNatCast_ne_zero 1), one_mul]
    have h4Qm : ratNatCast 4 * Qm = αn * ((an + bn) * (an + bn)) := by
      change ratNatCast 4 * (αn * (((an + bn) * h2) * ((an + bn) * h2))) = _; rw [← mul_assoc (ratNatCast 4) αn, mul_comm (ratNatCast 4) αn, mul_assoc αn (ratNatCast 4), show (4 : Nat) = 2 * 2 by rfl,
          ratNatCast_mul, mul_assoc (ratNatCast 2) (ratNatCast 2), ← mul_assoc (ratNatCast 2) ((an + bn) * h2), mul_comm (ratNatCast 2 * ((an + bn) * h2)), ← mul_assoc (ratNatCast 2) ((an + bn) * h2), h2m]
    have hsq2 : (an * an + (an + bn) * (an + bn)) + bn * bn = ((an * an + an * bn) + bn * bn) * ratNatCast 2 := by
      rw [mul_add (an + bn) an bn, add_mul an bn an, add_mul an bn bn, mul_comm bn an, add_comm (an * an + an * bn) (an * bn + bn * bn), ← add_assoc (an * an) (an * bn + bn * bn),
          ← add_assoc (an * an) (an * bn) (bn * bn), add_assoc ((an * an + an * bn) + bn * bn), show (2 : Nat) = 1 + 1 by rfl, ratNatCast_add, _root_.AxiomaticCircuits.ratNatCast_one, mul_add, mul_one]
    have hdc : (bn - an) * ((an * an + an * bn) + bn * bn) = (bn * bn) * bn - (an * an) * an := by
      rw [add_comm (an * an + an * bn) (bn * bn), add_comm (an * an) (an * bn), mul_comm an bn, ← add_assoc (bn * bn) (bn * an) (an * an),
          mul_add (bn - an) (bn * bn + bn * an) (an * an), mul_add (bn - an) (bn * bn) (bn * an), sub_mul, sub_mul, sub_mul, ← mul_assoc bn bn bn, ← mul_assoc an an an,
          ← mul_assoc bn bn an, mul_comm (bn * bn) an, _root_.AxiomaticCircuits.shared_503_ct_telescope ((bn * bn) * bn) (an * (bn * bn)) (an * (bn * an)),
          mul_comm bn (an * an), mul_comm bn an, ← mul_assoc an an bn, _root_.AxiomaticCircuits.shared_503_ct_telescope ((bn * bn) * bn) ((an * an) * bn) ((an * an) * an)]
    have htQ : IQn * ratNatCast 6 = (bn - an) * ((Qa + ratNatCast 4 * Qm) + Qb) := by
      change ((αn * h3) * ((bn * bn) * bn) - (αn * h3) * ((an * an) * an)) * ratNatCast 6 = _
      rw [h4Qm, ← mul_add αn (an * an), ← mul_add αn _ (bn * bn), hsq2,
          mul_comm (αn * h3) ((bn * bn) * bn), mul_comm (αn * h3) ((an * an) * an), ← sub_mul,
          mul_assoc _ (αn * h3) (ratNatCast 6), show (6 : Nat) = 3 * 2 from rfl, ratNatCast_mul 3 2,
          ← mul_assoc (αn * h3) (ratNatCast 3) (ratNatCast 2), mul_assoc αn h3 (ratNatCast 3),
          inv_mul_cancel (ratNatCast_ne_zero 2), mul_one, ← hdc,
          mul_assoc (bn - an), mul_comm _ (αn * ratNatCast 2), mul_assoc αn (ratNatCast 2), mul_comm (ratNatCast 2)]
    have htL : ULn = (bn - an) * ((La + ratNatCast 4 * Lm) + Lb) := by
      change (((bn - an) * (La + Lb)) * h2) * ratNatCast 2 + ((bn - an) * Lm) * ratNatCast 4 = _; rw [mul_assoc ((bn - an) * (La + Lb)) h2 (ratNatCast 2), inv_mul_cancel (ratNatCast_ne_zero 1),
          mul_one, mul_assoc (bn - an) Lm (ratNatCast 4), mul_comm Lm (ratNatCast 4), ← mul_add (bn - an), add_assoc La Lb (ratNatCast 4 * Lm), add_comm Lb (ratNatCast 4 * Lm), ← add_assoc La (ratNatCast 4 * Lm) Lb]
    have hm6 : (IQn + h6 * ULn) * ratNatCast 6 = (bn - an) * Sn := by
      rw [add_mul, mul_comm h6 ULn, mul_assoc ULn h6 (ratNatCast 6), inv_mul_cancel (ratNatCast_ne_zero 5), mul_one, htQ, htL, ← mul_add (bn - an)]
      change _ = (bn - an) * ((((Qa + β.seq n * an) + γ.seq n) + ratNatCast 4 * ((Qm + β.seq n * ((an + bn) * h2)) + γ.seq n)) + ((Qb + β.seq n * bn) + γ.seq n))
      have hLaDef : La = β.seq n * an + γ.seq n := rfl
      have hLmDef : Lm = β.seq n * ((an + bn) * h2) + γ.seq n := rfl
      have hLbDef : Lb = β.seq n * bn + γ.seq n := rfl
      rw [add_assoc Qa (β.seq n * an) (γ.seq n), add_assoc Qm (β.seq n * ((an + bn) * h2)) (γ.seq n),
          add_assoc Qb (β.seq n * bn) (γ.seq n), ← hLaDef, ← hLmDef, ← hLbDef,
          mul_add (ratNatCast 4) Qm Lm, add_add_add_comm Qa La (ratNatCast 4 * Qm) (ratNatCast 4 * Lm),
          add_add_add_comm (Qa + ratNatCast 4 * Qm) (La + ratNatCast 4 * Lm) Qb Lb]
    have hfin : IQn + h6 * ULn = ((IQn + h6 * ULn) * ratNatCast 6) * h6 := by rw [mul_assoc (IQn + h6 * ULn) (ratNatCast 6) h6, mul_inv_cancel (ratNatCast_ne_zero 5), mul_one]
    change IQn + h6 * ULn = ((bn - an) * h6) * Sn; rw [hfin, hm6, mul_comm ((bn - an) * Sn) h6, ← mul_assoc h6 (bn - an) Sn, mul_comm h6 (bn - an)])⟩
end AxiomaticCircuits

namespace AxiomaticCircuits

/-- Constructive integrating-factor uniform derivative on `[a, b]`: for any `HasUniformDeriv V V' a b ωV`
    and damping rate `α`, `W(t) = e^{α t} V(t)` has uniform derivative `e^{α t} (V'(t) + α V(t))`. -/
theorem gronwall_integrating_factor_uniform_derivative
    {V V' : CauchyReal → CauchyReal} {a b : CauchyReal} {ωV : Nat → Nat}
    (α : CauchyReal) (hab_pos : RealPos (realSub b a)) (hV : HasUniformDeriv V V' a b ωV) :
    ∃ ωW : Nat → Nat,
      HasUniformDeriv
        (fun t => realMul (realExp (realMul α t)) (V t))
        (fun t => realMul (realExp (realMul α t)) (realAdd (V' t) (realMul α (V t))))
        a b ωW := by
  let lin : CauchyReal → CauchyReal := fun t => realMul α t
  have hLin : HasUniformDeriv lin (fun _ => α) a b (fun _ => 0) := fun k x y _ _ _ _ _ => by
    have hz : realSub (realSub (realMul α y) (realMul α x)) (realMul α (realSub y x)) ≈ᵣ realZero :=
      realEquiv_trans (realSub_congr (realEquiv_refl _) (cdi_realLeft_distrib_sub α y x))
        (_root_.AxiomaticCircuits.realSub_self _)
    exact realLe_trans (realLe_of_equiv (realEquiv_trans (realAbs_congr hz) realAbs_zero))
      (realMul_nonneg (realOfRat_invSucc_nonneg k) (realAbs_nonneg _))
  have hLinUC := hasUniformDeriv_imp_uniformlyContinuousOn hab_pos hLin
  let Mlin := ucBound (fun _ => α) a b (derivUniformModulus hab_pos (fun _ => 0))
  let ωlinc := fun k => natMax 0 ((Mlin + 1) * (k + 1) - 1)
  let Blin := ucBound lin a b ωlinc
  let c := realNeg (realOfNat Blin)
  let d := realOfNat Blin
  have hcd_pos : RealPos (realSub d c) := ⟨0, 0, fun _ _ => by
    change invSucc 0 ≤ ratNatCast Blin + -(-(ratNatCast Blin))
    rw [invSucc_eq_inv 0, _root_.AxiomaticCircuits.ratNatCast_one,
        _root_.AxiomaticCircuits.cdi_rat_inv_one, neg_neg]
    have h1 : (1 : FieldLeanRat) ≤ ratNatCast Blin := by
      rw [← _root_.AxiomaticCircuits.ratNatCast_one]
      exact ratNatCast_le_mono (ucBound_pos lin a b ωlinc)
    have h0 := _root_.AxiomaticCircuits.cdi_rat_le_trans (le_of_lt (ratNatCast_pos 0)) h1
    have hs := _root_.AxiomaticCircuits.cdi_rat_add_le_add h1 h0
    rwa [add_zero] at hs⟩
  have hmaps : ∀ t : CauchyReal, a ≤ᵣ t → t ≤ᵣ b → c ≤ᵣ lin t ∧ lin t ≤ᵣ d := fun t hat htb => by
    have habs : realAbs (lin t) ≤ᵣ realOfNat Blin := uniformlyContinuousOn_bounded hLinUC hat htb
    refine ⟨fun k => ?_, fun k => ?_⟩
    · obtain ⟨N, hN⟩ := habs k
      refine ⟨N, fun n hn => ?_⟩
      have hlo := (ratAbs_le_iff.mp (hN n hn)).1
      rw [_root_.AxiomaticCircuits.shared_966_ct_neg_add_rev] at hlo
      have hsh := _root_.AxiomaticCircuits.cdi_rat_add_le_add_left hlo (invSucc k)
      rw [add_comm (-(realOfNat Blin).seq n) (-invSucc k), ← add_assoc (invSucc k) (-invSucc k),
          add_neg_cancel, zero_add, add_comm (invSucc k) ((lin t).seq n)] at hsh
      exact hsh
    · obtain ⟨N, hN⟩ := habs k
      exact ⟨N, fun n hn => (ratAbs_le_iff.mp (hN n hn)).2⟩
  have hExpComp := hasUniformDeriv_comp_auto hab_pos hcd_pos (hasUniformDeriv_exp c d) hLin hmaps
  have hProd := hasUniformDeriv_mul_auto hab_pos hExpComp hV
  exact ⟨_, hasUniformDeriv_congr (fun _ _ _ => realEquiv_refl _)
    (fun t _ _ =>
      let E := realExp (realMul α t)
      realEquiv_trans (realAdd_congr (realMul_assoc E α (V t)) (realEquiv_refl (realMul E (V' t))))
        (realEquiv_trans (realAdd_comm (realMul E (realMul α (V t))) (realMul E (V' t)))
          (realEquiv_symm (realLeft_distrib E (V' t) (realMul α (V t)))))) hProd⟩

/-- Constructive continuum Grönwall differential inequality over `CauchyReal`: whenever
    `V'(t) + α V(t) ≤ᵣ 0` on `[a, b]`, `e^{α b} V(b) ≤ᵣ e^{α a} V(a)` and `V(b) ≤ᵣ e^{-α (b - a)} V(a)`. -/
theorem constructive_differential_gronwall_exponential_decay_bound
    {V V' : CauchyReal → CauchyReal} {a b : CauchyReal} {ωV : Nat → Nat}
    (α : CauchyReal) (hab_pos : RealPos (realSub b a)) (hV : HasUniformDeriv V V' a b ωV)
    (hDiffIneq : ∀ t : CauchyReal, a ≤ᵣ t → t ≤ᵣ b →
      realAdd (V' t) (realMul α (V t)) ≤ᵣ realZero) :
    (realMul (realExp (realMul α b)) (V b) ≤ᵣ realMul (realExp (realMul α a)) (V a)) ∧
    (V b ≤ᵣ realMul (realExp (realNeg (realMul α (realSub b a)))) (V a)) ∧
    (V b ≤ᵣ realMul (realExp (realMul (realNeg α) (realSub b a))) (V a)) := by
  have hPosNn : ∀ (x : CauchyReal), RealPos x → realZero ≤ᵣ x := by
    intro x hx k; refine ⟨hx.start, fun n hn => ?_⟩
    have h0 := _root_.AxiomaticCircuits.cdi_rat_le_trans (invSucc_nonneg hx.idx) (hx.bound n hn)
    have h1 := ord_add_le_add_right (invSucc_nonneg k) (x.seq n)
    rw [zero_add, add_comm] at h1; exact _root_.AxiomaticCircuits.cdi_rat_le_trans h0 h1
  have hab : a ≤ᵣ b := realLe_of_realSub_nonneg (hPosNn (realSub b a) hab_pos)
  obtain ⟨ωW, hW⟩ := gronwall_integrating_factor_uniform_derivative α hab_pos hV
  have hW'_nonpos : ∀ t : CauchyReal, a ≤ᵣ t → t ≤ᵣ b →
      realMul (realExp (realMul α t)) (realAdd (V' t) (realMul α (V t))) ≤ᵣ realZero := by
    intro t hat htb
    exact realLe_congr (realEquiv_refl _)
      (realEquiv_trans (realMul_comm (realExp (realMul α t)) realZero) (realMul_zero_left _))
      (realMul_le_mul_of_nonneg_left (hPosNn _ (realExp_pos (realMul α t))) (hDiffIneq t hat htb))
  have hMono : realMul (realExp (realMul α b)) (V b) ≤ᵣ realMul (realExp (realMul α a)) (V a) :=
    @hasUniformDeriv_nonpos_antitone (fun t => realMul (realExp (realMul α t)) (V t))
      (fun t => realMul (realExp (realMul α t)) (realAdd (V' t) (realMul α (V t))))
      a b ωW hab hW hW'_nonpos
  have hScaled := realMul_le_mul_of_nonneg_left
    (hPosNn (realExp (realNeg (realMul α b))) (realExp_pos (realNeg (realMul α b)))) hMono
  have hLhs : realMul (realExp (realNeg (realMul α b))) (realMul (realExp (realMul α b)) (V b)) ≈ᵣ V b :=
    realEquiv_trans (realEquiv_symm (realMul_assoc _ (realExp (realMul α b)) (V b)))
      (realEquiv_trans (realMul_congr
        (realEquiv_trans (realEquiv_symm (realExp_add (realNeg (realMul α b)) (realMul α b)))
          (realEquiv_trans (realExp_congr (realNeg_add_cancel (realMul α b))) realExp_zero))
        (realEquiv_refl (V b))) (realOne_mul (V b)))
  have hArg : realAdd (realNeg (realMul α b)) (realMul α a) ≈ᵣ realNeg (realMul α (realSub b a)) :=
    realEquiv_symm (realEquiv_trans (realNeg_congr (cdi_realLeft_distrib_sub α b a))
      (realEquiv_trans (realNeg_congr (realSub_eq_add_neg (realMul α b) (realMul α a)))
        (realEquiv_trans (realNeg_add (realMul α b) (realNeg (realMul α a)))
          (realAdd_congr (realEquiv_refl _) (realNeg_neg (realMul α a))))))
  have hRhs : realMul (realExp (realNeg (realMul α b))) (realMul (realExp (realMul α a)) (V a)) ≈ᵣ
      realMul (realExp (realNeg (realMul α (realSub b a)))) (V a) :=
    realEquiv_trans (realEquiv_symm (realMul_assoc _ (realExp (realMul α a)) (V a)))
      (realMul_congr (realEquiv_trans (realEquiv_symm (realExp_add (realNeg (realMul α b)) (realMul α a)))
        (realExp_congr hArg)) (realEquiv_refl (V a)))
  have hDecay1 : V b ≤ᵣ realMul (realExp (realNeg (realMul α (realSub b a)))) (V a) :=
    realLe_congr hLhs hRhs hScaled
  have hDecay2 : V b ≤ᵣ realMul (realExp (realMul (realNeg α) (realSub b a))) (V a) :=
    realLe_congr (realEquiv_refl (V b))
      (realMul_congr (realExp_congr (realEquiv_symm (realMul_neg_left α (realSub b a))))
        (realEquiv_refl (V a))) hDecay1
  exact ⟨hMono, hDecay1, hDecay2⟩

end AxiomaticCircuits

namespace AxiomaticCircuits

/-- **Constructive Exponential Supporting-Tangent Bound & Bregman Divergence Non-Negativity**.
For all `u : CauchyReal`, `1 + u ≤ᵣ realExp u`; hence for all `x, x0 : CauchyReal`,
`0 ≤ᵣ realExp x - realExp x0 - realExp x0 * (x - x0)`. -/
theorem realExp_one_add_le_and_bregman_exponential_nonneg :
    (∀ u : CauchyReal, realAdd realOne u ≤ᵣ realExp u) ∧
    (∀ x x0 : CauchyReal, realZero ≤ᵣ realSub (realSub (realExp x) (realExp x0))
      (realMul (realExp x0) (realSub x x0))) := by
  have h_one_add : ∀ u : CauchyReal, realAdd realOne u ≤ᵣ realExp u := fun u => by
    have hu_le : u ≤ᵣ realSub (realExp u) realOne :=
      realLe_congr (realLnPos_realExp u) (realEquiv_refl _)
        (realLnPos_le_sub_one (realExp u) (realExp_pos u))
    exact fun k => Exists.elim (hu_le k) fun N hN => ⟨N, fun n hn => by
      show (1 : FieldLeanRat) + u.seq n ≤ (realExp u).seq n + invSucc k
      have h1 := ord_add_le_add_right (hN n hn) 1
      change u.seq n + 1 ≤ ((realExp u).seq n - 1) + invSucc k + 1 at h1
      rw [add_comm (u.seq n) 1,
          add_assoc ((realExp u).seq n - 1) (invSucc k) 1,
          add_comm (invSucc k) 1, ← add_assoc ((realExp u).seq n - 1) 1 (invSucc k),
          ord_sub_add_cancel] at h1
      exact h1⟩
  have h_bregman : ∀ x x0 : CauchyReal, realZero ≤ᵣ realSub (realSub (realExp x) (realExp x0))
      (realMul (realExp x0) (realSub x x0)) := fun x x0 => by
    have hexp0_nn : realZero ≤ᵣ realExp x0 := fun k => ⟨(realExp_pos x0).start, fun n hn => by
      have h0 := _root_.AxiomaticCircuits.hyst_le_trans
        (invSucc_nonneg (realExp_pos x0).idx) ((realExp_pos x0).bound n hn)
      have hpad := _root_.AxiomaticCircuits.OrderedField.add_le_add_left
        (invSucc_nonneg k) ((realExp x0).seq n)
      rw [add_zero] at hpad; exact _root_.AxiomaticCircuits.hyst_le_trans h0 hpad⟩
    have hcancel : realAdd x0 (realSub x x0) ≈ᵣ x := fun k => ⟨0, fun n _ => by
      show ratAbs ((x0.seq n + (x.seq n + -(x0.seq n))) - x.seq n) ≤ invSucc k
      rw [add_comm (x.seq n) (-(x0.seq n)), ← add_assoc (x0.seq n) (-(x0.seq n)) (x.seq n),
          add_neg_cancel (x0.seq n), zero_add, sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩
    have hlin : realMul (realExp x0) (realAdd realOne (realSub x x0)) ≤ᵣ realExp x :=
      realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realEquiv_symm (realExp_add x0 (realSub x x0))) (realExp_congr hcancel))
        (_root_.AxiomaticCircuits.realMul_le_mul_of_nonneg_left hexp0_nn (h_one_add (realSub x x0)))
    exact fun k => Exists.elim (hlin k) fun N hN => ⟨N, fun n hn => by
      let e := (realExp x).seq n; let e0 := (realExp x0).seq n
      let d := x.seq n - x0.seq n; let eps := invSucc k
      show (0 : FieldLeanRat) ≤ ((e + -e0) + -(e0 * d)) + eps
      have hle : e0 * (1 + d) ≤ e + eps := hN n hn
      rw [mul_add e0 1 d, mul_one e0] at hle
      have hsub := ord_add_le_add_right hle (-(e0 + e0 * d))
      rw [add_neg_cancel (e0 + e0 * d), add_comm e eps, neg_add e0 (e0 * d),
          add_assoc eps e (-e0 + -(e0 * d)), ← add_assoc e (-e0) (-(e0 * d)),
          add_comm eps ((e + -e0) + -(e0 * d))] at hsub
      exact hsub⟩
  exact ⟨h_one_add, h_bregman⟩

/-- **Constructive Thermodynamic Legendre–Fenchel Young Entropy-Exponential Conjugate Inequality**.
For every potential `x : CauchyReal` and positive density `y : CauchyReal` (`hy : RealPos y`),
`x * y ≤ᵣ realExp x + (y * ln(y) - y)`, with `≈ᵣ` equality whenever `y ≈ᵣ realExp x`. -/
theorem legendre_fenchel_exp_neg_entropy_young_inequality
    (x y : CauchyReal) (hy : RealPos y) :
    (realMul x y ≤ᵣ realAdd (realExp x) (realSub (realMul y (realLnPos y hy)) y)) ∧
    (y ≈ᵣ realExp x →
      realMul x y ≈ᵣ realAdd (realExp x) (realSub (realMul y (realLnPos y hy)) y)) := by
  let ly := realLnPos y hy
  have h_add_sub : ∀ a b : CauchyReal, realAdd b (realSub a b) ≈ᵣ a := fun a b k =>
    ⟨0, fun n _ => by
      show ratAbs ((b.seq n + (a.seq n + -(b.seq n))) - a.seq n) ≤ invSucc k
      rw [add_comm (a.seq n) (-(b.seq n)), ← add_assoc (b.seq n) (-(b.seq n)) (a.seq n),
          add_neg_cancel (b.seq n), zero_add, sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩
  have hy_nn : realZero ≤ᵣ y := fun k => ⟨hy.start, fun n hn => by
    have h0 := _root_.AxiomaticCircuits.hyst_le_trans (invSucc_nonneg hy.idx) (hy.bound n hn)
    have hpad := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (invSucc_nonneg k) (y.seq n)
    rw [add_zero] at hpad; exact _root_.AxiomaticCircuits.hyst_le_trans h0 hpad⟩
  have hrhs : realMul y (realExp (realSub x ly)) ≈ᵣ realExp x :=
    realEquiv_trans (realMul_congr (realEquiv_symm (realExp_realLnPos y hy)) (realEquiv_refl _))
      (realEquiv_trans (realEquiv_symm (realExp_add ly (realSub x ly)))
        (realExp_congr (h_add_sub x ly)))
  have hbound : realMul y (realAdd realOne (realSub x ly)) ≤ᵣ realExp x :=
    realLe_congr (realEquiv_refl _) hrhs
      (_root_.AxiomaticCircuits.realMul_le_mul_of_nonneg_left hy_nn
        (realExp_one_add_le_and_bregman_exponential_nonneg.1 (realSub x ly)))
  have hyoung : realMul x y ≤ᵣ realAdd (realExp x) (realSub (realMul y ly) y) :=
    fun k => Exists.elim (hbound k) fun N hN => ⟨N, fun n hn => by
      let xn := x.seq n; let yn := y.seq n; let lyn := ly.seq n
      let exn := (realExp x).seq n; let eps := invSucc k
      show xn * yn ≤ (exn + (yn * lyn + -yn)) + eps
      have h0 : yn * (1 + (xn + -lyn)) ≤ exn + eps := hN n hn
      have hadd := ord_add_le_add_right h0 (yn * lyn + -yn)
      rw [mul_add yn 1 (xn + -lyn), mul_one yn, mul_add yn xn (-lyn), mul_neg yn lyn,
          add_comm (yn * lyn) (-yn), add_add_add_comm yn (yn * xn + -(yn * lyn)) (-yn) (yn * lyn),
          add_neg_cancel yn, zero_add, add_assoc (yn * xn) (-(yn * lyn)) (yn * lyn),
          neg_add_cancel (yn * lyn), add_zero, mul_comm yn xn,
          add_comm (-yn) (yn * lyn),
          add_assoc exn eps (yn * lyn + -yn), add_comm eps (yn * lyn + -yn),
          ← add_assoc exn (yn * lyn + -yn) eps] at hadd
      exact hadd⟩
  have heq_case : y ≈ᵣ realExp x →
      realMul x y ≈ᵣ realAdd (realExp x) (realSub (realMul y ly) y) := fun hy_exp => by
    have hln : ly ≈ᵣ x :=
      realEquiv_trans (realLnPos_congr hy (realExp_pos x) hy_exp) (realLnPos_realExp x)
    have hyln : realMul y ly ≈ᵣ realMul x y :=
      realEquiv_trans (realMul_congr (realEquiv_refl y) hln) (realMul_comm y x)
    exact realEquiv_symm (realEquiv_trans
      (realAdd_congr (realEquiv_symm hy_exp) (realSub_congr hyln (realEquiv_refl y)))
      (h_add_sub (realMul x y) y))
  exact ⟨hyoung, heq_case⟩

end AxiomaticCircuits

namespace AxiomaticCircuits

/-- Reversible Markov conductance laws: probability conservation, stationarity, Dirichlet form, and rate ratio. -/
theorem detailed_balance_conductance_stationary_conservation_and_self_adjoint
    {F : Type u} [OrderedField F] {N : Nat} (W : Fin N → Fin N → F) (π : Fin N → F)
    (hπ : ∀ i : Fin N, (0 : F) < π i) (h_db : ∀ i j : Fin N, π i * W i j = π j * W j i) :
    (∀ p : Fin N → F, finSum N (fun i => finSum N (fun j => p i * W i j - p j * W j i)) = 0) ∧
    (∀ i : Fin N, finSum N (fun j => π j * W j i - π i * W i j) = 0) ∧
    (∀ f : Fin N → F, finSum N (fun i => finSum N (fun j => π i * W i j * sq (f i - f j))) =
      2 * finSum N (fun i => f i * finSum N (fun j => π i * W i j * (f i - f j)))) ∧
    (∀ i j : Fin N, W j i = (π i * W i j) / π j) := by
  have h_az : ∀ a : F, a + 0 = a := (fun _ => by rw [add_comm, zero_add]); have h_om : ∀ a : F, 1 * a = a := (fun a => by rw [mul_comm 1 a, mul_one])
  have h_am : ∀ a b c : F, (a + b) * c = a * c + b * c := (fun a b c => by rw [mul_comm (a + b) c, mul_add, mul_comm c a, mul_comm c b]); have h_as : ∀ v w : F, (v + w) - w = v := (fun _ _ => by rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, sub_self, h_az])
  have h_sa : ∀ u v : F, (u - v) + v = u := (fun _ v => by rw [sub_eq_add_neg, add_assoc, (show -v + v = 0 by rw [add_comm, ← sub_eq_add_neg, sub_self]), h_az]); have h_mz : ∀ a : F, a * 0 = 0 := (fun a => by rw [← h_as (a * 0) (a * 0), (show a * 0 + a * 0 = a * 0 by rw [← mul_add, zero_add]), sub_self])
  have h_sm : ∀ a b x : F, (a - b) * x = a * x - b * x := (fun a b x => by rw [← h_as ((a - b) * x) (b * x), ← h_am (a - b) b x, h_sa]); have h_zero : finSum N (fun _ : Fin N => (0 : F)) = 0 := (show finSum N (fun _ => (0 : F)) = finSum N (fun _ => (0 : F) - 0) by apply finSum_congr; intro _; rw [sub_self]).trans (by rw [finSum_sub, sub_self])
  have h_tz : ∀ g : Fin N → F, finSum N (fun j => if j.1 < 0 then g j else 0) = 0 := (fun g => (show finSum N (fun j => if j.1 < 0 then g j else 0) = finSum N (fun _ => (0 : F)) by apply finSum_congr; intro j; exact if_neg (Nat.not_lt_zero j.1)).trans h_zero); have h_tf : ∀ g : Fin N → F, finSum N (fun j => if j.1 < N then g j else 0) = finSum N g := (fun _ => by apply finSum_congr; intro j; exact if_pos j.2)
  have h_tr : ∀ (g : Fin N → F) (k : Nat) (hk : k < N), finSum N (fun j => if j.1 < k + 1 then g j else 0) = finSum N (fun j => if j.1 < k then g j else 0) + g ⟨k, hk⟩ := fun g k hk => by
    let s : Fin N := ⟨k, hk⟩
    have hd : finSum N (fun j => if j.1 < k then g j else 0) = finSum N (fun j => (if j.1 < k + 1 then g j else 0) - (if s = j then g s else 0)) := by
      apply finSum_congr; intro ⟨jv, jlt⟩; dsimp only
      cases (inferInstance : Decidable (jv < k)) with
      | isTrue hlt =>
        have hlt1 : jv < k + 1 := Nat.le.step hlt
        have hne : s ≠ ⟨jv, jlt⟩ := fun h => by
          have hk0 : k = jv := congrArg Fin.val h; rw [hk0] at hlt; exact Nat.lt_irrefl jv hlt
        rw [if_pos hlt, if_pos hlt1, if_neg hne, sub_zero]
      | isFalse hnlt =>
        cases (inferInstance : Decidable (s = ⟨jv, jlt⟩)) with
        | isTrue hsj =>
          have hlt1 : jv < k + 1 := by
            have hk0 : k = jv := congrArg Fin.val hsj; rw [← hk0]; exact Nat.le.refl
          rw [if_neg hnlt, if_pos hlt1, if_pos hsj, ← hsj, sub_self]
        | isFalse hsj =>
          have hn1 : ¬ (jv < k + 1) := fun h1 =>
            match Nat.lt_or_ge jv k with
            | .inl hlt => hnlt hlt
            | .inr hge => hsj (Fin.ext (Nat.le_antisymm hge (Nat.le_of_lt_succ h1)))
          rw [if_neg hnlt, if_neg hn1, if_neg hsj, sub_self]
    rw [hd, finSum_sub, finSum_ite_eq N s (fun _ => g s), h_sa]
  have h_sc : ∀ (c : F) (g : Fin N → F) (k : Nat), k ≤ N → c * finSum N (fun j => if j.1 < k then g j else 0) = finSum N (fun j => if j.1 < k then c * g j else 0) := fun c g k => by
    induction k with
    | zero => intro _; rw [h_tz g, h_tz (fun j => c * g j), h_mz]
    | succ k ih => intro hk; rw [h_tr g k hk, h_tr _ k hk, mul_add, ih (Nat.le_of_lt hk)]
  have h_sw : ∀ (A : Fin N → Fin N → F) (k : Nat), k ≤ N → finSum N (fun i => if i.1 < k then finSum N (fun j => A i j) else 0) = finSum N (fun j => finSum N (fun i => if i.1 < k then A i j else 0)) := fun A k => by
    induction k with
    | zero => intro _; rw [h_tz]; exact ((show finSum N (fun j => finSum N (fun i => if i.1 < 0 then A i j else 0)) = finSum N (fun _ => (0 : F)) by apply finSum_congr; intro j; exact h_tz _).trans h_zero).symm
    | succ k ih =>
      intro hk; rw [h_tr _ k hk, ih (Nat.le_of_lt hk)]
      rw [(show finSum N (fun j => finSum N (fun i => if i.1 < k then A i j else 0)) = finSum N (fun j => finSum N (fun i => if i.1 < k + 1 then A i j else 0) - A ⟨k, hk⟩ j) by apply finSum_congr; intro j; rw [h_tr (fun i => A i j) k hk, h_as]), finSum_sub, h_sa]
  have h_swap : ∀ A : Fin N → Fin N → F, finSum N (fun i => finSum N (fun j => A i j)) = finSum N (fun j => finSum N (fun i => A i j)) := fun A => by rw [← h_tf (fun i => finSum N (fun j => A i j)), h_sw A N Nat.le.refl]; apply finSum_congr; intro j; exact h_tf (fun i => A i j)
  have hpt : ∀ c a b : F, c * sq (a - b) - a * (c * (a - b)) = b * (c * (b - a)) := fun c a b => by
    let X := a * (c * (a - b)); let Y := b * (c * (b - a)); let Z := b * (c * (a - b))
    have hba : (b - a) + (a - b) = 0 := (by rw [(show a - b = a + -b by rw [sub_eq_add_neg]), ← add_assoc, h_sa b a, ← sub_eq_add_neg, sub_self]); have hyz : Y + Z = 0 := (by rw [← mul_add, ← mul_add, hba, h_mz, h_mz])
    have hsq : c * sq (a - b) = X - Z := (by change c * ((a - b) * (a - b)) = X - Z; rw [← mul_assoc c (a - b) (a - b), mul_comm c (a - b), mul_assoc (a - b) c (a - b), h_sm]); have hyx : Y + X = c * sq (a - b) := (by rw [hsq, ← h_az (X - Z), ← hyz, (show Y + Z = Z + Y by rw [add_comm]), ← add_assoc, h_sa X Z, add_comm]); rw [← hyx, h_as]
  exact ⟨fun p => by rw [(show finSum N (fun i => finSum N (fun j => p i * W i j - p j * W j i)) = finSum N (fun i => finSum N (fun j => p i * W i j) - finSum N (fun j => p j * W j i)) by apply finSum_congr; intro i; rw [finSum_sub]), finSum_sub, h_swap (fun i j => p j * W j i), sub_self],
    fun i => (show finSum N (fun j => π j * W j i - π i * W i j) = finSum N (fun _ => (0 : F)) by apply finSum_congr; intro j; rw [h_db j i, sub_self]).trans h_zero,
    fun f => by
      let L : F := finSum N (fun i => finSum N (fun j => π i * W i j * sq (f i - f j))); let S : F := finSum N (fun i => finSum N (fun j => f i * (π i * W i j * (f i - f j))))
      have hLS : L - S = S := ((show finSum N (fun i => finSum N (fun j => π i * W i j * sq (f i - f j)) - finSum N (fun j => f i * (π i * W i j * (f i - f j)))) = L - S by rw [finSum_sub]).symm.trans (by apply finSum_congr; intro i; rw [← finSum_sub]; apply finSum_congr; intro j; rw [hpt (π i * W i j) (f i) (f j), h_db i j])).trans (h_swap (fun i j => f j * (π j * W j i * (f j - f i))))
      have hS : S = finSum N (fun i => f i * finSum N (fun j => π i * W i j * (f i - f j))) := (by apply finSum_congr; intro i; rw [← h_tf (fun j => f i * (π i * W i j * (f i - f j))), ← h_sc (f i) (fun j => π i * W i j * (f i - f j)) N Nat.le.refl, h_tf]); exact (show L = 1 * S + 1 * S by rw [← h_sa L S, hLS, h_om S]).trans ((h_am 1 1 S).symm.trans (congrArg (fun x => (2 : F) * x) hS)),
    fun i j => ((show W j i = (W j i * π j) * inv (π j) by rw [mul_assoc, mul_inv_cancel (ne_of_gt (hπ j)), mul_one]).trans (by rw [mul_comm (W j i) (π j), ← h_db i j, ← div_eq_mul_inv]))⟩

/-- Onsager-Schnakenberg symmetric conductance dissipation identity, non-negativity, and link-flux vanishing. -/
theorem onsager_schnakenberg_conductance_entropy_production_nonneg
    {F : Type u} [OrderedField F] {N : Nat} (G : Fin N → Fin N → F)
    (hG_symm : ∀ i j : Fin N, G i j = G j i) (hG_nonneg : ∀ i j : Fin N, (0 : F) ≤ G i j) (μ : Fin N → F) :
    finSum N (fun i => μ i * finSum N (fun j => G i j * (μ i - μ j))) = (1 / 2) * finSum N (fun i => finSum N (fun j => G i j * sq (μ i - μ j))) ∧
    (0 : F) ≤ finSum N (fun i => μ i * finSum N (fun j => G i j * (μ i - μ j))) ∧
    (finSum N (fun i => μ i * finSum N (fun j => G i j * (μ i - μ j))) = 0 ↔ ∀ i j : Fin N, G i j * (μ i - μ j) = 0) := by
  let D : F := finSum N (fun i => μ i * finSum N (fun j => G i j * (μ i - μ j))); let Q : F := finSum N (fun i => finSum N (fun j => G i j * sq (μ i - μ j)))
  have h_az : ∀ a : F, a + 0 = a := (fun _ => by rw [add_comm, zero_add]); have h_om : ∀ a : F, 1 * a = a := (fun a => by rw [mul_comm 1 a, mul_one])
  have h_as : ∀ v w : F, (v + w) - w = v := (fun _ _ => by rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, sub_self, h_az]); have h_sa : ∀ u v : F, (u - v) + v = u := (fun _ v => by rw [sub_eq_add_neg, add_assoc, (show -v + v = 0 by rw [add_comm, ← sub_eq_add_neg, sub_self]), h_az])
  have h_mz : ∀ a : F, a * 0 = 0 := (fun a => by rw [← h_as (a * 0) (a * 0), (show a * 0 + a * 0 = a * 0 by rw [← mul_add, zero_add]), sub_self]); have h_zero : finSum N (fun _ : Fin N => (0 : F)) = 0 := (show finSum N (fun _ => (0 : F)) = finSum N (fun _ => (0 : F) - 0) by apply finSum_congr; intro _; rw [sub_self]).trans (by rw [finSum_sub, sub_self])
  have h_dir := (detailed_balance_conductance_stationary_conservation_and_self_adjoint G (fun _ => (1 : F)) (fun _ => OrderedField.zero_lt_one) (fun i j => by rw [h_om, h_om]; exact hG_symm i j)).2.2.1 μ
  have h_Q_2D : Q = 2 * D := ((show Q = finSum N (fun i => finSum N (fun j => (1 : F) * G i j * sq (μ i - μ j))) by apply finSum_congr; intro i; apply finSum_congr; intro j; rw [h_om (G i j)]).trans h_dir).trans (congrArg (fun x => (2 : F) * x) (show D = finSum N (fun i => μ i * finSum N (fun j => (1 : F) * G i j * (μ i - μ j))) by apply finSum_congr; intro i; exact congrArg (fun x => μ i * x) (by apply finSum_congr; intro j; rw [h_om (G i j)])).symm)
  have h2_pos : (0 : F) < 2 := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have h_id : D = (1 / 2) * Q := by
    rw [h_Q_2D, div_eq_mul_inv, one_mul, ← mul_assoc (inv 2) 2 D, inv_mul_cancel (ne_of_gt h2_pos), one_mul]
  have h_add_le_add : ∀ {a b c d : F}, a ≤ b → c ≤ d → a + c ≤ b + d :=
    fun hab hcd => _root_.AxiomaticCircuits.hyst_le_trans
      (ord_add_le_add_right hab _) (_root_.AxiomaticCircuits.OrderedField.add_le_add_left hcd _)
  have h_le_antisymm : ∀ {a b : F}, a ≤ b → b ≤ a → a = b := fun {a b} hab hba =>
    match (le_iff_lt_or_eq a b).mp hab, (le_iff_lt_or_eq b a).mp hba with
    | _, Or.inr h => h.symm
    | Or.inr h, _ => h
    | Or.inl h1, Or.inl h2 => False.elim (OrderedField.lt_irrefl a (OrderedField.lt_trans h1 h2))
  have h_nn : ∀ (g : Fin N → F), (∀ j : Fin N, (0 : F) ≤ g j) → (0 : F) ≤ finSum N g ∧ (finSum N g = 0 → ∀ j : Fin N, g j = 0) := fun g hg => by
    have h_tr : ∀ (k : Nat) (hk : k < N), finSum N (fun j => if j.1 < k + 1 then g j else 0) = finSum N (fun j => if j.1 < k then g j else 0) + g ⟨k, hk⟩ := fun k hk => by
      let s : Fin N := ⟨k, hk⟩
      have hd : finSum N (fun j => if j.1 < k then g j else 0) = finSum N (fun j => (if j.1 < k + 1 then g j else 0) - (if s = j then g s else 0)) := by
        apply finSum_congr; intro ⟨jv, jlt⟩; dsimp only
        cases (inferInstance : Decidable (jv < k)) with
        | isTrue hlt =>
          have hlt1 : jv < k + 1 := Nat.le.step hlt
          have hne : s ≠ ⟨jv, jlt⟩ := fun h => by
            have hk0 : k = jv := congrArg Fin.val h; rw [hk0] at hlt; exact Nat.lt_irrefl jv hlt
          rw [if_pos hlt, if_pos hlt1, if_neg hne, sub_zero]
        | isFalse hnlt =>
          cases (inferInstance : Decidable (s = ⟨jv, jlt⟩)) with
          | isTrue hsj =>
            have hlt1 : jv < k + 1 := by
              have hk0 : k = jv := congrArg Fin.val hsj; rw [← hk0]; exact Nat.le.refl
            rw [if_neg hnlt, if_pos hlt1, if_pos hsj, ← hsj, sub_self]
          | isFalse hsj =>
            have hn1 : ¬ (jv < k + 1) := fun h1 =>
              match Nat.lt_or_ge jv k with
              | .inl hlt => hnlt hlt
              | .inr hge => hsj (Fin.ext (Nat.le_antisymm hge (Nat.le_of_lt_succ h1)))
            rw [if_neg hnlt, if_neg hn1, if_neg hsj, sub_self]
      rw [hd, finSum_sub, finSum_ite_eq N s (fun _ => g s), h_sa]
    have hk_nn : ∀ k : Nat, k ≤ N → (0 : F) ≤ finSum N (fun j => if j.1 < k then g j else 0) ∧ (finSum N (fun j => if j.1 < k then g j else 0) = 0 → ∀ j : Fin N, j.1 < k → g j = 0) := fun k => by
      induction k with
      | zero => intro _; rw [(show finSum N (fun j => if j.1 < 0 then g j else 0) = finSum N (fun _ => (0 : F)) by apply finSum_congr; intro j; exact if_neg (Nat.not_lt_zero j.1)), h_zero]; exact ⟨by apply le_refl, fun _ j hj => False.elim (Nat.not_lt_zero j.1 hj)⟩
      | succ k ih =>
        intro hk; rw [h_tr k hk]; have ⟨hS_nn, hS_z⟩ := ih (Nat.le_of_lt hk)
        have h00 : (0 : F) + 0 ≤ finSum N (fun j => if j.1 < k then g j else 0) + g ⟨k, hk⟩ := h_add_le_add hS_nn (hg ⟨k, hk⟩); rw [zero_add] at h00
        refine ⟨h00, fun hab ⟨jv, jlt⟩ hj1 => ?_⟩
        have h1 : (0 : F) + g ⟨k, hk⟩ ≤ finSum N (fun j => if j.1 < k then g j else 0) + g ⟨k, hk⟩ := h_add_le_add hS_nn (le_refl _); rw [zero_add, hab] at h1
        have hgk0 : g ⟨k, hk⟩ = 0 := h_le_antisymm h1 (hg ⟨k, hk⟩); have hS0 : finSum N (fun j => if j.1 < k then g j else 0) = 0 := (by rw [hgk0, h_az] at hab; exact hab)
        cases Nat.lt_or_ge jv k with
        | inl hlt => exact hS_z hS0 ⟨jv, jlt⟩ hlt
        | inr hge =>
          have hEq : (⟨jv, jlt⟩ : Fin N) = ⟨k, hk⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hj1) hge)
          rw [hEq]; exact hgk0
    have ⟨h1, h2⟩ := hk_nn N Nat.le.refl; rw [(show finSum N (fun j => if j.1 < N then g j else 0) = finSum N g by apply finSum_congr; intro j; exact if_pos j.2)] at h1 h2; exact ⟨h1, fun hz j => h2 hz j j.2⟩
  have h_in : ∀ i : Fin N, (0 : F) ≤ finSum N (fun j => G i j * sq (μ i - μ j)) ∧ (finSum N (fun j => G i j * sq (μ i - μ j)) = 0 → ∀ j : Fin N, G i j * sq (μ i - μ j) = 0) := fun i => h_nn _ (fun j => mul_nonneg (hG_nonneg i j) (sq_nonneg (μ i - μ j)))
  have h_out := h_nn (fun i => finSum N (fun j => G i j * sq (μ i - μ j))) (fun i => (h_in i).1); have hD_nn : (0 : F) ≤ D := (by rw [h_id, div_eq_mul_inv]; exact mul_nonneg (mul_nonneg (le_of_lt OrderedField.zero_lt_one) (le_of_lt (inv_pos h2_pos))) h_out.1)
  refine ⟨h_id, hD_nn, Iff.intro (fun hD0 i j => ?_) (fun h0 => (show D = finSum N (fun _ => (0 : F)) by apply finSum_congr; intro i; exact (congrArg (fun x => μ i * x) (show finSum N (fun j => G i j * (μ i - μ j)) = finSum N (fun _ => (0 : F)) by apply finSum_congr; intro j; exact h0 i j)).trans (by rw [h_zero, h_mz])).trans h_zero)⟩
  have hQ0 : Q = 0 := h_Q_2D.trans ((congrArg ((2 : F) * ·) hD0).trans (h_mz 2))
  have ht0 : G i j * sq (μ i - μ j) = 0 := (h_in i).2 (h_out.2 hQ0 i) j; let y : F := G i j * (μ i - μ j)
  have hy2 : y * y = 0 := (by change (G i j * (μ i - μ j)) * (G i j * (μ i - μ j)) = 0; rw [mul_assoc (G i j) (μ i - μ j) (G i j * (μ i - μ j)), ← mul_assoc (μ i - μ j) (G i j) (μ i - μ j), mul_comm (μ i - μ j) (G i j), mul_assoc (G i j) (μ i - μ j) (μ i - μ j)]; change G i j * (G i j * sq (μ i - μ j)) = 0; rw [ht0, h_mz])
  exact Or.elim (OrderedField.lt_trichotomy y 0) (fun hlt => False.elim (mul_ne_zero (fun h => ne_of_gt hlt h.symm) (fun h => ne_of_gt hlt h.symm) hy2)) (fun h => Or.elim h (fun heq => heq) (fun hgt => False.elim (mul_ne_zero (ne_of_gt hgt) (ne_of_gt hgt) hy2)))

end AxiomaticCircuits

namespace AxiomaticCircuits
instance instFinVecAdd {F : Type u} [Add F] {n : Nat} : Add (Fin n → F) := ⟨fun u v i => u i + v i⟩
instance instFinVecSub {F : Type u} [Sub F] {n : Nat} : Sub (Fin n → F) := ⟨fun u v i => u i - v i⟩

/-- Euclidean dot product on `Fin n → F` over an `OrderedField`. -/
def finVecDot {F : Type u} [OrderedField F] {n : Nat} (u v : Fin n → F) : F := finSum n (fun i => u i * v i)

/-- **Lagrange–Binet–Cauchy Double-Sum Identity & Constructive Cauchy–Schwarz Theorem**. -/
theorem finVec_lagrange_double_sum_identity_and_cauchy_schwarz
    {F : Type u} [OrderedField F] {n : Nat} (u v : Fin n → F) :
    (2 : F) * ((finVecDot u u) * (finVecDot v v) - sq (finVecDot u v)) =
      finSum n (fun i => finSum n (fun j => sq (u i * v j - u j * v i))) ∧
    sq (finVecDot u v) ≤ (finVecDot u u) * (finVecDot v v) ∧
    (sq (finVecDot u v) = (finVecDot u u) * (finVecDot v v) ↔
      ∀ i j : Fin n, u i * v j = u j * v i) := by
  have h_two : ∀ x : F, (2 : F) * x = x + x := fun x => by
    show ((1 : F) + (1 : F)) * x = x + x; rw [add_mul, one_mul]
  have h_neg_add : ∀ x y : F, -(x + y) = -x + -y := fun x y => by
    rw [← one_mul (x + y), ← neg_mul, mul_add, neg_mul, neg_mul, one_mul, one_mul]
  have h_four : ∀ a p d q : F, (a + p) + (d + q) = (a + d) + (p + q) := fun a p d q => by
    rw [add_assoc a p (d + q), ← add_assoc p d q, add_comm p d, add_assoc d p q, ← add_assoc a d (p + q)]
  have h_sub_add : ∀ a b : F, (a - b) + b = a := fun a b => by
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  have h_sq_mul : ∀ x y : F, (x * y) * (x * y) = (x * x) * (y * y) := fun x y => by
    rw [mul_assoc x y (x * y), ← mul_assoc y x y, mul_comm y x, mul_assoc x y y, ← mul_assoc x x (y * y)]
  have h_pt : ∀ a b c d : F, sq (a * b - c * d) = (sq a * sq b + sq c * sq d) - (2 : F) * ((a * d) * (c * b)) :=
    fun a b c d => by
      unfold sq
      have h_cross : (a * b) * (c * d) = (a * d) * (c * b) := by
        rw [mul_assoc a b (c * d), mul_comm c d, ← mul_assoc b d c, mul_comm b d, mul_assoc d b c, mul_comm b c, ← mul_assoc a d (c * b)]
      rw [sub_eq_add_neg (a * b) (c * d), mul_add, add_mul, add_mul, neg_mul, mul_neg, neg_mul_neg,
          mul_comm (c * d) (a * b), h_sq_mul a b, h_sq_mul c d, h_cross, add_comm (-((a * d) * (c * b))) ((c * c) * (d * d)),
          h_four ((a * a) * (b * b)) (-((a * d) * (c * b))) ((c * c) * (d * d)) (-((a * d) * (c * b))), ← h_neg_add, ← h_two, ← sub_eq_add_neg]
  have h_inner : ∀ i : Fin n, finSum n (fun j => sq (u i * v j - u j * v i)) =
      (sq (u i) * finVecDot v v + finVecDot u u * sq (v i)) - ((2 : F) * (u i * v i)) * finVecDot u v := fun i => by
    rw [finSum_congr (fun j => by rw [h_pt (u i) (v j) (u j) (v i), ← mul_assoc (2 : F) (u i * v i)]), finSum_sub, finSum_add]
    unfold finVecDot sq
    rw [← finSum_mul_left (u i * u i), ← finSum_mul_right (v i * v i), ← finSum_mul_left ((2 : F) * (u i * v i))]
  have h_lag : (2 : F) * ((finVecDot u u) * (finVecDot v v) - sq (finVecDot u v)) =
      finSum n (fun i => finSum n (fun j => sq (u i * v j - u j * v i))) := by
    rw [finSum_congr h_inner, finSum_sub, finSum_add]; unfold finVecDot sq
    rw [← finSum_mul_right (finSum n (fun j => v j * v j)), ← finSum_mul_left (finSum n (fun j => u j * u j)),
        ← finSum_mul_right (finSum n (fun j => u j * v j)), ← finSum_mul_left (2 : F) n, mul_assoc (2 : F), ← h_two, ← mul_sub]
  have h_in_nn : ∀ i : Fin n, (0 : F) ≤ finSum n (fun j => sq (u i * v j - u j * v i)) :=
    fun i => finSum_nonneg n _ (fun j => sq_nonneg _)
  have h2_pos : (0 : F) < (2 : F) := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have hD_nn : (0 : F) ≤ (finVecDot u u) * (finVecDot v v) - sq (finVecDot u v) := by
    have hm := mul_nonneg (le_of_lt (inv_pos h2_pos)) (h_lag ▸ finSum_nonneg n _ h_in_nn)
    rw [← mul_assoc (inv (2 : F)) (2 : F), inv_mul_cancel (ne_of_gt h2_pos), one_mul] at hm; exact hm
  have h_cs : sq (finVecDot u v) ≤ (finVecDot u u) * (finVecDot v v) := by
    have ha := ord_add_le_add_right hD_nn (sq (finVecDot u v)); rw [zero_add, h_sub_add] at ha; exact ha
  refine ⟨h_lag, h_cs, ⟨fun h_eq i j => ?_, fun hij => ?_⟩⟩
  · have h_not_ne : ¬ (u i * v j - u j * v i ≠ 0) := fun hne => by
      have hp := finSum_pos_of_pos_at n _ h_in_nn i
        (finSum_pos_of_pos_at n _ (fun _ => sq_nonneg _) j (sq_pos_of_ne_zero hne))
      rw [← h_lag, ← h_eq, sub_self, mul_zero] at hp; exact OrderedField.lt_irrefl 0 hp
    cases OrderedField.lt_trichotomy 0 (u i * v j - u j * v i) with
    | inl hp => exact False.elim (h_not_ne (ne_of_gt hp))
    | inr hr => cases hr with
      | inl h0 => rw [← h_sub_add (u i * v j) (u j * v i), h0.symm, zero_add]
      | inr hn => exact False.elim (h_not_ne (fun h => OrderedField.lt_irrefl 0 (h ▸ hn)))
  · have hS0 : finSum n (fun i' => finSum n (fun j' => sq (u i' * v j' - u j' * v i'))) = 0 := by
      rw [finSum_congr (fun i' => by
        rw [finSum_congr (fun j' => by unfold sq; rw [hij i' j', sub_self, mul_zero]), finSum_zero]), finSum_zero]
    have hm : inv (2 : F) * ((2 : F) * ((finVecDot u u) * (finVecDot v v) - sq (finVecDot u v))) = 0 := by
      rw [h_lag, hS0, mul_zero]
    rw [← mul_assoc (inv (2 : F)) (2 : F), inv_mul_cancel (ne_of_gt h2_pos), one_mul] at hm
    exact (by rw [← h_sub_add ((finVecDot u u) * (finVecDot v v)) (sq (finVecDot u v)), hm, zero_add] :
      (finVecDot u u) * (finVecDot v v) = sq (finVecDot u v)).symm

/-- **2×2 Gram Determinant Nonnegativity, Rank-1 Vanishing & Jordan–von Neumann Parallelogram Law**. -/
theorem finVec_gram_matrix_determinant_2x2_and_polarized_parallelogram
    {F : Type u} [OrderedField F] {n : Nat} (u v : Fin n → F) :
    (finVecDot u u) * (finVecDot v v) - sq (finVecDot u v) ≥ 0 ∧
    ((finVecDot u u) * (finVecDot v v) - sq (finVecDot u v) = 0 ↔
      ∀ i j : Fin n, u i * v j = u j * v i) ∧
    finVecDot (u + v) (u + v) + finVecDot (u - v) (u - v) =
      (2 : F) * (finVecDot u u + finVecDot v v) := by
  have h_cs := finVec_lagrange_double_sum_identity_and_cauchy_schwarz u v
  have h_sub_add : ∀ a b : F, (a - b) + b = a := fun a b => by
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  have h_nn : (finVecDot u u) * (finVecDot v v) - sq (finVecDot u v) ≥ 0 := by
    have ha := ord_add_le_add_right h_cs.2.1 (-sq (finVecDot u v))
    rw [add_comm (sq (finVecDot u v)), neg_add_cancel, ← sub_eq_add_neg] at ha; exact ha
  have h_two : ∀ x : F, (2 : F) * x = x + x := fun x => by
    show ((1 : F) + (1 : F)) * x = x + x; rw [add_mul, one_mul]
  have h_neg_add : ∀ x y : F, -(x + y) = -x + -y := fun x y => by
    rw [← one_mul (x + y), ← neg_mul, mul_add, neg_mul, neg_mul, one_mul, one_mul]
  have h_four : ∀ a p d q : F, (a + p) + (d + q) = (a + d) + (p + q) := fun a p d q => by
    rw [add_assoc a p (d + q), ← add_assoc p d q, add_comm p d, add_assoc d p q, ← add_assoc a d (p + q)]
  have h_para_pt : ∀ x y : F, (x + y) * (x + y) + (x - y) * (x - y) = (2 : F) * (x * x + y * y) := fun x y => by
    have hp : (x + y) * (x + y) = (x * x + y * y) + (x * y + y * x) := by
      rw [add_mul, mul_add, mul_add, add_comm (y * x) (y * y), h_four (x * x) (x * y) (y * y) (y * x)]
    have hm : (x - y) * (x - y) = (x * x + y * y) - (x * y + y * x) := by
      rw [sub_eq_add_neg x y, add_mul, mul_add, mul_add, mul_neg, neg_mul, neg_mul_neg,
          add_comm (-(y * x)) (y * y), h_four (x * x) (-(x * y)) (y * y) (-(y * x)), ← h_neg_add, ← sub_eq_add_neg]
    rw [hp, hm, sub_eq_add_neg, add_comm (x * x + y * y) (-(x * y + y * x)),
        ← add_assoc ((x * x + y * y) + (x * y + y * x)) (-(x * y + y * x)) (x * x + y * y),
        add_assoc (x * x + y * y) (x * y + y * x), add_comm (x * y + y * x) (-(x * y + y * x)), neg_add_cancel, add_zero, ← h_two]
  refine ⟨h_nn, ⟨fun h0 => h_cs.2.2.mp (by
      rw [← h_sub_add ((finVecDot u u) * (finVecDot v v)) (sq (finVecDot u v)), h0, zero_add] :
      (finVecDot u u) * (finVecDot v v) = sq (finVecDot u v)).symm,
    fun hij => by rw [h_cs.2.2.mpr hij, sub_self]⟩, ?_⟩
  unfold finVecDot
  change finSum n (fun i => (u i + v i) * (u i + v i)) + finSum n (fun i => (u i - v i) * (u i - v i)) = _
  rw [← finSum_add, finSum_congr (fun i => h_para_pt (u i) (v i)), ← finSum_mul_left (2 : F) n, finSum_add]
end AxiomaticCircuits

namespace AxiomaticCircuits

/-! ## Common-Denominator Rational Sum & Bit-Width Compression (`whnf` Build Acceleration) -/

/-- Canonical `FieldLeanRat` constructor for an integer numerator `num` over a positive
    natural denominator `den` (`0 < den`), executing a single `flGcd` reduction. -/
def ratOfIntOverPosDen (num : Int) (den : Nat) (hPos : 0 < den) : FieldLeanRat :=
  FieldLeanRat.mkRat num den hPos

/-- Common-denominator binary rational sum acceleration: summing numerators in `Int` first
    and reducing once over `den` equals binary `FieldLeanRat` addition (avoiding `den * den`
    cross-multiplication and intermediate `flGcd` reductions in `whnf`). -/
theorem ratSameDenom_fastAdd_eq_ratAdd
    (n1 n2 : Int) (den : Nat) (hPos : 0 < den) :
    ratOfIntOverPosDen (n1 + n2) den hPos =
      ratOfIntOverPosDen n1 den hPos + ratOfIntOverPosDen n2 den hPos := by
  let r1 : FieldLeanRat := FieldLeanRat.mkRat n1 den hPos
  let r2 : FieldLeanRat := FieldLeanRat.mkRat n2 den hPos
  let d0 : Int := Int.ofNat den
  let d1 : Int := Int.ofNat r1.den
  let d2 : Int := Int.ofNat r2.den
  let hPosMul : 0 < r1.den * r2.den :=
    _root_.AxiomaticCircuits.pohS17_nat_mul_pos r1.den_pos r2.den_pos
  have h1 : r1.num * d0 = n1 * d1 := FieldLeanRat.mkRat_cross_mul n1 den hPos
  have h2 : r2.num * d0 = n2 * d2 := FieldLeanRat.mkRat_cross_mul n2 den hPos
  have hden : Int.ofNat (r1.den * r2.den) = d1 * d2 := rfl
  have ht1 : n1 * (d1 * d2) = (r1.num * d2) * d0 := by
    calc n1 * (d1 * d2)
      _ = (n1 * d1) * d2 := (_root_.AxiomaticCircuits.shared_880_cwInt_mul_assoc n1 d1 d2).symm
      _ = (r1.num * d0) * d2 := congrArg (fun x => x * d2) h1.symm
      _ = r1.num * (d0 * d2) := _root_.AxiomaticCircuits.shared_880_cwInt_mul_assoc r1.num d0 d2
      _ = r1.num * (d2 * d0) :=
        congrArg (fun x => r1.num * x) (_root_.AxiomaticCircuits.shared_329_i_mul_comm d0 d2)
      _ = (r1.num * d2) * d0 :=
        (_root_.AxiomaticCircuits.shared_880_cwInt_mul_assoc r1.num d2 d0).symm
  have ht2 : n2 * (d1 * d2) = (r2.num * d1) * d0 := by
    calc n2 * (d1 * d2)
      _ = n2 * (d2 * d1) :=
        congrArg (fun x => n2 * x) (_root_.AxiomaticCircuits.shared_329_i_mul_comm d1 d2)
      _ = (n2 * d2) * d1 := (_root_.AxiomaticCircuits.shared_880_cwInt_mul_assoc n2 d2 d1).symm
      _ = (r2.num * d0) * d1 := congrArg (fun x => x * d1) h2.symm
      _ = r2.num * (d0 * d1) := _root_.AxiomaticCircuits.shared_880_cwInt_mul_assoc r2.num d0 d1
      _ = r2.num * (d1 * d0) :=
        congrArg (fun x => r2.num * x) (_root_.AxiomaticCircuits.shared_329_i_mul_comm d0 d1)
      _ = (r2.num * d1) * d0 :=
        (_root_.AxiomaticCircuits.shared_880_cwInt_mul_assoc r2.num d1 d0).symm
  change FieldLeanRat.mkRat (n1 + n2) den hPos =
    FieldLeanRat.mkRat (r1.num * d2 + r2.num * d1) (r1.den * r2.den) hPosMul
  apply FieldLeanRat.mkRat_eq_mkRat hPos hPosMul
  calc (n1 + n2) * Int.ofNat (r1.den * r2.den)
    _ = (n1 + n2) * (d1 * d2) := congrArg (fun x => (n1 + n2) * x) hden
    _ = n1 * (d1 * d2) + n2 * (d1 * d2) := _root_.FieldLean.Core.uInt_add_mul n1 n2 (d1 * d2)
    _ = (r1.num * d2) * d0 + n2 * (d1 * d2) := congrArg (fun x => x + n2 * (d1 * d2)) ht1
    _ = (r1.num * d2) * d0 + (r2.num * d1) * d0 := congrArg (fun x => (r1.num * d2) * d0 + x) ht2
    _ = (r1.num * d2 + r2.num * d1) * d0 :=
      (_root_.FieldLean.Core.uInt_add_mul (r1.num * d2) (r2.num * d1) d0).symm

/-- Fast homogeneous rational list sum: accumulates `nums.foldl (· + ·) 0` in pure `Int`
    (`O(k)` integer additions) and divides/reduces by `den` once at the very end. -/
def fastHomogeneousRatListSum (nums : List Int) (den : Nat) (hPos : 0 < den) : FieldLeanRat :=
  ratOfIntOverPosDen (nums.foldl (· + ·) (0 : Int)) den hPos

/-- Homogeneous list sum acceleration: `fastHomogeneousRatListSum` (`O(k)` `Int` additions +
    `1` `mkRat` reduction) equals the iterated `FieldLeanRat` sum over the mapped list. -/
theorem ratHomogeneousListSum_eq_iterated_add
    (nums : List Int) (den : Nat) (hPos : 0 < den) :
    fastHomogeneousRatListSum nums den hPos =
      (nums.map (fun n => ratOfIntOverPosDen n den hPos)).foldl (· + ·) (0 : FieldLeanRat) := by
  have hZero : ratOfIntOverPosDen 0 den hPos = (0 : FieldLeanRat) := by
    symm
    apply FieldLeanRat.eq_mkRat_of_cross_mul hPos
    change (0 : Int) * Int.ofNat den = (0 : Int) * Int.ofNat 1
    exact (_root_.AxiomaticCircuits.shared_359_fl_int_zero_mul (Int.ofNat den)).trans
      (_root_.AxiomaticCircuits.shared_359_fl_int_zero_mul (Int.ofNat 1)).symm
  have hFoldl : ∀ (ns : List Int) (acc : Int),
      ratOfIntOverPosDen (ns.foldl (· + ·) acc) den hPos =
        (ns.map (fun n => ratOfIntOverPosDen n den hPos)).foldl (· + ·)
          (ratOfIntOverPosDen acc den hPos) := by
    intro ns
    induction ns with
    | nil => exact fun _ => rfl
    | cons n rest ih =>
      intro acc
      change ratOfIntOverPosDen (rest.foldl (· + ·) (acc + n)) den hPos =
        (rest.map (fun m => ratOfIntOverPosDen m den hPos)).foldl (· + ·)
          (ratOfIntOverPosDen acc den hPos + ratOfIntOverPosDen n den hPos)
      exact (ih (acc + n)).trans
        (congrArg
          (fun z => (rest.map (fun m => ratOfIntOverPosDen m den hPos)).foldl (· + ·) z)
          (ratSameDenom_fastAdd_eq_ratAdd acc n den hPos))
  exact (hFoldl nums (0 : Int)).trans
    (congrArg
      (fun z => (nums.map (fun n => ratOfIntOverPosDen n den hPos)).foldl (· + ·) z)
      hZero)

/-- Right-folded homogeneous list sum corollary: `fastHomogeneousRatListSum` also equals
    the right-folded iterated `FieldLeanRat` sum over the mapped rational list. -/
theorem ratHomogeneousListSum_eq_foldr_add
    (nums : List Int) (den : Nat) (hPos : 0 < den) :
    fastHomogeneousRatListSum nums den hPos =
      (nums.map (fun n => ratOfIntOverPosDen n den hPos)).foldr (· + ·) (0 : FieldLeanRat) := by
  have hShift : ∀ (xs : List FieldLeanRat) (acc : FieldLeanRat),
      xs.foldl (· + ·) acc = acc + xs.foldr (· + ·) (0 : FieldLeanRat) := by
    intro xs
    induction xs with
    | nil => exact fun acc => (instOrderedFieldRat.add_zero acc).symm
    | cons x rest ih =>
      intro acc
      change rest.foldl (· + ·) (acc + x) = acc + (x + rest.foldr (· + ·) (0 : FieldLeanRat))
      exact (ih (acc + x)).trans
        (instOrderedFieldRat.add_assoc acc x (rest.foldr (· + ·) (0 : FieldLeanRat)))
  let mapped : List FieldLeanRat := nums.map (fun n => ratOfIntOverPosDen n den hPos)
  exact (ratHomogeneousListSum_eq_iterated_add nums den hPos).trans
    ((hShift mapped (0 : FieldLeanRat)).trans
      (instOrderedFieldRat.zero_add (mapped.foldr (· + ·) (0 : FieldLeanRat))))

end AxiomaticCircuits
