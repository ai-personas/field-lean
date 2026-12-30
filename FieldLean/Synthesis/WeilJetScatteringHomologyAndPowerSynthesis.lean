import FieldLean.Core.DiracSheafTheory
import FieldLean.Algebra.OrderedAndFiniteFields
import FieldLean.Analysis.QuadraticExtension
import FieldLean.Circuits.PassivityFosterReciprocity
import FieldLean.Circuits.ThreePhaseAndPowerStages
import FieldLean.Circuits.TopolectricAndWaveguides
import FieldLean.Circuits.ChiralFluctuationAndParametric
import FieldLean.Topology.KirchhoffMatrixTreeHomology
import FieldLean.Synthesis.UniversalCoreBridge

set_option autoImplicit false
universe u v

/-!
# Weil 2-Jet Faa di Bruno & Reversion, Chain Homotopy Categories, Effective-Resistance Metric, Redheffer-Foster-Cauer, Clarke-Park, Kurokawa & Manley-Rowe Synthesis

Zero-axiom cross-domain synthesis theorems uniting second-order Weil jet composition, Lagrange
reversion, Newton-Raphson quadratic step annihilation, stationary Hessian covariance, Wheatstone
second-order bridge sensitivity, chain homotopy `UCategory` quotients, two-terminal effective
resistance metric triangle inequality, Redheffer star-product reciprocity & lossless scattering,
Foster-Cauer reactance slope preservation, power-invariant Clarke-Park transforms, Kurokawa
conjugate power matching, Manley-Rowe parametric stability/regenerative dichotomy, and `O(n)`
triangular determinant collapse (`0` axioms).
-/

namespace AxiomaticCircuits
open FieldLean.Core

-- Canonical 2-jet ring structure on UJet2 (transferred from UWeilJetCommRing 2 R via uJet2IsoWeilJet)
def uJet2Add {S : SetoidCarrier} (R : USetoidCommRing S) (a b : UJet2 S.Carrier) : UJet2 S.Carrier :=
  ⟨R.add a.val b.val, R.add a.d1 b.d1, R.add a.d2 b.d2⟩
def uJet2Mul {S : SetoidCarrier} (R : USetoidCommRing S) (a b : UJet2 S.Carrier) : UJet2 S.Carrier :=
  ⟨R.mul a.val b.val, R.add (R.mul a.val b.d1) (R.mul a.d1 b.val),
   R.add (R.mul a.val b.d2) (R.add (R.mul a.d1 b.d1) (R.mul a.d2 b.val))⟩
private abbrev uj2S {S : SetoidCarrier} (R : USetoidCommRing S) := uJet2ToSeries R.zero

def UJet2CommRing {S : SetoidCarrier} (R : USetoidCommRing S) : USetoidCommRing (UJet2Setoid S) :=
  { zero := ⟨R.zero, R.zero, R.zero⟩, one := ⟨R.one, R.zero, R.zero⟩, add := uJet2Add R, mul := uJet2Mul R,
    neg := fun a => ⟨R.neg a.val, R.neg a.d1, R.neg a.d2⟩, sub := fun a b => ⟨R.sub a.val b.val, R.sub a.d1 b.d1, R.sub a.d2 b.d2⟩,
    add_congr := fun ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ => ⟨R.add_congr a0 b0, R.add_congr a1 b1, R.add_congr a2 b2⟩,
    neg_congr := fun ⟨a0, a1, a2⟩ => ⟨R.neg_congr a0, R.neg_congr a1, R.neg_congr a2⟩,
    sub_def := fun a b => ⟨R.sub_def a.val b.val, R.sub_def a.d1 b.d1, R.sub_def a.d2 b.d2⟩,
    add_assoc := fun a b c => ⟨R.add_assoc a.val b.val c.val, R.add_assoc a.d1 b.d1 c.d1, R.add_assoc a.d2 b.d2 c.d2⟩,
    add_comm := fun a b => ⟨R.add_comm a.val b.val, R.add_comm a.d1 b.d1, R.add_comm a.d2 b.d2⟩,
    zero_add := fun a => ⟨R.zero_add a.val, R.zero_add a.d1, R.zero_add a.d2⟩, add_zero := fun a => ⟨R.add_zero a.val, R.add_zero a.d1, R.add_zero a.d2⟩,
    neg_add_cancel := fun a => ⟨R.neg_add_cancel a.val, R.neg_add_cancel a.d1, R.neg_add_cancel a.d2⟩,
    add_neg_cancel := fun a => ⟨R.add_neg_cancel a.val, R.add_neg_cancel a.d1, R.add_neg_cancel a.d2⟩,
    mul_congr := fun ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ => ⟨R.mul_congr a0 b0, R.add_congr (R.mul_congr a0 b1) (R.mul_congr a1 b0),
      R.add_congr (R.mul_congr a0 b2) (R.add_congr (R.mul_congr a1 b1) (R.mul_congr a2 b0))⟩,
    mul_assoc := fun a b c => (uJet2IsoWeilJet (S := S) R.zero).bwd.congr ((UWeilJetCommRing 2 R).mul_assoc (uj2S R a) (uj2S R b) (uj2S R c)),
    mul_comm := fun a b => (uJet2IsoWeilJet (S := S) R.zero).bwd.congr ((UWeilJetCommRing 2 R).mul_comm (uj2S R a) (uj2S R b)),
    one_mul := fun a => (uJet2IsoWeilJet (S := S) R.zero).bwd.congr ((UWeilJetCommRing 2 R).one_mul (uj2S R a)),
    mul_one := fun a => (uJet2IsoWeilJet (S := S) R.zero).bwd.congr ((UWeilJetCommRing 2 R).mul_one (uj2S R a)),
    zero_mul := fun a => (uJet2IsoWeilJet (S := S) R.zero).bwd.congr ((UWeilJetCommRing 2 R).zero_mul (uj2S R a)),
    mul_zero := fun a => (uJet2IsoWeilJet (S := S) R.zero).bwd.congr ((UWeilJetCommRing 2 R).mul_zero (uj2S R a)),
    left_distrib := fun a b c => (uJet2IsoWeilJet (S := S) R.zero).bwd.congr ((UWeilJetCommRing 2 R).left_distrib (uj2S R a) (uj2S R b) (uj2S R c)),
    right_distrib := fun a b c => (uJet2IsoWeilJet (S := S) R.zero).bwd.congr ((UWeilJetCommRing 2 R).right_distrib (uj2S R a) (uj2S R b) (uj2S R c)) }

def uJet2FormalComp {S : SetoidCarrier} (R : USetoidCommRing S) (g f : UJet2 S.Carrier) : UJet2 S.Carrier :=
  ⟨g.val, R.mul g.d1 f.d1, R.add (R.mul g.d1 f.d2) (R.mul g.d2 (R.mul f.d1 f.d1))⟩
def uJet2IdVar {S : SetoidCarrier} (R : USetoidCommRing S) (a : S.Carrier) : UJet2 S.Carrier := ⟨a, R.one, R.zero⟩

private structure UJet2Expr where
  e0 : URingExpr
  e1 : URingExpr
  e2 : URingExpr
private def uj2IdE (v : URingExpr) : UJet2Expr := ⟨v, .one, .zero⟩
private def uj2Var (k : Nat) : UJet2Expr := ⟨.var k, .var (k + 1), .var (k + 2)⟩
private def uj2AddE (a b : UJet2Expr) : UJet2Expr := ⟨.add a.e0 b.e0, .add a.e1 b.e1, .add a.e2 b.e2⟩
private def uj2MulE (a b : UJet2Expr) : UJet2Expr :=
  ⟨.mul a.e0 b.e0, .add (.mul a.e0 b.e1) (.mul a.e1 b.e0), .add (.mul a.e0 b.e2) (.add (.mul a.e1 b.e1) (.mul a.e2 b.e0))⟩
private def uj2CompE (g f : UJet2Expr) : UJet2Expr :=
  ⟨g.e0, .mul g.e1 f.e1, .add (.mul g.e1 f.e2) (.mul g.e2 (.mul f.e1 f.e1))⟩

theorem uJet2_faa_di_bruno_comp_associative_and_unital {S : SetoidCarrier}
    (R : USetoidCommRing S) (h g f : UJet2 S.Carrier) (a : S.Carrier) :
    (∀ {g1 g2 f1 f2 : UJet2 S.Carrier}, (UJet2Setoid S).equiv g1 g2 → (UJet2Setoid S).equiv f1 f2 →
      (UJet2Setoid S).equiv (uJet2FormalComp R g1 f1) (uJet2FormalComp R g2 f2)) ∧
    (UJet2Setoid S).equiv (uJet2FormalComp R (uJet2IdVar R f.val) f) f ∧
    (UJet2Setoid S).equiv (uJet2FormalComp R g (uJet2IdVar R a)) g ∧
    (UJet2Setoid S).equiv (uJet2FormalComp R h (uJet2FormalComp R g f)) (uJet2FormalComp R (uJet2FormalComp R h g) f) :=
  let ρ := uListEnv R.zero [h.val, h.d1, h.d2, g.val, g.d1, g.d2, f.val, f.d1, f.d2, a]
  have hcongr : ∀ {g1 g2 f1 f2 : UJet2 S.Carrier}, (UJet2Setoid S).equiv g1 g2 → (UJet2Setoid S).equiv f1 f2 →
      (UJet2Setoid S).equiv (uJet2FormalComp R g1 f1) (uJet2FormalComp R g2 f2) := fun ⟨hg0, hg1, hg2⟩ ⟨_, hf1, hf2⟩ =>
    ⟨hg0, R.mul_congr hg1 hf1, R.add_congr (R.mul_congr hg1 hf2) (R.mul_congr hg2 (R.mul_congr hf1 hf1))⟩
  let L1 := uj2CompE (uj2IdE (.var 6)) (uj2Var 6)
  have hlid : (UJet2Setoid S).equiv (uJet2FormalComp R (uJet2IdVar R f.val) f) f :=
    ⟨S.refl f.val, uCommRingNorm_decide R ρ L1.e1 (.var 7) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ L1.e2 (.var 8) (rfl : uNormRing _ = uNormRing _)⟩
  let L2 := uj2CompE (uj2Var 3) (uj2IdE (.var 9))
  have hrid : (UJet2Setoid S).equiv (uJet2FormalComp R g (uJet2IdVar R a)) g :=
    ⟨S.refl g.val, uCommRingNorm_decide R ρ L2.e1 (.var 4) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ L2.e2 (.var 5) (rfl : uNormRing _ = uNormRing _)⟩
  let L3 := uj2CompE (uj2Var 0) (uj2CompE (uj2Var 3) (uj2Var 6)); let R3 := uj2CompE (uj2CompE (uj2Var 0) (uj2Var 3)) (uj2Var 6)
  have hassoc : (UJet2Setoid S).equiv (uJet2FormalComp R h (uJet2FormalComp R g f)) (uJet2FormalComp R (uJet2FormalComp R h g) f) :=
    ⟨S.refl h.val, uCommRingNorm_decide R ρ L3.e1 R3.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ L3.e2 R3.e2 (rfl : uNormRing _ = uNormRing _)⟩
  ⟨hcongr, hlid, hrid, hassoc⟩

def uJet2FormalCompOuterHom {S : SetoidCarrier} (R : USetoidCommRing S)
    (f : UJet2 S.Carrier) : URingHom (UJet2CommRing R) (UJet2CommRing R) where
  map := { toFun := fun g => uJet2FormalComp R g f,
           congr := fun ⟨hg0, hg1, hg2⟩ => ⟨hg0, R.mul_congr hg1 (S.refl f.d1),
             R.add_congr (R.mul_congr hg1 (S.refl f.d2)) (R.mul_congr hg2 (S.refl (R.mul f.d1 f.d1)))⟩ }
  map_zero := ⟨S.refl R.zero, R.zero_mul f.d1, S.trans (R.add_congr (R.zero_mul f.d2) (R.zero_mul (R.mul f.d1 f.d1))) (R.add_zero R.zero)⟩
  map_one := ⟨S.refl R.one, R.zero_mul f.d1, S.trans (R.add_congr (R.zero_mul f.d2) (R.zero_mul (R.mul f.d1 f.d1))) (R.add_zero R.zero)⟩
  map_add := fun g1 g2 =>
    let ρ := uListEnv R.zero [g1.val, g1.d1, g1.d2, g2.val, g2.d1, g2.d2, f.val, f.d1, f.d2]
    let L := uj2CompE (uj2AddE (uj2Var 0) (uj2Var 3)) (uj2Var 6); let M := uj2AddE (uj2CompE (uj2Var 0) (uj2Var 6)) (uj2CompE (uj2Var 3) (uj2Var 6))
    ⟨S.refl (R.add g1.val g2.val), uCommRingNorm_decide R ρ L.e1 M.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ L.e2 M.e2 (rfl : uNormRing _ = uNormRing _)⟩
  map_mul := fun g1 g2 =>
    let ρ := uListEnv R.zero [g1.val, g1.d1, g1.d2, g2.val, g2.d1, g2.d2, f.val, f.d1, f.d2]
    let L := uj2CompE (uj2MulE (uj2Var 0) (uj2Var 3)) (uj2Var 6); let M := uj2MulE (uj2CompE (uj2Var 0) (uj2Var 6)) (uj2CompE (uj2Var 3) (uj2Var 6))
    ⟨S.refl (R.mul g1.val g2.val), uCommRingNorm_decide R ρ L.e1 M.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ L.e2 M.e2 (rfl : uNormRing _ = uNormRing _)⟩

theorem uJet2_formalComp_ring_homomorphism_in_outer_argument {S : SetoidCarrier}
    (R : USetoidCommRing S) (f g1 g2 : UJet2 S.Carrier) :
    (∃ φ : URingHom (UJet2CommRing R) (UJet2CommRing R), ∀ g, φ.map.toFun g = uJet2FormalComp R g f) ∧
    (UJet2Setoid S).equiv (uJet2FormalComp R ((UJet2CommRing R).add g1 g2) f) ((UJet2CommRing R).add (uJet2FormalComp R g1 f) (uJet2FormalComp R g2 f)) ∧
    (UJet2Setoid S).equiv (uJet2FormalComp R ((UJet2CommRing R).mul g1 g2) f) ((UJet2CommRing R).mul (uJet2FormalComp R g1 f) (uJet2FormalComp R g2 f)) ∧
    ((UJet2Setoid S).equiv (uJet2FormalComp R (UJet2CommRing R).one f) (UJet2CommRing R).one ∧
     (UJet2Setoid S).equiv (uJet2FormalComp R (UJet2CommRing R).zero f) (UJet2CommRing R).zero ∧
     (UJet2Setoid S).equiv (uJet2FormalComp R ((UJet2CommRing R).neg g1) f) ((UJet2CommRing R).neg (uJet2FormalComp R g1 f))) :=
  let J := UJet2CommRing R; let JS := UJet2Setoid S; let φ := uJet2FormalCompOuterHom R f
  let x := uJet2FormalComp R (J.neg g1) f; let y := uJet2FormalComp R g1 f
  have hsum : JS.equiv (J.add x y) J.zero :=
    JS.trans (JS.symm (φ.map_add (J.neg g1) g1)) (JS.trans (φ.map.congr (J.neg_add_cancel g1)) φ.map_zero)
  have hneg : JS.equiv x (J.neg y) :=
    JS.trans (JS.symm (J.add_zero x)) (JS.trans (J.add_congr (JS.refl x) (JS.symm (J.add_neg_cancel y)))
      (JS.trans (JS.symm (J.add_assoc x y (J.neg y))) (JS.trans (J.add_congr hsum (JS.refl (J.neg y))) (J.zero_add (J.neg y)))))
  ⟨⟨φ, fun _ => rfl⟩, φ.map_add g1 g2, φ.map_mul g1 g2, φ.map_one, φ.map_zero, hneg⟩

end AxiomaticCircuits

namespace AxiomaticCircuits
open FieldLean.Core

/-- **Second-Order Weil-Jet Lagrange Inverse-Function Series Reversion**:
    Over any `R : USetoidCommRing S`, given `f = ⟨b, f1, f2⟩` with `f1 · f1Inv ≈ 1`,
    the compositional inverse 2-jet `g = ⟨a, f1Inv, -(f2 · f1Inv³)⟩` satisfies bilateral reversion:
    `(g.d1 · f.d1, g.d1 · f.d2 + g.d2 · f.d1²) ≈ (1, 0)` and `(f.d1 · g.d1, f.d1 · g.d2 + f.d2 · g.d1²) ≈ (1, 0)`. -/
theorem uJet2_lagrange_inverse_function_reversion.{u32} {S : SetoidCarrier.{u32}}
    (R : USetoidCommRing S) (a b f1 f2 f1Inv : S.Carrier)
    (hf1 : S.equiv (R.mul f1 f1Inv) R.one) :
    let f : UJet2 S.Carrier := ⟨b, f1, f2⟩
    let g : UJet2 S.Carrier := ⟨a, f1Inv, R.neg (R.mul f2 (R.mul f1Inv (R.mul f1Inv f1Inv)))⟩
    (SetoidProd S S).equiv (R.mul g.d1 f.d1, R.add (R.mul g.d1 f.d2) (R.mul g.d2 (R.mul f.d1 f.d1))) (R.one, R.zero) ∧
    (SetoidProd S S).equiv (R.mul f.d1 g.d1, R.add (R.mul f.d1 g.d2) (R.mul f.d2 (R.mul g.d1 g.d1))) (R.one, R.zero) :=
  let f : UJet2 S.Carrier := ⟨b, f1, f2⟩
  let g : UJet2 S.Carrier := ⟨a, f1Inv, R.neg (R.mul f2 (R.mul f1Inv (R.mul f1Inv f1Inv)))⟩
  let ρ := uListEnv R.zero [f1, f1Inv, f2]
  let eUm1 : URingExpr := .sub (.mul (.var 0) (.var 1)) .one
  let eG2 : URingExpr := .neg (.mul (.var 2) (.mul (.var 1) (.mul (.var 1) (.var 1))))
  have hu0 : S.equiv (R.sub (R.mul f1 f1Inv) R.one) R.zero :=
    S.trans (uRing_sub_congr R.toUSetoidRing hf1 (S.refl R.one))
      (S.trans (R.sub_def R.one R.one) (R.add_neg_cancel R.one))
  have hkill : ∀ t c : S.Carrier,
      S.equiv (R.add t (R.mul c (R.sub (R.mul f1 f1Inv) R.one))) t := fun t c =>
    S.trans (R.add_congr (S.refl t) (S.trans (R.mul_congr (S.refl c) hu0) (R.mul_zero c))) (R.add_zero t)
  have hL1 : S.equiv (R.mul g.d1 f.d1) R.one := S.trans (R.mul_comm f1Inv f1) hf1
  have hL2 : S.equiv (R.add (R.mul g.d1 f.d2) (R.mul g.d2 (R.mul f.d1 f.d1))) R.zero :=
    S.trans
      (uCommRingNorm_decide R ρ (.add (.mul (.var 1) (.var 2)) (.mul eG2 (.mul (.var 0) (.var 0))))
        (.add .zero (.mul (.neg (.mul (.mul (.var 1) (.var 2)) (.add (.mul (.var 0) (.var 1)) .one))) eUm1))
        (rfl : uNormRing _ = uNormRing _))
      (hkill R.zero (R.neg (R.mul (R.mul f1Inv f2) (R.add (R.mul f1 f1Inv) R.one))))
  have hR2 : S.equiv (R.add (R.mul f.d1 g.d2) (R.mul f.d2 (R.mul g.d1 g.d1))) R.zero :=
    S.trans
      (uCommRingNorm_decide R ρ (.add (.mul (.var 0) eG2) (.mul (.var 2) (.mul (.var 1) (.var 1))))
        (.add .zero (.mul (.neg (.mul (.var 2) (.mul (.var 1) (.var 1)))) eUm1))
        (rfl : uNormRing _ = uNormRing _))
      (hkill R.zero (R.neg (R.mul f2 (R.mul f1Inv f1Inv))))
  ⟨⟨hL1, hL2⟩, ⟨hf1, hR2⟩⟩

/-- **Weil 2-Jet Newton–Raphson First-Order Error Annihilation & Quadratic Convergence**:
    Around root `r` (`f0 = 0`) with `f(r + δ·ε) = ⟨0, f1·δ, f2·δ²⟩` (`f1 · f1Inv ≈ 1`) and 2-jet unit
    inverse `dfInv` of `f'(r + δ·ε) = ⟨f1, 2·f2·δ, 0⟩` in `UWeilJetCommRing 2 R`, one Newton–Raphson step
    `x_next = (r + δ·ε) - f(r + δ·ε) · dfInv` yields `⟨r, 0, f1Inv · f2 · δ²⟩` (zero `ε¹` error). -/
theorem uJet2_newton_raphson_annihilates_first_order_error.{u32} {S : SetoidCarrier.{u32}}
    (R : USetoidCommRing S) (r δ f1 f2 f1Inv : S.Carrier)
    (hf1 : S.equiv (R.mul f1 f1Inv) R.one) :
    let J2 := UWeilJetCommRing 2 R
    let x : UJet2 S.Carrier := ⟨r, δ, R.zero⟩
    let fJet : UJet2 S.Carrier := ⟨R.zero, R.mul f1 δ, R.mul f2 (R.mul δ δ)⟩
    let dfJet : UJet2 S.Carrier := ⟨f1, R.mul (R.add R.one R.one) (R.mul f2 δ), R.zero⟩
    let dfInv : UJet2 S.Carrier := ⟨f1Inv, R.neg (R.mul dfJet.d1 (R.mul f1Inv f1Inv)),
      R.mul (R.mul dfJet.d1 dfJet.d1) (R.mul f1Inv (R.mul f1Inv f1Inv))⟩
    let xNext : UJet2 S.Carrier :=
      uSeriesToJet2 (J2.sub (uJet2ToSeries R.zero x)
        (J2.mul (uJet2ToSeries R.zero fJet) (uJet2ToSeries R.zero dfInv)))
    (UJet2Setoid S).equiv
      (uSeriesToJet2 (J2.mul (uJet2ToSeries R.zero dfJet) (uJet2ToSeries R.zero dfInv)))
      ⟨R.one, R.zero, R.zero⟩ ∧
    (UJet2Setoid S).equiv xNext ⟨r, R.zero, R.mul f1Inv (R.mul f2 (R.mul δ δ))⟩ :=
  let J2 := UWeilJetCommRing 2 R
  let fJet : UJet2 S.Carrier := ⟨R.zero, R.mul f1 δ, R.mul f2 (R.mul δ δ)⟩
  let dfJet : UJet2 S.Carrier := ⟨f1, R.mul (R.add R.one R.one) (R.mul f2 δ), R.zero⟩
  let dfInv : UJet2 S.Carrier := ⟨f1Inv, R.neg (R.mul dfJet.d1 (R.mul f1Inv f1Inv)),
    R.mul (R.mul dfJet.d1 dfJet.d1) (R.mul f1Inv (R.mul f1Inv f1Inv))⟩
  let prodInv := uSeriesToJet2 (J2.mul (uJet2ToSeries R.zero dfJet) (uJet2ToSeries R.zero dfInv))
  let xNext := uSeriesToJet2 (J2.sub (uJet2ToSeries R.zero ⟨r, δ, R.zero⟩)
    (J2.mul (uJet2ToSeries R.zero fJet) (uJet2ToSeries R.zero dfInv)))
  let ρ := uListEnv R.zero [f1, f1Inv, f2, r, δ]
  let eUm1 : URingExpr := .sub (.mul (.var 0) (.var 1)) .one
  let eDf1 : URingExpr := .mul (.add .one .one) (.mul (.var 2) (.var 4))
  let eDfInv1 : URingExpr := .neg (.mul eDf1 (.mul (.var 1) (.var 1)))
  let eDfInv2 : URingExpr := .mul (.mul eDf1 eDf1) (.mul (.var 1) (.mul (.var 1) (.var 1)))
  let quadErr := R.mul f1Inv (R.mul f2 (R.mul δ δ))
  let eQuad : URingExpr := .mul (.var 1) (.mul (.var 2) (.mul (.var 4) (.var 4)))
  have hu0 : S.equiv (R.sub (R.mul f1 f1Inv) R.one) R.zero :=
    S.trans (uRing_sub_congr R.toUSetoidRing hf1 (S.refl R.one))
      (S.trans (R.sub_def R.one R.one) (R.add_neg_cancel R.one))
  have hkill : ∀ t c : S.Carrier,
      S.equiv (R.add t (R.mul c (R.sub (R.mul f1 f1Inv) R.one))) t := fun t c =>
    S.trans (R.add_congr (S.refl t) (S.trans (R.mul_congr (S.refl c) hu0) (R.mul_zero c))) (R.add_zero t)
  have hInv1 : S.equiv prodInv.d1 R.zero :=
    S.trans
      (uCommRingNorm_decide R ρ (.add (.mul (.var 0) eDfInv1) (.mul eDf1 (.var 1)))
        (.add .zero (.mul (.neg (.mul eDf1 (.var 1))) eUm1)) (rfl : uNormRing _ = uNormRing _))
      (hkill R.zero (R.neg (R.mul dfJet.d1 f1Inv)))
  have hInv2 : S.equiv prodInv.d2 R.zero :=
    S.trans
      (uCommRingNorm_decide R ρ (.add (.mul (.var 0) eDfInv2) (.add (.mul eDf1 eDfInv1) (.mul .zero (.var 1))))
        (.add .zero (.mul (.mul (.mul eDf1 eDf1) (.mul (.var 1) (.var 1))) eUm1)) (rfl : uNormRing _ = uNormRing _))
      (hkill R.zero (R.mul (R.mul dfJet.d1 dfJet.d1) (R.mul f1Inv f1Inv)))
  have hNR0 : S.equiv xNext.val r :=
    uCommRingNorm_decide R ρ (.sub (.var 3) (.mul .zero (.var 1))) (.var 3) (rfl : uNormRing _ = uNormRing _)
  have hNR1 : S.equiv xNext.d1 R.zero :=
    S.trans
      (uCommRingNorm_decide R ρ (.sub (.var 4) (.add (.mul .zero eDfInv1) (.mul (.mul (.var 0) (.var 4)) (.var 1))))
        (.add .zero (.mul (.neg (.var 4)) eUm1)) (rfl : uNormRing _ = uNormRing _))
      (hkill R.zero (R.neg δ))
  have hNR2 : S.equiv xNext.d2 quadErr :=
    S.trans
      (uCommRingNorm_decide R ρ (.sub .zero (.add (.mul .zero eDfInv2)
        (.add (.mul (.mul (.var 0) (.var 4)) eDfInv1) (.mul (.mul (.var 2) (.mul (.var 4) (.var 4))) (.var 1)))))
        (.add eQuad (.mul (.mul (.add .one .one) eQuad) eUm1)) (rfl : uNormRing _ = uNormRing _))
      (hkill quadErr (R.mul (R.add R.one R.one) quadErr))
  ⟨⟨hf1, hInv1, hInv2⟩, ⟨hNR0, hNR1, hNR2⟩⟩

end AxiomaticCircuits

namespace AxiomaticCircuits
open FieldLean.Core

/-- At a first-order stationary point (`f.d1 ≈ 0`), the 2-jet pullback `uJet2FormalComp R f φ` remains
    stationary and its Hessian transforms tensorially as `f.d2 · φ.d1²`, independent of `φ.d2`. -/
theorem uJet2_stationary_point_hessian_diffeomorphism_covariance
    {S : SetoidCarrier} (R : USetoidCommRing S) (f φ : UJet2 S.Carrier) (h_stat : S.equiv f.d1 R.zero) :
    S.equiv (uJet2FormalComp R f φ).val f.val ∧
    S.equiv (uJet2FormalComp R f φ).d1 R.zero ∧
    S.equiv (uJet2FormalComp R f φ).d2 (R.mul f.d2 (R.mul φ.d1 φ.d1)) ∧
    (∀ ψ : UJet2 S.Carrier, S.equiv φ.d1 ψ.d1 →
      S.equiv (uJet2FormalComp R f φ).d2 (uJet2FormalComp R f ψ).d2) := by
  have hd2_of : ∀ ω : UJet2 S.Carrier,
      S.equiv (uJet2FormalComp R f ω).d2 (R.mul f.d2 (R.mul ω.d1 ω.d1)) := fun ω =>
    S.trans (R.add_congr (S.trans (R.mul_congr h_stat (S.refl ω.d2)) (R.zero_mul ω.d2))
      (S.refl (R.mul f.d2 (R.mul ω.d1 ω.d1)))) (R.zero_add (R.mul f.d2 (R.mul ω.d1 ω.d1)))
  exact ⟨S.refl f.val, S.trans (R.mul_congr h_stat (S.refl φ.d1)) (R.zero_mul φ.d1), hd2_of φ,
    fun ψ hφψ => S.trans (hd2_of φ)
      (S.trans (R.mul_congr (S.refl f.d2) (R.mul_congr hφψ hφψ)) (S.symm (hd2_of ψ)))⟩

def uJet2BridgeAdd {K : Type _} [NonOrderedField K] (x y : UJet2 K) : UJet2 K := ⟨x.val + y.val, x.d1 + y.d1, x.d2 + y.d2⟩
def uJet2BridgeSub {K : Type _} [NonOrderedField K] (x y : UJet2 K) : UJet2 K := ⟨x.val - y.val, x.d1 - y.d1, x.d2 - y.d2⟩
def uJet2BridgeMul {K : Type _} [NonOrderedField K] (x y : UJet2 K) : UJet2 K :=
  ⟨x.val * y.val, x.val * y.d1 + x.d1 * y.val, (x.val * y.d2 + x.d1 * y.d1) + x.d2 * y.val⟩
def uJet2BridgeInv {K : Type _} [NonOrderedField K] (y : UJet2 K) : UJet2 K :=
  ⟨(1 : K) / y.val, (-y.d1) / sq y.val, (sq y.d1 - y.val * y.d2) / (y.val * sq y.val)⟩
def uJet2BridgeDiv {K : Type _} [NonOrderedField K] (x y : UJet2 K) : UJet2 K := uJet2BridgeMul x (uJet2BridgeInv y)
/-- 4-arm Wheatstone bridge differential output `V_exc · (Z₂/(Z₁ + Z₂) - Z₄/(Z₃ + Z₄))`. -/
def uJet2WheatstoneDiff {K : Type _} [NonOrderedField K] (v z1 z2 z3 z4 : UJet2 K) : UJet2 K :=
  uJet2BridgeMul v (uJet2BridgeSub (uJet2BridgeDiv z2 (uJet2BridgeAdd z1 z2)) (uJet2BridgeDiv z4 (uJet2BridgeAdd z3 z4)))

/-- Symmetric 4-arm push-pull Wheatstone bridge yields `V_diff = ⟨0, V_exc, 0⟩` (exact zero `ε²`
    distortion), whereas a 2-active-arm half-bridge has nonzero `ε²` curvature `-V_exc / 4`. -/
theorem uJet2_wheatstone_balanced_bridge_second_order_sensitivity
    {K : Type _} [NonOrderedField K] (v_exc r0 : K) (hr0 : r0 ≠ 0) (h2 : (1 : K) + 1 ≠ 0) :
    uJet2WheatstoneDiff ⟨v_exc, 0, 0⟩ ⟨r0, -r0, 0⟩ ⟨r0, r0, 0⟩ ⟨r0, r0, 0⟩ ⟨r0, -r0, 0⟩ = ⟨0, v_exc, 0⟩ ∧
    (uJet2WheatstoneDiff ⟨v_exc, 0, 0⟩ ⟨r0, 0, 0⟩ ⟨r0, r0, 0⟩ ⟨r0, r0, 0⟩ ⟨r0, 0, 0⟩).d2 =
      (-v_exc) / (((1 : K) + 1) * ((1 : K) + 1)) ∧
    (v_exc ≠ 0 → (uJet2WheatstoneDiff ⟨v_exc, 0, 0⟩ ⟨r0, 0, 0⟩ ⟨r0, r0, 0⟩ ⟨r0, r0, 0⟩ ⟨r0, 0, 0⟩).d2 ≠ 0) := by
  let R := nonOrderedFieldToUCommRing K
  have hw0 : r0 + r0 ≠ 0 := by
    have heq : ((1 : K) + 1) * r0 = r0 + r0 := by u_ring R [r0] (1 + 1) * r0 = r0 + r0
    have hm : ((1 : K) + 1) * r0 ≠ 0 := NonOrderedField.mul_ne_zero h2 hr0; rw [heq] at hm; exact hm
  have hw0_sq : sq (r0 + r0) ≠ 0 := NonOrderedField.mul_ne_zero hw0 hw0
  have h_bridge : ∀ a b : K,
      uJet2WheatstoneDiff ⟨v_exc, 0, 0⟩ ⟨r0, b, 0⟩ ⟨r0, a, 0⟩ ⟨r0, a, 0⟩ ⟨r0, b, 0⟩ =
      ⟨0, v_exc * ((a - b) * ((1 : K) / (r0 + r0))), v_exc * ((a - b) * ((-(a + b)) / sq (r0 + r0)))⟩ := by
    intro a b
    have h00 : (0 : K) + 0 = 0 := by u_ring R [r0] 0 + 0 = 0
    have hL : uJet2BridgeAdd ⟨r0, b, 0⟩ ⟨r0, a, 0⟩ = ⟨r0 + r0, a + b, 0⟩ :=
      UJet2.ext rfl (by change b + a = a + b; u_ring R [a, b] b + a = a + b) h00
    have hR : uJet2BridgeAdd ⟨r0, a, 0⟩ ⟨r0, b, 0⟩ = ⟨r0 + r0, a + b, 0⟩ := UJet2.ext rfl rfl h00
    unfold uJet2WheatstoneDiff uJet2BridgeDiv; rw [hL, hR]
    let i0 : K := (1 : K) / (r0 + r0)
    let i1 : K := (-(a + b)) / sq (r0 + r0)
    let i2 : K := (sq (a + b) - (r0 + r0) * 0) / ((r0 + r0) * sq (r0 + r0))
    apply UJet2.ext
    · change v_exc * (r0 * i0 - r0 * i0) = 0; u_ring R [v_exc, r0, i0] v_exc * (r0 * i0 - r0 * i0) = 0
    · change v_exc * ((r0 * i1 + a * i0) - (r0 * i1 + b * i0)) + 0 * (r0 * i0 - r0 * i0) = v_exc * ((a - b) * i0)
      u_ring R [v_exc, r0, a, b, i0, i1]
        v_exc * ((r0 * i1 + a * i0) - (r0 * i1 + b * i0)) + 0 * (r0 * i0 - r0 * i0) = v_exc * ((a - b) * i0)
    · change (v_exc * (((r0 * i2 + a * i1) + 0 * i0) - ((r0 * i2 + b * i1) + 0 * i0)) +
        0 * ((r0 * i1 + a * i0) - (r0 * i1 + b * i0))) + 0 * (r0 * i0 - r0 * i0) = v_exc * ((a - b) * i1)
      u_ring R [v_exc, r0, a, b, i0, i1, i2]
        (v_exc * (((r0 * i2 + a * i1) + 0 * i0) - ((r0 * i2 + b * i1) + 0 * i0)) +
        0 * ((r0 * i1 + a * i0) - (r0 * i1 + b * i0))) + 0 * (r0 * i0 - r0 * i0) = v_exc * ((a - b) * i1)
  have h_full : uJet2WheatstoneDiff ⟨v_exc, 0, 0⟩ ⟨r0, -r0, 0⟩ ⟨r0, r0, 0⟩ ⟨r0, r0, 0⟩ ⟨r0, -r0, 0⟩ = ⟨0, v_exc, 0⟩ := by
    rw [h_bridge r0 (-r0)]
    let q0 : K := (1 : K) / (r0 + r0)
    let q1 : K := (-(r0 + (-r0))) / sq (r0 + r0)
    have hq0 : (r0 + r0) * q0 = 1 := NonOrderedField.mul_div_cancel_left 1 hw0
    have hq1 : ((r0 + r0) * (r0 + r0)) * q1 = -(r0 + (-r0)) := NonOrderedField.mul_div_cancel_left (-(r0 + (-r0))) hw0_sq
    apply UJet2.ext
    · rfl
    · change v_exc * ((r0 - (-r0)) * q0) = v_exc
      have h1 : v_exc * ((r0 - (-r0)) * q0) = v_exc * ((r0 + r0) * q0) := by
        u_ring R [v_exc, r0, q0] v_exc * ((r0 - (-r0)) * q0) = v_exc * ((r0 + r0) * q0)
      rw [h1, hq0]; u_ring R [v_exc] v_exc * 1 = v_exc
    · change v_exc * ((r0 - (-r0)) * q1) = 0; apply NonOrderedField.eq_of_mul_left_cancel hw0
      have h1 : (r0 + r0) * (v_exc * ((r0 - (-r0)) * q1)) = v_exc * (((r0 + r0) * (r0 + r0)) * q1) := by
        u_ring R [v_exc, r0, q1] (r0 + r0) * (v_exc * ((r0 - (-r0)) * q1)) = v_exc * (((r0 + r0) * (r0 + r0)) * q1)
      rw [h1, hq1]; u_ring R [v_exc, r0] v_exc * (-(r0 + (-r0))) = (r0 + r0) * 0
  let y1 : K := (-(r0 + 0)) / sq (r0 + r0)
  have hy1 : ((r0 + r0) * (r0 + r0)) * y1 = -(r0 + 0) := NonOrderedField.mul_div_cancel_left (-(r0 + 0)) hw0_sq
  have hd2_half : (uJet2WheatstoneDiff ⟨v_exc, 0, 0⟩ ⟨r0, 0, 0⟩ ⟨r0, r0, 0⟩ ⟨r0, r0, 0⟩ ⟨r0, 0, 0⟩).d2 =
      v_exc * ((r0 - 0) * y1) := congrArg UJet2.d2 (h_bridge r0 0)
  have h_four_d2 : (((1 : K) + 1) * ((1 : K) + 1)) * (v_exc * ((r0 - 0) * y1)) = -v_exc := by
    apply NonOrderedField.eq_of_mul_left_cancel (NonOrderedField.mul_ne_zero hr0 hr0)
    have hp : (r0 * r0) * ((((1 : K) + 1) * ((1 : K) + 1)) * (v_exc * ((r0 - 0) * y1))) =
        (v_exc * r0) * (((r0 + r0) * (r0 + r0)) * y1) := by
      u_ring R [r0, v_exc, y1] (r0 * r0) * (((1 + 1) * (1 + 1)) * (v_exc * ((r0 - 0) * y1))) =
        (v_exc * r0) * (((r0 + r0) * (r0 + r0)) * y1)
    rw [hp, hy1]; u_ring R [r0, v_exc] (v_exc * r0) * (-(r0 + 0)) = (r0 * r0) * (-v_exc)
  let four : K := ((1 : K) + 1) * ((1 : K) + 1)
  have h4 : four ≠ 0 := NonOrderedField.mul_ne_zero h2 h2
  refine ⟨h_full, hd2_half.trans (NonOrderedField.eq_of_mul_left_cancel h4
    (h_four_d2.trans (NonOrderedField.mul_div_cancel_left (-v_exc) h4).symm)), fun hv hd2_zero => ?_⟩
  rw [hd2_half] at hd2_zero
  have h0 : -v_exc = four * 0 := h_four_d2.symm.trans (congrArg (fun x => four * x) hd2_zero)
  have hv1 : v_exc = -(-v_exc) := by u_ring R [v_exc] v_exc = -(-v_exc)
  have hv2 : -(four * 0) = (0 : K) := by u_ring R [four] -(four * 0) = 0
  exact hv (hv1.trans ((congrArg (fun x => -x) h0).trans hv2))

end AxiomaticCircuits

namespace AxiomaticCircuits.CwKirchhoffHodge

/-- Setoid chain-homotopy relation (`f ≃ g`) on `RingChainMap CR C D` (`0` axioms). -/
def RingChainHomotopic {R : Type u} (CR : smc_CommRingCore R) {C D : RingChainComplex CR}
    (f g : RingChainMap CR C D) : Prop := ∃ _ : RingChainHomotopy CR f g, True

private def ringChainHomotopyOfEq {R : Type u} (CR : smc_CommRingCore R) {C D : RingChainComplex CR}
    {f g : RingChainMap CR C D} (hEq : ∀ (k : Nat) (x : Fin (C.dim k) → R), VecEq (f.f k x) (g.f k x)) :
    RingChainHomotopy CR f g :=
  have h0 : ∀ {a b : R}, a = b → CR.sub a b = CR.zero := fun {_ b} h =>
    (congrArg (fun u => CR.sub u b) h).trans ((CR.sub_def b b).trans (CR.add_neg_cancel b))
  { s := fun _ _ => ringVecZero CR, s_congr := fun _ {_ _} _ _ => rfl, s_zero := fun _ _ => rfl,
    htpy_zero := fun x i => (h0 (hEq 0 x i)).trans (((D.d_linear 0).map_zero i).symm),
    htpy_succ := fun k x i => ((h0 (hEq (k + 1) x i)).trans (((D.d_linear (k + 1)).map_zero i).symm)).trans
      (CR.add_zero (D.d (k + 1) (ringVecZero CR) i)).symm }

private def ringChainHomotopyAdd {R : Type u} (CR : smc_CommRingCore R) {C D : RingChainComplex CR}
    {f g h : RingChainMap CR C D} (H1 : RingChainHomotopy CR f g) (H2 : RingChainHomotopy CR g h) :
    RingChainHomotopy CR f h :=
  have hAddC : ∀ {a1 a2 b1 b2 : R}, a1 = a2 → b1 = b2 → CR.add a1 b1 = CR.add a2 b2 := fun h1 h2 => by rw [h1, h2]
  have hSub : ∀ a b c : R, CR.sub a c = CR.add (CR.sub a b) (CR.sub b c) := fun a b c => by
    rw [CR.sub_def a b, CR.sub_def b c, CR.add_assoc a, ← CR.add_assoc (CR.neg b),
        CR.neg_add_cancel b, CR.zero_add, ← CR.sub_def a c]
  have hMid : ∀ u1 v1 u2 v2 : R, CR.add (CR.add u1 v1) (CR.add u2 v2) = CR.add (CR.add u1 u2) (CR.add v1 v2) :=
    fun u1 v1 u2 v2 => by rw [CR.add_assoc u1 v1, ← CR.add_assoc v1 u2, CR.add_comm v1 u2, CR.add_assoc u2 v1, ← CR.add_assoc u1 u2]
  { s := fun k x => ringVecAdd CR (H1.s k x) (H2.s k x),
    s_congr := fun k {_ _} hxy i => hAddC (H1.s_congr k hxy i) (H2.s_congr k hxy i),
    s_zero := fun k i => (hAddC (H1.s_zero k i) (H2.s_zero k i)).trans (CR.add_zero CR.zero),
    htpy_zero := fun x i => ((hSub _ _ _).trans (hAddC (H1.htpy_zero x i) (H2.htpy_zero x i))).trans
      (((D.d_linear 0).map_add (H1.s 0 x) (H2.s 0 x) i).symm),
    htpy_succ := fun k x i => (((hSub _ _ _).trans (hAddC (H1.htpy_succ k x i) (H2.htpy_succ k x i))).trans
      (hMid _ _ _ _)).trans (hAddC (((D.d_linear (k + 1)).map_add (H1.s (k + 1) x) (H2.s (k + 1) x) i).symm) rfl) }

/-- `RingChainHomotopic CR` is an equivalence relation (`0`, `-H`, `H1 + H2`) on `RingChainMap CR C D`. -/
theorem ringChainHomotopy_equiv_refl_symm_trans {R : Type u} (CR : smc_CommRingCore R) (C D : RingChainComplex CR) :
    (∀ f : RingChainMap CR C D, RingChainHomotopic CR f f) ∧
    (∀ {f g : RingChainMap CR C D}, RingChainHomotopic CR f g → RingChainHomotopic CR g f) ∧
    (∀ {f g h : RingChainMap CR C D}, RingChainHomotopic CR f g → RingChainHomotopic CR g h → RingChainHomotopic CR f h) :=
  have hUniq : ∀ p q : R, CR.add p q = CR.zero → q = CR.neg p := fun p q hpq =>
    ((CR.zero_add q).symm.trans (congrArg (fun u => CR.add u q) (CR.neg_add_cancel p).symm)).trans
      ((CR.add_assoc (CR.neg p) p q).trans ((congrArg (CR.add (CR.neg p)) hpq).trans (CR.add_zero _)))
  have hNeg0 : CR.neg CR.zero = CR.zero := (hUniq CR.zero CR.zero (CR.zero_add CR.zero)).symm
  have hSubN : ∀ a b : R, CR.sub b a = CR.neg (CR.sub a b) := fun a b => hUniq (CR.sub a b) (CR.sub b a) (by
    rw [CR.sub_def a b, CR.sub_def b a, CR.add_assoc a, ← CR.add_assoc (CR.neg b),
        CR.neg_add_cancel b, CR.zero_add, CR.add_neg_cancel a])
  have hNegA : ∀ u v : R, CR.neg (CR.add u v) = CR.add (CR.neg u) (CR.neg v) := fun u v =>
    (hUniq (CR.add u v) (CR.add (CR.neg u) (CR.neg v)) (by
      rw [CR.add_comm u v, CR.add_assoc v, ← CR.add_assoc u, CR.add_neg_cancel u, CR.zero_add, CR.add_neg_cancel v])).symm
  ⟨fun _ => ⟨ringChainHomotopyOfEq CR (fun _ _ _ => rfl), True.intro⟩,
   fun {f g} ⟨H, _⟩ => ⟨{
     s := fun k x => ringVecNeg CR (H.s k x),
     s_congr := fun k {_ _} hxy i => congrArg CR.neg (H.s_congr k hxy i),
     s_zero := fun k i => (congrArg CR.neg (H.s_zero k i)).trans hNeg0,
     htpy_zero := fun x i => ((hSubN (f.f 0 x i) (g.f 0 x i)).trans
       (congrArg CR.neg (H.htpy_zero x i))).trans (((D.d_linear 0).map_neg (H.s 0 x) i).symm),
     htpy_succ := fun k x i => (((hSubN (f.f (k + 1) x i) (g.f (k + 1) x i)).trans
       (congrArg CR.neg (H.htpy_succ k x i))).trans (hNegA _ _)).trans
       (congrArg (fun w => CR.add w (CR.neg (H.s k (C.d k x) i)))
         (((D.d_linear (k + 1)).map_neg (H.s (k + 1) x) i).symm)) }, True.intro⟩,
   fun {_ _ _} ⟨H1, _⟩ ⟨H2, _⟩ => ⟨ringChainHomotopyAdd CR H1 H2, True.intro⟩⟩

private def ringChainHomotopyHorizComp {R : Type u} (CR : smc_CommRingCore R)
    {A B E : RingChainComplex CR} {f1 f2 : RingChainMap CR A B} {g1 g2 : RingChainMap CR B E}
    (Hf : RingChainHomotopy CR f1 f2) (Hg : RingChainHomotopy CR g1 g2) :
    RingChainHomotopy CR (RingChainMap.comp CR g1 f1) (RingChainMap.comp CR g2 f2) :=
  let hL : RingChainHomotopy CR (RingChainMap.comp CR g1 f1) (RingChainMap.comp CR g1 f2) :=
    { s := fun k x => g1.f (k + 1) (Hf.s k x),
      s_congr := fun k {_ _} hxy i => (g1.f_linear (k + 1)).congr (Hf.s_congr k hxy) i,
      s_zero := fun k i => ((g1.f_linear (k + 1)).congr (Hf.s_zero k) i).trans ((g1.f_linear (k + 1)).map_zero i),
      htpy_zero := fun x i => (((g1.f_linear 0).map_sub (f1.f 0 x) (f2.f 0 x) i).symm.trans
        ((g1.f_linear 0).congr (Hf.htpy_zero x) i)).trans (g1.comm 0 (Hf.s 0 x) i),
      htpy_succ := fun k x i =>
        ((((g1.f_linear (k + 1)).map_sub (f1.f (k + 1) x) (f2.f (k + 1) x) i).symm.trans
          ((g1.f_linear (k + 1)).congr (Hf.htpy_succ k x) i)).trans
          ((g1.f_linear (k + 1)).map_add (B.d (k + 1) (Hf.s (k + 1) x)) (Hf.s k (A.d k x)) i)).trans
          (congrArg (fun u => CR.add u (g1.f (k + 1) (Hf.s k (A.d k x)) i)) (g1.comm (k + 1) (Hf.s (k + 1) x) i)) }
  let hR : RingChainHomotopy CR (RingChainMap.comp CR g1 f2) (RingChainMap.comp CR g2 f2) :=
    { s := fun k x => Hg.s k (f2.f k x),
      s_congr := fun k {_ _} hxy i => Hg.s_congr k ((f2.f_linear k).congr hxy) i,
      s_zero := fun k i => (Hg.s_congr k (f2.f_linear k).map_zero i).trans (Hg.s_zero k i),
      htpy_zero := fun x i => Hg.htpy_zero (f2.f 0 x) i,
      htpy_succ := fun k x i => (Hg.htpy_succ k (f2.f (k + 1) x) i).trans
        (congrArg (CR.add (E.d (k + 1) (Hg.s (k + 1) (f2.f (k + 1) x)) i)) (Hg.s_congr k (fun j => (f2.comm k x j).symm) i)) }
  ringChainHomotopyAdd CR hL hR

/-- Setoid chain-homotopy category `K(Mod_R)` of `RingChainComplex CR` modulo `RingChainHomotopic CR`. -/
def ringChainHomotopyUCat {R : Type u} (CR : smc_CommRingCore R) : FieldLean.Core.UCategory.{u, u} (RingChainComplex CR) where
  Hom := fun C D => RingChainMap CR C D
  equiv := fun f g => RingChainHomotopic CR f g
  id := fun C => RingChainMap.id CR C
  comp := fun f g => RingChainMap.comp CR g f
  equiv_refl := fun {A B} f => (ringChainHomotopy_equiv_refl_symm_trans CR A B).1 f
  equiv_symm := fun {A B _ _} h => (ringChainHomotopy_equiv_refl_symm_trans CR A B).2.1 h
  equiv_trans := fun {A B _ _ _} h1 h2 => (ringChainHomotopy_equiv_refl_symm_trans CR A B).2.2 h1 h2
  comp_congr := fun {_ _ _ _ _ _ _} ⟨Hf, _⟩ ⟨Hg, _⟩ => ⟨ringChainHomotopyHorizComp CR Hf Hg, True.intro⟩
  id_comp := fun {_ _} _ => ⟨ringChainHomotopyOfEq CR (fun _ _ _ => rfl), True.intro⟩
  comp_id := fun {_ _} _ => ⟨ringChainHomotopyOfEq CR (fun _ _ _ => rfl), True.intro⟩
  assoc := fun {_ _ _ _} _ _ _ => ⟨ringChainHomotopyOfEq CR (fun _ _ _ => rfl), True.intro⟩

/-- Left/right whiskering, `g1 ∘ H_f + H_g ∘ f2` congruence, and `ringChainHomotopyUCat CR` isomorphism law. -/
theorem ringChainHomotopy_whiskering_and_homotopy_category {R : Type u} (CR : smc_CommRingCore R) :
    (∀ {A B E : RingChainComplex CR} {f1 f2 : RingChainMap CR A B} (g : RingChainMap CR B E),
      RingChainHomotopic CR f1 f2 → RingChainHomotopic CR (RingChainMap.comp CR g f1) (RingChainMap.comp CR g f2)) ∧
    (∀ {A B E : RingChainComplex CR} {g1 g2 : RingChainMap CR B E} (f : RingChainMap CR A B),
      RingChainHomotopic CR g1 g2 → RingChainHomotopic CR (RingChainMap.comp CR g1 f) (RingChainMap.comp CR g2 f)) ∧
    (∀ {A B E : RingChainComplex CR} {f1 f2 : RingChainMap CR A B} {g1 g2 : RingChainMap CR B E}
      (Hf : RingChainHomotopy CR f1 f2) (Hg : RingChainHomotopy CR g1 g2),
      ∃ H : RingChainHomotopy CR (RingChainMap.comp CR g1 f1) (RingChainMap.comp CR g2 f2),
        ∀ (k : Nat) (x : Fin (A.dim k) → R), VecEq (H.s k x) (ringVecAdd CR (g1.f (k + 1) (Hf.s k x)) (Hg.s k (f2.f k x)))) ∧
    (∀ {A B : RingChainComplex CR} (e : RingChainHomotopyEquiv CR A B),
      (ringChainHomotopyUCat CR).equiv ((ringChainHomotopyUCat CR).comp e.toMap e.invMap) ((ringChainHomotopyUCat CR).id A) ∧
      (ringChainHomotopyUCat CR).equiv ((ringChainHomotopyUCat CR).comp e.invMap e.toMap) ((ringChainHomotopyUCat CR).id B)) :=
  ⟨fun {_ _ _ _ _} g hf => (ringChainHomotopyUCat CR).comp_congr hf ((ringChainHomotopyUCat CR).equiv_refl g),
   fun {_ _ _ _ _} f hg => (ringChainHomotopyUCat CR).comp_congr ((ringChainHomotopyUCat CR).equiv_refl f) hg,
   fun {_ _ _ _ _ _ _} Hf Hg => ⟨ringChainHomotopyHorizComp CR Hf Hg, fun _ _ _ => rfl⟩,
   fun {_ _} e => ⟨⟨e.left_htpy, True.intro⟩, ⟨e.right_htpy, True.intro⟩⟩⟩

end AxiomaticCircuits.CwKirchhoffHodge

namespace AxiomaticCircuits.CwKirchhoffHodge

/-- Nonnegativity and metric separation (`R_eff(u, v) = 0 ↔ u = v`) of two-terminal effective
    resistance on any conductance network with symmetric positive-definite grounded Laplacian. -/
theorem twoTerminalEffectiveResistance_nonneg_and_zero_iff_eq
    {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F)
    (hSpd : IsSymPosDef n (groundedLaplacian G g)) (u v : Fin (n + 1)) :
    (0 : F) ≤ twoTerminalEffectiveResistance G g u v ∧
    (twoTerminalEffectiveResistance G g u v = 0 ↔ u = v) := by
  let L := groundedLaplacian G g
  let rhs : Fin n → F := fun i =>
    (if castSuccFin i = u then (1 : F) else 0) - (if castSuccFin i = v then (1 : F) else 0)
  let x := kronSolve n L rhs
  have hLx : VecEq (matVecOp L x) rhs := (kronSolve_spec_and_unique n L hSpd rhs).1
  have hInd : ∀ w : Fin (n + 1),
      finSum n (fun i => x i * (if castSuccFin i = w then (1 : F) else 0)) = extendVec x 0 w := fun w => by
    cases lt_or_eq_of_lt_succ w.isLt with
    | inl hlt =>
      let k : Fin n := ⟨w.val, hlt⟩
      rw [(fin_eq_of_val_eq rfl : w = castSuccFin k), extendVec_castSucc]
      refine (finSum_congr (fun i => ?_)).trans (finSum_ite_eq n k x)
      cases (inferInstance : Decidable (k = i)) with
      | isTrue h => rw [if_pos (congrArg castSuccFin h.symm), if_pos h, mul_one]
      | isFalse h => rw [if_neg (fun (c : castSuccFin i = castSuccFin k) => h (fin_eq_of_val_eq (congrArg Fin.val c).symm)), if_neg h, mul_zero]
    | inr heq =>
      rw [(fin_eq_of_val_eq heq : w = lastFin n), extendVec_last]
      exact (finSum_congr (fun i => by
        rw [if_neg (fun h => nat_ne_of_lt i.isLt (congrArg Fin.val h)), mul_zero])).trans (finSum_zero n)
  have hEqQuad : twoTerminalEffectiveResistance G g u v = quadFormMat n L x := by
    change extendVec x 0 u - extendVec x 0 v = finSum n (fun i => x i * matVecOp L x i)
    rw [← hInd u, ← hInd v, ← finSum_sub]; exact finSum_congr (fun i => by rw [← mul_sub (x i), hLx i])
  have hZOfNP : ¬ ((0 : F) < quadFormMat n L x) → ∀ i : Fin n, x i = 0 := fun hNP i => by
    cases OrderedField.lt_trichotomy (x i) 0 with
    | inl hlt =>
      exact False.elim (hNP (hSpd.quad_pos x ⟨i, fun h => OrderedField.lt_irrefl (0 : F) (by rw [h] at hlt; exact hlt)⟩))
    | inr hr => cases hr with
      | inl heq => exact heq
      | inr hgt => exact False.elim (hNP (hSpd.quad_pos x ⟨i, ne_of_gt hgt⟩))
  refine ⟨?_, ⟨fun h0 => ?_, fun hEq => by rw [hEq]; exact twoTerminalEffectiveResistance_self G g v⟩⟩
  · rw [hEqQuad]; cases OrderedField.lt_trichotomy 0 (quadFormMat n L x) with
    | inl hp => exact le_of_lt hp
    | inr hr => cases hr with
      | inl heq => rw [← heq]; exact le_refl 0
      | inr hn =>
        have hZ := hZOfNP (fun hp => OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hp hn))
        have hQ0 : quadFormMat n L x = 0 :=
          (finSum_congr (fun i => by rw [hZ i, zero_mul])).trans (finSum_zero n)
        rw [hQ0] at hn; exact False.elim (OrderedField.lt_irrefl (0 : F) hn)
  · have hZ : ∀ i : Fin n, x i = 0 := hZOfNP (by rw [← hEqQuad, h0]; exact OrderedField.lt_irrefl (0 : F))
    have hEI : ∀ i : Fin n,
        (if castSuccFin i = u then (1 : F) else 0) = if castSuccFin i = v then 1 else 0 :=
      fun i => sub_eq_zero_iff.mp ((hLx i).symm.trans (((matVecOp_isLinear L).congr hZ i).trans
        ((matVecOp_isLinear L).map_zero i)))
    have hNo : ∀ (a b : Fin (n + 1)), a ≠ b → a.val < n →
        (∀ i : Fin n, (if castSuccFin i = a then (1 : F) else 0) = if castSuccFin i = b then 1 else 0) → False :=
      fun a b hab ha hE => by
        have h1 := hE ⟨a.val, ha⟩; have hia : castSuccFin ⟨a.val, ha⟩ = a := fin_eq_of_val_eq rfl
        rw [if_pos hia, if_neg (fun h => hab (hia.symm.trans h))] at h1
        have hlt : (0 : F) < (1 : F) := OrderedField.zero_lt_one; rw [h1] at hlt; exact OrderedField.lt_irrefl (0 : F) hlt
    cases (inferInstance : Decidable (u = v)) with
    | isTrue h => exact h
    | isFalse hne => cases lt_or_eq_of_lt_succ u.isLt with
      | inl hu => exact False.elim (hNo u v hne hu hEI)
      | inr hu => cases lt_or_eq_of_lt_succ v.isLt with
        | inl hv => exact False.elim (hNo v u (fun h => hne h.symm) hv (fun i => (hEI i).symm))
        | inr hv => exact False.elim (hne ((fin_eq_of_val_eq hu : u = lastFin n).trans
            (fin_eq_of_val_eq hv : v = lastFin n).symm))

/-- Metric triangle inequality `R_eff(u, w) ≤ R_eff(u, v) + R_eff(v, w)` for two-terminal
    effective resistance on any nonnegative conductance network with SPD grounded Laplacian. -/
theorem twoTerminalEffectiveResistance_triangle_inequality
    {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) (g : Fin E → F) (hg : ∀ e : Fin E, (0 : F) ≤ g e)
    (hSpd : IsSymPosDef n (groundedLaplacian G g)) (u v w : Fin (n + 1)) :
    twoTerminalEffectiveResistance G g u w ≤
      twoTerminalEffectiveResistance G g u v + twoTerminalEffectiveResistance G g v w := by
  let L := groundedLaplacian G g
  let rhs (a b : Fin (n + 1)) (i : Fin n) : F :=
    (if castSuccFin i = a then (1 : F) else 0) - (if castSuccFin i = b then (1 : F) else 0)
  let sol (a b : Fin (n + 1)) : Fin n → F := kronSolve n L (rhs a b)
  let pot (a b : Fin (n + 1)) : Fin (n + 1) → F := extendVec (sol a b) 0
  have hShift : ∀ A B c : F, (A - c) - (B - c) = A - B := fun A B c => by
    rw [sub_eq_add_neg (A - c) (B - c), neg_sub, sub_add_sub_cancel]
  have hSubCancelL : ∀ A B : F, (A - B) - A = -B := fun A B => by
    rw [sub_eq_add_neg (A - B) A, sub_eq_add_neg A B, add_comm A (-B),
        add_assoc (-B) A (-A), add_neg_cancel A, add_zero]
  have hLeOfSub : ∀ {a b : F}, (0 : F) ≤ b - a → a ≤ b := fun {a b} h => by
    cases (le_iff_lt_or_eq 0 (b - a)).mp h with
    | inl hlt =>
      have h1 := OrderedField.add_lt_add_left hlt a
      rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1; exact le_of_lt h1
    | inr heq => rw [(sub_eq_zero_iff.mp heq.symm).symm]; exact le_refl b
  have hBasis : ∀ (q : Fin n → F) (z : Fin (n + 1)),
      finSum n (fun i => q i * groundedBasisPot i z) = extendVec q 0 z := fun q z => by
    cases lt_or_eq_of_lt_succ z.isLt with
    | inl hlt =>
      let k : Fin n := ⟨z.val, hlt⟩
      rw [(fin_eq_of_val_eq rfl : z = castSuccFin k), extendVec_castSucc]
      refine (finSum_congr (fun i => ?_)).trans (finSum_ite_eq n k q)
      unfold groundedBasisPot; rw [extendVec_castSucc]
      cases (inferInstance : Decidable (k = i)) with
      | isTrue h => rw [if_pos h, if_pos h, mul_one]
      | isFalse h => rw [if_neg h, if_neg h, mul_zero]
    | inr heq =>
      rw [(fin_eq_of_val_eq heq : z = lastFin n), extendVec_last]
      exact (finSum_congr (fun i => by
        unfold groundedBasisPot; rw [extendVec_last, mul_zero])).trans (finSum_zero n)
  have hBp : ∀ (i : Fin n) (z : Fin (n + 1)),
      (if castSuccFin i = z then (1 : F) else 0) = groundedBasisPot i z := fun i z => by
    unfold groundedBasisPot; cases lt_or_eq_of_lt_succ z.isLt with
    | inl hlt =>
      let k : Fin n := ⟨z.val, hlt⟩
      rw [(fin_eq_of_val_eq rfl : z = castSuccFin k), extendVec_castSucc]
      cases (inferInstance : Decidable (k = i)) with
      | isTrue h => rw [if_pos (congrArg castSuccFin h.symm), if_pos h]
      | isFalse h => rw [if_neg (fun (c : castSuccFin i = castSuccFin k) => h (fin_eq_of_val_eq (congrArg Fin.val c).symm)), if_neg h]
    | inr heq =>
      rw [(fin_eq_of_val_eq heq : z = lastFin n), extendVec_last,
          if_neg (fun h => nat_ne_of_lt i.isLt (congrArg Fin.val h))]
  have hCob : ∀ (q : Fin n → F) (e : Fin E),
      coboundary G (extendVec q 0) e = finSum n (fun i => q i * coboundary G (groundedBasisPot i) e) :=
    fun q e => by
      unfold coboundary; rw [← hBasis q (G.src e), ← hBasis q (G.dst e), ← finSum_sub]
      exact finSum_congr (fun i => (mul_sub (q i) _ _).symm)
  have hBilin : ∀ (y1 y2 : Fin n → F), finSum n (fun i => y1 i * matVecOp L y2 i) =
      finSum E (fun e => g e * (coboundary G (extendVec y1 0) e * coboundary G (extendVec y2 0) e)) :=
    fun y1 y2 => by
      unfold matVecOp L groundedLaplacian weightedEdgeInner
      have hL : finSum n (fun i => y1 i * finSum n (fun j =>
            finSum E (fun e => g e * (coboundary G (groundedBasisPot i) e *
              coboundary G (groundedBasisPot j) e)) * y2 j)) =
          finSum n (fun i => finSum n (fun j => finSum E (fun e =>
            y1 i * ((g e * (coboundary G (groundedBasisPot i) e *
              coboundary G (groundedBasisPot j) e)) * y2 j)))) :=
        finSum_congr (fun i => (mul_finSum n (y1 i) _).trans (finSum_congr (fun j => by
          rw [finSum_mul_right (y2 j) E, mul_finSum E (y1 i)])))
      have hR : finSum E (fun e => g e * (coboundary G (extendVec y1 0) e * coboundary G (extendVec y2 0) e)) =
          finSum n (fun i => finSum n (fun j => finSum E (fun e =>
            g e * ((y1 i * coboundary G (groundedBasisPot i) e) *
              (y2 j * coboundary G (groundedBasisPot j) e))))) := by
        refine (finSum_congr (fun e => ?_)).trans ((finSum_comm E n _).trans
          (finSum_congr (fun i => finSum_comm E n _)))
        rw [hCob y1 e, hCob y2 e, finSum_mul_right _ n, mul_finSum n (g e)]
        exact finSum_congr (fun i => by
          rw [mul_finSum n (y1 i * coboundary G (groundedBasisPot i) e), mul_finSum n (g e)])
      rw [hL, hR]
      refine finSum_congr (fun i => finSum_congr (fun j => finSum_congr (fun e => ?_)))
      let Bi : F := coboundary G (groundedBasisPot i) e
      let Bj : F := coboundary G (groundedBasisPot j) e
      change y1 i * ((g e * (Bi * Bj)) * y2 j) = g e * ((y1 i * Bi) * (y2 j * Bj))
      calc y1 i * ((g e * (Bi * Bj)) * y2 j)
        _ = y1 i * (y2 j * (g e * (Bi * Bj))) := by rw [mul_comm (g e * (Bi * Bj)) (y2 j)]
        _ = (y1 i * y2 j) * (g e * (Bi * Bj)) := (mul_assoc (y1 i) (y2 j) (g e * (Bi * Bj))).symm
        _ = ((y1 i * y2 j) * g e) * (Bi * Bj) := (mul_assoc (y1 i * y2 j) (g e) (Bi * Bj)).symm
        _ = (g e * (y1 i * y2 j)) * (Bi * Bj) := by rw [mul_comm (y1 i * y2 j) (g e)]
        _ = g e * ((y1 i * y2 j) * (Bi * Bj)) := mul_assoc (g e) (y1 i * y2 j) (Bi * Bj)
        _ = g e * ((y1 i * Bi) * (y2 j * Bj)) := congrArg (g e * ·) (mul_mul_mul_comm (y1 i) (y2 j) Bi Bj)
  have hMask : ∀ (m : Nat) (f : Fin m → F) (c : F),
      ∃ mask : Fin m → Bool, ∀ z : Fin m,
        (mask z = true → (0 : F) < f z - c) ∧ (mask z = false → (0 : F) ≤ c - f z) := by
    intro m; induction m with
    | zero => exact fun _ _ => ⟨(fun i => nomatch i), (fun z => nomatch z)⟩
    | succ m ih =>
      intro f c; rcases ih (fun j => f (castSuccFin j)) c with ⟨m0, hm0⟩
      cases OrderedField.lt_trichotomy 0 (f (lastFin m) - c) with
      | inl hpos =>
        refine ⟨extendMask m0 true, fun z => ?_⟩; cases lt_or_eq_of_lt_succ z.isLt with
        | inl hlt => rw [(fin_eq_of_val_eq rfl : z = castSuccFin ⟨z.val, hlt⟩), extendMask_castSucc]; exact hm0 _
        | inr heq =>
          rw [(fin_eq_of_val_eq heq : z = lastFin m), extendMask_last]
          exact ⟨fun _ => hpos, fun h => Bool.noConfusion h⟩
      | inr hr =>
        have hnn : (0 : F) ≤ c - f (lastFin m) := by
          rw [← neg_sub (f (lastFin m)) c]; cases hr with
          | inl heq => rw [← heq, neg_zero]; exact le_refl 0
          | inr hneg => exact le_of_lt (neg_pos_of_neg hneg)
        refine ⟨extendMask m0 false, fun z => ?_⟩; cases lt_or_eq_of_lt_succ z.isLt with
        | inl hlt => rw [(fin_eq_of_val_eq rfl : z = castSuccFin ⟨z.val, hlt⟩), extendMask_castSucc]; exact hm0 _
        | inr heq =>
          rw [(fin_eq_of_val_eq heq : z = lastFin m), extendMask_last]
          exact ⟨fun h => Bool.noConfusion h, fun _ => hnn⟩
  have hMax : ∀ a b z : Fin (n + 1), (0 : F) ≤ pot a b a - pot a b z := fun a b z => by
    let φ := pot a b
    rcases hMask (n + 1) φ (φ a) with ⟨mask, hm⟩
    let ψ : Fin (n + 1) → F := fun p => match mask p with | true => φ p - φ a | false => 0
    have hPsi : ∀ p : Fin (n + 1),
        (ψ p = 0 ∧ (0 : F) ≤ φ a - φ p) ∨ (ψ p = φ p - φ a ∧ (0 : F) < φ p - φ a) :=
      fun p => by
        cases hmp : mask p with
        | false => exact Or.inl ⟨by dsimp [ψ]; rw [hmp], (hm p).2 hmp⟩
        | true => exact Or.inr ⟨by dsimp [ψ]; rw [hmp], (hm p).1 hmp⟩
    have hPsiA : ψ a = 0 := by
      cases hPsi a with
      | inl h => exact h.1
      | inr h => have hp := h.2; rw [sub_self] at hp; exact False.elim (OrderedField.lt_irrefl (0 : F) hp)
    have hPsiB : (0 : F) ≤ ψ b := by
      cases hPsi b with | inl h => rw [h.1]; exact le_refl 0 | inr h => rw [h.1]; exact le_of_lt h.2
    have hEdge : ∀ e : Fin E, (0 : F) ≤ coboundary G ψ e * (coboundary G φ e - coboundary G ψ e) := fun e => by
      let u0 := G.src e; let v0 := G.dst e
      have hCφ : coboundary G φ e = (φ u0 - φ a) - (φ v0 - φ a) := (hShift (φ u0) (φ v0) (φ a)).symm
      rw [hCφ]; unfold coboundary
      change (0 : F) ≤ (ψ u0 - ψ v0) * (((φ u0 - φ a) - (φ v0 - φ a)) - (ψ u0 - ψ v0))
      cases hPsi u0 with
      | inl hu => cases hPsi v0 with
        | inl hv => rw [hu.1, hv.1, sub_self, zero_mul]; exact le_refl 0
        | inr hv =>
          rw [hu.1, hv.1, hShift (φ u0 - φ a) 0 (φ v0 - φ a), sub_zero (φ u0 - φ a)]
          have h1 : (0 : F) - (φ v0 - φ a) = -(φ v0 - φ a) := by rw [sub_eq_add_neg 0, zero_add]
          rw [h1, ← neg_sub (φ a) (φ u0), neg_mul_neg]; exact mul_nonneg (le_of_lt hv.2) hu.2
      | inr hu => cases hPsi v0 with
        | inl hv =>
          rw [hu.1, hv.1, sub_zero (φ u0 - φ a), hSubCancelL (φ u0 - φ a) (φ v0 - φ a), neg_sub]
          exact mul_nonneg (le_of_lt hu.2) hv.2
        | inr hv => rw [hu.1, hv.1, sub_self ((φ u0 - φ a) - (φ v0 - φ a)), mul_zero]; exact le_refl 0
    let y : Fin n → F := fun i => ψ (castSuccFin i) - ψ (lastFin n)
    have hExtY : ∀ p : Fin (n + 1), extendVec y 0 p = ψ p - ψ (lastFin n) := fun p => by
      cases lt_or_eq_of_lt_succ p.isLt with
      | inl hlt => rw [(fin_eq_of_val_eq rfl : p = castSuccFin ⟨p.val, hlt⟩), extendVec_castSucc]
      | inr heq => rw [(fin_eq_of_val_eq heq : p = lastFin n), extendVec_last, sub_self]
    have hCobY : ∀ e : Fin E, coboundary G (extendVec y 0) e = coboundary G ψ e := fun e => by
      unfold coboundary; rw [hExtY (G.src e), hExtY (G.dst e)]; exact hShift _ _ _
    have hYX : finSum n (fun i => y i * matVecOp L (sol a b) i) = (0 : F) - ψ b := by
      calc finSum n (fun i => y i * matVecOp L (sol a b) i)
          = finSum n (fun i => y i * groundedBasisPot i a) - finSum n (fun i => y i * groundedBasisPot i b) := by
            rw [← finSum_sub]; refine finSum_congr (fun i => ?_)
            have hLi : matVecOp L (sol a b) i =
                (if castSuccFin i = a then (1 : F) else 0) - (if castSuccFin i = b then (1 : F) else 0) :=
              (kronSolve_spec_and_unique n L hSpd (rhs a b)).1 i
            rw [hLi, hBp i a, hBp i b, mul_sub]
        _ = (0 : F) - ψ b := by rw [hBasis y a, hBasis y b, hExtY a, hExtY b, hShift, hPsiA]
    have hDiff : ((0 : F) - ψ b) - quadFormMat n L y =
        finSum E (fun e => g e * (coboundary G ψ e * (coboundary G φ e - coboundary G ψ e))) := by
      rw [← hYX]; unfold quadFormMat; rw [hBilin y (sol a b), hBilin y y, ← finSum_sub]
      exact finSum_congr (fun e => by rw [hCobY e, ← mul_sub (g e), ← mul_sub (coboundary G ψ e)])
    have hDiffNN : (0 : F) ≤ ((0 : F) - ψ b) - quadFormMat n L y := by
      rw [hDiff]; exact finSum_nonneg E _ (fun e => mul_nonneg (hg e) (hEdge e))
    have hNegQ : (0 : F) ≤ (0 : F) - quadFormMat n L y := by
      have hSum := add_nonneg hPsiB hDiffNN
      have hSimp : ψ b + (((0 : F) - ψ b) - quadFormMat n L y) = (0 : F) - quadFormMat n L y := by
        rw [sub_eq_add_neg ((0 : F) - ψ b) (quadFormMat n L y),
            ← add_assoc (ψ b) ((0 : F) - ψ b) (-(quadFormMat n L y)),
            add_comm (ψ b) ((0 : F) - ψ b), sub_add_cancel (0 : F) (ψ b), ← sub_eq_add_neg]
      rw [hSimp] at hSum; exact hSum
    have hQLe0 : quadFormMat n L y ≤ 0 := hLeOfSub hNegQ
    have hNotPos : ¬ ((0 : F) < quadFormMat n L y) := fun hp => by
      cases (le_iff_lt_or_eq _ 0).mp hQLe0 with
      | inl hlt => exact OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hp hlt)
      | inr heq => rw [heq] at hp; exact OrderedField.lt_irrefl (0 : F) hp
    have hY0 : ∀ i : Fin n, y i = 0 := fun i => by
      cases OrderedField.lt_trichotomy (y i) 0 with
      | inl hlt =>
        exact False.elim (hNotPos (hSpd.quad_pos y ⟨i, fun h => OrderedField.lt_irrefl (0 : F) (by rw [h] at hlt; exact hlt)⟩))
      | inr hr => cases hr with
        | inl heq => exact heq
        | inr hgt => exact False.elim (hNotPos (hSpd.quad_pos y ⟨i, ne_of_gt hgt⟩))
    have hConst : ∀ p : Fin (n + 1), ψ p = ψ (lastFin n) := fun p => by
      apply sub_eq_zero_iff.mp; rw [← hExtY p]
      cases lt_or_eq_of_lt_succ p.isLt with
      | inl hlt => rw [(fin_eq_of_val_eq rfl : p = castSuccFin ⟨p.val, hlt⟩), extendVec_castSucc]; exact hY0 _
      | inr heq => rw [(fin_eq_of_val_eq heq : p = lastFin n), extendVec_last]
    have hPsiZ : ψ z = 0 := (hConst z).trans ((hConst a).symm.trans hPsiA)
    cases hPsi z with
    | inl h => exact h.2
    | inr h => have hp := h.2; rw [← h.1, hPsiZ] at hp; exact False.elim (OrderedField.lt_irrefl (0 : F) hp)
  have hSolAdd : VecEq (vecAdd (sol v u) (sol u w)) (sol v w) := by
    refine (kronSolve_spec_and_unique n L hSpd (rhs v w)).2 (vecAdd (sol v u) (sol u w)) (fun i => ?_)
    calc matVecOp L (vecAdd (sol v u) (sol u w)) i
        = matVecOp L (sol v u) i + matVecOp L (sol u w) i := (matVecOp_isLinear L).map_add _ _ i
      _ = rhs v u i + rhs u w i := by
          rw [(kronSolve_spec_and_unique n L hSpd (rhs v u)).1 i,
              (kronSolve_spec_and_unique n L hSpd (rhs u w)).1 i]
      _ = rhs v w i := sub_add_sub_cancel _ _ _
  have hPotAdd : ∀ z : Fin (n + 1), pot v u z + pot u w z = pot v w z := fun z => by
    change extendVec (sol v u) 0 z + extendVec (sol u w) 0 z = extendVec (sol v w) 0 z
    cases lt_or_eq_of_lt_succ z.isLt with
    | inl hlt =>
      let k : Fin n := ⟨z.val, hlt⟩
      rw [(fin_eq_of_val_eq rfl : z = castSuccFin k),
          extendVec_castSucc, extendVec_castSucc, extendVec_castSucc]; exact hSolAdd k
    | inr heq =>
      rw [(fin_eq_of_val_eq heq : z = lastFin n),
          extendVec_last, extendVec_last, extendVec_last, add_zero]
  have hId : twoTerminalEffectiveResistance G g v u + twoTerminalEffectiveResistance G g v w =
      ((pot v u v - pot v u w) + (pot v w v - pot v w u)) +
        twoTerminalEffectiveResistance G g u w := by
    change (pot v u v - pot v u u) + (pot v w v - pot v w w) =
      ((pot v u v - pot v u w) + (pot v w v - pot v w u)) + (pot u w u - pot u w w)
    rw [← sub_add_sub_cancel (pot v u v) (pot v u w) (pot v u u),
        ← sub_add_sub_cancel (pot v w v) (pot v w u) (pot v w w), add_add_add_comm]
    refine congrArg (((pot v u v - pot v u w) + (pot v w v - pot v w u)) + ·) ?_
    rw [← hPotAdd u, ← hPotAdd w,
        ← sub_add_sub_comm (pot v u u) (pot v u w) (pot u w u) (pot u w w),
        ← add_assoc (pot v u w - pot v u u), sub_add_sub_cancel, sub_self (pot v u w), zero_add]
  rw [twoTerminalEffectiveResistance_symm G g hSpd u v]
  apply hLeOfSub; rw [hId, add_sub_cancel]
  exact add_nonneg (hMax v u w) (hMax v w u)

end AxiomaticCircuits.CwKirchhoffHodge

namespace AxiomaticCircuits

/-- Redheffer `2×2` star-product scattering cascade `A ⋆ B` across non-resonant loop `1 - A.s22 * B.s11`. -/
def redhefferStarCascade {K : Type _} [NonOrderedField K] (A B : FieldLean.Core.UScatter2Port K) : FieldLean.Core.UScatter2Port K where
  s11 := A.s11 + ((A.s21 * B.s11) * A.s12) / (1 - A.s22 * B.s11)
  s12 := (A.s12 * B.s12) / (1 - A.s22 * B.s11)
  s21 := (A.s21 * B.s21) / (1 - A.s22 * B.s11)
  s22 := B.s22 + ((A.s22 * B.s21) * B.s12) / (1 - A.s22 * B.s11)

/-- `2×2` scalar scattering determinant `det(S)` and associated `2×2` wave-transfer determinant `det(T(S))`. -/
def redhefferScatterDet {K : Type _} [NonOrderedField K] (S : FieldLean.Core.UScatter2Port K) : K :=
  NonOrderedField.det2x2 S.s11 S.s12 S.s21 S.s22

def redhefferWaveTransferDet {K : Type _} [NonOrderedField K] (S : FieldLean.Core.UScatter2Port K) : K :=
  NonOrderedField.det2x2 (-redhefferScatterDet S / S.s21) (S.s11 / S.s21) (-S.s22 / S.s21) (1 / S.s21)

/-- Lossless orthogonal `2×2` scattering 2-port (`Sᵀ S = I₂`: unit column power norms and orthogonal columns). -/
structure IsLosslessOrthogonalScatter2Port {F : Type _} [OrderedField F] (S : FieldLean.Core.UScatter2Port F) : Prop where
  col1_lossless : S.s11 * S.s11 + S.s21 * S.s21 = 1
  col2_lossless : S.s12 * S.s12 + S.s22 * S.s22 = 1
  cols_orthogonal : S.s11 * S.s12 + S.s21 * S.s22 = 0

open NonOrderedField in
/-- Redheffer `2×2` star cascade preserves Lorentz reciprocity and factors wave-transfer determinants. -/
theorem redheffer_reciprocal_cascade_preserves_reciprocity_and_determinant
    {K : Type _} [NonOrderedField K] (A B : FieldLean.Core.UScatter2Port K) (hD : 1 - A.s22 * B.s11 ≠ 0) :
    (A.s12 = A.s21 → B.s12 = B.s21 → (redhefferStarCascade A B).s12 = (redhefferStarCascade A B).s21) ∧
    redhefferScatterDet (redhefferStarCascade A B) = (A.s11 * B.s22 - redhefferScatterDet A * redhefferScatterDet B) / (1 - A.s22 * B.s11) ∧
    (A.s21 ≠ 0 → redhefferWaveTransferDet A = A.s12 / A.s21) ∧
    (A.s21 ≠ 0 → B.s21 ≠ 0 → redhefferWaveTransferDet (redhefferStarCascade A B) = redhefferWaveTransferDet A * redhefferWaveTransferDet B) := by
  have hRecip : A.s12 = A.s21 → B.s12 = B.s21 → (redhefferStarCascade A B).s12 = (redhefferStarCascade A B).s21 :=
    fun hA12 hB12 => by change (A.s12 * B.s12) / _ = (A.s21 * B.s21) / _; rw [hA12, hB12]
  have hProj : ∀ M : FieldLean.Core.UScatter2Port K, det2x2 (-redhefferScatterDet M) M.s11 (-M.s22) 1 = M.s12 * M.s21 :=
    fun M => by change (-redhefferScatterDet M) * 1 - M.s11 * (-M.s22) = _; rw [mul_one_lit, mul_neg, sub_def, neg_neg]; change -(M.s11 * M.s22 - M.s12 * M.s21) + _ = _; rw [neg_sub, sub_add_cancel]
  have hS11 : (1 - A.s22 * B.s11) * (redhefferStarCascade A B).s11 = (-redhefferScatterDet A) * B.s11 + A.s11 * 1 := by
    change (1 - A.s22 * B.s11) * (A.s11 + ((A.s21 * B.s11) * A.s12) / (1 - A.s22 * B.s11)) = (-(A.s11 * A.s22 - A.s12 * A.s21)) * B.s11 + A.s11 * 1
    rw [mul_add, mul_div_cancel_left _ hD, sub_mul, one_mul_lit, neg_sub, sub_mul, mul_one_lit, mul_comm (A.s22 * B.s11) A.s11, ← mul_assoc A.s11 A.s22 B.s11, mul_comm (A.s21 * B.s11) A.s12, mul_comm A.s21 B.s11, mul_comm B.s11 A.s21, ← mul_assoc A.s12 A.s21 B.s11, sub_def A.s11, sub_def ((A.s12 * A.s21) * B.s11), add_assoc, add_comm (-((A.s11 * A.s22) * B.s11)), ← add_assoc, add_comm A.s11, add_assoc, add_comm A.s11, ← add_assoc]
  have hS22 : (-A.s22) * (-redhefferScatterDet B) + 1 * (-B.s22) = -((1 - A.s22 * B.s11) * (redhefferStarCascade A B).s22) := by
    change (-A.s22) * (-(B.s11 * B.s22 - B.s12 * B.s21)) + 1 * (-B.s22) = -((1 - A.s22 * B.s11) * (B.s22 + ((A.s22 * B.s21) * B.s12) / (1 - A.s22 * B.s11)))
    rw [mul_add, mul_div_cancel_left _ hD, neg_mul_neg, one_mul_lit, sub_mul, one_mul_lit, mul_sub, mul_assoc A.s22 B.s11 B.s22, mul_assoc A.s22 B.s21 B.s12, mul_comm B.s21 B.s12, sub_def B.s22, neg_add, neg_add, neg_neg, sub_def (A.s22 * (B.s11 * B.s22)), add_assoc, add_comm (-(A.s22 * (B.s12 * B.s21))), ← add_assoc, add_comm _ (-B.s22)]
  have hSDet : redhefferScatterDet (redhefferStarCascade A B) = (A.s11 * B.s22 - redhefferScatterDet A * redhefferScatterDet B) / (1 - A.s22 * B.s11) := by
    apply (eq_div_iff_mul_eq hD).mpr; apply eq_of_mul_left_cancel hD
    have hMul := det2x2_mul (-redhefferScatterDet A) A.s11 (-A.s22) 1 (-redhefferScatterDet B) B.s11 (-B.s22) 1
    have hD22 : (-A.s22) * B.s11 + 1 * 1 = 1 - A.s22 * B.s11 := by rw [neg_mul, mul_one_lit, add_comm, ← sub_def]
    have hS12 : (1 - A.s22 * B.s11) * (redhefferStarCascade A B).s12 = A.s12 * B.s12 := mul_div_cancel_left _ hD
    have hS21 : (1 - A.s22 * B.s11) * (redhefferStarCascade A B).s21 = A.s21 * B.s21 := mul_div_cancel_left _ hD
    rw [hProj A, hProj B, hS11.symm, hS22, hD22] at hMul
    change ((-redhefferScatterDet A * -redhefferScatterDet B + A.s11 * -B.s22) * (1 - A.s22 * B.s11)) - ((1 - A.s22 * B.s11) * (redhefferStarCascade A B).s11) * (-((1 - A.s22 * B.s11) * (redhefferStarCascade A B).s22)) = (A.s12 * A.s21) * (B.s12 * B.s21) at hMul
    rw [neg_mul_neg, mul_neg, ← sub_def, mul_neg, sub_def (_ * (1 - A.s22 * B.s11)), neg_neg, mul_mul_mul_comm (1 - A.s22 * B.s11) _ (1 - A.s22 * B.s11) _, mul_mul_mul_comm A.s12 A.s21 B.s12 B.s21, ← hS12, ← hS21, mul_mul_mul_comm (1 - A.s22 * B.s11) _ (1 - A.s22 * B.s11) _] at hMul
    change (1 - A.s22 * B.s11) * ((1 - A.s22 * B.s11) * ((redhefferStarCascade A B).s11 * (redhefferStarCascade A B).s22 - (redhefferStarCascade A B).s12 * (redhefferStarCascade A B).s21)) = _
    rw [← mul_assoc, mul_sub, ← hMul, add_comm ((redhefferScatterDet A * redhefferScatterDet B - A.s11 * B.s22) * _), sub_def (_ * (_ * _)), neg_add, ← add_assoc, add_neg_cancel_lit, add_comm 0, add_zero_lit, ← neg_mul, neg_sub, mul_comm]
  have hWT : ∀ M : FieldLean.Core.UScatter2Port K, M.s21 ≠ 0 → redhefferWaveTransferDet M = M.s12 / M.s21 := fun M hM => by
    change ((-redhefferScatterDet M / M.s21) * (1 / M.s21)) - ((M.s11 / M.s21) * (-M.s22 / M.s21)) = _
    rw [div_mul_div _ _ hM hM, div_mul_div _ _ hM hM, div_sub_div_same]
    have hP := hProj M; change (-redhefferScatterDet M) * 1 - M.s11 * (-M.s22) = M.s12 * M.s21 at hP
    rw [hP, ← div_mul_div M.s12 M.s21 hM hM, div_self hM, mul_one_lit]
  have hWTMul : A.s21 ≠ 0 → B.s21 ≠ 0 → redhefferWaveTransferDet (redhefferStarCascade A B) = redhefferWaveTransferDet A * redhefferWaveTransferDet B := fun hA21 hB21 => by
    have hAB21 : A.s21 * B.s21 ≠ 0 := mul_ne_zero hA21 hB21
    have hS21ne : (redhefferStarCascade A B).s21 ≠ 0 := fun h0 => hAB21 (by have h1 : (1 - A.s22 * B.s11) * (redhefferStarCascade A B).s21 = A.s21 * B.s21 := mul_div_cancel_left _ hD; rw [h0, mul_zero] at h1; exact h1.symm)
    rw [hWT (redhefferStarCascade A B) hS21ne, hWT A hA21, hWT B hB21]; symm; apply (eq_div_iff_mul_eq hS21ne).mpr; apply eq_of_mul_left_cancel hD
    change (1 - A.s22 * B.s11) * (((A.s21 * B.s21) / (1 - A.s22 * B.s11)) * ((A.s12 / A.s21) * (B.s12 / B.s21))) = (1 - A.s22 * B.s11) * ((A.s12 * B.s12) / (1 - A.s22 * B.s11))
    rw [← mul_assoc, mul_div_cancel_left _ hD, div_mul_div _ _ hA21 hB21, mul_div_cancel_left _ hAB21, mul_div_cancel_left _ hD]
  exact ⟨hRecip, hSDet, hWT A, hWTMul⟩

open NonOrderedField in
/-- Redheffer `2×2` star cascade of lossless orthogonal 2-ports is strictly lossless and column-orthogonal. -/
theorem redheffer_lossless_orthogonal_scattering_cascade_conservation
    {F : Type _} [OrderedField F] (A B : FieldLean.Core.UScatter2Port F)
    (hA : IsLosslessOrthogonalScatter2Port A) (hB : IsLosslessOrthogonalScatter2Port B) (hD : 1 - A.s22 * B.s11 ≠ 0) :
    (redhefferStarCascade A B).s11 * (redhefferStarCascade A B).s11 + (redhefferStarCascade A B).s21 * (redhefferStarCascade A B).s21 = 1 ∧
    (redhefferStarCascade A B).s12 * (redhefferStarCascade A B).s12 + (redhefferStarCascade A B).s22 * (redhefferStarCascade A B).s22 = 1 ∧
    (redhefferStarCascade A B).s11 * (redhefferStarCascade A B).s12 + (redhefferStarCascade A B).s21 * (redhefferStarCascade A B).s22 = 0 ∧
    IsLosslessOrthogonalScatter2Port (redhefferStarCascade A B) := by
  have hO : ∀ (M : FieldLean.Core.UScatter2Port F), IsLosslessOrthogonalScatter2Port M → redhefferScatterDet M * redhefferScatterDet M = 1 ∧ redhefferScatterDet M * M.s22 = M.s11 ∧ redhefferScatterDet M * M.s12 = -M.s21 := fun M hM => by
    have hDt := det2x2_mul M.s11 M.s21 M.s12 M.s22 M.s11 M.s12 M.s21 M.s22
    have h21 : M.s12 * M.s11 + M.s22 * M.s21 = 0 := by rw [mul_comm M.s12, mul_comm M.s22, hM.cols_orthogonal]
    have hTr : det2x2 M.s11 M.s21 M.s12 M.s22 = redhefferScatterDet M := by change M.s11 * M.s22 - M.s21 * M.s12 = M.s11 * M.s22 - M.s12 * M.s21; rw [mul_comm M.s21]
    rw [hM.col1_lossless, hM.cols_orthogonal, h21, hM.col2_lossless, hTr] at hDt
    change 1 * 1 - 0 * 0 = redhefferScatterDet M * redhefferScatterDet M at hDt; rw [mul_one_lit, mul_zero, sub_zero] at hDt
    have hC1 : redhefferScatterDet M * M.s22 = M.s11 := by
      have h0 : (M.s11 * M.s22 - M.s12 * M.s21) * M.s22 + M.s12 * (M.s11 * M.s12 + M.s21 * M.s22) = M.s11 := by rw [sub_mul, mul_add, mul_assoc M.s12 M.s21 M.s22, add_comm (M.s12 * (M.s11 * M.s12)), ← add_assoc, sub_add_cancel, mul_assoc M.s11 M.s22 M.s22, ← mul_assoc M.s12 M.s11 M.s12, mul_comm M.s12 M.s11, mul_assoc M.s11 M.s12 M.s12, ← mul_add, add_comm (M.s22 * M.s22), hM.col2_lossless, mul_one_lit]
      rw [hM.cols_orthogonal, mul_zero, add_zero_lit] at h0; exact h0
    have hC2 : redhefferScatterDet M * M.s12 = -M.s21 := eq_neg_of_add_eq_zero (by
      have h1 : M.s21 * (M.s12 * M.s12 + M.s22 * M.s22) + (M.s11 * M.s22 - M.s12 * M.s21) * M.s12 = 0 := by rw [mul_add, sub_mul, mul_comm M.s12 M.s21, mul_assoc M.s21 M.s12 M.s12, add_comm (M.s21 * (M.s12 * M.s12)), add_assoc, add_comm (M.s21 * (M.s12 * M.s12)), sub_add_cancel, ← mul_assoc M.s21 M.s22 M.s22, mul_assoc M.s11 M.s22 M.s12, mul_comm M.s22 M.s12, ← mul_assoc M.s11 M.s12 M.s22, ← add_mul, add_comm (M.s21 * M.s22), hM.cols_orthogonal, zero_mul]
      rw [hM.col2_lossless, mul_one_lit] at h1; exact h1)
    exact ⟨hDt.symm, hC1, hC2⟩
  have ⟨hdA2, hdA22, hdA12⟩ := hO A hA; have ⟨hdB2, hdB22, hdB12⟩ := hO B hB
  have hdB11 : redhefferScatterDet B * B.s11 = B.s22 := by rw [← hdB22, ← mul_assoc, hdB2, one_mul_lit]
  have hdB21 : redhefferScatterDet B * B.s21 = -B.s12 := by rw [← neg_neg (redhefferScatterDet B * B.s21), ← mul_neg, ← hdB12, ← mul_assoc, hdB2, one_mul_lit]
  have hA12sq : A.s12 * A.s12 = 1 - A.s22 * A.s22 := by rw [← hA.col2_lossless, add_sub_cancel]
  have hB21sq : B.s21 * B.s21 = 1 - B.s11 * B.s11 := by rw [← hB.col1_lossless, add_comm (B.s11 * B.s11), add_sub_cancel]
  have hA21sq : A.s21 * A.s21 = 1 - A.s22 * A.s22 := by rw [← neg_mul_neg A.s21 A.s21, ← hdA12, mul_mul_mul_comm, hdA2, one_mul_lit, hA12sq]
  have hB12sq : B.s12 * B.s12 = 1 - B.s11 * B.s11 := by rw [← neg_mul_neg B.s12 B.s12, ← hdB21, mul_mul_mul_comm, hdB2, one_mul_lit, hB21sq]
  have hDS11 : (1 - A.s22 * B.s11) * (redhefferStarCascade A B).s11 = redhefferScatterDet A * (A.s22 - B.s11) := by
    rw [mul_sub, hdA22]; change (1 - A.s22 * B.s11) * (A.s11 + ((A.s21 * B.s11) * A.s12) / (1 - A.s22 * B.s11)) = A.s11 - (A.s11 * A.s22 - A.s12 * A.s21) * B.s11
    rw [mul_add, mul_div_cancel_left _ hD, sub_mul, one_mul_lit, sub_mul, sub_def A.s11 (_ - _), neg_sub, mul_comm (A.s22 * B.s11) A.s11, ← mul_assoc A.s11 A.s22 B.s11, mul_comm (A.s21 * B.s11) A.s12, mul_comm A.s21 B.s11, mul_comm B.s11 A.s21, ← mul_assoc A.s12 A.s21 B.s11, sub_def A.s11, sub_def ((A.s12 * A.s21) * B.s11), add_assoc, add_comm (-((A.s11 * A.s22) * B.s11))]
  have hDS22 : (1 - A.s22 * B.s11) * (redhefferStarCascade A B).s22 = redhefferScatterDet B * (B.s11 - A.s22) := by
    rw [mul_sub, hdB11]; change (1 - A.s22 * B.s11) * (B.s22 + ((A.s22 * B.s21) * B.s12) / (1 - A.s22 * B.s11)) = B.s22 - (B.s11 * B.s22 - B.s12 * B.s21) * A.s22
    rw [mul_add, mul_div_cancel_left _ hD, sub_mul, one_mul_lit, sub_mul, sub_def B.s22 (_ - _), neg_sub, mul_assoc A.s22 B.s11 B.s22, mul_comm (B.s11 * B.s22) A.s22, mul_comm (B.s12 * B.s21) A.s22, mul_assoc A.s22 B.s21 B.s12, mul_comm B.s21 B.s12, sub_def B.s22, sub_def (A.s22 * (B.s12 * B.s21)), add_assoc, add_comm (-(A.s22 * (B.s11 * B.s22)))]
  have hPoly : ∀ x y : F, (x - y) * (x - y) + (1 - x * x) * (1 - y * y) = (1 - x * y) * (1 - x * y) := fun x y => by
    have hL1 : (x - y) * (x - y) = (x * x - x * y) + (y * y - x * y) := by rw [sub_mul, mul_sub, mul_sub, mul_comm y x, sub_def (x * x - x * y), neg_sub]
    have hL2 : (1 - x * x) * (1 - y * y) = ((x * y) * (x * y) - x * x) + (1 - y * y) := by rw [sub_mul, one_mul_lit, mul_sub, mul_one_lit, sub_def (1 - y * y), neg_sub, mul_mul_mul_comm x x y y, add_comm]
    have hR : (1 - x * y) * (1 - x * y) = (1 - x * y) + ((x * y) * (x * y) - x * y) := by rw [mul_sub, mul_one_lit, sub_mul, one_mul_lit, sub_def (1 - x * y), neg_sub]
    rw [hL1, hL2, hR, add_add_add_comm, add_comm (x * x - x * y) _, sub_add_sub_cancel, add_comm (y * y - x * y) _, sub_add_sub_cancel, add_comm]
  have hD2 : (1 - A.s22 * B.s11) * (1 - A.s22 * B.s11) ≠ 0 := mul_ne_zero hD hD
  have hDS12 : (1 - A.s22 * B.s11) * (redhefferStarCascade A B).s12 = A.s12 * B.s12 := mul_div_cancel_left _ hD
  have hDS21 : (1 - A.s22 * B.s11) * (redhefferStarCascade A B).s21 = A.s21 * B.s21 := mul_div_cancel_left _ hD
  have hCol1 : (redhefferStarCascade A B).s11 * (redhefferStarCascade A B).s11 + (redhefferStarCascade A B).s21 * (redhefferStarCascade A B).s21 = 1 := eq_of_mul_left_cancel hD2 (by rw [mul_add, ← mul_mul_mul_comm (1 - A.s22 * B.s11) _ (1 - A.s22 * B.s11) _, ← mul_mul_mul_comm (1 - A.s22 * B.s11) _ (1 - A.s22 * B.s11) _, hDS11, hDS21, mul_mul_mul_comm (redhefferScatterDet A), hdA2, one_mul_lit, mul_mul_mul_comm A.s21 B.s21, hA21sq, hB21sq, hPoly A.s22 B.s11, mul_one_lit])
  have hCol2 : (redhefferStarCascade A B).s12 * (redhefferStarCascade A B).s12 + (redhefferStarCascade A B).s22 * (redhefferStarCascade A B).s22 = 1 := eq_of_mul_left_cancel hD2 (by rw [mul_add, ← mul_mul_mul_comm (1 - A.s22 * B.s11) _ (1 - A.s22 * B.s11) _, ← mul_mul_mul_comm (1 - A.s22 * B.s11) _ (1 - A.s22 * B.s11) _, hDS12, hDS22, mul_mul_mul_comm (redhefferScatterDet B), hdB2, one_mul_lit, mul_mul_mul_comm A.s12 B.s12, hA12sq, hB12sq, add_comm, mul_comm (1 - A.s22 * A.s22), hPoly B.s11 A.s22, mul_comm B.s11 A.s22, mul_one_lit])
  have hOrth : (redhefferStarCascade A B).s11 * (redhefferStarCascade A B).s12 + (redhefferStarCascade A B).s21 * (redhefferStarCascade A B).s22 = 0 := eq_of_mul_left_cancel hD2 (by rw [mul_add, ← mul_mul_mul_comm (1 - A.s22 * B.s11) _ (1 - A.s22 * B.s11) _, ← mul_mul_mul_comm (1 - A.s22 * B.s11) _ (1 - A.s22 * B.s11) _, hDS11, hDS12, hDS21, hDS22, mul_zero, mul_mul_mul_comm (redhefferScatterDet A) (A.s22 - B.s11) A.s12 B.s12, mul_mul_mul_comm A.s21 B.s21 (redhefferScatterDet B) (B.s11 - A.s22), hdA12, mul_assoc A.s21 (redhefferScatterDet B), ← mul_assoc (redhefferScatterDet B) B.s21, hdB21, ← neg_sub A.s22 B.s11, neg_mul_neg, mul_comm B.s12 (A.s22 - B.s11), neg_mul, neg_add_cancel_lit])
  exact ⟨hCol1, hCol2, hOrth, ⟨hCol1, hCol2, hOrth⟩⟩

end AxiomaticCircuits

namespace AxiomaticCircuits

def fosterTank.{v1} {F : Type v1} [OrderedField F] (k ω0 ω : F) : F := ((2 : F) * k * ω) / (sq ω0 - sq ω)
def fosterTankSum.{v1} {F : Type v1} [OrderedField F] : List (F × F) → F → F
  | [], _ => 0
  | p :: ps, ω => fosterTank p.1 p.2 ω + fosterTankSum ps ω
def fosterReactance.{v1} {F : Type v1} [OrderedField F] (L_inf C0Inv : F) (poles : List (F × F)) (ω : F) : F :=
  ω * L_inf - C0Inv / ω + fosterTankSum poles ω
def fosterPolesValid.{v1} {F : Type v1} [OrderedField F] (ω1 ω2 : F) : List (F × F) → Prop
  | [] => True
  | p :: ps => (0 : F) < p.1 ∧ (0 : F) < (sq p.2 - sq ω1) * (sq p.2 - sq ω2) ∧ fosterPolesValid ω1 ω2 ps
def secantSlope.{v1} {F : Type v1} [OrderedField F] (X : F → F) (ω1 ω2 : F) : F := (X ω2 - X ω1) / (ω2 - ω1)
def cauerStep.{v1} {F : Type v1} [OrderedField F] (L_s : F) (X_tail : F → F) (ω : F) : F := ω * L_s - (1 : F) / X_tail ω

theorem foster_partial_fraction_reactance_odd_and_positive_slope.{v1} {F : Type v1} [OrderedField F]
    (L_inf C0Inv : F) (poles : List (F × F)) (hL : (0 : F) ≤ L_inf) (hC : (0 : F) ≤ C0Inv)
    (hActive : (0 : F) < L_inf ∨ (0 : F) < C0Inv ∨ poles ≠ []) :
    (∀ ω : F, ω ≠ 0 → fosterReactance L_inf C0Inv poles (-ω) = - fosterReactance L_inf C0Inv poles ω) ∧
    (∀ k ω0 ω1 ω2 : F, (0 : F) < k → ω1 < ω2 → (0 : F) < sq ω0 + ω1 * ω2 → (0 : F) < (sq ω0 - sq ω1) * (sq ω0 - sq ω2) → (0 : F) < secantSlope (fosterTank k ω0) ω1 ω2) ∧
    (∀ ω1 ω2 : F, ω1 < ω2 → (0 : F) < ω1 * ω2 → fosterPolesValid ω1 ω2 poles → (0 : F) < secantSlope (fosterReactance L_inf C0Inv poles) ω1 ω2) := by
  have h1Pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have neg_eq {a b : F} (h : a + b = 0) : b = -a := eq_neg_of_add_eq_zero h
  have hOdd1 (ω : F) (hω : ω ≠ 0) : fosterReactance L_inf C0Inv poles (-ω) = - fosterReactance L_inf C0Inv poles ω := by
    have sum_odd (ps : List (F × F)) : fosterTankSum ps (-ω) = - fosterTankSum ps ω := by
      induction ps with
      | nil => exact neg_eq (zero_add (0 : F))
      | cons p ps ih =>
        change ((2 : F) * p.1 * (-ω)) / (sq p.2 - sq (-ω)) + fosterTankSum ps (-ω) = -(fosterTank p.1 p.2 ω + fosterTankSum ps ω)
        have hsq : sq (-ω) = sq ω := neg_mul_neg ω ω
        rw [hsq, mul_neg ((2 : F) * p.1) ω, div_eq_mul_inv (-((2 : F) * p.1 * ω)), neg_mul, ← div_eq_mul_inv ((2 : F) * p.1 * ω) (sq p.2 - sq ω), ih]
        exact (neg_add _ _).symm
    have hnw : -ω ≠ 0 := fun h => hω ((add_zero ω).symm.trans ((congrArg (fun x => ω + x) h.symm).trans (add_neg_cancel ω)))
    have h1 := congrArg (fun x => inv (-ω) * x) ((neg_mul_neg ω (inv ω)).trans (mul_inv_cancel hω))
    dsimp only at h1
    rw [← mul_assoc, inv_mul_cancel hnw, one_mul, mul_one] at h1
    unfold fosterReactance
    rw [neg_mul ω L_inf, div_eq_mul_inv C0Inv (-ω), h1.symm, mul_neg, ← div_eq_mul_inv C0Inv ω, sum_odd poles,
        sub_eq_add_neg (-(ω * L_inf)) (-(C0Inv / ω)), ← neg_add (ω * L_inf) (-(C0Inv / ω)), ← sub_eq_add_neg (ω * L_inf) (C0Inv / ω)]
    exact (neg_add _ _).symm
  have ne_pos {a : F} (ha : (0 : F) < a) : a ≠ 0 := ne_of_gt ha
  have sub_pos {a b : F} (hab : a < b) : (0 : F) < b - a := by
    have h := OrderedField.add_lt_add_left hab (-a)
    rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h; exact h
  have add_pnn {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) < a + b := add_pos_of_nonneg_of_pos ha hb
  have sq_tri (x : F) : (x ≠ 0 → (0 : F) < sq x) ∧ (0 : F) ≤ sq x := match OrderedField.lt_trichotomy (0 : F) x with
    | Or.inl hp => ⟨fun _ => OrderedField.mul_pos hp hp, (le_iff_lt_or_eq 0 _).mpr (Or.inl (OrderedField.mul_pos hp hp))⟩
    | Or.inr (Or.inl he) => ⟨fun hx => False.elim (hx he.symm), (le_iff_lt_or_eq 0 _).mpr (Or.inr ((congrArg sq he.symm).trans (mul_zero (0 : F))).symm)⟩
    | Or.inr (Or.inr hn) => by
      have hnx := sub_pos hn; rw [sub_eq_add_neg, zero_add] at hnx
      have hs := Eq.mp (congrArg (fun z => (0 : F) < z) (neg_mul_neg x x)) (OrderedField.mul_pos hnx hnx)
      exact ⟨fun _ => hs, (le_iff_lt_or_eq 0 _).mpr (Or.inl hs)⟩
  have inv_pos_loc {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := by
    have hne : inv a ≠ 0 := fun h => ne_pos h1Pos ((mul_inv_cancel (ne_pos ha)).symm.trans ((congrArg (fun z => a * z) h).trans (mul_zero a)))
    have heq : a * sq (inv a) = inv a := (mul_assoc a (inv a) (inv a)).symm.trans ((congrArg (fun z => z * inv a) (mul_inv_cancel (ne_pos ha))).trans (one_mul (inv a)))
    exact Eq.mp (congrArg (fun z => (0 : F) < z) heq) (OrderedField.mul_pos ha ((sq_tri (inv a)).1 hne))
  have sub4 (p q r s : F) : (p - q) - (r - s) = (p - r) + (s - q) := by
    rw [sub_eq_add_neg (p - q) (r - s), sub_eq_add_neg r s, neg_add r (-s), neg_neg s, sub_eq_add_neg p q,
        add_assoc p (-q) (-r + s), add_comm (-q) (-r + s), add_assoc (-r) s (-q), ← add_assoc p (-r) (s + -q), ← sub_eq_add_neg p r]
    exact congrArg (fun x => (p - r) + x) (sub_eq_add_neg s q).symm
  have div_eq {num den q : F} (hden : den ≠ 0) (h : num = q * den) : num / den = q := by
    rw [div_eq_mul_inv, h, mul_assoc, mul_inv_cancel hden]; exact mul_one q
  have mul_rc (a b c : F) : (a * b) * c = (a * c) * b := by
    rw [mul_assoc a b c, mul_comm b c]; exact (mul_assoc a c b).symm
  have frac_sub (u v : F) {α β : F} (hαβ : (0 : F) < α * β) : u / α - v / β = (u * β - v * α) * inv (α * β) := by
    have cl (w : F) {x : F} (y : F) (hx : x ≠ 0) : (w / x) * (x * y) = w * y := by
      rw [div_eq_mul_inv, mul_assoc w (inv x) (x * y), ← mul_assoc (inv x) x y, inv_mul_cancel hx]
      exact congrArg (fun z => w * z) (one_mul y)
    have hα : α ≠ 0 := fun ha => ne_pos hαβ ((congrArg (fun x => x * β) ha).trans (zero_mul β))
    have hβ : β ≠ 0 := fun hb => ne_pos hαβ ((congrArg (fun x => α * x) hb).trans (mul_zero α))
    have h1 := congrArg (fun w => w * inv (α * β)) ((sub_mul (u / α) (v / β) (α * β)).trans
      ((congrArg (fun x => x - (v / β) * (α * β)) (cl u β hα)).trans
       (congrArg (fun x => u * β - x) ((congrArg (fun z => (v / β) * z) (mul_comm α β)).trans (cl v α hβ)))))
    dsimp only at h1
    rw [mul_assoc, mul_inv_cancel (ne_pos hαβ), mul_one] at h1; exact h1
  have hTank (k ω0 ω1 ω2 : F) (hk : (0 : F) < k) (hω : ω1 < ω2) (hnum : (0 : F) < sq ω0 + ω1 * ω2) (hden : (0 : F) < (sq ω0 - sq ω1) * (sq ω0 - sq ω2)) : (0 : F) < secantSlope (fosterTank k ω0) ω1 ω2 := by
    have hden' : (0 : F) < (sq ω0 - sq ω2) * (sq ω0 - sq ω1) := Eq.mp (congrArg (fun x => (0 : F) < x) (mul_comm (sq ω0 - sq ω1) (sq ω0 - sq ω2))) hden
    have hs2 : ω1 * sq ω2 - ω2 * sq ω1 = (ω1 * ω2) * (ω2 - ω1) := by
      change ω1 * (ω2 * ω2) - ω2 * (ω1 * ω1) = (ω1 * ω2) * (ω2 - ω1)
      rw [← mul_assoc ω1 ω2 ω2, ← mul_assoc ω2 ω1 ω1, mul_comm ω2 ω1]; exact (mul_sub (ω1 * ω2) ω2 ω1).symm
    have hpoly : ((2 : F) * k * ω2) * (sq ω0 - sq ω1) - ((2 : F) * k * ω1) * (sq ω0 - sq ω2) = ((2 : F) * k * (sq ω0 + ω1 * ω2)) * (ω2 - ω1) := by
      rw [mul_assoc ((2 : F) * k) ω2, mul_assoc ((2 : F) * k) ω1, ← mul_sub ((2 : F) * k), mul_sub ω2 (sq ω0) (sq ω1),
          mul_sub ω1 (sq ω0) (sq ω2), sub4, ← sub_mul ω2 ω1 (sq ω0), mul_comm (ω2 - ω1) (sq ω0), hs2, ← add_mul (sq ω0) (ω1 * ω2) (ω2 - ω1)]
      exact (mul_assoc ((2 : F) * k) (sq ω0 + ω1 * ω2) (ω2 - ω1)).symm
    have hsl := div_eq (ne_pos (sub_pos hω)) ((frac_sub ((2 : F) * k * ω2) ((2 : F) * k * ω1) hden').trans
      ((congrArg (fun x => x * inv ((sq ω0 - sq ω2) * (sq ω0 - sq ω1))) hpoly).trans (mul_rc _ _ _)))
    have h2 : (0 : F) < 2 := add_pnn ((le_iff_lt_or_eq 0 1).mpr (Or.inl h1Pos)) h1Pos
    unfold secantSlope fosterTank; rw [hsl]
    exact OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos h2 hk) hnum) (inv_pos_loc hden')
  have hFoster (ω1 ω2 : F) (hω : ω1 < ω2) (hω12 : (0 : F) < ω1 * ω2) (hvalid : fosterPolesValid ω1 ω2 poles) : (0 : F) < secantSlope (fosterReactance L_inf C0Inv poles) ω1 ω2 := by
    have hδ : ω2 - ω1 ≠ 0 := ne_pos (sub_pos hω)
    have add_pnp {a b : F} (ha : (0 : F) < a) (hb : (0 : F) ≤ b) : (0 : F) < a + b := add_pos_of_pos_of_nonneg ha hb
    have slope_add (A B : F → F) : secantSlope (fun ω => A ω + B ω) ω1 ω2 = secantSlope A ω1 ω2 + secantSlope B ω1 ω2 := by
      unfold secantSlope
      rw [sub_eq_add_neg (A ω2 + B ω2) (A ω1 + B ω1), neg_add (A ω1) (B ω1), add_assoc (A ω2) (B ω2),
          ← add_assoc (B ω2) (-A ω1) (-B ω1), add_comm (B ω2) (-A ω1), add_assoc (-A ω1) (B ω2) (-B ω1),
          ← add_assoc (A ω2) (-A ω1), ← sub_eq_add_neg (A ω2) (A ω1), ← sub_eq_add_neg (B ω2) (B ω1),
          div_eq_mul_inv ((A ω2 - A ω1) + (B ω2 - B ω1)), add_mul, ← div_eq_mul_inv (A ω2 - A ω1)]
      exact congrArg (fun x => (A ω2 - A ω1) / (ω2 - ω1) + x) (div_eq_mul_inv (B ω2 - B ω1) (ω2 - ω1)).symm
    have hSum (ps : List (F × F)) : fosterPolesValid ω1 ω2 ps → (0 : F) ≤ secantSlope (fosterTankSum ps) ω1 ω2 ∧ (ps ≠ [] → (0 : F) < secantSlope (fosterTankSum ps) ω1 ω2) := by
      induction ps with
      | nil =>
        have hz : secantSlope (fosterTankSum []) ω1 ω2 = 0 := div_eq hδ ((sub_self (0 : F)).trans (zero_mul (ω2 - ω1)).symm)
        exact fun _ => ⟨Eq.mp (congrArg (fun x => (0 : F) ≤ x) hz.symm) ((le_iff_lt_or_eq 0 0).mpr (Or.inr rfl)), fun h => False.elim (h rfl)⟩
      | cons p ps ih =>
        intro hv
        have htot : (0 : F) < secantSlope (fosterTankSum (p :: ps)) ω1 ω2 := by
          change (0 : F) < secantSlope (fun ω => fosterTank p.1 p.2 ω + fosterTankSum ps ω) ω1 ω2
          rw [slope_add]; exact add_pnp (hTank p.1 p.2 ω1 ω2 hv.1 hω (add_pnn (sq_tri p.2).2 hω12) hv.2.1) (ih hv.2.2).1
        exact ⟨(le_iff_lt_or_eq 0 _).mpr (Or.inl htot), fun _ => htot⟩
    have hCdiff : C0Inv / ω1 - C0Inv / ω2 = (C0Inv * inv (ω1 * ω2)) * (ω2 - ω1) :=
      (frac_sub C0Inv C0Inv hω12).trans ((congrArg (fun x => x * inv (ω1 * ω2)) (mul_sub C0Inv ω2 ω1).symm).trans (mul_rc C0Inv (ω2 - ω1) (inv (ω1 * ω2))))
    have hinv := inv_pos_loc hω12; have hS := hSum poles hvalid
    have hBase : secantSlope (fun ω => ω * L_inf - C0Inv / ω) ω1 ω2 = L_inf + C0Inv * inv (ω1 * ω2) := by
      refine div_eq hδ ((sub4 (ω2 * L_inf) (C0Inv / ω2) (ω1 * L_inf) (C0Inv / ω1)).trans ?_)
      rw [← sub_mul ω2 ω1 L_inf, mul_comm (ω2 - ω1) L_inf, hCdiff]
      exact (add_mul L_inf (C0Inv * inv (ω1 * ω2)) (ω2 - ω1)).symm
    have hCnn : (0 : F) ≤ C0Inv * inv (ω1 * ω2) := mul_nonneg hC ((le_iff_lt_or_eq 0 _).mpr (Or.inl hinv))
    change (0 : F) < secantSlope (fun ω => (ω * L_inf - C0Inv / ω) + fosterTankSum poles ω) ω1 ω2; rw [slope_add, hBase]
    exact hActive.elim (fun hLp => add_pnp (add_pnp hLp hCnn) hS.1)
      (fun hr => hr.elim (fun hCp => add_pnp (add_pnn hL (OrderedField.mul_pos hCp hinv)) hS.1)
        (fun hne => add_pnn (add_nonneg hL hCnn) (hS.2 hne)))
  exact ⟨hOdd1, hTank, hFoster⟩

theorem cauer_continued_fraction_ladder_step_preserves_foster_monotonicity.{v1} {F : Type v1} [OrderedField F]
    (L_s : F) (X_tail : F → F) (ω1 ω2 : F) (hLs : (0 : F) ≤ L_s) (hOdd : ∀ ω : F, ω ≠ 0 → X_tail (-ω) = - X_tail ω)
    (hω : ω1 < ω2) (hSlope : (0 : F) < secantSlope X_tail ω1 ω2) (hSign : (0 : F) < X_tail ω1 * X_tail ω2) :
    (∀ ω : F, ω ≠ 0 → X_tail ω ≠ 0 → cauerStep L_s X_tail (-ω) = - cauerStep L_s X_tail ω) ∧
    (0 : F) < secantSlope (cauerStep L_s X_tail) ω1 ω2 := by
  have h1Pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have hf0 (x : F) : fosterReactance (0 : F) (1 : F) [] x = -((1 : F) / x) := by
    unfold fosterReactance fosterTankSum
    rw [add_zero, sub_eq_add_neg, mul_zero]; exact zero_add _
  have hF := foster_partial_fraction_reactance_odd_and_positive_slope (0 : F) (1 : F) []
    (le_refl (0 : F)) ((le_iff_lt_or_eq 0 1).mpr (Or.inl h1Pos)) (Or.inr (Or.inl h1Pos))
  have ne_p {a : F} (ha : (0 : F) < a) : a ≠ 0 := ne_of_gt ha
  refine ⟨fun ω hω0 hX => by
    unfold cauerStep
    rw [sub_eq_add_neg ((-ω) * L_s), hOdd ω hω0, ← hf0 (-X_tail ω), hF.1 (X_tail ω) hX, hf0 (X_tail ω),
        neg_mul ω L_s, ← neg_add (ω * L_s) (-((1 : F) / X_tail ω))]
    exact congrArg (fun z => -z) (sub_eq_add_neg (ω * L_s) ((1 : F) / X_tail ω)).symm, ?_⟩
  have hδp : (0 : F) < ω2 - ω1 := by
    have h := OrderedField.add_lt_add_left hω (-ω1)
    rw [neg_add_cancel, add_comm (-ω1) ω2, ← sub_eq_add_neg] at h; exact h
  have hXp : (0 : F) < X_tail ω2 - X_tail ω1 := by
    have hm := OrderedField.mul_pos hSlope hδp; unfold secantSlope at hm
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel (ne_p hδp), mul_one] at hm; exact hm
  have hX12 := OrderedField.add_lt_add_left hXp (X_tail ω1)
  rw [add_zero, add_comm (X_tail ω1), sub_add_cancel] at hX12
  have hSh := OrderedField.mul_pos (hF.2.2 (X_tail ω1) (X_tail ω2) hX12 hSign True.intro) hSlope
  unfold secantSlope at hSh ⊢
  rw [hf0 (X_tail ω2), hf0 (X_tail ω1), div_eq_mul_inv (_ - _) (X_tail ω2 - X_tail ω1),
      div_eq_mul_inv (X_tail ω2 - X_tail ω1), mul_assoc _ (inv (X_tail ω2 - X_tail ω1)),
      ← mul_assoc (inv (X_tail ω2 - X_tail ω1)), inv_mul_cancel (ne_p hXp), one_mul] at hSh
  have hsub : (ω2 * L_s - (1 : F) / X_tail ω2) - (ω1 * L_s - (1 : F) / X_tail ω1) =
      (ω2 * L_s - ω1 * L_s) + (-((1 : F) / X_tail ω2) - -((1 : F) / X_tail ω1)) := by
    rw [sub_eq_add_neg (ω2 * L_s) ((1 : F) / X_tail ω2), sub_eq_add_neg (ω1 * L_s) ((1 : F) / X_tail ω1),
        sub_eq_add_neg (ω2 * L_s + -((1 : F) / X_tail ω2)), neg_add (ω1 * L_s),
        add_assoc (ω2 * L_s) (-((1 : F) / X_tail ω2)), ← add_assoc (-((1 : F) / X_tail ω2)) (-(ω1 * L_s)),
        add_comm (-((1 : F) / X_tail ω2)) (-(ω1 * L_s)), add_assoc (-(ω1 * L_s)) (-((1 : F) / X_tail ω2)),
        ← add_assoc (ω2 * L_s) (-(ω1 * L_s)), ← sub_eq_add_neg (ω2 * L_s) (ω1 * L_s)]
    exact congrArg (fun z => (ω2 * L_s - ω1 * L_s) + z) (sub_eq_add_neg (-((1 : F) / X_tail ω2)) (-((1 : F) / X_tail ω1))).symm
  have hL1 : (ω2 * L_s - ω1 * L_s) * inv (ω2 - ω1) = L_s := by
    rw [← sub_mul ω2 ω1 L_s, mul_comm (ω2 - ω1) L_s, mul_assoc, mul_inv_cancel (ne_p hδp)]
    exact mul_one L_s
  unfold cauerStep
  rw [div_eq_mul_inv (_ - _) (ω2 - ω1), hsub, add_mul, hL1]
  exact add_pos_of_nonneg_of_pos hLs hSh

end AxiomaticCircuits

namespace AxiomaticCircuits
section
variable {F : Type u} [OrderedField F] [NonSquarePosClass F (3 : F)]
def quadClarkeAlpha (xa xb xc : QuadExt F (3 : F)) : QuadExt F (3 : F) := ((2 : QuadExt F (3 : F)) * xa - xb - xc) / 3
def quadClarkeBeta (xb xc : QuadExt F (3 : F)) : QuadExt F (3 : F) := (QuadExt.rad * (xb - xc)) / 3
def quadClarkeZero (xa xb xc : QuadExt F (3 : F)) : QuadExt F (3 : F) := (xa + xb + xc) / 3
def invQuadClarkeA (xα x0 : QuadExt F (3 : F)) : QuadExt F (3 : F) := xα + x0
def invQuadClarkeB (xα xβ x0 : QuadExt F (3 : F)) : QuadExt F (3 : F) := (x0 - xα / 2) + (QuadExt.rad * xβ) / 2
def invQuadClarkeC (xα xβ x0 : QuadExt F (3 : F)) : QuadExt F (3 : F) := (x0 - xα / 2) - (QuadExt.rad * xβ) / 2
end
def nofParkD {K : Type u} [NonOrderedField K] (c s xα xβ : K) : K := c * xα + s * xβ
def nofParkQ {K : Type u} [NonOrderedField K] (c s xα xβ : K) : K := (-s) * xα + c * xβ
def invNofParkAlpha {K : Type u} [NonOrderedField K] (c s xd xq : K) : K := c * xd - s * xq
def invNofParkBeta {K : Type u} [NonOrderedField K] (c s xd xq : K) : K := s * xd + c * xq
theorem clarke_power_invariant_bijection_and_parseval_identity {F : Type u} [OrderedField F] [NonSquarePosClass F (3 : F)] (va vb vc ia ib ic y_α y_β y_0 : QuadExt F (3 : F)) :
    let v_α := quadClarkeAlpha va vb vc; let v_β := quadClarkeBeta vb vc; let v_0 := quadClarkeZero va vb vc;
    let i_α := quadClarkeAlpha ia ib ic; let i_β := quadClarkeBeta ib ic; let i_0 := quadClarkeZero ia ib ic;
    let a' := invQuadClarkeA y_α y_0; let b' := invQuadClarkeB y_α y_β y_0; let c' := invQuadClarkeC y_α y_β y_0;
    (invQuadClarkeA v_α v_0 = va ∧ invQuadClarkeB v_α v_β v_0 = vb ∧ invQuadClarkeC v_α v_β v_0 = vc) ∧
    (quadClarkeAlpha a' b' c' = y_α ∧ quadClarkeBeta b' c' = y_β ∧ quadClarkeZero a' b' c' = y_0) ∧
    va * ia + vb * ib + vc * ic = ((3 : QuadExt F (3 : F)) / 2) * (v_α * i_α + v_β * i_β) + 3 * (v_0 * i_0) ∧
    (va + vb + vc = 0 → v_0 = 0 ∧ ((2 : QuadExt F (3 : F)) / 3) * (va * ia + vb * ib + vc * ic) = v_α * i_α + v_β * i_β) := by
  intro v_α v_β v_0 i_α i_β i_0 a' b' c'
  have h0m {L : Type u} [OrderedField L] (a : L) : (0 : L) * a = 0 := (by rw [mul_comm (0 : L) a, mul_zero a]); have h2_ne : (2 : QuadExt F (3 : F)) ≠ 0 := ne_of_gt two_pos
  have h3_ne : (3 : QuadExt F (3 : F)) ≠ 0 := ne_of_gt (OrderedField.lt_trans two_pos (by
    have h : (2 : QuadExt F (3 : F)) + 0 < 2 + 1 :=
      OrderedField.add_lt_add_left (OrderedField.zero_lt_one : (0 : QuadExt F (3 : F)) < 1) 2
    rw [add_zero (2 : QuadExt F (3 : F))] at h; exact h))
  have hrad_sq : (QuadExt.rad : QuadExt F (3 : F)) * QuadExt.rad = 3 := QuadExt.ext
    (by change (0 : F) * 0 + (3 : F) * ((1 : F) * 1) = (3 : F); rw [h0m (0 : F), one_mul (1 : F), mul_one (3 : F), zero_add (3 : F)])
    (by change (0 : F) * 1 + (1 : F) * 0 = ((0 : F) + 0) + 0; rw [mul_one (0 : F), one_mul (0 : F), add_zero (0 : F), add_zero (0 : F)])
  have hneg_eq (u v : QuadExt F (3 : F)) (h : u + v = 0) : v = -u := by rw [← zero_add v, ← neg_add_cancel u, add_assoc (-u) u v, h, add_zero (-u)]
  have hnm (a b : QuadExt F (3 : F)) : (-a) * b = -(a * b) := hneg_eq _ _ (by rw [← add_mul a (-a) b, add_neg_cancel a, h0m b])
  have hmn (a b : QuadExt F (3 : F)) : a * (-b) = -(a * b) := (by rw [mul_comm a (-b), hnm b a, mul_comm b a]); have hnn (a : QuadExt F (3 : F)) : -(-a) = a := (hneg_eq (-a) a (neg_add_cancel a)).symm
  have hna (a b : QuadExt F (3 : F)) : -(a + b) = -a + -b := (hneg_eq (a + b) (-a + -b) (by rw [add_comm (-a) (-b), add_assoc a b (-b + -a), ← add_assoc b (-b) (-a), add_neg_cancel b, zero_add (-a), add_neg_cancel a])).symm
  have hadd4 (a b d e : QuadExt F (3 : F)) : (a + b) + (d + e) = (a + d) + (b + e) := by rw [add_assoc a b (d + e), ← add_assoc b d e, add_comm b d, add_assoc d b e, ← add_assoc a d (b + e)]
  have h2m (x : QuadExt F (3 : F)) : (2 : QuadExt F (3 : F)) * x = x + x := (by change (1 + 1) * x = x + x; rw [add_mul 1 1 x, one_mul x]); have h3m (x : QuadExt F (3 : F)) : (3 : QuadExt F (3 : F)) * x = 2 * x + x := (by change (2 + 1) * x = 2 * x + x; rw [add_mul 2 1 x, one_mul x])
  have hmul_div (b a : QuadExt F (3 : F)) (hb : b ≠ 0) : b * (a / b) = a := (by rw [mul_comm b (a / b), div_mul_cancel a hb]); have hcancel_l (c a b : QuadExt F (3 : F)) (hc : c ≠ 0) (h : c * a = c * b) : a = b := eq_of_mul_right_cancel hc (by rw [mul_comm a c, mul_comm b c, h])
  have hmul_sub (p x y : QuadExt F (3 : F)) : p * (x - y) = p * x - p * y := by rw [sub_eq_add_neg x y, mul_add p x (-y), hmn p y, ← sub_eq_add_neg (p * x) (p * y)]
  have hapb_add (u v : QuadExt F (3 : F)) : (u + v) + (u - v) = 2 * u := by rw [sub_eq_add_neg u v, hadd4 u v u (-v), add_neg_cancel v, add_zero (u + u), ← h2m u]
  have hapb_sub (u v : QuadExt F (3 : F)) : (u + v) - (u - v) = 2 * v := by rw [sub_eq_add_neg (u + v) (u - v), sub_eq_add_neg u v, hna u (-v), hnn v, hadd4 u v (-u) v, add_neg_cancel u, zero_add (v + v), ← h2m v]
  have hright (z_α z_β z_0 : QuadExt F (3 : F)) : quadClarkeAlpha (invQuadClarkeA z_α z_0) (invQuadClarkeB z_α z_β z_0) (invQuadClarkeC z_α z_β z_0) = z_α ∧ quadClarkeBeta (invQuadClarkeB z_α z_β z_0) (invQuadClarkeC z_α z_β z_0) = z_β ∧ quadClarkeZero (invQuadClarkeA z_α z_0) (invQuadClarkeB z_α z_β z_0) (invQuadClarkeC z_α z_β z_0) = z_0 := by
    have hbc_add : invQuadClarkeB z_α z_β z_0 + invQuadClarkeC z_α z_β z_0 = 2 * z_0 - z_α := by unfold invQuadClarkeB invQuadClarkeC; rw [hapb_add (z_0 - z_α / 2) ((QuadExt.rad * z_β) / 2), hmul_sub 2 z_0 (z_α / 2), hmul_div 2 z_α h2_ne]
    have hbc_sub : invQuadClarkeB z_α z_β z_0 - invQuadClarkeC z_α z_β z_0 = QuadExt.rad * z_β := by unfold invQuadClarkeB invQuadClarkeC; rw [hapb_sub (z_0 - z_α / 2) ((QuadExt.rad * z_β) / 2), hmul_div 2 (QuadExt.rad * z_β) h2_ne]
    refine ⟨eq_of_mul_right_cancel h3_ne ?_, eq_of_mul_right_cancel h3_ne ?_, eq_of_mul_right_cancel h3_ne ?_⟩
    · unfold quadClarkeAlpha invQuadClarkeA; rw [div_mul_cancel _ h3_ne, sub_eq_add_neg (2 * (z_α + z_0) - _) _, sub_eq_add_neg (2 * (z_α + z_0)) _, add_assoc (2 * (z_α + z_0)) _ _, ← hna _ _, hbc_add, sub_eq_add_neg (2 * z_0) z_α, hna (2 * z_0) (-z_α), hnn z_α, mul_add 2 z_α z_0, add_comm (-(2 * z_0)) z_α, hadd4 (2 * z_α) (2 * z_0) z_α (-(2 * z_0)), add_neg_cancel (2 * z_0), add_zero (2 * z_α + z_α), ← h3m z_α, mul_comm 3 z_α]
    · unfold quadClarkeBeta; rw [div_mul_cancel _ h3_ne, hbc_sub, ← mul_assoc QuadExt.rad QuadExt.rad z_β, hrad_sq, mul_comm 3 z_β]
    · unfold quadClarkeZero invQuadClarkeA; rw [div_mul_cancel _ h3_ne, add_assoc (z_α + z_0) _ _, hbc_add, sub_eq_add_neg (2 * z_0) z_α, add_comm (2 * z_0) (-z_α), hadd4 z_α z_0 (-z_α) (2 * z_0), add_neg_cancel z_α, zero_add (z_0 + 2 * z_0), add_comm z_0 (2 * z_0), ← h3m z_0, mul_comm 3 z_0]
  have hleft (xa xb xc : QuadExt F (3 : F)) : invQuadClarkeA (quadClarkeAlpha xa xb xc) (quadClarkeZero xa xb xc) = xa ∧ invQuadClarkeB (quadClarkeAlpha xa xb xc) (quadClarkeBeta xb xc) (quadClarkeZero xa xb xc) = xb ∧ invQuadClarkeC (quadClarkeAlpha xa xb xc) (quadClarkeBeta xb xc) (quadClarkeZero xa xb xc) = xc := by
    let xα := quadClarkeAlpha xa xb xc; let xβ := quadClarkeBeta xb xc; let x0 := quadClarkeZero xa xb xc; let b1 := invQuadClarkeB xα xβ x0; let c1 := invQuadClarkeC xα xβ x0
    have ha : invQuadClarkeA xα x0 = xa := eq_of_mul_right_cancel h3_ne (by change ((2 * xa - xb - xc) / 3 + (xa + xb + xc) / 3) * 3 = xa * 3; rw [add_mul _ _ 3, div_mul_cancel _ h3_ne, div_mul_cancel _ h3_ne, sub_eq_add_neg (2 * xa - xb) xc, sub_eq_add_neg (2 * xa) xb, add_assoc (2 * xa) (-xb) (-xc), ← hna xb xc, add_assoc xa xb xc, hadd4 (2 * xa) (-(xb + xc)) xa (xb + xc), neg_add_cancel (xb + xc), add_zero (2 * xa + xa), ← h3m xa, mul_comm 3 xa])
    have hr : quadClarkeAlpha (invQuadClarkeA xα x0) b1 c1 = xα ∧ quadClarkeBeta b1 c1 = xβ ∧ quadClarkeZero (invQuadClarkeA xα x0) b1 c1 = x0 := hright xα xβ x0
    have hz : (xa + b1 + c1) / 3 * 3 = (xa + xb + xc) / 3 * 3 := by change quadClarkeZero xa b1 c1 * 3 = x0 * 3; rw [← ha, hr.2.2]
    rw [div_mul_cancel _ h3_ne, div_mul_cancel _ h3_ne, add_assoc xa b1 c1, add_assoc xa xb xc] at hz
    have hsum : b1 + c1 = xb + xc := by rw [← zero_add (b1 + c1), ← neg_add_cancel xa, add_assoc (-xa) xa (b1 + c1), hz, ← add_assoc (-xa) xa (xb + xc), neg_add_cancel xa, zero_add (xb + xc)]
    have hb3 : QuadExt.rad * ((QuadExt.rad * (b1 - c1)) / 3 * 3) = QuadExt.rad * ((QuadExt.rad * (xb - xc)) / 3 * 3) := by change QuadExt.rad * (quadClarkeBeta b1 c1 * 3) = QuadExt.rad * (xβ * 3); rw [hr.2.1]
    rw [div_mul_cancel _ h3_ne, div_mul_cancel _ h3_ne, ← mul_assoc QuadExt.rad QuadExt.rad (b1 - c1), ← mul_assoc QuadExt.rad QuadExt.rad (xb - xc), hrad_sq] at hb3
    have hdiff : b1 - c1 = xb - xc := hcancel_l 3 (b1 - c1) (xb - xc) h3_ne hb3
    exact ⟨ha, hcancel_l 2 b1 xb h2_ne (by rw [← hapb_add b1 c1, hsum, hdiff, hapb_add xb xc]), hcancel_l 2 c1 xc h2_ne (by rw [← hapb_sub b1 c1, hsum, hdiff, hapb_sub xb xc])⟩
  have hv : invQuadClarkeA v_α v_0 = va ∧ invQuadClarkeB v_α v_β v_0 = vb ∧ invQuadClarkeC v_α v_β v_0 = vc := hleft va vb vc
  have hi : invQuadClarkeA i_α i_0 = ia ∧ invQuadClarkeB i_α i_β i_0 = ib ∧ invQuadClarkeC i_α i_β i_0 = ic := hleft ia ib ic
  have hexp_add (a b d e : QuadExt F (3 : F)) : (a + b) * (d + e) = (a * d + b * e) + (a * e + b * d) := by rw [add_mul a b (d + e), mul_add a d e, mul_add b d e, add_comm (b * d) (b * e), hadd4 (a * d) (a * e) (b * e) (b * d)]
  have hexp_sub (a b d e : QuadExt F (3 : F)) : (a - b) * (d - e) = (a * d + b * e) - (a * e + b * d) := by rw [sub_eq_add_neg a b, sub_eq_add_neg d e, hexp_add a (-b) d (-e), hnm b (-e), hmn b e, hnn (b * e), hmn a e, hnm b d, ← hna (a * e) (b * d), ← sub_eq_add_neg (a * d + b * e) (a * e + b * d)]
  have hbc_pwr : 2 * (vb * ib + vc * ic) = (2 * v_0 - v_α) * (2 * i_0 - i_α) + 3 * (v_β * i_β) := by
    rw [← hv.2.1, ← hv.2.2, ← hi.2.1, ← hi.2.2]; unfold invQuadClarkeB invQuadClarkeC
    rw [hexp_add (v_0 - v_α / 2) ((QuadExt.rad * v_β) / 2) (i_0 - i_α / 2) ((QuadExt.rad * i_β) / 2),
        hexp_sub (v_0 - v_α / 2) ((QuadExt.rad * v_β) / 2) (i_0 - i_α / 2) ((QuadExt.rad * i_β) / 2),
        hapb_add ((v_0 - v_α / 2) * (i_0 - i_α / 2) + ((QuadExt.rad * v_β) / 2) * ((QuadExt.rad * i_β) / 2))
                 ((v_0 - v_α / 2) * ((QuadExt.rad * i_β) / 2) + ((QuadExt.rad * v_β) / 2) * (i_0 - i_α / 2)),
        mul_add 2 _ _, mul_add 2 (2 * _) (2 * _), ← mul_assoc 2 2 ((v_0 - v_α / 2) * (i_0 - i_α / 2)), ← mul_assoc 2 2 (((QuadExt.rad * v_β) / 2) * ((QuadExt.rad * i_β) / 2)), ← mul_mul_mul_comm 2 (v_0 - v_α / 2) 2 (i_0 - i_α / 2), ← mul_mul_mul_comm 2 ((QuadExt.rad * v_β) / 2) 2 ((QuadExt.rad * i_β) / 2), hmul_sub 2 v_0 (v_α / 2), hmul_div 2 v_α h2_ne, hmul_sub 2 i_0 (i_α / 2), hmul_div 2 i_α h2_ne, hmul_div 2 (QuadExt.rad * v_β) h2_ne, hmul_div 2 (QuadExt.rad * i_β) h2_ne, mul_mul_mul_comm QuadExt.rad v_β QuadExt.rad i_β, hrad_sq]
  have hcross : (2 * v_0) * i_α + v_α * (2 * i_0) = 2 * (v_α * i_0 + v_0 * i_α) := (by rw [mul_assoc 2 v_0 i_α, ← mul_assoc v_α 2 i_0, mul_comm v_α 2, mul_assoc 2 v_α i_0, add_comm (2 * (v_0 * i_α)) _, ← mul_add 2 _ _]); have h23q : 2 * (v_0 * i_0) + (2 * 2) * (v_0 * i_0) = 2 * (3 * (v_0 * i_0)) := (by rw [h3m (v_0 * i_0), mul_add 2 (2 * (v_0 * i_0)) (v_0 * i_0), ← mul_assoc 2 2 (v_0 * i_0), add_comm ((2 * 2) * (v_0 * i_0)) _])
  have ha_bc : 2 * (va * ia) + (2 * v_0 - v_α) * (2 * i_0 - i_α) = 3 * (v_α * i_α) + 2 * (3 * (v_0 * i_0)) := by
    rw [← hv.1, ← hi.1]; unfold invQuadClarkeA
    rw [hexp_add v_α v_0 i_α i_0, mul_add 2 _ _, hexp_sub (2 * v_0) v_α (2 * i_0) i_α, hcross, sub_eq_add_neg _ (2 * (v_α * i_0 + v_0 * i_α)), hadd4 _ (2 * (v_α * i_0 + v_0 * i_α)) _ (-(2 * (v_α * i_0 + v_0 * i_α))), add_neg_cancel (2 * (v_α * i_0 + v_0 * i_α)), add_zero, mul_add 2 (v_α * i_α) (v_0 * i_0), mul_mul_mul_comm 2 v_0 2 i_0, add_comm ((2 * 2) * (v_0 * i_0)) (v_α * i_α), hadd4 (2 * (v_α * i_α)) (2 * (v_0 * i_0)) (v_α * i_α) ((2 * 2) * (v_0 * i_0)), ← h3m (v_α * i_α), h23q]
  have hpwr : va * ia + vb * ib + vc * ic = ((3 : QuadExt F (3 : F)) / 2) * (v_α * i_α + v_β * i_β) + 3 * (v_0 * i_0) := hcancel_l 2 _ _ h2_ne (by rw [add_assoc (va * ia) (vb * ib) (vc * ic), mul_add 2 (va * ia) _, hbc_pwr, ← add_assoc (2 * (va * ia)) _ (3 * (v_β * i_β)), ha_bc, add_assoc (3 * (v_α * i_α)) _ (3 * (v_β * i_β)), add_comm (2 * (3 * (v_0 * i_0))) (3 * (v_β * i_β)), ← add_assoc (3 * (v_α * i_α)) (3 * (v_β * i_β)) _, ← mul_add 3 (v_α * i_α) (v_β * i_β), mul_add 2 (((3 : QuadExt F (3 : F)) / 2) * (v_α * i_α + v_β * i_β)) _, ← mul_assoc 2 ((3 : QuadExt F (3 : F)) / 2) _, hmul_div 2 3 h2_ne])
  refine ⟨hv, hright y_α y_β y_0, hpwr, fun hbal => ?_⟩
  have hv0 : v_0 = 0 := (by change (va + vb + vc) / 3 = 0; rw [hbal, div_eq_mul_inv 0 3, h0m (inv 3)]); have h23_32 : ((2 : QuadExt F (3 : F)) / 3) * ((3 : QuadExt F (3 : F)) / 2) = 1 := eq_of_mul_right_cancel h2_ne (by rw [mul_assoc ((2 : QuadExt F (3 : F)) / 3) (3 / 2) 2, div_mul_cancel 3 h2_ne, div_mul_cancel 2 h3_ne, one_mul 2])
  refine ⟨hv0, ?_⟩
  rw [hpwr, hv0, h0m i_0, mul_zero 3, add_zero (((3 : QuadExt F (3 : F)) / 2) * (v_α * i_α + v_β * i_β)), ← mul_assoc ((2 : QuadExt F (3 : F)) / 3) ((3 : QuadExt F (3 : F)) / 2) (v_α * i_α + v_β * i_β), h23_32, one_mul (v_α * i_α + v_β * i_β)]
theorem park_synchronous_frame_active_reactive_power_invariance {K : Type u} [NonOrderedField K] (c s v_α v_β i_α i_β v_d0 v_q0 : K) (hunit : c * c + s * s = 1) :
    let v_d := nofParkD c s v_α v_β; let v_q := nofParkQ c s v_α v_β; let i_d := nofParkD c s i_α i_β; let i_q := nofParkQ c s i_α i_β;
    (invNofParkAlpha c s v_d v_q = v_α ∧ invNofParkBeta c s v_d v_q = v_β) ∧
    (nofParkD c s (invNofParkAlpha c s v_d0 v_q0) (invNofParkBeta c s v_d0 v_q0) = v_d0 ∧ nofParkQ c s (invNofParkAlpha c s v_d0 v_q0) (invNofParkBeta c s v_d0 v_q0) = v_q0) ∧
    v_d * i_d + v_q * i_q = v_α * i_α + v_β * i_β ∧ v_q * i_d - v_d * i_q = v_β * i_α - v_α * i_β := by
  intro v_d v_q i_d i_q
  have h0m (a : K) : (0 : K) * a = 0 :=
    calc (0 : K) * a
      _ = -(0 * a) + (0 + 0) * a := by rw [NonOrderedField.right_distrib 0 0 a, ← add_assoc (-(0 * a)) (0 * a) (0 * a), neg_add_cancel (0 * a), zero_add (0 * a)]
      _ = 0 := by rw [zero_add (0 : K), neg_add_cancel (0 * a)]
  have hm0 (a : K) : a * 0 = 0 := (by rw [mul_comm a 0, h0m a]); have hneg_eq (u v : K) (h : u + v = 0) : v = -u := (by rw [← zero_add v, ← neg_add_cancel u, add_assoc (-u) u v, h, add_zero (-u)])
  have hnm (a b : K) : (-a) * b = -(a * b) := hneg_eq _ _ (by rw [← NonOrderedField.right_distrib a (-a) b, add_neg_cancel a, h0m b])
  have hmn (a b : K) : a * (-b) = -(a * b) := (by rw [mul_comm a (-b), hnm b a, mul_comm b a]); have hnn (a : K) : -(-a) = a := (hneg_eq (-a) a (neg_add_cancel a)).symm
  have hna (a b : K) : -(a + b) = -a + -b := (hneg_eq (a + b) (-a + -b) (by rw [add_comm (-a) (-b), add_assoc a b (-b + -a), ← add_assoc b (-b) (-a), add_neg_cancel b, zero_add (-a), add_neg_cancel a])).symm
  have hadd4 (a b d e : K) : (a + b) + (d + e) = (a + d) + (b + e) := by rw [add_assoc a b (d + e), ← add_assoc b d e, add_comm b d, add_assoc d b e, ← add_assoc a d (b + e)]
  have hmul4 (a b d e : K) : (a * b) * (d * e) = (a * d) * (b * e) := by rw [mul_assoc a b (d * e), ← mul_assoc b d e, mul_comm b d, mul_assoc d b e, ← mul_assoc a d (b * e)]
  have horth (c' s' : K) (hcs : c' * c' + s' * s' = 1) (u1 u2 w1 w2 : K) : nofParkD c' s' u1 u2 * nofParkD c' s' w1 w2 + nofParkQ c' s' u1 u2 * nofParkQ c' s' w1 w2 = u1 * w1 + u2 * w2 := by
    unfold nofParkD nofParkQ; have hns_sq : (-s') * (-s') = s' * s' := (by rw [hnm s' (-s'), hmn s' s', hnn (s' * s')]); have hnsc : (-s') * c' = -(c' * s') := (by rw [hnm s' c', mul_comm s' c']); have hcns : c' * (-s') = -(s' * c') := (by rw [hmn c' s', mul_comm c' s'])
    rw [NonOrderedField.right_distrib (c' * u1) (s' * u2) _, mul_add (c' * u1) _ _, mul_add (s' * u2) _ _, NonOrderedField.right_distrib ((-s') * u1) (c' * u2) _, mul_add ((-s') * u1) _ _, mul_add (c' * u2) _ _, hmul4 c' u1 c' w1, hmul4 c' u1 s' w2, hmul4 s' u2 c' w1, hmul4 s' u2 s' w2, hmul4 (-s') u1 (-s') w1, hmul4 (-s') u1 c' w2, hmul4 c' u2 (-s') w1, hmul4 c' u2 c' w2, hns_sq, hnsc, hcns, hadd4 _ _ ((s' * s') * (u1 * w1) + (-(c' * s')) * (u1 * w2)) _, hadd4 ((c' * c') * (u1 * w1)) _ _ _, hadd4 ((s' * c') * (u2 * w1)) _ _ _, ← NonOrderedField.right_distrib (c' * c') (s' * s') (u1 * w1), ← NonOrderedField.right_distrib (c' * s') (-(c' * s')) (u1 * w2), ← NonOrderedField.right_distrib (s' * c') (-(s' * c')) (u2 * w1), ← NonOrderedField.right_distrib (s' * s') (c' * c') (u2 * w2), add_comm (s' * s') (c' * c'), hcs, add_neg_cancel (c' * s'), add_neg_cancel (s' * c'), one_mul (u1 * w1), one_mul (u2 * w2), h0m (u1 * w2), h0m (u2 * w1), add_zero (u1 * w1), zero_add (u2 * w2)]
  have hleft (c' s' : K) (hcs : c' * c' + s' * s' = 1) (u1 u2 : K) : invNofParkAlpha c' s' (nofParkD c' s' u1 u2) (nofParkQ c' s' u1 u2) = u1 ∧ invNofParkBeta c' s' (nofParkD c' s' u1 u2) (nofParkQ c' s' u1 u2) = u2 := by
    have h1 := horth c' s' hcs u1 u2 1 0; have h2 := horth c' s' hcs u1 u2 0 1
    have hpD10 : nofParkD c' s' 1 0 = c' := (by unfold nofParkD; rw [mul_one c', hm0 s', add_zero c']); have hpQ10 : nofParkQ c' s' 1 0 = -s' := (by unfold nofParkQ; rw [mul_one (-s'), hm0 c', add_zero (-s')])
    have hpD01 : nofParkD c' s' 0 1 = s' := (by unfold nofParkD; rw [hm0 c', mul_one s', zero_add s']); have hpQ01 : nofParkQ c' s' 0 1 = c' := (by unfold nofParkQ; rw [hm0 (-s'), mul_one c', zero_add c'])
    rw [hpD10, hpQ10, mul_comm (nofParkD c' s' u1 u2) c', hmn (nofParkQ c' s' u1 u2) s', mul_comm (nofParkQ c' s' u1 u2) s', ← sub_eq_add_neg (c' * nofParkD c' s' u1 u2) (s' * nofParkQ c' s' u1 u2), mul_one u1, hm0 u2, add_zero u1] at h1
    rw [hpD01, hpQ01, mul_comm (nofParkD c' s' u1 u2) s', mul_comm (nofParkQ c' s' u1 u2) c', hm0 u1, mul_one u2, zero_add u2] at h2; exact ⟨h1, h2⟩
  have hcs_neg : c * c + (-s) * (-s) = 1 := (by rw [hnm s (-s), hmn s s, hnn (s * s), hunit]); have hiB : invNofParkBeta c s v_d0 v_q0 = nofParkQ c (-s) v_d0 v_q0 := (by unfold invNofParkBeta nofParkQ; rw [hnn s])
  have hiA : invNofParkAlpha c s v_d0 v_q0 = nofParkD c (-s) v_d0 v_q0 := (by unfold invNofParkAlpha nofParkD; rw [sub_eq_add_neg (c * v_d0) (s * v_q0), hnm s v_q0]); have hpD_i (x y : K) : nofParkD c s x y = invNofParkAlpha c (-s) x y := (by unfold nofParkD invNofParkAlpha; rw [sub_eq_add_neg (c * x) ((-s) * y), hnm s y, hnn (s * y)])
  have hrp := horth c s hunit v_α v_β i_β (-i_α); have hpDp : nofParkD c s i_β (-i_α) = nofParkQ c s i_α i_β := (by unfold nofParkD nofParkQ; rw [hmn s i_α, hnm s i_α, add_comm (c * i_β) (-(s * i_α))]); have hpQp : nofParkQ c s i_β (-i_α) = -(nofParkD c s i_α i_β) := (by unfold nofParkQ nofParkD; rw [hnm s i_β, hmn c i_α, add_comm (-(s * i_β)) (-(c * i_α)), ← hna (c * i_α) (s * i_β)]); rw [hpDp, hpQp] at hrp
  have hrp2 : -(nofParkD c s v_α v_β * nofParkQ c s i_α i_β + nofParkQ c s v_α v_β * -(nofParkD c s i_α i_β)) = -(v_α * i_β + v_β * (-i_α)) := (by rw [hrp]); have hnf (a b d : K) : -(a + b * (-d)) = b * d - a := (by rw [hmn b d, hna a (-(b * d)), hnn (b * d), add_comm (-a) (b * d), ← sub_eq_add_neg (b * d) a]); rw [hnf _ (nofParkQ c s v_α v_β) (nofParkD c s i_α i_β), hnf (v_α * i_β) v_β i_α] at hrp2
  exact ⟨hleft c s hunit v_α v_β, ⟨by rw [hiA, hiB, hpD_i]; exact (hleft c (-s) hcs_neg v_d0 v_q0).1, by rw [hiA, hiB]; exact (hleft c (-s) hcs_neg v_d0 v_q0).2⟩, horth c s hunit v_α v_β i_α i_β, hrp2⟩
end AxiomaticCircuits

namespace AxiomaticCircuits

/-- Kurokawa power-wave reflection-balance identity over `[OrderedField F]`: for `0 < Zs.re`,
    `Zs + ZL ≠ ComplexExt.zero`, and `Γ = (ZL - ComplexExt.conj Zs) / (ZL + Zs)`,
    `1 - ComplexExt.normSq Γ = (4 * Zs.re * ZL.re) / ComplexExt.normSq (ZL + Zs)`. -/
theorem complexExt_kurokawa_power_wave_reflection_balance
    {F : Type u} [OrderedField F] (Zs ZL : ComplexExt F)
    (hZs : (0 : F) < Zs.re) (hSum : Zs + ZL ≠ ComplexExt.zero) :
    let Γ : ComplexExt F := (ZL - ComplexExt.conj Zs) / (ZL + Zs)
    (1 : F) - ComplexExt.normSq Γ =
      ((4 : F) * Zs.re * ZL.re) / ComplexExt.normSq (ZL + Zs) := by
  intro Γ
  have _ : Zs.re ≠ 0 := ne_of_gt hZs
  have hDenZ : ZL + Zs ≠ ComplexExt.zero := fun h => hSum ((ComplexExt.add_comm Zs ZL).trans h)
  have hDen : ComplexExt.normSq (ZL + Zs) ≠ 0 := ne_of_gt (ComplexExt.normSq_pos_of_ne_zero hDenZ)
  have hGammaMul : Γ * (ZL + Zs) = ZL - ComplexExt.conj Zs := by
    show ((ZL - ComplexExt.conj Zs) * ComplexExt.inv (ZL + Zs)) * (ZL + Zs) = ZL - ComplexExt.conj Zs
    rw [ComplexExt.mul_assoc, ComplexExt.inv_mul_cancel hDenZ, ComplexExt.mul_one]
  have hNormMul : ComplexExt.normSq (ZL + Zs) * ComplexExt.normSq Γ =
      ComplexExt.normSq (ZL - ComplexExt.conj Zs) := by
    rw [mul_comm, ← ComplexExt.normSq_mul, hGammaMul]
  have hImEq : (ZL - ComplexExt.conj Zs).im = ZL.im + Zs.im := by
    show ZL.im - (-Zs.im) = ZL.im + Zs.im; rw [sub_eq_add_neg, neg_neg]
  have hTwo : ∀ x : F, x + x = (2 : F) * x := fun x => by
    show x + x = ((1 : F) + 1) * x; rw [add_mul, one_mul]
  have hSumRe : (ZL.re + Zs.re) + (ZL.re - Zs.re) = (2 : F) * ZL.re := by
    rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, hTwo]
  have hDiffRe : (ZL.re + Zs.re) - (ZL.re - Zs.re) = (2 : F) * Zs.re := by
    rw [sub_eq_add_neg ZL.re Zs.re, ← sub_add_sub_comm, sub_self, zero_add,
        sub_eq_add_neg Zs.re (-Zs.re), neg_neg, hTwo]
  have hTwoTwo : (2 : F) * (2 : F) = (4 : F) := by
    show (2 : F) * ((1 : F) + 1) = (2 : F) + (2 : F); rw [mul_add, mul_one]
  have hQuad : sq (ZL.re + Zs.re) - sq (ZL.re - Zs.re) = (4 : F) * Zs.re * ZL.re := by
    calc sq (ZL.re + Zs.re) - sq (ZL.re - Zs.re)
      _ = ((ZL.re + Zs.re) * (ZL.re + Zs.re) - (ZL.re + Zs.re) * (ZL.re - Zs.re)) +
            ((ZL.re + Zs.re) * (ZL.re - Zs.re) - (ZL.re - Zs.re) * (ZL.re - Zs.re)) :=
        (sub_add_sub_cancel _ _ _).symm
      _ = ((ZL.re + Zs.re) + (ZL.re - Zs.re)) * ((ZL.re + Zs.re) - (ZL.re - Zs.re)) := by
        rw [← mul_sub (ZL.re + Zs.re), mul_comm (ZL.re + Zs.re) (ZL.re - Zs.re),
            ← mul_sub (ZL.re - Zs.re), ← add_mul]
      _ = ((2 : F) * (2 : F)) * (ZL.re * Zs.re) := by rw [hSumRe, hDiffRe, mul_mul_mul_comm]
      _ = (4 : F) * Zs.re * ZL.re := by rw [hTwoTwo, mul_comm ZL.re Zs.re, ← mul_assoc]
  apply (eq_div_iff_mul_eq hDen).mpr
  rw [mul_sub, mul_one, hNormMul]
  show (sq (ZL.re + Zs.re) + sq (ZL.im + Zs.im)) -
         (sq (ZL.re - Zs.re) + sq (ZL - ComplexExt.conj Zs).im) = (4 : F) * Zs.re * ZL.re
  rw [hImEq, ← sub_add_sub_comm, sub_self, add_zero, hQuad]

/-- Unique global maximum power transfer at complex conjugate match `ZL = ComplexExt.conj Zs`:
    for passive load (`0 ≤ ZL.re`) and active source (`0 < Zs.re`, `0 < VrmsSq`),
    `P_load ≤ P_avail`, `0 ≤ ComplexExt.normSq Γ ≤ 1`, and `P_load = P_avail ↔ ZL = ComplexExt.conj Zs`. -/
theorem complexExt_conjugate_match_unique_global_power_maximum
    {F : Type u} [OrderedField F] (Zs ZL : ComplexExt F) (VrmsSq : F)
    (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) (hV : (0 : F) < VrmsSq) :
    let Γ : ComplexExt F := (ZL - ComplexExt.conj Zs) / (ZL + Zs)
    let P_load : F := VrmsSq * ZL.re / ComplexExt.normSq (ZL + Zs)
    let P_avail : F := VrmsSq / ((4 : F) * Zs.re)
    P_load ≤ P_avail ∧ (0 : F) ≤ ComplexExt.normSq Γ ∧
      ComplexExt.normSq Γ ≤ (1 : F) ∧ (P_load = P_avail ↔ ZL = ComplexExt.conj Zs) := by
  intro Γ P_load P_avail
  have hLeOfAdd : ∀ {a b c : F}, a + b = c → (0 : F) ≤ b → a ≤ c := fun {a b c} hEq hb => by
    cases (le_iff_lt_or_eq 0 b).mp hb with
    | inl hlt =>
      have h1 : a + 0 < a + b := OrderedField.add_lt_add_left hlt a
      rw [add_zero, hEq] at h1; exact le_of_lt h1
    | inr h0 => rw [← hEq, ← h0, add_zero]; exact le_refl a
  have hSum : Zs + ZL ≠ ComplexExt.zero := fun h =>
    ne_of_gt (add_pos_of_pos_of_nonneg hZs hZL) (congrArg ComplexExt.re h)
  have hDenZ : ZL + Zs ≠ ComplexExt.zero := fun h => hSum ((ComplexExt.add_comm Zs ZL).trans h)
  have hDenPos : (0 : F) < ComplexExt.normSq (ZL + Zs) := ComplexExt.normSq_pos_of_ne_zero hDenZ
  have h4ZsPos : (0 : F) < (4 : F) * Zs.re := OrderedField.mul_pos four_pos hZs
  have hPavailPos : (0 : F) < P_avail := div_pos hV h4ZsPos
  have hKur : (1 : F) - ComplexExt.normSq Γ =
      ((4 : F) * Zs.re * ZL.re) / ComplexExt.normSq (ZL + Zs) :=
    complexExt_kurokawa_power_wave_reflection_balance Zs ZL hZs hSum
  have hOneSubNonneg : (0 : F) ≤ (1 : F) - ComplexExt.normSq Γ := by
    rw [hKur, div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt h4ZsPos) hZL) (le_of_lt (inv_pos hDenPos))
  have hBridge : P_avail * ((1 : F) - ComplexExt.normSq Γ) = P_load := by
    show (VrmsSq / ((4 : F) * Zs.re)) * ((1 : F) - ComplexExt.normSq Γ) = P_load
    rw [hKur, ord_mul_div_assoc, ← mul_assoc (VrmsSq / ((4 : F) * Zs.re)) ((4 : F) * Zs.re) ZL.re,
        div_mul_cancel VrmsSq (ne_of_gt h4ZsPos)]
  have hBal : P_load + P_avail * ComplexExt.normSq Γ = P_avail := by
    rw [← hBridge, mul_sub, mul_one, sub_add_cancel]
  have hGammaNonneg : (0 : F) ≤ ComplexExt.normSq Γ := ComplexExt.normSq_nonneg Γ
  have hGammaLeOne : ComplexExt.normSq Γ ≤ (1 : F) :=
    hLeOfAdd ((add_comm _ _).trans (sub_add_cancel 1 (ComplexExt.normSq Γ))) hOneSubNonneg
  have hPloadLe : P_load ≤ P_avail :=
    hLeOfAdd hBal (mul_nonneg (le_of_lt hPavailPos) hGammaNonneg)
  refine ⟨hPloadLe, hGammaNonneg, hGammaLeOne, ⟨fun hEq => ?_, fun hMatch => ?_⟩⟩
  · have hLoss0 : P_avail * ComplexExt.normSq Γ = 0 :=
      add_left_cancel (a := P_load) (by rw [hBal, add_zero, hEq])
    have hGamma0 : Γ = ComplexExt.zero := ComplexExt.normSq_eq_zero_iff.mp
      (eq_of_mul_right_cancel (ne_of_gt hPavailPos) (by rw [mul_comm, hLoss0, zero_mul]))
    have hSub0 : ZL - ComplexExt.conj Zs = ComplexExt.zero := by
      calc ZL - ComplexExt.conj Zs
        _ = ((ZL - ComplexExt.conj Zs) * ComplexExt.inv (ZL + Zs)) * (ZL + Zs) := by
          rw [ComplexExt.mul_assoc, ComplexExt.inv_mul_cancel hDenZ, ComplexExt.mul_one]
        _ = ComplexExt.zero * (ZL + Zs) := by show Γ * (ZL + Zs) = _; rw [hGamma0]
        _ = ComplexExt.zero := by rw [ComplexExt.mul_comm, ComplexExt.mul_zero]
    exact ComplexExt.ext (sub_eq_zero_iff.mp (congrArg ComplexExt.re hSub0))
      (sub_eq_zero_iff.mp (congrArg ComplexExt.im hSub0))
  · have hGamma0 : Γ = ComplexExt.zero := by
      show (ZL - ComplexExt.conj Zs) * ComplexExt.inv (ZL + Zs) = ComplexExt.zero
      rw [hMatch, ComplexExt.sub_def, ComplexExt.add_neg_cancel, ComplexExt.mul_comm, ComplexExt.mul_zero]
    rw [← hBal, hGamma0, ComplexExt.normSq_zero, mul_zero, add_zero]

end AxiomaticCircuits

namespace AxiomaticCircuits
/-- **Manley–Rowe Upper-Sideband Upconverter Unconditional Stability and Gain**:
    Sum-frequency mixing (`ω_u = ω_p + ω_s`) with `P_u < 0` forces `P_s > 0` and gain `> 1`. -/
theorem manley_rowe_upper_sideband_upconverter_unconditional_stability_and_gain
    {F : Type u} [OrderedField F] (ω_p ω_s ω_u P_p P_s P_u : F)
    (hω_p : ω_p > 0) (hω_s : ω_s > 0) (h_match : ω_u = ω_p + ω_s)
    (h_mr : P_s / ω_s + P_u / ω_u = 0) (h_balance : P_p + P_s + P_u = 0) (hP_u : P_u < 0) :
    let P_out : F := -P_u
    P_out = P_p + P_s ∧ P_s > 0 ∧ P_out / P_s = (ω_p + ω_s) / ω_s ∧
      P_out / P_s = 1 + ω_p / ω_s ∧ P_out / P_s > 1 := by
  intro P_out
  have h_add_neg : ∀ x : F, x + -x = 0 := fun x => add_neg_cancel x
  have h_eq_neg : ∀ {a b : F}, a + b = 0 → a = -b := fun {a b} hab => by
    have h1 : (a + b) + -b = 0 + -b := by rw [hab]
    rw [add_assoc, h_add_neg, add_zero, zero_add] at h1; exact h1
  have h_neg_pos : ∀ {x : F}, x < 0 → (0 : F) < -x := fun {x} hx => neg_pos_of_neg hx
  have h_pos_mul : ∀ {a b : F}, (0 : F) < b * a → (0 : F) < b → (0 : F) < a := fun {a b} hba hb => by
    cases OrderedField.lt_trichotomy a 0 with
    | inl ha =>
      have h1 : (0 : F) < -(b * a) := by rw [← mul_neg b a]; exact OrderedField.mul_pos hb (h_neg_pos ha)
      have h2 : b * a + 0 < b * a + -(b * a) := OrderedField.add_lt_add_left h1 (b * a)
      rw [add_zero, h_add_neg] at h2; exact False.elim (ne_of_gt (OrderedField.lt_trans hba h2) rfl)
    | inr hr => cases hr with
      | inl h0 => rw [h0, mul_zero] at hba; exact False.elim (ne_of_gt hba rfl)
      | inr hp => exact hp
  have h_div_mul : ∀ (a : F) {b : F}, b ≠ 0 → (a / b) * b = a := fun a {b} hb => by
    rw [div_eq_mul_inv, mul_assoc, mul_comm (inv b) b, mul_inv_cancel hb, mul_one]
  have hω_u : (0 : F) < ω_u := by
    rw [h_match]; have h1 : ω_p + 0 < ω_p + ω_s := OrderedField.add_lt_add_left hω_s ω_p
    rw [add_zero] at h1; exact OrderedField.lt_trans hω_p h1
  have h_Pu_out : P_u + P_out = 0 := h_add_neg P_u
  have h_mr_out : P_s / ω_s = P_out / ω_u := by
    have h_sum : P_out / ω_u + P_u / ω_u = 0 := by
      rw [add_comm (P_out / ω_u) (P_u / ω_u), div_eq_mul_inv P_u ω_u, div_eq_mul_inv P_out ω_u,
          ← add_mul P_u P_out (inv ω_u), h_Pu_out, zero_mul]
    rw [h_eq_neg h_mr, ← h_eq_neg h_sum]
  have hω_s_ne : ω_s ≠ 0 := ne_of_gt hω_s
  have hP_out_mul : P_out = P_s * (ω_u / ω_s) := by
    rw [div_eq_mul_inv ω_u ω_s, mul_comm ω_u (inv ω_s), ← mul_assoc P_s (inv ω_s) ω_u,
        ← div_eq_mul_inv P_s ω_s, h_mr_out, h_div_mul P_out (ne_of_gt hω_u)]
  have hPs_pos : (0 : F) < P_s := by
    have hc : P_out * ω_s = ω_u * P_s := by
      rw [hP_out_mul, mul_assoc, h_div_mul ω_u hω_s_ne, mul_comm P_s ω_u]
    have h1 : (0 : F) < ω_u * P_s := by rw [← hc]; exact OrderedField.mul_pos (h_neg_pos hP_u) hω_s
    exact h_pos_mul h1 hω_u
  have h_gain_ratio : P_out / P_s = (ω_p + ω_s) / ω_s := by
    rw [hP_out_mul, h_match, div_eq_mul_inv (P_s * ((ω_p + ω_s) / ω_s)) P_s,
        mul_comm P_s ((ω_p + ω_s) / ω_s), mul_assoc,
        mul_inv_cancel (ne_of_gt hPs_pos), mul_one]
  have h_s_inv : ω_s * inv ω_s = 1 := mul_inv_cancel hω_s_ne
  have h_gain_decomp : P_out / P_s = 1 + ω_p / ω_s := by
    rw [h_gain_ratio, div_eq_mul_inv (ω_p + ω_s) ω_s, add_mul ω_p ω_s (inv ω_s),
        ← div_eq_mul_inv ω_p ω_s, h_s_inv, add_comm (ω_p / ω_s) 1]
  have h_gain_gt_one : (1 : F) < P_out / P_s := by
    have h_qp : (0 : F) < ω_s * (ω_p / ω_s) := by rw [mul_comm ω_s (ω_p / ω_s), h_div_mul ω_p hω_s_ne]; exact hω_p
    rw [h_gain_decomp]; have h1 : (1 : F) + 0 < 1 + ω_p / ω_s := OrderedField.add_lt_add_left (h_pos_mul h_qp hω_s) 1
    rw [add_zero] at h1; exact h1
  exact ⟨(h_eq_neg h_balance).symm, hPs_pos, h_gain_ratio, h_gain_decomp, h_gain_gt_one⟩

/-- **Manley–Rowe Lower-Sideband Regenerative Negative-Resistance Dichotomy**:
    Difference-frequency mixing (`ω_p = ω_s + ω_i`) with `P_i < 0` forces `P_s < 0` and `P_p > 0`. -/
theorem manley_rowe_lower_sideband_regenerative_negative_resistance_dichotomy
    {F : Type u} [OrderedField F] (ω_p ω_s ω_i P_p P_s P_i : F)
    (hω_s : ω_s > 0) (hω_i : ω_i > 0) (h_match : ω_p = ω_s + ω_i)
    (h_mr : P_s / ω_s = P_i / ω_i) (h_balance : P_p + P_s + P_i = 0) (hP_i : P_i < 0) :
    P_s < 0 ∧ P_p = -P_s + -P_i ∧ P_p = -P_s * (ω_p / ω_s) ∧ P_p > 0 := by
  have h_add_neg : ∀ x : F, x + -x = 0 := fun x => add_neg_cancel x
  have h_neg_pos : ∀ {x : F}, x < 0 → (0 : F) < -x := fun {x} hx => neg_pos_of_neg hx
  have h_div_mul : ∀ (a : F) {b : F}, b ≠ 0 → (a / b) * b = a := fun a {b} hb => by
    rw [div_eq_mul_inv, mul_assoc, mul_comm (inv b) b, mul_inv_cancel hb, mul_one]
  have hω_s_ne : ω_s ≠ 0 := ne_of_gt hω_s
  have hPi_eq : P_i = ω_i * (P_s / ω_s) := by rw [h_mr, mul_comm ω_i (P_i / ω_i), h_div_mul P_i (ne_of_gt hω_i)]
  have hPs_neg : P_s < 0 := by
    cases OrderedField.lt_trichotomy P_s 0 with
    | inl h_lt => exact h_lt
    | inr hr => cases hr with
      | inl h0 =>
        have hPi0 : P_i = 0 := by rw [hPi_eq, h0, div_eq_mul_inv 0 ω_s, zero_mul, mul_zero]
        rw [hPi0] at hP_i; exact False.elim (ne_of_gt hP_i rfl)
      | inr h_gt =>
        have hc : ω_s * (-P_i) = -(ω_i * P_s) := by
          rw [mul_neg, hPi_eq, mul_comm ω_s (ω_i * (P_s / ω_s)), mul_assoc, h_div_mul P_s hω_s_ne]
        have h1 : (0 : F) < -(ω_i * P_s) := by rw [← hc]; exact OrderedField.mul_pos hω_s (h_neg_pos hP_i)
        have h2 : (0 : F) < ω_i * P_s := OrderedField.mul_pos hω_i h_gt
        have h3 : ω_i * P_s + 0 < ω_i * P_s + -(ω_i * P_s) := OrderedField.add_lt_add_left h1 (ω_i * P_s)
        rw [add_zero, h_add_neg] at h3; exact False.elim (ne_of_gt (OrderedField.lt_trans h2 h3) rfl)
  have hPp_sum : P_p = -P_s + -P_i := by
    have h1 : ((P_p + P_s + P_i) + -P_i) + -P_s = (0 + -P_i) + -P_s := by rw [h_balance]
    rw [add_assoc (P_p + P_s) P_i (-P_i), h_add_neg, add_zero, add_assoc P_p P_s (-P_s),
        h_add_neg, add_zero, zero_add, add_comm (-P_i) (-P_s)] at h1; exact h1
  have hPp_law : P_p = -P_s * (ω_p / ω_s) := by
    have hPs_eq : P_s = ω_s * (P_s / ω_s) := by rw [mul_comm ω_s (P_s / ω_s), h_div_mul P_s hω_s_ne]
    have h1 : P_p = ω_s * -(P_s / ω_s) + ω_i * -(P_s / ω_s) := by
      rw [mul_neg, mul_neg, ← hPs_eq, ← hPi_eq]; exact hPp_sum
    rw [h1, ← add_mul ω_s ω_i (-(P_s / ω_s)), ← h_match, mul_neg,
        div_eq_mul_inv P_s ω_s, ← mul_assoc ω_p P_s (inv ω_s), mul_comm ω_p P_s,
        mul_assoc P_s ω_p (inv ω_s), ← div_eq_mul_inv ω_p ω_s,
        mul_comm (-P_s) (ω_p / ω_s), mul_neg, mul_comm (ω_p / ω_s) P_s]
  have hPp_pos : (0 : F) < P_p := by
    rw [hPp_sum]; have h1 : -P_s + 0 < -P_s + -P_i := OrderedField.add_lt_add_left (h_neg_pos hP_i) (-P_s)
    rw [add_zero] at h1; exact OrderedField.lt_trans (h_neg_pos hPs_neg) h1
  exact ⟨hPs_neg, hPp_sum, hPp_law, hPp_pos⟩
end AxiomaticCircuits

namespace AxiomaticCircuits.CwKirchhoffHodge

/-- Upper-triangular predicate: all entries strictly below the main diagonal (`j.val < i.val`) vanish. -/
def isTriangularMat {F : Type u} [OrderedField F] (n : Nat) (A : Fin n → Fin n → F) : Prop :=
  ∀ i j : Fin n, j.val < i.val → A i j = 0

/-- `O(n)` diagonal product of an `n × n` matrix, replacing `O(n!)` recursive cofactor expansion. -/
def diagProdMat {F : Type u} [OrderedField F] : (n : Nat) → (Fin n → Fin n → F) → F
  | 0, _ => 1
  | n + 1, A =>
    A ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩ *
      diagProdMat n (subMatrix A ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩)

/-- Single-step determinant collapse when column `0` vanishes below the `(0, 0)` pivot. -/
theorem detMat_zero_below_pivot_col0_collapse {F : Type u} [OrderedField F]
    (n : Nat) (A : Fin (n + 1) → Fin (n + 1) → F)
    (hCol0 : ∀ i : Fin (n + 1), i.val ≠ 0 → A i ⟨0, Nat.succ_pos n⟩ = 0) :
    detMat (n + 1) A =
      A ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩ *
        detMat n (subMatrix A ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩) := by
  have hFinEq : ∀ {m : Nat} {a b : Fin m}, a.val = b.val → a = b :=
    fun {m} a b h => match a, b, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  have hSkipZero : ∀ {m : Nat} (i : Fin m),
      (skipFin (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) i).val = i.val + 1 := by
    intro m i; have hNot : ¬ i.val < (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).val := Nat.not_lt_zero i.val
    unfold skipFin; rw [dif_neg hNot]
  have hSkipAtZeroOfNe : ∀ {m : Nat} (j : Fin (m + 2)), j.val ≠ 0 →
      skipFin j (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = ⟨0, Nat.succ_pos (m + 1)⟩ := by
    intro m j hj; apply hFinEq
    have hLt : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).val < j.val := Nat.pos_of_ne_zero hj
    unfold skipFin; rw [dif_pos hLt]
  have hFinSumZero : ∀ (k : Nat) (g : Fin k → F), (∀ j : Fin k, g j = 0) → finSum k g = 0 := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro g hg; unfold finSum
      have hAdd0 : ∀ a b : F, a = 0 → b = 0 → a + b = 0 := fun a b ha hb => by rw [ha, hb, add_zero]
      apply hAdd0
      · apply ih; intro i; apply hg
      · apply hg
  have hFinSumHead : ∀ (m : Nat) (hm : 0 < m) (g : Fin m → F),
      (∀ j : Fin m, j.val ≠ 0 → g j = 0) → finSum m g = g ⟨0, hm⟩ := by
    intro m; induction m with
    | zero => intro hm; exact False.elim (Nat.not_lt_zero 0 hm)
    | succ k ih =>
      intro hm g hg; unfold finSum; cases k with
      | zero =>
        have h0Add : ∀ b c : F, b = c → (0 : F) + b = c := fun b c h => by rw [h, add_comm, add_zero]
        have hFin1 : ∀ x : Fin 1, x = ⟨0, hm⟩ :=
          fun x => hFinEq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt))
        apply h0Add; apply congrArg g; apply hFin1
      | succ r =>
        have hAdd0R : ∀ a b c : F, b = 0 → a = c → a + b = c :=
          fun a b c hb hac => by rw [hb, add_zero]; exact hac
        have hEqRhs : ∀ {a : F} {x : Fin (r + 2)}, a = g x → x.val = 0 → a = g ⟨0, hm⟩ :=
          fun hx hv => hx.trans (congrArg g (hFinEq hv))
        apply hAdd0R
        · apply hg; exact fun h => nomatch h
        · apply hEqRhs
          · apply ih (Nat.succ_pos r); intro j hj; apply hg; exact hj
          · rfl
  have hDetZeroCol0 : ∀ (m : Nat) (B : Fin (m + 1) → Fin (m + 1) → F),
      (∀ i : Fin (m + 1), B i ⟨0, Nat.succ_pos m⟩ = 0) → detMat (m + 1) B = 0 := by
    intro m; induction m with
    | zero =>
      intro B hB; change finSum 1 (fun j =>
        altSign j.val * B ⟨0, Nat.succ_pos 0⟩ j * detMat 0 (subMatrix B ⟨0, Nat.succ_pos 0⟩ j)) = 0
      apply hFinSumZero 1; intro j
      have hj : j = ⟨0, Nat.succ_pos 0⟩ := hFinEq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      rw [hj, hB ⟨0, Nat.succ_pos 0⟩, mul_zero, zero_mul]
    | succ k ih =>
      intro B hB; change finSum (k + 2) (fun j => altSign j.val * B ⟨0, Nat.succ_pos (k + 1)⟩ j *
        detMat (k + 1) (subMatrix B ⟨0, Nat.succ_pos (k + 1)⟩ j)) = 0
      apply hFinSumZero (k + 2); intro j
      cases Nat.eq_zero_or_pos j.val with
      | inl hj0 =>
        have hj : j = ⟨0, Nat.succ_pos (k + 1)⟩ := hFinEq hj0
        rw [hj, hB ⟨0, Nat.succ_pos (k + 1)⟩, mul_zero, zero_mul]
      | inr hjPos =>
        have hj0 : j.val ≠ 0 := Nat.ne_of_gt hjPos
        have hSub0 : detMat (k + 1) (subMatrix B ⟨0, Nat.succ_pos (k + 1)⟩ j) = 0 := by
          apply ih; intro r
          change B (skipFin ⟨0, Nat.succ_pos (k + 1)⟩ r) (skipFin j ⟨0, Nat.succ_pos k⟩) = 0
          rw [hSkipAtZeroOfNe j hj0]; exact hB (skipFin ⟨0, Nat.succ_pos (k + 1)⟩ r)
        rw [hSub0, mul_zero]
  have hVanish : ∀ j : Fin (n + 1), j.val ≠ 0 →
      altSign j.val * A ⟨0, Nat.succ_pos n⟩ j * detMat n (subMatrix A ⟨0, Nat.succ_pos n⟩ j) = 0 := by
    intro j hj0; cases n with
    | zero => exact False.elim (hj0 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)))
    | succ m =>
      have hSub : detMat (m + 1) (subMatrix A ⟨0, Nat.succ_pos (m + 1)⟩ j) = 0 := by
        apply hDetZeroCol0 m; intro r
        change A (skipFin ⟨0, Nat.succ_pos (m + 1)⟩ r) (skipFin j ⟨0, Nat.succ_pos m⟩) = 0
        rw [hSkipAtZeroOfNe j hj0]; apply hCol0; rw [hSkipZero r]; exact fun h => nomatch h
      rw [hSub, mul_zero]
  let g : Fin (n + 1) → F := fun j =>
    altSign j.val * A ⟨0, Nat.succ_pos n⟩ j * detMat n (subMatrix A ⟨0, Nat.succ_pos n⟩ j)
  change finSum (n + 1) g = _; rw [hFinSumHead (n + 1) (Nat.succ_pos n) g hVanish]
  exact congrArg (fun x => x * detMat n (subMatrix A ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩))
    (one_mul (A ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩))

/-- Upper-triangular determinant theorem: `detMat n A = diagProdMat n A` in `O(n)` multiplications. -/
theorem detMat_triangular_eq_diagonal_product {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (A : Fin n → Fin n → F), isTriangularMat n A → detMat n A = diagProdMat n A
  | 0, _, _ => rfl
  | n + 1, A, hTri => by
    have hSkipZero : ∀ (i : Fin n), (skipFin (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) i).val = i.val + 1 := by
      intro i; have hNot : ¬ i.val < (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).val := Nat.not_lt_zero i.val
      unfold skipFin; rw [dif_neg hNot]
    have hCol0 : ∀ i : Fin (n + 1), i.val ≠ 0 → A i ⟨0, Nat.succ_pos n⟩ = 0 :=
      fun i hi => hTri i ⟨0, Nat.succ_pos n⟩ (Nat.pos_of_ne_zero hi)
    have hSubTri : isTriangularMat n (subMatrix A ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩) := by
      intro r c hcr; change A (skipFin ⟨0, Nat.succ_pos n⟩ r) (skipFin ⟨0, Nat.succ_pos n⟩ c) = 0
      apply hTri; rw [hSkipZero r, hSkipZero c]; exact Nat.succ_lt_succ hcr
    exact (detMat_zero_below_pivot_col0_collapse n A hCol0).trans
      (congrArg (fun x => A ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩ * x)
        (detMat_triangular_eq_diagonal_product n (subMatrix A ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩) hSubTri))

end AxiomaticCircuits.CwKirchhoffHodge
