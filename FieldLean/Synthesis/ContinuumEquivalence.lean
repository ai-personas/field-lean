import FieldLean.Algebra.OrderedAndFiniteFields
import FieldLean.Algebra.SymmetricMonoidalCategory
import FieldLean.Algebra.HochschildAndMultiSystem
import FieldLean.Synthesis.FoundryRtlSynthesis
import FieldLean.WeilJets.MultiSystemBaseChange
import FieldLean.Analysis.RationalModel
import FieldLean.Analysis.QuadraticExtension
import FieldLean.Analysis.CauchyReal
import FieldLean.Analysis.ExponentialHyperbolic
import FieldLean.Analysis.TrigonometryPi
import FieldLean.Core.Normalizers

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
CANONICAL CARRIER EQUIVALENCE & TYPECLASS COHERENCE
(`FieldLean.CanonicalEquivalence` — Issue #6 Resolution)
================================================================================
Addresses typeclass carrier fragmentation across independent `[OrderedField F₁]`,
`[OrderedField F₂]`, `[NonOrderedField K]`, `UniversalMath.TropNat`, and
`Module_186`'s `cotsCost_Tropical F` realizations with strictly zero axioms
(`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`).

Contents:
  1. `OrderedFieldHom` & `NonOrderedFieldHom` formal morphisms, identity/comp,
     order-preservation, injectivity, preservation of `-`, `-`, `inv`, `/`,
     characteristic-zero `univNatCast` strict monotonicity, and unique fixing
     of every rational fraction `(natCast p - natCast q) / natCast d` (`0 < d`).
  2. Functorial lifting of `OrderedFieldHom F₁ F₂` to `smc_RingHom`,
     `NonOrderedFieldHom (ComplexExt F₁) (ComplexExt F₂)`, preservation of
     `conj`, `normSq`, `ofReal`, `I`, `finSum`, `dot`, `coboundary`,
     `divergence`, and Tellegen inner products on any `CircuitGraph V E`.
  3. Tropical carrier bridge coherence between `UniversalMath.TropNat` and
     `Module_186`'s `cotsCost_Tropical F`: exact preservation of `tropAdd` (`min`)
     and `tropMul` (`+`), injectivity on `TropNat`, and naturality under
     `OrderedFieldHom`.
-/

/-! ### 1. Ordered & Non-Ordered Field Homomorphisms and Prime Rational Subfield Uniqueness -/

/-- Order-preserving field homomorphism between two constructive `OrderedField` carriers. -/
structure OrderedFieldHom (F₁ : Type u) [OrderedField F₁] (F₂ : Type u) [OrderedField F₂] : Type u where
  toFun : F₁ → F₂
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b : F₁, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b : F₁, toFun (a * b) = toFun a * toFun b
  map_lt : ∀ {a b : F₁}, a < b → toFun a < toFun b

/-- Unital ring/field homomorphism between two constructive `NonOrderedField` carriers. -/
structure NonOrderedFieldHom (K₁ : Type u) [NonOrderedField K₁] (K₂ : Type u) [NonOrderedField K₂] : Type u where
  toFun : K₁ → K₂
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b : K₁, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b : K₁, toFun (a * b) = toFun a * toFun b

/-- Identity morphism on any `OrderedField`. -/
def OrderedFieldHom.id (F : Type u) [OrderedField F] : OrderedFieldHom F F where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_lt := fun h => h

/-- Composition of `OrderedFieldHom` morphisms. -/
def OrderedFieldHom.comp {F₁ F₂ F₃ : Type u} [OrderedField F₁] [OrderedField F₂] [OrderedField F₃]
    (g : OrderedFieldHom F₂ F₃) (f : OrderedFieldHom F₁ F₂) : OrderedFieldHom F₁ F₃ where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := (congrArg g.toFun f.map_zero).trans g.map_zero
  map_one := (congrArg g.toFun f.map_one).trans g.map_one
  map_add := fun a b => (congrArg g.toFun (f.map_add a b)).trans (g.map_add _ _)
  map_mul := fun a b => (congrArg g.toFun (f.map_mul a b)).trans (g.map_mul _ _)
  map_lt := fun h => g.map_lt (f.map_lt h)

/-- Identity morphism on any `NonOrderedField`. -/
def NonOrderedFieldHom.id (K : Type u) [NonOrderedField K] : NonOrderedFieldHom K K where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-- Composition of `NonOrderedFieldHom` morphisms. -/
def NonOrderedFieldHom.comp {K₁ K₂ K₃ : Type u}
    [NonOrderedField K₁] [NonOrderedField K₂] [NonOrderedField K₃]
    (g : NonOrderedFieldHom K₂ K₃) (f : NonOrderedFieldHom K₁ K₂) : NonOrderedFieldHom K₁ K₃ where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := (congrArg g.toFun f.map_zero).trans g.map_zero
  map_one := (congrArg g.toFun f.map_one).trans g.map_one
  map_add := fun a b => (congrArg g.toFun (f.map_add a b)).trans (g.map_add _ _)
  map_mul := fun a b => (congrArg g.toFun (f.map_mul a b)).trans (g.map_mul _ _)

/-- Every `OrderedFieldHom` preserves negation: `f (-x) = -(f x)`. -/
theorem orderedFieldHom_map_neg {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (x : F₁) :
    f.toFun (-x) = -(f.toFun x) := by
  apply eq_neg_of_add_eq_zero
  calc f.toFun x + f.toFun (-x)
    _ = f.toFun (x + (-x)) := (f.map_add x (-x)).symm
    _ = f.toFun 0 := by rw [add_neg_cancel x]
    _ = 0 := f.map_zero

/-- Every `OrderedFieldHom` preserves subtraction: `f (x - y) = f x - f y`. -/
theorem orderedFieldHom_map_sub {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (x y : F₁) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg, f.map_add, orderedFieldHom_map_neg, ← sub_eq_add_neg]

/-- Every `OrderedFieldHom` is weakly order-preserving: `x ≤ y → f x ≤ f y`. -/
theorem orderedFieldHom_map_le {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) {x y : F₁} (h : x ≤ y) :
    f.toFun x ≤ f.toFun y := by
  cases (le_iff_lt_or_eq x y).mp h with
  | inl hlt => exact le_of_lt (f.map_lt hlt)
  | inr heq =>
    rw [heq]
    exact le_refl (f.toFun y)

/-- Every `OrderedFieldHom` is strictly injective: `f x = f y → x = y`. -/
theorem orderedFieldHom_injective {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) {x y : F₁} (h : f.toFun x = f.toFun y) :
    x = y := by
  cases OrderedField.lt_trichotomy x y with
  | inl hlt =>
    have hfl := f.map_lt hlt
    rw [h] at hfl
    exact False.elim (OrderedField.lt_irrefl (f.toFun y) hfl)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hfg := f.map_lt hgt
      rw [h] at hfg
      exact False.elim (OrderedField.lt_irrefl (f.toFun y) hfg)

/-- Every `OrderedFieldHom` reflects and preserves non-zeroness: `x ≠ 0 → f x ≠ 0`. -/
theorem orderedFieldHom_map_ne_zero {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) {x : F₁} (hx : x ≠ 0) :
    f.toFun x ≠ 0 := by
  intro hf
  have : f.toFun x = f.toFun 0 := hf.trans f.map_zero.symm
  exact hx (orderedFieldHom_injective f this)

/-- Every `OrderedFieldHom` preserves multiplicative inverses for nonzero elements. -/
theorem orderedFieldHom_map_inv {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) {x : F₁} (hx : x ≠ 0) :
    f.toFun (inv x) = inv (f.toFun x) := by
  have hfx : f.toFun x ≠ 0 := orderedFieldHom_map_ne_zero f hx
  apply eq_of_mul_right_cancel hfx
  calc f.toFun (inv x) * f.toFun x
    _ = f.toFun (inv x * x) := (f.map_mul (inv x) x).symm
    _ = f.toFun 1 := by rw [inv_mul_cancel hx]
    _ = 1 := f.map_one
    _ = inv (f.toFun x) * f.toFun x := (inv_mul_cancel hfx).symm

/-- Every `OrderedFieldHom` preserves division for nonzero denominators. -/
theorem orderedFieldHom_map_div {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (x : F₁) {y : F₁} (hy : y ≠ 0) :
    f.toFun (x / y) = f.toFun x / f.toFun y := by
  rw [div_eq_mul_inv, f.map_mul, orderedFieldHom_map_inv f hy, ← div_eq_mul_inv]


/-- Every positive natural number casts to a strictly positive element in any `OrderedField`. -/
theorem orderedField_natCast_pos {F : Type u} [OrderedField F] {d : Nat} (hd : 0 < d) :
    (0 : F) < univNatCast (univOrderedCommRingCore F) d :=
  orderedField_natCast_strictMono hd

/-- Every positive natural number casts to a nonzero element in any `OrderedField`. -/
theorem orderedField_natCast_ne_zero {F : Type u} [OrderedField F] {d : Nat} (hd : 0 < d) :
    univNatCast (univOrderedCommRingCore F) d ≠ 0 :=
  ne_of_gt (orderedField_natCast_pos hd)


/-- Every `OrderedFieldHom` fixes the canonical embedding of every `Nat`. -/
theorem orderedFieldHom_map_natCast {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (n : Nat) :
    f.toFun (univNatCast (univOrderedCommRingCore F₁) n) =
      univNatCast (univOrderedCommRingCore F₂) n := by
  induction n with
  | zero => exact f.map_zero
  | succ k ih =>
    change f.toFun (univNatCast (univOrderedCommRingCore F₁) k + (1 : F₁)) =
      univNatCast (univOrderedCommRingCore F₂) k + (1 : F₂)
    rw [f.map_add, ih, f.map_one]

/-- Every `OrderedFieldHom` uniquely fixes every rational fraction `(natCast p - natCast q) / natCast d`
    (`0 < d`), proving canonical isomorphism of the prime rational subfield across all `OrderedField`s. -/
theorem orderedFieldHom_map_rat {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (p q d : Nat) (hd : 0 < d) :
    f.toFun ((univNatCast (univOrderedCommRingCore F₁) p -
                univNatCast (univOrderedCommRingCore F₁) q) /
              univNatCast (univOrderedCommRingCore F₁) d) =
      (univNatCast (univOrderedCommRingCore F₂) p -
          univNatCast (univOrderedCommRingCore F₂) q) /
        univNatCast (univOrderedCommRingCore F₂) d := by
  have hdnz : univNatCast (univOrderedCommRingCore F₁) d ≠ 0 :=
    orderedField_natCast_ne_zero hd
  rw [orderedFieldHom_map_div f _ hdnz, orderedFieldHom_map_sub,
      orderedFieldHom_map_natCast, orderedFieldHom_map_natCast, orderedFieldHom_map_natCast]

/-- Uniqueness of the prime rational subfield embedding: any two `OrderedFieldHom F₁ F₂`
    agree identically on every rational fraction `(natCast p - natCast q) / natCast d` (`0 < d`). -/
theorem orderedFieldHom_unique_on_rat {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f g : OrderedFieldHom F₁ F₂) (p q d : Nat) (hd : 0 < d) :
    f.toFun ((univNatCast (univOrderedCommRingCore F₁) p -
                univNatCast (univOrderedCommRingCore F₁) q) /
              univNatCast (univOrderedCommRingCore F₁) d) =
      g.toFun ((univNatCast (univOrderedCommRingCore F₁) p -
                  univNatCast (univOrderedCommRingCore F₁) q) /
                univNatCast (univOrderedCommRingCore F₁) d) :=
  (orderedFieldHom_map_rat f p q d hd).trans (orderedFieldHom_map_rat g p q d hd).symm

/-! ### 2. Functorial Lifting to `smc_RingHom`, `ComplexExt`, and `CircuitGraph` Tellegen Structure -/

/-- Functorial lift of `OrderedFieldHom F₁ F₂` to `smc_RingHom` over `univOrderedCommRingCore`. -/
def orderedFieldHom_toRingHom {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) :
    smc_RingHom (univOrderedCommRingCore F₁) (univOrderedCommRingCore F₂) where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

/-- Functorial lift of `OrderedFieldHom F₁ F₂` to a `NonOrderedFieldHom` between
    `ComplexExt F₁` and `ComplexExt F₂`. -/
def orderedFieldHom_toComplexHom {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) :
    NonOrderedFieldHom (ComplexExt F₁) (ComplexExt F₂) where
  toFun := fun z => ⟨f.toFun z.re, f.toFun z.im⟩
  map_zero := ComplexExt.ext f.map_zero f.map_zero
  map_one := ComplexExt.ext f.map_one f.map_zero
  map_add := fun z w => ComplexExt.ext (f.map_add z.re w.re) (f.map_add z.im w.im)
  map_mul := fun z w => by
    apply ComplexExt.ext
    · change f.toFun (z.re * w.re - z.im * w.im) =
        f.toFun z.re * f.toFun w.re - f.toFun z.im * f.toFun w.im
      rw [orderedFieldHom_map_sub, f.map_mul, f.map_mul]
    · change f.toFun (z.re * w.im + z.im * w.re) =
        f.toFun z.re * f.toFun w.im + f.toFun z.im * f.toFun w.re
      rw [f.map_add, f.map_mul, f.map_mul]

/-- The induced `ComplexExt` morphism preserves complex conjugation. -/
theorem orderedFieldHom_complex_map_conj {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (z : ComplexExt F₁) :
    (orderedFieldHom_toComplexHom f).toFun (ComplexExt.conj z) =
      ComplexExt.conj ((orderedFieldHom_toComplexHom f).toFun z) :=
  ComplexExt.ext rfl (orderedFieldHom_map_neg f z.im)

/-- The induced `ComplexExt` morphism preserves `normSq`. -/
theorem orderedFieldHom_complex_map_normSq {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (z : ComplexExt F₁) :
    f.toFun (ComplexExt.normSq z) =
      ComplexExt.normSq ((orderedFieldHom_toComplexHom f).toFun z) := by
  change f.toFun (z.re * z.re + z.im * z.im) =
    f.toFun z.re * f.toFun z.re + f.toFun z.im * f.toFun z.im
  rw [f.map_add, f.map_mul, f.map_mul]

/-- The induced `ComplexExt` morphism commutes with `ofReal`. -/
theorem orderedFieldHom_complex_map_ofReal {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (x : F₁) :
    (orderedFieldHom_toComplexHom f).toFun (ComplexExt.ofReal x) =
      ComplexExt.ofReal (f.toFun x) :=
  ComplexExt.ext rfl f.map_zero

/-- The induced `ComplexExt` morphism fixes the imaginary unit `I`. -/
theorem orderedFieldHom_complex_map_I {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) :
    (orderedFieldHom_toComplexHom f).toFun ComplexExt.I = ComplexExt.I :=
  ComplexExt.ext f.map_zero f.map_one

/-- Every `OrderedFieldHom` commutes with `finSum`. -/
theorem orderedFieldHom_map_finSum {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) :
    ∀ (n : Nat) (x : Fin n → F₁),
      f.toFun (finSum n x) = finSum n (fun k => f.toFun (x k))
  | 0, _ => f.map_zero
  | n + 1, x => by
    change f.toFun (finSum n (fun i => x (castSuccFin i)) + x (lastFin n)) =
      finSum n (fun i => f.toFun (x (castSuccFin i))) + f.toFun (x (lastFin n))
    rw [f.map_add, orderedFieldHom_map_finSum f n (fun i => x (castSuccFin i))]

/-- Every `OrderedFieldHom` preserves the finite vector inner product `dot`. -/
theorem orderedFieldHom_map_dot {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) {n : Nat} (x y : Fin n → F₁) :
    f.toFun (dot x y) = dot (fun k => f.toFun (x k)) (fun k => f.toFun (y k)) := by
  unfold dot
  rw [orderedFieldHom_map_finSum]
  apply finSum_congr
  intro k
  exact f.map_mul (x k) (y k)

/-- Every `OrderedFieldHom` commutes with the graph `coboundary` operator on any `CircuitGraph V E`. -/
theorem orderedFieldHom_map_coboundary {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F₁) (e : Fin E) :
    f.toFun (coboundary G phi e) = coboundary G (fun v => f.toFun (phi v)) e :=
  orderedFieldHom_map_sub f (phi (G.src e)) (phi (G.dst e))

/-- Helper: `OrderedFieldHom` commutes with `if p then x else 0`. -/
private theorem orderedFieldHom_map_ite_zero {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (p : Prop) [Decidable p] (x : F₁) :
    f.toFun (if p then x else 0) = if p then f.toFun x else 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp]
    exact f.map_zero

/-- Every `OrderedFieldHom` commutes with the graph `divergence` operator on any `CircuitGraph V E`. -/
theorem orderedFieldHom_map_divergence {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F₁) (v : Fin V) :
    f.toFun (divergence G i v) = divergence G (fun e => f.toFun (i e)) v := by
  unfold divergence
  rw [orderedFieldHom_map_finSum]
  apply finSum_congr
  intro e
  rw [orderedFieldHom_map_sub, orderedFieldHom_map_ite_zero, orderedFieldHom_map_ite_zero]

/-- Every `OrderedFieldHom` preserves the Tellegen adjoint inner product `⟨δφ, i⟩ = ⟨φ, ∂i⟩`
    across independent `OrderedField` carriers on any `CircuitGraph V E`. -/
theorem orderedFieldHom_preserves_tellegen_inner {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F₁) (i : Fin E → F₁) :
    f.toFun (dot (coboundary G phi) i) =
      dot (coboundary G (fun v => f.toFun (phi v))) (fun e => f.toFun (i e)) ∧
    f.toFun (dot phi (divergence G i)) =
      dot (fun v => f.toFun (phi v)) (divergence G (fun e => f.toFun (i e))) := by
  constructor
  · rw [orderedFieldHom_map_dot]
    unfold dot
    apply finSum_congr
    intro e
    exact congrArg (fun x => x * f.toFun (i e)) (orderedFieldHom_map_coboundary f G phi e)
  · rw [orderedFieldHom_map_dot]
    unfold dot
    apply finSum_congr
    intro v
    exact congrArg (fun x => f.toFun (phi v) * x) (orderedFieldHom_map_divergence f G i v)

/-! ### 3. Tropical Carrier Bridge Coherence (`TropNat` ↔ `cotsCost_Tropical F`) -/

/-- Functorial action of `OrderedFieldHom F₁ F₂` on `Module_186`'s tropical carrier. -/
def orderedFieldHom_tropMap {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) :
    cotsCost_Tropical F₁ → cotsCost_Tropical F₂
  | .inf => .InfCost
  | .fin c => .FinCost (f.toFun c)

/-- Naturality of `b09_tropNatToCots` under any `OrderedFieldHom F₁ F₂`. -/
theorem orderedFieldHom_trop_coherence {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (x : TropNat) :
    orderedFieldHom_tropMap f (b09_tropNatToCots (F := F₁) x) =
      b09_tropNatToCots (F := F₂) x := by
  cases x with
  | inf => rfl
  | fin n => exact congrArg cotsCost_Tropical.FinCost (orderedFieldHom_map_natCast f n)


/-- Helper: `univNatCast` commutes with `uNatMin` and `min` on any `OrderedField`. -/
private theorem orderedField_natCast_uNatMin {F : Type u} [OrderedField F]
    [DecidableRel (LE.le : F → F → Prop)] (a b : Nat) :
    univNatCast (univOrderedCommRingCore F) (uNatMin a b) =
      if univNatCast (univOrderedCommRingCore F) a ≤ univNatCast (univOrderedCommRingCore F) b
      then univNatCast (univOrderedCommRingCore F) a
      else univNatCast (univOrderedCommRingCore F) b := by
  have hmin_eq : ∀ x y : Nat, uNatMin x y = if x ≤ y then x else y := by
    intro x
    induction x with
    | zero =>
      intro y
      rw [if_pos (Nat.zero_le y)]
      rfl
    | succ x ih =>
      intro y
      cases y with
      | zero =>
        rw [if_neg (fun h => Nat.not_succ_le_zero x h)]
        rfl
      | succ y =>
        change uNatMin x y + 1 = if x + 1 ≤ y + 1 then x + 1 else y + 1
        rw [ih y]
        by_cases hxy : x ≤ y
        · rw [if_pos hxy, if_pos (Nat.succ_le_succ hxy)]
        · rw [if_neg hxy, if_neg (fun hs => hxy (Nat.le_of_succ_le_succ hs))]
  rw [hmin_eq a b]
  by_cases hab : a ≤ b
  · rw [if_pos hab, if_pos (@_root_.AxiomaticCircuits.shared_813_p09_uNatCast_mono F _ _ _ hab)]
  · have hlt : b < a := Nat.lt_of_not_ge hab
    have hnot_le : ¬ (univNatCast (univOrderedCommRingCore F) a ≤
                      univNatCast (univOrderedCommRingCore F) b) := by
      intro hle
      have hba : univNatCast (univOrderedCommRingCore F) b <
                 univNatCast (univOrderedCommRingCore F) a :=
        orderedField_natCast_strictMono hlt
      cases (le_iff_lt_or_eq _ _).mp hle with
      | inl hab' => exact OrderedField.lt_irrefl _ (OrderedField.lt_trans hab' hba)
      | inr heq =>
        rw [heq] at hba
        exact OrderedField.lt_irrefl _ hba
    rw [if_neg hab, if_neg hnot_le]

/-- Full tropical semiring homomorphism coherence between `UniversalMath.TropNat` and
    `Module_186`'s `cotsCost_Tropical F`: preserves both tropical addition (`tropAdd` → `cotsCost_tropMin`)
    and tropical multiplication (`tropMul` → `cotsCost_tropAdd`) over any `[OrderedField F]`. -/
theorem b09_tropNatToCots_semiring_coherence {F : Type u} [OrderedField F]
    [DecidableRel (LE.le : F → F → Prop)] (x y : TropNat) :
    (b09_tropNatToCots (F := F) .inf = .InfCost) ∧
    (b09_tropNatToCots (F := F) (.fin 0) = .FinCost (0 : F)) ∧
    (b09_tropNatToCots (F := F) (tropAdd x y) =
      cotsCost_tropMin (b09_tropNatToCots (F := F) x) (b09_tropNatToCots (F := F) y)) ∧
    (b09_tropNatToCots (F := F) (tropMul x y) =
      cotsCost_tropAdd (b09_tropNatToCots (F := F) x) (b09_tropNatToCots (F := F) y)) := by
  refine ⟨rfl, rfl, ?_, (b09_tropnat_to_cots_tropical_add_hom_and_retract (F := F) x y).2.2⟩
  cases x with
  | inf => cases y <;> rfl
  | fin a =>
    cases y with
    | inf => rfl
    | fin b =>
      exact congrArg cotsCost_Tropical.FinCost (orderedField_natCast_uNatMin (F := F) a b)

/-- `b09_tropNatToCots` is globally injective across all finite and infinite elements of `TropNat`
    via characteristic-zero strict monotonicity of `univNatCast`. -/
theorem b09_tropNatToCots_injective {F : Type u} [OrderedField F] {x y : TropNat}
    (h : b09_tropNatToCots (F := F) x = b09_tropNatToCots (F := F) y) :
    x = y := by
  cases x with
  | inf =>
    cases y with
    | inf => rfl
    | fin _ => cases h
  | fin a =>
    cases y with
    | inf => cases h
    | fin b =>
      have hab : univNatCast (univOrderedCommRingCore F) a =
          univNatCast (univOrderedCommRingCore F) b := FieldLean.Core.UTrop.fin.inj h
      exact congrArg TropNat.fin (orderedField_natCast_injective (F := F) hab)

/-- `orderedFieldHom_tropMap` preserves `cotsCost_tropAdd` (tropical multiplication / sequential cost). -/
theorem orderedFieldHom_preserves_cotsCost_tropAdd {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (x y : cotsCost_Tropical F₁) :
    orderedFieldHom_tropMap f (cotsCost_tropAdd x y) =
      cotsCost_tropAdd (orderedFieldHom_tropMap f x) (orderedFieldHom_tropMap f y) := by
  cases x with
  | inf => cases y <;> rfl
  | fin a =>
    cases y with
    | inf => rfl
    | fin b => exact congrArg cotsCost_Tropical.FinCost (f.map_add a b)

/-- `orderedFieldHom_tropMap` preserves `cotsCost_tropMin` (tropical addition / minimum-cost selection). -/
theorem orderedFieldHom_preserves_cotsCost_tropMin {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    [DecidableRel (LE.le : F₁ → F₁ → Prop)] [DecidableRel (LE.le : F₂ → F₂ → Prop)]
    (f : OrderedFieldHom F₁ F₂) (x y : cotsCost_Tropical F₁) :
    orderedFieldHom_tropMap f (cotsCost_tropMin x y) =
      cotsCost_tropMin (orderedFieldHom_tropMap f x) (orderedFieldHom_tropMap f y) := by
  cases x with
  | inf => cases y <;> rfl
  | fin a =>
    cases y with
    | inf => rfl
    | fin b =>
      apply congrArg cotsCost_Tropical.FinCost
      change f.toFun (if a ≤ b then a else b) = if f.toFun a ≤ f.toFun b then f.toFun a else f.toFun b
      by_cases hab : a ≤ b
      · rw [if_pos hab, if_pos (orderedFieldHom_map_le f hab)]
      · have hgt : b < a := by
          cases OrderedField.lt_trichotomy a b with
          | inl hlt => exact False.elim (hab (le_of_lt hlt))
          | inr hr =>
            cases hr with
            | inl heq => rw [heq] at hab; exact False.elim (hab (le_refl b))
            | inr hba => exact hba
        have hfgt : f.toFun b < f.toFun a := f.map_lt hgt
        have hnot : ¬ (f.toFun a ≤ f.toFun b) := by
          intro hle
          cases (le_iff_lt_or_eq _ _).mp hle with
          | inl hlt' => exact OrderedField.lt_irrefl _ (OrderedField.lt_trans hlt' hfgt)
          | inr heq => rw [heq] at hfgt; exact OrderedField.lt_irrefl _ hfgt
        rw [if_neg hab, if_neg hnot]

/-! ### 4. Zero-Axiom Kernel Audits -/




/-! ### 4. Ground-Model `FieldLeanRat` & `OrderedFieldHom` Invariance of `M186` COTS-Stock Synthesis -/

/-- Concrete `FieldLeanRat` ground-model witness of `disc_cots_compileStockFunctor FieldLeanRat`
    at `R0 = 3`, `gain = 1/2`, `bomBudget = 1`: verifies zero-reflection (`s11 = 0`, `s22 = 0`),
    forward gain `s21 = 1/2`, Zobel–Boucherot constant-resistance duality
    `zBridge * zShunt = R0 * R0`, and functorial identity preservation. -/
theorem fieldLeanRat_cots_compileStockFunctor_ground :
    let R0 : FieldLeanRat := (3 : FieldLeanRat)
    let g_half : FieldLeanRat := (1 : FieldLeanRat) / (2 : FieldLeanRat)
    let spec : cotsComp_SpecHom FieldLeanRat := ⟨g_half, (1 : FieldLeanRat)⟩
    let net := disc_cots_compileStockMap R0 spec
    net.sMat.s11 = 0 ∧
    net.sMat.s22 = 0 ∧
    net.sMat.s21 = g_half ∧
    net.zBridge * net.zShunt = R0 * R0 ∧
    (disc_cots_StockNetECat FieldLeanRat).equiv
      ((disc_cots_compileStockFunctor FieldLeanRat).map ((disc_cots_SpecECat FieldLeanRat).id R0))
      ((disc_cots_StockNetECat FieldLeanRat).id ((disc_cots_compileStockFunctor FieldLeanRat).obj R0)) := by
  have h01 : (0 : FieldLeanRat) < 1 := OrderedField.zero_lt_one
  have h12 : (1 : FieldLeanRat) < 2 := by
    have h := OrderedField.add_lt_add_left h01 (1 : FieldLeanRat)
    rw [add_zero] at h
    exact h
  have h02 : (0 : FieldLeanRat) < 2 := OrderedField.lt_trans h01 h12
  have h2_ne : (2 : FieldLeanRat) ≠ 0 := ne_of_gt h02
  have h3_ne : (3 : FieldLeanRat) ≠ 0 := shared_703_three_ne_zero
  have hhalf_ne : ((1 : FieldLeanRat) / (2 : FieldLeanRat)) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x => x * (2 : FieldLeanRat)) h0
    dsimp only at h1
    rw [div_mul_cancel 1 h2_ne, zero_mul] at h1
    exact ne_of_gt h01 h1
  have hhalf_ne1 : ((1 : FieldLeanRat) / (2 : FieldLeanRat)) ≠ 1 := by
    intro h1
    have h2 := congrArg (fun x => x * (2 : FieldLeanRat)) h1
    dsimp only at h2
    rw [div_mul_cancel 1 h2_ne, one_mul] at h2
    exact OrderedField.lt_irrefl (1 : FieldLeanRat)
      (Eq.subst (motive := fun t => (1 : FieldLeanRat) < t) h2.symm h12)
  have hlift := @disc_nof_cots_oneshot_stock_compiler_efunctor_and_zobel_duality FieldLeanRat inferInstance
  exact ⟨rfl, rfl, rfl,
    hlift.2.2.1 (3 : FieldLeanRat) ⟨(1 : FieldLeanRat) / 2, 1⟩ h3_ne hhalf_ne hhalf_ne1,
    hlift.1 (3 : FieldLeanRat)⟩

/-- Concrete `FieldLeanRat` witness of `cots_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis`
    for `[1, 2]` (`3/2`) and `[2, 1, 2]` (`8/3`) at unit stock resistance `R_stock = 1`,
    plus the `[1, 1, 1, 1, 1]` (`8/5`) Fibonacci certificate. -/
theorem fieldLeanRat_cauer_three_halves_synthesis :
    cotsCauer_cauerEval (1 : FieldLeanRat) [1, 2] = (cotsCauer_natCast 3 : FieldLeanRat) / cotsCauer_natCast 2 ∧
    cotsCauer_cauerUnitCount [1, 2] = 3 ∧
    cotsCauer_cauerEval (1 : FieldLeanRat) [2, 1, 2] = (cotsCauer_natCast 8 : FieldLeanRat) / cotsCauer_natCast 3 ∧
    cotsCauer_cauerUnitCount [2, 1, 2] = 5 ∧
    cotsCauer_cauerEval (1 : FieldLeanRat) [1, 1, 1, 1, 1] = (cotsCauer_natCast 8 : FieldLeanRat) / cotsCauer_natCast 5 := by
  have h01 : (0 : FieldLeanRat) < 1 := OrderedField.zero_lt_one
  have h_euclid : (3 : FieldLeanRat) = 1 * 2 + 1 := by
    change (1 + 1 + 1 : FieldLeanRat) = 1 * (1 + 1) + 1
    rw [one_mul]
  have h02 : (0 : FieldLeanRat) < 2 := by
    have h := OrderedField.add_lt_add_left h01 (1 : FieldLeanRat)
    rw [add_zero] at h
    exact OrderedField.lt_trans h01 h
  have hcau := cots_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis
    (F := FieldLeanRat) (1 : FieldLeanRat) 3 2 1 1 h01 h02 h01 (le_of_lt h01) h_euclid
  have h_all1 : cotsCauer_allPos [1, 2] := And.intro (Nat.le_refl 1) (Nat.le_succ 1)
  have h_all2 : cotsCauer_allPos [2, 1, 2] := And.intro (Nat.le_succ 1) (And.intro (Nat.le_refl 1) (Nat.le_succ 1))
  have he1 := (hcau.2.2.2.1 [1, 2] h_all1).2
  have he2 := (hcau.2.2.2.1 [2, 1, 2] h_all2).2
  have he3 := hcau.2.2.2.2.1
  rw [mul_one] at he1 he2 he3
  exact ⟨he1, rfl, he2, rfl, he3⟩

/-- Concrete `FieldLeanRat` witness of `cots_stern_brocot_mediant_monotonicity_and_determinant_unimodularity`
    for `1/2` and `2/3` yielding mediant `3/5` strictly between `1/2` and `2/3` with unimodular determinants. -/
theorem fieldLeanRat_stern_brocot_mediant_witness :
    let a : FieldLeanRat := 1
    let b : FieldLeanRat := 2
    let c : FieldLeanRat := 2
    let d : FieldLeanRat := 3
    a / b < cotsCauer_sternBrocotMediant a b c d ∧
    cotsCauer_sternBrocotMediant a b c d < c / d ∧
    c * (a + c) - a * (b + d) = c * b - a * d ∧
    (b + d) * c - (a + c) * d = c * b - a * d := by
  have h01 : (0 : FieldLeanRat) < 1 := OrderedField.zero_lt_one
  have h02 : (0 : FieldLeanRat) < 2 := by
    have h := OrderedField.add_lt_add_left h01 (1 : FieldLeanRat)
    rw [add_zero] at h
    exact OrderedField.lt_trans h01 h
  have h03 : (0 : FieldLeanRat) < 3 := three_pos
  have hdet_lt : (1 : FieldLeanRat) * 3 < 2 * 2 := by
    rw [one_mul]
    have h4 : (2 : FieldLeanRat) * 2 = 3 + 1 := by
      change (1 + 1 : FieldLeanRat) * (1 + 1) = (1 + 1 + 1) + 1
      rw [mul_add, mul_one, ← add_assoc]
    rw [h4]
    have h := OrderedField.add_lt_add_left h01 (3 : FieldLeanRat)
    rw [add_zero] at h
    exact h
  have h := cots_stern_brocot_mediant_monotonicity_and_determinant_unimodularity
    (F := FieldLeanRat) (1 : FieldLeanRat) 2 2 3 h02 h03 hdet_lt
  exact ⟨h.2.1.1, h.2.1.2, h.2.2.1.1, h.2.2.1.2⟩

/-- Every `OrderedFieldHom F₁ F₂` strictly preserves `cotsCauer_sternBrocotMediant` whenever `b + d ≠ 0`. -/
theorem orderedFieldHom_sternBrocotMediant_eq
    {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (a b c d : F₁) (hbd : b + d ≠ 0) :
    f.toFun (cotsCauer_sternBrocotMediant a b c d) =
      cotsCauer_sternBrocotMediant (f.toFun a) (f.toFun b) (f.toFun c) (f.toFun d) := by
  unfold cotsCauer_sternBrocotMediant
  rw [orderedFieldHom_map_div f (a + c) hbd, f.map_add, f.map_add]

/-- Every `OrderedFieldHom F₁ F₂` commutes with `disc_cots_compileStockMap`
    for any non-degenerate specification (`R0 ≠ 0`, `s.gain ≠ 0`, `s.gain ≠ 1`). -/
theorem orderedFieldHom_cots_compileStockMap_eq
    {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (R0 : F₁) (s : cotsComp_SpecHom F₁)
    (hR0 : R0 ≠ 0) (hg : s.gain ≠ 0) (hg1 : s.gain ≠ 1) :
    let n1 := disc_cots_compileStockMap R0 s
    let n2 := disc_cots_compileStockMap (f.toFun R0) ⟨f.toFun s.gain, f.toFun s.bomBudget⟩
    f.toFun n1.zBridge = n2.zBridge ∧
    f.toFun n1.zShunt = n2.zShunt ∧
    f.toFun n1.sMat.s21 = n2.sMat.s21 ∧
    f.toFun n1.bomCost = n2.bomCost := by
  have hz1_ne : (R0 * ((1 : F₁) - s.gain)) / s.gain ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x => x * s.gain) h0
    dsimp only at h1
    rw [div_mul_cancel _ hg, zero_mul] at h1
    have h1mg : (1 : F₁) - s.gain ≠ 0 := by
      intro hs
      have h2 := congrArg (fun x => x + s.gain) hs
      dsimp only at h2
      rw [sub_add_cancel, zero_add] at h2
      exact hg1 h2.symm
    exact mul_ne_zero hR0 h1mg h1
  unfold disc_cots_compileStockMap
  dsimp only
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [orderedFieldHom_map_div f (R0 * (1 - s.gain)) hg, f.map_mul, orderedFieldHom_map_sub, f.map_one]
  · rw [orderedFieldHom_map_div f (R0 * R0) hz1_ne,
        f.map_mul, orderedFieldHom_map_div f (R0 * (1 - s.gain)) hg,
        f.map_mul, orderedFieldHom_map_sub, f.map_one]


/-! ## Section 7: `CauchyReal` Setoid Homomorphisms & Discrete Tellegen Orthogonality -/

/-- Setoid-enriched ordered-field homomorphism from `FieldLeanRat` into `CauchyReal` (`≈ᵣ`). -/
def ratToRealSetoidHom (q : FieldLeanRat) : CauchyReal :=
  realOfRat q

theorem ratToRealSetoidHom_zero : ratToRealSetoidHom 0 ≈ᵣ realZero :=
  realEquiv_refl _

theorem ratToRealSetoidHom_one : ratToRealSetoidHom 1 ≈ᵣ realOne :=
  realEquiv_refl _

theorem ratToRealSetoidHom_add (a b : FieldLeanRat) :
    ratToRealSetoidHom (a + b) ≈ᵣ realAdd (ratToRealSetoidHom a) (ratToRealSetoidHom b) :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs ((a + b) - (a + b)) ≤ invSucc k
    rw [sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem ratToRealSetoidHom_mul (a b : FieldLeanRat) :
    ratToRealSetoidHom (a * b) ≈ᵣ realMul (ratToRealSetoidHom a) (ratToRealSetoidHom b) :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs ((a * b) - (a * b)) ≤ invSucc k
    rw [sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

/-- Zero-axiom `Nat.beq` symmetry. -/
private theorem ce_nat_beq_comm_aux : ∀ (a b : Nat), Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => ce_nat_beq_comm_aux a b









/-- Finite sum over `CauchyReal` with `realZero` base. -/
private def ce_realFinSum : (n : Nat) → (Fin n → CauchyReal) → CauchyReal
  | 0, _ => realZero
  | n + 1, f => realAdd (ce_realFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                        (f ⟨n, Nat.lt_succ_self n⟩)

private theorem ce_realFinSum_congr : ∀ {n : Nat} {f g : Fin n → CauchyReal},
    (∀ i, f i ≈ᵣ g i) → ce_realFinSum n f ≈ᵣ ce_realFinSum n g
  | 0, _, _, _ => realEquiv_refl _
  | _ + 1, _, _, h =>
    realAdd_congr (ce_realFinSum_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h _)

private theorem ce_realFinSum_zero : ∀ {n : Nat} {f : Fin n → CauchyReal},
    (∀ i, f i ≈ᵣ realZero) → ce_realFinSum n f ≈ᵣ realZero
  | 0, _, _ => realEquiv_refl _
  | _ + 1, _, h =>
    realEquiv_trans
      (realAdd_congr (ce_realFinSum_zero (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h _))
      (realZero_add _)



private theorem ce_realFinSum_neg : ∀ {n : Nat} (f : Fin n → CauchyReal),
    ce_realFinSum n (fun i => realNeg (f i)) ≈ᵣ realNeg (ce_realFinSum n f)
  | 0, _ => realEquiv_symm _root_.AxiomaticCircuits.realNeg_zero
  | n + 1, f =>
    realEquiv_trans
      (realAdd_congr (ce_realFinSum_neg (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (realEquiv_refl _))
      (realEquiv_symm (_root_.AxiomaticCircuits.realNeg_add
        (ce_realFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩)))

private theorem ce_realAdd_rearr4 (a b c d : CauchyReal) :
    realAdd (realAdd a b) (realAdd c d) ≈ᵣ realAdd (realAdd a c) (realAdd b d) := by
  have h1 := realAdd_assoc a b (realAdd c d)
  have h2 := realEquiv_symm (realAdd_assoc b c d)
  have h3 := realAdd_comm b c
  have h4 := realAdd_assoc c b d
  have h5 := realEquiv_symm (realAdd_assoc a c (realAdd b d))
  exact realEquiv_trans h1
    (realEquiv_trans (realAdd_congr (realEquiv_refl a)
      (realEquiv_trans h2 (realEquiv_trans (realAdd_congr h3 (realEquiv_refl d)) h4))) h5)


private theorem ce_realFinSum_add : ∀ {n : Nat} (f g : Fin n → CauchyReal),
    ce_realFinSum n (fun i => realAdd (f i) (g i)) ≈ᵣ
      realAdd (ce_realFinSum n f) (ce_realFinSum n g)
  | 0, _, _ => realEquiv_symm (realZero_add realZero)
  | n + 1, f, g =>
    realEquiv_trans
      (realAdd_congr
        (ce_realFinSum_add (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (realEquiv_refl _))
      (ce_realAdd_rearr4
        (ce_realFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (ce_realFinSum n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩)
        (g ⟨n, Nat.lt_succ_self n⟩))




private theorem ce_realFinSum_delta : ∀ (n : Nat) (t : Nat) (ht : t < n) (a : Fin n → CauchyReal),
    ce_realFinSum n (fun v => if Nat.beq v.val t then a v else realZero) ≈ᵣ a ⟨t, ht⟩
  | 0, _, ht, _ => nomatch ht
  | n + 1, t, ht, a =>
    match hbeq : Nat.beq n t with
    | true =>
      have hnt : n = t := _root_.AxiomaticCircuits.shared_558_beq_eq hbeq
      have hpref : ce_realFinSum n
          (fun v => if Nat.beq v.val t then a ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ else realZero) ≈ᵣ realZero :=
        ce_realFinSum_zero (fun v => by
          have hne : (Nat.beq v.val t) = false := _root_.FieldLean.Core.uNat_beq_false_of_ne (fun hvt => by
            have hlt : v.val < n := v.isLt
            rw [hvt, ← hnt] at hlt
            exact Nat.lt_irrefl n hlt)
          rw [hne]; exact realEquiv_refl realZero)
      have hlast : a ⟨n, Nat.lt_succ_self n⟩ ≈ᵣ a ⟨t, ht⟩ := by
        cases hnt
        exact realEquiv_refl _
      by
        change realAdd
          (ce_realFinSum n (fun v => if Nat.beq v.val t then a ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ else realZero))
          (if Nat.beq n t then a ⟨n, Nat.lt_succ_self n⟩ else realZero) ≈ᵣ a ⟨t, ht⟩
        rw [hbeq]
        exact realEquiv_trans (realAdd_congr hpref hlast) (realZero_add _)
    | false =>
      have hne : n ≠ t := _root_.AxiomaticCircuits.shared_230_beq_ne hbeq
      have ht_lt : t < n :=
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
        | Or.inl h => h
        | Or.inr h => False.elim (hne h.symm)
      have ih := ce_realFinSum_delta n t ht_lt (fun v => a ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩)
      by
        change realAdd
          (ce_realFinSum n (fun v => if Nat.beq v.val t then a ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ else realZero))
          (if Nat.beq n t then a ⟨n, Nat.lt_succ_self n⟩ else realZero) ≈ᵣ a ⟨t, ht⟩
        rw [hbeq]
        exact realEquiv_trans (realAdd_congr ih (realEquiv_refl realZero)) (realAdd_zero _)

/-- Constructive `CauchyReal` graph coboundary (branch voltage): `φ(src e) - φ(dst e)`. -/
def ce_realCoboundary {N E : Nat} (src dst : Fin E → Fin N)
    (φ : Fin N → CauchyReal) (e : Fin E) : CauchyReal :=
  realSub (φ (src e)) (φ (dst e))

/-- Per-edge incidence contribution to vertex divergence (`+c` at `src`, `-c` at `dst`, `0` on self-loops/non-incident). -/
private def ce_incTerm {N : Nat} (s d : Fin N) (c : CauchyReal) (v : Fin N) : CauchyReal :=
  if Nat.beq s.val v.val then
    (if Nat.beq d.val v.val then realZero else c)
  else
    (if Nat.beq d.val v.val then realNeg c else realZero)

/-- Constructive `CauchyReal` graph node divergence (net outgoing current at vertex `v`). -/
def ce_realDivergence {N E : Nat} (src dst : Fin E → Fin N)
    (i : Fin E → CauchyReal) (v : Fin N) : CauchyReal :=
  ce_realFinSum E (fun e =>
    if Nat.beq (src e).val v.val then
      (if Nat.beq (dst e).val v.val then realZero else i e)
    else
      (if Nat.beq (dst e).val v.val then realNeg (i e) else realZero))

private theorem ce_realIncTerm_eq_sub {N : Nat} (s d : Fin N) (c : CauchyReal) (v : Fin N) :
    ce_incTerm s d c v ≈ᵣ
      realSub (if Nat.beq s.val v.val then c else realZero)
              (if Nat.beq d.val v.val then c else realZero) := by
  unfold ce_incTerm
  cases hs : Nat.beq s.val v.val <;> cases hd : Nat.beq d.val v.val
  · exact realEquiv_symm (realAdd_neg_cancel realZero)
  · exact realEquiv_symm (realZero_add (realNeg c))
  · exact realEquiv_symm (realEquiv_trans (realAdd_congr (realEquiv_refl c) _root_.AxiomaticCircuits.realNeg_zero) (realAdd_zero c))
  · exact realEquiv_symm (realAdd_neg_cancel c)

private theorem ce_realGreenGauss_single {N : Nat} (s d : Fin N)
    (φ : Fin N → CauchyReal) (c : CauchyReal) :
    ce_realFinSum N (fun v => realMul (φ v) (ce_incTerm s d c v)) ≈ᵣ
      realMul (realSub (φ s) (φ d)) c := by
  have h1 : ce_realFinSum N (fun v => realMul (φ v) (ce_incTerm s d c v)) ≈ᵣ
      ce_realFinSum N (fun v =>
        realAdd (realMul (φ v) (if Nat.beq s.val v.val then c else realZero))
                (realNeg (realMul (φ v) (if Nat.beq d.val v.val then c else realZero)))) :=
    ce_realFinSum_congr (fun v =>
      realEquiv_trans
        (realMul_congr (realEquiv_refl (φ v)) (ce_realIncTerm_eq_sub s d c v))
        (realEquiv_trans
          (realLeft_distrib (φ v) _ _)
          (realAdd_congr (realEquiv_refl _) (_root_.AxiomaticCircuits.realMul_neg_right (φ v) _))))
  have h2 := ce_realFinSum_add
    (fun v => realMul (φ v) (if Nat.beq s.val v.val then c else realZero))
    (fun v => realNeg (realMul (φ v) (if Nat.beq d.val v.val then c else realZero)))
  have hsum_s : ce_realFinSum N (fun v => realMul (φ v) (if Nat.beq s.val v.val then c else realZero)) ≈ᵣ
      realMul (φ s) c := by
    have hcongr : ce_realFinSum N (fun v => realMul (φ v) (if Nat.beq s.val v.val then c else realZero)) ≈ᵣ
        ce_realFinSum N (fun v => if Nat.beq v.val s.val then realMul (φ v) c else realZero) :=
      ce_realFinSum_congr (fun v => by
        rw [ce_nat_beq_comm_aux s.val v.val]
        cases hbeq : Nat.beq v.val s.val
        · exact _root_.AxiomaticCircuits.realMul_zero_right (φ v)
        · exact realEquiv_refl _)
    exact realEquiv_trans hcongr (ce_realFinSum_delta N s.val s.isLt (fun v => realMul (φ v) c))
  have hsum_d : ce_realFinSum N (fun v => realNeg (realMul (φ v) (if Nat.beq d.val v.val then c else realZero))) ≈ᵣ
      realNeg (realMul (φ d) c) := by
    have hneg_sum := ce_realFinSum_neg (fun v => realMul (φ v) (if Nat.beq d.val v.val then c else realZero))
    have hcongr : ce_realFinSum N (fun v => realMul (φ v) (if Nat.beq d.val v.val then c else realZero)) ≈ᵣ
        ce_realFinSum N (fun v => if Nat.beq v.val d.val then realMul (φ v) c else realZero) :=
      ce_realFinSum_congr (fun v => by
        rw [ce_nat_beq_comm_aux d.val v.val]
        cases hbeq : Nat.beq v.val d.val
        · exact _root_.AxiomaticCircuits.realMul_zero_right (φ v)
        · exact realEquiv_refl _)
    exact realEquiv_trans hneg_sum
      (realNeg_congr (realEquiv_trans hcongr (ce_realFinSum_delta N d.val d.isLt (fun v => realMul (φ v) c))))
  have h3 : realAdd (realMul (φ s) c) (realNeg (realMul (φ d) c)) ≈ᵣ
      realMul (realSub (φ s) (φ d)) c :=
    realEquiv_symm (realEquiv_trans
      (realRight_distrib (φ s) (realNeg (φ d)) c)
      (realAdd_congr (realEquiv_refl _) (_root_.AxiomaticCircuits.realMul_neg_left (φ d) c)))
  exact realEquiv_trans h1 (realEquiv_trans h2 (realEquiv_trans (realAdd_congr hsum_s hsum_d) h3))

/-- **Exact `CauchyReal` Discrete Green–Gauss Adjoint Identity (Tellegen Orthogonality)**:
    For **ALL** node potentials `φ : Fin N → CauchyReal` and **ALL** branch currents
    `i : Fin E → CauchyReal`, the branch power sum equals the potential–divergence inner product:
    `∑_e (φ(src e) - φ(dst e)) * i(e) ≈ᵣ ∑_v φ(v) * (div i)(v)`. -/
theorem real_tellegen_coboundary_divergence_orthog {N : Nat} :
    ∀ (E : Nat) (src dst : Fin E → Fin N) (φ : Fin N → CauchyReal) (i : Fin E → CauchyReal),
      ce_realFinSum E (fun e => realMul (ce_realCoboundary src dst φ e) (i e)) ≈ᵣ
        ce_realFinSum N (fun v => realMul (φ v) (ce_realDivergence src dst i v))
  | 0, _, _, φ, _ =>
    realEquiv_symm (ce_realFinSum_zero (fun v => _root_.AxiomaticCircuits.realMul_zero_right (φ v)))
  | E + 1, src, dst, φ, i => by
    let src' : Fin E → Fin N := fun e => src ⟨e.val, Nat.lt_succ_of_lt e.isLt⟩
    let dst' : Fin E → Fin N := fun e => dst ⟨e.val, Nat.lt_succ_of_lt e.isLt⟩
    let i' : Fin E → CauchyReal := fun e => i ⟨e.val, Nat.lt_succ_of_lt e.isLt⟩
    let eLast : Fin (E + 1) := ⟨E, Nat.lt_succ_self E⟩
    have ih := real_tellegen_coboundary_divergence_orthog E src' dst' φ i'
    have hlast := realEquiv_symm (ce_realGreenGauss_single (src eLast) (dst eLast) φ (i eLast))
    have hstep := realAdd_congr ih hlast
    have hrhs_add := realEquiv_symm (ce_realFinSum_add
      (fun v => realMul (φ v) (ce_realDivergence src' dst' i' v))
      (fun v => realMul (φ v) (ce_incTerm (src eLast) (dst eLast) (i eLast) v)))
    have hrhs_dist := ce_realFinSum_congr (fun v =>
      realEquiv_symm (realLeft_distrib (φ v)
        (ce_realDivergence src' dst' i' v)
        (ce_incTerm (src eLast) (dst eLast) (i eLast) v)))
    exact realEquiv_trans hstep (realEquiv_trans hrhs_add hrhs_dist)

/-- **Genuine `CauchyReal` Tellegen KCL Power Orthogonality**:
    Under true node-wise Kirchhoff's Current Law (`∀ v, div i v ≈ᵣ 0`), allowing arbitrary
    non-zero circulating loop currents, total branch power vanishes identically over `CauchyReal`. -/
theorem real_tellegen_kcl_zero {N E : Nat} (src dst : Fin E → Fin N)
    (φ : Fin N → CauchyReal) (i : Fin E → CauchyReal)
    (hkcl : ∀ v : Fin N, ce_realDivergence src dst i v ≈ᵣ realZero) :
    ce_realFinSum E (fun e => realMul (ce_realCoboundary src dst φ e) (i e)) ≈ᵣ realZero :=
  realEquiv_trans
    (real_tellegen_coboundary_divergence_orthog E src dst φ i)
    (ce_realFinSum_zero (fun v =>
      realEquiv_trans (realMul_congr (realEquiv_refl (φ v)) (hkcl v))
        (_root_.AxiomaticCircuits.realMul_zero_right (φ v))))

/-- **Non-Vacuous Circulating Triangle Loop Current Witness** on the 3-node, 3-edge directed
    cycle `0 → 1 → 2 → 0` with unit circulating loop current `i = fun _ => realOne` and distinct
    node potentials `φ = [0, 1, 3]`. Proves exact node-wise KCL and zero total branch power. -/
theorem real_tellegen_nonzero_loop_current_witness :
    let src : Fin 3 → Fin 3 := fun e =>
      match e.val with
      | 0 => ⟨0, Nat.zero_lt_succ 2⟩
      | Nat.succ 0 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
      | Nat.succ (Nat.succ _) => ⟨2, Nat.lt_succ_self 2⟩
    let dst : Fin 3 → Fin 3 := fun e =>
      match e.val with
      | 0 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
      | Nat.succ 0 => ⟨2, Nat.lt_succ_self 2⟩
      | Nat.succ (Nat.succ _) => ⟨0, Nat.zero_lt_succ 2⟩
    let φ : Fin 3 → CauchyReal := fun v =>
      match v.val with
      | 0 => realZero
      | Nat.succ 0 => realOne
      | Nat.succ (Nat.succ _) => realOfRat (3 : FieldLeanRat)
    let i : Fin 3 → CauchyReal := fun _ => realOne
    (∀ v : Fin 3, ce_realDivergence src dst i v ≈ᵣ realZero) ∧
    ce_realFinSum 3 (fun e => realMul (ce_realCoboundary src dst φ e) (i e)) ≈ᵣ realZero := by
  let src : Fin 3 → Fin 3 := fun e =>
    match e.val with
    | 0 => ⟨0, Nat.zero_lt_succ 2⟩
    | Nat.succ 0 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    | Nat.succ (Nat.succ _) => ⟨2, Nat.lt_succ_self 2⟩
  let dst : Fin 3 → Fin 3 := fun e =>
    match e.val with
    | 0 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    | Nat.succ 0 => ⟨2, Nat.lt_succ_self 2⟩
    | Nat.succ (Nat.succ _) => ⟨0, Nat.zero_lt_succ 2⟩
  let φ : Fin 3 → CauchyReal := fun v =>
    match v.val with
    | 0 => realZero
    | Nat.succ 0 => realOne
    | Nat.succ (Nat.succ _) => realOfRat (3 : FieldLeanRat)
  let i : Fin 3 → CauchyReal := fun _ => realOne
  have hkcl : ∀ v : Fin 3, ce_realDivergence src dst i v ≈ᵣ realZero := fun v => by
    match v with
    | ⟨0, _⟩ =>
      change realAdd (realAdd (realAdd realZero realOne) realZero) (realNeg realOne) ≈ᵣ realZero
      have h1 := realAdd_congr (realAdd_congr (realZero_add realOne) (realEquiv_refl realZero))
        (realEquiv_refl (realNeg realOne))
      have h2 := realAdd_congr (realAdd_zero realOne) (realEquiv_refl (realNeg realOne))
      exact realEquiv_trans h1 (realEquiv_trans h2 (realAdd_neg_cancel realOne))
    | ⟨Nat.succ 0, _⟩ =>
      change realAdd (realAdd (realAdd realZero (realNeg realOne)) realOne) realZero ≈ᵣ realZero
      have h1 := realAdd_zero (realAdd (realAdd realZero (realNeg realOne)) realOne)
      have h2 := realAdd_congr (realZero_add (realNeg realOne)) (realEquiv_refl realOne)
      exact realEquiv_trans h1 (realEquiv_trans h2 (realNeg_add_cancel realOne))
    | ⟨Nat.succ (Nat.succ 0), _⟩ =>
      change realAdd (realAdd (realAdd realZero realZero) (realNeg realOne)) realOne ≈ᵣ realZero
      have h1 := realAdd_congr (realAdd_congr (realZero_add realZero) (realEquiv_refl (realNeg realOne)))
        (realEquiv_refl realOne)
      have h2 := realAdd_congr (realZero_add (realNeg realOne)) (realEquiv_refl realOne)
      exact realEquiv_trans h1 (realEquiv_trans h2 (realNeg_add_cancel realOne))
    | ⟨Nat.succ (Nat.succ (Nat.succ m)), hm⟩ =>
      exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm))))
  exact ⟨hkcl, real_tellegen_kcl_zero src dst φ i hkcl⟩

/-- Canonical Universal Core Setoid Carrier of Bishop–Bridges Constructive Real Numbers `(CauchyReal, ≈ᵣ)`. -/
def uCauchyRealSetoid : FieldLean.Core.SetoidCarrier.{0} where
  Carrier := CauchyReal
  equiv   := RealEquiv
  refl    := realEquiv_refl
  symm    := realEquiv_symm
  trans   := realEquiv_trans

/-- Canonical Universal Core Commutative Setoid Ring instance on `CauchyReal`. -/
def uCauchyRealCommRing : FieldLean.Core.USetoidCommRing uCauchyRealSetoid where
  zero           := realZero
  one            := realOne
  add            := realAdd
  neg            := realNeg
  sub            := realSub
  mul            := realMul
  add_congr      := realAdd_congr
  mul_congr      := realMul_congr
  neg_congr      := realNeg_congr
  sub_def        := fun x y => realEquiv_refl (realSub x y)
  add_assoc      := realAdd_assoc
  add_comm       := realAdd_comm
  zero_add       := realZero_add
  add_zero       := realAdd_zero
  neg_add_cancel := realNeg_add_cancel
  add_neg_cancel := realAdd_neg_cancel
  mul_assoc      := realMul_assoc
  mul_comm       := realMul_comm
  one_mul        := realOne_mul
  mul_one        := realMul_one
  zero_mul       := fun x k => ⟨0, fun n _ => by
    show ratAbs (0 * x.seq n - 0) ≤ invSucc k
    rw [zero_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  mul_zero       := fun x k => ⟨0, fun n _ => by
    show ratAbs (x.seq n * 0 - 0) ≤ invSucc k
    rw [mul_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  left_distrib   := realLeft_distrib
  right_distrib  := realRight_distrib

/-- Quantitative Modulus Extraction from `x ≈ᵣ y` (`0 Classical.choice`):
    `x ≈ᵣ y` forces `|x.seq n - y.seq n| ≤ invSucc k` at every computable index
    `n ≥ max (x.mod (3*k+2)) (y.mod (3*k+2))`. -/
theorem uCauchyReal_quant_equiv {x y : CauchyReal} (hxy : x ≈ᵣ y) (k n : Nat)
    (hx : x.mod (3 * k + 2) ≤ n) (hy : y.mod (3 * k + 2) ≤ n) :
    ratAbs (x.seq n - y.seq n) ≤ invSucc k := by
  let j := 3 * k + 2
  let ⟨N, hN⟩ := hxy j
  let m := natMax n N
  have hnm : n ≤ m := le_natMax_left n N
  have hNm : N ≤ m := le_natMax_right n N
  have h1 : ratAbs (x.seq n - x.seq m) ≤ invSucc j :=
    x.cauchy j n m hx (Nat.le_trans hx hnm)
  have h2 : ratAbs (x.seq m - y.seq m) ≤ invSucc j := hN m hNm
  have h3 : ratAbs (y.seq m - y.seq n) ≤ invSucc j :=
    y.cauchy j m n (Nat.le_trans hy hnm) hy
  have htri1 := ratAbs_sub_le (x.seq n) (x.seq m) (y.seq n)
  have htri2 := ratAbs_sub_le (x.seq m) (y.seq m) (y.seq n)
  have hsum : ratAbs (x.seq n - y.seq n) ≤ invSucc j + (invSucc j + invSucc j) :=
    _root_.AxiomaticCircuits.hyst_le_trans htri1
      (_root_.AxiomaticCircuits.hyst_add_le_add h1
        (_root_.AxiomaticCircuits.hyst_le_trans htri2 (_root_.AxiomaticCircuits.hyst_add_le_add h2 h3)))
  rw [← add_assoc, invSucc_add3_eq k] at hsum
  exact hsum

/-- Direct `Type 0` positivity congruence `x ≈ᵣ y → RealPos x → RealPos y` (`0 Classical.choice`). -/
def uRealPos_congr_type {x y : CauchyReal} (hxy : x ≈ᵣ y) (hx : RealPos x) : RealPos y :=
  let idx' := 2 * hx.idx + 1
  let j := 3 * idx' + 2
  { idx   := idx'
    start := natMax3 hx.start (x.mod j) (y.mod j)
    bound := fun n hn => by
      have hxs : hx.start ≤ n := Nat.le_trans (le_natMax3_1 _ _ _) hn
      have hxm : x.mod j ≤ n := Nat.le_trans (le_natMax3_2 _ _ _) hn
      have hym : y.mod j ≤ n := Nat.le_trans (le_natMax3_3 _ _ _) hn
      have h1 : invSucc hx.idx ≤ x.seq n := hx.bound n hxs
      have h2 : ratAbs (x.seq n - y.seq n) ≤ invSucc idx' :=
        uCauchyReal_quant_equiv hxy idx' n hxm hym
      have hdiff : x.seq n - y.seq n ≤ invSucc idx' := (ratAbs_le_iff.mp h2).2
      have h3 : x.seq n ≤ y.seq n + invSucc idx' := by
        have ht := _root_.AxiomaticCircuits.OrderedField.add_le_add_left hdiff (y.seq n)
        rw [add_comm (y.seq n) (x.seq n - y.seq n), sub_add_cancel] at ht
        exact ht
      have h4 : invSucc idx' + invSucc idx' ≤ y.seq n + invSucc idx' :=
        _root_.AxiomaticCircuits.hyst_le_trans
          (by rw [invSucc_add_invSucc_eq hx.idx]; exact h1) h3
      have h5 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left h4 (-invSucc idx')
      rw [add_comm (-invSucc idx') (invSucc idx' + invSucc idx'),
          add_assoc, add_neg_cancel, add_zero,
          add_comm (-invSucc idx') (y.seq n + invSucc idx'),
          add_assoc, add_neg_cancel, add_zero] at h5
      exact h5 }

/-- Constructive `Type 0` positivity of `a + b` when `RealPos a` and `realZero ≤ᵣ b` (`0` axioms). -/
def uRealPos_add_nonneg {a b : CauchyReal} (ha : RealPos a) (hb : realZero ≤ᵣ b) :
    RealPos (realAdd a b) :=
  let k := 2 * ha.idx + 1
  let j := 2 * k + 1
  { idx   := k
    start := natMax ha.start (b.mod j)
    bound := fun n hn => by
      have has : ha.start ≤ n := Nat.le_trans (le_natMax_left _ _) hn
      have hbm : b.mod j ≤ n := Nat.le_trans (le_natMax_right _ _) hn
      obtain ⟨Nb, hNb⟩ := hb j
      let m := natMax n Nb
      have hbm1 : (0 : FieldLeanRat) ≤ b.seq m + invSucc j :=
        hNb m (le_natMax_right n Nb)
      have hbc : ratAbs (b.seq m - b.seq n) ≤ invSucc j :=
        b.cauchy j m n (Nat.le_trans hbm (le_natMax_left n Nb)) hbm
      have hdiff : b.seq m - b.seq n ≤ invSucc j := (ratAbs_le_iff.mp hbc).2
      have hbm_le : b.seq m ≤ b.seq n + invSucc j := by
        have ht := _root_.AxiomaticCircuits.OrderedField.add_le_add_left hdiff (b.seq n)
        rw [add_comm (b.seq n) (b.seq m - b.seq n), sub_add_cancel] at ht
        exact ht
      have hb_lb : (0 : FieldLeanRat) ≤ b.seq n + invSucc k := by
        have ht := _root_.AxiomaticCircuits.ord_add_le_add_right hbm_le (invSucc j)
        have htr := _root_.AxiomaticCircuits.hyst_le_trans hbm1 ht
        rw [add_assoc, invSucc_add_invSucc_eq k] at htr
        exact htr
      have ha_lb : invSucc k + invSucc k ≤ a.seq n := by
        rw [invSucc_add_invSucc_eq ha.idx]
        exact ha.bound n has
      have hsum := _root_.AxiomaticCircuits.hyst_add_le_add ha_lb hb_lb
      rw [add_zero] at hsum
      have hsub := _root_.AxiomaticCircuits.ord_add_le_add_right hsum (-invSucc k)
      rw [add_assoc (invSucc k) (invSucc k) (-invSucc k), add_neg_cancel, add_zero,
          add_assoc (a.seq n) (b.seq n + invSucc k) (-invSucc k),
          add_assoc (b.seq n) (invSucc k) (-invSucc k), add_neg_cancel, add_zero] at hsub
      exact hsub }

/-- Constructive `Type 0` right-factor positivity deduction:
    `RealPos w → RealPos (realMul u w) → RealPos u` (`0` axioms). -/
def uRealPos_of_mul_pos_right {u w : CauchyReal} (hw : RealPos w)
    (huw : RealPos (realMul u w)) : RealPos u :=
  let B := realBound w
  let idx := B * (huw.idx + 1) - 1
  { idx   := idx
    start := natMax3 hw.start (w.mod 0) huw.start
    bound := fun n hn => by
      have hB_pos : 0 < B := realBound_pos w
      have hB_pred : (B - 1) + 1 = B := _root_.AxiomaticCircuits.nat_sub_add_cancel hB_pos
      have hw_lb : invSucc hw.idx ≤ w.seq n :=
        hw.bound n (Nat.le_trans (le_natMax3_1 _ _ _) hn)
      have hw_bd : ratAbs (w.seq n) ≤ ratNatCast B :=
        realBound_spec w n (Nat.le_trans (le_natMax3_2 _ _ _) hn)
      have huw_lb : invSucc huw.idx ≤ u.seq n * w.seq n :=
        huw.bound n (Nat.le_trans (le_natMax3_3 _ _ _) hn)
      have hw_pos : (0 : FieldLeanRat) < w.seq n :=
        _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (invSucc_pos hw.idx) hw_lb
      have huw_pos : (0 : FieldLeanRat) < u.seq n * w.seq n :=
        _root_.AxiomaticCircuits.ord_lt_of_lt_of_le (invSucc_pos huw.idx) huw_lb
      have hu_nn : (0 : FieldLeanRat) ≤ u.seq n := by
        cases OrderedField.lt_trichotomy (u.seq n) 0 with
        | inl huneg =>
          have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right
            (le_of_lt huneg) (le_of_lt hw_pos)
          rw [zero_mul] at hm
          exact False.elim (OrderedField.lt_irrefl (0 : FieldLeanRat)
            (_root_.AxiomaticCircuits.ord_lt_of_lt_of_le huw_pos hm))
        | inr hor =>
          cases hor with
          | inl heq => rw [heq]; exact le_refl 0
          | inr hupos => exact le_of_lt hupos
      have hw_le_B : w.seq n ≤ ratNatCast B := by
        rw [← ratAbs_of_nonneg (le_of_lt hw_pos)]
        exact hw_bd
      have hprod_le : u.seq n * w.seq n ≤ u.seq n * ratNatCast B :=
        _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hw_le_B hu_nn
      have hstep : ratNatCast B * invSucc idx ≤ ratNatCast B * u.seq n := by
        have hmul_eq : ratNatCast B * invSucc idx = invSucc huw.idx := by
          change ratNatCast B * invSucc (B * (huw.idx + 1) - 1) = invSucc huw.idx
          rw [← hB_pred]
          exact invSucc_mul_eq
        rw [hmul_eq, mul_comm (ratNatCast B) (u.seq n)]
        exact _root_.AxiomaticCircuits.hyst_le_trans huw_lb hprod_le
      have hB_rat_pos : (0 : FieldLeanRat) < ratNatCast B := by
        rw [← hB_pred]; exact ratNatCast_pos (B - 1)
      have hinv := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hstep
        (le_of_lt (inv_pos hB_rat_pos))
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt hB_rat_pos), one_mul, one_mul] at hinv
      exact hinv }

/-- Constructive `Type 0` positivity of `realSqrt x hx_nn` whenever `RealPos x` (`0` axioms). -/
def uRealSqrt_pos {x : CauchyReal} (hx_nn : realZero ≤ᵣ x) (hx_pos : RealPos x) :
    RealPos (realSqrt x hx_nn) :=
  let s := realSqrt x hx_nn
  let hs2 : RealPos (realMul s s) :=
    uRealPos_congr_type (realEquiv_symm (realSqrt_mul_self x hx_nn)) hx_pos
  let B := realBound s
  let idx := B * (hs2.idx + 1) - 1
  let k := 2 * idx + 1
  let j := 2 * k + 1
  { idx   := idx
    start := natMax3 hs2.start (s.mod 0) (s.mod j)
    bound := fun n hn => by
      have hB_pos : 0 < B := realBound_pos s
      have hB_pred : (B - 1) + 1 = B := _root_.AxiomaticCircuits.nat_sub_add_cancel hB_pos
      have hs2_lb : invSucc hs2.idx ≤ s.seq n * s.seq n :=
        hs2.bound n (Nat.le_trans (le_natMax3_1 _ _ _) hn)
      have hs_bd : ratAbs (s.seq n) ≤ ratNatCast B :=
        realBound_spec s n (Nat.le_trans (le_natMax3_2 _ _ _) hn)
      have hsm : s.mod j ≤ n := Nat.le_trans (le_natMax3_3 _ _ _) hn
      have hsq_nn : (0 : FieldLeanRat) ≤ s.seq n * s.seq n := sq_nonneg (s.seq n)
      have hsq_abs : s.seq n * s.seq n = ratAbs (s.seq n) * ratAbs (s.seq n) := by
        rw [← ratAbs_mul, ratAbs_of_nonneg hsq_nn]
      have hprod_le : s.seq n * s.seq n ≤ ratAbs (s.seq n) * ratNatCast B := by
        rw [hsq_abs]
        exact _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hs_bd (ratAbs_nonneg (s.seq n))
      have hstep : ratNatCast B * invSucc idx ≤ ratNatCast B * ratAbs (s.seq n) := by
        have hmul_eq : ratNatCast B * invSucc idx = invSucc hs2.idx := by
          change ratNatCast B * invSucc (B * (hs2.idx + 1) - 1) = invSucc hs2.idx
          rw [← hB_pred]
          exact invSucc_mul_eq
        rw [hmul_eq, mul_comm (ratNatCast B) (ratAbs (s.seq n))]
        exact _root_.AxiomaticCircuits.hyst_le_trans hs2_lb hprod_le
      have hB_rat_pos : (0 : FieldLeanRat) < ratNatCast B := by
        rw [← hB_pred]; exact ratNatCast_pos (B - 1)
      have habs_lb : invSucc idx ≤ ratAbs (s.seq n) := by
        have hinv := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hstep
          (le_of_lt (inv_pos hB_rat_pos))
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt hB_rat_pos), one_mul, one_mul] at hinv
        exact hinv
      obtain ⟨Ns, hNs⟩ := realSqrt_nonneg x hx_nn j
      let m := natMax n Ns
      have hsm1 : (0 : FieldLeanRat) ≤ s.seq m + invSucc j := hNs m (le_natMax_right n Ns)
      have hsc : ratAbs (s.seq m - s.seq n) ≤ invSucc j :=
        s.cauchy j m n (Nat.le_trans hsm (le_natMax_left n Ns)) hsm
      have hsm_le : s.seq m ≤ s.seq n + invSucc j := by
        have ht := _root_.AxiomaticCircuits.OrderedField.add_le_add_left (ratAbs_le_iff.mp hsc).2 (s.seq n)
        rw [add_comm (s.seq n) (s.seq m - s.seq n), sub_add_cancel] at ht
        exact ht
      have hs_ge : (0 : FieldLeanRat) ≤ s.seq n + invSucc k := by
        have ht := _root_.AxiomaticCircuits.ord_add_le_add_right hsm_le (invSucc j)
        have htr := _root_.AxiomaticCircuits.hyst_le_trans hsm1 ht
        rw [add_assoc, invSucc_add_invSucc_eq k] at htr
        exact htr
      have hs_nn : (0 : FieldLeanRat) ≤ s.seq n := by
        cases OrderedField.lt_trichotomy (s.seq n) 0 with
        | inl hneg =>
          have hneg_abs : ratAbs (s.seq n) = -(s.seq n) := by
            unfold ratAbs
            cases instDecidableLtFieldLeanRat (s.seq n) 0 with
            | isTrue _ => rfl
            | isFalse hnf => exact False.elim (hnf hneg)
          rw [hneg_abs] at habs_lb
          have hsum := _root_.AxiomaticCircuits.hyst_add_le_add habs_lb hs_ge
          rw [add_zero, ← add_assoc (-(s.seq n)) (s.seq n) (invSucc k),
              neg_add_cancel, zero_add, ← invSucc_add_invSucc_eq idx] at hsum
          have hbad := _root_.AxiomaticCircuits.ord_add_le_add_right hsum (-invSucc k)
          change (invSucc k + invSucc k) + -invSucc k ≤ invSucc k + -invSucc k at hbad
          rw [add_assoc, add_neg_cancel, add_zero] at hbad
          exact False.elim (OrderedField.lt_irrefl (0 : FieldLeanRat)
            (_root_.AxiomaticCircuits.ord_lt_of_lt_of_le (invSucc_pos k) hbad))
        | inr hor =>
          cases hor with
          | inl heq => rw [heq]; exact le_refl 0
          | inr hpos => exact le_of_lt hpos
      rwa [ratAbs_of_nonneg hs_nn] at habs_lb }

/-- Canonical non-unfolding radical `√d : CauchyReal` for any `NonSquarePosClass FieldLeanRat d`. -/
def quadSqrtD (d : FieldLeanRat) [FactNonSq : NonSquarePosClass FieldLeanRat d] : CauchyReal :=
  realSqrt (realOfRat d) ((realOfRat_le_iff 0 d).mpr (le_of_lt FactNonSq.proof.d_pos))

theorem quadSqrtD_nonneg (d : FieldLeanRat) [FactNonSq : NonSquarePosClass FieldLeanRat d] :
    realZero ≤ᵣ quadSqrtD d :=
  realSqrt_nonneg (realOfRat d) ((realOfRat_le_iff 0 d).mpr (le_of_lt FactNonSq.proof.d_pos))

theorem quadSqrtD_mul_self (d : FieldLeanRat) [FactNonSq : NonSquarePosClass FieldLeanRat d] :
    realMul (quadSqrtD d) (quadSqrtD d) ≈ᵣ realOfRat d :=
  realSqrt_mul_self (realOfRat d) ((realOfRat_le_iff 0 d).mpr (le_of_lt FactNonSq.proof.d_pos))

def quadSqrtD_pos (d : FieldLeanRat) [FactNonSq : NonSquarePosClass FieldLeanRat d] :
    RealPos (quadSqrtD d) :=
  uRealSqrt_pos ((realOfRat_le_iff 0 d).mpr (le_of_lt FactNonSq.proof.d_pos))
    (realPos_of_rat_pos FactNonSq.proof.d_pos)

/-- General constructive embedding of `QuadExt FieldLeanRat d` (`ℚ(√d)`) into `CauchyReal`
    for any `d : FieldLeanRat` with `[NonSquarePosClass FieldLeanRat d]` (`0` axioms). -/
def quadExtRatToReal (d : FieldLeanRat) [NonSquarePosClass FieldLeanRat d]
    (z : QuadExt FieldLeanRat d) : CauchyReal :=
  realAdd (realOfRat z.re) (realMul (realOfRat z.im) (quadSqrtD d))

/-- Canonical `ℚ(√2) → CauchyReal` specialization of `quadExtRatToReal`. -/
abbrev quadExtSqrt2ToReal (z : QuadExt FieldLeanRat (2 : FieldLeanRat)) : CauchyReal :=
  quadExtRatToReal (2 : FieldLeanRat) z

theorem quadExtRatToReal_zero (d : FieldLeanRat) [NonSquarePosClass FieldLeanRat d] :
    quadExtRatToReal d (0 : QuadExt FieldLeanRat d) ≈ᵣ realZero := by
  let sd := quadSqrtD d
  change realAdd (realOfRat 0) (realMul (realOfRat 0) sd) ≈ᵣ realZero
  exact FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
    (FieldLean.Core.uListEnv realZero [sd])
    (.add .zero (.mul .zero (.var 0))) .zero
    (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)

theorem quadExtRatToReal_one (d : FieldLeanRat) [NonSquarePosClass FieldLeanRat d] :
    quadExtRatToReal d (1 : QuadExt FieldLeanRat d) ≈ᵣ realOne := by
  let sd := quadSqrtD d
  change realAdd (realOfRat 1) (realMul (realOfRat 0) sd) ≈ᵣ realOne
  exact FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
    (FieldLean.Core.uListEnv realZero [sd])
    (.add .one (.mul .zero (.var 0))) .one
    (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)

theorem quadExtRatToReal_add (d : FieldLeanRat) [NonSquarePosClass FieldLeanRat d]
    (z w : QuadExt FieldLeanRat d) :
    quadExtRatToReal d (z + w) ≈ᵣ realAdd (quadExtRatToReal d z) (quadExtRatToReal d w) := by
  let sd := quadSqrtD d
  exact realEquiv_trans
    (realAdd_congr (ratToRealSetoidHom_add z.re w.re)
      (realMul_congr (ratToRealSetoidHom_add z.im w.im) (realEquiv_refl sd)))
    (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
      (FieldLean.Core.uListEnv realZero
        [realOfRat z.re, realOfRat w.re, realOfRat z.im, realOfRat w.im, sd])
      (.add (.add (.var 0) (.var 1)) (.mul (.add (.var 2) (.var 3)) (.var 4)))
      (.add (.add (.var 0) (.mul (.var 2) (.var 4))) (.add (.var 1) (.mul (.var 3) (.var 4))))
      (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))

theorem quadExtRatToReal_mul (d : FieldLeanRat) [NonSquarePosClass FieldLeanRat d]
    (z w : QuadExt FieldLeanRat d) :
    quadExtRatToReal d (z * w) ≈ᵣ realMul (quadExtRatToReal d z) (quadExtRatToReal d w) := by
  let R := uCauchyRealCommRing
  let sd := quadSqrtD d
  let a := realOfRat z.re
  let b := realOfRat z.im
  let c := realOfRat w.re
  let e := realOfRat w.im
  let dr := realOfRat d
  have hlhs_re : realOfRat (z.re * w.re + d * (z.im * w.im)) ≈ᵣ
      realAdd (realMul a c) (realMul dr (realMul b e)) :=
    realEquiv_trans (ratToRealSetoidHom_add _ _)
      (realAdd_congr (ratToRealSetoidHom_mul z.re w.re)
        (realEquiv_trans (ratToRealSetoidHom_mul d (z.im * w.im))
          (realMul_congr (realEquiv_refl dr) (ratToRealSetoidHom_mul z.im w.im))))
  have hlhs_im : realMul (realOfRat (z.re * w.im + z.im * w.re)) sd ≈ᵣ
      realMul (realAdd (realMul a e) (realMul b c)) sd :=
    realMul_congr
      (realEquiv_trans (ratToRealSetoidHom_add _ _)
        (realAdd_congr (ratToRealSetoidHom_mul z.re w.im) (ratToRealSetoidHom_mul z.im w.re)))
      (realEquiv_refl sd)
  have hsd2 : realAdd (realMul a c) (realMul dr (realMul b e)) ≈ᵣ
      realAdd (realMul a c) (realMul (realMul sd sd) (realMul b e)) :=
    realAdd_congr (realEquiv_refl _)
      (realMul_congr (realEquiv_symm (quadSqrtD_mul_self d)) (realEquiv_refl _))
  exact realEquiv_trans
    (realAdd_congr (realEquiv_trans hlhs_re hsd2) hlhs_im)
    (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [a, b, c, e, sd])
      (.add (.add (.mul (.var 0) (.var 2))
                  (.mul (.mul (.var 4) (.var 4)) (.mul (.var 1) (.var 3))))
            (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))
      (.mul (.add (.var 0) (.mul (.var 1) (.var 4)))
            (.add (.var 2) (.mul (.var 3) (.var 4))))
      (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))

theorem quadExtRatToReal_neg (d : FieldLeanRat) [NonSquarePosClass FieldLeanRat d]
    (z : QuadExt FieldLeanRat d) :
    quadExtRatToReal d (-z) ≈ᵣ realNeg (quadExtRatToReal d z) := by
  let sd := quadSqrtD d
  have hneg_rat : ∀ q : FieldLeanRat, realOfRat (-q) ≈ᵣ realNeg (realOfRat q) :=
    fun _ => realEquiv_refl _
  exact realEquiv_trans
    (realAdd_congr (hneg_rat z.re) (realMul_congr (hneg_rat z.im) (realEquiv_refl sd)))
    (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
      (FieldLean.Core.uListEnv realZero [realOfRat z.re, realOfRat z.im, sd])
      (.add (.neg (.var 0)) (.mul (.neg (.var 1)) (.var 2)))
      (.neg (.add (.var 0) (.mul (.var 1) (.var 2))))
      (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))

theorem quadExtRatToReal_sub (d : FieldLeanRat) [NonSquarePosClass FieldLeanRat d]
    (z w : QuadExt FieldLeanRat d) :
    quadExtRatToReal d (z - w) ≈ᵣ realSub (quadExtRatToReal d z) (quadExtRatToReal d w) := by
  have hsub : z - w = z + (-w) := OrderedField.sub_def z w
  rw [hsub]
  exact realEquiv_trans (quadExtRatToReal_add d z (-w))
    (realAdd_congr (realEquiv_refl _) (quadExtRatToReal_neg d w))

theorem quadExtRatToReal_ofBase (d q : FieldLeanRat) [NonSquarePosClass FieldLeanRat d] :
    quadExtRatToReal d ⟨q, 0⟩ ≈ᵣ realOfRat q :=
  FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
    (FieldLean.Core.uListEnv realZero [realOfRat q, quadSqrtD d])
    (.add (.var 0) (.mul .zero (.var 1))) (.var 0)
    (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)

/-- Constructive `Type 0` order-preservation `QuadPos z → RealPos (quadExtRatToReal d z)` (`0` axioms). -/
def quadExtRatToReal_pos (d : FieldLeanRat) [NonSquarePosClass FieldLeanRat d]
    {z : QuadExt FieldLeanRat d} (hz : QuadExt.QuadPos z) :
    RealPos (quadExtRatToReal d z) :=
  let sd := quadSqrtD d
  let hsd_pos : RealPos sd := quadSqrtD_pos d
  let hsd_nn : realZero ≤ᵣ sd := quadSqrtD_nonneg d
  match instDecidableRelLtFieldLeanRat (0 : FieldLeanRat) z.re with
  | isTrue hre_pos =>
    match instDecidableRelLtFieldLeanRat z.im (0 : FieldLeanRat) with
    | isFalse hnot_im_neg =>
      have him_nn : (0 : FieldLeanRat) ≤ z.im :=
        match OrderedField.lt_trichotomy z.im (0 : FieldLeanRat) with
        | .inl hlt => False.elim (hnot_im_neg hlt)
        | .inr (.inl heq) => heq ▸ le_refl (0 : FieldLeanRat)
        | .inr (.inr hgt) => le_of_lt hgt
      have him_sd_nn : realZero ≤ᵣ realMul (realOfRat z.im) sd := by
        intro k
        cases decEq z.im (0 : FieldLeanRat) with
        | isTrue h0 =>
          refine ⟨0, fun n _ => ?_⟩
          show (0 : FieldLeanRat) ≤ z.im * sd.seq n + invSucc k
          rw [h0, zero_mul, zero_add]; exact invSucc_nonneg k
        | isFalse _ =>
          let ⟨B, hB⟩ := rat_archimedean z.im
          let idx := (B + 1) * (k + 1) - 1
          obtain ⟨Ns, hNs⟩ := hsd_nn idx
          refine ⟨Ns, fun n hn => ?_⟩
          show (0 : FieldLeanRat) ≤ z.im * sd.seq n + invSucc k
          have hsn : (0 : FieldLeanRat) ≤ sd.seq n + invSucc idx := hNs n hn
          have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hsn him_nn
          rw [mul_zero, mul_add] at hm
          have him_le : z.im ≤ ratNatCast (B + 1) := by
            rw [← ratAbs_of_nonneg him_nn]; exact hB
          have herr : z.im * invSucc idx ≤ invSucc k := by
            have hs := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right him_le (invSucc_nonneg idx)
            rwa [invSucc_mul_eq] at hs
          exact _root_.AxiomaticCircuits.hyst_le_trans hm
            (_root_.AxiomaticCircuits.OrderedField.add_le_add_left herr (z.im * sd.seq n))
      uRealPos_add_nonneg (realPos_of_rat_pos hre_pos) him_sd_nn
    | isTrue him_neg =>
      let conjZ : QuadExt FieldLeanRat d := ⟨z.re, -z.im⟩
      have hconj_im_sd_nn : realZero ≤ᵣ realMul (realOfRat (-z.im)) sd := fun k => by
        have hp : RealPos (realMul (realOfRat (-z.im)) sd) :=
          realMul_pos (realPos_of_rat_pos (neg_pos_of_neg him_neg)) hsd_pos
        refine ⟨hp.start, fun n hn => ?_⟩
        show (0 : FieldLeanRat) ≤ (-z.im) * sd.seq n + invSucc k
        exact add_nonneg
          (_root_.AxiomaticCircuits.hyst_le_trans (invSucc_nonneg hp.idx) (hp.bound n hn))
          (invSucc_nonneg k)
      have hconj_pos : RealPos (quadExtRatToReal d conjZ) :=
        uRealPos_add_nonneg (realPos_of_rat_pos hre_pos) hconj_im_sd_nn
      have hprod_eq : z * conjZ = ⟨sq z.re - d * sq z.im, 0⟩ := by
        apply QuadExt.ext
        · change z.re * z.re + d * (z.im * (-z.im)) = sq z.re - d * sq z.im
          unfold sq
          rw [mul_neg, mul_neg, ← sub_eq_add_neg]
        · change z.re * (-z.im) + z.im * z.re = 0
          rw [mul_neg, mul_comm z.im z.re, neg_add_cancel]
      have hnorm_pos : (0 : FieldLeanRat) < sq z.re - d * sq z.im := by
        cases hz with
        | inl h1 =>
          exact False.elim (OrderedField.lt_irrefl (0 : FieldLeanRat)
            (_root_.AxiomaticCircuits.ord_lt_of_le_of_lt h1.2 him_neg))
        | inr hor =>
          cases hor with
          | inl h2 => exact _root_.AxiomaticCircuits.sub_pos_of_lt h2.2.2
          | inr h3 =>
            exact False.elim (OrderedField.lt_irrefl (0 : FieldLeanRat)
              (_root_.AxiomaticCircuits.ord_lt_of_lt_of_le hre_pos h3.1))
      have hmap_norm : quadExtRatToReal d (z * conjZ) ≈ᵣ realOfRat (sq z.re - d * sq z.im) := by
        rw [hprod_eq]
        exact quadExtRatToReal_ofBase d (sq z.re - d * sq z.im)
      uRealPos_of_mul_pos_right hconj_pos
        (uRealPos_congr_type
          (quadExtRatToReal_mul d z conjZ)
          (uRealPos_congr_type (realEquiv_symm hmap_norm) (realPos_of_rat_pos hnorm_pos)))
  | isFalse hnot_re_pos =>
    let conjZ : QuadExt FieldLeanRat d := ⟨-z.re, z.im⟩
    have hre_le0 : z.re ≤ (0 : FieldLeanRat) :=
      match OrderedField.lt_trichotomy (0 : FieldLeanRat) z.re with
      | .inl hp => False.elim (hnot_re_pos hp)
      | .inr (.inl h0) => h0.symm ▸ le_refl (0 : FieldLeanRat)
      | .inr (.inr hn) => le_of_lt hn
    have him_pos : (0 : FieldLeanRat) < z.im := by
      cases hz with
      | inl h1 => exact False.elim (hnot_re_pos h1.1)
      | inr hor =>
        cases hor with
        | inl h2 => exact False.elim (hnot_re_pos h2.1)
        | inr h3 => exact h3.2.1
    have hnre_nn : realZero ≤ᵣ realOfRat (-z.re) :=
      (realOfRat_le_iff 0 (-z.re)).mpr (by
        have h := _root_.AxiomaticCircuits.hyst_neg_le_neg hre_le0
        rwa [neg_zero] at h)
    have hconj_pos : RealPos (quadExtRatToReal d conjZ) :=
      uRealPos_congr_type
        (realAdd_comm (realMul (realOfRat z.im) sd) (realOfRat (-z.re)))
        (uRealPos_add_nonneg (realMul_pos (realPos_of_rat_pos him_pos) hsd_pos) hnre_nn)
    have hprod_eq : z * conjZ = ⟨d * sq z.im - sq z.re, 0⟩ := by
      apply QuadExt.ext
      · change z.re * (-z.re) + d * (z.im * z.im) = d * sq z.im - sq z.re
        unfold sq
        rw [mul_neg, add_comm, ← sub_eq_add_neg]
      · change z.re * z.im + z.im * (-z.re) = 0
        rw [mul_neg, mul_comm z.im z.re, add_neg_cancel]
    have hnorm_pos : (0 : FieldLeanRat) < d * sq z.im - sq z.re := by
      cases hz with
      | inl h1 => exact False.elim (hnot_re_pos h1.1)
      | inr hor =>
        cases hor with
        | inl h2 => exact False.elim (hnot_re_pos h2.1)
        | inr h3 => exact _root_.AxiomaticCircuits.sub_pos_of_lt h3.2.2
    have hmap_norm : quadExtRatToReal d (z * conjZ) ≈ᵣ realOfRat (d * sq z.im - sq z.re) := by
      rw [hprod_eq]
      exact quadExtRatToReal_ofBase d (d * sq z.im - sq z.re)
    uRealPos_of_mul_pos_right hconj_pos
      (uRealPos_congr_type
        (quadExtRatToReal_mul d z conjZ)
        (uRealPos_congr_type (realEquiv_symm hmap_norm) (realPos_of_rat_pos hnorm_pos)))

theorem quadExtRatToReal_le (d : FieldLeanRat) [NonSquarePosClass FieldLeanRat d]
    {a b : QuadExt FieldLeanRat d} (hab : a ≤ b) :
    quadExtRatToReal d a ≤ᵣ quadExtRatToReal d b := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt =>
    have hp : RealPos (realSub (quadExtRatToReal d b) (quadExtRatToReal d a)) :=
      uRealPos_congr_type (quadExtRatToReal_sub d b a) (quadExtRatToReal_pos d hlt)
    intro k
    refine ⟨hp.start, fun n hn => ?_⟩
    have h1 : (0 : FieldLeanRat) ≤
        (quadExtRatToReal d b).seq n + -((quadExtRatToReal d a).seq n) :=
      _root_.AxiomaticCircuits.hyst_le_trans (invSucc_nonneg hp.idx) (hp.bound n hn)
    have h2 := _root_.AxiomaticCircuits.OrderedField.add_le_add_left h1 ((quadExtRatToReal d a).seq n)
    rw [add_zero, add_comm ((quadExtRatToReal d b).seq n), ← add_assoc,
        add_neg_cancel, zero_add] at h2
    exact _root_.AxiomaticCircuits.hyst_le_trans h2
      (by
        have hpad := _root_.AxiomaticCircuits.OrderedField.add_le_add_left
          (invSucc_nonneg k) ((quadExtRatToReal d b).seq n)
        rwa [add_zero] at hpad)
  | inr heq =>
    rw [heq]; exact realLe_refl _

/-- `quadExtSqrt2ToReal` preserves multiplication in `ℚ(√2)` up to `CauchyReal` setoid equivalence `≈ᵣ`. -/
theorem quadExtSqrt2ToReal_mul (z w : QuadExt FieldLeanRat (2 : FieldLeanRat)) :
    quadExtSqrt2ToReal (z * w) ≈ᵣ realMul (quadExtSqrt2ToReal z) (quadExtSqrt2ToReal w) :=
  quadExtRatToReal_mul (2 : FieldLeanRat) z w

/-- `quadExtSqrt2ToReal` preserves `0`, `1`, addition, and multiplication up to `≈ᵣ`. -/
theorem quadExtSqrt2ToReal_hom :
    quadExtSqrt2ToReal ⟨0, 0⟩ ≈ᵣ realZero ∧
    quadExtSqrt2ToReal ⟨1, 0⟩ ≈ᵣ realOne ∧
    (∀ z w : QuadExt FieldLeanRat (2 : FieldLeanRat),
      quadExtSqrt2ToReal ⟨z.re + w.re, z.im + w.im⟩ ≈ᵣ
        realAdd (quadExtSqrt2ToReal z) (quadExtSqrt2ToReal w)) ∧
    (∀ z w : QuadExt FieldLeanRat (2 : FieldLeanRat),
      quadExtSqrt2ToReal (z * w) ≈ᵣ
        realMul (quadExtSqrt2ToReal z) (quadExtSqrt2ToReal w)) :=
  ⟨quadExtRatToReal_zero 2, quadExtRatToReal_one 2, quadExtRatToReal_add 2, quadExtRatToReal_mul 2⟩


/-- Setoid-enriched ordered-field homomorphism from any `[OrderedField F]` into a
    `SetoidOrderedField R` (respecting `S.equiv` and `S.lt` without requiring `Quot.sound`). -/
structure SetoidOrderedFieldHom (F : Type u) [OrderedField F]
    {R : Type u} (S : SetoidOrderedField R) : Type (u + 1) where
  toFun : F → R
  map_zero : S.equiv (toFun 0) S.zero
  map_one : S.equiv (toFun 1) S.one
  map_add : ∀ a b : F, S.equiv (toFun (a + b)) (S.add (toFun a) (toFun b))
  map_mul : ∀ a b : F, S.equiv (toFun (a * b)) (S.mul (toFun a) (toFun b))
  map_le : ∀ {a b : F}, a ≤ b → S.le (toFun a) (toFun b)
  map_lt : ∀ {a b : F}, a < b → S.lt (toFun a) (toFun b)

/-- Concrete zero-axiom `SetoidOrderedFieldHom` embedding `FieldLeanRat` into `CauchyReal`. -/
def ratToCauchyRealSetoidOrderedFieldHom :
    SetoidOrderedFieldHom FieldLeanRat instSetoidOrderedFieldCauchyReal where
  toFun := ratToRealSetoidHom
  map_zero := ratToRealSetoidHom_zero
  map_one := ratToRealSetoidHom_one
  map_add := ratToRealSetoidHom_add
  map_mul := ratToRealSetoidHom_mul
  map_le := fun {a b} hab => (realOfRat_le_iff a b).mpr hab
  map_lt := fun {a b} hab =>
    let hpos : (0 : FieldLeanRat) < b - a := by
      have h := OrderedField.add_lt_add_left hab (-a)
      rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h
      exact h
    let hp := realPos_of_rat_pos hpos
    ⟨hp.idx, hp.start, fun n hn => hp.bound n hn⟩

/-! ### Universe-Polymorphic Field Homomorphisms & `Categorical.lean` Round-Trip Bijections -/

universe v w

/-- Universe-polymorphic order-preserving field homomorphism between constructive
    `OrderedField` carriers living in potentially distinct universes `u` and `v`. -/
structure OrderedFieldHomUniv (F₁ : Type u) [OrderedField F₁]
    (F₂ : Type v) [OrderedField F₂] : Type (max u v) where
  toFun : F₁ → F₂
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b : F₁, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b : F₁, toFun (a * b) = toFun a * toFun b
  map_lt : ∀ {a b : F₁}, a < b → toFun a < toFun b

/-- Universe-polymorphic unital ring/field homomorphism between constructive
    `NonOrderedField` carriers living in potentially distinct universes `u` and `v`. -/
structure NonOrderedFieldHomUniv (K₁ : Type u) [NonOrderedField K₁]
    (K₂ : Type v) [NonOrderedField K₂] : Type (max u v) where
  toFun : K₁ → K₂
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b : K₁, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b : K₁, toFun (a * b) = toFun a * toFun b

/-- Identity morphism on `OrderedFieldHomUniv`. -/
def OrderedFieldHomUniv.id (F : Type u) [OrderedField F] : OrderedFieldHomUniv F F where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_lt := fun h => h

/-- Universe-polymorphic composition on `OrderedFieldHomUniv`. -/
def OrderedFieldHomUniv.comp {F₁ : Type u} {F₂ : Type v} {F₃ : Type w}
    [OrderedField F₁] [OrderedField F₂] [OrderedField F₃]
    (g : OrderedFieldHomUniv F₂ F₃) (f : OrderedFieldHomUniv F₁ F₂) :
    OrderedFieldHomUniv F₁ F₃ where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := (congrArg g.toFun f.map_zero).trans g.map_zero
  map_one := (congrArg g.toFun f.map_one).trans g.map_one
  map_add := fun a b => (congrArg g.toFun (f.map_add a b)).trans (g.map_add _ _)
  map_mul := fun a b => (congrArg g.toFun (f.map_mul a b)).trans (g.map_mul _ _)
  map_lt := fun h => g.map_lt (f.map_lt h)

/-- Identity morphism on `NonOrderedFieldHomUniv`. -/
def NonOrderedFieldHomUniv.id (K : Type u) [NonOrderedField K] : NonOrderedFieldHomUniv K K where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-- Universe-polymorphic composition on `NonOrderedFieldHomUniv`. -/
def NonOrderedFieldHomUniv.comp {K₁ : Type u} {K₂ : Type v} {K₃ : Type w}
    [NonOrderedField K₁] [NonOrderedField K₂] [NonOrderedField K₃]
    (g : NonOrderedFieldHomUniv K₂ K₃) (f : NonOrderedFieldHomUniv K₁ K₂) :
    NonOrderedFieldHomUniv K₁ K₃ where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := (congrArg g.toFun f.map_zero).trans g.map_zero
  map_one := (congrArg g.toFun f.map_one).trans g.map_one
  map_add := fun a b => (congrArg g.toFun (f.map_add a b)).trans (g.map_add _ _)
  map_mul := fun a b => (congrArg g.toFun (f.map_mul a b)).trans (g.map_mul _ _)

/-- Forgetful embedding from `OrderedFieldHomUniv` to `NonOrderedFieldHomUniv`. -/
def OrderedFieldHomUniv.toNonOrdered {F₁ : Type u} [OrderedField F₁]
    {F₂ : Type v} [OrderedField F₂] (f : OrderedFieldHomUniv F₁ F₂) :
    NonOrderedFieldHomUniv F₁ F₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

/-- Lift `OrderedFieldHomUniv F₁ F₂` to `Categorical.lean`'s `smc_OrdFieldHom F₁ F₂`. -/
def toSmcOrdFieldHom {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHomUniv F₁ F₂) : smc_OrdFieldHom F₁ F₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul
  map_lt := f.map_lt

/-- Convert `Categorical.lean`'s `smc_OrdFieldHom F₁ F₂` to `OrderedFieldHomUniv F₁ F₂`. -/
def ofSmcOrdFieldHom {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : smc_OrdFieldHom F₁ F₂) : OrderedFieldHomUniv F₁ F₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul
  map_lt := f.map_lt

theorem ofSmcOrdFieldHom_toSmcOrdFieldHom {F₁ F₂ : Type u}
    [OrderedField F₁] [OrderedField F₂] (f : OrderedFieldHomUniv F₁ F₂) :
    ofSmcOrdFieldHom (toSmcOrdFieldHom f) = f := by
  cases f; rfl

theorem toSmcOrdFieldHom_ofSmcOrdFieldHom {F₁ F₂ : Type u}
    [OrderedField F₁] [OrderedField F₂] (f : smc_OrdFieldHom F₁ F₂) :
    toSmcOrdFieldHom (ofSmcOrdFieldHom f) = f := by
  cases f; rfl

/-- Lift `NonOrderedFieldHomUniv K₁ K₂` to `Categorical.lean`'s `smc_FieldHom K₁ K₂`. -/
def toSmcFieldHom {K₁ : Type u} [NonOrderedField K₁]
    {K₂ : Type v} [NonOrderedField K₂]
    (f : NonOrderedFieldHomUniv K₁ K₂) : smc_FieldHom K₁ K₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

/-- Convert `Categorical.lean`'s `smc_FieldHom K₁ K₂` to `NonOrderedFieldHomUniv K₁ K₂`. -/
def ofSmcFieldHom {K₁ : Type u} [NonOrderedField K₁]
    {K₂ : Type v} [NonOrderedField K₂]
    (f : smc_FieldHom K₁ K₂) : NonOrderedFieldHomUniv K₁ K₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

theorem ofSmcFieldHom_toSmcFieldHom {K₁ : Type u} [NonOrderedField K₁]
    {K₂ : Type v} [NonOrderedField K₂] (f : NonOrderedFieldHomUniv K₁ K₂) :
    ofSmcFieldHom (toSmcFieldHom f) = f := by
  cases f; rfl

theorem toSmcFieldHom_ofSmcFieldHom {K₁ : Type u} [NonOrderedField K₁]
    {K₂ : Type v} [NonOrderedField K₂] (f : smc_FieldHom K₁ K₂) :
    toSmcFieldHom (ofSmcFieldHom f) = f := by
  cases f; rfl

/-- Canonical embedding from same-universe `OrderedFieldHom` into `OrderedFieldHomUniv`. -/
def OrderedFieldHom.toUniv {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) : OrderedFieldHomUniv F₁ F₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul
  map_lt := f.map_lt

/-- Canonical embedding from same-universe `NonOrderedFieldHom` into `NonOrderedFieldHomUniv`. -/
def NonOrderedFieldHom.toUniv {K₁ K₂ : Type u} [NonOrderedField K₁] [NonOrderedField K₂]
    (f : NonOrderedFieldHom K₁ K₂) : NonOrderedFieldHomUniv K₁ K₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

/-- General `SetoidOrderedFieldHom` embedding `QuadExt FieldLeanRat d` (`ℚ(√d)`) into `CauchyReal`. -/
def quadExtRatToCauchyRealSetoidOrderedFieldHom (d : FieldLeanRat)
    [NonSquarePosClass FieldLeanRat d] :
    SetoidOrderedFieldHom (QuadExt FieldLeanRat d) instSetoidOrderedFieldCauchyReal where
  toFun    := quadExtRatToReal d
  map_zero := quadExtRatToReal_zero d
  map_one  := quadExtRatToReal_one d
  map_add  := quadExtRatToReal_add d
  map_mul  := quadExtRatToReal_mul d
  map_le   := fun hab => quadExtRatToReal_le d hab
  map_lt   := fun {a b} hab =>
    uRealPos_congr_type (quadExtRatToReal_sub d b a) (quadExtRatToReal_pos d hab)

/-! ## Section 8: Constructive Power-Series Special-Angle Trigonometry & `QuadExt ↔ CauchyReal` Bridges (`0` Axioms, `0` Hardcodes) -/

theorem realCos_sub (x y : CauchyReal) :
    realCos (realSub x y) ≈ᵣ
      realAdd (realMul (realCos x) (realCos y)) (realMul (realSin x) (realSin y)) :=
  realEquiv_trans (realCos_add x (realNeg y))
    (realEquiv_trans
      (realSub_congr
        (realMul_congr (realEquiv_refl (realCos x)) (realCos_neg y))
        (realMul_congr (realEquiv_refl (realSin x)) (realSin_neg y)))
      (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
        (FieldLean.Core.uListEnv realZero [realCos x, realCos y, realSin x, realSin y])
        (.sub (.mul (.var 0) (.var 1)) (.mul (.var 2) (.neg (.var 3))))
        (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))

theorem realSin_sub (x y : CauchyReal) :
    realSin (realSub x y) ≈ᵣ
      realSub (realMul (realSin x) (realCos y)) (realMul (realCos x) (realSin y)) :=
  realEquiv_trans (realSin_add x (realNeg y))
    (realEquiv_trans
      (realAdd_congr
        (realMul_congr (realEquiv_refl (realSin x)) (realCos_neg y))
        (realMul_congr (realEquiv_refl (realCos x)) (realSin_neg y)))
      (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
        (FieldLean.Core.uListEnv realZero [realSin x, realCos y, realCos x, realSin y])
        (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.neg (.var 3))))
        (.sub (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))

theorem realCos_halfPi_sub (x : CauchyReal) :
    realCos (realSub realHalfPi x) ≈ᵣ realSin x :=
  realEquiv_trans (realCos_sub realHalfPi x)
    (realEquiv_trans
      (realAdd_congr
        (realMul_congr realCos_halfPi_zero (realEquiv_refl (realCos x)))
        (realMul_congr realSin_halfPi_one (realEquiv_refl (realSin x))))
      (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
        (FieldLean.Core.uListEnv realZero [realCos x, realSin x])
        (.add (.mul .zero (.var 0)) (.mul .one (.var 1))) (.var 1)
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))

theorem realSin_halfPi_sub (x : CauchyReal) :
    realSin (realSub realHalfPi x) ≈ᵣ realCos x :=
  realEquiv_trans (realSin_sub realHalfPi x)
    (realEquiv_trans
      (realSub_congr
        (realMul_congr realSin_halfPi_one (realEquiv_refl (realCos x)))
        (realMul_congr realCos_halfPi_zero (realEquiv_refl (realSin x))))
      (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
        (FieldLean.Core.uListEnv realZero [realCos x, realSin x])
        (.sub (.mul .one (.var 0)) (.mul .zero (.var 1))) (.var 0)
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))

theorem realCos_pi_sub (x : CauchyReal) :
    realCos (realSub realPi x) ≈ᵣ realNeg (realCos x) :=
  realEquiv_trans (realCos_sub realPi x)
    (realEquiv_trans
      (realAdd_congr
        (realMul_congr realCos_pi_neg_one (realEquiv_refl (realCos x)))
        (realMul_congr realSin_pi_zero (realEquiv_refl (realSin x))))
      (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
        (FieldLean.Core.uListEnv realZero [realCos x, realSin x])
        (.add (.mul (.neg .one) (.var 0)) (.mul .zero (.var 1))) (.neg (.var 0))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))

theorem realSin_pi_sub (x : CauchyReal) :
    realSin (realSub realPi x) ≈ᵣ realSin x :=
  realEquiv_trans (realSin_sub realPi x)
    (realEquiv_trans
      (realSub_congr
        (realMul_congr realSin_pi_zero (realEquiv_refl (realCos x)))
        (realMul_congr realCos_pi_neg_one (realEquiv_refl (realSin x))))
      (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
        (FieldLean.Core.uListEnv realZero [realCos x, realSin x])
        (.sub (.mul .zero (.var 0)) (.mul (.neg .one) (.var 1))) (.var 1)
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))

theorem realCos_double (x : CauchyReal) :
    realCos (realAdd x x) ≈ᵣ
      realSub (realMul (realOfRat (ratNatCast 2)) (realMul (realCos x) (realCos x))) realOne := by
  let R := uCauchyRealCommRing
  let c := realCos x
  let s := realSin x
  have h2 : realOfRat (ratNatCast 2) ≈ᵣ realAdd realOne realOne := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 2 : FieldLeanRat) = 1 + 1 := by decide
    show ratAbs (ratNatCast 2 - (1 + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hs2 : realMul s s ≈ᵣ realSub realOne (realMul c c) :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [s, c])
        (.mul (.var 0) (.var 0))
        (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 1) (.var 1)))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realSub_congr (real_pythagoras x) (realEquiv_refl (realMul c c)))
  exact realEquiv_trans (realCos_add x x)
    (realEquiv_trans (realSub_congr (realEquiv_refl (realMul c c)) hs2)
      (realEquiv_trans
        (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [c])
          (.sub (.mul (.var 0) (.var 0)) (.sub .one (.mul (.var 0) (.var 0))))
          (.sub (.mul (.add .one .one) (.mul (.var 0) (.var 0))) .one)
          (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
        (realSub_congr
          (realMul_congr (realEquiv_symm h2) (realEquiv_refl (realMul c c)))
          (realEquiv_refl realOne))))

theorem realSin_double (x : CauchyReal) :
    realSin (realAdd x x) ≈ᵣ
      realMul (realOfRat (ratNatCast 2)) (realMul (realSin x) (realCos x)) := by
  have h2 : realOfRat (ratNatCast 2) ≈ᵣ realAdd realOne realOne := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 2 : FieldLeanRat) = 1 + 1 := by decide
    show ratAbs (ratNatCast 2 - (1 + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  exact realEquiv_trans (realSin_add x x)
    (realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
        (FieldLean.Core.uListEnv realZero [realSin x, realCos x])
        (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))
        (.mul (.add .one .one) (.mul (.var 0) (.var 1)))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realMul_congr (realEquiv_symm h2) (realEquiv_refl _)))

theorem realSin_triple (x : CauchyReal) :
    realSin (realAdd x (realAdd x x)) ≈ᵣ
      realSub (realMul (realOfRat (ratNatCast 3)) (realSin x))
              (realMul (realOfRat (ratNatCast 4)) (realMul (realSin x) (realMul (realSin x) (realSin x)))) := by
  let R := uCauchyRealCommRing
  let c := realCos x
  let s := realSin x
  have h2 : realOfRat (ratNatCast 2) ≈ᵣ realAdd realOne realOne := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 2 : FieldLeanRat) = 1 + 1 := by decide
    show ratAbs (ratNatCast 2 - (1 + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h3 : realOfRat (ratNatCast 3) ≈ᵣ realAdd (realAdd realOne realOne) realOne := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 3 : FieldLeanRat) = (1 + 1) + 1 := by decide
    show ratAbs (ratNatCast 3 - ((1 + 1) + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h4 : realOfRat (ratNatCast 4) ≈ᵣ realAdd (realAdd realOne realOne) (realAdd realOne realOne) :=
    fun k => ⟨0, fun _ _ => by
      have hv : (ratNatCast 4 : FieldLeanRat) = (1 + 1) + (1 + 1) := by decide
      show ratAbs (ratNatCast 4 - ((1 + 1) + (1 + 1))) ≤ invSucc k
      rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hc2 : realMul c c ≈ᵣ realSub realOne (realMul s s) :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [s, c])
        (.mul (.var 1) (.var 1))
        (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 0) (.var 0)))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realSub_congr (real_pythagoras x) (realEquiv_refl (realMul s s)))
  have hstep1 : realSin (realAdd x (realAdd x x)) ≈ᵣ
      realAdd (realMul s (realSub (realMul (realAdd realOne realOne) (realMul c c)) realOne))
              (realMul c (realMul (realAdd realOne realOne) (realMul s c))) :=
    realEquiv_trans (realSin_add x (realAdd x x))
      (realAdd_congr
        (realMul_congr (realEquiv_refl s)
          (realEquiv_trans (realCos_double x)
            (realSub_congr (realMul_congr h2 (realEquiv_refl _)) (realEquiv_refl realOne))))
        (realMul_congr (realEquiv_refl c)
          (realEquiv_trans (realSin_double x) (realMul_congr h2 (realEquiv_refl _)))))
  have hstep2 :
      realAdd (realMul s (realSub (realMul (realAdd realOne realOne) (realMul c c)) realOne))
              (realMul c (realMul (realAdd realOne realOne) (realMul s c))) ≈ᵣ
      realAdd (realMul s (realSub (realMul (realAdd realOne realOne) (realSub realOne (realMul s s))) realOne))
              (realMul (realAdd realOne realOne) (realMul s (realSub realOne (realMul s s)))) :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [s, c])
        (.add (.mul (.var 0) (.sub (.mul (.add .one .one) (.mul (.var 1) (.var 1))) .one))
              (.mul (.var 1) (.mul (.add .one .one) (.mul (.var 0) (.var 1)))))
        (.add (.mul (.var 0) (.sub (.mul (.add .one .one) (.mul (.var 1) (.var 1))) .one))
              (.mul (.add .one .one) (.mul (.var 0) (.mul (.var 1) (.var 1)))))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realAdd_congr
        (realMul_congr (realEquiv_refl s)
          (realSub_congr (realMul_congr (realEquiv_refl _) hc2) (realEquiv_refl realOne)))
        (realMul_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl s) hc2)))
  exact realEquiv_trans hstep1
    (realEquiv_trans hstep2
      (realEquiv_trans
        (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [s])
          (.add (.mul (.var 0) (.sub (.mul (.add .one .one) (.sub .one (.mul (.var 0) (.var 0)))) .one))
                (.mul (.add .one .one) (.mul (.var 0) (.sub .one (.mul (.var 0) (.var 0))))))
          (.sub (.mul (.add (.add .one .one) .one) (.var 0))
                (.mul (.add (.add .one .one) (.add .one .one))
                      (.mul (.var 0) (.mul (.var 0) (.var 0)))))
          (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
        (realSub_congr
          (realMul_congr (realEquiv_symm h3) (realEquiv_refl s))
          (realMul_congr (realEquiv_symm h4) (realEquiv_refl _)))))

theorem realCos_triple (x : CauchyReal) :
    realCos (realAdd x (realAdd x x)) ≈ᵣ
      realSub (realMul (realOfRat (ratNatCast 4)) (realMul (realCos x) (realMul (realCos x) (realCos x))))
              (realMul (realOfRat (ratNatCast 3)) (realCos x)) := by
  let R := uCauchyRealCommRing
  let c := realCos x
  let s := realSin x
  have h2 : realOfRat (ratNatCast 2) ≈ᵣ realAdd realOne realOne := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 2 : FieldLeanRat) = 1 + 1 := by decide
    show ratAbs (ratNatCast 2 - (1 + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h3 : realOfRat (ratNatCast 3) ≈ᵣ realAdd (realAdd realOne realOne) realOne := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 3 : FieldLeanRat) = (1 + 1) + 1 := by decide
    show ratAbs (ratNatCast 3 - ((1 + 1) + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h4 : realOfRat (ratNatCast 4) ≈ᵣ realAdd (realAdd realOne realOne) (realAdd realOne realOne) :=
    fun k => ⟨0, fun _ _ => by
      have hv : (ratNatCast 4 : FieldLeanRat) = (1 + 1) + (1 + 1) := by decide
      show ratAbs (ratNatCast 4 - ((1 + 1) + (1 + 1))) ≤ invSucc k
      rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hs2 : realMul s s ≈ᵣ realSub realOne (realMul c c) :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [s, c])
        (.mul (.var 0) (.var 0))
        (.sub (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 1) (.var 1)))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realSub_congr (real_pythagoras x) (realEquiv_refl (realMul c c)))
  have hstep1 : realCos (realAdd x (realAdd x x)) ≈ᵣ
      realSub (realMul c (realSub (realMul (realAdd realOne realOne) (realMul c c)) realOne))
              (realMul s (realMul (realAdd realOne realOne) (realMul s c))) :=
    realEquiv_trans (realCos_add x (realAdd x x))
      (realSub_congr
        (realMul_congr (realEquiv_refl c)
          (realEquiv_trans (realCos_double x)
            (realSub_congr (realMul_congr h2 (realEquiv_refl _)) (realEquiv_refl realOne))))
        (realMul_congr (realEquiv_refl s)
          (realEquiv_trans (realSin_double x) (realMul_congr h2 (realEquiv_refl _)))))
  have hstep2 :
      realSub (realMul c (realSub (realMul (realAdd realOne realOne) (realMul c c)) realOne))
              (realMul s (realMul (realAdd realOne realOne) (realMul s c))) ≈ᵣ
      realSub (realMul c (realSub (realMul (realAdd realOne realOne) (realMul c c)) realOne))
              (realMul (realAdd realOne realOne) (realMul c (realSub realOne (realMul c c)))) :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [s, c])
        (.sub (.mul (.var 1) (.sub (.mul (.add .one .one) (.mul (.var 1) (.var 1))) .one))
              (.mul (.var 0) (.mul (.add .one .one) (.mul (.var 0) (.var 1)))))
        (.sub (.mul (.var 1) (.sub (.mul (.add .one .one) (.mul (.var 1) (.var 1))) .one))
              (.mul (.add .one .one) (.mul (.var 1) (.mul (.var 0) (.var 0)))))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realSub_congr (realEquiv_refl _)
        (realMul_congr (realEquiv_refl _) (realMul_congr (realEquiv_refl c) hs2)))
  exact realEquiv_trans hstep1
    (realEquiv_trans hstep2
      (realEquiv_trans
        (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [c])
          (.sub (.mul (.var 0) (.sub (.mul (.add .one .one) (.mul (.var 0) (.var 0))) .one))
                (.mul (.add .one .one) (.mul (.var 0) (.sub .one (.mul (.var 0) (.var 0))))))
          (.sub (.mul (.add (.add .one .one) (.add .one .one))
                      (.mul (.var 0) (.mul (.var 0) (.var 0))))
                (.mul (.add (.add .one .one) .one) (.var 0)))
          (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
        (realSub_congr
          (realMul_congr (realEquiv_symm h4) (realEquiv_refl _))
          (realMul_congr (realEquiv_symm h3) (realEquiv_refl c)))))

/-- Special continuum angles defined purely from bisection `realHalfPi` and `realPi`. -/
def realPiDiv4 : CauchyReal := realMul (realOfRat (inv (ratNatCast 2))) realHalfPi
def realPiDiv6 : CauchyReal := realMul (realOfRat (inv (ratNatCast 3))) realHalfPi
def realPiDiv3 : CauchyReal := realMul (realOfRat (inv (ratNatCast 3))) realPi
def realPiDiv5 : CauchyReal := realMul (realOfRat (inv (ratNatCast 5))) realPi
def realTwoPiDiv5 : CauchyReal :=
  realMul (realOfRat (ratNatCast 2 * inv (ratNatCast 5))) realPi

/-- Constructive power-series proof that **`cos(π/4) ≈ᵣ (1/2) · √2`** and **`sin(π/4) ≈ᵣ (1/2) · √2`**. -/
theorem realCos_sin_pi_div_four :
    let h2nn : realZero ≤ᵣ realOfRat (2 : FieldLeanRat) :=
      (realOfRat_le_iff 0 2).mpr (le_of_lt two_pos)
    let target := realMul (realOfRat (inv (ratNatCast 2))) (realSqrt (realOfRat 2) h2nn)
    realCos realPiDiv4 ≈ᵣ target ∧ realSin realPiDiv4 ≈ᵣ target := by
  let R := uCauchyRealCommRing
  let h2nn : realZero ≤ᵣ realOfRat (2 : FieldLeanRat) :=
    (realOfRat_le_iff 0 2).mpr (le_of_lt two_pos)
  let s2 := realSqrt (realOfRat 2) h2nn
  let half := realOfRat (inv (ratNatCast 2))
  let two := realOfRat (2 : FieldLeanRat)
  let c := realCos realPiDiv4
  let s := realSin realPiDiv4
  have htwo_half : realMul two half ≈ᵣ realOne := fun k => ⟨0, fun _ _ => by
    have hv : (2 : FieldLeanRat) * inv (ratNatCast 2) = 1 := by decide
    show ratAbs ((2 : FieldLeanRat) * inv (ratNatCast 2) - 1) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hsub_hp : realSub realHalfPi realPiDiv4 ≈ᵣ realPiDiv4 := fun k => ⟨0, fun n _ => by
    change ratAbs ((realHalfPi.seq n + -(inv (ratNatCast 2) * realHalfPi.seq n)) -
                   inv (ratNatCast 2) * realHalfPi.seq n) ≤ invSucc k
    have h1 : (1 : FieldLeanRat) + -(inv (ratNatCast 2)) = inv (ratNatCast 2) := by decide
    have hid : realHalfPi.seq n + -(inv (ratNatCast 2) * realHalfPi.seq n) =
        inv (ratNatCast 2) * realHalfPi.seq n := by
      calc realHalfPi.seq n + -(inv (ratNatCast 2) * realHalfPi.seq n)
        _ = (1 + -(inv (ratNatCast 2))) * realHalfPi.seq n := by
            rw [add_mul, one_mul, neg_mul]
        _ = inv (ratNatCast 2) * realHalfPi.seq n := by rw [h1]
    rw [hid, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hs_eq_c : s ≈ᵣ c :=
    realEquiv_trans (realSin_congr (realEquiv_symm hsub_hp)) (realSin_halfPi_sub realPiDiv4)
  have hunit : ∀ n : Nat, ratAbs (realPiDiv4.seq n) ≤ 1 := fun n => by
    have ⟨hlo, hhi⟩ := halfPiSeq_in_interval n
    have hlo0 : (0 : FieldLeanRat) ≤ halfPiLo0 := by
      have hv1 : (0 : FieldLeanRat) = FieldLeanRat.mkRat 0 1 (Nat.succ_pos 0) := by decide
      have hv2 : halfPiLo0 = FieldLeanRat.mkRat 3 2 (Nat.succ_pos 1) := by decide
      rw [hv1, hv2]; exact Or.inl (Int.NonNeg.mk 2)
    have hhalf_nn : (0 : FieldLeanRat) ≤ inv (ratNatCast 2) :=
      le_of_lt (inv_pos (ratNatCast_pos 1))
    have hnn : (0 : FieldLeanRat) ≤ inv (ratNatCast 2) * realHalfPi.seq n :=
      mul_nonneg hhalf_nn (_root_.AxiomaticCircuits.hyst_le_trans hlo0 hlo)
    change ratAbs (inv (ratNatCast 2) * realHalfPi.seq n) ≤ 1
    rw [ratAbs_of_nonneg hnn]
    have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hhi hhalf_nn
    have hub : inv (ratNatCast 2) * halfPiHi0 ≤ 1 := by
      have hv1 : inv (ratNatCast 2) * halfPiHi0 = FieldLeanRat.mkRat 4 5 (Nat.succ_pos 4) := by decide
      have hv2 : (1 : FieldLeanRat) = FieldLeanRat.mkRat 1 1 (Nat.succ_pos 0) := by decide
      rw [hv1, hv2]; exact Or.inl (Int.NonNeg.mk 0)
    exact _root_.AxiomaticCircuits.hyst_le_trans hm hub
  have hc_pos : RealPos c := realCos_pos_of_unit_abs_seq realPiDiv4 hunit
  have h2_eq : two ≈ᵣ realAdd realOne realOne := fun k => ⟨0, fun _ _ => by
    have hv : (2 : FieldLeanRat) = 1 + 1 := rfl
    show ratAbs ((2 : FieldLeanRat) - (1 + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h2c2 : realMul two (realMul c c) ≈ᵣ realOne :=
    realEquiv_trans
      (realMul_congr h2_eq (realEquiv_refl _))
      (realEquiv_trans
        (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [c])
          (.mul (.add .one .one) (.mul (.var 0) (.var 0)))
          (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
          (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
        (realEquiv_trans
          (realAdd_congr (realMul_congr (realEquiv_symm hs_eq_c) (realEquiv_symm hs_eq_c))
                         (realEquiv_refl _))
          (real_pythagoras realPiDiv4)))
  have h4c2_eq_s2 : realMul (realMul two c) (realMul two c) ≈ᵣ realMul s2 s2 :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [two, c])
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (.mul (.var 0) (.mul (.var 0) (.mul (.var 1) (.var 1))))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realEquiv_trans (realMul_congr (realEquiv_refl two) h2c2)
        (realEquiv_trans (realMul_one two) (realEquiv_symm (realSqrt_mul_self two h2nn))))
  have hprod0 : realMul (realAdd (realMul two c) s2) (realSub (realMul two c) s2) ≈ᵣ realZero :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [realMul two c, s2])
        (.mul (.add (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
        (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realEquiv_trans (realSub_congr h4c2_eq_s2 (realEquiv_refl _))
        (realAdd_neg_cancel (realMul s2 s2)))
  have hpos_sum : RealPos (realAdd (realMul two c) s2) :=
    uRealPos_add_nonneg (realMul_pos (realPos_of_rat_pos two_pos) hc_pos)
      (realSqrt_nonneg two h2nn)
  have hdiff0 : realSub (realMul two c) s2 ≈ᵣ realZero := realMul_pos_cancel_left hpos_sum hprod0
  have hc_val : c ≈ᵣ realMul half s2 :=
    realEquiv_trans
      (realEquiv_symm (realOne_mul c))
      (realEquiv_trans
        (realMul_congr (realEquiv_symm htwo_half) (realEquiv_refl c))
        (realEquiv_trans
          (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [two, half, c, s2])
            (.mul (.mul (.var 0) (.var 1)) (.var 2))
            (.add (.mul (.var 1) (.sub (.mul (.var 0) (.var 2)) (.var 3)))
                  (.mul (.var 1) (.var 3)))
            (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
          (realEquiv_trans
            (realAdd_congr (realMul_congr (realEquiv_refl half) hdiff0) (realEquiv_refl _))
            (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [half, s2])
              (.add (.mul (.var 0) .zero) (.mul (.var 0) (.var 1)))
              (.mul (.var 0) (.var 1))
              (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))))
  exact ⟨hc_val, realEquiv_trans hs_eq_c hc_val⟩

theorem realCos_pi_div_four :
    realCos realPiDiv4 ≈ᵣ
      realMul (realOfRat (inv (ratNatCast 2)))
        (realSqrt (realOfRat 2) ((realOfRat_le_iff 0 2).mpr (le_of_lt two_pos))) :=
  realCos_sin_pi_div_four.1

theorem realSin_pi_div_four :
    realSin realPiDiv4 ≈ᵣ
      realMul (realOfRat (inv (ratNatCast 2)))
        (realSqrt (realOfRat 2) ((realOfRat_le_iff 0 2).mpr (le_of_lt two_pos))) :=
  realCos_sin_pi_div_four.2

/-- Constructive power-series proof that **`sin(π/6) ≈ᵣ 1/2`** and **`cos(π/6) ≈ᵣ (1/2) · √3`**. -/
theorem realSin_cos_pi_div_six :
    let h3nn : realZero ≤ᵣ realOfRat (3 : FieldLeanRat) :=
      (realOfRat_le_iff 0 3).mpr (le_of_lt three_pos)
    realSin realPiDiv6 ≈ᵣ realOfRat (inv (ratNatCast 2)) ∧
    realCos realPiDiv6 ≈ᵣ realMul (realOfRat (inv (ratNatCast 2))) (realSqrt (realOfRat 3) h3nn) := by
  let R := uCauchyRealCommRing
  let h3nn : realZero ≤ᵣ realOfRat (3 : FieldLeanRat) :=
    (realOfRat_le_iff 0 3).mpr (le_of_lt three_pos)
  let s3 := realSqrt (realOfRat 3) h3nn
  let half := realOfRat (inv (ratNatCast 2))
  let two := realOfRat (2 : FieldLeanRat)
  let three := realOfRat (ratNatCast 3)
  let four := realOfRat (ratNatCast 4)
  let c := realCos realPiDiv6
  let s := realSin realPiDiv6
  have htwo_half : realMul two half ≈ᵣ realOne := fun k => ⟨0, fun _ _ => by
    have hv : (2 : FieldLeanRat) * inv (ratNatCast 2) = 1 := by decide
    show ratAbs ((2 : FieldLeanRat) * inv (ratNatCast 2) - 1) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h2_eq : two ≈ᵣ realAdd realOne realOne := fun k => ⟨0, fun _ _ => by
    have hv : (2 : FieldLeanRat) = 1 + 1 := rfl
    show ratAbs ((2 : FieldLeanRat) - (1 + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h3_eq : three ≈ᵣ realAdd (realAdd realOne realOne) realOne := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 3 : FieldLeanRat) = (1 + 1) + 1 := by decide
    show ratAbs (ratNatCast 3 - ((1 + 1) + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h4_eq : four ≈ᵣ realAdd (realAdd realOne realOne) (realAdd realOne realOne) := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 4 : FieldLeanRat) = (1 + 1) + (1 + 1) := by decide
    show ratAbs (ratNatCast 4 - ((1 + 1) + (1 + 1))) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h3_rat_eq : realOfRat (3 : FieldLeanRat) ≈ᵣ realAdd (realAdd realOne realOne) realOne :=
    fun k => ⟨0, fun _ _ => by
      have hv : (3 : FieldLeanRat) = (1 + 1) + 1 := by decide
      show ratAbs ((3 : FieldLeanRat) - ((1 + 1) + 1)) ≤ invSucc k
      rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have htriple_angle : realAdd realPiDiv6 (realAdd realPiDiv6 realPiDiv6) ≈ᵣ realHalfPi :=
    fun k => ⟨0, fun n _ => by
      change ratAbs ((inv (ratNatCast 3) * realHalfPi.seq n +
        (inv (ratNatCast 3) * realHalfPi.seq n + inv (ratNatCast 3) * realHalfPi.seq n)) -
        realHalfPi.seq n) ≤ invSucc k
      have h1 : inv (ratNatCast 3) + (inv (ratNatCast 3) + inv (ratNatCast 3)) = (1 : FieldLeanRat) := by decide
      rw [← add_mul, ← add_mul, h1, one_mul, sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩
  have hcubic : realSub (realMul three s) (realMul four (realMul s (realMul s s))) ≈ᵣ realOne :=
    realEquiv_trans (realEquiv_symm (realSin_triple realPiDiv6))
      (realEquiv_trans (realSin_congr htriple_angle) realSin_halfPi_one)
  have hfac0 : realMul (realAdd s realOne)
      (realMul (realSub (realMul two s) realOne) (realSub (realMul two s) realOne)) ≈ᵣ realZero :=
    realEquiv_trans
      (realMul_congr (realEquiv_refl _)
        (realMul_congr (realSub_congr (realMul_congr h2_eq (realEquiv_refl s)) (realEquiv_refl realOne))
                       (realSub_congr (realMul_congr h2_eq (realEquiv_refl s)) (realEquiv_refl realOne))))
      (realEquiv_trans
        (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [s])
          (.mul (.add (.var 0) .one)
                (.mul (.sub (.mul (.add .one .one) (.var 0)) .one)
                      (.sub (.mul (.add .one .one) (.var 0)) .one)))
          (.sub .one (.sub (.mul (.add (.add .one .one) .one) (.var 0))
                           (.mul (.add (.add .one .one) (.add .one .one))
                                 (.mul (.var 0) (.mul (.var 0) (.var 0))))))
          (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
        (realEquiv_trans
          (realSub_congr (realEquiv_refl realOne)
            (realEquiv_trans
              (realSub_congr (realMul_congr (realEquiv_symm h3_eq) (realEquiv_refl s))
                             (realMul_congr (realEquiv_symm h4_eq) (realEquiv_refl _)))
              hcubic))
          (realAdd_neg_cancel realOne)))
  have hnn_seq : ∀ n : Nat, (0 : FieldLeanRat) ≤ realPiDiv6.seq n := fun n => by
    have ⟨hlo, _⟩ := halfPiSeq_in_interval n
    have hlo0 : (0 : FieldLeanRat) ≤ halfPiLo0 := by
      have hv1 : (0 : FieldLeanRat) = FieldLeanRat.mkRat 0 1 (Nat.succ_pos 0) := by decide
      have hv2 : halfPiLo0 = FieldLeanRat.mkRat 3 2 (Nat.succ_pos 1) := by decide
      rw [hv1, hv2]; exact Or.inl (Int.NonNeg.mk 2)
    exact mul_nonneg (le_of_lt (inv_pos (ratNatCast_pos 2)))
      (_root_.AxiomaticCircuits.hyst_le_trans hlo0 hlo)
  have hle1_seq : ∀ n : Nat, realPiDiv6.seq n ≤ 1 := fun n => by
    have ⟨_, hhi⟩ := halfPiSeq_in_interval n
    have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hhi
      (le_of_lt (inv_pos (ratNatCast_pos 2)))
    have hub : inv (ratNatCast 3) * halfPiHi0 ≤ 1 := by
      have hv1 : inv (ratNatCast 3) * halfPiHi0 = FieldLeanRat.mkRat 8 15 (Nat.succ_pos 14) := by decide
      have hv2 : (1 : FieldLeanRat) = FieldLeanRat.mkRat 1 1 (Nat.succ_pos 0) := by decide
      rw [hv1, hv2]; exact Or.inl (Int.NonNeg.mk 6)
    exact _root_.AxiomaticCircuits.hyst_le_trans hm hub
  have hunit : ∀ n : Nat, ratAbs (realPiDiv6.seq n) ≤ 1 := fun n => by
    rw [ratAbs_of_nonneg (hnn_seq n)]; exact hle1_seq n
  have hs1_pos : RealPos (realAdd s realOne) :=
    realSin_add_one_pos_of_unit_nonneg_seq realPiDiv6 hnn_seq hle1_seq
  have h2s_sub1 : realSub (realMul two s) realOne ≈ᵣ realZero :=
    realSq_eq_zero_imp (realMul_pos_cancel_left hs1_pos hfac0)
  have hs_val : s ≈ᵣ half :=
    realEquiv_trans (realEquiv_symm (realOne_mul s))
      (realEquiv_trans (realMul_congr (realEquiv_symm htwo_half) (realEquiv_refl s))
        (realEquiv_trans
          (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [two, half, s])
            (.mul (.mul (.var 0) (.var 1)) (.var 2))
            (.add (.mul (.var 1) (.sub (.mul (.var 0) (.var 2)) .one)) (.var 1))
            (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
          (realEquiv_trans
            (realAdd_congr (realMul_congr (realEquiv_refl half) h2s_sub1) (realEquiv_refl half))
            (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [half])
              (.add (.mul (.var 0) .zero) (.var 0)) (.var 0)
              (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))))
  -- From `s² + c² ≈ᵣ 1` and `2s ≈ᵣ 1`: `(2c)² ≈ᵣ 4 - (2s)² ≈ᵣ 3 ≈ᵣ s3²`!
  have h2s_one : realMul two s ≈ᵣ realOne :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [realMul two s])
        (.var 0) (.add (.sub (.var 0) .one) .one)
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realEquiv_trans (realAdd_congr h2s_sub1 (realEquiv_refl realOne)) (realZero_add realOne))
  have h4c2_eq_3 : realMul (realMul two c) (realMul two c) ≈ᵣ realMul s3 s3 :=
    realEquiv_trans
      (realMul_congr (realMul_congr h2_eq (realEquiv_refl c)) (realMul_congr h2_eq (realEquiv_refl c)))
      (realEquiv_trans
        (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [s, c])
          (.mul (.mul (.add .one .one) (.var 1)) (.mul (.add .one .one) (.var 1)))
          (.sub (.mul (.add (.add .one .one) (.add .one .one))
                      (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
                (.mul (.mul (.add .one .one) (.var 0)) (.mul (.add .one .one) (.var 0))))
          (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
        (realEquiv_trans
          (realSub_congr
            (realMul_congr (realEquiv_refl _) (real_pythagoras realPiDiv6))
            (realMul_congr
              (realEquiv_trans (realMul_congr (realEquiv_symm h2_eq) (realEquiv_refl s)) h2s_one)
              (realEquiv_trans (realMul_congr (realEquiv_symm h2_eq) (realEquiv_refl s)) h2s_one)))
          (realEquiv_trans
            (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [])
              (.sub (.mul (.add (.add .one .one) (.add .one .one)) .one) (.mul .one .one))
              (.add (.add .one .one) .one)
              (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
            (realEquiv_trans (realEquiv_symm h3_rat_eq)
              (realEquiv_symm (realSqrt_mul_self (realOfRat 3) h3nn))))))
  have hc_pos : RealPos c := realCos_pos_of_unit_abs_seq realPiDiv6 hunit
  have hprod0 : realMul (realAdd (realMul two c) s3) (realSub (realMul two c) s3) ≈ᵣ realZero :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [realMul two c, s3])
        (.mul (.add (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
        (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realEquiv_trans (realSub_congr h4c2_eq_3 (realEquiv_refl _))
        (realAdd_neg_cancel (realMul s3 s3)))
  have hdiff0 : realSub (realMul two c) s3 ≈ᵣ realZero :=
    realMul_pos_cancel_left
      (uRealPos_add_nonneg (realMul_pos (realPos_of_rat_pos two_pos) hc_pos)
        (realSqrt_nonneg (realOfRat 3) h3nn))
      hprod0
  have hc_val : c ≈ᵣ realMul half s3 :=
    realEquiv_trans (realEquiv_symm (realOne_mul c))
      (realEquiv_trans (realMul_congr (realEquiv_symm htwo_half) (realEquiv_refl c))
        (realEquiv_trans
          (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [two, half, c, s3])
            (.mul (.mul (.var 0) (.var 1)) (.var 2))
            (.add (.mul (.var 1) (.sub (.mul (.var 0) (.var 2)) (.var 3)))
                  (.mul (.var 1) (.var 3)))
            (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
          (realEquiv_trans
            (realAdd_congr (realMul_congr (realEquiv_refl half) hdiff0) (realEquiv_refl _))
            (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [half, s3])
              (.add (.mul (.var 0) .zero) (.mul (.var 0) (.var 1)))
              (.mul (.var 0) (.var 1))
              (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))))
  exact ⟨hs_val, hc_val⟩

theorem realSin_pi_div_six :
    realSin realPiDiv6 ≈ᵣ realOfRat (inv (ratNatCast 2)) :=
  realSin_cos_pi_div_six.1

theorem realCos_pi_div_six :
    realCos realPiDiv6 ≈ᵣ
      realMul (realOfRat (inv (ratNatCast 2)))
        (realSqrt (realOfRat 3) ((realOfRat_le_iff 0 3).mpr (le_of_lt three_pos))) :=
  realSin_cos_pi_div_six.2

theorem realPiDiv3_eq_halfPi_sub_piDiv6 :
    realPiDiv3 ≈ᵣ realSub realHalfPi realPiDiv6 := fun k =>
  ⟨0, fun n _ => by
    change ratAbs (inv (ratNatCast 3) * (2 * realHalfPi.seq n) -
      (realHalfPi.seq n + -(inv (ratNatCast 3) * realHalfPi.seq n))) ≤ invSucc k
    have hc : inv (ratNatCast 3) * 2 = (1 : FieldLeanRat) + -(inv (ratNatCast 3)) := by decide
    have hid : inv (ratNatCast 3) * (2 * realHalfPi.seq n) =
        realHalfPi.seq n + -(inv (ratNatCast 3) * realHalfPi.seq n) := by
      rw [← mul_assoc, hc, add_mul, one_mul, neg_mul]
    rw [hid, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

theorem realCos_pi_div_three :
    realCos realPiDiv3 ≈ᵣ realOfRat (inv (ratNatCast 2)) :=
  realEquiv_trans (realCos_congr realPiDiv3_eq_halfPi_sub_piDiv6)
    (realEquiv_trans (realCos_halfPi_sub realPiDiv6) realSin_pi_div_six)

theorem realSin_pi_div_three :
    realSin realPiDiv3 ≈ᵣ
      realMul (realOfRat (inv (ratNatCast 2)))
        (realSqrt (realOfRat 3) ((realOfRat_le_iff 0 3).mpr (le_of_lt three_pos))) :=
  realEquiv_trans (realSin_congr realPiDiv3_eq_halfPi_sub_piDiv6)
    (realEquiv_trans (realSin_halfPi_sub realPiDiv6) realCos_pi_div_six)

/-- Constructive power-series proof of **`cos(π/5) ≈ᵣ (1/4) · (1 + √5)`** (`36°`) and
    **`cos(2π/5) ≈ᵣ (1/4) · (√5 - 1)`** (`72°`). -/
theorem realCos_pi_div_five_and_two_pi_div_five :
    let h5pos : (0 : FieldLeanRat) < 5 :=
      add_pos (add_pos two_pos two_pos) OrderedField.zero_lt_one
    let h5nn : realZero ≤ᵣ realOfRat (5 : FieldLeanRat) :=
      (realOfRat_le_iff 0 5).mpr (le_of_lt h5pos)
    let s5 := realSqrt (realOfRat 5) h5nn
    let qtr := realOfRat (inv (ratNatCast 4))
    realCos realPiDiv5 ≈ᵣ realMul qtr (realAdd realOne s5) ∧
    realCos realTwoPiDiv5 ≈ᵣ realMul qtr (realSub s5 realOne) := by
  let R := uCauchyRealCommRing
  have h5pos : (0 : FieldLeanRat) < 5 :=
    add_pos (add_pos two_pos two_pos) OrderedField.zero_lt_one
  let h5nn : realZero ≤ᵣ realOfRat (5 : FieldLeanRat) :=
    (realOfRat_le_iff 0 5).mpr (le_of_lt h5pos)
  let s5 := realSqrt (realOfRat 5) h5nn
  let qtr := realOfRat (inv (ratNatCast 4))
  let two := realOfRat (ratNatCast 2)
  let three := realOfRat (ratNatCast 3)
  let four := realOfRat (ratNatCast 4)
  let c := realCos realPiDiv5
  have hfour_qtr : realMul four qtr ≈ᵣ realOne := fun k => ⟨0, fun _ _ => by
    have hv : ratNatCast 4 * inv (ratNatCast 4) = (1 : FieldLeanRat) := by decide
    show ratAbs (ratNatCast 4 * inv (ratNatCast 4) - 1) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h2_eq : two ≈ᵣ realAdd realOne realOne := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 2 : FieldLeanRat) = 1 + 1 := by decide
    show ratAbs (ratNatCast 2 - (1 + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h3_eq : three ≈ᵣ realAdd (realAdd realOne realOne) realOne := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 3 : FieldLeanRat) = (1 + 1) + 1 := by decide
    show ratAbs (ratNatCast 3 - ((1 + 1) + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h4_eq : four ≈ᵣ realAdd (realAdd realOne realOne) (realAdd realOne realOne) := fun k => ⟨0, fun _ _ => by
    have hv : (ratNatCast 4 : FieldLeanRat) = (1 + 1) + (1 + 1) := by decide
    show ratAbs (ratNatCast 4 - ((1 + 1) + (1 + 1))) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h5_eq : realOfRat (5 : FieldLeanRat) ≈ᵣ
      realAdd (realAdd (realAdd realOne realOne) (realAdd realOne realOne)) realOne := fun k => ⟨0, fun _ _ => by
    have hv : (5 : FieldLeanRat) = ((1 + 1) + (1 + 1)) + 1 := by decide
    show ratAbs ((5 : FieldLeanRat) - (((1 + 1) + (1 + 1)) + 1)) ≤ invSucc k
    rw [hv, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have h3_eq_pi_sub_2 :
      realAdd realPiDiv5 (realAdd realPiDiv5 realPiDiv5) ≈ᵣ
      realSub realPi (realAdd realPiDiv5 realPiDiv5) := fun k => ⟨0, fun n _ => by
    let p := realPi.seq n
    let f := inv (ratNatCast 5)
    change ratAbs ((f * p + (f * p + f * p)) - (p + -(f * p + f * p))) ≤ invSucc k
    have hc : f + (f + f) = (1 : FieldLeanRat) + -(f + f) := by decide
    have hid : f * p + (f * p + f * p) = p + -(f * p + f * p) := by
      rw [← add_mul, ← add_mul, hc, add_mul, one_mul, neg_mul]
    rw [hid, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hcos3_eq_neg_cos2 :
      realSub (realMul four (realMul c (realMul c c))) (realMul three c) ≈ᵣ
      realNeg (realSub (realMul two (realMul c c)) realOne) :=
    realEquiv_trans (realEquiv_symm (realCos_triple realPiDiv5))
      (realEquiv_trans (realCos_congr h3_eq_pi_sub_2)
        (realEquiv_trans (realCos_pi_sub (realAdd realPiDiv5 realPiDiv5))
          (realNeg_congr (realCos_double realPiDiv5))))
  have h45_seq : ∀ n : Nat, ratAbs (realPiDiv5.seq n) ≤ natFrac 4 5 := fun n => by
    have ⟨hlo, hhi⟩ := halfPiSeq_in_interval n
    have hlo0 : (0 : FieldLeanRat) ≤ halfPiLo0 := by
      have hv1 : (0 : FieldLeanRat) = FieldLeanRat.mkRat 0 1 (Nat.succ_pos 0) := by decide
      have hv2 : halfPiLo0 = FieldLeanRat.mkRat 3 2 (Nat.succ_pos 1) := by decide
      rw [hv1, hv2]; exact Or.inl (Int.NonNeg.mk 2)
    have hf_nn : (0 : FieldLeanRat) ≤ inv (ratNatCast 5) :=
      le_of_lt (inv_pos (ratNatCast_pos 4))
    have h2hp_nn : (0 : FieldLeanRat) ≤ 2 * realHalfPi.seq n :=
      mul_nonneg (le_of_lt two_pos) (_root_.AxiomaticCircuits.hyst_le_trans hlo0 hlo)
    change ratAbs (inv (ratNatCast 5) * (2 * realHalfPi.seq n)) ≤ natFrac 4 5
    rw [ratAbs_of_nonneg (mul_nonneg hf_nn h2hp_nn)]
    have hm := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left
      (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_left hhi (le_of_lt two_pos)) hf_nn
    have hub : inv (ratNatCast 5) * (2 * halfPiHi0) ≤ natFrac 4 5 := by
      have hv1 : inv (ratNatCast 5) * (2 * halfPiHi0) = FieldLeanRat.mkRat 16 25 (Nat.succ_pos 24) := by decide
      have hv2 : natFrac (F := FieldLeanRat) 4 5 = FieldLeanRat.mkRat 4 5 (Nat.succ_pos 4) := by decide
      rw [hv1, hv2]; exact Or.inl (Int.NonNeg.mk 19)
    exact _root_.AxiomaticCircuits.hyst_le_trans hm hub
  have hunit : ∀ n : Nat, ratAbs (realPiDiv5.seq n) ≤ 1 := fun n => by
    have h45_le1 : natFrac (F := FieldLeanRat) 4 5 ≤ 1 := by
      have hv1 : natFrac (F := FieldLeanRat) 4 5 = FieldLeanRat.mkRat 4 5 (Nat.succ_pos 4) := by decide
      have hv2 : (1 : FieldLeanRat) = FieldLeanRat.mkRat 1 1 (Nat.succ_pos 0) := by decide
      rw [hv1, hv2]; exact Or.inl (Int.NonNeg.mk 0)
    exact _root_.AxiomaticCircuits.hyst_le_trans (h45_seq n) h45_le1
  have hc1_pos : RealPos (realAdd c realOne) :=
    uRealPos_add_nonneg (realCos_pos_of_unit_abs_seq realPiDiv5 hunit)
      ((realOfRat_le_iff 0 1).mpr (le_of_lt OrderedField.zero_lt_one))
  let c2 := realAdd realOne realOne
  let c4 := realAdd c2 c2
  have hfac_cubic :
      realMul (realAdd c realOne)
        (realSub (realSub (realMul c4 (realMul c c)) (realMul c2 c)) realOne) ≈ᵣ realZero :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [c])
        (.mul (.add (.var 0) .one)
              (.sub (.sub (.mul (.add (.add .one .one) (.add .one .one)) (.mul (.var 0) (.var 0)))
                          (.mul (.add .one .one) (.var 0))) .one))
        (.sub (.sub (.mul (.add (.add .one .one) (.add .one .one))
                          (.mul (.var 0) (.mul (.var 0) (.var 0))))
                    (.mul (.add (.add .one .one) .one) (.var 0)))
              (.neg (.sub (.mul (.add .one .one) (.mul (.var 0) (.var 0))) .one)))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realEquiv_trans
        (realSub_congr
          (realEquiv_trans
            (realSub_congr (realMul_congr (realEquiv_symm h4_eq) (realEquiv_refl _))
                           (realMul_congr (realEquiv_symm h3_eq) (realEquiv_refl c)))
            hcos3_eq_neg_cos2)
          (realNeg_congr (realSub_congr (realMul_congr (realEquiv_symm h2_eq) (realEquiv_refl _))
                                        (realEquiv_refl realOne))))
        (realAdd_neg_cancel _))
  have hquad0 : realSub (realSub (realMul c4 (realMul c c)) (realMul c2 c)) realOne ≈ᵣ realZero :=
    realMul_pos_cancel_left hc1_pos hfac_cubic
  have h4c1_sq : realMul (realSub (realMul four c) realOne) (realSub (realMul four c) realOne) ≈ᵣ
      realMul s5 s5 :=
    realEquiv_trans
      (realMul_congr (realSub_congr (realMul_congr h4_eq (realEquiv_refl c)) (realEquiv_refl realOne))
                     (realSub_congr (realMul_congr h4_eq (realEquiv_refl c)) (realEquiv_refl realOne)))
      (realEquiv_trans
        (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [c])
          (.mul (.sub (.mul (.add (.add .one .one) (.add .one .one)) (.var 0)) .one)
                (.sub (.mul (.add (.add .one .one) (.add .one .one)) (.var 0)) .one))
          (.add (.mul (.add (.add .one .one) (.add .one .one))
                      (.sub (.sub (.mul (.add (.add .one .one) (.add .one .one)) (.mul (.var 0) (.var 0)))
                                  (.mul (.add .one .one) (.var 0))) .one))
                (.add (.add (.add .one .one) (.add .one .one)) .one))
          (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
        (realEquiv_trans
          (realAdd_congr (realMul_congr (realEquiv_refl c4) hquad0) (realEquiv_symm h5_eq))
          (realEquiv_trans
            (FieldLean.Core.uCommRingNorm_decide R
              (FieldLean.Core.uListEnv realZero [c4, realOfRat (5 : FieldLeanRat)])
              (.add (.mul (.var 0) .zero) (.var 1)) (.var 1)
              (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
            (realEquiv_symm (realSqrt_mul_self (realOfRat 5) h5nn)))))
  let u := realSub (realMul four c) realOne
  have hu_pos : RealPos u := realFourCos_sub_one_pos_of_four_fifths_seq realPiDiv5 h45_seq
  have hprod0 : realMul (realAdd u s5) (realSub u s5) ≈ᵣ realZero :=
    realEquiv_trans
      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [u, s5])
        (.mul (.add (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
        (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
      (realEquiv_trans (realSub_congr h4c1_sq (realEquiv_refl _))
        (realAdd_neg_cancel (realMul s5 s5)))
  have hdiff0 : realSub u s5 ≈ᵣ realZero :=
    realMul_pos_cancel_left (uRealPos_add_nonneg hu_pos (realSqrt_nonneg (realOfRat 5) h5nn)) hprod0
  have hc_val : c ≈ᵣ realMul qtr (realAdd realOne s5) :=
    realEquiv_trans (realEquiv_symm (realOne_mul c))
      (realEquiv_trans (realMul_congr (realEquiv_symm hfour_qtr) (realEquiv_refl c))
        (realEquiv_trans
          (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [four, qtr, c, s5])
            (.mul (.mul (.var 0) (.var 1)) (.var 2))
            (.add (.mul (.var 1) (.sub (.sub (.mul (.var 0) (.var 2)) .one) (.var 3)))
                  (.mul (.var 1) (.add .one (.var 3))))
            (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
          (realEquiv_trans
            (realAdd_congr (realMul_congr (realEquiv_refl qtr) hdiff0) (realEquiv_refl _))
            (FieldLean.Core.uCommRingNorm_decide R
              (FieldLean.Core.uListEnv realZero [qtr, realAdd realOne s5])
              (.add (.mul (.var 0) .zero) (.mul (.var 0) (.var 1)))
              (.mul (.var 0) (.var 1))
              (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))))
  -- Now `cos(2π/5) = cos(π/5 + π/5) ≈ᵣ 2c² - 1 ≈ᵣ (1/4) * (√5 - 1)`!
  have h2pi5_add : realTwoPiDiv5 ≈ᵣ realAdd realPiDiv5 realPiDiv5 := fun k => ⟨0, fun n _ => by
    let p := realPi.seq n
    change ratAbs ((ratNatCast 2 * inv (ratNatCast 5)) * p -
                   (inv (ratNatCast 5) * p + inv (ratNatCast 5) * p)) ≤ invSucc k
    have hc : ratNatCast 2 * inv (ratNatCast 5) = inv (ratNatCast 5) + inv (ratNatCast 5) := by decide
    rw [hc, add_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  have hcos2_val : realCos realTwoPiDiv5 ≈ᵣ realMul qtr (realSub s5 realOne) :=
    realEquiv_trans (realCos_congr h2pi5_add)
      (realEquiv_trans (realCos_double realPiDiv5)
        (realEquiv_trans
          (realSub_congr (realMul_congr h2_eq (realEquiv_refl _)) (realEquiv_refl realOne))
          (realEquiv_trans
            (realEquiv_symm (realOne_mul _))
            (realEquiv_trans
              (realMul_congr (realEquiv_symm hfour_qtr) (realEquiv_refl _))
              (realEquiv_trans
                (realMul_congr (realMul_congr h4_eq (realEquiv_refl qtr)) (realEquiv_refl _))
                (realEquiv_trans
                  (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [qtr, c])
                    (.mul (.mul (.add (.add .one .one) (.add .one .one)) (.var 0))
                          (.sub (.mul (.add .one .one) (.mul (.var 1) (.var 1))) .one))
                    (.add (.mul (.mul (.add .one .one) (.var 0))
                                (.sub (.sub (.mul (.add (.add .one .one) (.add .one .one))
                                                  (.mul (.var 1) (.var 1)))
                                            (.mul (.add .one .one) (.var 1))) .one))
                          (.mul (.var 0) (.sub (.mul (.add (.add .one .one) (.add .one .one)) (.var 1))
                                               (.add .one .one))))
                    (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
                  (realEquiv_trans
                    (realAdd_congr
                      (realMul_congr (realEquiv_refl _) hquad0)
                      (realMul_congr (realEquiv_refl qtr)
                        (realSub_congr
                          (realMul_congr (realEquiv_refl c4) hc_val)
                          (realEquiv_refl c2))))
                    (realEquiv_trans
                      (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [qtr, s5])
                        (.add (.mul (.mul (.add .one .one) (.var 0)) .zero)
                              (.mul (.var 0)
                                    (.sub (.mul (.add (.add .one .one) (.add .one .one))
                                                (.mul (.var 0) (.add .one (.var 1))))
                                          (.add .one .one))))
                        (.mul (.var 0)
                              (.sub (.mul (.mul (.add (.add .one .one) (.add .one .one)) (.var 0))
                                          (.add .one (.var 1)))
                                    (.add .one .one)))
                        (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
                      (realEquiv_trans
                        (realMul_congr (realEquiv_refl qtr)
                          (realSub_congr
                            (realMul_congr
                              (realEquiv_trans (realMul_congr (realEquiv_symm h4_eq) (realEquiv_refl qtr))
                                               hfour_qtr)
                              (realEquiv_refl _))
                            (realEquiv_refl c2)))
                        (FieldLean.Core.uCommRingNorm_decide R (FieldLean.Core.uListEnv realZero [qtr, s5])
                          (.mul (.var 0) (.sub (.mul .one (.add .one (.var 1))) (.add .one .one)))
                          (.mul (.var 0) (.sub (.var 1) .one))
                          (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)))))))))))
  exact ⟨hc_val, hcos2_val⟩

theorem realCos_pi_div_five :
    realCos realPiDiv5 ≈ᵣ
      realMul (realOfRat (inv (ratNatCast 4)))
        (realAdd realOne
          (realSqrt (realOfRat 5)
            ((realOfRat_le_iff 0 5).mpr
              (le_of_lt (add_pos (add_pos two_pos two_pos) OrderedField.zero_lt_one))))) :=
  realCos_pi_div_five_and_two_pi_div_five.1

theorem realCos_two_pi_div_five :
    realCos realTwoPiDiv5 ≈ᵣ
      realMul (realOfRat (inv (ratNatCast 4)))
        (realSub
          (realSqrt (realOfRat 5)
            ((realOfRat_le_iff 0 5).mpr
              (le_of_lt (add_pos (add_pos two_pos two_pos) OrderedField.zero_lt_one))))
          realOne) :=
  realCos_pi_div_five_and_two_pi_div_five.2

/-- **Exact Algebraic ↔ Continuum Power-Series Radical & Trigonometric Bridges**:
    `sqrt2`, `sqrt3`, `sqrt5`, `cos45`, `sin45`, `cos30`, `sin30`, `cos72`, and `goldenPhi / 2`
    in `QuadExt FieldLeanRat d` agree identically (`≈ᵣ`) under `quadExtRatToReal d` with
    `realSqrt`, `realCos`, and `realSin`! -/
theorem quadExtRat2_sqrt2_eq_realSqrt_two :
    quadExtRatToReal 2 sqrt2 ≈ᵣ
      realSqrt (realOfRat 2) ((realOfRat_le_iff 0 2).mpr (le_of_lt two_pos)) := by
  have hs2 : sqrt2 = ⟨0, 1⟩ := rfl
  rw [hs2]
  let s2 := realSqrt (realOfRat 2) ((realOfRat_le_iff 0 2).mpr (le_of_lt two_pos))
  exact FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
    (FieldLean.Core.uListEnv realZero [s2])
    (.add .zero (.mul .one (.var 0))) (.var 0)
    (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)

theorem quadExtRat3_sqrt3_eq_realSqrt_three :
    quadExtRatToReal 3 sqrt3 ≈ᵣ
      realSqrt (realOfRat 3) ((realOfRat_le_iff 0 3).mpr (le_of_lt three_pos)) := by
  have hs3 : sqrt3 = ⟨0, 1⟩ := rfl
  rw [hs3]
  let s3 := realSqrt (realOfRat 3) ((realOfRat_le_iff 0 3).mpr (le_of_lt three_pos))
  exact FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
    (FieldLean.Core.uListEnv realZero [s3])
    (.add .zero (.mul .one (.var 0))) (.var 0)
    (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)

theorem quadExtRat5_sqrt5_eq_realSqrt_five :
    quadExtRatToReal 5 sqrt5 ≈ᵣ
      realSqrt (realOfRat 5)
        ((realOfRat_le_iff 0 5).mpr
          (le_of_lt (add_pos (add_pos two_pos two_pos) OrderedField.zero_lt_one))) := by
  have hs5 : sqrt5 = ⟨0, 1⟩ := rfl
  rw [hs5]
  let s5 := realSqrt (realOfRat 5)
    ((realOfRat_le_iff 0 5).mpr
      (le_of_lt (add_pos (add_pos two_pos two_pos) OrderedField.zero_lt_one)))
  exact FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
    (FieldLean.Core.uListEnv realZero [s5])
    (.add .zero (.mul .one (.var 0))) (.var 0)
    (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _)

theorem quadExtRat2_cos45_eq_realCos_pi_div_four :
    quadExtRatToReal 2 cos45 ≈ᵣ realCos realPiDiv4 := by
  have hc45 : cos45 = ⟨0, inv (ratNatCast 2)⟩ := by decide
  rw [hc45]
  let h2nn : realZero ≤ᵣ realOfRat (2 : FieldLeanRat) :=
    (realOfRat_le_iff 0 2).mpr (le_of_lt two_pos)
  let s2 := realSqrt (realOfRat 2) h2nn
  exact realEquiv_trans
    (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
      (FieldLean.Core.uListEnv realZero [realOfRat (inv (ratNatCast 2)), s2])
      (.add .zero (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1))
      (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
    (realEquiv_symm realCos_pi_div_four)

theorem quadExtRat2_sin45_eq_realSin_pi_div_four :
    quadExtRatToReal 2 sin45 ≈ᵣ realSin realPiDiv4 := by
  have hs45 : sin45 = ⟨0, inv (ratNatCast 2)⟩ := by decide
  rw [hs45]
  let h2nn : realZero ≤ᵣ realOfRat (2 : FieldLeanRat) :=
    (realOfRat_le_iff 0 2).mpr (le_of_lt two_pos)
  let s2 := realSqrt (realOfRat 2) h2nn
  exact realEquiv_trans
    (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
      (FieldLean.Core.uListEnv realZero [realOfRat (inv (ratNatCast 2)), s2])
      (.add .zero (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1))
      (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
    (realEquiv_symm realSin_pi_div_four)

theorem quadExtRat3_cos30_eq_realCos_pi_div_six :
    quadExtRatToReal 3 cos30 ≈ᵣ realCos realPiDiv6 := by
  have hc30 : cos30 = ⟨0, inv (ratNatCast 2)⟩ := by decide
  rw [hc30]
  let h3nn : realZero ≤ᵣ realOfRat (3 : FieldLeanRat) :=
    (realOfRat_le_iff 0 3).mpr (le_of_lt three_pos)
  let s3 := realSqrt (realOfRat 3) h3nn
  exact realEquiv_trans
    (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
      (FieldLean.Core.uListEnv realZero [realOfRat (inv (ratNatCast 2)), s3])
      (.add .zero (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1))
      (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
    (realEquiv_symm realCos_pi_div_six)

theorem quadExtRat3_sin30_eq_realSin_pi_div_six :
    quadExtRatToReal 3 sin30 ≈ᵣ realSin realPiDiv6 := by
  have hs30 : sin30 = ⟨inv (ratNatCast 2), 0⟩ := by decide
  rw [hs30]
  let h3nn : realZero ≤ᵣ realOfRat (3 : FieldLeanRat) :=
    (realOfRat_le_iff 0 3).mpr (le_of_lt three_pos)
  let s3 := realSqrt (realOfRat 3) h3nn
  exact realEquiv_trans
    (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
      (FieldLean.Core.uListEnv realZero [realOfRat (inv (ratNatCast 2)), s3])
      (.add (.var 0) (.mul .zero (.var 1))) (.var 0)
      (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
    (realEquiv_symm realSin_pi_div_six)

theorem quadExtRat5_cos72_eq_realCos_two_pi_div_five :
    quadExtRatToReal 5 cos72 ≈ᵣ realCos realTwoPiDiv5 := by
  have hc72 : cos72 = ⟨-(inv (ratNatCast 4)), inv (ratNatCast 4)⟩ := by decide
  rw [hc72]
  let h5nn : realZero ≤ᵣ realOfRat (5 : FieldLeanRat) :=
    (realOfRat_le_iff 0 5).mpr
      (le_of_lt (add_pos (add_pos two_pos two_pos) OrderedField.zero_lt_one))
  let s5 := realSqrt (realOfRat 5) h5nn
  let qtr := realOfRat (inv (ratNatCast 4))
  exact realEquiv_trans
    (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
      (FieldLean.Core.uListEnv realZero [qtr, s5])
      (.add (.neg (.var 0)) (.mul (.var 0) (.var 1)))
      (.mul (.var 0) (.sub (.var 1) .one))
      (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
    (realEquiv_symm realCos_two_pi_div_five)

theorem quadExtRat5_half_goldenPhi_eq_realCos_pi_div_five :
    quadExtRatToReal 5 (goldenPhi / 2) ≈ᵣ realCos realPiDiv5 := by
  have hphi : goldenPhi / (2 : RatSqrt5) = ⟨inv (ratNatCast 4), inv (ratNatCast 4)⟩ := by decide
  rw [hphi]
  let h5nn : realZero ≤ᵣ realOfRat (5 : FieldLeanRat) :=
    (realOfRat_le_iff 0 5).mpr
      (le_of_lt (add_pos (add_pos two_pos two_pos) OrderedField.zero_lt_one))
  let s5 := realSqrt (realOfRat 5) h5nn
  let qtr := realOfRat (inv (ratNatCast 4))
  exact realEquiv_trans
    (FieldLean.Core.uCommRingNorm_decide uCauchyRealCommRing
      (FieldLean.Core.uListEnv realZero [qtr, s5])
      (.add (.var 0) (.mul (.var 0) (.var 1)))
      (.mul (.var 0) (.add .one (.var 1)))
      (rfl : FieldLean.Core.uNormRing _ = FieldLean.Core.uNormRing _))
    (realEquiv_symm realCos_pi_div_five)

/-! ## Section 9: Setoid-Congruent Continuum Physical Law Bundles (`BrillouinTanh` & `CosSinAddition`) -/

/-- Setoid-congruent continuum Brillouin / paramagnetic hyperbolic-tangent physical law over `CauchyReal`. -/
structure URealBrillouinTanhLaw : Type where
  tanh             : CauchyReal → CauchyReal
  tanh_congr       : ∀ {x y : CauchyReal}, x ≈ᵣ y → tanh x ≈ᵣ tanh y
  tanh_zero        : tanh realZero ≈ᵣ realZero
  tanh_strict_mono : ∀ {x y : CauchyReal}, x <ᵣ y → tanh x <ᵣ tanh y
  tanh_bounds      : ∀ x : CauchyReal, (realNeg realOne <ᵣ tanh x) × (tanh x <ᵣ realOne)

/-- Zero-axiom constructive continuum witness of `URealBrillouinTanhLaw` from power-series `realTanh`. -/
def uRealBrillouinTanhLaw_witness : URealBrillouinTanhLaw where
  tanh             := realTanh
  tanh_congr       := realTanh_congr
  tanh_zero        := realTanh_zero
  tanh_strict_mono := realTanh_strict_mono
  tanh_bounds      := realTanh_bounds

/-- Setoid-congruent continuum trigonometric addition, parity, unit-circle & special-angle law over `CauchyReal`. -/
structure URealCosSinAdditionLaw : Type where
  cos            : CauchyReal → CauchyReal
  sin            : CauchyReal → CauchyReal
  halfPi         : CauchyReal
  pi             : CauchyReal
  cos_congr      : ∀ {x y : CauchyReal}, x ≈ᵣ y → cos x ≈ᵣ cos y
  sin_congr      : ∀ {x y : CauchyReal}, x ≈ᵣ y → sin x ≈ᵣ sin y
  cos_zero       : cos realZero ≈ᵣ realOne
  sin_zero       : sin realZero ≈ᵣ realZero
  cos_neg        : ∀ x : CauchyReal, cos (realNeg x) ≈ᵣ cos x
  sin_neg        : ∀ x : CauchyReal, sin (realNeg x) ≈ᵣ realNeg (sin x)
  cos_add        : ∀ x y : CauchyReal,
                     cos (realAdd x y) ≈ᵣ realSub (realMul (cos x) (cos y)) (realMul (sin x) (sin y))
  sin_add        : ∀ x y : CauchyReal,
                     sin (realAdd x y) ≈ᵣ realAdd (realMul (sin x) (cos y)) (realMul (cos x) (sin y))
  pythagoras     : ∀ x : CauchyReal, realAdd (realMul (sin x) (sin x)) (realMul (cos x) (cos x)) ≈ᵣ realOne
  cos_halfPi     : cos halfPi ≈ᵣ realZero
  sin_halfPi     : sin halfPi ≈ᵣ realOne
  cos_pi         : cos pi ≈ᵣ realNeg realOne
  sin_pi         : sin pi ≈ᵣ realZero
  pi_eq_two_half : pi ≈ᵣ realMul (realOfRat (ratNatCast 2)) halfPi

/-- Zero-axiom constructive continuum witness of `URealCosSinAdditionLaw` from power-series `realCos`/`realSin`. -/
def uRealCosSinAdditionLaw_witness : URealCosSinAdditionLaw where
  cos            := realCos
  sin            := realSin
  halfPi         := realHalfPi
  pi             := realPi
  cos_congr      := realCos_congr
  sin_congr      := realSin_congr
  cos_zero       := realCos_zero
  sin_zero       := realSin_zero
  cos_neg        := realCos_neg
  sin_neg        := realSin_neg
  cos_add        := realCos_add
  sin_add        := realSin_add
  pythagoras     := real_pythagoras
  cos_halfPi     := realCos_halfPi_zero
  sin_halfPi     := realSin_halfPi_one
  cos_pi         := realCos_pi_neg_one
  sin_pi         := realSin_pi_zero
  pi_eq_two_half := realPi_eq_two_mul_realHalfPi

end AxiomaticCircuits
