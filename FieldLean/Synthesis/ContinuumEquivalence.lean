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
`Module_186`'s `m186e_Tropical F` realizations with strictly zero axioms
(`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`).

Contents:
  1. `OrderedFieldHom` & `NonOrderedFieldHom` formal morphisms, identity/comp,
     order-preservation, injectivity, preservation of `-`, `-`, `inv`, `/`,
     characteristic-zero `univNatCast` strict monotonicity, and unique fixing
     of every rational fraction `(natCast p - natCast q) / natCast d` (`0 < d`).
  2. Functorial lifting of `OrderedFieldHom F₁ F₂` to `m177_RingHom`,
     `NonOrderedFieldHom (ComplexExt F₁) (ComplexExt F₂)`, preservation of
     `conj`, `normSq`, `ofReal`, `I`, `finSum`, `dot`, `coboundary`,
     `divergence`, and Tellegen inner products on any `CircuitGraph V E`.
  3. Tropical carrier bridge coherence between `UniversalMath.TropNat` and
     `Module_186`'s `m186e_Tropical F`: exact preservation of `tropAdd` (`min`)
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

/-- `univNatCast` into any `OrderedField` is strictly monotone (characteristic 0). -/
theorem orderedField_natCast_strictMono {F : Type u} [OrderedField F] {a b : Nat}
    (h : a < b) :
    univNatCast (univOrderedCommRingCore F) a < univNatCast (univOrderedCommRingCore F) b := by
  induction h with
  | refl =>
    have hlt := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F))
      (univNatCast (univOrderedCommRingCore F) a)
    have hzero : univNatCast (univOrderedCommRingCore F) a + OrderedField.zero =
        univNatCast (univOrderedCommRingCore F) a := OrderedField.add_zero _
    rw [hzero] at hlt
    exact hlt
  | step _ ih =>
    rename_i m _
    have hstep := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F))
      (univNatCast (univOrderedCommRingCore F) m)
    have hzero : univNatCast (univOrderedCommRingCore F) m + OrderedField.zero =
        univNatCast (univOrderedCommRingCore F) m := OrderedField.add_zero _
    rw [hzero] at hstep
    exact OrderedField.lt_trans ih hstep

/-- Every positive natural number casts to a strictly positive element in any `OrderedField`. -/
theorem orderedField_natCast_pos {F : Type u} [OrderedField F] {d : Nat} (hd : 0 < d) :
    (0 : F) < univNatCast (univOrderedCommRingCore F) d :=
  orderedField_natCast_strictMono hd

/-- Every positive natural number casts to a nonzero element in any `OrderedField`. -/
theorem orderedField_natCast_ne_zero {F : Type u} [OrderedField F] {d : Nat} (hd : 0 < d) :
    univNatCast (univOrderedCommRingCore F) d ≠ 0 :=
  ne_of_gt (orderedField_natCast_pos hd)

/-- `univNatCast` into any `OrderedField` is injective. -/
theorem orderedField_natCast_injective {F : Type u} [OrderedField F] {a b : Nat}
    (h : univNatCast (univOrderedCommRingCore F) a = univNatCast (univOrderedCommRingCore F) b) :
    a = b := by
  cases Nat.lt_trichotomy a b with
  | inl hlt =>
    have hfl := orderedField_natCast_strictMono (F := F) hlt
    rw [h] at hfl
    exact False.elim (OrderedField.lt_irrefl _ hfl)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hfg := orderedField_natCast_strictMono (F := F) hgt
      rw [h] at hfg
      exact False.elim (OrderedField.lt_irrefl _ hfg)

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

/-! ### 2. Functorial Lifting to `m177_RingHom`, `ComplexExt`, and `CircuitGraph` Tellegen Structure -/

/-- Functorial lift of `OrderedFieldHom F₁ F₂` to `m177_RingHom` over `univOrderedCommRingCore`. -/
def orderedFieldHom_toRingHom {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) :
    m177_RingHom (univOrderedCommRingCore F₁) (univOrderedCommRingCore F₂) where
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

/-! ### 3. Tropical Carrier Bridge Coherence (`TropNat` ↔ `m186e_Tropical F`) -/

/-- Functorial action of `OrderedFieldHom F₁ F₂` on `Module_186`'s tropical carrier. -/
def orderedFieldHom_tropMap {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) :
    m186e_Tropical F₁ → m186e_Tropical F₂
  | .InfCost => .InfCost
  | .FinCost c => .FinCost (f.toFun c)

/-- Naturality of `b09_tropNatToM186` under any `OrderedFieldHom F₁ F₂`. -/
theorem orderedFieldHom_trop_coherence {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (x : TropNat) :
    orderedFieldHom_tropMap f (b09_tropNatToM186 (F := F₁) x) =
      b09_tropNatToM186 (F := F₂) x := by
  cases x with
  | inf => rfl
  | fin n => exact congrArg m186e_Tropical.FinCost (orderedFieldHom_map_natCast f n)

/-- Helper: `uNatMin` respects `Nat.le` monotonicity on `univNatCast` in any `OrderedField`. -/
private theorem orderedField_natCast_le_of_nat_le {F : Type u} [OrderedField F] {a b : Nat}
    (h : a ≤ b) :
    univNatCast (univOrderedCommRingCore F) a ≤ univNatCast (univOrderedCommRingCore F) b := by
  cases Nat.lt_or_eq_of_le h with
  | inl hlt => exact le_of_lt (orderedField_natCast_strictMono hlt)
  | inr heq =>
    rw [heq]
    exact le_refl _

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
  · rw [if_pos hab, if_pos (orderedField_natCast_le_of_nat_le (F := F) hab)]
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
    `Module_186`'s `m186e_Tropical F`: preserves both tropical addition (`tropAdd` → `m186e_tropMin`)
    and tropical multiplication (`tropMul` → `m186e_tropAdd`) over any `[OrderedField F]`. -/
theorem b09_tropNatToM186_semiring_coherence {F : Type u} [OrderedField F]
    [DecidableRel (LE.le : F → F → Prop)] (x y : TropNat) :
    (b09_tropNatToM186 (F := F) .inf = .InfCost) ∧
    (b09_tropNatToM186 (F := F) (.fin 0) = .FinCost (0 : F)) ∧
    (b09_tropNatToM186 (F := F) (tropAdd x y) =
      m186e_tropMin (b09_tropNatToM186 (F := F) x) (b09_tropNatToM186 (F := F) y)) ∧
    (b09_tropNatToM186 (F := F) (tropMul x y) =
      m186e_tropAdd (b09_tropNatToM186 (F := F) x) (b09_tropNatToM186 (F := F) y)) := by
  refine ⟨rfl, rfl, ?_, (b09_tropnat_to_m186_tropical_add_hom_and_retract (F := F) x y).2.2⟩
  cases x with
  | inf => cases y <;> rfl
  | fin a =>
    cases y with
    | inf => rfl
    | fin b =>
      exact congrArg m186e_Tropical.FinCost (orderedField_natCast_uNatMin (F := F) a b)

/-- `b09_tropNatToM186` is globally injective across all finite and infinite elements of `TropNat`
    via characteristic-zero strict monotonicity of `univNatCast`. -/
theorem b09_tropNatToM186_injective {F : Type u} [OrderedField F] {x y : TropNat}
    (h : b09_tropNatToM186 (F := F) x = b09_tropNatToM186 (F := F) y) :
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
          univNatCast (univOrderedCommRingCore F) b := m186e_Tropical.FinCost.inj h
      exact congrArg TropNat.fin (orderedField_natCast_injective (F := F) hab)

/-- `orderedFieldHom_tropMap` preserves `m186e_tropAdd` (tropical multiplication / sequential cost). -/
theorem orderedFieldHom_preserves_m186e_tropAdd {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (x y : m186e_Tropical F₁) :
    orderedFieldHom_tropMap f (m186e_tropAdd x y) =
      m186e_tropAdd (orderedFieldHom_tropMap f x) (orderedFieldHom_tropMap f y) := by
  cases x with
  | InfCost => cases y <;> rfl
  | FinCost a =>
    cases y with
    | InfCost => rfl
    | FinCost b => exact congrArg m186e_Tropical.FinCost (f.map_add a b)

/-- `orderedFieldHom_tropMap` preserves `m186e_tropMin` (tropical addition / minimum-cost selection). -/
theorem orderedFieldHom_preserves_m186e_tropMin {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    [DecidableRel (LE.le : F₁ → F₁ → Prop)] [DecidableRel (LE.le : F₂ → F₂ → Prop)]
    (f : OrderedFieldHom F₁ F₂) (x y : m186e_Tropical F₁) :
    orderedFieldHom_tropMap f (m186e_tropMin x y) =
      m186e_tropMin (orderedFieldHom_tropMap f x) (orderedFieldHom_tropMap f y) := by
  cases x with
  | InfCost => cases y <;> rfl
  | FinCost a =>
    cases y with
    | InfCost => rfl
    | FinCost b =>
      apply congrArg m186e_Tropical.FinCost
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

/-- Concrete `FieldLeanRat` ground-model witness of `disc_m186_compileStockFunctor FieldLeanRat`
    at `R0 = 3`, `gain = 1/2`, `bomBudget = 1`: verifies zero-reflection (`s11 = 0`, `s22 = 0`),
    forward gain `s21 = 1/2`, Zobel–Boucherot constant-resistance duality
    `zBridge * zShunt = R0 * R0`, and functorial identity preservation. -/
theorem fieldLeanRat_m186_compileStockFunctor_ground :
    let R0 : FieldLeanRat := (3 : FieldLeanRat)
    let g_half : FieldLeanRat := (1 : FieldLeanRat) / (2 : FieldLeanRat)
    let spec : m186j_SpecHom FieldLeanRat := ⟨g_half, (1 : FieldLeanRat)⟩
    let net := disc_m186_compileStockMap R0 spec
    net.sMat.s11 = 0 ∧
    net.sMat.s22 = 0 ∧
    net.sMat.s21 = g_half ∧
    net.zBridge * net.zShunt = R0 * R0 ∧
    (disc_m186_StockNetECat FieldLeanRat).equiv
      ((disc_m186_compileStockFunctor FieldLeanRat).map ((disc_m186_SpecECat FieldLeanRat).id R0))
      ((disc_m186_StockNetECat FieldLeanRat).id ((disc_m186_compileStockFunctor FieldLeanRat).obj R0)) := by
  have h01 : (0 : FieldLeanRat) < 1 := OrderedField.zero_lt_one
  have h12 : (1 : FieldLeanRat) < 2 := by
    have h := OrderedField.add_lt_add_left h01 (1 : FieldLeanRat)
    rw [add_zero] at h
    exact h
  have h02 : (0 : FieldLeanRat) < 2 := OrderedField.lt_trans h01 h12
  have h2_ne : (2 : FieldLeanRat) ≠ 0 := ne_of_gt h02
  have h3_ne : (3 : FieldLeanRat) ≠ 0 := orderedField_three_ne_zero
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
  have hlift := @disc_nof_m186_oneshot_stock_compiler_efunctor_and_zobel_duality FieldLeanRat inferInstance
  exact ⟨rfl, rfl, rfl,
    hlift.2.2.1 (3 : FieldLeanRat) ⟨(1 : FieldLeanRat) / 2, 1⟩ h3_ne hhalf_ne hhalf_ne1,
    hlift.1 (3 : FieldLeanRat)⟩

/-- Concrete `FieldLeanRat` witness of `m186_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis`
    for `[1, 2]` (`3/2`) and `[2, 1, 2]` (`8/3`) at unit stock resistance `R_stock = 1`,
    plus the `[1, 1, 1, 1, 1]` (`8/5`) Fibonacci certificate. -/
theorem fieldLeanRat_cauer_three_halves_synthesis :
    m186b_cauerEval (1 : FieldLeanRat) [1, 2] = (m186b_natCast 3 : FieldLeanRat) / m186b_natCast 2 ∧
    m186b_cauerUnitCount [1, 2] = 3 ∧
    m186b_cauerEval (1 : FieldLeanRat) [2, 1, 2] = (m186b_natCast 8 : FieldLeanRat) / m186b_natCast 3 ∧
    m186b_cauerUnitCount [2, 1, 2] = 5 ∧
    m186b_cauerEval (1 : FieldLeanRat) [1, 1, 1, 1, 1] = (m186b_natCast 8 : FieldLeanRat) / m186b_natCast 5 := by
  have h01 : (0 : FieldLeanRat) < 1 := OrderedField.zero_lt_one
  have h_euclid : (3 : FieldLeanRat) = 1 * 2 + 1 := by
    change (1 + 1 + 1 : FieldLeanRat) = 1 * (1 + 1) + 1
    rw [one_mul]
  have h02 : (0 : FieldLeanRat) < 2 := by
    have h := OrderedField.add_lt_add_left h01 (1 : FieldLeanRat)
    rw [add_zero] at h
    exact OrderedField.lt_trans h01 h
  have hcau := m186_cauer_continued_fraction_unit_stock_step_and_exact_rational_synthesis
    (F := FieldLeanRat) (1 : FieldLeanRat) 3 2 1 1 h01 h02 h01 (le_of_lt h01) h_euclid
  have h_all1 : m186b_allPos [1, 2] := And.intro (Nat.le_refl 1) (Nat.le_succ 1)
  have h_all2 : m186b_allPos [2, 1, 2] := And.intro (Nat.le_succ 1) (And.intro (Nat.le_refl 1) (Nat.le_succ 1))
  have he1 := (hcau.2.2.2.1 [1, 2] h_all1).2
  have he2 := (hcau.2.2.2.1 [2, 1, 2] h_all2).2
  have he3 := hcau.2.2.2.2.1
  rw [mul_one] at he1 he2 he3
  exact ⟨he1, rfl, he2, rfl, he3⟩

/-- Concrete `FieldLeanRat` witness of `m186_stern_brocot_mediant_monotonicity_and_determinant_unimodularity`
    for `1/2` and `2/3` yielding mediant `3/5` strictly between `1/2` and `2/3` with unimodular determinants. -/
theorem fieldLeanRat_stern_brocot_mediant_witness :
    let a : FieldLeanRat := 1
    let b : FieldLeanRat := 2
    let c : FieldLeanRat := 2
    let d : FieldLeanRat := 3
    a / b < m186b_sternBrocotMediant a b c d ∧
    m186b_sternBrocotMediant a b c d < c / d ∧
    c * (a + c) - a * (b + d) = c * b - a * d ∧
    (b + d) * c - (a + c) * d = c * b - a * d := by
  have h01 : (0 : FieldLeanRat) < 1 := OrderedField.zero_lt_one
  have h02 : (0 : FieldLeanRat) < 2 := by
    have h := OrderedField.add_lt_add_left h01 (1 : FieldLeanRat)
    rw [add_zero] at h
    exact OrderedField.lt_trans h01 h
  have h03 : (0 : FieldLeanRat) < 3 := orderedField_three_pos
  have hdet_lt : (1 : FieldLeanRat) * 3 < 2 * 2 := by
    rw [one_mul]
    have h4 : (2 : FieldLeanRat) * 2 = 3 + 1 := by
      change (1 + 1 : FieldLeanRat) * (1 + 1) = (1 + 1 + 1) + 1
      rw [mul_add, mul_one, ← add_assoc]
    rw [h4]
    have h := OrderedField.add_lt_add_left h01 (3 : FieldLeanRat)
    rw [add_zero] at h
    exact h
  have h := m186_stern_brocot_mediant_monotonicity_and_determinant_unimodularity
    (F := FieldLeanRat) (1 : FieldLeanRat) 2 2 3 h02 h03 hdet_lt
  exact ⟨h.2.1.1, h.2.1.2, h.2.2.1.1, h.2.2.1.2⟩

/-- Every `OrderedFieldHom F₁ F₂` strictly preserves `m186b_sternBrocotMediant` whenever `b + d ≠ 0`. -/
theorem orderedFieldHom_sternBrocotMediant_eq
    {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (a b c d : F₁) (hbd : b + d ≠ 0) :
    f.toFun (m186b_sternBrocotMediant a b c d) =
      m186b_sternBrocotMediant (f.toFun a) (f.toFun b) (f.toFun c) (f.toFun d) := by
  unfold m186b_sternBrocotMediant
  rw [orderedFieldHom_map_div f (a + c) hbd, f.map_add, f.map_add]

/-- Every `OrderedFieldHom F₁ F₂` commutes with `disc_m186_compileStockMap`
    for any non-degenerate specification (`R0 ≠ 0`, `s.gain ≠ 0`, `s.gain ≠ 1`). -/
theorem orderedFieldHom_m186_compileStockMap_eq
    {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHom F₁ F₂) (R0 : F₁) (s : m186j_SpecHom F₁)
    (hR0 : R0 ≠ 0) (hg : s.gain ≠ 0) (hg1 : s.gain ≠ 1) :
    let n1 := disc_m186_compileStockMap R0 s
    let n2 := disc_m186_compileStockMap (f.toFun R0) ⟨f.toFun s.gain, f.toFun s.bomBudget⟩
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
  unfold disc_m186_compileStockMap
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

private theorem ce_nat_beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a :=
  ce_nat_beq_comm_aux a b

/-- Zero-axiom `Nat.beq` reflexivity. -/
private theorem ce_nat_beq_refl_aux : ∀ (a : Nat), Nat.beq a a = true
  | 0 => rfl
  | a + 1 => ce_nat_beq_refl_aux a

private theorem ce_nat_beq_refl (a : Nat) : Nat.beq a a = true :=
  ce_nat_beq_refl_aux a

/-- Zero-axiom `Nat.beq = true → Eq`. -/
private theorem ce_nat_beq_true_imp_eq_aux : ∀ (a b : Nat), Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (ce_nat_beq_true_imp_eq_aux a b h)

private theorem ce_nat_beq_true_imp_eq {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  ce_nat_beq_true_imp_eq_aux a b h

/-- Zero-axiom `Ne → Nat.beq = false`. -/
private theorem ce_nat_ne_imp_beq_false_aux : ∀ (a b : Nat), a ≠ b → Nat.beq a b = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => ce_nat_ne_imp_beq_false_aux a b (fun heq => h (congrArg Nat.succ heq))

private theorem ce_nat_ne_imp_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  ce_nat_ne_imp_beq_false_aux a b h

/-- Zero-axiom `Nat.beq = false → Ne`. -/
private theorem ce_nat_beq_false_imp_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b :=
  fun heq => by
    rw [heq, ce_nat_beq_refl b] at h
    cases h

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

private theorem ce_realNeg_zero : realNeg realZero ≈ᵣ realZero :=
  fun k => ⟨0, fun _ _ => by
    change ratAbs ((-0) - 0) ≤ invSucc k
    rw [neg_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

private theorem ce_realNeg_add (x y : CauchyReal) :
    realNeg (realAdd x y) ≈ᵣ realAdd (realNeg x) (realNeg y) :=
  fun k => ⟨0, fun n _ => by
    change ratAbs ((-(x.seq n + y.seq n)) - ((-(x.seq n)) + (-(y.seq n)))) ≤ invSucc k
    rw [neg_add, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

private theorem ce_realFinSum_neg : ∀ {n : Nat} (f : Fin n → CauchyReal),
    ce_realFinSum n (fun i => realNeg (f i)) ≈ᵣ realNeg (ce_realFinSum n f)
  | 0, _ => realEquiv_symm ce_realNeg_zero
  | n + 1, f =>
    realEquiv_trans
      (realAdd_congr (ce_realFinSum_neg (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (realEquiv_refl _))
      (realEquiv_symm (ce_realNeg_add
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

private theorem ce_realMul_rearr4 (a b c d : CauchyReal) :
    realMul (realMul a b) (realMul c d) ≈ᵣ realMul (realMul a c) (realMul b d) := by
  have h1 := realMul_assoc a b (realMul c d)
  have h2 := realEquiv_symm (realMul_assoc b c d)
  have h3 := realMul_comm b c
  have h4 := realMul_assoc c b d
  have h5 := realEquiv_symm (realMul_assoc a c (realMul b d))
  exact realEquiv_trans h1
    (realEquiv_trans (realMul_congr (realEquiv_refl a)
      (realEquiv_trans h2 (realEquiv_trans (realMul_congr h3 (realEquiv_refl d)) h4))) h5)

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

private theorem ce_realMul_zero_right (x : CauchyReal) : realMul x realZero ≈ᵣ realZero :=
  fun k => ⟨0, fun n _ => by
    change ratAbs (x.seq n * 0 - 0) ≤ invSucc k
    rw [mul_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

private theorem ce_realMul_neg_right (x y : CauchyReal) :
    realMul x (realNeg y) ≈ᵣ realNeg (realMul x y) :=
  fun k => ⟨0, fun n _ => by
    change ratAbs (x.seq n * (-(y.seq n)) - (-(x.seq n * y.seq n))) ≤ invSucc k
    rw [mul_neg, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

private theorem ce_realMul_neg_left (x y : CauchyReal) :
    realMul (realNeg x) y ≈ᵣ realNeg (realMul x y) :=
  fun k => ⟨0, fun n _ => by
    change ratAbs ((-(x.seq n)) * y.seq n - (-(x.seq n * y.seq n))) ≤ invSucc k
    rw [neg_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

private theorem ce_realFinSum_delta : ∀ (n : Nat) (t : Nat) (ht : t < n) (a : Fin n → CauchyReal),
    ce_realFinSum n (fun v => if Nat.beq v.val t then a v else realZero) ≈ᵣ a ⟨t, ht⟩
  | 0, _, ht, _ => nomatch ht
  | n + 1, t, ht, a =>
    match hbeq : Nat.beq n t with
    | true =>
      have hnt : n = t := ce_nat_beq_true_imp_eq hbeq
      have hpref : ce_realFinSum n
          (fun v => if Nat.beq v.val t then a ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ else realZero) ≈ᵣ realZero :=
        ce_realFinSum_zero (fun v => by
          have hne : (Nat.beq v.val t) = false := ce_nat_ne_imp_beq_false (fun hvt => by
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
      have hne : n ≠ t := ce_nat_beq_false_imp_ne hbeq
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
  · exact realEquiv_symm (realEquiv_trans (realAdd_congr (realEquiv_refl c) ce_realNeg_zero) (realAdd_zero c))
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
          (realAdd_congr (realEquiv_refl _) (ce_realMul_neg_right (φ v) _))))
  have h2 := ce_realFinSum_add
    (fun v => realMul (φ v) (if Nat.beq s.val v.val then c else realZero))
    (fun v => realNeg (realMul (φ v) (if Nat.beq d.val v.val then c else realZero)))
  have hsum_s : ce_realFinSum N (fun v => realMul (φ v) (if Nat.beq s.val v.val then c else realZero)) ≈ᵣ
      realMul (φ s) c := by
    have hcongr : ce_realFinSum N (fun v => realMul (φ v) (if Nat.beq s.val v.val then c else realZero)) ≈ᵣ
        ce_realFinSum N (fun v => if Nat.beq v.val s.val then realMul (φ v) c else realZero) :=
      ce_realFinSum_congr (fun v => by
        rw [ce_nat_beq_comm s.val v.val]
        cases hbeq : Nat.beq v.val s.val
        · exact ce_realMul_zero_right (φ v)
        · exact realEquiv_refl _)
    exact realEquiv_trans hcongr (ce_realFinSum_delta N s.val s.isLt (fun v => realMul (φ v) c))
  have hsum_d : ce_realFinSum N (fun v => realNeg (realMul (φ v) (if Nat.beq d.val v.val then c else realZero))) ≈ᵣ
      realNeg (realMul (φ d) c) := by
    have hneg_sum := ce_realFinSum_neg (fun v => realMul (φ v) (if Nat.beq d.val v.val then c else realZero))
    have hcongr : ce_realFinSum N (fun v => realMul (φ v) (if Nat.beq d.val v.val then c else realZero)) ≈ᵣ
        ce_realFinSum N (fun v => if Nat.beq v.val d.val then realMul (φ v) c else realZero) :=
      ce_realFinSum_congr (fun v => by
        rw [ce_nat_beq_comm d.val v.val]
        cases hbeq : Nat.beq v.val d.val
        · exact ce_realMul_zero_right (φ v)
        · exact realEquiv_refl _)
    exact realEquiv_trans hneg_sum
      (realNeg_congr (realEquiv_trans hcongr (ce_realFinSum_delta N d.val d.isLt (fun v => realMul (φ v) c))))
  have h3 : realAdd (realMul (φ s) c) (realNeg (realMul (φ d) c)) ≈ᵣ
      realMul (realSub (φ s) (φ d)) c :=
    realEquiv_symm (realEquiv_trans
      (realRight_distrib (φ s) (realNeg (φ d)) c)
      (realAdd_congr (realEquiv_refl _) (ce_realMul_neg_left (φ d) c)))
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
    realEquiv_symm (ce_realFinSum_zero (fun v => ce_realMul_zero_right (φ v)))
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
        (ce_realMul_zero_right (φ v))))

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

/-- Constructive embedding of `ℚ(√2) = QuadExt FieldLeanRat 2` into `CauchyReal`. -/
def quadExtSqrt2ToReal (z : QuadExt FieldLeanRat (2 : FieldLeanRat)) : CauchyReal :=
  let h2nn : realZero ≤ᵣ realOfRat (2 : FieldLeanRat) :=
    (realOfRat_le_iff 0 2).mpr (by
      exact Or.inl (by change Int.lt (0 * 1) (2 * 1); exact Int.NonNeg.mk 1))
  realAdd (realOfRat z.re) (realMul (realOfRat z.im) (realSqrt (realOfRat (2 : FieldLeanRat)) h2nn))

/-- `quadExtSqrt2ToReal` preserves multiplication in `ℚ(√2)` up to `CauchyReal` setoid equivalence `≈ᵣ`. -/
theorem quadExtSqrt2ToReal_mul (z w : QuadExt FieldLeanRat (2 : FieldLeanRat)) :
    quadExtSqrt2ToReal (z * w) ≈ᵣ realMul (quadExtSqrt2ToReal z) (quadExtSqrt2ToReal w) := by
  let h2nn : realZero ≤ᵣ realOfRat (2 : FieldLeanRat) :=
    (realOfRat_le_iff 0 2).mpr (Or.inl (by change Int.lt (0 * 1) (2 * 1); exact Int.NonNeg.mk 1))
  let s2 := realSqrt (realOfRat (2 : FieldLeanRat)) h2nn
  let a := realOfRat z.re
  let b := realOfRat z.im
  let c := realOfRat w.re
  let d := realOfRat w.im
  -- LHS ≈ (a*c + 2*(b*d)) + (a*d + b*c)*s2
  have hlhs_re : realOfRat (z.re * w.re + (2 : FieldLeanRat) * (z.im * w.im)) ≈ᵣ
      realAdd (realMul a c) (realMul (realOfRat (2 : FieldLeanRat)) (realMul b d)) :=
    realEquiv_trans (ratToRealSetoidHom_add _ _)
      (realAdd_congr (ratToRealSetoidHom_mul z.re w.re)
        (realEquiv_trans (ratToRealSetoidHom_mul 2 (z.im * w.im))
          (realMul_congr (realEquiv_refl _) (ratToRealSetoidHom_mul z.im w.im))))
  have hlhs_im : realMul (realOfRat (z.re * w.im + z.im * w.re)) s2 ≈ᵣ
      realAdd (realMul (realMul a d) s2) (realMul (realMul b c) s2) :=
    realEquiv_trans
      (realMul_congr
        (realEquiv_trans (ratToRealSetoidHom_add _ _)
          (realAdd_congr (ratToRealSetoidHom_mul z.re w.im) (ratToRealSetoidHom_mul z.im w.re)))
        (realEquiv_refl s2))
      (realRight_distrib (realMul a d) (realMul b c) s2)
  have hlhs := realEquiv_trans (realAdd_congr hlhs_re hlhs_im)
    (ce_realAdd_rearr4 (realMul a c) (realMul (realOfRat (2 : FieldLeanRat)) (realMul b d))
      (realMul (realMul a d) s2) (realMul (realMul b c) s2))
  -- RHS = (a + b*s2) * (c + d*s2) ≈ (a*c + (a*d)*s2) + ((b*c)*s2 + 2*(b*d))
  have hrhs_exp : realMul (realAdd a (realMul b s2)) (realAdd c (realMul d s2)) ≈ᵣ
      realAdd (realAdd (realMul a c) (realMul a (realMul d s2)))
              (realAdd (realMul (realMul b s2) c) (realMul (realMul b s2) (realMul d s2))) :=
    realEquiv_trans
      (realRight_distrib a (realMul b s2) (realAdd c (realMul d s2)))
      (realAdd_congr (realLeft_distrib a c (realMul d s2))
                     (realLeft_distrib (realMul b s2) c (realMul d s2)))
  have ht2 : realMul a (realMul d s2) ≈ᵣ realMul (realMul a d) s2 :=
    realEquiv_symm (realMul_assoc a d s2)
  have ht3 : realMul (realMul b s2) c ≈ᵣ realMul (realMul b c) s2 :=
    realEquiv_trans (realMul_assoc b s2 c)
      (realEquiv_trans (realMul_congr (realEquiv_refl b) (realMul_comm s2 c))
        (realEquiv_symm (realMul_assoc b c s2)))
  have ht4 : realMul (realMul b s2) (realMul d s2) ≈ᵣ
      realMul (realOfRat (2 : FieldLeanRat)) (realMul b d) :=
    realEquiv_trans (ce_realMul_rearr4 b s2 d s2)
      (realEquiv_trans (realMul_congr (realEquiv_refl (realMul b d)) (realSqrt_mul_self (realOfRat 2) h2nn))
        (realMul_comm (realMul b d) (realOfRat 2)))
  have hrhs_terms := realAdd_congr
    (realAdd_congr (realEquiv_refl (realMul a c)) ht2)
    (realAdd_congr ht3 ht4)
  have hrhs_rearr := realEquiv_trans
    (realAdd_congr (realEquiv_refl (realAdd (realMul a c) (realMul (realMul a d) s2)))
      (realAdd_comm (realMul (realMul b c) s2) (realMul (realOfRat (2 : FieldLeanRat)) (realMul b d))))
    (realEquiv_refl _)
  have hrhs := realEquiv_trans hrhs_exp (realEquiv_trans hrhs_terms hrhs_rearr)
  exact realEquiv_trans hlhs (realEquiv_symm hrhs)

/-- `quadExtSqrt2ToReal` preserves `0`, `1`, addition, and multiplication up to
    `CauchyReal` setoid equivalence `≈ᵣ`. -/
theorem quadExtSqrt2ToReal_hom :
    quadExtSqrt2ToReal ⟨0, 0⟩ ≈ᵣ realZero ∧
    quadExtSqrt2ToReal ⟨1, 0⟩ ≈ᵣ realOne ∧
    (∀ z w : QuadExt FieldLeanRat (2 : FieldLeanRat),
      quadExtSqrt2ToReal ⟨z.re + w.re, z.im + w.im⟩ ≈ᵣ
        realAdd (quadExtSqrt2ToReal z) (quadExtSqrt2ToReal w)) ∧
    (∀ z w : QuadExt FieldLeanRat (2 : FieldLeanRat),
      quadExtSqrt2ToReal (z * w) ≈ᵣ
        realMul (quadExtSqrt2ToReal z) (quadExtSqrt2ToReal w)) := by
  let h2nn : realZero ≤ᵣ realOfRat (2 : FieldLeanRat) :=
    (realOfRat_le_iff 0 2).mpr (Or.inl (by change Int.lt (0 * 1) (2 * 1); exact Int.NonNeg.mk 1))
  let s2 := realSqrt (realOfRat (2 : FieldLeanRat)) h2nn
  refine ⟨?_, ?_, ?_, quadExtSqrt2ToReal_mul⟩
  · change realAdd (realOfRat 0) (realMul (realOfRat 0) s2) ≈ᵣ realZero
    have h0 : realMul (realOfRat 0) s2 ≈ᵣ realZero := fun k => ⟨0, fun n _ => by
      change ratAbs (0 * s2.seq n - 0) ≤ invSucc k
      rw [zero_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
    exact realEquiv_trans (realAdd_congr (realEquiv_refl _) h0) (realZero_add _)
  · change realAdd (realOfRat 1) (realMul (realOfRat 0) s2) ≈ᵣ realOne
    have h0 : realMul (realOfRat 0) s2 ≈ᵣ realZero := fun k => ⟨0, fun n _ => by
      change ratAbs (0 * s2.seq n - 0) ≤ invSucc k
      rw [zero_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
    exact realEquiv_trans (realAdd_congr (realEquiv_refl _) h0) (realAdd_zero _)
  · intro z w
    have hre := ratToRealSetoidHom_add z.re w.re
    have him := realEquiv_trans
      (realMul_congr (ratToRealSetoidHom_add z.im w.im) (realEquiv_refl s2))
      (realRight_distrib (realOfRat z.im) (realOfRat w.im) s2)
    have hsum := realAdd_congr hre him
    have hrearr := ce_realAdd_rearr4
      (realOfRat z.re) (realOfRat w.re)
      (realMul (realOfRat z.im) s2) (realMul (realOfRat w.im) s2)
    exact realEquiv_trans hsum hrearr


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

/-- Lift `OrderedFieldHomUniv F₁ F₂` to `Categorical.lean`'s `m177_OrdFieldHom F₁ F₂`. -/
def toM177OrdFieldHom {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : OrderedFieldHomUniv F₁ F₂) : m177_OrdFieldHom F₁ F₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul
  map_lt := f.map_lt

/-- Convert `Categorical.lean`'s `m177_OrdFieldHom F₁ F₂` to `OrderedFieldHomUniv F₁ F₂`. -/
def ofM177OrdFieldHom {F₁ F₂ : Type u} [OrderedField F₁] [OrderedField F₂]
    (f : m177_OrdFieldHom F₁ F₂) : OrderedFieldHomUniv F₁ F₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul
  map_lt := f.map_lt

theorem ofM177OrdFieldHom_toM177OrdFieldHom {F₁ F₂ : Type u}
    [OrderedField F₁] [OrderedField F₂] (f : OrderedFieldHomUniv F₁ F₂) :
    ofM177OrdFieldHom (toM177OrdFieldHom f) = f := by
  cases f; rfl

theorem toM177OrdFieldHom_ofM177OrdFieldHom {F₁ F₂ : Type u}
    [OrderedField F₁] [OrderedField F₂] (f : m177_OrdFieldHom F₁ F₂) :
    toM177OrdFieldHom (ofM177OrdFieldHom f) = f := by
  cases f; rfl

/-- Lift `NonOrderedFieldHomUniv K₁ K₂` to `Categorical.lean`'s `m177_FieldHom K₁ K₂`. -/
def toM177FieldHom {K₁ : Type u} [NonOrderedField K₁]
    {K₂ : Type v} [NonOrderedField K₂]
    (f : NonOrderedFieldHomUniv K₁ K₂) : m177_FieldHom K₁ K₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

/-- Convert `Categorical.lean`'s `m177_FieldHom K₁ K₂` to `NonOrderedFieldHomUniv K₁ K₂`. -/
def ofM177FieldHom {K₁ : Type u} [NonOrderedField K₁]
    {K₂ : Type v} [NonOrderedField K₂]
    (f : m177_FieldHom K₁ K₂) : NonOrderedFieldHomUniv K₁ K₂ where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

theorem ofM177FieldHom_toM177FieldHom {K₁ : Type u} [NonOrderedField K₁]
    {K₂ : Type v} [NonOrderedField K₂] (f : NonOrderedFieldHomUniv K₁ K₂) :
    ofM177FieldHom (toM177FieldHom f) = f := by
  cases f; rfl

theorem toM177FieldHom_ofM177FieldHom {K₁ : Type u} [NonOrderedField K₁]
    {K₂ : Type v} [NonOrderedField K₂] (f : m177_FieldHom K₁ K₂) :
    toM177FieldHom (ofM177FieldHom f) = f := by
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

end AxiomaticCircuits
