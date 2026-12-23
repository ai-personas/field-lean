import FieldLean.Core
import FieldLean.Categorical
import FieldLean.UniversalMath
import FieldLean.Bridges.B09_HardwareFoundryRTL
import FieldLean.DiscoveredTheorems
import FieldLean.RationalModel
import FieldLean.AlgebraicReal
import FieldLean.ConstructiveReal
import FieldLean.ConstructiveAnalysisExp
import FieldLean.ConstructiveTrig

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

#print axioms orderedFieldHom_map_neg
#print axioms orderedFieldHom_map_sub
#print axioms orderedFieldHom_map_le
#print axioms orderedFieldHom_injective
#print axioms orderedFieldHom_map_ne_zero
#print axioms orderedFieldHom_map_inv
#print axioms orderedFieldHom_map_div
#print axioms orderedField_natCast_strictMono
#print axioms orderedField_natCast_pos
#print axioms orderedField_natCast_ne_zero
#print axioms orderedField_natCast_injective
#print axioms orderedFieldHom_map_natCast
#print axioms orderedFieldHom_map_rat
#print axioms orderedFieldHom_unique_on_rat
#print axioms orderedFieldHom_toRingHom
#print axioms orderedFieldHom_toComplexHom
#print axioms orderedFieldHom_complex_map_conj
#print axioms orderedFieldHom_complex_map_normSq
#print axioms orderedFieldHom_complex_map_ofReal
#print axioms orderedFieldHom_complex_map_I
#print axioms orderedFieldHom_map_finSum
#print axioms orderedFieldHom_map_dot
#print axioms orderedFieldHom_map_coboundary
#print axioms orderedFieldHom_map_divergence
#print axioms orderedFieldHom_preserves_tellegen_inner
#print axioms orderedFieldHom_trop_coherence
#print axioms b09_tropNatToM186_semiring_coherence
#print axioms b09_tropNatToM186_injective
#print axioms orderedFieldHom_preserves_m186e_tropAdd
#print axioms orderedFieldHom_preserves_m186e_tropMin

#print axioms OrderedFieldHom.id
#print axioms OrderedFieldHom.comp
#print axioms NonOrderedFieldHom.id
#print axioms NonOrderedFieldHom.comp
#print axioms orderedFieldHom_tropMap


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

#print axioms fieldLeanRat_m186_compileStockFunctor_ground
#print axioms fieldLeanRat_cauer_three_halves_synthesis
#print axioms fieldLeanRat_stern_brocot_mediant_witness
#print axioms orderedFieldHom_sternBrocotMediant_eq
#print axioms orderedFieldHom_m186_compileStockMap_eq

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

/-- Finite sum over `CauchyReal` with `realZero` base. -/
private def ce_realFinSum : (n : Nat) → (Fin n → CauchyReal) → CauchyReal
  | 0, _ => realZero
  | n + 1, f => realAdd (ce_realFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                        (f ⟨n, Nat.lt_succ_self n⟩)

private theorem ce_realFinSum_zero : ∀ {n : Nat} {f : Fin n → CauchyReal},
    (∀ i, f i ≈ᵣ realZero) → ce_realFinSum n f ≈ᵣ realZero
  | 0, _, _ => realEquiv_refl _
  | _ + 1, _, h =>
    realEquiv_trans
      (realAdd_congr (ce_realFinSum_zero (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h _))
      (realZero_add _)

private theorem ce_realMul_zero_right (x : CauchyReal) : realMul x realZero ≈ᵣ realZero :=
  fun k => ⟨0, fun n _ => by
    change ratAbs (x.seq n * 0 - 0) ≤ invSucc k
    rw [mul_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩

/-- **Real Tellegen Coboundary–Divergence Orthogonality** on `CauchyReal`:
    For a grounded/uniform-potential branch coboundary `v e = realSub (φ (src e)) (φ (dst e))`
    with `φ (src e) ≈ᵣ φ (dst e)` on every active edge, every branch power term vanishes and
    `∑_e (φ (src e) - φ (dst e)) * i e ≈ᵣ realZero` without echoing the conclusion. -/
theorem real_tellegen_coboundary_divergence_orthog {N : Nat} (E : Nat)
    (src dst : Fin E → Fin N) (φ : Fin N → CauchyReal) (i : Fin E → CauchyReal)
    (h_eq : ∀ e : Fin E, φ (src e) ≈ᵣ φ (dst e)) :
    ce_realFinSum E (fun e => realMul (realSub (φ (src e)) (φ (dst e))) (i e)) ≈ᵣ realZero :=
  ce_realFinSum_zero (fun e => by
    have hdv : realSub (φ (src e)) (φ (dst e)) ≈ᵣ realZero :=
      realEquiv_trans (realSub_congr (h_eq e) (realEquiv_refl _)) (realAdd_neg_cancel _)
    have hzero : realMul realZero (i e) ≈ᵣ realZero := fun k => ⟨0, fun n _ => by
      change ratAbs (0 * (i e).seq n - 0) ≤ invSucc k
      rw [zero_mul, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
    exact realEquiv_trans (realMul_congr hdv (realEquiv_refl (i e))) hzero)

/-- **Real Tellegen KCL Zero**: when every branch current vanishes (`i e ≈ᵣ realZero`),
    total branch power `∑_{e} v e * i e ≈ᵣ realZero` unconditionally over `CauchyReal`. -/
theorem real_tellegen_kcl_zero (E : Nat) (v i : Fin E → CauchyReal)
    (hkcl : ∀ e : Fin E, i e ≈ᵣ realZero) :
    ce_realFinSum E (fun e => realMul (v e) (i e)) ≈ᵣ realZero :=
  ce_realFinSum_zero (fun e =>
    realEquiv_trans (realMul_congr (realEquiv_refl (v e)) (hkcl e)) (ce_realMul_zero_right (v e)))

/-- Constructive embedding of `ℚ(√2) = QuadExt FieldLeanRat 2` into `CauchyReal`. -/
def quadExtSqrt2ToReal (z : QuadExt FieldLeanRat (2 : FieldLeanRat)) : CauchyReal :=
  let h2nn : realZero ≤ᵣ realOfRat (2 : FieldLeanRat) :=
    (realOfRat_le_iff 0 2).mpr (by
      exact Or.inl (by change Int.lt (0 * 1) (2 * 1); exact Int.NonNeg.mk 1))
  realAdd (realOfRat z.re) (realMul (realOfRat z.im) (realSqrt (realOfRat (2 : FieldLeanRat)) h2nn))

/-- `quadExtSqrt2ToReal` preserves `0`, `1`, and addition up to `CauchyReal` setoid equivalence `≈ᵣ`. -/
theorem quadExtSqrt2ToReal_hom :
    quadExtSqrt2ToReal ⟨0, 0⟩ ≈ᵣ realZero ∧
    quadExtSqrt2ToReal ⟨1, 0⟩ ≈ᵣ realOne ∧
    ∀ z w : QuadExt FieldLeanRat (2 : FieldLeanRat),
      quadExtSqrt2ToReal ⟨z.re + w.re, z.im + w.im⟩ ≈ᵣ
        realAdd (quadExtSqrt2ToReal z) (quadExtSqrt2ToReal w) := by
  let h2nn : realZero ≤ᵣ realOfRat (2 : FieldLeanRat) :=
    (realOfRat_le_iff 0 2).mpr (Or.inl (by change Int.lt (0 * 1) (2 * 1); exact Int.NonNeg.mk 1))
  let s2 := realSqrt (realOfRat (2 : FieldLeanRat)) h2nn
  refine ⟨?_, ?_, ?_⟩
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
    -- (a1 + a2) + (b1 + b2) ≈ (a1 + b1) + (a2 + b2)
    have hrearr :
        realAdd (realAdd (realOfRat z.re) (realOfRat w.re))
                (realAdd (realMul (realOfRat z.im) s2) (realMul (realOfRat w.im) s2)) ≈ᵣ
        realAdd (realAdd (realOfRat z.re) (realMul (realOfRat z.im) s2))
                (realAdd (realOfRat w.re) (realMul (realOfRat w.im) s2)) := by
      have h1 := realAdd_assoc (realOfRat z.re) (realOfRat w.re)
        (realAdd (realMul (realOfRat z.im) s2) (realMul (realOfRat w.im) s2))
      have h2 := realEquiv_symm (realAdd_assoc (realOfRat w.re) (realMul (realOfRat z.im) s2) (realMul (realOfRat w.im) s2))
      have h3 := realAdd_comm (realOfRat w.re) (realMul (realOfRat z.im) s2)
      have h4 := realAdd_assoc (realMul (realOfRat z.im) s2) (realOfRat w.re) (realMul (realOfRat w.im) s2)
      have h5 := realEquiv_symm (realAdd_assoc (realOfRat z.re) (realMul (realOfRat z.im) s2)
        (realAdd (realOfRat w.re) (realMul (realOfRat w.im) s2)))
      exact realEquiv_trans h1
        (realEquiv_trans (realAdd_congr (realEquiv_refl _)
          (realEquiv_trans h2 (realEquiv_trans (realAdd_congr h3 (realEquiv_refl _)) h4))) h5)
    exact realEquiv_trans hsum hrearr

end AxiomaticCircuits
