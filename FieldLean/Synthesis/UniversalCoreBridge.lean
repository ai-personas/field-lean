import FieldLean.Core.DiracSheafTheory
import FieldLean.Synthesis.ContinuumEquivalence
import FieldLean.Analysis.RiemannIntegralFTC

set_option autoImplicit false

/-!
# FieldLean.Synthesis.UniversalCoreBridge — Universal Core ↔ Codebase Synthesis & Maslov Dequantization

Connects the zero-axiom `FieldLean.Core` Meta-Kernel, Stratified Partial-Horn Setoid Theory Lattice,
and System-Generating Functors (`0` axioms, `0` `simp`, `0` `funext`) directly to all discrete,
quotient, finite-field, hypercomplex, dyadic, tropical, categorical, and constructive continuum
(`CauchyReal`) systems across `FieldLean`:

1. **Legacy Algebraic & Categorical Class Bridges (`FieldLean` ↔ `FieldLean.Core`)**:
   - `UnivSemiringCore` / `UnivSemiringHom` ↔ `USetoidSemiring` / `USemiringHom`
   - `smc_CommRingCore` ↔ `USetoidCommRing`
   - `NonOrderedField` (`[DecidableEq K]`) / `NonOrderedFieldHom` → `UHeytingField` / `UHeytingFieldHom`
   - `OrderedField` (`[DecidableRel (<)]`) / `OrderedFieldHom` → `USetoidOrderedField` / `UOrderedFieldHom`
   - `smc_ECategory` / `smc_EFunctor` ↔ `UCategory` / `UFunctor`
2. **Rule-5 Constructive `SetoidIso` Equivalence Bridges**:
   - `UGrothIntSetoid ≅ ZPairSetoid` (`UGrothInt ≅ ZPair ≅ Int`)
   - `UTropSetoid (DiscreteSetoid Nat) ≅ DiscreteSetoid TropNat` + `USemiringHom`
   - `UZModSetoid 5 ≅ DiscreteSetoid GF5` (`UGF5 ≅ GF5`) + `URingHom`
   - `UComplexSetoid (DiscreteSetoid F) ≅ DiscreteSetoid (ComplexExt F)` + `URingHom`
3. **Bishop–Bridges Continuum `CauchyReal` & Continuum Complex Field `ℂ = UComplex CauchyReal`**:
   - Direct zero-axiom `Type 0` modulus-extracted positivity/order transport (`uRealPos_congr_type`,
     `uRealLt_cotrans_type`, `uRealLe_iff_not_lt`, `uRealApart_tight`), making `CauchyReal` itself
     instantiate `UHeytingField`, `USetoidOrderedField`, and `UCauchyCompleteField`!
   - Full continuum complex field `uContinuumComplexField : UHeytingField (UComplexSetoid uCauchyRealSetoid)`
     with faithful `ℝ ↪ ℂ` `UHeytingFieldHom` and order-`k` continuum complex Weil jets `ℂ[ε]/(ε^(k+1))`!
   - **Rule-3 `UniformCompletionBridge`**: `FieldLeanRat ↪ CauchyReal` (`uRatToCauchyRealCompletionBridge`).
4. **Fast Dyadic Real Completion `UDyadicReal` & Rule-5 `SetoidIso` (`UDyadicRealSetoid ≅ uCauchyRealSetoid`)**:
   - Binary mantissa-exponent Cauchy completion over `UDyadicFrac` (`ℤ[1/2]`) using zero-axiom `uDiv`/`uMod`
     with constructive bidirectional `SetoidIso` to `CauchyReal`.
5. **Constructive Continuum Maslov Dequantization (`CauchyReal → UTropical CauchyReal`)**:
   - Continuum Log-Sum-Exp `uMaslovAdd ε hε a b = -ε · ln(exp(-a/ε) + exp(-b/ε))` with machine-checked
     congruence, commutativity, associativity, `+`-distributivity, and uniform sandwich convergence
     `min(a, b) - ε · ln 2 ≤ᵣ uMaslovAdd ε hε a b ≤ᵣ min(a, b)` for all `ε > 0`!
-/

namespace AxiomaticCircuits

open FieldLean.Core

universe u v u1 v1 u2 v2

/-! ## 1. Algebraic & Categorical Class Bridges (`FieldLean` ↔ `FieldLean.Core`) -/

/-- Lift any `UnivSemiringCore S` onto `USetoidSemiring (DiscreteSetoid S)`. -/
def univSemiringCoreToUSemiring {S : Type u} (C : UnivSemiringCore S) :
    USetoidSemiring (DiscreteSetoid S) where
  zero          := C.zero
  one           := C.one
  add           := C.add
  mul           := C.mul
  add_congr     := fun hx hy => by rw [hx, hy]
  mul_congr     := fun hx hy => by rw [hx, hy]
  add_assoc     := C.add_assoc
  add_comm      := C.add_comm
  zero_add      := C.zero_add
  add_zero      := C.add_zero
  mul_assoc     := C.mul_assoc
  one_mul       := C.one_mul
  mul_one       := C.mul_one
  zero_mul      := C.zero_mul
  mul_zero      := C.mul_zero
  left_distrib  := C.left_distrib
  right_distrib := C.right_distrib

/-- Round-trip bridge between `UnivSemiringHom` and `FieldLean.Core.USemiringHom`. -/
def univSemiringHomToUSemiringHom {S1 : Type u1} {S2 : Type u2}
    {C1 : UnivSemiringCore S1} {C2 : UnivSemiringCore S2}
    (φ : UnivSemiringHom C1 C2) :
    USemiringHom (univSemiringCoreToUSemiring C1) (univSemiringCoreToUSemiring C2) where
  map      := { toFun := φ.toFun, congr := fun h => congrArg φ.toFun h }
  map_zero := φ.map_zero
  map_one  := φ.map_one
  map_add  := φ.map_add
  map_mul  := φ.map_mul

def uSemiringHomToUnivSemiringHom {S1 : Type u1} {S2 : Type u2}
    {C1 : UnivSemiringCore S1} {C2 : UnivSemiringCore S2}
    (φ : USemiringHom (univSemiringCoreToUSemiring C1) (univSemiringCoreToUSemiring C2)) :
    UnivSemiringHom C1 C2 where
  toFun    := φ.map.toFun
  map_zero := φ.map_zero
  map_one  := φ.map_one
  map_add  := φ.map_add
  map_mul  := φ.map_mul

/-- Lift any `smc_CommRingCore R` onto `USetoidCommRing (DiscreteSetoid R)`. -/
def commRingCoreToUCommRing {R : Type u} (C : smc_CommRingCore R) :
    USetoidCommRing (DiscreteSetoid R) where
  toUSetoidSemiring := univSemiringCoreToUSemiring (univCommRingToSemiring C)
  neg               := C.neg
  sub               := C.sub
  neg_congr         := fun h => congrArg C.neg h
  sub_def           := C.sub_def
  neg_add_cancel    := C.neg_add_cancel
  add_neg_cancel    := C.add_neg_cancel
  mul_comm          := C.mul_comm

/-- Lift any `[NonOrderedField K]` onto `USetoidCommRing (DiscreteSetoid K)`. -/
def nonOrderedFieldToUCommRing (K : Type u) [NonOrderedField K] :
    USetoidCommRing (DiscreteSetoid K) :=
  commRingCoreToUCommRing (univNoFToCommRingCore K)

/-- Lift any `[OrderedField F]` onto `USetoidCommRing (DiscreteSetoid F)`. -/
def orderedFieldToUCommRing (F : Type u) [OrderedField F] :
    USetoidCommRing (DiscreteSetoid F) :=
  commRingCoreToUCommRing (univOrderedCommRingCore F)

/-- Lift any `[NonOrderedField K]` with `[DecidableEq K]` onto `UHeytingField (DiscreteSetoid K)`. -/
def decNonOrderedFieldToUHeytingField (K : Type u) [NonOrderedField K] [DecidableEq K] :
    UHeytingField.{u, 0} (DiscreteSetoid K) where
  toUSetoidCommRing  := nonOrderedFieldToUCommRing K
  apartZero          := fun x => PLift (x ≠ 0)
  apart_congr        := fun hxy hx => ⟨fun hy0 => hx.down (hxy.trans hy0)⟩
  inv                := fun x _ => NonOrderedField.inv x
  inv_congr          := fun _ _ hxy => congrArg NonOrderedField.inv hxy
  one_apartZero      := ⟨fun h10 => NonOrderedField.zero_ne_one h10.symm⟩
  zero_not_equiv_one := NonOrderedField.zero_ne_one
  mul_inv_cancel     := fun _ hx => NonOrderedField.mul_inv_cancel hx.down
  apart_sum          := fun x y hxy =>
    match decEq x 0 with
    | isTrue hx0  => .inr ⟨fun hy0 => hxy.down (by
        show x + y = 0
        rw [hx0, hy0]
        exact NonOrderedField.add_zero (0 : K))⟩
    | isFalse hxn => .inl ⟨hxn⟩
  apart_tight        := fun x y hnot =>
    match decEq x y with
    | isTrue hxy => hxy
    | isFalse hne =>
      False.elim (hnot ⟨fun hsub0 =>
        hne (by
          have hsub0' : x - y = 0 := hsub0
          have h1 : (x - y) + y = (0 : K) + y := congrArg (· + y) hsub0'
          rw [NonOrderedField.sub_def, NonOrderedField.add_assoc,
              NonOrderedField.neg_add_cancel, NonOrderedField.add_zero] at h1
          have h0y : (0 : K) + y = y := NonOrderedField.zero_add y
          rw [h0y] at h1
          exact h1)⟩)

/-- Lift any injective `NonOrderedFieldHom` between `[DecidableEq]` fields to `UHeytingFieldHom`. -/
def nonOrderedFieldHomToURingHom {K1 : Type u} {K2 : Type v}
    [NonOrderedField K1] [NonOrderedField K2]
    (φ : NonOrderedFieldHomUniv K1 K2) :
    URingHom (nonOrderedFieldToUCommRing K1) (nonOrderedFieldToUCommRing K2) where
  map      := { toFun := φ.toFun, congr := fun h => congrArg φ.toFun h }
  map_zero := φ.map_zero
  map_one  := φ.map_one
  map_add  := φ.map_add
  map_mul  := φ.map_mul

/-- Lift any `[OrderedField F]` with decidable `<` onto `USetoidOrderedField (DiscreteSetoid F)`. -/
def decOrderedFieldToUSetoidOrderedField (F : Type u) [OrderedField F]
    [instLt : DecidableRel (fun a b : F => a < b)] :
    USetoidOrderedField.{u, 0} (DiscreteSetoid F) where
  toUSetoidCommRing := orderedFieldToUCommRing F
  apartZero := fun x => PLift (x ≠ 0)
  apart_congr := fun hxy hx => ⟨fun hy0 => hx.down (hxy.trans hy0)⟩
  inv := fun x _ => OrderedField.inv x
  inv_congr := fun _ _ hxy => congrArg OrderedField.inv hxy
  one_apartZero := ⟨ne_of_gt OrderedField.zero_lt_one⟩
  zero_not_equiv_one := fun h => ne_of_gt OrderedField.zero_lt_one h.symm
  mul_inv_cancel := fun _ hx => OrderedField.mul_inv_cancel hx.down
  apart_sum := fun x y hxy =>
    match instLt 0 x with
    | isTrue hpos => .inl ⟨ne_of_gt hpos⟩
    | isFalse hn1 =>
      match instLt x 0 with
      | isTrue hneg => .inl ⟨fun hx0 => OrderedField.lt_irrefl (0 : F) (hx0 ▸ hneg)⟩
      | isFalse hn2 =>
        have hx0 : x = 0 :=
          match OrderedField.lt_trichotomy 0 x with
          | .inl hp => False.elim (hn1 hp)
          | .inr (.inl h0) => h0.symm
          | .inr (.inr hn) => False.elim (hn2 hn)
        .inr ⟨fun hy0 => hxy.down (by show x + y = 0; rw [hx0, hy0, add_zero])⟩
  apart_tight := fun x y hnot =>
    match OrderedField.lt_trichotomy x y with
    | .inr (.inl hxy) => hxy
    | .inl hlt =>
      False.elim (hnot ⟨fun hsub0 =>
        have hsub0' : x - y = 0 := hsub0
        have h1 : x - y < y - y := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_comm x (-y), add_comm y (-y)]
          exact OrderedField.add_lt_add_left hlt (-y)
        by rw [hsub0', sub_self] at h1; exact OrderedField.lt_irrefl (0 : F) h1⟩)
    | .inr (.inr hgt) =>
      False.elim (hnot ⟨fun hsub0 =>
        have hsub0' : x - y = 0 := hsub0
        have h1 : y - y < x - y := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_comm y (-y), add_comm x (-y)]
          exact OrderedField.add_lt_add_left hgt (-y)
        by rw [hsub0', sub_self] at h1; exact OrderedField.lt_irrefl (0 : F) h1⟩)
  lt := fun x y => PLift (x < y)
  le := fun x y => x ≤ y
  lt_congr := fun hx hy h => ⟨by rw [← hx, ← hy]; exact h.down⟩
  zero_lt_one := ⟨OrderedField.zero_lt_one⟩
  lt_irrefl := fun x h => OrderedField.lt_irrefl x h.down
  lt_trans := fun h1 h2 => ⟨OrderedField.lt_trans h1.down h2.down⟩
  lt_cotrans := fun {x y} hxy z =>
    match instLt x z with
    | isTrue hxz => .inl ⟨hxz⟩
    | isFalse hnxz =>
      have hzx : z ≤ x :=
        match OrderedField.lt_trichotomy x z with
        | .inl h => False.elim (hnxz h)
        | .inr (.inl heq) => heq ▸ le_refl x
        | .inr (.inr hgt) => le_of_lt hgt
      .inr ⟨match (le_iff_lt_or_eq z x).mp hzx with
            | .inl hlt => OrderedField.lt_trans hlt hxy.down
            | .inr heq => heq.symm ▸ hxy.down⟩
  le_iff_not_lt := fun x y =>
    ⟨fun hxy hyx =>
      match (le_iff_lt_or_eq x y).mp hxy with
      | .inl hlt => OrderedField.lt_irrefl x (OrderedField.lt_trans hlt hyx.down)
      | .inr heq => OrderedField.lt_irrefl x (heq ▸ hyx.down),
     fun hnot =>
      match OrderedField.lt_trichotomy x y with
      | .inl hlt => le_of_lt hlt
      | .inr (.inl heq) => heq ▸ le_refl x
      | .inr (.inr hgt) => False.elim (hnot ⟨hgt⟩)⟩
  add_lt_add_left := fun h c => ⟨OrderedField.add_lt_add_left h.down c⟩
  mul_pos := fun hx hy => ⟨OrderedField.mul_pos hx.down hy.down⟩
  apart_of_pos := fun hx => ⟨ne_of_gt hx.down⟩
  apart_of_neg := fun {x} hx => ⟨fun h0 => by
    have hlt : x < 0 := hx.down
    rw [h0] at hlt
    exact OrderedField.lt_irrefl (0 : F) hlt⟩
  apart_to_sign := fun {x} hx =>
    match instLt 0 x with
    | isTrue hp => .inl ⟨hp⟩
    | isFalse hnp =>
      match instLt x 0 with
      | isTrue hn => .inr ⟨hn⟩
      | isFalse hnn =>
        False.elim (hx.down
          (match OrderedField.lt_trichotomy 0 x with
           | .inl hp => False.elim (hnp hp)
           | .inr (.inl h0) => h0.symm
           | .inr (.inr hn) => False.elim (hnn hn)))

/-- Concrete `USetoidOrderedField` instance on `FieldLeanRat` (`ℚ`). -/
def uRatSetoidOrderedField : USetoidOrderedField.{0, 0} (DiscreteSetoid FieldLeanRat) :=
  @decOrderedFieldToUSetoidOrderedField FieldLeanRat inferInstance instDecidableLtFieldLeanRat

/-- Lift any `OrderedFieldHomUniv` between decidably-ordered fields to `UOrderedFieldHom`. -/
def orderedFieldHomToUOrderedFieldHom {F1 : Type u} {F2 : Type v}
    [OrderedField F1] [OrderedField F2]
    [DecidableRel (fun a b : F1 => a < b)]
    [DecidableRel (fun a b : F2 => a < b)]
    (φ : OrderedFieldHomUniv F1 F2) :
    UOrderedFieldHom (decOrderedFieldToUSetoidOrderedField F1)
                     (decOrderedFieldToUSetoidOrderedField F2) where
  fieldHom :=
    { ringHom :=
        { map := { toFun := φ.toFun, congr := fun h => congrArg φ.toFun h }
          map_zero := φ.map_zero
          map_one  := φ.map_one
          map_add  := φ.map_add
          map_mul  := φ.map_mul }
      mapApartZero := fun {x} hx =>
        ⟨fun hfx0 =>
          have hfx0' : φ.toFun x = 0 := hfx0
          hx.down
            (match OrderedField.lt_trichotomy x 0 with
             | .inr (.inl h0) => h0
             | .inl hlt =>
               have h1 := φ.map_lt hlt
               by rw [hfx0', φ.map_zero] at h1; exact False.elim (OrderedField.lt_irrefl _ h1)
             | .inr (.inr hgt) =>
               have h1 := φ.map_lt hgt
               by rw [hfx0', φ.map_zero] at h1; exact False.elim (OrderedField.lt_irrefl _ h1))⟩ }
  mapLt := fun h => ⟨φ.map_lt h.down⟩
  mapLe := fun {x y} h => by
    show φ.toFun x ≤ φ.toFun y
    exact match (le_iff_lt_or_eq x y).mp h with
      | .inl hlt => le_of_lt (φ.map_lt hlt)
      | .inr heq => by rw [heq]; exact le_refl (φ.toFun y)

/-- Round-trip bridge between `smc_ECategory` / `smc_EFunctor` and `FieldLean.Core.UCategory` / `UFunctor`. -/
def eCategoryToUCategory {Obj : Type u} (C : smc_ECategory.{u, v} Obj) :
    UCategory.{u, v} Obj where
  Hom         := C.Hom
  equiv       := C.equiv
  id          := C.id
  comp        := C.comp
  equiv_refl  := C.equiv_refl
  equiv_symm  := C.equiv_symm
  equiv_trans := C.equiv_trans
  comp_congr  := C.comp_congr
  id_comp     := C.id_comp
  comp_id     := C.comp_id
  assoc       := C.assoc

def uCategoryToECategory {Obj : Type u} (C : UCategory.{u, v} Obj) :
    smc_ECategory.{u, v} Obj where
  Hom         := C.Hom
  equiv       := C.equiv
  id          := C.id
  comp        := C.comp
  equiv_refl  := C.equiv_refl
  equiv_symm  := C.equiv_symm
  equiv_trans := C.equiv_trans
  comp_congr  := C.comp_congr
  id_comp     := C.id_comp
  comp_id     := C.comp_id
  assoc       := C.assoc

def eFunctorToUFunctor {ObjC : Type u1} {ObjD : Type u2}
    {C : smc_ECategory.{u1, v1} ObjC} {D : smc_ECategory.{u2, v2} ObjD}
    (F : smc_EFunctor C D) :
    UFunctor (eCategoryToUCategory C) (eCategoryToUCategory D) where
  obj       := F.obj
  map       := F.map
  map_congr := F.map_congr
  map_id    := F.map_id
  map_comp  := F.map_comp

def uFunctorToEFunctor {ObjC : Type u1} {ObjD : Type u2}
    {C : smc_ECategory.{u1, v1} ObjC} {D : smc_ECategory.{u2, v2} ObjD}
    (F : UFunctor (eCategoryToUCategory C) (eCategoryToUCategory D)) :
    smc_EFunctor C D where
  obj       := F.obj
  map       := F.map
  map_congr := F.map_congr
  map_id    := F.map_id
  map_comp  := F.map_comp

/-! ## 2. Rule-5 `SetoidIso` Equivalence Bridges Across Discrete, Finite-Field, Tropical & Complex Systems -/

/-- `ZPair` equipped with its zero-axiom Setoid equivalence `zPairEquiv`. -/
def uZPairSetoid : SetoidCarrier.{0} where
  Carrier := ZPair
  equiv   := zPairEquiv
  refl    := univ_zpair_setoid_group_laws.1
  symm    := univ_zpair_setoid_group_laws.2.1
  trans   := univ_zpair_setoid_group_laws.2.2.1

/-- **Rule-5 `SetoidIso` (`UGrothIntSetoid ≅ uZPairSetoid`)**:
    Connects `FieldLean.Core.UGrothInt` (`𝒢(ℕ)`) bijectively with `ZPair` (`0` axioms). -/
def uGrothIntIsoZPair : SetoidIso UGrothIntSetoid uZPairSetoid where
  fwd :=
    { toFun := fun z => ⟨z.pos, z.neg⟩
      congr := fun {x y} h => by
        have hadd : ∀ a b : Nat, uNatAdd a b = a + b := fun a b => by
          induction a with
          | zero => exact (uNat_zero_add b).symm
          | succ a ih =>
            show uNatAdd a b + 1 = (a + 1) + b
            rw [ih, uNat_succ_add a b]
        show uNatAdd x.pos y.neg = uNatAdd y.pos x.neg
        rw [hadd x.pos y.neg, hadd y.pos x.neg]
        exact h }
  bwd :=
    { toFun := fun z => ⟨z.pos, z.neg⟩
      congr := fun {x y} h => by
        have hadd : ∀ a b : Nat, uNatAdd a b = a + b := fun a b => by
          induction a with
          | zero => exact (uNat_zero_add b).symm
          | succ a ih =>
            show uNatAdd a b + 1 = (a + 1) + b
            rw [ih, uNat_succ_add a b]
        show x.pos + y.neg = y.pos + x.neg
        rw [← hadd x.pos y.neg, ← hadd y.pos x.neg]
        exact h }
  left_inv  := fun x => UGrothIntSetoid.refl x
  right_inv := fun y => uZPairSetoid.refl y

/-- **Rule-5 `SetoidIso` & `USemiringHom` (`UTropSetoid (DiscreteSetoid Nat) ≅ DiscreteSetoid TropNat`)**! -/
def uTropNatIsoTropNat :
    SetoidIso (UTropSetoid (DiscreteSetoid Nat)) (DiscreteSetoid TropNat) where
  fwd :=
    { toFun := fun x => match x with | .inf => .inf | .fin n => .fin n
      congr := fun {x y} h =>
        match x, y with
        | .inf, .inf     => rfl
        | .fin _, .fin _ => congrArg TropNat.fin h
        | .inf, .fin _   => nomatch h
        | .fin _, .inf   => nomatch h }
  bwd :=
    { toFun := fun y => match y with | .inf => .inf | .fin n => .fin n
      congr := fun {x y} h => by rw [h]; exact (UTropSetoid (DiscreteSetoid Nat)).refl _ }
  left_inv  := fun x => match x with | .inf => trivial | .fin _ => rfl
  right_inv := fun y => match y with | .inf => rfl | .fin _ => rfl

def uTropNatToLegacySemiringHom :
    USemiringHom UTropNatIdempSemiring.toUSetoidSemiring
                 (univSemiringCoreToUSemiring univTropNatSemiring) where
  map      := uTropNatIsoTropNat.fwd
  map_zero := rfl
  map_one  := rfl
  map_add  := fun x y => by
    have hmin : ∀ a b : Nat, FieldLean.Core.uNatMin a b = AxiomaticCircuits.uNatMin a b := fun a b => by
      induction a generalizing b with
      | zero => cases b <;> rfl
      | succ a ih =>
        cases b with
        | zero => rfl
        | succ b => exact congrArg Nat.succ (ih b)
    cases x with
    | inf => cases y <;> rfl
    | fin a =>
      cases y with
      | inf => rfl
      | fin b => exact congrArg TropNat.fin (hmin a b)
  map_mul  := fun x y => by
    have hadd : ∀ a b : Nat, a + b = uNatAdd a b := fun a b => by
      induction a with
      | zero => exact uNat_zero_add b
      | succ a ih =>
        rw [uNat_succ_add a b, ih]
        rfl
    cases x with
    | inf => cases y <;> rfl
    | fin a =>
      cases y with
      | inf => rfl
      | fin b => exact congrArg TropNat.fin (hadd a b)

/-- Explicit bijection helpers between `UZModSetoid 5` (`UGF5`) and `GF5`. -/
def uMod5ToGF5 : Nat → GF5
  | 0 => .z0
  | 1 => .z1
  | 2 => .z2
  | 3 => .z3
  | _ => .z4

def uGF5ToZMod5 : GF5 → UGrothPair Nat
  | .z0 => ⟨0, 0⟩
  | .z1 => ⟨1, 0⟩
  | .z2 => ⟨2, 0⟩
  | .z3 => ⟨3, 0⟩
  | .z4 => ⟨4, 0⟩

/-- **Rule-5 `SetoidIso` (`UZModSetoid 5 ≅ DiscreteSetoid GF5`)**:
    Proves `FieldLean.Core.UGF5` (`ℤ/5ℤ` with Bézout inverse) is isomorphic to `GF5` (`0` axioms)! -/
def uZMod5IsoGF5 : SetoidIso (UZModSetoid 5) (DiscreteSetoid GF5) where
  fwd :=
    { toFun := fun z => uMod5ToGF5 (uGrothModVal 5 z)
      congr := fun h => congrArg uMod5ToGF5 (uGrothModVal_congr (Nat.zero_lt_succ 4) h) }
  bwd :=
    { toFun := uGF5ToZMod5
      congr := fun h => by rw [h]; exact (UZModSetoid 5).refl _ }
  left_inv := fun z => by
    have hmod := uGroth_equiv_modVal (Nat.zero_lt_succ 4) z
    have hlt : uGrothModVal 5 z < 5 := hmod.2
    have hrepr : (UZModSetoid 5).equiv z ⟨uGrothModVal 5 z, 0⟩ := hmod.1
    have hmatch : uGF5ToZMod5 (uMod5ToGF5 (uGrothModVal 5 z)) = ⟨uGrothModVal 5 z, 0⟩ := by
      cases hv : uGrothModVal 5 z with
      | zero => rfl
      | succ n1 =>
        cases n1 with
        | zero => rfl
        | succ n2 =>
          cases n2 with
          | zero => rfl
          | succ n3 =>
            cases n3 with
            | zero => rfl
            | succ n4 =>
              cases n4 with
              | zero => rfl
              | succ n5 =>
                rw [hv] at hlt
                exact absurd hlt (by intro h; cases Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))))
    show (UZModSetoid 5).equiv (uGF5ToZMod5 (uMod5ToGF5 (uGrothModVal 5 z))) z
    rw [hmatch]
    exact (UZModSetoid 5).symm hrepr
  right_inv := fun g => by
    cases g <;> rfl

/-- **Rule-5 `SetoidIso` & `URingHom` (`UComplexSetoid (DiscreteSetoid F) ≅ DiscreteSetoid (ComplexExt F)`)**! -/
def uComplexIsoComplexExt (F : Type u) :
    SetoidIso (UComplexSetoid (DiscreteSetoid F)) (DiscreteSetoid (ComplexExt F)) where
  fwd :=
    { toFun := fun z => ⟨z.1, z.2⟩
      congr := fun h => ComplexExt.ext h.1 h.2 }
  bwd :=
    { toFun := fun w => (w.re, w.im)
      congr := fun h => ⟨congrArg ComplexExt.re h, congrArg ComplexExt.im h⟩ }
  left_inv  := fun _ => ⟨rfl, rfl⟩
  right_inv := fun w => by cases w; rfl

def uComplexToComplexExtRingHom (F : Type u) [OrderedField F] :
    URingHom (UComplexCommRing (orderedFieldToUCommRing F))
             (nonOrderedFieldToUCommRing (ComplexExt F)) where
  map      := (uComplexIsoComplexExt F).fwd
  map_zero := rfl
  map_one  := rfl
  map_add  := fun _ _ => rfl
  map_mul  := fun _ _ => rfl

/-! ## 3. Constructive Continuum `CauchyReal` as `USetoidOrderedField`, `UCauchyCompleteField` & Continuum `ℂ`

`uCauchyRealSetoid`, `uCauchyRealCommRing`, `uCauchyReal_quant_equiv`, and `uRealPos_congr_type`
are canonically defined in `FieldLean.Synthesis.ContinuumEquivalence`. -/

/-- Direct `Type 0` strict-order congruence `x1 ≈ᵣ x2 → y1 ≈ᵣ y2 → (x1 <ᵣ y1) → (x2 <ᵣ y2)`. -/
def uRealLt_congr_type {x1 x2 y1 y2 : CauchyReal}
    (hx : x1 ≈ᵣ x2) (hy : y1 ≈ᵣ y2) (h : x1 <ᵣ y1) : x2 <ᵣ y2 :=
  uRealPos_congr_type (realSub_congr hy hx) h

/-- Direct `Type 0` apartness congruence `x ≈ᵣ y → RealApartZero x → RealApartZero y`. -/
def uRealApart_congr_type {x y : CauchyReal}
    (hxy : x ≈ᵣ y) (hx : RealApartZero x) : RealApartZero y :=
  match hx with
  | .inl hp => .inl (uRealPos_congr_type hxy hp)
  | .inr hn => .inr (uRealPos_congr_type (realNeg_congr hxy) hn)

/-- **Constructive Cotransitivity of `<ᵣ` on `CauchyReal` in `Type 0`** (`0` axioms, `0` LPO):
    Evaluates `(x, y, z)` at a single computable index `N` and splits `x <ᵣ y` into `x <ᵣ z` or `z <ᵣ y`! -/
def uRealLt_cotrans_type {x y : CauchyReal} (hxy : x <ᵣ y) (z : CauchyReal) :
    PSum (x <ᵣ z) (z <ᵣ y) :=
  let k := 4 * hxy.idx + 3
  let j := 2 * k + 1
  let N := natMax4 hxy.start (x.mod j) (y.mod j) (z.mod j)
  match instDecidableLeFieldLeanRat (invSucc k + invSucc k) (z.seq N - x.seq N) with
  | isTrue hge =>
    .inl
      { idx   := k
        start := N
        bound := fun n hn => by
          have hxmN : x.mod j ≤ N := le_natMax4_2 _ _ _ _
          have hzmN : z.mod j ≤ N := le_natMax4_4 _ _ _ _
          have hdz : ratAbs (z.seq N - z.seq n) ≤ invSucc j :=
            z.cauchy j N n hzmN (Nat.le_trans hzmN hn)
          have hdx : ratAbs (x.seq n - x.seq N) ≤ invSucc j :=
            x.cauchy j n N (Nat.le_trans hxmN hn) hxmN
          have h1 : z.seq N - z.seq n ≤ invSucc j := (ratAbs_le_iff.mp hdz).2
          have h2 : x.seq n - x.seq N ≤ invSucc j := (ratAbs_le_iff.mp hdx).2
          have hle_trans : ∀ {a b c : FieldLeanRat}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
            match (le_iff_lt_or_eq a b).mp hab, (le_iff_lt_or_eq b c).mp hbc with
            | .inl a1, .inl a2 => le_of_lt (OrderedField.lt_trans a1 a2)
            | .inl a1, .inr a2 => le_of_lt (by rw [← a2]; exact a1)
            | .inr a1, .inl a2 => le_of_lt (by rw [a1]; exact a2)
            | .inr a1, .inr a2 => by rw [a1, a2]; exact le_refl c
          have hadd_le : ∀ {a b c d : FieldLeanRat}, a ≤ b → c ≤ d → a + c ≤ b + d := fun {a b c d} hab hcd =>
            have s1 : a + c ≤ b + c :=
              match (le_iff_lt_or_eq a b).mp hab with
              | .inl h => le_of_lt (by rw [add_comm a c, add_comm b c]; exact OrderedField.add_lt_add_left h c)
              | .inr h => by rw [h]; exact le_refl (b + c)
            have s2 : b + c ≤ b + d :=
              match (le_iff_lt_or_eq c d).mp hcd with
              | .inl h => le_of_lt (OrderedField.add_lt_add_left h b)
              | .inr h => by rw [h]; exact le_refl (b + d)
            hle_trans s1 s2
          have hsum_err : (z.seq N - x.seq N) - (z.seq n - x.seq n) ≤ invSucc k := by
            have hid : (z.seq N - x.seq N) - (z.seq n - x.seq n) =
                       (z.seq N - z.seq n) + (x.seq n - x.seq N) := by
              rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg (z.seq n), neg_add, neg_neg,
                  sub_eq_add_neg (z.seq N), sub_eq_add_neg (x.seq n),
                  add_add_add_comm (z.seq N) (-x.seq N) (-z.seq n) (x.seq n),
                  add_comm (-x.seq N) (x.seq n)]
            rw [hid, ← invSucc_add_invSucc_eq k]
            exact hadd_le h1 h2
          -- `invSucc k + invSucc k ≤ z.seq N - x.seq N ≤ (z.seq n - x.seq n) + invSucc k`
          have hstep := hadd_le hge (le_refl (-(z.seq N - x.seq N) + (z.seq n - x.seq n)))
          have hstep2 := hadd_le hsum_err (le_refl ((z.seq n - x.seq n) - invSucc k))
          have hL : ((z.seq N - x.seq N) - (z.seq n - x.seq n)) + ((z.seq n - x.seq n) - invSucc k) =
                    (z.seq N - x.seq N) - invSucc k :=
            sub_add_sub_cancel (z.seq N - x.seq N) (z.seq n - x.seq n) (invSucc k)
          have hR : invSucc k + ((z.seq n - x.seq n) - invSucc k) = z.seq n - x.seq n := by
            rw [add_comm, sub_add_cancel]
          rw [hL, hR] at hstep2
          have h3 : invSucc k ≤ (z.seq N - x.seq N) - invSucc k := by
            have ht := hadd_le hge (le_refl (-invSucc k))
            rw [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at ht
            exact ht
          show invSucc k ≤ z.seq n + -(x.seq n)
          rw [← sub_eq_add_neg]
          exact hle_trans h3 hstep2 }
  | isFalse hnot =>
    .inr
      { idx   := k
        start := N
        bound := fun n hn => by
          have hsN : hxy.start ≤ N := le_natMax4_1 _ _ _ _
          have hymN : y.mod j ≤ N := le_natMax4_3 _ _ _ _
          have hzmN : z.mod j ≤ N := le_natMax4_4 _ _ _ _
          have hle_trans : ∀ {a b c : FieldLeanRat}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
            match (le_iff_lt_or_eq a b).mp hab, (le_iff_lt_or_eq b c).mp hbc with
            | .inl a1, .inl a2 => le_of_lt (OrderedField.lt_trans a1 a2)
            | .inl a1, .inr a2 => le_of_lt (by rw [← a2]; exact a1)
            | .inr a1, .inl a2 => le_of_lt (by rw [a1]; exact a2)
            | .inr a1, .inr a2 => by rw [a1, a2]; exact le_refl c
          have hadd_le : ∀ {a b c d : FieldLeanRat}, a ≤ b → c ≤ d → a + c ≤ b + d := fun {a b c d} hab hcd =>
            have s1 : a + c ≤ b + c :=
              match (le_iff_lt_or_eq a b).mp hab with
              | .inl h => le_of_lt (by rw [add_comm a c, add_comm b c]; exact OrderedField.add_lt_add_left h c)
              | .inr h => by rw [h]; exact le_refl (b + c)
            have s2 : b + c ≤ b + d :=
              match (le_iff_lt_or_eq c d).mp hcd with
              | .inl h => le_of_lt (OrderedField.add_lt_add_left h b)
              | .inr h => by rw [h]; exact le_refl (b + d)
            hle_trans s1 s2
          have hzx_le : z.seq N - x.seq N ≤ invSucc k + invSucc k :=
            match OrderedField.lt_trichotomy (invSucc k + invSucc k) (z.seq N - x.seq N) with
            | .inl hlt => False.elim (hnot (le_of_lt hlt))
            | .inr (.inl heq) => heq ▸ le_refl _
            | .inr (.inr hgt) => le_of_lt hgt
          have hyx_ge : (invSucc k + invSucc k) + (invSucc k + invSucc k) ≤ y.seq N - x.seq N := by
            have hb : invSucc hxy.idx ≤ y.seq N + -(x.seq N) := hxy.bound N hsN
            rw [sub_eq_add_neg, ← add_assoc (invSucc k + invSucc k) (invSucc k) (invSucc k),
                invSucc_add4_eq hxy.idx]
            exact hb
          -- `y.seq N - z.seq N = (y.seq N - x.seq N) - (z.seq N - x.seq N) ≥ 2 * invSucc k`
          have hyzN : invSucc k + invSucc k ≤ y.seq N - z.seq N := by
            have hneg_zx : -(invSucc k + invSucc k) ≤ -(z.seq N - x.seq N) := by
              have ht := hadd_le hzx_le (le_refl (-(z.seq N - x.seq N) + -(invSucc k + invSucc k)))
              rw [← add_assoc (z.seq N - x.seq N), add_neg_cancel, zero_add,
                  add_comm (invSucc k + invSucc k), add_assoc, neg_add_cancel, add_zero] at ht
              exact ht
            have hcomb := hadd_le hyx_ge hneg_zx
            have hL : ((invSucc k + invSucc k) + (invSucc k + invSucc k)) + -(invSucc k + invSucc k) =
                      invSucc k + invSucc k := by
              rw [add_assoc, add_neg_cancel, add_zero]
            have hR : (y.seq N - x.seq N) + -(z.seq N - x.seq N) = y.seq N - z.seq N := by
              rw [neg_sub, sub_add_sub_cancel]
            rw [hL, hR] at hcomb
            exact hcomb
          have hdy : ratAbs (y.seq N - y.seq n) ≤ invSucc j :=
            y.cauchy j N n hymN (Nat.le_trans hymN hn)
          have hdz : ratAbs (z.seq n - z.seq N) ≤ invSucc j :=
            z.cauchy j n N (Nat.le_trans hzmN hn) hzmN
          have hsum_err : (y.seq N - z.seq N) - (y.seq n - z.seq n) ≤ invSucc k := by
            have hid : (y.seq N - z.seq N) - (y.seq n - z.seq n) =
                       (y.seq N - y.seq n) + (z.seq n - z.seq N) := by
              rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg (y.seq n), neg_add, neg_neg,
                  sub_eq_add_neg (y.seq N), sub_eq_add_neg (z.seq n),
                  add_add_add_comm (y.seq N) (-z.seq N) (-y.seq n) (z.seq n),
                  add_comm (-z.seq N) (z.seq n)]
            rw [hid, ← invSucc_add_invSucc_eq k]
            exact hadd_le (ratAbs_le_iff.mp hdy).2 (ratAbs_le_iff.mp hdz).2
          have hstep2 := hadd_le hsum_err (le_refl ((y.seq n - z.seq n) - invSucc k))
          have hL : ((y.seq N - z.seq N) - (y.seq n - z.seq n)) + ((y.seq n - z.seq n) - invSucc k) =
                    (y.seq N - z.seq N) - invSucc k :=
            sub_add_sub_cancel (y.seq N - z.seq N) (y.seq n - z.seq n) (invSucc k)
          have hR : invSucc k + ((y.seq n - z.seq n) - invSucc k) = y.seq n - z.seq n := by
            rw [add_comm, sub_add_cancel]
          rw [hL, hR] at hstep2
          have h3 : invSucc k ≤ (y.seq N - z.seq N) - invSucc k := by
            have ht := hadd_le hyzN (le_refl (-invSucc k))
            rw [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at ht
            exact ht
          show invSucc k ≤ y.seq n + -(z.seq n)
          rw [← sub_eq_add_neg]
          exact hle_trans h3 hstep2 }

/-- Exact Bishop characterization `x ≤ᵣ y ↔ (y <ᵣ x → False)` on `CauchyReal` (`0` axioms)! -/
theorem uRealLe_iff_not_lt (x y : CauchyReal) :
    x ≤ᵣ y ↔ (y <ᵣ x → False) := by
  have hle_trans : ∀ {a b c : FieldLeanRat}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
    match (le_iff_lt_or_eq a b).mp hab, (le_iff_lt_or_eq b c).mp hbc with
    | .inl a1, .inl a2 => le_of_lt (OrderedField.lt_trans a1 a2)
    | .inl a1, .inr a2 => le_of_lt (by rw [← a2]; exact a1)
    | .inr a1, .inl a2 => le_of_lt (by rw [a1]; exact a2)
    | .inr a1, .inr a2 => by rw [a1, a2]; exact le_refl c
  have hadd_le : ∀ {a b c d : FieldLeanRat}, a ≤ b → c ≤ d → a + c ≤ b + d := fun {a b c d} hab hcd =>
    have s1 : a + c ≤ b + c :=
      match (le_iff_lt_or_eq a b).mp hab with
      | .inl h => le_of_lt (by rw [add_comm a c, add_comm b c]; exact OrderedField.add_lt_add_left h c)
      | .inr h => by rw [h]; exact le_refl (b + c)
    have s2 : b + c ≤ b + d :=
      match (le_iff_lt_or_eq c d).mp hcd with
      | .inl h => le_of_lt (OrderedField.add_lt_add_left h b)
      | .inr h => by rw [h]; exact le_refl (b + d)
    hle_trans s1 s2
  constructor
  · intro hle hyx
    let k := 2 * hyx.idx + 1
    let ⟨N, hN⟩ := hle k
    let n := natMax N hyx.start
    have h1 : x.seq n ≤ y.seq n + invSucc k := hN n (le_natMax_left _ _)
    have h2 : invSucc k + invSucc k ≤ x.seq n + -(y.seq n) := by
      rw [invSucc_add_invSucc_eq hyx.idx]
      exact hyx.bound n (le_natMax_right _ _)
    have h3 : x.seq n + -(y.seq n) ≤ invSucc k := by
      have ht := hadd_le h1 (le_refl (-(y.seq n)))
      rw [add_comm (y.seq n) (invSucc k), add_assoc, add_neg_cancel, add_zero] at ht
      exact ht
    have h4 : invSucc k + invSucc k ≤ invSucc k := hle_trans h2 h3
    have h5 := hadd_le (le_refl (-invSucc k)) h4
    rw [← add_assoc, neg_add_cancel, zero_add] at h5
    exact match (le_iff_lt_or_eq _ _).mp h5 with
      | .inl hlt => OrderedField.lt_irrefl (0 : FieldLeanRat) (OrderedField.lt_trans (invSucc_pos k) hlt)
      | .inr heq => OrderedField.lt_irrefl (0 : FieldLeanRat) (heq ▸ invSucc_pos k)
  · intro hnot k
    let j := 2 * k + 1
    let m := 2 * j + 1
    let N := natMax (x.mod m) (y.mod m)
    refine ⟨N, fun n hn => ?_⟩
    rcases OrderedField.lt_trichotomy (x.seq n) (y.seq n + invSucc k) with hlt | heq | hgt
    · exact le_of_lt hlt
    · rw [heq]; exact le_refl _
    ·
      -- `y.seq n + invSucc k < x.seq n` builds a concrete `RealPos (realSub x y)` (`y <ᵣ x`)!
      have hgap : invSucc j + invSucc j ≤ x.seq n - y.seq n := by
        rw [invSucc_add_invSucc_eq k]
        have ht := hadd_le (le_of_lt hgt) (le_refl (-(y.seq n)))
        rw [add_comm (y.seq n) (invSucc k), add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at ht
        exact ht
      refine False.elim (hnot ⟨j, N, fun p hp => ?_⟩)
      have hxmN : x.mod m ≤ N := le_natMax_left _ _
      have hymN : y.mod m ≤ N := le_natMax_right _ _
      have hdx : ratAbs (x.seq n - x.seq p) ≤ invSucc m :=
        x.cauchy m n p (Nat.le_trans hxmN hn) (Nat.le_trans hxmN hp)
      have hdy : ratAbs (y.seq p - y.seq n) ≤ invSucc m :=
        y.cauchy m p n (Nat.le_trans hymN hp) (Nat.le_trans hymN hn)
      have herr : (x.seq n - y.seq n) - (x.seq p - y.seq p) ≤ invSucc j := by
        have hid : (x.seq n - y.seq n) - (x.seq p - y.seq p) =
                   (x.seq n - x.seq p) + (y.seq p - y.seq n) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg (x.seq p), neg_add, neg_neg,
              sub_eq_add_neg (x.seq n), sub_eq_add_neg (y.seq p),
              add_add_add_comm (x.seq n) (-y.seq n) (-x.seq p) (y.seq p),
              add_comm (-y.seq n) (y.seq p)]
        rw [hid, ← invSucc_add_invSucc_eq j]
        exact hadd_le (ratAbs_le_iff.mp hdx).2 (ratAbs_le_iff.mp hdy).2
      have hstep := hadd_le herr (le_refl ((x.seq p - y.seq p) - invSucc j))
      have hL : ((x.seq n - y.seq n) - (x.seq p - y.seq p)) + ((x.seq p - y.seq p) - invSucc j) =
                (x.seq n - y.seq n) - invSucc j :=
        sub_add_sub_cancel (x.seq n - y.seq n) (x.seq p - y.seq p) (invSucc j)
      have hR : invSucc j + ((x.seq p - y.seq p) - invSucc j) = x.seq p - y.seq p := by
        rw [add_comm, sub_add_cancel]
      rw [hL, hR] at hstep
      have h3 : invSucc j ≤ (x.seq n - y.seq n) - invSucc j := by
        have ht := hadd_le hgap (le_refl (-invSucc j))
        rw [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at ht
        exact ht
      show invSucc j ≤ x.seq p + -(y.seq p)
      rw [← sub_eq_add_neg]
      exact hle_trans h3 hstep

/-- Constructive tightness `(RealApartZero (x - y) → False) → x ≈ᵣ y` on `CauchyReal`. -/
theorem uRealApart_tight (x y : CauchyReal)
    (hnot : RealApartZero (realSub x y) → False) : x ≈ᵣ y := by
  have hxy : x ≤ᵣ y := (uRealLe_iff_not_lt x y).mpr (fun hyx => hnot (.inl hyx))
  have hyx : y ≤ᵣ x := (uRealLe_iff_not_lt y x).mpr (fun hlt =>
    have hneg_sub : realSub y x ≈ᵣ realNeg (realSub x y) := fun k => ⟨0, fun n _ => by
      show ratAbs ((y.seq n + -(x.seq n)) - -(x.seq n + -(y.seq n))) ≤ invSucc k
      rw [neg_add, neg_neg, add_comm (-(x.seq n)) (y.seq n), sub_self, ratAbs_zero]
      exact invSucc_nonneg k⟩
    hnot (.inr (uRealPos_congr_type hneg_sub hlt)))
  exact realLe_antisymm hxy hyx

/-- Constructive apartness sum splitting `RealApartZero (x + y) → PSum (RealApartZero x) (RealApartZero y)`. -/
def uRealApart_sum (x y : CauchyReal)
    (h : RealApartZero (realAdd x y)) : PSum (RealApartZero x) (RealApartZero y) :=
  match h with
  | .inl hpos =>
    have hlt : realNeg x <ᵣ y :=
      uRealPos_congr_type (fun k => ⟨0, fun n _ => by
        show ratAbs ((x.seq n + y.seq n) - (y.seq n + -(-(x.seq n)))) ≤ invSucc k
        rw [neg_neg, add_comm (x.seq n) (y.seq n), sub_self, ratAbs_zero]
        exact invSucc_nonneg k⟩) hpos
    match uRealLt_cotrans_type hlt realZero with
    | .inl hnx0 =>
      .inl (.inl (uRealPos_congr_type (fun k => ⟨0, fun n _ => by
        show ratAbs ((0 + -(-(x.seq n))) - x.seq n) ≤ invSucc k
        rw [neg_neg, zero_add, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hnx0))
    | .inr h0y =>
      .inr (.inl (uRealPos_congr_type (fun k => ⟨0, fun n _ => by
        show ratAbs ((y.seq n + -0) - y.seq n) ≤ invSucc k
        rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) h0y))
  | .inr hneg =>
    have hlt : x <ᵣ realNeg y :=
      uRealPos_congr_type (fun k => ⟨0, fun n _ => by
        show ratAbs (-(x.seq n + y.seq n) - (-(y.seq n) + -(x.seq n))) ≤ invSucc k
        rw [neg_add, add_comm (-(x.seq n)) (-(y.seq n)), sub_self, ratAbs_zero]
        exact invSucc_nonneg k⟩) hneg
    match uRealLt_cotrans_type hlt realZero with
    | .inl hx0 =>
      .inl (.inr (uRealPos_congr_type (fun k => ⟨0, fun n _ => by
        show ratAbs ((0 + -(x.seq n)) - -(x.seq n)) ≤ invSucc k
        rw [zero_add, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hx0))
    | .inr h0ny =>
      .inr (.inr (uRealPos_congr_type (fun k => ⟨0, fun n _ => by
        show ratAbs ((-(y.seq n) + -0) - -(y.seq n)) ≤ invSucc k
        rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) h0ny))

/-- **`uCauchyRealHeytingField`: Bishop–Bridges `CauchyReal` as a Constructive `UHeytingField` (`0` axioms)**! -/
def uCauchyRealHeytingField : UHeytingField.{0, 0} uCauchyRealSetoid where
  toUSetoidCommRing := uCauchyRealCommRing
  apartZero         := RealApartZero
  apart_congr       := uRealApart_congr_type
  inv               := realInv
  inv_congr         := fun {x y} hx hy hxy => by
    -- Uniqueness of inverse in `uCauchyRealCommRing`: `ix ≈ ix * (y * iy) ≈ (ix * x) * iy ≈ iy`!
    let R := uCauchyRealCommRing
    let ix := realInv x hx
    let iy := realInv y hy
    have h1 : ix ≈ᵣ realMul ix (realMul y iy) :=
      realEquiv_trans (realEquiv_symm (realMul_one ix))
        (realMul_congr (realEquiv_refl ix) (realEquiv_symm (realMul_inv_cancel y hy)))
    have h2 : realMul (realMul ix y) iy ≈ᵣ iy :=
      realEquiv_trans
        (realMul_congr
          (realEquiv_trans (realMul_comm ix y)
            (realEquiv_trans (realMul_congr (realEquiv_symm hxy) (realEquiv_refl ix))
                             (realMul_inv_cancel x hx)))
          (realEquiv_refl iy))
        (realOne_mul iy)
    exact realEquiv_trans h1 (realEquiv_trans (realEquiv_symm (realMul_assoc ix y iy)) h2)
  one_apartZero      := .inl ⟨0, 0, fun _ _ => by
    show invSucc 0 ≤ 1
    have hinv1 : inv (1 : FieldLeanRat) = 1 := by
      have h : inv (1 : FieldLeanRat) * 1 = 1 :=
        inv_mul_cancel (a := (1 : FieldLeanRat)) (ne_of_gt OrderedField.zero_lt_one)
      rw [mul_one] at h
      exact h
    rw [invSucc_eq_inv, ratNatCast_one, hinv1]
    exact le_refl 1⟩
  zero_not_equiv_one := fun h01 =>
    realLt_irrefl (uRealLt_congr_type h01 (realEquiv_refl realOne) realZero_lt_one)
  mul_inv_cancel     := realMul_inv_cancel
  apart_sum          := uRealApart_sum
  apart_tight        := uRealApart_tight

/-- **`uCauchyRealOrderedField`: Bishop–Bridges `CauchyReal` as a Constructive `USetoidOrderedField`**! -/
def uCauchyRealOrderedField : USetoidOrderedField.{0, 0} uCauchyRealSetoid where
  toUHeytingField := uCauchyRealHeytingField
  lt              := RealLt
  le              := RealLe
  lt_congr        := uRealLt_congr_type
  zero_lt_one     := realZero_lt_one
  lt_irrefl       := fun _ h => realLt_irrefl h
  lt_trans        := realLt_trans
  lt_cotrans      := uRealLt_cotrans_type
  le_iff_not_lt   := uRealLe_iff_not_lt
  add_lt_add_left := fun {x y} hxy c =>
    uRealPos_congr_type (fun k => ⟨0, fun n _ => by
      show ratAbs ((y.seq n + -(x.seq n)) - ((c.seq n + y.seq n) + -(c.seq n + x.seq n))) ≤ invSucc k
      have heq : (c.seq n + y.seq n) + -(c.seq n + x.seq n) = y.seq n + -(x.seq n) := by
        rw [neg_add, add_add_add_comm, add_neg_cancel, zero_add]
      rw [heq, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hxy
  mul_pos := fun {x y} hx hy =>
    have hxp : RealPos x := uRealPos_congr_type (fun k => ⟨0, fun n _ => by
      show ratAbs ((x.seq n + -0) - x.seq n) ≤ invSucc k
      rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hx
    have hyp : RealPos y := uRealPos_congr_type (fun k => ⟨0, fun n _ => by
      show ratAbs ((y.seq n + -0) - y.seq n) ≤ invSucc k
      rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hy
    uRealPos_congr_type (fun k => ⟨0, fun n _ => by
      show ratAbs ((x.seq n * y.seq n) - (x.seq n * y.seq n + -0)) ≤ invSucc k
      rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) (realMul_pos hxp hyp)
  apart_of_pos := fun hx =>
    .inl (uRealPos_congr_type (fun k => ⟨0, fun n _ => by
      show ratAbs ((_ + -0) - _) ≤ invSucc k
      rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hx)
  apart_of_neg := fun hx =>
    .inr (uRealPos_congr_type (fun k => ⟨0, fun n _ => by
      show ratAbs ((0 + -_) - -_) ≤ invSucc k
      rw [zero_add, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hx)
  apart_to_sign := fun hx =>
    match hx with
    | .inl hp =>
      .inl (uRealPos_congr_type (fun k => ⟨0, fun n _ => by
        show ratAbs (_ - (_ + -0)) ≤ invSucc k
        rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hp)
    | .inr hn =>
      .inr (uRealPos_congr_type (fun k => ⟨0, fun n _ => by
        show ratAbs (-_ - (0 + -_)) ≤ invSucc k
        rw [zero_add, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hn)

/-- Equivalence between `IsUModCauchy uCauchyRealOrderedField` and `RealCauchySeq`. -/
theorem uCauchyReal_unatCast_equiv (m : Nat) :
    unatCast uCauchyRealCommRing.toUSetoidSemiring m ≈ᵣ realOfRat (ratNatCast m) := by
  induction m with
  | zero => exact realEquiv_refl realZero
  | succ m ih =>
    exact realEquiv_trans
      (realAdd_congr ih (realEquiv_refl realOne))
      (fun k => ⟨0, fun _ _ => by
        show ratAbs ((ratNatCast m + 1) - ratNatCast (m + 1)) ≤ invSucc k
        rw [ratNatCast_succ, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩)

theorem uCauchyReal_scale_le_iff_invSucc (k : Nat) (d : CauchyReal) :
    realMul (unatCast uCauchyRealCommRing.toUSetoidSemiring (k + 1)) d ≤ᵣ realOne ↔
    d ≤ᵣ realOfRat (invSucc k) := by
  let sc := unatCast uCauchyRealCommRing.toUSetoidSemiring (k + 1)
  have hsc : sc ≈ᵣ realOfRat (ratNatCast (k + 1)) := uCauchyReal_unatCast_equiv (k + 1)
  have hmul_nonneg_left : ∀ {c u v : CauchyReal} (qc : FieldLeanRat),
      (0 : FieldLeanRat) ≤ qc → c ≈ᵣ realOfRat qc → u ≤ᵣ v → realMul c u ≤ᵣ realMul c v :=
    fun {c u v} qc hqc hc huv =>
      have hqc_u : realMul (realOfRat qc) u ≤ᵣ realMul (realOfRat qc) v := fun j =>
        match decEq qc 0 with
        | isTrue h0 =>
          ⟨0, fun n _ => by
            show qc * u.seq n ≤ qc * v.seq n + invSucc j
            rw [h0, zero_mul, zero_mul, zero_add]; exact invSucc_nonneg j⟩
        | isFalse hne =>
          have hpos : (0 : FieldLeanRat) < qc :=
            match (le_iff_lt_or_eq 0 qc).mp hqc with
            | .inl hp => hp
            | .inr heq => False.elim (hne heq.symm)
          let ⟨B, hB⟩ := rat_archimedean qc
          let idx := (B + 1) * (j + 1) - 1
          let ⟨N, hN⟩ := huv idx
          ⟨N, fun n hn => by
            have huv_n : u.seq n ≤ v.seq n + invSucc idx := hN n hn
            have hmul1 : qc * u.seq n ≤ qc * (v.seq n + invSucc idx) :=
              match (le_iff_lt_or_eq _ _).mp huv_n with
              | .inl hlt => le_of_lt (mul_lt_mul_of_pos_left hlt hpos)
              | .inr heq => by rw [heq]; exact le_refl _
            rw [mul_add] at hmul1
            have hqc_le : qc ≤ ratNatCast (B + 1) := by
              rw [← ratAbs_of_nonneg hqc]; exact hB
            have herr : qc * invSucc idx ≤ invSucc j := by
              have hstep : qc * invSucc idx ≤ ratNatCast (B + 1) * invSucc ((B + 1) * (j + 1) - 1) :=
                match (le_iff_lt_or_eq _ _).mp hqc_le with
                | .inl hlt => le_of_lt (mul_lt_mul_of_pos_right hlt (invSucc_pos idx))
                | .inr heq => by rw [heq]; exact le_refl _
              rw [invSucc_mul_eq] at hstep
              exact hstep
            have hle_trans : ∀ {a b c : FieldLeanRat}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
              match (le_iff_lt_or_eq a b).mp hab, (le_iff_lt_or_eq b c).mp hbc with
              | .inl a1, .inl a2 => le_of_lt (OrderedField.lt_trans a1 a2)
              | .inl a1, .inr a2 => le_of_lt (by rw [← a2]; exact a1)
              | .inr a1, .inl a2 => le_of_lt (by rw [a1]; exact a2)
              | .inr a1, .inr a2 => by rw [a1, a2]; exact le_refl c
            have h2 : qc * v.seq n + qc * invSucc idx ≤ qc * v.seq n + invSucc j :=
              match (le_iff_lt_or_eq _ _).mp herr with
              | .inl hlt => le_of_lt (OrderedField.add_lt_add_left hlt (qc * v.seq n))
              | .inr heq => by rw [heq]; exact le_refl _
            exact hle_trans hmul1 h2⟩
      realLe_congr (realMul_congr (realEquiv_symm hc) (realEquiv_refl u))
                   (realMul_congr (realEquiv_symm hc) (realEquiv_refl v)) hqc_u
  constructor
  · intro h
    have hm := hmul_nonneg_left (invSucc k) (invSucc_nonneg k) (realEquiv_refl _) h
    have hL : realMul (realOfRat (invSucc k)) (realMul sc d) ≈ᵣ d :=
      realEquiv_trans (realEquiv_symm (realMul_assoc _ sc d))
        (realEquiv_trans
          (realMul_congr
            (realEquiv_trans (realMul_congr (realEquiv_refl _) hsc)
              (fun j => ⟨0, fun _ _ => by
                show ratAbs ((invSucc k * ratNatCast (k + 1)) - 1) ≤ invSucc j
                rw [invSucc_eq_inv, inv_mul_cancel (ratNatCast_ne_zero k), sub_self, ratAbs_zero]
                exact invSucc_nonneg j⟩))
            (realEquiv_refl d))
          (realOne_mul d))
    exact realLe_congr hL (realMul_one (realOfRat (invSucc k))) hm
  · intro h
    have hm := hmul_nonneg_left (ratNatCast (k + 1)) (ratNatCast_nonneg (k + 1)) hsc h
    have hR : realMul sc (realOfRat (invSucc k)) ≈ᵣ realOne :=
      realEquiv_trans (realMul_congr hsc (realEquiv_refl _))
        (fun j => ⟨0, fun _ _ => by
          show ratAbs ((ratNatCast (k + 1) * invSucc k) - 1) ≤ invSucc j
          rw [invSucc_eq_inv, mul_inv_cancel (ratNatCast_ne_zero k), sub_self, ratAbs_zero]
          exact invSucc_nonneg j⟩)
    exact realLe_congr (realEquiv_refl _) hR hm

/-- **`uCauchyRealCompleteField`: Bishop–Bridges `CauchyReal` as a Constructive `UCauchyCompleteField`**! -/
def uCauchyRealCompleteField : UCauchyCompleteField.{0, 0} uCauchyRealSetoid where
  toUSetoidOrderedField := uCauchyRealOrderedField
  lim := fun seq mod hC =>
    realLim seq mod (fun k p q hp hq =>
      let ⟨h1, h2⟩ := hC k p q hp hq
      have hneg : realNeg (realSub (seq p) (seq q)) ≈ᵣ realSub (seq q) (seq p) :=
        fun j => ⟨0, fun n _ => by
          show ratAbs (-(((seq p).seq n) + -((seq q).seq n)) - (((seq q).seq n) + -((seq p).seq n))) ≤ invSucc j
          rw [neg_add, neg_neg, add_comm (-((seq p).seq n)) ((seq q).seq n), sub_self, ratAbs_zero]
          exact invSucc_nonneg j⟩
      ⟨(uCauchyReal_scale_le_iff_invSucc k _).mp h1,
       realLe_congr hneg (realEquiv_refl _) ((uCauchyReal_scale_le_iff_invSucc k _).mp h2)⟩)
  lim_spec := fun seq mod hC k n hn => by
    have hf : RealCauchySeq seq mod := fun k' p q hp hq =>
      let ⟨h1, h2⟩ := hC k' p q hp hq
      have hneg : realNeg (realSub (seq p) (seq q)) ≈ᵣ realSub (seq q) (seq p) :=
        fun j => ⟨0, fun m _ => by
          show ratAbs (-(((seq p).seq m) + -((seq q).seq m)) - (((seq q).seq m) + -((seq p).seq m))) ≤ invSucc j
          rw [neg_add, neg_neg, add_comm (-((seq p).seq m)) ((seq q).seq m), sub_self, ratAbs_zero]
          exact invSucc_nonneg j⟩
      ⟨(uCauchyReal_scale_le_iff_invSucc k' _).mp h1,
       realLe_congr hneg (realEquiv_refl _) ((uCauchyReal_scale_le_iff_invSucc k' _).mp h2)⟩
    let L := realLim seq mod hf
    have hclose : realSub (seq n) L ≤ᵣ realOfRat (invSucc k) ∧
                  realSub L (seq n) ≤ᵣ realOfRat (invSucc k) := by
      constructor
      · intro l
        let j := 2 * l + 1
        let p := natMax3 (mod k) (mod (4 * j + 3)) (4 * j + 3)
        have hsum := realAdd_le_add
          (hf k n p hn (le_natMax3_1 _ _ _)).1
          (realLim_tendsto seq mod hf j p
            (by
              unfold natMax
              cases Nat.decLe (mod (4 * j + 3)) (4 * j + 3) with
              | isTrue _ => exact le_natMax3_3 _ _ _
              | isFalse _ => exact le_natMax3_2 _ _ _)).1
        have htel : realAdd (realSub (seq n) (seq p)) (realSub (seq p) L) ≈ᵣ realSub (seq n) L :=
          fun r => ⟨0, fun m _ => by
            show ratAbs (((((seq n).seq m) + -((seq p).seq m)) + (((seq p).seq m) + -(L.seq m))) -
                         (((seq n).seq m) + -(L.seq m))) ≤ invSucc r
            rw [add_assoc ((seq n).seq m), ← add_assoc (-((seq p).seq m)), neg_add_cancel,
                zero_add, sub_self, ratAbs_zero]
            exact invSucc_nonneg r⟩
        have hstep := (realLe_congr htel (realEquiv_refl _) hsum) j
        let ⟨N, hN⟩ := hstep
        refine ⟨N, fun m hm => ?_⟩
        have hm1 : (seq n).seq m + -(L.seq m) ≤ (invSucc k + invSucc j) + invSucc j := hN m hm
        rw [add_assoc (invSucc k), invSucc_add_invSucc_eq l] at hm1
        exact hm1
      · intro l
        let j := 2 * l + 1
        let p := natMax3 (mod k) (mod (4 * j + 3)) (4 * j + 3)
        have hsum := realAdd_le_add
          (realLim_tendsto seq mod hf j p
            (by
              unfold natMax
              cases Nat.decLe (mod (4 * j + 3)) (4 * j + 3) with
              | isTrue _ => exact le_natMax3_3 _ _ _
              | isFalse _ => exact le_natMax3_2 _ _ _)).2
          (hf k n p hn (le_natMax3_1 _ _ _)).2
        have htel : realAdd (realSub L (seq p)) (realSub (seq p) (seq n)) ≈ᵣ realSub L (seq n) :=
          fun r => ⟨0, fun m _ => by
            show ratAbs ((((L.seq m) + -((seq p).seq m)) + (((seq p).seq m) + -((seq n).seq m))) -
                         ((L.seq m) + -((seq n).seq m))) ≤ invSucc r
            rw [add_assoc (L.seq m), ← add_assoc (-((seq p).seq m)), neg_add_cancel,
                zero_add, sub_self, ratAbs_zero]
            exact invSucc_nonneg r⟩
        have hstep := (realLe_congr htel (realEquiv_refl _) hsum) j
        let ⟨N, hN⟩ := hstep
        refine ⟨N, fun m hm => ?_⟩
        have hm1 : L.seq m + -((seq n).seq m) ≤ (invSucc j + invSucc k) + invSucc j := hN m hm
        rw [add_comm (invSucc j) (invSucc k), add_assoc (invSucc k), invSucc_add_invSucc_eq l] at hm1
        exact hm1
    have hneg : realSub L (seq n) ≈ᵣ realNeg (realSub (seq n) L) :=
      fun j => ⟨0, fun m _ => by
        show ratAbs ((L.seq m + -((seq n).seq m)) - -((seq n).seq m + -(L.seq m))) ≤ invSucc j
        rw [neg_add, neg_neg, add_comm (-((seq n).seq m)) (L.seq m), sub_self, ratAbs_zero]
        exact invSucc_nonneg j⟩
    exact ⟨(uCauchyReal_scale_le_iff_invSucc k _).mpr hclose.1,
           (uCauchyReal_scale_le_iff_invSucc k _).mpr (realLe_congr hneg (realEquiv_refl _) hclose.2)⟩

/-- Canonical `UOrderedFieldHom` embedding `FieldLeanRat` (`ℚ`) into `CauchyReal` (`ℝ`). -/
def uRatToCauchyRealOrderedFieldHom :
    UOrderedFieldHom uRatSetoidOrderedField uCauchyRealOrderedField where
  fieldHom :=
    { ringHom :=
        { map      := { toFun := realOfRat, congr := fun h => (realOfRat_equiv_iff _ _).mpr h }
          map_zero := realEquiv_refl realZero
          map_one  := realEquiv_refl realOne
          map_add  := ratToRealSetoidHom_add
          map_mul  := ratToRealSetoidHom_mul }
      mapApartZero := fun {q} hq =>
        match instDecidableLtFieldLeanRat 0 q with
        | isTrue hpos => .inl (realPos_of_rat_pos hpos)
        | isFalse hnp =>
          match instDecidableLtFieldLeanRat q 0 with
          | isTrue hneg => .inr (realPos_of_rat_pos (neg_pos_of_neg hneg))
          | isFalse hnn =>
            False.elim (hq.down
              (match OrderedField.lt_trichotomy 0 q with
               | .inl hp => False.elim (hnp hp)
               | .inr (.inl h0) => h0.symm
               | .inr (.inr hn) => False.elim (hnn hn))) }
  mapLt := fun {a b} hab =>
    have hpos : (0 : FieldLeanRat) < b - a := by
      have h := OrderedField.add_lt_add_left hab.down (-a)
      rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h
      exact h
    let hp := realPos_of_rat_pos hpos
    ⟨hp.idx, hp.start, fun n hn => hp.bound n hn⟩
  mapLe := fun hab => (realOfRat_le_iff _ _).mpr hab

/-- **Full Continuum Complex Field `ℂ = UComplex CauchyReal` (`uContinuumComplexField`)** (`0` axioms)! -/
def uContinuumComplexField : UHeytingField.{0, 0} (UComplexSetoid uCauchyRealSetoid) :=
  UComplexHeytingField uCauchyRealOrderedField

/-- Faithful `UHeytingFieldHom` embedding `ℝ ↪ ℂ` (`x ↦ (x, 0)`). -/
def uRealToContinuumComplexFieldHom :
    UHeytingFieldHom uCauchyRealHeytingField uContinuumComplexField where
  ringHom :=
    { map      := { toFun := fun x => (x, realZero), congr := fun h => ⟨h, realEquiv_refl realZero⟩ }
      map_zero := ⟨realEquiv_refl realZero, realEquiv_refl realZero⟩
      map_one  := ⟨realEquiv_refl realOne, realEquiv_refl realZero⟩
      map_add  := fun x y => ⟨realEquiv_refl (realAdd x y), realEquiv_symm (realAdd_zero realZero)⟩
      map_mul  := fun x y =>
        ⟨realEquiv_symm
          (realEquiv_trans
            (realSub_congr (realEquiv_refl (realMul x y)) (uCauchyRealCommRing.zero_mul realZero))
            (realEquiv_trans
              (realAdd_congr (realEquiv_refl (realMul x y))
                (uRing_neg_zero uCauchyRealCommRing.toUSetoidRing))
              (realAdd_zero (realMul x y)))),
         realEquiv_symm
          (realEquiv_trans
            (realAdd_congr (uCauchyRealCommRing.mul_zero x) (uCauchyRealCommRing.zero_mul y))
            (realAdd_zero realZero))⟩ }
  mapApartZero := fun hx => .inl hx

/-- Order-`k` Continuum Complex Weil Jet Local Ring `ℂ[ε]/(ε^(k+1))` for all `k ∈ ℕ` (`0` axioms)! -/
def uContinuumComplexWeilJetLocalRing (k : Nat) :
    USetoidLocalRing.{0, 0} (UWeilJetSetoid k (UComplexSetoid uCauchyRealSetoid)) :=
  UWeilJetLocalRing k uContinuumComplexField

/-- **Rule-3 `UniformCompletionBridge` (`FieldLeanRat ↪ CauchyReal`)**:
    Certifies dense rational approximation `approx k x := x.seq (x.mod k)` and closedness of `≤ᵣ`! -/
def uRatToCauchyRealCompletionBridge :
    UniformCompletionBridge (DiscreteSetoid FieldLeanRat) uCauchyRealSetoid where
  embed  := { toFun := realOfRat, congr := fun h => (realOfRat_equiv_iff _ _).mpr h }
  approx := fun k x => x.seq (x.mod k)
  seqTendsto := fun s x =>
    ∀ j : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k →
      realSub (s k) x ≤ᵣ realOfRat (invSucc j) ∧
      realSub x (s k) ≤ᵣ realOfRat (invSucc j)
  approx_tendsto := fun x j =>
    ⟨j, fun k hjk =>
      have hle_trans : ∀ {a b c : FieldLeanRat}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
        match (le_iff_lt_or_eq a b).mp hab, (le_iff_lt_or_eq b c).mp hbc with
        | .inl a1, .inl a2 => le_of_lt (OrderedField.lt_trans a1 a2)
        | .inl a1, .inr a2 => le_of_lt (by rw [← a2]; exact a1)
        | .inr a1, .inl a2 => le_of_lt (by rw [a1]; exact a2)
        | .inr a1, .inr a2 => by rw [a1, a2]; exact le_refl c
      have hpad : ∀ {u v : FieldLeanRat} (l : Nat), u ≤ v → u ≤ v + invSucc l := fun {u v} l huv =>
        hle_trans huv
          (match (le_iff_lt_or_eq 0 (invSucc l)).mp (invSucc_nonneg l) with
           | .inl hp => le_of_lt (by have h := OrderedField.add_lt_add_left hp v; rw [add_zero] at h; exact h)
           | .inr h0 => by rw [← h0, add_zero]; exact le_refl v)
      ⟨fun l => ⟨x.mod k, fun n hn =>
        hpad l (hle_trans
          (ratAbs_le_iff.mp (x.cauchy k (x.mod k) n (Nat.le_refl _) hn)).2
          (invSucc_le_invSucc hjk))⟩,
       fun l => ⟨x.mod k, fun n hn =>
        hpad l (hle_trans
          (ratAbs_le_iff.mp (x.cauchy k n (x.mod k) hn (Nat.le_refl _))).2
          (invSucc_le_invSucc hjk))⟩⟩⟩
  leR         := RealLe
  le_refl     := realLe_refl
  le_antisymm := realLe_antisymm
  le_of_equiv := realLe_of_equiv
  closed_le   := fun s1 s2 x y hs1 hs2 hle l => by
    let j := 2 * l + 1
    let m := 2 * j + 1
    let ⟨K1, hK1⟩ := hs1 m
    let ⟨K2, hK2⟩ := hs2 m
    let k := natMax K1 K2
    have hx_s1 : realSub x (s1 k) ≤ᵣ realOfRat (invSucc m) := (hK1 k (le_natMax_left K1 K2)).2
    have hs2_y : realSub (s2 k) y ≤ᵣ realOfRat (invSucc m) := (hK2 k (le_natMax_right K1 K2)).1
    have hsum1 := realAdd_le_add hx_s1 (hle k)
    have hsum2 := realAdd_le_add hsum1 hs2_y
    -- `(x - s1 k) + s1 k + (s2 k - y) ≤ (invSucc m + s2 k) + (s2 k - y)`? Combine `x - y = (x - s1 k) + (s1 k - s2 k) + (s2 k - y)`!
    have hs12 : realSub (s1 k) (s2 k) ≤ᵣ realZero :=
      realLe_congr (realEquiv_refl _) (realAdd_neg_cancel (s2 k))
        (realAdd_le_add (hle k) (realLe_refl (realNeg (s2 k))))
    have htot := realAdd_le_add (realAdd_le_add hx_s1 hs12) hs2_y
    have htel : realAdd (realAdd (realSub x (s1 k)) (realSub (s1 k) (s2 k))) (realSub (s2 k) y) ≈ᵣ
                realSub x y :=
      fun r => ⟨0, fun n _ => by
        show ratAbs ((((x.seq n + -((s1 k).seq n)) + ((s1 k).seq n + -((s2 k).seq n))) +
                      ((s2 k).seq n + -(y.seq n))) - (x.seq n + -(y.seq n))) ≤ invSucc r
        rw [add_assoc (x.seq n) (-((s1 k).seq n)), ← add_assoc (-((s1 k).seq n)), neg_add_cancel,
            zero_add, add_assoc (x.seq n), ← add_assoc (-((s2 k).seq n)), neg_add_cancel,
            zero_add, sub_self, ratAbs_zero]
        exact invSucc_nonneg r⟩
    have hrhs : realAdd (realAdd (realOfRat (invSucc m)) realZero) (realOfRat (invSucc m)) ≈ᵣ
                realOfRat (invSucc j) :=
      fun r => ⟨0, fun _ _ => by
        show ratAbs (((invSucc m + 0) + invSucc m) - invSucc j) ≤ invSucc r
        rw [add_zero, invSucc_add_invSucc_eq j, sub_self, ratAbs_zero]
        exact invSucc_nonneg r⟩
    have hxy_j : realSub x y ≤ᵣ realOfRat (invSucc j) := realLe_congr htel hrhs htot
    let ⟨N, hN⟩ := hxy_j j
    refine ⟨N, fun n hn => ?_⟩
    have hb : x.seq n + -(y.seq n) ≤ invSucc j + invSucc j := hN n hn
    rw [invSucc_add_invSucc_eq l] at hb
    have hstep : (x.seq n + -(y.seq n)) + y.seq n ≤ invSucc l + y.seq n :=
      match (le_iff_lt_or_eq _ _).mp hb with
      | .inl hlt => le_of_lt (by rw [add_comm _ (y.seq n), add_comm (invSucc l) (y.seq n)]; exact OrderedField.add_lt_add_left hlt (y.seq n))
      | .inr heq => heq ▸ le_refl _
    rw [add_assoc, neg_add_cancel, add_zero, add_comm (invSucc l) (y.seq n)] at hstep
    exact hstep

/-! ## 4. Fast Dyadic Real Completion `UDyadicReal` & Rule-5 `SetoidIso` with `CauchyReal` -/

/-- Exact rational evaluation `(p - n) / 2^e` of a fast dyadic fraction `d : UDyadicFrac`. -/
def uDyadicFracToRat (d : UDyadicFrac) : FieldLeanRat :=
  (ratNatCast d.num.pos - ratNatCast d.num.neg) * inv (ratNatCast (2 ^ d.exp))

theorem uDyadicPow2_ne_zero (e : Nat) : ratNatCast (2 ^ e) ≠ 0 := by
  have hp : 0 < 2 ^ e := by
    induction e with
    | zero => exact Nat.zero_lt_succ 0
    | succ e ih =>
      show 0 < 2 ^ e * 2
      cases h : 2 ^ e with
      | zero => rw [h] at ih; exact nomatch ih
      | succ m => exact Nat.zero_lt_succ _
  cases h2 : 2 ^ e with
  | zero => rw [h2] at hp; exact nomatch hp
  | succ m => exact ratNatCast_ne_zero m

theorem uDyadicPow2_pos (e : Nat) : (0 : FieldLeanRat) < ratNatCast (2 ^ e) := by
  have hp : 0 < 2 ^ e := by
    induction e with
    | zero => exact Nat.zero_lt_succ 0
    | succ e ih =>
      show 0 < 2 ^ e * 2
      cases h : 2 ^ e with
      | zero => rw [h] at ih; exact nomatch ih
      | succ m => exact Nat.zero_lt_succ _
  cases h2 : 2 ^ e with
  | zero => rw [h2] at hp; exact nomatch hp
  | succ m => exact ratNatCast_pos m

/-- **Fast Dyadic Real (`UDyadicReal`)**:
    Regular Cauchy sequence of binary mantissa-exponent fractions `seq : ℕ → UDyadicFrac` (`ℤ[1/2]`)
    converging at exponential dyadic rate `1 / 2^k` (`0` axioms). -/
structure UDyadicReal : Type where
  seq    : Nat → UDyadicFrac
  mod    : Nat → Nat
  cauchy : ∀ (k m n : Nat), mod k ≤ m → mod k ≤ n →
    ratAbs (uDyadicFracToRat (seq m) - uDyadicFracToRat (seq n)) ≤ inv (ratNatCast (2 ^ k))

def UDyadicRealSetoid : SetoidCarrier.{0} where
  Carrier := UDyadicReal
  equiv   := fun x y =>
    ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ratAbs (uDyadicFracToRat (x.seq n) - uDyadicFracToRat (y.seq n)) ≤ invSucc k
  refl    := fun x k => ⟨0, fun n _ => by rw [sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩
  symm    := fun h k =>
    let ⟨N, hN⟩ := h k
    ⟨N, fun n hn => by rw [ratAbs_sub_comm]; exact hN n hn⟩
  trans   := fun {x y z} hxy hyz k =>
    let ⟨N1, h1⟩ := hxy (2 * k + 1)
    let ⟨N2, h2⟩ := hyz (2 * k + 1)
    ⟨natMax N1 N2, fun n hn => by
      have htri := ratAbs_sub_le
        (uDyadicFracToRat (x.seq n)) (uDyadicFracToRat (y.seq n)) (uDyadicFracToRat (z.seq n))
      have ha := h1 n (Nat.le_trans (le_natMax_left N1 N2) hn)
      have hb := h2 n (Nat.le_trans (le_natMax_right N1 N2) hn)
      have hle_trans : ∀ {a b c : FieldLeanRat}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
        match (le_iff_lt_or_eq a b).mp hab, (le_iff_lt_or_eq b c).mp hbc with
        | .inl a1, .inl a2 => le_of_lt (OrderedField.lt_trans a1 a2)
        | .inl a1, .inr a2 => le_of_lt (by rw [← a2]; exact a1)
        | .inr a1, .inl a2 => le_of_lt (by rw [a1]; exact a2)
        | .inr a1, .inr a2 => by rw [a1, a2]; exact le_refl c
      have hs1 : ratAbs (uDyadicFracToRat (x.seq n) - uDyadicFracToRat (y.seq n)) +
                 ratAbs (uDyadicFracToRat (y.seq n) - uDyadicFracToRat (z.seq n)) ≤
                 invSucc (2 * k + 1) + invSucc (2 * k + 1) :=
        hle_trans
          (match (le_iff_lt_or_eq _ _).mp ha with
           | .inl h => le_of_lt (by rw [add_comm _ (ratAbs _), add_comm (invSucc _) (ratAbs _)]; exact OrderedField.add_lt_add_left h _)
           | .inr h => h ▸ le_refl _)
          (match (le_iff_lt_or_eq _ _).mp hb with
           | .inl h => le_of_lt (OrderedField.add_lt_add_left h _)
           | .inr h => h ▸ le_refl _)
      rw [invSucc_add_invSucc_eq k] at hs1
      exact hle_trans htri hs1⟩

theorem uInvPow2_le_invSucc (k : Nat) :
    inv (ratNatCast (2 ^ k)) ≤ invSucc k := by
  have hk_le : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => exact Nat.le_refl 1
    | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        change 2 ^ k * 2 = 2 ^ k + 2 ^ k
        rw [Nat.mul_succ, Nat.mul_one]
      rw [hpow]
      exact Nat.add_le_add ih (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) ih)
  rw [invSucc_eq_inv]
  have hmono : ratNatCast (k + 1) ≤ ratNatCast (2 ^ k) := ratNatCast_le_mono hk_le
  -- `0 < ratNatCast (k + 1) ≤ ratNatCast (2 ^ k) ⟹ inv (2^k) ≤ inv (k+1)`
  cases (le_iff_lt_or_eq _ _).mp hmono with
  | inr heq => rw [heq]; exact le_refl _
  | inl hlt =>
    have hp1 : 0 < inv (ratNatCast (k + 1)) := inv_pos (ratNatCast_pos k)
    have hp2 : 0 < inv (ratNatCast (2 ^ k)) := inv_pos (uDyadicPow2_pos k)
    have hm1 := mul_lt_mul_of_pos_right hlt (OrderedField.mul_pos hp1 hp2)
    rw [← mul_assoc, mul_inv_cancel (ratNatCast_ne_zero k), one_mul,
        mul_comm (inv (ratNatCast (k + 1))), ← mul_assoc,
        mul_inv_cancel (uDyadicPow2_ne_zero k), one_mul] at hm1
    exact le_of_lt hm1

/-- Forward map `UDyadicReal → CauchyReal` (`1 / 2^k ≤ 1 / (k + 1)`). -/
def uDyadicRealToCauchyReal (x : UDyadicReal) : CauchyReal where
  seq := fun n => uDyadicFracToRat (x.seq n)
  mod := x.mod
  cauchy := fun k m n hm hn =>
    have h1 := x.cauchy k m n hm hn
    have h2 := uInvPow2_le_invSucc k
    match (le_iff_lt_or_eq _ _).mp h1, (le_iff_lt_or_eq _ _).mp h2 with
    | .inl a1, .inl a2 => le_of_lt (OrderedField.lt_trans a1 a2)
    | .inl a1, .inr a2 => le_of_lt (a2 ▸ a1)
    | .inr a1, .inl a2 => le_of_lt (a1 ▸ a2)
    | .inr a1, .inr a2 => (a1.trans a2) ▸ le_refl _

/-- Zero-axiom binary truncation `uRatTruncDyadic q e` using `FieldLean.Core.uDiv`:
    approximates any `q : FieldLeanRat` by a `UDyadicFrac` at exponent `e` within `1 / 2^e`! -/
def uRatTruncDyadic (q : FieldLeanRat) (e : Nat) : UDyadicFrac :=
  let m := uDiv (q.num.natAbs * (2 ^ e)) q.den
  match q.num with
  | .ofNat _   => ⟨⟨m, 0⟩, e⟩
  | .negSucc _ => ⟨⟨0, m⟩, e⟩

theorem uRatTruncDyadic_error (q : FieldLeanRat) (e : Nat) :
    ratAbs (uDyadicFracToRat (uRatTruncDyadic q e) - q) ≤ inv (ratNatCast (2 ^ e)) := by
  let a := q.num.natAbs * (2 ^ e)
  let m := uDiv a q.den
  let rem := uMod a q.den
  have hdm : q.den * m + rem = a ∧ rem < q.den := uDivMod_spec a q.den q.den_pos
  have hd_pos : (0 : FieldLeanRat) < ratNatCast q.den := by
    cases hd : q.den with
    | zero => have hp := q.den_pos; rw [hd] at hp; exact nomatch hp
    | succ d' => exact ratNatCast_pos d'
  have hd_ne : ratNatCast q.den ≠ 0 := ne_of_gt hd_pos
  -- Relate `q` directly to `(± ratNatCast q.num.natAbs) * inv (ratNatCast q.den)`!
  have hq_abs : ratNatCast q.num.natAbs * inv (ratNatCast q.den) = ratAbs q := by
    have hsame : ∀ t : Nat, ratNatCast t = ratOfNat t := fun t => by
      have hs : ∀ s : Nat, ratNatCast s = fieldNatCast (F := FieldLeanRat) s := fun s => by
        induction s with
        | zero => rfl
        | succ s ihs => show ratNatCast s + 1 = fieldNatCast s + 1; rw [ihs]
      rw [hs t, fieldNatCast_rat_eq_ratOfNat t]
    have habs_parts : (ratAbs q).num = Int.ofNat q.num.natAbs ∧ (ratAbs q).den = q.den := by
      cases hnum : q.num with
      | ofNat k =>
        have hq_nn : 0 ≤ q := by
          rcases OrderedField.lt_trichotomy q 0 with hn | h0 | hp
          · have hlt_int : q.num * Int.ofNat 1 < 0 * Int.ofNat q.den := hn
            rw [hnum] at hlt_int
            have h1 : Int.ofNat k * Int.ofNat 1 = Int.ofNat k := by
              change Int.ofNat (k * 1) = Int.ofNat k; rw [uNat_mul_one]
            have h2 : (0 : Int) * Int.ofNat q.den = 0 := by
              change Int.ofNat (0 * q.den) = Int.ofNat 0; rw [uNat_zero_mul]
            rw [h1, h2] at hlt_int
            exact nomatch hlt_int
          · rw [h0]; exact le_refl 0
          · exact le_of_lt hp
        rw [ratAbs_of_nonneg hq_nn, hnum]
        exact ⟨rfl, rfl⟩
      | negSucc k =>
        have hq_neg : q < 0 := by
          show q.num * Int.ofNat 1 < 0 * Int.ofNat q.den
          have h1 : q.num * Int.ofNat 1 = Int.negSucc k := by
            rw [hnum]; change Int.negOfNat (k.succ * 1) = Int.negSucc k; rw [uNat_mul_one]; rfl
          have h2 : (0 : Int) * Int.ofNat q.den = 0 := by
            change Int.ofNat (0 * q.den) = Int.ofNat 0; rw [uNat_zero_mul]
          rw [h1, h2]
          change (0 - (Int.negSucc k + 1)).NonNeg
          cases k with
          | zero => exact Int.NonNeg.mk 0
          | succ k' =>
            have hs1 : Int.negSucc (k' + 1) + 1 = Int.negSucc k' := by
              change Int.subNatNat 1 (k' + 2) = Int.negSucc k'; unfold Int.subNatNat; rfl
            rw [hs1]
            change (Int.ofNat (0 + (k' + 1))).NonNeg
            rw [uNat_zero_add]; exact Int.NonNeg.mk (k' + 1)
        have hneg_parts : (-q).num = -q.num ∧ (-q).den = q.den := ⟨rfl, rfl⟩
        rw [ratAbs_of_neg hq_neg, hneg_parts.1, hneg_parts.2, hnum]
        exact ⟨rfl, rfl⟩
    have hq_den : ratAbs q * ratNatCast q.den = ratNatCast q.num.natAbs := by
      rw [hsame q.den, hsame q.num.natAbs]
      apply Eq.symm
      refine FieldLeanRat.eq_mkRat_of_cross_mul
        (by change 0 < (ratAbs q).den * 1; rw [uNat_mul_one]; exact (ratAbs q).den_pos) ?_
      show Int.ofNat q.num.natAbs * Int.ofNat ((ratAbs q).den * 1) =
           ((ratAbs q).num * Int.ofNat q.den) * Int.ofNat 1
      rw [habs_parts.1, habs_parts.2, uNat_mul_one]
      change Int.ofNat (q.num.natAbs * q.den) = Int.ofNat ((q.num.natAbs * q.den) * 1)
      rw [uNat_mul_one]
    have hm := congrArg (· * inv (ratNatCast q.den)) hq_den
    dsimp only at hm
    rw [mul_assoc, mul_inv_cancel hd_ne, mul_one] at hm
    exact hm.symm
  -- From `q.den * m + rem = q.num.natAbs * 2^e` and `0 ≤ rem ≤ q.den`,
  -- `|ratNatCast m * inv (2^e) - ratAbs q| = ratNatCast rem * inv q.den * inv (2^e) ≤ inv (2^e)`!
  have hrem_eq : ratAbs q - ratNatCast m * inv (ratNatCast (2 ^ e)) =
                 (ratNatCast rem * inv (ratNatCast q.den)) * inv (ratNatCast (2 ^ e)) := by
    have hcast : ratNatCast q.den * ratNatCast m + ratNatCast rem =
                 ratNatCast q.num.natAbs * ratNatCast (2 ^ e) := by
      rw [← ratNatCast_mul, ← ratNatCast_add, hdm.1, ratNatCast_mul]
    have h1 := congrArg (fun t => t * inv (ratNatCast q.den) * inv (ratNatCast (2 ^ e))) hcast
    dsimp only at h1
    rw [add_mul, mul_comm (ratNatCast q.den) (ratNatCast m), mul_assoc (ratNatCast m),
        mul_inv_cancel hd_ne, mul_one, add_mul,
        mul_comm (ratNatCast q.num.natAbs) (ratNatCast (2 ^ e)),
        mul_assoc (ratNatCast (2 ^ e)), hq_abs,
        mul_comm (ratNatCast (2 ^ e)) (ratAbs q),
        mul_assoc (ratAbs q), mul_inv_cancel (uDyadicPow2_ne_zero e), mul_one] at h1
    have h2 := congrArg (fun t => t - ratNatCast m * inv (ratNatCast (2 ^ e))) h1
    dsimp only at h2
    rw [add_comm (ratNatCast m * inv (ratNatCast (2 ^ e))), add_sub_cancel] at h2
    exact h2.symm
  have hrem_nn : 0 ≤ (ratNatCast rem * inv (ratNatCast q.den)) * inv (ratNatCast (2 ^ e)) :=
    mul_nonneg (mul_nonneg (ratNatCast_nonneg rem) (le_of_lt (inv_pos hd_pos)))
               (le_of_lt (inv_pos (uDyadicPow2_pos e)))
  have hrem_ub : (ratNatCast rem * inv (ratNatCast q.den)) * inv (ratNatCast (2 ^ e)) ≤
                 inv (ratNatCast (2 ^ e)) := by
    have hle1 : ratNatCast rem ≤ ratNatCast q.den := ratNatCast_le_mono (Nat.le_of_lt hdm.2)
    have hle2 : ratNatCast rem * inv (ratNatCast q.den) ≤ 1 := by
      have hs : ratNatCast rem * inv (ratNatCast q.den) ≤ ratNatCast q.den * inv (ratNatCast q.den) :=
        match (le_iff_lt_or_eq _ _).mp hle1 with
        | .inl hlt => le_of_lt (mul_lt_mul_of_pos_right hlt (inv_pos hd_pos))
        | .inr heq => heq ▸ le_refl _
      rw [mul_inv_cancel hd_ne] at hs
      exact hs
    have hs2 : (ratNatCast rem * inv (ratNatCast q.den)) * inv (ratNatCast (2 ^ e)) ≤
               1 * inv (ratNatCast (2 ^ e)) :=
      match (le_iff_lt_or_eq _ _).mp hle2 with
      | .inl hlt => le_of_lt (mul_lt_mul_of_pos_right hlt (inv_pos (uDyadicPow2_pos e)))
      | .inr heq => heq ▸ le_refl _
    rw [one_mul] at hs2
    exact hs2
  unfold uRatTruncDyadic uDyadicFracToRat
  cases hnum : q.num with
  | ofNat k =>
    dsimp only
    rw [ratNatCast_zero, sub_zero]
    have hq_pos_eq : ratAbs q = q := by
      rcases OrderedField.lt_trichotomy q 0 with hn | h0 | hp
      · have hlt_int : q.num * Int.ofNat 1 < 0 * Int.ofNat q.den := hn
        rw [hnum] at hlt_int
        have h1 : Int.ofNat k * Int.ofNat 1 = Int.ofNat k := by
          change Int.ofNat (k * 1) = Int.ofNat k; rw [uNat_mul_one]
        have h0m : (0 : Int) * Int.ofNat q.den = 0 := by
          change Int.ofNat (0 * q.den) = Int.ofNat 0; rw [uNat_zero_mul]
        rw [h1, h0m] at hlt_int
        exact nomatch hlt_int
      · rw [h0, ratAbs_zero]
      · exact ratAbs_of_nonneg (le_of_lt hp)
    have hfold : ratNatCast (uDiv ((Int.ofNat k).natAbs * 2 ^ e) q.den) = ratNatCast m := by
      show ratNatCast (uDiv ((Int.ofNat k).natAbs * 2 ^ e) q.den) = ratNatCast (uDiv (q.num.natAbs * 2 ^ e) q.den)
      rw [hnum]
    rw [hfold, ratAbs_sub_comm, ← hq_pos_eq, hrem_eq, ratAbs_of_nonneg hrem_nn]
    exact hrem_ub
  | negSucc k =>
    dsimp only
    rw [ratNatCast_zero]
    have hfold : ratNatCast (uDiv ((Int.negSucc k).natAbs * 2 ^ e) q.den) = ratNatCast m := by
      show ratNatCast (uDiv ((Int.negSucc k).natAbs * 2 ^ e) q.den) = ratNatCast (uDiv (q.num.natAbs * 2 ^ e) q.den)
      rw [hnum]
    rw [hfold, sub_eq_add_neg 0 (ratNatCast m), zero_add, neg_mul]
    have hq_neg_eq : ratAbs q = -q := by
      apply ratAbs_of_neg
      show q.num * Int.ofNat 1 < 0 * Int.ofNat q.den
      have h1 : q.num * Int.ofNat 1 = Int.negSucc k := by
        rw [hnum]; change Int.negOfNat (k.succ * 1) = Int.negSucc k; rw [uNat_mul_one]; rfl
      have h2 : (0 : Int) * Int.ofNat q.den = 0 := by
        change Int.ofNat (0 * q.den) = Int.ofNat 0; rw [uNat_zero_mul]
      rw [h1, h2]
      change (0 - (Int.negSucc k + 1)).NonNeg
      cases k with
      | zero => exact Int.NonNeg.mk 0
      | succ k' =>
        have hs1 : Int.negSucc (k' + 1) + 1 = Int.negSucc k' := by
          change Int.subNatNat 1 (k' + 2) = Int.negSucc k'
          unfold Int.subNatNat; rfl
        rw [hs1]
        change (Int.ofNat (0 + (k' + 1))).NonNeg
        rw [uNat_zero_add]; exact Int.NonNeg.mk (k' + 1)
    have hdiff_eq : -(ratNatCast m * inv (ratNatCast (2 ^ e))) - q =
                    ratAbs q - ratNatCast m * inv (ratNatCast (2 ^ e)) := by
      rw [hq_neg_eq, sub_eq_add_neg, add_comm, ← sub_eq_add_neg]
    rw [hdiff_eq, hrem_eq, ratAbs_of_nonneg hrem_nn]
    exact hrem_ub

/-- Backward map `CauchyReal → UDyadicReal`:
    At step `n`, truncates `x.seq (x.mod (2^(n+2)))` to dyadic precision `2^(n+2)`! -/
def uCauchyRealToDyadicReal (x : CauchyReal) : UDyadicReal where
  seq := fun n => uRatTruncDyadic (x.seq (x.mod (2 ^ (n + 2)))) (n + 2)
  mod := fun k => k
  cauchy := fun k m n hm hn => by
    have h2pow_mono : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun {a b} hab => by
      induction hab with
      | refl => exact Nat.le_refl _
      | @step r _ ih =>
        exact Nat.le_trans ih (by
          show 2 ^ r ≤ 2 ^ r * 2
          rw [Nat.mul_succ, Nat.mul_one]
          exact Nat.le_add_right _ _)
    let im := x.mod (2 ^ (m + 2))
    let in_ := x.mod (2 ^ (n + 2))
    let dm := uRatTruncDyadic (x.seq im) (m + 2)
    let dn := uRatTruncDyadic (x.seq in_) (n + 2)
    change ratAbs (uDyadicFracToRat dm - uDyadicFracToRat dn) ≤ inv (ratNatCast (2 ^ k))
    have hle_trans : ∀ {a b c : FieldLeanRat}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
      match (le_iff_lt_or_eq a b).mp hab, (le_iff_lt_or_eq b c).mp hbc with
      | .inl a1, .inl a2 => le_of_lt (OrderedField.lt_trans a1 a2)
      | .inl a1, .inr a2 => le_of_lt (by rw [← a2]; exact a1)
      | .inr a1, .inl a2 => le_of_lt (by rw [a1]; exact a2)
      | .inr a1, .inr a2 => by rw [a1, a2]; exact le_refl c
    have hadd_le : ∀ {a b c d : FieldLeanRat}, a ≤ b → c ≤ d → a + c ≤ b + d := fun {a b c d} hab hcd =>
      have s1 : a + c ≤ b + c :=
        match (le_iff_lt_or_eq a b).mp hab with
        | .inl h => le_of_lt (by rw [add_comm a c, add_comm b c]; exact OrderedField.add_lt_add_left h c)
        | .inr h => by rw [h]; exact le_refl (b + c)
      have s2 : b + c ≤ b + d :=
        match (le_iff_lt_or_eq c d).mp hcd with
        | .inl h => le_of_lt (OrderedField.add_lt_add_left h b)
        | .inr h => by rw [h]; exact le_refl (b + d)
      hle_trans s1 s2
    have hpow_mono : ∀ {a b : Nat}, a ≤ b → inv (ratNatCast (2 ^ b)) ≤ inv (ratNatCast (2 ^ a)) :=
      fun {a b} hab => by
        have h2le : 2 ^ a ≤ 2 ^ b := h2pow_mono hab
        cases (le_iff_lt_or_eq _ _).mp (ratNatCast_le_mono h2le) with
        | inr heq => rw [heq]; exact le_refl _
        | inl hlt =>
          have hp1 := inv_pos (uDyadicPow2_pos a)
          have hp2 := inv_pos (uDyadicPow2_pos b)
          have hm1 := mul_lt_mul_of_pos_right hlt (OrderedField.mul_pos hp1 hp2)
          rw [← mul_assoc, mul_inv_cancel (uDyadicPow2_ne_zero a), one_mul,
              mul_comm (inv (ratNatCast (2 ^ a))), ← mul_assoc,
              mul_inv_cancel (uDyadicPow2_ne_zero b), one_mul] at hm1
          exact le_of_lt hm1
    have h1 : ratAbs (uDyadicFracToRat dm - x.seq im) ≤ inv (ratNatCast (2 ^ (k + 2))) :=
      hle_trans (uRatTruncDyadic_error (x.seq im) (m + 2)) (hpow_mono (Nat.add_le_add_right hm 2))
    have h3 : ratAbs (x.seq in_ - uDyadicFracToRat dn) ≤ inv (ratNatCast (2 ^ (k + 2))) := by
      rw [ratAbs_sub_comm]
      exact hle_trans (uRatTruncDyadic_error (x.seq in_) (n + 2)) (hpow_mono (Nat.add_le_add_right hn 2))
    let j := 2 ^ (k + 2)
    let r := natMax3 im in_ (x.mod j)
    have him_j : invSucc (2 ^ (m + 2)) ≤ inv (ratNatCast (2 ^ (k + 2))) := by
      have hm_le : 2 ^ (k + 2) ≤ 2 ^ (m + 2) + 1 :=
        Nat.le_trans (h2pow_mono (Nat.add_le_add_right hm 2)) (Nat.le_succ _)
      rw [invSucc_eq_inv]
      cases (le_iff_lt_or_eq _ _).mp (ratNatCast_le_mono hm_le) with
      | inr heq => rw [← heq]; exact le_refl _
      | inl hlt =>
        have hp1 := inv_pos (uDyadicPow2_pos (k + 2))
        have hp2 := inv_pos (ratNatCast_pos (2 ^ (m + 2)))
        have hm1 := mul_lt_mul_of_pos_right hlt (OrderedField.mul_pos hp1 hp2)
        rw [← mul_assoc, mul_inv_cancel (uDyadicPow2_ne_zero (k + 2)), one_mul,
            mul_comm (inv (ratNatCast (2 ^ (k + 2)))), ← mul_assoc,
            mul_inv_cancel (ratNatCast_ne_zero (2 ^ (m + 2))), one_mul] at hm1
        exact le_of_lt hm1
    have hin_j : invSucc (2 ^ (n + 2)) ≤ inv (ratNatCast (2 ^ (k + 2))) := by
      have hn_le : 2 ^ (k + 2) ≤ 2 ^ (n + 2) + 1 :=
        Nat.le_trans (h2pow_mono (Nat.add_le_add_right hn 2)) (Nat.le_succ _)
      rw [invSucc_eq_inv]
      cases (le_iff_lt_or_eq _ _).mp (ratNatCast_le_mono hn_le) with
      | inr heq => rw [← heq]; exact le_refl _
      | inl hlt =>
        have hp1 := inv_pos (uDyadicPow2_pos (k + 2))
        have hp2 := inv_pos (ratNatCast_pos (2 ^ (n + 2)))
        have hm1 := mul_lt_mul_of_pos_right hlt (OrderedField.mul_pos hp1 hp2)
        rw [← mul_assoc, mul_inv_cancel (uDyadicPow2_ne_zero (k + 2)), one_mul,
            mul_comm (inv (ratNatCast (2 ^ (k + 2)))), ← mul_assoc,
            mul_inv_cancel (ratNatCast_ne_zero (2 ^ (n + 2))), one_mul] at hm1
        exact le_of_lt hm1
    have h2a : ratAbs (x.seq im - x.seq r) ≤ inv (ratNatCast (2 ^ (k + 2))) :=
      hle_trans (x.cauchy (2 ^ (m + 2)) im r (Nat.le_refl _) (le_natMax3_1 _ _ _)) him_j
    have h2b : ratAbs (x.seq r - x.seq in_) ≤ inv (ratNatCast (2 ^ (k + 2))) :=
      hle_trans (x.cauchy (2 ^ (n + 2)) r in_ (le_natMax3_2 _ _ _) (Nat.le_refl _)) hin_j
    have h2 : ratAbs (x.seq im - x.seq in_) ≤
              inv (ratNatCast (2 ^ (k + 2))) + inv (ratNatCast (2 ^ (k + 2))) :=
      hle_trans (ratAbs_sub_le _ (x.seq r) _) (hadd_le h2a h2b)
    have htot : ratAbs (uDyadicFracToRat dm - uDyadicFracToRat dn) ≤
        (inv (ratNatCast (2 ^ (k + 2))) +
         (inv (ratNatCast (2 ^ (k + 2))) + inv (ratNatCast (2 ^ (k + 2))))) +
        inv (ratNatCast (2 ^ (k + 2))) :=
      hle_trans (ratAbs_sub_le _ (x.seq in_) _)
        (hadd_le (hle_trans (ratAbs_sub_le _ (x.seq im) _) (hadd_le h1 h2)) h3)
    have h4 : (inv (ratNatCast (2 ^ (k + 2))) +
               (inv (ratNatCast (2 ^ (k + 2))) + inv (ratNatCast (2 ^ (k + 2))))) +
              inv (ratNatCast (2 ^ (k + 2))) = inv (ratNatCast (2 ^ k)) := by
      let u := inv (ratNatCast (2 ^ (k + 2)))
      have hsum4 : (u + (u + u)) + u = ratNatCast 4 * u := by
        rw [ratNatCast_succ, ratNatCast_succ, ratNatCast_succ, ratNatCast_succ, ratNatCast_zero,
            zero_add, add_mul, add_mul, add_mul, one_mul, add_assoc u u u]
      have hpow4 : ratNatCast (2 ^ (k + 2)) = ratNatCast (2 ^ k) * ratNatCast 4 := by
        change ratNatCast ((2 ^ k * 2) * 2) = ratNatCast (2 ^ k) * ratNatCast (2 * 2)
        rw [ratNatCast_mul, ratNatCast_mul, ratNatCast_mul, mul_assoc]
      rw [hsum4]
      show ratNatCast 4 * inv (ratNatCast (2 ^ (k + 2))) = inv (ratNatCast (2 ^ k))
      rw [hpow4,
          AlgebraStd.SharedLemmas.of_mul_inv_rev _ _ (uDyadicPow2_ne_zero k) (ratNatCast_ne_zero 3),
          ← mul_assoc, mul_inv_cancel (ratNatCast_ne_zero 3), one_mul]
    rw [h4] at htot
    exact htot

/-- Round-trip convergence `uDyadicRealToCauchyReal (uCauchyRealToDyadicReal x) ≈ᵣ x` (`0` axioms). -/
theorem uDyadicReal_right_inv (x : CauchyReal) :
    uDyadicRealToCauchyReal (uCauchyRealToDyadicReal x) ≈ᵣ x := fun k => by
  let j := 3 * k + 2
  refine ⟨natMax j (x.mod j), fun n hn => ?_⟩
  let ix := x.mod (2 ^ (n + 2))
  let dx := uRatTruncDyadic (x.seq ix) (n + 2)
  have hseq : (uDyadicRealToCauchyReal (uCauchyRealToDyadicReal x)).seq n = uDyadicFracToRat dx := rfl
  rw [hseq]
  have hnj : j ≤ n := Nat.le_trans (le_natMax_left _ _) hn
  have hnxm : x.mod j ≤ n := Nat.le_trans (le_natMax_right _ _) hn
  have hle_trans : ∀ {a b c : FieldLeanRat}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
    match (le_iff_lt_or_eq a b).mp hab, (le_iff_lt_or_eq b c).mp hbc with
    | .inl a1, .inl a2 => le_of_lt (OrderedField.lt_trans a1 a2)
    | .inl a1, .inr a2 => le_of_lt (by rw [← a2]; exact a1)
    | .inr a1, .inl a2 => le_of_lt (by rw [a1]; exact a2)
    | .inr a1, .inr a2 => by rw [a1, a2]; exact le_refl c
  have hadd_le : ∀ {a b c d : FieldLeanRat}, a ≤ b → c ≤ d → a + c ≤ b + d := fun {a b c d} hab hcd =>
    have s1 : a + c ≤ b + c :=
      match (le_iff_lt_or_eq a b).mp hab with
      | .inl h => le_of_lt (by rw [add_comm a c, add_comm b c]; exact OrderedField.add_lt_add_left h c)
      | .inr h => by rw [h]; exact le_refl (b + c)
    have s2 : b + c ≤ b + d :=
      match (le_iff_lt_or_eq c d).mp hcd with
      | .inl h => le_of_lt (OrderedField.add_lt_add_left h b)
      | .inr h => by rw [h]; exact le_refl (b + d)
    hle_trans s1 s2
  have hj_le_n2 : j ≤ n + 2 := Nat.le_trans hnj (Nat.le_add_right n 2)
  have h1 : ratAbs (uDyadicFracToRat dx - x.seq ix) ≤ invSucc j :=
    hle_trans (uRatTruncDyadic_error (x.seq ix) (n + 2))
      (hle_trans (uInvPow2_le_invSucc (n + 2)) (invSucc_le_invSucc hj_le_n2))
  let r := natMax ix n
  have hj_le_pow : j ≤ 2 ^ (n + 2) := by
    have hpow : (n + 2) + 1 ≤ 2 ^ (n + 2) := by
      let t := n + 2
      show t + 1 ≤ 2 ^ t
      induction t with
      | zero => exact Nat.le_refl 1
      | succ t ih =>
        have hp : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by
          change 2 ^ t * 2 = 2 ^ t + 2 ^ t; rw [Nat.mul_succ, Nat.mul_one]
        rw [hp]; exact Nat.add_le_add ih (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le t)) ih)
    exact Nat.le_trans hj_le_n2 (Nat.le_trans (Nat.le_succ _) hpow)
  have h2 : ratAbs (x.seq ix - x.seq r) ≤ invSucc j :=
    hle_trans (x.cauchy (2 ^ (n + 2)) ix r (Nat.le_refl _) (le_natMax_left ix n))
              (invSucc_le_invSucc hj_le_pow)
  have h3 : ratAbs (x.seq r - x.seq n) ≤ invSucc j :=
    x.cauchy j r n (Nat.le_trans hnxm (le_natMax_right ix n)) hnxm
  have htot : ratAbs (uDyadicFracToRat dx - x.seq n) ≤ invSucc j + (invSucc j + invSucc j) :=
    hle_trans (ratAbs_sub_le _ (x.seq ix) _)
      (hadd_le h1 (hle_trans (ratAbs_sub_le _ (x.seq r) _) (hadd_le h2 h3)))
  rw [← add_assoc, invSucc_add3_eq k] at htot
  exact htot

theorem uDyadicReal_equiv_iff (a b : UDyadicReal) :
    UDyadicRealSetoid.equiv a b ↔ (uDyadicRealToCauchyReal a ≈ᵣ uDyadicRealToCauchyReal b) :=
  Iff.rfl

/-- **Rule-5 Constructive `SetoidIso` (`UDyadicRealSetoid ≅ uCauchyRealSetoid`)**:
    Fast dyadic Cauchy reals over `ℤ[1/2]` and rational Bishop–Bridges `CauchyReal`s are `0`-axiom
    isomorphic, transporting 100% of `∀/∃` extensional theorems via `transport_forall_iff` & `transport_exists_iff`! -/
def uDyadicRealIsoCauchyReal : SetoidIso UDyadicRealSetoid uCauchyRealSetoid where
  fwd :=
    { toFun := uDyadicRealToCauchyReal
      congr := fun {a b} h => (uDyadicReal_equiv_iff a b).mp h }
  bwd :=
    { toFun := uCauchyRealToDyadicReal
      congr := fun {x y} hxy =>
        (uDyadicReal_equiv_iff _ _).mpr
          (realEquiv_trans (uDyadicReal_right_inv x)
            (realEquiv_trans hxy (realEquiv_symm (uDyadicReal_right_inv y)))) }
  left_inv  := fun d => (uDyadicReal_equiv_iff _ _).mpr (uDyadicReal_right_inv (uDyadicRealToCauchyReal d))
  right_inv := uDyadicReal_right_inv

/-- **Rule-5 Algebraic SIP Structure Transport (`uDyadicRealCompleteField`)**:
    Instantiates `UDyadicReal` (`ℤ[1/2]` binary Cauchy completion) as a full zero-axiom
    `UCauchyCompleteField` (ordered field + modulus-carrying Cauchy completeness) in ONE line
    by transporting `uCauchyRealCompleteField` across `uDyadicRealIsoCauchyReal.symm`! -/
def uDyadicRealCompleteField : UCauchyCompleteField.{0, 0} UDyadicRealSetoid :=
  uCauchyCompleteField_transport uDyadicRealIsoCauchyReal.symm uCauchyRealCompleteField

/-- Certified order-preserving field isomorphism `UDyadicReal → CauchyReal` from SIP transport. -/
def uDyadicRealToCauchyRealOrderedFieldHom :
    UOrderedFieldHom uDyadicRealCompleteField.toUSetoidOrderedField uCauchyRealOrderedField :=
  uSetoidOrderedField_transport_bwdHom uDyadicRealIsoCauchyReal.symm uCauchyRealOrderedField

/-- Certified inverse order-preserving field isomorphism `CauchyReal → UDyadicReal` from SIP transport. -/
def uCauchyRealToDyadicRealOrderedFieldHom :
    UOrderedFieldHom uCauchyRealOrderedField uDyadicRealCompleteField.toUSetoidOrderedField :=
  uSetoidOrderedField_transport_fwdHom uDyadicRealIsoCauchyReal.symm uCauchyRealOrderedField

/-- **Definitional Canonicity Witness (`uDyadicRealCompleteField_and_hensel_compute_by_rfl`)**:
    Because algebraic SIP transport (`uSetoidCommRing_transport`, `uCauchyCompleteField_transport`)
    and general polynomial Hensel lifting (`uPadicSqrt2InZ7`) traverse **zero axioms** (`0 Quot.sound`,
    `0 propext`, `0 Classical.choice` — avoiding stuck `Eq.rec w (Quot.sound h)` eliminations into `Type`),
    transported `Type`-valued operations, Cauchy-sequence terms, and $p$-adic approximants compute to
    concrete Grothendieck integer pairs by pure kernel `rfl`
    ($(3-1)(4-1) \mapsto 13-7=6$; $1_{\mathbb{R}_2,0} \mapsto 4/2^2=1$; $\sqrt{2}\bmod 7^2 \mapsto 12-2=10$)! -/
theorem uDyadicRealCompleteField_and_hensel_compute_by_rfl :
    (FieldLean.Core.uSetoidCommRing_transport uGrothIntIsoZPair FieldLean.Core.UGrothIntRing).mul
      ⟨3, 1⟩ ⟨4, 1⟩ = ⟨13, 7⟩ ∧
    uDyadicRealCompleteField.one.seq 0 = ⟨⟨4, 0⟩, 2⟩ ∧
    FieldLean.Core.uPadicSqrt2InZ7.approx 1 = ⟨12, 2⟩ ∧
    FieldLean.Core.uPadicSqrt17InZ2.approx 2 = ⟨9, 32⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Constructive Continuum Maslov Dequantization (`CauchyReal → UTropical CauchyReal`) -/

/-- `(CauchyReal, +, ccRealMin)` as a `UTropValueMonoid`, generating the Continuum Tropical
    Min-Plus Semiring `UTropicalIdempSemiring uCauchyRealTropValueMonoid = (ℝ ∪ {∞}, min, +)`! -/
def uCauchyRealTropValueMonoid : UTropValueMonoid uCauchyRealSetoid where
  toUSetoidCommMonoid := uCauchyRealCommRing.toUSetoidCommMonoid
  minOp := ccRealMin
  min_congr := fun {a1 a2 b1 b2} ha hb =>
    realLe_antisymm
      (cc_le_realMin
        (realLe_trans (cc_realMin_le_left a1 b1) (realLe_of_equiv ha))
        (realLe_trans (cc_realMin_le_right a1 b1) (realLe_of_equiv hb)))
      (cc_le_realMin
        (realLe_trans (cc_realMin_le_left a2 b2) (realLe_of_equiv (realEquiv_symm ha)))
        (realLe_trans (cc_realMin_le_right a2 b2) (realLe_of_equiv (realEquiv_symm hb))))
  min_idem := fun a =>
    realLe_antisymm (cc_realMin_le_left a a) (cc_le_realMin (realLe_refl a) (realLe_refl a))
  min_comm := fun a b =>
    realLe_antisymm
      (cc_le_realMin (cc_realMin_le_right a b) (cc_realMin_le_left a b))
      (cc_le_realMin (cc_realMin_le_right b a) (cc_realMin_le_left b a))
  min_assoc := fun a b c =>
    realLe_antisymm
      (cc_le_realMin
        (realLe_trans (cc_realMin_le_left (ccRealMin a b) c) (cc_realMin_le_left a b))
        (cc_le_realMin
          (realLe_trans (cc_realMin_le_left (ccRealMin a b) c) (cc_realMin_le_right a b))
          (cc_realMin_le_right (ccRealMin a b) c)))
      (cc_le_realMin
        (cc_le_realMin
          (cc_realMin_le_left a (ccRealMin b c))
          (realLe_trans (cc_realMin_le_right a (ccRealMin b c)) (cc_realMin_le_left b c)))
        (realLe_trans (cc_realMin_le_right a (ccRealMin b c)) (cc_realMin_le_right b c)))
  add_min_left := fun c a b => by
    have h1 : realAdd c (ccRealMin a b) ≤ᵣ ccRealMin (realAdd c a) (realAdd c b) :=
      cc_le_realMin
        (realAdd_le_add (realLe_refl c) (cc_realMin_le_left a b))
        (realAdd_le_add (realLe_refl c) (cc_realMin_le_right a b))
    have hsub_a : realAdd (realNeg c) (ccRealMin (realAdd c a) (realAdd c b)) ≤ᵣ a :=
      realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realEquiv_symm (realAdd_assoc (realNeg c) c a))
          (realEquiv_trans (realAdd_congr (realNeg_add_cancel c) (realEquiv_refl a)) (realZero_add a)))
        (realAdd_le_add (realLe_refl (realNeg c)) (cc_realMin_le_left (realAdd c a) (realAdd c b)))
    have hsub_b : realAdd (realNeg c) (ccRealMin (realAdd c a) (realAdd c b)) ≤ᵣ b :=
      realLe_congr (realEquiv_refl _)
        (realEquiv_trans (realEquiv_symm (realAdd_assoc (realNeg c) c b))
          (realEquiv_trans (realAdd_congr (realNeg_add_cancel c) (realEquiv_refl b)) (realZero_add b)))
        (realAdd_le_add (realLe_refl (realNeg c)) (cc_realMin_le_right (realAdd c a) (realAdd c b)))
    have h2 : ccRealMin (realAdd c a) (realAdd c b) ≤ᵣ realAdd c (ccRealMin a b) :=
      realLe_congr
        (realEquiv_trans (realEquiv_symm (realAdd_assoc c (realNeg c) _))
          (realEquiv_trans (realAdd_congr (realAdd_neg_cancel c) (realEquiv_refl _)) (realZero_add _)))
        (realEquiv_refl _)
        (realAdd_le_add (realLe_refl c) (cc_le_realMin hsub_a hsub_b))
    exact realLe_antisymm h1 h2

/-- Continuum Tropical Idempotent Semiring `(ℝ ∪ {∞}, min, +)`. -/
def uTropicalCauchyRealSemiring : UIdempSemiring (UTropSetoid uCauchyRealSetoid) :=
  UTropicalIdempSemiring uCauchyRealTropValueMonoid

/-- Positivity of `realExp u + realExp v` in `Type 0` for Maslov Log-Sum-Exp. -/
def uRealExpSum_pos (u v : CauchyReal) : RealPos (realAdd (realExp u) (realExp v)) :=
  let hu := realExp_pos u
  let hv := realExp_pos v
  { idx   := hu.idx
    start := natMax hu.start hv.start
    bound := fun n hn => by
      have h1 : invSucc hu.idx ≤ (realExp u).seq n := hu.bound n (Nat.le_trans (le_natMax_left _ _) hn)
      have h2 : invSucc hv.idx ≤ (realExp v).seq n := hv.bound n (Nat.le_trans (le_natMax_right _ _) hn)
      have hle_trans : ∀ {a b c : FieldLeanRat}, a ≤ b → b ≤ c → a ≤ c := fun {a b c} hab hbc =>
        match (le_iff_lt_or_eq a b).mp hab, (le_iff_lt_or_eq b c).mp hbc with
        | .inl a1, .inl a2 => le_of_lt (OrderedField.lt_trans a1 a2)
        | .inl a1, .inr a2 => le_of_lt (by rw [← a2]; exact a1)
        | .inr a1, .inl a2 => le_of_lt (by rw [a1]; exact a2)
        | .inr a1, .inr a2 => by rw [a1, a2]; exact le_refl c
      have h2_nn : (0 : FieldLeanRat) ≤ (realExp v).seq n := hle_trans (invSucc_nonneg hv.idx) h2
      show invSucc hu.idx ≤ (realExp u).seq n + (realExp v).seq n
      exact hle_trans h1
        (match (le_iff_lt_or_eq 0 ((realExp v).seq n)).mp h2_nn with
         | .inl hp => le_of_lt (by have h := OrderedField.add_lt_add_left hp ((realExp u).seq n); rw [add_zero] at h; exact h)
         | .inr h0 => by rw [← h0, add_zero]; exact le_refl _) }

/-- **Constructive Continuum Maslov Dequantized Addition (`uMaslovAdd ε hε a b`)**:
    `a ⊕_ε b := -ε · ln(exp(-a/ε) + exp(-b/ε))` over `CauchyReal` for any `ε > 0` (`0` axioms)! -/
def uMaslovAdd (ε : CauchyReal) (hε : RealPos ε) (a b : CauchyReal) : CauchyReal :=
  let invε := realInvPos ε hε
  let ua := realMul (realNeg a) invε
  let ub := realMul (realNeg b) invε
  realMul (realNeg ε) (realLnPos (realAdd (realExp ua) (realExp ub)) (uRealExpSum_pos ua ub))

/-- Monotonicity of `realLnPos` on `(0, ∞)`: `u ≤ᵣ v → realLnPos u hu ≤ᵣ realLnPos v hv` (`0` axioms). -/
theorem uRealLnPos_mono {u v : CauchyReal} (hu : RealPos u) (hv : RealPos v) (huv : u ≤ᵣ v) :
    realLnPos u hu ≤ᵣ realLnPos v hv := by
  let invv := realInvPos v hv
  let hinvv : RealPos invv := realInvPos_pos v hv
  let ratio := realMul v (realInvPos u hu)
  let hrat : RealPos ratio := realMul_pos hv (realInvPos_pos u hu)
  -- `realLnPos v - realLnPos u ≈ᵣ realLnPos (v / u) ≥ᵣ 1 - u / v`!
  have hdiff : realLnPos ratio hrat ≈ᵣ realSub (realLnPos v hv) (realLnPos u hu) :=
    realEquiv_trans (realLnPos_mul v (realInvPos u hu) hv (realInvPos_pos u hu))
      (realAdd_congr (realEquiv_refl _) (realLnPos_inv u hu))
  have hgibbs := realLnPos_ge_one_sub_inv ratio hrat
  -- `inv (v / u) ≈ᵣ u / v ≤ᵣ 1` since `u ≤ᵣ v` and `1/v ≥ 0`!
  have hinv_rat : realInvPos ratio hrat ≈ᵣ realMul u invv := by
    have h1 : realMul ratio (realMul u invv) ≈ᵣ realOne :=
      realEquiv_trans
        (uCommRingNorm_decide uCauchyRealCommRing
          (uListEnv realZero [v, realInvPos u hu, u, invv])
          (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
          (.mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))
          (rfl : uNormRing _ = uNormRing _))
        (realEquiv_trans
          (realMul_congr (realMul_invPos_cancel v hv) (realMul_invPos_cancel u hu))
          (realMul_one realOne))
    exact realEquiv_trans
      (realEquiv_symm (realMul_one (realInvPos ratio hrat)))
      (realEquiv_trans
        (realMul_congr (realEquiv_refl _) (realEquiv_symm h1))
        (realEquiv_trans
          (realEquiv_symm (realMul_assoc (realInvPos ratio hrat) ratio _))
          (realEquiv_trans
            (realMul_congr
              (realEquiv_trans (realMul_comm _ ratio) (realMul_invPos_cancel ratio hrat))
              (realEquiv_refl _))
            (realOne_mul _))))
  have hinvv_nn : realZero ≤ᵣ invv :=
    (uRealLe_iff_not_lt realZero invv).mpr (fun hneg =>
      realLt_irrefl (realLt_trans (uRealPos_congr_type (fun k => ⟨0, fun n _ => by
        show ratAbs ((invv.seq n) - (invv.seq n + -0)) ≤ invSucc k
        rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hinvv) hneg))
  have huv_div1 : realMul u invv ≤ᵣ realOne :=
    realLe_congr (realEquiv_refl _) (realMul_invPos_cancel v hv)
      (realMul_le_mul_of_nonneg_right hinvv_nn huv)
  have h0_le_sub : realZero ≤ᵣ realSub realOne (realInvPos ratio hrat) :=
    realLe_congr (realAdd_neg_cancel (realMul u invv))
      (realSub_congr (realEquiv_refl realOne) (realEquiv_symm hinv_rat))
      (realAdd_le_add huv_div1 (realLe_refl (realNeg (realMul u invv))))
  have h0_le_diff : realZero ≤ᵣ realSub (realLnPos v hv) (realLnPos u hu) :=
    realLe_trans h0_le_sub (realLe_congr (realEquiv_refl _) hdiff hgibbs)
  exact realLe_congr (realZero_add (realLnPos u hu))
    (uCommRingNorm_decide uCauchyRealCommRing
      (uListEnv realZero [realLnPos v hv, realLnPos u hu])
      (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0)
      (rfl : uNormRing _ = uNormRing _))
    (realAdd_le_add h0_le_diff (realLe_refl (realLnPos u hu)))

/-- **Constructive Maslov Semiring Laws**: Congruence, Commutativity, Associativity & `+`-Distributivity! -/
theorem uMaslovAdd_semiring_laws (ε : CauchyReal) (hε : RealPos ε) :
    (∀ {a1 a2 b1 b2 : CauchyReal}, a1 ≈ᵣ a2 → b1 ≈ᵣ b2 →
      uMaslovAdd ε hε a1 b1 ≈ᵣ uMaslovAdd ε hε a2 b2) ∧
    (∀ a b : CauchyReal, uMaslovAdd ε hε a b ≈ᵣ uMaslovAdd ε hε b a) ∧
    (∀ a b c : CauchyReal,
      uMaslovAdd ε hε (uMaslovAdd ε hε a b) c ≈ᵣ uMaslovAdd ε hε a (uMaslovAdd ε hε b c)) ∧
    (∀ c a b : CauchyReal,
      realAdd c (uMaslovAdd ε hε a b) ≈ᵣ uMaslovAdd ε hε (realAdd c a) (realAdd c b)) := by
  let R := uCauchyRealCommRing
  let invε := realInvPos ε hε
  have hε_inv : realMul ε invε ≈ᵣ realOne := realMul_invPos_cancel ε hε
  have hexp_maslov : ∀ x y : CauchyReal,
      realExp (realMul (realNeg (uMaslovAdd ε hε x y)) invε) ≈ᵣ
      realAdd (realExp (realMul (realNeg x) invε)) (realExp (realMul (realNeg y) invε)) :=
    fun x y => by
      let ux := realMul (realNeg x) invε
      let uy := realMul (realNeg y) invε
      let s := realAdd (realExp ux) (realExp uy)
      let hs := uRealExpSum_pos ux uy
      let L := realLnPos s hs
      have harg : realMul (realNeg (realMul (realNeg ε) L)) invε ≈ᵣ L :=
        realEquiv_trans
          (uCommRingNorm_decide R (uListEnv realZero [ε, invε, L])
            (.mul (.neg (.mul (.neg (.var 0)) (.var 2))) (.var 1))
            (.mul (.mul (.var 0) (.var 1)) (.var 2))
            (rfl : uNormRing _ = uNormRing _))
          (realEquiv_trans (realMul_congr hε_inv (realEquiv_refl L)) (realOne_mul L))
      exact realEquiv_trans (realExp_congr harg) (realExp_realLnPos s hs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a1 a2 b1 b2 ha hb
    exact realMul_congr (realEquiv_refl _)
      (realLnPos_congr _ _
        (realAdd_congr
          (realExp_congr (realMul_congr (realNeg_congr ha) (realEquiv_refl invε)))
          (realExp_congr (realMul_congr (realNeg_congr hb) (realEquiv_refl invε)))))
  · intro a b
    exact realMul_congr (realEquiv_refl _)
      (realLnPos_congr _ _ (realAdd_comm _ _))
  · intro a b c
    let ua := realMul (realNeg a) invε
    let ub := realMul (realNeg b) invε
    let uc := realMul (realNeg c) invε
    exact realMul_congr (realEquiv_refl _)
      (realLnPos_congr _ _
        (realEquiv_trans
          (realAdd_congr (hexp_maslov a b) (realEquiv_refl (realExp uc)))
          (realEquiv_trans
            (realAdd_assoc (realExp ua) (realExp ub) (realExp uc))
            (realAdd_congr (realEquiv_refl (realExp ua)) (realEquiv_symm (hexp_maslov b c))))))
  · intro c a b
    let uc := realMul (realNeg c) invε
    let ua := realMul (realNeg a) invε
    let ub := realMul (realNeg b) invε
    have hsplit : ∀ x : CauchyReal,
        realExp (realMul (realNeg (realAdd c x)) invε) ≈ᵣ
        realMul (realExp uc) (realExp (realMul (realNeg x) invε)) := fun x =>
      realEquiv_trans
        (realExp_congr
          (uCommRingNorm_decide R (uListEnv realZero [c, x, invε])
            (.mul (.neg (.add (.var 0) (.var 1))) (.var 2))
            (.add (.mul (.neg (.var 0)) (.var 2)) (.mul (.neg (.var 1)) (.var 2)))
            (rfl : uNormRing _ = uNormRing _)))
        (realExp_add uc (realMul (realNeg x) invε))
    have hinside : realAdd (realExp (realMul (realNeg (realAdd c a)) invε))
                           (realExp (realMul (realNeg (realAdd c b)) invε)) ≈ᵣ
                   realMul (realExp uc) (realAdd (realExp ua) (realExp ub)) :=
      realEquiv_trans (realAdd_congr (hsplit a) (hsplit b))
        (realEquiv_symm (realLeft_distrib (realExp uc) (realExp ua) (realExp ub)))
    have hln : realLnPos _ (uRealExpSum_pos (realMul (realNeg (realAdd c a)) invε)
                                            (realMul (realNeg (realAdd c b)) invε)) ≈ᵣ
               realAdd uc (realLnPos (realAdd (realExp ua) (realExp ub)) (uRealExpSum_pos ua ub)) :=
      realEquiv_trans
        (realLnPos_congr _ (realMul_pos (realExp_pos uc) (uRealExpSum_pos ua ub)) hinside)
        (realEquiv_trans
          (realLnPos_mul (realExp uc) _ (realExp_pos uc) (uRealExpSum_pos ua ub))
          (realAdd_congr (realLnPos_realExp uc) (realEquiv_refl _)))
    have hmul_uc : realMul (realNeg ε) uc ≈ᵣ c :=
      realEquiv_trans
        (uCommRingNorm_decide R (uListEnv realZero [ε, invε, c])
          (.mul (.neg (.var 0)) (.mul (.neg (.var 2)) (.var 1)))
          (.mul (.mul (.var 0) (.var 1)) (.var 2))
          (rfl : uNormRing _ = uNormRing _))
        (realEquiv_trans (realMul_congr hε_inv (realEquiv_refl c)) (realOne_mul c))
    exact realEquiv_symm
      (realEquiv_trans
        (realMul_congr (realEquiv_refl (realNeg ε)) hln)
        (realEquiv_trans
          (realLeft_distrib (realNeg ε) uc _)
          (realAdd_congr hmul_uc (realEquiv_refl (uMaslovAdd ε hε a b)))))

/-- **Uniform Constructive Maslov Dequantization Convergence Theorem (`uMaslovAdd_dequantization_sandwich`)**:
    For EVERY temperature/scale `ε > 0` (`hε : RealPos ε`) and ALL `a, b : CauchyReal` (`0` trichotomy!):
      `ccRealMin a b - ε · ln 2 ≤ᵣ uMaslovAdd ε hε a b ≤ᵣ ccRealMin a b`,
    proving uniform `O(ε · ln 2)` convergence `lim_{ε → 0⁺} (ℝ, ⊕_ε, +) = UTropical(ℝ)`! -/
theorem uMaslovAdd_dequantization_sandwich (ε : CauchyReal) (hε : RealPos ε)
    (a b : CauchyReal) :
    let realTwo : CauchyReal := realAdd realOne realOne
    let hTwoPos : RealPos realTwo := uRealPos_congr_type (realEquiv_refl realTwo)
      ⟨0, 0, fun _ _ => by
        show invSucc 0 ≤ 1 + 1
        have hinv1 : inv (1 : FieldLeanRat) = 1 := by
          have h : inv (1 : FieldLeanRat) * 1 = 1 :=
            inv_mul_cancel (a := (1 : FieldLeanRat)) (ne_of_gt OrderedField.zero_lt_one)
          rw [mul_one] at h; exact h
        rw [invSucc_eq_inv, ratNatCast_one, hinv1]
        exact le_of_lt (by
          have h : (1 : FieldLeanRat) + 0 < 1 + 1 :=
            OrderedField.add_lt_add_left (a := (0 : FieldLeanRat)) (b := 1) OrderedField.zero_lt_one 1
          rw [add_zero] at h; exact h)⟩
    let ln2 : CauchyReal := realLnPos realTwo hTwoPos
    realSub (ccRealMin a b) (realMul ε ln2) ≤ᵣ uMaslovAdd ε hε a b ∧
    uMaslovAdd ε hε a b ≤ᵣ ccRealMin a b := by
  let R := uCauchyRealCommRing
  let realTwo : CauchyReal := realAdd realOne realOne
  let hTwoPos : RealPos realTwo := uRealPos_congr_type (realEquiv_refl realTwo)
    ⟨0, 0, fun _ _ => by
      show invSucc 0 ≤ 1 + 1
      have hinv1 : inv (1 : FieldLeanRat) = 1 := by
        have h : inv (1 : FieldLeanRat) * 1 = 1 :=
          inv_mul_cancel (a := (1 : FieldLeanRat)) (ne_of_gt OrderedField.zero_lt_one)
        rw [mul_one] at h; exact h
      rw [invSucc_eq_inv, ratNatCast_one, hinv1]
      exact le_of_lt (by
        have h : (1 : FieldLeanRat) + 0 < 1 + 1 :=
          OrderedField.add_lt_add_left (a := (0 : FieldLeanRat)) (b := 1) OrderedField.zero_lt_one 1
        rw [add_zero] at h; exact h)⟩
  let ln2 : CauchyReal := realLnPos realTwo hTwoPos
  let invε := realInvPos ε hε
  let hinvε : RealPos invε := realInvPos_pos ε hε
  have hε_nn : realZero ≤ᵣ ε :=
    (uRealLe_iff_not_lt realZero ε).mpr (fun hneg =>
      realLt_irrefl (realLt_trans (uRealPos_congr_type (fun k => ⟨0, fun _ _ => by
        show ratAbs (ε.seq _ - (ε.seq _ + -0)) ≤ invSucc k
        rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hε) hneg))
  have hinvε_nn : realZero ≤ᵣ invε :=
    (uRealLe_iff_not_lt realZero invε).mpr (fun hneg =>
      realLt_irrefl (realLt_trans (uRealPos_congr_type (fun k => ⟨0, fun _ _ => by
        show ratAbs (invε.seq _ - (invε.seq _ + -0)) ≤ invSucc k
        rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) hinvε) hneg))
  have hε_inv : realMul ε invε ≈ᵣ realOne := realMul_invPos_cancel ε hε
  have hneg_mul_le : ∀ {u v : CauchyReal}, u ≤ᵣ v → realMul (realNeg ε) v ≤ᵣ realMul (realNeg ε) u :=
    fun {u v} huv =>
      have h1 : realMul ε u ≤ᵣ realMul ε v := realMul_le_mul_of_nonneg_left hε_nn huv
      have h2 : realNeg (realMul ε v) ≤ᵣ realNeg (realMul ε u) := realLe_neg_iff.mp h1
      realLe_congr
        (uRing_neg_mul R.toUSetoidRing ε v |> realEquiv_symm)
        (uRing_neg_mul R.toUSetoidRing ε u |> realEquiv_symm)
        h2
  let ua := realMul (realNeg a) invε
  let ub := realMul (realNeg b) invε
  let sumExp := realAdd (realExp ua) (realExp ub)
  let hSumPos := uRealExpSum_pos ua ub
  -- Part 1: Upper bound `uMaslovAdd ε hε a b ≤ᵣ ccRealMin a b`
  have hub_single : ∀ (x y : CauchyReal),
      realMul (realNeg ε)
        (realLnPos (realAdd (realExp (realMul (realNeg x) invε))
                            (realExp (realMul (realNeg y) invε)))
          (uRealExpSum_pos (realMul (realNeg x) invε) (realMul (realNeg y) invε))) ≤ᵣ x :=
    fun x y => by
      let ux := realMul (realNeg x) invε
      let uy := realMul (realNeg y) invε
      have hey_nn : realZero ≤ᵣ realExp uy :=
        (uRealLe_iff_not_lt realZero (realExp uy)).mpr (fun hneg =>
          realLt_irrefl (realLt_trans (uRealPos_congr_type (fun k => ⟨0, fun _ _ => by
            show ratAbs ((realExp uy).seq _ - ((realExp uy).seq _ + -0)) ≤ invSucc k
            rw [neg_zero, add_zero, sub_self, ratAbs_zero]; exact invSucc_nonneg k⟩) (realExp_pos uy)) hneg))
      have hex_le_sum : realExp ux ≤ᵣ realAdd (realExp ux) (realExp uy) :=
        realLe_congr (realAdd_zero (realExp ux)) (realEquiv_refl _)
          (realAdd_le_add (realLe_refl (realExp ux)) hey_nn)
      have hln_le : ux ≤ᵣ realLnPos (realAdd (realExp ux) (realExp uy)) (uRealExpSum_pos ux uy) :=
        realLe_congr (realLnPos_realExp ux) (realEquiv_refl _)
          (uRealLnPos_mono (realExp_pos ux) (uRealExpSum_pos ux uy) hex_le_sum)
      have hm := hneg_mul_le hln_le
      have hrhs : realMul (realNeg ε) ux ≈ᵣ x :=
        realEquiv_trans
          (uCommRingNorm_decide R (uListEnv realZero [ε, invε, x])
            (.mul (.neg (.var 0)) (.mul (.neg (.var 2)) (.var 1)))
            (.mul (.mul (.var 0) (.var 1)) (.var 2))
            (rfl : uNormRing _ = uNormRing _))
          (realEquiv_trans (realMul_congr hε_inv (realEquiv_refl x)) (realOne_mul x))
      exact realLe_congr (realEquiv_refl _) hrhs hm
  have h_upper : uMaslovAdd ε hε a b ≤ᵣ ccRealMin a b :=
    cc_le_realMin (hub_single a b)
      (realLe_congr (realEquiv_symm ((uMaslovAdd_semiring_laws ε hε).2.1 a b))
                    (realEquiv_refl b) (hub_single b a))
  -- Part 2: Lower bound `ccRealMin a b - ε · ln 2 ≤ᵣ uMaslovAdd ε hε a b`
  let m := ccRealMin a b
  let um := realMul (realNeg m) invε
  have hua_le_um : ua ≤ᵣ um :=
    realMul_le_mul_of_nonneg_right hinvε_nn (realLe_neg_iff.mp (cc_realMin_le_left a b))
  have hub_le_um : ub ≤ᵣ um :=
    realMul_le_mul_of_nonneg_right hinvε_nn (realLe_neg_iff.mp (cc_realMin_le_right a b))
  have hsum_le_2em : sumExp ≤ᵣ realMul realTwo (realExp um) :=
    realLe_congr (realEquiv_refl sumExp)
      (uCommRingNorm_decide R (uListEnv realZero [realExp um])
        (.add (.var 0) (.var 0)) (.mul (.add .one .one) (.var 0))
        (rfl : uNormRing _ = uNormRing _))
      (realAdd_le_add (realExp_le_of_le hua_le_um) (realExp_le_of_le hub_le_um))
  have hln_sum_le : realLnPos sumExp hSumPos ≤ᵣ realAdd ln2 um :=
    realLe_congr (realEquiv_refl _)
      (realEquiv_trans
        (realLnPos_mul realTwo (realExp um) hTwoPos (realExp_pos um))
        (realAdd_congr (realEquiv_refl ln2) (realLnPos_realExp um)))
      (uRealLnPos_mono hSumPos (realMul_pos hTwoPos (realExp_pos um)) hsum_le_2em)
  have hmul_lo := hneg_mul_le hln_sum_le
  have hlhs_alg : realMul (realNeg ε) (realAdd ln2 um) ≈ᵣ realSub m (realMul ε ln2) :=
    realEquiv_trans
      (uCommRingNorm_decide R (uListEnv realZero [ε, invε, m, ln2])
        (.mul (.neg (.var 0)) (.add (.var 3) (.mul (.neg (.var 2)) (.var 1))))
        (.sub (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.var 3)))
        (rfl : uNormRing _ = uNormRing _))
      (realSub_congr
        (realEquiv_trans (realMul_congr hε_inv (realEquiv_refl m)) (realOne_mul m))
        (realEquiv_refl (realMul ε ln2)))
  exact ⟨realLe_congr hlhs_alg (realEquiv_refl _) hmul_lo, h_upper⟩

/-! ## 6. `QuadExt FieldLeanRat d ↪ CauchyReal` `UOrderedFieldHom` & Setoid-Congruent Continuum Physical Laws -/

/-- General `UOrderedFieldHom` embedding `QuadExt FieldLeanRat d` (`ℚ(√d)`) faithfully into
    `uCauchyRealOrderedField` (`0` axioms). -/
def uQuadExtRatToCauchyRealOrderedFieldHom (d : FieldLeanRat)
    [NonSquarePosClass FieldLeanRat d] :
    UOrderedFieldHom
      (@decOrderedFieldToUSetoidOrderedField (QuadExt FieldLeanRat d) inferInstance instDecidableRelLtQuadExt)
      uCauchyRealOrderedField where
  fieldHom :=
    { ringHom :=
        { map :=
            { toFun := quadExtRatToReal d
              congr := fun h => by rw [h]; exact realEquiv_refl _ }
          map_zero := quadExtRatToReal_zero d
          map_one  := quadExtRatToReal_one d
          map_add  := quadExtRatToReal_add d
          map_mul  := quadExtRatToReal_mul d }
      mapApartZero := fun {z} hz =>
        match instDecidableRelLtQuadExt (0 : QuadExt FieldLeanRat d) z with
        | isTrue hp =>
          have hp' : QuadExt.QuadPos z := by
            change QuadExt.QuadPos (QuadExt.sub z 0) at hp
            have hsub0 : QuadExt.sub z (0 : QuadExt FieldLeanRat d) = z :=
              QuadExt.ext (sub_zero z.re) (sub_zero z.im)
            rwa [hsub0] at hp
          .inl (quadExtRatToReal_pos d hp')
        | isFalse hnp =>
          match instDecidableRelLtQuadExt z (0 : QuadExt FieldLeanRat d) with
          | isTrue hn =>
            have hneg_pos : QuadExt.QuadPos (-z) := by
              change QuadExt.QuadPos (QuadExt.sub 0 z) at hn
              have hsub0 : QuadExt.sub (0 : QuadExt FieldLeanRat d) z = -z :=
                QuadExt.ext
                  (by change (0 : FieldLeanRat) - z.re = -z.re; rw [sub_eq_add_neg, zero_add])
                  (by change (0 : FieldLeanRat) - z.im = -z.im; rw [sub_eq_add_neg, zero_add])
              rw [← hsub0]
              exact hn
            .inr (uRealPos_congr_type (quadExtRatToReal_neg d z) (quadExtRatToReal_pos d hneg_pos))
          | isFalse hnn =>
            False.elim (hz.down
              (match OrderedField.lt_trichotomy (0 : QuadExt FieldLeanRat d) z with
               | .inl hp => False.elim (hnp hp)
               | .inr (.inl h0) => h0.symm
               | .inr (.inr hn) => False.elim (hnn hn))) }
  mapLt := fun {x y} hxy =>
    uRealPos_congr_type (quadExtRatToReal_sub d y x) (quadExtRatToReal_pos d hxy.down)
  mapLe := fun {_ _} hxy => quadExtRatToReal_le d hxy

def uRatSqrt2ToCauchyRealOrderedFieldHom :
    UOrderedFieldHom
      (@decOrderedFieldToUSetoidOrderedField RatSqrt2 inferInstance instDecidableRelLtQuadExt)
      uCauchyRealOrderedField :=
  uQuadExtRatToCauchyRealOrderedFieldHom 2

def uRatSqrt3ToCauchyRealOrderedFieldHom :
    UOrderedFieldHom
      (@decOrderedFieldToUSetoidOrderedField RatSqrt3 inferInstance instDecidableRelLtQuadExt)
      uCauchyRealOrderedField :=
  uQuadExtRatToCauchyRealOrderedFieldHom 3

def uRatSqrt5ToCauchyRealOrderedFieldHom :
    UOrderedFieldHom
      (@decOrderedFieldToUSetoidOrderedField RatSqrt5 inferInstance instDecidableRelLtQuadExt)
      uCauchyRealOrderedField :=
  uQuadExtRatToCauchyRealOrderedFieldHom 5

/-- Setoid congruence of constructive `realSqrt` (`a ≈ᵣ b → realSqrt a ha ≈ᵣ realSqrt b hb`). -/
theorem uRealSqrt_congr {a b : CauchyReal} (ha : realZero ≤ᵣ a) (hb : realZero ≤ᵣ b)
    (hab : a ≈ᵣ b) : realSqrt a ha ≈ᵣ realSqrt b hb := by
  let R := uCauchyRealCommRing
  let sa := realSqrt a ha
  let sb := realSqrt b hb
  have hsq : realMul sa sa ≈ᵣ realMul sb sb :=
    realEquiv_trans (realSqrt_mul_self a ha)
      (realEquiv_trans hab (realEquiv_symm (realSqrt_mul_self b hb)))
  have hkill : ∀ {u v : CauchyReal},
      realZero ≤ᵣ v → realMul u u ≈ᵣ realMul v v → RealPos (realSub u v) → False :=
    fun {u v} hv huv hpos =>
      have hv2 : realZero ≤ᵣ realAdd v v :=
        realLe_congr (realAdd_zero realZero) (realEquiv_refl _) (realAdd_le_add hv hv)
      have hsum_pos : RealPos (realAdd u v) :=
        uRealPos_congr_type
          (uCommRingNorm_decide R (uListEnv realZero [u, v])
            (.add (.sub (.var 0) (.var 1)) (.add (.var 1) (.var 1)))
            (.add (.var 0) (.var 1))
            (rfl : uNormRing _ = uNormRing _))
          (uRealPos_add_nonneg hpos hv2)
      have hprod_pos : RealPos (realMul (realSub u v) (realAdd u v)) := realMul_pos hpos hsum_pos
      have hprod_zero : realMul (realSub u v) (realAdd u v) ≈ᵣ realZero :=
        realEquiv_trans
          (uCommRingNorm_decide R (uListEnv realZero [u, v])
            (.mul (.sub (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
            (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
            (rfl : uNormRing _ = uNormRing _))
          (realEquiv_trans (realSub_congr huv (realEquiv_refl _))
            (realAdd_neg_cancel (realMul v v)))
      have hzero_pos : RealPos (realSub realZero realZero) :=
        uRealPos_congr_type
          (realEquiv_trans hprod_zero (realEquiv_symm (realAdd_neg_cancel realZero)))
          hprod_pos
      realLt_irrefl hzero_pos
  apply uRealApart_tight sa sb
  intro hap
  cases hap with
  | inl hpos => exact hkill (realSqrt_nonneg b hb) hsq hpos
  | inr hneg =>
    have hpos_ba : RealPos (realSub sb sa) :=
      uRealPos_congr_type
        (uCommRingNorm_decide R (uListEnv realZero [sa, sb])
          (.neg (.sub (.var 0) (.var 1))) (.sub (.var 1) (.var 0))
          (rfl : uNormRing _ = uNormRing _))
        hneg
    exact hkill (realSqrt_nonneg a ha) (realEquiv_symm hsq) hpos_ba

/-- Global tangent lower bound `1 + x ≤ᵣ realExp x` for **ALL** `x : CauchyReal` (`0` axioms),
    proved cleanly from `realLnPos_le_sub_one (realExp x)` and `realLnPos_realExp x`. -/
theorem uRealExp_one_add_le (x : CauchyReal) : realAdd realOne x ≤ᵣ realExp x := by
  let R := uCauchyRealCommRing
  have hln := realLnPos_le_sub_one (realExp x) (realExp_pos x)
  have hx_le : x ≤ᵣ realSub (realExp x) realOne :=
    realLe_congr (realLnPos_realExp x) (realEquiv_refl _) hln
  have hadd := realAdd_le_add (realLe_refl realOne) hx_le
  exact realLe_congr (realEquiv_refl _)
    (uCommRingNorm_decide R (uListEnv realZero [realExp x])
      (.add .one (.sub (.var 0) .one)) (.var 0)
      (rfl : uNormRing _ = uNormRing _))
    hadd

/-- Setoid-congruent continuum convex Boltzmann / exponential physical law over `CauchyReal`. -/
structure URealConvexBoltzmannExpLaw : Type where
  exp               : CauchyReal → CauchyReal
  exp_congr         : ∀ {x y : CauchyReal}, x ≈ᵣ y → exp x ≈ᵣ exp y
  exp_zero          : exp realZero ≈ᵣ realOne
  exp_add           : ∀ x y : CauchyReal, exp (realAdd x y) ≈ᵣ realMul (exp x) (exp y)
  exp_pos           : ∀ x : CauchyReal, RealPos (exp x)
  exp_strict_mono   : ∀ {x y : CauchyReal}, x <ᵣ y → exp x <ᵣ exp y
  exp_tangent_lower : ∀ x : CauchyReal, realAdd realOne x ≤ᵣ exp x

/-- Zero-axiom constructive continuum witness of `URealConvexBoltzmannExpLaw` from power-series `realExp`. -/
def uRealConvexBoltzmannExpLaw_witness : URealConvexBoltzmannExpLaw where
  exp               := realExp
  exp_congr         := realExp_congr
  exp_zero          := realExp_zero
  exp_add           := realExp_add
  exp_pos           := realExp_pos
  exp_strict_mono   := realExp_lt_of_lt
  exp_tangent_lower := uRealExp_one_add_le

/-- Setoid-congruent continuum Nernst intercalation / Gibbs logarithmic law over `CauchyReal`. -/
structure URealIntercalationGibbsLaw : Type where
  lnPos          : (x : CauchyReal) → RealPos x → CauchyReal
  ln_congr       : ∀ {x y : CauchyReal} (hx : RealPos x) (hy : RealPos y),
                     x ≈ᵣ y → lnPos x hx ≈ᵣ lnPos y hy
  ln_one         : ∀ (h1 : RealPos realOne), lnPos realOne h1 ≈ᵣ realZero
  ln_mul         : ∀ (x y : CauchyReal) (hx : RealPos x) (hy : RealPos y),
                     lnPos (realMul x y) (realMul_pos hx hy) ≈ᵣ realAdd (lnPos x hx) (lnPos y hy)
  ln_inv         : ∀ (x : CauchyReal) (hx : RealPos x),
                     lnPos (realInvPos x hx) (realInvPos_pos x hx) ≈ᵣ realNeg (lnPos x hx)
  ln_gibbs_upper : ∀ (x : CauchyReal) (hx : RealPos x), lnPos x hx ≤ᵣ realSub x realOne

/-- Zero-axiom constructive continuum witness of `URealIntercalationGibbsLaw` from Riemann integral `realLnPos`. -/
def uRealIntercalationGibbsLaw_witness : URealIntercalationGibbsLaw where
  lnPos          := realLnPos
  ln_congr       := realLnPos_congr
  ln_one         := fun h1 =>
    realEquiv_trans (realLnPos_congr h1 _ (realEquiv_refl realOne)) realLnPos_one
  ln_mul         := realLnPos_mul
  ln_inv         := realLnPos_inv
  ln_gibbs_upper := realLnPos_le_sub_one

/-- Genuine constructive fractional-power `v · √|v|` (`|v|^(3/2)`-dissipation) Bertotti magnetic excess response. -/
def uRealBertottiExcess (v : CauchyReal) : CauchyReal :=
  realMul v (realSqrt (realAbs v) (realAbs_nonneg v))

/-- Setoid-congruent continuum Bertotti fractional-power (`v · √|v|`) magnetic excess-loss law over `CauchyReal`. -/
structure URealBertottiExcessLaw : Type where
  excess             : CauchyReal → CauchyReal
  excess_congr       : ∀ {x y : CauchyReal}, x ≈ᵣ y → excess x ≈ᵣ excess y
  excess_zero        : excess realZero ≈ᵣ realZero
  excess_odd         : ∀ v : CauchyReal, excess (realNeg v) ≈ᵣ realNeg (excess v)
  dissipation_nonneg : ∀ v : CauchyReal, realZero ≤ᵣ realMul v (excess v)

/-- Zero-axiom constructive continuum witness of `URealBertottiExcessLaw` from `uRealBertottiExcess`. -/
def uRealBertottiExcessLaw_witness : URealBertottiExcessLaw where
  excess       := uRealBertottiExcess
  excess_congr := fun {x y} hxy =>
    realMul_congr hxy (uRealSqrt_congr (realAbs_nonneg x) (realAbs_nonneg y) (realAbs_congr hxy))
  excess_zero  :=
    uCommRingNorm_decide uCauchyRealCommRing
      (uListEnv realZero [realSqrt (realAbs realZero) (realAbs_nonneg realZero)])
      (.mul .zero (.var 0)) .zero
      (rfl : uNormRing _ = uNormRing _)
  excess_odd   := fun v =>
    realEquiv_trans
      (realMul_congr (realEquiv_refl (realNeg v))
        (uRealSqrt_congr (realAbs_nonneg (realNeg v)) (realAbs_nonneg v) (realAbs_neg v)))
      (uCommRingNorm_decide uCauchyRealCommRing
        (uListEnv realZero [v, realSqrt (realAbs v) (realAbs_nonneg v)])
        (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.var 0) (.var 1)))
        (rfl : uNormRing _ = uNormRing _))
  dissipation_nonneg := fun v =>
    let s := realSqrt (realAbs v) (realAbs_nonneg v)
    have h1 : realMul (realMul v v) realZero ≤ᵣ realMul (realMul v v) s :=
      realMul_le_mul_of_nonneg_left (realSq_nonneg v) (realSqrt_nonneg (realAbs v) (realAbs_nonneg v))
    realLe_congr
      (uCommRingNorm_decide uCauchyRealCommRing (uListEnv realZero [v])
        (.mul (.mul (.var 0) (.var 0)) .zero) .zero
        (rfl : uNormRing _ = uNormRing _))
      (realMul_assoc v v s)
      h1

end AxiomaticCircuits
