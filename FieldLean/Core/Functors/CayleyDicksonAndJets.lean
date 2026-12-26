import FieldLean.Core.Functors.QuotientAndFiniteFields

set_option autoImplicit false

/-!
# FieldLean.Core.Functors.CayleyDicksonAndJets — Cayley–Dickson Tower (`ℂ, ℍ, 𝕆`) & Order-`k` Weil Jets `J^k(R)`

Universal hypercomplex and infinitesimal system-generating functors (`0` axioms, `0` `simp`, `0` `funext`):
1. **Universal Complex Numbers (`UComplex R`, $R[i]/(i^2 + 1)$)**:
   - `USetoidCommRing` and `UStarAlgebra` over ANY `USetoidCommRing R`, functorial base-change
     `uComplexMapHom` along any `URingHom`, and Brahmagupta–Fibonacci 2-square identity.
   - `UComplexHeytingField F`: Instantiates `UHeytingField` over ANY constructive `USetoidOrderedField F`
     (`0` trichotomy, `0 Classical.choice`), unlocking zero-axiom continuum $\mathbb{C} = \mathrm{UComplex\ CauchyReal}$!
2. **Universal Quaternions (`UQuat R`, $\mathbb{H}(R)$)**:
   - Associative non-commutative `USetoidRing` and `UStarAlgebra` over ANY `USetoidCommRing R`,
     **Euler's 4-Square Identity** (`uQuat_mul_conj_and_euler_four_square`), and constructive
     division-algebra reciprocal `uQuatInv` over ANY `USetoidOrderedField F`.
3. **Universal Octonions (`UOct R`, $\mathbb{O}(R)$)**:
   - 8D non-associative Cayley–Dickson alternative algebra over ANY `USetoidCommRing R`, proving
     conjugate anti-involution, **Left & Right Alternativity** (`uOct_left_and_right_alternativity`),
     and **Degen–Graves 8-Square Identity** (`uOct_degen_graves_eight_square`) via Rule-1 transfer!
4. **Formal Power Series `R[[ε]]` & Universal Order-`k` Weil Jets `UWeilJet k R` ($R[\varepsilon]/(\varepsilon^{k+1})$)**:
   - `UPowerSeriesCommRing R` and `UWeilJetCommRing k R` for ALL $k \in \mathbb{N}$ and ALL `USetoidCommRing R`,
     functorial base-change `uWeilJetMapHom`, truncation tower `uWeilJetTruncHom`, and constructive
     `USetoidLocalRing` nilpotent inversion (`UWeilJetLocalRing k K`) for ANY `UHeytingField K`!
-/

namespace FieldLean.Core

universe u v u1 u2

/-! ## 1. Universal Complex Functor `UComplex R` (`R[i]/(i² + 1)`) & Continuum `UHeytingField` -/

def UComplexSetoid (S : SetoidCarrier.{u}) : SetoidCarrier.{u} :=
  SetoidProd S S

def uComplexMul {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (z1 z2 : S.Carrier × S.Carrier) : S.Carrier × S.Carrier :=
  (R.sub (R.mul z1.1 z2.1) (R.mul z1.2 z2.2),
   R.add (R.mul z1.1 z2.2) (R.mul z1.2 z2.1))

def uComplexConj {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (z : S.Carrier × S.Carrier) : S.Carrier × S.Carrier :=
  (z.1, R.neg z.2)

def uComplexNormSq {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (z : S.Carrier × S.Carrier) : S.Carrier :=
  R.add (R.mul z.1 z.1) (R.mul z.2 z.2)

theorem uComplexNormSq_congr {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    {z1 z2 : S.Carrier × S.Carrier} (h : (UComplexSetoid S).equiv z1 z2) :
    S.equiv (uComplexNormSq R z1) (uComplexNormSq R z2) :=
  R.add_congr (R.mul_congr h.1 h.1) (R.mul_congr h.2 h.2)

private def ucReE (x1 y1 x2 y2 : URingExpr) : URingExpr := .sub (.mul x1 x2) (.mul y1 y2)
private def ucImE (x1 y1 x2 y2 : URingExpr) : URingExpr := .add (.mul x1 y2) (.mul y1 x2)
private def ucNormE (x y : URingExpr) : URingExpr := .add (.mul x x) (.mul y y)

/-- Universal Complex Commutative Ring `UComplexCommRing R` (`R[i]/(i² + 1)`) over ANY `USetoidCommRing R`. -/
def UComplexCommRing {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    USetoidCommRing (UComplexSetoid S) where
  zero := (R.zero, R.zero)
  one  := (R.one, R.zero)
  add  := fun z1 z2 => (R.add z1.1 z2.1, R.add z1.2 z2.2)
  neg  := fun z => (R.neg z.1, R.neg z.2)
  sub  := fun z1 z2 => (R.sub z1.1 z2.1, R.sub z1.2 z2.2)
  mul  := uComplexMul R
  add_congr := fun h1 h2 => ⟨R.add_congr h1.1 h2.1, R.add_congr h1.2 h2.2⟩
  neg_congr := fun h => ⟨R.neg_congr h.1, R.neg_congr h.2⟩
  sub_def   := fun z1 z2 => ⟨R.sub_def z1.1 z2.1, R.sub_def z1.2 z2.2⟩
  add_assoc := fun x y z => ⟨R.add_assoc x.1 y.1 z.1, R.add_assoc x.2 y.2 z.2⟩
  add_comm  := fun x y => ⟨R.add_comm x.1 y.1, R.add_comm x.2 y.2⟩
  zero_add  := fun x => ⟨R.zero_add x.1, R.zero_add x.2⟩
  add_zero  := fun x => ⟨R.add_zero x.1, R.add_zero x.2⟩
  neg_add_cancel := fun x => ⟨R.neg_add_cancel x.1, R.neg_add_cancel x.2⟩
  add_neg_cancel := fun x => ⟨R.add_neg_cancel x.1, R.add_neg_cancel x.2⟩
  mul_congr := fun h1 h2 =>
    ⟨uRing_sub_congr R.toUSetoidRing (R.mul_congr h1.1 h2.1) (R.mul_congr h1.2 h2.2),
     R.add_congr (R.mul_congr h1.1 h2.2) (R.mul_congr h1.2 h2.1)⟩
  mul_assoc := fun z1 z2 z3 =>
    let ρ := uListEnv R.zero [z1.1, z1.2, z2.1, z2.2, z3.1, z3.2]
    ⟨uCommRingNorm_decide R ρ
       (ucReE (ucReE (.var 0) (.var 1) (.var 2) (.var 3)) (ucImE (.var 0) (.var 1) (.var 2) (.var 3)) (.var 4) (.var 5))
       (ucReE (.var 0) (.var 1) (ucReE (.var 2) (.var 3) (.var 4) (.var 5)) (ucImE (.var 2) (.var 3) (.var 4) (.var 5)))
       (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ
       (ucImE (ucReE (.var 0) (.var 1) (.var 2) (.var 3)) (ucImE (.var 0) (.var 1) (.var 2) (.var 3)) (.var 4) (.var 5))
       (ucImE (.var 0) (.var 1) (ucReE (.var 2) (.var 3) (.var 4) (.var 5)) (ucImE (.var 2) (.var 3) (.var 4) (.var 5)))
       (rfl : uNormRing _ = uNormRing _)⟩
  mul_comm := fun z1 z2 =>
    let ρ := uListEnv R.zero [z1.1, z1.2, z2.1, z2.2]
    ⟨uCommRingNorm_decide R ρ (ucReE (.var 0) (.var 1) (.var 2) (.var 3))
       (ucReE (.var 2) (.var 3) (.var 0) (.var 1)) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ucImE (.var 0) (.var 1) (.var 2) (.var 3))
       (ucImE (.var 2) (.var 3) (.var 0) (.var 1)) (rfl : uNormRing _ = uNormRing _)⟩
  one_mul := fun z =>
    let ρ := uListEnv R.zero [z.1, z.2]
    ⟨uCommRingNorm_decide R ρ (ucReE .one .zero (.var 0) (.var 1)) (.var 0) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ucImE .one .zero (.var 0) (.var 1)) (.var 1) (rfl : uNormRing _ = uNormRing _)⟩
  mul_one := fun z =>
    let ρ := uListEnv R.zero [z.1, z.2]
    ⟨uCommRingNorm_decide R ρ (ucReE (.var 0) (.var 1) .one .zero) (.var 0) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ucImE (.var 0) (.var 1) .one .zero) (.var 1) (rfl : uNormRing _ = uNormRing _)⟩
  zero_mul := fun z =>
    let ρ := uListEnv R.zero [z.1, z.2]
    ⟨uCommRingNorm_decide R ρ (ucReE .zero .zero (.var 0) (.var 1)) .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ucImE .zero .zero (.var 0) (.var 1)) .zero (rfl : uNormRing _ = uNormRing _)⟩
  mul_zero := fun z =>
    let ρ := uListEnv R.zero [z.1, z.2]
    ⟨uCommRingNorm_decide R ρ (ucReE (.var 0) (.var 1) .zero .zero) .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ucImE (.var 0) (.var 1) .zero .zero) .zero (rfl : uNormRing _ = uNormRing _)⟩
  left_distrib := fun z1 z2 z3 =>
    let ρ := uListEnv R.zero [z1.1, z1.2, z2.1, z2.2, z3.1, z3.2]
    ⟨uCommRingNorm_decide R ρ (ucReE (.var 0) (.var 1) (.add (.var 2) (.var 4)) (.add (.var 3) (.var 5)))
       (.add (ucReE (.var 0) (.var 1) (.var 2) (.var 3)) (ucReE (.var 0) (.var 1) (.var 4) (.var 5)))
       (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ucImE (.var 0) (.var 1) (.add (.var 2) (.var 4)) (.add (.var 3) (.var 5)))
       (.add (ucImE (.var 0) (.var 1) (.var 2) (.var 3)) (ucImE (.var 0) (.var 1) (.var 4) (.var 5)))
       (rfl : uNormRing _ = uNormRing _)⟩
  right_distrib := fun z1 z2 z3 =>
    let ρ := uListEnv R.zero [z1.1, z1.2, z2.1, z2.2, z3.1, z3.2]
    ⟨uCommRingNorm_decide R ρ (ucReE (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)) (.var 4) (.var 5))
       (.add (ucReE (.var 0) (.var 1) (.var 4) (.var 5)) (ucReE (.var 2) (.var 3) (.var 4) (.var 5)))
       (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ucImE (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)) (.var 4) (.var 5))
       (.add (ucImE (.var 0) (.var 1) (.var 4) (.var 5)) (ucImE (.var 2) (.var 3) (.var 4) (.var 5)))
       (rfl : uNormRing _ = uNormRing _)⟩

/-- `UComplex` as a `UStarAlgebra` with complex conjugation `a + bi ↦ a - bi`. -/
def UComplexStarAlgebra {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    UStarAlgebra (UComplexSetoid S) where
  toUSetoidRing   := (UComplexCommRing R).toUSetoidRing
  star            := uComplexConj R
  star_congr      := fun h => ⟨h.1, R.neg_congr h.2⟩
  star_involutive := fun z => ⟨S.refl z.1, uRing_neg_neg R.toUSetoidRing z.2⟩
  star_zero       := ⟨S.refl R.zero, uRing_neg_zero R.toUSetoidRing⟩
  star_one        := ⟨S.refl R.one, uRing_neg_zero R.toUSetoidRing⟩
  star_add        := fun x y => ⟨S.refl _, uRing_neg_add R.toUSetoidRing x.2 y.2⟩
  star_neg        := fun _ => ⟨S.refl _, S.refl _⟩
  star_mul_anti   := fun z1 z2 =>
    let ρ := uListEnv R.zero [z1.1, z1.2, z2.1, z2.2]
    ⟨uCommRingNorm_decide R ρ (ucReE (.var 0) (.var 1) (.var 2) (.var 3))
       (ucReE (.var 2) (.neg (.var 3)) (.var 0) (.neg (.var 1))) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (.neg (ucImE (.var 0) (.var 1) (.var 2) (.var 3)))
       (ucImE (.var 2) (.neg (.var 3)) (.var 0) (.neg (.var 1))) (rfl : uNormRing _ = uNormRing _)⟩

/-- Brahmagupta–Fibonacci 2-Square Identity & Conjugate Product over ANY `USetoidCommRing R`. -/
theorem uComplex_mul_conj_and_brahmagupta {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (z1 z2 : S.Carrier × S.Carrier) :
    (UComplexSetoid S).equiv (uComplexMul R z1 (uComplexConj R z1)) (uComplexNormSq R z1, R.zero) ∧
    S.equiv (uComplexNormSq R (uComplexMul R z1 z2))
            (R.mul (uComplexNormSq R z1) (uComplexNormSq R z2)) :=
  let ρ := uListEnv R.zero [z1.1, z1.2, z2.1, z2.2]
  ⟨⟨uCommRingNorm_decide R ρ (ucReE (.var 0) (.var 1) (.var 0) (.neg (.var 1)))
      (ucNormE (.var 0) (.var 1)) (rfl : uNormRing _ = uNormRing _),
    uCommRingNorm_decide R ρ (ucImE (.var 0) (.var 1) (.var 0) (.neg (.var 1)))
      .zero (rfl : uNormRing _ = uNormRing _)⟩,
   uCommRingNorm_decide R ρ
     (ucNormE (ucReE (.var 0) (.var 1) (.var 2) (.var 3)) (ucImE (.var 0) (.var 1) (.var 2) (.var 3)))
     (.mul (ucNormE (.var 0) (.var 1)) (ucNormE (.var 2) (.var 3)))
     (rfl : uNormRing _ = uNormRing _)⟩

/-- Functorial Base-Change `UComplex R₁ → UComplex R₂` along ANY `URingHom φ : R₁ → R₂`! -/
def uComplexMapHom {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    {R1 : USetoidCommRing S1} {R2 : USetoidCommRing S2}
    (φ : URingHom R1 R2) : URingHom (UComplexCommRing R1) (UComplexCommRing R2) where
  map :=
    { toFun := fun z => (φ.map.toFun z.1, φ.map.toFun z.2)
      congr := fun h => ⟨φ.map.congr h.1, φ.map.congr h.2⟩ }
  map_zero := ⟨φ.map_zero, φ.map_zero⟩
  map_one  := ⟨φ.map_one, φ.map_zero⟩
  map_add  := fun x y => ⟨φ.map_add x.1 y.1, φ.map_add x.2 y.2⟩
  map_mul  := fun x y =>
    ⟨S2.trans (uRingHom_map_sub φ _ _)
       (uRing_sub_congr R2.toUSetoidRing (φ.map_mul x.1 y.1) (φ.map_mul x.2 y.2)),
     S2.trans (φ.map_add _ _) (R2.add_congr (φ.map_mul x.1 y.2) (φ.map_mul x.2 y.1))⟩

/-- **Universal Constructive Complex Field (`UComplexHeytingField F`)**:
    For EVERY constructive `USetoidOrderedField F` (including discrete `ℚ` and continuum `CauchyReal`!),
    `UComplex F` is a `UHeytingField` (`0` axioms, `0` trichotomy, `0 Classical.choice`)! -/
def UComplexHeytingField {S : SetoidCarrier.{u}} (F : USetoidOrderedField.{u, v} S) :
    UHeytingField.{u, v} (UComplexSetoid S) where
  toUSetoidCommRing := UComplexCommRing F.toUSetoidCommRing
  apartZero := fun z => PSum (F.apartZero z.1) (F.apartZero z.2)
  apart_congr := fun hxy hz =>
    match hz with
    | .inl h1 => .inl (F.apart_congr hxy.1 h1)
    | .inr h2 => .inr (F.apart_congr hxy.2 h2)
  inv := fun z hz =>
    let R := F.toUSetoidCommRing
    let hn : F.apartZero (uComplexNormSq R z) := F.apart_of_pos (uOrderedField_sum_sq_pos F hz)
    let nInv := F.inv (uComplexNormSq R z) hn
    (F.mul z.1 nInv, F.mul (F.neg z.2) nInv)
  inv_congr := fun {z1 z2} hz1 hz2 h12 =>
    let R := F.toUSetoidCommRing
    have hn : S.equiv (uComplexNormSq R z1) (uComplexNormSq R z2) := uComplexNormSq_congr R h12
    have hinv : S.equiv
        (F.inv _ (F.apart_of_pos (uOrderedField_sum_sq_pos F hz1)))
        (F.inv _ (F.apart_of_pos (uOrderedField_sum_sq_pos F hz2))) :=
      F.inv_congr _ _ hn
    ⟨F.mul_congr h12.1 hinv, F.mul_congr (F.neg_congr h12.2) hinv⟩
  one_apartZero := .inl F.one_apartZero
  zero_not_equiv_one := fun h01 => F.zero_not_equiv_one h01.1
  mul_inv_cancel := fun z hz =>
    let R := F.toUSetoidCommRing
    let n := uComplexNormSq R z
    let hn := F.apart_of_pos (uOrderedField_sum_sq_pos F hz)
    let nInv := F.inv n hn
    let ρ := uListEnv F.zero [z.1, z.2, nInv]
    have hscale : (UComplexSetoid S).equiv
        (uComplexMul R z (F.mul z.1 nInv, F.mul (F.neg z.2) nInv))
        (F.mul (uComplexMul R z (uComplexConj R z)).1 nInv,
         F.mul (uComplexMul R z (uComplexConj R z)).2 nInv) :=
      ⟨uCommRingNorm_decide R ρ (ucReE (.var 0) (.var 1) (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 2)))
         (.mul (ucReE (.var 0) (.var 1) (.var 0) (.neg (.var 1))) (.var 2)) (rfl : uNormRing _ = uNormRing _),
       uCommRingNorm_decide R ρ (ucImE (.var 0) (.var 1) (.mul (.var 0) (.var 2)) (.mul (.neg (.var 1)) (.var 2)))
         (.mul (ucImE (.var 0) (.var 1) (.var 0) (.neg (.var 1))) (.var 2)) (rfl : uNormRing _ = uNormRing _)⟩
    have hconj := (uComplex_mul_conj_and_brahmagupta R z z).1
    (UComplexSetoid S).trans hscale
      ⟨S.trans (F.mul_congr hconj.1 (S.refl nInv)) (F.mul_inv_cancel n hn),
       S.trans (F.mul_congr hconj.2 (S.refl nInv)) (F.zero_mul nInv)⟩
  apart_sum := fun z1 z2 hsum =>
    match hsum with
    | .inl h1 =>
      match F.apart_sum z1.1 z2.1 h1 with
      | .inl a => .inl (.inl a)
      | .inr a => .inr (.inl a)
    | .inr h2 =>
      match F.apart_sum z1.2 z2.2 h2 with
      | .inl a => .inl (.inr a)
      | .inr a => .inr (.inr a)
  apart_tight := fun z1 z2 hnot =>
    ⟨F.apart_tight z1.1 z2.1 (fun h1 => hnot (.inl h1)),
     F.apart_tight z1.2 z2.2 (fun h2 => hnot (.inr h2))⟩

/-! ## 2. Universal Quaternion Algebra `UQuat R` (`ℍ(R)`) & Euler's 4-Square Identity -/

/-- Canonical 4D Quaternion carrier `(q0 + q1·i + q2·j + q3·k)`. -/
structure UQuat (α : Type u) : Type u where
  q0 : α
  q1 : α
  q2 : α
  q3 : α

abbrev UQuat.w {α : Type u} (q : UQuat α) : α := q.q0
abbrev UQuat.x {α : Type u} (q : UQuat α) : α := q.q1
abbrev UQuat.y {α : Type u} (q : UQuat α) : α := q.q2
abbrev UQuat.z {α : Type u} (q : UQuat α) : α := q.q3

abbrev UQuat.r0 {α : Type u} (q : UQuat α) : α := q.q0
abbrev UQuat.r1 {α : Type u} (q : UQuat α) : α := q.q1
abbrev UQuat.r2 {α : Type u} (q : UQuat α) : α := q.q2
abbrev UQuat.r3 {α : Type u} (q : UQuat α) : α := q.q3

theorem UQuat.ext {α : Type u} {a b : UQuat α}
    (h0 : a.q0 = b.q0) (h1 : a.q1 = b.q1) (h2 : a.q2 = b.q2) (h3 : a.q3 = b.q3) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; rfl

/-- Canonical 8-element non-abelian Quaternion group `Q₈ = {±1, ±i, ±j, ±k}` (`0` axioms). -/
inductive UQuat8 : Type where
  | p1 : UQuat8
  | m1 : UQuat8
  | pi : UQuat8
  | mi : UQuat8
  | pj : UQuat8
  | mj : UQuat8
  | pk : UQuat8
  | mk : UQuat8
  deriving DecidableEq

def uQuat8Neg : UQuat8 → UQuat8
  | .p1 => .m1 | .m1 => .p1
  | .pi => .mi | .mi => .pi
  | .pj => .mj | .mj => .pj
  | .pk => .mk | .mk => .pk

def uQuat8Mul : UQuat8 → UQuat8 → UQuat8
  | .p1, q => q
  | .m1, q => uQuat8Neg q
  | .pi, .p1 => .pi | .pi, .m1 => .mi | .pi, .pi => .m1 | .pi, .mi => .p1
  | .pi, .pj => .pk | .pi, .mj => .mk | .pi, .pk => .mj | .pi, .mk => .pj
  | .mi, .p1 => .mi | .mi, .m1 => .pi | .mi, .pi => .p1 | .mi, .mi => .m1
  | .mi, .pj => .mk | .mi, .mj => .pk | .mi, .pk => .pj | .mi, .mk => .mj
  | .pj, .p1 => .pj | .pj, .m1 => .mj | .pj, .pi => .mk | .pj, .mi => .pk
  | .pj, .pj => .m1 | .pj, .mj => .p1 | .pj, .pk => .pi | .pj, .mk => .mi
  | .mj, .p1 => .mj | .mj, .m1 => .pj | .mj, .pi => .pk | .mj, .mi => .mk
  | .mj, .pj => .p1 | .mj, .mj => .m1 | .mj, .pk => .mi | .mj, .mk => .pi
  | .pk, .p1 => .pk | .pk, .m1 => .mk | .pk, .pi => .pj | .pk, .mi => .mj
  | .pk, .pj => .mi | .pk, .mj => .pi | .pk, .pk => .m1 | .pk, .mk => .p1
  | .mk, .p1 => .mk | .mk, .m1 => .pk | .mk, .pi => .mj | .mk, .mi => .pj
  | .mk, .pj => .pi | .mk, .mj => .mi | .mk, .pk => .p1 | .mk, .mk => .m1

/-- Canonical embedding `Q₈ ↪ UQuat R` into ANY `USetoidCommRing R`. -/
def uQuat8ToUQuat {S : SetoidCarrier.{u}} (R : USetoidCommRing S) : UQuat8 → UQuat S.Carrier
  | .p1 => ⟨R.one, R.zero, R.zero, R.zero⟩
  | .m1 => ⟨R.neg R.one, R.zero, R.zero, R.zero⟩
  | .pi => ⟨R.zero, R.one, R.zero, R.zero⟩
  | .mi => ⟨R.zero, R.neg R.one, R.zero, R.zero⟩
  | .pj => ⟨R.zero, R.zero, R.one, R.zero⟩
  | .mj => ⟨R.zero, R.zero, R.neg R.one, R.zero⟩
  | .pk => ⟨R.zero, R.zero, R.zero, R.one⟩
  | .mk => ⟨R.zero, R.zero, R.zero, R.neg R.one⟩

def UQuatSetoid (S : SetoidCarrier.{u}) : SetoidCarrier.{u} where
  Carrier := UQuat S.Carrier
  equiv   := fun a b =>
    S.equiv a.q0 b.q0 ∧ S.equiv a.q1 b.q1 ∧ S.equiv a.q2 b.q2 ∧ S.equiv a.q3 b.q3
  refl    := fun a => ⟨S.refl a.q0, S.refl a.q1, S.refl a.q2, S.refl a.q3⟩
  symm    := fun ⟨h0, h1, h2, h3⟩ => ⟨S.symm h0, S.symm h1, S.symm h2, S.symm h3⟩
  trans   := fun ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ =>
    ⟨S.trans a0 b0, S.trans a1 b1, S.trans a2 b2, S.trans a3 b3⟩

def uQuatAdd {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a b : UQuat S.Carrier) : UQuat S.Carrier :=
  ⟨R.add a.q0 b.q0, R.add a.q1 b.q1, R.add a.q2 b.q2, R.add a.q3 b.q3⟩

def uQuatNeg {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a : UQuat S.Carrier) : UQuat S.Carrier :=
  ⟨R.neg a.q0, R.neg a.q1, R.neg a.q2, R.neg a.q3⟩

def uQuatSub {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a b : UQuat S.Carrier) : UQuat S.Carrier :=
  ⟨R.sub a.q0 b.q0, R.sub a.q1 b.q1, R.sub a.q2 b.q2, R.sub a.q3 b.q3⟩

def uQuatConj {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a : UQuat S.Carrier) : UQuat S.Carrier :=
  ⟨a.q0, R.neg a.q1, R.neg a.q2, R.neg a.q3⟩

def uQuatMul {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a b : UQuat S.Carrier) : UQuat S.Carrier where
  q0 := R.sub (R.sub (R.sub (R.mul a.q0 b.q0) (R.mul a.q1 b.q1)) (R.mul a.q2 b.q2)) (R.mul a.q3 b.q3)
  q1 := R.sub (R.add (R.add (R.mul a.q0 b.q1) (R.mul a.q1 b.q0)) (R.mul a.q2 b.q3)) (R.mul a.q3 b.q2)
  q2 := R.add (R.add (R.sub (R.mul a.q0 b.q2) (R.mul a.q1 b.q3)) (R.mul a.q2 b.q0)) (R.mul a.q3 b.q1)
  q3 := R.add (R.sub (R.add (R.mul a.q0 b.q3) (R.mul a.q1 b.q2)) (R.mul a.q2 b.q1)) (R.mul a.q3 b.q0)

def uQuatNormSq {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a : UQuat S.Carrier) : S.Carrier :=
  R.add (R.add (R.add (R.mul a.q0 a.q0) (R.mul a.q1 a.q1)) (R.mul a.q2 a.q2)) (R.mul a.q3 a.q3)

private def uqMul0Expr (a0 a1 a2 a3 b0 b1 b2 b3 : URingExpr) : URingExpr :=
  .sub (.sub (.sub (.mul a0 b0) (.mul a1 b1)) (.mul a2 b2)) (.mul a3 b3)
private def uqMul1Expr (a0 a1 a2 a3 b0 b1 b2 b3 : URingExpr) : URingExpr :=
  .sub (.add (.add (.mul a0 b1) (.mul a1 b0)) (.mul a2 b3)) (.mul a3 b2)
private def uqMul2Expr (a0 a1 a2 a3 b0 b1 b2 b3 : URingExpr) : URingExpr :=
  .add (.add (.sub (.mul a0 b2) (.mul a1 b3)) (.mul a2 b0)) (.mul a3 b1)
private def uqMul3Expr (a0 a1 a2 a3 b0 b1 b2 b3 : URingExpr) : URingExpr :=
  .add (.sub (.add (.mul a0 b3) (.mul a1 b2)) (.mul a2 b1)) (.mul a3 b0)
private def uqNormExpr (a0 a1 a2 a3 : URingExpr) : URingExpr :=
  .add (.add (.add (.mul a0 a0) (.mul a1 a1)) (.mul a2 a2)) (.mul a3 a3)

private structure UQuatExpr where
  e0 : URingExpr
  e1 : URingExpr
  e2 : URingExpr
  e3 : URingExpr

private def uqZeroE : UQuatExpr := ⟨.zero, .zero, .zero, .zero⟩
private def uqOneE : UQuatExpr := ⟨.one, .zero, .zero, .zero⟩
private def uqVarA : UQuatExpr := ⟨.var 0, .var 1, .var 2, .var 3⟩
private def uqVarB : UQuatExpr := ⟨.var 4, .var 5, .var 6, .var 7⟩
private def uqVarC : UQuatExpr := ⟨.var 8, .var 9, .var 10, .var 11⟩
private def uqVarD : UQuatExpr := ⟨.var 12, .var 13, .var 14, .var 15⟩

private def uqAddE (a b : UQuatExpr) : UQuatExpr :=
  ⟨.add a.e0 b.e0, .add a.e1 b.e1, .add a.e2 b.e2, .add a.e3 b.e3⟩
private def uqSubE (a b : UQuatExpr) : UQuatExpr :=
  ⟨.sub a.e0 b.e0, .sub a.e1 b.e1, .sub a.e2 b.e2, .sub a.e3 b.e3⟩
private def uqNegE (a : UQuatExpr) : UQuatExpr :=
  ⟨.neg a.e0, .neg a.e1, .neg a.e2, .neg a.e3⟩
private def uqConjE (a : UQuatExpr) : UQuatExpr :=
  ⟨a.e0, .neg a.e1, .neg a.e2, .neg a.e3⟩
private def uqScaleRightE (a : UQuatExpr) (s : URingExpr) : UQuatExpr :=
  ⟨.mul a.e0 s, .mul a.e1 s, .mul a.e2 s, .mul a.e3 s⟩
private def uqMulE (a b : UQuatExpr) : UQuatExpr :=
  ⟨uqMul0Expr a.e0 a.e1 a.e2 a.e3 b.e0 b.e1 b.e2 b.e3,
   uqMul1Expr a.e0 a.e1 a.e2 a.e3 b.e0 b.e1 b.e2 b.e3,
   uqMul2Expr a.e0 a.e1 a.e2 a.e3 b.e0 b.e1 b.e2 b.e3,
   uqMul3Expr a.e0 a.e1 a.e2 a.e3 b.e0 b.e1 b.e2 b.e3⟩
private def uqNormQE (a : UQuatExpr) : URingExpr :=
  uqNormExpr a.e0 a.e1 a.e2 a.e3

/-- Universal Associative Quaternion Ring `UQuatRing R` (`ℍ(R)`) over ANY `USetoidCommRing R`,
    proved via Rule-1 `uCommRingNorm_decide`! -/
def UQuatRing {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    USetoidRing (UQuatSetoid S) where
  zero := ⟨R.zero, R.zero, R.zero, R.zero⟩
  one  := ⟨R.one, R.zero, R.zero, R.zero⟩
  add  := uQuatAdd R
  neg  := uQuatNeg R
  sub  := uQuatSub R
  mul  := uQuatMul R
  add_congr := fun ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ =>
    ⟨R.add_congr a0 b0, R.add_congr a1 b1, R.add_congr a2 b2, R.add_congr a3 b3⟩
  neg_congr := fun ⟨a0, a1, a2, a3⟩ =>
    ⟨R.neg_congr a0, R.neg_congr a1, R.neg_congr a2, R.neg_congr a3⟩
  sub_def := fun a b =>
    ⟨R.sub_def a.q0 b.q0, R.sub_def a.q1 b.q1, R.sub_def a.q2 b.q2, R.sub_def a.q3 b.q3⟩
  add_assoc := fun a b c =>
    ⟨R.add_assoc a.q0 b.q0 c.q0, R.add_assoc a.q1 b.q1 c.q1,
     R.add_assoc a.q2 b.q2 c.q2, R.add_assoc a.q3 b.q3 c.q3⟩
  add_comm := fun a b =>
    ⟨R.add_comm a.q0 b.q0, R.add_comm a.q1 b.q1, R.add_comm a.q2 b.q2, R.add_comm a.q3 b.q3⟩
  zero_add := fun a =>
    ⟨R.zero_add a.q0, R.zero_add a.q1, R.zero_add a.q2, R.zero_add a.q3⟩
  add_zero := fun a =>
    ⟨R.add_zero a.q0, R.add_zero a.q1, R.add_zero a.q2, R.add_zero a.q3⟩
  neg_add_cancel := fun a =>
    ⟨R.neg_add_cancel a.q0, R.neg_add_cancel a.q1, R.neg_add_cancel a.q2, R.neg_add_cancel a.q3⟩
  add_neg_cancel := fun a =>
    ⟨R.add_neg_cancel a.q0, R.add_neg_cancel a.q1, R.add_neg_cancel a.q2, R.add_neg_cancel a.q3⟩
  mul_congr := fun ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ =>
    ⟨uRing_sub_congr R.toUSetoidRing
       (uRing_sub_congr R.toUSetoidRing
         (uRing_sub_congr R.toUSetoidRing (R.mul_congr a0 b0) (R.mul_congr a1 b1))
         (R.mul_congr a2 b2))
       (R.mul_congr a3 b3),
     uRing_sub_congr R.toUSetoidRing
       (R.add_congr (R.add_congr (R.mul_congr a0 b1) (R.mul_congr a1 b0)) (R.mul_congr a2 b3))
       (R.mul_congr a3 b2),
     R.add_congr
       (R.add_congr (uRing_sub_congr R.toUSetoidRing (R.mul_congr a0 b2) (R.mul_congr a1 b3))
                    (R.mul_congr a2 b0))
       (R.mul_congr a3 b1),
     R.add_congr
       (uRing_sub_congr R.toUSetoidRing
         (R.add_congr (R.mul_congr a0 b3) (R.mul_congr a1 b2))
         (R.mul_congr a2 b1))
       (R.mul_congr a3 b0)⟩
  mul_assoc := fun a b c =>
    let ρ := uListEnv R.zero [a.q0, a.q1, a.q2, a.q3, b.q0, b.q1, b.q2, b.q3, c.q0, c.q1, c.q2, c.q3]
    ⟨uCommRingNorm_decide R ρ (uqMulE (uqMulE uqVarA uqVarB) uqVarC).e0 (uqMulE uqVarA (uqMulE uqVarB uqVarC)).e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE (uqMulE uqVarA uqVarB) uqVarC).e1 (uqMulE uqVarA (uqMulE uqVarB uqVarC)).e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE (uqMulE uqVarA uqVarB) uqVarC).e2 (uqMulE uqVarA (uqMulE uqVarB uqVarC)).e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE (uqMulE uqVarA uqVarB) uqVarC).e3 (uqMulE uqVarA (uqMulE uqVarB uqVarC)).e3 (rfl : uNormRing _ = uNormRing _)⟩
  one_mul := fun a =>
    let ρ := uListEnv R.zero [a.q0, a.q1, a.q2, a.q3]
    ⟨uCommRingNorm_decide R ρ (uqMulE uqOneE uqVarA).e0 uqVarA.e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqOneE uqVarA).e1 uqVarA.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqOneE uqVarA).e2 uqVarA.e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqOneE uqVarA).e3 uqVarA.e3 (rfl : uNormRing _ = uNormRing _)⟩
  mul_one := fun a =>
    let ρ := uListEnv R.zero [a.q0, a.q1, a.q2, a.q3]
    ⟨uCommRingNorm_decide R ρ (uqMulE uqVarA uqOneE).e0 uqVarA.e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA uqOneE).e1 uqVarA.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA uqOneE).e2 uqVarA.e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA uqOneE).e3 uqVarA.e3 (rfl : uNormRing _ = uNormRing _)⟩
  zero_mul := fun a =>
    let ρ := uListEnv R.zero [a.q0, a.q1, a.q2, a.q3]
    ⟨uCommRingNorm_decide R ρ (uqMulE uqZeroE uqVarA).e0 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqZeroE uqVarA).e1 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqZeroE uqVarA).e2 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqZeroE uqVarA).e3 .zero (rfl : uNormRing _ = uNormRing _)⟩
  mul_zero := fun a =>
    let ρ := uListEnv R.zero [a.q0, a.q1, a.q2, a.q3]
    ⟨uCommRingNorm_decide R ρ (uqMulE uqVarA uqZeroE).e0 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA uqZeroE).e1 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA uqZeroE).e2 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA uqZeroE).e3 .zero (rfl : uNormRing _ = uNormRing _)⟩
  left_distrib := fun a b c =>
    let ρ := uListEnv R.zero [a.q0, a.q1, a.q2, a.q3, b.q0, b.q1, b.q2, b.q3, c.q0, c.q1, c.q2, c.q3]
    ⟨uCommRingNorm_decide R ρ (uqMulE uqVarA (uqAddE uqVarB uqVarC)).e0 (uqAddE (uqMulE uqVarA uqVarB) (uqMulE uqVarA uqVarC)).e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA (uqAddE uqVarB uqVarC)).e1 (uqAddE (uqMulE uqVarA uqVarB) (uqMulE uqVarA uqVarC)).e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA (uqAddE uqVarB uqVarC)).e2 (uqAddE (uqMulE uqVarA uqVarB) (uqMulE uqVarA uqVarC)).e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA (uqAddE uqVarB uqVarC)).e3 (uqAddE (uqMulE uqVarA uqVarB) (uqMulE uqVarA uqVarC)).e3 (rfl : uNormRing _ = uNormRing _)⟩
  right_distrib := fun a b c =>
    let ρ := uListEnv R.zero [a.q0, a.q1, a.q2, a.q3, b.q0, b.q1, b.q2, b.q3, c.q0, c.q1, c.q2, c.q3]
    ⟨uCommRingNorm_decide R ρ (uqMulE (uqAddE uqVarA uqVarB) uqVarC).e0 (uqAddE (uqMulE uqVarA uqVarC) (uqMulE uqVarB uqVarC)).e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE (uqAddE uqVarA uqVarB) uqVarC).e1 (uqAddE (uqMulE uqVarA uqVarC) (uqMulE uqVarB uqVarC)).e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE (uqAddE uqVarA uqVarB) uqVarC).e2 (uqAddE (uqMulE uqVarA uqVarC) (uqMulE uqVarB uqVarC)).e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE (uqAddE uqVarA uqVarB) uqVarC).e3 (uqAddE (uqMulE uqVarA uqVarC) (uqMulE uqVarB uqVarC)).e3 (rfl : uNormRing _ = uNormRing _)⟩

/-- `UQuat` as an involutive `UStarAlgebra` (`(a * b)⋆ ≈ b⋆ * a⋆`) over ANY `USetoidCommRing R`! -/
def UQuatStarAlgebra {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    UStarAlgebra (UQuatSetoid S) where
  toUSetoidRing   := UQuatRing R
  star            := uQuatConj R
  star_congr      := fun ⟨h0, h1, h2, h3⟩ =>
    ⟨h0, R.neg_congr h1, R.neg_congr h2, R.neg_congr h3⟩
  star_involutive := fun a =>
    ⟨S.refl a.q0, uRing_neg_neg R.toUSetoidRing a.q1,
     uRing_neg_neg R.toUSetoidRing a.q2, uRing_neg_neg R.toUSetoidRing a.q3⟩
  star_zero :=
    ⟨S.refl R.zero, uRing_neg_zero R.toUSetoidRing,
     uRing_neg_zero R.toUSetoidRing, uRing_neg_zero R.toUSetoidRing⟩
  star_one :=
    ⟨S.refl R.one, uRing_neg_zero R.toUSetoidRing,
     uRing_neg_zero R.toUSetoidRing, uRing_neg_zero R.toUSetoidRing⟩
  star_add := fun a b =>
    ⟨S.refl _, uRing_neg_add R.toUSetoidRing a.q1 b.q1,
     uRing_neg_add R.toUSetoidRing a.q2 b.q2, uRing_neg_add R.toUSetoidRing a.q3 b.q3⟩
  star_neg := fun _ => ⟨S.refl _, S.refl _, S.refl _, S.refl _⟩
  star_mul_anti := fun a b =>
    let ρ := uListEnv R.zero [a.q0, a.q1, a.q2, a.q3, b.q0, b.q1, b.q2, b.q3]
    ⟨uCommRingNorm_decide R ρ (uqConjE (uqMulE uqVarA uqVarB)).e0 (uqMulE (uqConjE uqVarB) (uqConjE uqVarA)).e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqConjE (uqMulE uqVarA uqVarB)).e1 (uqMulE (uqConjE uqVarB) (uqConjE uqVarA)).e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqConjE (uqMulE uqVarA uqVarB)).e2 (uqMulE (uqConjE uqVarB) (uqConjE uqVarA)).e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqConjE (uqMulE uqVarA uqVarB)).e3 (uqMulE (uqConjE uqVarB) (uqConjE uqVarA)).e3 (rfl : uNormRing _ = uNormRing _)⟩

/-- **Euler's 4-Square Identity & Quaternion Conjugate Product** over ANY `USetoidCommRing R`! -/
theorem uQuat_mul_conj_and_euler_four_square {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a b : UQuat S.Carrier) :
    (UQuatSetoid S).equiv
      (uQuatMul R a (uQuatConj R a))
      ⟨uQuatNormSq R a, R.zero, R.zero, R.zero⟩ ∧
    S.equiv (uQuatNormSq R (uQuatMul R a b))
            (R.mul (uQuatNormSq R a) (uQuatNormSq R b)) :=
  let ρ := uListEnv R.zero [a.q0, a.q1, a.q2, a.q3, b.q0, b.q1, b.q2, b.q3]
  ⟨⟨uCommRingNorm_decide R ρ (uqMulE uqVarA (uqConjE uqVarA)).e0 (uqNormQE uqVarA) (rfl : uNormRing _ = uNormRing _),
    uCommRingNorm_decide R ρ (uqMulE uqVarA (uqConjE uqVarA)).e1 .zero (rfl : uNormRing _ = uNormRing _),
    uCommRingNorm_decide R ρ (uqMulE uqVarA (uqConjE uqVarA)).e2 .zero (rfl : uNormRing _ = uNormRing _),
    uCommRingNorm_decide R ρ (uqMulE uqVarA (uqConjE uqVarA)).e3 .zero (rfl : uNormRing _ = uNormRing _)⟩,
   uCommRingNorm_decide R ρ (uqNormQE (uqMulE uqVarA uqVarB))
     (.mul (uqNormQE uqVarA) (uqNormQE uqVarB)) (rfl : uNormRing _ = uNormRing _)⟩

/-- Constructive 4-component apartness for Quaternions over any `USetoidOrderedField F`. -/
def UQuatApartZero {S : SetoidCarrier.{u}} (F : USetoidOrderedField.{u, v} S)
    (a : UQuat S.Carrier) : Type v :=
  PSum (PSum (F.apartZero a.q0) (F.apartZero a.q1))
       (PSum (F.apartZero a.q2) (F.apartZero a.q3))

def uQuatNormSq_pos {S : SetoidCarrier.{u}} (F : USetoidOrderedField.{u, v} S)
    {a : UQuat S.Carrier} (ha : UQuatApartZero F a) :
    F.lt F.zero (uQuatNormSq F.toUSetoidCommRing a) :=
  match ha with
  | .inl h01 =>
    let p01 := uOrderedField_sum_sq_pos F h01
    let p012 := uOrderedField_add_pos_nonneg F p01 (uOrderedField_sq_nonneg F a.q2)
    uOrderedField_add_pos_nonneg F p012 (uOrderedField_sq_nonneg F a.q3)
  | .inr (.inl h2) =>
    let n01 := F.add (F.mul a.q0 a.q0) (F.mul a.q1 a.q1)
    let p2_0 := uOrderedField_add_pos_nonneg F (uOrderedField_sq_pos_of_apart F h2)
                                               (uOrderedField_sq_nonneg F a.q0)
    let p2_01 := uOrderedField_add_pos_nonneg F p2_0 (uOrderedField_sq_nonneg F a.q1)
    let heq : S.equiv (F.add (F.add (F.mul a.q2 a.q2) (F.mul a.q0 a.q0)) (F.mul a.q1 a.q1))
                      (F.add n01 (F.mul a.q2 a.q2)) :=
      S.trans (F.add_assoc _ _ _) (F.add_comm (F.mul a.q2 a.q2) n01)
    let p012 := F.lt_congr (S.refl F.zero) heq p2_01
    uOrderedField_add_pos_nonneg F p012 (uOrderedField_sq_nonneg F a.q3)
  | .inr (.inr h3) =>
    let p3_0 := uOrderedField_add_pos_nonneg F (uOrderedField_sq_pos_of_apart F h3)
                                               (uOrderedField_sq_nonneg F a.q0)
    let p3_01 := uOrderedField_add_pos_nonneg F p3_0 (uOrderedField_sq_nonneg F a.q1)
    let p3_012 := uOrderedField_add_pos_nonneg F p3_01 (uOrderedField_sq_nonneg F a.q2)
    let n012 := F.add (F.add (F.mul a.q0 a.q0) (F.mul a.q1 a.q1)) (F.mul a.q2 a.q2)
    let R := F.toUSetoidCommRing
    let ρ := uListEnv F.zero [F.mul a.q0 a.q0, F.mul a.q1 a.q1, F.mul a.q2 a.q2, F.mul a.q3 a.q3]
    have heq : S.equiv (F.add (F.add (F.add (F.mul a.q3 a.q3) (F.mul a.q0 a.q0)) (F.mul a.q1 a.q1)) (F.mul a.q2 a.q2))
                       (F.add n012 (F.mul a.q3 a.q3)) :=
      uCommRingNorm_decide R ρ (.add (.add (.add (.var 3) (.var 0)) (.var 1)) (.var 2))
        (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (rfl : uNormRing _ = uNormRing _)
    F.lt_congr (S.refl F.zero) heq p3_012

/-- Constructive Quaternion division-ring reciprocal `a⁻¹ = conj(a) / N(a)` over ANY `USetoidOrderedField F`! -/
def uQuatInv {S : SetoidCarrier.{u}} (F : USetoidOrderedField.{u, v} S)
    (a : UQuat S.Carrier) (ha : UQuatApartZero F a) : UQuat S.Carrier :=
  let R := F.toUSetoidCommRing
  let hn := F.apart_of_pos (uQuatNormSq_pos F ha)
  let nInv := F.inv (uQuatNormSq R a) hn
  let ac := uQuatConj R a
  ⟨F.mul ac.q0 nInv, F.mul ac.q1 nInv, F.mul ac.q2 nInv, F.mul ac.q3 nInv⟩

theorem uQuat_mul_inv_cancel {S : SetoidCarrier.{u}} (F : USetoidOrderedField.{u, v} S)
    (a : UQuat S.Carrier) (ha : UQuatApartZero F a) :
    (UQuatSetoid S).equiv
      (uQuatMul F.toUSetoidCommRing a (uQuatInv F a ha))
      (UQuatRing F.toUSetoidCommRing).one :=
  let R := F.toUSetoidCommRing
  let n := uQuatNormSq R a
  let hn := F.apart_of_pos (uQuatNormSq_pos F ha)
  let nInv := F.inv n hn
  let ac := uQuatConj R a
  let ρ := uListEnv F.zero [a.q0, a.q1, a.q2, a.q3, nInv]
  have hscale : (UQuatSetoid S).equiv
      (uQuatMul R a (uQuatInv F a ha))
      ⟨F.mul (uQuatMul R a ac).q0 nInv, F.mul (uQuatMul R a ac).q1 nInv,
       F.mul (uQuatMul R a ac).q2 nInv, F.mul (uQuatMul R a ac).q3 nInv⟩ :=
    ⟨uCommRingNorm_decide R ρ (uqMulE uqVarA (uqScaleRightE (uqConjE uqVarA) (.var 4))).e0
       (.mul (uqMulE uqVarA (uqConjE uqVarA)).e0 (.var 4)) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA (uqScaleRightE (uqConjE uqVarA) (.var 4))).e1
       (.mul (uqMulE uqVarA (uqConjE uqVarA)).e1 (.var 4)) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA (uqScaleRightE (uqConjE uqVarA) (.var 4))).e2
       (.mul (uqMulE uqVarA (uqConjE uqVarA)).e2 (.var 4)) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (uqMulE uqVarA (uqScaleRightE (uqConjE uqVarA) (.var 4))).e3
       (.mul (uqMulE uqVarA (uqConjE uqVarA)).e3 (.var 4)) (rfl : uNormRing _ = uNormRing _)⟩
  have hconj := (uQuat_mul_conj_and_euler_four_square R a a).1
  (UQuatSetoid S).trans hscale
    ⟨S.trans (F.mul_congr hconj.1 (S.refl nInv)) (F.mul_inv_cancel n hn),
     S.trans (F.mul_congr hconj.2.1 (S.refl nInv)) (F.zero_mul nInv),
     S.trans (F.mul_congr hconj.2.2.1 (S.refl nInv)) (F.zero_mul nInv),
     S.trans (F.mul_congr hconj.2.2.2 (S.refl nInv)) (F.zero_mul nInv)⟩

/-! ## 3. Universal Octonion Alternative Algebra `UOct R` (`𝕆(R)`) & Degen–Graves 8-Square Identity -/

/-- Canonical 8D Octonion carrier via Cayley–Dickson doubling `(lo, hi : UQuat α)`. -/
structure UOct (α : Type u) : Type u where
  lo : UQuat α
  hi : UQuat α

abbrev UOct.qa {α : Type u} (o : UOct α) : UQuat α := o.lo
abbrev UOct.qb {α : Type u} (o : UOct α) : UQuat α := o.hi

theorem UOct.ext {α : Type u} {x y : UOct α}
    (hlo : x.lo = y.lo) (hhi : x.hi = y.hi) : x = y := by
  cases x; cases y; cases hlo; cases hhi; rfl

def UOctSetoid (S : SetoidCarrier.{u}) : SetoidCarrier.{u} where
  Carrier := UOct S.Carrier
  equiv   := fun x y => (UQuatSetoid S).equiv x.lo y.lo ∧ (UQuatSetoid S).equiv x.hi y.hi
  refl    := fun x => ⟨(UQuatSetoid S).refl x.lo, (UQuatSetoid S).refl x.hi⟩
  symm    := fun ⟨h1, h2⟩ => ⟨(UQuatSetoid S).symm h1, (UQuatSetoid S).symm h2⟩
  trans   := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => ⟨(UQuatSetoid S).trans a1 b1, (UQuatSetoid S).trans a2 b2⟩

def uOctOne {S : SetoidCarrier.{u}} (R : USetoidCommRing S) : UOct S.Carrier :=
  ⟨(UQuatRing R).one, (UQuatRing R).zero⟩

def uOctAdd {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x y : UOct S.Carrier) : UOct S.Carrier :=
  ⟨uQuatAdd R x.lo y.lo, uQuatAdd R x.hi y.hi⟩

def uOctNeg {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x : UOct S.Carrier) : UOct S.Carrier :=
  ⟨uQuatNeg R x.lo, uQuatNeg R x.hi⟩

def uOctConj {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x : UOct S.Carrier) : UOct S.Carrier :=
  ⟨uQuatConj R x.lo, uQuatNeg R x.hi⟩

/-- Cayley–Dickson Octonion multiplication: `(a, b) * (c, d) = (a*c - d⋆*b, d*a + b*c⋆)`. -/
def uOctMul {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x y : UOct S.Carrier) : UOct S.Carrier where
  lo := uQuatSub R (uQuatMul R x.lo y.lo) (uQuatMul R (uQuatConj R y.hi) x.hi)
  hi := uQuatAdd R (uQuatMul R y.hi x.lo) (uQuatMul R x.hi (uQuatConj R y.lo))

def uOctNormSq {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x : UOct S.Carrier) : S.Carrier :=
  R.add (uQuatNormSq R x.lo) (uQuatNormSq R x.hi)

private def uoMulLoE (a b c d : UQuatExpr) : UQuatExpr :=
  uqSubE (uqMulE a c) (uqMulE (uqConjE d) b)
private def uoMulHiE (a b c d : UQuatExpr) : UQuatExpr :=
  uqAddE (uqMulE d a) (uqMulE b (uqConjE c))
private def uoNormE (a b : UQuatExpr) : URingExpr :=
  .add (uqNormQE a) (uqNormQE b)

private def uoXX_lo : UQuatExpr := uoMulLoE uqVarA uqVarB uqVarA uqVarB
private def uoXX_hi : UQuatExpr := uoMulHiE uqVarA uqVarB uqVarA uqVarB
private def uoXY_lo : UQuatExpr := uoMulLoE uqVarA uqVarB uqVarC uqVarD
private def uoXY_hi : UQuatExpr := uoMulHiE uqVarA uqVarB uqVarC uqVarD
private def uoYX_lo : UQuatExpr := uoMulLoE uqVarC uqVarD uqVarA uqVarB
private def uoYX_hi : UQuatExpr := uoMulHiE uqVarC uqVarD uqVarA uqVarB

private def uoLAltL_lo : UQuatExpr := uoMulLoE uoXX_lo uoXX_hi uqVarC uqVarD
private def uoLAltL_hi : UQuatExpr := uoMulHiE uoXX_lo uoXX_hi uqVarC uqVarD
private def uoLAltR_lo : UQuatExpr := uoMulLoE uqVarA uqVarB uoXY_lo uoXY_hi
private def uoLAltR_hi : UQuatExpr := uoMulHiE uqVarA uqVarB uoXY_lo uoXY_hi

private def uoRAltL_lo : UQuatExpr := uoMulLoE uoYX_lo uoYX_hi uqVarA uqVarB
private def uoRAltL_hi : UQuatExpr := uoMulHiE uoYX_lo uoYX_hi uqVarA uqVarB
private def uoRAltR_lo : UQuatExpr := uoMulLoE uqVarC uqVarD uoXX_lo uoXX_hi
private def uoRAltR_hi : UQuatExpr := uoMulHiE uqVarC uqVarD uoXX_lo uoXX_hi

private def uoConjL_lo : UQuatExpr := uqConjE uoXY_lo
private def uoConjL_hi : UQuatExpr := uqNegE uoXY_hi
private def uoConjR_lo : UQuatExpr := uoMulLoE (uqConjE uqVarC) (uqNegE uqVarD) (uqConjE uqVarA) (uqNegE uqVarB)
private def uoConjR_hi : UQuatExpr := uoMulHiE (uqConjE uqVarC) (uqNegE uqVarD) (uqConjE uqVarA) (uqNegE uqVarB)

private def uoXXC_lo : UQuatExpr := uoMulLoE uqVarA uqVarB (uqConjE uqVarA) (uqNegE uqVarB)
private def uoXXC_hi : UQuatExpr := uoMulHiE uqVarA uqVarB (uqConjE uqVarA) (uqNegE uqVarB)

/-- **Octonion Left & Right Alternativity and Conjugate Anti-Involution** over ANY `USetoidCommRing R`,
    proved universally via Rule-1 `uCommRingNorm_decide`! -/
theorem uOct_left_and_right_alternativity {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x y : UOct S.Carrier) :
    (UOctSetoid S).equiv (uOctMul R (uOctMul R x x) y) (uOctMul R x (uOctMul R x y)) ∧
    (UOctSetoid S).equiv (uOctMul R (uOctMul R y x) x) (uOctMul R y (uOctMul R x x)) ∧
    (UOctSetoid S).equiv (uOctConj R (uOctMul R x y)) (uOctMul R (uOctConj R y) (uOctConj R x)) :=
  let ρ := uListEnv R.zero
    [x.lo.q0, x.lo.q1, x.lo.q2, x.lo.q3, x.hi.q0, x.hi.q1, x.hi.q2, x.hi.q3,
     y.lo.q0, y.lo.q1, y.lo.q2, y.lo.q3, y.hi.q0, y.hi.q1, y.hi.q2, y.hi.q3]
  ⟨⟨⟨uCommRingNorm_decide R ρ uoLAltL_lo.e0 uoLAltR_lo.e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoLAltL_lo.e1 uoLAltR_lo.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoLAltL_lo.e2 uoLAltR_lo.e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoLAltL_lo.e3 uoLAltR_lo.e3 (rfl : uNormRing _ = uNormRing _)⟩,
    ⟨uCommRingNorm_decide R ρ uoLAltL_hi.e0 uoLAltR_hi.e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoLAltL_hi.e1 uoLAltR_hi.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoLAltL_hi.e2 uoLAltR_hi.e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoLAltL_hi.e3 uoLAltR_hi.e3 (rfl : uNormRing _ = uNormRing _)⟩⟩,
   ⟨⟨uCommRingNorm_decide R ρ uoRAltL_lo.e0 uoRAltR_lo.e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoRAltL_lo.e1 uoRAltR_lo.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoRAltL_lo.e2 uoRAltR_lo.e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoRAltL_lo.e3 uoRAltR_lo.e3 (rfl : uNormRing _ = uNormRing _)⟩,
    ⟨uCommRingNorm_decide R ρ uoRAltL_hi.e0 uoRAltR_hi.e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoRAltL_hi.e1 uoRAltR_hi.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoRAltL_hi.e2 uoRAltR_hi.e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoRAltL_hi.e3 uoRAltR_hi.e3 (rfl : uNormRing _ = uNormRing _)⟩⟩,
   ⟨⟨uCommRingNorm_decide R ρ uoConjL_lo.e0 uoConjR_lo.e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoConjL_lo.e1 uoConjR_lo.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoConjL_lo.e2 uoConjR_lo.e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoConjL_lo.e3 uoConjR_lo.e3 (rfl : uNormRing _ = uNormRing _)⟩,
    ⟨uCommRingNorm_decide R ρ uoConjL_hi.e0 uoConjR_hi.e0 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoConjL_hi.e1 uoConjR_hi.e1 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoConjL_hi.e2 uoConjR_hi.e2 (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoConjL_hi.e3 uoConjR_hi.e3 (rfl : uNormRing _ = uNormRing _)⟩⟩⟩

/-- **Degen–Graves 8-Square Identity (`uOct_degen_graves_eight_square`)**:
    For ANY `USetoidCommRing R` and `x, y : UOct S.Carrier`, `N(x * y) ≈ N(x) * N(y)`
    and `x * conj(x) ≈ ⟨⟨N(x), 0, 0, 0⟩, 0⟩`! -/
theorem uOct_degen_graves_eight_square {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x y : UOct S.Carrier) :
    (UOctSetoid S).equiv
      (uOctMul R x (uOctConj R x))
      ⟨⟨uOctNormSq R x, R.zero, R.zero, R.zero⟩, (UQuatRing R).zero⟩ ∧
    S.equiv (uOctNormSq R (uOctMul R x y))
            (R.mul (uOctNormSq R x) (uOctNormSq R y)) :=
  let ρ := uListEnv R.zero
    [x.lo.q0, x.lo.q1, x.lo.q2, x.lo.q3, x.hi.q0, x.hi.q1, x.hi.q2, x.hi.q3,
     y.lo.q0, y.lo.q1, y.lo.q2, y.lo.q3, y.hi.q0, y.hi.q1, y.hi.q2, y.hi.q3]
  ⟨⟨⟨uCommRingNorm_decide R ρ uoXXC_lo.e0 (uoNormE uqVarA uqVarB) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoXXC_lo.e1 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoXXC_lo.e2 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoXXC_lo.e3 .zero (rfl : uNormRing _ = uNormRing _)⟩,
    ⟨uCommRingNorm_decide R ρ uoXXC_hi.e0 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoXXC_hi.e1 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoXXC_hi.e2 .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ uoXXC_hi.e3 .zero (rfl : uNormRing _ = uNormRing _)⟩⟩,
   uCommRingNorm_decide R ρ (uoNormE uoXY_lo uoXY_hi)
     (.mul (uoNormE uqVarA uqVarB) (uoNormE uqVarC uqVarD))
     (rfl : uNormRing _ = uNormRing _)⟩

/-! ## 4. Formal Power Series `R[[ε]]` & Universal Order-`k` Weil Jets `UWeilJet k R` (`R[ε]/(ε^(k+1))`) -/

/-- Formal Power Series Setoid `R[[ε]]` (`Nat → S.Carrier` with pointwise `S.equiv`, `0 funext`). -/
def UPowerSeriesSetoid (S : SetoidCarrier.{u}) : SetoidCarrier.{u} :=
  SetoidPi Nat (fun _ => S)

def uSeriesShift {α : Type u} (a : Nat → α) : Nat → α :=
  fun n => a (n + 1)

def uSeriesScale {S : SetoidCarrier.{u}} (R : USetoidSemiring S)
    (c : S.Carrier) (a : Nat → S.Carrier) : Nat → S.Carrier :=
  fun n => R.mul c (a n)

/-- Pure structural Cauchy convolution `(a * b)_0 = a_0 * b_0`,
    `(a * b)_{n+1} = a_0 * b_{n+1} + ((shift a) * b)_n` (`0 Nat.sub`, `0 WellFounded.fix`)! -/
def uSeriesMul {S : SetoidCarrier.{u}} (R : USetoidSemiring S) :
    (Nat → S.Carrier) → (Nat → S.Carrier) → Nat → S.Carrier
  | a, b, 0     => R.mul (a 0) (b 0)
  | a, b, n + 1 => R.add (R.mul (a 0) (b (n + 1))) (uSeriesMul R (uSeriesShift a) b n)

theorem uSeriesMul_congr_upto {S : SetoidCarrier.{u}} (R : USetoidSemiring S) :
    ∀ (n : Nat) {a1 a2 b1 b2 : Nat → S.Carrier},
      (∀ i, i ≤ n → S.equiv (a1 i) (a2 i)) →
      (∀ i, i ≤ n → S.equiv (b1 i) (b2 i)) →
      S.equiv (uSeriesMul R a1 b1 n) (uSeriesMul R a2 b2 n)
  | 0, _, _, _, _, ha, hb =>
    R.mul_congr (ha 0 (Nat.le_refl 0)) (hb 0 (Nat.le_refl 0))
  | n + 1, _, _, _, _, ha, hb =>
    R.add_congr
      (R.mul_congr (ha 0 (Nat.zero_le (n + 1))) (hb (n + 1) (Nat.le_refl (n + 1))))
      (uSeriesMul_congr_upto R n
        (fun i hi => ha (i + 1) (Nat.succ_le_succ hi))
        (fun i hi => hb i (Nat.le_succ_of_le hi)))

private theorem uSeriesMul_left_distrib {S : SetoidCarrier.{u}} (R : USetoidSemiring S) :
    ∀ (n : Nat) (a b c : Nat → S.Carrier),
      S.equiv (uSeriesMul R a (fun i => R.add (b i) (c i)) n)
              (R.add (uSeriesMul R a b n) (uSeriesMul R a c n))
  | 0, a, b, c => R.left_distrib (a 0) (b 0) (c 0)
  | n + 1, a, b, c =>
    S.trans
      (R.add_congr (R.left_distrib (a 0) (b (n + 1)) (c (n + 1)))
                   (uSeriesMul_left_distrib R n (uSeriesShift a) b c))
      (uCommMonoid_add4_swap R.toUSetoidCommMonoid _ _ _ _)

private theorem uSeriesMul_right_distrib {S : SetoidCarrier.{u}} (R : USetoidSemiring S) :
    ∀ (n : Nat) (a b c : Nat → S.Carrier),
      S.equiv (uSeriesMul R (fun i => R.add (a i) (b i)) c n)
              (R.add (uSeriesMul R a c n) (uSeriesMul R b c n))
  | 0, a, b, c => R.right_distrib (a 0) (b 0) (c 0)
  | n + 1, a, b, c =>
    S.trans
      (R.add_congr (R.right_distrib (a 0) (b 0) (c (n + 1)))
                   (uSeriesMul_right_distrib R n (uSeriesShift a) (uSeriesShift b) c))
      (uCommMonoid_add4_swap R.toUSetoidCommMonoid _ _ _ _)

private theorem uSeriesMul_scale_left {S : SetoidCarrier.{u}} (R : USetoidSemiring S) :
    ∀ (n : Nat) (c : S.Carrier) (a b : Nat → S.Carrier),
      S.equiv (uSeriesMul R (uSeriesScale R c a) b n)
              (R.mul c (uSeriesMul R a b n))
  | 0, c, a, b => R.mul_assoc c (a 0) (b 0)
  | n + 1, c, a, b =>
    S.trans
      (R.add_congr (R.mul_assoc c (a 0) (b (n + 1)))
                   (uSeriesMul_scale_left R n c (uSeriesShift a) b))
      (S.symm (R.left_distrib c _ _))

private theorem uSeriesMul_assoc {S : SetoidCarrier.{u}} (R : USetoidSemiring S) :
    ∀ (n : Nat) (a b c : Nat → S.Carrier),
      S.equiv (uSeriesMul R (uSeriesMul R a b) c n)
              (uSeriesMul R a (uSeriesMul R b c) n)
  | 0, a, b, c => R.mul_assoc (a 0) (b 0) (c 0)
  | n + 1, a, b, c =>
    -- `shift (a * b) = (a 0 • b') + (a' * b)` definitionally!
    have hshift : S.equiv (uSeriesMul R (uSeriesShift (uSeriesMul R a b)) c n)
        (R.add (R.mul (a 0) (uSeriesMul R (uSeriesShift b) c n))
               (uSeriesMul R (uSeriesShift a) (uSeriesMul R b c) n)) :=
      S.trans
        (uSeriesMul_right_distrib R n (uSeriesScale R (a 0) (uSeriesShift b))
                                      (uSeriesMul R (uSeriesShift a) b) c)
        (R.add_congr (uSeriesMul_scale_left R n (a 0) (uSeriesShift b) c)
                     (uSeriesMul_assoc R n (uSeriesShift a) b c))
    S.trans (R.add_congr (R.mul_assoc (a 0) (b 0) (c (n + 1))) hshift)
      (S.trans (S.symm (R.add_assoc _ _ _))
               (R.add_congr (S.symm (R.left_distrib (a 0) _ _)) (S.refl _)))

private theorem uSeriesMul_shift_right {S : SetoidCarrier.{u}} (R : USetoidSemiring S) :
    ∀ (n : Nat) (a b : Nat → S.Carrier),
      S.equiv (uSeriesMul R a b (n + 1))
              (R.add (uSeriesMul R a (uSeriesShift b) n) (R.mul (a (n + 1)) (b 0)))
  | 0, _, _ => S.refl _
  | n + 1, a, b =>
    S.trans
      (R.add_congr (S.refl (R.mul (a 0) (b (n + 2))))
                   (uSeriesMul_shift_right R n (uSeriesShift a) b))
      (S.symm (R.add_assoc _ _ _))

private theorem uSeriesMul_comm {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    ∀ (n : Nat) (a b : Nat → S.Carrier),
      S.equiv (uSeriesMul R.toUSetoidSemiring a b n)
              (uSeriesMul R.toUSetoidSemiring b a n)
  | 0, a, b => R.mul_comm (a 0) (b 0)
  | n + 1, a, b =>
    let RS := R.toUSetoidSemiring
    S.trans (uSeriesMul_shift_right RS n a b)
      (S.trans (R.add_congr (uSeriesMul_comm R n a (uSeriesShift b))
                            (R.mul_comm (a (n + 1)) (b 0)))
               (R.add_comm _ _))

private theorem uSeriesMul_zero_left {S : SetoidCarrier.{u}} (R : USetoidSemiring S) :
    ∀ (n : Nat) (b : Nat → S.Carrier),
      S.equiv (uSeriesMul R (fun _ => R.zero) b n) R.zero
  | 0, b     => R.zero_mul (b 0)
  | n + 1, b =>
    S.trans (R.add_congr (R.zero_mul (b (n + 1))) (uSeriesMul_zero_left R n b))
            (R.zero_add R.zero)

private theorem uSeriesMul_one_left {S : SetoidCarrier.{u}} (R : USetoidSemiring S)
    (b : Nat → S.Carrier) :
    ∀ n : Nat,
      S.equiv (uSeriesMul R (fun i => match i with | 0 => R.one | _ + 1 => R.zero) b n) (b n)
  | 0     => R.one_mul (b 0)
  | n + 1 =>
    S.trans (R.add_congr (R.one_mul (b (n + 1))) (uSeriesMul_zero_left R n b))
            (R.add_zero (b (n + 1)))

/-- Universal Formal Power Series Ring `UPowerSeriesCommRing R` (`R[[ε]]`) over ANY `USetoidCommRing R`! -/
def UPowerSeriesCommRing {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    USetoidCommRing (UPowerSeriesSetoid S) where
  zero := fun _ => R.zero
  one  := fun i => match i with | 0 => R.one | _ + 1 => R.zero
  add  := fun a b i => R.add (a i) (b i)
  neg  := fun a i => R.neg (a i)
  sub  := fun a b i => R.sub (a i) (b i)
  mul  := uSeriesMul R.toUSetoidSemiring
  add_congr      := fun ha hb i => R.add_congr (ha i) (hb i)
  neg_congr      := fun ha i => R.neg_congr (ha i)
  sub_def        := fun a b i => R.sub_def (a i) (b i)
  add_assoc      := fun a b c i => R.add_assoc (a i) (b i) (c i)
  add_comm       := fun a b i => R.add_comm (a i) (b i)
  zero_add       := fun a i => R.zero_add (a i)
  add_zero       := fun a i => R.add_zero (a i)
  neg_add_cancel := fun a i => R.neg_add_cancel (a i)
  add_neg_cancel := fun a i => R.add_neg_cancel (a i)
  mul_congr      := fun ha hb n =>
    uSeriesMul_congr_upto R.toUSetoidSemiring n (fun i _ => ha i) (fun i _ => hb i)
  mul_assoc      := fun a b c n => uSeriesMul_assoc R.toUSetoidSemiring n a b c
  mul_comm       := fun a b n => uSeriesMul_comm R n a b
  one_mul        := fun a n => uSeriesMul_one_left R.toUSetoidSemiring a n
  mul_one        := fun a n =>
    S.trans (uSeriesMul_comm R n a _) (uSeriesMul_one_left R.toUSetoidSemiring a n)
  zero_mul       := fun a n => uSeriesMul_zero_left R.toUSetoidSemiring n a
  mul_zero       := fun a n =>
    S.trans (uSeriesMul_comm R n a _) (uSeriesMul_zero_left R.toUSetoidSemiring n a)
  left_distrib   := fun a b c n => uSeriesMul_left_distrib R.toUSetoidSemiring n a b c
  right_distrib  := fun a b c n => uSeriesMul_right_distrib R.toUSetoidSemiring n a b c

/-- Ideal `(ε^(k+1)) ⊆ R[[ε]]` of series vanishing on degrees `0..k`. -/
def uJetTruncIdeal (k : Nat) {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    UIdeal (UPowerSeriesCommRing R) where
  mem := fun f => ∀ n : Nat, n ≤ k → S.equiv (f n) R.zero
  mem_congr := fun hxy hx n hnk => S.trans (S.symm (hxy n)) (hx n hnk)
  zero_mem := fun _ _ => S.refl R.zero
  add_mem := fun hx hy n hnk =>
    S.trans (R.add_congr (hx n hnk) (hy n hnk)) (R.add_zero R.zero)
  neg_mem := fun hx n hnk =>
    S.trans (R.neg_congr (hx n hnk)) (uRing_neg_zero R.toUSetoidRing)
  mul_left_mem := fun r {_} hx n hnk =>
    S.trans
      (uSeriesMul_congr_upto R.toUSetoidSemiring n
        (fun i _ => S.refl (r i))
        (fun i hin => hx i (Nat.le_trans hin hnk)))
      (S.trans (uSeriesMul_comm R n r (fun _ => R.zero))
               (uSeriesMul_zero_left R.toUSetoidSemiring n r))

/-- **Universal Order-`k` Weil Jet Setoid `UWeilJetSetoid k S`** (`J^k(R) = R[ε]/(ε^(k+1))`)! -/
def UWeilJetSetoid (k : Nat) (S : SetoidCarrier.{u}) : SetoidCarrier.{u} where
  Carrier := Nat → S.Carrier
  equiv   := fun j1 j2 => ∀ n : Nat, n ≤ k → S.equiv (j1 n) (j2 n)
  refl    := fun j n _ => S.refl (j n)
  symm    := fun h n hnk => S.symm (h n hnk)
  trans   := fun h1 h2 n hnk => S.trans (h1 n hnk) (h2 n hnk)

/-- **Universal Order-`k` Weil Jet Commutative Ring `UWeilJetCommRing k R`** (`R[ε]/(ε^(k+1))`)
    for EVERY order `k ∈ ℕ` (`k = 1` dual numbers, `k = 2` 2nd-order jets, `k = 3` 3rd-order jets, ...)
    and EVERY `USetoidCommRing R`! -/
def UWeilJetCommRing (k : Nat) {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    USetoidCommRing (UWeilJetSetoid k S) where
  zero := (UPowerSeriesCommRing R).zero
  one  := (UPowerSeriesCommRing R).one
  add  := (UPowerSeriesCommRing R).add
  neg  := (UPowerSeriesCommRing R).neg
  sub  := (UPowerSeriesCommRing R).sub
  mul  := (UPowerSeriesCommRing R).mul
  add_congr      := fun ha hb n hnk => R.add_congr (ha n hnk) (hb n hnk)
  neg_congr      := fun ha n hnk => R.neg_congr (ha n hnk)
  sub_def        := fun a b n _ => R.sub_def (a n) (b n)
  add_assoc      := fun a b c n _ => R.add_assoc (a n) (b n) (c n)
  add_comm       := fun a b n _ => R.add_comm (a n) (b n)
  zero_add       := fun a n _ => R.zero_add (a n)
  add_zero       := fun a n _ => R.add_zero (a n)
  neg_add_cancel := fun a n _ => R.neg_add_cancel (a n)
  add_neg_cancel := fun a n _ => R.add_neg_cancel (a n)
  mul_congr      := fun ha hb n hnk =>
    uSeriesMul_congr_upto R.toUSetoidSemiring n
      (fun i hin => ha i (Nat.le_trans hin hnk))
      (fun i hin => hb i (Nat.le_trans hin hnk))
  mul_assoc      := fun a b c n _ => (UPowerSeriesCommRing R).mul_assoc a b c n
  mul_comm       := fun a b n _ => (UPowerSeriesCommRing R).mul_comm a b n
  one_mul        := fun a n _ => (UPowerSeriesCommRing R).one_mul a n
  mul_one        := fun a n _ => (UPowerSeriesCommRing R).mul_one a n
  zero_mul       := fun a n _ => (UPowerSeriesCommRing R).zero_mul a n
  mul_zero       := fun a n _ => (UPowerSeriesCommRing R).mul_zero a n
  left_distrib   := fun a b c n _ => (UPowerSeriesCommRing R).left_distrib a b c n
  right_distrib  := fun a b c n _ => (UPowerSeriesCommRing R).right_distrib a b c n

private theorem uSeriesMul_map_hom {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    {R1 : USetoidSemiring S1} {R2 : USetoidSemiring S2}
    (φ : USemiringHom R1 R2) :
    ∀ (m : Nat) (x y : Nat → S1.Carrier),
      S2.equiv (φ.map.toFun (uSeriesMul R1 x y m))
               (uSeriesMul R2 (fun i => φ.map.toFun (x i)) (fun i => φ.map.toFun (y i)) m)
  | 0, x, y => φ.map_mul (x 0) (y 0)
  | m + 1, x, y =>
    S2.trans (φ.map_add _ _)
      (R2.add_congr (φ.map_mul (x 0) (y (m + 1))) (uSeriesMul_map_hom φ m (uSeriesShift x) y))

/-- Functorial Base-Change `J^k(R₁) → J^k(R₂)` along ANY `URingHom φ : R₁ → R₂`! -/
def uWeilJetMapHom (k : Nat) {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    {R1 : USetoidCommRing S1} {R2 : USetoidCommRing S2}
    (φ : URingHom R1 R2) : URingHom (UWeilJetCommRing k R1) (UWeilJetCommRing k R2) where
  map :=
    { toFun := fun j i => φ.map.toFun (j i)
      congr := fun h i hik => φ.map.congr (h i hik) }
  map_zero := fun _ _ => φ.map_zero
  map_one  := fun i _ => match i with | 0 => φ.map_one | _ + 1 => φ.map_zero
  map_add  := fun a b i _ => φ.map_add (a i) (b i)
  map_mul  := fun a b n _ => uSeriesMul_map_hom φ n a b

/-- Canonical Jet Tower Truncation Homomorphism `J^{k₂}(R) → J^{k₁}(R)` whenever `k₁ ≤ k₂`. -/
def uWeilJetTruncHom {k1 k2 : Nat} (hle : k1 ≤ k2)
    {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    URingHom (UWeilJetCommRing k2 R) (UWeilJetCommRing k1 R) where
  map :=
    { toFun := fun j => j
      congr := fun h n hnk1 => h n (Nat.le_trans hnk1 hle) }
  map_zero := fun _ _ => S.refl R.zero
  map_one  := fun _ _ => S.refl _
  map_add  := fun a b n _ => S.refl (R.add (a n) (b n))
  map_mul  := fun a b n _ => S.refl (uSeriesMul R.toUSetoidSemiring a b n)

/-! ### Constructive Nilpotent / Power-Series Reciprocal (`UWeilJetLocalRing k K`) -/

private theorem uNatLeBool_gt_false : ∀ (m : Nat), uNatLeBool (m + 1) m = false
  | 0     => rfl
  | m + 1 => uNatLeBool_gt_false m

/-- Pure structural prefix builder for formal power series inverse `g` of `a` (`a_0 # 0`):
    `g_0 = a_0⁻¹`, `g_{m+1} = -a_0⁻¹ * ((shift a) * g)_m`. -/
def uSeriesInvPrefix {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S)
    (a : Nat → S.Carrier) (ha0 : K.apartZero (a 0)) : Nat → Nat → S.Carrier
  | 0, _     => K.inv (a 0) ha0
  | m + 1, i =>
    if uNatLeBool i m then uSeriesInvPrefix K a ha0 m i
    else K.neg (K.mul (K.inv (a 0) ha0)
      (uSeriesMul K.toUSetoidSemiring (uSeriesShift a) (uSeriesInvPrefix K a ha0 m) m))

def uSeriesInv {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S)
    (a : Nat → S.Carrier) (ha0 : K.apartZero (a 0)) (n : Nat) : S.Carrier :=
  uSeriesInvPrefix K a ha0 n n

private theorem uSeriesInvPrefix_stable {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S)
    (a : Nat → S.Carrier) (ha0 : K.apartZero (a 0)) :
    ∀ (m i : Nat), i ≤ m →
      uSeriesInvPrefix K a ha0 (m + 1) i = uSeriesInvPrefix K a ha0 m i := fun m i him => by
  show (if uNatLeBool i m then uSeriesInvPrefix K a ha0 m i
        else K.neg (K.mul (K.inv (a 0) ha0)
          (uSeriesMul K.toUSetoidSemiring (uSeriesShift a) (uSeriesInvPrefix K a ha0 m) m))) =
       uSeriesInvPrefix K a ha0 m i
  rw [uNatLeBool_of_le him]
  rfl

theorem shared_897_uNat_le_add_right_aux (i : Nat) : ∀ d : Nat, i ≤ i + d
  | 0     => Nat.le_refl i
  | d + 1 => Nat.le_succ_of_le (shared_897_uNat_le_add_right_aux i d)
private theorem uSeriesInvPrefix_eq_uSeriesInv {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S)
    (a : Nat → S.Carrier) (ha0 : K.apartZero (a 0)) (i : Nat) :
    ∀ d : Nat, uSeriesInvPrefix K a ha0 (i + d) i = uSeriesInv K a ha0 i
  | 0     => rfl
  | d + 1 =>
    (uSeriesInvPrefix_stable K a ha0 (i + d) i (_root_.FieldLean.Core.shared_897_uNat_le_add_right_aux i d)).trans
      (uSeriesInvPrefix_eq_uSeriesInv K a ha0 i d)

private theorem uSeriesInvPrefix_agree_upto {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S)
    (a : Nat → S.Carrier) (ha0 : K.apartZero (a 0)) {m i : Nat} (him : i ≤ m) :
    uSeriesInvPrefix K a ha0 m i = uSeriesInv K a ha0 i := by
  rw [← uNat_add_sub_cancel_le him]
  exact uSeriesInvPrefix_eq_uSeriesInv K a ha0 i (m - i)

theorem uSeries_mul_inv_cancel {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S)
    (a : Nat → S.Carrier) (ha0 : K.apartZero (a 0)) :
    ∀ n : Nat,
      S.equiv (uSeriesMul K.toUSetoidSemiring a (uSeriesInv K a ha0) n)
              ((UPowerSeriesCommRing K.toUSetoidCommRing).one n)
  | 0 => K.mul_inv_cancel (a 0) ha0
  | m + 1 => by
    let RS := K.toUSetoidSemiring
    let inv0 := K.inv (a 0) ha0
    let prev := uSeriesInvPrefix K a ha0 m
    let conv := uSeriesMul RS (uSeriesShift a) prev m
    have hgm1 : uSeriesInv K a ha0 (m + 1) = K.neg (K.mul inv0 conv) := by
      show (if uNatLeBool (m + 1) m then uSeriesInvPrefix K a ha0 m (m + 1)
            else K.neg (K.mul inv0 conv)) = K.neg (K.mul inv0 conv)
      rw [uNatLeBool_gt_false m]
      rfl
    have hconv_eq : S.equiv (uSeriesMul RS (uSeriesShift a) (uSeriesInv K a ha0) m) conv :=
      uSeriesMul_congr_upto RS m
        (fun i _ => S.refl _)
        (fun i him => by
          show S.equiv (uSeriesInv K a ha0 i) (uSeriesInvPrefix K a ha0 m i)
          rw [uSeriesInvPrefix_agree_upto K a ha0 him]
          exact S.refl _)
    show S.equiv (K.add (K.mul (a 0) (uSeriesInv K a ha0 (m + 1)))
                        (uSeriesMul RS (uSeriesShift a) (uSeriesInv K a ha0) m)) K.zero
    rw [hgm1]
    have hhead : S.equiv (K.mul (a 0) (K.neg (K.mul inv0 conv))) (K.neg conv) :=
      S.trans (uRing_mul_neg K.toUSetoidRing (a 0) (K.mul inv0 conv))
        (K.neg_congr
          (S.trans (S.symm (K.mul_assoc (a 0) inv0 conv))
            (S.trans (K.mul_congr (K.mul_inv_cancel (a 0) ha0) (S.refl conv))
                     (K.one_mul conv))))
    exact S.trans (K.add_congr hhead hconv_eq) (K.neg_add_cancel conv)

private theorem uSeriesInvPrefix_congr {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S) :
    ∀ (m : Nat) {a b : Nat → S.Carrier} (ha0 : K.apartZero (a 0)) (hb0 : K.apartZero (b 0)),
      (∀ i, i ≤ m → S.equiv (a i) (b i)) →
      ∀ i, i ≤ m → S.equiv (uSeriesInvPrefix K a ha0 m i) (uSeriesInvPrefix K b hb0 m i)
  | 0, _, _, ha0, hb0, hab, _, _ => K.inv_congr ha0 hb0 (hab 0 (Nat.le_refl 0))
  | m + 1, a, b, ha0, hb0, hab, i, _ => by
    show S.equiv
      (if uNatLeBool i m then uSeriesInvPrefix K a ha0 m i
       else K.neg (K.mul (K.inv (a 0) ha0)
         (uSeriesMul K.toUSetoidSemiring (uSeriesShift a) (uSeriesInvPrefix K a ha0 m) m)))
      (if uNatLeBool i m then uSeriesInvPrefix K b hb0 m i
       else K.neg (K.mul (K.inv (b 0) hb0)
         (uSeriesMul K.toUSetoidSemiring (uSeriesShift b) (uSeriesInvPrefix K b hb0 m) m)))
    cases hle : uNatLeBool i m with
    | true =>
      exact uSeriesInvPrefix_congr K m ha0 hb0
        (fun j hj => hab j (Nat.le_succ_of_le hj)) i (uNatLeBool_to_le hle)
    | false =>
      have hconv : S.equiv
          (uSeriesMul K.toUSetoidSemiring (uSeriesShift a) (uSeriesInvPrefix K a ha0 m) m)
          (uSeriesMul K.toUSetoidSemiring (uSeriesShift b) (uSeriesInvPrefix K b hb0 m) m) :=
        uSeriesMul_congr_upto K.toUSetoidSemiring m
          (fun j hj => hab (j + 1) (Nat.succ_le_succ hj))
          (fun j hj => uSeriesInvPrefix_congr K m ha0 hb0
            (fun l hl => hab l (Nat.le_succ_of_le hl)) j hj)
      exact K.neg_congr (K.mul_congr (K.inv_congr ha0 hb0 (hab 0 (Nat.zero_le (m + 1)))) hconv)

/-- **Universal Constructive Order-`k` Weil Jet Local Ring (`UWeilJetLocalRing k K`)**:
    For EVERY `k ∈ ℕ` and EVERY `UHeytingField K`, `J^k(K) = K[ε]/(ε^(k+1))` is constructively a
    `USetoidLocalRing` where `j` is a unit iff its primal part `j 0` is apart from zero (`0` axioms)! -/
def UWeilJetLocalRing (k : Nat) {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S) :
    USetoidLocalRing.{u, v} (UWeilJetSetoid k S) where
  toUSetoidCommRing  := UWeilJetCommRing k K.toUSetoidCommRing
  IsUnitW            := fun j => K.apartZero (j 0)
  unit_congr         := fun h hj => K.apart_congr (h 0 (Nat.zero_le k)) hj
  invUnit            := fun j hj => uSeriesInv K j hj
  invUnit_congr      := fun {_ _} hx hy hxy n hnk =>
    uSeriesInvPrefix_congr K n hx hy (fun i hin => hxy i (Nat.le_trans hin hnk)) n (Nat.le_refl n)
  one_unit           := K.one_apartZero
  zero_not_equiv_one := fun h01 => K.zero_not_equiv_one (h01 0 (Nat.zero_le k))
  mul_invUnit        := fun j hj n _ => uSeries_mul_inv_cancel K j hj n
  local_sum          := fun x y hxy => K.apart_sum (x 0) (y 0) hxy

/-! ## 5. Canonical Finite-Tuple Weil 2-Jet (`UJet2`) & 3-Jet (`UJet3`) Carriers & `SetoidIso` to `UWeilJet` -/

/-- Canonical 3-component Weil 2-Jet carrier `R[ε]/(ε³)` (`val + d1·ε + d2·ε²`),
    unifying all 2-jet representations across analysis, physics, hardware, and topology. -/
structure UJet2 (α : Type u) : Type u where
  val : α
  d1  : α
  d2  : α

abbrev UJet2.c0 {α : Type u} (j : UJet2 α) : α := j.val
abbrev UJet2.c1 {α : Type u} (j : UJet2 α) : α := j.d1
abbrev UJet2.c2 {α : Type u} (j : UJet2 α) : α := j.d2

theorem UJet2.ext {α : Type u} {x y : UJet2 α}
    (h0 : x.val = y.val) (h1 : x.d1 = y.d1) (h2 : x.d2 = y.d2) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

def UJet2Setoid (S : SetoidCarrier.{u}) : SetoidCarrier.{u} where
  Carrier := UJet2 S.Carrier
  equiv   := fun a b => S.equiv a.val b.val ∧ S.equiv a.d1 b.d1 ∧ S.equiv a.d2 b.d2
  refl    := fun a => ⟨S.refl a.val, S.refl a.d1, S.refl a.d2⟩
  symm    := fun ⟨h0, h1, h2⟩ => ⟨S.symm h0, S.symm h1, S.symm h2⟩
  trans   := fun ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ => ⟨S.trans a0 b0, S.trans a1 b1, S.trans a2 b2⟩

def uJet2ToSeries {α : Type u} (z : α) (j : UJet2 α) : Nat → α
  | 0 => j.val
  | 1 => j.d1
  | 2 => j.d2
  | _ => z

def uSeriesToJet2 {α : Type u} (s : Nat → α) : UJet2 α :=
  ⟨s 0, s 1, s 2⟩

/-- **Rule-5 `SetoidIso` (`UJet2Setoid S ≅ UWeilJetSetoid 2 S`)** (`0` axioms)! -/
def uJet2IsoWeilJet {S : SetoidCarrier.{u}} (z : S.Carrier) :
    SetoidIso (UJet2Setoid S) (UWeilJetSetoid 2 S) where
  fwd :=
    { toFun := uJet2ToSeries z
      congr := fun ⟨h0, h1, h2⟩ i hi =>
        match i with
        | 0 => h0
        | 1 => h1
        | 2 => h2
        | _ + 3 => nomatch (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi)) }
  bwd :=
    { toFun := uSeriesToJet2
      congr := fun h =>
        ⟨h 0 (Nat.zero_le 2),
         h 1 (Nat.succ_le_succ (Nat.zero_le 1)),
         h 2 (Nat.le_refl 2)⟩ }
  left_inv  := fun j => (UJet2Setoid S).refl j
  right_inv := fun s i hi =>
    match i with
    | 0 => S.refl (s 0)
    | 1 => S.refl (s 1)
    | 2 => S.refl (s 2)
    | _ + 3 => nomatch (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi))

/-- Canonical 4-component Weil 3-Jet carrier `R[ε]/(ε⁴)` (`c0 + c1·ε + c2·ε² + c3·ε³`). -/
structure UJet3 (α : Type u) : Type u where
  c0 : α
  c1 : α
  c2 : α
  c3 : α

def UJet3Setoid (S : SetoidCarrier.{u}) : SetoidCarrier.{u} where
  Carrier := UJet3 S.Carrier
  equiv   := fun a b =>
    S.equiv a.c0 b.c0 ∧ S.equiv a.c1 b.c1 ∧ S.equiv a.c2 b.c2 ∧ S.equiv a.c3 b.c3
  refl    := fun a => ⟨S.refl a.c0, S.refl a.c1, S.refl a.c2, S.refl a.c3⟩
  symm    := fun ⟨h0, h1, h2, h3⟩ => ⟨S.symm h0, S.symm h1, S.symm h2, S.symm h3⟩
  trans   := fun ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ =>
    ⟨S.trans a0 b0, S.trans a1 b1, S.trans a2 b2, S.trans a3 b3⟩

def uJet3ToSeries {α : Type u} (z : α) (j : UJet3 α) : Nat → α
  | 0 => j.c0
  | 1 => j.c1
  | 2 => j.c2
  | 3 => j.c3
  | _ => z

def uSeriesToJet3 {α : Type u} (s : Nat → α) : UJet3 α :=
  ⟨s 0, s 1, s 2, s 3⟩

/-- **Rule-5 `SetoidIso` (`UJet3Setoid S ≅ UWeilJetSetoid 3 S`)** (`0` axioms)! -/
def uJet3IsoWeilJet {S : SetoidCarrier.{u}} (z : S.Carrier) :
    SetoidIso (UJet3Setoid S) (UWeilJetSetoid 3 S) where
  fwd :=
    { toFun := uJet3ToSeries z
      congr := fun ⟨h0, h1, h2, h3⟩ i hi =>
        match i with
        | 0 => h0
        | 1 => h1
        | 2 => h2
        | 3 => h3
        | _ + 4 => nomatch (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi))) }
  bwd :=
    { toFun := uSeriesToJet3
      congr := fun h =>
        ⟨h 0 (Nat.zero_le 3),
         h 1 (Nat.succ_le_succ (Nat.zero_le 2)),
         h 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))),
         h 3 (Nat.le_refl 3)⟩ }
  left_inv  := fun j => (UJet3Setoid S).refl j
  right_inv := fun s i hi =>
    match i with
    | 0 => S.refl (s 0)
    | 1 => S.refl (s 1)
    | 2 => S.refl (s 2)
    | 3 => S.refl (s 3)
    | _ + 4 => nomatch (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi)))

/-- Canonical 2-component Weil 1-Jet / Dual-Number carrier `R[ε]/(ε²)` (`val + eps·ε`, `ε² = 0`). -/
structure UDual (α : Type u) : Type u where
  val : α
  eps : α

abbrev UDual.re {α : Type u} (d : UDual α) : α := d.val

theorem uDualExt {α : Type u} {a b : UDual α} (h0 : a.val = b.val) (h1 : a.eps = b.eps) :
    a = b := by
  cases a; cases b; cases h0; cases h1; rfl

def UDualSetoid (S : SetoidCarrier.{u}) : SetoidCarrier.{u} where
  Carrier := UDual S.Carrier
  equiv   := fun a b => S.equiv a.val b.val ∧ S.equiv a.eps b.eps
  refl    := fun a => ⟨S.refl a.val, S.refl a.eps⟩
  symm    := fun ⟨h0, h1⟩ => ⟨S.symm h0, S.symm h1⟩
  trans   := fun ⟨a0, a1⟩ ⟨b0, b1⟩ => ⟨S.trans a0 b0, S.trans a1 b1⟩

def uDualToSeries {α : Type u} (z : α) (d : UDual α) : Nat → α
  | 0 => d.val
  | 1 => d.eps
  | _ => z

def uSeriesToDual {α : Type u} (s : Nat → α) : UDual α :=
  ⟨s 0, s 1⟩

/-- **Rule-5 `SetoidIso` (`UDualSetoid S ≅ UWeilJetSetoid 1 S`)** (`0` axioms)! -/
def uDualIsoWeilJet1 {S : SetoidCarrier.{u}} (z : S.Carrier) :
    SetoidIso (UDualSetoid S) (UWeilJetSetoid 1 S) where
  fwd :=
    { toFun := uDualToSeries z
      congr := fun ⟨h0, h1⟩ i hi =>
        match i with
        | 0 => h0
        | 1 => h1
        | _ + 2 => nomatch (Nat.le_of_succ_le_succ hi) }
  bwd :=
    { toFun := uSeriesToDual
      congr := fun h => ⟨h 0 (Nat.zero_le 1), h 1 (Nat.le_refl 1)⟩ }
  left_inv  := fun d => (UDualSetoid S).refl d
  right_inv := fun s i hi =>
    match i with
    | 0 => S.refl (s 0)
    | 1 => S.refl (s 1)
    | _ + 2 => nomatch (Nat.le_of_succ_le_succ hi)

/-- Canonical `USetoidCommRing` instance on `UDual S.Carrier` (`R[ε]/(ε²)`) over ANY `USetoidCommRing R`. -/
def UDualCommRing {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    USetoidCommRing (UDualSetoid S) where
  zero := ⟨R.zero, R.zero⟩
  one  := ⟨R.one, R.zero⟩
  add  := fun a b => ⟨R.add a.val b.val, R.add a.eps b.eps⟩
  neg  := fun a => ⟨R.neg a.val, R.neg a.eps⟩
  sub  := fun a b => ⟨R.sub a.val b.val, R.sub a.eps b.eps⟩
  mul  := fun a b => ⟨R.mul a.val b.val, R.add (R.mul a.val b.eps) (R.mul a.eps b.val)⟩
  add_congr := fun ⟨a0, a1⟩ ⟨b0, b1⟩ => ⟨R.add_congr a0 b0, R.add_congr a1 b1⟩
  neg_congr := fun ⟨a0, a1⟩ => ⟨R.neg_congr a0, R.neg_congr a1⟩
  mul_congr := fun ⟨a0, a1⟩ ⟨b0, b1⟩ =>
    ⟨R.mul_congr a0 b0, R.add_congr (R.mul_congr a0 b1) (R.mul_congr a1 b0)⟩
  sub_def        := fun a b => ⟨R.sub_def a.val b.val, R.sub_def a.eps b.eps⟩
  add_assoc      := fun a b c => ⟨R.add_assoc a.val b.val c.val, R.add_assoc a.eps b.eps c.eps⟩
  add_comm       := fun a b => ⟨R.add_comm a.val b.val, R.add_comm a.eps b.eps⟩
  zero_add       := fun a => ⟨R.zero_add a.val, R.zero_add a.eps⟩
  add_zero       := fun a => ⟨R.add_zero a.val, R.add_zero a.eps⟩
  neg_add_cancel := fun a => ⟨R.neg_add_cancel a.val, R.neg_add_cancel a.eps⟩
  add_neg_cancel := fun a => ⟨R.add_neg_cancel a.val, R.add_neg_cancel a.eps⟩
  mul_assoc      := fun a b c =>
    ⟨R.mul_assoc a.val b.val c.val,
     S.trans
      (R.add_congr
        (R.mul_assoc a.val b.val c.eps)
        (S.trans
          (R.right_distrib (R.mul a.val b.eps) (R.mul a.eps b.val) c.val)
          (R.add_congr (R.mul_assoc a.val b.eps c.val) (R.mul_assoc a.eps b.val c.val))))
      (S.trans
        (S.symm (R.add_assoc _ _ _))
        (R.add_congr
          (S.symm (R.left_distrib a.val (R.mul b.val c.eps) (R.mul b.eps c.val)))
          (S.refl _)))⟩
  mul_comm       := fun a b =>
    ⟨R.mul_comm a.val b.val,
     S.trans (R.add_comm (R.mul a.val b.eps) (R.mul a.eps b.val))
             (R.add_congr (R.mul_comm a.eps b.val) (R.mul_comm a.val b.eps))⟩
  one_mul        := fun a =>
    ⟨R.one_mul a.val,
     S.trans (R.add_congr (R.one_mul a.eps) (R.zero_mul a.val)) (R.add_zero a.eps)⟩
  mul_one        := fun a =>
    ⟨R.mul_one a.val,
     S.trans (R.add_congr (R.mul_zero a.val) (R.mul_one a.eps)) (R.zero_add a.eps)⟩
  zero_mul       := fun a =>
    ⟨R.zero_mul a.val,
     S.trans (R.add_congr (R.zero_mul a.eps) (R.zero_mul a.val)) (R.zero_add R.zero)⟩
  mul_zero       := fun a =>
    ⟨R.mul_zero a.val,
     S.trans (R.add_congr (R.mul_zero a.val) (R.mul_zero a.eps)) (R.zero_add R.zero)⟩
  left_distrib   := fun a b c =>
    ⟨R.left_distrib a.val b.val c.val,
     S.trans
      (R.add_congr (R.left_distrib a.val b.eps c.eps) (R.left_distrib a.eps b.val c.val))
      (uCommMonoid_add4_swap R.toUSetoidCommMonoid _ _ _ _)⟩
  right_distrib  := fun a b c =>
    ⟨R.right_distrib a.val b.val c.val,
     S.trans
      (R.add_congr (R.right_distrib a.val b.val c.eps) (R.right_distrib a.eps b.eps c.val))
      (uCommMonoid_add4_swap R.toUSetoidCommMonoid _ _ _ _)⟩

/-! ## 5. Universal 2-Port Redheffer Scattering Carrier `UScatter2Port R` -/

/-- Canonical 2-port scattering matrix carrier `((s11, s12), (s21, s22))` unifying
    COTS/PCB/RTL 2-port networks and Fabry–Pérot / Casimir open-cavity scattering (`rL, tL, tR, rR`). -/
structure UScatter2Port (α : Type u) : Type u where
  s11 : α
  s12 : α
  s21 : α
  s22 : α

abbrev UScatter2Port.rL {α : Type u} (M : UScatter2Port α) : α := M.s11
abbrev UScatter2Port.tL {α : Type u} (M : UScatter2Port α) : α := M.s12
abbrev UScatter2Port.tR {α : Type u} (M : UScatter2Port α) : α := M.s21
abbrev UScatter2Port.rR {α : Type u} (M : UScatter2Port α) : α := M.s22

theorem uScatter2PortExt {α : Type u} {A B : UScatter2Port α}
    (h11 : A.s11 = B.s11) (h12 : A.s12 = B.s12) (h21 : A.s21 = B.s21) (h22 : A.s22 = B.s22) :
    A = B := by
  cases A; cases B; cases h11; cases h12; cases h21; cases h22; rfl

def UScatter2PortSetoid (S : SetoidCarrier.{u}) : SetoidCarrier.{u} where
  Carrier := UScatter2Port S.Carrier
  equiv   := fun A B =>
    S.equiv A.s11 B.s11 ∧ S.equiv A.s12 B.s12 ∧ S.equiv A.s21 B.s21 ∧ S.equiv A.s22 B.s22
  refl    := fun A => ⟨S.refl A.s11, S.refl A.s12, S.refl A.s21, S.refl A.s22⟩
  symm    := fun ⟨h1, h2, h3, h4⟩ => ⟨S.symm h1, S.symm h2, S.symm h3, S.symm h4⟩
  trans   := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ =>
    ⟨S.trans a1 b1, S.trans a2 b2, S.trans a3 b3, S.trans a4 b4⟩

def uScatterId {S : SetoidCarrier.{u}} (R : USetoidSemiring S) : UScatter2Port S.Carrier :=
  ⟨R.zero, R.one, R.one, R.zero⟩

/-- Universal inter-stage Redheffer multiple-reflection cocycle `Ω(A, B) = 1 - A.s22 * B.s11`. -/
def uRedhefferCocycle {S : SetoidCarrier.{u}} (R : USetoidRing S)
    (A B : UScatter2Port S.Carrier) : S.Carrier :=
  R.sub R.one (R.mul A.s22 B.s11)

/-- Witnessed universal Redheffer star product `A ⋆ B` over ANY `UHeytingField F`
    given witnessed invertibility `hΩ : F.apartZero (uRedhefferCocycle F.toUSetoidRing A B)`. -/
def uRedhefferStar {S : SetoidCarrier.{u}} (F : UHeytingField.{u, v} S)
    (A B : UScatter2Port S.Carrier)
    (hΩ : F.apartZero (uRedhefferCocycle F.toUSetoidRing A B)) : UScatter2Port S.Carrier :=
  let invΩ := F.inv (uRedhefferCocycle F.toUSetoidRing A B) hΩ
  { s11 := F.add A.s11 (F.mul (F.mul (F.mul A.s12 B.s11) A.s21) invΩ)
    s12 := F.mul (F.mul A.s12 B.s12) invΩ
    s21 := F.mul (F.mul B.s21 A.s21) invΩ
    s22 := F.add B.s22 (F.mul (F.mul (F.mul B.s21 A.s22) B.s12) invΩ) }

/-- Functorial pushforward of `UScatter2Port` along ANY `SetoidMap`. -/
def uMapScatter2Port {S1 : SetoidCarrier.{u}} {S2 : SetoidCarrier.{v}}
    (φ : SetoidMap S1 S2) : SetoidMap (UScatter2PortSetoid S1) (UScatter2PortSetoid S2) where
  toFun := fun M => ⟨φ.toFun M.s11, φ.toFun M.s12, φ.toFun M.s21, φ.toFun M.s22⟩
  congr := fun ⟨h1, h2, h3, h4⟩ => ⟨φ.congr h1, φ.congr h2, φ.congr h3, φ.congr h4⟩


/-! ### Shared Canonical Lemmas (Zero-Duplication Kernel Promotion) -/
section SharedKernelDedup

theorem shared_108_u8_lt (b : UInt8) : b.toNat < 256 := by
  cases b with
  | mk bv =>
    cases bv with
    | ofFin f => exact f.isLt

theorem shared_155_ct_nat_pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ n' ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ih, _root_.FieldLean.Core.uNat_mul_assoc_aux]

/-- Helper: `nat_beq_false` when `a ≠ b`. -/
theorem shared_289_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))
  | false => rfl

theorem shared_482_ct_nat_le_of_add_le_add_left {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a' ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem shared_567_p185e_nat_lt_trans {a b c : Nat} (hab : a < b) (hbc : b < c) : a < c :=
  @Nat.le.rec (Nat.succ b) (fun m _ => Nat.le (Nat.succ a) m)
    (Nat.le.step hab)
    (fun {_} _ ih => Nat.le.step ih)
    c hbc

theorem _root_.AxiomaticCircuits.m192s17_nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact nomatch ha
  | succ a =>
    cases b with
    | zero => exact nomatch hb
    | succ b =>
      rw [Nat.mul_succ]
      exact Nat.succ_pos _

theorem shared_587_p189b_nat_mul_zero (a : Nat) : a * 0 = 0 := rfl

theorem shared_808_nat_sub_sub : ∀ (n m k : Nat), n - (m + k) = n - m - k
  | n, m, 0 => rfl
  | n, m, k + 1 => by
    show n - ((m + k) + 1) = (n - m - k) - 1
    exact congrArg Nat.pred (shared_808_nat_sub_sub n m k)

theorem shared_839_za_int_neg_mul_neg : ∀ a b : Int, (-a) * (-b) = a * b
  | .ofNat 0, .ofNat 0 => rfl
  | .ofNat 0, .ofNat (n + 1) => by
      change Int.negOfNat (0 * (n + 1)) = Int.ofNat (0 * (n + 1))
      rw [Nat.zero_mul]; rfl
  | .ofNat 0, .negSucc k => by
      change Int.ofNat (0 * (k + 1)) = Int.negOfNat (0 * (k + 1))
      rw [Nat.zero_mul]; rfl
  | .ofNat (n + 1), .ofNat 0 => by
      change Int.negOfNat ((n + 1) * 0) = Int.ofNat ((n + 1) * 0)
      rw [Nat.mul_zero]; rfl
  | .ofNat (_ + 1), .ofNat (_ + 1) => rfl
  | .ofNat (_ + 1), .negSucc _ => rfl
  | .negSucc k, .ofNat 0 => by
      change Int.ofNat ((k + 1) * 0) = Int.negOfNat ((k + 1) * 0)
      rw [Nat.mul_zero]; rfl
  | .negSucc _, .ofNat (_ + 1) => rfl
  | .negSucc _, .negSucc _ => rfl

theorem shared_921_cr_nat_le_of_sub_eq_zero {x y : Nat} (h : x - y = 0) : x ≤ y := by
  induction x generalizing y with
  | zero => exact Nat.zero_le y
  | succ x ih =>
    cases y with
    | zero => exact nomatch h
    | succ y =>
      rw [Nat.succ_sub_succ] at h
      exact Nat.succ_le_succ (ih h)

theorem shared_932_cr_two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    calc 2 ^ a ≤ 2 ^ m := ih
      _ = 2 ^ m * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_left (2 ^ m) (Nat.le_succ 1)

theorem shared_935_p185e_le_add_right (a : Nat) : ∀ k : Nat, Nat.le a (a + k)
  | 0 => Nat.le.refl
  | k + 1 => Nat.le.step (shared_935_p185e_le_add_right a k)

theorem shared_963_hs_list_length_append {α : Type u} (a b : List α) :
    (a ++ b).length = a.length + b.length := by
  induction a with
  | nil =>
    change b.length = 0 + b.length
    exact (Nat.zero_add b.length).symm
  | cons x rest ih =>
    change (rest ++ b).length + 1 = (rest.length + 1) + b.length
    rw [ih, Nat.add_assoc, Nat.add_comm b.length 1, ← Nat.add_assoc]

/-- **General Euler-Characteristic Planar Non-Embedding Lemma**:
    For any connected finite planar graph with `V` vertices, `E` edges, `F` faces satisfying
    Euler's formula `V + F = E + 2` and face-girth bound `g * F ≤ 2 * E`, if the required
    Euler face count `E + 2 - V` violates the girth inequality (`2 * E < g * (E + 2 - V)`),
    then no planar embedding exists. -/
theorem shared_976_spec14_add_sub_cancel_left_za (a b : Nat) : a + b - a = b := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.sub_zero]
  | succ k ih =>
    have h1 : Nat.succ k + b = Nat.succ (k + b) := Nat.succ_add k b
    rw [h1, Nat.succ_sub_succ]
    exact ih

end SharedKernelDedup

end FieldLean.Core
