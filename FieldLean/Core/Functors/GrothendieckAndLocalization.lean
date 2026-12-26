import FieldLean.Core.Theories.Lattice

set_option autoImplicit false

/-!
# FieldLean.Core.Functors.GrothendieckAndLocalization — Grothendieck Ring Completion & Ore Localization

Universal adjoint system-generating functors (`0` axioms, `0` `simp`, `0` `funext`):
1. **Grothendieck Ring Completion (`UGrothRing`)**: Converts any cancellative commutative
   `USetoidSemiring` into a `USetoidCommRing` via pairs `(pos, neg)` modulo `p₁ + n₂ ≈ p₂ + n₁`
   (`0 Quot.sound`), proving the **Left-Adjoint Universal Property** (`grothendieck_universal_lift`).
2. **Initiality of Constructive Integers (`UGrothInt`)**: Instantiates `UGrothInt := UGrothRing uNatSemiring`,
   proves `SetoidIso` with Lean's `Int` (`uGrothInt_iso_discreteInt`), and proves that `UGrothInt`
   is the **Initial Object** across all `USetoidCommRing`s (`uGrothInt_initial_unique`).
3. **Multiplicative Localization (`ULocalizedRing R M`, $S^{-1}R$)**: Inverts any regular
   multiplicative submonoid `M ⊆ R` via Setoid fractions `(num, den ∈ M)` (`0 Quot.sound`),
   proves its universal property, and instantiates **Dyadic Rationals `UDyadicRat` ($\mathbb{Z}[1/2]$)**.
-/

universe u v u1 u2

namespace FieldLean.Core

/-! ## 1. Universal Grothendieck Ring Completion (`Semiring ⥤ CommRing`) -/

/-- Commutative cancellative Setoid Semiring (exact input to Grothendieck ring completion). -/
structure UCancellativeCommSemiring (S : SetoidCarrier.{u}) extends USetoidSemiring S : Type u where
  mul_comm        : ∀ x y, S.equiv (mul x y) (mul y x)
  add_left_cancel : ∀ {c a b}, S.equiv (add c a) (add c b) → S.equiv a b

/-- Grothendieck signed pair `(pos, neg)` representing `pos - neg`. -/
structure UGrothPair (α : Type u) : Type u where
  pos : α
  neg : α

/-- Setoid carrier on `UGrothPair S.Carrier` identifying `(p₁, n₁) ≈ (p₂, n₂)` iff `p₁ + n₂ ≈ p₂ + n₁`. -/
def UGrothSetoid {S : SetoidCarrier.{u}} (R : UCancellativeCommSemiring S) : SetoidCarrier.{u} where
  Carrier := UGrothPair S.Carrier
  equiv   := fun x y => S.equiv (R.add x.pos y.neg) (R.add y.pos x.neg)
  refl    := fun x => S.refl (R.add x.pos x.neg)
  symm    := fun h => S.symm h
  trans   := fun {x y z} hxy hyz => by
    apply R.add_left_cancel (c := R.add y.pos y.neg)
    have hL : S.equiv (R.add (R.add y.pos y.neg) (R.add x.pos z.neg))
                      (R.add (R.add x.pos y.neg) (R.add y.pos z.neg)) :=
      S.trans
        (uCommMonoid_add4_swap R.toUSetoidCommMonoid y.pos y.neg x.pos z.neg)
        (S.trans
          (R.add_congr (R.add_comm y.pos x.pos) (S.refl _))
          (uCommMonoid_add4_swap R.toUSetoidCommMonoid x.pos y.pos y.neg z.neg))
    have hMid : S.equiv (R.add (R.add x.pos y.neg) (R.add y.pos z.neg))
                        (R.add (R.add y.pos x.neg) (R.add z.pos y.neg)) :=
      R.add_congr hxy hyz
    have hR : S.equiv (R.add (R.add y.pos x.neg) (R.add z.pos y.neg))
                      (R.add (R.add y.pos y.neg) (R.add z.pos x.neg)) :=
      S.trans
        (uCommMonoid_add4_swap R.toUSetoidCommMonoid y.pos x.neg z.pos y.neg)
        (S.trans
          (R.add_congr (S.refl _) (R.add_comm x.neg y.neg))
          (uCommMonoid_add4_swap R.toUSetoidCommMonoid y.pos z.pos y.neg x.neg))
    exact S.trans hL (S.trans hMid hR)

def uGrothAdd {S : SetoidCarrier.{u}} (R : UCancellativeCommSemiring S)
    (x y : UGrothPair S.Carrier) : UGrothPair S.Carrier :=
  ⟨R.add x.pos y.pos, R.add x.neg y.neg⟩

def uGrothNeg {α : Type u} (x : UGrothPair α) : UGrothPair α :=
  ⟨x.neg, x.pos⟩

def uGrothMul {S : SetoidCarrier.{u}} (R : UCancellativeCommSemiring S)
    (x y : UGrothPair S.Carrier) : UGrothPair S.Carrier :=
  ⟨R.add (R.mul x.pos y.pos) (R.mul x.neg y.neg),
   R.add (R.mul x.pos y.neg) (R.mul x.neg y.pos)⟩

private theorem uGrothMul_congr_left {S : SetoidCarrier.{u}} (R : UCancellativeCommSemiring S)
    {x1 x2 : UGrothPair S.Carrier} (y : UGrothPair S.Carrier)
    (hx : (UGrothSetoid R).equiv x1 x2) :
    (UGrothSetoid R).equiv (uGrothMul R x1 y) (uGrothMul R x2 y) := by
  let M := R.toUSetoidCommMonoid
  -- Multiply `x1.pos + x2.neg ≈ x2.pos + x1.neg` on right by `y.pos` and `y.neg`
  have hp : S.equiv (R.add (R.mul x1.pos y.pos) (R.mul x2.neg y.pos))
                    (R.add (R.mul x2.pos y.pos) (R.mul x1.neg y.pos)) :=
    S.trans (S.symm (R.right_distrib x1.pos x2.neg y.pos))
      (S.trans (R.mul_congr hx (S.refl y.pos)) (R.right_distrib x2.pos x1.neg y.pos))
  have hn : S.equiv (R.add (R.mul x2.pos y.neg) (R.mul x1.neg y.neg))
                    (R.add (R.mul x1.pos y.neg) (R.mul x2.neg y.neg)) :=
    S.trans (S.symm (R.right_distrib x2.pos x1.neg y.neg))
      (S.trans (R.mul_congr (S.symm hx) (S.refl y.neg)) (R.right_distrib x1.pos x2.neg y.neg))
  have hsum : S.equiv
      (R.add (R.add (R.mul x1.pos y.pos) (R.mul x2.neg y.pos))
             (R.add (R.mul x2.pos y.neg) (R.mul x1.neg y.neg)))
      (R.add (R.add (R.mul x2.pos y.pos) (R.mul x1.neg y.pos))
             (R.add (R.mul x1.pos y.neg) (R.mul x2.neg y.neg))) :=
    R.add_congr hp hn
  -- Rearrange LHS to `((x1.p*y.p + x1.n*y.n) + (x2.p*y.n + x2.n*y.p))`
  have hL : S.equiv
      (R.add (R.add (R.mul x1.pos y.pos) (R.mul x1.neg y.neg))
             (R.add (R.mul x2.pos y.neg) (R.mul x2.neg y.pos)))
      (R.add (R.add (R.mul x1.pos y.pos) (R.mul x2.neg y.pos))
             (R.add (R.mul x2.pos y.neg) (R.mul x1.neg y.neg))) :=
    S.trans
      (R.add_congr (S.refl _) (R.add_comm (R.mul x2.pos y.neg) (R.mul x2.neg y.pos)))
      (S.trans
        (uCommMonoid_add4_swap M _ _ _ _)
        (R.add_congr (S.refl _) (R.add_comm (R.mul x1.neg y.neg) (R.mul x2.pos y.neg))))
  -- Rearrange RHS to `((x2.p*y.p + x2.n*y.n) + (x1.p*y.n + x1.n*y.p))`
  have hR : S.equiv
      (R.add (R.add (R.mul x2.pos y.pos) (R.mul x1.neg y.pos))
             (R.add (R.mul x1.pos y.neg) (R.mul x2.neg y.neg)))
      (R.add (R.add (R.mul x2.pos y.pos) (R.mul x2.neg y.neg))
             (R.add (R.mul x1.pos y.neg) (R.mul x1.neg y.pos))) :=
    S.trans
      (R.add_congr (S.refl _) (R.add_comm (R.mul x1.pos y.neg) (R.mul x2.neg y.neg)))
      (S.trans
        (uCommMonoid_add4_swap M _ _ _ _)
        (R.add_congr (S.refl _) (R.add_comm (R.mul x1.neg y.pos) (R.mul x1.pos y.neg))))
  exact S.trans hL (S.trans hsum hR)

private theorem uGrothMul_comm_exact {S : SetoidCarrier.{u}} (R : UCancellativeCommSemiring S)
    (x y : UGrothPair S.Carrier) :
    (UGrothSetoid R).equiv (uGrothMul R x y) (uGrothMul R y x) :=
  let M := R.toUSetoidCommMonoid
  have h1 : S.equiv (R.add (R.mul x.pos y.pos) (R.mul x.neg y.neg))
                    (R.add (R.mul y.pos x.pos) (R.mul y.neg x.neg)) :=
    R.add_congr (R.mul_comm x.pos y.pos) (R.mul_comm x.neg y.neg)
  have h2 : S.equiv (R.add (R.mul y.pos x.neg) (R.mul y.neg x.pos))
                    (R.add (R.mul x.pos y.neg) (R.mul x.neg y.pos)) :=
    S.trans (R.add_comm _ _)
      (R.add_congr (R.mul_comm y.neg x.pos) (R.mul_comm y.pos x.neg))
  show S.equiv (M.add (R.add (R.mul x.pos y.pos) (R.mul x.neg y.neg))
                      (R.add (R.mul y.pos x.neg) (R.mul y.neg x.pos)))
               (M.add (R.add (R.mul y.pos x.pos) (R.mul y.neg x.neg))
                      (R.add (R.mul x.pos y.neg) (R.mul x.neg y.pos)))
  from R.add_congr h1 h2

/-- Universal Grothendieck `USetoidCommRing` completion of any `UCancellativeCommSemiring`. -/
def UGrothRing {S : SetoidCarrier.{u}} (R : UCancellativeCommSemiring S) :
    USetoidCommRing (UGrothSetoid R) where
  zero := ⟨R.zero, R.zero⟩
  one  := ⟨R.one, R.zero⟩
  add  := uGrothAdd R
  neg  := uGrothNeg
  sub  := fun x y => uGrothAdd R x (uGrothNeg y)
  mul  := uGrothMul R
  add_congr := fun {x1 x2 y1 y2} hx hy =>
    S.trans (uCommMonoid_add4_swap R.toUSetoidCommMonoid x1.pos y1.pos x2.neg y2.neg)
      (S.trans (R.add_congr hx hy)
        (uCommMonoid_add4_swap R.toUSetoidCommMonoid x2.pos x1.neg y2.pos y1.neg))
  mul_congr := fun {_ x2 y1 y2} hx hy =>
    have s1 := uGrothMul_congr_left R y1 hx
    have s2 := uGrothMul_comm_exact R x2 y1
    have s3 := uGrothMul_congr_left R x2 hy
    have s4 := uGrothMul_comm_exact R y2 x2
    (UGrothSetoid R).trans s1 ((UGrothSetoid R).trans s2 ((UGrothSetoid R).trans s3 s4))
  neg_congr := fun {x y} hxy =>
    S.trans (R.add_comm x.neg y.pos) (S.trans (S.symm hxy) (R.add_comm x.pos y.neg))
  sub_def := fun _ _ => (UGrothSetoid R).refl _
  add_assoc := fun x y z =>
    R.add_congr (R.add_assoc x.pos y.pos z.pos) (S.symm (R.add_assoc x.neg y.neg z.neg))
  add_comm := fun x y =>
    R.add_congr (R.add_comm x.pos y.pos) (R.add_comm y.neg x.neg)
  zero_add := fun x =>
    R.add_congr (R.zero_add x.pos) (S.symm (R.zero_add x.neg))
  add_zero := fun x =>
    R.add_congr (R.add_zero x.pos) (S.symm (R.add_zero x.neg))
  neg_add_cancel := fun x =>
    S.trans (R.add_zero (R.add x.neg x.pos))
      (S.trans (R.add_comm x.neg x.pos) (S.symm (R.zero_add (R.add x.pos x.neg))))
  add_neg_cancel := fun x =>
    S.trans (R.add_zero (R.add x.pos x.neg))
      (S.symm (S.trans (R.zero_add (R.add x.neg x.pos)) (R.add_comm x.neg x.pos)))
  mul_comm := uGrothMul_comm_exact R
  one_mul := fun x =>
    have hL : S.equiv (R.add (R.mul R.one x.pos) (R.mul R.zero x.neg)) x.pos :=
      S.trans (R.add_congr (R.one_mul x.pos) (R.zero_mul x.neg)) (R.add_zero x.pos)
    have hR : S.equiv (R.add (R.mul R.one x.neg) (R.mul R.zero x.pos)) x.neg :=
      S.trans (R.add_congr (R.one_mul x.neg) (R.zero_mul x.pos)) (R.add_zero x.neg)
    R.add_congr hL (S.symm hR)
  mul_one := fun x =>
    have hL : S.equiv (R.add (R.mul x.pos R.one) (R.mul x.neg R.zero)) x.pos :=
      S.trans (R.add_congr (R.mul_one x.pos) (R.mul_zero x.neg)) (R.add_zero x.pos)
    have hR : S.equiv (R.add (R.mul x.pos R.zero) (R.mul x.neg R.one)) x.neg :=
      S.trans (R.add_congr (R.mul_zero x.pos) (R.mul_one x.neg)) (R.zero_add x.neg)
    R.add_congr hL (S.symm hR)
  zero_mul := fun x =>
    have h0 : S.equiv (R.add (R.mul R.zero x.pos) (R.mul R.zero x.neg)) R.zero :=
      S.trans (R.add_congr (R.zero_mul x.pos) (R.zero_mul x.neg)) (R.add_zero R.zero)
    have h1 : S.equiv (R.add (R.mul R.zero x.neg) (R.mul R.zero x.pos)) R.zero :=
      S.trans (R.add_congr (R.zero_mul x.neg) (R.zero_mul x.pos)) (R.add_zero R.zero)
    R.add_congr h0 (S.symm h1)
  mul_zero := fun x =>
    have h0 : S.equiv (R.add (R.mul x.pos R.zero) (R.mul x.neg R.zero)) R.zero :=
      S.trans (R.add_congr (R.mul_zero x.pos) (R.mul_zero x.neg)) (R.add_zero R.zero)
    R.add_congr h0 (S.symm h0)
  left_distrib := fun x y z =>
    let M := R.toUSetoidCommMonoid
    have e1 : S.equiv
        (R.add (R.mul x.pos (R.add y.pos z.pos)) (R.mul x.neg (R.add y.neg z.neg)))
        (R.add (R.add (R.mul x.pos y.pos) (R.mul x.neg y.neg))
               (R.add (R.mul x.pos z.pos) (R.mul x.neg z.neg))) :=
      S.trans (R.add_congr (R.left_distrib x.pos y.pos z.pos) (R.left_distrib x.neg y.neg z.neg))
              (uCommMonoid_add4_swap M _ _ _ _)
    have e2 : S.equiv
        (R.add (R.mul x.pos (R.add y.neg z.neg)) (R.mul x.neg (R.add y.pos z.pos)))
        (R.add (R.add (R.mul x.pos y.neg) (R.mul x.neg y.pos))
               (R.add (R.mul x.pos z.neg) (R.mul x.neg z.pos))) :=
      S.trans (R.add_congr (R.left_distrib x.pos y.neg z.neg) (R.left_distrib x.neg y.pos z.pos))
              (uCommMonoid_add4_swap M _ _ _ _)
    R.add_congr e1 (S.symm e2)
  right_distrib := fun x y z =>
    let M := R.toUSetoidCommMonoid
    have e1 : S.equiv
        (R.add (R.mul (R.add x.pos y.pos) z.pos) (R.mul (R.add x.neg y.neg) z.neg))
        (R.add (R.add (R.mul x.pos z.pos) (R.mul x.neg z.neg))
               (R.add (R.mul y.pos z.pos) (R.mul y.neg z.neg))) :=
      S.trans (R.add_congr (R.right_distrib x.pos y.pos z.pos) (R.right_distrib x.neg y.neg z.neg))
              (uCommMonoid_add4_swap M _ _ _ _)
    have e2 : S.equiv
        (R.add (R.mul (R.add x.pos y.pos) z.neg) (R.mul (R.add x.neg y.neg) z.pos))
        (R.add (R.add (R.mul x.pos z.neg) (R.mul x.neg z.pos))
               (R.add (R.mul y.pos z.neg) (R.mul y.neg z.pos))) :=
      S.trans (R.add_congr (R.right_distrib x.pos y.pos z.neg) (R.right_distrib x.neg y.neg z.pos))
              (uCommMonoid_add4_swap M _ _ _ _)
    R.add_congr e1 (S.symm e2)
  mul_assoc := fun x y z =>
    let M := R.toUSetoidCommMonoid
    -- Expand `((x*y).pos * z.pos + (x*y).neg * z.neg)` vs `(x.pos * (y*z).pos + x.neg * (y*z).neg)`
    have hPosL : S.equiv
        (R.add (R.mul (R.add (R.mul x.pos y.pos) (R.mul x.neg y.neg)) z.pos)
               (R.mul (R.add (R.mul x.pos y.neg) (R.mul x.neg y.pos)) z.neg))
        (R.add (R.add (R.mul x.pos (R.mul y.pos z.pos)) (R.mul x.neg (R.mul y.neg z.pos)))
               (R.add (R.mul x.pos (R.mul y.neg z.neg)) (R.mul x.neg (R.mul y.pos z.neg)))) :=
      S.trans (R.add_congr (R.right_distrib _ _ z.pos) (R.right_distrib _ _ z.neg))
        (R.add_congr
          (R.add_congr (R.mul_assoc x.pos y.pos z.pos) (R.mul_assoc x.neg y.neg z.pos))
          (R.add_congr (R.mul_assoc x.pos y.neg z.neg) (R.mul_assoc x.neg y.pos z.neg)))
    have hPosR : S.equiv
        (R.add (R.add (R.mul x.pos (R.mul y.pos z.pos)) (R.mul x.neg (R.mul y.neg z.pos)))
               (R.add (R.mul x.pos (R.mul y.neg z.neg)) (R.mul x.neg (R.mul y.pos z.neg))))
        (R.add (R.mul x.pos (R.add (R.mul y.pos z.pos) (R.mul y.neg z.neg)))
               (R.mul x.neg (R.add (R.mul y.pos z.neg) (R.mul y.neg z.pos)))) :=
      S.trans (uCommMonoid_add4_swap M _ _ _ _)
        (R.add_congr
          (S.symm (R.left_distrib x.pos _ _))
          (S.trans (R.add_comm _ _) (S.symm (R.left_distrib x.neg _ _))))
    have hNegL : S.equiv
        (R.add (R.mul (R.add (R.mul x.pos y.pos) (R.mul x.neg y.neg)) z.neg)
               (R.mul (R.add (R.mul x.pos y.neg) (R.mul x.neg y.pos)) z.pos))
        (R.add (R.add (R.mul x.pos (R.mul y.pos z.neg)) (R.mul x.neg (R.mul y.neg z.neg)))
               (R.add (R.mul x.pos (R.mul y.neg z.pos)) (R.mul x.neg (R.mul y.pos z.pos)))) :=
      S.trans (R.add_congr (R.right_distrib _ _ z.neg) (R.right_distrib _ _ z.pos))
        (R.add_congr
          (R.add_congr (R.mul_assoc x.pos y.pos z.neg) (R.mul_assoc x.neg y.neg z.neg))
          (R.add_congr (R.mul_assoc x.pos y.neg z.pos) (R.mul_assoc x.neg y.pos z.pos)))
    have hNegR : S.equiv
        (R.add (R.add (R.mul x.pos (R.mul y.pos z.neg)) (R.mul x.neg (R.mul y.neg z.neg)))
               (R.add (R.mul x.pos (R.mul y.neg z.pos)) (R.mul x.neg (R.mul y.pos z.pos))))
        (R.add (R.mul x.pos (R.add (R.mul y.pos z.neg) (R.mul y.neg z.pos)))
               (R.mul x.neg (R.add (R.mul y.pos z.pos) (R.mul y.neg z.neg)))) :=
      S.trans (uCommMonoid_add4_swap M _ _ _ _)
        (R.add_congr
          (S.symm (R.left_distrib x.pos _ _))
          (S.trans (R.add_comm _ _) (S.symm (R.left_distrib x.neg _ _))))
    R.add_congr (S.trans hPosL hPosR) (S.symm (S.trans hNegL hNegR))

/-- Canonical unit `USemiringHom` embedding `S ↪ UGrothRing R` (`a ↦ (a, 0)`). -/
def uGrothUnitHom {S : SetoidCarrier.{u}} (R : UCancellativeCommSemiring S) :
    USemiringHom R.toUSetoidSemiring (UGrothRing R).toUSetoidSemiring where
  map :=
    { toFun := fun a => ⟨a, R.zero⟩
      congr := fun h => R.add_congr h (S.refl R.zero) }
  map_zero := S.refl _
  map_one  := S.refl _
  map_add  := fun a b => R.add_congr (S.refl (R.add a b)) (R.add_zero R.zero)
  map_mul  := fun a b =>
    have hL : S.equiv (R.mul a b) (R.add (R.mul a b) (R.mul R.zero R.zero)) :=
      S.symm (S.trans (R.add_congr (S.refl _) (R.zero_mul R.zero)) (R.add_zero _))
    have hR : S.equiv R.zero (R.add (R.mul a R.zero) (R.mul R.zero b)) :=
      S.symm (S.trans (R.add_congr (R.mul_zero a) (R.zero_mul b)) (R.add_zero R.zero))
    R.add_congr hL (S.symm hR)

/-- **Grothendieck Left-Adjoint Universal Property (`grothendieck_universal_lift`)**:
    Every `USemiringHom φ : R → R'` into ANY `USetoidCommRing R'` lifts canonically to a
    `URingHom` `UGrothRing R → R'` via `(p, n) ↦ φ(p) - φ(n)`. -/
def grothendieck_universal_lift {S : SetoidCarrier.{u1}} {S' : SetoidCarrier.{u2}}
    (R : UCancellativeCommSemiring S) (R' : USetoidCommRing S')
    (φ : USemiringHom R.toUSetoidSemiring R'.toUSetoidSemiring) :
    URingHom (UGrothRing R) R' where
  map :=
    { toFun := fun x => R'.sub (φ.map.toFun x.pos) (φ.map.toFun x.neg)
      congr := fun {x y} hxy => by
        -- `φ(x.p) + φ(y.n) ≈ φ(y.p) + φ(x.n)` implies `φ(x.p) - φ(x.n) ≈ φ(y.p) - φ(y.n)`
        have hcast : S'.equiv (R'.add (φ.map.toFun x.pos) (φ.map.toFun y.neg))
                              (R'.add (φ.map.toFun y.pos) (φ.map.toFun x.neg)) :=
          S'.trans (S'.symm (φ.map_add x.pos y.neg))
            (S'.trans (φ.map.congr hxy) (φ.map_add y.pos x.neg))
        let xp := φ.map.toFun x.pos
        let xn := φ.map.toFun x.neg
        let yp := φ.map.toFun y.pos
        let yn := φ.map.toFun y.neg
        have hadd : S'.equiv
            (R'.add (R'.add xp yn) (R'.add (R'.neg yn) (R'.neg xn)))
            (R'.add (R'.add yp xn) (R'.add (R'.neg yn) (R'.neg xn))) :=
          R'.add_congr hcast (S'.refl _)
        have hL : S'.equiv (R'.sub xp xn)
                           (R'.add (R'.add xp yn) (R'.add (R'.neg yn) (R'.neg xn))) :=
          S'.trans (R'.sub_def xp xn)
            (S'.trans (S'.symm (R'.add_zero (R'.add xp (R'.neg xn))))
              (S'.trans
                (R'.add_congr (S'.refl (R'.add xp (R'.neg xn))) (S'.symm (R'.add_neg_cancel yn)))
                (S'.trans
                  (uCommMonoid_add4_swap R'.toUSetoidCommMonoid xp (R'.neg xn) yn (R'.neg yn))
                  (R'.add_congr (S'.refl (R'.add xp yn)) (R'.add_comm (R'.neg xn) (R'.neg yn))))))
        have hR : S'.equiv (R'.add (R'.add yp xn) (R'.add (R'.neg yn) (R'.neg xn)))
                           (R'.sub yp yn) :=
          S'.trans
            (uCommMonoid_add4_swap R'.toUSetoidCommMonoid yp xn (R'.neg yn) (R'.neg xn))
            (S'.trans (R'.add_congr (S'.refl _) (R'.add_neg_cancel xn))
              (S'.trans (R'.add_zero _) (S'.symm (R'.sub_def yp yn))))
        exact S'.trans hL (S'.trans hadd hR) }
  map_zero :=
    S'.trans (R'.sub_def _ _)
      (S'.trans (R'.add_congr φ.map_zero (R'.neg_congr φ.map_zero))
        (R'.add_neg_cancel R'.zero))
  map_one :=
    S'.trans (R'.sub_def _ _)
      (S'.trans (R'.add_congr φ.map_one (S'.trans (R'.neg_congr φ.map_zero) (uRing_neg_zero R'.toUSetoidRing)))
        (R'.add_zero R'.one))
  map_add := fun x y =>
    let xp := φ.map.toFun x.pos; let xn := φ.map.toFun x.neg
    let yp := φ.map.toFun y.pos; let yn := φ.map.toFun y.neg
    S'.trans (R'.sub_def _ _)
      (S'.trans (R'.add_congr (φ.map_add x.pos y.pos)
        (S'.trans (R'.neg_congr (φ.map_add x.neg y.neg)) (uRing_neg_add R'.toUSetoidRing xn yn)))
        (S'.trans (uCommMonoid_add4_swap R'.toUSetoidCommMonoid xp yp (R'.neg xn) (R'.neg yn))
          (S'.symm (R'.add_congr (R'.sub_def xp xn) (R'.sub_def yp yn)))))
  map_mul := fun x y =>
    let xp := φ.map.toFun x.pos; let xn := φ.map.toFun x.neg
    let yp := φ.map.toFun y.pos; let yn := φ.map.toFun y.neg
    have hPos : S'.equiv (φ.map.toFun (R.add (R.mul x.pos y.pos) (R.mul x.neg y.neg)))
                         (R'.add (R'.mul xp yp) (R'.mul xn yn)) :=
      S'.trans (φ.map_add _ _) (R'.add_congr (φ.map_mul _ _) (φ.map_mul _ _))
    have hNeg : S'.equiv (φ.map.toFun (R.add (R.mul x.pos y.neg) (R.mul x.neg y.pos)))
                         (R'.add (R'.mul xp yn) (R'.mul xn yp)) :=
      S'.trans (φ.map_add _ _) (R'.add_congr (φ.map_mul _ _) (φ.map_mul _ _))
    have hLHS : S'.equiv
        (R'.sub (φ.map.toFun (R.add (R.mul x.pos y.pos) (R.mul x.neg y.neg)))
                (φ.map.toFun (R.add (R.mul x.pos y.neg) (R.mul x.neg y.pos))))
        (R'.add (R'.add (R'.mul xp yp) (R'.mul xn yn))
                (R'.add (R'.neg (R'.mul xp yn)) (R'.neg (R'.mul xn yp)))) :=
      S'.trans (R'.sub_def _ _)
        (R'.add_congr hPos (S'.trans (R'.neg_congr hNeg) (uRing_neg_add R'.toUSetoidRing _ _)))
    have hRHS : S'.equiv
        (R'.mul (R'.sub xp xn) (R'.sub yp yn))
        (R'.add (R'.add (R'.mul xp yp) (R'.mul xn yn))
                (R'.add (R'.neg (R'.mul xp yn)) (R'.neg (R'.mul xn yp)))) :=
      have s1 : S'.equiv (R'.mul (R'.sub xp xn) (R'.sub yp yn))
                         (R'.add (R'.mul xp (R'.add yp (R'.neg yn)))
                                 (R'.mul (R'.neg xn) (R'.add yp (R'.neg yn)))) :=
        S'.trans (R'.mul_congr (R'.sub_def xp xn) (R'.sub_def yp yn))
                 (R'.right_distrib xp (R'.neg xn) (R'.add yp (R'.neg yn)))
      have s2 : S'.equiv (R'.mul xp (R'.add yp (R'.neg yn)))
                         (R'.add (R'.mul xp yp) (R'.neg (R'.mul xp yn))) :=
        S'.trans (R'.left_distrib xp yp (R'.neg yn))
                 (R'.add_congr (S'.refl _) (uRing_mul_neg R'.toUSetoidRing xp yn))
      have s3 : S'.equiv (R'.mul (R'.neg xn) (R'.add yp (R'.neg yn)))
                         (R'.add (R'.neg (R'.mul xn yp)) (R'.mul xn yn)) :=
        S'.trans (R'.left_distrib (R'.neg xn) yp (R'.neg yn))
          (R'.add_congr (uRing_neg_mul R'.toUSetoidRing xn yp)
                        (uRing_neg_mul_neg R'.toUSetoidRing xn yn))
      S'.trans s1
        (S'.trans (R'.add_congr s2 s3)
          (S'.trans
            (R'.add_congr (S'.refl _) (R'.add_comm (R'.neg (R'.mul xn yp)) (R'.mul xn yn)))
            (uCommMonoid_add4_swap R'.toUSetoidCommMonoid _ _ _ _)))
    S'.trans hLHS (S'.symm hRHS)

/-! ## 2. Initiality of Constructive Integers `UGrothInt` & `SetoidIso` to Lean `Int` -/

theorem shared_510_uNat_mul_comm_aux : ∀ (a b : Nat), a * b = b * a
  | a, 0     => (uNatSemiring.zero_mul a).symm
  | a, b + 1 => by
    show a * b + a = (b + 1) * a
    rw [uNat_succ_mul b a, shared_510_uNat_mul_comm_aux a b]

end FieldLean.Core

namespace AxiomaticCircuits

theorem z_nat_add_left_cancel : ∀ {c a b : Nat}, c + a = c + b → a = b
  | 0, a, b, h     => by
    have ha : 0 + a = a := FieldLean.Core.uNatSemiring.zero_add a
    have hb : 0 + b = b := FieldLean.Core.uNatSemiring.zero_add b
    exact ha.symm.trans (h.trans hb)
  | c + 1, a, b, h => by
    have h' : (c + a) + 1 = (c + b) + 1 :=
      (FieldLean.Core.uNat_succ_add c a).symm.trans (h.trans (FieldLean.Core.uNat_succ_add c b))
    exact z_nat_add_left_cancel (Nat.succ.inj h')

end AxiomaticCircuits

namespace FieldLean.Core

/-- `Nat` as a `UCancellativeCommSemiring`. -/
def uNatCancellativeSemiring : UCancellativeCommSemiring (DiscreteSetoid Nat) where
  toUSetoidSemiring := uNatSemiring
  mul_comm          := _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux
  add_left_cancel   := _root_.AxiomaticCircuits.z_nat_add_left_cancel

/-- Universal Grothendieck Integer Setoid and Commutative Ring `UGrothInt = 𝒢(ℕ)`. -/
def UGrothIntSetoid : SetoidCarrier.{0} := UGrothSetoid uNatCancellativeSemiring
def UGrothIntRing : USetoidCommRing UGrothIntSetoid := UGrothRing uNatCancellativeSemiring

/-- Canonical initial `USemiringHom` `Nat → R` into any `USetoidSemiring R`. -/
def uNatInitialSemiringHom {S : SetoidCarrier.{u}} (R : USetoidSemiring S) :
    USemiringHom uNatSemiring R where
  map      := { toFun := unatCast R, congr := fun h => h ▸ S.refl _ }
  map_zero := S.refl R.zero
  map_one  := R.zero_add R.one
  map_add  := unatCast_add R
  map_mul  := unatCast_mul R

/-- **Initiality of `UGrothInt` (`uGrothIntInitialHom`)**:
    Canonical `URingHom` from `UGrothInt` (`ℤ`) into EVERY `USetoidCommRing R` across ALL universes! -/
def uGrothIntInitialHom {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    URingHom UGrothIntRing R :=
  grothendieck_universal_lift uNatCancellativeSemiring R (uNatInitialSemiringHom R.toUSetoidSemiring)

/-- **Uniqueness of the Initial Integer Morphism (`uGrothInt_initial_unique`)**:
    Any `URingHom ψ : UGrothIntRing → R` agrees up to `S.equiv` with `uGrothIntInitialHom R`! -/
theorem uGrothInt_initial_unique {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (ψ : URingHom UGrothIntRing R) (z : UGrothIntSetoid.Carrier) :
    S.equiv (ψ.map.toFun z) ((uGrothIntInitialHom R).map.toFun z) := by
  have h_pos : ∀ n : Nat, S.equiv (ψ.map.toFun ⟨n, 0⟩) (unatCast R.toUSetoidSemiring n) := by
    intro n
    induction n with
    | zero => exact ψ.map_zero
    | succ k ih =>
      have hsplit : UGrothIntSetoid.equiv ⟨k + 1, 0⟩ (UGrothIntRing.add ⟨k, 0⟩ ⟨1, 0⟩) := rfl
      exact S.trans (ψ.map.congr hsplit)
        (S.trans (ψ.map_add ⟨k, 0⟩ ⟨1, 0⟩) (R.add_congr ih ψ.map_one))
  have h_decomp : UGrothIntSetoid.equiv z (UGrothIntRing.sub ⟨z.pos, 0⟩ ⟨z.neg, 0⟩) := by
    change z.pos + (0 + z.neg) = (z.pos + 0) + z.neg
    have h0 : 0 + z.neg = z.neg := by
      induction z.neg with | zero => rfl | succ m ihm => exact congrArg Nat.succ ihm
    rw [h0]
    rfl
  exact S.trans (ψ.map.congr h_decomp)
    (S.trans (uRingHom_map_sub ψ ⟨z.pos, 0⟩ ⟨z.neg, 0⟩)
      (uRing_sub_congr R.toUSetoidRing (h_pos z.pos) (h_pos z.neg)))

/-- Forward map `UGrothInt → Int` via `Int.subNatNat p n`. -/
def uGrothToInt (z : UGrothPair Nat) : Int :=
  Int.subNatNat z.pos z.neg

/-- Backward map `Int → UGrothInt`. -/
def intToUGroth : Int → UGrothPair Nat
  | .ofNat p   => ⟨p, 0⟩
  | .negSucc k => ⟨0, k + 1⟩

theorem uNat_succ_sub_succ : ∀ (x y : Nat), (x + 1) - (y + 1) = x - y
  | _, 0     => rfl
  | x, y + 1 => congrArg Nat.pred (uNat_succ_sub_succ x y)

theorem shared_334_uNat_zero_sub : ∀ (p : Nat), 0 - p = 0
  | 0     => rfl
  | p + 1 => congrArg Nat.pred (shared_334_uNat_zero_sub p)

theorem shared_593_subNatNat_zero_right (p : Nat) : Int.subNatNat p 0 = Int.ofNat p := by
  unfold Int.subNatNat
  rw [_root_.FieldLean.Core.shared_334_uNat_zero_sub p]
  rfl

private theorem subNatNat_succ_succ (a b : Nat) :
    Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
  unfold Int.subNatNat
  rw [uNat_succ_sub_succ b a, uNat_succ_sub_succ a b]

private theorem subNatNat_self : ∀ m : Nat, Int.subNatNat m m = Int.ofNat 0
  | 0     => rfl
  | m + 1 => (subNatNat_succ_succ m m).trans (subNatNat_self m)

private theorem uGrothToInt_zero_p1 : ∀ (n2 n1 p2 : Nat),
    0 + n2 = p2 + n1 → Int.subNatNat 0 n1 = Int.subNatNat p2 n2
  | 0, 0, p2, h => by
    have hp2 : p2 = 0 := h.symm
    rw [hp2]
  | 0, _ + 1, _, h => nomatch h
  | n2 + 1, 0, p2, h => by
    have hp2 : p2 = n2 + 1 := ((uNat_zero_add (n2 + 1)).symm.trans h).symm
    rw [hp2, subNatNat_self (n2 + 1)]
    rfl
  | n2 + 1, n1 + 1, 0, h => by
    have heq : n2 + 1 = n1 + 1 :=
      (uNat_zero_add (n2 + 1)).symm.trans (h.trans (uNat_zero_add (n1 + 1)))
    rw [heq]
  | n2 + 1, n1 + 1, p2 + 1, h => by
    rw [subNatNat_succ_succ p2 n2]
    have h' : (0 + n2) + 1 = (p2 + (n1 + 1)) + 1 :=
      h.trans (uNat_succ_add p2 (n1 + 1))
    exact uGrothToInt_zero_p1 n2 (n1 + 1) p2 (Nat.succ.inj h')

private theorem uGrothToInt_zero_n1 : ∀ (n2 p1 p2 : Nat),
    p1 + n2 = p2 + 0 → Int.subNatNat p1 0 = Int.subNatNat p2 n2
  | 0, p1, p2, h => by change p1 = p2 at h; rw [h]
  | _ + 1, _, 0, h => nomatch h
  | n2 + 1, p1, p2 + 1, h => by
    rw [subNatNat_succ_succ p2 n2]
    exact uGrothToInt_zero_n1 n2 p1 p2 (Nat.succ.inj h)

theorem shared_522_uGrothToInt_congr_aux : ∀ (p1 n1 p2 n2 : Nat),
    p1 + n2 = p2 + n1 → Int.subNatNat p1 n1 = Int.subNatNat p2 n2
  | 0, n1, p2, n2, h => uGrothToInt_zero_p1 n2 n1 p2 h
  | p1 + 1, 0, p2, n2, h => uGrothToInt_zero_n1 n2 (p1 + 1) p2 h
  | p1 + 1, n1 + 1, p2, n2, h => by
    rw [subNatNat_succ_succ p1 n1]
    have h' : (p1 + n2) + 1 = (p2 + n1) + 1 :=
      (uNat_succ_add p1 n2).symm.trans h
    exact shared_522_uGrothToInt_congr_aux p1 n1 p2 n2 (Nat.succ.inj h')

/-- **Rule 5 `SetoidIso` (`uGrothInt_iso_discreteInt`)**:
    `UGrothIntSetoid` (`ℕ × ℕ / ≈`) is constructively Setoid-isomorphic to Lean `Int` (`0` axioms). -/
def uGrothInt_iso_discreteInt : SetoidIso UGrothIntSetoid (DiscreteSetoid Int) where
  fwd :=
    { toFun := uGrothToInt
      congr := fun {x y} h => _root_.FieldLean.Core.shared_522_uGrothToInt_congr_aux x.pos x.neg y.pos y.neg h }
  bwd :=
    { toFun := intToUGroth
      congr := fun h => h ▸ UGrothIntSetoid.refl _ }
  left_inv := fun z => by
    let rec go : ∀ (p n : Nat),
        UGrothIntSetoid.equiv (intToUGroth (Int.subNatNat p n)) ⟨p, n⟩
      | p, 0 => by
        rw [_root_.FieldLean.Core.shared_593_subNatNat_zero_right p]
        rfl
      | 0, n + 1 => rfl
      | p + 1, n + 1 => by
        rw [subNatNat_succ_succ p n]
        have ih : (intToUGroth (Int.subNatNat p n)).pos + n =
                  p + (intToUGroth (Int.subNatNat p n)).neg := go p n
        show (intToUGroth (Int.subNatNat p n)).pos + (n + 1) =
             (p + 1) + (intToUGroth (Int.subNatNat p n)).neg
        rw [uNat_succ_add p (intToUGroth (Int.subNatNat p n)).neg]
        exact congrArg Nat.succ ih
    exact go z.pos z.neg
  right_inv := fun z =>
    match z with
    | .ofNat p   => _root_.FieldLean.Core.shared_593_subNatNat_zero_right p
    | .negSucc _ => rfl

/-! ## 3. Universal Multiplicative Localization (`S⁻¹R`) & Dyadic Rationals `ℤ[1/2]` -/

/-- Regular (non-zero-divisor) multiplicative submonoid `M ⊆ R` for zero-axiom localization `M⁻¹R`. -/
structure URegularSubmonoid {S : SetoidCarrier.{u}} (R : USetoidCommRing S) : Type (max u (v + 1)) where
  Mem     : S.Carrier → Type v
  one_mem : Mem R.one
  mul_mem : ∀ {s1 s2}, Mem s1 → Mem s2 → Mem (R.mul s1 s2)
  regular : ∀ {s a b}, Mem s → S.equiv (R.mul s a) (R.mul s b) → S.equiv a b

/-- Formal fraction `num / den` with `den ∈ M`. -/
structure ULocFrac {S : SetoidCarrier.{u}} {R : USetoidCommRing S}
    (M : URegularSubmonoid.{u, v} R) : Type (max u v) where
  num    : S.Carrier
  den    : S.Carrier
  denMem : M.Mem den

/-- Setoid carrier on `ULocFrac M` via cross-multiplication `r₁ * s₂ ≈ r₂ * s₁` (`0 Quot.sound`). -/
def ULocalizedSetoid {S : SetoidCarrier.{u}} {R : USetoidCommRing S}
    (M : URegularSubmonoid.{u, v} R) : SetoidCarrier.{max u v} where
  Carrier := ULocFrac M
  equiv   := fun f g => S.equiv (R.mul f.num g.den) (R.mul g.num f.den)
  refl    := fun f => S.refl (R.mul f.num f.den)
  symm    := fun h => S.symm h
  trans   := fun {f g h} hfg hgh => by
    apply M.regular g.denMem
    -- `g.den * (f.num * h.den) ≈ (f.num * g.den) * h.den ≈ (g.num * f.den) * h.den`
    -- `≈ f.den * (g.num * h.den) ≈ f.den * (h.num * g.den) ≈ g.den * (h.num * f.den)`
    have s1 : S.equiv (R.mul g.den (R.mul f.num h.den))
                      (R.mul (R.mul f.num g.den) h.den) :=
      S.trans (S.symm (R.mul_assoc g.den f.num h.den))
              (R.mul_congr (R.mul_comm g.den f.num) (S.refl h.den))
    have s2 : S.equiv (R.mul (R.mul f.num g.den) h.den)
                      (R.mul (R.mul g.num f.den) h.den) :=
      R.mul_congr hfg (S.refl h.den)
    have s3 : S.equiv (R.mul (R.mul g.num f.den) h.den)
                      (R.mul f.den (R.mul g.num h.den)) :=
      S.trans (R.mul_congr (R.mul_comm g.num f.den) (S.refl h.den))
              (R.mul_assoc f.den g.num h.den)
    have s4 : S.equiv (R.mul f.den (R.mul g.num h.den))
                      (R.mul f.den (R.mul h.num g.den)) :=
      R.mul_congr (S.refl f.den) hgh
    have s5 : S.equiv (R.mul f.den (R.mul h.num g.den))
                      (R.mul g.den (R.mul h.num f.den)) :=
      S.trans (R.mul_congr (S.refl f.den) (R.mul_comm h.num g.den))
        (S.trans (S.symm (R.mul_assoc f.den g.den h.num))
          (S.trans (R.mul_congr (R.mul_comm f.den g.den) (S.refl h.num))
            (S.trans (R.mul_assoc g.den f.den h.num)
                     (R.mul_congr (S.refl g.den) (R.mul_comm f.den h.num)))))
    exact S.trans s1 (S.trans s2 (S.trans s3 (S.trans s4 s5)))

/-- Four-term multiplicative inner swap `(a * b) * (c * d) ≈ (a * c) * (b * d)` in `USetoidCommRing`. -/
theorem uCommRing_mul4_swap {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (a b c d : S.Carrier) :
    S.equiv (R.mul (R.mul a b) (R.mul c d)) (R.mul (R.mul a c) (R.mul b d)) :=
  have h1 := R.mul_assoc a b (R.mul c d)
  have h2 := S.symm (R.mul_assoc b c d)
  have h3 := R.mul_comm b c
  have h4 := R.mul_assoc c b d
  have h5 := S.symm (R.mul_assoc a c (R.mul b d))
  S.trans h1
    (S.trans (R.mul_congr (S.refl a)
      (S.trans h2 (S.trans (R.mul_congr h3 (S.refl d)) h4))) h5)

/-- Universal Localized Commutative Ring `ULocalizedRing R M` (`M⁻¹R`). -/
def ULocalizedRing {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (M : URegularSubmonoid.{u, v} R) : USetoidCommRing (ULocalizedSetoid M) where
  zero := ⟨R.zero, R.one, M.one_mem⟩
  one  := ⟨R.one, R.one, M.one_mem⟩
  add  := fun f g => ⟨R.add (R.mul f.num g.den) (R.mul g.num f.den),
                      R.mul f.den g.den, M.mul_mem f.denMem g.denMem⟩
  neg  := fun f => ⟨R.neg f.num, f.den, f.denMem⟩
  sub  := fun f g => ⟨R.add (R.mul f.num g.den) (R.mul (R.neg g.num) f.den),
                      R.mul f.den g.den, M.mul_mem f.denMem g.denMem⟩
  mul  := fun f g => ⟨R.mul f.num g.num, R.mul f.den g.den, M.mul_mem f.denMem g.denMem⟩
  add_congr := fun {f1 f2 g1 g2} hf hg =>
    have hL : S.equiv
        (R.mul (R.add (R.mul f1.num g1.den) (R.mul g1.num f1.den)) (R.mul f2.den g2.den))
        (R.add (R.mul (R.mul f1.num g1.den) (R.mul f2.den g2.den))
               (R.mul (R.mul g1.num f1.den) (R.mul f2.den g2.den))) :=
      R.right_distrib (R.mul f1.num g1.den) (R.mul g1.num f1.den) (R.mul f2.den g2.den)
    have hTerm1 : S.equiv
        (R.mul (R.mul f1.num g1.den) (R.mul f2.den g2.den))
        (R.mul (R.mul f2.num g2.den) (R.mul f1.den g1.den)) :=
      S.trans (uCommRing_mul4_swap R f1.num g1.den f2.den g2.den)
        (S.trans (R.mul_congr hf (R.mul_comm g1.den g2.den))
                 (uCommRing_mul4_swap R f2.num f1.den g2.den g1.den))
    have hTerm2 : S.equiv
        (R.mul (R.mul g1.num f1.den) (R.mul f2.den g2.den))
        (R.mul (R.mul g2.num f2.den) (R.mul f1.den g1.den)) :=
      S.trans (R.mul_congr (S.refl (R.mul g1.num f1.den)) (R.mul_comm f2.den g2.den))
        (S.trans (uCommRing_mul4_swap R g1.num f1.den g2.den f2.den)
          (S.trans (R.mul_congr hg (R.mul_comm f1.den f2.den))
            (S.trans (uCommRing_mul4_swap R g2.num g1.den f2.den f1.den)
                     (R.mul_congr (S.refl (R.mul g2.num f2.den)) (R.mul_comm g1.den f1.den)))))
    have hR : S.equiv
        (R.add (R.mul (R.mul f2.num g2.den) (R.mul f1.den g1.den))
               (R.mul (R.mul g2.num f2.den) (R.mul f1.den g1.den)))
        (R.mul (R.add (R.mul f2.num g2.den) (R.mul g2.num f2.den)) (R.mul f1.den g1.den)) :=
      S.symm (R.right_distrib (R.mul f2.num g2.den) (R.mul g2.num f2.den) (R.mul f1.den g1.den))
    S.trans hL (S.trans (R.add_congr hTerm1 hTerm2) hR)
  mul_congr := fun {f1 f2 g1 g2} hf hg =>
    S.trans (uCommRing_mul4_swap R f1.num g1.num f2.den g2.den)
      (S.trans (R.mul_congr hf hg)
               (uCommRing_mul4_swap R f2.num f1.den g2.num g1.den))
  neg_congr := fun {f g} h =>
    S.trans (uRing_neg_mul R.toUSetoidRing f.num g.den)
      (S.trans (R.neg_congr h) (S.symm (uRing_neg_mul R.toUSetoidRing g.num f.den)))
  sub_def := fun _ _ => (ULocalizedSetoid M).refl _
  add_assoc := fun f g h =>
    have hL : S.equiv
        (R.add (R.mul (R.add (R.mul f.num g.den) (R.mul g.num f.den)) h.den)
               (R.mul h.num (R.mul f.den g.den)))
        (R.add (R.mul f.num (R.mul g.den h.den))
               (R.mul (R.add (R.mul g.num h.den) (R.mul h.num g.den)) f.den)) :=
      S.trans
        (R.add_congr (R.right_distrib _ _ h.den) (S.refl _))
        (S.trans
          (R.add_congr
            (R.add_congr (R.mul_assoc f.num g.den h.den)
              (S.trans (R.mul_assoc g.num f.den h.den)
                (S.trans (R.mul_congr (S.refl g.num) (R.mul_comm f.den h.den))
                         (S.symm (R.mul_assoc g.num h.den f.den)))))
            (S.trans (R.mul_congr (S.refl h.num) (R.mul_comm f.den g.den))
                     (S.symm (R.mul_assoc h.num g.den f.den))))
          (S.trans (R.add_assoc _ _ _)
            (R.add_congr (S.refl _) (S.symm (R.right_distrib _ _ f.den)))))
    R.mul_congr hL (S.symm (R.mul_assoc f.den g.den h.den))
  add_comm := fun f g =>
    R.mul_congr (R.add_comm _ _) (R.mul_comm g.den f.den)
  zero_add := fun f =>
    have h1 : S.equiv (R.add (R.mul R.zero f.den) (R.mul f.num R.one)) f.num :=
      S.trans (R.add_congr (R.zero_mul f.den) (R.mul_one f.num)) (R.zero_add f.num)
    S.trans (R.mul_congr h1 (S.refl f.den))
            (S.symm (R.mul_congr (S.refl f.num) (R.one_mul f.den)))
  add_zero := fun f =>
    have h1 : S.equiv (R.add (R.mul f.num R.one) (R.mul R.zero f.den)) f.num :=
      S.trans (R.add_congr (R.mul_one f.num) (R.zero_mul f.den)) (R.add_zero f.num)
    S.trans (R.mul_congr h1 (S.refl f.den))
            (S.symm (R.mul_congr (S.refl f.num) (R.mul_one f.den)))
  neg_add_cancel := fun f =>
    have h0 : S.equiv (R.add (R.mul (R.neg f.num) f.den) (R.mul f.num f.den)) R.zero :=
      S.trans (S.symm (R.right_distrib (R.neg f.num) f.num f.den))
        (S.trans (R.mul_congr (R.neg_add_cancel f.num) (S.refl f.den)) (R.zero_mul f.den))
    S.trans (R.mul_congr h0 (S.refl R.one))
      (S.trans (R.zero_mul R.one) (S.symm (R.zero_mul (R.mul f.den f.den))))
  add_neg_cancel := fun f =>
    have h0 : S.equiv (R.add (R.mul f.num f.den) (R.mul (R.neg f.num) f.den)) R.zero :=
      S.trans (S.symm (R.right_distrib f.num (R.neg f.num) f.den))
        (S.trans (R.mul_congr (R.add_neg_cancel f.num) (S.refl f.den)) (R.zero_mul f.den))
    S.trans (R.mul_congr h0 (S.refl R.one))
      (S.trans (R.zero_mul R.one) (S.symm (R.zero_mul (R.mul f.den f.den))))
  mul_assoc := fun f g h =>
    R.mul_congr (R.mul_assoc f.num g.num h.num) (S.symm (R.mul_assoc f.den g.den h.den))
  mul_comm := fun f g =>
    R.mul_congr (R.mul_comm f.num g.num) (R.mul_comm g.den f.den)
  one_mul := fun f =>
    R.mul_congr (R.one_mul f.num) (S.symm (R.one_mul f.den))
  mul_one := fun f =>
    R.mul_congr (R.mul_one f.num) (S.symm (R.mul_one f.den))
  zero_mul := fun f =>
    S.trans (R.mul_congr (R.zero_mul f.num) (S.refl R.one))
      (S.trans (R.zero_mul R.one) (S.symm (R.zero_mul (R.mul R.one f.den))))
  mul_zero := fun f =>
    S.trans (R.mul_congr (R.mul_zero f.num) (S.refl R.one))
      (S.trans (R.zero_mul R.one) (S.symm (R.zero_mul (R.mul f.den R.one))))
  left_distrib := fun f g h =>
    -- `(f.n * (g.n*h.d + h.n*g.d)) * ((f.d*g.d)*(f.d*h.d))`
    -- `≈ ((f.n*g.n)*(f.d*h.d) + (f.n*h.n)*(f.d*g.d)) * (f.d*(g.d*h.d))`
    let fngnhd := R.mul (R.mul f.num g.num) h.den
    let fnhngd := R.mul (R.mul f.num h.num) g.den
    have hNumL : S.equiv (R.mul f.num (R.add (R.mul g.num h.den) (R.mul h.num g.den)))
                         (R.add fngnhd fnhngd) :=
      S.trans (R.left_distrib f.num _ _)
        (R.add_congr (S.symm (R.mul_assoc f.num g.num h.den))
                     (S.symm (R.mul_assoc f.num h.num g.den)))
    have hDenSwap : S.equiv (R.mul (R.mul f.den g.den) (R.mul f.den h.den))
                            (R.mul f.den (R.mul f.den (R.mul g.den h.den))) :=
      S.trans (uCommRing_mul4_swap R f.den g.den f.den h.den)
              (R.mul_assoc f.den f.den (R.mul g.den h.den))
    have hLHS : S.equiv
        (R.mul (R.mul f.num (R.add (R.mul g.num h.den) (R.mul h.num g.den)))
               (R.mul (R.mul f.den g.den) (R.mul f.den h.den)))
        (R.mul (R.mul (R.add fngnhd fnhngd) f.den) (R.mul f.den (R.mul g.den h.den))) :=
      S.trans (R.mul_congr hNumL hDenSwap)
              (S.symm (R.mul_assoc (R.add fngnhd fnhngd) f.den _))
    have hMid : S.equiv
        (R.mul (R.add fngnhd fnhngd) f.den)
        (R.add (R.mul (R.mul f.num g.num) (R.mul f.den h.den))
               (R.mul (R.mul f.num h.num) (R.mul f.den g.den))) :=
      S.trans (R.right_distrib fngnhd fnhngd f.den)
        (R.add_congr
          (S.trans (R.mul_assoc (R.mul f.num g.num) h.den f.den)
                   (R.mul_congr (S.refl _) (R.mul_comm h.den f.den)))
          (S.trans (R.mul_assoc (R.mul f.num h.num) g.den f.den)
                   (R.mul_congr (S.refl _) (R.mul_comm g.den f.den))))
    S.trans hLHS (R.mul_congr hMid (S.refl _))
  right_distrib := fun f g h =>
    -- Reuse `mul_comm` and `left_distrib` cleanly!
    let LR := ULocalizedSetoid M
    have hmc1 : LR.equiv ⟨R.mul (R.add (R.mul f.num g.den) (R.mul g.num f.den)) h.num,
                          R.mul (R.mul f.den g.den) h.den, M.mul_mem (M.mul_mem f.denMem g.denMem) h.denMem⟩
                         ⟨R.mul h.num (R.add (R.mul f.num g.den) (R.mul g.num f.den)),
                          R.mul h.den (R.mul f.den g.den), M.mul_mem h.denMem (M.mul_mem f.denMem g.denMem)⟩ :=
      R.mul_congr (R.mul_comm _ h.num) (R.mul_comm h.den _)
    have hld : LR.equiv ⟨R.mul h.num (R.add (R.mul f.num g.den) (R.mul g.num f.den)),
                         R.mul h.den (R.mul f.den g.den), M.mul_mem h.denMem (M.mul_mem f.denMem g.denMem)⟩
                        ⟨R.add (R.mul (R.mul h.num f.num) (R.mul h.den g.den))
                               (R.mul (R.mul h.num g.num) (R.mul h.den f.den)),
                         R.mul (R.mul h.den f.den) (R.mul h.den g.den),
                         M.mul_mem (M.mul_mem h.denMem f.denMem) (M.mul_mem h.denMem g.denMem)⟩ :=
      let hnfngd := R.mul (R.mul h.num f.num) g.den
      let hngnfd := R.mul (R.mul h.num g.num) f.den
      have hNumL : S.equiv (R.mul h.num (R.add (R.mul f.num g.den) (R.mul g.num f.den)))
                           (R.add hnfngd hngnfd) :=
        S.trans (R.left_distrib h.num _ _)
          (R.add_congr (S.symm (R.mul_assoc h.num f.num g.den))
                       (S.symm (R.mul_assoc h.num g.num f.den)))
      have hDenSwap : S.equiv (R.mul (R.mul h.den f.den) (R.mul h.den g.den))
                              (R.mul h.den (R.mul h.den (R.mul f.den g.den))) :=
        S.trans (uCommRing_mul4_swap R h.den f.den h.den g.den)
                (R.mul_assoc h.den h.den (R.mul f.den g.den))
      have hLHS : S.equiv
          (R.mul (R.mul h.num (R.add (R.mul f.num g.den) (R.mul g.num f.den)))
                 (R.mul (R.mul h.den f.den) (R.mul h.den g.den)))
          (R.mul (R.mul (R.add hnfngd hngnfd) h.den) (R.mul h.den (R.mul f.den g.den))) :=
        S.trans (R.mul_congr hNumL hDenSwap)
                (S.symm (R.mul_assoc (R.add hnfngd hngnfd) h.den _))
      have hMid : S.equiv
          (R.mul (R.add hnfngd hngnfd) h.den)
          (R.add (R.mul (R.mul h.num f.num) (R.mul h.den g.den))
                 (R.mul (R.mul h.num g.num) (R.mul h.den f.den))) :=
        S.trans (R.right_distrib hnfngd hngnfd h.den)
          (R.add_congr
            (S.trans (R.mul_assoc (R.mul h.num f.num) g.den h.den)
                     (R.mul_congr (S.refl _) (R.mul_comm g.den h.den)))
            (S.trans (R.mul_assoc (R.mul h.num g.num) f.den h.den)
                     (R.mul_congr (S.refl _) (R.mul_comm f.den h.den))))
      S.trans hLHS (R.mul_congr hMid (S.refl _))
    have hmc2 : LR.equiv ⟨R.add (R.mul (R.mul h.num f.num) (R.mul h.den g.den))
                                (R.mul (R.mul h.num g.num) (R.mul h.den f.den)),
                          R.mul (R.mul h.den f.den) (R.mul h.den g.den),
                          M.mul_mem (M.mul_mem h.denMem f.denMem) (M.mul_mem h.denMem g.denMem)⟩
                         ⟨R.add (R.mul (R.mul f.num h.num) (R.mul g.den h.den))
                                (R.mul (R.mul g.num h.num) (R.mul f.den h.den)),
                          R.mul (R.mul f.den h.den) (R.mul g.den h.den),
                          M.mul_mem (M.mul_mem f.denMem h.denMem) (M.mul_mem g.denMem h.denMem)⟩ :=
      R.mul_congr
        (R.add_congr
          (R.mul_congr (R.mul_comm h.num f.num) (R.mul_comm h.den g.den))
          (R.mul_congr (R.mul_comm h.num g.num) (R.mul_comm h.den f.den)))
        (R.mul_congr (R.mul_comm f.den h.den) (R.mul_comm g.den h.den))
    LR.trans hmc1 (LR.trans hld hmc2)

/-- Canonical `URingHom` embedding `R ↪ ULocalizedRing R M` (`r ↦ r / 1`), together with explicit
    multiplicative inverse `⟨1, s, hs⟩` for every `s ∈ M`! -/
def uLocalizationEmbedHom {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (M : URegularSubmonoid.{u, v} R) :
    URingHom R (ULocalizedRing R M) where
  map :=
    { toFun := fun r => ⟨r, R.one, M.one_mem⟩
      congr := fun h => R.mul_congr h (S.refl R.one) }
  map_zero := (ULocalizedSetoid M).refl _
  map_one  := (ULocalizedSetoid M).refl _
  map_add  := fun a b =>
    show S.equiv (R.mul (R.add a b) (R.mul R.one R.one))
                 (R.mul (R.add (R.mul a R.one) (R.mul b R.one)) R.one)
    from R.mul_congr (S.symm (R.add_congr (R.mul_one a) (R.mul_one b))) (R.mul_one R.one)
  map_mul  := fun a b =>
    show S.equiv (R.mul (R.mul a b) (R.mul R.one R.one))
                 (R.mul (R.mul a b) R.one)
    from R.mul_congr (S.refl (R.mul a b)) (R.mul_one R.one)

theorem uLocalization_inverts_submonoid {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (M : URegularSubmonoid.{u, v} R) (s : S.Carrier) (hs : M.Mem s) :
    (ULocalizedSetoid M).equiv
      ((ULocalizedRing R M).mul ((uLocalizationEmbedHom R M).map.toFun s) ⟨R.one, s, hs⟩)
      (ULocalizedRing R M).one :=
  show S.equiv (R.mul (R.mul s R.one) R.one) (R.mul R.one (R.mul R.one s))
  from S.trans (R.mul_one (R.mul s R.one))
    (S.trans (R.mul_one s) (S.symm (S.trans (R.one_mul (R.mul R.one s)) (R.one_mul s))))

/-! ### Concrete Dyadic Rationals `UDyadicRat` (`ℤ[1/2]`) via Powers-of-2 Localization -/

end FieldLean.Core

namespace AxiomaticCircuits

theorem ee_two_pow_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0     => Nat.zero_lt_succ 0
  | k + 1 => by
    change 0 < (2 ^ k) * 2
    have ih := ee_two_pow_pos k
    cases h : 2 ^ k with
    | zero => rw [h] at ih; exact nomatch ih
    | succ m => exact Nat.zero_lt_succ _

end AxiomaticCircuits

namespace FieldLean.Core

theorem uNat_mul_right_cancel_pos {c a b : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' =>
      have h0 : 0 * c = 0 := uNatSemiring.zero_mul c
      rw [h0, uNat_succ_mul b' c] at h
      cases c with
      | zero => exact nomatch hc
      | succ c' => exact nomatch h
  | succ a' ih =>
    cases b with
    | zero =>
      have h0 : 0 * c = 0 := uNatSemiring.zero_mul c
      rw [h0, uNat_succ_mul a' c] at h
      cases c with
      | zero => exact nomatch hc
      | succ c' => exact nomatch h
    | succ b' =>
      rw [uNat_succ_mul a' c, uNat_succ_mul b' c] at h
      have h' : a' * c = b' * c := by
        rw [uNat_add_comm (a' * c) c, uNat_add_comm (b' * c) c] at h
        exact _root_.AxiomaticCircuits.z_nat_add_left_cancel h
      exact congrArg Nat.succ (ih h')

/-- Regular submonoid `{ (2^k, 0) | k ∈ ℕ } ⊆ UGrothIntRing` generating Dyadic Rationals `ℤ[1/2]`. -/
def uPowersOfTwoSubmonoid : URegularSubmonoid.{0, 0} UGrothIntRing where
  Mem     := fun z => { k : Nat // z = ⟨2 ^ k, 0⟩ }
  one_mem := ⟨0, rfl⟩
  mul_mem := fun {s1 s2} ⟨k1, hk1⟩ ⟨k2, hk2⟩ =>
    ⟨k1 + k2, by
      rw [hk1, hk2]
      change (⟨(2 ^ k1) * (2 ^ k2) + 0 * 0, (2 ^ k1) * 0 + 0 * (2 ^ k2)⟩ : UGrothPair Nat) =
             ⟨2 ^ (k1 + k2), 0⟩
      have hpow : ∀ (a b : Nat), 2 ^ (a + b) = (2 ^ a) * (2 ^ b) := fun a b => by
        induction b with
        | zero => exact (uNat_mul_one (2 ^ a)).symm
        | succ b ih =>
          change (2 ^ (a + b)) * 2 = (2 ^ a) * ((2 ^ b) * 2)
          rw [ih]
          exact uNat_mul_assoc_aux (2 ^ a) (2 ^ b) 2
      have hz0 : 0 * (2 ^ k2) = 0 := uNat_zero_mul (2 ^ k2)
      rw [hz0, hpow k1 k2]
      rfl⟩
  regular := fun {s a b} ⟨k, hk⟩ h => by
    rw [hk] at h
    change ((2 ^ k) * a.pos + 0 * a.neg) + ((2 ^ k) * b.neg + 0 * b.pos) =
           ((2 ^ k) * b.pos + 0 * b.neg) + ((2 ^ k) * a.neg + 0 * a.pos) at h
    rw [uNat_zero_mul, uNat_zero_mul, uNat_zero_mul, uNat_zero_mul] at h
    change (2 ^ k) * a.pos + (2 ^ k) * b.neg = (2 ^ k) * b.pos + (2 ^ k) * a.neg at h
    rw [← uNat_mul_add (2 ^ k) a.pos b.neg,
        ← uNat_mul_add (2 ^ k) b.pos a.neg,
        _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux (2 ^ k) (a.pos + b.neg),
        _root_.FieldLean.Core.shared_510_uNat_mul_comm_aux (2 ^ k) (b.pos + a.neg)] at h
    exact uNat_mul_right_cancel_pos (_root_.AxiomaticCircuits.ee_two_pow_pos k) h

/-- Constructive Dyadic Rational Setoid & Commutative Ring `UDyadicRat = ℤ[1/2]`. -/
def UDyadicRatSetoid : SetoidCarrier.{0} := ULocalizedSetoid uPowersOfTwoSubmonoid
def UDyadicRatRing : USetoidCommRing UDyadicRatSetoid :=
  ULocalizedRing UGrothIntRing uPowersOfTwoSubmonoid


/-! ### Shared Canonical Lemmas (Zero-Duplication Kernel Promotion) -/

end FieldLean.Core

namespace AxiomaticCircuits

theorem not_lt_self : ∀ k : Nat, ¬ (k < k)
  | 0, h     => nomatch h
  | k + 1, h => not_lt_self k (Nat.lt_of_succ_lt_succ h)

end AxiomaticCircuits

namespace FieldLean.Core

section SharedKernelDedup

private theorem uInt_negOfNat_eq_subNatNat : ∀ n : Nat, Int.negOfNat n = Int.subNatNat 0 n
  | 0     => rfl
  | _ + 1 => rfl

private theorem uInt_neg_eq_groth (x : Int) :
    -x = uGrothToInt (UGrothIntRing.neg (intToUGroth x)) := by
  cases x with
  | ofNat a => exact uInt_negOfNat_eq_subNatNat a
  | negSucc b => exact (shared_593_subNatNat_zero_right (b + 1)).symm

private theorem uInt_add_eq_groth (x y : Int) :
    x + y = uGrothToInt (UGrothIntRing.add (intToUGroth x) (intToUGroth y)) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat c => exact (shared_593_subNatNat_zero_right (a + c)).symm
    | negSucc d =>
      show Int.subNatNat a (d + 1) = Int.subNatNat (a + 0) (0 + (d + 1))
      rw [uNat_zero_add (d + 1)]
      rfl
  | negSucc b =>
    cases y with
    | ofNat c =>
      show Int.subNatNat c (b + 1) = Int.subNatNat (0 + c) ((b + 1) + 0)
      rw [uNat_zero_add c]
    | negSucc d =>
      show Int.negSucc (b + d + 1) = Int.subNatNat 0 ((b + 1) + (d + 1))
      have h : (b + 1) + (d + 1) = (b + d + 1) + 1 := by
        show (b + 1) + d + 1 = (b + d + 1) + 1
        rw [uNat_succ_add b d]
      rw [h]
      rfl

private theorem uInt_mul_eq_groth (x y : Int) :
    x * y = uGrothToInt (UGrothIntRing.mul (intToUGroth x) (intToUGroth y)) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat c =>
      show Int.ofNat (a * c) = Int.subNatNat (a * c + 0 * 0) (a * 0 + 0 * c)
      rw [uNat_zero_mul 0, uNat_zero_mul c, Nat.mul_zero a]
      exact (shared_593_subNatNat_zero_right (a * c)).symm
    | negSucc d =>
      show Int.negOfNat (a * (d + 1)) = Int.subNatNat (a * 0 + 0 * (d + 1)) (a * (d + 1) + 0 * 0)
      rw [Nat.mul_zero a, uNat_zero_mul (d + 1), uNat_zero_mul 0, uInt_negOfNat_eq_subNatNat]
      rfl
  | negSucc b =>
    cases y with
    | ofNat c =>
      show Int.negOfNat ((b + 1) * c) = Int.subNatNat (0 * c + (b + 1) * 0) (0 * 0 + (b + 1) * c)
      rw [uNat_zero_mul c, Nat.mul_zero (b + 1), uNat_zero_mul 0, uNat_zero_add ((b + 1) * c),
          uInt_negOfNat_eq_subNatNat]
    | negSucc d =>
      show Int.ofNat ((b + 1) * (d + 1)) = Int.subNatNat (0 * 0 + (b + 1) * (d + 1)) (0 * (d + 1) + (b + 1) * 0)
      rw [uNat_zero_mul 0, uNat_zero_mul (d + 1), Nat.mul_zero (b + 1), uNat_zero_add ((b + 1) * (d + 1))]
      exact (shared_593_subNatNat_zero_right ((b + 1) * (d + 1))).symm

theorem uInt_subNatNat_add (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  rw [uInt_add_eq_groth]
  exact uGrothInt_iso_discreteInt.fwd.congr
    (UGrothIntRing.add_congr
      (uGrothInt_iso_discreteInt.left_inv ⟨a, b⟩)
      (uGrothInt_iso_discreteInt.left_inv ⟨c, d⟩))

theorem uInt_subNatNat_mul (a b c d : Nat) :
    Int.subNatNat a b * Int.subNatNat c d = Int.subNatNat (a * c + b * d) (a * d + b * c) := by
  rw [uInt_mul_eq_groth]
  exact uGrothInt_iso_discreteInt.fwd.congr
    (UGrothIntRing.mul_congr
      (uGrothInt_iso_discreteInt.left_inv ⟨a, b⟩)
      (uGrothInt_iso_discreteInt.left_inv ⟨c, d⟩))

theorem uInt_ofNat_mul_subNatNat (m a b : Nat) :
    Int.ofNat m * Int.subNatNat a b = Int.subNatNat (m * a) (m * b) := by
  rw [← shared_593_subNatNat_zero_right m, uInt_subNatNat_mul m 0 a b, uNat_zero_mul b, uNat_zero_mul a]
  rfl

theorem uInt_negSucc_mul_subNatNat (m a b : Nat) :
    Int.negSucc m * Int.subNatNat a b = Int.subNatNat ((m + 1) * b) ((m + 1) * a) := by
  have h0 : Int.negSucc m = Int.subNatNat 0 (m + 1) := rfl
  rw [h0, uInt_subNatNat_mul 0 (m + 1) a b, uNat_zero_mul a, uNat_zero_mul b,
      uNat_zero_add ((m + 1) * b), uNat_zero_add ((m + 1) * a)]

theorem uInt_add_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [uInt_add_eq_groth x y, uInt_mul_eq_groth _ z,
      uInt_mul_eq_groth x z, uInt_mul_eq_groth y z, uInt_add_eq_groth (uGrothToInt _) (uGrothToInt _)]
  apply uGrothInt_iso_discreteInt.fwd.congr
  exact UGrothIntSetoid.trans
    (UGrothIntRing.mul_congr (uGrothInt_iso_discreteInt.left_inv _) (UGrothIntSetoid.refl _))
    (UGrothIntSetoid.trans
      (UGrothIntRing.right_distrib (intToUGroth x) (intToUGroth y) (intToUGroth z))
      (UGrothIntSetoid.symm
        (UGrothIntRing.add_congr
          (uGrothInt_iso_discreteInt.left_inv _)
          (uGrothInt_iso_discreteInt.left_inv _))))

theorem uInt_neg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [uInt_neg_eq_groth x, uInt_mul_eq_groth _ y, uInt_mul_eq_groth x y, uInt_neg_eq_groth (uGrothToInt _)]
  apply uGrothInt_iso_discreteInt.fwd.congr
  exact UGrothIntSetoid.trans
    (UGrothIntRing.mul_congr (uGrothInt_iso_discreteInt.left_inv _) (UGrothIntSetoid.refl _))
    (UGrothIntSetoid.trans
      (uRing_neg_mul UGrothIntRing.toUSetoidRing (intToUGroth x) (intToUGroth y))
      (UGrothIntSetoid.symm
        (UGrothIntRing.neg_congr (uGrothInt_iso_discreteInt.left_inv _))))

/-- Canonical zero-axiom factorial `n!` on `Nat`. -/
def uFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * uFact n

/-- Canonical zero-axiom Pascal binomial coefficient `C(n, k)` on `Nat`. -/
def uChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => uChoose n k + uChoose n (k + 1)

end SharedKernelDedup

end FieldLean.Core
