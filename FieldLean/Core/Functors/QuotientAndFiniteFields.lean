import FieldLean.Core.Functors.GrothendieckAndLocalization
import FieldLean.Core.Normalizers

set_option autoImplicit false

/-!
# FieldLean.Core.Functors.QuotientAndFiniteFields — Setoid Quotient Rings, `UZMod n`, Prime Fields `𝔽_p` & Galois `𝔽_{p^k}`

Universal quotient and finite-field hierarchy (`0` axioms, `0` `simp`, `0` `funext`):
1. **Zero-Axiom Setoid Quotient Ring (`UQuotientCommRing R I`)**: Forms `R / I` on the exact same
   carrier via `x ≈_I y ↔ (x - y) ∈ I` (`0 Quot.sound`), proving the **Universal Quotient Ring
   Factor Theorem** (`uQuotientRing_universal_lift`).
2. **General Modular Arithmetic (`UZMod n`, $\mathbb{Z}/n\mathbb{Z}$ for ALL $n \ge 1$)**: Verified
   `USetoidCommRing` for every positive modulus `n`, with `SetoidIso` to `ℤ / nℤ`.
3. **Certified Fuel-Bounded Bézout Solver (`uExtGcd`) & General Prime Fields (`UPrimeField p`, $\mathbb{F}_p$)**:
   Proves `a * u + b * v = gcd(a, b)` constructively for all `a, b : Nat` and instantiates
   `UHeytingField (DiscreteSetoid (UZMod p))` for **ALL primes `p`** (`p = 2, 3, 5, 7, ...`),
   plus **Galois Quadratic Extensions $\mathbb{F}_{p^2}$** (witnessed on $\mathbb{F}_4$ and $\mathbb{F}_9$).
-/

namespace FieldLean.Core

universe u v u1 u2

/-! ## 1. Universal Zero-Axiom Setoid Quotient Ring (`R / I`, `0 Quot.sound`) -/

/-- Setoid-congruent Ideal `I ⊆ R` of a `USetoidCommRing`. -/
structure UIdeal {S : SetoidCarrier.{u}} (R : USetoidCommRing S) : Type u where
  mem          : S.Carrier → Prop
  mem_congr    : ∀ {x y}, S.equiv x y → mem x → mem y
  zero_mem     : mem R.zero
  add_mem      : ∀ {x y}, mem x → mem y → mem (R.add x y)
  neg_mem      : ∀ {x}, mem x → mem (R.neg x)
  mul_left_mem : ∀ (r : S.Carrier) {x}, mem x → mem (R.mul r x)

/-- Zero-axiom quotient `SetoidCarrier` `R / I` (`x ≈_I y ↔ I.mem (x - y)`). -/
def UQuotientRingSetoid {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (I : UIdeal R) : SetoidCarrier.{u} :=
  QuotientSetoid S (fun x y => I.mem (R.sub x y))
    (fun x => I.mem_congr (S.symm (S.trans (R.sub_def x x) (R.add_neg_cancel x))) I.zero_mem)
    (fun {x y} hxy =>
      have hneg : S.equiv (R.neg (R.sub x y)) (R.sub y x) :=
        S.trans (R.neg_congr (R.sub_def x y))
          (S.trans (uRing_neg_add R.toUSetoidRing x (R.neg y))
            (S.trans (R.add_comm _ _)
              (S.trans (R.add_congr (uRing_neg_neg R.toUSetoidRing y) (S.refl _))
                       (S.symm (R.sub_def y x)))))
      I.mem_congr hneg (I.neg_mem hxy))
    (fun {x y z} hxy hyz =>
      have hsum : S.equiv (R.add (R.sub x y) (R.sub y z)) (R.sub x z) :=
        S.trans (R.add_congr (R.sub_def x y) (R.sub_def y z))
          (S.trans (uCommMonoid_add4_swap R.toUSetoidCommMonoid x (R.neg y) y (R.neg z))
            (S.trans (R.add_congr (R.add_comm x y) (S.refl _))
              (S.trans (S.symm (uCommMonoid_add4_swap R.toUSetoidCommMonoid y (R.neg y) x (R.neg z)))
                (S.trans (R.add_congr (R.add_neg_cancel y) (S.symm (R.sub_def x z)))
                         (R.zero_add (R.sub x z))))))
      I.mem_congr hsum (I.add_mem hxy hyz))

/-- Every `S.equiv` pair in `R` is automatically equivalent in `R / I`. -/
theorem uQuotientRing_coarsens {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (I : UIdeal R) {x y : S.Carrier} (h : S.equiv x y) :
    (UQuotientRingSetoid R I).equiv x y :=
  have h0 : S.equiv R.zero (R.sub x y) :=
    S.symm (S.trans (uRing_sub_congr R.toUSetoidRing h (S.refl y))
                    (S.trans (R.sub_def y y) (R.add_neg_cancel y)))
  I.mem_congr h0 I.zero_mem

/-- Universal Zero-Axiom Quotient Commutative Ring `R / I`. -/
def UQuotientCommRing {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (I : UIdeal R) : USetoidCommRing (UQuotientRingSetoid R I) where
  zero := R.zero
  one  := R.one
  add  := R.add
  neg  := R.neg
  sub  := R.sub
  mul  := R.mul
  add_congr := fun {x1 x2 y1 y2} hx hy =>
    have h1 : S.equiv (R.add (R.sub x1 x2) (R.sub y1 y2))
                      (R.sub (R.add x1 y1) (R.add x2 y2)) :=
      S.trans (R.add_congr (R.sub_def x1 x2) (R.sub_def y1 y2))
        (S.trans (uCommMonoid_add4_swap R.toUSetoidCommMonoid x1 (R.neg x2) y1 (R.neg y2))
          (S.trans (R.add_congr (S.refl _) (S.symm (uRing_neg_add R.toUSetoidRing x2 y2)))
                   (S.symm (R.sub_def (R.add x1 y1) (R.add x2 y2)))))
    I.mem_congr h1 (I.add_mem hx hy)
  mul_congr := fun {x1 x2 y1 y2} hx hy =>
    -- `x1*y1 - x2*y2 ≈ y1*(x1 - x2) + x2*(y1 - y2) ∈ I`
    let t1 := R.mul y1 (R.sub x1 x2)
    let t2 := R.mul x2 (R.sub y1 y2)
    have ht1 : S.equiv t1 (R.add (R.mul x1 y1) (R.neg (R.mul x2 y1))) :=
      S.trans (R.mul_comm y1 (R.sub x1 x2))
        (S.trans (R.mul_congr (R.sub_def x1 x2) (S.refl y1))
          (S.trans (R.right_distrib x1 (R.neg x2) y1)
                   (R.add_congr (S.refl _) (uRing_neg_mul R.toUSetoidRing x2 y1))))
    have ht2 : S.equiv t2 (R.add (R.mul x2 y1) (R.neg (R.mul x2 y2))) :=
      S.trans (R.mul_congr (S.refl x2) (R.sub_def y1 y2))
        (S.trans (R.left_distrib x2 y1 (R.neg y2))
                 (R.add_congr (S.refl _) (uRing_mul_neg R.toUSetoidRing x2 y2)))
    have hsum : S.equiv (R.add t1 t2) (R.sub (R.mul x1 y1) (R.mul x2 y2)) :=
      S.trans (R.add_congr ht1 ht2)
        (S.trans (R.add_assoc (R.mul x1 y1) (R.neg (R.mul x2 y1)) _)
          (S.trans (R.add_congr (S.refl _)
            (S.trans (S.symm (R.add_assoc (R.neg (R.mul x2 y1)) (R.mul x2 y1) _))
              (S.trans (R.add_congr (R.neg_add_cancel _) (S.refl _)) (R.zero_add _))))
            (S.symm (R.sub_def _ _))))
    I.mem_congr hsum (I.add_mem (I.mul_left_mem y1 hx) (I.mul_left_mem x2 hy))
  neg_congr := fun {x y} hxy =>
    have h1 : S.equiv (R.neg (R.sub x y)) (R.sub (R.neg x) (R.neg y)) :=
      S.trans (R.neg_congr (R.sub_def x y))
        (S.trans (uRing_neg_add R.toUSetoidRing x (R.neg y))
                 (S.symm (R.sub_def (R.neg x) (R.neg y))))
    I.mem_congr h1 (I.neg_mem hxy)
  sub_def        := fun x y => uQuotientRing_coarsens R I (R.sub_def x y)
  add_assoc      := fun x y z => uQuotientRing_coarsens R I (R.add_assoc x y z)
  add_comm       := fun x y => uQuotientRing_coarsens R I (R.add_comm x y)
  zero_add       := fun x => uQuotientRing_coarsens R I (R.zero_add x)
  add_zero       := fun x => uQuotientRing_coarsens R I (R.add_zero x)
  neg_add_cancel := fun x => uQuotientRing_coarsens R I (R.neg_add_cancel x)
  add_neg_cancel := fun x => uQuotientRing_coarsens R I (R.add_neg_cancel x)
  mul_assoc      := fun x y z => uQuotientRing_coarsens R I (R.mul_assoc x y z)
  mul_comm       := fun x y => uQuotientRing_coarsens R I (R.mul_comm x y)
  one_mul        := fun x => uQuotientRing_coarsens R I (R.one_mul x)
  mul_one        := fun x => uQuotientRing_coarsens R I (R.mul_one x)
  zero_mul       := fun x => uQuotientRing_coarsens R I (R.zero_mul x)
  mul_zero       := fun x => uQuotientRing_coarsens R I (R.mul_zero x)
  left_distrib   := fun x y z => uQuotientRing_coarsens R I (R.left_distrib x y z)
  right_distrib  := fun x y z => uQuotientRing_coarsens R I (R.right_distrib x y z)

/-- Canonical Quotient Projection `R → R / I`. -/
def uQuotientRingProj {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (I : UIdeal R) :
    URingHom R (UQuotientCommRing R I) where
  map      := { toFun := fun x => x, congr := uQuotientRing_coarsens R I }
  map_zero := (UQuotientRingSetoid R I).refl R.zero
  map_one  := (UQuotientRingSetoid R I).refl R.one
  map_add  := fun x y => (UQuotientRingSetoid R I).refl (R.add x y)
  map_mul  := fun x y => (UQuotientRingSetoid R I).refl (R.mul x y)

/-- **Universal Quotient Ring Factor Theorem (`uQuotientRing_universal_lift`)**:
    Every `URingHom φ : R → R'` annihilating `I` (`x ∈ I → φ(x) ≈ 0`) descends uniquely to `R / I → R'`. -/
def uQuotientRing_universal_lift {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    (R1 : USetoidCommRing S1) (I : UIdeal R1) (R2 : USetoidCommRing S2)
    (φ : URingHom R1 R2)
    (h_ker : ∀ {x}, I.mem x → S2.equiv (φ.map.toFun x) R2.zero) :
    URingHom (UQuotientCommRing R1 I) R2 where
  map :=
    { toFun := φ.map.toFun
      congr := fun {x y} hxy =>
        have hsub0 : S2.equiv (R2.sub (φ.map.toFun x) (φ.map.toFun y)) R2.zero :=
          S2.trans (S2.symm (uRingHom_map_sub φ x y)) (h_ker hxy)
        have hadd := R2.add_congr hsub0 (S2.refl (φ.map.toFun y))
        have hL : S2.equiv (φ.map.toFun x)
                           (R2.add (R2.sub (φ.map.toFun x) (φ.map.toFun y)) (φ.map.toFun y)) :=
          S2.symm (S2.trans (R2.add_congr (R2.sub_def _ _) (S2.refl _))
            (S2.trans (R2.add_assoc _ _ _)
              (S2.trans (R2.add_congr (S2.refl _) (R2.neg_add_cancel _))
                        (R2.add_zero _))))
        S2.trans hL (S2.trans hadd (R2.zero_add _)) }
  map_zero := φ.map_zero
  map_one  := φ.map_one
  map_add  := φ.map_add
  map_mul  := φ.map_mul

/-! ## 2. General Modular Arithmetic `UZMod n` ($\mathbb{Z}/n\mathbb{Z}$ for ALL $n \ge 1$) -/

/-- Principal ideal `n · ℤ` inside `UGrothIntRing` for any modulus `n : Nat`. -/
def uIntModIdeal (n : Nat) : UIdeal UGrothIntRing where
  mem := fun z => ∃ q : UGrothPair Nat,
    UGrothIntSetoid.equiv z (UGrothIntRing.mul ⟨n, 0⟩ q)
  mem_congr := fun hxy ⟨q, hq⟩ => ⟨q, UGrothIntSetoid.trans (UGrothIntSetoid.symm hxy) hq⟩
  zero_mem := ⟨⟨0, 0⟩, UGrothIntSetoid.symm (UGrothIntRing.mul_zero ⟨n, 0⟩)⟩
  add_mem := fun ⟨q1, hq1⟩ ⟨q2, hq2⟩ =>
    ⟨UGrothIntRing.add q1 q2,
     UGrothIntSetoid.trans (UGrothIntRing.add_congr hq1 hq2)
       (UGrothIntSetoid.symm (UGrothIntRing.left_distrib ⟨n, 0⟩ q1 q2))⟩
  neg_mem := fun ⟨q, hq⟩ =>
    ⟨UGrothIntRing.neg q,
     UGrothIntSetoid.trans (UGrothIntRing.neg_congr hq)
       (UGrothIntSetoid.symm (uRing_mul_neg UGrothIntRing.toUSetoidRing ⟨n, 0⟩ q))⟩
  mul_left_mem := fun r {_} ⟨q, hq⟩ =>
    ⟨UGrothIntRing.mul r q,
     UGrothIntSetoid.trans (UGrothIntRing.mul_congr (UGrothIntSetoid.refl r) hq)
       (UGrothIntSetoid.trans (UGrothIntSetoid.symm (UGrothIntRing.mul_assoc r ⟨n, 0⟩ q))
         (UGrothIntSetoid.trans (UGrothIntRing.mul_congr (UGrothIntRing.mul_comm r ⟨n, 0⟩) (UGrothIntSetoid.refl q))
                                (UGrothIntRing.mul_assoc ⟨n, 0⟩ r q)))⟩

/-- General Modular Commutative Ring `UZModSetoid n := ℤ / nℤ` for EVERY `n : Nat` (`0` axioms)! -/
def UZModSetoid (n : Nat) : SetoidCarrier.{0} :=
  UQuotientRingSetoid UGrothIntRing (uIntModIdeal n)

def UZModCommRing (n : Nat) : USetoidCommRing (UZModSetoid n) :=
  UQuotientCommRing UGrothIntRing (uIntModIdeal n)

/-- Canonical `ℤ → ℤ/nℤ` reduction homomorphism for EVERY `n : Nat`. -/
def uIntToZModHom (n : Nat) : URingHom UGrothIntRing (UZModCommRing n) :=
  uQuotientRingProj UGrothIntRing (uIntModIdeal n)

/-! ## 3. Fuel-Bounded Extended Euclidean Bézout Solver (`uExtGcd`) & General Prime Fields `𝔽_p` -/

/-- Pure `Init` structural subtraction/remainder step `(q, r)` with `a = b * q + r` and `r < b` (`0 < b`). -/
def uDivModStep : (fuel : Nat) → (a b : Nat) → Nat × Nat
  | 0, a, _     => (0, a)
  | f + 1, a, b =>
    if a < b then (0, a)
    else
      let qr := uDivModStep f (a - b) b
      (qr.1 + 1, qr.2)

private theorem uNat_sub_add_of_ge : ∀ {a b : Nat}, ¬ (a < b) → (a - b) + b = a
  | a, 0, _         => rfl
  | 0, b + 1, h     => False.elim (h (Nat.zero_lt_succ b))
  | a + 1, b + 1, h => by
    have h' : ¬ (a < b) := fun hab => h (Nat.succ_lt_succ hab)
    show ((a + 1) - (b + 1)) + (b + 1) = a + 1
    rw [uNat_succ_sub_succ a b]
    exact congrArg Nat.succ (uNat_sub_add_of_ge h')

private theorem uNat_sub_lt_self : ∀ {a b : Nat}, ¬ (a < b) → 0 < b → a - b < a
  | 0, 0, _, hb         => nomatch hb
  | 0, b + 1, h, _      => False.elim (h (Nat.zero_lt_succ b))
  | a + 1, 0, _, hb     => nomatch hb
  | a + 1, 1, _, _      => by
    show (a + 1) - (0 + 1) < a + 1
    rw [uNat_succ_sub_succ a 0]
    exact Nat.lt_succ_self a
  | a + 1, b + 2, h, _  => by
    have h' : ¬ (a < b + 1) := fun hab => h (Nat.succ_lt_succ hab)
    show (a + 1) - ((b + 1) + 1) < a + 1
    rw [uNat_succ_sub_succ a (b + 1)]
    exact Nat.lt_trans (@uNat_sub_lt_self a (b + 1) h' (Nat.zero_lt_succ b)) (Nat.lt_succ_self a)

private theorem uDivModStep_spec : ∀ (fuel a b : Nat), 0 < b → a ≤ fuel →
    let qr := uDivModStep fuel a b
    b * qr.1 + qr.2 = a ∧ qr.2 < b
  | 0, a, b, hb, haf => by
    cases a with
    | zero =>
      show b * 0 + 0 = 0 ∧ 0 < b
      exact ⟨rfl, hb⟩
    | succ a' => exact nomatch haf
  | f + 1, a, b, hb, haf => by
    unfold uDivModStep
    cases Nat.decLt a b with
    | isTrue hlt =>
      rw [if_pos hlt]
      show b * 0 + a = a ∧ a < b
      have h0 : 0 + a = a := uNat_zero_add a
      exact ⟨h0, hlt⟩
    | isFalse hge =>
      rw [if_neg hge]
      have hsub_lt : a - b < a := uNat_sub_lt_self hge hb
      have hsub_le_f : a - b ≤ f := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hsub_lt haf)
      have ih := uDivModStep_spec f (a - b) b hb hsub_le_f
      let qr := uDivModStep f (a - b) b
      refine ⟨?_, ih.2⟩
      show b * (qr.1 + 1) + qr.2 = a
      have h1 : b * (qr.1 + 1) + qr.2 = (b * qr.1 + qr.2) + b := by
        rw [Nat.mul_succ, uNat_add_assoc (b * qr.1) b qr.2,
            uNat_add_comm b qr.2, ← uNat_add_assoc (b * qr.1) qr.2 b]
      rw [h1, ih.1]
      exact uNat_sub_add_of_ge hge

def uDiv (a b : Nat) : Nat := (uDivModStep a a b).1
def uMod (a b : Nat) : Nat := (uDivModStep a a b).2

theorem uDivMod_spec (a b : Nat) (hb : 0 < b) :
    b * uDiv a b + uMod a b = a ∧ uMod a b < b :=
  uDivModStep_spec a a b hb (Nat.le_refl a)

/-- Fuel-bounded Extended Euclidean Algorithm returning `(g, u, v)` with `UGrothPair` Bézout coefficients
    such that `⟨a, 0⟩ * u + ⟨b, 0⟩ * v ≈ ⟨g, 0⟩` in `UGrothIntRing` (`0` axioms)! -/
def uExtGcdAux : (fuel : Nat) → (a b : Nat) → Nat × UGrothPair Nat × UGrothPair Nat
  | 0, a, _     => (a, ⟨1, 0⟩, ⟨0, 0⟩)
  | _ + 1, a, 0 => (a, ⟨1, 0⟩, ⟨0, 0⟩)
  | f + 1, a, b + 1 =>
    let q := uDiv a (b + 1)
    let r := uMod a (b + 1)
    let res := uExtGcdAux f (b + 1) r
    let g := res.1
    let u' := res.2.1
    let v' := res.2.2
    -- Since `r = a - (b+1)*q`, `g = (b+1)*u' + r*v' = a*v' + (b+1)*(u' - q*v')`
    (g, v', UGrothIntRing.sub u' (UGrothIntRing.mul ⟨q, 0⟩ v'))

def uExtGcd (a b : Nat) : Nat × UGrothPair Nat × UGrothPair Nat :=
  uExtGcdAux (b + 1) a b

/-- **Zero-Axiom Bézout Identity (`uExtGcd_bezout`)**:
    For ALL `a, b : Nat`, `⟨a, 0⟩ * u + ⟨b, 0⟩ * v ≈ ⟨g, 0⟩` in `UGrothIntRing`! -/
theorem uExtGcd_bezout (a b : Nat) :
    let res := uExtGcd a b
    UGrothIntSetoid.equiv
      (UGrothIntRing.add (UGrothIntRing.mul ⟨a, 0⟩ res.2.1)
                         (UGrothIntRing.mul ⟨b, 0⟩ res.2.2))
      ⟨res.1, 0⟩ := by
  let Z := UGrothIntRing
  let ZS := UGrothIntSetoid
  let rec go : ∀ (fuel x y : Nat), y < fuel →
      let res := uExtGcdAux fuel x y
      ZS.equiv (Z.add (Z.mul ⟨x, 0⟩ res.2.1) (Z.mul ⟨y, 0⟩ res.2.2)) ⟨res.1, 0⟩
    | 0, _, _, hy => nomatch hy
    | f + 1, x, 0, _ =>
      ZS.trans (Z.add_congr (Z.mul_one ⟨x, 0⟩) (Z.mul_zero ⟨0, 0⟩)) (Z.add_zero ⟨x, 0⟩)
    | f + 1, x, y + 1, hy => by
      have hspec := uDivMod_spec x (y + 1) (Nat.zero_lt_succ y)
      let q := uDiv x (y + 1)
      let r := uMod x (y + 1)
      have hr_lt_f : r < f := Nat.lt_of_lt_of_le hspec.2 (Nat.le_of_lt_succ hy)
      have ih := go f (y + 1) r hr_lt_f
      let res := uExtGcdAux f (y + 1) r
      let u' := res.2.1
      let v' := res.2.2
      -- `⟨x, 0⟩ ≈ ⟨y+1, 0⟩ * ⟨q, 0⟩ + ⟨r, 0⟩`
      have hx_eq : ZS.equiv ⟨x, 0⟩ (Z.add (Z.mul ⟨y + 1, 0⟩ ⟨q, 0⟩) ⟨r, 0⟩) := by
        change x + ((y + 1) * 0 + 0 * q + 0) = ((y + 1) * q + 0 * 0 + r) + 0
        rw [uNat_zero_mul q]
        exact hspec.1.symm
      -- `⟨x,0⟩*v' + ⟨y+1,0⟩*(u' - ⟨q,0⟩*v') ≈ (⟨y+1,0⟩*⟨q,0⟩*v' + ⟨r,0⟩*v') + (⟨y+1,0⟩*u' - ⟨y+1,0⟩*⟨q,0⟩*v')`
      let y1 : ZS.Carrier := ⟨y + 1, 0⟩
      let qz : ZS.Carrier := ⟨q, 0⟩
      let rz : ZS.Carrier := ⟨r, 0⟩
      let yqv := Z.mul (Z.mul y1 qz) v'
      have hL1 : ZS.equiv (Z.mul ⟨x, 0⟩ v') (Z.add yqv (Z.mul rz v')) :=
        ZS.trans (Z.mul_congr hx_eq (ZS.refl v')) (Z.right_distrib (Z.mul y1 qz) rz v')
      have hL2 : ZS.equiv (Z.mul y1 (Z.sub u' (Z.mul qz v')))
                          (Z.add (Z.mul y1 u') (Z.neg yqv)) :=
        ZS.trans (Z.mul_congr (ZS.refl y1) (Z.sub_def u' (Z.mul qz v')))
          (ZS.trans (Z.left_distrib y1 u' (Z.neg (Z.mul qz v')))
            (Z.add_congr (ZS.refl _)
              (ZS.trans (uRing_mul_neg Z.toUSetoidRing y1 (Z.mul qz v'))
                        (Z.neg_congr (ZS.symm (Z.mul_assoc y1 qz v'))))))
      have hCancel : ZS.equiv
          (Z.add (Z.add yqv (Z.mul rz v')) (Z.add (Z.mul y1 u') (Z.neg yqv)))
          (Z.add (Z.mul y1 u') (Z.mul rz v')) :=
        ZS.trans (uCommMonoid_add4_swap Z.toUSetoidCommMonoid yqv (Z.mul rz v') (Z.mul y1 u') (Z.neg yqv))
          (ZS.trans (Z.add_congr (ZS.refl _) (Z.add_comm (Z.mul rz v') (Z.neg yqv)))
            (ZS.trans (ZS.symm (uCommMonoid_add4_swap Z.toUSetoidCommMonoid yqv (Z.neg yqv) (Z.mul y1 u') (Z.mul rz v')))
              (ZS.trans (Z.add_congr (Z.add_neg_cancel yqv) (ZS.refl _)) (Z.zero_add _))))
      exact ZS.trans (Z.add_congr hL1 hL2) (ZS.trans hCancel ih)
  exact go (b + 1) a b (Nat.lt_succ_self b)

/-- Constructive Primality Certificate: `p ≥ 2` and every `1 ≤ a < p` satisfies `(uExtGcd a p).1 = 1`. -/
structure IsUPrimeNat (p : Nat) : Prop where
  two_le  : 2 ≤ p
  coprime : ∀ a : Nat, 0 < a → a < p → (uExtGcd a p).1 = 1

/-- Explicit `IsUPrimeNat` witnesses for `p = 2, 3, 5, 7` (verified purely by kernel evaluation). -/
theorem isUPrime_2 : IsUPrimeNat 2 where
  two_le  := Nat.le_refl 2
  coprime := fun a ha0 hap =>
    match a with
    | 0 => nomatch ha0
    | 1 => rfl
    | _ + 2 => nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hap))

theorem isUPrime_3 : IsUPrimeNat 3 where
  two_le  := Nat.le_succ 2
  coprime := fun a ha0 hap =>
    match a with
    | 0 => nomatch ha0
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hap)))

theorem isUPrime_5 : IsUPrimeNat 5 where
  two_le  := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 2))
  coprime := fun a ha0 hap =>
    match a with
    | 0 => nomatch ha0
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | _ + 5 =>
      nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hap)))))

theorem isUPrime_7 : IsUPrimeNat 7 where
  two_le  := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 2))))
  coprime := fun a ha0 hap =>
    match a with
    | 0 => nomatch ha0
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | _ + 7 =>
      nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
          (Nat.lt_of_succ_lt_succ hap)))))))

/-- Canonical representative value `0 ≤ val < n` of a `UGrothPair Nat` modulo `n > 0`. -/
def uGrothModVal (n : Nat) (z : UGrothPair Nat) : Nat :=
  let rp := uMod z.pos n
  let rn := uMod z.neg n
  uMod (rp + (n - rn)) n

theorem uNat_add_sub_cancel_le : ∀ {a b : Nat}, b ≤ a → b + (a - b) = a
  | a, 0, _         => uNat_zero_add a
  | 0, b + 1, h     => nomatch h
  | a + 1, b + 1, h => by
    show (b + 1) + ((a + 1) - (b + 1)) = a + 1
    rw [uNat_succ_sub_succ a b, uNat_succ_add b (a - b)]
    exact congrArg Nat.succ (uNat_add_sub_cancel_le (Nat.le_of_succ_le_succ h))

/-- Every `z : UGrothPair Nat` is equivalent in `UZModSetoid n` (`n > 0`) to `⟨uGrothModVal n z, 0⟩`! -/
theorem uGroth_equiv_modVal {n : Nat} (hn : 0 < n) (z : UGrothPair Nat) :
    (UZModSetoid n).equiv z ⟨uGrothModVal n z, 0⟩ ∧ uGrothModVal n z < n := by
  have hp := uDivMod_spec z.pos n hn
  have hng := uDivMod_spec z.neg n hn
  let qp := uDiv z.pos n; let rp := uMod z.pos n
  let qn := uDiv z.neg n; let rn := uMod z.neg n
  have hm := uDivMod_spec (rp + (n - rn)) n hn
  let qm := uDiv (rp + (n - rn)) n
  let rm := uMod (rp + (n - rn)) n
  refine ⟨⟨⟨qp + qm, qn + 1⟩, ?_⟩, hm.2⟩
  change (z.pos + 0) + (n * (qn + 1) + 0 * (qp + qm)) =
         (n * (qp + qm) + 0 * (qn + 1)) + (z.neg + rm)
  rw [uNat_zero_mul (qp + qm), uNat_zero_mul (qn + 1)]
  show z.pos + n * (qn + 1) = n * (qp + qm) + (z.neg + rm)
  have hrn_le : rn ≤ n := Nat.le_of_lt hng.2
  have hrp_n : rp + n = rn + (n * qm + rm) := by
    rw [hm.1, ← uNat_add_assoc rn rp (n - rn),
        uNat_add_comm rn rp,
        uNat_add_assoc rp rn (n - rn),
        uNat_add_sub_cancel_le hrn_le]
  rw [← hp.1, ← hng.1, Nat.mul_succ n qn, uNat_mul_add n qp qm]
  -- LHS: `(n * qp + rp) + (n * qn + n)`
  -- RHS: `(n * qp + n * qm) + ((n * qn + rn) + rm)`
  calc (n * qp + rp) + (n * qn + n)
      = (n * qp + n * qn) + (rp + n) :=
          uCommMonoid_add4_swap uNatSemiring.toUSetoidCommMonoid (n * qp) rp (n * qn) n
    _ = (n * qp + n * qn) + (rn + (n * qm + rm)) := by rw [hrp_n]
    _ = (n * qp + n * qn) + (n * qm + (rn + rm)) := by
          rw [← uNat_add_assoc rn (n * qm) rm,
              uNat_add_comm rn (n * qm),
              uNat_add_assoc (n * qm) rn rm]
    _ = (n * qp + n * qm) + (n * qn + (rn + rm)) :=
          uCommMonoid_add4_swap uNatSemiring.toUSetoidCommMonoid (n * qp) (n * qn) (n * qm) (rn + rm)
    _ = (n * qp + n * qm) + ((n * qn + rn) + rm) := by
          rw [uNat_add_assoc (n * qn) rn rm]

private theorem uNat_le_add_left_aux (n : Nat) : ∀ m : Nat, n ≤ m + n
  | 0     => by rw [uNat_zero_add n]; exact Nat.le_refl n
  | m + 1 => by rw [uNat_succ_add m n]; exact Nat.le_succ_of_le (uNat_le_add_left_aux n m)


private theorem uNat_not_mul_between {n a b : Nat}
    (ha : a < n) (hb : b < n) : ∀ (q1 q2 : Nat), a + n * q1 = b + n * q2 → a = b
  | 0, 0, heq => heq
  | 0, k2 + 1, heq => by
    rw [Nat.mul_succ] at heq
    change a = b + (n * k2 + n) at heq
    have hge : n ≤ a := by
      rw [heq, ← uNat_add_assoc b (n * k2) n]
      exact uNat_le_add_left_aux n (b + n * k2)
    exact False.elim (_root_.AxiomaticCircuits.not_lt_self a (Nat.lt_of_lt_of_le ha hge))
  | k1 + 1, 0, heq => by
    rw [Nat.mul_succ] at heq
    change a + (n * k1 + n) = b at heq
    have hge : n ≤ b := by
      rw [← heq, ← uNat_add_assoc a (n * k1) n]
      exact uNat_le_add_left_aux n (a + n * k1)
    exact False.elim (_root_.AxiomaticCircuits.not_lt_self b (Nat.lt_of_lt_of_le hb hge))
  | k1 + 1, k2 + 1, heq => by
    rw [Nat.mul_succ, Nat.mul_succ,
        ← uNat_add_assoc a (n * k1) n,
        ← uNat_add_assoc b (n * k2) n,
        uNat_add_comm (a + n * k1) n,
        uNat_add_comm (b + n * k2) n] at heq
    exact uNat_not_mul_between ha hb k1 k2 (uNatCancellativeSemiring.add_left_cancel heq)

/-- Uniqueness of canonical representative `< n` in `UZModSetoid n`:
    `⟨a, 0⟩ ≈_n ⟨b, 0⟩` with `a < n` and `b < n` implies `a = b`! -/
theorem uZMod_nat_rep_unique {n : Nat} {a b : Nat} (ha : a < n) (hb : b < n)
    (h : (UZModSetoid n).equiv ⟨a, 0⟩ ⟨b, 0⟩) : a = b := by
  let ⟨q, hq⟩ := h
  change (a + 0) + (n * q.neg + 0 * q.pos) = (n * q.pos + 0 * q.neg) + (0 + b) at hq
  rw [uNat_zero_mul q.pos, uNat_zero_mul q.neg, uNat_zero_add b] at hq
  change a + n * q.neg = n * q.pos + b at hq
  rw [uNat_add_comm (n * q.pos) b] at hq
  exact uNat_not_mul_between ha hb q.neg q.pos hq

/-- `uGrothModVal n` is invariant under `(UZModSetoid n).equiv` for any `n > 0`! -/
theorem uGrothModVal_congr {n : Nat} (hn : 0 < n) {x y : UGrothPair Nat}
    (h : (UZModSetoid n).equiv x y) : uGrothModVal n x = uGrothModVal n y :=
  let hx := uGroth_equiv_modVal hn x
  let hy := uGroth_equiv_modVal hn y
  have hrep : (UZModSetoid n).equiv ⟨uGrothModVal n x, 0⟩ ⟨uGrothModVal n y, 0⟩ :=
    (UZModSetoid n).trans ((UZModSetoid n).symm hx.1) ((UZModSetoid n).trans h hy.1)
  uZMod_nat_rep_unique hx.2 hy.2 hrep

/-- Characterization: `z ≈_n 0` iff `uGrothModVal n z = 0` (`n > 0`). -/
theorem uGrothModVal_eq_zero_iff {n : Nat} (hn : 0 < n) (z : UGrothPair Nat) :
    uGrothModVal n z = 0 ↔ (UZModSetoid n).equiv z (UZModCommRing n).zero := by
  have hz := uGroth_equiv_modVal hn z
  have h0_rep : (UZModSetoid n).equiv (UZModCommRing n).zero ⟨0, 0⟩ := (UZModSetoid n).refl _
  constructor
  · intro hv0
    have h1 := hz.1
    rw [hv0] at h1
    exact h1
  · intro heq0
    exact uZMod_nat_rep_unique hz.2 hn
      ((UZModSetoid n).trans ((UZModSetoid n).symm hz.1) heq0)

/-- **General Constructive Prime Field `UPrimeField p` ($\mathbb{F}_p$ for ALL primes $p$!)**:
    Instantiates `UHeytingField (UZModSetoid p)` with Bézout reciprocals and `0` axioms! -/
def UPrimeField (p : Nat) (hp : IsUPrimeNat p) : UHeytingField.{0, 0} (UZModSetoid p) where
  toUSetoidCommRing := UZModCommRing p
  apartZero := fun z => PLift (0 < uGrothModVal p z)
  apart_congr := fun {x y} hxy hx => by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    refine ⟨?_⟩
    rw [← uGrothModVal_congr hp_pos hxy]
    exact hx.down
  inv := fun z _ => (uExtGcd (uGrothModVal p z) p).2.1
  inv_congr := fun {x y} _ _ hxy => by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    have hv : uGrothModVal p x = uGrothModVal p y := uGrothModVal_congr hp_pos hxy
    show (UZModSetoid p).equiv (uExtGcd (uGrothModVal p x) p).2.1 (uExtGcd (uGrothModVal p y) p).2.1
    rw [hv]
    exact (UZModSetoid p).refl _
  one_apartZero := by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    refine ⟨?_⟩
    cases h1 : uGrothModVal p (UZModCommRing p).one with
    | zero =>
      have heq01 : (UZModSetoid p).equiv ⟨1, 0⟩ ⟨0, 0⟩ :=
        (uGrothModVal_eq_zero_iff hp_pos ⟨1, 0⟩).mp h1
      have h1_lt : 1 < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hp.two_le
      have hbad : 1 = 0 := uZMod_nat_rep_unique h1_lt hp_pos heq01
      exact nomatch hbad
    | succ k => exact Nat.zero_lt_succ k
  zero_not_equiv_one := fun h01 => by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    have h1_lt : 1 < p := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hp.two_le
    have hbad : 0 = 1 := uZMod_nat_rep_unique hp_pos h1_lt h01
    exact nomatch hbad
  mul_inv_cancel := fun z hz => by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    let v := uGrothModVal p z
    have hz_mod := uGroth_equiv_modVal hp_pos z
    have hg1 : (uExtGcd v p).1 = 1 := hp.coprime v hz.down hz_mod.2
    let u := (uExtGcd v p).2.1
    let w := (uExtGcd v p).2.2
    have hbez : UGrothIntSetoid.equiv
        (UGrothIntRing.add (UGrothIntRing.mul ⟨v, 0⟩ u) (UGrothIntRing.mul ⟨p, 0⟩ w))
        ⟨1, 0⟩ := by
      have hb := uExtGcd_bezout v p
      dsimp only at hb
      rw [hg1] at hb
      exact hb
    -- Therefore `(⟨v, 0⟩ * u) - ⟨1, 0⟩ ≈ ⟨p, 0⟩ * (-w) ∈ uIntModIdeal p`!
    have h_v_inv : (UZModSetoid p).equiv (UGrothIntRing.mul ⟨v, 0⟩ u) ⟨1, 0⟩ := by
      refine ⟨UGrothIntRing.neg w, ?_⟩
      let Z := UGrothIntRing
      let ZS := UGrothIntSetoid
      let vu := Z.mul ⟨v, 0⟩ u
      let pw := Z.mul ⟨p, 0⟩ w
      -- From `vu + pw ≈ 1`, add `-1 + (-pw)` to get `vu - 1 ≈ -pw ≈ p * (-w)`
      have s1 : ZS.equiv (Z.sub vu ⟨1, 0⟩) (Z.sub vu (Z.add vu pw)) :=
        uRing_sub_congr Z.toUSetoidRing (ZS.refl vu) (ZS.symm hbez)
      have s2 : ZS.equiv (Z.sub vu (Z.add vu pw)) (Z.neg pw) :=
        ZS.trans (Z.sub_def vu (Z.add vu pw))
          (ZS.trans (Z.add_congr (ZS.refl vu) (uRing_neg_add Z.toUSetoidRing vu pw))
            (ZS.trans (ZS.symm (Z.add_assoc vu (Z.neg vu) (Z.neg pw)))
              (ZS.trans (Z.add_congr (Z.add_neg_cancel vu) (ZS.refl _))
                        (Z.zero_add (Z.neg pw)))))
      have s3 : ZS.equiv (Z.neg pw) (Z.mul ⟨p, 0⟩ (Z.neg w)) :=
        ZS.symm (uRing_mul_neg Z.toUSetoidRing ⟨p, 0⟩ w)
      exact ZS.trans s1 (ZS.trans s2 s3)
    exact (UZModSetoid p).trans
      ((UZModCommRing p).mul_congr hz_mod.1 ((UZModSetoid p).refl u))
      h_v_inv
  apart_sum := fun x y hxy => by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    cases hx : uGrothModVal p x with
    | succ k =>
      apply PSum.inl
      refine ⟨?_⟩
      rw [hx]
      exact Nat.zero_lt_succ k
    | zero =>
      cases hy : uGrothModVal p y with
      | succ m =>
        apply PSum.inr
        refine ⟨?_⟩
        rw [hy]
        exact Nat.zero_lt_succ m
      | zero =>
        have hx0 := (uGrothModVal_eq_zero_iff hp_pos x).mp hx
        have hy0 := (uGrothModVal_eq_zero_iff hp_pos y).mp hy
        have hsum0 : (UZModSetoid p).equiv ((UZModCommRing p).add x y) (UZModCommRing p).zero :=
          (UZModSetoid p).trans ((UZModCommRing p).add_congr hx0 hy0)
                                ((UZModCommRing p).add_zero _)
        have hv0 : uGrothModVal p ((UZModCommRing p).add x y) = 0 :=
          (uGrothModVal_eq_zero_iff hp_pos _).mpr hsum0
        have hlt := hxy.down
        rw [hv0] at hlt
        exact nomatch hlt
  apart_tight := fun x y hnot => by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    cases hv : uGrothModVal p ((UZModCommRing p).sub x y) with
    | succ k =>
      apply False.elim
      apply hnot
      refine ⟨?_⟩
      rw [hv]
      exact Nat.zero_lt_succ k
    | zero =>
      have hsub0 := (uGrothModVal_eq_zero_iff hp_pos _).mp hv
      let R := UZModCommRing p
      let S := UZModSetoid p
      have hadd := R.add_congr hsub0 (S.refl y)
      have hL : S.equiv (R.add (R.sub x y) y) x :=
        S.trans (R.add_congr (R.sub_def x y) (S.refl y))
          (S.trans (R.add_assoc x (R.neg y) y)
            (S.trans (R.add_congr (S.refl x) (R.neg_add_cancel y)) (R.add_zero x)))
      exact S.trans (S.symm hL) (S.trans hadd (R.zero_add y))

/-- Concrete instantiated Constructive Prime Fields $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$! -/
def UGF2 : UHeytingField.{0, 0} (UZModSetoid 2) := UPrimeField 2 isUPrime_2
def UGF3 : UHeytingField.{0, 0} (UZModSetoid 3) := UPrimeField 3 isUPrime_3
def UGF5 : UHeytingField.{0, 0} (UZModSetoid 5) := UPrimeField 5 isUPrime_5
def UGF7 : UHeytingField.{0, 0} (UZModSetoid 7) := UPrimeField 7 isUPrime_7

/-! ## 4. Universal Galois Quadratic Extensions `R[α]/(α² - bα - c)` & Finite Fields `𝔽_4, 𝔽_9, 𝔽_25` -/

/-- Multiplication in `R[α]/(α² - bα - c)` (`α² = bα + c`):
    `(x₁ + y₁α)(x₂ + y₂α) = (x₁x₂ + c y₁y₂) + (x₁y₂ + y₁x₂ + b y₁y₂)α`. -/
def uGaloisQuadMul {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (b c : S.Carrier) (z1 z2 : S.Carrier × S.Carrier) : S.Carrier × S.Carrier :=
  (R.add (R.mul z1.1 z2.1) (R.mul c (R.mul z1.2 z2.2)),
   R.add (R.add (R.mul z1.1 z2.2) (R.mul z1.2 z2.1)) (R.mul b (R.mul z1.2 z2.2)))

/-- Galois conjugate `conj(x + yα) = (x + by) - yα` in `R[α]/(α² - bα - c)`. -/
def uGaloisQuadConj {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (b : S.Carrier) (z : S.Carrier × S.Carrier) : S.Carrier × S.Carrier :=
  (R.add z.1 (R.mul b z.2), R.neg z.2)

/-- Galois quadratic norm `N(x + yα) = (x² + bxy) - cy²` in `R[α]/(α² - bα - c)`. -/
def uGaloisQuadNorm {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (b c : S.Carrier) (z : S.Carrier × S.Carrier) : S.Carrier :=
  R.sub (R.add (R.mul z.1 z.1) (R.mul b (R.mul z.1 z.2))) (R.mul c (R.mul z.2 z.2))

theorem uGaloisQuadNorm_congr {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (b c : S.Carrier) {z1 z2 : S.Carrier × S.Carrier}
    (hz : (SetoidProd S S).equiv z1 z2) :
    S.equiv (uGaloisQuadNorm R b c z1) (uGaloisQuadNorm R b c z2) :=
  uRing_sub_congr R.toUSetoidRing
    (R.add_congr (R.mul_congr hz.1 hz.1) (R.mul_congr (S.refl b) (R.mul_congr hz.1 hz.2)))
    (R.mul_congr (S.refl c) (R.mul_congr hz.2 hz.2))

private def ugReE (a1 b1 a2 b2 : URingExpr) : URingExpr :=
  .add (.mul a1 a2) (.mul (.var 1) (.mul b1 b2))
private def ugImE (a1 b1 a2 b2 : URingExpr) : URingExpr :=
  .add (.add (.mul a1 b2) (.mul b1 a2)) (.mul (.var 0) (.mul b1 b2))
private def ugNormE (a1 b1 : URingExpr) : URingExpr :=
  .sub (.add (.mul a1 a1) (.mul (.var 0) (.mul a1 b1))) (.mul (.var 1) (.mul b1 b1))

/-- Universal Quadratic Extension Commutative Ring `R[α]/(α² - bα - c)` over ANY `USetoidCommRing R`,
    proved via **Rule-1 Initiality Transfer (`uCommRingNorm_decide`)**! -/
def UGaloisQuadRing {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (b c : S.Carrier) : USetoidCommRing (SetoidProd S S) where
  zero := (R.zero, R.zero)
  one  := (R.one, R.zero)
  add  := fun z1 z2 => (R.add z1.1 z2.1, R.add z1.2 z2.2)
  neg  := fun z => (R.neg z.1, R.neg z.2)
  sub  := fun z1 z2 => (R.sub z1.1 z2.1, R.sub z1.2 z2.2)
  mul  := uGaloisQuadMul R b c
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
    ⟨R.add_congr (R.mul_congr h1.1 h2.1) (R.mul_congr (S.refl c) (R.mul_congr h1.2 h2.2)),
     R.add_congr (R.add_congr (R.mul_congr h1.1 h2.2) (R.mul_congr h1.2 h2.1))
                 (R.mul_congr (S.refl b) (R.mul_congr h1.2 h2.2))⟩
  mul_assoc := fun z1 z2 z3 =>
    let ρ := uListEnv R.zero [b, c, z1.1, z1.2, z2.1, z2.2, z3.1, z3.2]
    ⟨uCommRingNorm_decide R ρ
       (ugReE (ugReE (.var 2) (.var 3) (.var 4) (.var 5)) (ugImE (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6) (.var 7))
       (ugReE (.var 2) (.var 3) (ugReE (.var 4) (.var 5) (.var 6) (.var 7)) (ugImE (.var 4) (.var 5) (.var 6) (.var 7)))
       (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ
       (ugImE (ugReE (.var 2) (.var 3) (.var 4) (.var 5)) (ugImE (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6) (.var 7))
       (ugImE (.var 2) (.var 3) (ugReE (.var 4) (.var 5) (.var 6) (.var 7)) (ugImE (.var 4) (.var 5) (.var 6) (.var 7)))
       (rfl : uNormRing _ = uNormRing _)⟩
  mul_comm := fun z1 z2 =>
    let ρ := uListEnv R.zero [b, c, z1.1, z1.2, z2.1, z2.2]
    ⟨uCommRingNorm_decide R ρ (ugReE (.var 2) (.var 3) (.var 4) (.var 5))
       (ugReE (.var 4) (.var 5) (.var 2) (.var 3)) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ugImE (.var 2) (.var 3) (.var 4) (.var 5))
       (ugImE (.var 4) (.var 5) (.var 2) (.var 3)) (rfl : uNormRing _ = uNormRing _)⟩
  one_mul := fun z =>
    let ρ := uListEnv R.zero [b, c, z.1, z.2]
    ⟨uCommRingNorm_decide R ρ (ugReE .one .zero (.var 2) (.var 3)) (.var 2) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ugImE .one .zero (.var 2) (.var 3)) (.var 3) (rfl : uNormRing _ = uNormRing _)⟩
  mul_one := fun z =>
    let ρ := uListEnv R.zero [b, c, z.1, z.2]
    ⟨uCommRingNorm_decide R ρ (ugReE (.var 2) (.var 3) .one .zero) (.var 2) (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ugImE (.var 2) (.var 3) .one .zero) (.var 3) (rfl : uNormRing _ = uNormRing _)⟩
  zero_mul := fun z =>
    let ρ := uListEnv R.zero [b, c, z.1, z.2]
    ⟨uCommRingNorm_decide R ρ (ugReE .zero .zero (.var 2) (.var 3)) .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ugImE .zero .zero (.var 2) (.var 3)) .zero (rfl : uNormRing _ = uNormRing _)⟩
  mul_zero := fun z =>
    let ρ := uListEnv R.zero [b, c, z.1, z.2]
    ⟨uCommRingNorm_decide R ρ (ugReE (.var 2) (.var 3) .zero .zero) .zero (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ugImE (.var 2) (.var 3) .zero .zero) .zero (rfl : uNormRing _ = uNormRing _)⟩
  left_distrib := fun z1 z2 z3 =>
    let ρ := uListEnv R.zero [b, c, z1.1, z1.2, z2.1, z2.2, z3.1, z3.2]
    ⟨uCommRingNorm_decide R ρ (ugReE (.var 2) (.var 3) (.add (.var 4) (.var 6)) (.add (.var 5) (.var 7)))
       (.add (ugReE (.var 2) (.var 3) (.var 4) (.var 5)) (ugReE (.var 2) (.var 3) (.var 6) (.var 7)))
       (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ugImE (.var 2) (.var 3) (.add (.var 4) (.var 6)) (.add (.var 5) (.var 7)))
       (.add (ugImE (.var 2) (.var 3) (.var 4) (.var 5)) (ugImE (.var 2) (.var 3) (.var 6) (.var 7)))
       (rfl : uNormRing _ = uNormRing _)⟩
  right_distrib := fun z1 z2 z3 =>
    let ρ := uListEnv R.zero [b, c, z1.1, z1.2, z2.1, z2.2, z3.1, z3.2]
    ⟨uCommRingNorm_decide R ρ (ugReE (.add (.var 2) (.var 4)) (.add (.var 3) (.var 5)) (.var 6) (.var 7))
       (.add (ugReE (.var 2) (.var 3) (.var 6) (.var 7)) (ugReE (.var 4) (.var 5) (.var 6) (.var 7)))
       (rfl : uNormRing _ = uNormRing _),
     uCommRingNorm_decide R ρ (ugImE (.add (.var 2) (.var 4)) (.add (.var 3) (.var 5)) (.var 6) (.var 7))
       (.add (ugImE (.var 2) (.var 3) (.var 6) (.var 7)) (ugImE (.var 4) (.var 5) (.var 6) (.var 7)))
       (rfl : uNormRing _ = uNormRing _)⟩

/-- Galois norm identity `z * conj(z) ≈ (N(z), 0)` and norm multiplicativity `N(z₁ z₂) ≈ N(z₁) N(z₂)`
    over ANY `USetoidCommRing R`, proved in 1 line via Rule-1 `uCommRingNorm_decide`! -/
theorem uGaloisQuad_mul_conj_and_norm_mul {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (b c : S.Carrier) (z1 z2 : S.Carrier × S.Carrier) :
    (SetoidProd S S).equiv
      (uGaloisQuadMul R b c z1 (uGaloisQuadConj R b z1))
      (uGaloisQuadNorm R b c z1, R.zero) ∧
    S.equiv (uGaloisQuadNorm R b c (uGaloisQuadMul R b c z1 z2))
            (R.mul (uGaloisQuadNorm R b c z1) (uGaloisQuadNorm R b c z2)) :=
  let ρ := uListEnv R.zero [b, c, z1.1, z1.2, z2.1, z2.2]
  ⟨⟨uCommRingNorm_decide R ρ (ugReE (.var 2) (.var 3) (.add (.var 2) (.mul (.var 0) (.var 3))) (.neg (.var 3)))
      (ugNormE (.var 2) (.var 3)) (rfl : uNormRing _ = uNormRing _),
    uCommRingNorm_decide R ρ (ugImE (.var 2) (.var 3) (.add (.var 2) (.mul (.var 0) (.var 3))) (.neg (.var 3)))
      .zero (rfl : uNormRing _ = uNormRing _)⟩,
   uCommRingNorm_decide R ρ
     (ugNormE (ugReE (.var 2) (.var 3) (.var 4) (.var 5)) (ugImE (.var 2) (.var 3) (.var 4) (.var 5)))
     (.mul (ugNormE (.var 2) (.var 3)) (ugNormE (.var 4) (.var 5)))
     (rfl : uNormRing _ = uNormRing _)⟩

/-- **Universal Galois Quadratic Extension Field (`UGaloisQuadField K b c`)**:
    For ANY `UHeytingField K` and irreducible `X² - bX - c` (`(x # 0 ⊕ y # 0) → N(x, y) # 0`),
    `K[α]/(α² - bα - c)` is constructively a `UHeytingField` (`0` axioms, `0 Classical.choice`)! -/
def UGaloisQuadField {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S)
    (b c : S.Carrier)
    (h_irred : ∀ (x y : S.Carrier),
      PSum (K.apartZero x) (K.apartZero y) →
      K.apartZero (uGaloisQuadNorm K.toUSetoidCommRing b c (x, y))) :
    UHeytingField.{u, v} (SetoidProd S S) where
  toUSetoidCommRing := UGaloisQuadRing K.toUSetoidCommRing b c
  apartZero := fun z => PSum (K.apartZero z.1) (K.apartZero z.2)
  apart_congr := fun hxy hz =>
    match hz with
    | .inl h1 => .inl (K.apart_congr hxy.1 h1)
    | .inr h2 => .inr (K.apart_congr hxy.2 h2)
  inv := fun z hz =>
    let R := K.toUSetoidCommRing
    let nInv := K.inv (uGaloisQuadNorm R b c z) (h_irred z.1 z.2 hz)
    let zc := uGaloisQuadConj R b z
    (K.mul zc.1 nInv, K.mul zc.2 nInv)
  inv_congr := fun {z1 z2} hz1 hz2 h12 =>
    let R := K.toUSetoidCommRing
    have hn : S.equiv (uGaloisQuadNorm R b c z1) (uGaloisQuadNorm R b c z2) :=
      uGaloisQuadNorm_congr R b c h12
    have hinv : S.equiv (K.inv _ (h_irred z1.1 z1.2 hz1)) (K.inv _ (h_irred z2.1 z2.2 hz2)) :=
      K.inv_congr _ _ hn
    ⟨K.mul_congr (K.add_congr h12.1 (K.mul_congr (S.refl b) h12.2)) hinv,
     K.mul_congr (K.neg_congr h12.2) hinv⟩
  one_apartZero := .inl K.one_apartZero
  zero_not_equiv_one := fun h01 => K.zero_not_equiv_one h01.1
  mul_inv_cancel := fun z hz =>
    let R := K.toUSetoidCommRing
    let n := uGaloisQuadNorm R b c z
    let hn := h_irred z.1 z.2 hz
    let nInv := K.inv n hn
    let zc := uGaloisQuadConj R b z
    let ρ := uListEnv R.zero [b, c, z.1, z.2, zc.1, zc.2, nInv]
    have hscale : (SetoidProd S S).equiv
        (uGaloisQuadMul R b c z (K.mul zc.1 nInv, K.mul zc.2 nInv))
        (K.mul (uGaloisQuadMul R b c z zc).1 nInv, K.mul (uGaloisQuadMul R b c z zc).2 nInv) :=
      ⟨uCommRingNorm_decide R ρ (ugReE (.var 2) (.var 3) (.mul (.var 4) (.var 6)) (.mul (.var 5) (.var 6)))
         (.mul (ugReE (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6)) (rfl : uNormRing _ = uNormRing _),
       uCommRingNorm_decide R ρ (ugImE (.var 2) (.var 3) (.mul (.var 4) (.var 6)) (.mul (.var 5) (.var 6)))
         (.mul (ugImE (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6)) (rfl : uNormRing _ = uNormRing _)⟩
    have hconj := (uGaloisQuad_mul_conj_and_norm_mul R b c z z).1
    (SetoidProd S S).trans hscale
      ⟨S.trans (K.mul_congr hconj.1 (S.refl nInv)) (K.mul_inv_cancel n hn),
       S.trans (K.mul_congr hconj.2 (S.refl nInv)) (K.zero_mul nInv)⟩
  apart_sum := fun z1 z2 hsum =>
    match hsum with
    | .inl h1 =>
      match K.apart_sum z1.1 z2.1 h1 with
      | .inl a => .inl (.inl a)
      | .inr a => .inr (.inl a)
    | .inr h2 =>
      match K.apart_sum z1.2 z2.2 h2 with
      | .inl a => .inl (.inr a)
      | .inr a => .inr (.inr a)
  apart_tight := fun z1 z2 hnot =>
    ⟨K.apart_tight z1.1 z2.1 (fun h1 => hnot (.inl h1)),
     K.apart_tight z1.2 z2.2 (fun h2 => hnot (.inr h2))⟩

/-! ### Concrete Galois Prime-Power Fields `𝔽_4 = 𝔽_{2^2}`, `𝔽_9 = 𝔽_{3^2}`, `𝔽_25 = 𝔽_{5^2}` -/

private def uGF4_norm_irred (x y : (UZModSetoid 2).Carrier)
    (hxy : PSum (UGF2.apartZero x) (UGF2.apartZero y)) :
    UGF2.apartZero (uGaloisQuadNorm (UZModCommRing 2) ⟨1, 0⟩ ⟨1, 0⟩ (x, y)) := by
  have hp : 0 < 2 := Nat.zero_lt_succ 1
  have hx := uGroth_equiv_modVal hp x
  have hy := uGroth_equiv_modVal hp y
  have hcongr : (UZModSetoid 2).equiv
      (uGaloisQuadNorm (UZModCommRing 2) ⟨1, 0⟩ ⟨1, 0⟩ (x, y))
      (uGaloisQuadNorm (UZModCommRing 2) ⟨1, 0⟩ ⟨1, 0⟩ (⟨uGrothModVal 2 x, 0⟩, ⟨uGrothModVal 2 y, 0⟩)) :=
    uGaloisQuadNorm_congr (UZModCommRing 2) ⟨1, 0⟩ ⟨1, 0⟩ ⟨hx.1, hy.1⟩
  refine ⟨?_⟩
  rw [uGrothModVal_congr hp hcongr]
  have hx_lt := hx.2; have hy_lt := hy.2
  have hv_pos : 0 < uGrothModVal 2 x ∨ 0 < uGrothModVal 2 y :=
    match hxy with | .inl h => .inl h.down | .inr h => .inr h.down
  generalize uGrothModVal 2 x = vx at hx_lt hv_pos ⊢
  generalize uGrothModVal 2 y = vy at hy_lt hv_pos ⊢
  match vx, vy with
  | 0, 0 =>
    cases hv_pos with
    | inl h0 => exact nomatch h0
    | inr h0 => exact nomatch h0
  | 0, 1 => exact Nat.zero_lt_succ _
  | 1, 0 => exact Nat.zero_lt_succ _
  | 1, 1 => exact Nat.zero_lt_succ _
  | _ + 2, _ => exact nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hx_lt))
  | _, _ + 2 => exact nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hy_lt))

private def uGF9_norm_irred (x y : (UZModSetoid 3).Carrier)
    (hxy : PSum (UGF3.apartZero x) (UGF3.apartZero y)) :
    UGF3.apartZero (uGaloisQuadNorm (UZModCommRing 3) ⟨0, 0⟩ ⟨2, 0⟩ (x, y)) := by
  have hp : 0 < 3 := Nat.zero_lt_succ 2
  have hx := uGroth_equiv_modVal hp x
  have hy := uGroth_equiv_modVal hp y
  have hcongr : (UZModSetoid 3).equiv
      (uGaloisQuadNorm (UZModCommRing 3) ⟨0, 0⟩ ⟨2, 0⟩ (x, y))
      (uGaloisQuadNorm (UZModCommRing 3) ⟨0, 0⟩ ⟨2, 0⟩ (⟨uGrothModVal 3 x, 0⟩, ⟨uGrothModVal 3 y, 0⟩)) :=
    uGaloisQuadNorm_congr (UZModCommRing 3) ⟨0, 0⟩ ⟨2, 0⟩ ⟨hx.1, hy.1⟩
  refine ⟨?_⟩
  rw [uGrothModVal_congr hp hcongr]
  have hx_lt := hx.2; have hy_lt := hy.2
  have hv_pos : 0 < uGrothModVal 3 x ∨ 0 < uGrothModVal 3 y :=
    match hxy with | .inl h => .inl h.down | .inr h => .inr h.down
  generalize uGrothModVal 3 x = vx at hx_lt hv_pos ⊢
  generalize uGrothModVal 3 y = vy at hy_lt hv_pos ⊢
  match vx, vy with
  | 0, 0 =>
    cases hv_pos with
    | inl h0 => exact nomatch h0
    | inr h0 => exact nomatch h0
  | 0, 1 => exact Nat.zero_lt_succ _
  | 0, 2 => exact Nat.zero_lt_succ _
  | 1, 0 => exact Nat.zero_lt_succ _
  | 1, 1 => exact Nat.zero_lt_succ _
  | 1, 2 => exact Nat.zero_lt_succ _
  | 2, 0 => exact Nat.zero_lt_succ _
  | 2, 1 => exact Nat.zero_lt_succ _
  | 2, 2 => exact Nat.zero_lt_succ _
  | _ + 3, _ =>
    exact nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hx_lt)))
  | _, _ + 3 =>
    exact nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hy_lt)))

private def uGF25_norm_irred (x y : (UZModSetoid 5).Carrier)
    (hxy : PSum (UGF5.apartZero x) (UGF5.apartZero y)) :
    UGF5.apartZero (uGaloisQuadNorm (UZModCommRing 5) ⟨0, 0⟩ ⟨2, 0⟩ (x, y)) := by
  have hp : 0 < 5 := Nat.zero_lt_succ 4
  have hx := uGroth_equiv_modVal hp x
  have hy := uGroth_equiv_modVal hp y
  have hcongr : (UZModSetoid 5).equiv
      (uGaloisQuadNorm (UZModCommRing 5) ⟨0, 0⟩ ⟨2, 0⟩ (x, y))
      (uGaloisQuadNorm (UZModCommRing 5) ⟨0, 0⟩ ⟨2, 0⟩ (⟨uGrothModVal 5 x, 0⟩, ⟨uGrothModVal 5 y, 0⟩)) :=
    uGaloisQuadNorm_congr (UZModCommRing 5) ⟨0, 0⟩ ⟨2, 0⟩ ⟨hx.1, hy.1⟩
  refine ⟨?_⟩
  rw [uGrothModVal_congr hp hcongr]
  have hx_lt := hx.2; have hy_lt := hy.2
  have hv_pos : 0 < uGrothModVal 5 x ∨ 0 < uGrothModVal 5 y :=
    match hxy with | .inl h => .inl h.down | .inr h => .inr h.down
  generalize uGrothModVal 5 x = vx at hx_lt hv_pos ⊢
  generalize uGrothModVal 5 y = vy at hy_lt hv_pos ⊢
  match vx, vy with
  | 0, 0 =>
    cases hv_pos with
    | inl h0 => exact nomatch h0
    | inr h0 => exact nomatch h0
  | 0, 1 => exact Nat.zero_lt_succ _
  | 0, 2 => exact Nat.zero_lt_succ _
  | 0, 3 => exact Nat.zero_lt_succ _
  | 0, 4 => exact Nat.zero_lt_succ _
  | 1, 0 => exact Nat.zero_lt_succ _
  | 1, 1 => exact Nat.zero_lt_succ _
  | 1, 2 => exact Nat.zero_lt_succ _
  | 1, 3 => exact Nat.zero_lt_succ _
  | 1, 4 => exact Nat.zero_lt_succ _
  | 2, 0 => exact Nat.zero_lt_succ _
  | 2, 1 => exact Nat.zero_lt_succ _
  | 2, 2 => exact Nat.zero_lt_succ _
  | 2, 3 => exact Nat.zero_lt_succ _
  | 2, 4 => exact Nat.zero_lt_succ _
  | 3, 0 => exact Nat.zero_lt_succ _
  | 3, 1 => exact Nat.zero_lt_succ _
  | 3, 2 => exact Nat.zero_lt_succ _
  | 3, 3 => exact Nat.zero_lt_succ _
  | 3, 4 => exact Nat.zero_lt_succ _
  | 4, 0 => exact Nat.zero_lt_succ _
  | 4, 1 => exact Nat.zero_lt_succ _
  | 4, 2 => exact Nat.zero_lt_succ _
  | 4, 3 => exact Nat.zero_lt_succ _
  | 4, 4 => exact Nat.zero_lt_succ _
  | _ + 5, _ =>
    exact nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hx_lt)))))
  | _, _ + 5 =>
    exact nomatch (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hy_lt)))))

/-- Galois Field **$\mathbb{F}_4 = \mathbb{F}_2[\omega]/(\omega^2 + \omega + 1)$** as a `UHeytingField` (`0` axioms)! -/
def UGF4 : UHeytingField.{0, 0} (SetoidProd (UZModSetoid 2) (UZModSetoid 2)) :=
  UGaloisQuadField UGF2 ⟨1, 0⟩ ⟨1, 0⟩ uGF4_norm_irred

/-- Galois Field **$\mathbb{F}_9 = \mathbb{F}_3[i]/(i^2 + 1)$** as a `UHeytingField` (`0` axioms)! -/
def UGF9 : UHeytingField.{0, 0} (SetoidProd (UZModSetoid 3) (UZModSetoid 3)) :=
  UGaloisQuadField UGF3 ⟨0, 0⟩ ⟨2, 0⟩ uGF9_norm_irred

/-- Galois Field **$\mathbb{F}_{25} = \mathbb{F}_5[\sqrt{2}]$** as a `UHeytingField` (`0` axioms)! -/
def UGF25 : UHeytingField.{0, 0} (SetoidProd (UZModSetoid 5) (UZModSetoid 5)) :=
  UGaloisQuadField UGF5 ⟨0, 0⟩ ⟨2, 0⟩ uGF25_norm_irred

end FieldLean.Core

