import FieldLean.Core.Meta.TransferCalculus

set_option autoImplicit false

/-!
# FieldLean.Core.Theories.Lattice — Stratified Lattice of Partial-Horn Setoid Theories

Unifies discrete (`=`) and continuum/quotient (`≈`) algebraic systems under zero axioms (`0` `simp`):
- `USetoidCommMonoid` → `USetoidSemiring` (with `UIdempSemiring`) → `USetoidRing` (non-commutative)
  → `USetoidCommRing` → `USetoidLocalRing` & `UHeytingField` (`Type`-valued tight apartness `x # 0`)
  → `USetoidOrderedField` (cotransitive `lt` in `Type`, zero trichotomy / zero LPO)
  → `UCauchyCompleteField`, plus involutive `UStarAlgebra`.
- Includes universal finite sum `ufinSum`, inner product `udot`, canonical `unatCast` / `uintCast`,
  structure-preserving morphism categories (`USemiringHom`, `URingHom`, `UHeytingFieldHom`,
  `UOrderedFieldHom`), and explicit `TheoryInterp` forgetful embeddings across every tier.
-/

namespace FieldLean.Core

universe u v u1 u2 v1 v2

/-! ## 1. Setoid Commutative Monoid & Universal Finite Sums -/

/-- Additive commutative monoid over a `SetoidCarrier`. -/
structure USetoidCommMonoid (S : SetoidCarrier.{u}) : Type u where
  zero      : S.Carrier
  add       : S.Carrier → S.Carrier → S.Carrier
  add_congr : ∀ {x1 x2 y1 y2}, S.equiv x1 x2 → S.equiv y1 y2 → S.equiv (add x1 y1) (add x2 y2)
  add_assoc : ∀ x y z, S.equiv (add (add x y) z) (add x (add y z))
  add_comm  : ∀ x y, S.equiv (add x y) (add y x)
  zero_add  : ∀ x, S.equiv (add zero x) x
  add_zero  : ∀ x, S.equiv (add x zero) x

/-- Universal finite sum `∑_{i < n} f(i)` over any `USetoidCommMonoid`. -/
def ufinSum {S : SetoidCarrier.{u}} (M : USetoidCommMonoid S) :
    (n : Nat) → (Fin n → S.Carrier) → S.Carrier
  | 0, _     => M.zero
  | n + 1, f => M.add (ufinSum M n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

theorem ufinSum_congr {S : SetoidCarrier.{u}} (M : USetoidCommMonoid S) :
    ∀ {n : Nat} {f g : Fin n → S.Carrier},
      (∀ i : Fin n, S.equiv (f i) (g i)) → S.equiv (ufinSum M n f) (ufinSum M n g)
  | 0, _, _, _ => S.refl M.zero
  | n + 1, _, _, h =>
    M.add_congr
      (ufinSum_congr M (n := n) (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem ufinSum_const_zero {S : SetoidCarrier.{u}} (M : USetoidCommMonoid S) :
    ∀ (n : Nat), S.equiv (ufinSum M n (fun _ => M.zero)) M.zero
  | 0 => S.refl M.zero
  | n + 1 => S.trans (M.add_congr (ufinSum_const_zero M n) (S.refl M.zero)) (M.add_zero M.zero)

/-- Four-term inner swap `(a + b) + (c + d) ≈ (a + c) + (b + d)` in any `USetoidCommMonoid`. -/
theorem uCommMonoid_add4_swap {S : SetoidCarrier.{u}} (M : USetoidCommMonoid S)
    (a b c d : S.Carrier) :
    S.equiv (M.add (M.add a b) (M.add c d)) (M.add (M.add a c) (M.add b d)) :=
  have h1 := M.add_assoc a b (M.add c d)
  have h2 := S.symm (M.add_assoc b c d)
  have h3 := M.add_comm b c
  have h4 := M.add_assoc c b d
  have h5 := S.symm (M.add_assoc a c (M.add b d))
  S.trans h1
    (S.trans (M.add_congr (S.refl a)
      (S.trans h2 (S.trans (M.add_congr h3 (S.refl d)) h4))) h5)

theorem ufinSum_add {S : SetoidCarrier.{u}} (M : USetoidCommMonoid S) :
    ∀ (n : Nat) (f g : Fin n → S.Carrier),
      S.equiv (ufinSum M n (fun i => M.add (f i) (g i)))
              (M.add (ufinSum M n f) (ufinSum M n g))
  | 0, _, _ => S.symm (M.add_zero M.zero)
  | n + 1, f, g =>
    S.trans
      (M.add_congr
        (ufinSum_add M n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                         (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (S.refl _))
      (uCommMonoid_add4_swap M
        (ufinSum M n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (ufinSum M n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩)
        (g ⟨n, Nat.lt_succ_self n⟩))

/-- Universal Fubini double-sum interchange over ANY `USetoidCommMonoid`. -/
theorem ufinSum_swap {S : SetoidCarrier.{u}} (M : USetoidCommMonoid S) :
    ∀ (m n : Nat) (f : Fin m → Fin n → S.Carrier),
      S.equiv (ufinSum M m (fun i => ufinSum M n (fun j => f i j)))
              (ufinSum M n (fun j => ufinSum M m (fun i => f i j)))
  | 0, n, _ => S.symm (ufinSum_const_zero M n)
  | m + 1, n, f =>
    S.trans
      (M.add_congr
        (ufinSum_swap M m n (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
        (S.refl (ufinSum M n (fun j => f ⟨m, Nat.lt_succ_self m⟩ j))))
      (S.symm (ufinSum_add M n
        (fun j => ufinSum M m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
        (fun j => f ⟨m, Nat.lt_succ_self m⟩ j)))

/-! ## 2. Setoid Semiring, Idempotent Dioid & Semiring Homomorphisms -/

/-- Setoid Semiring (unifying `Bool`, `Tropical`, `ℕ`, polynomials, matrices, and all rings/fields). -/
structure USetoidSemiring (S : SetoidCarrier.{u}) extends USetoidCommMonoid S : Type u where
  one           : S.Carrier
  mul           : S.Carrier → S.Carrier → S.Carrier
  mul_congr     : ∀ {x1 x2 y1 y2}, S.equiv x1 x2 → S.equiv y1 y2 → S.equiv (mul x1 y1) (mul x2 y2)
  mul_assoc     : ∀ x y z, S.equiv (mul (mul x y) z) (mul x (mul y z))
  one_mul       : ∀ x, S.equiv (mul one x) x
  mul_one       : ∀ x, S.equiv (mul x one) x
  zero_mul      : ∀ x, S.equiv (mul zero x) zero
  mul_zero      : ∀ x, S.equiv (mul x zero) zero
  left_distrib  : ∀ x y z, S.equiv (mul x (add y z)) (add (mul x y) (mul x z))
  right_distrib : ∀ x y z, S.equiv (mul (add x y) z) (add (mul x z) (mul y z))

/-- Canonical `ℕ → S` cast into any `USetoidSemiring`. -/
def unatCast {S : SetoidCarrier.{u}} (R : USetoidSemiring S) : Nat → S.Carrier
  | 0     => R.zero
  | n + 1 => R.add (unatCast R n) R.one

theorem unatCast_add {S : SetoidCarrier.{u}} (R : USetoidSemiring S) (a : Nat) :
    ∀ b : Nat, S.equiv (unatCast R (a + b)) (R.add (unatCast R a) (unatCast R b))
  | 0 => S.symm (R.add_zero (unatCast R a))
  | b + 1 =>
    S.trans
      (R.add_congr (unatCast_add R a b) (S.refl R.one))
      (R.add_assoc (unatCast R a) (unatCast R b) R.one)

theorem unatCast_mul {S : SetoidCarrier.{u}} (R : USetoidSemiring S) (a : Nat) :
    ∀ b : Nat, S.equiv (unatCast R (a * b)) (R.mul (unatCast R a) (unatCast R b))
  | 0 => S.symm (R.mul_zero (unatCast R a))
  | b + 1 =>
    S.trans (unatCast_add R (a * b) a)
      (S.trans
        (R.add_congr (unatCast_mul R a b) (S.symm (R.mul_one (unatCast R a))))
        (S.symm (R.left_distrib (unatCast R a) (unatCast R b) R.one)))

theorem ufinSum_mul_left {S : SetoidCarrier.{u}} (R : USetoidSemiring S) (c : S.Carrier) :
    ∀ (n : Nat) (f : Fin n → S.Carrier),
      S.equiv (R.mul c (ufinSum R.toUSetoidCommMonoid n f))
              (ufinSum R.toUSetoidCommMonoid n (fun i => R.mul c (f i)))
  | 0, _ => R.mul_zero c
  | n + 1, f =>
    S.trans (R.left_distrib c _ _)
      (R.add_congr
        (ufinSum_mul_left R c n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (S.refl _))

theorem ufinSum_mul_right {S : SetoidCarrier.{u}} (R : USetoidSemiring S) (c : S.Carrier) :
    ∀ (n : Nat) (f : Fin n → S.Carrier),
      S.equiv (R.mul (ufinSum R.toUSetoidCommMonoid n f) c)
              (ufinSum R.toUSetoidCommMonoid n (fun i => R.mul (f i) c))
  | 0, _ => R.zero_mul c
  | n + 1, f =>
    S.trans (R.right_distrib _ _ c)
      (R.add_congr
        (ufinSum_mul_right R c n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (S.refl _))

/-- Idempotent Setoid Semiring (`a ⊕ a ≈ a`, Dioid base for `Bool`, `Tropical`, and Kleene reachability). -/
structure UIdempSemiring (S : SetoidCarrier.{u}) extends USetoidSemiring S : Type u where
  add_idem : ∀ x : S.Carrier, S.equiv (add x x) x

/-- Canonical Dioid natural order `x ≼ y ↔ x ⊕ y ≈ x` (in min-plus `min(x, y) = x ↔ x ≤ y`). -/
def uIdempLe {S : SetoidCarrier.{u}} (D : UIdempSemiring S) (x y : S.Carrier) : Prop :=
  S.equiv (D.add x y) x

theorem uIdempLe_preorder {S : SetoidCarrier.{u}} (D : UIdempSemiring S) :
    (∀ x, uIdempLe D x x) ∧
    (∀ {x y z}, uIdempLe D x y → uIdempLe D y z → uIdempLe D x z) ∧
    (∀ {x y}, uIdempLe D x y → uIdempLe D y x → S.equiv x y) := by
  refine ⟨D.add_idem, ?_, ?_⟩
  · intro x y z hxy hyz
    unfold uIdempLe at *
    exact S.trans
      (S.trans (D.add_congr (S.symm hxy) (S.refl z)) (D.add_assoc x y z))
      (S.trans (D.add_congr (S.refl x) hyz) hxy)
  · intro x y hxy hyx
    unfold uIdempLe at *
    exact S.trans (S.symm hxy) (S.trans (D.add_comm x y) hyx)

/-- Structure-preserving Semiring Homomorphism between `USetoidSemiring`s. -/
structure USemiringHom {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    (R1 : USetoidSemiring S1) (R2 : USetoidSemiring S2) : Type (max u1 u2) where
  map      : SetoidMap S1 S2
  map_zero : S2.equiv (map.toFun R1.zero) R2.zero
  map_one  : S2.equiv (map.toFun R1.one) R2.one
  map_add  : ∀ x y, S2.equiv (map.toFun (R1.add x y)) (R2.add (map.toFun x) (map.toFun y))
  map_mul  : ∀ x y, S2.equiv (map.toFun (R1.mul x y)) (R2.mul (map.toFun x) (map.toFun y))

namespace USemiringHom

def id {S : SetoidCarrier.{u}} (R : USetoidSemiring S) : USemiringHom R R where
  map      := SetoidMap.id S
  map_zero := S.refl R.zero
  map_one  := S.refl R.one
  map_add  := fun x y => S.refl (R.add x y)
  map_mul  := fun x y => S.refl (R.mul x y)

def comp {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}} {S3 : SetoidCarrier.{u}}
    {R1 : USetoidSemiring S1} {R2 : USetoidSemiring S2} {R3 : USetoidSemiring S3}
    (g : USemiringHom R2 R3) (f : USemiringHom R1 R2) : USemiringHom R1 R3 where
  map      := SetoidMap.comp g.map f.map
  map_zero := S3.trans (g.map.congr f.map_zero) g.map_zero
  map_one  := S3.trans (g.map.congr f.map_one) g.map_one
  map_add  := fun x y => S3.trans (g.map.congr (f.map_add x y)) (g.map_add _ _)
  map_mul  := fun x y => S3.trans (g.map.congr (f.map_mul x y)) (g.map_mul _ _)

theorem preserves_ufinSum {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    {R1 : USetoidSemiring S1} {R2 : USetoidSemiring S2}
    (φ : USemiringHom R1 R2) :
    ∀ (n : Nat) (f : Fin n → S1.Carrier),
      S2.equiv (φ.map.toFun (ufinSum R1.toUSetoidCommMonoid n f))
               (ufinSum R2.toUSetoidCommMonoid n (fun i => φ.map.toFun (f i)))
  | 0, _ => φ.map_zero
  | n + 1, f =>
    S2.trans (φ.map_add _ _)
      (R2.add_congr
        (preserves_ufinSum φ n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (S2.refl _))

theorem preserves_unatCast {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    {R1 : USetoidSemiring S1} {R2 : USetoidSemiring S2}
    (φ : USemiringHom R1 R2) :
    ∀ n : Nat, S2.equiv (φ.map.toFun (unatCast R1 n)) (unatCast R2 n)
  | 0 => φ.map_zero
  | n + 1 =>
    S2.trans (φ.map_add (unatCast R1 n) R1.one)
      (R2.add_congr (preserves_unatCast φ n) φ.map_one)

end USemiringHom

/-! ## 3. Setoid Ring (Non-Commutative) & Setoid Commutative Ring -/

/-- Possibly non-commutative Setoid Ring (matrices `Mat_n(R)`, Quaternions `ℍ(R)`, Clifford algebras). -/
structure USetoidRing (S : SetoidCarrier.{u}) extends USetoidSemiring S : Type u where
  neg            : S.Carrier → S.Carrier
  sub            : S.Carrier → S.Carrier → S.Carrier
  neg_congr      : ∀ {x y}, S.equiv x y → S.equiv (neg x) (neg y)
  sub_def        : ∀ x y, S.equiv (sub x y) (add x (neg y))
  neg_add_cancel : ∀ x, S.equiv (add (neg x) x) zero
  add_neg_cancel : ∀ x, S.equiv (add x (neg x)) zero

theorem uRing_sub_congr {S : SetoidCarrier.{u}} (R : USetoidRing S)
    {x1 x2 y1 y2 : S.Carrier} (hx : S.equiv x1 x2) (hy : S.equiv y1 y2) :
    S.equiv (R.sub x1 y1) (R.sub x2 y2) :=
  S.trans (R.sub_def x1 y1)
    (S.trans (R.add_congr hx (R.neg_congr hy)) (S.symm (R.sub_def x2 y2)))

theorem uRing_add_left_cancel {S : SetoidCarrier.{u}} (R : USetoidRing S)
    {a b c : S.Carrier} (h : S.equiv (R.add a b) (R.add a c)) :
    S.equiv b c :=
  have s1 : S.equiv b (R.add (R.add (R.neg a) a) b) :=
    S.trans (S.symm (R.zero_add b)) (R.add_congr (S.symm (R.neg_add_cancel a)) (S.refl b))
  have s2 : S.equiv (R.add (R.add (R.neg a) a) b) (R.add (R.neg a) (R.add a b)) :=
    R.add_assoc (R.neg a) a b
  have s3 : S.equiv (R.add (R.neg a) (R.add a b)) (R.add (R.neg a) (R.add a c)) :=
    R.add_congr (S.refl (R.neg a)) h
  have s4 : S.equiv (R.add (R.neg a) (R.add a c)) c :=
    S.trans (S.symm (R.add_assoc (R.neg a) a c))
      (S.trans (R.add_congr (R.neg_add_cancel a) (S.refl c)) (R.zero_add c))
  S.trans s1 (S.trans s2 (S.trans s3 s4))

theorem uRing_eq_neg_of_add_zero {S : SetoidCarrier.{u}} (R : USetoidRing S)
    {a b : S.Carrier} (h : S.equiv (R.add a b) R.zero) :
    S.equiv b (R.neg a) :=
  uRing_add_left_cancel R (S.trans h (S.symm (R.add_neg_cancel a)))

theorem uRing_neg_zero {S : SetoidCarrier.{u}} (R : USetoidRing S) :
    S.equiv (R.neg R.zero) R.zero :=
  S.symm (uRing_eq_neg_of_add_zero R (R.zero_add R.zero))

theorem uRing_neg_neg {S : SetoidCarrier.{u}} (R : USetoidRing S) (a : S.Carrier) :
    S.equiv (R.neg (R.neg a)) a :=
  S.symm (uRing_eq_neg_of_add_zero R (R.neg_add_cancel a))

theorem uRing_neg_add {S : SetoidCarrier.{u}} (R : USetoidRing S) (a b : S.Carrier) :
    S.equiv (R.neg (R.add a b)) (R.add (R.neg a) (R.neg b)) :=
  S.symm (uRing_eq_neg_of_add_zero R
    (S.trans
      (uCommMonoid_add4_swap R.toUSetoidCommMonoid a b (R.neg a) (R.neg b))
      (S.trans (R.add_congr (R.add_neg_cancel a) (R.add_neg_cancel b))
               (R.add_zero R.zero))))

theorem uRing_mul_neg {S : SetoidCarrier.{u}} (R : USetoidRing S) (a b : S.Carrier) :
    S.equiv (R.mul a (R.neg b)) (R.neg (R.mul a b)) :=
  uRing_eq_neg_of_add_zero R
    (S.trans (S.symm (R.left_distrib a b (R.neg b)))
      (S.trans (R.mul_congr (S.refl a) (R.add_neg_cancel b)) (R.mul_zero a)))

theorem uRing_neg_mul {S : SetoidCarrier.{u}} (R : USetoidRing S) (a b : S.Carrier) :
    S.equiv (R.mul (R.neg a) b) (R.neg (R.mul a b)) :=
  uRing_eq_neg_of_add_zero R
    (S.trans (S.symm (R.right_distrib a (R.neg a) b))
      (S.trans (R.mul_congr (R.add_neg_cancel a) (S.refl b)) (R.zero_mul b)))

theorem uRing_neg_mul_neg {S : SetoidCarrier.{u}} (R : USetoidRing S) (a b : S.Carrier) :
    S.equiv (R.mul (R.neg a) (R.neg b)) (R.mul a b) :=
  S.trans (uRing_neg_mul R a (R.neg b))
    (S.trans (R.neg_congr (uRing_mul_neg R a b)) (uRing_neg_neg R (R.mul a b)))

/-- Canonical `Int → S` cast into any `USetoidRing`. -/
def uintCast {S : SetoidCarrier.{u}} (R : USetoidRing S) : Int → S.Carrier
  | .ofNat n   => unatCast R.toUSetoidSemiring n
  | .negSucc n => R.neg (unatCast R.toUSetoidSemiring (n + 1))

/-- Commutative Setoid Ring (`ℤ`, `ZMod n`, `ℚ`, `ℝ_Cauchy`, `ℂ_Cauchy`, `ℚ_p`, `R[X]`, `WeilJet k R`). -/
structure USetoidCommRing (S : SetoidCarrier.{u}) extends USetoidRing S : Type u where
  mul_comm : ∀ x y, S.equiv (mul x y) (mul y x)

/-- Universal bilinear inner product `⟨u, v⟩ = ∑_i u_i * v_i` over any `USetoidCommRing`. -/
def udot {S : SetoidCarrier.{u}} (R : USetoidCommRing S) {n : Nat}
    (u v : Fin n → S.Carrier) : S.Carrier :=
  ufinSum R.toUSetoidCommMonoid n (fun i => R.mul (u i) (v i))

/-- Ring Homomorphism between `USetoidCommRing`s (automatically preserves `neg`, `sub`, `udot`). -/
abbrev URingHom {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    (R1 : USetoidCommRing S1) (R2 : USetoidCommRing S2) : Type (max u1 u2) :=
  USemiringHom R1.toUSetoidSemiring R2.toUSetoidSemiring

theorem uRingHom_map_neg {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    {R1 : USetoidCommRing S1} {R2 : USetoidCommRing S2}
    (φ : URingHom R1 R2) (x : S1.Carrier) :
    S2.equiv (φ.map.toFun (R1.neg x)) (R2.neg (φ.map.toFun x)) :=
  uRing_eq_neg_of_add_zero R2.toUSetoidRing
    (S2.trans (S2.symm (φ.map_add x (R1.neg x)))
      (S2.trans (φ.map.congr (R1.add_neg_cancel x)) φ.map_zero))

theorem uRingHom_map_sub {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    {R1 : USetoidCommRing S1} {R2 : USetoidCommRing S2}
    (φ : URingHom R1 R2) (x y : S1.Carrier) :
    S2.equiv (φ.map.toFun (R1.sub x y)) (R2.sub (φ.map.toFun x) (φ.map.toFun y)) :=
  S2.trans (φ.map.congr (R1.sub_def x y))
    (S2.trans (φ.map_add x (R1.neg y))
      (S2.trans (R2.add_congr (S2.refl _) (uRingHom_map_neg φ y))
        (S2.symm (R2.sub_def (φ.map.toFun x) (φ.map.toFun y)))))

theorem uRingHom_preserves_udot {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    {R1 : USetoidCommRing S1} {R2 : USetoidCommRing S2}
    (φ : URingHom R1 R2) {n : Nat} (u v : Fin n → S1.Carrier) :
    S2.equiv (φ.map.toFun (udot R1 u v))
             (udot R2 (fun i => φ.map.toFun (u i)) (fun i => φ.map.toFun (v i))) :=
  S2.trans (USemiringHom.preserves_ufinSum φ n (fun i => R1.mul (u i) (v i)))
    (ufinSum_congr R2.toUSetoidCommMonoid (fun i => φ.map_mul (u i) (v i)))

/-! ## 4. Constructive Local Ring & Heyting (Apartness) Field (`0 Classical.choice`) -/

/-- Constructive Setoid Local Ring with `Type`-valued unit witness (`IsUnitW`), unifying fields and
    infinitesimal Weil jet rings `J^k(K) = K[ε]/(ε^(k+1))`. -/
structure USetoidLocalRing (S : SetoidCarrier.{u}) extends USetoidCommRing S :
    Type (max u (v + 1)) where
  IsUnitW            : S.Carrier → Type v
  unit_congr         : ∀ {x y}, S.equiv x y → IsUnitW x → IsUnitW y
  invUnit            : (x : S.Carrier) → IsUnitW x → S.Carrier
  invUnit_congr      : ∀ {x y} (hx : IsUnitW x) (hy : IsUnitW y),
    S.equiv x y → S.equiv (invUnit x hx) (invUnit y hy)
  one_unit           : IsUnitW one
  zero_not_equiv_one : S.equiv zero one → False
  mul_invUnit        : ∀ x (hx : IsUnitW x), S.equiv (mul x (invUnit x hx)) one
  local_sum          : ∀ x y, IsUnitW (add x y) → PSum (IsUnitW x) (IsUnitW y)

/-- No unit `u` in a `USetoidLocalRing` can be `S.equiv`-equal to `zero`. -/
theorem uLocalRing_unit_not_equiv_zero {S : SetoidCarrier.{u}}
    (L : USetoidLocalRing.{u, v} S) {u : S.Carrier} (hu : L.IsUnitW u)
    (h0 : S.equiv u L.zero) : False :=
  have h1 : S.equiv (L.mul u (L.invUnit u hu)) L.zero :=
    S.trans (L.mul_congr h0 (S.refl _)) (L.zero_mul _)
  have h01 : S.equiv L.zero L.one :=
    S.trans (S.symm h1) (L.mul_invUnit u hu)
  L.zero_not_equiv_one h01

/-- Constructive Heyting / Apartness Field (`0 Classical.choice`), unifying discrete fields
    (`ℚ`, `𝔽_p`, `ℚ(√d)`) with continuum fields (`CauchyReal` `ℝ`, `Complex CauchyReal` `ℂ`, `ℚ_p`)! -/
structure UHeytingField (S : SetoidCarrier.{u}) extends USetoidCommRing S :
    Type (max u (v + 1)) where
  apartZero          : S.Carrier → Type v
  apart_congr        : ∀ {x y}, S.equiv x y → apartZero x → apartZero y
  inv                : (x : S.Carrier) → apartZero x → S.Carrier
  inv_congr          : ∀ {x y} (hx : apartZero x) (hy : apartZero y),
    S.equiv x y → S.equiv (inv x hx) (inv y hy)
  one_apartZero      : apartZero one
  zero_not_equiv_one : S.equiv zero one → False
  mul_inv_cancel     : ∀ x (hx : apartZero x), S.equiv (mul x (inv x hx)) one
  apart_sum          : ∀ x y, apartZero (add x y) → PSum (apartZero x) (apartZero y)
  apart_tight        : ∀ x y, (apartZero (sub x y) → False) → S.equiv x y

/-- Left inverse law `inv x * x ≈ 1` in any `UHeytingField`. -/
theorem uHeytingField_inv_mul_cancel {S : SetoidCarrier.{u}}
    (K : UHeytingField.{u, v} S) (x : S.Carrier) (hx : K.apartZero x) :
    S.equiv (K.mul (K.inv x hx) x) K.one :=
  S.trans (K.mul_comm (K.inv x hx) x) (K.mul_inv_cancel x hx)

/-- Extract reciprocal as a `PartialSetoidOp` directly from any `UHeytingField`. -/
def UHeytingField.invPartialOp {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S) :
    PartialSetoidOp.{u, u, v} S S where
  Dom        := K.apartZero
  eval       := K.inv
  eval_congr := K.inv_congr

/-- Every constructive `UHeytingField` is canonically a `USetoidLocalRing` (`IsUnitW := apartZero`)! -/
def UHeytingField.toLocalRing {S : SetoidCarrier.{u}} (K : UHeytingField.{u, v} S) :
    USetoidLocalRing.{u, v} S where
  toUSetoidCommRing  := K.toUSetoidCommRing
  IsUnitW            := K.apartZero
  unit_congr         := K.apart_congr
  invUnit            := K.inv
  invUnit_congr      := K.inv_congr
  one_unit           := K.one_apartZero
  zero_not_equiv_one := K.zero_not_equiv_one
  mul_invUnit        := K.mul_inv_cancel
  local_sum          := K.apart_sum

/-- Morphism of `UHeytingField`s transporting `Type`-valued apartness witnesses (`0 Classical.choice`). -/
structure UHeytingFieldHom {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    (K1 : UHeytingField.{u1, v1} S1) (K2 : UHeytingField.{u2, v2} S2) :
    Type (max u1 u2 v1 v2) where
  ringHom      : URingHom K1.toUSetoidCommRing K2.toUSetoidCommRing
  mapApartZero : ∀ {x : S1.Carrier}, K1.apartZero x → K2.apartZero (ringHom.map.toFun x)

/-- Every `UHeytingFieldHom` is strictly faithful (`f x ≈ f y → x ≈ y`) and preserves `inv`! -/
theorem uHeytingFieldHom_faithful_and_map_inv
    {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    {K1 : UHeytingField.{u1, v1} S1} {K2 : UHeytingField.{u2, v2} S2}
    (φ : UHeytingFieldHom K1 K2) :
    (∀ {x y : S1.Carrier}, S2.equiv (φ.ringHom.map.toFun x) (φ.ringHom.map.toFun y) → S1.equiv x y) ∧
    (∀ (x : S1.Carrier) (hx : K1.apartZero x),
      S2.equiv (φ.ringHom.map.toFun (K1.inv x hx))
               (K2.inv (φ.ringHom.map.toFun x) (φ.mapApartZero hx))) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply K1.apart_tight x y
    intro hap
    have hmap : K2.apartZero (φ.ringHom.map.toFun (K1.sub x y)) := φ.mapApartZero hap
    have hzero : S2.equiv (φ.ringHom.map.toFun (K1.sub x y)) K2.zero :=
      S2.trans (uRingHom_map_sub φ.ringHom x y)
        (S2.trans (uRing_sub_congr K2.toUSetoidRing hxy (S2.refl _))
          (S2.trans (K2.sub_def _ _) (K2.add_neg_cancel _)))
    exact uLocalRing_unit_not_equiv_zero K2.toLocalRing hmap hzero
  · intro x hx
    let fx := φ.ringHom.map.toFun x
    let hfx := φ.mapApartZero hx
    let finv := φ.ringHom.map.toFun (K1.inv x hx)
    let inv_fx := K2.inv fx hfx
    have s1 : S2.equiv finv (K2.mul finv (K2.mul fx inv_fx)) :=
      S2.trans (S2.symm (K2.mul_one finv))
        (K2.mul_congr (S2.refl finv) (S2.symm (K2.mul_inv_cancel fx hfx)))
    have s2 : S2.equiv (K2.mul finv (K2.mul fx inv_fx))
                       (K2.mul (K2.mul finv fx) inv_fx) :=
      S2.symm (K2.mul_assoc finv fx inv_fx)
    have s3 : S2.equiv (K2.mul finv fx) K2.one :=
      S2.trans (S2.symm (φ.ringHom.map_mul (K1.inv x hx) x))
        (S2.trans (φ.ringHom.map.congr (uHeytingField_inv_mul_cancel K1 x hx))
          φ.ringHom.map_one)
    have s4 : S2.equiv (K2.mul (K2.mul finv fx) inv_fx) inv_fx :=
      S2.trans (K2.mul_congr s3 (S2.refl inv_fx)) (K2.one_mul inv_fx)
    exact S2.trans s1 (S2.trans s2 s4)

/-! ## 5. Constructive Setoid Ordered Field & Cauchy-Complete Field (`0` Trichotomy / `0` LPO) -/

/-- Constructive Setoid Ordered Field with `Type`-valued cotransitive strict order `lt`,
    instantiated directly by BOTH discrete `FieldLeanRat` (`ℚ`) and continuum `CauchyReal` (`ℝ`)! -/
structure USetoidOrderedField (S : SetoidCarrier.{u}) extends UHeytingField.{u, v} S :
    Type (max u (v + 1)) where
  lt              : S.Carrier → S.Carrier → Type v
  le              : S.Carrier → S.Carrier → Prop
  lt_congr        : ∀ {x1 x2 y1 y2}, S.equiv x1 x2 → S.equiv y1 y2 → lt x1 y1 → lt x2 y2
  zero_lt_one     : lt zero one
  lt_irrefl       : ∀ x, lt x x → False
  lt_trans        : ∀ {x y z}, lt x y → lt y z → lt x z
  lt_cotrans      : ∀ {x y}, lt x y → ∀ z, PSum (lt x z) (lt z y)
  le_iff_not_lt   : ∀ x y, le x y ↔ (lt y x → False)
  add_lt_add_left : ∀ {x y}, lt x y → ∀ c, lt (add c x) (add c y)
  mul_pos         : ∀ {x y}, lt zero x → lt zero y → lt zero (mul x y)
  apart_of_pos    : ∀ {x}, lt zero x → apartZero x
  apart_of_neg    : ∀ {x}, lt x zero → apartZero x
  apart_to_sign   : ∀ {x}, apartZero x → PSum (lt zero x) (lt x zero)

theorem uOrderedField_le_congr {S : SetoidCarrier.{u}} (R : USetoidOrderedField.{u, v} S)
    {x1 x2 y1 y2 : S.Carrier} (hx : S.equiv x1 x2) (hy : S.equiv y1 y2)
    (h : R.le x1 y1) : R.le x2 y2 :=
  (R.le_iff_not_lt x2 y2).mpr (fun hlt =>
    (R.le_iff_not_lt x1 y1).mp h (R.lt_congr (S.symm hy) (S.symm hx) hlt))

theorem uOrderedField_le_refl {S : SetoidCarrier.{u}} (R : USetoidOrderedField.{u, v} S)
    (x : S.Carrier) : R.le x x :=
  (R.le_iff_not_lt x x).mpr (R.lt_irrefl x)

theorem uOrderedField_le_of_lt {S : SetoidCarrier.{u}} (R : USetoidOrderedField.{u, v} S)
    {x y : S.Carrier} (h : R.lt x y) : R.le x y :=
  (R.le_iff_not_lt x y).mpr (fun hyx => R.lt_irrefl x (R.lt_trans h hyx))

/-- In any constructive `USetoidOrderedField`, `x # 0` implies `0 < x²` in `Type v` (`0` trichotomy). -/
def uOrderedField_sq_pos_of_apart {S : SetoidCarrier.{u}} (R : USetoidOrderedField.{u, v} S)
    {x : S.Carrier} (hx : R.apartZero x) : R.lt R.zero (R.mul x x) :=
  match R.apart_to_sign hx with
  | .inl hpos => R.mul_pos hpos hpos
  | .inr hneg =>
    have hneg_pos : R.lt R.zero (R.neg x) :=
      R.lt_congr (R.neg_add_cancel x) (R.add_zero (R.neg x))
        (R.add_lt_add_left hneg (R.neg x))
    R.lt_congr (S.refl R.zero) (uRing_neg_mul_neg R.toUSetoidRing x x)
      (R.mul_pos hneg_pos hneg_pos)

/-- In any constructive `USetoidOrderedField`, `0 ≤ x²` holds for ALL `x` (`0` trichotomy / `0` LPO)! -/
theorem uOrderedField_sq_nonneg {S : SetoidCarrier.{u}} (R : USetoidOrderedField.{u, v} S)
    (x : S.Carrier) : R.le R.zero (R.mul x x) :=
  (R.le_iff_not_lt R.zero (R.mul x x)).mpr (fun hneg =>
    have hnot_ap : R.apartZero (R.sub x R.zero) → False := fun hap_sub =>
      have hsub : S.equiv (R.sub x R.zero) x :=
        S.trans (R.sub_def x R.zero)
          (S.trans (R.add_congr (S.refl x) (uRing_neg_zero R.toUSetoidRing)) (R.add_zero x))
      have hap : R.apartZero x := R.apart_congr hsub hap_sub
      have hpos : R.lt R.zero (R.mul x x) := uOrderedField_sq_pos_of_apart R hap
      R.lt_irrefl R.zero (R.lt_trans hpos hneg)
    have hx0 : S.equiv x R.zero := R.apart_tight x R.zero hnot_ap
    have hsq0 : S.equiv (R.mul x x) R.zero :=
      S.trans (R.mul_congr hx0 hx0) (R.zero_mul R.zero)
    R.lt_irrefl R.zero (R.lt_congr hsq0 (S.refl R.zero) hneg))

/-- Adding a `0 ≤ b` quantity to a `0 < a` quantity yields `0 < a + b` in `Type v` via cotransitivity! -/
def uOrderedField_add_pos_nonneg {S : SetoidCarrier.{u}} (R : USetoidOrderedField.{u, v} S)
    {a b : S.Carrier} (ha : R.lt R.zero a) (hb : R.le R.zero b) :
    R.lt R.zero (R.add a b) :=
  have h1 : R.lt b (R.add a b) :=
    R.lt_congr (R.add_zero b) (R.add_comm b a) (R.add_lt_add_left ha b)
  match R.lt_cotrans h1 R.zero with
  | .inl hneg => False.elim ((R.le_iff_not_lt R.zero b).mp hb hneg)
  | .inr hpos => hpos

/-- Sum of squares `a² + b²` is strictly positive (`0 < a² + b²`) whenever `a # 0` or `b # 0`! -/
def uOrderedField_sum_sq_pos {S : SetoidCarrier.{u}} (R : USetoidOrderedField.{u, v} S)
    {a b : S.Carrier} (hab : PSum (R.apartZero a) (R.apartZero b)) :
    R.lt R.zero (R.add (R.mul a a) (R.mul b b)) :=
  match hab with
  | .inl ha =>
    uOrderedField_add_pos_nonneg R (uOrderedField_sq_pos_of_apart R ha) (uOrderedField_sq_nonneg R b)
  | .inr hb =>
    R.lt_congr (S.refl R.zero) (R.add_comm (R.mul b b) (R.mul a a))
      (uOrderedField_add_pos_nonneg R (uOrderedField_sq_pos_of_apart R hb) (uOrderedField_sq_nonneg R a))

/-- Order-preserving morphism between constructive `USetoidOrderedField`s. -/
structure UOrderedFieldHom {S1 : SetoidCarrier.{u1}} {S2 : SetoidCarrier.{u2}}
    (R1 : USetoidOrderedField.{u1, v1} S1) (R2 : USetoidOrderedField.{u2, v2} S2) :
    Type (max u1 u2 v1 v2) where
  fieldHom : UHeytingFieldHom R1.toUHeytingField R2.toUHeytingField
  mapLt    : ∀ {x y : S1.Carrier}, R1.lt x y →
    R2.lt (fieldHom.ringHom.map.toFun x) (fieldHom.ringHom.map.toFun y)
  mapLe    : ∀ {x y : S1.Carrier}, R1.le x y →
    R2.le (fieldHom.ringHom.map.toFun x) (fieldHom.ringHom.map.toFun y)

/-- Modulus-carrying Cauchy sequence predicate over any `USetoidOrderedField` (`1/(k+1)` tolerance
    measured via `unatCast (k + 1) * |seq m - seq n| ≤ 1`). -/
def IsUModCauchy {S : SetoidCarrier.{u}} (R : USetoidOrderedField.{u, v} S)
    (seq : Nat → S.Carrier) (mod : Nat → Nat) : Prop :=
  ∀ (k m n : Nat), mod k ≤ m → mod k ≤ n →
    let scale := unatCast R.toUSetoidSemiring (k + 1)
    let diff  := R.sub (seq m) (seq n)
    R.le (R.mul scale diff) R.one ∧ R.le (R.mul scale (R.neg diff)) R.one

/-- Constructive Cauchy-Complete Ordered Field (`ℝ_Cauchy`, `DyadicReal`). -/
structure UCauchyCompleteField (S : SetoidCarrier.{u}) extends USetoidOrderedField.{u, v} S :
    Type (max u (v + 1)) where
  lim      : (seq : Nat → S.Carrier) → (mod : Nat → Nat) →
    IsUModCauchy toUSetoidOrderedField seq mod → S.Carrier
  lim_spec : ∀ (seq : Nat → S.Carrier) (mod : Nat → Nat)
    (hC : IsUModCauchy toUSetoidOrderedField seq mod) (k n : Nat),
      mod k ≤ n →
      let scale := unatCast toUSetoidSemiring (k + 1)
      let diff  := sub (seq n) (lim seq mod hC)
      le (mul scale diff) one ∧ le (mul scale (neg diff)) one

/-! ## 6. Involutive Setoid `⋆`-Algebras (Input to Cayley–Dickson & Hermitian Operators) -/

/-- Setoid `⋆`-Algebra (ring equipped with an involutive anti-automorphism `star : (xy)⋆ ≈ y⋆ x⋆`),
    unifying base rings (`x⋆ = x`), Complex numbers, Quaternions, Octonions, and Matrices! -/
structure UStarAlgebra (S : SetoidCarrier.{u}) extends USetoidRing S : Type u where
  star            : S.Carrier → S.Carrier
  star_congr      : ∀ {x y}, S.equiv x y → S.equiv (star x) (star y)
  star_involutive : ∀ x, S.equiv (star (star x)) x
  star_zero       : S.equiv (star zero) zero
  star_one        : S.equiv (star one) one
  star_add        : ∀ x y, S.equiv (star (add x y)) (add (star x) (star y))
  star_neg        : ∀ x, S.equiv (star (neg x)) (neg (star x))
  star_mul_anti   : ∀ x y, S.equiv (star (mul x y)) (mul (star y) (star x))

/-- Every commutative `USetoidCommRing` carries the trivial identity `⋆`-involution (`x⋆ = x`),
    serving as Level 0 of the Cayley–Dickson doubling tower! -/
def USetoidCommRing.toTrivialStarAlgebra {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S) : UStarAlgebra S where
  toUSetoidRing   := R.toUSetoidRing
  star            := fun x => x
  star_congr      := fun h => h
  star_involutive := S.refl
  star_zero       := S.refl R.zero
  star_one        := S.refl R.one
  star_add        := fun x y => S.refl (R.add x y)
  star_neg        := fun x => S.refl (R.neg x)
  star_mul_anti   := R.mul_comm

/-! ## 7. Explicit `TheoryInterp` Forgetful Chain Across the Entire Lattice -/

def interpSemiringToCommMonoid : TheoryInterp USetoidCommMonoid.{u} USetoidSemiring.{u} where
  pullbackModel := fun m => m.toUSetoidCommMonoid

def interpIdempToSemiring : TheoryInterp USetoidSemiring.{u} UIdempSemiring.{u} where
  pullbackModel := fun m => m.toUSetoidSemiring

def interpRingToSemiring : TheoryInterp USetoidSemiring.{u} USetoidRing.{u} where
  pullbackModel := fun m => m.toUSetoidSemiring

def interpCommRingToRing : TheoryInterp USetoidRing.{u} USetoidCommRing.{u} where
  pullbackModel := fun m => m.toUSetoidRing

def interpLocalToCommRing : TheoryInterp USetoidCommRing.{u} USetoidLocalRing.{u, v} where
  pullbackModel := fun m => m.toUSetoidCommRing

def interpHeytingToLocal : TheoryInterp USetoidLocalRing.{u, v} UHeytingField.{u, v} where
  pullbackModel := fun m => m.toLocalRing

def interpOrderedToHeyting : TheoryInterp UHeytingField.{u, v} USetoidOrderedField.{u, v} where
  pullbackModel := fun m => m.toUHeytingField

def interpCompleteToOrdered : TheoryInterp USetoidOrderedField.{u, v} UCauchyCompleteField.{u, v} where
  pullbackModel := fun m => m.toUSetoidOrderedField

def interpStarAlgToRing : TheoryInterp USetoidRing.{u} UStarAlgebra.{u} where
  pullbackModel := fun m => m.toUSetoidRing

/-! ## 8. Ground Boolean & Natural Witnesses (`DiscreteSetoid Bool` & `DiscreteSetoid Nat`) -/

/-- Canonical Boolean Dioid (`Bool`, `or`, `and`) inside `UIdempSemiring (DiscreteSetoid Bool)`. -/
def uBoolIdempSemiring : UIdempSemiring (DiscreteSetoid Bool) where
  zero          := false
  one           := true
  add           := Bool.or
  mul           := Bool.and
  add_congr     := fun hx hy => by rw [hx, hy]
  mul_congr     := fun hx hy => by rw [hx, hy]
  add_assoc     := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm      := fun a b => by cases a <;> cases b <;> rfl
  zero_add      := fun a => by cases a <;> rfl
  add_zero      := fun a => by cases a <;> rfl
  mul_assoc     := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul       := fun a => by cases a <;> rfl
  mul_one       := fun a => by cases a <;> rfl
  zero_mul      := fun a => by cases a <;> rfl
  mul_zero      := fun a => by cases a <;> rfl
  left_distrib  := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_idem      := fun a => by cases a <;> rfl

/-! ### Self-Contained Zero-Axiom `Nat` Semiring Proofs (Immune to `Init` `simp`/`propext`) -/

theorem uNat_zero_add : ∀ a : Nat, 0 + a = a
  | 0     => rfl
  | a + 1 => congrArg Nat.succ (uNat_zero_add a)

theorem uNat_succ_add : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0     => rfl
  | a, b + 1 => congrArg Nat.succ (uNat_succ_add a b)

theorem uNat_add_assoc (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0     => rfl
  | c + 1 => congrArg Nat.succ (uNat_add_assoc a b c)

theorem uNat_add_comm (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0     => (uNat_zero_add a).symm
  | b + 1 => (congrArg Nat.succ (uNat_add_comm a b)).trans (uNat_succ_add b a).symm

theorem uNat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0     => rfl
  | a + 1 => uNat_zero_mul a

theorem uNat_succ_mul (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0     => rfl
  | b + 1 =>
    show (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    by
      rw [uNat_succ_mul a b]
      show ((a * b + b) + a) + 1 = ((a * b + a) + b) + 1
      apply congrArg Nat.succ
      rw [uNat_add_assoc (a * b) b a, uNat_add_comm b a, ← uNat_add_assoc (a * b) a b]

theorem uNat_one_mul (a : Nat) : 1 * a = a :=
  (uNat_succ_mul 0 a).trans ((congrArg (· + a) (uNat_zero_mul a)).trans (uNat_zero_add a))

theorem uNat_mul_one (a : Nat) : a * 1 = a :=
  uNat_zero_add a

theorem uNat_mul_add (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0     => rfl
  | c + 1 =>
    show a * (b + c) + a = a * b + (a * c + a)
    by rw [uNat_mul_add a b c, uNat_add_assoc (a * b) (a * c) a]

theorem uNat_add_mul (a b : Nat) : ∀ c : Nat, (a + b) * c = a * c + b * c
  | 0     => rfl
  | c + 1 =>
    show (a + b) * c + (a + b) = (a * c + a) + (b * c + b)
    by
      rw [uNat_add_mul a b c]
      rw [uNat_add_assoc (a * c) (b * c) (a + b)]
      rw [← uNat_add_assoc (b * c) a b, uNat_add_comm (b * c) a, uNat_add_assoc a (b * c) b]
      rw [← uNat_add_assoc (a * c) a (b * c + b)]

theorem uNat_mul_assoc_aux (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0     => rfl
  | c + 1 =>
    show (a * b) * c + a * b = a * (b * c + b)
    by rw [uNat_mul_assoc_aux a b c, uNat_mul_add a (b * c) b]

/-- Canonical Natural Number Semiring (`Nat`, `+`, `*`) inside `USetoidSemiring (DiscreteSetoid Nat)`. -/
def uNatSemiring : USetoidSemiring (DiscreteSetoid Nat) where
  zero          := 0
  one           := 1
  add           := (· + ·)
  mul           := (· * ·)
  add_congr     := fun hx hy => by rw [hx, hy]
  mul_congr     := fun hx hy => by rw [hx, hy]
  add_assoc     := uNat_add_assoc
  add_comm      := uNat_add_comm
  zero_add      := uNat_zero_add
  add_zero      := fun _ => rfl
  mul_assoc     := uNat_mul_assoc_aux
  one_mul       := uNat_one_mul
  mul_one       := uNat_mul_one
  zero_mul      := uNat_zero_mul
  mul_zero      := fun _ => rfl
  left_distrib  := uNat_mul_add
  right_distrib := uNat_add_mul

/-! ## 9. Constructive Algebraic SIP Structure Transport Along `SetoidIso` (`0` Univalence) -/

/-- Transport a `USetoidCommMonoid` along any constructive `SetoidIso A B`. -/
def uSetoidCommMonoid_transport {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (M : USetoidCommMonoid A) : USetoidCommMonoid B where
  zero := e.fwd.toFun M.zero
  add  := fun x y => e.fwd.toFun (M.add (e.bwd.toFun x) (e.bwd.toFun y))
  add_congr := fun hx hy => e.fwd.congr (M.add_congr (e.bwd.congr hx) (e.bwd.congr hy))
  add_assoc := fun x y z =>
    e.fwd.congr
      (A.trans (M.add_congr (e.left_inv _) (A.refl _))
        (A.trans (M.add_assoc (e.bwd.toFun x) (e.bwd.toFun y) (e.bwd.toFun z))
          (M.add_congr (A.refl _) (A.symm (e.left_inv _)))))
  add_comm := fun x y => e.fwd.congr (M.add_comm (e.bwd.toFun x) (e.bwd.toFun y))
  zero_add := fun x =>
    B.trans
      (e.fwd.congr (A.trans (M.add_congr (e.left_inv M.zero) (A.refl _)) (M.zero_add _)))
      (e.right_inv x)
  add_zero := fun x =>
    B.trans
      (e.fwd.congr (A.trans (M.add_congr (A.refl _) (e.left_inv M.zero)) (M.add_zero _)))
      (e.right_inv x)

/-- Transport a `USetoidSemiring` along any constructive `SetoidIso A B`. -/
def uSetoidSemiring_transport {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : USetoidSemiring A) : USetoidSemiring B where
  toUSetoidCommMonoid := uSetoidCommMonoid_transport e R.toUSetoidCommMonoid
  one := e.fwd.toFun R.one
  mul := fun x y => e.fwd.toFun (R.mul (e.bwd.toFun x) (e.bwd.toFun y))
  mul_congr := fun hx hy => e.fwd.congr (R.mul_congr (e.bwd.congr hx) (e.bwd.congr hy))
  mul_assoc := fun x y z =>
    e.fwd.congr
      (A.trans (R.mul_congr (e.left_inv _) (A.refl _))
        (A.trans (R.mul_assoc (e.bwd.toFun x) (e.bwd.toFun y) (e.bwd.toFun z))
          (R.mul_congr (A.refl _) (A.symm (e.left_inv _)))))
  one_mul := fun x =>
    B.trans
      (e.fwd.congr (A.trans (R.mul_congr (e.left_inv R.one) (A.refl _)) (R.one_mul _)))
      (e.right_inv x)
  mul_one := fun x =>
    B.trans
      (e.fwd.congr (A.trans (R.mul_congr (A.refl _) (e.left_inv R.one)) (R.mul_one _)))
      (e.right_inv x)
  zero_mul := fun _ =>
    e.fwd.congr (A.trans (R.mul_congr (e.left_inv R.zero) (A.refl _)) (R.zero_mul _))
  mul_zero := fun _ =>
    e.fwd.congr (A.trans (R.mul_congr (A.refl _) (e.left_inv R.zero)) (R.mul_zero _))
  left_distrib := fun x y z =>
    e.fwd.congr
      (A.trans (R.mul_congr (A.refl _) (e.left_inv _))
        (A.trans (R.left_distrib (e.bwd.toFun x) (e.bwd.toFun y) (e.bwd.toFun z))
          (R.add_congr (A.symm (e.left_inv _)) (A.symm (e.left_inv _)))))
  right_distrib := fun x y z =>
    e.fwd.congr
      (A.trans (R.mul_congr (e.left_inv _) (A.refl _))
        (A.trans (R.right_distrib (e.bwd.toFun x) (e.bwd.toFun y) (e.bwd.toFun z))
          (R.add_congr (A.symm (e.left_inv _)) (A.symm (e.left_inv _)))))

def uSetoidSemiring_transport_fwdHom {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : USetoidSemiring A) :
    USemiringHom R (uSetoidSemiring_transport e R) where
  map      := e.fwd
  map_zero := B.refl _
  map_one  := B.refl _
  map_add  := fun x y => e.fwd.congr (R.add_congr (A.symm (e.left_inv x)) (A.symm (e.left_inv y)))
  map_mul  := fun x y => e.fwd.congr (R.mul_congr (A.symm (e.left_inv x)) (A.symm (e.left_inv y)))

def uSetoidSemiring_transport_bwdHom {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : USetoidSemiring A) :
    USemiringHom (uSetoidSemiring_transport e R) R where
  map      := e.bwd
  map_zero := e.left_inv R.zero
  map_one  := e.left_inv R.one
  map_add  := fun x y => e.left_inv (R.add (e.bwd.toFun x) (e.bwd.toFun y))
  map_mul  := fun x y => e.left_inv (R.mul (e.bwd.toFun x) (e.bwd.toFun y))

/-- Transport a possibly non-commutative `USetoidRing` along any constructive `SetoidIso A B`. -/
def uSetoidRing_transport {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : USetoidRing A) : USetoidRing B where
  toUSetoidSemiring := uSetoidSemiring_transport e R.toUSetoidSemiring
  neg := fun x => e.fwd.toFun (R.neg (e.bwd.toFun x))
  sub := fun x y => e.fwd.toFun (R.sub (e.bwd.toFun x) (e.bwd.toFun y))
  neg_congr := fun h => e.fwd.congr (R.neg_congr (e.bwd.congr h))
  sub_def := fun x y =>
    e.fwd.congr (A.trans (R.sub_def (e.bwd.toFun x) (e.bwd.toFun y))
      (R.add_congr (A.refl _) (A.symm (e.left_inv _))))
  neg_add_cancel := fun _ =>
    e.fwd.congr (A.trans (R.add_congr (e.left_inv _) (A.refl _)) (R.neg_add_cancel _))
  add_neg_cancel := fun _ =>
    e.fwd.congr (A.trans (R.add_congr (A.refl _) (e.left_inv _)) (R.add_neg_cancel _))

/-- Transport a `USetoidCommRing` along any constructive `SetoidIso A B`. -/
def uSetoidCommRing_transport {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : USetoidCommRing A) : USetoidCommRing B where
  toUSetoidRing := uSetoidRing_transport e R.toUSetoidRing
  mul_comm := fun x y => e.fwd.congr (R.mul_comm (e.bwd.toFun x) (e.bwd.toFun y))

def uSetoidCommRing_transport_fwdHom {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : USetoidCommRing A) :
    URingHom R (uSetoidCommRing_transport e R) :=
  uSetoidSemiring_transport_fwdHom e R.toUSetoidSemiring

def uSetoidCommRing_transport_bwdHom {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : USetoidCommRing A) :
    URingHom (uSetoidCommRing_transport e R) R :=
  uSetoidSemiring_transport_bwdHom e R.toUSetoidSemiring

/-- Transport a constructive `UHeytingField` (`Type`-valued apartness & inverse) along `SetoidIso A B`. -/
def uHeytingField_transport {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (K : UHeytingField.{u1, v} A) : UHeytingField.{u2, v} B where
  toUSetoidCommRing := uSetoidCommRing_transport e K.toUSetoidCommRing
  apartZero := fun y => K.apartZero (e.bwd.toFun y)
  apart_congr := fun h hy => K.apart_congr (e.bwd.congr h) hy
  inv := fun y hy => e.fwd.toFun (K.inv (e.bwd.toFun y) hy)
  inv_congr := fun hx hy hxy => e.fwd.congr (K.inv_congr hx hy (e.bwd.congr hxy))
  one_apartZero := K.apart_congr (A.symm (e.left_inv K.one)) K.one_apartZero
  zero_not_equiv_one := fun h01 =>
    K.zero_not_equiv_one
      (A.trans (A.symm (e.left_inv K.zero)) (A.trans (e.bwd.congr h01) (e.left_inv K.one)))
  mul_inv_cancel := fun y hy =>
    e.fwd.congr
      (A.trans (K.mul_congr (A.refl _) (e.left_inv _)) (K.mul_inv_cancel (e.bwd.toFun y) hy))
  apart_sum := fun x y hxy =>
    K.apart_sum (e.bwd.toFun x) (e.bwd.toFun y) (K.apart_congr (e.left_inv _) hxy)
  apart_tight := fun x y hnot =>
    B.trans (B.symm (e.right_inv x))
      (B.trans
        (e.fwd.congr
          (K.apart_tight (e.bwd.toFun x) (e.bwd.toFun y) (fun hap =>
            hnot (K.apart_congr (A.symm (e.left_inv _)) hap))))
        (e.right_inv y))

def uHeytingField_transport_fwdHom {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (K : UHeytingField.{u1, v} A) :
    UHeytingFieldHom K (uHeytingField_transport e K) where
  ringHom      := uSetoidCommRing_transport_fwdHom e K.toUSetoidCommRing
  mapApartZero := fun hx => K.apart_congr (A.symm (e.left_inv _)) hx

def uHeytingField_transport_bwdHom {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (K : UHeytingField.{u1, v} A) :
    UHeytingFieldHom (uHeytingField_transport e K) K where
  ringHom      := uSetoidCommRing_transport_bwdHom e K.toUSetoidCommRing
  mapApartZero := fun hy => hy

/-- Transport a constructive `USetoidOrderedField` along any `SetoidIso A B`. -/
def uSetoidOrderedField_transport {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : USetoidOrderedField.{u1, v} A) :
    USetoidOrderedField.{u2, v} B where
  toUHeytingField := uHeytingField_transport e R.toUHeytingField
  lt := fun x y => R.lt (e.bwd.toFun x) (e.bwd.toFun y)
  le := fun x y => R.le (e.bwd.toFun x) (e.bwd.toFun y)
  lt_congr := fun hx hy h => R.lt_congr (e.bwd.congr hx) (e.bwd.congr hy) h
  zero_lt_one :=
    R.lt_congr (A.symm (e.left_inv R.zero)) (A.symm (e.left_inv R.one)) R.zero_lt_one
  lt_irrefl := fun x h => R.lt_irrefl (e.bwd.toFun x) h
  lt_trans := fun h1 h2 => R.lt_trans h1 h2
  lt_cotrans := fun h z => R.lt_cotrans h (e.bwd.toFun z)
  le_iff_not_lt := fun x y => R.le_iff_not_lt (e.bwd.toFun x) (e.bwd.toFun y)
  add_lt_add_left := fun h c =>
    R.lt_congr (A.symm (e.left_inv _)) (A.symm (e.left_inv _))
      (R.add_lt_add_left h (e.bwd.toFun c))
  mul_pos := fun hx hy =>
    R.lt_congr (A.symm (e.left_inv R.zero)) (A.symm (e.left_inv _))
      (R.mul_pos
        (R.lt_congr (e.left_inv R.zero) (A.refl _) hx)
        (R.lt_congr (e.left_inv R.zero) (A.refl _) hy))
  apart_of_pos := fun hx => R.apart_of_pos (R.lt_congr (e.left_inv R.zero) (A.refl _) hx)
  apart_of_neg := fun hx => R.apart_of_neg (R.lt_congr (A.refl _) (e.left_inv R.zero) hx)
  apart_to_sign := fun hx =>
    match R.apart_to_sign hx with
    | .inl hp => .inl (R.lt_congr (A.symm (e.left_inv R.zero)) (A.refl _) hp)
    | .inr hn => .inr (R.lt_congr (A.refl _) (A.symm (e.left_inv R.zero)) hn)

def uSetoidOrderedField_transport_fwdHom {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : USetoidOrderedField.{u1, v} A) :
    UOrderedFieldHom R (uSetoidOrderedField_transport e R) where
  fieldHom := uHeytingField_transport_fwdHom e R.toUHeytingField
  mapLt := fun h => R.lt_congr (A.symm (e.left_inv _)) (A.symm (e.left_inv _)) h
  mapLe := fun h => uOrderedField_le_congr R (A.symm (e.left_inv _)) (A.symm (e.left_inv _)) h

def uSetoidOrderedField_transport_bwdHom {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : USetoidOrderedField.{u1, v} A) :
    UOrderedFieldHom (uSetoidOrderedField_transport e R) R where
  fieldHom := uHeytingField_transport_bwdHom e R.toUHeytingField
  mapLt := fun h => h
  mapLe := fun h => h

/-- **Algebraic SIP Transport of Cauchy Completeness (`uCauchyCompleteField_transport`)**:
    Transports an entire constructive `UCauchyCompleteField` (field, order, AND modulus-carrying
    Cauchy limit operator + convergence specification) across any `SetoidIso A B` (`0` axioms)! -/
def uCauchyCompleteField_transport {A : SetoidCarrier.{u1}} {B : SetoidCarrier.{u2}}
    (e : SetoidIso A B) (R : UCauchyCompleteField.{u1, v} A) :
    UCauchyCompleteField.{u2, v} B :=
  let RB := uSetoidOrderedField_transport e R.toUSetoidOrderedField
  let bwdHom := uSetoidSemiring_transport_bwdHom e R.toUSetoidSemiring
  have hcast : ∀ n : Nat, A.equiv (e.bwd.toFun (unatCast RB.toUSetoidSemiring n))
                                  (unatCast R.toUSetoidSemiring n) :=
    USemiringHom.preserves_unatCast bwdHom
  have hpull : ∀ (seq : Nat → B.Carrier) (mod : Nat → Nat),
      IsUModCauchy RB seq mod →
      IsUModCauchy R.toUSetoidOrderedField (fun n => e.bwd.toFun (seq n)) mod := by
    intro seq mod hC k m n hm hn
    let ⟨h1, h2⟩ := hC k m n hm hn
    have hmul_eq : A.equiv
        (e.bwd.toFun (RB.mul (unatCast RB.toUSetoidSemiring (k + 1)) (RB.sub (seq m) (seq n))))
        (R.mul (unatCast R.toUSetoidSemiring (k + 1)) (R.sub (e.bwd.toFun (seq m)) (e.bwd.toFun (seq n)))) :=
      A.trans (e.left_inv _)
        (R.mul_congr (hcast (k + 1)) (e.left_inv _))
    have hmul_neg_eq : A.equiv
        (e.bwd.toFun (RB.mul (unatCast RB.toUSetoidSemiring (k + 1)) (RB.neg (RB.sub (seq m) (seq n)))))
        (R.mul (unatCast R.toUSetoidSemiring (k + 1)) (R.neg (R.sub (e.bwd.toFun (seq m)) (e.bwd.toFun (seq n))))) :=
      A.trans (e.left_inv _)
        (R.mul_congr (hcast (k + 1)) (A.trans (e.left_inv _) (R.neg_congr (e.left_inv _))))
    exact ⟨uOrderedField_le_congr R.toUSetoidOrderedField hmul_eq (e.left_inv R.one) h1,
           uOrderedField_le_congr R.toUSetoidOrderedField hmul_neg_eq (e.left_inv R.one) h2⟩
  { toUSetoidOrderedField := RB
    lim := fun seq mod hC =>
      e.fwd.toFun (R.lim (fun n => e.bwd.toFun (seq n)) mod (hpull seq mod hC))
    lim_spec := fun seq mod hC k n hn => by
      let hCA := hpull seq mod hC
      let limA := R.lim (fun i => e.bwd.toFun (seq i)) mod hCA
      let ⟨hs1, hs2⟩ := R.lim_spec (fun i => e.bwd.toFun (seq i)) mod hCA k n hn
      have hsub_eq : A.equiv
          (R.sub (e.bwd.toFun (seq n)) limA)
          (e.bwd.toFun (RB.sub (seq n) (e.fwd.toFun limA))) :=
        A.trans (uRing_sub_congr R.toUSetoidRing (A.refl _) (A.symm (e.left_inv limA)))
                (A.symm (e.left_inv _))
      have hmul1 : A.equiv
          (R.mul (unatCast R.toUSetoidSemiring (k + 1)) (R.sub (e.bwd.toFun (seq n)) limA))
          (e.bwd.toFun (RB.mul (unatCast RB.toUSetoidSemiring (k + 1)) (RB.sub (seq n) (e.fwd.toFun limA)))) :=
        A.trans (R.mul_congr (A.symm (hcast (k + 1))) hsub_eq)
                (A.symm (e.left_inv _))
      have hmul2 : A.equiv
          (R.mul (unatCast R.toUSetoidSemiring (k + 1)) (R.neg (R.sub (e.bwd.toFun (seq n)) limA)))
          (e.bwd.toFun (RB.mul (unatCast RB.toUSetoidSemiring (k + 1)) (RB.neg (RB.sub (seq n) (e.fwd.toFun limA))))) :=
        A.trans (R.mul_congr (A.symm (hcast (k + 1)))
          (A.trans (R.neg_congr hsub_eq) (A.symm (e.left_inv _))))
          (A.symm (e.left_inv _))
      exact ⟨uOrderedField_le_congr R.toUSetoidOrderedField hmul1 (A.symm (e.left_inv R.one)) hs1,
             uOrderedField_le_congr R.toUSetoidOrderedField hmul2 (A.symm (e.left_inv R.one)) hs2⟩ }

end FieldLean.Core
