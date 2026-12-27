import FieldLean.Core.Functors.CayleyDicksonAndJets

set_option autoImplicit false

/-!
# FieldLean.Core.Functors.TropicalAndPadic — Tropical Semirings, Ultrametric Valuations & `p`-adic `ℤ_p / ℚ_p`

Universal non-Archimedean and idempotent system-generating functors (`0` axioms, `0` `simp`, `0` `funext`):
1. **Universal Tropical Min-Plus Semiring (`UTropical M`, $(M \cup \{\infty\}, \min, +)$)**:
   - Instantiates BOTH `UIdempSemiring` and `UCommSemiring` (unlocking Rule-1 polynomial transfer into
     Tropical Geometry!), concrete `UTropNat` ($\mathbb{T}_{\mathbb{N}}$) & `UTropInt` ($\mathbb{T}_{\mathbb{Z}}$),
     and the **Boolean ↔ Tropical Semiring Retraction** (`uBoolToTropicalHom`, `uTropicalToBoolHom`).
2. **Non-Archimedean Valuation Morphisms (`UValuation : R → UTropical M`)**:
   - Captures $v(0) = \infty$, $v(1) = 0$, $v(xy) = v(x) + v(y)$, and the ultrametric inequality
     $\min(v(x), v(y)) \le v(x + y)$ via the canonical dioid order `uIdempLe`.
3. **Projective-Limit `p`-adic Integers $\mathbb{Z}_p$ (`UPadicIntCommRing p`, `UPadicIntLocalRing p`) & $\mathbb{Q}_p$**:
   - Coherent projective-limit sequences $\mathbb{Z}_p = \varprojlim_k (\mathbb{Z}/p^{k+1}\mathbb{Z})$
     with **Quadratic Newton–Hensel Unit Inversion** $u_{k+1} = u_k(2 - x_{k+1} u_k)$ proved via
     Rule-1 `uCommRingNorm_decide` ($1 - x u (2 - x u) = (1 - x u)^2$), making $\mathbb{Z}_p$ a
     constructive `USetoidLocalRing` for EVERY prime $p$ (`IsUPrimeNat p`), plus $p$-inverted
     localization $\mathbb{Q}_p = \mathbb{Z}_p[1/p]$ (`UPadicQSetoid p`, `UPadicQCommRing p`)!
-/

namespace FieldLean.Core

universe u v

/-! ## 1. Universal Parameterized Tropical Semiring `UTropical M` (`(M ∪ {∞}, min, +)`) -/

/-- Setoid Commutative Monoid equipped with an associative, commutative, idempotent `minOp`
    over which `add` distributes (`c + min(a, b) ≈ min(c + a, c + b)`). -/
structure UTropValueMonoid (S : SetoidCarrier.{u}) extends USetoidCommMonoid S : Type u where
  minOp       : S.Carrier → S.Carrier → S.Carrier
  min_congr   : ∀ {a1 a2 b1 b2}, S.equiv a1 a2 → S.equiv b1 b2 →
    S.equiv (minOp a1 b1) (minOp a2 b2)
  min_idem    : ∀ a, S.equiv (minOp a a) a
  min_comm    : ∀ a b, S.equiv (minOp a b) (minOp b a)
  min_assoc   : ∀ a b c, S.equiv (minOp (minOp a b) c) (minOp a (minOp b c))
  add_min_left : ∀ c a b, S.equiv (add c (minOp a b)) (minOp (add c a) (add c b))

/-- Pure structural `min` on `Nat` (`0` `Init` `propext` lemmas!). -/
def uNatMin : Nat → Nat → Nat
  | 0, _         => 0
  | _ + 1, 0     => 0
  | a + 1, b + 1 => uNatMin a b + 1

theorem uNatMin_idem : ∀ a : Nat, uNatMin a a = a
  | 0     => rfl
  | a + 1 => congrArg Nat.succ (uNatMin_idem a)

theorem uNatMin_comm : ∀ a b : Nat, uNatMin a b = uNatMin b a
  | 0, 0         => rfl
  | 0, _ + 1     => rfl
  | _ + 1, 0     => rfl
  | a + 1, b + 1 => congrArg Nat.succ (uNatMin_comm a b)

theorem uNatMin_assoc : ∀ a b c : Nat, uNatMin (uNatMin a b) c = uNatMin a (uNatMin b c)
  | 0, _, _             => rfl
  | _ + 1, 0, _         => rfl
  | _ + 1, _ + 1, 0     => rfl
  | a + 1, b + 1, c + 1 => congrArg Nat.succ (uNatMin_assoc a b c)

theorem uNat_add_min_left : ∀ c a b : Nat, c + uNatMin a b = uNatMin (c + a) (c + b)
  | 0, a, b => by
    rw [uNat_zero_add (uNatMin a b), uNat_zero_add a, uNat_zero_add b]
  | c + 1, a, b => by
    rw [uNat_succ_add c (uNatMin a b), uNat_succ_add c a, uNat_succ_add c b]
    show (c + uNatMin a b) + 1 = uNatMin (c + a) (c + b) + 1
    exact congrArg Nat.succ (uNat_add_min_left c a b)

/-- Concrete ground witness: `(Nat, +, min)` as a `UTropValueMonoid`. -/
def uNatTropValueMonoid : UTropValueMonoid (DiscreteSetoid Nat) where
  toUSetoidCommMonoid := uNatSemiring.toUSetoidCommMonoid
  minOp        := uNatMin
  min_congr    := fun ha hb => by rw [ha, hb]
  min_idem     := uNatMin_idem
  min_comm     := uNatMin_comm
  min_assoc    := uNatMin_assoc
  add_min_left := uNat_add_min_left

/-- Tropical carrier `M ∪ {∞}` (`inf` is additive identity, `fin 0` is multiplicative identity). -/
inductive UTrop (α : Type u) : Type u
  | inf : UTrop α
  | fin : α → UTrop α

@[reducible] def UTropSetoid (S : SetoidCarrier.{u}) : SetoidCarrier.{u} where
  Carrier := UTrop S.Carrier
  equiv   := fun x y =>
    match x, y with
    | .inf, .inf     => True
    | .fin a, .fin b => S.equiv a b
    | _, _           => False
  refl := fun x => match x with | .inf => trivial | .fin a => S.refl a
  symm := fun {x y} h =>
    match x, y with
    | .inf, .inf     => trivial
    | .fin _, .fin _ => S.symm h
    | .inf, .fin _   => nomatch h
    | .fin _, .inf   => nomatch h
  trans := fun {x y z} h1 h2 =>
    match x, y, z with
    | .inf, .inf, .inf       => trivial
    | .fin _, .fin _, .fin _ => S.trans h1 h2
    | .inf, .fin _, _        => nomatch h1
    | .fin _, .inf, _        => nomatch h1
    | _, .inf, .fin _        => nomatch h2
    | _, .fin _, .inf        => nomatch h2

def uTropAdd {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) :
    UTrop S.Carrier → UTrop S.Carrier → UTrop S.Carrier
  | .inf, y        => y
  | .fin a, .inf   => .fin a
  | .fin a, .fin b => .fin (M.minOp a b)

def uTropMul {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) :
    UTrop S.Carrier → UTrop S.Carrier → UTrop S.Carrier
  | .inf, _        => .inf
  | .fin _, .inf   => .inf
  | .fin a, .fin b => .fin (M.add a b)

/-- **Universal Parameterized Tropical Idempotent Semiring (`UTropicalIdempSemiring M`)**! -/
def UTropicalIdempSemiring {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) :
    UIdempSemiring (UTropSetoid S) where
  zero := .inf
  one  := .fin M.zero
  add  := uTropAdd M
  mul  := uTropMul M
  add_congr := fun {x1 x2 y1 y2} hx hy =>
    match x1, x2, y1, y2 with
    | .inf, .inf, _, _               => hy
    | .fin _, .fin _, .inf, .inf     => hx
    | .fin _, .fin _, .fin _, .fin _ => M.min_congr hx hy
    | .inf, .fin _, _, _             => nomatch hx
    | .fin _, .inf, _, _             => nomatch hx
    | _, _, .inf, .fin _             => nomatch hy
    | _, _, .fin _, .inf             => nomatch hy
  mul_congr := fun {x1 x2 y1 y2} hx hy =>
    match x1, x2, y1, y2 with
    | .inf, .inf, _, _               => trivial
    | .fin _, .fin _, .inf, .inf     => trivial
    | .fin _, .fin _, .fin _, .fin _ => M.add_congr hx hy
    | .inf, .fin _, _, _             => nomatch hx
    | .fin _, .inf, _, _             => nomatch hx
    | _, _, .inf, .fin _             => nomatch hy
    | _, _, .fin _, .inf             => nomatch hy
  add_assoc := fun x y z =>
    match x, y, z with
    | .inf, _, _             => (UTropSetoid S).refl _
    | .fin a, .inf, .inf     => S.refl a
    | .fin a, .inf, .fin c   => S.refl (M.minOp a c)
    | .fin a, .fin b, .inf   => S.refl (M.minOp a b)
    | .fin a, .fin b, .fin c => M.min_assoc a b c
  add_comm := fun x y =>
    match x, y with
    | .inf, .inf     => trivial
    | .inf, .fin b   => S.refl b
    | .fin a, .inf   => S.refl a
    | .fin a, .fin b => M.min_comm a b
  zero_add := fun x => (UTropSetoid S).refl x
  add_zero := fun x => match x with | .inf => trivial | .fin a => S.refl a
  mul_assoc := fun x y z =>
    match x, y, z with
    | .inf, _, _             => trivial
    | .fin _, .inf, _        => trivial
    | .fin _, .fin _, .inf   => trivial
    | .fin a, .fin b, .fin c => M.add_assoc a b c
  one_mul := fun x =>
    match x with | .inf => trivial | .fin a => M.zero_add a
  mul_one := fun x =>
    match x with | .inf => trivial | .fin a => M.add_zero a
  zero_mul := fun _ => trivial
  mul_zero := fun x => match x with | .inf => trivial | .fin _ => trivial
  left_distrib := fun x y z =>
    match x, y, z with
    | .inf, _, _             => trivial
    | .fin _, .inf, .inf     => trivial
    | .fin a, .inf, .fin c   => S.refl (M.add a c)
    | .fin a, .fin b, .inf   => S.refl (M.add a b)
    | .fin a, .fin b, .fin c => M.add_min_left a b c
  right_distrib := fun x y z =>
    match x, y, z with
    | .inf, .inf, .inf       => trivial
    | .inf, .fin _, .inf     => trivial
    | .fin _, .inf, .inf     => trivial
    | .fin _, .fin _, .inf   => trivial
    | .inf, .inf, .fin _     => trivial
    | .inf, .fin b, .fin c   => S.refl (M.add b c)
    | .fin a, .inf, .fin c   => S.refl (M.add a c)
    | .fin a, .fin b, .fin c =>
      S.trans (M.add_comm (M.minOp a b) c)
        (S.trans (M.add_min_left c a b)
                 (M.min_congr (M.add_comm c a) (M.add_comm c b)))
  add_idem := fun x => match x with | .inf => trivial | .fin a => M.min_idem a

/-- Every `UTropicalIdempSemiring M` is also a `UCommSemiring`, unlocking Rule-1 polynomial transfer! -/
def UTropicalCommSemiring {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) :
    UCommSemiring (UTropSetoid S) where
  toUSetoidSemiring := (UTropicalIdempSemiring M).toUSetoidSemiring
  mul_comm := fun x y =>
    match x, y with
    | .inf, .inf     => ( trivial : (UTropSetoid S).equiv .inf .inf )
    | .inf, .fin _   => ( trivial : (UTropSetoid S).equiv .inf .inf )
    | .fin _, .inf   => ( trivial : (UTropSetoid S).equiv .inf .inf )
    | .fin a, .fin b => ( M.add_comm a b : (UTropSetoid S).equiv (.fin (M.add a b)) (.fin (M.add b a)) )

/-- Concrete Tropical Natural Semiring `UTropNat = (ℕ ∪ {∞}, min, +)`. -/
def UTropNatIdempSemiring : UIdempSemiring (UTropSetoid (DiscreteSetoid Nat)) :=
  UTropicalIdempSemiring uNatTropValueMonoid

/-- **Boolean ↪ Tropical Semiring Embedding (`uBoolToTropicalHom`)**: `false ↦ ∞, true ↦ 0`! -/
def uBoolToTropicalHom {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) :
    USemiringHom uBoolIdempSemiring.toUSetoidSemiring
                 (UTropicalIdempSemiring M).toUSetoidSemiring where
  map :=
    { toFun := fun b => if b then .fin M.zero else .inf
      congr := fun {b1 b2} h => by
        show (UTropSetoid S).equiv (if b1 then .fin M.zero else .inf) (if b2 then .fin M.zero else .inf)
        rw [h]
        exact (UTropSetoid S).refl _ }
  map_zero := (trivial : (UTropSetoid S).equiv .inf .inf)
  map_one  := (S.refl M.zero : (UTropSetoid S).equiv (.fin M.zero) (.fin M.zero))
  map_add  := fun a b =>
    match a, b with
    | false, false => (trivial : (UTropSetoid S).equiv .inf .inf)
    | false, true  => (S.refl M.zero : (UTropSetoid S).equiv (.fin M.zero) (.fin M.zero))
    | true,  false => (S.refl M.zero : (UTropSetoid S).equiv (.fin M.zero) (.fin M.zero))
    | true,  true  => (S.symm (M.min_idem M.zero) : (UTropSetoid S).equiv (.fin M.zero) (.fin (M.minOp M.zero M.zero)))
  map_mul  := fun a b =>
    match a, b with
    | false, false => (trivial : (UTropSetoid S).equiv .inf .inf)
    | false, true  => (trivial : (UTropSetoid S).equiv .inf .inf)
    | true,  false => (trivial : (UTropSetoid S).equiv .inf .inf)
    | true,  true  => (S.symm (M.zero_add M.zero) : (UTropSetoid S).equiv (.fin M.zero) (.fin (M.add M.zero M.zero)))

/-- **Tropical ↠ Boolean Semiring Support Projection (`uTropicalToBoolHom`)**: `∞ ↦ false, fin _ ↦ true`! -/
def uTropicalToBoolHom {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) :
    USemiringHom (UTropicalIdempSemiring M).toUSetoidSemiring
                 uBoolIdempSemiring.toUSetoidSemiring where
  map :=
    { toFun := fun x => match x with | .inf => false | .fin _ => true
      congr := fun {x y} h =>
        match x, y with
        | .inf, .inf     => (rfl : false = false)
        | .fin _, .fin _ => (rfl : true = true)
        | .inf, .fin _   => nomatch h
        | .fin _, .inf   => nomatch h }
  map_zero := (rfl : false = false)
  map_one  := (rfl : true = true)
  map_add  := fun x y =>
    match x, y with
    | .inf, .inf     => (rfl : false = false)
    | .inf, .fin _   => (rfl : true = true)
    | .fin _, .inf   => (rfl : true = true)
    | .fin _, .fin _ => (rfl : true = true)
  map_mul  := fun x y =>
    match x, y with
    | .inf, .inf     => (rfl : false = false)
    | .inf, .fin _   => (rfl : false = false)
    | .fin _, .inf   => (rfl : false = false)
    | .fin _, .fin _ => (rfl : true = true)

/-- Exact Retraction Identity: `uTropicalToBoolHom ∘ uBoolToTropicalHom = id_Bool`! -/
theorem uBool_tropical_retraction {S : SetoidCarrier.{u}} (M : UTropValueMonoid S) (b : Bool) :
    (uTropicalToBoolHom M).map.toFun ((uBoolToTropicalHom M).map.toFun b) = b := by
  cases b
  · exact (rfl : false = false)
  · exact (rfl : true = true)

/-! ## 2. Non-Archimedean Valuation Bridges (`R → UTropical M`) -/

/-- Non-Archimedean Valuation from any `USetoidCommRing R` into `UTropicalIdempSemiring M`:
    - `val(0) = ∞`, `val(1) = 0`, `val(x * y) = val(x) ⊙ val(y)` (`v(xy) = v(x) + v(y)`),
    - Ultrametric inequality: `uIdempLe T (val(x + y)) (val(x) ⊕ val(y))`?
      Note: in `(M ∪ {∞}, min, +)`, `uIdempLe T a b` is `min(a, b) ≈ b`, i.e., `b ≤_M a`!
      Wait: let's check `uIdempLe` in `Lattice.lean`!
      In `Lattice.lean`, `uIdempLe D a b := S.equiv (D.add a b) b`!
      In `UTropical`, `D.add a b = min(a, b)`, so `min(a, b) ≈ b` means **`b ≤_M a`**!
      Thus `min(v(x), v(y)) ≤_M v(x + y)` IS `uIdempLe (UTropicalIdempSemiring M) (v(x + y)) (min(v(x), v(y)))`! -/
structure UValuation {SR : SetoidCarrier.{u}} {SM : SetoidCarrier.{v}}
    (R : USetoidCommRing SR) (M : UTropValueMonoid SM) : Type (max u v) where
  val        : SetoidMap SR (UTropSetoid SM)
  val_zero   : (UTropSetoid SM).equiv (val.toFun R.zero) .inf
  val_one    : (UTropSetoid SM).equiv (val.toFun R.one) (.fin M.zero)
  val_neg    : ∀ x, (UTropSetoid SM).equiv (val.toFun (R.neg x)) (val.toFun x)
  val_mul    : ∀ x y, (UTropSetoid SM).equiv (val.toFun (R.mul x y))
                        (uTropMul M (val.toFun x) (val.toFun y))
  ultrametric : ∀ x y,
    (UTropSetoid SM).equiv
      (uTropAdd M (val.toFun (R.add x y)) (uTropAdd M (val.toFun x) (val.toFun y)))
      (uTropAdd M (val.toFun x) (val.toFun y))

/-- Trivial Krull-0 Valuation on ANY `UHeytingField K` (`x # 0 ↦ fin 0`, `x ≈ 0 ↦ inf` on discrete `UZMod p`). -/
def uPrimeFieldTrivialValuation (p : Nat) (hp : IsUPrimeNat p) :
    UValuation (UZModCommRing p) uNatTropValueMonoid where
  val :=
    { toFun := fun z => match uGrothModVal p z with | 0 => .inf | _ + 1 => .fin 0
      congr := fun {x y} hxy => by
        have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
        show (UTropSetoid (DiscreteSetoid Nat)).equiv
          (match uGrothModVal p x with | 0 => .inf | _ + 1 => .fin 0)
          (match uGrothModVal p y with | 0 => .inf | _ + 1 => .fin 0)
        rw [uGrothModVal_congr hp_pos hxy]
        exact (UTropSetoid (DiscreteSetoid Nat)).refl _ }
  val_zero := by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    have h0 : uGrothModVal p (UZModCommRing p).zero = 0 :=
      (uGrothModVal_eq_zero_iff hp_pos _).mpr ((UZModSetoid p).refl _)
    show (UTropSetoid (DiscreteSetoid Nat)).equiv
      (match uGrothModVal p (UZModCommRing p).zero with | 0 => .inf | _ + 1 => .fin 0) .inf
    rw [h0]
    exact trivial
  val_one := by
    have h1 : 0 < uGrothModVal p (UZModCommRing p).one := (UPrimeField p hp).one_apartZero.down
    show (UTropSetoid (DiscreteSetoid Nat)).equiv
      (match uGrothModVal p (UZModCommRing p).one with | 0 => .inf | _ + 1 => .fin 0) (.fin 0)
    cases hv : uGrothModVal p (UZModCommRing p).one with
    | zero => rw [hv] at h1; exact nomatch h1
    | succ _ => rfl
  val_neg := fun x => by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    show (UTropSetoid (DiscreteSetoid Nat)).equiv
      (match uGrothModVal p ((UZModCommRing p).neg x) with | 0 => .inf | _ + 1 => .fin 0)
      (match uGrothModVal p x with | 0 => .inf | _ + 1 => .fin 0)
    cases hx : uGrothModVal p x with
    | zero =>
      have hx0 := (uGrothModVal_eq_zero_iff hp_pos x).mp hx
      have hneg0 : (UZModSetoid p).equiv ((UZModCommRing p).neg x) (UZModCommRing p).zero :=
        (UZModSetoid p).trans ((UZModCommRing p).neg_congr hx0)
                              (uRing_neg_zero (UZModCommRing p).toUSetoidRing)
      rw [(uGrothModVal_eq_zero_iff hp_pos _).mpr hneg0]
      exact trivial
    | succ k =>
      cases hnx : uGrothModVal p ((UZModCommRing p).neg x) with
      | succ _ => rfl
      | zero =>
        have hneg0 := (uGrothModVal_eq_zero_iff hp_pos _).mp hnx
        have hx0 : (UZModSetoid p).equiv x (UZModCommRing p).zero :=
          (UZModSetoid p).trans ((UZModSetoid p).symm (uRing_neg_neg (UZModCommRing p).toUSetoidRing x))
            ((UZModSetoid p).trans ((UZModCommRing p).neg_congr hneg0)
                                   (uRing_neg_zero (UZModCommRing p).toUSetoidRing))
        have hv0 := (uGrothModVal_eq_zero_iff hp_pos x).mpr hx0
        rw [hx] at hv0
        exact nomatch hv0
  val_mul := fun x y => by
    let F := UPrimeField p hp
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    show (UTropSetoid (DiscreteSetoid Nat)).equiv
      (match uGrothModVal p (F.mul x y) with | 0 => .inf | _ + 1 => .fin 0)
      (uTropMul uNatTropValueMonoid
        (match uGrothModVal p x with | 0 => .inf | _ + 1 => .fin 0)
        (match uGrothModVal p y with | 0 => .inf | _ + 1 => .fin 0))
    cases hx : uGrothModVal p x with
    | zero =>
      have hx0 := (uGrothModVal_eq_zero_iff hp_pos x).mp hx
      have hxy0 : (UZModSetoid p).equiv (F.mul x y) F.zero :=
        (UZModSetoid p).trans (F.mul_congr hx0 ((UZModSetoid p).refl y)) (F.zero_mul y)
      rw [(uGrothModVal_eq_zero_iff hp_pos _).mpr hxy0]
      exact trivial
    | succ kx =>
      cases hy : uGrothModVal p y with
      | zero =>
        have hy0 := (uGrothModVal_eq_zero_iff hp_pos y).mp hy
        have hxy0 : (UZModSetoid p).equiv (F.mul x y) F.zero :=
          (UZModSetoid p).trans (F.mul_congr ((UZModSetoid p).refl x) hy0) (F.mul_zero x)
        rw [(uGrothModVal_eq_zero_iff hp_pos _).mpr hxy0]
        exact trivial
      | succ ky =>
        -- Both `x # 0` and `y # 0` in the field `F`, so `x * y` cannot be `0`!
        have hapx : F.apartZero x := ⟨by rw [hx]; exact Nat.zero_lt_succ kx⟩
        have hapy : F.apartZero y := ⟨by rw [hy]; exact Nat.zero_lt_succ ky⟩
        cases hxy : uGrothModVal p (F.mul x y) with
        | succ _ => rfl
        | zero =>
          have hxy0 := (uGrothModVal_eq_zero_iff hp_pos _).mp hxy
          -- Multiply `(x * y) ≈ 0` by `inv y * inv x` to get `1 ≈ 0`, contradiction!
          let iy := F.inv y hapy
          let ix := F.inv x hapx
          have h1 : (UZModSetoid p).equiv (F.mul (F.mul (F.mul x y) iy) ix) F.zero :=
            (UZModSetoid p).trans
              (F.mul_congr (F.mul_congr hxy0 ((UZModSetoid p).refl iy)) ((UZModSetoid p).refl ix))
              ((UZModSetoid p).trans (F.mul_congr (F.zero_mul iy) ((UZModSetoid p).refl ix))
                                     (F.zero_mul ix))
          have h2 : (UZModSetoid p).equiv (F.mul (F.mul (F.mul x y) iy) ix) F.one :=
            (UZModSetoid p).trans
              (F.mul_congr (F.mul_assoc x y iy) ((UZModSetoid p).refl ix))
              ((UZModSetoid p).trans
                (F.mul_congr
                  ((UZModSetoid p).trans (F.mul_congr ((UZModSetoid p).refl x) (F.mul_inv_cancel y hapy))
                                         (F.mul_one x))
                  ((UZModSetoid p).refl ix))
                (F.mul_inv_cancel x hapx))
          exact False.elim (F.zero_not_equiv_one ((UZModSetoid p).trans ((UZModSetoid p).symm h1) h2))
  ultrametric := fun x y => by
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hp.two_le
    show (UTropSetoid (DiscreteSetoid Nat)).equiv
      (uTropAdd uNatTropValueMonoid
        (match uGrothModVal p ((UZModCommRing p).add x y) with | 0 => .inf | _ + 1 => .fin 0)
        (uTropAdd uNatTropValueMonoid
          (match uGrothModVal p x with | 0 => .inf | _ + 1 => .fin 0)
          (match uGrothModVal p y with | 0 => .inf | _ + 1 => .fin 0)))
      (uTropAdd uNatTropValueMonoid
        (match uGrothModVal p x with | 0 => .inf | _ + 1 => .fin 0)
        (match uGrothModVal p y with | 0 => .inf | _ + 1 => .fin 0))
    cases hx : uGrothModVal p x with
    | succ _ =>
      cases hy : uGrothModVal p y <;>
        cases uGrothModVal p ((UZModCommRing p).add x y) <;> rfl
    | zero =>
      cases hy : uGrothModVal p y with
      | succ _ =>
        cases uGrothModVal p ((UZModCommRing p).add x y) <;> rfl
      | zero =>
        have hx0 := (uGrothModVal_eq_zero_iff hp_pos x).mp hx
        have hy0 := (uGrothModVal_eq_zero_iff hp_pos y).mp hy
        have hsum0 : (UZModSetoid p).equiv ((UZModCommRing p).add x y) (UZModCommRing p).zero :=
          (UZModSetoid p).trans ((UZModCommRing p).add_congr hx0 hy0)
                                ((UZModCommRing p).add_zero _)
        rw [(uGrothModVal_eq_zero_iff hp_pos _).mpr hsum0]
        exact trivial

/-! ## 3. Projective-Limit `p`-adic Integers `ℤ_p` (Newton–Hensel Lifting) & `p`-adic Ring `ℚ_p` -/

/-- Coherent `p`-adic sequence `x : ℕ → ℤ` satisfying `x_{k+1} ≡ x_k (mod p^{k+1})` for all `k ∈ ℕ`. -/
structure UPadicIntSeq (p : Nat) : Type where
  approx   : Nat → UGrothPair Nat
  coherent : ∀ k : Nat, (UZModSetoid (p ^ (k + 1))).equiv (approx (k + 1)) (approx k)

/-- `p`-adic Integer Setoid Carrier `ℤ_p = lim_← (ℤ / p^{k+1}ℤ)` (`0 Quot.sound`, `0` axioms). -/
def UPadicIntSetoid (p : Nat) : SetoidCarrier.{0} where
  Carrier := UPadicIntSeq p
  equiv   := fun x y => ∀ k : Nat, (UZModSetoid (p ^ (k + 1))).equiv (x.approx k) (y.approx k)
  refl    := fun x k => (UZModSetoid (p ^ (k + 1))).refl (x.approx k)
  symm    := fun h k => (UZModSetoid (p ^ (k + 1))).symm (h k)
  trans   := fun h1 h2 k => (UZModSetoid (p ^ (k + 1))).trans (h1 k) (h2 k)

private theorem uNat_pow_one_aux (p : Nat) : p ^ 1 = p := uNat_one_mul p

private theorem uZMod_pow_one_equiv (p : Nat) {a b : UGrothPair Nat} :
    (UZModSetoid (p ^ 1)).equiv a b ↔ (UZModSetoid p).equiv a b := by
  constructor
  · intro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    change (UGrothIntRing.sub a b).pos + (p * q.neg + 0 * q.pos) =
           (p * q.pos + 0 * q.neg) + (UGrothIntRing.sub a b).neg
    change (UGrothIntRing.sub a b).pos + ((p ^ 1) * q.neg + 0 * q.pos) =
           ((p ^ 1) * q.pos + 0 * q.neg) + (UGrothIntRing.sub a b).neg at hq
    rw [uNat_pow_one_aux p] at hq
    exact hq
  · intro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    change (UGrothIntRing.sub a b).pos + ((p ^ 1) * q.neg + 0 * q.pos) =
           ((p ^ 1) * q.pos + 0 * q.neg) + (UGrothIntRing.sub a b).neg
    rw [uNat_pow_one_aux p]
    exact hq

/-- Every ideal `p^{k+2} ℤ` is contained in `p^{k+1} ℤ` (`x ≡ y (mod p^{k+2}) → x ≡ y (mod p^{k+1})`). -/
theorem uZMod_pow_coarsen (p k : Nat) {a b : UGrothPair Nat}
    (h : (UZModSetoid (p ^ (k + 2))).equiv a b) :
    (UZModSetoid (p ^ (k + 1))).equiv a b := by
  let ⟨q, hq⟩ := h
  refine ⟨UGrothIntRing.mul ⟨p, 0⟩ q, ?_⟩
  have hpow : UGrothIntSetoid.equiv ⟨p ^ (k + 2), 0⟩
                (UGrothIntRing.mul ⟨p ^ (k + 1), 0⟩ ⟨p, 0⟩) := by
    change p ^ (k + 2) + ((p ^ (k + 1)) * 0 + 0 * p) = ((p ^ (k + 1)) * p + 0 * 0) + 0
    rw [uNat_zero_mul p]
    rfl
  exact UGrothIntSetoid.trans hq
    (UGrothIntSetoid.trans (UGrothIntRing.mul_congr hpow (UGrothIntSetoid.refl q))
                           (UGrothIntRing.mul_assoc ⟨p ^ (k + 1), 0⟩ ⟨p, 0⟩ q))

/-- **Universal Projective-Limit `p`-adic Integer Ring `UPadicIntCommRing p` (`ℤ_p`)**! -/
def UPadicIntCommRing (p : Nat) : USetoidCommRing (UPadicIntSetoid p) where
  zero := ⟨fun _ => UGrothIntRing.zero, fun k => (UZModSetoid (p ^ (k + 1))).refl _⟩
  one  := ⟨fun _ => UGrothIntRing.one, fun k => (UZModSetoid (p ^ (k + 1))).refl _⟩
  add  := fun x y =>
    ⟨fun k => UGrothIntRing.add (x.approx k) (y.approx k),
     fun k => (UZModCommRing (p ^ (k + 1))).add_congr (x.coherent k) (y.coherent k)⟩
  neg  := fun x =>
    ⟨fun k => UGrothIntRing.neg (x.approx k),
     fun k => (UZModCommRing (p ^ (k + 1))).neg_congr (x.coherent k)⟩
  sub  := fun x y =>
    ⟨fun k => UGrothIntRing.sub (x.approx k) (y.approx k),
     fun k => uRing_sub_congr (UZModCommRing (p ^ (k + 1))).toUSetoidRing (x.coherent k) (y.coherent k)⟩
  mul  := fun x y =>
    ⟨fun k => UGrothIntRing.mul (x.approx k) (y.approx k),
     fun k => (UZModCommRing (p ^ (k + 1))).mul_congr (x.coherent k) (y.coherent k)⟩
  add_congr      := fun hx hy k => (UZModCommRing (p ^ (k + 1))).add_congr (hx k) (hy k)
  mul_congr      := fun hx hy k => (UZModCommRing (p ^ (k + 1))).mul_congr (hx k) (hy k)
  neg_congr      := fun hx k => (UZModCommRing (p ^ (k + 1))).neg_congr (hx k)
  sub_def        := fun x y k => (UZModCommRing (p ^ (k + 1))).sub_def (x.approx k) (y.approx k)
  add_assoc      := fun _ _ _ k => (UZModCommRing (p ^ (k + 1))).add_assoc _ _ _
  add_comm       := fun _ _ k => (UZModCommRing (p ^ (k + 1))).add_comm _ _
  zero_add       := fun _ k => (UZModCommRing (p ^ (k + 1))).zero_add _
  add_zero       := fun _ k => (UZModCommRing (p ^ (k + 1))).add_zero _
  neg_add_cancel := fun _ k => (UZModCommRing (p ^ (k + 1))).neg_add_cancel _
  add_neg_cancel := fun _ k => (UZModCommRing (p ^ (k + 1))).add_neg_cancel _
  mul_assoc      := fun _ _ _ k => (UZModCommRing (p ^ (k + 1))).mul_assoc _ _ _
  mul_comm       := fun _ _ k => (UZModCommRing (p ^ (k + 1))).mul_comm _ _
  one_mul        := fun _ k => (UZModCommRing (p ^ (k + 1))).one_mul _
  mul_one        := fun _ k => (UZModCommRing (p ^ (k + 1))).mul_one _
  zero_mul       := fun _ k => (UZModCommRing (p ^ (k + 1))).zero_mul _
  mul_zero       := fun _ k => (UZModCommRing (p ^ (k + 1))).mul_zero _
  left_distrib   := fun _ _ _ k => (UZModCommRing (p ^ (k + 1))).left_distrib _ _ _
  right_distrib  := fun _ _ _ k => (UZModCommRing (p ^ (k + 1))).right_distrib _ _ _

/-- Canonical dense ring embedding `ℤ ↪ ℤ_p` (`z ↦ (z, z, z, ...)`). -/
def uIntToPadicIntHom (p : Nat) : URingHom UGrothIntRing (UPadicIntCommRing p) where
  map :=
    { toFun := fun z => ⟨fun _ => z, fun k => (UZModSetoid (p ^ (k + 1))).refl z⟩
      congr := fun h k => uQuotientRing_coarsens UGrothIntRing (uIntModIdeal (p ^ (k + 1))) h }
  map_zero := fun k => (UZModSetoid (p ^ (k + 1))).refl _
  map_one  := fun k => (UZModSetoid (p ^ (k + 1))).refl _
  map_add  := fun _ _ k => (UZModSetoid (p ^ (k + 1))).refl _
  map_mul  := fun _ _ k => (UZModSetoid (p ^ (k + 1))).refl _

/-- Canonical Residue Field Projection `ℤ_p ↠ ℤ/pℤ` (`x ↦ x_0 mod p`). -/
def uPadicResidueHom (p : Nat) : URingHom (UPadicIntCommRing p) (UZModCommRing p) where
  map :=
    { toFun := fun x => x.approx 0
      congr := fun h => (uZMod_pow_one_equiv p).mp (h 0) }
  map_zero := (UZModSetoid p).refl _
  map_one  := (UZModSetoid p).refl _
  map_add  := fun _ _ => (UZModSetoid p).refl _
  map_mul  := fun _ _ => (UZModSetoid p).refl _

/-! ### Quadratic Newton–Hensel Unit Lifting in `ℤ_p` (`UPadicIntLocalRing p hp`) -/

/-- Newton–Hensel Lifting step `u_{k+1} = u_k * (2 - x_{k+1} * u_k)` in `UGrothIntRing`! -/
def uHenselInvApprox (p : Nat) (hp : IsUPrimeNat p)
    (x : UPadicIntSeq p) (hx0 : (UPrimeField p hp).apartZero (x.approx 0)) :
    Nat → UGrothPair Nat
  | 0     => (UPrimeField p hp).inv (x.approx 0) hx0
  | k + 1 =>
    let Z := UGrothIntRing
    let uk := uHenselInvApprox p hp x hx0 k
    Z.mul uk (Z.sub ⟨2, 0⟩ (Z.mul (x.approx (k + 1)) uk))

/-- Universal algebraic identity behind Newton–Hensel lifting, proved ONCE by Rule-1 normalization:
    `1 - x * (u * (2 - x * u)) ≈ (1 - x * u) * (1 - x * u)` in EVERY `USetoidCommRing`! -/
theorem uHensel_quadratic_defect_identity {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (x u : S.Carrier) :
    let two := R.add R.one R.one
    let uNext := R.mul u (R.sub two (R.mul x u))
    let err := R.sub R.one (R.mul x u)
    S.equiv (R.sub R.one (R.mul x uNext)) (R.mul err err) :=
  let ρ := uListEnv R.zero [x, u]
  uCommRingNorm_decide R ρ
    (.sub .one (.mul (.var 0) (.mul (.var 1) (.sub (.add .one .one) (.mul (.var 0) (.var 1))))))
    (.mul (.sub .one (.mul (.var 0) (.var 1))) (.sub .one (.mul (.var 0) (.var 1))))
    (rfl : uNormRing _ = uNormRing _)

private theorem uNat_pow_succ_le_two_mul (p : Nat) :
    ∀ k : Nat, ∃ r : Nat, p ^ (2 * (k + 1)) = p ^ (k + 2) * r
  | 0 => ⟨1, (uNat_mul_one (p ^ 2)).symm⟩
  | k + 1 =>
    ⟨p ^ (k + 1), by
      -- `2 * (k + 2) = (k + 3) + (k + 1)`
      have hexp : ∀ (a b : Nat), p ^ (a + b) = (p ^ a) * (p ^ b) := fun a b => by
        induction b with
        | zero => exact (uNat_mul_one (p ^ a)).symm
        | succ b ih =>
          change (p ^ (a + b)) * p = (p ^ a) * ((p ^ b) * p)
          rw [ih]
          exact uNat_mul_assoc_aux (p ^ a) (p ^ b) p
      have h2 : 2 * (k + 2) = (k + 3) + (k + 1) :=
        let CS : UCommSemiring (DiscreteSetoid Nat) :=
          { toUSetoidSemiring := uNatSemiring, mul_comm := uNatCancellativeSemiring.mul_comm }
        uCommSemiringNorm_decide CS (uListEnv 0 [k])
          (.mul (.add .one .one) (.add (.var 0) (.add .one .one)))
          (.add (.add (.var 0) (.add (.add .one .one) .one)) (.add (.var 0) .one))
          (rfl : uNormSemiring _ = uNormSemiring _)
      rw [h2, hexp (k + 3) (k + 1)]⟩

/-- At every level `k`, Newton–Hensel approximation satisfies `x_k * u_k ≡ 1 (mod p^{k+1})`! -/
theorem uHenselInvApprox_mul_cancel (p : Nat) (hp : IsUPrimeNat p)
    (x : UPadicIntSeq p) (hx0 : (UPrimeField p hp).apartZero (x.approx 0)) :
    ∀ k : Nat,
      (UZModSetoid (p ^ (k + 1))).equiv
        (UGrothIntRing.mul (x.approx k) (uHenselInvApprox p hp x hx0 k))
        UGrothIntRing.one
  | 0 => (uZMod_pow_one_equiv p).mpr ((UPrimeField p hp).mul_inv_cancel (x.approx 0) hx0)
  | k + 1 => by
    let Z := UGrothIntRing
    let ZS := UGrothIntSetoid
    let uk := uHenselInvApprox p hp x hx0 k
    let xk1 := x.approx (k + 1)
    let uNext := Z.mul uk (Z.sub ⟨2, 0⟩ (Z.mul xk1 uk))
    -- By `ih` and coherence `x_{k+1} ≡ x_k (mod p^{k+1})`, `1 - x_{k+1} * u_k ∈ (p^{k+1})`!
    have ih := uHenselInvApprox_mul_cancel p hp x hx0 k
    have hcoh : (UZModSetoid (p ^ (k + 1))).equiv (Z.mul xk1 uk) ⟨1, 0⟩ :=
      (UZModSetoid (p ^ (k + 1))).trans
        ((UZModCommRing (p ^ (k + 1))).mul_congr (x.coherent k) ((UZModSetoid (p ^ (k + 1))).refl uk))
        ih
    let ⟨q, hq⟩ := (UZModSetoid (p ^ (k + 1))).symm hcoh
    -- `hq : 1 - x_{k+1} * u_k ≈ ⟨p^{k+1}, 0⟩ * q` in `UGrothIntRing`!
    have htwo : ZS.equiv ⟨2, 0⟩ (Z.add Z.one Z.one) := rfl
    have huNext_eq : ZS.equiv uNext (Z.mul uk (Z.sub (Z.add Z.one Z.one) (Z.mul xk1 uk))) :=
      Z.mul_congr (ZS.refl uk) (uRing_sub_congr Z.toUSetoidRing htwo (ZS.refl _))
    have hdef : ZS.equiv (Z.sub Z.one (Z.mul xk1 uNext))
                         (Z.mul (Z.sub Z.one (Z.mul xk1 uk)) (Z.sub Z.one (Z.mul xk1 uk))) :=
      ZS.trans (uRing_sub_congr Z.toUSetoidRing (ZS.refl Z.one) (Z.mul_congr (ZS.refl xk1) huNext_eq))
               (uHensel_quadratic_defect_identity Z xk1 uk)
    -- `(1 - x_{k+1} * u_k)^2 ≈ (p^{k+1} * q)^2 ≈ p^{2(k+1)} * q^2 = p^{k+2} * (r * q^2)`!
    let ⟨r, hr⟩ := uNat_pow_succ_le_two_mul p k
    have hp_sq : ZS.equiv (Z.mul ⟨p ^ (k + 1), 0⟩ ⟨p ^ (k + 1), 0⟩)
                          (Z.mul ⟨p ^ (k + 2), 0⟩ ⟨r, 0⟩) := by
      have hexp2 : (p ^ (k + 1)) * (p ^ (k + 1)) = p ^ (2 * (k + 1)) := by
        have hexp : ∀ (a b : Nat), (p ^ a) * (p ^ b) = p ^ (a + b) := fun a b => by
          induction b with
          | zero => exact uNat_mul_one (p ^ a)
          | succ b ihb =>
            change (p ^ a) * ((p ^ b) * p) = (p ^ (a + b)) * p
            rw [← uNat_mul_assoc_aux (p ^ a) (p ^ b) p, ihb]
        rw [hexp (k + 1) (k + 1)]
        have h2k : (k + 1) + (k + 1) = 2 * (k + 1) :=
          let CS : UCommSemiring (DiscreteSetoid Nat) :=
            { toUSetoidSemiring := uNatSemiring, mul_comm := uNatCancellativeSemiring.mul_comm }
          uCommSemiringNorm_decide CS (uListEnv 0 [k])
            (.add (.add (.var 0) .one) (.add (.var 0) .one))
            (.mul (.add .one .one) (.add (.var 0) .one))
            (rfl : uNormSemiring _ = uNormSemiring _)
        rw [h2k]
      change ((p ^ (k + 1)) * (p ^ (k + 1)) + 0 * 0) + ((p ^ (k + 2)) * 0 + 0 * r) =
             ((p ^ (k + 2)) * r + 0 * 0) + ((p ^ (k + 1)) * 0 + 0 * (p ^ (k + 1)))
      rw [uNat_zero_mul r, uNat_zero_mul (p ^ (k + 1)), hexp2, hr]
      rfl
    have hsq_mod : (UZModSetoid (p ^ (k + 2))).equiv Z.one (Z.mul xk1 uNext) := by
      refine ⟨Z.mul ⟨r, 0⟩ (Z.mul q q), ?_⟩
      exact ZS.trans hdef
        (ZS.trans (Z.mul_congr hq hq)
          (ZS.trans (uCommRing_mul4_swap Z ⟨p ^ (k + 1), 0⟩ q ⟨p ^ (k + 1), 0⟩ q)
            (ZS.trans (Z.mul_congr hp_sq (ZS.refl (Z.mul q q)))
                      (Z.mul_assoc ⟨p ^ (k + 2), 0⟩ ⟨r, 0⟩ (Z.mul q q)))))
    exact (UZModSetoid (p ^ (k + 2))).symm hsq_mod

/-- Coherence of Newton–Hensel sequence: `u_{k+1} ≡ u_k (mod p^{k+1})`! -/
theorem uHenselInvApprox_coherent (p : Nat) (hp : IsUPrimeNat p)
    (x : UPadicIntSeq p) (hx0 : (UPrimeField p hp).apartZero (x.approx 0)) (k : Nat) :
    (UZModSetoid (p ^ (k + 1))).equiv
      (uHenselInvApprox p hp x hx0 (k + 1))
      (uHenselInvApprox p hp x hx0 k) := by
  -- In `ℤ / p^{k+1}ℤ`, `x_{k+1} * u_k ≡ x_k * u_k ≡ 1`, so `u_k * (2 - x_{k+1} * u_k) ≡ u_k * (2 - 1) ≡ u_k`!
  let Rk := UZModCommRing (p ^ (k + 1))
  let Sk := UZModSetoid (p ^ (k + 1))
  let uk := uHenselInvApprox p hp x hx0 k
  let xk1 := x.approx (k + 1)
  have hxu1 : Sk.equiv (Rk.mul xk1 uk) Rk.one :=
    Sk.trans (Rk.mul_congr (x.coherent k) (Sk.refl uk))
             (uHenselInvApprox_mul_cancel p hp x hx0 k)
  have h2_sub_1 : Sk.equiv (Rk.sub ⟨2, 0⟩ Rk.one) Rk.one := by
    have h21 : UGrothIntSetoid.equiv (UGrothIntRing.sub ⟨2, 0⟩ ⟨1, 0⟩) ⟨1, 0⟩ := rfl
    exact uQuotientRing_coarsens UGrothIntRing (uIntModIdeal (p ^ (k + 1))) h21
  exact Sk.trans
    (Rk.mul_congr (Sk.refl uk) (uRing_sub_congr Rk.toUSetoidRing (Sk.refl ⟨2, 0⟩) hxu1))
    (Sk.trans (Rk.mul_congr (Sk.refl uk) h2_sub_1) (Rk.mul_one uk))

def uPadicIntInv (p : Nat) (hp : IsUPrimeNat p)
    (x : UPadicIntSeq p) (hx0 : (UPrimeField p hp).apartZero (x.approx 0)) : UPadicIntSeq p where
  approx   := uHenselInvApprox p hp x hx0
  coherent := uHenselInvApprox_coherent p hp x hx0

/-- **Constructive `p`-adic Integer Local Ring (`UPadicIntLocalRing p hp`)**:
    For EVERY prime `p` (`IsUPrimeNat p`), `ℤ_p` is a constructive `USetoidLocalRing` (`0` axioms)
    where `x ∈ ℤ_p` is invertible iff its mod-`p` residue `x_0` is apart from `0` in `𝔽_p`! -/
def UPadicIntLocalRing (p : Nat) (hp : IsUPrimeNat p) :
    USetoidLocalRing.{0, 0} (UPadicIntSetoid p) where
  toUSetoidCommRing := UPadicIntCommRing p
  IsUnitW := fun x => (UPrimeField p hp).apartZero (x.approx 0)
  unit_congr := fun h hx =>
    (UPrimeField p hp).apart_congr ((uZMod_pow_one_equiv p).mp (h 0)) hx
  invUnit := uPadicIntInv p hp
  invUnit_congr := fun {x y} hx hy hxy k => by
    -- Uniqueness of inverse in `UZModCommRing (p ^ (k + 1))`!
    let Rk := UZModCommRing (p ^ (k + 1))
    let Sk := UZModSetoid (p ^ (k + 1))
    let ux := uHenselInvApprox p hp x hx k
    let uy := uHenselInvApprox p hp y hy k
    have h1 : Sk.equiv ux (Rk.mul ux (Rk.mul (y.approx k) uy)) :=
      Sk.trans (Sk.symm (Rk.mul_one ux))
        (Rk.mul_congr (Sk.refl ux) (Sk.symm (uHenselInvApprox_mul_cancel p hp y hy k)))
    have h2 : Sk.equiv (Rk.mul (Rk.mul ux (y.approx k)) uy) uy :=
      Sk.trans
        (Rk.mul_congr
          (Sk.trans (Rk.mul_comm ux (y.approx k))
            (Sk.trans (Rk.mul_congr (Sk.symm (hxy k)) (Sk.refl ux))
                      (uHenselInvApprox_mul_cancel p hp x hx k)))
          (Sk.refl uy))
        (Rk.one_mul uy)
    exact Sk.trans h1 (Sk.trans (Sk.symm (Rk.mul_assoc ux (y.approx k) uy)) h2)
  one_unit := (UPrimeField p hp).one_apartZero
  zero_not_equiv_one := fun h01 =>
    (UPrimeField p hp).zero_not_equiv_one ((uZMod_pow_one_equiv p).mp (h01 0))
  mul_invUnit := fun x hx k => uHenselInvApprox_mul_cancel p hp x hx k
  local_sum := fun x y hxy => (UPrimeField p hp).apart_sum (x.approx 0) (y.approx 0) hxy

/-! ### Localization $\mathbb{Q}_p = \mathbb{Z}_p[1/p]$ (`UPadicQSetoid p`, `UPadicQCommRing p`) -/

private theorem uNat_pow_pos_of_two_le {p : Nat} (hp2 : 2 ≤ p) : ∀ k : Nat, 0 < p ^ k
  | 0     => Nat.zero_lt_succ 0
  | k + 1 => by
    change 0 < (p ^ k) * p
    have ih := uNat_pow_pos_of_two_le hp2 k
    cases hpk : p ^ k with
    | zero => rw [hpk] at ih; exact nomatch ih
    | succ m =>
      cases hp : p with
      | zero => rw [hp] at hp2; exact nomatch hp2
      | succ n => exact Nat.zero_lt_succ _


private theorem uZMod_pow_coarsen_many (p k : Nat) :
    ∀ (e : Nat) {u v : UGrothPair Nat},
      (UZModSetoid (p ^ (k + e + 1))).equiv u v →
      (UZModSetoid (p ^ (k + 1))).equiv u v
  | 0, _, _, h0     => h0
  | e + 1, _, _, he =>
    uZMod_pow_coarsen_many p k e (uZMod_pow_coarsen p (k + e) he)

private theorem uPadicInt_descend_coherent {p : Nat} (x : UPadicIntSeq p) (k : Nat) :
    ∀ d : Nat, (UZModSetoid (p ^ (k + 1))).equiv (x.approx (k + d)) (x.approx k)
  | 0     => (UZModSetoid (p ^ (k + 1))).refl (x.approx k)
  | d + 1 =>
    (UZModSetoid (p ^ (k + 1))).trans
      (uZMod_pow_coarsen_many p k d (x.coherent (k + d)))
      (uPadicInt_descend_coherent x k d)

/-- Regular submonoid `{1, p, p², p³, ...} ⊆ ℤ_p` for any `p ≥ 2` (`p` is a non-zero-divisor in `ℤ_p`!). -/
def uPowersOfPInPadicSubmonoid (p : Nat) (hp2 : 2 ≤ p) :
    URegularSubmonoid.{0, 0} (UPadicIntCommRing p) where
  Mem := fun s => { m : Nat // (UPadicIntSetoid p).equiv s
                    ((uIntToPadicIntHom p).map.toFun ⟨p ^ m, 0⟩) }
  one_mem := ⟨0, fun k => (UZModSetoid (p ^ (k + 1))).refl ⟨1, 0⟩⟩
  mul_mem := fun {s1 s2} ⟨m1, hm1⟩ ⟨m2, hm2⟩ =>
    ⟨m1 + m2, fun k => by
      let Rk := UZModCommRing (p ^ (k + 1))
      let Sk := UZModSetoid (p ^ (k + 1))
      have hpow : UGrothIntSetoid.equiv
          (UGrothIntRing.mul ⟨p ^ m1, 0⟩ ⟨p ^ m2, 0⟩) ⟨p ^ (m1 + m2), 0⟩ := by
        change ((p ^ m1) * (p ^ m2) + 0 * 0) + 0 = p ^ (m1 + m2) + ((p ^ m1) * 0 + 0 * (p ^ m2))
        rw [uNat_zero_mul (p ^ m2), ← _root_.FieldLean.Core.uNat_pow_add p m1 m2]
        rfl
      exact Sk.trans (Rk.mul_congr (hm1 k) (hm2 k))
                     (uQuotientRing_coarsens UGrothIntRing (uIntModIdeal (p ^ (k + 1))) hpow)⟩
  regular := fun {s a b} ⟨m, hm⟩ hsab k => by
    let km := k + m
    let Rkm := UZModCommRing (p ^ (km + 1))
    let Skm := UZModSetoid (p ^ (km + 1))
    have h_at_km : Skm.equiv
        (UGrothIntRing.mul ⟨p ^ m, 0⟩ (a.approx km))
        (UGrothIntRing.mul ⟨p ^ m, 0⟩ (b.approx km)) :=
      Skm.trans (Rkm.mul_congr (Skm.symm (hm km)) (Skm.refl _))
        (Skm.trans (hsab km) (Rkm.mul_congr (hm km) (Skm.refl _)))
    let ⟨q, hq⟩ := h_at_km
    have hexp : p ^ (km + 1) = (p ^ (k + 1)) * (p ^ m) := by
      have hadd : km + 1 = (k + 1) + m := by
        show (k + m) + 1 = (k + 1) + m
        rw [uNat_succ_add k m]
      rw [hadd]
      exact _root_.FieldLean.Core.uNat_pow_add p (k + 1) m
    have h_div : (UZModSetoid (p ^ (k + 1))).equiv (a.approx km) (b.approx km) := by
      refine ⟨q, ?_⟩
      let akm := a.approx km; let bkm := b.approx km
      have hpm_pos : 0 < p ^ m := uNat_pow_pos_of_two_le hp2 m
      change ((akm.pos + bkm.neg) + (p ^ (k + 1) * q.neg + 0 * q.pos)) =
             (p ^ (k + 1) * q.pos + 0 * q.neg) + (akm.neg + bkm.pos)
      rw [uNat_zero_mul q.pos, uNat_zero_mul q.neg]
      change ((akm.pos + bkm.neg) + p ^ (k + 1) * q.neg) =
             p ^ (k + 1) * q.pos + (akm.neg + bkm.pos)
      apply uNat_mul_right_cancel_pos hpm_pos
      change (((p ^ m * akm.pos + 0 * akm.neg) + (p ^ m * bkm.neg + 0 * bkm.pos)) +
              (p ^ (km + 1) * q.neg + 0 * q.pos)) =
             (p ^ (km + 1) * q.pos + 0 * q.neg) +
             ((p ^ m * akm.neg + 0 * akm.pos) + (p ^ m * bkm.pos + 0 * bkm.neg)) at hq
      rw [uNat_zero_mul, uNat_zero_mul, uNat_zero_mul, uNat_zero_mul,
          uNat_zero_mul, uNat_zero_mul, hexp] at hq
      change ((p ^ m * akm.pos + p ^ m * bkm.neg) + ((p ^ (k + 1) * p ^ m) * q.neg)) =
             ((p ^ (k + 1) * p ^ m) * q.pos) + (p ^ m * akm.neg + p ^ m * bkm.pos) at hq
      let CS : UCommSemiring (DiscreteSetoid Nat) :=
        { toUSetoidSemiring := uNatSemiring, mul_comm := uNatCancellativeSemiring.mul_comm }
      have hfac : ∀ (u v w : Nat), (p ^ m * u + p ^ m * v) + ((p ^ (k + 1) * p ^ m) * w) =
                                   ((u + v) + (p ^ (k + 1) * w)) * (p ^ m) := fun u v w =>
        uCommSemiringNorm_decide CS (uListEnv 0 [p ^ m, p ^ (k + 1), u, v, w])
          (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 3))) (.mul (.mul (.var 1) (.var 0)) (.var 4)))
          (.mul (.add (.add (.var 2) (.var 3)) (.mul (.var 1) (.var 4))) (.var 0))
          (rfl : uNormSemiring _ = uNormSemiring _)
      have hfacR : ∀ (u v w : Nat), ((p ^ (k + 1) * p ^ m) * w) + (p ^ m * u + p ^ m * v) =
                                    ((p ^ (k + 1) * w) + (u + v)) * (p ^ m) := fun u v w =>
        uCommSemiringNorm_decide CS (uListEnv 0 [p ^ m, p ^ (k + 1), u, v, w])
          (.add (.mul (.mul (.var 1) (.var 0)) (.var 4)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 3))))
          (.mul (.add (.mul (.var 1) (.var 4)) (.add (.var 2) (.var 3))) (.var 0))
          (rfl : uNormSemiring _ = uNormSemiring _)
      rw [← hfac akm.pos bkm.neg q.neg, ← hfacR akm.neg bkm.pos q.pos]
      exact hq
    exact (UZModSetoid (p ^ (k + 1))).trans
      ((UZModSetoid (p ^ (k + 1))).symm (uPadicInt_descend_coherent a k m))
      ((UZModSetoid (p ^ (k + 1))).trans h_div (uPadicInt_descend_coherent b k m))

/-- **Constructive `p`-adic Field Carrier & Ring `ℚ_p = ℤ_p[1/p]` (`UPadicQSetoid p`, `UPadicQCommRing p`)**
    for EVERY prime `p` (`IsUPrimeNat p`), uniting projective-limit `ℤ_p` with Ore localization `S⁻¹R`! -/
def UPadicQSetoid (p : Nat) (hp : IsUPrimeNat p) : SetoidCarrier.{0} :=
  ULocalizedSetoid (uPowersOfPInPadicSubmonoid p hp.two_le)

def UPadicQCommRing (p : Nat) (hp : IsUPrimeNat p) : USetoidCommRing (UPadicQSetoid p hp) :=
  ULocalizedRing (UPadicIntCommRing p) (uPowersOfPInPadicSubmonoid p hp.two_le)

/-! ## 4. Fast Dyadic Fraction Carrier `UDyadicFrac` (`ℤ[1/2]`) & `SetoidIso` with `UDyadicRat` -/

/-- Unreduced binary mantissa-exponent pair `(num, exp)` representing `num / 2^exp ∈ ℤ[1/2]`
    with `O(1)` shift and zero GCD normalization overhead. -/
structure UDyadicFrac : Type where
  num : UGrothPair Nat
  exp : Nat

@[reducible] def UDyadicFracSetoid : SetoidCarrier.{0} where
  Carrier := UDyadicFrac
  equiv   := fun a b =>
    UGrothIntSetoid.equiv
      (UGrothIntRing.mul a.num ⟨2 ^ b.exp, 0⟩)
      (UGrothIntRing.mul b.num ⟨2 ^ a.exp, 0⟩)
  refl  := fun a => UGrothIntSetoid.refl _
  symm  := fun h => UGrothIntSetoid.symm h
  trans := fun {a b c} hab hbc => by
    let Z := UGrothIntRing
    let ZS := UGrothIntSetoid
    let hb_mem : uPowersOfTwoSubmonoid.Mem ⟨2 ^ b.exp, 0⟩ := ⟨b.exp, rfl⟩
    apply uPowersOfTwoSubmonoid.regular hb_mem
    -- `⟨2^b.exp, 0⟩ * (a.num * ⟨2^c.exp, 0⟩) ≈ ⟨2^b.exp, 0⟩ * (c.num * ⟨2^a.exp, 0⟩)`
    have hL : ZS.equiv
        (Z.mul ⟨2 ^ b.exp, 0⟩ (Z.mul a.num ⟨2 ^ c.exp, 0⟩))
        (Z.mul (Z.mul a.num ⟨2 ^ b.exp, 0⟩) ⟨2 ^ c.exp, 0⟩) :=
      uCommRingNorm_decide Z (uListEnv Z.zero [⟨2 ^ b.exp, 0⟩, a.num, ⟨2 ^ c.exp, 0⟩])
        (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (.mul (.mul (.var 1) (.var 0)) (.var 2))
        (rfl : uNormRing _ = uNormRing _)
    have hM : ZS.equiv
        (Z.mul (Z.mul b.num ⟨2 ^ a.exp, 0⟩) ⟨2 ^ c.exp, 0⟩)
        (Z.mul (Z.mul b.num ⟨2 ^ c.exp, 0⟩) ⟨2 ^ a.exp, 0⟩) :=
      uCommRingNorm_decide Z (uListEnv Z.zero [b.num, ⟨2 ^ a.exp, 0⟩, ⟨2 ^ c.exp, 0⟩])
        (.mul (.mul (.var 0) (.var 1)) (.var 2))
        (.mul (.mul (.var 0) (.var 2)) (.var 1))
        (rfl : uNormRing _ = uNormRing _)
    have hR : ZS.equiv
        (Z.mul (Z.mul c.num ⟨2 ^ b.exp, 0⟩) ⟨2 ^ a.exp, 0⟩)
        (Z.mul ⟨2 ^ b.exp, 0⟩ (Z.mul c.num ⟨2 ^ a.exp, 0⟩)) :=
      uCommRingNorm_decide Z (uListEnv Z.zero [⟨2 ^ b.exp, 0⟩, c.num, ⟨2 ^ a.exp, 0⟩])
        (.mul (.mul (.var 1) (.var 0)) (.var 2))
        (.mul (.var 0) (.mul (.var 1) (.var 2)))
        (rfl : uNormRing _ = uNormRing _)
    exact ZS.trans hL
      (ZS.trans (Z.mul_congr hab (ZS.refl _))
        (ZS.trans hM
          (ZS.trans (Z.mul_congr hbc (ZS.refl _)) hR)))

/-- **Rule-5 Constructive `SetoidIso` (`UDyadicFracSetoid ≅ UDyadicRatSetoid`)**:
    Fast mantissa-exponent dyadic fractions `(num, exp)` are `0`-axiom isomorphic to the Ore
    multiplicative localization `S⁻¹ℤ = ℤ[1/2]`! -/
def uDyadicFracIsoLocalized : SetoidIso UDyadicFracSetoid UDyadicRatSetoid where
  fwd :=
    { toFun := fun d => ⟨d.num, ⟨2 ^ d.exp, 0⟩, ⟨d.exp, rfl⟩⟩
      congr := fun h => h }
  bwd :=
    { toFun := fun r => ⟨r.num, r.denMem.1⟩
      congr := fun {r1 r2} h => by
        show UGrothIntSetoid.equiv
          (UGrothIntRing.mul r1.num ⟨2 ^ r2.denMem.1, 0⟩)
          (UGrothIntRing.mul r2.num ⟨2 ^ r1.denMem.1, 0⟩)
        rw [← r2.denMem.2, ← r1.denMem.2]
        exact h }
  left_inv  := fun d => UGrothIntSetoid.refl (UGrothIntRing.mul d.num ⟨2 ^ d.exp, 0⟩)
  right_inv := fun r => by
    show UGrothIntSetoid.equiv (UGrothIntRing.mul r.num r.den) (UGrothIntRing.mul r.num ⟨2 ^ r.denMem.1, 0⟩)
    rw [← r.denMem.2]
    exact UGrothIntSetoid.refl _

/-! ## 5. Universal Univariate Polynomials, Algebraic Taylor Expansion & General Hensel's Lemma over `ℤ_p[X]` -/

/-- Horner evaluation `P(x) = c_0 + x * (c_1 + x * (...))` over ANY `USetoidCommRing R`. -/
def uUniPolyEval {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (p : List S.Carrier) (x : S.Carrier) : S.Carrier :=
  match p with
  | []      => R.zero
  | c :: cs => R.add c (R.mul x (uUniPolyEval R cs x))

/-- Formal derivative evaluation `P'(x)` via Horner product rule `(c + x Q(x))' = Q(x) + x Q'(x)`. -/
def uUniPolyDerivEval {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (p : List S.Carrier) (x : S.Carrier) : S.Carrier :=
  match p with
  | []      => R.zero
  | _ :: cs => R.add (uUniPolyEval R cs x) (R.mul x (uUniPolyDerivEval R cs x))

/-- Exact quadratic Taylor remainder `Q(a, h)` satisfying `P(a + h) ≈ P(a) + h P'(a) + h² Q(a, h)`. -/
def uUniPolyTaylorRem {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    (p : List S.Carrier) (a h : S.Carrier) : S.Carrier :=
  match p with
  | []      => R.zero
  | _ :: cs => R.add (uUniPolyDerivEval R cs a)
                     (R.mul (R.add a h) (uUniPolyTaylorRem R cs a h))

/-- Structural elementwise list relation for univariate polynomial coefficient lists (`0` axioms). -/
inductive UListRel {α : Type u} (r : α → α → Prop) : List α → List α → Prop
  | nil  : UListRel r [] []
  | cons {a b : α} {as bs : List α} : r a b → UListRel r as bs → UListRel r (a :: as) (b :: bs)

theorem uListRel_refl {α : Type u} {r : α → α → Prop} (hrefl : ∀ x, r x x) :
    ∀ l : List α, UListRel r l l
  | []      => .nil
  | x :: xs => .cons (hrefl x) (uListRel_refl hrefl xs)

theorem uUniPolyEval_congr {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    ∀ (p q : List S.Carrier),
      UListRel S.equiv p q →
      ∀ {x y : S.Carrier}, S.equiv x y →
        S.equiv (uUniPolyEval R p x) (uUniPolyEval R q y)
  | [], [], .nil, _, _, _ => S.refl R.zero
  | _ :: cs1, _ :: cs2, .cons hc hcs, _, _, hxy =>
    R.add_congr hc (R.mul_congr hxy (uUniPolyEval_congr R cs1 cs2 hcs hxy))

theorem uUniPolyDerivEval_congr {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    ∀ (p q : List S.Carrier),
      UListRel S.equiv p q →
      ∀ {x y : S.Carrier}, S.equiv x y →
        S.equiv (uUniPolyDerivEval R p x) (uUniPolyDerivEval R q y)
  | [], [], .nil, _, _, _ => S.refl R.zero
  | _ :: cs1, _ :: cs2, .cons _ hcs, _, _, hxy =>
    R.add_congr (uUniPolyEval_congr R cs1 cs2 hcs hxy)
      (R.mul_congr hxy (uUniPolyDerivEval_congr R cs1 cs2 hcs hxy))

private theorem uUniPolyEval_zmod_eq (n : Nat) :
    ∀ (p : List (UGrothPair Nat)) (x : UGrothPair Nat),
      @uUniPolyEval (UZModSetoid n) (UZModCommRing n) p x =
      @uUniPolyEval UGrothIntSetoid UGrothIntRing p x
  | [], _      => rfl
  | c :: cs, x => congrArg (fun t => UGrothIntRing.add c (UGrothIntRing.mul x t))
                           (uUniPolyEval_zmod_eq n cs x)

private theorem uUniPolyDerivEval_zmod_eq (n : Nat) :
    ∀ (p : List (UGrothPair Nat)) (x : UGrothPair Nat),
      @uUniPolyDerivEval (UZModSetoid n) (UZModCommRing n) p x =
      @uUniPolyDerivEval UGrothIntSetoid UGrothIntRing p x
  | [], _      => rfl
  | _ :: cs, x =>
    have h1 := uUniPolyEval_zmod_eq n cs x
    have h2 := uUniPolyDerivEval_zmod_eq n cs x
    show UGrothIntRing.add (@uUniPolyEval (UZModSetoid n) (UZModCommRing n) cs x)
           (UGrothIntRing.mul x (@uUniPolyDerivEval (UZModSetoid n) (UZModCommRing n) cs x)) =
         UGrothIntRing.add (@uUniPolyEval UGrothIntSetoid UGrothIntRing cs x)
           (UGrothIntRing.mul x (@uUniPolyDerivEval UGrothIntSetoid UGrothIntRing cs x))
    by rw [h1, h2]

/-- **Universal Zero-Axiom Algebraic Taylor Expansion (`uUniPoly_taylor_expand`)**:
    Over EVERY `USetoidCommRing R` (no division by 2!), `P(a + h) ≈ P(a) + h P'(a) + (h * h) Q(a, h)`. -/
theorem uUniPoly_taylor_expand {S : SetoidCarrier.{u}} (R : USetoidCommRing S) :
    ∀ (p : List S.Carrier) (a h : S.Carrier),
      S.equiv (uUniPolyEval R p (R.add a h))
              (R.add (R.add (uUniPolyEval R p a) (R.mul h (uUniPolyDerivEval R p a)))
                     (R.mul (R.mul h h) (uUniPolyTaylorRem R p a h)))
  | [], a, h =>
    uCommRingNorm_decide R (uListEnv R.zero [a, h])
      .zero
      (.add (.add .zero (.mul (.var 1) .zero)) (.mul (.mul (.var 1) (.var 1)) .zero))
      (rfl : uNormRing _ = uNormRing _)
  | c :: cs, a, h => by
    have ih := uUniPoly_taylor_expand R cs a h
    let e_cs := uUniPolyEval R cs a
    let d_cs := uUniPolyDerivEval R cs a
    let r_cs := uUniPolyTaylorRem R cs a h
    have hstep : S.equiv
        (R.add c (R.mul (R.add a h) (uUniPolyEval R cs (R.add a h))))
        (R.add c (R.mul (R.add a h)
          (R.add (R.add e_cs (R.mul h d_cs)) (R.mul (R.mul h h) r_cs)))) :=
      R.add_congr (S.refl c) (R.mul_congr (S.refl (R.add a h)) ih)
    have halg : S.equiv
        (R.add c (R.mul (R.add a h)
          (R.add (R.add e_cs (R.mul h d_cs)) (R.mul (R.mul h h) r_cs))))
        (R.add (R.add (R.add c (R.mul a e_cs)) (R.mul h (R.add e_cs (R.mul a d_cs))))
               (R.mul (R.mul h h) (R.add d_cs (R.mul (R.add a h) r_cs)))) :=
      uCommRingNorm_decide R (uListEnv R.zero [c, a, h, e_cs, d_cs, r_cs])
        (.add (.var 0) (.mul (.add (.var 1) (.var 2))
          (.add (.add (.var 3) (.mul (.var 2) (.var 4))) (.mul (.mul (.var 2) (.var 2)) (.var 5)))))
        (.add (.add (.add (.var 0) (.mul (.var 1) (.var 3)))
                    (.mul (.var 2) (.add (.var 3) (.mul (.var 1) (.var 4)))))
              (.mul (.mul (.var 2) (.var 2)) (.add (.var 4) (.mul (.add (.var 1) (.var 2)) (.var 5)))))
        (rfl : uNormRing _ = uNormRing _)
    exact S.trans hstep halg

/-- Truncate a `p`-adic polynomial `P ∈ ℤ_p[X]` to level `k` (`P_k ∈ ℤ[X]`). -/
def uPadicPolyTrunc {p : Nat} (P : List (UPadicIntSeq p)) (k : Nat) : List (UGrothPair Nat) :=
  P.map (fun c => c.approx k)

private theorem uZMod_pow_coarsen_to_one (p : Nat) :
    ∀ (k : Nat) {a b : UGrothPair Nat},
      (UZModSetoid (p ^ (k + 1))).equiv a b → (UZModSetoid p).equiv a b
  | 0, _, _, h     => (uZMod_pow_one_equiv p).mp h
  | k + 1, _, _, h => uZMod_pow_coarsen_to_one p k (uZMod_pow_coarsen p k h)

theorem uPadicPolyTrunc_coherent {p : Nat} (P : List (UPadicIntSeq p)) (k : Nat) :
    UListRel (UZModSetoid (p ^ (k + 1))).equiv
      (uPadicPolyTrunc P (k + 1)) (uPadicPolyTrunc P k) := by
  induction P with
  | nil => exact .nil
  | cons c cs ih => exact .cons (c.coherent k) ih

theorem uPadicPolyTrunc_descend {p : Nat} (P : List (UPadicIntSeq p)) (k : Nat) :
    UListRel (UZModSetoid p).equiv
      (uPadicPolyTrunc P k) (uPadicPolyTrunc P 0) := by
  induction k with
  | zero => exact uListRel_refl (UZModSetoid p).refl (uPadicPolyTrunc P 0)
  | succ k ih =>
    have hstep : UListRel (UZModSetoid p).equiv
        (uPadicPolyTrunc P (k + 1)) (uPadicPolyTrunc P k) := by
      have hc := uPadicPolyTrunc_coherent P k
      clear ih
      induction P with
      | nil => exact .nil
      | cons _ _ ihP =>
        cases hc with
        | cons h1 h2 => exact .cons (uZMod_pow_coarsen_to_one p k h1) (ihP h2)
    have htrans : ∀ {l1 l2 l3 : List (UGrothPair Nat)},
        UListRel (UZModSetoid p).equiv l1 l2 →
        UListRel (UZModSetoid p).equiv l2 l3 →
        UListRel (UZModSetoid p).equiv l1 l3 := by
      intro l1 l2 l3 h12
      induction h12 generalizing l3 with
      | nil => intro h23; cases h23; exact .nil
      | cons ha _ ih12 =>
        intro h23
        cases h23 with
        | cons hb htail => exact .cons ((UZModSetoid p).trans ha hb) (ih12 htail)
    exact htrans hstep ih

theorem uPadicIntEval_approx {p : Nat} (P : List (UPadicIntSeq p)) (x : UPadicIntSeq p) (k : Nat) :
    (uUniPolyEval (UPadicIntCommRing p) P x).approx k =
    @uUniPolyEval UGrothIntSetoid UGrothIntRing (uPadicPolyTrunc P k) (x.approx k) := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    change UGrothIntRing.add (c.approx k) (UGrothIntRing.mul (x.approx k) ((uUniPolyEval (UPadicIntCommRing p) cs x).approx k)) =
           UGrothIntRing.add (c.approx k) (UGrothIntRing.mul (x.approx k) (@uUniPolyEval UGrothIntSetoid UGrothIntRing (uPadicPolyTrunc cs k) (x.approx k)))
    rw [ih]

/-- General constant-slope Newton–Hensel sequence for ANY `P ∈ ℤ_p[X]` and simple root `a_0 (mod p)`:
    `a_{k+1} = a_k - P_{k+1}(a_k) * u_0`, where `u_0 = (P'_0(a_0))⁻¹ ∈ 𝔽_p`! -/
def uPadicHenselSeq (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a0 : UGrothPair Nat)
    (hderiv0 : (UPrimeField p hp).apartZero
      (uUniPolyDerivEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0)) :
    Nat → UGrothPair Nat
  | 0     => a0
  | k + 1 =>
    let Z := UGrothIntRing
    let u0 := (UPrimeField p hp).inv
      (uUniPolyDerivEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0) hderiv0
    let ak := uPadicHenselSeq p hp P a0 hderiv0 k
    Z.sub ak (Z.mul (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) ak) u0)

private theorem uZMod_equiv_zero_of_mul_p_pow {p k : Nat} {a b : UGrothPair Nat}
    (ha : (UZModSetoid (p ^ (k + 1))).equiv a UGrothIntRing.zero)
    (hb : (UZModSetoid p).equiv b UGrothIntRing.zero) :
    (UZModSetoid (p ^ (k + 2))).equiv (UGrothIntRing.mul a b) UGrothIntRing.zero := by
  let Z := UGrothIntRing
  let ZS := UGrothIntSetoid
  let ⟨qa, hqa⟩ := ha
  let ⟨qb, hqb⟩ := hb
  have ha_eq : ZS.equiv a (Z.mul ⟨p ^ (k + 1), 0⟩ qa) :=
    ZS.trans
      (uCommRingNorm_decide Z (uListEnv Z.zero [a]) (.var 0) (.sub (.var 0) .zero)
        (rfl : uNormRing _ = uNormRing _))
      hqa
  have hb_eq : ZS.equiv b (Z.mul ⟨p, 0⟩ qb) :=
    ZS.trans
      (uCommRingNorm_decide Z (uListEnv Z.zero [b]) (.var 0) (.sub (.var 0) .zero)
        (rfl : uNormRing _ = uNormRing _))
      hqb
  have hpow : ZS.equiv (Z.mul ⟨p ^ (k + 1), 0⟩ ⟨p, 0⟩) ⟨p ^ (k + 2), 0⟩ := by
    change ((p ^ (k + 1)) * p + 0 * 0) + 0 = p ^ (k + 2) + ((p ^ (k + 1)) * 0 + 0 * p)
    rw [uNat_zero_mul p]
    rfl
  refine ⟨Z.mul qa qb, ?_⟩
  have hsub : ZS.equiv (Z.sub (Z.mul a b) Z.zero) (Z.mul a b) :=
    uCommRingNorm_decide Z (uListEnv Z.zero [a, b])
      (.sub (.mul (.var 0) (.var 1)) .zero) (.mul (.var 0) (.var 1))
      (rfl : uNormRing _ = uNormRing _)
  have hswap : ZS.equiv
      (Z.mul (Z.mul ⟨p ^ (k + 1), 0⟩ qa) (Z.mul ⟨p, 0⟩ qb))
      (Z.mul (Z.mul ⟨p ^ (k + 1), 0⟩ ⟨p, 0⟩) (Z.mul qa qb)) :=
    uCommRingNorm_decide Z (uListEnv Z.zero [⟨p ^ (k + 1), 0⟩, qa, ⟨p, 0⟩, qb])
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
      (rfl : uNormRing _ = uNormRing _)
  exact ZS.trans hsub
    (ZS.trans (Z.mul_congr ha_eq hb_eq)
      (ZS.trans hswap (Z.mul_congr hpow (ZS.refl (Z.mul qa qb)))))

private theorem uZMod_equiv_zero_sq_pow {p k : Nat} {h : UGrothPair Nat}
    (hh : (UZModSetoid (p ^ (k + 1))).equiv h UGrothIntRing.zero) :
    (UZModSetoid (p ^ (k + 2))).equiv (UGrothIntRing.mul h h) UGrothIntRing.zero :=
  uZMod_equiv_zero_of_mul_p_pow hh (uZMod_pow_coarsen_to_one p k hh)

/-- Simultaneous induction proving at every precision `k`:
    (1) `P_k(a_k) ≡ 0 (mod p^{k+1})`, and (2) `a_k ≡ a_0 (mod p)`. -/
theorem uPadicHenselSeq_spec (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a0 : UGrothPair Nat)
    (hroot0 : (UZModSetoid p).equiv
      (uUniPolyEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0) UGrothIntRing.zero)
    (hderiv0 : (UPrimeField p hp).apartZero
      (uUniPolyDerivEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0)) :
    ∀ k : Nat,
      (UZModSetoid (p ^ (k + 1))).equiv
        (@uUniPolyEval UGrothIntSetoid UGrothIntRing (uPadicPolyTrunc P k) (uPadicHenselSeq p hp P a0 hderiv0 k))
        UGrothIntRing.zero ∧
      (UZModSetoid p).equiv (uPadicHenselSeq p hp P a0 hderiv0 k) a0
  | 0 =>
    ⟨by
      rw [← uUniPolyEval_zmod_eq p]
      exact (uZMod_pow_one_equiv p).mpr hroot0,
     (UZModSetoid p).refl a0⟩
  | k + 1 => by
    let Z := UGrothIntRing
    let ZS := UGrothIntSetoid
    let Sk := UZModSetoid (p ^ (k + 1))
    let Sk1 := UZModSetoid (p ^ (k + 2))
    let Rk := UZModCommRing (p ^ (k + 1))
    let Rk1 := UZModCommRing (p ^ (k + 2))
    let Sp := UZModSetoid p
    let Rp := UZModCommRing p
    let ih := uPadicHenselSeq_spec p hp P a0 hroot0 hderiv0 k
    let ak := uPadicHenselSeq p hp P a0 hderiv0 k
    let u0 := (UPrimeField p hp).inv
      (uUniPolyDerivEval Rp (uPadicPolyTrunc P 0) a0) hderiv0
    let pk1_ak := @uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) ak
    let hstep := Z.neg (Z.mul pk1_ak u0)
    have hpk1_zero : Sk.equiv pk1_ak Z.zero := by
      have hcongr := uUniPolyEval_congr Rk (uPadicPolyTrunc P (k + 1)) (uPadicPolyTrunc P k)
        (uPadicPolyTrunc_coherent P k) (Sk.refl ak)
      rw [uUniPolyEval_zmod_eq, uUniPolyEval_zmod_eq] at hcongr
      exact Sk.trans hcongr ih.1
    have hh_zero : Sk.equiv hstep Z.zero :=
      Sk.trans (Rk.neg_congr (Sk.trans (Rk.mul_congr hpk1_zero (Sk.refl u0)) (Rk.zero_mul u0)))
               (uRing_neg_zero Rk.toUSetoidRing)
    have hak1_eq : ZS.equiv (uPadicHenselSeq p hp P a0 hderiv0 (k + 1)) (Z.add ak hstep) :=
      Z.sub_def ak (Z.mul pk1_ak u0)
    have hak1_mod_p : Sp.equiv (uPadicHenselSeq p hp P a0 hderiv0 (k + 1)) a0 :=
      Sp.trans (uQuotientRing_coarsens Z (uIntModIdeal p) hak1_eq)
        (Sp.trans (Rp.add_congr ih.2 (uZMod_pow_coarsen_to_one p k hh_zero))
          (Rp.add_zero a0))
    let dpk1_ak := @uUniPolyDerivEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) ak
    have hd_mod_p : Sp.equiv dpk1_ak (uUniPolyDerivEval Rp (uPadicPolyTrunc P 0) a0) := by
      have hcongr := uUniPolyDerivEval_congr Rp (uPadicPolyTrunc P (k + 1)) (uPadicPolyTrunc P 0)
        (uPadicPolyTrunc_descend P (k + 1)) ih.2
      rw [uUniPolyDerivEval_zmod_eq] at hcongr
      exact hcongr
    have h1_sub_mod_p : Sp.equiv (Z.sub Z.one (Z.mul u0 dpk1_ak)) Z.zero :=
      Sp.trans
        (uRing_sub_congr Rp.toUSetoidRing (Sp.refl Z.one)
          (Sp.trans (Rp.mul_congr (Sp.refl u0) hd_mod_p)
            (Sp.trans (Rp.mul_comm u0 _)
              ((UPrimeField p hp).mul_inv_cancel _ hderiv0))))
        (Sp.trans (Rp.sub_def Z.one Z.one) (Rp.add_neg_cancel Z.one))
    let Qrem := uUniPolyTaylorRem Z (uPadicPolyTrunc P (k + 1)) ak hstep
    have htaylor : ZS.equiv
        (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) (Z.add ak hstep))
        (Z.add (Z.mul pk1_ak (Z.sub Z.one (Z.mul u0 dpk1_ak)))
               (Z.mul (Z.mul hstep hstep) Qrem)) :=
      ZS.trans (uUniPoly_taylor_expand Z (uPadicPolyTrunc P (k + 1)) ak hstep)
        (uCommRingNorm_decide Z (uListEnv Z.zero [pk1_ak, u0, dpk1_ak, Qrem])
          (.add (.add (.var 0) (.mul (.neg (.mul (.var 0) (.var 1))) (.var 2)))
                (.mul (.mul (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 1)))) (.var 3)))
          (.add (.mul (.var 0) (.sub .one (.mul (.var 1) (.var 2))))
                (.mul (.mul (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 1)))) (.var 3)))
          (rfl : uNormRing _ = uNormRing _))
    have hterm1 : Sk1.equiv (Z.mul pk1_ak (Z.sub Z.one (Z.mul u0 dpk1_ak))) Z.zero :=
      uZMod_equiv_zero_of_mul_p_pow hpk1_zero h1_sub_mod_p
    have hterm2 : Sk1.equiv (Z.mul (Z.mul hstep hstep) Qrem) Z.zero :=
      Sk1.trans (Rk1.mul_congr (uZMod_equiv_zero_sq_pow hh_zero) (Sk1.refl Qrem))
                (Rk1.zero_mul Qrem)
    have heval_zero : Sk1.equiv
        (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) (uPadicHenselSeq p hp P a0 hderiv0 (k + 1)))
        Z.zero := by
      have hcongr := uUniPolyEval_congr Rk1 (uPadicPolyTrunc P (k + 1)) (uPadicPolyTrunc P (k + 1))
        (uListRel_refl Sk1.refl (uPadicPolyTrunc P (k + 1)))
        (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (k + 2))) hak1_eq)
      rw [uUniPolyEval_zmod_eq, uUniPolyEval_zmod_eq] at hcongr
      exact Sk1.trans hcongr
        (Sk1.trans (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (k + 2))) htaylor)
          (Sk1.trans (Rk1.add_congr hterm1 hterm2) (Rk1.add_zero Z.zero)))
    exact ⟨heval_zero, hak1_mod_p⟩

/-- **General Arbitrary-Degree Polynomial Hensel Root in `ℤ_p` (`uPadicHenselRoot`)** (`0` axioms)! -/
def uPadicHenselRoot (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a0 : UGrothPair Nat)
    (hroot0 : (UZModSetoid p).equiv
      (uUniPolyEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0) UGrothIntRing.zero)
    (hderiv0 : (UPrimeField p hp).apartZero
      (uUniPolyDerivEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0)) :
    UPadicIntSeq p where
  approx := uPadicHenselSeq p hp P a0 hderiv0
  coherent := fun k => by
    let Z := UGrothIntRing
    let Sk := UZModSetoid (p ^ (k + 1))
    let Rk := UZModCommRing (p ^ (k + 1))
    let ak := uPadicHenselSeq p hp P a0 hderiv0 k
    let u0 := (UPrimeField p hp).inv
      (uUniPolyDerivEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0) hderiv0
    have hpk1_zero : Sk.equiv (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) ak) Z.zero := by
      have hcongr := uUniPolyEval_congr Rk (uPadicPolyTrunc P (k + 1)) (uPadicPolyTrunc P k)
        (uPadicPolyTrunc_coherent P k) (Sk.refl ak)
      rw [uUniPolyEval_zmod_eq, uUniPolyEval_zmod_eq] at hcongr
      exact Sk.trans hcongr (uPadicHenselSeq_spec p hp P a0 hroot0 hderiv0 k).1
    exact Sk.trans
      (uRing_sub_congr Rk.toUSetoidRing (Sk.refl ak)
        (Sk.trans (Rk.mul_congr hpk1_zero (Sk.refl u0)) (Rk.zero_mul u0)))
      (Sk.trans (Rk.sub_def ak Z.zero)
        (Sk.trans (Rk.add_congr (Sk.refl ak) (uRing_neg_zero Rk.toUSetoidRing)) (Rk.add_zero ak)))

/-- **General Polynomial Hensel's Lemma — Root Verification (`uPadicHenselRoot_eval_zero`)**:
    The lifted `p`-adic root satisfies `P(r) ≈ 0` identically in `UPadicIntCommRing p` (`ℤ_p`)! -/
theorem uPadicHenselRoot_eval_zero (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a0 : UGrothPair Nat)
    (hroot0 : (UZModSetoid p).equiv
      (uUniPolyEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0) UGrothIntRing.zero)
    (hderiv0 : (UPrimeField p hp).apartZero
      (uUniPolyDerivEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0)) :
    (UPadicIntSetoid p).equiv
      (uUniPolyEval (UPadicIntCommRing p) P (uPadicHenselRoot p hp P a0 hroot0 hderiv0))
      (UPadicIntCommRing p).zero := fun k => by
  rw [uPadicIntEval_approx]
  exact (uPadicHenselSeq_spec p hp P a0 hroot0 hderiv0 k).1

/-- **General Polynomial Hensel's Lemma — Uniqueness (`uPadicHenselRoot_unique`)**:
    Any `b ∈ ℤ_p` with `P(b) ≈ 0` and `b_0 ≡ a_0 (mod p)` is `ℤ_p`-equal to `uPadicHenselRoot`! -/
theorem uPadicHenselRoot_unique (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a0 : UGrothPair Nat)
    (hroot0 : (UZModSetoid p).equiv
      (uUniPolyEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0) UGrothIntRing.zero)
    (hderiv0 : (UPrimeField p hp).apartZero
      (uUniPolyDerivEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0))
    (b : UPadicIntSeq p)
    (hb_root : (UPadicIntSetoid p).equiv (uUniPolyEval (UPadicIntCommRing p) P b) (UPadicIntCommRing p).zero)
    (hb_mod0 : (UZModSetoid p).equiv (b.approx 0) a0) :
    (UPadicIntSetoid p).equiv b (uPadicHenselRoot p hp P a0 hroot0 hderiv0) := fun k => by
  let r := uPadicHenselRoot p hp P a0 hroot0 hderiv0
  let Z := UGrothIntRing
  let ZS := UGrothIntSetoid
  let u0 := (UPrimeField p hp).inv
    (uUniPolyDerivEval (UZModCommRing p) (uPadicPolyTrunc P 0) a0) hderiv0
  induction k with
  | zero => exact (uZMod_pow_one_equiv p).mpr hb_mod0
  | succ k ih =>
    let Sk := UZModSetoid (p ^ (k + 1))
    let Sk1 := UZModSetoid (p ^ (k + 2))
    let Rk := UZModCommRing (p ^ (k + 1))
    let Rk1 := UZModCommRing (p ^ (k + 2))
    let Sp := UZModSetoid p
    let Rp := UZModCommRing p
    let bk1 := b.approx (k + 1)
    let rk1 := r.approx (k + 1)
    let h := Z.sub bk1 rk1
    have hbk1_rk1 : Sk.equiv bk1 rk1 :=
      Sk.trans (b.coherent k) (Sk.trans ih (Sk.symm (r.coherent k)))
    have hh_zero : Sk.equiv h Z.zero :=
      Sk.trans (uRing_sub_congr Rk.toUSetoidRing hbk1_rk1 (Sk.refl rk1))
        (Sk.trans (Rk.sub_def rk1 rk1) (Rk.add_neg_cancel rk1))
    have hbk1_eq : ZS.equiv bk1 (Z.add rk1 h) :=
      uCommRingNorm_decide Z (uListEnv Z.zero [bk1, rk1])
        (.var 0) (.add (.var 1) (.sub (.var 0) (.var 1)))
        (rfl : uNormRing _ = uNormRing _)
    have hPb_zero : Sk1.equiv (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) bk1) Z.zero := by
      have hb_k1 := hb_root (k + 1)
      rw [uPadicIntEval_approx] at hb_k1
      exact hb_k1
    have hPr_zero : Sk1.equiv (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) rk1) Z.zero :=
      (uPadicHenselSeq_spec p hp P a0 hroot0 hderiv0 (k + 1)).1
    let dPr := @uUniPolyDerivEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) rk1
    let Qrem := uUniPolyTaylorRem Z (uPadicPolyTrunc P (k + 1)) rk1 h
    have htaylor_mod : Sk1.equiv
        (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) bk1)
        (Z.add (Z.add (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (k + 1)) rk1) (Z.mul h dPr))
               (Z.mul (Z.mul h h) Qrem)) := by
      have hcongr := uUniPolyEval_congr Rk1 (uPadicPolyTrunc P (k + 1)) (uPadicPolyTrunc P (k + 1))
        (uListRel_refl Sk1.refl (uPadicPolyTrunc P (k + 1)))
        (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (k + 2))) hbk1_eq)
      rw [uUniPolyEval_zmod_eq, uUniPolyEval_zmod_eq] at hcongr
      exact Sk1.trans hcongr
        (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (k + 2)))
          (uUniPoly_taylor_expand Z (uPadicPolyTrunc P (k + 1)) rk1 h))
    have h_hdPr_zero : Sk1.equiv (Z.mul h dPr) Z.zero :=
      Sk1.trans
        (Sk1.symm (Sk1.trans (Rk1.add_congr (Sk1.trans (Rk1.add_congr hPr_zero (Sk1.refl _)) (Rk1.zero_add _))
                                           (Sk1.trans (Rk1.mul_congr (uZMod_equiv_zero_sq_pow hh_zero) (Sk1.refl Qrem))
                                                      (Rk1.zero_mul Qrem)))
                             (Rk1.add_zero _)))
        (Sk1.trans (Sk1.symm htaylor_mod) hPb_zero)
    have hrk1_mod_p : Sp.equiv rk1 a0 :=
      (uPadicHenselSeq_spec p hp P a0 hroot0 hderiv0 (k + 1)).2
    have hd_mod_p : Sp.equiv dPr (uUniPolyDerivEval Rp (uPadicPolyTrunc P 0) a0) := by
      have hcongr := uUniPolyDerivEval_congr Rp (uPadicPolyTrunc P (k + 1)) (uPadicPolyTrunc P 0)
        (uPadicPolyTrunc_descend P (k + 1)) hrk1_mod_p
      rw [uUniPolyDerivEval_zmod_eq] at hcongr
      exact hcongr
    have h1_sub_mod_p : Sp.equiv (Z.sub Z.one (Z.mul u0 dPr)) Z.zero :=
      Sp.trans
        (uRing_sub_congr Rp.toUSetoidRing (Sp.refl Z.one)
          (Sp.trans (Rp.mul_congr (Sp.refl u0) hd_mod_p)
            (Sp.trans (Rp.mul_comm u0 _)
              ((UPrimeField p hp).mul_inv_cancel _ hderiv0))))
        (Sp.trans (Rp.sub_def Z.one Z.one) (Rp.add_neg_cancel Z.one))
    have hh_prod_zero : Sk1.equiv (Z.mul h (Z.sub Z.one (Z.mul u0 dPr))) Z.zero :=
      uZMod_equiv_zero_of_mul_p_pow hh_zero h1_sub_mod_p
    have hh_decomp : ZS.equiv h
        (Z.add (Z.mul h (Z.sub Z.one (Z.mul u0 dPr))) (Z.mul u0 (Z.mul h dPr))) :=
      uCommRingNorm_decide Z (uListEnv Z.zero [h, u0, dPr])
        (.var 0)
        (.add (.mul (.var 0) (.sub .one (.mul (.var 1) (.var 2))))
              (.mul (.var 1) (.mul (.var 0) (.var 2))))
        (rfl : uNormRing _ = uNormRing _)
    have hh_zero_k1 : Sk1.equiv h Z.zero :=
      Sk1.trans (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (k + 2))) hh_decomp)
        (Sk1.trans (Rk1.add_congr hh_prod_zero
          (Sk1.trans (Rk1.mul_congr (Sk1.refl u0) h_hdPr_zero) (Rk1.mul_zero u0)))
          (Rk1.add_zero Z.zero))
    exact Sk1.trans (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (k + 2))) hbk1_eq)
      (Sk1.trans (Rk1.add_congr (Sk1.refl rk1) hh_zero_k1) (Rk1.add_zero rk1))

/-- Concrete Zero-Axiom Number-Theoretic Witness: `√2 ∈ ℤ_7` lifted from `3² ≡ 2 (mod 7)`! -/
def uPadicPolyXSqSub2 (p : Nat) : List (UPadicIntSeq p) :=
  [(uIntToPadicIntHom p).map.toFun ⟨0, 2⟩,
   (uIntToPadicIntHom p).map.toFun ⟨0, 0⟩,
   (uIntToPadicIntHom p).map.toFun ⟨1, 0⟩]

theorem uPadicSqrt2InZ7_root0 :
    (UZModSetoid 7).equiv
      (uUniPolyEval (UZModCommRing 7) (uPadicPolyTrunc (uPadicPolyXSqSub2 7) 0) ⟨3, 0⟩)
      UGrothIntRing.zero :=
  ⟨⟨1, 0⟩, rfl⟩

def uPadicSqrt2InZ7_deriv0 :
    (UPrimeField 7 isUPrime_7).apartZero
      (uUniPolyDerivEval (UZModCommRing 7) (uPadicPolyTrunc (uPadicPolyXSqSub2 7) 0) ⟨3, 0⟩) :=
  ⟨Nat.zero_lt_succ 5⟩

def uPadicSqrt2InZ7 : UPadicIntSeq 7 :=
  uPadicHenselRoot 7 isUPrime_7 (uPadicPolyXSqSub2 7) ⟨3, 0⟩
    uPadicSqrt2InZ7_root0 uPadicSqrt2InZ7_deriv0

/-- Certified `p`-adic square root of `2` in `ℤ_7`: `uPadicSqrt2InZ7 * uPadicSqrt2InZ7 ≈ 2` in `ℤ_7`! -/
theorem uPadicSqrt2InZ7_sq_eq_two :
    (UPadicIntSetoid 7).equiv
      ((UPadicIntCommRing 7).mul uPadicSqrt2InZ7 uPadicSqrt2InZ7)
      ((uIntToPadicIntHom 7).map.toFun ⟨2, 0⟩) := by
  let R := UPadicIntCommRing 7
  let S := UPadicIntSetoid 7
  let r := uPadicSqrt2InZ7
  have hroot := uPadicHenselRoot_eval_zero 7 isUPrime_7 (uPadicPolyXSqSub2 7) ⟨3, 0⟩
    uPadicSqrt2InZ7_root0 uPadicSqrt2InZ7_deriv0
  have heval : S.equiv
      (uUniPolyEval R (uPadicPolyXSqSub2 7) r)
      (R.sub (R.mul r r) ((uIntToPadicIntHom 7).map.toFun ⟨2, 0⟩)) := fun k =>
    uQuotientRing_coarsens UGrothIntRing (uIntModIdeal (7 ^ (k + 1)))
      (uCommRingNorm_decide UGrothIntRing (uListEnv UGrothIntRing.zero [r.approx k, ⟨2, 0⟩])
        (.add (.neg (.var 1)) (.mul (.var 0) (.add .zero (.mul (.var 0) (.add .one (.mul (.var 0) .zero))))))
        (.sub (.mul (.var 0) (.var 0)) (.var 1))
        (rfl : uNormRing _ = uNormRing _))
  have hsub0 : S.equiv (R.sub (R.mul r r) ((uIntToPadicIntHom 7).map.toFun ⟨2, 0⟩)) R.zero :=
    S.trans (S.symm heval) hroot
  exact S.trans
    (uCommRingNorm_decide R (uListEnv R.zero [r, (uIntToPadicIntHom 7).map.toFun ⟨2, 0⟩])
      (.mul (.var 0) (.var 0))
      (.add (.sub (.mul (.var 0) (.var 0)) (.var 1)) (.var 1))
      (rfl : uNormRing _ = uNormRing _))
    (S.trans (R.add_congr hsub0 (S.refl _)) (R.zero_add _))

/-! ## 6. Full General-Valuation Hensel's Lemma (`‖P(a₀)‖_p < ‖P'(a₀)‖_p²`) & Certified `√17 ∈ ℤ_2` (`0` Axioms) -/

/-- Exact constructive signed integer division by `m : Nat` using fuel-bounded `uDiv` (`0` axioms). -/
def uGrothExactDiv (x : UGrothPair Nat) (m : Nat) : UGrothPair Nat :=
  if x.neg ≤ x.pos then ⟨uDiv (x.pos - x.neg) m, 0⟩
  else ⟨0, uDiv (x.neg - x.pos) m⟩

private theorem uNat_le_of_not_le {a b : Nat} (h : ¬(a ≤ b)) : b ≤ a :=
  match Nat.le_total b a with
  | Or.inl hba => hba
  | Or.inr hab => nomatch h hab

private theorem uNat_mul_add_one_loc (m q k : Nat) : m * (q + (k + 1)) = m * q + (m * k + m) := by
  have h1 : m * (q + (k + 1)) = m * q + m * (k + 1) :=
    uNatSemiring.left_distrib m q (k + 1)
  rw [h1]
  rfl

private theorem uNat_hensel_exp_identities (d n : Nat) :
    (2 * d + n + 1 = d + (d + n + 1)) ∧
    (d + ((d + n + 1) + 1) = 2 * d + n + 2) ∧
    ((d + n + 1) + (d + 1) = 2 * d + n + 2) ∧
    ((d + n + 1) + (d + n + 1) = (2 * d + n + 2) + n) ∧
    (2 * d + n + 2 = d + (d + n + 2)) := by
  have h2d : 2 * d = d + d := by
    induction d with
    | zero => rfl
    | succ k ih =>
      change 2 * k + 2 = (k + 1) + (k + 1)
      rw [ih, ← uNat_add_assoc (k + 1) k 1, uNat_add_assoc k 1 k, uNat_add_comm 1 k,
          ← uNat_add_assoc k k 1, uNat_add_assoc (k + k) 1 1]
  have ht2 : (d + n + 1) + (d + 1) = 2 * d + n + 2 := by
    rw [h2d, ← uNat_add_assoc (d + n + 1) d 1, uNat_add_assoc d n 1,
        uNat_add_assoc d (n + 1) d, uNat_add_comm (n + 1) d,
        ← uNat_add_assoc d d (n + 1), ← uNat_add_assoc (d + d) n 1,
        uNat_add_assoc (d + d + n) 1 1]
  refine ⟨by rw [h2d, uNat_add_assoc d d n, uNat_add_assoc d (d + n) 1],
          by rw [h2d, uNat_add_assoc d d n, uNat_add_assoc d (d + n) 2],
          ht2,
          by rw [← ht2, ← uNat_add_assoc (d + n + 1) (d + n) 1,
                 ← uNat_add_assoc (d + n + 1) d n, uNat_add_assoc (d + n + 1 + d) n 1,
                 uNat_add_comm n 1, ← uNat_add_assoc (d + n + 1 + d) 1 n,
                 uNat_add_assoc (d + n + 1) d 1],
          by rw [h2d, uNat_add_assoc d d n, uNat_add_assoc d (d + n) 2]⟩

private theorem uNat_exp_dn_d1 (d n : Nat) : (d + n) + (d + 1) = 2 * d + n + 1 := by
  have h2d : 2 * d = d + d := by
    induction d with
    | zero => rfl
    | succ k ih =>
      change 2 * k + 2 = (k + 1) + (k + 1)
      rw [ih, ← uNat_add_assoc (k + 1) k 1, uNat_add_assoc k 1 k, uNat_add_comm 1 k,
          ← uNat_add_assoc k k 1, uNat_add_assoc (k + k) 1 1]
  rw [h2d, ← uNat_add_assoc (d + n) d 1, uNat_add_assoc d n d, uNat_add_comm n d,
      ← uNat_add_assoc d d n]

private theorem uNat_exp_dn1_d (d n : Nat) : (d + n + 1) + d = 2 * d + n + 1 := by
  rw [uNat_add_comm (d + n + 1) d, ← (uNat_hensel_exp_identities d n).1]

private theorem uNat_d_le_2dn1 (d n : Nat) : d ≤ 2 * d + n + 1 := by
  rw [(uNat_hensel_exp_identities d n).1]
  exact Nat.le_add_right d (d + n + 1)

private theorem uNat_hensel_arith_helpers :
    (∀ {a b c : Nat}, a + c = b + c → a = b) ∧
    (∀ {a b : Nat}, b ≤ a → (a - b) + b = a) ∧
    (∀ {a b c : Nat}, a + c ≤ b + c → a ≤ b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    induction c with
    | zero => exact fun h => h
    | succ _ ih => exact fun h => ih (Nat.succ.inj h)
  · intro a b
    induction b generalizing a with
    | zero => exact fun _ => rfl
    | succ b ih =>
      cases a with
      | zero => exact fun h => nomatch h
      | succ a =>
        intro h
        change ((a + 1) - (b + 1) + b) + 1 = a + 1
        rw [uNat_succ_sub_succ a b]
        exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))
  · intro a b c
    induction c with
    | zero => exact fun h => h
    | succ _ ih => exact fun h => ih (Nat.le_of_succ_le_succ h)

private theorem uNat_euclid_exact_of_dvd {m q1 q2 r : Nat}
    (hr : r < m) (heq : m * q1 + r = m * q2) : r = 0 ∧ q1 = q2 := by
  have ⟨addRightCancel, subAddCancel, leAddRightCancel⟩ := uNat_hensel_arith_helpers
  have h1 : ∀ k : Nat, m * q1 + r = m * (q1 + k) → r = 0 ∧ k = 0 := by
    intro k hk
    cases k with
    | zero => exact ⟨addRightCancel (by rw [uNat_add_comm r (m * q1), uNat_add_comm 0 (m * q1)]; exact hk), rfl⟩
    | succ k' =>
      have hge : m * q1 + m ≤ m * (q1 + (k' + 1)) := by
        rw [uNat_mul_add_one_loc m q1 k']
        have hkm : m ≤ m * k' + m := by
          rw [uNat_add_comm (m * k') m]
          exact Nat.le_add_right m (m * k')
        exact Nat.add_le_add_left hkm (m * q1)
      rw [← hk] at hge
      have hm_le_r : m ≤ r :=
        leAddRightCancel (by rw [uNat_add_comm m (m * q1), uNat_add_comm r (m * q1)]; exact hge)
      exact nomatch Nat.not_le_of_gt hr hm_le_r
  match Nat.le_total q1 q2 with
  | Or.inl h12 =>
    have hdiff : q1 + (q2 - q1) = q2 := by
      rw [uNat_add_comm]; exact subAddCancel h12
    have heq' : m * q1 + r = m * (q1 + (q2 - q1)) := by rw [hdiff]; exact heq
    have hres := h1 (q2 - q1) heq'
    rw [hres.2] at hdiff
    exact ⟨hres.1, hdiff⟩
  | Or.inr h21 =>
    have hdiff : q2 + (q1 - q2) = q1 := by
      rw [uNat_add_comm]; exact subAddCancel h21
    cases hsub : q1 - q2 with
    | zero =>
      rw [hsub] at hdiff
      have hq21 : q2 = q1 := hdiff
      have heq' : m * q2 + r = m * q2 + 0 := by rw [← hq21] at heq; exact heq
      exact ⟨addRightCancel (by rw [uNat_add_comm r (m * q2), uNat_add_comm 0 (m * q2)]; exact heq'), hdiff.symm⟩
    | succ k' =>
      rw [hsub] at hdiff
      have hge : m * q2 + m ≤ m * q1 := by
        rw [← hdiff, uNat_mul_add_one_loc m q2 k']
        have hkm : m ≤ m * k' + m := by
          rw [uNat_add_comm (m * k') m]
          exact Nat.le_add_right m (m * k')
        exact Nat.add_le_add_left hkm (m * q2)
      have hlt : m * q2 < m * q1 + r := by
        have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm0 (m * q2)) hge)
          (Nat.le_add_right (m * q1) r)
      rw [heq] at hlt
      exact nomatch Nat.lt_irrefl _ hlt

private theorem uNat_mul_le_cancel_pos {m a b : Nat} (hm : 0 < m) (h : m * a ≤ m * b) : a ≤ b := by
  have ⟨_, subAddCancel, _⟩ := uNat_hensel_arith_helpers
  match Nat.le_total a b with
  | Or.inl hab => exact hab
  | Or.inr hba =>
    have hdiff : b + (a - b) = a := by
      rw [uNat_add_comm]; exact subAddCancel hba
    cases hsub : a - b with
    | zero =>
      rw [hsub] at hdiff; rw [← hdiff]; exact Nat.le_refl b
    | succ k =>
      rw [hsub] at hdiff
      have hgt : m * b < m * a := by
        rw [← hdiff, uNat_mul_add_one_loc m b k]
        have hpos : 0 < m * k + m := Nat.lt_of_lt_of_le hm (by
          rw [uNat_add_comm]; exact Nat.le_add_right m (m * k))
        exact Nat.add_lt_add_left hpos (m * b)
      exact nomatch Nat.not_le_of_gt hgt h

theorem uGrothExactDiv_spec {m : Nat} (hm : 0 < m) {x : UGrothPair Nat}
    (hdiv : (UZModSetoid m).equiv x UGrothIntRing.zero) :
    UGrothIntSetoid.equiv (UGrothIntRing.mul ⟨m, 0⟩ (uGrothExactDiv x m)) x := by
  have ⟨addRightCancel, subAddCancel, _⟩ := uNat_hensel_arith_helpers
  let ⟨q, hq⟩ := hdiv
  change ((x.pos + 0) + (m * q.neg + 0 * q.pos)) = (m * q.pos + 0 * q.neg) + (x.neg + 0) at hq
  rw [uNat_zero_mul q.pos, uNat_zero_mul q.neg] at hq
  change x.pos + m * q.neg = m * q.pos + x.neg at hq
  unfold uGrothExactDiv
  split
  · rename_i hge
    have hx_split : (x.pos - x.neg) + x.neg = x.pos := subAddCancel hge
    have h1 : ((x.pos - x.neg) + m * q.neg) + x.neg = (m * q.pos) + x.neg := by
      rw [uNat_add_assoc (x.pos - x.neg) (m * q.neg) x.neg,
          uNat_add_comm (m * q.neg) x.neg,
          ← uNat_add_assoc (x.pos - x.neg) x.neg (m * q.neg), hx_split]
      exact hq
    have h2 : (x.pos - x.neg) + m * q.neg = m * q.pos := addRightCancel h1
    have hqge : q.neg ≤ q.pos :=
      uNat_mul_le_cancel_pos hm (by rw [← h2, uNat_add_comm]; exact Nat.le_add_right (m * q.neg) (x.pos - x.neg))
    have hq_split : (q.pos - q.neg) + q.neg = q.pos := subAddCancel hqge
    have hdiff_eq : x.pos - x.neg = m * (q.pos - q.neg) := by
      apply addRightCancel (c := m * q.neg)
      have hdist : m * ((q.pos - q.neg) + q.neg) = m * (q.pos - q.neg) + m * q.neg :=
        uNatSemiring.left_distrib m (q.pos - q.neg) q.neg
      rw [h2, ← hdist, hq_split]
    have hspec := uDivMod_spec (x.pos - x.neg) m hm
    have heu := uNat_euclid_exact_of_dvd hspec.2 (by rw [hspec.1, hdiff_eq])
    have hmul : m * uDiv (x.pos - x.neg) m = x.pos - x.neg := by
      have h := hspec.1; rw [heu.1] at h; exact h
    change (m * uDiv (x.pos - x.neg) m + 0) + x.neg = x.pos + (0 + 0 * uDiv (x.pos - x.neg) m)
    rw [uNat_zero_mul, hmul]
    exact hx_split
  · rename_i hlt
    have hge : x.pos ≤ x.neg := uNat_le_of_not_le hlt
    have hx_split : (x.neg - x.pos) + x.pos = x.neg := subAddCancel hge
    have h1 : (m * q.neg) + x.pos = ((x.neg - x.pos) + m * q.pos) + x.pos := by
      rw [uNat_add_comm (m * q.neg) x.pos,
          uNat_add_assoc (x.neg - x.pos) (m * q.pos) x.pos,
          uNat_add_comm (m * q.pos) x.pos,
          ← uNat_add_assoc (x.neg - x.pos) x.pos (m * q.pos), hx_split,
          uNat_add_comm x.neg (m * q.pos)]
      exact hq
    have h2 : (x.neg - x.pos) + m * q.pos = m * q.neg := (addRightCancel h1).symm
    have hqge : q.pos ≤ q.neg :=
      uNat_mul_le_cancel_pos hm (by rw [← h2, uNat_add_comm]; exact Nat.le_add_right (m * q.pos) (x.neg - x.pos))
    have hq_split : (q.neg - q.pos) + q.pos = q.neg := subAddCancel hqge
    have hdiff_eq : x.neg - x.pos = m * (q.neg - q.pos) := by
      apply addRightCancel (c := m * q.pos)
      have hdist : m * ((q.neg - q.pos) + q.pos) = m * (q.neg - q.pos) + m * q.pos :=
        uNatSemiring.left_distrib m (q.neg - q.pos) q.pos
      rw [h2, ← hdist, hq_split]
    have hspec := uDivMod_spec (x.neg - x.pos) m hm
    have heu := uNat_euclid_exact_of_dvd hspec.2 (by rw [hspec.1, hdiff_eq])
    have hmul : m * uDiv (x.neg - x.pos) m = x.neg - x.pos := by
      have h := hspec.1; rw [heu.1] at h; exact h
    change (0 + 0 * uDiv (x.neg - x.pos) m) + x.neg = x.pos + (m * uDiv (x.neg - x.pos) m + 0)
    rw [uNat_zero_mul, hmul]
    change 0 + x.neg = x.pos + (x.neg - x.pos)
    rw [uNat_zero_add, uNat_add_comm, hx_split]

private theorem uZMod_equiv_zero_mul_gen {a b : Nat} {x y : UGrothPair Nat}
    (hx : (UZModSetoid a).equiv x UGrothIntRing.zero)
    (hy : (UZModSetoid b).equiv y UGrothIntRing.zero) :
    (UZModSetoid (a * b)).equiv (UGrothIntRing.mul x y) UGrothIntRing.zero := by
  let Z := UGrothIntRing
  let ZS := UGrothIntSetoid
  let ⟨qx, hqx⟩ := hx
  let ⟨qy, hqy⟩ := hy
  have hx_eq : ZS.equiv x (Z.mul ⟨a, 0⟩ qx) :=
    ZS.trans
      (uCommRingNorm_decide Z (uListEnv Z.zero [x]) (.var 0) (.sub (.var 0) .zero)
        (rfl : uNormRing _ = uNormRing _))
      hqx
  have hy_eq : ZS.equiv y (Z.mul ⟨b, 0⟩ qy) :=
    ZS.trans
      (uCommRingNorm_decide Z (uListEnv Z.zero [y]) (.var 0) (.sub (.var 0) .zero)
        (rfl : uNormRing _ = uNormRing _))
      hqy
  have hab : ZS.equiv (Z.mul ⟨a, 0⟩ ⟨b, 0⟩) ⟨a * b, 0⟩ := by
    change (a * b + 0 * 0) + 0 = a * b + (a * 0 + 0 * b)
    rw [uNat_zero_mul b]
    rfl
  refine ⟨Z.mul qx qy, ?_⟩
  have hsub : ZS.equiv (Z.sub (Z.mul x y) Z.zero) (Z.mul x y) :=
    uCommRingNorm_decide Z (uListEnv Z.zero [x, y])
      (.sub (.mul (.var 0) (.var 1)) .zero) (.mul (.var 0) (.var 1))
      (rfl : uNormRing _ = uNormRing _)
  have hswap : ZS.equiv
      (Z.mul (Z.mul ⟨a, 0⟩ qx) (Z.mul ⟨b, 0⟩ qy))
      (Z.mul (Z.mul ⟨a, 0⟩ ⟨b, 0⟩) (Z.mul qx qy)) :=
    uCommRingNorm_decide Z (uListEnv Z.zero [⟨a, 0⟩, qx, ⟨b, 0⟩, qy])
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
      (rfl : uNormRing _ = uNormRing _)
  exact ZS.trans hsub
    (ZS.trans (Z.mul_congr hx_eq hy_eq)
      (ZS.trans hswap (Z.mul_congr hab (ZS.refl (Z.mul qx qy)))))

private theorem uZMod_equiv_zero_scale_nat (a : Nat) {b : Nat} {y : UGrothPair Nat}
    (hy : (UZModSetoid b).equiv y UGrothIntRing.zero) :
    (UZModSetoid (a * b)).equiv (UGrothIntRing.mul ⟨a, 0⟩ y) UGrothIntRing.zero := by
  have ha : (UZModSetoid a).equiv ⟨a, 0⟩ UGrothIntRing.zero :=
    ⟨⟨1, 0⟩, uCommRingNorm_decide UGrothIntRing (uListEnv UGrothIntRing.zero [⟨a, 0⟩])
      (.sub (.var 0) .zero) (.mul (.var 0) .one) (rfl : uNormRing _ = uNormRing _)⟩
  exact uZMod_equiv_zero_mul_gen ha hy

private theorem uZMod_mul_cancel_gen {m n : Nat} (hm : 0 < m) {x : UGrothPair Nat}
    (h : (UZModSetoid (m * n)).equiv (UGrothIntRing.mul ⟨m, 0⟩ x) UGrothIntRing.zero) :
    (UZModSetoid n).equiv x UGrothIntRing.zero := by
  let ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  change ((x.pos + 0) + (n * q.neg + 0 * q.pos)) = (n * q.pos + 0 * q.neg) + (x.neg + 0)
  rw [uNat_zero_mul q.pos, uNat_zero_mul q.neg]
  change x.pos + n * q.neg = n * q.pos + x.neg
  apply uNat_mul_right_cancel_pos hm
  change (((m * x.pos + 0 * x.neg) + 0) + ((m * n) * q.neg + 0 * q.pos)) =
         ((m * n) * q.pos + 0 * q.neg) + ((m * x.neg + 0 * x.pos) + 0) at hq
  rw [uNat_zero_mul x.neg, uNat_zero_mul x.pos, uNat_zero_mul q.pos, uNat_zero_mul q.neg] at hq
  change (m * x.pos) + (m * n) * q.neg = (m * n) * q.pos + (m * x.neg) at hq
  let CS : UCommSemiring (DiscreteSetoid Nat) :=
    { toUSetoidSemiring := uNatSemiring, mul_comm := uNatCancellativeSemiring.mul_comm }
  have hl : (x.pos + n * q.neg) * m = m * x.pos + (m * n) * q.neg :=
    uCommSemiringNorm_decide CS (uListEnv 0 [m, n, x.pos, q.neg])
      (.mul (.add (.var 2) (.mul (.var 1) (.var 3))) (.var 0))
      (.add (.mul (.var 0) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 3)))
      (rfl : uNormSemiring _ = uNormSemiring _)
  have hr : (n * q.pos + x.neg) * m = (m * n) * q.pos + m * x.neg :=
    uCommSemiringNorm_decide CS (uListEnv 0 [m, n, x.neg, q.pos])
      (.mul (.add (.mul (.var 1) (.var 3)) (.var 2)) (.var 0))
      (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.var 0) (.var 2)))
      (rfl : uNormSemiring _ = uNormSemiring _)
  rw [hl, hr]
  exact hq

private theorem uZMod_coarsen_factor (a b : Nat) {x y : UGrothPair Nat}
    (h : (UZModSetoid (a * b)).equiv x y) : (UZModSetoid a).equiv x y := by
  let Z := UGrothIntRing
  let ZS := UGrothIntSetoid
  let ⟨q, hq⟩ := h
  refine ⟨Z.mul ⟨b, 0⟩ q, ?_⟩
  have hab : ZS.equiv ⟨a * b, 0⟩ (Z.mul ⟨a, 0⟩ ⟨b, 0⟩) := by
    change a * b + (a * 0 + 0 * b) = (a * b + 0 * 0) + 0
    rw [uNat_zero_mul b]
    rfl
  exact ZS.trans hq
    (ZS.trans (Z.mul_congr hab (ZS.refl q)) (Z.mul_assoc ⟨a, 0⟩ ⟨b, 0⟩ q))

private theorem uZMod_pow_coarsen_le (p : Nat) {m n : Nat} (hle : m ≤ n) {x y : UGrothPair Nat}
    (h : (UZModSetoid (p ^ n)).equiv x y) : (UZModSetoid (p ^ m)).equiv x y := by
  have hsplit : m + (n - m) = n := by
    rw [uNat_add_comm]; exact uNat_hensel_arith_helpers.2.1 hle
  have hpow : p ^ (m + (n - m)) = p ^ m * p ^ (n - m) :=
    _root_.FieldLean.Core.uNat_pow_add p m (n - m)
  rw [hsplit] at hpow
  rw [hpow] at h
  exact uZMod_coarsen_factor (p ^ m) (p ^ (n - m)) h

private theorem uPadicPolyTrunc_descend_ge {p : Nat} (P : List (UPadicIntSeq p)) {k m : Nat} (hle : k ≤ m) :
    UListRel (UZModSetoid (p ^ (k + 1))).equiv
      (uPadicPolyTrunc P m) (uPadicPolyTrunc P k) := by
  have hsplit : k + (m - k) = m := by
    rw [uNat_add_comm]; exact uNat_hensel_arith_helpers.2.1 hle
  rw [← hsplit]
  induction P with
  | nil => exact .nil
  | cons c cs ih => exact .cons (uPadicInt_descend_coherent c k (m - k)) ih

/-- **General-Valuation Newton–Hensel Sequence (`uPadicHenselGeneralSeq`)**:
    Given `P ∈ ℤ_p[X]`, `a₀ ∈ ℤ`, valuation `d = v_p(P'(a₀))`, and unit cofactor `c` with
    `P'_d(a₀) ≡ p^d · c (mod p^{d+1})`, `c ≢ 0 (mod p)`, `P_{2d}(a₀) ≡ 0 (mod p^{2d+1})`:
    iterates `a_{n+1} = a_n - (P_{2d+n+1}(a_n) / p^d) · c⁻¹` constructively with `0` axioms! -/
def uPadicHenselGeneralSeq (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a0 : UGrothPair Nat) (d : Nat) (c : UGrothPair Nat)
    (hc_unit : (UPrimeField p hp).apartZero c) :
    Nat → UGrothPair Nat
  | 0     => a0
  | n + 1 =>
    let Z := UGrothIntRing
    let u0 := (UPrimeField p hp).inv c hc_unit
    let an := uPadicHenselGeneralSeq p hp P a0 d c hc_unit n
    let pn := @uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + n + 1)) an
    let qn := uGrothExactDiv pn (p ^ d)
    Z.sub an (Z.mul qn u0)

/-- Simultaneous inductive specification of `uPadicHenselGeneralSeq` (`0` axioms):
    at every step `n`, `P_{2d+n}(a_n) ≡ 0 (mod p^{2d+n+1})` and `a_n ≡ a₀ (mod p^{d+1})`. -/
theorem uPadicHenselGeneralSeq_spec (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a0 : UGrothPair Nat) (d : Nat) (c : UGrothPair Nat)
    (hroot_val : (UZModSetoid (p ^ (2 * d + 1))).equiv
      (uUniPolyEval (UZModCommRing (p ^ (2 * d + 1))) (uPadicPolyTrunc P (2 * d)) a0)
      UGrothIntRing.zero)
    (hderiv_factor : (UZModSetoid (p ^ (d + 1))).equiv
      (uUniPolyDerivEval (UZModCommRing (p ^ (d + 1))) (uPadicPolyTrunc P d) a0)
      (UGrothIntRing.mul ⟨p ^ d, 0⟩ c))
    (hc_unit : (UPrimeField p hp).apartZero c) :
    ∀ n : Nat,
      (UZModSetoid (p ^ (2 * d + n + 1))).equiv
        (@uUniPolyEval UGrothIntSetoid UGrothIntRing (uPadicPolyTrunc P (2 * d + n))
          (uPadicHenselGeneralSeq p hp P a0 d c hc_unit n))
        UGrothIntRing.zero ∧
      (UZModSetoid (p ^ (d + 1))).equiv
        (uPadicHenselGeneralSeq p hp P a0 d c hc_unit n) a0
  | 0 =>
    ⟨by
      rw [← uUniPolyEval_zmod_eq (p ^ (2 * d + 1))]
      exact hroot_val,
     (UZModSetoid (p ^ (d + 1))).refl a0⟩
  | n + 1 => by
    let Z := UGrothIntRing
    let ZS := UGrothIntSetoid
    let ih := uPadicHenselGeneralSeq_spec p hp P a0 d c hroot_val hderiv_factor hc_unit n
    let an := uPadicHenselGeneralSeq p hp P a0 d c hc_unit n
    let u0 := (UPrimeField p hp).inv c hc_unit
    let pn := @uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + n + 1)) an
    let qn := uGrothExactDiv pn (p ^ d)
    let hstep := Z.neg (Z.mul qn u0)
    let Sprev := UZModSetoid (p ^ (2 * d + n + 1))
    let Rprev := UZModCommRing (p ^ (2 * d + n + 1))
    let Snext := UZModSetoid (p ^ (2 * d + n + 2))
    let Rnext := UZModCommRing (p ^ (2 * d + n + 2))
    let Sd1 := UZModSetoid (p ^ (d + 1))
    let Rd1 := UZModCommRing (p ^ (d + 1))
    let Sdn := UZModSetoid (p ^ (d + n + 1))
    let Rdn := UZModCommRing (p ^ (d + n + 1))
    let Sp := UZModSetoid p
    let Rp := UZModCommRing p
    have hpd_pos : 0 < p ^ d := uNat_pow_pos_of_two_le hp.two_le d
    have hpn_zero : Sprev.equiv pn Z.zero := by
      have hcongr := uUniPolyEval_congr Rprev
        (uPadicPolyTrunc P (2 * d + n + 1)) (uPadicPolyTrunc P (2 * d + n))
        (uPadicPolyTrunc_coherent P (2 * d + n)) (Sprev.refl an)
      rw [uUniPolyEval_zmod_eq, uUniPolyEval_zmod_eq] at hcongr
      exact Sprev.trans hcongr ih.1
    have hle_d_prev : d ≤ 2 * d + n + 1 := uNat_d_le_2dn1 d n
    have hpn_div_pd : (UZModSetoid (p ^ d)).equiv pn Z.zero :=
      uZMod_pow_coarsen_le p hle_d_prev hpn_zero
    have hpd_qn : ZS.equiv (Z.mul ⟨p ^ d, 0⟩ qn) pn :=
      uGrothExactDiv_spec hpd_pos hpn_div_pd
    have hpow_prev : p ^ (2 * d + n + 1) = p ^ d * p ^ (d + n + 1) := by
      rw [(uNat_hensel_exp_identities d n).1]
      exact _root_.FieldLean.Core.uNat_pow_add p d (d + n + 1)
    have hqn_zero : Sdn.equiv qn Z.zero := by
      have hmul0 : (UZModSetoid (p ^ (2 * d + n + 1))).equiv (Z.mul ⟨p ^ d, 0⟩ qn) Z.zero :=
        Sprev.trans (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (2 * d + n + 1))) hpd_qn) hpn_zero
      rw [hpow_prev] at hmul0
      exact uZMod_mul_cancel_gen hpd_pos hmul0
    have hh_zero : Sdn.equiv hstep Z.zero :=
      Sdn.trans (Rdn.neg_congr (Sdn.trans (Rdn.mul_congr hqn_zero (Sdn.refl u0)) (Rdn.zero_mul u0)))
                (uRing_neg_zero Rdn.toUSetoidRing)
    have han1_eq : ZS.equiv (uPadicHenselGeneralSeq p hp P a0 d c hc_unit (n + 1)) (Z.add an hstep) :=
      Z.sub_def an (Z.mul qn u0)
    have hle_d1_dn : d + 1 ≤ d + n + 1 := Nat.add_le_add_right (Nat.le_add_right d n) 1
    have han1_mod_d1 : Sd1.equiv (uPadicHenselGeneralSeq p hp P a0 d c hc_unit (n + 1)) a0 :=
      Sd1.trans (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (d + 1))) han1_eq)
        (Sd1.trans (Rd1.add_congr ih.2 (uZMod_pow_coarsen_le p hle_d1_dn hh_zero))
          (Rd1.add_zero a0))
    let dpn := @uUniPolyDerivEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + n + 1)) an
    have hdpn_mod : Sd1.equiv dpn (Z.mul ⟨p ^ d, 0⟩ c) := by
      have hcongr := uUniPolyDerivEval_congr Rd1
        (uPadicPolyTrunc P (2 * d + n + 1)) (uPadicPolyTrunc P d)
        (uPadicPolyTrunc_descend_ge P hle_d_prev) ih.2
      rw [uUniPolyDerivEval_zmod_eq, uUniPolyDerivEval_zmod_eq] at hcongr
      rw [uUniPolyDerivEval_zmod_eq] at hderiv_factor
      exact Sd1.trans hcongr hderiv_factor
    have hdiff_d1 : Sd1.equiv (Z.sub dpn (Z.mul ⟨p ^ d, 0⟩ c)) Z.zero :=
      Sd1.trans (uRing_sub_congr Rd1.toUSetoidRing hdpn_mod (Sd1.refl _))
        (Sd1.trans (Rd1.sub_def _ _) (Rd1.add_neg_cancel _))
    have h1_uc : Sp.equiv (Z.sub Z.one (Z.mul u0 c)) Z.zero :=
      Sp.trans
        (uRing_sub_congr Rp.toUSetoidRing (Sp.refl Z.one)
          (Sp.trans (Rp.mul_comm u0 c) ((UPrimeField p hp).mul_inv_cancel c hc_unit)))
        (Sp.trans (Rp.sub_def Z.one Z.one) (Rp.add_neg_cancel Z.one))
    let Qrem := uUniPolyTaylorRem Z (uPadicPolyTrunc P (2 * d + n + 1)) an hstep
    have halg : ZS.equiv
        (Z.add (Z.add pn (Z.mul hstep dpn)) (Z.mul (Z.mul hstep hstep) Qrem))
        (Z.add
          (Z.add
            (Z.mul ⟨p ^ d, 0⟩ (Z.mul qn (Z.sub Z.one (Z.mul u0 c))))
            (Z.mul hstep (Z.sub dpn (Z.mul ⟨p ^ d, 0⟩ c))))
          (Z.mul (Z.mul hstep hstep) Qrem)) := by
      have hstep1 : ZS.equiv
          (Z.add (Z.add pn (Z.mul hstep dpn)) (Z.mul (Z.mul hstep hstep) Qrem))
          (Z.add (Z.add (Z.mul ⟨p ^ d, 0⟩ qn) (Z.mul hstep dpn)) (Z.mul (Z.mul hstep hstep) Qrem)) :=
        Z.add_congr (Z.add_congr (ZS.symm hpd_qn) (ZS.refl _)) (ZS.refl _)
      have hstep2 : ZS.equiv
          (Z.add (Z.add (Z.mul ⟨p ^ d, 0⟩ qn) (Z.mul (Z.neg (Z.mul qn u0)) dpn))
                 (Z.mul (Z.mul hstep hstep) Qrem))
          (Z.add (Z.add (Z.mul ⟨p ^ d, 0⟩ (Z.mul qn (Z.sub Z.one (Z.mul u0 c))))
                        (Z.mul (Z.neg (Z.mul qn u0)) (Z.sub dpn (Z.mul ⟨p ^ d, 0⟩ c))))
                 (Z.mul (Z.mul hstep hstep) Qrem)) :=
        uCommRingNorm_decide Z (uListEnv Z.zero [⟨p ^ d, 0⟩, qn, u0, c, dpn, Z.mul (Z.mul hstep hstep) Qrem])
          (.add (.add (.mul (.var 0) (.var 1)) (.mul (.neg (.mul (.var 1) (.var 2))) (.var 4))) (.var 5))
          (.add (.add (.mul (.var 0) (.mul (.var 1) (.sub .one (.mul (.var 2) (.var 3)))))
                      (.mul (.neg (.mul (.var 1) (.var 2))) (.sub (.var 4) (.mul (.var 0) (.var 3))))) (.var 5))
          (rfl : uNormRing _ = uNormRing _)
      exact ZS.trans hstep1 hstep2
    have hpow_t1 : p ^ d * (p ^ (d + n + 1) * p) = p ^ (2 * d + n + 2) := by
      rw [← (uNat_hensel_exp_identities d n).2.1, _root_.FieldLean.Core.uNat_pow_add p d ((d + n + 1) + 1)]
      rfl
    have ht1 : Snext.equiv (Z.mul ⟨p ^ d, 0⟩ (Z.mul qn (Z.sub Z.one (Z.mul u0 c)))) Z.zero := by
      have hraw := uZMod_equiv_zero_scale_nat (p ^ d) (uZMod_equiv_zero_mul_gen hqn_zero h1_uc)
      rw [hpow_t1] at hraw
      exact hraw
    have hpow_t2 : p ^ (d + n + 1) * p ^ (d + 1) = p ^ (2 * d + n + 2) := by
      rw [← (uNat_hensel_exp_identities d n).2.2.1]
      exact (_root_.FieldLean.Core.uNat_pow_add p (d + n + 1) (d + 1)).symm
    have ht2 : Snext.equiv (Z.mul hstep (Z.sub dpn (Z.mul ⟨p ^ d, 0⟩ c))) Z.zero := by
      have hraw := uZMod_equiv_zero_mul_gen hh_zero hdiff_d1
      rw [hpow_t2] at hraw
      exact hraw
    have hsq : Snext.equiv (Z.mul hstep hstep) Z.zero := by
      have hraw := uZMod_equiv_zero_mul_gen hh_zero hh_zero
      have hpow_sq : p ^ (d + n + 1) * p ^ (d + n + 1) = p ^ ((d + n + 1) + (d + n + 1)) :=
        (_root_.FieldLean.Core.uNat_pow_add p (d + n + 1) (d + n + 1)).symm
      rw [hpow_sq] at hraw
      have hle_sq : 2 * d + n + 2 ≤ (d + n + 1) + (d + n + 1) := by
        rw [(uNat_hensel_exp_identities d n).2.2.2.1]; exact Nat.le_add_right _ n
      exact uZMod_pow_coarsen_le p hle_sq hraw
    have ht3 : Snext.equiv (Z.mul (Z.mul hstep hstep) Qrem) Z.zero :=
      Snext.trans (Rnext.mul_congr hsq (Snext.refl Qrem)) (Rnext.zero_mul Qrem)
    have heval_zero : Snext.equiv
        (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + n + 1))
          (uPadicHenselGeneralSeq p hp P a0 d c hc_unit (n + 1)))
        Z.zero := by
      have hcongr := uUniPolyEval_congr Rnext
        (uPadicPolyTrunc P (2 * d + n + 1)) (uPadicPolyTrunc P (2 * d + n + 1))
        (uListRel_refl Snext.refl (uPadicPolyTrunc P (2 * d + n + 1)))
        (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (2 * d + n + 2))) han1_eq)
      rw [uUniPolyEval_zmod_eq, uUniPolyEval_zmod_eq] at hcongr
      exact Snext.trans hcongr
        (Snext.trans
          (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (2 * d + n + 2)))
            (ZS.trans (uUniPoly_taylor_expand Z (uPadicPolyTrunc P (2 * d + n + 1)) an hstep) halg))
          (Snext.trans
            (Rnext.add_congr (Snext.trans (Rnext.add_congr ht1 ht2) (Rnext.add_zero Z.zero)) ht3)
            (Rnext.add_zero Z.zero)))
    exact ⟨heval_zero, han1_mod_d1⟩

/-- **Full General-Valuation Polynomial Hensel Root in `ℤ_p` (`uPadicHenselGeneralRoot`)** (`0` axioms):
    Matches the full valuation hypothesis `‖P(a₀)‖_p < ‖P'(a₀)‖_p²` (`v_p(P(a₀)) ≥ 2d + 1`, `v_p(P'(a₀)) = d`). -/
def uPadicHenselGeneralRoot (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a0 : UGrothPair Nat) (d : Nat) (c : UGrothPair Nat)
    (hroot_val : (UZModSetoid (p ^ (2 * d + 1))).equiv
      (uUniPolyEval (UZModCommRing (p ^ (2 * d + 1))) (uPadicPolyTrunc P (2 * d)) a0)
      UGrothIntRing.zero)
    (hderiv_factor : (UZModSetoid (p ^ (d + 1))).equiv
      (uUniPolyDerivEval (UZModCommRing (p ^ (d + 1))) (uPadicPolyTrunc P d) a0)
      (UGrothIntRing.mul ⟨p ^ d, 0⟩ c))
    (hc_unit : (UPrimeField p hp).apartZero c) :
    UPadicIntSeq p where
  approx := uPadicHenselGeneralSeq p hp P a0 d c hc_unit
  coherent := fun k => by
    let Z := UGrothIntRing
    let Sk := UZModSetoid (p ^ (k + 1))
    let Rk := UZModCommRing (p ^ (k + 1))
    let ak := uPadicHenselGeneralSeq p hp P a0 d c hc_unit k
    let u0 := (UPrimeField p hp).inv c hc_unit
    let pk := @uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + k + 1)) ak
    let qk := uGrothExactDiv pk (p ^ d)
    have hpd_pos : 0 < p ^ d := uNat_pow_pos_of_two_le hp.two_le d
    have hspec_k := uPadicHenselGeneralSeq_spec p hp P a0 d c hroot_val hderiv_factor hc_unit k
    have hpk_zero : (UZModSetoid (p ^ (2 * d + k + 1))).equiv pk Z.zero := by
      have hcongr := uUniPolyEval_congr (UZModCommRing (p ^ (2 * d + k + 1)))
        (uPadicPolyTrunc P (2 * d + k + 1)) (uPadicPolyTrunc P (2 * d + k))
        (uPadicPolyTrunc_coherent P (2 * d + k)) ((UZModSetoid (p ^ (2 * d + k + 1))).refl ak)
      rw [uUniPolyEval_zmod_eq, uUniPolyEval_zmod_eq] at hcongr
      exact (UZModSetoid (p ^ (2 * d + k + 1))).trans hcongr hspec_k.1
    have hpd_qk := uGrothExactDiv_spec hpd_pos (uZMod_pow_coarsen_le p (uNat_d_le_2dn1 d k) hpk_zero)
    have hpow_prev : p ^ (2 * d + k + 1) = p ^ d * p ^ (d + k + 1) := by
      rw [(uNat_hensel_exp_identities d k).1]
      exact _root_.FieldLean.Core.uNat_pow_add p d (d + k + 1)
    have hqk_dk1 : (UZModSetoid (p ^ (d + k + 1))).equiv qk Z.zero := by
      have hmul0 : (UZModSetoid (p ^ (2 * d + k + 1))).equiv (Z.mul ⟨p ^ d, 0⟩ qk) Z.zero :=
        (UZModSetoid (p ^ (2 * d + k + 1))).trans
          (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (2 * d + k + 1))) hpd_qk) hpk_zero
      rw [hpow_prev] at hmul0
      exact uZMod_mul_cancel_gen hpd_pos hmul0
    have hle_k1_dk1 : k + 1 ≤ d + k + 1 :=
      Nat.add_le_add_right (by rw [uNat_add_comm]; exact Nat.le_add_right k d) 1
    have hqk_k1 : Sk.equiv qk Z.zero := uZMod_pow_coarsen_le p hle_k1_dk1 hqk_dk1
    exact Sk.trans
      (uRing_sub_congr Rk.toUSetoidRing (Sk.refl ak)
        (Sk.trans (Rk.mul_congr hqk_k1 (Sk.refl u0)) (Rk.zero_mul u0)))
      (Sk.trans (Rk.sub_def ak Z.zero)
        (Sk.trans (Rk.add_congr (Sk.refl ak) (uRing_neg_zero Rk.toUSetoidRing)) (Rk.add_zero ak)))

/-- **General-Valuation Hensel Root & Proximity (`uPadicHenselGeneralRoot_eval_zero_and_prox`)**:
    Proves `P(r) ≈ 0` identically in `ℤ_p` AND `r ≡ a₀ (mod p^{d+1})` (`‖r - a₀‖_p < ‖P'(a₀)‖_p`)! -/
theorem uPadicHenselGeneralRoot_eval_zero_and_prox (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a0 : UGrothPair Nat) (d : Nat) (c : UGrothPair Nat)
    (hroot_val : (UZModSetoid (p ^ (2 * d + 1))).equiv
      (uUniPolyEval (UZModCommRing (p ^ (2 * d + 1))) (uPadicPolyTrunc P (2 * d)) a0)
      UGrothIntRing.zero)
    (hderiv_factor : (UZModSetoid (p ^ (d + 1))).equiv
      (uUniPolyDerivEval (UZModCommRing (p ^ (d + 1))) (uPadicPolyTrunc P d) a0)
      (UGrothIntRing.mul ⟨p ^ d, 0⟩ c))
    (hc_unit : (UPrimeField p hp).apartZero c) :
    (UPadicIntSetoid p).equiv
      (uUniPolyEval (UPadicIntCommRing p) P
        (uPadicHenselGeneralRoot p hp P a0 d c hroot_val hderiv_factor hc_unit))
      (UPadicIntCommRing p).zero ∧
    (UZModSetoid (p ^ (d + 1))).equiv
      ((uPadicHenselGeneralRoot p hp P a0 d c hroot_val hderiv_factor hc_unit).approx d) a0 :=
  ⟨fun k => by
    rw [uPadicIntEval_approx]
    have hspec := (uPadicHenselGeneralSeq_spec p hp P a0 d c hroot_val hderiv_factor hc_unit k).1
    have hle_k : k ≤ 2 * d + k := by
      rw [uNat_add_comm]; exact Nat.le_add_right k (2 * d)
    have hcongr := uUniPolyEval_congr (UZModCommRing (p ^ (k + 1)))
      (uPadicPolyTrunc P (2 * d + k)) (uPadicPolyTrunc P k)
      (uPadicPolyTrunc_descend_ge P hle_k)
      ((UZModSetoid (p ^ (k + 1))).refl (uPadicHenselGeneralSeq p hp P a0 d c hc_unit k))
    rw [uUniPolyEval_zmod_eq, uUniPolyEval_zmod_eq] at hcongr
    exact (UZModSetoid (p ^ (k + 1))).trans ((UZModSetoid (p ^ (k + 1))).symm hcongr)
      (uZMod_pow_coarsen_le p (Nat.add_le_add_right hle_k 1) hspec),
   (uPadicHenselGeneralSeq_spec p hp P a0 d c hroot_val hderiv_factor hc_unit d).2⟩

/-- **General-Valuation Hensel Uniqueness (`uPadicHenselGeneralRoot_unique`)**:
    Any `b ∈ ℤ_p` with `P(b) ≈ 0` and `b_d ≡ a₀ (mod p^{d+1})` (`‖b - a₀‖_p < ‖P'(a₀)‖_p`) satisfies `b ≈ r`! -/
theorem uPadicHenselGeneralRoot_unique (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a0 : UGrothPair Nat) (d : Nat) (c : UGrothPair Nat)
    (hroot_val : (UZModSetoid (p ^ (2 * d + 1))).equiv
      (uUniPolyEval (UZModCommRing (p ^ (2 * d + 1))) (uPadicPolyTrunc P (2 * d)) a0)
      UGrothIntRing.zero)
    (hderiv_factor : (UZModSetoid (p ^ (d + 1))).equiv
      (uUniPolyDerivEval (UZModCommRing (p ^ (d + 1))) (uPadicPolyTrunc P d) a0)
      (UGrothIntRing.mul ⟨p ^ d, 0⟩ c))
    (hc_unit : (UPrimeField p hp).apartZero c)
    (b : UPadicIntSeq p)
    (hb_root : (UPadicIntSetoid p).equiv (uUniPolyEval (UPadicIntCommRing p) P b) (UPadicIntCommRing p).zero)
    (hb_prox : (UZModSetoid (p ^ (d + 1))).equiv (b.approx d) a0) :
    (UPadicIntSetoid p).equiv b
      (uPadicHenselGeneralRoot p hp P a0 d c hroot_val hderiv_factor hc_unit) := by
  let r := uPadicHenselGeneralRoot p hp P a0 d c hroot_val hderiv_factor hc_unit
  let Z := UGrothIntRing
  let ZS := UGrothIntSetoid
  let u0 := (UPrimeField p hp).inv c hc_unit
  have hstep_ind : ∀ n : Nat,
      (UZModSetoid (p ^ (d + n + 1))).equiv (b.approx (d + n)) (r.approx n) := by
    intro n
    induction n with
    | zero => exact hb_prox
    | succ n ih =>
      let Sdn := UZModSetoid (p ^ (d + n + 1))
      let Rdn := UZModCommRing (p ^ (d + n + 1))
      let Sdn1 := UZModSetoid (p ^ (d + n + 2))
      let Snext := UZModSetoid (p ^ (2 * d + n + 2))
      let Rnext := UZModCommRing (p ^ (2 * d + n + 2))
      let Sd1 := UZModSetoid (p ^ (d + 1))
      let Rd1 := UZModCommRing (p ^ (d + 1))
      let Sp := UZModSetoid p
      let Rp := UZModCommRing p
      let b' := b.approx (2 * d + n + 1)
      let r' := r.approx (n + 1)
      let h := Z.sub b' r'
      have hb'_desc : Sdn.equiv b' (b.approx (d + n)) := by
        have hdsc := uPadicInt_descend_coherent b (d + n) (d + 1)
        rw [uNat_exp_dn_d1 d n] at hdsc
        exact hdsc
      have hr'_step : Sdn.equiv r' (r.approx n) := by
        have hspec_n := uPadicHenselGeneralSeq_spec p hp P a0 d c hroot_val hderiv_factor hc_unit n
        let an := r.approx n
        let pn := @uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + n + 1)) an
        let qn := uGrothExactDiv pn (p ^ d)
        have hpd_pos : 0 < p ^ d := uNat_pow_pos_of_two_le hp.two_le d
        have hpn_zero : (UZModSetoid (p ^ (2 * d + n + 1))).equiv pn Z.zero := by
          have hcongr := uUniPolyEval_congr (UZModCommRing (p ^ (2 * d + n + 1)))
            (uPadicPolyTrunc P (2 * d + n + 1)) (uPadicPolyTrunc P (2 * d + n))
            (uPadicPolyTrunc_coherent P (2 * d + n)) ((UZModSetoid (p ^ (2 * d + n + 1))).refl an)
          rw [uUniPolyEval_zmod_eq, uUniPolyEval_zmod_eq] at hcongr
          exact (UZModSetoid (p ^ (2 * d + n + 1))).trans hcongr hspec_n.1
        have hpd_qn := uGrothExactDiv_spec hpd_pos (uZMod_pow_coarsen_le p (uNat_d_le_2dn1 d n) hpn_zero)
        have hpow_prev : p ^ (2 * d + n + 1) = p ^ d * p ^ (d + n + 1) := by
          rw [(uNat_hensel_exp_identities d n).1]
          exact _root_.FieldLean.Core.uNat_pow_add p d (d + n + 1)
        have hqn_zero : Sdn.equiv qn Z.zero := by
          have hmul0 : (UZModSetoid (p ^ (2 * d + n + 1))).equiv (Z.mul ⟨p ^ d, 0⟩ qn) Z.zero :=
            (UZModSetoid (p ^ (2 * d + n + 1))).trans
              (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (2 * d + n + 1))) hpd_qn) hpn_zero
          rw [hpow_prev] at hmul0
          exact uZMod_mul_cancel_gen hpd_pos hmul0
        exact Sdn.trans
          (uRing_sub_congr Rdn.toUSetoidRing (Sdn.refl an)
            (Sdn.trans (Rdn.mul_congr hqn_zero (Sdn.refl u0)) (Rdn.zero_mul u0)))
          (Sdn.trans (Rdn.sub_def an Z.zero)
            (Sdn.trans (Rdn.add_congr (Sdn.refl an) (uRing_neg_zero Rdn.toUSetoidRing)) (Rdn.add_zero an)))
      have hh_zero : Sdn.equiv h Z.zero :=
        Sdn.trans (uRing_sub_congr Rdn.toUSetoidRing (Sdn.trans hb'_desc (Sdn.trans ih (Sdn.symm hr'_step))) (Sdn.refl r'))
          (Sdn.trans (Rdn.sub_def r' r') (Rdn.add_neg_cancel r'))
      have hb'_eq : ZS.equiv b' (Z.add r' h) :=
        uCommRingNorm_decide Z (uListEnv Z.zero [b', r'])
          (.var 0) (.add (.var 1) (.sub (.var 0) (.var 1)))
          (rfl : uNormRing _ = uNormRing _)
      have hPb_zero : Snext.equiv (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + n + 1)) b') Z.zero := by
        have hb_k := hb_root (2 * d + n + 1)
        rw [uPadicIntEval_approx] at hb_k
        exact hb_k
      have hPr_zero : Snext.equiv (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + n + 1)) r') Z.zero :=
        (uPadicHenselGeneralSeq_spec p hp P a0 d c hroot_val hderiv_factor hc_unit (n + 1)).1
      let dPr := @uUniPolyDerivEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + n + 1)) r'
      let Qrem := uUniPolyTaylorRem Z (uPadicPolyTrunc P (2 * d + n + 1)) r' h
      have hsq : Snext.equiv (Z.mul h h) Z.zero := by
        have hraw := uZMod_equiv_zero_mul_gen hh_zero hh_zero
        have hpow_sq : p ^ (d + n + 1) * p ^ (d + n + 1) = p ^ ((d + n + 1) + (d + n + 1)) :=
          (_root_.FieldLean.Core.uNat_pow_add p (d + n + 1) (d + n + 1)).symm
        rw [hpow_sq] at hraw
        have hle_sq : 2 * d + n + 2 ≤ (d + n + 1) + (d + n + 1) := by
          rw [(uNat_hensel_exp_identities d n).2.2.2.1]; exact Nat.le_add_right _ n
        exact uZMod_pow_coarsen_le p hle_sq hraw
      have htaylor_mod : Snext.equiv
          (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + n + 1)) b')
          (Z.add (Z.add (@uUniPolyEval UGrothIntSetoid Z (uPadicPolyTrunc P (2 * d + n + 1)) r') (Z.mul h dPr))
                 (Z.mul (Z.mul h h) Qrem)) := by
        have hcongr := uUniPolyEval_congr Rnext
          (uPadicPolyTrunc P (2 * d + n + 1)) (uPadicPolyTrunc P (2 * d + n + 1))
          (uListRel_refl Snext.refl (uPadicPolyTrunc P (2 * d + n + 1)))
          (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (2 * d + n + 2))) hb'_eq)
        rw [uUniPolyEval_zmod_eq, uUniPolyEval_zmod_eq] at hcongr
        exact Snext.trans hcongr
          (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (2 * d + n + 2)))
            (uUniPoly_taylor_expand Z (uPadicPolyTrunc P (2 * d + n + 1)) r' h))
      have h_hdPr_zero : Snext.equiv (Z.mul h dPr) Z.zero :=
        Snext.trans
          (Snext.symm (Snext.trans
            (Rnext.add_congr (Snext.trans (Rnext.add_congr hPr_zero (Snext.refl _)) (Rnext.zero_add _))
                             (Snext.trans (Rnext.mul_congr hsq (Snext.refl Qrem)) (Rnext.zero_mul Qrem)))
            (Rnext.add_zero _)))
          (Snext.trans (Snext.symm htaylor_mod) hPb_zero)
      have hr'_mod_d1 : Sd1.equiv r' a0 :=
        (uPadicHenselGeneralSeq_spec p hp P a0 d c hroot_val hderiv_factor hc_unit (n + 1)).2
      have hdPr_mod : Sd1.equiv dPr (Z.mul ⟨p ^ d, 0⟩ c) := by
        have hcongr := uUniPolyDerivEval_congr Rd1
          (uPadicPolyTrunc P (2 * d + n + 1)) (uPadicPolyTrunc P d)
          (uPadicPolyTrunc_descend_ge P (uNat_d_le_2dn1 d n)) hr'_mod_d1
        rw [uUniPolyDerivEval_zmod_eq, uUniPolyDerivEval_zmod_eq] at hcongr
        rw [uUniPolyDerivEval_zmod_eq] at hderiv_factor
        exact Sd1.trans hcongr hderiv_factor
      have hdiff_d1 : Sd1.equiv (Z.sub dPr (Z.mul ⟨p ^ d, 0⟩ c)) Z.zero :=
        Sd1.trans (uRing_sub_congr Rd1.toUSetoidRing hdPr_mod (Sd1.refl _))
          (Sd1.trans (Rd1.sub_def _ _) (Rd1.add_neg_cancel _))
      have hpow_t2 : p ^ (d + n + 1) * p ^ (d + 1) = p ^ (2 * d + n + 2) := by
        rw [← (uNat_hensel_exp_identities d n).2.2.1]
        exact (_root_.FieldLean.Core.uNat_pow_add p (d + n + 1) (d + 1)).symm
      have hh_diff_zero : Snext.equiv (Z.mul h (Z.sub dPr (Z.mul ⟨p ^ d, 0⟩ c))) Z.zero := by
        have hraw := uZMod_equiv_zero_mul_gen hh_zero hdiff_d1
        rw [hpow_t2] at hraw
        exact hraw
      have h_hpdc_zero : Snext.equiv (Z.mul h (Z.mul ⟨p ^ d, 0⟩ c)) Z.zero := by
        have hrew : ZS.equiv (Z.mul h (Z.mul ⟨p ^ d, 0⟩ c))
            (Z.sub (Z.mul h dPr) (Z.mul h (Z.sub dPr (Z.mul ⟨p ^ d, 0⟩ c)))) :=
          uCommRingNorm_decide Z (uListEnv Z.zero [h, dPr, Z.mul ⟨p ^ d, 0⟩ c])
            (.mul (.var 0) (.var 2))
            (.sub (.mul (.var 0) (.var 1)) (.mul (.var 0) (.sub (.var 1) (.var 2))))
            (rfl : uNormRing _ = uNormRing _)
        exact Snext.trans (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (2 * d + n + 2))) hrew)
          (Snext.trans (uRing_sub_congr Rnext.toUSetoidRing h_hdPr_zero hh_diff_zero)
            (Snext.trans (Rnext.sub_def Z.zero Z.zero) (Rnext.add_neg_cancel Z.zero)))
      have hpow_d_dn1 : p ^ (2 * d + n + 2) = p ^ d * p ^ (d + n + 2) := by
        rw [(uNat_hensel_exp_identities d n).2.2.2.2]
        exact _root_.FieldLean.Core.uNat_pow_add p d (d + n + 2)
      have h_hc_zero : Sdn1.equiv (Z.mul h c) Z.zero := by
        have hreassoc : ZS.equiv (Z.mul ⟨p ^ d, 0⟩ (Z.mul h c)) (Z.mul h (Z.mul ⟨p ^ d, 0⟩ c)) :=
          uCommRingNorm_decide Z (uListEnv Z.zero [⟨p ^ d, 0⟩, h, c])
            (.mul (.var 0) (.mul (.var 1) (.var 2)))
            (.mul (.var 1) (.mul (.var 0) (.var 2)))
            (rfl : uNormRing _ = uNormRing _)
        have hmul0 : (UZModSetoid (p ^ (2 * d + n + 2))).equiv (Z.mul ⟨p ^ d, 0⟩ (Z.mul h c)) Z.zero :=
          Snext.trans (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (2 * d + n + 2))) hreassoc) h_hpdc_zero
        rw [hpow_d_dn1] at hmul0
        exact uZMod_mul_cancel_gen (uNat_pow_pos_of_two_le hp.two_le d) hmul0
      have h1_uc : Sp.equiv (Z.sub Z.one (Z.mul u0 c)) Z.zero :=
        Sp.trans
          (uRing_sub_congr Rp.toUSetoidRing (Sp.refl Z.one)
            (Sp.trans (Rp.mul_comm u0 c) ((UPrimeField p hp).mul_inv_cancel c hc_unit)))
          (Sp.trans (Rp.sub_def Z.one Z.one) (Rp.add_neg_cancel Z.one))
      have hh_t1 : Sdn1.equiv (Z.mul h (Z.sub Z.one (Z.mul u0 c))) Z.zero :=
        uZMod_equiv_zero_mul_gen hh_zero h1_uc
      have hh_decomp : ZS.equiv h (Z.add (Z.mul h (Z.sub Z.one (Z.mul u0 c))) (Z.mul u0 (Z.mul h c))) :=
        uCommRingNorm_decide Z (uListEnv Z.zero [h, u0, c])
          (.var 0)
          (.add (.mul (.var 0) (.sub .one (.mul (.var 1) (.var 2)))) (.mul (.var 1) (.mul (.var 0) (.var 2))))
          (rfl : uNormRing _ = uNormRing _)
      have hh_dn1 : Sdn1.equiv h Z.zero :=
        Sdn1.trans (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (d + n + 2))) hh_decomp)
          (Sdn1.trans ((UZModCommRing (p ^ (d + n + 2))).add_congr hh_t1
            (Sdn1.trans ((UZModCommRing (p ^ (d + n + 2))).mul_congr (Sdn1.refl u0) h_hc_zero)
              ((UZModCommRing (p ^ (d + n + 2))).mul_zero u0)))
            ((UZModCommRing (p ^ (d + n + 2))).add_zero Z.zero))
      have hb'_r' : Sdn1.equiv b' r' :=
        Sdn1.trans (uQuotientRing_coarsens Z (uIntModIdeal (p ^ (d + n + 2))) hb'_eq)
          (Sdn1.trans ((UZModCommRing (p ^ (d + n + 2))).add_congr (Sdn1.refl r') hh_dn1)
            ((UZModCommRing (p ^ (d + n + 2))).add_zero r'))
      have hb_desc_dn1 : Sdn1.equiv b' (b.approx (d + n + 1)) := by
        have hdsc := uPadicInt_descend_coherent b (d + n + 1) d
        rw [uNat_exp_dn1_d d n] at hdsc
        exact hdsc
      exact Sdn1.trans (Sdn1.symm hb_desc_dn1) hb'_r'
  intro k
  have hk := hstep_ind k
  have hle : k + 1 ≤ d + k + 1 :=
    Nat.add_le_add_right (by rw [uNat_add_comm]; exact Nat.le_add_right k d) 1
  have hcoarsed : (UZModSetoid (p ^ (k + 1))).equiv (b.approx (d + k)) (r.approx k) :=
    uZMod_pow_coarsen_le p hle hk
  have hb_desc : (UZModSetoid (p ^ (k + 1))).equiv (b.approx (d + k)) (b.approx k) := by
    rw [uNat_add_comm d k]
    exact uPadicInt_descend_coherent b k d
  exact (UZModSetoid (p ^ (k + 1))).trans ((UZModSetoid (p ^ (k + 1))).symm hb_desc) hcoarsed

/-- **Certified Non-Simple `2`-adic Square Root Witness `√17 ∈ ℤ_2` (`uPadicSqrt17InZ2`)** (`0` axioms):
    For `P(X) = X² - 17`, `a₀ = 1`, `P'(1) = 2 ≡ 0 (mod 2)` (`d = 1`), so the simple-root lemma CANNOT apply;
    yet `v₂(P(1)) = v₂(-16) = 4 ≥ 2·1 + 1 = 3`, so `uPadicHenselGeneralRoot` lifts `√17 ∈ ℤ_2` constructively! -/
def uPadicPolyXSqSub17 (p : Nat) : List (UPadicIntSeq p) :=
  [(uIntToPadicIntHom p).map.toFun ⟨0, 17⟩,
   (uIntToPadicIntHom p).map.toFun ⟨0, 0⟩,
   (uIntToPadicIntHom p).map.toFun ⟨1, 0⟩]

theorem uPadicSqrt17InZ2_root_val :
    (UZModSetoid (2 ^ (2 * 1 + 1))).equiv
      (uUniPolyEval (UZModCommRing (2 ^ (2 * 1 + 1))) (uPadicPolyTrunc (uPadicPolyXSqSub17 2) (2 * 1)) ⟨1, 0⟩)
      UGrothIntRing.zero :=
  ⟨⟨0, 2⟩, rfl⟩

theorem uPadicSqrt17InZ2_deriv_factor :
    (UZModSetoid (2 ^ (1 + 1))).equiv
      (uUniPolyDerivEval (UZModCommRing (2 ^ (1 + 1))) (uPadicPolyTrunc (uPadicPolyXSqSub17 2) 1) ⟨1, 0⟩)
      (UGrothIntRing.mul ⟨2 ^ 1, 0⟩ ⟨1, 0⟩) :=
  ⟨⟨0, 0⟩, rfl⟩

def uPadicSqrt17InZ2_c_unit : (UPrimeField 2 isUPrime_2).apartZero ⟨1, 0⟩ :=
  ⟨Nat.zero_lt_succ 0⟩

def uPadicSqrt17InZ2 : UPadicIntSeq 2 :=
  uPadicHenselGeneralRoot 2 isUPrime_2 (uPadicPolyXSqSub17 2) ⟨1, 0⟩ 1 ⟨1, 0⟩
    uPadicSqrt17InZ2_root_val uPadicSqrt17InZ2_deriv_factor uPadicSqrt17InZ2_c_unit

/-- Certified `2`-adic square root of `17` in `ℤ_2`: `uPadicSqrt17InZ2 * uPadicSqrt17InZ2 ≈ 17` in `ℤ_2` (`0` axioms)! -/
theorem uPadicSqrt17InZ2_sq_eq_seventeen :
    (UPadicIntSetoid 2).equiv
      ((UPadicIntCommRing 2).mul uPadicSqrt17InZ2 uPadicSqrt17InZ2)
      ((uIntToPadicIntHom 2).map.toFun ⟨17, 0⟩) := by
  let R := UPadicIntCommRing 2
  let S := UPadicIntSetoid 2
  let r := uPadicSqrt17InZ2
  have hroot := (uPadicHenselGeneralRoot_eval_zero_and_prox 2 isUPrime_2 (uPadicPolyXSqSub17 2) ⟨1, 0⟩ 1 ⟨1, 0⟩
    uPadicSqrt17InZ2_root_val uPadicSqrt17InZ2_deriv_factor uPadicSqrt17InZ2_c_unit).1
  have heval : S.equiv
      (uUniPolyEval R (uPadicPolyXSqSub17 2) r)
      (R.sub (R.mul r r) ((uIntToPadicIntHom 2).map.toFun ⟨17, 0⟩)) := fun k =>
    uQuotientRing_coarsens UGrothIntRing (uIntModIdeal (2 ^ (k + 1)))
      (uCommRingNorm_decide UGrothIntRing (uListEnv UGrothIntRing.zero [r.approx k, ⟨17, 0⟩])
        (.add (.neg (.var 1)) (.mul (.var 0) (.add .zero (.mul (.var 0) (.add .one (.mul (.var 0) .zero))))))
        (.sub (.mul (.var 0) (.var 0)) (.var 1))
        (rfl : uNormRing _ = uNormRing _))
  have hsub0 : S.equiv (R.sub (R.mul r r) ((uIntToPadicIntHom 2).map.toFun ⟨17, 0⟩)) R.zero :=
    S.trans (S.symm heval) hroot
  exact S.trans
    (uCommRingNorm_decide R (uListEnv R.zero [r, (uIntToPadicIntHom 2).map.toFun ⟨17, 0⟩])
      (.mul (.var 0) (.var 0))
      (.add (.sub (.mul (.var 0) (.var 0)) (.var 1)) (.var 1))
      (rfl : uNormRing _ = uNormRing _))
    (S.trans (R.add_congr hsub0 (S.refl _)) (R.zero_add _))

/-- Level-`k` projection of the formal derivative in `ℤ_p[X]`. -/
theorem uPadicIntDerivEval_approx {p : Nat} (P : List (UPadicIntSeq p)) (x : UPadicIntSeq p) (k : Nat) :
    (uUniPolyDerivEval (UPadicIntCommRing p) P x).approx k =
    @uUniPolyDerivEval UGrothIntSetoid UGrothIntRing (uPadicPolyTrunc P k) (x.approx k) := by
  induction P with
  | nil => rfl
  | cons _ cs ih =>
    change UGrothIntRing.add ((uUniPolyEval (UPadicIntCommRing p) cs x).approx k)
             (UGrothIntRing.mul (x.approx k) ((uUniPolyDerivEval (UPadicIntCommRing p) cs x).approx k)) =
           UGrothIntRing.add (@uUniPolyEval UGrothIntSetoid UGrothIntRing (uPadicPolyTrunc cs k) (x.approx k))
             (UGrothIntRing.mul (x.approx k) (@uUniPolyDerivEval UGrothIntSetoid UGrothIntRing (uPadicPolyTrunc cs k) (x.approx k)))
    rw [uPadicIntEval_approx, ih]

/-- **Full `ℤ_p`-Native General-Valuation Polynomial Hensel's Lemma (`uPadicHenselGeneralRootOfPadic`)** (`0` axioms):
    Accepts an arbitrary `p`-adic starting point `a : UPadicIntSeq p` directly (matching Lewis's CPP 2019
    valuation hypothesis `‖P(a)‖_p < ‖P'(a)‖_p²` with explicit constructive valuation witness `d = v_p(P'(a))`
    and unit cofactor `c ≢ 0 (mod p)`, avoiding LPO) by truncating `a₀ := a.approx (2 * d)`. -/
def uPadicHenselGeneralRootOfPadic (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a : UPadicIntSeq p) (d : Nat) (c : UGrothPair Nat)
    (hroot_val : (UZModSetoid (p ^ (2 * d + 1))).equiv
      ((uUniPolyEval (UPadicIntCommRing p) P a).approx (2 * d)) UGrothIntRing.zero)
    (hderiv_factor : (UZModSetoid (p ^ (d + 1))).equiv
      ((uUniPolyDerivEval (UPadicIntCommRing p) P a).approx d)
      (UGrothIntRing.mul ⟨p ^ d, 0⟩ c))
    (hc_unit : (UPrimeField p hp).apartZero c) :
    UPadicIntSeq p :=
  uPadicHenselGeneralRoot p hp P (a.approx (2 * d)) d c
    (by
      rw [uPadicIntEval_approx] at hroot_val
      rw [uUniPolyEval_zmod_eq]
      exact hroot_val)
    (by
      rw [uPadicIntDerivEval_approx] at hderiv_factor
      have h2d : d + d = 2 * d := by
        rw [uNat_succ_mul 1 d, uNat_succ_mul 0 d, uNat_zero_mul d, uNat_zero_add d]
      have ha_desc : (UZModSetoid (p ^ (d + 1))).equiv (a.approx (2 * d)) (a.approx d) := by
        have hdsc := uPadicInt_descend_coherent a d d
        rw [h2d] at hdsc
        exact hdsc
      have hcongr := uUniPolyDerivEval_congr (UZModCommRing (p ^ (d + 1)))
        (uPadicPolyTrunc P d) (uPadicPolyTrunc P d)
        (uListRel_refl (UZModSetoid (p ^ (d + 1))).refl (uPadicPolyTrunc P d)) ha_desc
      rw [uUniPolyDerivEval_zmod_eq, uUniPolyDerivEval_zmod_eq] at hcongr
      rw [uUniPolyDerivEval_zmod_eq]
      exact (UZModSetoid (p ^ (d + 1))).trans hcongr hderiv_factor)
    hc_unit

/-- **Full `ℤ_p`-Native General-Valuation Hensel Specification (`uPadicHenselGeneralRootOfPadic_spec`)**:
    Existence (`P(r) ≈ 0`), proximity (`r_d ≡ a_d (mod p^{d+1})`, i.e., `‖r - a‖_p < ‖P'(a)‖_p`),
    and uniqueness (`P(b) ≈ 0 ∧ b_d ≡ a_d (mod p^{d+1}) → b ≈ r`) for any `a : UPadicIntSeq p` (`0` axioms). -/
theorem uPadicHenselGeneralRootOfPadic_spec (p : Nat) (hp : IsUPrimeNat p)
    (P : List (UPadicIntSeq p)) (a : UPadicIntSeq p) (d : Nat) (c : UGrothPair Nat)
    (hroot_val : (UZModSetoid (p ^ (2 * d + 1))).equiv
      ((uUniPolyEval (UPadicIntCommRing p) P a).approx (2 * d)) UGrothIntRing.zero)
    (hderiv_factor : (UZModSetoid (p ^ (d + 1))).equiv
      ((uUniPolyDerivEval (UPadicIntCommRing p) P a).approx d)
      (UGrothIntRing.mul ⟨p ^ d, 0⟩ c))
    (hc_unit : (UPrimeField p hp).apartZero c) :
    let r := uPadicHenselGeneralRootOfPadic p hp P a d c hroot_val hderiv_factor hc_unit
    (UPadicIntSetoid p).equiv (uUniPolyEval (UPadicIntCommRing p) P r) (UPadicIntCommRing p).zero ∧
    (UZModSetoid (p ^ (d + 1))).equiv (r.approx d) (a.approx d) ∧
    (∀ b : UPadicIntSeq p,
      (UPadicIntSetoid p).equiv (uUniPolyEval (UPadicIntCommRing p) P b) (UPadicIntCommRing p).zero →
      (UZModSetoid (p ^ (d + 1))).equiv (b.approx d) (a.approx d) →
      (UPadicIntSetoid p).equiv b r) := by
  have h2d : d + d = 2 * d := by
    rw [uNat_succ_mul 1 d, uNat_succ_mul 0 d, uNat_zero_mul d, uNat_zero_add d]
  have ha_desc : (UZModSetoid (p ^ (d + 1))).equiv (a.approx (2 * d)) (a.approx d) := by
    have hdsc := uPadicInt_descend_coherent a d d
    rw [h2d] at hdsc
    exact hdsc
  have hroot' : (UZModSetoid (p ^ (2 * d + 1))).equiv
      (uUniPolyEval (UZModCommRing (p ^ (2 * d + 1))) (uPadicPolyTrunc P (2 * d)) (a.approx (2 * d)))
      UGrothIntRing.zero := by
    rw [uPadicIntEval_approx] at hroot_val
    rw [uUniPolyEval_zmod_eq]
    exact hroot_val
  have hderiv' : (UZModSetoid (p ^ (d + 1))).equiv
      (uUniPolyDerivEval (UZModCommRing (p ^ (d + 1))) (uPadicPolyTrunc P d) (a.approx (2 * d)))
      (UGrothIntRing.mul ⟨p ^ d, 0⟩ c) := by
    rw [uPadicIntDerivEval_approx] at hderiv_factor
    have hcongr := uUniPolyDerivEval_congr (UZModCommRing (p ^ (d + 1)))
      (uPadicPolyTrunc P d) (uPadicPolyTrunc P d)
      (uListRel_refl (UZModSetoid (p ^ (d + 1))).refl (uPadicPolyTrunc P d)) ha_desc
    rw [uUniPolyDerivEval_zmod_eq, uUniPolyDerivEval_zmod_eq] at hcongr
    rw [uUniPolyDerivEval_zmod_eq]
    exact (UZModSetoid (p ^ (d + 1))).trans hcongr hderiv_factor
  have hbase := uPadicHenselGeneralRoot_eval_zero_and_prox p hp P (a.approx (2 * d)) d c hroot' hderiv' hc_unit
  refine ⟨hbase.1, (UZModSetoid (p ^ (d + 1))).trans hbase.2 ha_desc, ?_⟩
  intro b hb_root hb_prox
  exact uPadicHenselGeneralRoot_unique p hp P (a.approx (2 * d)) d c hroot' hderiv' hc_unit b hb_root
    ((UZModSetoid (p ^ (d + 1))).trans hb_prox ((UZModSetoid (p ^ (d + 1))).symm ha_desc))

end FieldLean.Core
