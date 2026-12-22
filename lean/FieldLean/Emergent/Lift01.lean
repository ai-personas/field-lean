import FieldLean.Core
import FieldLean.Categorical
import FieldLean.UniversalMath
import FieldLean.DiscoveredTheorems

set_option autoImplicit false

namespace AxiomaticCircuits
universe u

/-!
  Lift01 — Core Ring, Additive Cancellation, and Weil 2-Jet Local-Ring Unit Inversion
  Covers 41 order-free theorems across:
    - Any commutative ring core `C : m177_CommRingCore R`
    - Any non-ordered field `[NonOrderedField K]`
    - `GF5`
    - `m186d_Jet2 R` and `m186d_Jet2 K` and `m186d_Jet2 GF5`
-/

-- ============================================================================
-- Section 1: Universal Commutative-Ring Lifts (25 Additive/Cancellation Laws
--            + 13 OrderedField Ring Projections)
-- ============================================================================

abbrev lift01_ring_add_assoc {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.add (C.add a b) c = C.add a (C.add b c) :=
  C.add_assoc a b c

abbrev lift01_ring_add_comm {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.add a b = C.add b a :=
  C.add_comm a b

abbrev lift01_ring_zero_add {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.add C.zero a = a :=
  C.zero_add a

abbrev lift01_ring_add_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.add a C.zero = a :=
  C.add_zero a

abbrev lift01_ring_neg_add_cancel {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.add (C.neg a) a = C.zero :=
  C.neg_add_cancel a

abbrev lift01_ring_add_neg_cancel {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.add a (C.neg a) = C.zero :=
  C.add_neg_cancel a

abbrev lift01_ring_sub_eq_add_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.sub a b = C.add a (C.neg b) :=
  C.sub_def a b

abbrev lift01_ring_add_mul {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) :=
  C.right_distrib a b c

theorem lift01_ring_add_left_cancel {R : Type u} (C : m177_CommRingCore R)
    {a b c : R} (h : C.add a b = C.add a c) : b = c := by
  calc
    b = C.add C.zero b := (C.zero_add b).symm
    _ = C.add (C.add (C.neg a) a) b := by rw [C.neg_add_cancel]
    _ = C.add (C.neg a) (C.add a b) := C.add_assoc (C.neg a) a b
    _ = C.add (C.neg a) (C.add a c) := by rw [h]
    _ = C.add (C.add (C.neg a) a) c := (C.add_assoc (C.neg a) a c).symm
    _ = C.add C.zero c := by rw [C.neg_add_cancel]
    _ = c := C.zero_add c

theorem lift01_ring_add_right_cancel {R : Type u} (C : m177_CommRingCore R)
    {a b c : R} (h : C.add a c = C.add b c) : a = b := by
  apply lift01_ring_add_left_cancel C (a := c)
  rw [C.add_comm c a, C.add_comm c b]
  exact h

theorem lift01_ring_eq_neg_of_add_eq_zero {R : Type u} (C : m177_CommRingCore R)
    {a b : R} (h : C.add a b = C.zero) : a = C.neg b := by
  apply lift01_ring_add_right_cancel C (c := b)
  rw [h, C.neg_add_cancel]

theorem lift01_ring_neg_zero {R : Type u} (C : m177_CommRingCore R) :
    C.neg C.zero = C.zero :=
  (lift01_ring_eq_neg_of_add_eq_zero C (C.add_zero C.zero)).symm

theorem lift01_ring_neg_neg {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.neg (C.neg a) = a :=
  (lift01_ring_eq_neg_of_add_eq_zero C (C.add_neg_cancel a)).symm

theorem lift01_ring_eq_zero_of_neg_eq_zero {R : Type u} (C : m177_CommRingCore R)
    {a : R} (h : C.neg a = C.zero) : a = C.zero := by
  calc
    a = C.neg (C.neg a) := (lift01_ring_neg_neg C a).symm
    _ = C.neg C.zero := by rw [h]
    _ = C.zero := lift01_ring_neg_zero C

theorem lift01_ring_sub_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.sub a C.zero = a := by
  rw [C.sub_def, lift01_ring_neg_zero C, C.add_zero]

abbrev lift01_ring_sub_self {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.sub a a = C.zero := by
  rw [C.sub_def, C.add_neg_cancel]

theorem lift01_ring_sub_eq_zero_iff {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.sub a b = C.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : C.add a (C.neg b) = C.add b (C.neg b) := by
      rw [← C.sub_def, h, C.add_neg_cancel]
    exact lift01_ring_add_right_cancel C h1
  · intro h
    rw [h, lift01_ring_sub_self C]

theorem lift01_ring_add_add_add_comm {R : Type u} (C : m177_CommRingCore R) (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  calc
    C.add (C.add a b) (C.add c d)
      = C.add a (C.add b (C.add c d)) := C.add_assoc a b (C.add c d)
    _ = C.add a (C.add (C.add b c) d) := by rw [← C.add_assoc b c d]
    _ = C.add a (C.add (C.add c b) d) := by rw [C.add_comm b c]
    _ = C.add a (C.add c (C.add b d)) := by rw [C.add_assoc c b d]
    _ = C.add (C.add a c) (C.add b d) := (C.add_assoc a c (C.add b d)).symm

theorem lift01_ring_neg_add {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  symm
  apply lift01_ring_eq_neg_of_add_eq_zero C
  rw [lift01_ring_add_add_add_comm C, C.neg_add_cancel, C.neg_add_cancel, C.add_zero]

theorem lift01_ring_neg_sub {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.neg (C.sub a b) = C.sub b a := by
  rw [C.sub_def, C.sub_def, lift01_ring_neg_add C, lift01_ring_neg_neg C, C.add_comm]

theorem lift01_ring_sub_add_sub_comm {R : Type u} (C : m177_CommRingCore R) (a b c d : R) :
    C.add (C.sub a b) (C.sub c d) = C.sub (C.add a c) (C.add b d) := by
  rw [C.sub_def, C.sub_def, C.sub_def, lift01_ring_add_add_add_comm C, lift01_ring_neg_add C]

theorem lift01_ring_sub_add_cancel {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.add (C.sub a b) b = a := by
  rw [C.sub_def, C.add_assoc, C.neg_add_cancel, C.add_zero]

theorem lift01_ring_add_sub_cancel {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.sub (C.add a b) b = a := by
  rw [C.sub_def, C.add_assoc, C.add_neg_cancel, C.add_zero]

theorem lift01_ring_sub_add_sub_cancel {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.add (C.sub a b) (C.sub b c) = C.sub a c := by
  rw [C.sub_def, C.sub_def, C.sub_def]
  calc
    C.add (C.add a (C.neg b)) (C.add b (C.neg c))
      = C.add a (C.add (C.neg b) (C.add b (C.neg c))) := C.add_assoc a (C.neg b) (C.add b (C.neg c))
    _ = C.add a (C.add (C.add (C.neg b) b) (C.neg c)) := by rw [← C.add_assoc (C.neg b) b (C.neg c)]
    _ = C.add a (C.add C.zero (C.neg c)) := by rw [C.neg_add_cancel]
    _ = C.add a (C.neg c) := by rw [C.zero_add]

theorem lift01_ring_add_sub_assoc {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.add a (C.sub b c) = C.sub (C.add a b) c := by
  rw [C.sub_def, C.sub_def, C.add_assoc]

/-- Bundle capturing all 13 ring projections of `OrderedField` and all 25 core
    additive/subtractive/cancellation laws for any `m177_CommRingCore R`. -/
structure lift01_RingLawBundle {R : Type u} (C : m177_CommRingCore R) : Prop where
  add_add_add_comm : ∀ a b c d : R, C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d)
  add_assoc : ∀ a b c : R, C.add (C.add a b) c = C.add a (C.add b c)
  add_comm : ∀ a b : R, C.add a b = C.add b a
  add_left_cancel : ∀ {a b c : R}, C.add a b = C.add a c → b = c
  add_mul : ∀ a b c : R, C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c)
  add_neg_cancel : ∀ a : R, C.add a (C.neg a) = C.zero
  add_right_cancel : ∀ {a b c : R}, C.add a c = C.add b c → a = b
  add_sub_assoc : ∀ a b c : R, C.add a (C.sub b c) = C.sub (C.add a b) c
  add_sub_cancel : ∀ a b : R, C.sub (C.add a b) b = a
  add_zero : ∀ a : R, C.add a C.zero = a
  eq_neg_of_add_eq_zero : ∀ {a b : R}, C.add a b = C.zero → a = C.neg b
  eq_zero_of_neg_eq_zero : ∀ {a : R}, C.neg a = C.zero → a = C.zero
  left_distrib : ∀ a b c : R, C.mul a (C.add b c) = C.add (C.mul a b) (C.mul a c)
  mul_assoc : ∀ a b c : R, C.mul (C.mul a b) c = C.mul a (C.mul b c)
  mul_comm : ∀ a b : R, C.mul a b = C.mul b a
  mul_one : ∀ a : R, C.mul a C.one = a
  neg_add : ∀ a b : R, C.neg (C.add a b) = C.add (C.neg a) (C.neg b)
  neg_add_cancel : ∀ a : R, C.add (C.neg a) a = C.zero
  neg_neg : ∀ a : R, C.neg (C.neg a) = a
  neg_sub : ∀ a b : R, C.neg (C.sub a b) = C.sub b a
  neg_zero : C.neg C.zero = C.zero
  one_mul : ∀ a : R, C.mul C.one a = a
  sub_add_cancel : ∀ a b : R, C.add (C.sub a b) b = a
  sub_add_sub_cancel : ∀ a b c : R, C.add (C.sub a b) (C.sub b c) = C.sub a c
  sub_add_sub_comm : ∀ a b c d : R, C.add (C.sub a b) (C.sub c d) = C.sub (C.add a c) (C.add b d)
  sub_eq_add_neg : ∀ a b : R, C.sub a b = C.add a (C.neg b)
  sub_eq_zero_iff : ∀ a b : R, C.sub a b = C.zero ↔ a = b
  sub_self : ∀ a : R, C.sub a a = C.zero
  sub_zero : ∀ a : R, C.sub a C.zero = a
  zero_add : ∀ a : R, C.add C.zero a = a

theorem lift01_ring_law_bundle {R : Type u} (C : m177_CommRingCore R) :
    lift01_RingLawBundle C where
  add_add_add_comm := lift01_ring_add_add_add_comm C
  add_assoc := lift01_ring_add_assoc C
  add_comm := lift01_ring_add_comm C
  add_left_cancel := lift01_ring_add_left_cancel C
  add_mul := lift01_ring_add_mul C
  add_neg_cancel := lift01_ring_add_neg_cancel C
  add_right_cancel := lift01_ring_add_right_cancel C
  add_sub_assoc := lift01_ring_add_sub_assoc C
  add_sub_cancel := lift01_ring_add_sub_cancel C
  add_zero := lift01_ring_add_zero C
  eq_neg_of_add_eq_zero := lift01_ring_eq_neg_of_add_eq_zero C
  eq_zero_of_neg_eq_zero := lift01_ring_eq_zero_of_neg_eq_zero C
  left_distrib := C.left_distrib
  mul_assoc := C.mul_assoc
  mul_comm := C.mul_comm
  mul_one := C.mul_one
  neg_add := lift01_ring_neg_add C
  neg_add_cancel := lift01_ring_neg_add_cancel C
  neg_neg := lift01_ring_neg_neg C
  neg_sub := lift01_ring_neg_sub C
  neg_zero := lift01_ring_neg_zero C
  one_mul := C.one_mul
  sub_add_cancel := lift01_ring_sub_add_cancel C
  sub_add_sub_cancel := lift01_ring_sub_add_sub_cancel C
  sub_add_sub_comm := lift01_ring_sub_add_sub_comm C
  sub_eq_add_neg := lift01_ring_sub_eq_add_neg C
  sub_eq_zero_iff := lift01_ring_sub_eq_zero_iff C
  sub_self := lift01_ring_sub_self C
  sub_zero := lift01_ring_sub_zero C
  zero_add := lift01_ring_zero_add C

-- Explicit instantiations across NonOrderedField K, GF5, m186d_Jet2 R, m186d_Jet2 GF5

theorem lift01_nof_ring_laws (K : Type u) [NonOrderedField K] :
    lift01_RingLawBundle (univNoFToCommRingCore K) :=
  lift01_ring_law_bundle (univNoFToCommRingCore K)

theorem lift01_gf5_ring_laws :
    lift01_RingLawBundle univGF5CommRingCore :=
  lift01_ring_law_bundle univGF5CommRingCore

theorem lift01_ringJet2_ring_laws {R : Type u} (C : m177_CommRingCore R) :
    lift01_RingLawBundle (disc_ringJet2CommRingCore C) :=
  lift01_ring_law_bundle (disc_ringJet2CommRingCore C)

theorem lift01_gf5_jet2_ring_laws :
    lift01_RingLawBundle (disc_ringJet2CommRingCore univGF5CommRingCore) :=
  lift01_ring_law_bundle (disc_ringJet2CommRingCore univGF5CommRingCore)

-- ============================================================================
-- Section 2: NonOrderedField & GF5 Order-Free Division / Inverse Laws
-- ============================================================================

structure lift01_DivInvBundle (K : Type u) [NonOrderedField K] : Prop where
  div_def : ∀ a b : K, a / b = a * NonOrderedField.inv b
  inv_mul_cancel : ∀ {a : K}, a ≠ 0 → NonOrderedField.inv a * a = 1
  mul_inv_cancel : ∀ {a : K}, a ≠ 0 → a * NonOrderedField.inv a = 1

theorem lift01_nof_div_inv_bundle (K : Type u) [NonOrderedField K] :
    lift01_DivInvBundle K where
  div_def := NonOrderedField.div_def
  inv_mul_cancel := NonOrderedField.inv_mul_cancel
  mul_inv_cancel := NonOrderedField.mul_inv_cancel

theorem lift01_gf5_div_inv_bundle :
    lift01_DivInvBundle GF5 :=
  lift01_nof_div_inv_bundle GF5

private theorem lift01_nof_mul_zero {K : Type u} [NonOrderedField K] (a : K) :
    a * (0 : K) = 0 := by
  let C := univNoFToCommRingCore K
  have h : C.add (C.mul a C.zero) C.zero = C.add (C.mul a C.zero) (C.mul a C.zero) := by
    calc
      C.add (C.mul a C.zero) C.zero = C.mul a C.zero := C.add_zero _
      _ = C.mul a (C.add C.zero C.zero) := by rw [C.add_zero]
      _ = C.add (C.mul a C.zero) (C.mul a C.zero) := C.left_distrib a C.zero C.zero
  exact (lift01_ring_add_left_cancel C h).symm

private theorem lift01_nof_zero_mul {K : Type u} [NonOrderedField K] (a : K) :
    (0 : K) * a = 0 := by
  rw [NonOrderedField.mul_comm, lift01_nof_mul_zero]

private theorem lift01_nof_mul_neg {K : Type u} [NonOrderedField K] (a b : K) :
    a * (-b) = -(a * b) := by
  let C := univNoFToCommRingCore K
  change C.mul a (C.neg b) = C.neg (C.mul a b)
  apply lift01_ring_eq_neg_of_add_eq_zero C
  calc
    C.add (C.mul a (C.neg b)) (C.mul a b)
      = C.mul a (C.add (C.neg b) b) := (C.left_distrib a (C.neg b) b).symm
    _ = C.mul a C.zero := by rw [C.neg_add_cancel]
    _ = C.zero := lift01_nof_mul_zero a

private theorem lift01_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  rw [NonOrderedField.mul_comm (-a) b, lift01_nof_mul_neg, NonOrderedField.mul_comm b a]

private theorem lift01_nof_mul_ne_zero {K : Type u} [NonOrderedField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : NonOrderedField.inv a * (a * b) = 0 := by
    rw [hab, lift01_nof_mul_zero]
  rw [← NonOrderedField.mul_assoc, NonOrderedField.inv_mul_cancel ha, NonOrderedField.one_mul] at h1
  exact hb h1

private theorem lift01_nof_inv_mul_distrib {K : Type u} [NonOrderedField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    NonOrderedField.inv (a * b) = NonOrderedField.inv a * NonOrderedField.inv b := by
  have hab : a * b ≠ 0 := lift01_nof_mul_ne_zero ha hb
  calc
    NonOrderedField.inv (a * b)
      = NonOrderedField.inv (a * b) * NonOrderedField.one := (NonOrderedField.mul_one _).symm
    _ = NonOrderedField.inv (a * b) * ((a * NonOrderedField.inv a) * (b * NonOrderedField.inv b)) := by
          rw [NonOrderedField.mul_inv_cancel ha, NonOrderedField.mul_inv_cancel hb, NonOrderedField.one_mul]
    _ = NonOrderedField.inv (a * b) * ((a * b) * (NonOrderedField.inv a * NonOrderedField.inv b)) := by
          have hswap : (a * NonOrderedField.inv a) * (b * NonOrderedField.inv b) =
                       (a * b) * (NonOrderedField.inv a * NonOrderedField.inv b) := by
            rw [NonOrderedField.mul_assoc a (NonOrderedField.inv a) (b * NonOrderedField.inv b)]
            rw [← NonOrderedField.mul_assoc (NonOrderedField.inv a) b (NonOrderedField.inv b)]
            rw [NonOrderedField.mul_comm (NonOrderedField.inv a) b]
            rw [NonOrderedField.mul_assoc b (NonOrderedField.inv a) (NonOrderedField.inv b)]
            rw [← NonOrderedField.mul_assoc a b (NonOrderedField.inv a * NonOrderedField.inv b)]
          rw [hswap]
    _ = (NonOrderedField.inv (a * b) * (a * b)) * (NonOrderedField.inv a * NonOrderedField.inv b) :=
          (NonOrderedField.mul_assoc _ _ _).symm
    _ = NonOrderedField.one * (NonOrderedField.inv a * NonOrderedField.inv b) := by
          rw [NonOrderedField.inv_mul_cancel hab]
    _ = NonOrderedField.inv a * NonOrderedField.inv b := NonOrderedField.one_mul _

private theorem lift01_nof_mul_sub {K : Type u} [NonOrderedField K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [NonOrderedField.sub_def, NonOrderedField.sub_def, NonOrderedField.left_distrib, lift01_nof_mul_neg]

private theorem lift01_nof_mul_inv_of_factor {K : Type u} [NonOrderedField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * NonOrderedField.inv (a * b) = NonOrderedField.inv b := by
  rw [lift01_nof_inv_mul_distrib ha hb, ← NonOrderedField.mul_assoc,
      NonOrderedField.mul_inv_cancel ha, NonOrderedField.one_mul]

private theorem lift01_nof_mul_div_cancel_left {K : Type u} [NonOrderedField K]
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * (c / (a * b)) = c / b := by
  rw [NonOrderedField.div_def, NonOrderedField.div_def]
  rw [NonOrderedField.mul_comm c (NonOrderedField.inv (a * b))]
  rw [← NonOrderedField.mul_assoc, lift01_nof_mul_inv_of_factor ha hb,
      NonOrderedField.mul_comm]

-- ============================================================================
-- Section 3: Weil 2-Jet Local-Ring Division, Inverse & Unit Classification
-- ============================================================================

theorem lift01_jet2_div_def {K : Type u} [NonOrderedField K] (x y : m186d_Jet2 K) :
    m186d_divJet2 x y = m186d_mulJet2 x (m186d_invJet2 y) :=
  rfl

private theorem lift01_nof_one_div {K : Type u} [NonOrderedField K] (a : K) :
    (1 : K) / a = NonOrderedField.inv a := by
  rw [NonOrderedField.div_def]
  exact NonOrderedField.one_mul (NonOrderedField.inv a)

theorem lift01_jet2_mul_inv_cancel {K : Type u} [NonOrderedField K]
    {u : m186d_Jet2 K} (hu : u.val ≠ 0) :
    m186d_mulJet2 u (m186d_invJet2 u) = m186d_oneJet2 := by
  have ha : u.val ≠ 0 := hu
  have hsq : NonOrderedField.sq u.val ≠ 0 := lift01_nof_mul_ne_zero ha ha
  cases u with
  | mk a b c =>
    change m186d_Jet2.mk
      (a * (1 / a))
      (a * (-b / NonOrderedField.sq a) + b * (1 / a))
      (a * ((NonOrderedField.sq b - a * c) / (a * NonOrderedField.sq a))
        + b * (-b / NonOrderedField.sq a)
        + c * (1 / a))
      = m186d_Jet2.mk 1 0 0
    have hval : a * (1 / a) = 1 := by
      rw [lift01_nof_one_div]
      exact NonOrderedField.mul_inv_cancel ha
    have hd1 : a * (-b / NonOrderedField.sq a) + b * (1 / a) = 0 := by
      have t1 : a * (-b / NonOrderedField.sq a) = -(b * NonOrderedField.inv a) := by
        rw [show NonOrderedField.sq a = a * a from rfl]
        rw [lift01_nof_mul_div_cancel_left ha ha]
        rw [NonOrderedField.div_def, lift01_nof_neg_mul]
      have t2 : b * (1 / a) = b * NonOrderedField.inv a := by
        rw [lift01_nof_one_div]
      rw [t1, t2]
      exact NonOrderedField.neg_add_cancel (b * NonOrderedField.inv a)
    have hd2 : a * ((NonOrderedField.sq b - a * c) / (a * NonOrderedField.sq a))
        + b * (-b / NonOrderedField.sq a)
        + c * (1 / a) = 0 := by
      have t1 : a * ((NonOrderedField.sq b - a * c) / (a * NonOrderedField.sq a))
          = (NonOrderedField.sq b - a * c) * NonOrderedField.inv (NonOrderedField.sq a) := by
        rw [lift01_nof_mul_div_cancel_left ha hsq, NonOrderedField.div_def]
      have t1' : (NonOrderedField.sq b - a * c) * NonOrderedField.inv (NonOrderedField.sq a)
          = NonOrderedField.sq b * NonOrderedField.inv (NonOrderedField.sq a)
            - c * NonOrderedField.inv a := by
        rw [NonOrderedField.mul_comm _ (NonOrderedField.inv (NonOrderedField.sq a)),
            lift01_nof_mul_sub]
        have hleft : NonOrderedField.inv (NonOrderedField.sq a) * NonOrderedField.sq b
            = NonOrderedField.sq b * NonOrderedField.inv (NonOrderedField.sq a) :=
          NonOrderedField.mul_comm _ _
        have hright : NonOrderedField.inv (NonOrderedField.sq a) * (a * c)
            = c * NonOrderedField.inv a := by
          calc
            NonOrderedField.inv (NonOrderedField.sq a) * (a * c)
              = (a * c) * NonOrderedField.inv (a * a) := NonOrderedField.mul_comm _ _
            _ = (c * a) * NonOrderedField.inv (a * a) := by rw [NonOrderedField.mul_comm a c]
            _ = c * (a * NonOrderedField.inv (a * a)) := NonOrderedField.mul_assoc _ _ _
            _ = c * NonOrderedField.inv a := by rw [lift01_nof_mul_inv_of_factor ha ha]
        rw [hleft, hright]
      have t2 : b * (-b / NonOrderedField.sq a)
          = -(NonOrderedField.sq b * NonOrderedField.inv (NonOrderedField.sq a)) := by
        rw [NonOrderedField.div_def, lift01_nof_neg_mul, lift01_nof_mul_neg]
        rw [← NonOrderedField.mul_assoc]
        rfl
      have t3 : c * (1 / a) = c * NonOrderedField.inv a := by
        rw [lift01_nof_one_div]
      rw [t1, t1', t2, t3]
      let C := univNoFToCommRingCore K
      let X := NonOrderedField.sq b * NonOrderedField.inv (NonOrderedField.sq a)
      let Y := c * NonOrderedField.inv a
      change C.add (C.add (C.sub X Y) (C.neg X)) Y = C.zero
      rw [C.sub_def, C.add_assoc X (C.neg Y) (C.neg X), C.add_comm (C.neg Y) (C.neg X),
          ← C.add_assoc X (C.neg X) (C.neg Y), C.add_neg_cancel, C.zero_add, C.neg_add_cancel]
    rw [hval, hd1, hd2]

theorem lift01_jet2_inv_mul_cancel {K : Type u} [NonOrderedField K]
    {u : m186d_Jet2 K} (hu : u.val ≠ 0) :
    m186d_mulJet2 (m186d_invJet2 u) u = m186d_oneJet2 := by
  have hcomm := (m186d_jet2CommRingCore K).mul_comm (m186d_invJet2 u) u
  calc
    m186d_mulJet2 (m186d_invJet2 u) u = m186d_mulJet2 u (m186d_invJet2 u) := hcomm
    _ = m186d_oneJet2 := lift01_jet2_mul_inv_cancel hu

/-- Non-unit half of local-ring classification: if `u.val = 0`, then for every `v`,
    `(u * v).val = 0 ≠ 1`. -/
theorem lift01_jet2_not_unit_of_val_eq_zero {K : Type u} [NonOrderedField K]
    {u : m186d_Jet2 K} (hu : u.val = 0) (v : m186d_Jet2 K) :
    (m186d_mulJet2 u v).val = 0 ∧ m186d_mulJet2 u v ≠ m186d_oneJet2 := by
  have hv : (m186d_mulJet2 u v).val = 0 := by
    change u.val * v.val = 0
    rw [hu, lift01_nof_zero_mul]
  refine ⟨hv, ?_⟩
  intro h
  have hval : (m186d_mulJet2 u v).val = (1 : K) := congrArg m186d_Jet2.val h
  rw [hv] at hval
  exact NonOrderedField.zero_ne_one hval

/-- Exact Weil 2-jet local-ring unit classification over any `[NonOrderedField K]`:
    `u` has a two-sided multiplicative inverse in `m186d_Jet2 K` iff `u.val ≠ 0`. -/
theorem lift01_jet2_isUnit_iff_val_ne_zero {K : Type u} [NonOrderedField K]
    (u : m186d_Jet2 K) :
    (∃ v : m186d_Jet2 K,
      m186d_mulJet2 u v = m186d_oneJet2 ∧ m186d_mulJet2 v u = m186d_oneJet2)
    ↔ u.val ≠ 0 := by
  constructor
  · rintro ⟨v, huv, _⟩ hzero
    exact (lift01_jet2_not_unit_of_val_eq_zero hzero v).2 huv
  · intro hu
    exact ⟨m186d_invJet2 u, lift01_jet2_mul_inv_cancel hu, lift01_jet2_inv_mul_cancel hu⟩

/-- Specialization of the Weil 2-jet local-ring unit classification to `m186d_Jet2 GF5`. -/
theorem lift01_gf5_jet2_isUnit_iff (u : m186d_Jet2 GF5) :
    (∃ v : m186d_Jet2 GF5,
      m186d_mulJet2 u v = m186d_oneJet2 ∧ m186d_mulJet2 v u = m186d_oneJet2)
    ↔ u.val ≠ GF5.z0 :=
  lift01_jet2_isUnit_iff_val_ne_zero u

-- ============================================================================
-- Section 4: Concrete GF5 2-Jet Maximal Ideal (25 Nilpotents vs 100 Units)
-- ============================================================================

private def lift01_gf5All : List GF5 :=
  [GF5.z0, GF5.z1, GF5.z2, GF5.z3, GF5.z4]

private def lift01_gf5Jet2All : List (m186d_Jet2 GF5) :=
  lift01_gf5All.flatMap fun a =>
    lift01_gf5All.flatMap fun b =>
      lift01_gf5All.map fun c => m186d_Jet2.mk a b c

private def lift01_gf5IsZeroVal (u : m186d_Jet2 GF5) : Bool :=
  match u.val with
  | GF5.z0 => true
  | _ => false

private def lift01_gf5IsUnitVal (u : m186d_Jet2 GF5) : Bool :=
  match u.val with
  | GF5.z0 => false
  | _ => true

/-- Every element of the maximal ideal `𝔪 = {u | u.val = 0}` in `m186d_Jet2 GF5` is
    nilpotent of index at most 3 (`u^3 = 0`). -/
theorem lift01_gf5_jet2_nilpotent_cube {u : m186d_Jet2 GF5} (hu : u.val = GF5.z0) :
    m186d_mulJet2 (m186d_mulJet2 u u) u = m186d_zeroJet2 := by
  cases u with
  | mk a b c =>
    cases a with
    | z0 =>
      cases b <;> cases c <;> rfl
    | z1 => cases hu
    | z2 => cases hu
    | z3 => cases hu
    | z4 => cases hu

private theorem lift01_length_append {α : Type u} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    let ih := lift01_length_append xs ys
    Eq.trans (congrArg Nat.succ ih) (Nat.succ_add xs.length ys.length).symm

private theorem lift01_filter_append {α : Type u} (p : α → Bool) :
    ∀ (xs ys : List α), (xs ++ ys).filter p = xs.filter p ++ ys.filter p
  | [], _ => rfl
  | x :: xs, ys => by
    change (match p x with
      | true => x :: (xs ++ ys).filter p
      | false => (xs ++ ys).filter p) =
      (match p x with
      | true => x :: xs.filter p
      | false => xs.filter p) ++ ys.filter p
    cases p x
    · exact lift01_filter_append p xs ys
    · exact congrArg (List.cons x) (lift01_filter_append p xs ys)

private theorem lift01_filter_length_append {α : Type u} (p : α → Bool) (xs ys : List α) :
    ((xs ++ ys).filter p).length = (xs.filter p).length + (ys.filter p).length :=
  Eq.trans (congrArg List.length (lift01_filter_append p xs ys))
           (lift01_length_append (xs.filter p) (ys.filter p))

private def lift01_gf5Cell (a b : GF5) : List (m186d_Jet2 GF5) :=
  lift01_gf5All.map fun c => m186d_Jet2.mk a b c

private def lift01_gf5Row (a : GF5) : List (m186d_Jet2 GF5) :=
  lift01_gf5Cell a GF5.z0 ++ (lift01_gf5Cell a GF5.z1 ++
  (lift01_gf5Cell a GF5.z2 ++ (lift01_gf5Cell a GF5.z3 ++ lift01_gf5Cell a GF5.z4)))

private theorem lift01_gf5Row_length (a : GF5) : (lift01_gf5Row a).length = 25 := rfl

private theorem lift01_gf5Row_filter0_length (a : GF5) :
    ((lift01_gf5Row a).filter lift01_gf5IsZeroVal).length =
      match a with | GF5.z0 => 25 | _ => 0 := by
  cases a <;> rfl

private theorem lift01_gf5Row_filter1_length (a : GF5) :
    ((lift01_gf5Row a).filter lift01_gf5IsUnitVal).length =
      match a with | GF5.z0 => 0 | _ => 25 := by
  cases a <;> rfl

/-- Exact cardinality split of the 125-element local ring `m186d_Jet2 GF5`:
    `25` nilpotent maximal-ideal elements vs `100` invertible units. -/
theorem lift01_gf5_jet2_counts :
    lift01_gf5Jet2All.length = 125 ∧
    (lift01_gf5Jet2All.filter lift01_gf5IsZeroVal).length = 25 ∧
    (lift01_gf5Jet2All.filter lift01_gf5IsUnitVal).length = 100 := by
  have heq : lift01_gf5Jet2All =
      lift01_gf5Row GF5.z0 ++ (lift01_gf5Row GF5.z1 ++
      (lift01_gf5Row GF5.z2 ++ (lift01_gf5Row GF5.z3 ++ lift01_gf5Row GF5.z4))) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, lift01_length_append, lift01_length_append, lift01_length_append,
        lift01_length_append, lift01_gf5Row_length, lift01_gf5Row_length,
        lift01_gf5Row_length, lift01_gf5Row_length, lift01_gf5Row_length]
  · rw [heq, lift01_filter_length_append, lift01_filter_length_append,
        lift01_filter_length_append, lift01_filter_length_append,
        lift01_gf5Row_filter0_length, lift01_gf5Row_filter0_length,
        lift01_gf5Row_filter0_length, lift01_gf5Row_filter0_length,
        lift01_gf5Row_filter0_length]
    rfl
  · rw [heq, lift01_filter_length_append, lift01_filter_length_append,
        lift01_filter_length_append, lift01_filter_length_append,
        lift01_gf5Row_filter1_length, lift01_gf5Row_filter1_length,
        lift01_gf5Row_filter1_length, lift01_gf5Row_filter1_length,
        lift01_gf5Row_filter1_length]
    rfl

/-- Concrete two-sided inverse witness for `u = ⟨2, 1, 3⟩` in `m186d_Jet2 GF5`. -/
theorem lift01_gf5_jet2_unit_witness :
    let u : m186d_Jet2 GF5 := m186d_Jet2.mk GF5.z2 GF5.z1 GF5.z3
    m186d_mulJet2 u (m186d_invJet2 u) = m186d_oneJet2 ∧
    m186d_mulJet2 (m186d_invJet2 u) u = m186d_oneJet2 := by
  constructor <;> rfl

-- ============================================================================
-- Section 5: Slice Synthesis Theorem (Uniting All 4 Carriers & All 41 Items)
-- ============================================================================

theorem lift01_slice_synthesis (K : Type u) [NonOrderedField K] :
    lift01_RingLawBundle (univNoFToCommRingCore K) ∧
    lift01_RingLawBundle univGF5CommRingCore ∧
    lift01_RingLawBundle (m186d_jet2CommRingCore K) ∧
    lift01_RingLawBundle (disc_ringJet2CommRingCore univGF5CommRingCore) ∧
    lift01_DivInvBundle K ∧
    lift01_DivInvBundle GF5 ∧
    (∀ u : m186d_Jet2 K,
      (∃ v : m186d_Jet2 K,
        m186d_mulJet2 u v = m186d_oneJet2 ∧ m186d_mulJet2 v u = m186d_oneJet2)
      ↔ u.val ≠ 0) ∧
    (∀ u : m186d_Jet2 GF5,
      (∃ v : m186d_Jet2 GF5,
        m186d_mulJet2 u v = m186d_oneJet2 ∧ m186d_mulJet2 v u = m186d_oneJet2)
      ↔ u.val ≠ GF5.z0) ∧
    (∀ u : m186d_Jet2 GF5, u.val = GF5.z0 →
      m186d_mulJet2 (m186d_mulJet2 u u) u = m186d_zeroJet2) ∧
    (lift01_gf5Jet2All.length = 125 ∧
     (lift01_gf5Jet2All.filter lift01_gf5IsZeroVal).length = 25 ∧
     (lift01_gf5Jet2All.filter lift01_gf5IsUnitVal).length = 100) := by
  exact ⟨lift01_nof_ring_laws K,
         lift01_gf5_ring_laws,
         lift01_ring_law_bundle (m186d_jet2CommRingCore K),
         lift01_gf5_jet2_ring_laws,
         lift01_nof_div_inv_bundle K,
         lift01_gf5_div_inv_bundle,
         lift01_jet2_isUnit_iff_val_ne_zero,
         lift01_gf5_jet2_isUnit_iff,
         fun _ hu => lift01_gf5_jet2_nilpotent_cube hu,
         lift01_gf5_jet2_counts⟩

-- ============================================================================
-- Zero-Axiom Audit on Every Public Theorem
-- ============================================================================

#print axioms AxiomaticCircuits.lift01_ring_add_left_cancel
#print axioms AxiomaticCircuits.lift01_ring_add_right_cancel
#print axioms AxiomaticCircuits.lift01_ring_eq_neg_of_add_eq_zero
#print axioms AxiomaticCircuits.lift01_ring_neg_zero
#print axioms AxiomaticCircuits.lift01_ring_neg_neg
#print axioms AxiomaticCircuits.lift01_ring_eq_zero_of_neg_eq_zero
#print axioms AxiomaticCircuits.lift01_ring_sub_zero
#print axioms AxiomaticCircuits.lift01_ring_sub_eq_zero_iff
#print axioms AxiomaticCircuits.lift01_ring_add_add_add_comm
#print axioms AxiomaticCircuits.lift01_ring_neg_add
#print axioms AxiomaticCircuits.lift01_ring_neg_sub
#print axioms AxiomaticCircuits.lift01_ring_sub_add_sub_comm
#print axioms AxiomaticCircuits.lift01_ring_sub_add_cancel
#print axioms AxiomaticCircuits.lift01_ring_add_sub_cancel
#print axioms AxiomaticCircuits.lift01_ring_sub_add_sub_cancel
#print axioms AxiomaticCircuits.lift01_ring_add_sub_assoc
#print axioms AxiomaticCircuits.lift01_ring_law_bundle
#print axioms AxiomaticCircuits.lift01_nof_ring_laws
#print axioms AxiomaticCircuits.lift01_gf5_ring_laws
#print axioms AxiomaticCircuits.lift01_ringJet2_ring_laws
#print axioms AxiomaticCircuits.lift01_gf5_jet2_ring_laws
#print axioms AxiomaticCircuits.lift01_nof_div_inv_bundle
#print axioms AxiomaticCircuits.lift01_gf5_div_inv_bundle
#print axioms AxiomaticCircuits.lift01_jet2_div_def
#print axioms AxiomaticCircuits.lift01_jet2_mul_inv_cancel
#print axioms AxiomaticCircuits.lift01_jet2_inv_mul_cancel
#print axioms AxiomaticCircuits.lift01_jet2_not_unit_of_val_eq_zero
#print axioms AxiomaticCircuits.lift01_jet2_isUnit_iff_val_ne_zero
#print axioms AxiomaticCircuits.lift01_gf5_jet2_isUnit_iff
#print axioms AxiomaticCircuits.lift01_gf5_jet2_nilpotent_cube
#print axioms AxiomaticCircuits.lift01_gf5_jet2_counts
#print axioms AxiomaticCircuits.lift01_gf5_jet2_unit_witness
#print axioms AxiomaticCircuits.lift01_slice_synthesis


-- ============================================================================
-- Order-Forgetting Bridges & Shared Canonical Ring Helpers (Used by Lift02-10)
-- ============================================================================

/-- Explicit order-forgetting bridge from `[OrderedField F]` to `m177_CommRingCore F`.
    Defined as an explicit adapter `def` (not a global orphan instance) to avoid
    typeclass coherence diamonds. -/
def lift_orderedFieldToCommRingCore (F : Type u) [OrderedField F] : m177_CommRingCore F where
  zero := OrderedField.zero
  one := OrderedField.one
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  sub_def := OrderedField.sub_def
  add_assoc := OrderedField.add_assoc
  add_comm := OrderedField.add_comm
  zero_add := OrderedField.zero_add
  add_zero := OrderedField.add_zero
  neg_add_cancel := OrderedField.neg_add_cancel
  add_neg_cancel := OrderedField.add_neg_cancel
  mul_assoc := OrderedField.mul_assoc
  mul_comm := OrderedField.mul_comm
  one_mul := OrderedField.one_mul
  mul_one := OrderedField.mul_one
  left_distrib := OrderedField.left_distrib
  right_distrib := OrderedField.right_distrib

/-- Explicit order-forgetting bridge from `[OrderedField F]` to `NonOrderedField F`.
    Defined as an explicit adapter `def` (not a global orphan instance) to avoid
    typeclass coherence diamonds. -/
def lift_orderedFieldToNonOrderedField (F : Type u) [OrderedField F] : NonOrderedField F where
  zero := OrderedField.zero
  one := OrderedField.one
  inv := OrderedField.inv
  zero_ne_one := fun h => OrderedField.lt_irrefl OrderedField.zero (Eq.ndrec (motive := fun x => OrderedField.zero < x) OrderedField.zero_lt_one h.symm)
  sub_def := OrderedField.sub_def
  div_def := OrderedField.div_def
  add_assoc := OrderedField.add_assoc
  add_comm := OrderedField.add_comm
  zero_add := OrderedField.zero_add
  add_zero := OrderedField.add_zero
  neg_add_cancel := OrderedField.neg_add_cancel
  add_neg_cancel := OrderedField.add_neg_cancel
  mul_assoc := OrderedField.mul_assoc
  mul_comm := OrderedField.mul_comm
  one_mul := OrderedField.one_mul
  mul_one := OrderedField.mul_one
  mul_inv_cancel := OrderedField.mul_inv_cancel
  inv_mul_cancel := OrderedField.inv_mul_cancel
  left_distrib := OrderedField.left_distrib
  right_distrib := OrderedField.right_distrib

theorem lift_ring_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero := by
  have h : C.add (C.mul a C.zero) C.zero = C.add (C.mul a C.zero) (C.mul a C.zero) := by
    calc C.add (C.mul a C.zero) C.zero
        = C.mul a C.zero := C.add_zero _
      _ = C.mul a (C.add C.zero C.zero) := by rw [C.add_zero]
      _ = C.add (C.mul a C.zero) (C.mul a C.zero) := C.left_distrib a C.zero C.zero
  exact (lift01_ring_add_left_cancel C h).symm

theorem lift_ring_zero_mul {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul C.zero a = C.zero := by
  rw [C.mul_comm, lift_ring_mul_zero]

theorem lift_ring_sub_self {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.sub a a = C.zero := by
  rw [C.sub_def, C.add_neg_cancel]

theorem lift_ring_neg_mul {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  apply lift01_ring_eq_neg_of_add_eq_zero C
  rw [← C.right_distrib, C.neg_add_cancel, lift_ring_zero_mul]

theorem lift_ring_mul_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  rw [C.mul_comm, lift_ring_neg_mul, C.mul_comm]

theorem lift_ring_neg_mul_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul (C.neg a) (C.neg b) = C.mul a b := by
  rw [lift_ring_neg_mul, lift_ring_mul_neg, lift01_ring_neg_neg]

-- ============================================================================
-- Genuine Order-Free Polynomial & Circuit Algebraic Lifts
-- ============================================================================

/-- Wheatstone bridge determinant balance over any commutative ring `C`:
    `R1 * R4 - R2 * R3 = 0 ↔ R1 * R4 = R2 * R3`. -/
theorem lift01_wheatstone_det_balance {R : Type u} (C : m177_CommRingCore R)
    (R1 R2 R3 R4 : R) :
    C.sub (C.mul R1 R4) (C.mul R2 R3) = C.zero ↔ C.mul R1 R4 = C.mul R2 R3 :=
  lift01_ring_sub_eq_zero_iff C (C.mul R1 R4) (C.mul R2 R3)

/-- 2-branch Tellegen inner-product orthogonality over any commutative ring `C`:
    if `i1 + i2 = 0` (KCL) and `v1 = v2` (KVL), then `v1 * i1 + v2 * i2 = 0`. -/
theorem lift01_tellegen_inner_product_orthogonality {R : Type u} (C : m177_CommRingCore R)
    (v1 v2 i1 i2 : R)
    (h_kcl : C.add i1 i2 = C.zero)
    (h_kvl : v1 = v2) :
    C.add (C.mul v1 i1) (C.mul v2 i2) = C.zero := by
  rw [h_kvl, ← C.left_distrib, h_kcl, lift_ring_mul_zero]

/-- Boucherot reactive power duality over any commutative ring `C`:
    if `qL + qC = 0`, then total apparent-power squared `(p^2 + (qL + qC)^2)` collapses
    to `p^2` and dual branch power splits linearly `v * (iL + iC) = v * iL + v * iC`. -/
theorem lift01_boucherot_reactive_power_duality {R : Type u} (C : m177_CommRingCore R)
    (p qL qC v iL iC : R) (h_res : C.add qL qC = C.zero) :
    C.add (C.mul p p) (C.mul (C.add qL qC) (C.add qL qC)) = C.mul p p ∧
    C.mul v (C.add iL iC) = C.add (C.mul v iL) (C.mul v iC) := by
  refine ⟨?_, C.left_distrib v iL iC⟩
  rw [h_res, lift_ring_mul_zero, C.add_zero]

/-- Cayley `S ↔ Z` bilinear transform involution over any `NonOrderedField K`:
    given `S = (Z - Z0) / (Z + Z0)` with `Z + Z0 ≠ 0`, `1 - S ≠ 0`, and
    `Z0 * (1 + S) / (1 - S) = Z`. -/
theorem lift01_cayley_bilinear_transform_involution {K : Type u} [NonOrderedField K]
    (Z Z0 : K)
    (h_den : Z + Z0 ≠ NonOrderedField.zero)
    (h_two : (NonOrderedField.one + NonOrderedField.one : K) ≠ NonOrderedField.zero)
    (h_z0 : Z0 ≠ NonOrderedField.zero) :
    let S := (Z - Z0) / (Z + Z0)
    Z0 * (NonOrderedField.one + S) = Z * (NonOrderedField.one - S) ∧
    (NonOrderedField.one - S) ≠ NonOrderedField.zero := by
  have hS_mul : ((Z - Z0) / (Z + Z0)) * (Z + Z0) = Z - Z0 := by
    rw [NonOrderedField.div_def, NonOrderedField.mul_assoc,
        NonOrderedField.inv_mul_cancel h_den, NonOrderedField.mul_one]
  let CK := univNoFToCommRingCore K
  have h1pS : (NonOrderedField.one + (Z - Z0) / (Z + Z0)) * (Z + Z0) =
      (NonOrderedField.one + NonOrderedField.one) * Z := by
    calc (NonOrderedField.one + (Z - Z0) / (Z + Z0)) * (Z + Z0)
        = NonOrderedField.one * (Z + Z0) + ((Z - Z0) / (Z + Z0)) * (Z + Z0) :=
          NonOrderedField.right_distrib _ _ _
      _ = (Z + Z0) + (Z - Z0) := by rw [NonOrderedField.one_mul, hS_mul]
      _ = (Z + Z) + (Z0 + (-Z0)) := by
          rw [NonOrderedField.sub_def]
          exact lift01_ring_add_add_add_comm CK Z Z0 Z (-Z0)
      _ = Z + Z := by rw [NonOrderedField.add_neg_cancel, NonOrderedField.add_zero]
      _ = (NonOrderedField.one + NonOrderedField.one) * Z := by
          rw [NonOrderedField.right_distrib, NonOrderedField.one_mul]
  have h1mS : (NonOrderedField.one - (Z - Z0) / (Z + Z0)) * (Z + Z0) =
      (NonOrderedField.one + NonOrderedField.one) * Z0 := by
    calc (NonOrderedField.one - (Z - Z0) / (Z + Z0)) * (Z + Z0)
        = (NonOrderedField.one + -((Z - Z0) / (Z + Z0))) * (Z + Z0) := by
          rw [NonOrderedField.sub_def]
      _ = NonOrderedField.one * (Z + Z0) + (-((Z - Z0) / (Z + Z0))) * (Z + Z0) :=
          NonOrderedField.right_distrib _ _ _
      _ = (Z + Z0) + -(Z - Z0) := by
          have hnm : (-((Z - Z0) / (Z + Z0))) * (Z + Z0) = -(((Z - Z0) / (Z + Z0)) * (Z + Z0)) :=
            lift_ring_neg_mul CK _ _
          rw [NonOrderedField.one_mul, hnm, hS_mul]
      _ = (Z + Z0) + (-Z + Z0) := by
          congr 1
          have hnn : -(-Z0) = Z0 := lift01_ring_neg_neg CK Z0
          calc -(Z - Z0) = -Z + -(-Z0) := by
                rw [NonOrderedField.sub_def]
                exact lift01_ring_neg_add CK Z (-Z0)
            _ = -Z + Z0 := by rw [hnn]
      _ = (Z + (-Z)) + (Z0 + Z0) := lift01_ring_add_add_add_comm CK Z Z0 (-Z) Z0
      _ = Z0 + Z0 := by rw [NonOrderedField.add_neg_cancel, NonOrderedField.zero_add]
      _ = (NonOrderedField.one + NonOrderedField.one) * Z0 := by
          rw [NonOrderedField.right_distrib, NonOrderedField.one_mul]
  refine ⟨?_, ?_⟩
  · have hmul_eq :
        (Z0 * (NonOrderedField.one + (Z - Z0) / (Z + Z0))) * (Z + Z0) =
        (Z * (NonOrderedField.one - (Z - Z0) / (Z + Z0))) * (Z + Z0) := by
      rw [NonOrderedField.mul_assoc, h1pS, NonOrderedField.mul_assoc, h1mS,
          ← NonOrderedField.mul_assoc, NonOrderedField.mul_comm Z0,
          NonOrderedField.mul_assoc, ← NonOrderedField.mul_assoc Z,
          NonOrderedField.mul_comm Z, NonOrderedField.mul_assoc,
          NonOrderedField.mul_comm Z0 Z]
    calc Z0 * (NonOrderedField.one + (Z - Z0) / (Z + Z0))
        = (Z0 * (NonOrderedField.one + (Z - Z0) / (Z + Z0))) * NonOrderedField.one :=
          (NonOrderedField.mul_one _).symm
      _ = (Z0 * (NonOrderedField.one + (Z - Z0) / (Z + Z0))) *
            ((Z + Z0) * NonOrderedField.inv (Z + Z0)) := by
          rw [NonOrderedField.mul_inv_cancel h_den]
      _ = ((Z0 * (NonOrderedField.one + (Z - Z0) / (Z + Z0))) * (Z + Z0)) *
            NonOrderedField.inv (Z + Z0) := (NonOrderedField.mul_assoc _ _ _).symm
      _ = ((Z * (NonOrderedField.one - (Z - Z0) / (Z + Z0))) * (Z + Z0)) *
            NonOrderedField.inv (Z + Z0) := by rw [hmul_eq]
      _ = (Z * (NonOrderedField.one - (Z - Z0) / (Z + Z0))) *
            ((Z + Z0) * NonOrderedField.inv (Z + Z0)) := NonOrderedField.mul_assoc _ _ _
      _ = (Z * (NonOrderedField.one - (Z - Z0) / (Z + Z0))) * NonOrderedField.one := by
          rw [NonOrderedField.mul_inv_cancel h_den]
      _ = Z * (NonOrderedField.one - (Z - Z0) / (Z + Z0)) := NonOrderedField.mul_one _
  · intro h_zero
    have hprod0 : (NonOrderedField.one + NonOrderedField.one) * Z0 = NonOrderedField.zero := by
      have hzmul : NonOrderedField.zero * (Z + Z0) = NonOrderedField.zero :=
        lift_ring_zero_mul CK (Z + Z0)
      rw [← h1mS, h_zero, hzmul]
    have hZ0_zero : Z0 = NonOrderedField.zero := by
      calc Z0 = NonOrderedField.one * Z0 := (NonOrderedField.one_mul _).symm
        _ = (NonOrderedField.inv (NonOrderedField.one + NonOrderedField.one) *
              (NonOrderedField.one + NonOrderedField.one)) * Z0 := by
            rw [NonOrderedField.inv_mul_cancel h_two]
        _ = NonOrderedField.inv (NonOrderedField.one + NonOrderedField.one) *
              ((NonOrderedField.one + NonOrderedField.one) * Z0) :=
            NonOrderedField.mul_assoc _ _ _
        _ = NonOrderedField.inv (NonOrderedField.one + NonOrderedField.one) *
              NonOrderedField.zero := by rw [hprod0]
        _ = NonOrderedField.zero := lift_ring_mul_zero CK _
    exact h_z0 hZ0_zero

/-- `2×2` ABCD cascade determinant conservation over any commutative ring `C`:
    `det(T1 * T2) = det(T1) * det(T2)`. -/
theorem lift01_abcd_cascade_det_conservation {R : Type u} (C : m177_CommRingCore R)
    (a1 b1 c1 d1 a2 b2 c2 d2 : R) :
    let m11 := C.add (C.mul a1 a2) (C.mul b1 c2)
    let m12 := C.add (C.mul a1 b2) (C.mul b1 d2)
    let m21 := C.add (C.mul c1 a2) (C.mul d1 c2)
    let m22 := C.add (C.mul c1 b2) (C.mul d1 d2)
    C.sub (C.mul m11 m22) (C.mul m12 m21) =
      C.mul (C.sub (C.mul a1 d1) (C.mul b1 c1))
            (C.sub (C.mul a2 d2) (C.mul b2 c2)) := by
  have expand_lhs :
      C.mul (C.add (C.mul a1 a2) (C.mul b1 c2)) (C.add (C.mul c1 b2) (C.mul d1 d2)) =
      C.add (C.add (C.mul (C.mul a1 a2) (C.mul c1 b2)) (C.mul (C.mul a1 a2) (C.mul d1 d2)))
            (C.add (C.mul (C.mul b1 c2) (C.mul c1 b2)) (C.mul (C.mul b1 c2) (C.mul d1 d2))) := by
    rw [C.right_distrib, C.left_distrib, C.left_distrib]
  have expand_mid :
      C.mul (C.add (C.mul a1 b2) (C.mul b1 d2)) (C.add (C.mul c1 a2) (C.mul d1 c2)) =
      C.add (C.add (C.mul (C.mul a1 b2) (C.mul c1 a2)) (C.mul (C.mul a1 b2) (C.mul d1 c2)))
            (C.add (C.mul (C.mul b1 d2) (C.mul c1 a2)) (C.mul (C.mul b1 d2) (C.mul d1 c2))) := by
    rw [C.right_distrib, C.left_distrib, C.left_distrib]
  have c_x1 : C.mul (C.mul a1 a2) (C.mul c1 b2) = C.mul (C.mul a1 b2) (C.mul c1 a2) := by
    calc C.mul (C.mul a1 a2) (C.mul c1 b2)
        = C.mul a1 (C.mul a2 (C.mul c1 b2)) := C.mul_assoc _ _ _
      _ = C.mul a1 (C.mul c1 (C.mul a2 b2)) := by
          congr 1; rw [← C.mul_assoc a2 c1 b2, C.mul_comm a2 c1, C.mul_assoc]
      _ = C.mul a1 (C.mul c1 (C.mul b2 a2)) := by rw [C.mul_comm a2 b2]
      _ = C.mul a1 (C.mul b2 (C.mul c1 a2)) := by
          congr 1; rw [← C.mul_assoc c1 b2 a2, C.mul_comm c1 b2, C.mul_assoc]
      _ = C.mul (C.mul a1 b2) (C.mul c1 a2) := (C.mul_assoc _ _ _).symm
  have c_x2 : C.mul (C.mul b1 c2) (C.mul d1 d2) = C.mul (C.mul b1 d2) (C.mul d1 c2) := by
    calc C.mul (C.mul b1 c2) (C.mul d1 d2)
        = C.mul b1 (C.mul c2 (C.mul d1 d2)) := C.mul_assoc _ _ _
      _ = C.mul b1 (C.mul d1 (C.mul c2 d2)) := by
          congr 1; rw [← C.mul_assoc c2 d1 d2, C.mul_comm c2 d1, C.mul_assoc]
      _ = C.mul b1 (C.mul d1 (C.mul d2 c2)) := by rw [C.mul_comm c2 d2]
      _ = C.mul b1 (C.mul d2 (C.mul d1 c2)) := by
          congr 1; rw [← C.mul_assoc d1 d2 c2, C.mul_comm d1 d2, C.mul_assoc]
      _ = C.mul (C.mul b1 d2) (C.mul d1 c2) := (C.mul_assoc _ _ _).symm
  have t1 : C.mul (C.mul a1 a2) (C.mul d1 d2) = C.mul (C.mul a1 d1) (C.mul a2 d2) := by
    calc C.mul (C.mul a1 a2) (C.mul d1 d2)
        = C.mul a1 (C.mul a2 (C.mul d1 d2)) := C.mul_assoc _ _ _
      _ = C.mul a1 (C.mul d1 (C.mul a2 d2)) := by
          congr 1; rw [← C.mul_assoc a2 d1 d2, C.mul_comm a2 d1, C.mul_assoc]
      _ = C.mul (C.mul a1 d1) (C.mul a2 d2) := (C.mul_assoc _ _ _).symm
  have t2 : C.mul (C.mul b1 c2) (C.mul c1 b2) = C.mul (C.mul b1 c1) (C.mul b2 c2) := by
    calc C.mul (C.mul b1 c2) (C.mul c1 b2)
        = C.mul b1 (C.mul c2 (C.mul c1 b2)) := C.mul_assoc _ _ _
      _ = C.mul b1 (C.mul c1 (C.mul c2 b2)) := by
          congr 1; rw [← C.mul_assoc c2 c1 b2, C.mul_comm c2 c1, C.mul_assoc]
      _ = C.mul b1 (C.mul c1 (C.mul b2 c2)) := by rw [C.mul_comm c2 b2]
      _ = C.mul (C.mul b1 c1) (C.mul b2 c2) := (C.mul_assoc _ _ _).symm
  have t3 : C.mul (C.mul a1 b2) (C.mul d1 c2) = C.mul (C.mul a1 d1) (C.mul b2 c2) := by
    calc C.mul (C.mul a1 b2) (C.mul d1 c2)
        = C.mul a1 (C.mul b2 (C.mul d1 c2)) := C.mul_assoc _ _ _
      _ = C.mul a1 (C.mul d1 (C.mul b2 c2)) := by
          congr 1; rw [← C.mul_assoc b2 d1 c2, C.mul_comm b2 d1, C.mul_assoc]
      _ = C.mul (C.mul a1 d1) (C.mul b2 c2) := (C.mul_assoc _ _ _).symm
  have t4 : C.mul (C.mul b1 d2) (C.mul c1 a2) = C.mul (C.mul b1 c1) (C.mul a2 d2) := by
    calc C.mul (C.mul b1 d2) (C.mul c1 a2)
        = C.mul b1 (C.mul d2 (C.mul c1 a2)) := C.mul_assoc _ _ _
      _ = C.mul b1 (C.mul c1 (C.mul d2 a2)) := by
          congr 1; rw [← C.mul_assoc d2 c1 a2, C.mul_comm d2 c1, C.mul_assoc]
      _ = C.mul b1 (C.mul c1 (C.mul a2 d2)) := by rw [C.mul_comm d2 a2]
      _ = C.mul (C.mul b1 c1) (C.mul a2 d2) := (C.mul_assoc _ _ _).symm
  have expand_rhs :
      C.mul (C.sub (C.mul a1 d1) (C.mul b1 c1)) (C.sub (C.mul a2 d2) (C.mul b2 c2)) =
      C.sub (C.add (C.mul (C.mul a1 d1) (C.mul a2 d2)) (C.mul (C.mul b1 c1) (C.mul b2 c2)))
            (C.add (C.mul (C.mul a1 d1) (C.mul b2 c2)) (C.mul (C.mul b1 c1) (C.mul a2 d2))) := by
    rw [C.sub_def (C.mul a1 d1), C.sub_def (C.mul a2 d2),
        C.right_distrib, C.left_distrib, C.left_distrib,
        lift_ring_neg_mul, lift_ring_mul_neg, lift_ring_neg_mul_neg,
        C.sub_def, lift01_ring_neg_add,
        C.add_comm (C.neg (C.mul (C.mul b1 c1) (C.mul a2 d2))) (C.mul (C.mul b1 c1) (C.mul b2 c2))]
    exact lift01_ring_add_add_add_comm C _ _ _ _
  dsimp only
  rw [expand_lhs, expand_mid, expand_rhs, c_x1, c_x2, t1, t2, t3, t4]
  let x1 := C.mul (C.mul a1 b2) (C.mul c1 a2)
  let x2 := C.mul (C.mul b1 d2) (C.mul d1 c2)
  let p1 := C.mul (C.mul a1 d1) (C.mul a2 d2)
  let p2 := C.mul (C.mul b1 c1) (C.mul b2 c2)
  let q1 := C.mul (C.mul a1 d1) (C.mul b2 c2)
  let q2 := C.mul (C.mul b1 c1) (C.mul a2 d2)
  calc C.sub (C.add (C.add x1 p1) (C.add p2 x2)) (C.add (C.add x1 q1) (C.add q2 x2))
      = C.sub (C.add (C.add x1 x2) (C.add p1 p2)) (C.add (C.add x1 x2) (C.add q1 q2)) := by
        congr 1
        · rw [lift01_ring_add_add_add_comm C x1 p1 p2 x2, C.add_comm p1 x2,
              lift01_ring_add_add_add_comm C x1 p2 x2 p1, C.add_comm p2 p1]
        · rw [lift01_ring_add_add_add_comm C x1 q1 q2 x2, C.add_comm q1 x2,
              lift01_ring_add_add_add_comm C x1 q2 x2 q1, C.add_comm q2 q1]
    _ = C.add (C.sub (C.add x1 x2) (C.add x1 x2)) (C.sub (C.add p1 p2) (C.add q1 q2)) :=
        (lift01_ring_sub_add_sub_comm C (C.add x1 x2) (C.add x1 x2) (C.add p1 p2) (C.add q1 q2)).symm
    _ = C.sub (C.add p1 p2) (C.add q1 q2) := by
        rw [lift_ring_sub_self C, C.zero_add]

/-- **Lift01 `[OrderedField F]` Specialization & Duality-Transfer Bridge**:
    Demonstrates that the order-free `2×2` ABCD cascade determinant conservation
    and Wheatstone balance:
    1. Recover `[OrderedField F]` via `lift_orderedFieldToCommRingCore F`,
    2. Instantiate on `GF5` (characteristic 5, no compatible `OrderedField`), and
    3. Instantiate on `ComplexExt F` (`i² = -1`, no compatible `OrderedField`). -/
theorem lift01_orderedField_bridge_and_duality_transfer
    (F : Type u) [OrderedField F]
    (a1 b1 c1 d1 a2 b2 c2 d2 : F)
    (za1 zb1 zc1 zd1 za2 zb2 zc2 zd2 : ComplexExt F)
    (g1 g2 g3 g4 : GF5) :
    let CF := lift_orderedFieldToCommRingCore F
    let CC := univNoFToCommRingCore (ComplexExt F)
    let C5 := univGF5CommRingCore
    (CF.sub (CF.mul (CF.add (CF.mul a1 a2) (CF.mul b1 c2)) (CF.add (CF.mul c1 b2) (CF.mul d1 d2)))
            (CF.mul (CF.add (CF.mul a1 b2) (CF.mul b1 d2)) (CF.add (CF.mul c1 a2) (CF.mul d1 c2))) =
      CF.mul (CF.sub (CF.mul a1 d1) (CF.mul b1 c1)) (CF.sub (CF.mul a2 d2) (CF.mul b2 c2))) ∧
    (C5.sub (C5.mul g1 g4) (C5.mul g2 g3) = C5.zero ↔ C5.mul g1 g4 = C5.mul g2 g3) ∧
    (CC.sub (CC.mul (CC.add (CC.mul za1 za2) (CC.mul zb1 zc2)) (CC.add (CC.mul zc1 zb2) (CC.mul zd1 zd2)))
            (CC.mul (CC.add (CC.mul za1 zb2) (CC.mul zb1 zd2)) (CC.add (CC.mul zc1 za2) (CC.mul zd1 zc2))) =
      CC.mul (CC.sub (CC.mul za1 zd1) (CC.mul zb1 zc1)) (CC.sub (CC.mul za2 zd2) (CC.mul zb2 zc2))) :=
  ⟨lift01_abcd_cascade_det_conservation (lift_orderedFieldToCommRingCore F) a1 b1 c1 d1 a2 b2 c2 d2,
   lift01_wheatstone_det_balance univGF5CommRingCore g1 g2 g3 g4,
   lift01_abcd_cascade_det_conservation (univNoFToCommRingCore (ComplexExt F))
     za1 zb1 zc1 zd1 za2 zb2 zc2 zd2⟩

#print axioms AxiomaticCircuits.lift_ring_mul_zero
#print axioms AxiomaticCircuits.lift_ring_zero_mul
#print axioms AxiomaticCircuits.lift_ring_sub_self
#print axioms AxiomaticCircuits.lift_ring_neg_mul
#print axioms AxiomaticCircuits.lift_ring_mul_neg
#print axioms AxiomaticCircuits.lift_ring_neg_mul_neg
#print axioms AxiomaticCircuits.lift01_wheatstone_det_balance
#print axioms AxiomaticCircuits.lift01_tellegen_inner_product_orthogonality
#print axioms AxiomaticCircuits.lift01_boucherot_reactive_power_duality
#print axioms AxiomaticCircuits.lift01_cayley_bilinear_transform_involution
#print axioms AxiomaticCircuits.lift01_abcd_cascade_det_conservation
#print axioms AxiomaticCircuits.lift01_orderedField_bridge_and_duality_transfer


-- ============================================================================
-- Canonical Shared Weil 2-Jet, Ring & FinSum Helpers (Used by Lift02-10, Cross01-10)
-- ============================================================================

/-- Canonical Weil 2-jet extensionality lemma (shared across `Lift02-10` and `Cross01-10`). -/
theorem lift_jet2_ext {R : Type u} {x y : m186d_Jet2 R}
    (hv : x.val = y.val) (hd1 : x.d1 = y.d1) (hd2 : x.d2 = y.d2) : x = y := by
  cases x; cases y
  simp only at hv hd1 hd2
  rw [hv, hd1, hd2]

theorem lift_ring_mul_sub {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  rw [C.sub_def, C.left_distrib, lift_ring_mul_neg, ← C.sub_def]

theorem lift_ring_sub_mul {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul (C.sub a b) c = C.sub (C.mul a c) (C.mul b c) := by
  rw [C.sub_def, C.right_distrib, lift_ring_neg_mul, ← C.sub_def]

private theorem lift_finSum_congr {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f g : Fin n → R) (h : ∀ i, f i = g i) :
    univRingFinSum C n f = univRingFinSum C n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show C.add (univRingFinSum C k (fun i => f i.castSucc)) (f (Fin.last k)) =
         C.add (univRingFinSum C k (fun i => g i.castSucc)) (g (Fin.last k))
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
        h (Fin.last k)]

theorem lift_finSum_zero {R : Type u} (C : m177_CommRingCore R) (n : Nat) :
    univRingFinSum C n (fun _ => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show C.add (univRingFinSum C k (fun _ => C.zero)) C.zero = C.zero
    rw [ih, C.add_zero]

private theorem lift_finSum_add {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univRingFinSum C n f) (univRingFinSum C n g) := by
  induction n with
  | zero =>
    show C.zero = C.add C.zero C.zero
    exact (C.add_zero C.zero).symm
  | succ k ih =>
    show C.add (univRingFinSum C k (fun i => C.add (f i.castSucc) (g i.castSucc)))
               (C.add (f (Fin.last k)) (g (Fin.last k))) =
         C.add (C.add (univRingFinSum C k (fun i => f i.castSucc)) (f (Fin.last k)))
               (C.add (univRingFinSum C k (fun i => g i.castSucc)) (g (Fin.last k)))
    rw [ih]
    exact lift01_ring_add_add_add_comm C _ _ _ _

private theorem lift_finSum_neg {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f : Fin n → R) :
    univRingFinSum C n (fun i => C.neg (f i)) = C.neg (univRingFinSum C n f) := by
  induction n with
  | zero =>
    show C.zero = C.neg C.zero
    exact (lift01_ring_neg_zero C).symm
  | succ k ih =>
    show C.add (univRingFinSum C k (fun i => C.neg (f i.castSucc))) (C.neg (f (Fin.last k))) =
         C.neg (C.add (univRingFinSum C k (fun i => f i.castSucc)) (f (Fin.last k)))
    rw [ih, lift01_ring_neg_add]

private theorem lift_finSum_sub {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      C.sub (univRingFinSum C n f) (univRingFinSum C n g) := by
  have h := lift_finSum_congr C n (fun i => C.sub (f i) (g i))
              (fun i => C.add (f i) (C.neg (g i))) (fun i => C.sub_def (f i) (g i))
  rw [h, lift_finSum_add, lift_finSum_neg, ← C.sub_def]

theorem lift_finSum_mul_left {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (c : R) (f : Fin n → R) :
    univRingFinSum C n (fun i => C.mul c (f i)) = C.mul c (univRingFinSum C n f) := by
  induction n with
  | zero =>
    show C.zero = C.mul c C.zero
    exact (lift_ring_mul_zero C c).symm
  | succ k ih =>
    show C.add (univRingFinSum C k (fun i => C.mul c (f i.castSucc))) (C.mul c (f (Fin.last k))) =
         C.mul c (C.add (univRingFinSum C k (fun i => f i.castSucc)) (f (Fin.last k)))
    rw [ih, C.left_distrib]

theorem lift_finSum_mul_right {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f : Fin n → R) (c : R) :
    univRingFinSum C n (fun i => C.mul (f i) c) = C.mul (univRingFinSum C n f) c := by
  have h := lift_finSum_congr C n (fun i => C.mul (f i) c) (fun i => C.mul c (f i))
              (fun i => C.mul_comm (f i) c)
  rw [h, lift_finSum_mul_left, C.mul_comm]

#print axioms AxiomaticCircuits.lift_jet2_ext
#print axioms AxiomaticCircuits.lift_ring_mul_sub
#print axioms AxiomaticCircuits.lift_ring_sub_mul
#print axioms AxiomaticCircuits.lift_finSum_zero
#print axioms AxiomaticCircuits.lift_finSum_mul_left
#print axioms AxiomaticCircuits.lift_finSum_mul_right

end AxiomaticCircuits
