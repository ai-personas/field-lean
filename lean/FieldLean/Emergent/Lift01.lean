import FieldLean.Core
import FieldLean.Categorical
import FieldLean.UniversalMath
import FieldLean.Waves.W01
import FieldLean.Waves.W02
import FieldLean.Waves.W03
import FieldLean.Waves.W04
import FieldLean.Waves.W05
import FieldLean.Waves.W06
import FieldLean.Waves.W07
import FieldLean.Frontier.M178
import FieldLean.Frontier.M179
import FieldLean.Frontier.M180
import FieldLean.Frontier.M181
import FieldLean.Frontier.M182
import FieldLean.Frontier.M183
import FieldLean.Frontier.M184
import FieldLean.Frontier.M185
import field_lean_hardware_dag
import FieldLean.Bridges.B01_SpineNonlinear
import FieldLean.Bridges.B02_ElectromechDistributed
import FieldLean.Bridges.B03_ActiveTopological
import FieldLean.Bridges.B04_EnergyQuantumGraph
import FieldLean.Bridges.B05_SymplecticAnyonMagnetics
import FieldLean.Bridges.B06_BraidMobiusBoucherot
import FieldLean.Bridges.B07_ConservationCOTS
import FieldLean.Bridges.B08_FrontierCohomology
import FieldLean.Bridges.B09_HardwareFoundryRTL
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

theorem lift01_ring_add_assoc {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.add (C.add a b) c = C.add a (C.add b c) :=
  C.add_assoc a b c

theorem lift01_ring_add_comm {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.add a b = C.add b a :=
  C.add_comm a b

theorem lift01_ring_zero_add {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.add C.zero a = a :=
  C.zero_add a

theorem lift01_ring_add_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.add a C.zero = a :=
  C.add_zero a

theorem lift01_ring_neg_add_cancel {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.add (C.neg a) a = C.zero :=
  C.neg_add_cancel a

theorem lift01_ring_add_neg_cancel {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.add a (C.neg a) = C.zero :=
  C.add_neg_cancel a

theorem lift01_ring_sub_eq_add_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.sub a b = C.add a (C.neg b) :=
  C.sub_def a b

theorem lift01_ring_add_mul {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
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

theorem lift01_ring_sub_self {R : Type u} (C : m177_CommRingCore R) (a : R) :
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
  right_distrib : ∀ a b c : R, C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c)
  sub_add_cancel : ∀ a b : R, C.add (C.sub a b) b = a
  sub_add_sub_cancel : ∀ a b c : R, C.add (C.sub a b) (C.sub b c) = C.sub a c
  sub_add_sub_comm : ∀ a b c d : R, C.add (C.sub a b) (C.sub c d) = C.sub (C.add a c) (C.add b d)
  sub_def : ∀ a b : R, C.sub a b = C.add a (C.neg b)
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
  right_distrib := C.right_distrib
  sub_add_cancel := lift01_ring_sub_add_cancel C
  sub_add_sub_cancel := lift01_ring_sub_add_sub_cancel C
  sub_add_sub_comm := lift01_ring_sub_add_sub_comm C
  sub_def := C.sub_def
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

#print axioms AxiomaticCircuits.lift01_ring_add_assoc
#print axioms AxiomaticCircuits.lift01_ring_add_comm
#print axioms AxiomaticCircuits.lift01_ring_zero_add
#print axioms AxiomaticCircuits.lift01_ring_add_zero
#print axioms AxiomaticCircuits.lift01_ring_neg_add_cancel
#print axioms AxiomaticCircuits.lift01_ring_add_neg_cancel
#print axioms AxiomaticCircuits.lift01_ring_sub_eq_add_neg
#print axioms AxiomaticCircuits.lift01_ring_add_mul
#print axioms AxiomaticCircuits.lift01_ring_add_left_cancel
#print axioms AxiomaticCircuits.lift01_ring_add_right_cancel
#print axioms AxiomaticCircuits.lift01_ring_eq_neg_of_add_eq_zero
#print axioms AxiomaticCircuits.lift01_ring_neg_zero
#print axioms AxiomaticCircuits.lift01_ring_neg_neg
#print axioms AxiomaticCircuits.lift01_ring_eq_zero_of_neg_eq_zero
#print axioms AxiomaticCircuits.lift01_ring_sub_zero
#print axioms AxiomaticCircuits.lift01_ring_sub_self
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

end AxiomaticCircuits
