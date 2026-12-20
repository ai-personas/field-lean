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
## `FieldLean.Emergent.Lift02`
Multiplicative cancellation, cubic varactor factorization, square identities,
decidable-branch laws, and the Integral-Domain vs. Weil 2-Jet Nilpotent Dichotomy
lifted across:
- arbitrary commutative rings `(C : m177_CommRingCore R)`,
- constructive non-ordered fields `[NonOrderedField K]`,
- the finite Galois field `GF5`,
- the Weil 2-jet ring `m186d_Jet2 R` (`disc_ringJet2CommRingCore C`),
- the Weil 2-jet ring `m186d_Jet2 K` (`m186d_jet2CommRingCore K`), and
- the 125-element finite Weil 2-jet ring `m186d_Jet2 GF5`.

Assigned `order_free_theorems` coverage (44 / 44):
- Multiplicative, division, cancellation, cubic-factor & four-term laws (26):
  `div_eq_mul_inv`, `div_mul_cancel`, `eq_div_iff_mul_eq`, `eq_of_mul_right_cancel`,
  `four_term_expand_ord`, `inv_mul_cancel`, `mul_add`, `mul_assoc`, `mul_comm`,
  `mul_div_cancel_left`, `mul_div_cancel_right`, `mul_inv_cancel`, `mul_ite_zero`,
  `mul_mul_mul_comm`, `mul_mul_mul_comm_ord`, `mul_ne_zero`, `mul_neg`, `mul_one`,
  `mul_sub`, `mul_zero`, `neg_mul`, `neg_mul_neg`, `one_mul`, `qCubic_diff_factor`,
  `sub_mul`, `zero_mul`.
- Square & decidable-branch laws (18):
  `m39_sq_zero`, `m40_ite_zero`, `m44_sq_one`, `m44_sq_zero`, `m45_sq_zero`,
  `m49_sq_zero`, `m50_sq_zero`, `m51_sq_zero`, `m54_sq_zero`, `m61_sq_zero`,
  `m62_sq_zero`, `m64_sq_one`, `m64_sq_zero`, `m65_sq_zero`, `m76_sq_one`,
  `m76_sq_zero`, `m77_sq_one`, `m77_sq_zero`.
-/

/-! ### 1. Ring-Core Multiplicative, Sign, Cubic-Varactor, and Decidable-Branch Laws -/

/-- Ring-core squaring `a ↦ a * a`. -/
def lift02_ring_sq {R : Type u} (C : m177_CommRingCore R) (a : R) : R :=
  C.mul a a

/-- Ring-core cubic varactor charge `qCubic(v) = C0 * v + alpha * v^3`. -/
def lift02_ring_qCubic {R : Type u} (C : m177_CommRingCore R) (C0 alpha v : R) : R :=
  C.add (C.mul C0 v) (C.mul alpha (C.mul v (C.mul v v)))

/-- Ring-core rationalized cubic varactor secant denominator
    `dCubic(v0, v1) = C0 + alpha * (v1^2 + v1 * v0 + v0^2)`. -/
def lift02_ring_dCubic {R : Type u} (C : m177_CommRingCore R) (C0 alpha v0 v1 : R) : R :=
  C.add C0 (C.mul alpha (C.add (C.add (lift02_ring_sq C v1) (C.mul v1 v0)) (lift02_ring_sq C v0)))

private theorem lift02_add_left_cancel {R : Type u} (C : m177_CommRingCore R)
    {a b c : R} (h : C.add a b = C.add a c) : b = c :=
  calc b
    _ = C.add C.zero b := (C.zero_add b).symm
    _ = C.add (C.add (C.neg a) a) b := by rw [C.neg_add_cancel a]
    _ = C.add (C.neg a) (C.add a b) := C.add_assoc (C.neg a) a b
    _ = C.add (C.neg a) (C.add a c) := by rw [h]
    _ = C.add (C.add (C.neg a) a) c := (C.add_assoc (C.neg a) a c).symm
    _ = C.add C.zero c := by rw [C.neg_add_cancel a]
    _ = c := C.zero_add c

private theorem lift02_eq_neg_of_add_eq_zero {R : Type u} (C : m177_CommRingCore R)
    {a b : R} (h : C.add a b = C.zero) : b = C.neg a := by
  apply lift02_add_left_cancel C (a := a)
  rw [h, C.add_neg_cancel a]

private theorem lift02_neg_neg {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.neg (C.neg a) = a :=
  (lift02_eq_neg_of_add_eq_zero C (C.neg_add_cancel a)).symm

private theorem lift02_add_add_add_comm {R : Type u} (C : m177_CommRingCore R)
    (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) :=
  calc C.add (C.add a b) (C.add c d)
    _ = C.add a (C.add b (C.add c d)) := C.add_assoc a b (C.add c d)
    _ = C.add a (C.add (C.add b c) d) := by rw [← C.add_assoc b c d]
    _ = C.add a (C.add (C.add c b) d) := by rw [C.add_comm b c]
    _ = C.add a (C.add c (C.add b d)) := by rw [C.add_assoc c b d]
    _ = C.add (C.add a c) (C.add b d) := (C.add_assoc a c (C.add b d)).symm

private theorem lift02_neg_add {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  apply Eq.symm
  apply lift02_eq_neg_of_add_eq_zero C
  calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
    _ = C.add (C.add a (C.neg a)) (C.add b (C.neg b)) :=
        lift02_add_add_add_comm C a b (C.neg a) (C.neg b)
    _ = C.add C.zero C.zero := by rw [C.add_neg_cancel a, C.add_neg_cancel b]
    _ = C.zero := C.add_zero C.zero

private theorem lift02_sub_add_sub_comm {R : Type u} (C : m177_CommRingCore R)
    (a b c d : R) :
    C.add (C.sub a b) (C.sub c d) = C.sub (C.add a c) (C.add b d) := by
  rw [C.sub_def a b, C.sub_def c d, lift02_add_add_add_comm C, ← lift02_neg_add C, ← C.sub_def]

private theorem lift02_sub_add_sub_cancel {R : Type u} (C : m177_CommRingCore R)
    (a b c : R) :
    C.add (C.sub a b) (C.sub b c) = C.sub a c :=
  calc C.add (C.sub a b) (C.sub b c)
    _ = C.add (C.add (C.add a (C.neg b)) b) (C.neg c) := by
        rw [C.sub_def a b, C.sub_def b c, ← C.add_assoc (C.add a (C.neg b)) b (C.neg c)]
    _ = C.add a (C.neg c) := by rw [C.add_assoc a (C.neg b) b, C.neg_add_cancel b, C.add_zero]
    _ = C.sub a c := (C.sub_def a c).symm

private theorem lift02_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero := by
  apply lift02_add_left_cancel C (a := C.mul a C.zero)
  calc C.add (C.mul a C.zero) (C.mul a C.zero)
    _ = C.mul a (C.add C.zero C.zero) := (C.left_distrib a C.zero C.zero).symm
    _ = C.mul a C.zero := by rw [C.zero_add]
    _ = C.add (C.mul a C.zero) C.zero := (C.add_zero (C.mul a C.zero)).symm

private theorem lift02_zero_mul {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul C.zero a = C.zero := by
  rw [C.mul_comm, lift02_mul_zero C]

private theorem lift02_mul_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  apply lift02_eq_neg_of_add_eq_zero C
  rw [← C.left_distrib, C.add_neg_cancel, lift02_mul_zero C]

private theorem lift02_neg_mul {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm (C.neg a) b, lift02_mul_neg C, C.mul_comm b a]

private theorem lift02_neg_mul_neg {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul (C.neg a) (C.neg b) = C.mul a b := by
  rw [lift02_mul_neg C, lift02_neg_mul C, lift02_neg_neg C]

private theorem lift02_mul_sub {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  rw [C.sub_def, C.left_distrib, lift02_mul_neg C, ← C.sub_def]

private theorem lift02_sub_mul {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul (C.sub a b) c = C.sub (C.mul a c) (C.mul b c) := by
  rw [C.sub_def, C.right_distrib, lift02_neg_mul C, ← C.sub_def]

private theorem lift02_mul_mul_mul_comm {R : Type u} (C : m177_CommRingCore R)
    (a b c d : R) :
    C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d) :=
  calc C.mul (C.mul a b) (C.mul c d)
    _ = C.mul a (C.mul b (C.mul c d)) := C.mul_assoc a b (C.mul c d)
    _ = C.mul a (C.mul (C.mul b c) d) := by rw [← C.mul_assoc b c d]
    _ = C.mul a (C.mul (C.mul c b) d) := by rw [C.mul_comm b c]
    _ = C.mul a (C.mul c (C.mul b d)) := by rw [C.mul_assoc c b d]
    _ = C.mul (C.mul a c) (C.mul b d) := (C.mul_assoc a c (C.mul b d)).symm

private theorem lift02_four_term_expand {R : Type u} (C : m177_CommRingCore R)
    (a b c d : R) :
    C.mul (C.add a b) (C.add c d) =
      C.add (C.add (C.mul a c) (C.mul a d)) (C.add (C.mul b c) (C.mul b d)) := by
  rw [C.right_distrib, C.left_distrib, C.left_distrib]

/-- Ring-core multiplicative & sign-flip bundle covering `mul_assoc`, `mul_comm`, `one_mul`,
    `mul_one`, `mul_add`, `mul_zero`, `zero_mul`, `mul_neg`, `neg_mul`, `neg_mul_neg`,
    `mul_sub`, `sub_mul`, `mul_mul_mul_comm` / `mul_mul_mul_comm_ord`, `four_term_expand_ord`,
    `sq 0 = 0`, and `sq 1 = 1` over any `m177_CommRingCore R`. -/
theorem lift02_ring_multiplicative_laws {R : Type u} (C : m177_CommRingCore R) :
    (∀ a b c : R, C.mul (C.mul a b) c = C.mul a (C.mul b c)) ∧
    (∀ a b : R, C.mul a b = C.mul b a) ∧
    (∀ a : R, C.mul C.one a = a) ∧
    (∀ a : R, C.mul a C.one = a) ∧
    (∀ a b c : R, C.mul a (C.add b c) = C.add (C.mul a b) (C.mul a c)) ∧
    (∀ a : R, C.mul a C.zero = C.zero) ∧
    (∀ a : R, C.mul C.zero a = C.zero) ∧
    (∀ a b : R, C.mul a (C.neg b) = C.neg (C.mul a b)) ∧
    (∀ a b : R, C.mul (C.neg a) b = C.neg (C.mul a b)) ∧
    (∀ a b : R, C.mul (C.neg a) (C.neg b) = C.mul a b) ∧
    (∀ a b c : R, C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c)) ∧
    (∀ a b c : R, C.mul (C.sub a b) c = C.sub (C.mul a c) (C.mul b c)) ∧
    (∀ a b c d : R, C.mul (C.mul a b) (C.mul c d) = C.mul (C.mul a c) (C.mul b d)) ∧
    (∀ a b c d : R,
      C.mul (C.add a b) (C.add c d) =
        C.add (C.add (C.mul a c) (C.mul a d)) (C.add (C.mul b c) (C.mul b d))) ∧
    lift02_ring_sq C C.zero = C.zero ∧
    lift02_ring_sq C C.one = C.one :=
  ⟨C.mul_assoc, C.mul_comm, C.one_mul, C.mul_one, C.left_distrib,
   lift02_mul_zero C, lift02_zero_mul C, lift02_mul_neg C, lift02_neg_mul C,
   lift02_neg_mul_neg C, lift02_mul_sub C, lift02_sub_mul C,
   lift02_mul_mul_mul_comm C, lift02_four_term_expand C,
   lift02_mul_zero C C.zero, C.mul_one C.one⟩

/-- Constructive decidable-branch laws lifting `mul_ite_zero` and `m40_ite_zero`
    to any `m177_CommRingCore R` with explicit `[Decidable p]` (zero `Classical`). -/
theorem lift02_ring_ite_laws {R : Type u} (C : m177_CommRingCore R)
    (p : Prop) [inst : Decidable p] (c x : R) :
    C.mul c (if p then x else C.zero) = (if p then C.mul c x else C.zero) ∧
    (if p then C.zero else C.zero) = C.zero := by
  cases inst with
  | isFalse _ => exact ⟨lift02_mul_zero C c, rfl⟩
  | isTrue _  => exact ⟨rfl, rfl⟩

/-- Ring-core lift of `qCubic_diff_factor`:
    `qCubic C0 alpha v1 - qCubic C0 alpha v0 = (v1 - v0) * dCubic C0 alpha v0 v1`
    over any commutative ring `m177_CommRingCore R`. -/
theorem lift02_ring_qCubic_diff_factor {R : Type u} (C : m177_CommRingCore R)
    (C0 alpha v0 v1 : R) :
    C.sub (lift02_ring_qCubic C C0 alpha v1) (lift02_ring_qCubic C C0 alpha v0) =
      C.mul (C.sub v1 v0) (lift02_ring_dCubic C C0 alpha v0 v1) := by
  unfold lift02_ring_qCubic lift02_ring_dCubic lift02_ring_sq
  have h_cube :
      C.sub (C.mul v1 (C.mul v1 v1)) (C.mul v0 (C.mul v0 v0)) =
        C.mul (C.sub v1 v0) (C.add (C.add (C.mul v1 v1) (C.mul v1 v0)) (C.mul v0 v0)) := by
    calc C.sub (C.mul v1 (C.mul v1 v1)) (C.mul v0 (C.mul v0 v0))
      _ = C.add (C.add (C.sub (C.mul v1 (C.mul v1 v1)) (C.mul v0 (C.mul v1 v1)))
                       (C.sub (C.mul v1 (C.mul v1 v0)) (C.mul v0 (C.mul v1 v0))))
                (C.sub (C.mul v1 (C.mul v0 v0)) (C.mul v0 (C.mul v0 v0))) := by
          have m1 : C.mul v0 (C.mul v1 v1) = C.mul v1 (C.mul v1 v0) := by
            rw [← C.mul_assoc v0 v1 v1, C.mul_comm v0 v1, C.mul_assoc v1 v0 v1, C.mul_comm v0 v1]
          have m2 : C.mul v0 (C.mul v1 v0) = C.mul v1 (C.mul v0 v0) := by
            rw [← C.mul_assoc v0 v1 v0, C.mul_comm v0 v1, C.mul_assoc v1 v0 v0]
          rw [m1, m2, lift02_sub_add_sub_cancel C, lift02_sub_add_sub_cancel C]
      _ = C.add (C.add (C.mul (C.sub v1 v0) (C.mul v1 v1))
                       (C.mul (C.sub v1 v0) (C.mul v1 v0)))
                (C.mul (C.sub v1 v0) (C.mul v0 v0)) := by
          rw [← lift02_sub_mul C, ← lift02_sub_mul C, ← lift02_sub_mul C]
      _ = C.mul (C.sub v1 v0) (C.add (C.add (C.mul v1 v1) (C.mul v1 v0)) (C.mul v0 v0)) := by
          rw [← C.left_distrib, ← C.left_distrib]
  calc C.sub (C.add (C.mul C0 v1) (C.mul alpha (C.mul v1 (C.mul v1 v1))))
             (C.add (C.mul C0 v0) (C.mul alpha (C.mul v0 (C.mul v0 v0))))
    _ = C.add (C.sub (C.mul C0 v1) (C.mul C0 v0))
              (C.sub (C.mul alpha (C.mul v1 (C.mul v1 v1)))
                     (C.mul alpha (C.mul v0 (C.mul v0 v0)))) :=
        (lift02_sub_add_sub_comm C _ _ _ _).symm
    _ = C.add (C.mul C0 (C.sub v1 v0))
              (C.mul alpha (C.mul (C.sub v1 v0)
                (C.add (C.add (C.mul v1 v1) (C.mul v1 v0)) (C.mul v0 v0)))) := by
        rw [← lift02_mul_sub C, ← lift02_mul_sub C, h_cube]
    _ = C.add (C.mul (C.sub v1 v0) C0)
              (C.mul (C.sub v1 v0)
                (C.mul alpha (C.add (C.add (C.mul v1 v1) (C.mul v1 v0)) (C.mul v0 v0)))) := by
        rw [C.mul_comm C0 (C.sub v1 v0),
            ← C.mul_assoc alpha (C.sub v1 v0),
            C.mul_comm alpha (C.sub v1 v0),
            C.mul_assoc (C.sub v1 v0) alpha]
    _ = C.mul (C.sub v1 v0)
              (C.add C0 (C.mul alpha
                (C.add (C.add (C.mul v1 v1) (C.mul v1 v0)) (C.mul v0 v0)))) :=
        (C.left_distrib _ _ _).symm

/-- Unified ring-core certificate covering the 17 wave square identities
    (`m39_sq_zero`, `m44_sq_one`, `m44_sq_zero`, `m45_sq_zero`, `m49_sq_zero`,
     `m50_sq_zero`, `m51_sq_zero`, `m54_sq_zero`, `m61_sq_zero`, `m62_sq_zero`,
     `m64_sq_one`, `m64_sq_zero`, `m65_sq_zero`, `m76_sq_one`, `m76_sq_zero`,
     `m77_sq_one`, `m77_sq_zero`) over any `m177_CommRingCore R`. -/
theorem lift02_ring_wave_sq_identities {R : Type u} (C : m177_CommRingCore R) :
    lift02_ring_sq C C.zero = C.zero ∧ lift02_ring_sq C C.one = C.one :=
  ⟨lift02_mul_zero C C.zero, C.mul_one C.one⟩

/-! ### 2. Multi-Carrier Instantiations (`NonOrderedField K`, `GF5`, `m186d_Jet2 R`, `m186d_Jet2 GF5`) -/

/-- Lifted polynomial, square, decidable-branch, and cubic varactor factorization
    theorems over any constructive `[NonOrderedField K]`. -/
theorem lift02_nof_poly_laws {K : Type u} [NonOrderedField K] :
    (∀ a b c d : K, (a + b) * (c + d) = (a * c + a * d) + (b * c + b * d)) ∧
    (∀ a b c d : K, (a * b) * (c * d) = (a * c) * (b * d)) ∧
    (∀ (p : Prop) [Decidable p] (c x : K),
      c * (if p then x else 0) = (if p then c * x else 0) ∧
      (if p then (0 : K) else 0) = 0) ∧
    (∀ C0 alpha v0 v1 : K,
      (univNoFToCommRingCore K).sub
        (lift02_ring_qCubic (univNoFToCommRingCore K) C0 alpha v1)
        (lift02_ring_qCubic (univNoFToCommRingCore K) C0 alpha v0) =
      (univNoFToCommRingCore K).mul
        ((univNoFToCommRingCore K).sub v1 v0)
        (lift02_ring_dCubic (univNoFToCommRingCore K) C0 alpha v0 v1)) ∧
    (NonOrderedField.sq (0 : K) = 0 ∧ NonOrderedField.sq (1 : K) = 1) := by
  let C := univNoFToCommRingCore K
  have hM := lift02_ring_multiplicative_laws C
  refine ⟨hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.1,
          fun p _inst c x => lift02_ring_ite_laws C p c x,
          fun C0 alpha v0 v1 => lift02_ring_qCubic_diff_factor C C0 alpha v0 v1,
          hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Lifted polynomial, square, decidable-branch, and cubic varactor factorization
    theorems over the finite Galois field `GF5`. -/
theorem lift02_gf5_poly_laws :
    (∀ a b c d : GF5, (a + b) * (c + d) = (a * c + a * d) + (b * c + b * d)) ∧
    (∀ C0 alpha v0 v1 : GF5,
      (univGF5CommRingCore).sub
        (lift02_ring_qCubic univGF5CommRingCore C0 alpha v1)
        (lift02_ring_qCubic univGF5CommRingCore C0 alpha v0) =
      (univGF5CommRingCore).mul
        (univGF5CommRingCore.sub v1 v0)
        (lift02_ring_dCubic univGF5CommRingCore C0 alpha v0 v1)) ∧
    (NonOrderedField.sq (GF5.z0 : GF5) = GF5.z0 ∧
     NonOrderedField.sq (GF5.z1 : GF5) = GF5.z1) := by
  have hM := lift02_ring_multiplicative_laws univGF5CommRingCore
  exact ⟨hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun C0 alpha v0 v1 => lift02_ring_qCubic_diff_factor univGF5CommRingCore C0 alpha v0 v1,
         ⟨rfl, rfl⟩⟩

/-- Lifted polynomial, square, decidable-branch, and cubic varactor factorization
    theorems over the Weil 2-jet ring `m186d_Jet2 R` (`disc_ringJet2CommRingCore C`). -/
theorem lift02_jet2_ring_poly_laws {R : Type u} (C : m177_CommRingCore R) :
    let J := disc_ringJet2CommRingCore C
    (∀ a b c d : m186d_Jet2 R,
      J.mul (J.add a b) (J.add c d) =
        J.add (J.add (J.mul a c) (J.mul a d)) (J.add (J.mul b c) (J.mul b d))) ∧
    (∀ (p : Prop) [Decidable p] (c x : m186d_Jet2 R),
      J.mul c (if p then x else J.zero) = (if p then J.mul c x else J.zero) ∧
      (if p then J.zero else J.zero) = J.zero) ∧
    (∀ C0 alpha v0 v1 : m186d_Jet2 R,
      J.sub (lift02_ring_qCubic J C0 alpha v1) (lift02_ring_qCubic J C0 alpha v0) =
        J.mul (J.sub v1 v0) (lift02_ring_dCubic J C0 alpha v0 v1)) ∧
    (lift02_ring_sq J J.zero = J.zero ∧ lift02_ring_sq J J.one = J.one) := by
  let J := disc_ringJet2CommRingCore C
  have hM := lift02_ring_multiplicative_laws J
  exact ⟨hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun p _inst c x => lift02_ring_ite_laws J p c x,
         fun C0 alpha v0 v1 => lift02_ring_qCubic_diff_factor J C0 alpha v0 v1,
         hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Lifted polynomial, square, and cubic varactor factorization over the
    125-element finite Weil 2-jet ring `m186d_Jet2 GF5`. -/
theorem lift02_jet2_gf5_poly_laws :
    let J := disc_ringJet2CommRingCore univGF5CommRingCore
    (∀ C0 alpha v0 v1 : m186d_Jet2 GF5,
      J.sub (lift02_ring_qCubic J C0 alpha v1) (lift02_ring_qCubic J C0 alpha v0) =
        J.mul (J.sub v1 v0) (lift02_ring_dCubic J C0 alpha v0 v1)) ∧
    (lift02_ring_sq J J.zero = J.zero ∧ lift02_ring_sq J J.one = J.one) := by
  have h := lift02_jet2_ring_poly_laws univGF5CommRingCore
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! ### 3. Division & Cancellation Laws over `[NonOrderedField K]` and `m186d_Jet2 K` -/

/-- Lifted division & cancellation laws covering `div_eq_mul_inv`, `mul_inv_cancel`,
    `inv_mul_cancel`, `mul_div_cancel_left`, `div_mul_cancel`, `mul_div_cancel_right`,
    `eq_div_iff_mul_eq`, `eq_of_mul_right_cancel`, and `mul_ne_zero` over `[NonOrderedField K]`. -/
theorem lift02_nof_div_cancel_laws {K : Type u} [NonOrderedField K] :
    (∀ a b : K, a / b = a * NonOrderedField.inv b) ∧
    (∀ {a : K}, a ≠ 0 → a * NonOrderedField.inv a = 1) ∧
    (∀ {a : K}, a ≠ 0 → NonOrderedField.inv a * a = 1) ∧
    (∀ {a : K} (b : K), a ≠ 0 → a * (b / a) = b) ∧
    (∀ (a : K) {b : K}, b ≠ 0 → (a / b) * b = a) ∧
    (∀ (a : K) {b : K}, b ≠ 0 → (a * b) / b = a) ∧
    (∀ {a b c : K}, b ≠ 0 → (a = c / b ↔ b * a = c)) ∧
    (∀ {a b k : K}, k ≠ 0 → a * k = b * k → a = b) ∧
    (∀ {a b : K}, a ≠ 0 → b ≠ 0 → a * b ≠ 0) := by
  refine ⟨fun a b => NonOrderedField.div_def a b,
          fun ha => NonOrderedField.mul_inv_cancel ha,
          fun ha => NonOrderedField.inv_mul_cancel ha,
          fun b ha => NonOrderedField.mul_div_cancel_left b ha,
          fun a b hb => ?_,
          fun a b hb => ?_,
          fun {a b c} hb => ?_,
          fun {a b k} hk hab => ?_,
          fun ha hb => NonOrderedField.mul_ne_zero ha hb⟩
  · rw [NonOrderedField.mul_comm]
    exact NonOrderedField.mul_div_cancel_left a hb
  · rw [NonOrderedField.div_def, NonOrderedField.mul_assoc,
        NonOrderedField.mul_inv_cancel hb, NonOrderedField.mul_one]
  · constructor
    · intro h
      rw [h]
      exact NonOrderedField.mul_div_cancel_left c hb
    · intro h
      calc a
        _ = (b * a) / b := by
            rw [NonOrderedField.mul_comm b a, NonOrderedField.div_def,
                NonOrderedField.mul_assoc, NonOrderedField.mul_inv_cancel hb,
                NonOrderedField.mul_one]
        _ = c / b := by rw [h]
  · calc a
      _ = (a * k) / k := by
          rw [NonOrderedField.div_def, NonOrderedField.mul_assoc,
              NonOrderedField.mul_inv_cancel hk, NonOrderedField.mul_one]
      _ = (b * k) / k := by rw [hab]
      _ = b := by
          rw [NonOrderedField.div_def, NonOrderedField.mul_assoc,
              NonOrderedField.mul_inv_cancel hk, NonOrderedField.mul_one]

/-- Lifted division & cancellation laws instantiated on `GF5`. -/
theorem lift02_gf5_div_cancel_laws :
    (∀ {a : GF5}, a ≠ GF5.z0 → a * NonOrderedField.inv a = GF5.z1) ∧
    (∀ {a b : GF5}, a ≠ GF5.z0 → b ≠ GF5.z0 → a * b ≠ GF5.z0) ∧
    (∀ {a b k : GF5}, k ≠ GF5.z0 → a * k = b * k → a = b) := by
  have h := lift02_nof_div_cancel_laws (K := GF5)
  exact ⟨h.2.1, h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.1⟩

/-- Lifted unit division & cancellation laws over `m186d_Jet2 K` (`m186d_divJet2`, `m186d_mulJet2`)
    for all units `b.val ≠ 0` (automatically covering `m186d_Jet2 GF5`). -/
theorem lift02_jet2_div_cancel_laws {K : Type u} [NonOrderedField K] :
    (∀ x y : m186d_Jet2 K, m186d_divJet2 x y = m186d_mulJet2 x (m186d_invJet2 y)) ∧
    (∀ {a : m186d_Jet2 K}, a.val ≠ 0 →
      m186d_mulJet2 a (m186d_invJet2 a) = m186d_oneJet2 ∧
      m186d_mulJet2 (m186d_invJet2 a) a = m186d_oneJet2) ∧
    (∀ {a : m186d_Jet2 K} (b : m186d_Jet2 K), a.val ≠ 0 →
      m186d_mulJet2 a (m186d_divJet2 b a) = b) ∧
    (∀ (a : m186d_Jet2 K) {b : m186d_Jet2 K}, b.val ≠ 0 →
      m186d_mulJet2 (m186d_divJet2 a b) b = a) ∧
    (∀ (a : m186d_Jet2 K) {b : m186d_Jet2 K}, b.val ≠ 0 →
      m186d_divJet2 (m186d_mulJet2 a b) b = a) ∧
    (∀ {a b c : m186d_Jet2 K}, b.val ≠ 0 →
      (a = m186d_divJet2 c b ↔ m186d_mulJet2 b a = c)) ∧
    (∀ {a b k : m186d_Jet2 K}, k.val ≠ 0 →
      m186d_mulJet2 a k = m186d_mulJet2 b k → a = b) ∧
    (∀ {a b : m186d_Jet2 K}, a.val ≠ 0 → b.val ≠ 0 →
      (m186d_mulJet2 a b).val ≠ 0) := by
  let J := m186d_jet2CommRingCore K
  have hInv := (m186_weil_2jet_ring_homomorphism_and_stationary_point_zero_first_order_sensitivity
    (K := K)).2.2.2.1
  have h_mul_div_left : ∀ {a : m186d_Jet2 K} (b : m186d_Jet2 K), a.val ≠ 0 →
      m186d_mulJet2 a (m186d_divJet2 b a) = b := by
    intro a b ha
    have h1 : J.mul a (m186d_invJet2 a) = J.one := (hInv a ha).1
    calc m186d_mulJet2 a (m186d_divJet2 b a)
      _ = J.mul a (J.mul b (m186d_invJet2 a)) := rfl
      _ = J.mul a (J.mul (m186d_invJet2 a) b) := by rw [J.mul_comm b]
      _ = J.mul (J.mul a (m186d_invJet2 a)) b := (J.mul_assoc a (m186d_invJet2 a) b).symm
      _ = J.mul J.one b := by rw [h1]
      _ = b := J.one_mul b
  have h_mul_div_right : ∀ (a : m186d_Jet2 K) {b : m186d_Jet2 K}, b.val ≠ 0 →
      m186d_divJet2 (m186d_mulJet2 a b) b = a := by
    intro a b hb
    have h1 : J.mul b (m186d_invJet2 b) = J.one := (hInv b hb).1
    calc m186d_divJet2 (m186d_mulJet2 a b) b
      _ = J.mul (J.mul a b) (m186d_invJet2 b) := rfl
      _ = J.mul a (J.mul b (m186d_invJet2 b)) := J.mul_assoc a b (m186d_invJet2 b)
      _ = J.mul a J.one := by rw [h1]
      _ = a := J.mul_one a
  refine ⟨fun _ _ => rfl,
          fun ha => hInv _ ha,
          fun b ha => h_mul_div_left b ha,
          fun a b hb => ?_,
          fun a b hb => h_mul_div_right a hb,
          fun {a b c} hb => ?_,
          fun {a b k} hk hab => ?_,
          fun ha hb => NonOrderedField.mul_ne_zero ha hb⟩
  · change J.mul (m186d_divJet2 a b) b = a
    rw [J.mul_comm]
    exact h_mul_div_left a hb
  · constructor
    · intro h
      rw [h]
      exact h_mul_div_left c hb
    · intro h
      calc a
        _ = m186d_divJet2 (m186d_mulJet2 a b) b := (h_mul_div_right a hb).symm
        _ = m186d_divJet2 (m186d_mulJet2 b a) b := by
            have hc : m186d_mulJet2 a b = m186d_mulJet2 b a := J.mul_comm a b
            rw [hc]
        _ = m186d_divJet2 c b := by rw [h]
  · calc a
      _ = m186d_divJet2 (m186d_mulJet2 a k) k := (h_mul_div_right a hk).symm
      _ = m186d_divJet2 (m186d_mulJet2 b k) k := by rw [hab]
      _ = b := h_mul_div_right b hk

/-! ### 4. Emergent Integral-Domain vs. Weil 2-Jet Nilpotent Dichotomy -/

/-- **Emergent Integral-Domain vs. Weil 2-Jet Nilpotent Square & Cancellation Dichotomy**:
    1. In any `[NonOrderedField K]` with `[DecidableEq K]` (and specifically `GF5`):
       zero-divisor-free (`a ≠ 0 → b ≠ 0 → a * b ≠ 0`) and reduced (`sq a = 0 ↔ a = 0`).
    2. In `m186d_Jet2 K`:
       - Units cancel (`k.val ≠ 0 → a * k = b * k → a = b`),
       - Square-zero characterization (`sqJet2 x = zeroJet2 ↔ x.val = 0 ∧ x.d1 = 0`),
       - Every pure curvature jet `⟨0, 0, c⟩` with `c ≠ 0` is a **non-zero square-zero nilpotent**!
    3. In `m186d_Jet2 GF5`: explicit witness `⟨GF5.z0, GF5.z0, GF5.z1⟩` is non-zero with square zero. -/
theorem lift02_integral_domain_vs_jet2_nilpotent_dichotomy
    {K : Type u} [NonOrderedField K] [DecidableEq K] :
    (∀ a b : K, a ≠ 0 → b ≠ 0 → a * b ≠ 0) ∧
    (∀ a : K, NonOrderedField.sq a = 0 ↔ a = 0) ∧
    (∀ a : GF5, NonOrderedField.sq a = GF5.z0 ↔ a = GF5.z0) ∧
    (∀ (a b k : m186d_Jet2 K), k.val ≠ 0 → m186d_mulJet2 a k = m186d_mulJet2 b k → a = b) ∧
    (∀ x : m186d_Jet2 K, m186d_sqJet2 x = m186d_zeroJet2 ↔ x.val = 0 ∧ x.d1 = 0) ∧
    (∀ c : K, c ≠ 0 →
      (⟨0, 0, c⟩ : m186d_Jet2 K) ≠ m186d_zeroJet2 ∧
      m186d_sqJet2 (⟨0, 0, c⟩ : m186d_Jet2 K) = m186d_zeroJet2) ∧
    ((⟨GF5.z0, GF5.z0, GF5.z1⟩ : m186d_Jet2 GF5) ≠ m186d_zeroJet2 ∧
     m186d_sqJet2 (⟨GF5.z0, GF5.z0, GF5.z1⟩ : m186d_Jet2 GF5) = m186d_zeroJet2) := by
  let C := univNoFToCommRingCore K
  have hsq_iff : ∀ a : K, NonOrderedField.sq a = 0 ↔ a = 0 := by
    intro a
    constructor
    · intro h
      match decEq a 0 with
      | isTrue hz  => exact hz
      | isFalse hn => exact False.elim (NonOrderedField.mul_ne_zero hn hn h)
    · intro h
      rw [h]
      exact NonOrderedField.mul_zero 0
  have hsq_jet2 : ∀ x : m186d_Jet2 K,
      m186d_sqJet2 x = m186d_zeroJet2 ↔ x.val = 0 ∧ x.d1 = 0 := by
    intro x
    constructor
    · intro h
      have hval : x.val * x.val = 0 := congrArg m186d_Jet2.val h
      have h0 : x.val = 0 := (hsq_iff x.val).mp hval
      have hd2 : C.add (C.add (C.mul x.val x.d2) (C.mul x.d1 x.d1)) (C.mul x.d2 x.val) = C.zero :=
        congrArg m186d_Jet2.d2 h
      have h0' : x.val = C.zero := h0
      rw [h0', lift02_mul_zero C, lift02_zero_mul C, C.zero_add, C.add_zero] at hd2
      exact ⟨h0, (hsq_iff x.d1).mp hd2⟩
    · intro ⟨h0, h1⟩
      cases x with
      | mk val d1 d2 =>
        dsimp at h0 h1
        subst h0
        subst h1
        change m186d_Jet2.mk (C.mul C.zero C.zero)
          (C.add (C.mul C.zero C.zero) (C.mul C.zero C.zero))
          (C.add (C.add (C.mul C.zero d2) (C.mul C.zero C.zero)) (C.mul d2 C.zero)) =
          m186d_Jet2.mk C.zero C.zero C.zero
        have hz1 : C.mul C.zero C.zero = C.zero := lift02_mul_zero C C.zero
        have hz2 : C.mul C.zero d2 = C.zero := lift02_zero_mul C d2
        have hz3 : C.mul d2 C.zero = C.zero := lift02_mul_zero C d2
        rw [hz1, hz2, hz3, C.add_zero, C.add_zero]
  have h_gf5_sq : ∀ a : GF5, NonOrderedField.sq a = GF5.z0 ↔ a = GF5.z0 := by
    intro a
    cases a
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  have h_gf5_nil :
      (⟨GF5.z0, GF5.z0, GF5.z1⟩ : m186d_Jet2 GF5) ≠ m186d_zeroJet2 ∧
      m186d_sqJet2 (⟨GF5.z0, GF5.z0, GF5.z1⟩ : m186d_Jet2 GF5) = m186d_zeroJet2 :=
    ⟨(fun h => by cases h), rfl⟩
  refine ⟨fun _ _ ha hb => NonOrderedField.mul_ne_zero ha hb,
          hsq_iff,
          h_gf5_sq,
          fun _ _ _ hk hab => (lift02_jet2_div_cancel_laws (K := K)).2.2.2.2.2.2.1 hk hab,
          hsq_jet2,
          fun c hc => ⟨fun h => hc (congrArg m186d_Jet2.d2 h), (hsq_jet2 ⟨0, 0, c⟩).mpr ⟨rfl, rfl⟩⟩,
          h_gf5_nil⟩

/-! ### 5. Exact Weil 2-Jet Sensitivity & Curvature of Cubic Varactor Charge Difference -/

/-- Exact 2-jet sensitivity (`d1 = C0 + 3 * alpha * u1^2`) and curvature (`d2 = 3 * alpha * u1`)
    of the cubic varactor secant charge difference `qCubic(v1) - qCubic(v0)` evaluated at
    `v0 = constJet2 u0` and `v1 = ⟨u1, 1, 0⟩` (`u1 + ε`) over any `[NonOrderedField K]`,
    simultaneously obeying the exact ring factorization `qCubic_diff_factor` in `m186d_Jet2 K`. -/
theorem lift02_jet2_qCubic_diff_sensitivity_curvature {K : Type u} [NonOrderedField K]
    (C0 alpha u0 u1 : K) :
    let J := m186d_jet2CommRingCore K
    let v0 : m186d_Jet2 K := m186d_constJet2 u0
    let v1 : m186d_Jet2 K := ⟨u1, 1, 0⟩
    let Δq := J.sub (lift02_ring_qCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) v1)
                    (lift02_ring_qCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) v0)
    let three : K := (1 : K) + (1 : K) + (1 : K)
    Δq = J.mul (J.sub v1 v0)
               (lift02_ring_dCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) v0 v1) ∧
    Δq.val = (u1 - u0) * (C0 + alpha * ((u1 * u1 + u1 * u0) + u0 * u0)) ∧
    Δq.d1 = C0 + three * alpha * (u1 * u1) ∧
    Δq.d2 = three * alpha * u1 := by
  let C := univNoFToCommRingCore K
  let J := m186d_jet2CommRingCore K
  let v0 : m186d_Jet2 K := m186d_constJet2 u0
  let v1 : m186d_Jet2 K := ⟨u1, 1, 0⟩
  have hfac := lift02_ring_qCubic_diff_factor J
    (m186d_constJet2 C0) (m186d_constJet2 alpha) v0 v1
  have hval : (J.sub (lift02_ring_qCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) v1)
                     (lift02_ring_qCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) v0)).val =
      (u1 - u0) * (C0 + alpha * ((u1 * u1 + u1 * u0) + u0 * u0)) :=
    congrArg m186d_Jet2.val hfac
  have h_sub_zero : ∀ x : K, C.sub x C.zero = x := by
    intro x
    rw [C.sub_def, show C.neg C.zero = C.zero from (lift02_eq_neg_of_add_eq_zero C (C.zero_add C.zero)).symm, C.add_zero]
  have h_three_mul : ∀ x : K, C.mul (C.add (C.add C.one C.one) C.one) x = C.add (C.add x x) x := by
    intro x
    rw [C.right_distrib, C.right_distrib, C.one_mul]
  have hd1 : (J.sub (lift02_ring_qCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) v1)
                    (lift02_ring_qCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) v0)).d1 =
      C0 + ((1 : K) + (1 : K) + (1 : K)) * alpha * (u1 * u1) := by
    change C.sub
      (C.add (C.add (C.mul C0 C.one) (C.mul C.zero u1))
             (C.add (C.mul alpha (C.add (C.mul u1 (C.add (C.mul u1 C.one) (C.mul C.one u1)))
                                        (C.mul C.one (C.mul u1 u1))))
                    (C.mul C.zero (C.mul u1 (C.mul u1 u1)))))
      (C.add (C.add (C.mul C0 C.zero) (C.mul C.zero u0))
             (C.add (C.mul alpha (C.add (C.mul u0 (C.add (C.mul u0 C.zero) (C.mul C.zero u0)))
                                        (C.mul C.zero (C.mul u0 u0))))
                    (C.mul C.zero (C.mul u0 (C.mul u0 u0))))) =
      C.add C0 (C.mul (C.mul (C.add (C.add C.one C.one) C.one) alpha) (C.mul u1 u1))
    simp only [C.mul_one, C.one_mul, lift02_mul_zero C, lift02_zero_mul C, C.add_zero, C.zero_add]
    rw [h_sub_zero, C.left_distrib u1 u1 u1, C.left_distrib alpha (C.add (C.mul u1 u1) (C.mul u1 u1)) (C.mul u1 u1),
        C.left_distrib alpha (C.mul u1 u1) (C.mul u1 u1),
        C.mul_assoc (C.add (C.add C.one C.one) C.one) alpha (C.mul u1 u1),
        h_three_mul (C.mul alpha (C.mul u1 u1))]
  have hd2 : (J.sub (lift02_ring_qCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) v1)
                    (lift02_ring_qCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) v0)).d2 =
      ((1 : K) + (1 : K) + (1 : K)) * alpha * u1 := by
    change C.sub
      (C.add (C.add (C.add (C.mul C0 C.zero) (C.mul C.zero C.one)) (C.mul C.zero u1))
             (C.add (C.add (C.mul alpha (C.add (C.add (C.mul u1 (C.add (C.add (C.mul u1 C.zero) (C.mul C.one C.one)) (C.mul C.zero u1)))
                                                      (C.mul C.one (C.add (C.mul u1 C.one) (C.mul C.one u1))))
                                               (C.mul C.zero (C.mul u1 u1))))
                           (C.mul C.zero (C.add (C.mul u1 (C.add (C.mul u1 C.one) (C.mul C.one u1)))
                                               (C.mul C.one (C.mul u1 u1)))))
                    (C.mul C.zero (C.mul u1 (C.mul u1 u1)))))
      (C.add (C.add (C.add (C.mul C0 C.zero) (C.mul C.zero C.zero)) (C.mul C.zero u0))
             (C.add (C.add (C.mul alpha (C.add (C.add (C.mul u0 (C.add (C.add (C.mul u0 C.zero) (C.mul C.zero C.zero)) (C.mul C.zero u0)))
                                                      (C.mul C.zero (C.add (C.mul u0 C.zero) (C.mul C.zero u0))))
                                               (C.mul C.zero (C.mul u0 u0))))
                           (C.mul C.zero (C.add (C.mul u0 (C.add (C.mul u0 C.zero) (C.mul C.zero u0)))
                                               (C.mul C.zero (C.mul u0 u0)))))
                    (C.mul C.zero (C.mul u0 (C.mul u0 u0))))) =
      C.mul (C.mul (C.add (C.add C.one C.one) C.one) alpha) u1
    simp only [C.mul_one, C.one_mul, lift02_mul_zero C, lift02_zero_mul C, C.add_zero, C.zero_add]
    rw [h_sub_zero, C.left_distrib alpha u1 (C.add u1 u1), C.left_distrib alpha u1 u1,
        C.mul_assoc (C.add (C.add C.one C.one) C.one) alpha u1,
        h_three_mul (C.mul alpha u1),
        C.add_assoc (C.mul alpha u1) (C.mul alpha u1) (C.mul alpha u1)]
  exact ⟨hfac, hval, hd1, hd2⟩

/-! ### 6. Slice 2 Multi-Carrier Synthesis Theorem -/

/-- **Slice 2 Synthesis (`lift02_slice2_multi_carrier_synthesis`)**:
    Unites polynomial/square/ite laws, unit division & cancellation, the
    Integral-Domain vs. Weil 2-Jet Nilpotent Dichotomy, and cubic varactor 2-jet
    sensitivity across `[NonOrderedField K]`, `GF5`, `m186d_Jet2 R`, `m186d_Jet2 K`,
    and `m186d_Jet2 GF5`. -/
theorem lift02_slice2_multi_carrier_synthesis
    {K : Type u} [NonOrderedField K] [DecidableEq K]
    (C0 alpha u0 u1 : K) :
    (NonOrderedField.sq (0 : K) = 0 ∧ NonOrderedField.sq (1 : K) = 1) ∧
    (∀ a : GF5, NonOrderedField.sq a = GF5.z0 ↔ a = GF5.z0) ∧
    (∀ x : m186d_Jet2 K, m186d_sqJet2 x = m186d_zeroJet2 ↔ x.val = 0 ∧ x.d1 = 0) ∧
    ((⟨GF5.z0, GF5.z0, GF5.z1⟩ : m186d_Jet2 GF5) ≠ m186d_zeroJet2 ∧
     m186d_sqJet2 (⟨GF5.z0, GF5.z0, GF5.z1⟩ : m186d_Jet2 GF5) = m186d_zeroJet2) ∧
    (let J := m186d_jet2CommRingCore K
     let Δq := J.sub
       (lift02_ring_qCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) ⟨u1, 1, 0⟩)
       (lift02_ring_qCubic J (m186d_constJet2 C0) (m186d_constJet2 alpha) (m186d_constJet2 u0))
     Δq.d1 = C0 + ((1 : K) + (1 : K) + (1 : K)) * alpha * (u1 * u1) ∧
     Δq.d2 = ((1 : K) + (1 : K) + (1 : K)) * alpha * u1) := by
  have hP := lift02_nof_poly_laws (K := K)
  have hD := lift02_integral_domain_vs_jet2_nilpotent_dichotomy (K := K)
  have hQ := lift02_jet2_qCubic_diff_sensitivity_curvature C0 alpha u0 u1
  exact ⟨hP.2.2.2.2, hD.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.2, ⟨hQ.2.2.1, hQ.2.2.2⟩⟩

#print axioms AxiomaticCircuits.lift02_ring_multiplicative_laws
#print axioms AxiomaticCircuits.lift02_ring_ite_laws
#print axioms AxiomaticCircuits.lift02_ring_qCubic_diff_factor
#print axioms AxiomaticCircuits.lift02_ring_wave_sq_identities
#print axioms AxiomaticCircuits.lift02_nof_poly_laws
#print axioms AxiomaticCircuits.lift02_gf5_poly_laws
#print axioms AxiomaticCircuits.lift02_jet2_ring_poly_laws
#print axioms AxiomaticCircuits.lift02_jet2_gf5_poly_laws
#print axioms AxiomaticCircuits.lift02_nof_div_cancel_laws
#print axioms AxiomaticCircuits.lift02_gf5_div_cancel_laws
#print axioms AxiomaticCircuits.lift02_jet2_div_cancel_laws
#print axioms AxiomaticCircuits.lift02_integral_domain_vs_jet2_nilpotent_dichotomy
#print axioms AxiomaticCircuits.lift02_jet2_qCubic_diff_sensitivity_curvature
#print axioms AxiomaticCircuits.lift02_slice2_multi_carrier_synthesis

end AxiomaticCircuits
