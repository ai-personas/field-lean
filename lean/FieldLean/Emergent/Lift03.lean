import FieldLean.Core
import FieldLean.Categorical
import FieldLean.UniversalMath
import FieldLean.Waves.W01
import FieldLean.Waves.W02
import FieldLean.Waves.W04
import FieldLean.DiscoveredTheorems
import FieldLean.Emergent.Lift01


set_option autoImplicit false

/-!
# FieldLean.Emergent.Lift03
Slice 3 of 10: Finite Sums, 3D Grid Sums, Inner Products, Complex Phasor Fubini,
Order-Free Field Homomorphisms, Graph Coboundary, Emergent KCL & 3-Component Weil 2-Jet
KCL/Tellegen Sensitivity across `m177_CommRingCore R`, `NonOrderedField K`, `GF5`,
and `m186d_Jet2`.

Covers all 27 assigned `order_free_theorems`:
- Finite sums & 3D grid sums (10): `finSum.eq_def`, `finSum_add`, `finSum_comm`,
  `finSum_congr`, `finSum_neg`, `finSum_sub`, `finSum_zero`, `mul_finSum`,
  `m27_finSum3_congr`, `m27_finSum3_zero`.
- Inner products across dimensions (7): `dot_sub_left`, `dot_zero_right`,
  `m24_dot_comm`, `m24_dot_zero_left`, `m100_dot_comm`, `m113_dot_comm`, `m114_dot_comm`.
- Complex embedding, phasor sums & field homomorphisms (7): `ComplexExt.ofReal_inj`,
  `ComplexExt.ofReal_one`, `ComplexExt.ofReal_zero`, `m175_phasor_finSumC_comm`,
  `m175_phasor_finSumC_re_im`, `m177_OrdFieldHom.map_one`, `m177_OrdFieldHom.map_zero`.
- Graph coboundary & Emergent KCL (3): `m98_coboundary_const_zero`,
  `m53_IsOhmKCLState.kcl_law`, `emergent_kcl`.
-/

namespace AxiomaticCircuits
universe u

-- ============================================================================
-- Section 0: Elementary Zero-Axiom CommRingCore Helpers (lift03_)
-- ============================================================================

private theorem lift03_cr_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero :=
  lift_ring_mul_zero C a

private theorem lift03_cr_zero_mul {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul C.zero a = C.zero :=
  lift_ring_zero_mul C a

private theorem lift03_cr_neg_zero {R : Type u} (C : m177_CommRingCore R) :
    C.neg C.zero = C.zero := by
  have h := C.neg_add_cancel C.zero
  rw [C.add_zero] at h
  exact h

private theorem lift03_cr_neg_add {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have hsum : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
      _ = C.add a (C.add b (C.add (C.neg a) (C.neg b))) := C.add_assoc _ _ _
      _ = C.add a (C.add (C.add b (C.neg a)) (C.neg b)) := by rw [← C.add_assoc b _ _]
      _ = C.add a (C.add (C.add (C.neg a) b) (C.neg b)) := by rw [C.add_comm b (C.neg a)]
      _ = C.add a (C.add (C.neg a) (C.add b (C.neg b))) := by rw [C.add_assoc (C.neg a) b _]
      _ = C.add a (C.add (C.neg a) C.zero) := by rw [C.add_neg_cancel]
      _ = C.add a (C.neg a) := by rw [C.add_zero]
      _ = C.zero := C.add_neg_cancel a
  have h2 := congrArg (fun t => C.add (C.neg (C.add a b)) t) hsum
  dsimp only at h2
  rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2
  exact h2.symm

private theorem lift03_cr_neg_mul {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) :=
  lift_ring_neg_mul C a b

private theorem lift03_cr_add_add_swap {R : Type u} (C : m177_CommRingCore R) (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc a b (C.add c d), ← C.add_assoc b c d,
      C.add_comm b c, C.add_assoc c b d, ← C.add_assoc a c (C.add b d)]

-- ============================================================================
-- Section 1: Universal Ring Finite Sums, 3D Grid Sums & Inner Products
-- Covers (17): finSum.{eq_def,add,comm,congr,neg,sub,zero}, mul_finSum,
--   m27_finSum3_{congr,zero}, dot_sub_left, dot_zero_right,
--   m24_dot_{comm,zero_left}, m100_dot_comm, m113_dot_comm, m114_dot_comm
-- ============================================================================

def lift03_finSum3 {R : Type u} (C : m177_CommRingCore R)
    (nx ny nz : Nat) (f : Fin nx → Fin ny → Fin nz → R) : R :=
  univRingFinSum C nx (fun i =>
    univRingFinSum C ny (fun j =>
      univRingFinSum C nz (fun k => f i j k)))

theorem lift03_finSum_eq_def_zero {R : Type u} (C : m177_CommRingCore R) (f : Fin 0 → R) :
    univRingFinSum C 0 f = C.zero :=
  rfl

theorem lift03_finSum_eq_def_succ {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f : Fin (n + 1) → R) :
    univRingFinSum C (n + 1) f =
      C.add (univRingFinSum C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (f ⟨n, Nat.lt_succ_self n⟩) :=
  rfl

theorem lift03_finSum_congr {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    {f g : Fin n → R} (h : ∀ i : Fin n, f i = g i) :
    univRingFinSum C n f = univRingFinSum C n g :=
  univ_semiring_fin_sum_congr (univCommRingToSemiring C) n h

theorem lift03_finSum_zero {R : Type u} (C : m177_CommRingCore R) (n : Nat) :
    univRingFinSum C n (fun _ => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [lift03_finSum_eq_def_succ, ih, C.add_zero]

theorem lift03_finSum_add {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univRingFinSum C n f) (univRingFinSum C n g) :=
  univ_semiring_fin_sum_add (univCommRingToSemiring C) n f g

theorem lift03_finSum_neg {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f : Fin n → R) :
    univRingFinSum C n (fun i => C.neg (f i)) = C.neg (univRingFinSum C n f) := by
  induction n with
  | zero =>
    rw [lift03_finSum_eq_def_zero, lift03_finSum_eq_def_zero, lift03_cr_neg_zero]
  | succ k ih =>
    rw [lift03_finSum_eq_def_succ, lift03_finSum_eq_def_succ, ih, ← lift03_cr_neg_add]

theorem lift03_finSum_sub {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      C.sub (univRingFinSum C n f) (univRingFinSum C n g) := by
  have hpt : ∀ i : Fin n, C.sub (f i) (g i) = C.add (f i) (C.neg (g i)) := fun i => C.sub_def _ _
  rw [lift03_finSum_congr C n hpt, lift03_finSum_add, lift03_finSum_neg, ← C.sub_def]

theorem lift03_mul_finSum {R : Type u} (C : m177_CommRingCore R) (a : R) (n : Nat)
    (f : Fin n → R) :
    C.mul a (univRingFinSum C n f) = univRingFinSum C n (fun i => C.mul a (f i)) :=
  univ_semiring_fin_sum_mul_left (univCommRingToSemiring C) a n f

theorem lift03_finSum_comm {R : Type u} (C : m177_CommRingCore R) (n m : Nat)
    (f : Fin n → Fin m → R) :
    univRingFinSum C n (fun i => univRingFinSum C m (fun j => f i j)) =
      univRingFinSum C m (fun j => univRingFinSum C n (fun i => f i j)) := by
  induction n with
  | zero =>
    rw [lift03_finSum_eq_def_zero]
    symm
    have hpt : ∀ j : Fin m, univRingFinSum C 0 (fun i => f i j) = C.zero :=
      fun _ => lift03_finSum_eq_def_zero C _
    rw [lift03_finSum_congr C m hpt, lift03_finSum_zero]
  | succ k ih =>
    rw [lift03_finSum_eq_def_succ, ih]
    have hpt : ∀ j : Fin m,
        univRingFinSum C (k + 1) (fun i => f i j) =
          C.add (univRingFinSum C k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
                (f ⟨k, Nat.lt_succ_self k⟩ j) :=
      fun j => lift03_finSum_eq_def_succ C k (fun i => f i j)
    rw [lift03_finSum_congr C m hpt, lift03_finSum_add]

theorem lift03_finSum3_congr {R : Type u} (C : m177_CommRingCore R)
    (nx ny nz : Nat) {f g : Fin nx → Fin ny → Fin nz → R}
    (h : ∀ i j k, f i j k = g i j k) :
    lift03_finSum3 C nx ny nz f = lift03_finSum3 C nx ny nz g :=
  lift03_finSum_congr C nx (fun i =>
    lift03_finSum_congr C ny (fun j =>
      lift03_finSum_congr C nz (fun k => h i j k)))

theorem lift03_finSum3_zero {R : Type u} (C : m177_CommRingCore R) (nx ny nz : Nat) :
    lift03_finSum3 C nx ny nz (fun _ _ _ => C.zero) = C.zero := by
  unfold lift03_finSum3
  have h1 : ∀ i : Fin nx, ∀ j : Fin ny,
      univRingFinSum C nz (fun _ => C.zero) = C.zero := fun _ _ => lift03_finSum_zero C nz
  rw [lift03_finSum_congr C nx (fun i => lift03_finSum_congr C ny (fun j => h1 i j))]
  rw [lift03_finSum_congr C nx (fun _ => lift03_finSum_zero C ny)]
  exact lift03_finSum_zero C nx

theorem lift03_dot_comm {R : Type u} (C : m177_CommRingCore R) {n : Nat}
    (x y : Fin n → R) :
    univRingDot C x y = univRingDot C y x :=
  lift03_finSum_congr C n (fun i => C.mul_comm (x i) (y i))

theorem lift03_dot_zero_left {R : Type u} (C : m177_CommRingCore R) {n : Nat}
    (x : Fin n → R) :
    univRingDot C (fun _ => C.zero) x = C.zero := by
  unfold univRingDot
  rw [lift03_finSum_congr C n (fun i => lift03_cr_zero_mul C (x i)), lift03_finSum_zero]

theorem lift03_dot_zero_right {R : Type u} (C : m177_CommRingCore R) {n : Nat}
    (x : Fin n → R) :
    univRingDot C x (fun _ => C.zero) = C.zero := by
  rw [lift03_dot_comm, lift03_dot_zero_left]

theorem lift03_dot_sub_left {R : Type u} (C : m177_CommRingCore R) {n : Nat}
    (u v w : Fin n → R) :
    univRingDot C (fun i => C.sub (u i) (v i)) w =
      C.sub (univRingDot C u w) (univRingDot C v w) := by
  unfold univRingDot
  have hpt : ∀ i : Fin n,
      C.mul (C.sub (u i) (v i)) (w i) = C.sub (C.mul (u i) (w i)) (C.mul (v i) (w i)) := by
    intro i
    rw [C.sub_def, C.right_distrib, lift03_cr_neg_mul, ← C.sub_def]
  rw [lift03_finSum_congr C n hpt, lift03_finSum_sub]

/-- **Public Theorem 1 (`lift03_ring_finSum_and_dot_algebra`)**:
    Complete universal finite-sum, 3D grid-sum, and inner-product algebra over ANY
    `m177_CommRingCore R` (simultaneously covering `NonOrderedField K`, `GF5`, and `m186d_Jet2 R`).
    Unifies all 10 finite-sum/3D-grid items and all 7 inner-product items (`dot_comm`
    across arbitrary dimension `n`, covering `m24`, `m100`, `m113`, `m114`). -/
theorem lift03_ring_finSum_and_dot_algebra {R : Type u} (C : m177_CommRingCore R)
    (n m nx ny nz : Nat) (a : R) (f g : Fin n → R) (h : Fin n → Fin m → R)
    (u v w : Fin n → R) :
    (univRingFinSum C n (fun _ => C.zero) = C.zero) ∧
    (univRingFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univRingFinSum C n f) (univRingFinSum C n g)) ∧
    (univRingFinSum C n (fun i => C.neg (f i)) = C.neg (univRingFinSum C n f)) ∧
    (univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      C.sub (univRingFinSum C n f) (univRingFinSum C n g)) ∧
    (C.mul a (univRingFinSum C n f) = univRingFinSum C n (fun i => C.mul a (f i))) ∧
    (univRingFinSum C n (fun i => univRingFinSum C m (fun j => h i j)) =
      univRingFinSum C m (fun j => univRingFinSum C n (fun i => h i j))) ∧
    (lift03_finSum3 C nx ny nz (fun _ _ _ => C.zero) = C.zero) ∧
    (univRingDot C u v = univRingDot C v u) ∧
    (univRingDot C (fun _ => C.zero) u = C.zero) ∧
    (univRingDot C u (fun _ => C.zero) = C.zero) ∧
    (univRingDot C (fun i => C.sub (u i) (v i)) w =
      C.sub (univRingDot C u w) (univRingDot C v w)) :=
  ⟨lift03_finSum_zero C n,
   lift03_finSum_add C n f g,
   lift03_finSum_neg C n f,
   lift03_finSum_sub C n f g,
   lift03_mul_finSum C a n f,
   lift03_finSum_comm C n m h,
   lift03_finSum3_zero C nx ny nz,
   lift03_dot_comm C u v,
   lift03_dot_zero_left C u,
   lift03_dot_zero_right C u,
   lift03_dot_sub_left C u v w⟩

-- ============================================================================
-- Section 2: Ring-Indexed Complex Embedding, Phasor Fubini & Field Homomorphisms
-- Covers (7): ComplexExt.ofReal_{inj,one,zero}, m175_phasor_finSumC_{comm,re_im},
--   m177_OrdFieldHom.{map_one,map_zero}
-- ============================================================================

/-- Ring-indexed complex pair `(re, im)` over ANY `m177_CommRingCore R`
    (instantiates cleanly to `NonOrderedField K`, `GF5`, and `m186d_Jet2 R`). -/
structure lift03_ComplexR (R : Type u) where
  re : R
  im : R

def lift03_ofRing {R : Type u} (C : m177_CommRingCore R) (x : R) : lift03_ComplexR R :=
  ⟨x, C.zero⟩

def lift03_complexR_zero {R : Type u} (C : m177_CommRingCore R) : lift03_ComplexR R :=
  ⟨C.zero, C.zero⟩

def lift03_complexR_one {R : Type u} (C : m177_CommRingCore R) : lift03_ComplexR R :=
  ⟨C.one, C.zero⟩

def lift03_finSumC {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f : Fin n → lift03_ComplexR R) : lift03_ComplexR R :=
  ⟨univRingFinSum C n (fun i => (f i).re), univRingFinSum C n (fun i => (f i).im)⟩

/-- Order-free field homomorphism between arbitrary `[NonOrderedField K1]` and `[NonOrderedField K2]`. -/
structure lift03_NoFFieldHom (K1 : Type u) [NonOrderedField K1]
    (K2 : Type u) [NonOrderedField K2] : Type u where
  toFun : K1 → K2
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ x y : K1, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y : K1, toFun (x * y) = toFun x * toFun y
  map_inv : ∀ x : K1, toFun (NonOrderedField.inv x) = NonOrderedField.inv (toFun x)

/-- Forgetful conversion from `lift03_NoFFieldHom` to `m177_RingHom`. -/
def lift03_nofHomToRingHom {K1 : Type u} [NonOrderedField K1]
    {K2 : Type u} [NonOrderedField K2]
    (f : lift03_NoFFieldHom K1 K2) :
    m177_RingHom (univNoFToCommRingCore K1) (univNoFToCommRingCore K2) where
  toFun := f.toFun
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

/-- Functorial pushforward of a `lift03_NoFFieldHom` onto Weil 2-jets `m186d_Jet2`. -/
def lift03_nofHomJet2 {K1 : Type u} [NonOrderedField K1]
    {K2 : Type u} [NonOrderedField K2]
    (f : lift03_NoFFieldHom K1 K2) :
    m177_RingHom
      (disc_ringJet2CommRingCore (univNoFToCommRingCore K1))
      (disc_ringJet2CommRingCore (univNoFToCommRingCore K2)) :=
  disc_ringJet2MapHom (univNoFToCommRingCore K1) (univNoFToCommRingCore K2)
    (lift03_nofHomToRingHom f)

theorem lift03_ofRing_inj {R : Type u} (C : m177_CommRingCore R) {x y : R}
    (h : lift03_ofRing C x = lift03_ofRing C y) : x = y :=
  congrArg lift03_ComplexR.re h

theorem lift03_finSumC_re_im {R : Type u} (C : m177_CommRingCore R) (n : Nat)
    (f : Fin n → lift03_ComplexR R) :
    (lift03_finSumC C n f).re = univRingFinSum C n (fun i => (f i).re) ∧
    (lift03_finSumC C n f).im = univRingFinSum C n (fun i => (f i).im) :=
  ⟨rfl, rfl⟩

theorem lift03_finSumC_comm {R : Type u} (C : m177_CommRingCore R) (n m : Nat)
    (f : Fin n → Fin m → lift03_ComplexR R) :
    lift03_finSumC C n (fun i => lift03_finSumC C m (fun j => f i j)) =
      lift03_finSumC C m (fun j => lift03_finSumC C n (fun i => f i j)) := by
  have hre := lift03_finSum_comm C n m (fun i j => (f i j).re)
  have him := lift03_finSum_comm C n m (fun i j => (f i j).im)
  unfold lift03_finSumC
  dsimp only
  rw [hre, him]

/-- **Public Theorem 2 (`lift03_complex_phasor_fubini_and_field_hom_lift`)**:
    Lifts `ComplexExt.ofReal_{inj,one,zero}`, `m175_phasor_finSumC_{re_im,comm}`, and
    `m177_OrdFieldHom.{map_zero,map_one}` over arbitrary `m177_CommRingCore R`,
    `NonOrderedField K1 → K2`, and functorial Weil 2-jet pushforward `disc_ringJet2MapHom`. -/
theorem lift03_complex_phasor_fubini_and_field_hom_lift
    {R : Type u} (C : m177_CommRingCore R)
    {K1 : Type u} [NonOrderedField K1] {K2 : Type u} [NonOrderedField K2]
    (fh : lift03_NoFFieldHom K1 K2)
    (x y : R) (n m : Nat)
    (f : Fin n → lift03_ComplexR R)
    (g : Fin n → Fin m → lift03_ComplexR R) :
    (lift03_ofRing C x = lift03_ofRing C y → x = y) ∧
    (lift03_ofRing C C.zero = lift03_complexR_zero C) ∧
    (lift03_ofRing C C.one = lift03_complexR_one C) ∧
    ((lift03_finSumC C n f).re = univRingFinSum C n (fun i => (f i).re) ∧
     (lift03_finSumC C n f).im = univRingFinSum C n (fun i => (f i).im)) ∧
    (lift03_finSumC C n (fun i => lift03_finSumC C m (fun j => g i j)) =
      lift03_finSumC C m (fun j => lift03_finSumC C n (fun i => g i j))) ∧
    (fh.toFun 0 = 0 ∧ fh.toFun 1 = 1) ∧
    ((lift03_nofHomJet2 fh).toFun (disc_ringJet2Zero (univNoFToCommRingCore K1)) =
      disc_ringJet2Zero (univNoFToCommRingCore K2) ∧
     (lift03_nofHomJet2 fh).toFun (disc_ringJet2One (univNoFToCommRingCore K1)) =
      disc_ringJet2One (univNoFToCommRingCore K2)) :=
  ⟨lift03_ofRing_inj C,
   rfl,
   rfl,
   lift03_finSumC_re_im C n f,
   lift03_finSumC_comm C n m g,
   ⟨fh.map_zero, fh.map_one⟩,
   ⟨(lift03_nofHomJet2 fh).map_zero, (lift03_nofHomJet2 fh).map_one⟩⟩

-- ============================================================================
-- Section 3: Graph Coboundary, IsOhmKCLState, emergent_kcl & Tellegen Duality
-- Covers (3): m98_coboundary_const_zero, m53_IsOhmKCLState.kcl_law, emergent_kcl
-- ============================================================================

/-- Ring-indexed Ohm + KCL equilibrium state (lifts `m53_IsOhmKCLState`). -/
structure lift03_IsOhmKCLState {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → R)
    (phi : Fin V → R) (i : Fin E → R) (I_ext : Fin V → R) : Prop where
  ohm_law : ∀ e : Fin E, i e = C.mul (g e) (univRingCoboundary C G phi e)
  kcl_law : ∀ v : Fin V, univRingDivergence C G i v = I_ext v

/-- Universal graph coboundary vanishes on every constant potential (lifts `m98_coboundary_const_zero`). -/
theorem lift03_coboundary_const_zero {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) (c : R) (e : Fin E) :
    univRingCoboundary C G (fun _ => c) e = C.zero := by
  unfold univRingCoboundary
  rw [C.sub_def, C.add_neg_cancel]

/-- **Public Theorem 3 (`lift03_emergent_kcl_and_tellegen_orthogonality`)**:
    Over ANY `m177_CommRingCore R` (covering `[NonOrderedField K]`, `GF5`, `m186d_Jet2 R`,
    and `m186d_Jet2 GF5`):
    1. Constant potentials lie in `ker(δ)` (`univRingCoboundary C G (fun _ => c) e = 0`),
    2. Any `lift03_IsOhmKCLState` satisfies nodal KCL (`divergence = I_ext`),
    3. Exact Tellegen Green–Gauss identity `⟨δφ, i⟩_E + ⟨φ, ∂i⟩_V = 0`, AND
    4. **Emergent KCL (`emergent_kcl`)**: if `⟨δφ, i⟩_E = 0` for all `φ`, then `∂i v = 0`
       at every vertex `v`, and conversely `∂i = 0` implies `⟨δφ, i⟩_E = 0` for all `φ`. -/
theorem lift03_emergent_kcl_and_tellegen_orthogonality {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) (g : Fin E → R)
    (phi_eq : Fin V → R) (i_eq : Fin E → R) (I_ext : Fin V → R)
    (h_state : lift03_IsOhmKCLState C G g phi_eq i_eq I_ext)
    (c : R) (i : Fin E → R) :
    (∀ e : Fin E, univRingCoboundary C G (fun _ => c) e = C.zero) ∧
    (∀ v : Fin V, univRingDivergence C G i_eq v = I_ext v) ∧
    (∀ phi : Fin V → R,
      C.add (univRingDot C (univRingCoboundary C G phi) i)
            (univRingDot C phi (univRingDivergence C G i)) = C.zero) ∧
    ((∀ phi : Fin V → R, univRingDot C (univRingCoboundary C G phi) i = C.zero) ↔
      (∀ v : Fin V, univRingDivergence C G i v = C.zero)) := by
  have h_tellegen : ∀ phi : Fin V → R,
      C.add (univRingDot C (univRingCoboundary C G phi) i)
            (univRingDot C phi (univRingDivergence C G i)) = C.zero :=
    fun phi => univ_ring_green_gauss_tellegen C G phi i
  refine ⟨lift03_coboundary_const_zero C G c, h_state.kcl_law, h_tellegen, ?_⟩
  constructor
  · intro h_orth v0
    let delta_v0 : Fin V → R := fun v => if v.val = v0.val then C.one else C.zero
    have h_dot_delta :
        univRingDot C delta_v0 (univRingDivergence C G i) = univRingDivergence C G i v0 := by
      unfold univRingDot
      have h_pt : ∀ v : Fin V,
          C.mul (delta_v0 v) (univRingDivergence C G i v) =
            if v.val = v0.val then univRingDivergence C G i v0 else C.zero := by
        intro v
        dsimp only [delta_v0]
        cases Nat.decEq v.val v0.val with
        | isTrue hv =>
          have hfin : v = v0 := Fin.eq_of_val_eq hv
          rw [if_pos hv, if_pos hv, C.one_mul, hfin]
        | isFalse hv =>
          rw [if_neg hv, if_neg hv, lift03_cr_zero_mul]
      rw [lift03_finSum_congr C V h_pt]
      have h_ite_sum : ∀ (k : Nat) (target : Nat) (val : R),
          univRingFinSum C k (fun v => if v.val = target then val else C.zero) =
            if target < k then val else C.zero := by
        intro k target val
        induction k with
        | zero =>
          rw [lift03_finSum_eq_def_zero]
          cases Nat.decLt target 0 with
          | isTrue hlt => exact False.elim (Nat.not_lt_zero target hlt)
          | isFalse hnlt => rw [if_neg hnlt]
        | succ k ih =>
          rw [lift03_finSum_eq_def_succ, ih]
          cases Nat.decEq k target with
          | isTrue hk =>
            have hnlt : ¬ target < k := by rw [← hk]; exact Nat.lt_irrefl k
            have hlt : target < k + 1 := by rw [← hk]; exact Nat.lt_succ_self k
            rw [if_neg hnlt, if_pos hk, if_pos hlt, C.zero_add]
          | isFalse hk =>
            rw [if_neg hk, C.add_zero]
            cases Nat.decLt target k with
            | isTrue hlt =>
              rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
            | isFalse hnlt =>
              have hnlt2 : ¬ target < k + 1 := fun h => by
                cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
                | inl heq => exact hk heq.symm
                | inr hlt => exact hnlt hlt
              rw [if_neg hnlt, if_neg hnlt2]
      rw [h_ite_sum V v0.val (univRingDivergence C G i v0), if_pos v0.isLt]
    have ht := h_tellegen delta_v0
    rw [h_orth delta_v0, C.zero_add, h_dot_delta] at ht
    exact ht
  · intro h_kcl phi
    have ht := h_tellegen phi
    have h_div_zero : univRingDot C phi (univRingDivergence C G i) = C.zero := by
      unfold univRingDot
      rw [lift03_finSum_congr C V (fun v => by rw [h_kcl v, lift03_cr_mul_zero]),
          lift03_finSum_zero]
    rw [h_div_zero, C.add_zero] at ht
    exact ht

-- ============================================================================
-- Section 4: Emergent 3-Component Weil 2-Jet KCL & Tellegen Sensitivity Theorem
-- ============================================================================

private theorem lift03_jet2_finSum_components {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f : Fin n → m186d_Jet2 R) :
    (univRingFinSum (disc_ringJet2CommRingCore C) n f).val =
      univRingFinSum C n (fun i => (f i).val) ∧
    (univRingFinSum (disc_ringJet2CommRingCore C) n f).d1 =
      univRingFinSum C n (fun i => (f i).d1) ∧
    (univRingFinSum (disc_ringJet2CommRingCore C) n f).d2 =
      univRingFinSum C n (fun i => (f i).d2) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have ihk := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [lift03_finSum_eq_def_succ (disc_ringJet2CommRingCore C) k f,
        lift03_finSum_eq_def_succ C k (fun i => (f i).val),
        lift03_finSum_eq_def_succ C k (fun i => (f i).d1),
        lift03_finSum_eq_def_succ C k (fun i => (f i).d2)]
    exact ⟨congrArg (fun t => C.add t (f ⟨k, Nat.lt_succ_self k⟩).val) ihk.1,
           congrArg (fun t => C.add t (f ⟨k, Nat.lt_succ_self k⟩).d1) ihk.2.1,
           congrArg (fun t => C.add t (f ⟨k, Nat.lt_succ_self k⟩).d2) ihk.2.2⟩

private theorem lift03_jet2_ite_components {R : Type u} (C : m177_CommRingCore R)
    (cond : Prop) [Decidable cond] (x : m186d_Jet2 R) :
    (if cond then x else disc_ringJet2Zero C).val = (if cond then x.val else C.zero) ∧
    (if cond then x else disc_ringJet2Zero C).d1 = (if cond then x.d1 else C.zero) ∧
    (if cond then x else disc_ringJet2Zero C).d2 = (if cond then x.d2 else C.zero) := by
  cases ‹Decidable cond› with
  | isFalse h =>
    rw [if_neg h, if_neg h, if_neg h, if_neg h]
    exact ⟨rfl, rfl, rfl⟩
  | isTrue h =>
    rw [if_pos h, if_pos h, if_pos h, if_pos h]
    exact ⟨rfl, rfl, rfl⟩

/-- **Public Theorem 4 (`lift03_jet2_kcl_tellegen_three_component_iff`)**:
    **Emergent 3-Component Weil 2-Jet KCL & Tellegen Sensitivity Theorem**.
    Over ANY `(C : m177_CommRingCore R)`, a current 1-cochain `i : Fin E → m186d_Jet2 R`
    satisfies Weil 2-jet KCL if and only if its nominal current `.val`, first-order
    tolerance sensitivity `.d1`, and second-order curvature `.d2` EACH independently
    satisfy KCL; furthermore, it implies exact Tellegen virtual-work orthogonality
    against every perturbed node potential `phi : Fin V → m186d_Jet2 R` in `J₂(R)` and
    componentwise in `R`. -/
theorem lift03_jet2_kcl_tellegen_three_component_iff {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) (i : Fin E → m186d_Jet2 R) :
    let JR := disc_ringJet2CommRingCore C
    let iv : Fin E → R := fun e => (i e).val
    let i1 : Fin E → R := fun e => (i e).d1
    let i2 : Fin E → R := fun e => (i e).d2
    ((∀ v : Fin V, univRingDivergence JR G i v = disc_ringJet2Zero C) ↔
     ((∀ v : Fin V, univRingDivergence C G iv v = C.zero) ∧
      (∀ v : Fin V, univRingDivergence C G i1 v = C.zero) ∧
      (∀ v : Fin V, univRingDivergence C G i2 v = C.zero))) ∧
    ((∀ v : Fin V, univRingDivergence JR G i v = disc_ringJet2Zero C) →
      ∀ phi : Fin V → m186d_Jet2 R,
        univRingDot JR (univRingCoboundary JR G phi) i = disc_ringJet2Zero C ∧
        univRingDot C (univRingCoboundary C G (fun v => (phi v).val)) iv = C.zero ∧
        univRingDot C (univRingCoboundary C G (fun v => (phi v).val)) i1 = C.zero ∧
        univRingDot C (univRingCoboundary C G (fun v => (phi v).val)) i2 = C.zero) := by
  let JR := disc_ringJet2CommRingCore C
  have h_div_comp : ∀ v : Fin V,
      (univRingDivergence JR G i v).val = univRingDivergence C G (fun e => (i e).val) v ∧
      (univRingDivergence JR G i v).d1 = univRingDivergence C G (fun e => (i e).d1) v ∧
      (univRingDivergence JR G i v).d2 = univRingDivergence C G (fun e => (i e).d2) v := by
    intro v
    unfold univRingDivergence
    have hdst := lift03_jet2_finSum_components C E
      (fun e => if (G.dst e).val = v.val then i e else disc_ringJet2Zero C)
    have hsrc := lift03_jet2_finSum_components C E
      (fun e => if (G.src e).val = v.val then i e else disc_ringJet2Zero C)
    have hd_v := lift03_finSum_congr C E (fun e => (lift03_jet2_ite_components C ((G.dst e).val = v.val) (i e)).1)
    have hd_1 := lift03_finSum_congr C E (fun e => (lift03_jet2_ite_components C ((G.dst e).val = v.val) (i e)).2.1)
    have hd_2 := lift03_finSum_congr C E (fun e => (lift03_jet2_ite_components C ((G.dst e).val = v.val) (i e)).2.2)
    have hs_v := lift03_finSum_congr C E (fun e => (lift03_jet2_ite_components C ((G.src e).val = v.val) (i e)).1)
    have hs_1 := lift03_finSum_congr C E (fun e => (lift03_jet2_ite_components C ((G.src e).val = v.val) (i e)).2.1)
    have hs_2 := lift03_finSum_congr C E (fun e => (lift03_jet2_ite_components C ((G.src e).val = v.val) (i e)).2.2)
    refine ⟨?_, ?_, ?_⟩
    · exact congr (congrArg C.sub (hdst.1.trans hd_v)) (hsrc.1.trans hs_v)
    · exact congr (congrArg C.sub (hdst.2.1.trans hd_1)) (hsrc.2.1.trans hs_1)
    · exact congr (congrArg C.sub (hdst.2.2.trans hd_2)) (hsrc.2.2.trans hs_2)
  have h_iff :
      (∀ v : Fin V, univRingDivergence JR G i v = disc_ringJet2Zero C) ↔
      ((∀ v : Fin V, univRingDivergence C G (fun e => (i e).val) v = C.zero) ∧
       (∀ v : Fin V, univRingDivergence C G (fun e => (i e).d1) v = C.zero) ∧
       (∀ v : Fin V, univRingDivergence C G (fun e => (i e).d2) v = C.zero)) := by
    constructor
    · intro h
      refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
      · rw [← (h_div_comp v).1, h v]; rfl
      · rw [← (h_div_comp v).2.1, h v]; rfl
      · rw [← (h_div_comp v).2.2, h v]; rfl
    · intro ⟨hv, h1, h2⟩ v
      have hc := h_div_comp v
      have ev : (univRingDivergence JR G i v).val = C.zero := by rw [hc.1, hv v]
      have e1 : (univRingDivergence JR G i v).d1 = C.zero := by rw [hc.2.1, h1 v]
      have e2 : (univRingDivergence JR G i v).d2 = C.zero := by rw [hc.2.2, h2 v]
      cases hdv : univRingDivergence JR G i v with
      | mk av a1 a2 =>
        rw [hdv] at ev e1 e2
        dsimp only at ev e1 e2
        rw [ev, e1, e2]
        rfl
  refine ⟨h_iff, ?_⟩
  intro h_kcl phi
  have h_comps := h_iff.mp h_kcl
  have h_orth := fun {S : Type u} (CS : m177_CommRingCore S) (j : Fin E → S)
      (hj : ∀ v : Fin V, univRingDivergence CS G j v = CS.zero) (p : Fin V → S) => by
    have ht := univ_ring_green_gauss_tellegen CS G p j
    have hz : univRingDot CS p (univRingDivergence CS G j) = CS.zero := by
      unfold univRingDot
      rw [lift03_finSum_congr CS V (fun v => by rw [hj v, lift03_cr_mul_zero]),
          lift03_finSum_zero]
    rw [hz, CS.add_zero] at ht
    exact ht
  exact ⟨h_orth JR i h_kcl phi,
         h_orth C (fun e => (i e).val) h_comps.1 (fun v => (phi v).val),
         h_orth C (fun e => (i e).d1) h_comps.2.1 (fun v => (phi v).val),
         h_orth C (fun e => (i e).d2) h_comps.2.2 (fun v => (phi v).val)⟩

-- ============================================================================
-- Section 5: Concrete GF5 / m186d_Jet2 GF5 Witnesses & Slice Grand Synthesis
-- ============================================================================

/-- Directed Wheatstone bridge graph `K_4 - e` (`CircuitGraph 4 5`). -/
def lift03_wheatstoneGraph : CircuitGraph 4 5 where
  src := fun e =>
    match e.val with
    | 0 => ⟨0, Nat.zero_lt_succ 3⟩
    | 1 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    | 2 => ⟨0, Nat.zero_lt_succ 3⟩
    | 3 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    | _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  dst := fun e =>
    match e.val with
    | 0 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    | 1 => ⟨3, Nat.lt_succ_self 3⟩
    | 2 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    | 3 => ⟨3, Nat.lt_succ_self 3⟩
    | _ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩

/-- Non-trivial Weil 2-jet circulating current on the Wheatstone bridge upper triangle
    `0 → 1 → 2 → 0` over `GF5[ε]/(ε³)` (`val = 1, d1 = 2, d2 = 3`). -/
def lift03_wheatstoneJet2Loop : Fin 5 → m186d_Jet2 GF5 :=
  fun e =>
    match e.val with
    | 0 => ⟨GF5.z1, GF5.z2, GF5.z3⟩
    | 4 => ⟨GF5.z1, GF5.z2, GF5.z3⟩
    | 2 => ⟨GF5.z4, GF5.z3, GF5.z2⟩
    | _ => ⟨GF5.z0, GF5.z0, GF5.z0⟩

/-- **Public Theorem 5 (`lift03_wheatstone_gf5_jet2_kcl_witness`)**:
    Concrete `GF5[ε]/(ε³)` Wheatstone bridge circulating-loop witness certifying exact
    3-component Weil 2-jet KCL (`val`, `d1`, `d2`) and Tellegen orthogonality on every
    node potential over `GF5`. -/
theorem lift03_wheatstone_gf5_jet2_kcl_witness :
    let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
    (∀ v : Fin 4,
      univRingDivergence J5 lift03_wheatstoneGraph lift03_wheatstoneJet2Loop v =
        disc_ringJet2Zero univGF5CommRingCore) ∧
    (∀ v : Fin 4,
      univRingDivergence univGF5CommRingCore lift03_wheatstoneGraph
        (fun e => (lift03_wheatstoneJet2Loop e).val) v = GF5.z0) ∧
    (∀ v : Fin 4,
      univRingDivergence univGF5CommRingCore lift03_wheatstoneGraph
        (fun e => (lift03_wheatstoneJet2Loop e).d1) v = GF5.z0) ∧
    (∀ v : Fin 4,
      univRingDivergence univGF5CommRingCore lift03_wheatstoneGraph
        (fun e => (lift03_wheatstoneJet2Loop e).d2) v = GF5.z0) ∧
    (∀ phi : Fin 4 → m186d_Jet2 GF5,
      univRingDot J5 (univRingCoboundary J5 lift03_wheatstoneGraph phi)
        lift03_wheatstoneJet2Loop = disc_ringJet2Zero univGF5CommRingCore) := by
  have hkcl : ∀ v : Fin 4,
      univRingDivergence (disc_ringJet2CommRingCore univGF5CommRingCore)
        lift03_wheatstoneGraph lift03_wheatstoneJet2Loop v =
          disc_ringJet2Zero univGF5CommRingCore := by
    intro v
    cases v with
    | mk val isLt =>
      cases val with
      | zero => rfl
      | succ val =>
        cases val with
        | zero => rfl
        | succ val =>
          cases val with
          | zero => rfl
          | succ val =>
            cases val with
            | zero => rfl
            | succ k =>
              exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ isLt)))))
  have ht := lift03_jet2_kcl_tellegen_three_component_iff
    univGF5CommRingCore lift03_wheatstoneGraph lift03_wheatstoneJet2Loop
  have hcomps := ht.1.mp hkcl
  exact ⟨hkcl, hcomps.1, hcomps.2.1, hcomps.2.2, fun phi => (ht.2 hkcl phi).1⟩

/-- **Public Theorem 6 (`lift03_slice_grand_synthesis`)**:
    Grand multi-carrier synthesis uniting `[NonOrderedField K]`, `GF5`, `m186d_Jet2 R`,
    `lift03_ComplexR (m186d_Jet2 K)`, and `m186d_Jet2 GF5` across finite sums,
    inner products, phasor Fubini, coboundary, KCL, and Tellegen duality. -/
theorem lift03_slice_grand_synthesis
    {K : Type u} [NonOrderedField K]
    {V E : Nat} (G : CircuitGraph V E)
    (n m : Nat) (x y : Fin n → K)
    (hC : Fin n → Fin m → lift03_ComplexR (m186d_Jet2 K))
    (iJ : Fin E → m186d_Jet2 K)
    (c : K) :
    let CK := univNoFToCommRingCore K
    let JK := disc_ringJet2CommRingCore CK
    (univRingDot CK x y = univRingDot CK y x) ∧
    (∀ e : Fin E, univRingCoboundary CK G (fun _ => c) e = CK.zero) ∧
    (lift03_finSumC JK n (fun i => lift03_finSumC JK m (fun j => hC i j)) =
      lift03_finSumC JK m (fun j => lift03_finSumC JK n (fun i => hC i j))) ∧
    ((∀ v : Fin V, univRingDivergence JK G iJ v = disc_ringJet2Zero CK) ↔
     ((∀ v : Fin V, univRingDivergence CK G (fun e => (iJ e).val) v = CK.zero) ∧
      (∀ v : Fin V, univRingDivergence CK G (fun e => (iJ e).d1) v = CK.zero) ∧
      (∀ v : Fin V, univRingDivergence CK G (fun e => (iJ e).d2) v = CK.zero))) ∧
    (∀ v : Fin 4,
      univRingDivergence (disc_ringJet2CommRingCore univGF5CommRingCore)
        lift03_wheatstoneGraph lift03_wheatstoneJet2Loop v =
          disc_ringJet2Zero univGF5CommRingCore) :=
  ⟨lift03_dot_comm (univNoFToCommRingCore K) x y,
   lift03_coboundary_const_zero (univNoFToCommRingCore K) G c,
   lift03_finSumC_comm (disc_ringJet2CommRingCore (univNoFToCommRingCore K)) n m hC,
   (lift03_jet2_kcl_tellegen_three_component_iff (univNoFToCommRingCore K) G iJ).1,
   lift03_wheatstone_gf5_jet2_kcl_witness.1⟩

-- ============================================================================
-- Zero-Axiom Verification Checks
-- ============================================================================

#print axioms AxiomaticCircuits.lift03_ring_finSum_and_dot_algebra
#print axioms AxiomaticCircuits.lift03_complex_phasor_fubini_and_field_hom_lift
#print axioms AxiomaticCircuits.lift03_emergent_kcl_and_tellegen_orthogonality
#print axioms AxiomaticCircuits.lift03_jet2_kcl_tellegen_three_component_iff
#print axioms AxiomaticCircuits.lift03_wheatstone_gf5_jet2_kcl_witness
#print axioms AxiomaticCircuits.lift03_slice_grand_synthesis

#print axioms AxiomaticCircuits.lift03_finSum_eq_def_zero
#print axioms AxiomaticCircuits.lift03_finSum_eq_def_succ
#print axioms AxiomaticCircuits.lift03_finSum_congr
#print axioms AxiomaticCircuits.lift03_finSum_zero
#print axioms AxiomaticCircuits.lift03_finSum_add
#print axioms AxiomaticCircuits.lift03_finSum_neg
#print axioms AxiomaticCircuits.lift03_finSum_sub
#print axioms AxiomaticCircuits.lift03_mul_finSum
#print axioms AxiomaticCircuits.lift03_finSum_comm
#print axioms AxiomaticCircuits.lift03_finSum3_congr
#print axioms AxiomaticCircuits.lift03_finSum3_zero
#print axioms AxiomaticCircuits.lift03_dot_comm
#print axioms AxiomaticCircuits.lift03_dot_zero_left
#print axioms AxiomaticCircuits.lift03_dot_zero_right
#print axioms AxiomaticCircuits.lift03_dot_sub_left
#print axioms AxiomaticCircuits.lift03_ofRing_inj
#print axioms AxiomaticCircuits.lift03_finSumC_re_im
#print axioms AxiomaticCircuits.lift03_finSumC_comm
#print axioms AxiomaticCircuits.lift03_coboundary_const_zero

/-- **Lift03 `[OrderedField F]` Specialization & Duality-Transfer Bridge**:
    Recovers Tellegen 2-branch inner-product orthogonality on `[OrderedField F]` via
    `lift_orderedFieldToCommRingCore F`, and simultaneously instantiates on `GF5`
    (char 5) and `ComplexExt F` (`i² = -1`). -/
theorem lift03_orderedField_bridge_and_duality_transfer
    (F : Type u) [OrderedField F]
    (v1 v2 i1 i2 : F) (h_kclF : i1 + i2 = OrderedField.zero) (h_kvlF : v1 = v2)
    (zv1 zv2 zi1 zi2 : ComplexExt F)
    (h_kclC : (univNoFToCommRingCore (ComplexExt F)).add zi1 zi2 =
      (univNoFToCommRingCore (ComplexExt F)).zero) (h_kvlC : zv1 = zv2)
    (g1 g2 j1 j2 : GF5)
    (h_kcl5 : univGF5CommRingCore.add j1 j2 = univGF5CommRingCore.zero) (h_kvl5 : g1 = g2) :
    let CF := lift_orderedFieldToCommRingCore F
    let CC := univNoFToCommRingCore (ComplexExt F)
    let C5 := univGF5CommRingCore
    (CF.add (CF.mul v1 i1) (CF.mul v2 i2) = CF.zero) ∧
    (C5.add (C5.mul g1 j1) (C5.mul g2 j2) = C5.zero) ∧
    (CC.add (CC.mul zv1 zi1) (CC.mul zv2 zi2) = CC.zero) :=
  ⟨lift01_tellegen_inner_product_orthogonality (lift_orderedFieldToCommRingCore F) v1 v2 i1 i2 h_kclF h_kvlF,
   lift01_tellegen_inner_product_orthogonality univGF5CommRingCore g1 g2 j1 j2 h_kcl5 h_kvl5,
   lift01_tellegen_inner_product_orthogonality (univNoFToCommRingCore (ComplexExt F)) zv1 zv2 zi1 zi2 h_kclC h_kvlC⟩

#print axioms AxiomaticCircuits.lift03_orderedField_bridge_and_duality_transfer

end AxiomaticCircuits
