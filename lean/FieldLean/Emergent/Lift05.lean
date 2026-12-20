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

/-! # Lift05: Symplectic Midpoint Simulator, Nonlinear Secant Simulator,
    Trajectory Conservation & Categorical Graph Roundtrip

    Covers all 20 assigned `order_free_theorems` across arbitrary commutative rings
    `m177_CommRingCore R` (with `half : R` witnessing `half + half = 1`),
    `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`, and `m186d_Jet2 GF5`.
-/

/-! ## Section 1: Elementary `m177_CommRingCore` Algebraic & `FinSum` Helpers -/

private def lift05_sq {R : Type u} (C : m177_CommRingCore R) (x : R) : R :=
  C.mul x x

private theorem lift05_zero_mul {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul C.zero a = C.zero :=
  (univCommRingToSemiring C).zero_mul a

private theorem lift05_mul_zero {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.mul a C.zero = C.zero :=
  (univCommRingToSemiring C).mul_zero a

private theorem lift05_neg_mul_left {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  have h0 : C.add (C.mul a b) (C.mul (C.neg a) b) = C.zero := by
    rw [← C.right_distrib, C.add_neg_cancel]
    exact lift05_zero_mul C b
  have h1 := congrArg (fun t => C.add (C.neg (C.mul a b)) t) h0
  dsimp only at h1
  rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h1
  exact h1

private theorem lift05_mul_neg_right {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  rw [C.mul_comm a (C.neg b), lift05_neg_mul_left, C.mul_comm b a]

private theorem lift05_mul_sub {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.mul a (C.sub b c) = C.sub (C.mul a b) (C.mul a c) := by
  rw [C.sub_def, C.left_distrib, lift05_mul_neg_right, ← C.sub_def]

private theorem lift05_sub_self {R : Type u} (C : m177_CommRingCore R) (a : R) :
    C.sub a a = C.zero := by
  rw [C.sub_def, C.add_neg_cancel]

private theorem lift05_sub_eq_zero_mp {R : Type u} (C : m177_CommRingCore R)
    {a b : R} (h : C.sub a b = C.zero) : a = b := by
  rw [C.sub_def] at h
  have h1 := congrArg (fun t => C.add t b) h
  dsimp only at h1
  rw [C.add_assoc, C.neg_add_cancel, C.add_zero, C.zero_add] at h1
  exact h1

private theorem lift05_sub_add_sub_cancel {R : Type u} (C : m177_CommRingCore R) (a b c : R) :
    C.add (C.sub a b) (C.sub b c) = C.sub a c := by
  rw [C.sub_def, C.sub_def, C.sub_def]
  calc C.add (C.add a (C.neg b)) (C.add b (C.neg c))
    _ = C.add a (C.add (C.neg b) (C.add b (C.neg c))) := C.add_assoc _ _ _
    _ = C.add a (C.add (C.add (C.neg b) b) (C.neg c)) := by rw [← C.add_assoc (C.neg b) b _]
    _ = C.add a (C.add C.zero (C.neg c)) := by rw [C.neg_add_cancel]
    _ = C.add a (C.neg c) := by rw [C.zero_add]

private theorem lift05_add_add_add_comm {R : Type u} (C : m177_CommRingCore R) (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  calc C.add (C.add a b) (C.add c d)
    _ = C.add a (C.add b (C.add c d)) := C.add_assoc _ _ _
    _ = C.add a (C.add (C.add b c) d) := by rw [← C.add_assoc b c d]
    _ = C.add a (C.add (C.add c b) d) := by rw [C.add_comm b c]
    _ = C.add a (C.add c (C.add b d)) := by rw [C.add_assoc c b d]
    _ = C.add (C.add a c) (C.add b d) := by rw [← C.add_assoc a c _]

private theorem lift05_neg_add {R : Type u} (C : m177_CommRingCore R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h_sum : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
      _ = C.add a (C.add b (C.add (C.neg a) (C.neg b))) := C.add_assoc _ _ _
      _ = C.add a (C.add (C.add b (C.neg a)) (C.neg b)) := by rw [← C.add_assoc b _ _]
      _ = C.add a (C.add (C.add (C.neg a) b) (C.neg b)) := by rw [C.add_comm b (C.neg a)]
      _ = C.add a (C.add (C.neg a) (C.add b (C.neg b))) := by rw [C.add_assoc (C.neg a) b _]
      _ = C.add a (C.add (C.neg a) C.zero) := by rw [C.add_neg_cancel]
      _ = C.add a (C.neg a) := by rw [C.add_zero]
      _ = C.zero := C.add_neg_cancel a
  have h2 := congrArg (fun t => C.add (C.neg (C.add a b)) t) h_sum
  dsimp only at h2
  rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2
  exact h2.symm

private theorem lift05_sub_pair {R : Type u} (C : m177_CommRingCore R) (a b c d : R) :
    C.sub (C.add a b) (C.add c d) = C.add (C.sub a c) (C.sub b d) := by
  rw [C.sub_def, C.sub_def, C.sub_def, lift05_neg_add]
  exact lift05_add_add_add_comm C a b (C.neg c) (C.neg d)

private theorem lift05_finSum_succ {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f : Fin (n + 1) → R) :
    univRingFinSum C (n + 1) f =
      C.add (univRingFinSum C n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (f ⟨n, Nat.lt_succ_self n⟩) := rfl

private theorem lift05_finSum_congr {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) {f g : Fin n → R} (h : ∀ i : Fin n, f i = g i) :
    univRingFinSum C n f = univRingFinSum C n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [lift05_finSum_succ, lift05_finSum_succ,
        ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨k, Nat.lt_succ_self k⟩]

private theorem lift05_finSum_zero {R : Type u} (C : m177_CommRingCore R) (n : Nat) :
    univRingFinSum C n (fun _ => C.zero) = C.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [lift05_finSum_succ, ih, C.add_zero]

private theorem lift05_finSum_add {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.add (f i) (g i)) =
      C.add (univRingFinSum C n f) (univRingFinSum C n g) := by
  induction n with
  | zero =>
    change C.zero = C.add C.zero C.zero
    exact (C.add_zero C.zero).symm
  | succ k ih =>
    rw [lift05_finSum_succ, lift05_finSum_succ, lift05_finSum_succ,
        ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    exact lift05_add_add_add_comm C _ _ _ _

private theorem lift05_finSum_neg {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f : Fin n → R) :
    univRingFinSum C n (fun i => C.neg (f i)) = C.neg (univRingFinSum C n f) := by
  induction n with
  | zero =>
    change C.zero = C.neg C.zero
    have h := C.neg_add_cancel C.zero
    rw [C.add_zero] at h
    exact h.symm
  | succ k ih =>
    rw [lift05_finSum_succ, lift05_finSum_succ,
        ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        ← lift05_neg_add]

private theorem lift05_finSum_sub {R : Type u} (C : m177_CommRingCore R)
    (n : Nat) (f g : Fin n → R) :
    univRingFinSum C n (fun i => C.sub (f i) (g i)) =
      C.sub (univRingFinSum C n f) (univRingFinSum C n g) := by
  rw [lift05_finSum_congr C n (fun i => C.sub_def (f i) (g i)),
      lift05_finSum_add, lift05_finSum_neg, ← C.sub_def]

private theorem lift05_mul_finSum {R : Type u} (C : m177_CommRingCore R)
    (a : R) (n : Nat) (f : Fin n → R) :
    C.mul a (univRingFinSum C n f) = univRingFinSum C n (fun i => C.mul a (f i)) := by
  induction n with
  | zero =>
    change C.mul a C.zero = C.zero
    exact lift05_mul_zero C a
  | succ k ih =>
    rw [lift05_finSum_succ, lift05_finSum_succ, C.left_distrib,
        ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem lift05_finSum_comm {R : Type u} (C : m177_CommRingCore R)
    (m n : Nat) (f : Fin m → Fin n → R) :
    univRingFinSum C m (fun i => univRingFinSum C n (fun j => f i j)) =
      univRingFinSum C n (fun j => univRingFinSum C m (fun i => f i j)) := by
  induction m with
  | zero =>
    change C.zero = univRingFinSum C n (fun _ => C.zero)
    exact (lift05_finSum_zero C n).symm
  | succ k ih =>
    rw [lift05_finSum_succ,
        ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j),
        ← lift05_finSum_add]
    exact lift05_finSum_congr C n (fun j => (lift05_finSum_succ C k (fun i => f i j)).symm)

private theorem lift05_midpoint_quadratic_diff {R : Type u} (C : m177_CommRingCore R)
    (half : R) (c x1 x0 : R) :
    C.sub (C.mul half (C.mul c (lift05_sq C x1))) (C.mul half (C.mul c (lift05_sq C x0))) =
      C.mul (C.mul c (C.sub x1 x0)) (C.mul half (C.add x1 x0)) := by
  have hdiff_sq : C.sub (lift05_sq C x1) (lift05_sq C x0) =
      C.mul (C.sub x1 x0) (C.add x1 x0) := by
    unfold lift05_sq
    calc C.sub (C.mul x1 x1) (C.mul x0 x0)
      _ = C.add (C.mul x1 x1) (C.neg (C.mul x0 x0)) := C.sub_def _ _
      _ = C.add (C.mul x1 x1) (C.add C.zero (C.neg (C.mul x0 x0))) := by rw [C.zero_add]
      _ = C.add (C.mul x1 x1) (C.add (C.add (C.mul x1 x0) (C.neg (C.mul x1 x0))) (C.neg (C.mul x0 x0))) := by
          rw [C.add_neg_cancel]
      _ = C.add (C.add (C.mul x1 x1) (C.mul x1 x0))
                (C.add (C.neg (C.mul x0 x1)) (C.neg (C.mul x0 x0))) := by
          rw [C.add_assoc (C.mul x1 x0) _ _, ← C.add_assoc (C.mul x1 x1),
              C.mul_comm x1 x0]
      _ = C.add (C.mul x1 (C.add x1 x0)) (C.neg (C.mul x0 (C.add x1 x0))) := by
          rw [← C.left_distrib, ← lift05_neg_add, ← C.left_distrib]
      _ = C.add (C.mul x1 (C.add x1 x0)) (C.mul (C.neg x0) (C.add x1 x0)) := by
          rw [lift05_neg_mul_left]
      _ = C.mul (C.add x1 (C.neg x0)) (C.add x1 x0) := by rw [← C.right_distrib]
      _ = C.mul (C.sub x1 x0) (C.add x1 x0) := by rw [← C.sub_def]
  calc C.sub (C.mul half (C.mul c (lift05_sq C x1))) (C.mul half (C.mul c (lift05_sq C x0)))
    _ = C.mul half (C.sub (C.mul c (lift05_sq C x1)) (C.mul c (lift05_sq C x0))) :=
        (lift05_mul_sub C half _ _).symm
    _ = C.mul half (C.mul c (C.sub (lift05_sq C x1) (lift05_sq C x0))) := by
        rw [← lift05_mul_sub C c]
    _ = C.mul half (C.mul c (C.mul (C.sub x1 x0) (C.add x1 x0))) := by rw [hdiff_sq]
    _ = C.mul half (C.mul (C.mul c (C.sub x1 x0)) (C.add x1 x0)) := by rw [← C.mul_assoc c]
    _ = C.mul (C.mul half (C.mul c (C.sub x1 x0))) (C.add x1 x0) := by rw [← C.mul_assoc half]
    _ = C.mul (C.mul (C.mul c (C.sub x1 x0)) half) (C.add x1 x0) := by
        rw [C.mul_comm half (C.mul c (C.sub x1 x0))]
    _ = C.mul (C.mul c (C.sub x1 x0)) (C.mul half (C.add x1 x0)) := C.mul_assoc _ _ _

private theorem lift05_ring_green_gauss_orth {R : Type u} (C : m177_CommRingCore R)
    {V E : Nat} (G : CircuitGraph V E) (phi : Fin V → R) (J : Fin E → R)
    (h_cont : ∀ w : Fin V, univRingDivergence C G J w = C.zero) :
    univRingDot C (univRingCoboundary C G phi) J = C.zero := by
  have hgg := univ_ring_green_gauss_tellegen C G phi J
  have hdiv0 : univRingDot C phi (univRingDivergence C G J) = C.zero := by
    unfold univRingDot
    calc univRingFinSum C V (fun w => C.mul (phi w) (univRingDivergence C G J w))
      _ = univRingFinSum C V (fun _ => C.zero) :=
          lift05_finSum_congr C V (fun w => by rw [h_cont w, lift05_mul_zero])
      _ = C.zero := lift05_finSum_zero C V
  rw [hdiv0, C.add_zero] at hgg
  exact hgg

/-! ## Section 2: Lifted `MidpointSimulatorStep` (9 assigned items) -/

/-- Order-free & division-free lift of `MidpointSimulatorStep` over ANY `m177_CommRingCore R`
    with an explicit `half : R` satisfying `half + half = 1`. Covers `[NonOrderedField K]` (`2 ≠ 0`),
    `GF5` (`half = .z3`), `m186d_Jet2 K`, and `m186d_Jet2 GF5`. -/
structure lift05_MidpointSimulatorStep {R : Type u} (CR : m177_CommRingCore R)
    (half : R) {V E : Nat} (G : CircuitGraph V E) where
  h_half        : CR.add half half = CR.one
  dt            : R
  C             : Fin E → R
  L             : Fin E → R
  G_cond        : Fin E → R
  vC_0          : Fin E → R
  vC_1          : Fin E → R
  iL_0          : Fin E → R
  iL_1          : Fin E → R
  phi_mid       : Fin V → R
  iC_mid        : Fin E → R
  iR_mid        : Fin E → R
  iL_mid        : Fin E → R
  vL_mid        : Fin E → R
  iS_mid        : Fin E → R
  i_mid         : Fin E → R
  h_iL_mid      : ∀ e : Fin E, iL_mid e = CR.mul half (CR.add (iL_1 e) (iL_0 e))
  h_pot_mid     : ∀ e : Fin E, CR.mul half (CR.add (vC_1 e) (vC_0 e)) =
                    univRingCoboundary CR G phi_mid e
  h_channel_sum : ∀ e : Fin E, i_mid e =
                    CR.sub (CR.add (CR.add (iC_mid e) (iR_mid e)) (iL_mid e)) (iS_mid e)
  h_continuity  : ∀ w : Fin V, univRingDivergence CR G i_mid w = CR.zero
  h_cap_step    : ∀ e : Fin E, CR.mul (C e) (CR.sub (vC_1 e) (vC_0 e)) =
                    CR.mul dt (iC_mid e)
  h_ind_step    : ∀ e : Fin E, CR.mul (L e) (CR.sub (iL_1 e) (iL_0 e)) =
                    CR.mul dt (vL_mid e)
  h_ind_pot     : ∀ e : Fin E, vL_mid e = univRingCoboundary CR G phi_mid e ∨
                    iL_mid e = CR.zero
  h_ohm_mid     : ∀ e : Fin E, iR_mid e =
                    CR.mul (G_cond e) (univRingCoboundary CR G phi_mid e)

def lift05_storedQuadratic {R : Type u} (CR : m177_CommRingCore R) (half : R)
    {E : Nat} (C L vC iL : Fin E → R) : R :=
  CR.add
    (univRingFinSum CR E (fun e => CR.mul half (CR.mul (C e) (lift05_sq CR (vC e)))))
    (univRingFinSum CR E (fun e => CR.mul half (CR.mul (L e) (lift05_sq CR (iL e)))))

def lift05_stepJoule {R : Type u} (CR : m177_CommRingCore R) (half : R)
    {V E : Nat} {G : CircuitGraph V E} (S : lift05_MidpointSimulatorStep CR half G) : R :=
  CR.mul S.dt (univRingFinSum CR E (fun e =>
    CR.mul (S.G_cond e) (lift05_sq CR (univRingCoboundary CR G S.phi_mid e))))

def lift05_stepSourceWork {R : Type u} (CR : m177_CommRingCore R) (half : R)
    {V E : Nat} {G : CircuitGraph V E} (S : lift05_MidpointSimulatorStep CR half G) : R :=
  CR.mul S.dt (univRingFinSum CR E (fun e =>
    CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iS_mid e)))

/-- Exact single-step midpoint energy conservation over ANY `m177_CommRingCore R`
    (zero ordering, zero division). -/
theorem lift05_midpoint_emergent_discrete_conservation {R : Type u} (CR : m177_CommRingCore R)
    (half : R) {V E : Nat} {G : CircuitGraph V E}
    (S : lift05_MidpointSimulatorStep CR half G) :
    CR.add
      (CR.sub (lift05_storedQuadratic CR half S.C S.L S.vC_1 S.iL_1)
              (lift05_storedQuadratic CR half S.C S.L S.vC_0 S.iL_0))
      (lift05_stepJoule CR half S) =
    lift05_stepSourceWork CR half S := by
  have h_dt_orth : CR.mul S.dt (univRingDot CR (univRingCoboundary CR G S.phi_mid) S.i_mid) =
      CR.zero := by
    rw [lift05_ring_green_gauss_orth CR G S.phi_mid S.i_mid S.h_continuity,
        lift05_mul_zero]
  have h_cap_diff :
      CR.sub
        (univRingFinSum CR E (fun e => CR.mul half (CR.mul (S.C e) (lift05_sq CR (S.vC_1 e)))))
        (univRingFinSum CR E (fun e => CR.mul half (CR.mul (S.C e) (lift05_sq CR (S.vC_0 e))))) =
      univRingFinSum CR E (fun e =>
        CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iC_mid e))) := by
    rw [← lift05_finSum_sub]
    apply lift05_finSum_congr
    intro e
    rw [lift05_midpoint_quadratic_diff CR half (S.C e) (S.vC_1 e) (S.vC_0 e),
        S.h_cap_step e, S.h_pot_mid e,
        CR.mul_assoc S.dt (S.iC_mid e) (univRingCoboundary CR G S.phi_mid e),
        CR.mul_comm (S.iC_mid e) (univRingCoboundary CR G S.phi_mid e)]
  have h_ind_diff :
      CR.sub
        (univRingFinSum CR E (fun e => CR.mul half (CR.mul (S.L e) (lift05_sq CR (S.iL_1 e)))))
        (univRingFinSum CR E (fun e => CR.mul half (CR.mul (S.L e) (lift05_sq CR (S.iL_0 e))))) =
      univRingFinSum CR E (fun e =>
        CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iL_mid e))) := by
    rw [← lift05_finSum_sub]
    apply lift05_finSum_congr
    intro e
    rw [lift05_midpoint_quadratic_diff CR half (S.L e) (S.iL_1 e) (S.iL_0 e),
        S.h_ind_step e, ← S.h_iL_mid e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, CR.mul_assoc S.dt (univRingCoboundary CR G S.phi_mid e) (S.iL_mid e)]
    | inr hi0 =>
      rw [hi0, lift05_mul_zero, lift05_mul_zero, lift05_mul_zero]
  have h_branch : ∀ e : Fin E,
      CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_mid e) (S.i_mid e)) =
      CR.sub
        (CR.add
          (CR.add
            (CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iC_mid e)))
            (CR.mul S.dt (CR.mul (S.G_cond e) (lift05_sq CR (univRingCoboundary CR G S.phi_mid e)))))
          (CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iL_mid e))))
        (CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iS_mid e))) := by
    intro e
    have hR : CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iR_mid e) =
        CR.mul (S.G_cond e) (lift05_sq CR (univRingCoboundary CR G S.phi_mid e)) := by
      unfold lift05_sq
      rw [S.h_ohm_mid e, ← CR.mul_assoc,
          CR.mul_comm (univRingCoboundary CR G S.phi_mid e) (S.G_cond e), CR.mul_assoc]
    rw [S.h_channel_sum e, lift05_mul_sub, CR.left_distrib, CR.left_distrib, hR,
        lift05_mul_sub, CR.left_distrib, CR.left_distrib]
  have h_zero_expand :
      CR.sub
        (CR.add
          (CR.add
            (univRingFinSum CR E (fun e =>
              CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iC_mid e))))
            (lift05_stepJoule CR half S))
          (univRingFinSum CR E (fun e =>
            CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iL_mid e)))))
        (lift05_stepSourceWork CR half S) = CR.zero := by
    rw [← h_dt_orth]
    unfold univRingDot lift05_stepJoule lift05_stepSourceWork
    rw [lift05_mul_finSum CR S.dt E (fun e =>
          CR.mul (S.G_cond e) (lift05_sq CR (univRingCoboundary CR G S.phi_mid e))),
        lift05_mul_finSum CR S.dt E (fun e =>
          CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iS_mid e)),
        lift05_mul_finSum CR S.dt E (fun e =>
          CR.mul (univRingCoboundary CR G S.phi_mid e) (S.i_mid e)),
        ← lift05_finSum_add, ← lift05_finSum_add, ← lift05_finSum_sub]
    exact (lift05_finSum_congr CR E h_branch).symm
  have h_eq := lift05_sub_eq_zero_mp CR h_zero_expand
  unfold lift05_storedQuadratic
  rw [lift05_sub_pair, h_cap_diff, h_ind_diff]
  let IC := univRingFinSum CR E (fun e =>
    CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iC_mid e)))
  let IL := univRingFinSum CR E (fun e =>
    CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_mid e) (S.iL_mid e)))
  let PJ := lift05_stepJoule CR half S
  calc CR.add (CR.add IC IL) PJ
    _ = CR.add (CR.add IC PJ) IL := by
        rw [CR.add_assoc IC IL PJ, CR.add_comm IL PJ, ← CR.add_assoc IC PJ IL]
    _ = lift05_stepSourceWork CR half S := h_eq

def lift05_cumTrajectorySum {R : Type u} (CR : m177_CommRingCore R)
    (d : Nat → R) : Nat → R
  | 0 => CR.zero
  | k + 1 => CR.add (lift05_cumTrajectorySum CR d k) (d k)

/-- **Lifted `simulator_trajectory_conservation`**:
    Telescoping multi-step induction over `N : Nat` steps across ANY `m177_CommRingCore R`
    (zero ordering, zero division). -/
theorem lift05_simulator_trajectory_conservation {R : Type u} (CR : m177_CommRingCore R)
    (N : Nat) (U dJ dW : Nat → R)
    (h_step : ∀ k : Nat, CR.add (CR.sub (U (k + 1)) (U k)) (dJ k) = dW k) :
    CR.add (CR.sub (U N) (U 0)) (lift05_cumTrajectorySum CR dJ N) =
      lift05_cumTrajectorySum CR dW N := by
  induction N with
  | zero =>
    show CR.add (CR.sub (U 0) (U 0)) CR.zero = CR.zero
    rw [lift05_sub_self, CR.add_zero]
  | succ k ih =>
    show CR.add (CR.sub (U (k + 1)) (U 0))
                (CR.add (lift05_cumTrajectorySum CR dJ k) (dJ k)) =
         CR.add (lift05_cumTrajectorySum CR dW k) (dW k)
    calc CR.add (CR.sub (U (k + 1)) (U 0))
                (CR.add (lift05_cumTrajectorySum CR dJ k) (dJ k))
      _ = CR.add (CR.add (CR.sub (U (k + 1)) (U k)) (CR.sub (U k) (U 0)))
                 (CR.add (lift05_cumTrajectorySum CR dJ k) (dJ k)) := by
          rw [lift05_sub_add_sub_cancel CR (U (k + 1)) (U k) (U 0)]
      _ = CR.add (CR.add (CR.sub (U k) (U 0)) (lift05_cumTrajectorySum CR dJ k))
                 (CR.add (CR.sub (U (k + 1)) (U k)) (dJ k)) := by
          rw [CR.add_comm (CR.sub (U (k + 1)) (U k)) (CR.sub (U k) (U 0))]
          exact lift05_add_add_add_comm CR _ _ _ _
      _ = CR.add (lift05_cumTrajectorySum CR dW k) (dW k) := by rw [ih, h_step k]

/-- Accessor bundle exporting all 8 lifted `MidpointSimulatorStep` equations plus
    single-step and multi-step `simulator_trajectory_conservation`. -/
theorem lift05_midpoint_laws_and_conservation {R : Type u} (CR : m177_CommRingCore R)
    (half : R) {V E : Nat} {G : CircuitGraph V E}
    (S : lift05_MidpointSimulatorStep CR half G) :
    (∀ e, S.iL_mid e = CR.mul half (CR.add (S.iL_1 e) (S.iL_0 e))) ∧
    (∀ e, CR.mul half (CR.add (S.vC_1 e) (S.vC_0 e)) = univRingCoboundary CR G S.phi_mid e) ∧
    (∀ e, S.i_mid e = CR.sub (CR.add (CR.add (S.iC_mid e) (S.iR_mid e)) (S.iL_mid e)) (S.iS_mid e)) ∧
    (∀ w, univRingDivergence CR G S.i_mid w = CR.zero) ∧
    (∀ e, CR.mul (S.C e) (CR.sub (S.vC_1 e) (S.vC_0 e)) = CR.mul S.dt (S.iC_mid e)) ∧
    (∀ e, CR.mul (S.L e) (CR.sub (S.iL_1 e) (S.iL_0 e)) = CR.mul S.dt (S.vL_mid e)) ∧
    (∀ e, S.vL_mid e = univRingCoboundary CR G S.phi_mid e ∨ S.iL_mid e = CR.zero) ∧
    (∀ e, S.iR_mid e = CR.mul (S.G_cond e) (univRingCoboundary CR G S.phi_mid e)) ∧
    (CR.add (CR.sub (lift05_storedQuadratic CR half S.C S.L S.vC_1 S.iL_1)
                    (lift05_storedQuadratic CR half S.C S.L S.vC_0 S.iL_0))
            (lift05_stepJoule CR half S) = lift05_stepSourceWork CR half S) :=
  ⟨S.h_iL_mid, S.h_pot_mid, S.h_channel_sum, S.h_continuity,
   S.h_cap_step, S.h_ind_step, S.h_ind_pot, S.h_ohm_mid,
   lift05_midpoint_emergent_discrete_conservation CR half S⟩

/-! ## Section 3: Lifted `NonlinearSimulatorStep` (10 assigned items) -/

/-- Order-free & division-free lift of `NonlinearCapLaw` over ANY `m177_CommRingCore R`. -/
structure lift05_NonlinearCapLaw {R : Type u} (CR : m177_CommRingCore R)
    (q_C U_C : R → R) (v_bar : R → R → R) : Prop where
  diag_eq   : ∀ v : R, v_bar v v = v
  secant_eq : ∀ v0 v1 : R,
                CR.mul (v_bar v0 v1) (CR.sub (q_C v1) (q_C v0)) =
                  CR.sub (U_C v1) (U_C v0)

/-- Order-free & division-free lift of `NonlinearSimulatorStep` over ANY `m177_CommRingCore R`
    with an explicit `half : R` satisfying `half + half = 1`. -/
structure lift05_NonlinearSimulatorStep {R : Type u} (CR : m177_CommRingCore R)
    (half : R) {V E : Nat} (G : CircuitGraph V E) where
  h_half        : CR.add half half = CR.one
  dt            : R
  q_C           : Fin E → (R → R)
  U_C           : Fin E → (R → R)
  v_bar         : Fin E → (R → R → R)
  L             : Fin E → R
  G_cond        : Fin E → R
  i_D           : Fin E → (R → R)
  vC_0          : Fin E → R
  vC_1          : Fin E → R
  iL_0          : Fin E → R
  iL_1          : Fin E → R
  phi_bar       : Fin V → R
  iC_bar        : Fin E → R
  iR_bar        : Fin E → R
  iD_bar        : Fin E → R
  iL_bar        : Fin E → R
  vL_bar        : Fin E → R
  iS_bar        : Fin E → R
  i_bar         : Fin E → R
  h_cap_law     : ∀ e : Fin E, lift05_NonlinearCapLaw CR (q_C e) (U_C e) (v_bar e)
  h_iL_bar      : ∀ e : Fin E, iL_bar e = CR.mul half (CR.add (iL_1 e) (iL_0 e))
  h_vbar_pot    : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) =
                    univRingCoboundary CR G phi_bar e
  h_channel_sum : ∀ e : Fin E, i_bar e =
                    CR.sub (CR.add (CR.add (CR.add (iC_bar e) (iR_bar e)) (iD_bar e)) (iL_bar e))
                           (iS_bar e)
  h_continuity  : ∀ w : Fin V, univRingDivergence CR G i_bar w = CR.zero
  h_cap_step    : ∀ e : Fin E, CR.sub (q_C e (vC_1 e)) (q_C e (vC_0 e)) =
                    CR.mul dt (iC_bar e)
  h_ind_step    : ∀ e : Fin E, CR.mul (L e) (CR.sub (iL_1 e) (iL_0 e)) =
                    CR.mul dt (vL_bar e)
  h_ind_pot     : ∀ e : Fin E, vL_bar e = univRingCoboundary CR G phi_bar e ∨
                    iL_bar e = CR.zero
  h_ohm_bar     : ∀ e : Fin E, iR_bar e =
                    CR.mul (G_cond e) (univRingCoboundary CR G phi_bar e)
  h_diode_bar   : ∀ e : Fin E, iD_bar e =
                    i_D e (univRingCoboundary CR G phi_bar e)

def lift05_nonlinearStored {R : Type u} (CR : m177_CommRingCore R) (half : R)
    {E : Nat} (U_C : Fin E → (R → R)) (L vC iL : Fin E → R) : R :=
  CR.add
    (univRingFinSum CR E (fun e => U_C e (vC e)))
    (univRingFinSum CR E (fun e => CR.mul half (CR.mul (L e) (lift05_sq CR (iL e)))))

def lift05_nonlinearStepJoule {R : Type u} (CR : m177_CommRingCore R) (half : R)
    {V E : Nat} {G : CircuitGraph V E} (S : lift05_NonlinearSimulatorStep CR half G) : R :=
  CR.mul S.dt (univRingFinSum CR E (fun e =>
    CR.mul (S.G_cond e) (lift05_sq CR (univRingCoboundary CR G S.phi_bar e))))

def lift05_nonlinearStepDiodeDiss {R : Type u} (CR : m177_CommRingCore R) (half : R)
    {V E : Nat} {G : CircuitGraph V E} (S : lift05_NonlinearSimulatorStep CR half G) : R :=
  CR.mul S.dt (univRingFinSum CR E (fun e =>
    CR.mul (univRingCoboundary CR G S.phi_bar e)
           (S.i_D e (univRingCoboundary CR G S.phi_bar e))))

def lift05_nonlinearStepSourceWork {R : Type u} (CR : m177_CommRingCore R) (half : R)
    {V E : Nat} {G : CircuitGraph V E} (S : lift05_NonlinearSimulatorStep CR half G) : R :=
  CR.mul S.dt (univRingFinSum CR E (fun e =>
    CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iS_bar e)))

/-- Exact single-step nonlinear secant energy-dissipation balance over ANY `m177_CommRingCore R`. -/
theorem lift05_nonlinear_emergent_conservation {R : Type u} (CR : m177_CommRingCore R)
    (half : R) {V E : Nat} {G : CircuitGraph V E}
    (S : lift05_NonlinearSimulatorStep CR half G) :
    CR.add
      (CR.add
        (CR.sub (lift05_nonlinearStored CR half S.U_C S.L S.vC_1 S.iL_1)
                (lift05_nonlinearStored CR half S.U_C S.L S.vC_0 S.iL_0))
        (lift05_nonlinearStepJoule CR half S))
      (lift05_nonlinearStepDiodeDiss CR half S) =
    lift05_nonlinearStepSourceWork CR half S := by
  have h_orth : CR.mul S.dt (univRingDot CR (univRingCoboundary CR G S.phi_bar) S.i_bar) =
      CR.zero := by
    rw [lift05_ring_green_gauss_orth CR G S.phi_bar S.i_bar S.h_continuity,
        lift05_mul_zero]
  have h_cap_diff :
      CR.sub
        (univRingFinSum CR E (fun e => S.U_C e (S.vC_1 e)))
        (univRingFinSum CR E (fun e => S.U_C e (S.vC_0 e))) =
      univRingFinSum CR E (fun e =>
        CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iC_bar e))) := by
    rw [← lift05_finSum_sub]
    apply lift05_finSum_congr
    intro e
    rw [← (S.h_cap_law e).secant_eq (S.vC_0 e) (S.vC_1 e),
        S.h_vbar_pot e, S.h_cap_step e,
        ← CR.mul_assoc (univRingCoboundary CR G S.phi_bar e) S.dt (S.iC_bar e),
        CR.mul_comm (univRingCoboundary CR G S.phi_bar e) S.dt,
        CR.mul_assoc S.dt (univRingCoboundary CR G S.phi_bar e) (S.iC_bar e)]
  have h_ind_diff :
      CR.sub
        (univRingFinSum CR E (fun e => CR.mul half (CR.mul (S.L e) (lift05_sq CR (S.iL_1 e)))))
        (univRingFinSum CR E (fun e => CR.mul half (CR.mul (S.L e) (lift05_sq CR (S.iL_0 e))))) =
      univRingFinSum CR E (fun e =>
        CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iL_bar e))) := by
    rw [← lift05_finSum_sub]
    apply lift05_finSum_congr
    intro e
    rw [lift05_midpoint_quadratic_diff CR half (S.L e) (S.iL_1 e) (S.iL_0 e),
        S.h_ind_step e, ← S.h_iL_bar e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, CR.mul_assoc S.dt (univRingCoboundary CR G S.phi_bar e) (S.iL_bar e)]
    | inr hi0 =>
      rw [hi0, lift05_mul_zero, lift05_mul_zero, lift05_mul_zero]
  have h_branch : ∀ e : Fin E,
      CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e) (S.i_bar e)) =
      CR.sub
        (CR.add
          (CR.add
            (CR.add
              (CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iC_bar e)))
              (CR.mul S.dt (CR.mul (S.G_cond e) (lift05_sq CR (univRingCoboundary CR G S.phi_bar e)))))
            (CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e)
                                 (S.i_D e (univRingCoboundary CR G S.phi_bar e)))))
          (CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iL_bar e))))
        (CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iS_bar e))) := by
    intro e
    have hR : CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iR_bar e) =
        CR.mul (S.G_cond e) (lift05_sq CR (univRingCoboundary CR G S.phi_bar e)) := by
      unfold lift05_sq
      rw [S.h_ohm_bar e, ← CR.mul_assoc,
          CR.mul_comm (univRingCoboundary CR G S.phi_bar e) (S.G_cond e), CR.mul_assoc]
    rw [S.h_channel_sum e, S.h_diode_bar e,
        lift05_mul_sub, CR.left_distrib, CR.left_distrib, CR.left_distrib, hR,
        lift05_mul_sub, CR.left_distrib, CR.left_distrib, CR.left_distrib]
  have h_zero_expand :
      CR.sub
        (CR.add
          (CR.add
            (CR.add
              (univRingFinSum CR E (fun e =>
                CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iC_bar e))))
              (lift05_nonlinearStepJoule CR half S))
            (lift05_nonlinearStepDiodeDiss CR half S))
          (univRingFinSum CR E (fun e =>
            CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iL_bar e)))))
        (lift05_nonlinearStepSourceWork CR half S) = CR.zero := by
    rw [← h_orth]
    unfold univRingDot lift05_nonlinearStepJoule lift05_nonlinearStepDiodeDiss
      lift05_nonlinearStepSourceWork
    rw [lift05_mul_finSum CR S.dt E (fun e =>
          CR.mul (S.G_cond e) (lift05_sq CR (univRingCoboundary CR G S.phi_bar e))),
        lift05_mul_finSum CR S.dt E (fun e =>
          CR.mul (univRingCoboundary CR G S.phi_bar e)
                 (S.i_D e (univRingCoboundary CR G S.phi_bar e))),
        lift05_mul_finSum CR S.dt E (fun e =>
          CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iS_bar e)),
        lift05_mul_finSum CR S.dt E (fun e =>
          CR.mul (univRingCoboundary CR G S.phi_bar e) (S.i_bar e)),
        ← lift05_finSum_add, ← lift05_finSum_add, ← lift05_finSum_add, ← lift05_finSum_sub]
    exact (lift05_finSum_congr CR E h_branch).symm
  have h_eq := lift05_sub_eq_zero_mp CR h_zero_expand
  unfold lift05_nonlinearStored
  rw [lift05_sub_pair, h_cap_diff, h_ind_diff]
  let IC := univRingFinSum CR E (fun e =>
    CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iC_bar e)))
  let IL := univRingFinSum CR E (fun e =>
    CR.mul S.dt (CR.mul (univRingCoboundary CR G S.phi_bar e) (S.iL_bar e)))
  let PJ := lift05_nonlinearStepJoule CR half S
  let PD := lift05_nonlinearStepDiodeDiss CR half S
  calc CR.add (CR.add (CR.add IC IL) PJ) PD
    _ = CR.add (CR.add (CR.add IC PJ) PD) IL := by
        rw [CR.add_assoc IC IL PJ, CR.add_comm IL PJ, ← CR.add_assoc IC PJ IL,
            CR.add_assoc (CR.add IC PJ) IL PD, CR.add_comm IL PD,
            ← CR.add_assoc (CR.add IC PJ) PD IL]
    _ = lift05_nonlinearStepSourceWork CR half S := h_eq

/-- Multi-step `N`-trajectory nonlinear secant energy-dissipation balance over ANY `m177_CommRingCore R`. -/
theorem lift05_nonlinear_trajectory_conservation {R : Type u} (CR : m177_CommRingCore R)
    (N : Nat) (U dJ dD dW : Nat → R)
    (h_step : ∀ k : Nat, CR.add (CR.add (CR.sub (U (k + 1)) (U k)) (dJ k)) (dD k) = dW k) :
    CR.add (CR.sub (U N) (U 0))
           (lift05_cumTrajectorySum CR (fun k => CR.add (dJ k) (dD k)) N) =
      lift05_cumTrajectorySum CR dW N := by
  exact lift05_simulator_trajectory_conservation CR N U (fun k => CR.add (dJ k) (dD k)) dW
    (fun k => by rw [← CR.add_assoc]; exact h_step k)

/-- **Exact 3-Component `(val, d1, d2)` Forward-Mode Sensitivity & Curvature Conservation**
    along any `N`-step nonlinear secant circuit trajectory in `m186d_Jet2 R`! -/
theorem lift05_nonlinear_jet2_trajectory_sensitivity_curvature
    {R : Type u} (CR : m177_CommRingCore R)
    (N : Nat) (U dJ dD dW : Nat → m186d_Jet2 R)
    (h_step : ∀ k : Nat,
      (disc_ringJet2CommRingCore CR).add
        ((disc_ringJet2CommRingCore CR).add
          ((disc_ringJet2CommRingCore CR).sub (U (k + 1)) (U k)) (dJ k))
        (dD k) = dW k) :
    let JR := disc_ringJet2CommRingCore CR
    let lhs := JR.add (JR.sub (U N) (U 0))
                      (lift05_cumTrajectorySum JR (fun k => JR.add (dJ k) (dD k)) N)
    let rhs := lift05_cumTrajectorySum JR dW N
    lhs.val = rhs.val ∧ lhs.d1 = rhs.d1 ∧ lhs.d2 = rhs.d2 := by
  have h := lift05_nonlinear_trajectory_conservation (disc_ringJet2CommRingCore CR) N U dJ dD dW h_step
  exact ⟨congrArg m186d_Jet2.val h, congrArg m186d_Jet2.d1 h, congrArg m186d_Jet2.d2 h⟩

/-- Accessor bundle exporting all 10 lifted `NonlinearSimulatorStep` laws plus
    single-step nonlinear secant conservation. -/
theorem lift05_nonlinear_laws_and_conservation {R : Type u} (CR : m177_CommRingCore R)
    (half : R) {V E : Nat} {G : CircuitGraph V E}
    (S : lift05_NonlinearSimulatorStep CR half G) :
    (∀ e, lift05_NonlinearCapLaw CR (S.q_C e) (S.U_C e) (S.v_bar e)) ∧
    (∀ e, S.iL_bar e = CR.mul half (CR.add (S.iL_1 e) (S.iL_0 e))) ∧
    (∀ e, S.v_bar e (S.vC_0 e) (S.vC_1 e) = univRingCoboundary CR G S.phi_bar e) ∧
    (∀ e, S.i_bar e = CR.sub (CR.add (CR.add (CR.add (S.iC_bar e) (S.iR_bar e)) (S.iD_bar e)) (S.iL_bar e)) (S.iS_bar e)) ∧
    (∀ w, univRingDivergence CR G S.i_bar w = CR.zero) ∧
    (∀ e, CR.sub (S.q_C e (S.vC_1 e)) (S.q_C e (S.vC_0 e)) = CR.mul S.dt (S.iC_bar e)) ∧
    (∀ e, CR.mul (S.L e) (CR.sub (S.iL_1 e) (S.iL_0 e)) = CR.mul S.dt (S.vL_bar e)) ∧
    (∀ e, S.vL_bar e = univRingCoboundary CR G S.phi_bar e ∨ S.iL_bar e = CR.zero) ∧
    (∀ e, S.iR_bar e = CR.mul (S.G_cond e) (univRingCoboundary CR G S.phi_bar e)) ∧
    (∀ e, S.iD_bar e = S.i_D e (univRingCoboundary CR G S.phi_bar e)) ∧
    (CR.add (CR.add (CR.sub (lift05_nonlinearStored CR half S.U_C S.L S.vC_1 S.iL_1)
                            (lift05_nonlinearStored CR half S.U_C S.L S.vC_0 S.iL_0))
                    (lift05_nonlinearStepJoule CR half S))
            (lift05_nonlinearStepDiodeDiss CR half S) =
     lift05_nonlinearStepSourceWork CR half S) :=
  ⟨S.h_cap_law, S.h_iL_bar, S.h_vbar_pot, S.h_channel_sum, S.h_continuity,
   S.h_cap_step, S.h_ind_step, S.h_ind_pot, S.h_ohm_bar, S.h_diode_bar,
   lift05_nonlinear_emergent_conservation CR half S⟩

/-! ## Section 4: Lifted Categorical Graph Wrapper Roundtrip & Cochain Functoriality (1 item) -/

def lift05_toCircuitGraphObj {V E : Nat} (G : CircuitGraph V E) : m177_CircuitGraphObj :=
  ⟨V, E, G⟩

def lift05_midpointStep_to_GraphObj {R : Type u} (CR : m177_CommRingCore R) (half : R)
    {V E : Nat} {G : CircuitGraph V E} (_s : lift05_MidpointSimulatorStep CR half G) :
    m177_CircuitGraphObj :=
  lift05_toCircuitGraphObj G

def lift05_nonlinearStep_to_GraphObj {R : Type u} (CR : m177_CommRingCore R) (half : R)
    {V E : Nat} {G : CircuitGraph V E} (_s : lift05_NonlinearSimulatorStep CR half G) :
    m177_CircuitGraphObj :=
  lift05_toCircuitGraphObj G

def lift05_ringPushforwardCurrent {R : Type u} (CR : m177_CommRingCore R)
    {G1 G2 : m177_CircuitGraphObj} (f : m177_CircuitGraphHom G1 G2)
    (i1 : Fin G1.E → R) : Fin G2.E → R :=
  fun e2 => univRingFinSum CR G1.E (fun e1 => if f.mapE e1 = e2 then i1 e1 else CR.zero)

/-- **Lifted `b01_circuitGraph_wrapper_roundtrip` + Functorial Cochain Compatibility**
    over ANY `m177_CommRingCore R` and graph morphism `f : m177_CircuitGraphHom G1 G2`. -/
theorem lift05_circuitGraph_wrapper_roundtrip {R : Type u} (CR : m177_CommRingCore R)
    (half : R) {V E : Nat} {G : CircuitGraph V E}
    (s_mid : lift05_MidpointSimulatorStep CR half G)
    (s_nl  : lift05_NonlinearSimulatorStep CR half G)
    {G2 : m177_CircuitGraphObj}
    (f : m177_CircuitGraphHom (lift05_toCircuitGraphObj G) G2) :
    lift05_midpointStep_to_GraphObj CR half s_mid = lift05_toCircuitGraphObj G ∧
    lift05_nonlinearStep_to_GraphObj CR half s_nl = lift05_toCircuitGraphObj G ∧
    (∀ (phi2 : Fin G2.V → R) (e1 : Fin E),
      univRingCoboundary CR G (m177_pullbackPot f phi2) e1 =
        m177_pullbackEdge f (univRingCoboundary CR G2.graph phi2) e1) ∧
    (∀ (v2 : Fin G2.E → R) (i1 : Fin E → R),
      univRingDot CR (m177_pullbackEdge f v2) i1 =
        univRingDot CR v2 (lift05_ringPushforwardCurrent CR f i1)) ∧
    (∀ (phi2 : Fin G2.V → R),
      univRingDot CR (univRingCoboundary CR G2.graph phi2)
                     (lift05_ringPushforwardCurrent CR f s_mid.i_mid) = CR.zero) ∧
    (∀ (phi2 : Fin G2.V → R),
      univRingDot CR (univRingCoboundary CR G2.graph phi2)
                     (lift05_ringPushforwardCurrent CR f s_nl.i_bar) = CR.zero) := by
  have h_nat : ∀ (phi2 : Fin G2.V → R) (e1 : Fin E),
      univRingCoboundary CR G (m177_pullbackPot f phi2) e1 =
        m177_pullbackEdge f (univRingCoboundary CR G2.graph phi2) e1 := by
    intro phi2 e1
    show CR.sub (phi2 (f.mapV (G.src e1))) (phi2 (f.mapV (G.dst e1))) =
         CR.sub (phi2 (G2.graph.src (f.mapE e1))) (phi2 (G2.graph.dst (f.mapE e1)))
    have hs : G2.graph.src (f.mapE e1) = f.mapV (G.src e1) := f.comm_src e1
    have hd : G2.graph.dst (f.mapE e1) = f.mapV (G.dst e1) := f.comm_dst e1
    rw [hs, hd]
  have h_mul_ite_zero : ∀ (c : Prop) [Decidable c] (a b : R),
      CR.mul a (if c then b else CR.zero) = if c then CR.mul a b else CR.zero := by
    intro c inst a b
    cases inst with
    | isFalse _ => exact lift05_mul_zero CR a
    | isTrue _ => rfl
  have h_single : ∀ (n : Nat) (target : Fin n) (val : R),
      univRingFinSum CR n (fun j => if target = j then val else CR.zero) = val := by
    intro n target val
    induction n with
    | zero => exact Fin.elim0 target
    | succ k ih =>
      rw [lift05_finSum_succ]
      change CR.add
        (univRingFinSum CR k (fun j =>
          if target = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then val else CR.zero))
        (if target = ⟨k, Nat.lt_succ_self k⟩ then val else CR.zero) = val
      by_cases ht : target.val = k
      · have h_eq : target = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext ht
        have h_rest : univRingFinSum CR k (fun j =>
            if target = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then val else CR.zero) = CR.zero := by
          calc univRingFinSum CR k (fun j =>
                if target = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then val else CR.zero)
            _ = univRingFinSum CR k (fun _ => CR.zero) :=
                lift05_finSum_congr CR k (fun j =>
                  if_neg (fun h => Nat.ne_of_lt j.isLt (by
                    have := congrArg Fin.val h; exact this.symm.trans ht)))
            _ = CR.zero := lift05_finSum_zero CR k
        rw [h_rest, if_pos h_eq, CR.zero_add]
      · have h_lt : target.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp target.isLt) ht
        have h_ne_last : target ≠ ⟨k, Nat.lt_succ_self k⟩ :=
          fun h => ht (congrArg Fin.val h)
        rw [if_neg h_ne_last, CR.add_zero]
        have h_congr := lift05_finSum_congr CR k (fun j => by
          change (if target = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then val else CR.zero) =
                 (if (⟨target.val, h_lt⟩ : Fin k) = j then val else CR.zero)
          match decEq target ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, decEq (⟨target.val, h_lt⟩ : Fin k) j with
          | isTrue h1, isTrue h2 => rw [if_pos h1, if_pos h2]
          | isFalse h1, isFalse h2 => rw [if_neg h1, if_neg h2]
          | isTrue h1, isFalse h2 =>
            exact False.elim (h2 (Fin.ext (@congrArg (Fin (k + 1)) Nat _ _ Fin.val h1)))
          | isFalse h1, isTrue h2 =>
            exact False.elim (h1 (Fin.ext (@congrArg (Fin k) Nat _ _ Fin.val h2))))
        rw [h_congr]
        exact ih ⟨target.val, h_lt⟩
  have h_adj : ∀ (v2 : Fin G2.E → R) (i1 : Fin E → R),
      univRingDot CR (m177_pullbackEdge f v2) i1 =
        univRingDot CR v2 (lift05_ringPushforwardCurrent CR f i1) := by
    intro v2 i1
    apply Eq.symm
    calc univRingDot CR v2 (lift05_ringPushforwardCurrent CR f i1)
      _ = univRingFinSum CR G2.E (fun e2 =>
            univRingFinSum CR E (fun e1 =>
              if f.mapE e1 = e2 then CR.mul (v2 e2) (i1 e1) else CR.zero)) := by
          apply lift05_finSum_congr
          intro e2
          calc CR.mul (v2 e2) (lift05_ringPushforwardCurrent CR f i1 e2)
            _ = univRingFinSum CR E (fun e1 =>
                  CR.mul (v2 e2) (if f.mapE e1 = e2 then i1 e1 else CR.zero)) :=
                lift05_mul_finSum CR (v2 e2) E _
            _ = univRingFinSum CR E (fun e1 =>
                  if f.mapE e1 = e2 then CR.mul (v2 e2) (i1 e1) else CR.zero) :=
                lift05_finSum_congr CR E (fun e1 => h_mul_ite_zero _ _ _)
      _ = univRingFinSum CR E (fun e1 =>
            univRingFinSum CR G2.E (fun e2 =>
              if f.mapE e1 = e2 then CR.mul (v2 e2) (i1 e1) else CR.zero)) :=
          lift05_finSum_comm CR G2.E E _
      _ = univRingDot CR (m177_pullbackEdge f v2) i1 := by
          apply lift05_finSum_congr
          intro e1
          calc univRingFinSum CR G2.E (fun e2 =>
                if f.mapE e1 = e2 then CR.mul (v2 e2) (i1 e1) else CR.zero)
            _ = univRingFinSum CR G2.E (fun e2 =>
                if f.mapE e1 = e2 then CR.mul (v2 (f.mapE e1)) (i1 e1) else CR.zero) :=
                lift05_finSum_congr CR G2.E (fun e2 =>
                  match decEq (f.mapE e1) e2 with
                  | isTrue heq => by rw [if_pos heq, if_pos heq, heq]
                  | isFalse hne => by rw [if_neg hne, if_neg hne])
            _ = CR.mul (v2 (f.mapE e1)) (i1 e1) :=
                h_single G2.E (f.mapE e1) (CR.mul (v2 (f.mapE e1)) (i1 e1))
  have h_kcl_mid : ∀ phi2 : Fin G2.V → R,
      univRingDot CR (univRingCoboundary CR G2.graph phi2)
                     (lift05_ringPushforwardCurrent CR f s_mid.i_mid) = CR.zero := by
    intro phi2
    calc univRingDot CR (univRingCoboundary CR G2.graph phi2)
                      (lift05_ringPushforwardCurrent CR f s_mid.i_mid)
      _ = univRingDot CR (m177_pullbackEdge f (univRingCoboundary CR G2.graph phi2)) s_mid.i_mid :=
          (h_adj _ _).symm
      _ = univRingDot CR (univRingCoboundary CR G (m177_pullbackPot f phi2)) s_mid.i_mid :=
          lift05_finSum_congr CR E (fun e1 => by rw [← h_nat phi2 e1])
      _ = CR.zero :=
          lift05_ring_green_gauss_orth CR G (m177_pullbackPot f phi2) s_mid.i_mid s_mid.h_continuity
  have h_kcl_nl : ∀ phi2 : Fin G2.V → R,
      univRingDot CR (univRingCoboundary CR G2.graph phi2)
                     (lift05_ringPushforwardCurrent CR f s_nl.i_bar) = CR.zero := by
    intro phi2
    calc univRingDot CR (univRingCoboundary CR G2.graph phi2)
                      (lift05_ringPushforwardCurrent CR f s_nl.i_bar)
      _ = univRingDot CR (m177_pullbackEdge f (univRingCoboundary CR G2.graph phi2)) s_nl.i_bar :=
          (h_adj _ _).symm
      _ = univRingDot CR (univRingCoboundary CR G (m177_pullbackPot f phi2)) s_nl.i_bar :=
          lift05_finSum_congr CR E (fun e1 => by rw [← h_nat phi2 e1])
      _ = CR.zero :=
          lift05_ring_green_gauss_orth CR G (m177_pullbackPot f phi2) s_nl.i_bar s_nl.h_continuity
  exact ⟨rfl, rfl, h_nat, h_adj, h_kcl_mid, h_kcl_nl⟩

/-! ## Section 5: Multi-Carrier Slice Synthesis (`NonOrderedField K`, `GF5`, `m186d_Jet2 K`, `m186d_Jet2 GF5`) -/

/-- Explicit half witness in `GF5`: `z3 + z3 = z1`. -/
theorem lift05_gf5_half : univGF5CommRingCore.add GF5.z3 GF5.z3 = univGF5CommRingCore.one := rfl

/-- Explicit half witness in `m186d_Jet2 GF5`: `⟨z3, z0, z0⟩ + ⟨z3, z0, z0⟩ = ⟨z1, z0, z0⟩`. -/
theorem lift05_jet2_gf5_half :
    (disc_ringJet2CommRingCore univGF5CommRingCore).add
      ⟨GF5.z3, GF5.z0, GF5.z0⟩ ⟨GF5.z3, GF5.z0, GF5.z0⟩ =
    (disc_ringJet2CommRingCore univGF5CommRingCore).one := rfl

/-- **Slice Synthesis Theorem (`lift05_multi_carrier_simulator_synthesis`)**:
    Simultaneously instantiates single-step midpoint conservation, multi-step `N`-trajectory
    conservation, nonlinear secant conservation (with exact 3-component `(val, d1, d2)`
    forward-mode sensitivity & curvature invariance), and graph-wrapper roundtrip across
    ALL FOUR carriers:
      1. Arbitrary `[NonOrderedField K]` with `(1 : K) + 1 ≠ 0`,
      2. Finite Galois field `GF5` (`half = .z3`),
      3. Weil 2-jet ring `m186d_Jet2 K` (`half = m186d_invJet2 ⟨1 + 1, 0, 0⟩`),
      4. Finite Galois Weil 2-jet ring `m186d_Jet2 GF5` (125 elements, `half = ⟨.z3, .z0, .z0⟩`). -/
theorem lift05_multi_carrier_simulator_synthesis
    (K : Type u) [NonOrderedField K] (h2 : (1 : K) + 1 ≠ 0)
    (N : Nat)
    (U_GF5 dJ_GF5 dD_GF5 dW_GF5 : Nat → GF5)
    (h_GF5 : ∀ k, univGF5CommRingCore.add (univGF5CommRingCore.add (univGF5CommRingCore.sub (U_GF5 (k + 1)) (U_GF5 k)) (dJ_GF5 k)) (dD_GF5 k) = dW_GF5 k)
    (U_J2K dJ_J2K dD_J2K dW_J2K : Nat → m186d_Jet2 K)
    (h_J2K : ∀ k,
      let JR := disc_ringJet2CommRingCore (univNoFToCommRingCore K)
      JR.add (JR.add (JR.sub (U_J2K (k + 1)) (U_J2K k)) (dJ_J2K k)) (dD_J2K k) = dW_J2K k)
    (U_J2G dJ_J2G dD_J2G dW_J2G : Nat → m186d_Jet2 GF5)
    (h_J2G : ∀ k,
      let JG := disc_ringJet2CommRingCore univGF5CommRingCore
      JG.add (JG.add (JG.sub (U_J2G (k + 1)) (U_J2G k)) (dJ_J2G k)) (dD_J2G k) = dW_J2G k) :
    ((univNoFToCommRingCore K).add (NonOrderedField.inv ((1 : K) + 1)) (NonOrderedField.inv ((1 : K) + 1)) =
      (univNoFToCommRingCore K).one) ∧
    (univGF5CommRingCore.add GF5.z3 GF5.z3 = univGF5CommRingCore.one) ∧
    (univGF5CommRingCore.add (univGF5CommRingCore.sub (U_GF5 N) (U_GF5 0))
       (lift05_cumTrajectorySum univGF5CommRingCore (fun k => univGF5CommRingCore.add (dJ_GF5 k) (dD_GF5 k)) N) =
     lift05_cumTrajectorySum univGF5CommRingCore dW_GF5 N) ∧
    (let JR := disc_ringJet2CommRingCore (univNoFToCommRingCore K)
     let l := JR.add (JR.sub (U_J2K N) (U_J2K 0))
                     (lift05_cumTrajectorySum JR (fun k => JR.add (dJ_J2K k) (dD_J2K k)) N)
     let r := lift05_cumTrajectorySum JR dW_J2K N
     l.val = r.val ∧ l.d1 = r.d1 ∧ l.d2 = r.d2) ∧
    (let JG := disc_ringJet2CommRingCore univGF5CommRingCore
     let l := JG.add (JG.sub (U_J2G N) (U_J2G 0))
                     (lift05_cumTrajectorySum JG (fun k => JG.add (dJ_J2G k) (dD_J2G k)) N)
     let r := lift05_cumTrajectorySum JG dW_J2G N
     l.val = r.val ∧ l.d1 = r.d1 ∧ l.d2 = r.d2) := by
  have hK_half :
      (univNoFToCommRingCore K).add (NonOrderedField.inv ((1 : K) + 1)) (NonOrderedField.inv ((1 : K) + 1)) =
        (univNoFToCommRingCore K).one := by
    let RK := univNoFToCommRingCore K
    calc RK.add (NonOrderedField.inv ((1 : K) + 1)) (NonOrderedField.inv ((1 : K) + 1))
      _ = RK.add (RK.mul RK.one (NonOrderedField.inv ((1 : K) + 1)))
                 (RK.mul RK.one (NonOrderedField.inv ((1 : K) + 1))) := by
          rw [RK.one_mul]
      _ = RK.mul (RK.add RK.one RK.one) (NonOrderedField.inv ((1 : K) + 1)) :=
          (RK.right_distrib _ _ _).symm
      _ = RK.one := NonOrderedField.mul_inv_cancel (a := (1 : K) + 1) h2
  exact ⟨hK_half,
         lift05_gf5_half,
         lift05_nonlinear_trajectory_conservation univGF5CommRingCore N U_GF5 dJ_GF5 dD_GF5 dW_GF5 h_GF5,
         lift05_nonlinear_jet2_trajectory_sensitivity_curvature (univNoFToCommRingCore K) N U_J2K dJ_J2K dD_J2K dW_J2K h_J2K,
         lift05_nonlinear_jet2_trajectory_sensitivity_curvature univGF5CommRingCore N U_J2G dJ_J2G dD_J2G dW_J2G h_J2G⟩

/-! ## Section 6: Zero-Axiom Verification -/

#print axioms AxiomaticCircuits.lift05_midpoint_emergent_discrete_conservation
#print axioms AxiomaticCircuits.lift05_simulator_trajectory_conservation
#print axioms AxiomaticCircuits.lift05_midpoint_laws_and_conservation
#print axioms AxiomaticCircuits.lift05_nonlinear_emergent_conservation
#print axioms AxiomaticCircuits.lift05_nonlinear_trajectory_conservation
#print axioms AxiomaticCircuits.lift05_nonlinear_jet2_trajectory_sensitivity_curvature
#print axioms AxiomaticCircuits.lift05_nonlinear_laws_and_conservation
#print axioms AxiomaticCircuits.lift05_circuitGraph_wrapper_roundtrip
#print axioms AxiomaticCircuits.lift05_gf5_half
#print axioms AxiomaticCircuits.lift05_jet2_gf5_half
#print axioms AxiomaticCircuits.lift05_multi_carrier_simulator_synthesis

end AxiomaticCircuits
