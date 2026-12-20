import FieldLean.Emergent.Lift03
import FieldLean.Emergent.Lift05
import FieldLean.Frontier.M190
import FieldLean.Frontier.M191

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
# Cross03: 3D Cube Hodge & Rank-2/Rank-3 Fracton Multipole Conservation ×
  `Lift03`/`Lift05` Weil 2-Jet Nonlinear Simulator Trajectories ×
  `M190.S05` Diurnal Janus PV-TR Junctions

Zero-axiom formalization unifying:
- `Lift03`: `lift03_jet2_kcl_tellegen_three_component_iff`
- `Lift05`: `lift05_NonlinearSimulatorStep`, `lift05_nonlinear_emergent_conservation`,
  `lift05_nonlinear_trajectory_conservation`,
  `lift05_nonlinear_jet2_trajectory_sensitivity_curvature`,
  `lift05_cumTrajectorySum`
- `M190.S05`: `m190_s05_janusJunctionCurrent`, `m190_s05_janusNetRadOffset`,
  `m190_s05_janusDarkOpposition`, `m190_s05_janusHarvestedPower`,
  `m190_s05_janus_current_eq_pv_tr_unified`, `m190_s05_gf5BoltzmannExp`,
  `m190_s05_gf5_fermat_boltzmann_diurnal_period4`
- `M191.T04`, `T13`, `T14`: `t13_r_Cube_d0/d1/d2`, `t13_r_Cube_d1_d0_zero`,
  `t13_r_Cube_d2_d1_zero`, `t13_r_Cube_adj_d0_b1`, `t04_div_fracton`,
  `t04_fracton_monopole_conservation`, `t04_fracton_dipole_conservation`,
  `t04_rank2_tellegen_identity`, `t04_affine_gauge_kernel`,
  `t14_order3_multipole_conservation`, `t14_order3_tellegen`,
  `t14_order3_quadratic_gauge_kernel`.
-/

-- ============================================================================
-- Section 0: Elementary CommRing Helpers (`cross03_`)
-- ============================================================================

private theorem cross03_mul_zero {R : Type u} (CR : m177_CommRingCore R) (a : R) :
    CR.mul a CR.zero = CR.zero := by
  have h : CR.add (CR.mul a CR.zero) (CR.mul a CR.zero) =
      CR.add (CR.mul a CR.zero) CR.zero := by
    rw [← CR.left_distrib, CR.add_zero, CR.add_zero]
  have h1 := congrArg (fun x => CR.add (CR.neg (CR.mul a CR.zero)) x) h
  dsimp at h1
  rw [← CR.add_assoc, CR.neg_add_cancel, CR.zero_add,
      ← CR.add_assoc, CR.neg_add_cancel, CR.zero_add] at h1
  exact h1

private theorem cross03_zero_mul {R : Type u} (CR : m177_CommRingCore R) (a : R) :
    CR.mul CR.zero a = CR.zero := by
  rw [CR.mul_comm]; exact cross03_mul_zero CR a

private theorem cross03_neg_eq_of_add_eq_zero {R : Type u} (CR : m177_CommRingCore R)
    {a b : R} (h : CR.add a b = CR.zero) : CR.neg a = b := by
  have h1 := congrArg (fun x => CR.add (CR.neg a) x) h
  dsimp at h1
  rw [← CR.add_assoc, CR.neg_add_cancel, CR.zero_add, CR.add_zero] at h1
  exact h1.symm

private theorem cross03_neg_neg {R : Type u} (CR : m177_CommRingCore R) (a : R) :
    CR.neg (CR.neg a) = a :=
  cross03_neg_eq_of_add_eq_zero CR (CR.neg_add_cancel a)

private theorem cross03_neg_add {R : Type u} (CR : m177_CommRingCore R) (a b : R) :
    CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  apply cross03_neg_eq_of_add_eq_zero CR
  calc CR.add (CR.add a b) (CR.add (CR.neg a) (CR.neg b))
    _ = CR.add a (CR.add b (CR.add (CR.neg a) (CR.neg b))) := CR.add_assoc a b _
    _ = CR.add a (CR.add (CR.add (CR.neg a) (CR.neg b)) b) := by
          rw [CR.add_comm b (CR.add (CR.neg a) (CR.neg b))]
    _ = CR.add a (CR.add (CR.neg a) (CR.add (CR.neg b) b)) := by
          rw [CR.add_assoc (CR.neg a) (CR.neg b) b]
    _ = CR.add a (CR.add (CR.neg a) CR.zero) := by rw [CR.neg_add_cancel b]
    _ = CR.add a (CR.neg a) := by rw [CR.add_zero]
    _ = CR.zero := CR.add_neg_cancel a

private theorem cross03_mul_neg {R : Type u} (CR : m177_CommRingCore R) (a b : R) :
    CR.mul a (CR.neg b) = CR.neg (CR.mul a b) := by
  symm
  apply cross03_neg_eq_of_add_eq_zero CR
  rw [← CR.left_distrib, CR.add_neg_cancel, cross03_mul_zero CR a]

private theorem cross03_mul_sub {R : Type u} (CR : m177_CommRingCore R) (a b c : R) :
    CR.mul a (CR.sub b c) = CR.sub (CR.mul a b) (CR.mul a c) := by
  rw [CR.sub_def, CR.left_distrib, cross03_mul_neg CR a c, ← CR.sub_def]

private theorem cross03_cumSum_zero_const {R : Type u} (CR : m177_CommRingCore R) (N : Nat) :
    lift05_cumTrajectorySum CR (fun _ => CR.zero) N = CR.zero := by
  induction N with
  | zero => rfl
  | succ k ih =>
    show CR.add (lift05_cumTrajectorySum CR (fun _ => CR.zero) k) CR.zero = CR.zero
    rw [ih, CR.add_zero]

private theorem cross03_cumSum_congr {R : Type u} (CR : m177_CommRingCore R)
    (N : Nat) {f g : Nat → R} (h : ∀ k : Nat, f k = g k) :
    lift05_cumTrajectorySum CR f N = lift05_cumTrajectorySum CR g N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    show CR.add (lift05_cumTrajectorySum CR f k) (f k) =
         CR.add (lift05_cumTrajectorySum CR g k) (g k)
    rw [ih, h k]

private theorem cross03_cumSum_add {R : Type u} (CR : m177_CommRingCore R)
    (N : Nat) (f g : Nat → R) :
    lift05_cumTrajectorySum CR (fun k => CR.add (f k) (g k)) N =
      CR.add (lift05_cumTrajectorySum CR f N) (lift05_cumTrajectorySum CR g N) := by
  induction N with
  | zero =>
    show CR.zero = CR.add CR.zero CR.zero
    exact (CR.add_zero CR.zero).symm
  | succ k ih =>
    show CR.add (lift05_cumTrajectorySum CR (fun j => CR.add (f j) (g j)) k) (CR.add (f k) (g k)) =
         CR.add (CR.add (lift05_cumTrajectorySum CR f k) (f k))
                (CR.add (lift05_cumTrajectorySum CR g k) (g k))
    rw [ih]
    calc CR.add (CR.add (lift05_cumTrajectorySum CR f k) (lift05_cumTrajectorySum CR g k))
                (CR.add (f k) (g k))
      _ = CR.add (lift05_cumTrajectorySum CR f k)
                 (CR.add (lift05_cumTrajectorySum CR g k) (CR.add (f k) (g k))) :=
            CR.add_assoc _ _ _
      _ = CR.add (lift05_cumTrajectorySum CR f k)
                 (CR.add (f k) (CR.add (lift05_cumTrajectorySum CR g k) (g k))) := by
            congr 1
            rw [← CR.add_assoc (lift05_cumTrajectorySum CR g k) (f k) (g k),
                CR.add_comm (lift05_cumTrajectorySum CR g k) (f k),
                CR.add_assoc (f k) (lift05_cumTrajectorySum CR g k) (g k)]
      _ = CR.add (CR.add (lift05_cumTrajectorySum CR f k) (f k))
                 (CR.add (lift05_cumTrajectorySum CR g k) (g k)) :=
            (CR.add_assoc _ _ _).symm

-- ============================================================================
-- Section 1: Ring-Lifted `M190.S05` Diurnal Janus PV-TR Junction &
--            `Lift05` Weil 2-Jet Nonlinear Trajectory Conservation
-- ============================================================================

/-- Ring-lifted unified diurnal Janus PV-TR junction current over ANY `m177_CommRingCore R`:
    `I_janus = q * A_rad * (N_rad - N_dark * exp(v * vt_inv)) - i_nr(v)`. -/
def cross03_ringJanusCurrent {R : Type u} (CR : m177_CommRingCore R)
    (q A_rad vt_inv : R) (exp i_nr : R → R) (N_rad N_dark v : R) : R :=
  CR.sub (CR.mul (CR.mul q A_rad) (CR.sub N_rad (CR.mul N_dark (exp (CR.mul v vt_inv)))))
         (i_nr v)

/-- Ring-lifted net radiative short-circuit offset `ΔI_rad = q * A_rad * (N_rad - N_dark)`. -/
def cross03_ringJanusNetRadOffset {R : Type u} (CR : m177_CommRingCore R)
    (q A_rad N_rad N_dark : R) : R :=
  CR.mul (CR.mul q A_rad) (CR.sub N_rad N_dark)

/-- Ring-lifted dark opposition current `shockley + i_nr`. -/
def cross03_ringJanusDarkOpposition {R : Type u} (CR : m177_CommRingCore R)
    (q A_rad N_dark vt_inv : R) (exp i_nr : R → R) (v : R) : R :=
  CR.add (CR.mul (CR.mul (CR.mul q A_rad) N_dark) (CR.sub (exp (CR.mul v vt_inv)) CR.one))
         (i_nr v)

/-- Ring-lifted harvested electrical power `P_harv = v * I_janus`. -/
def cross03_ringJanusHarvestedPower {R : Type u} (CR : m177_CommRingCore R)
    (q A_rad vt_inv : R) (exp i_nr : R → R) (N_rad N_dark v : R) : R :=
  CR.mul v (cross03_ringJanusCurrent CR q A_rad vt_inv exp i_nr N_rad N_dark v)

/-- Ring-general PV-TR unified decomposition theorem generalizing
    `M190.S05.m190_s05_janus_current_eq_pv_tr_unified` to ANY `m177_CommRingCore R`. -/
theorem cross03_ring_janus_unified_decomp {R : Type u} (CR : m177_CommRingCore R)
    (q A_rad vt_inv : R) (exp i_nr : R → R) (N_rad N_dark v : R) :
    cross03_ringJanusCurrent CR q A_rad vt_inv exp i_nr N_rad N_dark v =
      CR.sub (cross03_ringJanusNetRadOffset CR q A_rad N_rad N_dark)
             (cross03_ringJanusDarkOpposition CR q A_rad N_dark vt_inv exp i_nr v) := by
  unfold cross03_ringJanusCurrent cross03_ringJanusNetRadOffset cross03_ringJanusDarkOpposition
  let g := CR.mul q A_rad
  let ex := exp (CR.mul v vt_inv)
  change CR.sub (CR.mul g (CR.sub N_rad (CR.mul N_dark ex))) (i_nr v) =
    CR.sub (CR.mul g (CR.sub N_rad N_dark))
           (CR.add (CR.mul (CR.mul g N_dark) (CR.sub ex CR.one)) (i_nr v))
  rw [cross03_mul_sub CR g N_rad (CR.mul N_dark ex),
      cross03_mul_sub CR g N_rad N_dark,
      cross03_mul_sub CR (CR.mul g N_dark) ex CR.one,
      CR.mul_one, CR.mul_assoc g N_dark ex]
  rw [CR.sub_def, CR.sub_def, CR.sub_def, CR.sub_def, CR.sub_def]
  rw [cross03_neg_add CR, cross03_neg_add CR, cross03_neg_neg CR]
  symm
  calc CR.add (CR.add (CR.mul g N_rad) (CR.neg (CR.mul g N_dark)))
              (CR.add (CR.add (CR.neg (CR.mul g (CR.mul N_dark ex))) (CR.mul g N_dark))
                      (CR.neg (i_nr v)))
    _ = CR.add (CR.add (CR.mul g N_rad)
                       (CR.add (CR.neg (CR.mul g N_dark)) (CR.mul g N_dark)))
               (CR.add (CR.neg (CR.mul g (CR.mul N_dark ex))) (CR.neg (i_nr v))) := by
          rw [CR.add_assoc (CR.mul g N_rad) (CR.neg (CR.mul g N_dark)) _,
              ← CR.add_assoc (CR.neg (CR.mul g N_dark))
                             (CR.add (CR.neg (CR.mul g (CR.mul N_dark ex))) (CR.mul g N_dark))
                             (CR.neg (i_nr v)),
              CR.add_comm (CR.neg (CR.mul g (CR.mul N_dark ex))) (CR.mul g N_dark),
              ← CR.add_assoc (CR.neg (CR.mul g N_dark)) (CR.mul g N_dark)
                             (CR.neg (CR.mul g (CR.mul N_dark ex))),
              CR.add_assoc (CR.add (CR.neg (CR.mul g N_dark)) (CR.mul g N_dark))
                           (CR.neg (CR.mul g (CR.mul N_dark ex))) (CR.neg (i_nr v)),
              ← CR.add_assoc (CR.mul g N_rad)
                             (CR.add (CR.neg (CR.mul g N_dark)) (CR.mul g N_dark)) _]
    _ = CR.add (CR.add (CR.mul g N_rad) (CR.neg (CR.mul g (CR.mul N_dark ex))))
               (CR.neg (i_nr v)) := by
          rw [CR.neg_add_cancel (CR.mul g N_dark), CR.add_zero, CR.add_assoc]

/-- **Public Theorem 1 (`cross03_janus_pv_tr_jet2_trajectory_conservation`)**:
    Couples `M190.S05`'s unified diurnal PV-TR Janus junction current (lifted to
    `m186d_Jet2 R` via `disc_ringJet2CommRingCore CR`) directly as the time-indexed
    source work `dW_k = dt * P_harv_k` of `Lift05`'s `N`-step nonlinear secant trajectory
    (`lift05_nonlinear_jet2_trajectory_sensitivity_curvature`), proving:
    1. Exact PV-TR unified current decomposition in `m186d_Jet2 R`;
    2. Exact 3-component `(val, d1, d2)` energy, first-order tolerance sensitivity,
       and second-order curvature conservation across all `N` steps;
    3. Exact agreement with `M190.S05.m190_s05_janus_current_eq_pv_tr_unified` over
       any `[OrderedField F]`. -/
theorem cross03_janus_pv_tr_jet2_trajectory_conservation
    {R : Type u} (CR : m177_CommRingCore R)
    (N : Nat)
    (dt q A_rad vt_inv : m186d_Jet2 R)
    (exp i_nr : m186d_Jet2 R → m186d_Jet2 R)
    (N_rad N_dark v : Nat → m186d_Jet2 R)
    (U dJ dD : Nat → m186d_Jet2 R)
    (h_step : ∀ k : Nat,
      let JR := disc_ringJet2CommRingCore CR
      JR.add (JR.add (JR.sub (U (k + 1)) (U k)) (dJ k)) (dD k) =
        JR.mul dt (cross03_ringJanusHarvestedPower JR q A_rad vt_inv exp i_nr
                    (N_rad k) (N_dark k) (v k))) :
    let JR := disc_ringJet2CommRingCore CR
    let dW : Nat → m186d_Jet2 R := fun k =>
      JR.mul dt (cross03_ringJanusHarvestedPower JR q A_rad vt_inv exp i_nr
                  (N_rad k) (N_dark k) (v k))
    let lhs := JR.add (JR.sub (U N) (U 0))
                      (lift05_cumTrajectorySum JR (fun k => JR.add (dJ k) (dD k)) N)
    let rhs := lift05_cumTrajectorySum JR dW N
    (∀ k : Nat,
      cross03_ringJanusCurrent JR q A_rad vt_inv exp i_nr (N_rad k) (N_dark k) (v k) =
        JR.sub (cross03_ringJanusNetRadOffset JR q A_rad (N_rad k) (N_dark k))
               (cross03_ringJanusDarkOpposition JR q A_rad (N_dark k) vt_inv exp i_nr (v k))) ∧
    lhs.val = rhs.val ∧
    lhs.d1 = rhs.d1 ∧
    lhs.d2 = rhs.d2 ∧
    (∀ {F : Type u} [OrderedField F] (qf Af vf : F) (expf inrf : F → F)
       (Nrf Ndf v0 : F),
      m190_s05_janusJunctionCurrent qf Af vf expf inrf Nrf Ndf v0 =
        m190_s05_janusNetRadOffset qf Af Nrf Ndf -
        m190_s05_janusDarkOpposition qf Af Ndf vf expf inrf v0) := by
  let JR := disc_ringJet2CommRingCore CR
  let dW : Nat → m186d_Jet2 R := fun k =>
    JR.mul dt (cross03_ringJanusHarvestedPower JR q A_rad vt_inv exp i_nr
                (N_rad k) (N_dark k) (v k))
  have h_traj := lift05_nonlinear_jet2_trajectory_sensitivity_curvature CR N U dJ dD dW h_step
  refine ⟨fun k => cross03_ring_janus_unified_decomp JR q A_rad vt_inv exp i_nr
                     (N_rad k) (N_dark k) (v k),
          h_traj.1, h_traj.2.1, h_traj.2.2, ?_⟩
  intro F _ qf Af vf expf inrf Nrf Ndf v0
  exact m190_s05_janus_current_eq_pv_tr_unified qf Af vf expf inrf Nrf Ndf v0

-- ============================================================================
-- Section 2: `GF5` Period-4 Fermat Boltzmann Diurnal Cycle Closure
-- ============================================================================

/-- Constant-jet lift of `M190.S05`'s `GF5` Fermat Boltzmann character `n ↦ 2^n mod 5`
    into `m186d_Jet2 GF5`. -/
def cross03_gf5Jet2BoltzmannExp (n : Nat) : m186d_Jet2 GF5 :=
  disc_ringJet2Const univGF5CommRingCore (m190_s05_gf5BoltzmannExp n)

/-- **Public Theorem 2 (`cross03_gf5_diurnal_fermat_boltzmann_trajectory_closure`)**:
    Composes `M190.S05.m190_s05_gf5_fermat_boltzmann_diurnal_period4` with
    `cross03_ringJanusHarvestedPower` and `lift05_nonlinear_jet2_trajectory_sensitivity_curvature`
    over a 4-step diurnal cycle (`N = 4`) in `m186d_Jet2 GF5`, proving:
    1. Exact period-4 closure of the lifted Boltzmann character (`exp(n+4) = exp(n)`, `exp(4) = 1`);
    2. Exact half-cycle antisymmetry (`exp(0) = -exp(2)` and `exp(1) = -exp(3)`);
    3. Exact 4-step `(val, d1, d2)` diurnal energy conservation over `m186d_Jet2 GF5`
       driven by `cross03_ringJanusHarvestedPower` using the Fermat-Boltzmann character;
    4. Exact period-4 invariance of the Janus current under `k ↦ k + 4` when diurnal
       inputs are 4-periodic. -/
theorem cross03_gf5_diurnal_fermat_boltzmann_trajectory_closure
    (U dJ dD : Nat → m186d_Jet2 GF5)
    (q A_rad vt_inv v : m186d_Jet2 GF5)
    (N_rad N_dark : Nat → m186d_Jet2 GF5)
    (h_rad4 : ∀ k : Nat, N_rad (k + 4) = N_rad k)
    (h_dark4 : ∀ k : Nat, N_dark (k + 4) = N_dark k)
    (h_step : ∀ k : Nat,
      let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
      J5.add (J5.add (J5.sub (U (k + 1)) (U k)) (dJ k)) (dD k) =
        cross03_ringJanusHarvestedPower J5 q A_rad vt_inv
          (fun _ => cross03_gf5Jet2BoltzmannExp k)
          (fun _ => disc_ringJet2Zero univGF5CommRingCore)
          (N_rad k) (N_dark k) v) :
    let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
    let dW : Nat → m186d_Jet2 GF5 := fun k =>
      cross03_ringJanusHarvestedPower J5 q A_rad vt_inv
        (fun _ => cross03_gf5Jet2BoltzmannExp k)
        (fun _ => disc_ringJet2Zero univGF5CommRingCore)
        (N_rad k) (N_dark k) v
    let lhs := J5.add (J5.sub (U 4) (U 0))
                      (lift05_cumTrajectorySum J5 (fun k => J5.add (dJ k) (dD k)) 4)
    let rhs := lift05_cumTrajectorySum J5 dW 4
    (m190_s05_gf5BoltzmannExp 4 = GF5.z1) ∧
    (∀ n : Nat, cross03_gf5Jet2BoltzmannExp (n + 4) = cross03_gf5Jet2BoltzmannExp n) ∧
    (m190_s05_gf5BoltzmannExp 0 = -(m190_s05_gf5BoltzmannExp 2)) ∧
    (m190_s05_gf5BoltzmannExp 1 = -(m190_s05_gf5BoltzmannExp 3)) ∧
    (∀ k : Nat, dW (k + 4) = dW k) ∧
    lhs.val = rhs.val ∧ lhs.d1 = rhs.d1 ∧ lhs.d2 = rhs.d2 := by
  have hp := m190_s05_gf5_fermat_boltzmann_diurnal_period4
  have h_b4 : ∀ n : Nat, cross03_gf5Jet2BoltzmannExp (n + 4) = cross03_gf5Jet2BoltzmannExp n := by
    intro n
    unfold cross03_gf5Jet2BoltzmannExp
    rw [hp.2.2.1 n]
  have h_dw4 : ∀ k : Nat,
      cross03_ringJanusHarvestedPower (disc_ringJet2CommRingCore univGF5CommRingCore)
        q A_rad vt_inv (fun _ => cross03_gf5Jet2BoltzmannExp (k + 4))
        (fun _ => disc_ringJet2Zero univGF5CommRingCore) (N_rad (k + 4)) (N_dark (k + 4)) v =
      cross03_ringJanusHarvestedPower (disc_ringJet2CommRingCore univGF5CommRingCore)
        q A_rad vt_inv (fun _ => cross03_gf5Jet2BoltzmannExp k)
        (fun _ => disc_ringJet2Zero univGF5CommRingCore) (N_rad k) (N_dark k) v := by
    intro k
    rw [h_b4 k, h_rad4 k, h_dark4 k]
  have h_traj := lift05_nonlinear_jet2_trajectory_sensitivity_curvature
    univGF5CommRingCore 4 U dJ dD _ h_step
  exact ⟨hp.2.1, h_b4, hp.2.2.2.2.1, hp.2.2.2.2.2, h_dw4,
         h_traj.1, h_traj.2.1, h_traj.2.2⟩

-- ============================================================================
-- Section 3: 3D Cubic Hodge & Rank-2/Rank-3 Fracton Multipole Conservation
--            over `m186d_Jet2 R` Along `Lift05` Trajectories
-- ============================================================================

/-- Cumulative monopole charge injected by a sequence of rank-2 fracton fluxes over `N` steps. -/
def cross03_cumFractonMonopole {R : Type u} (CR : m177_CommRingCore R)
    (p : Nat → t04_Cube2Flux R) (N : Nat) : R :=
  lift05_cumTrajectorySum CR (fun k => t04_monopole CR (t04_div_fracton CR (p k))) N

/-- Cumulative 3D dipole vector injected by a sequence of rank-2 fracton fluxes over `N` steps. -/
def cross03_cumFractonDipoleX {R : Type u} (CR : m177_CommRingCore R)
    (p : Nat → t04_Cube2Flux R) (N : Nat) : R :=
  lift05_cumTrajectorySum CR (fun k => t04_dipole_x CR (t04_div_fracton CR (p k))) N

def cross03_cumFractonDipoleY {R : Type u} (CR : m177_CommRingCore R)
    (p : Nat → t04_Cube2Flux R) (N : Nat) : R :=
  lift05_cumTrajectorySum CR (fun k => t04_dipole_y CR (t04_div_fracton CR (p k))) N

def cross03_cumFractonDipoleZ {R : Type u} (CR : m177_CommRingCore R)
    (p : Nat → t04_Cube2Flux R) (N : Nat) : R :=
  lift05_cumTrajectorySum CR (fun k => t04_dipole_z CR (t04_div_fracton CR (p k))) N

/-- Cumulative order-3 quadrupole moment injected by a sequence of `[+1,-3,+3,-1]` line fluxes. -/
def cross03_cumOrder3Quad {R : Type u} (CR : m177_CommRingCore R)
    (p3 : Nat → R) (N : Nat) : R :=
  lift05_cumTrajectorySum CR (fun k => t14_Q2 CR (t14_div3 CR (p3 k))) N

/-- **Public Theorem 3 (`cross03_cube_hodge_fracton_rank2_rank3_jet2_conservation`)**:
    Instantiates `M191.T13`'s 3D cube cochain complex (`d1 ∘ d0 = 0`, `d2 ∘ d1 = 0`,
    and Green-Stokes-Gauss adjointness), `M191.T04`'s rank-2 fracton divergence, and
    `M191.T14`'s order-3 quadrupole divergence over `JR := disc_ringJet2CommRingCore CR`,
    proving that along ANY `N`-step `Lift05` Weil 2-jet trajectory:
    1. 3D cube Hodge exactness holds across all `(val, d1, d2)` components;
    2. Cumulative monopole charge, 3D dipole vector `(P_x, P_y, P_z)`, and order-3
       quadrupole moment `Q_2` ALL vanish identically (`⟨0, 0, 0⟩`);
    3. Arbitrary affine (`t04_affine_potential`) and quadratic (`t14_quad_potential`)
       spatial thermal/voltage gradient jets inject identically zero spurious power
       (`disc_ringJet2Zero CR`) via Tellegen duality;
    4. Coupling the spurious affine/quadratic power directly into `Lift05`'s
       `lift05_nonlinear_jet2_trajectory_sensitivity_curvature` preserves exact
       3-component `(val, d1, d2)` trajectory balance! -/
theorem cross03_cube_hodge_fracton_rank2_rank3_jet2_conservation
    {R : Type u} (CR : m177_CommRingCore R)
    (N : Nat)
    (φ0 : t13_r_CubeC0 (m186d_Jet2 R))
    (A1 : t13_r_CubeC1 (m186d_Jet2 R))
    (J1 : t13_r_CubeC1 (m186d_Jet2 R))
    (p : Nat → t04_Cube2Flux (m186d_Jet2 R))
    (p3 : Nat → m186d_Jet2 R)
    (c0 cx cy cz : m186d_Jet2 R)
    (q0 q1 q2 : m186d_Jet2 R)
    (U dJ dD dW : Nat → m186d_Jet2 R)
    (h_step : ∀ k : Nat,
      let JR := disc_ringJet2CommRingCore CR
      let p_aff := t04_node_dot JR (t04_affine_potential JR c0 cx cy cz)
                     (t04_div_fracton JR (p k))
      let p_quad :=
        let φq := t14_quad_potential JR q0 q1 q2
        let dq := t14_div3 JR (p3 k)
        JR.add (JR.add (JR.mul φq.f0 dq.f0) (JR.mul φq.f1 dq.f1))
               (JR.add (JR.mul φq.f2 dq.f2) (JR.mul φq.f3 dq.f3))
      JR.add (JR.add (JR.sub (U (k + 1)) (U k)) (dJ k)) (dD k) =
        JR.add (dW k) (JR.add p_aff p_quad)) :
    let JR := disc_ringJet2CommRingCore CR
    let zJ := disc_ringJet2Zero CR
    (t13_r_Cube_d1 JR (t13_r_Cube_d0 JR φ0) = t13_r_CubeC2_zero JR) ∧
    (t13_r_Cube_d2 JR (t13_r_Cube_d1 JR A1) = t13_r_CubeC3_zero JR) ∧
    (t13_r_Cube_inner1 JR (t13_r_Cube_d0 JR φ0) J1 =
       t13_r_Cube_inner0 JR φ0 (t13_r_Cube_b1 JR J1)) ∧
    (cross03_cumFractonMonopole JR p N = zJ) ∧
    (cross03_cumFractonDipoleX JR p N = zJ) ∧
    (cross03_cumFractonDipoleY JR p N = zJ) ∧
    (cross03_cumFractonDipoleZ JR p N = zJ) ∧
    (cross03_cumOrder3Quad JR p3 N = zJ) ∧
    (∀ k : Nat,
      t04_node_dot JR (t04_affine_potential JR c0 cx cy cz) (t04_div_fracton JR (p k)) = zJ) ∧
    (∀ k : Nat,
      let φq := t14_quad_potential JR q0 q1 q2
      let dq := t14_div3 JR (p3 k)
      JR.add (JR.add (JR.mul φq.f0 dq.f0) (JR.mul φq.f1 dq.f1))
             (JR.add (JR.mul φq.f2 dq.f2) (JR.mul φq.f3 dq.f3)) = zJ) ∧
    (let lhs := JR.add (JR.sub (U N) (U 0))
                       (lift05_cumTrajectorySum JR (fun k => JR.add (dJ k) (dD k)) N)
     let rhs := lift05_cumTrajectorySum JR dW N
     lhs.val = rhs.val ∧ lhs.d1 = rhs.d1 ∧ lhs.d2 = rhs.d2) := by
  let JR := disc_ringJet2CommRingCore CR
  have h_mono : cross03_cumFractonMonopole JR p N = disc_ringJet2Zero CR := by
    unfold cross03_cumFractonMonopole
    rw [cross03_cumSum_congr JR N (fun k => t04_fracton_monopole_conservation JR (p k)),
        cross03_cumSum_zero_const JR N]
    rfl
  have h_dx : cross03_cumFractonDipoleX JR p N = disc_ringJet2Zero CR := by
    unfold cross03_cumFractonDipoleX
    rw [cross03_cumSum_congr JR N (fun k => (t04_fracton_dipole_conservation JR (p k)).1),
        cross03_cumSum_zero_const JR N]
    rfl
  have h_dy : cross03_cumFractonDipoleY JR p N = disc_ringJet2Zero CR := by
    unfold cross03_cumFractonDipoleY
    rw [cross03_cumSum_congr JR N (fun k => (t04_fracton_dipole_conservation JR (p k)).2.1),
        cross03_cumSum_zero_const JR N]
    rfl
  have h_dz : cross03_cumFractonDipoleZ JR p N = disc_ringJet2Zero CR := by
    unfold cross03_cumFractonDipoleZ
    rw [cross03_cumSum_congr JR N (fun k => (t04_fracton_dipole_conservation JR (p k)).2.2),
        cross03_cumSum_zero_const JR N]
    rfl
  have h_q2 : cross03_cumOrder3Quad JR p3 N = disc_ringJet2Zero CR := by
    unfold cross03_cumOrder3Quad
    rw [cross03_cumSum_congr JR N (fun k => (t14_order3_multipole_conservation JR (p3 k)).2.2),
        cross03_cumSum_zero_const JR N]
    rfl
  have h_aff_zero : ∀ k : Nat,
      t04_node_dot JR (t04_affine_potential JR c0 cx cy cz)
        (t04_div_fracton JR (p k)) = disc_ringJet2Zero CR := by
    intro k
    rw [← t04_rank2_tellegen_identity JR, t04_affine_gauge_kernel JR c0 cx cy cz]
    unfold t04_flux_dot t04_zero_flux
    change JR.add (JR.add (JR.add (JR.mul JR.zero (p k).pxy0) (JR.mul JR.zero (p k).pxy1))
                          (JR.add (JR.mul JR.zero (p k).pyz0) (JR.mul JR.zero (p k).pyz1)))
                  (JR.add (JR.add (JR.mul JR.zero (p k).pzx0) (JR.mul JR.zero (p k).pzx1))
                          (JR.mul JR.zero (p k).pxyz)) = JR.zero
    rw [cross03_zero_mul JR, cross03_zero_mul JR, cross03_zero_mul JR, cross03_zero_mul JR,
        cross03_zero_mul JR, cross03_zero_mul JR, cross03_zero_mul JR,
        JR.add_zero, JR.add_zero, JR.add_zero]
  have h_quad_zero : ∀ k : Nat,
      let φq := t14_quad_potential JR q0 q1 q2
      let dq := t14_div3 JR (p3 k)
      JR.add (JR.add (JR.mul φq.f0 dq.f0) (JR.mul φq.f1 dq.f1))
             (JR.add (JR.mul φq.f2 dq.f2) (JR.mul φq.f3 dq.f3)) = disc_ringJet2Zero CR := by
    intro k
    dsimp only
    rw [← t14_order3_tellegen JR (t14_quad_potential JR q0 q1 q2) (p3 k),
        t14_order3_quadratic_gauge_kernel JR q0 q1 q2]
    exact cross03_zero_mul JR (p3 k)
  have h_step_clean : ∀ k : Nat,
      JR.add (JR.add (JR.sub (U (k + 1)) (U k)) (dJ k)) (dD k) = dW k := by
    intro k
    have hk := h_step k
    dsimp only at hk
    rw [h_aff_zero k, h_quad_zero k] at hk
    change _ = JR.add (dW k) (JR.add JR.zero JR.zero) at hk
    rw [JR.add_zero, JR.add_zero] at hk
    exact hk
  have h_traj := lift05_nonlinear_jet2_trajectory_sensitivity_curvature CR N U dJ dD dW h_step_clean
  exact ⟨t13_r_Cube_d1_d0_zero JR φ0,
         t13_r_Cube_d2_d1_zero JR A1,
         t13_r_Cube_adj_d0_b1 JR φ0 J1,
         h_mono, h_dx, h_dy, h_dz, h_q2, h_aff_zero, h_quad_zero,
         h_traj.1, h_traj.2.1, h_traj.2.2⟩

-- ============================================================================
-- Section 4: Concrete `m186d_Jet2 GF5` Witness & Master Synthesis
-- ============================================================================

/-- Non-trivial `m186d_Jet2 GF5` rank-2 fracton flux witness. -/
def cross03_gf5Jet2Flux : t04_Cube2Flux (m186d_Jet2 GF5) :=
  let z1 : m186d_Jet2 GF5 := ⟨GF5.z1, GF5.z2, GF5.z3⟩
  let z2 : m186d_Jet2 GF5 := ⟨GF5.z2, GF5.z1, GF5.z4⟩
  let z3 : m186d_Jet2 GF5 := ⟨GF5.z3, GF5.z4, GF5.z1⟩
  ⟨z1, z2, z3, z1, z2, z3, ⟨GF5.z4, GF5.z1, GF5.z2⟩⟩

/-- **Public Theorem 4 (`cross03_fracton_janus_coupled_jet2_gf5_witness`)**:
    Concrete `m186d_Jet2 GF5` witness verifying simultaneously:
    1. Non-trivial rank-2 fracton flux `cross03_gf5Jet2Flux` conserves monopole and all
       3 dipole components across `(val, d1, d2)` over a 4-step diurnal cycle;
    2. Non-trivial order-3 line flux `⟨z2, z3, z4⟩` conserves `Q_0, Q_1, Q_2` across `(val, d1, d2)`;
    3. `M190.S05` Fermat-Boltzmann character closes with period 4 (`exp(4) = 1`);
    4. `Lift03`'s 3-component Weil 2-jet KCL & Tellegen orthogonality holds on the
       Wheatstone bridge `lift03_wheatstoneJet2Loop` over `m186d_Jet2 GF5`. -/
theorem cross03_fracton_janus_coupled_jet2_gf5_witness :
    let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
    let zJ := disc_ringJet2Zero univGF5CommRingCore
    let p3 : m186d_Jet2 GF5 := ⟨GF5.z2, GF5.z3, GF5.z4⟩
    (cross03_cumFractonMonopole J5 (fun _ => cross03_gf5Jet2Flux) 4 = zJ) ∧
    (cross03_cumFractonDipoleX J5 (fun _ => cross03_gf5Jet2Flux) 4 = zJ) ∧
    (cross03_cumFractonDipoleY J5 (fun _ => cross03_gf5Jet2Flux) 4 = zJ) ∧
    (cross03_cumFractonDipoleZ J5 (fun _ => cross03_gf5Jet2Flux) 4 = zJ) ∧
    (cross03_cumOrder3Quad J5 (fun _ => p3) 4 = zJ) ∧
    (t14_Q0 J5 (t14_div3 J5 p3) = zJ) ∧
    (t14_Q1 J5 (t14_div3 J5 p3) = zJ) ∧
    (cross03_gf5Jet2BoltzmannExp 4 = disc_ringJet2One univGF5CommRingCore) ∧
    (∀ v : Fin 4,
      univRingDivergence J5 lift03_wheatstoneGraph lift03_wheatstoneJet2Loop v = zJ) ∧
    (∀ phi : Fin 4 → m186d_Jet2 GF5,
      univRingDot J5 (univRingCoboundary J5 lift03_wheatstoneGraph phi)
        lift03_wheatstoneJet2Loop = zJ) := by
  let J5 := disc_ringJet2CommRingCore univGF5CommRingCore
  let p3 : m186d_Jet2 GF5 := ⟨GF5.z2, GF5.z3, GF5.z4⟩
  have h_cube := cross03_cube_hodge_fracton_rank2_rank3_jet2_conservation
    univGF5CommRingCore 4
    ⟨disc_ringJet2Zero univGF5CommRingCore, disc_ringJet2Zero univGF5CommRingCore,
     disc_ringJet2Zero univGF5CommRingCore, disc_ringJet2Zero univGF5CommRingCore,
     disc_ringJet2Zero univGF5CommRingCore, disc_ringJet2Zero univGF5CommRingCore,
     disc_ringJet2Zero univGF5CommRingCore, disc_ringJet2Zero univGF5CommRingCore⟩
    (t13_r_CubeC1_zero J5) (t13_r_CubeC1_zero J5)
    (fun _ => cross03_gf5Jet2Flux) (fun _ => p3)
    (disc_ringJet2Zero univGF5CommRingCore) (disc_ringJet2Zero univGF5CommRingCore)
    (disc_ringJet2Zero univGF5CommRingCore) (disc_ringJet2Zero univGF5CommRingCore)
    (disc_ringJet2Zero univGF5CommRingCore) (disc_ringJet2Zero univGF5CommRingCore)
    (disc_ringJet2Zero univGF5CommRingCore)
    (fun _ => disc_ringJet2Zero univGF5CommRingCore)
    (fun _ => disc_ringJet2Zero univGF5CommRingCore)
    (fun _ => disc_ringJet2Zero univGF5CommRingCore)
    (fun _ => disc_ringJet2Zero univGF5CommRingCore)
    (fun _ => rfl)
  have hm3 := t14_order3_multipole_conservation J5 p3
  have hw := lift03_wheatstone_gf5_jet2_kcl_witness
  exact ⟨h_cube.2.2.2.1, h_cube.2.2.2.2.1, h_cube.2.2.2.2.2.1, h_cube.2.2.2.2.2.2.1,
         h_cube.2.2.2.2.2.2.2.1, hm3.1, hm3.2.1, rfl, hw.1, hw.2.2.2.2⟩

/-- **Public Theorem 5 (`cross03_master_synthesis`)**:
    Multi-carrier grand synthesis uniting `[NonOrderedField K]`, `GF5`, `m186d_Jet2 K`,
    and `m186d_Jet2 GF5` across:
    - `Lift03`: 3-component Weil 2-jet KCL & Tellegen orthogonality;
    - `Lift05`: `N`-step nonlinear secant Weil 2-jet trajectory sensitivity & curvature;
    - `M190.S05`: unified diurnal Janus PV-TR junction & `GF5` period-4 Boltzmann cycle;
    - `M191.T04/T13/T14`: 3D cube Hodge exactness, simultaneous monopole/dipole/quadrupole
      conservation, and affine/quadratic thermal-gradient gauge-kernel zero power. -/
theorem cross03_master_synthesis
    {K : Type u} [NonOrderedField K]
    {V E : Nat} (G : CircuitGraph V E)
    (iJ : Fin E → m186d_Jet2 K)
    (N : Nat)
    (dt q A_rad vt_inv : m186d_Jet2 K)
    (exp i_nr : m186d_Jet2 K → m186d_Jet2 K)
    (N_rad N_dark v : Nat → m186d_Jet2 K)
    (U dJ dD : Nat → m186d_Jet2 K)
    (φ0 : t13_r_CubeC0 (m186d_Jet2 K))
    (A1 : t13_r_CubeC1 (m186d_Jet2 K))
    (p : Nat → t04_Cube2Flux (m186d_Jet2 K))
    (p3 : Nat → m186d_Jet2 K)
    (c0 cx cy cz q0 q1 q2 : m186d_Jet2 K)
    (h_step : ∀ k : Nat,
      let JK := disc_ringJet2CommRingCore (univNoFToCommRingCore K)
      JK.add (JK.add (JK.sub (U (k + 1)) (U k)) (dJ k)) (dD k) =
        JK.mul dt (cross03_ringJanusHarvestedPower JK q A_rad vt_inv exp i_nr
                    (N_rad k) (N_dark k) (v k))) :
    let CK := univNoFToCommRingCore K
    let JK := disc_ringJet2CommRingCore CK
    let zK := disc_ringJet2Zero CK
    let dW : Nat → m186d_Jet2 K := fun k =>
      JK.mul dt (cross03_ringJanusHarvestedPower JK q A_rad vt_inv exp i_nr
                  (N_rad k) (N_dark k) (v k))
    let lhs := JK.add (JK.sub (U N) (U 0))
                      (lift05_cumTrajectorySum JK (fun k => JK.add (dJ k) (dD k)) N)
    let rhs := lift05_cumTrajectorySum JK dW N
    -- (1) Lift03 3-component Weil 2-jet KCL iff
    ((∀ w : Fin V, univRingDivergence JK G iJ w = zK) ↔
     ((∀ w : Fin V, univRingDivergence CK G (fun e => (iJ e).val) w = CK.zero) ∧
      (∀ w : Fin V, univRingDivergence CK G (fun e => (iJ e).d1) w = CK.zero) ∧
      (∀ w : Fin V, univRingDivergence CK G (fun e => (iJ e).d2) w = CK.zero))) ∧
    -- (2) Lift05 × M190.S05 Janus PV-TR 3-component trajectory conservation
    (lhs.val = rhs.val ∧ lhs.d1 = rhs.d1 ∧ lhs.d2 = rhs.d2) ∧
    -- (3) M191.T13 3D cube Hodge exactness over m186d_Jet2 K
    (t13_r_Cube_d1 JK (t13_r_Cube_d0 JK φ0) = t13_r_CubeC2_zero JK) ∧
    (t13_r_Cube_d2 JK (t13_r_Cube_d1 JK A1) = t13_r_CubeC3_zero JK) ∧
    -- (4) M191.T04/T14 simultaneous monopole, dipole, quadrupole conservation
    (cross03_cumFractonMonopole JK p N = zK) ∧
    (cross03_cumOrder3Quad JK p3 N = zK) ∧
    -- (5) Affine & quadratic spatial gradient gauge kernels inject zero power
    (∀ k : Nat,
      t04_node_dot JK (t04_affine_potential JK c0 cx cy cz) (t04_div_fracton JK (p k)) = zK) ∧
    (∀ k : Nat,
      let φq := t14_quad_potential JK q0 q1 q2
      let dq := t14_div3 JK (p3 k)
      JK.add (JK.add (JK.mul φq.f0 dq.f0) (JK.mul φq.f1 dq.f1))
             (JK.add (JK.mul φq.f2 dq.f2) (JK.mul φq.f3 dq.f3)) = zK) ∧
    -- (6) Concrete m186d_Jet2 GF5 witness closure
    (cross03_gf5Jet2BoltzmannExp 4 = disc_ringJet2One univGF5CommRingCore) := by
  let CK := univNoFToCommRingCore K
  let JK := disc_ringJet2CommRingCore CK
  let dW : Nat → m186d_Jet2 K := fun k =>
    JK.mul dt (cross03_ringJanusHarvestedPower JK q A_rad vt_inv exp i_nr
                (N_rad k) (N_dark k) (v k))
  have h_l03 := (lift03_jet2_kcl_tellegen_three_component_iff CK G iJ).1
  have h_janus := cross03_janus_pv_tr_jet2_trajectory_conservation
    CK N dt q A_rad vt_inv exp i_nr N_rad N_dark v U dJ dD h_step
  have h_cube := cross03_cube_hodge_fracton_rank2_rank3_jet2_conservation
    CK N φ0 A1 (t13_r_CubeC1_zero JK) p p3 c0 cx cy cz q0 q1 q2 U dJ dD dW
    (fun k => by
      have hp_aff : t04_node_dot JK (t04_affine_potential JK c0 cx cy cz)
          (t04_div_fracton JK (p k)) = JK.zero := by
        rw [← t04_rank2_tellegen_identity JK, t04_affine_gauge_kernel JK c0 cx cy cz]
        unfold t04_flux_dot t04_zero_flux
        change JK.add (JK.add (JK.add (JK.mul JK.zero (p k).pxy0) (JK.mul JK.zero (p k).pxy1))
                              (JK.add (JK.mul JK.zero (p k).pyz0) (JK.mul JK.zero (p k).pyz1)))
                      (JK.add (JK.add (JK.mul JK.zero (p k).pzx0) (JK.mul JK.zero (p k).pzx1))
                              (JK.mul JK.zero (p k).pxyz)) = JK.zero
        rw [cross03_zero_mul JK, cross03_zero_mul JK, cross03_zero_mul JK, cross03_zero_mul JK,
            cross03_zero_mul JK, cross03_zero_mul JK, cross03_zero_mul JK,
            JK.add_zero, JK.add_zero, JK.add_zero]
      have hp_q :
          let φq := t14_quad_potential JK q0 q1 q2
          let dq := t14_div3 JK (p3 k)
          JK.add (JK.add (JK.mul φq.f0 dq.f0) (JK.mul φq.f1 dq.f1))
                 (JK.add (JK.mul φq.f2 dq.f2) (JK.mul φq.f3 dq.f3)) = JK.zero := by
        dsimp only
        rw [← t14_order3_tellegen JK (t14_quad_potential JK q0 q1 q2) (p3 k),
            t14_order3_quadratic_gauge_kernel JK q0 q1 q2]
        exact cross03_zero_mul JK (p3 k)
      change JK.add (JK.add (JK.sub (U (k + 1)) (U k)) (dJ k)) (dD k) =
             JK.add (dW k) (JK.add _ _)
      rw [hp_aff, hp_q, JK.add_zero, JK.add_zero]
      exact h_step k)
  exact ⟨h_l03,
         ⟨h_janus.2.1, h_janus.2.2.1, h_janus.2.2.2.1⟩,
         h_cube.1, h_cube.2.1,
         h_cube.2.2.2.1, h_cube.2.2.2.2.2.2.2.1,
         h_cube.2.2.2.2.2.2.2.2.1, h_cube.2.2.2.2.2.2.2.2.2.1,
         cross03_fracton_janus_coupled_jet2_gf5_witness.2.2.2.2.2.2.2.1⟩

-- ============================================================================
-- Zero-Axiom Verification Checks
-- ============================================================================

#print axioms AxiomaticCircuits.cross03_janus_pv_tr_jet2_trajectory_conservation
#print axioms AxiomaticCircuits.cross03_gf5_diurnal_fermat_boltzmann_trajectory_closure
#print axioms AxiomaticCircuits.cross03_cube_hodge_fracton_rank2_rank3_jet2_conservation
#print axioms AxiomaticCircuits.cross03_fracton_janus_coupled_jet2_gf5_witness
#print axioms AxiomaticCircuits.cross03_master_synthesis

#print axioms AxiomaticCircuits.cross03_ring_janus_unified_decomp
end AxiomaticCircuits
