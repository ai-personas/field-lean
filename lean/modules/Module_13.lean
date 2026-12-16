/-! ## Module 13: Unified Dual-Nonlinear (`q_C(v_C)` + `Φ_L(i_L)` + Shockley `i_D(v_D)`) Network Conservation -/

section DualNonlinearNetworkModule

variable {F : Type u} [OrderedField F]

/-- Unified discrete nonlinear circuit step on `CircuitGraph V E` where BOTH electric reactive
    branches obey general `NonlinearCapLaw (q_C e) (U_C e) (v_bar e)` AND magnetic reactive branches
    obey general `NonlinearIndLaw (Phi_L e) (U_L e) (iL_bar_fn e)` alongside Shockley drift-diffusion
    diodes `i_D e`, resistors `G_cond e`, and external sources `iS_bar e`—with ZERO assumed energy
    principles! -/
structure DualNonlinearSimulatorStep {V E : Nat} (G : CircuitGraph V E) where
  dt        : F
  q_C       : Fin E → (F → F)
  U_C       : Fin E → (F → F)
  v_bar     : Fin E → (F → F → F)
  Phi_L     : Fin E → (F → F)
  U_L       : Fin E → (F → F)
  iL_bar_fn : Fin E → (F → F → F)
  G_cond    : Fin E → F
  i_D       : Fin E → (F → F)
  vC_0      : Fin E → F
  vC_1      : Fin E → F
  iL_0      : Fin E → F
  iL_1      : Fin E → F
  phi_bar   : Fin V → F
  iC_bar    : Fin E → F
  iR_bar    : Fin E → F
  iD_bar    : Fin E → F
  iL_bar    : Fin E → F
  vL_bar    : Fin E → F
  iS_bar    : Fin E → F
  i_bar     : Fin E → F
  h_cap_law     : ∀ e : Fin E, NonlinearCapLaw (q_C e) (U_C e) (v_bar e)
  h_ind_law     : ∀ e : Fin E, NonlinearIndLaw (Phi_L e) (U_L e) (iL_bar_fn e)
  h_vbar_pot    : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = coboundary G phi_bar e
  h_iL_bar_eq   : ∀ e : Fin E, iL_bar e = iL_bar_fn e (iL_0 e) (iL_1 e)
  h_channel_sum : ∀ e : Fin E, i_bar e = (((iC_bar e + iR_bar e) + iD_bar e) + iL_bar e) - iS_bar e
  h_continuity  : ∀ w : Fin V, divergence G i_bar w = 0
  h_cap_step    : ∀ e : Fin E, q_C e (vC_1 e) - q_C e (vC_0 e) = dt * iC_bar e
  h_ind_step    : ∀ e : Fin E, Phi_L e (iL_1 e) - Phi_L e (iL_0 e) = dt * vL_bar e
  h_ind_pot     : ∀ e : Fin E, vL_bar e = coboundary G phi_bar e ∨ iL_bar e = 0
  h_ohm_bar     : ∀ e : Fin E, iR_bar e = G_cond e * coboundary G phi_bar e
  h_diode_bar   : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_bar e)

def dualNonlinearStored {E : Nat} (U_C U_L : Fin E → (F → F)) (vC iL : Fin E → F) : F :=
  finSum E (fun e => U_C e (vC e)) + finSum E (fun e => U_L e (iL e))

def dualStepJoule {V E : Nat} {G : CircuitGraph V E}
    (S : DualNonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => S.G_cond e * sq (coboundary G S.phi_bar e))

def dualStepDiodeDiss {V E : Nat} {G : CircuitGraph V E}
    (S : DualNonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))

def dualStepSourceWork {V E : Nat} {G : CircuitGraph V E}
    (S : DualNonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)

/-- **Theorem 13.1 (`dual_nonlinear_simulator_emergent_conservation`)**:
    For EVERY step size `dt`, exact discrete conservation of the sum of nonlinear electric Legendre
    energy `∑ U_C(v_C)` and nonlinear ferromagnetic Legendre energy `∑ U_L(i_L)` plus resistive Joule
    heat and Shockley p-n junction heat EMERGES with ZERO truncation error! -/
theorem dual_nonlinear_simulator_emergent_conservation {V E : Nat} {G : CircuitGraph V E}
    (S : DualNonlinearSimulatorStep (F := F) G) :
    ((dualNonlinearStored S.U_C S.U_L S.vC_1 S.iL_1 -
      dualNonlinearStored S.U_C S.U_L S.vC_0 S.iL_0) +
      dualStepJoule S) + dualStepDiodeDiss S = dualStepSourceWork S := by
  have h_orth : S.dt * dot (coboundary G S.phi_bar) S.i_bar = 0 := by
    rw [discrete_green_gauss G S.phi_bar S.i_bar,
        dot_zero_right S.phi_bar (divergence G S.i_bar) S.h_continuity, mul_zero]
  have h_cap_diff :
      finSum E (fun e => S.U_C e (S.vC_1 e)) - finSum E (fun e => S.U_C e (S.vC_0 e)) =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iC_bar e)) := by
    rw [← finSum_sub]
    apply finSum_congr
    intro e
    rw [← (S.h_cap_law e).secant_eq (S.vC_0 e) (S.vC_1 e),
        S.h_vbar_pot e, S.h_cap_step e,
        ← mul_assoc (coboundary G S.phi_bar e) S.dt (S.iC_bar e),
        mul_comm (coboundary G S.phi_bar e) S.dt,
        mul_assoc S.dt (coboundary G S.phi_bar e) (S.iC_bar e)]
  have h_ind_diff :
      finSum E (fun e => S.U_L e (S.iL_1 e)) - finSum E (fun e => S.U_L e (S.iL_0 e)) =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e)) := by
    rw [← finSum_sub]
    apply finSum_congr
    intro e
    rw [← (S.h_ind_law e).secant_eq (S.iL_0 e) (S.iL_1 e),
        ← S.h_iL_bar_eq e, S.h_ind_step e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, ← mul_assoc (S.iL_bar e) S.dt (coboundary G S.phi_bar e),
          mul_comm (S.iL_bar e) S.dt, mul_assoc S.dt (S.iL_bar e) (coboundary G S.phi_bar e),
          mul_comm (S.iL_bar e) (coboundary G S.phi_bar e)]
    | inr hi0 =>
      rw [hi0, zero_mul, mul_zero, mul_zero]
  have h_branch : ∀ e : Fin E,
      S.dt * (coboundary G S.phi_bar e * S.i_bar e) =
        (((S.dt * (coboundary G S.phi_bar e * S.iC_bar e) +
           S.dt * (S.G_cond e * sq (coboundary G S.phi_bar e))) +
          S.dt * (coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))) +
         S.dt * (coboundary G S.phi_bar e * S.iL_bar e)) -
        S.dt * (coboundary G S.phi_bar e * S.iS_bar e) := by
    intro e
    have hR : coboundary G S.phi_bar e * S.iR_bar e =
                S.G_cond e * sq (coboundary G S.phi_bar e) := by
      unfold sq
      rw [S.h_ohm_bar e, ← mul_assoc, mul_comm (coboundary G S.phi_bar e) (S.G_cond e), mul_assoc]
    rw [S.h_channel_sum e, S.h_diode_bar e,
        mul_sub, mul_add, mul_add, mul_add, hR,
        mul_sub, mul_add, mul_add, mul_add]
  have h_zero_expand :
      (((finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iC_bar e)) +
         dualStepJoule S) + dualStepDiodeDiss S) +
       finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e))) -
      dualStepSourceWork S = 0 := by
    rw [← h_orth]
    unfold dot dualStepJoule dualStepDiodeDiss dualStepSourceWork
    rw [mul_finSum E S.dt (fun e => S.G_cond e * sq (coboundary G S.phi_bar e)),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e)),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.iS_bar e),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.i_bar e),
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_sub]
    exact (finSum_congr h_branch).symm
  have h_eq := sub_eq_zero_iff.mp h_zero_expand
  unfold dualNonlinearStored
  have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
    fun a b c d => (sub_add_sub_comm a c b d).symm
  rw [h_sub_pair, h_cap_diff, h_ind_diff]
  let IC := finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iC_bar e))
  let IL := finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e))
  let PJ := dualStepJoule S
  let PD := dualStepDiodeDiss S
  show ((IC + IL) + PJ) + PD = dualStepSourceWork S
  calc ((IC + IL) + PJ) + PD
    _ = ((IC + PJ) + PD) + IL := by
        rw [add_assoc IC IL PJ, add_comm IL PJ, ← add_assoc IC PJ IL,
            add_assoc (IC + PJ) IL PD, add_comm IL PD, ← add_assoc (IC + PJ) PD IL]
    _ = dualStepSourceWork S := h_eq

/-- **Theorem 13.2 (`dual_nonlinear_simulator_unconditional_decay`)**:
    For ANY isolated (`iS_bar = 0`) dual-nonlinear network (`q_C(v_C)` + `Φ_L(i_L)` + Shockley `i_D`)
    with `0 ≤ dt`, `0 ≤ G_cond e`, and `IsDriftDiffusionDiode (i_D e)`,
    `U_dual(k+1) ≤ U_dual(k)` holds UNCONDITIONALLY for EVERY step size `dt ≥ 0`! -/
theorem dual_nonlinear_simulator_unconditional_decay {V E : Nat} {G : CircuitGraph V E}
    (S : DualNonlinearSimulatorStep (F := F) G)
    (hdt : (0 : F) ≤ S.dt)
    (hG : ∀ e : Fin E, (0 : F) ≤ S.G_cond e)
    (hD : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    dualNonlinearStored S.U_C S.U_L S.vC_1 S.iL_1 -
    dualNonlinearStored S.U_C S.U_L S.vC_0 S.iL_0 ≤ 0 := by
  have h_src0 : dualStepSourceWork S = 0 := by
    unfold dualStepSourceWork
    have h0 : finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e) = 0 := by
      calc finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_src e, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_cons := (dual_nonlinear_simulator_emergent_conservation S).trans h_src0
  rw [add_assoc] at h_cons
  have h_neg :
      -(dualNonlinearStored S.U_C S.U_L S.vC_1 S.iL_1 -
        dualNonlinearStored S.U_C S.U_L S.vC_0 S.iL_0) =
        dualStepJoule S + dualStepDiodeDiss S :=
    (eq_neg_of_add_eq_zero h_cons).symm
  have hJ_nn : (0 : F) ≤ dualStepJoule S :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => mul_nonneg (hG e) (sq_nonneg _)))
  have hD_nn : (0 : F) ≤ dualStepDiodeDiss S :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => diode_nonneg_power (hD e) _))
  have h_tot_nn : (0 : F) ≤ dualStepJoule S + dualStepDiodeDiss S :=
    add_nonneg hJ_nn hD_nn
  rw [← h_neg] at h_tot_nn
  exact nonpos_of_neg_nonneg h_tot_nn

end DualNonlinearNetworkModule
