/-! ## Module 10: Nonlinear Multi-Node Discrete-Gradient & Shockley Simulator Conservation + Uniqueness -/

section NonlinearNetworkSimulatorModule

variable {F : Type u} [OrderedField F]

/-- Multi-branch discrete nonlinear circuit step on `CircuitGraph V E` combining:
    - Nonlinear capacitors `q_C e` (`NonlinearCapLaw (q_C e) (U_C e) (v_bar e)`),
    - Inductors `L e`,
    - Linear conductances `G_cond e`,
    - Nonlinear drift-diffusion Shockley p-n diodes `i_D e`,
    - External current sources `iS_bar e`, and
    - Nodal current continuity `divergence G i_bar w = 0`. -/
structure NonlinearSimulatorStep {V E : Nat} (G : CircuitGraph V E) where
  dt      : F
  q_C     : Fin E → (F → F)
  U_C     : Fin E → (F → F)
  v_bar   : Fin E → (F → F → F)
  L       : Fin E → F
  G_cond  : Fin E → F
  i_D     : Fin E → (F → F)
  vC_0    : Fin E → F
  vC_1    : Fin E → F
  iL_0    : Fin E → F
  iL_1    : Fin E → F
  phi_bar : Fin V → F
  iC_bar  : Fin E → F
  iR_bar  : Fin E → F
  iD_bar  : Fin E → F
  iL_bar  : Fin E → F
  vL_bar  : Fin E → F
  iS_bar  : Fin E → F
  i_bar   : Fin E → F
  -- Raw discretized branch & incidence equations (ZERO energy hypothesis!):
  h_cap_law     : ∀ e : Fin E, NonlinearCapLaw (q_C e) (U_C e) (v_bar e)
  h_iL_bar      : ∀ e : Fin E, iL_bar e = (iL_1 e + iL_0 e) / 2
  h_vbar_pot    : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = coboundary G phi_bar e
  h_channel_sum : ∀ e : Fin E, i_bar e = (((iC_bar e + iR_bar e) + iD_bar e) + iL_bar e) - iS_bar e
  h_continuity  : ∀ w : Fin V, divergence G i_bar w = 0
  h_cap_step    : ∀ e : Fin E, q_C e (vC_1 e) - q_C e (vC_0 e) = dt * iC_bar e
  h_ind_step    : ∀ e : Fin E, L e * (iL_1 e - iL_0 e) = dt * vL_bar e
  h_ind_pot     : ∀ e : Fin E, vL_bar e = coboundary G phi_bar e ∨ iL_bar e = 0
  h_ohm_bar     : ∀ e : Fin E, iR_bar e = G_cond e * coboundary G phi_bar e
  h_diode_bar   : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_bar e)

def nonlinearStored {E : Nat} (U_C : Fin E → (F → F)) (L vC iL : Fin E → F) : F :=
  finSum E (fun e => U_C e (vC e)) + finSum E (fun e => (L e * sq (iL e)) / 2)

def nonlinearStepJoule {V E : Nat} {G : CircuitGraph V E}
    (S : NonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => S.G_cond e * sq (coboundary G S.phi_bar e))

def nonlinearStepDiodeDiss {V E : Nat} {G : CircuitGraph V E}
    (S : NonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))

def nonlinearStepSourceWork {V E : Nat} {G : CircuitGraph V E}
    (S : NonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)

/-- **Theorem 10.1 (`nonlinear_simulator_emergent_conservation`)**:
    For EVERY step size `dt`, exact discrete conservation of the nonlinear Legendre + magnetic
    stored quantity plus resistive Joule heat and Shockley p-n junction dissipation EMERGES
    with ZERO truncation error! -/
theorem nonlinear_simulator_emergent_conservation {V E : Nat} {G : CircuitGraph V E}
    (S : NonlinearSimulatorStep (F := F) G) :
    ((nonlinearStored S.U_C S.L S.vC_1 S.iL_1 - nonlinearStored S.U_C S.L S.vC_0 S.iL_0) +
      nonlinearStepJoule S) + nonlinearStepDiodeDiss S = nonlinearStepSourceWork S := by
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
      finSum E (fun e => (S.L e * sq (S.iL_1 e)) / 2) -
      finSum E (fun e => (S.L e * sq (S.iL_0 e)) / 2) =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e)) := by
    rw [← finSum_sub]
    apply finSum_congr
    intro e
    rw [midpoint_quadratic_diff (S.L e) (S.iL_1 e) (S.iL_0 e),
        S.h_ind_step e, ← S.h_iL_bar e]
    cases S.h_ind_pot e with
    | inl hv => rw [hv, mul_assoc S.dt (coboundary G S.phi_bar e) (S.iL_bar e)]
    | inr hi0 => rw [hi0, mul_zero, mul_zero, mul_zero]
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
         nonlinearStepJoule S) + nonlinearStepDiodeDiss S) +
       finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e))) -
      nonlinearStepSourceWork S = 0 := by
    rw [← h_orth]
    unfold dot nonlinearStepJoule nonlinearStepDiodeDiss nonlinearStepSourceWork
    rw [mul_finSum E S.dt (fun e => S.G_cond e * sq (coboundary G S.phi_bar e)),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e)),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.iS_bar e),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.i_bar e),
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_sub]
    exact (finSum_congr h_branch).symm
  have h_eq := sub_eq_zero_iff.mp h_zero_expand
  unfold nonlinearStored
  have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
    fun a b c d => (sub_add_sub_comm a c b d).symm
  rw [h_sub_pair, h_cap_diff, h_ind_diff]
  let IC := finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iC_bar e))
  let IL := finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e))
  let PJ := nonlinearStepJoule S
  let PD := nonlinearStepDiodeDiss S
  show ((IC + IL) + PJ) + PD = nonlinearStepSourceWork S
  calc ((IC + IL) + PJ) + PD
    _ = ((IC + PJ) + PD) + IL := by
        rw [add_assoc IC IL PJ, add_comm IL PJ, ← add_assoc IC PJ IL,
            add_assoc (IC + PJ) IL PD, add_comm IL PD, ← add_assoc (IC + PJ) PD IL]
    _ = nonlinearStepSourceWork S := h_eq

/-- **Theorem 10.2 (`nonlinear_simulator_unconditional_decay`)**:
    For ANY isolated (`iS_bar = 0`) nonlinear RLC + Shockley-diode network with `0 ≤ dt`,
    `0 ≤ G_cond e`, and `IsDriftDiffusionDiode (i_D e)`, `U_nonlinear(k+1) ≤ U_nonlinear(k)`
    holds UNCONDITIONALLY for EVERY step size `dt ≥ 0`! -/
theorem nonlinear_simulator_unconditional_decay {V E : Nat} {G : CircuitGraph V E}
    (S : NonlinearSimulatorStep (F := F) G)
    (hdt : (0 : F) ≤ S.dt)
    (hG : ∀ e : Fin E, (0 : F) ≤ S.G_cond e)
    (hD : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    nonlinearStored S.U_C S.L S.vC_1 S.iL_1 - nonlinearStored S.U_C S.L S.vC_0 S.iL_0 ≤ 0 := by
  have h_src0 : nonlinearStepSourceWork S = 0 := by
    unfold nonlinearStepSourceWork
    have h0 : finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e) = 0 := by
      calc finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_src e, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_cons := (nonlinear_simulator_emergent_conservation S).trans h_src0
  rw [add_assoc] at h_cons
  have h_neg :
      -(nonlinearStored S.U_C S.L S.vC_1 S.iL_1 - nonlinearStored S.U_C S.L S.vC_0 S.iL_0) =
        nonlinearStepJoule S + nonlinearStepDiodeDiss S :=
    (eq_neg_of_add_eq_zero h_cons).symm
  have hJ_nn : (0 : F) ≤ nonlinearStepJoule S :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => mul_nonneg (hG e) (sq_nonneg _)))
  have hD_nn : (0 : F) ≤ nonlinearStepDiodeDiss S :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => diode_nonneg_power (hD e) _))
  have h_tot_nn : (0 : F) ≤ nonlinearStepJoule S + nonlinearStepDiodeDiss S :=
    add_nonneg hJ_nn hD_nn
  rw [← h_neg] at h_tot_nn
  exact nonpos_of_neg_nonneg h_tot_nn

/-- **Theorem 10.3 (`nonlinear_newton_step_unique` & `nonlinear_newton_jacobian_pos`)**:
    Strict monotonicity of `qCubic` + `Shockley` guarantees global uniqueness of the nonlinear
    step root and strict positivity (`J ≠ 0`) of the Newton-Raphson tangent slope! -/
theorem nonlinear_newton_step_unique {F_step : F → F}
    (h_strict : ∀ x y : F, x < y → F_step x < F_step y)
    {va vb : F} (ha : F_step va = 0) (hb : F_step vb = 0) :
    va = vb := by
  cases OrderedField.lt_trichotomy va vb with
  | inl hlt =>
    have h1 := h_strict va vb hlt
    rw [ha, hb] at h1
    exact False.elim (OrderedField.lt_irrefl 0 h1)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have h2 := h_strict vb va hgt
      rw [ha, hb] at h2
      exact False.elim (OrderedField.lt_irrefl 0 h2)

theorem nonlinear_newton_jacobian_pos {C0 alpha G g_D dt : F} (v : F)
    (hC0 : (0 : F) < C0) (ha : (0 : F) ≤ alpha)
    (hG : (0 : F) ≤ G) (hgD : (0 : F) ≤ g_D) (hdt : (0 : F) < dt) :
    let J_slope := (C0 + (3 * alpha) * sq v) + dt * (G + g_D)
    (0 : F) < J_slope ∧ J_slope ≠ 0 := by
  intro J_slope
  have h_cap_pos : (0 : F) < C0 + (3 * alpha) * sq v :=
    add_pos_of_pos_of_nonneg hC0
      (mul_nonneg (mul_nonneg (le_of_lt three_pos) ha) (sq_nonneg v))
  have h_diss_nn : (0 : F) ≤ dt * (G + g_D) :=
    mul_nonneg (le_of_lt hdt) (add_nonneg hG hgD)
  have hJ : (0 : F) < J_slope := add_pos_of_pos_of_nonneg h_cap_pos h_diss_nn
  exact ⟨hJ, ne_of_gt hJ⟩

end NonlinearNetworkSimulatorModule
