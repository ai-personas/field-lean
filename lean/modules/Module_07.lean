/-! ## Module 7: Discrete Midpoint Circuit Simulator — Emergent Exact Conservation & Nonsingularity -/

section DiscreteMidpointSimulator

variable {F : Type u} [OrderedField F]

/-- Discrete Implicit Midpoint step built EXCLUSIVELY from discretizing the raw experimental
    transport, induction, conduction, and nodal current continuity laws over step `dt : F`. -/
structure MidpointSimulatorStep {V E : Nat} (G : CircuitGraph V E) where
  dt      : F
  C       : Fin E → F
  L       : Fin E → F
  G_cond  : Fin E → F
  vC_0    : Fin E → F
  vC_1    : Fin E → F
  iL_0    : Fin E → F
  iL_1    : Fin E → F
  phi_mid : Fin V → F
  iC_mid  : Fin E → F
  iR_mid  : Fin E → F
  iL_mid  : Fin E → F
  vL_mid  : Fin E → F
  iS_mid  : Fin E → F
  i_mid   : Fin E → F
  h_iL_mid      : ∀ e : Fin E, iL_mid e = (iL_1 e + iL_0 e) / 2
  h_pot_mid     : ∀ e : Fin E, (vC_1 e + vC_0 e) / 2 = coboundary G phi_mid e
  h_channel_sum : ∀ e : Fin E, i_mid e = ((iC_mid e + iR_mid e) + iL_mid e) - iS_mid e
  h_continuity  : ∀ w : Fin V, divergence G i_mid w = 0
  h_cap_step    : ∀ e : Fin E, C e * (vC_1 e - vC_0 e) = dt * iC_mid e
  h_ind_step    : ∀ e : Fin E, L e * (iL_1 e - iL_0 e) = dt * vL_mid e
  h_ind_pot     : ∀ e : Fin E, vL_mid e = coboundary G phi_mid e ∨ iL_mid e = 0
  h_ohm_mid     : ∀ e : Fin E, iR_mid e = G_cond e * coboundary G phi_mid e

def storedQuadratic {E : Nat} (C L vC iL : Fin E → F) : F :=
  finSum E (fun e => (C e * sq (vC e)) / 2) +
  finSum E (fun e => (L e * sq (iL e)) / 2)

def stepJoule {V E : Nat} {G : CircuitGraph V E} (S : MidpointSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => S.G_cond e * sq (coboundary G S.phi_mid e))

def stepSourceWork {V E : Nat} {G : CircuitGraph V E} (S : MidpointSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_mid e * S.iS_mid e)

/-- **Theorem 7.1 (`simulator_emergent_discrete_conservation`)**:
    For EVERY step size `dt`, exact discrete energy conservation emerges with ZERO truncation
    error purely from the midpoint-discretized experimental laws! -/
theorem simulator_emergent_discrete_conservation {V E : Nat} {G : CircuitGraph V E}
    (S : MidpointSimulatorStep (F := F) G) :
    (storedQuadratic S.C S.L S.vC_1 S.iL_1 - storedQuadratic S.C S.L S.vC_0 S.iL_0) +
      stepJoule S = stepSourceWork S := by
  have h_orth : dot (coboundary G S.phi_mid) S.i_mid = 0 := by
    rw [discrete_green_gauss G S.phi_mid S.i_mid]
    exact dot_zero_right S.phi_mid (divergence G S.i_mid) S.h_continuity
  have h_dt_orth : S.dt * dot (coboundary G S.phi_mid) S.i_mid = 0 := by
    rw [h_orth, mul_zero]
  have h_cap_diff :
      finSum E (fun e => (S.C e * sq (S.vC_1 e)) / 2) -
      finSum E (fun e => (S.C e * sq (S.vC_0 e)) / 2) =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iC_mid e)) := by
    rw [← finSum_sub]
    apply finSum_congr
    intro e
    rw [midpoint_quadratic_diff (S.C e) (S.vC_1 e) (S.vC_0 e),
        S.h_cap_step e, S.h_pot_mid e,
        mul_assoc S.dt (S.iC_mid e) (coboundary G S.phi_mid e),
        mul_comm (S.iC_mid e) (coboundary G S.phi_mid e)]
  have h_ind_diff :
      finSum E (fun e => (S.L e * sq (S.iL_1 e)) / 2) -
      finSum E (fun e => (S.L e * sq (S.iL_0 e)) / 2) =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iL_mid e)) := by
    rw [← finSum_sub]
    apply finSum_congr
    intro e
    rw [midpoint_quadratic_diff (S.L e) (S.iL_1 e) (S.iL_0 e),
        S.h_ind_step e, ← S.h_iL_mid e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, mul_assoc S.dt (coboundary G S.phi_mid e) (S.iL_mid e)]
    | inr hi0 =>
      rw [hi0, mul_zero, mul_zero, mul_zero]
  have h_branch : ∀ e : Fin E,
      S.dt * (coboundary G S.phi_mid e * S.i_mid e) =
        ((S.dt * (coboundary G S.phi_mid e * S.iC_mid e) +
          S.dt * (S.G_cond e * sq (coboundary G S.phi_mid e))) +
         S.dt * (coboundary G S.phi_mid e * S.iL_mid e)) -
        S.dt * (coboundary G S.phi_mid e * S.iS_mid e) := by
    intro e
    have hR : coboundary G S.phi_mid e * S.iR_mid e =
                S.G_cond e * sq (coboundary G S.phi_mid e) := by
      unfold sq
      rw [S.h_ohm_mid e, ← mul_assoc, mul_comm (coboundary G S.phi_mid e) (S.G_cond e), mul_assoc]
    rw [S.h_channel_sum e, mul_sub, mul_add, mul_add, hR, mul_sub, mul_add, mul_add]
  have h_zero_expand :
      ((finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iC_mid e)) + stepJoule S) +
       finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iL_mid e))) -
      stepSourceWork S = 0 := by
    rw [← h_dt_orth]
    unfold dot stepJoule stepSourceWork
    rw [mul_finSum E S.dt (fun e => S.G_cond e * sq (coboundary G S.phi_mid e)),
        mul_finSum E S.dt (fun e => coboundary G S.phi_mid e * S.iS_mid e),
        mul_finSum E S.dt (fun e => coboundary G S.phi_mid e * S.i_mid e),
        ← finSum_add, ← finSum_add, ← finSum_sub]
    exact (finSum_congr h_branch).symm
  have h_eq := sub_eq_zero_iff.mp h_zero_expand
  unfold storedQuadratic
  have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) := by
    intro a b c d
    exact (sub_add_sub_comm a c b d).symm
  rw [h_sub_pair, h_cap_diff, h_ind_diff]
  calc (finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iC_mid e)) +
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iL_mid e))) + stepJoule S
    _ = (finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iC_mid e)) + stepJoule S) +
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iL_mid e)) := by
        rw [add_assoc,
            add_comm (finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iL_mid e))) (stepJoule S),
            ← add_assoc]
    _ = stepSourceWork S := h_eq

def cumTrajectorySum (d : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => cumTrajectorySum d k + d k

/-- **Theorem 7.2 (`simulator_trajectory_conservation`)**:
    Telescoping multi-step induction over `K : Nat` steps proves exact global conservation
    `(U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K` across arbitrary variable `dt_k`! -/
theorem simulator_trajectory_conservation
    (K : Nat) (U dJ dW : Nat → F)
    (h_step : ∀ k : Nat, (U (k + 1) - U k) + dJ k = dW k) :
    (U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K := by
  induction K with
  | zero =>
    show (U 0 - U 0) + 0 = 0
    rw [sub_self, add_zero]
  | succ k ih =>
    show (U (k + 1) - U 0) + (cumTrajectorySum dJ k + dJ k) = cumTrajectorySum dW k + dW k
    calc (U (k + 1) - U 0) + (cumTrajectorySum dJ k + dJ k)
      _ = ((U (k + 1) - U k) + (U k - U 0)) + (cumTrajectorySum dJ k + dJ k) := by
          rw [sub_add_sub_cancel (U (k + 1)) (U k) (U 0)]
      _ = ((U k - U 0) + cumTrajectorySum dJ k) + ((U (k + 1) - U k) + dJ k) := by
          rw [add_comm (U (k + 1) - U k) (U k - U 0), add_add_add_comm]
      _ = cumTrajectorySum dW k + dW k := by rw [ih, h_step k]

/-- **Theorem 7.3 (`simulator_step_denom_pos`)**:
    In the Two-Capacitor Implicit Midpoint step, the linear step matrix determinant/denominator
    `D(dt) = 4 * C1 * C2 * L + 2 * dt * C1 * C2 * R + dt^2 * (C1 + C2)` is STRICTLY POSITIVE
    (`0 < D`, hence `D ≠ 0`) for EVERY `dt > 0` under root-proved `C1, C2, L > 0, R ≥ 0`. -/
theorem simulator_step_denom_pos (p : LoopParams F) {dt : F} (hdt : (0 : F) < dt) :
    let D := (4 * (p.C1 * p.C2) * p.L + 2 * dt * (p.C1 * p.C2) * p.R) + sq dt * (p.C1 + p.C2)
    (0 : F) < D ∧ D ≠ 0 := by
  intro D
  have hC12 : (0 : F) < p.C1 * p.C2 := OrderedField.mul_pos p.hC1 p.hC2
  have h_term1 : (0 : F) < 4 * (p.C1 * p.C2) * p.L :=
    OrderedField.mul_pos (OrderedField.mul_pos four_pos hC12) p.hL
  have h_term2 : (0 : F) ≤ 2 * dt * (p.C1 * p.C2) * p.R :=
    mul_nonneg
      (le_of_lt (OrderedField.mul_pos (OrderedField.mul_pos two_pos hdt) hC12))
      p.hR
  have h_term3 : (0 : F) < sq dt * (p.C1 + p.C2) :=
    OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hdt)) (add_pos p.hC1 p.hC2)
  have hD_pos : (0 : F) < D :=
    add_pos (add_pos_of_pos_of_nonneg h_term1 h_term2) h_term3
  exact ⟨hD_pos, ne_of_gt hD_pos⟩

end DiscreteMidpointSimulator
