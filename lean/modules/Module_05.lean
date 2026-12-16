/-! ## Module 5: General Multi-Branch Network — Emergent Quadratic Power & Conservation -/

section GeneralNetworkEmergence

variable {F : Type u} [OrderedField F]

/-- General multi-branch network over `CircuitGraph V E` constructed strictly from local node
    continuity + Coulomb + Faraday/Biot-Savart + Ohm branch laws (ZERO energy hypothesis!). -/
structure RawNetworkDynamics {V E : Nat} (G : CircuitGraph V E) where
  C      : Fin E → F
  L      : Fin E → F
  G_cond : Fin E → F
  phi    : Fin V → F
  v_C    : Fin E → F
  dv_C   : Fin E → F
  i_C    : Fin E → F
  i_R    : Fin E → F
  i_L    : Fin E → F
  di_L   : Fin E → F
  dPhi_L : Fin E → F
  i_src  : Fin E → F
  i_tot  : Fin E → F
  h_channel_sum : ∀ e : Fin E, i_tot e = ((i_C e + i_R e) + i_L e) - i_src e
  h_continuity  : ∀ w : Fin V, divergence G i_tot w = 0
  h_potential_C : ∀ e : Fin E, v_C e = coboundary G phi e
  h_coulomb     : ∀ e : Fin E, i_C e = C e * dv_C e
  h_ohm         : ∀ e : Fin E, i_R e = G_cond e * v_C e
  h_faraday_ind : ∀ e : Fin E, coboundary G phi e = dPhi_L e ∨ i_L e = 0
  h_biot_savart : ∀ e : Fin E, dPhi_L e = L e * di_L e

def dQ_stored {V E : Nat} {G : CircuitGraph V E} (N : RawNetworkDynamics (F := F) G) : F :=
  finSum E (fun e => N.C e * N.v_C e * N.dv_C e) +
  finSum E (fun e => N.L e * N.i_L e * N.di_L e)

def P_joule {V E : Nat} {G : CircuitGraph V E} (N : RawNetworkDynamics (F := F) G) : F :=
  finSum E (fun e => N.G_cond e * sq (N.v_C e))

def P_source {V E : Nat} {G : CircuitGraph V E} (N : RawNetworkDynamics (F := F) G) : F :=
  finSum E (fun e => N.v_C e * N.i_src e)

/-- **Emergent General Network Conservation Theorem (`emergent_network_power_balance`)**:
    Without assuming any energy principle, `dQ_stored + P_joule = P_source` emerges directly
    from local node charge continuity + Coulomb + Faraday/Biot-Savart + Ohm laws! -/
theorem emergent_network_power_balance {V E : Nat} {G : CircuitGraph V E}
    (N : RawNetworkDynamics (F := F) G) :
    dQ_stored N + P_joule N = P_source N := by
  have h_orth : dot (coboundary G N.phi) N.i_tot = 0 := by
    rw [discrete_green_gauss G N.phi N.i_tot]
    exact dot_zero_right N.phi (divergence G N.i_tot) N.h_continuity
  have h_term : ∀ e : Fin E,
      coboundary G N.phi e * N.i_tot e =
        ((N.C e * N.v_C e * N.dv_C e + N.G_cond e * sq (N.v_C e)) +
         N.L e * N.i_L e * N.di_L e) - (N.v_C e * N.i_src e) := by
    intro e
    have hv : coboundary G N.phi e = N.v_C e := (N.h_potential_C e).symm
    have hC_term : N.v_C e * N.i_C e = N.C e * N.v_C e * N.dv_C e := by
      rw [N.h_coulomb e, ← mul_assoc, mul_comm (N.v_C e) (N.C e)]
    have hR_term : N.v_C e * N.i_R e = N.G_cond e * sq (N.v_C e) := by
      unfold sq
      rw [N.h_ohm e, ← mul_assoc, mul_comm (N.v_C e) (N.G_cond e), mul_assoc]
    have hL_term : coboundary G N.phi e * N.i_L e = N.L e * N.i_L e * N.di_L e := by
      cases N.h_faraday_ind e with
      | inl hphi =>
        rw [hphi, N.h_biot_savart e, mul_comm (N.L e * N.di_L e) (N.i_L e),
            ← mul_assoc, mul_comm (N.i_L e) (N.L e)]
      | inr hi0 =>
        rw [hi0, mul_zero, mul_zero, zero_mul]
    calc coboundary G N.phi e * N.i_tot e
      _ = coboundary G N.phi e * (((N.i_C e + N.i_R e) + N.i_L e) - N.i_src e) := by
          rw [N.h_channel_sum e]
      _ = (coboundary G N.phi e * (N.i_C e + N.i_R e) + coboundary G N.phi e * N.i_L e) -
          coboundary G N.phi e * N.i_src e := by
          rw [mul_sub, mul_add]
      _ = ((N.v_C e * N.i_C e + N.v_C e * N.i_R e) + coboundary G N.phi e * N.i_L e) -
          (N.v_C e * N.i_src e) := by
          rw [hv, mul_add, ← hv]
      _ = ((N.C e * N.v_C e * N.dv_C e + N.G_cond e * sq (N.v_C e)) +
           N.L e * N.i_L e * N.di_L e) - (N.v_C e * N.i_src e) := by
          rw [hC_term, hR_term, hL_term]
  have h_sum_zero :
      ((finSum E (fun e => N.C e * N.v_C e * N.dv_C e) + P_joule N) +
       finSum E (fun e => N.L e * N.i_L e * N.di_L e)) - P_source N = 0 := by
    rw [← h_orth]
    unfold dot P_joule P_source
    rw [← finSum_add, ← finSum_add, ← finSum_sub]
    exact (finSum_congr h_term).symm
  have h_eq :
      (finSum E (fun e => N.C e * N.v_C e * N.dv_C e) + P_joule N) +
      finSum E (fun e => N.L e * N.i_L e * N.di_L e) = P_source N :=
    sub_eq_zero_iff.mp h_sum_zero
  unfold dQ_stored
  calc (finSum E (fun e => N.C e * N.v_C e * N.dv_C e) +
        finSum E (fun e => N.L e * N.i_L e * N.di_L e)) + P_joule N
    _ = (finSum E (fun e => N.C e * N.v_C e * N.dv_C e) + P_joule N) +
        finSum E (fun e => N.L e * N.i_L e * N.di_L e) := by
        rw [add_assoc, add_comm (finSum E (fun e => N.L e * N.i_L e * N.di_L e)) (P_joule N), ← add_assoc]
    _ = P_source N := h_eq

/-- **Emergent Passive Decay**: When external sources vanish (`i_src = 0`) and `0 ≤ G_cond e`,
    `dQ_stored N ≤ 0` emerges automatically! -/
theorem emergent_passive_decay {V E : Nat} {G : CircuitGraph V E}
    (N : RawNetworkDynamics (F := F) G)
    (hG : ∀ e : Fin E, (0 : F) ≤ N.G_cond e)
    (h_no_src : ∀ e : Fin E, N.i_src e = 0) :
    dQ_stored N ≤ 0 := by
  have h_src0 : P_source N = 0 := by
    unfold P_source
    calc finSum E (fun e => N.v_C e * N.i_src e)
      _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_src e, mul_zero])
      _ = 0 := finSum_zero E
  have h_bal : dQ_stored N + P_joule N = 0 :=
    (emergent_network_power_balance N).trans h_src0
  have h_neg : -(dQ_stored N) = P_joule N :=
    (eq_neg_of_add_eq_zero h_bal).symm
  have h_joule_nn : (0 : F) ≤ P_joule N :=
    finSum_nonneg E _ (fun e => mul_nonneg (hG e) (sq_nonneg (N.v_C e)))
  rw [← h_neg] at h_joule_nn
  exact nonpos_of_neg_nonneg h_joule_nn

end GeneralNetworkEmergence
