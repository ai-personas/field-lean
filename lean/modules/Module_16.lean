/-! ## Module 16: Unified Nonlinear Electromagnetic Network (`q_C(v_C)` + Hysteretic `Φ_L(i_L, z)` + Coupled Saturating Transformers + Shockley `i_D(v_D)`) -/

section UnifiedElectromagneticNetworkModule

variable {F : Type u} [OrderedField F]

/-- **Theorem 16.0 (`unified_tx_edge_to_port_power`)**:
    First-principles cochain incidence projection for `T` mutually coupled 2-port transformers
    mapped to graph edges via `priEdge, secEdge : Fin T → Fin E`.
    Proved purely by double-sum Fubini commutation (`finSum_comm`) and Kronecker delta collapse
    (`finSum_ite_eq`), with ZERO assumed global port-sum identities! -/
theorem unified_tx_edge_to_port_power {V E T : Nat}
    (G : CircuitGraph V E)
    (phi_bar : Fin V → F)
    (priEdge secEdge : Fin T → Fin E)
    (iTx1_bar iTx2_bar vTx1_bar vTx2_bar : Fin T → F)
    (iTx_bar : Fin E → F)
    (h_iTx_edge : ∀ e : Fin E,
      iTx_bar e = finSum T (fun t =>
        (if e = priEdge t then iTx1_bar t else 0) +
        (if e = secEdge t then iTx2_bar t else 0)))
    (h_vTx1_pot : ∀ t : Fin T, vTx1_bar t = coboundary G phi_bar (priEdge t))
    (h_vTx2_pot : ∀ t : Fin T, vTx2_bar t = coboundary G phi_bar (secEdge t)) :
    finSum E (fun e => coboundary G phi_bar e * iTx_bar e) =
      finSum T (fun t => vTx1_bar t * iTx1_bar t + vTx2_bar t * iTx2_bar t) := by
  have h_flip_ite : ∀ (e e0 : Fin E) (x : F),
      coboundary G phi_bar e * (if e = e0 then x else 0) =
        if e0 = e then coboundary G phi_bar e * x else 0 := by
    intro e e0 x
    rw [mul_ite_zero]
    cases (inferInstance : Decidable (e0 = e)) with
    | isTrue h => rw [if_pos h.symm, if_pos h]
    | isFalse h =>
      have hne : e ≠ e0 := fun heq => h heq.symm
      rw [if_neg hne, if_neg h]
  calc finSum E (fun e => coboundary G phi_bar e * iTx_bar e)
    _ = finSum E (fun e => finSum T (fun t =>
          (if priEdge t = e then coboundary G phi_bar e * iTx1_bar t else 0) +
          (if secEdge t = e then coboundary G phi_bar e * iTx2_bar t else 0))) := by
        apply finSum_congr
        intro e
        rw [h_iTx_edge e, mul_finSum T (coboundary G phi_bar e)]
        apply finSum_congr
        intro t
        rw [mul_add, h_flip_ite e (priEdge t) (iTx1_bar t), h_flip_ite e (secEdge t) (iTx2_bar t)]
    _ = finSum T (fun t => finSum E (fun e =>
          (if priEdge t = e then coboundary G phi_bar e * iTx1_bar t else 0) +
          (if secEdge t = e then coboundary G phi_bar e * iTx2_bar t else 0))) :=
        finSum_comm E T _
    _ = finSum T (fun t => vTx1_bar t * iTx1_bar t + vTx2_bar t * iTx2_bar t) := by
        apply finSum_congr
        intro t
        rw [finSum_add,
            finSum_ite_eq E (priEdge t) (fun e => coboundary G phi_bar e * iTx1_bar t),
            finSum_ite_eq E (secEdge t) (fun e => coboundary G phi_bar e * iTx2_bar t),
            ← h_vTx1_pot t, ← h_vTx2_pot t]

/-- Unified discrete nonlinear electromagnetic network step on `CircuitGraph V E` coupling:
    - Nonlinear ferroelectric/varactor capacitors `q_C e`, `U_C e`, `v_bar e` (`NonlinearCapLaw`),
    - Hysteretic / nonlinear single-winding ferromagnetic inductors with reversible energy
      `U_L_hyst e (iL, z)`, flux linkage `Phi_L_hyst e (iL, z)`, and step Barkhausen pinned-domain
      dissipation `q_hyst_step e`,
    - `T` mutually coupled 2-port saturating transformers mapped to graph edges `priEdge t` and
      `secEdge t` with coupled fluxes `Phi_tx1 t (i1, i2)`, `Phi_tx2 t (i1, i2)` and stored magnetic
      energy `U_tx t (i1, i2)`,
    - Ohmic conductances `G_cond e`, Shockley drift-diffusion p-n diodes `i_D e`, and external
      current sources `iS_bar e`,
    - Local node charge continuity `∀ w : Fin V, divergence G i_bar w = 0`,
    formulated with ZERO assumed global energy or port-conservation postulates! -/
structure UnifiedElectromagneticStep {V E T : Nat} (G : CircuitGraph V E) where
  dt          : F
  -- Edge nonlinear capacitor laws:
  q_C         : Fin E → (F → F)
  U_C         : Fin E → (F → F)
  v_bar       : Fin E → (F → F → F)
  -- Edge hysteretic / nonlinear single-winding inductor laws:
  Phi_L_hyst  : Fin E → (F → F → F)
  U_L_hyst    : Fin E → (F → F → F)
  q_hyst_step : Fin E → F
  -- T mutually coupled saturating 2-port transformers:
  priEdge     : Fin T → Fin E
  secEdge     : Fin T → Fin E
  Phi_tx1     : Fin T → (F → F → F)
  Phi_tx2     : Fin T → (F → F → F)
  U_tx        : Fin T → (F → F → F)
  -- Edge dissipative & resistive elements:
  G_cond      : Fin E → F
  i_D         : Fin E → (F → F)
  -- Endpoint states (step 0 and step 1):
  vC_0        : Fin E → F
  vC_1        : Fin E → F
  iL_0        : Fin E → F
  iL_1        : Fin E → F
  z_0         : Fin E → F
  z_1         : Fin E → F
  iTx1_0      : Fin T → F
  iTx1_1      : Fin T → F
  iTx2_0      : Fin T → F
  iTx2_1      : Fin T → F
  -- Step potential & branch/port currents:
  phi_bar     : Fin V → F
  iC_bar      : Fin E → F
  iR_bar      : Fin E → F
  iD_bar      : Fin E → F
  iL_bar      : Fin E → F
  vL_bar      : Fin E → F
  iTx1_bar    : Fin T → F
  iTx2_bar    : Fin T → F
  vTx1_bar    : Fin T → F
  vTx2_bar    : Fin T → F
  iTx_bar     : Fin E → F
  iS_bar      : Fin E → F
  i_bar       : Fin E → F
  -- Purely local constitutive, Faraday, & incidence equations (ZERO energy postulates!):
  h_cap_law     : ∀ e : Fin E, NonlinearCapLaw (q_C e) (U_C e) (v_bar e)
  h_vbar_pot    : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = coboundary G phi_bar e
  h_cap_step    : ∀ e : Fin E, q_C e (vC_1 e) - q_C e (vC_0 e) = dt * iC_bar e
  h_ind_work    : ∀ e : Fin E,
    iL_bar e * (Phi_L_hyst e (iL_1 e) (z_1 e) - Phi_L_hyst e (iL_0 e) (z_0 e)) =
      (U_L_hyst e (iL_1 e) (z_1 e) - U_L_hyst e (iL_0 e) (z_0 e)) + q_hyst_step e
  h_ind_step    : ∀ e : Fin E,
    Phi_L_hyst e (iL_1 e) (z_1 e) - Phi_L_hyst e (iL_0 e) (z_0 e) = dt * vL_bar e
  h_ind_pot     : ∀ e : Fin E, vL_bar e = coboundary G phi_bar e ∨ iL_bar e = 0
  h_iTx_edge    : ∀ e : Fin E,
    iTx_bar e = finSum T (fun t =>
      (if e = priEdge t then iTx1_bar t else 0) +
      (if e = secEdge t then iTx2_bar t else 0))
  h_vTx1_pot    : ∀ t : Fin T, vTx1_bar t = coboundary G phi_bar (priEdge t)
  h_vTx2_pot    : ∀ t : Fin T, vTx2_bar t = coboundary G phi_bar (secEdge t)
  h_tx1_step    : ∀ t : Fin T,
    Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t) = dt * vTx1_bar t
  h_tx2_step    : ∀ t : Fin T,
    Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t) = dt * vTx2_bar t
  h_tx_grad     : ∀ t : Fin T,
    iTx1_bar t * (Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t)) +
    iTx2_bar t * (Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t)) =
      U_tx t (iTx1_1 t) (iTx2_1 t) - U_tx t (iTx1_0 t) (iTx2_0 t)
  h_ohm_bar     : ∀ e : Fin E, iR_bar e = G_cond e * coboundary G phi_bar e
  h_diode_bar   : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_bar e)
  h_channel_sum : ∀ e : Fin E,
    i_bar e = ((((iC_bar e + iR_bar e) + iD_bar e) + iL_bar e) + iTx_bar e) - iS_bar e
  h_continuity  : ∀ w : Fin V, divergence G i_bar w = 0

/-- Total reversible electromagnetic stored energy
    `E_stored = ∑_e U_C(v_C) + ∑_e U_L_hyst(i_L, z) + ∑_t U_tx(i1, i2)`. -/
def unifiedElectromagneticStored {E T : Nat}
    (U_C : Fin E → (F → F))
    (U_L_hyst : Fin E → (F → F → F))
    (U_tx : Fin T → (F → F → F))
    (vC iL z : Fin E → F)
    (iTx1 iTx2 : Fin T → F) : F :=
  (finSum E (fun e => U_C e (vC e)) +
   finSum E (fun e => U_L_hyst e (iL e) (z e))) +
  finSum T (fun t => U_tx t (iTx1 t) (iTx2 t))

def unifiedStepJoule {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G) : F :=
  S.dt * finSum E (fun e => S.G_cond e * sq (coboundary G S.phi_bar e))

def unifiedStepDiodeDiss {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))

def unifiedStepBarkhausen {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G) : F :=
  finSum E (fun e => S.q_hyst_step e)

def unifiedStepSourceWork {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)

/-- **Theorem 16.1 (`unified_electromagnetic_emergent_conservation`)**:
    From `discrete_green_gauss` and local edge/port constitutive + Faraday laws ALONE
    (zero assumed energy postulates!), exact discrete energy conservation holds for EVERY `dt`:
    `(((E_stored_1 - E_stored_0) + Q_Joule) + Q_Diode) + Q_Barkhausen = W_Source`. -/
theorem unified_electromagnetic_emergent_conservation {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G) :
    (((unifiedElectromagneticStored S.U_C S.U_L_hyst S.U_tx
         S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1 -
       unifiedElectromagneticStored S.U_C S.U_L_hyst S.U_tx
         S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0) +
      unifiedStepJoule S) +
     unifiedStepDiodeDiss S) +
    unifiedStepBarkhausen S = unifiedStepSourceWork S := by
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
      (finSum E (fun e => S.U_L_hyst e (S.iL_1 e) (S.z_1 e)) -
       finSum E (fun e => S.U_L_hyst e (S.iL_0 e) (S.z_0 e))) +
      unifiedStepBarkhausen S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e)) := by
    unfold unifiedStepBarkhausen
    rw [← finSum_sub, ← finSum_add]
    apply finSum_congr
    intro e
    rw [← S.h_ind_work e, S.h_ind_step e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, ← mul_assoc (S.iL_bar e) S.dt (coboundary G S.phi_bar e),
          mul_comm (S.iL_bar e) S.dt, mul_assoc S.dt (S.iL_bar e) (coboundary G S.phi_bar e),
          mul_comm (S.iL_bar e) (coboundary G S.phi_bar e)]
    | inr hi0 =>
      rw [hi0, zero_mul, mul_zero, mul_zero]
  have h_tx_diff :
      finSum T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)) -
      finSum T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t)) =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iTx_bar e)) := by
    calc finSum T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)) -
         finSum T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t))
      _ = finSum T (fun t =>
            S.dt * (S.vTx1_bar t * S.iTx1_bar t + S.vTx2_bar t * S.iTx2_bar t)) := by
          rw [← finSum_sub]
          apply finSum_congr
          intro t
          rw [← S.h_tx_grad t, S.h_tx1_step t, S.h_tx2_step t, mul_add,
              ← mul_assoc (S.iTx1_bar t) S.dt (S.vTx1_bar t),
              mul_comm (S.iTx1_bar t) S.dt,
              mul_assoc S.dt (S.iTx1_bar t) (S.vTx1_bar t),
              mul_comm (S.iTx1_bar t) (S.vTx1_bar t),
              ← mul_assoc (S.iTx2_bar t) S.dt (S.vTx2_bar t),
              mul_comm (S.iTx2_bar t) S.dt,
              mul_assoc S.dt (S.iTx2_bar t) (S.vTx2_bar t),
              mul_comm (S.iTx2_bar t) (S.vTx2_bar t)]
      _ = S.dt * finSum T (fun t =>
            S.vTx1_bar t * S.iTx1_bar t + S.vTx2_bar t * S.iTx2_bar t) :=
          (mul_finSum T S.dt _).symm
      _ = S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.iTx_bar e) := by
          rw [← unified_tx_edge_to_port_power G S.phi_bar S.priEdge S.secEdge
                S.iTx1_bar S.iTx2_bar S.vTx1_bar S.vTx2_bar S.iTx_bar
                S.h_iTx_edge S.h_vTx1_pot S.h_vTx2_pot]
      _ = finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iTx_bar e)) :=
          mul_finSum E S.dt _
  have h_branch : ∀ e : Fin E,
      S.dt * (coboundary G S.phi_bar e * S.i_bar e) =
        ((((S.dt * (coboundary G S.phi_bar e * S.iC_bar e) +
            S.dt * (S.G_cond e * sq (coboundary G S.phi_bar e))) +
           S.dt * (coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))) +
          S.dt * (coboundary G S.phi_bar e * S.iL_bar e)) +
         S.dt * (coboundary G S.phi_bar e * S.iTx_bar e)) -
        S.dt * (coboundary G S.phi_bar e * S.iS_bar e) := by
    intro e
    have hR : coboundary G S.phi_bar e * S.iR_bar e =
                S.G_cond e * sq (coboundary G S.phi_bar e) := by
      unfold sq
      rw [S.h_ohm_bar e, ← mul_assoc, mul_comm (coboundary G S.phi_bar e) (S.G_cond e), mul_assoc]
    rw [S.h_channel_sum e, S.h_diode_bar e,
        mul_sub, mul_add, mul_add, mul_add, mul_add, hR,
        mul_sub, mul_add, mul_add, mul_add, mul_add]
  have h_zero_expand :
      ((((finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iC_bar e)) +
          unifiedStepJoule S) +
         unifiedStepDiodeDiss S) +
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e))) +
       finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iTx_bar e))) -
      unifiedStepSourceWork S = 0 := by
    rw [← h_orth]
    unfold dot unifiedStepJoule unifiedStepDiodeDiss unifiedStepSourceWork
    rw [mul_finSum E S.dt (fun e => S.G_cond e * sq (coboundary G S.phi_bar e)),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e)),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.iS_bar e),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.i_bar e),
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_sub]
    exact (finSum_congr h_branch).symm
  have h_eq := sub_eq_zero_iff.mp h_zero_expand
  rw [← h_cap_diff, ← h_ind_diff, ← h_tx_diff] at h_eq
  unfold unifiedElectromagneticStored
  have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
    fun a b c d => (sub_add_sub_comm a c b d).symm
  rw [h_sub_pair, h_sub_pair]
  let DU_C := finSum E (fun e => S.U_C e (S.vC_1 e)) - finSum E (fun e => S.U_C e (S.vC_0 e))
  let DU_L := finSum E (fun e => S.U_L_hyst e (S.iL_1 e) (S.z_1 e)) -
              finSum E (fun e => S.U_L_hyst e (S.iL_0 e) (S.z_0 e))
  let DU_T := finSum T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)) -
              finSum T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t))
  let QJ := unifiedStepJoule S
  let QD := unifiedStepDiodeDiss S
  let QB := unifiedStepBarkhausen S
  show (((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) = unifiedStepSourceWork S
  calc (((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB)
    _ = ((((DU_C + DU_L) + QJ) + DU_T) + QD) + QB := by
        rw [add_assoc (DU_C + DU_L) DU_T QJ, add_comm DU_T QJ, ← add_assoc (DU_C + DU_L) QJ DU_T]
    _ = ((((DU_C + DU_L) + QJ) + QD) + DU_T) + QB := by
        rw [add_assoc ((DU_C + DU_L) + QJ) DU_T QD, add_comm DU_T QD,
            ← add_assoc ((DU_C + DU_L) + QJ) QD DU_T]
    _ = ((((DU_C + DU_L) + QJ) + QD) + QB) + DU_T := by
        rw [add_assoc (((DU_C + DU_L) + QJ) + QD) DU_T QB, add_comm DU_T QB,
            ← add_assoc (((DU_C + DU_L) + QJ) + QD) QB DU_T]
    _ = (((DU_C + QJ) + QD) + (DU_L + QB)) + DU_T := by
        rw [add_assoc DU_C DU_L QJ, add_comm DU_L QJ, ← add_assoc DU_C QJ DU_L,
            add_assoc (DU_C + QJ) DU_L QD, add_comm DU_L QD, ← add_assoc (DU_C + QJ) QD DU_L,
            add_assoc ((DU_C + QJ) + QD) DU_L QB]
    _ = unifiedStepSourceWork S := h_eq

/-- **Theorem 16.2 (`unified_electromagnetic_unconditional_decay`)**:
    For ANY isolated unified electromagnetic network (`∀ e, iS_bar e = 0`) with `0 ≤ dt`,
    `∀ e, 0 ≤ G_cond e`, `∀ e, IsDriftDiffusionDiode (i_D e)`, and `∀ e, 0 ≤ q_hyst_step e`,
    total reversible stored energy `E_stored` decays unconditionally (`E_stored_1 - E_stored_0 ≤ 0`)
    for EVERY step size `dt ≥ 0`! -/
theorem unified_electromagnetic_unconditional_decay {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G)
    (hdt : (0 : F) ≤ S.dt)
    (hG : ∀ e : Fin E, (0 : F) ≤ S.G_cond e)
    (hD : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    unifiedElectromagneticStored S.U_C S.U_L_hyst S.U_tx
      S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1 -
    unifiedElectromagneticStored S.U_C S.U_L_hyst S.U_tx
      S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0 ≤ 0 := by
  have h_src0 : unifiedStepSourceWork S = 0 := by
    unfold unifiedStepSourceWork
    have h0 : finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e) = 0 := by
      calc finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_src e, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_cons := (unified_electromagnetic_emergent_conservation S).trans h_src0
  let DE :=
    unifiedElectromagneticStored S.U_C S.U_L_hyst S.U_tx
      S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1 -
    unifiedElectromagneticStored S.U_C S.U_L_hyst S.U_tx
      S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0
  have h_assoc :
      DE + ((unifiedStepJoule S + unifiedStepDiodeDiss S) + unifiedStepBarkhausen S) = 0 := by
    calc DE + ((unifiedStepJoule S + unifiedStepDiodeDiss S) + unifiedStepBarkhausen S)
      _ = (DE + (unifiedStepJoule S + unifiedStepDiodeDiss S)) + unifiedStepBarkhausen S :=
          (add_assoc DE (unifiedStepJoule S + unifiedStepDiodeDiss S) (unifiedStepBarkhausen S)).symm
      _ = ((DE + unifiedStepJoule S) + unifiedStepDiodeDiss S) + unifiedStepBarkhausen S := by
          rw [← add_assoc DE (unifiedStepJoule S) (unifiedStepDiodeDiss S)]
      _ = 0 := h_cons
  have h_neg :
      -DE = (unifiedStepJoule S + unifiedStepDiodeDiss S) + unifiedStepBarkhausen S :=
    (eq_neg_of_add_eq_zero h_assoc).symm
  have hJ_nn : (0 : F) ≤ unifiedStepJoule S :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => mul_nonneg (hG e) (sq_nonneg _)))
  have hD_nn : (0 : F) ≤ unifiedStepDiodeDiss S :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => diode_nonneg_power (hD e) _))
  have hB_nn : (0 : F) ≤ unifiedStepBarkhausen S :=
    finSum_nonneg E _ hB
  have h_tot_nn :
      (0 : F) ≤ (unifiedStepJoule S + unifiedStepDiodeDiss S) + unifiedStepBarkhausen S :=
    add_nonneg (add_nonneg hJ_nn hD_nn) hB_nn
  rw [← h_neg] at h_tot_nn
  exact nonpos_of_neg_nonneg h_tot_nn

end UnifiedElectromagneticNetworkModule
