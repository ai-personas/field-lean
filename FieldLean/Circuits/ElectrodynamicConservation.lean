import FieldLean.Algebra.OrderedAndFiniteFields

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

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
    - Local node charge continuity `∀ w : Fin V, divergence G i_bar w = 0`.
    Global port energy conservation is derived (not postulated globally) from the per-branch
    discrete-gradient energy-balance hypotheses (`h_cap_law`, `h_ind_work`, `h_tx_grad`) combined
    with KCL/KVL orthogonality (`discrete_green_gauss`). -/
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


/-! ## Module 17: Distributed Telegrapher Transmission Lines, Coaxial Weber-Kohlrausch Invariance, & Discrete Poynting Wave Conservation -/

section TelegrapherTransmissionLineModule

variable {F : Type u} [OrderedField F]

/-- **Theorem 17.1 (`coaxial_weber_kohlrausch_invariance`)**:
    Given magnetic permeability `0 < mu0`, dielectric permittivity `0 < eps`, and coaxial cross-section
    geometry logarithm `0 < geom_log` (`ln(b/a) / (2π)`), define per-unit-length inductance
    `l_pul := mu0 * geom_log` and per-unit-length capacitance `c_pul := eps / geom_log`. Then:
    - `0 < l_pul` and `0 < c_pul`,
    - Exact Weber-Kohlrausch geometry-independent wave-speed reciprocal product `l_pul * c_pul = mu0 * eps`
      (proving `v_wave² = (l_pul * c_pul)⁻¹ = (mu0 * eps)⁻¹` is independent of wire/coax radius ratio!),
    - Strictly positive squared surge impedance `0 < l_pul / c_pul`. -/
theorem coaxial_weber_kohlrausch_invariance {mu0 eps geom_log : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps) (h_geom : (0 : F) < geom_log) :
    let l_pul := mu0 * geom_log
    let c_pul := eps / geom_log
    (0 : F) < l_pul ∧
    (0 : F) < c_pul ∧
    l_pul * c_pul = mu0 * eps ∧
    (0 : F) < l_pul / c_pul := by
  intro l_pul c_pul
  have hl : (0 : F) < l_pul := OrderedField.mul_pos h_mu0 h_geom
  have hc : (0 : F) < c_pul := div_pos h_eps h_geom
  have h_geom_ne : geom_log ≠ 0 := ne_of_gt h_geom
  have h_wk : l_pul * c_pul = mu0 * eps := by
    show (mu0 * geom_log) * (eps / geom_log) = mu0 * eps
    calc (mu0 * geom_log) * (eps / geom_log)
      _ = mu0 * (geom_log * (eps / geom_log)) := mul_assoc mu0 geom_log (eps / geom_log)
      _ = mu0 * eps := by rw [mul_div_cancel_left eps h_geom_ne]
  have h_z0_sq : (0 : F) < l_pul / c_pul := div_pos hl hc
  exact ⟨hl, hc, h_wk, h_z0_sq⟩

/-- **Theorem 17.2 (`telegrapher_cell_poynting_step`)**:
    For a single discrete T/L-section Maxwell waveguide cell `(dL, dC, dR, dG, dt)` obeying ONLY
    the Implicit Midpoint Faraday induction law
      `dL * (iL_1 - iL_0) = dt * ((v_in - v_C_bar) - dR * iL_bar)` (`iL_bar = (iL_1 + iL_0) / 2`)
    and Gauss dielectric displacement-current continuity law
      `dC * (vC_1 - vC_0) = dt * ((iL_bar - i_out) - dG * v_C_bar)` (`v_C_bar = (vC_1 + vC_0) / 2`),
    the discrete cell electromagnetic stored energy step plus conductor/dielectric Joule loss equals
    the net boundary Poynting energy flux `dt * (v_in * iL_bar - v_C_bar * i_out)` identically! -/
theorem telegrapher_cell_poynting_step
    (dL dC dR dG dt iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_in i_out : F)
    (h_iL_bar : iL_bar = (iL_1 + iL_0) / 2)
    (h_vC_bar : v_C_bar = (vC_1 + vC_0) / 2)
    (h_faraday : dL * (iL_1 - iL_0) = dt * ((v_in - v_C_bar) - dR * iL_bar))
    (h_gauss : dC * (vC_1 - vC_0) = dt * ((iL_bar - i_out) - dG * v_C_bar)) :
    (((dL * sq iL_1) / 2 + (dC * sq vC_1) / 2) -
     ((dL * sq iL_0) / 2 + (dC * sq vC_0) / 2)) +
      dt * (dR * sq iL_bar + dG * sq v_C_bar) =
    dt * (v_in * iL_bar - v_C_bar * i_out) := by
  have h_mag :
      (dL * sq iL_1) / 2 - (dL * sq iL_0) / 2 =
        dt * ((v_in * iL_bar - v_C_bar * iL_bar) - dR * sq iL_bar) := by
    rw [midpoint_quadratic_diff dL iL_1 iL_0, ← h_iL_bar, h_faraday,
        mul_assoc dt ((v_in - v_C_bar) - dR * iL_bar) iL_bar,
        sub_mul, sub_mul, mul_assoc dR iL_bar iL_bar]
    rfl
  have h_elec :
      (dC * sq vC_1) / 2 - (dC * sq vC_0) / 2 =
        dt * ((v_C_bar * iL_bar - v_C_bar * i_out) - dG * sq v_C_bar) := by
    rw [midpoint_quadratic_diff dC vC_1 vC_0, ← h_vC_bar, h_gauss,
        mul_assoc dt ((iL_bar - i_out) - dG * v_C_bar) v_C_bar,
        sub_mul, sub_mul, mul_assoc dG v_C_bar v_C_bar,
        mul_comm iL_bar v_C_bar, mul_comm i_out v_C_bar]
    rfl
  have h_split :
      ((dL * sq iL_1) / 2 + (dC * sq vC_1) / 2) -
      ((dL * sq iL_0) / 2 + (dC * sq vC_0) / 2) =
        ((dL * sq iL_1) / 2 - (dL * sq iL_0) / 2) +
        ((dC * sq vC_1) / 2 - (dC * sq vC_0) / 2) :=
    (sub_add_sub_comm _ _ _ _).symm
  rw [h_split, h_mag, h_elec, ← mul_add,
      sub_add_sub_comm (v_in * iL_bar - v_C_bar * iL_bar) (dR * sq iL_bar)
        (v_C_bar * iL_bar - v_C_bar * i_out) (dG * sq v_C_bar),
      sub_add_sub_cancel (v_in * iL_bar) (v_C_bar * iL_bar) (v_C_bar * i_out),
      mul_sub, sub_add_cancel]

/-- Distributed electromagnetic stored energy across an `M`-cell Telegrapher transmission line:
    `E_chain(M) = ∑_{s < M} ((dL_s * i_{L,s}^2) / 2 + (dC_s * v_{C,s}^2) / 2)`. -/
def telegrapherChainEnergy (dL dC iL vC : Nat → F) (M : Nat) : F :=
  finSum M (fun s => (dL s.val * sq (iL s.val)) / 2 + (dC s.val * sq (vC s.val)) / 2)

/-- Cumulative step series-conductor Ohmic + shunt-dielectric leakage dissipation across `M` cells:
    `Q_chain_loss(M) = ∑_{s < M} dt * (dR_s * ī_{L,s}^2 + dG_s * v̄_{C,s}^2)`. -/
def telegrapherChainLoss (dt : F) (dR dG iL_bar v_C_bar : Nat → F) (M : Nat) : F :=
  finSum M (fun s => dt * (dR s.val * sq (iL_bar s.val) + dG s.val * sq (v_C_bar s.val)))

/-- **Theorem 17.3 (`telegrapher_chain_poynting_balance`)**:
    For a telescoping chain of `M : Nat` connected Maxwell cells where each cell `s < M` has output
    potential `v_port (s + 1) = v_C_bar s` and input current `i_port s = iL_bar s`, with terminal
    boundary values `v_port 0 = v_left`, `v_port M = v_right`, `i_port 0 = i_left`, and
    `i_port M = i_right`, **exact discrete waveguide Poynting telescoping conservation** emerges
    for ANY cell count `M : Nat` and ANY step size `dt`:
      `(E_chain_1 M - E_chain_0 M) + Q_chain_loss M = dt * (v_left * i_left - v_right * i_right)`! -/
theorem telegrapher_chain_poynting_balance
    (M : Nat) (dt v_left v_right i_left i_right : F)
    (dL dC dR dG iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_port i_port : Nat → F)
    (h_iL_bar : ∀ s : Nat, s < M → iL_bar s = (iL_1 s + iL_0 s) / 2)
    (h_vC_bar : ∀ s : Nat, s < M → v_C_bar s = (vC_1 s + vC_0 s) / 2)
    (h_faraday : ∀ s : Nat, s < M →
      dL s * (iL_1 s - iL_0 s) = dt * ((v_port s - v_C_bar s) - dR s * iL_bar s))
    (h_gauss : ∀ s : Nat, s < M →
      dC s * (vC_1 s - vC_0 s) = dt * ((iL_bar s - i_port (s + 1)) - dG s * v_C_bar s))
    (h_v_link : ∀ s : Nat, s < M → v_port (s + 1) = v_C_bar s)
    (h_i_link : ∀ s : Nat, s < M → i_port s = iL_bar s)
    (h_v_left : v_port 0 = v_left)
    (h_v_right : v_port M = v_right)
    (h_i_left : i_port 0 = i_left)
    (h_i_right : i_port M = i_right) :
    let E_chain_0 := telegrapherChainEnergy dL dC iL_0 vC_0
    let E_chain_1 := telegrapherChainEnergy dL dC iL_1 vC_1
    let Q_chain_loss := telegrapherChainLoss dt dR dG iL_bar v_C_bar
    (E_chain_1 M - E_chain_0 M) + Q_chain_loss M =
      dt * (v_left * i_left - v_right * i_right) := by
  intro E_chain_0 E_chain_1 Q_chain_loss
  have h_telescope :
      ∀ m : Nat,
        (∀ s : Nat, s < m → iL_bar s = (iL_1 s + iL_0 s) / 2) →
        (∀ s : Nat, s < m → v_C_bar s = (vC_1 s + vC_0 s) / 2) →
        (∀ s : Nat, s < m →
          dL s * (iL_1 s - iL_0 s) = dt * ((v_port s - v_C_bar s) - dR s * iL_bar s)) →
        (∀ s : Nat, s < m →
          dC s * (vC_1 s - vC_0 s) = dt * ((iL_bar s - i_port (s + 1)) - dG s * v_C_bar s)) →
        (∀ s : Nat, s < m → v_port (s + 1) = v_C_bar s) →
        (∀ s : Nat, s < m → i_port s = iL_bar s) →
        (E_chain_1 m - E_chain_0 m) + Q_chain_loss m =
          dt * (v_port 0 * i_port 0 - v_port m * i_port m) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ _ _
      show ((0 : F) - 0) + 0 = dt * (v_port 0 * i_port 0 - v_port 0 * i_port 0)
      rw [sub_self, add_zero, sub_self, mul_zero]
    | succ m ih =>
      intro hiL hvC hF hG hvL hiP
      have h_prev :
          (E_chain_1 m - E_chain_0 m) + Q_chain_loss m =
            dt * (v_port 0 * i_port 0 - v_port m * i_port m) :=
        ih (fun s hs => hiL s (Nat.le.step hs))
           (fun s hs => hvC s (Nat.le.step hs))
           (fun s hs => hF s (Nat.le.step hs))
           (fun s hs => hG s (Nat.le.step hs))
           (fun s hs => hvL s (Nat.le.step hs))
           (fun s hs => hiP s (Nat.le.step hs))
      have hm_lt : m < m + 1 := Nat.le.refl
      have h_cell :
          (((dL m * sq (iL_1 m)) / 2 + (dC m * sq (vC_1 m)) / 2) -
           ((dL m * sq (iL_0 m)) / 2 + (dC m * sq (vC_0 m)) / 2)) +
            dt * (dR m * sq (iL_bar m) + dG m * sq (v_C_bar m)) =
          dt * (v_port m * i_port m - v_port (m + 1) * i_port (m + 1)) := by
        have h_step :=
          telegrapher_cell_poynting_step
            (dL m) (dC m) (dR m) (dG m) dt
            (iL_0 m) (iL_1 m) (vC_0 m) (vC_1 m) (iL_bar m) (v_C_bar m)
            (v_port m) (i_port (m + 1))
            (hiL m hm_lt) (hvC m hm_lt) (hF m hm_lt) (hG m hm_lt)
        exact h_step.trans (by rw [← hiP m hm_lt, ← hvL m hm_lt])
      let e1_m := (dL m * sq (iL_1 m)) / 2 + (dC m * sq (vC_1 m)) / 2
      let e0_m := (dL m * sq (iL_0 m)) / 2 + (dC m * sq (vC_0 m)) / 2
      let ql_m := dt * (dR m * sq (iL_bar m) + dG m * sq (v_C_bar m))
      show ((E_chain_1 m + e1_m) - (E_chain_0 m + e0_m)) + (Q_chain_loss m + ql_m) =
             dt * (v_port 0 * i_port 0 - v_port (m + 1) * i_port (m + 1))
      calc ((E_chain_1 m + e1_m) - (E_chain_0 m + e0_m)) + (Q_chain_loss m + ql_m)
        _ = ((E_chain_1 m - E_chain_0 m) + (e1_m - e0_m)) + (Q_chain_loss m + ql_m) := by
            rw [← sub_add_sub_comm (E_chain_1 m) (E_chain_0 m) e1_m e0_m]
        _ = ((E_chain_1 m - E_chain_0 m) + Q_chain_loss m) + ((e1_m - e0_m) + ql_m) :=
            add_add_add_comm _ _ _ _
        _ = dt * (v_port 0 * i_port 0 - v_port m * i_port m) +
            dt * (v_port m * i_port m - v_port (m + 1) * i_port (m + 1)) := by
            rw [h_prev, h_cell]
        _ = dt * ((v_port 0 * i_port 0 - v_port m * i_port m) +
                  (v_port m * i_port m - v_port (m + 1) * i_port (m + 1))) :=
            (mul_add dt _ _).symm
        _ = dt * (v_port 0 * i_port 0 - v_port (m + 1) * i_port (m + 1)) := by
            rw [sub_add_sub_cancel]
  have hM := h_telescope M h_iL_bar h_vC_bar h_faraday h_gauss h_v_link h_i_link
  rw [h_v_left, h_i_left, h_v_right, h_i_right] at hM
  exact hM

/-- **Theorem 17.4 (`telegrapher_lossless_two_cap_wave_invariance`)**:
    When a lossless `M`-cell transmission line (`∀ s, dR s = 0 ∧ dG s = 0`) connects left capacitor
    `C1` (`C1 * (vLeft_1 - vLeft_0) = -dt * i_left`, `v_left = (vLeft_1 + vLeft_0) / 2`) to right
    capacitor `C2` (`C2 * (vRight_1 - vRight_0) = dt * i_right`, `v_right = (vRight_1 + vRight_0) / 2`),
    the total boundary-capacitor electrostatic energy plus distributed waveguide electromagnetic wave
    energy is **EXACTLY conserved** (`ΔE_total = 0`) at EVERY discrete step size `dt`! -/
theorem telegrapher_lossless_two_cap_wave_invariance
    (M : Nat) (dt C1 C2 vLeft_0 vLeft_1 vRight_0 vRight_1 v_left v_right i_left i_right : F)
    (dL dC dR dG iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_port i_port : Nat → F)
    (h_lossless : ∀ s : Nat, dR s = 0 ∧ dG s = 0)
    (h_iL_bar : ∀ s : Nat, s < M → iL_bar s = (iL_1 s + iL_0 s) / 2)
    (h_vC_bar : ∀ s : Nat, s < M → v_C_bar s = (vC_1 s + vC_0 s) / 2)
    (h_faraday : ∀ s : Nat, s < M →
      dL s * (iL_1 s - iL_0 s) = dt * ((v_port s - v_C_bar s) - dR s * iL_bar s))
    (h_gauss : ∀ s : Nat, s < M →
      dC s * (vC_1 s - vC_0 s) = dt * ((iL_bar s - i_port (s + 1)) - dG s * v_C_bar s))
    (h_v_link : ∀ s : Nat, s < M → v_port (s + 1) = v_C_bar s)
    (h_i_link : ∀ s : Nat, s < M → i_port s = iL_bar s)
    (h_v_left : v_port 0 = v_left)
    (h_v_right : v_port M = v_right)
    (h_i_left : i_port 0 = i_left)
    (h_i_right : i_port M = i_right)
    (h_cap_left : C1 * (vLeft_1 - vLeft_0) = -dt * i_left)
    (h_mid_left : v_left = (vLeft_1 + vLeft_0) / 2)
    (h_cap_right : C2 * (vRight_1 - vRight_0) = dt * i_right)
    (h_mid_right : v_right = (vRight_1 + vRight_0) / 2) :
    let E_chain_0 := telegrapherChainEnergy dL dC iL_0 vC_0
    let E_chain_1 := telegrapherChainEnergy dL dC iL_1 vC_1
    (((C1 * sq vLeft_1) / 2 + E_chain_1 M + (C2 * sq vRight_1) / 2) -
     ((C1 * sq vLeft_0) / 2 + E_chain_0 M + (C2 * sq vRight_0) / 2)) = 0 := by
  intro E_chain_0 E_chain_1
  have h_chain_bal :=
    telegrapher_chain_poynting_balance M dt v_left v_right i_left i_right
      dL dC dR dG iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_port i_port
      h_iL_bar h_vC_bar h_faraday h_gauss h_v_link h_i_link
      h_v_left h_v_right h_i_left h_i_right
  have h_loss_zero : telegrapherChainLoss dt dR dG iL_bar v_C_bar M = 0 := by
    unfold telegrapherChainLoss
    calc finSum M (fun s => dt * (dR s.val * sq (iL_bar s.val) + dG s.val * sq (v_C_bar s.val)))
      _ = finSum M (fun _ => (0 : F)) := by
          apply finSum_congr
          intro s
          rw [(h_lossless s.val).1, (h_lossless s.val).2,
              zero_mul, zero_mul, add_zero, mul_zero]
      _ = 0 := finSum_zero M
  have h_chain_diff :
      E_chain_1 M - E_chain_0 M = dt * (v_left * i_left) - dt * (v_right * i_right) := by
    have h1 : (E_chain_1 M - E_chain_0 M) + telegrapherChainLoss dt dR dG iL_bar v_C_bar M =
                dt * (v_left * i_left - v_right * i_right) := h_chain_bal
    rw [h_loss_zero, add_zero, mul_sub] at h1
    exact h1
  have h_left_diff :
      (C1 * sq vLeft_1) / 2 - (C1 * sq vLeft_0) / 2 = -(dt * (v_left * i_left)) := by
    rw [midpoint_quadratic_diff C1 vLeft_1 vLeft_0, ← h_mid_left, h_cap_left,
        neg_mul dt i_left, neg_mul (dt * i_left) v_left,
        mul_assoc dt i_left v_left, mul_comm i_left v_left]
  have h_right_diff :
      (C2 * sq vRight_1) / 2 - (C2 * sq vRight_0) / 2 = dt * (v_right * i_right) := by
    rw [midpoint_quadratic_diff C2 vRight_1 vRight_0, ← h_mid_right, h_cap_right,
        mul_assoc dt i_right v_right, mul_comm i_right v_right]
  let A1 := (C1 * sq vLeft_1) / 2
  let A0 := (C1 * sq vLeft_0) / 2
  let B1 := E_chain_1 M
  let B0 := E_chain_0 M
  let D1 := (C2 * sq vRight_1) / 2
  let D0 := (C2 * sq vRight_0) / 2
  let PL := dt * (v_left * i_left)
  let PR := dt * (v_right * i_right)
  calc ((A1 + B1 + D1) - (A0 + B0 + D0))
    _ = ((A1 + B1) - (A0 + B0)) + (D1 - D0) :=
        (sub_add_sub_comm (A1 + B1) (A0 + B0) D1 D0).symm
    _ = ((A1 - A0) + (B1 - B0)) + (D1 - D0) := by
        rw [← sub_add_sub_comm A1 A0 B1 B0]
    _ = ((-PL) + (PL - PR)) + PR := by
        rw [h_left_diff, h_chain_diff, h_right_diff]
    _ = (((-PL) + PL) + (-PR)) + PR := by
        rw [sub_eq_add_neg PL PR, ← add_assoc (-PL) PL (-PR)]
    _ = (-PR) + PR := by
        rw [neg_add_cancel PL, zero_add]
    _ = 0 := neg_add_cancel PR

end TelegrapherTransmissionLineModule

/-! ## Module 18: Bertotti Three-Channel Ferromagnetic Core Loss Decomposition
    (Barkhausen Dry-Friction Hysteresis + Foucault Lamination Eddy Currents + Excess Domain-Wall Micro-Eddies) -/

section BertottiCoreLossModule

variable {F : Type u} [OrderedField F]

/-- Dimensionless geometric integration factor `12 = 4 + 4 + 4` arising from the transverse parabolic
    eddy-current integral `∫_{-d/2}^{d/2} x² dx = d³ / 12` across a conducting lamination sheet. -/
def twelveF : F := (4 : F) + (4 : F) + (4 : F)

/-- Strict positivity `(0 : F) < twelveF` derived directly from `OrderedField.zero_lt_one` and `add_pos`. -/
theorem twelveF_pos : (0 : F) < twelveF := by
  unfold twelveF
  have h1 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h2 : (0 : F) < 1 + 1 := add_pos h1 h1
  have h4 : (0 : F) < (4 : F) := add_pos h2 h2
  exact add_pos (add_pos h4 h4) h4

/-- Classical Foucault lamination eddy-current equivalent core conductance referred to an `N`-turn winding:
    `G_eddy = (σ d² ℓ_c) / (12 N² A_c)` [S] (giving geometry-invariant `τ_eddy = L_m G_eddy = μ σ d² / 12`). -/
def foucaultEddyCond (sigma d Ac N lc : F) : F :=
  ((sigma * sq d) * lc) / ((twelveF * sq N) * Ac)

/-- **Theorem 18.1 (`foucault_lamination_conductance_pos`)**:
    For conducting lamination electrical conductivity `0 < sigma`, sheet thickness `0 < d`,
    magnetic cross-sectional area `0 < Ac`, non-zero winding turns `N ≠ 0`, and magnetic path
    length `0 < lc`, the classical Foucault eddy-current conductance is strictly positive:
    `0 < foucaultEddyCond sigma d Ac N lc`. -/
theorem foucault_lamination_conductance_pos
    {sigma d Ac N lc : F}
    (h_sigma : (0 : F) < sigma)
    (hd : (0 : F) < d)
    (h_Ac : (0 : F) < Ac)
    (hN : N ≠ 0)
    (h_lc : (0 : F) < lc) :
    (0 : F) < foucaultEddyCond sigma d Ac N lc := by
  unfold foucaultEddyCond
  have h_sq_d : (0 : F) < sq d := sq_pos_of_ne_zero (ne_of_gt hd)
  have h_sq_N : (0 : F) < sq N := sq_pos_of_ne_zero hN
  have h_num : (0 : F) < (sigma * sq d) * lc :=
    OrderedField.mul_pos (OrderedField.mul_pos h_sigma h_sq_d) h_lc
  have h_den : (0 : F) < (twelveF * sq N) * Ac :=
    OrderedField.mul_pos (OrderedField.mul_pos twelveF_pos h_sq_N) h_Ac
  exact div_pos h_num h_den

/-- Operational constitutive axioms for Bertotti excess (anomalous) domain-wall micro-eddy current `i_exc(v)`
    (such as `G_exc * |v|^{-1/2} v` smoothed or `G_exc * asinh/sqrt` regularized):
    1. Equilibrium detailed balance: zero induced excess current at zero EMF (`i_exc 0 = 0`),
    2. Strict monotonicity with induced core EMF (`v1 < v2 → i_exc v1 < i_exc v2`). -/
structure IsBertottiExcessLaw (i_exc : F → F) : Prop where
  zero_at_zero : i_exc 0 = 0
  strict_mono  : ∀ v1 v2 : F, v1 < v2 → i_exc v1 < i_exc v2

/-- **Theorem 18.2a (`bertotti_excess_strict_pos_power`)**:
    Every Bertotti excess domain-wall micro-eddy law strictly dissipates positive power
    (`0 < v * i_exc v`) for every non-zero induced core voltage `v ≠ 0`! -/
theorem bertotti_excess_strict_pos_power
    {i_exc : F → F} (h_exc : IsBertottiExcessLaw i_exc)
    {v : F} (hv : v ≠ 0) :
    (0 : F) < v * i_exc v := by
  cases OrderedField.lt_trichotomy 0 v with
  | inl hpos =>
    have hi_pos : (0 : F) < i_exc v := by
      rw [← h_exc.zero_at_zero]
      exact h_exc.strict_mono 0 v hpos
    exact OrderedField.mul_pos hpos hi_pos
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hv heq.symm)
    | inr hneg =>
      have hi_neg : i_exc v < 0 := by
        rw [← h_exc.zero_at_zero]
        exact h_exc.strict_mono v 0 hneg
      have hv_pos : (0 : F) < -v := neg_pos_of_neg hneg
      have hi_npos : (0 : F) < -(i_exc v) := neg_pos_of_neg hi_neg
      have hm : (0 : F) < (-v) * (-(i_exc v)) := OrderedField.mul_pos hv_pos hi_npos
      rw [neg_mul_neg] at hm
      exact hm

/-- **Theorem 18.2b (`bertotti_excess_nonneg_power`)**:
    For every induced core voltage `v : F`, Bertotti excess domain-wall power satisfies
    `0 ≤ v * i_exc v`. -/
theorem bertotti_excess_nonneg_power
    {i_exc : F → F} (h_exc : IsBertottiExcessLaw i_exc) (v : F) :
    (0 : F) ≤ v * i_exc v := by
  cases OrderedField.lt_trichotomy v 0 with
  | inl hlt =>
    have hne : v ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
    exact le_of_lt (bertotti_excess_strict_pos_power h_exc hne)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, zero_mul]
      exact le_refl 0
    | inr hgt =>
      exact le_of_lt (bertotti_excess_strict_pos_power h_exc (ne_of_gt hgt))

/-- **Theorem 18.3 (`bertotti_triad_step_work_identity`)**:
    For a complete ferromagnetic core combining:
    - Reversible anhysteretic magnetization `(Phi_rev, U_rev, i_rev_bar)` (`NonlinearIndLaw`, strictly monotone `Phi_rev`),
    - Barkhausen dry-friction play pinning `(Lp, Ic, z0)` (`0 ≤ Lp`, `0 ≤ Ic`, `-Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic`, `z1 = playStep Ic i1 z0`),
    - Classical Foucault lamination eddy current `G_eddy * v_bar` (`0 ≤ G_eddy`),
    - Bertotti excess domain-wall micro-eddy current `i_exc v_bar` (`IsBertottiExcessLaw i_exc`),
    - Faraday step law `(Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0) = dt * v_bar`,
    - Total core branch current `i_core_bar = (iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1 + G_eddy * v_bar) + i_exc v_bar`,
    total step electromagnetic work decomposes identically into stored magnetic energy change plus the
    **three physical Bertotti core-loss channels** (Barkhausen hysteresis + Foucault classical eddy + excess domain-wall eddy):
    `dt * (v_bar * i_core_bar) = (((uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1) + dt * (G_eddy * sq v_bar)) + dt * (v_bar * i_exc v_bar)`. -/
theorem bertotti_triad_step_work_identity
    [DecidableRel (fun a b : F => a < b)] [DecidableEq F]
    {Phi_rev U_rev : F → F} {i_rev_bar : F → F → F}
    {Lp Ic G_eddy : F} {i_exc : F → F}
    {dt v_bar i0 i1 z0 z1 i_core_bar : F}
    (h_rev : NonlinearIndLaw Phi_rev U_rev i_rev_bar)
    (h_mono : ∀ a b : F, a < b → Phi_rev a < Phi_rev b)
    (hLp : (0 : F) ≤ Lp)
    (hIc : (0 : F) ≤ Ic)
    (h_pin0 : -Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic)
    (hz1 : z1 = playStep Ic i1 z0)
    (h_faraday : (Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0) = dt * v_bar)
    (h_core : i_core_bar =
      (iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1 + G_eddy * v_bar) + i_exc v_bar) :
    dt * (v_bar * i_core_bar) =
      (((uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1) +
        dt * (G_eddy * sq v_bar)) +
      dt * (v_bar * i_exc v_bar) := by
  let i_hyst := iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1
  have h_hyst_work :
      dt * (v_bar * i_hyst) =
        (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1 := by
    calc dt * (v_bar * i_hyst)
      _ = (dt * v_bar) * i_hyst := (mul_assoc dt v_bar i_hyst).symm
      _ = i_hyst * (dt * v_bar) := mul_comm (dt * v_bar) i_hyst
      _ = i_hyst * ((Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0)) := by rw [← h_faraday]
      _ = i_hyst * ((Phi_rev i1 + Lp * playStep Ic i1 z0) - (Phi_rev i0 + Lp * z0)) := by rw [hz1]
      _ = (uHyst U_rev Lp i1 (playStep Ic i1 z0) - uHyst U_rev Lp i0 z0) +
            qBarkhausen Lp Ic z0 (playStep Ic i1 z0) :=
          hysteretic_inductor_step_work_identity h_rev h_mono hLp hIc h_pin0 i1
      _ = (uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1 := by rw [← hz1]
  have h_eddy_power :
      v_bar * (G_eddy * v_bar) = G_eddy * sq v_bar := by
    unfold sq
    calc v_bar * (G_eddy * v_bar)
      _ = (v_bar * G_eddy) * v_bar := (mul_assoc v_bar G_eddy v_bar).symm
      _ = (G_eddy * v_bar) * v_bar := by rw [mul_comm v_bar G_eddy]
      _ = G_eddy * (v_bar * v_bar) := mul_assoc G_eddy v_bar v_bar
  calc dt * (v_bar * i_core_bar)
    _ = dt * (v_bar * ((i_hyst + G_eddy * v_bar) + i_exc v_bar)) := by rw [h_core]
    _ = dt * ((v_bar * i_hyst + v_bar * (G_eddy * v_bar)) + v_bar * i_exc v_bar) := by
        rw [mul_add v_bar (i_hyst + G_eddy * v_bar) (i_exc v_bar),
            mul_add v_bar i_hyst (G_eddy * v_bar)]
    _ = (dt * (v_bar * i_hyst) + dt * (v_bar * (G_eddy * v_bar))) + dt * (v_bar * i_exc v_bar) := by
        rw [mul_add dt (v_bar * i_hyst + v_bar * (G_eddy * v_bar)) (v_bar * i_exc v_bar),
            mul_add dt (v_bar * i_hyst) (v_bar * (G_eddy * v_bar))]
    _ = (((uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1) +
          dt * (G_eddy * sq v_bar)) +
        dt * (v_bar * i_exc v_bar) := by
        rw [h_hyst_work, h_eddy_power]

/-- **Theorem 18.4 (`bertotti_total_core_loss_nonneg`)**:
    For `0 ≤ dt`, `0 ≤ Lp`, `0 ≤ Ic`, `0 ≤ G_eddy`, and `IsBertottiExcessLaw i_exc`,
    total step Bertotti core dissipation
    `(qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) + dt * (v_bar * i_exc v_bar)`
    is unconditionally non-negative (`≥ 0`), and strictly positive (`> 0`) whenever
    `0 < dt`, `0 < G_eddy`, and `v_bar ≠ 0` (see `bertotti_total_core_loss_pos`). -/
theorem bertotti_total_core_loss_nonneg [DecidableRel (fun a b : F => a < b)]
    {dt Lp Ic G_eddy : F} {i_exc : F → F}
    (hdt : (0 : F) ≤ dt)
    (hLp : (0 : F) ≤ Lp)
    (hIc : (0 : F) ≤ Ic)
    (hG_eddy : (0 : F) ≤ G_eddy)
    (h_exc : IsBertottiExcessLaw i_exc)
    (z0 z1 v_bar : F) :
    (0 : F) ≤
      (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
        dt * (v_bar * i_exc v_bar) := by
  have h_bark : (0 : F) ≤ qBarkhausen Lp Ic z0 z1 := by
    unfold qBarkhausen
    exact barkhausen_dissipation_nonneg hLp hIc z0 z1
  have h_eddy : (0 : F) ≤ dt * (G_eddy * sq v_bar) :=
    mul_nonneg hdt (mul_nonneg hG_eddy (sq_nonneg v_bar))
  have h_excess : (0 : F) ≤ dt * (v_bar * i_exc v_bar) :=
    mul_nonneg hdt (bertotti_excess_nonneg_power h_exc v_bar)
  exact add_nonneg (add_nonneg h_bark h_eddy) h_excess

/-- **Theorem 18.4b (`bertotti_total_core_loss_pos`)**:
    Whenever `0 < dt`, `0 ≤ Lp`, `0 ≤ Ic`, `0 < G_eddy`, `IsBertottiExcessLaw i_exc`, and `v_bar ≠ 0`,
    total step Bertotti core dissipation is strictly positive:
    `0 < (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) + dt * (v_bar * i_exc v_bar)`. -/
theorem bertotti_total_core_loss_pos [DecidableRel (fun a b : F => a < b)]
    {dt Lp Ic G_eddy : F} {i_exc : F → F}
    (hdt : (0 : F) < dt)
    (hLp : (0 : F) ≤ Lp)
    (hIc : (0 : F) ≤ Ic)
    (hG_eddy : (0 : F) < G_eddy)
    (h_exc : IsBertottiExcessLaw i_exc)
    (z0 z1 : F) {v_bar : F} (hv : v_bar ≠ 0) :
    (0 : F) <
      (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
        dt * (v_bar * i_exc v_bar) := by
  have h_bark : (0 : F) ≤ qBarkhausen Lp Ic z0 z1 := by
    unfold qBarkhausen
    exact barkhausen_dissipation_nonneg hLp hIc z0 z1
  have h_eddy_pos : (0 : F) < dt * (G_eddy * sq v_bar) :=
    OrderedField.mul_pos hdt (OrderedField.mul_pos hG_eddy (sq_pos_of_ne_zero hv))
  have h_exc_pos : (0 : F) < dt * (v_bar * i_exc v_bar) :=
    OrderedField.mul_pos hdt (bertotti_excess_strict_pos_power h_exc hv)
  exact add_pos (add_pos_of_nonneg_of_pos h_bark h_eddy_pos) h_exc_pos

/-- Bundled non-negativity and strict-positivity corollary for Theorem 18.4. -/
theorem bertotti_total_core_loss_nonneg_and_pos [DecidableRel (fun a b : F => a < b)] :
    (∀ {dt Lp Ic G_eddy : F} {i_exc : F → F},
      (0 : F) ≤ dt → (0 : F) ≤ Lp → (0 : F) ≤ Ic → (0 : F) ≤ G_eddy →
      IsBertottiExcessLaw i_exc → ∀ z0 z1 v_bar : F,
        (0 : F) ≤
          (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
            dt * (v_bar * i_exc v_bar)) ∧
    (∀ {dt Lp Ic G_eddy : F} {i_exc : F → F},
      (0 : F) < dt → (0 : F) ≤ Lp → (0 : F) ≤ Ic → (0 : F) < G_eddy →
      IsBertottiExcessLaw i_exc → ∀ (z0 z1 : F) {v_bar : F}, v_bar ≠ 0 →
        (0 : F) <
          (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
            dt * (v_bar * i_exc v_bar)) :=
by
  refine ⟨?_, ?_⟩
  · intro dt Lp Ic G_eddy i_exc hdt hLp hIc hG h_exc z0 z1 v_bar
    exact bertotti_total_core_loss_nonneg hdt hLp hIc hG h_exc z0 z1 v_bar
  · intro dt Lp Ic G_eddy i_exc hdt hLp hIc hG h_exc z0 z1 v_bar hv
    exact bertotti_total_core_loss_pos hdt hLp hIc hG h_exc z0 z1 hv

end BertottiCoreLossModule

/-! ## Module 19: 3-Terminal Surface-Potential Drift-Sheet MOSFET & Charge-Controlled Chua-Strukov Memristor -/

section SemiconductorMOSFETAndMemristorModule

variable {F : Type u} [OrderedField F]

/-- Strict monotonicity of the Gauss-Nernst-Planck channel sheet-charge integral
    `F_ch(u) = ∫^u (W/L) μ_n q_inv(ξ) dξ`, reflecting strictly positive mobile inversion-layer
    charge density `q_inv(vG - ψ) > 0` across all operating regimes (subthreshold, linear, saturation). -/
def IsStrictMonoChannelIntegral (F_ch : F → F) : Prop :=
  ∀ u1 u2 : F, u1 < u2 → F_ch u1 < F_ch u2

/-- Drain-to-source drift-diffusion channel sheet current `I_DS = ∫_{vS}^{vD} q_inv(vG - ψ) dψ`
    evaluated exactly via the channel sheet antiderivative `F_ch(vG - vS) - F_ch(vG - vD)`. -/
def mosfetIDS (F_ch : F → F) (vG vD vS : F) : F :=
  F_ch (vG - vS) - F_ch (vG - vD)

/-- Ideal insulated-oxide DC gate current (`I_G = 0`). -/
def mosfetIG : F := 0

/-- Drain terminal current entering the MOSFET (`I_D = I_DS`). -/
def mosfetID (F_ch : F → F) (vG vD vS : F) : F :=
  mosfetIDS F_ch vG vD vS

/-- Source terminal current entering the MOSFET (`I_S = -I_DS`). -/
def mosfetIS (F_ch : F → F) (vG vD vS : F) : F :=
  -(mosfetIDS F_ch vG vD vS)


/-- **Theorem 19.1 (`mosfet_terminal_kcl_and_symmetry`)**:
    For any channel sheet integral `F_ch : F → F` and terminal potentials `(vG, vD, vS)`:
    (a) Exact 3-terminal Kirchhoff current conservation: `I_G + I_D + I_S = 0`,
    (b) Source-drain structural reciprocity: `I_DS(vG, vS, vD) = -I_DS(vG, vD, vS)`,
    (c) Zero drain-source bias thermal equilibrium: `I_DS(vG, vS, vS) = 0`. -/
theorem mosfet_terminal_kcl_and_symmetry (F_ch : F → F) (vG vD vS : F) :
    (mosfetIG + mosfetID F_ch vG vD vS + mosfetIS F_ch vG vD vS = 0) ∧
    (mosfetIDS F_ch vG vS vD = -(mosfetIDS F_ch vG vD vS)) ∧
    (mosfetIDS F_ch vG vS vS = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mosfetIG mosfetID mosfetIS
    rw [zero_add, add_neg_cancel]
  · unfold mosfetIDS
    exact (neg_sub (F_ch (vG - vS)) (F_ch (vG - vD))).symm
  · unfold mosfetIDS
    exact sub_self (F_ch (vG - vS))

/-- Exact 3-terminal MOSFET power reduction:
    `(vG * I_G + vD * I_D) + vS * I_S = (vD - vS) * I_DS` (confirming that a static insulated
    gate electric field injects zero DC power across all bias regimes). -/
theorem mosfet_three_terminal_power_identity (F_ch : F → F) (vG vD vS : F) :
    (vG * mosfetIG + vD * mosfetID F_ch vG vD vS) + vS * mosfetIS F_ch vG vD vS =
      (vD - vS) * mosfetIDS F_ch vG vD vS := by
  unfold mosfetIG mosfetID mosfetIS
  rw [mul_zero, zero_add, mul_neg, ← sub_eq_add_neg, ← sub_mul]

/-- **Theorem 19.2a–b (`mosfet_three_terminal_strict_passivity`)**:
    From `(vG - vS) - (vG - vD) = vD - vS` and `IsStrictMonoChannelIntegral F_ch` ALONE
    (with ZERO energy postulates!):
    (a) Exact 3-terminal power reduction `(vG * I_G + vD * I_D) + vS * I_S = (vD - vS) * I_DS`,
    (b) Strict 3-terminal channel dissipation `0 < (vG * I_G + vD * I_D) + vS * I_S`
        whenever `vD ≠ vS`, across ALL gate biases `vG` (forward or reverse drain-source bias). -/
theorem mosfet_three_terminal_strict_passivity {F_ch : F → F}
    (h_mono : IsStrictMonoChannelIntegral F_ch) (vG vD vS : F) :
    ((vG * mosfetIG + vD * mosfetID F_ch vG vD vS) + vS * mosfetIS F_ch vG vD vS =
      (vD - vS) * mosfetIDS F_ch vG vD vS) ∧
    (vD ≠ vS →
      (0 : F) < (vG * mosfetIG + vD * mosfetID F_ch vG vD vS) + vS * mosfetIS F_ch vG vD vS) := by
  refine ⟨mosfet_three_terminal_power_identity F_ch vG vD vS, ?_⟩
  intro h_ne
  rw [mosfet_three_terminal_power_identity]
  unfold mosfetIDS
  cases OrderedField.lt_trichotomy (vG - vD) (vG - vS) with
  | inl h_lt =>
    have h_vds_pos : (0 : F) < vD - vS := by
      rw [← mosfet_overdrive_diff vG vD vS]
      exact sub_pos_of_lt h_lt
    have h_ids_pos : (0 : F) < F_ch (vG - vS) - F_ch (vG - vD) :=
      sub_pos_of_lt (h_mono (vG - vD) (vG - vS) h_lt)
    exact OrderedField.mul_pos h_vds_pos h_ids_pos
  | inr h_rest =>
    cases h_rest with
    | inl h_eq =>
      have h_vds_zero : vD - vS = 0 := by
        rw [← mosfet_overdrive_diff vG vD vS, h_eq, sub_self]
      exact False.elim (h_ne (sub_eq_zero_iff.mp h_vds_zero))
    | inr h_gt =>
      have h_vsd_pos : (0 : F) < vS - vD := by
        rw [← mosfet_overdrive_diff vG vS vD]
        exact sub_pos_of_lt h_gt
      have h_isd_pos : (0 : F) < F_ch (vG - vD) - F_ch (vG - vS) :=
        sub_pos_of_lt (h_mono (vG - vS) (vG - vD) h_gt)
      have h_prod : (0 : F) < (vS - vD) * (F_ch (vG - vD) - F_ch (vG - vS)) :=
        OrderedField.mul_pos h_vsd_pos h_isd_pos
      rw [← neg_sub vD vS, ← neg_sub (F_ch (vG - vS)) (F_ch (vG - vD)), neg_mul_neg] at h_prod
      exact h_prod

/-- **Theorem 19.2c (`mosfet_three_terminal_nonneg_power`)**:
    Unconditional 3-terminal MOSFET passivity (`0 ≤ (vG * I_G + vD * I_D) + vS * I_S`) for ALL
    terminal voltages `(vG, vD, vS) : F`, guaranteeing that an unpowered MOSFET can NEVER act
    as a spontaneous DC energy source despite arbitrary transconductance gain! -/
theorem mosfet_three_terminal_nonneg_power {F_ch : F → F}
    (h_mono : IsStrictMonoChannelIntegral F_ch) (vG vD vS : F) :
    (0 : F) ≤ (vG * mosfetIG + vD * mosfetID F_ch vG vD vS) + vS * mosfetIS F_ch vG vD vS := by
  cases OrderedField.lt_trichotomy vD vS with
  | inl h_lt =>
    have h_ne : vD ≠ vS := fun h => OrderedField.lt_irrefl vS (h ▸ h_lt)
    exact le_of_lt ((mosfet_three_terminal_strict_passivity h_mono vG vD vS).2 h_ne)
  | inr h_rest =>
    cases h_rest with
    | inl h_eq =>
      rw [mosfet_three_terminal_power_identity, h_eq, sub_self, zero_mul]
      exact le_refl 0
    | inr h_gt =>
      exact le_of_lt ((mosfet_three_terminal_strict_passivity h_mono vG vD vS).2 (ne_of_gt h_gt))

/-- Constructive EKV / Boltzmann drift-diffusion channel sheet integral witness
    `F_ch(u) = g_drift * u + I_sub * exp((u - V_th) * vt_inv)`. -/
def ekvChannelIntegral (g_drift I_sub V_th vt_inv : F) (exp : F → F) (u : F) : F :=
  g_drift * u + I_sub * exp ((u - V_th) * vt_inv)

/-- Concrete physical witness: `ekvChannelIntegral` satisfies `IsStrictMonoChannelIntegral`
    whenever `0 ≤ g_drift`, `0 < I_sub`, `0 < vt_inv`, and `BoltzmannExpLaw exp`. -/
theorem ekv_boltzmann_channel_strict_mono {g_drift I_sub V_th vt_inv : F} {exp : F → F}
    (hg : (0 : F) ≤ g_drift) (hI : (0 : F) < I_sub) (hvt : (0 : F) < vt_inv)
    (hexp : BoltzmannExpLaw exp) :
    IsStrictMonoChannelIntegral (ekvChannelIntegral g_drift I_sub V_th vt_inv exp) := by
  intro u1 u2 h_lt
  apply lt_of_sub_pos
  unfold ekvChannelIntegral
  have h_split :
      (g_drift * u2 + I_sub * exp ((u2 - V_th) * vt_inv)) -
      (g_drift * u1 + I_sub * exp ((u1 - V_th) * vt_inv)) =
      g_drift * (u2 - u1) +
        I_sub * (exp ((u2 - V_th) * vt_inv) - exp ((u1 - V_th) * vt_inv)) := by
    rw [← sub_add_sub_comm, ← mul_sub, ← mul_sub]
  rw [h_split]
  have h_lin_nn : (0 : F) ≤ g_drift * (u2 - u1) :=
    mul_nonneg hg (le_of_lt (sub_pos_of_lt h_lt))
  have h_arg_lt : (u1 - V_th) * vt_inv < (u2 - V_th) * vt_inv := by
    apply mul_lt_mul_of_pos_right _ hvt
    rw [sub_eq_add_neg, sub_eq_add_neg, add_comm u1 (-V_th), add_comm u2 (-V_th)]
    exact OrderedField.add_lt_add_left h_lt (-V_th)
  have h_exp_pos :
      (0 : F) < I_sub * (exp ((u2 - V_th) * vt_inv) - exp ((u1 - V_th) * vt_inv)) :=
    OrderedField.mul_pos hI (sub_pos_of_lt (hexp.strict_mono _ _ h_arg_lt))
  exact add_pos_of_nonneg_of_pos h_lin_nn h_exp_pos

/-- Charge-controlled ion-drift Chua-Strukov memristor secant law:
    1. Strictly positive fully doped low-resistance bound (`0 < R_on`),
    2. Bounded step memristance (`R_on ≤ R_bar q0 q1 ∧ R_bar q0 q1 ≤ R_off`),
    3. Division-free flux-charge secant identity (`R_bar q0 q1 * (q1 - q0) = Phi_M q1 - Phi_M q0`). -/
structure MemristorSecantLaw (Phi_M : F → F) (R_bar : F → F → F) (R_on R_off : F) : Prop where
  r_on_pos  : (0 : F) < R_on
  r_bounds  : ∀ q0 q1 : F, R_on ≤ R_bar q0 q1 ∧ R_bar q0 q1 ≤ R_off
  secant_eq : ∀ q0 q1 : F, R_bar q0 q1 * (q1 - q0) = Phi_M q1 - Phi_M q0

/-- Every valid `MemristorSecantLaw` has strictly positive effective step memristance
    `0 < R_bar q0 q1` across all charge transitions `(q0, q1)`. -/
theorem memristor_r_bar_pos {Phi_M : F → F} {R_bar : F → F → F} {R_on R_off : F}
    (h_mem : MemristorSecantLaw Phi_M R_bar R_on R_off) (q0 q1 : F) :
    (0 : F) < R_bar q0 q1 := by
  cases (le_iff_lt_or_eq R_on (R_bar q0 q1)).mp (h_mem.r_bounds q0 q1).1 with
  | inl h_lt => exact OrderedField.lt_trans h_mem.r_on_pos h_lt
  | inr h_eq =>
    rw [← h_eq]
    exact h_mem.r_on_pos

/-- Every valid `MemristorSecantLaw` enforces strict monotonicity of flux linkage `Phi_M(q)`. -/
theorem memristor_flux_strict_mono {Phi_M : F → F} {R_bar : F → F → F} {R_on R_off : F}
    (h_mem : MemristorSecantLaw Phi_M R_bar R_on R_off) {q0 q1 : F} (h_lt : q0 < q1) :
    Phi_M q0 < Phi_M q1 := by
  apply lt_of_sub_pos
  rw [← h_mem.secant_eq q0 q1]
  exact OrderedField.mul_pos (memristor_r_bar_pos h_mem q0 q1) (sub_pos_of_lt h_lt)

/-- **Theorem 19.3 (`memristor_pinched_hysteresis_and_dissipation`)**:
    Given `MemristorSecantLaw Phi_M R_bar R_on R_off`, `0 < dt`, charge continuity
    `q1 - q0 = dt * iM_bar`, and Chua-Faraday flux-drop relation `Phi_M q1 - Phi_M q0 = dt * vM_bar`:
    (a) Exact state-dependent Ohm law: `vM_bar = R_bar q0 q1 * iM_bar`,
    (b) Pinched `(0, 0)` Lissajous zero-crossing: `iM_bar = 0 → vM_bar = 0` regardless of internal
        non-volatile memory state `q0`,
    (c) Two-sided memristive Joule heat bounds
        `dt * (R_on * sq iM_bar) ≤ dt * (vM_bar * iM_bar) ∧ dt * (vM_bar * iM_bar) ≤ dt * (R_off * sq iM_bar)`,
        together with strict dissipation positivity `0 < dt * (vM_bar * iM_bar)` whenever `iM_bar ≠ 0`! -/
theorem memristor_pinched_hysteresis_and_dissipation
    {Phi_M : F → F} {R_bar : F → F → F} {R_on R_off dt q0 q1 iM_bar vM_bar : F}
    (h_mem : MemristorSecantLaw Phi_M R_bar R_on R_off)
    (h_dt : (0 : F) < dt)
    (h_charge : q1 - q0 = dt * iM_bar)
    (h_flux : Phi_M q1 - Phi_M q0 = dt * vM_bar) :
    (vM_bar = R_bar q0 q1 * iM_bar) ∧
    (iM_bar = 0 → vM_bar = 0) ∧
    ((dt * (R_on * sq iM_bar) ≤ dt * (vM_bar * iM_bar) ∧
      dt * (vM_bar * iM_bar) ≤ dt * (R_off * sq iM_bar)) ∧
     (iM_bar ≠ 0 → (0 : F) < dt * (vM_bar * iM_bar))) := by
  have h_dt_ne : dt ≠ 0 := ne_of_gt h_dt
  have h_ohm : vM_bar = R_bar q0 q1 * iM_bar := by
    apply eq_of_mul_right_cancel h_dt_ne
    calc vM_bar * dt
      _ = dt * vM_bar := mul_comm vM_bar dt
      _ = Phi_M q1 - Phi_M q0 := h_flux.symm
      _ = R_bar q0 q1 * (q1 - q0) := (h_mem.secant_eq q0 q1).symm
      _ = R_bar q0 q1 * (dt * iM_bar) := by rw [h_charge]
      _ = R_bar q0 q1 * (iM_bar * dt) := by rw [mul_comm dt iM_bar]
      _ = (R_bar q0 q1 * iM_bar) * dt := (mul_assoc (R_bar q0 q1) iM_bar dt).symm
  have h_pinch : iM_bar = 0 → vM_bar = 0 := by
    intro hi0
    rw [h_ohm, hi0, mul_zero]
  have h_power_eq : vM_bar * iM_bar = R_bar q0 q1 * sq iM_bar := by
    unfold sq
    rw [h_ohm, mul_assoc]
  have h_dt_nn : (0 : F) ≤ dt := le_of_lt h_dt
  have h_sq_nn : (0 : F) ≤ sq iM_bar := sq_nonneg iM_bar
  have h_low : dt * (R_on * sq iM_bar) ≤ dt * (vM_bar * iM_bar) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_power_eq, ← mul_sub dt, ← sub_mul (R_bar q0 q1) R_on (sq iM_bar)]
    exact mul_nonneg h_dt_nn
      (mul_nonneg (hyst_sub_nonneg_iff.mpr (h_mem.r_bounds q0 q1).1) h_sq_nn)
  have h_high : dt * (vM_bar * iM_bar) ≤ dt * (R_off * sq iM_bar) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_power_eq, ← mul_sub dt, ← sub_mul R_off (R_bar q0 q1) (sq iM_bar)]
    exact mul_nonneg h_dt_nn
      (mul_nonneg (hyst_sub_nonneg_iff.mpr (h_mem.r_bounds q0 q1).2) h_sq_nn)
  have h_strict : iM_bar ≠ 0 → (0 : F) < dt * (vM_bar * iM_bar) := by
    intro hi_ne
    rw [h_power_eq]
    exact OrderedField.mul_pos h_dt
      (OrderedField.mul_pos (memristor_r_bar_pos h_mem q0 q1) (sq_pos_of_ne_zero hi_ne))
  exact ⟨h_ohm, h_pinch, ⟨h_low, h_high⟩, h_strict⟩

/-- Unconditional non-negativity of memristive step Joule dissipation `0 ≤ dt * (vM_bar * iM_bar)`. -/
theorem memristor_step_joule_nonneg
    {Phi_M : F → F} {R_bar : F → F → F} {R_on R_off dt q0 q1 iM_bar vM_bar : F}
    (h_mem : MemristorSecantLaw Phi_M R_bar R_on R_off)
    (h_dt : (0 : F) < dt)
    (h_charge : q1 - q0 = dt * iM_bar)
    (h_flux : Phi_M q1 - Phi_M q0 = dt * vM_bar) :
    (0 : F) ≤ dt * (vM_bar * iM_bar) := by
  have h_main := memristor_pinched_hysteresis_and_dissipation h_mem h_dt h_charge h_flux
  have h_ron_nn : (0 : F) ≤ dt * (R_on * sq iM_bar) :=
    mul_nonneg (le_of_lt h_dt) (mul_nonneg (le_of_lt h_mem.r_on_pos) (sq_nonneg iM_bar))
  exact hyst_le_trans h_ron_nn h_main.2.2.1.1

/-- Smooth saturating-window Chua-Strukov memristor flux witness over any `OrderedField F`
    (requiring ZERO transcendentals and ZERO `if q1 = q0` division-by-zero branches):
    `Phi_M(q) = ((R_on + R_off) / 2) * q + ((R_off - R_on) / 2) * (q / (1 + q²))`. -/
def phiMemRational (R_on R_off : F) (q : F) : F :=
  ((R_on + R_off) / 2) * q + ((R_off - R_on) / 2) * (q / (1 + sq q))

/-- Exact singularity-free secant memristance for `phiMemRational`:
    `R_bar(q0, q1) = (R_on + R_off) / 2 + ((R_off - R_on) / 2) * ((1 - q0 * q1) / ((1 + q1²)(1 + q0²)))`. -/
def rBarMemRational (R_on R_off : F) (q0 q1 : F) : F :=
  ((R_on + R_off) / 2) +
    ((R_off - R_on) / 2) * ((1 - q0 * q1) / ((1 + sq q1) * (1 + sq q0)))

/-- Constructive non-vacuity witness: for any `0 < R_on` and `R_on ≤ R_off`, `phiMemRational` and
    `rBarMemRational` satisfy `MemristorSecantLaw` globally for all `q0, q1 : F`! -/
theorem rational_memristor_satisfies_secant_law {R_on R_off : F}
    (h_on : (0 : F) < R_on) (h_on_off : R_on ≤ R_off) :
    MemristorSecantLaw
      (phiMemRational R_on R_off) (rBarMemRational R_on R_off) R_on R_off := by
  have h_one_add_sq_pos : ∀ x : F, (0 : F) < 1 + sq x :=
    fun x => add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg x)
  have h_diff_nn : (0 : F) ≤ (R_off - R_on) / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg (hyst_sub_nonneg_iff.mpr h_on_off) (le_of_lt (inv_pos two_pos))
  refine ⟨h_on, ?_, ?_⟩
  · intro q0 q1
    let D1 := 1 + sq q1
    let D0 := 1 + sq q0
    have hD1_pos : (0 : F) < D1 := h_one_add_sq_pos q1
    have hD0_pos : (0 : F) < D0 := h_one_add_sq_pos q0
    have hD_pos : (0 : F) < D1 * D0 := OrderedField.mul_pos hD1_pos hD0_pos
    have hD_ne : D1 * D0 ≠ 0 := ne_of_gt hD_pos
    have h_expand_D : D1 * D0 = ((1 + sq q1) + sq q0) + sq (q0 * q1) := by
      show (1 + sq q1) * (1 + sq q0) = ((1 + sq q1) + sq q0) + sq (q0 * q1)
      unfold sq
      rw [mul_add (1 + q1 * q1) 1 (q0 * q0), mul_one]
      have h_q2 : (1 + q1 * q1) * (q0 * q0) = q0 * q0 + (q0 * q1) * (q0 * q1) := by
        rw [add_mul, one_mul]
        have h_comm4 : (q1 * q1) * (q0 * q0) = (q0 * q1) * (q0 * q1) := by
          rw [mul_mul_mul_comm q1 q1 q0 q0, mul_comm q1 q0]
        rw [h_comm4]
      rw [h_q2, ← add_assoc]
    refine ⟨?_, ?_⟩
    · apply hyst_sub_nonneg_iff.mp
      unfold rBarMemRational
      have h_alg_low :
          (((R_on + R_off) / 2) + ((R_off - R_on) / 2) * ((1 - q0 * q1) / (D1 * D0))) - R_on =
            ((R_off - R_on) / 2) * (((D1 * D0) + (1 - q0 * q1)) / (D1 * D0)) := by
        apply eq_of_mul_right_cancel two_ne_zero
        have h_lhs2 :
            ((((R_on + R_off) / 2) + ((R_off - R_on) / 2) * ((1 - q0 * q1) / (D1 * D0))) - R_on) * 2 =
              (R_off - R_on) + (R_off - R_on) * ((1 - q0 * q1) / (D1 * D0)) := by
          rw [sub_mul, add_mul, div_mul_cancel _ two_ne_zero]
          have h_mid2 :
              (((R_off - R_on) / 2) * ((1 - q0 * q1) / (D1 * D0))) * 2 =
                (R_off - R_on) * ((1 - q0 * q1) / (D1 * D0)) := by
            rw [mul_comm ((R_off - R_on) / 2) _, mul_assoc, div_mul_cancel _ two_ne_zero, mul_comm]
          have h_base : (R_on + R_off) - R_on * 2 = R_off - R_on := by
            have h2 : (2 : F) = 1 + 1 := rfl
            rw [h2, mul_add R_on 1 1, mul_one, add_comm R_on R_off,
                sub_eq_add_neg (R_off + R_on) (R_on + R_on), neg_add,
                add_assoc R_off R_on ((-R_on) + (-R_on)),
                ← add_assoc R_on (-R_on) (-R_on), add_neg_cancel, zero_add,
                ← sub_eq_add_neg]
          rw [h_mid2, add_comm (R_on + R_off) _, sub_eq_add_neg, add_assoc,
              ← sub_eq_add_neg (R_on + R_off) (R_on * 2), h_base, add_comm]
        have h_rhs2 :
            (((R_off - R_on) / 2) * (((D1 * D0) + (1 - q0 * q1)) / (D1 * D0))) * 2 =
              (R_off - R_on) + (R_off - R_on) * ((1 - q0 * q1) / (D1 * D0)) := by
          rw [mul_comm ((R_off - R_on) / 2) _, mul_assoc, div_mul_cancel _ two_ne_zero, mul_comm]
          have h_split_div :
              ((D1 * D0) + (1 - q0 * q1)) / (D1 * D0) = 1 + (1 - q0 * q1) / (D1 * D0) := by
            rw [div_eq_mul_inv, add_mul, mul_inv_cancel hD_ne, ← div_eq_mul_inv]
          rw [h_split_div, mul_add, mul_one]
        exact h_lhs2.trans h_rhs2.symm
      rw [h_alg_low]
      have h_num_low_2 :
          2 * ((D1 * D0) + (1 - q0 * q1)) =
            ((4 + (sq q1 + sq q0)) + sq (q1 - q0)) + 2 * sq (q0 * q1) := by
        rw [h_expand_D]
        unfold sq
        have h2 : (2 : F) = 1 + 1 := rfl
        have h4 : (4 : F) = (1 + 1) + (1 + 1) := rfl
        have h_qdiff : (q1 - q0) * (q1 - q0) = (q1 * q1 + q0 * q0) - (q0 * q1 + q0 * q1) := by
          calc (q1 - q0) * (q1 - q0)
            _ = (q1 * q1 - q0 * q1) - (q1 * q0 - q0 * q0) := by
                rw [mul_sub, sub_mul, sub_mul]
            _ = (q1 * q1 - q0 * q1) + (q0 * q0 - q0 * q1) := by
                rw [sub_eq_add_neg (q1 * q1 - q0 * q1) _, neg_sub, mul_comm q1 q0]
            _ = (q1 * q1 + q0 * q0) - (q0 * q1 + q0 * q1) := sub_add_sub_comm _ _ _ _
        rw [h_qdiff, h2, h4, add_mul 1 1 _, one_mul, add_mul 1 1 ((q0 * q1) * (q0 * q1)), one_mul]
        -- Let A = q1*q1, B = q0*q0, C = q0*q1, P = (q0*q1)*(q0*q1)
        let A := q1 * q1
        let B := q0 * q0
        let C := q0 * q1
        let P := C * C
        show ((((1 + A) + B) + P) + (1 - C)) + ((((1 + A) + B) + P) + (1 - C)) =
          ((((1 + 1) + (1 + 1)) + (A + B)) + ((A + B) - (C + C))) + (P + P)
        have h_one : (((1 + A) + B) + P) + (1 - C) = ((1 + 1) + (A + B) - C) + P := by
          calc (((1 + A) + B) + P) + (1 - C)
            _ = (((1 + A) + B) + (1 - C)) + P := by
                rw [add_assoc (((1 + A) + B)) P (1 - C), add_comm P (1 - C), ← add_assoc]
            _ = ((1 + (A + B)) + (1 - C)) + P := by rw [add_assoc 1 A B]
            _ = (((1 + 1) + (A + B)) - C) + P := by
                rw [sub_eq_add_neg 1 C, ← add_assoc (1 + (A + B)) 1 (-C),
                    add_comm (1 + (A + B)) 1, ← add_assoc 1 1 (A + B), ← sub_eq_add_neg]
        rw [h_one, add_add_add_comm, sub_add_sub_comm,
            add_add_add_comm (1 + 1) (A + B) (1 + 1) (A + B)]
        have h_ab : ((1 + 1) + (1 + 1)) + ((A + B) + (A + B)) =
            (((1 + 1) + (1 + 1)) + (A + B)) + (A + B) :=
          (add_assoc _ (A + B) (A + B)).symm
        rw [h_ab]
        have h_sub_push :
            ((((1 + 1) + (1 + 1)) + (A + B)) + (A + B)) - (C + C) =
              (((1 + 1) + (1 + 1)) + (A + B)) + ((A + B) - (C + C)) := by
          rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
        rw [h_sub_push]
      have h_num_low_nn : (0 : F) ≤ (D1 * D0) + (1 - q0 * q1) := by
        have h_rhs_nn :
            (0 : F) ≤ ((4 + (sq q1 + sq q0)) + sq (q1 - q0)) + 2 * sq (q0 * q1) :=
          add_nonneg
            (add_nonneg
              (add_nonneg (le_of_lt four_pos) (add_nonneg (sq_nonneg q1) (sq_nonneg q0)))
              (sq_nonneg (q1 - q0)))
            (mul_nonneg (le_of_lt two_pos) (sq_nonneg (q0 * q1)))
        rw [← h_num_low_2] at h_rhs_nn
        have hm := mul_nonneg (le_of_lt (inv_pos two_pos)) h_rhs_nn
        rw [← mul_assoc (inv 2) 2 _, inv_mul_cancel two_ne_zero, one_mul] at hm
        exact hm
      rw [div_eq_mul_inv ((D1 * D0) + (1 - q0 * q1)) (D1 * D0)]
      exact mul_nonneg h_diff_nn (mul_nonneg h_num_low_nn (le_of_lt (inv_pos hD_pos)))
    · apply hyst_sub_nonneg_iff.mp
      unfold rBarMemRational
      have h_alg_high :
          R_off - (((R_on + R_off) / 2) + ((R_off - R_on) / 2) * ((1 - q0 * q1) / (D1 * D0))) =
            ((R_off - R_on) / 2) * (((D1 * D0) - (1 - q0 * q1)) / (D1 * D0)) := by
        apply eq_of_mul_right_cancel two_ne_zero
        have h_lhs2 :
            (R_off - (((R_on + R_off) / 2) + ((R_off - R_on) / 2) * ((1 - q0 * q1) / (D1 * D0)))) * 2 =
              (R_off - R_on) - (R_off - R_on) * ((1 - q0 * q1) / (D1 * D0)) := by
          rw [sub_mul, add_mul, div_mul_cancel _ two_ne_zero]
          have h_mid2 :
              (((R_off - R_on) / 2) * ((1 - q0 * q1) / (D1 * D0))) * 2 =
                (R_off - R_on) * ((1 - q0 * q1) / (D1 * D0)) := by
            rw [mul_comm ((R_off - R_on) / 2) _, mul_assoc, div_mul_cancel _ two_ne_zero, mul_comm]
          have h_base : R_off * 2 - (R_on + R_off) = R_off - R_on := by
            have h2 : (2 : F) = 1 + 1 := rfl
            rw [h2, mul_add R_off 1 1, mul_one, add_comm R_on R_off,
                sub_eq_add_neg (R_off + R_off) (R_off + R_on), neg_add,
                add_add_add_comm R_off R_off (-R_off) (-R_on),
                add_neg_cancel, zero_add, ← sub_eq_add_neg]
          rw [h_mid2, sub_eq_add_neg (R_off * 2) _, neg_add, ← add_assoc,
              ← sub_eq_add_neg (R_off * 2) (R_on + R_off), h_base, ← sub_eq_add_neg]
        have h_rhs2 :
            (((R_off - R_on) / 2) * (((D1 * D0) - (1 - q0 * q1)) / (D1 * D0))) * 2 =
              (R_off - R_on) - (R_off - R_on) * ((1 - q0 * q1) / (D1 * D0)) := by
          rw [mul_comm ((R_off - R_on) / 2) _, mul_assoc, div_mul_cancel _ two_ne_zero, mul_comm]
          have h_split_div :
              ((D1 * D0) - (1 - q0 * q1)) / (D1 * D0) = 1 - (1 - q0 * q1) / (D1 * D0) := by
            rw [div_eq_mul_inv, sub_mul, mul_inv_cancel hD_ne, ← div_eq_mul_inv]
          rw [h_split_div, mul_sub, mul_one]
        exact h_lhs2.trans h_rhs2.symm
      rw [h_alg_high]
      have h_num_high_2 :
          2 * ((D1 * D0) - (1 - q0 * q1)) =
            ((sq q1 + sq q0) + sq (q1 + q0)) + 2 * sq (q0 * q1) := by
        rw [h_expand_D]
        unfold sq
        have h2 : (2 : F) = 1 + 1 := rfl
        have h_qsum : (q1 + q0) * (q1 + q0) = (q1 * q1 + q0 * q0) + (q0 * q1 + q0 * q1) := by
          calc (q1 + q0) * (q1 + q0)
            _ = (q1 * q1 + q0 * q1) + (q1 * q0 + q0 * q0) := by
                rw [mul_add, add_mul, add_mul]
            _ = (q1 * q1 + q0 * q0) + (q0 * q1 + q0 * q1) := by
                rw [mul_comm q1 q0, add_add_add_comm, add_comm (q1 * q1) (q0 * q1),
                    add_add_add_comm (q0 * q1) (q1 * q1) (q0 * q1) (q0 * q0),
                    add_comm (q0 * q1 + q0 * q1) (q1 * q1 + q0 * q0)]
        rw [h_qsum, h2, add_mul 1 1 _, one_mul, add_mul 1 1 ((q0 * q1) * (q0 * q1)), one_mul]
        let A := q1 * q1
        let B := q0 * q0
        let C := q0 * q1
        let P := C * C
        show ((((1 + A) + B) + P) - (1 - C)) + ((((1 + A) + B) + P) - (1 - C)) =
          ((A + B) + ((A + B) + (C + C))) + (P + P)
        have h_one : (((1 + A) + B) + P) - (1 - C) = ((A + B) + C) + P := by
          calc (((1 + A) + B) + P) - (1 - C)
            _ = (1 + ((A + B) + P)) + (C - 1) := by
                rw [add_assoc 1 A B, add_assoc 1 (A + B) P,
                    sub_eq_add_neg (1 + ((A + B) + P)) (1 - C), neg_sub]
            _ = (((A + B) + P) + 1) + ((-1) + C) := by
                rw [add_comm 1 ((A + B) + P), sub_eq_add_neg C 1, add_comm C (-1)]
            _ = ((A + B) + P) + C := by
                rw [add_assoc (((A + B) + P)) 1 ((-1) + C),
                    ← add_assoc 1 (-1) C, add_neg_cancel, zero_add]
            _ = ((A + B) + C) + P := by
                rw [add_assoc (A + B) P C, add_comm P C, ← add_assoc]
        rw [h_one, add_add_add_comm ((A + B) + C) P ((A + B) + C) P,
            add_add_add_comm (A + B) C (A + B) C, add_assoc (A + B) (A + B) (C + C)]
      have h_num_high_nn : (0 : F) ≤ (D1 * D0) - (1 - q0 * q1) := by
        have h_rhs_nn :
            (0 : F) ≤ ((sq q1 + sq q0) + sq (q1 + q0)) + 2 * sq (q0 * q1) :=
          add_nonneg
            (add_nonneg
              (add_nonneg (sq_nonneg q1) (sq_nonneg q0))
              (sq_nonneg (q1 + q0)))
            (mul_nonneg (le_of_lt two_pos) (sq_nonneg (q0 * q1)))
        rw [← h_num_high_2] at h_rhs_nn
        have hm := mul_nonneg (le_of_lt (inv_pos two_pos)) h_rhs_nn
        rw [← mul_assoc (inv 2) 2 _, inv_mul_cancel two_ne_zero, one_mul] at hm
        exact hm
      rw [div_eq_mul_inv ((D1 * D0) - (1 - q0 * q1)) (D1 * D0)]
      exact mul_nonneg h_diff_nn (mul_nonneg h_num_high_nn (le_of_lt (inv_pos hD_pos)))
  · intro q0 q1
    unfold rBarMemRational phiMemRational
    let D1 := 1 + sq q1
    let D0 := 1 + sq q0
    have hD1_ne : D1 ≠ 0 := ne_of_gt (h_one_add_sq_pos q1)
    have hD0_ne : D0 ≠ 0 := ne_of_gt (h_one_add_sq_pos q0)
    have hD_ne : D1 * D0 ≠ 0 := mul_ne_zero hD1_ne hD0_ne
    have h_rat_secant :
        ((1 - q0 * q1) / (D1 * D0)) * (q1 - q0) = q1 / D1 - q0 / D0 := by
      apply eq_of_mul_right_cancel hD_ne
      have h_lhs :
          (((1 - q0 * q1) / (D1 * D0)) * (q1 - q0)) * (D1 * D0) =
            (q1 - q0) - (q0 * (q1 * q1) - (q0 * q0) * q1) := by
        rw [mul_comm ((1 - q0 * q1) / (D1 * D0)) (q1 - q0), mul_assoc,
            div_mul_cancel _ hD_ne, mul_sub (q1 - q0) 1 (q0 * q1), mul_one]
        have h_prod : (q1 - q0) * (q0 * q1) = q0 * (q1 * q1) - (q0 * q0) * q1 := by
          rw [sub_mul, mul_comm q1 (q0 * q1), mul_assoc q0 q1 q1, ← mul_assoc q0 q0 q1]
        rw [h_prod]
      have h_rhs :
          (q1 / D1 - q0 / D0) * (D1 * D0) =
            (q1 - q0) - (q0 * (q1 * q1) - (q0 * q0) * q1) := by
        rw [sub_mul]
        have h1 : (q1 / D1) * (D1 * D0) = q1 + (q0 * q0) * q1 := by
          rw [← mul_assoc, div_mul_cancel _ hD1_ne]
          show q1 * (1 + sq q0) = q1 + (q0 * q0) * q1
          unfold sq
          rw [mul_add, mul_one, mul_comm q1 (q0 * q0)]
        have h0 : (q0 / D0) * (D1 * D0) = q0 + q0 * (q1 * q1) := by
          rw [mul_comm D1 D0, ← mul_assoc, div_mul_cancel _ hD0_ne]
          show q0 * (1 + sq q1) = q0 + q0 * (q1 * q1)
          unfold sq
          rw [mul_add, mul_one]
        rw [h1, h0, ← sub_add_sub_comm,
            ← neg_sub (q0 * (q1 * q1)) ((q0 * q0) * q1),
            ← sub_eq_add_neg (q1 - q0)]
      exact h_lhs.trans h_rhs.symm
    rw [add_mul, mul_assoc ((R_off - R_on) / 2) _ (q1 - q0), h_rat_secant,
        mul_sub ((R_on + R_off) / 2) q1 q0,
        mul_sub ((R_off - R_on) / 2) (q1 / D1) (q0 / D0),
        sub_add_sub_comm]

end SemiconductorMOSFETAndMemristorModule

/-! ## Module 20: Grand Unified Electrodynamic Network Conservation & Unconditional Passive Decay
    (`q_C(v_C)` + Hysteretic/Bertotti Magnetic Branches + Coupled Saturating Transformers +
     3-Terminal Drift-Sheet MOSFETs + Chua-Strukov Memristors + Shockley Diodes + Telegrapher Cells) -/

section GrandUnifiedElectrodynamicNetworkModule

variable {F : Type u} [OrderedField F]


/-- Strict thermodynamic channel passivity of a symmetric Pao-Sah / Ward-Dutton / EKV drift-sheet
    MOSFET `i_DS = F_ch(v_G - v_S) - F_ch(v_G - v_D)` with strictly increasing sheet conductance
    antiderivative `F_ch`: for ANY gate potential `vG` and any non-zero drain-source bias `vD ≠ vS`,
    `0 < (vD - vS) * (F_ch(vG - vS) - F_ch(vG - vD))`! -/
theorem mosfet_drift_sheet_channel_power_pos
    {F_ch : F → F} (hF : ∀ u1 u2 : F, u1 < u2 → F_ch u1 < F_ch u2)
    {vG vD vS : F} (hne : vD ≠ vS) :
    (0 : F) < (vD - vS) * (F_ch (vG - vS) - F_ch (vG - vD)) := by
  rw [← _root_.AxiomaticCircuits.mosfet_overdrive_diff vG vD vS]
  cases OrderedField.lt_trichotomy (vG - vD) (vG - vS) with
  | inl hlt =>
    exact OrderedField.mul_pos (sub_pos_of_lt hlt) (sub_pos_of_lt (hF _ _ hlt))
  | inr hrest =>
    cases hrest with
    | inl heq =>
      have hdiff0 : (vG - vS) - (vG - vD) = 0 := by rw [heq.symm, sub_self]
      rw [_root_.AxiomaticCircuits.mosfet_overdrive_diff] at hdiff0
      exact False.elim (hne (sub_eq_zero_iff.mp hdiff0))
    | inr hgt =>
      have h_flip :
          ((vG - vS) - (vG - vD)) * (F_ch (vG - vS) - F_ch (vG - vD)) =
            ((vG - vD) - (vG - vS)) * (F_ch (vG - vD) - F_ch (vG - vS)) := by
        rw [← neg_sub (vG - vD) (vG - vS),
            ← neg_sub (F_ch (vG - vD)) (F_ch (vG - vS)),
            neg_mul_neg]
      rw [h_flip]
      exact OrderedField.mul_pos (sub_pos_of_lt hgt) (sub_pos_of_lt (hF _ _ hgt))

/-- Non-negative channel dissipation `0 ≤ (vD - vS) * (F_ch(vG - vS) - F_ch(vG - vD))` for every
    3-terminal drift-sheet MOSFET across all operating regimes (cutoff, subthreshold, triode,
    forward saturation, and reverse conduction) and arbitrary gate voltage `vG`. -/
theorem mosfet_drift_sheet_channel_power_nonneg
    {F_ch : F → F} (hF : ∀ u1 u2 : F, u1 < u2 → F_ch u1 < F_ch u2)
    (vG vD vS : F) :
    (0 : F) ≤ (vD - vS) * (F_ch (vG - vS) - F_ch (vG - vD)) := by
  cases OrderedField.lt_trichotomy vD vS with
  | inl hlt =>
    have hne : vD ≠ vS := fun h => OrderedField.lt_irrefl vS (h ▸ hlt)
    exact le_of_lt (mosfet_drift_sheet_channel_power_pos hF hne)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, sub_self, zero_mul]
      exact le_refl 0
    | inr hgt =>
      exact le_of_lt (mosfet_drift_sheet_channel_power_pos hF (ne_of_gt hgt))

/-- **Theorem 20.0 (`unified_mosfet_edge_to_channel_power`)**:
    First-principles cochain incidence projection for `K_mos` 3-terminal MOSFETs whose insulated-gate
    (`i_G = 0`) drain-to-source conduction channels are mapped to graph edges via
    `dsEdge : Fin K_mos → Fin E`.
    Proved purely by double-sum Fubini commutation (`finSum_comm`) and Kronecker delta collapse
    (`finSum_ite_eq`), with ZERO assumed global multi-terminal power postulates! -/
theorem unified_mosfet_edge_to_channel_power {V E K_mos : Nat}
    (G : CircuitGraph V E)
    (phi_bar : Fin V → F)
    (dsEdge : Fin K_mos → Fin E)
    (iDS_bar vDS_bar : Fin K_mos → F)
    (iMos_bar : Fin E → F)
    (h_iMos_edge : ∀ e : Fin E,
      iMos_bar e = finSum K_mos (fun m => if e = dsEdge m then iDS_bar m else 0))
    (h_vDS_pot : ∀ m : Fin K_mos, vDS_bar m = coboundary G phi_bar (dsEdge m)) :
    finSum E (fun e => coboundary G phi_bar e * iMos_bar e) =
      finSum K_mos (fun m => vDS_bar m * iDS_bar m) := by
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
  calc finSum E (fun e => coboundary G phi_bar e * iMos_bar e)
    _ = finSum E (fun e => finSum K_mos (fun m =>
          if dsEdge m = e then coboundary G phi_bar e * iDS_bar m else 0)) := by
        apply finSum_congr
        intro e
        rw [h_iMos_edge e, mul_finSum K_mos (coboundary G phi_bar e)]
        apply finSum_congr
        intro m
        exact h_flip_ite e (dsEdge m) (iDS_bar m)
    _ = finSum K_mos (fun m => finSum E (fun e =>
          if dsEdge m = e then coboundary G phi_bar e * iDS_bar m else 0)) :=
        finSum_comm E K_mos _
    _ = finSum K_mos (fun m => vDS_bar m * iDS_bar m) := by
        apply finSum_congr
        intro m
        rw [finSum_ite_eq E (dsEdge m) (fun e => coboundary G phi_bar e * iDS_bar m),
            ← h_vDS_pot m]

/-- Grand unified discrete electrodynamic network step on `CircuitGraph V E` simultaneously coupling:
    - Nonlinear electric capacitors `q_C e`, `U_C e`, `v_bar e` (`NonlinearCapLaw`, covering lumped
      ferroelectric/varactor capacitors and distributed telegrapher shunt capacitance cells),
    - Hysteretic + Bertotti (quasi-static Barkhausen pinning + classical Foucault bulk eddy +
      anomalous excess active-domain-wall eddy) magnetic branches (`Phi_L_hyst e`, `U_L_hyst e`,
      `q_hyst_step e`, `G_eddy e`, `i_exc e`, covering single-winding hysteretic inductors and
      distributed telegrapher series inductance cells),
    - `T` mutually coupled saturating 2-port transformers (`priEdge t`, `secEdge t`, `Phi_tx1 t`,
      `Phi_tx2 t`, `U_tx t`),
    - `K_mos` 3-terminal drift-sheet MOSFETs (`dsEdge m`, `F_ch m`, `vG_bar m`, `vD_bar m`, `vS_bar m`
      with `vD_bar m - vS_bar m = coboundary G phi_bar (dsEdge m)` and
      `iDS_bar m = F_ch m (vG_bar m - vS_bar m) - F_ch m (vG_bar m - vD_bar m)`),
    - Charge-controlled Chua-Strukov memristors (`R_mem_bar e (qM_0 e) (qM_1 e)` with
      `vM_bar e = coboundary G phi_bar e` and `iM_bar e`),
    - Ohmic conductances `G_cond e`, Shockley drift-diffusion diodes `i_D e`, and external current
      sources `iS_bar e`,
    - Local node charge continuity `∀ w : Fin V, divergence G i_bar w = 0`,
    formulated with ZERO assumed global energy or port-conservation postulates! -/
structure GrandUnifiedElectrodynamicStep {V E T K_mos : Nat} (G : CircuitGraph V E) where
  dt          : F
  -- Edge nonlinear capacitor laws (lumped nonlinear caps + telegrapher shunt C cells):
  q_C         : Fin E → (F → F)
  U_C         : Fin E → (F → F)
  v_bar       : Fin E → (F → F → F)
  -- Edge hysteretic + Bertotti (Barkhausen + Foucault eddy + excess eddy) magnetic laws:
  Phi_L_hyst  : Fin E → (F → F → F)
  U_L_hyst    : Fin E → (F → F → F)
  q_hyst_step : Fin E → F
  G_eddy      : Fin E → F
  i_exc       : Fin E → (F → F)
  -- T mutually coupled saturating 2-port transformers:
  priEdge     : Fin T → Fin E
  secEdge     : Fin T → Fin E
  Phi_tx1     : Fin T → (F → F → F)
  Phi_tx2     : Fin T → (F → F → F)
  U_tx        : Fin T → (F → F → F)
  -- K_mos 3-terminal drift-sheet MOSFETs:
  dsEdge      : Fin K_mos → Fin E
  F_ch        : Fin K_mos → (F → F)
  -- Edge charge-controlled Chua-Strukov memristor secant memristances:
  R_mem_bar   : Fin E → (F → F → F)
  -- Edge Ohmic conductances & Shockley drift-diffusion diodes:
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
  qM_0        : Fin E → F
  qM_1        : Fin E → F
  -- Step nodal potentials, terminal potentials, & branch/port currents:
  phi_bar     : Fin V → F
  iC_bar      : Fin E → F
  iR_bar      : Fin E → F
  iD_bar      : Fin E → F
  iL_bar      : Fin E → F
  vL_bar      : Fin E → F
  iEddy_bar   : Fin E → F
  iExc_bar    : Fin E → F
  iTx1_bar    : Fin T → F
  iTx2_bar    : Fin T → F
  vTx1_bar    : Fin T → F
  vTx2_bar    : Fin T → F
  iTx_bar     : Fin E → F
  vG_bar      : Fin K_mos → F
  vD_bar      : Fin K_mos → F
  vS_bar      : Fin K_mos → F
  vDS_bar     : Fin K_mos → F
  iDS_bar     : Fin K_mos → F
  iMos_bar    : Fin E → F
  vM_bar      : Fin E → F
  iM_bar      : Fin E → F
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
  h_eddy_bar    : ∀ e : Fin E, iEddy_bar e = G_eddy e * vL_bar e
  h_exc_bar     : ∀ e : Fin E, iExc_bar e = i_exc e (vL_bar e)
  h_ind_pot     : ∀ e : Fin E,
    vL_bar e = coboundary G phi_bar e ∨ (vL_bar e = 0 ∧ iL_bar e = 0 ∧ iExc_bar e = 0)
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
  h_iMos_edge   : ∀ e : Fin E,
    iMos_bar e = finSum K_mos (fun m => if e = dsEdge m then iDS_bar m else 0)
  h_vDS_def     : ∀ m : Fin K_mos, vDS_bar m = vD_bar m - vS_bar m
  h_vDS_pot     : ∀ m : Fin K_mos, vD_bar m - vS_bar m = coboundary G phi_bar (dsEdge m)
  h_mos_ids     : ∀ m : Fin K_mos,
    iDS_bar m = F_ch m (vG_bar m - vS_bar m) - F_ch m (vG_bar m - vD_bar m)
  h_mem_pot     : ∀ e : Fin E, vM_bar e = coboundary G phi_bar e
  h_mem_step    : ∀ e : Fin E, qM_1 e - qM_0 e = dt * iM_bar e
  h_mem_power   : ∀ e : Fin E,
    vM_bar e * iM_bar e = R_mem_bar e (qM_0 e) (qM_1 e) * sq (iM_bar e)
  h_ohm_bar     : ∀ e : Fin E, iR_bar e = G_cond e * coboundary G phi_bar e
  h_diode_bar   : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_bar e)
  h_channel_sum : ∀ e : Fin E,
    i_bar e =
      (((((((iC_bar e + iR_bar e) + iD_bar e) + iL_bar e) +
          (iEddy_bar e + iExc_bar e)) + iTx_bar e) + iMos_bar e) + iM_bar e) - iS_bar e
  h_continuity  : ∀ w : Fin V, divergence G i_bar w = 0

/-- Total reversible electromagnetic stored energy across all lumped and distributed storage elements:
    `E_grand = ∑_e U_C(v_C) + ∑_e U_L_hyst(i_L, z) + ∑_t U_tx(i_1, i_2)`. -/
def grandUnifiedStored {E T : Nat}
    (U_C : Fin E → (F → F))
    (U_L_hyst : Fin E → (F → F → F))
    (U_tx : Fin T → (F → F → F))
    (vC iL z : Fin E → F)
    (iTx1 iTx2 : Fin T → F) : F :=
  (finSum E (fun e => U_C e (vC e)) +
   finSum E (fun e => U_L_hyst e (iL e) (z e))) +
  finSum T (fun t => U_tx t (iTx1 t) (iTx2 t))

def grandStepJoule {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G) : F :=
  S.dt * finSum E (fun e => S.G_cond e * sq (coboundary G S.phi_bar e))

def grandStepDiodeDiss {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))

def grandStepBarkhausen {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G) : F :=
  finSum E (fun e => S.q_hyst_step e)

def grandStepBertottiEddy {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G) : F :=
  S.dt * finSum E (fun e =>
    S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e))

def grandStepMosfetDiss {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G) : F :=
  S.dt * finSum K_mos (fun m => S.vDS_bar m * S.iDS_bar m)

def grandStepMemristorDiss {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G) : F :=
  S.dt * finSum E (fun e => S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))

def grandStepSourceWork {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)

/-- **Theorem 20.1 (`grand_unified_electrodynamic_conservation`)**:
    From `discrete_green_gauss`, `unified_tx_edge_to_port_power`, `unified_mosfet_edge_to_channel_power`,
    and purely local edge/port constitutive + Faraday laws ALONE (zero assumed energy postulates!),
    exact discrete energy balance holds for EVERY step size `dt`:
    `((((((E_grand_1 - E_grand_0) + Q_Joule) + Q_Diode) + Q_Barkhausen) + Q_BertottiEddy) + Q_MOSFET) + Q_Memristor = W_Source`. -/
theorem grand_unified_electrodynamic_conservation {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G) :
    ((((((grandUnifiedStored S.U_C S.U_L_hyst S.U_tx
            S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1 -
          grandUnifiedStored S.U_C S.U_L_hyst S.U_tx
            S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0) +
         grandStepJoule S) +
        grandStepDiodeDiss S) +
       grandStepBarkhausen S) +
      grandStepBertottiEddy S) +
     grandStepMosfetDiss S) +
    grandStepMemristorDiss S = grandStepSourceWork S := by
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
      grandStepBarkhausen S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e)) := by
    unfold grandStepBarkhausen
    rw [← finSum_sub, ← finSum_add]
    apply finSum_congr
    intro e
    rw [← S.h_ind_work e, S.h_ind_step e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, ← mul_assoc (S.iL_bar e) S.dt (coboundary G S.phi_bar e),
          mul_comm (S.iL_bar e) S.dt, mul_assoc S.dt (S.iL_bar e) (coboundary G S.phi_bar e),
          mul_comm (S.iL_bar e) (coboundary G S.phi_bar e)]
    | inr h0 =>
      rw [h0.2.1, zero_mul, mul_zero, mul_zero]
  have h_eddy_sum :
      grandStepBertottiEddy S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * (S.iEddy_bar e + S.iExc_bar e))) := by
    unfold grandStepBertottiEddy
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    cases S.h_ind_pot e with
    | inl hv =>
      have heddy : S.vL_bar e * S.iEddy_bar e = S.G_eddy e * sq (S.vL_bar e) := by
        unfold sq
        rw [S.h_eddy_bar e, ← mul_assoc, mul_comm (S.vL_bar e) (S.G_eddy e), mul_assoc]
      rw [← hv, mul_add (S.vL_bar e), heddy, S.h_exc_bar e]
    | inr h0 =>
      have heddy0 : S.iEddy_bar e = 0 := by
        rw [S.h_eddy_bar e, h0.1, mul_zero]
      unfold sq
      rw [h0.1, heddy0, h0.2.2, mul_zero, mul_zero, zero_mul, add_zero, mul_zero, mul_zero, mul_zero]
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
  have h_mos_sum :
      grandStepMosfetDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iMos_bar e)) := by
    unfold grandStepMosfetDiss
    rw [← unified_mosfet_edge_to_channel_power G S.phi_bar S.dsEdge
          S.iDS_bar S.vDS_bar S.iMos_bar S.h_iMos_edge
          (fun m => (S.h_vDS_def m).trans (S.h_vDS_pot m)),
        mul_finSum E S.dt]
  have h_mem_sum :
      grandStepMemristorDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iM_bar e)) := by
    unfold grandStepMemristorDiss
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    rw [← S.h_mem_power e, S.h_mem_pot e]
  have h_branch : ∀ e : Fin E,
      S.dt * (coboundary G S.phi_bar e * S.i_bar e) =
        (((((((S.dt * (coboundary G S.phi_bar e * S.iC_bar e) +
               S.dt * (S.G_cond e * sq (coboundary G S.phi_bar e))) +
              S.dt * (coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))) +
             S.dt * (coboundary G S.phi_bar e * S.iL_bar e)) +
            S.dt * (coboundary G S.phi_bar e * (S.iEddy_bar e + S.iExc_bar e))) +
           S.dt * (coboundary G S.phi_bar e * S.iTx_bar e)) +
          S.dt * (coboundary G S.phi_bar e * S.iMos_bar e)) +
         S.dt * (coboundary G S.phi_bar e * S.iM_bar e)) -
        S.dt * (coboundary G S.phi_bar e * S.iS_bar e) := by
    intro e
    have hR : coboundary G S.phi_bar e * S.iR_bar e =
                S.G_cond e * sq (coboundary G S.phi_bar e) := by
      unfold sq
      rw [S.h_ohm_bar e, ← mul_assoc, mul_comm (coboundary G S.phi_bar e) (S.G_cond e), mul_assoc]
    rw [S.h_channel_sum e, S.h_diode_bar e,
        mul_sub, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, hR,
        mul_sub, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
  have h_zero_expand :
      (((((((finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iC_bar e)) +
             grandStepJoule S) +
            grandStepDiodeDiss S) +
           finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e))) +
          finSum E (fun e => S.dt * (coboundary G S.phi_bar e * (S.iEddy_bar e + S.iExc_bar e)))) +
         finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iTx_bar e))) +
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iMos_bar e))) +
       finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iM_bar e))) -
      grandStepSourceWork S = 0 := by
    rw [← h_orth]
    unfold dot grandStepJoule grandStepDiodeDiss grandStepSourceWork
    rw [mul_finSum E S.dt (fun e => S.G_cond e * sq (coboundary G S.phi_bar e)),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e)),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.iS_bar e),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.i_bar e),
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add,
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_sub]
    exact (finSum_congr h_branch).symm
  have h_eq := sub_eq_zero_iff.mp h_zero_expand
  rw [← h_cap_diff, ← h_ind_diff, ← h_eddy_sum, ← h_tx_diff, ← h_mos_sum, ← h_mem_sum] at h_eq
  unfold grandUnifiedStored
  have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
    fun a b c d => (sub_add_sub_comm a c b d).symm
  rw [h_sub_pair, h_sub_pair]
  let DU_C := finSum E (fun e => S.U_C e (S.vC_1 e)) - finSum E (fun e => S.U_C e (S.vC_0 e))
  let DU_L := finSum E (fun e => S.U_L_hyst e (S.iL_1 e) (S.z_1 e)) -
              finSum E (fun e => S.U_L_hyst e (S.iL_0 e) (S.z_0 e))
  let DU_T := finSum T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)) -
              finSum T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t))
  let QJ   := grandStepJoule S
  let QD   := grandStepDiodeDiss S
  let QB   := grandStepBarkhausen S
  let QBE  := grandStepBertottiEddy S
  let QMOS := grandStepMosfetDiss S
  let QMEM := grandStepMemristorDiss S
  have h_core :
      (((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) + QBE =
        ((((DU_C + QJ) + QD) + (DU_L + QB)) + QBE) + DU_T := by
    have h_m16 :
        ((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB =
          (((DU_C + QJ) + QD) + (DU_L + QB)) + DU_T := by
      calc ((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB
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
    calc (((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) + QBE
      _ = ((((DU_C + QJ) + QD) + (DU_L + QB)) + DU_T) + QBE := by rw [h_m16]
      _ = ((((DU_C + QJ) + QD) + (DU_L + QB)) + QBE) + DU_T := by
          rw [add_assoc (((DU_C + QJ) + QD) + (DU_L + QB)) DU_T QBE,
              add_comm DU_T QBE,
              ← add_assoc (((DU_C + QJ) + QD) + (DU_L + QB)) QBE DU_T]
  show (((((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) + QBE) + QMOS) + QMEM =
       grandStepSourceWork S
  rw [h_core]
  exact h_eq

/-- **Theorem 20.2 (`grand_unified_unconditional_passive_decay`)**:
    For ANY unforced grand unified electrodynamic network (`∀ e, iS_bar e = 0`) with `0 ≤ dt`,
    `∀ e, 0 ≤ G_cond e`, `∀ e, IsDriftDiffusionDiode (i_D e)`, `∀ e, 0 ≤ q_hyst_step e`,
    `∀ e, 0 ≤ G_eddy e`, `∀ e v, 0 ≤ v * i_exc e v`, strictly increasing MOSFET sheet-conductance
    integrals `∀ m u1 u2, u1 < u2 → F_ch m u1 < F_ch m u2`, and non-negative Chua-Strukov secant
    memristance `∀ e, 0 ≤ R_mem_bar e (qM_0 e) (qM_1 e)`, total reversible electromagnetic energy
    decays unconditionally (`E_grand_1 - E_grand_0 ≤ 0`) for EVERY step size `dt ≥ 0`! -/
theorem grand_unified_unconditional_passive_decay {V E T K_mos : Nat} {G : CircuitGraph V E}
    (S : GrandUnifiedElectrodynamicStep (F := F) (T := T) (K_mos := K_mos) G)
    (hdt      : (0 : F) ≤ S.dt)
    (hG       : ∀ e : Fin E, (0 : F) ≤ S.G_cond e)
    (hD       : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB       : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy   : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc     : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos     : ∀ m : Fin K_mos, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem     : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    grandUnifiedStored S.U_C S.U_L_hyst S.U_tx
      S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1 -
    grandUnifiedStored S.U_C S.U_L_hyst S.U_tx
      S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0 ≤ 0 := by
  have h_src0 : grandStepSourceWork S = 0 := by
    unfold grandStepSourceWork
    have h0 : finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e) = 0 := by
      calc finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_src e, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_cons := (grand_unified_electrodynamic_conservation S).trans h_src0
  let DE :=
    grandUnifiedStored S.U_C S.U_L_hyst S.U_tx
      S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1 -
    grandUnifiedStored S.U_C S.U_L_hyst S.U_tx
      S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0
  let QJ   := grandStepJoule S
  let QD   := grandStepDiodeDiss S
  let QB   := grandStepBarkhausen S
  let QBE  := grandStepBertottiEddy S
  let QMOS := grandStepMosfetDiss S
  let QMEM := grandStepMemristorDiss S
  have h_assoc :
      DE + (((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) = 0 := by
    rw [← add_assoc DE ((((QJ + QD) + QB) + QBE) + QMOS) QMEM,
        ← add_assoc DE (((QJ + QD) + QB) + QBE) QMOS,
        ← add_assoc DE ((QJ + QD) + QB) QBE,
        ← add_assoc DE (QJ + QD) QB,
        ← add_assoc DE QJ QD]
    exact h_cons
  have h_neg :
      -DE = (((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) :=
    (eq_neg_of_add_eq_zero h_assoc).symm
  have hJ_nn : (0 : F) ≤ QJ :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => mul_nonneg (hG e) (sq_nonneg _)))
  have hD_nn : (0 : F) ≤ QD :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => diode_nonneg_power (hD e) _))
  have hB_nn : (0 : F) ≤ QB :=
    finSum_nonneg E _ hB
  have hBE_nn : (0 : F) ≤ QBE :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e =>
      add_nonneg (mul_nonneg (hGeddy e) (sq_nonneg (S.vL_bar e))) (hExc e (S.vL_bar e))))
  have hMOS_nn : (0 : F) ≤ QMOS := by
    apply mul_nonneg hdt
    apply finSum_nonneg K_mos
    intro m
    rw [S.h_vDS_def m, S.h_mos_ids m]
    exact mosfet_drift_sheet_channel_power_nonneg (hMos m) (S.vG_bar m) (S.vD_bar m) (S.vS_bar m)
  have hMEM_nn : (0 : F) ≤ QMEM :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => mul_nonneg (hMem e) (sq_nonneg (S.iM_bar e))))
  have h_tot_nn :
      (0 : F) ≤ (((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) :=
    add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg (add_nonneg hJ_nn hD_nn) hB_nn)
          hBE_nn)
        hMOS_nn)
      hMEM_nn
  rw [← h_neg] at h_tot_nn
  exact nonpos_of_neg_nonneg h_tot_nn

end GrandUnifiedElectrodynamicNetworkModule


/-! ## Module 21: Coupled Electro-Thermal Self-Heating, Curie Magnetothermal Discrete Gradients, & Emergent Clausius Second-Law Entropy -/

section ElectroThermalEntropyModule

variable {F : Type u} [OrderedField F]

/-- Matthiessen positive-temperature-coefficient (PTC) metallic / thermistor resistance law:
    `R_PTC(T) = R₀ (1 + α_T (T - T₀) + β_T (T - T₀)²)` arising from linear acoustic-phonon
    scattering (`α_T ≥ 0`) plus anharmonic lattice scattering (`β_T ≥ 0`). -/
def rMatthiessenPTC (R0 alphaT betaT T T0 : F) : F :=
  R0 * (1 + alphaT * (T - T0) + betaT * sq (T - T0))

/-- Minimum-centered quadratic PTC resistance law:
    `R_quad(T) = R₀ (1 + γ_T (T - T_min)²)`, strictly positive at every temperature `T : F`. -/
def rQuadraticPTC (R0 gammaT T T_min : F) : F :=
  R0 * (1 + gammaT * sq (T - T_min))

/-- **Theorem 21.1a (`ptc_resistance_pos`)**:
    Whenever `0 < R0`, `0 ≤ alphaT`, `0 ≤ betaT`, and `T0 ≤ T`, the Matthiessen PTC resistance
    `rMatthiessenPTC R0 alphaT betaT T T0` is strictly positive (`0 < R_PTC(T)`). -/
theorem ptc_resistance_pos {R0 alphaT betaT T T0 : F}
    (hR0 : (0 : F) < R0) (hAlpha : (0 : F) ≤ alphaT) (hBeta : (0 : F) ≤ betaT)
    (hT : T0 ≤ T) :
    (0 : F) < rMatthiessenPTC R0 alphaT betaT T T0 := by
  unfold rMatthiessenPTC
  have hd : (0 : F) ≤ T - T0 := hyst_sub_nonneg_iff.mpr hT
  have h1 : (0 : F) < 1 + alphaT * (T - T0) :=
    add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (mul_nonneg hAlpha hd)
  have h2 : (0 : F) ≤ betaT * sq (T - T0) :=
    mul_nonneg hBeta (sq_nonneg (T - T0))
  exact OrderedField.mul_pos hR0 (add_pos_of_pos_of_nonneg h1 h2)

/-- **Theorem 21.1b (`quadratic_ptc_resistance_pos`)**:
    Whenever `0 < R0` and `0 ≤ gammaT`, `rQuadraticPTC R0 gammaT T T_min` is strictly positive
    (`0 < R_quad(T)`) unconditionally for ALL temperatures `T : F`. -/
theorem quadratic_ptc_resistance_pos {R0 gammaT : F} (T T_min : F)
    (hR0 : (0 : F) < R0) (hGamma : (0 : F) ≤ gammaT) :
    (0 : F) < rQuadraticPTC R0 gammaT T T_min := by
  unfold rQuadraticPTC
  have h_fac : (0 : F) < 1 + gammaT * sq (T - T_min) :=
    add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (mul_nonneg hGamma (sq_nonneg (T - T_min)))
  exact OrderedField.mul_pos hR0 h_fac

/-- **Theorem 21.1c (`ptc_matthiessen_discriminant_pos`)**:
    Completed-square discriminant positivity: whenever `0 < R0`, `0 < betaT`, and
    `sq alphaT < 4 * betaT` (`1 + 4 β_T (...)` positive-discriminant regime `4 β_T - α_T² > 0`),
    `rMatthiessenPTC R0 alphaT betaT T T0` is strictly positive (`0 < R_PTC(T)`) for ALL `T : F`
    (even below `T0`), via `4 β_T (1 + α_T ΔT + β_T ΔT²) = (4 β_T - α_T²) + (2 β_T ΔT + α_T)²`. -/
theorem ptc_matthiessen_discriminant_pos {R0 alphaT betaT : F} (T T0 : F)
    (hR0 : (0 : F) < R0) (hBeta : (0 : F) < betaT) (hDisc : sq alphaT < 4 * betaT) :
    (0 : F) < rMatthiessenPTC R0 alphaT betaT T T0 := by
  unfold rMatthiessenPTC
  let d := T - T0
  have h22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1)
    rw [mul_add, add_mul, one_mul]
  have h_sq_expand :
      sq ((2 * betaT) * d + alphaT) =
        ((4 * betaT) * (betaT * sq d) + (4 * betaT) * (alphaT * d)) + sq alphaT := by
    unfold sq
    have h_xx : ((2 * betaT) * d) * ((2 * betaT) * d) = (4 * betaT) * (betaT * (d * d)) := by
      calc ((2 * betaT) * d) * ((2 * betaT) * d)
        _ = ((2 * betaT) * (2 * betaT)) * (d * d) := mul_mul_mul_comm (2 * betaT) d (2 * betaT) d
        _ = ((2 * 2) * (betaT * betaT)) * (d * d) := by rw [mul_mul_mul_comm 2 betaT 2 betaT]
        _ = ((4 * betaT) * betaT) * (d * d) := by rw [h22, ← mul_assoc 4 betaT betaT]
        _ = (4 * betaT) * (betaT * (d * d)) := mul_assoc (4 * betaT) betaT (d * d)
    have h_xy :
        ((2 * betaT) * d) * alphaT + alphaT * ((2 * betaT) * d) =
          (4 * betaT) * (alphaT * d) := by
      have h_one : ((2 * betaT) * d) * alphaT = (2 * betaT) * (alphaT * d) := by
        rw [mul_assoc (2 * betaT) d alphaT, mul_comm d alphaT]
      have h_two : alphaT * ((2 * betaT) * d) = (2 * betaT) * (alphaT * d) := by
        rw [mul_comm alphaT ((2 * betaT) * d), h_one]
      have h_2plus2 : (2 : F) + 2 = 4 := rfl
      rw [h_one, h_two, ← add_mul, ← add_mul, h_2plus2]
    calc (((2 * betaT) * d + alphaT) * ((2 * betaT) * d + alphaT))
      _ = (((2 * betaT) * d) * ((2 * betaT) * d) + ((2 * betaT) * d) * alphaT) +
          (alphaT * ((2 * betaT) * d) + alphaT * alphaT) := by
          rw [add_mul, mul_add, mul_add]
      _ = (((2 * betaT) * d) * ((2 * betaT) * d) +
            (((2 * betaT) * d) * alphaT + alphaT * ((2 * betaT) * d))) +
          (alphaT * alphaT) := by
          rw [← add_assoc (((2 * betaT) * d) * ((2 * betaT) * d) + _) (alphaT * ((2 * betaT) * d)) _,
              add_assoc (((2 * betaT) * d) * ((2 * betaT) * d)) (((2 * betaT) * d) * alphaT) _]
      _ = ((4 * betaT) * (betaT * (d * d)) + (4 * betaT) * (alphaT * d)) + alphaT * alphaT := by
          rw [h_xx, h_xy]
  have h_complete :
      (4 * betaT) * (1 + alphaT * d + betaT * sq d) =
        (4 * betaT - sq alphaT) + sq ((2 * betaT) * d + alphaT) := by
    calc (4 * betaT) * (1 + alphaT * d + betaT * sq d)
      _ = ((4 * betaT) * 1 + (4 * betaT) * (alphaT * d)) + (4 * betaT) * (betaT * sq d) := by
          rw [mul_add, mul_add]
      _ = (4 * betaT) + ((4 * betaT) * (betaT * sq d) + (4 * betaT) * (alphaT * d)) := by
          rw [mul_one, add_assoc, add_comm ((4 * betaT) * (alphaT * d)) _]
      _ = ((4 * betaT - sq alphaT) + sq alphaT) +
          ((4 * betaT) * (betaT * sq d) + (4 * betaT) * (alphaT * d)) := by
          rw [sub_add_cancel (4 * betaT) (sq alphaT)]
      _ = (4 * betaT - sq alphaT) +
          (((4 * betaT) * (betaT * sq d) + (4 * betaT) * (alphaT * d)) + sq alphaT) := by
          rw [add_assoc (4 * betaT - sq alphaT) (sq alphaT) _,
              add_comm (sq alphaT) _]
      _ = (4 * betaT - sq alphaT) + sq ((2 * betaT) * d + alphaT) := by
          rw [← h_sq_expand]
  have h4b_pos : (0 : F) < 4 * betaT := OrderedField.mul_pos four_pos hBeta
  have h_scaled_pos : (0 : F) < (4 * betaT) * (1 + alphaT * d + betaT * sq d) := by
    rw [h_complete]
    exact add_pos_of_pos_of_nonneg (sub_pos_of_lt hDisc) (sq_nonneg ((2 * betaT) * d + alphaT))
  have h_fac_pos : (0 : F) < 1 + alphaT * d + betaT * sq d := by
    have h_inv := OrderedField.mul_pos (inv_pos h4b_pos) h_scaled_pos
    rw [← mul_assoc (inv (4 * betaT)) (4 * betaT) _,
        inv_mul_cancel (ne_of_gt h4b_pos), one_mul] at h_inv
    exact h_inv
  exact OrderedField.mul_pos hR0 h_fac_pos

/-- **Theorem 21.1d (`ptc_matthiessen_strict_increasing`)**:
    Strict positive-temperature-coefficient monotonicity: for `0 < R0`, `0 < alphaT`, `0 ≤ betaT`,
    and `T0 ≤ T1`, `T1 < T2` implies `rMatthiessenPTC R0 alphaT betaT T1 T0 < rMatthiessenPTC R0 alphaT betaT T2 T0`. -/
theorem ptc_matthiessen_strict_increasing {R0 alphaT betaT T0 T1 T2 : F}
    (hR0 : (0 : F) < R0) (hAlpha : (0 : F) < alphaT) (hBeta : (0 : F) ≤ betaT)
    (hT1 : T0 ≤ T1) (h12 : T1 < T2) :
    rMatthiessenPTC R0 alphaT betaT T1 T0 < rMatthiessenPTC R0 alphaT betaT T2 T0 := by
  apply lt_of_sub_pos
  unfold rMatthiessenPTC
  have h_sub_d : (T2 - T0) - (T1 - T0) = T2 - T1 := by
    rw [sub_eq_add_neg (T2 - T0) (T1 - T0), neg_sub, sub_add_sub_cancel]
  have h_sq_d : sq (T2 - T0) - sq (T1 - T0) = (T2 - T1) * ((T2 - T0) + (T1 - T0)) := by
    unfold sq
    calc (T2 - T0) * (T2 - T0) - (T1 - T0) * (T1 - T0)
      _ = ((T2 - T0) * (T2 - T0) - (T1 - T0) * (T2 - T0)) +
          ((T1 - T0) * (T2 - T0) - (T1 - T0) * (T1 - T0)) :=
          (sub_add_sub_cancel _ ((T1 - T0) * (T2 - T0)) _).symm
      _ = ((T2 - T0) - (T1 - T0)) * (T2 - T0) +
          ((T2 - T0) - (T1 - T0)) * (T1 - T0) := by
          rw [← sub_mul, mul_comm (T1 - T0) (T2 - T0), ← sub_mul]
      _ = (T2 - T1) * ((T2 - T0) + (T1 - T0)) := by
          rw [h_sub_d, ← mul_add]
  have h_diff :
      R0 * (1 + alphaT * (T2 - T0) + betaT * sq (T2 - T0)) -
      R0 * (1 + alphaT * (T1 - T0) + betaT * sq (T1 - T0)) =
        R0 * (alphaT * (T2 - T1) + betaT * ((T2 - T1) * ((T2 - T0) + (T1 - T0)))) := by
    rw [← mul_sub,
        ← sub_add_sub_comm (1 + alphaT * (T2 - T0)) (1 + alphaT * (T1 - T0)) _ _,
        ← sub_add_sub_comm 1 1 (alphaT * (T2 - T0)) (alphaT * (T1 - T0)),
        sub_self, zero_add, ← mul_sub alphaT, ← mul_sub betaT, h_sub_d, h_sq_d]
  rw [h_diff]
  have hd1 : (0 : F) ≤ T1 - T0 := hyst_sub_nonneg_iff.mpr hT1
  have hd12 : (0 : F) < T2 - T1 := sub_pos_of_lt h12
  have hd2 : (0 : F) ≤ T2 - T0 := by
    have h_sum : T2 - T0 = (T2 - T1) + (T1 - T0) := (sub_add_sub_cancel T2 T1 T0).symm
    rw [h_sum]
    exact add_nonneg (le_of_lt hd12) hd1
  have h_lin : (0 : F) < alphaT * (T2 - T1) := OrderedField.mul_pos hAlpha hd12
  have h_quad : (0 : F) ≤ betaT * ((T2 - T1) * ((T2 - T0) + (T1 - T0))) :=
    mul_nonneg hBeta (mul_nonneg (le_of_lt hd12) (add_nonneg hd2 hd1))
  exact OrderedField.mul_pos hR0 (add_pos_of_pos_of_nonneg h_lin h_quad)

/-- Rational negative-temperature-coefficient (NTC) semiconductor thermistor resistance law:
    `R_NTC(T) = R_∞ + (R₀ · B) / (T + B)` (`0 ≤ R_∞`, `0 < R₀`, `0 < B`), finite and smooth over
    every `OrderedField F` with `0 < T + B`. -/
def rRationalNTC (R_inf R_0 B T : F) : F :=
  R_inf + (R_0 * B) / (T + B)

/-- **Theorem 21.2a (`ntc_rational_resistance_pos`)**:
    For `0 ≤ R_inf`, `0 < R_0`, `0 < B`, and `0 ≤ T`, the rational NTC thermistor resistance is
    strictly positive (`0 < rRationalNTC R_inf R_0 B T`). -/
theorem ntc_rational_resistance_pos {R_inf R_0 B T : F}
    (hRinf : (0 : F) ≤ R_inf) (hR0 : (0 : F) < R_0) (hB : (0 : F) < B) (hT : (0 : F) ≤ T) :
    (0 : F) < rRationalNTC R_inf R_0 B T := by
  unfold rRationalNTC
  have hNum : (0 : F) < R_0 * B := OrderedField.mul_pos hR0 hB
  have hDen : (0 : F) < T + B := add_pos_of_nonneg_of_pos hT hB
  exact add_pos_of_nonneg_of_pos hRinf (div_pos hNum hDen)

/-- Exact two-temperature secant difference identity for `rRationalNTC`:
    `R_NTC(T₁) - R_NTC(T₂) = ((R₀ · B) · (T₂ - T₁)) / ((T₁ + B) · (T₂ + B))`. -/
theorem ntc_rational_diff_identity (R_inf R_0 B T1 T2 : F)
    (hD1 : T1 + B ≠ 0) (hD2 : T2 + B ≠ 0) :
    rRationalNTC R_inf R_0 B T1 - rRationalNTC R_inf R_0 B T2 =
      ((R_0 * B) * (T2 - T1)) / ((T1 + B) * (T2 + B)) := by
  unfold rRationalNTC
  rw [← sub_add_sub_comm R_inf R_inf _ _, sub_self, zero_add]
  have hDen_ne : (T1 + B) * (T2 + B) ≠ 0 := mul_ne_zero hD1 hD2
  apply eq_of_mul_right_cancel hDen_ne
  have h_sub_TB : (T2 + B) - (T1 + B) = T2 - T1 := by
    rw [← sub_add_sub_comm T2 T1 B B, sub_self, add_zero]
  have h_lhs :
      ((R_0 * B) / (T1 + B) - (R_0 * B) / (T2 + B)) * ((T1 + B) * (T2 + B)) =
        (R_0 * B) * (T2 - T1) := by
    calc ((R_0 * B) / (T1 + B) - (R_0 * B) / (T2 + B)) * ((T1 + B) * (T2 + B))
      _ = ((R_0 * B) / (T1 + B)) * ((T1 + B) * (T2 + B)) -
          ((R_0 * B) / (T2 + B)) * ((T1 + B) * (T2 + B)) := sub_mul _ _ _
      _ = (((R_0 * B) / (T1 + B)) * (T1 + B)) * (T2 + B) -
          (((R_0 * B) / (T2 + B)) * (T2 + B)) * (T1 + B) := by
          rw [← mul_assoc ((R_0 * B) / (T1 + B)) (T1 + B) (T2 + B),
              mul_comm (T1 + B) (T2 + B),
              ← mul_assoc ((R_0 * B) / (T2 + B)) (T2 + B) (T1 + B)]
      _ = (R_0 * B) * (T2 + B) - (R_0 * B) * (T1 + B) := by
          rw [div_mul_cancel _ hD1, div_mul_cancel _ hD2]
      _ = (R_0 * B) * (T2 - T1) := by
          rw [← mul_sub, h_sub_TB]
  rw [h_lhs, div_mul_cancel _ hDen_ne]

/-- **Theorem 21.2b (`ntc_rational_strict_decreasing`)**:
    Strict negative-temperature-coefficient (NTC) thermal monotonicity: for `0 ≤ R_inf` (any `R_inf`),
    `0 < R_0`, `0 < B`, `0 < T1`, and `T1 < T2`, heating strictly lowers resistance:
    `rRationalNTC R_inf R_0 B T2 < rRationalNTC R_inf R_0 B T1`. -/
theorem ntc_rational_strict_decreasing (R_inf : F) {R_0 B T1 T2 : F}
    (hR0 : (0 : F) < R_0) (hB : (0 : F) < B) (hT1 : (0 : F) < T1) (h12 : T1 < T2) :
    rRationalNTC R_inf R_0 B T2 < rRationalNTC R_inf R_0 B T1 := by
  apply lt_of_sub_pos
  have hT2 : (0 : F) < T2 := OrderedField.lt_trans hT1 h12
  have hD1 : (0 : F) < T1 + B := add_pos hT1 hB
  have hD2 : (0 : F) < T2 + B := add_pos hT2 hB
  rw [ntc_rational_diff_identity R_inf R_0 B T1 T2 (ne_of_gt hD1) (ne_of_gt hD2)]
  exact div_pos
    (OrderedField.mul_pos (OrderedField.mul_pos hR0 hB) (sub_pos_of_lt h12))
    (OrderedField.mul_pos hD1 hD2)

/-- Raw calorimetric internal thermal energy relative to ambient reference `T_amb`:
    `U_th(T) = C_th · (T - T_amb)`. -/
def uThermal (C_th T T_amb : F) : F :=
  C_th * (T - T_amb)

/-- Discrete Fourier ambient heat-sink energy transfer over step `dt` at effective temperature `T_eff`:
    `Q_sink = dt · (G_th · (T_eff - T_amb))`. -/
def qSinkStep (dt G_th T_eff T_amb : F) : F :=
  dt * (G_th * (T_eff - T_amb))

/-- Exact ambient-reference cancellation for calorimetric thermal storage:
    `uThermal C_th T1 T_amb - uThermal C_th T0 T_amb = C_th * (T1 - T0)`. -/
theorem uThermal_diff (C_th T1 T0 T_amb : F) :
    uThermal C_th T1 T_amb - uThermal C_th T0 T_amb = C_th * (T1 - T0) := by
  unfold uThermal
  rw [← mul_sub, sub_eq_add_neg (T1 - T_amb) (T0 - T_amb), neg_sub, sub_add_sub_cancel]

/-- **Theorem 21.3 (`electrothermal_step_energy_balance`)**:
    Operational Electro-Thermal Step First-Law Identity: from raw calorimetry `uThermal`,
    Fourier ambient sink transfer `qSinkStep`, and discrete thermal evolution
    `C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_eff - T_amb))` ALONE (zero global energy axioms!),
    the step thermal storage increment plus ambient sink heat equals electrical dissipation identically:
    `(uThermal C_th T1 T_amb - uThermal C_th T0 T_amb) + qSinkStep dt G_th T_eff T_amb = Q_diss`. -/
theorem electrothermal_step_energy_balance {C_th T0 T1 T_eff T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_eff - T_amb))) :
    (uThermal C_th T1 T_amb - uThermal C_th T0 T_amb) +
      qSinkStep dt G_th T_eff T_amb = Q_diss := by
  unfold qSinkStep
  rw [uThermal_diff, h_evol, sub_add_cancel]

/-- Exact 2D discrete Leibniz product rule over any `OrderedField F`:
    `a₁ b₁ - a₀ b₀ = ((a₁ + a₀) / 2) · (b₁ - b₀) + (a₁ - a₀) · ((b₁ + b₀) / 2)`. -/
theorem bilinear_midpoint_diff (a0 a1 b0 b1 : F) :
    a1 * b1 - a0 * b0 =
      ((a1 + a0) / 2) * (b1 - b0) + (a1 - a0) * ((b1 + b0) / 2) := by
  apply eq_of_mul_right_cancel two_ne_zero
  have h_rhs :
      (((a1 + a0) / 2) * (b1 - b0) + (a1 - a0) * ((b1 + b0) / 2)) * 2 =
        (a1 + a0) * (b1 - b0) + (a1 - a0) * (b1 + b0) := by
    calc (((a1 + a0) / 2) * (b1 - b0) + (a1 - a0) * ((b1 + b0) / 2)) * 2
      _ = (((a1 + a0) / 2) * (b1 - b0)) * 2 + ((a1 - a0) * ((b1 + b0) / 2)) * 2 :=
          add_mul _ _ 2
      _ = (((a1 + a0) / 2) * 2) * (b1 - b0) + (a1 - a0) * (((b1 + b0) / 2) * 2) := by
          rw [mul_assoc ((a1 + a0) / 2) (b1 - b0) 2, mul_comm (b1 - b0) 2,
              ← mul_assoc ((a1 + a0) / 2) 2 (b1 - b0),
              mul_assoc (a1 - a0) ((b1 + b0) / 2) 2]
      _ = (a1 + a0) * (b1 - b0) + (a1 - a0) * (b1 + b0) := by
          rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
  have h_expand :
      (a1 + a0) * (b1 - b0) + (a1 - a0) * (b1 + b0) = (a1 * b1 - a0 * b0) * 2 := by
    have p1 : (a1 + a0) * (b1 - b0) = (a1 * b1 - a1 * b0) + (a0 * b1 - a0 * b0) := by
      rw [add_mul, mul_sub, mul_sub]
    have p2 : (a1 - a0) * (b1 + b0) = (a1 * b0 - a0 * b0) + (a1 * b1 - a0 * b1) := by
      rw [mul_add, sub_mul, sub_mul, add_comm (a1 * b1 - a0 * b1) (a1 * b0 - a0 * b0)]
    have h2 : (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0) = (a1 * b1 - a0 * b0) * 2 := by
      show (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0) = (a1 * b1 - a0 * b0) * (1 + 1)
      rw [mul_add, mul_one]
    rw [p1, p2, add_add_add_comm,
        sub_add_sub_cancel (a1 * b1) (a1 * b0) (a0 * b0),
        add_comm (a0 * b1 - a0 * b0) (a1 * b1 - a0 * b1),
        sub_add_sub_cancel (a1 * b1) (a0 * b1) (a0 * b0), h2]
  exact (h_rhs.trans h_expand).symm

/-- 2D Curie–Weiss magnetothermal stored magnetic energy:
    `U_Curie(i, θ, g) = (L_∞ i²) / 2 + E_sat0 · (θ · g)` where `θ(T) ≥ 0` is the thermal
    spontaneous-magnetization order factor (`θ → 0` above the Curie temperature `T_C`). -/
def uCurie (L_inf E_sat0 i theta g : F) : F :=
  (L_inf * sq i) / (1 + 1) + E_sat0 * (theta * g)

/-- 2D Curie–Weiss magnetothermal total flux linkage:
    `Φ_Curie(i, θ, s) = L_∞ i + Φ_sat0 · (θ · s)`. -/
def phiCurie (L_inf Phi_sat0 i theta s : F) : F :=
  L_inf * i + Phi_sat0 * (theta * s)

/-- Midpoint-temperature isothermal flux increment
    `ΔΦ_iso = L_∞ (i₁ - i₀) + Φ_sat0 · (((θ₁ + θ₀) / 2) · (s₁ - s₀))`. -/
def curieIsoFluxDiff (L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 : F) : F :=
  L_inf * (i1 - i0) + Phi_sat0 * (((theta1 + theta0) / 2) * (s1 - s0))

/-- Strict non-vanishing of `curieIsoFluxDiff` whenever `i₁ ≠ i₀`: even when total flux change
    `Φ(i₁, θ₁) - Φ(i₀, θ₀) = 0` vanishes due to simultaneous heating toward `T_Curie`,
    the isothermal flux denominator `curieIsoFluxDiff` is strictly non-zero! -/
theorem curieIsoFluxDiff_ne_zero {L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 : F}
    (hL : (0 : F) < L_inf) (hPsat : (0 : F) ≤ Phi_sat0)
    (hTheta0 : (0 : F) ≤ theta0) (hTheta1 : (0 : F) ≤ theta1)
    (hMonoS : (0 : F) ≤ (i1 - i0) * (s1 - s0))
    (hNe : i1 ≠ i0) :
    curieIsoFluxDiff L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 ≠ 0 := by
  intro hZero
  unfold curieIsoFluxDiff at hZero
  have hdi_ne : i1 - i0 ≠ 0 := fun h0 => hNe (sub_eq_zero_iff.mp h0)
  have h_air_pos : (0 : F) < L_inf * sq (i1 - i0) :=
    OrderedField.mul_pos hL (sq_pos_of_ne_zero hdi_ne)
  have h_tbar_nn : (0 : F) ≤ (theta1 + theta0) / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg (add_nonneg hTheta1 hTheta0) (le_of_lt (inv_pos two_pos))
  have h_core_nn :
      (0 : F) ≤ (Phi_sat0 * ((theta1 + theta0) / 2)) * ((i1 - i0) * (s1 - s0)) :=
    mul_nonneg (mul_nonneg hPsat h_tbar_nn) hMonoS
  have h_prod_eq :
      (i1 - i0) * (L_inf * (i1 - i0) + Phi_sat0 * (((theta1 + theta0) / 2) * (s1 - s0))) =
        L_inf * sq (i1 - i0) +
          (Phi_sat0 * ((theta1 + theta0) / 2)) * ((i1 - i0) * (s1 - s0)) := by
    unfold sq
    have t1 : (i1 - i0) * (L_inf * (i1 - i0)) = L_inf * ((i1 - i0) * (i1 - i0)) := by
      rw [← mul_assoc (i1 - i0) L_inf (i1 - i0), mul_comm (i1 - i0) L_inf, mul_assoc]
    have t2 :
        (i1 - i0) * (Phi_sat0 * (((theta1 + theta0) / 2) * (s1 - s0))) =
          (Phi_sat0 * ((theta1 + theta0) / 2)) * ((i1 - i0) * (s1 - s0)) := by
      rw [← mul_assoc Phi_sat0 ((theta1 + theta0) / 2) (s1 - s0),
          ← mul_assoc (i1 - i0) (Phi_sat0 * ((theta1 + theta0) / 2)) (s1 - s0),
          mul_comm (i1 - i0) (Phi_sat0 * ((theta1 + theta0) / 2)),
          mul_assoc (Phi_sat0 * ((theta1 + theta0) / 2)) (i1 - i0) (s1 - s0)]
    rw [mul_add, t1, t2]
  have h_pos :
      (0 : F) < (i1 - i0) *
        (L_inf * (i1 - i0) + Phi_sat0 * (((theta1 + theta0) / 2) * (s1 - s0))) := by
    rw [h_prod_eq]
    exact add_pos_of_pos_of_nonneg h_air_pos h_core_nn
  rw [hZero, mul_zero] at h_pos
  exact OrderedField.lt_irrefl 0 h_pos

/-- Singularity-free coupled path-average Curie inductor current `ī_L`:
    combines air-core midpoint current `(i₁ + i₀)/2` with single-variable isothermal core secant
    `i_bar_core` across `curieIsoFluxDiff`, reducing identically to `i₀` when `i₁ = i₀`. -/
def iBarCurie [DecidableEq F]
    (L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 i_bar_core : F) : F :=
  if i1 = i0 then i0
  else
    (L_inf * (i1 - i0) * ((i1 + i0) / 2) +
      (Phi_sat0 * (((theta1 + theta0) / 2) * (s1 - s0))) * i_bar_core) /
    curieIsoFluxDiff L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1

/-- Reversible magnetocaloric heat released from the magnetic spin system into the thermal lattice
    during a coupled `(i₀, θ₀) → (i₁, θ₁)` step:
    `Q_mc = (ī_L · (Φ_sat0 · (s₁ + s₀)/2) - E_sat0 · (g₁ + g₀)/2) · (θ₁ - θ₀)`.
    Notice `Q_mc = 0` identically for every isothermal step (`θ₁ = θ₀`), and in the continuous
    limit `Q_mc → W_co,core(i) dθ = (i φ_core(i) - U_core(i)) dθ`. -/
def qMagnetocaloric (Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1 i_bar_L : F) : F :=
  (i_bar_L * (Phi_sat0 * ((s1 + s0) / 2)) - E_sat0 * ((g1 + g0) / 2)) * (theta1 - theta0)

/-- Negated convention `Q_mc_spin = - Q_mc` (reversible magnetocaloric energy absorbed by the
    magnetic spin system from the thermal lattice, so `ΔU_Curie = dt · (v̄_L · ī_L) + Q_mc_spin`). -/
def qMagnetocaloricSpin (Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1 i_bar_L : F) : F :=
  (E_sat0 * ((g1 + g0) / 2) - i_bar_L * (Phi_sat0 * ((s1 + s0) / 2))) * (theta1 - theta0)

/-- Core 2D bilinear discrete-gradient work lemma for a Curie–Weiss magnetothermal inductor:
    from single-variable isothermal core secant `(Phi_sat0 * (s1 - s0)) * i_bar_core = E_sat0 * (g1 - g0)`
    and Faraday step law `phiCurie_1 - phiCurie_0 = dt * v_bar_L`,
    `uCurie_1 - uCurie_0 = dt * (v_bar_L * iBarCurie ...) + qMagnetocaloricSpin ...`
    (equivalently `(uCurie_1 - uCurie_0) + qMagnetocaloric ... = dt * (v_bar_L * iBarCurie ...)`). -/
theorem curie_magnetothermal_work_decomp [DecidableEq F]
    {L_inf Phi_sat0 E_sat0 i0 i1 theta0 theta1 s0 s1 g0 g1 i_bar_core dt v_bar_L : F}
    (hL : (0 : F) < L_inf) (hPsat : (0 : F) ≤ Phi_sat0)
    (hTheta0 : (0 : F) ≤ theta0) (hTheta1 : (0 : F) ≤ theta1)
    (hMonoS : (0 : F) ≤ (i1 - i0) * (s1 - s0))
    (hEqS : i1 = i0 → s1 = s0)
    (hSecant : (Phi_sat0 * (s1 - s0)) * i_bar_core = E_sat0 * (g1 - g0))
    (hFaraday :
      phiCurie L_inf Phi_sat0 i1 theta1 s1 - phiCurie L_inf Phi_sat0 i0 theta0 s0 =
        dt * v_bar_L) :
    let i_bar_L := iBarCurie L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 i_bar_core
    uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0 =
      dt * (v_bar_L * i_bar_L) +
        qMagnetocaloricSpin Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1 i_bar_L := by
  intro i_bar_L
  have h_iso_work :
      i_bar_L * curieIsoFluxDiff L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 =
        L_inf * (i1 - i0) * ((i1 + i0) / 2) +
          ((theta1 + theta0) / 2) * (E_sat0 * (g1 - g0)) := by
    have h_core_term :
        (Phi_sat0 * (((theta1 + theta0) / 2) * (s1 - s0))) * i_bar_core =
          ((theta1 + theta0) / 2) * (E_sat0 * (g1 - g0)) := by
      calc (Phi_sat0 * (((theta1 + theta0) / 2) * (s1 - s0))) * i_bar_core
        _ = (((theta1 + theta0) / 2) * (Phi_sat0 * (s1 - s0))) * i_bar_core := by
            rw [← mul_assoc Phi_sat0 ((theta1 + theta0) / 2) (s1 - s0),
                mul_comm Phi_sat0 ((theta1 + theta0) / 2),
                mul_assoc ((theta1 + theta0) / 2) Phi_sat0 (s1 - s0)]
        _ = ((theta1 + theta0) / 2) * ((Phi_sat0 * (s1 - s0)) * i_bar_core) :=
            mul_assoc _ _ _
        _ = ((theta1 + theta0) / 2) * (E_sat0 * (g1 - g0)) := by rw [hSecant]
    show iBarCurie L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 i_bar_core *
           curieIsoFluxDiff L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 = _
    unfold iBarCurie
    by_cases h_eq : i1 = i0
    · have hs : s1 = s0 := hEqS h_eq
      rw [if_pos h_eq, ← h_core_term]
      unfold curieIsoFluxDiff
      rw [h_eq, hs, sub_self i0, sub_self s0,
          mul_zero L_inf, mul_zero ((theta1 + theta0) / 2), mul_zero Phi_sat0,
          add_zero, mul_zero i0, zero_mul ((i0 + i0) / 2), zero_mul i_bar_core, add_zero]
    · rw [if_neg h_eq]
      have h_den_ne : curieIsoFluxDiff L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 ≠ 0 :=
        curieIsoFluxDiff_ne_zero hL hPsat hTheta0 hTheta1 hMonoS h_eq
      rw [div_mul_cancel _ h_den_ne, h_core_term]
  have h_phi_split :
      phiCurie L_inf Phi_sat0 i1 theta1 s1 - phiCurie L_inf Phi_sat0 i0 theta0 s0 =
        curieIsoFluxDiff L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 +
          (Phi_sat0 * ((s1 + s0) / 2)) * (theta1 - theta0) := by
    unfold phiCurie curieIsoFluxDiff
    rw [← sub_add_sub_comm, ← mul_sub L_inf, ← mul_sub Phi_sat0,
        bilinear_midpoint_diff theta0 theta1 s0 s1, mul_add Phi_sat0, add_assoc]
    have h_sw :
        Phi_sat0 * ((theta1 - theta0) * ((s1 + s0) / 2)) =
          (Phi_sat0 * ((s1 + s0) / 2)) * (theta1 - theta0) := by
      rw [mul_comm (theta1 - theta0) ((s1 + s0) / 2), mul_assoc]
    rw [h_sw]
  have h_u_split :
      uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0 =
        (L_inf * (i1 - i0) * ((i1 + i0) / 2) +
          ((theta1 + theta0) / 2) * (E_sat0 * (g1 - g0))) +
        (E_sat0 * ((g1 + g0) / 2)) * (theta1 - theta0) := by
    unfold uCurie
    have h_air :
        (L_inf * sq i1) / (1 + 1) - (L_inf * sq i0) / (1 + 1) =
          L_inf * (i1 - i0) * ((i1 + i0) / 2) :=
      midpoint_quadratic_diff L_inf i1 i0
    have h_eg :
        E_sat0 * (theta1 * g1) - E_sat0 * (theta0 * g0) =
          ((theta1 + theta0) / 2) * (E_sat0 * (g1 - g0)) +
            (E_sat0 * ((g1 + g0) / 2)) * (theta1 - theta0) := by
      rw [← mul_sub E_sat0, bilinear_midpoint_diff theta0 theta1 g0 g1, mul_add E_sat0]
      have t1 :
          E_sat0 * (((theta1 + theta0) / 2) * (g1 - g0)) =
            ((theta1 + theta0) / 2) * (E_sat0 * (g1 - g0)) := by
        rw [← mul_assoc E_sat0 ((theta1 + theta0) / 2) (g1 - g0),
            mul_comm E_sat0 ((theta1 + theta0) / 2),
            mul_assoc ((theta1 + theta0) / 2) E_sat0 (g1 - g0)]
      have t2 :
          E_sat0 * ((theta1 - theta0) * ((g1 + g0) / 2)) =
            (E_sat0 * ((g1 + g0) / 2)) * (theta1 - theta0) := by
        rw [mul_comm (theta1 - theta0) ((g1 + g0) / 2), mul_assoc]
      rw [t1, t2]
    rw [← sub_add_sub_comm, h_air, h_eg, ← add_assoc]
  have h_elec :
      dt * (v_bar_L * i_bar_L) =
        i_bar_L * curieIsoFluxDiff L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 +
          (i_bar_L * (Phi_sat0 * ((s1 + s0) / 2))) * (theta1 - theta0) := by
    calc dt * (v_bar_L * i_bar_L)
      _ = i_bar_L * (dt * v_bar_L) := by
          rw [← mul_assoc dt v_bar_L i_bar_L, mul_comm (dt * v_bar_L) i_bar_L]
      _ = i_bar_L * (phiCurie L_inf Phi_sat0 i1 theta1 s1 -
                     phiCurie L_inf Phi_sat0 i0 theta0 s0) := by rw [← hFaraday]
      _ = i_bar_L * curieIsoFluxDiff L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 +
            (i_bar_L * (Phi_sat0 * ((s1 + s0) / 2))) * (theta1 - theta0) := by
          rw [h_phi_split, mul_add, ← mul_assoc i_bar_L (Phi_sat0 * ((s1 + s0) / 2)) _]
  rw [h_u_split, ← h_iso_work, h_elec]
  unfold qMagnetocaloricSpin
  rw [add_assoc, ← add_mul,
      add_comm (i_bar_L * (Phi_sat0 * ((s1 + s0) / 2))) _, sub_add_cancel]

/-- **Theorem 21.4 (`curie_magnetothermal_step_identity`)**:
    Exact 2D Curie–Weiss Magnetothermal Product Discrete-Gradient & First-Law Cancellation Identity:
    1. Magnetic energy decomposition (lattice-directed `Q_mc := qMagnetocaloric`):
       `(uCurie_1 - uCurie_0) = dt * (v_bar_L * i_bar_L) - Q_mc`
       (and equivalently `(uCurie_1 - uCurie_0) = dt * (v_bar_L * i_bar_L) + Q_mc_spin` where `Q_mc_spin = -Q_mc`);
    2. Coupled electro-magneto-thermal First-Law conservation:
       Combined with core thermal balance `C_th * (T1 - T0) - Q_mc + Q_sink = Q_eddy`,
       total electro-magneto-thermal energy cancels `Q_mc` **identically**:
       `(uCurie_1 - uCurie_0) + C_th * (T1 - T0) + Q_sink = dt * (v_bar_L * i_bar_L) + Q_eddy`! -/
theorem curie_magnetothermal_step_identity [DecidableEq F]
    {L_inf Phi_sat0 E_sat0 i0 i1 theta0 theta1 s0 s1 g0 g1 i_bar_core
     dt v_bar_L C_th T0 T1 Q_sink Q_eddy : F}
    (hL : (0 : F) < L_inf) (hPsat : (0 : F) ≤ Phi_sat0)
    (hTheta0 : (0 : F) ≤ theta0) (hTheta1 : (0 : F) ≤ theta1)
    (hMonoS : (0 : F) ≤ (i1 - i0) * (s1 - s0))
    (hEqS : i1 = i0 → s1 = s0)
    (hSecant : (Phi_sat0 * (s1 - s0)) * i_bar_core = E_sat0 * (g1 - g0))
    (hFaraday :
      phiCurie L_inf Phi_sat0 i1 theta1 s1 - phiCurie L_inf Phi_sat0 i0 theta0 s0 =
        dt * v_bar_L)
    (hThermal :
      C_th * (T1 - T0) -
        qMagnetocaloric Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1
          (iBarCurie L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 i_bar_core) +
      Q_sink = Q_eddy) :
    let i_bar_L := iBarCurie L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 i_bar_core
    let Q_mc := qMagnetocaloric Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1 i_bar_L
    let Q_mc_spin := qMagnetocaloricSpin Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1 i_bar_L
    (uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0 =
       dt * (v_bar_L * i_bar_L) + Q_mc_spin) ∧
    ((uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0) + Q_mc =
       dt * (v_bar_L * i_bar_L)) ∧
    ((uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0) +
       C_th * (T1 - T0) + Q_sink =
       dt * (v_bar_L * i_bar_L) + Q_eddy) := by
  intro i_bar_L Q_mc Q_mc_spin
  have h_decomp :
      uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0 =
        dt * (v_bar_L * i_bar_L) + Q_mc_spin :=
    curie_magnetothermal_work_decomp hL hPsat hTheta0 hTheta1 hMonoS hEqS hSecant hFaraday
  have h_mc_sum : Q_mc_spin + Q_mc = 0 := by
    show qMagnetocaloricSpin Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1 i_bar_L +
         qMagnetocaloric Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1 i_bar_L = 0
    unfold qMagnetocaloricSpin qMagnetocaloric
    rw [← add_mul, ← neg_sub (i_bar_L * (Phi_sat0 * ((s1 + s0) / 2))) (E_sat0 * ((g1 + g0) / 2)),
        neg_add_cancel, zero_mul]
  have h_mag_lattice :
      (uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0) + Q_mc =
        dt * (v_bar_L * i_bar_L) := by
    rw [h_decomp, add_assoc, h_mc_sum, add_zero]
  refine ⟨h_decomp, h_mag_lattice, ?_⟩
  calc (uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0) +
         C_th * (T1 - T0) + Q_sink
    _ = ((uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0) +
         ((C_th * (T1 - T0) - Q_mc) + Q_mc)) + Q_sink := by
        rw [sub_add_cancel (C_th * (T1 - T0)) Q_mc]
    _ = ((uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0) + Q_mc) +
        ((C_th * (T1 - T0) - Q_mc) + Q_sink) := by
        rw [add_comm (C_th * (T1 - T0) - Q_mc) Q_mc,
            ← add_assoc (uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0) Q_mc _,
            add_assoc ((uCurie L_inf E_sat0 i1 theta1 g1 - uCurie L_inf E_sat0 i0 theta0 g0) + Q_mc) _ Q_sink]
    _ = dt * (v_bar_L * i_bar_L) + Q_eddy := by
        rw [h_mag_lattice, hThermal]

/-- Logarithmic-mean discrete device entropy increment over a step `(T₀, T₁)` at effective
    logarithmic-mean temperature `T_ln > 0`:
    `ΔS_device = (C_th · (T₁ - T₀)) / T_ln` (exact integral `∫_{T₀}^{T₁} C_th dT / T = C_th ln(T₁/T₀)`
    when `T_ln = (T₁ - T₀) / ln(T₁/T₀)`). -/
def dSDeviceStep (C_th T0 T1 T_ln : F) : F :=
  (C_th * (T1 - T0)) / T_ln

/-- Total step universe (device + isothermal ambient reservoir at `T_amb > 0`) entropy production:
    `ΔS_univ = ΔS_device + Q_sink / T_amb = (C_th · (T₁ - T₀)) / T_ln + (dt · (G_th · (T_ln - T_amb))) / T_amb`. -/
def dSUniverseStep (C_th T0 T1 T_ln dt G_th T_amb : F) : F :=
  dSDeviceStep C_th T0 T1 T_ln + (dt * (G_th * (T_ln - T_amb))) / T_amb

/-- **Theorem 21.5a (`electrothermal_clausius_decomposition`)**:
    Exact Clausius–Fourier Algebraic Entropy Decomposition (ZERO Second-Law axioms assumed!):
    From discrete thermal evolution `C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_ln - T_amb))`
    at `0 < T_ln` and `0 < T_amb` ALONE, total universe entropy change decomposes into electrical
    entropy generation `Q_diss / T_ln` plus quadratic Fourier thermal-conduction entropy generation:
    `dS_device + (dt * (G_th * (T_ln - T_amb))) / T_amb = Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)`. -/
theorem electrothermal_clausius_decomposition
    {C_th T0 T1 T_ln T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_ln - T_amb)))
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    dSDeviceStep C_th T0 T1 T_ln + (dt * (G_th * (T_ln - T_amb))) / T_amb =
      Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
  unfold dSDeviceStep
  have hTln_ne : T_ln ≠ 0 := ne_of_gt hTln
  have hTamb_ne : T_amb ≠ 0 := ne_of_gt hTamb
  have hProd_ne : T_ln * T_amb ≠ 0 := mul_ne_zero hTln_ne hTamb_ne
  apply eq_of_mul_right_cancel hProd_ne
  let Q_s := dt * (G_th * (T_ln - T_amb))
  have h_sub_rearrange : ∀ a b c : F, (a - b) + c = a + (c - b) := by
    intro a b c
    rw [sub_eq_add_neg a b, add_assoc a (-b) c, add_comm (-b) c, ← sub_eq_add_neg c b]
  have h_qs_sq : Q_s * (T_ln - T_amb) = dt * G_th * sq (T_ln - T_amb) := by
    unfold sq
    show (dt * (G_th * (T_ln - T_amb))) * (T_ln - T_amb) =
         (dt * G_th) * ((T_ln - T_amb) * (T_ln - T_amb))
    rw [← mul_assoc dt G_th (T_ln - T_amb),
        mul_assoc (dt * G_th) (T_ln - T_amb) (T_ln - T_amb)]
  have h_lhs :
      ((C_th * (T1 - T0)) / T_ln + Q_s / T_amb) * (T_ln * T_amb) =
        Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by
    calc ((C_th * (T1 - T0)) / T_ln + Q_s / T_amb) * (T_ln * T_amb)
      _ = ((Q_diss - Q_s) / T_ln) * (T_ln * T_amb) + (Q_s / T_amb) * (T_ln * T_amb) := by
          rw [h_evol, add_mul]
      _ = (((Q_diss - Q_s) / T_ln) * T_ln) * T_amb + ((Q_s / T_amb) * T_amb) * T_ln := by
          rw [← mul_assoc ((Q_diss - Q_s) / T_ln) T_ln T_amb,
              mul_comm T_ln T_amb,
              ← mul_assoc (Q_s / T_amb) T_amb T_ln]
      _ = (Q_diss - Q_s) * T_amb + Q_s * T_ln := by
          rw [div_mul_cancel _ hTln_ne, div_mul_cancel _ hTamb_ne]
      _ = (Q_diss * T_amb - Q_s * T_amb) + Q_s * T_ln := by rw [sub_mul]
      _ = Q_diss * T_amb + Q_s * (T_ln - T_amb) := by
          rw [h_sub_rearrange, ← mul_sub]
      _ = Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by rw [h_qs_sq]
  have h_rhs :
      (Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)) * (T_ln * T_amb) =
        Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by
    calc (Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)) * (T_ln * T_amb)
      _ = ((Q_diss / T_ln) * T_ln) * T_amb +
          ((dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)) * (T_ln * T_amb) := by
          rw [add_mul, ← mul_assoc (Q_diss / T_ln) T_ln T_amb]
      _ = Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by
          rw [div_mul_cancel _ hTln_ne, div_mul_cancel _ hProd_ne]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 21.5b (`electrothermal_clausius_entropy_nonneg`)**:
    Emergent Discrete Second Law of Thermodynamics (`0 ≤ ΔS_univ`):
    Without assuming ANY Second-Law axiom, whenever electrical dissipation `0 ≤ Q_diss`,
    time step `0 ≤ dt`, Fourier thermal conductance `0 ≤ G_th`, and absolute temperatures
    `0 < T_ln`, `0 < T_amb`, universe entropy production is unconditionally non-negative! -/
theorem electrothermal_clausius_entropy_nonneg
    {C_th T0 T1 T_ln T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_ln - T_amb)))
    (hQ : (0 : F) ≤ Q_diss) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_th)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    (0 : F) ≤ dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb := by
  unfold dSUniverseStep
  rw [electrothermal_clausius_decomposition h_evol hTln hTamb]
  have h_elec_nn : (0 : F) ≤ Q_diss / T_ln := by
    rw [div_eq_mul_inv]
    exact mul_nonneg hQ (le_of_lt (inv_pos hTln))
  have h_four_nn : (0 : F) ≤ (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
    rw [div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hdt hG) (sq_nonneg (T_ln - T_amb)))
      (le_of_lt (inv_pos (OrderedField.mul_pos hTln hTamb)))
  exact add_nonneg h_elec_nn h_four_nn

/-- **Theorem 21.5c (`electrothermal_clausius_entropy_strict_pos`)**:
    Strict Irreversibility of the Emergent Discrete Second Law (`0 < ΔS_univ`):
    Whenever `0 ≤ Q_diss`, `0 ≤ dt`, `0 ≤ G_th`, `0 < T_ln`, `0 < T_amb`, and EITHER electrical
    dissipation is strictly active (`0 < Q_diss`) OR Fourier heat conduction occurs across a
    non-zero thermal gradient (`0 < dt ∧ 0 < G_th ∧ T_ln ≠ T_amb`), total universe entropy
    strictly increases (`0 < ΔS_univ`)! -/
theorem electrothermal_clausius_entropy_strict_pos
    {C_th T0 T1 T_ln T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_ln - T_amb)))
    (hQ : (0 : F) ≤ Q_diss) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_th)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb)
    (h_active : (0 : F) < Q_diss ∨ ((0 : F) < dt ∧ (0 : F) < G_th ∧ T_ln ≠ T_amb)) :
    (0 : F) < dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb := by
  unfold dSUniverseStep
  rw [electrothermal_clausius_decomposition h_evol hTln hTamb]
  have h_elec_nn : (0 : F) ≤ Q_diss / T_ln := by
    rw [div_eq_mul_inv]
    exact mul_nonneg hQ (le_of_lt (inv_pos hTln))
  have h_four_nn : (0 : F) ≤ (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
    rw [div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hdt hG) (sq_nonneg (T_ln - T_amb)))
      (le_of_lt (inv_pos (OrderedField.mul_pos hTln hTamb)))
  cases h_active with
  | inl hQ_pos =>
    exact add_pos_of_pos_of_nonneg (div_pos hQ_pos hTln) h_four_nn
  | inr hF =>
    have h_dT_ne : T_ln - T_amb ≠ 0 := fun h0 => hF.2.2 (sub_eq_zero_iff.mp h0)
    have h_num_pos : (0 : F) < dt * G_th * sq (T_ln - T_amb) :=
      OrderedField.mul_pos (OrderedField.mul_pos hF.1 hF.2.1) (sq_pos_of_ne_zero h_dT_ne)
    have h_four_pos : (0 : F) < (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb) :=
      div_pos h_num_pos (OrderedField.mul_pos hTln hTamb)
    exact add_pos_of_nonneg_of_pos h_elec_nn h_four_pos

end ElectroThermalEntropyModule

/-! ## Module 22: 2D Maxwell Yee-Grid Parallel-Plate Waveguides, Discrete 2D Green-Stokes Poynting Theorem, & Spatial Radiation Damping -/

section TwoDimMaxwellYeePlaneModule

variable {F : Type u} [OrderedField F]

/-- **Theorem 22.1a (`parallel_plate_weber_kohlrausch_invariance`)**:
    For a parallel-plate electromagnetic waveguide with plate separation `0 < d`, vacuum magnetic
    permeability `0 < mu0`, and dielectric permittivity `0 < eps`, define sheet inductance per square
    `l_sq := mu0 * d` and sheet capacitance per unit area `c_sq := eps / d`. Then:
    - `0 < l_sq` and `0 < c_sq`,
    - Exact 2D Weber-Kohlrausch plate-separation invariance `l_sq * c_sq = mu0 * eps`
      (proving 2D electromagnetic wave velocity squared `(l_sq * c_sq)⁻¹ = (mu0 * eps)⁻¹` is strictly
      independent of parallel-plate separation `d`!),
    - Strictly positive squared sheet surge impedance `0 < l_sq / c_sq`. -/
theorem parallel_plate_weber_kohlrausch_invariance {mu0 eps d : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps) (h_d : (0 : F) < d) :
    let l_sq := mu0 * d
    let c_sq := eps / d
    (0 : F) < l_sq ∧
    (0 : F) < c_sq ∧
    l_sq * c_sq = mu0 * eps ∧
    (0 : F) < l_sq / c_sq ∧
    l_sq / c_sq = (mu0 / eps) * sq d := by
  intro l_sq c_sq
  have hl : (0 : F) < l_sq := OrderedField.mul_pos h_mu0 h_d
  have hc : (0 : F) < c_sq := div_pos h_eps h_d
  have hd_ne : d ≠ 0 := ne_of_gt h_d
  have h_eps_ne : eps ≠ 0 := ne_of_gt h_eps
  have h_wk : l_sq * c_sq = mu0 * eps := by
    show (mu0 * d) * (eps / d) = mu0 * eps
    calc (mu0 * d) * (eps / d)
      _ = mu0 * (d * (eps / d)) := mul_assoc mu0 d (eps / d)
      _ = mu0 * eps := by rw [mul_div_cancel_left eps hd_ne]
  have h_z_sq : (0 : F) < l_sq / c_sq := div_pos hl hc
  have h_z_formula : l_sq / c_sq = (mu0 / eps) * sq d := by
    apply eq_of_mul_right_cancel (ne_of_gt hc)
    show (l_sq / c_sq) * c_sq = ((mu0 / eps) * sq d) * (eps / d)
    rw [div_mul_cancel l_sq (ne_of_gt hc)]
    unfold sq
    calc mu0 * d
      _ = (mu0 * d) * (d / d) := by
          have hdd : d / d = (1 : F) := by
            rw [div_eq_mul_inv, mul_inv_cancel hd_ne]
          rw [hdd, mul_one]
      _ = ((mu0 / eps) * eps) * (d * (d / d)) := by
          rw [div_mul_cancel mu0 h_eps_ne, mul_assoc]
      _ = ((mu0 / eps) * (d * d)) * (eps / d) := by
          rw [div_eq_mul_inv d d, ← mul_assoc d d (inv d), div_eq_mul_inv eps d]
          exact (mul_mul_mul_comm (mu0 / eps) (d * d) eps (inv d)).symm
  exact ⟨hl, hc, h_wk, h_z_sq, h_z_formula⟩

/-- **Theorem 22.1b (`yee2d_cell_lc_transit_scaling`)**:
    For a rectangular `dx × dy` parallel-plate Yee cell with plate separation `0 < d` and side lengths
    `0 < dx`, `0 < dy`, the product of $x$-directed cell inductance `Lx_cell = mu0 * d * (dx / dy)` and
    cell parallel-plate capacitance `C_cell = eps * ((dx * dy) / d)` satisfies exact separation- and
    aspect-independent transit-time scaling:
      `(mu0 * d * (dx / dy)) * (eps * ((dx * dy) / d)) = (mu0 * eps) * sq dx`. -/
theorem yee2d_cell_lc_transit_scaling (mu0 eps : F) {d dx dy : F}
    (h_d : (0 : F) < d) (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) :
    (mu0 * d * (dx / dy)) * (eps * ((dx * dy) / d)) = (mu0 * eps) * sq dx ∧
    (0 : F) < dx * dy := by
  refine ⟨?_, OrderedField.mul_pos h_dx h_dy⟩
  have hd_ne : d ≠ 0 := ne_of_gt h_d
  have hdy_ne : dy ≠ 0 := ne_of_gt h_dy
  have h_d_cancel : d * (eps * ((dx * dy) / d)) = eps * (dx * dy) := by
    calc d * (eps * ((dx * dy) / d))
      _ = (d * eps) * ((dx * dy) / d) := (mul_assoc d eps ((dx * dy) / d)).symm
      _ = (eps * d) * ((dx * dy) / d) := by rw [mul_comm d eps]
      _ = eps * (d * ((dx * dy) / d)) := mul_assoc eps d ((dx * dy) / d)
      _ = eps * (dx * dy) := by rw [mul_div_cancel_left (dx * dy) hd_ne]
  have h_dy_cancel : (dx / dy) * (dx * dy) = sq dx := by
    unfold sq
    calc (dx / dy) * (dx * dy)
      _ = (dx / dy) * (dy * dx) := by rw [mul_comm dx dy]
      _ = ((dx / dy) * dy) * dx := (mul_assoc (dx / dy) dy dx).symm
      _ = dx * dx := by rw [div_mul_cancel dx hdy_ne]
  calc (mu0 * d * (dx / dy)) * (eps * ((dx * dy) / d))
    _ = (mu0 * (d * (dx / dy))) * (eps * ((dx * dy) / d)) := by rw [mul_assoc mu0 d (dx / dy)]
    _ = (mu0 * ((dx / dy) * d)) * (eps * ((dx * dy) / d)) := by rw [mul_comm d (dx / dy)]
    _ = ((mu0 * (dx / dy)) * d) * (eps * ((dx * dy) / d)) := by rw [← mul_assoc mu0 (dx / dy) d]
    _ = (mu0 * (dx / dy)) * (d * (eps * ((dx * dy) / d))) :=
        mul_assoc (mu0 * (dx / dy)) d (eps * ((dx * dy) / d))
    _ = (mu0 * (dx / dy)) * (eps * (dx * dy)) := by rw [h_d_cancel]
    _ = (mu0 * eps) * ((dx / dy) * (dx * dy)) :=
        mul_mul_mul_comm mu0 (dx / dy) eps (dx * dy)
    _ = (mu0 * eps) * sq dx := by rw [h_dy_cancel]

/-- Strict positivity of rectangular 2D Yee-cell physical parameters `Lx_cell`, `Ly_cell`, `C_cell`
    derived from `0 < mu0`, `0 < eps`, `0 < d`, `0 < dx`, `0 < dy`. -/
theorem yee2d_cell_lc_pos {mu0 eps d dx dy : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps)
    (h_d : (0 : F) < d) (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) :
    (0 : F) < mu0 * d * (dx / dy) ∧
    (0 : F) < mu0 * d * (dy / dx) ∧
    (0 : F) < eps * ((dx * dy) / d) := by
  have h_l_sq : (0 : F) < mu0 * d := OrderedField.mul_pos h_mu0 h_d
  have h_Lx : (0 : F) < mu0 * d * (dx / dy) := OrderedField.mul_pos h_l_sq (div_pos h_dx h_dy)
  have h_Ly : (0 : F) < mu0 * d * (dy / dx) := OrderedField.mul_pos h_l_sq (div_pos h_dy h_dx)
  have h_area : (0 : F) < dx * dy := OrderedField.mul_pos h_dx h_dy
  have h_C : (0 : F) < eps * ((dx * dy) / d) := OrderedField.mul_pos h_eps (div_pos h_area h_d)
  exact ⟨h_Lx, h_Ly, h_C⟩

/-- Electromagnetic energy stored in a single 2D staggered Maxwell Yee cell `(Lx, Ly, C_cell)`:
    `E_cell = (Lx * ix^2) / 2 + (Ly * iy^2) / 2 + (C_cell * vc^2) / 2`. -/
def yee2dCellEnergy (Lx Ly C_cell ix iy vc : F) : F :=
  (Lx * sq ix) / 2 + (Ly * sq iy) / 2 + (C_cell * sq vc) / 2

/-- **Theorem 22.2 (`yee2d_cell_poynting_step`)**:
    For a single 2D staggered Maxwell Yee cell `(Lx, Ly, C_cell, Rx, Ry, G_diel, dt)` obeying ONLY
    raw discrete Implicit-Midpoint Faraday induction ($x$ and $y$ surface loops) and 2D Ampère-Maxwell
    displacement-current continuity with external port injection `i_port`:
    - `Lx * (ix1 - ix0) = dt * (v_W - v_cell - Rx * ix_bar)`
    - `Ly * (iy1 - iy0) = dt * (v_S - v_cell - Ry * iy_bar)`
    - `C_cell * (vc1 - vc0) = dt * ((ix_bar - ix_E_bar) + (iy_bar - iy_N_bar) + i_port - G_diel * v_cell)`
    where `v_cell = (vc0 + vc1) / (1 + 1)`, `ix_bar = (ix0 + ix1) / (1 + 1)`, and
    `iy_bar = (iy0 + iy1) / (1 + 1)`, the exact 4-face discrete 2D Poynting identity emerges:
      `(E_cell_1 - E_cell_0) + dt * (Rx * sq ix_bar + Ry * sq iy_bar + G_diel * sq v_cell) =`
      `  dt * ((v_W * ix_bar - v_cell * ix_E_bar) + (v_S * iy_bar - v_cell * iy_N_bar) + v_cell * i_port)`. -/
theorem yee2d_cell_poynting_step
    (Lx Ly C_cell Rx Ry G_diel dt
     ix0 ix1 iy0 iy1 vc0 vc1
     ix_bar iy_bar v_cell
     v_W v_S ix_E_bar iy_N_bar i_port : F)
    (h_v_cell : v_cell = (vc0 + vc1) / (1 + 1))
    (h_ix_bar : ix_bar = (ix0 + ix1) / (1 + 1))
    (h_iy_bar : iy_bar = (iy0 + iy1) / (1 + 1))
    (h_faraday_x : Lx * (ix1 - ix0) = dt * (v_W - v_cell - Rx * ix_bar))
    (h_faraday_y : Ly * (iy1 - iy0) = dt * (v_S - v_cell - Ry * iy_bar))
    (h_ampere : C_cell * (vc1 - vc0) =
      dt * ((ix_bar - ix_E_bar) + (iy_bar - iy_N_bar) + i_port - G_diel * v_cell)) :
    let E_cell_0 := yee2dCellEnergy Lx Ly C_cell ix0 iy0 vc0
    let E_cell_1 := yee2dCellEnergy Lx Ly C_cell ix1 iy1 vc1
    (E_cell_1 - E_cell_0) + dt * (Rx * sq ix_bar + Ry * sq iy_bar + G_diel * sq v_cell) =
      dt * ((v_W * ix_bar - v_cell * ix_E_bar) + (v_S * iy_bar - v_cell * iy_N_bar) + v_cell * i_port) := by
  intro E_cell_0 E_cell_1
  have h_vc_mid : (vc1 + vc0) / 2 = v_cell := by
    show (vc1 + vc0) / (1 + 1) = v_cell
    rw [add_comm vc1 vc0]
    exact h_v_cell.symm
  have h_ix_mid : (ix1 + ix0) / 2 = ix_bar := by
    show (ix1 + ix0) / (1 + 1) = ix_bar
    rw [add_comm ix1 ix0]
    exact h_ix_bar.symm
  have h_iy_mid : (iy1 + iy0) / 2 = iy_bar := by
    show (iy1 + iy0) / (1 + 1) = iy_bar
    rw [add_comm iy1 iy0]
    exact h_iy_bar.symm
  have h_mag_x :
      ((Lx * sq ix1) / 2 - (Lx * sq ix0) / 2) + dt * (Rx * sq ix_bar) =
        dt * (v_W * ix_bar - v_cell * ix_bar) := by
    have h1 :
        (Lx * sq ix1) / 2 - (Lx * sq ix0) / 2 =
          dt * (v_W * ix_bar - v_cell * ix_bar) - dt * (Rx * sq ix_bar) := by
      rw [midpoint_quadratic_diff Lx ix1 ix0, h_ix_mid, h_faraday_x,
          mul_assoc dt ((v_W - v_cell) - Rx * ix_bar) ix_bar,
          sub_mul, sub_mul, mul_assoc Rx ix_bar ix_bar, mul_sub]
      rfl
    rw [h1, sub_add_cancel]
  have h_mag_y :
      ((Ly * sq iy1) / 2 - (Ly * sq iy0) / 2) + dt * (Ry * sq iy_bar) =
        dt * (v_S * iy_bar - v_cell * iy_bar) := by
    have h1 :
        (Ly * sq iy1) / 2 - (Ly * sq iy0) / 2 =
          dt * (v_S * iy_bar - v_cell * iy_bar) - dt * (Ry * sq iy_bar) := by
      rw [midpoint_quadratic_diff Ly iy1 iy0, h_iy_mid, h_faraday_y,
          mul_assoc dt ((v_S - v_cell) - Ry * iy_bar) iy_bar,
          sub_mul, sub_mul, mul_assoc Ry iy_bar iy_bar, mul_sub]
      rfl
    rw [h1, sub_add_cancel]
  have h_elec :
      ((C_cell * sq vc1) / 2 - (C_cell * sq vc0) / 2) + dt * (G_diel * sq v_cell) =
        dt * (((v_cell * ix_bar - v_cell * ix_E_bar) +
               (v_cell * iy_bar - v_cell * iy_N_bar)) + v_cell * i_port) := by
    have h_curr_mul :
        (((ix_bar - ix_E_bar) + (iy_bar - iy_N_bar)) + i_port) * v_cell =
          ((v_cell * ix_bar - v_cell * ix_E_bar) +
           (v_cell * iy_bar - v_cell * iy_N_bar)) + v_cell * i_port := by
      rw [mul_comm _ v_cell, mul_add, mul_add, mul_sub, mul_sub]
    have h1 :
        (C_cell * sq vc1) / 2 - (C_cell * sq vc0) / 2 =
          dt * (((v_cell * ix_bar - v_cell * ix_E_bar) +
                 (v_cell * iy_bar - v_cell * iy_N_bar)) + v_cell * i_port) -
            dt * (G_diel * sq v_cell) := by
      rw [midpoint_quadratic_diff C_cell vc1 vc0, h_vc_mid, h_ampere,
          mul_assoc dt _ v_cell, sub_mul, h_curr_mul, mul_assoc G_diel v_cell v_cell, mul_sub]
      rfl
    rw [h1, sub_add_cancel]
  let dLx := (Lx * sq ix1) / 2 - (Lx * sq ix0) / 2
  let dLy := (Ly * sq iy1) / 2 - (Ly * sq iy0) / 2
  let dC  := (C_cell * sq vc1) / 2 - (C_cell * sq vc0) / 2
  let qx  := Rx * sq ix_bar
  let qy  := Ry * sq iy_bar
  let qg  := G_diel * sq v_cell
  have h_ediff : E_cell_1 - E_cell_0 = (dLx + dLy) + dC := by
    show (((Lx * sq ix1) / 2 + (Ly * sq iy1) / 2) + (C_cell * sq vc1) / 2) -
         (((Lx * sq ix0) / 2 + (Ly * sq iy0) / 2) + (C_cell * sq vc0) / 2) =
         (dLx + dLy) + dC
    calc (((Lx * sq ix1) / 2 + (Ly * sq iy1) / 2) + (C_cell * sq vc1) / 2) -
         (((Lx * sq ix0) / 2 + (Ly * sq iy0) / 2) + (C_cell * sq vc0) / 2)
      _ = (((Lx * sq ix1) / 2 + (Ly * sq iy1) / 2) -
           ((Lx * sq ix0) / 2 + (Ly * sq iy0) / 2)) + dC :=
          (sub_add_sub_comm _ _ _ _).symm
      _ = (dLx + dLy) + dC := by
          rw [← sub_add_sub_comm ((Lx * sq ix1) / 2) ((Lx * sq ix0) / 2)
                ((Ly * sq iy1) / 2) ((Ly * sq iy0) / 2)]
  have h_qsplit : dt * ((qx + qy) + qg) = (dt * qx + dt * qy) + dt * qg := by
    rw [mul_add, mul_add]
  calc (E_cell_1 - E_cell_0) + dt * ((qx + qy) + qg)
    _ = ((dLx + dLy) + dC) + ((dt * qx + dt * qy) + dt * qg) := by rw [h_ediff, h_qsplit]
    _ = ((dLx + dLy) + (dt * qx + dt * qy)) + (dC + dt * qg) :=
        add_add_add_comm (dLx + dLy) dC (dt * qx + dt * qy) (dt * qg)
    _ = ((dLx + dt * qx) + (dLy + dt * qy)) + (dC + dt * qg) := by
        rw [add_add_add_comm dLx dLy (dt * qx) (dt * qy)]
    _ = (dt * (v_W * ix_bar - v_cell * ix_bar) + dt * (v_S * iy_bar - v_cell * iy_bar)) +
        dt * (((v_cell * ix_bar - v_cell * ix_E_bar) +
               (v_cell * iy_bar - v_cell * iy_N_bar)) + v_cell * i_port) := by
        rw [h_mag_x, h_mag_y, h_elec]
    _ = dt * (((v_W * ix_bar - v_cell * ix_bar) + (v_S * iy_bar - v_cell * iy_bar)) +
              (((v_cell * ix_bar - v_cell * ix_E_bar) +
                (v_cell * iy_bar - v_cell * iy_N_bar)) + v_cell * i_port)) := by
        rw [← mul_add, ← mul_add]
    _ = dt * ((((v_W * ix_bar - v_cell * ix_bar) + (v_S * iy_bar - v_cell * iy_bar)) +
               ((v_cell * ix_bar - v_cell * ix_E_bar) +
                (v_cell * iy_bar - v_cell * iy_N_bar))) + v_cell * i_port) := by
        rw [← add_assoc
              ((v_W * ix_bar - v_cell * ix_bar) + (v_S * iy_bar - v_cell * iy_bar))
              ((v_cell * ix_bar - v_cell * ix_E_bar) + (v_cell * iy_bar - v_cell * iy_N_bar))
              (v_cell * i_port)]
    _ = dt * ((((v_W * ix_bar - v_cell * ix_bar) + (v_cell * ix_bar - v_cell * ix_E_bar)) +
               ((v_S * iy_bar - v_cell * iy_bar) + (v_cell * iy_bar - v_cell * iy_N_bar))) +
              v_cell * i_port) := by
        rw [add_add_add_comm
              (v_W * ix_bar - v_cell * ix_bar)
              (v_S * iy_bar - v_cell * iy_bar)
              (v_cell * ix_bar - v_cell * ix_E_bar)
              (v_cell * iy_bar - v_cell * iy_N_bar)]
    _ = dt * ((v_W * ix_bar - v_cell * ix_E_bar) + (v_S * iy_bar - v_cell * iy_N_bar) + v_cell * i_port) := by
        rw [sub_add_sub_cancel (v_W * ix_bar) (v_cell * ix_bar) (v_cell * ix_E_bar),
            sub_add_sub_cancel (v_S * iy_bar) (v_cell * iy_bar) (v_cell * iy_N_bar)]

/-- 1D inductive discrete divergence / finite-sum telescoping lemma:
    `∑_{k < N} (f k - f (k + 1)) = f 0 - f N`. -/
theorem yee2d_finSum_telescope : ∀ (N : Nat) (f : Nat → F),
    finSum N (fun k => f k.val - f (k.val + 1)) = f 0 - f N
  | 0, f => (sub_self (f 0)).symm
  | n + 1, f => by
    show finSum n (fun k => f (castSuccFin k).val - f ((castSuccFin k).val + 1)) +
           (f (lastFin n).val - f ((lastFin n).val + 1)) = f 0 - f (n + 1)
    have h_head :
        finSum n (fun k => f (castSuccFin k).val - f ((castSuccFin k).val + 1)) =
        finSum n (fun k => f k.val - f (k.val + 1)) := rfl
    rw [h_head, yee2d_finSum_telescope n f]
    exact sub_add_sub_cancel (f 0) (f n) (f (n + 1))

/-- Total electromagnetic wave energy stored across an `Nx × Ny` 2D Maxwell Yee plane
    (`r < Ny` rows South-to-North, `c < Nx` columns West-to-East). -/
def yee2dGridEnergy (Nx Ny : Nat) (Lx Ly C_cell ix iy vc : Nat → Nat → F) : F :=
  finSum Ny (fun r => finSum Nx (fun c =>
    yee2dCellEnergy (Lx r.val c.val) (Ly r.val c.val) (C_cell r.val c.val)
      (ix r.val c.val) (iy r.val c.val) (vc r.val c.val)))

/-- Total 2D conductive-sheet Ohmic + dielectric shunt Joule heat dissipated across an `Nx × Ny` Yee plane. -/
def yee2dGridHeat (Nx Ny : Nat) (dt : F)
    (Rx Ry G_diel ix_bar iy_bar v_cell : Nat → Nat → F) : F :=
  finSum Ny (fun r => finSum Nx (fun c =>
    dt * (Rx r.val c.val * sq (ix_bar r.val c.val) +
          Ry r.val c.val * sq (iy_bar r.val c.val) +
          G_diel r.val c.val * sq (v_cell r.val c.val))))

/-- Total net perimeter Poynting energy flux entering across the 4 outer edges of the `Nx × Ny` Yee plane:
    West (`c = 0`) minus East (`c = Nx`) summed over rows `r < Ny`, plus
    South (`r = 0`) minus North (`r = Ny`) summed over columns `c < Nx`. -/
def yee2dPerimeterFlux (Nx Ny : Nat) (dt : F)
    (v_EW i_EW v_NS i_NS : Nat → Nat → F) : F :=
  finSum Ny (fun r =>
    dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx)) +
  finSum Nx (fun c =>
    dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val))

/-- Total external circuit port work injected across all cells `(r, c)` of the `Nx × Ny` Yee plane. -/
def yee2dGridPortWork (Nx Ny : Nat) (dt : F) (v_cell i_port : Nat → Nat → F) : F :=
  finSum Ny (fun r => finSum Nx (fun c =>
    dt * (v_cell r.val c.val * i_port r.val c.val)))

/-- Total spatial electromagnetic wave energy absorbed / radiated across the 4 perimeter edges of an
    `Nx × Ny` Yee plane terminated into matched radiation conductances `(G_rad_W, G_rad_E, G_rad_S, G_rad_N)`. -/
def yee2dPerimeterRadLoss (Nx Ny : Nat) (dt : F)
    (G_rad_W G_rad_E G_rad_S G_rad_N : Nat → F)
    (v_EW v_NS : Nat → Nat → F) : F :=
  finSum Ny (fun r =>
    dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx))) +
  finSum Nx (fun c =>
    dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val)))

/-- **Theorem 22.3a (`yee2d_grid_poynting_balance`)**:
    Across an entire `Nx × Ny` 2D staggered Maxwell Yee plane (`r < Ny`, `c < Nx`) where adjacent cells
    share staggered East-West faces (`v_EW r (c + 1) = v_cell r c`, `i_EW r c = ix_bar r c`, so every
    interior face `(r, c + 1)` carries flux `v_cell r c * ix_bar r (c + 1)`) and staggered North-South
    faces (`v_NS (r + 1) c = v_cell r c`, `i_NS r c = iy_bar r c`, so every interior face `(r + 1, c)`
    carries flux `v_cell r c * iy_bar (r + 1) c`), **inductive row telescoping + Fubini column telescoping**
    cancels ALL interior 2D Poynting fluxes identically, leaving the exact 2D discrete Green-Stokes
    Poynting balance:
      `(E_plane_1 - E_plane_0) + Q_heat = Φ_perimeter + W_port`! -/
theorem yee2d_grid_poynting_balance
    (Nx Ny : Nat) (dt : F)
    (Lx Ly C_cell Rx Ry G_diel
     ix0 ix1 iy0 iy1 vc0 vc1
     ix_bar iy_bar v_cell
     v_EW i_EW v_NS i_NS i_port : Nat → Nat → F)
    (h_v_cell : ∀ r c : Nat, r < Ny → c < Nx → v_cell r c = (vc0 r c + vc1 r c) / (1 + 1))
    (h_ix_bar : ∀ r c : Nat, r < Ny → c < Nx → ix_bar r c = (ix0 r c + ix1 r c) / (1 + 1))
    (h_iy_bar : ∀ r c : Nat, r < Ny → c < Nx → iy_bar r c = (iy0 r c + iy1 r c) / (1 + 1))
    (h_faraday_x : ∀ r c : Nat, r < Ny → c < Nx →
      Lx r c * (ix1 r c - ix0 r c) = dt * (v_EW r c - v_cell r c - Rx r c * ix_bar r c))
    (h_faraday_y : ∀ r c : Nat, r < Ny → c < Nx →
      Ly r c * (iy1 r c - iy0 r c) = dt * (v_NS r c - v_cell r c - Ry r c * iy_bar r c))
    (h_ampere : ∀ r c : Nat, r < Ny → c < Nx →
      C_cell r c * (vc1 r c - vc0 r c) =
        dt * ((ix_bar r c - i_EW r (c + 1)) + (iy_bar r c - i_NS (r + 1) c) +
              i_port r c - G_diel r c * v_cell r c))
    (h_vEW_link : ∀ r c : Nat, r < Ny → c < Nx → v_EW r (c + 1) = v_cell r c)
    (h_iEW_link : ∀ r c : Nat, r < Ny → c < Nx → i_EW r c = ix_bar r c)
    (h_vNS_link : ∀ r c : Nat, r < Ny → c < Nx → v_NS (r + 1) c = v_cell r c)
    (h_iNS_link : ∀ r c : Nat, r < Ny → c < Nx → i_NS r c = iy_bar r c) :
    let E_plane_0 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix0 iy0 vc0
    let E_plane_1 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix1 iy1 vc1
    let Q_heat    := yee2dGridHeat Nx Ny dt Rx Ry G_diel ix_bar iy_bar v_cell
    let Phi_perim := yee2dPerimeterFlux Nx Ny dt v_EW i_EW v_NS i_NS
    let W_port    := yee2dGridPortWork Nx Ny dt v_cell i_port
    (E_plane_1 - E_plane_0) + Q_heat = Phi_perim + W_port := by
  intro E_plane_0 E_plane_1 Q_heat Phi_perim W_port
  let e0 := fun (r : Fin Ny) (c : Fin Nx) =>
    yee2dCellEnergy (Lx r.val c.val) (Ly r.val c.val) (C_cell r.val c.val)
      (ix0 r.val c.val) (iy0 r.val c.val) (vc0 r.val c.val)
  let e1 := fun (r : Fin Ny) (c : Fin Nx) =>
    yee2dCellEnergy (Lx r.val c.val) (Ly r.val c.val) (C_cell r.val c.val)
      (ix1 r.val c.val) (iy1 r.val c.val) (vc1 r.val c.val)
  let qh := fun (r : Fin Ny) (c : Fin Nx) =>
    dt * (Rx r.val c.val * sq (ix_bar r.val c.val) +
          Ry r.val c.val * sq (iy_bar r.val c.val) +
          G_diel r.val c.val * sq (v_cell r.val c.val))
  let fEW := fun (r : Fin Ny) (c : Fin Nx) =>
    dt * (v_EW r.val c.val * i_EW r.val c.val - v_EW r.val (c.val + 1) * i_EW r.val (c.val + 1))
  let fNS := fun (r : Fin Ny) (c : Fin Nx) =>
    dt * (v_NS r.val c.val * i_NS r.val c.val - v_NS (r.val + 1) c.val * i_NS (r.val + 1) c.val)
  let wp := fun (r : Fin Ny) (c : Fin Nx) =>
    dt * (v_cell r.val c.val * i_port r.val c.val)
  have h_cell_all :
      ∀ (r : Fin Ny) (c : Fin Nx),
        (e1 r c - e0 r c) + qh r c = (fEW r c + fNS r c) + wp r c := by
    intro r c
    have h_step :=
      yee2d_cell_poynting_step
        (Lx r.val c.val) (Ly r.val c.val) (C_cell r.val c.val)
        (Rx r.val c.val) (Ry r.val c.val) (G_diel r.val c.val) dt
        (ix0 r.val c.val) (ix1 r.val c.val)
        (iy0 r.val c.val) (iy1 r.val c.val)
        (vc0 r.val c.val) (vc1 r.val c.val)
        (ix_bar r.val c.val) (iy_bar r.val c.val) (v_cell r.val c.val)
        (v_EW r.val c.val) (v_NS r.val c.val)
        (i_EW r.val (c.val + 1)) (i_NS (r.val + 1) c.val) (i_port r.val c.val)
        (h_v_cell r.val c.val r.isLt c.isLt)
        (h_ix_bar r.val c.val r.isLt c.isLt)
        (h_iy_bar r.val c.val r.isLt c.isLt)
        (h_faraday_x r.val c.val r.isLt c.isLt)
        (h_faraday_y r.val c.val r.isLt c.isLt)
        (h_ampere r.val c.val r.isLt c.isLt)
    have h_rhs :
        dt * ((v_EW r.val c.val * ix_bar r.val c.val - v_cell r.val c.val * i_EW r.val (c.val + 1)) +
              (v_NS r.val c.val * iy_bar r.val c.val - v_cell r.val c.val * i_NS (r.val + 1) c.val) +
              v_cell r.val c.val * i_port r.val c.val) =
        (fEW r c + fNS r c) + wp r c := by
      show dt * ((v_EW r.val c.val * ix_bar r.val c.val - v_cell r.val c.val * i_EW r.val (c.val + 1)) +
                 (v_NS r.val c.val * iy_bar r.val c.val - v_cell r.val c.val * i_NS (r.val + 1) c.val) +
                 v_cell r.val c.val * i_port r.val c.val) =
           (dt * (v_EW r.val c.val * i_EW r.val c.val - v_EW r.val (c.val + 1) * i_EW r.val (c.val + 1)) +
            dt * (v_NS r.val c.val * i_NS r.val c.val - v_NS (r.val + 1) c.val * i_NS (r.val + 1) c.val)) +
           dt * (v_cell r.val c.val * i_port r.val c.val)
      rw [← h_iEW_link r.val c.val r.isLt c.isLt,
          ← h_iNS_link r.val c.val r.isLt c.isLt,
          mul_add, mul_add,
          h_vEW_link r.val c.val r.isLt c.isLt,
          h_vNS_link r.val c.val r.isLt c.isLt]
    exact h_step.trans h_rhs
  have h_lhs_sum :
      finSum Ny (fun r => finSum Nx (fun c => (e1 r c - e0 r c) + qh r c)) =
        (E_plane_1 - E_plane_0) + Q_heat := by
    calc finSum Ny (fun r => finSum Nx (fun c => (e1 r c - e0 r c) + qh r c))
      _ = finSum Ny (fun r => finSum Nx (fun c => e1 r c - e0 r c) + finSum Nx (fun c => qh r c)) :=
          finSum_congr (fun r => finSum_add Nx _ _)
      _ = finSum Ny (fun r => finSum Nx (fun c => e1 r c - e0 r c)) +
          finSum Ny (fun r => finSum Nx (fun c => qh r c)) := finSum_add Ny _ _
      _ = finSum Ny (fun r => finSum Nx (fun c => e1 r c) - finSum Nx (fun c => e0 r c)) + Q_heat := by
          rw [finSum_congr (fun r => finSum_sub Nx _ _)]
          rfl
      _ = (E_plane_1 - E_plane_0) + Q_heat := by
          rw [finSum_sub Ny _ _]
          rfl
  have h_ew_sum :
      finSum Ny (fun r => finSum Nx (fun c => fEW r c)) =
        finSum Ny (fun r => dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx)) := by
    apply finSum_congr
    intro r
    calc finSum Nx (fun c => dt * (v_EW r.val c.val * i_EW r.val c.val -
                                   v_EW r.val (c.val + 1) * i_EW r.val (c.val + 1)))
      _ = dt * finSum Nx (fun c => v_EW r.val c.val * i_EW r.val c.val -
                                   v_EW r.val (c.val + 1) * i_EW r.val (c.val + 1)) :=
          (mul_finSum Nx dt _).symm
      _ = dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx) := by
          rw [yee2d_finSum_telescope Nx (fun c => v_EW r.val c * i_EW r.val c)]
  have h_ns_sum :
      finSum Ny (fun r => finSum Nx (fun c => fNS r c)) =
        finSum Nx (fun c => dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val)) := by
    rw [finSum_comm Ny Nx fNS]
    apply finSum_congr
    intro c
    calc finSum Ny (fun r => dt * (v_NS r.val c.val * i_NS r.val c.val -
                                   v_NS (r.val + 1) c.val * i_NS (r.val + 1) c.val))
      _ = dt * finSum Ny (fun r => v_NS r.val c.val * i_NS r.val c.val -
                                   v_NS (r.val + 1) c.val * i_NS (r.val + 1) c.val) :=
          (mul_finSum Ny dt _).symm
      _ = dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val) := by
          rw [yee2d_finSum_telescope Ny (fun r => v_NS r c.val * i_NS r c.val)]
  have h_rhs_sum :
      finSum Ny (fun r => finSum Nx (fun c => (fEW r c + fNS r c) + wp r c)) =
        Phi_perim + W_port := by
    calc finSum Ny (fun r => finSum Nx (fun c => (fEW r c + fNS r c) + wp r c))
      _ = finSum Ny (fun r => finSum Nx (fun c => fEW r c + fNS r c) + finSum Nx (fun c => wp r c)) :=
          finSum_congr (fun r => finSum_add Nx _ _)
      _ = finSum Ny (fun r => finSum Nx (fun c => fEW r c + fNS r c)) + W_port :=
          finSum_add Ny _ _
      _ = finSum Ny (fun r => finSum Nx (fun c => fEW r c) + finSum Nx (fun c => fNS r c)) + W_port := by
          rw [finSum_congr (fun r => finSum_add Nx _ _)]
      _ = (finSum Ny (fun r => finSum Nx (fun c => fEW r c)) +
           finSum Ny (fun r => finSum Nx (fun c => fNS r c))) + W_port := by
          rw [finSum_add Ny _ _]
      _ = Phi_perim + W_port := by
          unfold Phi_perim yee2dPerimeterFlux
          rw [h_ew_sum, h_ns_sum]
  calc (E_plane_1 - E_plane_0) + Q_heat
    _ = finSum Ny (fun r => finSum Nx (fun c => (e1 r c - e0 r c) + qh r c)) := h_lhs_sum.symm
    _ = finSum Ny (fun r => finSum Nx (fun c => (fEW r c + fNS r c) + wp r c)) :=
        finSum_congr (fun r => finSum_congr (fun c => h_cell_all r c))
    _ = Phi_perim + W_port := h_rhs_sum

/-- **Theorem 22.3b (`yee2d_grid_radiation_poynting_balance`)**:
    When the 4 perimeter edges of the `Nx × Ny` 2D Yee plane terminate into passive radiation
    conductances `G_rad_W r ≥ 0`, `G_rad_E r ≥ 0`, `G_rad_S c ≥ 0`, `G_rad_N c ≥ 0` (`0 ≤ dt`):
    - `i_EW r 0 = -(G_rad_W r * v_EW r 0)` (outward West radiation `-i_EW r 0 = G_rad_W r * v_EW r 0`)
    - `i_EW r Nx = G_rad_E r * v_EW r Nx` (outward East radiation)
    - `i_NS 0 c = -(G_rad_S c * v_NS 0 c)` (outward South radiation `-i_NS 0 c = G_rad_S c * v_NS 0 c`)
    - `i_NS Ny c = G_rad_N c * v_NS Ny c` (outward North radiation),
    the perimeter Poynting flux equals `- Q_rad` where `0 ≤ Q_rad`, yielding exact radiation-damped
    2D Poynting balance:
      `(E_plane_1 - E_plane_0) + Q_heat = - Q_rad + W_port` and `0 ≤ Q_rad`! -/
theorem yee2d_grid_radiation_poynting_balance
    (Nx Ny : Nat) (dt : F)
    (Lx Ly C_cell Rx Ry G_diel
     ix0 ix1 iy0 iy1 vc0 vc1
     ix_bar iy_bar v_cell
     v_EW i_EW v_NS i_NS i_port : Nat → Nat → F)
    (G_rad_W G_rad_E G_rad_S G_rad_N : Nat → F)
    (h_dt : (0 : F) ≤ dt)
    (h_rad_EW_nn : ∀ r : Nat, r < Ny → (0 : F) ≤ G_rad_W r ∧ (0 : F) ≤ G_rad_E r)
    (h_rad_NS_nn : ∀ c : Nat, c < Nx → (0 : F) ≤ G_rad_S c ∧ (0 : F) ≤ G_rad_N c)
    (h_bc_W : ∀ r : Nat, r < Ny → i_EW r 0 = -(G_rad_W r * v_EW r 0))
    (h_bc_E : ∀ r : Nat, r < Ny → i_EW r Nx = G_rad_E r * v_EW r Nx)
    (h_bc_S : ∀ c : Nat, c < Nx → i_NS 0 c = -(G_rad_S c * v_NS 0 c))
    (h_bc_N : ∀ c : Nat, c < Nx → i_NS Ny c = G_rad_N c * v_NS Ny c)
    (h_v_cell : ∀ r c : Nat, r < Ny → c < Nx → v_cell r c = (vc0 r c + vc1 r c) / (1 + 1))
    (h_ix_bar : ∀ r c : Nat, r < Ny → c < Nx → ix_bar r c = (ix0 r c + ix1 r c) / (1 + 1))
    (h_iy_bar : ∀ r c : Nat, r < Ny → c < Nx → iy_bar r c = (iy0 r c + iy1 r c) / (1 + 1))
    (h_faraday_x : ∀ r c : Nat, r < Ny → c < Nx →
      Lx r c * (ix1 r c - ix0 r c) = dt * (v_EW r c - v_cell r c - Rx r c * ix_bar r c))
    (h_faraday_y : ∀ r c : Nat, r < Ny → c < Nx →
      Ly r c * (iy1 r c - iy0 r c) = dt * (v_NS r c - v_cell r c - Ry r c * iy_bar r c))
    (h_ampere : ∀ r c : Nat, r < Ny → c < Nx →
      C_cell r c * (vc1 r c - vc0 r c) =
        dt * ((ix_bar r c - i_EW r (c + 1)) + (iy_bar r c - i_NS (r + 1) c) +
              i_port r c - G_diel r c * v_cell r c))
    (h_vEW_link : ∀ r c : Nat, r < Ny → c < Nx → v_EW r (c + 1) = v_cell r c)
    (h_iEW_link : ∀ r c : Nat, r < Ny → c < Nx → i_EW r c = ix_bar r c)
    (h_vNS_link : ∀ r c : Nat, r < Ny → c < Nx → v_NS (r + 1) c = v_cell r c)
    (h_iNS_link : ∀ r c : Nat, r < Ny → c < Nx → i_NS r c = iy_bar r c) :
    let E_plane_0 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix0 iy0 vc0
    let E_plane_1 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix1 iy1 vc1
    let Q_heat    := yee2dGridHeat Nx Ny dt Rx Ry G_diel ix_bar iy_bar v_cell
    let Q_rad     := yee2dPerimeterRadLoss Nx Ny dt G_rad_W G_rad_E G_rad_S G_rad_N v_EW v_NS
    let W_port    := yee2dGridPortWork Nx Ny dt v_cell i_port
    yee2dPerimeterFlux Nx Ny dt v_EW i_EW v_NS i_NS = -Q_rad ∧
    (0 : F) ≤ Q_rad ∧
    (E_plane_1 - E_plane_0) + Q_heat = -Q_rad + W_port := by
  intro E_plane_0 E_plane_1 Q_heat Q_rad W_port
  have h_pair_neg : ∀ (g1 v1 g2 v2 : F),
      dt * (v1 * (-(g1 * v1)) - v2 * (g2 * v2)) = -(dt * (g1 * sq v1 + g2 * sq v2)) := by
    intro g1 v1 g2 v2
    have h1 : v1 * (-(g1 * v1)) = -(g1 * sq v1) := by
      unfold sq
      rw [mul_neg, mul_comm v1 (g1 * v1), mul_assoc g1 v1 v1]
    have h2 : v2 * (g2 * v2) = g2 * sq v2 := by
      unfold sq
      rw [mul_comm v2 (g2 * v2), mul_assoc g2 v2 v2]
    rw [h1, h2, sub_eq_add_neg, ← neg_add, mul_neg]
  have h_ew_rad :
      finSum Ny (fun r => dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx)) =
        -(finSum Ny (fun r =>
          dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx)))) := by
    calc finSum Ny (fun r => dt * (v_EW r.val 0 * i_EW r.val 0 - v_EW r.val Nx * i_EW r.val Nx))
      _ = finSum Ny (fun r =>
            -(dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx)))) := by
          apply finSum_congr
          intro r
          rw [h_bc_W r.val r.isLt, h_bc_E r.val r.isLt]
          exact h_pair_neg _ _ _ _
      _ = -(finSum Ny (fun r =>
            dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx)))) :=
          finSum_neg Ny _
  have h_ns_rad :
      finSum Nx (fun c => dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val)) =
        -(finSum Nx (fun c =>
          dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val)))) := by
    calc finSum Nx (fun c => dt * (v_NS 0 c.val * i_NS 0 c.val - v_NS Ny c.val * i_NS Ny c.val))
      _ = finSum Nx (fun c =>
            -(dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val)))) := by
          apply finSum_congr
          intro c
          rw [h_bc_S c.val c.isLt, h_bc_N c.val c.isLt]
          exact h_pair_neg _ _ _ _
      _ = -(finSum Nx (fun c =>
            dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val)))) :=
          finSum_neg Nx _
  have h_flux_eq : yee2dPerimeterFlux Nx Ny dt v_EW i_EW v_NS i_NS = -Q_rad := by
    unfold yee2dPerimeterFlux Q_rad yee2dPerimeterRadLoss
    rw [h_ew_rad, h_ns_rad, ← neg_add]
  have h_qrad_nn : (0 : F) ≤ Q_rad := by
    unfold Q_rad yee2dPerimeterRadLoss
    apply add_nonneg
    · apply finSum_nonneg Ny
      intro r
      have hr := h_rad_EW_nn r.val r.isLt
      exact mul_nonneg h_dt (add_nonneg
        (mul_nonneg hr.1 (sq_nonneg (v_EW r.val 0)))
        (mul_nonneg hr.2 (sq_nonneg (v_EW r.val Nx))))
    · apply finSum_nonneg Nx
      intro c
      have hc := h_rad_NS_nn c.val c.isLt
      exact mul_nonneg h_dt (add_nonneg
        (mul_nonneg hc.1 (sq_nonneg (v_NS 0 c.val)))
        (mul_nonneg hc.2 (sq_nonneg (v_NS Ny c.val))))
  have h_bal :=
    yee2d_grid_poynting_balance Nx Ny dt
      Lx Ly C_cell Rx Ry G_diel ix0 ix1 iy0 iy1 vc0 vc1
      ix_bar iy_bar v_cell v_EW i_EW v_NS i_NS i_port
      h_v_cell h_ix_bar h_iy_bar h_faraday_x h_faraday_y h_ampere
      h_vEW_link h_iEW_link h_vNS_link h_iNS_link
  have h_rad_bal : (E_plane_1 - E_plane_0) + Q_heat = -Q_rad + W_port := by
    show (E_plane_1 - E_plane_0) + Q_heat = -Q_rad + W_port
    rw [h_bal, h_flux_eq]
  exact ⟨h_flux_eq, h_qrad_nn, h_rad_bal⟩

/-- Strict positivity of 2D perimeter radiation damping (`0 < Q_rad`) whenever `0 < dt` and at least
    one boundary face (e.g., on the East radiation boundary at row `r0`) has `0 < G_rad_E r0` and a
    non-zero arriving wave voltage `v_EW r0 Nx ≠ 0`. -/
theorem yee2d_perimeter_radiation_strict_pos
    (Nx Ny : Nat) (dt : F)
    (G_rad_W G_rad_E G_rad_S G_rad_N : Nat → F)
    (v_EW v_NS : Nat → Nat → F)
    (r0 : Fin Ny)
    (h_dt : (0 : F) < dt)
    (h_rad_EW_nn : ∀ r : Nat, r < Ny → (0 : F) ≤ G_rad_W r ∧ (0 : F) ≤ G_rad_E r)
    (h_rad_NS_nn : ∀ c : Nat, c < Nx → (0 : F) ≤ G_rad_S c ∧ (0 : F) ≤ G_rad_N c)
    (h_gE_pos : (0 : F) < G_rad_E r0.val)
    (h_vE_ne : v_EW r0.val Nx ≠ 0) :
    (0 : F) < yee2dPerimeterRadLoss Nx Ny dt G_rad_W G_rad_E G_rad_S G_rad_N v_EW v_NS := by
  unfold yee2dPerimeterRadLoss
  have h_dt_nn : (0 : F) ≤ dt := le_of_lt h_dt
  have h_ew_pos :
      (0 : F) < finSum Ny (fun r =>
        dt * (G_rad_W r.val * sq (v_EW r.val 0) + G_rad_E r.val * sq (v_EW r.val Nx))) := by
    apply finSum_pos_of_pos_at Ny _ _ r0
    · have hr0 := h_rad_EW_nn r0.val r0.isLt
      have h_w_nn : (0 : F) ≤ G_rad_W r0.val * sq (v_EW r0.val 0) :=
        mul_nonneg hr0.1 (sq_nonneg (v_EW r0.val 0))
      have h_e_pos : (0 : F) < G_rad_E r0.val * sq (v_EW r0.val Nx) :=
        OrderedField.mul_pos h_gE_pos (sq_pos_of_ne_zero h_vE_ne)
      exact OrderedField.mul_pos h_dt (add_pos_of_nonneg_of_pos h_w_nn h_e_pos)
    · intro r
      have hr := h_rad_EW_nn r.val r.isLt
      exact mul_nonneg h_dt_nn (add_nonneg
        (mul_nonneg hr.1 (sq_nonneg (v_EW r.val 0)))
        (mul_nonneg hr.2 (sq_nonneg (v_EW r.val Nx))))
  have h_ns_nn :
      (0 : F) ≤ finSum Nx (fun c =>
        dt * (G_rad_S c.val * sq (v_NS 0 c.val) + G_rad_N c.val * sq (v_NS Ny c.val))) := by
    apply finSum_nonneg Nx
    intro c
    have hc := h_rad_NS_nn c.val c.isLt
    exact mul_nonneg h_dt_nn (add_nonneg
      (mul_nonneg hc.1 (sq_nonneg (v_NS 0 c.val)))
      (mul_nonneg hc.2 (sq_nonneg (v_NS Ny c.val))))
  exact add_pos_of_pos_of_nonneg h_ew_pos h_ns_nn

/-- Constructive 2D Kronecker delta collapse over an `Nx × Ny` grid (zero `Classical.choice`). -/
theorem yee2d_finSum2_ite_eq (Nx Ny : Nat) (r0 : Fin Ny) (c0 : Fin Nx)
    (g : Fin Ny → Fin Nx → F) :
    finSum Ny (fun r => finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0)) =
      g r0 c0 := by
  have h_row :
      ∀ r : Fin Ny,
        finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0) =
          if r0 = r then g r c0 else 0 := by
    intro r
    cases (inferInstance : Decidable (r0 = r)) with
    | isTrue hr =>
      rw [if_pos hr]
      have h_inner :
          finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0) =
          finSum Nx (fun c => if c0 = c then g r c else 0) := by
        apply finSum_congr
        intro c
        cases (inferInstance : Decidable (c0 = c)) with
        | isTrue hc => rw [if_pos ⟨hr, hc⟩, if_pos hc]
        | isFalse hc =>
          have hnot : ¬(r0 = r ∧ c0 = c) := fun h => hc h.2
          rw [if_neg hnot, if_neg hc]
      rw [h_inner]
      exact finSum_ite_eq Nx c0 (fun c => g r c)
    | isFalse hr =>
      rw [if_neg hr]
      have h_zero :
          finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0) =
          finSum Nx (fun _ => (0 : F)) := by
        apply finSum_congr
        intro c
        have hnot : ¬(r0 = r ∧ c0 = c) := fun h => hr h.1
        exact if_neg hnot
      rw [h_zero]
      exact finSum_zero Nx
  calc finSum Ny (fun r => finSum Nx (fun c => if r0 = r ∧ c0 = c then g r c else 0))
    _ = finSum Ny (fun r => if r0 = r then g r c0 else 0) := finSum_congr h_row
    _ = g r0 c0 := finSum_ite_eq Ny r0 (fun r => g r c0)

/-- Collapse of 2D grid port work when two external circuit ports at `(r1, c1)` and `(r2, c2)`
    inject currents `i_C1` and `i_C2` into the 2D parallel-plate Yee plane. -/
theorem yee2d_two_port_work_collapse
    (Nx Ny : Nat) (dt i_C1 i_C2 : F)
    (r1 r2 : Fin Ny) (c1 c2 : Fin Nx)
    (v_cell i_port : Nat → Nat → F)
    (h_port : ∀ (r : Fin Ny) (c : Fin Nx),
      i_port r.val c.val =
        (if r1 = r ∧ c1 = c then i_C1 else 0) +
        (if r2 = r ∧ c2 = c then i_C2 else 0)) :
    yee2dGridPortWork Nx Ny dt v_cell i_port =
      dt * (v_cell r1.val c1.val * i_C1) + dt * (v_cell r2.val c2.val * i_C2) := by
  unfold yee2dGridPortWork
  let f1 := fun (r : Fin Ny) (c : Fin Nx) =>
    if r1 = r ∧ c1 = c then dt * (v_cell r.val c.val * i_C1) else 0
  let f2 := fun (r : Fin Ny) (c : Fin Nx) =>
    if r2 = r ∧ c2 = c then dt * (v_cell r.val c.val * i_C2) else 0
  have h_split :
      ∀ (r : Fin Ny) (c : Fin Nx),
        dt * (v_cell r.val c.val * i_port r.val c.val) = f1 r c + f2 r c := by
    intro r c
    rw [h_port r c, mul_add (v_cell r.val c.val), mul_add dt,
        mul_ite_zero (r1 = r ∧ c1 = c) (v_cell r.val c.val) i_C1,
        mul_ite_zero (r1 = r ∧ c1 = c) dt (v_cell r.val c.val * i_C1),
        mul_ite_zero (r2 = r ∧ c2 = c) (v_cell r.val c.val) i_C2,
        mul_ite_zero (r2 = r ∧ c2 = c) dt (v_cell r.val c.val * i_C2)]
  calc finSum Ny (fun r => finSum Nx (fun c => dt * (v_cell r.val c.val * i_port r.val c.val)))
    _ = finSum Ny (fun r => finSum Nx (fun c => f1 r c + f2 r c)) :=
        finSum_congr (fun r => finSum_congr (fun c => h_split r c))
    _ = finSum Ny (fun r => finSum Nx (fun c => f1 r c) + finSum Nx (fun c => f2 r c)) :=
        finSum_congr (fun r => finSum_add Nx _ _)
    _ = finSum Ny (fun r => finSum Nx (fun c => f1 r c)) +
        finSum Ny (fun r => finSum Nx (fun c => f2 r c)) := finSum_add Ny _ _
    _ = dt * (v_cell r1.val c1.val * i_C1) + dt * (v_cell r2.val c2.val * i_C2) := by
        rw [yee2d_finSum2_ite_eq Nx Ny r1 c1 (fun r c => dt * (v_cell r.val c.val * i_C1)),
            yee2d_finSum2_ite_eq Nx Ny r2 c2 (fun r c => dt * (v_cell r.val c.val * i_C2))]

/-- **Theorem 22.4 (`yee2d_radiation_damped_two_cap_accounting`)**:
    When two lumped capacitors `0 < C1` and `0 < C2` at arbitrary plane ports `(r1, c1)` and `(r2, c2)`
    are coupled strictly through a **lossless** (`Rx = 0, Ry = 0, G_diel = 0`) `Nx × Ny` 2D Maxwell Yee
    parallel-plate plane terminated at its perimeter by non-negative radiation conductances
    `G_rad_W, G_rad_E, G_rad_S, G_rad_N ≥ 0` (`0 ≤ dt`), exact total electromagnetic energy conservation
    and radiation damping emerge with ZERO Ohmic metal resistance:
    - `(E_C1_1 + E_C2_1 + E_plane_1) + Q_rad = E_C1_0 + E_C2_0 + E_plane_0`
    - `0 ≤ Q_rad`
    - `E_C1_1 + E_C2_1 + E_plane_1 ≤ E_C1_0 + E_C2_0 + E_plane_0`
    - `0 ≤ E_C1_1` and `0 ≤ E_C2_1`,
    resolving the `R = 0` two-capacitor paradox in 2D via spatial electromagnetic radiation! -/
theorem yee2d_radiation_damped_two_cap_accounting
    (Nx Ny : Nat) (dt C1 C2 vC1_0 vC1_1 vC2_0 vC2_1 vC1_bar vC2_bar i_C1 i_C2 : F)
    (r1 r2 : Fin Ny) (c1 c2 : Fin Nx)
    (Lx Ly C_cell Rx Ry G_diel
     ix0 ix1 iy0 iy1 vc0 vc1
     ix_bar iy_bar v_cell
     v_EW i_EW v_NS i_NS i_port : Nat → Nat → F)
    (G_rad_W G_rad_E G_rad_S G_rad_N : Nat → F)
    (h_C1 : (0 : F) < C1)
    (h_C2 : (0 : F) < C2)
    (h_dt : (0 : F) ≤ dt)
    (h_lossless : ∀ r c : Nat, Rx r c = 0 ∧ Ry r c = 0 ∧ G_diel r c = 0)
    (h_rad_EW_nn : ∀ r : Nat, r < Ny → (0 : F) ≤ G_rad_W r ∧ (0 : F) ≤ G_rad_E r)
    (h_rad_NS_nn : ∀ c : Nat, c < Nx → (0 : F) ≤ G_rad_S c ∧ (0 : F) ≤ G_rad_N c)
    (h_bc_W : ∀ r : Nat, r < Ny → i_EW r 0 = -(G_rad_W r * v_EW r 0))
    (h_bc_E : ∀ r : Nat, r < Ny → i_EW r Nx = G_rad_E r * v_EW r Nx)
    (h_bc_S : ∀ c : Nat, c < Nx → i_NS 0 c = -(G_rad_S c * v_NS 0 c))
    (h_bc_N : ∀ c : Nat, c < Nx → i_NS Ny c = G_rad_N c * v_NS Ny c)
    (h_v_cell : ∀ r c : Nat, r < Ny → c < Nx → v_cell r c = (vc0 r c + vc1 r c) / (1 + 1))
    (h_ix_bar : ∀ r c : Nat, r < Ny → c < Nx → ix_bar r c = (ix0 r c + ix1 r c) / (1 + 1))
    (h_iy_bar : ∀ r c : Nat, r < Ny → c < Nx → iy_bar r c = (iy0 r c + iy1 r c) / (1 + 1))
    (h_faraday_x : ∀ r c : Nat, r < Ny → c < Nx →
      Lx r c * (ix1 r c - ix0 r c) = dt * (v_EW r c - v_cell r c - Rx r c * ix_bar r c))
    (h_faraday_y : ∀ r c : Nat, r < Ny → c < Nx →
      Ly r c * (iy1 r c - iy0 r c) = dt * (v_NS r c - v_cell r c - Ry r c * iy_bar r c))
    (h_ampere : ∀ r c : Nat, r < Ny → c < Nx →
      C_cell r c * (vc1 r c - vc0 r c) =
        dt * ((ix_bar r c - i_EW r (c + 1)) + (iy_bar r c - i_NS (r + 1) c) +
              i_port r c - G_diel r c * v_cell r c))
    (h_vEW_link : ∀ r c : Nat, r < Ny → c < Nx → v_EW r (c + 1) = v_cell r c)
    (h_iEW_link : ∀ r c : Nat, r < Ny → c < Nx → i_EW r c = ix_bar r c)
    (h_vNS_link : ∀ r c : Nat, r < Ny → c < Nx → v_NS (r + 1) c = v_cell r c)
    (h_iNS_link : ∀ r c : Nat, r < Ny → c < Nx → i_NS r c = iy_bar r c)
    (h_port : ∀ (r : Fin Ny) (c : Fin Nx),
      i_port r.val c.val =
        (if r1 = r ∧ c1 = c then i_C1 else 0) +
        (if r2 = r ∧ c2 = c then i_C2 else 0))
    (h_cap1 : C1 * (vC1_1 - vC1_0) = -(dt * i_C1))
    (h_mid1 : vC1_bar = (vC1_0 + vC1_1) / (1 + 1))
    (h_via1 : v_cell r1.val c1.val = vC1_bar)
    (h_cap2 : C2 * (vC2_1 - vC2_0) = -(dt * i_C2))
    (h_mid2 : vC2_bar = (vC2_0 + vC2_1) / (1 + 1))
    (h_via2 : v_cell r2.val c2.val = vC2_bar) :
    let E_C1_0    := (C1 * sq vC1_0) / 2
    let E_C1_1    := (C1 * sq vC1_1) / 2
    let E_C2_0    := (C2 * sq vC2_0) / 2
    let E_C2_1    := (C2 * sq vC2_1) / 2
    let E_plane_0 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix0 iy0 vc0
    let E_plane_1 := yee2dGridEnergy Nx Ny Lx Ly C_cell ix1 iy1 vc1
    let Q_rad     := yee2dPerimeterRadLoss Nx Ny dt G_rad_W G_rad_E G_rad_S G_rad_N v_EW v_NS
    (E_C1_1 + E_C2_1 + E_plane_1) + Q_rad = E_C1_0 + E_C2_0 + E_plane_0 ∧
    (0 : F) ≤ Q_rad ∧
    E_C1_1 + E_C2_1 + E_plane_1 ≤ E_C1_0 + E_C2_0 + E_plane_0 ∧
    (0 : F) ≤ E_C1_1 ∧
    (0 : F) ≤ E_C2_1 := by
  intro E_C1_0 E_C1_1 E_C2_0 E_C2_1 E_plane_0 E_plane_1 Q_rad
  have h_rad_poynting :=
    yee2d_grid_radiation_poynting_balance Nx Ny dt
      Lx Ly C_cell Rx Ry G_diel ix0 ix1 iy0 iy1 vc0 vc1
      ix_bar iy_bar v_cell v_EW i_EW v_NS i_NS i_port
      G_rad_W G_rad_E G_rad_S G_rad_N
      h_dt h_rad_EW_nn h_rad_NS_nn h_bc_W h_bc_E h_bc_S h_bc_N
      h_v_cell h_ix_bar h_iy_bar h_faraday_x h_faraday_y h_ampere
      h_vEW_link h_iEW_link h_vNS_link h_iNS_link
  have h_qrad_nn : (0 : F) ≤ Q_rad := h_rad_poynting.2.1
  have h_heat_zero : yee2dGridHeat Nx Ny dt Rx Ry G_diel ix_bar iy_bar v_cell = 0 := by
    unfold yee2dGridHeat
    calc finSum Ny (fun r => finSum Nx (fun c =>
           dt * (Rx r.val c.val * sq (ix_bar r.val c.val) +
                 Ry r.val c.val * sq (iy_bar r.val c.val) +
                 G_diel r.val c.val * sq (v_cell r.val c.val))))
      _ = finSum Ny (fun _ => (0 : F)) := by
          apply finSum_congr
          intro r
          calc finSum Nx (fun c =>
                 dt * (Rx r.val c.val * sq (ix_bar r.val c.val) +
                       Ry r.val c.val * sq (iy_bar r.val c.val) +
                       G_diel r.val c.val * sq (v_cell r.val c.val)))
            _ = finSum Nx (fun _ => (0 : F)) := by
                apply finSum_congr
                intro c
                have hl := h_lossless r.val c.val
                rw [hl.1, hl.2.1, hl.2.2, zero_mul, zero_mul, zero_mul, add_zero, add_zero, mul_zero]
            _ = 0 := finSum_zero Nx
      _ = 0 := finSum_zero Ny
  have h_wport :
      yee2dGridPortWork Nx Ny dt v_cell i_port =
        dt * (vC1_bar * i_C1) + dt * (vC2_bar * i_C2) := by
    rw [yee2d_two_port_work_collapse Nx Ny dt i_C1 i_C2 r1 r2 c1 c2 v_cell i_port h_port,
        h_via1, h_via2]
  have h_plane_step :
      E_plane_1 - E_plane_0 = (-Q_rad) + (dt * (vC1_bar * i_C1) + dt * (vC2_bar * i_C2)) := by
    have hb : (E_plane_1 - E_plane_0) + yee2dGridHeat Nx Ny dt Rx Ry G_diel ix_bar iy_bar v_cell =
                (-Q_rad) + yee2dGridPortWork Nx Ny dt v_cell i_port := h_rad_poynting.2.2
    rw [h_heat_zero, add_zero, h_wport] at hb
    exact hb
  have h_c1_mid : (vC1_1 + vC1_0) / 2 = vC1_bar := by
    show (vC1_1 + vC1_0) / (1 + 1) = vC1_bar
    rw [add_comm vC1_1 vC1_0]
    exact h_mid1.symm
  have h_c2_mid : (vC2_1 + vC2_0) / 2 = vC2_bar := by
    show (vC2_1 + vC2_0) / (1 + 1) = vC2_bar
    rw [add_comm vC2_1 vC2_0]
    exact h_mid2.symm
  have h_c1_diff : E_C1_1 - E_C1_0 = -(dt * (vC1_bar * i_C1)) := by
    show (C1 * sq vC1_1) / 2 - (C1 * sq vC1_0) / 2 = -(dt * (vC1_bar * i_C1))
    rw [midpoint_quadratic_diff C1 vC1_1 vC1_0, h_c1_mid, h_cap1,
        neg_mul (dt * i_C1) vC1_bar, mul_assoc dt i_C1 vC1_bar, mul_comm i_C1 vC1_bar]
  have h_c2_diff : E_C2_1 - E_C2_0 = -(dt * (vC2_bar * i_C2)) := by
    show (C2 * sq vC2_1) / 2 - (C2 * sq vC2_0) / 2 = -(dt * (vC2_bar * i_C2))
    rw [midpoint_quadratic_diff C2 vC2_1 vC2_0, h_c2_mid, h_cap2,
        neg_mul (dt * i_C2) vC2_bar, mul_assoc dt i_C2 vC2_bar, mul_comm i_C2 vC2_bar]
  let P1 := dt * (vC1_bar * i_C1)
  let P2 := dt * (vC2_bar * i_C2)
  have h_tot_diff :
      (E_C1_1 + E_C2_1 + E_plane_1) - (E_C1_0 + E_C2_0 + E_plane_0) = -Q_rad := by
    calc (E_C1_1 + E_C2_1 + E_plane_1) - (E_C1_0 + E_C2_0 + E_plane_0)
      _ = ((E_C1_1 + E_C2_1) - (E_C1_0 + E_C2_0)) + (E_plane_1 - E_plane_0) :=
          (sub_add_sub_comm (E_C1_1 + E_C2_1) (E_C1_0 + E_C2_0) E_plane_1 E_plane_0).symm
      _ = ((E_C1_1 - E_C1_0) + (E_C2_1 - E_C2_0)) + (E_plane_1 - E_plane_0) := by
          rw [← sub_add_sub_comm E_C1_1 E_C1_0 E_C2_1 E_C2_0]
      _ = ((-P1) + (-P2)) + ((-Q_rad) + (P1 + P2)) := by
          rw [h_c1_diff, h_c2_diff, h_plane_step]
      _ = (-(P1 + P2)) + ((P1 + P2) + (-Q_rad)) := by
          rw [← neg_add P1 P2, add_comm (-Q_rad) (P1 + P2)]
      _ = ((-(P1 + P2)) + (P1 + P2)) + (-Q_rad) :=
          (add_assoc (-(P1 + P2)) (P1 + P2) (-Q_rad)).symm
      _ = -Q_rad := by rw [neg_add_cancel (P1 + P2), zero_add]
  have h_cons : (E_C1_1 + E_C2_1 + E_plane_1) + Q_rad = E_C1_0 + E_C2_0 + E_plane_0 := by
    apply add_right_cancel (c := -(E_C1_0 + E_C2_0 + E_plane_0))
    calc ((E_C1_1 + E_C2_1 + E_plane_1) + Q_rad) + (-(E_C1_0 + E_C2_0 + E_plane_0))
      _ = ((E_C1_1 + E_C2_1 + E_plane_1) + (-(E_C1_0 + E_C2_0 + E_plane_0))) + Q_rad := by
          rw [add_assoc (E_C1_1 + E_C2_1 + E_plane_1) Q_rad _,
              add_comm Q_rad _,
              ← add_assoc (E_C1_1 + E_C2_1 + E_plane_1) _ Q_rad]
      _ = ((E_C1_1 + E_C2_1 + E_plane_1) - (E_C1_0 + E_C2_0 + E_plane_0)) + Q_rad := by
          rw [← sub_eq_add_neg]
      _ = (-Q_rad) + Q_rad := by rw [h_tot_diff]
      _ = 0 := neg_add_cancel Q_rad
      _ = (E_C1_0 + E_C2_0 + E_plane_0) + (-(E_C1_0 + E_C2_0 + E_plane_0)) :=
          (add_neg_cancel _).symm
  have h_decay : E_C1_1 + E_C2_1 + E_plane_1 ≤ E_C1_0 + E_C2_0 + E_plane_0 := by
    apply (hyst_sub_nonneg_iff (a := E_C1_1 + E_C2_1 + E_plane_1)
                                (b := E_C1_0 + E_C2_0 + E_plane_0)).mp
    have h_diff_rev :
        (E_C1_0 + E_C2_0 + E_plane_0) - (E_C1_1 + E_C2_1 + E_plane_1) = Q_rad := by
      rw [← neg_sub (E_C1_1 + E_C2_1 + E_plane_1) (E_C1_0 + E_C2_0 + E_plane_0),
          h_tot_diff, neg_neg]
    rw [h_diff_rev]
    exact h_qrad_nn
  have h_inv2_nn : (0 : F) ≤ inv 2 := le_of_lt (inv_pos two_pos)
  have h_ec1_nn : (0 : F) ≤ E_C1_1 := by
    show (0 : F) ≤ (C1 * sq vC1_1) / 2
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt h_C1) (sq_nonneg vC1_1)) h_inv2_nn
  have h_ec2_nn : (0 : F) ≤ E_C2_1 := by
    show (0 : F) ≤ (C2 * sq vC2_1) / 2
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt h_C2) (sq_nonneg vC2_1)) h_inv2_nn
  exact ⟨h_cons, h_qrad_nn, h_decay, h_ec1_nn, h_ec2_nn⟩

end TwoDimMaxwellYeePlaneModule

/-! ## Module 23: Complete Electro-Thermo-Magnetic & 2D Radiative Network Conservation, Passive Decay, & Network Clausius Second Law -/

section CompleteElectroThermoMagneticNetworkModule

variable {F : Type u} [OrderedField F]



/-- Concrete Matthiessen metallic positive-temperature-coefficient (PTC) thermo-resistance
    `R_ptc = R_0 * (1 + alpha_ptc * dT_pos)` (`0 < R_0`, `0 ≤ alpha_ptc`, `0 ≤ dT_pos`). -/
def cetmThermoResPTC (R_0 alpha_ptc dT_pos : F) : F :=
  R_0 * (1 + alpha_ptc * dT_pos)

/-- Strict positivity `0 < R_ptc` of Matthiessen PTC thermo-resistance. -/
theorem cetm_thermo_res_ptc_pos {R_0 alpha_ptc dT_pos : F}
    (hR0 : (0 : F) < R_0) (hAlpha : (0 : F) ≤ alpha_ptc) (hdT : (0 : F) ≤ dT_pos) :
    (0 : F) < cetmThermoResPTC R_0 alpha_ptc dT_pos := by
  unfold cetmThermoResPTC
  exact OrderedField.mul_pos hR0
    (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (mul_nonneg hAlpha hdT))

/-- Concrete rational semiconductor negative-temperature-coefficient (NTC) thermo-resistance
    `R_ntc = R_0 / (1 + beta_ntc * dT_pos)` (`0 < R_0`, `0 ≤ beta_ntc`, `0 ≤ dT_pos`). -/
def cetmThermoResNTC (R_0 beta_ntc dT_pos : F) : F :=
  R_0 / (1 + beta_ntc * dT_pos)

/-- Strict positivity `0 < R_ntc` of rational NTC thermo-resistance. -/
theorem cetm_thermo_res_ntc_pos {R_0 beta_ntc dT_pos : F}
    (hR0 : (0 : F) < R_0) (hBeta : (0 : F) ≤ beta_ntc) (hdT : (0 : F) ≤ dT_pos) :
    (0 : F) < cetmThermoResNTC R_0 beta_ntc dT_pos := by
  unfold cetmThermoResNTC
  exact div_pos hR0
    (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (mul_nonneg hBeta hdT))

/-- Exact Curie magnetothermal midpoint inductor work decomposition (`Phi_L(i, T) = L(T) * i`,
    `U_L(i, T) = (L(T) * i^2) / 2`):
    `((i1 + i0) / 2) * (L1 * i1 - L0 * i0) = ((L1 * i1^2) / 2 - (L0 * i0^2) / 2) + ((L1 - L0) * (i0 * i1)) / 2`,
    isolating the exact reversible magnetocaloric exchange work `q_mc = ((L(T1) - L(T0)) * (i0 * i1)) / 2`
    exchanged between the ferromagnetic spin lattice and local thermal node `e`! -/
theorem _root_.AxiomaticCircuits.emergent_moving_cap_coenergy_work_split (L0 L1 i0 i1 : F) :
    ((i1 + i0) / 2) * (L1 * i1 - L0 * i0) =
      ((L1 * sq i1) / 2 - (L0 * sq i0) / 2) + ((L1 - L0) * (i0 * i1)) / 2 := by
  apply eq_of_mul_right_cancel two_ne_zero
  have h_lhs :
      (((i1 + i0) / 2) * (L1 * i1 - L0 * i0)) * 2 =
        (L1 * sq i1 + L1 * (i0 * i1)) - (L0 * (i0 * i1) + L0 * sq i0) := by
    unfold sq
    calc (((i1 + i0) / 2) * (L1 * i1 - L0 * i0)) * 2
      _ = (((i1 + i0) / 2) * 2) * (L1 * i1 - L0 * i0) := by
          rw [mul_assoc ((i1 + i0) / 2) (L1 * i1 - L0 * i0) 2,
              mul_comm (L1 * i1 - L0 * i0) 2,
              ← mul_assoc ((i1 + i0) / 2) 2 (L1 * i1 - L0 * i0)]
      _ = (i1 + i0) * (L1 * i1 - L0 * i0) := by
          rw [div_mul_cancel (i1 + i0) two_ne_zero]
      _ = (i1 * (L1 * i1) - i1 * (L0 * i0)) + (i0 * (L1 * i1) - i0 * (L0 * i0)) := by
          rw [add_mul, mul_sub, mul_sub]
      _ = (L1 * (i1 * i1) - L0 * (i0 * i1)) + (L1 * (i0 * i1) - L0 * (i0 * i0)) := by
          have t1 : i1 * (L1 * i1) = L1 * (i1 * i1) := by
            rw [← mul_assoc, mul_comm i1 L1, mul_assoc]
          have t2 : i1 * (L0 * i0) = L0 * (i0 * i1) := by
            rw [← mul_assoc, mul_comm i1 L0, mul_assoc, mul_comm i1 i0]
          have t3 : i0 * (L1 * i1) = L1 * (i0 * i1) := by
            rw [← mul_assoc, mul_comm i0 L1, mul_assoc]
          have t4 : i0 * (L0 * i0) = L0 * (i0 * i0) := by
            rw [← mul_assoc, mul_comm i0 L0, mul_assoc]
          rw [t1, t2, t3, t4]
      _ = (L1 * (i1 * i1) + L1 * (i0 * i1)) - (L0 * (i0 * i1) + L0 * (i0 * i0)) :=
          sub_add_sub_comm _ _ _ _
  have h_rhs :
      (((L1 * sq i1) / 2 - (L0 * sq i0) / 2) + ((L1 - L0) * (i0 * i1)) / 2) * 2 =
        (L1 * sq i1 + L1 * (i0 * i1)) - (L0 * (i0 * i1) + L0 * sq i0) := by
    calc (((L1 * sq i1) / 2 - (L0 * sq i0) / 2) + ((L1 - L0) * (i0 * i1)) / 2) * 2
      _ = (((L1 * sq i1) / 2) * 2 - ((L0 * sq i0) / 2) * 2) +
          (((L1 - L0) * (i0 * i1)) / 2) * 2 := by
          rw [add_mul, sub_mul]
      _ = (L1 * sq i1 - L0 * sq i0) + (L1 * (i0 * i1) - L0 * (i0 * i1)) := by
          rw [div_mul_cancel _ two_ne_zero,
              div_mul_cancel _ two_ne_zero,
              div_mul_cancel _ two_ne_zero,
              sub_mul]
      _ = (L1 * sq i1 + L1 * (i0 * i1)) - (L0 * sq i0 + L0 * (i0 * i1)) :=
          sub_add_sub_comm _ _ _ _
      _ = (L1 * sq i1 + L1 * (i0 * i1)) - (L0 * (i0 * i1) + L0 * sq i0) := by
          rw [add_comm (L0 * sq i0) (L0 * (i0 * i1))]
  exact h_lhs.trans h_rhs.symm

theorem cetm_curie_inductor_work_identity (L0 L1 i0 i1 : F) :
    ((i1 + i0) / 2) * (L1 * i1 - L0 * i0) =
      ((L1 * sq i1) / 2 - (L0 * sq i0) / 2) + ((L1 - L0) * (i0 * i1)) / 2 ∧
    (L1 = L0 → (L1 * sq i1) / 2 - (L0 * sq i0) / 2 = (L0 * (sq i1 - sq i0)) / 2) := by
  refine ⟨_root_.AxiomaticCircuits.emergent_moving_cap_coenergy_work_split L0 L1 i0 i1, ?_⟩
  intro hL
  rw [hL, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← mul_sub]

/-- Discrete 2D Maxwell-Yee Silver-Müller absorbing perimeter radiated wave energy
    `Q_rad2d = dt * ∑_p G_rad(p) * v_perim(p)^2` across `N_perim` boundary facets. -/
def cetmYee2DPerimeterRad {N_perim : Nat}
    (dt : F) (G_rad v_perim : Fin N_perim → F) : F :=
  dt * finSum N_perim (fun p => G_rad p * sq (v_perim p))

/-- Outgoing 2D Maxwell-Yee perimeter radiated wave energy is unconditionally non-negative. -/
theorem cetm_yee2d_perimeter_rad_nonneg {N_perim : Nat}
    {dt : F} {G_rad : Fin N_perim → F} (v_perim : Fin N_perim → F)
    (hdt : (0 : F) ≤ dt) (hG : ∀ p : Fin N_perim, (0 : F) ≤ G_rad p) :
    (0 : F) ≤ cetmYee2DPerimeterRad dt G_rad v_perim :=
  mul_nonneg hdt (finSum_nonneg N_perim _ (fun p => mul_nonneg (hG p) (sq_nonneg (v_perim p))))

/-- **Theorem 23.0 (`cetm_mosfet_three_pin_fubini_projection`)**:
    First-principles 3-pin cochain projection for `M` 3-terminal MOSFETs with arbitrary gate,
    drain, and source vertex pins `gatePin, drainPin, srcPin : Fin M → Fin V` and insulated-oxide
    terminal currents `(I_G = 0, I_D = iDS_bar m, I_S = -iDS_bar m)`:
    Proved purely by double-sum Fubini commutation (`finSum_comm`) and Kronecker delta collapse
    (`finSum_ite_eq`), reducing 3-pin nodal power identically to `∑_m (vD_m - vS_m) * iDS_m`! -/
theorem cetm_mosfet_three_pin_fubini_projection {V M : Nat}
    (phi_bar : Fin V → F)
    (gatePin drainPin srcPin : Fin M → Fin V)
    (iDS_bar : Fin M → F)
    (iMos_pin : Fin V → F)
    (h_pin : ∀ v : Fin V,
      iMos_pin v = finSum M (fun m =>
        ((if v = gatePin m then mosfetIG else 0) +
         (if v = drainPin m then iDS_bar m else 0)) +
        (if v = srcPin m then -(iDS_bar m) else 0))) :
    finSum V (fun v => phi_bar v * iMos_pin v) =
      finSum M (fun m => (phi_bar (drainPin m) - phi_bar (srcPin m)) * iDS_bar m) := by
  have h_flip : ∀ (v v0 : Fin V) (x : F),
      phi_bar v * (if v = v0 then x else 0) =
        if v0 = v then phi_bar v * x else 0 := by
    intro v v0 x
    rw [mul_ite_zero]
    cases (inferInstance : Decidable (v0 = v)) with
    | isTrue h => rw [if_pos h.symm, if_pos h]
    | isFalse h =>
      have hne : v ≠ v0 := fun heq => h heq.symm
      rw [if_neg hne, if_neg h]
  calc finSum V (fun v => phi_bar v * iMos_pin v)
    _ = finSum V (fun v => finSum M (fun m =>
          ((if gatePin m = v then phi_bar v * mosfetIG else 0) +
           (if drainPin m = v then phi_bar v * iDS_bar m else 0)) +
          (if srcPin m = v then phi_bar v * (-(iDS_bar m)) else 0))) := by
        apply finSum_congr
        intro v
        rw [h_pin v, mul_finSum M (phi_bar v)]
        apply finSum_congr
        intro m
        rw [mul_add, mul_add,
            h_flip v (gatePin m) mosfetIG,
            h_flip v (drainPin m) (iDS_bar m),
            h_flip v (srcPin m) (-(iDS_bar m))]
    _ = finSum M (fun m => finSum V (fun v =>
          ((if gatePin m = v then phi_bar v * mosfetIG else 0) +
           (if drainPin m = v then phi_bar v * iDS_bar m else 0)) +
          (if srcPin m = v then phi_bar v * (-(iDS_bar m)) else 0))) :=
        finSum_comm V M _
    _ = finSum M (fun m => (phi_bar (drainPin m) - phi_bar (srcPin m)) * iDS_bar m) := by
        apply finSum_congr
        intro m
        rw [finSum_add, finSum_add,
            finSum_ite_eq V (gatePin m) (fun v => phi_bar v * mosfetIG),
            finSum_ite_eq V (drainPin m) (fun v => phi_bar v * iDS_bar m),
            finSum_ite_eq V (srcPin m) (fun v => phi_bar v * (-(iDS_bar m)))]
        unfold mosfetIG
        rw [mul_zero, zero_add, mul_neg, ← sub_eq_add_neg, ← sub_mul]

/-- Exact Fubini aggregation of edge-localized 3-terminal MOSFET channel heat across `CircuitGraph V E`. -/
theorem cetm_mosfet_edge_diss_sum {E M : Nat}
    (dt : F) (dsEdge : Fin M → Fin E) (vDS_bar iDS_bar : Fin M → F) :
    finSum E (fun e => dt * finSum M (fun m =>
      if e = dsEdge m then vDS_bar m * iDS_bar m else 0)) =
    dt * finSum M (fun m => vDS_bar m * iDS_bar m) := by
  rw [← mul_finSum E dt]
  have h_inner :
      finSum E (fun e => finSum M (fun m =>
        if e = dsEdge m then vDS_bar m * iDS_bar m else 0)) =
      finSum M (fun m => vDS_bar m * iDS_bar m) := by
    calc finSum E (fun e => finSum M (fun m =>
            if e = dsEdge m then vDS_bar m * iDS_bar m else 0))
      _ = finSum E (fun e => finSum M (fun m =>
            if dsEdge m = e then vDS_bar m * iDS_bar m else 0)) := by
          apply finSum_congr
          intro e
          apply finSum_congr
          intro m
          cases (inferInstance : Decidable (dsEdge m = e)) with
          | isTrue h => rw [if_pos h.symm, if_pos h]
          | isFalse h =>
            have hne : e ≠ dsEdge m := fun heq => h heq.symm
            rw [if_neg hne, if_neg h]
      _ = finSum M (fun m => finSum E (fun e =>
            if dsEdge m = e then vDS_bar m * iDS_bar m else 0)) :=
          finSum_comm E M _
      _ = finSum M (fun m => vDS_bar m * iDS_bar m) := by
          apply finSum_congr
          intro m
          exact finSum_ite_eq E (dsEdge m) (fun _ => vDS_bar m * iDS_bar m)
  rw [h_inner]

/-- Complete discrete Electro-Thermo-Magnetic & 2D Radiative network step over `CircuitGraph V E`,
    unifying:
    1. Nonlinear & linear capacitive electric storage (`q_C e`, `U_C e`, `v_bar e`),
    2. Linear, saturating, Barkhausen hysteretic, `T` multi-winding coupled transformers, and
       Curie magnetothermal magnetic storage (`Phi_L e iL z T`, `U_L e iL z T`) with reversible
       magnetocaloric work `q_mc e` coupling directly into local thermal node `e`,
    3. Ohmic/PTC/NTC `ThermoResistor` branches (`0 < R_th e`), `ShockleyDiode` branches (`i_D e`),
       Bertotti Foucault-eddy + excess core-loss channels (`G_eddy e`, `i_exc e`), `M` 3-terminal
       drift-sheet `MOSFET` channels (`gatePin m`, `dsEdge m`, `F_ch m`), and Chua-Strukov
       `Memristor` branches (`R_mem_bar e`),
    4. 2D Maxwell-Yee radiative plane cell storage (`uYee_0`, `uYee_1 : Fin N_yee → F`) and
       outgoing Silver-Müller perimeter radiated wave energy (`0 ≤ Q_rad2d`),
    5. Coupled local thermal nodes obeying Fourier-calorimetry heat balance:
       `C_th e * (T_1 e - T_0 e) - q_mc e + dt * (G_th e * (T_ln e - T_amb)) = Q_elec_diss e`,
    formulated strictly from local KCL, Faraday, secant/discrete-gradient, and calorimetry laws
    with ZERO assumed global First-Law or Second-Law postulates! -/
structure CompleteElectroThermoMagneticStep {V E T M N_yee : Nat} (G : CircuitGraph V E) where
  dt             : F
  -- (1) Nonlinear / linear capacitive electric storage:
  q_C            : Fin E → (F → F)
  U_C            : Fin E → (F → F)
  v_bar          : Fin E → (F → F → F)
  -- (2) Linear, saturating, Barkhausen hysteretic, & Curie magnetothermal magnetic storage:
  Phi_L          : Fin E → (F → F → F → F)
  U_L            : Fin E → (F → F → F → F)
  q_hyst_step    : Fin E → F
  q_mc           : Fin E → F
  -- Multi-winding saturating transformers (T coupled 2-port cores):
  priEdge        : Fin T → Fin E
  secEdge        : Fin T → Fin E
  Phi_tx1        : Fin T → (F → F → F)
  Phi_tx2        : Fin T → (F → F → F)
  U_tx           : Fin T → (F → F → F)
  -- (3) ThermoResistor (R_th e > 0), ShockleyDiode, Bertotti, 3-pin MOSFETs, & Memristors:
  R_th           : Fin E → F
  i_D            : Fin E → (F → F)
  G_eddy         : Fin E → F
  i_exc          : Fin E → (F → F)
  gatePin        : Fin M → Fin V
  dsEdge         : Fin M → Fin E
  F_ch           : Fin M → (F → F)
  R_mem_bar      : Fin E → (F → F → F)
  -- (4) 2D Maxwell-Yee radiative plane storage & perimeter wave radiation:
  uYee_0         : Fin N_yee → F
  uYee_1         : Fin N_yee → F
  Q_rad2d        : F
  -- (5) Coupled local thermal nodes (calorimetry + logarithmic-mean Fourier sink to T_amb):
  C_th           : Fin E → F
  G_th           : Fin E → F
  T_amb          : F
  T_0            : Fin E → F
  T_1            : Fin E → F
  T_ln           : Fin E → F
  Q_elec_diss    : Fin E → F
  -- Electrical endpoint states (step 0 and step 1):
  vC_0           : Fin E → F
  vC_1           : Fin E → F
  iL_0           : Fin E → F
  iL_1           : Fin E → F
  z_0            : Fin E → F
  z_1            : Fin E → F
  iTx1_0         : Fin T → F
  iTx1_1         : Fin T → F
  iTx2_0         : Fin T → F
  iTx2_1         : Fin T → F
  qM_0           : Fin E → F
  qM_1           : Fin E → F
  -- Step nodal potentials & branch/port currents:
  phi_bar        : Fin V → F
  iC_bar         : Fin E → F
  iR_bar         : Fin E → F
  iD_bar         : Fin E → F
  iL_bar         : Fin E → F
  vL_bar         : Fin E → F
  iEddy_bar      : Fin E → F
  iExc_bar       : Fin E → F
  iTx1_bar       : Fin T → F
  iTx2_bar       : Fin T → F
  vTx1_bar       : Fin T → F
  vTx2_bar       : Fin T → F
  iTx_bar        : Fin E → F
  vG_bar         : Fin M → F
  vD_bar         : Fin M → F
  vS_bar         : Fin M → F
  vDS_bar        : Fin M → F
  iDS_bar        : Fin M → F
  iMos_bar       : Fin E → F
  vM_bar         : Fin E → F
  iM_bar         : Fin E → F
  iYee_bar       : Fin E → F
  iS_bar         : Fin E → F
  i_bar          : Fin E → F
  -- Purely local constitutive, Faraday, Poynting, incidence, & thermal calorimetry equations:
  h_cap_law      : ∀ e : Fin E, NonlinearCapLaw (q_C e) (U_C e) (v_bar e)
  h_vbar_pot     : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = coboundary G phi_bar e
  h_cap_step     : ∀ e : Fin E, q_C e (vC_1 e) - q_C e (vC_0 e) = dt * iC_bar e
  h_ind_work     : ∀ e : Fin E,
    iL_bar e * (Phi_L e (iL_1 e) (z_1 e) (T_1 e) - Phi_L e (iL_0 e) (z_0 e) (T_0 e)) =
      ((U_L e (iL_1 e) (z_1 e) (T_1 e) - U_L e (iL_0 e) (z_0 e) (T_0 e)) + q_hyst_step e) + q_mc e
  h_ind_step     : ∀ e : Fin E,
    Phi_L e (iL_1 e) (z_1 e) (T_1 e) - Phi_L e (iL_0 e) (z_0 e) (T_0 e) = dt * vL_bar e
  h_eddy_bar     : ∀ e : Fin E, iEddy_bar e = G_eddy e * vL_bar e
  h_exc_bar      : ∀ e : Fin E, iExc_bar e = i_exc e (vL_bar e)
  h_ind_pot      : ∀ e : Fin E,
    vL_bar e = coboundary G phi_bar e ∨ (vL_bar e = 0 ∧ iL_bar e = 0 ∧ iExc_bar e = 0)
  h_iTx_edge     : ∀ e : Fin E,
    iTx_bar e = finSum T (fun t =>
      (if e = priEdge t then iTx1_bar t else 0) +
      (if e = secEdge t then iTx2_bar t else 0))
  h_vTx1_pot     : ∀ t : Fin T, vTx1_bar t = coboundary G phi_bar (priEdge t)
  h_vTx2_pot     : ∀ t : Fin T, vTx2_bar t = coboundary G phi_bar (secEdge t)
  h_tx1_step     : ∀ t : Fin T,
    Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t) = dt * vTx1_bar t
  h_tx2_step     : ∀ t : Fin T,
    Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t) = dt * vTx2_bar t
  h_tx_grad      : ∀ t : Fin T,
    iTx1_bar t * (Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t)) +
    iTx2_bar t * (Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t)) =
      U_tx t (iTx1_1 t) (iTx2_1 t) - U_tx t (iTx1_0 t) (iTx2_0 t)
  h_R_th_pos     : ∀ e : Fin E, (0 : F) < R_th e
  h_thermo_res   : ∀ e : Fin E, coboundary G phi_bar e = R_th e * iR_bar e ∨ iR_bar e = 0
  h_diode_bar    : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_bar e)
  h_vG_pin       : ∀ m : Fin M, vG_bar m = phi_bar (gatePin m)
  h_vD_pin       : ∀ m : Fin M, vD_bar m = phi_bar (G.src (dsEdge m))
  h_vS_pin       : ∀ m : Fin M, vS_bar m = phi_bar (G.dst (dsEdge m))
  h_vDS_def      : ∀ m : Fin M, vDS_bar m = vD_bar m - vS_bar m
  h_mos_ids      : ∀ m : Fin M,
    iDS_bar m = F_ch m (vG_bar m - vS_bar m) - F_ch m (vG_bar m - vD_bar m)
  h_iMos_edge    : ∀ e : Fin E,
    iMos_bar e = finSum M (fun m => if e = dsEdge m then iDS_bar m else 0)
  h_mem_pot      : ∀ e : Fin E, vM_bar e = coboundary G phi_bar e
  h_mem_step     : ∀ e : Fin E, qM_1 e - qM_0 e = dt * iM_bar e
  h_mem_power    : ∀ e : Fin E,
    vM_bar e * iM_bar e = R_mem_bar e (qM_0 e) (qM_1 e) * sq (iM_bar e)
  h_yee2d_poynting :
    (finSum N_yee uYee_1 - finSum N_yee uYee_0) + Q_rad2d =
      dt * finSum E (fun e => coboundary G phi_bar e * iYee_bar e)
  h_rad2d_nonneg : (0 : F) ≤ Q_rad2d
  h_elec_diss_def : ∀ e : Fin E,
    Q_elec_diss e =
      ((((dt * (R_th e * sq (iR_bar e)) +
          dt * (coboundary G phi_bar e * i_D e (coboundary G phi_bar e))) +
         q_hyst_step e) +
        dt * (G_eddy e * sq (vL_bar e) + vL_bar e * i_exc e (vL_bar e))) +
       dt * finSum M (fun m => if e = dsEdge m then vDS_bar m * iDS_bar m else 0)) +
      dt * (R_mem_bar e (qM_0 e) (qM_1 e) * sq (iM_bar e))
  h_thermal_balance : ∀ e : Fin E,
    C_th e * (T_1 e - T_0 e) - q_mc e + dt * (G_th e * (T_ln e - T_amb)) = Q_elec_diss e
  h_channel_sum  : ∀ e : Fin E,
    i_bar e =
      ((((((((iC_bar e + iR_bar e) + iD_bar e) + iL_bar e) +
           (iEddy_bar e + iExc_bar e)) + iTx_bar e) + iMos_bar e) + iM_bar e) + iYee_bar e) - iS_bar e
  h_continuity   : ∀ w : Fin V, divergence G i_bar w = 0

/-- Total reversible electromagnetic stored energy across nonlinear/linear capacitors,
    Curie-Barkhausen-saturating inductors, multi-winding saturating transformers, and
    2D Maxwell-Yee radiative plane cells:
    `E_EM = ∑_e U_C(v_C) + ∑_e U_L(i_L, z, T) + ∑_t U_tx(i_1, i_2) + ∑_c u_Yee(c)`. -/
def cetmStoredEM {E T N_yee : Nat}
    (U_C : Fin E → (F → F))
    (U_L : Fin E → (F → F → F → F))
    (U_tx : Fin T → (F → F → F))
    (vC iL z T_node : Fin E → F)
    (iTx1 iTx2 : Fin T → F)
    (uYee : Fin N_yee → F) : F :=
  ((finSum E (fun e => U_C e (vC e)) +
    finSum E (fun e => U_L e (iL e) (z e) (T_node e))) +
   finSum T (fun t => U_tx t (iTx1 t) (iTx2 t))) +
  finSum N_yee uYee

/-- Total internal thermal phonon energy across all `E` local thermal nodes:
    `U_Thermal = ∑_e C_th(e) * T(e)`. -/
def cetmStoredThermal {E : Nat} (C_th T_node : Fin E → F) : F :=
  finSum E (fun e => C_th e * T_node e)

def cetmStepJoule {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.R_th e * sq (S.iR_bar e))

def cetmStepDiodeDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))

def cetmStepBarkhausen {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E (fun e => S.q_hyst_step e)

def cetmStepBertotti {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e =>
    S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e))

def cetmStepMosfetDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum M (fun m => S.vDS_bar m * S.iDS_bar m)

def cetmStepMemristorDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))

def cetmTotalElecDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  ((((cetmStepJoule S + cetmStepDiodeDiss S) + cetmStepBarkhausen S) +
     cetmStepBertotti S) + cetmStepMosfetDiss S) + cetmStepMemristorDiss S

def cetmStepMagnetocaloric {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E (fun e => S.q_mc e)

def cetmStepAmbientSink {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb))

def cetmStepRad2D {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.Q_rad2d

def cetmStepSourceWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)

/-- Exact aggregation of local edge electrical heat sources `∑_e Q_elec_diss(e)` into the six
    network dissipation channels `Q_Joule + Q_Diode + Q_Barkhausen + Q_Bertotti + Q_MOSFET + Q_Memristor`. -/
theorem cetm_total_elec_diss_eq {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    finSum E S.Q_elec_diss = cetmTotalElecDiss S := by
  calc finSum E S.Q_elec_diss
    _ = finSum E (fun e =>
          ((((S.dt * (S.R_th e * sq (S.iR_bar e)) +
              S.dt * (coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))) +
             S.q_hyst_step e) +
            S.dt * (S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e))) +
           S.dt * finSum M (fun m => if e = S.dsEdge m then S.vDS_bar m * S.iDS_bar m else 0)) +
          S.dt * (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))) :=
        finSum_congr S.h_elec_diss_def
    _ = ((((finSum E (fun e => S.dt * (S.R_th e * sq (S.iR_bar e))) +
            finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e)))) +
           finSum E (fun e => S.q_hyst_step e)) +
          finSum E (fun e => S.dt * (S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e)))) +
         finSum E (fun e => S.dt * finSum M (fun m =>
           if e = S.dsEdge m then S.vDS_bar m * S.iDS_bar m else 0))) +
        finSum E (fun e => S.dt * (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))) := by
        rw [finSum_add, finSum_add, finSum_add, finSum_add, finSum_add]
    _ = cetmTotalElecDiss S := by
        unfold cetmTotalElecDiss cetmStepJoule cetmStepDiodeDiss cetmStepBarkhausen
               cetmStepBertotti cetmStepMosfetDiss cetmStepMemristorDiss
        rw [← mul_finSum E S.dt (fun e => S.R_th e * sq (S.iR_bar e)),
            ← mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e)),
            ← mul_finSum E S.dt (fun e =>
                S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e)),
            cetm_mosfet_edge_diss_sum S.dt S.dsEdge S.vDS_bar S.iDS_bar,
            ← mul_finSum E S.dt (fun e => S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))]

/-- Pointwise non-negativity `0 ≤ Q_elec_diss e` of total electrical heat generation at every
    coupled thermal node `e : Fin E`. -/
theorem cetm_elec_diss_node_nonneg {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt    : (0 : F) ≤ S.dt)
    (hD     : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB     : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc   : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos   : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (e : Fin E) :
    (0 : F) ≤ S.Q_elec_diss e := by
  rw [S.h_elec_diss_def e]
  have hJ : (0 : F) ≤ S.dt * (S.R_th e * sq (S.iR_bar e)) :=
    mul_nonneg hdt (mul_nonneg (le_of_lt (S.h_R_th_pos e)) (sq_nonneg (S.iR_bar e)))
  have hDiode : (0 : F) ≤ S.dt * (coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e)) :=
    mul_nonneg hdt (diode_nonneg_power (hD e) (coboundary G S.phi_bar e))
  have hBark : (0 : F) ≤ S.q_hyst_step e := hB e
  have hBert :
      (0 : F) ≤ S.dt * (S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e)) :=
    mul_nonneg hdt
      (add_nonneg (mul_nonneg (hGeddy e) (sq_nonneg (S.vL_bar e))) (hExc e (S.vL_bar e)))
  have hMosE :
      (0 : F) ≤ S.dt * finSum M (fun m => if e = S.dsEdge m then S.vDS_bar m * S.iDS_bar m else 0) := by
    apply mul_nonneg hdt
    apply finSum_nonneg M
    intro m
    cases (inferInstance : Decidable (e = S.dsEdge m)) with
    | isTrue h =>
      rw [if_pos h, S.h_vDS_def m, S.h_mos_ids m]
      exact mosfet_drift_sheet_channel_power_nonneg (hMos m) (S.vG_bar m) (S.vD_bar m) (S.vS_bar m)
    | isFalse h =>
      rw [if_neg h]
      exact le_refl 0
  have hMemE : (0 : F) ≤ S.dt * (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e)) :=
    mul_nonneg hdt (mul_nonneg (hMem e) (sq_nonneg (S.iM_bar e)))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hJ hDiode) hBark) hBert) hMosE) hMemE

/-- **Electromagnetic & 2D Radiative Subsystem Balance (`cetm_electromagnetic_subsystem_balance`)**:
    Derived strictly from `emergent_faraday_tellegen` (`divergence G i_bar = 0`), Fubini transformer
    and 3-pin MOSFET projections, local branch discrete-gradient/secant laws, and 2D Maxwell-Yee
    Poynting balance:
    `(((E_EM_1 - E_EM_0) + Q_TotalElecDiss) + Q_Magnetocaloric) + Q_Rad2D = W_Source`. -/
theorem cetm_electromagnetic_subsystem_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    (((cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 -
       cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0) +
      cetmTotalElecDiss S) +
     cetmStepMagnetocaloric S) +
    cetmStepRad2D S = cetmStepSourceWork S := by
  have h_tellegen :
      dot (coboundary G S.phi_bar) S.i_bar + dot (fun _ => (0 : F)) S.i_bar = 0 :=
    emergent_faraday_tellegen G S.phi_bar (coboundary G S.phi_bar) (fun _ => (0 : F))
      S.i_bar S.h_continuity (fun e => (sub_zero (coboundary G S.phi_bar e)).symm)
  have h_zero_dphi : dot (fun _ => (0 : F)) S.i_bar = 0 := by
    unfold dot
    calc finSum E (fun e => (0 : F) * S.i_bar e)
      _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => zero_mul (S.i_bar e))
      _ = 0 := finSum_zero E
  rw [h_zero_dphi, add_zero] at h_tellegen
  have h_orth : S.dt * dot (coboundary G S.phi_bar) S.i_bar = 0 := by
    rw [h_tellegen, mul_zero]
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
  have h_res_sum :
      cetmStepJoule S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iR_bar e)) := by
    unfold cetmStepJoule
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    cases S.h_thermo_res e with
    | inl hv =>
      unfold sq
      rw [hv, mul_assoc (S.R_th e) (S.iR_bar e) (S.iR_bar e)]
    | inr hi0 =>
      unfold sq
      rw [hi0, mul_zero (0 : F), mul_zero (S.R_th e), mul_zero (coboundary G S.phi_bar e), mul_zero S.dt]
  have h_diode_sum :
      cetmStepDiodeDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iD_bar e)) := by
    unfold cetmStepDiodeDiss
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    rw [S.h_diode_bar e]
  have h_ind_diff :
      ((finSum E (fun e => S.U_L e (S.iL_1 e) (S.z_1 e) (S.T_1 e)) -
        finSum E (fun e => S.U_L e (S.iL_0 e) (S.z_0 e) (S.T_0 e))) +
       cetmStepBarkhausen S) +
      cetmStepMagnetocaloric S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e)) := by
    unfold cetmStepBarkhausen cetmStepMagnetocaloric
    rw [← finSum_sub, ← finSum_add, ← finSum_add]
    apply finSum_congr
    intro e
    rw [← S.h_ind_work e, S.h_ind_step e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, ← mul_assoc (S.iL_bar e) S.dt (coboundary G S.phi_bar e),
          mul_comm (S.iL_bar e) S.dt, mul_assoc S.dt (S.iL_bar e) (coboundary G S.phi_bar e),
          mul_comm (S.iL_bar e) (coboundary G S.phi_bar e)]
    | inr h0 =>
      rw [h0.2.1, zero_mul, mul_zero, mul_zero]
  have h_bertotti_sum :
      cetmStepBertotti S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * (S.iEddy_bar e + S.iExc_bar e))) := by
    unfold cetmStepBertotti
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    cases S.h_ind_pot e with
    | inl hv =>
      have heddy : S.vL_bar e * S.iEddy_bar e = S.G_eddy e * sq (S.vL_bar e) := by
        unfold sq
        rw [S.h_eddy_bar e, ← mul_assoc, mul_comm (S.vL_bar e) (S.G_eddy e), mul_assoc]
      rw [← hv, mul_add (S.vL_bar e), heddy, S.h_exc_bar e]
    | inr h0 =>
      have heddy0 : S.iEddy_bar e = 0 := by
        rw [S.h_eddy_bar e, h0.1, mul_zero]
      unfold sq
      rw [h0.1, heddy0, h0.2.2, mul_zero, mul_zero, zero_mul, add_zero, mul_zero, mul_zero, mul_zero]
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
  have h_mos_sum :
      cetmStepMosfetDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iMos_bar e)) := by
    unfold cetmStepMosfetDiss
    have h_vds_cob : ∀ m : Fin M, S.vDS_bar m = coboundary G S.phi_bar (S.dsEdge m) := by
      intro m
      rw [S.h_vDS_def m, S.h_vD_pin m, S.h_vS_pin m]
      rfl
    rw [← unified_mosfet_edge_to_channel_power G S.phi_bar S.dsEdge
          S.iDS_bar S.vDS_bar S.iMos_bar S.h_iMos_edge h_vds_cob,
        mul_finSum E S.dt]
  have h_mem_sum :
      cetmStepMemristorDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iM_bar e)) := by
    unfold cetmStepMemristorDiss
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    rw [← S.h_mem_power e, S.h_mem_pot e]
  have h_yee_diff :
      (finSum N_yee S.uYee_1 - finSum N_yee S.uYee_0) + cetmStepRad2D S =
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iYee_bar e)) := by
    unfold cetmStepRad2D
    rw [S.h_yee2d_poynting, mul_finSum E S.dt]
  have h_branch : ∀ e : Fin E,
      S.dt * (coboundary G S.phi_bar e * S.i_bar e) =
        ((((((((S.dt * (coboundary G S.phi_bar e * S.iC_bar e) +
                S.dt * (coboundary G S.phi_bar e * S.iR_bar e)) +
               S.dt * (coboundary G S.phi_bar e * S.iD_bar e)) +
              S.dt * (coboundary G S.phi_bar e * S.iL_bar e)) +
             S.dt * (coboundary G S.phi_bar e * (S.iEddy_bar e + S.iExc_bar e))) +
            S.dt * (coboundary G S.phi_bar e * S.iTx_bar e)) +
           S.dt * (coboundary G S.phi_bar e * S.iMos_bar e)) +
          S.dt * (coboundary G S.phi_bar e * S.iM_bar e)) +
         S.dt * (coboundary G S.phi_bar e * S.iYee_bar e)) -
        S.dt * (coboundary G S.phi_bar e * S.iS_bar e) := by
    intro e
    rw [S.h_channel_sum e,
        mul_sub, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
        mul_sub, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
  have h_zero_expand :
      ((((((((finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iC_bar e)) +
              finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iR_bar e))) +
             finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iD_bar e))) +
            finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iL_bar e))) +
           finSum E (fun e => S.dt * (coboundary G S.phi_bar e * (S.iEddy_bar e + S.iExc_bar e)))) +
          finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iTx_bar e))) +
         finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iMos_bar e))) +
        finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iM_bar e))) +
       finSum E (fun e => S.dt * (coboundary G S.phi_bar e * S.iYee_bar e))) -
      cetmStepSourceWork S = 0 := by
    rw [← h_orth]
    unfold dot cetmStepSourceWork
    rw [mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.iS_bar e),
        mul_finSum E S.dt (fun e => coboundary G S.phi_bar e * S.i_bar e),
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add,
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_sub]
    exact (finSum_congr h_branch).symm
  have h_eq := sub_eq_zero_iff.mp h_zero_expand
  rw [← h_cap_diff, ← h_res_sum, ← h_diode_sum, ← h_ind_diff,
      ← h_bertotti_sum, ← h_tx_diff, ← h_mos_sum, ← h_mem_sum, ← h_yee_diff] at h_eq
  unfold cetmStoredEM cetmTotalElecDiss
  have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
    fun a b c d => (sub_add_sub_comm a c b d).symm
  rw [h_sub_pair, h_sub_pair, h_sub_pair]
  let DU_C   := finSum E (fun e => S.U_C e (S.vC_1 e)) - finSum E (fun e => S.U_C e (S.vC_0 e))
  let DU_L   := finSum E (fun e => S.U_L e (S.iL_1 e) (S.z_1 e) (S.T_1 e)) -
                finSum E (fun e => S.U_L e (S.iL_0 e) (S.z_0 e) (S.T_0 e))
  let DU_T   := finSum T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)) -
                finSum T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t))
  let DU_Y   := finSum N_yee S.uYee_1 - finSum N_yee S.uYee_0
  let QJ     := cetmStepJoule S
  let QD     := cetmStepDiodeDiss S
  let QB     := cetmStepBarkhausen S
  let QBE    := cetmStepBertotti S
  let QMOS   := cetmStepMosfetDiss S
  let QMEM   := cetmStepMemristorDiss S
  let QMC    := cetmStepMagnetocaloric S
  let QRAD   := cetmStepRad2D S
  show ((((((DU_C + DU_L) + DU_T) + DU_Y) + (((((QJ + QD) + QB) + QBE) + QMOS) + QMEM)) + QMC) + QRAD) =
       cetmStepSourceWork S
  -- Flatten and align to h_eq: ((((((((DU_C + QJ) + QD) + ((DU_L + QB) + QMC)) + QBE) + DU_T) + QMOS) + QMEM) + (DU_Y + QRAD))
  calc ((((((DU_C + DU_L) + DU_T) + DU_Y) + (((((QJ + QD) + QB) + QBE) + QMOS) + QMEM)) + QMC) + QRAD)
    _ = (((((((((DU_C + DU_L) + DU_T) + DU_Y) + QJ) + QD) + QB) + QBE) + QMOS) + QMEM + QMC) + QRAD := by
        rw [← add_assoc (((DU_C + DU_L) + DU_T) + DU_Y) ((((QJ + QD) + QB) + QBE) + QMOS) QMEM,
            ← add_assoc (((DU_C + DU_L) + DU_T) + DU_Y) (((QJ + QD) + QB) + QBE) QMOS,
            ← add_assoc (((DU_C + DU_L) + DU_T) + DU_Y) ((QJ + QD) + QB) QBE,
            ← add_assoc (((DU_C + DU_L) + DU_T) + DU_Y) (QJ + QD) QB,
            ← add_assoc (((DU_C + DU_L) + DU_T) + DU_Y) QJ QD]
    _ = ((((((((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) + QBE) + QMOS) + QMEM) + QMC) + DU_Y) + QRAD := by
        rw [_root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((DU_C + DU_L) + DU_T) DU_Y QJ,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((DU_C + DU_L) + DU_T) + QJ) DU_Y QD,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((DU_C + DU_L) + DU_T) + QJ) + QD) DU_Y QB,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) DU_Y QBE,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) + QBE) DU_Y QMOS,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) + QBE) + QMOS) DU_Y QMEM,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) + QBE) + QMOS) + QMEM) DU_Y QMC]
    _ = ((((((((((DU_C + DU_L) + QJ) + QD) + QB) + QBE) + DU_T) + QMOS) + QMEM) + QMC) + DU_Y) + QRAD := by
        rw [_root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (DU_C + DU_L) DU_T QJ,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((DU_C + DU_L) + QJ) DU_T QD,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((DU_C + DU_L) + QJ) + QD) DU_T QB,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((DU_C + DU_L) + QJ) + QD) + QB) DU_T QBE]
    _ = (((((((((DU_C + DU_L) + QJ) + QD) + QB) + QMC) + QBE) + DU_T) + QMOS) + QMEM + DU_Y) + QRAD := by
        rw [_root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((((((DU_C + DU_L) + QJ) + QD) + QB) + QBE) + DU_T) + QMOS) QMEM QMC,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((((DU_C + DU_L) + QJ) + QD) + QB) + QBE) + DU_T) QMOS QMC,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((((DU_C + DU_L) + QJ) + QD) + QB) + QBE) DU_T QMC,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((DU_C + DU_L) + QJ) + QD) + QB) QBE QMC]
    _ = ((((((((DU_C + QJ) + QD) + ((DU_L + QB) + QMC)) + QBE) + DU_T) + QMOS) + QMEM) + (DU_Y + QRAD)) := by
        rw [_root_.AxiomaticCircuits.shared_40_p187a_add_right_comm DU_C DU_L QJ,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (DU_C + QJ) DU_L QD,
            add_assoc ((DU_C + QJ) + QD) DU_L QB,
            add_assoc ((DU_C + QJ) + QD) (DU_L + QB) QMC,
            add_assoc _ DU_Y QRAD]
    _ = cetmStepSourceWork S := h_eq

/-- **Thermal Subsystem Calorimetry-Fourier Balance (`cetm_thermal_calorimetry_balance`)**:
    Summing the local coupled calorimetry equations across all `E` thermal nodes yields:
    `((U_Thermal_1 - U_Thermal_0) - Q_Magnetocaloric) + Q_AmbientSink = Q_TotalElecDiss`. -/
theorem cetm_thermal_calorimetry_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    ((cetmStoredThermal S.C_th S.T_1 - cetmStoredThermal S.C_th S.T_0) -
     cetmStepMagnetocaloric S) +
    cetmStepAmbientSink S = cetmTotalElecDiss S := by
  rw [← cetm_total_elec_diss_eq S]
  unfold cetmStoredThermal cetmStepMagnetocaloric cetmStepAmbientSink
  have h_dU :
      finSum E (fun e => S.C_th e * S.T_1 e) - finSum E (fun e => S.C_th e * S.T_0 e) =
        finSum E (fun e => S.C_th e * (S.T_1 e - S.T_0 e)) := by
    rw [← finSum_sub]
    exact finSum_congr (fun e => (mul_sub (S.C_th e) (S.T_1 e) (S.T_0 e)).symm)
  rw [h_dU,
      mul_finSum E S.dt (fun e => S.G_th e * (S.T_ln e - S.T_amb)),
      ← finSum_sub, ← finSum_add]
  exact finSum_congr S.h_thermal_balance

/-- **Theorem 23.1 (`complete_electrothermomagnetic_conservation`)**:
    From raw KCL (`emergent_faraday_tellegen`), branch secant/discrete-gradient laws, 2D Maxwell-Yee
    discrete Poynting balance, and local thermal calorimetry-Fourier balances ALONE (with ZERO
    global energy postulates!), all six internal electrical dissipation channels
    (`Q_Joule + Q_Diode + Q_Barkhausen + Q_Bertotti + Q_MOSFET + Q_Memristor`) and reversible
    Curie magnetocaloric exchange `q_mc` cancel **identically** between the electromagnetic and
    thermal subsystems, yielding exact First-Law total energy conservation for EVERY `dt`:
    `(E_EM_1 + U_Thermal_1) - (E_EM_0 + U_Thermal_0) + Q_AmbientSink + Q_Rad2D = W_Source`! -/
theorem complete_electrothermomagnetic_conservation {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    (cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
     cetmStoredThermal S.C_th S.T_1) -
    (cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
     cetmStoredThermal S.C_th S.T_0) +
    cetmStepAmbientSink S +
    cetmStepRad2D S =
      cetmStepSourceWork S := by
  let E_EM_1 := cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1
  let E_EM_0 := cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0
  let U_TH_1 := cetmStoredThermal S.C_th S.T_1
  let U_TH_0 := cetmStoredThermal S.C_th S.T_0
  let Q_MC   := cetmStepMagnetocaloric S
  let Q_SINK := cetmStepAmbientSink S
  let Q_RAD  := cetmStepRad2D S
  have h_em := cetm_electromagnetic_subsystem_balance S
  rw [← cetm_thermal_calorimetry_balance S] at h_em
  have h_cancel_mc :
      (((U_TH_1 - U_TH_0) - Q_MC) + Q_SINK) + Q_MC = (U_TH_1 - U_TH_0) + Q_SINK := by
    rw [_root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((U_TH_1 - U_TH_0) - Q_MC) Q_SINK Q_MC,
        sub_add_cancel (U_TH_1 - U_TH_0) Q_MC]
  calc (((E_EM_1 + U_TH_1) - (E_EM_0 + U_TH_0)) + Q_SINK) + Q_RAD
    _ = (((E_EM_1 - E_EM_0) + (U_TH_1 - U_TH_0)) + Q_SINK) + Q_RAD := by
        rw [sub_add_sub_comm E_EM_1 E_EM_0 U_TH_1 U_TH_0]
    _ = ((E_EM_1 - E_EM_0) + ((U_TH_1 - U_TH_0) + Q_SINK)) + Q_RAD := by
        rw [add_assoc (E_EM_1 - E_EM_0) (U_TH_1 - U_TH_0) Q_SINK]
    _ = (((E_EM_1 - E_EM_0) + (((U_TH_1 - U_TH_0) - Q_MC) + Q_SINK)) + Q_MC) + Q_RAD := by
        rw [← h_cancel_mc, ← add_assoc (E_EM_1 - E_EM_0) (((U_TH_1 - U_TH_0) - Q_MC) + Q_SINK) Q_MC]
    _ = cetmStepSourceWork S := h_em

/-- **Theorem 23.2a (`complete_isolated_total_energy_nonincreasing`)**:
    For ANY unforced Electro-Thermo-Magnetic & 2D Radiative network (`∀ e, iS_bar e = 0`):
    1. Exact radiative energy accounting holds:
       `(E_EM_1 + U_Thermal_1) + Q_AmbientSink = (E_EM_0 + U_Thermal_0) - Q_Rad2D`,
    2. Since `0 ≤ Q_Rad2D`, total energy plus heat delivered to the ambient sink never increases:
       `(E_EM_1 + U_Thermal_1) + Q_AmbientSink ≤ E_EM_0 + U_Thermal_0`! -/
theorem complete_isolated_total_energy_nonincreasing {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    ((cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
      cetmStoredThermal S.C_th S.T_1) +
     cetmStepAmbientSink S =
       (cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
        cetmStoredThermal S.C_th S.T_0) -
       cetmStepRad2D S) ∧
    ((cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
      cetmStoredThermal S.C_th S.T_1) +
     cetmStepAmbientSink S ≤
       cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
       cetmStoredThermal S.C_th S.T_0) := by
  let E1 := cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
            cetmStoredThermal S.C_th S.T_1
  let E0 := cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
            cetmStoredThermal S.C_th S.T_0
  let QS := cetmStepAmbientSink S
  let QR := cetmStepRad2D S
  have h_src0 : cetmStepSourceWork S = 0 := by
    unfold cetmStepSourceWork
    have h0 : finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e) = 0 := by
      calc finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_src e, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_cons : ((E1 - E0) + QS) + QR = 0 :=
    (complete_electrothermomagnetic_conservation S).trans h_src0
  rw [add_comm ((E1 - E0) + QS) QR] at h_cons
  have h_neg_qr : (E1 - E0) + QS = -QR := eq_neg_of_add_eq_zero h_cons
  have h_eq_bal : E1 + QS = E0 - QR := by
    calc E1 + QS
      _ = ((E1 - E0) + E0) + QS := by rw [sub_add_cancel E1 E0]
      _ = ((E1 - E0) + QS) + E0 := _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (E1 - E0) E0 QS
      _ = (-QR) + E0 := by rw [h_neg_qr]
      _ = E0 - QR := by rw [add_comm (-QR) E0, ← sub_eq_add_neg E0 QR]
  refine ⟨h_eq_bal, ?_⟩
  apply hyst_sub_nonneg_iff.mp
  have h_diff : E0 - (E1 + QS) = QR := by
    rw [h_eq_bal, sub_eq_add_neg E0 (E0 - QR), neg_sub E0 QR,
        add_comm E0 (QR - E0), sub_add_cancel QR E0]
  rw [h_diff]
  exact S.h_rad2d_nonneg

/-- Adiabatically insulated enclosure corollary (`∀ e, G_th e = 0`, `∀ e, iS_bar e = 0`):
    Total internal electromagnetic + thermal energy equals `(E_EM_0 + U_Thermal_0) - Q_Rad2D`
    and is strictly non-increasing (and identically conserved when `Q_Rad2D = 0`)! -/
theorem cetm_adiabatic_enclosure_conservation_and_decay {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (h_no_src   : ∀ e : Fin E, S.iS_bar e = 0)
    (h_adiab    : ∀ e : Fin E, S.G_th e = 0) :
    ((cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
      cetmStoredThermal S.C_th S.T_1) =
       (cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
        cetmStoredThermal S.C_th S.T_0) -
       cetmStepRad2D S) ∧
    ((cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
      cetmStoredThermal S.C_th S.T_1) ≤
       cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
       cetmStoredThermal S.C_th S.T_0) := by
  have h_sink0 : cetmStepAmbientSink S = 0 := by
    unfold cetmStepAmbientSink
    have h0 : finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb)) = 0 := by
      calc finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb))
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_adiab e, zero_mul])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_iso := complete_isolated_total_energy_nonincreasing S h_no_src
  have h1 := h_iso.1
  have h2 := h_iso.2
  rw [h_sink0, add_zero] at h1
  rw [h_sink0, add_zero] at h2
  exact ⟨h1, h2⟩

/-- **Theorem 23.2 (`complete_electrothermomagnetic_isothermal_equilibrium_decay`)**:
    When `∀ e, iS_bar e = 0`, `0 ≤ dt`, `∀ e, 0 ≤ G_th e`, and every thermal node starts at or
    relaxes from above the ambient bath (`∀ e, T_amb ≤ T_ln e`, including exact isothermal
    equilibrium `T_ln e = T_amb`), both ambient heat-sink outflow `Q_AmbientSink ≥ 0` and 2D
    perimeter wave radiation `Q_Rad2D ≥ 0` are non-negative, forcing unconditional decay of
    total stored Electro-Thermo-Magnetic energy:
    `E_EM_1 + U_Thermal_1 ≤ E_EM_0 + U_Thermal_0`! -/
theorem complete_electrothermomagnetic_isothermal_equilibrium_decay
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt      : (0 : F) ≤ S.dt)
    (hG_th    : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_above : ∀ e : Fin E, S.T_amb ≤ S.T_ln e)
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
    cetmStoredThermal S.C_th S.T_1 ≤
      cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
      cetmStoredThermal S.C_th S.T_0 := by
  let E1 := cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
            cetmStoredThermal S.C_th S.T_1
  let E0 := cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
            cetmStoredThermal S.C_th S.T_0
  let QS := cetmStepAmbientSink S
  have h_iso := (complete_isolated_total_energy_nonincreasing S h_no_src).2
  have h_sink_nn : (0 : F) ≤ QS :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e =>
      mul_nonneg (hG_th e) (hyst_sub_nonneg_iff.mpr (hT_above e))))
  have h_e1_le : E1 ≤ E1 + QS := by
    apply hyst_sub_nonneg_iff.mp
    rw [add_comm E1 QS, add_sub_cancel QS E1]
    exact h_sink_nn
  exact hyst_le_trans h_e1_le h_iso

/-- Exact single-node Clausius-Fourier entropy production decomposition:
    Eliminating `C_th * (T1 - T0) - q_mc` via the local calorimetry balance transforms the sum of
    node entropy change and ambient bath Clausius heat transfer identically into internal electrical
    entropy generation `Q_diss / T_ln` plus quadratic Fourier thermal-gradient entropy production
    `(dt * G_th * (T_ln - T_amb)^2) / (T_ln * T_amb)`! -/
theorem cetm_node_clausius_fourier_identity
    {C_th T0 T1 q_mc dt G_th T_ln T_amb Q_diss : F}
    (hT_ln : T_ln ≠ 0) (hT_amb : T_amb ≠ 0)
    (h_bal : C_th * (T1 - T0) - q_mc + dt * (G_th * (T_ln - T_amb)) = Q_diss) :
    (C_th * (T1 - T0) - q_mc) / T_ln + (dt * G_th * (T_ln - T_amb)) / T_amb =
      Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
  have h_prod_ne : T_ln * T_amb ≠ 0 := mul_ne_zero hT_ln hT_amb
  apply eq_of_mul_right_cancel h_prod_ne
  let A := C_th * (T1 - T0) - q_mc
  let K := dt * G_th
  let D := T_ln - T_amb
  have h_bal' : A + K * D = Q_diss := by
    show (C_th * (T1 - T0) - q_mc) + (dt * G_th) * (T_ln - T_amb) = Q_diss
    rw [mul_assoc dt G_th (T_ln - T_amb)]
    exact h_bal
  have h_cancel_ln : ∀ x : F, (x / T_ln) * (T_ln * T_amb) = x * T_amb := by
    intro x
    rw [← mul_assoc (x / T_ln) T_ln T_amb, div_mul_cancel x hT_ln]
  have h_cancel_amb : ∀ y : F, (y / T_amb) * (T_ln * T_amb) = y * T_ln := by
    intro y
    rw [mul_comm T_ln T_amb, ← mul_assoc (y / T_amb) T_amb T_ln, div_mul_cancel y hT_amb]
  calc (A / T_ln + (K * D) / T_amb) * (T_ln * T_amb)
    _ = (A / T_ln) * (T_ln * T_amb) + ((K * D) / T_amb) * (T_ln * T_amb) :=
        add_mul _ _ _
    _ = A * T_amb + (K * D) * T_ln := by
        rw [h_cancel_ln A, h_cancel_amb (K * D)]
    _ = A * T_amb + (K * D) * (T_amb + D) := by
        have h_sum_T : T_amb + D = T_ln := by
          show T_amb + (T_ln - T_amb) = T_ln
          rw [add_comm T_amb (T_ln - T_amb), sub_add_cancel T_ln T_amb]
        rw [h_sum_T]
    _ = (A * T_amb + (K * D) * T_amb) + K * sq D := by
        unfold sq
        rw [mul_add (K * D) T_amb D,
            ← add_assoc (A * T_amb) ((K * D) * T_amb) ((K * D) * D),
            mul_assoc K D D]
    _ = Q_diss * T_amb + K * sq D := by
        rw [← add_mul A (K * D) T_amb, h_bal']
    _ = (Q_diss / T_ln + (K * sq D) / (T_ln * T_amb)) * (T_ln * T_amb) := by
        rw [add_mul, h_cancel_ln Q_diss, div_mul_cancel (K * sq D) h_prod_ne]

/-- **General Magnetocaloric Clausius Second Law (`cetm_magnetocaloric_clausius_second_law`)**:
    Across ALL `E` coupled thermal nodes, `M` 3-terminal MOSFETs, `T` saturating transformers,
    Barkhausen/Bertotti ferromagnetic cores, Shockley diodes, PTC/NTC thermo-resistors, and
    Chua-Strukov memristors—including arbitrary reversible Curie magnetocaloric spin-lattice
    entropy exchange `-q_mc(e) / T_ln(e)`—total network Clausius entropy production is
    unconditionally non-negative for EVERY `dt ≥ 0`, `0 < T_ln e`, and `0 < T_amb`! -/
theorem cetm_magnetocaloric_clausius_second_law
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt    : (0 : F) ≤ S.dt)
    (hG_th  : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln  : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb : (0 : F) < S.T_amb)
    (hD     : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB     : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc   : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos   : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e)) :
    (0 : F) ≤ finSum E (fun e =>
      (S.C_th e * (S.T_1 e - S.T_0 e) - S.q_mc e) / S.T_ln e +
      (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) := by
  apply finSum_nonneg E
  intro e
  rw [cetm_node_clausius_fourier_identity
        (ne_of_gt (hT_ln e)) (ne_of_gt hT_amb) (S.h_thermal_balance e)]
  have hQ_nn : (0 : F) ≤ S.Q_elec_diss e :=
    cetm_elec_diss_node_nonneg S hdt hD hB hGeddy hExc hMos hMem e
  have h_elec_ent : (0 : F) ≤ S.Q_elec_diss e / S.T_ln e :=
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg hQ_nn (hT_ln e)
  have h_four_num : (0 : F) ≤ S.dt * S.G_th e * sq (S.T_ln e - S.T_amb) :=
    mul_nonneg (mul_nonneg hdt (hG_th e)) (sq_nonneg (S.T_ln e - S.T_amb))
  have h_four_ent :
      (0 : F) ≤ (S.dt * S.G_th e * sq (S.T_ln e - S.T_amb)) / (S.T_ln e * S.T_amb) :=
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg h_four_num (OrderedField.mul_pos (hT_ln e) hT_amb)
  exact add_nonneg h_elec_ent h_four_ent

/-- **Theorem 23.3 (`complete_network_clausius_second_law`)**:
    Across ALL `E` coupled resistive / diode / Barkhausen / Bertotti / 3-terminal MOSFET /
    memristive thermal nodes (`∀ e, q_mc e = 0`) at positive logarithmic-mean temperatures
    `0 < T_ln e` and ambient bath temperature `0 < T_amb`, total network Clausius entropy
    production satisfies the unconditional Second Law of Thermodynamics:
    `0 ≤ finSum E (fun e => (C_th e * (T_1 e - T_0 e)) / T_ln e + (dt * G_th e * (T_ln e - T_amb)) / T_amb)`! -/
theorem complete_network_clausius_second_law
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt    : (0 : F) ≤ S.dt)
    (hG_th  : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln  : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb : (0 : F) < S.T_amb)
    (hq_mc  : ∀ e : Fin E, S.q_mc e = 0)
    (hD     : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB     : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc   : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos   : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e)) :
    (0 : F) ≤ finSum E (fun e =>
      (S.C_th e * (S.T_1 e - S.T_0 e)) / S.T_ln e +
      (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) := by
  have h_gen := cetm_magnetocaloric_clausius_second_law
    S hdt hG_th hT_ln hT_amb hD hB hGeddy hExc hMos hMem
  have h_eq :
      finSum E (fun e =>
        (S.C_th e * (S.T_1 e - S.T_0 e) - S.q_mc e) / S.T_ln e +
        (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) =
      finSum E (fun e =>
        (S.C_th e * (S.T_1 e - S.T_0 e)) / S.T_ln e +
        (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) := by
    apply finSum_congr
    intro e
    rw [hq_mc e, sub_zero]
  rw [h_eq] at h_gen
  exact h_gen

/-- **Strict Network Clausius Irreversibility (`cetm_network_clausius_strict_pos`)**:
    Whenever at least one branch `e0 : Fin E` either dissipates electrical energy (`0 < Q_elec_diss e0`)
    or conducts heat across a finite thermal gradient (`0 < dt`, `0 < G_th e0`, `T_ln e0 ≠ T_amb`),
    total network Clausius entropy production is **strictly positive** (`0 < σ_Clausius`)! -/
theorem cetm_network_clausius_strict_pos
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt    : (0 : F) ≤ S.dt)
    (hG_th  : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln  : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb : (0 : F) < S.T_amb)
    (hq_mc  : ∀ e : Fin E, S.q_mc e = 0)
    (hD     : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB     : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc   : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos   : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (e0     : Fin E)
    (h_act  : (0 : F) < S.Q_elec_diss e0 ∨
              ((0 : F) < S.dt ∧ (0 : F) < S.G_th e0 ∧ S.T_ln e0 ≠ S.T_amb)) :
    (0 : F) < finSum E (fun e =>
      (S.C_th e * (S.T_1 e - S.T_0 e)) / S.T_ln e +
      (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) := by
  apply finSum_pos_of_pos_at E _ ?_ e0 ?_
  · intro e
    have h_id := cetm_node_clausius_fourier_identity
      (ne_of_gt (hT_ln e)) (ne_of_gt hT_amb) (S.h_thermal_balance e)
    rw [hq_mc e, sub_zero] at h_id
    rw [h_id]
    have hQ_nn : (0 : F) ≤ S.Q_elec_diss e :=
      cetm_elec_diss_node_nonneg S hdt hD hB hGeddy hExc hMos hMem e
    exact add_nonneg
      (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg hQ_nn (hT_ln e))
      (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg
        (mul_nonneg (mul_nonneg hdt (hG_th e)) (sq_nonneg (S.T_ln e - S.T_amb)))
        (OrderedField.mul_pos (hT_ln e) hT_amb))
  · have h_id0 := cetm_node_clausius_fourier_identity
      (ne_of_gt (hT_ln e0)) (ne_of_gt hT_amb) (S.h_thermal_balance e0)
    rw [hq_mc e0, sub_zero] at h_id0
    rw [h_id0]
    cases h_act with
    | inl hQ_pos =>
      exact add_pos_of_pos_of_nonneg
        (div_pos hQ_pos (hT_ln e0))
        (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg
          (mul_nonneg (mul_nonneg hdt (hG_th e0)) (sq_nonneg (S.T_ln e0 - S.T_amb)))
          (OrderedField.mul_pos (hT_ln e0) hT_amb))
    | inr hF =>
      have h_neq_diff : S.T_ln e0 - S.T_amb ≠ 0 :=
        fun h0 => hF.2.2 (sub_eq_zero_iff.mp h0)
      have hQ_nn0 : (0 : F) ≤ S.Q_elec_diss e0 :=
        cetm_elec_diss_node_nonneg S hdt hD hB hGeddy hExc hMos hMem e0
      have h_four_pos :
          (0 : F) < (S.dt * S.G_th e0 * sq (S.T_ln e0 - S.T_amb)) / (S.T_ln e0 * S.T_amb) :=
        div_pos
          (OrderedField.mul_pos (OrderedField.mul_pos hF.1 hF.2.1) (sq_pos_of_ne_zero h_neq_diff))
          (OrderedField.mul_pos (hT_ln e0) hT_amb)
      exact add_pos_of_nonneg_of_pos (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg hQ_nn0 (hT_ln e0)) h_four_pos

/-- **Theorem 23.4 (`cetm_gouy_stodola_availability_decay`)**:
    Unifying Theorem 23.1 (First Law) and Theorem 23.3 (Clausius Second Law) at ANY temperatures
    `0 < T_ln e` and `0 < T_amb` (whether above, at, or below ambient!) proves that total
    Electro-Thermo-Magnetic Helmholtz/Gouy-Stodola free availability
    `ΔA := (E_EM_1 + U_Thermal_1) - (E_EM_0 + U_Thermal_0) - T_amb * ΔS_Thermal_Spin`
    decays unconditionally (`ΔA ≤ 0`) in every unforced network (`∀ e, iS_bar e = 0`)! -/
theorem cetm_gouy_stodola_availability_decay
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt      : (0 : F) ≤ S.dt)
    (hG_th    : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln    : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb   : (0 : F) < S.T_amb)
    (hD       : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB       : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy   : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc     : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos     : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem     : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    ((cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
      cetmStoredThermal S.C_th S.T_1) -
     (cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
      cetmStoredThermal S.C_th S.T_0)) -
    S.T_amb * finSum E (fun e => (S.C_th e * (S.T_1 e - S.T_0 e) - S.q_mc e) / S.T_ln e) ≤ 0 := by
  let DE :=
    (cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
     cetmStoredThermal S.C_th S.T_1) -
    (cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
     cetmStoredThermal S.C_th S.T_0)
  let DS := finSum E (fun e => (S.C_th e * (S.T_1 e - S.T_0 e) - S.q_mc e) / S.T_ln e)
  let SIG := finSum E (fun e =>
    (S.C_th e * (S.T_1 e - S.T_0 e) - S.q_mc e) / S.T_ln e +
    (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb)
  have h_sig_nn : (0 : F) ≤ SIG :=
    cetm_magnetocaloric_clausius_second_law S hdt hG_th hT_ln hT_amb hD hB hGeddy hExc hMos hMem
  have h_tamb_ne : S.T_amb ≠ 0 := ne_of_gt hT_amb
  have h_tamb_sig : S.T_amb * SIG = S.T_amb * DS + cetmStepAmbientSink S := by
    unfold SIG DS cetmStepAmbientSink
    rw [finSum_add, mul_add]
    have h_sink_cancel :
        S.T_amb * finSum E (fun e => (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) =
          S.dt * finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb)) := by
      rw [mul_finSum E S.T_amb, mul_finSum E S.dt]
      apply finSum_congr
      intro e
      rw [mul_div_cancel_left _ h_tamb_ne, mul_assoc S.dt (S.G_th e) (S.T_ln e - S.T_amb)]
    rw [h_sink_cancel]
  have h_src0 : cetmStepSourceWork S = 0 := by
    unfold cetmStepSourceWork
    have h0 : finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e) = 0 := by
      calc finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_src e, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_first : (DE + cetmStepAmbientSink S) + cetmStepRad2D S = 0 :=
    (complete_electrothermomagnetic_conservation S).trans h_src0
  have h_gouy : (DE - S.T_amb * DS) + (S.T_amb * SIG + cetmStepRad2D S) = 0 := by
    calc (DE - S.T_amb * DS) + (S.T_amb * SIG + cetmStepRad2D S)
      _ = ((DE - S.T_amb * DS) + (S.T_amb * DS + cetmStepAmbientSink S)) + cetmStepRad2D S := by
          rw [h_tamb_sig, ← add_assoc (DE - S.T_amb * DS) (S.T_amb * DS + cetmStepAmbientSink S) (cetmStepRad2D S)]
      _ = (((DE - S.T_amb * DS) + S.T_amb * DS) + cetmStepAmbientSink S) + cetmStepRad2D S := by
          rw [← add_assoc (DE - S.T_amb * DS) (S.T_amb * DS) (cetmStepAmbientSink S)]
      _ = (DE + cetmStepAmbientSink S) + cetmStepRad2D S := by
          rw [sub_add_cancel DE (S.T_amb * DS)]
      _ = 0 := h_first
  have h_neg : -(DE - S.T_amb * DS) = S.T_amb * SIG + cetmStepRad2D S :=
    (eq_neg_of_add_eq_zero h_gouy).symm
  have h_rhs_nn : (0 : F) ≤ S.T_amb * SIG + cetmStepRad2D S :=
    add_nonneg (mul_nonneg (le_of_lt hT_amb) h_sig_nn) S.h_rad2d_nonneg
  rw [← h_neg] at h_rhs_nn
  exact nonpos_of_neg_nonneg h_rhs_nn

end CompleteElectroThermoMagneticNetworkModule


/-! ## Module 24: Quantum Superconducting Josephson Junctions, Trigonometric Secant Laws, & SQUID Fluxoid Quantization -/

section QuantumJosephsonFluxoidModule

variable {F : Type u} [OrderedField F]

/-- Algebraic quantum-phase trigonometric tunneling law over any `OrderedField F` (zero calculus or
    transcendental imports assumed!):
    1. Unit-circle Cooper-pair phase normalization: `sinJ(φ)² + cosJ(φ)² = 1`,
    2. Ground-state phase reference: `sinJ(0) = 0`, `cosJ(0) = 1`,
    3. Equilibrium diagonal secant consistency: `sincHalfDiff(φ, φ) = 1`,
    4. Exact trigonometric secant law `(1 - cosJ φ₁) - (1 - cosJ φ₀) = sinJ((φ₀ + φ₁)/2) · sincHalfDiff(φ₀, φ₁) · (φ₁ - φ₀)`. -/
structure JosephsonTrigLaw (F : Type u) [OrderedField F] where
  sinJ : F → F
  cosJ : F → F
  sincHalfDiff : F → F → F
  pythagoras : ∀ phi : F, sq (sinJ phi) + sq (cosJ phi) = 1
  sin_zero : sinJ 0 = 0
  cos_zero : cosJ 0 = 1
  sinc_diag : ∀ phi : F, sincHalfDiff phi phi = 1
  cos_diff_secant : ∀ phi0 phi1 : F,
    (1 - cosJ phi1) - (1 - cosJ phi0) =
      (sinJ ((phi0 + phi1) / (1 + 1)) * sincHalfDiff phi0 phi1) * (phi1 - phi0)

/-- Helper: strict positivity `0 < (1 + 1) + (1 + 1) + sq phi` in any `OrderedField F`. -/
private theorem jj_wrat_denom_pos (phi : F) :
    (0 : F) < ((1 + 1) + (1 + 1)) + sq phi := by
  have h2 : (0 : F) < 1 + 1 := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have h4 : (0 : F) < (1 + 1) + (1 + 1) := add_pos h2 h2
  exact add_pos_of_pos_of_nonneg h4 (sq_nonneg phi)

/-- Helper: `((1 + 1) + (1 + 1)) * (a / (1 + 1)) = (1 + 1) * a`. -/
private theorem jj_wrat_four_mul_half (a : F) :
    ((1 + 1) + (1 + 1)) * (a / (1 + 1)) = (1 + 1) * a := by
  have h2_ne : ((1 : F) + 1) ≠ 0 := two_ne_zero
  calc ((1 + 1) + (1 + 1)) * (a / (1 + 1))
    _ = ((1 + 1) * (1 + 1)) * (a / (1 + 1)) := by
        rw [add_mul 1 1 (1 + 1), one_mul]
    _ = (1 + 1) * ((a / (1 + 1)) * (1 + 1)) := by
        rw [mul_assoc, mul_comm (1 + 1) (a / (1 + 1))]
    _ = (1 + 1) * a := by rw [div_mul_cancel a h2_ne]

/-- Constructive **non-periodic rational stereographic half-angle parameterization**
    (`t = tan(φ/2)` algebraic surrogate) proving `JosephsonTrigLaw F` is inhabited over every
    `OrderedField F` with `DecidableEq F` (zero axioms; replaces the degenerate `(0, 1)` constant
    witness). Uses `c4 = 4`:
    `sinJ(φ) = 4φ / (4 + φ²)`, `cosJ(φ) = (4 - φ²) / (4 + φ²)`.
    Note: this rational stereographic model is **non-periodic** and is distinct from the
    `2π`-periodic continuum `realSin`/`realCos` `RealJosephsonTrigLaw` in `ConstructiveTrig.lean`. -/
def jjWeierstrassRationalJosephsonTrigLaw [DecidableEq F] : JosephsonTrigLaw F where
  sinJ := fun phi => (((1 + 1) + (1 + 1)) * phi) / (((1 + 1) + (1 + 1)) + sq phi)
  cosJ := fun phi => (((1 + 1) + (1 + 1)) - sq phi) / (((1 + 1) + (1 + 1)) + sq phi)
  sincHalfDiff := fun phi0 phi1 =>
    match decEq phi0 phi1 with
    | isTrue _ => 1
    | isFalse _ =>
      let c4 : F := (1 + 1) + (1 + 1)
      (c4 * (c4 + sq ((phi0 + phi1) / (1 + 1)))) / ((c4 + sq phi0) * (c4 + sq phi1))
  pythagoras := fun phi => by
    let c4 : F := (1 + 1) + (1 + 1)
    let D : F := c4 + sq phi
    have hD_ne : D ≠ 0 := ne_of_gt (jj_wrat_denom_pos phi)
    have hDD_ne : D * D ≠ 0 := mul_ne_zero hD_ne hD_ne
    apply eq_of_mul_right_cancel hDD_ne
    have h_sq_div : ∀ a : F, sq (a / D) * (D * D) = sq a := by
      intro a
      unfold sq
      calc ((a / D) * (a / D)) * (D * D)
        _ = ((a / D) * D) * ((a / D) * D) := mul_mul_mul_comm (a / D) (a / D) D D
        _ = a * a := by rw [div_mul_cancel a hD_ne]
    rw [add_mul, h_sq_div (c4 * phi), h_sq_div (c4 - sq phi), one_mul]
    show sq (c4 * phi) + sq (c4 - sq phi) = (c4 + sq phi) * (c4 + sq phi)
    have h_c4_sq : sq (c4 * phi) = ((c4 * sq phi) + (c4 * sq phi)) + ((c4 * sq phi) + (c4 * sq phi)) := by
      unfold sq
      calc (c4 * phi) * (c4 * phi)
        _ = (c4 * c4) * (phi * phi) := mul_mul_mul_comm c4 phi c4 phi
        _ = c4 * (c4 * (phi * phi)) := mul_assoc c4 c4 (phi * phi)
        _ = ((1 + 1) + (1 + 1)) * (c4 * (phi * phi)) := rfl
        _ = (1 + 1) * (c4 * (phi * phi)) + (1 + 1) * (c4 * (phi * phi)) :=
            add_mul (1 + 1) (1 + 1) (c4 * (phi * phi))
        _ = ((c4 * (phi * phi)) + (c4 * (phi * phi))) +
            ((c4 * (phi * phi)) + (c4 * (phi * phi))) := by
            rw [add_mul 1 1 (c4 * (phi * phi)), one_mul]
    let x : F := sq phi
    have h_expand_l : (c4 - x) * (c4 - x) = (c4 * c4 - c4 * x) - (c4 * x - x * x) := by
      rw [mul_sub (c4 - x) c4 x, sub_mul c4 x c4, sub_mul c4 x x, mul_comm x c4]
    have h_expand_r : (c4 + x) * (c4 + x) = (c4 * c4 + c4 * x) + (c4 * x + x * x) := by
      rw [mul_add (c4 + x) c4 x, add_mul c4 x c4, add_mul c4 x x, mul_comm x c4]
    have h_pair : (c4 * x + c4 * x) + (c4 * x + c4 * x) + ((c4 * c4 - c4 * x) - (c4 * x - x * x)) =
        (c4 * c4 + c4 * x) + (c4 * x + x * x) := by
      let A := c4 * c4
      let B := c4 * x
      let C := x * x
      show ((B + B) + (B + B)) + ((A - B) - (B - C)) = (A + B) + (B + C)
      have h1 : (A - B) + (B + B) = A + B := by
        rw [← add_assoc (A - B) B B, sub_add_cancel A B]
      have h2 : (B + B) - (B - C) = B + C := by
        have hs : (B + C) + (B - C) = B + B := by
          calc (B + C) + (B - C)
            _ = (B + C) + (B + (-C)) := by rw [sub_eq_add_neg B C]
            _ = (B + B) + (C + (-C)) := add_add_add_comm B C B (-C)
            _ = B + B := by rw [add_neg_cancel, add_zero]
        rw [← hs, add_sub_cancel (B + C) (B - C)]
      calc ((B + B) + (B + B)) + ((A - B) - (B - C))
        _ = ((B + B) + (B + B)) + ((A - B) + (-(B - C))) := by
            rw [sub_eq_add_neg (A - B) (B - C)]
        _ = ((B + B) + (A - B)) + ((B + B) + (-(B - C))) :=
            add_add_add_comm (B + B) (B + B) (A - B) (-(B - C))
        _ = ((A - B) + (B + B)) + ((B + B) - (B - C)) := by
            rw [add_comm (B + B) (A - B), ← sub_eq_add_neg (B + B) (B - C)]
        _ = (A + B) + (B + C) := by rw [h1, h2]
    show sq (c4 * phi) + (c4 - x) * (c4 - x) = (c4 + x) * (c4 + x)
    rw [h_c4_sq, h_expand_l, h_expand_r]
    exact h_pair
  sin_zero := by
    have h4_ne : ((1 : F) + 1) + (1 + 1) ≠ 0 := by
      have h2 : (0 : F) < 1 + 1 := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
      exact ne_of_gt (add_pos h2 h2)
    show (((1 + 1) + (1 + 1)) * 0) / (((1 + 1) + (1 + 1)) + sq 0) = 0
    have h0 : sq (0 : F) = 0 := mul_zero 0
    rw [mul_zero, h0, add_zero, div_eq_mul_inv, zero_mul]
  cos_zero := by
    have h4_ne : ((1 : F) + 1) + (1 + 1) ≠ 0 := by
      have h2 : (0 : F) < 1 + 1 := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
      exact ne_of_gt (add_pos h2 h2)
    show (((1 + 1) + (1 + 1)) - sq 0) / (((1 + 1) + (1 + 1)) + sq 0) = 1
    have h0 : sq (0 : F) = 0 := mul_zero 0
    rw [h0, sub_zero, add_zero, div_eq_mul_inv, mul_inv_cancel h4_ne]
  sinc_diag := fun phi => by
    dsimp only []
    match decEq phi phi with
    | isTrue _ => rfl
    | isFalse hne => exact False.elim (hne rfl)
  cos_diff_secant := fun phi0 phi1 => by
    dsimp only []
    match decEq phi0 phi1 with
    | isTrue heq =>
      dsimp only []
      rw [mul_one]
      have hs0 : phi1 - phi0 = 0 := by rw [heq, sub_self]
      have hs1 : (1 - (((1 + 1) + (1 + 1)) - sq phi1) / (((1 + 1) + (1 + 1)) + sq phi1)) -
                 (1 - (((1 + 1) + (1 + 1)) - sq phi0) / (((1 + 1) + (1 + 1)) + sq phi0)) = 0 := by
        rw [heq, sub_self]
      rw [hs0, hs1, mul_zero]
    | isFalse _ =>
      let c4 : F := (1 + 1) + (1 + 1)
      let D0 : F := c4 + sq phi0
      let D1 : F := c4 + sq phi1
      let mid : F := (phi0 + phi1) / (1 + 1)
      let Dm : F := c4 + sq mid
      have hD0_ne : D0 ≠ 0 := ne_of_gt (jj_wrat_denom_pos phi0)
      have hD1_ne : D1 ≠ 0 := ne_of_gt (jj_wrat_denom_pos phi1)
      have hDm_ne : Dm ≠ 0 := ne_of_gt (jj_wrat_denom_pos mid)
      have hD01_ne : D0 * D1 ≠ 0 := mul_ne_zero hD0_ne hD1_ne
      have h_one_sub : ∀ phi : F, 1 - (c4 - sq phi) / (c4 + sq phi) = ((1 + 1) * sq phi) / (c4 + sq phi) := by
        intro phi
        have hD_ne : c4 + sq phi ≠ 0 := ne_of_gt (jj_wrat_denom_pos phi)
        apply eq_of_mul_right_cancel hD_ne
        rw [sub_mul, one_mul, div_mul_cancel (c4 - sq phi) hD_ne,
            div_mul_cancel ((1 + 1) * sq phi) hD_ne]
        have hs : (sq phi + sq phi) + (c4 - sq phi) = c4 + sq phi := by
          rw [add_comm (sq phi + sq phi) (c4 - sq phi), ← add_assoc (c4 - sq phi) (sq phi) (sq phi),
              sub_add_cancel]
        rw [← hs, add_sub_cancel (sq phi + sq phi) (c4 - sq phi), add_mul 1 1 (sq phi), one_mul]
      have h_lhs :
          ((1 - (c4 - sq phi1) / D1) - (1 - (c4 - sq phi0) / D0)) * (D0 * D1) =
            ((1 + 1) * c4) * (sq phi1 - sq phi0) := by
        rw [h_one_sub phi1, h_one_sub phi0, sub_mul]
        have h1 : (((1 + 1) * sq phi1) / D1) * (D0 * D1) = ((1 + 1) * sq phi1) * D0 := by
          rw [mul_comm D0 D1, ← mul_assoc (((1 + 1) * sq phi1) / D1) D1 D0,
              div_mul_cancel ((1 + 1) * sq phi1) hD1_ne]
        have h0 : (((1 + 1) * sq phi0) / D0) * (D0 * D1) = ((1 + 1) * sq phi0) * D1 := by
          rw [← mul_assoc (((1 + 1) * sq phi0) / D0) D0 D1,
              div_mul_cancel ((1 + 1) * sq phi0) hD0_ne]
        have h_core : sq phi1 * D0 - sq phi0 * D1 = c4 * (sq phi1 - sq phi0) := by
          show sq phi1 * (c4 + sq phi0) - sq phi0 * (c4 + sq phi1) = c4 * (sq phi1 - sq phi0)
          calc sq phi1 * (c4 + sq phi0) - sq phi0 * (c4 + sq phi1)
            _ = (sq phi1 * c4 + sq phi1 * sq phi0) - (sq phi0 * c4 + sq phi0 * sq phi1) := by
                rw [mul_add (sq phi1) c4 (sq phi0), mul_add (sq phi0) c4 (sq phi1)]
            _ = (sq phi1 * c4 + sq phi1 * sq phi0) - (sq phi0 * c4 + sq phi1 * sq phi0) := by
                rw [mul_comm (sq phi0) (sq phi1)]
            _ = (sq phi1 * c4 - sq phi0 * c4) + (sq phi1 * sq phi0 - sq phi1 * sq phi0) :=
                (sub_add_sub_comm (sq phi1 * c4) (sq phi0 * c4) (sq phi1 * sq phi0) (sq phi1 * sq phi0)).symm
            _ = sq phi1 * c4 - sq phi0 * c4 := by rw [sub_self, add_zero]
            _ = c4 * (sq phi1 - sq phi0) := by
                rw [mul_comm (sq phi1) c4, mul_comm (sq phi0) c4, ← mul_sub c4 (sq phi1) (sq phi0)]
        rw [h1, h0, mul_assoc (1 + 1) (sq phi1) D0, mul_assoc (1 + 1) (sq phi0) D1,
            ← mul_sub (1 + 1) (sq phi1 * D0) (sq phi0 * D1), h_core, ← mul_assoc (1 + 1) c4 (sq phi1 - sq phi0)]
      have h_rhs :
          (((c4 * mid) / Dm * ((c4 * Dm) / (D0 * D1))) * (phi1 - phi0)) * (D0 * D1) =
            ((1 + 1) * c4) * (sq phi1 - sq phi0) := by
        have h_prod : (c4 * mid) / Dm * ((c4 * Dm) / (D0 * D1)) = (c4 * (c4 * mid)) / (D0 * D1) := by
          apply eq_of_mul_right_cancel hD01_ne
          rw [mul_assoc, div_mul_cancel (c4 * Dm) hD01_ne, div_mul_cancel (c4 * (c4 * mid)) hD01_ne,
              mul_comm c4 Dm, ← mul_assoc ((c4 * mid) / Dm) Dm c4, div_mul_cancel (c4 * mid) hDm_ne,
              mul_comm (c4 * mid) c4]
        rw [h_prod]
        calc (((c4 * (c4 * mid)) / (D0 * D1)) * (phi1 - phi0)) * (D0 * D1)
          _ = (((c4 * (c4 * mid)) / (D0 * D1)) * (D0 * D1)) * (phi1 - phi0) := by
              rw [mul_assoc, mul_comm (phi1 - phi0) (D0 * D1), ← mul_assoc]
          _ = (c4 * (c4 * mid)) * (phi1 - phi0) := by
              rw [div_mul_cancel (c4 * (c4 * mid)) hD01_ne]
          _ = (c4 * ((1 + 1) * (phi0 + phi1))) * (phi1 - phi0) := by
              rw [jj_wrat_four_mul_half (phi0 + phi1)]
          _ = ((1 + 1) * c4) * ((phi1 - phi0) * (phi1 + phi0)) := by
              rw [← mul_assoc c4 (1 + 1) (phi0 + phi1), mul_comm c4 (1 + 1),
                  mul_assoc ((1 + 1) * c4) (phi0 + phi1) (phi1 - phi0),
                  mul_comm (phi0 + phi1) (phi1 - phi0), add_comm phi0 phi1]
          _ = ((1 + 1) * c4) * (sq phi1 - sq phi0) := by
              have hdos : (phi1 - phi0) * (phi1 + phi0) = sq phi1 - sq phi0 := by
                unfold sq
                calc (phi1 - phi0) * (phi1 + phi0)
                  _ = (phi1 - phi0) * phi1 + (phi1 - phi0) * phi0 := mul_add (phi1 - phi0) phi1 phi0
                  _ = (phi1 * phi1 - phi0 * phi1) + (phi1 * phi0 - phi0 * phi0) := by rw [sub_mul, sub_mul]
                  _ = (phi1 * phi1 - phi1 * phi0) + (phi1 * phi0 - phi0 * phi0) := by rw [mul_comm phi0 phi1]
                  _ = phi1 * phi1 - phi0 * phi0 := sub_add_sub_cancel (phi1 * phi1) (phi1 * phi0) (phi0 * phi0)
              rw [hdos]
      apply eq_of_mul_right_cancel hD01_ne
      exact h_lhs.trans h_rhs.symm

/-- Strict non-degeneracy witness for `jjWeierstrassRationalJosephsonTrigLaw`:
    at `φ = 2`, `sinJ(2) = 1 ≠ 0` (eliminating any degenerate constant `(0, 1)` interpretation). -/
theorem jjWeierstrassRationalJosephsonTrigLaw_nondegenerate [DecidableEq F] :
    (jjWeierstrassRationalJosephsonTrigLaw (F := F)).sinJ (1 + 1) = 1 ∧
    (jjWeierstrassRationalJosephsonTrigLaw (F := F)).sinJ (1 + 1) ≠ 0 := by
  have h2_pos : (0 : F) < 1 + 1 := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have h4_pos : (0 : F) < (1 + 1) + (1 + 1) := add_pos h2_pos h2_pos
  have h8_ne : (((1 : F) + 1) + (1 + 1)) + (((1 : F) + 1) + (1 + 1)) ≠ 0 :=
    ne_of_gt (add_pos h4_pos h4_pos)
  have h_sq2 : sq ((1 : F) + 1) = ((1 : F) + 1) + (1 + 1) := by
    unfold sq
    rw [add_mul 1 1 (1 + 1), one_mul]
  have h_val : (jjWeierstrassRationalJosephsonTrigLaw (F := F)).sinJ (1 + 1) = 1 := by
    show ((((1 : F) + 1) + (1 + 1)) * (1 + 1)) / ((((1 : F) + 1) + (1 + 1)) + sq (1 + 1)) = 1
    rw [h_sq2, mul_add (((1 : F) + 1) + (1 + 1)) 1 1, mul_one, div_eq_mul_inv, mul_inv_cancel h8_ne]
  exact ⟨h_val, by rw [h_val]; exact ne_of_gt OrderedField.zero_lt_one⟩

/-- Exact stereographic domain characterization for the non-periodic rational half-angle witness
    `jjWeierstrassRationalJosephsonTrigLaw`:
    1. Unit-circle normalization `sinJ(φ)² + cosJ(φ)² = 1` for all `φ : F`,
    2. Equator/pole hits at `φ = ±2`: `cosJ(2) = 0 ∧ sinJ(2) = 1 ∧ cosJ(-2) = 0 ∧ sinJ(-2) = -1`,
    3. Strict interior bound: `sinJ(φ)² < 1` whenever `φ ≠ 2` and `φ ≠ -2` (making the
       non-periodicity explicit: the stereographic map never repeats `±1` for any other `φ : F`). -/
theorem jjWeierstrass_stereographic_unit_circle_and_poles [DecidableEq F] :
    let J := jjWeierstrassRationalJosephsonTrigLaw (F := F)
    (∀ phi : F, sq (J.sinJ phi) + sq (J.cosJ phi) = 1) ∧
    (J.cosJ (1 + 1) = 0 ∧ J.sinJ (1 + 1) = 1 ∧
     J.cosJ (-(1 + 1)) = 0 ∧ J.sinJ (-(1 + 1)) = -1) ∧
    (∀ phi : F, phi ≠ (1 + 1) → phi ≠ -((1 + 1)) → sq (J.sinJ phi) < 1) := by
  intro J
  have h2_pos : (0 : F) < 1 + 1 := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have h4_pos : (0 : F) < (1 + 1) + (1 + 1) := add_pos h2_pos h2_pos
  have h8_ne : (((1 : F) + 1) + (1 + 1)) + (((1 : F) + 1) + (1 + 1)) ≠ 0 :=
    ne_of_gt (add_pos h4_pos h4_pos)
  have h_sq2 : sq ((1 : F) + 1) = ((1 : F) + 1) + (1 + 1) := by
    unfold sq
    rw [add_mul 1 1 (1 + 1), one_mul]
  have h_sq_neg2 : sq (-((1 : F) + 1)) = ((1 : F) + 1) + (1 + 1) := by
    unfold sq
    rw [neg_mul_neg]
    exact h_sq2
  have h_sin2 : J.sinJ (1 + 1) = 1 := (jjWeierstrassRationalJosephsonTrigLaw_nondegenerate (F := F)).1
  have h_cos2 : J.cosJ (1 + 1) = 0 := by
    show ((((1 : F) + 1) + (1 + 1)) - sq (1 + 1)) / ((((1 : F) + 1) + (1 + 1)) + sq (1 + 1)) = 0
    rw [h_sq2, sub_self, div_eq_mul_inv, zero_mul]
  have h_cos_neg2 : J.cosJ (-(1 + 1)) = 0 := by
    show ((((1 : F) + 1) + (1 + 1)) - sq (-(1 + 1))) / ((((1 : F) + 1) + (1 + 1)) + sq (-(1 + 1))) = 0
    rw [h_sq_neg2, sub_self, div_eq_mul_inv, zero_mul]
  have h_sin_neg2 : J.sinJ (-(1 + 1)) = -1 := by
    show ((((1 : F) + 1) + (1 + 1)) * (-(1 + 1))) / ((((1 : F) + 1) + (1 + 1)) + sq (-(1 + 1))) = -1
    rw [h_sq_neg2, mul_neg, mul_add (((1 : F) + 1) + (1 + 1)) 1 1, mul_one,
        div_eq_mul_inv, neg_mul, mul_inv_cancel h8_ne]
  have h_interior : ∀ phi : F, phi ≠ (1 + 1) → phi ≠ -((1 + 1)) → sq (J.sinJ phi) < 1 := by
    intro phi hne_pos hne_neg
    have hpyth : sq (J.sinJ phi) + sq (J.cosJ phi) = 1 := J.pythagoras phi
    have hcos_ne : J.cosJ phi ≠ 0 := by
      intro hzero
      have hD_ne : ((1 : F) + 1) + (1 + 1) + sq phi ≠ 0 := ne_of_gt (jj_wrat_denom_pos phi)
      have hnum_zero : ((1 : F) + 1) + (1 + 1) - sq phi = 0 := by
        have hm := congrArg (fun x => x * (((1 : F) + 1) + (1 + 1) + sq phi)) hzero
        dsimp only [] at hm
        rw [zero_mul] at hm
        have hshow : J.cosJ phi = (((1 : F) + 1) + (1 + 1) - sq phi) / (((1 : F) + 1) + (1 + 1) + sq phi) := rfl
        rw [hshow, div_mul_cancel _ hD_ne] at hm
        exact hm
      have hsq_eq : sq phi = sq ((1 : F) + 1) := by
        rw [h_sq2]
        exact (sub_eq_zero_iff.mp hnum_zero).symm
      have hdiff : (phi - (1 + 1)) * (phi + (1 + 1)) = 0 := by
        have heq : (phi - (1 + 1)) * (phi + (1 + 1)) = sq phi - sq ((1 : F) + 1) := by
          unfold sq
          let a := phi * phi
          let b := phi * (1 + 1)
          let c : F := ((1 : F) + 1) * (1 + 1)
          have h1 : (phi - (1 + 1)) * (phi + (1 + 1)) = (a - b) + (b - c) := by
            rw [mul_add, sub_mul, sub_mul, mul_comm (1 + 1) phi]
          rw [h1, sub_eq_add_neg a b, sub_eq_add_neg b c, add_assoc,
              ← add_assoc (-b) b (-c), neg_add_cancel, zero_add, ← sub_eq_add_neg]
        rw [heq, hsq_eq, sub_self]
      have h_f1 : phi - (1 + 1) ≠ 0 := fun h => hne_pos (sub_eq_zero_iff.mp h)
      have h_f2 : phi + (1 + 1) ≠ 0 := fun h => hne_neg (by
        have := congrArg (fun x => x + (-((1 : F) + 1))) h
        dsimp only [] at this
        rw [add_assoc, add_neg_cancel, add_zero, zero_add] at this
        exact this)
      exact mul_ne_zero h_f1 h_f2 hdiff
    have hcos_pos : (0 : F) < sq (J.cosJ phi) := sq_pos_of_ne_zero hcos_ne
    have hlt : sq (J.sinJ phi) + 0 < sq (J.sinJ phi) + sq (J.cosJ phi) :=
      OrderedField.add_lt_add_left hcos_pos (sq (J.sinJ phi))
    rw [add_zero, hpyth] at hlt
    exact hlt
  exact ⟨J.pythagoras, ⟨h_cos2, h_sin2, h_cos_neg2, h_sin_neg2⟩, h_interior⟩

/-- Projective line `ℙ¹(F)` for the `c₄ = 4` Weierstrass half-angle tangent parameterization
    `t = 2 tan(φ / 2)`, with `infinity` representing the exact `φ = π` pole (`sin = 0, cos = -1`). -/
inductive JosProjLine (F : Type u)
  | finite (t : F)
  | infinity

/-- Projective sine map extending `sinJ(t) = 4t / (4 + t²)` to `∞ ↦ 0` (`sin π = 0`). -/
def m24ProjSin (p : JosProjLine F) : F :=
  match p with
  | .finite t => (((1 + 1) + (1 + 1)) * t) / (((1 + 1) + (1 + 1)) + sq t)
  | .infinity => 0

/-- Projective cosine map extending `cosJ(t) = (4 - t²) / (4 + t²)` to `∞ ↦ -1` (`cos π = -1`). -/
def m24ProjCos (p : JosProjLine F) : F :=
  match p with
  | .finite t => (((1 + 1) + (1 + 1)) - sq t) / (((1 + 1) + (1 + 1)) + sq t)
  | .infinity => -1

/-- Exact projective half-angle tangent group addition `t₁ ⊕ t₂ = 4(t₁ + t₂) / (4 - t₁ t₂)`
    (equivalent to `tan((φ₁+φ₂)/2) = (u₁+u₂)/(1-u₁u₂)` under `t = 2u`), sending the pole
    `4 - t₁ t₂ = 0` to `infinity` (`φ₁ + φ₂ = π`). -/
def m24ProjAdd [DecidableEq F] (p₁ p₂ : JosProjLine F) : JosProjLine F :=
  let c4 : F := (1 + 1) + (1 + 1)
  match p₁, p₂ with
  | .finite t₁, .finite t₂ =>
    if c4 - t₁ * t₂ = 0 then .infinity
    else .finite ((c4 * (t₁ + t₂)) / (c4 - t₁ * t₂))
  | .finite t₁, .infinity =>
    if t₁ = 0 then .infinity else .finite ((-c4) / t₁)
  | .infinity, .finite t₂ =>
    if t₂ = 0 then .infinity else .finite ((-c4) / t₂)
  | .infinity, .infinity => .finite 0

private theorem jos_proj_pyth (t : F) :
    sq (m24ProjSin (.finite t)) + sq (m24ProjCos (.finite t)) = 1 := by
  dsimp only [m24ProjSin, m24ProjCos]
  let c4 : F := (1 + 1) + (1 + 1)
  let D : F := c4 + sq t
  have hD_ne : D ≠ 0 := ne_of_gt (jj_wrat_denom_pos t)
  have hDD_ne : D * D ≠ 0 := mul_ne_zero hD_ne hD_ne
  apply eq_of_mul_right_cancel hDD_ne
  have h_sq_div : ∀ a : F, sq (a / D) * (D * D) = sq a := fun a => by
    unfold sq
    calc ((a / D) * (a / D)) * (D * D)
      _ = ((a / D) * D) * ((a / D) * D) := mul_mul_mul_comm _ _ _ _
      _ = a * a := by rw [div_mul_cancel a hD_ne]
  rw [add_mul, h_sq_div (c4 * t), h_sq_div (c4 - sq t), one_mul]
  let x : F := sq t
  have h_c4_sq : sq (c4 * t) = ((c4 * x) + (c4 * x)) + ((c4 * x) + (c4 * x)) := by
    unfold sq
    calc (c4 * t) * (c4 * t)
      _ = (c4 * c4) * (t * t) := mul_mul_mul_comm c4 t c4 t
      _ = c4 * (c4 * (t * t)) := mul_assoc c4 c4 (t * t)
      _ = ((1 + 1) + (1 + 1)) * (c4 * (t * t)) := rfl
      _ = (1 + 1) * (c4 * (t * t)) + (1 + 1) * (c4 * (t * t)) := add_mul _ _ _
      _ = ((c4 * (t * t)) + (c4 * (t * t))) + ((c4 * (t * t)) + (c4 * (t * t))) := by
          rw [add_mul 1 1, one_mul]
  rw [h_c4_sq]
  show ((c4 * x + c4 * x) + (c4 * x + c4 * x)) + (c4 - x) * (c4 - x) = (c4 + x) * (c4 + x)
  have h_el : (c4 - x) * (c4 - x) = (c4 * c4 - c4 * x) - (c4 * x - x * x) := by
    rw [mul_sub, sub_mul, sub_mul, mul_comm x c4]
  have h_er : (c4 + x) * (c4 + x) = (c4 * c4 + c4 * x) + (c4 * x + x * x) := by
    rw [add_mul c4 x (c4 + x), mul_add c4 c4 x, mul_add x c4 x, mul_comm x c4]
  rw [h_el, h_er]
  let A := c4 * c4
  let B := c4 * x
  let C := x * x
  show ((B + B) + (B + B)) + ((A - B) - (B - C)) = (A + B) + (B + C)
  calc ((B + B) + (B + B)) + ((A - B) - (B - C))
    _ = (B + B) + ((B + B) + ((A - B) + (-(B - C)))) := by
        rw [add_assoc, sub_eq_add_neg (A - B) (B - C)]
    _ = (B + B) + (((B + B) + (-(B - C))) + (A - B)) := by
        rw [add_comm (A - B) (-(B - C)), ← add_assoc (B + B) (-(B - C)) (A - B)]
    _ = (B + B) + ((A - B) + ((B + B) - (B - C))) := by
        rw [← sub_eq_add_neg (B + B) (B - C), add_comm ((B + B) - (B - C)) (A - B)]
    _ = ((B + B) + (A - B)) + ((B + B) - (B - C)) := (add_assoc _ _ _).symm
    _ = (A + B) + (B + C) := by
        have h1 : (B + B) + (A - B) = A + B := by
          rw [add_comm (B + B), ← add_assoc (A - B) B B, sub_add_cancel]
        have h2 : (B + B) - (B - C) = B + C := by
          rw [sub_eq_add_neg, neg_sub, add_assoc, sub_eq_add_neg,
              add_comm C (-B), ← add_assoc B (-B) C, add_neg_cancel, zero_add]
        rw [h1, h2]

private theorem jos_proj_add_finite_aux
    (t₁ t₂ : F) (h_den : (((1 : F) + 1) + (1 + 1)) - t₁ * t₂ ≠ 0) :
    let c4 : F := (1 + 1) + (1 + 1)
    let t₁₂ : F := (c4 * (t₁ + t₂)) / (c4 - t₁ * t₂)
    m24ProjSin (.finite t₁₂) =
      m24ProjSin (.finite t₁) * m24ProjCos (.finite t₂) +
      m24ProjCos (.finite t₁) * m24ProjSin (.finite t₂) ∧
    m24ProjCos (.finite t₁₂) =
      m24ProjCos (.finite t₁) * m24ProjCos (.finite t₂) -
      m24ProjSin (.finite t₁) * m24ProjSin (.finite t₂) := by
  dsimp only [m24ProjSin, m24ProjCos]
  let c4 : F := (1 + 1) + (1 + 1)
  let N : F := c4 * (t₁ + t₂)
  let K : F := c4 - t₁ * t₂
  let D₁ : F := c4 + sq t₁
  let D₂ : F := c4 + sq t₂
  have hD₁_ne : D₁ ≠ 0 := ne_of_gt (jj_wrat_denom_pos t₁)
  have hD₂_ne : D₂ ≠ 0 := ne_of_gt (jj_wrat_denom_pos t₂)
  have hD₁₂_ne : D₁ * D₂ ≠ 0 := mul_ne_zero hD₁_ne hD₂_ne
  have hK_ne : K ≠ 0 := h_den
  have h_c4_pos : (0 : F) < c4 :=
    add_pos (add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one)
            (add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one)
  have h_c4_ne : c4 ≠ 0 := ne_of_gt h_c4_pos
  have h_sq_K : sq K = c4 * c4 - (c4 * (t₁ * t₂) + c4 * (t₁ * t₂)) + sq t₁ * sq t₂ := by
    unfold sq K
    calc (c4 - t₁ * t₂) * (c4 - t₁ * t₂)
      _ = (c4 - t₁ * t₂) * c4 - (c4 - t₁ * t₂) * (t₁ * t₂) := mul_sub _ _ _
      _ = (c4 * c4 - c4 * (t₁ * t₂)) - (c4 * (t₁ * t₂) - (t₁ * t₁) * (t₂ * t₂)) := by
          rw [sub_mul, sub_mul, mul_comm (t₁ * t₂) c4, mul_mul_mul_comm t₁ t₂ t₁ t₂]
      _ = (c4 * c4 - (c4 * (t₁ * t₂) + c4 * (t₁ * t₂))) + (t₁ * t₁) * (t₂ * t₂) := by
          rw [sub_eq_add_neg (c4 * c4 - c4 * (t₁ * t₂)), neg_sub,
              sub_eq_add_neg (c4 * c4), sub_eq_add_neg ((t₁ * t₁) * (t₂ * t₂)),
              add_comm ((t₁ * t₁) * (t₂ * t₂)), ← add_assoc,
              add_assoc (c4 * c4), ← neg_add, ← sub_eq_add_neg]
  have h_sq_N : sq N = c4 * (c4 * (sq t₁ + (t₁ * t₂ + t₁ * t₂) + sq t₂)) := by
    unfold sq N
    calc (c4 * (t₁ + t₂)) * (c4 * (t₁ + t₂))
      _ = (c4 * c4) * ((t₁ + t₂) * (t₁ + t₂)) := mul_mul_mul_comm c4 (t₁ + t₂) c4 (t₁ + t₂)
      _ = c4 * (c4 * ((t₁ + t₂) * (t₁ + t₂))) := mul_assoc c4 c4 _
      _ = c4 * (c4 * (t₁ * t₁ + (t₁ * t₂ + t₁ * t₂) + t₂ * t₂)) := by
          have hsq : (t₁ + t₂) * (t₁ + t₂) = t₁ * t₁ + (t₁ * t₂ + t₁ * t₂) + t₂ * t₂ := by
            rw [mul_add, add_mul, add_mul, mul_comm t₂ t₁,
                add_assoc (t₁ * t₁) (t₁ * t₂) (t₁ * t₂ + t₂ * t₂),
                ← add_assoc (t₁ * t₂) (t₁ * t₂) (t₂ * t₂),
                ← add_assoc (t₁ * t₁) (t₁ * t₂ + t₁ * t₂) (t₂ * t₂)]
          rw [hsq]
  have h_key_denom : c4 * sq K + sq N = c4 * (D₁ * D₂) := by
    rw [h_sq_K, h_sq_N, ← mul_add c4]
    congr 1
    have h_rhs : D₁ * D₂ = c4 * c4 + c4 * sq t₂ + c4 * sq t₁ + sq t₁ * sq t₂ := by
      show (c4 + sq t₁) * (c4 + sq t₂) = _
      rw [add_mul c4 (sq t₁) (c4 + sq t₂), mul_add c4 c4 (sq t₂), mul_add (sq t₁) c4 (sq t₂),
          mul_comm (sq t₁) c4, ← add_assoc (c4 * c4 + c4 * sq t₂) (c4 * sq t₁) (sq t₁ * sq t₂)]
    rw [h_rhs,
        mul_add c4 (sq t₁ + (t₁ * t₂ + t₁ * t₂)) (sq t₂),
        mul_add c4 (sq t₁) (t₁ * t₂ + t₁ * t₂),
        mul_add c4 (t₁ * t₂) (t₁ * t₂)]
    let A := c4 * c4
    let B := c4 * (t₁ * t₂) + c4 * (t₁ * t₂)
    let C := sq t₁ * sq t₂
    let X := c4 * sq t₁
    let Y := c4 * sq t₂
    show (A - B + C) + ((X + B) + Y) = A + Y + X + C
    calc (A - B + C) + ((X + B) + Y)
      _ = (A - B) + B + (C + (X + Y)) := by
          rw [add_comm X B, add_assoc B X Y,
              add_add_add_comm (A - B) C B (X + Y)]
      _ = A + (Y + X + C) := by
          rw [sub_add_cancel A B, add_comm C (X + Y), add_comm X Y]
      _ = A + Y + X + C := by
          rw [← add_assoc A (Y + X) C, ← add_assoc A Y X]
  have h_denom_clear : (c4 + sq (N / K)) * sq K = c4 * (D₁ * D₂) := by
    have h_sq_div : sq (N / K) * sq K = sq N := by
      unfold sq
      calc ((N / K) * (N / K)) * (K * K)
        _ = ((N / K) * K) * ((N / K) * K) := mul_mul_mul_comm _ _ _ _
        _ = N * N := by rw [div_mul_cancel N hK_ne]
    rw [add_mul, h_sq_div, h_key_denom]
  have h_dt_ne : c4 + sq (N / K) ≠ 0 := ne_of_gt (jj_wrat_denom_pos (N / K))
  have h_c4D_ne : c4 * (D₁ * D₂) ≠ 0 := mul_ne_zero h_c4_ne hD₁₂_ne
  constructor
  · have h_lhs_eq : (c4 * (N / K)) / (c4 + sq (N / K)) = (N * K) / (D₁ * D₂) := by
      apply eq_of_mul_right_cancel hD₁₂_ne
      rw [div_mul_cancel _ hD₁₂_ne]
      apply eq_of_mul_right_cancel h_c4_ne
      rw [mul_assoc ((c4 * (N / K)) / (c4 + sq (N / K))) (D₁ * D₂) c4,
          mul_comm (D₁ * D₂) c4, ← h_denom_clear,
          ← mul_assoc ((c4 * (N / K)) / (c4 + sq (N / K))) (c4 + sq (N / K)) (sq K),
          div_mul_cancel _ h_dt_ne]
      unfold sq
      calc (c4 * (N / K)) * (K * K)
        _ = c4 * (((N / K) * K) * K) := by rw [mul_assoc, ← mul_assoc (N / K) K K]
        _ = c4 * (N * K) := by rw [div_mul_cancel N hK_ne]
        _ = (N * K) * c4 := mul_comm c4 (N * K)
    rw [h_lhs_eq]
    apply eq_of_mul_right_cancel hD₁₂_ne
    rw [div_mul_cancel _ hD₁₂_ne, add_mul]
    have h_t1 : ((c4 * t₁) / D₁ * ((c4 - sq t₂) / D₂)) * (D₁ * D₂) =
        (c4 * t₁) * (c4 - sq t₂) := by
      calc ((c4 * t₁) / D₁ * ((c4 - sq t₂) / D₂)) * (D₁ * D₂)
        _ = (((c4 * t₁) / D₁) * D₁) * (((c4 - sq t₂) / D₂) * D₂) := mul_mul_mul_comm _ _ _ _
        _ = (c4 * t₁) * (c4 - sq t₂) := by rw [div_mul_cancel _ hD₁_ne, div_mul_cancel _ hD₂_ne]
    have h_t2 : ((c4 - sq t₁) / D₁ * ((c4 * t₂) / D₂)) * (D₁ * D₂) =
        (c4 - sq t₁) * (c4 * t₂) := by
      calc ((c4 - sq t₁) / D₁ * ((c4 * t₂) / D₂)) * (D₁ * D₂)
        _ = (((c4 - sq t₁) / D₁) * D₁) * (((c4 * t₂) / D₂) * D₂) := mul_mul_mul_comm _ _ _ _
        _ = (c4 - sq t₁) * (c4 * t₂) := by rw [div_mul_cancel _ hD₁_ne, div_mul_cancel _ hD₂_ne]
    rw [h_t1, h_t2]
    show (c4 * (t₁ + t₂)) * (c4 - t₁ * t₂) =
      (c4 * t₁) * (c4 - sq t₂) + (c4 - sq t₁) * (c4 * t₂)
    calc (c4 * (t₁ + t₂)) * (c4 - t₁ * t₂)
      _ = c4 * ((t₁ + t₂) * (c4 - t₁ * t₂)) := mul_assoc c4 _ _
      _ = c4 * ((t₁ * (c4 - t₁ * t₂)) + (t₂ * (c4 - t₁ * t₂))) := by rw [add_mul t₁ t₂ (c4 - t₁ * t₂)]
      _ = c4 * ((t₁ * c4 - t₁ * (t₁ * t₂)) + (t₂ * c4 - t₂ * (t₁ * t₂))) := by
          rw [mul_sub, mul_sub]
      _ = c4 * ((t₁ * c4 - (t₁ * t₁) * t₂) + (t₂ * c4 - t₁ * (t₂ * t₂))) := by
          rw [← mul_assoc t₁ t₁ t₂, ← mul_assoc t₂ t₁ t₂, mul_comm t₂ t₁, mul_assoc t₁ t₂ t₂]
      _ = c4 * ((t₁ * c4 - t₁ * sq t₂) + (t₂ * c4 - sq t₁ * t₂)) := by
          unfold sq
          rw [sub_add_sub_comm (t₁ * c4) (t₁ * t₁ * t₂) (t₂ * c4) (t₁ * (t₂ * t₂)),
              add_comm (t₁ * t₁ * t₂) (t₁ * (t₂ * t₂)),
              ← sub_add_sub_comm (t₁ * c4) (t₁ * (t₂ * t₂)) (t₂ * c4) (t₁ * t₁ * t₂)]
      _ = c4 * (t₁ * (c4 - sq t₂) + (c4 - sq t₁) * t₂) := by
          rw [← mul_sub t₁ c4 (sq t₂), mul_comm t₂ c4, ← sub_mul c4 (sq t₁) t₂]
      _ = (c4 * t₁) * (c4 - sq t₂) + (c4 - sq t₁) * (c4 * t₂) := by
          rw [mul_add, ← mul_assoc c4 t₁ (c4 - sq t₂),
              ← mul_assoc c4 (c4 - sq t₁) t₂, mul_comm c4 (c4 - sq t₁),
              mul_assoc (c4 - sq t₁) c4 t₂]
  · have h_lhs_eq : (c4 - sq (N / K)) / (c4 + sq (N / K)) = (c4 * sq K - sq N) / (c4 * (D₁ * D₂)) := by
      apply eq_of_mul_right_cancel h_c4D_ne
      rw [div_mul_cancel _ h_c4D_ne, ← h_denom_clear,
          ← mul_assoc ((c4 - sq (N / K)) / (c4 + sq (N / K))) (c4 + sq (N / K)) (sq K),
          div_mul_cancel _ h_dt_ne, sub_mul]
      have h_sq_div : sq (N / K) * sq K = sq N := by
        unfold sq
        calc ((N / K) * (N / K)) * (K * K)
          _ = ((N / K) * K) * ((N / K) * K) := mul_mul_mul_comm _ _ _ _
          _ = N * N := by rw [div_mul_cancel N hK_ne]
      rw [h_sq_div]
    rw [h_lhs_eq]
    apply eq_of_mul_right_cancel hD₁₂_ne
    have h_rhs_clear :
        ((c4 - sq t₁) / D₁ * ((c4 - sq t₂) / D₂) - (c4 * t₁) / D₁ * ((c4 * t₂) / D₂)) * (D₁ * D₂) =
        (c4 - sq t₁) * (c4 - sq t₂) - (c4 * t₁) * (c4 * t₂) := by
      rw [sub_mul]
      have h_t1 : ((c4 - sq t₁) / D₁ * ((c4 - sq t₂) / D₂)) * (D₁ * D₂) =
          (c4 - sq t₁) * (c4 - sq t₂) := by
        calc ((c4 - sq t₁) / D₁ * ((c4 - sq t₂) / D₂)) * (D₁ * D₂)
          _ = (((c4 - sq t₁) / D₁) * D₁) * (((c4 - sq t₂) / D₂) * D₂) := mul_mul_mul_comm _ _ _ _
          _ = (c4 - sq t₁) * (c4 - sq t₂) := by rw [div_mul_cancel _ hD₁_ne, div_mul_cancel _ hD₂_ne]
      have h_t2 : ((c4 * t₁) / D₁ * ((c4 * t₂) / D₂)) * (D₁ * D₂) =
          (c4 * t₁) * (c4 * t₂) := by
        calc ((c4 * t₁) / D₁ * ((c4 * t₂) / D₂)) * (D₁ * D₂)
          _ = (((c4 * t₁) / D₁) * D₁) * (((c4 * t₂) / D₂) * D₂) := mul_mul_mul_comm _ _ _ _
          _ = (c4 * t₁) * (c4 * t₂) := by rw [div_mul_cancel _ hD₁_ne, div_mul_cancel _ hD₂_ne]
      rw [h_t1, h_t2]
    rw [h_rhs_clear]
    apply eq_of_mul_right_cancel h_c4_ne
    rw [mul_assoc ((c4 * sq K - sq N) / (c4 * (D₁ * D₂))) (D₁ * D₂) c4,
        mul_comm (D₁ * D₂) c4, div_mul_cancel _ h_c4D_ne]
    rw [h_sq_K, h_sq_N, ← mul_sub c4, mul_comm ((c4 - sq t₁) * (c4 - sq t₂) - c4 * t₁ * (c4 * t₂)) c4]
    apply congrArg (c4 * ·)
    have h_prod : (c4 * t₁) * (c4 * t₂) = c4 * (c4 * (t₁ * t₂)) := by
      calc (c4 * t₁) * (c4 * t₂)
        _ = (c4 * c4) * (t₁ * t₂) := mul_mul_mul_comm c4 t₁ c4 t₂
        _ = c4 * (c4 * (t₁ * t₂)) := mul_assoc c4 c4 (t₁ * t₂)
    have h_cos_prod : (c4 - sq t₁) * (c4 - sq t₂) =
        c4 * c4 - c4 * sq t₂ - c4 * sq t₁ + sq t₁ * sq t₂ := by
      rw [sub_mul c4 (sq t₁) (c4 - sq t₂), mul_sub c4 c4 (sq t₂), mul_sub (sq t₁) c4 (sq t₂),
          mul_comm (sq t₁) c4,
          sub_eq_add_neg (c4 * c4 - c4 * sq t₂) (c4 * sq t₁ - sq t₁ * sq t₂),
          neg_sub, sub_eq_add_neg (sq t₁ * sq t₂) (c4 * sq t₁),
          add_comm (sq t₁ * sq t₂) (-(c4 * sq t₁)),
          ← add_assoc (c4 * c4 - c4 * sq t₂) (-(c4 * sq t₁)) (sq t₁ * sq t₂),
          ← sub_eq_add_neg (c4 * c4 - c4 * sq t₂) (c4 * sq t₁)]
    rw [h_cos_prod, h_prod,
        mul_add c4 (sq t₁ + (t₁ * t₂ + t₁ * t₂)) (sq t₂),
        mul_add c4 (sq t₁) (t₁ * t₂ + t₁ * t₂),
        mul_add c4 (t₁ * t₂) (t₁ * t₂)]
    let A := c4 * c4
    let P := c4 * (t₁ * t₂)
    let C := sq t₁ * sq t₂
    let X := c4 * sq t₁
    let Y := c4 * sq t₂
    have h_c4_eq : c4 * (c4 * (t₁ * t₂)) = (P + P) + (P + P) := by
      show ((1 + 1) + (1 + 1)) * P = (P + P) + (P + P)
      rw [add_mul, add_mul, one_mul]
    rw [h_c4_eq]
    show (A - (P + P) + C) - (X + (P + P) + Y) = (A - Y - X + C) - ((P + P) + (P + P))
    calc (A - (P + P) + C) - (X + (P + P) + Y)
      _ = (A + (-(P + P)) + C) + (-(X + Y) + (-(P + P))) := by
          rw [sub_eq_add_neg (A - (P + P) + C), sub_eq_add_neg A,
              add_comm X (P + P), add_assoc (P + P) X Y, neg_add (P + P) (X + Y),
              add_comm (-(P + P)) (-(X + Y))]
      _ = ((A + C) + (-(P + P))) + ((-(X + Y)) + (-(P + P))) := by
          rw [add_assoc A (-(P + P)) C, add_comm (-(P + P)) C, ← add_assoc A C (-(P + P))]
      _ = ((A + C) + (-(X + Y))) + ((-(P + P)) + (-(P + P))) :=
          add_add_add_comm (A + C) (-(P + P)) (-(X + Y)) (-(P + P))
      _ = ((A + (-(Y + X))) + C) + (-((P + P) + (P + P))) := by
          rw [add_comm X Y, add_assoc A C (-(Y + X)), add_comm C (-(Y + X)),
              ← add_assoc A (-(Y + X)) C, ← neg_add (P + P) (P + P)]
      _ = (A - Y - X + C) - ((P + P) + (P + P)) := by
          rw [neg_add Y X, ← add_assoc A (-Y) (-X),
              ← sub_eq_add_neg A Y, ← sub_eq_add_neg (A - Y) X, ← sub_eq_add_neg]

/-- **Exact Projective Half-Angle Group Addition Law (`M24`)**:
    For ALL points `p₁, p₂ ∈ ℙ¹(F)` (including the `φ = π` pole at `infinity`). -/
theorem jos_weierstrass_projective_group_addition_law [DecidableEq F]
    (p₁ p₂ : JosProjLine F) :
    m24ProjSin (m24ProjAdd p₁ p₂) =
      m24ProjSin p₁ * m24ProjCos p₂ + m24ProjCos p₁ * m24ProjSin p₂ ∧
    m24ProjCos (m24ProjAdd p₁ p₂) =
      m24ProjCos p₁ * m24ProjCos p₂ - m24ProjSin p₁ * m24ProjSin p₂ := by
  let c4 : F := (1 + 1) + (1 + 1)
  have h_c4_pos : (0 : F) < c4 :=
    add_pos (add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one)
            (add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one)
  have h_c4_ne : c4 ≠ 0 := ne_of_gt h_c4_pos
  have h_neg_div_trig : ∀ t : F, t ≠ 0 →
      m24ProjSin (.finite ((-c4) / t)) = -m24ProjSin (.finite t) ∧
      m24ProjCos (.finite ((-c4) / t)) = -m24ProjCos (.finite t) := by
    intro t ht
    dsimp only [m24ProjSin, m24ProjCos]
    have hD_ne : c4 + sq t ≠ 0 := ne_of_gt (jj_wrat_denom_pos t)
    have h_dn_clear : (c4 + sq ((-c4) / t)) * sq t = c4 * (c4 + sq t) := by
      have hsq_d : sq ((-c4) / t) * sq t = sq c4 := by
        unfold sq
        calc (((-c4) / t) * ((-c4) / t)) * (t * t)
          _ = (((-c4) / t) * t) * (((-c4) / t) * t) := mul_mul_mul_comm _ _ _ _
          _ = (-c4) * (-c4) := by rw [div_mul_cancel (-c4) ht]
          _ = c4 * c4 := neg_mul_neg c4 c4
      rw [add_mul, hsq_d, mul_add c4 c4 (sq t)]
      unfold sq
      rw [add_comm (c4 * (t * t)) (c4 * c4)]
    have h_dn_ne : c4 + sq ((-c4) / t) ≠ 0 := ne_of_gt (jj_wrat_denom_pos ((-c4) / t))
    constructor
    · apply eq_of_mul_right_cancel hD_ne
      rw [neg_mul, div_mul_cancel _ hD_ne]
      apply eq_of_mul_right_cancel h_c4_ne
      rw [mul_assoc _ (c4 + sq t) c4, mul_comm (c4 + sq t) c4, ← h_dn_clear,
          ← mul_assoc _ (c4 + sq ((-c4) / t)) (sq t), div_mul_cancel _ h_dn_ne]
      unfold sq
      calc (c4 * ((-c4) / t)) * (t * t)
        _ = c4 * ((((-c4) / t) * t) * t) := by rw [mul_assoc, ← mul_assoc ((-c4) / t) t t]
        _ = c4 * ((-c4) * t) := by rw [div_mul_cancel (-c4) ht]
        _ = (-(c4 * t)) * c4 := by rw [neg_mul c4 t, mul_neg c4 (c4 * t), mul_comm c4 (c4 * t), ← neg_mul (c4 * t) c4]
    · apply eq_of_mul_right_cancel hD_ne
      rw [neg_mul, div_mul_cancel _ hD_ne]
      apply eq_of_mul_right_cancel h_c4_ne
      rw [mul_assoc _ (c4 + sq t) c4, mul_comm (c4 + sq t) c4, ← h_dn_clear,
          ← mul_assoc _ (c4 + sq ((-c4) / t)) (sq t), div_mul_cancel _ h_dn_ne, sub_mul]
      have hsq_d : sq ((-c4) / t) * sq t = sq c4 := by
        unfold sq
        calc (((-c4) / t) * ((-c4) / t)) * (t * t)
          _ = (((-c4) / t) * t) * (((-c4) / t) * t) := mul_mul_mul_comm _ _ _ _
          _ = (-c4) * (-c4) := by rw [div_mul_cancel (-c4) ht]
          _ = c4 * c4 := neg_mul_neg c4 c4
      rw [hsq_d]
      unfold sq
      rw [neg_sub, mul_comm (t * t - c4) c4, mul_sub]
  cases p₁ with
  | infinity =>
    cases p₂ with
    | infinity =>
      dsimp only [m24ProjAdd, m24ProjSin, m24ProjCos]
      have h0 : sq (0 : F) = 0 := by unfold sq; rw [mul_zero]
      constructor
      · rw [mul_zero, h0, add_zero, div_eq_mul_inv, zero_mul,
            mul_zero, zero_mul, add_zero]
      · rw [h0, sub_zero, add_zero, div_eq_mul_inv, mul_inv_cancel h_c4_ne,
            neg_mul_neg, mul_one, mul_zero, sub_zero]
    | finite t₂ =>
      dsimp only [m24ProjAdd]
      by_cases ht2 : t₂ = 0
      · subst ht2
        rw [if_pos rfl]
        dsimp only [m24ProjSin, m24ProjCos]
        have h0 : sq (0 : F) = 0 := by unfold sq; rw [mul_zero]
        rw [mul_zero, h0, sub_zero, add_zero, div_eq_mul_inv c4 c4, mul_inv_cancel h_c4_ne,
            div_eq_mul_inv 0 c4, zero_mul (inv c4), mul_zero (-1), mul_zero 0, add_zero, mul_one, mul_one, sub_zero]
        exact ⟨rfl, rfl⟩
      · rw [if_neg ht2]
        have hnd := h_neg_div_trig t₂ ht2
        dsimp only [m24ProjSin, m24ProjCos]
        rw [zero_mul, zero_add, neg_mul, one_mul, neg_mul, one_mul,
            zero_mul, sub_zero]
        exact hnd
  | finite t₁ =>
    cases p₂ with
    | infinity =>
      dsimp only [m24ProjAdd]
      by_cases ht1 : t₁ = 0
      · subst ht1
        rw [if_pos rfl]
        dsimp only [m24ProjSin, m24ProjCos]
        have h0 : sq (0 : F) = 0 := by unfold sq; rw [mul_zero]
        rw [mul_zero, h0, sub_zero, add_zero, div_eq_mul_inv c4 c4, mul_inv_cancel h_c4_ne,
            div_eq_mul_inv 0 c4, zero_mul (inv c4), zero_mul (-1), mul_zero 1, zero_add, one_mul, mul_zero 0, sub_zero]
        exact ⟨rfl, rfl⟩
      · rw [if_neg ht1]
        have hnd := h_neg_div_trig t₁ ht1
        dsimp only [m24ProjSin, m24ProjCos]
        rw [mul_neg, mul_one, mul_zero, add_zero, mul_neg, mul_one, mul_zero, sub_zero]
        exact hnd
    | finite t₂ =>
      dsimp only [m24ProjAdd]
      by_cases hpole : c4 - t₁ * t₂ = 0
      · rw [if_pos hpole]
        dsimp only [m24ProjSin, m24ProjCos]
        have ht1_t2 : t₁ * t₂ = c4 := (sub_eq_zero_iff.mp hpole).symm
        have ht1_ne : t₁ ≠ 0 := by
          intro hz; rw [hz, zero_mul] at ht1_t2; exact h_c4_ne ht1_t2.symm
        have ht2_eq : t₂ = c4 / t₁ := by
          apply eq_of_mul_right_cancel ht1_ne
          rw [div_mul_cancel _ ht1_ne, mul_comm t₂ t₁, ht1_t2]
        have hD1_ne : c4 + sq t₁ ≠ 0 := ne_of_gt (jj_wrat_denom_pos t₁)
        have hD2_c : (c4 + sq (c4 / t₁)) * sq t₁ = c4 * (c4 + sq t₁) := by
          have hsqd : sq (c4 / t₁) * sq t₁ = sq c4 := by
            unfold sq
            calc ((c4 / t₁) * (c4 / t₁)) * (t₁ * t₁)
              _ = ((c4 / t₁) * t₁) * ((c4 / t₁) * t₁) := mul_mul_mul_comm _ _ _ _
              _ = c4 * c4 := by rw [div_mul_cancel c4 ht1_ne]
          rw [add_mul, hsqd, mul_add c4 c4 (sq t₁)]
          unfold sq; rw [add_comm (c4 * (t₁ * t₁)) (c4 * c4)]
        have hD2c_ne : c4 + sq (c4 / t₁) ≠ 0 := ne_of_gt (jj_wrat_denom_pos (c4 / t₁))
        have h_sin_t2 : (c4 * t₂) / (c4 + sq t₂) = (c4 * t₁) / (c4 + sq t₁) := by
          rw [ht2_eq]
          apply eq_of_mul_right_cancel hD1_ne
          rw [div_mul_cancel _ hD1_ne]
          apply eq_of_mul_right_cancel h_c4_ne
          rw [mul_assoc _ (c4 + sq t₁) c4, mul_comm (c4 + sq t₁) c4, ← hD2_c,
              ← mul_assoc _ (c4 + sq (c4 / t₁)) (sq t₁), div_mul_cancel _ hD2c_ne]
          unfold sq
          calc (c4 * (c4 / t₁)) * (t₁ * t₁)
            _ = c4 * (((c4 / t₁) * t₁) * t₁) := by rw [mul_assoc, ← mul_assoc (c4 / t₁) t₁ t₁]
            _ = c4 * (c4 * t₁) := by rw [div_mul_cancel c4 ht1_ne]
            _ = (c4 * t₁) * c4 := mul_comm c4 (c4 * t₁)
        have h_cos_t2 : (c4 - sq t₂) / (c4 + sq t₂) = -((c4 - sq t₁) / (c4 + sq t₁)) := by
          rw [ht2_eq]
          apply eq_of_mul_right_cancel hD1_ne
          rw [neg_mul, div_mul_cancel _ hD1_ne]
          apply eq_of_mul_right_cancel h_c4_ne
          rw [mul_assoc _ (c4 + sq t₁) c4, mul_comm (c4 + sq t₁) c4, ← hD2_c,
              ← mul_assoc _ (c4 + sq (c4 / t₁)) (sq t₁), div_mul_cancel _ hD2c_ne, sub_mul]
          have hsqd : sq (c4 / t₁) * sq t₁ = sq c4 := by
            unfold sq
            calc ((c4 / t₁) * (c4 / t₁)) * (t₁ * t₁)
              _ = ((c4 / t₁) * t₁) * ((c4 / t₁) * t₁) := mul_mul_mul_comm _ _ _ _
              _ = c4 * c4 := by rw [div_mul_cancel c4 ht1_ne]
          rw [hsqd]
          unfold sq
          rw [neg_sub, mul_comm (t₁ * t₁ - c4) c4, mul_sub]
        have h_pyth := jos_proj_pyth t₁
        dsimp only [m24ProjSin, m24ProjCos] at h_pyth
        constructor
        · rw [h_sin_t2, h_cos_t2, mul_neg, mul_comm ((c4 - sq t₁) / (c4 + sq t₁)), neg_add_cancel]
        · rw [h_sin_t2, h_cos_t2, mul_neg, sub_eq_add_neg, ← neg_add]
          change -1 = -(sq ((c4 - sq t₁) / (c4 + sq t₁)) + sq ((c4 * t₁) / (c4 + sq t₁)))
          rw [add_comm, h_pyth]
      · rw [if_neg hpole]
        exact jos_proj_add_finite_aux t₁ t₂ hpole

/-- Emergent Josephson Cooper-pair tunneling barrier energy `U_J(φ) = E_J · (1 - cosJ φ)`
    with Josephson coupling energy `E_J = φ₀_scale · I_c` (`φ₀_scale = ℏ / (2e) = Φ₀ / (2π)`). -/
def uJosephson (E_J : F) (cosJ : F → F) (phi : F) : F :=
  E_J * (1 - cosJ phi)

/-- Discrete trigonometric secant Cooper-pair supercurrent across `[φ₀, φ₁]`. -/
def jjSupercurrentBar (J : JosephsonTrigLaw F) (I_c phi0 phi1 : F) : F :=
  I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1)

/-- Ground-state reference identity `uJosephson E_J J.cosJ 0 = 0`. -/
theorem josephson_ground_state_zero (J : JosephsonTrigLaw F) (E_J : F) :
    uJosephson E_J J.cosJ 0 = 0 := by
  unfold uJosephson
  rw [J.cos_zero, sub_self, mul_zero]

/-- Helper: `0 ≤ x` and `0 < -x` cannot hold simultaneously in `OrderedField F`. -/
theorem jj_false_of_nonneg_of_neg_pos {x : F} (hnn : (0 : F) ≤ x) (hnp : (0 : F) < -x) : False := by
  cases (le_iff_lt_or_eq 0 x).mp hnn with
  | inl hx_pos =>
    have h1 : x + 0 < x + (-x) := OrderedField.add_lt_add_left hnp x
    rw [add_zero, add_neg_cancel] at h1
    exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans hx_pos h1)
  | inr hx_eq =>
    rw [← hx_eq, neg_zero] at hnp
    exact OrderedField.lt_irrefl 0 hnp

/-- Exact Pythagorean factorization `(1 - cosJ φ)(1 + cosJ φ) = sinJ(φ)² ≥ 0`. -/
theorem jj_sin_sq_factorization (J : JosephsonTrigLaw F) (phi : F) :
    (1 - J.cosJ phi) * (1 + J.cosJ phi) = sq (J.sinJ phi) ∧
    (0 : F) ≤ (1 - J.cosJ phi) * (1 + J.cosJ phi) := by
  have h_fac : (1 - J.cosJ phi) * (1 + J.cosJ phi) = sq (J.sinJ phi) := by
    calc (1 - J.cosJ phi) * (1 + J.cosJ phi)
      _ = (1 - J.cosJ phi) * 1 + (1 - J.cosJ phi) * J.cosJ phi :=
          mul_add (1 - J.cosJ phi) 1 (J.cosJ phi)
      _ = (1 - J.cosJ phi) + (J.cosJ phi - sq (J.cosJ phi)) := by
          unfold sq
          rw [mul_one, sub_mul, one_mul]
      _ = 1 - sq (J.cosJ phi) := sub_add_sub_cancel 1 (J.cosJ phi) (sq (J.cosJ phi))
      _ = (sq (J.sinJ phi) + sq (J.cosJ phi)) - sq (J.cosJ phi) := by
          rw [J.pythagoras phi]
      _ = sq (J.sinJ phi) := add_sub_cancel (sq (J.sinJ phi)) (sq (J.cosJ phi))
  refine ⟨h_fac, ?_⟩
  rw [h_fac]
  exact sq_nonneg (J.sinJ phi)

/-- **Theorem 24.1a (`josephson_cos_abs_le_one`)**:
    Purely from `sq (sinJ φ) + sq (cosJ φ) = 1` and `0 ≤ sq (sinJ φ)` (zero calculus or custom axioms!),
    `(1 - cosJ φ) * (1 + cosJ φ) = sq (sinJ φ)` and `-1 ≤ cosJ φ ≤ 1` for every phase `φ : F`. -/
theorem josephson_cos_abs_le_one (J : JosephsonTrigLaw F) (phi : F) :
    (1 - J.cosJ phi) * (1 + J.cosJ phi) = sq (J.sinJ phi) ∧
    -(1 : F) ≤ J.cosJ phi ∧ J.cosJ phi ≤ 1 := by
  have h_fac_pair := jj_sin_sq_factorization J phi
  have h_fac := h_fac_pair.1
  have h_prod_nn := h_fac_pair.2
  refine ⟨h_fac, ?_, ?_⟩
  · cases OrderedField.lt_trichotomy (-(1 : F)) (J.cosJ phi) with
    | inl hlt => exact le_of_lt hlt
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq]
        exact le_refl (J.cosJ phi)
      | inr hgt =>
        have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
        have hm1_lt_0 : -(1 : F) < 0 := by
          have h := OrderedField.add_lt_add_left h01 (-(1 : F))
          rw [add_zero, neg_add_cancel] at h
          exact h
        have hc_lt_1 : J.cosJ phi < 1 :=
          OrderedField.lt_trans hgt (OrderedField.lt_trans hm1_lt_0 h01)
        have hp1 : (0 : F) < 1 - J.cosJ phi := sub_pos_of_lt hc_lt_1
        have hp2 : (0 : F) < -(1 + J.cosJ phi) := by
          have hsub : (0 : F) < -(1 : F) - J.cosJ phi := sub_pos_of_lt hgt
          rw [sub_eq_add_neg (-(1 : F)) (J.cosJ phi), ← neg_add 1 (J.cosJ phi)] at hsub
          exact hsub
        have h_neg_prod : (0 : F) < -((1 - J.cosJ phi) * (1 + J.cosJ phi)) := by
          rw [← mul_neg (1 - J.cosJ phi) (1 + J.cosJ phi)]
          exact OrderedField.mul_pos hp1 hp2
        exact False.elim (jj_false_of_nonneg_of_neg_pos h_prod_nn h_neg_prod)
  · cases OrderedField.lt_trichotomy (J.cosJ phi) 1 with
    | inl hlt => exact le_of_lt hlt
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq]
        exact le_refl 1
      | inr hgt =>
        have hc_pos : (0 : F) < J.cosJ phi :=
          OrderedField.lt_trans OrderedField.zero_lt_one hgt
        have hp1 : (0 : F) < J.cosJ phi - 1 := sub_pos_of_lt hgt
        have hp2 : (0 : F) < 1 + J.cosJ phi := add_pos OrderedField.zero_lt_one hc_pos
        have h_neg_prod : (0 : F) < -((1 - J.cosJ phi) * (1 + J.cosJ phi)) := by
          have h_eq : (J.cosJ phi - 1) * (1 + J.cosJ phi) = -((1 - J.cosJ phi) * (1 + J.cosJ phi)) := by
            rw [← neg_sub 1 (J.cosJ phi), neg_mul]
          rw [← h_eq]
          exact OrderedField.mul_pos hp1 hp2
        exact False.elim (jj_false_of_nonneg_of_neg_pos h_prod_nn h_neg_prod)

/-- **Theorem 24.1b (`josephson_emergent_potential_bounds`)**:
    For `0 < phi0_scale` and `0 < I_c` (`E_J := phi0_scale * I_c > 0`), the emergent Josephson
    tunneling energy `uJosephson (phi0_scale * I_c) J.cosJ phi` is globally bounded between `0`
    and the `2 E_J` Cooper-pair π-barrier: `0 ≤ uJosephson ≤ (1 + 1) * (phi0_scale * I_c)`. -/
theorem josephson_emergent_potential_bounds (J : JosephsonTrigLaw F)
    {phi0_scale I_c : F} (h_phi0 : (0 : F) < phi0_scale) (h_Ic : (0 : F) < I_c) (phi : F) :
    (0 : F) ≤ uJosephson (phi0_scale * I_c) J.cosJ phi ∧
    uJosephson (phi0_scale * I_c) J.cosJ phi ≤ (1 + 1) * (phi0_scale * I_c) := by
  have hEJ_pos : (0 : F) < phi0_scale * I_c := OrderedField.mul_pos h_phi0 h_Ic
  have hEJ_nn : (0 : F) ≤ phi0_scale * I_c := le_of_lt hEJ_pos
  have h_bounds := josephson_cos_abs_le_one J phi
  have h_low : -(1 : F) ≤ J.cosJ phi := h_bounds.2.1
  have h_high : J.cosJ phi ≤ 1 := h_bounds.2.2
  unfold uJosephson
  refine ⟨?_, ?_⟩
  · exact mul_nonneg hEJ_nn (hyst_sub_nonneg_iff.mpr h_high)
  · apply hyst_sub_nonneg_iff.mp
    have h_diff_factor :
        (1 + 1) * (phi0_scale * I_c) - (phi0_scale * I_c) * (1 - J.cosJ phi) =
          (phi0_scale * I_c) * (1 + J.cosJ phi) := by
      have h_alg : ((1 : F) + 1) - (1 - J.cosJ phi) = 1 + J.cosJ phi := by
        calc ((1 : F) + 1) - (1 - J.cosJ phi)
          _ = ((1 : F) + 1) + (J.cosJ phi - 1) := by
              rw [sub_eq_add_neg ((1 : F) + 1) (1 - J.cosJ phi), neg_sub 1 (J.cosJ phi)]
          _ = 1 + (1 + (J.cosJ phi - 1)) := add_assoc 1 1 (J.cosJ phi - 1)
          _ = 1 + ((J.cosJ phi - 1) + 1) := by rw [add_comm 1 (J.cosJ phi - 1)]
          _ = 1 + J.cosJ phi := by rw [sub_add_cancel (J.cosJ phi) 1]
      rw [mul_comm (1 + 1) (phi0_scale * I_c), ← mul_sub (phi0_scale * I_c) (1 + 1) (1 - J.cosJ phi), h_alg]
    rw [h_diff_factor]
    have h_one_add_nn : (0 : F) ≤ 1 + J.cosJ phi := by
      have hsub : (0 : F) ≤ J.cosJ phi - (-(1 : F)) := hyst_sub_nonneg_iff.mpr h_low
      rw [sub_eq_add_neg (J.cosJ phi) (-(1 : F)), neg_neg, add_comm] at hsub
      exact hsub
    exact mul_nonneg hEJ_nn h_one_add_nn

/-- **Theorem 24.2a (`josephson_supercurrent_step_work_identity`)**:
    From ONLY the raw AC Josephson phase-voltage step law `phi0_scale * (phi1 - phi0) = dt * v_bar`
    and trigonometric secant supercurrent `i_sc_bar = I_c * (sinJ ((phi0 + phi1)/(1+1)) * sincHalfDiff phi0 phi1)`,
    electrical supercurrent step work equals the exact discrete change in Josephson tunneling energy:
    `dt * (v_bar * i_sc_bar) = uJosephson (phi0_scale * I_c) cosJ phi1 - uJosephson (phi0_scale * I_c) cosJ phi0`! -/
theorem josephson_supercurrent_step_work_identity (J : JosephsonTrigLaw F)
    {phi0_scale I_c dt phi0 phi1 v_bar i_sc_bar : F}
    (h_ac : phi0_scale * (phi1 - phi0) = dt * v_bar)
    (h_isc : i_sc_bar = I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1)) :
    dt * (v_bar * i_sc_bar) =
      uJosephson (phi0_scale * I_c) J.cosJ phi1 - uJosephson (phi0_scale * I_c) J.cosJ phi0 := by
  let s_sec := J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1
  unfold uJosephson
  calc dt * (v_bar * i_sc_bar)
    _ = (dt * v_bar) * i_sc_bar := (mul_assoc dt v_bar i_sc_bar).symm
    _ = (phi0_scale * (phi1 - phi0)) * (I_c * s_sec) := by rw [← h_ac, h_isc]
    _ = (phi0_scale * I_c) * ((phi1 - phi0) * s_sec) :=
        mul_mul_mul_comm phi0_scale (phi1 - phi0) I_c s_sec
    _ = (phi0_scale * I_c) * (s_sec * (phi1 - phi0)) := by
        rw [mul_comm (phi1 - phi0) s_sec]
    _ = (phi0_scale * I_c) * ((1 - J.cosJ phi1) - (1 - J.cosJ phi0)) := by
        rw [← J.cos_diff_secant phi0 phi1]
    _ = (phi0_scale * I_c) * (1 - J.cosJ phi1) - (phi0_scale * I_c) * (1 - J.cosJ phi0) :=
        mul_sub (phi0_scale * I_c) (1 - J.cosJ phi1) (1 - J.cosJ phi0)

/-- **Theorem 24.2b (`josephson_rcsj_step_conservation`)**:
    For the full Resistively and Capacitively Shunted Josephson Junction (RCSJ) combining
    AC Josephson supercurrent (`i_sc_bar`), parallel tunnel-barrier capacitance
    `C_J * (v1 - v0) = dt * i_cap_bar` (`v_bar = (v0 + v1)/(1+1)`), and normal quasiparticle
    conductance `i_qp_bar = G_N * v_bar` (`i_total = i_sc_bar + i_cap_bar + i_qp_bar`), exact
    discrete energy conservation holds over every step `dt`:
    `(uJosephson_1 + C_J v₁²/2) - (uJosephson_0 + C_J v₀²/2) + dt · G_N v_bar² = dt · (v_bar · i_total)`! -/
theorem josephson_rcsj_step_conservation (J : JosephsonTrigLaw F)
    {phi0_scale I_c C_J G_N dt phi0 phi1 v0 v1 v_bar i_sc_bar i_cap_bar i_qp_bar i_total : F}
    (h_ac : phi0_scale * (phi1 - phi0) = dt * v_bar)
    (h_isc : i_sc_bar = I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1))
    (h_cap : C_J * (v1 - v0) = dt * i_cap_bar)
    (h_vbar : v_bar = (v0 + v1) / (1 + 1))
    (h_qp : i_qp_bar = G_N * v_bar)
    (h_kcl : i_total = i_sc_bar + i_cap_bar + i_qp_bar) :
    (uJosephson (phi0_scale * I_c) J.cosJ phi1 + (C_J * sq v1) / (1 + 1)) -
    (uJosephson (phi0_scale * I_c) J.cosJ phi0 + (C_J * sq v0) / (1 + 1)) +
    dt * (G_N * sq v_bar) =
      dt * (v_bar * i_total) := by
  have h_w_sc :
      uJosephson (phi0_scale * I_c) J.cosJ phi1 - uJosephson (phi0_scale * I_c) J.cosJ phi0 =
        dt * (v_bar * i_sc_bar) :=
    (josephson_supercurrent_step_work_identity J h_ac h_isc).symm
  have h_w_cap :
      (C_J * sq v1) / (1 + 1) - (C_J * sq v0) / (1 + 1) = dt * (v_bar * i_cap_bar) := by
    have h_mid : (C_J * sq v1) / (1 + 1) - (C_J * sq v0) / (1 + 1) =
        (C_J * (v1 - v0)) * ((v1 + v0) / (1 + 1)) :=
      midpoint_quadratic_diff C_J v1 v0
    calc (C_J * sq v1) / (1 + 1) - (C_J * sq v0) / (1 + 1)
      _ = (C_J * (v1 - v0)) * ((v1 + v0) / (1 + 1)) := h_mid
      _ = (C_J * (v1 - v0)) * ((v0 + v1) / (1 + 1)) := by rw [add_comm v1 v0]
      _ = (dt * i_cap_bar) * v_bar := by rw [h_cap, ← h_vbar]
      _ = dt * (i_cap_bar * v_bar) := mul_assoc dt i_cap_bar v_bar
      _ = dt * (v_bar * i_cap_bar) := by rw [mul_comm i_cap_bar v_bar]
  have h_w_qp : dt * (G_N * sq v_bar) = dt * (v_bar * i_qp_bar) := by
    unfold sq
    calc dt * (G_N * (v_bar * v_bar))
      _ = dt * ((G_N * v_bar) * v_bar) := by rw [← mul_assoc G_N v_bar v_bar]
      _ = dt * (v_bar * (G_N * v_bar)) := by rw [mul_comm (G_N * v_bar) v_bar]
      _ = dt * (v_bar * i_qp_bar) := by rw [← h_qp]
  calc (uJosephson (phi0_scale * I_c) J.cosJ phi1 + (C_J * sq v1) / (1 + 1)) -
       (uJosephson (phi0_scale * I_c) J.cosJ phi0 + (C_J * sq v0) / (1 + 1)) +
       dt * (G_N * sq v_bar)
    _ = ((uJosephson (phi0_scale * I_c) J.cosJ phi1 - uJosephson (phi0_scale * I_c) J.cosJ phi0) +
         ((C_J * sq v1) / (1 + 1) - (C_J * sq v0) / (1 + 1))) + dt * (G_N * sq v_bar) := by
        rw [← sub_add_sub_comm]
    _ = (dt * (v_bar * i_sc_bar) + dt * (v_bar * i_cap_bar)) + dt * (v_bar * i_qp_bar) := by
        rw [h_w_sc, h_w_cap, h_w_qp]
    _ = dt * (v_bar * i_sc_bar + v_bar * i_cap_bar) + dt * (v_bar * i_qp_bar) := by
        rw [← mul_add dt (v_bar * i_sc_bar) (v_bar * i_cap_bar)]
    _ = dt * ((v_bar * i_sc_bar + v_bar * i_cap_bar) + v_bar * i_qp_bar) := by
        rw [← mul_add dt (v_bar * i_sc_bar + v_bar * i_cap_bar) (v_bar * i_qp_bar)]
    _ = dt * (v_bar * (i_sc_bar + i_cap_bar + i_qp_bar)) := by
        rw [← mul_add v_bar i_sc_bar i_cap_bar, ← mul_add v_bar (i_sc_bar + i_cap_bar) i_qp_bar]
    _ = dt * (v_bar * i_total) := by rw [← h_kcl]

/-- Unforced (`i_total = 0`) RCSJ passive decay: for `0 ≤ dt` and `0 ≤ G_N`, total Josephson + electrostatic
    barrier energy never increases across any implicit midpoint / secant step. -/
theorem josephson_rcsj_unforced_passive_decay (J : JosephsonTrigLaw F)
    {phi0_scale I_c C_J G_N dt phi0 phi1 v0 v1 v_bar i_sc_bar i_cap_bar i_qp_bar : F}
    (h_dt : (0 : F) ≤ dt)
    (h_GN : (0 : F) ≤ G_N)
    (h_ac : phi0_scale * (phi1 - phi0) = dt * v_bar)
    (h_isc : i_sc_bar = I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1))
    (h_cap : C_J * (v1 - v0) = dt * i_cap_bar)
    (h_vbar : v_bar = (v0 + v1) / (1 + 1))
    (h_qp : i_qp_bar = G_N * v_bar)
    (h_kcl0 : (0 : F) = i_sc_bar + i_cap_bar + i_qp_bar) :
    uJosephson (phi0_scale * I_c) J.cosJ phi1 + (C_J * sq v1) / (1 + 1) ≤
    uJosephson (phi0_scale * I_c) J.cosJ phi0 + (C_J * sq v0) / (1 + 1) := by
  let E1 := uJosephson (phi0_scale * I_c) J.cosJ phi1 + (C_J * sq v1) / (1 + 1)
  let E0 := uJosephson (phi0_scale * I_c) J.cosJ phi0 + (C_J * sq v0) / (1 + 1)
  have h_cons := josephson_rcsj_step_conservation J h_ac h_isc h_cap h_vbar h_qp h_kcl0
  rw [mul_zero, mul_zero] at h_cons
  have h_diss_nn : (0 : F) ≤ dt * (G_N * sq v_bar) :=
    mul_nonneg h_dt (mul_nonneg h_GN (sq_nonneg v_bar))
  have h_diff_eq : E0 - E1 = dt * (G_N * sq v_bar) := by
    have h_neg : -(E1 - E0) = dt * (G_N * sq v_bar) :=
      (eq_neg_of_add_eq_zero h_cons).symm
    rw [neg_sub E1 E0] at h_neg
    exact h_neg
  apply hyst_sub_nonneg_iff.mp
  rw [h_diff_eq]
  exact h_diss_nn


/-- London–Mercereau 2-junction DC-SQUID **Quantum Fluxoid** invariant:
    `Φ_fluxoid(φ_a, φ_b, i_circ) = φ₀_scale · (φ_a - φ_b) + L_loop · i_circ`. -/
def squidFluxoid (phi0_scale L_loop phia phib icirc : F) : F :=
  phi0_scale * (phia - phib) + L_loop * icirc

/-- **Theorem 24.3a (`squid_loop_fluxoid_invariance`)**:
    For a 2-junction superconducting loop coupled by Faraday loop inductance `L_loop`
    (`phi0_scale * (phia1 - phia0) = dt * va_bar`, `phi0_scale * (phib1 - phib0) = dt * vb_bar`,
    `L_loop * (icirc1 - icirc0) = dt * (vb_bar - va_bar)`), the **Quantum Fluxoid**
    `squidFluxoid phi0_scale L_loop phia phib icirc` is an **exact time-invariant constant of motion**! -/
theorem squid_loop_fluxoid_invariance
    {phi0_scale L_loop dt phia0 phia1 phib0 phib1 icirc0 icirc1 va_bar vb_bar : F}
    (h_jja : phi0_scale * (phia1 - phia0) = dt * va_bar)
    (h_jjb : phi0_scale * (phib1 - phib0) = dt * vb_bar)
    (h_loop : L_loop * (icirc1 - icirc0) = dt * (vb_bar - va_bar)) :
    squidFluxoid phi0_scale L_loop phia1 phib1 icirc1 =
    squidFluxoid phi0_scale L_loop phia0 phib0 icirc0 := by
  apply sub_eq_zero_iff.mp
  unfold squidFluxoid
  calc (phi0_scale * (phia1 - phib1) + L_loop * icirc1) -
       (phi0_scale * (phia0 - phib0) + L_loop * icirc0)
    _ = (phi0_scale * (phia1 - phib1) - phi0_scale * (phia0 - phib0)) +
        (L_loop * icirc1 - L_loop * icirc0) :=
        (sub_add_sub_comm _ _ _ _).symm
    _ = phi0_scale * ((phia1 - phib1) - (phia0 - phib0)) + L_loop * (icirc1 - icirc0) := by
        rw [← mul_sub phi0_scale (phia1 - phib1) (phia0 - phib0), ← mul_sub L_loop icirc1 icirc0]
    _ = phi0_scale * ((phia1 - phia0) - (phib1 - phib0)) + L_loop * (icirc1 - icirc0) := by
        rw [_root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm phia1 phib1 phia0 phib0]
    _ = (phi0_scale * (phia1 - phia0) - phi0_scale * (phib1 - phib0)) + L_loop * (icirc1 - icirc0) := by
        rw [mul_sub phi0_scale (phia1 - phia0) (phib1 - phib0)]
    _ = (dt * va_bar - dt * vb_bar) + dt * (vb_bar - va_bar) := by
        rw [h_jja, h_jjb, h_loop]
    _ = dt * (va_bar - vb_bar) + dt * (vb_bar - va_bar) := by
        rw [← mul_sub dt va_bar vb_bar]
    _ = dt * ((va_bar - vb_bar) + (vb_bar - va_bar)) :=
        (mul_add dt (va_bar - vb_bar) (vb_bar - va_bar)).symm
    _ = dt * (va_bar - va_bar) := by
        rw [sub_add_sub_cancel va_bar vb_bar va_bar]
    _ = 0 := by rw [sub_self, mul_zero]

/-- `JosephsonTrigLaw` extended with the standard angle-addition laws (`sin_add`, `cos_add`).
    Half-turn phase inversion (`cos π = -1`, `sin π = 0`, and `sin(φ + π) = -sin φ`) is
    **DERIVED bottom-up** from a quarter-turn `half_pi` (`cos half_pi = 0 ∧ sin half_pi = 1`)
    with `pi_val := half_pi + half_pi` (ZERO `h_cos_pi` or `h_sin_shift` postulates!). -/
structure JosephsonAddTrigLaw (F : Type u) [OrderedField F] extends JosephsonTrigLaw F where
  sin_add : ∀ a b : F, sinJ (a + b) = sinJ a * cosJ b + cosJ a * sinJ b
  cos_add : ∀ a b : F, cosJ (a + b) = cosJ a * cosJ b - sinJ a * sinJ b

/-- Bottom-up derivation of `cos(π) = -1`, `sin(π) = 0`, and `sin(φ + π) = -sin(φ)`
    purely from `JosephsonAddTrigLaw` and a quarter-turn `half_pi`. -/
theorem squid_half_turn_from_quarter_turn (J : JosephsonAddTrigLaw F)
    (half_pi : F)
    (h_cos_hp : J.cosJ half_pi = 0)
    (h_sin_hp : J.sinJ half_pi = 1) :
    J.cosJ (half_pi + half_pi) = -(1 : F) ∧
    J.sinJ (half_pi + half_pi) = 0 ∧
    (∀ phi : F, J.sinJ (phi + (half_pi + half_pi)) = -(J.sinJ phi)) := by
  have h_cos_pi : J.cosJ (half_pi + half_pi) = -(1 : F) := by
    rw [J.cos_add half_pi half_pi, h_cos_hp, h_sin_hp, mul_zero, mul_one,
        sub_eq_add_neg, zero_add]
  have h_sin_pi : J.sinJ (half_pi + half_pi) = 0 := by
    rw [J.sin_add half_pi half_pi, h_cos_hp, h_sin_hp, mul_zero, zero_mul, add_zero]
  have h_shift : ∀ phi : F, J.sinJ (phi + (half_pi + half_pi)) = -(J.sinJ phi) := by
    intro phi
    rw [J.sin_add phi (half_pi + half_pi), h_cos_pi, h_sin_pi, mul_neg, mul_one, mul_zero, add_zero]
  exact ⟨h_cos_pi, h_sin_pi, h_shift⟩

/-- At half-turn `pi_val = half_pi + half_pi` derived from quarter-turn `half_pi`,
    `cosJ pi_val = -1`, `sinJ pi_val = 0`, and `uJosephson` attains its exact `2 E_J`
    Cooper-pair barrier maximum `(1 + 1) * E_J` (ZERO `h_cos_pi` postulate!). -/
theorem squid_pi_sin_zero_and_max_barrier (J : JosephsonAddTrigLaw F)
    (E_J half_pi : F)
    (h_cos_hp : J.cosJ half_pi = 0)
    (h_sin_hp : J.sinJ half_pi = 1) :
    let pi_val := half_pi + half_pi
    J.cosJ pi_val = -(1 : F) ∧
    J.sinJ pi_val = 0 ∧
    uJosephson E_J J.cosJ pi_val = (1 + 1) * E_J := by
  dsimp only
  have h_pi := squid_half_turn_from_quarter_turn J half_pi h_cos_hp h_sin_hp
  refine ⟨h_pi.1, h_pi.2.1, ?_⟩
  unfold uJosephson
  rw [h_pi.1, sub_eq_add_neg 1 (-(1 : F)), neg_neg, mul_comm E_J (1 + 1)]

/-- **Theorem 24.3b (`squid_half_quantum_destructive_interference`)**:
    At half a magnetic flux quantum (`Φ_ext = Φ₀ / 2`, zero screening `L_loop = 0`), deriving
    `pi_val := half_pi + half_pi` bottom-up from `JosephsonAddTrigLaw` and quarter-turn `half_pi`
    proves `cosJ pi_val = -1`, `sinJ pi_val = 0`, `uJosephson I_c cosJ pi_val = (1 + 1) * I_c`,
    and **exact destructive quantum supercurrent interference**
    `I_c * sinJ phi + I_c * sinJ (phi + pi_val) = 0` for ALL `phi : F` (ZERO `h_cos_pi`/`h_sin_shift`!). -/
theorem squid_half_quantum_destructive_interference (J : JosephsonAddTrigLaw F)
    {I_c half_pi : F}
    (h_cos_hp : J.cosJ half_pi = 0)
    (h_sin_hp : J.sinJ half_pi = 1) :
    let pi_val := half_pi + half_pi
    (J.sinJ pi_val = 0 ∧ uJosephson I_c J.cosJ pi_val = (1 + 1) * I_c) ∧
    ∀ phi : F, I_c * J.sinJ phi + I_c * J.sinJ (phi + pi_val) = 0 := by
  dsimp only
  have h_pi := squid_half_turn_from_quarter_turn J half_pi h_cos_hp h_sin_hp
  have h_bar := squid_pi_sin_zero_and_max_barrier J I_c half_pi h_cos_hp h_sin_hp
  refine ⟨⟨h_bar.2.1, h_bar.2.2⟩, ?_⟩
  intro phi
  rw [h_pi.2.2 phi, mul_neg, add_neg_cancel]

/-- Direct universal supercurrent cancellation corollary at half-flux-quantum phase frustration `Δφ = π`. -/
theorem squid_half_quantum_supercurrent_zero (J : JosephsonAddTrigLaw F)
    {I_c half_pi : F}
    (h_cos_hp : J.cosJ half_pi = 0)
    (h_sin_hp : J.sinJ half_pi = 1)
    (phi : F) :
    I_c * J.sinJ phi + I_c * J.sinJ (phi + (half_pi + half_pi)) = 0 :=
  (squid_half_quantum_destructive_interference J h_cos_hp h_sin_hp).2 phi

/-- Weierstrass stereographic rational sine parameterization `sinW(t) = 2t / (1 + t²)` over any `OrderedField F`. -/
def sinW (t : F) : F :=
  ((1 + 1) * t) / (1 + sq t)

/-- Weierstrass stereographic rational cosine parameterization `cosW(t) = (1 - t²) / (1 + t²)` over any `OrderedField F`. -/
def cosW (t : F) : F :=
  (1 - sq t) / (1 + sq t)

/-- Exact rational secant slope for `1 - cosW(t) = 2t² / (1 + t²)` across `[t₀, t₁]`:
    `jjWeierstrassSecant(t₀, t₁) = 2(t₀ + t₁) / ((1 + t₀²)(1 + t₁²))`. -/
def jjWeierstrassSecant (t0 t1 : F) : F :=
  ((1 + 1) * (t0 + t1)) / ((1 + sq t0) * (1 + sq t1))


/-- **Weierstrass antipodal destructive interference & `cosW → -1` barrier limit** (ZERO extra hypotheses). -/
theorem weierstrass_antipodal_destructive_interference (I_c t : F) :
    sinW (-t) = -(sinW t) ∧
    cosW (-t) = cosW t ∧
    I_c * sinW (-t) + I_c * sinW t = 0 ∧
    (cosW t + 1 = (1 + 1) / (1 + sq t) ∧ (0 : F) < cosW t + 1) := by
  have hsq_neg : sq (-t) = sq t := by unfold sq; exact neg_mul_neg t t
  have h_sin_odd : sinW (-t) = -(sinW t) := by
    unfold sinW; rw [hsq_neg, mul_neg, div_eq_mul_inv, div_eq_mul_inv, neg_mul]
  have h_cos_even : cosW (-t) = cosW t := by unfold cosW; rw [hsq_neg]
  have h_cancel : I_c * sinW (-t) + I_c * sinW t = 0 := by
    rw [h_sin_odd, mul_neg, neg_add_cancel]
  have hD_pos : (0 : F) < 1 + sq t := _root_.AxiomaticCircuits.nofOsc_p04_euclid_denom_pos t
  have hD_ne : 1 + sq t ≠ 0 := ne_of_gt hD_pos
  have h_lim_eq : cosW t + 1 = (1 + 1) / (1 + sq t) := by
    unfold cosW
    apply eq_of_mul_right_cancel hD_ne
    rw [add_mul, div_mul_cancel (1 - sq t) hD_ne, one_mul, div_mul_cancel (1 + 1) hD_ne]
    calc (1 - sq t) + (1 + sq t)
      _ = (1 + 1) + (-(sq t) + sq t) := by
          rw [sub_eq_add_neg 1 (sq t)]
          exact add_add_add_comm 1 (-(sq t)) 1 (sq t)
      _ = 1 + 1 := by rw [neg_add_cancel, add_zero]
  have h_lim_pos : (0 : F) < cosW t + 1 := by
    rw [h_lim_eq]
    exact div_pos (add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one) hD_pos
  exact ⟨h_sin_odd, h_cos_even, h_cancel, h_lim_eq, h_lim_pos⟩

/-- Helper: `sq (a / d) * (d * d) = sq a` whenever `d ≠ 0`. -/
theorem jj_sq_div_mul_sq (a : F) {d : F} (hd : d ≠ 0) :
    sq (a / d) * (d * d) = sq a := by
  unfold sq
  calc ((a / d) * (a / d)) * (d * d)
    _ = ((a / d) * d) * ((a / d) * d) := mul_mul_mul_comm (a / d) (a / d) d d
    _ = a * a := by rw [div_mul_cancel a hd]


/-- **Theorem 24.4a (`weierstrass_pythagoras`)**:
    Over ANY `OrderedField F`, the Weierstrass stereographic rational parameterization
    `(sinW t, cosW t)` satisfies `sq (sinW t) + sq (cosW t) = 1` identically for all `t : F`! -/
theorem weierstrass_pythagoras (t : F) : sq (sinW t) + sq (cosW t) = 1 := by
  let D := 1 + sq t
  have hD : D ≠ 0 := ne_of_gt (_root_.AxiomaticCircuits.nofOsc_p04_euclid_denom_pos t)
  have hDD : D * D ≠ 0 := mul_ne_zero hD hD
  apply eq_of_mul_right_cancel hDD
  unfold sinW cosW
  rw [add_mul, jj_sq_div_mul_sq ((1 + 1) * t) hD, jj_sq_div_mul_sq (1 - sq t) hD, one_mul]
  let x := sq t
  have h_term1 : sq ((1 + 1) * t) = (x + x) + (x + x) := by
    unfold sq x
    calc ((1 + 1) * t) * ((1 + 1) * t)
      _ = ((1 + 1) * (1 + 1)) * (t * t) := mul_mul_mul_comm (1 + 1) t (1 + 1) t
      _ = (1 + 1) * ((1 + 1) * (t * t)) := mul_assoc (1 + 1) (1 + 1) (t * t)
      _ = (1 + 1) * (t * t + t * t) := by rw [add_mul 1 1 (t * t), one_mul]
      _ = (t * t + t * t) + (t * t + t * t) := by rw [add_mul 1 1 (t * t + t * t), one_mul]
  have h_term2 : sq (1 - x) = (1 - x) - (x - x * x) := by
    unfold sq
    rw [mul_sub (1 - x) 1 x, mul_one, sub_mul 1 x x, one_mul]
  have h_a : (1 - x) + (x + x) = 1 + x := by
    rw [← add_assoc (1 - x) x x, sub_add_cancel 1 x]
  have h_b : (x + x) - (x - x * x) = x + x * x := by
    have h_sum : (x + x * x) + (x - x * x) = x + x := by
      calc (x + x * x) + (x - x * x)
        _ = (x + x * x) + (x + (-(x * x))) := by rw [sub_eq_add_neg x (x * x)]
        _ = (x + x) + (x * x + (-(x * x))) := add_add_add_comm x (x * x) x (-(x * x))
        _ = x + x := by rw [add_neg_cancel, add_zero]
    rw [← h_sum, add_sub_cancel (x + x * x) (x - x * x)]
  show sq ((1 + 1) * t) + sq (1 - x) = (1 + x) * (1 + x)
  calc sq ((1 + 1) * t) + sq (1 - x)
    _ = ((x + x) + (x + x)) + ((1 - x) + (-(x - x * x))) := by
        rw [h_term1, h_term2, sub_eq_add_neg (1 - x) (x - x * x)]
    _ = ((x + x) + (1 - x)) + ((x + x) + (-(x - x * x))) :=
        add_add_add_comm (x + x) (x + x) (1 - x) (-(x - x * x))
    _ = ((1 - x) + (x + x)) + ((x + x) - (x - x * x)) := by
        rw [add_comm (x + x) (1 - x), ← sub_eq_add_neg (x + x) (x - x * x)]
    _ = (1 + x) + (x + x * x) := by rw [h_a, h_b]
    _ = (1 + x) * 1 + (1 + x) * x := by rw [mul_one, add_mul 1 x x, one_mul]
    _ = (1 + x) * (1 + x) := (mul_add (1 + x) 1 x).symm

/-- Rational barrier identity `1 - cosW t = ((1 + 1) * sq t) / (1 + sq t)`. -/
theorem jj_one_sub_cosW (t : F) :
    1 - cosW t = ((1 + 1) * sq t) / (1 + sq t) := by
  have hD : 1 + sq t ≠ 0 := ne_of_gt (_root_.AxiomaticCircuits.nofOsc_p04_euclid_denom_pos t)
  apply eq_of_mul_right_cancel hD
  unfold cosW
  rw [sub_mul, one_mul, div_mul_cancel (1 - sq t) hD, div_mul_cancel ((1 + 1) * sq t) hD]
  have h_sum : (sq t + sq t) + (1 - sq t) = 1 + sq t := by
    rw [add_comm (sq t + sq t) (1 - sq t), ← add_assoc (1 - sq t) (sq t) (sq t), sub_add_cancel]
  rw [← h_sum, add_sub_cancel (sq t + sq t) (1 - sq t), add_mul 1 1 (sq t), one_mul]

/-- Exact Weierstrass rational secant factorization:
    `(1 - cosW t1) - (1 - cosW t0) = jjWeierstrassSecant t0 t1 * (t1 - t0)`. -/
theorem jj_weierstrass_secant_factorization (t0 t1 : F) :
    (1 - cosW t1) - (1 - cosW t0) = jjWeierstrassSecant t0 t1 * (t1 - t0) := by
  let D0 := 1 + sq t0
  let D1 := 1 + sq t1
  have hD0 : D0 ≠ 0 := ne_of_gt (_root_.AxiomaticCircuits.nofOsc_p04_euclid_denom_pos t0)
  have hD1 : D1 ≠ 0 := ne_of_gt (_root_.AxiomaticCircuits.nofOsc_p04_euclid_denom_pos t1)
  have hD01 : D0 * D1 ≠ 0 := mul_ne_zero hD0 hD1
  rw [jj_one_sub_cosW t1, jj_one_sub_cosW t0]
  unfold jjWeierstrassSecant
  show (((1 + 1) * sq t1) / D1 - ((1 + 1) * sq t0) / D0) =
       (((1 + 1) * (t0 + t1)) / (D0 * D1)) * (t1 - t0)
  apply eq_of_mul_right_cancel hD01
  have h_lhs :
      ((((1 + 1) * sq t1) / D1 - ((1 + 1) * sq t0) / D0) * (D0 * D1)) =
        (1 + 1) * (sq t1 - sq t0) := by
    have h1 : (((1 + 1) * sq t1) / D1) * (D0 * D1) = ((1 + 1) * sq t1) * D0 := by
      rw [mul_comm D0 D1, ← mul_assoc (((1 + 1) * sq t1) / D1) D1 D0,
          div_mul_cancel ((1 + 1) * sq t1) hD1]
    have h0 : (((1 + 1) * sq t0) / D0) * (D0 * D1) = ((1 + 1) * sq t0) * D1 := by
      rw [← mul_assoc (((1 + 1) * sq t0) / D0) D0 D1,
          div_mul_cancel ((1 + 1) * sq t0) hD0]
    have h_core : sq t1 * D0 - sq t0 * D1 = sq t1 - sq t0 := by
      unfold D0 D1
      calc sq t1 * (1 + sq t0) - sq t0 * (1 + sq t1)
        _ = (sq t1 * 1 + sq t1 * sq t0) - (sq t0 * 1 + sq t0 * sq t1) := by
            rw [mul_add, mul_add]
        _ = (sq t1 + sq t1 * sq t0) - (sq t0 + sq t1 * sq t0) := by
            rw [mul_one, mul_one, mul_comm (sq t0) (sq t1)]
        _ = (sq t1 - sq t0) + (sq t1 * sq t0 - sq t1 * sq t0) :=
            (sub_add_sub_comm (sq t1) (sq t0) (sq t1 * sq t0) (sq t1 * sq t0)).symm
        _ = sq t1 - sq t0 := by rw [sub_self, add_zero]
    calc ((((1 + 1) * sq t1) / D1 - ((1 + 1) * sq t0) / D0) * (D0 * D1))
      _ = (((1 + 1) * sq t1) / D1) * (D0 * D1) - (((1 + 1) * sq t0) / D0) * (D0 * D1) :=
          sub_mul _ _ (D0 * D1)
      _ = ((1 + 1) * sq t1) * D0 - ((1 + 1) * sq t0) * D1 := by rw [h1, h0]
      _ = (1 + 1) * (sq t1 * D0) - (1 + 1) * (sq t0 * D1) := by
          rw [mul_assoc (1 + 1) (sq t1) D0, mul_assoc (1 + 1) (sq t0) D1]
      _ = (1 + 1) * (sq t1 * D0 - sq t0 * D1) := (mul_sub (1 + 1) _ _).symm
      _ = (1 + 1) * (sq t1 - sq t0) := by rw [h_core]
  have h_rhs :
      ((((1 + 1) * (t0 + t1)) / (D0 * D1)) * (t1 - t0)) * (D0 * D1) =
        (1 + 1) * (sq t1 - sq t0) := by
    calc ((((1 + 1) * (t0 + t1)) / (D0 * D1)) * (t1 - t0)) * (D0 * D1)
      _ = ((((1 + 1) * (t0 + t1)) / (D0 * D1)) * (D0 * D1)) * (t1 - t0) := by
          rw [mul_assoc, mul_comm (t1 - t0) (D0 * D1), ← mul_assoc]
      _ = ((1 + 1) * (t0 + t1)) * (t1 - t0) := by
          rw [div_mul_cancel ((1 + 1) * (t0 + t1)) hD01]
      _ = (1 + 1) * ((t0 + t1) * (t1 - t0)) := mul_assoc (1 + 1) (t0 + t1) (t1 - t0)
      _ = (1 + 1) * ((t1 - t0) * (t1 + t0)) := by
          rw [mul_comm (t0 + t1) (t1 - t0), add_comm t0 t1]
      _ = (1 + 1) * (sq t1 - sq t0) := by rw [_root_.AxiomaticCircuits.shared_874_p01_diff_mul_sum_eq_sq_sub_sq t1 t0]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 24.4b (`weierstrass_rational_josephson_witness`)**:
    Over ANY `OrderedField F` (including `ℚ`), the Weierstrass stereographic parameterization
    `sinW(t) = 2t / (1 + t²)`, `cosW(t) = (1 - t²) / (1 + t²)` gives a non-constant (`(sinW 0, cosW 0) = (0, 1)`,
    `(sinW 1, cosW 1) = (1, 0)`), globally nonsingular (`0 < 1 + t²`), exact Pythagorean (`sinW² + cosW² = 1`)
    and exact rational secant witness (`(1 - cosW t₁) - (1 - cosW t₀) = jjWeierstrassSecant(t₀, t₁) · (t₁ - t₀)`)
    satisfying exact discrete Josephson work conservation with ZERO axioms! -/
theorem weierstrass_rational_josephson_witness :
    (∀ t : F, (0 : F) < 1 + sq t) ∧
    (sinW (0 : F) = 0 ∧ cosW (0 : F) = 1 ∧ sinW (1 : F) = 1 ∧ cosW (1 : F) = 0) ∧
    (∀ t : F, sq (sinW t) + sq (cosW t) = 1) ∧
    (∀ t0 t1 : F, (1 - cosW t1) - (1 - cosW t0) = jjWeierstrassSecant t0 t1 * (t1 - t0)) ∧
    (∀ phi0_scale I_c dt t0 t1 v_bar : F,
      phi0_scale * (t1 - t0) = dt * v_bar →
      dt * (v_bar * (I_c * jjWeierstrassSecant t0 t1)) =
        uJosephson (phi0_scale * I_c) cosW t1 - uJosephson (phi0_scale * I_c) cosW t0) := by
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  have h_sq0 : sq (0 : F) = 0 := mul_zero 0
  have h_sq1 : sq (1 : F) = 1 := mul_one 1
  have h_sin0 : sinW (0 : F) = 0 := by
    unfold sinW
    rw [h_sq0, add_zero, mul_zero, div_eq_mul_inv, zero_mul]
  have h_cos0 : cosW (0 : F) = 1 := by
    unfold cosW
    rw [h_sq0, sub_zero, add_zero, div_eq_mul_inv, one_mul, ← one_mul (inv 1), mul_inv_cancel h1_ne]
  have h_sin1 : sinW (1 : F) = 1 := by
    have h11_ne : ((1 : F) + 1) ≠ 0 := two_ne_zero
    unfold sinW
    rw [h_sq1, mul_one, div_eq_mul_inv, mul_inv_cancel h11_ne]
  have h_cos1 : cosW (1 : F) = 0 := by
    unfold cosW
    rw [h_sq1, sub_self, div_eq_mul_inv, zero_mul]
  refine ⟨_root_.AxiomaticCircuits.nofOsc_p04_euclid_denom_pos, ⟨h_sin0, h_cos0, h_sin1, h_cos1⟩,
          weierstrass_pythagoras, jj_weierstrass_secant_factorization, ?_⟩
  intro phi0_scale I_c dt t0 t1 v_bar h_ac
  unfold uJosephson
  calc dt * (v_bar * (I_c * jjWeierstrassSecant t0 t1))
    _ = (dt * v_bar) * (I_c * jjWeierstrassSecant t0 t1) := (mul_assoc dt v_bar _).symm
    _ = (phi0_scale * (t1 - t0)) * (I_c * jjWeierstrassSecant t0 t1) := by rw [← h_ac]
    _ = (phi0_scale * I_c) * ((t1 - t0) * jjWeierstrassSecant t0 t1) :=
        mul_mul_mul_comm phi0_scale (t1 - t0) I_c (jjWeierstrassSecant t0 t1)
    _ = (phi0_scale * I_c) * (jjWeierstrassSecant t0 t1 * (t1 - t0)) := by
        rw [mul_comm (t1 - t0) (jjWeierstrassSecant t0 t1)]
    _ = (phi0_scale * I_c) * ((1 - cosW t1) - (1 - cosW t0)) := by
        rw [← jj_weierstrass_secant_factorization t0 t1]
    _ = (phi0_scale * I_c) * (1 - cosW t1) - (phi0_scale * I_c) * (1 - cosW t0) :=
        mul_sub (phi0_scale * I_c) (1 - cosW t1) (1 - cosW t0)

/-- Non-degenerate rational Josephson kinematics structure parameterized by Weierstrass
    stereographic coordinate `t : F`, avoiding degenerate constant `(0, 1)` witnesses. -/
structure JosephsonRationalKinematics (F : Type u) [OrderedField F] where
  sinK : F → F
  cosK : F → F
  secantK : F → F → F
  pythagoras : ∀ t : F, sq (sinK t) + sq (cosK t) = 1
  sin_zero : sinK 0 = 0
  cos_zero : cosK 0 = 1
  nondegenerate_unit : sinK 1 = 1 ∧ sinK 1 ≠ 0
  cos_diff_secant : ∀ t0 t1 : F,
    (1 - cosK t1) - (1 - cosK t0) = secantK t0 t1 * (t1 - t0)

/-- Concrete non-degenerate `JosephsonRationalKinematics` witness using `(sinW, cosW, jjWeierstrassSecant)`
    over every `OrderedField F` (ZERO axioms, `sinW 1 = 1 ≠ 0`). -/
def jjWeierstrassNonDegenerateLaw : JosephsonRationalKinematics F where
  sinK := sinW
  cosK := cosW
  secantK := jjWeierstrassSecant
  pythagoras := weierstrass_pythagoras
  sin_zero := by
    unfold sinW
    have h0 : sq (0 : F) = 0 := mul_zero 0
    rw [h0, add_zero, mul_zero, div_eq_mul_inv, zero_mul]
  cos_zero := by
    have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
    unfold cosW
    have h0 : sq (0 : F) = 0 := mul_zero 0
    rw [h0, sub_zero, add_zero, div_eq_mul_inv, one_mul, ← one_mul (inv 1), mul_inv_cancel h1_ne]
  nondegenerate_unit := by
    have h11_ne : ((1 : F) + 1) ≠ 0 := two_ne_zero
    have h_sq1 : sq (1 : F) = 1 := mul_one 1
    have h_sin1 : sinW (1 : F) = 1 := by
      unfold sinW
      rw [h_sq1, mul_one, div_eq_mul_inv, mul_inv_cancel h11_ne]
    exact ⟨h_sin1, by rw [h_sin1]; exact ne_of_gt OrderedField.zero_lt_one⟩
  cos_diff_secant := jj_weierstrass_secant_factorization

end QuantumJosephsonFluxoidModule

/-! ## Module 25: Electromechanical Lorentz-Faraday Gyrators & Maxwell-Stress Variable-Gap MEMS Actuators (Zero Lagrangian Postulates) -/

section ElectromechanicalTransducerModule

variable {F : Type u} [OrderedField F]







/-- Elementary 2D discrete-Leibniz ring helper (denominator-cleared form):
    `(a₁ + a₀)(b₁ - b₀) + (a₁ - a₀)(b₁ + b₀) = (a₁ b₁ - a₀ b₀) + (a₁ b₁ - a₀ b₀)`. -/
theorem em_bilinear_double_diff (a0 a1 b0 b1 : F) :
    (a1 + a0) * (b1 - b0) + (a1 - a0) * (b1 + b0) =
      (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0) := by
  have p1 : (a1 + a0) * (b1 - b0) = (a1 * b1 - a1 * b0) + (a0 * b1 - a0 * b0) := by
    rw [add_mul, mul_sub, mul_sub]
  have p2 : (a1 - a0) * (b1 + b0) = (a1 * b0 - a0 * b0) + (a1 * b1 - a0 * b1) := by
    rw [mul_add, sub_mul, sub_mul, add_comm (a1 * b1 - a0 * b1) (a1 * b0 - a0 * b0)]
  rw [p1, p2, add_add_add_comm,
      sub_add_sub_cancel (a1 * b1) (a1 * b0) (a0 * b0),
      add_comm (a0 * b1 - a0 * b0) (a1 * b1 - a0 * b1),
      sub_add_sub_cancel (a1 * b1) (a0 * b1) (a0 * b0)]

/-- Midpoint quadratic storage difference in `(1 + 1)` denominator form:
    `(M * sq z1) / (1 + 1) - (M * sq z0) / (1 + 1) = (M * (z1 - z0)) * ((z0 + z1) / (1 + 1))`. -/
theorem em_midpoint_quadratic_diff (M z0 z1 : F) :
    (M * sq z1) / (1 + 1) - (M * sq z0) / (1 + 1) =
      (M * (z1 - z0)) * ((z0 + z1) / (1 + 1)) := by
  show (M * sq z1) / 2 - (M * sq z0) / 2 = (M * (z1 - z0)) * ((z0 + z1) / 2)
  rw [add_comm z0 z1]
  exact midpoint_quadratic_diff M z1 z0

/-- Shifted Hooke spring midpoint quadratic storage difference:
    `(k_sp * sq (x1 - x_eq)) / (1 + 1) - (k_sp * sq (x0 - x_eq)) / (1 + 1) =
     (k_sp * (x1 - x0)) * (((x0 + x1) / (1 + 1)) - x_eq)`. -/
theorem em_shifted_spring_quadratic_diff (k_sp x0 x1 x_eq : F) :
    (k_sp * sq (x1 - x_eq)) / (1 + 1) - (k_sp * sq (x0 - x_eq)) / (1 + 1) =
      (k_sp * (x1 - x0)) * (((x0 + x1) / (1 + 1)) - x_eq) := by
  rw [em_midpoint_quadratic_diff k_sp (x0 - x_eq) (x1 - x_eq)]
  have h_diff : (x1 - x_eq) - (x0 - x_eq) = x1 - x0 := by
    rw [sub_eq_add_neg (x1 - x_eq) (x0 - x_eq), neg_sub x0 x_eq]
    exact sub_add_sub_cancel x1 x_eq x0
  have h_mid : ((x0 - x_eq) + (x1 - x_eq)) / (1 + 1) = (x0 + x1) / (1 + 1) - x_eq := by
    apply eq_of_mul_right_cancel two_ne_zero
    show (((x0 - x_eq) + (x1 - x_eq)) / 2) * 2 = ((x0 + x1) / 2 - x_eq) * 2
    rw [div_mul_cancel _ two_ne_zero, sub_mul, div_mul_cancel _ two_ne_zero]
    show (x0 - x_eq) + (x1 - x_eq) = (x0 + x1) - x_eq * 2
    rw [_root_.AxiomaticCircuits.shared_511_p05_mul_two x_eq]
    exact sub_add_sub_comm x0 x_eq x1 x_eq
  rw [h_diff, h_mid]

/-! ### Part A — Lorentz–Faraday Moving-Coil Gyrator Transducer -/

/-- Stored electro-mechanical energy of a moving-coil Lorentz-Faraday transducer:
    coil magnetic energy `(L_e i²)/2` + moving-mass kinetic energy `(m_mech u²)/2` +
    Hooke suspension potential energy `(k_sp (x - x_eq)²)/2`. -/
def lorentzStoredEnergy (L_e m_mech k_sp x_eq i u x : F) : F :=
  (L_e * sq i) / (1 + 1) + (m_mech * sq u) / (1 + 1) + (k_sp * sq (x - x_eq)) / (1 + 1)

/-- **Theorem 25.1 (`lorentz_transducer_step_conservation`)**:
    From ONLY the raw Faraday + motional back-EMF midpoint induction law
      `L_e * (i1 - i0) = dt * (v_bar - R_e * i_bar - K_BL * u_bar)`,
    kinematic midpoint relation `x1 - x0 = dt * u_bar`, and Newton–Hooke–Navier midpoint law
      `m_mech * (u1 - u0) = dt * (K_BL * i_bar - k_sp * (x_bar - x_eq) - b_visc * u_bar + F_ext)`
    (with `i_bar = (i0 + i1)/(1+1)`, `u_bar = (u0 + u1)/(1+1)`, `x_bar = (x0 + x1)/(1+1)`),
    the skew-symmetric Lorentz-Faraday gyrator coupling `± dt * K_BL * i_bar * u_bar` cancels
    identically without any postulated Lagrangian or Hamiltonian, yielding exact step conservation:
      `ΔE_stored + dt * (R_e * i_bar² + b_visc * u_bar²) = dt * (v_bar * i_bar + F_ext * u_bar)`. -/
theorem lorentz_transducer_step_conservation
    (L_e R_e K_BL m_mech k_sp b_visc x_eq dt v_bar F_ext
     i0 i1 u0 u1 x0 x1 i_bar u_bar x_bar : F)
    (h_i_bar : i_bar = (i0 + i1) / (1 + 1))
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_faraday : L_e * (i1 - i0) = dt * (v_bar - R_e * i_bar - K_BL * u_bar))
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (K_BL * i_bar - k_sp * (x_bar - x_eq) - b_visc * u_bar + F_ext)) :
    ((L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1) + (k_sp * sq (x1 - x_eq)) / (1 + 1)) -
    ((L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1) + (k_sp * sq (x0 - x_eq)) / (1 + 1)) +
      dt * (R_e * sq i_bar + b_visc * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar) := by
  let dEL := (L_e * sq i1) / (1 + 1) - (L_e * sq i0) / (1 + 1)
  let dEm := (m_mech * sq u1) / (1 + 1) - (m_mech * sq u0) / (1 + 1)
  let dEk := (k_sp * sq (x1 - x_eq)) / (1 + 1) - (k_sp * sq (x0 - x_eq)) / (1 + 1)
  let P_gyr := (K_BL * i_bar) * u_bar
  have h_gyr_comm : (K_BL * u_bar) * i_bar = P_gyr := by
    unfold P_gyr
    rw [mul_assoc K_BL u_bar i_bar, mul_comm u_bar i_bar, ← mul_assoc K_BL i_bar u_bar]
  have h_elec : dEL + dt * (R_e * sq i_bar) = dt * (v_bar * i_bar - P_gyr) := by
    have h1 : dEL = dt * ((v_bar * i_bar - P_gyr) - R_e * sq i_bar) := by
      unfold dEL
      rw [em_midpoint_quadratic_diff L_e i0 i1, ← h_i_bar, h_faraday,
          mul_assoc dt ((v_bar - R_e * i_bar) - K_BL * u_bar) i_bar,
          sub_mul, sub_mul, mul_assoc R_e i_bar i_bar, h_gyr_comm]
      unfold sq
      have h_swap :
          (v_bar * i_bar - R_e * (i_bar * i_bar)) - P_gyr =
          (v_bar * i_bar - P_gyr) - R_e * (i_bar * i_bar) := by
        rw [sub_eq_add_neg (v_bar * i_bar - R_e * (i_bar * i_bar)) P_gyr,
            sub_eq_add_neg (v_bar * i_bar) (R_e * (i_bar * i_bar)),
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (v_bar * i_bar) (-(R_e * (i_bar * i_bar))) (-P_gyr),
            ← sub_eq_add_neg (v_bar * i_bar) P_gyr,
            ← sub_eq_add_neg (v_bar * i_bar - P_gyr) (R_e * (i_bar * i_bar))]
      rw [h_swap]
    rw [h1, mul_sub, sub_add_cancel]
  have h_spring : dEk = dt * ((k_sp * (x_bar - x_eq)) * u_bar) := by
    unfold dEk
    rw [em_shifted_spring_quadratic_diff k_sp x0 x1 x_eq, ← h_x_bar, h_kin]
    calc (k_sp * (dt * u_bar)) * (x_bar - x_eq)
      _ = ((k_sp * dt) * u_bar) * (x_bar - x_eq) := by rw [mul_assoc k_sp dt u_bar]
      _ = ((dt * k_sp) * u_bar) * (x_bar - x_eq) := by rw [mul_comm k_sp dt]
      _ = dt * ((k_sp * u_bar) * (x_bar - x_eq)) := by
          rw [mul_assoc dt k_sp u_bar, mul_assoc dt (k_sp * u_bar) (x_bar - x_eq)]
      _ = dt * ((k_sp * (x_bar - x_eq)) * u_bar) := by
          rw [mul_assoc k_sp u_bar (x_bar - x_eq), mul_comm u_bar (x_bar - x_eq),
              ← mul_assoc k_sp (x_bar - x_eq) u_bar]
  have h_mech : (dEm + dEk) + dt * (b_visc * sq u_bar) = dt * (P_gyr + F_ext * u_bar) := by
    let P_sp := (k_sp * (x_bar - x_eq)) * u_bar
    have h_m1 : dEm = dt * (((P_gyr - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) := by
      unfold dEm
      rw [em_midpoint_quadratic_diff m_mech u0 u1, ← h_u_bar, h_newton,
          mul_assoc dt (((K_BL * i_bar - k_sp * (x_bar - x_eq)) - b_visc * u_bar) + F_ext) u_bar,
          add_mul, sub_mul, sub_mul, mul_assoc b_visc u_bar u_bar]
      rfl
    have h_sum_mk : dEm + dEk = dt * ((P_gyr + F_ext * u_bar) - b_visc * sq u_bar) := by
      have h_sp_eq : dEk = dt * P_sp := h_spring
      rw [h_m1, h_sp_eq, ← mul_add]
      have h_in :
          (((P_gyr - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) + P_sp =
          (P_gyr + F_ext * u_bar) - b_visc * sq u_bar := by
        calc (((P_gyr - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) + P_sp
          _ = (((P_gyr - P_sp) - b_visc * sq u_bar) + P_sp) + F_ext * u_bar :=
              _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm _ (F_ext * u_bar) P_sp
          _ = (((P_gyr - P_sp) + P_sp) - b_visc * sq u_bar) + F_ext * u_bar := by
              rw [sub_eq_add_neg (P_gyr - P_sp) (b_visc * sq u_bar),
                  _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (P_gyr - P_sp) (-(b_visc * sq u_bar)) P_sp,
                  ← sub_eq_add_neg ((P_gyr - P_sp) + P_sp) (b_visc * sq u_bar)]
          _ = (P_gyr - b_visc * sq u_bar) + F_ext * u_bar := by rw [sub_add_cancel P_gyr P_sp]
          _ = (P_gyr + F_ext * u_bar) - b_visc * sq u_bar := by
              rw [sub_eq_add_neg P_gyr (b_visc * sq u_bar),
                  _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm P_gyr (-(b_visc * sq u_bar)) (F_ext * u_bar),
                  ← sub_eq_add_neg (P_gyr + F_ext * u_bar) (b_visc * sq u_bar)]
      rw [h_in]
    rw [h_sum_mk, mul_sub, sub_add_cancel]
  have h_split :
      ((L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1) + (k_sp * sq (x1 - x_eq)) / (1 + 1)) -
      ((L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1) + (k_sp * sq (x0 - x_eq)) / (1 + 1)) =
      dEL + (dEm + dEk) := by
    unfold dEL dEm dEk
    rw [← sub_add_sub_comm
          ((L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1))
          ((L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1))
          ((k_sp * sq (x1 - x_eq)) / (1 + 1))
          ((k_sp * sq (x0 - x_eq)) / (1 + 1)),
        ← sub_add_sub_comm ((L_e * sq i1) / (1 + 1)) ((L_e * sq i0) / (1 + 1))
          ((m_mech * sq u1) / (1 + 1)) ((m_mech * sq u0) / (1 + 1)),
        add_assoc]
  rw [h_split, mul_add dt (R_e * sq i_bar) (b_visc * sq u_bar),
      add_add_add_comm dEL (dEm + dEk) (dt * (R_e * sq i_bar)) (dt * (b_visc * sq u_bar)),
      h_elec, h_mech, ← mul_add,
      sub_eq_add_neg (v_bar * i_bar) P_gyr,
      add_assoc (v_bar * i_bar) (-P_gyr) (P_gyr + F_ext * u_bar),
      ← add_assoc (-P_gyr) P_gyr (F_ext * u_bar),
      neg_add_cancel P_gyr, zero_add]

/-- **Theorem 25.2 (`lorentz_transducer_passive_decay`)**:
    Under unforced / short-circuit & zero-external-load terminals (`v_bar = 0`, `F_ext = 0`)
    with passive parameters (`0 ≤ dt`, `0 ≤ R_e`, `0 ≤ b_visc`), total stored electro-mechanical
    energy of the Lorentz-Faraday moving-coil transducer at step 1 never exceeds step 0! -/
theorem lorentz_transducer_passive_decay
    (L_e R_e K_BL m_mech k_sp b_visc x_eq dt v_bar F_ext
     i0 i1 u0 u1 x0 x1 i_bar u_bar x_bar : F)
    (h_i_bar : i_bar = (i0 + i1) / (1 + 1))
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_faraday : L_e * (i1 - i0) = dt * (v_bar - R_e * i_bar - K_BL * u_bar))
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (K_BL * i_bar - k_sp * (x_bar - x_eq) - b_visc * u_bar + F_ext))
    (hv0 : v_bar = 0)
    (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt)
    (hRe : (0 : F) ≤ R_e)
    (hb : (0 : F) ≤ b_visc) :
    ((L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1) + (k_sp * sq (x1 - x_eq)) / (1 + 1)) ≤
    ((L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1) + (k_sp * sq (x0 - x_eq)) / (1 + 1)) := by
  let E1 := (L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1) + (k_sp * sq (x1 - x_eq)) / (1 + 1)
  let E0 := (L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1) + (k_sp * sq (x0 - x_eq)) / (1 + 1)
  let Q_diss := dt * (R_e * sq i_bar + b_visc * sq u_bar)
  have h_cons : (E1 - E0) + Q_diss = dt * (v_bar * i_bar + F_ext * u_bar) :=
    lorentz_transducer_step_conservation L_e R_e K_BL m_mech k_sp b_visc x_eq dt v_bar F_ext
      i0 i1 u0 u1 x0 x1 i_bar u_bar x_bar h_i_bar h_u_bar h_x_bar h_faraday h_kin h_newton
  have h_rhs0 : dt * (v_bar * i_bar + F_ext * u_bar) = 0 := by
    rw [hv0, hF0, zero_mul, zero_mul, add_zero, mul_zero]
  have h_zero : (E1 - E0) + Q_diss = 0 := h_cons.trans h_rhs0
  have h_diss_eq : Q_diss = E0 - E1 := by
    rw [eq_neg_of_add_eq_zero h_zero, neg_sub E1 E0]
  have h_diss_nn : (0 : F) ≤ Q_diss :=
    mul_nonneg hdt (add_nonneg (mul_nonneg hRe (sq_nonneg i_bar)) (mul_nonneg hb (sq_nonneg u_bar)))
  rw [h_diss_eq] at h_diss_nn
  exact hyst_sub_nonneg_iff.mp h_diss_nn

/-! ### Part B — Maxwell-Stress Electrostatic Variable-Gap MEMS Actuator -/

/-- Electrostatic parallel-plate gap field energy derived from uniform-gap Gauss field `E = q / (ε A)`
    integrated over gap volume `A · (g₀ - x)`:
    `U_MEMS(q, x) = ((g₀ - x) · q²) / (2 ε A)`. -/
def uMems (epsA g0 q x : F) : F :=
  ((g0 - x) * sq q) / ((1 + 1) * epsA)

/-- Discrete midpoint Gauss gap voltage across a variable-gap parallel-plate MEMS capacitor:
    `v̄_MEMS = ((g₀ - x̄) · q̄) / (ε A)`. -/
def vBarMems (epsA g0 q0 q1 x0 x1 : F) : F :=
  ((g0 - (x0 + x1) / (1 + 1)) * ((q0 + q1) / (1 + 1))) / epsA

/-- Discrete Maxwell-stress electrostatic plate attraction force `(1/2) ε A E² = q² / (2 ε A)`
    evaluated via quadratic charge average `(q₀² + q₁²) / (4 ε A)`:
    `F_Maxwell = (q₀² + q₁²) / (4 ε A)`. -/
def fMaxwellMems (epsA q0 q1 : F) : F :=
  (sq q0 + sq q1) / (((1 + 1) + (1 + 1)) * epsA)

/-- Prefixed field numeral constants for exact algebraic MEMS pull-in theorems:
    `3_F`, `4_F`, `8_F`, and `27_F = 3_F³`. -/
def memsThreeF : F := ((1 : F) + 1) + 1
def memsFourF : F := ((1 : F) + 1) + (1 + 1)
def memsEightF : F := (memsFourF : F) + memsFourF
def memsTwentySevenF : F := (memsThreeF : F) * (memsThreeF * memsThreeF)

/-- **Theorem 25.3 (`mems_maxwell_force_nonneg_and_pos`)**:
    For any `0 < epsA`, the discrete Maxwell-stress electrostatic force `fMaxwellMems epsA q0 q1`
    is unconditionally nonnegative (purely attractive toward closing the gap regardless of charge
    polarity `±q`!), and strictly positive whenever `q1 ≠ 0`! -/
theorem mems_maxwell_force_nonneg_and_pos {epsA : F} (q0 q1 : F) (hepsA : (0 : F) < epsA) :
    (0 : F) ≤ fMaxwellMems epsA q0 q1 ∧
    (q1 ≠ 0 → (0 : F) < fMaxwellMems epsA q0 q1) := by
  unfold fMaxwellMems
  have h_denom_pos : (0 : F) < ((1 + 1) + (1 + 1)) * epsA :=
    OrderedField.mul_pos four_pos hepsA
  constructor
  · exact _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (add_nonneg (sq_nonneg q0) (sq_nonneg q1)) h_denom_pos
  · intro hq1
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg q0) (sq_pos_of_ne_zero hq1)) h_denom_pos

/-- **Theorem 25.4 (`mems_electrostatic_bilinear_work_decomp`)**:
    From ONLY discrete charge continuity `q1 - q0 = dt * i_bar` and plate kinematics
    `x1 - x0 = dt * u_bar` (`0 < epsA`), the electrostatic gap energy increment satisfies
    the exact 2D polynomial discrete-gradient identity:
      `uMems epsA g0 q1 x1 - uMems epsA g0 q0 x0 =`
      `  dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar) - dt * (fMaxwellMems epsA q0 q1 * u_bar)`. -/
theorem mems_electrostatic_bilinear_work_decomp
    {epsA : F} (g0 dt q0 q1 x0 x1 i_bar u_bar : F)
    (hepsA : (0 : F) < epsA)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar) :
    uMems epsA g0 q1 x1 - uMems epsA g0 q0 x0 =
      dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar) - dt * (fMaxwellMems epsA q0 q1 * u_bar) := by
  let a0 := g0 - x0
  let a1 := g0 - x1
  let b0 := sq q0
  let b1 := sq q1
  let D := ((1 + 1) + (1 + 1)) * epsA
  have h2_ne : ((1 : F) + 1) ≠ 0 := two_ne_zero
  have heps_ne : epsA ≠ 0 := ne_of_gt hepsA
  have h2eps_ne : (1 + 1) * epsA ≠ 0 := mul_ne_zero h2_ne heps_ne
  have hD_ne : D ≠ 0 := ne_of_gt (OrderedField.mul_pos four_pos hepsA)
  have hD_split_2 : D = ((1 + 1) * epsA) * (1 + 1) := by
    unfold D
    calc ((1 + 1) + (1 + 1)) * epsA
      _ = (1 + 1) * epsA + (1 + 1) * epsA := add_mul (1 + 1) (1 + 1) epsA
      _ = ((1 + 1) * epsA) * (1 + 1) := (_root_.AxiomaticCircuits.shared_511_p05_mul_two ((1 + 1) * epsA)).symm
  have hD_split_4 : D = epsA * ((1 + 1) * (1 + 1)) := by
    unfold D
    rw [mul_comm ((1 + 1) + (1 + 1)) epsA, show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1) from _root_.AxiomaticCircuits.shared_511_p05_mul_two ((1 : F) + 1)]
  apply eq_of_mul_right_cancel hD_ne
  have h_lhs :
      (uMems epsA g0 q1 x1 - uMems epsA g0 q0 x0) * D =
        (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0) := by
    unfold uMems
    rw [sub_mul]
    have h_u1 : ((a1 * b1) / ((1 + 1) * epsA)) * D = (a1 * b1) * (1 + 1) := by
      rw [hD_split_2, ← mul_assoc, div_mul_cancel (a1 * b1) h2eps_ne]
    have h_u0 : ((a0 * b0) / ((1 + 1) * epsA)) * D = (a0 * b0) * (1 + 1) := by
      rw [hD_split_2, ← mul_assoc, div_mul_cancel (a0 * b0) h2eps_ne]
    change (((a1 * b1) / ((1 + 1) * epsA)) * D - ((a0 * b0) / ((1 + 1) * epsA)) * D) =
           (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0)
    rw [h_u1, h_u0, ← sub_mul (a1 * b1) (a0 * b0) (1 + 1), show (a1 * b1 - a0 * b0) * (1 + 1) = (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0) from _root_.AxiomaticCircuits.shared_511_p05_mul_two (a1 * b1 - a0 * b0)]
  have h_vbar_D :
      vBarMems epsA g0 q0 q1 x0 x1 * D = (a1 + a0) * (q0 + q1) := by
    unfold vBarMems
    rw [hD_split_4, ← mul_assoc, div_mul_cancel _ heps_ne,
        mul_mul_mul_comm (g0 - (x0 + x1) / (1 + 1)) ((q0 + q1) / (1 + 1)) (1 + 1) (1 + 1)]
    have h_q2 : ((q0 + q1) / (1 + 1)) * (1 + 1) = q0 + q1 :=
      div_mul_cancel (q0 + q1) h2_ne
    have h_x2 : (g0 - (x0 + x1) / (1 + 1)) * (1 + 1) = a1 + a0 := by
      rw [sub_mul g0 ((x0 + x1) / (1 + 1)) (1 + 1),
          div_mul_cancel (x0 + x1) h2_ne, show g0 * (1 + 1) = g0 + g0 from _root_.AxiomaticCircuits.shared_511_p05_mul_two g0]
      unfold a1 a0
      rw [add_comm x0 x1]
      exact (sub_add_sub_comm g0 x1 g0 x0).symm
    rw [h_x2, h_q2]
  have h_elec_term :
      (dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar)) * D = (a1 + a0) * (b1 - b0) := by
    calc (dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar)) * D
      _ = (vBarMems epsA g0 q0 q1 x0 x1 * D) * (dt * i_bar) := by
          rw [mul_comm (vBarMems epsA g0 q0 q1 x0 x1) i_bar,
              ← mul_assoc dt i_bar (vBarMems epsA g0 q0 q1 x0 x1),
              mul_assoc (dt * i_bar) (vBarMems epsA g0 q0 q1 x0 x1) D,
              mul_comm (dt * i_bar) (vBarMems epsA g0 q0 q1 x0 x1 * D)]
      _ = ((a1 + a0) * (q0 + q1)) * (q1 - q0) := by rw [h_vbar_D, ← h_charge]
      _ = (a1 + a0) * ((q1 - q0) * (q1 + q0)) := by
          rw [mul_assoc (a1 + a0) (q0 + q1) (q1 - q0),
              mul_comm (q0 + q1) (q1 - q0), add_comm q0 q1]
      _ = (a1 + a0) * (b1 - b0) := by
          unfold b1 b0
          rw [_root_.AxiomaticCircuits.shared_874_p01_diff_mul_sum_eq_sq_sub_sq q1 q0]
  have h_fmax_D : fMaxwellMems epsA q0 q1 * D = b1 + b0 := by
    unfold fMaxwellMems
    change ((b0 + b1) / D) * D = b1 + b0
    rw [div_mul_cancel (b0 + b1) hD_ne, add_comm b0 b1]
  have h_mech_term :
      (dt * (fMaxwellMems epsA q0 q1 * u_bar)) * D = (a0 - a1) * (b1 + b0) := by
    have h_dx : x1 - x0 = a0 - a1 := by
      unfold a0 a1
      exact (_root_.AxiomaticCircuits.shared_421_s09_of_sub_sub_sub_cancel_left g0 x0 x1).symm
    calc (dt * (fMaxwellMems epsA q0 q1 * u_bar)) * D
      _ = (dt * u_bar) * (fMaxwellMems epsA q0 q1 * D) := by
          rw [mul_comm (fMaxwellMems epsA q0 q1) u_bar,
              ← mul_assoc dt u_bar (fMaxwellMems epsA q0 q1),
              mul_assoc (dt * u_bar) (fMaxwellMems epsA q0 q1) D]
      _ = (a0 - a1) * (b1 + b0) := by rw [← h_kin, h_dx, h_fmax_D]
  have h_rhs :
      (dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar) - dt * (fMaxwellMems epsA q0 q1 * u_bar)) * D =
        (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0) := by
    rw [sub_mul, h_elec_term, h_mech_term,
        sub_eq_add_neg ((a1 + a0) * (b1 - b0)) ((a0 - a1) * (b1 + b0)),
        ← neg_mul (a0 - a1) (b1 + b0), neg_sub a0 a1]
    exact em_bilinear_double_diff a0 a1 b0 b1
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 25.5 (`mems_actuator_step_conservation`)**:
    Coupling the 2D electrostatic discrete-gradient law (`mems_electrostatic_bilinear_work_decomp`)
    with Newton–Hooke–Navier plate mechanics
      `m_mech * (u1 - u0) = dt * (fMaxwellMems epsA q0 q1 - k_sp * x_bar - b_visc * u_bar + F_ext)`
    cancels the internal Maxwell-stress electro-mechanical work `± dt * (fMaxwellMems * u_bar)`
    identically, yielding exact coupled step energy conservation:
      `ΔE_MEMS + dt * (b_visc * u_bar²) = dt * (vBarMems * i_bar + F_ext * u_bar)`. -/
theorem mems_actuator_step_conservation
    {epsA : F}
    (g0 m_mech k_sp b_visc dt F_ext q0 q1 x0 x1 u0 u1 i_bar u_bar x_bar : F)
    (hepsA : (0 : F) < epsA)
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (fMaxwellMems epsA q0 q1 - k_sp * x_bar - b_visc * u_bar + F_ext)) :
    (uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1) + (k_sp * sq x1) / (1 + 1)) -
    (uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1) + (k_sp * sq x0) / (1 + 1)) +
      dt * (b_visc * sq u_bar) =
    dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar + F_ext * u_bar) := by
  let dUe := uMems epsA g0 q1 x1 - uMems epsA g0 q0 x0
  let dEm := (m_mech * sq u1) / (1 + 1) - (m_mech * sq u0) / (1 + 1)
  let dEk := (k_sp * sq x1) / (1 + 1) - (k_sp * sq x0) / (1 + 1)
  let fMax := fMaxwellMems epsA q0 q1
  let vBar := vBarMems epsA g0 q0 q1 x0 x1
  have h_elec : dUe = dt * (vBar * i_bar) - dt * (fMax * u_bar) :=
    mems_electrostatic_bilinear_work_decomp g0 dt q0 q1 x0 x1 i_bar u_bar hepsA h_charge h_kin
  have h_spring : dEk = dt * ((k_sp * x_bar) * u_bar) := by
    unfold dEk
    rw [em_midpoint_quadratic_diff k_sp x0 x1, ← h_x_bar, h_kin]
    calc (k_sp * (dt * u_bar)) * x_bar
      _ = ((k_sp * dt) * u_bar) * x_bar := by rw [mul_assoc k_sp dt u_bar]
      _ = ((dt * k_sp) * u_bar) * x_bar := by rw [mul_comm k_sp dt]
      _ = dt * ((k_sp * u_bar) * x_bar) := by
          rw [mul_assoc dt k_sp u_bar, mul_assoc dt (k_sp * u_bar) x_bar]
      _ = dt * ((k_sp * x_bar) * u_bar) := by
          rw [mul_assoc k_sp u_bar x_bar, mul_comm u_bar x_bar, ← mul_assoc k_sp x_bar u_bar]
  have h_mech : (dEm + dEk) + dt * (b_visc * sq u_bar) = dt * (fMax * u_bar + F_ext * u_bar) := by
    let P_sp := (k_sp * x_bar) * u_bar
    have h_m1 : dEm = dt * (((fMax * u_bar - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) := by
      unfold dEm
      rw [em_midpoint_quadratic_diff m_mech u0 u1, ← h_u_bar, h_newton,
          mul_assoc dt (((fMaxwellMems epsA q0 q1 - k_sp * x_bar) - b_visc * u_bar) + F_ext) u_bar,
          add_mul, sub_mul, sub_mul, mul_assoc b_visc u_bar u_bar]
      rfl
    have h_sum_mk : dEm + dEk = dt * ((fMax * u_bar + F_ext * u_bar) - b_visc * sq u_bar) := by
      have h_sp_eq : dEk = dt * P_sp := h_spring
      rw [h_m1, h_sp_eq, ← mul_add]
      have h_in :
          (((fMax * u_bar - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) + P_sp =
          (fMax * u_bar + F_ext * u_bar) - b_visc * sq u_bar := by
        calc (((fMax * u_bar - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) + P_sp
          _ = (((fMax * u_bar - P_sp) - b_visc * sq u_bar) + P_sp) + F_ext * u_bar :=
              _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm _ (F_ext * u_bar) P_sp
          _ = (((fMax * u_bar - P_sp) + P_sp) - b_visc * sq u_bar) + F_ext * u_bar := by
              rw [sub_eq_add_neg (fMax * u_bar - P_sp) (b_visc * sq u_bar),
                  _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (fMax * u_bar - P_sp) (-(b_visc * sq u_bar)) P_sp,
                  ← sub_eq_add_neg ((fMax * u_bar - P_sp) + P_sp) (b_visc * sq u_bar)]
          _ = (fMax * u_bar - b_visc * sq u_bar) + F_ext * u_bar := by
              rw [sub_add_cancel (fMax * u_bar) P_sp]
          _ = (fMax * u_bar + F_ext * u_bar) - b_visc * sq u_bar := by
              rw [sub_eq_add_neg (fMax * u_bar) (b_visc * sq u_bar),
                  _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (fMax * u_bar) (-(b_visc * sq u_bar)) (F_ext * u_bar),
                  ← sub_eq_add_neg (fMax * u_bar + F_ext * u_bar) (b_visc * sq u_bar)]
      rw [h_in]
    rw [h_sum_mk, mul_sub, sub_add_cancel]
  have h_split :
      (uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1) + (k_sp * sq x1) / (1 + 1)) -
      (uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1) + (k_sp * sq x0) / (1 + 1)) =
      dUe + (dEm + dEk) := by
    unfold dUe dEm dEk
    rw [← sub_add_sub_comm
          (uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1))
          (uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1))
          ((k_sp * sq x1) / (1 + 1))
          ((k_sp * sq x0) / (1 + 1)),
        ← sub_add_sub_comm (uMems epsA g0 q1 x1) (uMems epsA g0 q0 x0)
          ((m_mech * sq u1) / (1 + 1)) ((m_mech * sq u0) / (1 + 1)),
        add_assoc]
  rw [h_split, add_assoc dUe (dEm + dEk) (dt * (b_visc * sq u_bar)),
      h_elec, h_mech, mul_add dt (fMax * u_bar) (F_ext * u_bar),
      ← add_assoc (dt * (vBar * i_bar) - dt * (fMax * u_bar)) (dt * (fMax * u_bar)) (dt * (F_ext * u_bar)),
      sub_add_cancel (dt * (vBar * i_bar)) (dt * (fMax * u_bar)),
      ← mul_add]

/-- Unforced open-circuit (`i_bar = 0`, `F_ext = 0`) passive energy decay of the variable-gap MEMS actuator. -/
theorem mems_actuator_passive_decay
    {epsA : F}
    (g0 m_mech k_sp b_visc dt F_ext q0 q1 x0 x1 u0 u1 i_bar u_bar x_bar : F)
    (hepsA : (0 : F) < epsA)
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (fMaxwellMems epsA q0 q1 - k_sp * x_bar - b_visc * u_bar + F_ext))
    (hi0 : i_bar = 0)
    (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt)
    (hb : (0 : F) ≤ b_visc) :
    (uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1) + (k_sp * sq x1) / (1 + 1)) ≤
    (uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1) + (k_sp * sq x0) / (1 + 1)) := by
  let E1 := uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1) + (k_sp * sq x1) / (1 + 1)
  let E0 := uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1) + (k_sp * sq x0) / (1 + 1)
  let Q_diss := dt * (b_visc * sq u_bar)
  have h_cons : (E1 - E0) + Q_diss = dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar + F_ext * u_bar) :=
    mems_actuator_step_conservation g0 m_mech k_sp b_visc dt F_ext q0 q1 x0 x1 u0 u1 i_bar u_bar x_bar
      hepsA h_u_bar h_x_bar h_charge h_kin h_newton
  have h_rhs0 : dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar + F_ext * u_bar) = 0 := by
    rw [hi0, hF0, mul_zero, zero_mul, add_zero, mul_zero]
  have h_zero : (E1 - E0) + Q_diss = 0 := h_cons.trans h_rhs0
  have h_diss_eq : Q_diss = E0 - E1 := by
    rw [eq_neg_of_add_eq_zero h_zero, neg_sub E1 E0]
  have h_diss_nn : (0 : F) ≤ Q_diss :=
    mul_nonneg hdt (mul_nonneg hb (sq_nonneg u_bar))
  rw [h_diss_eq] at h_diss_nn
  exact hyst_sub_nonneg_iff.mp h_diss_nn

/-- Shifted cubic expansion helper over atomic variables `(g0 d : F)`:
    `((2 g₀ - d)² · (g₀ + d)) + (d² · (3 g₀ - d)) = 4 g₀³`. -/
theorem mems_cubic_shifted_expand (g0 d : F) :
    sq ((g0 + g0) - d) * (g0 + d) + sq d * (((g0 + g0) + g0) - d) =
      memsFourF * (g0 * sq g0) := by
  have h_four_mul : ∀ y : F, memsFourF * y = (y + y) + (y + y) := by
    intro y
    unfold memsFourF
    rw [add_mul, show ((1 : F) + 1) * y = y + y from _root_.AxiomaticCircuits.shared_485_p06_two_mul y]
  have h_pair1 :
      ((g0 + g0) - d) * (g0 + d) = ((sq g0 + sq g0) + g0 * d) - sq d := by
    have h1 : ((g0 + g0) - d) * g0 = (sq g0 + sq g0) - g0 * d := by
      unfold sq
      rw [sub_mul (g0 + g0) d g0, add_mul g0 g0 g0, mul_comm d g0]
    have h2 : ((g0 + g0) - d) * d = (g0 * d + g0 * d) - sq d := by
      unfold sq
      rw [sub_mul (g0 + g0) d d, add_mul g0 g0 d]
    calc ((g0 + g0) - d) * (g0 + d)
      _ = ((g0 + g0) - d) * g0 + ((g0 + g0) - d) * d := mul_add ((g0 + g0) - d) g0 d
      _ = ((sq g0 + sq g0) - g0 * d) + ((g0 * d + g0 * d) - sq d) := by rw [h1, h2]
      _ = (((sq g0 + sq g0) + (g0 * d + g0 * d)) - g0 * d) - sq d := by
          rw [sub_add_sub_comm (sq g0 + sq g0) (g0 * d) (g0 * d + g0 * d) (sq d),
              sub_eq_add_neg ((sq g0 + sq g0) + (g0 * d + g0 * d)) (g0 * d + sq d),
              neg_add (g0 * d) (sq d),
              ← add_assoc ((sq g0 + sq g0) + (g0 * d + g0 * d)) (-(g0 * d)) (-(sq d)),
              ← sub_eq_add_neg ((sq g0 + sq g0) + (g0 * d + g0 * d)) (g0 * d),
              ← sub_eq_add_neg (((sq g0 + sq g0) + (g0 * d + g0 * d)) - g0 * d) (sq d)]
      _ = ((sq g0 + sq g0) + g0 * d) - sq d := by
          rw [← add_assoc (sq g0 + sq g0) (g0 * d) (g0 * d), add_sub_cancel]
  have hAQ : (g0 + g0) * (sq g0 + sq g0) = memsFourF * (g0 * sq g0) := by
    rw [add_mul g0 g0 (sq g0 + sq g0), mul_add g0 (sq g0) (sq g0), h_four_mul (g0 * sq g0)]
  have hAgd : (g0 + g0) * (g0 * d) = d * (sq g0 + sq g0) := by
    unfold sq
    rw [← mul_assoc (g0 + g0) g0 d, add_mul g0 g0 g0, mul_comm (g0 * g0 + g0 * g0) d]
  have hdgd : d * (g0 * d) = g0 * sq d := by
    unfold sq
    rw [← mul_assoc d g0 d, mul_comm d g0, mul_assoc g0 d d]
  have h_cancel_5 :
      ∀ (F4 Y DA DG DD : F),
        ((F4 + Y) - DA) - ((Y + DG) - DD) = F4 - ((DA + DG) - DD) := by
    intro F4 Y DA DG DD
    apply add_right_cancel (c := (Y + DG) - DD)
    rw [sub_add_cancel]
    apply Eq.symm
    calc (F4 - ((DA + DG) - DD)) + ((Y + DG) - DD)
      _ = ((F4 - ((DA + DG) - DD)) + (Y + DG)) - DD := by
          rw [sub_eq_add_neg (Y + DG) DD,
              ← add_assoc (F4 - ((DA + DG) - DD)) (Y + DG) (-DD),
              ← sub_eq_add_neg ((F4 - ((DA + DG) - DD)) + (Y + DG)) DD]
      _ = (((F4 + DD) - (DA + DG)) + (DG + Y)) - DD := by
          have h_flip : F4 - ((DA + DG) - DD) = (F4 + DD) - (DA + DG) := by
            rw [sub_eq_add_neg F4 ((DA + DG) - DD),
                sub_eq_add_neg (DA + DG) DD,
                neg_add (DA + DG) (-DD), neg_neg DD,
                add_comm (-(DA + DG)) DD,
                ← add_assoc F4 DD (-(DA + DG)),
                ← sub_eq_add_neg (F4 + DD) (DA + DG)]
          rw [h_flip, add_comm Y DG]
      _ = (((F4 + DD) - DA) + Y) - DD := by
          have h_cancel_dg : ((F4 + DD) - (DA + DG)) + DG = (F4 + DD) - DA := by
            rw [sub_eq_add_neg (F4 + DD) (DA + DG), neg_add DA DG,
                add_assoc (F4 + DD) (-DA + -DG) DG,
                add_assoc (-DA) (-DG) DG, neg_add_cancel DG, add_zero,
                ← sub_eq_add_neg (F4 + DD) DA]
          rw [← add_assoc ((F4 + DD) - (DA + DG)) DG Y, h_cancel_dg]
      _ = (((F4 + Y) + DD) - DA) - DD := by
          rw [sub_eq_add_neg (F4 + DD) DA,
              _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (F4 + DD) (-DA) Y,
              _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm F4 DD Y,
              ← sub_eq_add_neg ((F4 + Y) + DD) DA]
      _ = (F4 + Y) - DA := by
          rw [sub_eq_add_neg ((F4 + Y) + DD) DA,
              sub_eq_add_neg (((F4 + Y) + DD) + (-DA)) DD,
              _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((F4 + Y) + DD) (-DA) (-DD),
              ← sub_eq_add_neg ((F4 + Y) + DD) DD,
              add_sub_cancel (F4 + Y) DD,
              ← sub_eq_add_neg (F4 + Y) DA]
  have h_cube :
      sq ((g0 + g0) - d) * (g0 + d) =
        memsFourF * (g0 * sq g0) - sq d * (((g0 + g0) + g0) - d) := by
    calc sq ((g0 + g0) - d) * (g0 + d)
      _ = ((g0 + g0) - d) * (((g0 + g0) - d) * (g0 + d)) := by
          unfold sq
          exact mul_assoc ((g0 + g0) - d) ((g0 + g0) - d) (g0 + d)
      _ = ((g0 + g0) - d) * (((sq g0 + sq g0) + g0 * d) - sq d) := by
          rw [h_pair1]
      _ = (((g0 + g0) * (sq g0 + sq g0) + (g0 + g0) * (g0 * d)) - (g0 + g0) * sq d) -
          ((d * (sq g0 + sq g0) + d * (g0 * d)) - d * sq d) := by
          rw [sub_mul (g0 + g0) d (((sq g0 + sq g0) + g0 * d) - sq d),
              mul_sub (g0 + g0) ((sq g0 + sq g0) + g0 * d) (sq d),
              mul_sub d ((sq g0 + sq g0) + g0 * d) (sq d),
              mul_add (g0 + g0) (sq g0 + sq g0) (g0 * d),
              mul_add d (sq g0 + sq g0) (g0 * d)]
      _ = ((memsFourF * (g0 * sq g0) + d * (sq g0 + sq g0)) - (g0 + g0) * sq d) -
          ((d * (sq g0 + sq g0) + g0 * sq d) - d * sq d) := by
          rw [hAQ, hAgd, hdgd]
      _ = memsFourF * (g0 * sq g0) - (((g0 + g0) * sq d + g0 * sq d) - d * sq d) :=
          h_cancel_5 _ _ _ _ _
      _ = memsFourF * (g0 * sq g0) - sq d * (((g0 + g0) + g0) - d) := by
          rw [← add_mul (g0 + g0) g0 (sq d),
              ← sub_mul ((g0 + g0) + g0) d (sq d),
              mul_comm (((g0 + g0) + g0) - d) (sq d)]
  rw [h_cube, sub_add_cancel]

/-- **Theorem 25.6a (`mems_pull_in_cubic_factor_identity`)**:
    Exact calculus-free cubic pull-in discriminant factorization over ANY `OrderedField F`:
      `4 g₀³ - 27 (g₀ - x)² x = (3 x - g₀)² (4 g₀ - 3 x)`!
    Proved purely by ring algebra around the `1/3`-gap shift `d = 3 x - g₀` (zero calculus!). -/
theorem mems_pull_in_cubic_factor_identity (g0 x : F) :
    memsFourF * (g0 * sq g0) - memsTwentySevenF * (sq (g0 - x) * x) =
      sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x) := by
  let u := memsThreeF * x
  let d := u - g0
  have h_three_mul : ∀ y : F, memsThreeF * y = (y + y) + y := by
    intro y
    unfold memsThreeF
    rw [add_mul, show ((1 : F) + 1) * y = y + y from _root_.AxiomaticCircuits.shared_485_p06_two_mul y, one_mul]
  have h_four_mul : ∀ y : F, memsFourF * y = (y + y) + (y + y) := by
    intro y
    unfold memsFourF
    rw [add_mul, show ((1 : F) + 1) * y = y + y from _root_.AxiomaticCircuits.shared_485_p06_two_mul y]
  have h_u_eq : g0 + d = u := by
    unfold d
    rw [add_comm g0 (u - g0)]
    exact sub_add_cancel u g0
  have h_3gx : memsThreeF * (g0 - x) = (g0 + g0) - d := by
    apply add_right_cancel (c := u)
    have hL : memsThreeF * (g0 - x) + u = (g0 + g0) + g0 := by
      unfold u
      rw [mul_sub, sub_add_cancel, h_three_mul g0]
    have hR : ((g0 + g0) - d) + u = (g0 + g0) + g0 := by
      rw [← h_u_eq, add_comm g0 d, ← add_assoc ((g0 + g0) - d) d g0, sub_add_cancel]
    exact hL.trans hR.symm
  have h_4g3x : memsFourF * g0 - u = ((g0 + g0) + g0) - d := by
    apply add_right_cancel (c := u)
    have hL : (memsFourF * g0 - u) + u = (g0 + g0) + (g0 + g0) := by
      rw [sub_add_cancel, h_four_mul g0]
    have hR : (((g0 + g0) + g0) - d) + u = (g0 + g0) + (g0 + g0) := by
      rw [← h_u_eq, add_comm g0 d, ← add_assoc (((g0 + g0) + g0) - d) d g0,
          sub_add_cancel, add_assoc (g0 + g0) g0 g0]
    exact hL.trans hR.symm
  have h_27_term : memsTwentySevenF * (sq (g0 - x) * x) = sq ((g0 + g0) - d) * (g0 + d) := by
    rw [h_u_eq, ← h_3gx]
    unfold memsTwentySevenF sq u
    calc (memsThreeF * (memsThreeF * memsThreeF)) * (((g0 - x) * (g0 - x)) * x)
      _ = ((memsThreeF * memsThreeF) * ((g0 - x) * (g0 - x))) * (memsThreeF * x) := by
          rw [mul_comm memsThreeF (memsThreeF * memsThreeF),
              mul_mul_mul_comm (memsThreeF * memsThreeF) memsThreeF ((g0 - x) * (g0 - x)) x]
      _ = ((memsThreeF * (g0 - x)) * (memsThreeF * (g0 - x))) * (memsThreeF * x) := by
          rw [mul_mul_mul_comm memsThreeF memsThreeF (g0 - x) (g0 - x)]
  change memsFourF * (g0 * sq g0) - memsTwentySevenF * (sq (g0 - x) * x) =
         sq d * (memsFourF * g0 - u)
  rw [h_27_term, h_4g3x, ← mems_cubic_shifted_expand g0 d,
      add_comm (sq ((g0 + g0) - d) * (g0 + d)) (sq d * (((g0 + g0) + g0) - d)),
      add_sub_cancel]

/-- Static MEMS equilibrium voltage-displacement relation: whenever `V = ((g0 - x) * q) / epsA`
    and `sq q / ((1 + 1) * epsA) = k_sp * x` (`0 < epsA`),
    `epsA * sq V = ((1 + 1) * k_sp) * (sq (g0 - x) * x)`. -/
theorem mems_static_equilibrium_voltage_law
    {epsA g0 k_sp x q V : F}
    (hepsA : (0 : F) < epsA)
    (hV : V = ((g0 - x) * q) / epsA)
    (h_eq : sq q / ((1 + 1) * epsA) = k_sp * x) :
    epsA * sq V = ((1 + 1) * k_sp) * (sq (g0 - x) * x) := by
  have heps_ne : epsA ≠ 0 := ne_of_gt hepsA
  have h2eps_ne : (1 + 1) * epsA ≠ 0 := mul_ne_zero two_ne_zero heps_ne
  have h_eV : epsA * V = (g0 - x) * q := by
    rw [hV]
    exact mul_div_cancel_left ((g0 - x) * q) heps_ne
  have h_q2 : sq q = ((1 + 1) * epsA) * (k_sp * x) := by
    calc sq q
      _ = (sq q / ((1 + 1) * epsA)) * ((1 + 1) * epsA) := (div_mul_cancel (sq q) h2eps_ne).symm
      _ = ((1 + 1) * epsA) * (k_sp * x) := by rw [h_eq, mul_comm (k_sp * x) ((1 + 1) * epsA)]
  apply eq_of_mul_right_cancel heps_ne
  have h_lhs : (epsA * sq V) * epsA = sq (g0 - x) * sq q := by
    unfold sq
    calc (epsA * (V * V)) * epsA
      _ = (epsA * V) * (epsA * V) := by
          rw [mul_comm (epsA * (V * V)) epsA, ← mul_assoc epsA epsA (V * V),
              mul_mul_mul_comm epsA epsA V V]
      _ = ((g0 - x) * q) * ((g0 - x) * q) := by rw [h_eV]
      _ = ((g0 - x) * (g0 - x)) * (q * q) := mul_mul_mul_comm (g0 - x) q (g0 - x) q
  have h_rhs : (((1 + 1) * k_sp) * (sq (g0 - x) * x)) * epsA = sq (g0 - x) * sq q := by
    rw [h_q2]
    calc (((1 + 1) * k_sp) * (sq (g0 - x) * x)) * epsA
      _ = (sq (g0 - x) * x) * (((1 + 1) * k_sp) * epsA) :=
          mul_comm ((1 + 1) * k_sp) (sq (g0 - x) * x) ▸ mul_assoc (sq (g0 - x) * x) ((1 + 1) * k_sp) epsA
      _ = sq (g0 - x) * (x * (((1 + 1) * k_sp) * epsA)) := mul_assoc (sq (g0 - x)) x (((1 + 1) * k_sp) * epsA)
      _ = sq (g0 - x) * (((1 + 1) * epsA) * (k_sp * x)) := by
          have h_perm : x * (((1 + 1) * k_sp) * epsA) = ((1 + 1) * epsA) * (k_sp * x) := by
            rw [mul_comm ((1 + 1) * k_sp) epsA, ← mul_assoc epsA (1 + 1) k_sp,
                mul_comm epsA (1 + 1), mul_comm x (((1 + 1) * epsA) * k_sp),
                mul_assoc ((1 + 1) * epsA) k_sp x]
          rw [h_perm]
  exact h_lhs.trans h_rhs.symm

/-- Strict positivity `0 < 4 g₀ - 3 x` everywhere on the physical non-contact domain `x ≤ g₀` (`0 < g₀`),
    since `4 g₀ - 3 x = g₀ + 3 (g₀ - x)`. -/
theorem mems_four_g0_sub_three_x_pos {g0 x : F} (hx_le : x ≤ g0) (hg0 : (0 : F) < g0) :
    (0 : F) < memsFourF * g0 - memsThreeF * x := by
  have h_decomp : memsFourF * g0 - memsThreeF * x = g0 + memsThreeF * (g0 - x) := by
    have h43 : memsFourF * g0 = g0 + memsThreeF * g0 := by
      unfold memsFourF memsThreeF
      calc ((1 + 1) + (1 + 1)) * g0
        _ = (g0 + g0) + (g0 + g0) := by rw [add_mul, show ((1 : F) + 1) * g0 = g0 + g0 from _root_.AxiomaticCircuits.shared_485_p06_two_mul g0]
        _ = g0 + ((g0 + g0) + g0) := by
            rw [add_comm (g0 + g0) (g0 + g0), add_assoc g0 g0 (g0 + g0), add_comm g0 (g0 + g0)]
        _ = g0 + (((1 + 1) + 1) * g0) := by rw [add_mul, show ((1 : F) + 1) * g0 = g0 + g0 from _root_.AxiomaticCircuits.shared_485_p06_two_mul g0, one_mul]
    rw [h43, mul_sub, sub_eq_add_neg (g0 + memsThreeF * g0) (memsThreeF * x),
        add_assoc g0 (memsThreeF * g0) (-(memsThreeF * x)),
        ← sub_eq_add_neg (memsThreeF * g0) (memsThreeF * x)]
  rw [h_decomp]
  have h_gx_nn : (0 : F) ≤ g0 - x := hyst_sub_nonneg_iff.mpr hx_le
  have h3_pos : (0 : F) < memsThreeF := three_pos
  exact add_pos_of_pos_of_nonneg hg0 (mul_nonneg (le_of_lt h3_pos) h_gx_nn)

/-- **Theorem 25.6b (`mems_static_pull_in_voltage_bound`)**:
    At ANY static electromechanical equilibrium below contact (`x ≤ g₀`, `0 < g₀`, `0 < epsA`,
    `0 ≤ k_sp`) where `V = ((g₀ - x) · q) / epsA` and `sq q / (2 · epsA) = k_sp · x`, the applied
    voltage **necessarily obeys the Pull-In Threshold Inequality**:
      `27 · (epsA · V²) ≤ 8 · (k_sp · g₀³)`  (i.e. `V² ≤ 8 k_sp g₀³ / (27 ε A)`)!
    Hence **no static equilibrium exists above `V_PI` anywhere in `x ≤ g₀`**, proved purely
    algebraically with ZERO calculus axioms! -/
theorem mems_static_pull_in_voltage_bound
    {epsA g0 k_sp x q V : F}
    (hx_le : x ≤ g0)
    (hg0 : (0 : F) < g0)
    (hepsA : (0 : F) < epsA)
    (hk_sp : (0 : F) ≤ k_sp)
    (hV : V = ((g0 - x) * q) / epsA)
    (h_eq : sq q / ((1 + 1) * epsA) = k_sp * x) :
    memsTwentySevenF * (epsA * sq V) ≤ memsEightF * (k_sp * (g0 * sq g0)) := by
  have h_vlaw : epsA * sq V = ((1 + 1) * k_sp) * (sq (g0 - x) * x) :=
    mems_static_equilibrium_voltage_law hepsA hV h_eq
  have h_eight : (memsEightF : F) = ((1 : F) + 1) * memsFourF := by
    unfold memsEightF
    exact (_root_.AxiomaticCircuits.shared_485_p06_two_mul (memsFourF : F)).symm
  have h_diff :
      memsEightF * (k_sp * (g0 * sq g0)) - memsTwentySevenF * (epsA * sq V) =
        ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) := by
    calc memsEightF * (k_sp * (g0 * sq g0)) - memsTwentySevenF * (epsA * sq V)
      _ = ((1 + 1) * k_sp) * (memsFourF * (g0 * sq g0)) -
          ((1 + 1) * k_sp) * (memsTwentySevenF * (sq (g0 - x) * x)) := by
          have h1 :
              memsEightF * (k_sp * (g0 * sq g0)) =
              ((1 + 1) * k_sp) * (memsFourF * (g0 * sq g0)) := by
            rw [h_eight, mul_mul_mul_comm ((1 : F) + 1) memsFourF k_sp (g0 * sq g0)]
          have h2 :
              memsTwentySevenF * (epsA * sq V) =
              ((1 + 1) * k_sp) * (memsTwentySevenF * (sq (g0 - x) * x)) := by
            rw [h_vlaw, ← mul_assoc (memsTwentySevenF : F) ((1 + 1) * k_sp) (sq (g0 - x) * x),
                mul_comm (memsTwentySevenF : F) ((1 + 1) * k_sp),
                mul_assoc ((1 + 1) * k_sp) (memsTwentySevenF : F) (sq (g0 - x) * x)]
          rw [h1, h2]
      _ = ((1 + 1) * k_sp) *
          (memsFourF * (g0 * sq g0) - memsTwentySevenF * (sq (g0 - x) * x)) :=
          (mul_sub ((1 + 1) * k_sp) _ _).symm
      _ = ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) := by
          rw [mems_pull_in_cubic_factor_identity g0 x]
  have h_2k_nn : (0 : F) ≤ (1 + 1) * k_sp :=
    mul_nonneg (le_of_lt two_pos) hk_sp
  have h_4g3x_nn : (0 : F) ≤ memsFourF * g0 - memsThreeF * x :=
    le_of_lt (mems_four_g0_sub_three_x_pos hx_le hg0)
  have h_rhs_nn :
      (0 : F) ≤ ((1 + 1) * k_sp) *
        (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) :=
    mul_nonneg h_2k_nn (mul_nonneg (sq_nonneg (memsThreeF * x - g0)) h_4g3x_nn)
  rw [← h_diff] at h_rhs_nn
  exact hyst_sub_nonneg_iff.mp h_rhs_nn

/-- **Theorem 25.6c (`mems_static_pull_in_equality_iff`)**:
    For strictly positive spring stiffness `0 < k_sp` and any equilibrium below contact (`x ≤ g₀`,
    `0 < g₀`, `0 < epsA`), equality at the pull-in voltage threshold
    `27 · (epsA · V²) = 8 · (k_sp · g₀³)` holds **if and only if** `x = g₀ / 3`! -/
theorem mems_static_pull_in_equality_iff
    {epsA g0 k_sp x q V : F}
    (hx_le : x ≤ g0)
    (hg0 : (0 : F) < g0)
    (hepsA : (0 : F) < epsA)
    (hk_sp : (0 : F) < k_sp)
    (hV : V = ((g0 - x) * q) / epsA)
    (h_eq : sq q / ((1 + 1) * epsA) = k_sp * x) :
    memsTwentySevenF * (epsA * sq V) = memsEightF * (k_sp * (g0 * sq g0)) ↔
      x = g0 / memsThreeF := by
  have h_vlaw : epsA * sq V = ((1 + 1) * k_sp) * (sq (g0 - x) * x) :=
    mems_static_equilibrium_voltage_law hepsA hV h_eq
  have h_eight : (memsEightF : F) = ((1 : F) + 1) * memsFourF := by
    unfold memsEightF
    exact (_root_.AxiomaticCircuits.shared_485_p06_two_mul (memsFourF : F)).symm
  have h_diff :
      memsEightF * (k_sp * (g0 * sq g0)) - memsTwentySevenF * (epsA * sq V) =
        ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) := by
    calc memsEightF * (k_sp * (g0 * sq g0)) - memsTwentySevenF * (epsA * sq V)
      _ = ((1 + 1) * k_sp) * (memsFourF * (g0 * sq g0)) -
          ((1 + 1) * k_sp) * (memsTwentySevenF * (sq (g0 - x) * x)) := by
          have h1 :
              memsEightF * (k_sp * (g0 * sq g0)) =
              ((1 + 1) * k_sp) * (memsFourF * (g0 * sq g0)) := by
            rw [h_eight, mul_mul_mul_comm ((1 : F) + 1) memsFourF k_sp (g0 * sq g0)]
          have h2 :
              memsTwentySevenF * (epsA * sq V) =
              ((1 + 1) * k_sp) * (memsTwentySevenF * (sq (g0 - x) * x)) := by
            rw [h_vlaw, ← mul_assoc (memsTwentySevenF : F) ((1 + 1) * k_sp) (sq (g0 - x) * x),
                mul_comm (memsTwentySevenF : F) ((1 + 1) * k_sp),
                mul_assoc ((1 + 1) * k_sp) (memsTwentySevenF : F) (sq (g0 - x) * x)]
          rw [h1, h2]
      _ = ((1 + 1) * k_sp) *
          (memsFourF * (g0 * sq g0) - memsTwentySevenF * (sq (g0 - x) * x)) :=
          (mul_sub ((1 + 1) * k_sp) _ _).symm
      _ = ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) := by
          rw [mems_pull_in_cubic_factor_identity g0 x]
  have h3_ne : (memsThreeF : F) ≠ 0 := ne_of_gt (three_pos (F := F))
  have h2k_ne : ((1 + 1) * k_sp) ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hk_sp)
  have h4g3x_ne : (memsFourF * g0 - memsThreeF * x) ≠ 0 :=
    ne_of_gt (mems_four_g0_sub_three_x_pos hx_le hg0)
  constructor
  · intro h_pull_eq
    have h_zero_lhs :
        memsEightF * (k_sp * (g0 * sq g0)) - memsTwentySevenF * (epsA * sq V) = 0 :=
      sub_eq_zero_iff.mpr h_pull_eq.symm
    have h_prod0 :
        ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) = 0 :=
      h_diff.symm.trans h_zero_lhs
    have h_inner0 : sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x) = 0 := by
      apply eq_of_mul_right_cancel h2k_ne
      rw [zero_mul, mul_comm _ ((1 + 1) * k_sp)]
      exact h_prod0
    have h_sq0 : sq (memsThreeF * x - g0) = 0 := by
      apply eq_of_mul_right_cancel h4g3x_ne
      rw [zero_mul]
      exact h_inner0
    have h_d0 : memsThreeF * x - g0 = 0 := by
      cases OrderedField.lt_trichotomy (memsThreeF * x - g0) 0 with
      | inl hlt =>
        have hne : memsThreeF * x - g0 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
        have hpos := sq_pos_of_ne_zero hne
        rw [h_sq0] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hpos := sq_pos_of_ne_zero (ne_of_gt hgt)
          rw [h_sq0] at hpos
          exact False.elim (OrderedField.lt_irrefl 0 hpos)
    exact (eq_div_iff_mul_eq h3_ne).mpr (sub_eq_zero_iff.mp h_d0)
  · intro hx_third
    have h_3x : memsThreeF * x = g0 := (eq_div_iff_mul_eq h3_ne).mp hx_third
    have h_d0 : memsThreeF * x - g0 = 0 := sub_eq_zero_iff.mpr h_3x
    have h_rhs0 :
        ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) = 0 := by
      unfold sq
      rw [h_d0, zero_mul, zero_mul, mul_zero]
    exact (sub_eq_zero_iff.mp (h_diff.trans h_rhs0)).symm

end ElectromechanicalTransducerModule

/-! ## Module 26: Universal Quantum-Electro-Thermo-Mechanical & 2D Radiative Network Conservation & Clausius Second Law -/

section UniversalQuantumElectroThermoMechanicalNetworkModule

variable {F : Type u} [OrderedField F]




/-- Cross-domain Lorentz-Maxwell cancellation shift identity:
    `((X + WL) - WM) + WE = X + ((WE + WL) - WM)`. -/
theorem uqetm_lorentz_maxwell_shift (X WL WM WE : F) :
    ((X + WL) - WM) + WE = X + ((WE + WL) - WM) := by
  rw [sub_eq_add_neg (X + WL) WM,
      sub_eq_add_neg (WE + WL) WM,
      _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (X + WL) (-WM) WE,
      add_assoc X WL WE,
      add_comm WL WE,
      add_assoc X (WE + WL) (-WM)]

/-- Subsystem mechanical-dissipation merge identity:
    `((A + QEJ) + QMC) + (DEM + QVIS) = ((A + DEM) + (QEJ + QVIS)) + QMC`. -/
theorem uqetm_merge_mech_diss (A QEJ QMC DEM QVIS : F) :
    ((A + QEJ) + QMC) + (DEM + QVIS) = ((A + DEM) + (QEJ + QVIS)) + QMC := by
  rw [← add_assoc ((A + QEJ) + QMC) DEM QVIS,
      _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (A + QEJ) QMC DEM,
      _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((A + QEJ) + DEM) QMC QVIS,
      _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm A QEJ DEM,
      add_assoc (A + DEM) QEJ QVIS]

/-- Subsystem reversible magnetocaloric cancellation identity:
    `(B + ((DUTH - QMC) + QSINK)) + QMC = (B + DUTH) + QSINK`. -/
theorem uqetm_cancel_magnetocaloric (B DUTH QMC QSINK : F) :
    (B + ((DUTH - QMC) + QSINK)) + QMC = (B + DUTH) + QSINK := by
  rw [add_assoc B ((DUTH - QMC) + QSINK) QMC,
      _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (DUTH - QMC) QSINK QMC,
      sub_add_cancel DUTH QMC,
      ← add_assoc B DUTH QSINK]

/-- Concrete MEMS parallel-plate variable-gap electrostatic stored energy
    `U_MEMS(q, x) = (inv2EpsA * x) * q^2` (`inv2EpsA = 1 / (2 * ε * A)` and gap `x`). -/
def uqetmMemsCapEnergy (inv2EpsA x q : F) : F :=
  (inv2EpsA * x) * sq q

/-- Exact two-state MEMS variable-gap secant branch voltage
    `v_bar_MEMS = (inv2EpsA * ((x1 + x0) / 2)) * (q1 + q0)`. -/
def uqetmMemsCapVBar (inv2EpsA x0 x1 q0 q1 : F) : F :=
  (inv2EpsA * ((x1 + x0) / 2)) * (q1 + q0)

/-- Attractive Maxwell electrostatic gap force magnitude
    `f_Maxwell = inv2EpsA * ((q1^2 + q0^2) / 2) ≥ 0` (pulling plates toward smaller gap `x`,
    exerting mechanical gap force `- f_Maxwell`). -/
def uqetmMemsMaxwellForce (inv2EpsA q0 q1 : F) : F :=
  inv2EpsA * ((sq q1 + sq q0) / 2)

/-- Unconditional non-negativity of the attractive Maxwell electrostatic gap force magnitude. -/
theorem uqetm_mems_maxwell_force_nonneg {inv2EpsA : F} (q0 q1 : F)
    (hEps : (0 : F) ≤ inv2EpsA) :
    (0 : F) ≤ uqetmMemsMaxwellForce inv2EpsA q0 q1 := by
  unfold uqetmMemsMaxwellForce
  exact mul_nonneg hEps (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg (add_nonneg (sq_nonneg q1) (sq_nonneg q0)) two_pos)

/-- Exact two-variable `(q, x)` discrete-gradient identity for a MEMS variable-gap electrostatic
    transducer (`ΔU_MEMS = v_bar * Δq + f_Maxwell * Δx`, with zero truncation error). -/
theorem uqetm_mems_cap_discrete_gradient (inv2EpsA x0 x1 q0 q1 : F) :
    uqetmMemsCapEnergy inv2EpsA x1 q1 - uqetmMemsCapEnergy inv2EpsA x0 q0 =
      uqetmMemsCapVBar inv2EpsA x0 x1 q0 q1 * (q1 - q0) +
      uqetmMemsMaxwellForce inv2EpsA q0 q1 * (x1 - x0) := by
  unfold uqetmMemsCapEnergy uqetmMemsCapVBar uqetmMemsMaxwellForce
  calc (inv2EpsA * x1) * sq q1 - (inv2EpsA * x0) * sq q0
    _ = inv2EpsA * (x1 * sq q1 - x0 * sq q0) := by
        rw [mul_assoc inv2EpsA x1 (sq q1), mul_assoc inv2EpsA x0 (sq q0), ← mul_sub]
    _ = inv2EpsA * (((x1 + x0) / 2) * (sq q1 - sq q0) +
                    (x1 - x0) * ((sq q1 + sq q0) / 2)) := by
        rw [bilinear_midpoint_diff x0 x1 (sq q0) (sq q1)]
    _ = ((inv2EpsA * ((x1 + x0) / 2)) * (q1 + q0)) * (q1 - q0) +
        (inv2EpsA * ((sq q1 + sq q0) / 2)) * (x1 - x0) := by
        rw [← _root_.AxiomaticCircuits.shared_313_diff_of_squares q1 q0,
            mul_add inv2EpsA,
            ← mul_assoc inv2EpsA ((x1 + x0) / 2) ((q1 + q0) * (q1 - q0)),
            ← mul_assoc (inv2EpsA * ((x1 + x0) / 2)) (q1 + q0) (q1 - q0),
            mul_comm (x1 - x0) ((sq q1 + sq q0) / 2),
            ← mul_assoc inv2EpsA ((sq q1 + sq q0) / 2) (x1 - x0)]

/-- Algebraic Padé-rational Cooper-pair Josephson phase potential
    `U_JJ(θ) = E_J * ((2 * θ^2) / (4 + θ^2))` approximating `E_J (1 - cos θ)` smoothly over any
    `OrderedField F` with `0 ≤ U_JJ(θ) < 2 E_J`. -/
def uqetmJosephsonPadeEnergy (EJ theta : F) : F :=
  EJ * ((2 * sq theta) / (4 + sq theta))

/-- Exact discrete-gradient Cooper-pair supercurrent for `uqetmJosephsonPadeEnergy`. -/
def uqetmJosephsonPadeSupercurrent (EJ phi0_red theta0 theta1 : F) : F :=
  (EJ * (((2 * 4) * (theta1 + theta0)) / ((4 + sq theta1) * (4 + sq theta0)))) / phi0_red

/-- Unconditional non-negativity `0 ≤ U_JJ(θ)` of the Cooper-pair Josephson phase energy. -/
theorem uqetm_josephson_pade_energy_nonneg {EJ : F} (theta : F) (hEJ : (0 : F) ≤ EJ) :
    (0 : F) ≤ uqetmJosephsonPadeEnergy EJ theta := by
  unfold uqetmJosephsonPadeEnergy
  have h_num : (0 : F) ≤ 2 * sq theta := mul_nonneg (le_of_lt two_pos) (sq_nonneg theta)
  have h_den : (0 : F) < 4 + sq theta := add_pos_of_pos_of_nonneg four_pos (sq_nonneg theta)
  exact mul_nonneg hEJ (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg h_num h_den)

/-- Exact discrete-gradient law `U_JJ(θ₁) - U_JJ(θ₀) = i_JJ_sc * (φ₀_red * (θ₁ - θ₀))` for
    quantum Josephson Cooper-pair phase storage over any `OrderedField F`. -/
theorem uqetm_josephson_pade_discrete_gradient (EJ phi0_red theta0 theta1 : F)
    (hphi0 : phi0_red ≠ 0) :
    uqetmJosephsonPadeEnergy EJ theta1 - uqetmJosephsonPadeEnergy EJ theta0 =
      uqetmJosephsonPadeSupercurrent EJ phi0_red theta0 theta1 *
        (phi0_red * (theta1 - theta0)) := by
  unfold uqetmJosephsonPadeEnergy uqetmJosephsonPadeSupercurrent
  let D1 := (4 : F) + sq theta1
  let D0 := (4 : F) + sq theta0
  have hD1_ne : D1 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg four_pos (sq_nonneg theta1))
  have hD0_ne : D0 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg four_pos (sq_nonneg theta0))
  have hD_prod : D1 * D0 ≠ 0 := mul_ne_zero hD1_ne hD0_ne
  have h_phi_cancel :
      ((EJ * (((2 * 4) * (theta1 + theta0)) / (D1 * D0))) / phi0_red) *
        (phi0_red * (theta1 - theta0)) =
      EJ * ((((2 * 4) * (theta1 + theta0)) / (D1 * D0)) * (theta1 - theta0)) := by
    rw [← mul_assoc _ phi0_red (theta1 - theta0),
        div_mul_cancel _ hphi0,
        mul_assoc EJ _ (theta1 - theta0)]
  rw [h_phi_cancel, ← mul_sub EJ]
  have h_frac :
      (2 * sq theta1) / D1 - (2 * sq theta0) / D0 =
        (((2 * 4) * (theta1 + theta0)) / (D1 * D0)) * (theta1 - theta0) := by
    apply eq_of_mul_right_cancel hD_prod
    have h_lhs :
        ((2 * sq theta1) / D1 - (2 * sq theta0) / D0) * (D1 * D0) =
          (2 * 4) * (sq theta1 - sq theta0) := by
      calc ((2 * sq theta1) / D1 - (2 * sq theta0) / D0) * (D1 * D0)
        _ = ((2 * sq theta1) / D1) * (D1 * D0) - ((2 * sq theta0) / D0) * (D1 * D0) :=
            sub_mul _ _ _
        _ = (((2 * sq theta1) / D1) * D1) * D0 - (((2 * sq theta0) / D0) * D0) * D1 := by
            rw [← mul_assoc ((2 * sq theta1) / D1) D1 D0,
                mul_comm D1 D0,
                ← mul_assoc ((2 * sq theta0) / D0) D0 D1]
        _ = (2 * sq theta1) * (4 + sq theta0) - (2 * sq theta0) * (4 + sq theta1) := by
            rw [div_mul_cancel _ hD1_ne, div_mul_cancel _ hD0_ne]
        _ = ((2 * sq theta1) * 4 + (2 * sq theta1) * sq theta0) -
            ((2 * sq theta0) * 4 + (2 * sq theta0) * sq theta1) := by
            rw [mul_add, mul_add]
        _ = ((2 * sq theta1) * 4 - (2 * sq theta0) * 4) +
            ((2 * sq theta1) * sq theta0 - (2 * sq theta0) * sq theta1) := by
            rw [sub_add_sub_comm]
        _ = (2 * 4) * (sq theta1 - sq theta0) := by
            have h_cross : (2 * sq theta1) * sq theta0 = (2 * sq theta0) * sq theta1 := by
              rw [mul_assoc 2 (sq theta1) (sq theta0),
                  mul_comm (sq theta1) (sq theta0),
                  ← mul_assoc 2 (sq theta0) (sq theta1)]
            rw [h_cross, sub_self, add_zero,
                mul_assoc 2 (sq theta1) 4, mul_comm (sq theta1) 4, ← mul_assoc 2 4 (sq theta1),
                mul_assoc 2 (sq theta0) 4, mul_comm (sq theta0) 4, ← mul_assoc 2 4 (sq theta0),
                ← mul_sub (2 * 4)]
    have h_rhs :
        ((((2 * 4) * (theta1 + theta0)) / (D1 * D0)) * (theta1 - theta0)) * (D1 * D0) =
          (2 * 4) * (sq theta1 - sq theta0) := by
      calc ((((2 * 4) * (theta1 + theta0)) / (D1 * D0)) * (theta1 - theta0)) * (D1 * D0)
        _ = ((((2 * 4) * (theta1 + theta0)) / (D1 * D0)) * (D1 * D0)) * (theta1 - theta0) := by
            rw [mul_assoc _ (theta1 - theta0) (D1 * D0),
                mul_comm (theta1 - theta0) (D1 * D0),
                ← mul_assoc _ (D1 * D0) (theta1 - theta0)]
        _ = ((2 * 4) * (theta1 + theta0)) * (theta1 - theta0) := by
            rw [div_mul_cancel _ hD_prod]
        _ = (2 * 4) * (sq theta1 - sq theta0) := by
            rw [mul_assoc (2 * 4) (theta1 + theta0) (theta1 - theta0),
                _root_.AxiomaticCircuits.shared_313_diff_of_squares theta1 theta0]
    exact h_lhs.trans h_rhs.symm
  rw [h_frac]

/-- Total conservative mechanical stored energy of translational/rotational mass `m_mech`,
    Hooke linear spring `k_hooke`, and quartic contact-bumper stop `k_bump`:
    `U_mech(v, x) = (m * v^2) / 2 + (k_hooke * (x - x_eq)^2) / 2 + (k_bump * ((x - x_eq)^2)^2) / 4`. -/
def uqetmMechKineticHookeBumperEnergy (m_mech k_hooke k_bump x_eq v x : F) : F :=
  ((m_mech * sq v) / 2 + (k_hooke * sq (x - x_eq)) / 2) +
  (k_bump * sq (sq (x - x_eq))) / 4

/-- Exact discrete-gradient restoring force for Hooke linear elasticity + quartic contact bumper. -/
def uqetmMechHookeBumperForceBar (k_hooke k_bump x_eq x0 x1 : F) : F :=
  k_hooke * (((x1 - x_eq) + (x0 - x_eq)) / 2) +
  (k_bump * ((sq (x1 - x_eq) + sq (x0 - x_eq)) * ((x1 - x_eq) + (x0 - x_eq)))) / 4

/-- Exact discrete-gradient mechanical conservation identity for translational/rotational kinetic
    energy + Hooke spring + quartic contact bumper at midpoint velocity `u_bar = (v1 + v0) / 2`. -/
theorem uqetm_mech_kinetic_hooke_bumper_grad (m_mech k_hooke k_bump x_eq v0 v1 x0 x1 : F) :
    uqetmMechKineticHookeBumperEnergy m_mech k_hooke k_bump x_eq v1 x1 -
    uqetmMechKineticHookeBumperEnergy m_mech k_hooke k_bump x_eq v0 x0 =
      (m_mech * (v1 - v0)) * ((v1 + v0) / 2) +
      uqetmMechHookeBumperForceBar k_hooke k_bump x_eq x0 x1 * (x1 - x0) := by
  unfold uqetmMechKineticHookeBumperEnergy uqetmMechHookeBumperForceBar
  let d1 := x1 - x_eq
  let d0 := x0 - x_eq
  have hd_sub : d1 - d0 = x1 - x0 := by
    show (x1 - x_eq) - (x0 - x_eq) = x1 - x0
    rw [sub_eq_add_neg (x1 - x_eq) (x0 - x_eq), neg_sub, sub_add_sub_cancel x1 x_eq x0]
  have h_kin : (m_mech * sq v1) / 2 - (m_mech * sq v0) / 2 =
               (m_mech * (v1 - v0)) * ((v1 + v0) / 2) :=
    midpoint_quadratic_diff m_mech v1 v0
  have h_hooke : (k_hooke * sq d1) / 2 - (k_hooke * sq d0) / 2 =
                 (k_hooke * ((d1 + d0) / 2)) * (x1 - x0) := by
    rw [midpoint_quadratic_diff k_hooke d1 d0, hd_sub,
        mul_assoc k_hooke (x1 - x0) ((d1 + d0) / 2),
        mul_comm (x1 - x0) ((d1 + d0) / 2),
        ← mul_assoc k_hooke ((d1 + d0) / 2) (x1 - x0)]
  have h4_ne : (4 : F) ≠ 0 := ne_of_gt four_pos
  have h_bump : (k_bump * sq (sq d1)) / 4 - (k_bump * sq (sq d0)) / 4 =
                ((k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4) * (x1 - x0) := by
    apply eq_of_mul_right_cancel h4_ne
    have h_bl : ((k_bump * sq (sq d1)) / 4 - (k_bump * sq (sq d0)) / 4) * 4 =
                k_bump * (sq (sq d1) - sq (sq d0)) := by
      rw [sub_mul, div_mul_cancel _ h4_ne, div_mul_cancel _ h4_ne, ← mul_sub]
    have h_br : (((k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4) * (x1 - x0)) * 4 =
                k_bump * (sq (sq d1) - sq (sq d0)) := by
      calc ((((k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4) * (x1 - x0)) * 4)
        _ = (((k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4) * 4) * (x1 - x0) := by
            rw [mul_assoc _ (x1 - x0) 4, mul_comm (x1 - x0) 4, ← mul_assoc _ 4 (x1 - x0)]
        _ = (k_bump * ((sq d1 + sq d0) * (d1 + d0))) * (d1 - d0) := by
            rw [div_mul_cancel _ h4_ne, hd_sub]
        _ = k_bump * ((sq d1 + sq d0) * ((d1 + d0) * (d1 - d0))) := by
            rw [mul_assoc k_bump _ (d1 - d0), mul_assoc (sq d1 + sq d0) (d1 + d0) (d1 - d0)]
        _ = k_bump * (sq (sq d1) - sq (sq d0)) := by
            rw [_root_.AxiomaticCircuits.shared_313_diff_of_squares d1 d0,
                _root_.AxiomaticCircuits.shared_313_diff_of_squares (sq d1) (sq d0)]
    exact h_bl.trans h_br.symm
  have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
    fun a b c d => (sub_add_sub_comm a c b d).symm
  rw [h_sub_pair, h_sub_pair]
  change (((m_mech * sq v1) / 2 - (m_mech * sq v0) / 2) +
          ((k_hooke * sq d1) / 2 - (k_hooke * sq d0) / 2)) +
         ((k_bump * sq (sq d1)) / 4 - (k_bump * sq (sq d0)) / 4) =
         (m_mech * (v1 - v0)) * ((v1 + v0) / 2) +
         (k_hooke * ((d1 + d0) / 2) + (k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4) * (x1 - x0)
  rw [h_kin, h_hooke, h_bump,
      add_assoc ((m_mech * (v1 - v0)) * ((v1 + v0) / 2)) _ _,
      ← add_mul (k_hooke * ((d1 + d0) / 2))
                ((k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4)
                (x1 - x0)]

/-- First-principles 3-pin cochain projection (`uqetm_mosfet_three_pin_fubini_projection`) for
    `M` 3-terminal MOSFETs with arbitrary gate, drain, and source vertex pins
    `gatePin, drainPin, srcPin : Fin M → Fin V` and insulated-oxide terminal currents
    `(I_G = 0, I_D = iDS_bar m, I_S = -iDS_bar m)`:
    Proved purely by double-sum Fubini commutation (`finSum_comm`) and Kronecker delta collapse
    (`finSum_ite_eq`), reducing 3-pin nodal power identically to `∑_m (vD_m - vS_m) * iDS_m`. -/
theorem uqetm_mosfet_three_pin_fubini_projection {V M : Nat}
    (phi_mid : Fin V → F)
    (gatePin drainPin srcPin : Fin M → Fin V)
    (iDS_bar : Fin M → F)
    (iMos_pin : Fin V → F)
    (h_pin : ∀ v : Fin V,
      iMos_pin v = finSum M (fun m =>
        ((if v = gatePin m then mosfetIG else 0) +
         (if v = drainPin m then iDS_bar m else 0)) +
        (if v = srcPin m then -(iDS_bar m) else 0))) :
    finSum V (fun v => phi_mid v * iMos_pin v) =
      finSum M (fun m => (phi_mid (drainPin m) - phi_mid (srcPin m)) * iDS_bar m) ∧
    finSum M (fun m => phi_mid (gatePin m) * mosfetIG) = 0 := by
  refine ⟨cetm_mosfet_three_pin_fubini_projection phi_mid gatePin drainPin srcPin iDS_bar iMos_pin h_pin, ?_⟩
  have hz : ∀ m : Fin M, phi_mid (gatePin m) * mosfetIG = 0 := fun m => by
    unfold mosfetIG
    exact mul_zero _
  exact (finSum_congr hz).trans (finSum_zero M)

/-- Universal discrete Quantum-Electro-Thermo-Mechanical & 2D Radiative network step over
    `G : CircuitGraph V E`, unifying ALL 12 physical domains on an arbitrary graph from purely
    local KCL, Faraday, AC/DC Josephson, Lorentz/Maxwell electromechanical discrete-gradient,
    Newton mechanical, 2D Maxwell-Yee Poynting, and Fourier-calorimetry laws (ZERO postulated
    global First-Law or Second-Law identities!):
    1. Linear & nonlinear dielectric / MEMS variable-gap electric storage (`u_elec_0`, `u_elec_1`),
    2. Linear, saturating, Barkhausen, `T` multi-winding transformers, & Curie magnetothermal
       magnetic storage (`u_mag_0`, `u_mag_1`, `U_tx`, magnetocaloric exchange `q_mc e`),
    3. Quantum Josephson junction Cooper-pair tunneling phase storage (`u_jj_0 e`, `u_jj_1 e`)
       + normal quasiparticle tunneling dissipation (`G_jj_qp e * sq (coboundary G phi_mid e)`),
    4. Mechanical translational/rotational kinetic + elastic Hooke + contact-bumper storage
       (`u_mech_0 e`, `u_mech_1 e`, coupled via Lorentz back-EMF `K_BL e * u_mech_bar e` and
       Maxwell electrostatic gap force `- f_maxwell e * u_mech_bar e`) + viscous dashpot heating
       (`b_visc e * sq (u_mech_bar e)`) + external mechanical work (`F_mech_ext e * u_mech_bar e`),
    5. Ohmic/PTC/NTC `ThermoResistor`, `ShockleyDiode`, Barkhausen pinning, Bertotti eddy/excess,
       `M` 3-terminal `MOSFET` channels (3-pin Fubini projection), and `Memristor` branches,
    6. 2D Maxwell-Yee radiative plane storage (`uYee_0`, `uYee_1`) & perimeter radiation `0 ≤ Q_rad2d`,
    7. Coupled local thermal nodes receiving ALL 8 irreversible dissipation channels:
       `Q_total_diss e = Q_elec_diss e + dt * G_jj_qp e * sq (coboundary G phi_mid e) + dt * b_visc e * sq (u_mech_bar e)`
       with `C_th e * (T1 e - T0 e) - q_mc e + dt * (G_th e * (T_ln e - T_amb)) = Q_total_diss e`. -/
structure UniversalQETMStep {V E T M N_yee : Nat} (G : CircuitGraph V E) where
  dt             : F
  -- (1) Linear & nonlinear dielectric / MEMS variable-gap electric storage:
  q_elec_0       : Fin E → F
  q_elec_1       : Fin E → F
  u_elec_0       : Fin E → F
  u_elec_1       : Fin E → F
  f_maxwell      : Fin E → F
  -- (2) Linear, saturating, Barkhausen, multi-winding transformer, & Curie magnetic storage:
  phi_mag_0      : Fin E → F
  phi_mag_1      : Fin E → F
  u_mag_0        : Fin E → F
  u_mag_1        : Fin E → F
  q_hyst_step    : Fin E → F
  q_mc           : Fin E → F
  priEdge        : Fin T → Fin E
  secEdge        : Fin T → Fin E
  Phi_tx1        : Fin T → (F → F → F)
  Phi_tx2        : Fin T → (F → F → F)
  U_tx           : Fin T → (F → F → F)
  iTx1_0         : Fin T → F
  iTx1_1         : Fin T → F
  iTx2_0         : Fin T → F
  iTx2_1         : Fin T → F
  -- (3) Quantum Josephson junction Cooper-pair phase storage + quasiparticle tunneling:
  phi0_red       : F
  theta_jj_0     : Fin E → F
  theta_jj_1     : Fin E → F
  u_jj_0         : Fin E → F
  u_jj_1         : Fin E → F
  G_jj_qp        : Fin E → F
  -- (4) Mechanical translational/rotational kinetic + Hooke + bumper + Lorentz + Maxwell + dashpot:
  K_BL           : Fin E → F
  m_mech         : Fin E → F
  x_mech_0       : Fin E → F
  x_mech_1       : Fin E → F
  v_mech_0       : Fin E → F
  v_mech_1       : Fin E → F
  u_mech_bar     : Fin E → F
  f_restore_bar  : Fin E → F
  u_mech_0       : Fin E → F
  u_mech_1       : Fin E → F
  b_visc         : Fin E → F
  F_mech_ext     : Fin E → F
  -- (5) ThermoResistor, ShockleyDiode, Bertotti eddy/excess, 3-pin MOSFETs, & Memristors:
  R_th           : Fin E → F
  i_D            : Fin E → (F → F)
  G_eddy         : Fin E → F
  i_exc          : Fin E → (F → F)
  gatePin        : Fin M → Fin V
  dsEdge         : Fin M → Fin E
  F_ch           : Fin M → (F → F)
  R_mem_bar      : Fin E → (F → F → F)
  qM_0           : Fin E → F
  qM_1           : Fin E → F
  -- (6) 2D Maxwell-Yee radiative plane storage & outgoing perimeter wave radiation:
  uYee_0         : Fin N_yee → F
  uYee_1         : Fin N_yee → F
  Q_rad2d        : F
  -- (7) Coupled local thermal nodes (calorimetry + logarithmic-mean Fourier sink to T_amb):
  C_th           : Fin E → F
  G_th           : Fin E → F
  T_amb          : F
  T0             : Fin E → F
  T1             : Fin E → F
  T_ln           : Fin E → F
  Q_elec_diss    : Fin E → F
  Q_total_diss   : Fin E → F
  -- Step nodal midpoint potentials & branch/port currents:
  phi_mid        : Fin V → F
  iC_bar         : Fin E → F
  iR_bar         : Fin E → F
  iD_bar         : Fin E → F
  iL_bar         : Fin E → F
  vL_bar         : Fin E → F
  iEddy_bar      : Fin E → F
  iExc_bar       : Fin E → F
  iTx1_bar       : Fin T → F
  iTx2_bar       : Fin T → F
  vTx1_bar       : Fin T → F
  vTx2_bar       : Fin T → F
  iTx_bar        : Fin E → F
  vG_bar         : Fin M → F
  vD_bar         : Fin M → F
  vS_bar         : Fin M → F
  vDS_bar        : Fin M → F
  iDS_bar        : Fin M → F
  iMos_bar       : Fin E → F
  vM_bar         : Fin E → F
  iM_bar         : Fin E → F
  iJJ_sc_bar     : Fin E → F
  iJJ_qp_bar     : Fin E → F
  iMot_bar       : Fin E → F
  iYee_bar       : Fin E → F
  i_src          : Fin E → F
  i_bar          : Fin E → F
  -- Purely local constitutive, Faraday, Josephson, Newton, Poynting, & calorimetry equations:
  h_cap_step       : ∀ e : Fin E, q_elec_1 e - q_elec_0 e = dt * iC_bar e
  h_elec_mems_grad : ∀ e : Fin E,
    u_elec_1 e - u_elec_0 e =
      coboundary G phi_mid e * (q_elec_1 e - q_elec_0 e) +
      f_maxwell e * (x_mech_1 e - x_mech_0 e)
  h_ind_work       : ∀ e : Fin E,
    iL_bar e * (phi_mag_1 e - phi_mag_0 e) =
      ((u_mag_1 e - u_mag_0 e) + q_hyst_step e) + q_mc e
  h_ind_step       : ∀ e : Fin E, phi_mag_1 e - phi_mag_0 e = dt * vL_bar e
  h_eddy_bar       : ∀ e : Fin E, iEddy_bar e = G_eddy e * vL_bar e
  h_exc_bar        : ∀ e : Fin E, iExc_bar e = i_exc e (vL_bar e)
  h_ind_pot        : ∀ e : Fin E,
    vL_bar e = coboundary G phi_mid e ∨ (vL_bar e = 0 ∧ iL_bar e = 0 ∧ iExc_bar e = 0)
  h_iTx_edge       : ∀ e : Fin E,
    iTx_bar e = finSum T (fun t =>
      (if e = priEdge t then iTx1_bar t else 0) +
      (if e = secEdge t then iTx2_bar t else 0))
  h_vTx1_pot       : ∀ t : Fin T, vTx1_bar t = coboundary G phi_mid (priEdge t)
  h_vTx2_pot       : ∀ t : Fin T, vTx2_bar t = coboundary G phi_mid (secEdge t)
  h_tx1_step       : ∀ t : Fin T,
    Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t) = dt * vTx1_bar t
  h_tx2_step       : ∀ t : Fin T,
    Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t) = dt * vTx2_bar t
  h_tx_grad        : ∀ t : Fin T,
    iTx1_bar t * (Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t)) +
    iTx2_bar t * (Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t)) =
      U_tx t (iTx1_1 t) (iTx2_1 t) - U_tx t (iTx1_0 t) (iTx2_0 t)
  h_jj_ac_phase    : ∀ e : Fin E,
    phi0_red * (theta_jj_1 e - theta_jj_0 e) = dt * coboundary G phi_mid e
  h_jj_dc_grad     : ∀ e : Fin E,
    u_jj_1 e - u_jj_0 e = iJJ_sc_bar e * (phi0_red * (theta_jj_1 e - theta_jj_0 e))
  h_jj_qp_bar      : ∀ e : Fin E, iJJ_qp_bar e = G_jj_qp e * coboundary G phi_mid e
  h_lorentz_emf    : ∀ e : Fin E,
    coboundary G phi_mid e = K_BL e * u_mech_bar e ∨ iMot_bar e = 0
  h_mech_kin       : ∀ e : Fin E, x_mech_1 e - x_mech_0 e = dt * u_mech_bar e
  h_mech_grad      : ∀ e : Fin E,
    u_mech_1 e - u_mech_0 e =
      (m_mech e * (v_mech_1 e - v_mech_0 e)) * u_mech_bar e +
      f_restore_bar e * (x_mech_1 e - x_mech_0 e)
  h_mech_newton    : ∀ e : Fin E,
    (m_mech e * (v_mech_1 e - v_mech_0 e) + dt * f_restore_bar e) +
      dt * (b_visc e * u_mech_bar e) =
        dt * ((F_mech_ext e + K_BL e * iMot_bar e) - f_maxwell e)
  h_R_th_pos       : ∀ e : Fin E, (0 : F) < R_th e
  h_thermo_res     : ∀ e : Fin E, coboundary G phi_mid e = R_th e * iR_bar e ∨ iR_bar e = 0
  h_diode_bar      : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_mid e)
  h_vG_pin         : ∀ m : Fin M, vG_bar m = phi_mid (gatePin m)
  h_vD_pin         : ∀ m : Fin M, vD_bar m = phi_mid (G.src (dsEdge m))
  h_vS_pin         : ∀ m : Fin M, vS_bar m = phi_mid (G.dst (dsEdge m))
  h_vDS_def        : ∀ m : Fin M, vDS_bar m = vD_bar m - vS_bar m
  h_mos_ids        : ∀ m : Fin M,
    iDS_bar m = F_ch m (vG_bar m - vS_bar m) - F_ch m (vG_bar m - vD_bar m)
  h_iMos_edge      : ∀ e : Fin E,
    iMos_bar e = finSum M (fun m => if e = dsEdge m then iDS_bar m else 0)
  h_mem_pot        : ∀ e : Fin E, vM_bar e = coboundary G phi_mid e
  h_mem_step       : ∀ e : Fin E, qM_1 e - qM_0 e = dt * iM_bar e
  h_mem_power      : ∀ e : Fin E,
    vM_bar e * iM_bar e = R_mem_bar e (qM_0 e) (qM_1 e) * sq (iM_bar e)
  h_yee2d_poynting :
    (finSum N_yee uYee_1 - finSum N_yee uYee_0) + Q_rad2d =
      dt * finSum E (fun e => coboundary G phi_mid e * iYee_bar e)
  h_rad2d_nonneg   : (0 : F) ≤ Q_rad2d
  h_elec_diss_def  : ∀ e : Fin E,
    Q_elec_diss e =
      ((((dt * (R_th e * sq (iR_bar e)) +
          dt * (coboundary G phi_mid e * i_D e (coboundary G phi_mid e))) +
         q_hyst_step e) +
        dt * (G_eddy e * sq (vL_bar e) + vL_bar e * i_exc e (vL_bar e))) +
       dt * finSum M (fun m => if e = dsEdge m then vDS_bar m * iDS_bar m else 0)) +
      dt * (R_mem_bar e (qM_0 e) (qM_1 e) * sq (iM_bar e))
  h_total_diss_def : ∀ e : Fin E,
    Q_total_diss e =
      (Q_elec_diss e + dt * (G_jj_qp e * sq (coboundary G phi_mid e))) +
      dt * (b_visc e * sq (u_mech_bar e))
  h_thermal_balance : ∀ e : Fin E,
    C_th e * (T1 e - T0 e) - q_mc e + dt * (G_th e * (T_ln e - T_amb)) = Q_total_diss e
  h_channel_sum    : ∀ e : Fin E,
    i_bar e =
      (((((((((((iC_bar e + iL_bar e) + iTx_bar e) + iYee_bar e) + iJJ_sc_bar e) +
              iR_bar e) + iD_bar e) + (iEddy_bar e + iExc_bar e)) +
            iMos_bar e) + iM_bar e) + iJJ_qp_bar e) + iMot_bar e) - i_src e
  h_continuity     : ∀ w : Fin V, divergence G i_bar w = 0

/-- Prefixed alias for `UniversalQETMStep`. -/
abbrev uqetmNetworkStep {V E T M N_yee : Nat} (G : CircuitGraph V E) :=
  UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G

/-- Total reversible classical electromagnetic stored energy across dielectric/MEMS capacitors,
    Curie-Barkhausen-saturating inductors, multi-winding transformers, and 2D Maxwell-Yee cells. -/
def uqetmStoredEM {E T N_yee : Nat}
    (u_elec u_mag : Fin E → F)
    (U_tx : Fin T → (F → F → F))
    (iTx1 iTx2 : Fin T → F)
    (uYee : Fin N_yee → F) : F :=
  ((finSum E u_elec + finSum E u_mag) +
   finSum T (fun t => U_tx t (iTx1 t) (iTx2 t))) +
  finSum N_yee uYee

/-- Total reversible quantum Josephson Cooper-pair tunneling phase energy `∑_e u_jj(e)`. -/
def uqetmStoredQuantumJJ {E : Nat} (u_jj : Fin E → F) : F :=
  finSum E u_jj

/-- Total reversible mechanical kinetic + Hooke + contact-bumper stored energy `∑_e u_mech(e)`. -/
def uqetmStoredMech {E : Nat} (u_mech : Fin E → F) : F :=
  finSum E u_mech

/-- Total internal thermal phonon energy across all coupled local thermal nodes `∑_e C_th(e) * T(e)`. -/
def uqetmStoredThermal {E : Nat} (C_th T_node : Fin E → F) : F :=
  finSum E (fun e => C_th e * T_node e)

def uqetmStepJoule {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.R_th e * sq (S.iR_bar e))

def uqetmStepDiodeDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_mid e * S.i_D e (coboundary G S.phi_mid e))

def uqetmStepBarkhausen {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E S.q_hyst_step

def uqetmStepBertotti {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e =>
    S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e))

def uqetmStepMosfetDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum M (fun m => S.vDS_bar m * S.iDS_bar m)

def uqetmStepMemristorDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))

def uqetmStepElecDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  ((((uqetmStepJoule S + uqetmStepDiodeDiss S) + uqetmStepBarkhausen S) +
     uqetmStepBertotti S) + uqetmStepMosfetDiss S) + uqetmStepMemristorDiss S

def uqetmStepJosephsonQPDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.G_jj_qp e * sq (coboundary G S.phi_mid e))

def uqetmStepViscousDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.b_visc e * sq (S.u_mech_bar e))

/-- Sum of all 8 network irreversible dissipation channels (Joule, Shockley diode, Barkhausen,
    Bertotti eddy/excess, 3-pin MOSFET, memristor, Josephson quasiparticle, mechanical viscous). -/
def uqetmTotalIrrevDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  (uqetmStepElecDiss S + uqetmStepJosephsonQPDiss S) + uqetmStepViscousDiss S

def uqetmStepMagnetocaloric {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E S.q_mc

def uqetmStepLorentzWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => (S.K_BL e * S.iMot_bar e) * S.u_mech_bar e)

def uqetmStepMaxwellWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.f_maxwell e * S.u_mech_bar e)

def uqetmStepAmbientSink {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb))

def uqetmStepRad2D {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.Q_rad2d

def uqetmStepElecSourceWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_mid e * S.i_src e)

def uqetmStepMechExtWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.F_mech_ext e * S.u_mech_bar e)

/-- Total universe Clausius entropy production across all coupled electro-thermo-mechanical-quantum
    thermal nodes (including spin-lattice magnetocaloric exchange `-q_mc / T_ln`) and ambient bath. -/
def uqetmUniverseEntropyProd {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E (fun e =>
    (S.C_th e * (S.T1 e - S.T0 e) - S.q_mc e) / S.T_ln e +
    (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb)

/-- Exact aggregation of local node heat sources `∑_e Q_total_diss(e)` into all 8 global
    irreversible dissipation channels `uqetmTotalIrrevDiss S`. -/
theorem uqetm_total_diss_eq {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    finSum E S.Q_total_diss = uqetmTotalIrrevDiss S := by
  have h_elec : finSum E S.Q_elec_diss = uqetmStepElecDiss S := by
    calc finSum E S.Q_elec_diss
      _ = finSum E (fun e =>
            ((((S.dt * (S.R_th e * sq (S.iR_bar e)) +
                S.dt * (coboundary G S.phi_mid e * S.i_D e (coboundary G S.phi_mid e))) +
               S.q_hyst_step e) +
              S.dt * (S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e))) +
             S.dt * finSum M (fun m => if e = S.dsEdge m then S.vDS_bar m * S.iDS_bar m else 0)) +
            S.dt * (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))) :=
          finSum_congr S.h_elec_diss_def
      _ = ((((finSum E (fun e => S.dt * (S.R_th e * sq (S.iR_bar e))) +
              finSum E (fun e =>
                S.dt * (coboundary G S.phi_mid e * S.i_D e (coboundary G S.phi_mid e)))) +
             finSum E S.q_hyst_step) +
            finSum E (fun e =>
              S.dt * (S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e)))) +
           finSum E (fun e => S.dt * finSum M (fun m =>
             if e = S.dsEdge m then S.vDS_bar m * S.iDS_bar m else 0))) +
          finSum E (fun e => S.dt * (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))) := by
          rw [finSum_add, finSum_add, finSum_add, finSum_add, finSum_add]
      _ = uqetmStepElecDiss S := by
          unfold uqetmStepElecDiss uqetmStepJoule uqetmStepDiodeDiss uqetmStepBarkhausen
                 uqetmStepBertotti uqetmStepMosfetDiss uqetmStepMemristorDiss
          rw [← mul_finSum E S.dt (fun e => S.R_th e * sq (S.iR_bar e)),
              ← mul_finSum E S.dt (fun e =>
                  coboundary G S.phi_mid e * S.i_D e (coboundary G S.phi_mid e)),
              ← mul_finSum E S.dt (fun e =>
                  S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e)),
              cetm_mosfet_edge_diss_sum S.dt S.dsEdge S.vDS_bar S.iDS_bar,
              ← mul_finSum E S.dt (fun e => S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))]
  calc finSum E S.Q_total_diss
    _ = finSum E (fun e =>
          (S.Q_elec_diss e + S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e))) +
          S.dt * (S.b_visc e * sq (S.u_mech_bar e))) :=
        finSum_congr S.h_total_diss_def
    _ = (finSum E S.Q_elec_diss +
         finSum E (fun e => S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e)))) +
        finSum E (fun e => S.dt * (S.b_visc e * sq (S.u_mech_bar e))) := by
        rw [finSum_add, finSum_add]
    _ = uqetmTotalIrrevDiss S := by
        unfold uqetmTotalIrrevDiss uqetmStepJosephsonQPDiss uqetmStepViscousDiss
        rw [h_elec,
            ← mul_finSum E S.dt (fun e => S.G_jj_qp e * sq (coboundary G S.phi_mid e)),
            ← mul_finSum E S.dt (fun e => S.b_visc e * sq (S.u_mech_bar e))]

/-- Pointwise non-negativity `0 ≤ Q_elec_diss e` of the 6 classical electrical dissipation channels. -/
theorem uqetm_elec_diss_node_nonneg {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt    : (0 : F) ≤ S.dt)
    (hD     : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB     : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc   : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos   : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (e : Fin E) :
    (0 : F) ≤ S.Q_elec_diss e := by
  rw [S.h_elec_diss_def e]
  have hJ : (0 : F) ≤ S.dt * (S.R_th e * sq (S.iR_bar e)) :=
    mul_nonneg hdt (mul_nonneg (le_of_lt (S.h_R_th_pos e)) (sq_nonneg (S.iR_bar e)))
  have hDiode : (0 : F) ≤ S.dt * (coboundary G S.phi_mid e * S.i_D e (coboundary G S.phi_mid e)) :=
    mul_nonneg hdt (diode_nonneg_power (hD e) (coboundary G S.phi_mid e))
  have hBark : (0 : F) ≤ S.q_hyst_step e := hB e
  have hBert :
      (0 : F) ≤ S.dt * (S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e)) :=
    mul_nonneg hdt
      (add_nonneg (mul_nonneg (hGeddy e) (sq_nonneg (S.vL_bar e))) (hExc e (S.vL_bar e)))
  have hMosE :
      (0 : F) ≤ S.dt * finSum M (fun m => if e = S.dsEdge m then S.vDS_bar m * S.iDS_bar m else 0) := by
    apply mul_nonneg hdt
    apply finSum_nonneg M
    intro m
    cases (inferInstance : Decidable (e = S.dsEdge m)) with
    | isTrue h =>
      rw [if_pos h, S.h_vDS_def m, S.h_mos_ids m]
      exact mosfet_drift_sheet_channel_power_nonneg (hMos m) (S.vG_bar m) (S.vD_bar m) (S.vS_bar m)
    | isFalse h =>
      rw [if_neg h]
      exact le_refl 0
  have hMemE : (0 : F) ≤ S.dt * (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e)) :=
    mul_nonneg hdt (mul_nonneg (hMem e) (sq_nonneg (S.iM_bar e)))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hJ hDiode) hBark) hBert) hMosE) hMemE

/-- Pointwise non-negativity `0 ≤ Q_total_diss e` of all 8 local irreversible dissipation channels
    (electrical + Josephson quasiparticle + mechanical viscous dashpot) at every thermal node `e`. -/
theorem uqetm_total_diss_node_nonneg {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt     : (0 : F) ≤ S.dt)
    (hD      : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB      : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy  : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc    : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos    : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem    : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (hG_jj   : ∀ e : Fin E, (0 : F) ≤ S.G_jj_qp e)
    (hb_visc : ∀ e : Fin E, (0 : F) ≤ S.b_visc e)
    (e : Fin E) :
    (0 : F) ≤ S.Q_total_diss e := by
  rw [S.h_total_diss_def e]
  have hE := uqetm_elec_diss_node_nonneg S hdt hD hB hGeddy hExc hMos hMem e
  have hQP : (0 : F) ≤ S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e)) :=
    mul_nonneg hdt (mul_nonneg (hG_jj e) (sq_nonneg (coboundary G S.phi_mid e)))
  have hVisc : (0 : F) ≤ S.dt * (S.b_visc e * sq (S.u_mech_bar e)) :=
    mul_nonneg hdt (mul_nonneg (hb_visc e) (sq_nonneg (S.u_mech_bar e)))
  exact add_nonneg (add_nonneg hE hQP) hVisc

/-- **Electro-Quantum-Radiative Subsystem Balance (`uqetm_electro_quantum_subsystem_balance`)**:
    Derived strictly from `emergent_faraday_tellegen` (`divergence G i_bar = 0`), Fubini 2-port
    transformer and 3-pin MOSFET projections, AC/DC Josephson discrete-gradient laws, Lorentz
    motional back-EMF, MEMS variable-gap electrostatic gradient, and 2D Maxwell-Yee Poynting balance:
    `((((((E_EM_1 - E_EM_0) + (E_QuantumJJ_1 - E_QuantumJJ_0)) + (Q_ElecDiss + Q_JJ_QP)) + Q_Magnetocaloric) + W_Lorentz) - W_Maxwell) + Q_Rad2D = W_ElecSource`. -/
theorem uqetm_electro_quantum_subsystem_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    (((((((uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 -
           uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0) +
          (uqetmStoredQuantumJJ S.u_jj_1 - uqetmStoredQuantumJJ S.u_jj_0)) +
         (uqetmStepElecDiss S + uqetmStepJosephsonQPDiss S)) +
        uqetmStepMagnetocaloric S) +
       uqetmStepLorentzWork S) -
      uqetmStepMaxwellWork S) +
     uqetmStepRad2D S) = uqetmStepElecSourceWork S := by
  have h_tellegen :
      dot (coboundary G S.phi_mid) S.i_bar + dot (fun _ => (0 : F)) S.i_bar = 0 :=
    emergent_faraday_tellegen G S.phi_mid (coboundary G S.phi_mid) (fun _ => (0 : F))
      S.i_bar S.h_continuity (fun e => (sub_zero (coboundary G S.phi_mid e)).symm)
  have h_zero_dphi : dot (fun _ => (0 : F)) S.i_bar = 0 := by
    unfold dot
    calc finSum E (fun e => (0 : F) * S.i_bar e)
      _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => zero_mul (S.i_bar e))
      _ = 0 := finSum_zero E
  rw [h_zero_dphi, add_zero] at h_tellegen
  have h_orth : S.dt * dot (coboundary G S.phi_mid) S.i_bar = 0 := by
    rw [h_tellegen, mul_zero]
  have h_cap_mems :
      (finSum E S.u_elec_1 - finSum E S.u_elec_0) - uqetmStepMaxwellWork S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iC_bar e)) := by
    unfold uqetmStepMaxwellWork
    rw [mul_finSum E S.dt (fun e => S.f_maxwell e * S.u_mech_bar e),
        ← finSum_sub, ← finSum_sub]
    apply finSum_congr
    intro e
    rw [S.h_elec_mems_grad e, S.h_cap_step e, S.h_mech_kin e,
        ← mul_assoc (coboundary G S.phi_mid e) S.dt (S.iC_bar e),
        mul_comm (coboundary G S.phi_mid e) S.dt,
        mul_assoc S.dt (coboundary G S.phi_mid e) (S.iC_bar e),
        ← mul_assoc (S.f_maxwell e) S.dt (S.u_mech_bar e),
        mul_comm (S.f_maxwell e) S.dt,
        mul_assoc S.dt (S.f_maxwell e) (S.u_mech_bar e),
        add_sub_cancel]
  have h_ind_diff :
      ((finSum E S.u_mag_1 - finSum E S.u_mag_0) + uqetmStepBarkhausen S) +
      uqetmStepMagnetocaloric S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iL_bar e)) := by
    unfold uqetmStepBarkhausen uqetmStepMagnetocaloric
    rw [← finSum_sub, ← finSum_add, ← finSum_add]
    apply finSum_congr
    intro e
    rw [← S.h_ind_work e, S.h_ind_step e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, ← mul_assoc (S.iL_bar e) S.dt (coboundary G S.phi_mid e),
          mul_comm (S.iL_bar e) S.dt, mul_assoc S.dt (S.iL_bar e) (coboundary G S.phi_mid e),
          mul_comm (S.iL_bar e) (coboundary G S.phi_mid e)]
    | inr h0 =>
      rw [h0.2.1, zero_mul, mul_zero, mul_zero]
  have h_tx_diff :
      finSum T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)) -
      finSum T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t)) =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iTx_bar e)) := by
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
      _ = S.dt * finSum E (fun e => coboundary G S.phi_mid e * S.iTx_bar e) := by
          rw [← unified_tx_edge_to_port_power G S.phi_mid S.priEdge S.secEdge
                S.iTx1_bar S.iTx2_bar S.vTx1_bar S.vTx2_bar S.iTx_bar
                S.h_iTx_edge S.h_vTx1_pot S.h_vTx2_pot]
      _ = finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iTx_bar e)) :=
          mul_finSum E S.dt _
  have h_yee_diff :
      (finSum N_yee S.uYee_1 - finSum N_yee S.uYee_0) + uqetmStepRad2D S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iYee_bar e)) := by
    unfold uqetmStepRad2D
    rw [S.h_yee2d_poynting, mul_finSum E S.dt]
  have h_jj_sc_diff :
      uqetmStoredQuantumJJ S.u_jj_1 - uqetmStoredQuantumJJ S.u_jj_0 =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iJJ_sc_bar e)) := by
    unfold uqetmStoredQuantumJJ
    rw [← finSum_sub]
    apply finSum_congr
    intro e
    rw [S.h_jj_dc_grad e, S.h_jj_ac_phase e,
        ← mul_assoc (S.iJJ_sc_bar e) S.dt (coboundary G S.phi_mid e),
        mul_comm (S.iJJ_sc_bar e) S.dt,
        mul_assoc S.dt (S.iJJ_sc_bar e) (coboundary G S.phi_mid e),
        mul_comm (S.iJJ_sc_bar e) (coboundary G S.phi_mid e)]
  have h_res_sum :
      uqetmStepJoule S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iR_bar e)) := by
    unfold uqetmStepJoule
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    cases S.h_thermo_res e with
    | inl hv =>
      unfold sq
      rw [hv, mul_assoc (S.R_th e) (S.iR_bar e) (S.iR_bar e)]
    | inr hi0 =>
      unfold sq
      rw [hi0, mul_zero (0 : F), mul_zero (S.R_th e), mul_zero (coboundary G S.phi_mid e), mul_zero S.dt]
  have h_diode_sum :
      uqetmStepDiodeDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iD_bar e)) := by
    unfold uqetmStepDiodeDiss
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    rw [S.h_diode_bar e]
  have h_bertotti_sum :
      uqetmStepBertotti S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * (S.iEddy_bar e + S.iExc_bar e))) := by
    unfold uqetmStepBertotti
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    cases S.h_ind_pot e with
    | inl hv =>
      have heddy : S.vL_bar e * S.iEddy_bar e = S.G_eddy e * sq (S.vL_bar e) := by
        unfold sq
        rw [S.h_eddy_bar e, ← mul_assoc, mul_comm (S.vL_bar e) (S.G_eddy e), mul_assoc]
      rw [← hv, mul_add (S.vL_bar e), heddy, S.h_exc_bar e]
    | inr h0 =>
      have heddy0 : S.iEddy_bar e = 0 := by
        rw [S.h_eddy_bar e, h0.1, mul_zero]
      unfold sq
      rw [h0.1, heddy0, h0.2.2, mul_zero, mul_zero, zero_mul, add_zero, mul_zero, mul_zero, mul_zero]
  have h_mos_sum :
      uqetmStepMosfetDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iMos_bar e)) := by
    unfold uqetmStepMosfetDiss
    have h_vds_cob : ∀ m : Fin M, S.vDS_bar m = coboundary G S.phi_mid (S.dsEdge m) := by
      intro m
      rw [S.h_vDS_def m, S.h_vD_pin m, S.h_vS_pin m]
      rfl
    rw [← unified_mosfet_edge_to_channel_power G S.phi_mid S.dsEdge
          S.iDS_bar S.vDS_bar S.iMos_bar S.h_iMos_edge h_vds_cob,
        mul_finSum E S.dt]
  have h_mem_sum :
      uqetmStepMemristorDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iM_bar e)) := by
    unfold uqetmStepMemristorDiss
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    rw [← S.h_mem_power e, S.h_mem_pot e]
  have h_jj_qp_sum :
      uqetmStepJosephsonQPDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iJJ_qp_bar e)) := by
    unfold uqetmStepJosephsonQPDiss
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    unfold sq
    rw [S.h_jj_qp_bar e,
        ← mul_assoc (coboundary G S.phi_mid e) (S.G_jj_qp e) (coboundary G S.phi_mid e),
        mul_comm (coboundary G S.phi_mid e) (S.G_jj_qp e),
        mul_assoc (S.G_jj_qp e) (coboundary G S.phi_mid e) (coboundary G S.phi_mid e)]
  have h_lorentz_sum :
      uqetmStepLorentzWork S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iMot_bar e)) := by
    unfold uqetmStepLorentzWork
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    cases S.h_lorentz_emf e with
    | inl hv =>
      rw [hv,
          mul_assoc (S.K_BL e) (S.u_mech_bar e) (S.iMot_bar e),
          mul_comm (S.u_mech_bar e) (S.iMot_bar e),
          ← mul_assoc (S.K_BL e) (S.iMot_bar e) (S.u_mech_bar e)]
    | inr hi0 =>
      rw [hi0, mul_zero (S.K_BL e), zero_mul (S.u_mech_bar e),
          mul_zero (coboundary G S.phi_mid e), mul_zero S.dt]
  have h_branch : ∀ e : Fin E,
      S.dt * (coboundary G S.phi_mid e * S.i_bar e) =
        (((((((((((S.dt * (coboundary G S.phi_mid e * S.iC_bar e) +
                   S.dt * (coboundary G S.phi_mid e * S.iL_bar e)) +
                  S.dt * (coboundary G S.phi_mid e * S.iTx_bar e)) +
                 S.dt * (coboundary G S.phi_mid e * S.iYee_bar e)) +
                S.dt * (coboundary G S.phi_mid e * S.iJJ_sc_bar e)) +
               S.dt * (coboundary G S.phi_mid e * S.iR_bar e)) +
              S.dt * (coboundary G S.phi_mid e * S.iD_bar e)) +
             S.dt * (coboundary G S.phi_mid e * (S.iEddy_bar e + S.iExc_bar e))) +
            S.dt * (coboundary G S.phi_mid e * S.iMos_bar e)) +
           S.dt * (coboundary G S.phi_mid e * S.iM_bar e)) +
          S.dt * (coboundary G S.phi_mid e * S.iJJ_qp_bar e)) +
         S.dt * (coboundary G S.phi_mid e * S.iMot_bar e)) -
        S.dt * (coboundary G S.phi_mid e * S.i_src e) := by
    intro e
    rw [S.h_channel_sum e,
        mul_sub, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
        mul_add, mul_add, mul_add, mul_add, mul_add,
        mul_sub, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
        mul_add, mul_add, mul_add, mul_add, mul_add]
  have h_zero_expand :
      (((((((((((finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iC_bar e)) +
                 finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iL_bar e))) +
                finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iTx_bar e))) +
               finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iYee_bar e))) +
              finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iJJ_sc_bar e))) +
             finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iR_bar e))) +
            finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iD_bar e))) +
           finSum E (fun e => S.dt * (coboundary G S.phi_mid e * (S.iEddy_bar e + S.iExc_bar e)))) +
          finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iMos_bar e))) +
         finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iM_bar e))) +
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iJJ_qp_bar e))) +
       finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iMot_bar e))) -
      uqetmStepElecSourceWork S = 0 := by
    rw [← h_orth]
    unfold dot uqetmStepElecSourceWork
    rw [mul_finSum E S.dt (fun e => coboundary G S.phi_mid e * S.i_src e),
        mul_finSum E S.dt (fun e => coboundary G S.phi_mid e * S.i_bar e),
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add,
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_sub]
    exact (finSum_congr h_branch).symm
  have h_eq := sub_eq_zero_iff.mp h_zero_expand
  rw [← h_cap_mems, ← h_ind_diff, ← h_tx_diff, ← h_yee_diff, ← h_jj_sc_diff,
      ← h_res_sum, ← h_diode_sum, ← h_bertotti_sum, ← h_mos_sum, ← h_mem_sum,
      ← h_jj_qp_sum, ← h_lorentz_sum] at h_eq
  unfold uqetmStoredEM uqetmStepElecDiss
  have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
    fun a b c d => (sub_add_sub_comm a c b d).symm
  rw [h_sub_pair, h_sub_pair, h_sub_pair]
  let DU_C   := finSum E S.u_elec_1 - finSum E S.u_elec_0
  let DU_L   := finSum E S.u_mag_1 - finSum E S.u_mag_0
  let DU_T   := finSum T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)) -
                finSum T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t))
  let DU_Y   := finSum N_yee S.uYee_1 - finSum N_yee S.uYee_0
  let DU_JJ  := uqetmStoredQuantumJJ S.u_jj_1 - uqetmStoredQuantumJJ S.u_jj_0
  let QJ     := uqetmStepJoule S
  let QD     := uqetmStepDiodeDiss S
  let QB     := uqetmStepBarkhausen S
  let QBE    := uqetmStepBertotti S
  let QMOS   := uqetmStepMosfetDiss S
  let QMEM   := uqetmStepMemristorDiss S
  let QQP    := uqetmStepJosephsonQPDiss S
  let QMC    := uqetmStepMagnetocaloric S
  let WLOR   := uqetmStepLorentzWork S
  let WMAX   := uqetmStepMaxwellWork S
  let QRAD   := uqetmStepRad2D S
  show (((((((((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ) +
             ((((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) + QQP)) + QMC) + WLOR) - WMAX) + QRAD) =
       uqetmStepElecSourceWork S
  have h_head :
      ((((DU_C - WMAX) + ((DU_L + QB) + QMC)) + DU_T) + (DU_Y + QRAD)) + DU_JJ =
        ((((((((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ) + QB) + QMC) - WMAX) + QRAD) := by
    have h1 : (DU_C - WMAX) + ((DU_L + QB) + QMC) =
              (((DU_C + DU_L) + QB) + QMC) - WMAX := by
      rw [sub_eq_add_neg DU_C WMAX, sub_eq_add_neg _ WMAX,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm DU_C (-WMAX) ((DU_L + QB) + QMC),
          ← add_assoc DU_C (DU_L + QB) QMC,
          ← add_assoc DU_C DU_L QB]
    have h_sub_sh : ∀ x y z : F, (x - y) + z = (x + z) - y := by
      intro x y z
      rw [sub_eq_add_neg x y, sub_eq_add_neg (x + z) y, _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm x (-y) z]
    rw [h1, h_sub_sh, h_sub_sh, h_sub_sh]
    rw [← add_assoc ((((DU_C + DU_L) + QB) + QMC) + DU_T) DU_Y QRAD,
        _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((((DU_C + DU_L) + QB) + QMC) + DU_T) + DU_Y) QRAD DU_JJ,
        h_sub_sh _ WMAX QRAD]
    have h_inner :
        (((((DU_C + DU_L) + QB) + QMC) + DU_T) + DU_Y) + DU_JJ =
          (((((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ) + QB) + QMC := by
      rw [_root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((DU_C + DU_L) + QB) QMC DU_T,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((DU_C + DU_L) + QB) + DU_T) QMC DU_Y,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((DU_C + DU_L) + QB) + DU_T) + DU_Y) QMC DU_JJ,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (DU_C + DU_L) QB DU_T,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((DU_C + DU_L) + DU_T) QB DU_Y,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((DU_C + DU_L) + DU_T) + DU_Y) QB DU_JJ]
    rw [h_inner]
  have h_sub_sh : ∀ x y z : F, (x - y) + z = (x + z) - y := by
    intro x y z
    rw [sub_eq_add_neg x y, sub_eq_add_neg (x + z) y, _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm x (-y) z]
  have h_lhs_align :
      (((((((((DU_C - WMAX) + ((DU_L + QB) + QMC)) + DU_T) + (DU_Y + QRAD)) + DU_JJ) +
            QJ) + QD) + QBE) + QMOS) + QMEM + QQP + WLOR =
        (((((((((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ) +
              ((((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) + QQP)) + QMC) + WLOR) - WMAX) + QRAD) := by
    rw [h_head]
    let B0 := (((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ
    change ((((((((((B0 + QB) + QMC) - WMAX) + QRAD) + QJ) + QD) + QBE) + QMOS) + QMEM) + QQP) + WLOR =
           (((((B0 + ((((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) + QQP)) + QMC) + WLOR) - WMAX) + QRAD)
    rw [_root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((B0 + QB) + QMC) - WMAX) QRAD QJ,
        _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((B0 + QB) + QMC) - WMAX) + QJ) QRAD QD,
        _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((((B0 + QB) + QMC) - WMAX) + QJ) + QD) QRAD QBE,
        _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((((B0 + QB) + QMC) - WMAX) + QJ) + QD) + QBE) QRAD QMOS,
        _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((((((B0 + QB) + QMC) - WMAX) + QJ) + QD) + QBE) + QMOS) QRAD QMEM,
        _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((((((B0 + QB) + QMC) - WMAX) + QJ) + QD) + QBE) + QMOS) + QMEM) QRAD QQP,
        _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((((((((B0 + QB) + QMC) - WMAX) + QJ) + QD) + QBE) + QMOS) + QMEM) + QQP) QRAD WLOR]
    rw [h_sub_sh ((B0 + QB) + QMC) WMAX QJ,
        h_sub_sh (((B0 + QB) + QMC) + QJ) WMAX QD,
        h_sub_sh ((((B0 + QB) + QMC) + QJ) + QD) WMAX QBE,
        h_sub_sh (((((B0 + QB) + QMC) + QJ) + QD) + QBE) WMAX QMOS,
        h_sub_sh ((((((B0 + QB) + QMC) + QJ) + QD) + QBE) + QMOS) WMAX QMEM,
        h_sub_sh (((((((B0 + QB) + QMC) + QJ) + QD) + QBE) + QMOS) + QMEM) WMAX QQP,
        h_sub_sh ((((((((B0 + QB) + QMC) + QJ) + QD) + QBE) + QMOS) + QMEM) + QQP) WMAX WLOR]
    have h_diss_ord :
        ((((((((B0 + QB) + QMC) + QJ) + QD) + QBE) + QMOS) + QMEM) + QQP) =
          (B0 + ((((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) + QQP)) + QMC := by
      rw [_root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (B0 + QB) QMC QJ,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((B0 + QB) + QJ) QMC QD,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((B0 + QB) + QJ) + QD) QMC QBE,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((B0 + QB) + QJ) + QD) + QBE) QMC QMOS,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (((((B0 + QB) + QJ) + QD) + QBE) + QMOS) QMC QMEM,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm ((((((B0 + QB) + QJ) + QD) + QBE) + QMOS) + QMEM) QMC QQP]
      rw [_root_.AxiomaticCircuits.shared_40_p187a_add_right_comm B0 QB QJ,
          _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (B0 + QJ) QB QD,
          add_assoc B0 QJ QD,
          add_assoc B0 (QJ + QD) QB,
          add_assoc B0 ((QJ + QD) + QB) QBE,
          add_assoc B0 (((QJ + QD) + QB) + QBE) QMOS,
          add_assoc B0 ((((QJ + QD) + QB) + QBE) + QMOS) QMEM,
          add_assoc B0 (((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) QQP]
    rw [h_diss_ord]
  rw [← h_lhs_align]
  exact h_eq

/-- **Mechanical Translational/Rotational Subsystem Balance (`uqetm_mechanical_subsystem_balance`)**:
    Derived strictly from Newton's Second Law (`h_mech_newton`), kinematic velocity step
    (`h_mech_kin`), and kinetic + Hooke + contact-bumper discrete-gradient storage (`h_mech_grad`):
    `(E_Mech_1 - E_Mech_0) + Q_Viscous = (W_MechExt + W_Lorentz) - W_Maxwell`. -/
theorem uqetm_mechanical_subsystem_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    (uqetmStoredMech S.u_mech_1 - uqetmStoredMech S.u_mech_0) + uqetmStepViscousDiss S =
      (uqetmStepMechExtWork S + uqetmStepLorentzWork S) - uqetmStepMaxwellWork S := by
  unfold uqetmStoredMech uqetmStepViscousDiss uqetmStepMechExtWork
         uqetmStepLorentzWork uqetmStepMaxwellWork
  rw [mul_finSum E S.dt (fun e => S.b_visc e * sq (S.u_mech_bar e)),
      mul_finSum E S.dt (fun e => S.F_mech_ext e * S.u_mech_bar e),
      mul_finSum E S.dt (fun e => (S.K_BL e * S.iMot_bar e) * S.u_mech_bar e),
      mul_finSum E S.dt (fun e => S.f_maxwell e * S.u_mech_bar e),
      ← finSum_sub, ← finSum_add, ← finSum_add, ← finSum_sub]
  apply finSum_congr
  intro e
  have h_newt := congrArg (fun z => z * S.u_mech_bar e) (S.h_mech_newton e)
  have h_lhs :
      ((S.m_mech e * (S.v_mech_1 e - S.v_mech_0 e) + S.dt * S.f_restore_bar e) +
       S.dt * (S.b_visc e * S.u_mech_bar e)) * S.u_mech_bar e =
        (S.u_mech_1 e - S.u_mech_0 e) + S.dt * (S.b_visc e * sq (S.u_mech_bar e)) := by
    have h_rest :
        (S.dt * S.f_restore_bar e) * S.u_mech_bar e =
          S.f_restore_bar e * (S.x_mech_1 e - S.x_mech_0 e) := by
      rw [mul_comm S.dt (S.f_restore_bar e),
          mul_assoc (S.f_restore_bar e) S.dt (S.u_mech_bar e),
          ← S.h_mech_kin e]
    unfold sq
    rw [add_mul, add_mul, h_rest, ← S.h_mech_grad e,
        mul_assoc S.dt (S.b_visc e * S.u_mech_bar e) (S.u_mech_bar e),
        mul_assoc (S.b_visc e) (S.u_mech_bar e) (S.u_mech_bar e)]
  have h_rhs :
      (S.dt * ((S.F_mech_ext e + S.K_BL e * S.iMot_bar e) - S.f_maxwell e)) * S.u_mech_bar e =
        (S.dt * (S.F_mech_ext e * S.u_mech_bar e) +
         S.dt * ((S.K_BL e * S.iMot_bar e) * S.u_mech_bar e)) -
        S.dt * (S.f_maxwell e * S.u_mech_bar e) := by
    rw [mul_assoc S.dt _ (S.u_mech_bar e),
        sub_mul, add_mul, mul_sub S.dt, mul_add S.dt]
  exact h_lhs.symm.trans (h_newt.trans h_rhs)

/-- **Thermal Subsystem Calorimetry-Fourier Balance (`uqetm_thermal_calorimetry_balance`)**:
    Summing the local calorimetry-Fourier balances across all `E` coupled thermal nodes yields
    `((U_Thermal_1 - U_Thermal_0) - Q_Magnetocaloric) + Q_AmbientSink = Q_TotalIrrevDiss`. -/
theorem uqetm_thermal_calorimetry_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    ((uqetmStoredThermal S.C_th S.T1 - uqetmStoredThermal S.C_th S.T0) -
     uqetmStepMagnetocaloric S) +
    uqetmStepAmbientSink S = uqetmTotalIrrevDiss S := by
  rw [← uqetm_total_diss_eq S]
  unfold uqetmStoredThermal uqetmStepMagnetocaloric uqetmStepAmbientSink
  have h_dU :
      finSum E (fun e => S.C_th e * S.T1 e) - finSum E (fun e => S.C_th e * S.T0 e) =
        finSum E (fun e => S.C_th e * (S.T1 e - S.T0 e)) := by
    rw [← finSum_sub]
    exact finSum_congr (fun e => (mul_sub (S.C_th e) (S.T1 e) (S.T0 e)).symm)
  rw [h_dU,
      mul_finSum E S.dt (fun e => S.G_th e * (S.T_ln e - S.T_amb)),
      ← finSum_sub, ← finSum_add]
  exact finSum_congr S.h_thermal_balance

/-- **Theorem 26.1 (`universal_qetm_first_law_conservation`)**:
    From raw KCL (`emergent_faraday_tellegen`), branch/Josephson/Lorentz/MEMS discrete-gradient
    laws, Newton mechanical balances, 2D Maxwell-Yee discrete Poynting balance, and local
    calorimetry-Fourier balances ALONE (with ZERO postulated global energy laws!), ALL internal
    cross-domain couplings:
    - Lorentz motional power `± K_BL * i * u`,
    - Maxwell electrostatic actuator work `± F_Maxwell * u`,
    - Curie magnetocaloric spin-lattice work `± q_mc`, and
    - ALL 8 irreversible dissipation channels (Joule, diode, Barkhausen, Bertotti, 3-pin MOSFET,
      memristor, Josephson quasiparticle, and mechanical viscous dashpot) transferring into thermal nodes
    cancel **identically**, yielding exact universal First-Law conservation for EVERY `dt`:
    `(E_EM_1 + E_QuantumJJ_1 + E_Mech_1 + U_Thermal_1) - (E_EM_0 + E_QuantumJJ_0 + E_Mech_0 + U_Thermal_0) + Q_AmbientSink + Q_Rad2D = W_ElecSource + W_MechExt`! -/
theorem universal_qetm_first_law_conservation {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    (uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
     uqetmStoredQuantumJJ S.u_jj_1 +
     uqetmStoredMech S.u_mech_1 +
     uqetmStoredThermal S.C_th S.T1) -
    (uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
     uqetmStoredQuantumJJ S.u_jj_0 +
     uqetmStoredMech S.u_mech_0 +
     uqetmStoredThermal S.C_th S.T0) +
    uqetmStepAmbientSink S +
    uqetmStepRad2D S =
      uqetmStepElecSourceWork S + uqetmStepMechExtWork S := by
  let E_EM_1 := uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1
  let E_EM_0 := uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0
  let E_JJ_1 := uqetmStoredQuantumJJ S.u_jj_1
  let E_JJ_0 := uqetmStoredQuantumJJ S.u_jj_0
  let E_M_1  := uqetmStoredMech S.u_mech_1
  let E_M_0  := uqetmStoredMech S.u_mech_0
  let U_TH_1 := uqetmStoredThermal S.C_th S.T1
  let U_TH_0 := uqetmStoredThermal S.C_th S.T0
  let QEJ    := uqetmStepElecDiss S + uqetmStepJosephsonQPDiss S
  let QVIS   := uqetmStepViscousDiss S
  let QMC    := uqetmStepMagnetocaloric S
  let WLOR   := uqetmStepLorentzWork S
  let WMAX   := uqetmStepMaxwellWork S
  let QSINK  := uqetmStepAmbientSink S
  let QRAD   := uqetmStepRad2D S
  let WSRC   := uqetmStepElecSourceWork S
  let WMEXT  := uqetmStepMechExtWork S
  have h_eq_rad := congrArg (fun z => z + WMEXT) (uqetm_electro_quantum_subsystem_balance S)
  have h_mech : (E_M_1 - E_M_0) + QVIS = (WMEXT + WLOR) - WMAX :=
    uqetm_mechanical_subsystem_balance S
  have h_therm : ((U_TH_1 - U_TH_0) - QMC) + QSINK = QEJ + QVIS :=
    uqetm_thermal_calorimetry_balance S
  calc ((((((E_EM_1 + E_JJ_1) + E_M_1) + U_TH_1) -
          (((E_EM_0 + E_JJ_0) + E_M_0) + U_TH_0)) + QSINK) + QRAD)
    _ = ((((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + (E_M_1 - E_M_0)) +
           (U_TH_1 - U_TH_0)) + QSINK) + QRAD) := by
        rw [sub_add_sub_comm E_EM_1 E_EM_0 E_JJ_1 E_JJ_0,
            sub_add_sub_comm (E_EM_1 + E_JJ_1) (E_EM_0 + E_JJ_0) E_M_1 E_M_0,
            sub_add_sub_comm ((E_EM_1 + E_JJ_1) + E_M_1) ((E_EM_0 + E_JJ_0) + E_M_0) U_TH_1 U_TH_0]
    _ = ((((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + (E_M_1 - E_M_0)) +
           (((U_TH_1 - U_TH_0) - QMC) + QSINK)) + QMC) + QRAD) := by
        rw [uqetm_cancel_magnetocaloric
              (((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + (E_M_1 - E_M_0))
              (U_TH_1 - U_TH_0) QMC QSINK]
    _ = ((((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + (E_M_1 - E_M_0)) +
           (QEJ + QVIS)) + QMC) + QRAD) := by
        rw [h_therm]
    _ = (((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + QEJ) + QMC) +
          ((E_M_1 - E_M_0) + QVIS)) + QRAD := by
        rw [uqetm_merge_mech_diss
              ((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0))
              QEJ QMC (E_M_1 - E_M_0) QVIS]
    _ = (((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + QEJ) + QMC) +
          ((WMEXT + WLOR) - WMAX)) + QRAD := by
        rw [h_mech]
    _ = (((((((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + QEJ) + QMC) + WLOR) - WMAX) +
           QRAD) + WMEXT)) := by
        rw [← uqetm_lorentz_maxwell_shift
              ((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + QEJ) + QMC)
              WLOR WMAX WMEXT,
            _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm _ WMEXT QRAD]
    _ = WSRC + WMEXT := h_eq_rad

/-- **Theorem 26.2 (`universal_qetm_isolated_adiabatic_invariance`)**:
    When `i_src = 0`, `F_mech_ext = 0`, and `G_th = 0` (isolated adiabatic enclosure):
    1. Exact radiative invariance holds:
       `(E_EM_1 + E_QuantumJJ_1 + E_Mech_1 + U_Thermal_1) + Q_Rad2D = E_EM_0 + E_QuantumJJ_0 + E_Mech_0 + U_Thermal_0`,
    2. Since `0 ≤ Q_Rad2D`, total internal Quantum-Electro-Thermo-Mechanical energy is
       unconditionally non-increasing (`E_Total_1 ≤ E_Total_0`, and identically conserved when
       `Q_Rad2D = 0`)! -/
theorem universal_qetm_isolated_adiabatic_invariance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (h_no_elec_src : ∀ e : Fin E, S.i_src e = 0)
    (h_no_mech_ext : ∀ e : Fin E, S.F_mech_ext e = 0)
    (h_adiabatic   : ∀ e : Fin E, S.G_th e = 0) :
    ((uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
      uqetmStoredQuantumJJ S.u_jj_1 +
      uqetmStoredMech S.u_mech_1 +
      uqetmStoredThermal S.C_th S.T1) +
     uqetmStepRad2D S =
       uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
       uqetmStoredQuantumJJ S.u_jj_0 +
       uqetmStoredMech S.u_mech_0 +
       uqetmStoredThermal S.C_th S.T0) ∧
    ((uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
      uqetmStoredQuantumJJ S.u_jj_1 +
      uqetmStoredMech S.u_mech_1 +
      uqetmStoredThermal S.C_th S.T1) ≤
       uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
       uqetmStoredQuantumJJ S.u_jj_0 +
       uqetmStoredMech S.u_mech_0 +
       uqetmStoredThermal S.C_th S.T0) := by
  let E1 := uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
            uqetmStoredQuantumJJ S.u_jj_1 +
            uqetmStoredMech S.u_mech_1 +
            uqetmStoredThermal S.C_th S.T1
  let E0 := uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
            uqetmStoredQuantumJJ S.u_jj_0 +
            uqetmStoredMech S.u_mech_0 +
            uqetmStoredThermal S.C_th S.T0
  have h_src0 : uqetmStepElecSourceWork S = 0 := by
    unfold uqetmStepElecSourceWork
    have h0 : finSum E (fun e => coboundary G S.phi_mid e * S.i_src e) = 0 := by
      calc finSum E (fun e => coboundary G S.phi_mid e * S.i_src e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_elec_src e, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_mech0 : uqetmStepMechExtWork S = 0 := by
    unfold uqetmStepMechExtWork
    have h0 : finSum E (fun e => S.F_mech_ext e * S.u_mech_bar e) = 0 := by
      calc finSum E (fun e => S.F_mech_ext e * S.u_mech_bar e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_mech_ext e, zero_mul])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_sink0 : uqetmStepAmbientSink S = 0 := by
    unfold uqetmStepAmbientSink
    have h0 : finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb)) = 0 := by
      calc finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb))
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_adiabatic e, zero_mul])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_first := universal_qetm_first_law_conservation S
  change ((E1 - E0) + uqetmStepAmbientSink S) + uqetmStepRad2D S =
         uqetmStepElecSourceWork S + uqetmStepMechExtWork S at h_first
  rw [h_sink0, add_zero (E1 - E0), h_src0, h_mech0, add_zero (0 : F)] at h_first
  have h_inv : E1 + uqetmStepRad2D S = E0 := by
    calc E1 + uqetmStepRad2D S
      _ = ((E1 - E0) + E0) + uqetmStepRad2D S := by rw [sub_add_cancel E1 E0]
      _ = ((E1 - E0) + uqetmStepRad2D S) + E0 := _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm (E1 - E0) E0 (uqetmStepRad2D S)
      _ = 0 + E0 := by rw [h_first]
      _ = E0 := zero_add E0
  refine ⟨h_inv, ?_⟩
  apply hyst_sub_nonneg_iff.mp
  have h_diff : E0 - E1 = uqetmStepRad2D S := by
    rw [← h_inv, add_comm E1 (uqetmStepRad2D S), add_sub_cancel (uqetmStepRad2D S) E1]
  rw [h_diff]
  exact S.h_rad2d_nonneg

/-- Exact closed-cavity (`Q_Rad2D = 0`) adiabatic energy conservation corollary:
    when `i_src = 0`, `F_mech_ext = 0`, `G_th = 0`, and `Q_rad2d = 0`, total internal
    Quantum + Electromagnetic + Mechanical + Thermal energy is **strictly invariant**! -/
theorem universal_qetm_closed_cavity_exact_invariance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (h_no_elec_src : ∀ e : Fin E, S.i_src e = 0)
    (h_no_mech_ext : ∀ e : Fin E, S.F_mech_ext e = 0)
    (h_adiabatic   : ∀ e : Fin E, S.G_th e = 0)
    (h_closed_cav  : S.Q_rad2d = 0) :
    uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
    uqetmStoredQuantumJJ S.u_jj_1 +
    uqetmStoredMech S.u_mech_1 +
    uqetmStoredThermal S.C_th S.T1 =
      uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
      uqetmStoredQuantumJJ S.u_jj_0 +
      uqetmStoredMech S.u_mech_0 +
      uqetmStoredThermal S.C_th S.T0 := by
  have h_inv := (universal_qetm_isolated_adiabatic_invariance
    S h_no_elec_src h_no_mech_ext h_adiabatic).1
  unfold uqetmStepRad2D at h_inv
  rw [h_closed_cav, add_zero] at h_inv
  exact h_inv

/-- Exact 9-channel Clausius-Fourier universe entropy production decomposition across all coupled
    electro-thermo-mechanical-quantum nodes:
    transforms `uqetmUniverseEntropyProd S` identically into the sum of electrical (`Q_elec_diss / T_ln`),
    quantum Josephson quasiparticle (`(dt * G_jj_qp * v_e^2) / T_ln`), mechanical viscous dashpot
    (`(dt * b_visc * u_mech_bar^2) / T_ln`), and Fourier thermal-bath (`(dt * G_th * (T_ln - T_amb)^2) / (T_ln * T_amb)`)
    irreversible entropy production! -/
theorem universal_qetm_clausius_entropy_decomposition
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hT_ln  : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb : (0 : F) < S.T_amb) :
    uqetmUniverseEntropyProd S =
      finSum E (fun e =>
        (((S.Q_elec_diss e / S.T_ln e +
           (S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e))) / S.T_ln e) +
          (S.dt * (S.b_visc e * sq (S.u_mech_bar e))) / S.T_ln e) +
         (S.dt * S.G_th e * sq (S.T_ln e - S.T_amb)) / (S.T_ln e * S.T_amb))) := by
  unfold uqetmUniverseEntropyProd
  apply finSum_congr
  intro e
  have h_ne_ln : S.T_ln e ≠ 0 := ne_of_gt (hT_ln e)
  rw [cetm_node_clausius_fourier_identity h_ne_ln (ne_of_gt hT_amb) (S.h_thermal_balance e),
      S.h_total_diss_def e]
  have h_add_div : ∀ a b : F, (a + b) / S.T_ln e = a / S.T_ln e + b / S.T_ln e := by
    intro a b
    rw [div_eq_mul_inv (a + b) (S.T_ln e),
        add_mul a b (inv (S.T_ln e)),
        ← div_eq_mul_inv a (S.T_ln e),
        ← div_eq_mul_inv b (S.T_ln e)]
  rw [h_add_div, h_add_div]

/-- **Theorem 26.3 (`universal_qetm_clausius_second_law`)**:
    Across ALL coupled electro-thermo-mechanical-quantum nodes (for arbitrary Curie magnetocaloric
    exchange `q_mc e`, as well as the `q_mc e = 0` specialization, at `0 < T_ln e` and `0 < T_amb`):
    1. Total universe Clausius entropy production — uniting Joule, Shockley diode, Barkhausen,
       Bertotti, 3-pin MOSFET, memristor, **Josephson quasiparticle**, **mechanical viscous dashpot**,
       and **Fourier bath conduction** entropy — is unconditionally non-negative (`0 ≤ σ_univ`),
    2. When `∀ e, q_mc e = 0`, `0 ≤ ∑_e ((C_th(e) * (T1(e) - T0(e))) / T_ln(e) + (dt * G_th(e) * (T_ln(e) - T_amb)) / T_amb)`,
    3. Whenever ANY branch `e0 : Fin E` has non-zero electrical dissipation (`0 < Q_elec_diss e0`),
       non-zero Josephson quasiparticle dissipation (`0 < dt ∧ 0 < G_jj_qp e0 ∧ coboundary G phi_mid e0 ≠ 0`),
       non-zero mechanical viscous dashpot dissipation (`0 < dt ∧ 0 < b_visc e0 ∧ u_mech_bar e0 ≠ 0`),
       or a non-zero Fourier thermal gradient (`0 < dt ∧ 0 < G_th e0 ∧ T_ln e0 ≠ T_amb`),
       total universe Clausius entropy production is **strictly positive** (`0 < σ_univ`)! -/
theorem universal_qetm_clausius_second_law
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt     : (0 : F) ≤ S.dt)
    (hG_th   : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln   : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb  : (0 : F) < S.T_amb)
    (hD      : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB      : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy  : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc    : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos    : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem    : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (hG_jj   : ∀ e : Fin E, (0 : F) ≤ S.G_jj_qp e)
    (hb_visc : ∀ e : Fin E, (0 : F) ≤ S.b_visc e) :
    ((0 : F) ≤ uqetmUniverseEntropyProd S) ∧
    ((∀ e : Fin E, S.q_mc e = 0) →
      (0 : F) ≤ finSum E (fun e =>
        (S.C_th e * (S.T1 e - S.T0 e)) / S.T_ln e +
        (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb)) ∧
    (∀ (e0 : Fin E),
      ((0 : F) < S.Q_elec_diss e0 ∨
       ((0 : F) < S.dt ∧ (0 : F) < S.G_jj_qp e0 ∧ coboundary G S.phi_mid e0 ≠ 0) ∨
       ((0 : F) < S.dt ∧ (0 : F) < S.b_visc e0 ∧ S.u_mech_bar e0 ≠ 0) ∨
       ((0 : F) < S.dt ∧ (0 : F) < S.G_th e0 ∧ S.T_ln e0 ≠ S.T_amb)) →
      (0 : F) < uqetmUniverseEntropyProd S) := by
  let term : Fin E → F := fun e =>
    (((S.Q_elec_diss e / S.T_ln e +
       (S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e))) / S.T_ln e) +
      (S.dt * (S.b_visc e * sq (S.u_mech_bar e))) / S.T_ln e) +
     (S.dt * S.G_th e * sq (S.T_ln e - S.T_amb)) / (S.T_ln e * S.T_amb))
  have h_decomp : uqetmUniverseEntropyProd S = finSum E term :=
    universal_qetm_clausius_entropy_decomposition S hT_ln hT_amb
  have h_e_nn : ∀ e : Fin E, (0 : F) ≤ S.Q_elec_diss e / S.T_ln e := fun e =>
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg (uqetm_elec_diss_node_nonneg S hdt hD hB hGeddy hExc hMos hMem e) (hT_ln e)
  have h_qp_nn : ∀ e : Fin E,
      (0 : F) ≤ (S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e))) / S.T_ln e := fun e =>
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg
      (mul_nonneg hdt (mul_nonneg (hG_jj e) (sq_nonneg (coboundary G S.phi_mid e))))
      (hT_ln e)
  have h_visc_nn : ∀ e : Fin E,
      (0 : F) ≤ (S.dt * (S.b_visc e * sq (S.u_mech_bar e))) / S.T_ln e := fun e =>
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg
      (mul_nonneg hdt (mul_nonneg (hb_visc e) (sq_nonneg (S.u_mech_bar e))))
      (hT_ln e)
  have h_four_nn : ∀ e : Fin E,
      (0 : F) ≤ (S.dt * S.G_th e * sq (S.T_ln e - S.T_amb)) / (S.T_ln e * S.T_amb) := fun e =>
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg
      (mul_nonneg (mul_nonneg hdt (hG_th e)) (sq_nonneg (S.T_ln e - S.T_amb)))
      (OrderedField.mul_pos (hT_ln e) hT_amb)
  have h_term_nn : ∀ e : Fin E, (0 : F) ≤ term e := fun e =>
    add_nonneg (add_nonneg (add_nonneg (h_e_nn e) (h_qp_nn e)) (h_visc_nn e)) (h_four_nn e)
  have h_univ_nn : (0 : F) ≤ uqetmUniverseEntropyProd S := by
    rw [h_decomp]
    exact finSum_nonneg E term h_term_nn
  refine ⟨h_univ_nn, ?_, ?_⟩
  · intro hq_mc
    have h_mc0 :
        uqetmUniverseEntropyProd S =
          finSum E (fun e =>
            (S.C_th e * (S.T1 e - S.T0 e)) / S.T_ln e +
            (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) := by
      unfold uqetmUniverseEntropyProd
      apply finSum_congr
      intro e
      rw [hq_mc e, sub_zero]
    rw [← h_mc0]
    exact h_univ_nn
  · intro e0 h_act
    rw [h_decomp]
    apply finSum_pos_of_pos_at E term h_term_nn e0
    show (0 : F) <
      (((S.Q_elec_diss e0 / S.T_ln e0 +
         (S.dt * (S.G_jj_qp e0 * sq (coboundary G S.phi_mid e0))) / S.T_ln e0) +
        (S.dt * (S.b_visc e0 * sq (S.u_mech_bar e0))) / S.T_ln e0) +
       (S.dt * S.G_th e0 * sq (S.T_ln e0 - S.T_amb)) / (S.T_ln e0 * S.T_amb))
    cases h_act with
    | inl hE_pos =>
      have h1 : (0 : F) < S.Q_elec_diss e0 / S.T_ln e0 := div_pos hE_pos (hT_ln e0)
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 (h_qp_nn e0)) (h_visc_nn e0))
        (h_four_nn e0)
    | inr h_rest1 =>
      cases h_rest1 with
      | inl hQP =>
        have h_qp_pos :
            (0 : F) < (S.dt * (S.G_jj_qp e0 * sq (coboundary G S.phi_mid e0))) / S.T_ln e0 :=
          div_pos
            (OrderedField.mul_pos hQP.1 (OrderedField.mul_pos hQP.2.1 (sq_pos_of_ne_zero hQP.2.2)))
            (hT_ln e0)
        exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h_e_nn e0) h_qp_pos) (h_visc_nn e0))
          (h_four_nn e0)
      | inr h_rest2 =>
        cases h_rest2 with
        | inl hVisc =>
          have h_visc_pos :
              (0 : F) < (S.dt * (S.b_visc e0 * sq (S.u_mech_bar e0))) / S.T_ln e0 :=
            div_pos
              (OrderedField.mul_pos hVisc.1 (OrderedField.mul_pos hVisc.2.1 (sq_pos_of_ne_zero hVisc.2.2)))
              (hT_ln e0)
          exact add_pos_of_pos_of_nonneg
            (add_pos_of_nonneg_of_pos (add_nonneg (h_e_nn e0) (h_qp_nn e0)) h_visc_pos)
            (h_four_nn e0)
        | inr hFour =>
          have h_dT_ne : S.T_ln e0 - S.T_amb ≠ 0 :=
            fun h0 => hFour.2.2 (sub_eq_zero_iff.mp h0)
          have h_four_pos :
              (0 : F) < (S.dt * S.G_th e0 * sq (S.T_ln e0 - S.T_amb)) / (S.T_ln e0 * S.T_amb) :=
            div_pos
              (OrderedField.mul_pos (OrderedField.mul_pos hFour.1 hFour.2.1) (sq_pos_of_ne_zero h_dT_ne))
              (OrderedField.mul_pos (hT_ln e0) hT_amb)
          exact add_pos_of_nonneg_of_pos
            (add_nonneg (add_nonneg (h_e_nn e0) (h_qp_nn e0)) (h_visc_nn e0))
            h_four_pos

/-- **Theorem 26.4 (`universal_qetm_gouy_stodola_availability_decay`)**:
    Unifying Theorem 26.1 (Universal First Law) and Theorem 26.3 (Universal Clausius Second Law)
    at ANY positive node and bath temperatures `0 < T_ln e`, `0 < T_amb` proves the exact
    Gouy-Stodola exergy / Helmholtz free-availability dissipation bound across all 12 physical
    domains: in any unforced network (`i_src = 0`, `F_mech_ext = 0`),
    `((E_EM_1 + E_QuantumJJ_1 + E_Mech_1 + U_Thermal_1) - (E_EM_0 + E_QuantumJJ_0 + E_Mech_0 + U_Thermal_0)) - T_amb * ΔS_Internal ≤ 0`! -/
theorem universal_qetm_gouy_stodola_availability_decay
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt           : (0 : F) ≤ S.dt)
    (hG_th         : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln         : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb        : (0 : F) < S.T_amb)
    (hD            : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB            : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy        : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc          : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos          : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem          : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (hG_jj         : ∀ e : Fin E, (0 : F) ≤ S.G_jj_qp e)
    (hb_visc       : ∀ e : Fin E, (0 : F) ≤ S.b_visc e)
    (h_no_elec_src : ∀ e : Fin E, S.i_src e = 0)
    (h_no_mech_ext : ∀ e : Fin E, S.F_mech_ext e = 0) :
    ((uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
      uqetmStoredQuantumJJ S.u_jj_1 +
      uqetmStoredMech S.u_mech_1 +
      uqetmStoredThermal S.C_th S.T1) -
     (uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
      uqetmStoredQuantumJJ S.u_jj_0 +
      uqetmStoredMech S.u_mech_0 +
      uqetmStoredThermal S.C_th S.T0)) -
    S.T_amb * finSum E (fun e => (S.C_th e * (S.T1 e - S.T0 e) - S.q_mc e) / S.T_ln e) ≤ 0 := by
  let DE :=
    (uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
     uqetmStoredQuantumJJ S.u_jj_1 +
     uqetmStoredMech S.u_mech_1 +
     uqetmStoredThermal S.C_th S.T1) -
    (uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
     uqetmStoredQuantumJJ S.u_jj_0 +
     uqetmStoredMech S.u_mech_0 +
     uqetmStoredThermal S.C_th S.T0)
  let DS := finSum E (fun e => (S.C_th e * (S.T1 e - S.T0 e) - S.q_mc e) / S.T_ln e)
  let SIG := uqetmUniverseEntropyProd S
  have h_sig_nn : (0 : F) ≤ SIG :=
    (universal_qetm_clausius_second_law
      S hdt hG_th hT_ln hT_amb hD hB hGeddy hExc hMos hMem hG_jj hb_visc).1
  have h_tamb_ne : S.T_amb ≠ 0 := ne_of_gt hT_amb
  have h_tamb_sig : S.T_amb * SIG = S.T_amb * DS + uqetmStepAmbientSink S := by
    unfold SIG uqetmUniverseEntropyProd DS uqetmStepAmbientSink
    rw [finSum_add, mul_add]
    have h_sink_cancel :
        S.T_amb * finSum E (fun e => (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) =
          S.dt * finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb)) := by
      rw [mul_finSum E S.T_amb, mul_finSum E S.dt]
      apply finSum_congr
      intro e
      rw [mul_div_cancel_left _ h_tamb_ne, mul_assoc S.dt (S.G_th e) (S.T_ln e - S.T_amb)]
    rw [h_sink_cancel]
  have h_src0 : uqetmStepElecSourceWork S = 0 := by
    unfold uqetmStepElecSourceWork
    have h0 : finSum E (fun e => coboundary G S.phi_mid e * S.i_src e) = 0 := by
      calc finSum E (fun e => coboundary G S.phi_mid e * S.i_src e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_elec_src e, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_mech0 : uqetmStepMechExtWork S = 0 := by
    unfold uqetmStepMechExtWork
    have h0 : finSum E (fun e => S.F_mech_ext e * S.u_mech_bar e) = 0 := by
      calc finSum E (fun e => S.F_mech_ext e * S.u_mech_bar e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_mech_ext e, zero_mul])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_first : (DE + uqetmStepAmbientSink S) + uqetmStepRad2D S = 0 := by
    have h1 := universal_qetm_first_law_conservation S
    change (DE + uqetmStepAmbientSink S) + uqetmStepRad2D S =
           uqetmStepElecSourceWork S + uqetmStepMechExtWork S at h1
    rw [h_src0, h_mech0, add_zero] at h1
    exact h1
  have h_gouy : (DE - S.T_amb * DS) + (S.T_amb * SIG + uqetmStepRad2D S) = 0 := by
    calc (DE - S.T_amb * DS) + (S.T_amb * SIG + uqetmStepRad2D S)
      _ = ((DE - S.T_amb * DS) + (S.T_amb * DS + uqetmStepAmbientSink S)) + uqetmStepRad2D S := by
          rw [h_tamb_sig,
              ← add_assoc (DE - S.T_amb * DS) (S.T_amb * DS + uqetmStepAmbientSink S) (uqetmStepRad2D S)]
      _ = (((DE - S.T_amb * DS) + S.T_amb * DS) + uqetmStepAmbientSink S) + uqetmStepRad2D S := by
          rw [← add_assoc (DE - S.T_amb * DS) (S.T_amb * DS) (uqetmStepAmbientSink S)]
      _ = (DE + uqetmStepAmbientSink S) + uqetmStepRad2D S := by
          rw [sub_add_cancel DE (S.T_amb * DS)]
      _ = 0 := h_first
  have h_neg : -(DE - S.T_amb * DS) = S.T_amb * SIG + uqetmStepRad2D S :=
    (eq_neg_of_add_eq_zero h_gouy).symm
  have h_rhs_nn : (0 : F) ≤ S.T_amb * SIG + uqetmStepRad2D S :=
    add_nonneg (mul_nonneg (le_of_lt hT_amb) h_sig_nn) S.h_rad2d_nonneg
  rw [← h_neg] at h_rhs_nn
  exact nonpos_of_neg_nonneg h_rhs_nn

end UniversalQuantumElectroThermoMechanicalNetworkModule

/-! ## Module 27: Emergent Cross-State Lorentz-Tellegen Orthogonality, Rayleigh-Carson Reciprocity, Thomson-Dirichlet Variational Minimum Dissipation, Rayleigh Resistance Monotonicity, & Jacobi Maximum Power Transfer -/

section VariationalReciprocityAndRayleighModule

variable {F : Type u} [OrderedField F]

/-! ### 27.1 Bilinear Inner-Product Algebra & Discrete Coboundary / Divergence Linearity -/


theorem shared_770_ite_sub (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a - b else (0 : F)) = (if p then a else 0) - (if p then b else 0) := by
  cases inst with
  | isFalse _ => exact (sub_zero (0 : F)).symm
  | isTrue _  => rfl

/-- Symmetry of the finite-dimensional `OrderedField` inner product `dot`. -/
theorem shared_662_dot_comm {n : Nat} (x y : Fin n → F) :
    dot x y = dot y x :=
  finSum_congr (fun k => mul_comm (x k) (y k))

/-- Left additivity of `dot`. -/
theorem shared_823_dot_add_left {n : Nat} (x y z : Fin n → F) :
    dot (fun k => x k + y k) z = dot x z + dot y z := by
  unfold dot
  calc finSum n (fun k => (x k + y k) * z k)
    _ = finSum n (fun k => x k * z k + y k * z k) := finSum_congr (fun k => add_mul _ _ _)
    _ = finSum n (fun k => x k * z k) + finSum n (fun k => y k * z k) := finSum_add n _ _

/-- Right additivity of `dot`. -/
theorem shared_793_dot_add_right {n : Nat} (x y z : Fin n → F) :
    dot x (fun k => y k + z k) = dot x y + dot x z := by
  unfold dot
  calc finSum n (fun k => x k * (y k + z k))
    _ = finSum n (fun k => x k * y k + x k * z k) := finSum_congr (fun k => mul_add _ _ _)
    _ = finSum n (fun k => x k * y k) + finSum n (fun k => x k * z k) := finSum_add n _ _

/-- Right subtraction linearity of `dot`. -/
theorem shared_260_dot_sub_right {n : Nat} (x y z : Fin n → F) :
    dot x (fun k => y k - z k) = dot x y - dot x z := by
  unfold dot
  calc finSum n (fun k => x k * (y k - z k))
    _ = finSum n (fun k => x k * y k - x k * z k) := finSum_congr (fun k => mul_sub _ _ _)
    _ = finSum n (fun k => x k * y k) - finSum n (fun k => x k * z k) := finSum_sub n _ _

omit [OrderedField F] in
theorem jos_dot_zero_left [NonOrderedField F] {n : Nat} (x y : Fin n → F) (hx : ∀ k, x k = 0) :
    dot x y = 0 := by
  unfold dot
  calc finSum n (fun k => x k * y k)
    _ = finSum n (fun _ => (0 : F)) := finSum_congr (fun k => by rw [hx k, zero_mul])
    _ = 0 := finSum_zero n


/-- Exact linearity of discrete graph `coboundary` under node-potential subtraction. -/
theorem shared_795_coboundary_sub {V E : Nat}
    (G : CircuitGraph V E) (phi1 phi2 : Fin V → F) (e : Fin E) :
    coboundary G (fun v => phi1 v - phi2 v) e =
      coboundary G phi1 e - coboundary G phi2 e := by
  unfold coboundary
  exact _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm (phi1 (G.src e)) (phi2 (G.src e))
    (phi1 (G.dst e)) (phi2 (G.dst e))

/-! ### 27.2 Emergent Cross-State Faraday-Lorentz-Tellegen Orthogonality -/

/-- **Theorem 27.1 (`emergent_cross_state_faraday_tellegen`)**:
    Cross-experiment bilinear orthogonality between ANY Faraday state `(phi_A, v_A, dPhi_A)`
    (`v_A e = coboundary G phi_A e - dPhi_A e`) and ANY KCL state `i_B` (`∀ w, divergence G i_B w = 0`)
    on `G` — even across distinct times, frequencies, constitutive laws, or nonlinear operating points:
    `dot v_A i_B + dot dPhi_A i_B = 0`. -/
theorem emergent_cross_state_faraday_tellegen {V E : Nat}
    (G : CircuitGraph V E) (phi_A : Fin V → F) (v_A dPhi_A i_B : Fin E → F)
    (h_faraday_A : ∀ e : Fin E, v_A e = coboundary G phi_A e - dPhi_A e)
    (h_kcl_B : ∀ w : Fin V, divergence G i_B w = 0) :
    dot v_A i_B + dot dPhi_A i_B = 0 := by
  have hv : dot v_A i_B = dot (fun e => coboundary G phi_A e - dPhi_A e) i_B :=
    finSum_congr (fun e => by rw [h_faraday_A e])
  calc dot v_A i_B + dot dPhi_A i_B
    _ = (dot (coboundary G phi_A) i_B - dot dPhi_A i_B) + dot dPhi_A i_B := by
        rw [hv, dot_sub_left]
    _ = dot (coboundary G phi_A) i_B := sub_add_cancel _ _
    _ = dot phi_A (divergence G i_B) := discrete_green_gauss G phi_A i_B
    _ = 0 := dot_zero_right phi_A (divergence G i_B) h_kcl_B

/-- **Theorem 27.2 (`emergent_cross_state_lorentz_skew_identity`)**:
    Discrete Lorentz Quasi-Power Skew-Orthogonality between any two full Faraday states
    `(phi_A, v_A, dPhi_A, i_A)` and `(phi_B, v_B, dPhi_B, i_B)` with arbitrary nodal boundary injections:
    `(dot v_A i_B + dot dPhi_A i_B) - (dot v_B i_A + dot dPhi_B i_A) =
       dot phi_A (divergence G i_B) - dot phi_B (divergence G i_A)`,
    collapsing identically to `(dot v_A i_B - dot v_B i_A) + (dot dPhi_A i_B - dot dPhi_B i_A) = 0`
    whenever both currents satisfy interior KCL. -/
theorem emergent_cross_state_lorentz_skew_identity {V E : Nat}
    (G : CircuitGraph V E) (phi_A phi_B : Fin V → F)
    (v_A dPhi_A i_A v_B dPhi_B i_B : Fin E → F)
    (h_faraday_A : ∀ e : Fin E, v_A e = coboundary G phi_A e - dPhi_A e)
    (h_faraday_B : ∀ e : Fin E, v_B e = coboundary G phi_B e - dPhi_B e) :
    ((dot v_A i_B + dot dPhi_A i_B) - (dot v_B i_A + dot dPhi_B i_A) =
       dot phi_A (divergence G i_B) - dot phi_B (divergence G i_A)) ∧
    ((∀ w : Fin V, divergence G i_A w = 0) →
     (∀ w : Fin V, divergence G i_B w = 0) →
     (dot v_A i_B - dot v_B i_A) + (dot dPhi_A i_B - dot dPhi_B i_A) = 0) := by
  have hA : dot v_A i_B + dot dPhi_A i_B = dot phi_A (divergence G i_B) := by
    have hvA : dot v_A i_B = dot (fun e => coboundary G phi_A e - dPhi_A e) i_B :=
      finSum_congr (fun e => by rw [h_faraday_A e])
    rw [hvA, dot_sub_left, sub_add_cancel, discrete_green_gauss]
  have hB : dot v_B i_A + dot dPhi_B i_A = dot phi_B (divergence G i_A) := by
    have hvB : dot v_B i_A = dot (fun e => coboundary G phi_B e - dPhi_B e) i_A :=
      finSum_congr (fun e => by rw [h_faraday_B e])
    rw [hvB, dot_sub_left, sub_add_cancel, discrete_green_gauss]
  refine ⟨by rw [hA, hB], ?_⟩
  intro h_kcl_A h_kcl_B
  have hA0 : dot v_A i_B + dot dPhi_A i_B = 0 :=
    emergent_cross_state_faraday_tellegen G phi_A v_A dPhi_A i_B h_faraday_A h_kcl_B
  have hB0 : dot v_B i_A + dot dPhi_B i_A = 0 :=
    emergent_cross_state_faraday_tellegen G phi_B v_B dPhi_B i_A h_faraday_B h_kcl_A
  calc (dot v_A i_B - dot v_B i_A) + (dot dPhi_A i_B - dot dPhi_B i_A)
    _ = (dot v_A i_B + dot dPhi_A i_B) - (dot v_B i_A + dot dPhi_B i_A) :=
        sub_add_sub_comm _ _ _ _
    _ = 0 - 0 := by rw [hA0, hB0]
    _ = 0 := sub_self 0

/-! ### 27.3 Emergent Rayleigh-Carson Port & Nodal Reciprocity -/

/-- **Theorem 27.3 (`emergent_rayleigh_carson_reciprocity`)**:
    Two independent port-current experiments `(phi_A, i_ohm_A, iS_A)` and `(phi_B, i_ohm_B, iS_B)`
    on a conductance network (`i_ohm_X e = G_e e * coboundary G phi_X e`,
    `∀ w, divergence G (fun e => i_ohm_X e - iS_X e) w = 0`) automatically satisfy exact port reciprocity
    `dot (coboundary G phi_A) iS_B = dot (coboundary G phi_B) iS_A` — proved purely from
    `discrete_green_gauss` and multiplication commutativity (zero reciprocity axioms assumed). -/
theorem emergent_rayleigh_carson_reciprocity {V E : Nat}
    (G : CircuitGraph V E) (G_e : Fin E → F)
    (phi_A phi_B : Fin V → F)
    (i_ohm_A iS_A i_ohm_B iS_B : Fin E → F)
    (h_ohm_A : ∀ e : Fin E, i_ohm_A e = G_e e * coboundary G phi_A e)
    (h_kcl_A : ∀ w : Fin V, divergence G (fun e => i_ohm_A e - iS_A e) w = 0)
    (h_ohm_B : ∀ e : Fin E, i_ohm_B e = G_e e * coboundary G phi_B e)
    (h_kcl_B : ∀ w : Fin V, divergence G (fun e => i_ohm_B e - iS_B e) w = 0) :
    dot (coboundary G phi_A) iS_B = dot (coboundary G phi_B) iS_A := by
  have h_port_B : dot (coboundary G phi_A) i_ohm_B = dot (coboundary G phi_A) iS_B := by
    apply sub_eq_zero_iff.mp
    rw [← _root_.AxiomaticCircuits.shared_260_dot_sub_right, discrete_green_gauss]
    exact dot_zero_right phi_A _ h_kcl_B
  have h_port_A : dot (coboundary G phi_B) i_ohm_A = dot (coboundary G phi_B) iS_A := by
    apply sub_eq_zero_iff.mp
    rw [← _root_.AxiomaticCircuits.shared_260_dot_sub_right, discrete_green_gauss]
    exact dot_zero_right phi_B _ h_kcl_A
  have h_symm : dot (coboundary G phi_A) i_ohm_B = dot (coboundary G phi_B) i_ohm_A := by
    unfold dot
    apply finSum_congr
    intro e
    rw [h_ohm_B e, h_ohm_A e]
    calc coboundary G phi_A e * (G_e e * coboundary G phi_B e)
      _ = (coboundary G phi_A e * G_e e) * coboundary G phi_B e :=
          (mul_assoc (coboundary G phi_A e) (G_e e) (coboundary G phi_B e)).symm
      _ = coboundary G phi_B e * (coboundary G phi_A e * G_e e) :=
          mul_comm (coboundary G phi_A e * G_e e) (coboundary G phi_B e)
      _ = coboundary G phi_B e * (G_e e * coboundary G phi_A e) := by
          rw [mul_comm (coboundary G phi_A e) (G_e e)]
  exact h_port_B.symm.trans (h_symm.trans h_port_A)

/-- **Theorem 27.4 (`emergent_nodal_greens_reciprocity`)**:
    Multi-terminal nodal Green's-function reciprocity (`Z_ab = Z_ba`): for any two nodal current
    injection profiles `J_A, J_B : Fin V → F` driving a conductance network (`divergence G i_ohm_X w = J_X w`),
    `dot phi_A J_B = dot phi_B J_A` without inverting or assuming symmetry of a Laplacian matrix. -/
theorem emergent_nodal_greens_reciprocity {V E : Nat}
    (G : CircuitGraph V E) (G_e : Fin E → F)
    (phi_A phi_B J_A J_B : Fin V → F)
    (i_ohm_A i_ohm_B : Fin E → F)
    (h_ohm_A : ∀ e : Fin E, i_ohm_A e = G_e e * coboundary G phi_A e)
    (h_div_A : ∀ w : Fin V, divergence G i_ohm_A w = J_A w)
    (h_ohm_B : ∀ e : Fin E, i_ohm_B e = G_e e * coboundary G phi_B e)
    (h_div_B : ∀ w : Fin V, divergence G i_ohm_B w = J_B w) :
    dot phi_A J_B = dot phi_B J_A := by
  have hA : dot phi_A J_B = dot (coboundary G phi_A) i_ohm_B := by
    calc dot phi_A J_B
      _ = dot phi_A (divergence G i_ohm_B) :=
          finSum_congr (fun w => by rw [h_div_B w])
      _ = dot (coboundary G phi_A) i_ohm_B := (discrete_green_gauss G phi_A i_ohm_B).symm
  have hB : dot phi_B J_A = dot (coboundary G phi_B) i_ohm_A := by
    calc dot phi_B J_A
      _ = dot phi_B (divergence G i_ohm_A) :=
          finSum_congr (fun w => by rw [h_div_A w])
      _ = dot (coboundary G phi_B) i_ohm_A := (discrete_green_gauss G phi_B i_ohm_A).symm
  rw [hA, hB]
  unfold dot
  apply finSum_congr
  intro e
  rw [h_ohm_B e, h_ohm_A e]
  calc coboundary G phi_A e * (G_e e * coboundary G phi_B e)
    _ = (coboundary G phi_A e * G_e e) * coboundary G phi_B e :=
        (mul_assoc (coboundary G phi_A e) (G_e e) (coboundary G phi_B e)).symm
    _ = coboundary G phi_B e * (coboundary G phi_A e * G_e e) :=
        mul_comm (coboundary G phi_A e * G_e e) (coboundary G phi_B e)
    _ = coboundary G phi_B e * (G_e e * coboundary G phi_A e) := by
        rw [mul_comm (coboundary G phi_A e) (G_e e)]

/-! ### 27.4 Emergent Thomson (Lord Kelvin) Minimum Joule Dissipation & Rayleigh Monotonicity -/

theorem shared_468_sq_diff_expand (a b : F) :
    sq b - sq a = sq (b - a) + (a * (b - a) + a * (b - a)) := by
  have h_exp : sq b = (sq (b - a) + (a * (b - a) + a * (b - a))) + sq a := by
    calc sq b
      _ = ((b - a) + a) * ((b - a) + a) := by
          unfold sq
          rw [sub_add_cancel b a]
      _ = (b - a) * ((b - a) + a) + a * ((b - a) + a) := add_mul (b - a) a ((b - a) + a)
      _ = ((b - a) * (b - a) + (b - a) * a) + (a * (b - a) + a * a) := by
          rw [mul_add (b - a) (b - a) a, mul_add a (b - a) a]
      _ = ((b - a) * (b - a) + a * (b - a)) + (a * (b - a) + a * a) := by
          rw [mul_comm (b - a) a]
      _ = (((b - a) * (b - a) + a * (b - a)) + a * (b - a)) + a * a :=
          (add_assoc ((b - a) * (b - a) + a * (b - a)) (a * (b - a)) (a * a)).symm
      _ = (sq (b - a) + (a * (b - a) + a * (b - a))) + sq a := by
          unfold sq
          rw [add_assoc ((b - a) * (b - a)) (a * (b - a)) (a * (b - a))]
  rw [h_exp, add_sub_cancel]

theorem shared_686_weighted_sq_diff (w a b : F) :
    w * sq b - w * sq a =
      w * sq (b - a) + ((w * a) * (b - a) + (w * a) * (b - a)) := by
  calc w * sq b - w * sq a
    _ = w * (sq b - sq a) := (mul_sub w (sq b) (sq a)).symm
    _ = w * (sq (b - a) + (a * (b - a) + a * (b - a))) := by rw [_root_.AxiomaticCircuits.shared_468_sq_diff_expand a b]
    _ = w * sq (b - a) + w * (a * (b - a) + a * (b - a)) := mul_add w _ _
    _ = w * sq (b - a) + (w * (a * (b - a)) + w * (a * (b - a))) := by rw [mul_add w _ _]
    _ = w * sq (b - a) + ((w * a) * (b - a) + (w * a) * (b - a)) := by
        rw [← mul_assoc w a (b - a)]

/-- Sign-free Pythagorean dissipation identity underlying Thomson's principle (valid for any `R : Fin E → F`). -/
theorem jos_thomson_pythagorean_identity {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w) :
    finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e)) =
      finSum E (fun e => R e * sq (i_trial e - i_true e)) := by
  have h_orth : dot (coboundary G phi) (fun e => i_trial e - i_true e) = 0 := by
    rw [discrete_green_gauss]
    apply dot_zero_right
    intro w
    rw [_root_.AxiomaticCircuits.shared_100_divergence_sub, h_div_eq w, sub_self]
  calc finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e))
    _ = finSum E (fun e => R e * sq (i_trial e) - R e * sq (i_true e)) :=
        (finSum_sub E _ _).symm
    _ = finSum E (fun e =>
          R e * sq (i_trial e - i_true e) +
          (coboundary G phi e * (i_trial e - i_true e) +
           coboundary G phi e * (i_trial e - i_true e))) := by
        apply finSum_congr
        intro e
        rw [_root_.AxiomaticCircuits.shared_686_weighted_sq_diff (R e) (i_true e) (i_trial e), h_ohm e]
    _ = finSum E (fun e => R e * sq (i_trial e - i_true e)) +
        (dot (coboundary G phi) (fun e => i_trial e - i_true e) +
         dot (coboundary G phi) (fun e => i_trial e - i_true e)) := by
        rw [finSum_add, finSum_add]
        rfl
    _ = finSum E (fun e => R e * sq (i_trial e - i_true e)) := by
        rw [h_orth, add_zero, add_zero]

/-- **Theorem 27.5 (`emergent_thomson_minimum_joule_dissipation`)**:
    Lord Kelvin / Thomson's Minimum-Heat Principle emerges algebraically from Ohm's law and
    `discrete_green_gauss` alone (zero assumed variational principles):
    1. Exact Pythagorean dissipation identity:
       `P(i_trial) - P(i_true) = ∑_e R_e (i_trial e - i_true e)^2`,
    2. Unconditional global minimum `P(i_true) ≤ P(i_trial)` whenever `∀ e, 0 ≤ R e`,
    3. Strict uniqueness `P(i_true) < P(i_trial)` whenever `0 < R e0` and `i_trial e0 ≠ i_true e0`. -/
theorem emergent_thomson_minimum_joule_dissipation {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e) :
    (finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e)) =
       finSum E (fun e => R e * sq (i_trial e - i_true e))) ∧
    (finSum E (fun e => R e * sq (i_true e)) ≤ finSum E (fun e => R e * sq (i_trial e))) ∧
    (∀ e0 : Fin E, (0 : F) < R e0 → i_trial e0 ≠ i_true e0 →
       finSum E (fun e => R e * sq (i_true e)) < finSum E (fun e => R e * sq (i_trial e))) := by
  have h_pyth := jos_thomson_pythagorean_identity G R i_true i_trial phi h_ohm h_div_eq
  have h_term_nn : ∀ e : Fin E, (0 : F) ≤ R e * sq (i_trial e - i_true e) :=
    fun e => mul_nonneg (hR_nonneg e) (sq_nonneg (i_trial e - i_true e))
  have h_le :
      finSum E (fun e => R e * sq (i_true e)) ≤ finSum E (fun e => R e * sq (i_trial e)) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_pyth]
    exact finSum_nonneg E _ h_term_nn
  have h_strict :
      ∀ e0 : Fin E, (0 : F) < R e0 → i_trial e0 ≠ i_true e0 →
        finSum E (fun e => R e * sq (i_true e)) < finSum E (fun e => R e * sq (i_trial e)) := by
    intro e0 hR0 hne
    apply lt_of_sub_pos
    rw [h_pyth]
    have hdiff_ne : i_trial e0 - i_true e0 ≠ 0 :=
      fun h0 => hne (sub_eq_zero_iff.mp h0)
    have hpos0 : (0 : F) < R e0 * sq (i_trial e0 - i_true e0) :=
      OrderedField.mul_pos hR0 (sq_pos_of_ne_zero hdiff_ne)
    exact finSum_pos_of_pos_at E _ h_term_nn e0 hpos0
  exact ⟨h_pyth, h_le, h_strict⟩

/-- **Theorem 27.6 (`emergent_thomson_current_uniqueness`)**:
    Constructive uniqueness of Ohmic current distribution (zero `Classical.choice`):
    on a strictly resistive network (`∀ e, 0 < R e`), any trial flow with matching boundary divergence
    and equal Joule dissipation coincides with `i_true` on every edge. -/
theorem emergent_thomson_current_uniqueness {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w)
    (hR_pos : ∀ e : Fin E, (0 : F) < R e)
    (h_eq_power :
      finSum E (fun e => R e * sq (i_trial e)) = finSum E (fun e => R e * sq (i_true e))) :
    ∀ e : Fin E, i_trial e = i_true e := by
  have h_thom := emergent_thomson_minimum_joule_dissipation G R i_true i_trial phi
    h_ohm h_div_eq (fun e => le_of_lt (hR_pos e))
  intro e
  cases OrderedField.lt_trichotomy (i_trial e) (i_true e) with
  | inl hlt =>
    have hne : i_trial e ≠ i_true e := fun h => OrderedField.lt_irrefl _ (h ▸ hlt)
    have h_p_lt := h_thom.2.2 e (hR_pos e) hne
    rw [h_eq_power] at h_p_lt
    exact False.elim (OrderedField.lt_irrefl _ h_p_lt)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have h_p_lt := h_thom.2.2 e (hR_pos e) (ne_of_gt hgt)
      rw [h_eq_power] at h_p_lt
      exact False.elim (OrderedField.lt_irrefl _ h_p_lt)

/-- **Theorem 27.7 (`emergent_rayleigh_monotonicity_exact_gap`)**:
    Exact Variational Decomposition of Rayleigh's Resistance Monotonicity Law:
    `∑_e R_B(e) i_B(e)^2 - ∑_e R_A(e) i_A(e)^2 = ∑_e (R_B(e) - R_A(e)) i_B(e)^2 + ∑_e R_A(e) (i_B(e) - i_A(e))^2`,
    splitting the power increment into direct local resistance increase plus Thomson current-redistribution cost. -/
theorem emergent_rayleigh_monotonicity_exact_gap {V E : Nat}
    (G : CircuitGraph V E) (R_A R_B i_A i_B : Fin E → F) (phi_A : Fin V → F)
    (h_ohm_A : ∀ e : Fin E, R_A e * i_A e = coboundary G phi_A e)
    (h_div_eq : ∀ w : Fin V, divergence G i_B w = divergence G i_A w) :
    finSum E (fun e => R_B e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_A e)) =
      finSum E (fun e => (R_B e - R_A e) * sq (i_B e)) +
      finSum E (fun e => R_A e * sq (i_B e - i_A e)) := by
  have h_pyth := jos_thomson_pythagorean_identity G R_A i_A i_B phi_A h_ohm_A h_div_eq
  have h_direct :
      finSum E (fun e => R_B e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_B e)) =
        finSum E (fun e => (R_B e - R_A e) * sq (i_B e)) := by
    rw [← finSum_sub]
    exact finSum_congr (fun e => (sub_mul (R_B e) (R_A e) (sq (i_B e))).symm)
  calc finSum E (fun e => R_B e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_A e))
    _ = (finSum E (fun e => R_B e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_B e))) +
        (finSum E (fun e => R_A e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_A e))) :=
        (sub_add_sub_cancel _ _ _).symm
    _ = finSum E (fun e => (R_B e - R_A e) * sq (i_B e)) +
        finSum E (fun e => R_A e * sq (i_B e - i_A e)) := by
        rw [h_direct, h_pyth]

/-- **Theorem 27.8 (`emergent_rayleigh_resistance_monotonicity`)**:
    Rayleigh's Resistance Monotonicity Law! If network B has edge resistances `∀ e, R_A e ≤ R_B e`
    (`0 ≤ R_A e`), `R_A e * i_A e = coboundary G phi_A e`, and `∀ w, divergence G i_B w = divergence G i_A w`,
    then `finSum E (fun e => R_A e * sq (i_A e)) ≤ finSum E (fun e => R_B e * sq (i_B e))`:
    increasing edge resistances or cutting branches never decreases dissipated power or driving-point resistance. -/
theorem emergent_rayleigh_resistance_monotonicity {V E : Nat}
    (G : CircuitGraph V E) (R_A R_B i_A i_B : Fin E → F) (phi_A : Fin V → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R_A e)
    (hR_mono : ∀ e : Fin E, R_A e ≤ R_B e)
    (h_ohm_A : ∀ e : Fin E, R_A e * i_A e = coboundary G phi_A e)
    (h_div_eq : ∀ w : Fin V, divergence G i_B w = divergence G i_A w) :
    finSum E (fun e => R_A e * sq (i_A e)) ≤ finSum E (fun e => R_B e * sq (i_B e)) := by
  apply hyst_sub_nonneg_iff.mp
  rw [emergent_rayleigh_monotonicity_exact_gap G R_A R_B i_A i_B phi_A h_ohm_A h_div_eq]
  apply add_nonneg
  · exact finSum_nonneg E _ (fun e =>
      mul_nonneg (hyst_sub_nonneg_iff.mpr (hR_mono e)) (sq_nonneg (i_B e)))
  · exact finSum_nonneg E _ (fun e =>
      mul_nonneg (hR_nonneg e) (sq_nonneg (i_B e - i_A e)))

/-! ### 27.5 Emergent Dirichlet Minimum Co-Energy, Dual Conductance Monotonicity, & Prager-Synge Hypercircle -/

/-- **Theorem 27.9 (`emergent_dirichlet_minimum_coenergy`)**:
    Dirichlet's Dual Potential Minimum Co-Energy Principle over trial node potentials `phi_trial`
    clamped at active boundary nodes (`∀ w, (phi_trial w - phi_true w) * divergence G i_true w = 0`,
    which holds automatically at every interior KCL node `divergence G i_true w = 0` and every clamped
    terminal `phi_trial w = phi_true w`):
    1. Exact Pythagorean co-energy identity:
       `∑_e G_e (d⁰ φ_trial)^2 - ∑_e G_e (d⁰ φ_true)^2 = ∑_e G_e (d⁰ φ_trial - d⁰ φ_true)^2`,
    2. Unconditional minimum `E_co(φ_true) ≤ E_co(φ_trial)` whenever `∀ e, 0 ≤ G_e e`,
    3. Strict uniqueness `E_co(φ_true) < E_co(φ_trial)` whenever `0 < G_e e0` and
       `coboundary G phi_trial e0 ≠ coboundary G phi_true e0`. -/
theorem emergent_dirichlet_minimum_coenergy {V E : Nat}
    (G : CircuitGraph V E) (G_e i_true : Fin E → F) (phi_true phi_trial : Fin V → F)
    (h_ohm : ∀ e : Fin E, i_true e = G_e e * coboundary G phi_true e)
    (h_bc : ∀ w : Fin V, (phi_trial w - phi_true w) * divergence G i_true w = 0)
    (hG_nonneg : ∀ e : Fin E, (0 : F) ≤ G_e e) :
    (finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) -
       finSum E (fun e => G_e e * sq (coboundary G phi_true e)) =
         finSum E (fun e => G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e))) ∧
    (finSum E (fun e => G_e e * sq (coboundary G phi_true e)) ≤
       finSum E (fun e => G_e e * sq (coboundary G phi_trial e))) ∧
    (∀ e0 : Fin E, (0 : F) < G_e e0 →
       coboundary G phi_trial e0 ≠ coboundary G phi_true e0 →
       finSum E (fun e => G_e e * sq (coboundary G phi_true e)) <
         finSum E (fun e => G_e e * sq (coboundary G phi_trial e))) := by
  have h_orth :
      dot i_true (fun e => coboundary G phi_trial e - coboundary G phi_true e) = 0 := by
    calc dot i_true (fun e => coboundary G phi_trial e - coboundary G phi_true e)
      _ = dot (fun e => coboundary G phi_trial e - coboundary G phi_true e) i_true :=
          _root_.AxiomaticCircuits.shared_662_dot_comm _ _
      _ = dot (coboundary G (fun w => phi_trial w - phi_true w)) i_true :=
          finSum_congr (fun e => by rw [_root_.AxiomaticCircuits.shared_795_coboundary_sub])
      _ = dot (fun w => phi_trial w - phi_true w) (divergence G i_true) :=
          discrete_green_gauss G (fun w => phi_trial w - phi_true w) i_true
      _ = finSum V (fun _ => (0 : F)) := finSum_congr h_bc
      _ = 0 := finSum_zero V
  have h_pyth :
      finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) -
        finSum E (fun e => G_e e * sq (coboundary G phi_true e)) =
          finSum E (fun e =>
            G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) := by
    calc finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) -
           finSum E (fun e => G_e e * sq (coboundary G phi_true e))
      _ = finSum E (fun e =>
            G_e e * sq (coboundary G phi_trial e) -
            G_e e * sq (coboundary G phi_true e)) := (finSum_sub E _ _).symm
      _ = finSum E (fun e =>
            G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e) +
            (i_true e * (coboundary G phi_trial e - coboundary G phi_true e) +
             i_true e * (coboundary G phi_trial e - coboundary G phi_true e))) := by
          apply finSum_congr
          intro e
          rw [_root_.AxiomaticCircuits.shared_686_weighted_sq_diff (G_e e) (coboundary G phi_true e) (coboundary G phi_trial e),
              ← h_ohm e]
      _ = finSum E (fun e =>
            G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) +
          (dot i_true (fun e => coboundary G phi_trial e - coboundary G phi_true e) +
           dot i_true (fun e => coboundary G phi_trial e - coboundary G phi_true e)) := by
          rw [finSum_add, finSum_add]
          rfl
      _ = finSum E (fun e =>
            G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) := by
          rw [h_orth, add_zero, add_zero]
  have h_term_nn :
      ∀ e : Fin E,
        (0 : F) ≤ G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e) :=
    fun e => mul_nonneg (hG_nonneg e) (sq_nonneg _)
  have h_le :
      finSum E (fun e => G_e e * sq (coboundary G phi_true e)) ≤
        finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_pyth]
    exact finSum_nonneg E _ h_term_nn
  have h_strict :
      ∀ e0 : Fin E, (0 : F) < G_e e0 →
        coboundary G phi_trial e0 ≠ coboundary G phi_true e0 →
        finSum E (fun e => G_e e * sq (coboundary G phi_true e)) <
          finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) := by
    intro e0 hG0 hne
    apply lt_of_sub_pos
    rw [h_pyth]
    have hdiff_ne : coboundary G phi_trial e0 - coboundary G phi_true e0 ≠ 0 :=
      fun h0 => hne (sub_eq_zero_iff.mp h0)
    exact finSum_pos_of_pos_at E _ h_term_nn e0
      (OrderedField.mul_pos hG0 (sq_pos_of_ne_zero hdiff_ne))
  exact ⟨h_pyth, h_le, h_strict⟩

/-- **Theorem 27.10 (`emergent_dirichlet_conductance_monotonicity`)**:
    Dual Rayleigh-Dirichlet Conductance Monotonicity Law: under clamped Dirichlet terminal potentials
    (`∀ w, (phi_B w - phi_A w) * divergence G i_A w = 0`), increasing branch conductances (`0 ≤ G_A e ≤ G_B e`,
    e.g., widening conductors or shorting nodes) never decreases total co-energy / effective port conductance:
    `finSum E (fun e => G_A e * sq (coboundary G phi_A e)) ≤ finSum E (fun e => G_B e * sq (coboundary G phi_B e))`. -/
theorem emergent_dirichlet_conductance_monotonicity {V E : Nat}
    (G : CircuitGraph V E) (G_A G_B i_A : Fin E → F) (phi_A phi_B : Fin V → F)
    (hG_nonneg : ∀ e : Fin E, (0 : F) ≤ G_A e)
    (hG_mono : ∀ e : Fin E, G_A e ≤ G_B e)
    (h_ohm_A : ∀ e : Fin E, i_A e = G_A e * coboundary G phi_A e)
    (h_bc : ∀ w : Fin V, (phi_B w - phi_A w) * divergence G i_A w = 0) :
    finSum E (fun e => G_A e * sq (coboundary G phi_A e)) ≤
      finSum E (fun e => G_B e * sq (coboundary G phi_B e)) := by
  have h_dir := (emergent_dirichlet_minimum_coenergy G G_A i_A phi_A phi_B h_ohm_A h_bc hG_nonneg).2.1
  have h_pointwise :
      finSum E (fun e => G_A e * sq (coboundary G phi_B e)) ≤
        finSum E (fun e => G_B e * sq (coboundary G phi_B e)) := by
    apply hyst_sub_nonneg_iff.mp
    rw [← finSum_sub]
    have h_eq :
        finSum E (fun e => G_B e * sq (coboundary G phi_B e) - G_A e * sq (coboundary G phi_B e)) =
          finSum E (fun e => (G_B e - G_A e) * sq (coboundary G phi_B e)) :=
      finSum_congr (fun e => (sub_mul (G_B e) (G_A e) _).symm)
    rw [h_eq]
    exact finSum_nonneg E _ (fun e =>
      mul_nonneg (hyst_sub_nonneg_iff.mpr (hG_mono e)) (sq_nonneg _))
  exact hyst_le_trans h_dir h_pointwise



theorem jos_hypercircle_pointwise {r g : F} (hrg : r * g = 1) (di dv : F) :
    r * sq (di - g * dv) = (r * sq di + g * sq dv) - (dv * di + dv * di) := by
  have h_g_sq : r * sq (g * dv) = g * sq dv := by
    unfold sq
    calc r * ((g * dv) * (g * dv))
      _ = r * ((g * g) * (dv * dv)) := by rw [mul_mul_mul_comm g dv g dv]
      _ = (r * (g * g)) * (dv * dv) := (mul_assoc r (g * g) (dv * dv)).symm
      _ = ((r * g) * g) * (dv * dv) := by rw [← mul_assoc r g g]
      _ = g * (dv * dv) := by rw [hrg, one_mul]
  have h_cross : r * (di * (g * dv)) = dv * di := by
    calc r * (di * (g * dv))
      _ = r * ((g * dv) * di) := by rw [mul_comm di (g * dv)]
      _ = r * (g * (dv * di)) := by rw [mul_assoc g dv di]
      _ = (r * g) * (dv * di) := (mul_assoc r g (dv * di)).symm
      _ = dv * di := by rw [hrg, one_mul]
  calc r * sq (di - g * dv)
    _ = r * ((sq di + sq (g * dv)) - (di * (g * dv) + di * (g * dv))) := by
        rw [_root_.AxiomaticCircuits.shared_599_sq_sub_expand]
    _ = r * (sq di + sq (g * dv)) - r * (di * (g * dv) + di * (g * dv)) := mul_sub _ _ _
    _ = (r * sq di + r * sq (g * dv)) - (r * (di * (g * dv)) + r * (di * (g * dv))) := by
        rw [mul_add, mul_add]
    _ = (r * sq di + g * sq dv) - (dv * di + dv * di) := by
        rw [h_g_sq, h_cross]

/-- **Theorem 27.11 (`emergent_prager_synge_hypercircle`)**:
    Prager-Synge Primal-Dual Hypercircle Identity on Circuits!
    For ANY unconstrained trial potential `phi_trial : Fin V → F` and ANY KCL-compatible trial current
    `i_trial : Fin E → F` (`∀ w, divergence G i_trial w = divergence G i_true w`) on a reciprocal
    conductance/resistance network (`R e * G_e e = 1`, `i_true e = G_e e * coboundary G phi_true e`),
    the observable constitutive Ohm's-law residual splits by exact Pythagoras orthogonality into the sum
    of the unknown primal current error energy and dual voltage error co-energy:
    `∑_e R_e (i_trial e - G_e e * d⁰ φ_trial e)^2 = ∑_e R_e (i_trial e - i_true e)^2 + ∑_e G_e (d⁰ φ_trial e - d⁰ φ_true e)^2`. -/
theorem emergent_prager_synge_hypercircle {V E : Nat}
    (G : CircuitGraph V E) (R G_e i_true i_trial : Fin E → F)
    (phi_true phi_trial : Fin V → F)
    (h_inv : ∀ e : Fin E, R e * G_e e = 1)
    (h_ohm : ∀ e : Fin E, i_true e = G_e e * coboundary G phi_true e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w) :
    finSum E (fun e => R e * sq (i_trial e - G_e e * coboundary G phi_trial e)) =
      finSum E (fun e => R e * sq (i_trial e - i_true e)) +
      finSum E (fun e => G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) := by
  have h_orth :
      dot (fun e => coboundary G phi_trial e - coboundary G phi_true e)
          (fun e => i_trial e - i_true e) = 0 := by
    calc dot (fun e => coboundary G phi_trial e - coboundary G phi_true e)
             (fun e => i_trial e - i_true e)
      _ = dot (coboundary G (fun w => phi_trial w - phi_true w))
              (fun e => i_trial e - i_true e) :=
          finSum_congr (fun e => by rw [_root_.AxiomaticCircuits.shared_795_coboundary_sub])
      _ = dot (fun w => phi_trial w - phi_true w)
              (divergence G (fun e => i_trial e - i_true e)) :=
          discrete_green_gauss G _ _
      _ = 0 := by
          apply dot_zero_right
          intro w
          rw [_root_.AxiomaticCircuits.shared_100_divergence_sub, h_div_eq w, sub_self]
  have h_res :
      ∀ e : Fin E,
        i_trial e - G_e e * coboundary G phi_trial e =
          (i_trial e - i_true e) - G_e e * (coboundary G phi_trial e - coboundary G phi_true e) := by
    intro e
    rw [mul_sub (G_e e) (coboundary G phi_trial e) (coboundary G phi_true e), ← h_ohm e]
    calc i_trial e - G_e e * coboundary G phi_trial e
      _ = (i_trial e - i_true e) + (i_true e - G_e e * coboundary G phi_trial e) :=
          (sub_add_sub_cancel _ _ _).symm
      _ = (i_trial e - i_true e) - (G_e e * coboundary G phi_trial e - i_true e) := by
          rw [sub_eq_add_neg (i_trial e - i_true e) (G_e e * coboundary G phi_trial e - i_true e),
              neg_sub]
  calc finSum E (fun e => R e * sq (i_trial e - G_e e * coboundary G phi_trial e))
    _ = finSum E (fun e =>
          (R e * sq (i_trial e - i_true e) +
           G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) -
          ((coboundary G phi_trial e - coboundary G phi_true e) * (i_trial e - i_true e) +
           (coboundary G phi_trial e - coboundary G phi_true e) * (i_trial e - i_true e))) := by
        apply finSum_congr
        intro e
        rw [h_res e]
        exact jos_hypercircle_pointwise (h_inv e)
          (i_trial e - i_true e) (coboundary G phi_trial e - coboundary G phi_true e)
    _ = (finSum E (fun e => R e * sq (i_trial e - i_true e)) +
         finSum E (fun e => G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e))) -
        (dot (fun e => coboundary G phi_trial e - coboundary G phi_true e)
             (fun e => i_trial e - i_true e) +
         dot (fun e => coboundary G phi_trial e - coboundary G phi_true e)
             (fun e => i_trial e - i_true e)) := by
        rw [finSum_sub, finSum_add, finSum_add]
        rfl
    _ = finSum E (fun e => R e * sq (i_trial e - i_true e)) +
        finSum E (fun e => G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e)) := by
        rw [h_orth, add_zero, sub_zero]

/-! ### 27.6 Emergent Jacobi Maximum Power Transfer & 50% Matched-Efficiency Trade-Off -/

theorem jos_four_mul_mul (a b : F) :
    (4 * a) * b = (a * b + a * b) + (a * b + a * b) := by
  show (((1 + 1) + (1 + 1)) * a) * b = (a * b + a * b) + (a * b + a * b)
  rw [add_mul (1 + 1) (1 + 1) a, add_mul 1 1 a, one_mul,
      add_mul (a + a) (a + a) b, add_mul a a b]

theorem shared_773_four_ab_identity (a b : F) :
    sq (a + b) - (4 * a) * b = sq (b - a) := by
  have h_sum : sq (b - a) + (4 * a) * b = sq (a + b) := by
    calc sq (b - a) + (4 * a) * b
      _ = ((sq b + sq a) - (b * a + b * a)) + ((a * b + a * b) + (a * b + a * b)) := by
          rw [_root_.AxiomaticCircuits.shared_599_sq_sub_expand b a, jos_four_mul_mul a b]
      _ = ((sq a + sq b) - (a * b + a * b)) + ((a * b + a * b) + (a * b + a * b)) := by
          rw [add_comm (sq b) (sq a), mul_comm b a]
      _ = (((sq a + sq b) - (a * b + a * b)) + (a * b + a * b)) + (a * b + a * b) :=
          (add_assoc _ _ _).symm
      _ = (sq a + sq b) + (a * b + a * b) := by rw [sub_add_cancel]
      _ = sq (a + b) := (_root_.AxiomaticCircuits.shared_452_w1a7_sq_add_expand a b).symm
  rw [← h_sum, add_sub_cancel]

/-- **Theorem 27.12 (`emergent_jacobi_maximum_power_transfer`)**:
    Jacobi's Maximum Power Transfer & Exact Reflection-Mismatch Identity!
    For a Thevenin source `v_L = V_oc - R_s * i_L` driving load `v_L = R_L * i_L`
    (`0 < R_s`, `0 ≤ R_L`):
    1. Unique load current: `i_L = V_oc / (R_s + R_L)`,
    2. Exact reflection-mismatch identity:
       `sq V_oc / (4 * R_s) - v_L * i_L = (sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L))`,
    3. Unconditional maximum power bound: `v_L * i_L ≤ sq V_oc / (4 * R_s)`,
    4. Strict sub-optimality on impedance mismatch: `V_oc ≠ 0 ∧ R_L ≠ R_s → v_L * i_L < sq V_oc / (4 * R_s)`,
    5. Exact peak attainment at conjugate/resistive match: `R_L = R_s → v_L * i_L = sq V_oc / (4 * R_s)`. -/
theorem emergent_jacobi_maximum_power_transfer
    {V_oc R_s R_L v_L i_L : F}
    (hRs : (0 : F) < R_s)
    (hRL : (0 : F) ≤ R_L)
    (h_thev : v_L = V_oc - R_s * i_L)
    (h_load : v_L = R_L * i_L) :
    (i_L = V_oc / (R_s + R_L)) ∧
    (sq V_oc / (4 * R_s) - v_L * i_L =
       (sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L))) ∧
    (v_L * i_L ≤ sq V_oc / (4 * R_s)) ∧
    ((V_oc ≠ 0 ∧ R_L ≠ R_s) → v_L * i_L < sq V_oc / (4 * R_s)) ∧
    (R_L = R_s → v_L * i_L = sq V_oc / (4 * R_s)) := by
  have hsum_pos : (0 : F) < R_s + R_L := add_pos_of_pos_of_nonneg hRs hRL
  have hsum_ne : R_s + R_L ≠ 0 := ne_of_gt hsum_pos
  have h_mul_i : (R_s + R_L) * i_L = V_oc := by
    calc (R_s + R_L) * i_L
      _ = R_s * i_L + R_L * i_L := add_mul R_s R_L i_L
      _ = (V_oc - R_s * i_L) + R_s * i_L := by
          rw [← h_load, h_thev, add_comm (R_s * i_L) (V_oc - R_s * i_L)]
      _ = V_oc := sub_add_cancel V_oc (R_s * i_L)
  have hi_eq : i_L = V_oc / (R_s + R_L) :=
    (eq_div_iff_mul_eq hsum_ne).mpr h_mul_i
  have h4Rs_pos : (0 : F) < 4 * R_s := OrderedField.mul_pos four_pos hRs
  have h4Rs_ne : 4 * R_s ≠ 0 := ne_of_gt h4Rs_pos
  have hsq_sum_pos : (0 : F) < sq (R_s + R_L) := sq_pos_of_ne_zero hsum_ne
  have hD_pos : (0 : F) < (4 * R_s) * sq (R_s + R_L) :=
    OrderedField.mul_pos h4Rs_pos hsq_sum_pos
  have hD_ne : (4 * R_s) * sq (R_s + R_L) ≠ 0 := ne_of_gt hD_pos
  have h_sq_Voc : sq i_L * sq (R_s + R_L) = sq V_oc := by
    unfold sq
    calc (i_L * i_L) * ((R_s + R_L) * (R_s + R_L))
      _ = (i_L * (R_s + R_L)) * (i_L * (R_s + R_L)) :=
          mul_mul_mul_comm i_L i_L (R_s + R_L) (R_s + R_L)
      _ = V_oc * V_oc := by rw [mul_comm i_L (R_s + R_L), h_mul_i]
  have h_ident :
      sq V_oc / (4 * R_s) - v_L * i_L =
        (sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L)) := by
    apply eq_of_mul_right_cancel hD_ne
    have h_rhs :
        ((sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L))) *
          ((4 * R_s) * sq (R_s + R_L)) =
          sq V_oc * sq (R_L - R_s) :=
      div_mul_cancel _ hD_ne
    have h_term1 :
        (sq V_oc / (4 * R_s)) * ((4 * R_s) * sq (R_s + R_L)) =
          sq V_oc * sq (R_s + R_L) := by
      rw [← mul_assoc (sq V_oc / (4 * R_s)) (4 * R_s) (sq (R_s + R_L)),
          div_mul_cancel (sq V_oc) h4Rs_ne]
    have h_term2 :
        (v_L * i_L) * ((4 * R_s) * sq (R_s + R_L)) =
          sq V_oc * ((4 * R_s) * R_L) := by
      have hv_i : v_L * i_L = R_L * sq i_L := by
        unfold sq
        rw [h_load, mul_assoc]
      calc (v_L * i_L) * ((4 * R_s) * sq (R_s + R_L))
        _ = (R_L * sq i_L) * ((4 * R_s) * sq (R_s + R_L)) := by rw [hv_i]
        _ = (R_L * (4 * R_s)) * (sq i_L * sq (R_s + R_L)) :=
            mul_mul_mul_comm R_L (sq i_L) (4 * R_s) (sq (R_s + R_L))
        _ = (R_L * (4 * R_s)) * sq V_oc := by rw [h_sq_Voc]
        _ = sq V_oc * ((4 * R_s) * R_L) := by
            rw [mul_comm (R_L * (4 * R_s)) (sq V_oc), mul_comm R_L (4 * R_s)]
    calc (sq V_oc / (4 * R_s) - v_L * i_L) * ((4 * R_s) * sq (R_s + R_L))
      _ = (sq V_oc / (4 * R_s)) * ((4 * R_s) * sq (R_s + R_L)) -
          (v_L * i_L) * ((4 * R_s) * sq (R_s + R_L)) := sub_mul _ _ _
      _ = sq V_oc * sq (R_s + R_L) - sq V_oc * ((4 * R_s) * R_L) := by
          rw [h_term1, h_term2]
      _ = sq V_oc * (sq (R_s + R_L) - (4 * R_s) * R_L) := (mul_sub _ _ _).symm
      _ = sq V_oc * sq (R_L - R_s) := by rw [_root_.AxiomaticCircuits.shared_773_four_ab_identity R_s R_L]
      _ = ((sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L))) *
            ((4 * R_s) * sq (R_s + R_L)) := h_rhs.symm
  have h_le : v_L * i_L ≤ sq V_oc / (4 * R_s) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_ident, div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (sq_nonneg V_oc) (sq_nonneg (R_L - R_s)))
      (le_of_lt (inv_pos hD_pos))
  have h_lt : (V_oc ≠ 0 ∧ R_L ≠ R_s) → v_L * i_L < sq V_oc / (4 * R_s) := by
    intro hne
    apply lt_of_sub_pos
    rw [h_ident]
    have hdiff_ne : R_L - R_s ≠ 0 := fun h0 => hne.2 (sub_eq_zero_iff.mp h0)
    have hnum_pos : (0 : F) < sq V_oc * sq (R_L - R_s) :=
      OrderedField.mul_pos (sq_pos_of_ne_zero hne.1) (sq_pos_of_ne_zero hdiff_ne)
    exact div_pos hnum_pos hD_pos
  have h_match : R_L = R_s → v_L * i_L = sq V_oc / (4 * R_s) := by
    intro h_eq
    apply Eq.symm
    apply sub_eq_zero_iff.mp
    rw [h_ident, h_eq, sub_self]
    unfold sq
    rw [mul_zero, mul_zero, div_eq_mul_inv, zero_mul]
  exact ⟨hi_eq, h_ident, h_le, h_lt, h_match⟩

/-- **Theorem 27.13 (`emergent_jacobi_efficiency_fifty_percent_law`)**:
    Jacobi's Power-vs-Efficiency Dilemma:
    1. Exact source power split: `V_oc * i_L = R_s * sq i_L + v_L * i_L` (internal Joule loss + load power),
    2. At maximum power transfer (`R_L = R_s`), internal source loss equals delivered load power
       (`R_s * sq i_L = v_L * i_L`, i.e., `V_oc * i_L = 2 * (v_L * i_L)`, exact 50% efficiency),
    3. For any active source (`V_oc ≠ 0`), load power strictly exceeds internal source loss (> 50% efficiency)
       if and only if `R_s < R_L` (light loading, which by Theorem 27.12 strictly sacrifices peak power!). -/
theorem emergent_jacobi_efficiency_fifty_percent_law
    {V_oc R_s R_L v_L i_L : F}
    (hRs : (0 : F) < R_s)
    (hRL : (0 : F) ≤ R_L)
    (h_thev : v_L = V_oc - R_s * i_L)
    (h_load : v_L = R_L * i_L) :
    (V_oc * i_L = R_s * sq i_L + v_L * i_L) ∧
    (R_L = R_s → V_oc * i_L = 2 * (v_L * i_L)) ∧
    (V_oc ≠ 0 → (R_s * sq i_L < v_L * i_L ↔ R_s < R_L)) := by
  have h_split : V_oc * i_L = R_s * sq i_L + v_L * i_L := by
    have hVoc : V_oc = v_L + R_s * i_L := by
      rw [h_thev, sub_add_cancel]
    calc V_oc * i_L
      _ = (v_L + R_s * i_L) * i_L := by rw [hVoc]
      _ = v_L * i_L + (R_s * i_L) * i_L := add_mul v_L (R_s * i_L) i_L
      _ = R_s * sq i_L + v_L * i_L := by
          unfold sq
          rw [mul_assoc R_s i_L i_L, add_comm (v_L * i_L) (R_s * (i_L * i_L))]
  have hv_i : v_L * i_L = R_L * sq i_L := by
    unfold sq
    rw [h_load, mul_assoc]
  have h_fifty : R_L = R_s → V_oc * i_L = 2 * (v_L * i_L) := by
    intro h_eq
    rw [h_split, hv_i, h_eq]
    show R_s * sq i_L + R_s * sq i_L = (1 + 1) * (R_s * sq i_L)
    rw [add_mul, one_mul]
  have h_eff : V_oc ≠ 0 → (R_s * sq i_L < v_L * i_L ↔ R_s < R_L) := by
    intro hVoc_ne
    have hi_eq := (emergent_jacobi_maximum_power_transfer hRs hRL h_thev h_load).1
    have hsum_ne : R_s + R_L ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hRs hRL)
    have hi_ne : i_L ≠ 0 := by
      intro hi0
      have hmul : (R_s + R_L) * i_L = V_oc :=
        (eq_div_iff_mul_eq hsum_ne).mp hi_eq
      rw [hi0, mul_zero] at hmul
      exact hVoc_ne hmul.symm
    have hsq_pos : (0 : F) < sq i_L := sq_pos_of_ne_zero hi_ne
    rw [hv_i]
    constructor
    · intro hlt
      have hdiff : (0 : F) < (R_L - R_s) * sq i_L := by
        rw [sub_mul]
        exact sub_pos_of_lt hlt
      have hinv_pos : (0 : F) < inv (sq i_L) := inv_pos hsq_pos
      have hm := OrderedField.mul_pos hdiff hinv_pos
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hsq_pos), mul_one] at hm
      exact lt_of_sub_pos hm
    · intro hlt
      exact mul_lt_mul_of_pos_right hlt hsq_pos
  exact ⟨h_split, h_fifty, h_eff⟩

end VariationalReciprocityAndRayleighModule

/-! ## Module 28: Emergent Third-Law Absolute-Zero Barrier, Arithmetic-Midpoint Sub-Zero Catastrophe, Exact Clausius 1854 Cyclic State-Function Theorem, & Arbitrary-Graph Inter-Node Fourier Clausius Second Law -/

section ThirdLawAndGraphClausiusModule

variable {F : Type u} [OrderedField F]

/-! ### Local Algebraic & Order Helpers (`lorGyr_*`, `Init`-Only, Zero `Classical.choice`) -/




theorem shared_105_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one




theorem shared_672_lt_of_mul_pos_right {a b c : F} (h : a * c < b * c) (hc : (0 : F) < c) : a < b := by
  have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
  rw [← div_eq_mul_inv (a * c) c, ← div_eq_mul_inv (b * c) c,
      mul_div_cancel_right a (ne_of_gt hc), mul_div_cancel_right b (ne_of_gt hc)] at h1
  exact h1

theorem shared_73_lt_of_mul_pos_left {a b c : F} (h : c * a < c * b) (hc : (0 : F) < c) : a < b := by
  rw [mul_comm c a, mul_comm c b] at h
  exact _root_.AxiomaticCircuits.shared_672_lt_of_mul_pos_right h hc



theorem lorGyr_div_lt_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    b / c < a ↔ b < a * c := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b (ne_of_gt hc)] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← div_eq_mul_inv b c, ← div_eq_mul_inv (a * c) c,
        mul_div_cancel_right a (ne_of_gt hc)] at hm
    exact hm




theorem lorGyr_neg_div_neg {a b : F} (hb : b ≠ 0) : (-a) / (-b) = a / b := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (_root_.AxiomaticCircuits.shared_71_p07_nofOsc_neg_ne_zero hb)).mpr
  rw [neg_mul, mul_div_cancel_left a hb]

theorem lorGyr_sub_div_sub_swap {a b c d : F} (hcd : c ≠ d) :
    (a - b) / (c - d) = (b - a) / (d - c) := by
  have hdc : d - c ≠ 0 := shared_lorGyr_sub_ne_zero_of_ne (fun h => hcd h.symm)
  rw [← neg_sub b a, ← neg_sub d c]
  exact lorGyr_neg_div_neg hdc


/-! ### Part 1: Constructive Refutation of Naive Arithmetic-Midpoint Fourier Cooling -/

/-- **Theorem 28.1a (`arithmetic_midpoint_fourier_closed_form`)**:
    Exact closed-form next-step temperature and sub-zero equivalence for naive arithmetic-midpoint
    passive Fourier cooling `C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb)))`:
    with `0 < C_th`, `0 ≤ dt`, `0 ≤ G_th`, the denominator `2 * C_th + dt * G_th` is strictly positive,
    `T1 = (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb)) / (2 * C_th + dt * G_th)`, and
    `T1 < 0 ↔ 2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb)`. -/
theorem arithmetic_midpoint_fourier_closed_form
    {C_th T0 T1 T_amb dt G_th : F}
    (hC : (0 : F) < C_th) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_th)
    (h_evol : C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb)))) :
    (0 : F) < 2 * C_th + dt * G_th ∧
    T1 = (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb)) / (2 * C_th + dt * G_th) ∧
    (T1 < 0 ↔ 2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb)) := by
  have h2C : (0 : F) < 2 * C_th := OrderedField.mul_pos two_pos hC
  have hdtG : (0 : F) ≤ dt * G_th := mul_nonneg hdt hG
  have h_denom_pos : (0 : F) < 2 * C_th + dt * G_th := add_pos_of_pos_of_nonneg h2C hdtG
  have h_denom_ne : 2 * C_th + dt * G_th ≠ 0 := ne_of_gt h_denom_pos
  have h_mul2 : (C_th * (T1 - T0)) * 2 = (-(dt * (G_th * ((T1 + T0) / 2 - T_amb)))) * 2 :=
    congrArg (fun x => x * 2) h_evol
  have h_lhs : (C_th * (T1 - T0)) * 2 = 2 * C_th * T1 - 2 * C_th * T0 := by
    calc (C_th * (T1 - T0)) * 2
      _ = 2 * (C_th * (T1 - T0)) := mul_comm _ 2
      _ = (2 * C_th) * (T1 - T0) := (mul_assoc 2 C_th (T1 - T0)).symm
      _ = 2 * C_th * T1 - 2 * C_th * T0 := mul_sub (2 * C_th) T1 T0
  have h_mid2 : ((T1 + T0) / 2 - T_amb) * 2 = T1 + (T0 - 2 * T_amb) := by
    calc ((T1 + T0) / 2 - T_amb) * 2
      _ = ((T1 + T0) / 2) * 2 - T_amb * 2 := sub_mul _ T_amb 2
      _ = (T1 + T0) - 2 * T_amb := by
          rw [div_mul_cancel (T1 + T0) two_ne_zero, mul_comm T_amb 2]
      _ = T1 + (T0 - 2 * T_amb) := by
          rw [sub_eq_add_neg (T1 + T0) (2 * T_amb), add_assoc, ← sub_eq_add_neg T0 (2 * T_amb)]
  have h_rhs :
      (-(dt * (G_th * ((T1 + T0) / 2 - T_amb)))) * 2 =
        -(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb) := by
    calc (-(dt * (G_th * ((T1 + T0) / 2 - T_amb)))) * 2
      _ = -((dt * (G_th * ((T1 + T0) / 2 - T_amb))) * 2) := neg_mul _ 2
      _ = -((dt * G_th) * (((T1 + T0) / 2 - T_amb) * 2)) := by
          rw [← mul_assoc dt G_th _, mul_assoc (dt * G_th) _ 2]
      _ = -((dt * G_th) * (T1 + (T0 - 2 * T_amb))) := by rw [h_mid2]
      _ = -(dt * G_th * T1 + dt * G_th * (T0 - 2 * T_amb)) := by rw [mul_add]
      _ = -(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb) := by
          rw [neg_add, ← sub_eq_add_neg]
  have h_lin : (2 * C_th + dt * G_th) * T1 = 2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb) := by
    rw [h_lhs, h_rhs] at h_mul2
    have h_step1 :
        (2 * C_th * T1 - 2 * C_th * T0) + 2 * C_th * T0 =
          (-(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb)) + 2 * C_th * T0 :=
      congrArg (fun x => x + 2 * C_th * T0) h_mul2
    rw [sub_add_cancel] at h_step1
    have h_step2 :
        dt * G_th * T1 + 2 * C_th * T1 =
          dt * G_th * T1 + ((-(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb)) + 2 * C_th * T0) :=
      congrArg (fun x => dt * G_th * T1 + x) h_step1
    have h_simp_r :
        dt * G_th * T1 + ((-(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb)) + 2 * C_th * T0) =
          2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb) := by
      calc dt * G_th * T1 + ((-(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb)) + 2 * C_th * T0)
        _ = (dt * G_th * T1 + (-(dt * G_th * T1) + (-(dt * G_th * (T0 - 2 * T_amb))))) +
              2 * C_th * T0 := by
            rw [sub_eq_add_neg (-(dt * G_th * T1)) _,
                ← add_assoc (dt * G_th * T1) _ (2 * C_th * T0)]
        _ = ((dt * G_th * T1 + -(dt * G_th * T1)) + (-(dt * G_th * (T0 - 2 * T_amb)))) +
              2 * C_th * T0 := by
            rw [← add_assoc (dt * G_th * T1) (-(dt * G_th * T1)) _]
        _ = (-(dt * G_th * (T0 - 2 * T_amb))) + 2 * C_th * T0 := by
            rw [add_neg_cancel, zero_add]
        _ = 2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb) := by
            rw [add_comm, ← sub_eq_add_neg]
    rw [h_simp_r, ← add_mul (dt * G_th) (2 * C_th) T1, add_comm (dt * G_th) (2 * C_th)] at h_step2
    exact h_step2
  have h_T1 :
      T1 = (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb)) / (2 * C_th + dt * G_th) :=
    (eq_div_iff_mul_eq h_denom_ne).mpr h_lin
  have h_lt_iff : T1 < 0 ↔ 2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb) := by
    rw [h_T1]
    refine Iff.trans (shared_lorGyr_div_lt_zero_iff_of_pos h_denom_pos) ?_
    constructor
    · intro hneg
      have hpos : (0 : F) < dt * G_th * (T0 - 2 * T_amb) - 2 * C_th * T0 := by
        rw [← neg_sub (2 * C_th * T0) (dt * G_th * (T0 - 2 * T_amb))]
        exact neg_pos_of_neg hneg
      exact lt_of_sub_pos hpos
    · intro hlt
      have hpos : (0 : F) < dt * G_th * (T0 - 2 * T_amb) - 2 * C_th * T0 := sub_pos_of_lt hlt
      have h1 := OrderedField.add_lt_add_left hpos (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb))
      rw [add_zero, ← neg_sub (2 * C_th * T0) (dt * G_th * (T0 - 2 * T_amb)), add_neg_cancel] at h1
      exact h1
  exact ⟨h_denom_pos, h_T1, h_lt_iff⟩

/-- **Theorem 28.1b (`arithmetic_midpoint_fourier_subzero_violation`)**:
    Constructive Refutation of Naive Arithmetic-Midpoint Fourier Cooling:
    Whenever `0 < C_th`, `0 ≤ dt`, `0 ≤ G_th`,
    `C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb)))`, and
    `2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb)`, the denominator `2 * C_th + dt * G_th > 0`
    yields the unique closed-form update `T1` and strictly violates the Third-Law absolute-zero
    barrier (`T1 < 0`, unphysical sub-absolute-zero temperature)! -/
theorem arithmetic_midpoint_fourier_subzero_violation
    {C_th T0 T1 T_amb dt G_th : F}
    (hC : (0 : F) < C_th) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_th)
    (h_evol : C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb))))
    (h_overshoot : 2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb)) :
    (0 : F) < 2 * C_th + dt * G_th ∧
    T1 = (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb)) / (2 * C_th + dt * G_th) ∧
    T1 < 0 := by
  have hc := arithmetic_midpoint_fourier_closed_form hC hdt hG h_evol
  exact ⟨hc.1, hc.2.1, hc.2.2.mpr h_overshoot⟩

/-- **Theorem 28.1c (`arithmetic_midpoint_positive_bath_subzero_witness`)**:
    Universal Positive-Bath Sub-Zero Witness over ANY `OrderedField F`:
    For EVERY `0 < C_th`, `0 < G_th`, and strictly positive ambient bath `0 < T_amb`, starting at
    strictly positive device temperature `T0 = 4 * T_amb > 0` and taking one valid positive time
    step `dt = ((4 + 2) * C_th) / G_th > 0`, naive arithmetic-midpoint passive cooling to the
    positive reservoir `T_amb > 0` drives `T1 = -(T_amb / 2) < 0` across absolute zero! -/
theorem arithmetic_midpoint_positive_bath_subzero_witness
    {C_th G_th T_amb : F}
    (hC : (0 : F) < C_th) (hG : (0 : F) < G_th) (hTamb : (0 : F) < T_amb) :
    let T0 := 4 * T_amb
    let dt := ((4 + 2) * C_th) / G_th
    let T1 := -(T_amb / 2)
    (0 : F) < T0 ∧ (0 : F) < dt ∧
    C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb))) ∧
    T1 < 0 := by
  have hT0_pos : (0 : F) < 4 * T_amb := OrderedField.mul_pos four_pos hTamb
  have h6_pos : (0 : F) < 4 + 2 := add_pos four_pos two_pos
  have hdt_pos : (0 : F) < ((4 + 2) * C_th) / G_th :=
    div_pos (OrderedField.mul_pos h6_pos hC) hG
  have hT1_neg : -(T_amb / 2) < 0 := by
    have hp : (0 : F) < T_amb / 2 := div_pos hTamb two_pos
    have h1 := OrderedField.add_lt_add_left hp (-(T_amb / 2))
    rw [add_zero, neg_add_cancel] at h1
    exact h1
  have h4 : (4 : F) = 2 + 2 := rfl
  have h_evol :
      C_th * (-(T_amb / 2) - 4 * T_amb) =
        -((((4 + 2) * C_th) / G_th) * (G_th * ((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb))) := by
    apply eq_of_mul_right_cancel four_ne_zero
    have h4_split : ∀ x : F, x * 4 = (x * 2) * 2 := by
      intro x
      rw [mul_assoc]
      show x * 4 = x * ((1 + 1) * (1 + 1))
      have h22 : ((1 : F) + 1) * (1 + 1) = 4 := by
        rw [mul_add, mul_one]
        rfl
      rw [h22]
    have h_dtG : (((4 + 2) * C_th) / G_th) * G_th = (4 + 2) * C_th :=
      div_mul_cancel ((4 + 2) * C_th) (ne_of_gt hG)
    have h_half4 : (T_amb / 2) * 4 = 2 * T_amb := by
      rw [h4_split (T_amb / 2), div_mul_cancel T_amb two_ne_zero, mul_comm]
    have h_4T_2 : (4 * T_amb) - 2 * T_amb = 2 * T_amb := by
      rw [h4, add_mul, add_sub_cancel]
    have h_lhs4 : (C_th * (-(T_amb / 2) - 4 * T_amb)) * 4 = -(C_th * ((4 * 4 + 2) * T_amb)) := by
      calc (C_th * (-(T_amb / 2) - 4 * T_amb)) * 4
        _ = C_th * ((-(T_amb / 2) - 4 * T_amb) * 4) := mul_assoc C_th _ 4
        _ = C_th * ((-(T_amb / 2)) * 4 - (4 * T_amb) * 4) := by rw [sub_mul]
        _ = C_th * (-(2 * T_amb) - (4 * 4) * T_amb) := by
            rw [neg_mul, h_half4, mul_assoc 4 T_amb 4, mul_comm T_amb 4, ← mul_assoc 4 4 T_amb]
        _ = C_th * (-((4 * 4 + 2) * T_amb)) := by
            rw [sub_eq_add_neg (-(2 * T_amb)) ((4 * 4) * T_amb), ← neg_add,
                add_comm (2 * T_amb) ((4 * 4) * T_amb), ← add_mul]
        _ = -(C_th * ((4 * 4 + 2) * T_amb)) := mul_neg C_th _
    have h_mid4 : ((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb) * 4 = (2 + 1) * T_amb := by
      calc ((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb) * 4
        _ = (((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb) * 2) * 2 := h4_split _
        _ = (((-(T_amb / 2) + 4 * T_amb) / 2) * 2 - T_amb * 2) * 2 := by rw [sub_mul]
        _ = ((-(T_amb / 2) + (4 * T_amb - 2 * T_amb))) * 2 := by
            rw [div_mul_cancel _ two_ne_zero, mul_comm T_amb 2,
                sub_eq_add_neg (-(T_amb / 2) + 4 * T_amb) (2 * T_amb),
                add_assoc, ← sub_eq_add_neg (4 * T_amb) (2 * T_amb)]
        _ = (-(T_amb / 2) + 2 * T_amb) * 2 := by rw [h_4T_2]
        _ = (-(T_amb / 2)) * 2 + (2 * T_amb) * 2 := add_mul _ _ 2
        _ = -T_amb + 4 * T_amb := by
            rw [neg_mul, div_mul_cancel T_amb two_ne_zero,
                mul_assoc 2 T_amb 2, mul_comm T_amb 2, ← mul_assoc 2 2 T_amb]
            have h22 : (2 : F) * 2 = 4 := by
              show ((1 : F) + 1) * (1 + 1) = 4
              rw [mul_add, mul_one]
              rfl
            rw [h22]
        _ = (2 + 1) * T_amb := by
            rw [add_comm (-T_amb) (4 * T_amb), ← sub_eq_add_neg]
            have h4_31 : (4 : F) = (2 + 1) + 1 := by
              show (1 + 1) + (1 + 1) = ((1 + 1) + 1) + 1
              rw [← add_assoc (1 + 1) 1 1]
            rw [h4_31, add_mul, one_mul, add_sub_cancel]
    have h6_3 : ((4 : F) + 2) * (2 + 1) = 4 * 4 + 2 := by
      have h42_2 : ((4 : F) + 2) * 2 = 4 * 2 + 4 := by
        rw [add_mul]
        have h22 : (2 : F) * 2 = 4 := by
          show ((1 : F) + 1) * (1 + 1) = 4
          rw [mul_add, mul_one]
          rfl
        rw [h22]
      calc ((4 : F) + 2) * (2 + 1)
        _ = (4 + 2) * 2 + (4 + 2) * 1 := mul_add (4 + 2) 2 1
        _ = (4 * 2 + 4) + (4 + 2) := by rw [h42_2, mul_one]
        _ = ((4 * 2 + 4) + 4) + 2 := (add_assoc (4 * 2 + 4) 4 2).symm
        _ = (4 * 2 + (4 + 4)) + 2 := by rw [add_assoc (4 * 2) 4 4]
        _ = (4 * 2 + 4 * 2) + 2 := by rw [← _root_.AxiomaticCircuits.shared_511_p05_mul_two 4]
        _ = 4 * (2 + 2) + 2 := by rw [← mul_add 4 2 2]
        _ = 4 * 4 + 2 := rfl
    have h_rhs4 :
        (-((((4 + 2) * C_th) / G_th) * (G_th * ((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb)))) * 4 =
          -(C_th * ((4 * 4 + 2) * T_amb)) := by
      calc (-((((4 + 2) * C_th) / G_th) * (G_th * ((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb)))) * 4
        _ = -(((((4 + 2) * C_th) / G_th) * G_th) *
              (((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb) * 4)) := by
            rw [neg_mul, ← mul_assoc (((4 + 2) * C_th) / G_th) G_th _,
                mul_assoc ((((4 + 2) * C_th) / G_th) * G_th) _ 4]
        _ = -(((4 + 2) * C_th) * ((2 + 1) * T_amb)) := by rw [h_dtG, h_mid4]
        _ = -(C_th * (((4 + 2) * (2 + 1)) * T_amb)) := by
            rw [mul_comm (4 + 2) C_th, mul_assoc C_th (4 + 2) ((2 + 1) * T_amb),
                ← mul_assoc (4 + 2) (2 + 1) T_amb]
        _ = -(C_th * ((4 * 4 + 2) * T_amb)) := by rw [h6_3]
    exact h_lhs4.trans h_rhs4.symm
  exact ⟨hT0_pos, hdt_pos, h_evol, hT1_neg⟩

/-! ### Part 2: Emergent Boltzmann Positivity from Homomorphism & Third-Law Absolute-Zero Barrier -/

/-- **Theorem 28.2a (`emergent_exp_pos_from_homomorphism`)**:
    Membraneless GF5 Vortex Emergent Exponential Positivity (ZERO positivity or monotonicity axioms!):
    Over ANY `OrderedField F`, ANY map `exp : F → F` satisfying ONLY `exp 0 = 1` and the group
    homomorphism law `exp (x + y) = exp x * exp y` automatically satisfies:
    1. `exp u = sq (exp (u / 2))`,
    2. `exp u * exp (-u) = 1`,
    3. `exp u ≠ 0`, and
    4. `0 < exp u` for ALL `u : F`! -/
theorem emergent_exp_pos_from_homomorphism {exp : F → F}
    (h_zero : exp 0 = 1)
    (h_add : ∀ x y : F, exp (x + y) = exp x * exp y) (u : F) :
    exp u = sq (exp (u / 2)) ∧
    exp u * exp (-u) = 1 ∧
    exp u ≠ 0 ∧
    (0 : F) < exp u := by
  have h_sq : exp u = sq (exp (u / 2)) := by
    unfold sq
    calc exp u
      _ = exp (u / 2 + u / 2) := congrArg exp (_root_.AxiomaticCircuits.shared_844_ecg_div_mul_two_half u).symm
      _ = exp (u / 2) * exp (u / 2) := h_add (u / 2) (u / 2)
  have h_inv : exp u * exp (-u) = 1 := by
    calc exp u * exp (-u)
      _ = exp (u + (-u)) := (h_add u (-u)).symm
      _ = exp 0 := by rw [add_neg_cancel]
      _ = 1 := h_zero
  have h_ne : exp u ≠ 0 := by
    intro h0
    have h10 : (1 : F) = 0 := by
      rw [← h_inv, h0, zero_mul]
    exact _root_.AxiomaticCircuits.shared_105_one_ne_zero h10
  have h_half_ne : exp (u / 2) ≠ 0 := by
    intro hh0
    apply h_ne
    rw [h_sq]
    unfold sq
    rw [hh0, mul_zero]
  have h_pos : (0 : F) < exp u := by
    rw [h_sq]
    exact sq_pos_of_ne_zero h_half_ne
  exact ⟨h_sq, h_inv, h_ne, h_pos⟩

/-- Operational Boltzmann exponential law extended with the additive-to-multiplicative group law
    `exp (x + y) = exp x * exp y` (positivity `0 < exp u` is NOT assumed — it emerges!). -/
structure HomomorphicBoltzmannExpLaw (exp : F → F) extends BoltzmannExpLaw exp : Prop where
  exp_add : ∀ x y : F, exp (x + y) = exp x * exp y

/-- Convex Boltzmann exponential law extending `HomomorphicBoltzmannExpLaw` with the supporting
    tangent line inequality `1 + x < exp x` for `x ≠ 0`. -/
structure ConvexBoltzmannExpLaw (exp : F → F) extends HomomorphicBoltzmannExpLaw exp : Prop where
  tangent_ineq : ∀ x : F, x ≠ 0 → 1 + x < exp x

/-- **Theorem 28.2b (`emergent_boltzmann_law_from_hom_and_tangent`)**:
    Even `BoltzmannExpLaw.strict_mono` (`x < y → exp x < exp y`) is NOT an independent axiom once
    `exp 0 = 1`, `exp (x + y) = exp x * exp y`, and `∀ x ≠ 0, 1 + x < exp x` hold: strict
    monotonicity and `ConvexBoltzmannExpLaw` emerge purely algebraically! -/
theorem emergent_boltzmann_law_from_hom_and_tangent {exp : F → F}
    (h_zero : exp 0 = 1)
    (h_add : ∀ x y : F, exp (x + y) = exp x * exp y)
    (h_tan : ∀ x : F, x ≠ 0 → 1 + x < exp x) :
    ConvexBoltzmannExpLaw exp := by
  refine ⟨⟨⟨h_zero, ?_⟩, h_add⟩, h_tan⟩
  intro x y hxy
  have hd_pos : (0 : F) < y - x := sub_pos_of_lt hxy
  have hd_ne : y - x ≠ 0 := ne_of_gt hd_pos
  have h1_lt : (1 : F) < 1 + (y - x) := by
    have h0 := OrderedField.add_lt_add_left hd_pos 1
    rw [add_zero] at h0
    exact h0
  have h_gt1 : (1 : F) < exp (y - x) := OrderedField.lt_trans h1_lt (h_tan (y - x) hd_ne)
  have hx_pos : (0 : F) < exp x := (emergent_exp_pos_from_homomorphism h_zero h_add x).2.2.2
  have hm := mul_lt_mul_of_pos_left h_gt1 hx_pos
  have hy_split : x + (y - x) = y := by
    rw [add_comm, sub_add_cancel]
  rw [mul_one, ← h_add x (y - x), hy_split] at hm
  exact hm

/-- Exponential Boltzmann absolute temperature `T(u) = T_ref * exp u` parameterized by dimensionless
    logarithmic entropy coordinate `u = ln(T / T_ref) = (S - S_ref) / C_th`. -/
def tempBoltzmann (T_ref : F) (exp : F → F) (u : F) : F :=
  T_ref * exp u

/-- Cancellation-free discrete logarithmic-mean Boltzmann temperature over step `(u0, u1)`:
    `T_ln(u0, u1) = T(u0)` if `u1 = u0`, else `(T(u1) - T(u0)) / (u1 - u0)`. -/
def logMeanBoltzmann [DecidableEq F] (T_ref : F) (exp : F → F) (u0 u1 : F) : F :=
  if u1 = u0 then tempBoltzmann T_ref exp u0
  else (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0)

theorem lorGyr_tempBoltzmann_strict_mono {T_ref : F} {exp : F → F}
    (hexp : BoltzmannExpLaw exp) (hTref : (0 : F) < T_ref) {u0 u1 : F} (h : u0 < u1) :
    tempBoltzmann T_ref exp u0 < tempBoltzmann T_ref exp u1 := by
  unfold tempBoltzmann
  exact mul_lt_mul_of_pos_left (hexp.strict_mono u0 u1 h) hTref

theorem lorGyr_tempBoltzmann_geom_sq {T_ref : F} {exp : F → F}
    (hexp : HomomorphicBoltzmannExpLaw exp) (u0 u1 : F) :
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 =
      sq (tempBoltzmann T_ref exp ((u0 + u1) / 2)) := by
  unfold tempBoltzmann sq
  calc (T_ref * exp u0) * (T_ref * exp u1)
    _ = (T_ref * T_ref) * (exp u0 * exp u1) := mul_mul_mul_comm T_ref (exp u0) T_ref (exp u1)
    _ = (T_ref * T_ref) * exp (u0 + u1) := by rw [← hexp.exp_add u0 u1]
    _ = (T_ref * T_ref) * exp ((u0 + u1) / 2 + (u0 + u1) / 2) := by
        rw [_root_.AxiomaticCircuits.shared_844_ecg_div_mul_two_half (u0 + u1)]
    _ = (T_ref * T_ref) * (exp ((u0 + u1) / 2) * exp ((u0 + u1) / 2)) := by
        rw [hexp.exp_add]
    _ = (T_ref * exp ((u0 + u1) / 2)) * (T_ref * exp ((u0 + u1) / 2)) :=
        mul_mul_mul_comm T_ref T_ref _ _

theorem lorGyr_am_sq_sub_gm_sq (T0 T1 : F) :
    sq ((T0 + T1) / 2) - T0 * T1 = sq ((T1 - T0) / 2) := by
  apply eq_of_mul_right_cancel four_ne_zero
  have h_sq_div2_4 : ∀ x : F, sq (x / 2) * 4 = sq x := by
    intro x
    unfold sq
    have h4 : (4 : F) = 2 * 2 := by
      show 4 = ((1 : F) + 1) * (1 + 1)
      rw [mul_add, mul_one]
      rfl
    calc ((x / 2) * (x / 2)) * 4
      _ = ((x / 2) * (x / 2)) * (2 * 2) := by rw [h4]
      _ = ((x / 2) * 2) * ((x / 2) * 2) := mul_mul_mul_comm (x / 2) (x / 2) 2 2
      _ = x * x := by rw [div_mul_cancel x two_ne_zero]
  have h_lhs : (sq ((T0 + T1) / 2) - T0 * T1) * 4 = sq (T0 + T1) - (T0 * T1) * 4 := by
    rw [sub_mul, h_sq_div2_4 (T0 + T1)]
  have h_rhs : sq ((T1 - T0) / 2) * 4 = sq (T1 - T0) := h_sq_div2_4 (T1 - T0)
  have h_expand : sq (T0 + T1) - (T0 * T1) * 4 = sq (T1 - T0) := by
    unfold sq
    have h4 : (4 : F) = 2 + 2 := rfl
    have h_sum : (T0 + T1) * (T0 + T1) = (T0 * T0 + T1 * T1) + (T0 * T1) * 2 := by
      calc (T0 + T1) * (T0 + T1)
        _ = (T0 + T1) * T0 + (T0 + T1) * T1 := mul_add (T0 + T1) T0 T1
        _ = (T0 * T0 + T1 * T0) + (T0 * T1 + T1 * T1) := by rw [add_mul, add_mul]
        _ = (T0 * T0 + T0 * T1) + (T1 * T1 + T0 * T1) := by
            rw [mul_comm T1 T0, add_comm (T0 * T1) (T1 * T1)]
        _ = (T0 * T0 + T1 * T1) + (T0 * T1 + T0 * T1) := add_add_add_comm _ _ _ _
        _ = (T0 * T0 + T1 * T1) + (T0 * T1) * 2 := by rw [← _root_.AxiomaticCircuits.shared_511_p05_mul_two (T0 * T1)]
    have h_diff : (T1 - T0) * (T1 - T0) = (T0 * T0 + T1 * T1) - (T0 * T1) * 2 := by
      calc (T1 - T0) * (T1 - T0)
        _ = (T1 - T0) * T1 - (T1 - T0) * T0 := mul_sub (T1 - T0) T1 T0
        _ = (T1 * T1 - T0 * T1) - (T1 * T0 - T0 * T0) := by rw [sub_mul, sub_mul]
        _ = (T1 * T1 + -(T0 * T1)) + (-(T0 * T1) + T0 * T0) := by
            rw [mul_comm T1 T0, sub_eq_add_neg (T1 * T1) (T0 * T1),
                sub_eq_add_neg (T0 * T1) (T0 * T0),
                sub_eq_add_neg (T1 * T1 + -(T0 * T1)) _,
                neg_add, neg_neg]
        _ = (T1 * T1 + T0 * T0) + (-(T0 * T1) + -(T0 * T1)) := by
            rw [add_comm (-(T0 * T1)) (T0 * T0)]
            exact add_add_add_comm _ _ _ _
        _ = (T0 * T0 + T1 * T1) - (T0 * T1) * 2 := by
            rw [add_comm (T1 * T1) (T0 * T0), ← neg_add, ← _root_.AxiomaticCircuits.shared_511_p05_mul_two (T0 * T1),
                ← sub_eq_add_neg]
    rw [h_sum, h_diff, h4, mul_add (T0 * T1) 2 2]
    calc ((T0 * T0 + T1 * T1) + (T0 * T1) * 2) - ((T0 * T1) * 2 + (T0 * T1) * 2)
      _ = (((T0 * T0 + T1 * T1) + (T0 * T1) * 2) - (T0 * T1) * 2) - (T0 * T1) * 2 := by
          rw [sub_eq_add_neg _ ((T0 * T1) * 2 + (T0 * T1) * 2), neg_add, ← add_assoc,
              ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (T0 * T0 + T1 * T1) - (T0 * T1) * 2 := by rw [add_sub_cancel]
  exact (h_lhs.trans h_expand).trans h_rhs.symm

/-- **Theorem 28.2c (`emergent_boltzmann_third_law_positivity`)**:
    Unconditional Third-Law Absolute-Zero Barrier & Exact Midpoint Geometric-Arithmetic Structure:
    From `HomomorphicBoltzmannExpLaw exp` and `0 < T_ref` ALONE (ZERO Third-Law positivity axioms!),
    for ALL logarithmic entropy coordinates `u, u0, u1 : F`:
    1. `0 < tempBoltzmann T_ref exp u` (strict absolute-zero barrier for all finite entropy states),
    2. `0 < logMeanBoltzmann T_ref exp u0 u1` (strict positivity for all heating, cooling, or stationary steps),
    3. `logMeanBoltzmann T_ref exp u0 u1 = logMeanBoltzmann T_ref exp u1 u0` (exact time-reversal symmetry),
    4. `tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 = sq (tempBoltzmann T_ref exp ((u0 + u1) / 2))`,
    5. `tempBoltzmann T_ref exp ((u0 + u1) / 2) ≤ (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2`. -/
theorem emergent_boltzmann_third_law_positivity [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (u u0 u1 : F) :
    (0 : F) < tempBoltzmann T_ref exp u ∧
    (0 : F) < logMeanBoltzmann T_ref exp u0 u1 ∧
    logMeanBoltzmann T_ref exp u0 u1 = logMeanBoltzmann T_ref exp u1 u0 ∧
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 =
      sq (tempBoltzmann T_ref exp ((u0 + u1) / 2)) ∧
    tempBoltzmann T_ref exp ((u0 + u1) / 2) ≤
      (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
  have hT_pos : ∀ w : F, (0 : F) < tempBoltzmann T_ref exp w := by
    intro w
    unfold tempBoltzmann
    exact OrderedField.mul_pos hTref
      (emergent_exp_pos_from_homomorphism hexp.exp_zero hexp.exp_add w).2.2.2
  have hL_symm : logMeanBoltzmann T_ref exp u0 u1 = logMeanBoltzmann T_ref exp u1 u0 := by
    unfold logMeanBoltzmann
    cases (inferInstance : Decidable (u1 = u0)) with
    | isTrue heq =>
      have heq' : u0 = u1 := heq.symm
      rw [if_pos heq, if_pos heq', heq]
    | isFalse hne =>
      have hne' : u0 ≠ u1 := fun h => hne h.symm
      rw [if_neg hne, if_neg hne']
      exact lorGyr_sub_div_sub_swap hne
  have hL_pos : (0 : F) < logMeanBoltzmann T_ref exp u0 u1 := by
    unfold logMeanBoltzmann
    cases (inferInstance : Decidable (u1 = u0)) with
    | isTrue heq =>
      rw [if_pos heq]
      exact hT_pos u0
    | isFalse hne =>
      rw [if_neg hne]
      cases OrderedField.lt_trichotomy u0 u1 with
      | inl hlt =>
        have hT_lt := lorGyr_tempBoltzmann_strict_mono hexp.toBoltzmannExpLaw hTref hlt
        exact div_pos (sub_pos_of_lt hT_lt) (sub_pos_of_lt hlt)
      | inr hrest =>
        cases hrest with
        | inl heq => exact False.elim (hne heq.symm)
        | inr hgt =>
          rw [lorGyr_sub_div_sub_swap hne]
          have hT_gt := lorGyr_tempBoltzmann_strict_mono hexp.toBoltzmannExpLaw hTref hgt
          exact div_pos (sub_pos_of_lt hT_gt) (sub_pos_of_lt hgt)
  have h_geom := lorGyr_tempBoltzmann_geom_sq (T_ref := T_ref) hexp u0 u1
  have h_am_gm :
      tempBoltzmann T_ref exp ((u0 + u1) / 2) ≤
        (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
    let G := tempBoltzmann T_ref exp ((u0 + u1) / 2)
    let A := (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2
    have hG_pos : (0 : F) < G := hT_pos ((u0 + u1) / 2)
    have hA_pos : (0 : F) < A :=
      div_pos (add_pos (hT_pos u0) (hT_pos u1)) two_pos
    have hsum_pos : (0 : F) < A + G := add_pos hA_pos hG_pos
    have h_diff_sq : (A - G) * (A + G) = sq ((tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / 2) := by
      have h1 : (A - G) * (A + G) = sq A - sq G := by
        unfold sq
        calc (A - G) * (A + G)
          _ = (A - G) * A + (A - G) * G := mul_add (A - G) A G
          _ = (A * A - G * A) + (A * G - G * G) := by rw [sub_mul, sub_mul]
          _ = (A * A - A * G) + (A * G - G * G) := by rw [mul_comm G A]
          _ = A * A - G * G := sub_add_sub_cancel (A * A) (A * G) (G * G)
      rw [h1, ← h_geom]
      exact lorGyr_am_sq_sub_gm_sq _ _
    have h_prod_nn : (0 : F) ≤ (A - G) * (A + G) := by
      rw [h_diff_sq]
      exact sq_nonneg _
    apply hyst_sub_nonneg_iff.mp
    have h_quot : A - G = ((A - G) * (A + G)) / (A + G) :=
      (mul_div_cancel_right (A - G) (ne_of_gt hsum_pos)).symm
    rw [h_quot, div_eq_mul_inv]
    exact mul_nonneg h_prod_nn (le_of_lt (inv_pos hsum_pos))
  exact ⟨hT_pos u, hL_pos, hL_symm, h_geom, h_am_gm⟩

/-- **Theorem 28.2d (`emergent_logMean_strict_sandwich`)**:
    Strict Temperature Sandwich of `logMeanBoltzmann` under `ConvexBoltzmannExpLaw`:
    Whenever `u0 < u1`, `tempBoltzmann T_ref exp u0 < logMeanBoltzmann T_ref exp u0 u1` AND
    `logMeanBoltzmann T_ref exp u0 u1 < tempBoltzmann T_ref exp u1`, plus strict AM-GM inequality
    `tempBoltzmann T_ref exp ((u0 + u1) / 2) < (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2`! -/
theorem emergent_logMean_strict_sandwich [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : ConvexBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    {u0 u1 : F} (h_lt : u0 < u1) :
    tempBoltzmann T_ref exp u0 < logMeanBoltzmann T_ref exp u0 u1 ∧
    logMeanBoltzmann T_ref exp u0 u1 < tempBoltzmann T_ref exp u1 ∧
    tempBoltzmann T_ref exp ((u0 + u1) / 2) <
      (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
  have hdu_pos : (0 : F) < u1 - u0 := sub_pos_of_lt h_lt
  have hdu_ne : u1 - u0 ≠ 0 := ne_of_gt hdu_pos
  have hne : u1 ≠ u0 := ne_of_gt h_lt
  have hT0_pos : (0 : F) < tempBoltzmann T_ref exp u0 :=
    (emergent_boltzmann_third_law_positivity hexp.toHomomorphicBoltzmannExpLaw hTref u0 u0 u1).1
  have hT1_pos : (0 : F) < tempBoltzmann T_ref exp u1 :=
    (emergent_boltzmann_third_law_positivity hexp.toHomomorphicBoltzmannExpLaw hTref u1 u0 u1).1
  have h_unfold :
      logMeanBoltzmann T_ref exp u0 u1 =
        (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0) := by
    unfold logMeanBoltzmann
    rw [if_neg hne]
  have h_low : tempBoltzmann T_ref exp u0 < logMeanBoltzmann T_ref exp u0 u1 := by
    rw [h_unfold]
    apply (_root_.AxiomaticCircuits.shared_319_lt_div_iff_of_pos hdu_pos).mpr
    have h_tan_pos : 1 + (u1 - u0) < exp (u1 - u0) := hexp.tangent_ineq (u1 - u0) hdu_ne
    have hm := mul_lt_mul_of_pos_left h_tan_pos hT0_pos
    have h_prod : tempBoltzmann T_ref exp u0 * exp (u1 - u0) = tempBoltzmann T_ref exp u1 := by
      unfold tempBoltzmann
      rw [mul_assoc, ← hexp.exp_add u0 (u1 - u0), add_comm u0 (u1 - u0), sub_add_cancel]
    rw [mul_add, mul_one, h_prod] at hm
    have h1 := OrderedField.add_lt_add_left hm (-(tempBoltzmann T_ref exp u0))
    rw [← add_assoc, neg_add_cancel, zero_add,
        add_comm (-(tempBoltzmann T_ref exp u0)) (tempBoltzmann T_ref exp u1),
        ← sub_eq_add_neg] at h1
    exact h1
  have h_high : logMeanBoltzmann T_ref exp u0 u1 < tempBoltzmann T_ref exp u1 := by
    rw [h_unfold]
    apply (lorGyr_div_lt_iff_of_pos hdu_pos).mpr
    have hndu_ne : u0 - u1 ≠ 0 := by
      rw [← neg_sub u1 u0]
      exact _root_.AxiomaticCircuits.shared_71_p07_nofOsc_neg_ne_zero hdu_ne
    have h_tan_neg : 1 + (u0 - u1) < exp (u0 - u1) := hexp.tangent_ineq (u0 - u1) hndu_ne
    have hm := mul_lt_mul_of_pos_left h_tan_neg hT1_pos
    have h_prod : tempBoltzmann T_ref exp u1 * exp (u0 - u1) = tempBoltzmann T_ref exp u0 := by
      unfold tempBoltzmann
      rw [mul_assoc, ← hexp.exp_add u1 (u0 - u1), add_comm u1 (u0 - u1), sub_add_cancel]
    rw [mul_add, mul_one, h_prod, ← neg_sub u1 u0, mul_neg, ← sub_eq_add_neg] at hm
    have h1 := OrderedField.add_lt_add_left hm (tempBoltzmann T_ref exp u1 * (u1 - u0))
    rw [add_comm (tempBoltzmann T_ref exp u1 * (u1 - u0))
                 (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u1 * (u1 - u0)),
        sub_add_cancel] at h1
    have h2 := OrderedField.add_lt_add_left h1 (-(tempBoltzmann T_ref exp u0))
    rw [add_comm (-(tempBoltzmann T_ref exp u0)) (tempBoltzmann T_ref exp u1),
        ← sub_eq_add_neg,
        add_comm (tempBoltzmann T_ref exp u1 * (u1 - u0)) (tempBoltzmann T_ref exp u0),
        ← add_assoc, neg_add_cancel, zero_add] at h2
    exact h2
  have h_am_gm_strict :
      tempBoltzmann T_ref exp ((u0 + u1) / 2) <
        (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
    let G := tempBoltzmann T_ref exp ((u0 + u1) / 2)
    let A := (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2
    have hG_pos : (0 : F) < G :=
      (emergent_boltzmann_third_law_positivity hexp.toHomomorphicBoltzmannExpLaw hTref ((u0 + u1) / 2) u0 u1).1
    have hA_pos : (0 : F) < A := div_pos (add_pos hT0_pos hT1_pos) two_pos
    have hsum_pos : (0 : F) < A + G := add_pos hA_pos hG_pos
    have hT_lt := lorGyr_tempBoltzmann_strict_mono hexp.toBoltzmannExpLaw hTref h_lt
    have hhalf_pos : (0 : F) < (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / 2 :=
      div_pos (sub_pos_of_lt hT_lt) two_pos
    have h_diff_sq :
        (A - G) * (A + G) = sq ((tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / 2) := by
      have h1 : (A - G) * (A + G) = sq A - sq G := by
        unfold sq
        calc (A - G) * (A + G)
          _ = (A - G) * A + (A - G) * G := mul_add (A - G) A G
          _ = (A * A - G * A) + (A * G - G * G) := by rw [sub_mul, sub_mul]
          _ = (A * A - A * G) + (A * G - G * G) := by rw [mul_comm G A]
          _ = A * A - G * G := sub_add_sub_cancel (A * A) (A * G) (G * G)
      rw [h1, ← lorGyr_tempBoltzmann_geom_sq hexp.toHomomorphicBoltzmannExpLaw u0 u1]
      exact lorGyr_am_sq_sub_gm_sq _ _
    have h_prod_pos : (0 : F) < (A - G) * (A + G) := by
      rw [h_diff_sq]
      exact sq_pos_of_ne_zero (ne_of_gt hhalf_pos)
    have h_quot : A - G = ((A - G) * (A + G)) / (A + G) :=
      (mul_div_cancel_right (A - G) (ne_of_gt hsum_pos)).symm
    apply lt_of_sub_pos
    rw [h_quot]
    exact div_pos h_prod_pos hsum_pos
  exact ⟨h_low, h_high, h_am_gm_strict⟩

/-- **Theorem 28.2e (`emergent_logMean_minF_maxF_sandwich`)**:
    Symmetric `minF / maxF` Strict Sandwich for ANY `u0 ≠ u1` under `ConvexBoltzmannExpLaw`:
    `minF (T(u0)) (T(u1)) < logMeanBoltzmann u0 u1 < maxF (T(u0)) (T(u1))`. -/
theorem emergent_logMean_minF_maxF_sandwich [DecidableEq F]
    [DecidableRel (fun a b : F => a < b)]
    {T_ref : F} {exp : F → F} (hexp : ConvexBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    {u0 u1 : F} (hne : u0 ≠ u1) :
    minF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) <
      logMeanBoltzmann T_ref exp u0 u1 ∧
    logMeanBoltzmann T_ref exp u0 u1 <
      maxF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) := by
  cases OrderedField.lt_trichotomy u0 u1 with
  | inl hlt =>
    have hs := emergent_logMean_strict_sandwich hexp hTref hlt
    have hT_lt := lorGyr_tempBoltzmann_strict_mono hexp.toBoltzmannExpLaw hTref hlt
    have hmin :
        minF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) =
          tempBoltzmann T_ref exp u0 := by
      unfold minF
      have hnot : ¬ (tempBoltzmann T_ref exp u1 < tempBoltzmann T_ref exp u0) :=
        hyst_not_lt_iff_le.mpr (le_of_lt hT_lt)
      rw [if_neg hnot]
    have hmax :
        maxF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) =
          tempBoltzmann T_ref exp u1 := by
      unfold maxF
      rw [if_pos hT_lt]
    rw [hmin, hmax]
    exact ⟨hs.1, hs.2.1⟩
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hne heq)
    | inr hgt =>
      have hs := emergent_logMean_strict_sandwich hexp hTref hgt
      have hsymm :=
        (emergent_boltzmann_third_law_positivity hexp.toHomomorphicBoltzmannExpLaw hTref u0 u1 u0).2.2.1
      have hT_gt := lorGyr_tempBoltzmann_strict_mono hexp.toBoltzmannExpLaw hTref hgt
      have hmin :
          minF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) =
            tempBoltzmann T_ref exp u1 := by
        unfold minF
        rw [if_pos hT_gt]
      have hmax :
          maxF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) =
            tempBoltzmann T_ref exp u0 := by
        unfold maxF
        have hnot : ¬ (tempBoltzmann T_ref exp u0 < tempBoltzmann T_ref exp u1) :=
          hyst_not_lt_iff_le.mpr (le_of_lt hT_gt)
        rw [if_neg hnot]
      rw [hmin, hmax, ← hsymm]
      exact ⟨hs.1, hs.2.1⟩

/-- **Theorem 28.2f (`emergent_geometric_logarithmic_mean_inequality`)**:
    Strict Geometric-Logarithmic Mean Inequality (`G < L` and `T(u0) * T(u1) < sq L`) over ANY
    `OrderedField F` from the quadratic exponential lower bound `∀ x > 0, 1 + x + sq x / 2 < exp x`,
    proved via the exact quartic polynomial identity
    `sq (2 + 2 d + sq d) = (4 + 4 d (2 + 2 d + sq d)) + sq (sq d)`! -/
theorem emergent_geometric_logarithmic_mean_inequality [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (h_quad : ∀ x : F, (0 : F) < x → 1 + x + sq x / 2 < exp x)
    {u0 u1 : F} (hne : u0 ≠ u1) :
    tempBoltzmann T_ref exp ((u0 + u1) / 2) < logMeanBoltzmann T_ref exp u0 u1 ∧
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 <
      sq (logMeanBoltzmann T_ref exp u0 u1) := by
  have h_core :
      ∀ {a b : F}, a < b →
        tempBoltzmann T_ref exp ((a + b) / 2) < logMeanBoltzmann T_ref exp a b := by
    intro a b hab
    let d := (b - a) / 2
    have hba_pos : (0 : F) < b - a := sub_pos_of_lt hab
    have hd_pos : (0 : F) < d := div_pos hba_pos two_pos
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    let P := 1 + d + sq d / 2
    have hsqd_pos : (0 : F) < sq d / 2 := div_pos (sq_pos_of_ne_zero hd_ne) two_pos
    have hP_pos : (0 : F) < P :=
      add_pos (add_pos OrderedField.zero_lt_one hd_pos) hsqd_pos
    have hP_lt_exp : P < exp d := h_quad d hd_pos
    have hexp_inv : exp d * exp (-d) = 1 :=
      (emergent_exp_pos_from_homomorphism hexp.exp_zero hexp.exp_add d).2.1
    have hexp_nd_pos : (0 : F) < exp (-d) :=
      (emergent_exp_pos_from_homomorphism hexp.exp_zero hexp.exp_add (-d)).2.2.2
    have h_inv_lt : exp (-d) < inv P := by
      have hm := mul_lt_mul_of_pos_right hP_lt_exp (OrderedField.mul_pos (inv_pos hP_pos) hexp_nd_pos)
      have hl : P * (inv P * exp (-d)) = exp (-d) := by
        rw [← mul_assoc P (inv P) (exp (-d)), mul_inv_cancel (ne_of_gt hP_pos), one_mul]
      have hr : exp d * (inv P * exp (-d)) = inv P := by
        rw [mul_comm (inv P) (exp (-d)), ← mul_assoc (exp d) (exp (-d)) (inv P), hexp_inv, one_mul]
      rw [hl, hr] at hm
      exact hm
    have h_neg_inv : -(inv P) < -(exp (-d)) := by
      have h1 := OrderedField.add_lt_add_left h_inv_lt (-(inv P) + -(exp (-d)))
      have hl : (-(inv P) + -(exp (-d))) + exp (-d) = -(inv P) := by
        rw [add_assoc, neg_add_cancel, add_zero]
      have hr : (-(inv P) + -(exp (-d))) + inv P = -(exp (-d)) := by
        rw [add_comm (-(inv P)) (-(exp (-d))), add_assoc, neg_add_cancel, add_zero]
      rw [hl, hr] at h1
      exact h1
    have h_P_sub_lt : P - inv P < exp d - exp (-d) := by
      rw [sub_eq_add_neg P (inv P), sub_eq_add_neg (exp d) (exp (-d))]
      exact _root_.AxiomaticCircuits.shared_944_add_lt_add hP_lt_exp h_neg_inv
    have h_quartic : 4 + (4 * d) * (2 * P) < sq (2 * P) := by
      have h2P : 2 * P = (2 + 2 * d) + sq d := by
        unfold P
        calc 2 * ((1 + d) + sq d / 2)
          _ = 2 * (1 + d) + 2 * (sq d / 2) := mul_add 2 (1 + d) (sq d / 2)
          _ = (2 * 1 + 2 * d) + sq d := by
              rw [mul_add 2 1 d, mul_comm 2 (sq d / 2), div_mul_cancel (sq d) two_ne_zero]
          _ = (2 + 2 * d) + sq d := by rw [mul_one]
      have h_id : sq (2 * P) = (4 + (4 * d) * (2 * P)) + sq (sq d) := by
        rw [h2P]
        unfold sq
        let A0 := 2 + 2 * d
        let B0 := d * d
        show (A0 + B0) * (A0 + B0) = (4 + (4 * d) * (A0 + B0)) + B0 * B0
        have h22 : (2 : F) * 2 = 4 := by
          show ((1 : F) + 1) * (1 + 1) = 4
          rw [mul_add, mul_one]
          rfl
        have h_a2 : A0 * A0 = (4 + (4 * d) * 2) + 4 * B0 := by
          unfold A0 B0
          calc (2 + 2 * d) * (2 + 2 * d)
            _ = (2 + 2 * d) * 2 + (2 + 2 * d) * (2 * d) := mul_add (2 + 2 * d) 2 (2 * d)
            _ = (2 * 2 + (2 * d) * 2) + (2 * (2 * d) + (2 * d) * (2 * d)) := by
                rw [add_mul, add_mul]
            _ = (4 + (2 * 2) * d) + ((2 * 2) * d + (2 * 2) * (d * d)) := by
                rw [h22, mul_comm (2 * d) 2, ← mul_assoc 2 2 d,
                    mul_mul_mul_comm 2 d 2 d, h22]
            _ = (4 + (4 * d + 4 * d)) + 4 * (d * d) := by
                rw [h22, add_assoc 4 (4 * d) (4 * d + 4 * (d * d)),
                    ← add_assoc (4 * d) (4 * d) (4 * (d * d)),
                    ← add_assoc 4 (4 * d + 4 * d) (4 * (d * d))]
            _ = (4 + (4 * d) * 2) + 4 * (d * d) := by rw [← _root_.AxiomaticCircuits.shared_511_p05_mul_two (4 * d)]
        have h_cross : A0 * B0 + B0 * A0 = 4 * B0 + (4 * d) * B0 := by
          unfold A0 B0
          rw [mul_comm (d * d) (2 + 2 * d), ← _root_.AxiomaticCircuits.shared_485_p06_two_mul ((2 + 2 * d) * (d * d)),
              ← mul_assoc 2 (2 + 2 * d) (d * d), mul_add 2 2 (2 * d), h22,
              ← mul_assoc 2 2 d, h22, add_mul 4 (4 * d) (d * d)]
        have h8 : 4 * B0 + 4 * B0 = (4 * d) * (2 * d) := by
          unfold B0
          calc 4 * (d * d) + 4 * (d * d)
            _ = (4 + 4) * (d * d) := (add_mul 4 4 (d * d)).symm
            _ = (4 * 2) * (d * d) := by rw [← _root_.AxiomaticCircuits.shared_511_p05_mul_two 4]
            _ = (4 * d) * (2 * d) := mul_mul_mul_comm 4 2 d d
        calc (A0 + B0) * (A0 + B0)
          _ = (A0 + B0) * A0 + (A0 + B0) * B0 := mul_add (A0 + B0) A0 B0
          _ = (A0 * A0 + B0 * A0) + (A0 * B0 + B0 * B0) := by
              rw [add_mul A0 B0 A0, add_mul A0 B0 B0]
          _ = A0 * A0 + ((A0 * B0 + B0 * A0) + B0 * B0) := by
              rw [add_assoc (A0 * A0) (B0 * A0) (A0 * B0 + B0 * B0),
                  ← add_assoc (B0 * A0) (A0 * B0) (B0 * B0),
                  add_comm (B0 * A0) (A0 * B0)]
          _ = ((4 + (4 * d) * 2) + 4 * B0) + ((4 * B0 + (4 * d) * B0) + B0 * B0) := by
              rw [h_a2, h_cross]
          _ = (4 + ((4 * d) * 2 + ((4 * B0 + 4 * B0) + (4 * d) * B0))) + B0 * B0 := by
              rw [← add_assoc ((4 + (4 * d) * 2) + 4 * B0) (4 * B0 + (4 * d) * B0) (B0 * B0),
                  add_assoc (4 + (4 * d) * 2) (4 * B0) (4 * B0 + (4 * d) * B0),
                  ← add_assoc (4 * B0) (4 * B0) ((4 * d) * B0),
                  add_assoc 4 ((4 * d) * 2) _]
          _ = (4 + (4 * d) * (A0 + B0)) + B0 * B0 := by
              rw [h8, ← mul_add (4 * d) (2 * d) B0, ← mul_add (4 * d) 2 (2 * d + B0)]
              unfold A0
              rw [← add_assoc 2 (2 * d) B0]
      have h_d4_pos : (0 : F) < sq (sq d) :=
        sq_pos_of_ne_zero (ne_of_gt (sq_pos_of_ne_zero hd_ne))
      have h1 := OrderedField.add_lt_add_left h_d4_pos (4 + (4 * d) * (2 * P))
      rw [add_zero, ← h_id] at h1
      exact h1
    have h_2d_lt : 2 * d < P - inv P := by
      have h_sq4 : sq (2 * P) = 4 * sq P := by
        unfold sq
        have h22 : (2 : F) * 2 = 4 := by
          show ((1 : F) + 1) * (1 + 1) = 4
          rw [mul_add, mul_one]
          rfl
        rw [mul_mul_mul_comm 2 P 2 P, h22]
      have h_lhs4 : 4 + (4 * d) * (2 * P) = 4 * (1 + (2 * d) * P) := by
        calc 4 + (4 * d) * (2 * P)
          _ = 4 * 1 + (4 * 2) * (d * P) := by
              rw [mul_one, mul_mul_mul_comm 4 d 2 P]
          _ = 4 * 1 + 4 * (2 * (d * P)) := by rw [mul_assoc 4 2 (d * P)]
          _ = 4 * (1 + (2 * d) * P) := by
              rw [← mul_assoc 2 d P, ← mul_add 4 1 ((2 * d) * P)]
      rw [h_sq4, h_lhs4] at h_quartic
      have h_poly : 1 + (2 * d) * P < sq P := _root_.AxiomaticCircuits.shared_73_lt_of_mul_pos_left h_quartic four_pos
      have hm := mul_lt_mul_of_pos_right h_poly (inv_pos hP_pos)
      unfold sq at hm
      rw [add_mul, one_mul, mul_assoc (2 * d) P (inv P), mul_inv_cancel (ne_of_gt hP_pos),
          mul_one, mul_assoc P P (inv P), mul_inv_cancel (ne_of_gt hP_pos), mul_one] at hm
      have h1 := OrderedField.add_lt_add_left hm (-(inv P))
      rw [← add_assoc, neg_add_cancel, zero_add, add_comm (-(inv P)) P, ← sub_eq_add_neg] at h1
      exact h1
    have h_sinh : 2 * d < exp d - exp (-d) := OrderedField.lt_trans h_2d_lt h_P_sub_lt
    let G := tempBoltzmann T_ref exp ((a + b) / 2)
    have hG_pos : (0 : F) < G :=
      (emergent_boltzmann_third_law_positivity hexp hTref ((a + b) / 2) a b).1
    have hb_eq : (a + b) / 2 + d = b := by
      unfold d
      apply eq_of_mul_right_cancel two_ne_zero
      calc ((a + b) / 2 + (b - a) / 2) * 2
        _ = ((a + b) / 2) * 2 + ((b - a) / 2) * 2 := add_mul _ _ 2
        _ = (b + a) + (b + (-a)) := by
            rw [div_mul_cancel (a + b) two_ne_zero, div_mul_cancel (b - a) two_ne_zero,
                add_comm a b, sub_eq_add_neg b a]
        _ = (b + b) + (a + (-a)) := add_add_add_comm b a b (-a)
        _ = b * 2 := by rw [add_neg_cancel, add_zero, ← _root_.AxiomaticCircuits.shared_511_p05_mul_two b]
    have ha_eq : (a + b) / 2 + (-d) = a := by
      unfold d
      apply eq_of_mul_right_cancel two_ne_zero
      calc ((a + b) / 2 + -((b - a) / 2)) * 2
        _ = ((a + b) / 2) * 2 + (-((b - a) / 2)) * 2 := add_mul _ _ 2
        _ = (a + b) + (a + (-b)) := by
            rw [div_mul_cancel (a + b) two_ne_zero, neg_mul,
                div_mul_cancel (b - a) two_ne_zero, neg_sub b a, sub_eq_add_neg a b]
        _ = (a + a) + (b + (-b)) := add_add_add_comm a b a (-b)
        _ = a * 2 := by rw [add_neg_cancel, add_zero, ← _root_.AxiomaticCircuits.shared_511_p05_mul_two a]
    have hTb : tempBoltzmann T_ref exp b = G * exp d := by
      calc tempBoltzmann T_ref exp b
        _ = tempBoltzmann T_ref exp ((a + b) / 2 + d) :=
            congrArg (tempBoltzmann T_ref exp) hb_eq.symm
        _ = T_ref * (exp ((a + b) / 2) * exp d) := by
            unfold tempBoltzmann
            rw [hexp.exp_add]
        _ = G * exp d := (mul_assoc T_ref _ _).symm
    have hTa : tempBoltzmann T_ref exp a = G * exp (-d) := by
      calc tempBoltzmann T_ref exp a
        _ = tempBoltzmann T_ref exp ((a + b) / 2 + (-d)) :=
            congrArg (tempBoltzmann T_ref exp) ha_eq.symm
        _ = T_ref * (exp ((a + b) / 2) * exp (-d)) := by
            unfold tempBoltzmann
            rw [hexp.exp_add]
        _ = G * exp (-d) := (mul_assoc T_ref _ _).symm
    have h2d_eq : b - a = 2 * d := by
      unfold d
      rw [mul_comm 2 ((b - a) / 2), div_mul_cancel (b - a) two_ne_zero]
    have h2d_pos : (0 : F) < 2 * d := by
      rw [← h2d_eq]
      exact hba_pos
    have h_unfold : logMeanBoltzmann T_ref exp a b = (G * (exp d - exp (-d))) / (2 * d) := by
      unfold logMeanBoltzmann
      rw [if_neg (ne_of_gt hab), hTb, hTa, ← mul_sub G (exp d) (exp (-d)), h2d_eq]
    rw [h_unfold]
    apply (_root_.AxiomaticCircuits.shared_319_lt_div_iff_of_pos h2d_pos).mpr
    exact mul_lt_mul_of_pos_left h_sinh hG_pos
  have hGL : tempBoltzmann T_ref exp ((u0 + u1) / 2) < logMeanBoltzmann T_ref exp u0 u1 := by
    cases OrderedField.lt_trichotomy u0 u1 with
    | inl hlt => exact h_core hlt
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hne heq)
      | inr hgt =>
        have hs := (emergent_boltzmann_third_law_positivity hexp hTref u0 u0 u1).2.2.1
        rw [hs, add_comm u0 u1]
        exact h_core hgt
  have h_sq_lt :
      tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 <
        sq (logMeanBoltzmann T_ref exp u0 u1) := by
    rw [lorGyr_tempBoltzmann_geom_sq hexp u0 u1]
    unfold sq
    have hG_pos :=
      (emergent_boltzmann_third_law_positivity hexp hTref ((u0 + u1) / 2) u0 u1).1
    have hL_pos :=
      (emergent_boltzmann_third_law_positivity hexp hTref u0 u0 u1).2.1
    have h1 := mul_lt_mul_of_pos_right hGL hG_pos
    have h2 := mul_lt_mul_of_pos_left hGL hL_pos
    exact OrderedField.lt_trans h1 h2
  exact ⟨hGL, h_sq_lt⟩

/-- **Theorem 28.2g (`emergent_full_geom_log_arith_mean_hierarchy`)**:
    Complete Strict Geometric < Logarithmic < Arithmetic Mean Hierarchy (`G < L < A`) over ANY
    `OrderedField F` from the quadratic lower bound `1 + x + sq x / 2 < exp x` (`0 < x`) and
    Padé `[1/1]` upper bound `(1 - d) * exp (2 * d) < 1 + d` (`0 < d`)! -/
theorem emergent_full_geom_log_arith_mean_hierarchy [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (h_quad : ∀ x : F, (0 : F) < x → 1 + x + sq x / 2 < exp x)
    (h_pade : ∀ d : F, (0 : F) < d → (1 - d) * exp (2 * d) < 1 + d)
    {u0 u1 : F} (hne : u0 ≠ u1) :
    tempBoltzmann T_ref exp ((u0 + u1) / 2) < logMeanBoltzmann T_ref exp u0 u1 ∧
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 <
      sq (logMeanBoltzmann T_ref exp u0 u1) ∧
    logMeanBoltzmann T_ref exp u0 u1 <
      (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
  have hGL := emergent_geometric_logarithmic_mean_inequality hexp hTref h_quad hne
  have hLA_core :
      ∀ {a b : F}, a < b →
        logMeanBoltzmann T_ref exp a b <
          (tempBoltzmann T_ref exp a + tempBoltzmann T_ref exp b) / 2 := by
    intro a b hab
    let d := (b - a) / 2
    have hba_pos : (0 : F) < b - a := sub_pos_of_lt hab
    have hd_pos : (0 : F) < d := div_pos hba_pos two_pos
    have h2d_eq : 2 * d = b - a := by
      unfold d
      rw [mul_comm 2 ((b - a) / 2), div_mul_cancel (b - a) two_ne_zero]
    have h2d_pos : (0 : F) < 2 * d := by
      rw [h2d_eq]
      exact hba_pos
    have hb_eq : a + 2 * d = b := by
      rw [h2d_eq, add_comm, sub_add_cancel]
    let Ta := tempBoltzmann T_ref exp a
    have hTa_pos : (0 : F) < Ta :=
      (emergent_boltzmann_third_law_positivity hexp hTref a a b).1
    have hTb : tempBoltzmann T_ref exp b = Ta * exp (2 * d) := by
      calc tempBoltzmann T_ref exp b
        _ = tempBoltzmann T_ref exp (a + 2 * d) :=
            congrArg (tempBoltzmann T_ref exp) hb_eq.symm
        _ = T_ref * (exp a * exp (2 * d)) := by
            unfold tempBoltzmann
            rw [hexp.exp_add]
        _ = Ta * exp (2 * d) := (mul_assoc T_ref _ _).symm
    have hL_eq : logMeanBoltzmann T_ref exp a b = (Ta * (exp (2 * d) - 1)) / (2 * d) := by
      unfold logMeanBoltzmann
      rw [if_neg (ne_of_gt hab), hTb, ← h2d_eq]
      have h_num : Ta * exp (2 * d) - tempBoltzmann T_ref exp a = Ta * (exp (2 * d) - 1) := by
        show Ta * exp (2 * d) - Ta = Ta * (exp (2 * d) - 1)
        rw [mul_sub, mul_one]
      rw [h_num]
    have hA_eq :
        (tempBoltzmann T_ref exp a + tempBoltzmann T_ref exp b) / 2 =
          (Ta * (1 + exp (2 * d))) / 2 := by
      rw [hTb]
      show (Ta + Ta * exp (2 * d)) / 2 = (Ta * (1 + exp (2 * d))) / 2
      rw [mul_add, mul_one]
    have h_exp_lt : exp (2 * d) - 1 < (1 + exp (2 * d)) * d := by
      have hp := h_pade d hd_pos
      rw [sub_mul, one_mul] at hp
      have h1 := OrderedField.add_lt_add_left hp (d * exp (2 * d))
      rw [add_comm (d * exp (2 * d)) (exp (2 * d) - d * exp (2 * d)), sub_add_cancel] at h1
      have h_rhs : d * exp (2 * d) + (1 + d) = 1 + (1 + exp (2 * d)) * d := by
        calc d * exp (2 * d) + (1 + d)
          _ = 1 + (d + d * exp (2 * d)) := by
              rw [add_comm (d * exp (2 * d)) (1 + d), add_assoc 1 d (d * exp (2 * d))]
          _ = 1 + (1 + exp (2 * d)) * d := by
              rw [add_mul 1 (exp (2 * d)) d, one_mul, mul_comm (exp (2 * d)) d]
      rw [h_rhs] at h1
      have h2 := OrderedField.add_lt_add_left h1 (-1)
      rw [← add_assoc (-1) 1 _, neg_add_cancel, zero_add,
          add_comm (-1) (exp (2 * d)), ← sub_eq_add_neg] at h2
      exact h2
    rw [hL_eq, hA_eq]
    apply (lorGyr_div_lt_iff_of_pos h2d_pos).mpr
    have h_rhs_cancel :
        ((Ta * (1 + exp (2 * d))) / 2) * (2 * d) = Ta * ((1 + exp (2 * d)) * d) := by
      rw [← mul_assoc ((Ta * (1 + exp (2 * d))) / 2) 2 d,
          div_mul_cancel (Ta * (1 + exp (2 * d))) two_ne_zero,
          mul_assoc]
    rw [h_rhs_cancel]
    exact mul_lt_mul_of_pos_left h_exp_lt hTa_pos
  have hLA :
      logMeanBoltzmann T_ref exp u0 u1 <
        (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
    cases OrderedField.lt_trichotomy u0 u1 with
    | inl hlt => exact hLA_core hlt
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hne heq)
      | inr hgt =>
        have hs := (emergent_boltzmann_third_law_positivity hexp hTref u0 u0 u1).2.2.1
        rw [hs, add_comm (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1)]
        exact hLA_core hgt
  exact ⟨hGL.1, hGL.2, hLA⟩

/-! ### Part 3: Exact Clausius 1854 State-Function & Cyclic Heat Inequality -/

/-- **Theorem 28.3a (`boltzmann_dSDeviceStep_exact_state_diff`)**:
    Zero-Quadrature-Error Discrete Entropy State-Function Identity:
    Evaluating `dSDeviceStep` at `tempBoltzmann` and `logMeanBoltzmann` collapses IDENTICALLY to
    the exact state-function difference `C_th * (u1 - u0)` for ALL `C_th, u0, u1 : F`! -/
theorem boltzmann_dSDeviceStep_exact_state_diff [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (C_th u0 u1 : F) :
    dSDeviceStep C_th
      (tempBoltzmann T_ref exp u0)
      (tempBoltzmann T_ref exp u1)
      (logMeanBoltzmann T_ref exp u0 u1) = C_th * (u1 - u0) := by
  unfold dSDeviceStep logMeanBoltzmann
  cases (inferInstance : Decidable (u1 = u0)) with
  | isTrue heq =>
    rw [if_pos heq, heq, sub_self, mul_zero, div_eq_mul_inv, zero_mul, sub_self, mul_zero]
  | isFalse hne =>
    rw [if_neg hne]
    have hL_pos :
        (0 : F) < (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0) := by
      have hp := (emergent_boltzmann_third_law_positivity hexp hTref u0 u0 u1).2.1
      unfold logMeanBoltzmann at hp
      rw [if_neg hne] at hp
      exact hp
    have hdu_ne : u1 - u0 ≠ 0 := shared_lorGyr_sub_ne_zero_of_ne hne
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt hL_pos)).mpr
    calc ((tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0)) *
           (C_th * (u1 - u0))
      _ = C_th *
            (((tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0)) *
              (u1 - u0)) := by
          rw [mul_comm _ (C_th * (u1 - u0)), mul_assoc C_th (u1 - u0) _,
              mul_comm (u1 - u0) _]
      _ = C_th * (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) := by
          rw [div_mul_cancel _ hdu_ne]

/-- **Theorem 28.3b (`boltzmann_trajectory_entropy_state_function`)**:
    Path-Independent `N`-Step Entropy State Function:
    Across ANY `N`-step thermal trajectory `u : Nat → F`, cumulative discrete device entropy
    depends ONLY on the initial and final states: `∑_{k < N} dSDeviceStep_k = C_th * (u N - u 0)`. -/
theorem boltzmann_trajectory_entropy_state_function [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (C_th : F) (N : Nat) (u : Nat → F) :
    finSum N (fun k =>
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1)))) =
      C_th * (u N - u 0) := by
  calc finSum N (fun k =>
        dSDeviceStep C_th
          (tempBoltzmann T_ref exp (u k.val))
          (tempBoltzmann T_ref exp (u (k.val + 1)))
          (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))))
    _ = finSum N (fun k => C_th * (u (k.val + 1) - u k.val)) :=
        finSum_congr (fun k =>
          boltzmann_dSDeviceStep_exact_state_diff hexp hTref C_th (u k.val) (u (k.val + 1)))
    _ = C_th * finSum N (fun k => u (k.val + 1) - u k.val) := (mul_finSum N C_th _).symm
    _ = C_th * (u N - u 0) := by rw [_root_.AxiomaticCircuits.shared_364_finSum_telescope_sub N u]

theorem lorGyr_step_clausius_decomp
    {C_th T0 T1 T_ln T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - qSinkStep dt G_th T_ln T_amb)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    dSDeviceStep C_th T0 T1 T_ln + qSinkStep dt G_th T_ln T_amb / T_amb =
      Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
  unfold dSDeviceStep qSinkStep
  have hTln_ne : T_ln ≠ 0 := ne_of_gt hTln
  have hTamb_ne : T_amb ≠ 0 := ne_of_gt hTamb
  have hProd_ne : T_ln * T_amb ≠ 0 := mul_ne_zero hTln_ne hTamb_ne
  apply eq_of_mul_right_cancel hProd_ne
  let Q_s := dt * (G_th * (T_ln - T_amb))
  have h_evol' : C_th * (T1 - T0) = Q_diss - Q_s := h_evol
  have h_sub_rearrange : ∀ a b c : F, (a - b) + c = a + (c - b) := by
    intro a b c
    rw [sub_eq_add_neg a b, add_assoc a (-b) c, add_comm (-b) c, ← sub_eq_add_neg c b]
  have h_qs_sq : Q_s * (T_ln - T_amb) = dt * G_th * sq (T_ln - T_amb) := by
    unfold sq Q_s
    rw [← mul_assoc dt G_th (T_ln - T_amb),
        mul_assoc (dt * G_th) (T_ln - T_amb) (T_ln - T_amb)]
  have h_lhs :
      ((C_th * (T1 - T0)) / T_ln + Q_s / T_amb) * (T_ln * T_amb) =
        Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by
    calc ((C_th * (T1 - T0)) / T_ln + Q_s / T_amb) * (T_ln * T_amb)
      _ = ((Q_diss - Q_s) / T_ln) * (T_ln * T_amb) + (Q_s / T_amb) * (T_ln * T_amb) := by
          rw [h_evol', add_mul]
      _ = (((Q_diss - Q_s) / T_ln) * T_ln) * T_amb + ((Q_s / T_amb) * T_amb) * T_ln := by
          rw [← mul_assoc ((Q_diss - Q_s) / T_ln) T_ln T_amb,
              mul_comm T_ln T_amb,
              ← mul_assoc (Q_s / T_amb) T_amb T_ln]
      _ = (Q_diss - Q_s) * T_amb + Q_s * T_ln := by
          rw [div_mul_cancel _ hTln_ne, div_mul_cancel _ hTamb_ne]
      _ = (Q_diss * T_amb - Q_s * T_amb) + Q_s * T_ln := by rw [sub_mul]
      _ = Q_diss * T_amb + Q_s * (T_ln - T_amb) := by
          rw [h_sub_rearrange, ← mul_sub]
      _ = Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by rw [h_qs_sq]
  have h_rhs :
      (Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)) * (T_ln * T_amb) =
        Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by
    calc (Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)) * (T_ln * T_amb)
      _ = ((Q_diss / T_ln) * T_ln) * T_amb +
          ((dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)) * (T_ln * T_amb) := by
          rw [add_mul, ← mul_assoc (Q_diss / T_ln) T_ln T_amb]
      _ = Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by
          rw [div_mul_cancel _ hTln_ne, div_mul_cancel _ hProd_ne]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 28.3c (`emergent_clausius_1854_multi_reservoir_cycle`)**:
    General Multi-Reservoir Clausius 1854 Cyclic Theorem (Time-Varying Bath Temperatures `T_amb k > 0`):
    Over ANY `N`-step closed thermal cycle (`u N = u 0`), exchanging heat
    `Q_in_from_amb k = - qSinkStep (dt k) (G_th k) (T_ln k) (T_amb k)` with external reservoirs at
    arbitrary positive temperatures `T_amb k > 0`, cumulative device entropy vanishes identically,
    `∑_k Q_in_from_amb k / T_amb k ≤ 0`, and strict inequality `< 0` holds whenever any step `k0`
    has active electrical dissipation or non-isothermal reservoir heat conduction! -/
theorem emergent_clausius_1854_multi_reservoir_cycle [DecidableEq F]
    {T_ref C_th : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (N : Nat) (u : Nat → F) (h_cycle : u N = u 0)
    (dt G_th T_amb Q_diss Q_in_from_amb : Fin N → F)
    (hdt : ∀ k : Fin N, (0 : F) ≤ dt k)
    (hG : ∀ k : Fin N, (0 : F) ≤ G_th k)
    (hTamb : ∀ k : Fin N, (0 : F) < T_amb k)
    (hQ : ∀ k : Fin N, (0 : F) ≤ Q_diss k)
    (h_evol : ∀ k : Fin N,
      C_th * (tempBoltzmann T_ref exp (u (k.val + 1)) - tempBoltzmann T_ref exp (u k.val)) =
        Q_diss k -
          qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) (T_amb k))
    (hQ_in : ∀ k : Fin N,
      Q_in_from_amb k =
        -(qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) (T_amb k))) :
    let T_ln := fun k : Fin N => logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))
    let sigma_gen := fun k : Fin N =>
      Q_diss k / T_ln k +
        (dt k * G_th k * sq (T_ln k - T_amb k)) / (T_ln k * T_amb k)
    finSum N (fun k =>
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (T_ln k)) = 0 ∧
    finSum N (fun k => Q_in_from_amb k / T_amb k) = -(finSum N sigma_gen) ∧
    finSum N (fun k => Q_in_from_amb k / T_amb k) ≤ 0 ∧
    (∀ k0 : Fin N,
      ((0 : F) < Q_diss k0 ∨ ((0 : F) < dt k0 ∧ (0 : F) < G_th k0 ∧ T_ln k0 ≠ T_amb k0)) →
      finSum N (fun k => Q_in_from_amb k / T_amb k) < 0) := by
  let T_ln := fun k : Fin N => logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))
  let sigma_gen := fun k : Fin N =>
    Q_diss k / T_ln k +
      (dt k * G_th k * sq (T_ln k - T_amb k)) / (T_ln k * T_amb k)
  have hTln_pos : ∀ k : Fin N, (0 : F) < T_ln k :=
    fun k => (emergent_boltzmann_third_law_positivity hexp hTref 0 (u k.val) (u (k.val + 1))).2.1
  have h_dS_zero :
      finSum N (fun k =>
        dSDeviceStep C_th
          (tempBoltzmann T_ref exp (u k.val))
          (tempBoltzmann T_ref exp (u (k.val + 1)))
          (T_ln k)) = 0 := by
    rw [boltzmann_trajectory_entropy_state_function hexp hTref C_th N u, h_cycle, sub_self, mul_zero]
  have h_step_id : ∀ k : Fin N,
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (T_ln k) - (Q_in_from_amb k / T_amb k) = sigma_gen k := by
    intro k
    rw [hQ_in k, _root_.AxiomaticCircuits.ord_neg_div, sub_eq_add_neg, neg_neg]
    exact lorGyr_step_clausius_decomp (h_evol k) (hTln_pos k) (hTamb k)
  have h_sum_id : finSum N (fun k => Q_in_from_amb k / T_amb k) = -(finSum N sigma_gen) := by
    have h1 :
        finSum N sigma_gen =
          finSum N (fun k =>
            dSDeviceStep C_th
              (tempBoltzmann T_ref exp (u k.val))
              (tempBoltzmann T_ref exp (u (k.val + 1)))
              (T_ln k)) -
            finSum N (fun k => Q_in_from_amb k / T_amb k) := by
      rw [← finSum_sub N]
      exact finSum_congr (fun k => (h_step_id k).symm)
    rw [h_dS_zero, sub_eq_add_neg, zero_add] at h1
    have h2 : -(finSum N sigma_gen) = -(-(finSum N (fun k => Q_in_from_amb k / T_amb k))) :=
      congrArg Neg.neg h1
    rw [neg_neg] at h2
    exact h2.symm
  have h_sigma_nn : ∀ k : Fin N, (0 : F) ≤ sigma_gen k := by
    intro k
    have h1 : (0 : F) ≤ Q_diss k / T_ln k := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (hQ k) (le_of_lt (inv_pos (hTln_pos k)))
    have h2 : (0 : F) ≤ (dt k * G_th k * sq (T_ln k - T_amb k)) / (T_ln k * T_amb k) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (hdt k) (hG k)) (sq_nonneg _))
        (le_of_lt (inv_pos (OrderedField.mul_pos (hTln_pos k) (hTamb k))))
    exact add_nonneg h1 h2
  have h_clausius_le : finSum N (fun k => Q_in_from_amb k / T_amb k) ≤ 0 := by
    apply nonpos_of_neg_nonneg
    rw [h_sum_id, neg_neg]
    exact finSum_nonneg N sigma_gen h_sigma_nn
  have h_strict :
      ∀ k0 : Fin N,
        ((0 : F) < Q_diss k0 ∨ ((0 : F) < dt k0 ∧ (0 : F) < G_th k0 ∧ T_ln k0 ≠ T_amb k0)) →
        finSum N (fun k => Q_in_from_amb k / T_amb k) < 0 := by
    intro k0 hact
    have h_pos_k0 : (0 : F) < sigma_gen k0 := by
      have h1 : (0 : F) ≤ Q_diss k0 / T_ln k0 := by
        rw [div_eq_mul_inv]
        exact mul_nonneg (hQ k0) (le_of_lt (inv_pos (hTln_pos k0)))
      have h2 : (0 : F) ≤ (dt k0 * G_th k0 * sq (T_ln k0 - T_amb k0)) / (T_ln k0 * T_amb k0) := by
        rw [div_eq_mul_inv]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (hdt k0) (hG k0)) (sq_nonneg _))
          (le_of_lt (inv_pos (OrderedField.mul_pos (hTln_pos k0) (hTamb k0))))
      cases hact with
      | inl hQp =>
        exact add_pos_of_pos_of_nonneg (div_pos hQp (hTln_pos k0)) h2
      | inr hFp =>
        have h_num : (0 : F) < dt k0 * G_th k0 * sq (T_ln k0 - T_amb k0) :=
          OrderedField.mul_pos (OrderedField.mul_pos hFp.1 hFp.2.1)
            (sq_pos_of_ne_zero (shared_lorGyr_sub_ne_zero_of_ne hFp.2.2))
        exact add_pos_of_nonneg_of_pos h1
          (div_pos h_num (OrderedField.mul_pos (hTln_pos k0) (hTamb k0)))
    have h_sum_pos : (0 : F) < finSum N sigma_gen :=
      finSum_pos_of_pos_at N sigma_gen h_sigma_nn k0 h_pos_k0
    rw [h_sum_id]
    have h1 := OrderedField.add_lt_add_left h_sum_pos (-(finSum N sigma_gen))
    rw [add_zero, neg_add_cancel] at h1
    exact h1
  exact ⟨h_dS_zero, h_sum_id, h_clausius_le, h_strict⟩

/-- **Theorem 28.3d (`emergent_clausius_1854_cyclic_state_function_theorem`)**:
    Exact Clausius 1854 Cyclic State-Function & Cyclic Heat Inequality (`∮ dS_device = 0` and
    `∑_k Q_in_from_amb k / T_amb ≤ 0`):
    1. Step device entropy equals `C_th * (u1 - u0)` identically with zero quadrature error,
    2. Over ANY `N`-step closed thermal cycle (`u N = u 0`), cumulative device entropy vanishes (`= 0`),
    3. Clausius's 1854 cyclic heat integral satisfies `finSum N (fun k => Q_in_from_amb k / T_amb) ≤ 0`
       (and `< 0` whenever any step is strictly irreversible)! -/
theorem emergent_clausius_1854_cyclic_state_function_theorem [DecidableEq F]
    {T_ref C_th T_amb : F} {exp : F → F}
    (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref) (hTamb : (0 : F) < T_amb)
    (N : Nat) (u : Nat → F) (h_cycle : u N = u 0)
    (dt G_th Q_diss Q_in_from_amb : Fin N → F)
    (hdt : ∀ k : Fin N, (0 : F) ≤ dt k)
    (hG : ∀ k : Fin N, (0 : F) ≤ G_th k)
    (hQ : ∀ k : Fin N, (0 : F) ≤ Q_diss k)
    (h_evol : ∀ k : Fin N,
      C_th * (tempBoltzmann T_ref exp (u (k.val + 1)) - tempBoltzmann T_ref exp (u k.val)) =
        Q_diss k -
          qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) T_amb)
    (hQ_in : ∀ k : Fin N,
      Q_in_from_amb k =
        -(qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) T_amb)) :
    (∀ u0 u1 : F,
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp u0)
        (tempBoltzmann T_ref exp u1)
        (logMeanBoltzmann T_ref exp u0 u1) = C_th * (u1 - u0)) ∧
    finSum N (fun k =>
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1)))) = 0 ∧
    finSum N (fun k => Q_in_from_amb k / T_amb) ≤ 0 ∧
    (∀ k0 : Fin N,
      ((0 : F) < Q_diss k0 ∨
        ((0 : F) < dt k0 ∧ (0 : F) < G_th k0 ∧
          logMeanBoltzmann T_ref exp (u k0.val) (u (k0.val + 1)) ≠ T_amb)) →
      finSum N (fun k => Q_in_from_amb k / T_amb) < 0) := by
  have hm :=
    emergent_clausius_1854_multi_reservoir_cycle hexp hTref N u h_cycle
      dt G_th (fun _ => T_amb) Q_diss Q_in_from_amb
      hdt hG (fun _ => hTamb) hQ h_evol hQ_in
  exact ⟨boltzmann_dSDeviceStep_exact_state_diff hexp hTref C_th, hm.1, hm.2.2.1, hm.2.2.2⟩

/-! ### Part 4: Arbitrary-Graph Inter-Node Fourier Clausius Second Law via Discrete Green-Gauss -/

theorem lorGyr_inv_potential_edge_entropy {Ts Td dt Ge : F}
    (hTs : Ts ≠ 0) (hTd : Td ≠ 0) :
    ((-(1 / Ts)) - (-(1 / Td))) * (dt * (Ge * (Ts - Td))) =
      (dt * Ge * sq (Ts - Td)) / (Ts * Td) := by
  have hProd : Ts * Td ≠ 0 := mul_ne_zero hTs hTd
  apply (eq_div_iff_mul_eq hProd).mpr
  have h_inv_diff : ((Ts * Td) * ((-(1 / Ts)) - (-(1 / Td)))) = Ts - Td := by
    have h1 : (-(1 / Ts)) - (-(1 / Td)) = inv Td - inv Ts := by
      rw [div_eq_mul_inv 1 Ts, div_eq_mul_inv 1 Td, one_mul, one_mul,
          sub_eq_add_neg (-(inv Ts)) (-(inv Td)), neg_neg, add_comm, ← sub_eq_add_neg]
    rw [h1, mul_sub, mul_assoc Ts Td (inv Td), mul_inv_cancel hTd, mul_one,
        mul_comm Ts Td, mul_assoc Td Ts (inv Ts), mul_inv_cancel hTs, mul_one]
  calc (Ts * Td) * (((-(1 / Ts)) - (-(1 / Td))) * (dt * (Ge * (Ts - Td))))
    _ = ((Ts * Td) * ((-(1 / Ts)) - (-(1 / Td)))) * (dt * (Ge * (Ts - Td))) :=
        (mul_assoc (Ts * Td) _ _).symm
    _ = (Ts - Td) * (dt * (Ge * (Ts - Td))) := by rw [h_inv_diff]
    _ = dt * Ge * sq (Ts - Td) := by
        unfold sq
        rw [mul_comm (Ts - Td) (dt * (Ge * (Ts - Td))),
            ← mul_assoc dt Ge (Ts - Td),
            mul_assoc (dt * Ge) (Ts - Td) (Ts - Td)]

/-- **Theorem 28.4 (`emergent_thermal_graph_fourier_clausius_second_law`)**:
    Arbitrary-Graph Multi-Body Inter-Node Fourier Clausius Second Law (ZERO Second-Law axioms!):
    On ANY directed graph `G_th : CircuitGraph V_th E_th` with node temperatures `∀ v, 0 < T_ln v`,
    edge thermal conductances `∀ e, 0 ≤ G_edge e`, `0 ≤ dt`, Fourier edge heat fluxes
    `q_edge e = dt * (G_edge e * coboundary G_th T_ln e)`, and node calorimetry
    `dU_th v = Q_diss v - divergence G_th q_edge v`:
    1. **First-Law Graph Conservation**: `finSum V_th dU_th = finSum V_th Q_diss`,
    2. **Exact Graph Clausius Identity** (via `discrete_green_gauss` on `phi_inv v := -(1 / T_ln v)`):
       `∑_v dU_th v / T_ln v = ∑_v Q_diss v / T_ln v + ∑_e (dt * G_edge e * (T_src - T_dst)^2) / (T_src * T_dst)`,
    3. **Non-Negativity**: inter-node Fourier entropy production is `≥ 0` unconditionally, and total
       graph entropy change `0 ≤ ∑_v dU_th v / T_ln v` whenever `∀ v, 0 ≤ Q_diss v`,
    4. **Strict Irreversibility**: strictly positive (`0 < ...`) whenever ANY edge `e0` connects
       distinct node temperatures with `0 < dt` and `0 < G_edge e0`! -/
theorem emergent_thermal_graph_fourier_clausius_second_law
    {V_th E_th : Nat}
    (G_th : CircuitGraph V_th E_th)
    (T_ln Q_diss dU_th : Fin V_th → F)
    (G_edge q_edge : Fin E_th → F)
    (dt : F)
    (hT : ∀ v : Fin V_th, (0 : F) < T_ln v)
    (hG : ∀ e : Fin E_th, (0 : F) ≤ G_edge e)
    (hdt : (0 : F) ≤ dt)
    (hq : ∀ e : Fin E_th, q_edge e = dt * (G_edge e * coboundary G_th T_ln e))
    (hdU : ∀ v : Fin V_th, dU_th v = Q_diss v - divergence G_th q_edge v) :
    let edge_entropy := fun e : Fin E_th =>
      (dt * G_edge e * sq (coboundary G_th T_ln e)) /
        (T_ln (G_th.src e) * T_ln (G_th.dst e))
    finSum V_th dU_th = finSum V_th Q_diss ∧
    finSum V_th (fun v => dU_th v / T_ln v) =
      finSum V_th (fun v => Q_diss v / T_ln v) + finSum E_th edge_entropy ∧
    (0 : F) ≤ finSum E_th edge_entropy ∧
    ((∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
      (0 : F) ≤ finSum V_th (fun v => dU_th v / T_ln v)) ∧
    (∀ e0 : Fin E_th,
      (0 : F) < dt → (0 : F) < G_edge e0 →
      T_ln (G_th.src e0) ≠ T_ln (G_th.dst e0) →
      (0 : F) < finSum E_th edge_entropy ∧
      ((∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
        (0 : F) < finSum V_th (fun v => dU_th v / T_ln v))) := by
  let edge_entropy := fun e : Fin E_th =>
    (dt * G_edge e * sq (coboundary G_th T_ln e)) /
      (T_ln (G_th.src e) * T_ln (G_th.dst e))
  let phi_inv : Fin V_th → F := fun v => -(1 / T_ln v)
  have h_first_law : finSum V_th dU_th = finSum V_th Q_diss := by
    calc finSum V_th dU_th
      _ = finSum V_th (fun v => Q_diss v - divergence G_th q_edge v) := finSum_congr hdU
      _ = finSum V_th Q_diss - finSum V_th (divergence G_th q_edge) := finSum_sub V_th _ _
      _ = finSum V_th Q_diss := by rw [finSum_divergence_zero G_th q_edge, sub_zero]
  have h_node_split :
      ∀ v : Fin V_th,
        dU_th v / T_ln v = Q_diss v / T_ln v + phi_inv v * divergence G_th q_edge v := by
    intro v
    unfold phi_inv
    rw [hdU v, _root_.AxiomaticCircuits.shared_565_p09_sub_div, sub_eq_add_neg, div_eq_mul_inv (divergence G_th q_edge v) (T_ln v),
        div_eq_mul_inv 1 (T_ln v), one_mul, neg_mul, mul_comm (inv (T_ln v)) _]
  have h_clausius_id :
      finSum V_th (fun v => dU_th v / T_ln v) =
        finSum V_th (fun v => Q_diss v / T_ln v) + finSum E_th edge_entropy := by
    calc finSum V_th (fun v => dU_th v / T_ln v)
      _ = finSum V_th (fun v => Q_diss v / T_ln v + phi_inv v * divergence G_th q_edge v) :=
          finSum_congr h_node_split
      _ = finSum V_th (fun v => Q_diss v / T_ln v) + dot phi_inv (divergence G_th q_edge) :=
          finSum_add V_th _ _
      _ = finSum V_th (fun v => Q_diss v / T_ln v) + dot (coboundary G_th phi_inv) q_edge := by
          rw [← discrete_green_gauss G_th phi_inv q_edge]
      _ = finSum V_th (fun v => Q_diss v / T_ln v) + finSum E_th edge_entropy := by
          have h_edge_eq : dot (coboundary G_th phi_inv) q_edge = finSum E_th edge_entropy := by
            unfold dot coboundary phi_inv edge_entropy
            apply finSum_congr
            intro e
            rw [hq e]
            exact lorGyr_inv_potential_edge_entropy
              (ne_of_gt (hT (G_th.src e))) (ne_of_gt (hT (G_th.dst e)))
          rw [h_edge_eq]
  have h_edge_nn : ∀ e : Fin E_th, (0 : F) ≤ edge_entropy e := by
    intro e
    unfold edge_entropy
    rw [div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hdt (hG e)) (sq_nonneg _))
      (le_of_lt (inv_pos (OrderedField.mul_pos (hT (G_th.src e)) (hT (G_th.dst e)))))
  have h_fourier_nn : (0 : F) ≤ finSum E_th edge_entropy :=
    finSum_nonneg E_th edge_entropy h_edge_nn
  have h_qdiss_nn :
      (∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
        (0 : F) ≤ finSum V_th (fun v => Q_diss v / T_ln v) := by
    intro hQ
    apply finSum_nonneg V_th
    intro v
    rw [div_eq_mul_inv]
    exact mul_nonneg (hQ v) (le_of_lt (inv_pos (hT v)))
  have h_tot_nn :
      (∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
        (0 : F) ≤ finSum V_th (fun v => dU_th v / T_ln v) := by
    intro hQ
    rw [h_clausius_id]
    exact add_nonneg (h_qdiss_nn hQ) h_fourier_nn
  have h_strict :
      ∀ e0 : Fin E_th,
        (0 : F) < dt → (0 : F) < G_edge e0 →
        T_ln (G_th.src e0) ≠ T_ln (G_th.dst e0) →
        (0 : F) < finSum E_th edge_entropy ∧
        ((∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
          (0 : F) < finSum V_th (fun v => dU_th v / T_ln v)) := by
    intro e0 hdt_pos hGe0 hT_ne
    have h_e0_pos : (0 : F) < edge_entropy e0 := by
      unfold edge_entropy coboundary
      have h_num : (0 : F) < dt * G_edge e0 * sq (T_ln (G_th.src e0) - T_ln (G_th.dst e0)) :=
        OrderedField.mul_pos (OrderedField.mul_pos hdt_pos hGe0)
          (sq_pos_of_ne_zero (shared_lorGyr_sub_ne_zero_of_ne hT_ne))
      exact div_pos h_num (OrderedField.mul_pos (hT (G_th.src e0)) (hT (G_th.dst e0)))
    have h_sum_pos : (0 : F) < finSum E_th edge_entropy :=
      finSum_pos_of_pos_at E_th edge_entropy h_edge_nn e0 h_e0_pos
    refine ⟨h_sum_pos, ?_⟩
    intro hQ
    rw [h_clausius_id]
    exact add_pos_of_nonneg_of_pos (h_qdiss_nn hQ) h_sum_pos
  exact ⟨h_first_law, h_clausius_id, h_fourier_nn, h_tot_nn, h_strict⟩

/-- **Theorem 28.5 (`emergent_isolated_boltzmann_graph_arrow_of_time`)**:
    Unified Multi-Body Boltzmann-Graph Conservation, Exact Entropy Growth, & No-Recurrence Arrow of Time:
    On ANY isolated passive multi-body thermal graph (`Q_diss = 0`) whose nodes evolve in Boltzmann
    logarithmic-entropy coordinates `u : Nat → Fin V_th → F` via `logMeanBoltzmann`:
    1. Every node temperature and step logarithmic-mean temperature is strictly above absolute zero
       automatically (zero positivity hypotheses on `T`!),
    2. Total calorimetric internal energy `∑_v C_th v * T(u N v) = ∑_v C_th v * T(u 0 v)` is
       EXACTLY conserved across `N` steps,
    3. Exact Boltzmann graph entropy `S_graph(u) = ∑_v C_th v * u v` satisfies
       `S_graph(u 0) ≤ S_graph(u N)` with ZERO quadrature error, and
    4. **No-Poincaré-Recurrence / Arrow of Time**: if ANY step `k0` and ANY edge `e0` conducts heat
       across distinct effective node temperatures (`0 < dt k0`, `0 < G_edge k0 e0`,
       `T_ln k0 (src e0) ≠ T_ln k0 (dst e0)`), then `S_graph(u 0) < S_graph(u N)` and therefore
       the network can NEVER return to its initial state (`u N ≠ u 0`)! -/
theorem emergent_isolated_boltzmann_graph_arrow_of_time [DecidableEq F]
    {V_th E_th : Nat}
    (G_th : CircuitGraph V_th E_th)
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (C_th : Fin V_th → F)
    (N : Nat) (u : Nat → Fin V_th → F)
    (dt : Fin N → F)
    (G_edge q_edge : Fin N → Fin E_th → F)
    (hdt : ∀ k : Fin N, (0 : F) ≤ dt k)
    (hG : ∀ (k : Fin N) (e : Fin E_th), (0 : F) ≤ G_edge k e)
    (hq : ∀ (k : Fin N) (e : Fin E_th),
      q_edge k e =
        dt k * (G_edge k e *
          coboundary G_th
            (fun v => logMeanBoltzmann T_ref exp (u k.val v) (u (k.val + 1) v)) e))
    (h_evol : ∀ (k : Fin N) (v : Fin V_th),
      C_th v * (tempBoltzmann T_ref exp (u (k.val + 1) v) -
                tempBoltzmann T_ref exp (u k.val v)) =
        -(divergence G_th (q_edge k) v)) :
    let T_node := fun (m : Nat) (v : Fin V_th) => tempBoltzmann T_ref exp (u m v)
    let T_ln := fun (k : Fin N) (v : Fin V_th) =>
      logMeanBoltzmann T_ref exp (u k.val v) (u (k.val + 1) v)
    let S_graph := fun (m : Nat) => finSum V_th (fun v => C_th v * u m v)
    (∀ (m : Nat) (v : Fin V_th), (0 : F) < T_node m v) ∧
    (∀ (k : Fin N) (v : Fin V_th), (0 : F) < T_ln k v) ∧
    finSum V_th (fun v => C_th v * T_node N v) =
      finSum V_th (fun v => C_th v * T_node 0 v) ∧
    S_graph 0 ≤ S_graph N ∧
    (∀ (k0 : Fin N) (e0 : Fin E_th),
      (0 : F) < dt k0 → (0 : F) < G_edge k0 e0 →
      T_ln k0 (G_th.src e0) ≠ T_ln k0 (G_th.dst e0) →
      S_graph 0 < S_graph N ∧ u N ≠ u 0) := by
  let T_node := fun (m : Nat) (v : Fin V_th) => tempBoltzmann T_ref exp (u m v)
  let T_ln := fun (k : Fin N) (v : Fin V_th) =>
    logMeanBoltzmann T_ref exp (u k.val v) (u (k.val + 1) v)
  let S_graph := fun (m : Nat) => finSum V_th (fun v => C_th v * u m v)
  let dU_step := fun (k : Fin N) (v : Fin V_th) =>
    C_th v * (T_node (k.val + 1) v - T_node k.val v)
  let step_fourier_entropy := fun k : Fin N =>
    finSum E_th (fun e =>
      (dt k * G_edge k e * sq (coboundary G_th (T_ln k) e)) /
        (T_ln k (G_th.src e) * T_ln k (G_th.dst e)))
  have hT_node_pos : ∀ (m : Nat) (v : Fin V_th), (0 : F) < T_node m v :=
    fun m v => (emergent_boltzmann_third_law_positivity hexp hTref (u m v) 0 0).1
  have hT_ln_pos : ∀ (k : Fin N) (v : Fin V_th), (0 : F) < T_ln k v :=
    fun k v => (emergent_boltzmann_third_law_positivity hexp hTref 0 (u k.val v) (u (k.val + 1) v)).2.1
  have hdU_eq : ∀ (k : Fin N) (v : Fin V_th),
      dU_step k v = (0 : F) - divergence G_th (q_edge k) v := by
    intro k v
    rw [sub_eq_add_neg 0 _, zero_add]
    exact h_evol k v
  have h_energy_cons :
      finSum V_th (fun v => C_th v * T_node N v) =
        finSum V_th (fun v => C_th v * T_node 0 v) := by
    let E_graph := fun m : Nat => finSum V_th (fun v => C_th v * T_node m v)
    have h_step_E : ∀ k : Fin N, E_graph (k.val + 1) - E_graph k.val = 0 := by
      intro k
      have hg :=
        emergent_thermal_graph_fourier_clausius_second_law
          G_th (T_ln k) (fun _ => (0 : F)) (dU_step k) (G_edge k) (q_edge k) (dt k)
          (hT_ln_pos k) (hG k) (hdt k) (hq k) (hdU_eq k)
      calc E_graph (k.val + 1) - E_graph k.val
        _ = finSum V_th (fun v => C_th v * T_node (k.val + 1) v - C_th v * T_node k.val v) :=
            (finSum_sub V_th _ _).symm
        _ = finSum V_th (dU_step k) :=
            finSum_congr (fun v => (mul_sub (C_th v) _ _).symm)
        _ = finSum V_th (fun _ => (0 : F)) := hg.1
        _ = 0 := finSum_zero V_th
    have h_tel : E_graph N - E_graph 0 = 0 := by
      rw [← _root_.AxiomaticCircuits.shared_364_finSum_telescope_sub N E_graph]
      calc finSum N (fun k => E_graph (k.val + 1) - E_graph k.val)
        _ = finSum N (fun _ => (0 : F)) := finSum_congr h_step_E
        _ = 0 := finSum_zero N
    exact sub_eq_zero_iff.mp h_tel
  have h_step_S : ∀ k : Fin N, S_graph (k.val + 1) - S_graph k.val = step_fourier_entropy k := by
    intro k
    have hg :=
      emergent_thermal_graph_fourier_clausius_second_law
        G_th (T_ln k) (fun _ => (0 : F)) (dU_step k) (G_edge k) (q_edge k) (dt k)
        (hT_ln_pos k) (hG k) (hdt k) (hq k) (hdU_eq k)
    have h_q0 : finSum V_th (fun v => (0 : F) / T_ln k v) = 0 := by
      calc finSum V_th (fun v => (0 : F) / T_ln k v)
        _ = finSum V_th (fun _ => (0 : F)) :=
            finSum_congr (fun v => by rw [div_eq_mul_inv, zero_mul])
        _ = 0 := finSum_zero V_th
    calc S_graph (k.val + 1) - S_graph k.val
      _ = finSum V_th (fun v => C_th v * u (k.val + 1) v - C_th v * u k.val v) :=
          (finSum_sub V_th _ _).symm
      _ = finSum V_th (fun v => C_th v * (u (k.val + 1) v - u k.val v)) :=
          finSum_congr (fun v => (mul_sub (C_th v) _ _).symm)
      _ = finSum V_th (fun v => dU_step k v / T_ln k v) :=
          finSum_congr (fun v =>
            (boltzmann_dSDeviceStep_exact_state_diff hexp hTref (C_th v) (u k.val v) (u (k.val + 1) v)).symm)
      _ = finSum V_th (fun v => (0 : F) / T_ln k v) + step_fourier_entropy k := hg.2.1
      _ = step_fourier_entropy k := by rw [h_q0, zero_add]
  have h_S_tel : S_graph N - S_graph 0 = finSum N step_fourier_entropy := by
    rw [← _root_.AxiomaticCircuits.shared_364_finSum_telescope_sub N S_graph]
    exact finSum_congr h_step_S
  have h_step_S_nn : ∀ k : Fin N, (0 : F) ≤ step_fourier_entropy k := by
    intro k
    exact (emergent_thermal_graph_fourier_clausius_second_law
      G_th (T_ln k) (fun _ => (0 : F)) (dU_step k) (G_edge k) (q_edge k) (dt k)
      (hT_ln_pos k) (hG k) (hdt k) (hq k) (hdU_eq k)).2.2.1
  have h_S_mono : S_graph 0 ≤ S_graph N := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_S_tel]
    exact finSum_nonneg N step_fourier_entropy h_step_S_nn
  have h_arrow :
      ∀ (k0 : Fin N) (e0 : Fin E_th),
        (0 : F) < dt k0 → (0 : F) < G_edge k0 e0 →
        T_ln k0 (G_th.src e0) ≠ T_ln k0 (G_th.dst e0) →
        S_graph 0 < S_graph N ∧ u N ≠ u 0 := by
    intro k0 e0 hdt0 hGe0 hTne
    have h_pos_k0 : (0 : F) < step_fourier_entropy k0 :=
      ((emergent_thermal_graph_fourier_clausius_second_law
        G_th (T_ln k0) (fun _ => (0 : F)) (dU_step k0) (G_edge k0) (q_edge k0) (dt k0)
        (hT_ln_pos k0) (hG k0) (hdt k0) (hq k0) (hdU_eq k0)).2.2.2.2 e0 hdt0 hGe0 hTne).1
    have h_diff_pos : (0 : F) < S_graph N - S_graph 0 := by
      rw [h_S_tel]
      exact finSum_pos_of_pos_at N step_fourier_entropy h_step_S_nn k0 h_pos_k0
    have h_lt : S_graph 0 < S_graph N := lt_of_sub_pos h_diff_pos
    have h_no_rec : u N ≠ u 0 := by
      intro heq
      have hS_eq : S_graph N = S_graph 0 :=
        finSum_congr (fun v => by rw [heq])
      rw [hS_eq] at h_lt
      exact OrderedField.lt_irrefl (S_graph 0) h_lt
    exact ⟨h_lt, h_no_rec⟩
  exact ⟨hT_node_pos, hT_ln_pos, h_energy_cons, h_S_mono, h_arrow⟩

end ThirdLawAndGraphClausiusModule

/-! ## Module 29: Emergent Seebeck-Peltier Thermoelectricity, Lord Kelvin's First & Second Onsager Relations (with Constructive Clausius-Demon Necessity Proof), & Emergent Carnot Efficiency Bound -/

section ThermoelectricKelvinOnsagerCarnotModule

variable {F : Type u} [OrderedField F]

/-- Passive-convention 2-port Seebeck-Peltier thermoelectric branch terminal voltage from hot port `T_H`
    to cold port `T_C` (integrating local Onsager transport `E = -∇φ = ρ J + α_S ∇T` from `T_H` to `T_C`,
    so `φ_H - φ_C = R * i + α_S * (T_C - T_H) = R * i - α_S * (T_H - T_C)`):
    Ohmic voltage drop `R * i` minus Seebeck open-circuit electromotive force `alpha_S * (T_H - T_C)`. -/
def teVoltage (R alpha_S T_H T_C i : F) : F :=
  R * i - alpha_S * (T_H - T_C)

/-- Hot-reservoir heat extracted over time step `dt` by a Seebeck-Peltier thermoelectric branch
    (Peltier heat `Pi_H * i` plus Fourier thermal-shunt conduction `G_th * (T_H - T_C)` minus half
    of internal Joule heating `(R * i^2) / 2` returned to the hot junction). -/
def teHeatHot (dt Pi_H G_th R T_H T_C i : F) : F :=
  dt * ((Pi_H * i + G_th * (T_H - T_C)) - (R * sq i) / 2)

/-- Cold-reservoir heat rejected over time step `dt` by a Seebeck-Peltier thermoelectric branch
    (Peltier heat `Pi_C * i` plus Fourier thermal-shunt conduction `G_th * (T_H - T_C)` plus half
    of internal Joule heating `(R * i^2) / 2` rejected to the cold junction). -/
def teHeatCold (dt Pi_C G_th R T_H T_C i : F) : F :=
  dt * ((Pi_C * i + G_th * (T_H - T_C)) + (R * sq i) / 2)

/-- Total universe (hot reservoir at `T_H` + cold reservoir at `T_C`) entropy change over `dt`
    in steady-state thermoelectric operation (`ΔS_branch = 0`):
    `ΔS_univ = Q_C / T_C - Q_H / T_H`. -/
def teEntropyUniv (dt Pi_H Pi_C G_th R T_H T_C i : F) : F :=
  teHeatCold dt Pi_C G_th R T_H T_C i / T_C - teHeatHot dt Pi_H G_th R T_H T_C i / T_H

/-- Electrical work generated / delivered by the thermoelectric branch to an external load over `dt`:
    `W_gen = -(dt * (v * i))`. -/
def teWorkGen (dt R alpha_S T_H T_C i : F) : F :=
  -(dt * (teVoltage R alpha_S T_H T_C i * i))

/-- Electrical work supplied / absorbed into the thermoelectric branch in active Peltier drive over `dt`:
    `W_in = dt * (v * i) = -W_gen`. -/
def teWorkIn (dt R alpha_S T_H T_C i : F) : F :=
  dt * (teVoltage R alpha_S T_H T_C i * i)

/-- Heat absorbed from the cold reservoir at `T_C` (active Peltier refrigeration load) over `dt`:
    `Q_C_absorbed = -teHeatCold`. -/
def teHeatColdAbsorbed (dt Pi_C G_th R T_H T_C i : F) : F :=
  -(teHeatCold dt Pi_C G_th R T_H T_C i)


theorem qetm_eq_neg_iff_add_eq_zero {a b : F} : a = -b ↔ a + b = 0 := by
  constructor
  · intro h
    rw [h]
    exact neg_add_cancel b
  · intro h
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero h








theorem qetm_sub_sub_cancel_mid (a b c d : F) :
    ((a + b) - c) - ((d + b) + c) = (a - d) - (c + c) := by
  have h1 : (a + b) - (d + b) = a - d := by
    calc (a + b) - (d + b)
      _ = (a - d) + (b - b) := (sub_add_sub_comm a d b b).symm
      _ = (a - d) + 0 := by rw [sub_self]
      _ = a - d := add_zero (a - d)
  calc ((a + b) - c) - ((d + b) + c)
    _ = ((a + b) + (-c)) + (-(d + b) + (-c)) := by
        rw [sub_eq_add_neg ((a + b) - c) ((d + b) + c),
            sub_eq_add_neg (a + b) c,
            neg_add (d + b) c]
    _ = ((a + b) + (-(d + b))) + ((-c) + (-c)) :=
        add_add_add_comm (a + b) (-c) (-(d + b)) (-c)
    _ = ((a + b) - (d + b)) - (c + c) := by
        rw [← sub_eq_add_neg (a + b) (d + b), ← neg_add c c, ← sub_eq_add_neg]
    _ = (a - d) - (c + c) := by rw [h1]

theorem qetm_te_heat_diff (dt Pi_H Pi_C G_th R T_H T_C i : F) :
    teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i =
      dt * ((Pi_H - Pi_C) * i - R * sq i) := by
  unfold teHeatHot teHeatCold
  rw [← mul_sub, qetm_sub_sub_cancel_mid, _root_.AxiomaticCircuits.shared_844_ecg_div_mul_two_half, ← sub_mul]

/-- **Theorem 29.1 (`emergent_kelvin_first_relation_iff`)**:
    Emergent Lord Kelvin First Thermoelectric Relation from First-Law Energy Conservation:
    1. Exact First-Law residual identity (Fourier conductance `G_th` and half-split Joule heating
       `(R * i^2) / 2` cancel identically!):
       `(teHeatHot ... - teHeatCold ...) + dt * (teVoltage ... * i) = dt * ((Pi_H - Pi_C - alpha_S * (T_H - T_C)) * i)`.
    2. Constructive First-Law characterization: for any non-zero step `dt ≠ 0` and non-zero probe
       current `i ≠ 0`, exact First-Law energy balance
       `teHeatHot ... - teHeatCold ... = -(dt * (teVoltage ... * i))` holds IF AND ONLY IF
       Lord Kelvin's First Relation `Pi_H - Pi_C = alpha_S * (T_H - T_C)` holds! -/
theorem emergent_kelvin_first_relation_iff
    (dt Pi_H Pi_C G_th R alpha_S T_H T_C i : F) :
    (teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i) +
      dt * (teVoltage R alpha_S T_H T_C i * i) =
      dt * ((Pi_H - Pi_C - alpha_S * (T_H - T_C)) * i) ∧
    (dt ≠ 0 → i ≠ 0 →
      (teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i =
        -(dt * (teVoltage R alpha_S T_H T_C i * i)) ↔
       Pi_H - Pi_C = alpha_S * (T_H - T_C))) := by
  have h_vi : teVoltage R alpha_S T_H T_C i * i = R * sq i - (alpha_S * (T_H - T_C)) * i := by
    unfold teVoltage sq
    rw [sub_mul, mul_assoc R i i]
  have h_res :
      (teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i) +
        dt * (teVoltage R alpha_S T_H T_C i * i) =
        dt * ((Pi_H - Pi_C - alpha_S * (T_H - T_C)) * i) := by
    rw [qetm_te_heat_diff, h_vi, ← mul_add,
        sub_add_sub_cancel ((Pi_H - Pi_C) * i) (R * sq i) ((alpha_S * (T_H - T_C)) * i),
        ← sub_mul]
  refine ⟨h_res, ?_⟩
  intro hdt hi
  constructor
  · intro h_bal
    have h_sum0 :
        (teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i) +
          dt * (teVoltage R alpha_S T_H T_C i * i) = 0 :=
      qetm_eq_neg_iff_add_eq_zero.mp h_bal
    rw [h_res] at h_sum0
    have h_prod0 : (Pi_H - Pi_C - alpha_S * (T_H - T_C)) * i = 0 := by
      apply _root_.AxiomaticCircuits.shared_737_eq_of_mul_left_cancel hdt
      rw [h_sum0, mul_zero]
    have h_diff0 : Pi_H - Pi_C - alpha_S * (T_H - T_C) = 0 := by
      apply eq_of_mul_right_cancel hi
      rw [h_prod0, zero_mul]
    exact sub_eq_zero_iff.mp h_diff0
  · intro h_kelvin1
    apply qetm_eq_neg_iff_add_eq_zero.mpr
    rw [h_res, sub_eq_zero_iff.mpr h_kelvin1, zero_mul, mul_zero]

/-- Unconditional First-Law thermoelectric energy balance (`Q_H - Q_C = W_gen`) for ALL `dt` and `i`
    whenever Lord Kelvin's First Relation `Pi_H - Pi_C = alpha_S * (T_H - T_C)` holds. -/
theorem qetm_first_law_of_kelvin_first
    {Pi_H Pi_C alpha_S T_H T_C : F} (dt G_th R i : F)
    (h_k1 : Pi_H - Pi_C = alpha_S * (T_H - T_C)) :
    teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i =
      -(dt * (teVoltage R alpha_S T_H T_C i * i)) := by
  apply qetm_eq_neg_iff_add_eq_zero.mpr
  have h_res := (emergent_kelvin_first_relation_iff dt Pi_H Pi_C G_th R alpha_S T_H T_C i).1
  rw [h_res, sub_eq_zero_iff.mpr h_k1, zero_mul, mul_zero]

theorem qetm_div_left_mul_two_prod {T_C T_H : F} (X : F) (hTC : T_C ≠ 0) :
    (X / T_C) * (2 * (T_C * T_H)) = (X * 2) * T_H := by
  calc (X / T_C) * (2 * (T_C * T_H))
    _ = (X / T_C) * (T_C * (2 * T_H)) := by
        rw [← mul_assoc 2 T_C T_H, mul_comm 2 T_C, mul_assoc T_C 2 T_H]
    _ = ((X / T_C) * T_C) * (2 * T_H) := (mul_assoc (X / T_C) T_C (2 * T_H)).symm
    _ = X * (2 * T_H) := by rw [div_mul_cancel X hTC]
    _ = (X * 2) * T_H := (mul_assoc X 2 T_H).symm

theorem qetm_div_right_mul_two_prod {T_C T_H : F} (Y : F) (hTH : T_H ≠ 0) :
    (Y / T_H) * (2 * (T_C * T_H)) = (Y * 2) * T_C := by
  calc (Y / T_H) * (2 * (T_C * T_H))
    _ = (Y / T_H) * (T_H * (2 * T_C)) := by
        rw [mul_comm T_C T_H, ← mul_assoc 2 T_H T_C, mul_comm 2 T_H, mul_assoc T_H 2 T_C]
    _ = ((Y / T_H) * T_H) * (2 * T_C) := (mul_assoc (Y / T_H) T_H (2 * T_C)).symm
    _ = Y * (2 * T_C) := by rw [div_mul_cancel Y hTH]
    _ = (Y * 2) * T_C := (mul_assoc Y 2 T_C).symm

theorem qetm_add_sub_sub_rearrange (p q r s : F) :
    (p + q) - (r - s) = (p - r) + (q + s) := by
  calc (p + q) - (r - s)
    _ = (p + q) + ((-r) + s) := by
        rw [sub_eq_add_neg (p + q) (r - s), sub_eq_add_neg r s, neg_add r (-s), neg_neg]
    _ = (p + (-r)) + (q + s) := add_add_add_comm p q (-r) s
    _ = (p - r) + (q + s) := by rw [← sub_eq_add_neg p r]

/-- Master denominator-cleared thermoelectric entropy polynomial identity for arbitrary `Pi_H, Pi_C`:
    `teEntropyUniv * (2 * (T_C * T_H)) = dt * ((2 * ((Pi_C * T_H - Pi_H * T_C) * i) + 2 * (G_th * sq (T_H - T_C))) + (R * sq i) * (T_H + T_C))`. -/
theorem qetm_te_entropy_mul_two_prod
    (dt Pi_H Pi_C G_th R T_H T_C i : F)
    (hTC : T_C ≠ 0) (hTH : T_H ≠ 0) :
    teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i * (2 * (T_C * T_H)) =
      dt * ((2 * ((Pi_C * T_H - Pi_H * T_C) * i) + 2 * (G_th * sq (T_H - T_C))) +
            (R * sq i) * (T_H + T_C)) := by
  unfold teEntropyUniv
  let a := Pi_C * i
  let b := Pi_H * i
  let g := G_th * (T_H - T_C)
  let j := R * sq i
  have hQC2 : teHeatCold dt Pi_C G_th R T_H T_C i * 2 = dt * ((a + g) * 2 + j) := by
    unfold teHeatCold
    calc (dt * ((a + g) + j / 2)) * 2
      _ = dt * (((a + g) + j / 2) * 2) := mul_assoc dt _ 2
      _ = dt * ((a + g) * 2 + (j / 2) * 2) := by rw [add_mul]
      _ = dt * ((a + g) * 2 + j) := by rw [div_mul_cancel j two_ne_zero]
  have hQH2 : teHeatHot dt Pi_H G_th R T_H T_C i * 2 = dt * ((b + g) * 2 - j) := by
    unfold teHeatHot
    calc (dt * ((b + g) - j / 2)) * 2
      _ = dt * (((b + g) - j / 2) * 2) := mul_assoc dt _ 2
      _ = dt * ((b + g) * 2 - (j / 2) * 2) := by rw [sub_mul]
      _ = dt * ((b + g) * 2 - j) := by rw [div_mul_cancel j two_ne_zero]
  have h_pelt_four :
      ((a + g) * 2) * T_H - ((b + g) * 2) * T_C =
        2 * ((Pi_C * T_H - Pi_H * T_C) * i) + 2 * (G_th * sq (T_H - T_C)) := by
    have h_ab : (a * 2) * T_H - (b * 2) * T_C = 2 * ((Pi_C * T_H - Pi_H * T_C) * i) := by
      have ha : (a * 2) * T_H = 2 * ((Pi_C * T_H) * i) := by
        show ((Pi_C * i) * 2) * T_H = 2 * ((Pi_C * T_H) * i)
        rw [mul_comm (Pi_C * i) 2, mul_assoc 2 (Pi_C * i) T_H,
            mul_assoc Pi_C i T_H, mul_comm i T_H, ← mul_assoc Pi_C T_H i]
      have hb : (b * 2) * T_C = 2 * ((Pi_H * T_C) * i) := by
        show ((Pi_H * i) * 2) * T_C = 2 * ((Pi_H * T_C) * i)
        rw [mul_comm (Pi_H * i) 2, mul_assoc 2 (Pi_H * i) T_C,
            mul_assoc Pi_H i T_C, mul_comm i T_C, ← mul_assoc Pi_H T_C i]
      rw [ha, hb, ← mul_sub, ← sub_mul]
    have h_gg : (g * 2) * T_H - (g * 2) * T_C = 2 * (G_th * sq (T_H - T_C)) := by
      unfold g sq
      calc ((G_th * (T_H - T_C)) * 2) * T_H - ((G_th * (T_H - T_C)) * 2) * T_C
        _ = ((G_th * (T_H - T_C)) * 2) * (T_H - T_C) := (mul_sub _ T_H T_C).symm
        _ = (2 * (G_th * (T_H - T_C))) * (T_H - T_C) := by rw [mul_comm _ 2]
        _ = 2 * ((G_th * (T_H - T_C)) * (T_H - T_C)) := mul_assoc 2 _ _
        _ = 2 * (G_th * ((T_H - T_C) * (T_H - T_C))) := by
            rw [mul_assoc G_th (T_H - T_C) (T_H - T_C)]
    calc ((a + g) * 2) * T_H - ((b + g) * 2) * T_C
      _ = ((a * 2) * T_H + (g * 2) * T_H) - ((b * 2) * T_C + (g * 2) * T_C) := by
          rw [add_mul a g 2, add_mul b g 2, add_mul (a * 2) (g * 2) T_H, add_mul (b * 2) (g * 2) T_C]
      _ = ((a * 2) * T_H - (b * 2) * T_C) + ((g * 2) * T_H - (g * 2) * T_C) :=
          (sub_add_sub_comm _ _ _ _).symm
      _ = 2 * ((Pi_C * T_H - Pi_H * T_C) * i) + 2 * (G_th * sq (T_H - T_C)) := by
          rw [h_ab, h_gg]
  calc (teHeatCold dt Pi_C G_th R T_H T_C i / T_C -
        teHeatHot dt Pi_H G_th R T_H T_C i / T_H) * (2 * (T_C * T_H))
    _ = (teHeatCold dt Pi_C G_th R T_H T_C i / T_C) * (2 * (T_C * T_H)) -
        (teHeatHot dt Pi_H G_th R T_H T_C i / T_H) * (2 * (T_C * T_H)) := sub_mul _ _ _
    _ = (teHeatCold dt Pi_C G_th R T_H T_C i * 2) * T_H -
        (teHeatHot dt Pi_H G_th R T_H T_C i * 2) * T_C := by
        rw [qetm_div_left_mul_two_prod _ hTC, qetm_div_right_mul_two_prod _ hTH]
    _ = (dt * ((a + g) * 2 + j)) * T_H - (dt * ((b + g) * 2 - j)) * T_C := by
        rw [hQC2, hQH2]
    _ = dt * (((a + g) * 2 + j) * T_H - ((b + g) * 2 - j) * T_C) := by
        rw [mul_assoc dt _ T_H, mul_assoc dt _ T_C, ← mul_sub]
    _ = dt * ((((a + g) * 2) * T_H + j * T_H) - (((b + g) * 2) * T_C - j * T_C)) := by
        rw [add_mul ((a + g) * 2) j T_H, sub_mul ((b + g) * 2) j T_C]
    _ = dt * ((((a + g) * 2) * T_H - ((b + g) * 2) * T_C) + (j * T_H + j * T_C)) := by
        rw [qetm_add_sub_sub_rearrange]
    _ = dt * ((2 * ((Pi_C * T_H - Pi_H * T_C) * i) + 2 * (G_th * sq (T_H - T_C))) +
              j * (T_H + T_C)) := by
        rw [h_pelt_four, ← mul_add j T_H T_C]

/-- **Theorem 29.2 (`emergent_kelvin_second_relation_clausius_sufficiency`)**:
    Sufficiency of Lord Kelvin's 1854 Second Relation (`Pi_H = alpha_S * T_H`, `Pi_C = alpha_S * T_C`)
    for the Clausius Second Law of Thermodynamics:
    When `0 < T_H` and `0 < T_C`, reversible Peltier entropy transfer cancels identically
    (`(Pi_C * i) / T_C - (Pi_H * i) / T_H = 0`), leaving ONLY quadratic irreversible Joule + Fourier
    entropy production in both equivalent closed forms:
    1. `teEntropyUniv ... = ((dt * R * sq i) / 2) * (1 / T_C + 1 / T_H) + (dt * G_th * sq (T_H - T_C)) / (T_C * T_H)`
    2. `teEntropyUniv ... = ((dt * R * sq i) * (T_H + T_C)) / (2 * (T_C * T_H)) + (dt * G_th * sq (T_H - T_C)) / (T_C * T_H)`
    3. Hence `0 ≤ teEntropyUniv ...` unconditionally whenever `0 ≤ dt`, `0 ≤ R`, `0 ≤ G_th`! -/
theorem emergent_kelvin_second_relation_clausius_sufficiency
    {Pi_H Pi_C alpha_S T_H T_C : F} (dt G_th R i : F)
    (hPiH : Pi_H = alpha_S * T_H) (hPiC : Pi_C = alpha_S * T_C)
    (hTH : (0 : F) < T_H) (hTC : (0 : F) < T_C) :
    teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i =
      ((dt * R * sq i) / 2) * (1 / T_C + 1 / T_H) +
        (dt * G_th * sq (T_H - T_C)) / (T_C * T_H) ∧
    teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i =
      ((dt * R * sq i) * (T_H + T_C)) / (2 * (T_C * T_H)) +
        (dt * G_th * sq (T_H - T_C)) / (T_C * T_H) ∧
    ((0 : F) ≤ dt → (0 : F) ≤ R → (0 : F) ≤ G_th →
      (0 : F) ≤ teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i) := by
  have hTH_ne : T_H ≠ 0 := ne_of_gt hTH
  have hTC_ne : T_C ≠ 0 := ne_of_gt hTC
  have hProd_pos : (0 : F) < T_C * T_H := OrderedField.mul_pos hTC hTH
  have hProd_ne : T_C * T_H ≠ 0 := ne_of_gt hProd_pos
  have hDen_pos : (0 : F) < 2 * (T_C * T_H) := OrderedField.mul_pos two_pos hProd_pos
  have hDen_ne : 2 * (T_C * T_H) ≠ 0 := ne_of_gt hDen_pos
  have h_onsager_cancel : Pi_C * T_H - Pi_H * T_C = 0 := by
    rw [hPiC, hPiH, mul_assoc alpha_S T_C T_H, mul_comm T_C T_H,
        ← mul_assoc alpha_S T_H T_C, sub_self]
  have h_lhs_mul :
      teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i * (2 * (T_C * T_H)) =
        (dt * R * sq i) * (T_H + T_C) + 2 * (dt * G_th * sq (T_H - T_C)) := by
    rw [qetm_te_entropy_mul_two_prod dt Pi_H Pi_C G_th R T_H T_C i hTC_ne hTH_ne,
        h_onsager_cancel, zero_mul, mul_zero, zero_add]
    calc dt * (2 * (G_th * sq (T_H - T_C)) + (R * sq i) * (T_H + T_C))
      _ = dt * ((R * sq i) * (T_H + T_C) + 2 * (G_th * sq (T_H - T_C))) := by
          rw [add_comm (2 * (G_th * sq (T_H - T_C))) ((R * sq i) * (T_H + T_C))]
      _ = dt * ((R * sq i) * (T_H + T_C)) + dt * (2 * (G_th * sq (T_H - T_C))) :=
          mul_add dt _ _
      _ = (dt * R * sq i) * (T_H + T_C) + 2 * (dt * G_th * sq (T_H - T_C)) := by
          rw [← mul_assoc dt (R * sq i) (T_H + T_C), ← mul_assoc dt R (sq i),
              ← mul_assoc dt 2 (G_th * sq (T_H - T_C)), mul_comm dt 2,
              mul_assoc 2 dt (G_th * sq (T_H - T_C)), ← mul_assoc dt G_th (sq (T_H - T_C))]
  have h_four_mul :
      ((dt * G_th * sq (T_H - T_C)) / (T_C * T_H)) * (2 * (T_C * T_H)) =
        2 * (dt * G_th * sq (T_H - T_C)) := by
    let F_num := dt * G_th * sq (T_H - T_C)
    calc (F_num / (T_C * T_H)) * (2 * (T_C * T_H))
      _ = (F_num / (T_C * T_H)) * ((T_C * T_H) * 2) := by rw [mul_comm 2 (T_C * T_H)]
      _ = ((F_num / (T_C * T_H)) * (T_C * T_H)) * 2 := (mul_assoc _ (T_C * T_H) 2).symm
      _ = F_num * 2 := by rw [div_mul_cancel F_num hProd_ne]
      _ = 2 * F_num := mul_comm F_num 2
  have h_form2 :
      teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i =
        ((dt * R * sq i) * (T_H + T_C)) / (2 * (T_C * T_H)) +
          (dt * G_th * sq (T_H - T_C)) / (T_C * T_H) := by
    apply eq_of_mul_right_cancel hDen_ne
    rw [h_lhs_mul, add_mul, div_mul_cancel _ hDen_ne, h_four_mul]
  have h_recip_sum : (1 / T_C + 1 / T_H) * (T_C * T_H) = T_H + T_C := by
    calc (1 / T_C + 1 / T_H) * (T_C * T_H)
      _ = (1 / T_C) * (T_C * T_H) + (1 / T_H) * (T_C * T_H) := add_mul _ _ _
      _ = ((1 / T_C) * T_C) * T_H + ((1 / T_H) * T_H) * T_C := by
          rw [← mul_assoc (1 / T_C) T_C T_H,
              mul_comm T_C T_H,
              ← mul_assoc (1 / T_H) T_H T_C]
      _ = 1 * T_H + 1 * T_C := by
          rw [div_mul_cancel 1 hTC_ne, div_mul_cancel 1 hTH_ne]
      _ = T_H + T_C := by rw [one_mul, one_mul]
  have h_form1 :
      teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i =
        ((dt * R * sq i) / 2) * (1 / T_C + 1 / T_H) +
          (dt * G_th * sq (T_H - T_C)) / (T_C * T_H) := by
    apply eq_of_mul_right_cancel hDen_ne
    rw [h_lhs_mul, add_mul, h_four_mul]
    have h_j1 :
        (((dt * R * sq i) / 2) * (1 / T_C + 1 / T_H)) * (2 * (T_C * T_H)) =
          (dt * R * sq i) * (T_H + T_C) := by
      calc (((dt * R * sq i) / 2) * (1 / T_C + 1 / T_H)) * (2 * (T_C * T_H))
        _ = (((dt * R * sq i) / 2) * 2) * ((1 / T_C + 1 / T_H) * (T_C * T_H)) :=
            mul_mul_mul_comm _ _ 2 (T_C * T_H)
        _ = (dt * R * sq i) * (T_H + T_C) := by
            rw [div_mul_cancel _ two_ne_zero, h_recip_sum]
    rw [h_j1]
  refine ⟨h_form1, h_form2, ?_⟩
  intro hdt hR hG
  rw [h_form2]
  have h_j_num_nn : (0 : F) ≤ (dt * R * sq i) * (T_H + T_C) :=
    mul_nonneg (mul_nonneg (mul_nonneg hdt hR) (sq_nonneg i)) (le_of_lt (add_pos hTH hTC))
  have h_f_num_nn : (0 : F) ≤ dt * G_th * sq (T_H - T_C) :=
    mul_nonneg (mul_nonneg hdt hG) (sq_nonneg (T_H - T_C))
  exact add_nonneg (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg h_j_num_nn hDen_pos) (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg h_f_num_nn hProd_pos)

/-- Strict positivity of thermoelectric universe entropy production (`0 < teEntropyUniv`) under
    Lord Kelvin's Second Relation whenever `0 < dt` and either Ohmic dissipation (`0 < R ∧ i ≠ 0`)
    or Fourier thermal-shunt conduction (`0 < G_th ∧ T_H ≠ T_C`) is active. -/
theorem qetm_te_entropy_strict_pos
    {Pi_H Pi_C alpha_S T_H T_C dt G_th R i : F}
    (hPiH : Pi_H = alpha_S * T_H) (hPiC : Pi_C = alpha_S * T_C)
    (hTH : (0 : F) < T_H) (hTC : (0 : F) < T_C)
    (hdt : (0 : F) < dt) (hR : (0 : F) ≤ R) (hG : (0 : F) ≤ G_th)
    (h_act : ((0 : F) < R ∧ i ≠ 0) ∨ ((0 : F) < G_th ∧ T_H ≠ T_C)) :
    (0 : F) < teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i := by
  have h_form2 :=
    (emergent_kelvin_second_relation_clausius_sufficiency dt G_th R i hPiH hPiC hTH hTC).2.1
  rw [h_form2]
  have hdt_nn : (0 : F) ≤ dt := le_of_lt hdt
  have hT_sum_pos : (0 : F) < T_H + T_C := add_pos hTH hTC
  have hProd_pos : (0 : F) < T_C * T_H := OrderedField.mul_pos hTC hTH
  have hDen_pos : (0 : F) < 2 * (T_C * T_H) := OrderedField.mul_pos two_pos hProd_pos
  have h_j_nn : (0 : F) ≤ ((dt * R * sq i) * (T_H + T_C)) / (2 * (T_C * T_H)) :=
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hdt_nn hR) (sq_nonneg i)) (le_of_lt hT_sum_pos))
      hDen_pos
  have h_f_nn : (0 : F) ≤ (dt * G_th * sq (T_H - T_C)) / (T_C * T_H) :=
    _root_.AxiomaticCircuits.shared_715_p05_div_nonneg
      (mul_nonneg (mul_nonneg hdt_nn hG) (sq_nonneg (T_H - T_C)))
      hProd_pos
  cases h_act with
  | inl hJ =>
    have h_j_num_pos : (0 : F) < (dt * R * sq i) * (T_H + T_C) :=
      OrderedField.mul_pos
        (OrderedField.mul_pos (OrderedField.mul_pos hdt hJ.1) (sq_pos_of_ne_zero hJ.2))
        hT_sum_pos
    exact add_pos_of_pos_of_nonneg (div_pos h_j_num_pos hDen_pos) h_f_nn
  | inr hF =>
    have hdT_ne : T_H - T_C ≠ 0 := fun h0 => hF.2 (sub_eq_zero_iff.mp h0)
    have h_f_num_pos : (0 : F) < dt * G_th * sq (T_H - T_C) :=
      OrderedField.mul_pos (OrderedField.mul_pos hdt hF.1) (sq_pos_of_ne_zero hdT_ne)
    exact add_pos_of_nonneg_of_pos h_j_nn (div_pos h_f_num_pos hProd_pos)

/-- **Theorem 29.3 (`emergent_kelvin_second_relation_clausius_demon_necessity`)**:
    Membraneless GF5 Vortex Constructive Clausius-Demon Necessity Proof of Lord Kelvin's Second Relation
    (Onsager Reciprocity `Π = α_S T` Derived WITHOUT Statistical Mechanics!):
    Suppose a thermoelectric branch obeys First-Law energy conservation (`Pi_H - Pi_C = alpha_S * (T_H - T_C)`),
    has `0 < dt`, `0 < R`, `G_th = 0` (thermally insulated shunt limit), `0 < T_H`, `0 < T_C`, `T_H ≠ T_C`,
    and violates Kelvin's Second Relation (`Pi_C ≠ alpha_S * T_C`).
    Then the explicit rational current witness
      `i_demon := -(((Pi_C - alpha_S * T_C) * (T_H - T_C)) / (R * (T_H + T_C)))`
    yields exact analytical negative universe entropy production:
      `teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i_demon =`
      `  -((dt * sq ((Pi_C - alpha_S * T_C) * (T_H - T_C))) / ((2 * (T_C * T_H)) * (R * (T_H + T_C))))`
    and hence `teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i_demon < 0` — creating a physical Clausius demon! -/
theorem emergent_kelvin_second_relation_clausius_demon_necessity
    {dt Pi_H Pi_C alpha_S R T_H T_C : F}
    (h_k1 : Pi_H - Pi_C = alpha_S * (T_H - T_C))
    (hdt : (0 : F) < dt) (hR : (0 : F) < R)
    (hTH : (0 : F) < T_H) (hTC : (0 : F) < T_C)
    (hT_ne : T_H ≠ T_C) (h_viol : Pi_C ≠ alpha_S * T_C) :
    let i_demon := -(((Pi_C - alpha_S * T_C) * (T_H - T_C)) / (R * (T_H + T_C)))
    teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i_demon =
      -((dt * sq ((Pi_C - alpha_S * T_C) * (T_H - T_C))) /
        ((2 * (T_C * T_H)) * (R * (T_H + T_C)))) ∧
    teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i_demon < 0 := by
  intro i_demon
  have hTH_ne : T_H ≠ 0 := ne_of_gt hTH
  have hTC_ne : T_C ≠ 0 := ne_of_gt hTC
  have hProd_pos : (0 : F) < T_C * T_H := OrderedField.mul_pos hTC hTH
  have hTwoProd_pos : (0 : F) < 2 * (T_C * T_H) := OrderedField.mul_pos two_pos hProd_pos
  have hTsum_pos : (0 : F) < T_H + T_C := add_pos hTH hTC
  have hD_pos : (0 : F) < R * (T_H + T_C) := OrderedField.mul_pos hR hTsum_pos
  have hD_ne : R * (T_H + T_C) ≠ 0 := ne_of_gt hD_pos
  have hFullDen_pos : (0 : F) < (2 * (T_C * T_H)) * (R * (T_H + T_C)) :=
    OrderedField.mul_pos hTwoProd_pos hD_pos
  have hFullDen_ne : (2 * (T_C * T_H)) * (R * (T_H + T_C)) ≠ 0 := ne_of_gt hFullDen_pos
  let M := (Pi_C - alpha_S * T_C) * (T_H - T_C)
  let D := R * (T_H + T_C)
  have hPiH_eq : Pi_H = Pi_C + alpha_S * (T_H - T_C) := by
    calc Pi_H
      _ = (Pi_H - Pi_C) + Pi_C := (sub_add_cancel Pi_H Pi_C).symm
      _ = Pi_C + alpha_S * (T_H - T_C) := by rw [h_k1, add_comm]
  have h_anomaly : Pi_C * T_H - Pi_H * T_C = M := by
    show Pi_C * T_H - Pi_H * T_C = (Pi_C - alpha_S * T_C) * (T_H - T_C)
    calc Pi_C * T_H - Pi_H * T_C
      _ = Pi_C * T_H - (Pi_C + alpha_S * (T_H - T_C)) * T_C := by rw [hPiH_eq]
      _ = Pi_C * T_H - (Pi_C * T_C + (alpha_S * (T_H - T_C)) * T_C) := by rw [add_mul]
      _ = (Pi_C * T_H - Pi_C * T_C) - (alpha_S * (T_H - T_C)) * T_C := by
          rw [sub_eq_add_neg (Pi_C * T_H) (Pi_C * T_C + (alpha_S * (T_H - T_C)) * T_C),
              neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = Pi_C * (T_H - T_C) - (alpha_S * T_C) * (T_H - T_C) := by
          rw [← mul_sub Pi_C T_H T_C, mul_assoc alpha_S (T_H - T_C) T_C,
              mul_comm (T_H - T_C) T_C, ← mul_assoc alpha_S T_C (T_H - T_C)]
      _ = (Pi_C - alpha_S * T_C) * (T_H - T_C) := (sub_mul Pi_C (alpha_S * T_C) (T_H - T_C)).symm
  have h_Di : D * i_demon = -M := by
    show D * (-(M / D)) = -M
    rw [mul_neg, mul_div_cancel_left M hD_ne]
  have h_joule_rew : (R * sq i_demon) * (T_H + T_C) = (D * i_demon) * i_demon := by
    unfold D sq
    calc (R * (i_demon * i_demon)) * (T_H + T_C)
      _ = (T_H + T_C) * (R * (i_demon * i_demon)) := mul_comm _ (T_H + T_C)
      _ = ((T_H + T_C) * R) * (i_demon * i_demon) := (mul_assoc (T_H + T_C) R _).symm
      _ = (R * (T_H + T_C)) * (i_demon * i_demon) := by rw [mul_comm (T_H + T_C) R]
      _ = ((R * (T_H + T_C)) * i_demon) * i_demon := (mul_assoc (R * (T_H + T_C)) i_demon i_demon).symm
  have h_quad_collapse :
      2 * (M * i_demon) + (R * sq i_demon) * (T_H + T_C) = -(sq M / D) := by
    calc 2 * (M * i_demon) + (R * sq i_demon) * (T_H + T_C)
      _ = (M * i_demon + M * i_demon) + (-M) * i_demon := by
          rw [_root_.AxiomaticCircuits.shared_485_p06_two_mul (M * i_demon), h_joule_rew, h_Di]
      _ = M * i_demon + (M * i_demon + (-(M * i_demon))) := by
          rw [neg_mul M i_demon, add_assoc]
      _ = M * i_demon := by rw [add_neg_cancel, add_zero]
      _ = M * (-(M / D)) := rfl
      _ = -(M * (M / D)) := mul_neg M (M / D)
      _ = -(sq M / D) := by
          unfold sq
          rw [div_eq_mul_inv (M * M) D, mul_assoc M M (inv D), ← div_eq_mul_inv M D]
  have h_ent_mul :
      teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i_demon * (2 * (T_C * T_H)) =
        -((dt * sq M) / D) := by
    rw [qetm_te_entropy_mul_two_prod dt Pi_H Pi_C 0 R T_H T_C i_demon hTC_ne hTH_ne,
        h_anomaly, zero_mul, mul_zero, add_zero, h_quad_collapse,
        mul_neg, div_eq_mul_inv (sq M) D, ← mul_assoc dt (sq M) (inv D),
        ← div_eq_mul_inv (dt * sq M) D]
  have h_exact :
      teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i_demon =
        -((dt * sq M) / ((2 * (T_C * T_H)) * D)) := by
    apply eq_of_mul_right_cancel hFullDen_ne
    have h_lhs_full :
        teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i_demon * ((2 * (T_C * T_H)) * D) =
          -(dt * sq M) := by
      calc teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i_demon * ((2 * (T_C * T_H)) * D)
        _ = (teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i_demon * (2 * (T_C * T_H))) * D :=
            (mul_assoc _ (2 * (T_C * T_H)) D).symm
        _ = (-((dt * sq M) / D)) * D := by rw [h_ent_mul]
        _ = -(((dt * sq M) / D) * D) := neg_mul _ D
        _ = -(dt * sq M) := by rw [div_mul_cancel (dt * sq M) hD_ne]
    have h_rhs_full :
        (-((dt * sq M) / ((2 * (T_C * T_H)) * D))) * ((2 * (T_C * T_H)) * D) =
          -(dt * sq M) := by
      rw [neg_mul, div_mul_cancel (dt * sq M) hFullDen_ne]
    exact h_lhs_full.trans h_rhs_full.symm
  refine ⟨h_exact, ?_⟩
  rw [h_exact]
  have h_dPi_ne : Pi_C - alpha_S * T_C ≠ 0 := fun h0 => h_viol (sub_eq_zero_iff.mp h0)
  have h_dT_ne : T_H - T_C ≠ 0 := fun h0 => hT_ne (sub_eq_zero_iff.mp h0)
  have hM_ne : M ≠ 0 := mul_ne_zero h_dPi_ne h_dT_ne
  have h_num_pos : (0 : F) < dt * sq M := OrderedField.mul_pos hdt (sq_pos_of_ne_zero hM_ne)
  exact _root_.AxiomaticCircuits.shared_284_p08_neg_lt_zero_of_pos (div_pos h_num_pos hFullDen_pos)

/-- **Theorem 29.3b (`emergent_kelvin_second_relation_iff_clausius`)**:
    Exact Constructive Equivalence between Lord Kelvin's Second Relation (`Π = α_S T`) and the
    Clausius Second Law (`∀ i, 0 ≤ ΔS_univ(i)`):
    Under First-Law energy conservation (`Pi_H - Pi_C = alpha_S * (T_H - T_C)`), `0 < dt`, `0 < R`,
    `0 < T_H`, `0 < T_C`, `T_H ≠ T_C`, universal non-negativity of entropy in the thermally insulated
    shunt limit (`∀ i : F, 0 ≤ teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i`) holds IF AND ONLY IF
    `Pi_H = alpha_S * T_H ∧ Pi_C = alpha_S * T_C`!
    (Proved constructively via `OrderedField.lt_trichotomy` with ZERO `Classical.choice`!) -/
theorem emergent_kelvin_second_relation_iff_clausius
    {dt Pi_H Pi_C alpha_S R T_H T_C : F}
    (h_k1 : Pi_H - Pi_C = alpha_S * (T_H - T_C))
    (hdt : (0 : F) < dt) (hR : (0 : F) < R)
    (hTH : (0 : F) < T_H) (hTC : (0 : F) < T_C)
    (hT_ne : T_H ≠ T_C) :
    (∀ i : F, (0 : F) ≤ teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i) ↔
      (Pi_H = alpha_S * T_H ∧ Pi_C = alpha_S * T_C) := by
  constructor
  · intro h_clausius
    have hPiC : Pi_C = alpha_S * T_C := by
      cases OrderedField.lt_trichotomy Pi_C (alpha_S * T_C) with
      | inl hlt =>
        have h_ne : Pi_C ≠ alpha_S * T_C := fun heq => OrderedField.lt_irrefl _ (heq ▸ hlt)
        have h_demon :=
          (emergent_kelvin_second_relation_clausius_demon_necessity
            h_k1 hdt hR hTH hTC hT_ne h_ne).2
        exact False.elim (hyst_not_lt_iff_le.mpr (h_clausius _) h_demon)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have h_ne : Pi_C ≠ alpha_S * T_C := ne_of_gt hgt
          have h_demon :=
            (emergent_kelvin_second_relation_clausius_demon_necessity
              h_k1 hdt hR hTH hTC hT_ne h_ne).2
          exact False.elim (hyst_not_lt_iff_le.mpr (h_clausius _) h_demon)
    have hPiH : Pi_H = alpha_S * T_H := by
      calc Pi_H
        _ = (Pi_H - Pi_C) + Pi_C := (sub_add_cancel Pi_H Pi_C).symm
        _ = alpha_S * (T_H - T_C) + alpha_S * T_C := by rw [h_k1, hPiC]
        _ = (alpha_S * T_H - alpha_S * T_C) + alpha_S * T_C := by rw [mul_sub]
        _ = alpha_S * T_H := sub_add_cancel _ _
    exact ⟨hPiH, hPiC⟩
  · intro h_k2 i
    exact (emergent_kelvin_second_relation_clausius_sufficiency
      dt 0 R i h_k2.1 h_k2.2 hTH hTC).2.2 (le_of_lt hdt) (le_of_lt hR) (le_refl 0)

/-- **Theorem 29.4 (`emergent_thermoelectric_carnot_efficiency_bound`)**:
    Emergent Carnot 1824 Heat-Engine Efficiency Bound, Gouy-Stodola Lost-Work Identity, Strict
    Sub-Carnot Irreversibility Theorem, & Dual Peltier Refrigerator COP Bound:
    Define generated electrical work `W_gen := -(dt * (teVoltage R alpha_S T_H T_C i * i))`,
    input electrical work `W_in := dt * (teVoltage R alpha_S T_H T_C i * i)`, and cold-reservoir
    absorbed cooling heat `teHeatCold_absorbed := -(teHeatCold dt Pi_C G_th R T_H T_C i)`.
    Under Kelvin's Second Relation (`Pi_H = alpha_S * T_H`, `Pi_C = alpha_S * T_C`) with
    `0 < T_C`, `0 < T_H`, `0 ≤ dt`, `0 ≤ R`, `0 ≤ G_th` (ZERO Carnot postulates assumed!):
    1. **Exact Carnot Lost-Work Identity**:
       `W_gen + T_C * teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i = ((T_H - T_C) / T_H) * teHeatHot dt Pi_H G_th R T_H T_C i`,
    2. **Carnot's 1824 Theorem**:
       `W_gen ≤ ((T_H - T_C) / T_H) * teHeatHot dt Pi_H G_th R T_H T_C i`,
    3. **Strict Sub-Carnot Irreversibility Bound**:
       `W_gen < ((T_H - T_C) / T_H) * teHeatHot dt Pi_H G_th R T_H T_C i` whenever `0 < dt` and
       `((0 < R ∧ i ≠ 0) ∨ (0 < G_th ∧ T_H ≠ T_C))`,
    4. **Dual Peltier Refrigerator Lost-Work & COP Bound**:
       `(T_H - T_C) * teHeatCold_absorbed + (T_C * T_H) * teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i = T_C * W_in`
       and `(T_H - T_C) * teHeatCold_absorbed ≤ T_C * W_in`! -/
theorem emergent_thermoelectric_carnot_efficiency_bound
    {Pi_H Pi_C alpha_S T_H T_C dt R G_th : F} (i : F)
    (hPiH : Pi_H = alpha_S * T_H) (hPiC : Pi_C = alpha_S * T_C)
    (hTC : (0 : F) < T_C) (hTH : (0 : F) < T_H)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R) (hG : (0 : F) ≤ G_th) :
    let W_gen := -(dt * (teVoltage R alpha_S T_H T_C i * i))
    let W_in := dt * (teVoltage R alpha_S T_H T_C i * i)
    let teHeatCold_absorbed := -(teHeatCold dt Pi_C G_th R T_H T_C i)
    (W_gen + T_C * teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i =
      ((T_H - T_C) / T_H) * teHeatHot dt Pi_H G_th R T_H T_C i) ∧
    (W_gen ≤ ((T_H - T_C) / T_H) * teHeatHot dt Pi_H G_th R T_H T_C i) ∧
    ((0 : F) < dt → (((0 : F) < R ∧ i ≠ 0) ∨ ((0 : F) < G_th ∧ T_H ≠ T_C)) →
      W_gen < ((T_H - T_C) / T_H) * teHeatHot dt Pi_H G_th R T_H T_C i) ∧
    ((T_H - T_C) * teHeatCold_absorbed +
        (T_C * T_H) * teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i =
        T_C * W_in ∧
      (T_H - T_C) * teHeatCold_absorbed ≤ T_C * W_in) := by
  intro W_gen W_in teHeatCold_absorbed
  have hTC_ne : T_C ≠ 0 := ne_of_gt hTC
  have hTH_ne : T_H ≠ 0 := ne_of_gt hTH
  have h_k1 : Pi_H - Pi_C = alpha_S * (T_H - T_C) := by
    rw [hPiH, hPiC, ← mul_sub]
  let Q_H := teHeatHot dt Pi_H G_th R T_H T_C i
  let Q_C := teHeatCold dt Pi_C G_th R T_H T_C i
  let dS  := teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i
  have h_wgen_eq : W_gen = Q_H - Q_C :=
    (qetm_first_law_of_kelvin_first dt G_th R i h_k1).symm
  have h_win_eq : W_in = Q_C - Q_H := by
    calc W_in
      _ = -W_gen := (neg_neg W_in).symm
      _ = -(Q_H - Q_C) := by rw [h_wgen_eq]
      _ = Q_C - Q_H := neg_sub Q_H Q_C
  have h_lost_work : W_gen + T_C * dS = ((T_H - T_C) / T_H) * Q_H := by
    have h_tc_ds : T_C * dS = Q_C - T_C * (Q_H / T_H) := by
      show T_C * (Q_C / T_C - Q_H / T_H) = Q_C - T_C * (Q_H / T_H)
      rw [mul_sub, mul_div_cancel_left Q_C hTC_ne]
    have h_lhs_simp : W_gen + T_C * dS = Q_H - T_C * (Q_H / T_H) := by
      rw [h_wgen_eq, h_tc_ds]
      exact sub_add_sub_cancel Q_H Q_C (T_C * (Q_H / T_H))
    rw [h_lhs_simp]
    apply eq_of_mul_right_cancel hTH_ne
    calc (Q_H - T_C * (Q_H / T_H)) * T_H
      _ = Q_H * T_H - (T_C * (Q_H / T_H)) * T_H := sub_mul _ _ T_H
      _ = T_H * Q_H - T_C * ((Q_H / T_H) * T_H) := by
          rw [mul_comm Q_H T_H, mul_assoc T_C (Q_H / T_H) T_H]
      _ = (T_H - T_C) * Q_H := by rw [div_mul_cancel Q_H hTH_ne, ← sub_mul]
      _ = (((T_H - T_C) / T_H) * T_H) * Q_H := by rw [div_mul_cancel (T_H - T_C) hTH_ne]
      _ = (((T_H - T_C) / T_H) * Q_H) * T_H := by
          rw [mul_assoc ((T_H - T_C) / T_H) T_H Q_H,
              mul_comm T_H Q_H,
              ← mul_assoc ((T_H - T_C) / T_H) Q_H T_H]
  have h_gap : ((T_H - T_C) / T_H) * Q_H - W_gen = T_C * dS := by
    calc ((T_H - T_C) / T_H) * Q_H - W_gen
      _ = (T_C * dS + W_gen) - W_gen := by rw [← h_lost_work, add_comm W_gen (T_C * dS)]
      _ = T_C * dS := add_sub_cancel (T_C * dS) W_gen
  have h_dS_nn : (0 : F) ≤ dS :=
    (emergent_kelvin_second_relation_clausius_sufficiency dt G_th R i hPiH hPiC hTH hTC).2.2
      hdt hR hG
  have h_carnot_le : W_gen ≤ ((T_H - T_C) / T_H) * Q_H := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_gap]
    exact mul_nonneg (le_of_lt hTC) h_dS_nn
  have h_carnot_lt :
      (0 : F) < dt → (((0 : F) < R ∧ i ≠ 0) ∨ ((0 : F) < G_th ∧ T_H ≠ T_C)) →
        W_gen < ((T_H - T_C) / T_H) * Q_H := by
    intro hdt_pos h_act
    have h_dS_pos : (0 : F) < dS :=
      qetm_te_entropy_strict_pos hPiH hPiC hTH hTC hdt_pos hR hG h_act
    apply lt_of_sub_pos
    rw [h_gap]
    exact OrderedField.mul_pos hTC h_dS_pos
  have h_peltier_id :
      (T_H - T_C) * teHeatCold_absorbed + (T_C * T_H) * dS = T_C * W_in := by
    have h_term1 : (T_H - T_C) * teHeatCold_absorbed = T_C * Q_C - T_H * Q_C := by
      show (T_H - T_C) * (-Q_C) = T_C * Q_C - T_H * Q_C
      calc (T_H - T_C) * (-Q_C)
        _ = -((T_H - T_C) * Q_C) := mul_neg (T_H - T_C) Q_C
        _ = (-(T_H - T_C)) * Q_C := (neg_mul (T_H - T_C) Q_C).symm
        _ = (T_C - T_H) * Q_C := by rw [neg_sub]
        _ = T_C * Q_C - T_H * Q_C := sub_mul T_C T_H Q_C
    have h_term2 : (T_C * T_H) * dS = T_H * Q_C - T_C * Q_H := by
      show (T_C * T_H) * (Q_C / T_C - Q_H / T_H) = T_H * Q_C - T_C * Q_H
      have hc : (T_C * T_H) * (Q_C / T_C) = T_H * Q_C := by
        rw [mul_comm T_C T_H, mul_assoc T_H T_C (Q_C / T_C), mul_div_cancel_left Q_C hTC_ne]
      have hh : (T_C * T_H) * (Q_H / T_H) = T_C * Q_H := by
        rw [mul_assoc T_C T_H (Q_H / T_H), mul_div_cancel_left Q_H hTH_ne]
      rw [mul_sub, hc, hh]
    rw [h_term1, h_term2, sub_add_sub_cancel (T_C * Q_C) (T_H * Q_C) (T_C * Q_H),
        ← mul_sub, h_win_eq]
  have h_peltier_le : (T_H - T_C) * teHeatCold_absorbed ≤ T_C * W_in := by
    apply hyst_sub_nonneg_iff.mp
    have h_p_gap :
        T_C * W_in - (T_H - T_C) * teHeatCold_absorbed = (T_C * T_H) * dS := by
      calc T_C * W_in - (T_H - T_C) * teHeatCold_absorbed
        _ = ((T_C * T_H) * dS + (T_H - T_C) * teHeatCold_absorbed) -
              (T_H - T_C) * teHeatCold_absorbed := by
            rw [← h_peltier_id, add_comm ((T_H - T_C) * teHeatCold_absorbed) ((T_C * T_H) * dS)]
        _ = (T_C * T_H) * dS := add_sub_cancel _ _
    rw [h_p_gap]
    exact mul_nonneg (le_of_lt (OrderedField.mul_pos hTC hTH)) h_dS_nn
  exact ⟨h_lost_work, h_carnot_le, h_carnot_lt, ⟨h_peltier_id, h_peltier_le⟩⟩

/-- **Theorem 29.5 (`emergent_peltier_carnot_cop_bound`)**:
    Explicit Fractional Carnot Refrigerator Coefficient-of-Performance (`COP_Carnot = T_C / (T_H - T_C)`)
    Identity & Strict Irreversibility Bound when pumping heat uphill (`0 < T_C < T_H`):
    1. `teHeatColdAbsorbed ... + ((T_C * T_H) / (T_H - T_C)) * teEntropyUniv ... = (T_C / (T_H - T_C)) * teWorkIn ...`
    2. `teHeatColdAbsorbed ... ≤ (T_C / (T_H - T_C)) * teWorkIn ...`
    3. Strict sub-Carnot COP bound whenever `0 < dt` and `((0 < R ∧ i ≠ 0) ∨ 0 < G_th)`! -/
theorem emergent_peltier_carnot_cop_bound
    {Pi_H Pi_C alpha_S T_H T_C dt R G_th : F} (i : F)
    (hPiH : Pi_H = alpha_S * T_H) (hPiC : Pi_C = alpha_S * T_C)
    (hTC : (0 : F) < T_C) (hTCH : T_C < T_H)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R) (hG : (0 : F) ≤ G_th) :
    (teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i +
      ((T_C * T_H) / (T_H - T_C)) * teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i =
      (T_C / (T_H - T_C)) * teWorkIn dt R alpha_S T_H T_C i) ∧
    (teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i ≤
      (T_C / (T_H - T_C)) * teWorkIn dt R alpha_S T_H T_C i) ∧
    ((0 : F) < dt → (((0 : F) < R ∧ i ≠ 0) ∨ (0 : F) < G_th) →
      teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i <
        (T_C / (T_H - T_C)) * teWorkIn dt R alpha_S T_H T_C i) := by
  have hTH : (0 : F) < T_H := OrderedField.lt_trans hTC hTCH
  have hdT_pos : (0 : F) < T_H - T_C := sub_pos_of_lt hTCH
  have hdT_ne : T_H - T_C ≠ 0 := ne_of_gt hdT_pos
  have h_base :=
    (emergent_thermoelectric_carnot_efficiency_bound i hPiH hPiC hTC hTH hdt hR hG).2.2.2.1
  let Q_abs := teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i
  let dS    := teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i
  let W_in  := teWorkIn dt R alpha_S T_H T_C i
  have h_cop_id :
      Q_abs + ((T_C * T_H) / (T_H - T_C)) * dS = (T_C / (T_H - T_C)) * W_in := by
    apply _root_.AxiomaticCircuits.shared_737_eq_of_mul_left_cancel hdT_ne
    have h_l :
        (T_H - T_C) * (Q_abs + ((T_C * T_H) / (T_H - T_C)) * dS) =
          (T_H - T_C) * Q_abs + (T_C * T_H) * dS := by
      rw [mul_add, ← mul_assoc (T_H - T_C) ((T_C * T_H) / (T_H - T_C)) dS,
          mul_div_cancel_left (T_C * T_H) hdT_ne]
    have h_r :
        (T_H - T_C) * ((T_C / (T_H - T_C)) * W_in) = T_C * W_in := by
      rw [← mul_assoc (T_H - T_C) (T_C / (T_H - T_C)) W_in,
          mul_div_cancel_left T_C hdT_ne]
    rw [h_l, h_r]
    exact h_base
  have h_gap : (T_C / (T_H - T_C)) * W_in - Q_abs = ((T_C * T_H) / (T_H - T_C)) * dS := by
    calc (T_C / (T_H - T_C)) * W_in - Q_abs
      _ = (((T_C * T_H) / (T_H - T_C)) * dS + Q_abs) - Q_abs := by
          rw [← h_cop_id, add_comm Q_abs _]
      _ = ((T_C * T_H) / (T_H - T_C)) * dS := add_sub_cancel _ Q_abs
  have h_coeff_pos : (0 : F) < (T_C * T_H) / (T_H - T_C) :=
    div_pos (OrderedField.mul_pos hTC hTH) hdT_pos
  have h_dS_nn : (0 : F) ≤ dS :=
    (emergent_kelvin_second_relation_clausius_sufficiency dt G_th R i hPiH hPiC hTH hTC).2.2
      hdt hR hG
  have h_cop_le : Q_abs ≤ (T_C / (T_H - T_C)) * W_in := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_gap]
    exact mul_nonneg (le_of_lt h_coeff_pos) h_dS_nn
  have h_cop_lt :
      (0 : F) < dt → (((0 : F) < R ∧ i ≠ 0) ∨ (0 : F) < G_th) →
        Q_abs < (T_C / (T_H - T_C)) * W_in := by
    intro hdt_pos h_act
    have hT_ne : T_H ≠ T_C := ne_of_gt hTCH
    have h_act_full : ((0 : F) < R ∧ i ≠ 0) ∨ ((0 : F) < G_th ∧ T_H ≠ T_C) :=
      match h_act with
      | Or.inl hJ => Or.inl hJ
      | Or.inr hG_pos => Or.inr ⟨hG_pos, hT_ne⟩
    have h_dS_pos : (0 : F) < dS :=
      qetm_te_entropy_strict_pos hPiH hPiC hTH hTC hdt_pos hR hG h_act_full
    apply lt_of_sub_pos
    rw [h_gap]
    exact OrderedField.mul_pos h_coeff_pos h_dS_pos
  exact ⟨h_cop_id, h_cop_le, h_cop_lt⟩

/-- **Theorem 29.6 (`emergent_ioffe_max_peltier_cooling_and_deltaT`)**:
    Emergent Ioffe Figure-of-Merit (`Z = alpha_S^2 / (R * G_th)`) Maximum Peltier Cooling Power
    and Maximum Temperature Differential (`ΔT_max = (alpha_S * T_C)^2 / (2 * R * G_th) = Z * T_C^2 / 2`):
    Under `Pi_C = alpha_S * T_C` and `0 < R`, completing the square around optimal cooling current
    `i_opt := -((alpha_S * T_C) / R)` proves:
    1. Exact variational cooling identity:
       `teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i =`
       `  dt * (sq (alpha_S * T_C) / (2 * R) - G_th * (T_H - T_C)) - dt * ((R * sq (i - i_opt)) / 2)`,
    2. Global maximum cooling bound (`0 ≤ dt`):
       `teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i ≤ dt * (sq (alpha_S * T_C) / (2 * R) - G_th * (T_H - T_C))`,
    3. **Ioffe Maximum Temperature Drop Theorem** (`0 < dt`, `0 < G_th`):
       Whenever net positive/non-negative cooling is achieved (`0 ≤ teHeatColdAbsorbed ...`),
       `T_H - T_C ≤ sq (alpha_S * T_C) / (2 * R * G_th)`! -/
theorem emergent_ioffe_max_peltier_cooling_and_deltaT
    {Pi_C alpha_S T_H T_C dt R G_th : F} (i : F)
    (hPiC : Pi_C = alpha_S * T_C) (hR : (0 : F) < R) :
    let i_opt := -((alpha_S * T_C) / R)
    let Q_max := dt * (sq (alpha_S * T_C) / (2 * R) - G_th * (T_H - T_C))
    teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i =
      Q_max - dt * ((R * sq (i - i_opt)) / 2) ∧
    ((0 : F) ≤ dt → teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i ≤ Q_max) ∧
    ((0 : F) < dt → (0 : F) < G_th →
      (0 : F) ≤ teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i →
      T_H - T_C ≤ sq (alpha_S * T_C) / (2 * R * G_th)) := by
  intro i_opt Q_max
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have h2R_pos : (0 : F) < 2 * R := OrderedField.mul_pos two_pos hR
  have h2R_ne : 2 * R ≠ 0 := ne_of_gt h2R_pos
  let A := alpha_S * T_C
  let G := G_th * (T_H - T_C)
  have h_R_shift : R * (i - i_opt) = R * i + A := by
    show R * (i - (-(A / R))) = R * i + A
    rw [sub_eq_add_neg i (-(A / R)), neg_neg, mul_add, mul_div_cancel_left A hR_ne]
  have h_sq_shift : ((R * sq (i - i_opt)) / 2) * (2 * R) = sq (R * i + A) := by
    calc ((R * sq (i - i_opt)) / 2) * (2 * R)
      _ = (((R * sq (i - i_opt)) / 2) * 2) * R := (mul_assoc _ 2 R).symm
      _ = (R * sq (i - i_opt)) * R := by rw [div_mul_cancel _ two_ne_zero]
      _ = sq (R * (i - i_opt)) := by
          unfold sq
          rw [mul_comm (R * ((i - i_opt) * (i - i_opt))) R,
              ← mul_assoc R R ((i - i_opt) * (i - i_opt))]
          exact mul_mul_mul_comm R R (i - i_opt) (i - i_opt)
      _ = sq (R * i + A) := by rw [h_R_shift]
  have h_sq_diff : sq A - sq (R * i + A) = -(A * i * (2 * R) + (R * sq i) * R) := by
    rw [_root_.AxiomaticCircuits.shared_528_p09_diff_of_sq A (R * i + A)]
    have h_diff : A - (R * i + A) = -(R * i) := by
      rw [sub_eq_add_neg A (R * i + A), neg_add, add_comm (-(R * i)) (-A),
          ← add_assoc A (-A) (-(R * i)), add_neg_cancel, zero_add]
    have h_sum : A + (R * i + A) = R * i + A * 2 := by
      rw [add_comm (R * i) A, ← add_assoc A A (R * i), add_comm (A + A) (R * i),
          ← _root_.AxiomaticCircuits.shared_511_p05_mul_two A]
    rw [h_diff, h_sum, neg_mul]
    have h_inner_prod : (R * i) * (R * i + A * 2) = A * i * (2 * R) + (R * sq i) * R := by
      unfold sq
      have hp1 : (R * i) * (R * i) = (R * (i * i)) * R := by
        rw [mul_mul_mul_comm R i R i, mul_comm (R * R) (i * i),
            ← mul_assoc (i * i) R R, mul_comm (i * i) R]
      have hp2 : (R * i) * (A * 2) = (A * i) * (2 * R) := by
        calc (R * i) * (A * 2)
          _ = (R * A) * (i * 2) := mul_mul_mul_comm R i A 2
          _ = (A * R) * (2 * i) := by rw [mul_comm R A, mul_comm i 2]
          _ = (A * 2) * (R * i) := mul_mul_mul_comm A R 2 i
          _ = (A * i) * (2 * R) := by
              rw [mul_comm R i, mul_mul_mul_comm A 2 i R]
      rw [mul_add, hp1, hp2, add_comm]
    rw [h_inner_prod]
  have h_inner :
      -((Pi_C * i + G) + (R * sq i) / 2) =
        (sq A / (2 * R) - G) - (R * sq (i - i_opt)) / 2 := by
    apply eq_of_mul_right_cancel h2R_ne
    have h_l :
        (-((Pi_C * i + G) + (R * sq i) / 2)) * (2 * R) =
          -(A * i * (2 * R) + (R * sq i) * R) - G * (2 * R) := by
      rw [hPiC]
      show (-((A * i + G) + (R * sq i) / 2)) * (2 * R) =
           -(A * i * (2 * R) + (R * sq i) * R) - G * (2 * R)
      have hj : ((R * sq i) / 2) * (2 * R) = (R * sq i) * R := by
        rw [← mul_assoc ((R * sq i) / 2) 2 R, div_mul_cancel _ two_ne_zero]
      rw [neg_mul, add_mul, add_mul, hj,
          add_comm (A * i * (2 * R)) (G * (2 * R)),
          add_assoc (G * (2 * R)) (A * i * (2 * R)) ((R * sq i) * R),
          neg_add, add_comm (-(G * (2 * R))) _, ← sub_eq_add_neg]
    have h_r :
        ((sq A / (2 * R) - G) - (R * sq (i - i_opt)) / 2) * (2 * R) =
          -(A * i * (2 * R) + (R * sq i) * R) - G * (2 * R) := by
      rw [sub_mul, sub_mul, div_mul_cancel (sq A) h2R_ne, h_sq_shift]
      calc (sq A - G * (2 * R)) - sq (R * i + A)
        _ = (sq A + (-(G * (2 * R)))) + (-(sq (R * i + A))) := by
            rw [sub_eq_add_neg, sub_eq_add_neg]
        _ = (sq A + (-(sq (R * i + A)))) + (-(G * (2 * R))) := by
            rw [add_assoc (sq A) (-(G * (2 * R))) (-(sq (R * i + A))),
                add_comm (-(G * (2 * R))) (-(sq (R * i + A))),
                ← add_assoc (sq A) (-(sq (R * i + A))) (-(G * (2 * R)))]
        _ = (sq A - sq (R * i + A)) - G * (2 * R) := by
            rw [← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = -(A * i * (2 * R) + (R * sq i) * R) - G * (2 * R) := by rw [h_sq_diff]
    exact h_l.trans h_r.symm
  have h_id :
      teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i =
        Q_max - dt * ((R * sq (i - i_opt)) / 2) := by
    unfold teHeatColdAbsorbed teHeatCold Q_max
    calc -(dt * ((Pi_C * i + G) + (R * sq i) / 2))
      _ = dt * (-((Pi_C * i + G) + (R * sq i) / 2)) := (mul_neg dt _).symm
      _ = dt * ((sq A / (2 * R) - G) - (R * sq (i - i_opt)) / 2) := by rw [h_inner]
      _ = dt * (sq A / (2 * R) - G) - dt * ((R * sq (i - i_opt)) / 2) := mul_sub dt _ _
  have h_max_le : (0 : F) ≤ dt → teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i ≤ Q_max := by
    intro hdt
    apply hyst_sub_nonneg_iff.mp
    have h_gap :
        Q_max - teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i =
          dt * ((R * sq (i - i_opt)) / 2) := by
      rw [h_id, sub_eq_add_neg Q_max (Q_max - _),
          sub_eq_add_neg Q_max (dt * _), neg_add, neg_neg,
          ← add_assoc Q_max (-Q_max) _, add_neg_cancel, zero_add]
    rw [h_gap]
    exact mul_nonneg hdt (_root_.AxiomaticCircuits.shared_715_p05_div_nonneg (mul_nonneg (le_of_lt hR) (sq_nonneg _)) two_pos)
  refine ⟨h_id, h_max_le, ?_⟩
  intro hdt_pos hG_pos hQ_nn
  have hQmax_nn : (0 : F) ≤ Q_max := hyst_le_trans hQ_nn (h_max_le (le_of_lt hdt_pos))
  have h_bracket_nn : (0 : F) ≤ sq A / (2 * R) - G := by
    cases OrderedField.lt_trichotomy (sq A / (2 * R) - G) 0 with
    | inl hneg =>
      have h_prod_neg : Q_max < 0 := by
        unfold Q_max
        have hn : (0 : F) < -(sq A / (2 * R) - G) := neg_pos_of_neg hneg
        have hm : (0 : F) < dt * (-(sq A / (2 * R) - G)) := OrderedField.mul_pos hdt_pos hn
        rw [mul_neg] at hm
        have hlt := _root_.AxiomaticCircuits.shared_284_p08_neg_lt_zero_of_pos hm
        rw [neg_neg] at hlt
        exact hlt
      exact False.elim (hyst_not_lt_iff_le.mpr hQmax_nn h_prod_neg)
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq]
        exact le_refl 0
      | inr hpos => exact le_of_lt hpos
  have h2RG_pos : (0 : F) < 2 * R * G_th := OrderedField.mul_pos h2R_pos hG_pos
  have h2RG_ne : 2 * R * G_th ≠ 0 := ne_of_gt h2RG_pos
  have hG_ne : G_th ≠ 0 := ne_of_gt hG_pos
  have h_div_id :
      sq A / (2 * R * G_th) - (T_H - T_C) = (sq A / (2 * R) - G) / G_th := by
    apply eq_of_mul_right_cancel h2RG_ne
    have h1 :
        (sq A / (2 * R * G_th) - (T_H - T_C)) * (2 * R * G_th) =
          sq A - G * (2 * R) := by
      rw [sub_mul, div_mul_cancel (sq A) h2RG_ne]
      have hg_rew : (T_H - T_C) * (2 * R * G_th) = G * (2 * R) := by
        unfold G
        rw [mul_comm (2 * R) G_th, ← mul_assoc (T_H - T_C) G_th (2 * R),
            mul_comm (T_H - T_C) G_th]
      rw [hg_rew]
    have h2 :
        ((sq A / (2 * R) - G) / G_th) * (2 * R * G_th) =
          sq A - G * (2 * R) := by
      calc ((sq A / (2 * R) - G) / G_th) * (2 * R * G_th)
        _ = (((sq A / (2 * R) - G) / G_th) * G_th) * (2 * R) := by
            rw [mul_comm (2 * R) G_th, ← mul_assoc _ G_th (2 * R)]
        _ = (sq A / (2 * R) - G) * (2 * R) := by rw [div_mul_cancel _ hG_ne]
        _ = sq A - G * (2 * R) := by rw [sub_mul, div_mul_cancel (sq A) h2R_ne]
    exact h1.trans h2.symm
  apply hyst_sub_nonneg_iff.mp
  rw [h_div_id]
  exact _root_.AxiomaticCircuits.shared_715_p05_div_nonneg h_bracket_nn hG_pos

/-- **Theorem 29.7 (`emergent_jacobi_max_thermoelectric_power`)**:
    Emergent Jacobi Maximum Thermoelectric Power-Transfer Theorem (`W_max = dt * (alpha_S * ΔT)^2 / (4 * R)`):
    For `0 < R`, completing the square around matched-load current `i_mp := (alpha_S * (T_H - T_C)) / (2 * R)`
    proves:
    1. Exact variational generator-work decomposition:
       `teWorkGen dt R alpha_S T_H T_C i = dt * (sq (alpha_S * (T_H - T_C)) / (4 * R)) - dt * (R * sq (i - i_mp))`,
    2. Global maximum generated electrical work bound (`0 ≤ dt`):
       `teWorkGen dt R alpha_S T_H T_C i ≤ dt * (sq (alpha_S * (T_H - T_C)) / (4 * R))`,
    3. Exact attainment and half-open-circuit terminal voltage matching at `i = i_mp`:
       `teWorkGen dt R alpha_S T_H T_C i_mp = dt * (sq (alpha_S * (T_H - T_C)) / (4 * R))` and
       `teVoltage R alpha_S T_H T_C i_mp = -((alpha_S * (T_H - T_C)) / 2)`! -/
theorem emergent_jacobi_max_thermoelectric_power
    {alpha_S T_H T_C dt R : F} (i : F) (hR : (0 : F) < R) :
    let E := alpha_S * (T_H - T_C)
    let i_mp := E / (2 * R)
    let W_max := dt * (sq E / (4 * R))
    teWorkGen dt R alpha_S T_H T_C i = W_max - dt * (R * sq (i - i_mp)) ∧
    ((0 : F) ≤ dt → teWorkGen dt R alpha_S T_H T_C i ≤ W_max) ∧
    (teWorkGen dt R alpha_S T_H T_C i_mp = W_max ∧
      teVoltage R alpha_S T_H T_C i_mp = -(E / 2)) := by
  intro E i_mp W_max
  have h2R_pos : (0 : F) < 2 * R := OrderedField.mul_pos two_pos hR
  have h2R_ne : 2 * R ≠ 0 := ne_of_gt h2R_pos
  have h4R_pos : (0 : F) < 4 * R := OrderedField.mul_pos four_pos hR
  have h4R_ne : 4 * R ≠ 0 := ne_of_gt h4R_pos
  have h_id_all : ∀ j : F, teWorkGen dt R alpha_S T_H T_C j = W_max - dt * (R * sq (j - i_mp)) := by
    intro j
    have h_2R_shift : (2 * R) * (j - i_mp) = (2 * R) * j - E := by
      show (2 * R) * (j - E / (2 * R)) = (2 * R) * j - E
      rw [mul_sub, mul_div_cancel_left E h2R_ne]
    have h_4R_sq : (R * sq (j - i_mp)) * (4 * R) = sq ((2 * R) * j - E) := by
      have h_r4r : R * (4 * R) = (2 * R) * (2 * R) := by
        calc R * (4 * R)
          _ = (4 * R) * R := mul_comm R (4 * R)
          _ = ((2 * 2) * R) * R := by rw [← _root_.AxiomaticCircuits.shared_625_p09_two_mul_two]
          _ = (2 * 2) * (R * R) := mul_assoc (2 * 2) R R
          _ = (2 * R) * (2 * R) := mul_mul_mul_comm 2 2 R R
      calc (R * sq (j - i_mp)) * (4 * R)
        _ = (R * (4 * R)) * sq (j - i_mp) := by
            rw [mul_comm (R * sq (j - i_mp)) (4 * R),
                ← mul_assoc (4 * R) R (sq (j - i_mp)),
                mul_comm (4 * R) R]
        _ = ((2 * R) * (2 * R)) * ((j - i_mp) * (j - i_mp)) := by
            unfold sq
            rw [h_r4r]
        _ = ((2 * R) * (j - i_mp)) * ((2 * R) * (j - i_mp)) :=
            mul_mul_mul_comm (2 * R) (2 * R) (j - i_mp) (j - i_mp)
        _ = sq ((2 * R) * j - E) := by
            unfold sq
            rw [h_2R_shift]
    have h_inner : -((R * j - E) * j) = sq E / (4 * R) - R * sq (j - i_mp) := by
      apply eq_of_mul_right_cancel h4R_ne
      rw [sub_mul (sq E / (4 * R)) (R * sq (j - i_mp)) (4 * R),
          div_mul_cancel (sq E) h4R_ne, h_4R_sq, _root_.AxiomaticCircuits.shared_528_p09_diff_of_sq E ((2 * R) * j - E)]
      have h_sum : E + ((2 * R) * j - E) = (2 * R) * j := by
        rw [add_comm E ((2 * R) * j - E), sub_add_cancel]
      have h_diff : E - ((2 * R) * j - E) = -(2 * (R * j - E)) := by
        calc E - ((2 * R) * j - E)
          _ = E + (-((2 * R) * j - E)) := sub_eq_add_neg _ _
          _ = E + (E - (2 * R) * j) := by rw [neg_sub]
          _ = (E + E) - (2 * R) * j := by
              rw [sub_eq_add_neg E ((2 * R) * j), ← add_assoc E E _, ← sub_eq_add_neg]
          _ = 2 * E - 2 * (R * j) := by rw [← _root_.AxiomaticCircuits.shared_485_p06_two_mul E, mul_assoc 2 R j]
          _ = 2 * (E - R * j) := (mul_sub 2 E (R * j)).symm
          _ = 2 * (-(R * j - E)) := by rw [neg_sub]
          _ = -(2 * (R * j - E)) := mul_neg 2 (R * j - E)
      rw [h_sum, h_diff, neg_mul, neg_mul]
      have h_p : ((R * j - E) * j) * (4 * R) = (2 * (R * j - E)) * ((2 * R) * j) := by
        calc ((R * j - E) * j) * (4 * R)
          _ = ((R * j - E) * j) * ((2 * 2) * R) := by rw [← _root_.AxiomaticCircuits.shared_625_p09_two_mul_two]
          _ = ((R * j - E) * j) * (2 * (2 * R)) := by rw [mul_assoc 2 2 R]
          _ = ((R * j - E) * 2) * (j * (2 * R)) := mul_mul_mul_comm (R * j - E) j 2 (2 * R)
          _ = (2 * (R * j - E)) * ((2 * R) * j) := by
              rw [mul_comm (R * j - E) 2, mul_comm j (2 * R)]
      rw [h_p]
    unfold teWorkGen teVoltage W_max
    calc -(dt * ((R * j - E) * j))
      _ = dt * (-((R * j - E) * j)) := (mul_neg dt _).symm
      _ = dt * (sq E / (4 * R) - R * sq (j - i_mp)) := by rw [h_inner]
      _ = dt * (sq E / (4 * R)) - dt * (R * sq (j - i_mp)) := mul_sub dt _ _
  have h_id : teWorkGen dt R alpha_S T_H T_C i = W_max - dt * (R * sq (i - i_mp)) :=
    h_id_all i
  have h_le : (0 : F) ≤ dt → teWorkGen dt R alpha_S T_H T_C i ≤ W_max := by
    intro hdt
    apply hyst_sub_nonneg_iff.mp
    have h_gap : W_max - teWorkGen dt R alpha_S T_H T_C i = dt * (R * sq (i - i_mp)) := by
      rw [h_id, sub_eq_add_neg W_max (W_max - _),
          sub_eq_add_neg W_max (dt * _), neg_add, neg_neg,
          ← add_assoc W_max (-W_max) _, add_neg_cancel, zero_add]
    rw [h_gap]
    exact mul_nonneg hdt (mul_nonneg (le_of_lt hR) (sq_nonneg _))
  have h_att : teWorkGen dt R alpha_S T_H T_C i_mp = W_max := by
    have hsq0 : sq (0 : F) = 0 := by
      unfold sq
      exact mul_zero 0
    rw [h_id_all i_mp, sub_self, hsq0, mul_zero, mul_zero, sub_zero]
  have h_vmp : teVoltage R alpha_S T_H T_C i_mp = -(E / 2) := by
    unfold teVoltage
    have h_ri : R * i_mp = E / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      calc (R * (E / (2 * R))) * 2
        _ = (2 * R) * (E / (2 * R)) := by
            rw [mul_comm (R * _) 2, ← mul_assoc 2 R _]
        _ = E := mul_div_cancel_left E h2R_ne
        _ = (E / 2) * 2 := (div_mul_cancel E two_ne_zero).symm
    show R * i_mp - E = -(E / 2)
    rw [h_ri]
    calc E / 2 - E
      _ = E / 2 - (E / 2 + E / 2) := by rw [_root_.AxiomaticCircuits.shared_844_ecg_div_mul_two_half E]
      _ = (E / 2 + (-(E / 2))) + (-(E / 2)) := by
          rw [sub_eq_add_neg, neg_add, ← add_assoc]
      _ = -(E / 2) := by rw [add_neg_cancel, zero_add]
  exact ⟨h_id, h_le, ⟨h_att, h_vmp⟩⟩

end ThermoelectricKelvinOnsagerCarnotModule

/-! ## Module 30: Emergent 3D Staggered Maxwell Yee-Space Cohomology (`div3D ∘ curl3D = 0`), Magnetic Monopole Invariance, & 6-Field `Nx × Ny × Nz` 3D Volume Poynting Theorem -/

section ThreeDimMaxwellYeeSpaceModule

variable {F : Type u} [OrderedField F]




/-- Local helper: exact 3-term cyclic difference cancellation `((A - B) + (C - A)) + (B - C) = 0`. -/
theorem lortel_cyclic_three_sub_zero (A B C : F) :
    ((A - B) + (C - A)) + (B - C) = 0 := by
  rw [add_comm (A - B) (C - A), sub_add_sub_cancel C A B, sub_add_sub_cancel C B C, sub_self]

/-- Local helper: `(-a) - (-b) = -(a - b)` over `OrderedField F`. -/
theorem shared_20_neg_sub_neg (a b : F) : (-a) - (-b) = -(a - b) := by
  rw [sub_eq_add_neg (-a) (-b), neg_neg b, add_comm (-a) b, ← sub_eq_add_neg b a, neg_sub a b]

/-- Local helper: 3-component vector difference `((a1 + b1) + c1) - ((a0 + b0) + c0)`. -/
theorem lortel_three_sub_decomp (a1 b1 c1 a0 b0 c0 : F) :
    ((a1 + b1) + c1) - ((a0 + b0) + c0) = ((a1 - a0) + (b1 - b0)) + (c1 - c0) := by
  rw [← sub_add_sub_comm (a1 + b1) (a0 + b0) c1 c0,
      ← sub_add_sub_comm a1 a0 b1 b0]

/-- Local helper: 3-component pairwise sum zip `((d1 + d2) + d3) + ((q1 + q2) + q3)`. -/
theorem lortel_three_add_pair (d1 d2 d3 q1 q2 q3 : F) :
    ((d1 + d2) + d3) + ((q1 + q2) + q3) = ((d1 + q1) + (d2 + q2)) + (d3 + q3) := by
  rw [add_add_add_comm (d1 + d2) d3 (q1 + q2) q3,
      add_add_add_comm d1 d2 q1 q2]

/-! ### 30.1 Explicit 3D Staggered Maxwell Yee Operators & `div3D ∘ curl3D = 0` -/

/-- 3D staggered primal curl $x$-component `(∇ × E)_x = ∂_y E_z - ∂_z E_y` on `(x, y, z) : Nat³`. -/
def yee3dCurlX (Ey Ez : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Ez x (y + 1) z - Ez x y z) - (Ey x y (z + 1) - Ey x y z)

/-- 3D staggered primal curl $y$-component `(∇ × E)_y = ∂_z E_x - ∂_x E_z` on `(x, y, z) : Nat³`. -/
def yee3dCurlY (Ez Ex : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Ex x y (z + 1) - Ex x y z) - (Ez (x + 1) y z - Ez x y z)

/-- 3D staggered primal curl $z$-component `(∇ × E)_z = ∂_x E_y - ∂_y E_x` on `(x, y, z) : Nat³`. -/
def yee3dCurlZ (Ex Ey : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Ey (x + 1) y z - Ey x y z) - (Ex x (y + 1) z - Ex x y z)

/-- 3D staggered primal divergence `∇ · B = ∂_x B_x + ∂_y B_y + ∂_z B_z` on `(x, y, z) : Nat³`. -/
def yee3dDiv (Bx By Bz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  ((Bx (x + 1) y z - Bx x y z) + (By x (y + 1) z - By x y z)) + (Bz x y (z + 1) - Bz x y z)

/-- **Theorem 30.1 (`emergent_yee3d_div_curl_zero`)**:
    Exact 3D staggered Maxwell Yee-space cochain nilpotency (`div3D ∘ curl3D = 0`):
    For EVERY 3D discrete electric field `(Ex, Ey, Ez : Nat → Nat → Nat → F)` and EVERY voxel
    `(x, y, z : Nat)`, all 12 finite-difference terms in
    `yee3dDiv (yee3dCurlX Ey Ez) (yee3dCurlY Ez Ex) (yee3dCurlZ Ex Ey) x y z` cancel identically! -/
theorem emergent_yee3d_div_curl_zero
    (Ex Ey Ez : Nat → Nat → Nat → F) (x y z : Nat) :
    yee3dDiv (yee3dCurlX Ey Ez) (yee3dCurlY Ez Ex) (yee3dCurlZ Ex Ey) x y z = 0 := by
  unfold yee3dDiv yee3dCurlX yee3dCurlY yee3dCurlZ
  let dxyEz := (Ez (x + 1) (y + 1) z - Ez (x + 1) y z) - (Ez x (y + 1) z - Ez x y z)
  let dxzEy := (Ey (x + 1) y (z + 1) - Ey (x + 1) y z) - (Ey x y (z + 1) - Ey x y z)
  let dyzEx := (Ex x (y + 1) (z + 1) - Ex x (y + 1) z) - (Ex x y (z + 1) - Ex x y z)
  have h_bx :
      ((Ez (x + 1) (y + 1) z - Ez (x + 1) y z) - (Ey (x + 1) y (z + 1) - Ey (x + 1) y z)) -
      ((Ez x (y + 1) z - Ez x y z) - (Ey x y (z + 1) - Ey x y z)) =
        dxyEz - dxzEy :=
    _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm _ _ _ _
  have h_by :
      ((Ex x (y + 1) (z + 1) - Ex x (y + 1) z) - (Ez (x + 1) (y + 1) z - Ez x (y + 1) z)) -
      ((Ex x y (z + 1) - Ex x y z) - (Ez (x + 1) y z - Ez x y z)) =
        dyzEx - dxyEz := by
    rw [_root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm
          (Ex x (y + 1) (z + 1) - Ex x (y + 1) z)
          (Ez (x + 1) (y + 1) z - Ez x (y + 1) z)
          (Ex x y (z + 1) - Ex x y z)
          (Ez (x + 1) y z - Ez x y z),
        _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm
          (Ez (x + 1) (y + 1) z) (Ez x (y + 1) z) (Ez (x + 1) y z) (Ez x y z)]
  have h_bz :
      ((Ey (x + 1) y (z + 1) - Ey x y (z + 1)) - (Ex x (y + 1) (z + 1) - Ex x y (z + 1))) -
      ((Ey (x + 1) y z - Ey x y z) - (Ex x (y + 1) z - Ex x y z)) =
        dxzEy - dyzEx := by
    rw [_root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm
          (Ey (x + 1) y (z + 1) - Ey x y (z + 1))
          (Ex x (y + 1) (z + 1) - Ex x y (z + 1))
          (Ey (x + 1) y z - Ey x y z)
          (Ex x (y + 1) z - Ex x y z),
        _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm
          (Ey (x + 1) y (z + 1)) (Ey x y (z + 1)) (Ey (x + 1) y z) (Ey x y z),
        _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm
          (Ex x (y + 1) (z + 1)) (Ex x y (z + 1)) (Ex x (y + 1) z) (Ex x y z)]
  rw [h_bx, h_by, h_bz]
  exact lortel_cyclic_three_sub_zero dxyEz dxzEy dyzEx

/-- Local helper: linearity of `yee3dDiv` over vector field subtraction. -/
theorem lortel_yee3dDiv_sub
    (Ax1 Ay1 Az1 Ax0 Ay0 Az0 : Nat → Nat → Nat → F) (x y z : Nat) :
    yee3dDiv Ax1 Ay1 Az1 x y z - yee3dDiv Ax0 Ay0 Az0 x y z =
      yee3dDiv
        (fun i j k => Ax1 i j k - Ax0 i j k)
        (fun i j k => Ay1 i j k - Ay0 i j k)
        (fun i j k => Az1 i j k - Az0 i j k) x y z := by
  unfold yee3dDiv
  rw [lortel_three_sub_decomp,
      _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm (Ax1 (x + 1) y z) (Ax1 x y z) (Ax0 (x + 1) y z) (Ax0 x y z),
      _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm (Ay1 x (y + 1) z) (Ay1 x y z) (Ay0 x (y + 1) z) (Ay0 x y z),
      _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm (Az1 x y (z + 1)) (Az1 x y z) (Az0 x y (z + 1)) (Az0 x y z)]

/-! ### 30.2 Emergent 3D Magnetic Monopole Invariance & Dual Charge Continuity -/

/-- **Theorem 30.2a (`emergent_yee3d_magnetic_monopole_invariance`)**:
    If `(Bx1, By1, Bz1)` evolves from `(Bx0, By0, Bz0)` via 3D discrete Faraday induction
    `Bx1 x y z - Bx0 x y z = -(dt * yee3dCurlX Ey_bar Ez_bar x y z)` (and cyclic `By1`, `Bz1`)
    for ALL `x y z : Nat` — even in arbitrary inhomogeneous, anisotropic, nonlinear, saturating,
    or hysteretic 3D media! — then `yee3dDiv Bx1 By1 Bz1 x y z = yee3dDiv Bx0 By0 Bz0 x y z`
    identically, and hence `yee3dDiv Bx0 By0 Bz0 x y z = 0 → yee3dDiv Bx1 By1 Bz1 x y z = 0`
    for every time step `dt`! -/
theorem emergent_yee3d_magnetic_monopole_invariance
    (dt : F)
    (Bx0 By0 Bz0 Bx1 By1 Bz1 Ex_bar Ey_bar Ez_bar : Nat → Nat → Nat → F)
    (h_faraday_x : ∀ x y z : Nat, Bx1 x y z - Bx0 x y z = -(dt * yee3dCurlX Ey_bar Ez_bar x y z))
    (h_faraday_y : ∀ x y z : Nat, By1 x y z - By0 x y z = -(dt * yee3dCurlY Ez_bar Ex_bar x y z))
    (h_faraday_z : ∀ x y z : Nat, Bz1 x y z - Bz0 x y z = -(dt * yee3dCurlZ Ex_bar Ey_bar x y z))
    (x y z : Nat) :
    yee3dDiv Bx1 By1 Bz1 x y z = yee3dDiv Bx0 By0 Bz0 x y z ∧
    (yee3dDiv Bx0 By0 Bz0 x y z = 0 → yee3dDiv Bx1 By1 Bz1 x y z = 0) := by
  have h_diff_zero : yee3dDiv Bx1 By1 Bz1 x y z - yee3dDiv Bx0 By0 Bz0 x y z = 0 := by
    rw [lortel_yee3dDiv_sub Bx1 By1 Bz1 Bx0 By0 Bz0 x y z]
    unfold yee3dDiv
    dsimp only
    rw [h_faraday_x (x + 1) y z, h_faraday_x x y z,
        h_faraday_y x (y + 1) z, h_faraday_y x y z,
        h_faraday_z x y (z + 1), h_faraday_z x y z,
        _root_.AxiomaticCircuits.shared_20_neg_sub_neg, _root_.AxiomaticCircuits.shared_20_neg_sub_neg, _root_.AxiomaticCircuits.shared_20_neg_sub_neg,
        ← mul_sub dt (yee3dCurlX Ey_bar Ez_bar (x + 1) y z) (yee3dCurlX Ey_bar Ez_bar x y z),
        ← mul_sub dt (yee3dCurlY Ez_bar Ex_bar x (y + 1) z) (yee3dCurlY Ez_bar Ex_bar x y z),
        ← mul_sub dt (yee3dCurlZ Ex_bar Ey_bar x y (z + 1)) (yee3dCurlZ Ex_bar Ey_bar x y z),
        ← neg_add, ← neg_add, ← mul_add, ← mul_add]
    have h_dc := emergent_yee3d_div_curl_zero Ex_bar Ey_bar Ez_bar x y z
    unfold yee3dDiv at h_dc
    rw [h_dc, mul_zero, neg_zero]
  have h_eq : yee3dDiv Bx1 By1 Bz1 x y z = yee3dDiv Bx0 By0 Bz0 x y z :=
    sub_eq_zero_iff.mp h_diff_zero
  exact ⟨h_eq, fun h0 => h_eq.trans h0⟩

/-- **Theorem 30.2b (`emergent_yee3d_monopole_trajectory_invariance`)**:
    Multi-step `K : Nat` trajectory magnetic monopole invariance across arbitrary variable time steps
    `dt : Nat → F` and arbitrary inhomogeneous/nonlinear/hysteretic 3D media:
    `yee3dDiv (Bx K) (By K) (Bz K) x y z = yee3dDiv (Bx 0) (By 0) (Bz 0) x y z` for all `K`. -/
theorem emergent_yee3d_monopole_trajectory_invariance
    (K : Nat) (dt : Nat → F)
    (Bx By Bz Ex_bar Ey_bar Ez_bar : Nat → Nat → Nat → Nat → F)
    (h_faraday_x : ∀ k x y z : Nat,
      Bx (k + 1) x y z - Bx k x y z = -(dt k * yee3dCurlX (Ey_bar k) (Ez_bar k) x y z))
    (h_faraday_y : ∀ k x y z : Nat,
      By (k + 1) x y z - By k x y z = -(dt k * yee3dCurlY (Ez_bar k) (Ex_bar k) x y z))
    (h_faraday_z : ∀ k x y z : Nat,
      Bz (k + 1) x y z - Bz k x y z = -(dt k * yee3dCurlZ (Ex_bar k) (Ey_bar k) x y z))
    (x y z : Nat) :
    yee3dDiv (Bx K) (By K) (Bz K) x y z = yee3dDiv (Bx 0) (By 0) (Bz 0) x y z := by
  induction K with
  | zero => rfl
  | succ k ih =>
    have h_step :=
      (emergent_yee3d_magnetic_monopole_invariance (dt k)
        (Bx k) (By k) (Bz k) (Bx (k + 1)) (By (k + 1)) (Bz (k + 1))
        (Ex_bar k) (Ey_bar k) (Ez_bar k)
        (h_faraday_x k) (h_faraday_y k) (h_faraday_z k) x y z).1
    exact h_step.trans ih

/-- Staggered West-face shift along $x$: returns boundary sheet `h_W0 y z` at `x = 0` and
    interior field `H x y z` at `x + 1` (avoiding `Nat` truncated subtraction). -/
def yee3dShiftX {α : Type u} (h_W0 : Nat → Nat → α) (H : Nat → Nat → Nat → α) :
    Nat → Nat → Nat → α
  | 0,     y, z => h_W0 y z
  | x + 1, y, z => H x y z

/-- Staggered South-face shift along $y$: returns boundary sheet `h_S0 x z` at `y = 0` and
    interior field `H x y z` at `y + 1`. -/
def yee3dShiftY {α : Type u} (h_S0 : Nat → Nat → α) (H : Nat → Nat → Nat → α) :
    Nat → Nat → Nat → α
  | x, 0,     z => h_S0 x z
  | x, y + 1, z => H x y z

/-- Staggered Bottom-face shift along $z$: returns boundary sheet `h_B0 x y` at `z = 0` and
    interior field `H x y z` at `z + 1`. -/
def yee3dShiftZ {α : Type u} (h_B0 : Nat → Nat → α) (H : Nat → Nat → Nat → α) :
    Nat → Nat → Nat → α
  | x, y, 0     => h_B0 x y
  | x, y, z + 1 => H x y z

/-- 3D staggered dual (backward) curl $x$-component `(∇* × H)_x = ∂⁻_y H_z - ∂⁻_z H_y`. -/
def yee3dDualCurlX
    (Hz_S0 Hy_B0 : Nat → Nat → F) (Hy Hz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Hz x y z - yee3dShiftY Hz_S0 Hz x y z) - (Hy x y z - yee3dShiftZ Hy_B0 Hy x y z)

/-- 3D staggered dual (backward) curl $y$-component `(∇* × H)_y = ∂⁻_z H_x - ∂⁻_x H_z`. -/
def yee3dDualCurlY
    (Hx_B0 Hz_W0 : Nat → Nat → F) (Hz Hx : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Hx x y z - yee3dShiftZ Hx_B0 Hx x y z) - (Hz x y z - yee3dShiftX Hz_W0 Hz x y z)

/-- 3D staggered dual (backward) curl $z$-component `(∇* × H)_z = ∂⁻_x H_y - ∂⁻_y H_x`. -/
def yee3dDualCurlZ
    (Hy_W0 Hx_S0 : Nat → Nat → F) (Hx Hy : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  (Hy x y z - yee3dShiftX Hy_W0 Hy x y z) - (Hx x y z - yee3dShiftY Hx_S0 Hx x y z)

/-- 3D staggered dual (backward) vertex divergence `∇* · J = ∂⁻_x J_x + ∂⁻_y J_y + ∂⁻_z J_z`. -/
def yee3dDualDiv
    (Jx_W0 Jy_S0 Jz_B0 : Nat → Nat → F) (Jx Jy Jz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  ((Jx x y z - yee3dShiftX Jx_W0 Jx x y z) +
   (Jy x y z - yee3dShiftY Jy_S0 Jy x y z)) +
  (Jz x y z - yee3dShiftZ Jz_B0 Jz x y z)

/-- **Theorem 30.2c (`emergent_yee3d_dual_div_curl_zero`)**:
    Dual 3D staggered Yee cochain nilpotency (`divStar3D ∘ dualCurl3D = 0`) at every interior
    primal vertex `(x + 1, y + 1, z + 1)`. -/
theorem emergent_yee3d_dual_div_curl_zero
    (Jx_W0 Jy_S0 Jz_B0 Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (Hx Hy Hz : Nat → Nat → Nat → F) (x y z : Nat) :
    yee3dDualDiv Jx_W0 Jy_S0 Jz_B0
      (yee3dDualCurlX Hz_S0 Hy_B0 Hy Hz)
      (yee3dDualCurlY Hx_B0 Hz_W0 Hz Hx)
      (yee3dDualCurlZ Hy_W0 Hx_S0 Hx Hy)
      (x + 1) (y + 1) (z + 1) = 0 := by
  show (((Hz (x + 1) (y + 1) (z + 1) - Hz (x + 1) y (z + 1)) -
         (Hy (x + 1) (y + 1) (z + 1) - Hy (x + 1) (y + 1) z)) -
        ((Hz x (y + 1) (z + 1) - Hz x y (z + 1)) -
         (Hy x (y + 1) (z + 1) - Hy x (y + 1) z)) +
        (((Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) (y + 1) z) -
          (Hz (x + 1) (y + 1) (z + 1) - Hz x (y + 1) (z + 1))) -
         ((Hx (x + 1) y (z + 1) - Hx (x + 1) y z) -
          (Hz (x + 1) y (z + 1) - Hz x y (z + 1))))) +
       (((Hy (x + 1) (y + 1) (z + 1) - Hy x (y + 1) (z + 1)) -
         (Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) y (z + 1))) -
        ((Hy (x + 1) (y + 1) z - Hy x (y + 1) z) -
         (Hx (x + 1) (y + 1) z - Hx (x + 1) y z))) = 0
  let dxyHz :=
    (Hz (x + 1) (y + 1) (z + 1) - Hz (x + 1) y (z + 1)) -
    (Hz x (y + 1) (z + 1) - Hz x y (z + 1))
  let dxzHy :=
    (Hy (x + 1) (y + 1) (z + 1) - Hy (x + 1) (y + 1) z) -
    (Hy x (y + 1) (z + 1) - Hy x (y + 1) z)
  let dyzHx :=
    (Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) (y + 1) z) -
    (Hx (x + 1) y (z + 1) - Hx (x + 1) y z)
  have h1 :
      ((Hz (x + 1) (y + 1) (z + 1) - Hz (x + 1) y (z + 1)) -
       (Hy (x + 1) (y + 1) (z + 1) - Hy (x + 1) (y + 1) z)) -
      ((Hz x (y + 1) (z + 1) - Hz x y (z + 1)) -
       (Hy x (y + 1) (z + 1) - Hy x (y + 1) z)) = dxyHz - dxzHy :=
    _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm _ _ _ _
  have h2 :
      ((Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) (y + 1) z) -
       (Hz (x + 1) (y + 1) (z + 1) - Hz x (y + 1) (z + 1))) -
      ((Hx (x + 1) y (z + 1) - Hx (x + 1) y z) -
       (Hz (x + 1) y (z + 1) - Hz x y (z + 1))) = dyzHx - dxyHz := by
    rw [_root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm
          (Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) (y + 1) z)
          (Hz (x + 1) (y + 1) (z + 1) - Hz x (y + 1) (z + 1))
          (Hx (x + 1) y (z + 1) - Hx (x + 1) y z)
          (Hz (x + 1) y (z + 1) - Hz x y (z + 1)),
        _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm
          (Hz (x + 1) (y + 1) (z + 1)) (Hz x (y + 1) (z + 1))
          (Hz (x + 1) y (z + 1)) (Hz x y (z + 1))]
  have h3 :
      ((Hy (x + 1) (y + 1) (z + 1) - Hy x (y + 1) (z + 1)) -
       (Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) y (z + 1))) -
      ((Hy (x + 1) (y + 1) z - Hy x (y + 1) z) -
       (Hx (x + 1) (y + 1) z - Hx (x + 1) y z)) = dxzHy - dyzHx := by
    rw [_root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm
          (Hy (x + 1) (y + 1) (z + 1) - Hy x (y + 1) (z + 1))
          (Hx (x + 1) (y + 1) (z + 1) - Hx (x + 1) y (z + 1))
          (Hy (x + 1) (y + 1) z - Hy x (y + 1) z)
          (Hx (x + 1) (y + 1) z - Hx (x + 1) y z),
        _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm
          (Hy (x + 1) (y + 1) (z + 1)) (Hy x (y + 1) (z + 1))
          (Hy (x + 1) (y + 1) z) (Hy x (y + 1) z),
        _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm
          (Hx (x + 1) (y + 1) (z + 1)) (Hx (x + 1) y (z + 1))
          (Hx (x + 1) (y + 1) z) (Hx (x + 1) y z)]
  rw [h1, h2, h3]
  exact lortel_cyclic_three_sub_zero dxyHz dxzHy dyzHx

/-- **Theorem 30.2d (`emergent_yee3d_charge_continuity`)**:
    From 3D discrete Ampère-Maxwell (`dD + dt * J = dt * dualCurl3D H`) and 3D discrete Coulomb-Gauss
    (`drho = dualDiv3D dD`) alone, local 3D discrete charge continuity
    `drho (x + 1) (y + 1) (z + 1) + dt * div3D_J (x + 1) (y + 1) (z + 1) = 0` emerges identically! -/
theorem emergent_yee3d_charge_continuity
    (dt : F)
    (dDx_W0 dDy_S0 dDz_B0 Jx_W0 Jy_S0 Jz_B0
     Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (dDx dDy dDz Jx Jy Jz Hx Hy Hz drho : Nat → Nat → Nat → F)
    (h_ampere_x : ∀ u v w : Nat,
      dDx u v w + dt * Jx u v w = dt * yee3dDualCurlX Hz_S0 Hy_B0 Hy Hz u v w)
    (h_ampere_y : ∀ u v w : Nat,
      dDy u v w + dt * Jy u v w = dt * yee3dDualCurlY Hx_B0 Hz_W0 Hz Hx u v w)
    (h_ampere_z : ∀ u v w : Nat,
      dDz u v w + dt * Jz u v w = dt * yee3dDualCurlZ Hy_W0 Hx_S0 Hx Hy u v w)
    (h_gauss : ∀ u v w : Nat,
      drho u v w = yee3dDualDiv dDx_W0 dDy_S0 dDz_B0 dDx dDy dDz u v w)
    (x y z : Nat) :
    drho (x + 1) (y + 1) (z + 1) +
      dt * yee3dDualDiv Jx_W0 Jy_S0 Jz_B0 Jx Jy Jz (x + 1) (y + 1) (z + 1) = 0 := by
  rw [h_gauss (x + 1) (y + 1) (z + 1)]
  show (((dDx (x + 1) (y + 1) (z + 1) - dDx x (y + 1) (z + 1)) +
         (dDy (x + 1) (y + 1) (z + 1) - dDy (x + 1) y (z + 1))) +
        (dDz (x + 1) (y + 1) (z + 1) - dDz (x + 1) (y + 1) z)) +
       dt * (((Jx (x + 1) (y + 1) (z + 1) - Jx x (y + 1) (z + 1)) +
              (Jy (x + 1) (y + 1) (z + 1) - Jy (x + 1) y (z + 1))) +
             (Jz (x + 1) (y + 1) (z + 1) - Jz (x + 1) (y + 1) z)) = 0
  rw [mul_add dt, mul_add dt,
      mul_sub dt, mul_sub dt, mul_sub dt,
      lortel_three_add_pair,
      sub_add_sub_comm (dDx (x + 1) (y + 1) (z + 1)) (dDx x (y + 1) (z + 1))
        (dt * Jx (x + 1) (y + 1) (z + 1)) (dt * Jx x (y + 1) (z + 1)),
      sub_add_sub_comm (dDy (x + 1) (y + 1) (z + 1)) (dDy (x + 1) y (z + 1))
        (dt * Jy (x + 1) (y + 1) (z + 1)) (dt * Jy (x + 1) y (z + 1)),
      sub_add_sub_comm (dDz (x + 1) (y + 1) (z + 1)) (dDz (x + 1) (y + 1) z)
        (dt * Jz (x + 1) (y + 1) (z + 1)) (dt * Jz (x + 1) (y + 1) z),
      h_ampere_x (x + 1) (y + 1) (z + 1), h_ampere_x x (y + 1) (z + 1),
      h_ampere_y (x + 1) (y + 1) (z + 1), h_ampere_y (x + 1) y (z + 1),
      h_ampere_z (x + 1) (y + 1) (z + 1), h_ampere_z (x + 1) (y + 1) z,
      ← mul_sub dt, ← mul_sub dt, ← mul_sub dt,
      ← mul_add dt, ← mul_add dt]
  have h_dual :=
    emergent_yee3d_dual_div_curl_zero
      Jx_W0 Jy_S0 Jz_B0 Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 Hx Hy Hz x y z
  unfold yee3dDualDiv at h_dual
  change dt *
    (((yee3dDualCurlX Hz_S0 Hy_B0 Hy Hz (x + 1) (y + 1) (z + 1) -
       yee3dShiftX Jx_W0 (yee3dDualCurlX Hz_S0 Hy_B0 Hy Hz) (x + 1) (y + 1) (z + 1)) +
      (yee3dDualCurlY Hx_B0 Hz_W0 Hz Hx (x + 1) (y + 1) (z + 1) -
       yee3dShiftY Jy_S0 (yee3dDualCurlY Hx_B0 Hz_W0 Hz Hx) (x + 1) (y + 1) (z + 1))) +
     (yee3dDualCurlZ Hy_W0 Hx_S0 Hx Hy (x + 1) (y + 1) (z + 1) -
      yee3dShiftZ Jz_B0 (yee3dDualCurlZ Hy_W0 Hx_S0 Hx Hy) (x + 1) (y + 1) (z + 1))) = 0
  rw [h_dual, mul_zero]

/-! ### 30.3 3D Yee Cell Weber-Kohlrausch Transverse-Aspect Cancellation -/

/-- Local helper: transverse geometric aspect cancellation `((a * c) / b) * ((c * b) / a) = sq c`. -/
theorem lortel_aspect_cancel {a b : F} (c : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a * c) / b) * ((c * b) / a) = sq c := by
  have h1 : (a * c) / b = (a * inv b) * c := by
    rw [div_eq_mul_inv, mul_assoc a c (inv b), mul_comm c (inv b), ← mul_assoc]
  have h2 : (c * b) / a = (inv a * b) * c := by
    rw [div_eq_mul_inv, mul_comm c b, mul_comm (b * c) (inv a), ← mul_assoc (inv a) b c]
  rw [h1, h2,
      mul_mul_mul_comm (a * inv b) c (inv a * b) c,
      mul_mul_mul_comm a (inv b) (inv a) b,
      mul_inv_cancel ha, inv_mul_cancel hb, one_mul, one_mul]
  rfl

/-- **Theorem 30.3a (`yee3d_cubic_cell_weber_kohlrausch_scaling`)**:
    For a 3D staggered Maxwell Yee cell `dx × dy × dz` (`0 < dx, 0 < dy, 0 < dz`) with magnetic
    permeability `0 < mu0` and dielectric permittivity `0 < eps`, edge capacitance
    `Cx := eps * ((dy * dz) / dx)` and dual face inductance `Ly := mu0 * ((dz * dx) / dy)` satisfy:
    - `0 < Cx` and `0 < Ly`,
    - Exact 3D Weber-Kohlrausch transverse area/aspect cancellation
      `Cx * Ly = (mu0 * eps) * sq dz` (proving 3D wave speed squared `(mu0 * eps)⁻¹` is strictly
      invariant to transverse cell aspect ratio!),
    - `0 < (mu0 * eps) * sq dz` and strictly positive squared 3D cell surge impedance `0 < Ly / Cx`. -/
theorem yee3d_cubic_cell_weber_kohlrausch_scaling
    {mu0 eps dx dy dz : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps)
    (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) (h_dz : (0 : F) < dz) :
    let Cx := eps * ((dy * dz) / dx)
    let Ly := mu0 * ((dz * dx) / dy)
    (0 : F) < Cx ∧
    (0 : F) < Ly ∧
    Cx * Ly = (mu0 * eps) * sq dz ∧
    (0 : F) < (mu0 * eps) * sq dz ∧
    (0 : F) < Ly / Cx := by
  intro Cx Ly
  have hdx_ne : dx ≠ 0 := ne_of_gt h_dx
  have hdy_ne : dy ≠ 0 := ne_of_gt h_dy
  have hdz_ne : dz ≠ 0 := ne_of_gt h_dz
  have hCx : (0 : F) < Cx :=
    OrderedField.mul_pos h_eps (div_pos (OrderedField.mul_pos h_dy h_dz) h_dx)
  have hLy : (0 : F) < Ly :=
    OrderedField.mul_pos h_mu0 (div_pos (OrderedField.mul_pos h_dz h_dx) h_dy)
  have h_wk : Cx * Ly = (mu0 * eps) * sq dz := by
    show (eps * ((dy * dz) / dx)) * (mu0 * ((dz * dx) / dy)) = (mu0 * eps) * sq dz
    rw [mul_mul_mul_comm eps ((dy * dz) / dx) mu0 ((dz * dx) / dy),
        mul_comm eps mu0,
        lortel_aspect_cancel dz hdy_ne hdx_ne]
  have h_prod_pos : (0 : F) < (mu0 * eps) * sq dz :=
    OrderedField.mul_pos (OrderedField.mul_pos h_mu0 h_eps) (sq_pos_of_ne_zero hdz_ne)
  have h_z_pos : (0 : F) < Ly / Cx := div_pos hLy hCx
  exact ⟨hCx, hLy, h_wk, h_prod_pos, h_z_pos⟩

/-- **Theorem 30.3b (`yee3d_six_component_lc_pos_and_isotropy`)**:
    All 6 rectangular 3D Yee voxel reactive parameters `(Cx, Cy, Cz, Lx, Ly, Lz)` are strictly
    positive and obey cyclic 3-axis Weber-Kohlrausch transit-time scaling along $x, y, z$. -/
theorem yee3d_six_component_lc_pos_and_isotropy
    {mu0 eps dx dy dz : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps)
    (h_dx : (0 : F) < dx) (h_dy : (0 : F) < dy) (h_dz : (0 : F) < dz) :
    let Cx := eps * ((dy * dz) / dx)
    let Cy := eps * ((dz * dx) / dy)
    let Cz := eps * ((dx * dy) / dz)
    let Lx := mu0 * ((dy * dz) / dx)
    let Ly := mu0 * ((dz * dx) / dy)
    let Lz := mu0 * ((dx * dy) / dz)
    ((0 : F) < Cx ∧ (0 : F) < Cy ∧ (0 : F) < Cz ∧
     (0 : F) < Lx ∧ (0 : F) < Ly ∧ (0 : F) < Lz) ∧
    (Cx * Ly = (mu0 * eps) * sq dz ∧
     Cy * Lz = (mu0 * eps) * sq dx ∧
     Cz * Lx = (mu0 * eps) * sq dy) := by
  intro Cx Cy Cz Lx Ly Lz
  have h1 := yee3d_cubic_cell_weber_kohlrausch_scaling h_mu0 h_eps h_dx h_dy h_dz
  have h2 := yee3d_cubic_cell_weber_kohlrausch_scaling h_mu0 h_eps h_dy h_dz h_dx
  have h3 := yee3d_cubic_cell_weber_kohlrausch_scaling h_mu0 h_eps h_dz h_dx h_dy
  exact ⟨⟨h1.1, h2.1, h3.1, h3.2.1, h1.2.1, h2.2.1⟩, ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩⟩

/-! ### 30.4 6-Field 3D Yee Voxel Energy & Discrete 6-Face `E × H` Poynting Identity -/

/-- Total 6-field electromagnetic energy stored in a single 3D staggered Maxwell Yee voxel:
    `E_voxel = (Cx Ex² + Cy Ey² + Cz Ez²) / 2 + (Lx Hx² + Ly Hy² + Lz Hz²) / 2`. -/
def yee3dVoxelEnergy (Cx Cy Cz Lx Ly Lz Ex Ey Ez Hx Hy Hz : F) : F :=
  (((Cx * sq Ex) / 2 + (Cy * sq Ey) / 2) + (Cz * sq Ez) / 2) +
  (((Lx * sq Hx) / 2 + (Ly * sq Hy) / 2) + (Lz * sq Hz) / 2)

/-- Local helper: single magnetic-axis Implicit-Midpoint Faraday work decomposition. -/
theorem lortel_faraday_axis_step
    (L dt H0 H1 H_bar Ea Ea_up Eb Eb_up : F)
    (h_mid : H_bar = (H0 + H1) / (1 + 1))
    (h_faraday : L * (H1 - H0) = -(dt * ((Ea_up - Ea) - (Eb_up - Eb)))) :
    (L * sq H1) / 2 - (L * sq H0) / 2 =
      dt * ((Ea * H_bar - Ea_up * H_bar) + (Eb_up * H_bar - Eb * H_bar)) := by
  have h_mid2 : (H1 + H0) / 2 = H_bar := by
    show (H1 + H0) / (1 + 1) = H_bar
    rw [add_comm H1 H0]
    exact h_mid.symm
  have h_curl_flip :
      -((Ea_up - Ea) - (Eb_up - Eb)) = (Ea - Ea_up) + (Eb_up - Eb) := by
    rw [neg_sub (Ea_up - Ea) (Eb_up - Eb),
        sub_eq_add_neg (Eb_up - Eb) (Ea_up - Ea),
        neg_sub Ea_up Ea,
        add_comm (Eb_up - Eb) (Ea - Ea_up)]
  calc (L * sq H1) / 2 - (L * sq H0) / 2
    _ = L * (H1 - H0) * ((H1 + H0) / 2) := midpoint_quadratic_diff L H1 H0
    _ = (-(dt * ((Ea_up - Ea) - (Eb_up - Eb)))) * H_bar := by rw [h_mid2, h_faraday]
    _ = (dt * (-((Ea_up - Ea) - (Eb_up - Eb)))) * H_bar := by rw [← mul_neg]
    _ = dt * ((-((Ea_up - Ea) - (Eb_up - Eb))) * H_bar) := mul_assoc dt _ H_bar
    _ = dt * (((Ea - Ea_up) + (Eb_up - Eb)) * H_bar) := by rw [h_curl_flip]
    _ = dt * ((Ea * H_bar - Ea_up * H_bar) + (Eb_up * H_bar - Eb * H_bar)) := by
        rw [add_mul, sub_mul, sub_mul]

/-- Local helper: single electric-axis Implicit-Midpoint Ampère-Maxwell + Ohm + port work decomposition. -/
theorem lortel_ampere_axis_step
    (C G dt E0 E1 E_bar Ha Ha_dn Hb Hb_dn J_port : F)
    (h_mid : E_bar = (E0 + E1) / (1 + 1))
    (h_ampere : C * (E1 - E0) = dt * (((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port - G * E_bar)) :
    ((C * sq E1) / 2 - (C * sq E0) / 2) + dt * (G * sq E_bar) =
      dt * ((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) +
        dt * (E_bar * J_port) := by
  have h_mid2 : (E1 + E0) / 2 = E_bar := by
    show (E1 + E0) / (1 + 1) = E_bar
    rw [add_comm E1 E0]
    exact h_mid.symm
  have h_dual_curl :
      (Ha - Ha_dn) - (Hb - Hb_dn) = (Ha - Ha_dn) + (Hb_dn - Hb) := by
    rw [sub_eq_add_neg (Ha - Ha_dn) (Hb - Hb_dn), neg_sub Hb Hb_dn]
  have h_mul :
      (((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port) * E_bar =
        ((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) + E_bar * J_port := by
    rw [h_dual_curl, mul_comm _ E_bar, mul_add, mul_add, mul_sub, mul_sub]
  have h_diff :
      (C * sq E1) / 2 - (C * sq E0) / 2 =
        (dt * ((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) +
          dt * (E_bar * J_port)) - dt * (G * sq E_bar) := by
    calc (C * sq E1) / 2 - (C * sq E0) / 2
      _ = C * (E1 - E0) * ((E1 + E0) / 2) := midpoint_quadratic_diff C E1 E0
      _ = (dt * ((((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port) - G * E_bar)) * E_bar := by
          rw [h_mid2, h_ampere]
      _ = dt * (((((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port) - G * E_bar) * E_bar) :=
          mul_assoc dt _ E_bar
      _ = dt * ((((Ha - Ha_dn) - (Hb - Hb_dn)) + J_port) * E_bar - (G * E_bar) * E_bar) := by
          rw [sub_mul]
      _ = dt * ((((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) +
                  E_bar * J_port) - G * sq E_bar) := by
          rw [h_mul, mul_assoc G E_bar E_bar]
          rfl
      _ = (dt * ((E_bar * Ha - E_bar * Ha_dn) + (E_bar * Hb_dn - E_bar * Hb)) +
            dt * (E_bar * J_port)) - dt * (G * sq E_bar) := by
          rw [mul_sub, mul_add]
  rw [h_diff, sub_add_cancel]

/-- Local helper: interior voxel `E × H` cross-term cancellation into opposite face Poynting fluxes. -/
theorem lortel_face_poynting_pair (a m b c n d : F) :
    ((a - m) + (m - b)) + ((n - c) + (d - n)) = (a - c) - (b - d) := by
  rw [sub_add_sub_cancel a m b,
      add_comm (n - c) (d - n),
      sub_add_sub_cancel d n c,
      ← neg_sub c d,
      ← sub_eq_add_neg (a - b) (c - d),
      _root_.AxiomaticCircuits.shared_928_sub_sub_sub_comm a b c d]

/-- Local helper: 12-term Fubini grouping of the 6 Ampère and 6 Faraday curl-product terms
    into the 3 spatial face-normal axes ($x$, $y$, $z$). -/
theorem lortel_rearrange_twelve (a1 a2 a3 a4 a5 a6 f1 f2 f3 f4 f5 f6 : F) :
    (((a1 + a2) + (a3 + a4)) + (a5 + a6)) + (((f1 + f2) + (f3 + f4)) + (f5 + f6)) =
      (((a4 + f5) + (a5 + f4)) + ((a6 + f1) + (a1 + f6))) + ((a2 + f3) + (a3 + f2)) := by
  repeat rw [add_assoc]
  rw [_root_.AxiomaticCircuits.shared_173_add_left_comm a3 a4,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a2 a4,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a1 a4,
      _root_.AxiomaticCircuits.shared_173_add_left_comm f4 f5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm f3 f5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm f2 f5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm f1 f5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a6 f5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a5 f5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a3 f5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a2 f5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a1 f5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a3 a5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a2 a5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a1 a5,
      _root_.AxiomaticCircuits.shared_173_add_left_comm f3 f4,
      _root_.AxiomaticCircuits.shared_173_add_left_comm f2 f4,
      _root_.AxiomaticCircuits.shared_173_add_left_comm f1 f4,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a6 f4,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a3 f4,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a2 f4,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a1 f4,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a3 a6,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a2 a6,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a1 a6,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a3 f1,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a2 f1,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a1 f1,
      add_comm f3 f6,
      _root_.AxiomaticCircuits.shared_173_add_left_comm f2 f6,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a3 f6,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a2 f6,
      add_comm f2 f3,
      _root_.AxiomaticCircuits.shared_173_add_left_comm a3 f3]

/-- **Theorem 30.4 (`emergent_yee3d_voxel_poynting_step`)**:
    From ONLY the 3 discrete Implicit-Midpoint Faraday induction equations and 3 discrete
    Implicit-Midpoint Ampère-Maxwell + Ohm + port-current equations on a single 6-component
    staggered 3D Maxwell Yee voxel `(Cx, Cy, Cz, Lx, Ly, Lz, Gx, Gy, Gz, dt)`:
    - `Lx * (Hx1 - Hx0) = -(dt * ((Ez_N - Ez_bar) - (Ey_T - Ey_bar)))`
    - `Ly * (Hy1 - Hy0) = -(dt * ((Ex_T - Ex_bar) - (Ez_E - Ez_bar)))`
    - `Lz * (Hz1 - Hz0) = -(dt * ((Ey_E - Ey_bar) - (Ex_N - Ex_bar)))`
    - `Cx * (Ex1 - Ex0) = dt * (((Hz_bar - Hz_S) - (Hy_bar - Hy_B)) + Jx_port - Gx * Ex_bar)`
    - `Cy * (Ey1 - Ey0) = dt * (((Hx_bar - Hx_B) - (Hz_bar - Hz_W)) + Jy_port - Gy * Ey_bar)`
    - `Cz * (Ez1 - Ez0) = dt * (((Hy_bar - Hy_W) - (Hx_bar - Hx_S)) + Jz_port - Gz * Ez_bar)`
    all 6 interior `E_bar × H_bar` cross-products cancel identically, leaving the exact 6-face
    discrete 3D Poynting vector (`S = E × H`) divergence identity:
      `(E_vox_1 - E_vox_0) + Q_vox_joule =`
      `  dt * (((Sx_W - Sx_E) + (Sy_S - Sy_N)) + (Sz_B - Sz_T)) + W_vox_port`! -/
theorem emergent_yee3d_voxel_poynting_step
    (Cx Cy Cz Lx Ly Lz Gx Gy Gz dt
     Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
     Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
     Ey_E Ez_E Ez_N Ex_N Ex_T Ey_T
     Hy_W Hz_W Hz_S Hx_S Hx_B Hy_B
     Jx_port Jy_port Jz_port : F)
    (h_Ex_bar : Ex_bar = (Ex0 + Ex1) / (1 + 1))
    (h_Ey_bar : Ey_bar = (Ey0 + Ey1) / (1 + 1))
    (h_Ez_bar : Ez_bar = (Ez0 + Ez1) / (1 + 1))
    (h_Hx_bar : Hx_bar = (Hx0 + Hx1) / (1 + 1))
    (h_Hy_bar : Hy_bar = (Hy0 + Hy1) / (1 + 1))
    (h_Hz_bar : Hz_bar = (Hz0 + Hz1) / (1 + 1))
    (h_faraday_x : Lx * (Hx1 - Hx0) = -(dt * ((Ez_N - Ez_bar) - (Ey_T - Ey_bar))))
    (h_faraday_y : Ly * (Hy1 - Hy0) = -(dt * ((Ex_T - Ex_bar) - (Ez_E - Ez_bar))))
    (h_faraday_z : Lz * (Hz1 - Hz0) = -(dt * ((Ey_E - Ey_bar) - (Ex_N - Ex_bar))))
    (h_ampere_x : Cx * (Ex1 - Ex0) = dt * (((Hz_bar - Hz_S) - (Hy_bar - Hy_B)) + Jx_port - Gx * Ex_bar))
    (h_ampere_y : Cy * (Ey1 - Ey0) = dt * (((Hx_bar - Hx_B) - (Hz_bar - Hz_W)) + Jy_port - Gy * Ey_bar))
    (h_ampere_z : Cz * (Ez1 - Ez0) = dt * (((Hy_bar - Hy_W) - (Hx_bar - Hx_S)) + Jz_port - Gz * Ez_bar)) :
    let E_vox_0 := yee3dVoxelEnergy Cx Cy Cz Lx Ly Lz Ex0 Ey0 Ez0 Hx0 Hy0 Hz0
    let E_vox_1 := yee3dVoxelEnergy Cx Cy Cz Lx Ly Lz Ex1 Ey1 Ez1 Hx1 Hy1 Hz1
    let Q_vox_joule := dt * ((Gx * sq Ex_bar + Gy * sq Ey_bar) + Gz * sq Ez_bar)
    let Sx_W := Ey_bar * Hz_W - Ez_bar * Hy_W
    let Sx_E := Ey_E * Hz_bar - Ez_E * Hy_bar
    let Sy_S := Ez_bar * Hx_S - Ex_bar * Hz_S
    let Sy_N := Ez_N * Hx_bar - Ex_N * Hz_bar
    let Sz_B := Ex_bar * Hy_B - Ey_bar * Hx_B
    let Sz_T := Ex_T * Hy_bar - Ey_T * Hx_bar
    let W_vox_port := dt * ((Ex_bar * Jx_port + Ey_bar * Jy_port) + Ez_bar * Jz_port)
    (E_vox_1 - E_vox_0) + Q_vox_joule =
      dt * (((Sx_W - Sx_E) + (Sy_S - Sy_N)) + (Sz_B - Sz_T)) + W_vox_port := by
  intro E_vox_0 E_vox_1 Q_vox_joule Sx_W Sx_E Sy_S Sy_N Sz_B Sz_T W_vox_port
  let dCx := (Cx * sq Ex1) / 2 - (Cx * sq Ex0) / 2
  let dCy := (Cy * sq Ey1) / 2 - (Cy * sq Ey0) / 2
  let dCz := (Cz * sq Ez1) / 2 - (Cz * sq Ez0) / 2
  let dLx := (Lx * sq Hx1) / 2 - (Lx * sq Hx0) / 2
  let dLy := (Ly * sq Hy1) / 2 - (Ly * sq Hy0) / 2
  let dLz := (Lz * sq Hz1) / 2 - (Lz * sq Hz0) / 2
  let qx := Gx * sq Ex_bar
  let qy := Gy * sq Ey_bar
  let qz := Gz * sq Ez_bar
  let a1 := Ex_bar * Hz_bar - Ex_bar * Hz_S
  let a2 := Ex_bar * Hy_B - Ex_bar * Hy_bar
  let a3 := Ey_bar * Hx_bar - Ey_bar * Hx_B
  let a4 := Ey_bar * Hz_W - Ey_bar * Hz_bar
  let a5 := Ez_bar * Hy_bar - Ez_bar * Hy_W
  let a6 := Ez_bar * Hx_S - Ez_bar * Hx_bar
  let f1 := Ez_bar * Hx_bar - Ez_N * Hx_bar
  let f2 := Ey_T * Hx_bar - Ey_bar * Hx_bar
  let f3 := Ex_bar * Hy_bar - Ex_T * Hy_bar
  let f4 := Ez_E * Hy_bar - Ez_bar * Hy_bar
  let f5 := Ey_bar * Hz_bar - Ey_E * Hz_bar
  let f6 := Ex_N * Hz_bar - Ex_bar * Hz_bar
  have hFx : dLx = dt * (f1 + f2) :=
    lortel_faraday_axis_step Lx dt Hx0 Hx1 Hx_bar Ez_bar Ez_N Ey_bar Ey_T h_Hx_bar h_faraday_x
  have hFy : dLy = dt * (f3 + f4) :=
    lortel_faraday_axis_step Ly dt Hy0 Hy1 Hy_bar Ex_bar Ex_T Ez_bar Ez_E h_Hy_bar h_faraday_y
  have hFz : dLz = dt * (f5 + f6) :=
    lortel_faraday_axis_step Lz dt Hz0 Hz1 Hz_bar Ey_bar Ey_E Ex_bar Ex_N h_Hz_bar h_faraday_z
  have hAx : dCx + dt * qx = dt * (a1 + a2) + dt * (Ex_bar * Jx_port) :=
    lortel_ampere_axis_step Cx Gx dt Ex0 Ex1 Ex_bar Hz_bar Hz_S Hy_bar Hy_B Jx_port h_Ex_bar h_ampere_x
  have hAy : dCy + dt * qy = dt * (a3 + a4) + dt * (Ey_bar * Jy_port) :=
    lortel_ampere_axis_step Cy Gy dt Ey0 Ey1 Ey_bar Hx_bar Hx_B Hz_bar Hz_W Jy_port h_Ey_bar h_ampere_y
  have hAz : dCz + dt * qz = dt * (a5 + a6) + dt * (Ez_bar * Jz_port) :=
    lortel_ampere_axis_step Cz Gz dt Ez0 Ez1 Ez_bar Hy_bar Hy_W Hx_bar Hx_S Jz_port h_Ez_bar h_ampere_z
  have h_ediff : E_vox_1 - E_vox_0 = ((dCx + dCy) + dCz) + ((dLx + dLy) + dLz) := by
    unfold E_vox_1 E_vox_0 yee3dVoxelEnergy
    rw [← sub_add_sub_comm
          (((Cx * sq Ex1) / 2 + (Cy * sq Ey1) / 2) + (Cz * sq Ez1) / 2)
          (((Cx * sq Ex0) / 2 + (Cy * sq Ey0) / 2) + (Cz * sq Ez0) / 2)
          (((Lx * sq Hx1) / 2 + (Ly * sq Hy1) / 2) + (Lz * sq Hz1) / 2)
          (((Lx * sq Hx0) / 2 + (Ly * sq Hy0) / 2) + (Lz * sq Hz0) / 2),
        lortel_three_sub_decomp, lortel_three_sub_decomp]
  have h_qsplit : Q_vox_joule = (dt * qx + dt * qy) + dt * qz := by
    unfold Q_vox_joule
    rw [mul_add, mul_add]
  have h_wsplit :
      (dt * (Ex_bar * Jx_port) + dt * (Ey_bar * Jy_port)) + dt * (Ez_bar * Jz_port) =
        W_vox_port := by
    unfold W_vox_port
    rw [← mul_add, ← mul_add]
  have h_curl_cancel :
      (((a1 + a2) + (a3 + a4)) + (a5 + a6)) + (((f1 + f2) + (f3 + f4)) + (f5 + f6)) =
        ((Sx_W - Sx_E) + (Sy_S - Sy_N)) + (Sz_B - Sz_T) := by
    rw [lortel_rearrange_twelve a1 a2 a3 a4 a5 a6 f1 f2 f3 f4 f5 f6]
    have hx : (a4 + f5) + (a5 + f4) = Sx_W - Sx_E :=
      lortel_face_poynting_pair
        (Ey_bar * Hz_W) (Ey_bar * Hz_bar) (Ey_E * Hz_bar)
        (Ez_bar * Hy_W) (Ez_bar * Hy_bar) (Ez_E * Hy_bar)
    have hy : (a6 + f1) + (a1 + f6) = Sy_S - Sy_N :=
      lortel_face_poynting_pair
        (Ez_bar * Hx_S) (Ez_bar * Hx_bar) (Ez_N * Hx_bar)
        (Ex_bar * Hz_S) (Ex_bar * Hz_bar) (Ex_N * Hz_bar)
    have hz : (a2 + f3) + (a3 + f2) = Sz_B - Sz_T :=
      lortel_face_poynting_pair
        (Ex_bar * Hy_B) (Ex_bar * Hy_bar) (Ex_T * Hy_bar)
        (Ey_bar * Hx_B) (Ey_bar * Hx_bar) (Ey_T * Hx_bar)
    rw [hx, hy, hz]
  calc (E_vox_1 - E_vox_0) + Q_vox_joule
    _ = (((dCx + dCy) + dCz) + ((dLx + dLy) + dLz)) + ((dt * qx + dt * qy) + dt * qz) := by
        rw [h_ediff, h_qsplit]
    _ = (((dCx + dCy) + dCz) + ((dt * qx + dt * qy) + dt * qz)) + ((dLx + dLy) + dLz) :=
        _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm _ _ _
    _ = (((dCx + dt * qx) + (dCy + dt * qy)) + (dCz + dt * qz)) + ((dLx + dLy) + dLz) := by
        rw [lortel_three_add_pair dCx dCy dCz (dt * qx) (dt * qy) (dt * qz)]
    _ = (((dt * (a1 + a2) + dt * (Ex_bar * Jx_port)) +
          (dt * (a3 + a4) + dt * (Ey_bar * Jy_port))) +
         (dt * (a5 + a6) + dt * (Ez_bar * Jz_port))) +
        ((dt * (f1 + f2) + dt * (f3 + f4)) + dt * (f5 + f6)) := by
        rw [hAx, hAy, hAz, hFx, hFy, hFz]
    _ = (((dt * (a1 + a2) + dt * (a3 + a4)) + dt * (a5 + a6)) +
         ((dt * (Ex_bar * Jx_port) + dt * (Ey_bar * Jy_port)) + dt * (Ez_bar * Jz_port))) +
        ((dt * (f1 + f2) + dt * (f3 + f4)) + dt * (f5 + f6)) := by
        rw [← lortel_three_add_pair
              (dt * (a1 + a2)) (dt * (a3 + a4)) (dt * (a5 + a6))
              (dt * (Ex_bar * Jx_port)) (dt * (Ey_bar * Jy_port)) (dt * (Ez_bar * Jz_port))]
    _ = (((dt * (a1 + a2) + dt * (a3 + a4)) + dt * (a5 + a6)) +
         ((dt * (f1 + f2) + dt * (f3 + f4)) + dt * (f5 + f6))) + W_vox_port := by
        rw [h_wsplit, _root_.AxiomaticCircuits.shared_40_p187a_add_right_comm _ W_vox_port _]
    _ = dt * ((((a1 + a2) + (a3 + a4)) + (a5 + a6)) +
              (((f1 + f2) + (f3 + f4)) + (f5 + f6))) + W_vox_port := by
        rw [← mul_add dt (a1 + a2) (a3 + a4),
            ← mul_add dt ((a1 + a2) + (a3 + a4)) (a5 + a6),
            ← mul_add dt (f1 + f2) (f3 + f4),
            ← mul_add dt ((f1 + f2) + (f3 + f4)) (f5 + f6),
            ← mul_add dt]
    _ = dt * (((Sx_W - Sx_E) + (Sy_S - Sy_N)) + (Sz_B - Sz_T)) + W_vox_port := by
        rw [h_curl_cancel]

/-! ### 30.5 Triple-Sum `Nx × Ny × Nz` Telescoping & 3D Volume Poynting Theorem -/

omit [OrderedField F] in
/-- Local helper: triple `finSum` congruence over `Fin Nx × Fin Ny × Fin Nz`. -/
theorem lortel_finSum3_congr [NonOrderedField F] {Nx Ny Nz : Nat}
    {f g : Fin Nx → Fin Ny → Fin Nz → F}
    (h : ∀ ix iy iz, f ix iy iz = g ix iy iz) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) =
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) :=
  finSum_congr (fun ix => finSum_congr (fun iy => finSum_congr (fun iz => h ix iy iz)))

omit [OrderedField F] in
/-- Local helper: triple `finSum` of zero is zero. -/
theorem lortel_finSum3_zero [NonOrderedField F] (Nx Ny Nz : Nat) :
    finSum Nx (fun (_ : Fin Nx) => finSum Ny (fun (_ : Fin Ny) => finSum Nz (fun (_ : Fin Nz) => (0 : F)))) = 0 := by
  calc finSum Nx (fun (_ : Fin Nx) => finSum Ny (fun (_ : Fin Ny) => finSum Nz (fun (_ : Fin Nz) => (0 : F))))
    _ = finSum Nx (fun (_ : Fin Nx) => finSum Ny (fun (_ : Fin Ny) => (0 : F))) :=
        finSum_congr (fun _ => finSum_congr (fun _ => finSum_zero Nz))
    _ = finSum Nx (fun (_ : Fin Nx) => (0 : F)) :=
        finSum_congr (fun _ => finSum_zero Ny)
    _ = 0 := finSum_zero Nx

/-- Local helper: triple `finSum` distributes over addition. -/
theorem lortel_finSum3_add (Nx Ny Nz : Nat) (f g : Fin Nx → Fin Ny → Fin Nz → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz + g ix iy iz))) =
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) +
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) := by
  calc finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz + g ix iy iz)))
    _ = finSum Nx (fun ix => finSum Ny (fun iy =>
          finSum Nz (fun iz => f ix iy iz) + finSum Nz (fun iz => g ix iy iz))) :=
        finSum_congr (fun ix => finSum_congr (fun iy => finSum_add Nz _ _))
    _ = finSum Nx (fun ix =>
          finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz)) +
          finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) :=
        finSum_congr (fun ix => finSum_add Ny _ _)
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) +
        finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) :=
        finSum_add Nx _ _

/-- Local helper: triple `finSum` distributes over subtraction. -/
theorem lortel_finSum3_sub (Nx Ny Nz : Nat) (f g : Fin Nx → Fin Ny → Fin Nz → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz - g ix iy iz))) =
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) -
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) := by
  calc finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz - g ix iy iz)))
    _ = finSum Nx (fun ix => finSum Ny (fun iy =>
          finSum Nz (fun iz => f ix iy iz) - finSum Nz (fun iz => g ix iy iz))) :=
        finSum_congr (fun ix => finSum_congr (fun iy => finSum_sub Nz _ _))
    _ = finSum Nx (fun ix =>
          finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz)) -
          finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) :=
        finSum_congr (fun ix => finSum_sub Ny _ _)
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) -
        finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => g ix iy iz))) :=
        finSum_sub Nx _ _

/-- Local helper: triple `finSum` non-negativity. -/
theorem lortel_finSum3_nonneg (Nx Ny Nz : Nat) (f : Fin Nx → Fin Ny → Fin Nz → F)
    (hf : ∀ ix iy iz, (0 : F) ≤ f ix iy iz) :
    (0 : F) ≤ finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f ix iy iz))) :=
  finSum_nonneg Nx _ (fun ix =>
    finSum_nonneg Ny _ (fun iy =>
      finSum_nonneg Nz _ (fun iz => hf ix iy iz)))

/-- Local helper: 3D Fubini + 1D telescoping along $z$ (`0` Bottom wall minus `Nz` Top wall). -/
theorem lortel_finSum3_telescope_z (Nx Ny Nz : Nat) (dt : F) (Sz : Nat → Nat → Nat → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))))) =
    finSum Nx (fun ix => finSum Ny (fun iy =>
      dt * (Sz ix.val iy.val 0 - Sz ix.val iy.val Nz))) := by
  apply finSum_congr
  intro ix
  apply finSum_congr
  intro iy
  calc finSum Nz (fun iz => dt * (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1)))
    _ = dt * finSum Nz (fun iz => Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1)) :=
        (mul_finSum Nz dt _).symm
    _ = dt * (Sz ix.val iy.val 0 - Sz ix.val iy.val Nz) := by
        rw [yee2d_finSum_telescope Nz (fun z => Sz ix.val iy.val z)]

/-- Local helper: 3D Fubini + 1D telescoping along $y$ (`0` South wall minus `Ny` North wall). -/
theorem lortel_finSum3_telescope_y (Nx Ny Nz : Nat) (dt : F) (Sy : Nat → Nat → Nat → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)))) =
    finSum Nx (fun ix => finSum Nz (fun iz =>
      dt * (Sy ix.val 0 iz.val - Sy ix.val Ny iz.val))) := by
  apply finSum_congr
  intro ix
  rw [finSum_comm Ny Nz]
  apply finSum_congr
  intro iz
  calc finSum Ny (fun iy => dt * (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val))
    _ = dt * finSum Ny (fun iy => Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val) :=
        (mul_finSum Ny dt _).symm
    _ = dt * (Sy ix.val 0 iz.val - Sy ix.val Ny iz.val) := by
        rw [yee2d_finSum_telescope Ny (fun y => Sy ix.val y iz.val)]

/-- Local helper: 3D Fubini + 1D telescoping along $x$ (`0` West wall minus `Nx` East wall). -/
theorem lortel_finSum3_telescope_x (Nx Ny Nz : Nat) (dt : F) (Sx : Nat → Nat → Nat → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val)))) =
    finSum Ny (fun iy => finSum Nz (fun iz =>
      dt * (Sx 0 iy.val iz.val - Sx Nx iy.val iz.val))) := by
  rw [finSum_comm Nx Ny]
  apply finSum_congr
  intro iy
  rw [finSum_comm Nx Nz]
  apply finSum_congr
  intro iz
  calc finSum Nx (fun ix => dt * (Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val))
    _ = dt * finSum Nx (fun ix => Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val) :=
        (mul_finSum Nx dt _).symm
    _ = dt * (Sx 0 iy.val iz.val - Sx Nx iy.val iz.val) := by
        rw [yee2d_finSum_telescope Nx (fun x => Sx x iy.val iz.val)]

/-- Discrete $x$-normal Poynting flux `(E × H)_x = Ey * Hz - Ez * Hy` across staggered $x$-face `(x, y, z)`. -/
def yee3dPoyntingX
    (Hy_W0 Hz_W0 : Nat → Nat → F) (Ey Ez Hy Hz : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  Ey x y z * yee3dShiftX Hz_W0 Hz x y z - Ez x y z * yee3dShiftX Hy_W0 Hy x y z

/-- Discrete $y$-normal Poynting flux `(E × H)_y = Ez * Hx - Ex * Hz` across staggered $y$-face `(x, y, z)`. -/
def yee3dPoyntingY
    (Hz_S0 Hx_S0 : Nat → Nat → F) (Ez Ex Hz Hx : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  Ez x y z * yee3dShiftY Hx_S0 Hx x y z - Ex x y z * yee3dShiftY Hz_S0 Hz x y z

/-- Discrete $z$-normal Poynting flux `(E × H)_z = Ex * Hy - Ey * Hx` across staggered $z$-face `(x, y, z)`. -/
def yee3dPoyntingZ
    (Hx_B0 Hy_B0 : Nat → Nat → F) (Ex Ey Hx Hy : Nat → Nat → Nat → F) (x y z : Nat) : F :=
  Ex x y z * yee3dShiftZ Hy_B0 Hy x y z - Ey x y z * yee3dShiftZ Hx_B0 Hx x y z

/-- Total 6-field electromagnetic energy stored across an `Nx × Ny × Nz` 3D Maxwell Yee volume. -/
def yee3dVolumeEnergy
    (Nx Ny Nz : Nat)
    (Cx Cy Cz Lx Ly Lz Ex Ey Ez Hx Hy Hz : Nat → Nat → Nat → F) : F :=
  finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
    yee3dVoxelEnergy
      (Cx ix.val iy.val iz.val) (Cy ix.val iy.val iz.val) (Cz ix.val iy.val iz.val)
      (Lx ix.val iy.val iz.val) (Ly ix.val iy.val iz.val) (Lz ix.val iy.val iz.val)
      (Ex ix.val iy.val iz.val) (Ey ix.val iy.val iz.val) (Ez ix.val iy.val iz.val)
      (Hx ix.val iy.val iz.val) (Hy ix.val iy.val iz.val) (Hz ix.val iy.val iz.val))))

/-- Total 3D anisotropic Ohmic Joule heat dissipated across an `Nx × Ny × Nz` 3D Yee volume. -/
def yee3dVolumeJouleHeat
    (Nx Ny Nz : Nat) (dt : F)
    (Gx Gy Gz Ex_bar Ey_bar Ez_bar : Nat → Nat → Nat → F) : F :=
  finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
    dt * ((Gx ix.val iy.val iz.val * sq (Ex_bar ix.val iy.val iz.val) +
           Gy ix.val iy.val iz.val * sq (Ey_bar ix.val iy.val iz.val)) +
          Gz ix.val iy.val iz.val * sq (Ez_bar ix.val iy.val iz.val)))))

/-- Net inward 3D Poynting flux (`E × H`) integrated across all 6 outer bounding walls of the
    `Nx × Ny × Nz` volume: West (`x = 0`) minus East (`x = Nx`), South (`y = 0`) minus North (`y = Ny`),
    and Bottom (`z = 0`) minus Top (`z = Nz`). -/
def yee3dSixWallPoyntingFlux
    (Nx Ny Nz : Nat) (dt : F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar : Nat → Nat → Nat → F) : F :=
  (finSum Ny (fun iy => finSum Nz (fun iz =>
     dt * (yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar 0 iy.val iz.val -
           yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar Nx iy.val iz.val))) +
   finSum Nx (fun ix => finSum Nz (fun iz =>
     dt * (yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val 0 iz.val -
           yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val Ny iz.val)))) +
  finSum Nx (fun ix => finSum Ny (fun iy =>
    dt * (yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val 0 -
          yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val Nz)))

/-- Total external 3D vector port work `∑ dt * (E_bar · J_port)` injected into the `Nx × Ny × Nz` volume. -/
def yee3dVolumePortWork
    (Nx Ny Nz : Nat) (dt : F)
    (Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port : Nat → Nat → Nat → F) : F :=
  finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
    dt * ((Ex_bar ix.val iy.val iz.val * Jx_port ix.val iy.val iz.val +
           Ey_bar ix.val iy.val iz.val * Jy_port ix.val iy.val iz.val) +
          Ez_bar ix.val iy.val iz.val * Jz_port ix.val iy.val iz.val))))

/-- Total 3D electromagnetic radiation energy absorbed/escaped across all 6 Silver-Müller walls of
    an `Nx × Ny × Nz` Yee volume with lower-wall admittances `(Y_rad_W, Y_rad_S, Y_rad_B)` and
    upper-wall impedances `(Z_rad_E, Z_rad_N, Z_rad_T)`. -/
def yee3dSixWallRadLoss
    (Nx Ny Nz : Nat) (dt : F)
    (Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T : Nat → Nat → F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar : Nat → Nat → Nat → F) : F :=
  (finSum Ny (fun iy => finSum Nz (fun iz =>
     dt * (Y_rad_W iy.val iz.val *
             (sq (Ey_bar 0 iy.val iz.val) + sq (Ez_bar 0 iy.val iz.val)) +
           Z_rad_E iy.val iz.val *
             (sq (yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val) +
              sq (yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val))))) +
   finSum Nx (fun ix => finSum Nz (fun iz =>
     dt * (Y_rad_S ix.val iz.val *
             (sq (Ez_bar ix.val 0 iz.val) + sq (Ex_bar ix.val 0 iz.val)) +
           Z_rad_N ix.val iz.val *
             (sq (yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val) +
              sq (yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val)))))) +
  finSum Nx (fun ix => finSum Ny (fun iy =>
    dt * (Y_rad_B ix.val iy.val *
            (sq (Ex_bar ix.val iy.val 0) + sq (Ey_bar ix.val iy.val 0)) +
          Z_rad_T ix.val iy.val *
            (sq (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz) +
             sq (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz)))))

/-- **Theorem 30.5a (`emergent_yee3d_volume_poynting_balance`)**:
    Across an entire `Nx × Ny × Nz` 3D staggered Maxwell Yee volume (`x < Nx, y < Ny, z < Nz`)
    governed ONLY by the 3 discrete Implicit-Midpoint Faraday equations (`yee3dCurlX, Y, Z`) and
    3 discrete Implicit-Midpoint Ampère-Maxwell + Ohm + port-current equations (`yee3dDualCurlX, Y, Z`),
    **triple `finSum` + 3D Fubini commutation (`finSum_comm`) + 1D boundary telescoping
    (`yee2d_finSum_telescope`)** cancels ALL interior 3D Poynting `(E × H)` voxel faces identically,
    leaving the exact discrete 3D Gauss-Ostrogradsky-Poynting balance:
      `(E_vol_1 - E_vol_0) + Q_joule3D = Phi_6walls + W_port3D`! -/
theorem emergent_yee3d_volume_poynting_balance
    (Nx Ny Nz : Nat) (dt : F)
    (Cx Cy Cz Lx Ly Lz Gx Gy Gz
     Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
     Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
     Jx_port Jy_port Jz_port : Nat → Nat → Nat → F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (h_Ex_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ex_bar x y z = (Ex0 x y z + Ex1 x y z) / (1 + 1))
    (h_Ey_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ey_bar x y z = (Ey0 x y z + Ey1 x y z) / (1 + 1))
    (h_Ez_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ez_bar x y z = (Ez0 x y z + Ez1 x y z) / (1 + 1))
    (h_Hx_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hx_bar x y z = (Hx0 x y z + Hx1 x y z) / (1 + 1))
    (h_Hy_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hy_bar x y z = (Hy0 x y z + Hy1 x y z) / (1 + 1))
    (h_Hz_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hz_bar x y z = (Hz0 x y z + Hz1 x y z) / (1 + 1))
    (h_faraday_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lx x y z * (Hx1 x y z - Hx0 x y z) = -(dt * yee3dCurlX Ey_bar Ez_bar x y z))
    (h_faraday_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ly x y z * (Hy1 x y z - Hy0 x y z) = -(dt * yee3dCurlY Ez_bar Ex_bar x y z))
    (h_faraday_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lz x y z * (Hz1 x y z - Hz0 x y z) = -(dt * yee3dCurlZ Ex_bar Ey_bar x y z))
    (h_ampere_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cx x y z * (Ex1 x y z - Ex0 x y z) =
        dt * (yee3dDualCurlX Hz_S0 Hy_B0 Hy_bar Hz_bar x y z + Jx_port x y z - Gx x y z * Ex_bar x y z))
    (h_ampere_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cy x y z * (Ey1 x y z - Ey0 x y z) =
        dt * (yee3dDualCurlY Hx_B0 Hz_W0 Hz_bar Hx_bar x y z + Jy_port x y z - Gy x y z * Ey_bar x y z))
    (h_ampere_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cz x y z * (Ez1 x y z - Ez0 x y z) =
        dt * (yee3dDualCurlZ Hy_W0 Hx_S0 Hx_bar Hy_bar x y z + Jz_port x y z - Gz x y z * Ez_bar x y z)) :
    let E_vol_0    := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex0 Ey0 Ez0 Hx0 Hy0 Hz0
    let E_vol_1    := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex1 Ey1 Ez1 Hx1 Hy1 Hz1
    let Q_joule3D  := yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar
    let Phi_6walls := yee3dSixWallPoyntingFlux Nx Ny Nz dt
                        Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
                        Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
    let W_port3D   := yee3dVolumePortWork Nx Ny Nz dt Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port
    (E_vol_1 - E_vol_0) + Q_joule3D = Phi_6walls + W_port3D := by
  intro E_vol_0 E_vol_1 Q_joule3D Phi_6walls W_port3D
  let Sx := yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar
  let Sy := yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar
  let Sz := yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar
  let e0 := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    yee3dVoxelEnergy
      (Cx ix.val iy.val iz.val) (Cy ix.val iy.val iz.val) (Cz ix.val iy.val iz.val)
      (Lx ix.val iy.val iz.val) (Ly ix.val iy.val iz.val) (Lz ix.val iy.val iz.val)
      (Ex0 ix.val iy.val iz.val) (Ey0 ix.val iy.val iz.val) (Ez0 ix.val iy.val iz.val)
      (Hx0 ix.val iy.val iz.val) (Hy0 ix.val iy.val iz.val) (Hz0 ix.val iy.val iz.val)
  let e1 := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    yee3dVoxelEnergy
      (Cx ix.val iy.val iz.val) (Cy ix.val iy.val iz.val) (Cz ix.val iy.val iz.val)
      (Lx ix.val iy.val iz.val) (Ly ix.val iy.val iz.val) (Lz ix.val iy.val iz.val)
      (Ex1 ix.val iy.val iz.val) (Ey1 ix.val iy.val iz.val) (Ez1 ix.val iy.val iz.val)
      (Hx1 ix.val iy.val iz.val) (Hy1 ix.val iy.val iz.val) (Hz1 ix.val iy.val iz.val)
  let qj := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    dt * ((Gx ix.val iy.val iz.val * sq (Ex_bar ix.val iy.val iz.val) +
           Gy ix.val iy.val iz.val * sq (Ey_bar ix.val iy.val iz.val)) +
          Gz ix.val iy.val iz.val * sq (Ez_bar ix.val iy.val iz.val))
  let fx := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    dt * (Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val)
  let fy := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    dt * (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)
  let fz := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    dt * (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))
  let wp := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    dt * ((Ex_bar ix.val iy.val iz.val * Jx_port ix.val iy.val iz.val +
           Ey_bar ix.val iy.val iz.val * Jy_port ix.val iy.val iz.val) +
          Ez_bar ix.val iy.val iz.val * Jz_port ix.val iy.val iz.val)
  have h_vox_all :
      ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz),
        (e1 ix iy iz - e0 ix iy iz) + qj ix iy iz =
          ((fx ix iy iz + fy ix iy iz) + fz ix iy iz) + wp ix iy iz := by
    intro ix iy iz
    have h_step :=
      emergent_yee3d_voxel_poynting_step
        (Cx ix.val iy.val iz.val) (Cy ix.val iy.val iz.val) (Cz ix.val iy.val iz.val)
        (Lx ix.val iy.val iz.val) (Ly ix.val iy.val iz.val) (Lz ix.val iy.val iz.val)
        (Gx ix.val iy.val iz.val) (Gy ix.val iy.val iz.val) (Gz ix.val iy.val iz.val) dt
        (Ex0 ix.val iy.val iz.val) (Ex1 ix.val iy.val iz.val)
        (Ey0 ix.val iy.val iz.val) (Ey1 ix.val iy.val iz.val)
        (Ez0 ix.val iy.val iz.val) (Ez1 ix.val iy.val iz.val)
        (Hx0 ix.val iy.val iz.val) (Hx1 ix.val iy.val iz.val)
        (Hy0 ix.val iy.val iz.val) (Hy1 ix.val iy.val iz.val)
        (Hz0 ix.val iy.val iz.val) (Hz1 ix.val iy.val iz.val)
        (Ex_bar ix.val iy.val iz.val) (Ey_bar ix.val iy.val iz.val) (Ez_bar ix.val iy.val iz.val)
        (Hx_bar ix.val iy.val iz.val) (Hy_bar ix.val iy.val iz.val) (Hz_bar ix.val iy.val iz.val)
        (Ey_bar (ix.val + 1) iy.val iz.val) (Ez_bar (ix.val + 1) iy.val iz.val)
        (Ez_bar ix.val (iy.val + 1) iz.val) (Ex_bar ix.val (iy.val + 1) iz.val)
        (Ex_bar ix.val iy.val (iz.val + 1)) (Ey_bar ix.val iy.val (iz.val + 1))
        (yee3dShiftX Hy_W0 Hy_bar ix.val iy.val iz.val)
        (yee3dShiftX Hz_W0 Hz_bar ix.val iy.val iz.val)
        (yee3dShiftY Hz_S0 Hz_bar ix.val iy.val iz.val)
        (yee3dShiftY Hx_S0 Hx_bar ix.val iy.val iz.val)
        (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val iz.val)
        (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val iz.val)
        (Jx_port ix.val iy.val iz.val) (Jy_port ix.val iy.val iz.val) (Jz_port ix.val iy.val iz.val)
        (h_Ex_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_Ey_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_Ez_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_Hx_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_Hy_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_Hz_bar ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_faraday_x ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_faraday_y ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_faraday_z ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_ampere_x ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_ampere_y ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
        (h_ampere_z ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt)
    have h_dist :
        dt * (((Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val) +
               (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)) +
              (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))) + wp ix iy iz =
          ((fx ix iy iz + fy ix iy iz) + fz ix iy iz) + wp ix iy iz := by
      show dt * (((Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val) +
                  (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)) +
                 (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))) + wp ix iy iz =
           ((dt * (Sx ix.val iy.val iz.val - Sx (ix.val + 1) iy.val iz.val) +
             dt * (Sy ix.val iy.val iz.val - Sy ix.val (iy.val + 1) iz.val)) +
            dt * (Sz ix.val iy.val iz.val - Sz ix.val iy.val (iz.val + 1))) + wp ix iy iz
      rw [mul_add dt, mul_add dt]
    exact h_step.trans h_dist
  have h_lhs :
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
        (e1 ix iy iz - e0 ix iy iz) + qj ix iy iz))) =
        (E_vol_1 - E_vol_0) + Q_joule3D := by
    rw [lortel_finSum3_add Nx Ny Nz (fun ix iy iz => e1 ix iy iz - e0 ix iy iz) qj,
        lortel_finSum3_sub Nx Ny Nz e1 e0]
    rfl
  have h_rhs :
      finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
        ((fx ix iy iz + fy ix iy iz) + fz ix iy iz) + wp ix iy iz))) =
        Phi_6walls + W_port3D := by
    rw [lortel_finSum3_add Nx Ny Nz (fun ix iy iz => (fx ix iy iz + fy ix iy iz) + fz ix iy iz) wp,
        lortel_finSum3_add Nx Ny Nz (fun ix iy iz => fx ix iy iz + fy ix iy iz) fz,
        lortel_finSum3_add Nx Ny Nz fx fy,
        lortel_finSum3_telescope_x Nx Ny Nz dt Sx,
        lortel_finSum3_telescope_y Nx Ny Nz dt Sy,
        lortel_finSum3_telescope_z Nx Ny Nz dt Sz]
    rfl
  calc (E_vol_1 - E_vol_0) + Q_joule3D
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
          (e1 ix iy iz - e0 ix iy iz) + qj ix iy iz))) := h_lhs.symm
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
          ((fx ix iy iz + fy ix iy iz) + fz ix iy iz) + wp ix iy iz))) :=
        lortel_finSum3_congr h_vox_all
    _ = Phi_6walls + W_port3D := h_rhs

/-! ### 30.6 Passive 6-Wall Silver-Müller Radiation Damping & Full-Wave Corollaries -/

/-- Local helper: Silver-Müller opposite-wall pair flux identity
    `dt * ((e1 * (-(yW * e1)) - e2 * (yW * e2)) - ((zE * h1) * h1 - (-(zE * h2)) * h2))`
    `= -(dt * (yW * (sq e1 + sq e2) + zE * (sq h1 + sq h2)))`. -/
theorem lortel_silver_muller_wall_pair (dt yW zE e1 e2 h1 h2 : F) :
    dt * ((e1 * (-(yW * e1)) - e2 * (yW * e2)) -
          ((zE * h1) * h1 - (-(zE * h2)) * h2)) =
      -(dt * (yW * (sq e1 + sq e2) + zE * (sq h1 + sq h2))) := by
  have he1 : e1 * (-(yW * e1)) = -(yW * sq e1) := by
    unfold sq
    rw [mul_neg, mul_comm e1 (yW * e1), mul_assoc yW e1 e1]
  have he2 : e2 * (yW * e2) = yW * sq e2 := by
    unfold sq
    rw [mul_comm e2 (yW * e2), mul_assoc yW e2 e2]
  have hh1 : (zE * h1) * h1 = zE * sq h1 := by
    unfold sq
    exact mul_assoc zE h1 h1
  have hh2 : (-(zE * h2)) * h2 = -(zE * sq h2) := by
    unfold sq
    rw [neg_mul, mul_assoc zE h2 h2]
  have h_low : (-(yW * sq e1)) - (yW * sq e2) = -(yW * (sq e1 + sq e2)) := by
    rw [sub_eq_add_neg, ← neg_add, ← mul_add]
  have h_high : zE * sq h1 - (-(zE * sq h2)) = zE * (sq h1 + sq h2) := by
    rw [sub_eq_add_neg, neg_neg, ← mul_add]
  rw [he1, he2, hh1, hh2, h_low, h_high, sub_eq_add_neg, ← neg_add, mul_neg]

/-- **Theorem 30.5b (`emergent_yee3d_radiation_damped_volume_balance`)**:
    When the 6 bounding walls of the `Nx × Ny × Nz` 3D Yee volume terminate into passive
    Silver-Müller radiation boundaries (`0 ≤ dt`, lower-wall admittances `Y_rad_W, Y_rad_S, Y_rad_B ≥ 0`
    matching `H_tan = Y_rad (n_out × E_tan)`, and upper-wall impedances `Z_rad_E, Z_rad_N, Z_rad_T ≥ 0`
    matching `E_tan = Z_rad (H_tan × n_out)`):
    - `Phi_6walls = -Q_rad3D`,
    - `0 ≤ Q_rad3D`,
    - `(E_vol_1 - E_vol_0) + Q_joule3D = -Q_rad3D + W_port3D`, and
    - `(E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = W_port3D`! -/
theorem emergent_yee3d_radiation_damped_volume_balance
    (Nx Ny Nz : Nat) (dt : F)
    (Cx Cy Cz Lx Ly Lz Gx Gy Gz
     Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
     Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
     Jx_port Jy_port Jz_port : Nat → Nat → Nat → F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
     Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T : Nat → Nat → F)
    (h_dt : (0 : F) ≤ dt)
    (h_rad_EW_nn : ∀ y z : Nat, y < Ny → z < Nz →
      (0 : F) ≤ Y_rad_W y z ∧ (0 : F) ≤ Z_rad_E y z)
    (h_rad_NS_nn : ∀ x z : Nat, x < Nx → z < Nz →
      (0 : F) ≤ Y_rad_S x z ∧ (0 : F) ≤ Z_rad_N x z)
    (h_rad_BT_nn : ∀ x y : Nat, x < Nx → y < Ny →
      (0 : F) ≤ Y_rad_B x y ∧ (0 : F) ≤ Z_rad_T x y)
    (h_bc_W : ∀ y z : Nat, y < Ny → z < Nz →
      Hz_W0 y z = -(Y_rad_W y z * Ey_bar 0 y z) ∧
      Hy_W0 y z = Y_rad_W y z * Ez_bar 0 y z)
    (h_bc_E : ∀ y z : Nat, y < Ny → z < Nz →
      Ey_bar Nx y z = Z_rad_E y z * yee3dShiftX Hz_W0 Hz_bar Nx y z ∧
      Ez_bar Nx y z = -(Z_rad_E y z * yee3dShiftX Hy_W0 Hy_bar Nx y z))
    (h_bc_S : ∀ x z : Nat, x < Nx → z < Nz →
      Hx_S0 x z = -(Y_rad_S x z * Ez_bar x 0 z) ∧
      Hz_S0 x z = Y_rad_S x z * Ex_bar x 0 z)
    (h_bc_N : ∀ x z : Nat, x < Nx → z < Nz →
      Ez_bar x Ny z = Z_rad_N x z * yee3dShiftY Hx_S0 Hx_bar x Ny z ∧
      Ex_bar x Ny z = -(Z_rad_N x z * yee3dShiftY Hz_S0 Hz_bar x Ny z))
    (h_bc_B : ∀ x y : Nat, x < Nx → y < Ny →
      Hy_B0 x y = -(Y_rad_B x y * Ex_bar x y 0) ∧
      Hx_B0 x y = Y_rad_B x y * Ey_bar x y 0)
    (h_bc_T : ∀ x y : Nat, x < Nx → y < Ny →
      Ex_bar x y Nz = Z_rad_T x y * yee3dShiftZ Hy_B0 Hy_bar x y Nz ∧
      Ey_bar x y Nz = -(Z_rad_T x y * yee3dShiftZ Hx_B0 Hx_bar x y Nz))
    (h_Ex_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ex_bar x y z = (Ex0 x y z + Ex1 x y z) / (1 + 1))
    (h_Ey_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ey_bar x y z = (Ey0 x y z + Ey1 x y z) / (1 + 1))
    (h_Ez_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ez_bar x y z = (Ez0 x y z + Ez1 x y z) / (1 + 1))
    (h_Hx_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hx_bar x y z = (Hx0 x y z + Hx1 x y z) / (1 + 1))
    (h_Hy_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hy_bar x y z = (Hy0 x y z + Hy1 x y z) / (1 + 1))
    (h_Hz_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hz_bar x y z = (Hz0 x y z + Hz1 x y z) / (1 + 1))
    (h_faraday_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lx x y z * (Hx1 x y z - Hx0 x y z) = -(dt * yee3dCurlX Ey_bar Ez_bar x y z))
    (h_faraday_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ly x y z * (Hy1 x y z - Hy0 x y z) = -(dt * yee3dCurlY Ez_bar Ex_bar x y z))
    (h_faraday_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lz x y z * (Hz1 x y z - Hz0 x y z) = -(dt * yee3dCurlZ Ex_bar Ey_bar x y z))
    (h_ampere_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cx x y z * (Ex1 x y z - Ex0 x y z) =
        dt * (yee3dDualCurlX Hz_S0 Hy_B0 Hy_bar Hz_bar x y z + Jx_port x y z - Gx x y z * Ex_bar x y z))
    (h_ampere_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cy x y z * (Ey1 x y z - Ey0 x y z) =
        dt * (yee3dDualCurlY Hx_B0 Hz_W0 Hz_bar Hx_bar x y z + Jy_port x y z - Gy x y z * Ey_bar x y z))
    (h_ampere_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cz x y z * (Ez1 x y z - Ez0 x y z) =
        dt * (yee3dDualCurlZ Hy_W0 Hx_S0 Hx_bar Hy_bar x y z + Jz_port x y z - Gz x y z * Ez_bar x y z)) :
    let E_vol_0    := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex0 Ey0 Ez0 Hx0 Hy0 Hz0
    let E_vol_1    := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex1 Ey1 Ez1 Hx1 Hy1 Hz1
    let Q_joule3D  := yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar
    let Phi_6walls := yee3dSixWallPoyntingFlux Nx Ny Nz dt
                        Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
                        Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
    let Q_rad3D    := yee3dSixWallRadLoss Nx Ny Nz dt
                        Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T
                        Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
                        Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
    let W_port3D   := yee3dVolumePortWork Nx Ny Nz dt Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port
    Phi_6walls = -Q_rad3D ∧
    (0 : F) ≤ Q_rad3D ∧
    (E_vol_1 - E_vol_0) + Q_joule3D = -Q_rad3D + W_port3D ∧
    (E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = W_port3D := by
  intro E_vol_0 E_vol_1 Q_joule3D Phi_6walls Q_rad3D W_port3D
  have h_ew_neg :
      finSum Ny (fun iy => finSum Nz (fun iz =>
        dt * (yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar 0 iy.val iz.val -
              yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar Nx iy.val iz.val))) =
        -(finSum Ny (fun iy => finSum Nz (fun iz =>
            dt * (Y_rad_W iy.val iz.val *
                    (sq (Ey_bar 0 iy.val iz.val) + sq (Ez_bar 0 iy.val iz.val)) +
                  Z_rad_E iy.val iz.val *
                    (sq (yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val) +
                     sq (yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val)))))) := by
    calc finSum Ny (fun iy => finSum Nz (fun iz =>
           dt * (yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar 0 iy.val iz.val -
                 yee3dPoyntingX Hy_W0 Hz_W0 Ey_bar Ez_bar Hy_bar Hz_bar Nx iy.val iz.val)))
      _ = finSum Ny (fun iy => finSum Nz (fun iz =>
            -(dt * (Y_rad_W iy.val iz.val *
                      (sq (Ey_bar 0 iy.val iz.val) + sq (Ez_bar 0 iy.val iz.val)) +
                    Z_rad_E iy.val iz.val *
                      (sq (yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val) +
                       sq (yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val)))))) := by
          apply finSum_congr
          intro iy
          apply finSum_congr
          intro iz
          have hw := h_bc_W iy.val iz.val iy.isLt iz.isLt
          have he := h_bc_E iy.val iz.val iy.isLt iz.isLt
          unfold yee3dPoyntingX
          show dt * ((Ey_bar 0 iy.val iz.val * Hz_W0 iy.val iz.val -
                      Ez_bar 0 iy.val iz.val * Hy_W0 iy.val iz.val) -
                     (Ey_bar Nx iy.val iz.val * yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val -
                      Ez_bar Nx iy.val iz.val * yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val)) = _
          rw [hw.1, hw.2, he.1, he.2]
          exact lortel_silver_muller_wall_pair dt _ _ _ _ _ _
      _ = -(finSum Ny (fun iy => finSum Nz (fun iz =>
            dt * (Y_rad_W iy.val iz.val *
                    (sq (Ey_bar 0 iy.val iz.val) + sq (Ez_bar 0 iy.val iz.val)) +
                  Z_rad_E iy.val iz.val *
                    (sq (yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val) +
                     sq (yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val)))))) := by
          rw [finSum_congr (fun iy => finSum_neg Nz _), finSum_neg Ny _]
  have h_ns_neg :
      finSum Nx (fun ix => finSum Nz (fun iz =>
        dt * (yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val 0 iz.val -
              yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val Ny iz.val))) =
        -(finSum Nx (fun ix => finSum Nz (fun iz =>
            dt * (Y_rad_S ix.val iz.val *
                    (sq (Ez_bar ix.val 0 iz.val) + sq (Ex_bar ix.val 0 iz.val)) +
                  Z_rad_N ix.val iz.val *
                    (sq (yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val) +
                     sq (yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val)))))) := by
    calc finSum Nx (fun ix => finSum Nz (fun iz =>
           dt * (yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val 0 iz.val -
                 yee3dPoyntingY Hz_S0 Hx_S0 Ez_bar Ex_bar Hz_bar Hx_bar ix.val Ny iz.val)))
      _ = finSum Nx (fun ix => finSum Nz (fun iz =>
            -(dt * (Y_rad_S ix.val iz.val *
                      (sq (Ez_bar ix.val 0 iz.val) + sq (Ex_bar ix.val 0 iz.val)) +
                    Z_rad_N ix.val iz.val *
                      (sq (yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val) +
                       sq (yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val)))))) := by
          apply finSum_congr
          intro ix
          apply finSum_congr
          intro iz
          have hs := h_bc_S ix.val iz.val ix.isLt iz.isLt
          have hn := h_bc_N ix.val iz.val ix.isLt iz.isLt
          unfold yee3dPoyntingY
          show dt * ((Ez_bar ix.val 0 iz.val * Hx_S0 ix.val iz.val -
                      Ex_bar ix.val 0 iz.val * Hz_S0 ix.val iz.val) -
                     (Ez_bar ix.val Ny iz.val * yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val -
                      Ex_bar ix.val Ny iz.val * yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val)) = _
          rw [hs.1, hs.2, hn.1, hn.2]
          exact lortel_silver_muller_wall_pair dt _ _ _ _ _ _
      _ = -(finSum Nx (fun ix => finSum Nz (fun iz =>
            dt * (Y_rad_S ix.val iz.val *
                    (sq (Ez_bar ix.val 0 iz.val) + sq (Ex_bar ix.val 0 iz.val)) +
                  Z_rad_N ix.val iz.val *
                    (sq (yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val) +
                     sq (yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val)))))) := by
          rw [finSum_congr (fun ix => finSum_neg Nz _), finSum_neg Nx _]
  have h_bt_neg :
      finSum Nx (fun ix => finSum Ny (fun iy =>
        dt * (yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val 0 -
              yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val Nz))) =
        -(finSum Nx (fun ix => finSum Ny (fun iy =>
            dt * (Y_rad_B ix.val iy.val *
                    (sq (Ex_bar ix.val iy.val 0) + sq (Ey_bar ix.val iy.val 0)) +
                  Z_rad_T ix.val iy.val *
                    (sq (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz) +
                     sq (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz)))))) := by
    calc finSum Nx (fun ix => finSum Ny (fun iy =>
           dt * (yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val 0 -
                 yee3dPoyntingZ Hx_B0 Hy_B0 Ex_bar Ey_bar Hx_bar Hy_bar ix.val iy.val Nz)))
      _ = finSum Nx (fun ix => finSum Ny (fun iy =>
            -(dt * (Y_rad_B ix.val iy.val *
                      (sq (Ex_bar ix.val iy.val 0) + sq (Ey_bar ix.val iy.val 0)) +
                    Z_rad_T ix.val iy.val *
                      (sq (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz) +
                       sq (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz)))))) := by
          apply finSum_congr
          intro ix
          apply finSum_congr
          intro iy
          have hb := h_bc_B ix.val iy.val ix.isLt iy.isLt
          have ht := h_bc_T ix.val iy.val ix.isLt iy.isLt
          unfold yee3dPoyntingZ
          show dt * ((Ex_bar ix.val iy.val 0 * Hy_B0 ix.val iy.val -
                      Ey_bar ix.val iy.val 0 * Hx_B0 ix.val iy.val) -
                     (Ex_bar ix.val iy.val Nz * yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz -
                      Ey_bar ix.val iy.val Nz * yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz)) = _
          rw [hb.1, hb.2, ht.1, ht.2]
          exact lortel_silver_muller_wall_pair dt _ _ _ _ _ _
      _ = -(finSum Nx (fun ix => finSum Ny (fun iy =>
            dt * (Y_rad_B ix.val iy.val *
                    (sq (Ex_bar ix.val iy.val 0) + sq (Ey_bar ix.val iy.val 0)) +
                  Z_rad_T ix.val iy.val *
                    (sq (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz) +
                     sq (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz)))))) := by
          rw [finSum_congr (fun ix => finSum_neg Ny _), finSum_neg Nx _]
  have h_phi_eq : Phi_6walls = -Q_rad3D := by
    unfold Phi_6walls yee3dSixWallPoyntingFlux Q_rad3D yee3dSixWallRadLoss
    rw [h_ew_neg, h_ns_neg, h_bt_neg, ← neg_add, ← neg_add]
  have h_qrad_nn : (0 : F) ≤ Q_rad3D := by
    unfold Q_rad3D yee3dSixWallRadLoss
    apply add_nonneg
    · apply add_nonneg
      · apply finSum_nonneg Ny
        intro iy
        apply finSum_nonneg Nz
        intro iz
        have hr := h_rad_EW_nn iy.val iz.val iy.isLt iz.isLt
        exact mul_nonneg h_dt (add_nonneg
          (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
      · apply finSum_nonneg Nx
        intro ix
        apply finSum_nonneg Nz
        intro iz
        have hr := h_rad_NS_nn ix.val iz.val ix.isLt iz.isLt
        exact mul_nonneg h_dt (add_nonneg
          (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    · apply finSum_nonneg Nx
      intro ix
      apply finSum_nonneg Ny
      intro iy
      have hr := h_rad_BT_nn ix.val iy.val ix.isLt iy.isLt
      exact mul_nonneg h_dt (add_nonneg
        (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have h_vol : (E_vol_1 - E_vol_0) + Q_joule3D = Phi_6walls + W_port3D :=
    emergent_yee3d_volume_poynting_balance Nx Ny Nz dt
      Cx Cy Cz Lx Ly Lz Gx Gy Gz
      Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
      Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
      Jx_port Jy_port Jz_port
      Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
      h_Ex_bar h_Ey_bar h_Ez_bar h_Hx_bar h_Hy_bar h_Hz_bar
      h_faraday_x h_faraday_y h_faraday_z
      h_ampere_x h_ampere_y h_ampere_z
  have h_bal_neg : (E_vol_1 - E_vol_0) + Q_joule3D = -Q_rad3D + W_port3D := by
    rw [h_vol, h_phi_eq]
  have h_bal_lhs : (E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = W_port3D := by
    rw [h_bal_neg, add_comm (-Q_rad3D) W_port3D, ← sub_eq_add_neg W_port3D Q_rad3D,
        sub_add_cancel W_port3D Q_rad3D]
  exact ⟨h_phi_eq, h_qrad_nn, h_bal_neg, h_bal_lhs⟩

/-- **Theorem 30.6a (`emergent_yee3d_volume_energy_and_joule_nonneg`)**:
    In any passive 3D medium (`Cx, Cy, Cz, Lx, Ly, Lz ≥ 0` and `Gx, Gy, Gz ≥ 0`, `0 ≤ dt`),
    both the 6-field 3D stored electromagnetic energy `E_vol` and the 3D Ohmic Joule dissipation
    `Q_joule3D` are unconditionally non-negative. -/
theorem emergent_yee3d_volume_energy_and_joule_nonneg
    (Nx Ny Nz : Nat) (dt : F)
    (Cx Cy Cz Lx Ly Lz Gx Gy Gz Ex Ey Ez Hx Hy Hz Ex_bar Ey_bar Ez_bar : Nat → Nat → Nat → F)
    (h_dt : (0 : F) ≤ dt)
    (h_lc_nn : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      (0 : F) ≤ Cx x y z ∧ (0 : F) ≤ Cy x y z ∧ (0 : F) ≤ Cz x y z ∧
      (0 : F) ≤ Lx x y z ∧ (0 : F) ≤ Ly x y z ∧ (0 : F) ≤ Lz x y z)
    (h_g_nn : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      (0 : F) ≤ Gx x y z ∧ (0 : F) ≤ Gy x y z ∧ (0 : F) ≤ Gz x y z) :
    (0 : F) ≤ yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex Ey Ez Hx Hy Hz ∧
    (0 : F) ≤ yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar := by
  have h_inv2 : (0 : F) ≤ inv 2 := le_of_lt (inv_pos two_pos)
  have h_half_nn : ∀ {m u : F}, (0 : F) ≤ m → (0 : F) ≤ (m * sq u) / 2 := by
    intro m u hm
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg hm (sq_nonneg u)) h_inv2
  constructor
  · unfold yee3dVolumeEnergy yee3dVoxelEnergy
    apply lortel_finSum3_nonneg Nx Ny Nz
    intro ix iy iz
    have hlc := h_lc_nn ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt
    exact add_nonneg
      (add_nonneg
        (add_nonneg (h_half_nn hlc.1) (h_half_nn hlc.2.1))
        (h_half_nn hlc.2.2.1))
      (add_nonneg
        (add_nonneg (h_half_nn hlc.2.2.2.1) (h_half_nn hlc.2.2.2.2.1))
        (h_half_nn hlc.2.2.2.2.2))
  · unfold yee3dVolumeJouleHeat
    apply lortel_finSum3_nonneg Nx Ny Nz
    intro ix iy iz
    have hg := h_g_nn ix.val iy.val iz.val ix.isLt iy.isLt iz.isLt
    exact mul_nonneg h_dt
      (add_nonneg
        (add_nonneg
          (mul_nonneg hg.1 (sq_nonneg _))
          (mul_nonneg hg.2.1 (sq_nonneg _)))
        (mul_nonneg hg.2.2 (sq_nonneg _)))

/-- **Theorem 30.6b (`emergent_yee3d_passive_radiative_decay`)**:
    In any undriven (`W_port3D = 0`) passive 3D Maxwell Yee volume (`0 ≤ Q_joule3D`, `0 ≤ Q_rad3D`)
    satisfying `(E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = 0`, total 3D electromagnetic energy
    monotonically decays (`E_vol_1 ≤ E_vol_0`, with exact conservation `E_vol_1 = E_vol_0` in a
    lossless PEC/PMC cavity `Q_joule3D = 0 ∧ Q_rad3D = 0`). -/
theorem emergent_yee3d_passive_radiative_decay
    {E_vol_0 E_vol_1 Q_joule3D Q_rad3D : F}
    (h_bal : (E_vol_1 - E_vol_0) + Q_joule3D + Q_rad3D = 0)
    (h_joule_nn : (0 : F) ≤ Q_joule3D)
    (h_rad_nn : (0 : F) ≤ Q_rad3D) :
    E_vol_1 + (Q_joule3D + Q_rad3D) = E_vol_0 ∧
    E_vol_1 ≤ E_vol_0 := by
  have h_assoc : (E_vol_1 - E_vol_0) + (Q_joule3D + Q_rad3D) = 0 := by
    rw [← add_assoc]
    exact h_bal
  have h_diff : E_vol_0 - E_vol_1 = Q_joule3D + Q_rad3D := by
    have h_neg := eq_neg_of_add_eq_zero h_assoc
    rw [neg_sub E_vol_1 E_vol_0] at h_neg
    exact h_neg.symm
  have h_cons : E_vol_1 + (Q_joule3D + Q_rad3D) = E_vol_0 := by
    rw [← h_diff, add_comm E_vol_1 (E_vol_0 - E_vol_1), sub_add_cancel]
  have h_le : E_vol_1 ≤ E_vol_0 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_diff]
    exact add_nonneg h_joule_nn h_rad_nn
  exact ⟨h_cons, h_le⟩

/-- **Theorem 30.6c (`emergent_yee3d_six_wall_radiation_strict_pos`)**:
    Strict positivity of 3D spatial radiation damping (`0 < Q_rad3D`) whenever `0 < dt` and at
    least one boundary patch (e.g., on the West radiation wall `x = 0` at `(y0, z0)`) has positive
    Silver-Müller admittance `0 < Y_rad_W y0.val z0.val` and non-zero tangential wave field
    `Ey_bar 0 y0.val z0.val ≠ 0`. -/
theorem emergent_yee3d_six_wall_radiation_strict_pos
    (Nx Ny Nz : Nat) (dt : F)
    (Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T : Nat → Nat → F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0 : Nat → Nat → F)
    (Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar : Nat → Nat → Nat → F)
    (y0 : Fin Ny) (z0 : Fin Nz)
    (h_dt : (0 : F) < dt)
    (h_rad_EW_nn : ∀ y z : Nat, y < Ny → z < Nz →
      (0 : F) ≤ Y_rad_W y z ∧ (0 : F) ≤ Z_rad_E y z)
    (h_rad_NS_nn : ∀ x z : Nat, x < Nx → z < Nz →
      (0 : F) ≤ Y_rad_S x z ∧ (0 : F) ≤ Z_rad_N x z)
    (h_rad_BT_nn : ∀ x y : Nat, x < Nx → y < Ny →
      (0 : F) ≤ Y_rad_B x y ∧ (0 : F) ≤ Z_rad_T x y)
    (h_yW_pos : (0 : F) < Y_rad_W y0.val z0.val)
    (h_Ey_ne : Ey_bar 0 y0.val z0.val ≠ 0) :
    (0 : F) <
      yee3dSixWallRadLoss Nx Ny Nz dt
        Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T
        Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
        Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar := by
  unfold yee3dSixWallRadLoss
  have h_dt_nn : (0 : F) ≤ dt := le_of_lt h_dt
  have h_ew_pos :
      (0 : F) < finSum Ny (fun iy => finSum Nz (fun iz =>
        dt * (Y_rad_W iy.val iz.val *
                (sq (Ey_bar 0 iy.val iz.val) + sq (Ez_bar 0 iy.val iz.val)) +
              Z_rad_E iy.val iz.val *
                (sq (yee3dShiftX Hz_W0 Hz_bar Nx iy.val iz.val) +
                 sq (yee3dShiftX Hy_W0 Hy_bar Nx iy.val iz.val))))) := by
    apply finSum_pos_of_pos_at Ny _ _ y0
    · apply finSum_pos_of_pos_at Nz _ _ z0
      · have hr0 := h_rad_EW_nn y0.val z0.val y0.isLt z0.isLt
        have h_e_pos : (0 : F) < sq (Ey_bar 0 y0.val z0.val) + sq (Ez_bar 0 y0.val z0.val) :=
          add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h_Ey_ne) (sq_nonneg _)
        have h_w_pos :
            (0 : F) < Y_rad_W y0.val z0.val *
              (sq (Ey_bar 0 y0.val z0.val) + sq (Ez_bar 0 y0.val z0.val)) :=
          OrderedField.mul_pos h_yW_pos h_e_pos
        have h_e_nn :
            (0 : F) ≤ Z_rad_E y0.val z0.val *
              (sq (yee3dShiftX Hz_W0 Hz_bar Nx y0.val z0.val) +
               sq (yee3dShiftX Hy_W0 Hy_bar Nx y0.val z0.val)) :=
          mul_nonneg hr0.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))
        exact OrderedField.mul_pos h_dt (add_pos_of_pos_of_nonneg h_w_pos h_e_nn)
      · intro iz
        have hr := h_rad_EW_nn y0.val iz.val y0.isLt iz.isLt
        exact mul_nonneg h_dt_nn (add_nonneg
          (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    · intro iy
      apply finSum_nonneg Nz
      intro iz
      have hr := h_rad_EW_nn iy.val iz.val iy.isLt iz.isLt
      exact mul_nonneg h_dt_nn (add_nonneg
        (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have h_ns_nn :
      (0 : F) ≤ finSum Nx (fun ix => finSum Nz (fun iz =>
        dt * (Y_rad_S ix.val iz.val *
                (sq (Ez_bar ix.val 0 iz.val) + sq (Ex_bar ix.val 0 iz.val)) +
              Z_rad_N ix.val iz.val *
                (sq (yee3dShiftY Hx_S0 Hx_bar ix.val Ny iz.val) +
                 sq (yee3dShiftY Hz_S0 Hz_bar ix.val Ny iz.val))))) := by
    apply finSum_nonneg Nx
    intro ix
    apply finSum_nonneg Nz
    intro iz
    have hr := h_rad_NS_nn ix.val iz.val ix.isLt iz.isLt
    exact mul_nonneg h_dt_nn (add_nonneg
      (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have h_bt_nn :
      (0 : F) ≤ finSum Nx (fun ix => finSum Ny (fun iy =>
        dt * (Y_rad_B ix.val iy.val *
                (sq (Ex_bar ix.val iy.val 0) + sq (Ey_bar ix.val iy.val 0)) +
              Z_rad_T ix.val iy.val *
                (sq (yee3dShiftZ Hy_B0 Hy_bar ix.val iy.val Nz) +
                 sq (yee3dShiftZ Hx_B0 Hx_bar ix.val iy.val Nz))))) := by
    apply finSum_nonneg Nx
    intro ix
    apply finSum_nonneg Ny
    intro iy
    have hr := h_rad_BT_nn ix.val iy.val ix.isLt iy.isLt
    exact mul_nonneg h_dt_nn (add_nonneg
      (mul_nonneg hr.1 (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg hr.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h_ew_pos h_ns_nn) h_bt_nn

/-- Constructive 3D Kronecker delta collapse over an `Nx × Ny × Nz` volume (zero `Classical.choice`). -/
theorem emergent_yee3d_finSum3_ite_eq
    (Nx Ny Nz : Nat) (x0 : Fin Nx) (y0 : Fin Ny) (z0 : Fin Nz)
    (g : Fin Nx → Fin Ny → Fin Nz → F) :
    finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
      if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0))) =
      g x0 y0 z0 := by
  have h_plane :
      ∀ (ix : Fin Nx) (iy : Fin Ny),
        finSum Nz (fun iz => if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0) =
          if x0 = ix ∧ y0 = iy then g ix iy z0 else 0 := by
    intro ix iy
    cases (inferInstance : Decidable (x0 = ix ∧ y0 = iy)) with
    | isTrue hxy =>
      rw [if_pos hxy]
      have h_z :
          finSum Nz (fun iz => if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0) =
          finSum Nz (fun iz => if z0 = iz then g ix iy iz else 0) := by
        apply finSum_congr
        intro iz
        cases (inferInstance : Decidable (z0 = iz)) with
        | isTrue hz => rw [if_pos ⟨hxy.1, hxy.2, hz⟩, if_pos hz]
        | isFalse hz =>
          have hnot : ¬(x0 = ix ∧ y0 = iy ∧ z0 = iz) := fun h => hz h.2.2
          rw [if_neg hnot, if_neg hz]
      rw [h_z]
      exact finSum_ite_eq Nz z0 (fun iz => g ix iy iz)
    | isFalse hxy =>
      rw [if_neg hxy]
      have h0 :
          finSum Nz (fun iz => if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0) =
          finSum Nz (fun _ => (0 : F)) := by
        apply finSum_congr
        intro iz
        have hnot : ¬(x0 = ix ∧ y0 = iy ∧ z0 = iz) := fun h => hxy ⟨h.1, h.2.1⟩
        exact if_neg hnot
      rw [h0]
      exact finSum_zero Nz
  have h_line :
      ∀ (ix : Fin Nx),
        finSum Ny (fun iy => if x0 = ix ∧ y0 = iy then g ix iy z0 else 0) =
          if x0 = ix then g ix y0 z0 else 0 := by
    intro ix
    cases (inferInstance : Decidable (x0 = ix)) with
    | isTrue hx =>
      rw [if_pos hx]
      have h_y :
          finSum Ny (fun iy => if x0 = ix ∧ y0 = iy then g ix iy z0 else 0) =
          finSum Ny (fun iy => if y0 = iy then g ix iy z0 else 0) := by
        apply finSum_congr
        intro iy
        cases (inferInstance : Decidable (y0 = iy)) with
        | isTrue hy => rw [if_pos ⟨hx, hy⟩, if_pos hy]
        | isFalse hy =>
          have hnot : ¬(x0 = ix ∧ y0 = iy) := fun h => hy h.2
          rw [if_neg hnot, if_neg hy]
      rw [h_y]
      exact finSum_ite_eq Ny y0 (fun iy => g ix iy z0)
    | isFalse hx =>
      rw [if_neg hx]
      have h0 :
          finSum Ny (fun iy => if x0 = ix ∧ y0 = iy then g ix iy z0 else 0) =
          finSum Ny (fun _ => (0 : F)) := by
        apply finSum_congr
        intro iy
        have hnot : ¬(x0 = ix ∧ y0 = iy) := fun h => hx h.1
        exact if_neg hnot
      rw [h0]
      exact finSum_zero Ny
  calc finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
         if x0 = ix ∧ y0 = iy ∧ z0 = iz then g ix iy iz else 0)))
    _ = finSum Nx (fun ix => finSum Ny (fun iy =>
          if x0 = ix ∧ y0 = iy then g ix iy z0 else 0)) :=
        finSum_congr (fun ix => finSum_congr (fun iy => h_plane ix iy))
    _ = finSum Nx (fun ix => if x0 = ix then g ix y0 z0 else 0) :=
        finSum_congr h_line
    _ = g x0 y0 z0 := finSum_ite_eq Nx x0 (fun ix => g ix y0 z0)

/-- Collapse of 3D volume port work when two $z$-directed dipole/via circuit ports at
    `(x1, y1, z1)` and `(x2, y2, z2)` inject currents `i_C1` and `i_C2` into the 3D Yee volume. -/
theorem emergent_yee3d_two_port_work_collapse
    (Nx Ny Nz : Nat) (dt i_C1 i_C2 : F)
    (x1 x2 : Fin Nx) (y1 y2 : Fin Ny) (z1 z2 : Fin Nz)
    (Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port : Nat → Nat → Nat → F)
    (h_jx0 : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz), Jx_port ix.val iy.val iz.val = 0)
    (h_jy0 : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz), Jy_port ix.val iy.val iz.val = 0)
    (h_jz : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz),
      Jz_port ix.val iy.val iz.val =
        (if x1 = ix ∧ y1 = iy ∧ z1 = iz then i_C1 else 0) +
        (if x2 = ix ∧ y2 = iy ∧ z2 = iz then i_C2 else 0)) :
    yee3dVolumePortWork Nx Ny Nz dt Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port =
      dt * (Ez_bar x1.val y1.val z1.val * i_C1) + dt * (Ez_bar x2.val y2.val z2.val * i_C2) := by
  unfold yee3dVolumePortWork
  let f1 := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    if x1 = ix ∧ y1 = iy ∧ z1 = iz then dt * (Ez_bar ix.val iy.val iz.val * i_C1) else 0
  let f2 := fun (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz) =>
    if x2 = ix ∧ y2 = iy ∧ z2 = iz then dt * (Ez_bar ix.val iy.val iz.val * i_C2) else 0
  have h_vox :
      ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz),
        dt * ((Ex_bar ix.val iy.val iz.val * Jx_port ix.val iy.val iz.val +
               Ey_bar ix.val iy.val iz.val * Jy_port ix.val iy.val iz.val) +
              Ez_bar ix.val iy.val iz.val * Jz_port ix.val iy.val iz.val) =
          f1 ix iy iz + f2 ix iy iz := by
    intro ix iy iz
    rw [h_jx0 ix iy iz, h_jy0 ix iy iz, mul_zero, mul_zero, add_zero, zero_add,
        h_jz ix iy iz, mul_add (Ez_bar ix.val iy.val iz.val), mul_add dt,
        mul_ite_zero (x1 = ix ∧ y1 = iy ∧ z1 = iz) (Ez_bar ix.val iy.val iz.val) i_C1,
        mul_ite_zero (x1 = ix ∧ y1 = iy ∧ z1 = iz) dt (Ez_bar ix.val iy.val iz.val * i_C1),
        mul_ite_zero (x2 = ix ∧ y2 = iy ∧ z2 = iz) (Ez_bar ix.val iy.val iz.val) i_C2,
        mul_ite_zero (x2 = ix ∧ y2 = iy ∧ z2 = iz) dt (Ez_bar ix.val iy.val iz.val * i_C2)]
  calc finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
         dt * ((Ex_bar ix.val iy.val iz.val * Jx_port ix.val iy.val iz.val +
                Ey_bar ix.val iy.val iz.val * Jy_port ix.val iy.val iz.val) +
               Ez_bar ix.val iy.val iz.val * Jz_port ix.val iy.val iz.val))))
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
          f1 ix iy iz + f2 ix iy iz))) := lortel_finSum3_congr h_vox
    _ = finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f1 ix iy iz))) +
        finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz => f2 ix iy iz))) :=
        lortel_finSum3_add Nx Ny Nz f1 f2
    _ = dt * (Ez_bar x1.val y1.val z1.val * i_C1) + dt * (Ez_bar x2.val y2.val z2.val * i_C2) := by
        rw [emergent_yee3d_finSum3_ite_eq Nx Ny Nz x1 y1 z1
              (fun ix iy iz => dt * (Ez_bar ix.val iy.val iz.val * i_C1)),
            emergent_yee3d_finSum3_ite_eq Nx Ny Nz x2 y2 z2
              (fun ix iy iz => dt * (Ez_bar ix.val iy.val iz.val * i_C2))]

/-- **Theorem 30.6d (`emergent_yee3d_radiation_damped_two_cap_accounting`)**:
    3D Full-Wave Maxwell Resolution of the Lossless (`Gx = Gy = Gz = 0`) Two-Capacitor Paradox:
    When two lumped capacitors `0 < C1` and `0 < C2` at arbitrary 3D voxel coordinates
    `(x1, y1, z1)` and `(x2, y2, z2)` are coupled purely through a lossless 6-field `Nx × Ny × Nz`
    3D Maxwell Yee volume terminated by passive 6-wall Silver-Müller radiation boundaries (`0 ≤ dt`),
    exact total 3D electromagnetic energy conservation and radiative Lyapunov decay emerge with
    ZERO Ohmic resistance:
    - `(E_C1_1 + E_C2_1 + E_vol_1) + Q_rad3D = E_C1_0 + E_C2_0 + E_vol_0`
    - `0 ≤ Q_rad3D`
    - `E_C1_1 + E_C2_1 + E_vol_1 ≤ E_C1_0 + E_C2_0 + E_vol_0`! -/
theorem emergent_yee3d_radiation_damped_two_cap_accounting
    (Nx Ny Nz : Nat) (dt C1 C2 vC1_0 vC1_1 vC2_0 vC2_1 vC1_bar vC2_bar i_C1 i_C2 : F)
    (x1 x2 : Fin Nx) (y1 y2 : Fin Ny) (z1 z2 : Fin Nz)
    (Cx Cy Cz Lx Ly Lz Gx Gy Gz
     Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
     Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
     Jx_port Jy_port Jz_port : Nat → Nat → Nat → F)
    (Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
     Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T : Nat → Nat → F)
    (h_dt : (0 : F) ≤ dt)
    (h_lossless : ∀ x y z : Nat, Gx x y z = 0 ∧ Gy x y z = 0 ∧ Gz x y z = 0)
    (h_rad_EW_nn : ∀ y z : Nat, y < Ny → z < Nz →
      (0 : F) ≤ Y_rad_W y z ∧ (0 : F) ≤ Z_rad_E y z)
    (h_rad_NS_nn : ∀ x z : Nat, x < Nx → z < Nz →
      (0 : F) ≤ Y_rad_S x z ∧ (0 : F) ≤ Z_rad_N x z)
    (h_rad_BT_nn : ∀ x y : Nat, x < Nx → y < Ny →
      (0 : F) ≤ Y_rad_B x y ∧ (0 : F) ≤ Z_rad_T x y)
    (h_bc_W : ∀ y z : Nat, y < Ny → z < Nz →
      Hz_W0 y z = -(Y_rad_W y z * Ey_bar 0 y z) ∧
      Hy_W0 y z = Y_rad_W y z * Ez_bar 0 y z)
    (h_bc_E : ∀ y z : Nat, y < Ny → z < Nz →
      Ey_bar Nx y z = Z_rad_E y z * yee3dShiftX Hz_W0 Hz_bar Nx y z ∧
      Ez_bar Nx y z = -(Z_rad_E y z * yee3dShiftX Hy_W0 Hy_bar Nx y z))
    (h_bc_S : ∀ x z : Nat, x < Nx → z < Nz →
      Hx_S0 x z = -(Y_rad_S x z * Ez_bar x 0 z) ∧
      Hz_S0 x z = Y_rad_S x z * Ex_bar x 0 z)
    (h_bc_N : ∀ x z : Nat, x < Nx → z < Nz →
      Ez_bar x Ny z = Z_rad_N x z * yee3dShiftY Hx_S0 Hx_bar x Ny z ∧
      Ex_bar x Ny z = -(Z_rad_N x z * yee3dShiftY Hz_S0 Hz_bar x Ny z))
    (h_bc_B : ∀ x y : Nat, x < Nx → y < Ny →
      Hy_B0 x y = -(Y_rad_B x y * Ex_bar x y 0) ∧
      Hx_B0 x y = Y_rad_B x y * Ey_bar x y 0)
    (h_bc_T : ∀ x y : Nat, x < Nx → y < Ny →
      Ex_bar x y Nz = Z_rad_T x y * yee3dShiftZ Hy_B0 Hy_bar x y Nz ∧
      Ey_bar x y Nz = -(Z_rad_T x y * yee3dShiftZ Hx_B0 Hx_bar x y Nz))
    (h_Ex_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ex_bar x y z = (Ex0 x y z + Ex1 x y z) / (1 + 1))
    (h_Ey_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ey_bar x y z = (Ey0 x y z + Ey1 x y z) / (1 + 1))
    (h_Ez_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ez_bar x y z = (Ez0 x y z + Ez1 x y z) / (1 + 1))
    (h_Hx_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hx_bar x y z = (Hx0 x y z + Hx1 x y z) / (1 + 1))
    (h_Hy_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hy_bar x y z = (Hy0 x y z + Hy1 x y z) / (1 + 1))
    (h_Hz_bar : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Hz_bar x y z = (Hz0 x y z + Hz1 x y z) / (1 + 1))
    (h_faraday_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lx x y z * (Hx1 x y z - Hx0 x y z) = -(dt * yee3dCurlX Ey_bar Ez_bar x y z))
    (h_faraday_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Ly x y z * (Hy1 x y z - Hy0 x y z) = -(dt * yee3dCurlY Ez_bar Ex_bar x y z))
    (h_faraday_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Lz x y z * (Hz1 x y z - Hz0 x y z) = -(dt * yee3dCurlZ Ex_bar Ey_bar x y z))
    (h_ampere_x : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cx x y z * (Ex1 x y z - Ex0 x y z) =
        dt * (yee3dDualCurlX Hz_S0 Hy_B0 Hy_bar Hz_bar x y z + Jx_port x y z - Gx x y z * Ex_bar x y z))
    (h_ampere_y : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cy x y z * (Ey1 x y z - Ey0 x y z) =
        dt * (yee3dDualCurlY Hx_B0 Hz_W0 Hz_bar Hx_bar x y z + Jy_port x y z - Gy x y z * Ey_bar x y z))
    (h_ampere_z : ∀ x y z : Nat, x < Nx → y < Ny → z < Nz →
      Cz x y z * (Ez1 x y z - Ez0 x y z) =
        dt * (yee3dDualCurlZ Hy_W0 Hx_S0 Hx_bar Hy_bar x y z + Jz_port x y z - Gz x y z * Ez_bar x y z))
    (h_jx0 : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz), Jx_port ix.val iy.val iz.val = 0)
    (h_jy0 : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz), Jy_port ix.val iy.val iz.val = 0)
    (h_jz : ∀ (ix : Fin Nx) (iy : Fin Ny) (iz : Fin Nz),
      Jz_port ix.val iy.val iz.val =
        (if x1 = ix ∧ y1 = iy ∧ z1 = iz then i_C1 else 0) +
        (if x2 = ix ∧ y2 = iy ∧ z2 = iz then i_C2 else 0))
    (h_cap1 : C1 * (vC1_1 - vC1_0) = -(dt * i_C1))
    (h_mid1 : vC1_bar = (vC1_0 + vC1_1) / (1 + 1))
    (h_via1 : Ez_bar x1.val y1.val z1.val = vC1_bar)
    (h_cap2 : C2 * (vC2_1 - vC2_0) = -(dt * i_C2))
    (h_mid2 : vC2_bar = (vC2_0 + vC2_1) / (1 + 1))
    (h_via2 : Ez_bar x2.val y2.val z2.val = vC2_bar) :
    let E_C1_0  := (C1 * sq vC1_0) / 2
    let E_C1_1  := (C1 * sq vC1_1) / 2
    let E_C2_0  := (C2 * sq vC2_0) / 2
    let E_C2_1  := (C2 * sq vC2_1) / 2
    let E_vol_0 := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex0 Ey0 Ez0 Hx0 Hy0 Hz0
    let E_vol_1 := yee3dVolumeEnergy Nx Ny Nz Cx Cy Cz Lx Ly Lz Ex1 Ey1 Ez1 Hx1 Hy1 Hz1
    let Q_rad3D := yee3dSixWallRadLoss Nx Ny Nz dt
                     Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T
                     Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
                     Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
    (E_C1_1 + E_C2_1 + E_vol_1) + Q_rad3D = E_C1_0 + E_C2_0 + E_vol_0 ∧
    (0 : F) ≤ Q_rad3D ∧
    E_C1_1 + E_C2_1 + E_vol_1 ≤ E_C1_0 + E_C2_0 + E_vol_0 := by
  intro E_C1_0 E_C1_1 E_C2_0 E_C2_1 E_vol_0 E_vol_1 Q_rad3D
  have h_rad :=
    emergent_yee3d_radiation_damped_volume_balance Nx Ny Nz dt
      Cx Cy Cz Lx Ly Lz Gx Gy Gz
      Ex0 Ex1 Ey0 Ey1 Ez0 Ez1 Hx0 Hx1 Hy0 Hy1 Hz0 Hz1
      Ex_bar Ey_bar Ez_bar Hx_bar Hy_bar Hz_bar
      Jx_port Jy_port Jz_port
      Hy_W0 Hz_W0 Hz_S0 Hx_S0 Hx_B0 Hy_B0
      Y_rad_W Z_rad_E Y_rad_S Z_rad_N Y_rad_B Z_rad_T
      h_dt h_rad_EW_nn h_rad_NS_nn h_rad_BT_nn
      h_bc_W h_bc_E h_bc_S h_bc_N h_bc_B h_bc_T
      h_Ex_bar h_Ey_bar h_Ez_bar h_Hx_bar h_Hy_bar h_Hz_bar
      h_faraday_x h_faraday_y h_faraday_z
      h_ampere_x h_ampere_y h_ampere_z
  have h_qrad_nn : (0 : F) ≤ Q_rad3D := h_rad.2.1
  have h_joule_zero : yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar = 0 := by
    unfold yee3dVolumeJouleHeat
    calc finSum Nx (fun ix => finSum Ny (fun iy => finSum Nz (fun iz =>
           dt * ((Gx ix.val iy.val iz.val * sq (Ex_bar ix.val iy.val iz.val) +
                  Gy ix.val iy.val iz.val * sq (Ey_bar ix.val iy.val iz.val)) +
                 Gz ix.val iy.val iz.val * sq (Ez_bar ix.val iy.val iz.val)))))
      _ = finSum Nx (fun _ => finSum Ny (fun _ => finSum Nz (fun _ => (0 : F)))) := by
          apply lortel_finSum3_congr
          intro ix iy iz
          have hl := h_lossless ix.val iy.val iz.val
          rw [hl.1, hl.2.1, hl.2.2, zero_mul, zero_mul, zero_mul, add_zero, add_zero, mul_zero]
      _ = 0 := lortel_finSum3_zero Nx Ny Nz
  have h_wport :
      yee3dVolumePortWork Nx Ny Nz dt Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port =
        dt * (vC1_bar * i_C1) + dt * (vC2_bar * i_C2) := by
    rw [emergent_yee3d_two_port_work_collapse Nx Ny Nz dt i_C1 i_C2
          x1 x2 y1 y2 z1 z2 Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port h_jx0 h_jy0 h_jz,
        h_via1, h_via2]
  have h_vol_step :
      (E_vol_1 - E_vol_0) + Q_rad3D = dt * (vC1_bar * i_C1) + dt * (vC2_bar * i_C2) := by
    have hb :
        (E_vol_1 - E_vol_0) +
          yee3dVolumeJouleHeat Nx Ny Nz dt Gx Gy Gz Ex_bar Ey_bar Ez_bar + Q_rad3D =
          yee3dVolumePortWork Nx Ny Nz dt Ex_bar Ey_bar Ez_bar Jx_port Jy_port Jz_port :=
      h_rad.2.2.2
    rw [h_joule_zero, add_zero, h_wport] at hb
    exact hb
  have h_c1_mid : (vC1_1 + vC1_0) / 2 = vC1_bar := by
    show (vC1_1 + vC1_0) / (1 + 1) = vC1_bar
    rw [add_comm vC1_1 vC1_0]
    exact h_mid1.symm
  have h_c2_mid : (vC2_1 + vC2_0) / 2 = vC2_bar := by
    show (vC2_1 + vC2_0) / (1 + 1) = vC2_bar
    rw [add_comm vC2_1 vC2_0]
    exact h_mid2.symm
  have h_c1_diff : E_C1_1 - E_C1_0 = -(dt * (vC1_bar * i_C1)) := by
    show (C1 * sq vC1_1) / 2 - (C1 * sq vC1_0) / 2 = -(dt * (vC1_bar * i_C1))
    rw [midpoint_quadratic_diff C1 vC1_1 vC1_0, h_c1_mid, h_cap1,
        neg_mul (dt * i_C1) vC1_bar, mul_assoc dt i_C1 vC1_bar, mul_comm i_C1 vC1_bar]
  have h_c2_diff : E_C2_1 - E_C2_0 = -(dt * (vC2_bar * i_C2)) := by
    show (C2 * sq vC2_1) / 2 - (C2 * sq vC2_0) / 2 = -(dt * (vC2_bar * i_C2))
    rw [midpoint_quadratic_diff C2 vC2_1 vC2_0, h_c2_mid, h_cap2,
        neg_mul (dt * i_C2) vC2_bar, mul_assoc dt i_C2 vC2_bar, mul_comm i_C2 vC2_bar]
  let P := dt * (vC1_bar * i_C1) + dt * (vC2_bar * i_C2)
  have h_tot_bal :
      ((E_C1_1 + E_C2_1 + E_vol_1) - (E_C1_0 + E_C2_0 + E_vol_0)) + 0 + Q_rad3D = 0 := by
    rw [add_zero, lortel_three_sub_decomp E_C1_1 E_C2_1 E_vol_1 E_C1_0 E_C2_0 E_vol_0,
        h_c1_diff, h_c2_diff, ← neg_add, add_assoc (-P) (E_vol_1 - E_vol_0) Q_rad3D,
        h_vol_step, neg_add_cancel P]
  have h_decay :=
    emergent_yee3d_passive_radiative_decay h_tot_bal (le_refl 0) h_qrad_nn
  rw [zero_add] at h_decay
  exact ⟨h_decay.1, h_qrad_nn, h_decay.2⟩

/-- **Theorem 30.6e (`emergent_yee3d_trajectory_conservation`)**:
    Multi-step `K : Nat` trajectory 3D radiative Maxwell Yee volume conservation across arbitrary
    variable time steps `dt_k`:
    `(E_vol K - E_vol 0) + cumTrajectorySum (fun k => Q_joule3D k + Q_rad3D k) K = cumTrajectorySum W_port3D K`. -/
theorem emergent_yee3d_trajectory_conservation
    (K : Nat) (E_vol Q_joule3D Q_rad3D W_port3D : Nat → F)
    (h_step : ∀ k : Nat, (E_vol (k + 1) - E_vol k) + Q_joule3D k + Q_rad3D k = W_port3D k) :
    (E_vol K - E_vol 0) + cumTrajectorySum (fun k => Q_joule3D k + Q_rad3D k) K =
      cumTrajectorySum W_port3D K := by
  apply simulator_trajectory_conservation K E_vol (fun k => Q_joule3D k + Q_rad3D k) W_port3D
  intro k
  rw [← add_assoc]
  exact h_step k

end ThreeDimMaxwellYeeSpaceModule



/-! ### Shared Canonical Lemmas (Zero-Duplication Kernel Promotion) -/
section SharedKernelDedup

section
variable {F : Type u} [OrderedField F]
/-- Helper (`manRow_eq_zero_of_mul_right`): `a * k = 0` with `k ≠ 0` forces `a = 0` constructively. -/
theorem manRow_eq_zero_of_mul_right {a k : F} (hk : k ≠ 0) (h : a * k = 0) : a = 0 :=
  eq_of_mul_right_cancel hk (h.trans (zero_mul k).symm)
end

section
variable {F : Type u} [OrderedField F]
theorem kronYd_ite_add (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a + b else (0 : F)) = (if p then a else 0) + (if p then b else 0) := by
  cases inst with
  | isFalse _ => exact (add_zero (0 : F)).symm
  | isTrue _  => rfl
end

section
variable {F : Type u} [OrderedField F]
/-- Exact vanishing `(v_1 - v_2) + (v_2 - v_3) + (v_3 - v_1) = 0` of any closed 3-node
    potential-difference coboundary around a static-flux capacitive triangle. -/
theorem spanQ_triangle_node_coboundary_kvl_zero (v1 v2 v3 : F) :
    (v1 - v2) + (v2 - v3) + (v3 - v1) = 0 := by
  calc ((v1 - v2) + (v2 - v3)) + (v3 - v1)
    _ = (v1 - v3) + (v3 - v1) := by rw [sub_add_sub_cancel v1 v2 v3]
    _ = v1 - v1 := sub_add_sub_cancel v1 v3 v1
    _ = 0 := sub_self v1
end

section
variable {F : Type u} [OrderedField F]
/-- Helper (`negFst_eq_zero_of_mul_pos_left`): `0 < a` and `a * x = 0` imply `x = 0`. -/
theorem shared_283_eq_zero_of_mul_pos_left {a x : F} (ha : (0 : F) < a) (h : a * x = 0) :
    x = 0 := by
  apply eq_of_mul_right_cancel (ne_of_gt ha)
  rw [mul_comm x a, h, zero_mul]
end

section
variable {F : Type u} [OrderedField F]
theorem shared_420_pos_of_mul_pos_left {a b : F} (hab : (0 : F) < a * b) (ha : (0 : F) < a) :
    (0 : F) < b := by
  have hinv : (0 : F) < inv a := inv_pos ha
  have hm : (0 : F) < inv a * (a * b) := OrderedField.mul_pos hinv hab
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul] at hm
  exact hm
end

section
variable {F : Type u} [OrderedField F]
/-- Completion-of-the-square algebraic kernel: `sq (a + b) - 4 * (a * b) = sq (b - a)`. -/
theorem shared_444_sum_sq_sub_four_mul (a b : F) :
    sq (a + b) - (4 : F) * (a * b) = sq (b - a) := by
  have h_4ab : (4 : F) * (a * b) = (a * b + a * b) + (a * b + a * b) := by
    show ((2 : F) + 2) * (a * b) = (a * b + a * b) + (a * b + a * b)
    rw [add_mul, _root_.AxiomaticCircuits.shared_485_p06_two_mul]
  have h_plus : sq (a + b) = (sq a + sq b) + (a * b + a * b) := by
    unfold sq
    rw [mul_add (a + b) a b, add_mul a b a, add_mul a b b, mul_comm b a,
        add_comm (a * b) (b * b), add_add_add_comm]
  have h_minus : sq (b - a) + ((a * b + a * b) + (a * b + a * b)) = sq (a + b) := by
    have h_sub_exp : sq (b - a) = (sq b + sq a) - (a * b + a * b) := by
      unfold sq
      rw [mul_sub (b - a) b a, sub_mul b a b, sub_mul b a a, mul_comm b a,
          sub_eq_add_neg (b * b - a * b) _, sub_eq_add_neg (b * b) _,
          sub_eq_add_neg (a * b) (a * a), neg_add, neg_neg,
          add_comm (-(a * b)) (a * a), add_add_add_comm, ← neg_add, ← sub_eq_add_neg]
    rw [h_sub_exp, add_comm (sq b) (sq a), ← add_assoc, sub_add_cancel, h_plus]
  rw [← h_minus, h_4ab, add_sub_cancel]
end

section
variable {F : Type u} [OrderedField F]
/-- Local algebraic helper: `(g * x) / g = x` for `g ≠ 0`. -/
theorem shared_448_mul_div_cancel_left_ne (x : F) {g : F} (hg : g ≠ 0) : (g * x) / g = x := by
  rw [mul_comm g x, mul_div_cancel_right x hg]
end

section
variable {F : Type u} [OrderedField F]
theorem shared_547_three_add_one : (3 : F) + 1 = 4 := by
  show ((1 : F) + 1 + 1) + 1 = (1 + 1) + (1 + 1)
  rw [add_assoc (1 + 1) 1 1]
end

section
variable {F : Type u} [OrderedField F]
theorem shared_560_cumTrajectorySum_nonneg (Q : Nat → F) (hQ : ∀ k : Nat, (0 : F) ≤ Q k) :
    ∀ (K : Nat), (0 : F) ≤ cumTrajectorySum Q K
  | 0 => le_refl 0
  | k + 1 => add_nonneg (shared_560_cumTrajectorySum_nonneg Q hQ k) (hQ k)
end

section
variable {F : Type u} [OrderedField F]
/-- Helper (`foster_absF_lt_iff`): `absF x < c ↔ (-c < x ∧ x < c)` constructively via `[DecidableRel]`. -/
theorem shared_632_absF_lt_iff [DecidableRel (fun a b : F => a < b)] (x c : F) :
    absF x < c ↔ (-c < x ∧ x < c) := by
  constructor
  · intro h
    unfold absF at h
    by_cases hlt : x < 0
    · rw [if_pos hlt] at h
      have h_low : -c < x := by
        apply lt_of_sub_pos
        have hid : x - (-c) = c - (-x) := by
          rw [sub_eq_add_neg x (-c), neg_neg, add_comm x c,
              sub_eq_add_neg c (-x), neg_neg]
        rw [hid]
        exact sub_pos_of_lt h
      have hc_pos : (0 : F) < c := OrderedField.lt_trans (neg_pos_of_neg hlt) h
      exact ⟨h_low, OrderedField.lt_trans hlt hc_pos⟩
    · rw [if_neg hlt] at h
      have hx_nn : (0 : F) ≤ x := hyst_not_lt_iff_le.mp hlt
      have hc_pos : (0 : F) < c := by
        cases (le_iff_lt_or_eq 0 x).mp hx_nn with
        | inl hx_pos => exact OrderedField.lt_trans hx_pos h
        | inr hx_zero =>
          rw [← hx_zero] at h
          exact h
      have h_nc_neg : -c < 0 := by
        apply lt_of_sub_pos
        rw [sub_eq_add_neg 0 (-c), zero_add, neg_neg]
        exact hc_pos
      have h_low : -c < x := by
        cases (le_iff_lt_or_eq 0 x).mp hx_nn with
        | inl hx_pos => exact OrderedField.lt_trans h_nc_neg hx_pos
        | inr hx_zero =>
          rw [← hx_zero]
          exact h_nc_neg
      exact ⟨h_low, h⟩
  · intro h
    unfold absF
    by_cases hlt : x < 0
    · rw [if_pos hlt]
      apply lt_of_sub_pos
      have hid : c - (-x) = x - (-c) := by
        rw [sub_eq_add_neg c (-x), neg_neg, add_comm c x,
            sub_eq_add_neg x (-c), neg_neg]
      rw [hid]
      exact sub_pos_of_lt h.1
    · rw [if_neg hlt]
      exact h.2
end

theorem olsen_cross_mul_le_div {F : Type u} [OrderedField F]
    {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  cases (le_iff_lt_or_eq (a * d) (c * b)).mp h with
  | inl hlt => exact le_of_lt (_root_.AxiomaticCircuits.olsen_cross_mul_lt_div hb hd hlt)
  | inr heq =>
      have h_eq : a / b = c / d := by
        apply Eq.symm
        apply (eq_div_iff_mul_eq (ne_of_gt hb)).mpr
        apply eq_of_mul_right_cancel (ne_of_gt hd)
        calc (b * (c / d)) * d
          _ = b * ((c / d) * d) := mul_assoc b (c / d) d
          _ = b * c := by rw [div_mul_cancel c (ne_of_gt hd)]
          _ = a * d := by rw [mul_comm b c, heq]
      rw [h_eq]
      exact le_refl _

section
variable {F : Type u} [OrderedField F]
theorem shared_668_lt_of_mul_pos_right {a b c : F} (hc : (0 : F) < c) (h : a * c < b * c) :
    a < b := by
  have h_sub : (0 : F) < (b - a) * c := by
    rw [sub_mul]
    exact sub_pos_of_lt h
  have h_cinv : (0 : F) < inv c := inv_pos hc
  have h_pos : (0 : F) < ((b - a) * c) * inv c := OrderedField.mul_pos h_sub h_cinv
  rw [mul_assoc (b - a) c (inv c), mul_inv_cancel (ne_of_gt hc), mul_one] at h_pos
  exact lt_of_sub_pos h_pos
end

section
variable {F : Type u} [OrderedField F]
/-- Fixed-point collapse under anticommutation: any amplitude satisfying `x = -x` vanishes identically. -/
theorem shared_772_eq_zero_of_eq_neg_self {x : F} (h : x = -x) : x = 0 := by
  have hsum : (2 : F) * x = 0 := by
    calc (2 : F) * x
      _ = x + x := _root_.AxiomaticCircuits.shared_485_p06_two_mul x
      _ = x + (-x) := congrArg (fun t => x + t) h
      _ = 0 := add_neg_cancel x
  exact eq_of_mul_right_cancel two_ne_zero (by
    rw [mul_comm x 2, zero_mul]
    exact hsum)
end

section
variable {F : Type u} [OrderedField F]
theorem shared_837_sq_sub_add_four_mul (a b : F) :
    (4 : F) * (a * b) + sq (a - b) = sq (a + b) := by
  have h_sub : sq (a - b) = (sq a - (2 : F) * (a * b)) + sq b := by
    calc sq (a - b)
      _ = sq (a + (-b)) := by rw [sub_eq_add_neg]
      _ = sq a + (2 : F) * (a * (-b)) + sq (-b) := _root_.AxiomaticCircuits.shared_664_p01_add_sq a (-b)
      _ = (sq a - (2 : F) * (a * b)) + sq b := by
          rw [mul_neg a b, mul_neg 2 (a * b), ← sub_eq_add_neg (sq a) ((2 : F) * (a * b)),
              _root_.AxiomaticCircuits.shared_490_p06_sq_neg b]
  have h4 : (4 : F) * (a * b) = (2 : F) * (a * b) + (2 : F) * (a * b) := by
    rw [← _root_.AxiomaticCircuits.shared_625_p09_two_mul_two, mul_assoc 2 2 (a * b), _root_.AxiomaticCircuits.shared_485_p06_two_mul]
  calc (4 : F) * (a * b) + sq (a - b)
    _ = ((2 : F) * (a * b) + (2 : F) * (a * b)) + ((sq a - (2 : F) * (a * b)) + sq b) := by
        rw [h4, h_sub]
    _ = ((sq a - (2 : F) * (a * b)) + (2 : F) * (a * b)) + (2 : F) * (a * b) + sq b := by
        rw [← add_assoc ((2 : F) * (a * b) + (2 : F) * (a * b)) (sq a - (2 : F) * (a * b)) (sq b),
            add_comm ((2 : F) * (a * b) + (2 : F) * (a * b)) (sq a - (2 : F) * (a * b)),
            ← add_assoc (sq a - (2 : F) * (a * b)) ((2 : F) * (a * b)) ((2 : F) * (a * b))]
    _ = sq a + (2 : F) * (a * b) + sq b := by rw [sub_add_cancel]
    _ = sq (a + b) := (_root_.AxiomaticCircuits.shared_664_p01_add_sq a b).symm
end

section
variable {F : Type u} [OrderedField F]
/-- **Theorem 98.15 (`gHodge_divergence_add`)**: Additivity of discrete divergence `∂₁(i + j) = ∂₁ i + ∂₁ j`. -/
theorem shared_903_divergence_add {V E : Nat} (G : CircuitGraph V E)
    (i j : Fin E → F) (w : Fin V) :
    divergence G (fun e => i e + j e) w = divergence G i w + divergence G j w := by
  have h_ite_add : ∀ (p : Prop) [inst : Decidable p] (a b : F),
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
    intro p inst a b
    cases inst with
    | isFalse _ => exact (add_zero 0).symm
    | isTrue _ => rfl
  unfold divergence
  rw [← finSum_add]
  apply finSum_congr
  intro e
  rw [h_ite_add (G.src e = w) (i e) (j e), h_ite_add (G.dst e = w) (i e) (j e)]
  exact (sub_add_sub_comm _ _ _ _).symm
end

section
variable {F : Type u} [OrderedField F]
/-- Anticommutation phase non-degeneracy: `-1 ≠ +1` in every `OrderedField F` (characteristic zero). -/
theorem gkpGyr_neg_one_ne_one : -(1 : F) ≠ (1 : F) := by
  intro h
  have h2 : (0 : F) = 2 := by
    calc (0 : F)
      _ = -(1 : F) + 1 := (neg_add_cancel (1 : F)).symm
      _ = (1 : F) + 1 := by rw [h]
  exact two_ne_zero h2.symm
end

section
variable {F : Type u} [OrderedField F]
/-- Exact Brahmagupta–Fibonacci hyperbolic determinant identity:
    `sq (u_1 u_2 + v_1 v_2) - sq (u_1 v_2 + v_1 u_2) = (sq u_1 - sq v_1) * (sq u_2 - sq v_2)`. -/
theorem shared_918_brahmagupta_fibonacci_hyperbolic_identity (u1 v1 u2 v2 : F) :
    sq (u1 * u2 + v1 * v2) - sq (u1 * v2 + v1 * u2) =
    (sq u1 - sq v1) * (sq u2 - sq v2) := by
  rw [_root_.AxiomaticCircuits.shared_528_p09_diff_of_sq (u1 * u2 + v1 * v2) (u1 * v2 + v1 * u2)]
  have hl : (u1 * u2 + v1 * v2) - (u1 * v2 + v1 * u2) = (u1 - v1) * (u2 - v2) := by
    calc (u1 * u2 + v1 * v2) - (u1 * v2 + v1 * u2)
      _ = (u1 * u2 - u1 * v2) + (v1 * v2 - v1 * u2) := (sub_add_sub_comm _ _ _ _).symm
      _ = u1 * (u2 - v2) - v1 * (u2 - v2) := by
          rw [← mul_sub, ← mul_sub, ← neg_sub u2 v2, mul_neg, ← sub_eq_add_neg]
      _ = (u1 - v1) * (u2 - v2) := (sub_mul u1 v1 (u2 - v2)).symm
  have hr : (u1 * u2 + v1 * v2) + (u1 * v2 + v1 * u2) = (u1 + v1) * (u2 + v2) := by
    calc (u1 * u2 + v1 * v2) + (u1 * v2 + v1 * u2)
      _ = (u1 * u2 + u1 * v2) + (v1 * v2 + v1 * u2) := add_add_add_comm _ _ _ _
      _ = u1 * (u2 + v2) + v1 * (u2 + v2) := by
          rw [add_comm (v1 * v2) (v1 * u2), ← mul_add, ← mul_add]
      _ = (u1 + v1) * (u2 + v2) := (add_mul u1 v1 (u2 + v2)).symm
  rw [hl, hr, mul_mul_mul_comm (u1 - v1) (u2 - v2) (u1 + v1) (u2 + v2),
      ← _root_.AxiomaticCircuits.shared_528_p09_diff_of_sq u1 v1, ← _root_.AxiomaticCircuits.shared_528_p09_diff_of_sq u2 v2]
end

section
variable {F : Type u} [OrderedField F]
theorem shared_993_lt_div_iff_of_pos {a b c : F} (hb : (0 : F) < b) :
    c < a / b ↔ c * b < a := by
  have hbn : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a hbn] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [← div_eq_mul_inv a b, mul_assoc c b (inv b), mul_inv_cancel hbn, mul_one] at h1
    exact h1
end

end SharedKernelDedup

end AxiomaticCircuits
