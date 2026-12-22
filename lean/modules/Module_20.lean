/-! ## Module 20: Grand Unified Electrodynamic Network Conservation & Unconditional Passive Decay
    (`q_C(v_C)` + Hysteretic/Bertotti Magnetic Branches + Coupled Saturating Transformers +
     3-Terminal Drift-Sheet MOSFETs + Chua-Strukov Memristors + Shockley Diodes + Telegrapher Cells) -/

section GrandUnifiedElectrodynamicNetworkModule

variable {F : Type u} [OrderedField F]

/-- Exact gate-referenced potential difference identity `(vG - vS) - (vG - vD) = vD - vS`
    linking gate-to-source overdrive `vGS = vG - vS` and gate-to-drain overdrive `vGD = vG - vD`
    to the drain-to-source channel voltage `vDS = vD - vS`. -/
private theorem mosfet_gate_potential_diff (vG vD vS : F) :
    (vG - vS) - (vG - vD) = vD - vS := by
  calc (vG - vS) - (vG - vD)
    _ = (vG - vS) + (vD - vG) := by rw [sub_eq_add_neg (vG - vS), neg_sub]
    _ = (vD - vG) + (vG - vS) := add_comm _ _
    _ = vD - vS := sub_add_sub_cancel vD vG vS

/-- Strict thermodynamic channel passivity of a symmetric Pao-Sah / Ward-Dutton / EKV drift-sheet
    MOSFET `i_DS = F_ch(v_G - v_S) - F_ch(v_G - v_D)` with strictly increasing sheet conductance
    antiderivative `F_ch`: for ANY gate potential `vG` and any non-zero drain-source bias `vD ≠ vS`,
    `0 < (vD - vS) * (F_ch(vG - vS) - F_ch(vG - vD))`! -/
theorem mosfet_drift_sheet_channel_power_pos
    {F_ch : F → F} (hF : ∀ u1 u2 : F, u1 < u2 → F_ch u1 < F_ch u2)
    {vG vD vS : F} (hne : vD ≠ vS) :
    (0 : F) < (vD - vS) * (F_ch (vG - vS) - F_ch (vG - vD)) := by
  rw [← mosfet_gate_potential_diff vG vD vS]
  cases OrderedField.lt_trichotomy (vG - vD) (vG - vS) with
  | inl hlt =>
    exact OrderedField.mul_pos (sub_pos_of_lt hlt) (sub_pos_of_lt (hF _ _ hlt))
  | inr hrest =>
    cases hrest with
    | inl heq =>
      have hdiff0 : (vG - vS) - (vG - vD) = 0 := by rw [heq.symm, sub_self]
      rw [mosfet_gate_potential_diff] at hdiff0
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
