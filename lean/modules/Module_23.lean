/-! ## Module 23: Complete Electro-Thermo-Magnetic & 2D Radiative Network Conservation, Passive Decay, & Network Clausius Second Law -/

section CompleteElectroThermoMagneticNetworkModule

variable {F : Type u} [OrderedField F]

/-- Right-commutativity of addition `(a + b) + c = (a + c) + b` over `OrderedField F`. -/
private theorem cetm_add_right_comm (a b c : F) : (a + b) + c = (a + c) + b := by
  rw [add_assoc a b c, add_comm b c, ← add_assoc a c b]

/-- Non-negative quotient `0 ≤ a / b` for `0 ≤ a` and `0 < b` over `OrderedField F`. -/
private theorem cetm_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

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
private theorem cetm_curie_inductor_work_identity_core (L0 L1 i0 i1 : F) :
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
  refine ⟨cetm_curie_inductor_work_identity_core L0 L1 i0 i1, ?_⟩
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
        rw [cetm_add_right_comm ((DU_C + DU_L) + DU_T) DU_Y QJ,
            cetm_add_right_comm (((DU_C + DU_L) + DU_T) + QJ) DU_Y QD,
            cetm_add_right_comm ((((DU_C + DU_L) + DU_T) + QJ) + QD) DU_Y QB,
            cetm_add_right_comm (((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) DU_Y QBE,
            cetm_add_right_comm ((((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) + QBE) DU_Y QMOS,
            cetm_add_right_comm (((((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) + QBE) + QMOS) DU_Y QMEM,
            cetm_add_right_comm ((((((((DU_C + DU_L) + DU_T) + QJ) + QD) + QB) + QBE) + QMOS) + QMEM) DU_Y QMC]
    _ = ((((((((((DU_C + DU_L) + QJ) + QD) + QB) + QBE) + DU_T) + QMOS) + QMEM) + QMC) + DU_Y) + QRAD := by
        rw [cetm_add_right_comm (DU_C + DU_L) DU_T QJ,
            cetm_add_right_comm ((DU_C + DU_L) + QJ) DU_T QD,
            cetm_add_right_comm (((DU_C + DU_L) + QJ) + QD) DU_T QB,
            cetm_add_right_comm ((((DU_C + DU_L) + QJ) + QD) + QB) DU_T QBE]
    _ = (((((((((DU_C + DU_L) + QJ) + QD) + QB) + QMC) + QBE) + DU_T) + QMOS) + QMEM + DU_Y) + QRAD := by
        rw [cetm_add_right_comm (((((((DU_C + DU_L) + QJ) + QD) + QB) + QBE) + DU_T) + QMOS) QMEM QMC,
            cetm_add_right_comm ((((((DU_C + DU_L) + QJ) + QD) + QB) + QBE) + DU_T) QMOS QMC,
            cetm_add_right_comm (((((DU_C + DU_L) + QJ) + QD) + QB) + QBE) DU_T QMC,
            cetm_add_right_comm ((((DU_C + DU_L) + QJ) + QD) + QB) QBE QMC]
    _ = ((((((((DU_C + QJ) + QD) + ((DU_L + QB) + QMC)) + QBE) + DU_T) + QMOS) + QMEM) + (DU_Y + QRAD)) := by
        rw [cetm_add_right_comm DU_C DU_L QJ,
            cetm_add_right_comm (DU_C + QJ) DU_L QD,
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
    rw [cetm_add_right_comm ((U_TH_1 - U_TH_0) - Q_MC) Q_SINK Q_MC,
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
      _ = ((E1 - E0) + QS) + E0 := cetm_add_right_comm (E1 - E0) E0 QS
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
    cetm_div_nonneg hQ_nn (hT_ln e)
  have h_four_num : (0 : F) ≤ S.dt * S.G_th e * sq (S.T_ln e - S.T_amb) :=
    mul_nonneg (mul_nonneg hdt (hG_th e)) (sq_nonneg (S.T_ln e - S.T_amb))
  have h_four_ent :
      (0 : F) ≤ (S.dt * S.G_th e * sq (S.T_ln e - S.T_amb)) / (S.T_ln e * S.T_amb) :=
    cetm_div_nonneg h_four_num (OrderedField.mul_pos (hT_ln e) hT_amb)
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
      (cetm_div_nonneg hQ_nn (hT_ln e))
      (cetm_div_nonneg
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
        (cetm_div_nonneg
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
      exact add_pos_of_nonneg_of_pos (cetm_div_nonneg hQ_nn0 (hT_ln e0)) h_four_pos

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
