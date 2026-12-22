/-! ## Module 36: Emergent Whole-Network Forced Gouy-Stodola Exergy Identity, Maximum Extractable Harvester Work Bound, Multi-Step `N`-Trajectory First/Second-Law Telescoping, & Finite Lifetime Dissipation Exhaustion Bound -/

section WholeNetworkExergyAndTrajectoryModule

variable {F : Type u} [OrderedField F]

/-- Initial-endpoint (`step 0`) total stored electromagnetic + internal thermal phonon energy
    of a `CompleteElectroThermoMagneticStep`:
    `E_Total_0 = E_EM_0 + U_Thermal_0`. -/
def cetmTotalEnergy_0 {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
  cetmStoredThermal S.C_th S.T_0

/-- Final-endpoint (`step 1`) total stored electromagnetic + internal thermal phonon energy
    of a `CompleteElectroThermoMagneticStep`:
    `E_Total_1 = E_EM_1 + U_Thermal_1`. -/
def cetmTotalEnergy_1 {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
  cetmStoredThermal S.C_th S.T_1

/-- Snapshot total stored electromagnetic + internal thermal phonon energy at the current state
    of `S : CompleteElectroThermoMagneticStep G` (`cetmTotalEnergy S = cetmTotalEnergy_0 S`). -/
def cetmTotalEnergy {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  cetmTotalEnergy_0 S

/-- Total single-step internal device (phonon + reversible Curie magnetocaloric spin-lattice)
    entropy increment across all `E` coupled thermal nodes:
    `ΔS_Device = ∑_e (C_th(e) * (T_1(e) - T_0(e)) - q_mc(e)) / T_ln(e)`. -/
def cetmStepDeviceEntropy {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E (fun e => (S.C_th e * (S.T_1 e - S.T_0 e) - S.q_mc e) / S.T_ln e)

/-- Total single-step universe (device + ambient bath at `T_amb`) Clausius entropy production
    across all `E` coupled thermal nodes:
    `σ_Clausius = ∑_e ((C_th(e) * (T_1(e) - T_0(e)) - q_mc(e)) / T_ln(e) + (dt * G_th(e) * (T_ln(e) - T_amb)) / T_amb)`. -/
def cetmStepClausiusEntropy {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E (fun e =>
    (S.C_th e * (S.T_1 e - S.T_0 e) - S.q_mc e) / S.T_ln e +
    (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb)

/-- Single-step whole-network Helmholtz / Gouy-Stodola exergy (free availability) increment
    relative to ambient bath temperature `S.T_amb`:
    `ΔA_Exergy = (E_Total_1 - E_Total_0) - T_amb * ΔS_Device`. -/
def cetmStepExergyChange {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  (cetmTotalEnergy_1 S - cetmTotalEnergy_0 S) - S.T_amb * cetmStepDeviceEntropy S

/-- Net electrical work harvested / delivered BY the complete electro-thermo-magnetic network
    out to external ports/loads over step `S` (`W_Harvested = -W_Source`). -/
def cetmHarvestedWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  -(cetmStepSourceWork S)

/-- Helper (`m33_tamb_mul_clausius_eq`): Multiplying universe Clausius entropy production by
    `S.T_amb ≠ 0` splits cleanly into `T_amb * ΔS_Device` plus Fourier ambient sink heat transfer. -/
theorem m33_tamb_mul_clausius_eq {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hT_amb : S.T_amb ≠ 0) :
    S.T_amb * cetmStepClausiusEntropy S =
      S.T_amb * cetmStepDeviceEntropy S + cetmStepAmbientSink S := by
  unfold cetmStepClausiusEntropy cetmStepDeviceEntropy cetmStepAmbientSink
  rw [finSum_add, mul_add]
  have h_sink :
      S.T_amb * finSum E (fun e => (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) =
        S.dt * finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb)) := by
    rw [mul_finSum E S.T_amb, mul_finSum E S.dt]
    apply finSum_congr
    intro e
    rw [mul_div_cancel_left _ hT_amb, mul_assoc S.dt (S.G_th e) (S.T_ln e - S.T_amb)]
  rw [h_sink]

/-- Helper (`m33_exergy_rearrange`): Pure cancellation of reversible `T_amb * ΔS_Device` between
    exergy change and Gouy-Stodola lost work. -/
theorem m33_exergy_rearrange (DE tambDS QS QR : F) :
    (DE - tambDS) + ((tambDS + QS) + QR) = (DE + QS) + QR := by
  rw [← add_assoc (DE - tambDS) (tambDS + QS) QR,
      ← add_assoc (DE - tambDS) tambDS QS,
      sub_add_cancel DE tambDS]

/-- Helper (`m33_neg_sub_harvested`): Algebraic lost-work inversion from `DA + LW = WS`. -/
theorem m33_neg_sub_harvested {DA LW WS : F} (h_bal : DA + LW = WS) :
    ((-WS) = (-DA) - LW) ∧ ((-DA) - (-WS) = LW) := by
  refine ⟨?_, ?_⟩
  · rw [← h_bal, neg_add, ← sub_eq_add_neg]
  · rw [← h_bal, sub_eq_add_neg (-DA), neg_neg, ← add_assoc (-DA) DA LW,
        neg_add_cancel DA, zero_add]

/-- Helper (`m33_sub_sub_swap`): `(a - b) - c = (a - c) - b` over `OrderedField F`. -/
theorem m33_sub_sub_swap (a b c : F) : (a - b) - c = (a - c) - b := by
  rw [sub_eq_add_neg (a - b) c, sub_eq_add_neg a b,
      add_assoc a (-b) (-c), add_comm (-b) (-c), ← add_assoc a (-c) (-b),
      ← sub_eq_add_neg a c, ← sub_eq_add_neg (a - c) b]

/-- Helper (`m33_step_source_work_zero`): Unforced step (`∀ e, S.iS_bar e = 0`) performs zero source work. -/
theorem m33_step_source_work_zero {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    cetmStepSourceWork S = 0 := by
  unfold cetmStepSourceWork
  have h0 : finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e) = 0 := by
    calc finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
      _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_src e, mul_zero])
      _ = 0 := finSum_zero E
  rw [h0, mul_zero]

/-- **Theorem 36.1 (`cetm_forced_gouy_stodola_exergy_identity`)**:
    **Emergent Whole-Network Forced Gouy-Stodola Exergy Identity**:
    For ANY driven, forced, or energy-harvesting `CompleteElectroThermoMagneticStep S` (with
    arbitrary non-zero source/load currents `S.iS_bar` across nonlinear dielectrics, Curie
    magnetothermal inductors, saturating transformers, Barkhausen hysteresis, Bertotti core losses,
    Shockley diodes, 3-terminal MOSFETs, Chua-Strukov memristors, PTC/NTC thermo-resistors, and
    2D Maxwell-Yee radiative planes) at any non-zero ambient reference `S.T_amb ≠ 0`:
    `ΔA_Exergy + (T_amb * σ_Clausius + Q_Rad2D) = W_Source`! -/
theorem cetm_forced_gouy_stodola_exergy_identity
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hT_amb : S.T_amb ≠ 0) :
    cetmStepExergyChange S + (S.T_amb * cetmStepClausiusEntropy S + cetmStepRad2D S) =
      cetmStepSourceWork S := by
  unfold cetmStepExergyChange cetmTotalEnergy_1 cetmTotalEnergy_0
  rw [m33_tamb_mul_clausius_eq S hT_amb, m33_exergy_rearrange]
  exact complete_electrothermomagnetic_conservation S

/-- **Theorem 36.2 (`cetm_maximum_harvested_work_exergy_bound`)**:
    **Maximum Extractable Harvester Work & Gouy-Stodola Lost-Work Deficit Theorem**:
    Under the local passivity and positive-temperature hypotheses of
    `cetm_magnetocaloric_clausius_second_law`:
    1. **Exact Gouy-Stodola Lost-Work Decomposition**:
       `cetmHarvestedWork S = (-(cetmStepExergyChange S)) - (S.T_amb * cetmStepClausiusEntropy S + cetmStepRad2D S)`,
    2. **Unconditional Exergy Upper Bound on Harvested Work**:
       `cetmHarvestedWork S ≤ -(cetmStepExergyChange S)` — no circuit, magnetocaloric engine,
       MOSFET power converter, or memristive energy harvester can EVER extract more electrical work
       than its Helmholtz availability decrease!
    3. **Strict Gouy-Stodola Lost-Work Deficit**:
       `cetmHarvestedWork S < -(cetmStepExergyChange S)` whenever EITHER
       `0 < cetmStepClausiusEntropy S` OR `0 < cetmStepRad2D S`! -/
theorem cetm_maximum_harvested_work_exergy_bound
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
    (cetmHarvestedWork S =
      (-(cetmStepExergyChange S)) - (S.T_amb * cetmStepClausiusEntropy S + cetmStepRad2D S)) ∧
    (cetmHarvestedWork S ≤ -(cetmStepExergyChange S)) ∧
    ((0 : F) < cetmStepClausiusEntropy S ∨ (0 : F) < cetmStepRad2D S →
      cetmHarvestedWork S < -(cetmStepExergyChange S)) := by
  have h_id := cetm_forced_gouy_stodola_exergy_identity S (ne_of_gt hT_amb)
  have h_inv := m33_neg_sub_harvested h_id
  have h_sig_nn : (0 : F) ≤ cetmStepClausiusEntropy S :=
    cetm_magnetocaloric_clausius_second_law S hdt hG_th hT_ln hT_amb hD hB hGeddy hExc hMos hMem
  have h_tsig_nn : (0 : F) ≤ S.T_amb * cetmStepClausiusEntropy S :=
    mul_nonneg (le_of_lt hT_amb) h_sig_nn
  have h_rad_nn : (0 : F) ≤ cetmStepRad2D S := S.h_rad2d_nonneg
  have h_lw_nn : (0 : F) ≤ S.T_amb * cetmStepClausiusEntropy S + cetmStepRad2D S :=
    add_nonneg h_tsig_nn h_rad_nn
  unfold cetmHarvestedWork
  refine ⟨h_inv.1, ?_, ?_⟩
  · apply hyst_sub_nonneg_iff.mp
    rw [h_inv.2]
    exact h_lw_nn
  · intro h_strict
    apply lt_of_sub_pos
    rw [h_inv.2]
    cases h_strict with
    | inl h_sig_pos =>
      exact add_pos_of_pos_of_nonneg (OrderedField.mul_pos hT_amb h_sig_pos) h_rad_nn
    | inr h_rad_pos =>
      exact add_pos_of_nonneg_of_pos h_tsig_nn h_rad_pos

private theorem w02a_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- **General Magnetocaloric Strict Clausius Positivity (`cetm_magnetocaloric_clausius_strict_pos`)**:
    Extends `cetm_network_clausius_strict_pos` to arbitrary non-zero Curie magnetocaloric coupling
    `S.q_mc`: whenever any node `e0` has `0 < S.Q_elec_diss e0` or finite thermal-gradient Fourier
    conduction (`0 < S.dt`, `0 < S.G_th e0`, `S.T_ln e0 ≠ S.T_amb`), `0 < cetmStepClausiusEntropy S`. -/
theorem cetm_magnetocaloric_clausius_strict_pos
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
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (e0     : Fin E)
    (h_act  : (0 : F) < S.Q_elec_diss e0 ∨
              ((0 : F) < S.dt ∧ (0 : F) < S.G_th e0 ∧ S.T_ln e0 ≠ S.T_amb)) :
    (0 : F) < cetmStepClausiusEntropy S := by
  unfold cetmStepClausiusEntropy
  apply finSum_pos_of_pos_at E _ ?_ e0 ?_
  · intro e
    rw [cetm_node_clausius_fourier_identity
          (ne_of_gt (hT_ln e)) (ne_of_gt hT_amb) (S.h_thermal_balance e)]
    have hQ_nn : (0 : F) ≤ S.Q_elec_diss e :=
      cetm_elec_diss_node_nonneg S hdt hD hB hGeddy hExc hMos hMem e
    exact add_nonneg
      (w02a_div_nonneg hQ_nn (hT_ln e))
      (w02a_div_nonneg
        (mul_nonneg (mul_nonneg hdt (hG_th e)) (sq_nonneg (S.T_ln e - S.T_amb)))
        (OrderedField.mul_pos (hT_ln e) hT_amb))
  · rw [cetm_node_clausius_fourier_identity
          (ne_of_gt (hT_ln e0)) (ne_of_gt hT_amb) (S.h_thermal_balance e0)]
    cases h_act with
    | inl hQ_pos =>
      exact add_pos_of_pos_of_nonneg
        (div_pos hQ_pos (hT_ln e0))
        (w02a_div_nonneg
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
      exact add_pos_of_nonneg_of_pos (w02a_div_nonneg hQ_nn0 (hT_ln e0)) h_four_pos

/-- **Corollary 33.2b (`cetm_harvested_work_strict_deficit_of_active_node`)**:
    Any active resistive/diode/Barkhausen/Bertotti/MOSFET/memristor electrical dissipation or
    non-equilibrium Fourier heat conduction at ANY single branch `e0 : Fin E` (even in a
    Curie magnetocaloric harvester with `q_mc ≠ 0`!) forces strict Gouy-Stodola work loss
    `cetmHarvestedWork S < -(cetmStepExergyChange S)`. -/
theorem cetm_harvested_work_strict_deficit_of_active_node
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
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (e0     : Fin E)
    (h_act  : (0 : F) < S.Q_elec_diss e0 ∨
              ((0 : F) < S.dt ∧ (0 : F) < S.G_th e0 ∧ S.T_ln e0 ≠ S.T_amb)) :
    cetmHarvestedWork S < -(cetmStepExergyChange S) :=
  (cetm_maximum_harvested_work_exergy_bound
    S hdt hG_th hT_ln hT_amb hD hB hGeddy hExc hMos hMem).2.2
    (Or.inl (cetm_magnetocaloric_clausius_strict_pos
      S hdt hG_th hT_ln hT_amb hD hB hGeddy hExc hMos hMem e0 h_act))

/-! ### Multi-Step `N`-Trajectory Algebra & First / Second / Gouy-Stodola Laws -/

/-- Non-negativity of `N`-step cumulative trajectory sums (`∀ k, 0 ≤ d k → 0 ≤ cumTrajectorySum d N`). -/
theorem cumTrajectorySum_nonneg (d : Nat → F) (N : Nat)
    (hd : ∀ k : Nat, (0 : F) ≤ d k) :
    (0 : F) ≤ cumTrajectorySum d N := by
  induction N with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonneg ih (hd n)

/-- Strict positivity of `N`-step cumulative trajectory sums whenever all steps are non-negative
    and at least one step `k0 < N` is strictly positive (`0 < d k0 → 0 < cumTrajectorySum d N`). -/
theorem cumTrajectorySum_pos_of_pos_at (d : Nat → F) (N : Nat)
    (hd : ∀ k : Nat, (0 : F) ≤ d k) {k0 : Nat} (hk0 : k0 < N) (hpos : (0 : F) < d k0) :
    (0 : F) < cumTrajectorySum d N := by
  induction N with
  | zero => exact False.elim (by cases hk0)
  | succ n ih =>
    show (0 : F) < cumTrajectorySum d n + d n
    cases lt_or_eq_of_lt_succ hk0 with
    | inl hlt => exact add_pos_of_pos_of_nonneg (ih hlt) (hd n)
    | inr heq =>
      rw [heq] at hpos
      exact add_pos_of_nonneg_of_pos (cumTrajectorySum_nonneg d n hd) hpos

/-- Helper (`m33_cumTrajectorySum_congr`): Pointwise congruence on `k < N` for `cumTrajectorySum`. -/
theorem m33_cumTrajectorySum_congr {f g : Nat → F} (N : Nat)
    (h : ∀ k : Nat, f k = g k) :
    cumTrajectorySum f N = cumTrajectorySum g N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    show cumTrajectorySum f n + f n = cumTrajectorySum g n + g n
    rw [ih, h n]

/-- Helper (`m33_cumTrajectorySum_zero`): Zero sequence sums to `0` over `N` trajectory steps. -/
private theorem m33_cumTrajectorySum_zero (N : Nat) :
    cumTrajectorySum (fun _ => (0 : F)) N = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    show cumTrajectorySum (fun _ => (0 : F)) n + 0 = 0
    rw [ih, add_zero]

/-- Helper (`m33_cumTrajectorySum_add`): Additivity of `cumTrajectorySum`. -/
private theorem m33_cumTrajectorySum_add (f g : Nat → F) (N : Nat) :
    cumTrajectorySum (fun k => f k + g k) N =
      cumTrajectorySum f N + cumTrajectorySum g N := by
  induction N with
  | zero => exact (add_zero (0 : F)).symm
  | succ n ih =>
    show cumTrajectorySum (fun k => f k + g k) n + (f n + g n) =
         (cumTrajectorySum f n + f n) + (cumTrajectorySum g n + g n)
    rw [ih]
    exact add_add_add_comm _ _ _ _

/-- Helper (`m33_cumTrajectorySum_neg`): Negation commutes with `cumTrajectorySum`. -/
private theorem m33_cumTrajectorySum_neg (f : Nat → F) (N : Nat) :
    cumTrajectorySum (fun k => -(f k)) N = -(cumTrajectorySum f N) := by
  induction N with
  | zero => exact (neg_zero (F := F)).symm
  | succ n ih =>
    show cumTrajectorySum (fun k => -(f k)) n + (-(f n)) = -(cumTrajectorySum f n + f n)
    rw [ih, neg_add]

/-- Helper (`m33_mul_cumTrajectorySum`): Scalar multiplication distributes over `cumTrajectorySum`. -/
private theorem m33_mul_cumTrajectorySum (c : F) (f : Nat → F) (N : Nat) :
    c * cumTrajectorySum f N = cumTrajectorySum (fun k => c * f k) N := by
  induction N with
  | zero => exact mul_zero c
  | succ n ih =>
    show c * (cumTrajectorySum f n + f n) = cumTrajectorySum (fun k => c * f k) n + c * f n
    rw [mul_add, ih]

/-- **Pure Trajectory First-Law Conservation (`cetm_trajectory_first_law_conservation`)**:
    For ANY `N : Nat`-step time-varying trajectory `traj` (even with varying ambient temperature
    or arbitrary driving currents) satisfying chained state energy continuity
    `cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k)`, First-Law total energy
    conservation telescopes identically over `[0, N]`. -/
theorem cetm_trajectory_first_law_conservation
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (N : Nat)
    (h_chain : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k)) :
    (cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) +
    cumTrajectorySum (fun k => cetmStepAmbientSink (traj k)) N +
    cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N =
      cumTrajectorySum (fun k => cetmStepSourceWork (traj k)) N := by
  have h_step : ∀ k : Nat,
      (cetmTotalEnergy_0 (traj (k + 1)) - cetmTotalEnergy_0 (traj k)) +
        (cetmStepAmbientSink (traj k) + cetmStepRad2D (traj k)) =
          cetmStepSourceWork (traj k) := by
    intro k
    rw [h_chain k, ← add_assoc]
    exact complete_electrothermomagnetic_conservation (traj k)
  have h_tele := simulator_trajectory_conservation N
    (fun k => cetmTotalEnergy_0 (traj k))
    (fun k => cetmStepAmbientSink (traj k) + cetmStepRad2D (traj k))
    (fun k => cetmStepSourceWork (traj k))
    h_step
  rw [m33_cumTrajectorySum_add, ← add_assoc] at h_tele
  exact h_tele

/-- **Pure Trajectory Forced Gouy-Stodola Identity (`cetm_trajectory_forced_gouy_stodola_identity`)**:
    For ANY `N : Nat`-step driven trajectory `traj` with chained energy continuity and constant
    non-zero ambient bath temperature `T_amb ≠ 0`, exact Gouy-Stodola exergy balance telescopes
    identically across all `N` steps without requiring passivity inequalities. -/
theorem cetm_trajectory_forced_gouy_stodola_identity
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb : F) (N : Nat)
    (h_chain : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb : T_amb ≠ 0) :
    ((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) -
     T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N) +
    (T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N +
     cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N) =
      cumTrajectorySum (fun k => cetmStepSourceWork (traj k)) N := by
  have h_clausius_sum :
      T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N =
        T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N +
        cumTrajectorySum (fun k => cetmStepAmbientSink (traj k)) N := by
    rw [m33_mul_cumTrajectorySum T_amb (fun k => cetmStepClausiusEntropy (traj k)) N,
        m33_mul_cumTrajectorySum T_amb (fun k => cetmStepDeviceEntropy (traj k)) N,
        ← m33_cumTrajectorySum_add]
    apply m33_cumTrajectorySum_congr N
    intro k
    have hk_ne : (traj k).T_amb ≠ 0 := by
      rw [h_tamb_const k]
      exact hT_amb
    have hk_eq := m33_tamb_mul_clausius_eq (traj k) hk_ne
    rw [h_tamb_const k] at hk_eq
    exact hk_eq
  rw [h_clausius_sum, m33_exergy_rearrange]
  exact cetm_trajectory_first_law_conservation traj N h_chain

/-- **Theorem 36.3 (`cetm_trajectory_first_second_and_exergy_laws`)**:
    **Unified `N`-Step Trajectory First Law, Clausius Second Law, & Gouy-Stodola Exergy Theorem**:
    For ANY `N : Nat`-step time-varying trajectory `traj : Nat → CompleteElectroThermoMagneticStep G`
    (with arbitrary variable time steps `(traj k).dt ≥ 0`, time-varying driving currents, switching
    MOSFET gates, hysteretic Barkhausen reversals, memristive state drift, and Curie magnetocaloric
    cycles) satisfying chained state continuity and constant ambient temperature `0 < T_amb`:
    - **(a) Exact `N`-Step Trajectory First-Law Conservation**:
      `(E_0(N) - E_0(0)) + ∑_{k<N} Q_AmbientSink(k) + ∑_{k<N} Q_Rad2D(k) = ∑_{k<N} W_Source(k)`,
    - **(b) Unconditional `N`-Step Trajectory Clausius Second Law**:
      `0 ≤ ∑_{k<N} σ_Clausius(k)`,
    - **(c) Exact `N`-Step Trajectory Gouy-Stodola Exergy Balance**:
      `((E_0(N) - E_0(0)) - T_amb * ∑_{k<N} ΔS_Device(k)) + (T_amb * ∑_{k<N} σ_Clausius(k) + ∑_{k<N} Q_Rad2D(k)) = ∑_{k<N} W_Source(k)`,
    - **(d) Unconditional `N`-Step Trajectory Harvested-Work Exergy Upper Bound**:
      `∑_{k<N} W_Harvested(k) ≤ -((E_0(N) - E_0(0)) - T_amb * ∑_{k<N} ΔS_Device(k))`! -/
theorem cetm_trajectory_first_second_and_exergy_laws
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb : F) (N : Nat)
    (h_chain      : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb       : (0 : F) < T_amb)
    (hdt          : ∀ k : Nat, (0 : F) ≤ (traj k).dt)
    (hG_th        : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_th e)
    (hT_ln        : ∀ (k : Nat) (e : Fin E), (0 : F) < (traj k).T_ln e)
    (hD           : ∀ (k : Nat) (e : Fin E), IsDriftDiffusionDiode ((traj k).i_D e))
    (hB           : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).q_hyst_step e)
    (hGeddy       : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_eddy e)
    (hExc         : ∀ (k : Nat) (e : Fin E) (v : F), (0 : F) ≤ v * (traj k).i_exc e v)
    (hMos         : ∀ (k : Nat) (m : Fin M) (u1 u2 : F),
                      u1 < u2 → (traj k).F_ch m u1 < (traj k).F_ch m u2)
    (hMem         : ∀ (k : Nat) (e : Fin E),
                      (0 : F) ≤ (traj k).R_mem_bar e ((traj k).qM_0 e) ((traj k).qM_1 e)) :
    ((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) +
      cumTrajectorySum (fun k => cetmStepAmbientSink (traj k)) N +
      cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N =
        cumTrajectorySum (fun k => cetmStepSourceWork (traj k)) N) ∧
    ((0 : F) ≤ cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N) ∧
    (((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) -
       T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N) +
      (T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N +
       cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N) =
        cumTrajectorySum (fun k => cetmStepSourceWork (traj k)) N) ∧
    (cumTrajectorySum (fun k => cetmHarvestedWork (traj k)) N ≤
      -((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) -
        T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N)) := by
  have h_first := cetm_trajectory_first_law_conservation traj N h_chain
  have h_step_sig_nn : ∀ k : Nat, (0 : F) ≤ cetmStepClausiusEntropy (traj k) := by
    intro k
    have hk_tamb : (0 : F) < (traj k).T_amb := by
      rw [h_tamb_const k]
      exact hT_amb
    exact cetm_magnetocaloric_clausius_second_law
      (traj k) (hdt k) (hG_th k) (hT_ln k) hk_tamb
      (hD k) (hB k) (hGeddy k) (hExc k) (hMos k) (hMem k)
  have h_second : (0 : F) ≤ cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N :=
    cumTrajectorySum_nonneg (fun k => cetmStepClausiusEntropy (traj k)) N h_step_sig_nn
  have h_exergy := cetm_trajectory_forced_gouy_stodola_identity
    traj T_amb N h_chain h_tamb_const (ne_of_gt hT_amb)
  have h_rad_sum_nn : (0 : F) ≤ cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N :=
    cumTrajectorySum_nonneg (fun k => cetmStepRad2D (traj k)) N (fun k => (traj k).h_rad2d_nonneg)
  have h_lw_sum_nn :
      (0 : F) ≤ T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N +
                cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N :=
    add_nonneg (mul_nonneg (le_of_lt hT_amb) h_second) h_rad_sum_nn
  have h_harv_upper :
      cumTrajectorySum (fun k => cetmHarvestedWork (traj k)) N ≤
        -((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) -
          T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N) := by
    unfold cetmHarvestedWork
    rw [m33_cumTrajectorySum_neg]
    have h_inv := m33_neg_sub_harvested h_exergy
    apply hyst_sub_nonneg_iff.mp
    rw [h_inv.2]
    exact h_lw_sum_nn
  exact ⟨h_first, h_second, h_exergy, h_harv_upper⟩

/-- **Corollary 33.3b (`cetm_trajectory_strict_lost_work_deficit`)**:
    Whenever ANY single step `k0 < N` along a multi-step trajectory exhibits strictly positive
    Clausius entropy production (`0 < cetmStepClausiusEntropy (traj k0)`) OR strictly positive
    2D perimeter wave radiation (`0 < cetmStepRad2D (traj k0)`), cumulative `N`-step harvested
    electrical work obeys a **strict** Gouy-Stodola deficit below the trajectory exergy decrease! -/
theorem cetm_trajectory_strict_lost_work_deficit
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb : F) (N : Nat)
    (h_chain      : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb       : (0 : F) < T_amb)
    (hdt          : ∀ k : Nat, (0 : F) ≤ (traj k).dt)
    (hG_th        : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_th e)
    (hT_ln        : ∀ (k : Nat) (e : Fin E), (0 : F) < (traj k).T_ln e)
    (hD           : ∀ (k : Nat) (e : Fin E), IsDriftDiffusionDiode ((traj k).i_D e))
    (hB           : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).q_hyst_step e)
    (hGeddy       : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_eddy e)
    (hExc         : ∀ (k : Nat) (e : Fin E) (v : F), (0 : F) ≤ v * (traj k).i_exc e v)
    (hMos         : ∀ (k : Nat) (m : Fin M) (u1 u2 : F),
                      u1 < u2 → (traj k).F_ch m u1 < (traj k).F_ch m u2)
    (hMem         : ∀ (k : Nat) (e : Fin E),
                      (0 : F) ≤ (traj k).R_mem_bar e ((traj k).qM_0 e) ((traj k).qM_1 e))
    {k0 : Nat} (hk0 : k0 < N)
    (h_act_k0 : (0 : F) < cetmStepClausiusEntropy (traj k0) ∨ (0 : F) < cetmStepRad2D (traj k0)) :
    cumTrajectorySum (fun k => cetmHarvestedWork (traj k)) N <
      -((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) -
        T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N) := by
  have h_exergy := cetm_trajectory_forced_gouy_stodola_identity
    traj T_amb N h_chain h_tamb_const (ne_of_gt hT_amb)
  have h_step_sig_nn : ∀ k : Nat, (0 : F) ≤ cetmStepClausiusEntropy (traj k) := by
    intro k
    have hk_tamb : (0 : F) < (traj k).T_amb := by
      rw [h_tamb_const k]
      exact hT_amb
    exact cetm_magnetocaloric_clausius_second_law
      (traj k) (hdt k) (hG_th k) (hT_ln k) hk_tamb
      (hD k) (hB k) (hGeddy k) (hExc k) (hMos k) (hMem k)
  have h_sig_sum_nn : (0 : F) ≤ cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N :=
    cumTrajectorySum_nonneg _ N h_step_sig_nn
  have h_rad_sum_nn : (0 : F) ≤ cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N :=
    cumTrajectorySum_nonneg _ N (fun k => (traj k).h_rad2d_nonneg)
  unfold cetmHarvestedWork
  rw [m33_cumTrajectorySum_neg]
  have h_inv := m33_neg_sub_harvested h_exergy
  apply lt_of_sub_pos
  rw [h_inv.2]
  cases h_act_k0 with
  | inl h_sig_k0 =>
    have h_sig_pos : (0 : F) < cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N :=
      cumTrajectorySum_pos_of_pos_at _ N h_step_sig_nn hk0 h_sig_k0
    exact add_pos_of_pos_of_nonneg (OrderedField.mul_pos hT_amb h_sig_pos) h_rad_sum_nn
  | inr h_rad_k0 =>
    have h_rad_pos : (0 : F) < cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N :=
      cumTrajectorySum_pos_of_pos_at _ N (fun k => (traj k).h_rad2d_nonneg) hk0 h_rad_k0
    exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hT_amb) h_sig_sum_nn) h_rad_pos

/-! ### Infinite-Horizon Lifetime Dissipation Exhaustion (Discrete Barbalat / LaSalle Bound) -/

/-- **Theorem 36.4 (`cetm_infinite_horizon_dissipation_exhaustion_bound`)**:
    **Discrete Barbalat / LaSalle Lifetime Dissipation Exhaustion Bound**:
    For ANY unforced trajectory (`∀ k e, (traj k).iS_bar e = 0`) of arbitrary horizon `N : Nat`
    whose free availability/energy relative to step `0` is bounded below
    (`E_min ≤ cetmTotalEnergy_0 (traj N) - T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N`),
    **cumulative lifetime irreversible lost work (Clausius entropy generation + 2D electromagnetic
    wave radiation) is uniformly bounded for ALL `N : Nat` by the initial available exergy**:
    `cumTrajectorySum (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N ≤ cetmTotalEnergy_0 (traj 0) - E_min`! -/
theorem cetm_infinite_horizon_dissipation_exhaustion_bound
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb E_min : F) (N : Nat)
    (h_chain      : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb       : T_amb ≠ 0)
    (h_no_src     : ∀ (k : Nat) (e : Fin E), (traj k).iS_bar e = 0)
    (h_exergy_lb  : E_min ≤
      cetmTotalEnergy_0 (traj N) -
      T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N) :
    cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N ≤
        cetmTotalEnergy_0 (traj 0) - E_min := by
  have h_work_zero : cumTrajectorySum (fun k => cetmStepSourceWork (traj k)) N = 0 := by
    calc cumTrajectorySum (fun k => cetmStepSourceWork (traj k)) N
      _ = cumTrajectorySum (fun _ => (0 : F)) N :=
          m33_cumTrajectorySum_congr N (fun k => m33_step_source_work_zero (traj k) (h_no_src k))
      _ = 0 := m33_cumTrajectorySum_zero N
  have h_gouy := (cetm_trajectory_forced_gouy_stodola_identity
    traj T_amb N h_chain h_tamb_const hT_amb).trans h_work_zero
  have h_lw_merge :
      T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N +
      cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N =
        cumTrajectorySum
          (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N := by
    rw [m33_mul_cumTrajectorySum, ← m33_cumTrajectorySum_add]
  rw [h_lw_merge,
      m33_sub_sub_swap
        (cetmTotalEnergy_0 (traj N))
        (cetmTotalEnergy_0 (traj 0))
        (T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N)] at h_gouy
  let E0  := cetmTotalEnergy_0 (traj 0)
  let A_N := cetmTotalEnergy_0 (traj N) -
             T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N
  let LW  := cumTrajectorySum
               (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N
  have h_lw_eq : LW = E0 - A_N := by
    have h_neg : LW = -(A_N - E0) := eq_neg_of_add_eq_zero h_gouy
    rw [h_neg, neg_sub]
  apply hyst_sub_nonneg_iff.mp
  have h_gap : (E0 - E_min) - LW = A_N - E_min := by
    calc (E0 - E_min) - LW
      _ = (E0 - E_min) - (E0 - A_N) := by rw [h_lw_eq]
      _ = (E0 - E_min) + (A_N - E0) := by
          rw [sub_eq_add_neg (E0 - E_min) (E0 - A_N), neg_sub E0 A_N]
      _ = (A_N - E0) + (E0 - E_min) := add_comm _ _
      _ = A_N - E_min := sub_add_sub_cancel A_N E0 E_min
  rw [h_gap]
  exact hyst_sub_nonneg_iff.mpr h_exergy_lb

/-- **Corollary 33.4b (`cetm_infinite_horizon_lost_work_monotone_and_partition_bounds`)**:
    Along ANY unforced passive trajectory with uniform free-availability lower bound `E_min` across
    all horizons `N : Nat`:
    1. Cumulative irreversible lost work is non-negative (`0 ≤ LW(N)`),
    2. Monotonically non-decreasing in horizon `N` (`LW(N) ≤ LW(N + 1)`),
    3. Uniformly bounded above (`LW(N) ≤ E_0(0) - E_min`),
    4. Lifetime Clausius entropy generation is uniformly bounded by `(E_0(0) - E_min) / T_amb`, and
    5. Lifetime 2D Maxwell-Yee radiated wave energy is uniformly bounded by `E_0(0) - E_min`! -/
theorem cetm_infinite_horizon_lost_work_monotone_and_partition_bounds
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb E_min : F)
    (h_chain      : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb       : (0 : F) < T_amb)
    (hdt          : ∀ k : Nat, (0 : F) ≤ (traj k).dt)
    (hG_th        : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_th e)
    (hT_ln        : ∀ (k : Nat) (e : Fin E), (0 : F) < (traj k).T_ln e)
    (hD           : ∀ (k : Nat) (e : Fin E), IsDriftDiffusionDiode ((traj k).i_D e))
    (hB           : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).q_hyst_step e)
    (hGeddy       : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_eddy e)
    (hExc         : ∀ (k : Nat) (e : Fin E) (v : F), (0 : F) ≤ v * (traj k).i_exc e v)
    (hMos         : ∀ (k : Nat) (m : Fin M) (u1 u2 : F),
                      u1 < u2 → (traj k).F_ch m u1 < (traj k).F_ch m u2)
    (hMem         : ∀ (k : Nat) (e : Fin E),
                      (0 : F) ≤ (traj k).R_mem_bar e ((traj k).qM_0 e) ((traj k).qM_1 e))
    (h_no_src     : ∀ (k : Nat) (e : Fin E), (traj k).iS_bar e = 0)
    (h_exergy_lb  : ∀ N : Nat, E_min ≤
      cetmTotalEnergy_0 (traj N) -
      T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N)
    (N : Nat) :
    ((0 : F) ≤ cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N) ∧
    (cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N ≤
     cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) (N + 1)) ∧
    (cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N ≤
        cetmTotalEnergy_0 (traj 0) - E_min) ∧
    (cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N ≤
        (cetmTotalEnergy_0 (traj 0) - E_min) / T_amb) ∧
    (cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N ≤
        cetmTotalEnergy_0 (traj 0) - E_min) := by
  have h_step_sig_nn : ∀ k : Nat, (0 : F) ≤ cetmStepClausiusEntropy (traj k) := by
    intro k
    have hk_tamb : (0 : F) < (traj k).T_amb := by
      rw [h_tamb_const k]
      exact hT_amb
    exact cetm_magnetocaloric_clausius_second_law
      (traj k) (hdt k) (hG_th k) (hT_ln k) hk_tamb
      (hD k) (hB k) (hGeddy k) (hExc k) (hMos k) (hMem k)
  have h_step_lw_nn : ∀ k : Nat,
      (0 : F) ≤ T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k) :=
    fun k => add_nonneg (mul_nonneg (le_of_lt hT_amb) (h_step_sig_nn k)) (traj k).h_rad2d_nonneg
  have h_lw_nn : (0 : F) ≤ cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N :=
    cumTrajectorySum_nonneg _ N h_step_lw_nn
  have h_lw_mono :
      cumTrajectorySum
        (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N ≤
      cumTrajectorySum
        (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) (N + 1) := by
    apply hyst_sub_nonneg_iff.mp
    show (0 : F) ≤
      (cumTrajectorySum
        (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N +
       (T_amb * cetmStepClausiusEntropy (traj N) + cetmStepRad2D (traj N))) -
      cumTrajectorySum
        (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N
    rw [add_comm _ (T_amb * cetmStepClausiusEntropy (traj N) + cetmStepRad2D (traj N)),
        add_sub_cancel]
    exact h_step_lw_nn N
  have h_bound := cetm_infinite_horizon_dissipation_exhaustion_bound
    traj T_amb E_min N h_chain h_tamb_const (ne_of_gt hT_amb) h_no_src (h_exergy_lb N)
  have h_split :
      cumTrajectorySum
        (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N =
      T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N +
      cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N := by
    rw [m33_cumTrajectorySum_add, ← m33_mul_cumTrajectorySum]
  have h_sig_sum_nn : (0 : F) ≤ cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N :=
    cumTrajectorySum_nonneg _ N h_step_sig_nn
  have h_rad_sum_nn : (0 : F) ≤ cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N :=
    cumTrajectorySum_nonneg _ N (fun k => (traj k).h_rad2d_nonneg)
  have h_tsig_le :
      T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N ≤
        cetmTotalEnergy_0 (traj 0) - E_min := by
    have h_le_sum :
        T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N ≤
        cumTrajectorySum
          (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N := by
      apply hyst_sub_nonneg_iff.mp
      rw [h_split, add_comm, add_sub_cancel]
      exact h_rad_sum_nn
    exact hyst_le_trans h_le_sum h_bound
  have h_sig_bound :
      cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N ≤
        (cetmTotalEnergy_0 (traj 0) - E_min) / T_amb := by
    apply hyst_sub_nonneg_iff.mp
    have h_diff_nn :
        (0 : F) ≤
          ((cetmTotalEnergy_0 (traj 0) - E_min) -
           T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N) / T_amb :=
      w02a_div_nonneg (hyst_sub_nonneg_iff.mpr h_tsig_le) hT_amb
    have h_div_sub :
        ((cetmTotalEnergy_0 (traj 0) - E_min) -
         T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N) / T_amb =
        (cetmTotalEnergy_0 (traj 0) - E_min) / T_amb -
        cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N := by
      rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv,
          mul_comm T_amb (cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N),
          mul_assoc (cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N) T_amb (inv T_amb),
          mul_inv_cancel (ne_of_gt hT_amb), mul_one]
    rw [← h_div_sub]
    exact h_diff_nn
  have h_rad_bound :
      cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N ≤
        cetmTotalEnergy_0 (traj 0) - E_min := by
    have h_le_sum :
        cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N ≤
        cumTrajectorySum
          (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N := by
      apply hyst_sub_nonneg_iff.mp
      rw [h_split, add_sub_cancel]
      exact mul_nonneg (le_of_lt hT_amb) h_sig_sum_nn
    exact hyst_le_trans h_le_sum h_bound
  exact ⟨h_lw_nn, h_lw_mono, h_bound, h_sig_bound, h_rad_bound⟩

/-- Helper (`m33_natScale`): Constructive `Nat`-fold repeated sum `N • eps` in `OrderedField F`. -/
def m33_natScale : Nat → F → F
  | 0, _ => 0
  | n + 1, x => m33_natScale n x + x

/-- Helper (`m33_cumTrajectorySum_ge_natScale`): Lower-bounding `N` trajectory steps by `eps`
    yields `m33_natScale N eps ≤ cumTrajectorySum d N`. -/
theorem m33_cumTrajectorySum_ge_natScale (d : Nat → F) (eps : F) (N : Nat)
    (h_lb : ∀ k : Nat, k < N → eps ≤ d k) :
    m33_natScale N eps ≤ cumTrajectorySum d N := by
  induction N with
  | zero => exact le_refl 0
  | succ n ih =>
    show m33_natScale n eps + eps ≤ cumTrajectorySum d n + d n
    exact hyst_add_le_add
      (ih (fun k hk => h_lb k (Nat.le.step hk)))
      (h_lb n Nat.le.refl)

/-- **Corollary 33.4c (`cetm_discrete_barbalat_finite_burst_bound`)**:
    **Constructive Discrete Barbalat Finite-Burst Obstruction**:
    Along ANY unforced trajectory with exergy lower bound `E_min`, it is **impossible** for
    per-step irreversible lost work `T_amb * σ_Clausius(k) + Q_Rad2D(k)` to remain `≥ eps` across
    `N` steps whenever `cetmTotalEnergy_0 (traj 0) - E_min < m33_natScale N eps`! -/
theorem cetm_discrete_barbalat_finite_burst_bound
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb E_min eps : F) (N : Nat)
    (h_chain      : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb       : T_amb ≠ 0)
    (h_no_src     : ∀ (k : Nat) (e : Fin E), (traj k).iS_bar e = 0)
    (h_exergy_lb  : E_min ≤
      cetmTotalEnergy_0 (traj N) -
      T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N) :
    ((∀ k : Nat, k < N →
       eps ≤ T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) →
      m33_natScale N eps ≤ cetmTotalEnergy_0 (traj 0) - E_min) ∧
    (cetmTotalEnergy_0 (traj 0) - E_min < m33_natScale N eps →
      ¬ (∀ k : Nat, k < N →
           eps ≤ T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k))) := by
  have h_exhaust := cetm_infinite_horizon_dissipation_exhaustion_bound
    traj T_amb E_min N h_chain h_tamb_const hT_amb h_no_src h_exergy_lb
  have h_scale :
      (∀ k : Nat, k < N →
        eps ≤ T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) →
      m33_natScale N eps ≤ cetmTotalEnergy_0 (traj 0) - E_min :=
    fun h_burst => hyst_le_trans (m33_cumTrajectorySum_ge_natScale _ eps N h_burst) h_exhaust
  refine ⟨h_scale, ?_⟩
  intro h_exceed h_burst
  exact (hyst_not_lt_iff_le.mpr (h_scale h_burst)) h_exceed

end WholeNetworkExergyAndTrajectoryModule
