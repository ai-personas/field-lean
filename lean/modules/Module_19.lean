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

/-- Gate-overdrive difference cancellation identity: `(vG - vS) - (vG - vD) = vD - vS`. -/
theorem mosfet_overdrive_diff (vG vD vS : F) :
    (vG - vS) - (vG - vD) = vD - vS :=
  calc (vG - vS) - (vG - vD)
    _ = (vG - vS) + (vD - vG) := by rw [sub_eq_add_neg, neg_sub]
    _ = (vD - vG) + (vG - vS) := add_comm _ _
    _ = vD - vS := sub_add_sub_cancel vD vG vS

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
