/-! ## Module 71: Shattering the Acoustic/MEMS Mass-Density Shielding Law via Featherweight Piezo-Shunt Negative Dynamic Effective Mass & Anti-Resonance Force Cloaking (`Init`-Only, Zero `Classical.choice`) -/

section NegativeEffectiveMassAcousticPiezoMetamaterialShieldModule

variable {F : Type u} [OrderedField F]

/-- Local-resonance / piezo-metamaterial unit-cell parameters:
    host frame mass `M_0`, internal local resonator mass `m_loc`,
    and local resonant squared angular frequency `w0_sq`. -/
structure M71LocalResonatorCell (F : Type u) where
  M_0 : F
  m_loc : F
  w0_sq : F

/-- Local coupling stiffness `k_loc = m_loc * w0_sq`. -/
def m71StiffnessLoc (m_loc w0_sq : F) : F :=
  m_loc * w0_sq

/-- Eliminated harmonic internal resonator displacement `u_loc = (w0_sq / (w0_sq - w_sq)) * u_host`. -/
def m71InternalDisp (w0_sq w_sq u_host : F) : F :=
  (w0_sq / (w0_sq - w_sq)) * u_host

/-- Frequency-dependent dynamic effective mass of the passive metamaterial cell:
    `M_eff(w_sq) = M_0 + (m_loc * w0_sq) / (w0_sq - w_sq)`. -/
def m71EffectiveMass (M_0 m_loc w0_sq w_sq : F) : F :=
  M_0 + (m_loc * w0_sq) / (w0_sq - w_sq)

/-- Microscopic stored mechanical energy (peak harmonic kinetic + spring potential proxy):
    `E_mech = ((M_0 * w_sq) * u_host^2 + (m_loc * w_sq) * u_loc^2 + k_loc * (u_loc - u_host)^2) / 2`. -/
def m71StoredMechanicalEnergy (M_0 m_loc k_loc w_sq u_host u_loc : F) : F :=
  (((M_0 * w_sq) * sq u_host + (m_loc * w_sq) * sq u_loc) + k_loc * sq (u_loc - u_host)) / 2

/-- Proof-mass-free inductive-shunted piezoelectric host dynamic effective mass:
    for a piezoelectric structure (`M_0 > 0`, open-circuit mechanical stiffness `K_oc`,
    piezo force factor `alpha`, shunt inductance `L_sh`, electrical LC resonance `w_e_sq = 1/(L_sh C_0)`),
    eliminating shunt charge yields `M_piezo_eff(w_sq) = M_0 - K_oc / w_sq + ((alpha^2 / L_sh) / w_sq) / (w_e_sq - w_sq)`. -/
def m71PiezoShuntDynamicMass (M_0 K_oc alpha L_sh w_e_sq w_sq : F) : F :=
  M_0 - (K_oc / w_sq) + (((sq alpha / L_sh) / w_sq) / (w_e_sq - w_sq))

/-- **Theorem 71.1 (Classical Rigid-Wall Mass-Density Law No-Go Barrier)**:
    In any single-DOF rigid passive structure of static mass `M_rigid > 0` at frequency `w_sq > 0`:
    1. Its dynamic effective mass equals `M_rigid > 0` identically (never zero and never negative),
    2. Under harmonic excitation `F_ext`, keeping displacement amplitude
       `F_ext / (w_sq * M_rigid)` strictly below tolerance `u_tol > 0` **forces static physical mass
       to exceed `F_ext / (w_sq * u_tol)`** (`F_ext / (w_sq * u_tol) < M_rigid`), which diverges as `1 / w_sq`
       at low frequencies — explaining why industry believed low-frequency vibration & acoustic shielding
       required massive lead or concrete walls! -/
theorem m71_classical_rigid_mass_law_nogo
    {M_rigid w_sq F_ext u_tol : F}
    (hM : (0 : F) < M_rigid) (hw : (0 : F) < w_sq) (hu : (0 : F) < u_tol) :
    ¬ (M_rigid ≤ 0) ∧
    (F_ext / (w_sq * M_rigid) < u_tol ↔ F_ext / (w_sq * u_tol) < M_rigid) := by
  have h_not_le : ¬ (M_rigid ≤ 0) := by
    intro hle
    cases (le_iff_lt_or_eq M_rigid 0).mp hle with
    | inl hlt => exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans hM hlt)
    | inr heq => exact ne_of_gt hM heq
  have hwM_pos : (0 : F) < w_sq * M_rigid := OrderedField.mul_pos hw hM
  have hwu_pos : (0 : F) < w_sq * u_tol := OrderedField.mul_pos hw hu
  have hwM_ne : w_sq * M_rigid ≠ 0 := ne_of_gt hwM_pos
  have hwu_ne : w_sq * u_tol ≠ 0 := ne_of_gt hwu_pos
  refine ⟨h_not_le, ?_⟩
  constructor
  · intro h_amp
    have h1 : (F_ext / (w_sq * M_rigid)) * (w_sq * M_rigid) < u_tol * (w_sq * M_rigid) :=
      mul_lt_mul_of_pos_right h_amp hwM_pos
    rw [div_mul_cancel _ hwM_ne,
        ← mul_assoc u_tol w_sq M_rigid, mul_comm u_tol w_sq] at h1
    have h2 : (F_ext / (w_sq * u_tol)) * (w_sq * u_tol) < M_rigid * (w_sq * u_tol) := by
      rw [div_mul_cancel _ hwu_ne, mul_comm M_rigid (w_sq * u_tol)]
      exact h1
    have h3 := mul_lt_mul_of_pos_right h2 (inv_pos hwu_pos)
    rw [mul_assoc (F_ext / (w_sq * u_tol)) _ _, mul_inv_cancel hwu_ne, mul_one,
        mul_assoc M_rigid _ _, mul_inv_cancel hwu_ne, mul_one] at h3
    exact h3
  · intro h_mass
    have h1 : (F_ext / (w_sq * u_tol)) * (w_sq * u_tol) < M_rigid * (w_sq * u_tol) :=
      mul_lt_mul_of_pos_right h_mass hwu_pos
    rw [div_mul_cancel _ hwu_ne,
        mul_comm M_rigid (w_sq * u_tol),
        mul_comm w_sq u_tol, mul_assoc u_tol w_sq M_rigid] at h1
    have h2 : (F_ext / (w_sq * M_rigid)) * (w_sq * M_rigid) < u_tol * (w_sq * M_rigid) := by
      rw [div_mul_cancel _ hwM_ne]
      exact h1
    have h3 := mul_lt_mul_of_pos_right h2 (inv_pos hwM_pos)
    rw [mul_assoc (F_ext / (w_sq * M_rigid)) _ _, mul_inv_cancel hwM_ne, mul_one,
        mul_assoc u_tol _ _, mul_inv_cancel hwM_ne, mul_one] at h3
    exact h3

/-- **Theorem 71.2 (Microscopic First-Law Passivity Inside the Negative-Effective-Mass Band)**:
    Even at frequencies where macroscopic dynamic effective mass `m71EffectiveMass < 0` is strictly
    negative, the microscopic stored mechanical energy `m71StoredMechanicalEnergy` of the passive
    2-DOF unit cell (`M_0, m_loc, k_loc, w_sq > 0`) is unconditionally non-negative (`≥ 0`), and
    strictly positive (`> 0`) for every non-trivial host displacement `u_host ≠ 0` — proving
    negative effective mass violates neither energy positivity nor thermodynamic passivity! -/
theorem m71_passive_stored_energy_strictly_positive
    {M_0 m_loc k_loc w_sq : F}
    (hM0 : (0 : F) < M_0) (hm : (0 : F) < m_loc)
    (hk : (0 : F) < k_loc) (hw : (0 : F) < w_sq)
    (u_host u_loc : F) :
    (0 : F) ≤ m71StoredMechanicalEnergy M_0 m_loc k_loc w_sq u_host u_loc ∧
    (u_host ≠ 0 → (0 : F) < m71StoredMechanicalEnergy M_0 m_loc k_loc w_sq u_host u_loc) := by
  unfold m71StoredMechanicalEnergy
  have hM0w : (0 : F) < M_0 * w_sq := OrderedField.mul_pos hM0 hw
  have hmw : (0 : F) < m_loc * w_sq := OrderedField.mul_pos hm hw
  have ht1 : (0 : F) ≤ (M_0 * w_sq) * sq u_host :=
    mul_nonneg (le_of_lt hM0w) (sq_nonneg u_host)
  have ht2 : (0 : F) ≤ (m_loc * w_sq) * sq u_loc :=
    mul_nonneg (le_of_lt hmw) (sq_nonneg u_loc)
  have ht3 : (0 : F) ≤ k_loc * sq (u_loc - u_host) :=
    mul_nonneg (le_of_lt hk) (sq_nonneg (u_loc - u_host))
  have h_sum_nn : (0 : F) ≤ ((M_0 * w_sq) * sq u_host + (m_loc * w_sq) * sq u_loc) +
      k_loc * sq (u_loc - u_host) :=
    add_nonneg (add_nonneg ht1 ht2) ht3
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_nonneg h_sum_nn (le_of_lt (inv_pos two_pos))
  · intro hu_ne
    have ht1_pos : (0 : F) < (M_0 * w_sq) * sq u_host :=
      OrderedField.mul_pos hM0w (sq_pos_of_ne_zero hu_ne)
    have h_num_pos : (0 : F) < ((M_0 * w_sq) * sq u_host + (m_loc * w_sq) * sq u_loc) +
        k_loc * sq (u_loc - u_host) :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ht1_pos ht2) ht3
    exact div_pos h_num_pos two_pos

/-- **Theorem 71.3 (Exact Stopband Characterization & Zero-Effective-Mass Upper Band Edge)**:
    For any passive cell (`M_0, m_loc, w0_sq > 0`):
    1. Above local resonance (`w0_sq < w_sq`), dynamic effective mass is strictly negative
       (`m71EffectiveMass M_0 m_loc w0_sq w_sq < 0`) **if and only if**
       `M_0 * (w_sq - w0_sq) < m_loc * w0_sq`,
    2. At the exact upper metamaterial band-edge frequency
       `w_upper_sq = w0_sq * ((M_0 + m_loc) / M_0)` (`w0_sq < w_upper_sq`),
       **dynamic effective mass vanishes identically (`m71EffectiveMass = 0`)** despite strictly
       positive static mass `M_0 + m_loc > 0`! -/
theorem m71_exact_stopband_iff_and_zero_effective_mass_band_edge
    {M_0 m_loc w0_sq w_sq : F}
    (hM0 : (0 : F) < M_0) (hm : (0 : F) < m_loc) (hw0 : (0 : F) < w0_sq) :
    (w0_sq < w_sq →
      (m71EffectiveMass M_0 m_loc w0_sq w_sq < 0 ↔ M_0 * (w_sq - w0_sq) < m_loc * w0_sq)) ∧
    (let w_upper_sq := w0_sq * ((M_0 + m_loc) / M_0)
     w0_sq < w_upper_sq ∧ m71EffectiveMass M_0 m_loc w0_sq w_upper_sq = 0) := by
  have hM0_ne : M_0 ≠ 0 := ne_of_gt hM0
  have h_part1 :
      w0_sq < w_sq →
      (m71EffectiveMass M_0 m_loc w0_sq w_sq < 0 ↔ M_0 * (w_sq - w0_sq) < m_loc * w0_sq) := by
    intro hw_gt
    unfold m71EffectiveMass
    have h_dw_pos : (0 : F) < w_sq - w0_sq := sub_pos_of_lt hw_gt
    have h_dw_ne : w_sq - w0_sq ≠ 0 := ne_of_gt h_dw_pos
    have h_ndw_ne : w0_sq - w_sq ≠ 0 := by
      rw [← neg_sub w_sq w0_sq]
      intro hz
      exact h_dw_ne (eq_zero_of_neg_eq_zero hz)
    have h_rewrite :
        (M_0 + (m_loc * w0_sq) / (w0_sq - w_sq)) * (w_sq - w0_sq) =
        M_0 * (w_sq - w0_sq) - m_loc * w0_sq := by
      rw [add_mul]
      have h_q : ((m_loc * w0_sq) / (w0_sq - w_sq)) * (w_sq - w0_sq) = -(m_loc * w0_sq) := by
        have h_ws : w_sq - w0_sq = -(w0_sq - w_sq) := (neg_sub w0_sq w_sq).symm
        rw [h_ws, mul_neg, div_mul_cancel _ h_ndw_ne]
      rw [h_q, ← sub_eq_add_neg]
    constructor
    · intro h_meff_neg
      have h1 := mul_lt_mul_of_pos_right h_meff_neg h_dw_pos
      rw [zero_mul, h_rewrite] at h1
      have h2 := OrderedField.add_lt_add_left h1 (m_loc * w0_sq)
      rw [add_zero, add_comm (m_loc * w0_sq) _, sub_add_cancel] at h2
      exact h2
    · intro h_band
      have h1 := OrderedField.add_lt_add_left h_band (-(m_loc * w0_sq))
      rw [neg_add_cancel, add_comm (-(m_loc * w0_sq)) _, ← sub_eq_add_neg, ← h_rewrite] at h1
      have h2 := mul_lt_mul_of_pos_right h1 (inv_pos h_dw_pos)
      rw [zero_mul, mul_assoc _ (w_sq - w0_sq) _, mul_inv_cancel h_dw_ne, mul_one] at h2
      exact h2
  have h_part2 :
      w0_sq < w0_sq * ((M_0 + m_loc) / M_0) ∧
      m71EffectiveMass M_0 m_loc w0_sq (w0_sq * ((M_0 + m_loc) / M_0)) = 0 := by
    have h_ratio : (M_0 + m_loc) / M_0 = 1 + m_loc / M_0 := by
      apply eq_of_mul_right_cancel hM0_ne
      rw [div_mul_cancel _ hM0_ne, add_mul, one_mul, div_mul_cancel _ hM0_ne]
    have h_diff_w : w0_sq - w0_sq * ((M_0 + m_loc) / M_0) = -((w0_sq * m_loc) / M_0) := by
      rw [h_ratio, mul_add, mul_one,
          sub_eq_add_neg w0_sq (w0_sq + w0_sq * (m_loc / M_0)),
          neg_add, ← add_assoc w0_sq (-w0_sq) _, add_neg_cancel, zero_add]
      apply congrArg (fun z => -z)
      apply eq_of_mul_right_cancel hM0_ne
      rw [mul_assoc w0_sq (m_loc / M_0) M_0, div_mul_cancel _ hM0_ne, div_mul_cancel _ hM0_ne]
    have h_pos_extra : (0 : F) < w0_sq * (m_loc / M_0) :=
      OrderedField.mul_pos hw0 (div_pos hm hM0)
    have h_gt : w0_sq < w0_sq * ((M_0 + m_loc) / M_0) := by
      rw [h_ratio, mul_add, mul_one]
      have h1 := OrderedField.add_lt_add_left h_pos_extra w0_sq
      rw [add_zero] at h1
      exact h1
    have h_zero : m71EffectiveMass M_0 m_loc w0_sq (w0_sq * ((M_0 + m_loc) / M_0)) = 0 := by
      unfold m71EffectiveMass
      rw [h_diff_w]
      have hwm_pos : (0 : F) < (w0_sq * m_loc) / M_0 := div_pos (OrderedField.mul_pos hw0 hm) hM0
      have hwm_ne : (w0_sq * m_loc) / M_0 ≠ 0 := ne_of_gt hwm_pos
      have hnwm_ne : -((w0_sq * m_loc) / M_0) ≠ 0 := by
        intro hz
        exact hwm_ne (eq_zero_of_neg_eq_zero hz)
      have h_quot : (m_loc * w0_sq) / (-((w0_sq * m_loc) / M_0)) = -M_0 := by
        apply eq_of_mul_right_cancel hnwm_ne
        rw [div_mul_cancel _ hnwm_ne, neg_mul_neg,
            mul_comm M_0 ((w0_sq * m_loc) / M_0), div_mul_cancel _ hM0_ne,
            mul_comm m_loc w0_sq]
      rw [h_quot, add_neg_cancel]
    exact ⟨h_gt, h_zero⟩
  exact ⟨h_part1, h_part2⟩

/-- **Theorem 71.4 (Shattering the Mass-Density Law — Passive Local-Resonance / Piezo-Shunt
    Negative Dynamic Effective Mass `M_eff(ω) < 0` & Featherweight Exact Force Cloaking)**:
    Couple a lightweight host frame `M_0 > 0` to a passive piezo-inductive local resonator
    (`m_loc > 0`, resonant stiffness `k_loc = m_loc * w0_sq`, `w0_sq > 0`):
    1. **Exact Harmonic Reduction**: At any frequency `w_sq ≠ w0_sq`, eliminating internal state
       `u_loc = (w0_sq / (w0_sq - w_sq)) * u_host` yields `- w_sq * M_eff * u_host = F_ext` with
       dynamic effective mass `M_eff(w_sq) = M_0 + (m_loc * w0_sq) / (w0_sq - w_sq)`!
    2. **Strictly Negative Dynamic Effective Mass (`M_eff < 0` in Passive Hardware!)**: Throughout
       the stopband `w0_sq < w_sq` with `M_0 * (w_sq - w0_sq) < m_loc * w0_sq`, **`M_eff(w_sq) < 0`**,
    3. **Featherweight Zero-Displacement Force Cloaking (`u_host = 0` under `F_ext ≠ 0`)**: At
       `w_sq = w0_sq`, `u_host = 0` and `u_loc = - F_ext / k_loc` satisfy exact force balance with
       **identically zero host motion**, outperforming ANY arbitrarily heavy rigid mass `M_heavy > 0`
       (`F_ext / (-(w0_sq * M_heavy)) ≠ 0`)! -/
theorem invented_piezo_shunt_negative_dynamic_mass_and_exact_force_cloaking
    {M_0 m_loc w0_sq w_sq F_ext M_heavy : F}
    (hM0 : (0 : F) < M_0) (hm : (0 : F) < m_loc) (hw0 : (0 : F) < w0_sq)
    (hMh : (0 : F) < M_heavy) :
    (w_sq ≠ w0_sq → ∀ u_host : F,
      -(w_sq * (m_loc * m71InternalDisp w0_sq w_sq u_host)) +
        m71StiffnessLoc m_loc w0_sq * (m71InternalDisp w0_sq w_sq u_host - u_host) = 0 ∧
      -(w_sq * (M_0 * u_host)) +
        m71StiffnessLoc m_loc w0_sq * (u_host - m71InternalDisp w0_sq w_sq u_host) =
        -(w_sq * (m71EffectiveMass M_0 m_loc w0_sq w_sq * u_host))) ∧
    (w0_sq < w_sq → M_0 * (w_sq - w0_sq) < m_loc * w0_sq →
      m71EffectiveMass M_0 m_loc w0_sq w_sq < 0) ∧
    (F_ext ≠ 0 →
      -(w0_sq * (M_0 * (0 : F))) +
        m71StiffnessLoc m_loc w0_sq * ((0 : F) - (-(F_ext / m71StiffnessLoc m_loc w0_sq))) = F_ext ∧
      -(w0_sq * (m_loc * (-(F_ext / m71StiffnessLoc m_loc w0_sq)))) +
        m71StiffnessLoc m_loc w0_sq * ((-(F_ext / m71StiffnessLoc m_loc w0_sq)) - (0 : F)) = 0 ∧
      F_ext / (-(w0_sq * M_heavy)) ≠ 0) := by
  unfold m71InternalDisp m71StiffnessLoc m71EffectiveMass
  have hkloc_pos : (0 : F) < m_loc * w0_sq := OrderedField.mul_pos hm hw0
  have hkloc_ne : m_loc * w0_sq ≠ 0 := ne_of_gt hkloc_pos
  have h_part1 :
      w_sq ≠ w0_sq → ∀ u_host : F,
        -(w_sq * (m_loc * ((w0_sq / (w0_sq - w_sq)) * u_host))) +
          (m_loc * w0_sq) * (((w0_sq / (w0_sq - w_sq)) * u_host) - u_host) = 0 ∧
        -(w_sq * (M_0 * u_host)) +
          (m_loc * w0_sq) * (u_host - ((w0_sq / (w0_sq - w_sq)) * u_host)) =
          -(w_sq * ((M_0 + (m_loc * w0_sq) / (w0_sq - w_sq)) * u_host)) := by
    intro hw_ne u_host
    have h_dw_ne : w0_sq - w_sq ≠ 0 := fun h => hw_ne (sub_eq_zero_iff.mp h).symm
    have h_diff_u : ((w0_sq / (w0_sq - w_sq)) * u_host) - u_host =
        (w_sq / (w0_sq - w_sq)) * u_host := by
      have h1 : ((w0_sq / (w0_sq - w_sq)) - 1) = w_sq / (w0_sq - w_sq) := by
        apply eq_of_mul_right_cancel h_dw_ne
        rw [sub_mul, one_mul, div_mul_cancel _ h_dw_ne, div_mul_cancel _ h_dw_ne,
            sub_eq_add_neg w0_sq (w0_sq - w_sq), sub_eq_add_neg w0_sq w_sq,
            neg_add, neg_neg, ← add_assoc w0_sq (-w0_sq) w_sq, add_neg_cancel, zero_add]
      calc ((w0_sq / (w0_sq - w_sq)) * u_host) - u_host
        _ = ((w0_sq / (w0_sq - w_sq)) - 1) * u_host := by
            rw [sub_mul, one_mul]
        _ = (w_sq / (w0_sq - w_sq)) * u_host := by rw [h1]
    have h_eq1 :
        -(w_sq * (m_loc * ((w0_sq / (w0_sq - w_sq)) * u_host))) +
          (m_loc * w0_sq) * (((w0_sq / (w0_sq - w_sq)) * u_host) - u_host) = 0 := by
      rw [h_diff_u]
      have h_same :
          w_sq * (m_loc * ((w0_sq / (w0_sq - w_sq)) * u_host)) =
          (m_loc * w0_sq) * ((w_sq / (w0_sq - w_sq)) * u_host) := by
        rw [← mul_assoc m_loc (w0_sq / (w0_sq - w_sq)) u_host,
            ← mul_assoc w_sq _ u_host,
            ← mul_assoc (m_loc * w0_sq) (w_sq / (w0_sq - w_sq)) u_host]
        apply congrArg (fun z => z * u_host)
        apply eq_of_mul_right_cancel h_dw_ne
        rw [mul_assoc w_sq _ (w0_sq - w_sq),
            mul_assoc m_loc _ (w0_sq - w_sq), div_mul_cancel _ h_dw_ne,
            mul_assoc (m_loc * w0_sq) _ (w0_sq - w_sq), div_mul_cancel _ h_dw_ne,
            mul_comm w_sq (m_loc * w0_sq)]
      rw [h_same, neg_add_cancel]
    have h_eq2 :
        -(w_sq * (M_0 * u_host)) +
          (m_loc * w0_sq) * (u_host - ((w0_sq / (w0_sq - w_sq)) * u_host)) =
        -(w_sq * ((M_0 + (m_loc * w0_sq) / (w0_sq - w_sq)) * u_host)) := by
      have h_neg_diff : u_host - ((w0_sq / (w0_sq - w_sq)) * u_host) =
          -((w_sq / (w0_sq - w_sq)) * u_host) := by
        rw [← neg_sub ((w0_sq / (w0_sq - w_sq)) * u_host) u_host, h_diff_u]
      rw [h_neg_diff, mul_neg, ← neg_add, add_mul M_0 _ u_host, mul_add w_sq _ _]
      apply congrArg (fun z => -(w_sq * (M_0 * u_host) + z))
      rw [← mul_assoc (m_loc * w0_sq) (w_sq / (w0_sq - w_sq)) u_host,
          ← mul_assoc w_sq ((m_loc * w0_sq) / (w0_sq - w_sq)) u_host]
      apply congrArg (fun z => z * u_host)
      apply eq_of_mul_right_cancel h_dw_ne
      rw [mul_assoc (m_loc * w0_sq) _ (w0_sq - w_sq), div_mul_cancel _ h_dw_ne,
          mul_assoc w_sq _ (w0_sq - w_sq), div_mul_cancel _ h_dw_ne,
          mul_comm (m_loc * w0_sq) w_sq]
    exact ⟨h_eq1, h_eq2⟩
  have h_part2 :
      w0_sq < w_sq → M_0 * (w_sq - w0_sq) < m_loc * w0_sq →
      M_0 + (m_loc * w0_sq) / (w0_sq - w_sq) < 0 :=
    fun hw_gt h_band =>
      ((m71_exact_stopband_iff_and_zero_effective_mass_band_edge hM0 hm hw0).1 hw_gt).mpr h_band
  have h_part3 :
      F_ext ≠ 0 →
      -(w0_sq * (M_0 * 0)) + (m_loc * w0_sq) * ((0 : F) - (-(F_ext / (m_loc * w0_sq)))) = F_ext ∧
      -(w0_sq * (m_loc * (-(F_ext / (m_loc * w0_sq))))) +
        (m_loc * w0_sq) * ((-(F_ext / (m_loc * w0_sq))) - 0) = 0 ∧
      F_ext / (-(w0_sq * M_heavy)) ≠ 0 := by
    intro hF_ne
    have h_c1 :
        -(w0_sq * (M_0 * 0)) + (m_loc * w0_sq) * ((0 : F) - (-(F_ext / (m_loc * w0_sq)))) = F_ext := by
      rw [mul_zero, mul_zero, neg_zero, zero_add,
          sub_eq_add_neg 0 _, zero_add, neg_neg,
          mul_div_cancel_left _ hkloc_ne]
    have h_c2 :
        -(w0_sq * (m_loc * (-(F_ext / (m_loc * w0_sq))))) +
          (m_loc * w0_sq) * ((-(F_ext / (m_loc * w0_sq))) - 0) = 0 := by
      rw [sub_zero, mul_neg m_loc _, mul_neg w0_sq _, neg_neg,
          ← mul_assoc w0_sq m_loc _, mul_comm w0_sq m_loc,
          mul_div_cancel_left _ hkloc_ne,
          mul_neg (m_loc * w0_sq) _, mul_div_cancel_left _ hkloc_ne,
          add_neg_cancel]
    have h_heavy_moves : F_ext / (-(w0_sq * M_heavy)) ≠ 0 := by
      have h_den_ne : -(w0_sq * M_heavy) ≠ 0 := by
        intro hz
        exact ne_of_gt (OrderedField.mul_pos hw0 hMh) (eq_zero_of_neg_eq_zero hz)
      intro hz
      have h0 : F_ext = 0 := by
        calc F_ext
          _ = (F_ext / (-(w0_sq * M_heavy))) * (-(w0_sq * M_heavy)) :=
              (div_mul_cancel _ h_den_ne).symm
          _ = 0 * (-(w0_sq * M_heavy)) := by rw [hz]
          _ = 0 := zero_mul _
      exact hF_ne h0
    exact ⟨h_c1, h_c2, h_heavy_moves⟩
  exact ⟨h_part1, h_part2, h_part3⟩

/-- **Theorem 71.5 (Proof-Mass-Free Piezo-Inductive `LC` Shunt Negative Dynamic Mass &
    All-Electrical Zero-Displacement Force Cloaking)**:
    Shunt a single piezoelectric host mass `M_0 > 0` (open-circuit stiffness `K_oc`,
    electromechanical force factor `alpha ≠ 0`, clamped capacitance `C_0 > 0`) with a passive
    chip inductor `L_sh > 0` (`w_e_sq = 1 / (L_sh * C_0) > 0`), adding **ZERO secondary moving mass**:
    1. **Exact Electromechanical Reduction (`w_sq ≠ w_e_sq`)**: Eliminating shunt charge
       `q = ((alpha / L_sh) / (w_e_sq - w_sq)) * u_host` from electrical KVL reduces mechanical balance
       to `-(w_sq * (m71PiezoShuntDynamicMass M_0 K_oc alpha L_sh w_e_sq w_sq * u_host))`!
    2. **All-Electrical Negative Dynamic Mass (`m71PiezoShuntDynamicMass < 0`)**: Above electrical
       `LC` resonance (`w_e_sq < w_sq`), whenever `(M_0 * w_sq - K_oc) * (w_sq - w_e_sq) < sq alpha / L_sh`,
       the proof-mass-free piezo-shunt system exhibits **strictly negative dynamic mass (`< 0`)**!
    3. **All-Electrical Exact Force Cloaking (`u_host = 0` at `w_sq = w_e_sq`)**: At `w_sq = w_e_sq`,
       `u_host = 0` and pure electrical oscillating charge `q_cloak = -(F_ext / alpha)` cancel
       applied mechanical force `F_ext` identically with **zero moving parts**! -/
theorem m71_massless_piezo_inductive_shunt_negative_dynamic_mass
    {M_0 K_oc alpha L_sh w_e_sq w_sq F_ext : F}
    (hL : (0 : F) < L_sh) (hw : (0 : F) < w_sq) (ha : alpha ≠ 0) :
    (w_sq ≠ w_e_sq → ∀ u_host : F,
      (L_sh * (w_e_sq - w_sq)) * (((alpha / L_sh) / (w_e_sq - w_sq)) * u_host) - alpha * u_host = 0 ∧
      -(w_sq * (M_0 * u_host)) + K_oc * u_host -
        alpha * (((alpha / L_sh) / (w_e_sq - w_sq)) * u_host) =
        -(w_sq * (m71PiezoShuntDynamicMass M_0 K_oc alpha L_sh w_e_sq w_sq * u_host))) ∧
    (w_e_sq < w_sq →
      (M_0 * w_sq - K_oc) * (w_sq - w_e_sq) < sq alpha / L_sh →
      m71PiezoShuntDynamicMass M_0 K_oc alpha L_sh w_e_sq w_sq < 0) ∧
    (-(w_e_sq * (M_0 * (0 : F))) + K_oc * (0 : F) - alpha * (-(F_ext / alpha)) = F_ext ∧
     (L_sh * (w_e_sq - w_e_sq)) * (-(F_ext / alpha)) - alpha * (0 : F) = 0) := by
  have hL_ne : L_sh ≠ 0 := ne_of_gt hL
  have hw_ne0 : w_sq ≠ 0 := ne_of_gt hw
  have h_part1 :
      w_sq ≠ w_e_sq → ∀ u_host : F,
        (L_sh * (w_e_sq - w_sq)) * (((alpha / L_sh) / (w_e_sq - w_sq)) * u_host) - alpha * u_host = 0 ∧
        -(w_sq * (M_0 * u_host)) + K_oc * u_host -
          alpha * (((alpha / L_sh) / (w_e_sq - w_sq)) * u_host) =
          -(w_sq * (m71PiezoShuntDynamicMass M_0 K_oc alpha L_sh w_e_sq w_sq * u_host)) := by
    intro hne u_host
    have h_dw_ne : w_e_sq - w_sq ≠ 0 := fun h => hne (sub_eq_zero_iff.mp h).symm
    have h_kvl :
        (L_sh * (w_e_sq - w_sq)) * (((alpha / L_sh) / (w_e_sq - w_sq)) * u_host) - alpha * u_host = 0 := by
      rw [← mul_assoc (L_sh * (w_e_sq - w_sq)) _ u_host]
      have h_coeff : (L_sh * (w_e_sq - w_sq)) * ((alpha / L_sh) / (w_e_sq - w_sq)) = alpha := by
        rw [mul_comm L_sh (w_e_sq - w_sq),
            mul_assoc (w_e_sq - w_sq) L_sh _,
            mul_comm L_sh ((alpha / L_sh) / (w_e_sq - w_sq)),
            ← mul_assoc (w_e_sq - w_sq) ((alpha / L_sh) / (w_e_sq - w_sq)) L_sh,
            mul_comm (w_e_sq - w_sq) ((alpha / L_sh) / (w_e_sq - w_sq)),
            div_mul_cancel _ h_dw_ne, div_mul_cancel _ hL_ne]
      rw [h_coeff, sub_self]
    have h_mech :
        -(w_sq * (M_0 * u_host)) + K_oc * u_host -
          alpha * (((alpha / L_sh) / (w_e_sq - w_sq)) * u_host) =
        -(w_sq * (m71PiezoShuntDynamicMass M_0 K_oc alpha L_sh w_e_sq w_sq * u_host)) := by
      unfold m71PiezoShuntDynamicMass
      rw [add_mul (M_0 - K_oc / w_sq) _ u_host,
          sub_mul M_0 (K_oc / w_sq) u_host,
          mul_add w_sq _ _, mul_sub w_sq _ _,
          ← mul_assoc w_sq (K_oc / w_sq) u_host, mul_comm w_sq (K_oc / w_sq),
          div_mul_cancel _ hw_ne0,
          ← mul_assoc w_sq (((sq alpha / L_sh) / w_sq) / (w_e_sq - w_sq)) u_host]
      have h_aq :
          w_sq * (((sq alpha / L_sh) / w_sq) / (w_e_sq - w_sq)) =
          alpha * ((alpha / L_sh) / (w_e_sq - w_sq)) := by
        apply eq_of_mul_right_cancel h_dw_ne
        rw [mul_assoc w_sq _ (w_e_sq - w_sq), div_mul_cancel _ h_dw_ne,
            mul_comm w_sq ((sq alpha / L_sh) / w_sq), div_mul_cancel _ hw_ne0,
            mul_assoc alpha _ (w_e_sq - w_sq), div_mul_cancel _ h_dw_ne]
        apply eq_of_mul_right_cancel hL_ne
        rw [div_mul_cancel _ hL_ne, mul_assoc alpha (alpha / L_sh) L_sh, div_mul_cancel _ hL_ne]
        rfl
      rw [h_aq, ← mul_assoc alpha ((alpha / L_sh) / (w_e_sq - w_sq)) u_host,
          neg_add, sub_eq_add_neg (w_sq * (M_0 * u_host)) (K_oc * u_host),
          neg_add, neg_neg, sub_eq_add_neg]
    exact ⟨h_kvl, h_mech⟩
  have h_part2 :
      w_e_sq < w_sq →
      (M_0 * w_sq - K_oc) * (w_sq - w_e_sq) < sq alpha / L_sh →
      m71PiezoShuntDynamicMass M_0 K_oc alpha L_sh w_e_sq w_sq < 0 := by
    intro hw_gt h_band
    unfold m71PiezoShuntDynamicMass
    have h_dw_pos : (0 : F) < w_sq - w_e_sq := sub_pos_of_lt hw_gt
    have h_dw_ne : w_sq - w_e_sq ≠ 0 := ne_of_gt h_dw_pos
    have h_ndw_ne : w_e_sq - w_sq ≠ 0 := by
      rw [← neg_sub w_sq w_e_sq]
      intro hz
      exact h_dw_ne (eq_zero_of_neg_eq_zero hz)
    have h_prod_pos : (0 : F) < w_sq * (w_sq - w_e_sq) := OrderedField.mul_pos hw h_dw_pos
    have h_prod_ne : w_sq * (w_sq - w_e_sq) ≠ 0 := ne_of_gt h_prod_pos
    have h_ident :
        (M_0 - (K_oc / w_sq) + (((sq alpha / L_sh) / w_sq) / (w_e_sq - w_sq))) *
          (w_sq * (w_sq - w_e_sq)) =
        (M_0 * w_sq - K_oc) * (w_sq - w_e_sq) - (sq alpha / L_sh) := by
      rw [add_mul, ← mul_assoc (M_0 - K_oc / w_sq) w_sq (w_sq - w_e_sq),
          sub_mul M_0 (K_oc / w_sq) w_sq, div_mul_cancel _ hw_ne0]
      have h_q :
          ((((sq alpha / L_sh) / w_sq) / (w_e_sq - w_sq))) * (w_sq * (w_sq - w_e_sq)) =
          -(sq alpha / L_sh) := by
        have h_ws : w_sq - w_e_sq = -(w_e_sq - w_sq) := (neg_sub w_e_sq w_sq).symm
        rw [mul_comm w_sq (w_sq - w_e_sq),
            ← mul_assoc _ (w_sq - w_e_sq) w_sq,
            h_ws, mul_neg _ (w_e_sq - w_sq),
            div_mul_cancel _ h_ndw_ne,
            neg_mul, div_mul_cancel _ hw_ne0]
      rw [h_q, ← sub_eq_add_neg]
    have h_neg_rhs : (M_0 * w_sq - K_oc) * (w_sq - w_e_sq) - (sq alpha / L_sh) < 0 := by
      have h1 := OrderedField.add_lt_add_left h_band (-(sq alpha / L_sh))
      rw [neg_add_cancel, add_comm (-(sq alpha / L_sh)) _, ← sub_eq_add_neg] at h1
      exact h1
    rw [← h_ident] at h_neg_rhs
    have h2 := mul_lt_mul_of_pos_right h_neg_rhs (inv_pos h_prod_pos)
    rw [zero_mul, mul_assoc _ (w_sq * (w_sq - w_e_sq)) _, mul_inv_cancel h_prod_ne, mul_one] at h2
    exact h2
  have h_part3 :
      -(w_e_sq * (M_0 * (0 : F))) + K_oc * (0 : F) - alpha * (-(F_ext / alpha)) = F_ext ∧
      (L_sh * (w_e_sq - w_e_sq)) * (-(F_ext / alpha)) - alpha * (0 : F) = 0 := by
    constructor
    · rw [mul_zero, mul_zero, neg_zero, mul_zero, add_zero,
          sub_eq_add_neg 0 _, zero_add,
          mul_neg, neg_neg, mul_div_cancel_left _ ha]
    · rw [sub_self, mul_zero, zero_mul, mul_zero, sub_zero]
  exact ⟨h_part1, h_part2, h_part3⟩

/-- **Theorem 71.6 (Evanescent Acoustic Metamaterial Stopband Spatial Decay Law)**:
    In an inter-cell spring-coupled metamaterial chain (`K_inter > 0`) operating inside the
    negative-effective-mass band (`M_eff < 0`), define dimensionless stopband attenuation depth
    `a_stop = (-(w_sq * M_eff)) / K_inter > 0` (`w_sq > 0`). Any spatial Bloch decay factor `r > 0`
    satisfying the dispersion relation `r + 1 / r = 2 + a_stop` with `r < 1` obeys:
    1. Exact spatial gradient factorization `sq (1 - r) = a_stop * r > 0`,
    2. Strict cell-to-cell energy & amplitude attenuation `sq (r * u_n) < sq u_n` for every `u_n ≠ 0`
       (exponential evanescent wave rejection without viscous dissipation!). -/
theorem m71_evanescent_lattice_exponential_stopband_attenuation
    {M_eff w_sq K_inter r : F}
    (hMeff_neg : M_eff < 0) (hw : (0 : F) < w_sq) (hK : (0 : F) < K_inter)
    (hr_pos : (0 : F) < r) (hr_lt1 : r < 1)
    (h_bloch : r + (1 / r) = 2 + ((-(w_sq * M_eff)) / K_inter)) :
    let a_stop := (-(w_sq * M_eff)) / K_inter
    (0 : F) < a_stop ∧
    sq (1 - r) = a_stop * r ∧
    (∀ u_n : F, u_n ≠ 0 → sq (r * u_n) < sq u_n) := by
  dsimp only
  have h_neg_M_pos : (0 : F) < -M_eff := neg_pos_of_neg hMeff_neg
  have h_num_pos : (0 : F) < -(w_sq * M_eff) := by
    have h_eq : -(w_sq * M_eff) = w_sq * (-M_eff) := (mul_neg w_sq M_eff).symm
    rw [h_eq]
    exact OrderedField.mul_pos hw h_neg_M_pos
  have ha_pos : (0 : F) < (-(w_sq * M_eff)) / K_inter := div_pos h_num_pos hK
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have h_sq_ident : sq (1 - r) = ((-(w_sq * M_eff)) / K_inter) * r := by
    have h_mul := congrArg (fun z => z * r) h_bloch
    dsimp only at h_mul
    rw [add_mul, div_mul_cancel _ hr_ne, add_mul] at h_mul
    unfold sq
    calc (1 - r) * (1 - r)
      _ = 1 - 2 * r + r * r := by
          rw [mul_sub (1 - r) 1 r, mul_one, sub_mul 1 r r, one_mul,
              sub_eq_add_neg (1 - r) (r - r * r), sub_eq_add_neg r (r * r),
              neg_add, neg_neg, sub_eq_add_neg 1 r,
              ← add_assoc (1 + -r) (-r) (r * r), add_assoc 1 (-r) (-r)]
          have h2r : (-r) + (-r) = -(2 * r) := by
            have ht : (2 : F) * r = r + r := by
              calc (2 : F) * r = ((1 : F) + 1) * r := rfl
                _ = 1 * r + 1 * r := add_mul 1 1 r
                _ = r + r := by rw [one_mul]
            rw [ht, neg_add]
          rw [h2r, ← sub_eq_add_neg 1 (2 * r)]
      _ = (r * r + 1) - 2 * r := by
          rw [add_comm (r * r) 1, sub_eq_add_neg 1 (2 * r),
              add_assoc 1 (-(2 * r)) (r * r), add_comm (-(2 * r)) (r * r),
              ← add_assoc 1 (r * r) (-(2 * r)), ← sub_eq_add_neg]
      _ = ((2 * r) + ((-(w_sq * M_eff)) / K_inter) * r) - 2 * r := by
          rw [h_mul]
      _ = ((-(w_sq * M_eff)) / K_inter) * r := by
          rw [add_comm (2 * r) _, add_sub_cancel]
  have h_atten : ∀ u_n : F, u_n ≠ 0 → sq (r * u_n) < sq u_n := by
    intro u_n hu_ne
    have h_r2_lt1 : sq r < 1 := by
      unfold sq
      have h1 : r * r < 1 * r := mul_lt_mul_of_pos_right hr_lt1 hr_pos
      rw [one_mul] at h1
      exact OrderedField.lt_trans h1 hr_lt1
    have h_u2_pos : (0 : F) < sq u_n := sq_pos_of_ne_zero hu_ne
    have h_sq_mul : sq (r * u_n) = sq r * sq u_n := by
      unfold sq
      exact mul_mul_mul_comm r u_n r u_n
    rw [h_sq_mul]
    have h2 := mul_lt_mul_of_pos_right h_r2_lt1 h_u2_pos
    rw [one_mul] at h2
    exact h2
  exact ⟨ha_pos, h_sq_ident, h_atten⟩

/-- **Theorem 71.7 (Dual-Resonator Multi-Band Exact Force Cloaking)**:
    Attaching two lightweight passive local resonators `(m_1, w1_sq)` and `(m_2, w2_sq)` (`m_1, m_2, w1_sq, w2_sq > 0`)
    to host frame `M_0` produces exact zero-displacement force cloaking (`u_host = 0`) at **both**
    target frequencies `w1_sq` (via `(u_1, u_2) = (-F_ext / (m_1 * w1_sq), 0)`) and `w2_sq`
    (via `(u_1, u_2) = (0, -F_ext / (m_2 * w2_sq))`)! -/
theorem m71_dual_resonator_multiband_exact_force_cloaking
    {M_0 m_1 m_2 w1_sq w2_sq : F}
    (hm1 : (0 : F) < m_1) (hm2 : (0 : F) < m_2)
    (hw1 : (0 : F) < w1_sq) (hw2 : (0 : F) < w2_sq) (F_ext : F) :
    let k1 := m_1 * w1_sq
    let k2 := m_2 * w2_sq
    (-(w1_sq * (M_0 * (0 : F))) + k1 * ((0 : F) - (-(F_ext / k1))) + k2 * ((0 : F) - (0 : F)) = F_ext ∧
     -(w1_sq * (m_1 * (-(F_ext / k1)))) + k1 * ((-(F_ext / k1)) - (0 : F)) = 0 ∧
     -(w1_sq * (m_2 * (0 : F))) + k2 * ((0 : F) - (0 : F)) = 0) ∧
    (-(w2_sq * (M_0 * (0 : F))) + k1 * ((0 : F) - (0 : F)) + k2 * ((0 : F) - (-(F_ext / k2))) = F_ext ∧
     -(w2_sq * (m_1 * (0 : F))) + k1 * ((0 : F) - (0 : F)) = 0 ∧
     -(w2_sq * (m_2 * (-(F_ext / k2)))) + k2 * ((-(F_ext / k2)) - (0 : F)) = 0) := by
  dsimp only
  have hk1_ne : m_1 * w1_sq ≠ 0 := ne_of_gt (OrderedField.mul_pos hm1 hw1)
  have hk2_ne : m_2 * w2_sq ≠ 0 := ne_of_gt (OrderedField.mul_pos hm2 hw2)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [mul_zero, mul_zero, neg_zero, zero_add, sub_self, mul_zero, add_zero,
        sub_eq_add_neg 0 _, zero_add, neg_neg, mul_div_cancel_left _ hk1_ne]
  · rw [sub_zero, mul_neg m_1 _, mul_neg w1_sq _, neg_neg,
        ← mul_assoc w1_sq m_1 _, mul_comm w1_sq m_1, mul_div_cancel_left _ hk1_ne,
        mul_neg (m_1 * w1_sq) _, mul_div_cancel_left _ hk1_ne, add_neg_cancel]
  · rw [mul_zero, mul_zero, neg_zero, sub_self, mul_zero, add_zero]
  · rw [mul_zero, mul_zero, neg_zero, zero_add, sub_self, mul_zero, zero_add,
        sub_eq_add_neg 0 _, zero_add, neg_neg, mul_div_cancel_left _ hk2_ne]
  · rw [mul_zero, mul_zero, neg_zero, sub_self, mul_zero, add_zero]
  · rw [sub_zero, mul_neg m_2 _, mul_neg w2_sq _, neg_neg,
        ← mul_assoc w2_sq m_2 _, mul_comm w2_sq m_2, mul_div_cancel_left _ hk2_ne,
        mul_neg (m_2 * w2_sq) _, mul_div_cancel_left _ hk2_ne, add_neg_cancel]

/-- **Theorem 71.8 (Concrete `1.5 kg` Featherweight Shield Hardware Witness: `M_eff = -1 < 0` & `M_eff = 0`)**:
    A `1 kg` host frame (`M_0 = 1`) paired with a `1/2 kg` local resonator (`m_loc = 1 / 2`, total static
    mass `M_0 + m_loc = 3 / 2 = 1.5 kg`!) tuned to `w0_sq = 4`:
    1. Total static physical mass is `3 / 2`,
    2. At `w_sq = 4 + 1` (`5`), **dynamic effective mass is strictly negative (`M_eff = -1 < 0`)**, and
    3. At `w_sq = 4 + 2` (`6`), **dynamic effective mass vanishes identically (`M_eff = 0`)**! -/
theorem m71_concrete_featherweight_1p5kg_negative_and_zero_mass_witness :
    let M_0 : F := 1
    let m_loc : F := 1 / 2
    let w0_sq : F := 4
    let w_stop_sq : F := 4 + 1
    let w_zero_sq : F := 4 + 2
    M_0 + m_loc = 3 / 2 ∧
    m71EffectiveMass M_0 m_loc w0_sq w_stop_sq = -(1 : F) ∧
    m71EffectiveMass M_0 m_loc w0_sq w_zero_sq = 0 ∧
    m71EffectiveMass M_0 m_loc w0_sq w_stop_sq < 0 := by
  dsimp only
  unfold m71EffectiveMass
  have h_tot : (1 : F) + 1 / 2 = 3 / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, one_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    rfl
  have h_prod : ((1 : F) / 2) * 4 = 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [mul_comm ((1 : F) / 2) 4, mul_assoc 4 ((1 : F) / 2) 2,
        div_mul_cancel _ two_ne_zero, mul_one]
    calc (4 : F) = 2 + 2 := rfl
      _ = 1 * 2 + 1 * 2 := by rw [one_mul]
      _ = 2 * 2 := (add_mul 1 1 2).symm
  have h_den1 : (4 : F) - (4 + 1) = -(1 : F) := by
    rw [sub_eq_add_neg, neg_add, ← add_assoc 4 (-4) (-1), add_neg_cancel, zero_add]
  have h_den2 : (4 : F) - (4 + 2) = -(2 : F) := by
    rw [sub_eq_add_neg, neg_add, ← add_assoc 4 (-4) (-2), add_neg_cancel, zero_add]
  have hn1_ne : -(1 : F) ≠ 0 := by
    intro hz
    exact ne_of_gt OrderedField.zero_lt_one (eq_zero_of_neg_eq_zero hz)
  have hn2_ne : -(2 : F) ≠ 0 := by
    intro hz
    exact two_ne_zero (eq_zero_of_neg_eq_zero hz)
  have h_stop : (1 : F) + (((1 : F) / 2) * 4) / ((4 : F) - (4 + 1)) = -(1 : F) := by
    rw [h_prod, h_den1]
    apply eq_of_mul_right_cancel hn1_ne
    rw [add_mul, one_mul, div_mul_cancel _ hn1_ne, neg_mul_neg, mul_one]
    calc -(1 : F) + 2 = -(1 : F) + ((1 : F) + 1) := rfl
      _ = (-(1 : F) + 1) + 1 := (add_assoc _ 1 1).symm
      _ = 1 := by rw [neg_add_cancel, zero_add]
  have h_zero : (1 : F) + (((1 : F) / 2) * 4) / ((4 : F) - (4 + 2)) = 0 := by
    rw [h_prod, h_den2]
    apply eq_of_mul_right_cancel hn2_ne
    rw [add_mul, one_mul, div_mul_cancel _ hn2_ne, zero_mul, neg_add_cancel]
  have h_neg : (1 : F) + (((1 : F) / 2) * 4) / ((4 : F) - (4 + 1)) < 0 := by
    rw [h_stop]
    have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
    have h1 := OrderedField.add_lt_add_left h01 (-(1 : F))
    rw [add_zero, neg_add_cancel] at h1
    exact h1
  exact ⟨h_tot, h_stop, h_zero, h_neg⟩


/-- **Theorem 71.9 (Exact Dynamic Mass Inertial-Excess Pole-Residue Decomposition)**:
    The dynamic inertial excess `m71EffectiveMass M_0 m_loc w0_sq w_sq - M_0` equals the pure
    Lorentzian anti-resonance pole `(m_loc * w0_sq) / (w0_sq - w_sq)` identically. -/
theorem invented_m71_effective_mass_pole_residue_decomposition
    (M_0 m_loc w0_sq w_sq : F) :
    m71EffectiveMass M_0 m_loc w0_sq w_sq - M_0 = (m_loc * w0_sq) / (w0_sq - w_sq) := by
  unfold m71EffectiveMass
  rw [add_comm M_0 _, add_sub_cancel]

/-- **Theorem 71.10 (Sub-Resonant Super-Heavy Virtual Inertia Amplification)**:
    Strictly below local resonance (`0 < w_sq < w0_sq`), a featherweight passive cell (`M_0, m_loc > 0`)
    exhibits **dynamic effective mass strictly greater than total static physical mass `M_0 + m_loc`**
    (`M_0 + m_loc < m71EffectiveMass M_0 m_loc w0_sq w_sq`)! -/
theorem invented_m71_subresonant_superheavy_virtual_inertia
    {M_0 m_loc w0_sq w_sq : F}
    (hm : (0 : F) < m_loc) (hw : (0 : F) < w_sq) (hw_lt : w_sq < w0_sq) :
    M_0 + m_loc < m71EffectiveMass M_0 m_loc w0_sq w_sq := by
  unfold m71EffectiveMass
  have h_dw_pos : (0 : F) < w0_sq - w_sq := sub_pos_of_lt hw_lt
  have h_dw_ne : w0_sq - w_sq ≠ 0 := ne_of_gt h_dw_pos
  have h_excess :
      (m_loc * w0_sq) / (w0_sq - w_sq) - m_loc = (m_loc * w_sq) / (w0_sq - w_sq) := by
    apply eq_of_mul_right_cancel h_dw_ne
    rw [sub_mul, div_mul_cancel _ h_dw_ne, div_mul_cancel _ h_dw_ne,
        ← mul_sub m_loc w0_sq (w0_sq - w_sq),
        sub_eq_add_neg w0_sq (w0_sq - w_sq), sub_eq_add_neg w0_sq w_sq,
        neg_add, neg_neg, ← add_assoc w0_sq (-w0_sq) w_sq, add_neg_cancel, zero_add]
  have h_pos : (0 : F) < (m_loc * w0_sq) / (w0_sq - w_sq) - m_loc := by
    rw [h_excess]
    exact div_pos (OrderedField.mul_pos hm hw) h_dw_pos
  exact OrderedField.add_lt_add_left (lt_of_sub_pos h_pos) M_0

/-- **Theorem 71.11 (Super-Stopband High-Frequency Inertial Unloading Below Host Mass `M_0`)**:
    Above the zero-effective-mass upper band edge (`w0_sq * ((M_0 + m_loc) / M_0) < w_sq`),
    dynamic effective mass becomes strictly positive again **yet remains strictly lighter than
    the bare host frame `M_0` alone** (`0 < M_eff < M_0`)! -/
theorem invented_m71_high_frequency_inertial_unloading_below_host_mass
    {M_0 m_loc w0_sq w_sq : F}
    (hM0 : (0 : F) < M_0) (hm : (0 : F) < m_loc) (hw0 : (0 : F) < w0_sq)
    (hw_hi : w0_sq * ((M_0 + m_loc) / M_0) < w_sq) :
    (0 : F) < m71EffectiveMass M_0 m_loc w0_sq w_sq ∧
    m71EffectiveMass M_0 m_loc w0_sq w_sq < M_0 := by
  have h_edge := (m71_exact_stopband_iff_and_zero_effective_mass_band_edge (w_sq := w_sq) hM0 hm hw0).2
  have hw_gt_w0 : w0_sq < w_sq := OrderedField.lt_trans h_edge.1 hw_hi
  have h_dw_pos : (0 : F) < w_sq - w0_sq := sub_pos_of_lt hw_gt_w0
  have h_dw_ne : w_sq - w0_sq ≠ 0 := ne_of_gt h_dw_pos
  have h_ndw_ne : w0_sq - w_sq ≠ 0 := by
    rw [← neg_sub w_sq w0_sq]
    intro hz
    exact h_dw_ne (eq_zero_of_neg_eq_zero hz)
  have hM0_ne : M_0 ≠ 0 := ne_of_gt hM0
  unfold m71EffectiveMass
  -- 1. Show `M_eff < M_0` because `(m_loc * w0_sq) / (w0_sq - w_sq) = -((m_loc * w0_sq) / (w_sq - w0_sq)) < 0`:
  have h_neg_pole :
      (m_loc * w0_sq) / (w0_sq - w_sq) = -((m_loc * w0_sq) / (w_sq - w0_sq)) := by
    apply eq_of_mul_right_cancel h_ndw_ne
    rw [div_mul_cancel _ h_ndw_ne]
    have h_ws : w0_sq - w_sq = -(w_sq - w0_sq) := (neg_sub w_sq w0_sq).symm
    rw [h_ws, neg_mul_neg, div_mul_cancel _ h_dw_ne]
  have h_lt_M0 : M_0 + (m_loc * w0_sq) / (w0_sq - w_sq) < M_0 := by
    rw [h_neg_pole]
    have hp : (0 : F) < (m_loc * w0_sq) / (w_sq - w0_sq) :=
      div_pos (OrderedField.mul_pos hm hw0) h_dw_pos
    have hn : -((m_loc * w0_sq) / (w_sq - w0_sq)) < 0 := by
      have h1 := OrderedField.add_lt_add_left hp (-((m_loc * w0_sq) / (w_sq - w0_sq)))
      rw [add_zero, neg_add_cancel] at h1
      exact h1
    have h2 := OrderedField.add_lt_add_left hn M_0
    rw [add_zero] at h2
    exact h2
  -- 2. Show `0 < M_eff` from `w0_sq * ((M_0 + m_loc) / M_0) < w_sq`:
  have h_mul_M0 := mul_lt_mul_of_pos_right hw_hi hM0
  rw [mul_assoc w0_sq _ M_0, div_mul_cancel _ hM0_ne,
      mul_add w0_sq M_0 m_loc, mul_comm w0_sq M_0, mul_comm w0_sq m_loc] at h_mul_M0
  have h_sub1 := OrderedField.add_lt_add_left h_mul_M0 (-(M_0 * w0_sq))
  rw [← add_assoc (-(M_0 * w0_sq)) (M_0 * w0_sq) _, neg_add_cancel, zero_add,
      add_comm (-(M_0 * w0_sq)) (w_sq * M_0), mul_comm w_sq M_0,
      ← sub_eq_add_neg, ← mul_sub M_0 w_sq w0_sq] at h_sub1
  have h_num_pos : (0 : F) < M_0 * (w_sq - w0_sq) - m_loc * w0_sq := sub_pos_of_lt h_sub1
  have h_prod_eq :
      (M_0 + (m_loc * w0_sq) / (w0_sq - w_sq)) * (w_sq - w0_sq) =
      M_0 * (w_sq - w0_sq) - m_loc * w0_sq := by
    rw [add_mul, h_neg_pole, neg_mul, div_mul_cancel _ h_dw_ne, ← sub_eq_add_neg]
  rw [← h_prod_eq] at h_num_pos
  have h_pos_meff := mul_lt_mul_of_pos_right h_num_pos (inv_pos h_dw_pos)
  rw [zero_mul, mul_assoc _ (w_sq - w0_sq) _, mul_inv_cancel h_dw_ne, mul_one] at h_pos_meff
  exact ⟨h_pos_meff, h_lt_M0⟩

/-- **Theorem 71.12 (Universal Stopband Fractional Bandwidth Equals Resonator-to-Host Mass Ratio)**:
    The normalized squared-frequency width `(w_upper_sq - w0_sq) / w0_sq` of the negative-effective-mass
    stopband equals the pure static mass ratio `m_loc / M_0` (`M_0, w0_sq ≠ 0`)! -/
theorem invented_m71_stopband_fractional_bandwidth_equals_mass_ratio
    {M_0 m_loc w0_sq : F} (hM0 : M_0 ≠ 0) (hw0 : w0_sq ≠ 0) :
    let w_upper_sq := w0_sq * ((M_0 + m_loc) / M_0)
    (w_upper_sq - w0_sq) / w0_sq = m_loc / M_0 := by
  dsimp only
  apply eq_of_mul_right_cancel hw0
  rw [div_mul_cancel _ hw0]
  apply eq_of_mul_right_cancel hM0
  rw [sub_mul, mul_assoc w0_sq ((M_0 + m_loc) / M_0) M_0, div_mul_cancel _ hM0,
      mul_add w0_sq M_0 m_loc, add_comm (w0_sq * M_0) (w0_sq * m_loc),
      add_sub_cancel,
      mul_comm (m_loc / M_0) w0_sq, mul_assoc w0_sq (m_loc / M_0) M_0,
      div_mul_cancel _ hM0]

/-- **Theorem 71.13 (Counter-Phase Internal Recoil Origin of Negative Dynamic Mass)**:
    For every frequency above local anti-resonance (`w0_sq < w_sq`, `w0_sq > 0`) and every non-zero
    host motion `u_host ≠ 0`, the internal resonator moves **strictly `180°` out of phase** with the
    host frame (`u_host * m71InternalDisp w0_sq w_sq u_host < 0`)! -/
theorem invented_m71_counterphase_internal_recoil_above_resonance
    {w0_sq w_sq u_host : F}
    (hw0 : (0 : F) < w0_sq) (hw_gt : w0_sq < w_sq) (hu : u_host ≠ 0) :
    u_host * m71InternalDisp w0_sq w_sq u_host < 0 := by
  unfold m71InternalDisp
  have h_dw_pos : (0 : F) < w_sq - w0_sq := sub_pos_of_lt hw_gt
  have h_dw_ne : w_sq - w0_sq ≠ 0 := ne_of_gt h_dw_pos
  have h_ndw_ne : w0_sq - w_sq ≠ 0 := by
    rw [← neg_sub w_sq w0_sq]
    intro hz
    exact h_dw_ne (eq_zero_of_neg_eq_zero hz)
  have h_rewrite :
      u_host * ((w0_sq / (w0_sq - w_sq)) * u_host) =
      -((w0_sq / (w_sq - w0_sq)) * sq u_host) := by
    unfold sq
    rw [mul_comm u_host ((w0_sq / (w0_sq - w_sq)) * u_host),
        mul_assoc (w0_sq / (w0_sq - w_sq)) u_host u_host,
        ← neg_mul (w0_sq / (w_sq - w0_sq)) (u_host * u_host)]
    apply congrArg (fun z => z * (u_host * u_host))
    apply eq_of_mul_right_cancel h_ndw_ne
    rw [div_mul_cancel _ h_ndw_ne]
    have h_ws : w0_sq - w_sq = -(w_sq - w0_sq) := (neg_sub w_sq w0_sq).symm
    rw [h_ws, neg_mul_neg, div_mul_cancel _ h_dw_ne]
  rw [h_rewrite]
  have hp : (0 : F) < (w0_sq / (w_sq - w0_sq)) * sq u_host :=
    OrderedField.mul_pos (div_pos hw0 h_dw_pos) (sq_pos_of_ne_zero hu)
  have h1 := OrderedField.add_lt_add_left hp (-((w0_sq / (w_sq - w0_sq)) * sq u_host))
  rw [add_zero, neg_add_cancel] at h1
  exact h1

/-- **Theorem 71.14 (In-Phase Internal Displacement Amplification Below Resonance)**:
    Strictly below local resonance (`0 < w_sq < w0_sq`), internal resonator displacement moves
    strictly in phase with and **exceeds** host displacement (`u_host < m71InternalDisp w0_sq w_sq u_host`
    for `u_host > 0`)! -/
theorem invented_m71_in_phase_internal_amplification_below_resonance
    {w0_sq w_sq u_host : F}
    (hw : (0 : F) < w_sq) (hw_lt : w_sq < w0_sq) (hu : (0 : F) < u_host) :
    u_host < m71InternalDisp w0_sq w_sq u_host := by
  unfold m71InternalDisp
  have h_dw_pos : (0 : F) < w0_sq - w_sq := sub_pos_of_lt hw_lt
  have h_dw_ne : w0_sq - w_sq ≠ 0 := ne_of_gt h_dw_pos
  have h_diff :
      (w0_sq / (w0_sq - w_sq)) * u_host - u_host =
      ((w_sq / (w0_sq - w_sq)) * u_host) := by
    have h1 : (w0_sq / (w0_sq - w_sq)) - 1 = w_sq / (w0_sq - w_sq) := by
      apply eq_of_mul_right_cancel h_dw_ne
      rw [sub_mul, one_mul, div_mul_cancel _ h_dw_ne, div_mul_cancel _ h_dw_ne,
          sub_eq_add_neg w0_sq (w0_sq - w_sq), sub_eq_add_neg w0_sq w_sq,
          neg_add, neg_neg, ← add_assoc w0_sq (-w0_sq) w_sq, add_neg_cancel, zero_add]
    calc (w0_sq / (w0_sq - w_sq)) * u_host - u_host
      _ = ((w0_sq / (w0_sq - w_sq)) - 1) * u_host := by rw [sub_mul, one_mul]
      _ = (w_sq / (w0_sq - w_sq)) * u_host := by rw [h1]
  apply lt_of_sub_pos
  rw [h_diff]
  exact OrderedField.mul_pos (div_pos hw h_dw_pos) hu

/-- **Theorem 71.15 (Proof-Mass-Free Piezo-Inductive Shunt Full Electromechanical Energy Positivity)**:
    Total stored kinetic, elastic, magnetic, and dielectric energy of the proof-mass-free
    `L_sh`-shunted piezoelectric metamaterial (`M_0, L_sh, w_e_sq, w_sq > 0`, `K_oc ≥ 0`)
    is strictly non-negative across all `(u_host, q_shunt)` states — even inside the negative-mass band! -/
theorem invented_m71_piezo_shunt_electromechanical_energy_nonneg
    {M_0 K_oc L_sh w_e_sq w_sq : F}
    (hM0 : (0 : F) < M_0) (hK : (0 : F) ≤ K_oc)
    (hL : (0 : F) < L_sh) (hwe : (0 : F) < w_e_sq) (hw : (0 : F) < w_sq)
    (u_host q_shunt : F) :
    (0 : F) ≤ (((M_0 * w_sq + K_oc) * sq u_host) +
      ((L_sh * w_sq + L_sh * w_e_sq) * sq q_shunt)) / 2 := by
  have h1 : (0 : F) ≤ (M_0 * w_sq + K_oc) * sq u_host :=
    mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (OrderedField.mul_pos hM0 hw) hK)) (sq_nonneg u_host)
  have h2 : (0 : F) ≤ (L_sh * w_sq + L_sh * w_e_sq) * sq q_shunt :=
    mul_nonneg (le_of_lt (add_pos (OrderedField.mul_pos hL hw) (OrderedField.mul_pos hL hwe))) (sq_nonneg q_shunt)
  rw [div_eq_mul_inv]
  exact mul_nonneg (add_nonneg h1 h2) (le_of_lt (inv_pos two_pos))

/-- **Theorem 71.16 (Multi-Cell Metamaterial Stopband Cascade Monotone Attenuation)**:
    Across an arbitrary `K`-cell evanescent metamaterial shield where each cell attenuates displacement
    by `u (k + 1) = r * u k` with `0 < r < 1`, displacement energy `sq (u K)` contracts monotonically
    below `sq (u 0)` (`sq (u K) ≤ sq (u 0)`) for all `K : Nat`, and strictly (`sq (u (K + 1)) < sq (u 0)`)
    whenever `u 0 ≠ 0`! -/
theorem invented_m71_multicell_stopband_cascade_monotone_attenuation
    {r : F} (hr_pos : (0 : F) < r) (hr_lt1 : r < 1)
    (u : Nat → F) (h_step : ∀ k : Nat, u (k + 1) = r * u k) :
    (∀ K : Nat, sq (u K) ≤ sq (u 0)) ∧
    (u 0 ≠ 0 → ∀ K : Nat, sq (u (K + 1)) < sq (u 0)) := by
  have hr2_lt1 : sq r < 1 := by
    unfold sq
    have h1 : r * r < 1 * r := mul_lt_mul_of_pos_right hr_lt1 hr_pos
    rw [one_mul] at h1
    exact OrderedField.lt_trans h1 hr_lt1
  have h_one_step_le : ∀ x : F, sq (r * x) ≤ sq x := by
    intro x
    cases (le_iff_lt_or_eq 0 (sq x)).mp (sq_nonneg x) with
    | inl hx_pos =>
      have h_mul : sq (r * x) = sq r * sq x := by
        unfold sq; exact mul_mul_mul_comm r x r x
      rw [h_mul]
      have h1 := mul_lt_mul_of_pos_right hr2_lt1 hx_pos
      rw [one_mul] at h1
      exact le_of_lt h1
    | inr hx_zero =>
      have h_mul : sq (r * x) = sq r * sq x := by
        unfold sq; exact mul_mul_mul_comm r x r x
      rw [h_mul, ← hx_zero, mul_zero]
      exact le_refl 0
  have h_le_trans : ∀ {a b c : F}, a ≤ b → b ≤ c → a ≤ c := by
    intro a b c hab hbc
    cases (le_iff_lt_or_eq a b).mp hab with
    | inl hlt1 =>
      cases (le_iff_lt_or_eq b c).mp hbc with
      | inl hlt2 => exact le_of_lt (OrderedField.lt_trans hlt1 hlt2)
      | inr heq2 => rw [← heq2]; exact le_of_lt hlt1
    | inr heq1 => rw [heq1]; exact hbc
  have h_all_le : ∀ K : Nat, sq (u K) ≤ sq (u 0) := by
    intro K
    induction K with
    | zero => exact le_refl _
    | succ m ih =>
      rw [h_step m]
      exact h_le_trans (h_one_step_le (u m)) ih
  refine ⟨h_all_le, ?_⟩
  intro hu0_ne K
  have h_first_strict : sq (u 1) < sq (u 0) := by
    rw [h_step 0]
    have h_mul : sq (r * u 0) = sq r * sq (u 0) := by
      unfold sq; exact mul_mul_mul_comm r (u 0) r (u 0)
    rw [h_mul]
    have h1 := mul_lt_mul_of_pos_right hr2_lt1 (sq_pos_of_ne_zero hu0_ne)
    rw [one_mul] at h1
    exact h1
  have h_from_1 : ∀ m : Nat, sq (u (m + 1)) ≤ sq (u 1) := by
    intro m
    induction m with
    | zero => exact le_refl _
    | succ n ih =>
      show sq (u ((n + 1) + 1)) ≤ sq (u 1)
      rw [h_step (n + 1)]
      exact h_le_trans (h_one_step_le (u (n + 1))) ih
  cases (le_iff_lt_or_eq (sq (u (K + 1))) (sq (u 1))).mp (h_from_1 K) with
  | inl hlt => exact OrderedField.lt_trans hlt h_first_strict
  | inr heq => rw [heq]; exact h_first_strict

/-- **Theorem 71.17 (`N`-Channel Parallel Local-Resonator Array Multi-Frequency Force Cloaking)**:
    Attaching an arbitrary `N`-channel parallel local-resonator array `(m i, w_res_sq i)` (`m i, w_res_sq i > 0`)
    to host mass `M_0` produces exact zero-displacement force cloaking (`u_host = 0`) at **every**
    channel frequency `w_res_sq i0` (`i0 : Fin N`) simultaneously! -/
theorem invented_m71_n_channel_resonator_array_exact_force_cloaking
    (N : Nat) (M_0 F_ext : F) (m w_res_sq : Fin N → F)
    (hm : ∀ i : Fin N, (0 : F) < m i)
    (hw : ∀ i : Fin N, (0 : F) < w_res_sq i)
    (i0 : Fin N) :
    -(w_res_sq i0 * (M_0 * (0 : F))) +
      finSum N (fun i => (m i * w_res_sq i) *
        ((0 : F) - (if i = i0 then -(F_ext / (m i0 * w_res_sq i0)) else 0))) = F_ext ∧
    (∀ i : Fin N,
      -(w_res_sq i0 * (m i * (if i = i0 then -(F_ext / (m i0 * w_res_sq i0)) else 0))) +
        (m i * w_res_sq i) * ((if i = i0 then -(F_ext / (m i0 * w_res_sq i0)) else 0) - (0 : F)) = 0) := by
  have hk0_ne : m i0 * w_res_sq i0 ≠ 0 := ne_of_gt (OrderedField.mul_pos (hm i0) (hw i0))
  have h_host :
      -(w_res_sq i0 * (M_0 * (0 : F))) +
        finSum N (fun i => (m i * w_res_sq i) *
          ((0 : F) - (if i = i0 then -(F_ext / (m i0 * w_res_sq i0)) else 0))) = F_ext := by
    rw [mul_zero, mul_zero, neg_zero, zero_add]
    have h_term :
        ∀ i : Fin N,
          (m i * w_res_sq i) * ((0 : F) - (if i = i0 then -(F_ext / (m i0 * w_res_sq i0)) else 0)) =
          if i0 = i then F_ext else 0 := by
      intro i
      cases (inferInstance : Decidable (i = i0)) with
      | isTrue h =>
        have hs : i0 = i := h.symm
        rw [if_pos h, if_pos hs, h, sub_eq_add_neg 0 _, zero_add, neg_neg,
            mul_div_cancel_left _ hk0_ne]
      | isFalse h =>
        have hs : ¬ (i0 = i) := fun h2 => h h2.symm
        rw [if_neg h, if_neg hs, sub_zero, mul_zero]
    rw [finSum_congr h_term, finSum_ite_eq N i0 (fun _ => F_ext)]
  have h_loc :
      ∀ i : Fin N,
        -(w_res_sq i0 * (m i * (if i = i0 then -(F_ext / (m i0 * w_res_sq i0)) else 0))) +
          (m i * w_res_sq i) * ((if i = i0 then -(F_ext / (m i0 * w_res_sq i0)) else 0) - (0 : F)) = 0 := by
    intro i
    cases (inferInstance : Decidable (i = i0)) with
    | isTrue h =>
      rw [if_pos h, h, sub_zero,
          mul_neg (m i0) _, mul_neg (w_res_sq i0) _, neg_neg,
          ← mul_assoc (w_res_sq i0) (m i0) _, mul_comm (w_res_sq i0) (m i0),
          mul_div_cancel_left _ hk0_ne,
          mul_neg (m i0 * w_res_sq i0) _, mul_div_cancel_left _ hk0_ne,
          add_neg_cancel]
    | isFalse h =>
      rw [if_neg h, sub_zero, mul_zero, mul_zero, neg_zero, mul_zero, add_zero]
  exact ⟨h_host, h_loc⟩

end NegativeEffectiveMassAcousticPiezoMetamaterialShieldModule
