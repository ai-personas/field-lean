/-! ## Module 63: Shattering "No Fuel-Free Electricity in Complete Nighttime Darkness" via `8–13 μm` Atmospheric-Window Radiative Cold-Sky (`3 K`) Sub-Ambient Thermoelectric & Thermoradiative Power Engines (`Init`-Only, Zero `Classical.choice`) -/

section FuelFreeRadiativeColdSkyNighttimePowerEngineModule

variable {F : Type u} [OrderedField F]

/-! ### Section 63.1: `Init`-Only Ordered-Field Algebraic & Order Helpers (`m63_...`) -/

private theorem m63_ne_of_lt {a b : F} (h : a < b) : a ≠ b :=
  fun heq => ne_of_gt h heq.symm

private theorem m63_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem m63_mul_two (x : F) : x * (2 : F) = x + x := by
  rw [mul_comm, m63_two_mul]

private theorem m63_two_mul_two : (2 : F) * 2 = 4 := by
  rw [m63_two_mul 2]
  rfl

private theorem m63_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m63_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m63_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m63_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m63_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m63_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv b) c, ← mul_assoc]

private theorem m63_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply eq_of_mul_right_cancel (mul_ne_zero ha hb)
  rw [inv_mul_cancel (mul_ne_zero ha hb), mul_mul_mul_comm,
      inv_mul_cancel ha, inv_mul_cancel hb, mul_one]

private theorem m63_div_div_eq_div_mul (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, m63_inv_mul hb hc]

private theorem m63_mul_div_mul_comm (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm, m63_inv_mul hb hd]

private theorem m63_mul_div_mul_cancel_right (a b : F) {k : F} (hb : b ≠ 0) (hk : k ≠ 0) :
    (a * k) / (b * k) = a / b := by
  rw [← m63_mul_div_mul_comm a k hb hk, div_eq_mul_inv k k, mul_inv_cancel hk, mul_one]

private theorem m63_div_sub_div (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * (a / b - c / d)
    _ = (b * d) * (a / b) - (b * d) * (c / d) := mul_sub (b * d) (a / b) (c / d)
    _ = d * (b * (a / b)) - b * (d * (c / d)) := by
        rw [mul_comm b d, mul_assoc d b (a / b), mul_comm d b, mul_assoc b d (c / d)]
    _ = d * a - b * c := by
        rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]
    _ = a * d - c * b := by
        rw [mul_comm d a, mul_comm b c]

private theorem m63_div_add_div (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * (a / b + c / d)
    _ = (b * d) * (a / b) + (b * d) * (c / d) := mul_add (b * d) (a / b) (c / d)
    _ = d * (b * (a / b)) + b * (d * (c / d)) := by
        rw [mul_comm b d, mul_assoc d b (a / b), mul_comm d b, mul_assoc b d (c / d)]
    _ = d * a + b * c := by
        rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]
    _ = a * d + c * b := by
        rw [mul_comm d a, mul_comm b c]

private theorem m63_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m63_sq_div (a : F) {b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m63_mul_div_mul_comm a a hb hb

private theorem m63_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem m63_sq_sub_comm (a b : F) : sq (a - b) = sq (b - a) := by
  rw [← neg_sub b a, m63_sq_neg]

private theorem m63_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hpos : (0 : F) < sq x := sq_pos_of_ne_zero (m63_ne_of_lt hlt)
      rw [h] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hpos : (0 : F) < sq x := sq_pos_of_ne_zero (ne_of_gt hgt)
        rw [h] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
  · intro h
    unfold sq
    rw [h, mul_zero]

private theorem m63_diff_of_squares (x y : F) : sq x - sq y = (x - y) * (x + y) := by
  unfold sq
  calc x * x - y * y
    _ = (x * x - y * x) + (x * y - y * y) := by
        rw [mul_comm y x, sub_add_sub_cancel (x * x) (x * y) (y * y)]
    _ = (x - y) * x + (x - y) * y := by rw [sub_mul, sub_mul]
    _ = (x - y) * (x + y) := (mul_add (x - y) x y).symm

/-- Exact quartic Stefan-Boltzmann factorization:
    `T_plate^4 - T_sky^4 = (T_plate - T_sky) * ((T_plate + T_sky) * (T_plate^2 + T_sky^2))`. -/
theorem m63_diff_of_fourth_powers (a b : F) :
    sq (sq a) - sq (sq b) = (a - b) * ((a + b) * (sq a + sq b)) := by
  rw [m63_diff_of_squares (sq a) (sq b), m63_diff_of_squares a b, mul_assoc]

/-- Exact zero-calculus completion-of-the-square identity underlying BOTH electrical load
    matching (`R_load = R_int`) and thermal conductance matching (`K_teg = K_sky`):
    `(a + b)^2 - 4 * (a * b) = (a - b)^2`. -/
private theorem m63_completion_of_square_sum_diff (a b : F) :
    sq (a + b) - 4 * (a * b) = sq (a - b) := by
  have h_sub : (a + b) - (a - b) = 2 * b := by
    calc (a + b) - (a - b)
      _ = (a + b) + (b - a) := by rw [sub_eq_add_neg, neg_sub]
      _ = (a - a) + (b + b) := by
          rw [sub_eq_add_neg b a, add_comm b (-a), add_add_add_comm a b (-a) b,
              ← sub_eq_add_neg a a]
      _ = 2 * b := by rw [sub_self, zero_add, m63_two_mul]
  have h_add : (a + b) + (a - b) = 2 * a := by
    calc (a + b) + (a - b)
      _ = (a + a) + (b - b) := by
          rw [sub_eq_add_neg a b, add_add_add_comm a b a (-b), ← sub_eq_add_neg b b]
      _ = 2 * a := by rw [sub_self, add_zero, m63_two_mul]
  have h_diff : sq (a + b) - sq (a - b) = 4 * (a * b) := by
    calc sq (a + b) - sq (a - b)
      _ = ((a + b) - (a - b)) * ((a + b) + (a - b)) := m63_diff_of_squares (a + b) (a - b)
      _ = (2 * b) * (2 * a) := by rw [h_sub, h_add]
      _ = (2 * 2) * (a * b) := by rw [mul_mul_mul_comm 2 b 2 a, mul_comm b a]
      _ = 4 * (a * b) := by rw [m63_two_mul_two]
  calc sq (a + b) - 4 * (a * b)
    _ = sq (a + b) - (sq (a + b) - sq (a - b)) := by rw [h_diff]
    _ = sq (a - b) := by
        rw [sub_eq_add_neg (sq (a + b)) (sq (a + b) - sq (a - b)), neg_sub,
            add_comm (sq (a + b)) (sq (a - b) - sq (a + b)), sub_add_cancel]

theorem m63_mul_le_mul_of_nonneg_left {a b c : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

theorem m63_mul_le_mul_of_nonneg_right {a b c : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m63_mul_le_mul_of_nonneg_left hc hab

private theorem m63_div_lt_div_of_pos {a b c : F} (hc : (0 : F) < c) (hab : a < b) :
    a / c < b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hab (inv_pos hc)

theorem m63_strict_mono_lt_iff {f : F → F}
    (hmono : ∀ x y : F, x < y → f x < f y) (x y : F) :
    f x < f y ↔ x < y := by
  constructor
  · intro hf
    cases OrderedField.lt_trichotomy x y with
    | inl hlt => exact hlt
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq] at hf
        exact False.elim (OrderedField.lt_irrefl (f y) hf)
      | inr hgt =>
        exact False.elim (OrderedField.lt_irrefl (f x) (OrderedField.lt_trans hf (hmono y x hgt)))
  · exact hmono x y

/-! ### Section 63.2: Kelvin–Planck Single-Bath Darkness No-Go vs. `8–13 μm` Cold-Sky Escape -/

/-- **Theorem 63.1 (`invented_kelvin_planck_isothermal_darkness_zero_power_nogo`)**:
    **Kelvin–Planck Isothermal Single-Bath Darkness No-Go Theorem**.
    In complete nighttime darkness with **zero radiative cold-sky access**, any steady-state
    harvester coupled solely to ambient air at `T_amb > 0` and an isothermal local sink
    `T_sink = T_amb` obeying First-Law energy conservation (`Q_air_in = P_load + Q_sink_out`)
    and Clausius's Second Law (`0 ≤ Q_sink_out / T_sink - Q_air_in / T_amb`) satisfies:
    1. Exact entropy-power duality `ΔS_univ = -(P_load / T_amb)`,
    2. **Strict Kelvin–Planck no-go**: `P_load ≤ 0` (zero positive DC electrical output!),
    3. For any passive resistive load `P_load = R_load * I_load^2` with `R_load > 0`,
       both `P_load = 0` and `I_load = 0` vanish identically. -/
theorem invented_kelvin_planck_isothermal_darkness_zero_power_nogo
    {T_amb T_sink Q_air_in Q_sink_out P_load : F}
    (hT_amb : (0 : F) < T_amb)
    (h_isothermal : T_sink = T_amb)
    (h_first_law : Q_air_in = P_load + Q_sink_out)
    (h_clausius : (0 : F) ≤ Q_sink_out / T_sink - Q_air_in / T_amb) :
    let dS_univ := Q_sink_out / T_sink - Q_air_in / T_amb
    dS_univ = -(P_load / T_amb) ∧
    P_load ≤ 0 ∧
    (∀ R_load I_load : F, (0 : F) < R_load → P_load = R_load * sq I_load →
      P_load = 0 ∧ I_load = 0) := by
  have hT_ne : T_amb ≠ 0 := ne_of_gt hT_amb
  have h_sub : Q_sink_out - (P_load + Q_sink_out) = -P_load := by
    rw [add_comm P_load Q_sink_out, sub_eq_add_neg, neg_add, ← add_assoc,
        add_neg_cancel, zero_add]
  have h_dS : Q_sink_out / T_sink - Q_air_in / T_amb = -(P_load / T_amb) := by
    rw [h_isothermal, ← m63_sub_div, h_first_law, h_sub, m63_neg_div]
  have h_div_nonpos : P_load / T_amb ≤ 0 := by
    have hnn : (0 : F) ≤ -(P_load / T_amb) := by
      rw [← h_dS]
      exact h_clausius
    exact nonpos_of_neg_nonneg hnn
  have h_P_nonpos : P_load ≤ 0 := by
    have h1 : (P_load / T_amb) * T_amb ≤ (0 : F) * T_amb :=
      m63_mul_le_mul_of_nonneg_right (le_of_lt hT_amb) h_div_nonpos
    rw [div_mul_cancel P_load hT_ne, zero_mul] at h1
    exact h1
  refine ⟨h_dS, h_P_nonpos, ?_⟩
  intro R_load I_load hR hP_eq
  have h_P_nonneg : (0 : F) ≤ P_load := by
    rw [hP_eq]
    exact mul_nonneg (le_of_lt hR) (sq_nonneg I_load)
  have hP0 : P_load = 0 := hyst_le_antisymm h_P_nonpos h_P_nonneg
  have h_sq0 : sq I_load = 0 := by
    have hmul0 : R_load * sq I_load = R_load * 0 := by
      rw [← hP_eq, hP0, mul_zero]
    have hR_ne : R_load ≠ 0 := ne_of_gt hR
    calc sq I_load
      _ = (inv R_load * R_load) * sq I_load := by rw [inv_mul_cancel hR_ne, one_mul]
      _ = inv R_load * (R_load * sq I_load) := mul_assoc (inv R_load) R_load (sq I_load)
      _ = inv R_load * (R_load * 0) := by rw [hmul0]
      _ = 0 := by rw [mul_zero, mul_zero]
  exact ⟨hP0, m63_sq_eq_zero_iff.mp h_sq0⟩

/-- Exact nonlinear Stefan-Boltzmann radiative chord conductance across the `8–13 μm`
    atmospheric transparency window between emitter `T_plate` and outer-space cold sink `T_sky`:
    `K_sky_eff = (ε_win * σ_SB * A_emit) * ((T_plate + T_sky) * (T_plate^2 + T_sky^2))`. -/
def m63_radSkyEffConductance (eps_win sigma_SB A_emit T_plate T_sky : F) : F :=
  (eps_win * sigma_SB * A_emit) * ((T_plate + T_sky) * (sq T_plate + sq T_sky))

/-- Net upward thermal infrared radiative power emitted through the `8–13 μm` atmospheric window:
    `Q_rad_win = (ε_win * σ_SB * A_emit) * (T_plate^4 - T_sky^4)`. -/
def m63_radWindowNetFlux (eps_win sigma_SB A_emit T_plate T_sky : F) : F :=
  (eps_win * sigma_SB * A_emit) * (sq (sq T_plate) - sq (sq T_sky))

/-- **Theorem 63.2 (`invented_atmospheric_window_selective_ir_radiative_net_flux`)**:
    **`8–13 μm` Atmospheric-Window Quartic Stefan–Boltzmann Radiative Cold-Sky Escape**.
    Coupling a selective mid-infrared emitter (`ε_win > 0`, area `A_emit > 0`, Stefan–Boltzmann
    constant `σ_SB > 0`) through the transparent `8–13 μm` atmospheric window to `3 K` outer
    space (`0 < T_sky < T_plate`) breaks the single-bath hypothesis in complete darkness:
    1. Exact quartic conductance factorization `Q_rad_win = K_sky_eff * (T_plate - T_sky)` (zero
       linearization approximation!),
    2. Strictly positive effective radiative sky conductance `0 < K_sky_eff`,
    3. Strictly positive net upward infrared cooling flux `0 < Q_rad_win` in pitch darkness. -/
theorem invented_atmospheric_window_selective_ir_radiative_net_flux
    {eps_win sigma_SB A_emit T_plate T_sky : F}
    (heps : (0 : F) < eps_win) (hsigma : (0 : F) < sigma_SB) (hA : (0 : F) < A_emit)
    (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_plate) :
    m63_radWindowNetFlux eps_win sigma_SB A_emit T_plate T_sky =
      m63_radSkyEffConductance eps_win sigma_SB A_emit T_plate T_sky * (T_plate - T_sky) ∧
    (0 : F) < m63_radSkyEffConductance eps_win sigma_SB A_emit T_plate T_sky ∧
    (0 : F) < m63_radWindowNetFlux eps_win sigma_SB A_emit T_plate T_sky := by
  have hT_plate : (0 : F) < T_plate := OrderedField.lt_trans hT_sky hT_lt
  have h_pref : (0 : F) < eps_win * sigma_SB * A_emit :=
    OrderedField.mul_pos (OrderedField.mul_pos heps hsigma) hA
  have h_sum1 : (0 : F) < T_plate + T_sky := add_pos hT_plate hT_sky
  have h_sum2 : (0 : F) < sq T_plate + sq T_sky :=
    add_pos (sq_pos_of_ne_zero (ne_of_gt hT_plate)) (sq_pos_of_ne_zero (ne_of_gt hT_sky))
  have hK_pos : (0 : F) < m63_radSkyEffConductance eps_win sigma_SB A_emit T_plate T_sky := by
    unfold m63_radSkyEffConductance
    exact OrderedField.mul_pos h_pref (OrderedField.mul_pos h_sum1 h_sum2)
  have h_fact :
      m63_radWindowNetFlux eps_win sigma_SB A_emit T_plate T_sky =
        m63_radSkyEffConductance eps_win sigma_SB A_emit T_plate T_sky * (T_plate - T_sky) := by
    unfold m63_radWindowNetFlux m63_radSkyEffConductance
    rw [m63_diff_of_fourth_powers T_plate T_sky,
        mul_comm (T_plate - T_sky) ((T_plate + T_sky) * (sq T_plate + sq T_sky)),
        ← mul_assoc (eps_win * sigma_SB * A_emit)]
  have hQ_pos : (0 : F) < m63_radWindowNetFlux eps_win sigma_SB A_emit T_plate T_sky := by
    rw [h_fact]
    exact OrderedField.mul_pos hK_pos (sub_pos_of_lt hT_lt)
  exact ⟨h_fact, hK_pos, hQ_pos⟩

/-! ### Section 63.3: Passive Sub-Ambient Cold-Plate Equilibrium & Convection Wind-Shield Gain -/

/-- Steady-state cold-plate equilibrium temperature between ambient air (`K_air` at `T_amb`)
    and radiative cold sky (`K_sky` at `T_sky`):
    `T_plate = (K_air * T_amb + K_sky * T_sky) / (K_air + K_sky)`. -/
def m63_coldPlateEquilibriumTemp (K_air K_sky T_amb T_sky : F) : F :=
  (K_air * T_amb + K_sky * T_sky) / (K_air + K_sky)

/-- **Theorem 63.3 (`invented_cold_sky_passive_subambient_cooling_equilibrium`)**:
    **Passive Sub-Ambient Cold-Plate Equilibrium in Pitch Darkness**.
    Coupling warm night air (`T_amb`) via convection conductance `K_air > 0` to a selective IR
    emitter coupled (`K_sky > 0`) to `0 < T_sky < T_amb` passively cools the emitter strictly
    below ambient air temperature (`T_sky < T_plate < T_amb`) with zero fuel and zero input work:
    1. Exact steady-state dark heat balance `K_air * (T_amb - T_plate) = K_sky * (T_plate - T_sky)`,
    2. Exact sub-ambient temperature drop `T_amb - T_plate = (K_sky / (K_air + K_sky)) * (T_amb - T_sky)`,
    3. Exact elevation above cold sky `T_plate - T_sky = (K_air / (K_air + K_sky)) * (T_amb - T_sky)`,
    4. Strict sub-ambient sandwiching `T_sky < T_plate ∧ T_plate < T_amb` and `0 < T_amb - T_plate`. -/
theorem invented_cold_sky_passive_subambient_cooling_equilibrium
    {K_air K_sky T_amb T_sky : F}
    (hK_air : (0 : F) < K_air) (hK_sky : (0 : F) < K_sky)
    (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_amb) :
    let T_plate := m63_coldPlateEquilibriumTemp K_air K_sky T_amb T_sky
    K_air * (T_amb - T_plate) = K_sky * (T_plate - T_sky) ∧
    T_amb - T_plate = (K_sky / (K_air + K_sky)) * (T_amb - T_sky) ∧
    T_plate - T_sky = (K_air / (K_air + K_sky)) * (T_amb - T_sky) ∧
    T_sky < T_plate ∧
    T_plate < T_amb ∧
    (0 : F) < T_amb - T_plate ∧
    (0 : F) < T_plate := by
  have hK_sum_pos : (0 : F) < K_air + K_sky := add_pos hK_air hK_sky
  have hK_sum_ne : K_air + K_sky ≠ 0 := ne_of_gt hK_sum_pos
  have h_drop :
      T_amb - m63_coldPlateEquilibriumTemp K_air K_sky T_amb T_sky =
        (K_sky / (K_air + K_sky)) * (T_amb - T_sky) := by
    unfold m63_coldPlateEquilibriumTemp
    rw [m63_div_mul_eq_mul_div]
    apply (eq_div_iff_mul_eq hK_sum_ne).mpr
    calc (K_air + K_sky) * (T_amb - (K_air * T_amb + K_sky * T_sky) / (K_air + K_sky))
      _ = (K_air + K_sky) * T_amb -
            (K_air + K_sky) * ((K_air * T_amb + K_sky * T_sky) / (K_air + K_sky)) :=
          mul_sub (K_air + K_sky) T_amb _
      _ = (K_air * T_amb + K_sky * T_amb) - (K_air * T_amb + K_sky * T_sky) := by
          rw [add_mul K_air K_sky T_amb, mul_div_cancel_left _ hK_sum_ne]
      _ = (K_air * T_amb - K_air * T_amb) + (K_sky * T_amb - K_sky * T_sky) := by
          rw [← sub_add_sub_comm]
      _ = K_sky * (T_amb - T_sky) := by
          rw [sub_self, zero_add, ← mul_sub]
  have h_elev :
      m63_coldPlateEquilibriumTemp K_air K_sky T_amb T_sky - T_sky =
        (K_air / (K_air + K_sky)) * (T_amb - T_sky) := by
    unfold m63_coldPlateEquilibriumTemp
    rw [m63_div_mul_eq_mul_div]
    apply (eq_div_iff_mul_eq hK_sum_ne).mpr
    calc (K_air + K_sky) * ((K_air * T_amb + K_sky * T_sky) / (K_air + K_sky) - T_sky)
      _ = (K_air + K_sky) * ((K_air * T_amb + K_sky * T_sky) / (K_air + K_sky)) -
            (K_air + K_sky) * T_sky :=
          mul_sub (K_air + K_sky) _ T_sky
      _ = (K_air * T_amb + K_sky * T_sky) - (K_air * T_sky + K_sky * T_sky) := by
          rw [mul_div_cancel_left _ hK_sum_ne, add_mul K_air K_sky T_sky]
      _ = (K_air * T_amb - K_air * T_sky) + (K_sky * T_sky - K_sky * T_sky) := by
          rw [← sub_add_sub_comm]
      _ = K_air * (T_amb - T_sky) := by
          rw [sub_self, add_zero, ← mul_sub]
  have h_bal :
      K_air * (T_amb - m63_coldPlateEquilibriumTemp K_air K_sky T_amb T_sky) =
        K_sky * (m63_coldPlateEquilibriumTemp K_air K_sky T_amb T_sky - T_sky) := by
    rw [h_drop, h_elev, ← mul_assoc, ← mul_assoc]
    have hk : K_air * (K_sky / (K_air + K_sky)) = K_sky * (K_air / (K_air + K_sky)) := by
      rw [m63_mul_div_assoc, m63_mul_div_assoc, mul_comm K_air K_sky]
    rw [hk]
  have h_dT_pos : (0 : F) < T_amb - T_sky := sub_pos_of_lt hT_lt
  have h_drop_pos : (0 : F) < T_amb - m63_coldPlateEquilibriumTemp K_air K_sky T_amb T_sky := by
    rw [h_drop]
    exact OrderedField.mul_pos (div_pos hK_sky hK_sum_pos) h_dT_pos
  have h_elev_pos : (0 : F) < m63_coldPlateEquilibriumTemp K_air K_sky T_amb T_sky - T_sky := by
    rw [h_elev]
    exact OrderedField.mul_pos (div_pos hK_air hK_sum_pos) h_dT_pos
  exact ⟨h_bal, h_drop, h_elev, lt_of_sub_pos h_elev_pos, lt_of_sub_pos h_drop_pos, h_drop_pos,
    OrderedField.lt_trans hT_sky (lt_of_sub_pos h_elev_pos)⟩

/-- **Theorem 63.4 (`invented_vacuum_wind_shield_parasitic_suppression_gain`)**:
    **IR-Transparent Convection Wind-Shield Sub-Ambient Depression Amplification**.
    Suppressing parasitic air convection from `K_air_bare` down to `K_air_shield`
    (`0 < K_air_shield < K_air_bare`) via an `8–13 μm` IR-transparent polyethylene/vacuum shield
    at fixed sky conductance `K_sky > 0` and `T_sky < T_amb` deepens the sub-ambient drop by the
    exact positive amount
    `(T_amb - T_plate_shield) - (T_amb - T_plate_bare) = ((K_sky * (K_air_bare - K_air_shield)) / ((K_air_shield + K_sky) * (K_air_bare + K_sky))) * (T_amb - T_sky) > 0`,
    driving `T_plate_shield < T_plate_bare`. -/
theorem invented_vacuum_wind_shield_parasitic_suppression_gain
    {K_air_shield K_air_bare K_sky T_amb T_sky : F}
    (hK_sh : (0 : F) < K_air_shield) (hK_lt : K_air_shield < K_air_bare)
    (hK_sky : (0 : F) < K_sky) (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_amb) :
    let T_plate_shield := m63_coldPlateEquilibriumTemp K_air_shield K_sky T_amb T_sky
    let T_plate_bare := m63_coldPlateEquilibriumTemp K_air_bare K_sky T_amb T_sky
    (T_amb - T_plate_shield) - (T_amb - T_plate_bare) =
      ((K_sky * (K_air_bare - K_air_shield)) /
        ((K_air_shield + K_sky) * (K_air_bare + K_sky))) * (T_amb - T_sky) ∧
    T_plate_shield < T_plate_bare ∧
    T_amb - T_plate_bare < T_amb - T_plate_shield := by
  have hK_bare : (0 : F) < K_air_bare := OrderedField.lt_trans hK_sh hK_lt
  have eq_sh := (invented_cold_sky_passive_subambient_cooling_equilibrium
    hK_sh hK_sky hT_sky hT_lt).2.1
  have eq_bare := (invented_cold_sky_passive_subambient_cooling_equilibrium
    hK_bare hK_sky hT_sky hT_lt).2.1
  have hD_sh : (0 : F) < K_air_shield + K_sky := add_pos hK_sh hK_sky
  have hD_bare : (0 : F) < K_air_bare + K_sky := add_pos hK_bare hK_sky
  have h_frac :
      K_sky / (K_air_shield + K_sky) - K_sky / (K_air_bare + K_sky) =
        (K_sky * (K_air_bare - K_air_shield)) /
          ((K_air_shield + K_sky) * (K_air_bare + K_sky)) := by
    rw [m63_div_sub_div K_sky K_sky (ne_of_gt hD_sh) (ne_of_gt hD_bare)]
    have h_num :
        K_sky * (K_air_bare + K_sky) - K_sky * (K_air_shield + K_sky) =
          K_sky * (K_air_bare - K_air_shield) := by
      rw [← mul_sub, sub_eq_add_neg (K_air_bare + K_sky) _, neg_add,
          add_add_add_comm K_air_bare K_sky (-K_air_shield) (-K_sky),
          add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [h_num]
  have h_diff :
      (T_amb - m63_coldPlateEquilibriumTemp K_air_shield K_sky T_amb T_sky) -
        (T_amb - m63_coldPlateEquilibriumTemp K_air_bare K_sky T_amb T_sky) =
      ((K_sky * (K_air_bare - K_air_shield)) /
        ((K_air_shield + K_sky) * (K_air_bare + K_sky))) * (T_amb - T_sky) := by
    rw [eq_sh, eq_bare, ← sub_mul, h_frac]
  have h_gain_pos :
      (0 : F) <
        (T_amb - m63_coldPlateEquilibriumTemp K_air_shield K_sky T_amb T_sky) -
          (T_amb - m63_coldPlateEquilibriumTemp K_air_bare K_sky T_amb T_sky) := by
    rw [h_diff]
    exact OrderedField.mul_pos
      (div_pos (OrderedField.mul_pos hK_sky (sub_pos_of_lt hK_lt))
               (OrderedField.mul_pos hD_sh hD_bare))
      (sub_pos_of_lt hT_lt)
  have h_plate_diff :
      (T_amb - m63_coldPlateEquilibriumTemp K_air_shield K_sky T_amb T_sky) -
        (T_amb - m63_coldPlateEquilibriumTemp K_air_bare K_sky T_amb T_sky) =
      m63_coldPlateEquilibriumTemp K_air_bare K_sky T_amb T_sky -
        m63_coldPlateEquilibriumTemp K_air_shield K_sky T_amb T_sky := by
    rw [sub_eq_add_neg (T_amb - _) _, neg_sub, add_comm, sub_add_sub_cancel]
  have h_plate_lt :
      m63_coldPlateEquilibriumTemp K_air_shield K_sky T_amb T_sky <
        m63_coldPlateEquilibriumTemp K_air_bare K_sky T_amb T_sky := by
    apply lt_of_sub_pos
    rw [← h_plate_diff]
    exact h_gain_pos
  exact ⟨h_diff, h_plate_lt, lt_of_sub_pos h_gain_pos⟩

/-! ### Section 63.4: Continuous Nighttime DC Power & Dual Thermal-Electrical Impedance Matching -/

/-- **Theorem 63.5 (`invented_cold_sky_nighttime_optimal_power_and_load_matching`)**:
    **Continuous Nighttime DC Power Harvesting & Dual Thermal-Electrical Impedance Matching**.
    Coupling a Seebeck thermoelectric generator (`alpha_S ≠ 0`, internal resistance `R_int > 0`,
    internal thermal conductance `K_teg > 0`) between ambient air (`T_amb`) and the radiative
    cold-sky plate (`K_sky > 0` to `T_sky < T_amb`) driving electrical load `R_load > 0`:
    1. **Exact Nighttime Open-Circuit Voltage**:
       `V_oc_dark = alpha_S * ((K_sky / (K_teg + K_sky)) * (T_amb - T_sky)) ≠ 0`,
    2. **Zero-Calculus Electrical Completion of the Square**:
       `P_elec_max - P_load = (sq V_oc_dark * sq (R_load - R_int)) / ((4 * R_int) * sq (R_int + R_load))`,
       proving `0 < P_load ≤ P_elec_max = sq V_oc_dark / (4 * R_int)` with equality **iff `R_load = R_int`**,
    3. **Zero-Calculus Thermal Impedance Matching (`K_teg = K_sky`)**:
       The thermal gradient-flux product `G_flux = K_teg * sq (T_amb - T_cold)` satisfies
       `G_flux_max - G_flux = (K_sky * sq (T_amb - T_sky) * sq (K_teg - K_sky)) / (4 * sq (K_teg + K_sky))`
       where `G_flux_max = (K_sky * sq (T_amb - T_sky)) / 4`, proving `G_flux ≤ G_flux_max` with
       unique maximum **iff `K_teg = K_sky`**,
    4. **Global Dual-Matched Nighttime Power Ceiling (`Z * K_sky * ΔT_sky^2 / 16`)**:
       For fixed TEG material invariant `R_K_prod = R_int * K_teg`, harvested power satisfies
       `P_load ≤ P_dark_global_max = (sq alpha_S * G_flux_max) / (4 * (R_int * K_teg))` with
       equality **iff `R_load = R_int ∧ K_teg = K_sky`**. -/
theorem invented_cold_sky_nighttime_optimal_power_and_load_matching
    {alpha_S R_int R_load K_teg K_sky T_amb T_sky : F}
    (h_alpha : alpha_S ≠ 0)
    (hR_int : (0 : F) < R_int) (hR_load : (0 : F) < R_load)
    (hK_teg : (0 : F) < K_teg) (hK_sky : (0 : F) < K_sky)
    (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_amb) :
    let T_cold := m63_coldPlateEquilibriumTemp K_teg K_sky T_amb T_sky
    let V_oc_dark := alpha_S * (T_amb - T_cold)
    let P_load := R_load * sq (V_oc_dark / (R_int + R_load))
    let P_elec_max := sq V_oc_dark / (4 * R_int)
    let G_flux := K_teg * sq (T_amb - T_cold)
    let G_flux_max := (K_sky * sq (T_amb - T_sky)) / 4
    let P_dark_global_max := (sq alpha_S * G_flux_max) / (4 * (R_int * K_teg))
    (V_oc_dark = alpha_S * ((K_sky / (K_teg + K_sky)) * (T_amb - T_sky)) ∧ V_oc_dark ≠ 0) ∧
    (P_elec_max - P_load =
      (sq V_oc_dark * sq (R_load - R_int)) / ((4 * R_int) * sq (R_int + R_load))) ∧
    ((0 : F) < P_load ∧ P_load ≤ P_elec_max ∧ (P_load = P_elec_max ↔ R_load = R_int)) ∧
    (G_flux_max - G_flux =
      (K_sky * sq (T_amb - T_sky) * sq (K_teg - K_sky)) / (4 * sq (K_teg + K_sky))) ∧
    (G_flux ≤ G_flux_max ∧ (G_flux = G_flux_max ↔ K_teg = K_sky) ∧
      P_load ≤ P_dark_global_max ∧
      (P_load = P_dark_global_max ↔ (R_load = R_int ∧ K_teg = K_sky))) := by
  have eq_cold := invented_cold_sky_passive_subambient_cooling_equilibrium
    hK_teg hK_sky hT_sky hT_lt
  have h_drop :
      T_amb - m63_coldPlateEquilibriumTemp K_teg K_sky T_amb T_sky =
        (K_sky / (K_teg + K_sky)) * (T_amb - T_sky) := eq_cold.2.1
  have h_drop_pos :
      (0 : F) < T_amb - m63_coldPlateEquilibriumTemp K_teg K_sky T_amb T_sky :=
    eq_cold.2.2.2.2.2.1
  let T_cold := m63_coldPlateEquilibriumTemp K_teg K_sky T_amb T_sky
  let V_oc_dark := alpha_S * (T_amb - T_cold)
  have hV_eq : V_oc_dark = alpha_S * ((K_sky / (K_teg + K_sky)) * (T_amb - T_sky)) := by
    show alpha_S * (T_amb - T_cold) = _
    rw [h_drop]
  have hV_ne : V_oc_dark ≠ 0 := mul_ne_zero h_alpha (ne_of_gt h_drop_pos)
  have hSqV_pos : (0 : F) < sq V_oc_dark := sq_pos_of_ne_zero hV_ne
  have hR_sum_pos : (0 : F) < R_int + R_load := add_pos hR_int hR_load
  have hR_sum_ne : R_int + R_load ≠ 0 := ne_of_gt hR_sum_pos
  have h4R_pos : (0 : F) < 4 * R_int := OrderedField.mul_pos four_pos hR_int
  have h4R_ne : 4 * R_int ≠ 0 := ne_of_gt h4R_pos
  have hSqR_pos : (0 : F) < sq (R_int + R_load) := sq_pos_of_ne_zero hR_sum_ne
  have hSqR_ne : sq (R_int + R_load) ≠ 0 := ne_of_gt hSqR_pos
  -- Electrical power rewrite and completion of square
  have hP_rewrite :
      R_load * sq (V_oc_dark / (R_int + R_load)) =
        (R_load * sq V_oc_dark) / sq (R_int + R_load) := by
    rw [m63_sq_div V_oc_dark hR_sum_ne, m63_mul_div_assoc]
  have h_elec_sq :
      sq V_oc_dark / (4 * R_int) - R_load * sq (V_oc_dark / (R_int + R_load)) =
        (sq V_oc_dark * sq (R_load - R_int)) / ((4 * R_int) * sq (R_int + R_load)) := by
    rw [hP_rewrite, m63_div_sub_div (sq V_oc_dark) (R_load * sq V_oc_dark) h4R_ne hSqR_ne]
    have h_num :
        sq V_oc_dark * sq (R_int + R_load) - (R_load * sq V_oc_dark) * (4 * R_int) =
          sq V_oc_dark * sq (R_load - R_int) := by
      calc sq V_oc_dark * sq (R_int + R_load) - (R_load * sq V_oc_dark) * (4 * R_int)
        _ = sq V_oc_dark * sq (R_int + R_load) - sq V_oc_dark * (4 * (R_load * R_int)) := by
            rw [mul_comm R_load (sq V_oc_dark), mul_assoc (sq V_oc_dark) R_load (4 * R_int),
                ← mul_assoc R_load 4 R_int, mul_comm R_load 4, mul_assoc 4 R_load R_int]
        _ = sq V_oc_dark * (sq (R_load + R_int) - 4 * (R_load * R_int)) := by
            rw [add_comm R_int R_load, ← mul_sub]
        _ = sq V_oc_dark * sq (R_load - R_int) := by
            rw [m63_completion_of_square_sum_diff R_load R_int]
    rw [h_num]
  have hP_pos : (0 : F) < R_load * sq (V_oc_dark / (R_int + R_load)) := by
    rw [hP_rewrite]
    exact div_pos (OrderedField.mul_pos hR_load hSqV_pos) hSqR_pos
  have h_elec_den_pos : (0 : F) < (4 * R_int) * sq (R_int + R_load) :=
    OrderedField.mul_pos h4R_pos hSqR_pos
  have hP_le :
      R_load * sq (V_oc_dark / (R_int + R_load)) ≤ sq V_oc_dark / (4 * R_int) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_elec_sq]
    exact m63_div_nonneg (mul_nonneg (le_of_lt hSqV_pos) (sq_nonneg _)) h_elec_den_pos
  have hP_eq_iff :
      R_load * sq (V_oc_dark / (R_int + R_load)) = sq V_oc_dark / (4 * R_int) ↔
        R_load = R_int := by
    constructor
    · intro heq
      have hdiff0 : sq V_oc_dark / (4 * R_int) - R_load * sq (V_oc_dark / (R_int + R_load)) = 0 := by
        rw [heq, sub_self]
      rw [h_elec_sq] at hdiff0
      have hnum0 : sq V_oc_dark * sq (R_load - R_int) = 0 := by
        calc sq V_oc_dark * sq (R_load - R_int)
          _ = ((4 * R_int) * sq (R_int + R_load)) *
                ((sq V_oc_dark * sq (R_load - R_int)) / ((4 * R_int) * sq (R_int + R_load))) :=
              (mul_div_cancel_left _ (ne_of_gt h_elec_den_pos)).symm
          _ = 0 := by rw [hdiff0, mul_zero]
      have hsq0 : sq (R_load - R_int) = 0 := by
        calc sq (R_load - R_int)
          _ = (inv (sq V_oc_dark) * sq V_oc_dark) * sq (R_load - R_int) := by
              rw [inv_mul_cancel (ne_of_gt hSqV_pos), one_mul]
          _ = inv (sq V_oc_dark) * (sq V_oc_dark * sq (R_load - R_int)) :=
              mul_assoc _ _ _
          _ = 0 := by rw [hnum0, mul_zero]
      exact sub_eq_zero_iff.mp (m63_sq_eq_zero_iff.mp hsq0)
    · intro hR_eq
      have hdiff0 : sq V_oc_dark / (4 * R_int) - R_load * sq (V_oc_dark / (R_int + R_load)) = 0 := by
        rw [h_elec_sq, hR_eq, sub_self, m63_sq_eq_zero_iff.mpr rfl, mul_zero,
            div_eq_mul_inv, zero_mul]
      exact (sub_eq_zero_iff.mp hdiff0).symm
  -- Thermal conductance completion of square
  have hK_sum_pos : (0 : F) < K_teg + K_sky := add_pos hK_teg hK_sky
  have hK_sum_ne : K_teg + K_sky ≠ 0 := ne_of_gt hK_sum_pos
  have hSqK_pos : (0 : F) < sq (K_teg + K_sky) := sq_pos_of_ne_zero hK_sum_ne
  have hSqK_ne : sq (K_teg + K_sky) ≠ 0 := ne_of_gt hSqK_pos
  have h_dT_sky_pos : (0 : F) < T_amb - T_sky := sub_pos_of_lt hT_lt
  have hSqDT_pos : (0 : F) < sq (T_amb - T_sky) := sq_pos_of_ne_zero (ne_of_gt h_dT_sky_pos)
  have hG_rewrite :
      K_teg * sq (T_amb - T_cold) =
        (K_teg * (sq K_sky * sq (T_amb - T_sky))) / sq (K_teg + K_sky) := by
    show K_teg * sq (T_amb - m63_coldPlateEquilibriumTemp K_teg K_sky T_amb T_sky) = _
    rw [h_drop, m63_sq_mul, m63_sq_div K_sky hK_sum_ne,
        m63_div_mul_eq_mul_div, m63_mul_div_assoc]
  have h_therm_sq :
      (K_sky * sq (T_amb - T_sky)) / 4 - K_teg * sq (T_amb - T_cold) =
        (K_sky * sq (T_amb - T_sky) * sq (K_teg - K_sky)) / (4 * sq (K_teg + K_sky)) := by
    rw [hG_rewrite,
        m63_div_sub_div (K_sky * sq (T_amb - T_sky))
          (K_teg * (sq K_sky * sq (T_amb - T_sky))) four_ne_zero hSqK_ne]
    have h_t2 :
        (K_teg * (sq K_sky * sq (T_amb - T_sky))) * 4 =
          (K_sky * sq (T_amb - T_sky)) * (4 * (K_teg * K_sky)) := by
      let X := sq (T_amb - T_sky)
      show (K_teg * ((K_sky * K_sky) * X)) * 4 = (K_sky * X) * (4 * (K_teg * K_sky))
      rw [mul_assoc K_sky K_sky X, ← mul_assoc K_teg K_sky (K_sky * X),
          mul_comm (K_teg * K_sky) (K_sky * X),
          mul_assoc (K_sky * X) (K_teg * K_sky) 4, mul_comm (K_teg * K_sky) 4]
    rw [h_t2, ← mul_sub (K_sky * sq (T_amb - T_sky)),
        m63_completion_of_square_sum_diff K_teg K_sky]
  have h4SqK_pos : (0 : F) < 4 * sq (K_teg + K_sky) := OrderedField.mul_pos four_pos hSqK_pos
  have hKSqDT_pos : (0 : F) < K_sky * sq (T_amb - T_sky) :=
    OrderedField.mul_pos hK_sky hSqDT_pos
  have hG_le : K_teg * sq (T_amb - T_cold) ≤ (K_sky * sq (T_amb - T_sky)) / 4 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_therm_sq]
    exact m63_div_nonneg (mul_nonneg (le_of_lt hKSqDT_pos) (sq_nonneg _)) h4SqK_pos
  have hG_eq_iff :
      K_teg * sq (T_amb - T_cold) = (K_sky * sq (T_amb - T_sky)) / 4 ↔ K_teg = K_sky := by
    constructor
    · intro heq
      have hdiff0 : (K_sky * sq (T_amb - T_sky)) / 4 - K_teg * sq (T_amb - T_cold) = 0 := by
        rw [heq, sub_self]
      rw [h_therm_sq] at hdiff0
      have hnum0 : (K_sky * sq (T_amb - T_sky)) * sq (K_teg - K_sky) = 0 := by
        calc (K_sky * sq (T_amb - T_sky)) * sq (K_teg - K_sky)
          _ = (4 * sq (K_teg + K_sky)) *
                (((K_sky * sq (T_amb - T_sky)) * sq (K_teg - K_sky)) /
                  (4 * sq (K_teg + K_sky))) :=
              (mul_div_cancel_left _ (ne_of_gt h4SqK_pos)).symm
          _ = 0 := by rw [hdiff0, mul_zero]
      have hsq0 : sq (K_teg - K_sky) = 0 := by
        calc sq (K_teg - K_sky)
          _ = (inv (K_sky * sq (T_amb - T_sky)) * (K_sky * sq (T_amb - T_sky))) *
                sq (K_teg - K_sky) := by
              rw [inv_mul_cancel (ne_of_gt hKSqDT_pos), one_mul]
          _ = inv (K_sky * sq (T_amb - T_sky)) *
                ((K_sky * sq (T_amb - T_sky)) * sq (K_teg - K_sky)) := mul_assoc _ _ _
          _ = 0 := by rw [hnum0, mul_zero]
      exact sub_eq_zero_iff.mp (m63_sq_eq_zero_iff.mp hsq0)
    · intro hK_eq
      have hdiff0 : (K_sky * sq (T_amb - T_sky)) / 4 - K_teg * sq (T_amb - T_cold) = 0 := by
        rw [h_therm_sq, hK_eq, sub_self, m63_sq_eq_zero_iff.mpr rfl, mul_zero,
            div_eq_mul_inv, zero_mul]
      exact (sub_eq_zero_iff.mp hdiff0).symm
  -- Link P_elec_max to G_flux via R_K_prod = R_int * K_teg
  have h4RK_pos : (0 : F) < 4 * (R_int * K_teg) :=
    OrderedField.mul_pos four_pos (OrderedField.mul_pos hR_int hK_teg)
  have hPmax_as_G :
      sq V_oc_dark / (4 * R_int) =
        (sq alpha_S * (K_teg * sq (T_amb - T_cold))) / (4 * (R_int * K_teg)) := by
    have h_num : sq alpha_S * (K_teg * sq (T_amb - T_cold)) = sq V_oc_dark * K_teg := by
      show sq alpha_S * (K_teg * sq (T_amb - T_cold)) = sq (alpha_S * (T_amb - T_cold)) * K_teg
      rw [m63_sq_mul, mul_comm K_teg (sq (T_amb - T_cold)), mul_assoc]
    have h_den : 4 * (R_int * K_teg) = (4 * R_int) * K_teg :=
      (mul_assoc 4 R_int K_teg).symm
    rw [h_num, h_den, m63_mul_div_mul_cancel_right _ _ h4R_ne (ne_of_gt hK_teg)]
  have hSqA_pos : (0 : F) < sq alpha_S := sq_pos_of_ne_zero h_alpha
  have hPmax_le_global :
      sq V_oc_dark / (4 * R_int) ≤
        (sq alpha_S * ((K_sky * sq (T_amb - T_sky)) / 4)) / (4 * (R_int * K_teg)) := by
    rw [hPmax_as_G, div_eq_mul_inv, div_eq_mul_inv]
    exact m63_mul_le_mul_of_nonneg_right
      (le_of_lt (inv_pos h4RK_pos))
      (m63_mul_le_mul_of_nonneg_left (le_of_lt hSqA_pos) hG_le)
  have hP_le_global :
      R_load * sq (V_oc_dark / (R_int + R_load)) ≤
        (sq alpha_S * ((K_sky * sq (T_amb - T_sky)) / 4)) / (4 * (R_int * K_teg)) :=
    hyst_le_trans hP_le hPmax_le_global
  have hPmax_eq_global_iff :
      sq V_oc_dark / (4 * R_int) =
        (sq alpha_S * ((K_sky * sq (T_amb - T_sky)) / 4)) / (4 * (R_int * K_teg)) ↔
      K_teg = K_sky := by
    rw [hPmax_as_G]
    constructor
    · intro heq
      apply hG_eq_iff.mp
      have h1 :
          sq alpha_S * (K_teg * sq (T_amb - T_cold)) =
            sq alpha_S * ((K_sky * sq (T_amb - T_sky)) / 4) := by
        calc sq alpha_S * (K_teg * sq (T_amb - T_cold))
          _ = ((sq alpha_S * (K_teg * sq (T_amb - T_cold))) / (4 * (R_int * K_teg))) *
                (4 * (R_int * K_teg)) :=
              (div_mul_cancel _ (ne_of_gt h4RK_pos)).symm
          _ = (sq alpha_S * ((K_sky * sq (T_amb - T_sky)) / 4)) := by
              rw [heq, div_mul_cancel _ (ne_of_gt h4RK_pos)]
      calc K_teg * sq (T_amb - T_cold)
        _ = (inv (sq alpha_S) * sq alpha_S) * (K_teg * sq (T_amb - T_cold)) := by
            rw [inv_mul_cancel (ne_of_gt hSqA_pos), one_mul]
        _ = inv (sq alpha_S) * (sq alpha_S * (K_teg * sq (T_amb - T_cold))) := mul_assoc _ _ _
        _ = inv (sq alpha_S) * (sq alpha_S * ((K_sky * sq (T_amb - T_sky)) / 4)) := by rw [h1]
        _ = (K_sky * sq (T_amb - T_sky)) / 4 := by
            rw [← mul_assoc, inv_mul_cancel (ne_of_gt hSqA_pos), one_mul]
    · intro hK_eq
      rw [hG_eq_iff.mpr hK_eq]
  have h_global_iff :
      R_load * sq (V_oc_dark / (R_int + R_load)) =
        (sq alpha_S * ((K_sky * sq (T_amb - T_sky)) / 4)) / (4 * (R_int * K_teg)) ↔
      (R_load = R_int ∧ K_teg = K_sky) := by
    constructor
    · intro heq
      have h_ge :
          (sq alpha_S * ((K_sky * sq (T_amb - T_sky)) / 4)) / (4 * (R_int * K_teg)) ≤
            sq V_oc_dark / (4 * R_int) := by
        rw [← heq]
        exact hP_le
      have h_pmax_eq :
          sq V_oc_dark / (4 * R_int) =
            (sq alpha_S * ((K_sky * sq (T_amb - T_sky)) / 4)) / (4 * (R_int * K_teg)) :=
        hyst_le_antisymm hPmax_le_global h_ge
      have hK_eq : K_teg = K_sky := hPmax_eq_global_iff.mp h_pmax_eq
      have hR_eq : R_load = R_int := hP_eq_iff.mp (heq.trans h_pmax_eq.symm)
      exact ⟨hR_eq, hK_eq⟩
    · intro hboth
      exact (hP_eq_iff.mpr hboth.1).trans (hPmax_eq_global_iff.mpr hboth.2)
  exact ⟨⟨hV_eq, hV_ne⟩, h_elec_sq, ⟨hP_pos, hP_le, hP_eq_iff⟩,
         h_therm_sq, ⟨hG_le, hG_eq_iff, hP_le_global, h_global_iff⟩⟩

/-- **Theorem 63.6 (`invented_finite_fin_parasitic_bypass_effective_thevenin_conductance`)**:
    **2-Node Finite Ambient Fin (`K_fin`) + Parasitic Convective Bypass (`K_par`) Exact Thermal
    Thévenin Reduction**.
    In practical nighttime hardware with finite ambient air-fin conductance `K_fin > 0`, TEG
    conductance `K_teg > 0`, parasitic air-to-plate convective leak `K_par ≥ 0`, and radiative
    sky conductance `K_sky > 0` (`T_sky < T_amb`):
    1. Exact 2-node thermal balances hold at both hot junction `T_h` and cold emitter `T_c`,
    2. Exact internal TEG junction drop
       `T_h - T_c = ((K_fin * K_sky) / (K_fin * (K_teg + K_par + K_sky) + K_teg * (K_par + K_sky))) * (T_amb - T_sky)`,
    3. Strict 4-level temperature ordering `T_sky < T_c ∧ T_c < T_h ∧ T_h < T_amb` and strictly
       positive harvested nighttime matched DC power `0 < sq (alpha_S * (T_h - T_c)) / (4 * R_int)`. -/
theorem invented_finite_fin_parasitic_bypass_effective_thevenin_conductance
    {alpha_S R_int K_fin K_teg K_par K_sky T_amb T_sky : F}
    (h_alpha : alpha_S ≠ 0) (hR_int : (0 : F) < R_int)
    (hK_fin : (0 : F) < K_fin) (hK_teg : (0 : F) < K_teg)
    (hK_par : (0 : F) ≤ K_par) (hK_sky : (0 : F) < K_sky)
    (hT_lt : T_sky < T_amb) :
    let D := K_fin * (K_teg + K_par + K_sky) + K_teg * (K_par + K_sky)
    let T_h := T_amb - ((K_teg * K_sky) / D) * (T_amb - T_sky)
    let T_c := T_amb - (((K_fin + K_teg) * K_sky) / D) * (T_amb - T_sky)
    let P_matched := sq (alpha_S * (T_h - T_c)) / (4 * R_int)
    K_fin * (T_amb - T_h) = K_teg * (T_h - T_c) ∧
    K_teg * (T_h - T_c) + K_par * (T_amb - T_c) = K_sky * (T_c - T_sky) ∧
    T_h - T_c = ((K_fin * K_sky) / D) * (T_amb - T_sky) ∧
    T_sky < T_c ∧ T_c < T_h ∧ T_h < T_amb ∧
    (0 : F) < P_matched := by
  let D := K_fin * (K_teg + K_par + K_sky) + K_teg * (K_par + K_sky)
  have h_ps_pos : (0 : F) < K_par + K_sky := add_pos_of_nonneg_of_pos hK_par hK_sky
  have h_tps_pos : (0 : F) < K_teg + K_par + K_sky := by
    rw [add_assoc]
    exact add_pos hK_teg h_ps_pos
  have hD_pos : (0 : F) < D :=
    add_pos (OrderedField.mul_pos hK_fin h_tps_pos) (OrderedField.mul_pos hK_teg h_ps_pos)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  let T_h := T_amb - ((K_teg * K_sky) / D) * (T_amb - T_sky)
  let T_c := T_amb - (((K_fin + K_teg) * K_sky) / D) * (T_amb - T_sky)
  have h_amb_sub_h : T_amb - T_h = ((K_teg * K_sky) / D) * (T_amb - T_sky) := by
    show T_amb - (T_amb - ((K_teg * K_sky) / D) * (T_amb - T_sky)) = _
    rw [sub_eq_add_neg T_amb (T_amb - _), neg_sub, add_comm, sub_add_cancel]
  have h_amb_sub_c : T_amb - T_c = (((K_fin + K_teg) * K_sky) / D) * (T_amb - T_sky) := by
    show T_amb - (T_amb - (((K_fin + K_teg) * K_sky) / D) * (T_amb - T_sky)) = _
    rw [sub_eq_add_neg T_amb (T_amb - _), neg_sub, add_comm, sub_add_cancel]
  have h_h_sub_c : T_h - T_c = ((K_fin * K_sky) / D) * (T_amb - T_sky) := by
    have h_split : T_h - T_c = (T_amb - T_c) - (T_amb - T_h) := by
      rw [sub_eq_add_neg (T_amb - T_c) (T_amb - T_h), neg_sub, add_comm, sub_add_sub_cancel]
    rw [h_split, h_amb_sub_c, h_amb_sub_h, ← sub_mul, ← m63_sub_div,
        add_mul K_fin K_teg K_sky, add_sub_cancel]
  have h_node_h : K_fin * (T_amb - T_h) = K_teg * (T_h - T_c) := by
    rw [h_amb_sub_h, h_h_sub_c, ← mul_assoc, ← mul_assoc,
        m63_mul_div_assoc, m63_mul_div_assoc,
        ← mul_assoc K_fin K_teg K_sky, ← mul_assoc K_teg K_fin K_sky, mul_comm K_fin K_teg]
  have h_D_split : D - (K_fin + K_teg) * K_sky = K_fin * K_teg + K_par * (K_fin + K_teg) := by
    show (K_fin * (K_teg + K_par + K_sky) + K_teg * (K_par + K_sky)) - (K_fin + K_teg) * K_sky = _
    have h_exp :
        K_fin * (K_teg + K_par + K_sky) + K_teg * (K_par + K_sky) =
          (K_fin * K_teg + K_par * (K_fin + K_teg)) + (K_fin + K_teg) * K_sky := by
      rw [add_assoc K_teg K_par K_sky, mul_add K_fin K_teg (K_par + K_sky),
          add_assoc (K_fin * K_teg), ← add_mul K_fin K_teg (K_par + K_sky),
          mul_add (K_fin + K_teg) K_par K_sky, mul_comm (K_fin + K_teg) K_par,
          ← add_assoc]
    rw [h_exp, add_sub_cancel]
  have h_c_sub_sky :
      T_c - T_sky = ((K_fin * K_teg + K_par * (K_fin + K_teg)) / D) * (T_amb - T_sky) := by
    have h_split : T_c - T_sky = (T_amb - T_sky) - (T_amb - T_c) := by
      rw [sub_eq_add_neg (T_amb - T_sky) (T_amb - T_c), neg_sub, add_comm, sub_add_sub_cancel]
    have h_one : T_amb - T_sky = (D / D) * (T_amb - T_sky) := by
      rw [div_eq_mul_inv D D, mul_inv_cancel hD_ne, one_mul]
    rw [h_split, h_amb_sub_c]
    calc (T_amb - T_sky) - (((K_fin + K_teg) * K_sky) / D) * (T_amb - T_sky)
      _ = (D / D) * (T_amb - T_sky) - (((K_fin + K_teg) * K_sky) / D) * (T_amb - T_sky) := by
          rw [← h_one]
      _ = ((D - (K_fin + K_teg) * K_sky) / D) * (T_amb - T_sky) := by
          rw [← sub_mul, ← m63_sub_div]
      _ = ((K_fin * K_teg + K_par * (K_fin + K_teg)) / D) * (T_amb - T_sky) := by
          rw [h_D_split]
  have h_node_c : K_teg * (T_h - T_c) + K_par * (T_amb - T_c) = K_sky * (T_c - T_sky) := by
    rw [h_h_sub_c, h_amb_sub_c, h_c_sub_sky,
        ← mul_assoc K_teg, ← mul_assoc K_par, ← mul_assoc K_sky,
        ← add_mul, m63_mul_div_assoc, m63_mul_div_assoc, m63_mul_div_assoc, ← m63_add_div]
    have h_num :
        K_teg * (K_fin * K_sky) + K_par * ((K_fin + K_teg) * K_sky) =
          K_sky * (K_fin * K_teg + K_par * (K_fin + K_teg)) := by
      rw [← mul_assoc K_teg K_fin K_sky, mul_comm K_teg K_fin,
          ← mul_assoc K_par (K_fin + K_teg) K_sky,
          ← add_mul (K_fin * K_teg) (K_par * (K_fin + K_teg)) K_sky,
          mul_comm _ K_sky]
    rw [h_num]
  have h_dT_pos : (0 : F) < T_amb - T_sky := sub_pos_of_lt hT_lt
  have h_c_sky_pos : (0 : F) < T_c - T_sky := by
    rw [h_c_sub_sky]
    have h_num_pos : (0 : F) < K_fin * K_teg + K_par * (K_fin + K_teg) :=
      add_pos_of_pos_of_nonneg (OrderedField.mul_pos hK_fin hK_teg)
        (mul_nonneg hK_par (le_of_lt (add_pos hK_fin hK_teg)))
    exact OrderedField.mul_pos (div_pos h_num_pos hD_pos) h_dT_pos
  have h_hc_pos : (0 : F) < T_h - T_c := by
    rw [h_h_sub_c]
    exact OrderedField.mul_pos (div_pos (OrderedField.mul_pos hK_fin hK_sky) hD_pos) h_dT_pos
  have h_ah_pos : (0 : F) < T_amb - T_h := by
    rw [h_amb_sub_h]
    exact OrderedField.mul_pos (div_pos (OrderedField.mul_pos hK_teg hK_sky) hD_pos) h_dT_pos
  have hP_pos : (0 : F) < sq (alpha_S * (T_h - T_c)) / (4 * R_int) :=
    div_pos (sq_pos_of_ne_zero (mul_ne_zero h_alpha (ne_of_gt h_hc_pos)))
            (OrderedField.mul_pos four_pos hR_int)
  exact ⟨h_node_h, h_node_c, h_h_sub_c,
         lt_of_sub_pos h_c_sky_pos, lt_of_sub_pos h_hc_pos, lt_of_sub_pos h_ah_pos, hP_pos⟩

/-! ### Section 63.5: Full Peltier + Half-Joule Back-Action Self-Consistent Coupled Harvester -/

/-- Self-consistent steady-state nighttime cold-sky Seebeck–Peltier–Fourier–Joule harvester
    operating between ambient air (`T_amb`) and radiative cold-sky sink (`T_sky < T_amb`). -/
structure m63_PeltierColdSkyHarvesterState (F : Type u) [OrderedField F] where
  alpha_S : F
  R_int : F
  R_load : F
  K_teg : F
  K_sky : F
  T_amb : F
  T_sky : F
  T_plate : F
  h_alpha : alpha_S ≠ 0
  hR_int : (0 : F) < R_int
  hR_load : (0 : F) < R_load
  hK_teg : (0 : F) < K_teg
  hK_sky : (0 : F) < K_sky
  hT_sky : (0 : F) < T_sky
  hT_lt : T_sky < T_amb
  hT_plate_nonneg : (0 : F) ≤ T_plate
  /-- Exact cold-plate steady-state radiative balance including reversible Peltier heat pumping
      `alpha_S * T_plate * I`, Fourier conduction `K_teg * (T_amb - T_plate)`, and half-Joule
      feedback `(R_int * I^2) / 2` where `I = (alpha_S * (T_amb - T_plate)) / (R_int + R_load)`. -/
  h_cold_balance :
    K_sky * (T_plate - T_sky) =
      alpha_S * T_plate * ((alpha_S * (T_amb - T_plate)) / (R_int + R_load)) +
        K_teg * (T_amb - T_plate) +
        (R_int * sq ((alpha_S * (T_amb - T_plate)) / (R_int + R_load))) / 2

def m63_peltierCurrent (S : m63_PeltierColdSkyHarvesterState F) : F :=
  (S.alpha_S * (S.T_amb - S.T_plate)) / (S.R_int + S.R_load)

def m63_peltierAirHeatIn (S : m63_PeltierColdSkyHarvesterState F) : F :=
  S.alpha_S * S.T_amb * m63_peltierCurrent S +
    S.K_teg * (S.T_amb - S.T_plate) -
    (S.R_int * sq (m63_peltierCurrent S)) / 2

def m63_peltierSkyRadOut (S : m63_PeltierColdSkyHarvesterState F) : F :=
  S.K_sky * (S.T_plate - S.T_sky)

def m63_peltierElecPower (S : m63_PeltierColdSkyHarvesterState F) : F :=
  S.R_load * sq (m63_peltierCurrent S)

def m63_peltierUniverseEntropy (S : m63_PeltierColdSkyHarvesterState F) : F :=
  m63_peltierSkyRadOut S / S.T_sky - m63_peltierAirHeatIn S / S.T_amb

theorem m63_peltier_alpha_mul_current (S : m63_PeltierColdSkyHarvesterState F) :
    S.alpha_S * m63_peltierCurrent S =
      (sq S.alpha_S / (S.R_int + S.R_load)) * (S.T_amb - S.T_plate) := by
  unfold m63_peltierCurrent sq
  rw [m63_mul_div_assoc, m63_div_mul_eq_mul_div, mul_assoc S.alpha_S S.alpha_S _]

theorem m63_peltier_first_law_core (S : m63_PeltierColdSkyHarvesterState F) :
    m63_peltierAirHeatIn S = m63_peltierElecPower S + m63_peltierSkyRadOut S := by
  have hR_ne : S.R_int + S.R_load ≠ 0 := ne_of_gt (add_pos S.hR_int S.hR_load)
  have h_kvl :
      S.alpha_S * (S.T_amb - S.T_plate) = (S.R_int + S.R_load) * m63_peltierCurrent S := by
    unfold m63_peltierCurrent
    exact (mul_div_cancel_left _ hR_ne).symm
  have h_half_sum :
      (S.R_int * sq (m63_peltierCurrent S)) / 2 + (S.R_int * sq (m63_peltierCurrent S)) / 2 =
        S.R_int * sq (m63_peltierCurrent S) := by
    rw [← m63_add_div, ← m63_mul_two (S.R_int * sq (m63_peltierCurrent S)),
        mul_div_cancel_right _ two_ne_zero]
  have h_diff :
      m63_peltierAirHeatIn S - m63_peltierSkyRadOut S = m63_peltierElecPower S := by
    unfold m63_peltierAirHeatIn m63_peltierSkyRadOut m63_peltierElecPower
    rw [S.h_cold_balance]
    let I := m63_peltierCurrent S
    let F_cond := S.K_teg * (S.T_amb - S.T_plate)
    let J_half := (S.R_int * sq I) / 2
    show (S.alpha_S * S.T_amb * I + F_cond - J_half) -
           (S.alpha_S * S.T_plate * I + F_cond + J_half) = S.R_load * sq I
    calc (S.alpha_S * S.T_amb * I + F_cond - J_half) -
           (S.alpha_S * S.T_plate * I + F_cond + J_half)
      _ = ((S.alpha_S * S.T_amb * I + F_cond) - (S.alpha_S * S.T_plate * I + F_cond)) -
            (J_half + J_half) := by
          rw [sub_eq_add_neg (S.alpha_S * S.T_amb * I + F_cond) J_half,
              sub_eq_add_neg _ (S.alpha_S * S.T_plate * I + F_cond + J_half),
              neg_add (S.alpha_S * S.T_plate * I + F_cond) J_half,
              add_add_add_comm (S.alpha_S * S.T_amb * I + F_cond) (-J_half)
                (-(S.alpha_S * S.T_plate * I + F_cond)) (-J_half),
              ← neg_add J_half J_half, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (S.alpha_S * (S.T_amb - S.T_plate)) * I - S.R_int * sq I := by
          rw [← sub_add_sub_comm (S.alpha_S * S.T_amb * I) (S.alpha_S * S.T_plate * I) F_cond F_cond,
              sub_self F_cond, add_zero, ← sub_mul, ← mul_sub, h_half_sum]
      _ = (S.R_int * sq I + S.R_load * sq I) - S.R_int * sq I := by
          rw [h_kvl, mul_assoc (S.R_int + S.R_load) I I]
          show (S.R_int + S.R_load) * sq I - S.R_int * sq I = _
          rw [add_mul]
      _ = S.R_load * sq I := by
          rw [add_comm (S.R_int * sq I) (S.R_load * sq I), add_sub_cancel]
  calc m63_peltierAirHeatIn S
    _ = (m63_peltierAirHeatIn S - m63_peltierSkyRadOut S) + m63_peltierSkyRadOut S :=
        (sub_add_cancel _ _).symm
    _ = m63_peltierElecPower S + m63_peltierSkyRadOut S := by rw [h_diff]

/-- **Theorem 63.7 (`invented_cold_sky_peltier_coupled_first_and_second_law`)**:
    **Peltier Back-Action Self-Consistent Coupled Harvester First Law, Second Law & Cold-Sky
    Dark Carnot Limit**.
    For ANY non-negative steady-state plate temperature `T_plate ≥ 0` satisfying the full
    nonlinear Peltier + half-Joule + Fourier + radiative cold-sky balance:
    1. **Emergent Sub-Ambient Operating Window**: `T_sky < T_plate ∧ T_plate < T_amb` emerges
       automatically (neither Peltier heat pumping nor Joule self-heating can ever erase the
       sub-ambient drop!),
    2. **Exact First-Law Energy Conservation**: `Q_air_in = P_elec + Q_sky_out`,
    3. **Strictly Positive Nighttime Harvested DC Power**: `0 < P_elec`, `0 < Q_sky_out`, `0 < Q_air_in`,
    4. **Exact 3-Channel Clausius Irreversibility Decomposition & Strict Second Law (`ΔS_univ ≥ 0`)**:
       Reversible Peltier terms cancel to zero in universe entropy production, leaving a pure sum
       of radiative, Fourier, and Joule squares (`0 < ΔS_univ` and `0 ≤ ΔS_univ`),
    5. **Exact Gouy–Stodola Lost-Work Identity & Cold-Sky Dark Carnot Limit**:
       `Q_air_in * ((T_amb - T_sky) / T_amb) - P_elec = T_sky * ΔS_univ` and
       `P_elec ≤ Q_air_in * ((T_amb - T_sky) / T_amb)`. -/
theorem invented_cold_sky_peltier_coupled_first_and_second_law
    (S : m63_PeltierColdSkyHarvesterState F) :
    let Q_air_in := m63_peltierAirHeatIn S
    let Q_sky_out := m63_peltierSkyRadOut S
    let P_elec := m63_peltierElecPower S
    let I := m63_peltierCurrent S
    let dS_univ := m63_peltierUniverseEntropy S
    (S.T_sky < S.T_plate ∧ S.T_plate < S.T_amb) ∧
    (Q_air_in = P_elec + Q_sky_out) ∧
    ((0 : F) < P_elec ∧ (0 : F) < Q_sky_out ∧ (0 : F) < Q_air_in) ∧
    (dS_univ =
        (S.K_sky * sq (S.T_plate - S.T_sky)) / (S.T_sky * S.T_plate) +
        (S.K_teg * sq (S.T_amb - S.T_plate) +
          ((S.R_int * sq I) / 2) * (S.T_amb + S.T_plate)) / (S.T_plate * S.T_amb) ∧
      (0 : F) ≤ dS_univ ∧ (0 : F) < dS_univ) ∧
    (Q_air_in * ((S.T_amb - S.T_sky) / S.T_amb) - P_elec = S.T_sky * dS_univ ∧
      P_elec ≤ Q_air_in * ((S.T_amb - S.T_sky) / S.T_amb)) := by
  have hT_amb : (0 : F) < S.T_amb := OrderedField.lt_trans S.hT_sky S.hT_lt
  have hR_sum : (0 : F) < S.R_int + S.R_load := add_pos S.hR_int S.hR_load
  have hSqA : (0 : F) < sq S.alpha_S := sq_pos_of_ne_zero S.h_alpha
  have h_first : m63_peltierAirHeatIn S = m63_peltierElecPower S + m63_peltierSkyRadOut S :=
    m63_peltier_first_law_core S
  -- Prove T_sky < T_plate by ruling out T_plate ≤ T_sky
  have h_sky_lt_plate : S.T_sky < S.T_plate := by
    cases OrderedField.lt_trichotomy S.T_sky S.T_plate with
    | inl hlt => exact hlt
    | inr hrest =>
      have h_le : S.T_plate ≤ S.T_sky := by
        cases hrest with
        | inl heq => exact (le_iff_lt_or_eq S.T_plate S.T_sky).mpr (Or.inr heq.symm)
        | inr hgt => exact le_of_lt hgt
      have h_plate_lt_amb_aux : S.T_plate < S.T_amb := by
        cases (le_iff_lt_or_eq S.T_plate S.T_sky).mp h_le with
        | inl h1 => exact OrderedField.lt_trans h1 S.hT_lt
        | inr h2 => rw [h2]; exact S.hT_lt
      have h_dT_pos : (0 : F) < S.T_amb - S.T_plate := sub_pos_of_lt h_plate_lt_amb_aux
      have h_pelt_nn : (0 : F) ≤ S.alpha_S * S.T_plate * m63_peltierCurrent S := by
        rw [mul_comm S.alpha_S S.T_plate, mul_assoc S.T_plate S.alpha_S _,
            m63_peltier_alpha_mul_current S]
        exact mul_nonneg S.hT_plate_nonneg
          (le_of_lt (OrderedField.mul_pos (div_pos hSqA hR_sum) h_dT_pos))
      have h_fourier_pos : (0 : F) < S.K_teg * (S.T_amb - S.T_plate) :=
        OrderedField.mul_pos S.hK_teg h_dT_pos
      have h_joule_nn : (0 : F) ≤ (S.R_int * sq (m63_peltierCurrent S)) / 2 :=
        m63_div_nonneg (mul_nonneg (le_of_lt S.hR_int) (sq_nonneg _)) two_pos
      have h_rhs_pos : (0 : F) < m63_peltierSkyRadOut S := by
        unfold m63_peltierSkyRadOut
        rw [S.h_cold_balance]
        exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h_pelt_nn h_fourier_pos) h_joule_nn
      have h_lhs_nonpos : m63_peltierSkyRadOut S ≤ 0 := by
        unfold m63_peltierSkyRadOut
        have h_sub_np : S.T_plate - S.T_sky ≤ 0 := by
          apply nonpos_of_neg_nonneg
          rw [neg_sub]
          exact hyst_sub_nonneg_iff.mpr h_le
        have h1 := m63_mul_le_mul_of_nonneg_left (le_of_lt S.hK_sky) h_sub_np
        rw [mul_zero] at h1
        exact h1
      exact False.elim ((hyst_not_lt_iff_le.mpr h_lhs_nonpos) h_rhs_pos)
  -- Prove T_plate < T_amb by ruling out T_amb ≤ T_plate via First Law
  have h_plate_lt_amb : S.T_plate < S.T_amb := by
    cases OrderedField.lt_trichotomy S.T_plate S.T_amb with
    | inl hlt => exact hlt
    | inr hrest =>
      have h_le : S.T_amb ≤ S.T_plate := by
        cases hrest with
        | inl heq => exact (le_iff_lt_or_eq S.T_amb S.T_plate).mpr (Or.inr heq.symm)
        | inr hgt => exact le_of_lt hgt
      have h_u_nn : (0 : F) ≤ S.T_plate - S.T_amb := hyst_sub_nonneg_iff.mpr h_le
      have h_pelt_np : S.alpha_S * S.T_amb * m63_peltierCurrent S ≤ 0 := by
        apply nonpos_of_neg_nonneg
        rw [mul_comm S.alpha_S S.T_amb, mul_assoc S.T_amb S.alpha_S _,
            m63_peltier_alpha_mul_current S, ← mul_neg, ← mul_neg, neg_sub]
        exact mul_nonneg (le_of_lt hT_amb)
          (mul_nonneg (le_of_lt (div_pos hSqA hR_sum)) h_u_nn)
      have h_four_np : S.K_teg * (S.T_amb - S.T_plate) ≤ 0 := by
        apply nonpos_of_neg_nonneg
        rw [← mul_neg, neg_sub]
        exact mul_nonneg (le_of_lt S.hK_teg) h_u_nn
      have h_joule_np : -((S.R_int * sq (m63_peltierCurrent S)) / 2) ≤ 0 := by
        apply nonpos_of_neg_nonneg
        rw [neg_neg]
        exact m63_div_nonneg (mul_nonneg (le_of_lt S.hR_int) (sq_nonneg _)) two_pos
      have h_air_np : m63_peltierAirHeatIn S ≤ 0 := by
        unfold m63_peltierAirHeatIn
        rw [sub_eq_add_neg]
        have h12 := hyst_add_le_add h_pelt_np h_four_np
        rw [add_zero] at h12
        have h123 := hyst_add_le_add h12 h_joule_np
        rw [add_zero] at h123
        exact h123
      have h_elec_nn : (0 : F) ≤ m63_peltierElecPower S :=
        mul_nonneg (le_of_lt S.hR_load) (sq_nonneg _)
      have h_sky_pos : (0 : F) < m63_peltierSkyRadOut S :=
        OrderedField.mul_pos S.hK_sky (sub_pos_of_lt h_sky_lt_plate)
      have h_air_pos : (0 : F) < m63_peltierAirHeatIn S := by
        rw [h_first]
        exact add_pos_of_nonneg_of_pos h_elec_nn h_sky_pos
      exact False.elim ((hyst_not_lt_iff_le.mpr h_air_np) h_air_pos)
  have hT_plate_pos : (0 : F) < S.T_plate := OrderedField.lt_trans S.hT_sky h_sky_lt_plate
  have hI_ne : m63_peltierCurrent S ≠ 0 := by
    unfold m63_peltierCurrent
    rw [div_eq_mul_inv]
    exact mul_ne_zero
      (mul_ne_zero S.h_alpha (ne_of_gt (sub_pos_of_lt h_plate_lt_amb)))
      (ne_of_gt (inv_pos hR_sum))
  have hP_pos : (0 : F) < m63_peltierElecPower S :=
    OrderedField.mul_pos S.hR_load (sq_pos_of_ne_zero hI_ne)
  have hQ_sky_pos : (0 : F) < m63_peltierSkyRadOut S :=
    OrderedField.mul_pos S.hK_sky (sub_pos_of_lt h_sky_lt_plate)
  have hQ_air_pos : (0 : F) < m63_peltierAirHeatIn S := by
    rw [h_first]
    exact add_pos hP_pos hQ_sky_pos
  -- Exact 3-Channel Clausius Entropy Decomposition (Peltier cancels identically!)
  have hT_sky_ne : S.T_sky ≠ 0 := ne_of_gt S.hT_sky
  have hT_plate_ne : S.T_plate ≠ 0 := ne_of_gt hT_plate_pos
  have hT_amb_ne : S.T_amb ≠ 0 := ne_of_gt hT_amb
  have h_dS_rad :
      m63_peltierSkyRadOut S / S.T_sky - m63_peltierSkyRadOut S / S.T_plate =
        (S.K_sky * sq (S.T_plate - S.T_sky)) / (S.T_sky * S.T_plate) := by
    rw [m63_div_sub_div _ _ hT_sky_ne hT_plate_ne, ← mul_sub]
    unfold m63_peltierSkyRadOut sq
    rw [mul_assoc S.K_sky (S.T_plate - S.T_sky) (S.T_plate - S.T_sky)]
  have h_dS_teg :
      m63_peltierSkyRadOut S / S.T_plate - m63_peltierAirHeatIn S / S.T_amb =
        (S.K_teg * sq (S.T_amb - S.T_plate) +
          ((S.R_int * sq (m63_peltierCurrent S)) / 2) * (S.T_amb + S.T_plate)) /
        (S.T_plate * S.T_amb) := by
    rw [m63_div_sub_div _ _ hT_plate_ne hT_amb_ne]
    have h_num :
        m63_peltierSkyRadOut S * S.T_amb - m63_peltierAirHeatIn S * S.T_plate =
          S.K_teg * sq (S.T_amb - S.T_plate) +
            ((S.R_int * sq (m63_peltierCurrent S)) / 2) * (S.T_amb + S.T_plate) := by
      unfold m63_peltierSkyRadOut m63_peltierAirHeatIn
      rw [S.h_cold_balance]
      let I := m63_peltierCurrent S
      let F_c := S.K_teg * (S.T_amb - S.T_plate)
      let J_h := (S.R_int * sq I) / 2
      have h_pelt_eq :
          (S.alpha_S * S.T_plate * I) * S.T_amb = (S.alpha_S * S.T_amb * I) * S.T_plate := by
        rw [mul_assoc (S.alpha_S * S.T_plate) I S.T_amb, mul_comm I S.T_amb,
            ← mul_assoc (S.alpha_S * S.T_plate) S.T_amb I,
            mul_assoc S.alpha_S S.T_plate S.T_amb, mul_comm S.T_plate S.T_amb,
            ← mul_assoc S.alpha_S S.T_amb S.T_plate,
            mul_assoc (S.alpha_S * S.T_amb) I S.T_plate, mul_comm I S.T_plate,
            ← mul_assoc (S.alpha_S * S.T_amb) S.T_plate I]
      calc (S.alpha_S * S.T_plate * I + F_c + J_h) * S.T_amb -
             (S.alpha_S * S.T_amb * I + F_c - J_h) * S.T_plate
        _ = (((S.alpha_S * S.T_plate * I) * S.T_amb + F_c * S.T_amb) + J_h * S.T_amb) -
              (((S.alpha_S * S.T_amb * I) * S.T_plate + F_c * S.T_plate) - J_h * S.T_plate) := by
            rw [add_mul, add_mul, sub_mul, add_mul]
        _ = (((S.alpha_S * S.T_amb * I) * S.T_plate + F_c * S.T_amb) -
              ((S.alpha_S * S.T_amb * I) * S.T_plate + F_c * S.T_plate)) +
              (J_h * S.T_amb + J_h * S.T_plate) := by
            rw [h_pelt_eq,
                sub_eq_add_neg (((S.alpha_S * S.T_amb * I) * S.T_plate + F_c * S.T_amb) + J_h * S.T_amb) _,
                sub_eq_add_neg ((S.alpha_S * S.T_amb * I) * S.T_plate + F_c * S.T_plate) (J_h * S.T_plate),
                neg_add, neg_neg,
                add_add_add_comm ((S.alpha_S * S.T_amb * I) * S.T_plate + F_c * S.T_amb)
                  (J_h * S.T_amb) _ (J_h * S.T_plate),
                ← sub_eq_add_neg]
        _ = F_c * (S.T_amb - S.T_plate) + J_h * (S.T_amb + S.T_plate) := by
            rw [← sub_add_sub_comm ((S.alpha_S * S.T_amb * I) * S.T_plate)
                  ((S.alpha_S * S.T_amb * I) * S.T_plate) (F_c * S.T_amb) (F_c * S.T_plate),
                sub_self, zero_add, ← mul_sub, ← mul_add]
        _ = S.K_teg * sq (S.T_amb - S.T_plate) + J_h * (S.T_amb + S.T_plate) := by
            show (S.K_teg * (S.T_amb - S.T_plate)) * (S.T_amb - S.T_plate) + _ = _
            unfold sq
            rw [mul_assoc]
    rw [h_num]
  have h_dS_decomp :
      m63_peltierUniverseEntropy S =
        (S.K_sky * sq (S.T_plate - S.T_sky)) / (S.T_sky * S.T_plate) +
        (S.K_teg * sq (S.T_amb - S.T_plate) +
          ((S.R_int * sq (m63_peltierCurrent S)) / 2) * (S.T_amb + S.T_plate)) /
        (S.T_plate * S.T_amb) := by
    unfold m63_peltierUniverseEntropy
    rw [← h_dS_rad, ← h_dS_teg, sub_add_sub_cancel]
  have h_dS_pos : (0 : F) < m63_peltierUniverseEntropy S := by
    rw [h_dS_decomp]
    have h_ch1 : (0 : F) < (S.K_sky * sq (S.T_plate - S.T_sky)) / (S.T_sky * S.T_plate) :=
      div_pos (OrderedField.mul_pos S.hK_sky (sq_pos_of_ne_zero (ne_of_gt (sub_pos_of_lt h_sky_lt_plate))))
              (OrderedField.mul_pos S.hT_sky hT_plate_pos)
    have h_ch2 :
        (0 : F) <
          (S.K_teg * sq (S.T_amb - S.T_plate) +
            ((S.R_int * sq (m63_peltierCurrent S)) / 2) * (S.T_amb + S.T_plate)) /
          (S.T_plate * S.T_amb) :=
      div_pos
        (add_pos
          (OrderedField.mul_pos S.hK_teg (sq_pos_of_ne_zero (ne_of_gt (sub_pos_of_lt h_plate_lt_amb))))
          (OrderedField.mul_pos
            (div_pos (OrderedField.mul_pos S.hR_int (sq_pos_of_ne_zero hI_ne)) two_pos)
            (add_pos hT_amb hT_plate_pos)))
        (OrderedField.mul_pos hT_plate_pos hT_amb)
    exact add_pos h_ch1 h_ch2
  -- Exact Gouy–Stodola Lost-Work Identity & Cold-Sky Dark Carnot Bound
  have h_gouy_stodola :
      m63_peltierAirHeatIn S * ((S.T_amb - S.T_sky) / S.T_amb) - m63_peltierElecPower S =
        S.T_sky * m63_peltierUniverseEntropy S := by
    unfold m63_peltierUniverseEntropy
    have h_sky_eq : m63_peltierSkyRadOut S = m63_peltierAirHeatIn S - m63_peltierElecPower S := by
      rw [h_first, add_comm, add_sub_cancel]
    calc m63_peltierAirHeatIn S * ((S.T_amb - S.T_sky) / S.T_amb) - m63_peltierElecPower S
      _ = (m63_peltierAirHeatIn S - m63_peltierAirHeatIn S * (S.T_sky / S.T_amb)) -
            m63_peltierElecPower S := by
          have h_carnot_one :
              (S.T_amb - S.T_sky) / S.T_amb = 1 - S.T_sky / S.T_amb := by
            rw [m63_sub_div, div_eq_mul_inv S.T_amb S.T_amb, mul_inv_cancel hT_amb_ne]
          rw [h_carnot_one, mul_sub, mul_one]
      _ = (m63_peltierAirHeatIn S - m63_peltierElecPower S) -
            S.T_sky * (m63_peltierAirHeatIn S / S.T_amb) := by
          rw [sub_eq_add_neg (m63_peltierAirHeatIn S - _) _,
              sub_eq_add_neg (m63_peltierAirHeatIn S) _,
              add_assoc, add_comm (-(m63_peltierAirHeatIn S * (S.T_sky / S.T_amb))) _,
              ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg,
              m63_mul_div_assoc, m63_mul_div_assoc, mul_comm (m63_peltierAirHeatIn S) S.T_sky]
      _ = S.T_sky * (m63_peltierSkyRadOut S / S.T_sky) -
            S.T_sky * (m63_peltierAirHeatIn S / S.T_amb) := by
          rw [← h_sky_eq, mul_div_cancel_left _ hT_sky_ne]
      _ = S.T_sky * (m63_peltierSkyRadOut S / S.T_sky - m63_peltierAirHeatIn S / S.T_amb) :=
          (mul_sub S.T_sky _ _).symm
  have h_carnot_le :
      m63_peltierElecPower S ≤ m63_peltierAirHeatIn S * ((S.T_amb - S.T_sky) / S.T_amb) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_gouy_stodola]
    exact le_of_lt (OrderedField.mul_pos S.hT_sky h_dS_pos)
  exact ⟨⟨h_sky_lt_plate, h_plate_lt_amb⟩, h_first, ⟨hP_pos, hQ_sky_pos, hQ_air_pos⟩,
         ⟨h_dS_decomp, le_of_lt h_dS_pos, h_dS_pos⟩, ⟨h_gouy_stodola, h_carnot_le⟩⟩

/-- **Theorem 63.8 (`invented_peltier_backaction_open_vs_loaded_plate_warming`)**:
    **Peltier + Half-Joule Closed-Circuit Plate Warming & Dimensionless `ZT` Effective Conductance**.
    Closing the electrical load on a nighttime cold-sky harvester (`S`) shifts the cold-plate
    temperature `S.T_plate` relative to its open-circuit sub-ambient minimum
    `T_plate_oc = (K_teg * T_amb + K_sky * T_sky) / (K_teg + K_sky)` according to:
    1. Exact back-action balance
       `(K_teg + K_sky) * (S.T_plate - T_plate_oc) = alpha_S * S.T_plate * I + (R_int * I^2) / 2 > 0`,
    2. Strict bracket `T_plate_oc < S.T_plate ∧ S.T_plate < S.T_amb` (loading warms the cold plate
       above `T_plate_oc`, yet never collapses the sub-ambient drop!),
    3. At matched electrical load (`R_load = R_int`) and reference junction temperature `T_m > 0`
       (`ZT_m = (alpha_S^2 * T_m) / (R_int * K_teg)`), Peltier heat transport boosts effective TEG
       thermal conductance to `K_teg * (1 + ZT_m / 2) > K_teg`. -/
theorem invented_peltier_backaction_open_vs_loaded_plate_warming
    (S : m63_PeltierColdSkyHarvesterState F)
    {T_m : F} (hT_m : (0 : F) < T_m) :
    let T_plate_oc := m63_coldPlateEquilibriumTemp S.K_teg S.K_sky S.T_amb S.T_sky
    let I := m63_peltierCurrent S
    let ZT_m := (sq S.alpha_S * T_m) / (S.R_int * S.K_teg)
    (S.K_teg + S.K_sky) * (S.T_plate - T_plate_oc) =
      S.alpha_S * S.T_plate * I + (S.R_int * sq I) / 2 ∧
    T_plate_oc < S.T_plate ∧
    S.T_plate < S.T_amb ∧
    S.K_teg + (sq S.alpha_S * T_m) / (S.R_int + S.R_int) = S.K_teg * (1 + ZT_m / 2) ∧
    S.K_teg < S.K_teg * (1 + ZT_m / 2) := by
  have h_main := invented_cold_sky_peltier_coupled_first_and_second_law S
  have h_sky_lt : S.T_sky < S.T_plate := h_main.1.1
  have h_plate_lt : S.T_plate < S.T_amb := h_main.1.2
  have hT_plate_pos : (0 : F) < S.T_plate := OrderedField.lt_trans S.hT_sky h_sky_lt
  let T_plate_oc := m63_coldPlateEquilibriumTemp S.K_teg S.K_sky S.T_amb S.T_sky
  have h_oc_bal :
      S.K_teg * (S.T_amb - T_plate_oc) = S.K_sky * (T_plate_oc - S.T_sky) :=
    (invented_cold_sky_passive_subambient_cooling_equilibrium
      S.hK_teg S.hK_sky S.hT_sky S.hT_lt).1
  have h_shift :
      (S.K_teg + S.K_sky) * (S.T_plate - T_plate_oc) =
        S.alpha_S * S.T_plate * m63_peltierCurrent S +
          (S.R_int * sq (m63_peltierCurrent S)) / 2 := by
    have h_sky_diff :
        S.K_sky * (S.T_plate - T_plate_oc) =
          S.K_sky * (S.T_plate - S.T_sky) - S.K_sky * (T_plate_oc - S.T_sky) := by
      rw [← mul_sub, sub_eq_add_neg (S.T_plate - S.T_sky) _, neg_sub,
          sub_add_sub_cancel]
    have h_teg_diff :
        S.K_teg * (S.T_plate - T_plate_oc) =
          S.K_teg * (S.T_amb - T_plate_oc) - S.K_teg * (S.T_amb - S.T_plate) := by
      rw [← mul_sub, sub_eq_add_neg (S.T_amb - T_plate_oc) _, neg_sub,
          add_comm, sub_add_sub_cancel]
    rw [add_mul, h_teg_diff, h_sky_diff, h_oc_bal, S.h_cold_balance]
    let P_term := S.alpha_S * S.T_plate * m63_peltierCurrent S
    let F_term := S.K_teg * (S.T_amb - S.T_plate)
    let J_term := (S.R_int * sq (m63_peltierCurrent S)) / 2
    let OC_term := S.K_sky * (T_plate_oc - S.T_sky)
    calc (OC_term - F_term) + ((P_term + F_term + J_term) - OC_term)
      _ = ((P_term + F_term + J_term) - OC_term) + (OC_term - F_term) := add_comm _ _
      _ = (P_term + F_term + J_term) - F_term := sub_add_sub_cancel _ _ _
      _ = P_term + J_term := by
          rw [add_assoc P_term F_term J_term, add_comm F_term J_term,
              ← add_assoc P_term J_term F_term, add_sub_cancel]
  have hK_sum_pos : (0 : F) < S.K_teg + S.K_sky := add_pos S.hK_teg S.hK_sky
  have h_rhs_pos :
      (0 : F) <
        S.alpha_S * S.T_plate * m63_peltierCurrent S +
          (S.R_int * sq (m63_peltierCurrent S)) / 2 := by
    have h_p_pos : (0 : F) < S.alpha_S * S.T_plate * m63_peltierCurrent S := by
      rw [mul_comm S.alpha_S S.T_plate, mul_assoc S.T_plate S.alpha_S _,
          m63_peltier_alpha_mul_current S]
      exact OrderedField.mul_pos hT_plate_pos
        (OrderedField.mul_pos
          (div_pos (sq_pos_of_ne_zero S.h_alpha) (add_pos S.hR_int S.hR_load))
          (sub_pos_of_lt h_plate_lt))
    have h_j_nn : (0 : F) ≤ (S.R_int * sq (m63_peltierCurrent S)) / 2 :=
      m63_div_nonneg (mul_nonneg (le_of_lt S.hR_int) (sq_nonneg _)) two_pos
    exact add_pos_of_pos_of_nonneg h_p_pos h_j_nn
  have h_oc_lt : T_plate_oc < S.T_plate := by
    apply lt_of_sub_pos
    have h1 :
        S.T_plate - T_plate_oc =
          ((S.K_teg + S.K_sky) * (S.T_plate - T_plate_oc)) / (S.K_teg + S.K_sky) := by
      rw [mul_comm (S.K_teg + S.K_sky), mul_div_cancel_right _ (ne_of_gt hK_sum_pos)]
    rw [h1, h_shift]
    exact div_pos h_rhs_pos hK_sum_pos
  -- ZT effective conductance identity
  let ZT_m := (sq S.alpha_S * T_m) / (S.R_int * S.K_teg)
  have hRK_ne : S.R_int * S.K_teg ≠ 0 :=
    mul_ne_zero (ne_of_gt S.hR_int) (ne_of_gt S.hK_teg)
  have h_zt_id :
      S.K_teg + (sq S.alpha_S * T_m) / (S.R_int + S.R_int) = S.K_teg * (1 + ZT_m / 2) := by
    rw [mul_add, mul_one]
    have h_term :
        (sq S.alpha_S * T_m) / (S.R_int + S.R_int) = S.K_teg * (ZT_m / 2) := by
      show (sq S.alpha_S * T_m) / (S.R_int + S.R_int) =
        S.K_teg * (((sq S.alpha_S * T_m) / (S.R_int * S.K_teg)) / 2)
      rw [m63_div_div_eq_div_mul _ hRK_ne two_ne_zero, m63_mul_div_assoc,
          mul_comm S.K_teg (sq S.alpha_S * T_m),
          mul_comm (S.R_int * S.K_teg) 2, ← mul_assoc 2 S.R_int S.K_teg,
          m63_mul_div_mul_cancel_right _ _
            (mul_ne_zero two_ne_zero (ne_of_gt S.hR_int)) (ne_of_gt S.hK_teg),
          m63_two_mul S.R_int]
    rw [h_term]
  have hZT_pos : (0 : F) < ZT_m :=
    div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero S.h_alpha) hT_m)
            (OrderedField.mul_pos S.hR_int S.hK_teg)
  have h_zt_gt : S.K_teg < S.K_teg * (1 + ZT_m / 2) := by
    have h1 : (1 : F) < 1 + ZT_m / 2 := by
      have h0 := OrderedField.add_lt_add_left (div_pos hZT_pos two_pos) 1
      rw [add_zero] at h0
      exact h0
    have h2 := mul_lt_mul_of_pos_left h1 S.hK_teg
    rw [mul_one] at h2
    exact h2
  exact ⟨h_shift, h_oc_lt, h_plate_lt, h_zt_id, h_zt_gt⟩

/-! ### Section 63.6: Negative-Illumination Thermoradiative Photodiode (`p-n` Junction to `3 K` Sky) -/

/-- Above-bandgap thermal infrared photon emission rate of a narrow-bandgap `p-n` junction at
    temperature `T` and quasi-Fermi chemical potential `mu` (`mu = q_e * v`):
    `N_dot(T, mu) = N_0 * exp((-E_ph + mu) / (k_B * T))`. -/
def m63_trPhotonRate (N_0 E_ph k_B T mu : F) (exp : F → F) : F :=
  N_0 * exp ((-E_ph + mu) / (k_B * T))

/-- Zero-bias net radiative infrared current of a `T_amb` junction facing a `T_sky < T_amb` cold
    sky (`I_rad_net > 0`: emits MORE infrared photons to `3 K` space than it absorbs!). -/
def m63_trNetRadCurrent (q_e N_0 E_ph k_B T_amb T_sky : F) (exp : F → F) : F :=
  q_e * (m63_trPhotonRate N_0 E_ph k_B T_amb 0 exp - m63_trPhotonRate N_0 E_ph k_B T_sky 0 exp)

/-- Voltage-dependent dark opposition current under negative bias `v < 0` (radiative carrier
    depletion + non-radiative Auger/SRH dark generation `I_nr ≥ 0`), satisfying `I_dark(0) = 0`
    and `0 < I_dark(v)` for `v < 0`. -/
def m63_trDarkLossCurrent (q_e N_0 E_ph I_nr k_B T_amb : F) (exp : F → F) (v : F) : F :=
  q_e * (m63_trPhotonRate N_0 E_ph k_B T_amb 0 exp -
         m63_trPhotonRate N_0 E_ph k_B T_amb (q_e * v) exp) +
    I_nr * (1 - exp ((q_e * v) / (k_B * T_amb)))

/-- **Theorem 63.9 (`invented_thermoradiative_photodiode_dark_power_generation`)**:
    **Negative-Illumination Thermoradiative (`TR`) Photodiode Dark Power & Photonic Gouy–Stodola
    Second Law**.
    A warm narrow-bandgap `p-n` junction (`E_ph > 0`, `q_e > 0`, `N_0 > 0`, `I_nr ≥ 0`,
    `BoltzmannExpLaw exp`) at ambient air temperature `T_amb` facing `0 < T_sky < T_amb` through
    the `8–13 μm` atmospheric window in total darkness satisfies:
    1. **Reverse-Sign Net Radiative Photocurrent**: `0 < I_rad_net` (the warm junction emits
       strictly more infrared photons to `3 K` space than it absorbs),
    2. **Dark Opposition Law**: `I_dark 0 = 0` and `0 < I_dark v` at negative bias `v < 0`,
    3. **Strictly Positive Nighttime DC Power**: throughout the active negative-bias quadrant
       (`v < 0` and `I_dark v < I_rad_net`), `P_TR = (-v) * (I_rad_net - I_dark v) > 0`!
    4. **Exact Chemical-Potential & Photonic Gouy–Stodola Second Law**:
       `q_e * (-v) < E_ph * ((T_amb - T_sky) / T_sky)`, strictly positive photonic entropy
       production `0 < ΔS_photonic = Q_rad_sky / T_sky - Q_amb_in / T_amb`, exact Gouy–Stodola
       lost-work balance `Q_amb_in * ((T_amb - T_sky) / T_amb) - P_TR = T_sky * ΔS_photonic`,
       and Carnot efficiency ceiling `P_TR ≤ Q_amb_in * ((T_amb - T_sky) / T_amb)`. -/
theorem invented_thermoradiative_photodiode_dark_power_generation
    {q_e N_0 E_ph I_nr k_B T_amb T_sky v : F} {exp : F → F}
    (hexp : BoltzmannExpLaw exp)
    (hq : (0 : F) < q_e) (hN0 : (0 : F) < N_0) (hEph : (0 : F) < E_ph)
    (hInr : (0 : F) ≤ I_nr) (hkB : (0 : F) < k_B)
    (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_amb)
    (hv_neg : v < 0)
    (h_active :
      m63_trDarkLossCurrent q_e N_0 E_ph I_nr k_B T_amb exp v <
        m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp) :
    let I_rad_net := m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp
    let I_dark := m63_trDarkLossCurrent q_e N_0 E_ph I_nr k_B T_amb exp
    let P_TR := (-v) * (I_rad_net - I_dark v)
    let N_net_v := m63_trPhotonRate N_0 E_ph k_B T_amb (q_e * v) exp -
                   m63_trPhotonRate N_0 E_ph k_B T_sky 0 exp
    let Q_rad_sky := E_ph * N_net_v
    let Q_amb_in := P_TR + Q_rad_sky
    let dS_photonic := Q_rad_sky / T_sky - Q_amb_in / T_amb
    (0 : F) < I_rad_net ∧
    (I_dark 0 = 0 ∧ (0 : F) < I_dark v) ∧
    (0 : F) < P_TR ∧
    q_e * (-v) < E_ph * ((T_amb - T_sky) / T_sky) ∧
    ((0 : F) < dS_photonic ∧
      Q_amb_in * ((T_amb - T_sky) / T_amb) - P_TR = T_sky * dS_photonic ∧
      P_TR ≤ Q_amb_in * ((T_amb - T_sky) / T_amb)) := by
  have hT_amb : (0 : F) < T_amb := OrderedField.lt_trans hT_sky hT_lt
  have hkT_amb : (0 : F) < k_B * T_amb := OrderedField.mul_pos hkB hT_amb
  have hkT_sky : (0 : F) < k_B * T_sky := OrderedField.mul_pos hkB hT_sky
  -- 1. Zero-bias I_rad_net > 0
  have h_exp_arg_0 :
      (-E_ph + 0) / (k_B * T_sky) < (-E_ph + 0) / (k_B * T_amb) := by
    rw [add_zero]
    apply lt_of_sub_pos
    rw [m63_neg_div, m63_neg_div, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg,
        m63_div_sub_div E_ph E_ph (ne_of_gt hkT_sky) (ne_of_gt hkT_amb)]
    have h_num :
        E_ph * (k_B * T_amb) - E_ph * (k_B * T_sky) = (E_ph * k_B) * (T_amb - T_sky) := by
      rw [← mul_sub, ← mul_sub, mul_assoc]
    rw [h_num]
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos hEph hkB) (sub_pos_of_lt hT_lt))
      (OrderedField.mul_pos hkT_sky hkT_amb)
  have h_I_rad_pos : (0 : F) < m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp := by
    unfold m63_trNetRadCurrent m63_trPhotonRate
    rw [← mul_sub]
    exact OrderedField.mul_pos hq
      (OrderedField.mul_pos hN0 (sub_pos_of_lt (hexp.strict_mono _ _ h_exp_arg_0)))
  -- 2. I_dark(0) = 0 and I_dark(v) > 0 for v < 0
  have h_dark_0 : m63_trDarkLossCurrent q_e N_0 E_ph I_nr k_B T_amb exp 0 = 0 := by
    unfold m63_trDarkLossCurrent
    rw [mul_zero, sub_self, mul_zero, zero_add, div_eq_mul_inv 0 _, zero_mul,
        hexp.exp_zero, sub_self, mul_zero]
  have h_nv_pos : (0 : F) < -v := neg_pos_of_neg hv_neg
  have h_qv_neg : q_e * v < 0 := by
    have h1 := mul_lt_mul_of_pos_left hv_neg hq
    rw [mul_zero] at h1
    exact h1
  have h_qv_div_neg : (q_e * v) / (k_B * T_amb) < 0 := by
    have h1 := m63_div_lt_div_of_pos hkT_amb h_qv_neg
    rw [div_eq_mul_inv 0 _, zero_mul] at h1
    exact h1
  have h_1_sub_exp_pos : (0 : F) < 1 - exp ((q_e * v) / (k_B * T_amb)) := by
    apply sub_pos_of_lt
    rw [← hexp.exp_zero]
    exact hexp.strict_mono _ 0 h_qv_div_neg
  have h_dark_pos : (0 : F) < m63_trDarkLossCurrent q_e N_0 E_ph I_nr k_B T_amb exp v := by
    unfold m63_trDarkLossCurrent m63_trPhotonRate
    have h_arg_lt : (-E_ph + q_e * v) / (k_B * T_amb) < (-E_ph + 0) / (k_B * T_amb) := by
      apply m63_div_lt_div_of_pos hkT_amb
      exact OrderedField.add_lt_add_left h_qv_neg (-E_ph)
    have h_rad_drop :
        (0 : F) <
          q_e * (N_0 * exp ((-E_ph + 0) / (k_B * T_amb)) -
                 N_0 * exp ((-E_ph + q_e * v) / (k_B * T_amb))) := by
      rw [← mul_sub]
      exact OrderedField.mul_pos hq
        (OrderedField.mul_pos hN0 (sub_pos_of_lt (hexp.strict_mono _ _ h_arg_lt)))
    exact add_pos_of_pos_of_nonneg h_rad_drop (mul_nonneg hInr (le_of_lt h_1_sub_exp_pos))
  -- 3. P_TR > 0
  let I_rad_net := m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp
  let I_dark_v := m63_trDarkLossCurrent q_e N_0 E_ph I_nr k_B T_amb exp v
  have h_ITR_pos : (0 : F) < I_rad_net - I_dark_v := sub_pos_of_lt h_active
  have h_PTR_pos : (0 : F) < (-v) * (I_rad_net - I_dark_v) :=
    OrderedField.mul_pos h_nv_pos h_ITR_pos
  -- 4. Exact net current rewrite & Boltzmann chemical-potential bound
  let N_emit_v := m63_trPhotonRate N_0 E_ph k_B T_amb (q_e * v) exp
  let N_abs_sky := m63_trPhotonRate N_0 E_ph k_B T_sky 0 exp
  have h_ITR_eq :
      I_rad_net - I_dark_v =
        q_e * (N_emit_v - N_abs_sky) - I_nr * (1 - exp ((q_e * v) / (k_B * T_amb))) := by
    show m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp -
         m63_trDarkLossCurrent q_e N_0 E_ph I_nr k_B T_amb exp v = _
    unfold m63_trNetRadCurrent m63_trDarkLossCurrent
    let N0_amb := m63_trPhotonRate N_0 E_ph k_B T_amb 0 exp
    let Inr_term := I_nr * (1 - exp ((q_e * v) / (k_B * T_amb)))
    calc q_e * (N0_amb - N_abs_sky) - (q_e * (N0_amb - N_emit_v) + Inr_term)
      _ = (q_e * (N0_amb - N_abs_sky) - q_e * (N0_amb - N_emit_v)) - Inr_term := by
          rw [sub_eq_add_neg _ (q_e * (N0_amb - N_emit_v) + Inr_term), neg_add,
              ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = q_e * ((N0_amb - N_abs_sky) - (N0_amb - N_emit_v)) - Inr_term := by
          rw [← mul_sub]
      _ = q_e * (N_emit_v - N_abs_sky) - Inr_term := by
          have h_n : (N0_amb - N_abs_sky) - (N0_amb - N_emit_v) = N_emit_v - N_abs_sky := by
            rw [sub_eq_add_neg (N0_amb - N_abs_sky) _, neg_sub, add_comm, sub_add_sub_cancel]
          rw [h_n]
  have h_Inr_nn : (0 : F) ≤ I_nr * (1 - exp ((q_e * v) / (k_B * T_amb))) :=
    mul_nonneg hInr (le_of_lt h_1_sub_exp_pos)
  have h_ITR_le_qN : I_rad_net - I_dark_v ≤ q_e * (N_emit_v - N_abs_sky) := by
    apply hyst_sub_nonneg_iff.mp
    have h_diff :
        q_e * (N_emit_v - N_abs_sky) - (I_rad_net - I_dark_v) =
          I_nr * (1 - exp ((q_e * v) / (k_B * T_amb))) := by
      rw [h_ITR_eq, sub_eq_add_neg (q_e * (N_emit_v - N_abs_sky)) _,
          sub_eq_add_neg (q_e * (N_emit_v - N_abs_sky)) _, neg_add, neg_neg,
          ← add_assoc, add_neg_cancel, zero_add]
    rw [h_diff]
    exact h_Inr_nn
  have h_qN_pos : (0 : F) < q_e * (N_emit_v - N_abs_sky) :=
    add_pos_of_pos_of_nonneg h_ITR_pos (hyst_sub_nonneg_iff.mpr h_ITR_le_qN) |> fun h => by
      rw [add_comm, sub_add_cancel] at h
      exact h
  have h_Nnet_pos : (0 : F) < N_emit_v - N_abs_sky := by
    have h1 := mul_lt_mul_of_pos_left h_qN_pos (inv_pos hq)
    rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt hq), one_mul] at h1
    exact h1
  have h_exp_lt :
      exp ((-E_ph + 0) / (k_B * T_sky)) < exp ((-E_ph + q_e * v) / (k_B * T_amb)) := by
    have hN_lt : N_abs_sky < N_emit_v := lt_of_sub_pos h_Nnet_pos
    unfold N_abs_sky N_emit_v m63_trPhotonRate at hN_lt
    have h1 := mul_lt_mul_of_pos_left hN_lt (inv_pos hN0)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt hN0), one_mul, one_mul] at h1
    exact h1
  have h_arg_v :
      (-E_ph + 0) / (k_B * T_sky) < (-E_ph + q_e * v) / (k_B * T_amb) :=
    (m63_strict_mono_lt_iff hexp.strict_mono _ _).mp h_exp_lt
  have h_mu_bound : q_e * (-v) < E_ph * ((T_amb - T_sky) / T_sky) := by
    have h1 := mul_lt_mul_of_pos_left h_arg_v hkT_amb
    rw [mul_div_cancel_left _ (ne_of_gt hkT_amb), add_zero] at h1
    have h_lhs_simp :
        (k_B * T_amb) * ((-E_ph) / (k_B * T_sky)) = -(E_ph * (T_amb / T_sky)) := by
      rw [m63_neg_div, mul_neg, m63_mul_div_assoc,
          mul_comm k_B T_amb, mul_assoc T_amb k_B E_ph, mul_comm k_B E_ph,
          ← mul_assoc T_amb E_ph k_B, mul_comm k_B T_sky,
          m63_mul_div_mul_cancel_right _ _ (ne_of_gt hT_sky) (ne_of_gt hkB),
          mul_comm T_amb E_ph, ← m63_mul_div_assoc]
    rw [h_lhs_simp] at h1
    have h2 := OrderedField.add_lt_add_left h1 E_ph
    rw [← add_assoc E_ph (-E_ph) (q_e * v), add_neg_cancel, zero_add,
        ← sub_eq_add_neg E_ph (E_ph * (T_amb / T_sky))] at h2
    have h3 := OrderedField.add_lt_add_left h2 (-(q_e * v) + (E_ph * (T_amb / T_sky) - E_ph))
    have h_l :
        (-(q_e * v) + (E_ph * (T_amb / T_sky) - E_ph)) + (E_ph - E_ph * (T_amb / T_sky)) =
          q_e * (-v) := by
      rw [add_assoc, ← neg_sub (E_ph * (T_amb / T_sky)) E_ph, add_neg_cancel, add_zero, mul_neg]
    have h_r :
        (-(q_e * v) + (E_ph * (T_amb / T_sky) - E_ph)) + q_e * v =
          E_ph * ((T_amb - T_sky) / T_sky) := by
      rw [add_comm (-(q_e * v)) _, add_assoc, neg_add_cancel, add_zero,
          m63_sub_div T_amb T_sky T_sky, div_eq_mul_inv T_sky T_sky,
          mul_inv_cancel (ne_of_gt hT_sky), mul_sub, mul_one]
    rw [h_l, h_r] at h3
    exact h3
  -- 5. Photonic Gouy–Stodola Second Law & Carnot Bound
  let P_TR := (-v) * (I_rad_net - I_dark_v)
  let N_net_v := N_emit_v - N_abs_sky
  let Q_rad_sky := E_ph * N_net_v
  let Q_amb_in := P_TR + Q_rad_sky
  let dS_photonic := Q_rad_sky / T_sky - Q_amb_in / T_amb
  have h_PTR_le_qNv : P_TR ≤ (q_e * (-v)) * N_net_v := by
    have h1 := m63_mul_le_mul_of_nonneg_left (le_of_lt h_nv_pos) h_ITR_le_qN
    have h_reassoc : (-v) * (q_e * N_net_v) = (q_e * (-v)) * N_net_v := by
      rw [← mul_assoc, mul_comm (-v) q_e]
    rw [h_reassoc] at h1
    exact h1
  have h_qNv_lt : (q_e * (-v)) * N_net_v < Q_rad_sky * ((T_amb - T_sky) / T_sky) := by
    have h1 := mul_lt_mul_of_pos_right h_mu_bound h_Nnet_pos
    have h_rhs :
        (E_ph * ((T_amb - T_sky) / T_sky)) * N_net_v = Q_rad_sky * ((T_amb - T_sky) / T_sky) := by
      show (E_ph * ((T_amb - T_sky) / T_sky)) * N_net_v =
        (E_ph * N_net_v) * ((T_amb - T_sky) / T_sky)
      rw [mul_assoc, mul_comm ((T_amb - T_sky) / T_sky) N_net_v, ← mul_assoc]
    rw [h_rhs] at h1
    exact h1
  have h_PTR_lt_Qrad : P_TR < Q_rad_sky * ((T_amb - T_sky) / T_sky) := by
    cases (le_iff_lt_or_eq P_TR ((q_e * (-v)) * N_net_v)).mp h_PTR_le_qNv with
    | inl hlt => exact OrderedField.lt_trans hlt h_qNv_lt
    | inr heq => rw [heq]; exact h_qNv_lt
  have h_gouy_TR :
      Q_amb_in * ((T_amb - T_sky) / T_amb) - P_TR = T_sky * dS_photonic := by
    show (P_TR + Q_rad_sky) * ((T_amb - T_sky) / T_amb) - P_TR =
      T_sky * (Q_rad_sky / T_sky - (P_TR + Q_rad_sky) / T_amb)
    have hT_amb_ne : T_amb ≠ 0 := ne_of_gt hT_amb
    have hT_sky_ne : T_sky ≠ 0 := ne_of_gt hT_sky
    have h_c1 : (T_amb - T_sky) / T_amb = 1 - T_sky / T_amb := by
      rw [m63_sub_div, div_eq_mul_inv T_amb T_amb, mul_inv_cancel hT_amb_ne]
    calc (P_TR + Q_rad_sky) * ((T_amb - T_sky) / T_amb) - P_TR
      _ = ((P_TR + Q_rad_sky) - (P_TR + Q_rad_sky) * (T_sky / T_amb)) - P_TR := by
          rw [h_c1, mul_sub, mul_one]
      _ = Q_rad_sky - T_sky * ((P_TR + Q_rad_sky) / T_amb) := by
          rw [add_comm P_TR Q_rad_sky,
              sub_eq_add_neg ((Q_rad_sky + P_TR) - _) P_TR,
              sub_eq_add_neg (Q_rad_sky + P_TR) _,
              add_assoc (Q_rad_sky + P_TR) _ (-P_TR),
              add_comm (-((Q_rad_sky + P_TR) * (T_sky / T_amb))) (-P_TR),
              ← add_assoc (Q_rad_sky + P_TR) (-P_TR) _,
              ← sub_eq_add_neg (Q_rad_sky + P_TR) P_TR, add_sub_cancel,
              ← sub_eq_add_neg, add_comm Q_rad_sky P_TR,
              m63_mul_div_assoc, m63_mul_div_assoc, mul_comm (P_TR + Q_rad_sky) T_sky]
      _ = T_sky * (Q_rad_sky / T_sky) - T_sky * ((P_TR + Q_rad_sky) / T_amb) := by
          rw [mul_div_cancel_left Q_rad_sky hT_sky_ne]
      _ = T_sky * (Q_rad_sky / T_sky - (P_TR + Q_rad_sky) / T_amb) :=
          (mul_sub T_sky _ _).symm
  have h_dS_pos : (0 : F) < dS_photonic := by
    show (0 : F) < Q_rad_sky / T_sky - (P_TR + Q_rad_sky) / T_amb
    rw [m63_div_sub_div _ _ (ne_of_gt hT_sky) (ne_of_gt hT_amb)]
    have h_num_pos : (0 : F) < Q_rad_sky * T_amb - (P_TR + Q_rad_sky) * T_sky := by
      have h1 := mul_lt_mul_of_pos_right h_PTR_lt_Qrad hT_sky
      rw [m63_mul_div_assoc, div_mul_cancel _ (ne_of_gt hT_sky)] at h1
      have h_id :
          Q_rad_sky * T_amb - (P_TR + Q_rad_sky) * T_sky =
            Q_rad_sky * (T_amb - T_sky) - P_TR * T_sky := by
        rw [mul_sub Q_rad_sky T_amb T_sky, add_mul P_TR Q_rad_sky T_sky,
            sub_eq_add_neg (Q_rad_sky * T_amb) _, neg_add,
            add_comm (-(P_TR * T_sky)) (-(Q_rad_sky * T_sky)),
            ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      rw [h_id]
      exact sub_pos_of_lt h1
    exact div_pos h_num_pos (OrderedField.mul_pos hT_sky hT_amb)
  have h_carnot_TR : P_TR ≤ Q_amb_in * ((T_amb - T_sky) / T_amb) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_gouy_TR]
    exact le_of_lt (OrderedField.mul_pos hT_sky h_dS_pos)
  exact ⟨h_I_rad_pos, ⟨h_dark_0, h_dark_pos⟩, h_PTR_pos, h_mu_bound,
         ⟨h_dS_pos, h_gouy_TR, h_carnot_TR⟩⟩

/-- **Theorem 63.10 (`invented_thermoradiative_midpoint_bias_constructive_witness`)**:
    **Constructive Closed-Form Half-Open-Circuit Nighttime Thermoradiative Bias Witness**.
    In the radiative limit (`I_nr = 0`), setting `v_oc = -((E_ph * (T_amb - T_sky)) / (q_e * T_sky))`
    and explicit rational operating point `v_half = v_oc / 2`:
    1. `v_oc < 0` is the exact radiative open-circuit pinch-off voltage (`I_rad_net - I_dark v_oc = 0`),
    2. `v_oc < v_half ∧ v_half < 0` lies strictly inside the active negative-bias harvesting window
       (`I_dark v_half < I_rad_net`),
    3. Strictly positive nighttime thermoradiative DC power
       `0 < (-v_half) * (I_rad_net - I_dark v_half)` is constructively realized for every
       `0 < T_sky < T_amb`! -/
theorem invented_thermoradiative_midpoint_bias_constructive_witness
    {q_e N_0 E_ph k_B T_amb T_sky : F} {exp : F → F}
    (hexp : BoltzmannExpLaw exp)
    (hq : (0 : F) < q_e) (hN0 : (0 : F) < N_0) (hEph : (0 : F) < E_ph)
    (hkB : (0 : F) < k_B) (hT_sky : (0 : F) < T_sky) (hT_lt : T_sky < T_amb) :
    let v_oc := -((E_ph * (T_amb - T_sky)) / (q_e * T_sky))
    let v_half := v_oc / 2
    let I_rad_net := m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp
    let I_dark := m63_trDarkLossCurrent q_e N_0 E_ph 0 k_B T_amb exp
    (v_oc < 0 ∧ I_rad_net - I_dark v_oc = 0) ∧
    (v_oc < v_half ∧ v_half < 0 ∧ I_dark v_half < I_rad_net) ∧
    (0 : F) < (-v_half) * (I_rad_net - I_dark v_half) := by
  have hT_amb : (0 : F) < T_amb := OrderedField.lt_trans hT_sky hT_lt
  have h_dT : (0 : F) < T_amb - T_sky := sub_pos_of_lt hT_lt
  have hqT_sky : (0 : F) < q_e * T_sky := OrderedField.mul_pos hq hT_sky
  have h_mag_pos : (0 : F) < (E_ph * (T_amb - T_sky)) / (q_e * T_sky) :=
    div_pos (OrderedField.mul_pos hEph h_dT) hqT_sky
  let v_oc := -((E_ph * (T_amb - T_sky)) / (q_e * T_sky))
  let v_half := v_oc / 2
  have hv_oc_neg : v_oc < 0 := by
    have h1 := OrderedField.add_lt_add_left h_mag_pos v_oc
    show v_oc < 0
    have h_c : v_oc + (E_ph * (T_amb - T_sky)) / (q_e * T_sky) = 0 := neg_add_cancel _
    rw [add_zero, h_c] at h1
    exact h1
  have h_qv_oc : q_e * v_oc = -((E_ph * (T_amb - T_sky)) / T_sky) := by
    show q_e * (-((E_ph * (T_amb - T_sky)) / (q_e * T_sky))) = _
    rw [mul_neg, m63_mul_div_assoc, mul_comm q_e (E_ph * (T_amb - T_sky)),
        mul_comm q_e T_sky,
        m63_mul_div_mul_cancel_right _ _ (ne_of_gt hT_sky) (ne_of_gt hq)]
  have h_arg_oc :
      (-E_ph + q_e * v_oc) / (k_B * T_amb) = (-E_ph + 0) / (k_B * T_sky) := by
    rw [h_qv_oc, add_zero]
    have h_num : -E_ph + (-((E_ph * (T_amb - T_sky)) / T_sky)) = -((E_ph * T_amb) / T_sky) := by
      have h1 : E_ph + (E_ph * (T_amb - T_sky)) / T_sky = (E_ph * T_amb) / T_sky := by
        have he : E_ph = (E_ph * T_sky) / T_sky :=
          (mul_div_cancel_right E_ph (ne_of_gt hT_sky)).symm
        calc E_ph + (E_ph * (T_amb - T_sky)) / T_sky
          _ = (E_ph * T_sky) / T_sky + (E_ph * (T_amb - T_sky)) / T_sky := by
              rw [← he]
          _ = (E_ph * T_sky + E_ph * (T_amb - T_sky)) / T_sky :=
              (m63_add_div _ _ T_sky).symm
          _ = (E_ph * T_amb) / T_sky := by
              rw [← mul_add, add_comm T_sky (T_amb - T_sky), sub_add_cancel]
      rw [← neg_add, h1]
    rw [h_num, m63_neg_div, m63_neg_div,
        m63_div_div_eq_div_mul _ (ne_of_gt hT_sky) (ne_of_gt (OrderedField.mul_pos hkB hT_amb))]
    have h_den : T_sky * (k_B * T_amb) = (k_B * T_sky) * T_amb := by
      rw [← mul_assoc T_sky k_B T_amb, mul_comm T_sky k_B]
    rw [h_den, m63_mul_div_mul_cancel_right E_ph (k_B * T_sky)
          (ne_of_gt (OrderedField.mul_pos hkB hT_sky)) (ne_of_gt hT_amb)]
  have h_oc_zero :
      m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp -
        m63_trDarkLossCurrent q_e N_0 E_ph 0 k_B T_amb exp v_oc = 0 := by
    unfold m63_trNetRadCurrent m63_trDarkLossCurrent m63_trPhotonRate
    rw [zero_mul, h_arg_oc, add_zero, add_zero, sub_self]
  have hv_half_neg : v_half < 0 := by
    have h1 := m63_div_lt_div_of_pos two_pos hv_oc_neg
    rw [div_eq_mul_inv 0 2, zero_mul] at h1
    exact h1
  have hv_oc_lt_half : v_oc < v_half := by
    apply lt_of_sub_pos
    have h_diff : v_half - v_oc = (-v_oc) / 2 := by
      show v_oc / 2 - v_oc = (-v_oc) / 2
      have h2 : v_oc = (v_oc * 2) / 2 := (mul_div_cancel_right v_oc two_ne_zero).symm
      calc v_oc / 2 - v_oc
        _ = v_oc / 2 - (v_oc * 2) / 2 := by rw [← h2]
        _ = (v_oc - (v_oc + v_oc)) / 2 := by rw [← m63_sub_div, m63_mul_two]
        _ = (-v_oc) / 2 := by
            rw [sub_eq_add_neg v_oc (v_oc + v_oc), neg_add, ← add_assoc, add_neg_cancel, zero_add]
    rw [h_diff]
    exact div_pos (neg_pos_of_neg hv_oc_neg) two_pos
  have h_dark_half_lt :
      m63_trDarkLossCurrent q_e N_0 E_ph 0 k_B T_amb exp v_half <
        m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp := by
    apply lt_of_sub_pos
    have h_sub :
        m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp -
          m63_trDarkLossCurrent q_e N_0 E_ph 0 k_B T_amb exp v_half =
        q_e * (m63_trPhotonRate N_0 E_ph k_B T_amb (q_e * v_half) exp -
               m63_trPhotonRate N_0 E_ph k_B T_sky 0 exp) := by
      unfold m63_trNetRadCurrent m63_trDarkLossCurrent
      rw [zero_mul, add_zero, ← mul_sub,
          sub_eq_add_neg (_ - m63_trPhotonRate N_0 E_ph k_B T_sky 0 exp) _,
          neg_sub, add_comm, sub_add_sub_cancel]
    rw [h_sub]
    unfold m63_trPhotonRate
    rw [← mul_sub, ← h_arg_oc]
    have h_arg_lt :
        (-E_ph + q_e * v_oc) / (k_B * T_amb) < (-E_ph + q_e * v_half) / (k_B * T_amb) := by
      apply m63_div_lt_div_of_pos (OrderedField.mul_pos hkB hT_amb)
      exact OrderedField.add_lt_add_left (mul_lt_mul_of_pos_left hv_oc_lt_half hq) (-E_ph)
    exact OrderedField.mul_pos hq
      (OrderedField.mul_pos hN0 (sub_pos_of_lt (hexp.strict_mono _ _ h_arg_lt)))
  have hP_half_pos :
      (0 : F) <
        (-v_half) *
          (m63_trNetRadCurrent q_e N_0 E_ph k_B T_amb T_sky exp -
            m63_trDarkLossCurrent q_e N_0 E_ph 0 k_B T_amb exp v_half) :=
    OrderedField.mul_pos (neg_pos_of_neg hv_half_neg) (sub_pos_of_lt h_dark_half_lt)
  exact ⟨⟨hv_oc_neg, h_oc_zero⟩, ⟨hv_oc_lt_half, hv_half_neg, h_dark_half_lt⟩, hP_half_pos⟩

/-! ### Section 63.7: 24-Hour Day-Solar + Night-Radiative Uninterrupted Power & Dark Storage Charging -/

/-- Dual-mode 24-hour solar-absorber / `8–13 μm` radiative-emitter plate equilibrium temperature
    under solar irradiance `G_sol ≥ 0`, solar absorptance `alpha_sol > 0`, TEG conductance `K_teg`,
    and radiative sky conductance `K_sky`:
    `T_plate(G_sol) = (alpha_sol * G_sol + K_teg * T_amb + K_sky * T_sky) / (K_teg + K_sky)`. -/
def m63_diurnalPlateTemp (alpha_sol G_sol K_teg K_sky T_amb T_sky : F) : F :=
  (alpha_sol * G_sol + K_teg * T_amb + K_sky * T_sky) / (K_teg + K_sky)

/-- **Theorem 63.11 (`invented_twenty_four_hour_solar_plus_cold_sky_continuous_harvesting`)**:
    **24-Hour Round-the-Clock Day-Solar + Night-Radiative Uninterrupted Power Theorem**.
    Coupling a selective dual-band solar/IR plate to an ambient fin (`T_amb`) through a Seebeck
    harvester (`alpha_S ≠ 0`, `R_int > 0`, `K_teg > 0`) with a polarity-rectifying bridge:
    1. **Polarity-Invariant Harvesting**: `0 < sq (alpha_S * (T_plate - T_amb))` and matched output
       power `0 < sq (alpha_S * (T_plate - T_amb)) / (4 * R_int)` hold **whenever `T_plate ≠ T_amb`**!
    2. **Daytime Solar Heating (`T_plate_day > T_amb`)**: when `K_sky * (T_amb - T_sky) < alpha_sol * G_sol_day`,
       `T_amb < T_plate_day` and `0 < P_day`,
    3. **Pitch-Dark Nighttime Cooling (`G_sol = 0`, `T_plate_night < T_amb`)**: when `T_sky < T_amb`,
       `T_plate_night < T_amb` and `0 < P_night`,
    4. **Sunset/Sunrise Current-Polarity Reversal**: `V_day * V_night < 0` (rectified to continuous
       unipolar DC power via `sq V_harv > 0`),
    5. **Strict Nighttime Energy Augmentation & Multi-Step 24-Hour Trajectory Positivity**:
       `dt_day * P_day < dt_day * P_day + dt_night * P_night` for `dt_day, dt_night > 0`, and for
       any `(N + 1)`-step diurnal schedule (`T_plate_seq k ≠ T_amb`, `dt_seq k > 0`), total
       harvested energy `finSum (N + 1) ...` is strictly positive! -/
theorem invented_twenty_four_hour_solar_plus_cold_sky_continuous_harvesting
    {alpha_S R_int alpha_sol G_sol_day K_teg K_sky T_amb T_sky dt_day dt_night : F}
    (h_alpha : alpha_S ≠ 0) (hR_int : (0 : F) < R_int)
    (hK_teg : (0 : F) < K_teg) (hK_sky : (0 : F) < K_sky)
    (hT_lt : T_sky < T_amb)
    (h_day_sun : K_sky * (T_amb - T_sky) < alpha_sol * G_sol_day)
    (hdt_day : (0 : F) < dt_day) (hdt_night : (0 : F) < dt_night) :
    let T_plate_day := m63_diurnalPlateTemp alpha_sol G_sol_day K_teg K_sky T_amb T_sky
    let T_plate_night := m63_diurnalPlateTemp alpha_sol 0 K_teg K_sky T_amb T_sky
    let V_day := alpha_S * (T_plate_day - T_amb)
    let V_night := alpha_S * (T_plate_night - T_amb)
    let P_day := sq V_day / (4 * R_int)
    let P_night := sq V_night / (4 * R_int)
    (∀ T_plate : F, T_plate ≠ T_amb →
      (0 : F) < sq (alpha_S * (T_plate - T_amb)) ∧
      (0 : F) < sq (alpha_S * (T_plate - T_amb)) / (4 * R_int)) ∧
    (T_amb < T_plate_day ∧ (0 : F) < P_day) ∧
    (T_plate_night < T_amb ∧ (0 : F) < P_night) ∧
    V_day * V_night < 0 ∧
    (dt_day * P_day < dt_day * P_day + dt_night * P_night ∧
      (0 : F) < dt_day * P_day + dt_night * P_night) ∧
    (∀ (N : Nat) (T_seq dt_seq : Fin (N + 1) → F),
      (∀ k, T_seq k ≠ T_amb) → (∀ k, (0 : F) < dt_seq k) →
      (0 : F) < finSum (N + 1)
        (fun k => dt_seq k * (sq (alpha_S * (T_seq k - T_amb)) / (4 * R_int)))) := by
  have h4R : (0 : F) < 4 * R_int := OrderedField.mul_pos four_pos hR_int
  have h_any_plate :
      ∀ T_plate : F, T_plate ≠ T_amb →
        (0 : F) < sq (alpha_S * (T_plate - T_amb)) ∧
        (0 : F) < sq (alpha_S * (T_plate - T_amb)) / (4 * R_int) := by
    intro T_plate h_ne
    have h_sub_ne : T_plate - T_amb ≠ 0 := fun h0 => h_ne (sub_eq_zero_iff.mp h0)
    have h_sq_pos : (0 : F) < sq (alpha_S * (T_plate - T_amb)) :=
      sq_pos_of_ne_zero (mul_ne_zero h_alpha h_sub_ne)
    exact ⟨h_sq_pos, div_pos h_sq_pos h4R⟩
  have hK_sum_pos : (0 : F) < K_teg + K_sky := add_pos hK_teg hK_sky
  have hK_sum_ne : K_teg + K_sky ≠ 0 := ne_of_gt hK_sum_pos
  have h_diurnal_diff :
      ∀ G_sol : F,
        m63_diurnalPlateTemp alpha_sol G_sol K_teg K_sky T_amb T_sky - T_amb =
          (alpha_sol * G_sol - K_sky * (T_amb - T_sky)) / (K_teg + K_sky) := by
    intro G_sol
    unfold m63_diurnalPlateTemp
    apply (eq_div_iff_mul_eq hK_sum_ne).mpr
    calc (K_teg + K_sky) *
           ((alpha_sol * G_sol + K_teg * T_amb + K_sky * T_sky) / (K_teg + K_sky) - T_amb)
      _ = (alpha_sol * G_sol + K_teg * T_amb + K_sky * T_sky) - (K_teg + K_sky) * T_amb := by
          rw [mul_sub, mul_div_cancel_left _ hK_sum_ne]
      _ = alpha_sol * G_sol + ((K_teg * T_amb + K_sky * T_sky) - (K_teg * T_amb + K_sky * T_amb)) := by
          rw [add_assoc (alpha_sol * G_sol), add_mul K_teg K_sky T_amb,
              sub_eq_add_neg (alpha_sol * G_sol + _) _, add_assoc, ← sub_eq_add_neg]
      _ = alpha_sol * G_sol - K_sky * (T_amb - T_sky) := by
          rw [← sub_add_sub_comm (K_teg * T_amb) (K_teg * T_amb) (K_sky * T_sky) (K_sky * T_amb),
              sub_self, zero_add, ← neg_sub (K_sky * T_amb) (K_sky * T_sky),
              ← mul_sub, ← sub_eq_add_neg]
  let T_plate_day := m63_diurnalPlateTemp alpha_sol G_sol_day K_teg K_sky T_amb T_sky
  let T_plate_night := m63_diurnalPlateTemp alpha_sol 0 K_teg K_sky T_amb T_sky
  have h_day_pos : (0 : F) < T_plate_day - T_amb := by
    show (0 : F) < m63_diurnalPlateTemp alpha_sol G_sol_day K_teg K_sky T_amb T_sky - T_amb
    rw [h_diurnal_diff G_sol_day]
    exact div_pos (sub_pos_of_lt h_day_sun) hK_sum_pos
  have h_day_gt : T_amb < T_plate_day := lt_of_sub_pos h_day_pos
  have hP_day_pos : (0 : F) < sq (alpha_S * (T_plate_day - T_amb)) / (4 * R_int) :=
    (h_any_plate T_plate_day (ne_of_gt h_day_gt)).2
  have h_night_neg_diff : (0 : F) < T_amb - T_plate_night := by
    have h1 : T_amb - T_plate_night = -(T_plate_night - T_amb) := (neg_sub _ _).symm
    rw [h1]
    show (0 : F) < -(m63_diurnalPlateTemp alpha_sol 0 K_teg K_sky T_amb T_sky - T_amb)
    rw [h_diurnal_diff 0, mul_zero, sub_eq_add_neg 0 _, zero_add, m63_neg_div, neg_neg]
    exact div_pos (OrderedField.mul_pos hK_sky (sub_pos_of_lt hT_lt)) hK_sum_pos
  have h_night_lt : T_plate_night < T_amb := lt_of_sub_pos h_night_neg_diff
  have hP_night_pos : (0 : F) < sq (alpha_S * (T_plate_night - T_amb)) / (4 * R_int) :=
    (h_any_plate T_plate_night (m63_ne_of_lt h_night_lt)).2
  have h_pol_flip :
      (alpha_S * (T_plate_day - T_amb)) * (alpha_S * (T_plate_night - T_amb)) < 0 := by
    have h_prod :
        (alpha_S * (T_plate_day - T_amb)) * (alpha_S * (T_plate_night - T_amb)) =
          -(sq alpha_S * ((T_plate_day - T_amb) * (T_amb - T_plate_night))) := by
      unfold sq
      rw [mul_mul_mul_comm alpha_S (T_plate_day - T_amb) alpha_S (T_plate_night - T_amb),
          ← neg_sub T_amb T_plate_night, mul_neg, mul_neg]
    rw [h_prod]
    have h_pos_inner :
        (0 : F) < sq alpha_S * ((T_plate_day - T_amb) * (T_amb - T_plate_night)) :=
      OrderedField.mul_pos (sq_pos_of_ne_zero h_alpha)
        (OrderedField.mul_pos h_day_pos h_night_neg_diff)
    have h1 := OrderedField.add_lt_add_left h_pos_inner
      (-(sq alpha_S * ((T_plate_day - T_amb) * (T_amb - T_plate_night))))
    rw [add_zero, neg_add_cancel] at h1
    exact h1
  let P_day := sq (alpha_S * (T_plate_day - T_amb)) / (4 * R_int)
  let P_night := sq (alpha_S * (T_plate_night - T_amb)) / (4 * R_int)
  have hE_day : (0 : F) < dt_day * P_day := OrderedField.mul_pos hdt_day hP_day_pos
  have hE_night : (0 : F) < dt_night * P_night := OrderedField.mul_pos hdt_night hP_night_pos
  have hE_aug : dt_day * P_day < dt_day * P_day + dt_night * P_night := by
    have h1 := OrderedField.add_lt_add_left hE_night (dt_day * P_day)
    rw [add_zero] at h1
    exact h1
  have hE_tot : (0 : F) < dt_day * P_day + dt_night * P_night := add_pos hE_day hE_night
  have h_traj :
      ∀ (N : Nat) (T_seq dt_seq : Fin (N + 1) → F),
        (∀ k, T_seq k ≠ T_amb) → (∀ k, (0 : F) < dt_seq k) →
        (0 : F) < finSum (N + 1)
          (fun k => dt_seq k * (sq (alpha_S * (T_seq k - T_amb)) / (4 * R_int))) := by
    intro N T_seq dt_seq hT_ne hdt_pos
    apply finSum_pos_of_pos_at (N + 1)
      (fun k => dt_seq k * (sq (alpha_S * (T_seq k - T_amb)) / (4 * R_int)))
      (fun k => le_of_lt (OrderedField.mul_pos (hdt_pos k) (h_any_plate (T_seq k) (hT_ne k)).2))
      (lastFin N)
      (OrderedField.mul_pos (hdt_pos (lastFin N))
        (h_any_plate (T_seq (lastFin N)) (hT_ne (lastFin N))).2)
  exact ⟨h_any_plate, ⟨h_day_gt, hP_day_pos⟩, ⟨h_night_lt, hP_night_pos⟩,
         h_pol_flip, ⟨hE_aug, hE_tot⟩, h_traj⟩

/-- **Theorem 63.12 (`invented_nighttime_cold_sky_supercapacitor_dark_charging_conservation`)**:
    **Nighttime Cold-Sky Array Implicit-Midpoint Supercapacitor Dark-Charging Theorem**.
    Driving an energy-storage supercapacitor (`C_store > 0`, initial voltage `0 ≤ v0 < V_arr_dark`)
    in complete nighttime darkness from an `8–13 μm` radiative cold-sky array (`V_arr_dark > 0`,
    internal resistance `R_arr > 0`) over dark step `dt_night > 0` via implicit-midpoint dynamics:
    1. Exact discrete KCL (`C_store * (v1 - v0) = dt_night * I_chg`) and midpoint KVL
       (`V_arr_dark - (v1 + v0) / 2 = R_arr * I_chg`),
    2. Strict nighttime voltage rise `v0 < v1` and midpoint bracket `v0 < (v1 + v0) / 2 < V_arr_dark`,
    3. Exact discrete First-Law energy conservation (zero numerical drift!):
       `((C_store * v1^2) / 2 - (C_store * v0^2) / 2) + dt_night * (R_arr * I_chg^2) = dt_night * (V_arr_dark * I_chg)`,
    4. Strictly positive electrical energy `0 < (C_store * v1^2) / 2 - (C_store * v0^2) / 2`
       accumulated into the supercapacitor in pitch darkness! -/
theorem invented_nighttime_cold_sky_supercapacitor_dark_charging_conservation
    {V_arr_dark R_arr C_store dt_night v0 : F}
    (hR : (0 : F) < R_arr) (hC : (0 : F) < C_store) (hdt : (0 : F) < dt_night)
    (hv0_nn : (0 : F) ≤ v0) (hv0_lt : v0 < V_arr_dark) :
    let D_chg := 2 * (R_arr * C_store) + dt_night
    let I_chg := ((2 * C_store) * (V_arr_dark - v0)) / D_chg
    let v1 := v0 + ((2 * dt_night) * (V_arr_dark - v0)) / D_chg
    let dE_cap := (C_store * sq v1) / 2 - (C_store * sq v0) / 2
    C_store * (v1 - v0) = dt_night * I_chg ∧
    V_arr_dark - (v1 + v0) / 2 = R_arr * I_chg ∧
    (v0 < v1 ∧ (v1 + v0) / 2 < V_arr_dark) ∧
    dE_cap + dt_night * (R_arr * sq I_chg) = dt_night * (V_arr_dark * I_chg) ∧
    (0 : F) < dE_cap := by
  let D_chg := 2 * (R_arr * C_store) + dt_night
  have hD_pos : (0 : F) < D_chg :=
    add_pos (OrderedField.mul_pos two_pos (OrderedField.mul_pos hR hC)) hdt
  have hD_ne : D_chg ≠ 0 := ne_of_gt hD_pos
  let I_chg := ((2 * C_store) * (V_arr_dark - v0)) / D_chg
  let v1 := v0 + ((2 * dt_night) * (V_arr_dark - v0)) / D_chg
  have h_dv : v1 - v0 = ((2 * dt_night) * (V_arr_dark - v0)) / D_chg := by
    show (v0 + ((2 * dt_night) * (V_arr_dark - v0)) / D_chg) - v0 = _
    rw [add_comm v0 _, add_sub_cancel]
  have h_kcl : C_store * (v1 - v0) = dt_night * I_chg := by
    rw [h_dv]
    unfold I_chg
    rw [m63_mul_div_assoc, m63_mul_div_assoc]
    have hc : C_store * (2 * dt_night) = dt_night * (2 * C_store) := by
      rw [← mul_assoc C_store 2 dt_night, mul_comm C_store 2, mul_comm (2 * C_store) dt_night]
    rw [← mul_assoc C_store (2 * dt_night) (V_arr_dark - v0),
        ← mul_assoc dt_night (2 * C_store) (V_arr_dark - v0), hc]
  have h_mid : (v1 + v0) / 2 = v0 + (dt_night * (V_arr_dark - v0)) / D_chg := by
    show ((v0 + ((2 * dt_night) * (V_arr_dark - v0)) / D_chg) + v0) / 2 = _
    have h_sum :
        (v0 + ((2 * dt_night) * (V_arr_dark - v0)) / D_chg) + v0 =
          2 * (v0 + (dt_night * (V_arr_dark - v0)) / D_chg) := by
      calc (v0 + ((2 * dt_night) * (V_arr_dark - v0)) / D_chg) + v0
        _ = (v0 + v0) + (2 * (dt_night * (V_arr_dark - v0))) / D_chg := by
            rw [add_comm v0 (((2 * dt_night) * (V_arr_dark - v0)) / D_chg),
                add_assoc, add_comm (((2 * dt_night) * (V_arr_dark - v0)) / D_chg) (v0 + v0),
                mul_assoc 2 dt_night (V_arr_dark - v0)]
        _ = 2 * v0 + 2 * ((dt_night * (V_arr_dark - v0)) / D_chg) := by
            rw [← m63_two_mul v0, m63_mul_div_assoc]
        _ = 2 * (v0 + (dt_night * (V_arr_dark - v0)) / D_chg) := (mul_add 2 _ _).symm
    rw [h_sum, mul_comm 2 _, mul_div_cancel_right _ two_ne_zero]
  have h_kvl : V_arr_dark - (v1 + v0) / 2 = R_arr * I_chg := by
    rw [h_mid]
    have h_sub :
        V_arr_dark - (v0 + (dt_night * (V_arr_dark - v0)) / D_chg) =
          (V_arr_dark - v0) - (dt_night * (V_arr_dark - v0)) / D_chg := by
      rw [sub_eq_add_neg V_arr_dark (v0 + _), neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [h_sub]
    unfold I_chg
    rw [m63_mul_div_assoc]
    apply (eq_div_iff_mul_eq hD_ne).mpr
    calc D_chg * ((V_arr_dark - v0) - (dt_night * (V_arr_dark - v0)) / D_chg)
      _ = D_chg * (V_arr_dark - v0) - D_chg * ((dt_night * (V_arr_dark - v0)) / D_chg) :=
          mul_sub D_chg _ _
      _ = ((2 * (R_arr * C_store)) * (V_arr_dark - v0) + dt_night * (V_arr_dark - v0)) -
            dt_night * (V_arr_dark - v0) := by
          rw [mul_div_cancel_left _ hD_ne]
          show (2 * (R_arr * C_store) + dt_night) * (V_arr_dark - v0) - _ = _
          rw [add_mul]
      _ = R_arr * ((2 * C_store) * (V_arr_dark - v0)) := by
          rw [add_sub_cancel, ← mul_assoc 2 R_arr C_store, mul_comm 2 R_arr,
              mul_assoc R_arr 2 C_store, mul_assoc R_arr (2 * C_store) _]
  have h_dV_pos : (0 : F) < V_arr_dark - v0 := sub_pos_of_lt hv0_lt
  have hI_pos : (0 : F) < I_chg :=
    div_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hC) h_dV_pos) hD_pos
  have hv0_lt_v1 : v0 < v1 := by
    apply lt_of_sub_pos
    rw [h_dv]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hdt) h_dV_pos) hD_pos
  have h_mid_lt : (v1 + v0) / 2 < V_arr_dark := by
    apply lt_of_sub_pos
    rw [h_kvl]
    exact OrderedField.mul_pos hR hI_pos
  have h_dE_eq :
      (C_store * sq v1) / 2 - (C_store * sq v0) / 2 =
        (dt_night * I_chg) * ((v1 + v0) / 2) := by
    rw [midpoint_quadratic_diff C_store v1 v0, h_kcl]
  have h_cons :
      ((C_store * sq v1) / 2 - (C_store * sq v0) / 2) + dt_night * (R_arr * sq I_chg) =
        dt_night * (V_arr_dark * I_chg) := by
    rw [h_dE_eq]
    have h_r :
        dt_night * (R_arr * sq I_chg) = (dt_night * I_chg) * (R_arr * I_chg) := by
      unfold sq
      rw [← mul_assoc R_arr I_chg I_chg, mul_comm (R_arr * I_chg) I_chg,
          ← mul_assoc dt_night I_chg (R_arr * I_chg)]
    rw [h_r, ← mul_add, ← h_kvl, add_comm ((v1 + v0) / 2) _, sub_add_cancel,
        mul_assoc dt_night I_chg V_arr_dark, mul_comm I_chg V_arr_dark]
  have h_mid_pos : (0 : F) < (v1 + v0) / 2 := by
    rw [h_mid]
    exact add_pos_of_nonneg_of_pos hv0_nn
      (div_pos (OrderedField.mul_pos hdt h_dV_pos) hD_pos)
  have h_dE_pos : (0 : F) < (C_store * sq v1) / 2 - (C_store * sq v0) / 2 := by
    rw [h_dE_eq]
    exact OrderedField.mul_pos (OrderedField.mul_pos hdt hI_pos) h_mid_pos
  exact ⟨h_kcl, h_kvl, ⟨hv0_lt_v1, h_mid_lt⟩, h_cons, h_dE_pos⟩

end FuelFreeRadiativeColdSkyNighttimePowerEngineModule
