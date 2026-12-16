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
