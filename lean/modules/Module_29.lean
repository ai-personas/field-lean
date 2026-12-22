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

private theorem m26_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

theorem m26_eq_neg_iff_add_eq_zero {a b : F} : a = -b ↔ a + b = 0 := by
  constructor
  · intro h
    rw [h]
    exact neg_add_cancel b
  · intro h
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero h

private theorem m26_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0 := by
  have h := OrderedField.add_lt_add_left hx (-x)
  rw [add_zero, neg_add_cancel] at h
  exact h

private theorem m26_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m26_mul_two (x : F) : x * 2 = x + x := by
  show x * (1 + 1) = x + x
  rw [mul_add, mul_one]

private theorem m26_two_mul (x : F) : 2 * x = x + x := by
  rw [mul_comm, m26_mul_two]

private theorem m26_two_mul_two : (2 : F) * 2 = 4 := by
  show (1 + 1 : F) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add (1 + 1 : F) 1 1, mul_one]

private theorem m26_half_add_half (x : F) : x / 2 + x / 2 = x := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [add_mul, div_mul_cancel x two_ne_zero, m26_mul_two]

private theorem m26_sq_sub_sq (x y : F) : sq x - sq y = (x - y) * (x + y) := by
  unfold sq
  apply Eq.symm
  calc (x - y) * (x + y)
    _ = (x - y) * x + (x - y) * y := mul_add (x - y) x y
    _ = (x * x - y * x) + (x * y - y * y) := by rw [sub_mul, sub_mul]
    _ = (x * x - x * y) + (x * y - y * y) := by rw [mul_comm y x]
    _ = x * x - y * y := sub_add_sub_cancel (x * x) (x * y) (y * y)

theorem m26_sub_sub_cancel_mid (a b c d : F) :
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

theorem m26_te_heat_diff (dt Pi_H Pi_C G_th R T_H T_C i : F) :
    teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i =
      dt * ((Pi_H - Pi_C) * i - R * sq i) := by
  unfold teHeatHot teHeatCold
  rw [← mul_sub, m26_sub_sub_cancel_mid, m26_half_add_half, ← sub_mul]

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
    rw [m26_te_heat_diff, h_vi, ← mul_add,
        sub_add_sub_cancel ((Pi_H - Pi_C) * i) (R * sq i) ((alpha_S * (T_H - T_C)) * i),
        ← sub_mul]
  refine ⟨h_res, ?_⟩
  intro hdt hi
  constructor
  · intro h_bal
    have h_sum0 :
        (teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i) +
          dt * (teVoltage R alpha_S T_H T_C i * i) = 0 :=
      m26_eq_neg_iff_add_eq_zero.mp h_bal
    rw [h_res] at h_sum0
    have h_prod0 : (Pi_H - Pi_C - alpha_S * (T_H - T_C)) * i = 0 := by
      apply m26_eq_of_mul_left_cancel hdt
      rw [h_sum0, mul_zero]
    have h_diff0 : Pi_H - Pi_C - alpha_S * (T_H - T_C) = 0 := by
      apply eq_of_mul_right_cancel hi
      rw [h_prod0, zero_mul]
    exact sub_eq_zero_iff.mp h_diff0
  · intro h_kelvin1
    apply m26_eq_neg_iff_add_eq_zero.mpr
    rw [h_res, sub_eq_zero_iff.mpr h_kelvin1, zero_mul, mul_zero]

/-- Unconditional First-Law thermoelectric energy balance (`Q_H - Q_C = W_gen`) for ALL `dt` and `i`
    whenever Lord Kelvin's First Relation `Pi_H - Pi_C = alpha_S * (T_H - T_C)` holds. -/
theorem m26_first_law_of_kelvin_first
    {Pi_H Pi_C alpha_S T_H T_C : F} (dt G_th R i : F)
    (h_k1 : Pi_H - Pi_C = alpha_S * (T_H - T_C)) :
    teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i =
      -(dt * (teVoltage R alpha_S T_H T_C i * i)) := by
  apply m26_eq_neg_iff_add_eq_zero.mpr
  have h_res := (emergent_kelvin_first_relation_iff dt Pi_H Pi_C G_th R alpha_S T_H T_C i).1
  rw [h_res, sub_eq_zero_iff.mpr h_k1, zero_mul, mul_zero]

theorem m26_div_left_mul_two_prod {T_C T_H : F} (X : F) (hTC : T_C ≠ 0) :
    (X / T_C) * (2 * (T_C * T_H)) = (X * 2) * T_H := by
  calc (X / T_C) * (2 * (T_C * T_H))
    _ = (X / T_C) * (T_C * (2 * T_H)) := by
        rw [← mul_assoc 2 T_C T_H, mul_comm 2 T_C, mul_assoc T_C 2 T_H]
    _ = ((X / T_C) * T_C) * (2 * T_H) := (mul_assoc (X / T_C) T_C (2 * T_H)).symm
    _ = X * (2 * T_H) := by rw [div_mul_cancel X hTC]
    _ = (X * 2) * T_H := (mul_assoc X 2 T_H).symm

theorem m26_div_right_mul_two_prod {T_C T_H : F} (Y : F) (hTH : T_H ≠ 0) :
    (Y / T_H) * (2 * (T_C * T_H)) = (Y * 2) * T_C := by
  calc (Y / T_H) * (2 * (T_C * T_H))
    _ = (Y / T_H) * (T_H * (2 * T_C)) := by
        rw [mul_comm T_C T_H, ← mul_assoc 2 T_H T_C, mul_comm 2 T_H, mul_assoc T_H 2 T_C]
    _ = ((Y / T_H) * T_H) * (2 * T_C) := (mul_assoc (Y / T_H) T_H (2 * T_C)).symm
    _ = Y * (2 * T_C) := by rw [div_mul_cancel Y hTH]
    _ = (Y * 2) * T_C := (mul_assoc Y 2 T_C).symm

theorem m26_add_sub_sub_rearrange (p q r s : F) :
    (p + q) - (r - s) = (p - r) + (q + s) := by
  calc (p + q) - (r - s)
    _ = (p + q) + ((-r) + s) := by
        rw [sub_eq_add_neg (p + q) (r - s), sub_eq_add_neg r s, neg_add r (-s), neg_neg]
    _ = (p + (-r)) + (q + s) := add_add_add_comm p q (-r) s
    _ = (p - r) + (q + s) := by rw [← sub_eq_add_neg p r]

/-- Master denominator-cleared thermoelectric entropy polynomial identity for arbitrary `Pi_H, Pi_C`:
    `teEntropyUniv * (2 * (T_C * T_H)) = dt * ((2 * ((Pi_C * T_H - Pi_H * T_C) * i) + 2 * (G_th * sq (T_H - T_C))) + (R * sq i) * (T_H + T_C))`. -/
theorem m26_te_entropy_mul_two_prod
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
        rw [m26_div_left_mul_two_prod _ hTC, m26_div_right_mul_two_prod _ hTH]
    _ = (dt * ((a + g) * 2 + j)) * T_H - (dt * ((b + g) * 2 - j)) * T_C := by
        rw [hQC2, hQH2]
    _ = dt * (((a + g) * 2 + j) * T_H - ((b + g) * 2 - j) * T_C) := by
        rw [mul_assoc dt _ T_H, mul_assoc dt _ T_C, ← mul_sub]
    _ = dt * ((((a + g) * 2) * T_H + j * T_H) - (((b + g) * 2) * T_C - j * T_C)) := by
        rw [add_mul ((a + g) * 2) j T_H, sub_mul ((b + g) * 2) j T_C]
    _ = dt * ((((a + g) * 2) * T_H - ((b + g) * 2) * T_C) + (j * T_H + j * T_C)) := by
        rw [m26_add_sub_sub_rearrange]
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
    rw [m26_te_entropy_mul_two_prod dt Pi_H Pi_C G_th R T_H T_C i hTC_ne hTH_ne,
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
  exact add_nonneg (m26_div_nonneg h_j_num_nn hDen_pos) (m26_div_nonneg h_f_num_nn hProd_pos)

/-- Strict positivity of thermoelectric universe entropy production (`0 < teEntropyUniv`) under
    Lord Kelvin's Second Relation whenever `0 < dt` and either Ohmic dissipation (`0 < R ∧ i ≠ 0`)
    or Fourier thermal-shunt conduction (`0 < G_th ∧ T_H ≠ T_C`) is active. -/
theorem m26_te_entropy_strict_pos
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
    m26_div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hdt_nn hR) (sq_nonneg i)) (le_of_lt hT_sum_pos))
      hDen_pos
  have h_f_nn : (0 : F) ≤ (dt * G_th * sq (T_H - T_C)) / (T_C * T_H) :=
    m26_div_nonneg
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
    Out-of-the-Blue Constructive Clausius-Demon Necessity Proof of Lord Kelvin's Second Relation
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
          rw [m26_two_mul (M * i_demon), h_joule_rew, h_Di]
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
    rw [m26_te_entropy_mul_two_prod dt Pi_H Pi_C 0 R T_H T_C i_demon hTC_ne hTH_ne,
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
  exact m26_neg_lt_zero_of_pos (div_pos h_num_pos hFullDen_pos)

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
    (m26_first_law_of_kelvin_first dt G_th R i h_k1).symm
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
      m26_te_entropy_strict_pos hPiH hPiC hTH hTC hdt_pos hR hG h_act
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
    apply m26_eq_of_mul_left_cancel hdT_ne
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
      m26_te_entropy_strict_pos hPiH hPiC hTH hTC hdt_pos hR hG h_act_full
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
    rw [m26_sq_sub_sq A (R * i + A)]
    have h_diff : A - (R * i + A) = -(R * i) := by
      rw [sub_eq_add_neg A (R * i + A), neg_add, add_comm (-(R * i)) (-A),
          ← add_assoc A (-A) (-(R * i)), add_neg_cancel, zero_add]
    have h_sum : A + (R * i + A) = R * i + A * 2 := by
      rw [add_comm (R * i) A, ← add_assoc A A (R * i), add_comm (A + A) (R * i),
          ← m26_mul_two A]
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
    exact mul_nonneg hdt (m26_div_nonneg (mul_nonneg (le_of_lt hR) (sq_nonneg _)) two_pos)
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
        have hlt := m26_neg_lt_zero_of_pos hm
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
  exact m26_div_nonneg h_bracket_nn hG_pos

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
          _ = ((2 * 2) * R) * R := by rw [← m26_two_mul_two]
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
          div_mul_cancel (sq E) h4R_ne, h_4R_sq, m26_sq_sub_sq E ((2 * R) * j - E)]
      have h_sum : E + ((2 * R) * j - E) = (2 * R) * j := by
        rw [add_comm E ((2 * R) * j - E), sub_add_cancel]
      have h_diff : E - ((2 * R) * j - E) = -(2 * (R * j - E)) := by
        calc E - ((2 * R) * j - E)
          _ = E + (-((2 * R) * j - E)) := sub_eq_add_neg _ _
          _ = E + (E - (2 * R) * j) := by rw [neg_sub]
          _ = (E + E) - (2 * R) * j := by
              rw [sub_eq_add_neg E ((2 * R) * j), ← add_assoc E E _, ← sub_eq_add_neg]
          _ = 2 * E - 2 * (R * j) := by rw [← m26_two_mul E, mul_assoc 2 R j]
          _ = 2 * (E - R * j) := (mul_sub 2 E (R * j)).symm
          _ = 2 * (-(R * j - E)) := by rw [neg_sub]
          _ = -(2 * (R * j - E)) := mul_neg 2 (R * j - E)
      rw [h_sum, h_diff, neg_mul, neg_mul]
      have h_p : ((R * j - E) * j) * (4 * R) = (2 * (R * j - E)) * ((2 * R) * j) := by
        calc ((R * j - E) * j) * (4 * R)
          _ = ((R * j - E) * j) * ((2 * 2) * R) := by rw [← m26_two_mul_two]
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
      _ = E / 2 - (E / 2 + E / 2) := by rw [m26_half_add_half E]
      _ = (E / 2 + (-(E / 2))) + (-(E / 2)) := by
          rw [sub_eq_add_neg, neg_add, ← add_assoc]
      _ = -(E / 2) := by rw [add_neg_cancel, zero_add]
  exact ⟨h_id, h_le, ⟨h_att, h_vmp⟩⟩

end ThermoelectricKelvinOnsagerCarnotModule
