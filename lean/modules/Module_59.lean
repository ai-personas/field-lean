/-! ## Module 59: Invented Multi-Order Palindromic `[+1, -2, +1]` & Binomial `[+1, -3, +3, -1]` Chopper-CDS Precision Sensor Readout & Half-Width Dummy-Switch Charge-Injection Annihilation (`Init`-Only, Zero `Classical.choice`) -/

section ZeroDriftChopperAutoZeroInstrumentationSensorModule

variable {F : Type u} [OrderedField F]

/-- Local field numerals `3`, `5`, `8`, `16`, `24`, `64` built purely from `1`, `2`, `4`. -/
def m59_three : F := (2 : F) + 1
def m59_five : F := (4 : F) + 1
def m59_eight : F := (4 : F) + 4
def m59_sixteen : F := ((4 : F) + 4) + (4 + 4)
def m59_twentyfour : F := (((4 : F) + 4) + (4 + 4)) + (4 + 4)
def m59_sixtyfour : F := ((4 : F) + 4) * (4 + 4)

theorem m59_two_add_two : (2 : F) + 2 = 4 := rfl

theorem m59_three_pos : (0 : F) < m59_three :=
  add_pos two_pos OrderedField.zero_lt_one

theorem m59_eight_pos : (0 : F) < m59_eight :=
  add_pos four_pos four_pos

theorem m59_sixteen_pos : (0 : F) < m59_sixteen :=
  add_pos m59_eight_pos m59_eight_pos

theorem m59_twentyfour_pos : (0 : F) < m59_twentyfour :=
  add_pos m59_sixteen_pos m59_eight_pos

theorem m59_sixtyfour_pos : (0 : F) < m59_sixtyfour :=
  OrderedField.mul_pos m59_eight_pos m59_eight_pos

private theorem m59_four_ne_zero : (4 : F) ≠ 0 := ne_of_gt four_pos
theorem m59_eight_ne_zero : (m59_eight : F) ≠ 0 := ne_of_gt m59_eight_pos
theorem m59_sixteen_ne_zero : (m59_sixteen : F) ≠ 0 := ne_of_gt m59_sixteen_pos
theorem m59_twentyfour_ne_zero : (m59_twentyfour : F) ≠ 0 := ne_of_gt m59_twentyfour_pos
theorem m59_sixtyfour_ne_zero : (m59_sixtyfour : F) ≠ 0 := ne_of_gt m59_sixtyfour_pos

/-- Realistic degree-2 op-amp + thermocouple front-end offset and thermal/flicker drift trajectory:
    `v_err(t) = V_os + alpha1 * t + alpha2 * t^2`. -/
def m59_opampDrift (V_os alpha1 alpha2 t : F) : F :=
  V_os + alpha1 * t + alpha2 * sq t

/-- Single chopper-modulated front-end output sample at polarity `pol ∈ {+1, -1}` and gain `G_amp`:
    `y = G_amp * (pol * v_sig + v_err)`. -/
def m59_chopSample (G_amp pol v_sig v_err : F) : F :=
  G_amp * (pol * v_sig + v_err)

/-- Standard 2-phase `[+1, -1]` chopper-stabilized / CDS sensor estimate:
    `v_est = (y0 - y1) / (2 * G_amp)`. -/
def m59_twoPhaseEstimate (G_amp y0 y1 : F) : F :=
  (y0 - y1) / (2 * G_amp)

/-- Invented 3-phase palindromic `[+1, -2, +1]` switched-capacitor chopper-CDS sensor estimate
    using binary-weighted sampling capacitors `(C_s, 2 C_s, C_s)` and polarities `[+1, -1, +1]`:
    `v_est = (y0 - 2 * y1 + y2) / (4 * G_amp)`. -/
def m59_palindromicThreePhaseEstimate (G_amp y0 y1 y2 : F) : F :=
  ((y0 - 2 * y1) + y2) / (4 * G_amp)

/-- Invented 4-phase binomial `[+1, -3, +3, -1]` curvature-cancelling chopper-CDS sensor estimate
    using capacitor weights `(C_s, 3 C_s, 3 C_s, C_s)` and polarities `[+1, -1, +1, -1]`:
    `v_est = (y0 - 3 * y1 + 3 * y2 - y3) / (8 * G_amp)`. -/
def m59_binomialFourPhaseEstimate (G_amp y0 y1 y2 y3 : F) : F :=
  (((y0 - m59_three * y1) + m59_three * y2) - y3) / (m59_eight * G_amp)

private theorem m59_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem m59_sq_add (a b : F) : sq (a + b) = (sq a + 2 * (a * b)) + sq b := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = ((a * a + a * b) + a * b) + b * b := (add_assoc (a * a + a * b) (a * b) (b * b)).symm
    _ = (a * a + (a * b + a * b)) + b * b := by rw [add_assoc (a * a) (a * b) (a * b)]
    _ = (a * a + 2 * (a * b)) + b * b := by rw [← m59_two_mul (a * b)]

theorem m59_four_mul_eq_two_two (x : F) : (4 : F) * x = (x + 2 * x) + x := by
  have h4 : (4 : F) * x = 2 * x + 2 * x := by
    calc (4 : F) * x
      _ = ((2 : F) + 2) * x := rfl
      _ = (2 : F) * x + (2 : F) * x := add_mul 2 2 x
  rw [h4]
  calc (2 : F) * x + (2 : F) * x
    _ = (x + x) + (x + x) := by rw [m59_two_mul x]
    _ = ((x + x) + x) + x := (add_assoc (x + x) x x).symm
    _ = (x + (x + x)) + x := by rw [add_assoc x x x]
    _ = (x + 2 * x) + x := by rw [← m59_two_mul x]

/-- Exact second finite difference of `m59_opampDrift`:
    `v_err(t0) - 2 * v_err(t0 + dt) + v_err(t0 + 2*dt) = 2 * alpha2 * dt^2`
    (both `V_os` AND `alpha1 * t` cancel identically for every `t0` and `dt`!). -/
theorem m59_second_diff_drift_exact (V_os alpha1 alpha2 t0 dt : F) :
    (m59_opampDrift V_os alpha1 alpha2 t0 -
      2 * m59_opampDrift V_os alpha1 alpha2 (t0 + dt)) +
      m59_opampDrift V_os alpha1 alpha2 (t0 + 2 * dt) =
    2 * (alpha2 * sq dt) := by
  unfold m59_opampDrift
  have h_const : (V_os - 2 * V_os) + V_os = 0 := by
    rw [m59_two_mul V_os, sub_eq_add_neg V_os (V_os + V_os), neg_add,
        ← add_assoc V_os (-V_os) (-V_os), add_neg_cancel, zero_add, neg_add_cancel]
  have h_lin : (alpha1 * t0 - 2 * (alpha1 * (t0 + dt))) + alpha1 * (t0 + 2 * dt) = 0 := by
    have ha : 2 * (alpha1 * (t0 + dt)) = (alpha1 * t0 + alpha1 * t0) + (alpha1 * dt + alpha1 * dt) := by
      rw [mul_add alpha1 t0 dt, m59_two_mul (alpha1 * t0 + alpha1 * dt),
          add_add_add_comm (alpha1 * t0) (alpha1 * dt) (alpha1 * t0) (alpha1 * dt)]
    have hb : alpha1 * (t0 + 2 * dt) = alpha1 * t0 + (alpha1 * dt + alpha1 * dt) := by
      rw [mul_add alpha1 t0 (2 * dt), m59_two_mul dt, mul_add alpha1 dt dt]
    rw [ha, hb]
    calc (alpha1 * t0 - ((alpha1 * t0 + alpha1 * t0) + (alpha1 * dt + alpha1 * dt))) +
           (alpha1 * t0 + (alpha1 * dt + alpha1 * dt))
      _ = ((alpha1 * t0 + alpha1 * t0) + (alpha1 * dt + alpha1 * dt)) -
           ((alpha1 * t0 + alpha1 * t0) + (alpha1 * dt + alpha1 * dt)) := by
          rw [sub_eq_add_neg, add_comm (alpha1 * t0) (- _),
              add_assoc (- _) (alpha1 * t0) _, ← add_assoc (alpha1 * t0) (alpha1 * t0) _,
              add_comm (- _) _, ← sub_eq_add_neg]
      _ = 0 := sub_self _
  have h_quad : (alpha2 * sq t0 - 2 * (alpha2 * sq (t0 + dt))) + alpha2 * sq (t0 + 2 * dt) =
      2 * (alpha2 * sq dt) := by
    have hsq1 : sq (t0 + dt) = (sq t0 + 2 * (t0 * dt)) + sq dt := m59_sq_add t0 dt
    have hsq2 : sq (t0 + 2 * dt) = (sq t0 + 2 * (2 * (t0 * dt))) + 4 * sq dt := by
      rw [m59_sq_add t0 (2 * dt)]
      have hmid : t0 * (2 * dt) = 2 * (t0 * dt) := by
        rw [← mul_assoc t0 2 dt, mul_comm t0 2, mul_assoc 2 t0 dt]
      have hend : sq (2 * dt) = 4 * sq dt := by
        unfold sq
        calc (2 * dt) * (2 * dt)
          _ = ((2 : F) * 2) * (dt * dt) := mul_mul_mul_comm 2 dt 2 dt
          _ = 4 * (dt * dt) := by rw [m59_two_mul 2, m59_two_add_two]
      rw [hmid, hend]
    rw [hsq1, hsq2]
    have hexp :
        (alpha2 * sq t0 - 2 * (alpha2 * ((sq t0 + 2 * (t0 * dt)) + sq dt))) +
          alpha2 * ((sq t0 + 2 * (2 * (t0 * dt))) + 4 * sq dt) =
        alpha2 * (((sq t0 - 2 * ((sq t0 + 2 * (t0 * dt)) + sq dt)) +
          ((sq t0 + 2 * (2 * (t0 * dt))) + 4 * sq dt))) := by
      rw [mul_add alpha2 (sq t0 - _) _, mul_sub alpha2 (sq t0) _,
          ← mul_assoc 2 alpha2 _, mul_comm 2 alpha2, mul_assoc alpha2 2 _]
    have hinner :
        (sq t0 - 2 * ((sq t0 + 2 * (t0 * dt)) + sq dt)) +
          ((sq t0 + 2 * (2 * (t0 * dt))) + 4 * sq dt) = 2 * sq dt := by
      have hA : 2 * ((sq t0 + 2 * (t0 * dt)) + sq dt) =
          ((sq t0 + sq t0) + 2 * (2 * (t0 * dt))) + 2 * sq dt := by
        rw [mul_add 2 (sq t0 + 2 * (t0 * dt)) (sq dt),
            mul_add 2 (sq t0) (2 * (t0 * dt)), m59_two_mul (sq t0)]
      have hB : (4 : F) * sq dt = 2 * sq dt + 2 * sq dt := by
        rw [← m59_two_add_two, add_mul 2 2 (sq dt)]
      rw [hA, hB]
      have hX : sq t0 + (sq t0 + 2 * (2 * (t0 * dt))) =
          (sq t0 + sq t0) + 2 * (2 * (t0 * dt)) :=
        (add_assoc (sq t0) (sq t0) _).symm
      have h_cancel_left : ∀ U V : F, (U + V) - U = V := by
        intro U V
        rw [add_comm U V]
        exact add_sub_cancel V U
      calc (sq t0 - (((sq t0 + sq t0) + 2 * (2 * (t0 * dt))) + 2 * sq dt)) +
             ((sq t0 + 2 * (2 * (t0 * dt))) + (2 * sq dt + 2 * sq dt))
        _ = (sq t0 + ((sq t0 + 2 * (2 * (t0 * dt))) + (2 * sq dt + 2 * sq dt))) -
             (((sq t0 + sq t0) + 2 * (2 * (t0 * dt))) + 2 * sq dt) := by
            rw [sub_eq_add_neg, add_comm (sq t0) (- _), add_assoc (- _) (sq t0) _,
                add_comm (- _) _, ← sub_eq_add_neg]
        _ = ((((sq t0 + sq t0) + 2 * (2 * (t0 * dt))) + 2 * sq dt) + 2 * sq dt) -
             (((sq t0 + sq t0) + 2 * (2 * (t0 * dt))) + 2 * sq dt) := by
            rw [← add_assoc (sq t0) (sq t0 + 2 * (2 * (t0 * dt))) _, hX,
                ← add_assoc ((sq t0 + sq t0) + 2 * (2 * (t0 * dt))) (2 * sq dt) (2 * sq dt)]
        _ = 2 * sq dt := h_cancel_left _ (2 * sq dt)
    rw [hexp, hinner, ← mul_assoc alpha2 2 (sq dt), mul_comm alpha2 2, mul_assoc 2 alpha2 (sq dt)]
  have h_split :
      ((V_os + alpha1 * t0 + alpha2 * sq t0) -
        2 * (V_os + alpha1 * (t0 + dt) + alpha2 * sq (t0 + dt))) +
        (V_os + alpha1 * (t0 + 2 * dt) + alpha2 * sq (t0 + 2 * dt)) =
      (((V_os - 2 * V_os) + V_os) +
        ((alpha1 * t0 - 2 * (alpha1 * (t0 + dt))) + alpha1 * (t0 + 2 * dt))) +
        ((alpha2 * sq t0 - 2 * (alpha2 * sq (t0 + dt))) + alpha2 * sq (t0 + 2 * dt)) := by
    rw [mul_add 2 (V_os + alpha1 * (t0 + dt)) (alpha2 * sq (t0 + dt)),
        mul_add 2 V_os (alpha1 * (t0 + dt))]
    rw [← sub_add_sub_comm (V_os + alpha1 * t0) (2 * V_os + 2 * (alpha1 * (t0 + dt)))
          (alpha2 * sq t0) (2 * (alpha2 * sq (t0 + dt)))]
    rw [← sub_add_sub_comm V_os (2 * V_os) (alpha1 * t0) (2 * (alpha1 * (t0 + dt)))]
    rw [add_add_add_comm
          ((V_os - 2 * V_os) + (alpha1 * t0 - 2 * (alpha1 * (t0 + dt))))
          (alpha2 * sq t0 - 2 * (alpha2 * sq (t0 + dt)))
          (V_os + alpha1 * (t0 + 2 * dt))
          (alpha2 * sq (t0 + 2 * dt))]
    rw [add_add_add_comm (V_os - 2 * V_os) (alpha1 * t0 - 2 * (alpha1 * (t0 + dt)))
          V_os (alpha1 * (t0 + 2 * dt))]
  rw [h_split, h_const, h_lin, zero_add, zero_add, h_quad]

/-- **Theorem 59.1 (Standard 2-Phase `[+1, -1]` Chopper Leaves Non-Zero Linear Ramp-Drift Bias)**:
    While conventional 2-phase chopping cancels static offset `V_os`, any linear thermal or `1/f`
    ramp drift `alpha1` leaves an exact systematic measurement bias
    `v_est - v_sig = - ((alpha1 + alpha2 * (2 * t0 + dt)) * dt) / 2`,
    which is strictly non-zero (`- (alpha1 * dt) / 2 ≠ 0`) whenever `alpha2 = 0, alpha1 ≠ 0, dt > 0`! -/
theorem invented_standard_two_phase_chopper_ramp_drift_residual
    {G_amp V_os alpha1 alpha2 t0 dt v_sig : F} (hG : (0 : F) < G_amp) :
    let y0 := m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 t0)
    let y1 := m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + dt))
    m59_twoPhaseEstimate G_amp y0 y1 - v_sig =
      -(((alpha1 + alpha2 * (2 * t0 + dt)) * dt) / 2) ∧
    (alpha2 = 0 → alpha1 ≠ 0 → (0 : F) < dt →
      m59_twoPhaseEstimate G_amp y0 y1 - v_sig ≠ 0) := by
  have hG_ne : G_amp ≠ 0 := ne_of_gt hG
  have h2G_ne : (2 : F) * G_amp ≠ 0 := mul_ne_zero two_ne_zero hG_ne
  have h_diff_err :
      m59_opampDrift V_os alpha1 alpha2 t0 - m59_opampDrift V_os alpha1 alpha2 (t0 + dt) =
      -((alpha1 + alpha2 * (2 * t0 + dt)) * dt) := by
    unfold m59_opampDrift
    rw [mul_add alpha1 t0 dt, m59_sq_add t0 dt, mul_add alpha2 (sq t0 + 2 * (t0 * dt)) (sq dt),
        mul_add alpha2 (sq t0) (2 * (t0 * dt))]
    have h_rearr :
        (V_os + (alpha1 * t0 + alpha1 * dt)) +
          ((alpha2 * sq t0 + alpha2 * (2 * (t0 * dt))) + alpha2 * sq dt) =
        (V_os + alpha1 * t0 + alpha2 * sq t0) +
          ((alpha1 * dt + alpha2 * (2 * (t0 * dt))) + alpha2 * sq dt) := by
      rw [← add_assoc V_os (alpha1 * t0) (alpha1 * dt),
          ← add_assoc (V_os + alpha1 * t0 + alpha1 * dt)
            (alpha2 * sq t0 + alpha2 * (2 * (t0 * dt))) (alpha2 * sq dt),
          add_add_add_comm (V_os + alpha1 * t0) (alpha1 * dt) (alpha2 * sq t0)
            (alpha2 * (2 * (t0 * dt))),
          add_assoc (V_os + alpha1 * t0 + alpha2 * sq t0) _ (alpha2 * sq dt)]
    have h_fac :
        (alpha1 * dt + alpha2 * (2 * (t0 * dt))) + alpha2 * sq dt =
        (alpha1 + alpha2 * (2 * t0 + dt)) * dt := by
      unfold sq
      have h2t : alpha2 * (2 * (t0 * dt)) = (alpha2 * (2 * t0)) * dt := by
        rw [← mul_assoc 2 t0 dt, ← mul_assoc alpha2 (2 * t0) dt]
      have hdt : alpha2 * (dt * dt) = (alpha2 * dt) * dt :=
        (mul_assoc alpha2 dt dt).symm
      rw [h2t, hdt, ← add_mul alpha1 (alpha2 * (2 * t0)) dt,
          ← add_mul (alpha1 + alpha2 * (2 * t0)) (alpha2 * dt) dt,
          add_assoc alpha1 (alpha2 * (2 * t0)) (alpha2 * dt),
          ← mul_add alpha2 (2 * t0) dt]
    rw [h_rearr, sub_eq_add_neg, neg_add,
        ← add_assoc (V_os + alpha1 * t0 + alpha2 * sq t0) _ _,
        add_neg_cancel, zero_add, h_fac]
  have h_main :
      m59_twoPhaseEstimate G_amp
        (m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 t0))
        (m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + dt))) - v_sig =
      -(((alpha1 + alpha2 * (2 * t0 + dt)) * dt) / 2) := by
    unfold m59_twoPhaseEstimate m59_chopSample
    have h_num :
        G_amp * ((1 : F) * v_sig + m59_opampDrift V_os alpha1 alpha2 t0) -
          G_amp * ((-(1 : F)) * v_sig + m59_opampDrift V_os alpha1 alpha2 (t0 + dt)) =
        (2 * v_sig + (-((alpha1 + alpha2 * (2 * t0 + dt)) * dt))) * G_amp := by
      rw [← mul_sub G_amp _ _, neg_mul, one_mul,
          ← sub_add_sub_comm v_sig (-v_sig) _ _,
          sub_eq_add_neg v_sig (-v_sig), neg_neg, ← m59_two_mul v_sig,
          h_diff_err, mul_comm G_amp _]
    apply add_right_cancel (c := v_sig)
    rw [sub_add_cancel]
    apply eq_of_mul_right_cancel h2G_ne
    rw [div_mul_cancel _ h2G_ne, h_num, add_mul _ v_sig (2 * G_amp)]
    have h_t1 : (-(((alpha1 + alpha2 * (2 * t0 + dt)) * dt) / 2)) * (2 * G_amp) =
        (-((alpha1 + alpha2 * (2 * t0 + dt)) * dt)) * G_amp := by
      rw [neg_mul, ← mul_assoc _ 2 G_amp, div_mul_cancel _ two_ne_zero, neg_mul]
    have h_t2 : v_sig * (2 * G_amp) = (2 * v_sig) * G_amp := by
      rw [← mul_assoc v_sig 2 G_amp, mul_comm v_sig 2]
    rw [h_t1, h_t2, add_comm, ← add_mul]
  refine ⟨h_main, ?_⟩
  intro ha2 ha1 hdt hzero
  rw [h_main, ha2, zero_mul, add_zero] at hzero
  have h1 : (alpha1 * dt) / 2 = 0 := by
    have hn := congrArg (fun x => -x) hzero
    dsimp at hn
    rw [neg_neg, neg_zero] at hn
    exact hn
  have h2 : alpha1 * dt = 0 := by
    calc alpha1 * dt
      _ = ((alpha1 * dt) / 2) * 2 := (div_mul_cancel (alpha1 * dt) two_ne_zero).symm
      _ = 0 * 2 := by rw [h1]
      _ = 0 := zero_mul 2
  exact (mul_ne_zero ha1 (ne_of_gt hdt)) h2

/-- **Theorem 59.2 (Invented 3-Phase Palindromic `[+1, -2, +1]` Chopper-CDS Circuit Annihilates
    Both Static Offset `V_os` AND Linear Ramp Drift `alpha1 * t` Identically)**:
    Using binary-weighted switched capacitors `(C_s, 2 C_s, C_s)` across 3 chopper sub-slots
    eliminates `V_os` and `alpha1 * t` completely for every `t0` and `dt`, leaving only
    quadratic curvature `(alpha2 * dt^2) / 2` (and **identically zero error** when `alpha2 = 0`)! -/
theorem invented_palindromic_three_phase_chopper_annihilates_static_and_ramp_drift
    {G_amp V_os alpha1 alpha2 t0 dt v_sig : F} (hG : (0 : F) < G_amp) :
    let y0 := m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 t0)
    let y1 := m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + dt))
    let y2 := m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + 2 * dt))
    m59_palindromicThreePhaseEstimate G_amp y0 y1 y2 = v_sig + (alpha2 * sq dt) / 2 ∧
    (alpha2 = 0 → m59_palindromicThreePhaseEstimate G_amp y0 y1 y2 = v_sig) := by
  have hG_ne : G_amp ≠ 0 := ne_of_gt hG
  have h4G_ne : (4 : F) * G_amp ≠ 0 := mul_ne_zero m59_four_ne_zero hG_ne
  have h_est :
      m59_palindromicThreePhaseEstimate G_amp
        (m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 t0))
        (m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + dt)))
        (m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + 2 * dt))) =
      v_sig + (alpha2 * sq dt) / 2 := by
    unfold m59_palindromicThreePhaseEstimate m59_chopSample
    apply eq_of_mul_right_cancel h4G_ne
    rw [div_mul_cancel _ h4G_ne]
    have h_lhs :
        ((G_amp * ((1 : F) * v_sig + m59_opampDrift V_os alpha1 alpha2 t0) -
          2 * (G_amp * ((-(1 : F)) * v_sig + m59_opampDrift V_os alpha1 alpha2 (t0 + dt)))) +
          G_amp * ((1 : F) * v_sig + m59_opampDrift V_os alpha1 alpha2 (t0 + 2 * dt))) =
        G_amp * (4 * v_sig + 2 * (alpha2 * sq dt)) := by
      rw [← mul_assoc 2 G_amp _, mul_comm 2 G_amp, mul_assoc G_amp 2 _,
          ← mul_sub G_amp _ _, ← mul_add G_amp _ _]
      apply congrArg (fun z => G_amp * z)
      rw [neg_mul, one_mul, mul_add 2 (-v_sig) _,
          ← sub_add_sub_comm v_sig (2 * (-v_sig)) _ _,
          sub_eq_add_neg v_sig (2 * (-v_sig)), mul_neg, neg_neg,
          add_add_add_comm (v_sig + 2 * v_sig) _ v_sig _,
          ← m59_four_mul_eq_two_two v_sig,
          m59_second_diff_drift_exact V_os alpha1 alpha2 t0 dt]
    rw [h_lhs, add_mul v_sig ((alpha2 * sq dt) / 2) (4 * G_amp)]
    have h_v : v_sig * (4 * G_amp) = G_amp * (4 * v_sig) := by
      calc v_sig * (4 * G_amp)
        _ = (4 * G_amp) * v_sig := mul_comm v_sig (4 * G_amp)
        _ = (G_amp * 4) * v_sig := by rw [mul_comm (4 : F) G_amp]
        _ = G_amp * (4 * v_sig) := mul_assoc G_amp 4 v_sig
    have h_half : ((alpha2 * sq dt) / 2) * (4 * G_amp) = G_amp * (2 * (alpha2 * sq dt)) := by
      have h4_eq : (4 : F) = (2 : F) * 2 := by
        rw [m59_two_mul 2, m59_two_add_two]
      calc ((alpha2 * sq dt) / 2) * (4 * G_amp)
        _ = (((alpha2 * sq dt) / 2) * 2) * (2 * G_amp) := by
            rw [h4_eq, mul_assoc (2 : F) 2 G_amp,
                ← mul_assoc ((alpha2 * sq dt) / 2) 2 (2 * G_amp)]
        _ = (alpha2 * sq dt) * (2 * G_amp) := by rw [div_mul_cancel _ two_ne_zero]
        _ = (G_amp * 2) * (alpha2 * sq dt) := by
            rw [mul_comm (alpha2 * sq dt) (2 * G_amp), mul_comm (2 : F) G_amp]
        _ = G_amp * (2 * (alpha2 * sq dt)) := mul_assoc G_amp 2 (alpha2 * sq dt)
    rw [h_v, h_half, ← mul_add G_amp (4 * v_sig) _]
  refine ⟨h_est, ?_⟩
  intro ha2
  rw [h_est, ha2, zero_mul, div_eq_mul_inv, zero_mul, add_zero]

/-- **Theorem 59.3 (Invented 4-Phase Binomial `[+1, -3, +3, -1]` Chopper-CDS Circuit Annihilates
    Static Offset, Linear Ramp Drift, AND Quadratic Thermal-Transient Curvature Identically)**:
    Using binomial capacitor weights `(1, 3, 3, 1)` across 4 alternating chopper slots
    recovers `v_sig` with **exact zero error** for any degree-2 drift `V_os + alpha1 * t + alpha2 * t^2`! -/
theorem invented_binomial_four_phase_chopper_annihilates_quadratic_drift
    {G_amp V_os alpha1 alpha2 t0 dt v_sig : F} (hG : (0 : F) < G_amp) :
    let y0 := m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 t0)
    let y1 := m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + dt))
    let y2 := m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + 2 * dt))
    let y3 := m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + m59_three * dt))
    m59_binomialFourPhaseEstimate G_amp y0 y1 y2 y3 = v_sig := by
  have hG_ne : G_amp ≠ 0 := ne_of_gt hG
  have h8G_ne : (m59_eight : F) * G_amp ≠ 0 := mul_ne_zero m59_eight_ne_zero hG_ne
  dsimp only
  unfold m59_binomialFourPhaseEstimate
  apply eq_of_mul_right_cancel h8G_ne
  rw [div_mul_cancel _ h8G_ne]
  have h_decomp : ∀ a0 a1 a2 a3 : F,
      (((a0 - m59_three * a1) + m59_three * a2) - a3) =
      ((a0 - 2 * a1) + a2) - ((a1 - 2 * a2) + a3) := by
    intro a0 a1 a2 a3
    unfold m59_three
    rw [add_mul 2 1 a1, add_mul 2 1 a2, one_mul, one_mul]
    rw [sub_eq_add_neg a0 (2 * a1 + a1), neg_add, ← add_assoc a0 (-(2 * a1)) (-a1),
        ← sub_eq_add_neg a0 (2 * a1),
        add_comm (2 * a2) a2,
        add_add_add_comm (a0 - 2 * a1) (-a1) a2 (2 * a2),
        sub_eq_add_neg _ a3,
        sub_eq_add_neg a1 (2 * a2),
        sub_eq_add_neg ((a0 - 2 * a1) + a2) _,
        neg_add (a1 + -(2 * a2)) a3,
        neg_add a1 (-(2 * a2)), neg_neg,
        add_assoc ((a0 - 2 * a1) + a2) ((-a1) + 2 * a2) (-a3)]
  rw [h_decomp]
  have h_first :
      ((m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 t0) -
        2 * m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + dt))) +
        m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + 2 * dt))) =
      G_amp * (4 * v_sig + 2 * (alpha2 * sq dt)) := by
    unfold m59_chopSample
    rw [← mul_assoc 2 G_amp _, mul_comm 2 G_amp, mul_assoc G_amp 2 _,
        ← mul_sub G_amp _ _, ← mul_add G_amp _ _]
    apply congrArg (fun z => G_amp * z)
    rw [neg_mul, one_mul, mul_add 2 (-v_sig) _,
        ← sub_add_sub_comm v_sig (2 * (-v_sig)) _ _,
        sub_eq_add_neg v_sig (2 * (-v_sig)), mul_neg, neg_neg,
        add_add_add_comm (v_sig + 2 * v_sig) _ v_sig _,
        ← m59_four_mul_eq_two_two v_sig,
        m59_second_diff_drift_exact V_os alpha1 alpha2 t0 dt]
  have h_t3 : t0 + m59_three * dt = (t0 + dt) + 2 * dt := by
    unfold m59_three
    rw [add_mul 2 1 dt, one_mul, add_comm (2 * dt) dt, ← add_assoc t0 dt (2 * dt)]
  have h_second :
      ((m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + dt)) -
        2 * m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + 2 * dt))) +
        m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + m59_three * dt))) =
      G_amp * (-(4 * v_sig) + 2 * (alpha2 * sq dt)) := by
    have h_t2 : t0 + 2 * dt = (t0 + dt) + dt := by
      rw [m59_two_mul dt, ← add_assoc t0 dt dt]
    rw [h_t2, h_t3]
    unfold m59_chopSample
    rw [← mul_assoc 2 G_amp _, mul_comm 2 G_amp, mul_assoc G_amp 2 _,
        ← mul_sub G_amp _ _, ← mul_add G_amp _ _]
    apply congrArg (fun z => G_amp * z)
    rw [neg_mul, one_mul, mul_add 2 v_sig _,
        ← sub_add_sub_comm (-v_sig) (2 * v_sig) _ _,
        add_add_add_comm ((-v_sig) - 2 * v_sig) _ (-v_sig) _,
        m59_second_diff_drift_exact V_os alpha1 alpha2 (t0 + dt) dt]
    have h_neg4 : ((-v_sig - 2 * v_sig) + (-v_sig)) = -(4 * v_sig) := by
      rw [sub_eq_add_neg (-v_sig) (2 * v_sig), ← neg_add v_sig (2 * v_sig),
          ← neg_add (v_sig + 2 * v_sig) v_sig, ← m59_four_mul_eq_two_two v_sig]
    rw [h_neg4]
  rw [h_first, h_second, ← mul_sub G_amp _ _]
  have h_cancel_quad :
      (4 * v_sig + 2 * (alpha2 * sq dt)) - (-(4 * v_sig) + 2 * (alpha2 * sq dt)) =
      m59_eight * v_sig := by
    unfold m59_eight
    rw [sub_eq_add_neg, neg_add, neg_neg,
        add_add_add_comm (4 * v_sig) (2 * (alpha2 * sq dt)) (4 * v_sig) (-(2 * (alpha2 * sq dt))),
        add_neg_cancel, add_zero, ← add_mul 4 4 v_sig]
  rw [h_cancel_quad]
  calc G_amp * (m59_eight * v_sig)
    _ = (G_amp * m59_eight) * v_sig := (mul_assoc G_amp m59_eight v_sig).symm
    _ = (m59_eight * G_amp) * v_sig := by rw [mul_comm G_amp m59_eight]
    _ = v_sig * (m59_eight * G_amp) := mul_comm (m59_eight * G_amp) v_sig

/-- **Theorem 59.4 (Palindromic & Binomial Chopper Thermal-Noise Variance Superiority)**:
    For uncorrelated per-slot readout noise variance `sigma_sq > 0`:
    1. 2-phase `[+1, -1]` noise variance is `sigma_sq / 2`,
    2. 3-phase palindromic `[+1, -2, +1]` noise variance is `(3/8) * sigma_sq`, strictly lower
       than 2-phase by `sigma_sq / 8 > 0` while costing only `sigma_sq / 24` over an unchopped
       3-sample average `sigma_sq / 3`!
    3. 4-phase binomial `[+1, -3, +3, -1]` noise variance is `(5/16) * sigma_sq`, strictly lower
       than 3-phase palindromic by `sigma_sq / 16 > 0`! -/
theorem invented_palindromic_chopper_noise_variance_tradeoff
    {sigma_sq : F} (h_sig : (0 : F) < sigma_sq) :
    let var2 := sigma_sq / 2
    let var3 := ((sq (1 : F) + sq (-(2 : F)) + sq (1 : F)) / m59_sixteen) * sigma_sq
    let var4 := (((sq (1 : F) + sq (-(m59_three : F))) + (sq (m59_three : F) + sq (-(1 : F)))) / m59_sixtyfour) * sigma_sq
    var3 = ((m59_three : F) * sigma_sq) / m59_eight ∧
    var2 - var3 = sigma_sq / m59_eight ∧
    var3 - sigma_sq / m59_three = sigma_sq / m59_twentyfour ∧
    var3 - var4 = sigma_sq / m59_sixteen ∧
    (0 : F) < var2 - var3 ∧
    (0 : F) < var3 - var4 := by
  have h_sq1 : sq (1 : F) = 1 := one_mul 1
  have h_sqn1 : sq (-(1 : F)) = 1 := by
    unfold sq; rw [neg_mul_neg, one_mul]
  have h_sqn2 : sq (-(2 : F)) = 4 := by
    unfold sq; rw [neg_mul_neg, m59_two_mul 2, m59_two_add_two]
  have h_sq3 : sq (m59_three : F) = (m59_eight : F) + 1 := by
    unfold sq m59_three m59_eight
    calc ((2 : F) + 1) * ((2 : F) + 1)
      _ = ((2 : F) + 1) * (2 : F) + ((2 : F) + 1) * (1 : F) := mul_add ((2 : F) + 1) 2 1
      _ = ((2 : F) * 2 + (1 : F) * 2) + ((2 : F) + 1) := by rw [add_mul 2 1 2, mul_one]
      _ = ((4 : F) + 2) + ((2 : F) + 1) := by rw [m59_two_mul 2, m59_two_add_two, one_mul]
      _ = (((4 : F) + 2) + 2) + 1 := (add_assoc ((4 : F) + 2) 2 1).symm
      _ = ((4 : F) + ((2 : F) + 2)) + 1 := by rw [add_assoc (4 : F) 2 2]
      _ = ((4 : F) + 4) + 1 := by rw [m59_two_add_two]
  have h_sqn3 : sq (-(m59_three : F)) = (m59_eight : F) + 1 := by
    unfold sq; rw [neg_mul_neg]; exact h_sq3
  have h16_eq : (m59_sixteen : F) = (2 : F) * m59_eight := by
    unfold m59_sixteen m59_eight
    exact (m59_two_mul ((4 : F) + 4)).symm
  have h64_eq : (m59_sixtyfour : F) = (4 : F) * m59_sixteen := by
    have h8 : (m59_eight : F) = (2 : F) * 4 := (m59_two_mul (4 : F)).symm
    have h_def : (m59_sixtyfour : F) = (m59_eight : F) * m59_eight := rfl
    calc (m59_sixtyfour : F)
      _ = (m59_eight : F) * m59_eight := h_def
      _ = ((2 : F) * 4) * m59_eight := by rw [← h8]
      _ = ((4 : F) * 2) * m59_eight := by rw [mul_comm (2 : F) 4]
      _ = (4 : F) * ((2 : F) * m59_eight) := mul_assoc 4 2 m59_eight
      _ = (4 : F) * m59_sixteen := by rw [← h16_eq]
  have h_var3 :
      ((sq (1 : F) + sq (-(2 : F)) + sq (1 : F)) / m59_sixteen) * sigma_sq =
      ((m59_three : F) * sigma_sq) / m59_eight := by
    rw [h_sq1, h_sqn2]
    have h6 : ((1 : F) + 4 + 1) = (2 : F) * m59_three := by
      unfold m59_three
      rw [mul_add 2 2 1, m59_two_mul 2, m59_two_add_two, mul_one,
          add_comm (1 : F) 4, add_assoc (4 : F) 1 1]
      rfl
    rw [h6]
    apply eq_of_mul_right_cancel (m59_eight_ne_zero (F := F))
    rw [div_mul_cancel _ (m59_eight_ne_zero (F := F))]
    apply eq_of_mul_right_cancel two_ne_zero
    calc (((((2 : F) * m59_three) / m59_sixteen) * sigma_sq) * m59_eight) * 2
      _ = (((((2 : F) * m59_three) / m59_sixteen) * sigma_sq) * (2 * m59_eight)) := by
          rw [mul_assoc _ (m59_eight : F) 2, mul_comm (m59_eight : F) 2]
      _ = ((((2 : F) * m59_three) / m59_sixteen) * m59_sixteen) * sigma_sq := by
          rw [← h16_eq, mul_assoc _ sigma_sq (m59_sixteen : F),
              mul_comm sigma_sq (m59_sixteen : F),
              ← mul_assoc _ (m59_sixteen : F) sigma_sq]
      _ = ((2 : F) * m59_three) * sigma_sq := by
          rw [div_mul_cancel _ (m59_sixteen_ne_zero (F := F))]
      _ = ((m59_three : F) * sigma_sq) * 2 := by
          rw [mul_comm (2 : F) m59_three, mul_assoc (m59_three : F) 2 sigma_sq,
              mul_comm (2 : F) sigma_sq, ← mul_assoc (m59_three : F) sigma_sq 2]
  have h_diff23 : sigma_sq / 2 - ((m59_three : F) * sigma_sq) / m59_eight = sigma_sq / m59_eight := by
    apply eq_of_mul_right_cancel (m59_eight_ne_zero (F := F))
    rw [sub_mul, div_mul_cancel _ (m59_eight_ne_zero (F := F)),
        div_mul_cancel _ (m59_eight_ne_zero (F := F))]
    have h8_4 : (m59_eight : F) = (2 : F) * 4 := (m59_two_mul (4 : F)).symm
    have h_half8 : (sigma_sq / 2) * m59_eight = 4 * sigma_sq := by
      rw [h8_4, ← mul_assoc (sigma_sq / 2) 2 4, div_mul_cancel _ two_ne_zero, mul_comm]
    rw [h_half8, ← sub_mul 4 (m59_three : F) sigma_sq]
    have h4m3 : (4 : F) - m59_three = 1 := by
      unfold m59_three
      have h4 : (4 : F) = ((2 : F) + 1) + 1 := by
        calc (4 : F)
          _ = ((1 : F) + 1) + (1 + 1) := rfl
          _ = (((1 : F) + 1) + 1) + 1 := (add_assoc ((1 : F) + 1) 1 1).symm
      rw [h4, sub_eq_add_neg (((2 : F) + 1) + 1) ((2 : F) + 1),
          add_comm ((2 : F) + 1) 1, add_assoc (1 : F) ((2 : F) + 1) (-((2 : F) + 1)),
          add_neg_cancel, add_zero]
    rw [h4m3, one_mul]
  have h3_ne : (m59_three : F) ≠ 0 := ne_of_gt (m59_three_pos (F := F))
  have h24_eq : (m59_twentyfour : F) = (m59_three : F) * m59_eight := by
    unfold m59_twentyfour m59_three m59_eight
    rw [add_mul 2 1 ((4 : F) + 4), m59_two_mul ((4 : F) + 4), one_mul]
  have h_diff_mean :
      ((m59_three : F) * sigma_sq) / m59_eight - sigma_sq / m59_three =
      sigma_sq / m59_twentyfour := by
    apply eq_of_mul_right_cancel (m59_twentyfour_ne_zero (F := F))
    rw [sub_mul, div_mul_cancel _ (m59_twentyfour_ne_zero (F := F)), h24_eq]
    have ht1 : (((m59_three : F) * sigma_sq) / m59_eight) * ((m59_three : F) * m59_eight) =
        ((m59_eight : F) + 1) * sigma_sq := by
      rw [mul_comm (m59_three : F) m59_eight, ← mul_assoc _ (m59_eight : F) m59_three,
          div_mul_cancel _ (m59_eight_ne_zero (F := F)),
          mul_comm ((m59_three : F) * sigma_sq) m59_three,
          ← mul_assoc (m59_three : F) m59_three sigma_sq, ← h_sq3]
      rfl
    have ht2 : (sigma_sq / m59_three) * ((m59_three : F) * m59_eight) = (m59_eight : F) * sigma_sq := by
      rw [← mul_assoc (sigma_sq / m59_three) (m59_three : F) m59_eight,
          div_mul_cancel _ h3_ne, mul_comm]
    rw [ht1, ht2, ← sub_mul ((m59_eight : F) + 1) m59_eight sigma_sq,
        add_comm (m59_eight : F) 1, add_sub_cancel, one_mul]
  have h_var4 :
      (((sq (1 : F) + sq (-(m59_three : F))) + (sq (m59_three : F) + sq (-(1 : F)))) / m59_sixtyfour) * sigma_sq =
      ((m59_five : F) * sigma_sq) / m59_sixteen := by
    rw [h_sq1, h_sqn1, h_sq3, h_sqn3]
    have h20 : (((1 : F) + ((m59_eight : F) + 1)) + (((m59_eight : F) + 1) + 1)) = (4 : F) * m59_five := by
      unfold m59_five
      rw [mul_add 4 4 1, mul_one]
      have h16 : (4 : F) * 4 = (m59_eight : F) + m59_eight := by
        unfold m59_eight
        calc (4 : F) * 4
          _ = ((2 : F) + 2) * 4 := rfl
          _ = (2 : F) * 4 + (2 : F) * 4 := add_mul 2 2 4
          _ = ((4 : F) + 4) + (4 + 4) := by rw [m59_two_mul 4]
      rw [h16]
      have ha : (1 : F) + ((m59_eight : F) + 1) = (m59_eight : F) + 2 := by
        rw [add_comm (1 : F) ((m59_eight : F) + 1), add_assoc (m59_eight : F) 1 1]
        rfl
      have hb : ((m59_eight : F) + 1) + 1 = (m59_eight : F) + 2 := by
        rw [add_assoc (m59_eight : F) 1 1]
        rfl
      rw [ha, hb, add_add_add_comm (m59_eight : F) 2 m59_eight 2, m59_two_add_two]
    rw [h20]
    apply eq_of_mul_right_cancel (m59_sixteen_ne_zero (F := F))
    rw [div_mul_cancel _ (m59_sixteen_ne_zero (F := F))]
    apply eq_of_mul_right_cancel m59_four_ne_zero
    calc (((((4 : F) * m59_five) / m59_sixtyfour) * sigma_sq) * m59_sixteen) * 4
      _ = (((((4 : F) * m59_five) / m59_sixtyfour) * sigma_sq) * ((4 : F) * m59_sixteen)) := by
          rw [mul_assoc _ (m59_sixteen : F) 4, mul_comm (m59_sixteen : F) 4]
      _ = ((((4 : F) * m59_five) / m59_sixtyfour) * m59_sixtyfour) * sigma_sq := by
          rw [← h64_eq, mul_assoc _ sigma_sq (m59_sixtyfour : F),
              mul_comm sigma_sq (m59_sixtyfour : F),
              ← mul_assoc _ (m59_sixtyfour : F) sigma_sq]
      _ = ((4 : F) * m59_five) * sigma_sq := by
          rw [div_mul_cancel _ (m59_sixtyfour_ne_zero (F := F))]
      _ = ((m59_five : F) * sigma_sq) * 4 := by
          rw [mul_comm (4 : F) m59_five, mul_assoc (m59_five : F) 4 sigma_sq,
              mul_comm (4 : F) sigma_sq, ← mul_assoc (m59_five : F) sigma_sq 4]
  have h_diff34 :
      ((m59_three : F) * sigma_sq) / m59_eight - ((m59_five : F) * sigma_sq) / m59_sixteen =
      sigma_sq / m59_sixteen := by
    apply eq_of_mul_right_cancel (m59_sixteen_ne_zero (F := F))
    rw [sub_mul, div_mul_cancel _ (m59_sixteen_ne_zero (F := F)),
        div_mul_cancel _ (m59_sixteen_ne_zero (F := F)),
        h16_eq, mul_comm (2 : F) m59_eight, ← mul_assoc _ (m59_eight : F) 2,
        div_mul_cancel _ (m59_eight_ne_zero (F := F)),
        mul_comm ((m59_three : F) * sigma_sq) 2, ← mul_assoc (2 : F) m59_three sigma_sq,
        ← sub_mul ((2 : F) * m59_three) m59_five sigma_sq]
    have h6m5 : (2 : F) * m59_three - m59_five = 1 := by
      unfold m59_three m59_five
      rw [mul_add 2 2 1, m59_two_mul 2, m59_two_add_two, mul_one]
      have h2 : (4 : F) + 2 = ((4 : F) + 1) + 1 := by
        rw [add_assoc (4 : F) 1 1]; rfl
      rw [h2, add_comm ((4 : F) + 1) 1, add_sub_cancel]
    rw [h6m5, one_mul]
  refine ⟨h_var3, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [h_var3]; exact h_diff23
  · dsimp only; rw [h_var3]; exact h_diff_mean
  · dsimp only; rw [h_var3, h_var4]; exact h_diff34
  · dsimp only; rw [h_var3, h_diff23]; exact div_pos h_sig (m59_eight_pos (F := F))
  · dsimp only; rw [h_var3, h_var4, h_diff34]; exact div_pos h_sig (m59_sixteen_pos (F := F))

/-- Total parasitic charge injected onto hold capacitor `C_hold` by turning OFF a main CMOS sampling
    switch of width `W` (50% mobile inversion channel split + 1 drain-overlap edge `C_ov_unit * W`)
    and turning ON a complementary shorted-drain-source dummy switch of width `W_dummy`
    (100% mobile inversion channel absorption + BOTH source and drain overlap edges `2 * C_ov_unit * W_dummy`). -/
def m59_netHoldInjectedCharge
    (W W_dummy L_ch C_ox V_ov_eff C_ov_unit V_clk_swing : F) : F :=
  let q_main := -(((W * L_ch * C_ox * V_ov_eff) / 2) + (C_ov_unit * W) * V_clk_swing)
  let q_dummy := (W_dummy * L_ch * C_ox * V_ov_eff) + (2 * (C_ov_unit * W_dummy)) * V_clk_swing
  q_main + q_dummy

/-- **Theorem 59.5 (Invented Geometric CMOS Half-Width Dummy-Switch Simultaneous Channel-Charge
    AND Gate-Overlap Clock-Feedthrough Annihilation Theorem)**:
    Sizing a shorted-source-drain complementary dummy switch to `W_dummy = W / 2` cancels
    **BOTH** mobile channel charge injection (`V_in`-dependent!) **AND** gate-overlap clock feedthrough
    **simultaneously and identically for every input voltage and clock swing**! -/
theorem invented_half_width_dummy_switch_simultaneous_channel_and_overlap_cancellation
    (W W_dummy L_ch C_ox V_ov_eff C_ov_unit V_clk_swing : F) :
    m59_netHoldInjectedCharge W W_dummy L_ch C_ox V_ov_eff C_ov_unit V_clk_swing =
      (W_dummy - W / 2) * ((L_ch * C_ox) * V_ov_eff + 2 * (C_ov_unit * V_clk_swing)) ∧
    (W_dummy = W / 2 →
      m59_netHoldInjectedCharge W W_dummy L_ch C_ox V_ov_eff C_ov_unit V_clk_swing = 0) := by
  have h_id :
      m59_netHoldInjectedCharge W W_dummy L_ch C_ox V_ov_eff C_ov_unit V_clk_swing =
      (W_dummy - W / 2) * ((L_ch * C_ox) * V_ov_eff + 2 * (C_ov_unit * V_clk_swing)) := by
    unfold m59_netHoldInjectedCharge
    have h_assoc4 : ∀ a b c d : F, ((a * b) * c) * d = a * ((b * c) * d) := by
      intro a b c d
      rw [mul_assoc (a * b) c d, mul_assoc a b (c * d), ← mul_assoc b c d]
    have h_ch_main : (((W * L_ch) * C_ox) * V_ov_eff) / 2 = (W / 2) * ((L_ch * C_ox) * V_ov_eff) := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [div_mul_cancel _ two_ne_zero, h_assoc4 W L_ch C_ox V_ov_eff]
      calc W * ((L_ch * C_ox) * V_ov_eff)
        _ = ((W / 2) * 2) * ((L_ch * C_ox) * V_ov_eff) := by
            rw [div_mul_cancel W two_ne_zero]
        _ = ((W / 2) * ((L_ch * C_ox) * V_ov_eff)) * 2 := by
            rw [mul_assoc (W / 2) 2 _, mul_comm 2 ((L_ch * C_ox) * V_ov_eff),
                ← mul_assoc (W / 2) _ 2]
    have h_ch_dum : ((W_dummy * L_ch) * C_ox) * V_ov_eff = W_dummy * ((L_ch * C_ox) * V_ov_eff) :=
      h_assoc4 W_dummy L_ch C_ox V_ov_eff
    have h_ov_main : (C_ov_unit * W) * V_clk_swing = (W / 2) * (2 * (C_ov_unit * V_clk_swing)) := by
      calc (C_ov_unit * W) * V_clk_swing
        _ = W * (C_ov_unit * V_clk_swing) := by
            rw [mul_comm C_ov_unit W, mul_assoc W C_ov_unit V_clk_swing]
        _ = ((W / 2) * 2) * (C_ov_unit * V_clk_swing) := by
            rw [div_mul_cancel W two_ne_zero]
        _ = (W / 2) * (2 * (C_ov_unit * V_clk_swing)) :=
            mul_assoc (W / 2) 2 (C_ov_unit * V_clk_swing)
    have h_ov_dum : (2 * (C_ov_unit * W_dummy)) * V_clk_swing =
        W_dummy * (2 * (C_ov_unit * V_clk_swing)) := by
      calc (2 * (C_ov_unit * W_dummy)) * V_clk_swing
        _ = ((2 * C_ov_unit) * W_dummy) * V_clk_swing := by rw [← mul_assoc 2 C_ov_unit W_dummy]
        _ = (W_dummy * (2 * C_ov_unit)) * V_clk_swing := by rw [mul_comm (2 * C_ov_unit) W_dummy]
        _ = W_dummy * ((2 * C_ov_unit) * V_clk_swing) := mul_assoc W_dummy (2 * C_ov_unit) V_clk_swing
        _ = W_dummy * (2 * (C_ov_unit * V_clk_swing)) := by rw [mul_assoc 2 C_ov_unit V_clk_swing]
    dsimp only
    rw [h_ch_main, h_ch_dum, h_ov_main, h_ov_dum,
        ← mul_add (W / 2) _ _, ← mul_add W_dummy _ _,
        add_comm (- _) _, ← sub_eq_add_neg, ← sub_mul]
  refine ⟨h_id, ?_⟩
  intro hW
  rw [h_id, hW, sub_self, zero_mul]

/-- **Theorem 59.6 (Passive Switched-Capacitor Palindromic `[1, 2, 1]` Charge-Sharing Averager
    Exact Conservation & Non-Negative Dissipation)**:
    Connecting three pre-sampled palindromic capacitors `(C_s at v0, 2 C_s at v1_inv, C_s at v2)`
    in parallel produces exact equilibrium voltage `v_eq = ((v0 + 2 * v1_inv) + v2) / 4`,
    conserves total charge `C_s * v0 + (2 * C_s) * v1_inv + C_s * v2 = (4 * C_s) * v_eq`,
    and dissipates strictly non-negative charge-redistribution heat! -/
theorem invented_palindromic_switched_cap_passive_averager_conservation
    {C_s v0 v1_inv v2 : F} (hC : (0 : F) < C_s) :
    let v_eq := ((v0 + 2 * v1_inv) + v2) / 4
    let E_init := ((C_s * sq v0) / 2 + ((2 * C_s) * sq v1_inv) / 2) + (C_s * sq v2) / 2
    let E_final := ((4 * C_s) * sq v_eq) / 2
    ((C_s * v0 + (2 * C_s) * v1_inv) + C_s * v2) = (4 * C_s) * v_eq ∧
    E_init - E_final =
      (C_s * (sq (v0 - v2) + 2 * sq (v1_inv - (v0 + v2) / 2))) / 4 ∧
    (0 : F) ≤ E_init - E_final := by
  have v_eq_def : (((v0 + 2 * v1_inv) + v2) / 4) * 4 = (v0 + 2 * v1_inv) + v2 :=
    div_mul_cancel _ m59_four_ne_zero
  have h_charge :
      ((C_s * v0 + (2 * C_s) * v1_inv) + C_s * v2) =
      (4 * C_s) * (((v0 + 2 * v1_inv) + v2) / 4) := by
    have h2c : (2 * C_s) * v1_inv = C_s * (2 * v1_inv) := by
      rw [mul_comm 2 C_s, mul_assoc C_s 2 v1_inv]
    rw [h2c, ← mul_add C_s v0 (2 * v1_inv), ← mul_add C_s (v0 + 2 * v1_inv) v2,
        mul_comm 4 C_s, mul_assoc C_s 4 _, mul_comm 4 _, v_eq_def]
  have h_energy :
      (((C_s * sq v0) / 2 + ((2 * C_s) * sq v1_inv) / 2) + (C_s * sq v2) / 2) -
        (((4 * C_s) * sq (((v0 + 2 * v1_inv) + v2) / 4)) / 2) =
      (C_s * (sq (v0 - v2) + 2 * sq (v1_inv - (v0 + v2) / 2))) / 4 := by
    apply eq_of_mul_right_cancel m59_four_ne_zero
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ m59_four_ne_zero]
    rw [sub_mul, sub_mul]
    have h_lhs1 :
        ((((C_s * sq v0) / 2 + ((2 * C_s) * sq v1_inv) / 2) + (C_s * sq v2) / 2) * 4) * 2 =
        C_s * ((4 * sq v0 + m59_eight * sq v1_inv) + 4 * sq v2) := by
      rw [mul_assoc _ 4 2, mul_comm (4 : F) 2, ← mul_assoc _ 2 4,
          add_mul _ _ 2, add_mul _ _ 2,
          div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
          add_mul _ _ 4, add_mul _ _ 4]
      have ha : (C_s * sq v0) * 4 = C_s * (4 * sq v0) := by
        rw [mul_assoc C_s (sq v0) 4, mul_comm (sq v0) 4]
      have hb : ((2 * C_s) * sq v1_inv) * 4 = C_s * (m59_eight * sq v1_inv) := by
        unfold m59_eight
        calc ((2 * C_s) * sq v1_inv) * 4
          _ = C_s * (2 * (sq v1_inv * 4)) := by
              rw [mul_comm 2 C_s, mul_assoc C_s 2 (sq v1_inv), mul_assoc C_s _ 4,
                  mul_assoc 2 (sq v1_inv) 4]
          _ = C_s * (((2 : F) * 4) * sq v1_inv) := by
              rw [mul_comm (sq v1_inv) 4, ← mul_assoc 2 4 (sq v1_inv)]
          _ = C_s * (((4 : F) + 4) * sq v1_inv) := by rw [m59_two_mul 4]
      have hc : (C_s * sq v2) * 4 = C_s * (4 * sq v2) := by
        rw [mul_assoc C_s (sq v2) 4, mul_comm (sq v2) 4]
      rw [ha, hb, hc, ← mul_add C_s (4 * sq v0) _, ← mul_add C_s _ (4 * sq v2)]
    have h_lhs2 :
        (((((4 * C_s) * sq (((v0 + 2 * v1_inv) + v2) / 4)) / 2) * 4) * 2) =
        C_s * sq ((v0 + 2 * v1_inv) + v2) := by
      rw [mul_assoc _ 4 2, mul_comm (4 : F) 2, ← mul_assoc _ 2 4,
          div_mul_cancel _ two_ne_zero]
      unfold sq
      calc (((4 * C_s) * ((((v0 + 2 * v1_inv) + v2) / 4) * (((v0 + 2 * v1_inv) + v2) / 4))) * 4)
        _ = C_s * ((4 * (((v0 + 2 * v1_inv) + v2) / 4)) * ((((v0 + 2 * v1_inv) + v2) / 4) * 4)) := by
            rw [mul_comm 4 C_s, mul_assoc C_s 4 _, mul_assoc C_s _ 4,
                ← mul_assoc 4 _ _, mul_assoc (4 * _) _ 4]
        _ = C_s * (((v0 + 2 * v1_inv) + v2) * ((v0 + 2 * v1_inv) + v2)) := by
            rw [mul_div_cancel_left _ m59_four_ne_zero, v_eq_def]
    rw [h_lhs1, h_lhs2, ← mul_sub C_s _ _]
    have h_rhs :
        (C_s * (sq (v0 - v2) + 2 * sq (v1_inv - (v0 + v2) / 2))) * 2 =
        C_s * (2 * sq (v0 - v2) + sq (2 * v1_inv - (v0 + v2))) := by
      rw [mul_assoc C_s _ 2, mul_comm _ (2 : F), mul_add 2 (sq (v0 - v2)) _]
      have h_4sq : 2 * (2 * sq (v1_inv - (v0 + v2) / 2)) = sq (2 * v1_inv - (v0 + v2)) := by
        unfold sq
        have h_in : (2 : F) * (v1_inv - (v0 + v2) / 2) = 2 * v1_inv - (v0 + v2) := by
          rw [mul_sub 2 v1_inv ((v0 + v2) / 2), mul_div_cancel_left _ two_ne_zero]
        calc 2 * (2 * ((v1_inv - (v0 + v2) / 2) * (v1_inv - (v0 + v2) / 2)))
          _ = (2 * (v1_inv - (v0 + v2) / 2)) * (2 * (v1_inv - (v0 + v2) / 2)) := by
              rw [← mul_assoc 2 2 _, mul_mul_mul_comm 2 _ 2 _]
          _ = (2 * v1_inv - (v0 + v2)) * (2 * v1_inv - (v0 + v2)) := by rw [h_in]
      rw [h_4sq]
    rw [h_rhs]
    apply congrArg (fun z => C_s * z)
    have h_para : ∀ x y : F, sq (x + y) + sq (x - y) = 2 * (sq x + sq y) := by
      intro x y
      have hm : x - y = x + (-y) := sub_eq_add_neg x y
      have hsqn : sq (-y) = sq y := by unfold sq; exact neg_mul_neg y y
      rw [m59_sq_add x y, hm, m59_sq_add x (-y), hsqn, mul_neg, mul_neg 2 (x * y),
          add_add_add_comm (sq x + 2 * (x * y)) (sq y) (sq x + -(2 * (x * y))) (sq y),
          add_add_add_comm (sq x) (2 * (x * y)) (sq x) (-(2 * (x * y))),
          add_neg_cancel, add_zero, ← m59_two_mul (sq x), ← m59_two_mul (sq y),
          ← mul_add 2 (sq x) (sq y)]
    have h_sum_reord : (v0 + 2 * v1_inv) + v2 = 2 * v1_inv + (v0 + v2) := by
      rw [add_comm v0 (2 * v1_inv), add_assoc (2 * v1_inv) v0 v2]
    rw [h_sum_reord]
    apply add_right_cancel (c := sq (2 * v1_inv + (v0 + v2)))
    rw [sub_add_cancel, add_assoc (2 * sq (v0 - v2)) _ _,
        add_comm (sq (2 * v1_inv - (v0 + v2))) (sq (2 * v1_inv + (v0 + v2))),
        h_para (2 * v1_inv) (v0 + v2),
        mul_add 2 (sq (2 * v1_inv)) (sq (v0 + v2)),
        add_comm (2 * sq (2 * v1_inv)) (2 * sq (v0 + v2)),
        ← add_assoc (2 * sq (v0 - v2)) (2 * sq (v0 + v2)) (2 * sq (2 * v1_inv)),
        ← mul_add 2 (sq (v0 - v2)) (sq (v0 + v2)),
        add_comm (sq (v0 - v2)) (sq (v0 + v2)),
        h_para v0 v2]
    have h_22 : 2 * (2 * (sq v0 + sq v2)) = 4 * sq v0 + 4 * sq v2 := by
      rw [← mul_assoc (2 : F) 2 _, m59_two_mul 2, m59_two_add_two, mul_add 4 (sq v0) (sq v2)]
    have h_8 : 2 * sq (2 * v1_inv) = m59_eight * sq v1_inv := by
      unfold sq m59_eight
      calc (2 : F) * ((2 * v1_inv) * (2 * v1_inv))
        _ = ((2 : F) * ((2 : F) * 2)) * (v1_inv * v1_inv) := by
            rw [mul_mul_mul_comm 2 v1_inv 2 v1_inv, ← mul_assoc 2 ((2 : F) * 2) _]
        _ = ((2 : F) * 4) * (v1_inv * v1_inv) := by rw [m59_two_mul 2, m59_two_add_two]
        _ = ((4 : F) + 4) * (v1_inv * v1_inv) := by rw [m59_two_mul 4]
    rw [h_22, h_8, add_comm (4 * sq v0) (4 * sq v2),
        add_assoc (4 * sq v2) (4 * sq v0) (m59_eight * sq v1_inv),
        add_comm (4 * sq v2) _]
  refine ⟨h_charge, h_energy, ?_⟩
  dsimp only
  rw [h_energy]
  have h_num_nonneg : (0 : F) ≤ C_s * (sq (v0 - v2) + 2 * sq (v1_inv - (v0 + v2) / 2)) :=
    mul_nonneg (le_of_lt hC)
      (add_nonneg (sq_nonneg _)
        (mul_nonneg (le_of_lt two_pos) (sq_nonneg _)))
  rw [div_eq_mul_inv]
  exact mul_nonneg h_num_nonneg (le_of_lt (inv_pos four_pos))

end ZeroDriftChopperAutoZeroInstrumentationSensorModule
