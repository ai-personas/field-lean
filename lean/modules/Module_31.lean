/-! ## Module 31: Voltage-Form Moving-Plate Co-Energy Split, Variable-Inductance Solenoid Reluctance
    Actuators, Curie-Lippmann Piezoelectric Reciprocity, & Parametric Varactor Pump Amplification

Here we discover and machine-prove four non-Taylor electromechanical and parametric circuit theorems
over an arbitrary `OrderedField F` from raw Implicit-Midpoint charge, flux, and Newton equations alone
(with ZERO assumed Lagrangians, Hamiltonians, Gibbs potentials, or Manley-Rowe postulates):
1. **Voltage-Form `(v, C(x))` Moving-Plate Co-Energy Work Split & 50% / 50% Constant-Voltage Law**
   (`emergent_moving_cap_coenergy_work_split`, `emergent_constant_voltage_fifty_fifty_law`,
   `emergent_voltage_form_mems_conservation`, `emergent_voltage_form_mems_passive_decay`,
   `emergent_parallel_plate_voltage_secant_force`):
   Exact finite-step identity `((v1 + v0) / 2) * (C1 * v1 - C0 * v0) = Δ(1/2 C v²) + ((C1 - C0) * v0 * v1) / 2`,
   proving that under constant-voltage pull-in (`v1 = v0 = V`), battery work `V * Δq = (C1 - C0) * V²`
   splits **identically 50% into stored electrostatic energy and 50% into mechanical plate work** across
   ANY finite displacement, and coupling seamlessly to Newton mass-spring-damper plate dynamics.
2. **Variable-Inductance `L(x)` Solenoid Reluctance Plunger Work Split & Conservation**
   (`emergent_moving_ind_coenergy_work_split`, `emergent_constant_current_fifty_fifty_law`,
   `emergent_solenoid_reluctance_actuator_conservation`, `emergent_solenoid_reluctance_passive_decay`,
   `emergent_solenoid_airgap_reluctance_secant_force`):
   Exact magnetic dual `((i1 + i0) / 2) * (L1 * i1 - L0 * i0) = Δ(1/2 L i²) + ((L1 - L0) * i0 * i1) / 2`,
   proving constant-current 50% / 50% magnetic co-energy work equipartition and exact coupled
   electromechanical conservation for resistive solenoid plunger actuators `L1 * i1 - L0 * i0 = dt * (v_bar - R * i_bar)`.
3. **Piezoelectric Crystal Direct-Converse Conservation, Curie-Lippmann Reciprocity, & Stiffening/Permittivity Duality**
   (`emergent_piezoelectric_general_reciprocity_defect`, `emergent_piezoelectric_direct_converse_conservation`,
   `emergent_piezoelectric_curie_lippmann_reciprocity_iff`, `emergent_piezoelectric_passive_decay`,
   `emergent_piezoelectric_open_circuit_stiffening`, `emergent_piezoelectric_free_capacitance_enhancement`):
   From linear piezoelectric strain-charge `q = C_S * v + e_direct * x` and crystal restoring stress
   `F_restore = k_E * x - e_converse * v`, the step energy balance generates the exact defect
   `dt * ((e_converse - e_direct) * (v_bar * u_bar))`—proving **Curie Brothers / Lippmann Reciprocity**
   (`e_direct = e_converse`) is necessary and sufficient for First-Law conservation of
   `U = (C_S * v²) / 2 + (M * u²) / 2 + (k_E * x²) / 2`, forcing open-circuit elastic stiffening
   `k_D = k_E + e_p² / C_S > k_E`, and forcing mechanically free capacitance enhancement
   `C_T = C_S + e_p² / k_E > C_S`.
4. **Parametric Varactor / Moving-Plate Capacitance-Modulation Pump Gain**
   (`emergent_parametric_varactor_pump_gain`, `emergent_parametric_zero_crossing_free_reset`,
   `emergent_parametric_full_cycle_net_gain_pos`):
   Pumping `C0 → C1` (`0 < C1 < C0`) at non-zero trapped signal charge `q0 ≠ 0` (`C1 * v1 = C0 * v0 = q0`)
   strictly amplifies stored electrical energy by `((C0 - C1) * q0²) / (2 * C0 * C1) > 0`, equal to the
   exact external mechanical/optical pump work `- (((C1 - C0) * (v0 * v1)) / 2)`, while resetting
   `C1 → C0` at zero voltage crossing (`v = 0`) costs zero work—yielding strict net cycle energy gain!
-/

section PiezoelectricSolenoidAndParametricPumpModule

variable {F : Type u} [OrderedField F]

/-! ### Local Algebraic & Mechanical Midpoint Helpers (`m28_`-prefixed) -/

private theorem m28_add_right_comm (a b c : F) : (a + b) + c = (a + c) + b := by
  rw [add_assoc a b c, add_comm b c, ← add_assoc a c b]

theorem m28_sub_swap (a b c d : F) : (a - b) + (c - d) = (a - d) + (c - b) := by
  rw [sub_add_sub_comm a b c d, sub_add_sub_comm a d c b, add_comm b d]

theorem m28_half_diag (x : F) : (x + x) / 2 = x := by
  have h2 : (2 : F) = 1 + 1 := rfl
  have hxx : x + x = x * 2 := by
    rw [h2, mul_add x 1 1, mul_one]
  rw [hxx, mul_div_cancel_right x two_ne_zero]

theorem m28_div_two_sub (a b : F) : a / 2 - b / 2 = (a - b) / 2 := by
  rw [div_eq_mul_inv a 2, div_eq_mul_inv b 2, div_eq_mul_inv (a - b) 2, ← sub_mul]

theorem m28_neg_div_two (a : F) : -(a / 2) = (-a) / 2 := by
  rw [div_eq_mul_inv a 2, div_eq_mul_inv (-a) 2, neg_mul]

theorem m28_three_energy_diff (e1 m1 k1 e0 m0 k0 : F) :
    (e1 + m1 + k1) - (e0 + m0 + k0) = (e1 - e0) + ((m1 - m0) + (k1 - k0)) := by
  calc (e1 + m1 + k1) - (e0 + m0 + k0)
    _ = ((e1 + m1) - (e0 + m0)) + (k1 - k0) :=
        (sub_add_sub_comm (e1 + m1) (e0 + m0) k1 k0).symm
    _ = ((e1 - e0) + (m1 - m0)) + (k1 - k0) := by
        rw [← sub_add_sub_comm e1 e0 m1 m0]
    _ = (e1 - e0) + ((m1 - m0) + (k1 - k0)) :=
        add_assoc (e1 - e0) (m1 - m0) (k1 - k0)

private theorem m28_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

/-- Reusable Implicit-Midpoint Newton–Hooke–Navier mechanical energy balance:
    from `M * (u1 - u0) = dt * ((F_drive - K * x_bar) - B_damp * u_bar + F_ext)` and
    `x1 - x0 = dt * u_bar` (`u_bar = (u1 + u0) / 2`, `x_bar = (x1 + x0) / 2`), kinetic + spring
    stored energy increment plus viscous damping equals transducer drive work plus external mechanical work. -/
theorem m28_mech_step_balance
    {M K B_damp dt F_drive F_ext x0 x1 u0 u1 x_bar u_bar : F}
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * ((F_drive - K * x_bar) - B_damp * u_bar + F_ext)) :
    (((M * sq u1) / 2 - (M * sq u0) / 2) + ((K * sq x1) / 2 - (K * sq x0) / 2)) +
      dt * (B_damp * sq u_bar) =
    dt * (F_drive * u_bar + F_ext * u_bar) := by
  let A := F_drive * u_bar
  let S := (K * x_bar) * u_bar
  let D := (B_damp * u_bar) * u_bar
  let E := F_ext * u_bar
  have h_kin_e :
      (M * sq u1) / 2 - (M * sq u0) / 2 = dt * (((A - S) - D) + E) := by
    rw [midpoint_quadratic_diff M u1 u0, ← h_ubar, h_newton,
        mul_assoc dt (((F_drive - K * x_bar) - B_damp * u_bar) + F_ext) u_bar,
        add_mul, sub_mul, sub_mul]
  have h_spr_e :
      (K * sq x1) / 2 - (K * sq x0) / 2 = dt * S := by
    rw [midpoint_quadratic_diff K x1 x0, ← h_xbar, h_kin]
    calc (K * (dt * u_bar)) * x_bar
      _ = ((K * dt) * u_bar) * x_bar := by rw [← mul_assoc K dt u_bar]
      _ = ((dt * K) * u_bar) * x_bar := by rw [mul_comm K dt]
      _ = dt * (K * (u_bar * x_bar)) := by
          rw [mul_assoc dt K u_bar, mul_assoc dt (K * u_bar) x_bar, mul_assoc K u_bar x_bar]
      _ = dt * S := by
          unfold S
          rw [mul_comm u_bar x_bar, ← mul_assoc K x_bar u_bar]
  have h_damp_e : dt * (B_damp * sq u_bar) = dt * D := by
    unfold sq D
    rw [← mul_assoc B_damp u_bar u_bar]
  have h_cancel_sd : ((((A - S) - D) + E) + S) + D = A + E := by
    calc ((((A - S) - D) + E) + S) + D
      _ = ((((A - S) - D) + S) + D) + E := by
          rw [m28_add_right_comm ((A - S) - D) E S,
              m28_add_right_comm (((A - S) - D) + S) E D]
      _ = ((((A - S) - D) + D) + S) + E := by
          rw [m28_add_right_comm ((A - S) - D) S D]
      _ = ((A - S) + S) + E := by
          rw [sub_add_cancel (A - S) D]
      _ = A + E := by
          rw [sub_add_cancel A S]
  rw [h_kin_e, h_spr_e, h_damp_e, ← mul_add, ← mul_add, h_cancel_sd]

/-- Shared rational inverse-gap secant identity for parallel-plate capacitors `C(x) = K_geom / (g0 - x)`
    and variable-air-gap solenoid inductors `L(x) = K_geom / (g0 - x)`:
    `((K_geom * (y0 * y1)) / (2 * ((g0 - x1) * (g0 - x0)))) * (x1 - x0) =
      (((K_geom / (g0 - x1)) - (K_geom / (g0 - x0))) * (y0 * y1)) / 2`. -/
theorem m28_inverse_gap_secant_identity
    (K_geom g0 x0 x1 y0 y1 : F)
    (hg0 : g0 - x0 ≠ 0) (hg1 : g0 - x1 ≠ 0) :
    ((K_geom * (y0 * y1)) / (2 * ((g0 - x1) * (g0 - x0)))) * (x1 - x0) =
      (((K_geom / (g0 - x1)) - (K_geom / (g0 - x0))) * (y0 * y1)) / 2 := by
  let d1 := g0 - x1
  let d0 := g0 - x0
  have hd10_ne : d1 * d0 ≠ 0 := mul_ne_zero hg1 hg0
  have h2d_ne : 2 * (d1 * d0) ≠ 0 := mul_ne_zero two_ne_zero hd10_ne
  have h_gap_diff : d0 - d1 = x1 - x0 := by
    unfold d0 d1
    calc (g0 - x0) - (g0 - x1)
      _ = (g0 - x0) + (x1 - g0) := by rw [sub_eq_add_neg (g0 - x0) (g0 - x1), neg_sub]
      _ = (x1 - g0) + (g0 - x0) := add_comm _ _
      _ = x1 - x0 := sub_add_sub_cancel x1 g0 x0
  have h_frac_diff : (K_geom / d1 - K_geom / d0) * (d1 * d0) = K_geom * (x1 - x0) := by
    rw [sub_mul]
    have ht1 : (K_geom / d1) * (d1 * d0) = K_geom * d0 := by
      rw [← mul_assoc (K_geom / d1) d1 d0, div_mul_cancel K_geom hg1]
    have ht0 : (K_geom / d0) * (d1 * d0) = K_geom * d1 := by
      rw [mul_comm d1 d0, ← mul_assoc (K_geom / d0) d0 d1, div_mul_cancel K_geom hg0]
    rw [ht1, ht0, ← mul_sub K_geom d0 d1, h_gap_diff]
  apply eq_of_mul_right_cancel h2d_ne
  have h_lhs :
      (((K_geom * (y0 * y1)) / (2 * (d1 * d0))) * (x1 - x0)) * (2 * (d1 * d0)) =
        (K_geom * (x1 - x0)) * (y0 * y1) := by
    rw [mul_assoc ((K_geom * (y0 * y1)) / (2 * (d1 * d0))) (x1 - x0) (2 * (d1 * d0)),
        mul_comm (x1 - x0) (2 * (d1 * d0)),
        ← mul_assoc ((K_geom * (y0 * y1)) / (2 * (d1 * d0))) (2 * (d1 * d0)) (x1 - x0),
        div_mul_cancel _ h2d_ne,
        mul_assoc K_geom (y0 * y1) (x1 - x0),
        mul_comm (y0 * y1) (x1 - x0),
        ← mul_assoc K_geom (x1 - x0) (y0 * y1)]
  have h_rhs :
      ((((K_geom / d1 - K_geom / d0) * (y0 * y1)) / 2) * (2 * (d1 * d0))) =
        (K_geom * (x1 - x0)) * (y0 * y1) := by
    rw [← mul_assoc (((K_geom / d1 - K_geom / d0) * (y0 * y1)) / 2) 2 (d1 * d0),
        div_mul_cancel _ two_ne_zero,
        mul_assoc (K_geom / d1 - K_geom / d0) (y0 * y1) (d1 * d0),
        mul_comm (y0 * y1) (d1 * d0),
        ← mul_assoc (K_geom / d1 - K_geom / d0) (d1 * d0) (y0 * y1),
        h_frac_diff]
  exact h_lhs.trans h_rhs.symm

/-! ### 1. Voltage-Form `(v, C(x))` Moving-Plate Co-Energy Work Split & 50% / 50% Battery Law -/

/-- **Theorem 31.1 (`emergent_moving_cap_coenergy_work_split`)**:
    Exact non-Taylor voltage-form `(v, C(x))` electromechanical work-energy decomposition over ANY
    `OrderedField F`: for arbitrary endpoint capacitances `C0, C1` and voltages `v0, v1`,
    midpoint electrical port work `((v1 + v0) / 2) * (C1 * v1 - C0 * v0)` splits **identically** into
    stored electrostatic field energy increment `((C1 * v1²) / 2 - (C0 * v0²) / 2)` plus mechanical
    co-energy plate work `((C1 - C0) * (v0 * v1)) / 2`! -/
theorem emergent_moving_cap_coenergy_work_split (C0 C1 v0 v1 : F) :
    ((v1 + v0) / 2) * (C1 * v1 - C0 * v0) =
      ((C1 * sq v1) / 2 - (C0 * sq v0) / 2) + ((C1 - C0) * (v0 * v1)) / 2 := by
  apply eq_of_mul_right_cancel two_ne_zero
  have h_lhs :
      (((v1 + v0) / 2) * (C1 * v1 - C0 * v0)) * 2 =
        (C1 * (v1 * v1) - C0 * (v0 * v1)) + (C1 * (v0 * v1) - C0 * (v0 * v0)) := by
    calc (((v1 + v0) / 2) * (C1 * v1 - C0 * v0)) * 2
      _ = (((v1 + v0) / 2) * 2) * (C1 * v1 - C0 * v0) := by
          rw [mul_assoc ((v1 + v0) / 2) (C1 * v1 - C0 * v0) 2,
              mul_comm (C1 * v1 - C0 * v0) 2,
              ← mul_assoc ((v1 + v0) / 2) 2 (C1 * v1 - C0 * v0)]
      _ = (v1 + v0) * (C1 * v1 - C0 * v0) := by
          rw [div_mul_cancel (v1 + v0) two_ne_zero]
      _ = v1 * (C1 * v1 - C0 * v0) + v0 * (C1 * v1 - C0 * v0) :=
          add_mul v1 v0 (C1 * v1 - C0 * v0)
      _ = (v1 * (C1 * v1) - v1 * (C0 * v0)) + (v0 * (C1 * v1) - v0 * (C0 * v0)) := by
          rw [mul_sub v1 (C1 * v1) (C0 * v0), mul_sub v0 (C1 * v1) (C0 * v0)]
      _ = (C1 * (v1 * v1) - C0 * (v0 * v1)) + (C1 * (v0 * v1) - C0 * (v0 * v0)) := by
          have p1 : v1 * (C1 * v1) = C1 * (v1 * v1) := by
            rw [← mul_assoc v1 C1 v1, mul_comm v1 C1, mul_assoc C1 v1 v1]
          have p2 : v1 * (C0 * v0) = C0 * (v0 * v1) := by
            rw [← mul_assoc v1 C0 v0, mul_comm v1 C0, mul_assoc C0 v1 v0, mul_comm v1 v0]
          have p3 : v0 * (C1 * v1) = C1 * (v0 * v1) := by
            rw [← mul_assoc v0 C1 v1, mul_comm v0 C1, mul_assoc C1 v0 v1]
          have p4 : v0 * (C0 * v0) = C0 * (v0 * v0) := by
            rw [← mul_assoc v0 C0 v0, mul_comm v0 C0, mul_assoc C0 v0 v0]
          rw [p1, p2, p3, p4]
  have h_rhs :
      (((C1 * sq v1) / 2 - (C0 * sq v0) / 2) + ((C1 - C0) * (v0 * v1)) / 2) * 2 =
        (C1 * (v1 * v1) - C0 * (v0 * v0)) + (C1 * (v0 * v1) - C0 * (v0 * v1)) := by
    unfold sq
    rw [add_mul, sub_mul,
        div_mul_cancel _ two_ne_zero,
        div_mul_cancel _ two_ne_zero,
        div_mul_cancel _ two_ne_zero,
        sub_mul C1 C0 (v0 * v1)]
  rw [h_lhs, h_rhs]
  exact m28_sub_swap (C1 * (v1 * v1)) (C0 * (v0 * v1)) (C1 * (v0 * v1)) (C0 * (v0 * v0))

/-- **Theorem 31.2 (`emergent_constant_voltage_fifty_fifty_law`)**:
    Out-of-the-Blue Constant-Voltage 50% / 50% Equipartition Law:
    Under constant-voltage actuation (`v1 = v0 = V`) across ANY finite capacitance transition `C0 → C1`,
    total battery work `V * (C1 * V - C0 * V) = (C1 - C0) * V²` splits **identically 50% / 50%** into
    stored electrostatic field energy `((C1 - C0) * V²) / 2` and mechanical actuator work
    `((C1 - C0) * V²) / 2` (which is strictly positive whenever `C0 < C1` and `V ≠ 0`). -/
theorem emergent_constant_voltage_fifty_fifty_law (C0 C1 V : F) :
    let dW_batt := V * (C1 * V - C0 * V)
    let dU_elec := (C1 * sq V) / 2 - (C0 * sq V) / 2
    let dW_mech := ((C1 - C0) * (V * V)) / 2
    dW_batt = (C1 - C0) * sq V ∧
    dU_elec = ((C1 - C0) * sq V) / 2 ∧
    dW_mech = ((C1 - C0) * sq V) / 2 ∧
    dU_elec = dW_mech ∧
    dW_batt = dU_elec + dW_mech ∧
    (C0 < C1 → V ≠ 0 → (0 : F) < dW_mech) := by
  intro dW_batt dU_elec dW_mech
  have h_batt : dW_batt = (C1 - C0) * sq V := by
    unfold dW_batt sq
    rw [← sub_mul C1 C0 V, mul_comm V ((C1 - C0) * V), mul_assoc (C1 - C0) V V]
  have h_ue : dU_elec = ((C1 - C0) * sq V) / 2 := by
    unfold dU_elec
    rw [m28_div_two_sub, ← sub_mul C1 C0 (sq V)]
  have h_wm : dW_mech = ((C1 - C0) * sq V) / 2 := rfl
  have h_eq : dU_elec = dW_mech := h_ue.trans h_wm.symm
  have h_split : dW_batt = dU_elec + dW_mech := by
    have h_gen := emergent_moving_cap_coenergy_work_split C0 C1 V V
    rw [m28_half_diag V] at h_gen
    exact h_gen
  have h_pos : C0 < C1 → V ≠ 0 → (0 : F) < dW_mech := by
    intro hC hV
    rw [h_wm]
    exact div_pos (OrderedField.mul_pos (sub_pos_of_lt hC) (sq_pos_of_ne_zero hV)) two_pos
  exact ⟨h_batt, h_ue, h_wm, h_eq, h_split, h_pos⟩

/-- **Theorem 31.3 (`emergent_voltage_form_mems_conservation`)**:
    Exact Coupled Electromechanical Energy Conservation in Voltage-Capacitance `(v, C(x))` Coordinates:
    coupling charge continuity `C1 * v1 - C0 * v0 = dt * i_bar` (`v_bar = (v1 + v0) / 2`),
    Newton plate mechanics `M * (u1 - u0) = dt * ((F_elec - K * x_bar) - B_damp * u_bar + F_ext)`
    (`x1 - x0 = dt * u_bar`, `u_bar = (u1 + u0) / 2`, `x_bar = (x1 + x0) / 2`), and the division-free
    secant electrostatic force law `F_elec * (x1 - x0) = ((C1 - C0) * (v0 * v1)) / 2` cancels internal
    co-energy mechanical work identically without Taylor linearization! -/
theorem emergent_voltage_form_mems_conservation
    {C0 C1 v0 v1 v_bar i_bar M K B_damp dt F_elec F_ext x0 x1 u0 u1 x_bar u_bar : F}
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_cap : C1 * v1 - C0 * v0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * ((F_elec - K * x_bar) - B_damp * u_bar + F_ext))
    (h_force : F_elec * (x1 - x0) = ((C1 - C0) * (v0 * v1)) / 2) :
    (((C1 * sq v1) / 2 + (M * sq u1) / 2 + (K * sq x1) / 2) -
     ((C0 * sq v0) / 2 + (M * sq u0) / 2 + (K * sq x0) / 2)) +
      dt * (B_damp * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar) := by
  let dU_C := (C1 * sq v1) / 2 - (C0 * sq v0) / 2
  let dU_M := (M * sq u1) / 2 - (M * sq u0) / 2
  let dU_K := (K * sq x1) / 2 - (K * sq x0) / 2
  have h_elec_split := emergent_moving_cap_coenergy_work_split C0 C1 v0 v1
  rw [← h_vbar, h_cap, ← h_force, h_kin] at h_elec_split
  have h_vdt : v_bar * (dt * i_bar) = dt * (v_bar * i_bar) := by
    rw [← mul_assoc v_bar dt i_bar, mul_comm v_bar dt, mul_assoc dt v_bar i_bar]
  have h_fdt : F_elec * (dt * u_bar) = dt * (F_elec * u_bar) := by
    rw [← mul_assoc F_elec dt u_bar, mul_comm F_elec dt, mul_assoc dt F_elec u_bar]
  rw [h_vdt, h_fdt] at h_elec_split
  have h_dUC : dU_C = dt * (v_bar * i_bar) - dt * (F_elec * u_bar) := by
    apply add_right_cancel (c := dt * (F_elec * u_bar))
    rw [sub_add_cancel]
    exact h_elec_split.symm
  have h_mech := m28_mech_step_balance h_ubar h_xbar h_kin h_newton
  rw [m28_three_energy_diff, add_assoc dU_C (dU_M + dU_K) (dt * (B_damp * sq u_bar)),
      h_dUC, h_mech, mul_add dt (F_elec * u_bar) (F_ext * u_bar),
      ← add_assoc (dt * (v_bar * i_bar) - dt * (F_elec * u_bar))
        (dt * (F_elec * u_bar)) (dt * (F_ext * u_bar)),
      sub_add_cancel (dt * (v_bar * i_bar)) (dt * (F_elec * u_bar)),
      ← mul_add]

/-- Unforced open-circuit (`i_bar = 0`, `F_ext = 0`) passive total energy decay of the voltage-form
    moving-plate MEMS transducer for `0 ≤ dt` and `0 ≤ B_damp`. -/
theorem emergent_voltage_form_mems_passive_decay
    {C0 C1 v0 v1 v_bar i_bar M K B_damp dt F_elec F_ext x0 x1 u0 u1 x_bar u_bar : F}
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_cap : C1 * v1 - C0 * v0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * ((F_elec - K * x_bar) - B_damp * u_bar + F_ext))
    (h_force : F_elec * (x1 - x0) = ((C1 - C0) * (v0 * v1)) / 2)
    (hi0 : i_bar = 0) (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt) (hB : (0 : F) ≤ B_damp) :
    ((C1 * sq v1) / 2 + (M * sq u1) / 2 + (K * sq x1) / 2) ≤
    ((C0 * sq v0) / 2 + (M * sq u0) / 2 + (K * sq x0) / 2) := by
  let E1 := (C1 * sq v1) / 2 + (M * sq u1) / 2 + (K * sq x1) / 2
  let E0 := (C0 * sq v0) / 2 + (M * sq u0) / 2 + (K * sq x0) / 2
  have h_cons : (E1 - E0) + dt * (B_damp * sq u_bar) = dt * (v_bar * i_bar + F_ext * u_bar) :=
    emergent_voltage_form_mems_conservation h_vbar h_cap h_ubar h_xbar h_kin h_newton h_force
  have h_rhs0 : dt * (v_bar * i_bar + F_ext * u_bar) = 0 := by
    rw [hi0, hF0, mul_zero, zero_mul, add_zero, mul_zero]
  have h_zero : (E1 - E0) + dt * (B_damp * sq u_bar) = 0 := h_cons.trans h_rhs0
  have h_diff : dt * (B_damp * sq u_bar) = E0 - E1 := by
    rw [eq_neg_of_add_eq_zero h_zero, neg_sub]
  have h_nn : (0 : F) ≤ dt * (B_damp * sq u_bar) :=
    mul_nonneg hdt (mul_nonneg hB (sq_nonneg u_bar))
  rw [h_diff] at h_nn
  exact hyst_sub_nonneg_iff.mp h_nn

def m28_cParallelPlate (epsA g0 x : F) : F :=
  epsA / (g0 - x)

def m28_fElecParallelPlate (epsA g0 x0 x1 v0 v1 : F) : F :=
  (epsA * (v0 * v1)) / (2 * ((g0 - x1) * (g0 - x0)))

/-- **Theorem 31.4 (`emergent_parallel_plate_voltage_secant_force`)**:
    Constructive Parallel-Plate Voltage-Form Secant Maxwell Force Witness (`C(x) = epsA / (g0 - x)`):
    for all sub-touchdown plate positions `x0 < g0` and `x1 < g0`, the singularity-free secant force
    `fElecParallelPlate = (epsA * v0 * v1) / (2 * (g0 - x1) * (g0 - x0))` satisfies the exact discrete
    co-energy force relation `F_elec * (x1 - x0) = ((C(x1) - C(x0)) * (v0 * v1)) / 2` with ZERO
    `if x1 = x0` branch and reduces at `(x, v)` to the Maxwell stress force `(epsA * v²) / (2 * (g0 - x)²)`. -/
theorem emergent_parallel_plate_voltage_secant_force
    (epsA g0 x0 x1 v0 v1 : F)
    (hx0 : x0 < g0) (hx1 : x1 < g0) :
    m28_fElecParallelPlate epsA g0 x0 x1 v0 v1 * (x1 - x0) =
      ((m28_cParallelPlate epsA g0 x1 - m28_cParallelPlate epsA g0 x0) * (v0 * v1)) / 2 ∧
    m28_fElecParallelPlate epsA g0 x0 x0 v0 v0 =
      (epsA * sq v0) / (2 * sq (g0 - x0)) := by
  refine ⟨?_, rfl⟩
  unfold m28_fElecParallelPlate m28_cParallelPlate
  exact m28_inverse_gap_secant_identity epsA g0 x0 x1 v0 v1
    (ne_of_gt (sub_pos_of_lt hx0)) (ne_of_gt (sub_pos_of_lt hx1))

/-! ### 2. Variable-Inductance `L(x)` Solenoid Reluctance Plunger Work Split & Conservation -/

/-- **Theorem 31.5 (`emergent_moving_ind_coenergy_work_split`)**:
    Exact Magnetic Moving-Inductance Co-Energy Work Split for ANY variable inductance `L0, L1` and
    coil currents `i0, i1`:
    `((i1 + i0) / 2) * (L1 * i1 - L0 * i0) = ((L1 * i1²) / 2 - (L0 * i0²) / 2) + ((L1 - L0) * (i0 * i1)) / 2`. -/
theorem emergent_moving_ind_coenergy_work_split (L0 L1 i0 i1 : F) :
    (((i1 + i0) / 2) * (L1 * i1 - L0 * i0) =
      ((L1 * sq i1) / 2 - (L0 * sq i0) / 2) + ((L1 - L0) * (i0 * i1)) / 2) ∧
    (L1 * i1 - L0 * i0 = (L1 - L0) * i1 + L0 * (i1 - i0)) := by
  refine ⟨emergent_moving_cap_coenergy_work_split L0 L1 i0 i1, ?_⟩
  rw [sub_mul L1 L0 i1, mul_sub L0 i1 i0, sub_add_sub_cancel]

/-- **Theorem 31.6 (`emergent_constant_current_fifty_fifty_law`)**:
    Constant-Current Solenoid 50% / 50% Magnetic Co-Energy Pull-In Law:
    under constant-current coil excitation (`i1 = i0 = I`) across ANY finite plunger displacement
    (`L0 → L1`), total magnetic flux-linkage work `I * (L1 * I - L0 * I) = (L1 - L0) * I²` splits
    **identically 50% into stored magnetic field energy `((L1 - L0) * I²) / 2` and 50% into mechanical
    plunger work `((L1 - L0) * I²) / 2`** (strictly positive whenever `L0 < L1` and `I ≠ 0`). -/
theorem emergent_constant_current_fifty_fifty_law (L0 L1 I : F) :
    let dPhi    := L1 * I - L0 * I
    let dW_flux := I * dPhi
    let dU_mag  := (L1 * sq I) / 2 - (L0 * sq I) / 2
    let dW_mech := ((L1 - L0) * (I * I)) / 2
    dPhi = (L1 - L0) * I ∧
    dW_flux = (L1 - L0) * sq I ∧
    dU_mag = ((L1 - L0) * sq I) / 2 ∧
    dW_mech = ((L1 - L0) * sq I) / 2 ∧
    dU_mag = dW_mech ∧
    dW_flux = dU_mag + dW_mech ∧
    (L0 < L1 → I ≠ 0 → (0 : F) < dW_mech) := by
  intro dPhi dW_flux dU_mag dW_mech
  refine ⟨(sub_mul L1 L0 I).symm, ?_⟩
  exact emergent_constant_voltage_fifty_fifty_law L0 L1 I

/-- **Theorem 31.7 (`emergent_solenoid_reluctance_actuator_conservation`)**:
    Exact Coupled Electromechanical Conservation for a Variable-Inductance `L(x)` Resistive Solenoid
    Reluctance Plunger Actuator:
    from Faraday + Ohmic winding law `L1 * i1 - L0 * i0 = dt * (v_bar - R * i_bar)` (`i_bar = (i1 + i0) / 2`),
    Newton plunger dynamics `M * (u1 - u0) = dt * ((F_mag - K * x_bar) - B_damp * u_bar + F_ext)`
    (`x1 - x0 = dt * u_bar`, `u_bar = (u1 + u0) / 2`, `x_bar = (x1 + x0) / 2`), and secant reluctance
    force `F_mag * (x1 - x0) = ((L1 - L0) * (i0 * i1)) / 2`, total magnetic + kinetic + spring stored
    energy change plus coil Joule heat and plunger viscous heat equals total electrical + mechanical work! -/
theorem emergent_solenoid_reluctance_actuator_conservation
    {L0 L1 i0 i1 i_bar v_bar R M K B_damp dt F_mag F_ext x0 x1 u0 u1 x_bar u_bar : F}
    (h_ibar : i_bar = (i1 + i0) / 2)
    (h_coil : L1 * i1 - L0 * i0 = dt * (v_bar - R * i_bar))
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * ((F_mag - K * x_bar) - B_damp * u_bar + F_ext))
    (h_force : F_mag * (x1 - x0) = ((L1 - L0) * (i0 * i1)) / 2) :
    (((L1 * sq i1) / 2 + (M * sq u1) / 2 + (K * sq x1) / 2) -
     ((L0 * sq i0) / 2 + (M * sq u0) / 2 + (K * sq x0) / 2)) +
      dt * (R * sq i_bar + B_damp * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar) := by
  let dU_L := (L1 * sq i1) / 2 - (L0 * sq i0) / 2
  let dU_M := (M * sq u1) / 2 - (M * sq u0) / 2
  let dU_K := (K * sq x1) / 2 - (K * sq x0) / 2
  have h_mag_split := (emergent_moving_ind_coenergy_work_split L0 L1 i0 i1).1
  rw [← h_ibar, h_coil, ← h_force, h_kin] at h_mag_split
  have h_coil_pow :
      i_bar * (dt * (v_bar - R * i_bar)) = dt * (v_bar * i_bar) - dt * (R * sq i_bar) := by
    unfold sq
    calc i_bar * (dt * (v_bar - R * i_bar))
      _ = (i_bar * dt) * (v_bar - R * i_bar) := (mul_assoc i_bar dt (v_bar - R * i_bar)).symm
      _ = dt * (i_bar * (v_bar - R * i_bar)) := by
          rw [mul_comm i_bar dt, mul_assoc dt i_bar (v_bar - R * i_bar)]
      _ = dt * (v_bar * i_bar - R * (i_bar * i_bar)) := by
          rw [mul_sub i_bar v_bar (R * i_bar), mul_comm i_bar v_bar,
              ← mul_assoc i_bar R i_bar, mul_comm i_bar R, mul_assoc R i_bar i_bar]
      _ = dt * (v_bar * i_bar) - dt * (R * (i_bar * i_bar)) :=
          mul_sub dt (v_bar * i_bar) (R * (i_bar * i_bar))
  have h_fdt : F_mag * (dt * u_bar) = dt * (F_mag * u_bar) := by
    rw [← mul_assoc F_mag dt u_bar, mul_comm F_mag dt, mul_assoc dt F_mag u_bar]
  rw [h_coil_pow, h_fdt] at h_mag_split
  have h_dUL_R :
      dU_L + dt * (R * sq i_bar) = dt * (v_bar * i_bar) - dt * (F_mag * u_bar) := by
    apply add_right_cancel (c := dt * (F_mag * u_bar))
    rw [sub_add_cancel]
    calc (dU_L + dt * (R * sq i_bar)) + dt * (F_mag * u_bar)
      _ = (dU_L + dt * (F_mag * u_bar)) + dt * (R * sq i_bar) :=
          m28_add_right_comm dU_L (dt * (R * sq i_bar)) (dt * (F_mag * u_bar))
      _ = (dt * (v_bar * i_bar) - dt * (R * sq i_bar)) + dt * (R * sq i_bar) := by
          rw [← h_mag_split]
      _ = dt * (v_bar * i_bar) := sub_add_cancel _ _
  have h_mech := m28_mech_step_balance h_ubar h_xbar h_kin h_newton
  rw [m28_three_energy_diff, mul_add dt (R * sq i_bar) (B_damp * sq u_bar),
      add_add_add_comm dU_L (dU_M + dU_K) (dt * (R * sq i_bar)) (dt * (B_damp * sq u_bar)),
      h_dUL_R, h_mech, mul_add dt (F_mag * u_bar) (F_ext * u_bar),
      ← add_assoc (dt * (v_bar * i_bar) - dt * (F_mag * u_bar))
        (dt * (F_mag * u_bar)) (dt * (F_ext * u_bar)),
      sub_add_cancel (dt * (v_bar * i_bar)) (dt * (F_mag * u_bar)),
      ← mul_add]

/-- Shorted-winding unforced (`v_bar = 0`, `F_ext = 0`) unconditional passive energy decay of the
    variable-inductance resistive solenoid actuator for `0 ≤ dt`, `0 ≤ R`, and `0 ≤ B_damp`. -/
theorem emergent_solenoid_reluctance_passive_decay
    {L0 L1 i0 i1 i_bar v_bar R M K B_damp dt F_mag F_ext x0 x1 u0 u1 x_bar u_bar : F}
    (h_ibar : i_bar = (i1 + i0) / 2)
    (h_coil : L1 * i1 - L0 * i0 = dt * (v_bar - R * i_bar))
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * ((F_mag - K * x_bar) - B_damp * u_bar + F_ext))
    (h_force : F_mag * (x1 - x0) = ((L1 - L0) * (i0 * i1)) / 2)
    (hv0 : v_bar = 0) (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R) (hB : (0 : F) ≤ B_damp) :
    ((L1 * sq i1) / 2 + (M * sq u1) / 2 + (K * sq x1) / 2) ≤
    ((L0 * sq i0) / 2 + (M * sq u0) / 2 + (K * sq x0) / 2) := by
  let E1 := (L1 * sq i1) / 2 + (M * sq u1) / 2 + (K * sq x1) / 2
  let E0 := (L0 * sq i0) / 2 + (M * sq u0) / 2 + (K * sq x0) / 2
  let Q_diss := dt * (R * sq i_bar + B_damp * sq u_bar)
  have h_cons : (E1 - E0) + Q_diss = dt * (v_bar * i_bar + F_ext * u_bar) :=
    emergent_solenoid_reluctance_actuator_conservation
      h_ibar h_coil h_ubar h_xbar h_kin h_newton h_force
  have h_rhs0 : dt * (v_bar * i_bar + F_ext * u_bar) = 0 := by
    rw [hv0, hF0, zero_mul, zero_mul, add_zero, mul_zero]
  have h_zero : (E1 - E0) + Q_diss = 0 := h_cons.trans h_rhs0
  have h_diff : Q_diss = E0 - E1 := by
    rw [eq_neg_of_add_eq_zero h_zero, neg_sub]
  have h_nn : (0 : F) ≤ Q_diss :=
    mul_nonneg hdt
      (add_nonneg (mul_nonneg hR (sq_nonneg i_bar)) (mul_nonneg hB (sq_nonneg u_bar)))
  rw [h_diff] at h_nn
  exact hyst_sub_nonneg_iff.mp h_nn

def m28_lAirGapSolenoid (muN2A g0 x : F) : F :=
  muN2A / (g0 - x)

def m28_fMagAirGapSolenoid (muN2A g0 x0 x1 i0 i1 : F) : F :=
  (muN2A * (i0 * i1)) / (2 * ((g0 - x1) * (g0 - x0)))

/-- **Theorem 31.8 (`emergent_solenoid_airgap_reluctance_secant_force`)**:
    Constructive Air-Gap Reluctance Solenoid Plunger Witness (`L(x) = (N² μ₀ A_core) / (g0 - x)`):
    for all air-gap positions `x0 < g0` and `x1 < g0`, the singularity-free secant reluctance pull force
    `fMagAirGapSolenoid = (muN2A * i0 * i1) / (2 * (g0 - x1) * (g0 - x0))` satisfies
    `F_mag * (x1 - x0) = ((L(x1) - L(x0)) * (i0 * i1)) / 2` identically and reduces on the diagonal
    `(x, i)` to Maxwell's magnetic pull-force formula `(N² μ₀ A_core * i²) / (2 * (g0 - x)²)`. -/
theorem emergent_solenoid_airgap_reluctance_secant_force
    (muN2A g0 x0 x1 i0 i1 : F)
    (hx0 : x0 < g0) (hx1 : x1 < g0) :
    m28_fMagAirGapSolenoid muN2A g0 x0 x1 i0 i1 * (x1 - x0) =
      ((m28_lAirGapSolenoid muN2A g0 x1 - m28_lAirGapSolenoid muN2A g0 x0) * (i0 * i1)) / 2 ∧
    m28_fMagAirGapSolenoid muN2A g0 x0 x0 i0 i0 =
      (muN2A * sq i0) / (2 * sq (g0 - x0)) := by
  refine ⟨?_, rfl⟩
  unfold m28_fMagAirGapSolenoid m28_lAirGapSolenoid
  exact m28_inverse_gap_secant_identity muN2A g0 x0 x1 i0 i1
    (ne_of_gt (sub_pos_of_lt hx0)) (ne_of_gt (sub_pos_of_lt hx1))

/-! ### 3. Coupled Piezoelectric Crystal Transducer & Curie-Lippmann Direct-Converse Reciprocity -/

/-- **Theorem 31.9 (`emergent_piezoelectric_general_reciprocity_defect`)**:
    General Non-Reciprocal Piezoelectric Energy Identity (Zero Thermodynamic Potentials Assumed!):
    Given distinct direct polarization coupling `e_direct` (`q = C_S * v + e_direct * x`,
    Jacques & Pierre Curie 1880) and converse stress coupling `e_converse`
    (`F_restore_bar = k_E * x_bar - e_converse * v_bar`, Gabriel Lippmann 1881), Implicit-Midpoint
    charge continuity `q1 - q0 = dt * i_bar` and Newton crystal dynamics
    `M * (u1 - u0) = dt * (F_ext - F_restore_bar - B_damp * u_bar)` force the exact step balance:
    `Δ((C_S * v²) / 2 + (M * u²) / 2 + (k_E * x²) / 2) + dt * (B_damp * u_bar²) =`
    `dt * (v_bar * i_bar + F_ext * u_bar) + dt * ((e_converse - e_direct) * (v_bar * u_bar))`! -/
theorem emergent_piezoelectric_general_reciprocity_defect
    {C_S k_E e_direct e_converse M B_damp dt q0 q1 v0 v1 v_bar i_bar
     x0 x1 u0 u1 x_bar u_bar F_restore_bar F_ext : F}
    (hq0 : q0 = C_S * v0 + e_direct * x0)
    (hq1 : q1 = C_S * v1 + e_direct * x1)
    (h_restore : F_restore_bar = k_E * x_bar - e_converse * v_bar)
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * (F_ext - F_restore_bar - B_damp * u_bar)) :
    (((C_S * sq v1) / 2 + (M * sq u1) / 2 + (k_E * sq x1) / 2) -
     ((C_S * sq v0) / 2 + (M * sq u0) / 2 + (k_E * sq x0) / 2)) +
      dt * (B_damp * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar) +
      dt * ((e_converse - e_direct) * (v_bar * u_bar)) := by
  let dU_C := (C_S * sq v1) / 2 - (C_S * sq v0) / 2
  let dU_M := (M * sq u1) / 2 - (M * sq u0) / 2
  let dU_K := (k_E * sq x1) / 2 - (k_E * sq x0) / 2
  have h_dq : q1 - q0 = C_S * (v1 - v0) + e_direct * (dt * u_bar) := by
    rw [hq1, hq0, ← sub_add_sub_comm (C_S * v1) (C_S * v0) (e_direct * x1) (e_direct * x0),
        ← mul_sub C_S v1 v0, ← mul_sub e_direct x1 x0, h_kin]
  have h_elec :
      dt * (v_bar * i_bar) = dU_C + dt * (e_direct * (v_bar * u_bar)) := by
    have hv_dt : dt * (v_bar * i_bar) = v_bar * (q1 - q0) := by
      rw [h_charge, ← mul_assoc v_bar dt i_bar, mul_comm v_bar dt, mul_assoc dt v_bar i_bar]
    have hv_cap : v_bar * (C_S * (v1 - v0)) = dU_C := by
      unfold dU_C
      rw [midpoint_quadratic_diff C_S v1 v0, ← h_vbar, mul_comm v_bar (C_S * (v1 - v0))]
    have hv_dir : v_bar * (e_direct * (dt * u_bar)) = dt * (e_direct * (v_bar * u_bar)) := by
      calc v_bar * (e_direct * (dt * u_bar))
        _ = (v_bar * e_direct) * (dt * u_bar) := (mul_assoc v_bar e_direct (dt * u_bar)).symm
        _ = (e_direct * dt) * (v_bar * u_bar) := by
            rw [mul_comm v_bar e_direct, mul_mul_mul_comm e_direct v_bar dt u_bar]
        _ = dt * (e_direct * (v_bar * u_bar)) := by
            rw [mul_comm e_direct dt, mul_assoc dt e_direct (v_bar * u_bar)]
    rw [hv_dt, h_dq, mul_add v_bar (C_S * (v1 - v0)) (e_direct * (dt * u_bar)), hv_cap, hv_dir]
  have h_dUC : dU_C = dt * (v_bar * i_bar) - dt * (e_direct * (v_bar * u_bar)) := by
    apply add_right_cancel (c := dt * (e_direct * (v_bar * u_bar)))
    rw [sub_add_cancel]
    exact h_elec.symm
  have h_newton_std :
      M * (u1 - u0) = dt * (((e_converse * v_bar - k_E * x_bar) - B_damp * u_bar) + F_ext) := by
    have h_rearr :
        (F_ext - (k_E * x_bar - e_converse * v_bar)) - B_damp * u_bar =
          ((e_converse * v_bar - k_E * x_bar) - B_damp * u_bar) + F_ext := by
      calc (F_ext - (k_E * x_bar - e_converse * v_bar)) - B_damp * u_bar
        _ = ((e_converse * v_bar - k_E * x_bar) + F_ext) - B_damp * u_bar := by
            rw [sub_eq_add_neg F_ext (k_E * x_bar - e_converse * v_bar),
                neg_sub (k_E * x_bar) (e_converse * v_bar),
                add_comm F_ext (e_converse * v_bar - k_E * x_bar)]
        _ = ((e_converse * v_bar - k_E * x_bar) - B_damp * u_bar) + F_ext := by
            rw [sub_eq_add_neg ((e_converse * v_bar - k_E * x_bar) + F_ext) (B_damp * u_bar),
                m28_add_right_comm (e_converse * v_bar - k_E * x_bar) F_ext (-(B_damp * u_bar)),
                ← sub_eq_add_neg (e_converse * v_bar - k_E * x_bar) (B_damp * u_bar)]
    rw [h_newton, h_restore, h_rearr]
  have h_mech := m28_mech_step_balance h_ubar h_xbar h_kin h_newton_std
  have h_conv_assoc : (e_converse * v_bar) * u_bar = e_converse * (v_bar * u_bar) :=
    mul_assoc e_converse v_bar u_bar
  rw [h_conv_assoc] at h_mech
  rw [m28_three_energy_diff, add_assoc dU_C (dU_M + dU_K) (dt * (B_damp * sq u_bar)),
      h_dUC, h_mech]
  let W_e := dt * (v_bar * i_bar)
  let W_f := dt * (F_ext * u_bar)
  let P_d := dt * (e_direct * (v_bar * u_bar))
  let P_c := dt * (e_converse * (v_bar * u_bar))
  have h_defect : P_c - P_d = dt * ((e_converse - e_direct) * (v_bar * u_bar)) := by
    unfold P_c P_d
    rw [← mul_sub dt (e_converse * (v_bar * u_bar)) (e_direct * (v_bar * u_bar)),
        ← sub_mul e_converse e_direct (v_bar * u_bar)]
  calc (W_e - P_d) + dt * (e_converse * (v_bar * u_bar) + F_ext * u_bar)
    _ = (W_e - P_d) + (P_c + W_f) := by
        rw [mul_add dt (e_converse * (v_bar * u_bar)) (F_ext * u_bar)]
    _ = (W_e - P_d) + (W_f + P_c) := by rw [add_comm P_c W_f]
    _ = (W_e + W_f) + (P_c - P_d) := by
        rw [sub_eq_add_neg W_e P_d,
            add_add_add_comm W_e (-P_d) W_f P_c,
            add_comm (-P_d) P_c,
            ← sub_eq_add_neg P_c P_d]
    _ = dt * (v_bar * i_bar + F_ext * u_bar) +
          dt * ((e_converse - e_direct) * (v_bar * u_bar)) := by
        unfold W_e W_f
        rw [← mul_add dt (v_bar * i_bar) (F_ext * u_bar), h_defect]

/-- **Theorem 31.10 (`emergent_piezoelectric_direct_converse_conservation`)**:
    Exact First-Law Electromechanical Conservation of a Reciprocal Piezoelectric Crystal Transducer:
    under Curie-Lippmann reciprocity (`q = C_S * v + e_p * x`, `F_restore_bar = k_E * x_bar - e_p * v_bar`),
    the direct polarization power `+ dt * (e_p * v_bar * u_bar)` and converse piezoelectric mechanical
    power `- dt * (e_p * v_bar * u_bar)` **cancel identically**, conserving the uncoupled quadratic
    crystal energy `(C_S * v²) / 2 + (M * u²) / 2 + (k_E * x²) / 2`! -/
theorem emergent_piezoelectric_direct_converse_conservation
    {C_S k_E e_p M B_damp dt q0 q1 v0 v1 v_bar i_bar
     x0 x1 u0 u1 x_bar u_bar F_restore_bar F_ext : F}
    (hq0 : q0 = C_S * v0 + e_p * x0)
    (hq1 : q1 = C_S * v1 + e_p * x1)
    (h_restore : F_restore_bar = k_E * x_bar - e_p * v_bar)
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * (F_ext - F_restore_bar - B_damp * u_bar)) :
    (((C_S * sq v1) / 2 + (M * sq u1) / 2 + (k_E * sq x1) / 2) -
     ((C_S * sq v0) / 2 + (M * sq u0) / 2 + (k_E * sq x0) / 2)) +
      dt * (B_damp * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar) := by
  have h_gen := emergent_piezoelectric_general_reciprocity_defect
    hq0 hq1 h_restore h_vbar h_charge h_ubar h_xbar h_kin h_newton
  rw [sub_self e_p, zero_mul, mul_zero, add_zero] at h_gen
  exact h_gen

/-- **Theorem 31.11 (`emergent_piezoelectric_curie_lippmann_reciprocity_iff`)**:
    Emergent Necessity & Sufficiency of Curie Brothers / Lippmann Piezoelectric Reciprocity:
    across any active electro-mechanical step (`dt ≠ 0`, `v_bar ≠ 0`, `u_bar ≠ 0`), First-Law energy
    conservation holds **IF AND ONLY IF** the direct polarization coefficient equals the converse
    mechanical stress coefficient (`e_direct = e_converse`); any mismatch `e_direct ≠ e_converse`
    strictly violates First-Law energy conservation! -/
theorem emergent_piezoelectric_curie_lippmann_reciprocity_iff
    {C_S k_E e_direct e_converse M B_damp dt q0 q1 v0 v1 v_bar i_bar
     x0 x1 u0 u1 x_bar u_bar F_restore_bar F_ext : F}
    (hq0 : q0 = C_S * v0 + e_direct * x0)
    (hq1 : q1 = C_S * v1 + e_direct * x1)
    (h_restore : F_restore_bar = k_E * x_bar - e_converse * v_bar)
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * (F_ext - F_restore_bar - B_damp * u_bar))
    (h_dt_nz : dt ≠ 0) (h_v_nz : v_bar ≠ 0) (h_u_nz : u_bar ≠ 0) :
    ((((C_S * sq v1) / 2 + (M * sq u1) / 2 + (k_E * sq x1) / 2) -
      ((C_S * sq v0) / 2 + (M * sq u0) / 2 + (k_E * sq x0) / 2)) +
       dt * (B_damp * sq u_bar) =
     dt * (v_bar * i_bar + F_ext * u_bar)) ↔
    e_direct = e_converse := by
  have h_gen := emergent_piezoelectric_general_reciprocity_defect
    hq0 hq1 h_restore h_vbar h_charge h_ubar h_xbar h_kin h_newton
  constructor
  · intro h_cons
    have h_def0 : dt * ((e_converse - e_direct) * (v_bar * u_bar)) = 0 := by
      apply add_left_cancel (a := dt * (v_bar * i_bar + F_ext * u_bar))
      rw [add_zero]
      exact h_gen.symm.trans h_cons
    have h_inner0 : (e_converse - e_direct) * (v_bar * u_bar) = 0 := by
      apply m28_eq_of_mul_left_cancel h_dt_nz
      rw [h_def0, mul_zero]
    have h_diff0 : e_converse - e_direct = 0 := by
      apply eq_of_mul_right_cancel (mul_ne_zero h_v_nz h_u_nz)
      rw [h_inner0, zero_mul]
    exact (sub_eq_zero_iff.mp h_diff0).symm
  · intro h_eq
    rw [← h_eq, sub_self, zero_mul, mul_zero, add_zero] at h_gen
    exact h_gen

/-- Unforced (`i_bar = 0` or `v_bar = 0`, and `F_ext = 0`) passive energy decay of a reciprocal
    piezoelectric crystal resonator for `0 ≤ dt` and `0 ≤ B_damp`. -/
theorem emergent_piezoelectric_passive_decay
    {C_S k_E e_p M B_damp dt q0 q1 v0 v1 v_bar i_bar
     x0 x1 u0 u1 x_bar u_bar F_restore_bar F_ext : F}
    (hq0 : q0 = C_S * v0 + e_p * x0)
    (hq1 : q1 = C_S * v1 + e_p * x1)
    (h_restore : F_restore_bar = k_E * x_bar - e_p * v_bar)
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * (F_ext - F_restore_bar - B_damp * u_bar))
    (h_elec0 : i_bar = 0 ∨ v_bar = 0)
    (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt) (hB : (0 : F) ≤ B_damp) :
    ((C_S * sq v1) / 2 + (M * sq u1) / 2 + (k_E * sq x1) / 2) ≤
    ((C_S * sq v0) / 2 + (M * sq u0) / 2 + (k_E * sq x0) / 2) := by
  let E1 := (C_S * sq v1) / 2 + (M * sq u1) / 2 + (k_E * sq x1) / 2
  let E0 := (C_S * sq v0) / 2 + (M * sq u0) / 2 + (k_E * sq x0) / 2
  have h_cons : (E1 - E0) + dt * (B_damp * sq u_bar) = dt * (v_bar * i_bar + F_ext * u_bar) :=
    emergent_piezoelectric_direct_converse_conservation
      hq0 hq1 h_restore h_vbar h_charge h_ubar h_xbar h_kin h_newton
  have h_vi0 : v_bar * i_bar = 0 := by
    cases h_elec0 with
    | inl hi => rw [hi, mul_zero]
    | inr hv => rw [hv, zero_mul]
  have h_rhs0 : dt * (v_bar * i_bar + F_ext * u_bar) = 0 := by
    rw [h_vi0, hF0, zero_mul, add_zero, mul_zero]
  have h_zero : (E1 - E0) + dt * (B_damp * sq u_bar) = 0 := h_cons.trans h_rhs0
  have h_diff : dt * (B_damp * sq u_bar) = E0 - E1 := by
    rw [eq_neg_of_add_eq_zero h_zero, neg_sub]
  have h_nn : (0 : F) ≤ dt * (B_damp * sq u_bar) :=
    mul_nonneg hdt (mul_nonneg hB (sq_nonneg u_bar))
  rw [h_diff] at h_nn
  exact hyst_sub_nonneg_iff.mp h_nn

/-- **Theorem 31.12 (`emergent_piezoelectric_open_circuit_stiffening`)**:
    Emergent Piezoelectric Open-Circuit Elastic Stiffening (`k_D = k_E + e_p² / C_S > k_E`):
    across ANY open-circuit deformation (`q1 = q0`) of a piezoelectric crystal with `0 < C_S`,
    trapped polarization charge induces a counter-field `C_S * (v1 - v0) = -(e_p * (x1 - x0))`
    that stiffens the incremental mechanical restoring force from short-circuit stiffness `k_E`
    to `k_D = k_E + (e_p²) / C_S` (strictly stiffer `k_E < k_D` whenever `e_p ≠ 0`). -/
theorem emergent_piezoelectric_open_circuit_stiffening
    {C_S k_E e_p q0 q1 v0 v1 x0 x1 : F}
    (hCS : (0 : F) < C_S)
    (hq0 : q0 = C_S * v0 + e_p * x0)
    (hq1 : q1 = C_S * v1 + e_p * x1)
    (h_open : q1 = q0) :
    ((k_E * x1 - e_p * v1) - (k_E * x0 - e_p * v0) =
      (k_E + sq e_p / C_S) * (x1 - x0)) ∧
    (e_p ≠ 0 → k_E < k_E + sq e_p / C_S) := by
  have hCS_ne : C_S ≠ 0 := ne_of_gt hCS
  refine ⟨?_, ?_⟩
  · have h_qdiff : C_S * (v1 - v0) + e_p * (x1 - x0) = 0 := by
      have h0 : q1 - q0 = 0 := by rw [h_open, sub_self]
      rw [hq1, hq0, ← sub_add_sub_comm (C_S * v1) (C_S * v0) (e_p * x1) (e_p * x0),
          ← mul_sub C_S v1 v0, ← mul_sub e_p x1 x0] at h0
      exact h0
    have h_cv : C_S * (v1 - v0) = -(e_p * (x1 - x0)) :=
      eq_neg_of_add_eq_zero (by rw [add_comm]; exact h_qdiff)
    apply m28_eq_of_mul_left_cancel hCS_ne
    have h_fdiff :
        (k_E * x1 - e_p * v1) - (k_E * x0 - e_p * v0) =
          k_E * (x1 - x0) - e_p * (v1 - v0) := by
      calc (k_E * x1 - e_p * v1) - (k_E * x0 - e_p * v0)
        _ = (k_E * x1 + (-(e_p * v1))) + ((-(k_E * x0)) + e_p * v0) := by
            rw [sub_eq_add_neg (k_E * x1 - e_p * v1) (k_E * x0 - e_p * v0),
                sub_eq_add_neg (k_E * x1) (e_p * v1),
                sub_eq_add_neg (k_E * x0) (e_p * v0),
                neg_add, neg_neg]
        _ = (k_E * x1 - k_E * x0) - (e_p * v1 - e_p * v0) := by
            rw [add_add_add_comm,
                ← sub_eq_add_neg (k_E * x1) (k_E * x0),
                add_comm (-(e_p * v1)) (e_p * v0),
                ← sub_eq_add_neg (e_p * v0) (e_p * v1),
                ← neg_sub (e_p * v1) (e_p * v0),
                ← sub_eq_add_neg (k_E * x1 - k_E * x0) (e_p * v1 - e_p * v0)]
        _ = k_E * (x1 - x0) - e_p * (v1 - v0) := by
            rw [← mul_sub k_E x1 x0, ← mul_sub e_p v1 v0]
    have h_lhs :
        C_S * ((k_E * x1 - e_p * v1) - (k_E * x0 - e_p * v0)) =
          (C_S * k_E + sq e_p) * (x1 - x0) := by
      unfold sq
      rw [h_fdiff, mul_sub C_S (k_E * (x1 - x0)) (e_p * (v1 - v0)),
          ← mul_assoc C_S k_E (x1 - x0),
          ← mul_assoc C_S e_p (v1 - v0), mul_comm C_S e_p, mul_assoc e_p C_S (v1 - v0),
          h_cv, mul_neg e_p (e_p * (x1 - x0)),
          sub_eq_add_neg ((C_S * k_E) * (x1 - x0)) (-(e_p * (e_p * (x1 - x0)))),
          neg_neg, ← mul_assoc e_p e_p (x1 - x0), ← add_mul]
    have h_rhs :
        C_S * ((k_E + sq e_p / C_S) * (x1 - x0)) =
          (C_S * k_E + sq e_p) * (x1 - x0) := by
      rw [← mul_assoc C_S (k_E + sq e_p / C_S) (x1 - x0),
          mul_add C_S k_E (sq e_p / C_S),
          mul_div_cancel_left (sq e_p) hCS_ne]
    exact h_lhs.trans h_rhs.symm
  · intro hep
    have h_pos : (0 : F) < sq e_p / C_S := div_pos (sq_pos_of_ne_zero hep) hCS
    have h_lt := OrderedField.add_lt_add_left h_pos k_E
    rw [add_zero] at h_lt
    exact h_lt

/-- **Theorem 31.13 (`emergent_piezoelectric_free_capacitance_enhancement`)**:
    Dual Free-vs-Clamped Piezoelectric Capacitance Enhancement (`C_T = C_S + e_p² / k_E > C_S`):
    under zero mechanical stress (`k_E * x - e_p * v = 0`, `0 < k_E`), converse piezoelectric strain
    enhances total crystal charge storage from clamped capacitance `C_S` to free capacitance
    `C_T = C_S + (e_p²) / k_E` (strictly larger `C_S < C_T` whenever `e_p ≠ 0`). -/
theorem emergent_piezoelectric_free_capacitance_enhancement
    {C_S k_E e_p q v x : F}
    (hkE : (0 : F) < k_E)
    (hq : q = C_S * v + e_p * x)
    (h_free : k_E * x - e_p * v = 0) :
    (q = (C_S + sq e_p / k_E) * v) ∧
    (e_p ≠ 0 → C_S < C_S + sq e_p / k_E) := by
  have hkE_ne : k_E ≠ 0 := ne_of_gt hkE
  refine ⟨?_, ?_⟩
  · have h_kx : k_E * x = e_p * v := sub_eq_zero_iff.mp h_free
    apply m28_eq_of_mul_left_cancel hkE_ne
    have h_lhs : k_E * q = (k_E * C_S + sq e_p) * v := by
      unfold sq
      rw [hq, mul_add k_E (C_S * v) (e_p * x),
          ← mul_assoc k_E C_S v,
          ← mul_assoc k_E e_p x, mul_comm k_E e_p, mul_assoc e_p k_E x,
          h_kx, ← mul_assoc e_p e_p v, ← add_mul]
    have h_rhs : k_E * ((C_S + sq e_p / k_E) * v) = (k_E * C_S + sq e_p) * v := by
      rw [← mul_assoc k_E (C_S + sq e_p / k_E) v,
          mul_add k_E C_S (sq e_p / k_E),
          mul_div_cancel_left (sq e_p) hkE_ne]
    exact h_lhs.trans h_rhs.symm
  · intro hep
    have h_pos : (0 : F) < sq e_p / k_E := div_pos (sq_pos_of_ne_zero hep) hkE
    have h_lt := OrderedField.add_lt_add_left h_pos C_S
    rw [add_zero] at h_lt
    exact h_lt

/-! ### 4. Parametric Varactor / Moving-Plate Capacitance-Modulation Pump Gain -/

/-- **Theorem 31.14 (`emergent_parametric_varactor_pump_gain`)**:
    Out-of-the-Blue Parametric Varactor / Moving-Plate Pump Amplification:
    when an external mechanical or optical pump reduces capacitance `C0 → C1` (`0 < C1 < C0`) across
    an open-circuit step holding non-zero signal charge `q0 ≠ 0` (`C0 * v0 = q0`, `C1 * v1 = q0`):
    1. The extra stored electrical signal energy equals the **exact mechanical/optical pump work**
       `(C1 * v1²) / 2 - (C0 * v0²) / 2 = - (((C1 - C0) * (v0 * v1)) / 2)`,
    2. Closed-form charge-domain gain:
       `(C1 * v1²) / 2 - (C0 * v0²) / 2 = ((C0 - C1) * q0²) / (2 * (C0 * C1))`,
    3. Stored electrical signal energy **strictly amplifies**:
       `0 < (C1 * v1²) / 2 - (C0 * v0²) / 2`! -/
theorem emergent_parametric_varactor_pump_gain
    {C0 C1 v0 v1 q0 : F}
    (hC1_pos : (0 : F) < C1)
    (h_pump : C1 < C0)
    (hq_nz : q0 ≠ 0)
    (hq0 : C0 * v0 = q0)
    (hq1 : C1 * v1 = q0) :
    ((C1 * sq v1) / 2 - (C0 * sq v0) / 2 = - (((C1 - C0) * (v0 * v1)) / 2)) ∧
    ((C1 * sq v1) / 2 - (C0 * sq v0) / 2 = ((C0 - C1) * sq q0) / (2 * (C0 * C1))) ∧
    ((0 : F) < (C1 * sq v1) / 2 - (C0 * sq v0) / 2) := by
  have hC0_pos : (0 : F) < C0 := OrderedField.lt_trans hC1_pos h_pump
  have hCC_pos : (0 : F) < C0 * C1 := OrderedField.mul_pos hC0_pos hC1_pos
  have h2CC_pos : (0 : F) < 2 * (C0 * C1) := OrderedField.mul_pos two_pos hCC_pos
  have h2CC_ne : 2 * (C0 * C1) ≠ 0 := ne_of_gt h2CC_pos
  have h_work_eq :
      (C1 * sq v1) / 2 - (C0 * sq v0) / 2 = - (((C1 - C0) * (v0 * v1)) / 2) := by
    have h_split := emergent_moving_cap_coenergy_work_split C0 C1 v0 v1
    have h_dq0 : C1 * v1 - C0 * v0 = 0 := by rw [hq1, hq0, sub_self]
    rw [h_dq0, mul_zero] at h_split
    exact eq_neg_of_add_eq_zero (by rw [add_comm]; exact h_split.symm)
  have h_flip_pump :
      - (((C1 - C0) * (v0 * v1)) / 2) = ((C0 - C1) * (v0 * v1)) / 2 := by
    rw [m28_neg_div_two, ← neg_mul (C1 - C0) (v0 * v1), neg_sub C1 C0]
  have h_gain_eq :
      (C1 * sq v1) / 2 - (C0 * sq v0) / 2 = ((C0 - C1) * sq q0) / (2 * (C0 * C1)) := by
    rw [h_work_eq, h_flip_pump]
    apply eq_of_mul_right_cancel h2CC_ne
    have h_lhs :
        (((C0 - C1) * (v0 * v1)) / 2) * (2 * (C0 * C1)) = (C0 - C1) * sq q0 := by
      unfold sq
      rw [← mul_assoc (((C0 - C1) * (v0 * v1)) / 2) 2 (C0 * C1),
          div_mul_cancel _ two_ne_zero,
          mul_assoc (C0 - C1) (v0 * v1) (C0 * C1),
          mul_comm (v0 * v1) (C0 * C1),
          mul_mul_mul_comm C0 C1 v0 v1,
          hq0, hq1]
    have h_rhs :
        (((C0 - C1) * sq q0) / (2 * (C0 * C1))) * (2 * (C0 * C1)) = (C0 - C1) * sq q0 :=
      div_mul_cancel _ h2CC_ne
    exact h_lhs.trans h_rhs.symm
  have h_gain_pos : (0 : F) < (C1 * sq v1) / 2 - (C0 * sq v0) / 2 := by
    rw [h_gain_eq]
    exact div_pos
      (OrderedField.mul_pos (sub_pos_of_lt h_pump) (sq_pos_of_ne_zero hq_nz))
      h2CC_pos
  exact ⟨h_work_eq, h_gain_eq, h_gain_pos⟩

/-- **Theorem 31.15 (`emergent_parametric_zero_crossing_free_reset`)**:
    Zero-Cost Parametric Reset at Signal Zero-Crossing (`v1 = v0 = 0`):
    restoring capacitance `C1 → C0` at the LC tank zero-voltage crossing (`v = 0`) requires ZERO
    mechanical/optical pump work and loses ZERO stored electrical energy! -/
theorem emergent_parametric_zero_crossing_free_reset (C1 C0 : F) :
    ((C0 * sq (0 : F)) / 2 - (C1 * sq (0 : F)) / 2 = 0) ∧
    (- (((C0 - C1) * ((0 : F) * (0 : F))) / 2) = 0) := by
  unfold sq
  have h_zdiv : (0 : F) / 2 = 0 := by
    rw [div_eq_mul_inv, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [mul_zero, mul_zero, mul_zero, h_zdiv, sub_self]
  · rw [mul_zero, mul_zero, h_zdiv, neg_zero]

/-- **Theorem 31.16 (`emergent_parametric_full_cycle_net_gain_pos`)**:
    Complete Two-Stroke Degenerate Parametric Amplifier Cycle Theorem (Rayleigh / Manley-Rowe Pump):
    combining Stroke 1 (pumping `C_max → C_min` with `0 < C_min < C_max` at peak trapped charge `q0 ≠ 0`)
    with Stroke 2 (resetting `C_min → C_max` at zero voltage crossing `v = 0`) restores capacitance
    periodically (`C_max → C_min → C_max`) while injecting strictly positive net electrical energy
    `dU_stroke1 + dU_stroke2 = ((C_max - C_min) * q0²) / (2 * (C_max * C_min)) > 0` per half-period! -/
theorem emergent_parametric_full_cycle_net_gain_pos
    {C_max C_min v0 v1 q0 : F}
    (hC_min : (0 : F) < C_min)
    (h_mod : C_min < C_max)
    (hq_nz : q0 ≠ 0)
    (hq0 : C_max * v0 = q0)
    (hq1 : C_min * v1 = q0) :
    let dU_stroke1 := (C_min * sq v1) / 2 - (C_max * sq v0) / 2
    let dU_stroke2 := (C_max * sq (0 : F)) / 2 - (C_min * sq (0 : F)) / 2
    (dU_stroke1 + dU_stroke2 = ((C_max - C_min) * sq q0) / (2 * (C_max * C_min))) ∧
    ((0 : F) < dU_stroke1 + dU_stroke2) := by
  intro dU_stroke1 dU_stroke2
  have h1 := emergent_parametric_varactor_pump_gain hC_min h_mod hq_nz hq0 hq1
  have h2 := (emergent_parametric_zero_crossing_free_reset C_min C_max).1
  unfold dU_stroke1 dU_stroke2
  rw [h2, add_zero]
  exact ⟨h1.2.1, h1.2.2⟩

end PiezoelectricSolenoidAndParametricPumpModule
