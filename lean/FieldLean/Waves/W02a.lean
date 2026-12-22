import FieldLean.Core
import FieldLean.Waves.W01

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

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
    Membraneless GF5 Vortex Constant-Voltage 50% / 50% Equipartition Law:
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
    Membraneless GF5 Vortex Parametric Varactor / Moving-Plate Pump Amplification:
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

/-! ## Module 32: Emergent Electrochemical Intercalation Batteries, Nernst-Gibbs Open-Circuit Potential, Butler-Volmer Reaction Overpotential Passivity, & Two-Battery State-of-Charge Equalization Bregman Mixing Loss -/

section ElectrochemicalBatteryAndBregmanMixingModule

variable {F : Type u} [OrderedField F]

private theorem m29_neg_lt_neg {a b : F} (h : a < b) : -b < -a := by
  apply lt_of_sub_pos
  have hid : (-a) - (-b) = b - a := by
    rw [sub_eq_add_neg (-a) (-b), neg_neg, add_comm (-a) b, ← sub_eq_add_neg]
  rw [hid]
  exact sub_pos_of_lt h

private theorem m29_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) :
    a + c < b + d := by
  apply lt_of_sub_pos
  rw [← sub_add_sub_comm b a d c]
  exact add_pos (sub_pos_of_lt hab) (sub_pos_of_lt hcd)

private theorem m29_two_mul (x : F) : 2 * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m29_two_mul_two : (2 : F) * 2 = 4 := by
  show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, add_mul, one_mul]

private theorem m29_diff_sq (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m29_quad_secant_nonneg (q0 q1 : F) :
    (0 : F) ≤ (sq q1 + q1 * q0) + sq q0 := by
  have h4_id : 4 * ((sq q1 + q1 * q0) + sq q0) = sq (2 * q1 + q0) + 3 * sq q0 := by
    unfold sq
    have h3 : (3 : F) = (1 + 1) + 1 := rfl
    have h4 : (4 : F) = (1 + 1) + (1 + 1) := rfl
    have h_two_q1 : (2 * q1) * (2 * q1) = 4 * (q1 * q1) := by
      calc (2 * q1) * (2 * q1)
        _ = (2 * 2) * (q1 * q1) := mul_mul_mul_comm 2 q1 2 q1
        _ = 4 * (q1 * q1) := by rw [m29_two_mul_two]
    have h_cross : (2 * q1) * q0 + q0 * (2 * q1) = 4 * (q1 * q0) := by
      have hc1 : (2 * q1) * q0 = 2 * (q1 * q0) := mul_assoc 2 q1 q0
      have hc2 : q0 * (2 * q1) = 2 * (q1 * q0) := by
        rw [mul_comm q0 (2 * q1), mul_assoc 2 q1 q0]
      rw [hc1, hc2, ← add_mul]
      rfl
    have h_q0_sum : (q0 * q0) + 3 * (q0 * q0) = 4 * (q0 * q0) := by
      calc (q0 * q0) + 3 * (q0 * q0)
        _ = 1 * (q0 * q0) + 3 * (q0 * q0) := by rw [one_mul]
        _ = (1 + 3) * (q0 * q0) := (add_mul 1 3 (q0 * q0)).symm
        _ = 4 * (q0 * q0) := by
            have h13 : (1 : F) + 3 = 4 := by
              rw [h3, h4, add_comm 1 ((1 + 1) + 1), add_assoc (1 + 1) 1 1]
            rw [h13]
    calc 4 * ((q1 * q1 + q1 * q0) + q0 * q0)
      _ = (4 * (q1 * q1) + 4 * (q1 * q0)) + 4 * (q0 * q0) := by rw [mul_add, mul_add]
      _ = (((2 * q1) * (2 * q1) + ((2 * q1) * q0 + q0 * (2 * q1))) + (q0 * q0)) + 3 * (q0 * q0) := by
          rw [← h_two_q1, ← h_cross, ← h_q0_sum, ← add_assoc]
      _ = (2 * q1 + q0) * (2 * q1 + q0) + 3 * (q0 * q0) := by
          have hexp : (2 * q1 + q0) * (2 * q1 + q0) =
              ((2 * q1) * (2 * q1) + ((2 * q1) * q0 + q0 * (2 * q1))) + (q0 * q0) := by
            rw [add_mul, mul_add, mul_add, ← add_assoc,
                add_assoc ((2 * q1) * (2 * q1)) ((2 * q1) * q0) (q0 * (2 * q1))]
          rw [hexp]
  have h_rhs_nn : (0 : F) ≤ sq (2 * q1 + q0) + 3 * sq q0 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt three_pos) (sq_nonneg q0))
  rw [← h4_id] at h_rhs_nn
  have hm := mul_nonneg (le_of_lt (inv_pos four_pos)) h_rhs_nn
  rw [← mul_assoc (inv 4) 4 _, inv_mul_cancel four_ne_zero, one_mul] at hm
  exact hm

private theorem m29_quartic_bregman_sos (q qf : F) :
    (sq (sq q) - sq (sq qf)) - 4 * ((qf * sq qf) * (q - qf)) =
      sq (q - qf) * (sq (q + qf) + 2 * sq qf) := by
  have h_q4 : sq (sq q) - sq (sq qf) = (q - qf) * ((q + qf) * (sq q + sq qf)) := by
    calc sq (sq q) - sq (sq qf)
      _ = (sq q - sq qf) * (sq q + sq qf) := (m29_diff_sq (sq q) (sq qf)).symm
      _ = ((q - qf) * (q + qf)) * (sq q + sq qf) := by rw [m29_diff_sq q qf]
      _ = (q - qf) * ((q + qf) * (sq q + sq qf)) := mul_assoc (q - qf) (q + qf) _
  have h_4qf3 : 4 * ((qf * sq qf) * (q - qf)) = (q - qf) * ((2 * qf) * (2 * sq qf)) := by
    calc 4 * ((qf * sq qf) * (q - qf))
      _ = (q - qf) * (4 * (qf * sq qf)) := by
          rw [mul_comm (qf * sq qf) (q - qf), ← mul_assoc 4 (q - qf) _,
              mul_comm 4 (q - qf), mul_assoc (q - qf) 4 _]
      _ = (q - qf) * ((2 * 2) * (qf * sq qf)) := by rw [m29_two_mul_two]
      _ = (q - qf) * ((2 * qf) * (2 * sq qf)) := by rw [mul_mul_mul_comm 2 2 qf (sq qf)]
  have h_sum_sq : sq q + sq qf = (sq q - sq qf) + 2 * sq qf := by
    rw [m29_two_mul (sq qf), ← add_assoc (sq q - sq qf) (sq qf) (sq qf),
        sub_add_cancel (sq q) (sq qf)]
  have h_sub_2qf : (q + qf) - 2 * qf = q - qf := by
    rw [m29_two_mul qf, ← sub_add_sub_comm q qf qf qf, sub_self, add_zero]
  have h_cubic :
      (q + qf) * (sq q + sq qf) - (2 * qf) * (2 * sq qf) =
        (q - qf) * (sq (q + qf) + 2 * sq qf) := by
    calc (q + qf) * (sq q + sq qf) - (2 * qf) * (2 * sq qf)
      _ = ((q + qf) * (sq q - sq qf) + (q + qf) * (2 * sq qf)) - (2 * qf) * (2 * sq qf) := by
          rw [h_sum_sq, mul_add (q + qf) (sq q - sq qf) (2 * sq qf)]
      _ = (q + qf) * (sq q - sq qf) + ((q + qf) * (2 * sq qf) - (2 * qf) * (2 * sq qf)) := by
          rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
      _ = (q - qf) * sq (q + qf) + (q - qf) * (2 * sq qf) := by
          have h1 : (q + qf) * (sq q - sq qf) = (q - qf) * sq (q + qf) := by
            rw [← m29_diff_sq q qf, mul_comm (q + qf) ((q - qf) * (q + qf)),
                mul_assoc (q - qf) (q + qf) (q + qf)]
            rfl
          have h2 : (q + qf) * (2 * sq qf) - (2 * qf) * (2 * sq qf) = (q - qf) * (2 * sq qf) := by
            rw [← sub_mul (q + qf) (2 * qf) (2 * sq qf), h_sub_2qf]
          rw [h1, h2]
      _ = (q - qf) * (sq (q + qf) + 2 * sq qf) := (mul_add _ _ _).symm
  rw [h_q4, h_4qf3, ← mul_sub (q - qf), h_cubic, ← mul_assoc (q - qf) (q - qf)]
  rfl

private theorem m29_finSum_telescope_fwd : ∀ (K : Nat) (f : Nat → F),
    finSum K (fun k => f (k.val + 1) - f k.val) = f K - f 0
  | 0, f => (sub_self (f 0)).symm
  | n + 1, f => by
    show finSum n (fun k => f ((castSuccFin k).val + 1) - f (castSuccFin k).val) +
           (f ((lastFin n).val + 1) - f (lastFin n).val) = f (n + 1) - f 0
    have h_head :
        finSum n (fun k => f ((castSuccFin k).val + 1) - f (castSuccFin k).val) =
        finSum n (fun k => f (k.val + 1) - f k.val) := rfl
    rw [h_head, m29_finSum_telescope_fwd n f, add_comm]
    exact sub_add_sub_cancel (f (n + 1)) (f n) (f 0)

private theorem m29_maxF_pos_neg_decomp [DecidableRel (fun a b : F => a < b)] (w : F) :
    maxF w 0 - maxF (-w) 0 = w := by
  unfold maxF
  cases OrderedField.lt_trichotomy w 0 with
  | inl hlt =>
    have h_nw_pos : (0 : F) < -w := neg_pos_of_neg hlt
    have h_not_nw_lt : ¬ (-w < 0) := hyst_not_lt_iff_le.mpr (le_of_lt h_nw_pos)
    rw [if_pos hlt, if_neg h_not_nw_lt, sub_eq_add_neg, zero_add, neg_neg]
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, neg_zero, sub_self]
    | inr hgt =>
      have h_not_w_lt : ¬ (w < 0) := hyst_not_lt_iff_le.mpr (le_of_lt hgt)
      have h_nw_lt : -w < 0 := by
        have hn := m29_neg_lt_neg hgt
        rw [neg_zero] at hn
        exact hn
      rw [if_neg h_not_w_lt, if_pos h_nw_lt, sub_zero]

/-! ### 32.1 Butler-Volmer Interfacial Reaction Overpotential Kinetics -/

/-- Operational experimental definition of a current-driven electrochemical reaction overpotential
    `eta_BV(i)`:
    1. Detailed-balance exchange equilibrium: zero overpotential at zero net reaction current (`eta_BV 0 = 0`),
    2. Strict monotonicity of activation overpotential with reaction current (`i1 < i2 → eta_BV i1 < eta_BV i2`). -/
structure IsButlerVolmerOverpotential (eta_BV : F → F) : Prop where
  zero_current : eta_BV 0 = 0
  strict_mono  : ∀ i1 i2 : F, i1 < i2 → eta_BV i1 < eta_BV i2

/-- Asymmetric **Butler-Volmer anodic-minus-cathodic reaction current**:
    `i_BV(η) = I_0 · (exp(α_a · η) - exp(-α_c · η))`,
    built directly from operational Boltzmann activation laws (`BoltzmannExpLaw exp`). -/
def butlerVolmerCurrent (I_0 alpha_a alpha_c : F) (exp : F → F) (eta : F) : F :=
  I_0 * (exp (alpha_a * eta) - exp (-(alpha_c * eta)))

/-- Symmetric single-electron-barrier (`α_a = α_c = α`) hyperbolic-sine Butler-Volmer law:
    `i_BV,sym(η) = I_0 · (exp(α · η) - exp(-α · η)) = 2 I_0 sinh(α η)`. -/
def symmetricSinhBVCurrent (I_0 alpha : F) (exp : F → F) (eta : F) : F :=
  I_0 * (exp (alpha * eta) - exp (-(alpha * eta)))

/-- **Theorem 32.1 (`overpotential_law_strict_pos_heat`)**:
    Any current-driven overpotential law `IsButlerVolmerOverpotential eta_BV` strictly dissipates
    positive interfacial reaction heat `0 < eta_BV i * i` for every non-zero current `i ≠ 0`. -/
theorem overpotential_law_strict_pos_heat {eta_BV : F → F}
    (hbv : IsButlerVolmerOverpotential eta_BV) {i : F} (hi : i ≠ 0) :
    (0 : F) < eta_BV i * i := by
  have hd : IsDriftDiffusionDiode eta_BV := ⟨hbv.zero_current, hbv.strict_mono⟩
  rw [mul_comm]
  exact diode_strict_pos_power hd hi

/-- **Theorem 32.2 (`overpotential_law_nonneg_heat`)**:
    For every reaction current `i : F`, `0 ≤ eta_BV i * i`. -/
theorem overpotential_law_nonneg_heat {eta_BV : F → F}
    (hbv : IsButlerVolmerOverpotential eta_BV) (i : F) :
    (0 : F) ≤ eta_BV i * i := by
  have hd : IsDriftDiffusionDiode eta_BV := ⟨hbv.zero_current, hbv.strict_mono⟩
  rw [mul_comm]
  exact diode_nonneg_power hd i

/-- **Theorem 32.3 (`butler_volmer_is_drift_diffusion_diode`)**:
    For exchange current `0 < I_0` and anodic/cathodic charge-transfer coefficients
    `0 < alpha_a`, `0 < alpha_c`, the asymmetric Butler-Volmer current law
    `butlerVolmerCurrent I_0 alpha_a alpha_c exp` satisfies `IsDriftDiffusionDiode`
    (detailed-balance zero current at `η = 0` and strict monotonicity across ALL anodic and
    cathodic overpotentials). -/
theorem butler_volmer_is_drift_diffusion_diode {I_0 alpha_a alpha_c : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (haa : (0 : F) < alpha_a) (hac : (0 : F) < alpha_c)
    (hexp : BoltzmannExpLaw exp) :
    IsDriftDiffusionDiode (butlerVolmerCurrent I_0 alpha_a alpha_c exp) := by
  refine ⟨?_, ?_⟩
  · unfold butlerVolmerCurrent
    rw [mul_zero, mul_zero, neg_zero, hexp.exp_zero, sub_self, mul_zero]
  · intro eta1 eta2 hlt
    unfold butlerVolmerCurrent
    have h_anod_arg : alpha_a * eta1 < alpha_a * eta2 := mul_lt_mul_of_pos_left hlt haa
    have h_anod_exp : exp (alpha_a * eta1) < exp (alpha_a * eta2) :=
      hexp.strict_mono _ _ h_anod_arg
    have h_cath_arg : -(alpha_c * eta2) < -(alpha_c * eta1) :=
      m29_neg_lt_neg (mul_lt_mul_of_pos_left hlt hac)
    have h_cath_exp : exp (-(alpha_c * eta2)) < exp (-(alpha_c * eta1)) :=
      hexp.strict_mono _ _ h_cath_arg
    have h_neg_cath : -(exp (-(alpha_c * eta1))) < -(exp (-(alpha_c * eta2))) :=
      m29_neg_lt_neg h_cath_exp
    have h_diff :
        exp (alpha_a * eta1) - exp (-(alpha_c * eta1)) <
          exp (alpha_a * eta2) - exp (-(alpha_c * eta2)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact m29_add_lt_add h_anod_exp h_neg_cath
    exact mul_lt_mul_of_pos_left h_diff hI0

/-- **Theorem 32.4 (`butler_volmer_strict_pos_overpotential_heat`)**:
    Asymmetric Butler-Volmer electrode kinetics strictly dissipates positive interfacial reaction
    heat `0 < eta * butlerVolmerCurrent I_0 alpha_a alpha_c exp eta` for every non-zero anodic
    OR cathodic overpotential `eta ≠ 0`! -/
theorem butler_volmer_strict_pos_overpotential_heat {I_0 alpha_a alpha_c : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (haa : (0 : F) < alpha_a) (hac : (0 : F) < alpha_c)
    (hexp : BoltzmannExpLaw exp) {eta : F} (heta : eta ≠ 0) :
    (0 : F) < eta * butlerVolmerCurrent I_0 alpha_a alpha_c exp eta :=
  diode_strict_pos_power (butler_volmer_is_drift_diffusion_diode hI0 haa hac hexp) heta

/-- **Theorem 32.5 (`butler_volmer_nonneg_overpotential_heat`)**:
    For all overpotentials `eta : F`, `0 ≤ eta * butlerVolmerCurrent I_0 alpha_a alpha_c exp eta`. -/
theorem butler_volmer_nonneg_overpotential_heat {I_0 alpha_a alpha_c : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (haa : (0 : F) < alpha_a) (hac : (0 : F) < alpha_c)
    (hexp : BoltzmannExpLaw exp) (eta : F) :
    (0 : F) ≤ eta * butlerVolmerCurrent I_0 alpha_a alpha_c exp eta :=
  diode_nonneg_power (butler_volmer_is_drift_diffusion_diode hI0 haa hac hexp) eta

/-- **Theorem 32.6 (`butler_volmer_anodic_cathodic_reciprocity`)**:
    Reversing overpotential polarity swaps anodic and cathodic transfer coefficients and negates
    net Faradaic current (`i_BV(I_0, α_a, α_c; -η) = - i_BV(I_0, α_c, α_a; η)`) purely algebraically
    without assuming `exp(x + y) = exp(x) exp(y)`. -/
theorem butler_volmer_anodic_cathodic_reciprocity
    (I_0 alpha_a alpha_c : F) (exp : F → F) (eta : F) :
    butlerVolmerCurrent I_0 alpha_a alpha_c exp (-eta) =
      -(butlerVolmerCurrent I_0 alpha_c alpha_a exp eta) := by
  unfold butlerVolmerCurrent
  rw [mul_neg alpha_a eta, mul_neg alpha_c eta, neg_neg, ← neg_sub, mul_neg]

/-- **Theorem 32.7 (`symmetric_sinh_bv_is_butler_volmer`)**:
    The symmetric hyperbolic-sine Butler-Volmer law (`α_a = α_c = α > 0`) coincides with
    `butlerVolmerCurrent I_0 alpha alpha exp`, satisfies both `IsDriftDiffusionDiode` and
    `IsButlerVolmerOverpotential`, is strictly odd (`i_sym(-η) = -i_sym(η)`), and strictly
    dissipates positive reaction heat for all `η ≠ 0`. -/
theorem symmetric_sinh_bv_is_butler_volmer {I_0 alpha : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (ha : (0 : F) < alpha) (hexp : BoltzmannExpLaw exp) :
    (∀ eta : F, symmetricSinhBVCurrent I_0 alpha exp eta =
      butlerVolmerCurrent I_0 alpha alpha exp eta) ∧
    IsDriftDiffusionDiode (symmetricSinhBVCurrent I_0 alpha exp) ∧
    IsButlerVolmerOverpotential (symmetricSinhBVCurrent I_0 alpha exp) ∧
    (∀ eta : F, symmetricSinhBVCurrent I_0 alpha exp (-eta) =
      -(symmetricSinhBVCurrent I_0 alpha exp eta)) ∧
    (∀ eta : F, eta ≠ 0 → (0 : F) < eta * symmetricSinhBVCurrent I_0 alpha exp eta) := by
  have hd : IsDriftDiffusionDiode (symmetricSinhBVCurrent I_0 alpha exp) :=
    butler_volmer_is_drift_diffusion_diode hI0 ha ha hexp
  refine ⟨fun _ => rfl, hd, ⟨hd.zero_bias, hd.strict_mono⟩, ?_, ?_⟩
  · intro eta
    exact butler_volmer_anodic_cathodic_reciprocity I_0 alpha alpha exp eta
  · intro eta heta
    exact diode_strict_pos_power hd heta

/-! ### 32.2 Nernst-Gibbs Intercalation Cell & Round-Trip Charge/Discharge Hysteresis Loss -/

/-- Operational thermodynamic discrete-gradient law for an electrochemical intercalation electrode
    with open-circuit Nernst chemical potential `mu_ocv(q)`, stored chemical Gibbs free energy
    `G_chem(q)`, and division-free secant chemical potential `mu_sec(q0, q1)`:
    1. Equilibrium consistency: `mu_sec q q = mu_ocv q`,
    2. Strict thermodynamic stability / monotonicity: `q1 < q2 → mu_ocv q1 < mu_ocv q2`,
    3. Exact discrete Gibbs work identity: `(q1 - q0) * mu_sec q0 q1 = G_chem q1 - G_chem q0`. -/
structure IntercalationGibbsLaw (mu_ocv G_chem : F → F) (mu_sec : F → F → F) : Prop where
  diag_eq     : ∀ q : F, mu_sec q q = mu_ocv q
  strict_mono : ∀ q1 q2 : F, q1 < q2 → mu_ocv q1 < mu_ocv q2
  secant_eq   : ∀ q0 q1 : F, (q1 - q0) * mu_sec q0 q1 = G_chem q1 - G_chem q0

/-- Cubic intercalation open-circuit chemical potential around plateau voltage `E0`:
    `μ_ocv(q) = E0 + k1 · q + k3 · q³` (`0 < k1`, `0 ≤ k3`). -/
def muIntercalation (E0 k1 k3 q : F) : F :=
  E0 + k1 * q + k3 * (q * sq q)

/-- Exact polynomial (division-by-variable-free!) secant chemical potential `μ_sec(q0, q1)`:
    `μ_sec(q0, q1) = E0 + (k1 · (q1 + q0)) / 2 + ((k3 · (q1 + q0)) · (q1² + q0²)) / 4`. -/
def muSecIntercalation (E0 k1 k3 q0 q1 : F) : F :=
  E0 + (k1 * (q1 + q0)) / 2 + ((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4

/-- Stored chemical Gibbs free energy of intercalation:
    `G_chem(q) = E0 · q + (1/2) k1 · q² + (1/4) k3 · q⁴`. -/
def gIntercalation (E0 k1 k3 q : F) : F :=
  E0 * q + (k1 * sq q) / 2 + (k3 * sq (sq q)) / 4

private theorem m29_muIntercalation_diff_factor (E0 k1 k3 q0 q1 : F) :
    muIntercalation E0 k1 k3 q1 - muIntercalation E0 k1 k3 q0 =
      (q1 - q0) * (k1 + k3 * ((sq q1 + q1 * q0) + sq q0)) := by
  unfold muIntercalation sq
  have h_e0_cancel :
      ((E0 + k1 * q1) + k3 * (q1 * (q1 * q1))) - ((E0 + k1 * q0) + k3 * (q0 * (q0 * q0))) =
        (k1 * q1 - k1 * q0) + (k3 * (q1 * (q1 * q1)) - k3 * (q0 * (q0 * q0))) := by
    rw [← sub_add_sub_comm (E0 + k1 * q1) (E0 + k1 * q0),
        ← sub_add_sub_comm E0 E0 (k1 * q1) (k1 * q0), sub_self, zero_add]
  have h_cube : q1 * (q1 * q1) - q0 * (q0 * q0) =
      (q1 - q0) * ((q1 * q1 + q1 * q0) + q0 * q0) := by
    calc q1 * (q1 * q1) - q0 * (q0 * q0)
      _ = ((q1 * (q1 * q1) - q0 * (q1 * q1)) + (q1 * (q1 * q0) - q0 * (q1 * q0))) +
          (q1 * (q0 * q0) - q0 * (q0 * q0)) := by
          have m1 : q0 * (q1 * q1) = q1 * (q1 * q0) := by
            rw [← mul_assoc q0 q1 q1, mul_comm q0 q1, mul_assoc q1 q0 q1, mul_comm q0 q1]
          have m2 : q0 * (q1 * q0) = q1 * (q0 * q0) := by
            rw [← mul_assoc q0 q1 q0, mul_comm q0 q1, mul_assoc q1 q0 q0]
          rw [m1, m2, sub_add_sub_cancel, sub_add_sub_cancel]
      _ = ((q1 - q0) * (q1 * q1) + (q1 - q0) * (q1 * q0)) + (q1 - q0) * (q0 * q0) := by
          rw [← sub_mul, ← sub_mul, ← sub_mul]
      _ = (q1 - q0) * ((q1 * q1 + q1 * q0) + q0 * q0) := by rw [← mul_add, ← mul_add]
  rw [h_e0_cancel, ← mul_sub k1 q1 q0, ← mul_sub k3, h_cube,
      mul_comm k1 (q1 - q0), ← mul_assoc k3 (q1 - q0) _,
      mul_comm k3 (q1 - q0), mul_assoc (q1 - q0) k3 _, ← mul_add (q1 - q0)]

/-- **Theorem 32.8 (`muIntercalation_strict_mono`)**:
    For any Nernst plateau `E0 : F`, linear slope `0 < k1`, and cubic phase-steepening `0 ≤ k3`,
    `muIntercalation E0 k1 k3` is strictly increasing with intercalated charge `q`. -/
theorem muIntercalation_strict_mono (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) :
    ∀ q1 q2 : F, q1 < q2 → muIntercalation E0 k1 k3 q1 < muIntercalation E0 k1 k3 q2 := by
  intro q1 q2 hlt
  apply lt_of_sub_pos
  rw [m29_muIntercalation_diff_factor]
  have h_fac_pos : (0 : F) < k1 + k3 * ((sq q2 + q2 * q1) + sq q1) :=
    add_pos_of_pos_of_nonneg hk1 (mul_nonneg hk3 (m29_quad_secant_nonneg q1 q2))
  exact OrderedField.mul_pos (sub_pos_of_lt hlt) h_fac_pos

/-- **Theorem 32.9 (`cubic_intercalation_satisfies_gibbs_law`)**:
    `muIntercalation`, `gIntercalation`, and `muSecIntercalation` satisfy `IntercalationGibbsLaw`
    exactly with zero division-by-variable singularity. -/
theorem cubic_intercalation_satisfies_gibbs_law (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) :
    IntercalationGibbsLaw
      (muIntercalation E0 k1 k3)
      (gIntercalation E0 k1 k3)
      (muSecIntercalation E0 k1 k3) := by
  refine ⟨?_, muIntercalation_strict_mono E0 hk1 hk3, ?_⟩
  · intro q
    unfold muSecIntercalation muIntercalation
    have h_t1 : (k1 * (q + q)) / 2 = k1 * q := by
      rw [← m29_two_mul q, ← mul_assoc k1 2 q, mul_comm k1 2, mul_assoc 2 k1 q,
          mul_comm 2 (k1 * q), mul_div_cancel_right _ two_ne_zero]
    have h_t2 : ((k3 * (q + q)) * (sq q + sq q)) / 4 = k3 * (q * sq q) := by
      apply eq_of_mul_right_cancel four_ne_zero
      rw [div_mul_cancel _ four_ne_zero, ← m29_two_mul q, ← m29_two_mul (sq q)]
      calc (k3 * (2 * q)) * (2 * sq q)
        _ = (k3 * q) * ((2 * 2) * sq q) := by
            rw [mul_comm 2 q, ← mul_assoc k3 q 2, mul_assoc (k3 * q) 2 (2 * sq q),
                ← mul_assoc 2 2 (sq q)]
        _ = (k3 * (q * sq q)) * 4 := by
            rw [m29_two_mul_two, mul_comm 4 (sq q), ← mul_assoc (k3 * q) (sq q) 4,
                mul_assoc k3 q (sq q)]
    rw [h_t1, h_t2]
  · intro q0 q1
    unfold muSecIntercalation gIntercalation
    apply eq_of_mul_right_cancel four_ne_zero
    have h_half4 : ∀ X : F, (X / 2) * 4 = X * 2 := by
      intro X
      rw [← m29_two_mul_two, ← mul_assoc (X / 2) 2 2, div_mul_cancel X two_ne_zero]
    have h_diff4 : (q1 - q0) * ((q1 + q0) * (sq q1 + sq q0)) = sq (sq q1) - sq (sq q0) := by
      calc (q1 - q0) * ((q1 + q0) * (sq q1 + sq q0))
        _ = ((q1 - q0) * (q1 + q0)) * (sq q1 + sq q0) := (mul_assoc _ _ _).symm
        _ = (sq q1 - sq q0) * (sq q1 + sq q0) := by rw [m29_diff_sq q1 q0]
        _ = sq (sq q1) - sq (sq q0) := m29_diff_sq (sq q1) (sq q0)
    have h_lhs :
        ((q1 - q0) * (E0 + (k1 * (q1 + q0)) / 2 + ((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4)) * 4 =
          ((E0 * (q1 - q0)) * 4 + (k1 * (sq q1 - sq q0)) * 2) + k3 * (sq (sq q1) - sq (sq q0)) := by
      have p1 : ((q1 - q0) * E0) * 4 = (E0 * (q1 - q0)) * 4 := by rw [mul_comm (q1 - q0) E0]
      have p2 : ((q1 - q0) * ((k1 * (q1 + q0)) / 2)) * 4 = (k1 * (sq q1 - sq q0)) * 2 := by
        calc ((q1 - q0) * ((k1 * (q1 + q0)) / 2)) * 4
          _ = (q1 - q0) * (((k1 * (q1 + q0)) / 2) * 4) := mul_assoc _ _ 4
          _ = (q1 - q0) * ((k1 * (q1 + q0)) * 2) := by rw [h_half4]
          _ = ((q1 - q0) * (k1 * (q1 + q0))) * 2 := (mul_assoc _ _ 2).symm
          _ = (k1 * ((q1 - q0) * (q1 + q0))) * 2 := by
              rw [← mul_assoc (q1 - q0) k1 (q1 + q0), mul_comm (q1 - q0) k1,
                  mul_assoc k1 (q1 - q0) (q1 + q0)]
          _ = (k1 * (sq q1 - sq q0)) * 2 := by rw [m29_diff_sq q1 q0]
      have p3 : ((q1 - q0) * (((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4)) * 4 =
          k3 * (sq (sq q1) - sq (sq q0)) := by
        calc ((q1 - q0) * (((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4)) * 4
          _ = (q1 - q0) * ((((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4) * 4) := mul_assoc _ _ 4
          _ = (q1 - q0) * (k3 * ((q1 + q0) * (sq q1 + sq q0))) := by
              rw [div_mul_cancel _ four_ne_zero, mul_assoc k3 (q1 + q0) (sq q1 + sq q0)]
          _ = k3 * ((q1 - q0) * ((q1 + q0) * (sq q1 + sq q0))) := by
              rw [← mul_assoc (q1 - q0) k3 _, mul_comm (q1 - q0) k3, mul_assoc k3 (q1 - q0) _]
          _ = k3 * (sq (sq q1) - sq (sq q0)) := by rw [h_diff4]
      rw [mul_add (q1 - q0), mul_add (q1 - q0), add_mul, add_mul, p1, p2, p3]
    have h_rhs :
        (((E0 * q1 + (k1 * sq q1) / 2 + (k3 * sq (sq q1)) / 4) -
          (E0 * q0 + (k1 * sq q0) / 2 + (k3 * sq (sq q0)) / 4))) * 4 =
          ((E0 * (q1 - q0)) * 4 + (k1 * (sq q1 - sq q0)) * 2) + k3 * (sq (sq q1) - sq (sq q0)) := by
      rw [← sub_add_sub_comm (E0 * q1 + (k1 * sq q1) / 2) _ _ _,
          ← sub_add_sub_comm (E0 * q1) (E0 * q0) _ _,
          add_mul, add_mul, sub_mul, sub_mul, sub_mul,
          h_half4, h_half4, div_mul_cancel _ four_ne_zero, div_mul_cancel _ four_ne_zero,
          ← sub_mul (E0 * q1) (E0 * q0) 4, ← mul_sub E0 q1 q0,
          ← sub_mul (k1 * sq q1) (k1 * sq q0) 2, ← mul_sub k1 (sq q1) (sq q0),
          ← mul_sub k3 (sq (sq q1)) (sq (sq q0))]
    exact h_lhs.trans h_rhs.symm

/-- **Theorem 32.10 (`emergent_battery_step_energy_balance`)**:
    Exact discrete First-Law energy balance for an intercalation battery step with Faraday
    charge continuity `q1 - q0 = dt * i_cell` and terminal voltage
    `v_term = mu_sec q0 q1 + R_el * i_cell + eta_BV`:
    stored chemical Gibbs energy increment plus electrolyte Joule heat and Butler-Volmer
    overpotential reaction heat equals terminal electrical work identically! -/
theorem emergent_battery_step_energy_balance
    {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q0 q1 dt i_cell R_el eta_BV v_term : F}
    (h_faraday : q1 - q0 = dt * i_cell)
    (h_vterm : v_term = mu_sec q0 q1 + R_el * i_cell + eta_BV) :
    (G_chem q1 - G_chem q0) + dt * (R_el * sq i_cell + eta_BV * i_cell) =
      dt * (v_term * i_cell) := by
  calc (G_chem q1 - G_chem q0) + dt * (R_el * sq i_cell + eta_BV * i_cell)
    _ = (q1 - q0) * mu_sec q0 q1 + dt * (R_el * sq i_cell + eta_BV * i_cell) := by
        rw [← h_gibbs.secant_eq q0 q1]
    _ = dt * (mu_sec q0 q1 * i_cell) + dt * (R_el * sq i_cell + eta_BV * i_cell) := by
        rw [h_faraday, mul_assoc dt i_cell (mu_sec q0 q1), mul_comm i_cell (mu_sec q0 q1)]
    _ = dt * (mu_sec q0 q1 * i_cell + (R_el * sq i_cell + eta_BV * i_cell)) :=
        (mul_add dt _ _).symm
    _ = dt * (v_term * i_cell) := by
        have hv : v_term * i_cell =
            mu_sec q0 q1 * i_cell + (R_el * sq i_cell + eta_BV * i_cell) := by
          unfold sq
          rw [h_vterm, add_mul, add_mul, add_assoc, mul_assoc R_el i_cell i_cell]
        rw [hv]

/-- **Theorem 32.11 (`emergent_battery_step_first_and_second_law`)**:
    Combined Electrochemical Step First & Second Law:
    1. Exact First-Law work-Gibbs-heat balance:
       `(G_chem q1 - G_chem q0) + dt * (R_el * sq i_cell + eta_BV * i_cell) = dt * (v_term * i_cell)`,
    2. Second-Law passivity (`0 ≤ dt`, `0 ≤ R_el`, `0 ≤ eta_BV * i_cell`):
       step irreversible electrolyte + Butler-Volmer dissipation is non-negative, and strictly
       positive whenever `0 < dt`, `i_cell ≠ 0`, and `0 < R_el ∨ 0 < eta_BV * i_cell`. -/
theorem emergent_battery_step_first_and_second_law
    {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q0 q1 dt i_cell R_el eta_BV v_term : F}
    (h_faraday : q1 - q0 = dt * i_cell)
    (h_vterm : v_term = mu_sec q0 q1 + R_el * i_cell + eta_BV)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R_el) (hbv : (0 : F) ≤ eta_BV * i_cell) :
    ((G_chem q1 - G_chem q0) + dt * (R_el * sq i_cell + eta_BV * i_cell) =
      dt * (v_term * i_cell)) ∧
    ((0 : F) ≤ dt * (R_el * sq i_cell + eta_BV * i_cell)) := by
  refine ⟨emergent_battery_step_energy_balance h_gibbs h_faraday h_vterm, ?_⟩
  exact mul_nonneg hdt (add_nonneg (mul_nonneg hR (sq_nonneg i_cell)) hbv)

/-- **Theorem 32.12 (`emergent_battery_roundtrip_efficiency_loss`)**:
    Closed-Cycle Charge/Discharge Round-Trip Hysteresis Loss Theorem:
    Over ANY `K`-step electrochemical cycle returning to its initial State-of-Charge (`q K = q 0`)
    with `0 ≤ R_el`, `0 ≤ dt k`, passive Butler-Volmer kinetics (`0 ≤ eta_BV k * i_cell k` and
    `eta_BV k ≠ 0 → 0 < eta_BV k * i_cell k`), and at least one active step `k0 : Fin K` with
    `0 < dt k0`, `i_cell k0 ≠ 0`, and `0 < R_el ∨ eta_BV k0 ≠ 0`:
    1. Stored chemical Gibbs energy cancels around the cycle, so cumulative net electrical work
       equals cumulative electrolyte Joule + Butler-Volmer reaction heat identically, and
    2. Net electrical work lost to heat around the closed cycle is STRICTLY POSITIVE (`0 < W_cycle`)! -/
theorem emergent_battery_roundtrip_efficiency_loss
    {K : Nat} {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q : Nat → F} {dt i_cell eta_BV v_term : Fin K → F} {R_el : F}
    (h_faraday : ∀ k : Fin K, q (k.val + 1) - q k.val = dt k * i_cell k)
    (h_vterm : ∀ k : Fin K,
      v_term k = mu_sec (q k.val) (q (k.val + 1)) + R_el * i_cell k + eta_BV k)
    (h_closed : q K = q 0)
    (hR : (0 : F) ≤ R_el)
    (hdt : ∀ k : Fin K, (0 : F) ≤ dt k)
    (hbv_nn : ∀ k : Fin K, (0 : F) ≤ eta_BV k * i_cell k)
    (hbv_pos : ∀ k : Fin K, eta_BV k ≠ 0 → (0 : F) < eta_BV k * i_cell k)
    (k0 : Fin K) (hdt0 : (0 : F) < dt k0) (hi0 : i_cell k0 ≠ 0)
    (h_active : (0 : F) < R_el ∨ eta_BV k0 ≠ 0) :
    let Q_loss := finSum K (fun k => dt k * (R_el * sq (i_cell k) + eta_BV k * i_cell k))
    let W_net  := finSum K (fun k => dt k * (v_term k * i_cell k))
    W_net = Q_loss ∧ (0 : F) < W_net := by
  intro Q_loss W_net
  have h_sum_eq :
      finSum K (fun k => G_chem (q (k.val + 1)) - G_chem (q k.val)) + Q_loss = W_net := by
    show finSum K (fun k => G_chem (q (k.val + 1)) - G_chem (q k.val)) +
           finSum K (fun k => dt k * (R_el * sq (i_cell k) + eta_BV k * i_cell k)) =
         finSum K (fun k => dt k * (v_term k * i_cell k))
    rw [← finSum_add]
    exact finSum_congr (fun k =>
      emergent_battery_step_energy_balance h_gibbs (h_faraday k) (h_vterm k))
  have h_tele :
      finSum K (fun k => G_chem (q (k.val + 1)) - G_chem (q k.val)) = 0 := by
    rw [m29_finSum_telescope_fwd K (fun n => G_chem (q n)), h_closed, sub_self]
  have h_w_eq_q : W_net = Q_loss := by
    rw [h_tele, zero_add] at h_sum_eq
    exact h_sum_eq.symm
  have h_term_nn : ∀ k : Fin K,
      (0 : F) ≤ dt k * (R_el * sq (i_cell k) + eta_BV k * i_cell k) :=
    fun k => mul_nonneg (hdt k)
      (add_nonneg (mul_nonneg hR (sq_nonneg (i_cell k))) (hbv_nn k))
  have h_k0_pos :
      (0 : F) < dt k0 * (R_el * sq (i_cell k0) + eta_BV k0 * i_cell k0) := by
    have h_inner_pos : (0 : F) < R_el * sq (i_cell k0) + eta_BV k0 * i_cell k0 := by
      cases h_active with
      | inl hR_pos =>
        exact add_pos_of_pos_of_nonneg
          (OrderedField.mul_pos hR_pos (sq_pos_of_ne_zero hi0))
          (hbv_nn k0)
      | inr heta_ne =>
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg hR (sq_nonneg (i_cell k0)))
          (hbv_pos k0 heta_ne)
    exact OrderedField.mul_pos hdt0 h_inner_pos
  have h_q_pos : (0 : F) < Q_loss :=
    finSum_pos_of_pos_at K _ h_term_nn k0 h_k0_pos
  exact ⟨h_w_eq_q, h_w_eq_q.symm ▸ h_q_pos⟩

/-- **Theorem 32.13 (`emergent_battery_roundtrip_work_in_gt_work_out`)**:
    Splitting closed-cycle electrical work into charging work input
    `W_in = ∑_k max(dt_k · v_k · i_k, 0) ≥ 0` and discharging work recovered
    `W_out = ∑_k max(-(dt_k · v_k · i_k), 0) ≥ 0` proves that over any active closed SoC cycle,
    charging electrical work input exceeds recovered discharging work by strictly positive
    overpotential + electrolyte heat (`W_in - W_out = Q_loss > 0`, hence `W_out < W_in`)! -/
theorem emergent_battery_roundtrip_work_in_gt_work_out
    [DecidableRel (fun a b : F => a < b)]
    {K : Nat} {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q : Nat → F} {dt i_cell eta_BV v_term : Fin K → F} {R_el : F}
    (h_faraday : ∀ k : Fin K, q (k.val + 1) - q k.val = dt k * i_cell k)
    (h_vterm : ∀ k : Fin K,
      v_term k = mu_sec (q k.val) (q (k.val + 1)) + R_el * i_cell k + eta_BV k)
    (h_closed : q K = q 0)
    (hR : (0 : F) ≤ R_el)
    (hdt : ∀ k : Fin K, (0 : F) ≤ dt k)
    (hbv_nn : ∀ k : Fin K, (0 : F) ≤ eta_BV k * i_cell k)
    (hbv_pos : ∀ k : Fin K, eta_BV k ≠ 0 → (0 : F) < eta_BV k * i_cell k)
    (k0 : Fin K) (hdt0 : (0 : F) < dt k0) (hi0 : i_cell k0 ≠ 0)
    (h_active : (0 : F) < R_el ∨ eta_BV k0 ≠ 0) :
    let W_in   := finSum K (fun k => maxF (dt k * (v_term k * i_cell k)) 0)
    let W_out  := finSum K (fun k => maxF (-(dt k * (v_term k * i_cell k))) 0)
    let Q_loss := finSum K (fun k => dt k * (R_el * sq (i_cell k) + eta_BV k * i_cell k))
    W_in - W_out = Q_loss ∧ W_out < W_in := by
  intro W_in W_out Q_loss
  have h_rt := emergent_battery_roundtrip_efficiency_loss
    h_gibbs h_faraday h_vterm h_closed hR hdt hbv_nn hbv_pos k0 hdt0 hi0 h_active
  have h_split :
      W_in - W_out = finSum K (fun k => dt k * (v_term k * i_cell k)) := by
    show finSum K (fun k => maxF (dt k * (v_term k * i_cell k)) 0) -
           finSum K (fun k => maxF (-(dt k * (v_term k * i_cell k))) 0) =
         finSum K (fun k => dt k * (v_term k * i_cell k))
    rw [← finSum_sub]
    exact finSum_congr (fun k => m29_maxF_pos_neg_decomp (dt k * (v_term k * i_cell k)))
  have h_diff_eq : W_in - W_out = Q_loss := h_split.trans h_rt.1
  have h_pos : (0 : F) < W_in - W_out := by
    rw [h_split]
    exact h_rt.2
  exact ⟨h_diff_eq, lt_of_sub_pos h_pos⟩

/-- **Theorem 32.14 (`emergent_battery_two_step_charge_discharge_hysteresis`)**:
    Axiom-Free Two-Step Charge (`q0 → q1`, `i_chg ≠ 0`) & Discharge (`q1 → q0`, load discharge
    current `i_dis`, cell current `-i_dis`) Round-Trip Voltage Hysteresis Theorem:
    Electrical energy `W_chg = dt_chg * (v_chg * i_chg)` supplied during charging exceeds
    electrical energy `W_dis = dt_dis * (v_dis * i_dis)` recovered during discharging by exact
    two-leg electrolyte + Butler-Volmer overpotential heat (`W_dis < W_chg`)! -/
theorem emergent_battery_two_step_charge_discharge_hysteresis
    {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q0 q1 dt_chg i_chg eta_chg v_chg dt_dis i_dis eta_dis v_dis R_el : F}
    (h_far_chg : q1 - q0 = dt_chg * i_chg)
    (h_far_dis : q0 - q1 = dt_dis * (-i_dis))
    (h_v_chg : v_chg = mu_sec q0 q1 + R_el * i_chg + eta_chg)
    (h_v_dis : v_dis = mu_sec q1 q0 + R_el * (-i_dis) + eta_dis)
    (hR : (0 : F) ≤ R_el)
    (hdt_chg : (0 : F) < dt_chg) (hdt_dis : (0 : F) ≤ dt_dis)
    (hi_chg : i_chg ≠ 0)
    (hbv_chg : (0 : F) ≤ eta_chg * i_chg)
    (hbv_dis : (0 : F) ≤ eta_dis * (-i_dis))
    (h_active : (0 : F) < R_el ∨ (0 : F) < eta_chg * i_chg) :
    let W_chg := dt_chg * (v_chg * i_chg)
    let W_dis := dt_dis * (v_dis * i_dis)
    let Q_tot := dt_chg * (R_el * sq i_chg + eta_chg * i_chg) +
                 dt_dis * (R_el * sq (-i_dis) + eta_dis * (-i_dis))
    W_chg - W_dis = Q_tot ∧ W_dis < W_chg := by
  intro W_chg W_dis Q_tot
  have h1 := emergent_battery_step_energy_balance h_gibbs h_far_chg h_v_chg
  have h2 := emergent_battery_step_energy_balance h_gibbs h_far_dis h_v_dis
  have h2_neg : dt_dis * (v_dis * (-i_dis)) = -W_dis := by
    unfold W_dis
    rw [mul_neg v_dis i_dis, mul_neg]
  rw [h2_neg] at h2
  have h_combine :
      W_chg - W_dis = Q_tot := by
    unfold W_chg Q_tot
    calc dt_chg * (v_chg * i_chg) - W_dis
      _ = ((G_chem q1 - G_chem q0) + dt_chg * (R_el * sq i_chg + eta_chg * i_chg)) +
          ((G_chem q0 - G_chem q1) + dt_dis * (R_el * sq (-i_dis) + eta_dis * (-i_dis))) := by
          rw [sub_eq_add_neg, ← h1, ← h2]
      _ = ((G_chem q1 - G_chem q0) + (G_chem q0 - G_chem q1)) +
          (dt_chg * (R_el * sq i_chg + eta_chg * i_chg) +
           dt_dis * (R_el * sq (-i_dis) + eta_dis * (-i_dis))) := add_add_add_comm _ _ _ _
      _ = dt_chg * (R_el * sq i_chg + eta_chg * i_chg) +
          dt_dis * (R_el * sq (-i_dis) + eta_dis * (-i_dis)) := by
          rw [sub_add_sub_cancel (G_chem q1) (G_chem q0) (G_chem q1), sub_self, zero_add]
  have h_qchg_pos : (0 : F) < dt_chg * (R_el * sq i_chg + eta_chg * i_chg) := by
    have h_in : (0 : F) < R_el * sq i_chg + eta_chg * i_chg := by
      cases h_active with
      | inl hR_pos =>
        exact add_pos_of_pos_of_nonneg
          (OrderedField.mul_pos hR_pos (sq_pos_of_ne_zero hi_chg))
          hbv_chg
      | inr hbv_pos =>
        exact add_pos_of_nonneg_of_pos (mul_nonneg hR (sq_nonneg i_chg)) hbv_pos
    exact OrderedField.mul_pos hdt_chg h_in
  have h_qdis_nn : (0 : F) ≤ dt_dis * (R_el * sq (-i_dis) + eta_dis * (-i_dis)) :=
    mul_nonneg hdt_dis (add_nonneg (mul_nonneg hR (sq_nonneg (-i_dis))) hbv_dis)
  have h_qtot_pos : (0 : F) < W_chg - W_dis := by
    rw [h_combine]
    exact add_pos_of_pos_of_nonneg h_qchg_pos h_qdis_nn
  exact ⟨h_combine, lt_of_sub_pos h_qtot_pos⟩

/-! ### 32.3 Two-Battery State-of-Charge (SoC) Equalization Chemical-Mixing Bregman Theorem -/

/-- Electrochemical Gibbs Bregman divergence of intercalation state `q` relative to reference
    state `qf`:
    `D_G(q ‖ qf) = (G_chem(q) - G_chem(qf)) - μ_ocv(qf) · (q - qf)`. -/
def bregmanIntercalation (E0 k1 k3 q qf : F) : F :=
  (gIntercalation E0 k1 k3 q - gIntercalation E0 k1 k3 qf) -
    muIntercalation E0 k1 k3 qf * (q - qf)

/-- **Theorem 32.15 (`bregmanIntercalation_plateau_invariance`)**:
    The constant Nernst open-circuit voltage plateau `E0` cancels IDENTICALLY out of the
    Gibbs Bregman divergence: `bregmanIntercalation E0 k1 k3 q qf = bregmanIntercalation 0 k1 k3 q qf`. -/
theorem bregmanIntercalation_plateau_invariance (E0 k1 k3 q qf : F) :
    bregmanIntercalation E0 k1 k3 q qf = bregmanIntercalation 0 k1 k3 q qf := by
  unfold bregmanIntercalation gIntercalation muIntercalation
  have h_g0 :
      0 * q + (k1 * sq q) / 2 + (k3 * sq (sq q)) / 4 =
        (k1 * sq q) / 2 + (k3 * sq (sq q)) / 4 := by
    rw [zero_mul, zero_add]
  have h_gf0 :
      0 * qf + (k1 * sq qf) / 2 + (k3 * sq (sq qf)) / 4 =
        (k1 * sq qf) / 2 + (k3 * sq (sq qf)) / 4 := by
    rw [zero_mul, zero_add]
  have h_mu0 :
      (0 + k1 * qf + k3 * (qf * sq qf)) = k1 * qf + k3 * (qf * sq qf) := by
    rw [zero_add]
  rw [h_g0, h_gf0, h_mu0,
      add_assoc (E0 * q) ((k1 * sq q) / 2) ((k3 * sq (sq q)) / 4),
      add_assoc (E0 * qf) ((k1 * sq qf) / 2) ((k3 * sq (sq qf)) / 4),
      add_assoc E0 (k1 * qf) (k3 * (qf * sq qf))]
  let Nq  := (k1 * sq q) / 2 + (k3 * sq (sq q)) / 4
  let Nqf := (k1 * sq qf) / 2 + (k3 * sq (sq qf)) / 4
  let Mqf := k1 * qf + k3 * (qf * sq qf)
  show ((E0 * q + Nq) - (E0 * qf + Nqf)) - (E0 + Mqf) * (q - qf) =
       (Nq - Nqf) - Mqf * (q - qf)
  have h_g_split : (E0 * q + Nq) - (E0 * qf + Nqf) = E0 * (q - qf) + (Nq - Nqf) := by
    rw [← sub_add_sub_comm (E0 * q) (E0 * qf) Nq Nqf, ← mul_sub E0 q qf]
  have h_m_split : (E0 + Mqf) * (q - qf) = E0 * (q - qf) + Mqf * (q - qf) :=
    add_mul E0 Mqf (q - qf)
  rw [h_g_split, h_m_split, ← sub_add_sub_comm (E0 * (q - qf)) (E0 * (q - qf)),
      sub_self, zero_add]

/-- **Theorem 32.16 (`bregmanIntercalation_four_mul_sos`)**:
    Exact polynomial sum-of-squares decomposition of the intercalation Gibbs Bregman divergence:
    `4 · D_G(q ‖ qf) = (2 k1)(q - qf)² + k3 (q - qf)² ((q + qf)² + 2 qf²)`. -/
theorem bregmanIntercalation_four_mul_sos (E0 k1 k3 q qf : F) :
    4 * bregmanIntercalation E0 k1 k3 q qf =
      (2 * k1) * sq (q - qf) + k3 * (sq (q - qf) * (sq (q + qf) + 2 * sq qf)) := by
  rw [bregmanIntercalation_plateau_invariance E0 k1 k3 q qf]
  unfold bregmanIntercalation gIntercalation muIntercalation
  rw [zero_mul, zero_mul, zero_add, zero_add, zero_add]
  have h_4half : ∀ X : F, 4 * (X / 2) = 2 * X := by
    intro X
    rw [mul_comm 4 (X / 2), ← m29_two_mul_two, ← mul_assoc (X / 2) 2 2,
        div_mul_cancel X two_ne_zero, mul_comm X 2]
  have h_4quart : ∀ X : F, 4 * (X / 4) = X := fun X => mul_div_cancel_left X four_ne_zero
  have h_k1_part :
      (2 * (k1 * sq q) - 2 * (k1 * sq qf)) - 4 * ((k1 * qf) * (q - qf)) =
        (2 * k1) * sq (q - qf) := by
    have p1 : 2 * (k1 * sq q) - 2 * (k1 * sq qf) = (2 * k1) * (sq q - sq qf) := by
      rw [← mul_assoc 2 k1 (sq q), ← mul_assoc 2 k1 (sq qf), ← mul_sub (2 * k1)]
    have p2 : 4 * ((k1 * qf) * (q - qf)) = (2 * k1) * ((2 * qf) * (q - qf)) := by
      calc 4 * ((k1 * qf) * (q - qf))
        _ = (4 * (k1 * qf)) * (q - qf) := (mul_assoc 4 (k1 * qf) (q - qf)).symm
        _ = ((2 * 2) * (k1 * qf)) * (q - qf) := by rw [m29_two_mul_two]
        _ = ((2 * k1) * (2 * qf)) * (q - qf) := by rw [mul_mul_mul_comm 2 2 k1 qf]
        _ = (2 * k1) * ((2 * qf) * (q - qf)) := mul_assoc (2 * k1) (2 * qf) (q - qf)
    have p3 : (sq q - sq qf) - (2 * qf) * (q - qf) = sq (q - qf) := by
      rw [← m29_diff_sq q qf, mul_comm (2 * qf) (q - qf), ← mul_sub (q - qf) (q + qf) (2 * qf)]
      have h_sub : (q + qf) - 2 * qf = q - qf := by
        rw [m29_two_mul qf, ← sub_add_sub_comm q qf qf qf, sub_self, add_zero]
      rw [h_sub]
      rfl
    rw [p1, p2, ← mul_sub (2 * k1), p3]
  have h_k3_part :
      (k3 * sq (sq q) - k3 * sq (sq qf)) - 4 * ((k3 * (qf * sq qf)) * (q - qf)) =
        k3 * (sq (q - qf) * (sq (q + qf) + 2 * sq qf)) := by
    have q1 : k3 * sq (sq q) - k3 * sq (sq qf) = k3 * (sq (sq q) - sq (sq qf)) :=
      (mul_sub k3 _ _).symm
    have q2 : 4 * ((k3 * (qf * sq qf)) * (q - qf)) = k3 * (4 * ((qf * sq qf) * (q - qf))) := by
      rw [mul_assoc k3 (qf * sq qf) (q - qf), ← mul_assoc 4 k3 _,
          mul_comm 4 k3, mul_assoc k3 4 _]
    rw [q1, q2, ← mul_sub k3, m29_quartic_bregman_sos q qf]
  rw [mul_sub 4, ← sub_add_sub_comm ((k1 * sq q) / 2) _ _ _, mul_add 4,
      mul_sub 4, mul_sub 4, h_4half, h_4half, h_4quart, h_4quart,
      add_mul (k1 * qf) _ (q - qf), mul_add 4,
      ← sub_add_sub_comm (2 * (k1 * sq q) - 2 * (k1 * sq qf)),
      h_k1_part, h_k3_part]

/-- **Theorem 32.17 (`bregmanIntercalation_pos`)**:
    Strict convexity of intercalation Gibbs free energy: for any `E0 : F`, `0 < k1`, `0 ≤ k3`,
    and distinct states of charge `q ≠ qf`, `0 < bregmanIntercalation E0 k1 k3 q qf`! -/
theorem bregmanIntercalation_pos (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) {q qf : F} (hne : q ≠ qf) :
    (0 : F) < bregmanIntercalation E0 k1 k3 q qf := by
  have h_qne : q - qf ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
  have h_t1 : (0 : F) < (2 * k1) * sq (q - qf) :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hk1) (sq_pos_of_ne_zero h_qne)
  have h_t2 : (0 : F) ≤ k3 * (sq (q - qf) * (sq (q + qf) + 2 * sq qf)) :=
    mul_nonneg hk3
      (mul_nonneg (sq_nonneg _)
        (add_nonneg (sq_nonneg (q + qf)) (mul_nonneg (le_of_lt two_pos) (sq_nonneg qf))))
  have h4_pos : (0 : F) < 4 * bregmanIntercalation E0 k1 k3 q qf := by
    rw [bregmanIntercalation_four_mul_sos]
    exact add_pos_of_pos_of_nonneg h_t1 h_t2
  have hm := OrderedField.mul_pos (inv_pos four_pos) h4_pos
  rw [← mul_assoc (inv 4) 4 _, inv_mul_cancel four_ne_zero, one_mul] at hm
  exact hm

/-- **Theorem 32.18 (`bregmanIntercalation_nonneg`)**:
    Non-negativity of `bregmanIntercalation E0 k1 k3 q qf` for all `q, qf : F` (`0 < k1, 0 ≤ k3`). -/
theorem bregmanIntercalation_nonneg (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) (q qf : F) :
    (0 : F) ≤ bregmanIntercalation E0 k1 k3 q qf := by
  cases OrderedField.lt_trichotomy q qf with
  | inl hlt =>
    have hne : q ≠ qf := fun h => OrderedField.lt_irrefl qf (h ▸ hlt)
    exact le_of_lt (bregmanIntercalation_pos E0 hk1 hk3 hne)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      unfold bregmanIntercalation
      rw [heq, sub_self, sub_self, mul_zero, sub_zero]
      exact le_refl 0
    | inr hgt =>
      exact le_of_lt (bregmanIntercalation_pos E0 hk1 hk3 (ne_of_gt hgt))

/-- **Theorem 32.19 (`emergent_two_battery_soc_equalization_bregman_gap`)**:
    Membraneless GF5 Vortex Two-Battery State-of-Charge (SoC) Equalization Chemical-Mixing Theorem:
    When two identical nonlinear intercalation batteries (`E0 : F`, `0 < k1`, `0 ≤ k3`) initially
    at distinct states of charge `q1_0 ≠ q2_0` are connected in parallel without external sources
    (`q1_f + q2_f = q1_0 + q2_0`) and equilibrate to equal open-circuit chemical potential
    (`muIntercalation E0 k1 k3 q1_f = muIntercalation E0 k1 k3 q2_f`):
    1. Strict Nernst monotonicity forces equal final SoC:
       `q1_f = q2_f`, `q1_f = (q1_0 + q2_0) / 2`, and `q2_f = (q1_0 + q2_0) / 2`;
    2. The constant Nernst plateau `E0` cancels completely:
       `E0 * q1_0 + E0 * q2_0 = E0 * q_f + E0 * q_f`;
    3. The chemical Gibbs free-energy drop equals the sum of individual Gibbs Bregman divergences
       around `q_f = (q1_0 + q2_0) / 2`, BOTH divergences are strictly positive, and hence
       electrochemical SoC mixing strictly dissipates positive free energy (`ΔG_mix > 0`)
       independently of interconnect/electrolyte resistance! -/
theorem emergent_two_battery_soc_equalization_bregman_gap
    (E0 : F) {k1 k3 q1_0 q2_0 q1_f q2_f : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3)
    (h_distinct : q1_0 ≠ q2_0)
    (h_charge : q1_f + q2_f = q1_0 + q2_0)
    (h_ocv_eq : muIntercalation E0 k1 k3 q1_f = muIntercalation E0 k1 k3 q2_f) :
    let q_f := (q1_0 + q2_0) / 2
    (q1_f = q2_f ∧ q1_f = q_f ∧ q2_f = q_f) ∧
    (E0 * q1_0 + E0 * q2_0 = E0 * q_f + E0 * q_f) ∧
    ((gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
      (gIntercalation E0 k1 k3 q_f + gIntercalation E0 k1 k3 q_f) =
        bregmanIntercalation E0 k1 k3 q1_0 q_f + bregmanIntercalation E0 k1 k3 q2_0 q_f) ∧
    ((0 : F) < bregmanIntercalation E0 k1 k3 q1_0 q_f ∧
     (0 : F) < bregmanIntercalation E0 k1 k3 q2_0 q_f ∧
     (0 : F) < (gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
       (gIntercalation E0 k1 k3 q1_f + gIntercalation E0 k1 k3 q2_f)) := by
  intro q_f
  have h_q12_eq : q1_f = q2_f := by
    cases OrderedField.lt_trichotomy q1_f q2_f with
    | inl hlt =>
      have hmu := muIntercalation_strict_mono E0 hk1 hk3 q1_f q2_f hlt
      rw [h_ocv_eq] at hmu
      exact False.elim (OrderedField.lt_irrefl _ hmu)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hmu := muIntercalation_strict_mono E0 hk1 hk3 q2_f q1_f hgt
        rw [h_ocv_eq] at hmu
        exact False.elim (OrderedField.lt_irrefl _ hmu)
  have h_q1_eq_qf : q1_f = q_f := by
    unfold q_f
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    rw [m29_two_mul q1_f]
    calc q1_f + q1_f
      _ = q1_f + q2_f := by rw [h_q12_eq]
      _ = q1_0 + q2_0 := h_charge
  have h_q2_eq_qf : q2_f = q_f := h_q12_eq.symm.trans h_q1_eq_qf
  have h_qf_sum : q_f + q_f = q1_0 + q2_0 := by
    calc q_f + q_f
      _ = q1_f + q2_f := by rw [h_q1_eq_qf, h_q2_eq_qf]
      _ = q1_0 + q2_0 := h_charge
  have h_plateau_cancel : E0 * q1_0 + E0 * q2_0 = E0 * q_f + E0 * q_f := by
    rw [← mul_add E0 q1_0 q2_0, ← mul_add E0 q_f q_f, h_qf_sum]
  have h_qdiff_zero : (q1_0 - q_f) + (q2_0 - q_f) = 0 := by
    rw [sub_add_sub_comm q1_0 q_f q2_0 q_f, h_qf_sum, sub_self]
  have h_breg_decomp :
      (gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
        (gIntercalation E0 k1 k3 q_f + gIntercalation E0 k1 k3 q_f) =
        bregmanIntercalation E0 k1 k3 q1_0 q_f + bregmanIntercalation E0 k1 k3 q2_0 q_f := by
    unfold bregmanIntercalation
    let DG1 := gIntercalation E0 k1 k3 q1_0 - gIntercalation E0 k1 k3 q_f
    let DG2 := gIntercalation E0 k1 k3 q2_0 - gIntercalation E0 k1 k3 q_f
    let DQ1 := q1_0 - q_f
    let DQ2 := q2_0 - q_f
    let MU  := muIntercalation E0 k1 k3 q_f
    show (gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
           (gIntercalation E0 k1 k3 q_f + gIntercalation E0 k1 k3 q_f) =
         (DG1 - MU * DQ1) + (DG2 - MU * DQ2)
    calc (gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
           (gIntercalation E0 k1 k3 q_f + gIntercalation E0 k1 k3 q_f)
      _ = (DG1 + DG2) - 0 := by rw [sub_zero, ← sub_add_sub_comm]
      _ = (DG1 + DG2) - MU * (DQ1 + DQ2) := by rw [h_qdiff_zero, mul_zero]
      _ = (DG1 + DG2) - (MU * DQ1 + MU * DQ2) := by rw [mul_add MU DQ1 DQ2]
      _ = (DG1 - MU * DQ1) + (DG2 - MU * DQ2) :=
          (sub_add_sub_comm DG1 (MU * DQ1) DG2 (MU * DQ2)).symm
  have h_q10_ne_qf : q1_0 ≠ q_f := by
    intro heq1
    apply h_distinct
    apply add_left_cancel (a := q1_0)
    calc q1_0 + q1_0
      _ = q_f + q_f := by rw [heq1]
      _ = q1_0 + q2_0 := h_qf_sum
  have h_q20_ne_qf : q2_0 ≠ q_f := by
    intro heq2
    apply h_distinct
    apply add_right_cancel (c := q2_0)
    calc q1_0 + q2_0
      _ = q_f + q_f := h_qf_sum.symm
      _ = q2_0 + q2_0 := by rw [heq2]
  have hb1 : (0 : F) < bregmanIntercalation E0 k1 k3 q1_0 q_f :=
    bregmanIntercalation_pos E0 hk1 hk3 h_q10_ne_qf
  have hb2 : (0 : F) < bregmanIntercalation E0 k1 k3 q2_0 q_f :=
    bregmanIntercalation_pos E0 hk1 hk3 h_q20_ne_qf
  have h_drop_pos :
      (0 : F) < (gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
        (gIntercalation E0 k1 k3 q1_f + gIntercalation E0 k1 k3 q2_f) := by
    rw [h_q1_eq_qf, h_q2_eq_qf, h_breg_decomp]
    exact add_pos hb1 hb2
  exact ⟨⟨h_q12_eq, h_q1_eq_qf, h_q2_eq_qf⟩, h_plateau_cancel, h_breg_decomp, ⟨hb1, hb2, h_drop_pos⟩⟩

/-- **Theorem 32.20 (`emergent_two_battery_linear_nernst_quarter_gap`)**:
    Exact Pseudocapacitive Reduction (`k3 = 0`, arbitrary Nernst plateau `E0`):
    For two batteries with linear Nernst slope `μ_ocv(q) = E0 + k1 · q`, the exact Gibbs Bregman
    mixing loss around `q_f = (q1_0 + q2_0) / 2` evaluates in closed form to `(k1 · (q1_0 - q2_0)²) / 4`
    (independent of `E0`), recovering the electrochemical dual of the Two-Capacitor Paradox! -/
theorem emergent_two_battery_linear_nernst_quarter_gap
    (E0 k1 q1_0 q2_0 : F) :
    let q_f := (q1_0 + q2_0) / 2
    (gIntercalation E0 k1 0 q1_0 + gIntercalation E0 k1 0 q2_0) -
      (gIntercalation E0 k1 0 q_f + gIntercalation E0 k1 0 q_f) =
      (k1 * sq (q1_0 - q2_0)) / 4 := by
  intro q_f
  have h_qf_sum : q_f + q_f = q1_0 + q2_0 := by
    unfold q_f
    rw [← m29_two_mul ((q1_0 + q2_0) / 2), mul_div_cancel_left _ two_ne_zero]
  have h_qdiff_zero : (q1_0 - q_f) + (q2_0 - q_f) = 0 := by
    rw [sub_add_sub_comm q1_0 q_f q2_0 q_f, h_qf_sum, sub_self]
  have h_breg :
      (gIntercalation E0 k1 0 q1_0 + gIntercalation E0 k1 0 q2_0) -
        (gIntercalation E0 k1 0 q_f + gIntercalation E0 k1 0 q_f) =
        bregmanIntercalation E0 k1 0 q1_0 q_f + bregmanIntercalation E0 k1 0 q2_0 q_f := by
    unfold bregmanIntercalation
    let DG1 := gIntercalation E0 k1 0 q1_0 - gIntercalation E0 k1 0 q_f
    let DG2 := gIntercalation E0 k1 0 q2_0 - gIntercalation E0 k1 0 q_f
    let DQ1 := q1_0 - q_f
    let DQ2 := q2_0 - q_f
    let MU  := muIntercalation E0 k1 0 q_f
    calc (gIntercalation E0 k1 0 q1_0 + gIntercalation E0 k1 0 q2_0) -
           (gIntercalation E0 k1 0 q_f + gIntercalation E0 k1 0 q_f)
      _ = (DG1 + DG2) - 0 := by rw [sub_zero, ← sub_add_sub_comm]
      _ = (DG1 + DG2) - MU * (DQ1 + DQ2) := by rw [h_qdiff_zero, mul_zero]
      _ = (DG1 + DG2) - (MU * DQ1 + MU * DQ2) := by rw [mul_add MU DQ1 DQ2]
      _ = (DG1 - MU * DQ1) + (DG2 - MU * DQ2) :=
          (sub_add_sub_comm DG1 (MU * DQ1) DG2 (MU * DQ2)).symm
  rw [h_breg]
  apply eq_of_mul_right_cancel four_ne_zero
  rw [div_mul_cancel _ four_ne_zero, mul_comm _ 4, mul_add 4,
      bregmanIntercalation_four_mul_sos, bregmanIntercalation_four_mul_sos,
      zero_mul, zero_mul, add_zero, add_zero]
  have h_d1 : 2 * (q1_0 - q_f) = q1_0 - q2_0 := by
    rw [m29_two_mul (q1_0 - q_f), sub_add_sub_comm q1_0 q_f q1_0 q_f, h_qf_sum,
        sub_eq_add_neg (q1_0 + q1_0), neg_add, add_assoc q1_0 q1_0,
        ← add_assoc q1_0 (-q1_0) (-q2_0), add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have h_d2_neg : q2_0 - q_f = -(q1_0 - q_f) := eq_neg_of_add_eq_zero h_qdiff_zero
  have h_4sq1 : 4 * sq (q1_0 - q_f) = sq (q1_0 - q2_0) := by
    unfold sq
    rw [← m29_two_mul_two, mul_mul_mul_comm 2 2 (q1_0 - q_f) (q1_0 - q_f), h_d1]
  have h_sq_eq : sq (q2_0 - q_f) = sq (q1_0 - q_f) := by
    unfold sq
    rw [h_d2_neg, neg_mul_neg]
  apply eq_of_mul_right_cancel two_ne_zero
  calc ((2 * k1) * sq (q1_0 - q_f) + (2 * k1) * sq (q2_0 - q_f)) * 2
    _ = ((2 * k1) * (sq (q1_0 - q_f) + sq (q1_0 - q_f))) * 2 := by
        rw [h_sq_eq, ← mul_add (2 * k1)]
    _ = k1 * (4 * (sq (q1_0 - q_f) + sq (q1_0 - q_f))) := by
        rw [mul_comm _ 2, ← mul_assoc 2 (2 * k1) _, ← mul_assoc 2 2 k1,
            m29_two_mul_two, mul_comm 4 k1, mul_assoc k1 4 _]
    _ = k1 * (sq (q1_0 - q2_0) + sq (q1_0 - q2_0)) := by
        rw [mul_add 4, h_4sq1]
    _ = (k1 * sq (q1_0 - q2_0)) * 2 := by
        rw [← m29_two_mul (sq (q1_0 - q2_0)), ← mul_assoc k1 2 _,
            mul_comm k1 2, mul_assoc 2 k1 _, mul_comm 2 (k1 * sq (q1_0 - q2_0))]

/-- **Theorem 32.21 (`emergent_two_battery_parallel_trajectory_dissipation_invariance`)**:
    Path- & Resistance-Independent Parallel Equalization Heat Theorem:
    Connect two identical nonlinear intercalation batteries (`E0 : F`, `0 < k1`, `0 ≤ k3`)
    initially at `q1 0 ≠ q2 0` in parallel across total loop resistance `R_loop`
    (`R_loop = R_el1 + R_wire + R_el2`, `R_loop` may EVEN vanish `R_loop = 0`!) and interfacial
    overpotentials `eta_1 k` (at current `-i_loop k`) and `eta_2 k` (at current `+i_loop k`):
    - `q1 (k + 1) - q1 k = -(dt k * i_loop k)` (Battery 1 discharges into loop),
    - `q2 (k + 1) - q2 k = dt k * i_loop k` (Battery 2 charges from loop),
    - Loop voltage law:
      `muSecIntercalation E0 k1 k3 (q1 k) (q1 (k + 1)) -
       muSecIntercalation E0 k1 k3 (q2 k) (q2 (k + 1)) =
       R_loop * i_loop k + eta_2 k - eta_1 k`.
    If at step `K` the two batteries reach open-circuit chemical-potential equilibrium
    `muIntercalation E0 k1 k3 (q1 K) = muIntercalation E0 k1 k3 (q2 K)`, then cumulative
    total ohmic + dual Butler-Volmer reaction heat equals the exact Bregman mixing loss
    `bregmanIntercalation E0 k1 k3 (q1 0) q_f + bregmanIntercalation E0 k1 k3 (q2 0) q_f > 0`
    (`q_f = (q1 0 + q2 0) / 2`), completely independent of `R_loop`, `dt`, and `K`! -/
theorem emergent_two_battery_parallel_trajectory_dissipation_invariance
    {K : Nat} (E0 : F) {k1 k3 R_loop : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3)
    {q1 q2 : Nat → F} {dt i_loop eta_1 eta_2 : Fin K → F}
    (h_distinct : q1 0 ≠ q2 0)
    (h_faraday1 : ∀ k : Fin K, q1 (k.val + 1) - q1 k.val = -(dt k * i_loop k))
    (h_faraday2 : ∀ k : Fin K, q2 (k.val + 1) - q2 k.val = dt k * i_loop k)
    (h_kvl : ∀ k : Fin K,
      muSecIntercalation E0 k1 k3 (q1 k.val) (q1 (k.val + 1)) -
        muSecIntercalation E0 k1 k3 (q2 k.val) (q2 (k.val + 1)) =
        R_loop * i_loop k + eta_2 k - eta_1 k)
    (h_ocv_eq : muIntercalation E0 k1 k3 (q1 K) = muIntercalation E0 k1 k3 (q2 K)) :
    let q_f := (q1 0 + q2 0) / 2
    let Q_total := finSum K (fun k =>
      dt k * (R_loop * sq (i_loop k) + (eta_2 k * i_loop k + eta_1 k * (-(i_loop k)))))
    Q_total =
      bregmanIntercalation E0 k1 k3 (q1 0) q_f + bregmanIntercalation E0 k1 k3 (q2 0) q_f ∧
    (0 : F) < Q_total := by
  intro q_f Q_total
  have h_gibbs := cubic_intercalation_satisfies_gibbs_law E0 hk1 hk3
  have h_step_sum : ∀ k : Fin K,
      ((gIntercalation E0 k1 k3 (q1 (k.val + 1)) + gIntercalation E0 k1 k3 (q2 (k.val + 1))) -
       (gIntercalation E0 k1 k3 (q1 k.val) + gIntercalation E0 k1 k3 (q2 k.val))) +
      dt k * (R_loop * sq (i_loop k) + (eta_2 k * i_loop k + eta_1 k * (-(i_loop k)))) = 0 := by
    intro k
    let mu1 := muSecIntercalation E0 k1 k3 (q1 k.val) (q1 (k.val + 1))
    let mu2 := muSecIntercalation E0 k1 k3 (q2 k.val) (q2 (k.val + 1))
    have hg1 : gIntercalation E0 k1 k3 (q1 (k.val + 1)) - gIntercalation E0 k1 k3 (q1 k.val) =
        -(dt k * (mu1 * i_loop k)) := by
      rw [← h_gibbs.secant_eq (q1 k.val) (q1 (k.val + 1)), h_faraday1 k, neg_mul,
          mul_assoc (dt k) (i_loop k) mu1, mul_comm (i_loop k) mu1]
    have hg2 : gIntercalation E0 k1 k3 (q2 (k.val + 1)) - gIntercalation E0 k1 k3 (q2 k.val) =
        dt k * (mu2 * i_loop k) := by
      rw [← h_gibbs.secant_eq (q2 k.val) (q2 (k.val + 1)), h_faraday2 k,
          mul_assoc (dt k) (i_loop k) mu2, mul_comm (i_loop k) mu2]
    have h_dg :
        (gIntercalation E0 k1 k3 (q1 (k.val + 1)) + gIntercalation E0 k1 k3 (q2 (k.val + 1))) -
          (gIntercalation E0 k1 k3 (q1 k.val) + gIntercalation E0 k1 k3 (q2 k.val)) =
          -(dt k * ((mu1 - mu2) * i_loop k)) := by
      calc (gIntercalation E0 k1 k3 (q1 (k.val + 1)) + gIntercalation E0 k1 k3 (q2 (k.val + 1))) -
             (gIntercalation E0 k1 k3 (q1 k.val) + gIntercalation E0 k1 k3 (q2 k.val))
        _ = (-(dt k * (mu1 * i_loop k))) + dt k * (mu2 * i_loop k) := by
            rw [← sub_add_sub_comm, hg1, hg2]
        _ = dt k * (mu2 * i_loop k) - dt k * (mu1 * i_loop k) := by
            rw [add_comm, ← sub_eq_add_neg]
        _ = -(dt k * (mu1 * i_loop k) - dt k * (mu2 * i_loop k)) := (neg_sub _ _).symm
        _ = -(dt k * ((mu1 - mu2) * i_loop k)) := by
            rw [← mul_sub (dt k), ← sub_mul mu1 mu2 (i_loop k)]
    have h_diss :
        (mu1 - mu2) * i_loop k =
          R_loop * sq (i_loop k) + (eta_2 k * i_loop k + eta_1 k * (-(i_loop k))) := by
      unfold mu1 mu2 sq
      rw [h_kvl k, sub_mul, add_mul, mul_assoc R_loop (i_loop k) (i_loop k),
          mul_neg (eta_1 k) (i_loop k), sub_eq_add_neg, add_assoc]
    rw [h_dg, h_diss, neg_add_cancel]
  have h_charge_inv : q1 K + q2 K = q1 0 + q2 0 := by
    have h_dsum_zero :
        finSum K (fun k => (q1 (k.val + 1) + q2 (k.val + 1)) - (q1 k.val + q2 k.val)) = 0 := by
      calc finSum K (fun k => (q1 (k.val + 1) + q2 (k.val + 1)) - (q1 k.val + q2 k.val))
        _ = finSum K (fun _ => (0 : F)) := by
            apply finSum_congr
            intro k
            rw [← sub_add_sub_comm, h_faraday1 k, h_faraday2 k, neg_add_cancel]
        _ = 0 := finSum_zero K
    rw [m29_finSum_telescope_fwd K (fun n => q1 n + q2 n)] at h_dsum_zero
    exact sub_eq_zero_iff.mp h_dsum_zero
  have h_tele_g :
      ((gIntercalation E0 k1 k3 (q1 K) + gIntercalation E0 k1 k3 (q2 K)) -
       (gIntercalation E0 k1 k3 (q1 0) + gIntercalation E0 k1 k3 (q2 0))) + Q_total = 0 := by
    show ((gIntercalation E0 k1 k3 (q1 K) + gIntercalation E0 k1 k3 (q2 K)) -
          (gIntercalation E0 k1 k3 (q1 0) + gIntercalation E0 k1 k3 (q2 0))) +
         finSum K (fun k =>
           dt k * (R_loop * sq (i_loop k) + (eta_2 k * i_loop k + eta_1 k * (-(i_loop k))))) = 0
    rw [← m29_finSum_telescope_fwd K
          (fun n => gIntercalation E0 k1 k3 (q1 n) + gIntercalation E0 k1 k3 (q2 n)),
        ← finSum_add]
    calc finSum K (fun k =>
          ((gIntercalation E0 k1 k3 (q1 (k.val + 1)) + gIntercalation E0 k1 k3 (q2 (k.val + 1))) -
           (gIntercalation E0 k1 k3 (q1 k.val) + gIntercalation E0 k1 k3 (q2 k.val))) +
          dt k * (R_loop * sq (i_loop k) + (eta_2 k * i_loop k + eta_1 k * (-(i_loop k)))))
      _ = finSum K (fun _ => (0 : F)) := finSum_congr h_step_sum
      _ = 0 := finSum_zero K
  have h_q_eq_drop :
      Q_total =
        (gIntercalation E0 k1 k3 (q1 0) + gIntercalation E0 k1 k3 (q2 0)) -
        (gIntercalation E0 k1 k3 (q1 K) + gIntercalation E0 k1 k3 (q2 K)) := by
    have hn := eq_neg_of_add_eq_zero h_tele_g
    rw [neg_sub] at hn
    exact hn
  have h_eq := emergent_two_battery_soc_equalization_bregman_gap
    E0 hk1 hk3 h_distinct h_charge_inv h_ocv_eq
  rcases h_eq with ⟨⟨_, hq1K, hq2K⟩, _, h_breg_eq, ⟨_, _, h_pos⟩⟩
  have h_q_breg :
      Q_total =
        bregmanIntercalation E0 k1 k3 (q1 0) q_f + bregmanIntercalation E0 k1 k3 (q2 0) q_f := by
    rw [h_q_eq_drop, hq1K, hq2K]
    exact h_breg_eq
  have h_q_pos : (0 : F) < Q_total := by
    rw [h_q_eq_drop]
    exact h_pos
  exact ⟨h_q_breg, h_q_pos⟩

end ElectrochemicalBatteryAndBregmanMixingModule

/-! ## Module 33: Emergent Time-Reversal-Breaking Lorentz Hall Effect, Lossless Non-Reciprocal Tellegen Gyrator, Capacitor-to-Inductor Dual Synthesis, & 3-Port Chiral Circulator Unidirectionality -/

section NonReciprocalHallGyratorCirculatorModule

variable {F : Type u} [OrderedField F]

/-- Local algebraic helper: `2 * x = x + x` over any `OrderedField F`. -/
private theorem m30_two_mul (x : F) : 2 * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

/-- Local algebraic helper: left-cancellation of `(2 : F)` in `OrderedField F`. -/
theorem m30_eq_of_two_mul_eq {a b : F} (h : 2 * a = 2 * b) : a = b := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [mul_comm a 2, h, mul_comm 2 b]

/-- Local algebraic helper: `sq (a * b) = sq a * sq b`. -/
private theorem m30_sq_mul (a b : F) : sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

/-- Local algebraic helper: `(s + d) - (s - d) = 2 * d`. -/
private theorem m30_add_sub_sub_cancel (s d : F) : (s + d) - (s - d) = 2 * d := by
  calc (s + d) - (s - d)
    _ = (s + d) + (-(s + (-d))) := by rw [sub_eq_add_neg (s + d) (s - d), sub_eq_add_neg s d]
    _ = (s + d) + ((-s) + d) := by rw [neg_add, neg_neg]
    _ = (s + (-s)) + (d + d) := add_add_add_comm s d (-s) d
    _ = 0 + (d + d) := by rw [add_neg_cancel]
    _ = d + d := zero_add (d + d)
    _ = 2 * d := (m30_two_mul d).symm

/-- Local algebraic helper: `(g * x) / g = x` for `g ≠ 0`. -/
private theorem m30_mul_div_cancel_left_ne (x : F) {g : F} (hg : g ≠ 0) : (g * x) / g = x := by
  rw [mul_comm g x, mul_div_cancel_right x hg]

/-- Local algebraic helper: cyclic 3-port wave numerator identity `y - (z - x) = x + (y - z)`. -/
theorem m30_cyclic_wave_id (x y z : F) : y - (z - x) = x + (y - z) := by
  calc y - (z - x)
    _ = y + (-(z - x)) := sub_eq_add_neg y (z - x)
    _ = y + (x - z) := by rw [neg_sub]
    _ = y + (x + (-z)) := by rw [sub_eq_add_neg x z]
    _ = (y + x) + (-z) := (add_assoc y x (-z)).symm
    _ = (x + y) + (-z) := by rw [add_comm y x]
    _ = x + (y + (-z)) := add_assoc x y (-z)
    _ = x + (y - z) := by rw [← sub_eq_add_neg y z]

/-- Local bilinear Lorentz-Drude Hall reaction decomposition:
    `Ex_A * Jx_B + Ey_A * Jy_B = eta * (Jx_A * Jx_B + Jy_A * Jy_B) + (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B)`
    separating the symmetric longitudinal Ohmic dot product from the skew-symmetric 2D magnetic
    cross-product area `J_A × J_B`. -/
theorem m30_hall_bilinear_expand {eta R_H B_ext Jx_A Jy_A Jx_B Jy_B Ex_A Ey_A : F}
    (hEx : Ex_A = eta * Jx_A - R_H * B_ext * Jy_A)
    (hEy : Ey_A = R_H * B_ext * Jx_A + eta * Jy_A) :
    Ex_A * Jx_B + Ey_A * Jy_B =
      eta * (Jx_A * Jx_B + Jy_A * Jy_B) +
        (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B) := by
  let K := R_H * B_ext
  have p1 : Ex_A * Jx_B = eta * (Jx_A * Jx_B) + (-(K * (Jy_A * Jx_B))) := by
    rw [hEx, sub_mul, mul_assoc eta Jx_A Jx_B, mul_assoc K Jy_A Jx_B, sub_eq_add_neg]
  have p2 : Ey_A * Jy_B = eta * (Jy_A * Jy_B) + K * (Jx_A * Jy_B) := by
    rw [hEy, add_mul, add_comm, mul_assoc eta Jy_A Jy_B, mul_assoc K Jx_A Jy_B]
  calc Ex_A * Jx_B + Ey_A * Jy_B
    _ = (eta * (Jx_A * Jx_B) + (-(K * (Jy_A * Jx_B)))) +
          (eta * (Jy_A * Jy_B) + K * (Jx_A * Jy_B)) := by rw [p1, p2]
    _ = (eta * (Jx_A * Jx_B) + eta * (Jy_A * Jy_B)) +
          ((-(K * (Jy_A * Jx_B))) + K * (Jx_A * Jy_B)) :=
        add_add_add_comm _ _ _ _
    _ = eta * (Jx_A * Jx_B + Jy_A * Jy_B) +
          (K * (Jx_A * Jy_B) - K * (Jy_A * Jx_B)) := by
        rw [← mul_add, add_comm (-(K * (Jy_A * Jx_B))) (K * (Jx_A * Jy_B)), ← sub_eq_add_neg]
    _ = eta * (Jx_A * Jx_B + Jy_A * Jy_B) + K * (Jx_A * Jy_B - Jy_A * Jx_B) := by
        rw [← mul_sub]

/-- **Theorem 33.1 (`emergent_lorentz_hall_zero_magnetic_work`)**:
    From the raw 2D Lorentz-Drude magnetoresistivity / Hall force law
    `Ex = eta * Jx - R_H * B_ext * Jy` and `Ey = R_H * B_ext * Jx + eta * Jy` ALONE:
    1. The transverse Lorentz-Hall magnetic force performs **identically ZERO work**:
       `Ex * Jx + Ey * Jy = eta * (sq Jx + sq Jy)` completely independent of `R_H` and `B_ext`;
    2. Passive thermodynamic Joule nonnegativity (`0 ≤ Ex * Jx + Ey * Jy`) holds for `0 ≤ eta`
       under arbitrarily strong magnetic fields `B_ext`; and
    3. Strict Joule dissipation (`0 < Ex * Jx + Ey * Jy`) holds whenever `0 < eta` and `(Jx, Jy) ≠ (0, 0)`. -/
theorem emergent_lorentz_hall_zero_magnetic_work {eta R_H B_ext Jx Jy Ex Ey : F}
    (hEx : Ex = eta * Jx - R_H * B_ext * Jy)
    (hEy : Ey = R_H * B_ext * Jx + eta * Jy) :
    (Ex * Jx + Ey * Jy = eta * (sq Jx + sq Jy)) ∧
    ((0 : F) ≤ eta → (0 : F) ≤ Ex * Jx + Ey * Jy) ∧
    ((0 : F) < eta → (Jx ≠ 0 ∨ Jy ≠ 0) → (0 : F) < Ex * Jx + Ey * Jy) := by
  have h_work : Ex * Jx + Ey * Jy = eta * (sq Jx + sq Jy) := by
    calc Ex * Jx + Ey * Jy
      _ = eta * (Jx * Jx + Jy * Jy) + (R_H * B_ext) * (Jx * Jy - Jy * Jx) :=
          m30_hall_bilinear_expand hEx hEy
      _ = eta * (sq Jx + sq Jy) + (R_H * B_ext) * 0 := by
          unfold sq
          rw [mul_comm Jy Jx, sub_self]
      _ = eta * (sq Jx + sq Jy) := by rw [mul_zero, add_zero]
  refine ⟨h_work, ?_, ?_⟩
  · intro heta
    rw [h_work]
    exact mul_nonneg heta (add_nonneg (sq_nonneg Jx) (sq_nonneg Jy))
  · intro heta_pos hJ_ne
    rw [h_work]
    have h_norm_pos : (0 : F) < sq Jx + sq Jy := by
      cases hJ_ne with
      | inl hJx => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hJx) (sq_nonneg Jy)
      | inr hJy => exact add_pos_of_nonneg_of_pos (sq_nonneg Jx) (sq_pos_of_ne_zero hJy)
    exact OrderedField.mul_pos heta_pos h_norm_pos

/-- **Theorem 33.2 (`emergent_hall_reciprocity_breaking_exact`)**:
    **Strict Violation of Rayleigh-Carson Reciprocity in a Fixed Magnetic Field**:
    Comparing two transport states `A` and `B` of the same 2D Hall bar at fixed `B_ext`:
    1. The reciprocal reaction defect equals twice the Hall gyrotropy times the signed 2D current
       parallelogram area:
       `(Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) = 2 * (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B)`;
    2. Whenever `R_H ≠ 0`, `B_ext ≠ 0`, and `(Jx_A, Jy_A)` and `(Jx_B, Jy_B)` span a non-zero area
       (`Jx_A * Jy_B - Jy_A * Jx_B ≠ 0`), Rayleigh-Carson reciprocity is **strictly violated**:
       `(Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) ≠ 0` and
       `Ex_A * Jx_B + Ey_A * Jy_B ≠ Ex_B * Jx_A + Ey_B * Jy_A`. -/
theorem emergent_hall_reciprocity_breaking_exact
    {eta R_H B_ext Jx_A Jy_A Ex_A Ey_A Jx_B Jy_B Ex_B Ey_B : F}
    (hEx_A : Ex_A = eta * Jx_A - R_H * B_ext * Jy_A)
    (hEy_A : Ey_A = R_H * B_ext * Jx_A + eta * Jy_A)
    (hEx_B : Ex_B = eta * Jx_B - R_H * B_ext * Jy_B)
    (hEy_B : Ey_B = R_H * B_ext * Jx_B + eta * Jy_B) :
    ((Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) =
      2 * (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B)) ∧
    (R_H ≠ 0 → B_ext ≠ 0 → Jx_A * Jy_B - Jy_A * Jx_B ≠ 0 →
      ((Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) ≠ 0 ∧
       Ex_A * Jx_B + Ey_A * Jy_B ≠ Ex_B * Jx_A + Ey_B * Jy_A)) := by
  let S := eta * (Jx_A * Jx_B + Jy_A * Jy_B)
  let D := (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B)
  have hAB : Ex_A * Jx_B + Ey_A * Jy_B = S + D :=
    m30_hall_bilinear_expand hEx_A hEy_A
  have h_area_swap : Jx_B * Jy_A - Jy_B * Jx_A = -(Jx_A * Jy_B - Jy_A * Jx_B) := by
    rw [mul_comm Jx_B Jy_A, mul_comm Jy_B Jx_A, ← neg_sub (Jx_A * Jy_B) (Jy_A * Jx_B)]
  have hBA : Ex_B * Jx_A + Ey_B * Jy_A = S - D := by
    calc Ex_B * Jx_A + Ey_B * Jy_A
      _ = eta * (Jx_B * Jx_A + Jy_B * Jy_A) + (R_H * B_ext) * (Jx_B * Jy_A - Jy_B * Jx_A) :=
          m30_hall_bilinear_expand hEx_B hEy_B
      _ = S + (R_H * B_ext) * (-(Jx_A * Jy_B - Jy_A * Jx_B)) := by
          rw [mul_comm Jx_B Jx_A, mul_comm Jy_B Jy_A, h_area_swap]
      _ = S - D := by rw [mul_neg, ← sub_eq_add_neg]
  have h_defect :
      (Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) =
        2 * (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B) := by
    calc (Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A)
      _ = (S + D) - (S - D) := by rw [hAB, hBA]
      _ = 2 * D := m30_add_sub_sub_cancel S D
      _ = 2 * (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B) :=
          (mul_assoc 2 (R_H * B_ext) (Jx_A * Jy_B - Jy_A * Jx_B)).symm
  refine ⟨h_defect, ?_⟩
  intro hRH hB h_area
  have h_rhs_ne : 2 * (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hRH hB)) h_area
  have h_diff_ne : (Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) ≠ 0 := by
    rw [h_defect]
    exact h_rhs_ne
  refine ⟨h_diff_ne, ?_⟩
  intro heq
  apply h_diff_ne
  rw [heq, sub_self]

/-- **Theorem 33.3 (`emergent_onsager_casimir_field_reversal_reciprocity`)**:
    **Emergent Onsager-Casimir Magnetic-Field-Reversal Reciprocity**:
    Comparing experiment `A` in external magnetic field `+B_ext` against experiment `B` in the
    time-reversed magnetic field `-B_ext` restores **exact** microscopic reciprocity:
    `Ex_A(+B_ext) * Jx_B + Ey_A(+B_ext) * Jy_B = Ex_B(-B_ext) * Jx_A + Ey_B(-B_ext) * Jy_A`. -/
theorem emergent_onsager_casimir_field_reversal_reciprocity
    {eta R_H B_ext Jx_A Jy_A Ex_A Ey_A Jx_B Jy_B Ex_B_rev Ey_B_rev : F}
    (hEx_A : Ex_A = eta * Jx_A - R_H * B_ext * Jy_A)
    (hEy_A : Ey_A = R_H * B_ext * Jx_A + eta * Jy_A)
    (hEx_B_rev : Ex_B_rev = eta * Jx_B - R_H * (-B_ext) * Jy_B)
    (hEy_B_rev : Ey_B_rev = R_H * (-B_ext) * Jx_B + eta * Jy_B) :
    Ex_A * Jx_B + Ey_A * Jy_B = Ex_B_rev * Jx_A + Ey_B_rev * Jy_A := by
  have hAB := m30_hall_bilinear_expand (Jx_B := Jx_B) (Jy_B := Jy_B) hEx_A hEy_A
  have hBA_rev := m30_hall_bilinear_expand (Jx_B := Jx_A) (Jy_B := Jy_A) hEx_B_rev hEy_B_rev
  have h_area_swap : Jx_B * Jy_A - Jy_B * Jx_A = -(Jx_A * Jy_B - Jy_A * Jx_B) := by
    rw [mul_comm Jx_B Jy_A, mul_comm Jy_B Jx_A, ← neg_sub (Jx_A * Jy_B) (Jy_A * Jx_B)]
  calc Ex_A * Jx_B + Ey_A * Jy_B
    _ = eta * (Jx_A * Jx_B + Jy_A * Jy_B) +
          (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B) := hAB
    _ = eta * (Jx_B * Jx_A + Jy_B * Jy_A) +
          (-(R_H * B_ext)) * (-(Jx_A * Jy_B - Jy_A * Jx_B)) := by
        rw [mul_comm Jx_A Jx_B, mul_comm Jy_A Jy_B, neg_mul_neg]
    _ = eta * (Jx_B * Jx_A + Jy_B * Jy_A) +
          (R_H * (-B_ext)) * (Jx_B * Jy_A - Jy_B * Jx_A) := by
        rw [mul_neg R_H B_ext, h_area_swap]
    _ = Ex_B_rev * Jx_A + Ey_B_rev * Jy_A := hBA_rev.symm

/-- **Theorem 33.4 (`emergent_hall_bar_vs_corbino_geometric_magnetoresistance`)**:
    **Boundary-Topology Duality — Open Hall Bar (`Jy = 0`) vs. Closed Corbino Disk (`Ey = 0`)**:
    From the SAME local 2D Lorentz-Drude law `E = eta * J + R_H * (B_ext × J)` (`0 < eta`):
    1. In an insulating-edge **Hall bar** (`Jy = 0`), transverse charge accumulation builds up the
       Hall field `Ey_bar = R_H * B_ext * Jx` to cancel Lorentz deflection, leaving longitudinal
       resistivity completely unchanged (`Ex_bar = eta * Jx`, zero classical longitudinal magnetoresistance);
    2. In an annular **Corbino disk** (`Ey = 0`), the shorted azimuthal loop permits circulating Hall
       current `Jy_corb = (-(R_H * B_ext * Jx)) / eta`, inflating the radial electric field to
       `Ex_corb = (eta + sq (R_H * B_ext) / eta) * Jx` with **strictly positive geometric magnetoresistance**
       `0 < Ex_corb * Jx - Ex_bar * Jx` whenever `R_H ≠ 0`, `B_ext ≠ 0`, and `Jx ≠ 0`. -/
theorem emergent_hall_bar_vs_corbino_geometric_magnetoresistance
    {eta R_H B_ext Jx Ex_bar Ey_bar Jy_corb Ex_corb : F}
    (heta : (0 : F) < eta)
    (hEx_bar : Ex_bar = eta * Jx - R_H * B_ext * 0)
    (hEy_bar : Ey_bar = R_H * B_ext * Jx + eta * 0)
    (hEx_corb : Ex_corb = eta * Jx - R_H * B_ext * Jy_corb)
    (hEy_corb : (0 : F) = R_H * B_ext * Jx + eta * Jy_corb) :
    (Ex_bar = eta * Jx ∧ Ey_bar = R_H * B_ext * Jx) ∧
    (Jy_corb = (-(R_H * B_ext * Jx)) / eta ∧
     Ex_corb = (eta + sq (R_H * B_ext) / eta) * Jx ∧
     Ex_corb * Jx - Ex_bar * Jx = (sq (R_H * B_ext) / eta) * sq Jx) ∧
    (R_H ≠ 0 → B_ext ≠ 0 → Jx ≠ 0 → (0 : F) < Ex_corb * Jx - Ex_bar * Jx) := by
  have heta_ne : eta ≠ 0 := ne_of_gt heta
  have h_bar_x : Ex_bar = eta * Jx := by
    rw [hEx_bar, mul_zero, sub_zero]
  have h_bar_y : Ey_bar = R_H * B_ext * Jx := by
    rw [hEy_bar, mul_zero, add_zero]
  have h_eta_Jy : eta * Jy_corb = -(R_H * B_ext * Jx) :=
    eq_neg_of_add_eq_zero hEy_corb.symm
  have h_Jy_corb : Jy_corb = (-(R_H * B_ext * Jx)) / eta :=
    (eq_div_iff_mul_eq heta_ne).mpr h_eta_Jy
  have h_Ex_corb : Ex_corb = (eta + sq (R_H * B_ext) / eta) * Jx := by
    apply eq_of_mul_right_cancel heta_ne
    have h_lhs : Ex_corb * eta = (sq eta + sq (R_H * B_ext)) * Jx := by
      calc Ex_corb * eta
        _ = (eta * Jx) * eta - ((R_H * B_ext) * Jy_corb) * eta := by
            rw [hEx_corb, sub_mul]
        _ = (eta * eta) * Jx - (R_H * B_ext) * (eta * Jy_corb) := by
            rw [mul_assoc eta Jx eta, mul_comm Jx eta, ← mul_assoc eta eta Jx,
                mul_assoc (R_H * B_ext) Jy_corb eta, mul_comm Jy_corb eta]
        _ = sq eta * Jx - (R_H * B_ext) * (-((R_H * B_ext) * Jx)) := by
            unfold sq
            rw [h_eta_Jy]
        _ = sq eta * Jx + ((R_H * B_ext) * (R_H * B_ext)) * Jx := by
            rw [mul_neg, sub_eq_add_neg, neg_neg, ← mul_assoc (R_H * B_ext) (R_H * B_ext) Jx]
        _ = (sq eta + sq (R_H * B_ext)) * Jx := by
            unfold sq
            rw [← add_mul]
    have h_rhs : ((eta + sq (R_H * B_ext) / eta) * Jx) * eta =
        (sq eta + sq (R_H * B_ext)) * Jx := by
      calc ((eta + sq (R_H * B_ext) / eta) * Jx) * eta
        _ = ((eta + sq (R_H * B_ext) / eta) * eta) * Jx := by
            rw [mul_assoc _ Jx eta, mul_comm Jx eta, ← mul_assoc]
        _ = (eta * eta + (sq (R_H * B_ext) / eta) * eta) * Jx := by rw [add_mul]
        _ = (sq eta + sq (R_H * B_ext)) * Jx := by
            unfold sq
            rw [div_mul_cancel _ heta_ne]
    exact h_lhs.trans h_rhs.symm
  have h_excess : Ex_corb * Jx - Ex_bar * Jx = (sq (R_H * B_ext) / eta) * sq Jx := by
    calc Ex_corb * Jx - Ex_bar * Jx
      _ = ((eta + sq (R_H * B_ext) / eta) * Jx) * Jx - (eta * Jx) * Jx := by
          rw [h_Ex_corb, h_bar_x]
      _ = (eta + sq (R_H * B_ext) / eta) * sq Jx - eta * sq Jx := by
          rw [mul_assoc (eta + sq (R_H * B_ext) / eta) Jx Jx, mul_assoc eta Jx Jx]
          rfl
      _ = ((eta + sq (R_H * B_ext) / eta) - eta) * sq Jx := (sub_mul _ _ _).symm
      _ = (sq (R_H * B_ext) / eta) * sq Jx := by
          rw [add_comm eta (sq (R_H * B_ext) / eta), add_sub_cancel]
  refine ⟨⟨h_bar_x, h_bar_y⟩, ⟨h_Jy_corb, h_Ex_corb, h_excess⟩, ?_⟩
  intro hRH hB hJx
  rw [h_excess]
  exact OrderedField.mul_pos
    (div_pos (sq_pos_of_ne_zero (mul_ne_zero hRH hB)) heta)
    (sq_pos_of_ne_zero hJx)

/-- **Theorem 33.5 (`emergent_gyrator_lossless_passivity`)**:
    **Tellegen's 2-Port Hall Gyrator Instantaneous Losslessness**:
    For any 2-port Hall gyrator `i1 = g_H * v2`, `i2 = -(g_H * v1)`, total instantaneous 2-port
    power vanishes identically (`v1 * i1 + v2 * i2 = 0`) for all `(g_H, v1, v2)`. -/
theorem emergent_gyrator_lossless_passivity {g_H v1 v2 i1 i2 : F}
    (hi1 : i1 = g_H * v2)
    (hi2 : i2 = -(g_H * v1)) :
    v1 * i1 + v2 * i2 = 0 := by
  have h_swap : v2 * (g_H * v1) = v1 * (g_H * v2) := by
    calc v2 * (g_H * v1)
      _ = (v2 * g_H) * v1 := (mul_assoc v2 g_H v1).symm
      _ = v1 * (v2 * g_H) := mul_comm (v2 * g_H) v1
      _ = v1 * (g_H * v2) := by rw [mul_comm v2 g_H]
  rw [hi1, hi2, mul_neg, h_swap, add_neg_cancel]

/-- **Theorem 33.6 (`emergent_gyrator_antireciprocity_and_inversion`)**:
    **Gyrator Skew-Adjoint Anti-Reciprocity & Ohmic Impedance Inversion**:
    1. Any 2-port Hall gyrator is strictly anti-reciprocal:
       `(v1_A * i1_B + v2_A * i2_B) + (v1_B * i1_A + v2_B * i2_A) = 0`;
    2. Terminating port 2 in an Ohmic resistor `v2 = R_L * (-i2)` synthesizes exact dual input
       conductance `i1 = (sq g_H * R_L) * v1` at port 1, strictly positive (`0 < sq g_H * R_L`)
       whenever `g_H ≠ 0` and `0 < R_L`. -/
theorem emergent_gyrator_antireciprocity_and_inversion
    {g_H v1_A v2_A i1_A i2_A v1_B v2_B i1_B i2_B R_L : F}
    (hi1_A : i1_A = g_H * v2_A)
    (hi2_A : i2_A = -(g_H * v1_A))
    (hi1_B : i1_B = g_H * v2_B)
    (hi2_B : i2_B = -(g_H * v1_B)) :
    ((v1_A * i1_B + v2_A * i2_B) + (v1_B * i1_A + v2_B * i2_A) = 0) ∧
    (v2_A = R_L * (-i2_A) → i1_A = (sq g_H * R_L) * v1_A) ∧
    (g_H ≠ 0 → (0 : F) < R_L → (0 : F) < sq g_H * R_L) := by
  have h_pair1 : v1_A * (g_H * v2_B) + v2_B * (-(g_H * v1_A)) = 0 :=
    emergent_gyrator_lossless_passivity rfl rfl
  have h_pair2 : v1_B * (g_H * v2_A) + v2_A * (-(g_H * v1_B)) = 0 :=
    emergent_gyrator_lossless_passivity rfl rfl
  have h_anti : (v1_A * i1_B + v2_A * i2_B) + (v1_B * i1_A + v2_B * i2_A) = 0 := by
    rw [hi1_A, hi2_A, hi1_B, hi2_B]
    calc (v1_A * (g_H * v2_B) + v2_A * (-(g_H * v1_B))) +
           (v1_B * (g_H * v2_A) + v2_B * (-(g_H * v1_A)))
      _ = (v1_A * (g_H * v2_B) + v1_B * (g_H * v2_A)) +
            (v2_A * (-(g_H * v1_B)) + v2_B * (-(g_H * v1_A))) :=
          add_add_add_comm _ _ _ _
      _ = (v1_A * (g_H * v2_B) + v1_B * (g_H * v2_A)) +
            (v2_B * (-(g_H * v1_A)) + v2_A * (-(g_H * v1_B))) := by
          rw [add_comm (v2_A * (-(g_H * v1_B))) (v2_B * (-(g_H * v1_A)))]
      _ = (v1_A * (g_H * v2_B) + v2_B * (-(g_H * v1_A))) +
            (v1_B * (g_H * v2_A) + v2_A * (-(g_H * v1_B))) :=
          add_add_add_comm _ _ _ _
      _ = 0 := by rw [h_pair1, h_pair2, add_zero]
  refine ⟨h_anti, ?_, ?_⟩
  · intro h_load
    calc i1_A
      _ = g_H * (R_L * (-(-(g_H * v1_A)))) := by rw [hi1_A, h_load, hi2_A]
      _ = g_H * (R_L * (g_H * v1_A)) := by rw [neg_neg]
      _ = g_H * ((R_L * g_H) * v1_A) := by rw [← mul_assoc R_L g_H v1_A]
      _ = (g_H * (g_H * R_L)) * v1_A := by rw [mul_comm R_L g_H, ← mul_assoc]
      _ = (sq g_H * R_L) * v1_A := by
          unfold sq
          rw [← mul_assoc g_H g_H R_L]
  · intro hg hRL
    exact OrderedField.mul_pos (sq_pos_of_ne_zero hg) hRL

/-- **Theorem 33.7 (`emergent_gyrator_capacitor_synthesizes_inductor`)**:
    **Emergent Capacitor-to-Inductor Dual Synthesis via Tellegen's Hall Gyrator**:
    When port 2 of a lossless Hall gyrator (`i1 = g_H * v2`, `i2 = -(g_H * v1)`, `g_H ≠ 0`)
    terminates into a pure electrostatic capacitor `C * (v2_1 - v2_0) = dt * (-i2_bar)` (`0 < C`):
    1. Port 1 obeys **Faraday's exact discrete inductor law** `(C / sq g_H) * (i1_1 - i1_0) = dt * v1_bar`
       with synthesized effective inductance `L_eq = C / sq g_H`;
    2. The synthesized inductance is strictly positive (`0 < C / sq g_H`);
    3. Synthesized magnetic inductor energy at port 1 equals electrostatic capacitor energy at port 2
       identically (`((C / sq g_H) * sq i1) / 2 = (C * sq v2) / 2` at both step endpoints); and
    4. Discrete midpoint inductor energy increment equals exact port-1 electrical work
       `dt * (v1_bar * ((i1_1 + i1_0) / 2))`. -/
theorem emergent_gyrator_capacitor_synthesizes_inductor
    {g_H C dt v1_bar v2_0 v2_1 i1_0 i1_1 i2_bar : F}
    (hg : g_H ≠ 0)
    (hC : (0 : F) < C)
    (hi1_0 : i1_0 = g_H * v2_0)
    (hi1_1 : i1_1 = g_H * v2_1)
    (hi2_bar : i2_bar = -(g_H * v1_bar))
    (h_cap : C * (v2_1 - v2_0) = dt * (-i2_bar)) :
    ((C / sq g_H) * (i1_1 - i1_0) = dt * v1_bar) ∧
    ((0 : F) < C / sq g_H) ∧
    (((C / sq g_H) * sq i1_0) / 2 = (C * sq v2_0) / 2) ∧
    (((C / sq g_H) * sq i1_1) / 2 = (C * sq v2_1) / 2) ∧
    (((C / sq g_H) * sq i1_1) / 2 - ((C / sq g_H) * sq i1_0) / 2 =
      dt * (v1_bar * ((i1_1 + i1_0) / 2))) := by
  have h_sq_pos : (0 : F) < sq g_H := sq_pos_of_ne_zero hg
  have h_sq_ne : sq g_H ≠ 0 := ne_of_gt h_sq_pos
  have hL_pos : (0 : F) < C / sq g_H := div_pos hC h_sq_pos
  have h_faraday : (C / sq g_H) * (i1_1 - i1_0) = dt * v1_bar := by
    apply eq_of_mul_right_cancel hg
    calc ((C / sq g_H) * (i1_1 - i1_0)) * g_H
      _ = ((C / sq g_H) * (g_H * (v2_1 - v2_0))) * g_H := by
          rw [hi1_1, hi1_0, ← mul_sub]
      _ = (C / sq g_H) * ((g_H * (v2_1 - v2_0)) * g_H) :=
          mul_assoc (C / sq g_H) _ g_H
      _ = (C / sq g_H) * (sq g_H * (v2_1 - v2_0)) := by
          unfold sq
          rw [mul_assoc g_H (v2_1 - v2_0) g_H, mul_comm (v2_1 - v2_0) g_H,
              ← mul_assoc g_H g_H (v2_1 - v2_0)]
      _ = ((C / sq g_H) * sq g_H) * (v2_1 - v2_0) :=
          (mul_assoc (C / sq g_H) (sq g_H) (v2_1 - v2_0)).symm
      _ = C * (v2_1 - v2_0) := by rw [div_mul_cancel C h_sq_ne]
      _ = dt * (-(-(g_H * v1_bar))) := by rw [h_cap, hi2_bar]
      _ = dt * (v1_bar * g_H) := by rw [neg_neg, mul_comm g_H v1_bar]
      _ = (dt * v1_bar) * g_H := (mul_assoc dt v1_bar g_H).symm
  have h_energy0 : ((C / sq g_H) * sq i1_0) / 2 = (C * sq v2_0) / 2 := by
    rw [hi1_0, m30_sq_mul, ← mul_assoc (C / sq g_H) (sq g_H) (sq v2_0),
        div_mul_cancel C h_sq_ne]
  have h_energy1 : ((C / sq g_H) * sq i1_1) / 2 = (C * sq v2_1) / 2 := by
    rw [hi1_1, m30_sq_mul, ← mul_assoc (C / sq g_H) (sq g_H) (sq v2_1),
        div_mul_cancel C h_sq_ne]
  have h_step_work :
      ((C / sq g_H) * sq i1_1) / 2 - ((C / sq g_H) * sq i1_0) / 2 =
        dt * (v1_bar * ((i1_1 + i1_0) / 2)) := by
    calc ((C / sq g_H) * sq i1_1) / 2 - ((C / sq g_H) * sq i1_0) / 2
      _ = (C / sq g_H) * (i1_1 - i1_0) * ((i1_1 + i1_0) / 2) :=
          midpoint_quadratic_diff (C / sq g_H) i1_1 i1_0
      _ = (dt * v1_bar) * ((i1_1 + i1_0) / 2) := by rw [h_faraday]
      _ = dt * (v1_bar * ((i1_1 + i1_0) / 2)) := mul_assoc dt v1_bar _
  exact ⟨h_faraday, hL_pos, h_energy0, h_energy1, h_step_work⟩

/-- **Theorem 33.8 (`emergent_gyrator_coilless_lc_resonator_conservation`)**:
    **Coil-Less Two-Capacitor + Hall-Gyrator Harmonic Oscillator Conservation**:
    While any passive RC or switched-capacitor network of capacitors strictly dissipates Bregman
    electrostatic energy, shunting port 1 of a gyrator-capacitor synthesized inductor (`C2`, `g_H ≠ 0`)
    across a primary capacitor `C1` (`C1 * (v1_1 - v1_0) = dt * (-i1_bar)` under midpoint variables
    `v1_bar = (v1_1 + v1_0) / 2`, `i1_bar = (i1_1 + i1_0) / 2`) yields an **exact energy-conserving
    coil-less `LC` resonator** over every discrete time step `dt`:
    `(C1 * sq v1_1) / 2 + (C2 * sq v2_1) / 2 = (C1 * sq v1_0) / 2 + (C2 * sq v2_0) / 2`. -/
theorem emergent_gyrator_coilless_lc_resonator_conservation
    {g_H C1 C2 dt v1_0 v1_1 v2_0 v2_1 i1_0 i1_1 i2_bar : F}
    (hg : g_H ≠ 0)
    (hC2 : (0 : F) < C2)
    (hi1_0 : i1_0 = g_H * v2_0)
    (hi1_1 : i1_1 = g_H * v2_1)
    (hi2_bar : i2_bar = -(g_H * ((v1_1 + v1_0) / 2)))
    (h_cap1 : C1 * (v1_1 - v1_0) = dt * (-((i1_1 + i1_0) / 2)))
    (h_cap2 : C2 * (v2_1 - v2_0) = dt * (-i2_bar)) :
    (C1 * sq v1_1) / 2 + (C2 * sq v2_1) / 2 =
      (C1 * sq v1_0) / 2 + (C2 * sq v2_0) / 2 := by
  let v1_bar := (v1_1 + v1_0) / 2
  let i1_bar := (i1_1 + i1_0) / 2
  have h_synth :=
    emergent_gyrator_capacitor_synthesizes_inductor hg hC2 hi1_0 hi1_1 hi2_bar h_cap2
  have h_dE1 : (C1 * sq v1_1) / 2 - (C1 * sq v1_0) / 2 = -(dt * (v1_bar * i1_bar)) := by
    calc (C1 * sq v1_1) / 2 - (C1 * sq v1_0) / 2
      _ = C1 * (v1_1 - v1_0) * v1_bar := midpoint_quadratic_diff C1 v1_1 v1_0
      _ = (dt * (-i1_bar)) * v1_bar := by rw [h_cap1]
      _ = (-(dt * i1_bar)) * v1_bar := by rw [mul_neg]
      _ = -((dt * i1_bar) * v1_bar) := neg_mul (dt * i1_bar) v1_bar
      _ = -(dt * (v1_bar * i1_bar)) := by rw [mul_assoc dt i1_bar v1_bar, mul_comm i1_bar v1_bar]
  have h_dE2 : (C2 * sq v2_1) / 2 - (C2 * sq v2_0) / 2 = dt * (v1_bar * i1_bar) := by
    rw [← h_synth.2.2.1, ← h_synth.2.2.2.1]
    exact h_synth.2.2.2.2
  apply sub_eq_zero_iff.mp
  calc ((C1 * sq v1_1) / 2 + (C2 * sq v2_1) / 2) -
         ((C1 * sq v1_0) / 2 + (C2 * sq v2_0) / 2)
    _ = ((C1 * sq v1_1) / 2 - (C1 * sq v1_0) / 2) +
          ((C2 * sq v2_1) / 2 - (C2 * sq v2_0) / 2) :=
        (sub_add_sub_comm _ _ _ _).symm
    _ = -(dt * (v1_bar * i1_bar)) + dt * (v1_bar * i1_bar) := by rw [h_dE1, h_dE2]
    _ = 0 := neg_add_cancel _

/-- **Theorem 33.9 (`emergent_three_gyrator_ring_synthesizes_circulator`)**:
    **Topological Synthesis of a 3-Port Chiral Circulator from a Cyclic Ring of 2-Port Hall Gyrators**:
    Coupling three nodes `(1, 2, 3)` in a directed triangle `(1 → 2), (2 → 3), (3 → 1)` of identical
    2-port Hall gyrators of gyration conductance `g` produces, by KCL at each port, the exact
    3-port skew-symmetric Hall circulator admittance law
    `i1 = g * (v2 - v3)`, `i2 = g * (v3 - v1)`, `i3 = g * (v1 - v2)`. -/
theorem emergent_three_gyrator_ring_synthesizes_circulator
    {g v1 v2 v3 i12_1 i12_2 i23_2 i23_3 i31_3 i31_1 i1 i2 i3 : F}
    (h12_1 : i12_1 = g * v2) (h12_2 : i12_2 = -(g * v1))
    (h23_2 : i23_2 = g * v3) (h23_3 : i23_3 = -(g * v2))
    (h31_3 : i31_3 = g * v1) (h31_1 : i31_1 = -(g * v3))
    (hkcl1 : i1 = i12_1 + i31_1)
    (hkcl2 : i2 = i23_2 + i12_2)
    (hkcl3 : i3 = i31_3 + i23_3) :
    (i1 = g * (v2 - v3)) ∧ (i2 = g * (v3 - v1)) ∧ (i3 = g * (v1 - v2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hkcl1, h12_1, h31_1, ← sub_eq_add_neg, ← mul_sub]
  · rw [hkcl2, h23_2, h12_2, ← sub_eq_add_neg, ← mul_sub]
  · rw [hkcl3, h31_3, h23_3, ← sub_eq_add_neg, ← mul_sub]

/-- **Theorem 33.10 (`emergent_three_port_circulator_kcl_and_lossless`)**:
    **Exact 3-Terminal KCL & Zero-Dissipation Losslessness of the 3-Port Skew-Symmetric Hall Ring**:
    For any 3-port skew-symmetric Hall circulator `i1 = g * (v2 - v3)`, `i2 = g * (v3 - v1)`,
    `i3 = g * (v1 - v2)`:
    1. Exact 3-terminal Kirchhoff current conservation `i1 + i2 + i3 = 0` holds for all `(v1, v2, v3)`;
    2. Total instantaneous 3-port electrical dissipation `(v1 * i1 + v2 * i2) + v3 * i3 = 0` vanishes
       identically for all `(v1, v2, v3)`. -/
theorem emergent_three_port_circulator_kcl_and_lossless
    {g v1 v2 v3 i1 i2 i3 : F}
    (hi1 : i1 = g * (v2 - v3))
    (hi2 : i2 = g * (v3 - v1))
    (hi3 : i3 = g * (v1 - v2)) :
    (i1 + i2 + i3 = 0) ∧ ((v1 * i1 + v2 * i2) + v3 * i3 = 0) := by
  have h_kcl : i1 + i2 + i3 = 0 := by
    calc (i1 + i2) + i3
      _ = (g * (v2 - v3) + g * (v3 - v1)) + g * (v1 - v2) := by rw [hi1, hi2, hi3]
      _ = g * ((v2 - v3) + (v3 - v1)) + g * (v1 - v2) := by rw [← mul_add]
      _ = g * (v2 - v1) + g * (v1 - v2) := by rw [sub_add_sub_cancel v2 v3 v1]
      _ = g * ((v2 - v1) + (v1 - v2)) := by rw [← mul_add]
      _ = g * (v2 - v2) := by rw [sub_add_sub_cancel v2 v1 v2]
      _ = 0 := by rw [sub_self, mul_zero]
  have h_p1 : v1 * i1 = g * (v1 * v2 - v1 * v3) := by
    rw [hi1, ← mul_assoc v1 g (v2 - v3), mul_comm v1 g, mul_assoc g v1 (v2 - v3), mul_sub]
  have h_p2 : v2 * i2 = g * (v2 * v3 - v1 * v2) := by
    rw [hi2, ← mul_assoc v2 g (v3 - v1), mul_comm v2 g, mul_assoc g v2 (v3 - v1),
        mul_sub, mul_comm v2 v1]
  have h_p3 : v3 * i3 = g * (v1 * v3 - v2 * v3) := by
    rw [hi3, ← mul_assoc v3 g (v1 - v2), mul_comm v3 g, mul_assoc g v3 (v1 - v2),
        mul_sub, mul_comm v3 v1, mul_comm v3 v2]
  have h_lossless : (v1 * i1 + v2 * i2) + v3 * i3 = 0 := by
    calc (v1 * i1 + v2 * i2) + v3 * i3
      _ = (g * (v1 * v2 - v1 * v3) + g * (v2 * v3 - v1 * v2)) +
            g * (v1 * v3 - v2 * v3) := by rw [h_p1, h_p2, h_p3]
      _ = g * ((v2 * v3 - v1 * v2) + (v1 * v2 - v1 * v3)) +
            g * (v1 * v3 - v2 * v3) := by
          rw [← mul_add, add_comm (v1 * v2 - v1 * v3) (v2 * v3 - v1 * v2)]
      _ = g * (v2 * v3 - v1 * v3) + g * (v1 * v3 - v2 * v3) := by
          rw [sub_add_sub_cancel (v2 * v3) (v1 * v2) (v1 * v3)]
      _ = g * ((v2 * v3 - v1 * v3) + (v1 * v3 - v2 * v3)) := by rw [← mul_add]
      _ = g * (v2 * v3 - v2 * v3) := by
          rw [sub_add_sub_cancel (v2 * v3) (v1 * v3) (v2 * v3)]
      _ = 0 := by rw [sub_self, mul_zero]
  exact ⟨h_kcl, h_lossless⟩

/-- **Theorem 33.11 (`emergent_three_port_circulator_perfect_chiral_isolation`)**:
    **Exact Matched-Load Unidirectional Signal Routing & 100% Port Isolation**:
    When ports 2 and 3 of the 3-port skew-symmetric Hall circulator (`0 < g`) are terminated in
    matched resistive loads `G_L = g` (`i2 = -(g * v2)`, `i3 = -(g * v3)`), over ANY `OrderedField F`
    (requiring zero square roots!):
    1. **100% Port-3 Isolation**: `v3 = 0` and `i3 = 0` identically;
    2. **100% Forward Port-1 → Port-2 Transmission**: `v2 = v1` and `v2 * (-i2) = v1 * i1`;
    3. **Zero-Reflection Matched Input Conductance at Port 1**: `i1 = g * v1` (with strict input power
       `0 < v1 * i1` for `v1 ≠ 0`). -/
theorem emergent_three_port_circulator_perfect_chiral_isolation
    {g v1 v2 v3 i1 i2 i3 : F}
    (hg : (0 : F) < g)
    (hi1 : i1 = g * (v2 - v3))
    (hi2 : i2 = g * (v3 - v1))
    (hi3 : i3 = g * (v1 - v2))
    (h_load2 : i2 = -(g * v2))
    (h_load3 : i3 = -(g * v3)) :
    (v3 = 0 ∧ i3 = 0) ∧
    (v2 = v1 ∧ v2 * (-i2) = v1 * i1) ∧
    (i1 = g * v1 ∧ (v1 ≠ 0 → (0 : F) < v1 * i1)) := by
  have hg_ne : g ≠ 0 := ne_of_gt hg
  have h_eq2 : v3 - v1 = -v2 := by
    apply eq_of_mul_right_cancel hg_ne
    calc (v3 - v1) * g
      _ = g * (v3 - v1) := mul_comm (v3 - v1) g
      _ = -(g * v2) := hi2.symm.trans h_load2
      _ = g * (-v2) := (mul_neg g v2).symm
      _ = (-v2) * g := mul_comm g (-v2)
  have h_eq3 : v1 - v2 = -v3 := by
    apply eq_of_mul_right_cancel hg_ne
    calc (v1 - v2) * g
      _ = g * (v1 - v2) := mul_comm (v1 - v2) g
      _ = -(g * v3) := hi3.symm.trans h_load3
      _ = g * (-v3) := (mul_neg g v3).symm
      _ = (-v3) * g := mul_comm g (-v3)
  have hv3_eq_diff : v3 = v1 - v2 := by
    calc v3
      _ = (v3 - v1) + v1 := (sub_add_cancel v3 v1).symm
      _ = (-v2) + v1 := by rw [h_eq2]
      _ = v1 - v2 := by rw [add_comm (-v2) v1, ← sub_eq_add_neg v1 v2]
  have hv3_self_neg : v3 = -v3 := hv3_eq_diff.trans h_eq3
  have hv3 : v3 = 0 := by
    apply m30_eq_of_two_mul_eq
    calc 2 * v3
      _ = v3 + v3 := m30_two_mul v3
      _ = (-v3) + v3 := congrArg (fun x => x + v3) hv3_self_neg
      _ = 0 := neg_add_cancel v3
      _ = 2 * 0 := (mul_zero 2).symm
  have hi3_zero : i3 = 0 := by
    rw [h_load3, hv3, mul_zero, neg_zero]
  have hv2 : v2 = v1 := by
    have h_diff0 : v1 - v2 = 0 := by
      rw [h_eq3, hv3, neg_zero]
    exact (sub_eq_zero_iff.mp h_diff0).symm
  have hi1_match : i1 = g * v1 := by
    rw [hi1, hv2, hv3, sub_zero]
  have h_pwr : v2 * (-i2) = v1 * i1 := by
    rw [h_load2, neg_neg, hv2, ← hi1_match]
  refine ⟨⟨hv3, hi3_zero⟩, ⟨hv2, h_pwr⟩, ⟨hi1_match, ?_⟩⟩
  intro hv1
  have h_v1_i1 : v1 * i1 = g * sq v1 := by
    unfold sq
    rw [hi1_match, ← mul_assoc v1 g v1, mul_comm v1 g, mul_assoc g v1 v1]
  rw [h_v1_i1]
  exact OrderedField.mul_pos hg (sq_pos_of_ne_zero hv1)

/-- **Theorem 33.12 (`emergent_three_port_circulator_chiral_wave_routing`)**:
    **Exact 3×3 Chiral Scattering-Wave Permutation & Unitary Power Conservation**:
    Decomposing arbitrary port states `(v_k, i_k)` (`k = 1, 2, 3`) of the 3-port skew-symmetric Hall
    circulator (`0 < g`) into normalized incident waves `a_k = (v_k + i_k / g) / 2` and reflected /
    outgoing waves `b_k = (v_k - i_k / g) / 2` at characteristic conductance `g`:
    1. Outgoing waves are an **exact chiral cyclic permutation (`1 → 2 → 3 → 1`)** of incident waves:
       `b2 = a1`, `b3 = a2`, and `b1 = a3` (zero self-reflection, zero reverse transmission!);
    2. Total outgoing wave power equals total incident wave power identically (unitary `S`-matrix):
       `(sq b1 + sq b2) + sq b3 = (sq a1 + sq a2) + sq a3`. -/
theorem emergent_three_port_circulator_chiral_wave_routing
    {g v1 v2 v3 i1 i2 i3 a1 a2 a3 b1 b2 b3 : F}
    (hg : (0 : F) < g)
    (hi1 : i1 = g * (v2 - v3))
    (hi2 : i2 = g * (v3 - v1))
    (hi3 : i3 = g * (v1 - v2))
    (ha1 : a1 = (v1 + i1 / g) / 2)
    (ha2 : a2 = (v2 + i2 / g) / 2)
    (ha3 : a3 = (v3 + i3 / g) / 2)
    (hb1 : b1 = (v1 - i1 / g) / 2)
    (hb2 : b2 = (v2 - i2 / g) / 2)
    (hb3 : b3 = (v3 - i3 / g) / 2) :
    (b2 = a1 ∧ b3 = a2 ∧ b1 = a3) ∧
    ((sq b1 + sq b2) + sq b3 = (sq a1 + sq a2) + sq a3) := by
  have hg_ne : g ≠ 0 := ne_of_gt hg
  have h_div1 : i1 / g = v2 - v3 := by
    rw [hi1, m30_mul_div_cancel_left_ne (v2 - v3) hg_ne]
  have h_div2 : i2 / g = v3 - v1 := by
    rw [hi2, m30_mul_div_cancel_left_ne (v3 - v1) hg_ne]
  have h_div3 : i3 / g = v1 - v2 := by
    rw [hi3, m30_mul_div_cancel_left_ne (v1 - v2) hg_ne]
  have hb2_eq : b2 = a1 := by
    rw [hb2, ha1, h_div2, h_div1, m30_cyclic_wave_id v1 v2 v3]
  have hb3_eq : b3 = a2 := by
    rw [hb3, ha2, h_div3, h_div2, m30_cyclic_wave_id v2 v3 v1]
  have hb1_eq : b1 = a3 := by
    rw [hb1, ha3, h_div1, h_div3, m30_cyclic_wave_id v3 v1 v2]
  have h_unitary : (sq b1 + sq b2) + sq b3 = (sq a1 + sq a2) + sq a3 := by
    rw [hb1_eq, hb2_eq, hb3_eq, add_comm (sq a3) (sq a1),
        add_assoc (sq a1) (sq a3) (sq a2), add_comm (sq a3) (sq a2), ← add_assoc]
  exact ⟨⟨hb2_eq, hb3_eq, hb1_eq⟩, h_unitary⟩

/-- **Theorem 33.13 (`emergent_three_port_circulator_field_reversal_chirality_flip`)**:
    **Onsager-Casimir Chirality Reversal of the 3-Port Circulator**:
    Reversing the perpendicular magnetic bias (`g ↦ -g`, so `i1 = (-g) * (v2 - v3)`,
    `i2 = (-g) * (v3 - v1)`, `i3 = (-g) * (v1 - v2)` at reference conductance `0 < g`)
    inverts the scattering matrix into the **opposite chiral permutation (`1 → 3 → 2 → 1`)**:
    `b3 = a1`, `b1 = a2`, and `b2 = a3`. -/
theorem emergent_three_port_circulator_field_reversal_chirality_flip
    {g v1 v2 v3 i1 i2 i3 a1 a2 a3 b1 b2 b3 : F}
    (hg : (0 : F) < g)
    (hi1 : i1 = (-g) * (v2 - v3))
    (hi2 : i2 = (-g) * (v3 - v1))
    (hi3 : i3 = (-g) * (v1 - v2))
    (ha1 : a1 = (v1 + i1 / g) / 2)
    (ha2 : a2 = (v2 + i2 / g) / 2)
    (ha3 : a3 = (v3 + i3 / g) / 2)
    (hb1 : b1 = (v1 - i1 / g) / 2)
    (hb2 : b2 = (v2 - i2 / g) / 2)
    (hb3 : b3 = (v3 - i3 / g) / 2) :
    b3 = a1 ∧ b1 = a2 ∧ b2 = a3 := by
  have hi1' : i1 = g * (v3 - v2) := by
    rw [hi1, neg_mul, ← mul_neg, neg_sub]
  have hi3' : i3 = g * (v2 - v1) := by
    rw [hi3, neg_mul, ← mul_neg, neg_sub]
  have hi2' : i2 = g * (v1 - v3) := by
    rw [hi2, neg_mul, ← mul_neg, neg_sub]
  have h_rev :=
    (emergent_three_port_circulator_chiral_wave_routing
      hg hi1' hi3' hi2' ha1 ha3 ha2 hb1 hb3 hb2).1
  exact ⟨h_rev.1, h_rev.2.2, h_rev.2.1⟩

end NonReciprocalHallGyratorCirculatorModule

/-! ## Module 34: Emergent Incremental Tellegen Orthogonality, Two-Trajectory L² Contraction of Forced Nonlinear R-L-C-Diode-MOSFET Networks (No-Chaos / Incremental Passivity), & Multi-Node Implicit-Step Uniqueness -/

section IncrementalContractionAndUniquenessModule

variable {F : Type u} [OrderedField F]

/-- Constructive chord monotonicity helper: any strictly increasing one-port law `f : F → F`
    satisfies `0 < (vA - vB) * (f vA - f vB)` around arbitrary distinct operating points `vA ≠ vB`,
    without requiring `f 0 = 0`. -/
theorem m31_strict_mono_incremental_pos {f : F → F}
    (h_mono : ∀ v1 v2 : F, v1 < v2 → f v1 < f v2)
    {vA vB : F} (hne : vA ≠ vB) :
    (0 : F) < (vA - vB) * (f vA - f vB) := by
  cases OrderedField.lt_trichotomy vA vB with
  | inl hlt =>
    have hv : (0 : F) < vB - vA := sub_pos_of_lt hlt
    have hi : (0 : F) < f vB - f vA := sub_pos_of_lt (h_mono vA vB hlt)
    have hp : (0 : F) < (vB - vA) * (f vB - f vA) := OrderedField.mul_pos hv hi
    rw [← neg_sub vA vB, ← neg_sub (f vA) (f vB), neg_mul_neg] at hp
    exact hp
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hne heq)
    | inr hgt =>
      exact OrderedField.mul_pos (sub_pos_of_lt hgt) (sub_pos_of_lt (h_mono vB vA hgt))

/-- Nonnegative chord monotonicity helper: any strictly increasing law `f : F → F` satisfies
    `0 ≤ (vA - vB) * (f vA - f vB)` for all `vA, vB : F`. -/
theorem m31_strict_mono_incremental_nonneg {f : F → F}
    (h_mono : ∀ v1 v2 : F, v1 < v2 → f v1 < f v2) (vA vB : F) :
    (0 : F) ≤ (vA - vB) * (f vA - f vB) := by
  cases OrderedField.lt_trichotomy vA vB with
  | inl hlt =>
    have hne : vA ≠ vB := fun h => OrderedField.lt_irrefl vB (h ▸ hlt)
    exact le_of_lt (m31_strict_mono_incremental_pos h_mono hne)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, sub_self, zero_mul]
      exact le_refl 0
    | inr hgt =>
      exact le_of_lt (m31_strict_mono_incremental_pos h_mono (ne_of_gt hgt))

/-- **Theorem 34.1a (`diode_incremental_strict_monotone_power`)**:
    From Module 8's `IsDriftDiffusionDiode i_D` ALONE (zero energy or small-signal calculus axioms),
    for ALL distinct operating voltages `vA ≠ vB` (arbitrary DC/AC bias regimes, forward or reverse),
    incremental chord power is strictly positive: `0 < (vA - vB) * (i_D vA - i_D vB)`. -/
theorem diode_incremental_strict_monotone_power {i_D : F → F}
    (hd : IsDriftDiffusionDiode i_D) {vA vB : F} (hne : vA ≠ vB) :
    (0 : F) < (vA - vB) * (i_D vA - i_D vB) :=
  m31_strict_mono_incremental_pos hd.strict_mono hne

/-- **Theorem 34.1b (`diode_incremental_nonneg_power`)**:
    From Module 8's `IsDriftDiffusionDiode i_D` ALONE, for ALL operating voltages `vA, vB : F`,
    `0 ≤ (vA - vB) * (i_D vA - i_D vB)` (unconditional incremental chord passivity). -/
theorem diode_incremental_nonneg_power {i_D : F → F}
    (hd : IsDriftDiffusionDiode i_D) (vA vB : F) :
    (0 : F) ≤ (vA - vB) * (i_D vA - i_D vB) :=
  m31_strict_mono_incremental_nonneg hd.strict_mono vA vB

private theorem m31_sub_lt_sub_right {a b : F} (hab : a < b) (c : F) : a - c < b - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_comm a (-c), add_comm b (-c)]
  exact OrderedField.add_lt_add_left hab (-c)

theorem m31_sub_lt_sub_left {a b : F} (hab : a < b) (c : F) : c - b < c - a := by
  apply lt_of_sub_pos
  rw [← sub_add_sub_cancel c b a, add_comm (c - b) (b - a), add_sub_cancel]
  exact sub_pos_of_lt hab

/-- **Theorem 34.1c (`diode_connected_mosfet_is_drift_diffusion`)**:
    Every diode-connected (`v_G = v_D`, grounded-source) surface-potential / EKV drift-sheet MOSFET
    `v ↦ F_ch(v) - F_ch(0)` with strictly monotone channel sheet integral `F_ch` satisfies
    `IsDriftDiffusionDiode` and therefore inherits strict incremental chord passivity. -/
theorem diode_connected_mosfet_is_drift_diffusion {F_ch : F → F}
    (h_mono : ∀ u1 u2 : F, u1 < u2 → F_ch u1 < F_ch u2) :
    IsDriftDiffusionDiode (fun v => F_ch v - F_ch 0) :=
  ⟨sub_self (F_ch 0), fun v1 v2 hlt => m31_sub_lt_sub_right (h_mono v1 v2 hlt) (F_ch 0)⟩

/-- **Theorem 34.1d (`mosfet_driven_gate_incremental_passivity`)**:
    For any drift-sheet MOSFET channel `I_DS(v_D) = F_ch(v_G - v_S) - F_ch(v_G - v_D)` driven by an
    arbitrary shared time-varying gate potential `v_G` at common source bias `v_S` (even though
    `I_DS(0) ≠ 0` when `v_S ≠ 0`), two trajectories at drain potentials `vD_A, vD_B` satisfy
    unconditional incremental chord passivity `0 ≤ (vD_A - vD_B) * (I_DS(vD_A) - I_DS(vD_B))`,
    and strict positivity whenever `vD_A ≠ vD_B`. -/
theorem mosfet_driven_gate_incremental_passivity {F_ch : F → F}
    (h_mono : ∀ u1 u2 : F, u1 < u2 → F_ch u1 < F_ch u2)
    (vG vS vD_A vD_B : F) :
    (0 : F) ≤
      (vD_A - vD_B) *
        ((F_ch (vG - vS) - F_ch (vG - vD_A)) - (F_ch (vG - vS) - F_ch (vG - vD_B))) ∧
    (vD_A ≠ vD_B →
      (0 : F) <
        (vD_A - vD_B) *
          ((F_ch (vG - vS) - F_ch (vG - vD_A)) - (F_ch (vG - vS) - F_ch (vG - vD_B)))) := by
  have h_ch_mono : ∀ x y : F, x < y →
      F_ch (vG - vS) - F_ch (vG - x) < F_ch (vG - vS) - F_ch (vG - y) :=
    fun x y hxy =>
      m31_sub_lt_sub_left (h_mono (vG - y) (vG - x) (m31_sub_lt_sub_left hxy vG)) (F_ch (vG - vS))
  exact ⟨m31_strict_mono_incremental_nonneg h_ch_mono vD_A vD_B,
         fun hne => m31_strict_mono_incremental_pos h_ch_mono hne⟩

/-- General incremental chord passivity predicate `(vA - vB) * (f vA - f vB) ≥ 0`, unifying:
    (1) Shockley / drift-diffusion diodes (`diode_incremental_nonneg_power`),
    (2) Open / diode-free RLC branches (`f = fun _ => 0`),
    (3) Diode-connected MOSFETs (`diode_connected_mosfet_is_drift_diffusion`), and
    (4) Externally-clocked common-source MOSFET pass-gates (`mosfet_driven_gate_incremental_passivity`). -/
def IsIncrementallyPassiveChannel (f : F → F) : Prop :=
  ∀ vA vB : F, (0 : F) ≤ (vA - vB) * (f vA - f vB)

theorem m31_open_channel_incrementally_passive :
    IsIncrementallyPassiveChannel (fun _ : F => (0 : F)) := by
  intro vA vB
  rw [sub_self, mul_zero]
  exact le_refl 0

private theorem m31_sub_sub_sub_comm (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a + (-b)) + ((-c) + d) := by
        rw [sub_eq_add_neg (a - b) (c - d), sub_eq_add_neg a b,
            sub_eq_add_neg c d, neg_add, neg_neg]
    _ = (a + (-c)) + ((-b) + d) := add_add_add_comm a (-b) (-c) d
    _ = (a - c) - (b - d) := by
        have hbd : (-b) + d = -(b - d) := by
          rw [sub_eq_add_neg b d, neg_add, neg_neg]
        rw [← sub_eq_add_neg a c, hbd, ← sub_eq_add_neg]

theorem m31_coboundary_sub {V E : Nat} (G : CircuitGraph V E)
    (phi_A phi_B : Fin V → F) (e : Fin E) :
    coboundary G phi_A e - coboundary G phi_B e =
      coboundary G (fun v => phi_A v - phi_B v) e :=
  m31_sub_sub_sub_comm (phi_A (G.src e)) (phi_A (G.dst e))
                       (phi_B (G.src e)) (phi_B (G.dst e))

private theorem m31_ite_sub (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a - b else (0 : F)) = (if p then a else 0) - (if p then b else 0) := by
  cases inst with
  | isFalse _ => exact (sub_zero 0).symm
  | isTrue _  => rfl

private theorem m31_divergence_sub {V E : Nat} (G : CircuitGraph V E)
    (i_A i_B : Fin E → F) (w : Fin V) :
    divergence G (fun e => i_A e - i_B e) w =
      divergence G i_A w - divergence G i_B w := by
  unfold divergence
  rw [← finSum_sub]
  apply finSum_congr
  intro e
  rw [m31_ite_sub (G.src e = w) (i_A e) (i_B e),
      m31_ite_sub (G.dst e = w) (i_A e) (i_B e)]
  exact m31_sub_sub_sub_comm _ _ _ _

/-- **Theorem 34.2 (`emergent_incremental_tellegen_identity`)**:
    Given ANY two branch states `(phi_A, i_A)` and `(phi_B, i_B)` on `G : CircuitGraph V E`
    sharing the same nodal divergence (`∀ w, divergence G i_A w = divergence G i_B w`),
    their voltage-difference coboundary and current-difference vector are identically orthogonal:
    `dot (fun e => coboundary G phi_A e - coboundary G phi_B e) (fun e => i_A e - i_B e) = 0`,
    derived purely from `discrete_green_gauss` with zero energy postulates. -/
theorem emergent_incremental_tellegen_identity {V E : Nat}
    (G : CircuitGraph V E) (phi_A phi_B : Fin V → F) (i_A i_B : Fin E → F)
    (h_div_eq : ∀ w : Fin V, divergence G i_A w = divergence G i_B w) :
    dot (fun e => coboundary G phi_A e - coboundary G phi_B e)
        (fun e => i_A e - i_B e) = 0 := by
  have h_cob :
      dot (fun e => coboundary G phi_A e - coboundary G phi_B e) (fun e => i_A e - i_B e) =
      dot (coboundary G (fun v => phi_A v - phi_B v)) (fun e => i_A e - i_B e) :=
    finSum_congr (fun e => congrArg (fun x => x * (i_A e - i_B e))
      (m31_coboundary_sub G phi_A phi_B e))
  rw [h_cob, discrete_green_gauss G (fun v => phi_A v - phi_B v) (fun e => i_A e - i_B e)]
  apply dot_zero_right
  intro w
  rw [m31_divergence_sub, h_div_eq w, sub_self]

/-- General multi-node, multi-branch Implicit-Midpoint step on `CircuitGraph V E` combining:
    - Linear shunt capacitances `C : Fin E → F` and shunt conductances `G_ohm : Fin E → F`,
    - Linear series inductances `L : Fin E → F` with winding resistances `R_L : Fin E → F`
      (reducing to Module 7's ideal parallel inductor branch when `R_L e = 0`),
    - Nonlinear drift-diffusion / Shockley diodes or monotone MOSFET channels `i_D : Fin E → (F → F)`,
    - Arbitrary time-varying external current forcing `iS_bar : Fin E → F`, and
    - Nodal current continuity `divergence G i_mid w = 0`. -/
structure ForcedNonlinearRLCDiodeStep {V E : Nat} (G : CircuitGraph V E) where
  dt      : F
  C       : Fin E → F
  L       : Fin E → F
  G_ohm   : Fin E → F
  R_L     : Fin E → F
  i_D     : Fin E → (F → F)
  iS_bar  : Fin E → F
  vC_0    : Fin E → F
  vC_1    : Fin E → F
  iL_0    : Fin E → F
  iL_1    : Fin E → F
  phi_mid : Fin V → F
  iC_mid  : Fin E → F
  iR_mid  : Fin E → F
  iD_mid  : Fin E → F
  iL_mid  : Fin E → F
  i_mid   : Fin E → F
  h_iL_mid      : ∀ e : Fin E, iL_mid e = (iL_1 e + iL_0 e) / 2
  h_pot_mid     : ∀ e : Fin E, coboundary G phi_mid e = (vC_1 e + vC_0 e) / 2
  h_channel_sum : ∀ e : Fin E, i_mid e = (((iC_mid e + iR_mid e) + iD_mid e) + iL_mid e) - iS_bar e
  h_continuity  : ∀ w : Fin V, divergence G i_mid w = 0
  h_cap_step    : ∀ e : Fin E, C e * (vC_1 e - vC_0 e) = dt * iC_mid e
  h_ind_step    : ∀ e : Fin E, L e * (iL_1 e - iL_0 e) = dt * (coboundary G phi_mid e - R_L e * iL_mid e)
  h_ohm_mid     : ∀ e : Fin E, iR_mid e = G_ohm e * coboundary G phi_mid e
  h_diode_mid   : ∀ e : Fin E, iD_mid e = i_D e (coboundary G phi_mid e)

/-- Two-trajectory incremental $L^2$ reactive energy distance:
    `E_diff = ∑_e [ (C e * (vC_A e - vC_B e)²) / 2 + (L e * (iL_A e - iL_B e)²) / 2 ]`. -/
def incrementalStoredEnergy {E : Nat} (C L vC_A vC_B iL_A iL_B : Fin E → F) : F :=
  finSum E (fun e =>
    (C e * sq (vC_A e - vC_B e)) / 2 + (L e * sq (iL_A e - iL_B e)) / 2)

/-- Incremental ohmic Joule dissipation (`Q_ohm_diff`) across shunt conductances `G_ohm`
    and series inductor winding resistances `R_L` between trajectories `S_A` and `S_B`. -/
def incrementalStepOhmDiss {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G) : F :=
  S_A.dt * finSum E (fun e =>
    S_A.G_ohm e * sq (coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) +
    S_A.R_L e * sq (S_A.iL_mid e - S_B.iL_mid e))

/-- Incremental nonlinear chord dissipation (`Q_diode_diff`) across `i_D` channels
    between trajectories `S_A` and `S_B`. -/
def incrementalStepDiodeDiss {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G) : F :=
  S_A.dt * finSum E (fun e =>
    (coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) *
      (S_A.i_D e (coboundary G S_A.phi_mid e) - S_A.i_D e (coboundary G S_B.phi_mid e)))

private theorem m31_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m31_sub_right_cancel_diff (x y s : F) : (x - s) - (y - s) = x - y := by
  rw [sub_eq_add_neg (x - s) (y - s), neg_sub, sub_add_sub_cancel]

theorem m31_five_term_rearrange (a b c d e : F) :
    ((a + b) + (c + d)) + e = ((a + c) + e) + (b + d) := by
  rw [add_add_add_comm a b c d,
      add_assoc (a + c) (b + d) e,
      add_comm (b + d) e,
      ← add_assoc (a + c) e (b + d)]

/-- **Theorem 34.3 (`emergent_two_trajectory_incremental_balance`)**:
    For ANY two trajectories `S_A` and `S_B` sharing the same network parameters
    `(C, L, G_ohm, R_L, i_D, dt)` and driven by the **EXACT SAME arbitrary external source**
    `S_A.iS_bar = S_B.iS_bar`, external source work cancels **identically** (`0` remainder!)
    and the exact incremental energy balance emerges:
    `(E_diff_1 - E_diff_0) + Q_ohm_diff + Q_diode_diff = 0`. -/
theorem emergent_two_trajectory_incremental_balance {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt  : S_A.dt = S_B.dt)
    (h_C   : S_A.C = S_B.C)
    (h_L   : S_A.L = S_B.L)
    (h_G   : S_A.G_ohm = S_B.G_ohm)
    (h_RL  : S_A.R_L = S_B.R_L)
    (h_iD  : S_A.i_D = S_B.i_D)
    (h_src : S_A.iS_bar = S_B.iS_bar) :
    (incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 -
     incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0) +
    incrementalStepOhmDiss S_A S_B +
    incrementalStepDiodeDiss S_A S_B = 0 := by
  have h_orth :
      S_A.dt * dot (fun e => coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e)
                   (fun e => S_A.i_mid e - S_B.i_mid e) = 0 := by
    rw [emergent_incremental_tellegen_identity G S_A.phi_mid S_B.phi_mid S_A.i_mid S_B.i_mid
          (fun w => (S_A.h_continuity w).trans (S_B.h_continuity w).symm),
        mul_zero]
  have h_edge : ∀ e : Fin E,
      ((((S_A.C e * sq (S_A.vC_1 e - S_B.vC_1 e)) / 2 +
         (S_A.L e * sq (S_A.iL_1 e - S_B.iL_1 e)) / 2) -
        ((S_A.C e * sq (S_A.vC_0 e - S_B.vC_0 e)) / 2 +
         (S_A.L e * sq (S_A.iL_0 e - S_B.iL_0 e)) / 2)) +
       S_A.dt * (S_A.G_ohm e * sq (coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) +
                 S_A.R_L e * sq (S_A.iL_mid e - S_B.iL_mid e))) +
      S_A.dt * ((coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) *
                (S_A.i_D e (coboundary G S_A.phi_mid e) -
                 S_A.i_D e (coboundary G S_B.phi_mid e))) =
      S_A.dt * ((coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) *
                (S_A.i_mid e - S_B.i_mid e)) := by
    intro e
    let dv_mid := coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e
    let dvC_1 := S_A.vC_1 e - S_B.vC_1 e
    let dvC_0 := S_A.vC_0 e - S_B.vC_0 e
    let diL_1 := S_A.iL_1 e - S_B.iL_1 e
    let diL_0 := S_A.iL_0 e - S_B.iL_0 e
    let diC_mid := S_A.iC_mid e - S_B.iC_mid e
    let diR_mid := S_A.iR_mid e - S_B.iR_mid e
    let diD_mid := S_A.iD_mid e - S_B.iD_mid e
    let diL_mid := S_A.iL_mid e - S_B.iL_mid e
    have h_pot_avg : (dvC_1 + dvC_0) / 2 = dv_mid := by
      show ((S_A.vC_1 e - S_B.vC_1 e) + (S_A.vC_0 e - S_B.vC_0 e)) / 2 =
           coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e
      rw [sub_add_sub_comm, m31_sub_div, ← S_A.h_pot_mid e, ← S_B.h_pot_mid e]
    have h_iL_avg : (diL_1 + diL_0) / 2 = diL_mid := by
      show ((S_A.iL_1 e - S_B.iL_1 e) + (S_A.iL_0 e - S_B.iL_0 e)) / 2 =
           S_A.iL_mid e - S_B.iL_mid e
      rw [sub_add_sub_comm, m31_sub_div, ← S_A.h_iL_mid e, ← S_B.h_iL_mid e]
    have h_cap_diff :
        (S_A.C e * sq dvC_1) / 2 - (S_A.C e * sq dvC_0) / 2 = S_A.dt * (dv_mid * diC_mid) := by
      have h_step : S_A.C e * (dvC_1 - dvC_0) = S_A.dt * diC_mid := by
        show S_A.C e * ((S_A.vC_1 e - S_B.vC_1 e) - (S_A.vC_0 e - S_B.vC_0 e)) =
             S_A.dt * (S_A.iC_mid e - S_B.iC_mid e)
        rw [m31_sub_sub_sub_comm, mul_sub]
        have hB_cap : S_A.C e * (S_B.vC_1 e - S_B.vC_0 e) = S_A.dt * S_B.iC_mid e := by
          rw [h_C, h_dt]
          exact S_B.h_cap_step e
        rw [S_A.h_cap_step e, hB_cap, ← mul_sub]
      rw [midpoint_quadratic_diff (S_A.C e) dvC_1 dvC_0, h_step, h_pot_avg,
          mul_assoc S_A.dt diC_mid dv_mid, mul_comm diC_mid dv_mid]
    have h_ind_plus_rl :
        ((S_A.L e * sq diL_1) / 2 - (S_A.L e * sq diL_0) / 2) +
          S_A.dt * (S_A.R_L e * sq diL_mid) =
        S_A.dt * (dv_mid * diL_mid) := by
      have h_step : S_A.L e * (diL_1 - diL_0) = S_A.dt * (dv_mid - S_A.R_L e * diL_mid) := by
        show S_A.L e * ((S_A.iL_1 e - S_B.iL_1 e) - (S_A.iL_0 e - S_B.iL_0 e)) =
             S_A.dt * ((coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) -
                       S_A.R_L e * (S_A.iL_mid e - S_B.iL_mid e))
        rw [m31_sub_sub_sub_comm, mul_sub]
        have hB_ind :
            S_A.L e * (S_B.iL_1 e - S_B.iL_0 e) =
              S_A.dt * (coboundary G S_B.phi_mid e - S_A.R_L e * S_B.iL_mid e) := by
          rw [h_L, h_dt, h_RL]
          exact S_B.h_ind_step e
        rw [S_A.h_ind_step e, hB_ind, ← mul_sub S_A.dt,
            m31_sub_sub_sub_comm, ← mul_sub (S_A.R_L e)]
      rw [midpoint_quadratic_diff (S_A.L e) diL_1 diL_0, h_step, h_iL_avg,
          mul_assoc S_A.dt (dv_mid - S_A.R_L e * diL_mid) diL_mid,
          sub_mul, mul_assoc (S_A.R_L e) diL_mid diL_mid]
      have hsq : diL_mid * diL_mid = sq diL_mid := rfl
      rw [hsq, mul_sub S_A.dt (dv_mid * diL_mid) (S_A.R_L e * sq diL_mid), sub_add_cancel]
    have h_ohm_diff :
        S_A.dt * (S_A.G_ohm e * sq dv_mid) = S_A.dt * (dv_mid * diR_mid) := by
      have hR : dv_mid * diR_mid = S_A.G_ohm e * sq dv_mid := by
        show dv_mid * (S_A.iR_mid e - S_B.iR_mid e) = S_A.G_ohm e * (dv_mid * dv_mid)
        have hB_ohm : S_B.iR_mid e = S_A.G_ohm e * coboundary G S_B.phi_mid e := by
          rw [h_G]
          exact S_B.h_ohm_mid e
        rw [S_A.h_ohm_mid e, hB_ohm, ← mul_sub (S_A.G_ohm e),
            ← mul_assoc dv_mid (S_A.G_ohm e) dv_mid,
            mul_comm dv_mid (S_A.G_ohm e),
            mul_assoc (S_A.G_ohm e) dv_mid dv_mid]
      rw [hR]
    have h_diode_diff :
        S_A.dt * (dv_mid * (S_A.i_D e (coboundary G S_A.phi_mid e) -
                            S_A.i_D e (coboundary G S_B.phi_mid e))) =
        S_A.dt * (dv_mid * diD_mid) := by
      have hB_d : S_B.iD_mid e = S_A.i_D e (coboundary G S_B.phi_mid e) := by
        rw [h_iD]
        exact S_B.h_diode_mid e
      show _ = S_A.dt * (dv_mid * (S_A.iD_mid e - S_B.iD_mid e))
      rw [S_A.h_diode_mid e, hB_d]
    have h_ch_diff :
        S_A.i_mid e - S_B.i_mid e = ((diC_mid + diR_mid) + diD_mid) + diL_mid := by
      have hB_ch :
          S_B.i_mid e =
            (((S_B.iC_mid e + S_B.iR_mid e) + S_B.iD_mid e) + S_B.iL_mid e) - S_A.iS_bar e := by
        rw [h_src]
        exact S_B.h_channel_sum e
      rw [S_A.h_channel_sum e, hB_ch, m31_sub_right_cancel_diff,
          ← sub_add_sub_comm _ _ (S_A.iL_mid e) (S_B.iL_mid e),
          ← sub_add_sub_comm _ _ (S_A.iD_mid e) (S_B.iD_mid e),
          ← sub_add_sub_comm (S_A.iC_mid e) (S_B.iC_mid e) (S_A.iR_mid e) (S_B.iR_mid e)]
    have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
      fun a b c d => (sub_add_sub_comm a c b d).symm
    rw [h_sub_pair,
        mul_add S_A.dt (S_A.G_ohm e * sq dv_mid) (S_A.R_L e * sq diL_mid),
        m31_five_term_rearrange,
        h_cap_diff, h_ohm_diff, h_diode_diff, h_ind_plus_rl,
        h_ch_diff,
        mul_add dv_mid ((diC_mid + diR_mid) + diD_mid) diL_mid,
        mul_add dv_mid (diC_mid + diR_mid) diD_mid,
        mul_add dv_mid diC_mid diR_mid,
        mul_add S_A.dt _ (dv_mid * diL_mid),
        mul_add S_A.dt _ (dv_mid * diD_mid),
        mul_add S_A.dt (dv_mid * diC_mid) (dv_mid * diR_mid)]
  rw [← h_orth]
  unfold incrementalStoredEnergy incrementalStepOhmDiss incrementalStepDiodeDiss dot
  rw [← finSum_sub,
      mul_finSum E S_A.dt,
      mul_finSum E S_A.dt,
      mul_finSum E S_A.dt,
      ← finSum_add,
      ← finSum_add]
  exact finSum_congr h_edge

/-- **Theorem 34.4a (`emergent_two_trajectory_l2_contraction`)**:
    **Unconditional Two-Trajectory $L^2$ Contraction (No-Chaos / Incremental Passivity)**:
    For ANY two trajectories `S_A` and `S_B` sharing `(C, L, G_ohm, R_L, i_D, dt)` and driven by
    the **EXACT SAME arbitrary external waveform** `S_A.iS_bar = S_B.iS_bar`, whenever `0 ≤ dt`,
    `0 ≤ G_ohm e`, `0 ≤ R_L e`, and each nonlinear channel `i_D e` is incrementally passive
    (e.g. `IsDriftDiffusionDiode`, open RLC branch, diode-connected MOSFET, or driven-gate MOSFET),
    the $L^2$ reactive distance contracts unconditionally: `E_diff_1 ≤ E_diff_0`! -/
theorem emergent_two_trajectory_l2_contraction {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt  : S_A.dt = S_B.dt)
    (h_C   : S_A.C = S_B.C)
    (h_L   : S_A.L = S_B.L)
    (h_G   : S_A.G_ohm = S_B.G_ohm)
    (h_RL  : S_A.R_L = S_B.R_L)
    (h_iD  : S_A.i_D = S_B.i_D)
    (h_src : S_A.iS_bar = S_B.iS_bar)
    (hdt   : (0 : F) ≤ S_A.dt)
    (hG    : ∀ e : Fin E, (0 : F) ≤ S_A.G_ohm e)
    (hRL   : ∀ e : Fin E, (0 : F) ≤ S_A.R_L e)
    (hD    : ∀ e : Fin E, IsIncrementallyPassiveChannel (S_A.i_D e)) :
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 ≤
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 := by
  have h_bal :=
    emergent_two_trajectory_incremental_balance S_A S_B h_dt h_C h_L h_G h_RL h_iD h_src
  rw [add_assoc] at h_bal
  have h_diff_eq :
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 -
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 =
        incrementalStepOhmDiss S_A S_B + incrementalStepDiodeDiss S_A S_B := by
    rw [← neg_sub (incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1)]
    exact (eq_neg_of_add_eq_zero h_bal).symm
  have h_ohm_nn : (0 : F) ≤ incrementalStepOhmDiss S_A S_B :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e =>
      add_nonneg (mul_nonneg (hG e) (sq_nonneg _))
                 (mul_nonneg (hRL e) (sq_nonneg _))))
  have h_diode_nn : (0 : F) ≤ incrementalStepDiodeDiss S_A S_B :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => hD e _ _))
  apply hyst_sub_nonneg_iff.mp
  rw [h_diff_eq]
  exact add_nonneg h_ohm_nn h_diode_nn

/-- Direct specialization of `emergent_two_trajectory_l2_contraction` when every branch carries
    a `IsDriftDiffusionDiode` (matching Module 10's `hD : ∀ e, IsDriftDiffusionDiode (S.i_D e)`). -/
theorem emergent_two_trajectory_diode_network_contraction {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt  : S_A.dt = S_B.dt)
    (h_C   : S_A.C = S_B.C)
    (h_L   : S_A.L = S_B.L)
    (h_G   : S_A.G_ohm = S_B.G_ohm)
    (h_RL  : S_A.R_L = S_B.R_L)
    (h_iD  : S_A.i_D = S_B.i_D)
    (h_src : S_A.iS_bar = S_B.iS_bar)
    (hdt   : (0 : F) ≤ S_A.dt)
    (hG    : ∀ e : Fin E, (0 : F) ≤ S_A.G_ohm e)
    (hRL   : ∀ e : Fin E, (0 : F) ≤ S_A.R_L e)
    (hD    : ∀ e : Fin E, IsDriftDiffusionDiode (S_A.i_D e)) :
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 ≤
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 :=
  emergent_two_trajectory_l2_contraction S_A S_B h_dt h_C h_L h_G h_RL h_iD h_src
    hdt hG hRL (fun e => diode_incremental_nonneg_power (hD e))

/-- **Theorem 34.4b (`emergent_two_trajectory_strict_l2_contraction`)**:
    **Strict Two-Trajectory $L^2$ Contraction**:
    Whenever `0 < dt` and at least one active diode or resistor branch `e0 : Fin E` experiences
    a non-zero midpoint voltage difference `coboundary G S_A.phi_mid e0 ≠ coboundary G S_B.phi_mid e0`
    (i.e. `dv_mid e0 ≠ 0`), the $L^2$ reactive distance contracts STRICTLY (`E_diff_1 < E_diff_0`),
    forcing asymptotic synchronization of forced trajectories! -/
theorem emergent_two_trajectory_strict_l2_contraction {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt      : S_A.dt = S_B.dt)
    (h_C       : S_A.C = S_B.C)
    (h_L       : S_A.L = S_B.L)
    (h_G       : S_A.G_ohm = S_B.G_ohm)
    (h_RL      : S_A.R_L = S_B.R_L)
    (h_iD      : S_A.i_D = S_B.i_D)
    (h_src     : S_A.iS_bar = S_B.iS_bar)
    (hdt_pos   : (0 : F) < S_A.dt)
    (hG        : ∀ e : Fin E, (0 : F) ≤ S_A.G_ohm e)
    (hRL       : ∀ e : Fin E, (0 : F) ≤ S_A.R_L e)
    (hD        : ∀ e : Fin E, IsIncrementallyPassiveChannel (S_A.i_D e))
    (e0        : Fin E)
    (hdv_ne    : coboundary G S_A.phi_mid e0 - coboundary G S_B.phi_mid e0 ≠ 0)
    (h_active  : IsDriftDiffusionDiode (S_A.i_D e0) ∨ (0 : F) < S_A.G_ohm e0) :
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 <
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 := by
  have h_bal :=
    emergent_two_trajectory_incremental_balance S_A S_B h_dt h_C h_L h_G h_RL h_iD h_src
  rw [add_assoc] at h_bal
  have h_diff_eq :
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 -
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 =
        incrementalStepOhmDiss S_A S_B + incrementalStepDiodeDiss S_A S_B := by
    rw [← neg_sub (incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1)]
    exact (eq_neg_of_add_eq_zero h_bal).symm
  have hdt : (0 : F) ≤ S_A.dt := le_of_lt hdt_pos
  have h_ohm_term_nn : ∀ e : Fin E,
      (0 : F) ≤ S_A.G_ohm e * sq (coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) +
                S_A.R_L e * sq (S_A.iL_mid e - S_B.iL_mid e) :=
    fun e => add_nonneg (mul_nonneg (hG e) (sq_nonneg _)) (mul_nonneg (hRL e) (sq_nonneg _))
  have h_diode_term_nn : ∀ e : Fin E,
      (0 : F) ≤ (coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) *
                (S_A.i_D e (coboundary G S_A.phi_mid e) -
                 S_A.i_D e (coboundary G S_B.phi_mid e)) :=
    fun e => hD e _ _
  apply lt_of_sub_pos
  rw [h_diff_eq]
  cases h_active with
  | inl hd_e0 =>
    have h_ohm_nn : (0 : F) ≤ incrementalStepOhmDiss S_A S_B :=
      mul_nonneg hdt (finSum_nonneg E _ h_ohm_term_nn)
    have h_v_ne : coboundary G S_A.phi_mid e0 ≠ coboundary G S_B.phi_mid e0 :=
      fun heq => hdv_ne (sub_eq_zero_iff.mpr heq)
    have h_d0_pos :
        (0 : F) < (coboundary G S_A.phi_mid e0 - coboundary G S_B.phi_mid e0) *
                  (S_A.i_D e0 (coboundary G S_A.phi_mid e0) -
                   S_A.i_D e0 (coboundary G S_B.phi_mid e0)) :=
      diode_incremental_strict_monotone_power hd_e0 h_v_ne
    have h_diode_pos : (0 : F) < incrementalStepDiodeDiss S_A S_B :=
      OrderedField.mul_pos hdt_pos (finSum_pos_of_pos_at E _ h_diode_term_nn e0 h_d0_pos)
    exact add_pos_of_nonneg_of_pos h_ohm_nn h_diode_pos
  | inr hG_e0 =>
    have h_diode_nn : (0 : F) ≤ incrementalStepDiodeDiss S_A S_B :=
      mul_nonneg hdt (finSum_nonneg E _ h_diode_term_nn)
    have h_o0_pos :
        (0 : F) < S_A.G_ohm e0 * sq (coboundary G S_A.phi_mid e0 - coboundary G S_B.phi_mid e0) +
                  S_A.R_L e0 * sq (S_A.iL_mid e0 - S_B.iL_mid e0) :=
      add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos hG_e0 (sq_pos_of_ne_zero hdv_ne))
        (mul_nonneg (hRL e0) (sq_nonneg _))
    have h_ohm_pos : (0 : F) < incrementalStepOhmDiss S_A S_B :=
      OrderedField.mul_pos hdt_pos (finSum_pos_of_pos_at E _ h_ohm_term_nn e0 h_o0_pos)
    exact add_pos_of_pos_of_nonneg h_ohm_pos h_diode_nn

private theorem m31_cumTrajectorySum_zero :
    ∀ (K : Nat), cumTrajectorySum (fun _ => (0 : F)) K = 0
  | 0 => rfl
  | k + 1 => by
    show cumTrajectorySum (fun _ => (0 : F)) k + 0 = 0
    rw [m31_cumTrajectorySum_zero k, add_zero]

private theorem m31_cumTrajectorySum_nonneg (Q : Nat → F) (hQ : ∀ k : Nat, (0 : F) ≤ Q k) :
    ∀ (K : Nat), (0 : F) ≤ cumTrajectorySum Q K
  | 0 => le_refl 0
  | k + 1 => add_nonneg (m31_cumTrajectorySum_nonneg Q hQ k) (hQ k)

/-- **Theorem 34.4c (`emergent_multi_step_trajectory_l2_contraction`)**:
    Telescoping multi-step induction over `K : Nat` variable-`dt_k` steps proves that for ANY two
    forced trajectories driven by the same arbitrary `K`-step waveform (`(E_diff (k+1) - E_diff k) + Q_diff k = 0`
    with `0 ≤ Q_diff k`), cumulative incremental dissipation equals `E_diff 0 - E_diff K` identically
    and `E_diff K ≤ E_diff 0` holds across ALL horizons `K : Nat` (global absence of sensitivity to initial conditions). -/
theorem emergent_multi_step_trajectory_l2_contraction
    (K : Nat) (E_diff Q_diff : Nat → F)
    (h_step : ∀ k : Nat, (E_diff (k + 1) - E_diff k) + Q_diff k = 0)
    (h_diss_nn : ∀ k : Nat, (0 : F) ≤ Q_diff k) :
    (E_diff K - E_diff 0) + cumTrajectorySum Q_diff K = 0 ∧
    E_diff K ≤ E_diff 0 := by
  have h_cons : (E_diff K - E_diff 0) + cumTrajectorySum Q_diff K = 0 := by
    rw [simulator_trajectory_conservation K E_diff Q_diff (fun _ => (0 : F)) h_step,
        m31_cumTrajectorySum_zero K]
  have h_le : E_diff K ≤ E_diff 0 := by
    apply hyst_sub_nonneg_iff.mp
    rw [← neg_sub (E_diff K) (E_diff 0), ← eq_neg_of_add_eq_zero h_cons]
    exact m31_cumTrajectorySum_nonneg Q_diff h_diss_nn K
  exact ⟨h_cons, h_le⟩

private theorem m31_add_eq_zero_of_nonneg {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hlt =>
    have hpos : (0 : F) < a + b := add_pos_of_pos_of_nonneg hlt hb
    rw [hab] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr heq =>
    have ha0 : a = 0 := heq.symm
    rw [ha0, zero_add] at hab
    exact ⟨ha0, hab⟩

/-- **Helper (`m31_finSum_eq_zero_of_nonneg`)**:
    Constructive zero-sum collapse over `OrderedField F`: if `∀ k, 0 ≤ f k` and `finSum n f = 0`,
    then every summand vanishes identically (`∀ k, f k = 0`). -/
private theorem m31_finSum_eq_zero_of_nonneg :
    ∀ (n : Nat) (f : Fin n → F),
      (∀ k : Fin n, (0 : F) ≤ f k) → finSum n f = 0 → ∀ k : Fin n, f k = 0
  | 0, _, _, _, k => False.elim (by cases k.isLt)
  | n + 1, f, hf, hsum, k => by
    have h_head_nn : (0 : F) ≤ finSum n (fun i => f (castSuccFin i)) :=
      finSum_nonneg n _ (fun i => hf (castSuccFin i))
    have h_split := m31_add_eq_zero_of_nonneg h_head_nn (hf (lastFin n)) hsum
    cases lt_or_eq_of_lt_succ k.isLt with
    | inl hlt =>
      let w : Fin n := ⟨k.val, hlt⟩
      have hk : k = castSuccFin w := fin_eq_of_val_eq rfl
      rw [hk]
      exact m31_finSum_eq_zero_of_nonneg n (fun i => f (castSuccFin i))
        (fun i => hf (castSuccFin i)) h_split.1 w
    | inr heq =>
      have hk : k = lastFin n := fin_eq_of_val_eq heq
      rw [hk]
      exact h_split.2

theorem m31_half_weighted_sq_nonneg {M : F} (hM : (0 : F) < M) (x : F) :
    (0 : F) ≤ (M * sq x) / 2 := by
  rw [div_eq_mul_inv]
  exact mul_nonneg (mul_nonneg (le_of_lt hM) (sq_nonneg x)) (le_of_lt (inv_pos two_pos))

theorem m31_eq_of_half_weighted_sq_eq_zero {M a b : F}
    (hM : (0 : F) < M) (h0 : (M * sq (a - b)) / 2 = 0) :
    a = b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt =>
    have hne : a - b ≠ 0 := fun hz => OrderedField.lt_irrefl b ((sub_eq_zero_iff.mp hz) ▸ hlt)
    have hpos : (0 : F) < (M * sq (a - b)) / 2 :=
      div_pos (OrderedField.mul_pos hM (sq_pos_of_ne_zero hne)) two_pos
    rw [h0] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hne : a - b ≠ 0 := ne_of_gt (sub_pos_of_lt hgt)
      have hpos : (0 : F) < (M * sq (a - b)) / 2 :=
        div_pos (OrderedField.mul_pos hM (sq_pos_of_ne_zero hne)) two_pos
      rw [h0] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)

/-- **Theorem 34.5a (`emergent_multi_node_implicit_step_uniqueness`)**:
    **Global Uniqueness of the Multi-Node Nonlinear Implicit-Midpoint MNA Step**:
    As an immediate corollary of `emergent_two_trajectory_l2_contraction`, if `S_A` and `S_B`
    start from the **same initial state** (`∀ e, S_A.vC_0 e = S_B.vC_0 e ∧ S_A.iL_0 e = S_B.iL_0 e`)
    under the **same external source** (`S_A.iS_bar = S_B.iS_bar`) with `0 < C e`, `0 < L e`,
    `0 ≤ G_ohm e`, `0 ≤ R_L e`, and `0 ≤ dt`, then `E_diff_1 = 0` AND every post-step capacitor
    voltage and inductor current is uniquely determined across the entire arbitrary graph `G`:
    `∀ e : Fin E, S_A.vC_1 e = S_B.vC_1 e ∧ S_A.iL_1 e = S_B.iL_1 e`! -/
theorem emergent_multi_node_implicit_step_uniqueness {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt    : S_A.dt = S_B.dt)
    (h_C     : S_A.C = S_B.C)
    (h_L     : S_A.L = S_B.L)
    (h_G     : S_A.G_ohm = S_B.G_ohm)
    (h_RL    : S_A.R_L = S_B.R_L)
    (h_iD    : S_A.i_D = S_B.i_D)
    (h_src   : S_A.iS_bar = S_B.iS_bar)
    (hdt     : (0 : F) ≤ S_A.dt)
    (hCL_pos : ∀ e : Fin E, (0 : F) < S_A.C e ∧ (0 : F) < S_A.L e)
    (hG      : ∀ e : Fin E, (0 : F) ≤ S_A.G_ohm e)
    (hRL     : ∀ e : Fin E, (0 : F) ≤ S_A.R_L e)
    (hD      : ∀ e : Fin E, IsIncrementallyPassiveChannel (S_A.i_D e))
    (h_init  : ∀ e : Fin E, S_A.vC_0 e = S_B.vC_0 e ∧ S_A.iL_0 e = S_B.iL_0 e) :
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 = 0 ∧
    (∀ e : Fin E, S_A.vC_1 e = S_B.vC_1 e ∧ S_A.iL_1 e = S_B.iL_1 e) := by
  have h_e0 : incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 = 0 := by
    unfold incrementalStoredEnergy
    calc finSum E (fun e =>
            (S_A.C e * sq (S_A.vC_0 e - S_B.vC_0 e)) / 2 +
            (S_A.L e * sq (S_A.iL_0 e - S_B.iL_0 e)) / 2)
      _ = finSum E (fun _ => (0 : F)) := by
          apply finSum_congr
          intro e
          unfold sq
          rw [(h_init e).1, (h_init e).2, sub_self, sub_self,
              mul_zero, mul_zero, mul_zero, div_eq_mul_inv, zero_mul, add_zero]
      _ = 0 := finSum_zero E
  have h_le :
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 ≤ 0 := by
    rw [← h_e0]
    exact emergent_two_trajectory_l2_contraction S_A S_B h_dt h_C h_L h_G h_RL h_iD h_src
      hdt hG hRL hD
  have h_term_nn : ∀ e : Fin E,
      (0 : F) ≤ (S_A.C e * sq (S_A.vC_1 e - S_B.vC_1 e)) / 2 +
                (S_A.L e * sq (S_A.iL_1 e - S_B.iL_1 e)) / 2 :=
    fun e => add_nonneg
      (m31_half_weighted_sq_nonneg (hCL_pos e).1 _)
      (m31_half_weighted_sq_nonneg (hCL_pos e).2 _)
  have h_ge :
      (0 : F) ≤ incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 :=
    finSum_nonneg E _ h_term_nn
  have h_e1_zero :
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 = 0 :=
    hyst_le_antisymm h_le h_ge
  refine ⟨h_e1_zero, ?_⟩
  intro e
  have h_edge_zero :=
    m31_finSum_eq_zero_of_nonneg E _ h_term_nn h_e1_zero e
  have h_pair_zero :=
    m31_add_eq_zero_of_nonneg
      (m31_half_weighted_sq_nonneg (hCL_pos e).1 _)
      (m31_half_weighted_sq_nonneg (hCL_pos e).2 _)
      h_edge_zero
  exact ⟨m31_eq_of_half_weighted_sq_eq_zero (hCL_pos e).1 h_pair_zero.1,
         m31_eq_of_half_weighted_sq_eq_zero (hCL_pos e).2 h_pair_zero.2⟩

/-- **Theorem 34.5b (`emergent_multi_node_implicit_branch_observables_unique`)**:
    When `0 < dt`, global uniqueness of the post-step reactive state `(vC_1, iL_1)` further forces
    uniqueness of EVERY midpoint branch potential drop `coboundary G phi_mid e` and EVERY midpoint
    branch current (`iC_mid`, `iR_mid`, `iD_mid`, `iL_mid`, and total `i_mid`) across the entire
    nonlinear network `G`. -/
theorem emergent_multi_node_implicit_branch_observables_unique {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt    : S_A.dt = S_B.dt)
    (h_C     : S_A.C = S_B.C)
    (h_L     : S_A.L = S_B.L)
    (h_G     : S_A.G_ohm = S_B.G_ohm)
    (h_RL    : S_A.R_L = S_B.R_L)
    (h_iD    : S_A.i_D = S_B.i_D)
    (h_src   : S_A.iS_bar = S_B.iS_bar)
    (hdt_pos : (0 : F) < S_A.dt)
    (hCL_pos : ∀ e : Fin E, (0 : F) < S_A.C e ∧ (0 : F) < S_A.L e)
    (hG      : ∀ e : Fin E, (0 : F) ≤ S_A.G_ohm e)
    (hRL     : ∀ e : Fin E, (0 : F) ≤ S_A.R_L e)
    (hD      : ∀ e : Fin E, IsIncrementallyPassiveChannel (S_A.i_D e))
    (h_init  : ∀ e : Fin E, S_A.vC_0 e = S_B.vC_0 e ∧ S_A.iL_0 e = S_B.iL_0 e) :
    ∀ e : Fin E,
      coboundary G S_A.phi_mid e = coboundary G S_B.phi_mid e ∧
      S_A.iC_mid e = S_B.iC_mid e ∧
      S_A.iR_mid e = S_B.iR_mid e ∧
      S_A.iD_mid e = S_B.iD_mid e ∧
      S_A.iL_mid e = S_B.iL_mid e ∧
      S_A.i_mid e = S_B.i_mid e := by
  have h_uniq :=
    (emergent_multi_node_implicit_step_uniqueness S_A S_B h_dt h_C h_L h_G h_RL h_iD h_src
      (le_of_lt hdt_pos) hCL_pos hG hRL hD h_init).2
  intro e
  have hv1 : S_A.vC_1 e = S_B.vC_1 e := (h_uniq e).1
  have hi1 : S_A.iL_1 e = S_B.iL_1 e := (h_uniq e).2
  have hv0 : S_A.vC_0 e = S_B.vC_0 e := (h_init e).1
  have hi0 : S_A.iL_0 e = S_B.iL_0 e := (h_init e).2
  have h_cob : coboundary G S_A.phi_mid e = coboundary G S_B.phi_mid e := by
    rw [S_A.h_pot_mid e, S_B.h_pot_mid e, hv1, hv0]
  have h_iL : S_A.iL_mid e = S_B.iL_mid e := by
    rw [S_A.h_iL_mid e, S_B.h_iL_mid e, hi1, hi0]
  have h_iR : S_A.iR_mid e = S_B.iR_mid e := by
    rw [S_A.h_ohm_mid e, S_B.h_ohm_mid e, ← h_G, h_cob]
  have h_iD_eq : S_A.iD_mid e = S_B.iD_mid e := by
    rw [S_A.h_diode_mid e, S_B.h_diode_mid e, ← h_iD, h_cob]
  have h_iC : S_A.iC_mid e = S_B.iC_mid e := by
    apply eq_of_mul_right_cancel (ne_of_gt hdt_pos)
    have h1 : S_A.iC_mid e * S_A.dt = S_A.C e * (S_A.vC_1 e - S_A.vC_0 e) := by
      rw [mul_comm, ← S_A.h_cap_step e]
    have h2 : S_B.iC_mid e * S_A.dt = S_A.C e * (S_A.vC_1 e - S_A.vC_0 e) := by
      rw [mul_comm, h_dt, ← S_B.h_cap_step e, ← h_C, hv1, hv0]
    exact h1.trans h2.symm
  have h_i : S_A.i_mid e = S_B.i_mid e := by
    rw [S_A.h_channel_sum e, S_B.h_channel_sum e, h_iC, h_iR, h_iD_eq, h_iL, h_src]
  exact ⟨h_cob, h_iC, h_iR, h_iD_eq, h_iL, h_i⟩

end IncrementalContractionAndUniquenessModule

/-! ## Module 35: Emergent Riemann Travelling-Wave Poynting Splitting, Fresnel Wave-Junction Scattering Power Unitarity, Quarter-Wave / Matched Reflection Annihilation, & Cavity Electromagnetic Radiation Pressure -/

section TravellingWaveScatteringAndRadiationPressureModule

variable {F : Type u} [OrderedField F]

/-- Forward (`+x`) Riemann electromagnetic travelling-wave invariant for surge impedance `Z0`:
    `a = v + Z0 * i`. -/
def waveFwd (Z0 v i : F) : F :=
  v + Z0 * i

/-- Backward (`-x`) Riemann electromagnetic travelling-wave invariant for surge impedance `Z0`:
    `b = v - Z0 * i`. -/
def waveBwd (Z0 v i : F) : F :=
  v - Z0 * i

private theorem m32_two_mul (a : F) : (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m32_two_mul_two : (2 : F) * 2 = 4 := by
  show (2 : F) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, mul_one]
  rfl

private theorem m32_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m32_add_div (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← add_mul, ← div_eq_mul_inv]

private theorem m32_sub_div (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← sub_mul, ← div_eq_mul_inv]

private theorem m32_diff_sq (a b : F) : sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  apply Eq.symm
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m32_sum_add_diff (a b : F) : (a + b) + (a - b) = 2 * a := by
  calc (a + b) + (a - b)
    _ = (a + b) + (a + (-b)) := by rw [sub_eq_add_neg]
    _ = (a + a) + (b + (-b)) := add_add_add_comm a b a (-b)
    _ = (a + a) + 0 := by rw [add_neg_cancel]
    _ = a + a := add_zero (a + a)
    _ = 2 * a := (m32_two_mul a).symm

private theorem m32_sum_sub_diff (a b : F) : (a + b) - (a - b) = 2 * b := by
  calc (a + b) - (a - b)
    _ = (a + b) + (-(a + (-b))) := by rw [sub_eq_add_neg, sub_eq_add_neg]
    _ = (a + b) + ((-a) + b) := by rw [neg_add, neg_neg]
    _ = (a + (-a)) + (b + b) := add_add_add_comm a b (-a) b
    _ = 0 + (b + b) := by rw [add_neg_cancel]
    _ = b + b := zero_add (b + b)
    _ = 2 * b := (m32_two_mul b).symm

private theorem m32_polarization_identity (a b : F) :
    sq (a + b) - sq (a - b) = 4 * (a * b) := by
  calc sq (a + b) - sq (a - b)
    _ = ((a + b) - (a - b)) * ((a + b) + (a - b)) := m32_diff_sq (a + b) (a - b)
    _ = (2 * b) * (2 * a) := by rw [m32_sum_sub_diff, m32_sum_add_diff]
    _ = (2 * 2) * (b * a) := mul_mul_mul_comm 2 b 2 a
    _ = 4 * (a * b) := by rw [m32_two_mul_two, mul_comm b a]

private theorem m32_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel hab
    _ = 1 * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

private theorem m32_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d,
      mul_mul_mul_comm a (inv b) c (inv d), ← m32_inv_mul hb hd, ← div_eq_mul_inv]

private theorem m32_sq_div (a b : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b :=
  m32_div_mul_div a b a b hb hb

private theorem m32_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

/-- **Theorem 35.1 (`emergent_riemann_wave_reconstruction`)**:
    Exact algebraic bijection reconstructing port potential `v` and port current `i` from the
    forward and backward Riemann travelling-wave invariants `(waveFwd Z0 v i, waveBwd Z0 v i)`. -/
theorem emergent_riemann_wave_reconstruction {Z0 : F} (hZ0 : Z0 ≠ 0) (v i : F) :
    (waveFwd Z0 v i + waveBwd Z0 v i) / 2 = v ∧
    (waveFwd Z0 v i - waveBwd Z0 v i) / (2 * Z0) = i := by
  unfold waveFwd waveBwd
  have h2Z0 : 2 * Z0 ≠ 0 := mul_ne_zero two_ne_zero hZ0
  constructor
  · calc ((v + Z0 * i) + (v - Z0 * i)) / 2
      _ = (2 * v) / 2 := by rw [m32_sum_add_diff]
      _ = (v * 2) / 2 := by rw [mul_comm 2 v]
      _ = v := mul_div_cancel_right v two_ne_zero
  · have h_num : 2 * (Z0 * i) = i * (2 * Z0) := by
      calc 2 * (Z0 * i)
        _ = (2 * Z0) * i := (mul_assoc 2 Z0 i).symm
        _ = i * (2 * Z0) := mul_comm (2 * Z0) i
    calc ((v + Z0 * i) - (v - Z0 * i)) / (2 * Z0)
      _ = (2 * (Z0 * i)) / (2 * Z0) := by rw [m32_sum_sub_diff]
      _ = (i * (2 * Z0)) / (2 * Z0) := by rw [h_num]
      _ = i := mul_div_cancel_right i h2Z0

/-- **Theorem 35.2 (`emergent_riemann_poynting_wave_splitting`)**:
    **Emergent Riemann Travelling-Wave Poynting Splitting**: For ANY non-zero surge impedance
    `Z0 ≠ 0` and port state `(v, i) : F`, instantaneous port Poynting power `v * i` decomposes
    identically into forward minus backward squared travelling-wave power fluxes:
      `v * i = sq (waveFwd Z0 v i) / (4 * Z0) - sq (waveBwd Z0 v i) / (4 * Z0)`. -/
theorem emergent_riemann_poynting_wave_splitting {Z0 : F} (hZ0 : Z0 ≠ 0) (v i : F) :
    v * i = sq (waveFwd Z0 v i) / (4 * Z0) - sq (waveBwd Z0 v i) / (4 * Z0) := by
  unfold waveFwd waveBwd
  have h4Z0 : 4 * Z0 ≠ 0 := mul_ne_zero four_ne_zero hZ0
  have h_num : 4 * (v * (Z0 * i)) = (v * i) * (4 * Z0) := by
    calc 4 * (v * (Z0 * i))
      _ = 4 * (v * (i * Z0)) := by rw [mul_comm Z0 i]
      _ = 4 * ((v * i) * Z0) := by rw [← mul_assoc v i Z0]
      _ = ((v * i) * Z0) * 4 := mul_comm 4 ((v * i) * Z0)
      _ = (v * i) * (4 * Z0) := by rw [mul_assoc (v * i) Z0 4, mul_comm Z0 4]
  apply Eq.symm
  calc sq (v + Z0 * i) / (4 * Z0) - sq (v - Z0 * i) / (4 * Z0)
    _ = (sq (v + Z0 * i) - sq (v - Z0 * i)) / (4 * Z0) := m32_sub_div _ _ (4 * Z0)
    _ = (4 * (v * (Z0 * i))) / (4 * Z0) := by rw [m32_polarization_identity v (Z0 * i)]
    _ = ((v * i) * (4 * Z0)) / (4 * Z0) := by rw [h_num]
    _ = v * i := mul_div_cancel_right (v * i) h4Z0

/-- **Theorem 35.3 (`emergent_silver_muller_matched_termination_zero_reflection`)**:
    At a resistive waveguide boundary `v = R_L * i` (`0 < Z0`, `0 ≤ R_L`):
    1. Exact reflection law `waveBwd Z0 v i = ((R_L - Z0) / (R_L + Z0)) * waveFwd Z0 v i`,
    2. Silver-Müller radiation matching condition: for `i ≠ 0`, `waveBwd Z0 v i = 0 ↔ R_L = Z0`
       (and unconditionally `R_L = Z0 → waveBwd Z0 v i = 0`),
    3. Unconditional passivity bound `sq (waveBwd Z0 v i) ≤ sq (waveFwd Z0 v i)` (`|Γ|² ≤ 1`),
    4. Strict wave-energy absorption `sq (waveBwd Z0 v i) < sq (waveFwd Z0 v i)` whenever
       `0 < R_L` and `waveFwd Z0 v i ≠ 0`. -/
theorem emergent_silver_muller_matched_termination_zero_reflection
    {Z0 R_L v i : F}
    (hZ0 : (0 : F) < Z0) (hRL : (0 : F) ≤ R_L) (h_ohm : v = R_L * i) :
    waveBwd Z0 v i = ((R_L - Z0) / (R_L + Z0)) * waveFwd Z0 v i ∧
    (i ≠ 0 → (waveBwd Z0 v i = 0 ↔ R_L = Z0)) ∧
    (R_L = Z0 → waveBwd Z0 v i = 0) ∧
    sq (waveBwd Z0 v i) ≤ sq (waveFwd Z0 v i) ∧
    ((0 : F) < R_L → waveFwd Z0 v i ≠ 0 → sq (waveBwd Z0 v i) < sq (waveFwd Z0 v i)) := by
  have h_sum_pos : (0 : F) < R_L + Z0 := add_pos_of_nonneg_of_pos hRL hZ0
  have h_sum_ne : R_L + Z0 ≠ 0 := ne_of_gt h_sum_pos
  have h_fwd : waveFwd Z0 v i = (R_L + Z0) * i := by
    unfold waveFwd
    rw [h_ohm, ← add_mul]
  have h_bwd : waveBwd Z0 v i = (R_L - Z0) * i := by
    unfold waveBwd
    rw [h_ohm, ← sub_mul]
  have h_refl : waveBwd Z0 v i = ((R_L - Z0) / (R_L + Z0)) * waveFwd Z0 v i := by
    rw [h_fwd, h_bwd]
    apply Eq.symm
    calc ((R_L - Z0) / (R_L + Z0)) * ((R_L + Z0) * i)
      _ = (((R_L - Z0) / (R_L + Z0)) * (R_L + Z0)) * i := (mul_assoc _ (R_L + Z0) i).symm
      _ = (R_L - Z0) * i := by rw [div_mul_cancel (R_L - Z0) h_sum_ne]
  have h_match_uncond : R_L = Z0 → waveBwd Z0 v i = 0 := by
    intro h_eq
    rw [h_bwd, h_eq, sub_self, zero_mul]
  have h_match_iff : i ≠ 0 → (waveBwd Z0 v i = 0 ↔ R_L = Z0) := by
    intro hi
    constructor
    · intro hb0
      rw [h_bwd] at hb0
      have h_sub0 : R_L - Z0 = 0 :=
        eq_of_mul_right_cancel hi (hb0.trans (zero_mul i).symm)
      exact sub_eq_zero_iff.mp h_sub0
    · exact h_match_uncond
  have h_sq_diff :
      sq (waveFwd Z0 v i) - sq (waveBwd Z0 v i) = (4 * Z0) * (R_L * sq i) := by
    unfold waveFwd waveBwd
    calc sq (v + Z0 * i) - sq (v - Z0 * i)
      _ = 4 * (v * (Z0 * i)) := m32_polarization_identity v (Z0 * i)
      _ = 4 * ((R_L * i) * (Z0 * i)) := by rw [h_ohm]
      _ = 4 * ((R_L * Z0) * (i * i)) := by rw [mul_mul_mul_comm R_L i Z0 i]
      _ = 4 * (Z0 * (R_L * sq i)) := by
          unfold sq
          rw [mul_comm R_L Z0, mul_assoc Z0 R_L (i * i)]
      _ = (4 * Z0) * (R_L * sq i) := (mul_assoc 4 Z0 (R_L * sq i)).symm
  have h4Z0_pos : (0 : F) < 4 * Z0 := OrderedField.mul_pos four_pos hZ0
  have h_passive : sq (waveBwd Z0 v i) ≤ sq (waveFwd Z0 v i) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_sq_diff]
    exact mul_nonneg (le_of_lt h4Z0_pos) (mul_nonneg hRL (sq_nonneg i))
  have h_strict :
      (0 : F) < R_L → waveFwd Z0 v i ≠ 0 → sq (waveBwd Z0 v i) < sq (waveFwd Z0 v i) := by
    intro hRL_pos h_fwd_ne
    have hi_ne : i ≠ 0 := by
      intro hi0
      apply h_fwd_ne
      rw [h_fwd, hi0, mul_zero]
    have h_diff_pos : (0 : F) < sq (waveFwd Z0 v i) - sq (waveBwd Z0 v i) := by
      rw [h_sq_diff]
      exact OrderedField.mul_pos h4Z0_pos (OrderedField.mul_pos hRL_pos (sq_pos_of_ne_zero hi_ne))
    exact lt_of_sub_pos h_diff_pos
  exact ⟨h_refl, h_match_iff, h_match_uncond, h_passive, h_strict⟩

/-- **Theorem 35.4 (`emergent_fresnel_junction_scattering_and_unitarity`)**:
    **Fresnel Two-Waveguide Junction Scattering Matrix & Exact Power Unitarity**:
    At a lossless boundary between waveguides `0 < Z1` and `0 < Z2` obeying ONLY potential
    continuity `v1 = v2` and KCL `i1 = i2`:
    1. Outgoing wave `b1 = waveBwd Z1 v1 i1` satisfies
         `b1 = ((Z2 - Z1) / (Z2 + Z1)) * a1 + ((2 * Z1) / (Z2 + Z1)) * a2`,
    2. Outgoing wave `b2 = waveFwd Z2 v2 i2` satisfies
         `b2 = ((2 * Z2) / (Z2 + Z1)) * a1 + ((Z1 - Z2) / (Z2 + Z1)) * a2`,
       where `a1 = waveFwd Z1 v1 i1` and `a2 = waveBwd Z2 v2 i2` are the incoming waves,
    3. **Exact Scattering Power Unitarity** (`S† Z⁻¹ S = Z⁻¹` over arbitrary `OrderedField F`,
       zero complex numbers assumed):
         `sq b1 / (4 * Z1) + sq b2 / (4 * Z2) = sq a1 / (4 * Z1) + sq a2 / (4 * Z2)`,
    4. **Fresnel Reflection-Transmission Energy Identity**:
         `sq ((Z2 - Z1) / (Z2 + Z1)) + (Z1 / Z2) * sq ((2 * Z2) / (Z2 + Z1)) = 1`,
    5. Under single-sided incidence `a2 = 0`, `b1 = ((Z2 - Z1) / (Z2 + Z1)) * a1` and
       `b2 = ((2 * Z2) / (Z2 + Z1)) * a1`. -/
theorem emergent_fresnel_junction_scattering_and_unitarity
    {Z1 Z2 v1 v2 i1 i2 : F}
    (hZ1 : (0 : F) < Z1) (hZ2 : (0 : F) < Z2)
    (h_v_cont : v1 = v2) (h_kcl : i1 = i2) :
    let a1 := waveFwd Z1 v1 i1
    let a2 := waveBwd Z2 v2 i2
    let b1 := waveBwd Z1 v1 i1
    let b2 := waveFwd Z2 v2 i2
    b1 = ((Z2 - Z1) / (Z2 + Z1)) * a1 + ((2 * Z1) / (Z2 + Z1)) * a2 ∧
    b2 = ((2 * Z2) / (Z2 + Z1)) * a1 + ((Z1 - Z2) / (Z2 + Z1)) * a2 ∧
    sq b1 / (4 * Z1) + sq b2 / (4 * Z2) = sq a1 / (4 * Z1) + sq a2 / (4 * Z2) ∧
    sq ((Z2 - Z1) / (Z2 + Z1)) + (Z1 / Z2) * sq ((2 * Z2) / (Z2 + Z1)) = 1 ∧
    (a2 = 0 →
      b1 = ((Z2 - Z1) / (Z2 + Z1)) * a1 ∧
      b2 = ((2 * Z2) / (Z2 + Z1)) * a1) := by
  intro a1 a2 b1 b2
  have hZ1_ne : Z1 ≠ 0 := ne_of_gt hZ1
  have hZ2_ne : Z2 ≠ 0 := ne_of_gt hZ2
  let D := Z2 + Z1
  have hD_pos : (0 : F) < D := add_pos hZ2 hZ1
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have ha1_from_b1 : a1 = b1 + (2 * Z1) * i1 := by
    show v1 + Z1 * i1 = (v1 - Z1 * i1) + (2 * Z1) * i1
    calc v1 + Z1 * i1
      _ = ((v1 - Z1 * i1) + Z1 * i1) + Z1 * i1 := by rw [sub_add_cancel]
      _ = (v1 - Z1 * i1) + (Z1 * i1 + Z1 * i1) := add_assoc _ _ _
      _ = (v1 - Z1 * i1) + 2 * (Z1 * i1) := by rw [← m32_two_mul (Z1 * i1)]
      _ = (v1 - Z1 * i1) + (2 * Z1) * i1 := by rw [mul_assoc 2 Z1 i1]
  have ha2_from_b1 : a2 = b1 - (Z2 - Z1) * i1 := by
    show v2 - Z2 * i2 = (v1 - Z1 * i1) - (Z2 - Z1) * i1
    rw [← h_v_cont, ← h_kcl, sub_mul,
        sub_eq_add_neg (v1 - Z1 * i1) (Z2 * i1 - Z1 * i1),
        neg_sub (Z2 * i1) (Z1 * i1), sub_add_sub_cancel]
  have hb1_eq : b1 = ((Z2 - Z1) / D) * a1 + ((2 * Z1) / D) * a2 := by
    apply m32_eq_of_mul_left_cancel hD_ne
    have h_rhs :
        D * (((Z2 - Z1) / D) * a1 + ((2 * Z1) / D) * a2) =
          (Z2 - Z1) * a1 + (2 * Z1) * a2 := by
      rw [mul_add, ← mul_assoc D ((Z2 - Z1) / D) a1, ← mul_assoc D ((2 * Z1) / D) a2,
          mul_div_cancel_left (Z2 - Z1) hD_ne, mul_div_cancel_left (2 * Z1) hD_ne]
    rw [h_rhs, ha1_from_b1, ha2_from_b1, mul_add, mul_sub]
    have h_coeff : (Z2 - Z1) + 2 * Z1 = D := by
      show (Z2 - Z1) + 2 * Z1 = Z2 + Z1
      rw [m32_two_mul Z1, ← add_assoc (Z2 - Z1) Z1 Z1, sub_add_cancel]
    have h_cross : (Z2 - Z1) * ((2 * Z1) * i1) = (2 * Z1) * ((Z2 - Z1) * i1) := by
      rw [← mul_assoc (Z2 - Z1) (2 * Z1) i1, mul_comm (Z2 - Z1) (2 * Z1),
          mul_assoc (2 * Z1) (Z2 - Z1) i1]
    apply Eq.symm
    calc ((Z2 - Z1) * b1 + (Z2 - Z1) * ((2 * Z1) * i1)) +
           ((2 * Z1) * b1 - (2 * Z1) * ((Z2 - Z1) * i1))
      _ = ((Z2 - Z1) * b1 + (2 * Z1) * ((Z2 - Z1) * i1)) +
            ((2 * Z1) * b1 - (2 * Z1) * ((Z2 - Z1) * i1)) := by rw [h_cross]
      _ = ((Z2 - Z1) * b1 + (2 * Z1) * b1) +
            ((2 * Z1) * ((Z2 - Z1) * i1) + (-( (2 * Z1) * ((Z2 - Z1) * i1)))) := by
          rw [sub_eq_add_neg ((2 * Z1) * b1) ((2 * Z1) * ((Z2 - Z1) * i1)),
              add_add_add_comm]
      _ = ((Z2 - Z1) + 2 * Z1) * b1 + 0 := by rw [← add_mul, add_neg_cancel]
      _ = D * b1 := by rw [add_zero, h_coeff]
  have ha1_from_b2 : a1 = b2 + (Z1 - Z2) * i1 := by
    show v1 + Z1 * i1 = (v2 + Z2 * i2) + (Z1 - Z2) * i1
    rw [← h_v_cont, ← h_kcl, sub_mul, add_comm (v1 + Z2 * i1) (Z1 * i1 - Z2 * i1),
        ← add_assoc (Z1 * i1 - Z2 * i1) v1 (Z2 * i1),
        add_comm (Z1 * i1 - Z2 * i1) v1,
        add_assoc v1 (Z1 * i1 - Z2 * i1) (Z2 * i1),
        sub_add_cancel]
  have ha2_from_b2 : a2 = b2 - (2 * Z2) * i1 := by
    show v2 - Z2 * i2 = (v2 + Z2 * i2) - (2 * Z2) * i1
    rw [← h_kcl]
    apply Eq.symm
    calc (v2 + Z2 * i1) - (2 * Z2) * i1
      _ = (v2 + Z2 * i1) - 2 * (Z2 * i1) := by rw [mul_assoc 2 Z2 i1]
      _ = (v2 + Z2 * i1) - (Z2 * i1 + Z2 * i1) := by rw [m32_two_mul (Z2 * i1)]
      _ = ((v2 + Z2 * i1) - Z2 * i1) - Z2 * i1 := by
          rw [sub_eq_add_neg (v2 + Z2 * i1) (Z2 * i1 + Z2 * i1), neg_add,
              ← add_assoc (v2 + Z2 * i1) (-(Z2 * i1)) (-(Z2 * i1)),
              ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = v2 - Z2 * i1 := by rw [add_sub_cancel]
  have hb2_eq : b2 = ((2 * Z2) / D) * a1 + ((Z1 - Z2) / D) * a2 := by
    apply m32_eq_of_mul_left_cancel hD_ne
    have h_rhs :
        D * (((2 * Z2) / D) * a1 + ((Z1 - Z2) / D) * a2) =
          (2 * Z2) * a1 + (Z1 - Z2) * a2 := by
      rw [mul_add, ← mul_assoc D ((2 * Z2) / D) a1, ← mul_assoc D ((Z1 - Z2) / D) a2,
          mul_div_cancel_left (2 * Z2) hD_ne, mul_div_cancel_left (Z1 - Z2) hD_ne]
    rw [h_rhs, ha1_from_b2, ha2_from_b2, mul_add, mul_sub]
    have h_coeff : 2 * Z2 + (Z1 - Z2) = D := by
      show 2 * Z2 + (Z1 - Z2) = Z2 + Z1
      rw [add_comm (2 * Z2) (Z1 - Z2), m32_two_mul Z2,
          ← add_assoc (Z1 - Z2) Z2 Z2, sub_add_cancel, add_comm Z1 Z2]
    have h_cross : (2 * Z2) * ((Z1 - Z2) * i1) = (Z1 - Z2) * ((2 * Z2) * i1) := by
      rw [← mul_assoc (2 * Z2) (Z1 - Z2) i1, mul_comm (2 * Z2) (Z1 - Z2),
          mul_assoc (Z1 - Z2) (2 * Z2) i1]
    apply Eq.symm
    calc ((2 * Z2) * b2 + (2 * Z2) * ((Z1 - Z2) * i1)) +
           ((Z1 - Z2) * b2 - (Z1 - Z2) * ((2 * Z2) * i1))
      _ = ((2 * Z2) * b2 + (Z1 - Z2) * ((2 * Z2) * i1)) +
            ((Z1 - Z2) * b2 - (Z1 - Z2) * ((2 * Z2) * i1)) := by rw [h_cross]
      _ = ((2 * Z2) * b2 + (Z1 - Z2) * b2) +
            ((Z1 - Z2) * ((2 * Z2) * i1) + (-( (Z1 - Z2) * ((2 * Z2) * i1)))) := by
          rw [sub_eq_add_neg ((Z1 - Z2) * b2) ((Z1 - Z2) * ((2 * Z2) * i1)),
              add_add_add_comm]
      _ = (2 * Z2 + (Z1 - Z2)) * b2 + 0 := by rw [← add_mul, add_neg_cancel]
      _ = D * b2 := by rw [add_zero, h_coeff]
  have h_unitarity :
      sq b1 / (4 * Z1) + sq b2 / (4 * Z2) = sq a1 / (4 * Z1) + sq a2 / (4 * Z2) := by
    have h_p1 : v1 * i1 = sq a1 / (4 * Z1) - sq b1 / (4 * Z1) :=
      emergent_riemann_poynting_wave_splitting hZ1_ne v1 i1
    have h_p2 : v2 * i2 = sq b2 / (4 * Z2) - sq a2 / (4 * Z2) :=
      emergent_riemann_poynting_wave_splitting hZ2_ne v2 i2
    have h_p_eq : sq a1 / (4 * Z1) - sq b1 / (4 * Z1) = sq b2 / (4 * Z2) - sq a2 / (4 * Z2) := by
      rw [← h_p1, ← h_p2, h_v_cont, h_kcl]
    let PA1 := sq a1 / (4 * Z1)
    let PB1 := sq b1 / (4 * Z1)
    let PA2 := sq a2 / (4 * Z2)
    let PB2 := sq b2 / (4 * Z2)
    calc PB1 + PB2
      _ = PB1 + ((PB2 - PA2) + PA2) := by rw [sub_add_cancel PB2 PA2]
      _ = PB1 + ((PA1 - PB1) + PA2) := by rw [← h_p_eq]
      _ = (PB1 + (PA1 - PB1)) + PA2 := (add_assoc PB1 (PA1 - PB1) PA2).symm
      _ = ((PA1 - PB1) + PB1) + PA2 := by rw [add_comm PB1 (PA1 - PB1)]
      _ = PA1 + PA2 := by rw [sub_add_cancel PA1 PB1]
  have h_fresnel_sum :
      sq ((Z2 - Z1) / D) + (Z1 / Z2) * sq ((2 * Z2) / D) = 1 := by
    have h_sqD_ne : sq D ≠ 0 := mul_ne_zero hD_ne hD_ne
    have h_t_term : (Z1 / Z2) * sq ((2 * Z2) / D) = (4 * (Z2 * Z1)) / sq D := by
      rw [m32_sq_div (2 * Z2) D hD_ne]
      have h_num2 : sq (2 * Z2) = Z2 * (4 * Z2) := by
        unfold sq
        calc (2 * Z2) * (2 * Z2)
          _ = (2 * 2) * (Z2 * Z2) := mul_mul_mul_comm 2 Z2 2 Z2
          _ = 4 * (Z2 * Z2) := by rw [m32_two_mul_two]
          _ = (4 * Z2) * Z2 := (mul_assoc 4 Z2 Z2).symm
          _ = Z2 * (4 * Z2) := mul_comm (4 * Z2) Z2
      calc (Z1 / Z2) * (sq (2 * Z2) / sq D)
        _ = (Z1 * sq (2 * Z2)) / (Z2 * sq D) :=
            m32_div_mul_div Z1 Z2 (sq (2 * Z2)) (sq D) hZ2_ne h_sqD_ne
        _ = (Z1 * (Z2 * (4 * Z2))) / (Z2 * sq D) := by rw [h_num2]
        _ = (Z2 * (4 * (Z2 * Z1))) / (Z2 * sq D) := by
            have hn : Z1 * (Z2 * (4 * Z2)) = Z2 * (4 * (Z2 * Z1)) := by
              calc Z1 * (Z2 * (4 * Z2))
                _ = (Z1 * Z2) * (4 * Z2) := (mul_assoc Z1 Z2 (4 * Z2)).symm
                _ = (4 * Z2) * (Z2 * Z1) := by rw [mul_comm (Z1 * Z2) (4 * Z2), mul_comm Z1 Z2]
                _ = (Z2 * 4) * (Z2 * Z1) := by rw [mul_comm 4 Z2]
                _ = Z2 * (4 * (Z2 * Z1)) := mul_assoc Z2 4 (Z2 * Z1)
            rw [hn]
        _ = (Z2 / Z2) * ((4 * (Z2 * Z1)) / sq D) :=
            (m32_div_mul_div Z2 Z2 (4 * (Z2 * Z1)) (sq D) hZ2_ne h_sqD_ne).symm
        _ = 1 * ((4 * (Z2 * Z1)) / sq D) := by rw [m32_div_self hZ2_ne]
        _ = (4 * (Z2 * Z1)) / sq D := one_mul _
    rw [m32_sq_div (Z2 - Z1) D hD_ne, h_t_term, m32_add_div]
    have h_pol : sq (Z2 - Z1) + 4 * (Z2 * Z1) = sq D := by
      have hp := m32_polarization_identity Z2 Z1
      calc sq (Z2 - Z1) + 4 * (Z2 * Z1)
        _ = sq (Z2 - Z1) + (sq (Z2 + Z1) - sq (Z2 - Z1)) := by rw [← hp]
        _ = (sq (Z2 + Z1) - sq (Z2 - Z1)) + sq (Z2 - Z1) := add_comm _ _
        _ = sq D := sub_add_cancel (sq (Z2 + Z1)) (sq (Z2 - Z1))
    rw [h_pol]
    exact m32_div_self h_sqD_ne
  have h_single_sided :
      a2 = 0 →
        b1 = ((Z2 - Z1) / D) * a1 ∧
        b2 = ((2 * Z2) / D) * a1 := by
    intro ha2
    refine ⟨?_, ?_⟩
    · rw [hb1_eq, ha2, mul_zero, add_zero]
    · rw [hb2_eq, ha2, mul_zero, add_zero]
  exact ⟨hb1_eq, hb2_eq, h_unitarity, h_fresnel_sum, h_single_sided⟩

/-- **Theorem 35.5 (`emergent_quarter_wave_impedance_inversion_and_reflection_annihilation`)**:
    **Membraneless GF5 Vortex Quarter-Wave Impedance Inversion & Reflection Annihilation**
    (proved over arbitrary `OrderedField F` with ZERO complex numbers and ZERO trig functions!):
    Let a lossless quarter-wavelength waveguide section of characteristic surge impedance `0 < Z_qw`
    transport quadrature (`(c, s)`) forward and backward Riemann waves via a 90-degree quarter-cycle
    delay `(x_c, x_s) ↦ (x_s, -x_c)` between input port `(v0_c, v0_s, i0_c, i0_s)` and load port
    `(vL_c, vL_s, iL_c, iL_s)`:
    1. **Exact Cycle-Averaged Poynting Conservation** (for ANY termination):
         `v0_c * i0_c + v0_s * i0_s = vL_c * iL_c + vL_s * iL_s`,
    2. **Emergent Quarter-Wave Impedance Inversion** (`Z_in = Z_qw² / R_L`): when terminated by
       `vL_c = R_L * iL_c` and `vL_s = R_L * iL_s` (`0 < R_L`),
         `v0_c = (sq Z_qw / R_L) * i0_c ∧ v0_s = (sq Z_qw / R_L) * i0_s`,
    3. **Geometric-Mean Reflection Annihilation** (`Z_qw² = Z1 * R_L`): when fed by a source
       waveguide of characteristic impedance `0 < Z1`, for any active channel `i0_c ≠ 0`,
         `waveBwd Z1 v0_c i0_c = 0 ↔ sq Z_qw = Z1 * R_L`,
       and whenever `sq Z_qw = Z1 * R_L`, BOTH reflected quadrature waves vanish identically:
         `waveBwd Z1 v0_c i0_c = 0 ∧ waveBwd Z1 v0_s i0_s = 0`. -/
theorem emergent_quarter_wave_impedance_inversion_and_reflection_annihilation
    {Z1 Z_qw R_L v0_c v0_s i0_c i0_s vL_c vL_s iL_c iL_s : F}
    (hZ1 : (0 : F) < Z1) (hZqw : (0 : F) < Z_qw) (hRL : (0 : F) < R_L)
    (h_fwd_c : waveFwd Z_qw vL_c iL_c = waveFwd Z_qw v0_s i0_s)
    (h_fwd_s : waveFwd Z_qw vL_s iL_s = -(waveFwd Z_qw v0_c i0_c))
    (h_bwd_c : waveBwd Z_qw v0_c i0_c = waveBwd Z_qw vL_s iL_s)
    (h_bwd_s : waveBwd Z_qw v0_s i0_s = -(waveBwd Z_qw vL_c iL_c)) :
    (v0_c * i0_c + v0_s * i0_s = vL_c * iL_c + vL_s * iL_s) ∧
    (vL_c = R_L * iL_c → vL_s = R_L * iL_s →
      v0_c = (sq Z_qw / R_L) * i0_c ∧
      v0_s = (sq Z_qw / R_L) * i0_s ∧
      (i0_c ≠ 0 → (waveBwd Z1 v0_c i0_c = 0 ↔ sq Z_qw = Z1 * R_L)) ∧
      (sq Z_qw = Z1 * R_L → waveBwd Z1 v0_c i0_c = 0 ∧ waveBwd Z1 v0_s i0_s = 0)) := by
  have hZqw_ne : Z_qw ≠ 0 := ne_of_gt hZqw
  have hRL_ne : R_L ≠ 0 := ne_of_gt hRL
  have h_bwd_Lc : waveBwd Z_qw vL_c iL_c = -(waveBwd Z_qw v0_s i0_s) := by
    calc waveBwd Z_qw vL_c iL_c
      _ = -(-(waveBwd Z_qw vL_c iL_c)) := (neg_neg _).symm
      _ = -(waveBwd Z_qw v0_s i0_s) := by rw [← h_bwd_s]
  have h_vLc : vL_c = Z_qw * i0_s := by
    apply m32_eq_of_mul_left_cancel two_ne_zero
    calc 2 * vL_c
      _ = waveFwd Z_qw vL_c iL_c + waveBwd Z_qw vL_c iL_c :=
          (m32_sum_add_diff vL_c (Z_qw * iL_c)).symm
      _ = waveFwd Z_qw v0_s i0_s - waveBwd Z_qw v0_s i0_s := by
          rw [h_fwd_c, h_bwd_Lc, ← sub_eq_add_neg]
      _ = 2 * (Z_qw * i0_s) := m32_sum_sub_diff v0_s (Z_qw * i0_s)
  have h_iLc : Z_qw * iL_c = v0_s := by
    apply m32_eq_of_mul_left_cancel two_ne_zero
    calc 2 * (Z_qw * iL_c)
      _ = waveFwd Z_qw vL_c iL_c - waveBwd Z_qw vL_c iL_c :=
          (m32_sum_sub_diff vL_c (Z_qw * iL_c)).symm
      _ = waveFwd Z_qw v0_s i0_s + waveBwd Z_qw v0_s i0_s := by
          rw [h_fwd_c, h_bwd_Lc, sub_eq_add_neg, neg_neg]
      _ = 2 * v0_s := m32_sum_add_diff v0_s (Z_qw * i0_s)
  have h_vLs : vL_s = -(Z_qw * i0_c) := by
    apply m32_eq_of_mul_left_cancel two_ne_zero
    calc 2 * vL_s
      _ = waveFwd Z_qw vL_s iL_s + waveBwd Z_qw vL_s iL_s :=
          (m32_sum_add_diff vL_s (Z_qw * iL_s)).symm
      _ = -(waveFwd Z_qw v0_c i0_c) + waveBwd Z_qw v0_c i0_c := by rw [h_fwd_s, ← h_bwd_c]
      _ = -(waveFwd Z_qw v0_c i0_c - waveBwd Z_qw v0_c i0_c) := by
          rw [sub_eq_add_neg, neg_add, neg_neg]
      _ = -(2 * (Z_qw * i0_c)) := by
          unfold waveFwd waveBwd
          rw [m32_sum_sub_diff v0_c (Z_qw * i0_c)]
      _ = 2 * (-(Z_qw * i0_c)) := (mul_neg 2 (Z_qw * i0_c)).symm
  have h_iLs : Z_qw * iL_s = -v0_c := by
    apply m32_eq_of_mul_left_cancel two_ne_zero
    calc 2 * (Z_qw * iL_s)
      _ = waveFwd Z_qw vL_s iL_s - waveBwd Z_qw vL_s iL_s :=
          (m32_sum_sub_diff vL_s (Z_qw * iL_s)).symm
      _ = -(waveFwd Z_qw v0_c i0_c) - waveBwd Z_qw v0_c i0_c := by rw [h_fwd_s, ← h_bwd_c]
      _ = -(waveFwd Z_qw v0_c i0_c + waveBwd Z_qw v0_c i0_c) := by
          rw [sub_eq_add_neg, neg_add]
      _ = -(2 * v0_c) := by
          unfold waveFwd waveBwd
          rw [m32_sum_add_diff v0_c (Z_qw * i0_c)]
      _ = 2 * (-v0_c) := (mul_neg 2 v0_c).symm
  have h_poynting_quad : v0_c * i0_c + v0_s * i0_s = vL_c * iL_c + vL_s * iL_s := by
    have hp_c : vL_c * iL_c = v0_s * i0_s := by
      rw [h_vLc, mul_comm Z_qw i0_s, mul_assoc i0_s Z_qw iL_c, h_iLc, mul_comm i0_s v0_s]
    have hp_s : vL_s * iL_s = v0_c * i0_c := by
      calc vL_s * iL_s
        _ = (-(Z_qw * i0_c)) * iL_s := by rw [h_vLs]
        _ = -((Z_qw * i0_c) * iL_s) := neg_mul (Z_qw * i0_c) iL_s
        _ = -(i0_c * (Z_qw * iL_s)) := by rw [mul_comm Z_qw i0_c, mul_assoc i0_c Z_qw iL_s]
        _ = -(i0_c * (-v0_c)) := by rw [h_iLs]
        _ = i0_c * v0_c := by rw [mul_neg, neg_neg]
        _ = v0_c * i0_c := mul_comm i0_c v0_c
    rw [hp_c, hp_s, add_comm (v0_s * i0_s) (v0_c * i0_c)]
  refine ⟨h_poynting_quad, ?_⟩
  intro h_load_c h_load_s
  let R_in := sq Z_qw / R_L
  have h_Rin_pos : (0 : F) < R_in := div_pos (sq_pos_of_ne_zero hZqw_ne) hRL
  have h_Rin_nn : (0 : F) ≤ R_in := le_of_lt h_Rin_pos
  have h_v0s : v0_s = R_in * i0_s := by
    apply m32_eq_of_mul_left_cancel hRL_ne
    calc R_L * v0_s
      _ = R_L * (Z_qw * iL_c) := by rw [← h_iLc]
      _ = Z_qw * (R_L * iL_c) := by
          rw [← mul_assoc R_L Z_qw iL_c, mul_comm R_L Z_qw, mul_assoc Z_qw R_L iL_c]
      _ = Z_qw * vL_c := by rw [← h_load_c]
      _ = Z_qw * (Z_qw * i0_s) := by rw [h_vLc]
      _ = sq Z_qw * i0_s := (mul_assoc Z_qw Z_qw i0_s).symm
      _ = (R_L * R_in) * i0_s := by
          show sq Z_qw * i0_s = (R_L * (sq Z_qw / R_L)) * i0_s
          rw [mul_div_cancel_left (sq Z_qw) hRL_ne]
      _ = R_L * (R_in * i0_s) := mul_assoc R_L R_in i0_s
  have h_v0c : v0_c = R_in * i0_c := by
    apply m32_eq_of_mul_left_cancel hRL_ne
    have h_neg_eq : -(R_L * v0_c) = -(sq Z_qw * i0_c) := by
      calc -(R_L * v0_c)
        _ = R_L * (-v0_c) := (mul_neg R_L v0_c).symm
        _ = R_L * (Z_qw * iL_s) := by rw [← h_iLs]
        _ = Z_qw * (R_L * iL_s) := by
            rw [← mul_assoc R_L Z_qw iL_s, mul_comm R_L Z_qw, mul_assoc Z_qw R_L iL_s]
        _ = Z_qw * vL_s := by rw [← h_load_s]
        _ = Z_qw * (-(Z_qw * i0_c)) := by rw [h_vLs]
        _ = -(sq Z_qw * i0_c) := by rw [mul_neg, ← mul_assoc Z_qw Z_qw i0_c]; rfl
    calc R_L * v0_c
      _ = -(-(R_L * v0_c)) := (neg_neg _).symm
      _ = -(-(sq Z_qw * i0_c)) := by rw [h_neg_eq]
      _ = sq Z_qw * i0_c := neg_neg _
      _ = (R_L * R_in) * i0_c := by
          show sq Z_qw * i0_c = (R_L * (sq Z_qw / R_L)) * i0_c
          rw [mul_div_cancel_left (sq Z_qw) hRL_ne]
      _ = R_L * (R_in * i0_c) := mul_assoc R_L R_in i0_c
  have h_sm_c := emergent_silver_muller_matched_termination_zero_reflection hZ1 h_Rin_nn h_v0c
  have h_sm_s := emergent_silver_muller_matched_termination_zero_reflection hZ1 h_Rin_nn h_v0s
  have h_rin_eq_iff : R_in = Z1 ↔ sq Z_qw = Z1 * R_L := by
    constructor
    · intro h_eq
      calc sq Z_qw
        _ = (sq Z_qw / R_L) * R_L := (div_mul_cancel (sq Z_qw) hRL_ne).symm
        _ = Z1 * R_L := by rw [← h_eq]
    · intro h_prod
      show sq Z_qw / R_L = Z1
      rw [h_prod]
      exact mul_div_cancel_right Z1 hRL_ne
  refine ⟨h_v0c, h_v0s, ?_, ?_⟩
  · intro hi0_c
    exact (h_sm_c.2.1 hi0_c).trans h_rin_eq_iff
  · intro h_geom
    have h_rin_z1 : R_in = Z1 := h_rin_eq_iff.mpr h_geom
    exact ⟨h_sm_c.2.2.1 h_rin_z1, h_sm_s.2.2.1 h_rin_z1⟩

/-- **Theorem 35.6 (`emergent_waveguide_piston_radiation_pressure`)**:
    **Membraneless GF5 Vortex Electromagnetic Cavity Radiation Pressure Force**:
    For a 1D electromagnetic resonator / waveguide cell of variable length `0 < ell_0`, `0 < ell_1`
    with per-unit-length inductance `0 < l_pul` and per-unit-length capacitance `0 < c_pul`
    (`L(ell) = l_pul * ell`, `C(ell) = c_pul * ell`), terminated by a movable perfectly conducting
    mirror/piston and obeying discrete Faraday induction
      `(l_pul * ell_1) * i1 - (l_pul * ell_0) * i0 = dt * v_in`
    at shorted superconducting boundary `v_in = 0`:
    1. Characteristic squared surge impedance `(l_pul * ell) / (c_pul * ell) = l_pul / c_pul` is
       invariant across piston displacements `ell_0` and `ell_1`,
    2. Trapped magnetic flux `Phi_0 := (l_pul * ell_0) * i0` is conserved:
         `(l_pul * ell_1) * i1 = Phi_0`,
    3. Exact discrete magnetic energy drop equals outward mechanical radiation-pressure work:
         `((l_pul * ell_0) * sq i0) / 2 - ((l_pul * ell_1) * sq i1) / 2 =
            (sq Phi_0 * (ell_1 - ell_0)) / (2 * l_pul * (ell_0 * ell_1))`,
    4. Exact secant radiation-pressure force equivalence:
         `sq Phi_0 / (2 * l_pul * (ell_0 * ell_1)) = (l_pul * (i0 * i1)) / 2`,
    5. Under mirror expansion `ell_0 < ell_1` with non-zero current `i0 ≠ 0`, stored magnetic energy
       strictly decreases (`> 0`) and the trapped magnetic mode exerts a **strictly positive outward
       radiation pressure force** `F_rad_secant = (l_pul * (i0 * i1)) / 2 > 0` on the mirror! -/
theorem emergent_waveguide_piston_radiation_pressure
    {l_pul c_pul ell_0 ell_1 dt v_in i0 i1 : F}
    (hl : (0 : F) < l_pul) (hc : (0 : F) < c_pul)
    (hell0 : (0 : F) < ell_0) (hell1 : (0 : F) < ell_1)
    (h_expand : ell_0 < ell_1)
    (h_faraday : (l_pul * ell_1) * i1 - (l_pul * ell_0) * i0 = dt * v_in)
    (h_short : v_in = 0)
    (hi0 : i0 ≠ 0) :
    let Phi_0 := (l_pul * ell_0) * i0
    let F_rad_secant := sq Phi_0 / (2 * l_pul * (ell_0 * ell_1))
    (l_pul * ell_0) / (c_pul * ell_0) = l_pul / c_pul ∧
    (l_pul * ell_1) / (c_pul * ell_1) = l_pul / c_pul ∧
    (l_pul * ell_1) * i1 = Phi_0 ∧
    ((l_pul * ell_0) * sq i0) / 2 - ((l_pul * ell_1) * sq i1) / 2 =
      (sq Phi_0 * (ell_1 - ell_0)) / (2 * l_pul * (ell_0 * ell_1)) ∧
    F_rad_secant = (l_pul * (i0 * i1)) / 2 ∧
    (0 : F) < F_rad_secant ∧
    (0 : F) < (l_pul * (i0 * i1)) / 2 ∧
    (0 : F) < ((l_pul * ell_0) * sq i0) / 2 - ((l_pul * ell_1) * sq i1) / 2 := by
  intro Phi_0 F_rad_secant
  have hl_ne : l_pul ≠ 0 := ne_of_gt hl
  have hc_ne : c_pul ≠ 0 := ne_of_gt hc
  have hell0_ne : ell_0 ≠ 0 := ne_of_gt hell0
  have hell1_ne : ell_1 ≠ 0 := ne_of_gt hell1
  have h_z0_0 : (l_pul * ell_0) / (c_pul * ell_0) = l_pul / c_pul := by
    rw [← m32_div_mul_div l_pul c_pul ell_0 ell_0 hc_ne hell0_ne,
        m32_div_self hell0_ne, mul_one]
  have h_z0_1 : (l_pul * ell_1) / (c_pul * ell_1) = l_pul / c_pul := by
    rw [← m32_div_mul_div l_pul c_pul ell_1 ell_1 hc_ne hell1_ne,
        m32_div_self hell1_ne, mul_one]
  have h_flux_inv : (l_pul * ell_1) * i1 = Phi_0 := by
    apply sub_eq_zero_iff.mp
    show (l_pul * ell_1) * i1 - (l_pul * ell_0) * i0 = 0
    rw [h_faraday, h_short, mul_zero]
  let D := 2 * l_pul * (ell_0 * ell_1)
  have hD_pos : (0 : F) < D :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hl) (OrderedField.mul_pos hell0 hell1)
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hD_split : D = 2 * (l_pul * (ell_0 * ell_1)) :=
    mul_assoc 2 l_pul (ell_0 * ell_1)
  have h_energy_drop :
      ((l_pul * ell_0) * sq i0) / 2 - ((l_pul * ell_1) * sq i1) / 2 =
        (sq Phi_0 * (ell_1 - ell_0)) / D := by
    apply eq_of_mul_right_cancel hD_ne
    have h_rhs : ((sq Phi_0 * (ell_1 - ell_0)) / D) * D = sq Phi_0 * ell_1 - sq Phi_0 * ell_0 := by
      rw [div_mul_cancel _ hD_ne, mul_sub]
    have h_term0 :
        (((l_pul * ell_0) * sq i0) / 2) * D = sq Phi_0 * ell_1 := by
      let L0 := l_pul * ell_0
      calc ((L0 * sq i0) / 2) * D
        _ = (((L0 * sq i0) / 2) * 2) * (l_pul * (ell_0 * ell_1)) := by
            rw [hD_split, ← mul_assoc ((L0 * sq i0) / 2) 2 (l_pul * (ell_0 * ell_1))]
        _ = (L0 * sq i0) * (L0 * ell_1) := by
            rw [div_mul_cancel _ two_ne_zero, ← mul_assoc l_pul ell_0 ell_1]
        _ = ((L0 * L0) * (i0 * i0)) * ell_1 := by
            unfold sq
            rw [← mul_assoc (L0 * (i0 * i0)) L0 ell_1,
                mul_assoc L0 (i0 * i0) L0, mul_comm (i0 * i0) L0,
                ← mul_assoc L0 L0 (i0 * i0)]
        _ = sq Phi_0 * ell_1 := by
            show ((L0 * L0) * (i0 * i0)) * ell_1 = ((L0 * i0) * (L0 * i0)) * ell_1
            rw [mul_mul_mul_comm L0 L0 i0 i0]
    have h_term1 :
        (((l_pul * ell_1) * sq i1) / 2) * D = sq Phi_0 * ell_0 := by
      let L1 := l_pul * ell_1
      calc ((L1 * sq i1) / 2) * D
        _ = (((L1 * sq i1) / 2) * 2) * (l_pul * (ell_0 * ell_1)) := by
            rw [hD_split, ← mul_assoc ((L1 * sq i1) / 2) 2 (l_pul * (ell_0 * ell_1))]
        _ = (L1 * sq i1) * (L1 * ell_0) := by
            rw [div_mul_cancel _ two_ne_zero, mul_comm ell_0 ell_1, ← mul_assoc l_pul ell_1 ell_0]
        _ = ((L1 * L1) * (i1 * i1)) * ell_0 := by
            unfold sq
            rw [← mul_assoc (L1 * (i1 * i1)) L1 ell_0,
                mul_assoc L1 (i1 * i1) L1, mul_comm (i1 * i1) L1,
                ← mul_assoc L1 L1 (i1 * i1)]
        _ = sq (L1 * i1) * ell_0 := by
            unfold sq
            rw [mul_mul_mul_comm L1 L1 i1 i1]
        _ = sq Phi_0 * ell_0 := by rw [h_flux_inv]
    rw [sub_mul, h_term0, h_term1, h_rhs]
  have h_force_eq : F_rad_secant = (l_pul * (i0 * i1)) / 2 := by
    apply eq_of_mul_right_cancel hD_ne
    have h_lhs : F_rad_secant * D = Phi_0 * ((l_pul * ell_1) * i1) := by
      show (sq Phi_0 / D) * D = Phi_0 * ((l_pul * ell_1) * i1)
      rw [div_mul_cancel _ hD_ne, h_flux_inv]
      rfl
    have h_rhs : ((l_pul * (i0 * i1)) / 2) * D = Phi_0 * ((l_pul * ell_1) * i1) := by
      calc ((l_pul * (i0 * i1)) / 2) * D
        _ = (((l_pul * (i0 * i1)) / 2) * 2) * (l_pul * (ell_0 * ell_1)) := by
            rw [hD_split, ← mul_assoc ((l_pul * (i0 * i1)) / 2) 2 (l_pul * (ell_0 * ell_1))]
        _ = (l_pul * (i0 * i1)) * (l_pul * (ell_0 * ell_1)) := by
            rw [div_mul_cancel _ two_ne_zero]
        _ = (l_pul * l_pul) * ((i0 * i1) * (ell_0 * ell_1)) :=
            mul_mul_mul_comm l_pul (i0 * i1) l_pul (ell_0 * ell_1)
        _ = (l_pul * l_pul) * ((ell_0 * ell_1) * (i0 * i1)) := by
            rw [mul_comm (i0 * i1) (ell_0 * ell_1)]
        _ = ((l_pul * l_pul) * (ell_0 * ell_1)) * (i0 * i1) :=
            (mul_assoc (l_pul * l_pul) (ell_0 * ell_1) (i0 * i1)).symm
        _ = ((l_pul * ell_0) * (l_pul * ell_1)) * (i0 * i1) := by
            rw [mul_mul_mul_comm l_pul l_pul ell_0 ell_1]
        _ = ((l_pul * ell_0) * i0) * ((l_pul * ell_1) * i1) :=
            mul_mul_mul_comm (l_pul * ell_0) (l_pul * ell_1) i0 i1
    exact h_lhs.trans h_rhs.symm
  have h_phi_ne : Phi_0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hl_ne hell0_ne) hi0
  have h_sq_phi_pos : (0 : F) < sq Phi_0 := sq_pos_of_ne_zero h_phi_ne
  have h_force_pos : (0 : F) < F_rad_secant := div_pos h_sq_phi_pos hD_pos
  have h_force_i_pos : (0 : F) < (l_pul * (i0 * i1)) / 2 := by
    rw [← h_force_eq]
    exact h_force_pos
  have h_drop_pos :
      (0 : F) < ((l_pul * ell_0) * sq i0) / 2 - ((l_pul * ell_1) * sq i1) / 2 := by
    rw [h_energy_drop]
    exact div_pos (OrderedField.mul_pos h_sq_phi_pos (sub_pos_of_lt h_expand)) hD_pos
  exact ⟨h_z0_0, h_z0_1, h_flux_inv, h_energy_drop, h_force_eq,
         h_force_pos, h_force_i_pos, h_drop_pos⟩

/-- **Theorem 35.7 (`emergent_dual_electromagnetic_cavity_piston_pressure`)**:
    **Dual Maxwell Stress Electromagnetic Cavity Piston Work & Outward Radiation Pressure**:
    When a movable waveguide piston of length `ell_0 → ell_1` (`0 < ell_0 < ell_1`) simultaneously
    traps magnetic flux `Phi_0 = (l_pul * ell_0) * i0 = (l_pul * ell_1) * i1` (`v_in = 0`) and
    dielectric displacement charge `Q_0 = (c_pul * ell_0) * v0 = (c_pul * ell_1) * v1` (`i_in = 0`),
    BOTH magnetic AND electric modes exert outward radiation pressure with exact discrete
    Maxwell-stress energy-work balance:
      `U_EM(ell_0) - U_EM(ell_1) = ((l_pul * (i0 * i1)) / 2 + (c_pul * (v0 * v1)) / 2) * (ell_1 - ell_0)`,
    and strictly positive outward total radiation pressure force whenever `i0 ≠ 0 ∨ v0 ≠ 0`! -/
theorem emergent_dual_electromagnetic_cavity_piston_pressure
    {l_pul c_pul ell_0 ell_1 dt v_in i_in i0 i1 v0 v1 : F}
    (hl : (0 : F) < l_pul) (hc : (0 : F) < c_pul)
    (hell0 : (0 : F) < ell_0) (hell1 : (0 : F) < ell_1)
    (h_expand : ell_0 < ell_1)
    (h_faraday : (l_pul * ell_1) * i1 - (l_pul * ell_0) * i0 = dt * v_in)
    (h_short_mag : v_in = 0)
    (h_gauss : (c_pul * ell_1) * v1 - (c_pul * ell_0) * v0 = dt * i_in)
    (h_open_elec : i_in = 0) :
    let U_EM_0 := ((l_pul * ell_0) * sq i0) / 2 + ((c_pul * ell_0) * sq v0) / 2
    let U_EM_1 := ((l_pul * ell_1) * sq i1) / 2 + ((c_pul * ell_1) * sq v1) / 2
    let F_rad_EM := (l_pul * (i0 * i1)) / 2 + (c_pul * (v0 * v1)) / 2
    U_EM_0 - U_EM_1 = F_rad_EM * (ell_1 - ell_0) ∧
    (0 : F) ≤ F_rad_EM ∧
    ((i0 ≠ 0 ∨ v0 ≠ 0) → (0 : F) < F_rad_EM ∧ (0 : F) < U_EM_0 - U_EM_1) := by
  intro U_EM_0 U_EM_1 F_rad_EM
  let Phi_0 := (l_pul * ell_0) * i0
  let Q_0 := (c_pul * ell_0) * v0
  let D_mag := 2 * l_pul * (ell_0 * ell_1)
  let D_elec := 2 * c_pul * (ell_0 * ell_1)
  have hD_mag_pos : (0 : F) < D_mag :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hl) (OrderedField.mul_pos hell0 hell1)
  have hD_elec_pos : (0 : F) < D_elec :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hc) (OrderedField.mul_pos hell0 hell1)
  have hD_mag_ne : D_mag ≠ 0 := ne_of_gt hD_mag_pos
  have hD_elec_ne : D_elec ≠ 0 := ne_of_gt hD_elec_pos
  have hD_mag_split : D_mag = 2 * (l_pul * (ell_0 * ell_1)) :=
    mul_assoc 2 l_pul (ell_0 * ell_1)
  have hD_elec_split : D_elec = 2 * (c_pul * (ell_0 * ell_1)) :=
    mul_assoc 2 c_pul (ell_0 * ell_1)
  have h_flux_inv : (l_pul * ell_1) * i1 = (l_pul * ell_0) * i0 := by
    apply sub_eq_zero_iff.mp
    rw [h_faraday, h_short_mag, mul_zero]
  have h_charge_inv : (c_pul * ell_1) * v1 = (c_pul * ell_0) * v0 := by
    apply sub_eq_zero_iff.mp
    rw [h_gauss, h_open_elec, mul_zero]
  have h_f_mag_eq : (l_pul * (i0 * i1)) / 2 = sq Phi_0 / D_mag := by
    apply eq_of_mul_right_cancel hD_mag_ne
    rw [div_mul_cancel _ hD_mag_ne]
    calc ((l_pul * (i0 * i1)) / 2) * D_mag
      _ = (((l_pul * (i0 * i1)) / 2) * 2) * (l_pul * (ell_0 * ell_1)) := by
          rw [hD_mag_split,
              ← mul_assoc ((l_pul * (i0 * i1)) / 2) 2 (l_pul * (ell_0 * ell_1))]
      _ = (l_pul * (i0 * i1)) * (l_pul * (ell_0 * ell_1)) := by
          rw [div_mul_cancel _ two_ne_zero]
      _ = (l_pul * l_pul) * ((ell_0 * ell_1) * (i0 * i1)) := by
          rw [mul_mul_mul_comm l_pul (i0 * i1) l_pul (ell_0 * ell_1),
              mul_comm (i0 * i1) (ell_0 * ell_1)]
      _ = ((l_pul * ell_0) * i0) * ((l_pul * ell_1) * i1) := by
          rw [← mul_assoc (l_pul * l_pul) (ell_0 * ell_1) (i0 * i1),
              mul_mul_mul_comm l_pul l_pul ell_0 ell_1,
              mul_mul_mul_comm (l_pul * ell_0) (l_pul * ell_1) i0 i1]
      _ = sq Phi_0 := by rw [h_flux_inv]; rfl
  have h_f_elec_eq : (c_pul * (v0 * v1)) / 2 = sq Q_0 / D_elec := by
    apply eq_of_mul_right_cancel hD_elec_ne
    rw [div_mul_cancel _ hD_elec_ne]
    calc ((c_pul * (v0 * v1)) / 2) * D_elec
      _ = (((c_pul * (v0 * v1)) / 2) * 2) * (c_pul * (ell_0 * ell_1)) := by
          rw [hD_elec_split,
              ← mul_assoc ((c_pul * (v0 * v1)) / 2) 2 (c_pul * (ell_0 * ell_1))]
      _ = (c_pul * (v0 * v1)) * (c_pul * (ell_0 * ell_1)) := by
          rw [div_mul_cancel _ two_ne_zero]
      _ = (c_pul * c_pul) * ((ell_0 * ell_1) * (v0 * v1)) := by
          rw [mul_mul_mul_comm c_pul (v0 * v1) c_pul (ell_0 * ell_1),
              mul_comm (v0 * v1) (ell_0 * ell_1)]
      _ = ((c_pul * ell_0) * v0) * ((c_pul * ell_1) * v1) := by
          rw [← mul_assoc (c_pul * c_pul) (ell_0 * ell_1) (v0 * v1),
              mul_mul_mul_comm c_pul c_pul ell_0 ell_1,
              mul_mul_mul_comm (c_pul * ell_0) (c_pul * ell_1) v0 v1]
      _ = sq Q_0 := by rw [h_charge_inv]; rfl
  have h_mag_work :
      ((l_pul * ell_0) * sq i0) / 2 - ((l_pul * ell_1) * sq i1) / 2 =
        ((l_pul * (i0 * i1)) / 2) * (ell_1 - ell_0) := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    have h_rhs2 :
        (((l_pul * (i0 * i1)) / 2) * (ell_1 - ell_0)) * 2 =
          (l_pul * ell_1) * (i0 * i1) - (l_pul * ell_0) * (i0 * i1) := by
      calc (((l_pul * (i0 * i1)) / 2) * (ell_1 - ell_0)) * 2
        _ = (((l_pul * (i0 * i1)) / 2) * 2) * (ell_1 - ell_0) := by
            rw [mul_assoc _ (ell_1 - ell_0) 2, mul_comm (ell_1 - ell_0) 2,
                ← mul_assoc _ 2 (ell_1 - ell_0)]
        _ = (l_pul * (i0 * i1)) * (ell_1 - ell_0) := by rw [div_mul_cancel _ two_ne_zero]
        _ = (l_pul * (i0 * i1)) * ell_1 - (l_pul * (i0 * i1)) * ell_0 := mul_sub _ ell_1 ell_0
        _ = (l_pul * ell_1) * (i0 * i1) - (l_pul * ell_0) * (i0 * i1) := by
            rw [mul_assoc l_pul (i0 * i1) ell_1, mul_comm (i0 * i1) ell_1, ← mul_assoc l_pul ell_1 (i0 * i1),
                mul_assoc l_pul (i0 * i1) ell_0, mul_comm (i0 * i1) ell_0, ← mul_assoc l_pul ell_0 (i0 * i1)]
    have h_t1 : (l_pul * ell_1) * (i0 * i1) = (l_pul * ell_0) * sq i0 := by
      calc (l_pul * ell_1) * (i0 * i1)
        _ = i0 * ((l_pul * ell_1) * i1) := by
            rw [← mul_assoc (l_pul * ell_1) i0 i1, mul_comm (l_pul * ell_1) i0,
                mul_assoc i0 (l_pul * ell_1) i1]
        _ = i0 * ((l_pul * ell_0) * i0) := by rw [h_flux_inv]
        _ = (l_pul * ell_0) * sq i0 := by
            unfold sq
            rw [← mul_assoc i0 (l_pul * ell_0) i0, mul_comm i0 (l_pul * ell_0),
                mul_assoc (l_pul * ell_0) i0 i0]
    have h_t0 : (l_pul * ell_0) * (i0 * i1) = (l_pul * ell_1) * sq i1 := by
      calc (l_pul * ell_0) * (i0 * i1)
        _ = ((l_pul * ell_0) * i0) * i1 := (mul_assoc (l_pul * ell_0) i0 i1).symm
        _ = ((l_pul * ell_1) * i1) * i1 := by rw [← h_flux_inv]
        _ = (l_pul * ell_1) * sq i1 := mul_assoc (l_pul * ell_1) i1 i1
    rw [h_rhs2, h_t1, h_t0]
  have h_elec_work :
      ((c_pul * ell_0) * sq v0) / 2 - ((c_pul * ell_1) * sq v1) / 2 =
        ((c_pul * (v0 * v1)) / 2) * (ell_1 - ell_0) := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    have h_rhs2 :
        (((c_pul * (v0 * v1)) / 2) * (ell_1 - ell_0)) * 2 =
          (c_pul * ell_1) * (v0 * v1) - (c_pul * ell_0) * (v0 * v1) := by
      calc (((c_pul * (v0 * v1)) / 2) * (ell_1 - ell_0)) * 2
        _ = (((c_pul * (v0 * v1)) / 2) * 2) * (ell_1 - ell_0) := by
            rw [mul_assoc _ (ell_1 - ell_0) 2, mul_comm (ell_1 - ell_0) 2,
                ← mul_assoc _ 2 (ell_1 - ell_0)]
        _ = (c_pul * (v0 * v1)) * (ell_1 - ell_0) := by rw [div_mul_cancel _ two_ne_zero]
        _ = (c_pul * (v0 * v1)) * ell_1 - (c_pul * (v0 * v1)) * ell_0 := mul_sub _ ell_1 ell_0
        _ = (c_pul * ell_1) * (v0 * v1) - (c_pul * ell_0) * (v0 * v1) := by
            rw [mul_assoc c_pul (v0 * v1) ell_1, mul_comm (v0 * v1) ell_1, ← mul_assoc c_pul ell_1 (v0 * v1),
                mul_assoc c_pul (v0 * v1) ell_0, mul_comm (v0 * v1) ell_0, ← mul_assoc c_pul ell_0 (v0 * v1)]
    have h_t1 : (c_pul * ell_1) * (v0 * v1) = (c_pul * ell_0) * sq v0 := by
      calc (c_pul * ell_1) * (v0 * v1)
        _ = v0 * ((c_pul * ell_1) * v1) := by
            rw [← mul_assoc (c_pul * ell_1) v0 v1, mul_comm (c_pul * ell_1) v0,
                mul_assoc v0 (c_pul * ell_1) v1]
        _ = v0 * ((c_pul * ell_0) * v0) := by rw [h_charge_inv]
        _ = (c_pul * ell_0) * sq v0 := by
            unfold sq
            rw [← mul_assoc v0 (c_pul * ell_0) v0, mul_comm v0 (c_pul * ell_0),
                mul_assoc (c_pul * ell_0) v0 v0]
    have h_t0 : (c_pul * ell_0) * (v0 * v1) = (c_pul * ell_1) * sq v1 := by
      calc (c_pul * ell_0) * (v0 * v1)
        _ = ((c_pul * ell_0) * v0) * v1 := (mul_assoc (c_pul * ell_0) v0 v1).symm
        _ = ((c_pul * ell_1) * v1) * v1 := by rw [← h_charge_inv]
        _ = (c_pul * ell_1) * sq v1 := mul_assoc (c_pul * ell_1) v1 v1
    rw [h_rhs2, h_t1, h_t0]
  have h_work_total : U_EM_0 - U_EM_1 = F_rad_EM * (ell_1 - ell_0) := by
    show (((l_pul * ell_0) * sq i0) / 2 + ((c_pul * ell_0) * sq v0) / 2) -
           (((l_pul * ell_1) * sq i1) / 2 + ((c_pul * ell_1) * sq v1) / 2) =
         ((l_pul * (i0 * i1)) / 2 + (c_pul * (v0 * v1)) / 2) * (ell_1 - ell_0)
    rw [← sub_add_sub_comm, h_mag_work, h_elec_work, ← add_mul]
  have h_f_mag_nn : (0 : F) ≤ (l_pul * (i0 * i1)) / 2 := by
    rw [h_f_mag_eq, div_eq_mul_inv]
    exact mul_nonneg (sq_nonneg Phi_0) (le_of_lt (inv_pos hD_mag_pos))
  have h_f_elec_nn : (0 : F) ≤ (c_pul * (v0 * v1)) / 2 := by
    rw [h_f_elec_eq, div_eq_mul_inv]
    exact mul_nonneg (sq_nonneg Q_0) (le_of_lt (inv_pos hD_elec_pos))
  have h_f_total_nn : (0 : F) ≤ F_rad_EM := add_nonneg h_f_mag_nn h_f_elec_nn
  refine ⟨h_work_total, h_f_total_nn, ?_⟩
  intro h_active
  have h_f_pos : (0 : F) < F_rad_EM := by
    cases h_active with
    | inl hi0 =>
      have h_phi_ne : Phi_0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ne_of_gt hl) (ne_of_gt hell0)) hi0
      have hm_pos : (0 : F) < (l_pul * (i0 * i1)) / 2 := by
        rw [h_f_mag_eq]
        exact div_pos (sq_pos_of_ne_zero h_phi_ne) hD_mag_pos
      exact add_pos_of_pos_of_nonneg hm_pos h_f_elec_nn
    | inr hv0 =>
      have h_q_ne : Q_0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ne_of_gt hc) (ne_of_gt hell0)) hv0
      have he_pos : (0 : F) < (c_pul * (v0 * v1)) / 2 := by
        rw [h_f_elec_eq]
        exact div_pos (sq_pos_of_ne_zero h_q_ne) hD_elec_pos
      exact add_pos_of_nonneg_of_pos h_f_mag_nn he_pos
  have h_drop_pos : (0 : F) < U_EM_0 - U_EM_1 := by
    rw [h_work_total]
    exact OrderedField.mul_pos h_f_pos (sub_pos_of_lt h_expand)
  exact ⟨h_f_pos, h_drop_pos⟩

end TravellingWaveScatteringAndRadiationPressureModule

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

/-! ## Module 37: Emergent Foster's Reactance Theorem, Stored-Energy Reactance-Slope Lower Bound, & Complex-Free Quadrature Brune Positive-Real Graph Admittance -/

section FosterReactanceAndBrunePositiveRealModule

variable {F : Type u} [OrderedField F]

/-- Single lossless parallel LC tank Foster partial-fraction reactance at real radian frequency `w`:
    `X_k(w) = (2 * alpha * w) / (w_res_sq - w^2)`. -/
def fosterTankReactance (alpha w_res_sq w : F) : F :=
  (2 * alpha * w) / (w_res_sq - sq w)

/-- Canonical `N`-tank Foster partial-fraction driving-point lossless reactance:
    `X(w) = (L0 * w - C0_inv / w) + ∑_{k < N} (2 * alpha_k * w) / (w_res_sq_k - w^2)`. -/
def fosterTotalReactance (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) (w : F) : F :=
  (L0 * w - C0_inv / w) +
    finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w)

/-- Diagonal (`w1 = w2 = w`) calculus-free Foster reactance slope functional:
    `dX/dw(w) = (L0 + C0_inv / w^2) + ∑_{k < N} (2 * alpha_k * (w_res_sq_k + w^2)) / (w_res_sq_k - w^2)^2`. -/
def fosterReactanceSlope (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) (w : F) : F :=
  (L0 + C0_inv / sq w) +
    finSum N (fun k => (2 * alpha k * (w_res_sq k + sq w)) / sq (w_res_sq k - sq w))

/-- Cycle-averaged magnetic energy stored across all inverse-inductance branches `Gamma_L e`
    under cosine/sine quadrature branch voltages `(v_c, v_s)` at frequency `w`:
    `W_mag_avg = ∑_{e < E} ((Gamma_L e / w^2) * (v_c(e)^2 + v_s(e)^2)) / 4`. -/
def bruneQuadratureAvgMagEnergy {E : Nat} (Gamma_L v_c v_s : Fin E → F) (w : F) : F :=
  finSum E (fun e => ((Gamma_L e / sq w) * (sq (v_c e) + sq (v_s e))) / 4)

/-- Cycle-averaged electric energy stored across all capacitive branches `C_e e`
    under cosine/sine quadrature branch voltages `(v_c, v_s)`:
    `W_elec_avg = ∑_{e < E} (C_e e * (v_c(e)^2 + v_s(e)^2)) / 4`. -/
def bruneQuadratureAvgElecEnergy {E : Nat} (C_e v_c v_s : Fin E → F) : F :=
  finSum E (fun e => (C_e e * (sq (v_c e) + sq (v_s e))) / 4)

/-- Helper (`m37_two_mul`): `(2 : F) * a = a + a`. -/
private theorem m37_two_mul (a : F) : (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

/-- Helper (`m37_two_mul_two`): `(2 : F) * 2 = 4`. -/
private theorem m37_two_mul_two : (2 : F) * 2 = 4 := by
  show (2 : F) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, mul_one]
  rfl

/-- Helper (`m37_inv_mul`): `inv (a * b) = inv a * inv b` for `a ≠ 0`, `b ≠ 0`. -/
private theorem m37_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel hab
    _ = 1 * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

/-- Helper (`m37_add_div`): `a / c + b / c = (a + b) / c`. -/
private theorem m37_add_div (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← add_mul, ← div_eq_mul_inv]

/-- Helper (`m37_sub_div`): `a / c - b / c = (a - b) / c`. -/
private theorem m37_sub_div (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← sub_mul, ← div_eq_mul_inv]

/-- Helper (`m37_finSum_div`): `(∑_i f i) / c = ∑_i (f i / c)`. -/
theorem m37_finSum_div : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f / c = finSum n (fun i => f i / c)
  | 0, _, c => by
    show (0 : F) / c = 0
    rw [div_eq_mul_inv, zero_mul]
  | n + 1, f, c => by
    show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) / c =
         finSum n (fun i => f (castSuccFin i) / c) + f (lastFin n) / c
    rw [← m37_add_div, m37_finSum_div n]

/-- Helper (`m37_div_mul_div`): `(a / b) * (c / d) = (a * c) / (b * d)` for `b ≠ 0`, `d ≠ 0`. -/
private theorem m37_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d,
      mul_mul_mul_comm a (inv b) c (inv d), ← m37_inv_mul hb hd, ← div_eq_mul_inv]

/-- Helper (`m37_div_self`): `a / a = 1` for `a ≠ 0`. -/
private theorem m37_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

/-- Helper (`m37_div_nonneg`): `0 ≤ a / b` for `0 ≤ a` and `0 < b`. -/
private theorem m37_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Helper (`m37_ne_zero_of_mul_pos`): `0 < a * b` forces both `a ≠ 0` and `b ≠ 0`. -/
theorem m37_ne_zero_of_mul_pos {a b : F} (h : (0 : F) < a * b) : a ≠ 0 ∧ b ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro ha
    rw [ha, zero_mul] at h
    exact OrderedField.lt_irrefl 0 h
  · intro hb
    rw [hb, mul_zero] at h
    exact OrderedField.lt_irrefl 0 h

/-- Helper (`m37_sub_sub_eq_sub_add_sub`): `(a - d) - (b - c) = (a - b) + (c - d)`. -/
private theorem m37_sub_sub_eq_sub_add_sub (a d b c : F) :
    (a - d) - (b - c) = (a - b) + (c - d) := by
  calc (a - d) - (b - c)
    _ = (a + (-d)) + (-(b + (-c))) := by
        rw [sub_eq_add_neg (a - d) (b - c), sub_eq_add_neg a d, sub_eq_add_neg b c]
    _ = (a + (-d)) + ((-b) + c) := by rw [neg_add, neg_neg]
    _ = (a + (-b)) + ((-d) + c) := add_add_add_comm a (-d) (-b) c
    _ = (a - b) + (c - d) := by
        rw [add_comm (-d) c, ← sub_eq_add_neg a b, ← sub_eq_add_neg c d]

/-- Helper (`m37_sum_add_diff`): `(a + b) + (a - b) = 2 * a`. -/
private theorem m37_sum_add_diff (a b : F) : (a + b) + (a - b) = 2 * a := by
  calc (a + b) + (a - b)
    _ = (a + b) + (a + (-b)) := by rw [sub_eq_add_neg]
    _ = (a + a) + (b + (-b)) := add_add_add_comm a b a (-b)
    _ = (a + a) + 0 := by rw [add_neg_cancel]
    _ = a + a := add_zero (a + a)
    _ = 2 * a := (m37_two_mul a).symm

/-- Helper (`m37_sum_sub_diff`): `(a + b) - (a - b) = 2 * b`. -/
private theorem m37_sum_sub_diff (a b : F) : (a + b) - (a - b) = 2 * b := by
  calc (a + b) - (a - b)
    _ = (a + b) + (-(a + (-b))) := by rw [sub_eq_add_neg, sub_eq_add_neg]
    _ = (a + b) + ((-a) + b) := by rw [neg_add, neg_neg]
    _ = (a + (-a)) + (b + b) := add_add_add_comm a b (-a) b
    _ = 0 + (b + b) := by rw [add_neg_cancel]
    _ = b + b := zero_add (b + b)
    _ = 2 * b := (m37_two_mul b).symm

/-- Helper (`m37_foster_series_secant_diff`): Exact secant difference for the series `(L0 * w - C0_inv / w)` branch. -/
theorem m37_foster_series_secant_diff
    (L0 C0_inv : F) {w1 w2 : F} (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) :
    (L0 * w2 - C0_inv / w2) - (L0 * w1 - C0_inv / w1) =
      (w2 - w1) * (L0 + C0_inv / (w1 * w2)) := by
  have hw12 : w1 * w2 ≠ 0 := mul_ne_zero hw1 hw2
  have h_cap : C0_inv / w1 - C0_inv / w2 = (w2 - w1) * (C0_inv / (w1 * w2)) := by
    apply eq_of_mul_right_cancel hw12
    have h_lhs : (C0_inv / w1 - C0_inv / w2) * (w1 * w2) = (w2 - w1) * C0_inv := by
      calc (C0_inv / w1 - C0_inv / w2) * (w1 * w2)
        _ = (C0_inv / w1) * (w1 * w2) - (C0_inv / w2) * (w1 * w2) := sub_mul _ _ _
        _ = ((C0_inv / w1) * w1) * w2 - ((C0_inv / w2) * w2) * w1 := by
            rw [← mul_assoc (C0_inv / w1) w1 w2,
                mul_comm w1 w2, ← mul_assoc (C0_inv / w2) w2 w1]
        _ = C0_inv * w2 - C0_inv * w1 := by
            rw [div_mul_cancel _ hw1, div_mul_cancel _ hw2]
        _ = w2 * C0_inv - w1 * C0_inv := by
            rw [mul_comm C0_inv w2, mul_comm C0_inv w1]
        _ = (w2 - w1) * C0_inv := (sub_mul w2 w1 C0_inv).symm
    have h_rhs : ((w2 - w1) * (C0_inv / (w1 * w2))) * (w1 * w2) = (w2 - w1) * C0_inv := by
      rw [mul_assoc (w2 - w1) (C0_inv / (w1 * w2)) (w1 * w2), div_mul_cancel _ hw12]
    exact h_lhs.trans h_rhs.symm
  have h_ind : L0 * w2 - L0 * w1 = (w2 - w1) * L0 := by
    rw [mul_comm L0 w2, mul_comm L0 w1, ← sub_mul]
  calc (L0 * w2 - C0_inv / w2) - (L0 * w1 - C0_inv / w1)
    _ = (L0 * w2 - L0 * w1) + (C0_inv / w1 - C0_inv / w2) :=
        m37_sub_sub_eq_sub_add_sub _ _ _ _
    _ = (w2 - w1) * L0 + (w2 - w1) * (C0_inv / (w1 * w2)) := by rw [h_ind, h_cap]
    _ = (w2 - w1) * (L0 + C0_inv / (w1 * w2)) := (mul_add (w2 - w1) L0 _).symm

/-- Helper (`m37_foster_tank_secant_diff`): Exact secant difference for a single Foster parallel LC tank. -/
theorem m37_foster_tank_secant_diff
    (alpha w_res_sq : F) {w1 w2 : F}
    (hp1 : w_res_sq - sq w1 ≠ 0) (hp2 : w_res_sq - sq w2 ≠ 0) :
    fosterTankReactance alpha w_res_sq w2 - fosterTankReactance alpha w_res_sq w1 =
      (w2 - w1) * ((2 * alpha * (w_res_sq + w1 * w2)) /
        ((w_res_sq - sq w1) * (w_res_sq - sq w2))) := by
  unfold fosterTankReactance
  let D1 := w_res_sq - sq w1
  let D2 := w_res_sq - sq w2
  have hD : D1 * D2 ≠ 0 := mul_ne_zero hp1 hp2
  apply eq_of_mul_right_cancel hD
  have hw12 : w1 * sq w2 = w2 * (w1 * w2) := by
    unfold sq
    rw [← mul_assoc w1 w2 w2, mul_comm (w1 * w2) w2]
  have hw21 : w2 * sq w1 = w1 * (w1 * w2) := by
    unfold sq
    rw [mul_comm w2 (w1 * w1), mul_assoc w1 w1 w2]
  have h_core : w2 * D1 - w1 * D2 = (w2 - w1) * (w_res_sq + w1 * w2) := by
    calc w2 * (w_res_sq - sq w1) - w1 * (w_res_sq - sq w2)
      _ = (w2 * w_res_sq - w2 * sq w1) - (w1 * w_res_sq - w1 * sq w2) := by
          rw [mul_sub, mul_sub]
      _ = (w2 * w_res_sq - w1 * w_res_sq) + (w1 * sq w2 - w2 * sq w1) :=
          m37_sub_sub_eq_sub_add_sub _ _ _ _
      _ = (w2 - w1) * w_res_sq + (w2 * (w1 * w2) - w1 * (w1 * w2)) := by
          rw [← sub_mul w2 w1 w_res_sq, hw12, hw21]
      _ = (w2 - w1) * w_res_sq + (w2 - w1) * (w1 * w2) := by
          rw [← sub_mul w2 w1 (w1 * w2)]
      _ = (w2 - w1) * (w_res_sq + w1 * w2) := (mul_add (w2 - w1) w_res_sq (w1 * w2)).symm
  have h_lhs :
      ((2 * alpha * w2) / D2 - (2 * alpha * w1) / D1) * (D1 * D2) =
        (2 * alpha) * ((w2 - w1) * (w_res_sq + w1 * w2)) := by
    calc ((2 * alpha * w2) / D2 - (2 * alpha * w1) / D1) * (D1 * D2)
      _ = ((2 * alpha * w2) / D2) * (D1 * D2) - ((2 * alpha * w1) / D1) * (D1 * D2) :=
          sub_mul _ _ _
      _ = (((2 * alpha * w2) / D2) * D2) * D1 - (((2 * alpha * w1) / D1) * D1) * D2 := by
          rw [mul_comm D1 D2, ← mul_assoc ((2 * alpha * w2) / D2) D2 D1,
              mul_comm D2 D1, ← mul_assoc ((2 * alpha * w1) / D1) D1 D2]
      _ = (2 * alpha * w2) * D1 - (2 * alpha * w1) * D2 := by
          rw [div_mul_cancel _ hp2, div_mul_cancel _ hp1]
      _ = (2 * alpha) * (w2 * D1) - (2 * alpha) * (w1 * D2) := by
          rw [mul_assoc (2 * alpha) w2 D1, mul_assoc (2 * alpha) w1 D2]
      _ = (2 * alpha) * (w2 * D1 - w1 * D2) := (mul_sub (2 * alpha) _ _).symm
      _ = (2 * alpha) * ((w2 - w1) * (w_res_sq + w1 * w2)) := by rw [h_core]
  have h_rhs :
      ((w2 - w1) * ((2 * alpha * (w_res_sq + w1 * w2)) / (D1 * D2))) * (D1 * D2) =
        (2 * alpha) * ((w2 - w1) * (w_res_sq + w1 * w2)) := by
    calc ((w2 - w1) * ((2 * alpha * (w_res_sq + w1 * w2)) / (D1 * D2))) * (D1 * D2)
      _ = (w2 - w1) * (((2 * alpha * (w_res_sq + w1 * w2)) / (D1 * D2)) * (D1 * D2)) :=
          mul_assoc _ _ (D1 * D2)
      _ = (w2 - w1) * ((2 * alpha) * (w_res_sq + w1 * w2)) := by
          rw [div_mul_cancel _ hD]
      _ = (2 * alpha) * ((w2 - w1) * (w_res_sq + w1 * w2)) := by
          rw [← mul_assoc (w2 - w1) (2 * alpha) (w_res_sq + w1 * w2),
              mul_comm (w2 - w1) (2 * alpha),
              mul_assoc (2 * alpha) (w2 - w1) (w_res_sq + w1 * w2)]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 37.1 (`emergent_foster_secant_slope_identity`)**:
    **Exact Calculus-Free Foster Secant-Slope Identity**:
    For ANY non-zero frequencies `w1 ≠ 0`, `w2 ≠ 0` and pole-free tanks (`w_res_sq k - sq w1 ≠ 0`,
    `w_res_sq k - sq w2 ≠ 0`) over any `OrderedField F`, the finite difference of the `N`-tank
    Foster lossless reactance factors identically into `(w2 - w1)` times a symmetric rational sum:
      `X(w2) - X(w1) = (w2 - w1) * ((L0 + C0_inv / (w1 * w2)) + ∑_k (2 * alpha_k * (w_res_sq_k + w1 * w2)) / ((w_res_sq_k - w1^2) * (w_res_sq_k - w2^2)))`. -/
theorem emergent_foster_secant_slope_identity
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w1 w2 : F}
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (hp1 : ∀ k : Fin N, w_res_sq k - sq w1 ≠ 0)
    (hp2 : ∀ k : Fin N, w_res_sq k - sq w2 ≠ 0) :
    fosterTotalReactance N L0 C0_inv alpha w_res_sq w2 -
      fosterTotalReactance N L0 C0_inv alpha w_res_sq w1 =
    (w2 - w1) * ((L0 + C0_inv / (w1 * w2)) +
      finSum N (fun k =>
        (2 * alpha k * (w_res_sq k + w1 * w2)) /
          ((w_res_sq k - sq w1) * (w_res_sq k - sq w2)))) := by
  unfold fosterTotalReactance
  have h_tanks :
      finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w2) -
        finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w1) =
      (w2 - w1) * finSum N (fun k =>
        (2 * alpha k * (w_res_sq k + w1 * w2)) /
          ((w_res_sq k - sq w1) * (w_res_sq k - sq w2))) := by
    calc finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w2) -
           finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w1)
      _ = finSum N (fun k =>
            fosterTankReactance (alpha k) (w_res_sq k) w2 -
              fosterTankReactance (alpha k) (w_res_sq k) w1) :=
          (finSum_sub N _ _).symm
      _ = finSum N (fun k =>
            (w2 - w1) * ((2 * alpha k * (w_res_sq k + w1 * w2)) /
              ((w_res_sq k - sq w1) * (w_res_sq k - sq w2)))) :=
          finSum_congr (fun k => m37_foster_tank_secant_diff (alpha k) (w_res_sq k) (hp1 k) (hp2 k))
      _ = (w2 - w1) * finSum N (fun k =>
            (2 * alpha k * (w_res_sq k + w1 * w2)) /
              ((w_res_sq k - sq w1) * (w_res_sq k - sq w2))) :=
          (mul_finSum N (w2 - w1) _).symm
  calc ((L0 * w2 - C0_inv / w2) +
          finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w2)) -
         ((L0 * w1 - C0_inv / w1) +
          finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w1))
    _ = ((L0 * w2 - C0_inv / w2) - (L0 * w1 - C0_inv / w1)) +
        (finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w2) -
          finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w1)) :=
        (sub_add_sub_comm _ _ _ _).symm
    _ = (w2 - w1) * (L0 + C0_inv / (w1 * w2)) +
        (w2 - w1) * finSum N (fun k =>
          (2 * alpha k * (w_res_sq k + w1 * w2)) /
            ((w_res_sq k - sq w1) * (w_res_sq k - sq w2))) := by
        rw [m37_foster_series_secant_diff L0 C0_inv hw1 hw2, h_tanks]
    _ = (w2 - w1) * ((L0 + C0_inv / (w1 * w2)) +
          finSum N (fun k =>
            (2 * alpha k * (w_res_sq k + w1 * w2)) /
              ((w_res_sq k - sq w1) * (w_res_sq k - sq w2)))) :=
        (mul_add (w2 - w1) _ _).symm

/-- **Theorem 37.2 (`emergent_foster_reactance_strict_increasing`)**:
    **Foster's 1924 Reactance Theorem (Purely Algebraic over `OrderedField F`)**:
    On ANY pole-free positive frequency interval (`0 < w1`, `w1 < w2`, and for every tank `k`,
    `0 < (w_res_sq k - sq w1) * (w_res_sq k - sq w2)`), any passive non-trivial Foster lossless
    reactance (`0 ≤ L0`, `0 ≤ C0_inv`, `∀ k, 0 ≤ alpha k`, `∀ k, 0 < w_res_sq k`, and
    `0 < L0 ∨ 0 < C0_inv ∨ ∃ k0, 0 < alpha k0`) is **strictly monotonically increasing**:
      `fosterTotalReactance N L0 C0_inv alpha w_res_sq w1 < fosterTotalReactance N L0 C0_inv alpha w_res_sq w2`! -/
theorem emergent_foster_reactance_strict_increasing
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w1 w2 : F}
    (hw1 : (0 : F) < w1)
    (h12 : w1 < w2)
    (hpole : ∀ k : Fin N, (0 : F) < (w_res_sq k - sq w1) * (w_res_sq k - sq w2))
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) < w_res_sq k)
    (h_active : (0 : F) < L0 ∨ (0 : F) < C0_inv ∨ ∃ k0 : Fin N, (0 : F) < alpha k0) :
    fosterTotalReactance N L0 C0_inv alpha w_res_sq w1 <
      fosterTotalReactance N L0 C0_inv alpha w_res_sq w2 := by
  have hw2 : (0 : F) < w2 := OrderedField.lt_trans hw1 h12
  have hw1_ne : w1 ≠ 0 := ne_of_gt hw1
  have hw2_ne : w2 ≠ 0 := ne_of_gt hw2
  have hw12_pos : (0 : F) < w1 * w2 := OrderedField.mul_pos hw1 hw2
  have hp1 : ∀ k : Fin N, w_res_sq k - sq w1 ≠ 0 :=
    fun k => (m37_ne_zero_of_mul_pos (hpole k)).1
  have hp2 : ∀ k : Fin N, w_res_sq k - sq w2 ≠ 0 :=
    fun k => (m37_ne_zero_of_mul_pos (hpole k)).2
  apply lt_of_sub_pos
  rw [emergent_foster_secant_slope_identity N L0 C0_inv alpha w_res_sq hw1_ne hw2_ne hp1 hp2]
  apply OrderedField.mul_pos (sub_pos_of_lt h12)
  have hC_nn : (0 : F) ≤ C0_inv / (w1 * w2) := m37_div_nonneg hC0 hw12_pos
  have h_series_nn : (0 : F) ≤ L0 + C0_inv / (w1 * w2) := add_nonneg hL0 hC_nn
  let tankTerm : Fin N → F := fun k =>
    (2 * alpha k * (w_res_sq k + w1 * w2)) /
      ((w_res_sq k - sq w1) * (w_res_sq k - sq w2))
  have h_tank_nn : ∀ k : Fin N, (0 : F) ≤ tankTerm k := by
    intro k
    have h2a_nn : (0 : F) ≤ 2 * alpha k := mul_nonneg (le_of_lt two_pos) (halpha k)
    have hfreq_pos : (0 : F) < w_res_sq k + w1 * w2 := add_pos (hw_res k) hw12_pos
    exact m37_div_nonneg (mul_nonneg h2a_nn (le_of_lt hfreq_pos)) (hpole k)
  have h_sum_nn : (0 : F) ≤ finSum N tankTerm := finSum_nonneg N tankTerm h_tank_nn
  cases h_active with
  | inl hL_pos =>
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hL_pos hC_nn) h_sum_nn
  | inr h_rest =>
    cases h_rest with
    | inl hC_pos =>
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos hL0 (div_pos hC_pos hw12_pos)) h_sum_nn
    | inr h_tank_act =>
      cases h_tank_act with
      | intro k0 hk0 =>
        have hk0_pos : (0 : F) < tankTerm k0 := by
          have h2a_pos : (0 : F) < 2 * alpha k0 := OrderedField.mul_pos two_pos hk0
          have hfreq_pos : (0 : F) < w_res_sq k0 + w1 * w2 := add_pos (hw_res k0) hw12_pos
          exact div_pos (OrderedField.mul_pos h2a_pos hfreq_pos) (hpole k0)
        exact add_pos_of_nonneg_of_pos h_series_nn
          (finSum_pos_of_pos_at N tankTerm h_tank_nn k0 hk0_pos)

/-- Helper (`m37_sq_lt_sq`): `0 < a` and `a < b` imply `sq a < sq b`. -/
private theorem m37_sq_lt_sq {a b : F} (ha : (0 : F) < a) (hab : a < b) : sq a < sq b := by
  unfold sq
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  exact OrderedField.lt_trans
    (mul_lt_mul_of_pos_left hab ha)
    (mul_lt_mul_of_pos_right hab hb)

/-- Helper (`m37_between_of_mul_sub_nonpos`): If `x < y`, `(p - x) * (p - y) ≤ 0`, `p - x ≠ 0`,
    and `p - y ≠ 0`, then `p` lies strictly between `x` and `y` (`x < p ∧ p < y`). -/
theorem m37_between_of_mul_sub_nonpos {p x y : F}
    (hxy : x < y)
    (hprod : (p - x) * (p - y) ≤ 0)
    (hpx : p - x ≠ 0)
    (hpy : p - y ≠ 0) :
    x < p ∧ p < y := by
  have hnot_pos : ¬ ((0 : F) < (p - x) * (p - y)) := hyst_not_lt_iff_le.mpr hprod
  refine ⟨?_, ?_⟩
  · cases OrderedField.lt_trichotomy x p with
    | inl hlt => exact hlt
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hpx (sub_eq_zero_iff.mpr heq.symm))
      | inr hgt =>
        have hpy_lt : p < y := OrderedField.lt_trans hgt hxy
        have h1 : (0 : F) < -(p - x) := by
          rw [neg_sub]
          exact sub_pos_of_lt hgt
        have h2 : (0 : F) < -(p - y) := by
          rw [neg_sub]
          exact sub_pos_of_lt hpy_lt
        have hm : (0 : F) < (-(p - x)) * (-(p - y)) := OrderedField.mul_pos h1 h2
        rw [neg_mul_neg] at hm
        exact False.elim (hnot_pos hm)
  · cases OrderedField.lt_trichotomy p y with
    | inl hlt => exact hlt
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hpy (sub_eq_zero_iff.mpr heq))
      | inr hgt =>
        have hxp_lt : x < p := OrderedField.lt_trans hxy hgt
        have hm : (0 : F) < (p - x) * (p - y) :=
          OrderedField.mul_pos (sub_pos_of_lt hxp_lt) (sub_pos_of_lt hgt)
        exact False.elim (hnot_pos hm)

/-- Helper (`m37_fin_all_pos_or_exists_nonpos`): Purely constructive `Fin n` dichotomy using
    `OrderedField.lt_trichotomy` (zero `Classical.choice`, zero `DecidableRel`). -/
theorem m37_fin_all_pos_or_exists_nonpos :
    ∀ (n : Nat) (f : Fin n → F),
      (∀ k : Fin n, (0 : F) < f k) ∨ (∃ k0 : Fin n, f k0 ≤ 0)
  | 0, _ => Or.inl (fun k => False.elim (by cases k.isLt))
  | n + 1, f => by
    cases m37_fin_all_pos_or_exists_nonpos n (fun i => f (castSuccFin i)) with
    | inr hex =>
      cases hex with
      | intro w hw => exact Or.inr ⟨castSuccFin w, hw⟩
    | inl hall =>
      cases OrderedField.lt_trichotomy 0 (f (lastFin n)) with
      | inl hpos =>
        apply Or.inl
        intro k
        cases lt_or_eq_of_lt_succ k.isLt with
        | inl hlt =>
          let w : Fin n := ⟨k.val, hlt⟩
          have hk : k = castSuccFin w := fin_eq_of_val_eq rfl
          rw [hk]
          exact hall w
        | inr heq =>
          have hk : k = lastFin n := fin_eq_of_val_eq heq
          rw [hk]
          exact hpos
      | inr hrest =>
        cases hrest with
        | inl heq =>
          apply Or.inr
          refine ⟨lastFin n, ?_⟩
          rw [← heq]
          exact le_refl 0
        | inr hneg =>
          exact Or.inr ⟨lastFin n, le_of_lt hneg⟩

/-- **Theorem 37.3 (`emergent_foster_pole_zero_alternation`)**:
    **Constructive Foster Pole-Zero Uniqueness & Strict Interleaving Theorem**:
    For any passive non-trivial Foster lossless reactance (`0 ≤ L0`, `0 ≤ C0_inv`,
    `∀ k, 0 ≤ alpha k`, `∀ k, 0 < w_res_sq k`, `0 < L0 ∨ 0 < C0_inv ∨ ∃ k0, 0 < alpha k0`):
    1. **At Most One Zero Between Poles**: On any pole-free positive interval
       (`∀ k, 0 < (w_res_sq k - sq z1) * (w_res_sq k - sq z2)`), `X(z1) = 0` and `X(z2) = 0`
       (`0 < z1`, `0 < z2`) imply `z1 = z2`.
    2. **Strict Resonant Pole Between Any Two Positive Zeros**: Between ANY two distinct positive
       zeros `0 < z1 < z2` (`X(z1) = 0`, `X(z2) = 0`, away from poles `w_res_sq k - sq z1 ≠ 0`,
       `w_res_sq k - sq z2 ≠ 0`), there constructively exists a resonant tank `k0 : Fin N`
       strictly separating the two zeros: `sq z1 < w_res_sq k0 ∧ w_res_sq k0 < sq z2`! -/
theorem emergent_foster_pole_zero_alternation
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F)
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) < w_res_sq k)
    (h_active : (0 : F) < L0 ∨ (0 : F) < C0_inv ∨ ∃ k0 : Fin N, (0 : F) < alpha k0) :
    (∀ z1 z2 : F,
      (0 : F) < z1 → (0 : F) < z2 →
      (∀ k : Fin N, (0 : F) < (w_res_sq k - sq z1) * (w_res_sq k - sq z2)) →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z1 = 0 →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z2 = 0 →
      z1 = z2) ∧
    (∀ z1 z2 : F,
      (0 : F) < z1 → z1 < z2 →
      (∀ k : Fin N, w_res_sq k - sq z1 ≠ 0) →
      (∀ k : Fin N, w_res_sq k - sq z2 ≠ 0) →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z1 = 0 →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z2 = 0 →
      ∃ k0 : Fin N, sq z1 < w_res_sq k0 ∧ w_res_sq k0 < sq z2) := by
  refine ⟨?_, ?_⟩
  · intro z1 z2 hz1 hz2 hpole hXz1 hXz2
    cases OrderedField.lt_trichotomy z1 z2 with
    | inl h12 =>
      have hlt := emergent_foster_reactance_strict_increasing
        N L0 C0_inv alpha w_res_sq hz1 h12 hpole hL0 hC0 halpha hw_res h_active
      rw [hXz1, hXz2] at hlt
      exact False.elim (OrderedField.lt_irrefl 0 hlt)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr h21 =>
        have hpole_symm : ∀ k : Fin N, (0 : F) < (w_res_sq k - sq z2) * (w_res_sq k - sq z1) := by
          intro k
          rw [mul_comm]
          exact hpole k
        have hlt := emergent_foster_reactance_strict_increasing
          N L0 C0_inv alpha w_res_sq hz2 h21 hpole_symm hL0 hC0 halpha hw_res h_active
        rw [hXz2, hXz1] at hlt
        exact False.elim (OrderedField.lt_irrefl 0 hlt)
  · intro z1 z2 hz1 h12 hp1 hp2 hXz1 hXz2
    cases m37_fin_all_pos_or_exists_nonpos N
        (fun k => (w_res_sq k - sq z1) * (w_res_sq k - sq z2)) with
    | inl hall_pos =>
      have hlt := emergent_foster_reactance_strict_increasing
        N L0 C0_inv alpha w_res_sq hz1 h12 hall_pos hL0 hC0 halpha hw_res h_active
      rw [hXz1, hXz2] at hlt
      exact False.elim (OrderedField.lt_irrefl 0 hlt)
    | inr hex_nonpos =>
      cases hex_nonpos with
      | intro k0 hk0_np =>
        exact ⟨k0, m37_between_of_mul_sub_nonpos (m37_sq_lt_sq hz1 h12) hk0_np (hp1 k0) (hp2 k0)⟩

/-- Helper (`m37_foster_series_div_freq`): `(L0 * w - C0_inv / w) / w = L0 - C0_inv / sq w` for `w ≠ 0`. -/
theorem m37_foster_series_div_freq (L0 C0_inv : F) {w : F} (hw : w ≠ 0) :
    (L0 * w - C0_inv / w) / w = L0 - C0_inv / sq w := by
  have h_cap : (C0_inv / w) / w = C0_inv / sq w := by
    unfold sq
    rw [div_eq_mul_inv C0_inv w, div_eq_mul_inv _ w,
        mul_assoc C0_inv (inv w) (inv w), ← m37_inv_mul hw hw, ← div_eq_mul_inv]
  rw [← m37_sub_div, mul_div_cancel_right L0 hw, h_cap]

/-- Helper (`m37_foster_tank_div_freq`): `fosterTankReactance alpha w_res_sq w / w =
    (2 * alpha * (w_res_sq - sq w)) / sq (w_res_sq - sq w)` for `w ≠ 0` and `w_res_sq - sq w ≠ 0`. -/
theorem m37_foster_tank_div_freq (alpha w_res_sq : F) {w : F}
    (hw : w ≠ 0) (hp : w_res_sq - sq w ≠ 0) :
    fosterTankReactance alpha w_res_sq w / w =
      (2 * alpha * (w_res_sq - sq w)) / sq (w_res_sq - sq w) := by
  unfold fosterTankReactance
  let D := w_res_sq - sq w
  have hsqD : sq D ≠ 0 := mul_ne_zero hp hp
  have hdenom : w * sq D ≠ 0 := mul_ne_zero hw hsqD
  apply eq_of_mul_right_cancel hdenom
  have h_lhs : (((2 * alpha * w) / D) / w) * (w * sq D) = (2 * alpha * w) * D := by
    calc (((2 * alpha * w) / D) / w) * (w * sq D)
      _ = ((((2 * alpha * w) / D) / w) * w) * (D * D) := by
          unfold sq
          rw [← mul_assoc (((2 * alpha * w) / D) / w) w (D * D)]
      _ = (((2 * alpha * w) / D) * D) * D := by
          rw [div_mul_cancel _ hw, ← mul_assoc ((2 * alpha * w) / D) D D]
      _ = (2 * alpha * w) * D := by rw [div_mul_cancel _ hp]
  have h_rhs : ((2 * alpha * D) / sq D) * (w * sq D) = (2 * alpha * w) * D := by
    calc ((2 * alpha * D) / sq D) * (w * sq D)
      _ = (((2 * alpha * D) / sq D) * sq D) * w := by
          rw [mul_comm w (sq D), ← mul_assoc ((2 * alpha * D) / sq D) (sq D) w]
      _ = (2 * alpha * D) * w := by rw [div_mul_cancel _ hsqD]
      _ = (2 * alpha * w) * D := by
          rw [mul_assoc (2 * alpha) D w, mul_comm D w, ← mul_assoc (2 * alpha) w D]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 37.4 (`emergent_foster_slope_exceeds_abs_secant`)**:
    **Membraneless GF5 Vortex Stronger Stored-Energy Reactance-Slope Theorem (`|X(w) / w| ≤ dX/dw`)**:
    Evaluating the diagonal slope functional at `w1 = w2 = w > 0`,
      `dX_dw := (L0 + C0_inv / sq w) + ∑_k (2 * alpha_k * (w_res_sq_k + sq w)) / sq (w_res_sq_k - sq w)`,
    over ANY `OrderedField F` (ZERO derivatives, ZERO complex numbers!):
    1. **Exact Electric Stored-Energy Identity (`dX/dw - X(w)/w ∝ W_elec`)**:
       `dX_dw - X(w) / w = 2 * (C0_inv / sq w) + ∑_k (4 * alpha_k * sq w) / sq (w_res_sq_k - sq w)`,
    2. **Exact Magnetic Stored-Energy Identity (`dX/dw + X(w)/w ∝ W_mag`)**:
       `dX_dw + X(w) / w = 2 * L0 + ∑_k (4 * alpha_k * w_res_sq_k) / sq (w_res_sq_k - sq w)`,
    3. **Universal Energy-Slope Bounds**:
       `0 ≤ dX_dw - X(w) / w` AND `0 ≤ dX_dw + X(w) / w` (equivalently `-dX_dw ≤ X(w) / w ≤ dX_dw`),
    4. **Strict Energy-Slope Dominance (`|X(w) / w| < dX/dw`)**:
       Whenever BOTH inductive storage (`0 < L0 ∨ ∃ k0, 0 < alpha k0 ∧ 0 < w_res_sq k0`) AND
       capacitive storage (`0 < C0_inv ∨ ∃ k1, 0 < alpha k1`) are active, BOTH
       `0 < dX_dw - X(w) / w` AND `0 < dX_dw + X(w) / w` (`-dX_dw < X(w) / w < dX_dw`) hold strictly! -/
theorem emergent_foster_slope_exceeds_abs_secant
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w : F}
    (hw : (0 : F) < w)
    (hp : ∀ k : Fin N, w_res_sq k - sq w ≠ 0)
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) ≤ w_res_sq k) :
    let dX_dw :=
      (L0 + C0_inv / sq w) +
        finSum N (fun k => (2 * alpha k * (w_res_sq k + sq w)) / sq (w_res_sq k - sq w))
    let X_w := fosterTotalReactance N L0 C0_inv alpha w_res_sq w
    (dX_dw - X_w / w =
      2 * (C0_inv / sq w) +
        finSum N (fun k => (4 * alpha k * sq w) / sq (w_res_sq k - sq w))) ∧
    (dX_dw + X_w / w =
      2 * L0 +
        finSum N (fun k => (4 * alpha k * w_res_sq k) / sq (w_res_sq k - sq w))) ∧
    ((0 : F) ≤ dX_dw - X_w / w) ∧
    ((0 : F) ≤ dX_dw + X_w / w) ∧
    (-dX_dw ≤ X_w / w ∧ X_w / w ≤ dX_dw) ∧
    ((((0 : F) < L0 ∨ ∃ k0 : Fin N, (0 : F) < alpha k0 ∧ (0 : F) < w_res_sq k0) ∧
      ((0 : F) < C0_inv ∨ ∃ k1 : Fin N, (0 : F) < alpha k1)) →
      ((0 : F) < dX_dw - X_w / w ∧
       (0 : F) < dX_dw + X_w / w ∧
       -dX_dw < X_w / w ∧
       X_w / w < dX_dw)) := by
  intro dX_dw X_w
  have hw_ne : w ≠ 0 := ne_of_gt hw
  have hsqw_pos : (0 : F) < sq w := sq_pos_of_ne_zero hw_ne
  have h_Xw_div :
      X_w / w =
        (L0 - C0_inv / sq w) +
          finSum N (fun k => (2 * alpha k * (w_res_sq k - sq w)) / sq (w_res_sq k - sq w)) := by
    unfold X_w fosterTotalReactance
    rw [← m37_add_div, m37_foster_series_div_freq L0 C0_inv hw_ne, m37_finSum_div]
    have h_tanks_div :
        finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w / w) =
          finSum N (fun k => (2 * alpha k * (w_res_sq k - sq w)) / sq (w_res_sq k - sq w)) :=
      finSum_congr (fun k => m37_foster_tank_div_freq (alpha k) (w_res_sq k) hw_ne (hp k))
    rw [h_tanks_div]
  have h_4a : ∀ a b : F, (2 * a) * (2 * b) = 4 * a * b := by
    intro a b
    calc (2 * a) * (2 * b)
      _ = (2 * 2) * (a * b) := mul_mul_mul_comm 2 a 2 b
      _ = 4 * (a * b) := by rw [m37_two_mul_two]
      _ = 4 * a * b := (mul_assoc 4 a b).symm
  have h_diff_id :
      dX_dw - X_w / w =
        2 * (C0_inv / sq w) +
          finSum N (fun k => (4 * alpha k * sq w) / sq (w_res_sq k - sq w)) := by
    unfold dX_dw
    rw [h_Xw_div, ← sub_add_sub_comm, m37_sum_sub_diff L0 (C0_inv / sq w), ← finSum_sub]
    have h_tank_diff :
        finSum N (fun k =>
          (2 * alpha k * (w_res_sq k + sq w)) / sq (w_res_sq k - sq w) -
          (2 * alpha k * (w_res_sq k - sq w)) / sq (w_res_sq k - sq w)) =
        finSum N (fun k => (4 * alpha k * sq w) / sq (w_res_sq k - sq w)) := by
      apply finSum_congr
      intro k
      rw [m37_sub_div, ← mul_sub (2 * alpha k), m37_sum_sub_diff (w_res_sq k) (sq w),
          h_4a (alpha k) (sq w)]
    rw [h_tank_diff]
  have h_sum_id :
      dX_dw + X_w / w =
        2 * L0 +
          finSum N (fun k => (4 * alpha k * w_res_sq k) / sq (w_res_sq k - sq w)) := by
    unfold dX_dw
    rw [h_Xw_div, add_add_add_comm, m37_sum_add_diff L0 (C0_inv / sq w), ← finSum_add]
    have h_tank_sum :
        finSum N (fun k =>
          (2 * alpha k * (w_res_sq k + sq w)) / sq (w_res_sq k - sq w) +
          (2 * alpha k * (w_res_sq k - sq w)) / sq (w_res_sq k - sq w)) =
        finSum N (fun k => (4 * alpha k * w_res_sq k) / sq (w_res_sq k - sq w)) := by
      apply finSum_congr
      intro k
      rw [m37_add_div, ← mul_add (2 * alpha k), m37_sum_add_diff (w_res_sq k) (sq w),
          h_4a (alpha k) (w_res_sq k)]
    rw [h_tank_sum]
  let elecTank : Fin N → F := fun k => (4 * alpha k * sq w) / sq (w_res_sq k - sq w)
  let magTank : Fin N → F := fun k => (4 * alpha k * w_res_sq k) / sq (w_res_sq k - sq w)
  have h_elec_tank_nn : ∀ k : Fin N, (0 : F) ≤ elecTank k := by
    intro k
    exact m37_div_nonneg
      (mul_nonneg (mul_nonneg (le_of_lt four_pos) (halpha k)) (le_of_lt hsqw_pos))
      (sq_pos_of_ne_zero (hp k))
  have h_mag_tank_nn : ∀ k : Fin N, (0 : F) ≤ magTank k := by
    intro k
    exact m37_div_nonneg
      (mul_nonneg (mul_nonneg (le_of_lt four_pos) (halpha k)) (hw_res k))
      (sq_pos_of_ne_zero (hp k))
  have h_diff_nn : (0 : F) ≤ dX_dw - X_w / w := by
    rw [h_diff_id]
    exact add_nonneg
      (mul_nonneg (le_of_lt two_pos) (m37_div_nonneg hC0 hsqw_pos))
      (finSum_nonneg N elecTank h_elec_tank_nn)
  have h_sum_nn : (0 : F) ≤ dX_dw + X_w / w := by
    rw [h_sum_id]
    exact add_nonneg
      (mul_nonneg (le_of_lt two_pos) hL0)
      (finSum_nonneg N magTank h_mag_tank_nn)
  have h_sub_neg_eq : (X_w / w) - (-dX_dw) = dX_dw + X_w / w := by
    rw [sub_eq_add_neg, neg_neg, add_comm]
  have h_low_le : -dX_dw ≤ X_w / w := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_sub_neg_eq]
    exact h_sum_nn
  have h_up_le : X_w / w ≤ dX_dw := hyst_sub_nonneg_iff.mp h_diff_nn
  refine ⟨h_diff_id, h_sum_id, h_diff_nn, h_sum_nn, ⟨h_low_le, h_up_le⟩, ?_⟩
  intro h_both
  have h_sum_pos : (0 : F) < dX_dw + X_w / w := by
    rw [h_sum_id]
    cases h_both.1 with
    | inl hL_pos =>
      exact add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos two_pos hL_pos)
        (finSum_nonneg N magTank h_mag_tank_nn)
    | inr h_mag_k =>
      cases h_mag_k with
      | intro k0 hk0 =>
        have hk0_pos : (0 : F) < magTank k0 :=
          div_pos
            (OrderedField.mul_pos (OrderedField.mul_pos four_pos hk0.1) hk0.2)
            (sq_pos_of_ne_zero (hp k0))
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (le_of_lt two_pos) hL0)
          (finSum_pos_of_pos_at N magTank h_mag_tank_nn k0 hk0_pos)
  have h_diff_pos : (0 : F) < dX_dw - X_w / w := by
    rw [h_diff_id]
    cases h_both.2 with
    | inl hC_pos =>
      exact add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos two_pos (div_pos hC_pos hsqw_pos))
        (finSum_nonneg N elecTank h_elec_tank_nn)
    | inr h_elec_k =>
      cases h_elec_k with
      | intro k1 hk1 =>
        have hk1_pos : (0 : F) < elecTank k1 :=
          div_pos
            (OrderedField.mul_pos (OrderedField.mul_pos four_pos hk1) hsqw_pos)
            (sq_pos_of_ne_zero (hp k1))
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (le_of_lt two_pos) (m37_div_nonneg hC0 hsqw_pos))
          (finSum_pos_of_pos_at N elecTank h_elec_tank_nn k1 hk1_pos)
  have h_low_lt : -dX_dw < X_w / w := by
    apply lt_of_sub_pos
    rw [h_sub_neg_eq]
    exact h_sum_pos
  have h_up_lt : X_w / w < dX_dw := lt_of_sub_pos h_diff_pos
  exact ⟨h_diff_pos, h_sum_pos, h_low_lt, h_up_lt⟩

/-- Helper (`m37_absF_lt_iff`): `absF x < c ↔ (-c < x ∧ x < c)` constructively via `[DecidableRel]`. -/
private theorem m37_absF_lt_iff [DecidableRel (fun a b : F => a < b)] (x c : F) :
    absF x < c ↔ (-c < x ∧ x < c) := by
  constructor
  · intro h
    unfold absF at h
    by_cases hlt : x < 0
    · rw [if_pos hlt] at h
      have h_low : -c < x := by
        apply lt_of_sub_pos
        have hid : x - (-c) = c - (-x) := by
          rw [sub_eq_add_neg x (-c), neg_neg, add_comm x c,
              sub_eq_add_neg c (-x), neg_neg]
        rw [hid]
        exact sub_pos_of_lt h
      have hc_pos : (0 : F) < c := OrderedField.lt_trans (neg_pos_of_neg hlt) h
      exact ⟨h_low, OrderedField.lt_trans hlt hc_pos⟩
    · rw [if_neg hlt] at h
      have hx_nn : (0 : F) ≤ x := hyst_not_lt_iff_le.mp hlt
      have hc_pos : (0 : F) < c := by
        cases (le_iff_lt_or_eq 0 x).mp hx_nn with
        | inl hx_pos => exact OrderedField.lt_trans hx_pos h
        | inr hx_zero =>
          rw [← hx_zero] at h
          exact h
      have h_nc_neg : -c < 0 := by
        apply lt_of_sub_pos
        rw [sub_eq_add_neg 0 (-c), zero_add, neg_neg]
        exact hc_pos
      have h_low : -c < x := by
        cases (le_iff_lt_or_eq 0 x).mp hx_nn with
        | inl hx_pos => exact OrderedField.lt_trans h_nc_neg hx_pos
        | inr hx_zero =>
          rw [← hx_zero]
          exact h_nc_neg
      exact ⟨h_low, h⟩
  · intro h
    unfold absF
    by_cases hlt : x < 0
    · rw [if_pos hlt]
      apply lt_of_sub_pos
      have hid : c - (-x) = x - (-c) := by
        rw [sub_eq_add_neg c (-x), neg_neg, add_comm c x,
            sub_eq_add_neg x (-c), neg_neg]
      rw [hid]
      exact sub_pos_of_lt h.1
    · rw [if_neg hlt]
      exact h.2

/-- **Theorem 37.5 (`emergent_foster_absF_reactance_over_freq_le_slope`)**:
    Constructive `absF` Stored-Energy Reactance-Slope Bound (`|X(w) / w| ≤ dX/dw`, and strict
    `|X(w) / w| < dX/dw` whenever both inductive and capacitive energy storage are active). -/
theorem emergent_foster_absF_reactance_over_freq_le_slope
    [DecidableRel (fun a b : F => a < b)]
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w : F}
    (hw : (0 : F) < w)
    (hp : ∀ k : Fin N, w_res_sq k - sq w ≠ 0)
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) ≤ w_res_sq k) :
    let dX_dw := fosterReactanceSlope N L0 C0_inv alpha w_res_sq w
    let X_w := fosterTotalReactance N L0 C0_inv alpha w_res_sq w
    absF (X_w / w) ≤ dX_dw ∧
    ((((0 : F) < L0 ∨ ∃ k0 : Fin N, (0 : F) < alpha k0 ∧ (0 : F) < w_res_sq k0) ∧
      ((0 : F) < C0_inv ∨ ∃ k1 : Fin N, (0 : F) < alpha k1)) →
      absF (X_w / w) < dX_dw) := by
  intro dX_dw X_w
  unfold dX_dw fosterReactanceSlope X_w
  have h_core := emergent_foster_slope_exceeds_abs_secant
    N L0 C0_inv alpha w_res_sq hw hp hL0 hC0 halpha hw_res
  refine ⟨(absF_le_iff _ _).mpr h_core.2.2.2.2.1, ?_⟩
  intro h_both
  have h_str := h_core.2.2.2.2.2 h_both
  exact (m37_absF_lt_iff _ _).mpr ⟨h_str.2.2.1, h_str.2.2.2⟩

/-- Helper (`m37_brune_branch_real_power`): Exact quadrature branch dissipation cancellation:
    `vc * (g * vc - bc * vs + bl * vs) + vs * (g * vs + bc * vc - bl * vc) = g * (sq vc + sq vs)`. -/
theorem m37_brune_branch_real_power (g bc bl vc vs : F) :
    vc * (g * vc - bc * vs + bl * vs) + vs * (g * vs + bc * vc - bl * vc) =
      g * (sq vc + sq vs) := by
  have h_ic : g * vc - bc * vs + bl * vs = g * vc + (bl - bc) * vs := by
    calc (g * vc - bc * vs) + bl * vs
      _ = (g * vc + (-(bc * vs))) + bl * vs := by rw [sub_eq_add_neg]
      _ = g * vc + ((-(bc * vs)) + bl * vs) := add_assoc (g * vc) (-(bc * vs)) (bl * vs)
      _ = g * vc + (bl * vs - bc * vs) := by
          rw [add_comm (-(bc * vs)) (bl * vs), ← sub_eq_add_neg]
      _ = g * vc + (bl - bc) * vs := by rw [← sub_mul]
  have h_is : g * vs + bc * vc - bl * vc = g * vs - (bl - bc) * vc := by
    calc (g * vs + bc * vc) - bl * vc
      _ = (g * vs + bc * vc) + (-(bl * vc)) := sub_eq_add_neg _ _
      _ = g * vs + (bc * vc - bl * vc) := by
          rw [add_assoc (g * vs) (bc * vc) (-(bl * vc)), ← sub_eq_add_neg]
      _ = g * vs + (-(bl * vc - bc * vc)) := by rw [neg_sub]
      _ = g * vs - (bl - bc) * vc := by rw [← sub_mul, ← sub_eq_add_neg]
  let b := bl - bc
  have h_cross : vc * (b * vs) = vs * (b * vc) := by
    calc vc * (b * vs)
      _ = (vc * b) * vs := (mul_assoc vc b vs).symm
      _ = vs * (vc * b) := mul_comm (vc * b) vs
      _ = vs * (b * vc) := by rw [mul_comm vc b]
  have h_gc : vc * (g * vc) = g * sq vc := by
    unfold sq
    rw [← mul_assoc vc g vc, mul_comm vc g, mul_assoc g vc vc]
  have h_gs : vs * (g * vs) = g * sq vs := by
    unfold sq
    rw [← mul_assoc vs g vs, mul_comm vs g, mul_assoc g vs vs]
  rw [h_ic, h_is]
  calc vc * (g * vc + b * vs) + vs * (g * vs - b * vc)
    _ = (vc * (g * vc) + vc * (b * vs)) + (vs * (g * vs) - vs * (b * vc)) := by
        rw [mul_add, mul_sub]
    _ = (g * sq vc + vs * (b * vc)) + (g * sq vs + (-(vs * (b * vc)))) := by
        rw [h_gc, h_gs, h_cross, sub_eq_add_neg]
    _ = (g * sq vc + g * sq vs) + (vs * (b * vc) + (-(vs * (b * vc)))) :=
        add_add_add_comm _ _ _ _
    _ = (g * sq vc + g * sq vs) + 0 := by rw [add_neg_cancel]
    _ = g * sq vc + g * sq vs := add_zero _
    _ = g * (sq vc + sq vs) := (mul_add g (sq vc) (sq vs)).symm

/-- Helper (`m37_brune_branch_reactive_power`): Exact quadrature branch reactive power decomposition:
    `vs * (g * vc - bc * vs + bl * vs) - vc * (g * vs + bc * vc - bl * vc) =
      bl * (sq vc + sq vs) - bc * (sq vc + sq vs)`. -/
theorem m37_brune_branch_reactive_power (g bc bl vc vs : F) :
    vs * (g * vc - bc * vs + bl * vs) - vc * (g * vs + bc * vc - bl * vc) =
      bl * (sq vc + sq vs) - bc * (sq vc + sq vs) := by
  have h_ic : g * vc - bc * vs + bl * vs = g * vc + (bl - bc) * vs := by
    calc (g * vc - bc * vs) + bl * vs
      _ = (g * vc + (-(bc * vs))) + bl * vs := by rw [sub_eq_add_neg]
      _ = g * vc + ((-(bc * vs)) + bl * vs) := add_assoc (g * vc) (-(bc * vs)) (bl * vs)
      _ = g * vc + (bl * vs - bc * vs) := by
          rw [add_comm (-(bc * vs)) (bl * vs), ← sub_eq_add_neg]
      _ = g * vc + (bl - bc) * vs := by rw [← sub_mul]
  have h_is : g * vs + bc * vc - bl * vc = g * vs - (bl - bc) * vc := by
    calc (g * vs + bc * vc) - bl * vc
      _ = (g * vs + bc * vc) + (-(bl * vc)) := sub_eq_add_neg _ _
      _ = g * vs + (bc * vc - bl * vc) := by
          rw [add_assoc (g * vs) (bc * vc) (-(bl * vc)), ← sub_eq_add_neg]
      _ = g * vs + (-(bl * vc - bc * vc)) := by rw [neg_sub]
      _ = g * vs - (bl - bc) * vc := by rw [← sub_mul, ← sub_eq_add_neg]
  let b := bl - bc
  have h_cross : vs * (g * vc) = vc * (g * vs) := by
    calc vs * (g * vc)
      _ = (vs * g) * vc := (mul_assoc vs g vc).symm
      _ = vc * (vs * g) := mul_comm (vs * g) vc
      _ = vc * (g * vs) := by rw [mul_comm vs g]
  have h_bs : vs * (b * vs) = b * sq vs := by
    unfold sq
    rw [← mul_assoc vs b vs, mul_comm vs b, mul_assoc b vs vs]
  have h_bc : vc * (b * vc) = b * sq vc := by
    unfold sq
    rw [← mul_assoc vc b vc, mul_comm vc b, mul_assoc b vc vc]
  rw [h_ic, h_is]
  calc vs * (g * vc + b * vs) - vc * (g * vs - b * vc)
    _ = (vs * (g * vc) + vs * (b * vs)) - (vc * (g * vs) - vc * (b * vc)) := by
        rw [mul_add, mul_sub]
    _ = (vc * (g * vs) + b * sq vs) + (-(vc * (g * vs) + (-(b * sq vc)))) := by
        rw [h_cross, h_bs, h_bc, sub_eq_add_neg, sub_eq_add_neg]
    _ = (vc * (g * vs) + b * sq vs) + ((-(vc * (g * vs))) + b * sq vc) := by
        rw [neg_add, neg_neg]
    _ = (vc * (g * vs) + (-(vc * (g * vs)))) + (b * sq vs + b * sq vc) :=
        add_add_add_comm _ _ _ _
    _ = 0 + (b * sq vc + b * sq vs) := by
        rw [add_neg_cancel, add_comm (b * sq vs) (b * sq vc)]
    _ = b * (sq vc + sq vs) := by rw [zero_add, ← mul_add]
    _ = bl * (sq vc + sq vs) - bc * (sq vc + sq vs) := sub_mul bl bc (sq vc + sq vs)

/-- **Theorem 37.6 (`emergent_brune_quadrature_positive_real_network`)**:
    **Emergent Complex-Free Quadrature Brune Positive-Real Graph Admittance & Poynting Theorem**:
    On ANY directed graph `G : CircuitGraph V E` at real radian frequency `w ≠ 0`, representing
    sinusoidal steady-state via real cosine/sine quadrature potentials `(phi_c, phi_s : Fin V → F)`
    and branch currents `(i_c, i_s : Fin E → F)` with parallel branch laws
      `i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e`
      `i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e`
    (`v_c = coboundary G phi_c`, `v_s = coboundary G phi_s`, `G_e e ≥ 0`, `C_e e ≥ 0`, `Gamma_L e ≥ 0`)
    and port current excitations `divergence G i_c = J_port_c`, `divergence G i_s = J_port_s`,
    using `discrete_green_gauss` ONLY (ZERO complex numbers, ZERO energy axioms!):
    1. **Exact Real Port Power Identity**:
       `dot phi_c J_port_c + dot phi_s J_port_s = finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e)))`,
    2. **Brune Positive-Real Port Power Positivity**:
       `0 ≤ dot phi_c J_port_c + dot phi_s J_port_s`,
    3. **Reactive Quadrature Power Identity (Complex Poynting Theorem on Graphs)**:
       `dot phi_s J_port_c - dot phi_c J_port_s = finSum E (fun e => (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) - (w * C_e e) * (sq (v_c e) + sq (v_s e)))`,
    4. **Stored-Energy Scaling & Natural Resonance Equipartition (`W_mag_avg = W_elec_avg`)**:
       `dot phi_s J_port_c - dot phi_c J_port_s = (4 * w) * (W_mag_avg - W_elec_avg)`,
       `0 ≤ W_mag_avg`, `0 ≤ W_elec_avg`, and at vanishing reactive quadrature power,
       `dot phi_s J_port_c - dot phi_c J_port_s = 0 ↔ W_mag_avg = W_elec_avg`! -/
theorem emergent_brune_quadrature_positive_real_network
    {V E : Nat} (G : CircuitGraph V E)
    (phi_c phi_s J_port_c J_port_s : Fin V → F)
    (v_c v_s i_c i_s G_e C_e Gamma_L : Fin E → F)
    {w : F} (hw : w ≠ 0)
    (hG_nn : ∀ e : Fin E, (0 : F) ≤ G_e e)
    (hC_nn : ∀ e : Fin E, (0 : F) ≤ C_e e)
    (hL_nn : ∀ e : Fin E, (0 : F) ≤ Gamma_L e)
    (h_vc : ∀ e : Fin E, v_c e = coboundary G phi_c e)
    (h_vs : ∀ e : Fin E, v_s e = coboundary G phi_s e)
    (h_ic : ∀ e : Fin E, i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e)
    (h_is : ∀ e : Fin E, i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e)
    (h_kcl_c : ∀ v : Fin V, divergence G i_c v = J_port_c v)
    (h_kcl_s : ∀ v : Fin V, divergence G i_s v = J_port_s v) :
    let W_mag_avg := bruneQuadratureAvgMagEnergy Gamma_L v_c v_s w
    let W_elec_avg := bruneQuadratureAvgElecEnergy C_e v_c v_s
    (dot phi_c J_port_c + dot phi_s J_port_s =
      finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e)))) ∧
    ((0 : F) ≤ dot phi_c J_port_c + dot phi_s J_port_s) ∧
    (dot phi_s J_port_c - dot phi_c J_port_s =
      finSum E (fun e =>
        (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
        (w * C_e e) * (sq (v_c e) + sq (v_s e)))) ∧
    (dot phi_s J_port_c - dot phi_c J_port_s = (4 * w) * (W_mag_avg - W_elec_avg)) ∧
    ((0 : F) ≤ W_mag_avg ∧ (0 : F) ≤ W_elec_avg) ∧
    (dot phi_s J_port_c - dot phi_c J_port_s = 0 ↔ W_mag_avg = W_elec_avg) := by
  intro W_mag_avg W_elec_avg
  have h_dot_cc : dot phi_c J_port_c = dot v_c i_c := by
    calc dot phi_c J_port_c
      _ = dot phi_c (divergence G i_c) :=
          finSum_congr (fun v => by rw [h_kcl_c v])
      _ = dot (coboundary G phi_c) i_c := (discrete_green_gauss G phi_c i_c).symm
      _ = dot v_c i_c := finSum_congr (fun e => by rw [h_vc e])
  have h_dot_ss : dot phi_s J_port_s = dot v_s i_s := by
    calc dot phi_s J_port_s
      _ = dot phi_s (divergence G i_s) :=
          finSum_congr (fun v => by rw [h_kcl_s v])
      _ = dot (coboundary G phi_s) i_s := (discrete_green_gauss G phi_s i_s).symm
      _ = dot v_s i_s := finSum_congr (fun e => by rw [h_vs e])
  have h_dot_sc : dot phi_s J_port_c = dot v_s i_c := by
    calc dot phi_s J_port_c
      _ = dot phi_s (divergence G i_c) :=
          finSum_congr (fun v => by rw [h_kcl_c v])
      _ = dot (coboundary G phi_s) i_c := (discrete_green_gauss G phi_s i_c).symm
      _ = dot v_s i_c := finSum_congr (fun e => by rw [h_vs e])
  have h_dot_cs : dot phi_c J_port_s = dot v_c i_s := by
    calc dot phi_c J_port_s
      _ = dot phi_c (divergence G i_s) :=
          finSum_congr (fun v => by rw [h_kcl_s v])
      _ = dot (coboundary G phi_c) i_s := (discrete_green_gauss G phi_c i_s).symm
      _ = dot v_c i_s := finSum_congr (fun e => by rw [h_vc e])
  have h_real_id :
      dot phi_c J_port_c + dot phi_s J_port_s =
        finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e))) := by
    rw [h_dot_cc, h_dot_ss]
    unfold dot
    rw [← finSum_add]
    apply finSum_congr
    intro e
    rw [h_ic e, h_is e]
    exact m37_brune_branch_real_power (G_e e) (w * C_e e) (Gamma_L e / w) (v_c e) (v_s e)
  have h_real_nn : (0 : F) ≤ dot phi_c J_port_c + dot phi_s J_port_s := by
    rw [h_real_id]
    apply finSum_nonneg
    intro e
    exact mul_nonneg (hG_nn e) (add_nonneg (sq_nonneg (v_c e)) (sq_nonneg (v_s e)))
  have h_reac_id :
      dot phi_s J_port_c - dot phi_c J_port_s =
        finSum E (fun e =>
          (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
          (w * C_e e) * (sq (v_c e) + sq (v_s e))) := by
    rw [h_dot_sc, h_dot_cs]
    unfold dot
    rw [← finSum_sub]
    apply finSum_congr
    intro e
    rw [h_ic e, h_is e]
    exact m37_brune_branch_reactive_power (G_e e) (w * C_e e) (Gamma_L e / w) (v_c e) (v_s e)
  have h_4w_ne : 4 * w ≠ 0 := mul_ne_zero four_ne_zero hw
  have h_energy_scale :
      dot phi_s J_port_c - dot phi_c J_port_s = (4 * w) * (W_mag_avg - W_elec_avg) := by
    rw [h_reac_id]
    unfold W_mag_avg W_elec_avg bruneQuadratureAvgMagEnergy bruneQuadratureAvgElecEnergy
    rw [← finSum_sub, mul_finSum E (4 * w)]
    apply finSum_congr
    intro e
    let A := sq (v_c e) + sq (v_s e)
    have h_mag_term : (4 * w) * (((Gamma_L e / sq w) * A) / 4) = (Gamma_L e / w) * A := by
      have hw_gam : w * (Gamma_L e / sq w) = Gamma_L e / w := by
        apply eq_of_mul_right_cancel hw
        calc (w * (Gamma_L e / sq w)) * w
          _ = (Gamma_L e / sq w) * (w * w) := by
              rw [mul_comm w (Gamma_L e / sq w), mul_assoc (Gamma_L e / sq w) w w]
          _ = Gamma_L e := div_mul_cancel (Gamma_L e) (mul_ne_zero hw hw)
          _ = (Gamma_L e / w) * w := (div_mul_cancel (Gamma_L e) hw).symm
      calc (4 * w) * (((Gamma_L e / sq w) * A) / 4)
        _ = w * (4 * (((Gamma_L e / sq w) * A) / 4)) := by
            rw [mul_comm 4 w, mul_assoc w 4 _]
        _ = w * ((Gamma_L e / sq w) * A) := by rw [mul_div_cancel_left _ four_ne_zero]
        _ = (w * (Gamma_L e / sq w)) * A := (mul_assoc w (Gamma_L e / sq w) A).symm
        _ = (Gamma_L e / w) * A := by rw [hw_gam]
    have h_elec_term : (4 * w) * ((C_e e * A) / 4) = (w * C_e e) * A := by
      calc (4 * w) * ((C_e e * A) / 4)
        _ = w * (4 * ((C_e e * A) / 4)) := by rw [mul_comm 4 w, mul_assoc w 4 _]
        _ = w * (C_e e * A) := by rw [mul_div_cancel_left _ four_ne_zero]
        _ = (w * C_e e) * A := (mul_assoc w (C_e e) A).symm
    rw [mul_sub (4 * w), h_mag_term, h_elec_term]
  have hsqw_pos : (0 : F) < sq w := sq_pos_of_ne_zero hw
  have h_Wmag_nn : (0 : F) ≤ W_mag_avg := by
    unfold W_mag_avg bruneQuadratureAvgMagEnergy
    apply finSum_nonneg
    intro e
    exact m37_div_nonneg
      (mul_nonneg (m37_div_nonneg (hL_nn e) hsqw_pos)
        (add_nonneg (sq_nonneg (v_c e)) (sq_nonneg (v_s e))))
      four_pos
  have h_Welec_nn : (0 : F) ≤ W_elec_avg := by
    unfold W_elec_avg bruneQuadratureAvgElecEnergy
    apply finSum_nonneg
    intro e
    exact m37_div_nonneg
      (mul_nonneg (hC_nn e) (add_nonneg (sq_nonneg (v_c e)) (sq_nonneg (v_s e))))
      four_pos
  have h_res_iff : dot phi_s J_port_c - dot phi_c J_port_s = 0 ↔ W_mag_avg = W_elec_avg := by
    rw [h_energy_scale]
    constructor
    · intro h0
      apply sub_eq_zero_iff.mp
      apply eq_of_mul_right_cancel h_4w_ne
      rw [mul_comm (W_mag_avg - W_elec_avg) (4 * w), h0, zero_mul]
    · intro heq
      rw [heq, sub_self, mul_zero]
  exact ⟨h_real_id, h_real_nn, h_reac_id, h_energy_scale, ⟨h_Wmag_nn, h_Welec_nn⟩, h_res_iff⟩

/-- **Theorem 37.7 (`emergent_brune_resonance_rayleigh_quotient`)**:
    **Emergent Rayleigh Electromagnetic Resonance Frequency Quotient on Arbitrary Graphs**:
    At any natural or zero-reactive-power resonance (`dot phi_s J_port_c - dot phi_c J_port_s = 0`,
    `w ≠ 0`), squared resonant frequency `sq w` satisfies the exact Rayleigh energy balance
      `sq w * ∑_e C_e(e) * (v_c(e)^2 + v_s(e)^2) = ∑_e Gamma_L(e) * (v_c(e)^2 + v_s(e)^2)`,
    and whenever any capacitive branch `e0` (`0 < C_e e0`) carries non-zero quadrature voltage
    (`v_c e0 ≠ 0 ∨ v_s e0 ≠ 0`), `sq w` is uniquely given by the Rayleigh quotient! -/
theorem emergent_brune_resonance_rayleigh_quotient
    {V E : Nat} (G : CircuitGraph V E)
    (phi_c phi_s J_port_c J_port_s : Fin V → F)
    (v_c v_s i_c i_s G_e C_e Gamma_L : Fin E → F)
    {w : F} (hw : w ≠ 0)
    (hG_nn : ∀ e : Fin E, (0 : F) ≤ G_e e)
    (hC_nn : ∀ e : Fin E, (0 : F) ≤ C_e e)
    (hL_nn : ∀ e : Fin E, (0 : F) ≤ Gamma_L e)
    (h_vc : ∀ e : Fin E, v_c e = coboundary G phi_c e)
    (h_vs : ∀ e : Fin E, v_s e = coboundary G phi_s e)
    (h_ic : ∀ e : Fin E, i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e)
    (h_is : ∀ e : Fin E, i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e)
    (h_kcl_c : ∀ v : Fin V, divergence G i_c v = J_port_c v)
    (h_kcl_s : ∀ v : Fin V, divergence G i_s v = J_port_s v)
    (h_res : dot phi_s J_port_c - dot phi_c J_port_s = 0) :
    let sum_C := finSum E (fun e => C_e e * (sq (v_c e) + sq (v_s e)))
    let sum_L := finSum E (fun e => Gamma_L e * (sq (v_c e) + sq (v_s e)))
    sq w * sum_C = sum_L ∧
    ((∃ e0 : Fin E, (0 : F) < C_e e0 ∧ (v_c e0 ≠ 0 ∨ v_s e0 ≠ 0)) →
      sq w = sum_L / sum_C) := by
  intro sum_C sum_L
  have h_net := emergent_brune_quadrature_positive_real_network
    G phi_c phi_s J_port_c J_port_s v_c v_s i_c i_s G_e C_e Gamma_L
    hw hG_nn hC_nn hL_nn h_vc h_vs h_ic h_is h_kcl_c h_kcl_s
  have h_reac0 :
      finSum E (fun e =>
        (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
        (w * C_e e) * (sq (v_c e) + sq (v_s e))) = 0 :=
    h_net.2.2.1.symm.trans h_res
  have h_mul_w : sum_L - sq w * sum_C = 0 := by
    calc sum_L - sq w * sum_C
      _ = finSum E (fun e => Gamma_L e * (sq (v_c e) + sq (v_s e))) -
          finSum E (fun e => sq w * (C_e e * (sq (v_c e) + sq (v_s e)))) := by
          rw [mul_finSum E (sq w)]
      _ = finSum E (fun e =>
            Gamma_L e * (sq (v_c e) + sq (v_s e)) -
            sq w * (C_e e * (sq (v_c e) + sq (v_s e)))) :=
          (finSum_sub E _ _).symm
      _ = finSum E (fun e =>
            w * ((Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
                 (w * C_e e) * (sq (v_c e) + sq (v_s e)))) := by
          apply finSum_congr
          intro e
          let A := sq (v_c e) + sq (v_s e)
          have h1 : w * ((Gamma_L e / w) * A) = Gamma_L e * A := by
            rw [← mul_assoc w (Gamma_L e / w) A, mul_div_cancel_left _ hw]
          have h2 : w * ((w * C_e e) * A) = sq w * (C_e e * A) := by
            unfold sq
            rw [← mul_assoc w (w * C_e e) A, ← mul_assoc w w (C_e e), mul_assoc (w * w) (C_e e) A]
          rw [mul_sub w, h1, h2]
      _ = w * finSum E (fun e =>
            (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
            (w * C_e e) * (sq (v_c e) + sq (v_s e))) :=
          (mul_finSum E w _).symm
      _ = 0 := by rw [h_reac0, mul_zero]
  have h_bal : sq w * sum_C = sum_L := (sub_eq_zero_iff.mp h_mul_w).symm
  refine ⟨h_bal, ?_⟩
  intro h_act
  cases h_act with
  | intro e0 he0 =>
    have hA_pos : (0 : F) < sq (v_c e0) + sq (v_s e0) := by
      cases he0.2 with
      | inl hvc => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvc) (sq_nonneg (v_s e0))
      | inr hvs => exact add_pos_of_nonneg_of_pos (sq_nonneg (v_c e0)) (sq_pos_of_ne_zero hvs)
    let capTerm : Fin E → F := fun e => C_e e * (sq (v_c e) + sq (v_s e))
    have h_cap_nn : ∀ e : Fin E, (0 : F) ≤ capTerm e :=
      fun e => mul_nonneg (hC_nn e) (add_nonneg (sq_nonneg (v_c e)) (sq_nonneg (v_s e)))
    have he0_pos : (0 : F) < capTerm e0 := OrderedField.mul_pos he0.1 hA_pos
    have h_sumC_pos : (0 : F) < sum_C := finSum_pos_of_pos_at E capTerm h_cap_nn e0 he0_pos
    exact (eq_div_iff_mul_eq (ne_of_gt h_sumC_pos)).mpr (by rw [mul_comm sum_C (sq w), h_bal])

/-- Helper (`m37_one_port_dot_excitation`): Dot product of node potentials `phi` against a dipole
    1-port current injection `(v_plus, v_minus)` collapses to `(phi v_plus - phi v_minus) * I`. -/
theorem m37_one_port_dot_excitation {V : Nat}
    (phi J : Fin V → F) (v_plus v_minus : Fin V) (I : F)
    (hJ : ∀ v : Fin V, J v = (if v_plus = v then I else 0) - (if v_minus = v then I else 0)) :
    dot phi J = (phi v_plus - phi v_minus) * I := by
  unfold dot
  calc finSum V (fun v => phi v * J v)
    _ = finSum V (fun v =>
          phi v * ((if v_plus = v then I else 0) - (if v_minus = v then I else 0))) :=
        finSum_congr (fun v => by rw [hJ v])
    _ = finSum V (fun v =>
          (if v_plus = v then phi v * I else 0) - (if v_minus = v then phi v * I else 0)) :=
        finSum_congr (fun v => by rw [mul_sub, mul_ite_zero, mul_ite_zero])
    _ = finSum V (fun v => if v_plus = v then phi v * I else 0) -
          finSum V (fun v => if v_minus = v then phi v * I else 0) :=
        finSum_sub V _ _
    _ = phi v_plus * I - phi v_minus * I := by
        rw [finSum_ite_eq V v_plus, finSum_ite_eq V v_minus]
    _ = (phi v_plus - phi v_minus) * I := (sub_mul (phi v_plus) (phi v_minus) I).symm

/-- **Theorem 37.8 (`emergent_brune_one_port_driving_point_admittance`)**:
    **Brune's 1931 One-Port Driving-Point Positive-Real Conductance & Susceptance Theorem**:
    When an arbitrary passive RLC graph `G` is driven across any two port nodes `(v_plus, v_minus)`
    by quadrature port current `(I_c, I_s)` realizing driving-point admittance `(G_in, B_in)`
      `I_c = G_in * V_port_c - B_in * V_port_s`,  `I_s = G_in * V_port_s + B_in * V_port_c`
    with `V_port_c = phi_c v_plus - phi_c v_minus`, `V_port_s = phi_s v_plus - phi_s v_minus`,
    and non-zero port excitation (`V_port_c ≠ 0 ∨ V_port_s ≠ 0`):
    1. **Positive-Real Driving-Point Conductance**: `0 ≤ G_in`,
    2. **Exact Energy Quotient Formulas**:
       `G_in = (∑_e G_e(e) * (v_c(e)^2 + v_s(e)^2)) / (V_port_c^2 + V_port_s^2)` and
       `B_in = ((4 * w) * (W_elec_avg - W_mag_avg)) / (V_port_c^2 + V_port_s^2)`! -/
theorem emergent_brune_one_port_driving_point_admittance
    {V E : Nat} (G : CircuitGraph V E)
    (phi_c phi_s J_port_c J_port_s : Fin V → F)
    (v_c v_s i_c i_s G_e C_e Gamma_L : Fin E → F)
    (v_plus v_minus : Fin V) (I_c I_s G_in B_in : F)
    {w : F} (hw : w ≠ 0)
    (hG_nn : ∀ e : Fin E, (0 : F) ≤ G_e e)
    (hC_nn : ∀ e : Fin E, (0 : F) ≤ C_e e)
    (hL_nn : ∀ e : Fin E, (0 : F) ≤ Gamma_L e)
    (h_vc : ∀ e : Fin E, v_c e = coboundary G phi_c e)
    (h_vs : ∀ e : Fin E, v_s e = coboundary G phi_s e)
    (h_ic : ∀ e : Fin E, i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e)
    (h_is : ∀ e : Fin E, i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e)
    (h_kcl_c : ∀ v : Fin V, divergence G i_c v = J_port_c v)
    (h_kcl_s : ∀ v : Fin V, divergence G i_s v = J_port_s v)
    (hJc : ∀ v : Fin V, J_port_c v = (if v_plus = v then I_c else 0) - (if v_minus = v then I_c else 0))
    (hJs : ∀ v : Fin V, J_port_s v = (if v_plus = v then I_s else 0) - (if v_minus = v then I_s else 0))
    (h_adm_c : I_c = G_in * (phi_c v_plus - phi_c v_minus) - B_in * (phi_s v_plus - phi_s v_minus))
    (h_adm_s : I_s = G_in * (phi_s v_plus - phi_s v_minus) + B_in * (phi_c v_plus - phi_c v_minus))
    (h_port_nz : (phi_c v_plus - phi_c v_minus) ≠ 0 ∨ (phi_s v_plus - phi_s v_minus) ≠ 0) :
    let V_port_c := phi_c v_plus - phi_c v_minus
    let V_port_s := phi_s v_plus - phi_s v_minus
    let W_mag_avg := bruneQuadratureAvgMagEnergy Gamma_L v_c v_s w
    let W_elec_avg := bruneQuadratureAvgElecEnergy C_e v_c v_s
    (0 : F) ≤ G_in ∧
    G_in = finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e))) / (sq V_port_c + sq V_port_s) ∧
    B_in = ((4 * w) * (W_elec_avg - W_mag_avg)) / (sq V_port_c + sq V_port_s) := by
  intro V_port_c V_port_s W_mag_avg W_elec_avg
  have h_net := emergent_brune_quadrature_positive_real_network
    G phi_c phi_s J_port_c J_port_s v_c v_s i_c i_s G_e C_e Gamma_L
    hw hG_nn hC_nn hL_nn h_vc h_vs h_ic h_is h_kcl_c h_kcl_s
  have hVsq_pos : (0 : F) < sq V_port_c + sq V_port_s := by
    cases h_port_nz with
    | inl hvc => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvc) (sq_nonneg V_port_s)
    | inr hvs => exact add_pos_of_nonneg_of_pos (sq_nonneg V_port_c) (sq_pos_of_ne_zero hvs)
  have hVsq_ne : sq V_port_c + sq V_port_s ≠ 0 := ne_of_gt hVsq_pos
  have h_ic_0 : I_c = G_in * V_port_c - B_in * V_port_s + 0 * V_port_s := by
    rw [zero_mul, add_zero]
    exact h_adm_c
  have h_is_0 : I_s = G_in * V_port_s + B_in * V_port_c - 0 * V_port_c := by
    rw [zero_mul, sub_zero]
    exact h_adm_s
  have h_port_real :
      dot phi_c J_port_c + dot phi_s J_port_s = G_in * (sq V_port_c + sq V_port_s) := by
    rw [m37_one_port_dot_excitation phi_c J_port_c v_plus v_minus I_c hJc,
        m37_one_port_dot_excitation phi_s J_port_s v_plus v_minus I_s hJs]
    show V_port_c * I_c + V_port_s * I_s = G_in * (sq V_port_c + sq V_port_s)
    rw [h_ic_0, h_is_0]
    exact m37_brune_branch_real_power G_in B_in 0 V_port_c V_port_s
  have h_port_reac :
      dot phi_s J_port_c - dot phi_c J_port_s = -(B_in * (sq V_port_c + sq V_port_s)) := by
    rw [m37_one_port_dot_excitation phi_s J_port_c v_plus v_minus I_c hJc,
        m37_one_port_dot_excitation phi_c J_port_s v_plus v_minus I_s hJs]
    show V_port_s * I_c - V_port_c * I_s = -(B_in * (sq V_port_c + sq V_port_s))
    rw [h_ic_0, h_is_0, m37_brune_branch_reactive_power G_in B_in 0 V_port_c V_port_s,
        zero_mul, sub_eq_add_neg, zero_add]
  have hG_eq :
      G_in = finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e))) / (sq V_port_c + sq V_port_s) := by
    apply (eq_div_iff_mul_eq hVsq_ne).mpr
    rw [mul_comm (sq V_port_c + sq V_port_s) G_in, ← h_port_real]
    exact h_net.1
  have hG_in_nn : (0 : F) ≤ G_in := by
    rw [hG_eq]
    rw [← h_net.1]
    exact m37_div_nonneg h_net.2.1 hVsq_pos
  have hB_eq :
      B_in = ((4 * w) * (W_elec_avg - W_mag_avg)) / (sq V_port_c + sq V_port_s) := by
    apply (eq_div_iff_mul_eq hVsq_ne).mpr
    rw [mul_comm (sq V_port_c + sq V_port_s) B_in]
    have h_neg_eq :
        -(B_in * (sq V_port_c + sq V_port_s)) = -((4 * w) * (W_elec_avg - W_mag_avg)) := by
      rw [← h_port_reac, h_net.2.2.2.1, ← mul_neg (4 * w), neg_sub]
    calc B_in * (sq V_port_c + sq V_port_s)
      _ = -(-(B_in * (sq V_port_c + sq V_port_s))) := (neg_neg _).symm
      _ = -(-((4 * w) * (W_elec_avg - W_mag_avg))) := by rw [h_neg_eq]
      _ = (4 * w) * (W_elec_avg - W_mag_avg) := neg_neg _
  exact ⟨hG_in_nn, hG_eq, hB_eq⟩

/-- **Theorem 37.9 (`emergent_quadrature_parallel_lc_tank_synthesizes_foster`)**:
    **Exact Quadrature-to-Foster Tank Synthesis Bridge**:
    Inverting the real cosine/sine quadrature admittance equations of a lossless (`G_tank = 0`)
    parallel `(C_tank, Gamma_L_tank)` branch (`C_tank ≠ 0`, `w ≠ 0`,
    `Gamma_L_tank / C_tank - sq w ≠ 0`) yields the exact Foster partial-fraction tank reactance
    `X_tank = fosterTankReactance (1 / (2 * C_tank)) (Gamma_L_tank / C_tank) w`
    with quadrature impedance equations `v_c = -(X_tank * i_s)` and `v_s = X_tank * i_c`! -/
theorem emergent_quadrature_parallel_lc_tank_synthesizes_foster
    {C_tank Gamma_L_tank w v_c v_s i_c i_s : F}
    (hC : C_tank ≠ 0) (hw : w ≠ 0)
    (hpole : Gamma_L_tank / C_tank - sq w ≠ 0)
    (h_ic : i_c = (0 : F) * v_c - w * C_tank * v_s + (Gamma_L_tank / w) * v_s)
    (h_is : i_s = (0 : F) * v_s + w * C_tank * v_c - (Gamma_L_tank / w) * v_c) :
    let alpha := (1 : F) / (2 * C_tank)
    let w_res_sq := Gamma_L_tank / C_tank
    let X_tank := fosterTankReactance alpha w_res_sq w
    v_c = -(X_tank * i_s) ∧ v_s = X_tank * i_c := by
  intro alpha w_res_sq X_tank
  have h2C_ne : 2 * C_tank ≠ 0 := mul_ne_zero two_ne_zero hC
  let B_net := (Gamma_L_tank / w) - (w * C_tank)
  have h_ic_b : i_c = B_net * v_s := by
    rw [h_ic, zero_mul, sub_eq_add_neg 0 _, zero_add,
        add_comm (-(w * C_tank * v_s)) ((Gamma_L_tank / w) * v_s),
        ← sub_eq_add_neg, ← sub_mul]
  have h_is_b : i_s = -(B_net * v_c) := by
    rw [h_is, zero_mul, zero_add,
        ← neg_sub ((Gamma_L_tank / w) * v_c) ((w * C_tank) * v_c), ← sub_mul]
  have h_BX_one : X_tank * B_net = 1 := by
    unfold X_tank fosterTankReactance alpha w_res_sq B_net
    have h2alpha : 2 * ((1 : F) / (2 * C_tank)) = (1 : F) / C_tank := by
      apply (eq_div_iff_mul_eq hC).mpr
      calc C_tank * (2 * ((1 : F) / (2 * C_tank)))
        _ = (2 * C_tank) * ((1 : F) / (2 * C_tank)) := by
            rw [← mul_assoc C_tank 2 _, mul_comm C_tank 2]
        _ = 1 := mul_div_cancel_left 1 h2C_ne
    have hB_frac : (Gamma_L_tank / w) - (w * C_tank) =
        (C_tank * (Gamma_L_tank / C_tank - sq w)) / w := by
      apply (eq_div_iff_mul_eq hw).mpr
      calc w * ((Gamma_L_tank / w) - (w * C_tank))
        _ = w * (Gamma_L_tank / w) - w * (w * C_tank) := mul_sub w _ _
        _ = Gamma_L_tank - C_tank * sq w := by
            unfold sq
            rw [mul_div_cancel_left _ hw, ← mul_assoc w w C_tank, mul_comm (w * w) C_tank]
        _ = C_tank * (Gamma_L_tank / C_tank) - C_tank * sq w := by
            rw [mul_div_cancel_left _ hC]
        _ = C_tank * (Gamma_L_tank / C_tank - sq w) := (mul_sub C_tank _ _).symm
    let D := Gamma_L_tank / C_tank - sq w
    have h_num : (((1 : F) / C_tank) * w) * (C_tank * D) = D * w := by
      calc (((1 : F) / C_tank) * w) * (C_tank * D)
        _ = (((1 : F) / C_tank) * C_tank) * (w * D) :=
            mul_mul_mul_comm ((1 : F) / C_tank) w C_tank D
        _ = 1 * (D * w) := by rw [div_mul_cancel 1 hC, mul_comm w D]
        _ = D * w := one_mul (D * w)
    rw [h2alpha, hB_frac, m37_div_mul_div _ D _ w hpole hw, h_num]
    exact m37_div_self (mul_ne_zero hpole hw)
  refine ⟨?_, ?_⟩
  · calc v_c
      _ = 1 * v_c := (one_mul v_c).symm
      _ = (X_tank * B_net) * v_c := by rw [h_BX_one]
      _ = X_tank * (B_net * v_c) := mul_assoc X_tank B_net v_c
      _ = -(X_tank * (-(B_net * v_c))) := by rw [mul_neg, neg_neg]
      _ = -(X_tank * i_s) := by rw [← h_is_b]
  · calc v_s
      _ = 1 * v_s := (one_mul v_s).symm
      _ = (X_tank * B_net) * v_s := by rw [h_BX_one]
      _ = X_tank * (B_net * v_s) := mul_assoc X_tank B_net v_s
      _ = X_tank * i_c := by rw [← h_ic_b]

end FosterReactanceAndBrunePositiveRealModule

/-! ## Module 38: Emergent Manley-Rowe Three-Wave Parametric Power-Frequency Invariants, Up-Converter Conversion Gain, & Difference-Frequency Negative-Resistance Parametric Amplification -/

section ManleyRoweParametricMixingModule

variable {F : Type u} [OrderedField F]

/-! ### Local Algebraic, Division, Complex-Quadrature, & Natural-Harmonic Helpers (`m38_`) -/

/-- Helper (`m38_one_ne_zero`): `1 ≠ 0` in any `OrderedField F`. -/
private theorem m38_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one

/-- Helper (`m38_eq_of_mul_left_cancel`): Left multiplicative cancellation for `k ≠ 0`. -/
private theorem m38_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

/-- Helper (`m38_eq_zero_of_mul_right`): `a * k = 0` with `k ≠ 0` forces `a = 0` constructively. -/
theorem m38_eq_zero_of_mul_right {a k : F} (hk : k ≠ 0) (h : a * k = 0) : a = 0 :=
  eq_of_mul_right_cancel hk (h.trans (zero_mul k).symm)

/-- Helper (`m38_div_self`): `a / a = 1` for `a ≠ 0`. -/
private theorem m38_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

/-- Helper (`m38_neg_div`): `(-a) / b = -(a / b)`. -/
private theorem m38_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

/-- Helper (`m38_add_div`): `(a + b) / c = a / c + b / c`. -/
private theorem m38_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Helper (`m38_sub_div`): `(a - b) / c = a / c - b / c`. -/
private theorem m38_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Helper (`m38_mul_div_assoc`): `(a * b) / c = a * (b / c)`. -/
private theorem m38_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]

/-- Helper (`m38_mul_div_cancel_left`): `(b * a) / b = a` for `b ≠ 0`. -/
private theorem m38_mul_div_cancel_left (a : F) {b : F} (hb : b ≠ 0) : (b * a) / b = a := by
  rw [mul_comm b a, mul_div_cancel_right a hb]

/-- Helper (`m38_div_nonneg`): `0 ≤ a / b` when `0 ≤ a` and `0 < b`. -/
private theorem m38_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Helper (`m38_neg_lt_zero_of_pos`): `0 < a → -a < 0`. -/
private theorem m38_neg_lt_zero_of_pos {a : F} (ha : (0 : F) < a) : -a < 0 := by
  have h := OrderedField.add_lt_add_left ha (-a)
  rw [add_zero, neg_add_cancel] at h
  exact h

/-- Helper (`m38_finSum_div`): Division distributes over arbitrary finite sums `finSum n`. -/
private theorem m38_finSum_div (n : Nat) (f : Fin n → F) (c : F) :
    finSum n (fun i => f i / c) = (finSum n f) / c := by
  rw [div_eq_mul_inv, mul_comm _ (inv c), mul_finSum]
  apply finSum_congr
  intro i
  rw [mul_comm (inv c) (f i), ← div_eq_mul_inv]

/-- Helper (`m38_cumTrajectorySum_telescope`):
    If `E (k + 1) - E k = d k` for all `k`, then `cumTrajectorySum d K = E K - E 0`. -/
theorem m38_cumTrajectorySum_telescope (E d : Nat → F)
    (h_step : ∀ k : Nat, E (k + 1) - E k = d k) :
    ∀ K : Nat, cumTrajectorySum d K = E K - E 0
  | 0 => (sub_self (E 0)).symm
  | k + 1 => by
    show cumTrajectorySum d k + d k = E (k + 1) - E 0
    rw [m38_cumTrajectorySum_telescope E d h_step k, ← h_step k,
        add_comm (E k - E 0) (E (k + 1) - E k),
        sub_add_sub_cancel (E (k + 1)) (E k) (E 0)]

/-- Helper (`m38_cumTrajectorySum_add`): Additivity of `cumTrajectorySum`. -/
private theorem m38_cumTrajectorySum_add (f g : Nat → F) :
    ∀ K : Nat, cumTrajectorySum (fun k => f k + g k) K =
      cumTrajectorySum f K + cumTrajectorySum g K
  | 0 => (add_zero (0 : F)).symm
  | k + 1 => by
    show cumTrajectorySum (fun j => f j + g j) k + (f k + g k) =
         (cumTrajectorySum f k + f k) + (cumTrajectorySum g k + g k)
    rw [m38_cumTrajectorySum_add f g k]
    exact add_add_add_comm _ _ _ _

/-- Helper (`m38_cumTrajectorySum_neg`): Negation commutes with `cumTrajectorySum`. -/
private theorem m38_cumTrajectorySum_neg (f : Nat → F) :
    ∀ K : Nat, cumTrajectorySum (fun k => -(f k)) K = -(cumTrajectorySum f K)
  | 0 => (neg_zero (F := F)).symm
  | k + 1 => by
    show cumTrajectorySum (fun j => -(f j)) k + (-(f k)) =
         -(cumTrajectorySum f k + f k)
    rw [m38_cumTrajectorySum_neg f k]
    exact (neg_add _ _).symm

/-- Helper (`m38_mul_cumTrajectorySum`): Scalar multiplication distributes over `cumTrajectorySum`. -/
private theorem m38_mul_cumTrajectorySum (c : F) (f : Nat → F) :
    ∀ K : Nat, c * cumTrajectorySum f K = cumTrajectorySum (fun k => c * f k) K
  | 0 => mul_zero c
  | k + 1 => by
    show c * (cumTrajectorySum f k + f k) =
         cumTrajectorySum (fun j => c * f j) k + c * f k
    rw [mul_add, m38_mul_cumTrajectorySum c f k]

/-- Helper (`m38_diff_sq`): `(a - b) * (a + b) = sq a - sq b`. -/
private theorem m38_diff_sq (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- Helper (`m38_sub_mul_sub`): `(a - b) * (c - d) = (a * c + b * d) - (a * d + b * c)`. -/
private theorem m38_sub_mul_sub (a b c d : F) :
    (a - b) * (c - d) = (a * c + b * d) - (a * d + b * c) := by
  calc (a - b) * (c - d)
    _ = (a - b) * c - (a - b) * d := mul_sub (a - b) c d
    _ = (a * c - b * c) + (-((a - b) * d)) := by
        rw [sub_mul a b c, sub_eq_add_neg (a * c - b * c) ((a - b) * d)]
    _ = (a * c - b * c) + (b * d - a * d) := by
        rw [sub_mul a b d, neg_sub (a * d) (b * d)]
    _ = (a * c + b * d) - (b * c + a * d) := sub_add_sub_comm (a * c) (b * c) (b * d) (a * d)
    _ = (a * c + b * d) - (a * d + b * c) := by rw [add_comm (b * c) (a * d)]

/-- Helper (`m38_add_mul_add`): `(a + b) * (c + d) = (a * c + b * d) + (a * d + b * c)`. -/
private theorem m38_add_mul_add (a b c d : F) :
    (a + b) * (c + d) = (a * c + b * d) + (a * d + b * c) := by
  calc (a + b) * (c + d)
    _ = (a * c + b * c) + (a * d + b * d) := by rw [mul_add, add_mul, add_mul]
    _ = (a * c + a * d) + (b * c + b * d) := add_add_add_comm _ _ _ _
    _ = (a * c + a * d) + (b * d + b * c) := by rw [add_comm (b * c) (b * d)]
    _ = (a * c + b * d) + (a * d + b * c) := add_add_add_comm _ _ _ _

/-- Helper (`m38_cmulX`): Real part of 2D quadrature product `(x1 + i y1)(x2 + i y2)`. -/
def m38_cmulX (x1 y1 x2 y2 : F) : F := x1 * x2 - y1 * y2

/-- Helper (`m38_cmulY`): Imaginary part of 2D quadrature product `(x1 + i y1)(x2 + i y2)`. -/
def m38_cmulY (x1 y1 x2 y2 : F) : F := x1 * y2 + y1 * x2

/-- Helper (`m38_cdot`): 2D Euclidean quadrature inner product `Re(conj(u) * v) = uX * vX + uY * vY`. -/
def m38_cdot (uX uY vX vY : F) : F := uX * vX + uY * vY

/-- Helper (`m38_cwedge`): 2D symplectic quadrature torque `Im(conj(v) * u) = uY * vX - uX * vY`. -/
def m38_cwedge (uX uY vX vY : F) : F := uY * vX - uX * vY

/-- Planar `SO(2)` cosine-sine quadrature X-rotation `x' = c * x - s * y`. -/
def threeWaveRotX (c s x y : F) : F := c * x - s * y

/-- Planar `SO(2)` cosine-sine quadrature Y-rotation `y' = s * x + c * y`. -/
def threeWaveRotY (c s x y : F) : F := s * x + c * y

/-- Helper (`m38_rotQuad_as_cmul`): Planar `SO(2)` rotation `(threeWaveRotX, threeWaveRotY)` equals `(m38_cmulX, m38_cmulY)`. -/
theorem m38_rotQuad_as_cmul (c s x y : F) :
    threeWaveRotX c s x y = m38_cmulX c s x y ∧ threeWaveRotY c s x y = m38_cmulY c s x y := by
  refine ⟨rfl, ?_⟩
  unfold threeWaveRotY m38_cmulY
  exact add_comm (s * x) (c * y)

/-- Helper (`m38_cmul_comm`): Commutativity of 2D quadrature multiplication. -/
theorem m38_cmul_comm (a b c d : F) :
    m38_cmulX a b c d = m38_cmulX c d a b ∧ m38_cmulY a b c d = m38_cmulY c d a b := by
  unfold m38_cmulX m38_cmulY
  refine ⟨by rw [mul_comm a c, mul_comm b d], ?_⟩
  rw [mul_comm a d, mul_comm b c, add_comm (d * a) (c * b)]

/-- Helper (`m38_cmul_assoc`): Associativity of 2D quadrature multiplication. -/
theorem m38_cmul_assoc (a1 b1 a2 b2 a3 b3 : F) :
    m38_cmulX (m38_cmulX a1 b1 a2 b2) (m38_cmulY a1 b1 a2 b2) a3 b3 =
      m38_cmulX a1 b1 (m38_cmulX a2 b2 a3 b3) (m38_cmulY a2 b2 a3 b3) ∧
    m38_cmulY (m38_cmulX a1 b1 a2 b2) (m38_cmulY a1 b1 a2 b2) a3 b3 =
      m38_cmulY a1 b1 (m38_cmulX a2 b2 a3 b3) (m38_cmulY a2 b2 a3 b3) := by
  unfold m38_cmulX m38_cmulY
  constructor
  · have h_rearr : ∀ p q r s : F, (p - q) - (r + s) = (p - r) - (s + q) := by
      intro p q r s
      calc (p - q) - (r + s)
        _ = (p + (-q)) + ((-r) + (-s)) := by
            rw [sub_eq_add_neg (p - q) (r + s), sub_eq_add_neg p q, neg_add r s]
        _ = (p + (-r)) + ((-q) + (-s)) := add_add_add_comm p (-q) (-r) (-s)
        _ = (p + (-r)) + ((-s) + (-q)) := by rw [add_comm (-q) (-s)]
        _ = (p - r) - (s + q) := by
            rw [← sub_eq_add_neg p r, ← neg_add s q, ← sub_eq_add_neg (p - r) (s + q)]
    calc (a1 * a2 - b1 * b2) * a3 - (a1 * b2 + b1 * a2) * b3
      _ = ((a1 * a2) * a3 - (b1 * b2) * a3) - ((a1 * b2) * b3 + (b1 * a2) * b3) := by
          rw [sub_mul, add_mul]
      _ = (a1 * (a2 * a3) - b1 * (b2 * a3)) - (a1 * (b2 * b3) + b1 * (a2 * b3)) := by
          rw [mul_assoc a1 a2 a3, mul_assoc b1 b2 a3, mul_assoc a1 b2 b3, mul_assoc b1 a2 b3]
      _ = (a1 * (a2 * a3) - a1 * (b2 * b3)) - (b1 * (a2 * b3) + b1 * (b2 * a3)) :=
          h_rearr _ _ _ _
      _ = a1 * (a2 * a3 - b2 * b3) - b1 * (a2 * b3 + b2 * a3) := by
          rw [← mul_sub, ← mul_add]
  · have h_rearr : ∀ p q r s : F, (p - q) + (r + s) = (r + p) + (s - q) := by
      intro p q r s
      calc (p - q) + (r + s)
        _ = (p + (-q)) + (r + s) := by rw [sub_eq_add_neg p q]
        _ = (p + r) + ((-q) + s) := add_add_add_comm p (-q) r s
        _ = (r + p) + (s - q) := by rw [add_comm p r, add_comm (-q) s, ← sub_eq_add_neg s q]
    calc (a1 * a2 - b1 * b2) * b3 + (a1 * b2 + b1 * a2) * a3
      _ = ((a1 * a2) * b3 - (b1 * b2) * b3) + ((a1 * b2) * a3 + (b1 * a2) * a3) := by
          rw [sub_mul, add_mul]
      _ = (a1 * (a2 * b3) - b1 * (b2 * b3)) + (a1 * (b2 * a3) + b1 * (a2 * a3)) := by
          rw [mul_assoc a1 a2 b3, mul_assoc b1 b2 b3, mul_assoc a1 b2 a3, mul_assoc b1 a2 a3]
      _ = (a1 * (b2 * a3) + a1 * (a2 * b3)) + (b1 * (a2 * a3) - b1 * (b2 * b3)) :=
          h_rearr _ _ _ _
      _ = (a1 * (a2 * b3) + a1 * (b2 * a3)) + (b1 * (a2 * a3) - b1 * (b2 * b3)) := by
          rw [add_comm (a1 * (b2 * a3)) (a1 * (a2 * b3))]
      _ = a1 * (a2 * b3 + b2 * a3) + b1 * (a2 * a3 - b2 * b3) := by
          rw [← mul_add, ← mul_sub]

/-- Helper (`m38_cmul_four_interchange`):
    `(w1 * z1) * (w2 * z2) = (w1 * w2) * (z1 * z2)` for 2D quadrature pairs! -/
theorem m38_cmul_four_interchange (c1 s1 x1 y1 c2 s2 x2 y2 : F) :
    m38_cmulX (m38_cmulX c1 s1 x1 y1) (m38_cmulY c1 s1 x1 y1)
              (m38_cmulX c2 s2 x2 y2) (m38_cmulY c2 s2 x2 y2) =
      m38_cmulX (m38_cmulX c1 s1 c2 s2) (m38_cmulY c1 s1 c2 s2)
                (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2) ∧
    m38_cmulY (m38_cmulX c1 s1 x1 y1) (m38_cmulY c1 s1 x1 y1)
              (m38_cmulX c2 s2 x2 y2) (m38_cmulY c2 s2 x2 y2) =
      m38_cmulY (m38_cmulX c1 s1 c2 s2) (m38_cmulY c1 s1 c2 s2)
                (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2) := by
  have h1 := m38_cmul_assoc c1 s1 x1 y1 (m38_cmulX c2 s2 x2 y2) (m38_cmulY c2 s2 x2 y2)
  have h2 := m38_cmul_assoc x1 y1 c2 s2 x2 y2
  have hc := m38_cmul_comm x1 y1 c2 s2
  have h3 := m38_cmul_assoc c2 s2 x1 y1 x2 y2
  have h4 := m38_cmul_assoc c1 s1 c2 s2 (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2)
  constructor
  · rw [h1.1, ← h2.1, ← h2.2, hc.1, hc.2, h3.1, h3.2, ← h4.1]
  · rw [h1.2, ← h2.1, ← h2.2, hc.1, hc.2, h3.1, h3.2, ← h4.2]

/-- Helper (`m38_cdot_rot_scale`):
    Rotating both arguments `(uX, uY)` and `(vX, vY)` of `m38_cdot` by `(c, s)` scales the inner
    product by `sq c + sq s` (`= 1` on `SO(2)`). -/
theorem m38_cdot_rot_scale (c s uX uY vX vY : F) :
    m38_cdot (threeWaveRotX c s uX uY) (threeWaveRotY c s uX uY)
             (threeWaveRotX c s vX vY) (threeWaveRotY c s vX vY) =
      (sq c + sq s) * m38_cdot uX uY vX vY := by
  unfold m38_cdot threeWaveRotX threeWaveRotY sq
  have h_t1 :
      (c * uX - s * uY) * (c * vX - s * vY) =
        ((c * c) * (uX * vX) + (s * s) * (uY * vY)) -
        ((c * s) * (uX * vY) + (c * s) * (uY * vX)) := by
    rw [m38_sub_mul_sub,
        mul_mul_mul_comm c uX c vX, mul_mul_mul_comm s uY s vY,
        mul_mul_mul_comm c uX s vY, mul_mul_mul_comm s uY c vX,
        mul_comm s c]
  have h_t2 :
      (s * uX + c * uY) * (s * vX + c * vY) =
        ((s * s) * (uX * vX) + (c * c) * (uY * vY)) +
        ((c * s) * (uX * vY) + (c * s) * (uY * vX)) := by
    rw [m38_add_mul_add,
        mul_mul_mul_comm s uX s vX, mul_mul_mul_comm c uY c vY,
        mul_mul_mul_comm s uX c vY, mul_mul_mul_comm c uY s vX,
        mul_comm s c]
  have h_cancel : ∀ d1 d2 cr : F, (d1 - cr) + (d2 + cr) = d1 + d2 := by
    intro d1 d2 cr
    calc (d1 - cr) + (d2 + cr)
      _ = ((d1 - cr) + cr) + d2 := by
          rw [add_comm d2 cr, ← add_assoc (d1 - cr) cr d2]
      _ = d1 + d2 := by rw [sub_add_cancel d1 cr]
  rw [h_t1, h_t2, h_cancel]
  calc ((c * c) * (uX * vX) + (s * s) * (uY * vY)) + ((s * s) * (uX * vX) + (c * c) * (uY * vY))
    _ = ((c * c) * (uX * vX) + (s * s) * (uX * vX)) +
        ((s * s) * (uY * vY) + (c * c) * (uY * vY)) := add_add_add_comm _ _ _ _
    _ = ((c * c) * (uX * vX) + (s * s) * (uX * vX)) +
        ((c * c) * (uY * vY) + (s * s) * (uY * vY)) := by
        rw [add_comm ((s * s) * (uY * vY)) ((c * c) * (uY * vY))]
    _ = (c * c + s * s) * (uX * vX) + (c * c + s * s) * (uY * vY) := by
        rw [← add_mul, ← add_mul]
    _ = (c * c + s * s) * (uX * vX + uY * vY) := (mul_add _ _ _).symm

/-- Helper (`m38_cwedge_rot_scale`):
    Rotating both arguments `(uX, uY)` and `(vX, vY)` of `m38_cwedge` by `(c, s)` scales the
    symplectic torque by `sq c + sq s` (`= 1` on `SO(2)`), proved directly from `m38_cdot_rot_scale`
    via 90-degree phase conjugation `(uY, -uX)`. -/
theorem m38_cwedge_rot_scale (c s uX uY vX vY : F) :
    m38_cwedge (threeWaveRotX c s uX uY) (threeWaveRotY c s uX uY)
               (threeWaveRotX c s vX vY) (threeWaveRotY c s vX vY) =
      (sq c + sq s) * m38_cwedge uX uY vX vY := by
  have h_wedge_as_dot : ∀ a b x y : F, m38_cwedge a b x y = m38_cdot b (-a) x y := by
    intro a b x y
    unfold m38_cwedge m38_cdot
    rw [neg_mul, ← sub_eq_add_neg]
  have h_rotX_j : threeWaveRotX c s uY (-uX) = threeWaveRotY c s uX uY := by
    unfold threeWaveRotX threeWaveRotY
    rw [sub_eq_add_neg, mul_neg, neg_neg, add_comm]
  have h_rotY_j : threeWaveRotY c s uY (-uX) = -(threeWaveRotX c s uX uY) := by
    unfold threeWaveRotX threeWaveRotY
    rw [neg_sub, mul_neg, ← sub_eq_add_neg]
  rw [h_wedge_as_dot, ← h_rotX_j, ← h_rotY_j,
      m38_cdot_rot_scale c s uY (-uX) vX vY, ← h_wedge_as_dot]

/-- Helper (`m38_brahmagupta_fibonacci`):
    Norm-squared multiplicativity `sq (c1 * c2 - s1 * s2) + sq (s1 * c2 + c1 * s2) = (sq c1 + sq s1) * (sq c2 + sq s2)`. -/
private theorem m38_brahmagupta_fibonacci (c1 s1 c2 s2 : F) :
    sq (c1 * c2 - s1 * s2) + sq (s1 * c2 + c1 * s2) =
      (sq c1 + sq s1) * (sq c2 + sq s2) :=
  m38_cdot_rot_scale c1 s1 c2 s2 c2 s2

/-- Helper (`m38_natScale`): Constructive `Nat`-fold repeated addition `k • x` in `OrderedField F`. -/
def m38_natScale : Nat → F → F
  | 0, _ => 0
  | k + 1, x => m38_natScale k x + x

/-- Helper (`m38_natScale_mul`): `(k • 1) * x = k • x`. -/
theorem m38_natScale_mul : ∀ (k : Nat) (x : F),
    m38_natScale k (1 : F) * x = m38_natScale k x
  | 0, x => zero_mul x
  | k + 1, x => by
    show (m38_natScale k (1 : F) + 1) * x = m38_natScale k x + x
    rw [add_mul, m38_natScale_mul k x, one_mul]

/-- Helper (`m38_natScale_nonneg`): `0 ≤ x → 0 ≤ m38_natScale k x`. -/
theorem m38_natScale_nonneg : ∀ (k : Nat) {x : F}, (0 : F) ≤ x → (0 : F) ≤ m38_natScale k x
  | 0, _, _ => le_refl 0
  | k + 1, _, hx => add_nonneg (m38_natScale_nonneg k hx) hx

/-- Helper (`m38_natScale_succ_pos`): `0 < x → 0 < m38_natScale (k + 1) x`. -/
theorem m38_natScale_succ_pos (k : Nat) {x : F} (hx : (0 : F) < x) :
    (0 : F) < m38_natScale (k + 1) x :=
  add_pos_of_nonneg_of_pos (m38_natScale_nonneg k (le_of_lt hx)) hx

/-! ### 1. Discrete-Time 3-Port Phase-Secant Coupler & Exact Action-Torque Manley-Rowe Emergence -/

/-- **Theorem 38.1 (`emergent_three_port_phase_secant_action_coupling`)**:
    **Discrete-Time 3-Port Phase-Difference Coupler — Emergence of `W_k = ± w_k * dJ` & Resonant Matching**:
    Consider ANY 3-port nonlinear reactive dielectric / Josephson phase-mixing element whose stored
    coupling energy `U_mix` depends only on the resonant phase combination `psi = phi1 + phi2 - phi3`,
    obeying the 1D discrete-gradient secant law across step `(0 → 1)`:
    `((phi1_1 - phi1_0) + (phi2_1 - phi2_0) - (phi3_1 - phi3_0)) * tau_bar = U_mix_1 - U_mix_0`,
    with reactive port works entering the coupler from modes 1, 2, 3 given by
    `W_cpl1 = (phi1_1 - phi1_0) * tau_bar`, `W_cpl2 = (phi2_1 - phi2_0) * tau_bar`,
    `W_cpl3 = -((phi3_1 - phi3_0) * tau_bar)`.
    Under AC phase-frequency increments `phi1_1 - phi1_0 = dt * w1`, `phi2_1 - phi2_0 = dt * w2`,
    `phi3_1 - phi3_0 = dt * w3` with discrete exchanged action `dJ := dt * tau_bar`:
    1. Exact 3-port step First Law: `W_cpl1 + W_cpl2 + W_cpl3 = U_mix_1 - U_mix_0`,
    2. Frequency-proportional port works **emerge automatically** (zero `P_k = w_k * T_mix` postulate!):
       `W_cpl1 = w1 * (dt * tau_bar)`, `W_cpl2 = w2 * (dt * tau_bar)`, `W_cpl3 = -(w3 * (dt * tau_bar))`,
    3. Coupler storage increment equals detuning times exchanged action:
       `U_mix_1 - U_mix_0 = ((w1 + w2) - w3) * (dt * tau_bar)`,
    4. **Discrete Noether Resonance Equivalence**: for any active step (`dt * tau_bar ≠ 0`),
       the mixing potential is invariant (`U_mix_1 = U_mix_0`, i.e., `W_cpl1 + W_cpl2 + W_cpl3 = 0`)
       **IF AND ONLY IF** the three-wave resonant frequency-matching law `w3 = w1 + w2` holds! -/
theorem emergent_three_port_phase_secant_action_coupling
    {phi1_0 phi1_1 phi2_0 phi2_1 phi3_0 phi3_1 tau_bar U_mix_0 U_mix_1
     W_cpl1 W_cpl2 W_cpl3 dt w1 w2 w3 : F}
    (h_secant : ((phi1_1 - phi1_0) + (phi2_1 - phi2_0) - (phi3_1 - phi3_0)) * tau_bar =
                  U_mix_1 - U_mix_0)
    (hW1 : W_cpl1 = (phi1_1 - phi1_0) * tau_bar)
    (hW2 : W_cpl2 = (phi2_1 - phi2_0) * tau_bar)
    (hW3 : W_cpl3 = -((phi3_1 - phi3_0) * tau_bar))
    (h_ac1 : phi1_1 - phi1_0 = dt * w1)
    (h_ac2 : phi2_1 - phi2_0 = dt * w2)
    (h_ac3 : phi3_1 - phi3_0 = dt * w3) :
    (W_cpl1 + W_cpl2 + W_cpl3 = U_mix_1 - U_mix_0) ∧
    (W_cpl1 = w1 * (dt * tau_bar) ∧
     W_cpl2 = w2 * (dt * tau_bar) ∧
     W_cpl3 = -(w3 * (dt * tau_bar))) ∧
    (U_mix_1 - U_mix_0 = ((w1 + w2) - w3) * (dt * tau_bar)) ∧
    (dt * tau_bar ≠ 0 → (U_mix_1 = U_mix_0 ↔ w3 = w1 + w2)) := by
  have h_first_law : W_cpl1 + W_cpl2 + W_cpl3 = U_mix_1 - U_mix_0 := by
    rw [hW1, hW2, hW3, ← add_mul, ← sub_eq_add_neg, ← sub_mul]
    exact h_secant
  have h_p1 : W_cpl1 = w1 * (dt * tau_bar) := by
    rw [hW1, h_ac1, mul_comm dt w1, mul_assoc]
  have h_p2 : W_cpl2 = w2 * (dt * tau_bar) := by
    rw [hW2, h_ac2, mul_comm dt w2, mul_assoc]
  have h_p3 : W_cpl3 = -(w3 * (dt * tau_bar)) := by
    rw [hW3, h_ac3, mul_comm dt w3, mul_assoc]
  have h_detune : U_mix_1 - U_mix_0 = ((w1 + w2) - w3) * (dt * tau_bar) := by
    rw [← h_first_law, h_p1, h_p2, h_p3, ← add_mul, ← sub_eq_add_neg, ← sub_mul]
  refine ⟨h_first_law, ⟨h_p1, h_p2, h_p3⟩, h_detune, ?_⟩
  intro h_act
  constructor
  · intro hU
    have h0 : ((w1 + w2) - w3) * (dt * tau_bar) = 0 := by
      rw [← h_detune, hU, sub_self]
    exact (sub_eq_zero_iff.mp (m38_eq_zero_of_mul_right h_act h0)).symm
  · intro hw
    apply sub_eq_zero_iff.mp
    rw [h_detune, hw, sub_self, zero_mul]

/-- **Theorem 38.2 (`emergent_three_wave_action_resonance_iff`)**:
    **Exact Discrete Action-Torque 3-Oscillator Coupling & Resonant Frequency-Matching Characterization**:
    When three coupled electromagnetic modes at frequencies `(w1, w2, w3)` exchange discrete action
    increment `dJ` with external port work inputs `(W_ext1, W_ext2, W_ext3)` so that mode energy
    increments satisfy `dE1 = -(w1 * dJ) + W_ext1`, `dE2 = -(w2 * dJ) + W_ext2`, and
    `dE3 = w3 * dJ + W_ext3`:
    1. Net internal coupler energy transfer equals `(w3 - (w1 + w2)) * dJ`:
       `(-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ) = (w3 - (w1 + w2)) * dJ`,
    2. For non-zero action exchange (`dJ ≠ 0`), total internal coupler energy is conserved
       (`(-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ) = 0`) **IF AND ONLY IF** `w3 = w1 + w2`,
    3. Under `w3 = w1 + w2`, total 3-mode energy conservation `dE1 + dE2 + dE3 = W_ext1 + W_ext2 + W_ext3`
       holds for EVERY transient or steady-state step! -/
theorem emergent_three_wave_action_resonance_iff
    {w1 w2 w3 dJ dE1 dE2 dE3 W_ext1 W_ext2 W_ext3 : F}
    (hE1 : dE1 = -(w1 * dJ) + W_ext1)
    (hE2 : dE2 = -(w2 * dJ) + W_ext2)
    (hE3 : dE3 = w3 * dJ + W_ext3) :
    ((-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ) = (w3 - (w1 + w2)) * dJ) ∧
    (dJ ≠ 0 → ((-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ) = 0 ↔ w3 = w1 + w2)) ∧
    (w3 = w1 + w2 → dE1 + dE2 + dE3 = W_ext1 + W_ext2 + W_ext3) := by
  have h_cpl : (-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ) = (w3 - (w1 + w2)) * dJ := by
    calc (-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ)
      _ = (w3 * dJ) + ((-(w1 * dJ)) + (-(w2 * dJ))) := add_comm _ (w3 * dJ)
      _ = (w3 * dJ) - (w1 * dJ + w2 * dJ) := by
          rw [← neg_add (w1 * dJ) (w2 * dJ), ← sub_eq_add_neg]
      _ = (w3 - (w1 + w2)) * dJ := by rw [← add_mul, ← sub_mul]
  refine ⟨h_cpl, ?_, ?_⟩
  · intro hdJ
    rw [h_cpl]
    constructor
    · intro h0
      exact sub_eq_zero_iff.mp (m38_eq_zero_of_mul_right hdJ h0)
    · intro hw
      rw [hw, sub_self, zero_mul]
  · intro hw
    calc dE1 + dE2 + dE3
      _ = ((-(w1 * dJ)) + W_ext1 + ((-(w2 * dJ)) + W_ext2)) + (w3 * dJ + W_ext3) := by
          rw [hE1, hE2, hE3]
      _ = (((-(w1 * dJ)) + (-(w2 * dJ))) + (W_ext1 + W_ext2)) + (w3 * dJ + W_ext3) := by
          rw [add_add_add_comm (-(w1 * dJ)) W_ext1 (-(w2 * dJ)) W_ext2]
      _ = ((-(w1 * dJ)) + (-(w2 * dJ)) + (w3 * dJ)) + ((W_ext1 + W_ext2) + W_ext3) :=
          add_add_add_comm _ _ _ _
      _ = (w3 - (w1 + w2)) * dJ + (W_ext1 + W_ext2 + W_ext3) := by rw [h_cpl]
      _ = W_ext1 + W_ext2 + W_ext3 := by rw [hw, sub_self, zero_mul, zero_add]

/-- **Theorem 38.3 (`emergent_manley_rowe_two_invariants`)**:
    **Emergent 1956 Manley-Rowe Three-Wave Action / Power-Frequency Conservation Relations**
    (Zero Double Fourier Integrals, Zero Assumed Photon Postulates!):
    When three resonantly coupled modes (`w3 = w1 + w2`, `0 < w1`, `0 < w2`, `0 < w3`) operate in
    periodic/steady state (`dE1 = 0`, `dE2 = 0`, `dE3 = 0`) under action-torque rate `T_mix`
    (`dE1 = -(w1 * T_mix) + P1`, `dE2 = -(w2 * T_mix) + P2`, `dE3 = w3 * T_mix + P3`),
    the external powers `(P1, P2, P3)` entering the three ports satisfy:
    1. **First Manley-Rowe Invariant**: `P1 / w1 + P3 / w3 = 0`,
    2. **Second Manley-Rowe Invariant**: `P2 / w2 + P3 / w3 = 0`,
    3. **Equal Signal/Pump Action Flux**: `P1 / w1 = P2 / w2` (`= T_mix`, with `P3 / w3 = -T_mix`),
    4. **Total Three-Port Lossless RF Power Conservation**: `P1 + P2 + P3 = 0`! -/
theorem emergent_manley_rowe_two_invariants
    {w1 w2 w3 T_mix dE1 dE2 dE3 P1 P2 P3 : F}
    (hw1 : (0 : F) < w1) (hw2 : (0 : F) < w2) (hw3 : (0 : F) < w3)
    (h_res : w3 = w1 + w2)
    (hE1 : dE1 = -(w1 * T_mix) + P1)
    (hE2 : dE2 = -(w2 * T_mix) + P2)
    (hE3 : dE3 = w3 * T_mix + P3)
    (h_ss1 : dE1 = 0) (h_ss2 : dE2 = 0) (h_ss3 : dE3 = 0) :
    (P1 / w1 + P3 / w3 = 0) ∧
    (P2 / w2 + P3 / w3 = 0) ∧
    (P1 / w1 = P2 / w2) ∧
    (P1 + P2 + P3 = 0) := by
  have hp1 : P1 = w1 * T_mix := by
    have h0 : -(w1 * T_mix) + P1 = 0 := hE1.symm.trans h_ss1
    rw [eq_neg_of_add_eq_zero h0, neg_neg]
  have hp2 : P2 = w2 * T_mix := by
    have h0 : -(w2 * T_mix) + P2 = 0 := hE2.symm.trans h_ss2
    rw [eq_neg_of_add_eq_zero h0, neg_neg]
  have hp3 : P3 = -(w3 * T_mix) :=
    eq_neg_of_add_eq_zero (hE3.symm.trans h_ss3)
  have hq1 : P1 / w1 = T_mix := by
    rw [hp1, m38_mul_div_cancel_left T_mix (ne_of_gt hw1)]
  have hq2 : P2 / w2 = T_mix := by
    rw [hp2, m38_mul_div_cancel_left T_mix (ne_of_gt hw2)]
  have hq3 : P3 / w3 = -T_mix := by
    rw [hp3, m38_neg_div, m38_mul_div_cancel_left T_mix (ne_of_gt hw3)]
  have h_sum_zero : P1 + P2 + P3 = 0 := by
    have h_tot := (emergent_three_wave_action_resonance_iff hE1 hE2 hE3).2.2 h_res
    rw [h_ss1, h_ss2, h_ss3, add_zero, add_zero] at h_tot
    exact h_tot.symm
  exact ⟨by rw [hq1, hq3, add_neg_cancel],
         by rw [hq2, hq3, add_neg_cancel],
         hq1.trans hq2.symm,
         h_sum_zero⟩

/-- **Corollary 38.3b (`emergent_manley_rowe_periodic_trajectory_invariants`)**:
    **Exact Multi-Step Beat-Period Trajectory Manley-Rowe Invariants (Zero Steady-State Assumption)**:
    Along ANY `K`-step discrete-time simulation trajectory (`K : Nat`) where mode energies `(E1, E2, E3)`
    fluctuate arbitrarily at intermediate steps (`E_i (k + 1) - E_i k = ∓ w_i * dJ k + dW_i k`)
    and return to their initial state after a periodic beat cycle (`E1 K = E1 0`, `E2 K = E2 0`, `E3 K = E3 0`),
    the cumulative cycle port works `W_i := cumTrajectorySum dW_i K` satisfy ALL FOUR Manley-Rowe
    invariants identically! -/
theorem emergent_manley_rowe_periodic_trajectory_invariants
    (K : Nat) {w1 w2 w3 : F}
    (E1 E2 E3 dJ dW1 dW2 dW3 : Nat → F)
    (hw1 : (0 : F) < w1) (hw2 : (0 : F) < w2) (hw3 : (0 : F) < w3)
    (h_res : w3 = w1 + w2)
    (h_step1 : ∀ k : Nat, E1 (k + 1) - E1 k = -(w1 * dJ k) + dW1 k)
    (h_step2 : ∀ k : Nat, E2 (k + 1) - E2 k = -(w2 * dJ k) + dW2 k)
    (h_step3 : ∀ k : Nat, E3 (k + 1) - E3 k = w3 * dJ k + dW3 k)
    (h_per1 : E1 K = E1 0) (h_per2 : E2 K = E2 0) (h_per3 : E3 K = E3 0) :
    let W1 := cumTrajectorySum dW1 K
    let W2 := cumTrajectorySum dW2 K
    let W3 := cumTrajectorySum dW3 K
    (W1 / w1 + W3 / w3 = 0) ∧
    (W2 / w2 + W3 / w3 = 0) ∧
    (W1 / w1 = W2 / w2) ∧
    (W1 + W2 + W3 = 0) := by
  let J_tot := cumTrajectorySum dJ K
  have h1 : E1 K - E1 0 = -(w1 * J_tot) + cumTrajectorySum dW1 K := by
    rw [← m38_cumTrajectorySum_telescope E1 _ h_step1 K,
        m38_cumTrajectorySum_add, m38_cumTrajectorySum_neg, ← m38_mul_cumTrajectorySum]
  have h2 : E2 K - E2 0 = -(w2 * J_tot) + cumTrajectorySum dW2 K := by
    rw [← m38_cumTrajectorySum_telescope E2 _ h_step2 K,
        m38_cumTrajectorySum_add, m38_cumTrajectorySum_neg, ← m38_mul_cumTrajectorySum]
  have h3 : E3 K - E3 0 = w3 * J_tot + cumTrajectorySum dW3 K := by
    rw [← m38_cumTrajectorySum_telescope E3 _ h_step3 K,
        m38_cumTrajectorySum_add, ← m38_mul_cumTrajectorySum]
  exact emergent_manley_rowe_two_invariants hw1 hw2 hw3 h_res h1 h2 h3
    (sub_eq_zero_iff.mpr h_per1)
    (sub_eq_zero_iff.mpr h_per2)
    (sub_eq_zero_iff.mpr h_per3)

/-! ### 2. Explicit Quadrature 3-Wave Algebra: `SO(2)` Noether Invariance & Hamiltonian Torque -/

/-- Real cosine/sine quadrature 3-wave nonlinear dielectric / Josephson mixing potential
    `U_mix = g_mix * Re((x1 + i y1) * (x2 + i y2) * conj(x3 + i y3))`
    `= g_mix * ((x1 * x2 - y1 * y2) * x3 + (x1 * y2 + y1 * x2) * y3)`. -/
def threeWaveMixPotential (g_mix x1 y1 x2 y2 x3 y3 : F) : F :=
  g_mix * ((x1 * x2 - y1 * y2) * x3 + (x1 * y2 + y1 * x2) * y3)

/-- Real cosine/sine quadrature 3-wave reactive exchange torque
    `T_mix = g_mix * ((x1 * y2 + y1 * x2) * x3 - (x1 * x2 - y1 * y2) * y3)`. -/
def threeWaveMixTorque (g_mix x1 y1 x2 y2 x3 y3 : F) : F :=
  g_mix * ((x1 * y2 + y1 * x2) * x3 - (x1 * x2 - y1 * y2) * y3)

/-- Exact partial algebraic gradients of `threeWaveMixPotential` with respect to modes 1, 2, 3. -/
def threeWaveGradX1 (g_mix x2 y2 x3 y3 : F) : F := g_mix * (x2 * x3 + y2 * y3)
def threeWaveGradY1 (g_mix x2 y2 x3 y3 : F) : F := g_mix * (x2 * y3 - y2 * x3)
def threeWaveGradX2 (g_mix x1 y1 x3 y3 : F) : F := g_mix * (x1 * x3 + y1 * y3)
def threeWaveGradY2 (g_mix x1 y1 x3 y3 : F) : F := g_mix * (x1 * y3 - y1 * x3)
def threeWaveGradX3 (g_mix x1 y1 x2 y2 : F) : F := g_mix * (x1 * x2 - y1 * y2)
def threeWaveGradY3 (g_mix x1 y1 x2 y2 : F) : F := g_mix * (x1 * y2 + y1 * x2)

/-- **Theorem 38.4 (`emergent_three_wave_quadrature_rotation_invariance`)**:
    **Exact Finite `SO(2)` Noether Phase-Rotation Gauge Invariance of Quadrature 3-Wave Mixing**:
    For ANY finite planar rotations `(c1, s1)` on mode 1, `(c2, s2)` on mode 2, and `(c3, s3)` on mode 3
    satisfying the unit-circle laws `sq c1 + sq s1 = 1`, `sq c2 + sq s2 = 1`, and the resonant
    three-wave angle-addition law `c3 = c1 * c2 - s1 * s2`, `s3 = s1 * c2 + c1 * s2`:
    1. `(c3, s3)` automatically lies on the unit circle (`sq c3 + sq s3 = 1`),
    2. **`threeWaveMixPotential` is 100% EXACTLY INVARIANT** (`U_mix_rot = U_mix`),
    3. **`threeWaveMixTorque` is ALSO 100% EXACTLY INVARIANT** (`T_mix_rot = T_mix`)! -/
theorem emergent_three_wave_quadrature_rotation_invariance
    (g_mix c1 s1 c2 s2 c3 s3 x1 y1 x2 y2 x3 y3 : F)
    (h_u1 : sq c1 + sq s1 = 1)
    (h_u2 : sq c2 + sq s2 = 1)
    (hc3  : c3 = c1 * c2 - s1 * s2)
    (hs3  : s3 = s1 * c2 + c1 * s2) :
    (sq c3 + sq s3 = 1) ∧
    (threeWaveMixPotential g_mix
      (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
      (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2)
      (threeWaveRotX c3 s3 x3 y3) (threeWaveRotY c3 s3 x3 y3) =
        threeWaveMixPotential g_mix x1 y1 x2 y2 x3 y3) ∧
    (threeWaveMixTorque g_mix
      (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
      (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2)
      (threeWaveRotX c3 s3 x3 y3) (threeWaveRotY c3 s3 x3 y3) =
        threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
  have h_u3 : sq c3 + sq s3 = 1 := by
    rw [hc3, hs3, m38_brahmagupta_fibonacci, h_u1, h_u2, mul_one]
  have h_as_dot : ∀ g a1 b1 a2 b2 a3 b3 : F,
      threeWaveMixPotential g a1 b1 a2 b2 a3 b3 =
        g * m38_cdot (m38_cmulX a1 b1 a2 b2) (m38_cmulY a1 b1 a2 b2) a3 b3 :=
    fun _ _ _ _ _ _ _ => rfl
  have h_as_wedge : ∀ g a1 b1 a2 b2 a3 b3 : F,
      threeWaveMixTorque g a1 b1 a2 b2 a3 b3 =
        g * m38_cwedge (m38_cmulX a1 b1 a2 b2) (m38_cmulY a1 b1 a2 b2) a3 b3 :=
    fun _ _ _ _ _ _ _ => rfl
  have hr1 := m38_rotQuad_as_cmul c1 s1 x1 y1
  have hr2 := m38_rotQuad_as_cmul c2 s2 x2 y2
  have hr12 := m38_rotQuad_as_cmul c3 s3 (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2)
  have h_c3_eq : m38_cmulX c1 s1 c2 s2 = c3 := hc3.symm
  have h_s3_eq : m38_cmulY c1 s1 c2 s2 = s3 := by
    unfold m38_cmulY
    rw [add_comm (c1 * s2) (s1 * c2)]
    exact hs3.symm
  have h_prod := m38_cmul_four_interchange c1 s1 x1 y1 c2 s2 x2 y2
  have h_prodX :
      m38_cmulX (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
                (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2) =
        threeWaveRotX c3 s3 (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2) := by
    rw [hr1.1, hr1.2, hr2.1, hr2.2, h_prod.1, h_c3_eq, h_s3_eq, ← hr12.1]
  have h_prodY :
      m38_cmulY (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
                (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2) =
        threeWaveRotY c3 s3 (m38_cmulX x1 y1 x2 y2) (m38_cmulY x1 y1 x2 y2) := by
    rw [hr1.1, hr1.2, hr2.1, hr2.2, h_prod.2, h_c3_eq, h_s3_eq, ← hr12.2]
  refine ⟨h_u3, ?_, ?_⟩
  · rw [h_as_dot, h_as_dot g_mix x1 y1 x2 y2 x3 y3, h_prodX, h_prodY,
        m38_cdot_rot_scale, h_u3, one_mul]
  · rw [h_as_wedge, h_as_wedge g_mix x1 y1 x2 y2 x3 y3, h_prodX, h_prodY,
        m38_cwedge_rot_scale, h_u3, one_mul]

/-- **Theorem 38.5 (`emergent_three_wave_quadrature_hamiltonian_torque`)**:
    **Exact Polynomial Directional-Derivative / Hamiltonian Torque Emergence from `U_mix`**:
    1. `U_mix = threeWaveMixPotential g_mix x1 y1 x2 y2 x3 y3` decomposes linearly into exact
       gradients in each mode (`gradX_k * x_k + gradY_k * y_k = U_mix` for `k = 1, 2, 3`),
    2. Evaluating each mode's exact gradient along harmonic phase rotation
       `(dx_k, dy_k) = (-(w_k * y_k), w_k * x_k)` yields the reactive exchange power rates:
       - Mode 1: `gradX1 * (-(w1 * y1)) + gradY1 * (w1 * x1) = -(w1 * T_mix)`,
       - Mode 2: `gradX2 * (-(w2 * y2)) + gradY2 * (w2 * x2) = -(w2 * T_mix)`,
       - Mode 3: `gradX3 * (-(w3 * y3)) + gradY3 * (w3 * x3) = w3 * T_mix`,
    3. The total directional derivative of `U_mix` along all three rotating modes equals
       `(w3 - (w1 + w2)) * T_mix`, vanishing identically whenever `w3 = w1 + w2`! -/
theorem emergent_three_wave_quadrature_hamiltonian_torque
    (g_mix w1 w2 w3 x1 y1 x2 y2 x3 y3 : F) :
    let U := threeWaveMixPotential g_mix x1 y1 x2 y2 x3 y3
    let T := threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3
    let dU1 := threeWaveGradX1 g_mix x2 y2 x3 y3 * (-(w1 * y1)) +
               threeWaveGradY1 g_mix x2 y2 x3 y3 * (w1 * x1)
    let dU2 := threeWaveGradX2 g_mix x1 y1 x3 y3 * (-(w2 * y2)) +
               threeWaveGradY2 g_mix x1 y1 x3 y3 * (w2 * x2)
    let dU3 := threeWaveGradX3 g_mix x1 y1 x2 y2 * (-(w3 * y3)) +
               threeWaveGradY3 g_mix x1 y1 x2 y2 * (w3 * x3)
    (threeWaveGradX1 g_mix x2 y2 x3 y3 * x1 + threeWaveGradY1 g_mix x2 y2 x3 y3 * y1 = U ∧
     threeWaveGradX2 g_mix x1 y1 x3 y3 * x2 + threeWaveGradY2 g_mix x1 y1 x3 y3 * y2 = U ∧
     threeWaveGradX3 g_mix x1 y1 x2 y2 * x3 + threeWaveGradY3 g_mix x1 y1 x2 y2 * y3 = U) ∧
    (dU1 = -(w1 * T) ∧ dU2 = -(w2 * T) ∧ dU3 = w3 * T) ∧
    (dU1 + dU2 + dU3 = (w3 - (w1 + w2)) * T) := by
  have h_e1 : ∀ a1 b1 : F,
      threeWaveGradX1 g_mix x2 y2 x3 y3 * a1 + threeWaveGradY1 g_mix x2 y2 x3 y3 * b1 =
        threeWaveMixPotential g_mix a1 b1 x2 y2 x3 y3 := by
    intro a1 b1
    unfold threeWaveGradX1 threeWaveGradY1 threeWaveMixPotential
    rw [mul_assoc g_mix _ a1, mul_assoc g_mix _ b1, ← mul_add]
    apply congrArg (fun z => g_mix * z)
    calc (x2 * x3 + y2 * y3) * a1 + (x2 * y3 - y2 * x3) * b1
      _ = ((a1 * x2) * x3 + (a1 * y2) * y3) + ((b1 * x2) * y3 - (b1 * y2) * x3) := by
          rw [add_mul, sub_mul,
              mul_comm (x2 * x3) a1, mul_assoc a1 x2 x3,
              mul_comm (y2 * y3) a1, mul_assoc a1 y2 y3,
              mul_comm (x2 * y3) b1, mul_assoc b1 x2 y3,
              mul_comm (y2 * x3) b1, mul_assoc b1 y2 x3]
      _ = ((a1 * x2) * x3 + (a1 * y2) * y3) + ((-((b1 * y2) * x3)) + (b1 * x2) * y3) := by
          rw [sub_eq_add_neg ((b1 * x2) * y3) ((b1 * y2) * x3),
              add_comm ((b1 * x2) * y3) (-((b1 * y2) * x3))]
      _ = ((a1 * x2) * x3 - (b1 * y2) * x3) + ((a1 * y2) * y3 + (b1 * x2) * y3) := by
          rw [add_add_add_comm, ← sub_eq_add_neg]
      _ = (a1 * x2 - b1 * y2) * x3 + (a1 * y2 + b1 * x2) * y3 := by
          rw [← sub_mul, ← add_mul]
  have h_e2 : ∀ a2 b2 : F,
      threeWaveGradX2 g_mix x1 y1 x3 y3 * a2 + threeWaveGradY2 g_mix x1 y1 x3 y3 * b2 =
        threeWaveMixPotential g_mix x1 y1 a2 b2 x3 y3 := by
    intro a2 b2
    unfold threeWaveGradX2 threeWaveGradY2 threeWaveMixPotential
    rw [mul_assoc g_mix _ a2, mul_assoc g_mix _ b2, ← mul_add]
    apply congrArg (fun z => g_mix * z)
    calc (x1 * x3 + y1 * y3) * a2 + (x1 * y3 - y1 * x3) * b2
      _ = ((x1 * a2) * x3 + (y1 * a2) * y3) + ((x1 * b2) * y3 - (y1 * b2) * x3) := by
          rw [add_mul, sub_mul,
              mul_assoc x1 x3 a2, mul_comm x3 a2, ← mul_assoc x1 a2 x3,
              mul_assoc y1 y3 a2, mul_comm y3 a2, ← mul_assoc y1 a2 y3,
              mul_assoc x1 y3 b2, mul_comm y3 b2, ← mul_assoc x1 b2 y3,
              mul_assoc y1 x3 b2, mul_comm x3 b2, ← mul_assoc y1 b2 x3]
      _ = ((x1 * a2) * x3 + (y1 * a2) * y3) + ((-((y1 * b2) * x3)) + (x1 * b2) * y3) := by
          rw [sub_eq_add_neg ((x1 * b2) * y3) ((y1 * b2) * x3),
              add_comm ((x1 * b2) * y3) (-((y1 * b2) * x3))]
      _ = ((x1 * a2) * x3 - (y1 * b2) * x3) + ((y1 * a2) * y3 + (x1 * b2) * y3) := by
          rw [add_add_add_comm, ← sub_eq_add_neg]
      _ = (x1 * a2 - y1 * b2) * x3 + (x1 * b2 + y1 * a2) * y3 := by
          rw [add_comm ((y1 * a2) * y3) ((x1 * b2) * y3), ← sub_mul, ← add_mul]
  have h_e3 : ∀ a3 b3 : F,
      threeWaveGradX3 g_mix x1 y1 x2 y2 * a3 + threeWaveGradY3 g_mix x1 y1 x2 y2 * b3 =
        threeWaveMixPotential g_mix x1 y1 x2 y2 a3 b3 := by
    intro a3 b3
    unfold threeWaveGradX3 threeWaveGradY3 threeWaveMixPotential
    rw [mul_assoc, mul_assoc, ← mul_add]
  have h_d1 :
      threeWaveGradX1 g_mix x2 y2 x3 y3 * (-(w1 * y1)) +
      threeWaveGradY1 g_mix x2 y2 x3 y3 * (w1 * x1) =
        -(w1 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
    calc threeWaveGradX1 g_mix x2 y2 x3 y3 * (-(w1 * y1)) +
           threeWaveGradY1 g_mix x2 y2 x3 y3 * (w1 * x1)
      _ = w1 * (threeWaveGradX1 g_mix x2 y2 x3 y3 * (-y1) +
                threeWaveGradY1 g_mix x2 y2 x3 y3 * x1) := by
          rw [← mul_neg w1 y1,
              ← mul_assoc (threeWaveGradX1 g_mix x2 y2 x3 y3) w1 (-y1),
              mul_comm (threeWaveGradX1 g_mix x2 y2 x3 y3) w1,
              mul_assoc w1 (threeWaveGradX1 g_mix x2 y2 x3 y3) (-y1),
              ← mul_assoc (threeWaveGradY1 g_mix x2 y2 x3 y3) w1 x1,
              mul_comm (threeWaveGradY1 g_mix x2 y2 x3 y3) w1,
              mul_assoc w1 (threeWaveGradY1 g_mix x2 y2 x3 y3) x1,
              ← mul_add]
      _ = w1 * threeWaveMixPotential g_mix (-y1) x1 x2 y2 x3 y3 := by rw [h_e1 (-y1) x1]
      _ = -(w1 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
          rw [← mul_neg]
          apply congrArg (fun z => w1 * z)
          unfold threeWaveMixPotential threeWaveMixTorque
          rw [← mul_neg]
          apply congrArg (fun z => g_mix * z)
          rw [neg_sub, sub_eq_add_neg ((x1 * x2 - y1 * y2) * y3),
              neg_mul y1 x2, neg_mul y1 y2,
              sub_eq_add_neg (-(y1 * x2)) (x1 * y2),
              ← neg_add (y1 * x2) (x1 * y2), add_comm (y1 * x2) (x1 * y2),
              neg_mul (x1 * y2 + y1 * x2) x3,
              add_comm (-(y1 * y2)) (x1 * x2), ← sub_eq_add_neg (x1 * x2) (y1 * y2),
              add_comm (-((x1 * y2 + y1 * x2) * x3)) ((x1 * x2 - y1 * y2) * y3)]
  have h_d2 :
      threeWaveGradX2 g_mix x1 y1 x3 y3 * (-(w2 * y2)) +
      threeWaveGradY2 g_mix x1 y1 x3 y3 * (w2 * x2) =
        -(w2 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
    calc threeWaveGradX2 g_mix x1 y1 x3 y3 * (-(w2 * y2)) +
           threeWaveGradY2 g_mix x1 y1 x3 y3 * (w2 * x2)
      _ = w2 * (threeWaveGradX2 g_mix x1 y1 x3 y3 * (-y2) +
                threeWaveGradY2 g_mix x1 y1 x3 y3 * x2) := by
          rw [← mul_neg w2 y2,
              ← mul_assoc (threeWaveGradX2 g_mix x1 y1 x3 y3) w2 (-y2),
              mul_comm (threeWaveGradX2 g_mix x1 y1 x3 y3) w2,
              mul_assoc w2 (threeWaveGradX2 g_mix x1 y1 x3 y3) (-y2),
              ← mul_assoc (threeWaveGradY2 g_mix x1 y1 x3 y3) w2 x2,
              mul_comm (threeWaveGradY2 g_mix x1 y1 x3 y3) w2,
              mul_assoc w2 (threeWaveGradY2 g_mix x1 y1 x3 y3) x2,
              ← mul_add]
      _ = w2 * threeWaveMixPotential g_mix x1 y1 (-y2) x2 x3 y3 := by rw [h_e2 (-y2) x2]
      _ = -(w2 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
          rw [← mul_neg]
          apply congrArg (fun z => w2 * z)
          unfold threeWaveMixPotential threeWaveMixTorque
          rw [← mul_neg]
          apply congrArg (fun z => g_mix * z)
          rw [neg_sub, sub_eq_add_neg ((x1 * x2 - y1 * y2) * y3),
              mul_neg x1 y2, mul_neg y1 y2,
              sub_eq_add_neg (-(x1 * y2)) (y1 * x2),
              ← neg_add (x1 * y2) (y1 * x2),
              neg_mul (x1 * y2 + y1 * x2) x3,
              ← sub_eq_add_neg (x1 * x2) (y1 * y2),
              add_comm (-((x1 * y2 + y1 * x2) * x3)) ((x1 * x2 - y1 * y2) * y3)]
  have h_d3 :
      threeWaveGradX3 g_mix x1 y1 x2 y2 * (-(w3 * y3)) +
      threeWaveGradY3 g_mix x1 y1 x2 y2 * (w3 * x3) =
        w3 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3 := by
    calc threeWaveGradX3 g_mix x1 y1 x2 y2 * (-(w3 * y3)) +
           threeWaveGradY3 g_mix x1 y1 x2 y2 * (w3 * x3)
      _ = w3 * (threeWaveGradX3 g_mix x1 y1 x2 y2 * (-y3) +
                threeWaveGradY3 g_mix x1 y1 x2 y2 * x3) := by
          rw [← mul_neg w3 y3,
              ← mul_assoc (threeWaveGradX3 g_mix x1 y1 x2 y2) w3 (-y3),
              mul_comm (threeWaveGradX3 g_mix x1 y1 x2 y2) w3,
              mul_assoc w3 (threeWaveGradX3 g_mix x1 y1 x2 y2) (-y3),
              ← mul_assoc (threeWaveGradY3 g_mix x1 y1 x2 y2) w3 x3,
              mul_comm (threeWaveGradY3 g_mix x1 y1 x2 y2) w3,
              mul_assoc w3 (threeWaveGradY3 g_mix x1 y1 x2 y2) x3,
              ← mul_add]
      _ = w3 * threeWaveMixPotential g_mix x1 y1 x2 y2 (-y3) x3 := by rw [h_e3 (-y3) x3]
      _ = w3 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3 := by
          apply congrArg (fun z => w3 * z)
          unfold threeWaveMixPotential threeWaveMixTorque
          apply congrArg (fun z => g_mix * z)
          rw [mul_neg (x1 * x2 - y1 * y2) y3,
              add_comm (-((x1 * x2 - y1 * y2) * y3)) ((x1 * y2 + y1 * x2) * x3),
              ← sub_eq_add_neg]
  have h_sum :
      (-(w1 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3)) +
      (-(w2 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3)) +
      (w3 * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) =
        (w3 - (w1 + w2)) * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3 := by
    let T := threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3
    show (-(w1 * T)) + (-(w2 * T)) + (w3 * T) = (w3 - (w1 + w2)) * T
    rw [add_comm ((-(w1 * T)) + (-(w2 * T))) (w3 * T),
        ← neg_add (w1 * T) (w2 * T), ← sub_eq_add_neg, ← add_mul, ← sub_mul]
  refine ⟨⟨h_e1 x1 y1, h_e2 x2 y2, h_e3 x3 y3⟩, ⟨h_d1, h_d2, h_d3⟩, ?_⟩
  show (threeWaveGradX1 g_mix x2 y2 x3 y3 * (-(w1 * y1)) +
        threeWaveGradY1 g_mix x2 y2 x3 y3 * (w1 * x1)) +
       (threeWaveGradX2 g_mix x1 y1 x3 y3 * (-(w2 * y2)) +
        threeWaveGradY2 g_mix x1 y1 x3 y3 * (w2 * x2)) +
       (threeWaveGradX3 g_mix x1 y1 x2 y2 * (-(w3 * y3)) +
        threeWaveGradY3 g_mix x1 y1 x2 y2 * (w3 * x3)) =
         (w3 - (w1 + w2)) * threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3
  rw [h_d1, h_d2, h_d3]
  exact h_sum

/-- Rational Weierstrass stereographic `SO(2)` cosine `(1 - u²) / (1 + u²)` over any `OrderedField F`. -/
def threeWaveWeierstrassCos (u : F) : F := (1 - sq u) / (1 + sq u)

/-- Rational Weierstrass stereographic `SO(2)` sine `(2 u) / (1 + u²)` over any `OrderedField F`. -/
def threeWaveWeierstrassSin (u : F) : F := (2 * u) / (1 + sq u)

/-- **Corollary 38.4b (`emergent_three_wave_weierstrass_rational_so2_witness`)**:
    **Constructive Rational `SO(2)` Witness for Three-Wave Quadrature Invariance over ANY `OrderedField F`**:
    For ANY rational slopes `u1, u2 : F` (zero transcendental trigonometric axioms required!),
    `(threeWaveWeierstrassCos u, threeWaveWeierstrassSin u)` lies strictly on the unit circle (`0 < 1 + sq u` and
    `sq c + sq s = 1`), providing concrete non-vacuous `SO(2)` gauge transformations over `ℚ` under
    which `threeWaveMixPotential` and `threeWaveMixTorque` are both identically invariant! -/
theorem emergent_three_wave_weierstrass_rational_so2_witness
    (g_mix u1 u2 x1 y1 x2 y2 x3 y3 : F) :
    let c1 := threeWaveWeierstrassCos u1
    let s1 := threeWaveWeierstrassSin u1
    let c2 := threeWaveWeierstrassCos u2
    let s2 := threeWaveWeierstrassSin u2
    let c3 := c1 * c2 - s1 * s2
    let s3 := s1 * c2 + c1 * s2
    ((0 : F) < 1 + sq u1 ∧ (0 : F) < 1 + sq u2) ∧
    (sq c1 + sq s1 = 1 ∧ sq c2 + sq s2 = 1 ∧ sq c3 + sq s3 = 1) ∧
    (threeWaveMixPotential g_mix
      (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
      (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2)
      (threeWaveRotX c3 s3 x3 y3) (threeWaveRotY c3 s3 x3 y3) =
        threeWaveMixPotential g_mix x1 y1 x2 y2 x3 y3) ∧
    (threeWaveMixTorque g_mix
      (threeWaveRotX c1 s1 x1 y1) (threeWaveRotY c1 s1 x1 y1)
      (threeWaveRotX c2 s2 x2 y2) (threeWaveRotY c2 s2 x2 y2)
      (threeWaveRotX c3 s3 x3 y3) (threeWaveRotY c3 s3 x3 y3) =
        threeWaveMixTorque g_mix x1 y1 x2 y2 x3 y3) := by
  have h_pos : ∀ u : F, (0 : F) < 1 + sq u :=
    fun u => add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg u)
  have h_unit : ∀ u : F, sq (threeWaveWeierstrassCos u) + sq (threeWaveWeierstrassSin u) = 1 := by
    intro u
    have hd : (1 : F) + sq u ≠ 0 := ne_of_gt (h_pos u)
    apply eq_of_mul_right_cancel hd
    apply eq_of_mul_right_cancel hd
    have h_scale_sq : ∀ a d : F, d ≠ 0 → ((sq (a / d)) * d) * d = sq a := by
      intro a d hd_ne
      unfold sq
      calc (((a / d) * (a / d)) * d) * d
        _ = ((a / d) * ((a / d) * d)) * d := by rw [mul_assoc (a / d) (a / d) d]
        _ = ((a / d) * a) * d := by rw [div_mul_cancel a hd_ne]
        _ = a * ((a / d) * d) := by rw [mul_comm (a / d) a, mul_assoc]
        _ = a * a := by rw [div_mul_cancel a hd_ne]
    unfold threeWaveWeierstrassCos threeWaveWeierstrassSin
    rw [add_mul, add_mul, h_scale_sq (1 - sq u) (1 + sq u) hd,
        h_scale_sq (2 * u) (1 + sq u) hd, one_mul]
    have h_diff : sq (1 + sq u) - sq (1 - sq u) = sq (2 * u) := by
      rw [← m38_diff_sq (1 + sq u) (1 - sq u)]
      have h_sub : (1 + sq u) - (1 - sq u) = 2 * sq u := by
        calc (1 + sq u) - (1 - sq u)
          _ = (1 + sq u) + (sq u - 1) := by rw [sub_eq_add_neg, neg_sub]
          _ = (sq u + 1) + (sq u - 1) := by rw [add_comm (1 : F) (sq u)]
          _ = (sq u + sq u) + (1 - 1) := by
              rw [sub_eq_add_neg (sq u) 1, add_add_add_comm, ← sub_eq_add_neg]
          _ = sq u + sq u := by rw [sub_self, add_zero]
          _ = (1 + 1) * sq u := by rw [add_mul, one_mul]
          _ = 2 * sq u := rfl
      have h_add : (1 + sq u) + (1 - sq u) = 2 := by
        calc (1 + sq u) + (1 - sq u)
          _ = (1 + 1) + (sq u - sq u) := by
              rw [sub_eq_add_neg 1 (sq u), add_add_add_comm, ← sub_eq_add_neg]
          _ = 2 := by rw [sub_self, add_zero]; rfl
      rw [h_sub, h_add]
      unfold sq
      calc (2 * (u * u)) * 2
        _ = ((2 * u) * u) * 2 := by rw [← mul_assoc 2 u u]
        _ = (2 * u) * (u * 2) := mul_assoc (2 * u) u 2
        _ = (2 * u) * (2 * u) := by rw [mul_comm u 2]
    calc sq (1 - sq u) + sq (2 * u)
      _ = sq (1 - sq u) + (sq (1 + sq u) - sq (1 - sq u)) := by rw [← h_diff]
      _ = (sq (1 + sq u) - sq (1 - sq u)) + sq (1 - sq u) := add_comm _ _
      _ = sq (1 + sq u) := sub_add_cancel _ _
      _ = (1 + sq u) * (1 + sq u) := rfl
  have hu1 := h_unit u1
  have hu2 := h_unit u2
  have h_inv := emergent_three_wave_quadrature_rotation_invariance
    g_mix (threeWaveWeierstrassCos u1) (threeWaveWeierstrassSin u1)
    (threeWaveWeierstrassCos u2) (threeWaveWeierstrassSin u2)
    (threeWaveWeierstrassCos u1 * threeWaveWeierstrassCos u2 -
      threeWaveWeierstrassSin u1 * threeWaveWeierstrassSin u2)
    (threeWaveWeierstrassSin u1 * threeWaveWeierstrassCos u2 +
      threeWaveWeierstrassCos u1 * threeWaveWeierstrassSin u2)
    x1 y1 x2 y2 x3 y3 hu1 hu2 rfl rfl
  exact ⟨⟨h_pos u1, h_pos u2⟩, ⟨hu1, hu2, h_inv.1⟩, h_inv.2.1, h_inv.2.2⟩

/-! ### 3. Sum-Frequency Parametric Up-Converter Power Gain & Unconditional Stability -/

/-- **Theorem 38.6 (`emergent_manley_rowe_upconverter_gain_and_stability`)**:
    **Sum-Frequency Parametric Up-Converter Power Gain & Unconditional Passive Stability**:
    Let a lossless nonlinear reactive mixer couple a low-frequency signal port (`0 < w_sig`), a pump
    port (`0 < w_pump`), and the sum-frequency output port (`w_sum = w_sig + w_pump`) satisfying
    the two Manley-Rowe invariants `P_sig / w_sig + P_sum / w_sum = 0` and
    `P_pump / w_pump + P_sum / w_sum = 0`:
    1. **No Negative-Resistance Instability (`P_sum ≤ 0 → 0 ≤ P_sig`, `P_sum ≤ 0 ↔ 0 ≤ P_sig`)**:
       Whenever the sum-frequency port terminates in ANY passive load (`P_sum ≤ 0`, energy extracted
       at `w_sum`), both `0 ≤ P_sig` and `0 ≤ P_pump` hold — the signal input port presents a strictly
       passive/non-negative input resistance and can **NEVER** spontaneously oscillate!
    2. **Exact Manley-Rowe Up-Converter Power Gain (`0 < P_sig`)**:
       When positive signal power `0 < P_sig` enters the low-frequency signal port:
       - Positive sum-frequency power is extracted (`P_sum < 0`, i.e., `0 < -P_sum`),
       - Positive pump power supplies the energy difference (`0 < P_pump` and `(-P_sum) - P_sig = P_pump`),
       - **Exact Conversion Power Gain**: `(-P_sum) / P_sig = w_sum / w_sig = 1 + w_pump / w_sig`,
       - **Strict Power Amplification Above Unity**: `1 < (-P_sum) / P_sig` (`P_sig < -P_sum`)! -/
theorem emergent_manley_rowe_upconverter_gain_and_stability
    {w_sig w_pump w_sum P_sig P_pump P_sum : F}
    (hw_sig  : (0 : F) < w_sig)
    (hw_pump : (0 : F) < w_pump)
    (h_freq  : w_sum = w_sig + w_pump)
    (h_mr1   : P_sig / w_sig + P_sum / w_sum = 0)
    (h_mr2   : P_pump / w_pump + P_sum / w_sum = 0) :
    (P_sum ≤ 0 → (0 : F) ≤ P_sig) ∧
    (P_sum ≤ 0 ↔ (0 : F) ≤ P_sig) ∧
    (P_sum ≤ 0 → (0 : F) ≤ P_pump) ∧
    ((0 : F) < P_sig →
      P_sum < 0 ∧
      (0 : F) < -P_sum ∧
      (0 : F) < P_pump ∧
      (-P_sum) - P_sig = P_pump ∧
      (-P_sum) / P_sig = w_sum / w_sig ∧
      w_sum / w_sig = 1 + w_pump / w_sig ∧
      (1 : F) < (-P_sum) / P_sig) := by
  have hw_sum : (0 : F) < w_sum := by
    rw [h_freq]
    exact add_pos hw_sig hw_pump
  have h_qsum_neg : P_sum / w_sum = -(P_sig / w_sig) :=
    eq_neg_of_add_eq_zero h_mr1
  have h_qsig_eq : P_sig / w_sig = (-P_sum) / w_sum := by
    rw [m38_neg_div, h_qsum_neg, neg_neg]
  have h_qpump_eq : P_pump / w_pump = (-P_sum) / w_sum := by
    have hq2 : P_sum / w_sum = -(P_pump / w_pump) := eq_neg_of_add_eq_zero h_mr2
    rw [m38_neg_div, hq2, neg_neg]
  have h_psig_from_psum : P_sig = w_sig * ((-P_sum) / w_sum) := by
    calc P_sig
      _ = w_sig * (P_sig / w_sig) := (mul_div_cancel_left P_sig (ne_of_gt hw_sig)).symm
      _ = w_sig * ((-P_sum) / w_sum) := by rw [h_qsig_eq]
  have h_ppump_from_psum : P_pump = w_pump * ((-P_sum) / w_sum) := by
    calc P_pump
      _ = w_pump * (P_pump / w_pump) := (mul_div_cancel_left P_pump (ne_of_gt hw_pump)).symm
      _ = w_pump * ((-P_sum) / w_sum) := by rw [h_qpump_eq]
  have h_neg_psum_from_psig : -P_sum = w_sum * (P_sig / w_sig) := by
    calc -P_sum
      _ = w_sum * ((-P_sum) / w_sum) := (mul_div_cancel_left (-P_sum) (ne_of_gt hw_sum)).symm
      _ = w_sum * (P_sig / w_sig) := by rw [← h_qsig_eq]
  have h_ppump_from_psig : P_pump = w_pump * (P_sig / w_sig) := by
    rw [h_ppump_from_psum, ← h_qsig_eq]
  have h_stab_sig : P_sum ≤ 0 → (0 : F) ≤ P_sig := by
    intro h_le
    have h_npsum_nn : (0 : F) ≤ -P_sum := by
      have hn := hyst_neg_le_neg h_le
      rw [neg_zero] at hn
      exact hn
    rw [h_psig_from_psum]
    exact mul_nonneg (le_of_lt hw_sig) (m38_div_nonneg h_npsum_nn hw_sum)
  have h_stab_conv : (0 : F) ≤ P_sig → P_sum ≤ 0 := by
    intro h_sig_nn
    apply nonpos_of_neg_nonneg
    rw [h_neg_psum_from_psig]
    exact mul_nonneg (le_of_lt hw_sum) (m38_div_nonneg h_sig_nn hw_sig)
  have h_stab_pump : P_sum ≤ 0 → (0 : F) ≤ P_pump := by
    intro h_le
    have h_npsum_nn : (0 : F) ≤ -P_sum := by
      have hn := hyst_neg_le_neg h_le
      rw [neg_zero] at hn
      exact hn
    rw [h_ppump_from_psum]
    exact mul_nonneg (le_of_lt hw_pump) (m38_div_nonneg h_npsum_nn hw_sum)
  refine ⟨h_stab_sig, ⟨h_stab_sig, h_stab_conv⟩, h_stab_pump, ?_⟩
  intro h_sig_pos
  have h_q_pos : (0 : F) < P_sig / w_sig := div_pos h_sig_pos hw_sig
  have h_npsum_pos : (0 : F) < -P_sum := by
    rw [h_neg_psum_from_psig]
    exact OrderedField.mul_pos hw_sum h_q_pos
  have h_psum_neg : P_sum < 0 := by
    have hn := m38_neg_lt_zero_of_pos h_npsum_pos
    rw [neg_neg] at hn
    exact hn
  have h_ppump_pos : (0 : F) < P_pump := by
    rw [h_ppump_from_psig]
    exact OrderedField.mul_pos hw_pump h_q_pos
  have h_diff_pump : (-P_sum) - P_sig = P_pump := by
    calc (-P_sum) - P_sig
      _ = w_sum * (P_sig / w_sig) - w_sig * (P_sig / w_sig) := by
          rw [h_neg_psum_from_psig, mul_div_cancel_left P_sig (ne_of_gt hw_sig)]
      _ = (w_sum - w_sig) * (P_sig / w_sig) := (sub_mul w_sum w_sig (P_sig / w_sig)).symm
      _ = w_pump * (P_sig / w_sig) := by
          rw [h_freq, add_comm w_sig w_pump, add_sub_cancel]
      _ = P_pump := h_ppump_from_psig.symm
  have h_gain_eq : (-P_sum) / P_sig = w_sum / w_sig := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h_sig_pos)).mpr
    apply Eq.symm
    calc -P_sum
      _ = w_sum * (P_sig * inv w_sig) := by
          rw [h_neg_psum_from_psig, div_eq_mul_inv]
      _ = P_sig * (w_sum * inv w_sig) := by
          rw [← mul_assoc w_sum P_sig (inv w_sig), mul_comm w_sum P_sig, mul_assoc]
      _ = P_sig * (w_sum / w_sig) := by rw [← div_eq_mul_inv]
  have h_ratio_expand : w_sum / w_sig = 1 + w_pump / w_sig := by
    rw [h_freq, m38_add_div, m38_div_self (ne_of_gt hw_sig)]
  have h_gain_gt_one : (1 : F) < (-P_sum) / P_sig := by
    rw [h_gain_eq, h_ratio_expand]
    have h_excess : (0 : F) < w_pump / w_sig := div_pos hw_pump hw_sig
    have h_lt := OrderedField.add_lt_add_left h_excess 1
    rw [add_zero] at h_lt
    exact h_lt
  exact ⟨h_psum_neg, h_npsum_pos, h_ppump_pos, h_diff_pump, h_gain_eq, h_ratio_expand, h_gain_gt_one⟩

/-! ### 4. Difference-Frequency Parametric Amplifier & Synthesized Negative Resistance -/

/-- **Theorem 38.7 (`emergent_manley_rowe_downconverter_negative_resistance_gain`)**:
    **Difference-Frequency Parametric Amplifier & Simultaneous Dual-Mode Emission (Negative Resistance)**:
    Relabel the highest resonant frequency as the **pump** `w_pump = w_sig + w_idl` (`0 < w_sig`, `0 < w_idl`)
    coupling to a signal mode `w_sig` and idler mode `w_idl` under the Manley-Rowe invariants
    `P_sig / w_sig + P_pump / w_pump = 0` and `P_idl / w_idl + P_pump / w_pump = 0`.
    Whenever positive pump power is injected (`0 < P_pump`):
    1. `P_sig = -((w_sig / w_pump) * P_pump)` and `P_sig < 0`,
    2. `P_idl = -((w_idl / w_pump) * P_pump)` and `P_idl < 0`,
    3. **Simultaneous Signal & Idler Power Emission**: BOTH `0 < -P_sig` AND `0 < -P_idl`
       (a single high-frequency pump quantum splits coherently into one emitted signal quantum at `w_sig`
       and one emitted idler quantum at `w_idl`, synthesizing active negative resistance at `w_sig`!),
    4. **Exact Quantum-Proportionate Pump Partition**: `(-P_sig) + (-P_idl) = P_pump` AND
       `(-P_sig) / w_sig = (-P_idl) / w_idl`! -/
theorem emergent_manley_rowe_downconverter_negative_resistance_gain
    {w_sig w_idl w_pump P_sig P_idl P_pump : F}
    (hw_sig  : (0 : F) < w_sig)
    (hw_idl  : (0 : F) < w_idl)
    (h_freq  : w_pump = w_sig + w_idl)
    (h_mr1   : P_sig / w_sig + P_pump / w_pump = 0)
    (h_mr2   : P_idl / w_idl + P_pump / w_pump = 0)
    (hP_pump : (0 : F) < P_pump) :
    (P_sig = -((w_sig / w_pump) * P_pump) ∧ P_sig < 0) ∧
    (P_idl = -((w_idl / w_pump) * P_pump) ∧ P_idl < 0) ∧
    ((0 : F) < -P_sig ∧ (0 : F) < -P_idl) ∧
    ((-P_sig) + (-P_idl) = P_pump ∧ (-P_sig) / w_sig = (-P_idl) / w_idl) := by
  have hw_pump : (0 : F) < w_pump := by
    rw [h_freq]
    exact add_pos hw_sig hw_idl
  have h_qsig : P_sig / w_sig = -(P_pump / w_pump) := by
    rw [add_comm] at h_mr1
    exact eq_neg_of_add_eq_zero h_mr1
  have h_qidl : P_idl / w_idl = -(P_pump / w_pump) := by
    rw [add_comm] at h_mr2
    exact eq_neg_of_add_eq_zero h_mr2
  have h_psig_eq : P_sig = -((w_sig / w_pump) * P_pump) := by
    calc P_sig
      _ = w_sig * (P_sig / w_sig) := (mul_div_cancel_left P_sig (ne_of_gt hw_sig)).symm
      _ = w_sig * (-(P_pump / w_pump)) := by rw [h_qsig]
      _ = -(w_sig * (P_pump * inv w_pump)) := by rw [mul_neg, div_eq_mul_inv]
      _ = -((w_sig * inv w_pump) * P_pump) := by
          rw [mul_comm P_pump (inv w_pump), ← mul_assoc w_sig (inv w_pump) P_pump]
      _ = -((w_sig / w_pump) * P_pump) := by rw [← div_eq_mul_inv]
  have h_pidl_eq : P_idl = -((w_idl / w_pump) * P_pump) := by
    calc P_idl
      _ = w_idl * (P_idl / w_idl) := (mul_div_cancel_left P_idl (ne_of_gt hw_idl)).symm
      _ = w_idl * (-(P_pump / w_pump)) := by rw [h_qidl]
      _ = -(w_idl * (P_pump * inv w_pump)) := by rw [mul_neg, div_eq_mul_inv]
      _ = -((w_idl * inv w_pump) * P_pump) := by
          rw [mul_comm P_pump (inv w_pump), ← mul_assoc w_idl (inv w_pump) P_pump]
      _ = -((w_idl / w_pump) * P_pump) := by rw [← div_eq_mul_inv]
  have h_emit_sig_pos : (0 : F) < (w_sig / w_pump) * P_pump :=
    OrderedField.mul_pos (div_pos hw_sig hw_pump) hP_pump
  have h_emit_idl_pos : (0 : F) < (w_idl / w_pump) * P_pump :=
    OrderedField.mul_pos (div_pos hw_idl hw_pump) hP_pump
  have h_npsig_pos : (0 : F) < -P_sig := by
    rw [h_psig_eq, neg_neg]
    exact h_emit_sig_pos
  have h_npidl_pos : (0 : F) < -P_idl := by
    rw [h_pidl_eq, neg_neg]
    exact h_emit_idl_pos
  have h_psig_neg : P_sig < 0 := by
    rw [h_psig_eq]
    exact m38_neg_lt_zero_of_pos h_emit_sig_pos
  have h_pidl_neg : P_idl < 0 := by
    rw [h_pidl_eq]
    exact m38_neg_lt_zero_of_pos h_emit_idl_pos
  have h_split : (-P_sig) + (-P_idl) = P_pump := by
    rw [h_psig_eq, h_pidl_eq, neg_neg, neg_neg, ← add_mul, ← m38_add_div,
        ← h_freq, m38_div_self (ne_of_gt hw_pump), one_mul]
  have h_action_eq : (-P_sig) / w_sig = (-P_idl) / w_idl := by
    rw [m38_neg_div, m38_neg_div, h_qsig, h_qidl]
  exact ⟨⟨h_psig_eq, h_psig_neg⟩, ⟨h_pidl_eq, h_pidl_neg⟩,
         ⟨h_npsig_pos, h_npidl_pos⟩, ⟨h_split, h_action_eq⟩⟩

/-- **Corollary 38.7b (`emergent_parametric_amplifier_synthesized_negative_resistance`)**:
    **Synthesized Negative Input Resistance & Degenerate `2 * w_sig` JPA 50/50 Pump Splitting**:
    1. When the signal port carries non-zero current amplitude `I_sig ≠ 0` with Ohm/port relation
       `P_sig = R_in * sq I_sig`, difference-frequency pumping (`w_pump = w_sig + w_idl`, `0 < P_pump`)
       synthesizes a **strictly negative effective input resistance**:
       `R_in = -(((w_sig / w_pump) * P_pump) / sq I_sig) < 0`!
    2. In the **degenerate parametric amplifier / Josephson JPA** (`w_idl = w_sig`, so `w_pump = 2 * w_sig`),
       injected pump power divides in an exact **50/50 quantum split**:
       `-P_sig = P_pump / 2` and `-P_idl = P_pump / 2`! -/
theorem emergent_parametric_amplifier_synthesized_negative_resistance
    {w_sig w_idl w_pump P_sig P_idl P_pump I_sig R_in : F}
    (hw_sig  : (0 : F) < w_sig)
    (hw_idl  : (0 : F) < w_idl)
    (h_freq  : w_pump = w_sig + w_idl)
    (h_mr1   : P_sig / w_sig + P_pump / w_pump = 0)
    (h_mr2   : P_idl / w_idl + P_pump / w_pump = 0)
    (hP_pump : (0 : F) < P_pump)
    (hI_sig  : I_sig ≠ 0)
    (h_ohm   : P_sig = R_in * sq I_sig) :
    (R_in = -(((w_sig / w_pump) * P_pump) / sq I_sig) ∧ R_in < 0) ∧
    (w_idl = w_sig → (-P_sig = P_pump / 2 ∧ -P_idl = P_pump / 2)) := by
  have h_down := emergent_manley_rowe_downconverter_negative_resistance_gain
    hw_sig hw_idl h_freq h_mr1 h_mr2 hP_pump
  have h_isq_pos : (0 : F) < sq I_sig := sq_pos_of_ne_zero hI_sig
  have hw_pump : (0 : F) < w_pump := by
    rw [h_freq]
    exact add_pos hw_sig hw_idl
  have h_rin_eq : R_in = -(((w_sig / w_pump) * P_pump) / sq I_sig) := by
    calc R_in
      _ = (R_in * sq I_sig) / sq I_sig := (mul_div_cancel_right R_in (ne_of_gt h_isq_pos)).symm
      _ = (-((w_sig / w_pump) * P_pump)) / sq I_sig := by rw [← h_ohm, h_down.1.1]
      _ = -(((w_sig / w_pump) * P_pump) / sq I_sig) := m38_neg_div _ _
  have h_rin_neg : R_in < 0 := by
    rw [h_rin_eq]
    have h_num_pos : (0 : F) < (w_sig / w_pump) * P_pump :=
      OrderedField.mul_pos (div_pos hw_sig hw_pump) hP_pump
    exact m38_neg_lt_zero_of_pos (div_pos h_num_pos h_isq_pos)
  refine ⟨⟨h_rin_eq, h_rin_neg⟩, ?_⟩
  intro h_deg
  have h_eq_emit : -P_sig = -P_idl := by
    rw [h_down.1.1, h_down.2.1.1, h_deg]
  have h_two_sig : (-P_sig) * 2 = P_pump := by
    calc (-P_sig) * 2
      _ = (-P_sig) * (1 + 1) := rfl
      _ = (-P_sig) + (-P_sig) := by rw [mul_add, mul_one]
      _ = (-P_sig) + (-P_idl) := by rw [← h_eq_emit]
      _ = P_pump := h_down.2.2.2.1
  have h_half_sig : -P_sig = P_pump / 2 := by
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    rw [mul_comm 2 (-P_sig)]
    exact h_two_sig
  exact ⟨h_half_sig, h_eq_emit.symm.trans h_half_sig⟩

/-! ### 5. General `(M, N)` Multi-Harmonic Lattice Manley-Rowe Theorem (via `finSum_comm` Fubini) -/

/-- **Theorem 38.8 (`emergent_general_mn_manley_rowe_lattice`)**:
    **General `(M, N)` Multi-Harmonic Sideband Lattice Manley-Rowe Theorem**:
    Consider an `M × N` lattice of harmonic sidebands at frequencies `w m n = a m * w1 + b n * w2`
    (covering arbitrary positive/negative/rational harmonic indices `a : Fin M → F`, `b : Fin N → F`)
    exchanging discrete action packets `dJ : Fin M → Fin N → F` with two fundamental modes `(w1, w2)`:
    - Fundamental 1 work/power: `W1 = finSum M (fun m => finSum N (fun n => (a m * w1) * dJ m n))`,
    - Fundamental 2 work/power: `W2 = finSum N (fun n => finSum M (fun m => (b n * w2) * dJ m n))`,
    - Sideband `(m, n)` external work/power: `W_sb m n = -(w m n * dJ m n)`.
    Proved purely via `finSum` double-sum Fubini commutation (`finSum_comm`):
    1. **Exact Global `(M, N)` Multi-Harmonic Power/Work Conservation**:
       `W1 + W2 + finSum M (fun m => finSum N (fun n => W_sb m n)) = 0`
       (holds unconditionally even if some sidebands vanish!),
    2. **First General `(M, N)` Manley-Rowe Sum** (for `w1 ≠ 0` and `∀ m n, w m n ≠ 0`):
       `W1 / w1 + finSum M (fun m => finSum N (fun n => (a m * W_sb m n) / w m n)) = 0`,
    3. **Second General `(M, N)` Manley-Rowe Sum** (for `w2 ≠ 0` and `∀ m n, w m n ≠ 0`, in BOTH
       `(N, M)` and Fubini-swapped `(M, N)` orders):
       `W2 / w2 + finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n)) = 0` AND
       `W2 / w2 + finSum M (fun m => finSum N (fun n => (b n * W_sb m n) / w m n)) = 0`! -/
theorem emergent_general_mn_manley_rowe_lattice
    {M N : Nat} {w1 w2 W1 W2 : F}
    (a : Fin M → F) (b : Fin N → F)
    (w dJ W_sb : Fin M → Fin N → F)
    (hw_def : ∀ (m : Fin M) (n : Fin N), w m n = a m * w1 + b n * w2)
    (hW1 : W1 = finSum M (fun m => finSum N (fun n => (a m * w1) * dJ m n)))
    (hW2 : W2 = finSum N (fun n => finSum M (fun m => (b n * w2) * dJ m n)))
    (hW_sb : ∀ (m : Fin M) (n : Fin N), W_sb m n = -(w m n * dJ m n)) :
    (W1 + W2 + finSum M (fun m => finSum N (fun n => W_sb m n)) = 0) ∧
    (w1 ≠ 0 → (∀ (m : Fin M) (n : Fin N), w m n ≠ 0) →
      W1 / w1 + finSum M (fun m => finSum N (fun n => (a m * W_sb m n) / w m n)) = 0) ∧
    (w2 ≠ 0 → (∀ (m : Fin M) (n : Fin N), w m n ≠ 0) →
      W2 / w2 + finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n)) = 0 ∧
      W2 / w2 + finSum M (fun m => finSum N (fun n => (b n * W_sb m n) / w m n)) = 0) := by
  have hW2_fubini : W2 = finSum M (fun m => finSum N (fun n => (b n * w2) * dJ m n)) := by
    rw [hW2]
    exact finSum_comm N M (fun n m => (b n * w2) * dJ m n)
  have h_energy : W1 + W2 + finSum M (fun m => finSum N (fun n => W_sb m n)) = 0 := by
    rw [hW1, hW2_fubini, ← finSum_add, ← finSum_add]
    calc finSum M (fun m =>
           (finSum N (fun n => (a m * w1) * dJ m n) +
            finSum N (fun n => (b n * w2) * dJ m n)) +
           finSum N (fun n => W_sb m n))
      _ = finSum M (fun m =>
            finSum N (fun n =>
              ((a m * w1) * dJ m n + (b n * w2) * dJ m n) + W_sb m n)) := by
          apply finSum_congr
          intro m
          rw [← finSum_add, ← finSum_add]
      _ = finSum M (fun _ => (0 : F)) := by
          apply finSum_congr
          intro m
          calc finSum N (fun n => ((a m * w1) * dJ m n + (b n * w2) * dJ m n) + W_sb m n)
            _ = finSum N (fun _ => (0 : F)) := by
                apply finSum_congr
                intro n
                rw [← add_mul (a m * w1) (b n * w2) (dJ m n), ← hw_def m n,
                    hW_sb m n, add_neg_cancel]
            _ = 0 := finSum_zero N
      _ = 0 := finSum_zero M
  refine ⟨h_energy, ?_, ?_⟩
  · intro hw1 hw_ne
    have hW1_div : W1 / w1 = finSum M (fun m => finSum N (fun n => a m * dJ m n)) := by
      rw [hW1, ← m38_finSum_div]
      apply finSum_congr
      intro m
      rw [← m38_finSum_div]
      apply finSum_congr
      intro n
      calc ((a m * w1) * dJ m n) / w1
        _ = (w1 * (a m * dJ m n)) / w1 := by
            rw [mul_comm (a m) w1, mul_assoc w1 (a m) (dJ m n)]
        _ = a m * dJ m n := m38_mul_div_cancel_left _ hw1
    have h_sb1 :
        finSum M (fun m => finSum N (fun n => (a m * W_sb m n) / w m n)) =
          -(finSum M (fun m => finSum N (fun n => a m * dJ m n))) := by
      calc finSum M (fun m => finSum N (fun n => (a m * W_sb m n) / w m n))
        _ = finSum M (fun m => finSum N (fun n => -(a m * dJ m n))) := by
            apply finSum_congr
            intro m
            apply finSum_congr
            intro n
            rw [hW_sb m n, mul_neg, m38_neg_div]
            apply congrArg Neg.neg
            calc (a m * (w m n * dJ m n)) / w m n
              _ = (w m n * (a m * dJ m n)) / w m n := by
                  rw [← mul_assoc (a m) (w m n) (dJ m n), mul_comm (a m) (w m n),
                      mul_assoc (w m n) (a m) (dJ m n)]
              _ = a m * dJ m n := m38_mul_div_cancel_left _ (hw_ne m n)
        _ = finSum M (fun m => -(finSum N (fun n => a m * dJ m n))) :=
            finSum_congr (fun _ => finSum_neg N _)
        _ = -(finSum M (fun m => finSum N (fun n => a m * dJ m n))) := finSum_neg M _
    rw [hW1_div, h_sb1, add_neg_cancel]
  · intro hw2 hw_ne
    have hW2_div : W2 / w2 = finSum N (fun n => finSum M (fun m => b n * dJ m n)) := by
      rw [hW2, ← m38_finSum_div]
      apply finSum_congr
      intro n
      rw [← m38_finSum_div]
      apply finSum_congr
      intro m
      calc ((b n * w2) * dJ m n) / w2
        _ = (w2 * (b n * dJ m n)) / w2 := by
            rw [mul_comm (b n) w2, mul_assoc w2 (b n) (dJ m n)]
        _ = b n * dJ m n := m38_mul_div_cancel_left _ hw2
    have h_sb2_nm :
        finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n)) =
          -(finSum N (fun n => finSum M (fun m => b n * dJ m n))) := by
      calc finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n))
        _ = finSum N (fun n => finSum M (fun m => -(b n * dJ m n))) := by
            apply finSum_congr
            intro n
            apply finSum_congr
            intro m
            rw [hW_sb m n, mul_neg, m38_neg_div]
            apply congrArg Neg.neg
            calc (b n * (w m n * dJ m n)) / w m n
              _ = (w m n * (b n * dJ m n)) / w m n := by
                  rw [← mul_assoc (b n) (w m n) (dJ m n), mul_comm (b n) (w m n),
                      mul_assoc (w m n) (b n) (dJ m n)]
              _ = b n * dJ m n := m38_mul_div_cancel_left _ (hw_ne m n)
        _ = finSum N (fun n => -(finSum M (fun m => b n * dJ m n))) :=
            finSum_congr (fun _ => finSum_neg M _)
        _ = -(finSum N (fun n => finSum M (fun m => b n * dJ m n))) := finSum_neg N _
    have h_nm_zero :
        W2 / w2 + finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n)) = 0 := by
      rw [hW2_div, h_sb2_nm, add_neg_cancel]
    have h_mn_zero :
        W2 / w2 + finSum M (fun m => finSum N (fun n => (b n * W_sb m n) / w m n)) = 0 := by
      rw [finSum_comm M N (fun m n => (b n * W_sb m n) / w m n)]
      exact h_nm_zero
    exact ⟨h_nm_zero, h_mn_zero⟩

/-- **Corollary 38.8b (`emergent_general_mn_manley_rowe_implies_power_conservation`)**:
    **Converse Synthesis — Global Multi-Harmonic Power Conservation Emerges from the Two `(M, N)` Manley-Rowe Sums**:
    For ANY two fundamental powers `(P1, P2)` and ANY `M × N` sideband power matrix `P_sb : Fin M → Fin N → F`
    at frequencies `w m n = a m * w1 + b n * w2` (`w1 ≠ 0`, `w2 ≠ 0`, `∀ m n, w m n ≠ 0`) obeying the
    two general `(M, N)` Manley-Rowe relations, multiplying the first relation by `w1` and the second by
    `w2` and commuting the double sum via `finSum_comm` automatically yields global power conservation:
    `P1 + P2 + finSum M (fun m => finSum N (fun n => P_sb m n)) = 0`! -/
theorem emergent_general_mn_manley_rowe_implies_power_conservation
    {M N : Nat} {w1 w2 P1 P2 : F}
    (a : Fin M → F) (b : Fin N → F)
    (w P_sb : Fin M → Fin N → F)
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (hw_def : ∀ (m : Fin M) (n : Fin N), w m n = a m * w1 + b n * w2)
    (hw_ne  : ∀ (m : Fin M) (n : Fin N), w m n ≠ 0)
    (h_mr1  : P1 / w1 + finSum M (fun m => finSum N (fun n => (a m * P_sb m n) / w m n)) = 0)
    (h_mr2  : P2 / w2 + finSum N (fun n => finSum M (fun m => (b n * P_sb m n) / w m n)) = 0) :
    P1 + P2 + finSum M (fun m => finSum N (fun n => P_sb m n)) = 0 := by
  have h1_scaled :
      P1 + finSum M (fun m => finSum N (fun n => ((a m * w1) * P_sb m n) / w m n)) = 0 := by
    have h0 : w1 * (P1 / w1 + finSum M (fun m => finSum N (fun n => (a m * P_sb m n) / w m n))) = 0 := by
      rw [h_mr1, mul_zero]
    rw [mul_add, mul_div_cancel_left P1 hw1, mul_finSum] at h0
    have h_inner :
        finSum M (fun m => w1 * finSum N (fun n => (a m * P_sb m n) / w m n)) =
          finSum M (fun m => finSum N (fun n => ((a m * w1) * P_sb m n) / w m n)) := by
      apply finSum_congr
      intro m
      rw [mul_finSum]
      apply finSum_congr
      intro n
      rw [div_eq_mul_inv, ← mul_assoc w1 (a m * P_sb m n) (inv (w m n)),
          ← mul_assoc w1 (a m) (P_sb m n), mul_comm w1 (a m), ← div_eq_mul_inv]
    rw [h_inner] at h0
    exact h0
  have h2_scaled :
      P2 + finSum M (fun m => finSum N (fun n => ((b n * w2) * P_sb m n) / w m n)) = 0 := by
    have h0 : w2 * (P2 / w2 + finSum N (fun n => finSum M (fun m => (b n * P_sb m n) / w m n))) = 0 := by
      rw [h_mr2, mul_zero]
    rw [mul_add, mul_div_cancel_left P2 hw2, mul_finSum] at h0
    have h_inner :
        finSum N (fun n => w2 * finSum M (fun m => (b n * P_sb m n) / w m n)) =
          finSum M (fun m => finSum N (fun n => ((b n * w2) * P_sb m n) / w m n)) := by
      calc finSum N (fun n => w2 * finSum M (fun m => (b n * P_sb m n) / w m n))
        _ = finSum N (fun n => finSum M (fun m => ((b n * w2) * P_sb m n) / w m n)) := by
            apply finSum_congr
            intro n
            rw [mul_finSum]
            apply finSum_congr
            intro m
            rw [div_eq_mul_inv, ← mul_assoc w2 (b n * P_sb m n) (inv (w m n)),
                ← mul_assoc w2 (b n) (P_sb m n), mul_comm w2 (b n), ← div_eq_mul_inv]
        _ = finSum M (fun m => finSum N (fun n => ((b n * w2) * P_sb m n) / w m n)) :=
            finSum_comm N M _
    rw [h_inner] at h0
    exact h0
  have h_sum_both :
      (P1 + finSum M (fun m => finSum N (fun n => ((a m * w1) * P_sb m n) / w m n))) +
      (P2 + finSum M (fun m => finSum N (fun n => ((b n * w2) * P_sb m n) / w m n))) = 0 := by
    rw [h1_scaled, h2_scaled, add_zero]
  rw [add_add_add_comm, ← finSum_add] at h_sum_both
  have h_collapse :
      finSum M (fun m =>
        finSum N (fun n => ((a m * w1) * P_sb m n) / w m n) +
        finSum N (fun n => ((b n * w2) * P_sb m n) / w m n)) =
      finSum M (fun m => finSum N (fun n => P_sb m n)) := by
    apply finSum_congr
    intro m
    rw [← finSum_add]
    apply finSum_congr
    intro n
    rw [← m38_add_div, ← add_mul (a m * w1) (b n * w2) (P_sb m n),
        ← hw_def m n, m38_mul_div_cancel_left _ (hw_ne m n)]
  rw [h_collapse] at h_sum_both
  exact h_sum_both

/-- **Corollary 38.8c (`emergent_nat_harmonic_grid_manley_rowe`)**:
    **Positive-Integer `(m + 1, n + 1)` Harmonic Sideband Grid Specialization**:
    On the concrete natural-number harmonic grid `w(m, n) = (m + 1) • w1 + (n + 1) • w2` with
    `0 < w1` and `0 < w2`, every sideband frequency is **unconditionally strictly positive**
    (`0 < w(m, n)`), and BOTH general `(M, N)` Manley-Rowe sums plus total power conservation
    hold constructively without any external non-vanishing sideband assumptions! -/
theorem emergent_nat_harmonic_grid_manley_rowe
    {M N : Nat} {w1 w2 : F}
    (hw1 : (0 : F) < w1) (hw2 : (0 : F) < w2)
    (dJ : Fin M → Fin N → F) :
    let a : Fin M → F := fun m => m38_natScale (m.val + 1) (1 : F)
    let b : Fin N → F := fun n => m38_natScale (n.val + 1) (1 : F)
    let w : Fin M → Fin N → F :=
      fun m n => m38_natScale (m.val + 1) w1 + m38_natScale (n.val + 1) w2
    let W1 : F := finSum M (fun m => finSum N (fun n => m38_natScale (m.val + 1) w1 * dJ m n))
    let W2 : F := finSum N (fun n => finSum M (fun m => m38_natScale (n.val + 1) w2 * dJ m n))
    let W_sb : Fin M → Fin N → F := fun m n => -(w m n * dJ m n)
    (∀ (m : Fin M) (n : Fin N), (0 : F) < w m n) ∧
    (W1 + W2 + finSum M (fun m => finSum N (fun n => W_sb m n)) = 0) ∧
    (W1 / w1 + finSum M (fun m => finSum N (fun n => (a m * W_sb m n) / w m n)) = 0) ∧
    (W2 / w2 + finSum N (fun n => finSum M (fun m => (b n * W_sb m n) / w m n)) = 0 ∧
     W2 / w2 + finSum M (fun m => finSum N (fun n => (b n * W_sb m n) / w m n)) = 0) := by
  let a : Fin M → F := fun m => m38_natScale (m.val + 1) (1 : F)
  let b : Fin N → F := fun n => m38_natScale (n.val + 1) (1 : F)
  let w : Fin M → Fin N → F :=
    fun m n => m38_natScale (m.val + 1) w1 + m38_natScale (n.val + 1) w2
  let W1 : F := finSum M (fun m => finSum N (fun n => m38_natScale (m.val + 1) w1 * dJ m n))
  let W2 : F := finSum N (fun n => finSum M (fun m => m38_natScale (n.val + 1) w2 * dJ m n))
  let W_sb : Fin M → Fin N → F := fun m n => -(w m n * dJ m n)
  have hw_pos : ∀ (m : Fin M) (n : Fin N), (0 : F) < w m n :=
    fun m n => add_pos (m38_natScale_succ_pos m.val hw1) (m38_natScale_succ_pos n.val hw2)
  have hw_ne : ∀ (m : Fin M) (n : Fin N), w m n ≠ 0 :=
    fun m n => ne_of_gt (hw_pos m n)
  have hw_def : ∀ (m : Fin M) (n : Fin N), w m n = a m * w1 + b n * w2 := by
    intro m n
    show m38_natScale (m.val + 1) w1 + m38_natScale (n.val + 1) w2 =
         m38_natScale (m.val + 1) (1 : F) * w1 + m38_natScale (n.val + 1) (1 : F) * w2
    rw [m38_natScale_mul, m38_natScale_mul]
  have hW1_eq : W1 = finSum M (fun m => finSum N (fun n => (a m * w1) * dJ m n)) := by
    apply finSum_congr
    intro m
    apply finSum_congr
    intro n
    show m38_natScale (m.val + 1) w1 * dJ m n = (m38_natScale (m.val + 1) (1 : F) * w1) * dJ m n
    rw [m38_natScale_mul]
  have hW2_eq : W2 = finSum N (fun n => finSum M (fun m => (b n * w2) * dJ m n)) := by
    apply finSum_congr
    intro n
    apply finSum_congr
    intro m
    show m38_natScale (n.val + 1) w2 * dJ m n = (m38_natScale (n.val + 1) (1 : F) * w2) * dJ m n
    rw [m38_natScale_mul]
  have h_main := emergent_general_mn_manley_rowe_lattice
    a b w dJ W_sb hw_def hW1_eq hW2_eq (fun _ _ => rfl)
  exact ⟨hw_pos,
         h_main.1,
         h_main.2.1 (ne_of_gt hw1) hw_ne,
         h_main.2.2 (ne_of_gt hw2) hw_ne⟩

end ManleyRoweParametricMixingModule

/-! ## Module 39: Emergent Discrete Johnson-Nyquist Fluctuation-Dissipation Theorem, Exact Step-Size-Invariant Langevin Equipartition, & Two-Temperature Stochastic Radiative Second Law -/

section FluctuationDissipationAndEquipartitionModule

variable {F : Type u} [OrderedField F]

/-- Constructive finite probability ensemble over `Fin Omega` on any `OrderedField F`
    (zero measure-theory imports, zero assumed Fluctuation-Dissipation axioms, zero `Classical.choice`). -/
structure EnsembleSpace (F : Type u) [OrderedField F] (Omega : Nat) where
  p       : Fin Omega → F
  nonneg  : ∀ s : Fin Omega, (0 : F) ≤ p s
  sum_one : finSum Omega p = 1

/-- Constructive finite-ensemble expectation operator:
    `ensExpect p X = ∑_{s < Omega} p(s) · X(s)`. -/
def ensExpect {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) : F :=
  finSum Omega (fun s => p s * X s)

/-- Constructive finite-ensemble variance operator:
    `ensVar p X = E[(X - E[X])²]`. -/
def ensVar {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) : F :=
  ensExpect p (fun s => sq (X s - ensExpect p X))

/-- Constructive finite-ensemble covariance operator:
    `ensCov p X Y = E[(X - E[X]) · (Y - E[Y])]`. -/
def ensCov {Omega : Nat} (p : Fin Omega → F) (X Y : Fin Omega → F) : F :=
  ensExpect p (fun s => (X s - ensExpect p X) * (Y s - ensExpect p Y))

/-- Concrete two-point Rademacher coin-flip uniform weight `p(0) = 1/2, p(1) = 1/2` on `Fin 2`. -/
def rademacherProb : Fin 2 → F :=
  fun _ => (1 : F) / 2

/-- Concrete two-point Rademacher thermal fluctuation `ξ(0) = +σ, ξ(1) = -σ` on `Fin 2`. -/
def rademacherNoise (sigma : F) (s : Fin 2) : F :=
  if s.val = 0 then sigma else -sigma

/-- Concrete four-point product Rademacher uniform weight `p(s) = 1/4` on `Fin 4`. -/
def rademacherPairProb : Fin 4 → F :=
  fun _ => (1 : F) / 4

/-- First independent Rademacher thermal noise channel `( +σ₁, +σ₁, -σ₁, -σ₁ )` on `Fin 4`. -/
def rademacherPairNoise1 (sigma1 : F) (s : Fin 4) : F :=
  if s.val = 0 then sigma1 else if s.val = 1 then sigma1 else -sigma1

/-- Second independent Rademacher thermal noise channel `( +σ₂, -σ₂, +σ₂, -σ₂ )` on `Fin 4`. -/
def rademacherPairNoise2 (sigma2 : F) (s : Fin 4) : F :=
  if s.val = 0 then sigma2 else if s.val = 2 then sigma2 else -sigma2

/-- Constructive natural-number power `a^k` in `OrderedField F` for multi-step Langevin contraction. -/
def m39_powF (a : F) : Nat → F
  | 0 => 1
  | k + 1 => m39_powF a k * a

/-! ### Local Field & Finite-Sum Algebraic Helpers (`m39_` prefixed) -/

private theorem m39_two_mul (a : F) : 2 * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m39_mul_two (a : F) : a * 2 = a + a := by
  rw [mul_comm, m39_two_mul]

private theorem m39_four_eq_two_mul_two : (4 : F) = 2 * 2 := by
  show (1 + 1) + (1 + 1) = (1 + 1) * 2
  rw [add_mul, one_mul]
  rfl

private theorem m39_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m39_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m39_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m39_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m39_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m39_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m39_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply eq_of_mul_right_cancel (mul_ne_zero ha hb)
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel (mul_ne_zero ha hb)
    _ = 1 * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

private theorem m39_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, div_eq_mul_inv (a * c) (b * d),
      m39_inv_mul hb hd, mul_mul_mul_comm]

private theorem m39_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m39_div_mul_div hb hb

private theorem m39_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem m39_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m39_sq_zero : sq (0 : F) = 0 := by
  unfold sq
  exact mul_zero 0

private theorem m39_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, mul_comm b k]
  exact h

theorem m39_mul_eq_zero_iff_right {k x : F} (hk : k ≠ 0) : k * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply m39_eq_of_mul_left_cancel hk
    rw [h, mul_zero]
  · intro h
    rw [h, mul_zero]

private theorem m39_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m39_nonneg_of_mul_pos_left {k x : F} (hk : (0 : F) < k) (h : (0 : F) ≤ k * x) :
    (0 : F) ≤ x := by
  have h1 : (0 : F) ≤ inv k * (k * x) := mul_nonneg (le_of_lt (inv_pos hk)) h
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt hk), one_mul] at h1
  exact h1

private theorem m39_sq_add (a b : F) : sq (a + b) = (sq a + 2 * (a * b)) + sq b := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = ((a * a + a * b) + a * b) + b * b := (add_assoc (a * a + a * b) (a * b) (b * b)).symm
    _ = (a * a + (a * b + a * b)) + b * b := by rw [add_assoc (a * a) (a * b) (a * b)]
    _ = (a * a + 2 * (a * b)) + b * b := by rw [← m39_two_mul (a * b)]

private theorem m39_sq_sub (a b : F) : sq (a - b) = (sq a - 2 * (a * b)) + sq b := by
  calc sq (a - b)
    _ = sq (a + (-b)) := by rw [sub_eq_add_neg]
    _ = (sq a + 2 * (a * (-b))) + sq (-b) := m39_sq_add a (-b)
    _ = (sq a - 2 * (a * b)) + sq b := by
        rw [mul_neg a b, mul_neg 2 (a * b), ← sub_eq_add_neg (sq a) (2 * (a * b)), m39_sq_neg]

private theorem m39_sq_add_sub_sq_sub (a b : F) : sq (a + b) - sq (a - b) = 4 * (a * b) := by
  have h1 : ((sq a + 2 * (a * b)) + sq b) - ((sq a - 2 * (a * b)) + sq b) =
      (sq a + 2 * (a * b)) - (sq a - 2 * (a * b)) := by
    calc ((sq a + 2 * (a * b)) + sq b) - ((sq a - 2 * (a * b)) + sq b)
      _ = (((sq a + 2 * (a * b)) + sq b) - sq b) - (sq a - 2 * (a * b)) := by
          rw [sub_eq_add_neg ((sq a + 2 * (a * b)) + sq b),
              neg_add (sq a - 2 * (a * b)) (sq b),
              add_comm (-(sq a - 2 * (a * b))) (-(sq b)),
              ← add_assoc ((sq a + 2 * (a * b)) + sq b) (-(sq b)) (-(sq a - 2 * (a * b))),
              ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (sq a + 2 * (a * b)) - (sq a - 2 * (a * b)) := by rw [add_sub_cancel]
  rw [m39_sq_add, m39_sq_sub, h1]
  calc (sq a + 2 * (a * b)) - (sq a - 2 * (a * b))
    _ = (sq a + 2 * (a * b)) + (-(sq a) + 2 * (a * b)) := by
        rw [sub_eq_add_neg (sq a) (2 * (a * b)), sub_eq_add_neg, neg_add, neg_neg]
    _ = (sq a + (-(sq a))) + (2 * (a * b) + 2 * (a * b)) := add_add_add_comm _ _ _ _
    _ = 2 * (a * b) + 2 * (a * b) := by rw [add_neg_cancel, zero_add]
    _ = 4 * (a * b) := by
        rw [← m39_two_mul (2 * (a * b)), ← mul_assoc 2 2 (a * b), ← m39_four_eq_two_mul_two]

theorem m39_sq_sub_add_four_mul (a b : F) : sq (a - b) + 4 * (a * b) = sq (a + b) := by
  rw [← m39_sq_add_sub_sq_sub a b, add_comm (sq (a - b)), sub_add_cancel]

theorem m39_sq_sub_sub_sq_add (a b : F) : sq (a - b) - sq (a + b) = -(4 * (a * b)) := by
  rw [← neg_sub (sq (a + b)) (sq (a - b)), m39_sq_add_sub_sq_sub]

private theorem m39_finSum_mul : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f * c = finSum n (fun i => f i * c)
  | 0, _, c => zero_mul c
  | n + 1, f, c => by
    show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c =
         finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c
    rw [add_mul, m39_finSum_mul n]

/-! ### Part 1: Constructive Finite Ensemble Expectation, Variance, Cauchy-Schwarz, & Rademacher Witnesses -/

theorem ensExpect_congr {Omega : Nat} (p : Fin Omega → F) {X Y : Fin Omega → F}
    (h : ∀ s : Fin Omega, X s = Y s) :
    ensExpect p X = ensExpect p Y :=
  finSum_congr (fun s => by rw [h s])

theorem ensExpect_zero {Omega : Nat} (p : Fin Omega → F) :
    ensExpect p (fun _ => (0 : F)) = 0 := by
  unfold ensExpect
  calc finSum Omega (fun s => p s * 0)
    _ = finSum Omega (fun _ => (0 : F)) := finSum_congr (fun s => mul_zero (p s))
    _ = 0 := finSum_zero Omega

theorem ensExpect_const {Omega : Nat} (p : Fin Omega → F) (hp_one : finSum Omega p = 1) (c : F) :
    ensExpect p (fun _ => c) = c := by
  unfold ensExpect
  rw [← m39_finSum_mul Omega p c, hp_one, one_mul]

theorem ensExpect_add {Omega : Nat} (p X Y : Fin Omega → F) :
    ensExpect p (fun s => X s + Y s) = ensExpect p X + ensExpect p Y := by
  unfold ensExpect
  calc finSum Omega (fun s => p s * (X s + Y s))
    _ = finSum Omega (fun s => p s * X s + p s * Y s) :=
        finSum_congr (fun s => mul_add (p s) (X s) (Y s))
    _ = finSum Omega (fun s => p s * X s) + finSum Omega (fun s => p s * Y s) :=
        finSum_add Omega _ _

theorem ensExpect_sub {Omega : Nat} (p X Y : Fin Omega → F) :
    ensExpect p (fun s => X s - Y s) = ensExpect p X - ensExpect p Y := by
  unfold ensExpect
  calc finSum Omega (fun s => p s * (X s - Y s))
    _ = finSum Omega (fun s => p s * X s - p s * Y s) :=
        finSum_congr (fun s => mul_sub (p s) (X s) (Y s))
    _ = finSum Omega (fun s => p s * X s) - finSum Omega (fun s => p s * Y s) :=
        finSum_sub Omega _ _

theorem ensExpect_neg {Omega : Nat} (p X : Fin Omega → F) :
    ensExpect p (fun s => -(X s)) = -(ensExpect p X) := by
  unfold ensExpect
  calc finSum Omega (fun s => p s * (-(X s)))
    _ = finSum Omega (fun s => -(p s * X s)) :=
        finSum_congr (fun s => mul_neg (p s) (X s))
    _ = -(finSum Omega (fun s => p s * X s)) :=
        finSum_neg Omega _

theorem ensExpect_smul {Omega : Nat} (p : Fin Omega → F) (c : F) (X : Fin Omega → F) :
    ensExpect p (fun s => c * X s) = c * ensExpect p X := by
  unfold ensExpect
  rw [mul_finSum]
  exact finSum_congr (fun s => by rw [← mul_assoc (p s) c (X s), mul_comm (p s) c, mul_assoc])

theorem ensExpect_mul_const {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) (c : F) :
    ensExpect p (fun s => X s * c) = ensExpect p X * c := by
  unfold ensExpect
  rw [m39_finSum_mul]
  exact finSum_congr (fun s => (mul_assoc (p s) (X s) c).symm)

theorem ensExpect_div_const {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) (c : F) :
    ensExpect p (fun s => X s / c) = ensExpect p X / c := by
  calc ensExpect p (fun s => X s / c)
    _ = ensExpect p (fun s => X s * inv c) := ensExpect_congr p (fun s => div_eq_mul_inv (X s) c)
    _ = ensExpect p X * inv c := ensExpect_mul_const p X (inv c)
    _ = ensExpect p X / c := (div_eq_mul_inv (ensExpect p X) c).symm

theorem ensExpect_nonneg {Omega : Nat} (p X : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s)
    (hX_nn : ∀ s : Fin Omega, (0 : F) ≤ X s) :
    (0 : F) ≤ ensExpect p X :=
  finSum_nonneg Omega (fun s => p s * X s) (fun s => mul_nonneg (hp_nn s) (hX_nn s))

theorem ensExpect_mono {Omega : Nat} (p X Y : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s)
    (hXY : ∀ s : Fin Omega, X s ≤ Y s) :
    ensExpect p X ≤ ensExpect p Y := by
  apply hyst_sub_nonneg_iff.mp
  rw [← ensExpect_sub]
  exact ensExpect_nonneg p (fun s => Y s - X s) hp_nn (fun s => hyst_sub_nonneg_iff.mpr (hXY s))

/-- **Theorem 39.1 (`ensExpect_linearity_and_positivity`)**:
    Constructive finite-ensemble expectation satisfies exact scalar-linear combination,
    constant normalization, and order-preserving positivity on `OrderedField F`. -/
theorem ensExpect_linearity_and_positivity {Omega : Nat}
    (E : EnsembleSpace F Omega) (a b c : F) (X Y : Fin Omega → F) :
    (ensExpect E.p (fun s => a * X s + b * Y s) = a * ensExpect E.p X + b * ensExpect E.p Y) ∧
    (ensExpect E.p (fun _ => c) = c) ∧
    ((∀ s : Fin Omega, (0 : F) ≤ X s) → (0 : F) ≤ ensExpect E.p X) := by
  refine ⟨?_, ensExpect_const E.p E.sum_one c, ensExpect_nonneg E.p X E.nonneg⟩
  rw [ensExpect_add, ensExpect_smul, ensExpect_smul]

/-- **Theorem 39.2 (`ensExpect_variance_nonneg_and_decomposition`)**:
    1. Constructive variance non-negativity `0 ≤ E[(X - E[X])²]` under `∀ s, 0 ≤ p s`,
    2. Exact König-Huygens variance identity `E[(X - E[X])²] = E[X²] - (E[X])²` under `finSum Omega p = 1`,
    3. Jensen quadratic inequality `(E[X])² ≤ E[X²]`. -/
theorem ensExpect_variance_nonneg_and_decomposition {Omega : Nat}
    (p X : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s)
    (hp_one : finSum Omega p = 1) :
    ((0 : F) ≤ ensExpect p (fun s => sq (X s - ensExpect p X))) ∧
    (ensExpect p (fun s => sq (X s - ensExpect p X)) =
      ensExpect p (fun s => sq (X s)) - sq (ensExpect p X)) ∧
    (sq (ensExpect p X) ≤ ensExpect p (fun s => sq (X s))) := by
  let mu := ensExpect p X
  have h_nn : (0 : F) ≤ ensExpect p (fun s => sq (X s - mu)) :=
    ensExpect_nonneg p (fun s => sq (X s - mu)) hp_nn (fun s => sq_nonneg (X s - mu))
  have h_decomp :
      ensExpect p (fun s => sq (X s - mu)) =
        ensExpect p (fun s => sq (X s)) - sq mu := by
    have h_pt : ∀ s : Fin Omega,
        sq (X s - mu) = (sq (X s) - (2 * mu) * X s) + sq mu := by
      intro s
      rw [m39_sq_sub (X s) mu, mul_comm (X s) mu, mul_assoc 2 mu (X s)]
    rw [ensExpect_congr p h_pt, ensExpect_add, ensExpect_sub,
        ensExpect_smul p (2 * mu) X, ensExpect_const p hp_one (sq mu)]
    show (ensExpect p (fun s => sq (X s)) - (2 * mu) * mu) + sq mu =
         ensExpect p (fun s => sq (X s)) - sq mu
    have h2mu : (2 * mu) * mu = sq mu + sq mu := by
      rw [mul_assoc 2 mu mu, m39_two_mul]
      rfl
    rw [h2mu, sub_eq_add_neg (ensExpect p (fun s => sq (X s))) (sq mu + sq mu),
        neg_add (sq mu) (sq mu),
        add_assoc (ensExpect p (fun s => sq (X s))) (-(sq mu) + -(sq mu)) (sq mu),
        add_assoc (-(sq mu)) (-(sq mu)) (sq mu),
        neg_add_cancel (sq mu), add_zero, ← sub_eq_add_neg]
  have h_jensen : sq mu ≤ ensExpect p (fun s => sq (X s)) := by
    apply hyst_sub_nonneg_iff.mp
    rw [← h_decomp]
    exact h_nn
  exact ⟨h_nn, h_decomp, h_jensen⟩

/-- **Theorem 39.3 (`ensExpect_cauchy_schwarz`)**:
    **Exact Double-Sum Lagrange Identity & Constructive Ensemble Cauchy-Schwarz Inequality**:
    For ANY non-negative ensemble weights `∀ s, 0 ≤ p s` over `OrderedField F` (zero square-roots,
    zero division, zero `Classical.choice`):
    1. `∑_s ∑_t p(s) p(t) (X(s) Y(t) - X(t) Y(s))² = 2 · (E[X²] · E[Y²] - (E[X Y])²)`,
    2. `(E[X Y])² ≤ E[X²] · E[Y²]`,
    3. Under `finSum Omega p = 1`, `(ensCov p X Y)² ≤ ensVar p X · ensVar p Y`. -/
theorem ensExpect_cauchy_schwarz {Omega : Nat}
    (p X Y : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s) :
    (finSum Omega (fun s => finSum Omega (fun t =>
      (p s * p t) * sq (X s * Y t - X t * Y s))) =
        2 * (ensExpect p (fun s => sq (X s)) * ensExpect p (fun s => sq (Y s)) -
             sq (ensExpect p (fun s => X s * Y s)))) ∧
    (sq (ensExpect p (fun s => X s * Y s)) ≤
      ensExpect p (fun s => sq (X s)) * ensExpect p (fun s => sq (Y s))) ∧
    (finSum Omega p = 1 → sq (ensCov p X Y) ≤ ensVar p X * ensVar p Y) := by
  have h_lagrange_core : ∀ (U V : Fin Omega → F),
      finSum Omega (fun s => finSum Omega (fun t =>
        (p s * p t) * sq (U s * V t - U t * V s))) =
      2 * (ensExpect p (fun s => sq (U s)) * ensExpect p (fun s => sq (V s)) -
           sq (ensExpect p (fun s => U s * V s))) := by
    intro U V
    have h_inner_pt : ∀ (s t : Fin Omega),
        (p s * p t) * sq (U s * V t - U t * V s) =
          (((p s * sq (U s)) * (p t * sq (V t)) -
            2 * ((p s * (U s * V s)) * (p t * (U t * V t)))) +
           (p s * sq (V s)) * (p t * sq (U t))) := by
      intro s t
      rw [m39_sq_sub (U s * V t) (U t * V s),
          m39_sq_mul (U s) (V t), m39_sq_mul (U t) (V s),
          mul_add (p s * p t), mul_sub (p s * p t)]
      have ht1 : (p s * p t) * (sq (U s) * sq (V t)) =
          (p s * sq (U s)) * (p t * sq (V t)) :=
        mul_mul_mul_comm (p s) (p t) (sq (U s)) (sq (V t))
      have ht3 : (p s * p t) * (sq (U t) * sq (V s)) =
          (p s * sq (V s)) * (p t * sq (U t)) := by
        rw [mul_comm (sq (U t)) (sq (V s))]
        exact mul_mul_mul_comm (p s) (p t) (sq (V s)) (sq (U t))
      have ht2 : (p s * p t) * (2 * ((U s * V t) * (U t * V s))) =
          2 * ((p s * (U s * V s)) * (p t * (U t * V t))) := by
        have h_uv : (U s * V t) * (U t * V s) = (U s * V s) * (U t * V t) := by
          calc (U s * V t) * (U t * V s)
            _ = (U s * V t) * (V s * U t) := by rw [mul_comm (U t) (V s)]
            _ = (U s * V s) * (V t * U t) := mul_mul_mul_comm (U s) (V t) (V s) (U t)
            _ = (U s * V s) * (U t * V t) := by rw [mul_comm (V t) (U t)]
        rw [h_uv, ← mul_assoc (p s * p t) 2, mul_comm (p s * p t) 2, mul_assoc 2 (p s * p t),
            mul_mul_mul_comm (p s) (p t) (U s * V s) (U t * V t)]
      rw [ht1, ht2, ht3]
    have h_outer :
        finSum Omega (fun s => finSum Omega (fun t =>
          (p s * p t) * sq (U s * V t - U t * V s))) =
        ((ensExpect p (fun s => sq (U s)) * ensExpect p (fun s => sq (V s)) -
          2 * sq (ensExpect p (fun s => U s * V s))) +
         ensExpect p (fun s => sq (V s)) * ensExpect p (fun s => sq (U s))) := by
      calc finSum Omega (fun s => finSum Omega (fun t =>
              (p s * p t) * sq (U s * V t - U t * V s)))
        _ = finSum Omega (fun s =>
              ((p s * sq (U s)) * ensExpect p (fun t => sq (V t)) -
               2 * ((p s * (U s * V s)) * ensExpect p (fun t => U t * V t))) +
              (p s * sq (V s)) * ensExpect p (fun t => sq (U t))) := by
            apply finSum_congr
            intro s
            rw [finSum_congr (fun t => h_inner_pt s t), finSum_add, finSum_sub]
            unfold ensExpect
            rw [← mul_finSum Omega (p s * sq (U s)),
                ← mul_finSum Omega (p s * sq (V s)),
                ← mul_finSum Omega 2,
                ← mul_finSum Omega (p s * (U s * V s))]
        _ = ((ensExpect p (fun s => sq (U s)) * ensExpect p (fun t => sq (V t)) -
              2 * (ensExpect p (fun s => U s * V s) * ensExpect p (fun t => U t * V t))) +
             ensExpect p (fun s => sq (V s)) * ensExpect p (fun t => sq (U t))) := by
            rw [finSum_add, finSum_sub]
            unfold ensExpect
            rw [← m39_finSum_mul Omega (fun s => p s * sq (U s)),
                ← m39_finSum_mul Omega (fun s => p s * sq (V s)),
                ← mul_finSum Omega 2,
                ← m39_finSum_mul Omega (fun s => p s * (U s * V s))]
        _ = ((ensExpect p (fun s => sq (U s)) * ensExpect p (fun s => sq (V s)) -
              2 * sq (ensExpect p (fun s => U s * V s))) +
             ensExpect p (fun s => sq (V s)) * ensExpect p (fun s => sq (U s))) := rfl
    rw [h_outer]
    let A := ensExpect p (fun s => sq (U s)) * ensExpect p (fun s => sq (V s))
    let C2 := sq (ensExpect p (fun s => U s * V s))
    have h_sym : ensExpect p (fun s => sq (V s)) * ensExpect p (fun s => sq (U s)) = A :=
      mul_comm _ _
    rw [h_sym]
    calc (A - 2 * C2) + A
      _ = (A + (-(C2 + C2))) + A := by rw [m39_two_mul C2, sub_eq_add_neg]
      _ = (A + A) + (-(C2 + C2)) := by
          rw [add_assoc A (-(C2 + C2)) A, add_comm (-(C2 + C2)) A, ← add_assoc]
      _ = (A + A) - (C2 + C2) := (sub_eq_add_neg (A + A) (C2 + C2)).symm
      _ = 2 * (A - C2) := by
          rw [← m39_two_mul A, ← m39_two_mul C2, ← mul_sub 2 A C2]
  have h_cs_core : ∀ (U V : Fin Omega → F),
      sq (ensExpect p (fun s => U s * V s)) ≤
        ensExpect p (fun s => sq (U s)) * ensExpect p (fun s => sq (V s)) := by
    intro U V
    have h_dbl_nn : (0 : F) ≤
        finSum Omega (fun s => finSum Omega (fun t =>
          (p s * p t) * sq (U s * V t - U t * V s))) :=
      finSum_nonneg Omega _ (fun s =>
        finSum_nonneg Omega _ (fun t =>
          mul_nonneg (mul_nonneg (hp_nn s) (hp_nn t)) (sq_nonneg _)))
    rw [h_lagrange_core U V] at h_dbl_nn
    exact hyst_sub_nonneg_iff.mp (m39_nonneg_of_mul_pos_left two_pos h_dbl_nn)
  refine ⟨h_lagrange_core X Y, h_cs_core X Y, ?_⟩
  intro _
  unfold ensCov ensVar
  exact h_cs_core (fun s => X s - ensExpect p X) (fun s => Y s - ensExpect p Y)

theorem m39_fin2_lt0 : 0 < 2 := Nat.zero_lt_succ 1
theorem m39_fin2_lt1 : 1 < 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 0)

theorem m39_finSum_two (f : Fin 2 → F) :
    finSum 2 f = f ⟨0, m39_fin2_lt0⟩ + f ⟨1, m39_fin2_lt1⟩ := by
  show (0 + f ⟨0, _⟩) + f ⟨1, _⟩ = f ⟨0, m39_fin2_lt0⟩ + f ⟨1, m39_fin2_lt1⟩
  rw [zero_add]

private theorem m39_half_add_half : (1 : F) / 2 + (1 : F) / 2 = 1 := by
  rw [← m39_add_div 1 1 2]
  exact m39_div_self two_ne_zero

/-- Concrete two-point Rademacher `EnsembleSpace F 2` witness. -/
def rademacherEnsemble : EnsembleSpace F 2 where
  p := rademacherProb
  nonneg := fun _ => le_of_lt (div_pos OrderedField.zero_lt_one two_pos)
  sum_one := by
    rw [m39_finSum_two]
    exact m39_half_add_half

/-- **Theorem 39.4 (`rademacher_coin_flip_ensemble_witness`)**:
    Constructive non-vacuity witness for finite probability ensembles on `OrderedField F`:
    the two-point Rademacher coin flip `Omega = 2, p(0) = 1/2, p(1) = 1/2, ξ = (+σ, -σ)`
    satisfies `∀ s, 0 < p(s)`, `finSum 2 p = 1`, `ensExpect p ξ = 0`, `ensExpect p (ξ²) = σ²`,
    and `ensVar p ξ = σ²`! -/
theorem rademacher_coin_flip_ensemble_witness (sigma : F) :
    (∀ s : Fin 2, (0 : F) < rademacherProb (F := F) s) ∧
    (finSum 2 (rademacherProb (F := F)) = 1) ∧
    (rademacherNoise sigma ⟨0, m39_fin2_lt0⟩ = sigma) ∧
    (rademacherNoise sigma ⟨1, m39_fin2_lt1⟩ = -sigma) ∧
    (ensExpect rademacherProb (rademacherNoise sigma) = 0) ∧
    (ensExpect rademacherProb (fun s => sq (rademacherNoise sigma s)) = sq sigma) ∧
    (ensVar rademacherProb (rademacherNoise sigma) = sq sigma) := by
  have hp_pos : ∀ s : Fin 2, (0 : F) < rademacherProb (F := F) s :=
    fun _ => div_pos OrderedField.zero_lt_one two_pos
  have hp_one : finSum 2 (rademacherProb (F := F)) = 1 :=
    rademacherEnsemble.sum_one
  have h_mean : ensExpect rademacherProb (rademacherNoise sigma) = 0 := by
    unfold ensExpect
    rw [m39_finSum_two]
    show ((1 : F) / 2) * sigma + ((1 : F) / 2) * (-sigma) = 0
    rw [← mul_add ((1 : F) / 2) sigma (-sigma), add_neg_cancel, mul_zero]
  have h_sq : ensExpect rademacherProb (fun s => sq (rademacherNoise sigma s)) = sq sigma := by
    unfold ensExpect
    rw [m39_finSum_two]
    show ((1 : F) / 2) * sq sigma + ((1 : F) / 2) * sq (-sigma) = sq sigma
    rw [m39_sq_neg, ← add_mul ((1 : F) / 2) ((1 : F) / 2) (sq sigma),
        m39_half_add_half, one_mul]
  have h_var : ensVar rademacherProb (rademacherNoise sigma) = sq sigma := by
    unfold ensVar
    rw [(ensExpect_variance_nonneg_and_decomposition rademacherProb (rademacherNoise sigma)
          rademacherEnsemble.nonneg hp_one).2.1,
        h_sq, h_mean, m39_sq_zero, sub_zero]
  exact ⟨hp_pos, hp_one, rfl, rfl, h_mean, h_sq, h_var⟩

theorem m39_fin4_lt0 : 0 < 4 := Nat.zero_lt_succ 3
theorem m39_fin4_lt1 : 1 < 4 := Nat.succ_lt_succ (Nat.zero_lt_succ 2)
theorem m39_fin4_lt2 : 2 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
theorem m39_fin4_lt3 : 3 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))

theorem m39_finSum_four (f : Fin 4 → F) :
    finSum 4 f =
      ((f ⟨0, m39_fin4_lt0⟩ + f ⟨1, m39_fin4_lt1⟩) + f ⟨2, m39_fin4_lt2⟩) + f ⟨3, m39_fin4_lt3⟩ := by
  show (((0 + f ⟨0, _⟩) + f ⟨1, _⟩) + f ⟨2, _⟩) + f ⟨3, _⟩ =
       ((f ⟨0, m39_fin4_lt0⟩ + f ⟨1, m39_fin4_lt1⟩) + f ⟨2, m39_fin4_lt2⟩) + f ⟨3, m39_fin4_lt3⟩
  rw [zero_add]

theorem m39_quarter_sum_four :
    ((((1 : F) / 4 + (1 : F) / 4) + (1 : F) / 4) + (1 : F) / 4) = 1 := by
  rw [← m39_add_div 1 1 4, ← m39_add_div (1 + 1) 1 4, ← m39_add_div ((1 + 1) + 1) 1 4]
  have h4 : (((1 : F) + 1) + 1) + 1 = 4 := by
    show (((1 : F) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    exact add_assoc (1 + 1) 1 1
  rw [h4]
  exact m39_div_self four_ne_zero

/-- **Theorem 39.5 (`independent_two_rademacher_ensemble_witness`)**:
    Constructive 4-state (`Omega = 4`, `p(s) = 1/4`) product Rademacher witness proving non-vacuity
    of **two uncorrelated independent thermal noise sources** `(ξ₁, ξ₂)` with arbitrary amplitudes
    `σ₁, σ₂ : F` (`E[ξ₁] = 0`, `E[ξ₂] = 0`, `E[ξ₁²] = σ₁²`, `E[ξ₂²] = σ₂²`, `E[ξ₁ ξ₂] = 0`). -/
theorem independent_two_rademacher_ensemble_witness (sigma1 sigma2 : F) :
    (∀ s : Fin 4, (0 : F) < rademacherPairProb (F := F) s) ∧
    (finSum 4 (rademacherPairProb (F := F)) = 1) ∧
    (ensExpect rademacherPairProb (rademacherPairNoise1 sigma1) = 0) ∧
    (ensExpect rademacherPairProb (rademacherPairNoise2 sigma2) = 0) ∧
    (ensExpect rademacherPairProb (fun s => sq (rademacherPairNoise1 sigma1 s)) = sq sigma1) ∧
    (ensExpect rademacherPairProb (fun s => sq (rademacherPairNoise2 sigma2 s)) = sq sigma2) ∧
    (ensExpect rademacherPairProb
      (fun s => rademacherPairNoise1 sigma1 s * rademacherPairNoise2 sigma2 s) = 0) := by
  have hp_pos : ∀ s : Fin 4, (0 : F) < rademacherPairProb (F := F) s :=
    fun _ => div_pos OrderedField.zero_lt_one four_pos
  have hp_one : finSum 4 (rademacherPairProb (F := F)) = 1 := by
    rw [m39_finSum_four]
    exact m39_quarter_sum_four
  have hm1 : ensExpect rademacherPairProb (rademacherPairNoise1 sigma1) = 0 := by
    unfold ensExpect
    rw [m39_finSum_four]
    show ((((1 : F) / 4) * sigma1 + ((1 : F) / 4) * sigma1) + ((1 : F) / 4) * (-sigma1)) +
         ((1 : F) / 4) * (-sigma1) = 0
    rw [← mul_add ((1 : F) / 4) sigma1 sigma1,
        add_assoc (((1 : F) / 4) * (sigma1 + sigma1)),
        ← mul_add ((1 : F) / 4) (-sigma1) (-sigma1),
        ← mul_add ((1 : F) / 4) (sigma1 + sigma1) ((-sigma1) + (-sigma1)),
        ← neg_add sigma1 sigma1, add_neg_cancel, mul_zero]
  have hm2 : ensExpect rademacherPairProb (rademacherPairNoise2 sigma2) = 0 := by
    unfold ensExpect
    rw [m39_finSum_four]
    show ((((1 : F) / 4) * sigma2 + ((1 : F) / 4) * (-sigma2)) + ((1 : F) / 4) * sigma2) +
         ((1 : F) / 4) * (-sigma2) = 0
    rw [← mul_add ((1 : F) / 4) sigma2 (-sigma2), add_neg_cancel, mul_zero, zero_add,
        ← mul_add ((1 : F) / 4) sigma2 (-sigma2), add_neg_cancel, mul_zero]
  have hv1 :
      ensExpect rademacherPairProb (fun s => sq (rademacherPairNoise1 sigma1 s)) = sq sigma1 := by
    unfold ensExpect
    rw [m39_finSum_four]
    show ((((1 : F) / 4) * sq sigma1 + ((1 : F) / 4) * sq sigma1) +
          ((1 : F) / 4) * sq (-sigma1)) + ((1 : F) / 4) * sq (-sigma1) = sq sigma1
    rw [m39_sq_neg, ← add_mul, ← add_mul, ← add_mul, m39_quarter_sum_four, one_mul]
  have hv2 :
      ensExpect rademacherPairProb (fun s => sq (rademacherPairNoise2 sigma2 s)) = sq sigma2 := by
    unfold ensExpect
    rw [m39_finSum_four]
    show ((((1 : F) / 4) * sq sigma2 + ((1 : F) / 4) * sq (-sigma2)) +
          ((1 : F) / 4) * sq sigma2) + ((1 : F) / 4) * sq (-sigma2) = sq sigma2
    rw [m39_sq_neg, ← add_mul, ← add_mul, ← add_mul, m39_quarter_sum_four, one_mul]
  have hind :
      ensExpect rademacherPairProb
        (fun s => rademacherPairNoise1 sigma1 s * rademacherPairNoise2 sigma2 s) = 0 := by
    unfold ensExpect
    rw [m39_finSum_four]
    show ((((1 : F) / 4) * (sigma1 * sigma2) + ((1 : F) / 4) * (sigma1 * (-sigma2))) +
          ((1 : F) / 4) * ((-sigma1) * sigma2)) + ((1 : F) / 4) * ((-sigma1) * (-sigma2)) = 0
    rw [mul_neg sigma1 sigma2, neg_mul sigma1 sigma2, neg_mul_neg sigma1 sigma2,
        ← mul_add ((1 : F) / 4) (sigma1 * sigma2) (-(sigma1 * sigma2)),
        add_neg_cancel, mul_zero, zero_add,
        ← mul_add ((1 : F) / 4) (-(sigma1 * sigma2)) (sigma1 * sigma2),
        neg_add_cancel, mul_zero]
  exact ⟨hp_pos, hp_one, hm1, hm2, hv1, hv2, hind⟩

/-! ### Part 2: Exact Step-Size-Invariant Implicit-Midpoint Johnson-Nyquist Fluctuation-Dissipation Theorem -/

/-- Helper (`m39_four_mul_half`): `(4 * K) * (x / 2) = (2 * K) * x`. -/
theorem m39_four_mul_half (K x : F) : (4 * K) * (x / 2) = (2 * K) * x := by
  rw [m39_four_eq_two_mul_two, mul_assoc 2 2 K, mul_comm 2 (2 * K),
      mul_assoc (2 * K) 2 (x / 2), mul_div_cancel_left x two_ne_zero]

/-- Helper (`m39_midpoint_linear_step_iff`): Single-sample Implicit-Midpoint linear branch equivalence
    `M * (x1 - x0) = dt * (-(K * ((x1 + x0) / 2)) + f) ↔ (2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f`. -/
theorem m39_midpoint_linear_step_iff (M K dt x0 x1 f : F) :
    M * (x1 - x0) = dt * (-(K * ((x1 + x0) / 2)) + f) ↔
      (2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f := by
  have h_lhs : (M * (x1 - x0)) * 2 = (2 * M) * x1 - (2 * M) * x0 := by
    calc (M * (x1 - x0)) * 2
      _ = 2 * (M * (x1 - x0)) := mul_comm _ 2
      _ = (2 * M) * (x1 - x0) := (mul_assoc 2 M (x1 - x0)).symm
      _ = (2 * M) * x1 - (2 * M) * x0 := mul_sub (2 * M) x1 x0
  have h_rhs :
      (dt * (-(K * ((x1 + x0) / 2)) + f)) * 2 =
        (-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f := by
    calc (dt * (-(K * ((x1 + x0) / 2)) + f)) * 2
      _ = (dt * (-(K * ((x1 + x0) / 2)))) * 2 + (dt * f) * 2 := by
          rw [mul_add dt, add_mul]
      _ = -((dt * K) * (((x1 + x0) / 2) * 2)) + 2 * dt * f := by
          rw [mul_neg dt, neg_mul, ← mul_assoc dt K ((x1 + x0) / 2),
              mul_assoc (dt * K) ((x1 + x0) / 2) 2,
              mul_comm (dt * f) 2, ← mul_assoc 2 dt f]
      _ = -((dt * K) * (x1 + x0)) + 2 * dt * f := by
          rw [div_mul_cancel (x1 + x0) two_ne_zero]
      _ = (-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f := by
          rw [mul_add (dt * K) x1 x0, neg_add, ← sub_eq_add_neg]
  have h_rearr :
      ((2 * M) * x1 - (2 * M) * x0 = (-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f) ↔
      ((2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f) := by
    constructor
    · intro h
      have h1 := congrArg (fun z => z + ((2 * M) * x0 + (dt * K) * x1)) h
      dsimp at h1
      have hl : ((2 * M) * x1 - (2 * M) * x0) + ((2 * M) * x0 + (dt * K) * x1) =
          (2 * M + dt * K) * x1 := by
        rw [← add_assoc, sub_add_cancel, ← add_mul]
      have hr : ((-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f) + ((2 * M) * x0 + (dt * K) * x1) =
          (2 * M - dt * K) * x0 + 2 * dt * f := by
        calc ((-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f) + ((2 * M) * x0 + (dt * K) * x1)
          _ = ((-((dt * K) * x1) + (dt * K) * x1) + ((2 * M) * x0 - (dt * K) * x0)) + 2 * dt * f := by
              rw [sub_eq_add_neg (-((dt * K) * x1)),
                  add_comm ((2 * M) * x0) ((dt * K) * x1),
                  add_assoc (-((dt * K) * x1) + -((dt * K) * x0)) (2 * dt * f) ((dt * K) * x1 + (2 * M) * x0),
                  add_comm (2 * dt * f) ((dt * K) * x1 + (2 * M) * x0),
                  ← add_assoc (-((dt * K) * x1) + -((dt * K) * x0)) ((dt * K) * x1 + (2 * M) * x0) (2 * dt * f),
                  add_add_add_comm (-((dt * K) * x1)) (-((dt * K) * x0)) ((dt * K) * x1) ((2 * M) * x0),
                  add_comm (-((dt * K) * x0)) ((2 * M) * x0),
                  ← sub_eq_add_neg ((2 * M) * x0) ((dt * K) * x0)]
          _ = (2 * M - dt * K) * x0 + 2 * dt * f := by
              rw [neg_add_cancel, zero_add, ← sub_mul]
      rw [hl, hr] at h1
      exact h1
    · intro h
      have h1 := congrArg (fun z => z - ((2 * M) * x0 + (dt * K) * x1)) h
      dsimp at h1
      have hl : (2 * M + dt * K) * x1 - ((2 * M) * x0 + (dt * K) * x1) =
          (2 * M) * x1 - (2 * M) * x0 := by
        rw [add_mul (2 * M) (dt * K) x1, sub_eq_add_neg, neg_add ((2 * M) * x0) ((dt * K) * x1),
            add_comm (-((2 * M) * x0)) (-((dt * K) * x1)),
            add_assoc ((2 * M) * x1) ((dt * K) * x1) (-((dt * K) * x1) + -((2 * M) * x0)),
            ← add_assoc ((dt * K) * x1) (-((dt * K) * x1)) (-((2 * M) * x0)),
            add_neg_cancel, zero_add, ← sub_eq_add_neg]
      have hr : ((2 * M - dt * K) * x0 + 2 * dt * f) - ((2 * M) * x0 + (dt * K) * x1) =
          (-((dt * K) * x1) - (dt * K) * x0) + 2 * dt * f := by
        rw [sub_mul (2 * M) (dt * K) x0, sub_eq_add_neg ((2 * M) * x0) ((dt * K) * x0),
            sub_eq_add_neg (((2 * M) * x0 + -((dt * K) * x0)) + 2 * dt * f),
            neg_add ((2 * M) * x0) ((dt * K) * x1),
            add_comm (((2 * M) * x0 + -((dt * K) * x0))) (2 * dt * f),
            add_assoc (2 * dt * f) ((2 * M) * x0 + -((dt * K) * x0)) (-((2 * M) * x0) + -((dt * K) * x1)),
            add_add_add_comm ((2 * M) * x0) (-((dt * K) * x0)) (-((2 * M) * x0)) (-((dt * K) * x1)),
            add_neg_cancel, zero_add,
            add_comm (-((dt * K) * x0)) (-((dt * K) * x1)),
            ← sub_eq_add_neg (-((dt * K) * x1)) ((dt * K) * x0),
            add_comm (2 * dt * f)]
      rw [hl, hr] at h1
      exact h1
  constructor
  · intro h
    have h2 : (M * (x1 - x0)) * 2 = (dt * (-(K * ((x1 + x0) / 2)) + f)) * 2 := by rw [h]
    rw [h_lhs, h_rhs] at h2
    exact h_rearr.mp h2
  · intro h
    apply eq_of_mul_right_cancel two_ne_zero
    rw [h_lhs, h_rhs]
    exact h_rearr.mpr h

/-- **Theorem 39.6 (`implicit_midpoint_rc_langevin_step_solvability`)**:
    For `0 < C`, `0 < G`, `0 < dt`, the Implicit-Midpoint shunt R-C Langevin denominator
    `2 * C + dt * G` is strictly positive, and the Implicit-Midpoint branch law is uniquely
    solvable sample-by-sample as `v1 s = ((2 * C - dt * G) * v0 s + 2 * dt * i_N s) / (2 * C + dt * G)`. -/
theorem implicit_midpoint_rc_langevin_step_solvability {Omega : Nat}
    {C G dt : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (v0 v1 i_N : Fin Omega → F) :
    ((0 : F) < 2 * C + dt * G) ∧
    ((∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s)) ↔
     (∀ s : Fin Omega, v1 s = ((2 * C - dt * G) * v0 s + 2 * dt * i_N s) / (2 * C + dt * G))) := by
  have hD_pos : (0 : F) < 2 * C + dt * G :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG)
  have hD_ne : 2 * C + dt * G ≠ 0 := ne_of_gt hD_pos
  refine ⟨hD_pos, ?_⟩
  constructor
  · intro h s
    exact (eq_div_iff_mul_eq hD_ne).mpr ((m39_midpoint_linear_step_iff C G dt (v0 s) (v1 s) (i_N s)).mp (h s))
  · intro h s
    exact (m39_midpoint_linear_step_iff C G dt (v0 s) (v1 s) (i_N s)).mpr ((eq_div_iff_mul_eq hD_ne).mp (h s))

/-- Helper (`m39_midpoint_samplewise_energy_identity`):
    Exact samplewise energy increment identity for ANY Implicit-Midpoint linear dissipative branch
    `(2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f` (`2 * M + dt * K ≠ 0`):
    `(M * sq x1) / 2 - (M * sq x0) / 2 =
      ((2 * M * dt) / sq (2 * M + dt * K)) *
        ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + (2 * M - dt * K) * (x0 * f))`. -/
theorem m39_midpoint_samplewise_energy_identity
    {M K dt x0 x1 f : F}
    (hD_ne : 2 * M + dt * K ≠ 0)
    (h_lin : (2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f) :
    (M * sq x1) / 2 - (M * sq x0) / 2 =
      ((2 * M * dt) / sq (2 * M + dt * K)) *
        ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + (2 * M - dt * K) * (x0 * f)) := by
  let D := 2 * M + dt * K
  let N := 2 * M - dt * K
  have hD2_ne : sq D ≠ 0 := mul_ne_zero hD_ne hD_ne
  apply eq_of_mul_right_cancel hD2_ne
  apply eq_of_mul_right_cancel two_ne_zero
  have h_lhs : (((M * sq x1) / 2 - (M * sq x0) / 2) * sq D) * 2 =
      M * (sq (D * x1) - sq (D * x0)) := by
    calc (((M * sq x1) / 2 - (M * sq x0) / 2) * sq D) * 2
      _ = (((M * sq x1) / 2 - (M * sq x0) / 2) * 2) * sq D := by
          rw [mul_assoc _ (sq D) 2, mul_comm (sq D) 2, ← mul_assoc]
      _ = (M * sq x1 - M * sq x0) * sq D := by
          rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
      _ = M * (sq D * sq x1 - sq D * sq x0) := by
          rw [← mul_sub M (sq x1) (sq x0), mul_assoc M, sub_mul,
              mul_comm (sq x1) (sq D), mul_comm (sq x0) (sq D)]
      _ = M * (sq (D * x1) - sq (D * x0)) := by rw [← m39_sq_mul D x1, ← m39_sq_mul D x0]
  have h_diff_Dx :
      sq (D * x1) - sq (D * x0) =
        (4 * sq dt * sq f - (4 * ((2 * M) * (dt * K))) * sq x0) +
        (4 * dt * N) * (x0 * f) := by
    rw [h_lin, m39_sq_add (N * x0) (2 * dt * f), m39_sq_mul N x0, m39_sq_mul (2 * dt) f, m39_sq_mul D x0]
    have h2dt_sq : sq (2 * dt) = 4 * sq dt := by
      rw [m39_sq_mul 2 dt]
      have h22 : sq (2 : F) = 4 := m39_four_eq_two_mul_two.symm
      rw [h22]
    have h_cross : 2 * ((N * x0) * (2 * dt * f)) = (4 * dt * N) * (x0 * f) := by
      calc 2 * ((N * x0) * (2 * dt * f))
        _ = 2 * ((N * (2 * dt)) * (x0 * f)) := by
            rw [mul_mul_mul_comm N x0 (2 * dt) f]
        _ = ((2 * 2) * dt * N) * (x0 * f) := by
            rw [← mul_assoc 2 (N * (2 * dt)) (x0 * f),
                mul_comm N (2 * dt), ← mul_assoc 2 (2 * dt) N, ← mul_assoc 2 2 dt]
        _ = (4 * dt * N) * (x0 * f) := by rw [← m39_four_eq_two_mul_two]
    have h_nd : sq N * sq x0 - sq D * sq x0 = -((4 * ((2 * M) * (dt * K))) * sq x0) := by
      rw [← sub_mul (sq N) (sq D) (sq x0)]
      show (sq (2 * M - dt * K) - sq (2 * M + dt * K)) * sq x0 = _
      rw [m39_sq_sub_sub_sq_add (2 * M) (dt * K), neg_mul]
    rw [h2dt_sq, h_cross]
    calc ((sq N * sq x0 + (4 * dt * N) * (x0 * f)) + (4 * sq dt) * sq f) - sq D * sq x0
      _ = ((4 * sq dt) * sq f + (sq N * sq x0 - sq D * sq x0)) + (4 * dt * N) * (x0 * f) := by
          rw [add_comm (sq N * sq x0) ((4 * dt * N) * (x0 * f)),
              add_assoc ((4 * dt * N) * (x0 * f)) (sq N * sq x0) ((4 * sq dt) * sq f),
              add_comm (sq N * sq x0) ((4 * sq dt) * sq f),
              sub_eq_add_neg,
              add_assoc ((4 * dt * N) * (x0 * f)) ((4 * sq dt) * sq f + sq N * sq x0) (-(sq D * sq x0)),
              add_assoc ((4 * sq dt) * sq f) (sq N * sq x0) (-(sq D * sq x0)),
              ← sub_eq_add_neg (sq N * sq x0) (sq D * sq x0),
              add_comm ((4 * dt * N) * (x0 * f))]
      _ = (4 * sq dt * sq f - (4 * ((2 * M) * (dt * K))) * sq x0) + (4 * dt * N) * (x0 * f) := by
          rw [h_nd, ← sub_eq_add_neg]
  have h_rhs :
      ((((2 * M * dt) / sq D) *
        ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + N * (x0 * f))) * sq D) * 2 =
      M * ((4 * sq dt * sq f - (4 * ((2 * M) * (dt * K))) * sq x0) + (4 * dt * N) * (x0 * f)) := by
    have h_cancel_D2 :
        (((2 * M * dt) / sq D) *
          ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + N * (x0 * f))) * sq D =
        (2 * M * dt) * ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + N * (x0 * f)) := by
      rw [mul_comm (((2 * M * dt) / sq D)) _,
          mul_assoc _ ((2 * M * dt) / sq D) (sq D),
          div_mul_cancel _ hD2_ne, mul_comm]
    have h_4K_half : (4 * K) * ((M * sq x0) / 2) = (2 * K * M) * sq x0 := by
      rw [m39_four_mul_half K (M * sq x0), mul_assoc (2 * K) M (sq x0)]
    rw [h_cancel_D2, h_4K_half]
    calc ((2 * M * dt) * ((dt * sq f - (2 * K * M) * sq x0) + N * (x0 * f))) * 2
      _ = (M * (4 * dt)) * ((dt * sq f - (2 * K * M) * sq x0) + N * (x0 * f)) := by
          rw [mul_comm _ 2, ← mul_assoc 2 (2 * M * dt) _,
              mul_assoc 2 M dt, ← mul_assoc 2 2 (M * dt), ← m39_four_eq_two_mul_two,
              ← mul_assoc 4 M dt, mul_comm 4 M, mul_assoc M 4 dt]
      _ = M * ((4 * dt) * ((dt * sq f - (2 * K * M) * sq x0) + N * (x0 * f))) :=
          mul_assoc M (4 * dt) _
      _ = M * ((4 * sq dt * sq f - (4 * ((2 * M) * (dt * K))) * sq x0) +
               (4 * dt * N) * (x0 * f)) := by
          apply congrArg (fun z => M * z)
          rw [mul_add (4 * dt), mul_sub (4 * dt)]
          have p1 : (4 * dt) * (dt * sq f) = 4 * sq dt * sq f := by
            unfold sq
            rw [← mul_assoc (4 * dt) dt (f * f), mul_assoc 4 dt dt]
          have p2 : (4 * dt) * ((2 * K * M) * sq x0) = (4 * ((2 * M) * (dt * K))) * sq x0 := by
            rw [← mul_assoc (4 * dt) (2 * K * M) (sq x0)]
            apply congrArg (fun z => z * sq x0)
            calc (4 * dt) * ((2 * K) * M)
              _ = 4 * (dt * ((2 * K) * M)) := mul_assoc 4 dt _
              _ = 4 * ((2 * M) * (dt * K)) := by
                  apply congrArg (fun z => 4 * z)
                  rw [mul_comm (2 * K) M, ← mul_assoc M 2 K, mul_comm M 2,
                      ← mul_assoc dt (2 * M) K, mul_comm dt (2 * M), mul_assoc (2 * M) dt K]
          have p3 : (4 * dt) * (N * (x0 * f)) = (4 * dt * N) * (x0 * f) :=
            (mul_assoc (4 * dt) N (x0 * f)).symm
          rw [p1, p2, p3]
  rw [h_lhs, h_diff_Dx, h_rhs]

/-- **Theorem 39.7 (`emergent_implicit_midpoint_rc_energy_evolution`)**:
    **Exact Non-Approximate Step-Size-Invariant Ensemble Energy Evolution Identity**:
    For a capacitor `0 < C` shunted by conductance `0 < G` over ANY discrete time step `0 < dt`
    (even huge `dt`!) driven by an uncorrelated thermal current fluctuation `i_N`
    (`ensExpect p (fun s => v0 s * i_N s) = 0`) obeying the Implicit-Midpoint branch law
    `∀ s, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s)`:
    `E[(C v1²)/2] - E[(C v0²)/2] = ((2 * C * dt) / (2 * C + dt * G)²) * (dt * E[i_N²] - 4 * G * E[(C v0²)/2])`! -/
theorem emergent_implicit_midpoint_rc_energy_evolution {Omega : Nat}
    {C G dt : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p v0 v1 i_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_step : ∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s)) :
    ensExpect p (fun s => (C * sq (v1 s)) / 2) - ensExpect p (fun s => (C * sq (v0 s)) / 2) =
      ((2 * C * dt) / sq (2 * C + dt * G)) *
        (dt * ensExpect p (fun s => sq (i_N s)) -
         4 * G * ensExpect p (fun s => (C * sq (v0 s)) / 2)) := by
  have hD_pos : (0 : F) < 2 * C + dt * G :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG)
  have hD_ne : 2 * C + dt * G ≠ 0 := ne_of_gt hD_pos
  have h_pt : ∀ s : Fin Omega,
      (C * sq (v1 s)) / 2 - (C * sq (v0 s)) / 2 =
        ((2 * C * dt) / sq (2 * C + dt * G)) *
          ((dt * sq (i_N s) - 4 * G * ((C * sq (v0 s)) / 2)) +
           (2 * C - dt * G) * (v0 s * i_N s)) :=
    fun s => m39_midpoint_samplewise_energy_identity hD_ne
      ((m39_midpoint_linear_step_iff C G dt (v0 s) (v1 s) (i_N s)).mp (h_step s))
  rw [← ensExpect_sub, ensExpect_congr p h_pt,
      ensExpect_smul p ((2 * C * dt) / sq (2 * C + dt * G)),
      ensExpect_add, ensExpect_sub,
      ensExpect_smul p dt (fun s => sq (i_N s)),
      ensExpect_smul p (4 * G) (fun s => (C * sq (v0 s)) / 2),
      ensExpect_smul p (2 * C - dt * G) (fun s => v0 s * i_N s),
      h_uncorr, mul_zero, add_zero]

/-- **Theorem 39.8 (`emergent_implicit_midpoint_fluctuation_dissipation_iff`)**:
    **Membraneless GF5 Vortex Exact Step-Size-Invariant Implicit-Midpoint Johnson-Nyquist Fluctuation-Dissipation Theorem**:
    For ANY `0 < C`, `0 < G`, and ANY discrete time step `0 < dt` (with ZERO `dt → 0` truncation error!),
    under uncorrelated thermal current noise `ensExpect p (fun s => v0 s * i_N s) = 0` and
    initial Maxwell-Boltzmann equipartition `ensExpect p (fun s => (C * sq (v0 s)) / 2) = kB_T / 2`:
    Thermal equipartition is stationary (`ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2`)
    **IF AND ONLY IF** the **Johnson-Nyquist Fluctuation-Dissipation Law** holds:
    `ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt`! -/
theorem emergent_implicit_midpoint_fluctuation_dissipation_iff {Omega : Nat}
    {C G dt kB_T : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p v0 v1 i_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_step : ∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s))
    (h_eq0 : ensExpect p (fun s => (C * sq (v0 s)) / 2) = kB_T / 2) :
    ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2 ↔
      ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt := by
  have h_evol := emergent_implicit_midpoint_rc_energy_evolution hC hG hdt p v0 v1 i_N h_uncorr h_step
  rw [h_eq0, m39_four_mul_half G kB_T] at h_evol
  have hD_pos : (0 : F) < 2 * C + dt * G :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG)
  have h_pref_pos : (0 : F) < (2 * C * dt) / sq (2 * C + dt * G) :=
    div_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hC) hdt)
            (sq_pos_of_ne_zero (ne_of_gt hD_pos))
  have h_pref_ne : (2 * C * dt) / sq (2 * C + dt * G) ≠ 0 := ne_of_gt h_pref_pos
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  calc ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2
    _ ↔ ensExpect p (fun s => (C * sq (v1 s)) / 2) - kB_T / 2 = 0 := sub_eq_zero_iff.symm
    _ ↔ ((2 * C * dt) / sq (2 * C + dt * G)) *
          (dt * ensExpect p (fun s => sq (i_N s)) - 2 * G * kB_T) = 0 := by rw [h_evol]
    _ ↔ dt * ensExpect p (fun s => sq (i_N s)) - 2 * G * kB_T = 0 :=
        m39_mul_eq_zero_iff_right h_pref_ne
    _ ↔ dt * ensExpect p (fun s => sq (i_N s)) = 2 * G * kB_T := sub_eq_zero_iff
    _ ↔ ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt := (eq_div_iff_mul_eq hdt_ne).symm

/-- **Theorem 39.9 (`emergent_implicit_midpoint_equipartition_geometric_convergence`)**:
    **Exact Exponential Geometric Contraction of Equipartition Discrepancy**:
    Under the Johnson-Nyquist Fluctuation-Dissipation Law `ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt`,
    for EVERY initial distribution `v0` (arbitrarily far from thermal equilibrium!) and EVERY `dt > 0`:
    1. `E[(C v1²)/2] - kB_T / 2 = ((2 * C - dt * G) / (2 * C + dt * G))² * (E[(C v0²)/2] - kB_T / 2)`,
    2. `0 ≤ ((2 * C - dt * G) / (2 * C + dt * G))² < 1`! -/
theorem emergent_implicit_midpoint_equipartition_geometric_convergence {Omega : Nat}
    {C G dt kB_T : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p v0 v1 i_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_step : ∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s))
    (h_fdt : ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt) :
    (ensExpect p (fun s => (C * sq (v1 s)) / 2) - kB_T / 2 =
      sq ((2 * C - dt * G) / (2 * C + dt * G)) *
        (ensExpect p (fun s => (C * sq (v0 s)) / 2) - kB_T / 2)) ∧
    ((0 : F) ≤ sq ((2 * C - dt * G) / (2 * C + dt * G))) ∧
    (sq ((2 * C - dt * G) / (2 * C + dt * G)) < 1) := by
  have hD_pos : (0 : F) < 2 * C + dt * G :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG)
  have hD_ne : 2 * C + dt * G ≠ 0 := ne_of_gt hD_pos
  have hD2_pos : (0 : F) < sq (2 * C + dt * G) := sq_pos_of_ne_zero hD_ne
  have hD2_ne : sq (2 * C + dt * G) ≠ 0 := ne_of_gt hD2_pos
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h_one_minus_rho :
      1 - sq ((2 * C - dt * G) / (2 * C + dt * G)) =
        (4 * ((2 * C) * (dt * G))) / sq (2 * C + dt * G) := by
    rw [m39_sq_div hD_ne, ← m39_div_self hD2_ne, ← m39_sub_div,
        m39_sq_add_sub_sq_sub (2 * C) (dt * G)]
  have h_rho_lt_one : sq ((2 * C - dt * G) / (2 * C + dt * G)) < 1 := by
    apply lt_of_sub_pos
    rw [h_one_minus_rho]
    exact div_pos
      (OrderedField.mul_pos four_pos
        (OrderedField.mul_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG)))
      hD2_pos
  have h_evol := emergent_implicit_midpoint_rc_energy_evolution hC hG hdt p v0 v1 i_N h_uncorr h_step
  rw [h_fdt, mul_div_cancel_left (2 * G * kB_T) hdt_ne, ← m39_four_mul_half G kB_T] at h_evol
  let U1 := ensExpect p (fun s => (C * sq (v1 s)) / 2)
  let U0 := ensExpect p (fun s => (C * sq (v0 s)) / 2)
  have h_contract :
      U1 - kB_T / 2 = sq ((2 * C - dt * G) / (2 * C + dt * G)) * (U0 - kB_T / 2) := by
    calc U1 - kB_T / 2
      _ = (U1 - U0) + (U0 - kB_T / 2) := (sub_add_sub_cancel U1 U0 (kB_T / 2)).symm
      _ = ((2 * C * dt) / sq (2 * C + dt * G)) * ((4 * G) * (kB_T / 2 - U0)) + (U0 - kB_T / 2) := by
          rw [h_evol, ← mul_sub (4 * G) (kB_T / 2) U0]
      _ = (1 - ((2 * C * dt) * (4 * G)) / sq (2 * C + dt * G)) * (U0 - kB_T / 2) := by
          have h_neg_flip : kB_T / 2 - U0 = -(U0 - kB_T / 2) := (neg_sub U0 (kB_T / 2)).symm
          have h_rate_combine :
              ((2 * C * dt) / sq (2 * C + dt * G)) * (4 * G) =
                ((2 * C * dt) * (4 * G)) / sq (2 * C + dt * G) := by
            rw [div_eq_mul_inv (2 * C * dt), div_eq_mul_inv ((2 * C * dt) * (4 * G)),
                mul_assoc (2 * C * dt) (inv (sq (2 * C + dt * G))) (4 * G),
                mul_comm (inv (sq (2 * C + dt * G))) (4 * G),
                ← mul_assoc (2 * C * dt) (4 * G)]
          rw [h_neg_flip, mul_neg (4 * G), mul_neg ((2 * C * dt) / sq (2 * C + dt * G)),
              ← mul_assoc ((2 * C * dt) / sq (2 * C + dt * G)) (4 * G) (U0 - kB_T / 2),
              h_rate_combine, add_comm, ← sub_eq_add_neg,
              sub_mul 1 (((2 * C * dt) * (4 * G)) / sq (2 * C + dt * G)) (U0 - kB_T / 2),
              one_mul]
      _ = sq ((2 * C - dt * G) / (2 * C + dt * G)) * (U0 - kB_T / 2) := by
          have h_num : (2 * C * dt) * (4 * G) = 4 * ((2 * C) * (dt * G)) := by
            calc ((2 * C) * dt) * (4 * G)
              _ = ((2 * C) * 4) * (dt * G) := mul_mul_mul_comm (2 * C) dt 4 G
              _ = 4 * ((2 * C) * (dt * G)) := by
                  rw [mul_comm (2 * C) 4, mul_assoc 4 (2 * C) (dt * G)]
          have h_id : 1 - (4 * ((2 * C) * (dt * G))) / sq (2 * C + dt * G) =
              sq ((2 * C - dt * G) / (2 * C + dt * G)) := by
            rw [← h_one_minus_rho, sub_eq_add_neg 1, neg_sub, add_comm, sub_add_cancel]
          rw [h_num, h_id]
  exact ⟨h_contract, sq_nonneg _, h_rho_lt_one⟩

/-- **Theorem 39.10 (`emergent_multi_step_equipartition_geometric_convergence`)**:
    Multi-step `K`-step discrete Langevin trajectory induction (`K : Nat`):
    under step-by-step uncorrelated Johnson-Nyquist thermal current noise `E[(i_N k)²] = (2 * G * kB_T) / dt`,
    the equipartition discrepancy contracts geometrically as `ρ^K` across `K` arbitrary-`dt` steps! -/
theorem emergent_multi_step_equipartition_geometric_convergence {Omega : Nat}
    {C G dt kB_T : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p : Fin Omega → F)
    (v i_N : Nat → Fin Omega → F)
    (h_uncorr : ∀ k : Nat, ensExpect p (fun s => v k s * i_N k s) = 0)
    (h_step : ∀ (k : Nat) (s : Fin Omega),
      C * (v (k + 1) s - v k s) = dt * (-(G * ((v (k + 1) s + v k s) / 2)) + i_N k s))
    (h_fdt : ∀ k : Nat, ensExpect p (fun s => sq (i_N k s)) = (2 * G * kB_T) / dt)
    (K : Nat) :
    ensExpect p (fun s => (C * sq (v K s)) / 2) - kB_T / 2 =
      m39_powF (sq ((2 * C - dt * G) / (2 * C + dt * G))) K *
        (ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2) := by
  induction K with
  | zero =>
    show ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2 =
         1 * (ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2)
    exact (one_mul _).symm
  | succ k ih =>
    have h_k := (emergent_implicit_midpoint_equipartition_geometric_convergence
      hC hG hdt p (v k) (v (k + 1)) (i_N k) (h_uncorr k) (h_step k) (h_fdt k)).1
    rw [h_k, ih]
    show sq ((2 * C - dt * G) / (2 * C + dt * G)) *
           (m39_powF (sq ((2 * C - dt * G) / (2 * C + dt * G))) k *
             (ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2)) =
         (m39_powF (sq ((2 * C - dt * G) / (2 * C + dt * G))) k *
           sq ((2 * C - dt * G) / (2 * C + dt * G))) *
           (ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2)
    rw [← mul_assoc, mul_comm (sq ((2 * C - dt * G) / (2 * C + dt * G)))
                              (m39_powF (sq ((2 * C - dt * G) / (2 * C + dt * G))) k)]

/-! ### Part 3: Dual Magnetic Inductor Equipartition & Coupled Damped R-L-C Joint Equipartition Invariance -/

/-- **Theorem 39.11 (`emergent_inductor_johnson_nyquist_voltage_equipartition`)**:
    **Exact Dual Series R-L Magnetic Fluctuation-Dissipation & Equipartition Theorem**:
    For an inductor `0 < L` in series with resistance `0 < R` over ANY discrete time step `0 < dt`,
    driven by an uncorrelated thermal Johnson-Nyquist voltage fluctuation `v_N`
    (`ensExpect p (fun s => i0 s * v_N s) = 0`) obeying the Implicit-Midpoint branch law
    `∀ s, L * (i1 s - i0 s) = dt * (-(R * ((i1 s + i0 s) / 2)) + v_N s)`:
    1. Unique step solvability `i1 s = ((2 * L - dt * R) * i0 s + 2 * dt * v_N s) / (2 * L + dt * R)` (`0 < 2 * L + dt * R`),
    2. Exact step-size-invariant magnetic energy evolution for every `dt > 0`:
       `E[(L i1²)/2] - E[(L i0²)/2] = ((2 * L * dt) / (2 * L + dt * R)²) * (dt * E[v_N²] - 4 * R * E[(L i0²)/2])`,
    3. Magnetic equipartition `E[(L i²)/2] = kB_T / 2` is stationary **IF AND ONLY IF**
       `ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt`,
    4. Under `E[v_N²] = (2 * R * kB_T) / dt`, magnetic equipartition discrepancy contracts geometrically
       with factor `0 ≤ ((2 * L - dt * R) / (2 * L + dt * R))² < 1`! -/
theorem emergent_inductor_johnson_nyquist_voltage_equipartition {Omega : Nat}
    {L R dt kB_T : F} (hL : (0 : F) < L) (hR : (0 : F) < R) (hdt : (0 : F) < dt)
    (p i0 i1 v_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => i0 s * v_N s) = 0)
    (h_step : ∀ s : Fin Omega, L * (i1 s - i0 s) = dt * (-(R * ((i1 s + i0 s) / 2)) + v_N s)) :
    ((0 : F) < 2 * L + dt * R) ∧
    (∀ s : Fin Omega, i1 s = ((2 * L - dt * R) * i0 s + 2 * dt * v_N s) / (2 * L + dt * R)) ∧
    (ensExpect p (fun s => (L * sq (i1 s)) / 2) - ensExpect p (fun s => (L * sq (i0 s)) / 2) =
      ((2 * L * dt) / sq (2 * L + dt * R)) *
        (dt * ensExpect p (fun s => sq (v_N s)) -
         4 * R * ensExpect p (fun s => (L * sq (i0 s)) / 2))) ∧
    (ensExpect p (fun s => (L * sq (i0 s)) / 2) = kB_T / 2 →
      (ensExpect p (fun s => (L * sq (i1 s)) / 2) = kB_T / 2 ↔
       ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt)) ∧
    (ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt →
      (ensExpect p (fun s => (L * sq (i1 s)) / 2) - kB_T / 2 =
        sq ((2 * L - dt * R) / (2 * L + dt * R)) *
          (ensExpect p (fun s => (L * sq (i0 s)) / 2) - kB_T / 2)) ∧
      ((0 : F) ≤ sq ((2 * L - dt * R) / (2 * L + dt * R))) ∧
      (sq ((2 * L - dt * R) / (2 * L + dt * R)) < 1)) := by
  have h_sol := implicit_midpoint_rc_langevin_step_solvability hL hR hdt i0 i1 v_N
  refine ⟨h_sol.1, h_sol.2.mp h_step,
          emergent_implicit_midpoint_rc_energy_evolution hL hR hdt p i0 i1 v_N h_uncorr h_step,
          fun h_eq0 => emergent_implicit_midpoint_fluctuation_dissipation_iff
            hL hR hdt p i0 i1 v_N h_uncorr h_step h_eq0,
          fun h_fdt => emergent_implicit_midpoint_equipartition_geometric_convergence
            hL hR hdt p i0 i1 v_N h_uncorr h_step h_fdt⟩

/-- Helper (`m39_orthog_bilinear_expect`): Bilinear ensemble expectation expansion for orthogonal
    initial state channels `(A, B)` and noise channels `(W1, W2)`. -/
theorem m39_orthog_bilinear_expect {Omega : Nat}
    (p A B W1 W2 : Fin Omega → F)
    (c1 c2 c3 d1 d2 d3 : F)
    (hAB  : ensExpect p (fun s => A s * B s) = 0)
    (hAW1 : ensExpect p (fun s => A s * W1 s) = 0)
    (hAW2 : ensExpect p (fun s => A s * W2 s) = 0)
    (hBW1 : ensExpect p (fun s => B s * W1 s) = 0)
    (hBW2 : ensExpect p (fun s => B s * W2 s) = 0) :
    ensExpect p (fun s =>
      ((c1 * A s + c2 * B s) + c3 * W1 s) * ((d1 * A s + d2 * B s) + d3 * W2 s)) =
      ((c1 * d1) * ensExpect p (fun s => sq (A s)) +
       (c2 * d2) * ensExpect p (fun s => sq (B s))) +
      (c3 * d3) * ensExpect p (fun s => W1 s * W2 s) := by
  have h_pt : ∀ s : Fin Omega,
      ((c1 * A s + c2 * B s) + c3 * W1 s) * ((d1 * A s + d2 * B s) + d3 * W2 s) =
        ((((c1 * d1) * sq (A s) + (c1 * d2) * (A s * B s)) +
          ((c2 * d1) * (A s * B s) + (c2 * d2) * sq (B s))) +
         ((c1 * d3) * (A s * W2 s) + (c2 * d3) * (B s * W2 s))) +
        (((c3 * d1) * (A s * W1 s) + (c3 * d2) * (B s * W1 s)) +
         (c3 * d3) * (W1 s * W2 s)) := by
    intro s
    unfold sq
    rw [add_mul (c1 * A s + c2 * B s) (c3 * W1 s),
        mul_add (c1 * A s + c2 * B s) (d1 * A s + d2 * B s) (d3 * W2 s),
        add_mul (c1 * A s) (c2 * B s) (d1 * A s + d2 * B s),
        mul_add (c1 * A s) (d1 * A s) (d2 * B s),
        mul_add (c2 * B s) (d1 * A s) (d2 * B s),
        add_mul (c1 * A s) (c2 * B s) (d3 * W2 s),
        mul_add (c3 * W1 s) (d1 * A s + d2 * B s) (d3 * W2 s),
        mul_add (c3 * W1 s) (d1 * A s) (d2 * B s),
        mul_mul_mul_comm c1 (A s) d1 (A s),
        mul_mul_mul_comm c1 (A s) d2 (B s),
        mul_mul_mul_comm c2 (B s) d1 (A s), mul_comm (B s) (A s),
        mul_mul_mul_comm c2 (B s) d2 (B s),
        mul_mul_mul_comm c1 (A s) d3 (W2 s),
        mul_mul_mul_comm c2 (B s) d3 (W2 s),
        mul_mul_mul_comm c3 (W1 s) d1 (A s), mul_comm (W1 s) (A s),
        mul_mul_mul_comm c3 (W1 s) d2 (B s), mul_comm (W1 s) (B s),
        mul_mul_mul_comm c3 (W1 s) d3 (W2 s)]
  rw [ensExpect_congr p h_pt,
      ensExpect_add, ensExpect_add, ensExpect_add, ensExpect_add,
      ensExpect_add, ensExpect_add, ensExpect_add, ensExpect_add,
      ensExpect_smul, ensExpect_smul, ensExpect_smul, ensExpect_smul,
      ensExpect_smul, ensExpect_smul, ensExpect_smul, ensExpect_smul, ensExpect_smul,
      hAB, hAW1, hAW2, hBW1, hBW2,
      mul_zero, mul_zero, mul_zero, mul_zero, mul_zero, mul_zero,
      add_zero, zero_add, add_zero, zero_add, add_zero]

/-- Helper (`m39_rlc_cramer_solve`): Samplewise 2×2 Cayley-Cramér linear inversion for the
    coupled Implicit-Midpoint damped R-L-C resonator. -/
theorem m39_rlc_cramer_solve
    {C L G R dt v0 v1 i0 i1 i_N v_N : F}
    (h_cap : C * (v1 - v0) = dt * (-(G * ((v1 + v0) / 2) + (i1 + i0) / 2) + i_N))
    (h_ind : L * (i1 - i0) = dt * (-(R * ((i1 + i0) / 2) - (v1 + v0) / 2) + v_N)) :
    let a_p := 2 * C + dt * G
    let a_m := 2 * C - dt * G
    let b_p := 2 * L + dt * R
    let b_m := 2 * L - dt * R
    let Delta := a_p * b_p + sq dt
    let yC := (a_m * v0 + (-dt) * i0) + (2 * dt) * i_N
    let yL := (dt * v0 + b_m * i0) + (2 * dt) * v_N
    (Delta * v1 = b_p * yC - dt * yL) ∧
    (Delta * i1 = dt * yC + a_p * yL) := by
  have h1 : (2 * C + dt * G) * v1 + dt * i1 =
      ((2 * C - dt * G) * v0 + (-dt) * i0) + (2 * dt) * i_N := by
    have h_mul2 : (C * (v1 - v0)) * 2 =
        (dt * (-(G * ((v1 + v0) / 2) + (i1 + i0) / 2) + i_N)) * 2 := by rw [h_cap]
    have hl : (C * (v1 - v0)) * 2 = (2 * C) * v1 - (2 * C) * v0 := by
      rw [mul_comm _ 2, ← mul_assoc 2 C (v1 - v0), mul_sub (2 * C) v1 v0]
    have hr : (dt * (-(G * ((v1 + v0) / 2) + (i1 + i0) / 2) + i_N)) * 2 =
        (-((dt * G) * v1 + dt * i1) - ((dt * G) * v0 + dt * i0)) + (2 * dt) * i_N := by
      calc (dt * (-(G * ((v1 + v0) / 2) + (i1 + i0) / 2) + i_N)) * 2
        _ = -(dt * ((G * ((v1 + v0) / 2) + (i1 + i0) / 2) * 2)) + (2 * dt) * i_N := by
            rw [mul_add dt, add_mul, mul_neg dt, neg_mul, mul_assoc dt _ 2,
                mul_comm (dt * i_N) 2, ← mul_assoc 2 dt i_N]
        _ = -(dt * (G * (v1 + v0) + (i1 + i0))) + (2 * dt) * i_N := by
            rw [add_mul, mul_assoc G ((v1 + v0) / 2) 2,
                div_mul_cancel (v1 + v0) two_ne_zero, div_mul_cancel (i1 + i0) two_ne_zero]
        _ = (-((dt * G) * v1 + dt * i1) - ((dt * G) * v0 + dt * i0)) + (2 * dt) * i_N := by
            rw [mul_add dt, ← mul_assoc dt G (v1 + v0), mul_add (dt * G) v1 v0, mul_add dt i1 i0,
                add_add_add_comm ((dt * G) * v1) ((dt * G) * v0) (dt * i1) (dt * i0),
                neg_add, ← sub_eq_add_neg]
    rw [hl, hr] at h_mul2
    have h_shift := congrArg (fun z => z + ((2 * C) * v0 + ((dt * G) * v1 + dt * i1))) h_mul2
    dsimp at h_shift
    have hsl : ((2 * C) * v1 - (2 * C) * v0) + ((2 * C) * v0 + ((dt * G) * v1 + dt * i1)) =
        (2 * C + dt * G) * v1 + dt * i1 := by
      rw [← add_assoc ((2 * C) * v1 - (2 * C) * v0) ((2 * C) * v0),
          sub_add_cancel, ← add_assoc ((2 * C) * v1) ((dt * G) * v1) (dt * i1), ← add_mul]
    have hsr :
        ((-((dt * G) * v1 + dt * i1) - ((dt * G) * v0 + dt * i0)) + (2 * dt) * i_N) +
          ((2 * C) * v0 + ((dt * G) * v1 + dt * i1)) =
        ((2 * C - dt * G) * v0 + (-dt) * i0) + (2 * dt) * i_N := by
      rw [sub_eq_add_neg (-((dt * G) * v1 + dt * i1)),
          add_comm ((2 * C) * v0) ((dt * G) * v1 + dt * i1),
          add_assoc _ ((2 * dt) * i_N) (((dt * G) * v1 + dt * i1) + (2 * C) * v0),
          add_comm ((2 * dt) * i_N) (((dt * G) * v1 + dt * i1) + (2 * C) * v0),
          ← add_assoc,
          add_add_add_comm (-((dt * G) * v1 + dt * i1)) (-((dt * G) * v0 + dt * i0))
                           ((dt * G) * v1 + dt * i1) ((2 * C) * v0),
          neg_add_cancel, zero_add,
          neg_add ((dt * G) * v0) (dt * i0),
          add_comm (-((dt * G) * v0) + -(dt * i0)) ((2 * C) * v0),
          ← add_assoc ((2 * C) * v0) (-((dt * G) * v0)) (-(dt * i0)),
          ← sub_eq_add_neg ((2 * C) * v0) ((dt * G) * v0),
          ← sub_mul (2 * C) (dt * G) v0, ← neg_mul dt i0]
    rw [hsl, hsr] at h_shift
    exact h_shift
  have h2 : (2 * L + dt * R) * i1 - dt * v1 =
      (dt * v0 + (2 * L - dt * R) * i0) + (2 * dt) * v_N := by
    have h_mul2 : (L * (i1 - i0)) * 2 =
        (dt * (-(R * ((i1 + i0) / 2) - (v1 + v0) / 2) + v_N)) * 2 := by rw [h_ind]
    have hl : (L * (i1 - i0)) * 2 = (2 * L) * i1 - (2 * L) * i0 := by
      rw [mul_comm _ 2, ← mul_assoc 2 L (i1 - i0), mul_sub (2 * L) i1 i0]
    have hr : (dt * (-(R * ((i1 + i0) / 2) - (v1 + v0) / 2) + v_N)) * 2 =
        ((dt * v1 - (dt * R) * i1) + (dt * v0 - (dt * R) * i0)) + (2 * dt) * v_N := by
      calc (dt * (-(R * ((i1 + i0) / 2) - (v1 + v0) / 2) + v_N)) * 2
        _ = (dt * (((v1 + v0) / 2 - R * ((i1 + i0) / 2)) * 2)) + (2 * dt) * v_N := by
            rw [neg_sub, mul_add dt, add_mul, mul_assoc dt _ 2,
                mul_comm (dt * v_N) 2, ← mul_assoc 2 dt v_N]
        _ = (dt * ((v1 + v0) - R * (i1 + i0))) + (2 * dt) * v_N := by
            rw [sub_mul, div_mul_cancel (v1 + v0) two_ne_zero,
                mul_assoc R ((i1 + i0) / 2) 2, div_mul_cancel (i1 + i0) two_ne_zero]
        _ = ((dt * v1 - (dt * R) * i1) + (dt * v0 - (dt * R) * i0)) + (2 * dt) * v_N := by
            rw [mul_sub dt, mul_add dt v1 v0, ← mul_assoc dt R (i1 + i0),
                mul_add (dt * R) i1 i0, ← sub_add_sub_comm]
    rw [hl, hr] at h_mul2
    have h_shift := congrArg (fun z => z + ((2 * L) * i0 - (dt * v1 - (dt * R) * i1))) h_mul2
    dsimp at h_shift
    have hsl : ((2 * L) * i1 - (2 * L) * i0) + ((2 * L) * i0 - (dt * v1 - (dt * R) * i1)) =
        (2 * L + dt * R) * i1 - dt * v1 := by
      rw [sub_eq_add_neg ((2 * L) * i0), ← add_assoc ((2 * L) * i1 - (2 * L) * i0) ((2 * L) * i0),
          sub_add_cancel, neg_sub,
          sub_eq_add_neg ((dt * R) * i1) (dt * v1),
          ← add_assoc ((2 * L) * i1) ((dt * R) * i1) (-(dt * v1)),
          ← add_mul, ← sub_eq_add_neg]
    have hsr :
        (((dt * v1 - (dt * R) * i1) + (dt * v0 - (dt * R) * i0)) + (2 * dt) * v_N) +
          ((2 * L) * i0 - (dt * v1 - (dt * R) * i1)) =
        (dt * v0 + (2 * L - dt * R) * i0) + (2 * dt) * v_N := by
      rw [sub_eq_add_neg ((2 * L) * i0), add_comm ((2 * L) * i0),
          add_assoc _ ((2 * dt) * v_N),
          add_comm ((2 * dt) * v_N) (-(dt * v1 - (dt * R) * i1) + (2 * L) * i0),
          ← add_assoc,
          add_add_add_comm (dt * v1 - (dt * R) * i1) (dt * v0 - (dt * R) * i0)
                           (-(dt * v1 - (dt * R) * i1)) ((2 * L) * i0),
          add_neg_cancel, zero_add,
          sub_eq_add_neg (dt * v0) ((dt * R) * i0),
          add_assoc (dt * v0) (-((dt * R) * i0)) ((2 * L) * i0),
          add_comm (-((dt * R) * i0)) ((2 * L) * i0),
          ← sub_eq_add_neg ((2 * L) * i0) ((dt * R) * i0), ← sub_mul (2 * L) (dt * R) i0]
    rw [hsl, hsr] at h_shift
    exact h_shift
  dsimp only
  let a_p := 2 * C + dt * G
  let b_p := 2 * L + dt * R
  refine ⟨?_, ?_⟩
  · rw [← h1, ← h2]
    unfold sq
    calc (a_p * b_p + dt * dt) * v1
      _ = (b_p * (a_p * v1) + 0) + (dt * dt) * v1 := by
          rw [add_mul, mul_comm a_p b_p, mul_assoc b_p a_p v1, add_zero]
      _ = (b_p * (a_p * v1) + ((b_p * dt) * i1 - (b_p * dt) * i1)) + (dt * dt) * v1 := by
          rw [sub_self]
      _ = b_p * (a_p * v1 + dt * i1) - dt * (b_p * i1 - dt * v1) := by
          rw [mul_add b_p (a_p * v1) (dt * i1), ← mul_assoc b_p dt i1,
              mul_sub dt (b_p * i1) (dt * v1), ← mul_assoc dt b_p i1, mul_comm dt b_p,
              ← mul_assoc dt dt v1, sub_eq_add_neg (b_p * (a_p * v1) + (b_p * dt) * i1),
              neg_sub, sub_eq_add_neg ((dt * dt) * v1) ((b_p * dt) * i1),
              add_comm ((dt * dt) * v1) (-((b_p * dt) * i1)),
              ← add_assoc (b_p * (a_p * v1) + (b_p * dt) * i1) (-((b_p * dt) * i1)) ((dt * dt) * v1),
              add_assoc (b_p * (a_p * v1)) ((b_p * dt) * i1) (-((b_p * dt) * i1)),
              ← sub_eq_add_neg ((b_p * dt) * i1) ((b_p * dt) * i1)]
  · rw [← h1, ← h2]
    unfold sq
    calc (a_p * b_p + dt * dt) * i1
      _ = ((dt * dt) * i1 + (a_p * b_p) * i1) + 0 := by
          rw [add_comm (a_p * b_p) (dt * dt), add_mul, add_zero]
      _ = ((dt * a_p) * v1 + (dt * dt) * i1) + ((a_p * b_p) * i1 - (a_p * dt) * v1) := by
          rw [mul_comm a_p dt, sub_eq_add_neg ((a_p * b_p) * i1) ((dt * a_p) * v1),
              add_comm ((dt * a_p) * v1) ((dt * dt) * i1),
              add_add_add_comm ((dt * dt) * i1) ((dt * a_p) * v1)
                               ((a_p * b_p) * i1) (-((dt * a_p) * v1)),
              add_neg_cancel]
      _ = dt * (a_p * v1 + dt * i1) + a_p * (b_p * i1 - dt * v1) := by
          rw [mul_add dt (a_p * v1) (dt * i1), mul_sub a_p (b_p * i1) (dt * v1),
              ← mul_assoc dt a_p v1, ← mul_assoc dt dt i1,
              ← mul_assoc a_p b_p i1, ← mul_assoc a_p dt v1]

/-- Helper (`m39_rlc_poly_identities`): Pure polynomial identities underlying exact step-size-invariant
    joint equipartition of the coupled damped R-L-C resonator. -/
theorem m39_rlc_poly_identities (C L G R dt : F) :
    let a_p := 2 * C + dt * G
    let a_m := 2 * C - dt * G
    let b_p := 2 * L + dt * R
    let b_m := 2 * L - dt * R
    let Delta := a_p * b_p + sq dt
    (L * a_m - C * b_m = C * b_p - L * a_p) ∧
    ((sq b_p * (L * sq a_p + C * sq dt) -
      (2 * (b_p * dt)) * (dt * (C * b_p - L * a_p))) +
     sq dt * (L * sq dt + C * sq b_p) = L * sq Delta) ∧
    ((sq dt * (L * sq a_p + C * sq dt) +
      (2 * (dt * a_p)) * (dt * (C * b_p - L * a_p))) +
     sq a_p * (L * sq dt + C * sq b_p) = C * sq Delta) ∧
    (((b_p * dt) * (L * sq a_p + C * sq dt) +
      (a_p * b_p - sq dt) * (dt * (C * b_p - L * a_p))) -
     (dt * a_p) * (L * sq dt + C * sq b_p) = 0) := by
  dsimp only
  let a_p := 2 * C + dt * G
  let b_p := 2 * L + dt * R
  have h_cross_sym :
      L * (2 * C - dt * G) - C * (2 * L - dt * R) = C * b_p - L * a_p := by
    have h2LC : L * (2 * C) = C * (2 * L) := by
      rw [← mul_assoc L 2 C, mul_comm L 2, mul_assoc 2 L C, mul_comm L C,
          ← mul_assoc 2 C L, mul_comm 2 C, mul_assoc C 2 L]
    have hl : L * (2 * C - dt * G) - C * (2 * L - dt * R) = C * (dt * R) - L * (dt * G) := by
      rw [mul_sub L, mul_sub C, h2LC,
          sub_eq_add_neg (C * (2 * L) - L * (dt * G)),
          neg_sub (C * (2 * L)) (C * (dt * R)),
          sub_eq_add_neg (C * (2 * L)) (L * (dt * G)),
          sub_eq_add_neg (C * (dt * R)) (C * (2 * L)),
          add_comm (C * (dt * R)) (-(C * (2 * L))),
          add_add_add_comm (C * (2 * L)) (-(L * (dt * G))) (-(C * (2 * L))) (C * (dt * R)),
          add_neg_cancel, zero_add, add_comm (-(L * (dt * G))) (C * (dt * R)), ← sub_eq_add_neg]
    have hr : C * (2 * L + dt * R) - L * (2 * C + dt * G) = C * (dt * R) - L * (dt * G) := by
      rw [mul_add C, mul_add L, h2LC,
          ← sub_add_sub_comm (C * (2 * L)) (C * (2 * L)) (C * (dt * R)) (L * (dt * G)),
          sub_self, zero_add]
    exact hl.trans hr.symm
  have h_v :
      (sq b_p * (L * sq a_p + C * sq dt) -
       (2 * (b_p * dt)) * (dt * (C * b_p - L * a_p))) +
      sq dt * (L * sq dt + C * sq b_p) = L * sq (a_p * b_p + sq dt) := by
    have t_mid :
        (2 * (b_p * dt)) * (dt * (C * b_p - L * a_p)) =
          (2 * (C * (sq b_p * sq dt))) - (L * (2 * ((a_p * b_p) * sq dt))) := by
      have p_dist : (b_p * dt) * (dt * (C * b_p - L * a_p)) =
          C * (sq b_p * sq dt) - L * ((a_p * b_p) * sq dt) := by
        unfold sq
        rw [← mul_assoc (b_p * dt) dt, mul_assoc b_p dt dt,
            mul_sub (b_p * (dt * dt)) (C * b_p) (L * a_p)]
        have q1 : (b_p * (dt * dt)) * (C * b_p) = C * ((b_p * b_p) * (dt * dt)) := by
          rw [mul_comm C b_p, mul_mul_mul_comm b_p (dt * dt) b_p C,
              mul_comm (dt * dt) C, ← mul_assoc (b_p * b_p) C (dt * dt),
              mul_comm (b_p * b_p) C, mul_assoc C (b_p * b_p) (dt * dt)]
        have q2 : (b_p * (dt * dt)) * (L * a_p) = L * ((a_p * b_p) * (dt * dt)) := by
          rw [mul_mul_mul_comm b_p (dt * dt) L a_p, mul_comm b_p L,
              mul_comm (dt * dt) a_p, mul_assoc L b_p,
              ← mul_assoc b_p a_p (dt * dt), mul_comm b_p a_p]
        rw [q1, q2]
      rw [mul_assoc 2 (b_p * dt), p_dist, mul_sub 2,
          ← mul_assoc 2 L ((a_p * b_p) * sq dt), mul_comm 2 L, mul_assoc L 2]
    have t1 : sq b_p * (L * sq a_p + C * sq dt) =
        L * sq (a_p * b_p) + C * (sq b_p * sq dt) := by
      rw [mul_add (sq b_p), ← mul_assoc (sq b_p) L (sq a_p), mul_comm (sq b_p) L,
          mul_assoc L (sq b_p) (sq a_p), mul_comm (sq b_p) (sq a_p), ← m39_sq_mul a_p b_p,
          ← mul_assoc (sq b_p) C (sq dt), mul_comm (sq b_p) C, mul_assoc C (sq b_p) (sq dt)]
    have t3 : sq dt * (L * sq dt + C * sq b_p) =
        L * sq (sq dt) + C * (sq b_p * sq dt) := by
      unfold sq at *
      rw [mul_add (dt * dt), ← mul_assoc (dt * dt) L (dt * dt), mul_comm (dt * dt) L,
          mul_assoc L (dt * dt) (dt * dt),
          ← mul_assoc (dt * dt) C (b_p * b_p), mul_comm (dt * dt) C,
          mul_assoc C (dt * dt) (b_p * b_p), mul_comm (dt * dt) (b_p * b_p)]
    rw [t1, t_mid, t3, m39_sq_add (a_p * b_p) (sq dt), mul_add L, mul_add L]
    let X1 := L * sq (a_p * b_p)
    let X2 := L * (2 * ((a_p * b_p) * sq dt))
    let X3 := L * sq (sq dt)
    let Y := C * (sq b_p * sq dt)
    show ((X1 + Y) - (2 * Y - X2)) + (X3 + Y) = (X1 + X2) + X3
    rw [m39_two_mul Y,
        sub_eq_add_neg (X1 + Y) ((Y + Y) - X2),
        neg_sub (Y + Y) X2,
        sub_eq_add_neg X2 (Y + Y), neg_add Y Y,
        add_comm X3 Y,
        ← add_assoc ((X1 + Y) + (X2 + (-Y + -Y))) Y X3]
    have h_inner_cancel : ((X1 + Y) + (X2 + (-Y + -Y))) + Y = X1 + X2 := by
      calc ((X1 + Y) + (X2 + (-Y + -Y))) + Y
        _ = (X1 + X2) + ((Y + -Y) + (-Y + Y)) := by
            rw [add_assoc (X1 + Y) (X2 + (-Y + -Y)) Y,
                add_assoc X2 (-Y + -Y) Y,
                add_assoc (-Y) (-Y) Y,
                add_add_add_comm X1 Y X2 (-Y + (-Y + Y)),
                ← add_assoc Y (-Y) (-Y + Y)]
        _ = X1 + X2 := by rw [add_neg_cancel, neg_add_cancel, add_zero, add_zero]
    rw [h_inner_cancel]
  have h_i :
      (sq dt * (L * sq a_p + C * sq dt) +
       (2 * (dt * a_p)) * (dt * (C * b_p - L * a_p))) +
      sq a_p * (L * sq dt + C * sq b_p) = C * sq (a_p * b_p + sq dt) := by
    have t_mid :
        (2 * (dt * a_p)) * (dt * (C * b_p - L * a_p)) =
          (C * (2 * ((a_p * b_p) * sq dt))) - (2 * (L * (sq a_p * sq dt))) := by
      have p_dist : (dt * a_p) * (dt * (C * b_p - L * a_p)) =
          C * ((a_p * b_p) * sq dt) - L * (sq a_p * sq dt) := by
        unfold sq
        rw [mul_comm dt a_p, ← mul_assoc (a_p * dt) dt, mul_assoc a_p dt dt,
            mul_sub (a_p * (dt * dt)) (C * b_p) (L * a_p)]
        have q1 : (a_p * (dt * dt)) * (C * b_p) = C * ((a_p * b_p) * (dt * dt)) := by
          rw [mul_mul_mul_comm a_p (dt * dt) C b_p, mul_comm a_p C,
              mul_comm (dt * dt) b_p, mul_assoc C a_p, ← mul_assoc a_p b_p (dt * dt)]
        have q2 : (a_p * (dt * dt)) * (L * a_p) = L * ((a_p * a_p) * (dt * dt)) := by
          rw [mul_comm L a_p, mul_mul_mul_comm a_p (dt * dt) a_p L,
              mul_comm (dt * dt) L, ← mul_assoc (a_p * a_p) L (dt * dt),
              mul_comm (a_p * a_p) L, mul_assoc L (a_p * a_p) (dt * dt)]
        rw [q1, q2]
      rw [mul_assoc 2 (dt * a_p), p_dist, mul_sub 2,
          ← mul_assoc 2 C ((a_p * b_p) * sq dt), mul_comm 2 C, mul_assoc C 2]
    have t1 : sq dt * (L * sq a_p + C * sq dt) =
        L * (sq a_p * sq dt) + C * sq (sq dt) := by
      unfold sq at *
      rw [mul_add (dt * dt), ← mul_assoc (dt * dt) L (a_p * a_p), mul_comm (dt * dt) L,
          mul_assoc L (dt * dt) (a_p * a_p), mul_comm (dt * dt) (a_p * a_p),
          ← mul_assoc (dt * dt) C (dt * dt), mul_comm (dt * dt) C, mul_assoc C (dt * dt) (dt * dt)]
    have t3 : sq a_p * (L * sq dt + C * sq b_p) =
        L * (sq a_p * sq dt) + C * sq (a_p * b_p) := by
      rw [mul_add (sq a_p), ← mul_assoc (sq a_p) L (sq dt), mul_comm (sq a_p) L,
          mul_assoc L (sq a_p) (sq dt),
          ← mul_assoc (sq a_p) C (sq b_p), mul_comm (sq a_p) C,
          mul_assoc C (sq a_p) (sq b_p), ← m39_sq_mul a_p b_p]
    rw [t1, t_mid, t3, m39_sq_add (a_p * b_p) (sq dt), mul_add C, mul_add C]
    let Z1 := C * sq (a_p * b_p)
    let Z2 := C * (2 * ((a_p * b_p) * sq dt))
    let Z3 := C * sq (sq dt)
    let W := L * (sq a_p * sq dt)
    show ((W + Z3) + (Z2 - 2 * W)) + (W + Z1) = (Z1 + Z2) + Z3
    rw [m39_two_mul W, sub_eq_add_neg Z2 (W + W), neg_add W W]
    calc ((W + Z3) + (Z2 + (-W + -W))) + (W + Z1)
      _ = (((Z1 + Z2) + Z3) + ((W + -W) + (-W + W))) := by
          rw [add_comm W Z1, ← add_assoc ((W + Z3) + (Z2 + (-W + -W))) Z1 W,
              add_comm ((W + Z3) + (Z2 + (-W + -W))) Z1,
              add_assoc Z1 ((W + Z3) + (Z2 + (-W + -W))) W,
              add_comm W Z3,
              add_add_add_comm Z3 W Z2 (-W + -W),
              add_comm Z3 Z2,
              add_assoc (Z2 + Z3) (W + (-W + -W)) W,
              ← add_assoc W (-W) (-W),
              add_assoc (W + -W) (-W) W,
              ← add_assoc Z1 (Z2 + Z3),
              ← add_assoc Z1 Z2 Z3]
      _ = (Z1 + Z2) + Z3 := by rw [add_neg_cancel, neg_add_cancel, add_zero, add_zero]
  have h_vi :
      ((b_p * dt) * (L * sq a_p + C * sq dt) +
       (a_p * b_p - sq dt) * (dt * (C * b_p - L * a_p))) -
      (dt * a_p) * (L * sq dt + C * sq b_p) = 0 := by
    apply sub_eq_zero_iff.mpr
    have p1 : (b_p * dt) * (L * sq a_p + C * sq dt) =
        L * (dt * (sq a_p * b_p)) + C * (dt * (b_p * sq dt)) := by
      rw [mul_add (b_p * dt)]
      have q1 : (b_p * dt) * (L * sq a_p) = L * (dt * (sq a_p * b_p)) := by
        rw [mul_mul_mul_comm b_p dt L (sq a_p), mul_comm b_p L,
            mul_assoc L b_p (dt * sq a_p),
            ← mul_assoc b_p dt (sq a_p), mul_comm b_p dt,
            mul_assoc dt b_p (sq a_p), mul_comm b_p (sq a_p)]
      have q2 : (b_p * dt) * (C * sq dt) = C * (dt * (b_p * sq dt)) := by
        rw [mul_mul_mul_comm b_p dt C (sq dt), mul_comm b_p C,
            mul_assoc C b_p (dt * sq dt), ← mul_assoc b_p dt (sq dt),
            mul_comm b_p dt, mul_assoc dt b_p (sq dt)]
      rw [q1, q2]
    have p2 : (a_p * b_p - sq dt) * (dt * (C * b_p - L * a_p)) =
        (C * (dt * (a_p * sq b_p)) - L * (dt * (sq a_p * b_p))) +
        (L * (dt * (a_p * sq dt)) - C * (dt * (b_p * sq dt))) := by
      rw [sub_mul (a_p * b_p) (sq dt),
          ← mul_assoc (a_p * b_p) dt, mul_comm (a_p * b_p) dt, mul_assoc dt (a_p * b_p),
          ← mul_assoc (sq dt) dt, mul_comm (sq dt) dt, mul_assoc dt (sq dt),
          mul_sub (a_p * b_p) (C * b_p) (L * a_p),
          mul_sub dt,
          mul_sub (sq dt) (C * b_p) (L * a_p),
          mul_sub dt]
      have r1 : dt * ((a_p * b_p) * (C * b_p)) = C * (dt * (a_p * sq b_p)) := by
        unfold sq
        rw [mul_mul_mul_comm a_p b_p C b_p, mul_comm a_p C, mul_assoc C a_p (b_p * b_p),
            ← mul_assoc dt C, mul_comm dt C, mul_assoc C dt]
      have r2 : dt * ((a_p * b_p) * (L * a_p)) = L * (dt * (sq a_p * b_p)) := by
        unfold sq
        rw [mul_comm L a_p, mul_mul_mul_comm a_p b_p a_p L, mul_comm b_p L,
            ← mul_assoc (a_p * a_p) L b_p, mul_comm (a_p * a_p) L, mul_assoc L (a_p * a_p) b_p,
            ← mul_assoc dt L, mul_comm dt L, mul_assoc L dt]
      have r3 : dt * (sq dt * (C * b_p)) = C * (dt * (b_p * sq dt)) := by
        rw [mul_comm (sq dt) (C * b_p), mul_assoc C b_p (sq dt),
            ← mul_assoc dt C, mul_comm dt C, mul_assoc C dt]
      have r4 : dt * (sq dt * (L * a_p)) = L * (dt * (a_p * sq dt)) := by
        rw [mul_comm (sq dt) (L * a_p), mul_assoc L a_p (sq dt),
            ← mul_assoc dt L, mul_comm dt L, mul_assoc L dt]
      rw [r1, r2, r3, r4,
          sub_eq_add_neg (C * (dt * (a_p * sq b_p)) - L * (dt * (sq a_p * b_p))),
          neg_sub (C * (dt * (b_p * sq dt))) (L * (dt * (a_p * sq dt)))]
    have p3 : (dt * a_p) * (L * sq dt + C * sq b_p) =
        L * (dt * (a_p * sq dt)) + C * (dt * (a_p * sq b_p)) := by
      rw [mul_add (dt * a_p)]
      have s1 : (dt * a_p) * (L * sq dt) = L * (dt * (a_p * sq dt)) := by
        rw [mul_mul_mul_comm dt a_p L (sq dt), mul_comm dt L, mul_assoc L dt]
      have s2 : (dt * a_p) * (C * sq b_p) = C * (dt * (a_p * sq b_p)) := by
        rw [mul_mul_mul_comm dt a_p C (sq b_p), mul_comm dt C, mul_assoc C dt]
      rw [s1, s2]
    rw [p1, p2, p3]
    let U1 := L * (dt * (sq a_p * b_p))
    let U2 := C * (dt * (b_p * sq dt))
    let V1 := C * (dt * (a_p * sq b_p))
    let V2 := L * (dt * (a_p * sq dt))
    show (U1 + U2) + ((V1 - U1) + (V2 - U2)) = V2 + V1
    rw [add_add_add_comm U1 U2 (V1 - U1) (V2 - U2),
        add_comm U1 (V1 - U1), sub_add_cancel V1 U1,
        add_comm U2 (V2 - U2), sub_add_cancel V2 U2, add_comm V1 V2]
  exact ⟨h_cross_sym, h_v, h_i, h_vi⟩

/-- **Theorem 39.12 (`emergent_coupled_rlc_joint_equipartition_invariance`)**:
    **Exact Step-Size-Invariant Joint Electro-Magnetic Equipartition of a Damped Coupled R-L-C Resonator**:
    Consider a coupled damped R-L-C resonator (`0 < C`, `0 < L`, `0 < G`, `0 < R`) integrated over
    ANY discrete time step `0 < dt` (even when electric and magnetic damping rates differ `G / C ≠ R / L`
    and `dt` exceeds the LC oscillation period!) via Implicit-Midpoint KCL & KVL:
    - `∀ s, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2) + (i1 s + i0 s) / 2) + i_N s)`
    - `∀ s, L * (i1 s - i0 s) = dt * (-(R * ((i1 s + i0 s) / 2) - (v1 s + v0 s) / 2) + v_N s)`
    driven by independent uncorrelated Johnson-Nyquist thermal current and voltage fluctuations
    `E[i_N²] = (2 * G * kB_T) / dt`, `E[v_N²] = (2 * R * kB_T) / dt`, `E[i_N * v_N] = 0`.
    If at step 0 the resonator is in joint Maxwell-Boltzmann equipartition
    `E[(C v0²)/2] = kB_T / 2`, `E[(L i0²)/2] = kB_T / 2`, and `E[v0 * i0] = 0`,
    then at step 1 **ALL THREE** joint Maxwell-Boltzmann equipartition invariants are preserved
    **with ZERO `dt → 0` truncation error**:
    `E[(C v1²)/2] = kB_T / 2 ∧ E[(L i1²)/2] = kB_T / 2 ∧ E[v1 * i1] = 0`! -/
theorem emergent_coupled_rlc_joint_equipartition_invariance {Omega : Nat}
    {C L G R dt kB_T : F}
    (hC : (0 : F) < C) (hL : (0 : F) < L)
    (hG : (0 : F) < G) (hR : (0 : F) < R) (hdt : (0 : F) < dt)
    (p v0 v1 i0 i1 i_N v_N : Fin Omega → F)
    (h_cap : ∀ s : Fin Omega,
      C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2) + (i1 s + i0 s) / 2) + i_N s))
    (h_ind : ∀ s : Fin Omega,
      L * (i1 s - i0 s) = dt * (-(R * ((i1 s + i0 s) / 2) - (v1 s + v0 s) / 2) + v_N s))
    (h_vi0  : ensExpect p (fun s => v0 s * i0 s) = 0)
    (h_viN  : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_iiN  : ensExpect p (fun s => i0 s * i_N s) = 0)
    (h_vvN  : ensExpect p (fun s => v0 s * v_N s) = 0)
    (h_ivN  : ensExpect p (fun s => i0 s * v_N s) = 0)
    (h_iNvN : ensExpect p (fun s => i_N s * v_N s) = 0)
    (h_fdt_i : ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt)
    (h_fdt_v : ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt)
    (h_eqC0  : ensExpect p (fun s => (C * sq (v0 s)) / 2) = kB_T / 2)
    (h_eqL0  : ensExpect p (fun s => (L * sq (i0 s)) / 2) = kB_T / 2) :
    (ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2) ∧
    (ensExpect p (fun s => (L * sq (i1 s)) / 2) = kB_T / 2) ∧
    (ensExpect p (fun s => v1 s * i1 s) = 0) := by
  let a_p := 2 * C + dt * G
  let a_m := 2 * C - dt * G
  let b_p := 2 * L + dt * R
  let b_m := 2 * L - dt * R
  let Delta := a_p * b_p + sq dt
  let yC : Fin Omega → F := fun s => (a_m * v0 s + (-dt) * i0 s) + (2 * dt) * i_N s
  let yL : Fin Omega → F := fun s => (dt * v0 s + b_m * i0 s) + (2 * dt) * v_N s
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have hDelta_pos : (0 : F) < Delta :=
    add_pos
      (OrderedField.mul_pos
        (add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hG))
        (add_pos (OrderedField.mul_pos two_pos hL) (OrderedField.mul_pos hdt hR)))
      (sq_pos_of_ne_zero hdt_ne)
  have hDelta_ne : Delta ≠ 0 := ne_of_gt hDelta_pos
  have hDelta2_ne : sq Delta ≠ 0 := mul_ne_zero hDelta_ne hDelta_ne
  have hCv0 : C * ensExpect p (fun s => sq (v0 s)) = kB_T := by
    have h2 := congrArg (fun z => z * 2) h_eqC0
    dsimp at h2
    rw [← ensExpect_mul_const, ensExpect_congr p (fun s => div_mul_cancel _ two_ne_zero),
        ensExpect_smul, div_mul_cancel _ two_ne_zero] at h2
    exact h2
  have hLi0 : L * ensExpect p (fun s => sq (i0 s)) = kB_T := by
    have h2 := congrArg (fun z => z * 2) h_eqL0
    dsimp at h2
    rw [← ensExpect_mul_const, ensExpect_congr p (fun s => div_mul_cancel _ two_ne_zero),
        ensExpect_smul, div_mul_cancel _ two_ne_zero] at h2
    exact h2
  have hdtiN : dt * ensExpect p (fun s => sq (i_N s)) = 2 * G * kB_T := by
    rw [h_fdt_i]
    exact mul_div_cancel_left _ hdt_ne
  have hdtvN : dt * ensExpect p (fun s => sq (v_N s)) = 2 * R * kB_T := by
    rw [h_fdt_v]
    exact mul_div_cancel_left _ hdt_ne
  have h_yC2 :
      (C * L) * ensExpect p (fun s => sq (yC s)) = (L * sq a_p + C * sq dt) * kB_T := by
    have hm : ensExpect p (fun s => sq (yC s)) =
        (sq a_m * ensExpect p (fun s => sq (v0 s)) +
         sq (-dt) * ensExpect p (fun s => sq (i0 s))) +
        sq (2 * dt) * ensExpect p (fun s => i_N s * i_N s) :=
      m39_orthog_bilinear_expect p v0 i0 i_N i_N a_m (-dt) (2 * dt) a_m (-dt) (2 * dt)
        h_vi0 h_viN h_viN h_iiN h_iiN
    rw [hm, m39_sq_neg dt]
    have ht1 : (C * L) * (sq a_m * ensExpect p (fun s => sq (v0 s))) = (L * sq a_m) * kB_T := by
      calc (C * L) * (sq a_m * ensExpect p (fun s => sq (v0 s)))
        _ = (L * sq a_m) * (C * ensExpect p (fun s => sq (v0 s))) := by
            rw [mul_comm C L, mul_mul_mul_comm L C (sq a_m) _]
        _ = (L * sq a_m) * kB_T := by rw [hCv0]
    have ht2 : (C * L) * (sq dt * ensExpect p (fun s => sq (i0 s))) = (C * sq dt) * kB_T := by
      calc (C * L) * (sq dt * ensExpect p (fun s => sq (i0 s)))
        _ = (C * sq dt) * (L * ensExpect p (fun s => sq (i0 s))) :=
            mul_mul_mul_comm C L (sq dt) _
        _ = (C * sq dt) * kB_T := by rw [hLi0]
    have ht3 : (C * L) * (sq (2 * dt) * ensExpect p (fun s => i_N s * i_N s)) =
        (L * (4 * ((2 * C) * (dt * G)))) * kB_T := by
      have h2dt2 : sq (2 * dt) = (4 * dt) * dt := by
        rw [m39_sq_mul 2 dt]
        have h4 : sq (2 : F) = 4 := m39_four_eq_two_mul_two.symm
        unfold sq at h4 ⊢
        rw [h4, ← mul_assoc 4 dt dt]
      calc (C * L) * (sq (2 * dt) * ensExpect p (fun s => sq (i_N s)))
        _ = ((C * L) * (4 * dt)) * (dt * ensExpect p (fun s => sq (i_N s))) := by
            rw [h2dt2, mul_assoc (4 * dt) dt _, ← mul_assoc (C * L) (4 * dt) _]
        _ = ((C * L) * (4 * dt)) * (2 * G * kB_T) := by rw [hdtiN]
        _ = (L * (4 * ((2 * C) * (dt * G)))) * kB_T := by
            rw [← mul_assoc ((C * L) * (4 * dt)) (2 * G) kB_T]
            apply congrArg (fun z => z * kB_T)
            rw [mul_comm C L, mul_assoc L C (4 * dt), mul_assoc L (C * (4 * dt)) (2 * G),
                mul_comm C (4 * dt), mul_assoc 4 dt C,
                mul_mul_mul_comm 4 (dt * C) 2 G,
                mul_assoc 4 2 ((dt * C) * G),
                mul_comm dt C, mul_assoc C dt G, ← mul_assoc 2 C (dt * G)]
    rw [mul_add (C * L), mul_add (C * L), ht1, ht2, ht3,
        ← add_mul, ← add_mul,
        add_comm (L * sq a_m) (C * sq dt),
        add_assoc (C * sq dt) (L * sq a_m) (L * (4 * ((2 * C) * (dt * G)))),
        ← mul_add L (sq a_m) (4 * ((2 * C) * (dt * G))),
        m39_sq_sub_add_four_mul (2 * C) (dt * G),
        add_comm (C * sq dt) (L * sq a_p)]
  have h_yL2 :
      (C * L) * ensExpect p (fun s => sq (yL s)) = (L * sq dt + C * sq b_p) * kB_T := by
    have hm : ensExpect p (fun s => sq (yL s)) =
        (sq dt * ensExpect p (fun s => sq (v0 s)) +
         sq b_m * ensExpect p (fun s => sq (i0 s))) +
        sq (2 * dt) * ensExpect p (fun s => v_N s * v_N s) :=
      m39_orthog_bilinear_expect p v0 i0 v_N v_N dt b_m (2 * dt) dt b_m (2 * dt)
        h_vi0 h_vvN h_vvN h_ivN h_ivN
    rw [hm]
    have ht1 : (C * L) * (sq dt * ensExpect p (fun s => sq (v0 s))) = (L * sq dt) * kB_T := by
      calc (C * L) * (sq dt * ensExpect p (fun s => sq (v0 s)))
        _ = (L * sq dt) * (C * ensExpect p (fun s => sq (v0 s))) := by
            rw [mul_comm C L, mul_mul_mul_comm L C (sq dt) _]
        _ = (L * sq dt) * kB_T := by rw [hCv0]
    have ht2 : (C * L) * (sq b_m * ensExpect p (fun s => sq (i0 s))) = (C * sq b_m) * kB_T := by
      calc (C * L) * (sq b_m * ensExpect p (fun s => sq (i0 s)))
        _ = (C * sq b_m) * (L * ensExpect p (fun s => sq (i0 s))) :=
            mul_mul_mul_comm C L (sq b_m) _
        _ = (C * sq b_m) * kB_T := by rw [hLi0]
    have ht3 : (C * L) * (sq (2 * dt) * ensExpect p (fun s => v_N s * v_N s)) =
        (C * (4 * ((2 * L) * (dt * R)))) * kB_T := by
      have h2dt2 : sq (2 * dt) = (4 * dt) * dt := by
        rw [m39_sq_mul 2 dt]
        have h4 : sq (2 : F) = 4 := m39_four_eq_two_mul_two.symm
        unfold sq at h4 ⊢
        rw [h4, ← mul_assoc 4 dt dt]
      calc (C * L) * (sq (2 * dt) * ensExpect p (fun s => sq (v_N s)))
        _ = ((C * L) * (4 * dt)) * (dt * ensExpect p (fun s => sq (v_N s))) := by
            rw [h2dt2, mul_assoc (4 * dt) dt _, ← mul_assoc (C * L) (4 * dt) _]
        _ = ((C * L) * (4 * dt)) * (2 * R * kB_T) := by rw [hdtvN]
        _ = (C * (4 * ((2 * L) * (dt * R)))) * kB_T := by
            rw [← mul_assoc ((C * L) * (4 * dt)) (2 * R) kB_T]
            apply congrArg (fun z => z * kB_T)
            rw [mul_assoc C L (4 * dt), mul_assoc C (L * (4 * dt)) (2 * R),
                mul_comm L (4 * dt), mul_assoc 4 dt L,
                mul_mul_mul_comm 4 (dt * L) 2 R,
                mul_assoc 4 2 ((dt * L) * R),
                mul_comm dt L, mul_assoc L dt R, ← mul_assoc 2 L (dt * R)]
    rw [mul_add (C * L), mul_add (C * L), ht1, ht2, ht3,
        ← add_mul, ← add_mul,
        add_assoc (L * sq dt) (C * sq b_m) (C * (4 * ((2 * L) * (dt * R)))),
        ← mul_add C (sq b_m) (4 * ((2 * L) * (dt * R))),
        m39_sq_sub_add_four_mul (2 * L) (dt * R)]
  have h_poly := m39_rlc_poly_identities C L G R dt
  have h_yCyL :
      (C * L) * ensExpect p (fun s => yC s * yL s) = (dt * (C * b_p - L * a_p)) * kB_T := by
    have hm := m39_orthog_bilinear_expect p v0 i0 i_N v_N a_m (-dt) (2 * dt) dt b_m (2 * dt)
      h_vi0 h_viN h_vvN h_iiN h_ivN
    rw [h_iNvN, mul_zero, add_zero] at hm
    change ensExpect p (fun s => yC s * yL s) = _ at hm
    rw [hm, mul_add (C * L)]
    have ht1 : (C * L) * ((a_m * dt) * ensExpect p (fun s => sq (v0 s))) =
        (dt * (L * a_m)) * kB_T := by
      calc (C * L) * ((a_m * dt) * ensExpect p (fun s => sq (v0 s)))
        _ = (L * (a_m * dt)) * (C * ensExpect p (fun s => sq (v0 s))) := by
            rw [mul_comm C L, mul_mul_mul_comm L C (a_m * dt) _]
        _ = (dt * (L * a_m)) * kB_T := by
            rw [hCv0, mul_comm a_m dt, ← mul_assoc L dt a_m, mul_comm L dt, mul_assoc dt L a_m]
    have ht2 : (C * L) * (((-dt) * b_m) * ensExpect p (fun s => sq (i0 s))) =
        -((dt * (C * b_m)) * kB_T) := by
      calc (C * L) * (((-dt) * b_m) * ensExpect p (fun s => sq (i0 s)))
        _ = (C * ((-dt) * b_m)) * (L * ensExpect p (fun s => sq (i0 s))) :=
            mul_mul_mul_comm C L ((-dt) * b_m) _
        _ = -((dt * (C * b_m)) * kB_T) := by
            rw [hLi0, neg_mul dt b_m, mul_neg C (dt * b_m), neg_mul,
                ← mul_assoc C dt b_m, mul_comm C dt, mul_assoc dt C b_m]
    rw [ht1, ht2, ← sub_eq_add_neg, ← sub_mul, ← mul_sub dt (L * a_m) (C * b_m), h_poly.1]
  have h_cramer : ∀ s : Fin Omega,
      (Delta * v1 s = b_p * yC s - dt * yL s) ∧
      (Delta * i1 s = dt * yC s + a_p * yL s) :=
    fun s => m39_rlc_cramer_solve (h_cap s) (h_ind s)
  have h_eqC1 : ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2 := by
    have h_Dv1 :
        (C * L) * ensExpect p (fun s => sq (Delta * v1 s)) = (L * sq Delta) * kB_T := by
      have h_pt : ∀ s : Fin Omega,
          sq (Delta * v1 s) =
            (sq b_p * sq (yC s) - (2 * (b_p * dt)) * (yC s * yL s)) + sq dt * sq (yL s) := by
        intro s
        rw [(h_cramer s).1, m39_sq_sub (b_p * yC s) (dt * yL s),
            m39_sq_mul b_p (yC s), m39_sq_mul dt (yL s),
            mul_mul_mul_comm b_p (yC s) dt (yL s), mul_assoc 2 (b_p * dt) (yC s * yL s)]
      rw [ensExpect_congr p h_pt, ensExpect_add, ensExpect_sub,
          ensExpect_smul, ensExpect_smul, ensExpect_smul,
          mul_add (C * L), mul_sub (C * L),
          ← mul_assoc (C * L) (sq b_p), mul_comm (C * L) (sq b_p), mul_assoc (sq b_p) (C * L),
          ← mul_assoc (C * L) (2 * (b_p * dt)), mul_comm (C * L) (2 * (b_p * dt)),
          mul_assoc (2 * (b_p * dt)) (C * L),
          ← mul_assoc (C * L) (sq dt), mul_comm (C * L) (sq dt), mul_assoc (sq dt) (C * L),
          h_yC2, h_yCyL, h_yL2,
          ← mul_assoc (sq b_p), ← mul_assoc (2 * (b_p * dt)), ← mul_assoc (sq dt),
          ← sub_mul, ← add_mul, h_poly.2.1]
    have h_scale_lhs :
        (C * L) * ensExpect p (fun s => sq (Delta * v1 s)) =
          (L * sq Delta) * (C * ensExpect p (fun s => sq (v1 s))) := by
      have h_pt : ∀ s : Fin Omega, sq (Delta * v1 s) = sq Delta * sq (v1 s) :=
        fun s => m39_sq_mul Delta (v1 s)
      rw [ensExpect_congr p h_pt, ensExpect_smul,
          mul_comm C L, mul_mul_mul_comm L C (sq Delta) _]
    rw [h_scale_lhs] at h_Dv1
    have hCv1 : C * ensExpect p (fun s => sq (v1 s)) = kB_T :=
      m39_eq_of_mul_left_cancel (mul_ne_zero hL_ne hDelta2_ne) h_Dv1
    rw [ensExpect_div_const, ensExpect_smul, hCv1]
  have h_eqL1 : ensExpect p (fun s => (L * sq (i1 s)) / 2) = kB_T / 2 := by
    have h_Di1 :
        (C * L) * ensExpect p (fun s => sq (Delta * i1 s)) = (C * sq Delta) * kB_T := by
      have h_pt : ∀ s : Fin Omega,
          sq (Delta * i1 s) =
            (sq dt * sq (yC s) + (2 * (dt * a_p)) * (yC s * yL s)) + sq a_p * sq (yL s) := by
        intro s
        rw [(h_cramer s).2, m39_sq_add (dt * yC s) (a_p * yL s),
            m39_sq_mul dt (yC s), m39_sq_mul a_p (yL s),
            mul_mul_mul_comm dt (yC s) a_p (yL s), mul_assoc 2 (dt * a_p) (yC s * yL s)]
      rw [ensExpect_congr p h_pt, ensExpect_add, ensExpect_add,
          ensExpect_smul, ensExpect_smul, ensExpect_smul,
          mul_add (C * L), mul_add (C * L),
          ← mul_assoc (C * L) (sq dt), mul_comm (C * L) (sq dt), mul_assoc (sq dt) (C * L),
          ← mul_assoc (C * L) (2 * (dt * a_p)), mul_comm (C * L) (2 * (dt * a_p)),
          mul_assoc (2 * (dt * a_p)) (C * L),
          ← mul_assoc (C * L) (sq a_p), mul_comm (C * L) (sq a_p), mul_assoc (sq a_p) (C * L),
          h_yC2, h_yCyL, h_yL2,
          ← mul_assoc (sq dt), ← mul_assoc (2 * (dt * a_p)), ← mul_assoc (sq a_p),
          ← add_mul, ← add_mul, h_poly.2.2.1]
    have h_scale_lhs :
        (C * L) * ensExpect p (fun s => sq (Delta * i1 s)) =
          (C * sq Delta) * (L * ensExpect p (fun s => sq (i1 s))) := by
      have h_pt : ∀ s : Fin Omega, sq (Delta * i1 s) = sq Delta * sq (i1 s) :=
        fun s => m39_sq_mul Delta (i1 s)
      rw [ensExpect_congr p h_pt, ensExpect_smul, mul_mul_mul_comm C L (sq Delta) _]
    rw [h_scale_lhs] at h_Di1
    have hLi1 : L * ensExpect p (fun s => sq (i1 s)) = kB_T :=
      m39_eq_of_mul_left_cancel (mul_ne_zero hC_ne hDelta2_ne) h_Di1
    rw [ensExpect_div_const, ensExpect_smul, hLi1]
  have h_vi1 : ensExpect p (fun s => v1 s * i1 s) = 0 := by
    have h_Dvi1 :
        (C * L) * ensExpect p (fun s => (Delta * v1 s) * (Delta * i1 s)) = 0 := by
      have h_pt : ∀ s : Fin Omega,
          (Delta * v1 s) * (Delta * i1 s) =
            (((b_p * dt) * sq (yC s) + (a_p * b_p - sq dt) * (yC s * yL s)) -
             (dt * a_p) * sq (yL s)) := by
        intro s
        unfold sq
        rw [(h_cramer s).1, (h_cramer s).2,
            sub_mul (b_p * yC s) (dt * yL s) (dt * yC s + a_p * yL s),
            mul_add (b_p * yC s) (dt * yC s) (a_p * yL s),
            mul_add (dt * yL s) (dt * yC s) (a_p * yL s),
            mul_mul_mul_comm b_p (yC s) dt (yC s),
            mul_mul_mul_comm b_p (yC s) a_p (yL s), mul_comm b_p a_p,
            mul_mul_mul_comm dt (yL s) dt (yC s), mul_comm (yL s) (yC s),
            mul_mul_mul_comm dt (yL s) a_p (yL s),
            sub_eq_add_neg ((b_p * dt) * (yC s * yC s) + (a_p * b_p) * (yC s * yL s)),
            neg_add ((dt * dt) * (yC s * yL s)) ((dt * a_p) * (yL s * yL s)),
            ← add_assoc ((b_p * dt) * (yC s * yC s) + (a_p * b_p) * (yC s * yL s))
                        (-((dt * dt) * (yC s * yL s))) (-((dt * a_p) * (yL s * yL s))),
            add_assoc ((b_p * dt) * (yC s * yC s))
                      ((a_p * b_p) * (yC s * yL s)) (-((dt * dt) * (yC s * yL s))),
            ← sub_eq_add_neg ((a_p * b_p) * (yC s * yL s)) ((dt * dt) * (yC s * yL s)),
            ← sub_mul (a_p * b_p) (dt * dt) (yC s * yL s),
            ← sub_eq_add_neg]
      rw [ensExpect_congr p h_pt, ensExpect_sub, ensExpect_add,
          ensExpect_smul, ensExpect_smul, ensExpect_smul,
          mul_sub (C * L), mul_add (C * L),
          ← mul_assoc (C * L) (b_p * dt), mul_comm (C * L) (b_p * dt), mul_assoc (b_p * dt) (C * L),
          ← mul_assoc (C * L) (a_p * b_p - sq dt), mul_comm (C * L) (a_p * b_p - sq dt),
          mul_assoc (a_p * b_p - sq dt) (C * L),
          ← mul_assoc (C * L) (dt * a_p), mul_comm (C * L) (dt * a_p), mul_assoc (dt * a_p) (C * L),
          h_yC2, h_yCyL, h_yL2,
          ← mul_assoc (b_p * dt), ← mul_assoc (a_p * b_p - sq dt), ← mul_assoc (dt * a_p),
          ← add_mul, ← sub_mul, h_poly.2.2.2, zero_mul]
    have h_scale_lhs :
        (C * L) * ensExpect p (fun s => (Delta * v1 s) * (Delta * i1 s)) =
          ((C * L) * sq Delta) * ensExpect p (fun s => v1 s * i1 s) := by
      have h_pt : ∀ s : Fin Omega,
          (Delta * v1 s) * (Delta * i1 s) = sq Delta * (v1 s * i1 s) :=
        fun s => mul_mul_mul_comm Delta (v1 s) Delta (i1 s)
      rw [ensExpect_congr p h_pt, ensExpect_smul, mul_assoc (C * L) (sq Delta)]
    rw [h_scale_lhs] at h_Dvi1
    exact (m39_mul_eq_zero_iff_right (mul_ne_zero (mul_ne_zero hC_ne hL_ne) hDelta2_ne)).mp h_Dvi1
  exact ⟨h_eqC1, h_eqL1, h_vi1⟩

/-! ### Part 4: Two-Resistor Thermal Noise Heat-Transfer Second Law, Zero Self-Rectification, Nyquist Matched Bound, & Stochastic Clausius Entropy -/

/-- Helper (`m39_two_resistor_samplewise_power`):
    Under parallel KCL `(G1 + G2) * v = i_N1 + i_N2`,
    1. `i_N2 - G2 * v = -(i_N1 - G1 * v)` (exact branch-current anti-symmetry),
    2. `sq (G1 + G2) * (v * (i_N1 - G1 * v)) = (G2 * sq i_N1 - G1 * sq i_N2) + (G2 - G1) * (i_N1 * i_N2)`. -/
theorem m39_two_resistor_samplewise_power
    {G1 G2 v i_N1 i_N2 : F}
    (h_kcl : (G1 + G2) * v = i_N1 + i_N2) :
    (i_N2 - G2 * v = -(i_N1 - G1 * v)) ∧
    (sq (G1 + G2) * (v * (i_N1 - G1 * v)) =
      (G2 * sq i_N1 - G1 * sq i_N2) + (G2 - G1) * (i_N1 * i_N2)) := by
  have h_sum_zero : (i_N1 - G1 * v) + (i_N2 - G2 * v) = 0 := by
    rw [sub_add_sub_comm, ← add_mul G1 G2 v, h_kcl, sub_self]
  have h_anti : i_N2 - G2 * v = -(i_N1 - G1 * v) :=
    eq_neg_of_add_eq_zero h_sum_zero
  have h_curr_scale : (G1 + G2) * (i_N1 - G1 * v) = G2 * i_N1 - G1 * i_N2 := by
    calc (G1 + G2) * (i_N1 - G1 * v)
      _ = (G1 * i_N1 + G2 * i_N1) - G1 * ((G1 + G2) * v) := by
          rw [mul_sub, add_mul G1 G2 i_N1, ← mul_assoc (G1 + G2) G1 v,
              mul_comm (G1 + G2) G1, mul_assoc G1 (G1 + G2) v]
      _ = (G1 * i_N1 + G2 * i_N1) - (G1 * i_N1 + G1 * i_N2) := by
          rw [h_kcl, mul_add]
      _ = G2 * i_N1 - G1 * i_N2 := by
          rw [← sub_add_sub_comm (G1 * i_N1) (G1 * i_N1) (G2 * i_N1) (G1 * i_N2),
              sub_self, zero_add]
  have h_quad :
      sq (G1 + G2) * (v * (i_N1 - G1 * v)) =
        (G2 * sq i_N1 - G1 * sq i_N2) + (G2 - G1) * (i_N1 * i_N2) := by
    unfold sq
    calc ((G1 + G2) * (G1 + G2)) * (v * (i_N1 - G1 * v))
      _ = ((G1 + G2) * v) * ((G1 + G2) * (i_N1 - G1 * v)) :=
          mul_mul_mul_comm (G1 + G2) (G1 + G2) v (i_N1 - G1 * v)
      _ = (i_N1 + i_N2) * (G2 * i_N1 - G1 * i_N2) := by rw [h_kcl, h_curr_scale]
      _ = (i_N1 * (G2 * i_N1) - i_N1 * (G1 * i_N2)) +
          (i_N2 * (G2 * i_N1) - i_N2 * (G1 * i_N2)) := by
          rw [add_mul, mul_sub, mul_sub]
      _ = (G2 * (i_N1 * i_N1) - G1 * (i_N1 * i_N2)) +
          (G2 * (i_N1 * i_N2) - G1 * (i_N2 * i_N2)) := by
          rw [← mul_assoc i_N1 G2 i_N1, mul_comm i_N1 G2, mul_assoc G2 i_N1 i_N1,
              ← mul_assoc i_N1 G1 i_N2, mul_comm i_N1 G1, mul_assoc G1 i_N1 i_N2,
              ← mul_assoc i_N2 G2 i_N1, mul_comm i_N2 G2, mul_assoc G2 i_N2 i_N1,
              mul_comm i_N2 i_N1,
              ← mul_assoc i_N2 G1 i_N2, mul_comm i_N2 G1, mul_assoc G1 i_N2 i_N2]
      _ = (G2 * (i_N1 * i_N1) - G1 * (i_N2 * i_N2)) + (G2 - G1) * (i_N1 * i_N2) := by
          rw [sub_mul G2 G1 (i_N1 * i_N2),
              sub_eq_add_neg (G2 * (i_N1 * i_N1)) (G1 * (i_N1 * i_N2)),
              sub_eq_add_neg (G2 * (i_N1 * i_N2)) (G1 * (i_N2 * i_N2)),
              add_add_add_comm (G2 * (i_N1 * i_N1)) (-(G1 * (i_N1 * i_N2)))
                               (G2 * (i_N1 * i_N2)) (-(G1 * (i_N2 * i_N2))),
              add_comm (G2 * (i_N1 * i_N1)) (G2 * (i_N1 * i_N2)),
              add_add_add_comm (G2 * (i_N1 * i_N2)) (G2 * (i_N1 * i_N1))
                               (-(G1 * (i_N1 * i_N2))) (-(G1 * (i_N2 * i_N2))),
              ← sub_eq_add_neg (G2 * (i_N1 * i_N2)) (G1 * (i_N1 * i_N2)),
              ← sub_eq_add_neg (G2 * (i_N1 * i_N1)) (G1 * (i_N2 * i_N2)),
              add_comm (G2 * (i_N1 * i_N2) - G1 * (i_N1 * i_N2))]
  exact ⟨h_anti, h_quad⟩

/-- **Theorem 39.13 (`emergent_nyquist_two_temperature_heat_flow_second_law`)**:
    **Two-Resistor Thermal Noise Heat-Transfer Second Law & Zero Self-Rectification**:
    Connect two noisy resistors `(G1, kB_T1)` and `(G2, kB_T2)` (`0 < G1`, `0 < G2`, `0 < dt`)
    with independent Johnson-Nyquist current sources `i_N1, i_N2`
    (`E[i_N1²] = (2 * G1 * kB_T1) / dt`, `E[i_N2²] = (2 * G2 * kB_T2) / dt`, `E[i_N1 * i_N2] = 0`)
    in parallel (`∀ s, (G1 + G2) * v s = i_N1 s + i_N2 s`).
    For the net ensemble electrical fluctuation power `P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))`
    flowing from resistor 1 into resistor 2:
    1. **Exact Stochastic Power Conservation**: `ensExpect p (fun s => v s * (i_N2 s - G2 * v s)) = - P_1_to_2`,
    2. **Exact Fluctuation Fourier Heat-Transfer Law**:
       `P_1_to_2 = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)`
       (equivalently `(G1 + G2) * P_1_to_2 = ((2 * (G1 * G2)) / ((G1 + G2) * dt)) * (kB_T1 - kB_T2)`),
    3. **Thermal Detailed Balance / Zero Self-Rectification**:
       `P_1_to_2 = 0 ↔ kB_T1 = kB_T2` (in particular, when `kB_T1 = kB_T2`, `P_1_to_2 = 0` identically:
       thermal noise at uniform temperature can NEVER self-rectify or deliver net directed power!),
    4. **Emergent Stochastic Second Law**:
       `0 < P_1_to_2 ↔ kB_T2 < kB_T1` (fluctuation energy flows strictly from the hotter resistor to the colder resistor!). -/
theorem emergent_nyquist_two_temperature_heat_flow_second_law {Omega : Nat}
    {G1 G2 kB_T1 kB_T2 dt : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hdt : (0 : F) < dt)
    (p v i_N1 i_N2 : Fin Omega → F)
    (h_var1 : ensExpect p (fun s => sq (i_N1 s)) = (2 * G1 * kB_T1) / dt)
    (h_var2 : ensExpect p (fun s => sq (i_N2 s)) = (2 * G2 * kB_T2) / dt)
    (h_indep : ensExpect p (fun s => i_N1 s * i_N2 s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G1 + G2) * v s = i_N1 s + i_N2 s) :
    let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
    (ensExpect p (fun s => v s * (i_N2 s - G2 * v s)) = -P_1_to_2) ∧
    (P_1_to_2 = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)) ∧
    ((G1 + G2) * P_1_to_2 = ((2 * (G1 * G2)) / ((G1 + G2) * dt)) * (kB_T1 - kB_T2)) ∧
    (kB_T1 = kB_T2 → P_1_to_2 = 0) ∧
    (P_1_to_2 = 0 ↔ kB_T1 = kB_T2) ∧
    ((0 : F) < P_1_to_2 ↔ kB_T2 < kB_T1) := by
  dsimp only
  let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
  have hG12_pos : (0 : F) < G1 + G2 := add_pos hG1 hG2
  have hG12_ne : G1 + G2 ≠ 0 := ne_of_gt hG12_pos
  have hG12_sq_pos : (0 : F) < sq (G1 + G2) := sq_pos_of_ne_zero hG12_ne
  have hG12_sq_ne : sq (G1 + G2) ≠ 0 := ne_of_gt hG12_sq_pos
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h_anti : ensExpect p (fun s => v s * (i_N2 s - G2 * v s)) = -P_1_to_2 := by
    calc ensExpect p (fun s => v s * (i_N2 s - G2 * v s))
      _ = ensExpect p (fun s => -(v s * (i_N1 s - G1 * v s))) :=
          ensExpect_congr p (fun s => by
            rw [(m39_two_resistor_samplewise_power (h_kcl s)).1, mul_neg])
      _ = -P_1_to_2 := ensExpect_neg p _
  have h_scaled :
      sq (G1 + G2) * P_1_to_2 = ((2 * (G1 * G2)) / dt) * (kB_T1 - kB_T2) := by
    calc sq (G1 + G2) * P_1_to_2
      _ = ensExpect p (fun s => sq (G1 + G2) * (v s * (i_N1 s - G1 * v s))) :=
          (ensExpect_smul p (sq (G1 + G2)) _).symm
      _ = ensExpect p (fun s =>
            (G2 * sq (i_N1 s) - G1 * sq (i_N2 s)) + (G2 - G1) * (i_N1 s * i_N2 s)) :=
          ensExpect_congr p (fun s => (m39_two_resistor_samplewise_power (h_kcl s)).2)
      _ = (G2 * ((2 * G1 * kB_T1) / dt) - G1 * ((2 * G2 * kB_T2) / dt)) + (G2 - G1) * 0 := by
          rw [ensExpect_add, ensExpect_sub,
              ensExpect_smul p G2, ensExpect_smul p G1, ensExpect_smul p (G2 - G1),
              h_var1, h_var2, h_indep]
      _ = ((2 * (G1 * G2)) * kB_T1) / dt - ((2 * (G1 * G2)) * kB_T2) / dt := by
          rw [mul_zero, add_zero, m39_mul_div_assoc G2, m39_mul_div_assoc G1]
          have c1 : G2 * (2 * G1 * kB_T1) = (2 * (G1 * G2)) * kB_T1 := by
            rw [← mul_assoc G2 (2 * G1) kB_T1, mul_comm G2 (2 * G1), mul_assoc 2 G1 G2]
          have c2 : G1 * (2 * G2 * kB_T2) = (2 * (G1 * G2)) * kB_T2 := by
            rw [← mul_assoc G1 (2 * G2) kB_T2, ← mul_assoc G1 2 G2, mul_comm G1 2, mul_assoc 2 G1 G2]
          rw [c1, c2]
      _ = ((2 * (G1 * G2)) / dt) * (kB_T1 - kB_T2) := by
          rw [← m39_sub_div, ← mul_sub (2 * (G1 * G2)) kB_T1 kB_T2,
              div_eq_mul_inv ((2 * (G1 * G2)) * (kB_T1 - kB_T2)) dt,
              mul_assoc (2 * (G1 * G2)) (kB_T1 - kB_T2) (inv dt),
              mul_comm (kB_T1 - kB_T2) (inv dt),
              ← mul_assoc (2 * (G1 * G2)) (inv dt) (kB_T1 - kB_T2),
              ← div_eq_mul_inv (2 * (G1 * G2)) dt]
  have h_law : P_1_to_2 = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2) := by
    apply m39_eq_of_mul_left_cancel hG12_sq_ne
    rw [h_scaled]
    calc ((2 * (G1 * G2)) / dt) * (kB_T1 - kB_T2)
      _ = (sq (G1 + G2) * ((2 * (G1 * G2)) / (sq (G1 + G2) * dt))) * (kB_T1 - kB_T2) := by
          apply congrArg (fun z => z * (kB_T1 - kB_T2))
          rw [div_eq_mul_inv (2 * (G1 * G2)) (sq (G1 + G2) * dt),
              m39_inv_mul hG12_sq_ne hdt_ne,
              ← mul_assoc (2 * (G1 * G2)) (inv (sq (G1 + G2))) (inv dt),
              ← mul_assoc (sq (G1 + G2)) ((2 * (G1 * G2)) * inv (sq (G1 + G2))) (inv dt),
              mul_comm (2 * (G1 * G2)) (inv (sq (G1 + G2))),
              ← mul_assoc (sq (G1 + G2)) (inv (sq (G1 + G2))) (2 * (G1 * G2)),
              mul_inv_cancel hG12_sq_ne, one_mul, ← div_eq_mul_inv]
      _ = sq (G1 + G2) * (((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)) :=
          mul_assoc _ _ _
  have h_law_gsum :
      (G1 + G2) * P_1_to_2 = ((2 * (G1 * G2)) / ((G1 + G2) * dt)) * (kB_T1 - kB_T2) := by
    apply m39_eq_of_mul_left_cancel hG12_ne
    have h_sq_assoc : (G1 + G2) * ((G1 + G2) * P_1_to_2) = sq (G1 + G2) * P_1_to_2 :=
      (mul_assoc (G1 + G2) (G1 + G2) P_1_to_2).symm
    rw [h_sq_assoc, h_scaled]
    calc ((2 * (G1 * G2)) / dt) * (kB_T1 - kB_T2)
      _ = ((G1 + G2) * ((2 * (G1 * G2)) / ((G1 + G2) * dt))) * (kB_T1 - kB_T2) := by
          apply congrArg (fun z => z * (kB_T1 - kB_T2))
          rw [div_eq_mul_inv (2 * (G1 * G2)) ((G1 + G2) * dt),
              m39_inv_mul hG12_ne hdt_ne,
              ← mul_assoc (2 * (G1 * G2)) (inv (G1 + G2)) (inv dt),
              ← mul_assoc (G1 + G2) ((2 * (G1 * G2)) * inv (G1 + G2)) (inv dt),
              mul_comm (2 * (G1 * G2)) (inv (G1 + G2)),
              ← mul_assoc (G1 + G2) (inv (G1 + G2)) (2 * (G1 * G2)),
              mul_inv_cancel hG12_ne, one_mul, ← div_eq_mul_inv]
      _ = (G1 + G2) * (((2 * (G1 * G2)) / ((G1 + G2) * dt)) * (kB_T1 - kB_T2)) :=
          mul_assoc _ _ _
  have h_coeff_pos : (0 : F) < (2 * (G1 * G2)) / (sq (G1 + G2) * dt) :=
    div_pos (OrderedField.mul_pos two_pos (OrderedField.mul_pos hG1 hG2))
            (OrderedField.mul_pos hG12_sq_pos hdt)
  have h_coeff_ne : (2 * (G1 * G2)) / (sq (G1 + G2) * dt) ≠ 0 := ne_of_gt h_coeff_pos
  have h_zero_iff : P_1_to_2 = 0 ↔ kB_T1 = kB_T2 := by
    rw [h_law]
    exact (m39_mul_eq_zero_iff_right h_coeff_ne).trans sub_eq_zero_iff
  have h_second_law : (0 : F) < P_1_to_2 ↔ kB_T2 < kB_T1 := by
    rw [h_law]
    constructor
    · intro hP
      have h_sub_pos : (0 : F) < kB_T1 - kB_T2 := by
        have hm := OrderedField.mul_pos (inv_pos h_coeff_pos) hP
        rw [← mul_assoc, inv_mul_cancel h_coeff_ne, one_mul] at hm
        exact hm
      exact lt_of_sub_pos h_sub_pos
    · intro hlt
      exact OrderedField.mul_pos h_coeff_pos (sub_pos_of_lt hlt)
  exact ⟨h_anti, h_law, h_law_gsum, h_zero_iff.mpr, h_zero_iff, h_second_law⟩

/-- **Theorem 39.14 (`emergent_nyquist_universal_matched_power_bound`)**:
    **Nyquist 1928 Universal Conductance-Independent Maximum Thermal Power Theorem**:
    Under the hypotheses of `emergent_nyquist_two_temperature_heat_flow_second_law`:
    1. Exact Impedance-Matching Quantum-Channel Decomposition:
       `P_1_to_2 = ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt))`,
    2. Universal Conductance-Independent Upper Bound (for `kB_T2 ≤ kB_T1`):
       `P_1_to_2 ≤ (kB_T1 - kB_T2) / (2 * dt)`,
    3. Conductance-Independent Matched-Load Equality (`G1 = G2`):
       `G1 = G2 → P_1_to_2 = (kB_T1 - kB_T2) / (2 * dt)` (strictly independent of `G1`!). -/
theorem emergent_nyquist_universal_matched_power_bound {Omega : Nat}
    {G1 G2 kB_T1 kB_T2 dt : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hdt : (0 : F) < dt)
    (p v i_N1 i_N2 : Fin Omega → F)
    (h_var1 : ensExpect p (fun s => sq (i_N1 s)) = (2 * G1 * kB_T1) / dt)
    (h_var2 : ensExpect p (fun s => sq (i_N2 s)) = (2 * G2 * kB_T2) / dt)
    (h_indep : ensExpect p (fun s => i_N1 s * i_N2 s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G1 + G2) * v s = i_N1 s + i_N2 s) :
    let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
    (P_1_to_2 = ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt))) ∧
    (kB_T2 ≤ kB_T1 → P_1_to_2 ≤ (kB_T1 - kB_T2) / (2 * dt)) ∧
    (G1 = G2 → P_1_to_2 = (kB_T1 - kB_T2) / (2 * dt)) := by
  have h_law := (emergent_nyquist_two_temperature_heat_flow_second_law
    hG1 hG2 hdt p v i_N1 i_N2 h_var1 h_var2 h_indep h_kcl).2.1
  dsimp only at h_law ⊢
  have hG12_pos : (0 : F) < G1 + G2 := add_pos hG1 hG2
  have hG12_ne : G1 + G2 ≠ 0 := ne_of_gt hG12_pos
  have hG12_sq_pos : (0 : F) < sq (G1 + G2) := sq_pos_of_ne_zero hG12_ne
  have hG12_sq_ne : sq (G1 + G2) ≠ 0 := ne_of_gt hG12_sq_pos
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h2dt_pos : (0 : F) < 2 * dt := OrderedField.mul_pos two_pos hdt
  have h2dt_ne : 2 * dt ≠ 0 := ne_of_gt h2dt_pos
  have h_decomp :
      ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) =
        ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt)) := by
    rw [h_law, m39_div_mul_div hG12_sq_ne h2dt_ne]
    calc ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)
      _ = ((2 * (G1 * G2)) * (kB_T1 - kB_T2)) / (sq (G1 + G2) * dt) := by
          rw [div_eq_mul_inv, div_eq_mul_inv,
              mul_assoc (2 * (G1 * G2)) (inv (sq (G1 + G2) * dt)) (kB_T1 - kB_T2),
              mul_comm (inv (sq (G1 + G2) * dt)) (kB_T1 - kB_T2),
              ← mul_assoc]
      _ = ((4 * (G1 * G2)) * (kB_T1 - kB_T2)) / (sq (G1 + G2) * (2 * dt)) := by
          rw [m39_four_eq_two_mul_two, mul_assoc 2 2 (G1 * G2),
              mul_assoc 2 (2 * (G1 * G2)) (kB_T1 - kB_T2),
              ← mul_assoc (sq (G1 + G2)) 2 dt, mul_comm (sq (G1 + G2)) 2,
              mul_assoc 2 (sq (G1 + G2)) dt,
              div_eq_mul_inv (2 * ((2 * (G1 * G2)) * (kB_T1 - kB_T2))),
              m39_inv_mul two_ne_zero (mul_ne_zero hG12_sq_ne hdt_ne),
              mul_mul_mul_comm 2 ((2 * (G1 * G2)) * (kB_T1 - kB_T2)) (inv 2) _,
              mul_inv_cancel two_ne_zero, one_mul, ← div_eq_mul_inv]
  have h_deficit :
      1 - (4 * (G1 * G2)) / sq (G1 + G2) = sq (G1 - G2) / sq (G1 + G2) := by
    rw [← m39_div_self hG12_sq_ne, ← m39_sub_div, ← m39_sq_sub_add_four_mul G1 G2,
        add_sub_cancel]
  refine ⟨h_decomp, ?_, ?_⟩
  · intro hT_le
    apply hyst_sub_nonneg_iff.mp
    rw [h_decomp]
    have h_diff :
        (kB_T1 - kB_T2) / (2 * dt) -
          ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt)) =
        (sq (G1 - G2) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt)) := by
      calc (kB_T1 - kB_T2) / (2 * dt) -
             ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt))
        _ = (1 - (4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt)) := by
            rw [sub_mul, one_mul]
        _ = (sq (G1 - G2) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt)) := by
            rw [h_deficit]
    rw [h_diff]
    exact mul_nonneg
      (m39_div_nonneg (sq_nonneg (G1 - G2)) hG12_sq_pos)
      (m39_div_nonneg (hyst_sub_nonneg_iff.mpr hT_le) h2dt_pos)
  · intro h_eqG
    rw [h_decomp, h_eqG]
    have h_match : (4 * (G2 * G2)) / sq (G2 + G2) = 1 := by
      have h_num_den : 4 * (G2 * G2) = sq (G2 + G2) := by
        rw [← m39_sq_sub_add_four_mul G2 G2, sub_self, m39_sq_zero, zero_add]
      rw [h_num_den]
      have h2G_ne : G2 + G2 ≠ 0 := ne_of_gt (add_pos hG2 hG2)
      exact m39_div_self (mul_ne_zero h2G_ne h2G_ne)
    rw [h_match, one_mul]

/-- **Theorem 39.15 (`emergent_two_temperature_stochastic_clausius_entropy_production`)**:
    **Emergent Two-Temperature Stochastic Clausius Entropy Production Theorem**:
    For positive absolute thermal energy scales `0 < kB_T1` and `0 < kB_T2`, the net stochastic
    Clausius entropy production rate `P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1` satisfies:
    1. Exact Sum-of-Squares Formula:
       `P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1 = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (sq (kB_T1 - kB_T2) / (kB_T1 * kB_T2))`,
    2. Unconditional Second-Law Non-Negativity: `0 ≤ P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1`,
    3. Strict Positivity off Isothermal Equilibrium:
       `0 < P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1 ↔ kB_T1 ≠ kB_T2`! -/
theorem emergent_two_temperature_stochastic_clausius_entropy_production {Omega : Nat}
    {G1 G2 kB_T1 kB_T2 dt : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hdt : (0 : F) < dt)
    (hT1 : (0 : F) < kB_T1) (hT2 : (0 : F) < kB_T2)
    (p v i_N1 i_N2 : Fin Omega → F)
    (h_var1 : ensExpect p (fun s => sq (i_N1 s)) = (2 * G1 * kB_T1) / dt)
    (h_var2 : ensExpect p (fun s => sq (i_N2 s)) = (2 * G2 * kB_T2) / dt)
    (h_indep : ensExpect p (fun s => i_N1 s * i_N2 s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G1 + G2) * v s = i_N1 s + i_N2 s) :
    let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
    (P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1 =
      ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) *
        (sq (kB_T1 - kB_T2) / (kB_T1 * kB_T2))) ∧
    ((0 : F) ≤ P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1) ∧
    ((0 : F) < P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1 ↔ kB_T1 ≠ kB_T2) := by
  have h_law := (emergent_nyquist_two_temperature_heat_flow_second_law
    hG1 hG2 hdt p v i_N1 i_N2 h_var1 h_var2 h_indep h_kcl).2.1
  dsimp only at h_law ⊢
  have hT1_ne : kB_T1 ≠ 0 := ne_of_gt hT1
  have hT2_ne : kB_T2 ≠ 0 := ne_of_gt hT2
  have hT12_pos : (0 : F) < kB_T1 * kB_T2 := OrderedField.mul_pos hT1 hT2
  have hG12_sq_pos : (0 : F) < sq (G1 + G2) := sq_pos_of_ne_zero (ne_of_gt (add_pos hG1 hG2))
  have h_coeff_pos : (0 : F) < (2 * (G1 * G2)) / (sq (G1 + G2) * dt) :=
    div_pos (OrderedField.mul_pos two_pos (OrderedField.mul_pos hG1 hG2))
            (OrderedField.mul_pos hG12_sq_pos hdt)
  have h_inv_diff : inv kB_T2 - inv kB_T1 = (kB_T1 - kB_T2) / (kB_T1 * kB_T2) := by
    apply eq_of_mul_right_cancel (ne_of_gt hT12_pos)
    rw [div_mul_cancel _ (ne_of_gt hT12_pos), sub_mul]
    have t1 : inv kB_T2 * (kB_T1 * kB_T2) = kB_T1 := by
      rw [mul_comm kB_T1 kB_T2, ← mul_assoc, inv_mul_cancel hT2_ne, one_mul]
    have t2 : inv kB_T1 * (kB_T1 * kB_T2) = kB_T2 := by
      rw [← mul_assoc, inv_mul_cancel hT1_ne, one_mul]
    rw [t1, t2]
  have h_sos :
      ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T2 -
        ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T1 =
        ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) *
          (sq (kB_T1 - kB_T2) / (kB_T1 * kB_T2)) := by
    calc ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T2 -
           ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T1
      _ = ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) * (inv kB_T2 - inv kB_T1) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub]
      _ = (((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)) *
            ((kB_T1 - kB_T2) / (kB_T1 * kB_T2)) := by
          rw [h_law, h_inv_diff]
      _ = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) *
            (sq (kB_T1 - kB_T2) / (kB_T1 * kB_T2)) := by
          rw [mul_assoc, m39_mul_div_assoc (kB_T1 - kB_T2) (kB_T1 - kB_T2) (kB_T1 * kB_T2)]
          rfl
  have h_nn :
      (0 : F) ≤ ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T2 -
                  ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T1 := by
    rw [h_sos]
    exact mul_nonneg (le_of_lt h_coeff_pos)
                     (m39_div_nonneg (sq_nonneg (kB_T1 - kB_T2)) hT12_pos)
  have h_strict :
      ((0 : F) < ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T2 -
                   ensExpect p (fun s => v s * (i_N1 s - G1 * v s)) / kB_T1) ↔
        kB_T1 ≠ kB_T2 := by
    rw [h_sos]
    constructor
    · intro hpos heq
      rw [heq, sub_self, m39_sq_zero, m39_zero_div, mul_zero] at hpos
      exact OrderedField.lt_irrefl 0 hpos
    · intro hne
      have h_sub_ne : kB_T1 - kB_T2 ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
      exact OrderedField.mul_pos h_coeff_pos
        (div_pos (sq_pos_of_ne_zero h_sub_ne) hT12_pos)
  exact ⟨h_sos, h_nn, h_strict⟩

end FluctuationDissipationAndEquipartitionModule

/-! ## Module 40: Emergent Kron Star-Mesh Network Reduction, Wye-Delta (`Y`-`Δ`) Exact Dissipation Equivalence, & Effective-Resistance Metric Space Triangle Inequality -/

section KronReductionAndResistanceMetricModule

variable {F : Type u} [OrderedField F]

/-! ### 40.1 Algebraic, Quadratic, & Finite-Sum Foundation Helpers (`m40_*`) -/

private theorem m40_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m40_two_mul (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m40_mul_two (x : F) : x * (2 : F) = x + x := by
  rw [mul_comm, m40_two_mul]

private theorem m40_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m40_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m40_finSum_mul : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f * c = finSum n (fun i => f i * c)
  | 0, _, c => zero_mul c
  | n + 1, f, c => by
    show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c =
         finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c
    rw [add_mul, m40_finSum_mul n]

theorem m40_sq_neg_sub (x y : F) : sq (y - x) = sq (x - y) := by
  unfold sq
  rw [← neg_sub x y, neg_mul_neg]

private theorem m40_sq_add_expand (a b : F) :
    sq (a + b) = (sq a + sq b) + (a * b + a * b) := by
  unfold sq
  calc (a + b) * (a + b)
    _ = a * (a + b) + b * (a + b) := add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [mul_add a a b, mul_add b a b]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = (a * a + b * b) + (a * b + a * b) := by
        rw [add_comm (a * b) (b * b), add_add_add_comm]

private theorem m40_sq_diff_expand (a b : F) :
    sq b - sq a = sq (b - a) + (a * (b - a) + a * (b - a)) := by
  have h_exp : sq b = (sq (b - a) + (a * (b - a) + a * (b - a))) + sq a := by
    calc sq b
      _ = sq ((b - a) + a) := by rw [sub_add_cancel b a]
      _ = (sq (b - a) + sq a) + ((b - a) * a + (b - a) * a) := m40_sq_add_expand (b - a) a
      _ = (sq (b - a) + sq a) + (a * (b - a) + a * (b - a)) := by rw [mul_comm (b - a) a]
      _ = (sq (b - a) + (a * (b - a) + a * (b - a))) + sq a := by
          rw [add_assoc (sq (b - a)) (sq a) (a * (b - a) + a * (b - a)),
              add_comm (sq a) (a * (b - a) + a * (b - a)),
              ← add_assoc (sq (b - a)) (a * (b - a) + a * (b - a)) (sq a)]
  rw [h_exp, add_sub_cancel]

private theorem m40_weighted_sq_diff (w a b : F) :
    w * sq b - w * sq a =
      w * sq (b - a) + ((w * a) * (b - a) + (w * a) * (b - a)) := by
  calc w * sq b - w * sq a
    _ = w * (sq b - sq a) := (mul_sub w (sq b) (sq a)).symm
    _ = w * (sq (b - a) + (a * (b - a) + a * (b - a))) := by rw [m40_sq_diff_expand a b]
    _ = w * sq (b - a) + w * (a * (b - a) + a * (b - a)) := mul_add w _ _
    _ = w * sq (b - a) + (w * (a * (b - a)) + w * (a * (b - a))) := by rw [mul_add w _ _]
    _ = w * sq (b - a) + ((w * a) * (b - a) + (w * a) * (b - a)) := by
        rw [← mul_assoc w a (b - a)]

private theorem m40_sub_sub_sub_comm (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  rw [sub_eq_add_neg (a - b) (c - d), sub_eq_add_neg a b, sub_eq_add_neg c d,
      neg_add c (-d), neg_neg d,
      sub_eq_add_neg (a - c) (b - d), sub_eq_add_neg a c, sub_eq_add_neg b d,
      neg_add b (-d), neg_neg d]
  exact add_add_add_comm a (-b) (-c) d

private theorem m40_neg_sub_neg (a b : F) : (-a) - (-b) = -(a - b) := by
  rw [sub_eq_add_neg (-a) (-b), ← neg_add a (-b), ← sub_eq_add_neg a b]

private theorem m40_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq =>
    rw [← heq]
    exact hab

private theorem m40_add_eq_zero_of_nonneg {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := by
    cases (le_iff_lt_or_eq 0 a).mp ha with
    | inr heq => exact heq.symm
    | inl hap =>
      have hpos : (0 : F) < a + b := add_pos_of_pos_of_nonneg hap hb
      rw [hab] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
  have hb0 : b = 0 := by
    rw [ha0, zero_add] at hab
    exact hab
  exact ⟨ha0, hb0⟩

private theorem m40_finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → F}
    (hf : ∀ i : Fin n, (0 : F) ≤ f i) (hsum : finSum n f = 0) :
    ∀ i : Fin n, f i = 0 := by
  intro i
  cases (le_iff_lt_or_eq 0 (f i)).mp (hf i) with
  | inr heq => exact heq.symm
  | inl hpos =>
    have h_gt : (0 : F) < finSum n f := finSum_pos_of_pos_at n f hf i hpos
    rw [hsum] at h_gt
    exact False.elim (OrderedField.lt_irrefl 0 h_gt)

private theorem m40_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0 := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hlt =>
    have hne : x ≠ 0 := fun hx => OrderedField.lt_irrefl 0 (hx ▸ hlt)
    have hpos := sq_pos_of_ne_zero hne
    rw [h] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hpos := sq_pos_of_ne_zero (ne_of_gt hgt)
      rw [h] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)

/-! ### 40.2 Exact Wye-to-Delta (`Y ↔ Δ`) 3-Terminal Equivalence, Dissipation Invariance, & Inverse Synthesis -/

theorem m40_three_sum_cycle1 (a b c : F) : (b + c) + a = (a + b) + c := by
  calc (b + c) + a
    _ = a + (b + c) := add_comm (b + c) a
    _ = (a + b) + c := (add_assoc a b c).symm

theorem m40_three_sum_cycle2 (a b c : F) : (c + a) + b = (a + b) + c := by
  calc (c + a) + b
    _ = ((a + c) + b) := by rw [add_comm c a]
    _ = a + (c + b) := add_assoc a c b
    _ = a + (b + c) := by rw [add_comm c b]
    _ = (a + b) + c := (add_assoc a b c).symm

theorem m40_wye_kcl_expand (G1 G2 G3 phi0 phi1 phi2 phi3 : F) :
    (G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) =
      ((G1 * phi1 + G2 * phi2) + G3 * phi3) - ((G1 + G2) + G3) * phi0 := by
  calc (G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0)
    _ = ((G1 * phi1 - G1 * phi0) + (G2 * phi2 - G2 * phi0)) + (G3 * phi3 - G3 * phi0) := by
        rw [mul_sub, mul_sub, mul_sub]
    _ = ((G1 * phi1 + G2 * phi2) - (G1 * phi0 + G2 * phi0)) + (G3 * phi3 - G3 * phi0) := by
        rw [sub_add_sub_comm]
    _ = ((G1 * phi1 + G2 * phi2) + G3 * phi3) - ((G1 * phi0 + G2 * phi0) + G3 * phi0) :=
        sub_add_sub_comm _ _ _ _
    _ = ((G1 * phi1 + G2 * phi2) + G3 * phi3) - ((G1 + G2) + G3) * phi0 := by
        rw [← add_mul G1 G2 phi0, ← add_mul (G1 + G2) G3 phi0]

theorem m40_wye_port1_poly (G1 G2 G3 phi1 phi2 phi3 : F) :
    G1 * (phi1 * ((G1 + G2) + G3) - ((G1 * phi1 + G2 * phi2) + G3 * phi3)) =
      (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3) := by
  have h_inner :
      phi1 * ((G1 + G2) + G3) - ((G1 * phi1 + G2 * phi2) + G3 * phi3) =
        G2 * (phi1 - phi2) + G3 * (phi1 - phi3) := by
    calc phi1 * ((G1 + G2) + G3) - ((G1 * phi1 + G2 * phi2) + G3 * phi3)
      _ = ((phi1 * G1 + phi1 * G2) + phi1 * G3) - ((G1 * phi1 + G2 * phi2) + G3 * phi3) := by
          rw [mul_add phi1 (G1 + G2) G3, mul_add phi1 G1 G2]
      _ = ((G1 * phi1 + G2 * phi1) + G3 * phi1) - ((G1 * phi1 + G2 * phi2) + G3 * phi3) := by
          rw [mul_comm phi1 G1, mul_comm phi1 G2, mul_comm phi1 G3]
      _ = ((G1 * phi1 + G2 * phi1) - (G1 * phi1 + G2 * phi2)) + (G3 * phi1 - G3 * phi3) :=
          (sub_add_sub_comm _ _ _ _).symm
      _ = ((G1 * phi1 - G1 * phi1) + (G2 * phi1 - G2 * phi2)) + (G3 * phi1 - G3 * phi3) := by
          rw [← sub_add_sub_comm (G1 * phi1) (G1 * phi1) (G2 * phi1) (G2 * phi2)]
      _ = (G2 * phi1 - G2 * phi2) + (G3 * phi1 - G3 * phi3) := by
          rw [sub_self (G1 * phi1), zero_add]
      _ = G2 * (phi1 - phi2) + G3 * (phi1 - phi3) := by
          rw [← mul_sub G2 phi1 phi2, ← mul_sub G3 phi1 phi3]
  rw [h_inner, mul_add, ← mul_assoc G1 G2 (phi1 - phi2),
      ← mul_assoc G1 G3 (phi1 - phi3), mul_comm G1 G3]

theorem m40_wye_port1_current {G1 G2 G3 phi0 phi1 phi2 phi3 : F}
    (hG_sum_ne : (G1 + G2) + G3 ≠ 0)
    (h_phi0_mul : ((G1 + G2) + G3) * phi0 = (G1 * phi1 + G2 * phi2) + G3 * phi3) :
    G1 * (phi1 - phi0) =
      ((G1 * G2) / ((G1 + G2) + G3)) * (phi1 - phi2) +
      ((G3 * G1) / ((G1 + G2) + G3)) * (phi1 - phi3) := by
  let G_sum := (G1 + G2) + G3
  apply eq_of_mul_right_cancel hG_sum_ne
  have h_lhs :
      (G1 * (phi1 - phi0)) * G_sum =
        (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3) := by
    calc (G1 * (phi1 - phi0)) * G_sum
      _ = G1 * ((phi1 - phi0) * G_sum) := mul_assoc G1 (phi1 - phi0) G_sum
      _ = G1 * (phi1 * G_sum - phi0 * G_sum) := by rw [sub_mul]
      _ = G1 * (phi1 * G_sum - ((G1 * phi1 + G2 * phi2) + G3 * phi3)) := by
          rw [mul_comm phi0 G_sum, h_phi0_mul]
      _ = (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3) :=
          m40_wye_port1_poly G1 G2 G3 phi1 phi2 phi3
  have h_rhs :
      (((G1 * G2) / G_sum) * (phi1 - phi2) + ((G3 * G1) / G_sum) * (phi1 - phi3)) * G_sum =
        (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3) := by
    calc (((G1 * G2) / G_sum) * (phi1 - phi2) + ((G3 * G1) / G_sum) * (phi1 - phi3)) * G_sum
      _ = (((G1 * G2) / G_sum) * (phi1 - phi2)) * G_sum +
          (((G3 * G1) / G_sum) * (phi1 - phi3)) * G_sum := add_mul _ _ G_sum
      _ = (((G1 * G2) / G_sum) * G_sum) * (phi1 - phi2) +
          (((G3 * G1) / G_sum) * G_sum) * (phi1 - phi3) := by
          rw [mul_assoc ((G1 * G2) / G_sum) (phi1 - phi2) G_sum,
              mul_comm (phi1 - phi2) G_sum,
              ← mul_assoc ((G1 * G2) / G_sum) G_sum (phi1 - phi2),
              mul_assoc ((G3 * G1) / G_sum) (phi1 - phi3) G_sum,
              mul_comm (phi1 - phi3) G_sum,
              ← mul_assoc ((G3 * G1) / G_sum) G_sum (phi1 - phi3)]
      _ = (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3) := by
          rw [div_mul_cancel _ hG_sum_ne, div_mul_cancel _ hG_sum_ne]
  exact h_lhs.trans h_rhs.symm

theorem m40_delta_branch_pair (g a b : F) :
    (g * (a - b)) * a + (g * (b - a)) * b = g * sq (a - b) := by
  unfold sq
  calc (g * (a - b)) * a + (g * (b - a)) * b
    _ = g * ((a - b) * a) + g * ((b - a) * b) := by
        rw [mul_assoc g (a - b) a, mul_assoc g (b - a) b]
    _ = g * ((a - b) * a + (-(a - b)) * b) := by
        rw [← neg_sub a b, ← mul_add]
    _ = g * ((a - b) * a - (a - b) * b) := by
        rw [neg_mul (a - b) b, ← sub_eq_add_neg]
    _ = g * ((a - b) * (a - b)) := by
        rw [← mul_sub (a - b) a b]

/-- **Theorem 40.1 (`emergent_wye_delta_exact_equivalence`)**:
    Exact 3-Terminal Wye-to-Delta (`Y ↔ Δ`) Network Equivalence & Lagrange Dissipation Invariance
    purely over `OrderedField F`:
    Given positive star conductances `0 < G1, 0 < G2, 0 < G3` (`G_sum := G1 + G2 + G3 > 0`),
    1. Interior KCL `(G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) = 0` holds
       **if and only if** `phi0 = ((G1 * phi1 + G2 * phi2) + G3 * phi3) / (G1 + G2 + G3)`;
    2. All three reduced `Δ`-mesh conductances `G12 := (G1 * G2) / G_sum`,
       `G23 := (G2 * G3) / G_sum`, `G31 := (G3 * G1) / G_sum` are strictly positive;
    3. **Exact Terminal Current Equivalence** holds at all three ports `k ∈ {1, 2, 3}`;
    4. **Exact Joule Dissipation Invariance**: total 3-branch Wye star Joule power equals
       total 3-edge `Δ`-mesh Joule power identically. -/
theorem emergent_wye_delta_exact_equivalence
    {G1 G2 G3 phi0 phi1 phi2 phi3 : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hG3 : (0 : F) < G3) :
    let G_sum := (G1 + G2) + G3
    let G12 := (G1 * G2) / G_sum
    let G23 := (G2 * G3) / G_sum
    let G31 := (G3 * G1) / G_sum
    ((0 : F) < G_sum ∧ (0 : F) < G12 ∧ (0 : F) < G23 ∧ (0 : F) < G31) ∧
    (((G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) = 0) ↔
      phi0 = ((G1 * phi1 + G2 * phi2) + G3 * phi3) / G_sum) ∧
    (((G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) = 0) →
      (G1 * (phi1 - phi0) = G12 * (phi1 - phi2) + G31 * (phi1 - phi3)) ∧
      (G2 * (phi2 - phi0) = G23 * (phi2 - phi3) + G12 * (phi2 - phi1)) ∧
      (G3 * (phi3 - phi0) = G31 * (phi3 - phi1) + G23 * (phi3 - phi2)) ∧
      ((G1 * sq (phi1 - phi0) + G2 * sq (phi2 - phi0)) + G3 * sq (phi3 - phi0) =
        (G12 * sq (phi1 - phi2) + G23 * sq (phi2 - phi3)) + G31 * sq (phi3 - phi1))) := by
  let G_sum := (G1 + G2) + G3
  let G12 := (G1 * G2) / G_sum
  let G23 := (G2 * G3) / G_sum
  let G31 := (G3 * G1) / G_sum
  have hG_sum_pos : (0 : F) < G_sum := add_pos (add_pos hG1 hG2) hG3
  have hG_sum_ne : G_sum ≠ 0 := ne_of_gt hG_sum_pos
  have hG12_pos : (0 : F) < G12 := div_pos (OrderedField.mul_pos hG1 hG2) hG_sum_pos
  have hG23_pos : (0 : F) < G23 := div_pos (OrderedField.mul_pos hG2 hG3) hG_sum_pos
  have hG31_pos : (0 : F) < G31 := div_pos (OrderedField.mul_pos hG3 hG1) hG_sum_pos
  have h_kcl_iff :
      ((G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) = 0) ↔
        phi0 = ((G1 * phi1 + G2 * phi2) + G3 * phi3) / G_sum := by
    constructor
    · intro h
      rw [m40_wye_kcl_expand G1 G2 G3 phi0 phi1 phi2 phi3] at h
      exact (eq_div_iff_mul_eq hG_sum_ne).mpr (sub_eq_zero_iff.mp h).symm
    · intro h
      rw [m40_wye_kcl_expand G1 G2 G3 phi0 phi1 phi2 phi3]
      exact sub_eq_zero_iff.mpr ((eq_div_iff_mul_eq hG_sum_ne).mp h).symm
  refine ⟨⟨hG_sum_pos, hG12_pos, hG23_pos, hG31_pos⟩, h_kcl_iff, ?_⟩
  intro h_kcl
  have h_phi0_mul : G_sum * phi0 = (G1 * phi1 + G2 * phi2) + G3 * phi3 :=
    (eq_div_iff_mul_eq hG_sum_ne).mp (h_kcl_iff.mp h_kcl)
  have h_i1 : G1 * (phi1 - phi0) = G12 * (phi1 - phi2) + G31 * (phi1 - phi3) :=
    m40_wye_port1_current hG_sum_ne h_phi0_mul
  have h_i2 : G2 * (phi2 - phi0) = G23 * (phi2 - phi3) + G12 * (phi2 - phi1) := by
    have hG_cyc : (G2 + G3) + G1 = G_sum := m40_three_sum_cycle1 G1 G2 G3
    have h_num_cyc : (G2 * phi2 + G3 * phi3) + G1 * phi1 = (G1 * phi1 + G2 * phi2) + G3 * phi3 :=
      m40_three_sum_cycle1 (G1 * phi1) (G2 * phi2) (G3 * phi3)
    have hG_ne2 : (G2 + G3) + G1 ≠ 0 := by
      rw [hG_cyc]
      exact hG_sum_ne
    have h_mul2 : ((G2 + G3) + G1) * phi0 = (G2 * phi2 + G3 * phi3) + G1 * phi1 := by
      rw [hG_cyc, h_num_cyc]
      exact h_phi0_mul
    have h_raw := m40_wye_port1_current hG_ne2 h_mul2
    rw [hG_cyc] at h_raw
    exact h_raw
  have h_i3 : G3 * (phi3 - phi0) = G31 * (phi3 - phi1) + G23 * (phi3 - phi2) := by
    have hG_cyc : (G3 + G1) + G2 = G_sum := m40_three_sum_cycle2 G1 G2 G3
    have h_num_cyc : (G3 * phi3 + G1 * phi1) + G2 * phi2 = (G1 * phi1 + G2 * phi2) + G3 * phi3 :=
      m40_three_sum_cycle2 (G1 * phi1) (G2 * phi2) (G3 * phi3)
    have hG_ne3 : (G3 + G1) + G2 ≠ 0 := by
      rw [hG_cyc]
      exact hG_sum_ne
    have h_mul3 : ((G3 + G1) + G2) * phi0 = (G3 * phi3 + G1 * phi1) + G2 * phi2 := by
      rw [hG_cyc, h_num_cyc]
      exact h_phi0_mul
    have h_raw := m40_wye_port1_current hG_ne3 h_mul3
    rw [hG_cyc] at h_raw
    exact h_raw
  have h_diss :
      (G1 * sq (phi1 - phi0) + G2 * sq (phi2 - phi0)) + G3 * sq (phi3 - phi0) =
        (G12 * sq (phi1 - phi2) + G23 * sq (phi2 - phi3)) + G31 * sq (phi3 - phi1) := by
    have h_star_port :
        (G1 * sq (phi1 - phi0) + G2 * sq (phi2 - phi0)) + G3 * sq (phi3 - phi0) =
          ((G1 * (phi1 - phi0)) * phi1 + (G2 * (phi2 - phi0)) * phi2) +
          (G3 * (phi3 - phi0)) * phi3 := by
      unfold sq
      calc (G1 * ((phi1 - phi0) * (phi1 - phi0)) + G2 * ((phi2 - phi0) * (phi2 - phi0))) +
             G3 * ((phi3 - phi0) * (phi3 - phi0))
        _ = ((G1 * (phi1 - phi0)) * (phi1 - phi0) + (G2 * (phi2 - phi0)) * (phi2 - phi0)) +
            (G3 * (phi3 - phi0)) * (phi3 - phi0) := by
            rw [← mul_assoc G1 (phi1 - phi0) (phi1 - phi0),
                ← mul_assoc G2 (phi2 - phi0) (phi2 - phi0),
                ← mul_assoc G3 (phi3 - phi0) (phi3 - phi0)]
        _ = ((G1 * (phi1 - phi0)) * phi1 + (G2 * (phi2 - phi0)) * phi2) +
            (G3 * (phi3 - phi0)) * phi3 -
            ((G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0)) * phi0 :=
            m40_wye_kcl_expand (G1 * (phi1 - phi0)) (G2 * (phi2 - phi0)) (G3 * (phi3 - phi0))
              phi0 phi1 phi2 phi3
        _ = ((G1 * (phi1 - phi0)) * phi1 + (G2 * (phi2 - phi0)) * phi2) +
            (G3 * (phi3 - phi0)) * phi3 := by
            rw [h_kcl, zero_mul, sub_zero]
    rw [h_star_port, h_i1, h_i2, h_i3]
    calc ((G12 * (phi1 - phi2) + G31 * (phi1 - phi3)) * phi1 +
          (G23 * (phi2 - phi3) + G12 * (phi2 - phi1)) * phi2) +
         (G31 * (phi3 - phi1) + G23 * (phi3 - phi2)) * phi3
      _ = (((G12 * (phi1 - phi2)) * phi1 + (G31 * (phi1 - phi3)) * phi1) +
           ((G12 * (phi2 - phi1)) * phi2 + (G23 * (phi2 - phi3)) * phi2)) +
          ((G23 * (phi3 - phi2)) * phi3 + (G31 * (phi3 - phi1)) * phi3) := by
          rw [add_mul (G12 * (phi1 - phi2)) (G31 * (phi1 - phi3)) phi1,
              add_mul (G23 * (phi2 - phi3)) (G12 * (phi2 - phi1)) phi2,
              add_comm ((G23 * (phi2 - phi3)) * phi2) ((G12 * (phi2 - phi1)) * phi2),
              add_mul (G31 * (phi3 - phi1)) (G23 * (phi3 - phi2)) phi3,
              add_comm ((G31 * (phi3 - phi1)) * phi3) ((G23 * (phi3 - phi2)) * phi3)]
      _ = (((G12 * (phi1 - phi2)) * phi1 + (G12 * (phi2 - phi1)) * phi2) +
           ((G31 * (phi1 - phi3)) * phi1 + (G23 * (phi2 - phi3)) * phi2)) +
          ((G23 * (phi3 - phi2)) * phi3 + (G31 * (phi3 - phi1)) * phi3) := by
          rw [add_add_add_comm ((G12 * (phi1 - phi2)) * phi1) ((G31 * (phi1 - phi3)) * phi1)
                ((G12 * (phi2 - phi1)) * phi2) ((G23 * (phi2 - phi3)) * phi2)]
      _ = (G12 * sq (phi1 - phi2) +
           ((G23 * (phi2 - phi3)) * phi2 + (G31 * (phi1 - phi3)) * phi1)) +
          ((G23 * (phi3 - phi2)) * phi3 + (G31 * (phi3 - phi1)) * phi3) := by
          rw [m40_delta_branch_pair G12 phi1 phi2,
              add_comm ((G31 * (phi1 - phi3)) * phi1) ((G23 * (phi2 - phi3)) * phi2)]
      _ = G12 * sq (phi1 - phi2) +
          (((G23 * (phi2 - phi3)) * phi2 + (G23 * (phi3 - phi2)) * phi3) +
           ((G31 * (phi1 - phi3)) * phi1 + (G31 * (phi3 - phi1)) * phi3)) := by
          rw [add_assoc (G12 * sq (phi1 - phi2))
                ((G23 * (phi2 - phi3)) * phi2 + (G31 * (phi1 - phi3)) * phi1)
                ((G23 * (phi3 - phi2)) * phi3 + (G31 * (phi3 - phi1)) * phi3),
              add_add_add_comm ((G23 * (phi2 - phi3)) * phi2) ((G31 * (phi1 - phi3)) * phi1)
                ((G23 * (phi3 - phi2)) * phi3) ((G31 * (phi3 - phi1)) * phi3)]
      _ = (G12 * sq (phi1 - phi2) + G23 * sq (phi2 - phi3)) + G31 * sq (phi3 - phi1) := by
          rw [m40_delta_branch_pair G23 phi2 phi3,
              add_comm ((G31 * (phi1 - phi3)) * phi1) ((G31 * (phi3 - phi1)) * phi3),
              m40_delta_branch_pair G31 phi3 phi1,
              ← add_assoc (G12 * sq (phi1 - phi2)) (G23 * sq (phi2 - phi3)) (G31 * sq (phi3 - phi1))]
  exact ⟨h_i1, h_i2, h_i3, h_diss⟩

/-- **Theorem 40.2 (`emergent_delta_to_wye_resistance_synthesis`)**:
    Inverse Delta-to-Wye (`Δ → Y`) Resistance Synthesis, Bijective Round-Trip Inversion, &
    Two-Terminal Gromov Effective-Resistance Realization:
    Given positive `Δ`-mesh resistances `0 < R12, 0 < R23, 0 < R31` (`R_loop := R12 + R23 + R31 > 0`),
    define the synthesized Wye star resistances
    `R1 := (R12 * R31) / R_loop`, `R2 := (R23 * R12) / R_loop`, `R3 := (R31 * R23) / R_loop`:
    1. `0 < R1 ∧ 0 < R2 ∧ 0 < R3`;
    2. **Exact `Δ → Y → Δ` Conductance Recovery**: setting `G1 := inv R1, G2 := inv R2, G3 := inv R3`,
       `(G1 * G2) / (G1 + G2 + G3) = inv R12`, `(G2 * G3) / (G1 + G2 + G3) = inv R23`, and
       `(G3 * G1) / (G1 + G2 + G3) = inv R31`;
    3. **Exact Dual `Y → Δ` Resistance Recovery**:
       `((R1 * R2 + R2 * R3) + R3 * R1) / R3 = R12`,
       `((R1 * R2 + R2 * R3) + R3 * R1) / R1 = R23`,
       `((R1 * R2 + R2 * R3) + R3 * R1) / R2 = R31`;
    4. **Open-Port Driving-Point Effective-Resistance Equivalence & Gromov Triangle Excess**:
       `R1 + R2 = (R12 * (R23 + R31)) / R_loop`, `R2 + R3 = (R23 * (R31 + R12)) / R_loop`,
       `R3 + R1 = (R31 * (R12 + R23)) / R_loop`, and `((R1 + R2) + (R2 + R3)) - (R3 + R1) = 2 * R2 > 0`. -/
theorem emergent_delta_to_wye_resistance_synthesis
    {R12 R23 R31 : F}
    (hR12 : (0 : F) < R12) (hR23 : (0 : F) < R23) (hR31 : (0 : F) < R31) :
    let R_loop := (R12 + R23) + R31
    let R1 := (R12 * R31) / R_loop
    let R2 := (R23 * R12) / R_loop
    let R3 := (R31 * R23) / R_loop
    let G1 := inv R1
    let G2 := inv R2
    let G3 := inv R3
    let R_prod_sum := (R1 * R2 + R2 * R3) + R3 * R1
    ((0 : F) < R1 ∧ (0 : F) < R2 ∧ (0 : F) < R3) ∧
    (((G1 * G2) / ((G1 + G2) + G3) = inv R12) ∧
     ((G2 * G3) / ((G1 + G2) + G3) = inv R23) ∧
     ((G3 * G1) / ((G1 + G2) + G3) = inv R31)) ∧
    ((R_prod_sum / R3 = R12) ∧ (R_prod_sum / R1 = R23) ∧ (R_prod_sum / R2 = R31)) ∧
    ((R1 + R2 = (R12 * (R23 + R31)) / R_loop) ∧
     (R2 + R3 = (R23 * (R31 + R12)) / R_loop) ∧
     (R3 + R1 = (R31 * (R12 + R23)) / R_loop) ∧
     (((R1 + R2) + (R2 + R3)) - (R3 + R1) = (2 : F) * R2)) := by
  let R_loop := (R12 + R23) + R31
  let R1 := (R12 * R31) / R_loop
  let R2 := (R23 * R12) / R_loop
  let R3 := (R31 * R23) / R_loop
  let G1 := inv R1
  let G2 := inv R2
  let G3 := inv R3
  let P := (R12 * R23) * R31
  have hR_loop_pos : (0 : F) < R_loop := add_pos (add_pos hR12 hR23) hR31
  have hR_loop_ne : R_loop ≠ 0 := ne_of_gt hR_loop_pos
  have hR12_ne : R12 ≠ 0 := ne_of_gt hR12
  have hR23_ne : R23 ≠ 0 := ne_of_gt hR23
  have hR31_ne : R31 ≠ 0 := ne_of_gt hR31
  have hP_pos : (0 : F) < P := OrderedField.mul_pos (OrderedField.mul_pos hR12 hR23) hR31
  have hP_ne : P ≠ 0 := ne_of_gt hP_pos
  have hR1_pos : (0 : F) < R1 := div_pos (OrderedField.mul_pos hR12 hR31) hR_loop_pos
  have hR2_pos : (0 : F) < R2 := div_pos (OrderedField.mul_pos hR23 hR12) hR_loop_pos
  have hR3_pos : (0 : F) < R3 := div_pos (OrderedField.mul_pos hR31 hR23) hR_loop_pos
  have hR1_ne : R1 ≠ 0 := ne_of_gt hR1_pos
  have hR2_ne : R2 ≠ 0 := ne_of_gt hR2_pos
  have hR3_ne : R3 ≠ 0 := ne_of_gt hR3_pos
  have hG_sum_pos : (0 : F) < (G1 + G2) + G3 :=
    add_pos (add_pos (inv_pos hR1_pos) (inv_pos hR2_pos)) (inv_pos hR3_pos)
  have hG_sum_ne : (G1 + G2) + G3 ≠ 0 := ne_of_gt hG_sum_pos
  have hR1_mul : R1 * R_loop = R12 * R31 := div_mul_cancel (R12 * R31) hR_loop_ne
  have hR2_mul : R2 * R_loop = R23 * R12 := div_mul_cancel (R23 * R12) hR_loop_ne
  have hR3_mul : R3 * R_loop = R31 * R23 := div_mul_cancel (R31 * R23) hR_loop_ne
  have hP_alt : (R31 * R23) * R12 = P := by
    show (R31 * R23) * R12 = (R12 * R23) * R31
    rw [mul_comm (R31 * R23) R12, mul_comm R31 R23, ← mul_assoc R12 R23 R31]
  have hG1_P : G1 * P = R_loop * R23 := by
    apply m40_eq_of_mul_left_cancel hR1_ne
    calc R1 * (G1 * P)
      _ = (R1 * G1) * P := (mul_assoc R1 G1 P).symm
      _ = P := by rw [mul_inv_cancel hR1_ne, one_mul]
      _ = (R12 * R31) * R23 := by
          show (R12 * R23) * R31 = (R12 * R31) * R23
          rw [mul_assoc R12 R23 R31, mul_comm R23 R31, ← mul_assoc R12 R31 R23]
      _ = (R1 * R_loop) * R23 := by rw [← hR1_mul]
      _ = R1 * (R_loop * R23) := mul_assoc R1 R_loop R23
  have hG2_P : G2 * P = R_loop * R31 := by
    apply m40_eq_of_mul_left_cancel hR2_ne
    calc R2 * (G2 * P)
      _ = (R2 * G2) * P := (mul_assoc R2 G2 P).symm
      _ = P := by rw [mul_inv_cancel hR2_ne, one_mul]
      _ = (R23 * R12) * R31 := by
          show (R12 * R23) * R31 = (R23 * R12) * R31
          rw [mul_comm R12 R23]
      _ = (R2 * R_loop) * R31 := by rw [← hR2_mul]
      _ = R2 * (R_loop * R31) := mul_assoc R2 R_loop R31
  have hG3_P : G3 * P = R_loop * R12 := by
    apply m40_eq_of_mul_left_cancel hR3_ne
    calc R3 * (G3 * P)
      _ = (R3 * G3) * P := (mul_assoc R3 G3 P).symm
      _ = P := by rw [mul_inv_cancel hR3_ne, one_mul]
      _ = (R31 * R23) * R12 := hP_alt.symm
      _ = (R3 * R_loop) * R12 := by rw [← hR3_mul]
      _ = R3 * (R_loop * R12) := mul_assoc R3 R_loop R12
  have hGsum_P : ((G1 + G2) + G3) * P = R_loop * R_loop := by
    calc ((G1 + G2) + G3) * P
      _ = (G1 * P + G2 * P) + G3 * P := by rw [add_mul (G1 + G2) G3 P, add_mul G1 G2 P]
      _ = (R_loop * R23 + R_loop * R31) + R_loop * R12 := by rw [hG1_P, hG2_P, hG3_P]
      _ = R_loop * ((R23 + R31) + R12) := by rw [← mul_add R_loop R23 R31, ← mul_add R_loop (R23 + R31) R12]
      _ = R_loop * R_loop := by rw [m40_three_sum_cycle1 R12 R23 R31]
  have h_rec12 : (G1 * G2) / ((G1 + G2) + G3) = inv R12 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hG_sum_ne).mpr
    apply eq_of_mul_right_cancel hP_ne
    apply eq_of_mul_right_cancel hP_ne
    have h_inv12_P : inv R12 * P = R23 * R31 := by
      show inv R12 * ((R12 * R23) * R31) = R23 * R31
      rw [mul_assoc R12 R23 R31, ← mul_assoc (inv R12) R12 (R23 * R31),
          inv_mul_cancel hR12_ne, one_mul]
    calc ((((G1 + G2) + G3) * inv R12) * P) * P
      _ = (((G1 + G2) + G3) * P) * (inv R12 * P) := by
          rw [mul_assoc (((G1 + G2) + G3) * inv R12) P P,
              mul_mul_mul_comm ((G1 + G2) + G3) (inv R12) P P]
      _ = (R_loop * R_loop) * (R23 * R31) := by rw [hGsum_P, h_inv12_P]
      _ = (R_loop * R23) * (R_loop * R31) := mul_mul_mul_comm R_loop R_loop R23 R31
      _ = (G1 * P) * (G2 * P) := by rw [← hG1_P, ← hG2_P]
      _ = ((G1 * G2) * P) * P := by
          rw [mul_mul_mul_comm G1 P G2 P, ← mul_assoc (G1 * G2) P P]
  have h_rec23 : (G2 * G3) / ((G1 + G2) + G3) = inv R23 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hG_sum_ne).mpr
    apply eq_of_mul_right_cancel hP_ne
    apply eq_of_mul_right_cancel hP_ne
    have h_inv23_P : inv R23 * P = R31 * R12 := by
      show inv R23 * ((R12 * R23) * R31) = R31 * R12
      rw [mul_comm R12 R23, mul_assoc R23 R12 R31,
          ← mul_assoc (inv R23) R23 (R12 * R31), inv_mul_cancel hR23_ne, one_mul,
          mul_comm R12 R31]
    calc ((((G1 + G2) + G3) * inv R23) * P) * P
      _ = (((G1 + G2) + G3) * P) * (inv R23 * P) := by
          rw [mul_assoc (((G1 + G2) + G3) * inv R23) P P,
              mul_mul_mul_comm ((G1 + G2) + G3) (inv R23) P P]
      _ = (R_loop * R_loop) * (R31 * R12) := by rw [hGsum_P, h_inv23_P]
      _ = (R_loop * R31) * (R_loop * R12) := mul_mul_mul_comm R_loop R_loop R31 R12
      _ = (G2 * P) * (G3 * P) := by rw [← hG2_P, ← hG3_P]
      _ = ((G2 * G3) * P) * P := by
          rw [mul_mul_mul_comm G2 P G3 P, ← mul_assoc (G2 * G3) P P]
  have h_rec31 : (G3 * G1) / ((G1 + G2) + G3) = inv R31 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hG_sum_ne).mpr
    apply eq_of_mul_right_cancel hP_ne
    apply eq_of_mul_right_cancel hP_ne
    have h_inv31_P : inv R31 * P = R12 * R23 := by
      show inv R31 * ((R12 * R23) * R31) = R12 * R23
      rw [mul_comm (R12 * R23) R31, ← mul_assoc (inv R31) R31 (R12 * R23),
          inv_mul_cancel hR31_ne, one_mul]
    calc ((((G1 + G2) + G3) * inv R31) * P) * P
      _ = (((G1 + G2) + G3) * P) * (inv R31 * P) := by
          rw [mul_assoc (((G1 + G2) + G3) * inv R31) P P,
              mul_mul_mul_comm ((G1 + G2) + G3) (inv R31) P P]
      _ = (R_loop * R_loop) * (R12 * R23) := by rw [hGsum_P, h_inv31_P]
      _ = (R_loop * R12) * (R_loop * R23) := mul_mul_mul_comm R_loop R_loop R12 R23
      _ = (G3 * P) * (G1 * P) := by rw [← hG3_P, ← hG1_P]
      _ = ((G3 * G1) * P) * P := by
          rw [mul_mul_mul_comm G3 P G1 P, ← mul_assoc (G3 * G1) P P]
  have h_prod_sum_loop :
      (((R1 * R2 + R2 * R3) + R3 * R1) * R_loop) * R_loop = P * R_loop := by
    have ht12 : (R1 * R2) * (R_loop * R_loop) = P * R12 := by
      calc (R1 * R2) * (R_loop * R_loop)
        _ = (R1 * R_loop) * (R2 * R_loop) := mul_mul_mul_comm R1 R2 R_loop R_loop
        _ = (R12 * R31) * (R23 * R12) := by rw [hR1_mul, hR2_mul]
        _ = R12 * (R31 * (R23 * R12)) := mul_assoc R12 R31 (R23 * R12)
        _ = R12 * ((R23 * R12) * R31) := by rw [mul_comm R31 (R23 * R12)]
        _ = R12 * P := by
            show R12 * ((R23 * R12) * R31) = R12 * ((R12 * R23) * R31)
            rw [mul_comm R23 R12]
        _ = P * R12 := mul_comm R12 P
    have ht23 : (R2 * R3) * (R_loop * R_loop) = P * R23 := by
      calc (R2 * R3) * (R_loop * R_loop)
        _ = (R2 * R_loop) * (R3 * R_loop) := mul_mul_mul_comm R2 R3 R_loop R_loop
        _ = (R23 * R12) * (R31 * R23) := by rw [hR2_mul, hR3_mul]
        _ = (R12 * R23) * (R31 * R23) := by rw [mul_comm R23 R12]
        _ = P * R23 := (mul_assoc (R12 * R23) R31 R23).symm
    have ht31 : (R3 * R1) * (R_loop * R_loop) = P * R31 := by
      calc (R3 * R1) * (R_loop * R_loop)
        _ = (R3 * R_loop) * (R1 * R_loop) := mul_mul_mul_comm R3 R1 R_loop R_loop
        _ = (R31 * R23) * (R12 * R31) := by rw [hR3_mul, hR1_mul]
        _ = ((R31 * R23) * R12) * R31 := (mul_assoc (R31 * R23) R12 R31).symm
        _ = P * R31 := by rw [hP_alt]
    calc (((R1 * R2 + R2 * R3) + R3 * R1) * R_loop) * R_loop
      _ = ((R1 * R2 + R2 * R3) + R3 * R1) * (R_loop * R_loop) := mul_assoc _ R_loop R_loop
      _ = ((R1 * R2) * (R_loop * R_loop) + (R2 * R3) * (R_loop * R_loop)) +
          (R3 * R1) * (R_loop * R_loop) := by
          rw [add_mul (R1 * R2 + R2 * R3) (R3 * R1) (R_loop * R_loop),
              add_mul (R1 * R2) (R2 * R3) (R_loop * R_loop)]
      _ = (P * R12 + P * R23) + P * R31 := by rw [ht12, ht23, ht31]
      _ = P * R_loop := by rw [← mul_add P R12 R23, ← mul_add P (R12 + R23) R31]
  have h_prod_sum : ((R1 * R2 + R2 * R3) + R3 * R1) * R_loop = P :=
    eq_of_mul_right_cancel hR_loop_ne h_prod_sum_loop
  have h_dual12 : ((R1 * R2 + R2 * R3) + R3 * R1) / R3 = R12 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hR3_ne).mpr
    apply eq_of_mul_right_cancel hR_loop_ne
    calc (R3 * R12) * R_loop
      _ = (R3 * R_loop) * R12 := by
          rw [mul_assoc R3 R12 R_loop, mul_comm R12 R_loop, ← mul_assoc R3 R_loop R12]
      _ = (R31 * R23) * R12 := by rw [hR3_mul]
      _ = P := hP_alt
      _ = ((R1 * R2 + R2 * R3) + R3 * R1) * R_loop := h_prod_sum.symm
  have h_dual23 : ((R1 * R2 + R2 * R3) + R3 * R1) / R1 = R23 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hR1_ne).mpr
    apply eq_of_mul_right_cancel hR_loop_ne
    calc (R1 * R23) * R_loop
      _ = (R1 * R_loop) * R23 := by
          rw [mul_assoc R1 R23 R_loop, mul_comm R23 R_loop, ← mul_assoc R1 R_loop R23]
      _ = (R12 * R31) * R23 := by rw [hR1_mul]
      _ = P := by
          show (R12 * R31) * R23 = (R12 * R23) * R31
          rw [mul_assoc R12 R31 R23, mul_comm R31 R23, ← mul_assoc R12 R23 R31]
      _ = ((R1 * R2 + R2 * R3) + R3 * R1) * R_loop := h_prod_sum.symm
  have h_dual31 : ((R1 * R2 + R2 * R3) + R3 * R1) / R2 = R31 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hR2_ne).mpr
    apply eq_of_mul_right_cancel hR_loop_ne
    calc (R2 * R31) * R_loop
      _ = (R2 * R_loop) * R31 := by
          rw [mul_assoc R2 R31 R_loop, mul_comm R31 R_loop, ← mul_assoc R2 R_loop R31]
      _ = (R23 * R12) * R31 := by rw [hR2_mul]
      _ = P := by
          show (R23 * R12) * R31 = (R12 * R23) * R31
          rw [mul_comm R23 R12]
      _ = ((R1 * R2 + R2 * R3) + R3 * R1) * R_loop := h_prod_sum.symm
  have h_reff12 : R1 + R2 = (R12 * (R23 + R31)) / R_loop := by
    calc (R12 * R31) / R_loop + (R23 * R12) / R_loop
      _ = (R12 * R31 + R23 * R12) / R_loop := (m40_add_div _ _ R_loop).symm
      _ = (R12 * (R23 + R31)) / R_loop := by
          rw [mul_comm R23 R12, add_comm (R12 * R31) (R12 * R23), ← mul_add R12 R23 R31]
  have h_reff23 : R2 + R3 = (R23 * (R31 + R12)) / R_loop := by
    calc (R23 * R12) / R_loop + (R31 * R23) / R_loop
      _ = (R23 * R12 + R31 * R23) / R_loop := (m40_add_div _ _ R_loop).symm
      _ = (R23 * (R31 + R12)) / R_loop := by
          rw [mul_comm R31 R23, add_comm (R23 * R12) (R23 * R31), ← mul_add R23 R31 R12]
  have h_reff31 : R3 + R1 = (R31 * (R12 + R23)) / R_loop := by
    calc (R31 * R23) / R_loop + (R12 * R31) / R_loop
      _ = (R31 * R23 + R12 * R31) / R_loop := (m40_add_div _ _ R_loop).symm
      _ = (R31 * (R12 + R23)) / R_loop := by
          rw [mul_comm R12 R31, add_comm (R31 * R23) (R31 * R12), ← mul_add R31 R12 R23]
  have h_gromov : ((R1 + R2) + (R2 + R3)) - (R3 + R1) = (2 : F) * R2 := by
    calc ((R1 + R2) + (R2 + R3)) - (R3 + R1)
      _ = ((R1 + R3) + (R2 + R2)) - (R1 + R3) := by
          rw [add_comm R2 R3, add_add_add_comm R1 R2 R3 R2, add_comm R3 R1]
      _ = R2 + R2 := by
          rw [add_comm (R1 + R3) (R2 + R2), add_sub_cancel]
      _ = (2 : F) * R2 := (m40_two_mul R2).symm
  exact ⟨⟨hR1_pos, hR2_pos, hR3_pos⟩,
         ⟨h_rec12, h_rec23, h_rec31⟩,
         ⟨h_dual12, h_dual23, h_dual31⟩,
         ⟨h_reff12, h_reff23, h_reff31, h_gromov⟩⟩

/-! ### 40.3 General `N`-Terminal Kron Star-Mesh Schur Complement Elimination & Cauchy-Lagrange Identity -/

theorem m40_n_star_kcl_expand (N : Nat) (g phi : Fin N → F) (phi0 : F) :
    finSum N (fun k => g k * (phi k - phi0)) =
      finSum N (fun k => g k * phi k) - (finSum N g) * phi0 := by
  calc finSum N (fun k => g k * (phi k - phi0))
    _ = finSum N (fun k => g k * phi k - g k * phi0) :=
        finSum_congr (fun k => mul_sub (g k) (phi k) phi0)
    _ = finSum N (fun k => g k * phi k) - finSum N (fun k => g k * phi0) :=
        finSum_sub N _ _
    _ = finSum N (fun k => g k * phi k) - (finSum N g) * phi0 := by
        rw [← m40_finSum_mul N g phi0]

/-- **Theorem 40.3 (`emergent_n_port_kron_star_mesh_invariance`)**:
    General `N`-Terminal Kron Star-Mesh Schur Complement Elimination & Cauchy-Lagrange Dissipation Identity:
    For any degree-`N` interior star node `phi0` connected to `N` terminals `phi : Fin N → F` via
    conductances `g : Fin N → F` with `G_sum := finSum N g ≠ 0`:
    1. Interior KCL `finSum N (fun k => g k * (phi k - phi0)) = 0` holds **if and only if**
       `phi0 = finSum N (fun k => g k * phi k) / G_sum`;
    2. **Exact `N`-Port Terminal Current Equivalence**:
       `∀ i : Fin N, g i * (phi i - phi0) = finSum N (fun j => ((g i * g j) / G_sum) * (phi i - phi j))`;
    3. **General `N`-Port Kron Dissipation Invariance (Cauchy-Lagrange Identity)**:
       `finSum N (fun k => g k * sq (phi k - phi0)) =
          (finSum N (fun i => finSum N (fun j => ((g i * g j) / G_sum) * sq (phi i - phi j)))) / 2`. -/
theorem emergent_n_port_kron_star_mesh_invariance
    (N : Nat) (g phi : Fin N → F) (phi0 : F)
    (hG_sum : finSum N g ≠ 0) :
    let G_sum := finSum N g
    ((finSum N (fun k => g k * (phi k - phi0)) = 0) ↔
      phi0 = finSum N (fun k => g k * phi k) / G_sum) ∧
    (finSum N (fun k => g k * (phi k - phi0)) = 0 →
      (∀ i : Fin N,
        g i * (phi i - phi0) =
          finSum N (fun j => ((g i * g j) / G_sum) * (phi i - phi j))) ∧
      (finSum N (fun k => g k * sq (phi k - phi0)) =
        (finSum N (fun i => finSum N (fun j =>
          ((g i * g j) / G_sum) * sq (phi i - phi j)))) / 2)) := by
  let G_sum := finSum N g
  have h_kcl_iff :
      (finSum N (fun k => g k * (phi k - phi0)) = 0) ↔
        phi0 = finSum N (fun k => g k * phi k) / G_sum := by
    constructor
    · intro h
      rw [m40_n_star_kcl_expand N g phi phi0] at h
      exact (eq_div_iff_mul_eq hG_sum).mpr (sub_eq_zero_iff.mp h).symm
    · intro h
      rw [m40_n_star_kcl_expand N g phi phi0]
      exact sub_eq_zero_iff.mpr ((eq_div_iff_mul_eq hG_sum).mp h).symm
  refine ⟨h_kcl_iff, ?_⟩
  intro h_kcl
  have h_phi0_mul : G_sum * phi0 = finSum N (fun k => g k * phi k) :=
    (eq_div_iff_mul_eq hG_sum).mp (h_kcl_iff.mp h_kcl)
  have h_curr :
      ∀ i : Fin N,
        g i * (phi i - phi0) =
          finSum N (fun j => ((g i * g j) / G_sum) * (phi i - phi j)) := by
    intro i
    apply eq_of_mul_right_cancel hG_sum
    have h_lhs :
        (g i * (phi i - phi0)) * G_sum =
          finSum N (fun j => (g i * g j) * (phi i - phi j)) := by
      calc (g i * (phi i - phi0)) * G_sum
        _ = g i * ((phi i - phi0) * G_sum) := mul_assoc (g i) (phi i - phi0) G_sum
        _ = g i * (phi i * G_sum - phi0 * G_sum) := by rw [sub_mul]
        _ = g i * (finSum N (fun j => g j * phi i) - finSum N (fun j => g j * phi j)) := by
            have h_p_g : phi i * G_sum = finSum N (fun j => g j * phi i) := by
              rw [mul_comm (phi i) G_sum]
              exact m40_finSum_mul N g (phi i)
            rw [h_p_g, mul_comm phi0 G_sum, h_phi0_mul]
        _ = g i * finSum N (fun j => g j * (phi i - phi j)) := by
            rw [← finSum_sub N (fun j => g j * phi i) (fun j => g j * phi j)]
            have h_c :
                finSum N (fun j => g j * phi i - g j * phi j) =
                  finSum N (fun j => g j * (phi i - phi j)) :=
              finSum_congr (fun j => (mul_sub (g j) (phi i) (phi j)).symm)
            rw [h_c]
        _ = finSum N (fun j => (g i * g j) * (phi i - phi j)) := by
            rw [mul_finSum N (g i)]
            exact finSum_congr (fun j => (mul_assoc (g i) (g j) (phi i - phi j)).symm)
    have h_rhs :
        (finSum N (fun j => ((g i * g j) / G_sum) * (phi i - phi j))) * G_sum =
          finSum N (fun j => (g i * g j) * (phi i - phi j)) := by
      rw [m40_finSum_mul N _ G_sum]
      apply finSum_congr
      intro j
      calc (((g i * g j) / G_sum) * (phi i - phi j)) * G_sum
        _ = (((g i * g j) / G_sum) * G_sum) * (phi i - phi j) := by
            rw [mul_assoc ((g i * g j) / G_sum) (phi i - phi j) G_sum,
                mul_comm (phi i - phi j) G_sum,
                ← mul_assoc ((g i * g j) / G_sum) G_sum (phi i - phi j)]
        _ = (g i * g j) * (phi i - phi j) := by
            rw [div_mul_cancel (g i * g j) hG_sum]
    exact h_lhs.trans h_rhs.symm
  have h_diss :
      finSum N (fun k => g k * sq (phi k - phi0)) =
        (finSum N (fun i => finSum N (fun j =>
          ((g i * g j) / G_sum) * sq (phi i - phi j)))) / 2 := by
    have h_port_power :
        finSum N (fun k => g k * sq (phi k - phi0)) =
          finSum N (fun i =>
            finSum N (fun j => (((g i * g j) / G_sum) * (phi i - phi j)) * phi i)) := by
      calc finSum N (fun k => g k * sq (phi k - phi0))
        _ = finSum N (fun k => (g k * (phi k - phi0)) * phi k - (g k * (phi k - phi0)) * phi0) := by
            apply finSum_congr
            intro k
            unfold sq
            rw [← mul_assoc (g k) (phi k - phi0) (phi k - phi0), mul_sub]
        _ = finSum N (fun k => (g k * (phi k - phi0)) * phi k) -
            (finSum N (fun k => g k * (phi k - phi0))) * phi0 := by
            rw [finSum_sub N, ← m40_finSum_mul N (fun k => g k * (phi k - phi0)) phi0]
        _ = finSum N (fun i => (g i * (phi i - phi0)) * phi i) := by
            rw [h_kcl, zero_mul, sub_zero]
        _ = finSum N (fun i =>
              finSum N (fun j => (((g i * g j) / G_sum) * (phi i - phi j)) * phi i)) := by
            apply finSum_congr
            intro i
            rw [h_curr i, m40_finSum_mul N _ (phi i)]
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    rw [mul_comm (2 : F), m40_mul_two, h_port_power]
    calc finSum N (fun i =>
           finSum N (fun j => (((g i * g j) / G_sum) * (phi i - phi j)) * phi i)) +
         finSum N (fun j =>
           finSum N (fun i => (((g j * g i) / G_sum) * (phi j - phi i)) * phi j))
      _ = finSum N (fun i =>
            finSum N (fun j => (((g i * g j) / G_sum) * (phi i - phi j)) * phi i)) +
          finSum N (fun i =>
            finSum N (fun j => (((g j * g i) / G_sum) * (phi j - phi i)) * phi j)) := by
          rw [finSum_comm N N (fun j i => (((g j * g i) / G_sum) * (phi j - phi i)) * phi j)]
      _ = finSum N (fun i =>
            finSum N (fun j =>
              (((g i * g j) / G_sum) * (phi i - phi j)) * phi i +
              (((g j * g i) / G_sum) * (phi j - phi i)) * phi j)) := by
          rw [← finSum_add N]
          exact finSum_congr (fun i => (finSum_add N _ _).symm)
      _ = finSum N (fun i =>
            finSum N (fun j => ((g i * g j) / G_sum) * sq (phi i - phi j))) := by
          apply finSum_congr
          intro i
          apply finSum_congr
          intro j
          rw [mul_comm (g j) (g i)]
          exact m40_delta_branch_pair ((g i * g j) / G_sum) (phi i) (phi j)
  exact ⟨h_curr, h_diss⟩

/-- **Theorem 40.4 (`emergent_n_port_kron_variational_schur_minimum`)**:
    Variational Characterization of `N`-Port Kron Schur Complement Elimination & Port KCL Conservation:
    1. **Exact Star Pythagorean Decomposition**: for ANY trial interior star potential `psi : F`,
       `finSum N (fun k => g k * sq (phi k - psi)) - finSum N (fun k => g k * sq (phi k - phi0)) =
          (finSum N g) * sq (phi0 - psi)`;
    2. **Strict Variational Minimum**: when `0 < finSum N g`, the KCL star potential `phi0` uniquely
       minimizes `psi ↦ finSum N (fun k => g k * sq (phi k - psi))` over all `psi : F`;
    3. **Global KCL Neutrality of Kron-Reduced Mesh Currents**:
       `finSum N (fun i => finSum N (fun j => ((g i * g j) / finSum N g) * (phi i - phi j))) = 0`. -/
theorem emergent_n_port_kron_variational_schur_minimum
    (N : Nat) (g phi : Fin N → F) (phi0 psi : F)
    (h_kcl : finSum N (fun k => g k * (phi k - phi0)) = 0) :
    (finSum N (fun k => g k * sq (phi k - psi)) - finSum N (fun k => g k * sq (phi k - phi0)) =
      (finSum N g) * sq (phi0 - psi)) ∧
    ((0 : F) < finSum N g →
      (finSum N (fun k => g k * sq (phi k - phi0)) ≤ finSum N (fun k => g k * sq (phi k - psi))) ∧
      (psi ≠ phi0 →
        finSum N (fun k => g k * sq (phi k - phi0)) < finSum N (fun k => g k * sq (phi k - psi)))) ∧
    (finSum N g ≠ 0 →
      finSum N (fun i =>
        finSum N (fun j => ((g i * g j) / finSum N g) * (phi i - phi j))) = 0) := by
  have h_pyth :
      finSum N (fun k => g k * sq (phi k - psi)) - finSum N (fun k => g k * sq (phi k - phi0)) =
        (finSum N g) * sq (phi0 - psi) := by
    have h_step :
        ∀ k : Fin N, (phi k - psi) - (phi k - phi0) = phi0 - psi := by
      intro k
      calc (phi k - psi) - (phi k - phi0)
        _ = (phi k - phi k) - (psi - phi0) := m40_sub_sub_sub_comm (phi k) psi (phi k) phi0
        _ = 0 - (psi - phi0) := by rw [sub_self (phi k)]
        _ = phi0 - psi := by rw [sub_eq_add_neg, zero_add, neg_sub]
    calc finSum N (fun k => g k * sq (phi k - psi)) - finSum N (fun k => g k * sq (phi k - phi0))
      _ = finSum N (fun k => g k * sq (phi k - psi) - g k * sq (phi k - phi0)) :=
          (finSum_sub N _ _).symm
      _ = finSum N (fun k =>
            g k * sq (phi0 - psi) +
            ((g k * (phi k - phi0)) * (phi0 - psi) +
             (g k * (phi k - phi0)) * (phi0 - psi))) := by
          apply finSum_congr
          intro k
          rw [m40_weighted_sq_diff (g k) (phi k - phi0) (phi k - psi), h_step k]
      _ = finSum N (fun k => g k * sq (phi0 - psi)) +
          (finSum N (fun k => (g k * (phi k - phi0)) * (phi0 - psi)) +
           finSum N (fun k => (g k * (phi k - phi0)) * (phi0 - psi))) := by
          rw [finSum_add N, finSum_add N]
      _ = (finSum N g) * sq (phi0 - psi) := by
          rw [← m40_finSum_mul N g (sq (phi0 - psi)),
              ← m40_finSum_mul N (fun k => g k * (phi k - phi0)) (phi0 - psi),
              h_kcl, zero_mul, add_zero, add_zero]
  have h_min :
      (0 : F) < finSum N g →
        (finSum N (fun k => g k * sq (phi k - phi0)) ≤ finSum N (fun k => g k * sq (phi k - psi))) ∧
        (psi ≠ phi0 →
          finSum N (fun k => g k * sq (phi k - phi0)) < finSum N (fun k => g k * sq (phi k - psi))) := by
    intro hG_pos
    refine ⟨?_, ?_⟩
    · apply hyst_sub_nonneg_iff.mp
      rw [h_pyth]
      exact mul_nonneg (le_of_lt hG_pos) (sq_nonneg (phi0 - psi))
    · intro hne
      apply lt_of_sub_pos
      rw [h_pyth]
      have hdiff_ne : phi0 - psi ≠ 0 :=
        fun h0 => hne (sub_eq_zero_iff.mp h0).symm
      exact OrderedField.mul_pos hG_pos (sq_pos_of_ne_zero hdiff_ne)
  have h_neutral :
      finSum N g ≠ 0 →
        finSum N (fun i =>
          finSum N (fun j => ((g i * g j) / finSum N g) * (phi i - phi j))) = 0 := by
    intro hG_ne
    have h_curr := (emergent_n_port_kron_star_mesh_invariance N g phi phi0 hG_ne).2 h_kcl
    calc finSum N (fun i =>
           finSum N (fun j => ((g i * g j) / finSum N g) * (phi i - phi j)))
      _ = finSum N (fun i => g i * (phi i - phi0)) :=
          finSum_congr (fun i => (h_curr.1 i).symm)
      _ = 0 := h_kcl
  exact ⟨h_pyth, h_min, h_neutral⟩

/-! ### 40.4 1-Lipschitz Truncation, Effective-Resistance Metric Axioms, & Triangle Inequality -/

/-- Abstract order-clamping relation `fz = max(m, z)` over `OrderedField F`
    (usable both with explicit `maxF` under `[DecidableRel]` and `[DecidableRel]`-free over `Fin V`). -/
def m40_IsClamped (m z fz : F) : Prop :=
  (m ≤ z ∧ fz = z) ∨ (z < m ∧ fz = m)

theorem m40_maxF_is_clamped [DecidableRel (fun a b : F => a < b)] (m z : F) :
    m40_IsClamped m z (maxF m z) := by
  unfold m40_IsClamped maxF
  by_cases h : m < z
  · rw [if_pos h]
    exact Or.inl ⟨le_of_lt h, rfl⟩
  · rw [if_neg h]
    cases (le_iff_lt_or_eq z m).mp (hyst_not_lt_iff_le.mp h) with
    | inl hlt => exact Or.inr ⟨hlt, rfl⟩
    | inr heq =>
      rw [heq]
      exact Or.inl ⟨le_refl m, rfl⟩

theorem m40_clamped_at_self {m fm : F} (h : m40_IsClamped m m fm) : fm = m := by
  cases h with
  | inl hl => exact hl.2
  | inr hr => exact hr.2

theorem m40_clamped_of_le {m z fz : F} (h : m40_IsClamped m z fz) (hle : m ≤ z) : fz = z := by
  cases h with
  | inl hl => exact hl.2
  | inr hr => exact False.elim ((hyst_not_lt_iff_le.mpr hle) hr.1)

theorem m40_le_of_clamped_eq {m z fz : F} (h : m40_IsClamped m z fz) (heq : fz = z) : m ≤ z := by
  cases h with
  | inl hl => exact hl.1
  | inr hr =>
    have hzm : z = m := heq.symm.trans hr.2
    have hlt : z < m := hr.1
    rw [hzm] at hlt
    exact False.elim (OrderedField.lt_irrefl m hlt)

/-- Pointwise co-monotonicity of `(z ↦ max(m, z))` and `(z ↦ z - max(m, z))`:
    `0 ≤ (fx - fy) * ((x - y) - (fx - fy))` for all `x, y, m : F`. -/
theorem m40_clamped_comonotone_prod_nonneg {m x y fx fy : F}
    (hx : m40_IsClamped m x fx) (hy : m40_IsClamped m y fy) :
    (0 : F) ≤ (fx - fy) * ((x - y) - (fx - fy)) := by
  cases hx with
  | inl hx_ge =>
    cases hy with
    | inl hy_ge =>
      rw [hx_ge.2, hy_ge.2, sub_self, mul_zero]
      exact le_refl 0
    | inr hy_lt =>
      rw [hx_ge.2, hy_lt.2]
      have h_id : (x - y) - (x - m) = m - y := by
        calc (x - y) - (x - m)
          _ = (x - x) - (y - m) := m40_sub_sub_sub_comm x y x m
          _ = 0 - (y - m) := by rw [sub_self x]
          _ = m - y := by rw [sub_eq_add_neg, zero_add, neg_sub]
      rw [h_id]
      exact mul_nonneg (hyst_sub_nonneg_iff.mpr hx_ge.1) (le_of_lt (sub_pos_of_lt hy_lt.1))
  | inr hx_lt =>
    cases hy with
    | inl hy_ge =>
      rw [hx_lt.2, hy_ge.2]
      have h_id : (x - y) - (m - y) = x - m := by
        calc (x - y) - (m - y)
          _ = (x - m) - (y - y) := m40_sub_sub_sub_comm x y m y
          _ = x - m := by rw [sub_self y, sub_zero]
      rw [h_id]
      have h_neg : (m - y) * (x - m) = (y - m) * (m - x) := by
        rw [← neg_sub y m, ← neg_sub m x, neg_mul_neg]
      rw [h_neg]
      exact mul_nonneg (hyst_sub_nonneg_iff.mpr hy_ge.1) (le_of_lt (sub_pos_of_lt hx_lt.1))
    | inr hy_lt =>
      rw [hx_lt.2, hy_lt.2, sub_self, zero_mul]
      exact le_refl 0

theorem m40_clamped_sq_diff_decomp {m x y fx fy : F}
    (hx : m40_IsClamped m x fx) (hy : m40_IsClamped m y fy) :
    (sq (x - y) - sq (fx - fy) =
      sq ((x - y) - (fx - fy)) +
      ((fx - fy) * ((x - y) - (fx - fy)) + (fx - fy) * ((x - y) - (fx - fy)))) ∧
    (sq ((x - y) - (fx - fy)) ≤ (x - y) * ((x - y) - (fx - fy))) ∧
    (sq (fx - fy) ≤ sq (x - y)) := by
  let df := fx - fy
  let dh := (x - y) - (fx - fy)
  have h_exp : sq (x - y) - sq df = sq dh + (df * dh + df * dh) :=
    m40_sq_diff_expand df (x - y)
  have h_prod : (0 : F) ≤ df * dh := m40_clamped_comonotone_prod_nonneg hx hy
  have h_dh_bound : sq dh ≤ (x - y) * dh := by
    apply hyst_sub_nonneg_iff.mp
    have h_split : (x - y) * dh - sq dh = df * dh := by
      unfold sq
      calc (x - y) * dh - dh * dh
        _ = ((x - y) - dh) * dh := (sub_mul (x - y) dh dh).symm
        _ = df * dh := by
            have h_sub : (x - y) - ((x - y) - df) = df := by
              calc (x - y) - ((x - y) - df)
                _ = ((x - y) - (x - y)) - (0 - df) := by
                    have h0 : (x - y) = (x - y) - 0 := (sub_zero (x - y)).symm
                    conv => lhs; arg 1; rw [h0]
                    exact m40_sub_sub_sub_comm (x - y) 0 (x - y) df
                _ = df := by rw [sub_self, sub_eq_add_neg 0 df, zero_add, sub_eq_add_neg, zero_add, neg_neg]
            rw [h_sub]
    rw [h_split]
    exact h_prod
  have h_lip : sq df ≤ sq (x - y) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_exp]
    exact add_nonneg (sq_nonneg dh) (add_nonneg h_prod h_prod)
  exact ⟨h_exp, h_dh_bound, h_lip⟩

/-- **Theorem 40.5 (`emergent_maxF_truncation_one_lipschitz`)**:
    1-Lipschitz Contraction of Potential Truncation `x ↦ maxF m x` over `OrderedField F`:
    1. For ALL `m, x, y : F`, `sq (maxF m x - maxF m y) ≤ sq (x - y)`;
    2. Whenever one endpoint lies strictly below `m` and the other at or above `m`
       (`(x < m ∧ m ≤ y) ∨ (y < m ∧ m ≤ x)`), truncation contracts **strictly**:
       `sq (maxF m x - maxF m y) < sq (x - y)`. -/
theorem emergent_maxF_truncation_one_lipschitz
    [DecidableRel (fun a b : F => a < b)] (m x y : F) :
    (sq (maxF m x - maxF m y) ≤ sq (x - y)) ∧
    (((x < m ∧ m ≤ y) ∨ (y < m ∧ m ≤ x)) →
      sq (maxF m x - maxF m y) < sq (x - y)) := by
  have hx := m40_maxF_is_clamped m x
  have hy := m40_maxF_is_clamped m y
  have h_dec := m40_clamped_sq_diff_decomp hx hy
  refine ⟨h_dec.2.2, ?_⟩
  intro h_cross
  apply lt_of_sub_pos
  rw [h_dec.1]
  have h_prod := m40_clamped_comonotone_prod_nonneg hx hy
  have h_dh_ne : (x - y) - (maxF m x - maxF m y) ≠ 0 := by
    cases h_cross with
    | inl hxy =>
      have hfx : maxF m x = m := by
        unfold maxF
        rw [if_neg (hyst_not_lt_iff_le.mpr (le_of_lt hxy.1))]
      have hfy : maxF m y = y := m40_clamped_of_le hy hxy.2
      rw [hfx, hfy]
      have h_id : (x - y) - (m - y) = x - m := by
        calc (x - y) - (m - y)
          _ = (x - m) - (y - y) := m40_sub_sub_sub_comm x y m y
          _ = x - m := by rw [sub_self y, sub_zero]
      rw [h_id]
      intro h0
      have hxm : x = m := sub_eq_zero_iff.mp h0
      rw [hxm] at hxy
      exact OrderedField.lt_irrefl m hxy.1
    | inr hyx =>
      have hfx : maxF m x = x := m40_clamped_of_le hx hyx.2
      have hfy : maxF m y = m := by
        unfold maxF
        rw [if_neg (hyst_not_lt_iff_le.mpr (le_of_lt hyx.1))]
      rw [hfx, hfy]
      have h_id : (x - y) - (x - m) = m - y := by
        calc (x - y) - (x - m)
          _ = (x - x) - (y - m) := m40_sub_sub_sub_comm x y x m
          _ = m - y := by rw [sub_self x, sub_eq_add_neg 0 (y - m), zero_add, neg_sub]
      rw [h_id]
      exact ne_of_gt (sub_pos_of_lt hyx.1)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h_dh_ne) (add_nonneg h_prod h_prod)

/-- `[DecidableRel]`-free constructive existence of a clamped vector on `Fin n` (zero `Classical.choice`!). -/
theorem m40_exists_clamped_vec :
    ∀ (n : Nat) (m : F) (phi : Fin n → F),
      ∃ phi_c : Fin n → F, ∀ v : Fin n, m40_IsClamped m (phi v) (phi_c v)
  | 0, _, phi =>
    ⟨phi, fun v => False.elim (by cases v.isLt)⟩
  | n + 1, m, phi => by
    cases m40_exists_clamped_vec n m (fun i => phi (castSuccFin i)) with
    | intro phi_init h_init =>
      cases OrderedField.lt_trichotomy (phi (lastFin n)) m with
      | inl h_lt =>
        refine ⟨fun v => if h : v.val < n then phi_init ⟨v.val, h⟩ else m, ?_⟩
        intro v
        dsimp only
        cases lt_or_eq_of_lt_succ v.isLt with
        | inl hv_lt =>
          let w : Fin n := ⟨v.val, hv_lt⟩
          have h_phi_eq : phi v = phi (castSuccFin w) := congrArg phi (fin_eq_of_val_eq rfl)
          have h_dite : (if h : v.val < n then phi_init ⟨v.val, h⟩ else m) = phi_init w :=
            dif_pos hv_lt
          rw [h_dite, h_phi_eq]
          exact h_init w
        | inr hv_eq_n =>
          have hv_last : v = lastFin n := fin_eq_of_val_eq hv_eq_n
          have h_not_lt : ¬ (v.val < n) := fun h => nat_ne_of_lt h hv_eq_n
          have h_dite : (if h : v.val < n then phi_init ⟨v.val, h⟩ else m) = m :=
            dif_neg h_not_lt
          rw [h_dite, hv_last]
          exact Or.inr ⟨h_lt, rfl⟩
      | inr h_ge_or =>
        have h_le : m ≤ phi (lastFin n) := by
          cases h_ge_or with
          | inl h_eq =>
            rw [h_eq]
            exact le_refl m
          | inr h_gt =>
            exact le_of_lt h_gt
        refine ⟨fun v => if h : v.val < n then phi_init ⟨v.val, h⟩ else phi (lastFin n), ?_⟩
        intro v
        dsimp only
        cases lt_or_eq_of_lt_succ v.isLt with
        | inl hv_lt =>
          let w : Fin n := ⟨v.val, hv_lt⟩
          have h_phi_eq : phi v = phi (castSuccFin w) := congrArg phi (fin_eq_of_val_eq rfl)
          have h_dite :
              (if h : v.val < n then phi_init ⟨v.val, h⟩ else phi (lastFin n)) = phi_init w :=
            dif_pos hv_lt
          rw [h_dite, h_phi_eq]
          exact h_init w
        | inr hv_eq_n =>
          have hv_last : v = lastFin n := fin_eq_of_val_eq hv_eq_n
          have h_not_lt : ¬ (v.val < n) := fun h => nat_ne_of_lt h hv_eq_n
          have h_dite :
              (if h : v.val < n then phi_init ⟨v.val, h⟩ else phi (lastFin n)) =
                phi (lastFin n) :=
            dif_neg h_not_lt
          rw [h_dite, hv_last]
          exact Or.inl ⟨h_le, rfl⟩

/-! ### 40.5 Discrete Green-Gauss Unit-Dipole Algebra & Metric Space Axioms -/

theorem m40_dot_unit_dipole {V : Nat} (psi : Fin V → F) (a b : Fin V) :
    dot psi (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) =
      psi a - psi b := by
  unfold dot
  calc finSum V (fun v =>
         psi v * ((if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)))
    _ = finSum V (fun v =>
          (if a = v then psi v else 0) - (if b = v then psi v else 0)) := by
        apply finSum_congr
        intro v
        rw [mul_sub, mul_ite_zero, mul_ite_zero, mul_one]
    _ = finSum V (fun v => if a = v then psi v else 0) -
        finSum V (fun v => if b = v then psi v else 0) := finSum_sub V _ _
    _ = psi a - psi b := by
        rw [finSum_ite_eq V a psi, finSum_ite_eq V b psi]

theorem m40_ite_add (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a + b else (0 : F)) = (if p then a else 0) + (if p then b else 0) := by
  cases inst with
  | isFalse _ => exact (add_zero (0 : F)).symm
  | isTrue _  => rfl

private theorem m40_ite_sub (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a - b else (0 : F)) = (if p then a else 0) - (if p then b else 0) := by
  cases inst with
  | isFalse _ => exact (sub_zero (0 : F)).symm
  | isTrue _  => rfl

theorem m40_ite_neg (p : Prop) [inst : Decidable p] (a : F) :
    (if p then -a else (0 : F)) = -(if p then a else 0) := by
  cases inst with
  | isFalse _ => exact (neg_zero (F := F)).symm
  | isTrue _  => rfl

theorem m40_ite_zero (p : Prop) [inst : Decidable p] :
    (if p then (0 : F) else 0) = 0 := by
  cases inst with
  | isFalse _ => rfl
  | isTrue _  => rfl

private theorem m40_divergence_add {V E : Nat}
    (G : CircuitGraph V E) (i1 i2 : Fin E → F) (v : Fin V) :
    divergence G (fun e => i1 e + i2 e) v = divergence G i1 v + divergence G i2 v := by
  unfold divergence
  calc finSum E (fun e =>
          (if G.src e = v then i1 e + i2 e else 0) -
          (if G.dst e = v then i1 e + i2 e else 0))
    _ = finSum E (fun e =>
          ((if G.src e = v then i1 e else 0) - (if G.dst e = v then i1 e else 0)) +
          ((if G.src e = v then i2 e else 0) - (if G.dst e = v then i2 e else 0))) := by
        apply finSum_congr
        intro e
        rw [m40_ite_add (G.src e = v) (i1 e) (i2 e),
            m40_ite_add (G.dst e = v) (i1 e) (i2 e)]
        exact (sub_add_sub_comm _ _ _ _).symm
    _ = divergence G i1 v + divergence G i2 v := finSum_add E _ _

private theorem m40_divergence_sub {V E : Nat}
    (G : CircuitGraph V E) (i1 i2 : Fin E → F) (v : Fin V) :
    divergence G (fun e => i1 e - i2 e) v = divergence G i1 v - divergence G i2 v := by
  unfold divergence
  calc finSum E (fun e =>
          (if G.src e = v then i1 e - i2 e else 0) -
          (if G.dst e = v then i1 e - i2 e else 0))
    _ = finSum E (fun e =>
          ((if G.src e = v then i1 e else 0) - (if G.dst e = v then i1 e else 0)) -
          ((if G.src e = v then i2 e else 0) - (if G.dst e = v then i2 e else 0))) := by
        apply finSum_congr
        intro e
        rw [m40_ite_sub (G.src e = v) (i1 e) (i2 e),
            m40_ite_sub (G.dst e = v) (i1 e) (i2 e)]
        exact m40_sub_sub_sub_comm _ _ _ _
    _ = divergence G i1 v - divergence G i2 v := finSum_sub E _ _

theorem m40_divergence_neg {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (v : Fin V) :
    divergence G (fun e => -(i e)) v = -(divergence G i v) := by
  unfold divergence
  calc finSum E (fun e =>
          (if G.src e = v then -(i e) else 0) -
          (if G.dst e = v then -(i e) else 0))
    _ = finSum E (fun e =>
          -((if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0))) := by
        apply finSum_congr
        intro e
        rw [m40_ite_neg (G.src e = v) (i e), m40_ite_neg (G.dst e = v) (i e),
            m40_neg_sub_neg]
    _ = -(divergence G i v) := finSum_neg E _

theorem m40_divergence_zero {V E : Nat} (G : CircuitGraph V E) (v : Fin V) :
    divergence G (fun _ => (0 : F)) v = 0 := by
  unfold divergence
  calc finSum E (fun e =>
         (if G.src e = v then (0 : F) else 0) - (if G.dst e = v then (0 : F) else 0))
    _ = finSum E (fun _ => (0 : F)) := by
        apply finSum_congr
        intro e
        rw [m40_ite_zero (G.src e = v), m40_ite_zero (G.dst e = v), sub_self]
    _ = 0 := finSum_zero E

private theorem m40_coboundary_sub {V E : Nat}
    (G : CircuitGraph V E) (phi1 phi2 : Fin V → F) (e : Fin E) :
    coboundary G (fun v => phi1 v - phi2 v) e =
      coboundary G phi1 e - coboundary G phi2 e := by
  unfold coboundary
  exact m40_sub_sub_sub_comm (phi1 (G.src e)) (phi2 (G.src e))
    (phi1 (G.dst e)) (phi2 (G.dst e))

theorem m40_coboundary_neg {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (e : Fin E) :
    coboundary G (fun v => -(phi v)) e = -(coboundary G phi e) := by
  unfold coboundary
  exact m40_neg_sub_neg (phi (G.src e)) (phi (G.dst e))

private theorem m40_thomson_pythagorean {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w) :
    finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e)) =
      finSum E (fun e => R e * sq (i_trial e - i_true e)) := by
  have h_orth : dot (coboundary G phi) (fun e => i_trial e - i_true e) = 0 := by
    rw [discrete_green_gauss]
    apply dot_zero_right
    intro w
    rw [m40_divergence_sub, h_div_eq w, sub_self]
  calc finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e))
    _ = finSum E (fun e => R e * sq (i_trial e) - R e * sq (i_true e)) :=
        (finSum_sub E _ _).symm
    _ = finSum E (fun e =>
          R e * sq (i_trial e - i_true e) +
          (coboundary G phi e * (i_trial e - i_true e) +
           coboundary G phi e * (i_trial e - i_true e))) := by
        apply finSum_congr
        intro e
        rw [m40_weighted_sq_diff (R e) (i_true e) (i_trial e), h_ohm e]
    _ = finSum E (fun e => R e * sq (i_trial e - i_true e)) +
        (dot (coboundary G phi) (fun e => i_trial e - i_true e) +
         dot (coboundary G phi) (fun e => i_trial e - i_true e)) := by
        rw [finSum_add, finSum_add]
        rfl
    _ = finSum E (fun e => R e * sq (i_trial e - i_true e)) := by
        rw [h_orth, add_zero, add_zero]

/-- **Theorem 40.6 (`emergent_effective_resistance_metric_axioms`)**:
    Effective-Resistance Metric Space Foundation Axioms (Energy-Drop Identity, Non-Negativity,
    Gauge/Loop-Flow Invariance, Zero Self-Distance, Strict Separation, & Exact Symmetry)
    proved purely from `discrete_green_gauss`:
    For ANY `G : CircuitGraph V E` with `∀ e, 0 ≤ R e` and unit-dipole Ohm-Kirchhoff state
    `(phi_ab, i_ab)` (`∀ e, R e * i_ab e = coboundary G phi_ab e`,
    `∀ v, divergence G i_ab v = (if a = v then 1 else 0) - (if b = v then 1 else 0)`):
    1. **Energy-Drop Identity & Non-Negativity**:
       `phi_ab a - phi_ab b = finSum E (fun e => R e * sq (i_ab e))` and `0 ≤ phi_ab a - phi_ab b`;
    2. **State/Gauge Uniqueness**: any second unit-dipole Ohm state `(phi_ab', i_ab')` for `(a, b)`
       satisfies `phi_ab' a - phi_ab' b = phi_ab a - phi_ab b`;
    3. **Self-Distance Zero**: if `a = b`, `phi_ab a - phi_ab b = 0` (and `i = 0` is a valid zero-dissipation state);
    4. **Strict Metric Separation (`R_eff(a, b) = 0 ↔ a = b`)**: when `∀ e, 0 < R e`,
       `phi_ab a - phi_ab b = 0 ↔ a = b`;
    5. **Exact Metric Symmetry**: `(-phi_ab, -i_ab)` is a valid unit-dipole Ohm state for `(b, a)`
       with `(-(phi_ab b)) - (-(phi_ab a)) = phi_ab a - phi_ab b`, and EVERY unit-dipole Ohm state
       `(phi_ba, i_ba)` for `(b, a)` satisfies `phi_ba b - phi_ba a = phi_ab a - phi_ab b`. -/
theorem emergent_effective_resistance_metric_axioms {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b : Fin V)
    (phi_ab : Fin V → F) (i_ab : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :
    (phi_ab a - phi_ab b = finSum E (fun e => R e * sq (i_ab e)) ∧
      (0 : F) ≤ phi_ab a - phi_ab b) ∧
    (∀ (phi_ab' : Fin V → F) (i_ab' : Fin E → F),
      (∀ e : Fin E, R e * i_ab' e = coboundary G phi_ab' e) →
      (∀ v : Fin V,
        divergence G i_ab' v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) →
      phi_ab' a - phi_ab' b = phi_ab a - phi_ab b) ∧
    (a = b →
      phi_ab a - phi_ab b = 0 ∧
      finSum E (fun e => R e * sq (i_ab e)) = 0 ∧
      (∀ v : Fin V,
        divergence G (fun _ => (0 : F)) v =
          (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))) ∧
    ((∀ e : Fin E, (0 : F) < R e) → (phi_ab a - phi_ab b = 0 ↔ a = b)) ∧
    ((∀ e : Fin E, R e * (-(i_ab e)) = coboundary G (fun v => -(phi_ab v)) e) ∧
     (∀ v : Fin V,
       divergence G (fun e => -(i_ab e)) v =
         (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) ∧
     ((-(phi_ab b)) - (-(phi_ab a)) = phi_ab a - phi_ab b) ∧
     (∀ (phi_ba : Fin V → F) (i_ba : Fin E → F),
       (∀ e : Fin E, R e * i_ba e = coboundary G phi_ba e) →
       (∀ v : Fin V,
         divergence G i_ba v = (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) →
       phi_ba b - phi_ba a = phi_ab a - phi_ab b)) := by
  have h_energy : phi_ab a - phi_ab b = finSum E (fun e => R e * sq (i_ab e)) := by
    calc phi_ab a - phi_ab b
      _ = dot phi_ab (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :=
          (m40_dot_unit_dipole phi_ab a b).symm
      _ = dot phi_ab (divergence G i_ab) :=
          finSum_congr (fun v => by rw [h_kcl_ab v])
      _ = dot (coboundary G phi_ab) i_ab := (discrete_green_gauss G phi_ab i_ab).symm
      _ = finSum E (fun e => R e * sq (i_ab e)) := by
          unfold dot sq
          apply finSum_congr
          intro e
          rw [← h_ohm_ab e, mul_assoc]
  have h_nonneg : (0 : F) ≤ phi_ab a - phi_ab b := by
    rw [h_energy]
    exact finSum_nonneg E _ (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg (i_ab e)))
  have h_unique :
      ∀ (phi_ab' : Fin V → F) (i_ab' : Fin E → F),
        (∀ e : Fin E, R e * i_ab' e = coboundary G phi_ab' e) →
        (∀ v : Fin V,
          divergence G i_ab' v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) →
        phi_ab' a - phi_ab' b = phi_ab a - phi_ab b := by
    intro phi_ab' i_ab' h_ohm' h_kcl'
    have h1 : phi_ab' a - phi_ab' b = finSum E (fun e => (R e * i_ab' e) * i_ab e) := by
      calc phi_ab' a - phi_ab' b
        _ = dot phi_ab' (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :=
            (m40_dot_unit_dipole phi_ab' a b).symm
        _ = dot phi_ab' (divergence G i_ab) := finSum_congr (fun v => by rw [h_kcl_ab v])
        _ = dot (coboundary G phi_ab') i_ab := (discrete_green_gauss G phi_ab' i_ab).symm
        _ = finSum E (fun e => (R e * i_ab' e) * i_ab e) :=
            finSum_congr (fun e => by rw [h_ohm' e])
    have h2 : phi_ab a - phi_ab b = finSum E (fun e => (R e * i_ab e) * i_ab' e) := by
      calc phi_ab a - phi_ab b
        _ = dot phi_ab (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :=
            (m40_dot_unit_dipole phi_ab a b).symm
        _ = dot phi_ab (divergence G i_ab') := finSum_congr (fun v => by rw [h_kcl' v])
        _ = dot (coboundary G phi_ab) i_ab' := (discrete_green_gauss G phi_ab i_ab').symm
        _ = finSum E (fun e => (R e * i_ab e) * i_ab' e) :=
            finSum_congr (fun e => by rw [h_ohm_ab e])
    rw [h1, h2]
    apply finSum_congr
    intro e
    rw [mul_assoc (R e) (i_ab' e) (i_ab e), mul_comm (i_ab' e) (i_ab e),
        ← mul_assoc (R e) (i_ab e) (i_ab' e)]
  have h_self :
      a = b →
        phi_ab a - phi_ab b = 0 ∧
        finSum E (fun e => R e * sq (i_ab e)) = 0 ∧
        (∀ v : Fin V,
          divergence G (fun _ => (0 : F)) v =
            (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) := by
    intro hab
    have h_zero_drop : phi_ab a - phi_ab b = 0 := by
      rw [hab, sub_self]
    refine ⟨h_zero_drop, h_energy.symm.trans h_zero_drop, ?_⟩
    intro v
    rw [m40_divergence_zero, hab, sub_self]
  have h_sep :
      (∀ e : Fin E, (0 : F) < R e) → (phi_ab a - phi_ab b = 0 ↔ a = b) := by
    intro hR_pos
    constructor
    · intro h0
      have h_sum0 : finSum E (fun e => R e * sq (i_ab e)) = 0 := h_energy.symm.trans h0
      have h_each0 := m40_finSum_eq_zero_of_nonneg
        (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg (i_ab e))) h_sum0
      have h_i0 : ∀ e : Fin E, i_ab e = 0 := by
        intro e
        have hm := h_each0 e
        have hsq0 : sq (i_ab e) = 0 := by
          apply m40_eq_of_mul_left_cancel (ne_of_gt (hR_pos e))
          rw [hm, mul_zero]
        exact m40_eq_zero_of_sq_eq_zero hsq0
      have h_div_a : divergence G i_ab a = 0 := by
        calc divergence G i_ab a
          _ = divergence G (fun _ => (0 : F)) a := by
              unfold divergence
              apply finSum_congr
              intro e
              rw [h_i0 e]
          _ = 0 := m40_divergence_zero G a
      have h_kcl_a := h_kcl_ab a
      rw [h_div_a, if_pos rfl] at h_kcl_a
      cases (inferInstance : Decidable (b = a)) with
      | isTrue hba => exact hba.symm
      | isFalse hba =>
        rw [if_neg hba, sub_zero] at h_kcl_a
        exact False.elim (ne_of_gt OrderedField.zero_lt_one h_kcl_a.symm)
    · intro hab
      rw [hab, sub_self]
  have h_neg_ohm : ∀ e : Fin E, R e * (-(i_ab e)) = coboundary G (fun v => -(phi_ab v)) e := by
    intro e
    rw [mul_neg, h_ohm_ab e, m40_coboundary_neg]
  have h_neg_kcl :
      ∀ v : Fin V,
        divergence G (fun e => -(i_ab e)) v =
          (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0) := by
    intro v
    rw [m40_divergence_neg, h_kcl_ab v, neg_sub]
  have h_neg_drop : (-(phi_ab b)) - (-(phi_ab a)) = phi_ab a - phi_ab b := by
    rw [sub_eq_add_neg (-(phi_ab b)) (-(phi_ab a)), neg_neg, add_comm, ← sub_eq_add_neg]
  have h_symm_all :
      ∀ (phi_ba : Fin V → F) (i_ba : Fin E → F),
        (∀ e : Fin E, R e * i_ba e = coboundary G phi_ba e) →
        (∀ v : Fin V,
          divergence G i_ba v = (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) →
        phi_ba b - phi_ba a = phi_ab a - phi_ab b := by
    intro phi_ba i_ba h_ohm_ba h_kcl_ba
    have h_ba_eq : phi_ba b - phi_ba a = (-(phi_ab b)) - (-(phi_ab a)) := by
      have h1 : phi_ba b - phi_ba a = finSum E (fun e => (R e * i_ba e) * (-(i_ab e))) := by
        calc phi_ba b - phi_ba a
          _ = dot phi_ba (fun v => (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) :=
              (m40_dot_unit_dipole phi_ba b a).symm
          _ = dot phi_ba (divergence G (fun e => -(i_ab e))) :=
              finSum_congr (fun v => by rw [h_neg_kcl v])
          _ = dot (coboundary G phi_ba) (fun e => -(i_ab e)) :=
              (discrete_green_gauss G phi_ba (fun e => -(i_ab e))).symm
          _ = finSum E (fun e => (R e * i_ba e) * (-(i_ab e))) :=
              finSum_congr (fun e => by rw [h_ohm_ba e])
      have h2 :
          (-(phi_ab b)) - (-(phi_ab a)) = finSum E (fun e => (R e * (-(i_ab e))) * i_ba e) := by
        calc (-(phi_ab b)) - (-(phi_ab a))
          _ = dot (fun v => -(phi_ab v))
                (fun v => (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) :=
              (m40_dot_unit_dipole (fun v => -(phi_ab v)) b a).symm
          _ = dot (fun v => -(phi_ab v)) (divergence G i_ba) :=
              finSum_congr (fun v => by rw [h_kcl_ba v])
          _ = dot (coboundary G (fun v => -(phi_ab v))) i_ba :=
              (discrete_green_gauss G (fun v => -(phi_ab v)) i_ba).symm
          _ = finSum E (fun e => (R e * (-(i_ab e))) * i_ba e) :=
              finSum_congr (fun e => by rw [h_neg_ohm e])
      rw [h1, h2]
      apply finSum_congr
      intro e
      rw [mul_assoc (R e) (i_ba e) (-(i_ab e)), mul_comm (i_ba e) (-(i_ab e)),
          ← mul_assoc (R e) (-(i_ab e)) (i_ba e)]
    exact h_ba_eq.trans h_neg_drop
  exact ⟨⟨h_energy, h_nonneg⟩, h_unique, h_self, h_sep,
         ⟨h_neg_ohm, h_neg_kcl, h_neg_drop, h_symm_all⟩⟩

/-! ### 40.6 Cross-Dipole Reciprocity, Thomson Trial Bound, Harmonic Extremum Principle, & Triangle Inequality -/

/-- **Theorem 40.7 (`emergent_cross_dipole_reciprocity_and_thomson_bound`)**:
    Cross-Dipole Reciprocity Identity & Concatenated-Flow Thomson Variational Upper Bound:
    For unit-dipole Ohm states `(phi_ab, i_ab)` (`a → b`), `(phi_bc, i_bc)` (`b → c`), and
    `(phi_ac, i_ac)` (`a → c`) on `(G, R)` with `∀ e, 0 ≤ R e`:
    1. **Cross-Dipole Reciprocity**:
       `finSum E (fun e => R e * (i_ab e * i_bc e)) = phi_ab b - phi_ab c`
       AND `phi_ab b - phi_ab c = phi_bc a - phi_bc b`;
    2. **Intermediate-Node Cancellation**: `i_sum e := i_ab e + i_bc e` satisfies exact `a → c`
       unit-dipole KCL `divergence G i_sum v = (if a = v then 1 else 0) - (if c = v then 1 else 0)`;
    3. **Quadratic Trial Dissipation Expansion**:
       `finSum E (fun e => R e * sq (i_ab e + i_bc e)) =
          ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) + (2 : F) * (phi_ab b - phi_ab c)`;
    4. **Thomson Variational Bound on `R_eff(a, c)`**:
       `phi_ac a - phi_ac c ≤ finSum E (fun e => R e * sq (i_ab e + i_bc e))`. -/
theorem emergent_cross_dipole_reciprocity_and_thomson_bound {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab phi_bc phi_ac : Fin V → F) (i_ab i_bc i_ac : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))
    (h_ohm_bc : ∀ e : Fin E, R e * i_bc e = coboundary G phi_bc e)
    (h_kcl_bc : ∀ v : Fin V,
      divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0))
    (h_ohm_ac : ∀ e : Fin E, R e * i_ac e = coboundary G phi_ac e)
    (h_kcl_ac : ∀ v : Fin V,
      divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :
    (finSum E (fun e => R e * (i_ab e * i_bc e)) = phi_ab b - phi_ab c ∧
     phi_ab b - phi_ab c = phi_bc a - phi_bc b) ∧
    (∀ v : Fin V,
      divergence G (fun e => i_ab e + i_bc e) v =
        (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) ∧
    (finSum E (fun e => R e * sq (i_ab e + i_bc e)) =
      ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) + (2 : F) * (phi_ab b - phi_ab c)) ∧
    (phi_ac a - phi_ac c ≤ finSum E (fun e => R e * sq (i_ab e + i_bc e))) := by
  have h_cross_ab : finSum E (fun e => R e * (i_ab e * i_bc e)) = phi_ab b - phi_ab c := by
    calc finSum E (fun e => R e * (i_ab e * i_bc e))
      _ = finSum E (fun e => (R e * i_ab e) * i_bc e) :=
          finSum_congr (fun e => (mul_assoc (R e) (i_ab e) (i_bc e)).symm)
      _ = dot (coboundary G phi_ab) i_bc :=
          finSum_congr (fun e => by rw [h_ohm_ab e])
      _ = dot phi_ab (divergence G i_bc) := discrete_green_gauss G phi_ab i_bc
      _ = dot phi_ab (fun v => (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :=
          finSum_congr (fun v => by rw [h_kcl_bc v])
      _ = phi_ab b - phi_ab c := m40_dot_unit_dipole phi_ab b c
  have h_cross_bc : finSum E (fun e => R e * (i_ab e * i_bc e)) = phi_bc a - phi_bc b := by
    calc finSum E (fun e => R e * (i_ab e * i_bc e))
      _ = finSum E (fun e => (R e * i_bc e) * i_ab e) := by
          apply finSum_congr
          intro e
          rw [mul_comm (i_ab e) (i_bc e), mul_assoc (R e) (i_bc e) (i_ab e)]
      _ = dot (coboundary G phi_bc) i_ab :=
          finSum_congr (fun e => by rw [h_ohm_bc e])
      _ = dot phi_bc (divergence G i_ab) := discrete_green_gauss G phi_bc i_ab
      _ = dot phi_bc (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :=
          finSum_congr (fun v => by rw [h_kcl_ab v])
      _ = phi_bc a - phi_bc b := m40_dot_unit_dipole phi_bc a b
  have h_div_sum :
      ∀ v : Fin V,
        divergence G (fun e => i_ab e + i_bc e) v =
          (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0) := by
    intro v
    rw [m40_divergence_add, h_kcl_ab v, h_kcl_bc v]
    exact sub_add_sub_cancel _ _ _
  have h_rab := (emergent_effective_resistance_metric_axioms G R a b phi_ab i_ab
    hR_nonneg h_ohm_ab h_kcl_ab).1.1
  have h_rbc := (emergent_effective_resistance_metric_axioms G R b c phi_bc i_bc
    hR_nonneg h_ohm_bc h_kcl_bc).1.1
  have h_rac := (emergent_effective_resistance_metric_axioms G R a c phi_ac i_ac
    hR_nonneg h_ohm_ac h_kcl_ac).1.1
  have h_expand_sum :
      finSum E (fun e => R e * sq (i_ab e + i_bc e)) =
        ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) + (2 : F) * (phi_ab b - phi_ab c) := by
    calc finSum E (fun e => R e * sq (i_ab e + i_bc e))
      _ = finSum E (fun e =>
            (R e * sq (i_ab e) + R e * sq (i_bc e)) +
            (R e * (i_ab e * i_bc e) + R e * (i_ab e * i_bc e))) := by
          apply finSum_congr
          intro e
          rw [m40_sq_add_expand (i_ab e) (i_bc e), mul_add, mul_add, mul_add]
      _ = (finSum E (fun e => R e * sq (i_ab e)) + finSum E (fun e => R e * sq (i_bc e))) +
          (finSum E (fun e => R e * (i_ab e * i_bc e)) +
           finSum E (fun e => R e * (i_ab e * i_bc e))) := by
          rw [finSum_add, finSum_add, finSum_add]
      _ = ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) + (2 : F) * (phi_ab b - phi_ab c) := by
          rw [← h_rab, ← h_rbc, h_cross_ab, ← m40_two_mul (phi_ab b - phi_ab c)]
  have h_thom :
      phi_ac a - phi_ac c ≤ finSum E (fun e => R e * sq (i_ab e + i_bc e)) := by
    rw [h_rac]
    apply hyst_sub_nonneg_iff.mp
    rw [m40_thomson_pythagorean G R i_ac (fun e => i_ab e + i_bc e) phi_ac
      h_ohm_ac (fun w => (h_div_sum w).trans (h_kcl_ac w).symm)]
    exact finSum_nonneg E _ (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg _))
  exact ⟨⟨h_cross_ab, h_cross_ab.symm.trans h_cross_bc⟩, h_div_sum, h_expand_sum, h_thom⟩

/-- **Theorem 40.8 (`emergent_unit_dipole_harmonic_potential_bounds`)**:
    Discrete Harmonic No-Undershoot (Sink-Minimum) & No-Overshoot (Source-Maximum) Theorem
    proved purely via 1-Lipschitz potential clamping and `discrete_green_gauss`
    (ZERO graph-connectivity induction, ZERO `[DecidableRel]`, ZERO `Classical.choice`, valid for ALL `0 ≤ R e`!):
    1. **Sink-Minimum Bound (`phi_ab b ≤ phi_ab c`)**: if `(phi_ab, i_ab)` is a unit-dipole Ohm state
       `a → b` and ANY flow `i_bc` carries unit dipole `b → c`, then `phi_ab b ≤ phi_ab c`;
    2. **Source-Maximum Bound (`phi_ab c ≤ phi_ab a`)**: if `(phi_ab, i_ab)` is a unit-dipole Ohm state
       `a → b` and ANY flow `i_ac` carries unit dipole `a → c`, then `phi_ab c ≤ phi_ab a`. -/
theorem emergent_unit_dipole_harmonic_potential_bounds {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab : Fin V → F) (i_ab : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :
    ((∀ i_bc : Fin E → F,
       (∀ v : Fin V,
         divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) →
       phi_ab b ≤ phi_ab c) ∧
     (∀ i_ac : Fin E → F,
       (∀ v : Fin V,
         divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) →
       phi_ab c ≤ phi_ab a)) := by
  have h_sink_min :
      ∀ {x y z : Fin V} {phi_xy : Fin V → F} {i_xy i_yz : Fin E → F},
        (∀ e : Fin E, R e * i_xy e = coboundary G phi_xy e) →
        (∀ v : Fin V,
          divergence G i_xy v = (if x = v then (1 : F) else 0) - (if y = v then (1 : F) else 0)) →
        (∀ v : Fin V,
          divergence G i_yz v = (if y = v then (1 : F) else 0) - (if z = v then (1 : F) else 0)) →
        phi_xy y ≤ phi_xy z := by
    intro x y z phi_xy i_xy i_yz h_ohm_xy h_kcl_xy h_kcl_yz
    have h_yx_le : phi_xy y ≤ phi_xy x :=
      hyst_sub_nonneg_iff.mp
        (emergent_effective_resistance_metric_axioms G R x y phi_xy i_xy
          hR_nonneg h_ohm_xy h_kcl_xy).1.2
    cases m40_exists_clamped_vec V (phi_xy y) phi_xy with
    | intro phi_c h_clamp =>
      have h_cy : phi_c y = phi_xy y := m40_clamped_at_self (h_clamp y)
      have h_cx : phi_c x = phi_xy x := m40_clamped_of_le (h_clamp x) h_yx_le
      let dphi : Fin V → F := fun v => phi_xy v - phi_c v
      have h_orth_xy : finSum E (fun e => coboundary G dphi e * i_xy e) = 0 := by
        calc finSum E (fun e => coboundary G dphi e * i_xy e)
          _ = dot (coboundary G dphi) i_xy := rfl
          _ = dot dphi (divergence G i_xy) := discrete_green_gauss G dphi i_xy
          _ = dot dphi (fun v => (if x = v then (1 : F) else 0) - (if y = v then (1 : F) else 0)) :=
              finSum_congr (fun v => by rw [h_kcl_xy v])
          _ = dphi x - dphi y := m40_dot_unit_dipole dphi x y
          _ = 0 := by
              show (phi_xy x - phi_c x) - (phi_xy y - phi_c y) = 0
              rw [h_cx, h_cy, sub_self, sub_self, sub_self]
      have h_edge_bound :
          ∀ e : Fin E,
            sq (coboundary G dphi e) ≤ R e * (coboundary G dphi e * i_xy e) := by
        intro e
        have h_dh_eq :
            coboundary G dphi e =
              (phi_xy (G.src e) - phi_xy (G.dst e)) - (phi_c (G.src e) - phi_c (G.dst e)) :=
          m40_coboundary_sub G phi_xy phi_c e
        have h_dec := (m40_clamped_sq_diff_decomp
          (h_clamp (G.src e)) (h_clamp (G.dst e))).2.1
        rw [← h_dh_eq] at h_dec
        have h_dz : phi_xy (G.src e) - phi_xy (G.dst e) = R e * i_xy e := (h_ohm_xy e).symm
        rw [h_dz, mul_assoc (R e) (i_xy e) (coboundary G dphi e),
            mul_comm (i_xy e) (coboundary G dphi e)] at h_dec
        exact h_dec
      have h_edge_nonneg : ∀ e : Fin E, (0 : F) ≤ coboundary G dphi e * i_xy e := by
        intro e
        cases (le_iff_lt_or_eq 0 (R e)).mp (hR_nonneg e) with
        | inl hR_pos =>
          have h_sq_nn := hyst_le_trans (sq_nonneg (coboundary G dphi e)) (h_edge_bound e)
          have h_inv_nn : (0 : F) ≤ inv (R e) := le_of_lt (inv_pos hR_pos)
          have h_mul := mul_nonneg h_inv_nn h_sq_nn
          rw [← mul_assoc (inv (R e)) (R e) _, inv_mul_cancel (ne_of_gt hR_pos), one_mul] at h_mul
          exact h_mul
        | inr hR0 =>
          have h_eb := h_edge_bound e
          rw [← hR0, zero_mul] at h_eb
          have h_sq0 : sq (coboundary G dphi e) = 0 :=
            hyst_le_antisymm h_eb (sq_nonneg _)
          rw [m40_eq_zero_of_sq_eq_zero h_sq0, zero_mul]
          exact le_refl 0
      have h_each_zero := m40_finSum_eq_zero_of_nonneg h_edge_nonneg h_orth_xy
      have h_cob_zero : ∀ e : Fin E, coboundary G dphi e = 0 := by
        intro e
        have h_eb := h_edge_bound e
        rw [h_each_zero e, mul_zero] at h_eb
        exact m40_eq_zero_of_sq_eq_zero (hyst_le_antisymm h_eb (sq_nonneg _))
      have h_pair_yz : dphi y - dphi z = 0 := by
        calc dphi y - dphi z
          _ = dot dphi (fun v => (if y = v then (1 : F) else 0) - (if z = v then (1 : F) else 0)) :=
              (m40_dot_unit_dipole dphi y z).symm
          _ = dot dphi (divergence G i_yz) := finSum_congr (fun v => by rw [h_kcl_yz v])
          _ = dot (coboundary G dphi) i_yz := (discrete_green_gauss G dphi i_yz).symm
          _ = finSum E (fun _ => (0 : F)) :=
              finSum_congr (fun e => by rw [h_cob_zero e, zero_mul])
          _ = 0 := finSum_zero E
      have h_dz0 : phi_c z = phi_xy z := by
        have h_dy0 : dphi y = 0 := by
          show phi_xy y - phi_c y = 0
          rw [h_cy, sub_self]
        rw [h_dy0, sub_eq_add_neg 0 (dphi z), zero_add] at h_pair_yz
        have h_dphi_z : dphi z = 0 := eq_zero_of_neg_eq_zero h_pair_yz
        exact (sub_eq_zero_iff.mp h_dphi_z).symm
      exact m40_le_of_clamped_eq (h_clamp z) h_dz0
  refine ⟨fun i_bc h_kcl_bc => h_sink_min h_ohm_ab h_kcl_ab h_kcl_bc, ?_⟩
  intro i_ac h_kcl_ac
  have h_sym := (emergent_effective_resistance_metric_axioms G R a b phi_ab i_ab
    hR_nonneg h_ohm_ab h_kcl_ab).2.2.2.2
  have h_neg_le : -(phi_ab a) ≤ -(phi_ab c) :=
    h_sink_min h_sym.1 h_sym.2.1 h_kcl_ac
  have h_pos_le := hyst_neg_le_neg h_neg_le
  rw [neg_neg, neg_neg] at h_pos_le
  exact h_pos_le

/-- **Theorem 40.9 (`emergent_effective_resistance_triangle_inequality`)**:
    Effective-Resistance Metric Space Triangle Inequality & Exact Defect Identity:
    On ANY `G : CircuitGraph V E` with `∀ e, 0 ≤ R e`, for ANY unit-dipole Ohm-Kirchhoff states
    `(phi_ab, i_ab)` (`a → b`), `(phi_bc, i_bc)` (`b → c`), and `(phi_ac, i_ac)` (`a → c`):
    1. **Exact Non-Negative Triangle Defect Decomposition**:
       `((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) - (phi_ac a - phi_ac c) =
          finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) + (2 : F) * (phi_ab c - phi_ab b)`;
    2. **Harmonic Potential Sandwich**: `phi_ab b ≤ phi_ab c ∧ phi_ab c ≤ phi_ab a`;
    3. **Exact Effective-Resistance Metric Triangle Inequality**:
       `phi_ac a - phi_ac c ≤ (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)`! -/
theorem emergent_effective_resistance_triangle_inequality {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab phi_bc phi_ac : Fin V → F) (i_ab i_bc i_ac : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))
    (h_ohm_bc : ∀ e : Fin E, R e * i_bc e = coboundary G phi_bc e)
    (h_kcl_bc : ∀ v : Fin V,
      divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0))
    (h_ohm_ac : ∀ e : Fin E, R e * i_ac e = coboundary G phi_ac e)
    (h_kcl_ac : ∀ v : Fin V,
      divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :
    (((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) - (phi_ac a - phi_ac c) =
      finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) +
      (2 : F) * (phi_ab c - phi_ab b)) ∧
    (phi_ab b ≤ phi_ab c ∧ phi_ab c ≤ phi_ab a) ∧
    (phi_ac a - phi_ac c ≤ (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) := by
  have h_rec := emergent_cross_dipole_reciprocity_and_thomson_bound G R a b c
    phi_ab phi_bc phi_ac i_ab i_bc i_ac hR_nonneg
    h_ohm_ab h_kcl_ab h_ohm_bc h_kcl_bc h_ohm_ac h_kcl_ac
  have h_harm := emergent_unit_dipole_harmonic_potential_bounds G R a b c
    phi_ab i_ab hR_nonneg h_ohm_ab h_kcl_ab
  have h_bc_bound : phi_ab b ≤ phi_ab c := h_harm.1 i_bc h_kcl_bc
  have h_ca_bound : phi_ab c ≤ phi_ab a := h_harm.2 i_ac h_kcl_ac
  have h_rac := (emergent_effective_resistance_metric_axioms G R a c phi_ac i_ac
    hR_nonneg h_ohm_ac h_kcl_ac).1.1
  have h_pyth := m40_thomson_pythagorean G R i_ac (fun e => i_ab e + i_bc e) phi_ac
    h_ohm_ac (fun w => (h_rec.2.1 w).trans (h_kcl_ac w).symm)
  rw [← h_rac, h_rec.2.2.1] at h_pyth
  have h_defect :
      ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) - (phi_ac a - phi_ac c) =
        finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) +
        (2 : F) * (phi_ab c - phi_ab b) := by
    let S := (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)
    let Rac := phi_ac a - phi_ac c
    let P_err := finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e))
    have h_neg_two : -((2 : F) * (phi_ab b - phi_ab c)) = (2 : F) * (phi_ab c - phi_ab b) := by
      rw [← mul_neg, neg_sub]
    calc S - Rac
      _ = ((S + (2 : F) * (phi_ab b - phi_ab c)) - Rac) - (2 : F) * (phi_ab b - phi_ab c) := by
          rw [sub_eq_add_neg (S + (2 : F) * (phi_ab b - phi_ab c)) Rac,
              add_assoc S ((2 : F) * (phi_ab b - phi_ab c)) (-Rac),
              add_comm ((2 : F) * (phi_ab b - phi_ab c)) (-Rac),
              ← add_assoc S (-Rac) ((2 : F) * (phi_ab b - phi_ab c)),
              ← sub_eq_add_neg S Rac, add_sub_cancel]
      _ = P_err + (-((2 : F) * (phi_ab b - phi_ab c))) := by
          rw [h_pyth, sub_eq_add_neg]
      _ = P_err + (2 : F) * (phi_ab c - phi_ab b) := by rw [h_neg_two]
  have h_tri : phi_ac a - phi_ac c ≤ (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_defect]
    apply add_nonneg
    · exact finSum_nonneg E _ (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg _))
    · exact mul_nonneg (le_of_lt two_pos) (hyst_sub_nonneg_iff.mpr h_bc_bound)
  exact ⟨h_defect, ⟨h_bc_bound, h_ca_bound⟩, h_tri⟩

/-- **Theorem 40.10 (`emergent_effective_resistance_series_cut_equality_iff`)**:
    Exact Characterization of Equality in the Effective-Resistance Triangle Inequality
    (Series Cut-Vertex Bottleneck Theorem):
    On a strictly resistive network (`∀ e, 0 < R e`),
    `phi_ac a - phi_ac c = (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)` holds **if and only if**
    `phi_ab c = phi_ab b` AND `∀ e : Fin E, i_ac e = i_ab e + i_bc e`! -/
theorem emergent_effective_resistance_series_cut_equality_iff {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab phi_bc phi_ac : Fin V → F) (i_ab i_bc i_ac : Fin E → F)
    (hR_pos : ∀ e : Fin E, (0 : F) < R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))
    (h_ohm_bc : ∀ e : Fin E, R e * i_bc e = coboundary G phi_bc e)
    (h_kcl_bc : ∀ v : Fin V,
      divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0))
    (h_ohm_ac : ∀ e : Fin E, R e * i_ac e = coboundary G phi_ac e)
    (h_kcl_ac : ∀ v : Fin V,
      divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :
    (phi_ac a - phi_ac c = (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) ↔
      (phi_ab c = phi_ab b ∧ ∀ e : Fin E, i_ac e = i_ab e + i_bc e) := by
  have hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e := fun e => le_of_lt (hR_pos e)
  have h_tri := emergent_effective_resistance_triangle_inequality G R a b c
    phi_ab phi_bc phi_ac i_ab i_bc i_ac hR_nonneg
    h_ohm_ab h_kcl_ab h_ohm_bc h_kcl_bc h_ohm_ac h_kcl_ac
  constructor
  · intro h_eq
    have h_def0 :
        finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) +
          (2 : F) * (phi_ab c - phi_ab b) = 0 := by
      rw [← h_tri.1, h_eq, sub_self]
    have h_nn1 : (0 : F) ≤ finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) :=
      finSum_nonneg E _ (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg _))
    have h_nn2 : (0 : F) ≤ (2 : F) * (phi_ab c - phi_ab b) :=
      mul_nonneg (le_of_lt two_pos) (hyst_sub_nonneg_iff.mpr h_tri.2.1.1)
    have h_both := m40_add_eq_zero_of_nonneg h_nn1 h_nn2 h_def0
    have h_phi_eq : phi_ab c = phi_ab b := by
      have h_sub0 : phi_ab c - phi_ab b = 0 := by
        apply m40_eq_of_mul_left_cancel two_ne_zero
        rw [h_both.2, mul_zero]
      exact sub_eq_zero_iff.mp h_sub0
    have h_i_eq : ∀ e : Fin E, i_ac e = i_ab e + i_bc e := by
      have h_each := m40_finSum_eq_zero_of_nonneg
        (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg _)) h_both.1
      intro e
      have h_sq0 : sq ((i_ab e + i_bc e) - i_ac e) = 0 := by
        apply m40_eq_of_mul_left_cancel (ne_of_gt (hR_pos e))
        rw [h_each e, mul_zero]
      exact (sub_eq_zero_iff.mp (m40_eq_zero_of_sq_eq_zero h_sq0)).symm
    exact ⟨h_phi_eq, h_i_eq⟩
  · intro h_cond
    apply Eq.symm
    apply sub_eq_zero_iff.mp
    rw [h_tri.1, h_cond.1, sub_self, mul_zero, add_zero]
    calc finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e))
      _ = finSum E (fun _ => (0 : F)) := by
          apply finSum_congr
          intro e
          rw [h_cond.2 e, sub_self]
          unfold sq
          rw [mul_zero, mul_zero]
      _ = 0 := finSum_zero E

end KronReductionAndResistanceMetricModule

/-! ## Module 41: Emergent Optoelectronic Photovoltaic p-n Junctions, Dark Zero-Harvesting Passivity vs. Illuminated Power Window, Maximum Power Point Characterization, & Photonic Carnot / Shockley-Queisser Open-Circuit Voltage Bound -/

section OptoelectronicPhotovoltaicAndCarnotModule

variable {F : Type u} [OrderedField F]

/-- Illuminated photovoltaic p-n junction terminal load current delivered out of the positive
    anode terminal at forward voltage `v`, given photocurrent `I_ph`, drift-diffusion dark
    recombination current `i_D v`, and parallel shunt leakage conductance `G_sh`:
    `i_load(v) = I_ph - (i_D(v) + G_sh * v)`. -/
def pvLoadCurrent (i_D : F → F) (G_sh I_ph v : F) : F :=
  I_ph - (i_D v + G_sh * v)

/-- Electrical power harvested by an external load from an illuminated photovoltaic p-n junction
    at terminal bias `v`:
    `P_harv(v) = v * pvLoadCurrent i_D G_sh I_ph v`. -/
def pvHarvestedPower (i_D : F → F) (G_sh I_ph v : F) : F :=
  v * pvLoadCurrent i_D G_sh I_ph v

/-- Dimensionless photovoltaic Fill Factor ratio at operating bias `v` relative to the ideal
    open-circuit / short-circuit power rectangle `I_ph * V_oc`:
    `FF(v) = pvHarvestedPower i_D G_sh I_ph v / (I_ph * V_oc)`. -/
def pvFillFactor (i_D : F → F) (G_sh I_ph V_oc v : F) : F :=
  pvHarvestedPower i_D G_sh I_ph v / (I_ph * V_oc)

/-- Supporting tangent differential conductance of a Shockley drift-diffusion p-n junction
    `shockleyCurrent Is vt_inv exp` at bias `v`:
    `g_D_tan(v) = Is * vt_inv * exp (v * vt_inv)`. -/
def shockleyTangentConductance (Is vt_inv : F) (exp : F → F) (v : F) : F :=
  Is * vt_inv * exp (v * vt_inv)

/-- Total thermalization plus non-radiative recombination heat rejected into the solar cell
    lattice bath at temperature `T_cell` upon net absorption of `dN` photons of energy `E_ph`
    delivering external charge `q_e * dN` at terminal voltage `v`:
    `Q_cell = (E_ph - q_e * v) * dN + Q_nonrad`. -/
def pvOptoCellHeat (E_ph q_e v dN Q_nonrad : F) : F :=
  (E_ph - q_e * v) * dN + Q_nonrad

/-- Total optoelectronic universe entropy production across the cell thermal bath (`T_cell`)
    and solar radiation reservoir (`T_sun`) for net absorption of `dN` photons of energy `E_ph`:
    `dS_opt = Q_cell / T_cell - (E_ph * dN) / T_sun`. -/
def pvOptoEntropyProd (E_ph q_e v dN Q_nonrad T_cell T_sun : F) : F :=
  pvOptoCellHeat E_ph q_e v dN Q_nonrad / T_cell - (E_ph * dN) / T_sun

private theorem m41_zero_sub (a : F) : (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem m41_sub_sub_eq_add_sub (a b c : F) : a - (b - c) = (a + c) - b := by
  rw [sub_eq_add_neg a (b - c), neg_sub, sub_eq_add_neg c b, ← add_assoc, ← sub_eq_add_neg]

private theorem m41_sub_sub_sub_cancel_left (a b c : F) : (a - b) - (a - c) = c - b := by
  calc (a - b) - (a - c)
    _ = (a + (-b)) + (-(a + (-c))) := by
        rw [sub_eq_add_neg a b, sub_eq_add_neg a c, sub_eq_add_neg]
    _ = (a + (-b)) + ((-a) + c) := by rw [neg_add, neg_neg]
    _ = (a + (-a)) + ((-b) + c) := add_add_add_comm a (-b) (-a) c
    _ = 0 + (c + (-b)) := by rw [add_neg_cancel a, add_comm (-b) c]
    _ = c - b := by rw [zero_add, ← sub_eq_add_neg]

private theorem m41_add_lt_add_of_lt_of_le {a b c d : F} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d := by
  have h1 : a + c < b + c := by
    rw [add_comm a c, add_comm b c]
    exact OrderedField.add_lt_add_left hab c
  cases (le_iff_lt_or_eq c d).mp hcd with
  | inl hlt =>
    exact OrderedField.lt_trans h1 (OrderedField.add_lt_add_left hlt b)
  | inr heq =>
    rw [← heq]
    exact h1

private theorem m41_add_lt_add_of_le_of_lt {a b c d : F} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d := by
  rw [add_comm a c, add_comm b d]
  exact m41_add_lt_add_of_lt_of_le hcd hab

private theorem m41_neg_lt_zero_of_pos {a : F} (ha : (0 : F) < a) : -a < 0 := by
  have h := OrderedField.add_lt_add_left ha (-a)
  rw [add_zero, neg_add_cancel] at h
  exact h

theorem m41_neg_nonpos_of_nonneg {a : F} (ha : (0 : F) ≤ a) : -a ≤ 0 := by
  have h := hyst_neg_le_neg ha
  rw [neg_zero] at h
  exact h

private theorem m41_mul_neg_of_neg_of_pos {a b : F} (ha : a < 0) (hb : (0 : F) < b) :
    a * b < 0 := by
  have hpos : (0 : F) < (-a) * b := OrderedField.mul_pos (neg_pos_of_neg ha) hb
  rw [neg_mul] at hpos
  have hlt := m41_neg_lt_zero_of_pos hpos
  rw [neg_neg] at hlt
  exact hlt

private theorem m41_mul_neg_of_pos_of_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) :
    a * b < 0 := by
  rw [mul_comm]
  exact m41_mul_neg_of_neg_of_pos hb ha

private theorem m41_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m41_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m41_mul_le_mul_of_nonneg_left hab hc

private theorem m41_pos_of_mul_pos_left {a b : F} (hab : (0 : F) < a * b) (ha : (0 : F) < a) :
    (0 : F) < b := by
  have hinv : (0 : F) < inv a := inv_pos ha
  have hm : (0 : F) < inv a * (a * b) := OrderedField.mul_pos hinv hab
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul] at hm
  exact hm

theorem m41_nonneg_of_mul_nonneg_right {a b : F} (hab : (0 : F) ≤ a * b) (hb : (0 : F) < b) :
    (0 : F) ≤ a := by
  have hinv : (0 : F) ≤ inv b := le_of_lt (inv_pos hb)
  have hm : (0 : F) ≤ (a * b) * inv b := mul_nonneg hab hinv
  rw [mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one] at hm
  exact hm

private theorem m41_le_div_iff_mul_le {a b c : F} (hc : (0 : F) < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := m41_mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel b hc_ne] at hm
    exact hm
  · intro h
    have hm := m41_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel hc_ne, mul_one, ← div_eq_mul_inv] at hm
    exact hm

private theorem m41_div_lt_iff_lt_mul {a b c : F} (hc : (0 : F) < c) :
    a / c < b ↔ a < b * c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel a hc_ne] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc, mul_inv_cancel hc_ne, mul_one, ← div_eq_mul_inv] at hm
    exact hm

private theorem m41_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m41_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m41_half_add_half (u : F) : u / 2 + u / 2 = u := by
  apply eq_of_mul_right_cancel two_ne_zero
  calc (u / 2 + u / 2) * 2
    _ = (u / 2) * 2 + (u / 2) * 2 := add_mul _ _ 2
    _ = u + u := by rw [div_mul_cancel u two_ne_zero]
    _ = u * 1 + u * 1 := by rw [mul_one]
    _ = u * (1 + 1) := (mul_add u 1 1).symm
    _ = u * 2 := rfl

theorem m41_exp_pos_of_hom {exp : F → F}
    (h_zero : exp 0 = 1) (h_add : ∀ a b : F, exp (a + b) = exp a * exp b) (u : F) :
    (0 : F) < exp u := by
  have h_prod_one : exp (u / 2) * exp (-(u / 2)) = 1 := by
    rw [← h_add (u / 2) (-(u / 2)), add_neg_cancel, h_zero]
  have h_half_ne : exp (u / 2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_prod_one
    exact ne_of_gt OrderedField.zero_lt_one h_prod_one.symm
  have h_sq : exp u = sq (exp (u / 2)) := by
    unfold sq
    rw [← h_add (u / 2) (u / 2), m41_half_add_half]
  rw [h_sq]
  exact sq_pos_of_ne_zero h_half_ne

theorem m41_pvLoadCurrent_diff (i_D : F → F) (G_sh I_ph v1 v2 : F) :
    pvLoadCurrent i_D G_sh I_ph v1 - pvLoadCurrent i_D G_sh I_ph v2 =
      (i_D v2 - i_D v1) + G_sh * (v2 - v1) := by
  unfold pvLoadCurrent
  calc (I_ph - (i_D v1 + G_sh * v1)) - (I_ph - (i_D v2 + G_sh * v2))
    _ = (i_D v2 + G_sh * v2) - (i_D v1 + G_sh * v1) :=
        m41_sub_sub_sub_cancel_left I_ph (i_D v1 + G_sh * v1) (i_D v2 + G_sh * v2)
    _ = (i_D v2 - i_D v1) + (G_sh * v2 - G_sh * v1) :=
        (sub_add_sub_comm (i_D v2) (i_D v1) (G_sh * v2) (G_sh * v1)).symm
    _ = (i_D v2 - i_D v1) + G_sh * (v2 - v1) := by rw [← mul_sub]

/-- **Theorem 41.1 (`emergent_dark_photodiode_zero_harvesting`)**:
    **Dark Zero-Harvesting Passivity Theorem**: For any drift-diffusion p-n junction
    `IsDriftDiffusionDiode i_D` with shunt leakage conductance `0 ≤ G_sh`, in the absence of
    illumination (`I_ph = 0`), harvested electrical power vanishes at `v = 0`, satisfies
    `pvHarvestedPower i_D G_sh 0 v ≤ 0` for all `v : F`, and is strictly negative
    (`pvHarvestedPower i_D G_sh 0 v < 0`) for every non-zero bias `v ≠ 0`. No unilluminated
    isothermal p-n junction can ever harvest electrical power. -/
theorem emergent_dark_photodiode_zero_harvesting {i_D : F → F} {G_sh : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) :
    pvHarvestedPower i_D G_sh 0 0 = 0 ∧
    (∀ v : F, pvHarvestedPower i_D G_sh 0 v ≤ 0) ∧
    (∀ v : F, v ≠ 0 → pvHarvestedPower i_D G_sh 0 v < 0) := by
  have h_dark_id : ∀ v : F, pvHarvestedPower i_D G_sh 0 v = -(v * i_D v + G_sh * sq v) := by
    intro v
    unfold pvHarvestedPower pvLoadCurrent sq
    calc v * (0 - (i_D v + G_sh * v))
      _ = v * (-(i_D v + G_sh * v)) := by rw [m41_zero_sub]
      _ = -(v * (i_D v + G_sh * v)) := mul_neg v _
      _ = -(v * i_D v + v * (G_sh * v)) := by rw [mul_add]
      _ = -(v * i_D v + G_sh * (v * v)) := by
          rw [← mul_assoc v G_sh v, mul_comm v G_sh, mul_assoc G_sh v v]
  refine ⟨?_, ?_, ?_⟩
  · unfold pvHarvestedPower
    exact zero_mul _
  · intro v
    rw [h_dark_id v]
    exact m41_neg_nonpos_of_nonneg (add_nonneg (diode_nonneg_power hd v) (mul_nonneg hG (sq_nonneg v)))
  · intro v hv
    rw [h_dark_id v]
    exact m41_neg_lt_zero_of_pos
      (add_pos_of_pos_of_nonneg (diode_strict_pos_power hd hv) (mul_nonneg hG (sq_nonneg v)))

/-- **Theorem 41.2 (`emergent_pv_load_current_strict_anti`)**:
    For any `IsDriftDiffusionDiode i_D` and shunt conductance `0 ≤ G_sh`, the photovoltaic
    terminal load current `pvLoadCurrent i_D G_sh I_ph` is strictly decreasing with voltage
    (`v1 < v2 → pvLoadCurrent i_D G_sh I_ph v2 < pvLoadCurrent i_D G_sh I_ph v1`) and equals
    the photocurrent `I_ph` at short-circuit (`v = 0`). -/
theorem emergent_pv_load_current_strict_anti {i_D : F → F} {G_sh : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (I_ph : F) :
    pvLoadCurrent i_D G_sh I_ph 0 = I_ph ∧
    (∀ v1 v2 : F, v1 < v2 → pvLoadCurrent i_D G_sh I_ph v2 < pvLoadCurrent i_D G_sh I_ph v1) := by
  refine ⟨?_, ?_⟩
  · unfold pvLoadCurrent
    rw [hd.zero_bias, mul_zero, add_zero, sub_zero]
  · intro v1 v2 hlt
    apply lt_of_sub_pos
    rw [m41_pvLoadCurrent_diff]
    have h_diode : (0 : F) < i_D v2 - i_D v1 := sub_pos_of_lt (hd.strict_mono v1 v2 hlt)
    have h_shunt : (0 : F) ≤ G_sh * (v2 - v1) := mul_nonneg hG (le_of_lt (sub_pos_of_lt hlt))
    exact add_pos_of_pos_of_nonneg h_diode h_shunt

/-- **Theorem 41.3 (`emergent_pv_voc_pos_and_unique`)**:
    **Short-Circuit Current, Strict Monotonicity, & Open-Circuit Voltage Positivity/Uniqueness**:
    For any illuminated drift-diffusion p-n junction (`IsDriftDiffusionDiode i_D`, `0 ≤ G_sh`,
    `0 < I_ph`), short-circuit current satisfies `pvLoadCurrent i_D G_sh I_ph 0 = I_ph > 0`,
    load current is strictly decreasing, and any open-circuit voltage `V_oc` satisfying
    `pvLoadCurrent i_D G_sh I_ph V_oc = 0` is strictly positive (`0 < V_oc`) and globally unique. -/
theorem emergent_pv_voc_pos_and_unique {i_D : F → F} {G_sh I_ph V_oc : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (hIph : (0 : F) < I_ph)
    (hVoc : pvLoadCurrent i_D G_sh I_ph V_oc = 0) :
    pvLoadCurrent i_D G_sh I_ph 0 = I_ph ∧
    (0 : F) < pvLoadCurrent i_D G_sh I_ph 0 ∧
    (∀ v1 v2 : F, v1 < v2 → pvLoadCurrent i_D G_sh I_ph v2 < pvLoadCurrent i_D G_sh I_ph v1) ∧
    (0 : F) < V_oc ∧
    (∀ V_oc' : F, pvLoadCurrent i_D G_sh I_ph V_oc' = 0 → V_oc' = V_oc) := by
  have h_base := emergent_pv_load_current_strict_anti hd hG I_ph
  have h_sc : pvLoadCurrent i_D G_sh I_ph 0 = I_ph := h_base.1
  have h_anti := h_base.2
  have h_sc_pos : (0 : F) < pvLoadCurrent i_D G_sh I_ph 0 := by
    rw [h_sc]
    exact hIph
  have h_voc_pos : (0 : F) < V_oc := by
    cases OrderedField.lt_trichotomy 0 V_oc with
    | inl hpos => exact hpos
    | inr hrest =>
      cases hrest with
      | inl heq =>
        have h0 : I_ph = 0 :=
          h_sc.symm.trans ((congrArg (pvLoadCurrent i_D G_sh I_ph) heq).trans hVoc)
        rw [h0] at hIph
        exact False.elim (OrderedField.lt_irrefl 0 hIph)
      | inr hneg =>
        have h_lt : pvLoadCurrent i_D G_sh I_ph 0 < pvLoadCurrent i_D G_sh I_ph V_oc :=
          h_anti V_oc 0 hneg
        rw [h_sc, hVoc] at h_lt
        exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans hIph h_lt))
  have h_unique : ∀ V_oc' : F, pvLoadCurrent i_D G_sh I_ph V_oc' = 0 → V_oc' = V_oc := by
    intro V_oc' hVoc'
    cases OrderedField.lt_trichotomy V_oc' V_oc with
    | inl hlt =>
      have hc := h_anti V_oc' V_oc hlt
      rw [hVoc, hVoc'] at hc
      exact False.elim (OrderedField.lt_irrefl 0 hc)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hc := h_anti V_oc V_oc' hgt
        rw [hVoc, hVoc'] at hc
        exact False.elim (OrderedField.lt_irrefl 0 hc)
  exact ⟨h_sc, h_sc_pos, h_anti, h_voc_pos, h_unique⟩

/-- **Theorem 41.4 (`emergent_pv_active_power_quadrant_iff`)**:
    **Exact Optoelectronic Three-Regime Operating Quadrant & Active Power Window**:
    Given an illuminated p-n junction (`IsDriftDiffusionDiode i_D`, `0 ≤ G_sh`, `0 < I_ph`) with
    open-circuit voltage `pvLoadCurrent i_D G_sh I_ph V_oc = 0`:
    1. **Active Photovoltaic Power-Harvesting Window**: `0 < pvHarvestedPower i_D G_sh I_ph v`
       holds if and only if `0 < v ∧ v < V_oc`; throughout `0 < v < V_oc`, load current satisfies
       `0 < pvLoadCurrent i_D G_sh I_ph v < I_ph` and harvested power strictly obeys the
       rectangular Fill-Factor `< 1` bound `0 < pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc`.
    2. **Photodetector (`v < 0`) & Electroluminescent LED (`V_oc < v`) Power-Consuming Regimes**:
       `pvHarvestedPower i_D G_sh I_ph v < 0` holds if and only if `v < 0 ∨ V_oc < v`.
    3. **Short-Circuit / Open-Circuit Zero-Power Boundaries**:
       `pvHarvestedPower i_D G_sh I_ph v = 0` holds if and only if `v = 0 ∨ v = V_oc`. -/
theorem emergent_pv_active_power_quadrant_iff {i_D : F → F} {G_sh I_ph V_oc : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (hIph : (0 : F) < I_ph)
    (hVoc : pvLoadCurrent i_D G_sh I_ph V_oc = 0) (v : F) :
    ((0 : F) < pvHarvestedPower i_D G_sh I_ph v ↔ ((0 : F) < v ∧ v < V_oc)) ∧
    (((0 : F) < v ∧ v < V_oc) →
      (0 : F) < pvLoadCurrent i_D G_sh I_ph v ∧
      pvLoadCurrent i_D G_sh I_ph v < I_ph ∧
      (0 : F) < pvHarvestedPower i_D G_sh I_ph v ∧
      pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc) ∧
    (pvHarvestedPower i_D G_sh I_ph v < 0 ↔ (v < 0 ∨ V_oc < v)) ∧
    (pvHarvestedPower i_D G_sh I_ph v = 0 ↔ (v = 0 ∨ v = V_oc)) := by
  have h_voc_info := emergent_pv_voc_pos_and_unique hd hG hIph hVoc
  have h_sc : pvLoadCurrent i_D G_sh I_ph 0 = I_ph := h_voc_info.1
  have h_anti := h_voc_info.2.2.1
  have h_voc_pos : (0 : F) < V_oc := h_voc_info.2.2.2.1
  have h_window :
      ((0 : F) < v ∧ v < V_oc) →
        (0 : F) < pvLoadCurrent i_D G_sh I_ph v ∧
        pvLoadCurrent i_D G_sh I_ph v < I_ph ∧
        (0 : F) < pvHarvestedPower i_D G_sh I_ph v ∧
        pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc := by
    intro hw
    have hv_pos : (0 : F) < v := hw.1
    have hv_lt : v < V_oc := hw.2
    have hi_pos : (0 : F) < pvLoadCurrent i_D G_sh I_ph v := by
      have h_lt := h_anti v V_oc hv_lt
      rw [hVoc] at h_lt
      exact h_lt
    have hi_lt : pvLoadCurrent i_D G_sh I_ph v < I_ph := by
      have h_lt := h_anti 0 v hv_pos
      rw [h_sc] at h_lt
      exact h_lt
    have hp_pos : (0 : F) < pvHarvestedPower i_D G_sh I_ph v :=
      OrderedField.mul_pos hv_pos hi_pos
    have hp_lt1 : v * pvLoadCurrent i_D G_sh I_ph v < v * I_ph :=
      mul_lt_mul_of_pos_left hi_lt hv_pos
    have hp_lt2 : v * I_ph < V_oc * I_ph :=
      mul_lt_mul_of_pos_right hv_lt hIph
    have hp_rect : pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc := by
      unfold pvHarvestedPower
      rw [mul_comm I_ph V_oc]
      exact OrderedField.lt_trans hp_lt1 hp_lt2
    exact ⟨hi_pos, hi_lt, hp_pos, hp_rect⟩
  have h_neg_regime : (v < 0 ∨ V_oc < v) → pvHarvestedPower i_D G_sh I_ph v < 0 := by
    intro h_out
    unfold pvHarvestedPower
    cases h_out with
    | inl hv_neg =>
      have hi_gt_sc : I_ph < pvLoadCurrent i_D G_sh I_ph v := by
        have h_lt := h_anti v 0 hv_neg
        rw [h_sc] at h_lt
        exact h_lt
      exact m41_mul_neg_of_neg_of_pos hv_neg (OrderedField.lt_trans hIph hi_gt_sc)
    | inr hv_above =>
      have hi_neg : pvLoadCurrent i_D G_sh I_ph v < 0 := by
        have h_lt := h_anti V_oc v hv_above
        rw [hVoc] at h_lt
        exact h_lt
      exact m41_mul_neg_of_pos_of_neg (OrderedField.lt_trans h_voc_pos hv_above) hi_neg
  have h_zero_regime : (v = 0 ∨ v = V_oc) → pvHarvestedPower i_D G_sh I_ph v = 0 := by
    intro hz
    unfold pvHarvestedPower
    cases hz with
    | inl hv0 =>
      rw [hv0, zero_mul]
    | inr hv_oc =>
      rw [hv_oc, hVoc, mul_zero]
  refine ⟨⟨?_, fun hw => (h_window hw).2.2.1⟩, h_window, ⟨?_, h_neg_regime⟩, ⟨?_, h_zero_regime⟩⟩
  · intro hp_pos
    cases OrderedField.lt_trichotomy 0 v with
    | inl hv_pos =>
      cases OrderedField.lt_trichotomy v V_oc with
      | inl hv_lt => exact ⟨hv_pos, hv_lt⟩
      | inr hrest =>
        cases hrest with
        | inl heq =>
          have hz := h_zero_regime (Or.inr heq)
          rw [hz] at hp_pos
          exact False.elim (OrderedField.lt_irrefl (0 : F) hp_pos)
        | inr hgt =>
          have hn := h_neg_regime (Or.inr hgt)
          exact False.elim (OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hp_pos hn))
    | inr hrest =>
      cases hrest with
      | inl heq =>
        have hz := h_zero_regime (Or.inl heq.symm)
        rw [hz] at hp_pos
        exact False.elim (OrderedField.lt_irrefl (0 : F) hp_pos)
      | inr hv_neg =>
        have hn := h_neg_regime (Or.inl hv_neg)
        exact False.elim (OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hp_pos hn))
  · intro hp_neg
    cases OrderedField.lt_trichotomy v 0 with
    | inl hv_neg => exact Or.inl hv_neg
    | inr hrest =>
      cases hrest with
      | inl heq =>
        have hz := h_zero_regime (Or.inl heq)
        rw [hz] at hp_neg
        exact False.elim (OrderedField.lt_irrefl (0 : F) hp_neg)
      | inr hv_pos =>
        cases OrderedField.lt_trichotomy V_oc v with
        | inl hv_above => exact Or.inr hv_above
        | inr hrest2 =>
          cases hrest2 with
          | inl heq =>
            have hz := h_zero_regime (Or.inr heq.symm)
            rw [hz] at hp_neg
            exact False.elim (OrderedField.lt_irrefl (0 : F) hp_neg)
          | inr hv_lt =>
            have hp_pos := (h_window ⟨hv_pos, hv_lt⟩).2.2.1
            exact False.elim (OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hp_pos hp_neg))
  · intro hp_zero
    cases OrderedField.lt_trichotomy v 0 with
    | inl hv_neg =>
      have hn := h_neg_regime (Or.inl hv_neg)
      rw [hp_zero] at hn
      exact False.elim (OrderedField.lt_irrefl (0 : F) hn)
    | inr hrest =>
      cases hrest with
      | inl heq => exact Or.inl heq
      | inr hv_pos =>
        cases OrderedField.lt_trichotomy v V_oc with
        | inl hv_lt =>
          have hp_pos := (h_window ⟨hv_pos, hv_lt⟩).2.2.1
          rw [hp_zero] at hp_pos
          exact False.elim (OrderedField.lt_irrefl (0 : F) hp_pos)
        | inr hrest2 =>
          cases hrest2 with
          | inl heq => exact Or.inr heq
          | inr hv_above =>
            have hn := h_neg_regime (Or.inr hv_above)
            rw [hp_zero] at hn
            exact False.elim (OrderedField.lt_irrefl (0 : F) hn)

/-- **Theorem 41.5 (`emergent_pv_fill_factor_strictly_lt_one`)**:
    **Universal Strict Fill-Factor `< 1` Bound**: For any illuminated drift-diffusion solar cell
    (`IsDriftDiffusionDiode i_D`, `0 ≤ G_sh`, `0 < I_ph`, `pvLoadCurrent i_D G_sh I_ph V_oc = 0`),
    at **every** terminal bias `v : F` (including any Maximum Power Point `v_mpp`), harvested
    power strictly obeys `pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc` and the dimensionless
    Fill Factor strictly satisfies `pvFillFactor i_D G_sh I_ph V_oc v < 1` (with `0 < FF(v)`
    iff `0 < v ∧ v < V_oc`). -/
theorem emergent_pv_fill_factor_strictly_lt_one {i_D : F → F} {G_sh I_ph V_oc : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (hIph : (0 : F) < I_ph)
    (hVoc : pvLoadCurrent i_D G_sh I_ph V_oc = 0) (v : F) :
    pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc ∧
    pvFillFactor i_D G_sh I_ph V_oc v < 1 ∧
    ((0 : F) < pvFillFactor i_D G_sh I_ph V_oc v ↔ ((0 : F) < v ∧ v < V_oc)) := by
  have h_voc_pos : (0 : F) < V_oc :=
    (emergent_pv_voc_pos_and_unique hd hG hIph hVoc).2.2.2.1
  have h_rect_pos : (0 : F) < I_ph * V_oc := OrderedField.mul_pos hIph h_voc_pos
  have h_quad := emergent_pv_active_power_quadrant_iff hd hG hIph hVoc v
  have hp_lt_rect : pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc := by
    cases OrderedField.lt_trichotomy 0 (pvHarvestedPower i_D G_sh I_ph v) with
    | inl hp_pos =>
      exact (h_quad.2.1 (h_quad.1.mp hp_pos)).2.2.2
    | inr hrest =>
      cases hrest with
      | inl hp_eq =>
        rw [← hp_eq]
        exact h_rect_pos
      | inr hp_neg =>
        exact OrderedField.lt_trans hp_neg h_rect_pos
  have h_ff_lt : pvFillFactor i_D G_sh I_ph V_oc v < 1 := by
    unfold pvFillFactor
    apply (m41_div_lt_iff_lt_mul h_rect_pos).mpr
    rw [one_mul]
    exact hp_lt_rect
  have h_ff_pos_iff : (0 : F) < pvFillFactor i_D G_sh I_ph V_oc v ↔ ((0 : F) < v ∧ v < V_oc) := by
    constructor
    · intro hff
      unfold pvFillFactor at hff
      have hm := mul_lt_mul_of_pos_right hff h_rect_pos
      rw [zero_mul, div_mul_cancel _ (ne_of_gt h_rect_pos)] at hm
      exact h_quad.1.mp hm
    · intro hw
      unfold pvFillFactor
      exact div_pos (h_quad.1.mpr hw) h_rect_pos
  exact ⟨hp_lt_rect, h_ff_lt, h_ff_pos_iff⟩

/-- **Theorem 41.6 (`emergent_pv_mpp_bregman_quadratic_identity`)**:
    **Exact Non-Calculus MPP Bregman-Quadratic Power Deficit Identity**:
    Whenever a candidate bias `v_mpp` satisfies the Incremental Conductance Law
    `pvLoadCurrent i_D G_sh I_ph v_mpp = v_mpp * (g_D_tan + G_sh)`, the harvested power gap
    against ANY bias `v : F` decomposes identically (zero derivatives assumed!) into an exact
    quadratic ohmic loss plus `v` times the diode tangent-chord excess:
    `P_harv(v_mpp) - P_harv(v) = (g_D_tan + G_sh) * (v - v_mpp)² + v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan)`. -/
theorem emergent_pv_mpp_bregman_quadratic_identity
    (i_D : F → F) (G_sh I_ph v_mpp g_D_tan v : F)
    (h_inc_cond : pvLoadCurrent i_D G_sh I_ph v_mpp = v_mpp * (g_D_tan + G_sh)) :
    pvHarvestedPower i_D G_sh I_ph v_mpp - pvHarvestedPower i_D G_sh I_ph v =
      (g_D_tan + G_sh) * sq (v - v_mpp) +
      v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) := by
  have h_diff_split :
      pvLoadCurrent i_D G_sh I_ph v_mpp - pvLoadCurrent i_D G_sh I_ph v =
        ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) + (v - v_mpp) * (g_D_tan + G_sh) := by
    rw [m41_pvLoadCurrent_diff, mul_add (v - v_mpp) g_D_tan G_sh,
        ← add_assoc ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan),
        sub_add_cancel, mul_comm (v - v_mpp) G_sh]
  have h_quad_combine : ∀ G_tot : F,
      (v_mpp - v) * (v_mpp * G_tot) + v * ((v - v_mpp) * G_tot) = G_tot * sq (v - v_mpp) := by
    intro G_tot
    unfold sq
    calc (v_mpp - v) * (v_mpp * G_tot) + v * ((v - v_mpp) * G_tot)
      _ = (-(v - v_mpp)) * (v_mpp * G_tot) + v * ((v - v_mpp) * G_tot) := by
          rw [neg_sub v v_mpp]
      _ = v * ((v - v_mpp) * G_tot) - (v - v_mpp) * (v_mpp * G_tot) := by
          rw [neg_mul, add_comm, ← sub_eq_add_neg]
      _ = (G_tot * (v - v_mpp)) * v - (G_tot * (v - v_mpp)) * v_mpp := by
          rw [mul_comm (v - v_mpp) G_tot, mul_comm v (G_tot * (v - v_mpp)),
              ← mul_assoc (v - v_mpp) v_mpp G_tot, mul_comm ((v - v_mpp) * v_mpp) G_tot,
              mul_assoc G_tot (v - v_mpp) v_mpp]
      _ = (G_tot * (v - v_mpp)) * (v - v_mpp) := (mul_sub _ v v_mpp).symm
      _ = G_tot * ((v - v_mpp) * (v - v_mpp)) := mul_assoc G_tot _ _
  unfold pvHarvestedPower
  calc v_mpp * pvLoadCurrent i_D G_sh I_ph v_mpp - v * pvLoadCurrent i_D G_sh I_ph v
    _ = (v_mpp * pvLoadCurrent i_D G_sh I_ph v_mpp - v * pvLoadCurrent i_D G_sh I_ph v_mpp) +
          (v * pvLoadCurrent i_D G_sh I_ph v_mpp - v * pvLoadCurrent i_D G_sh I_ph v) :=
        (sub_add_sub_cancel _ _ _).symm
    _ = (v_mpp - v) * pvLoadCurrent i_D G_sh I_ph v_mpp +
          v * (pvLoadCurrent i_D G_sh I_ph v_mpp - pvLoadCurrent i_D G_sh I_ph v) := by
        rw [← sub_mul, ← mul_sub]
    _ = (v_mpp - v) * (v_mpp * (g_D_tan + G_sh)) +
          v * (((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) + (v - v_mpp) * (g_D_tan + G_sh)) := by
        rw [h_diff_split, h_inc_cond]
    _ = (v_mpp - v) * (v_mpp * (g_D_tan + G_sh)) +
          (v * ((v - v_mpp) * (g_D_tan + G_sh)) +
            v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan)) := by
        rw [mul_add v ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) ((v - v_mpp) * (g_D_tan + G_sh)),
            add_comm (v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan))]
    _ = ((v_mpp - v) * (v_mpp * (g_D_tan + G_sh)) + v * ((v - v_mpp) * (g_D_tan + G_sh))) +
          v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) :=
        (add_assoc _ _ _).symm
    _ = (g_D_tan + G_sh) * sq (v - v_mpp) +
          v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) := by
        rw [h_quad_combine (g_D_tan + G_sh)]

/-- **Theorem 41.7 (`emergent_pv_mpp_incremental_conductance_bound`)**:
    **Maximum Power Point (MPP) Secant & Incremental Conductance Global Optimality Theorem**:
    For any drift-diffusion p-n junction (`IsDriftDiffusionDiode i_D`) with shunt conductance
    `0 ≤ G_sh`, if `0 < v_mpp` has a supporting convex diode tangent `g_D_tan` satisfying
    `∀ v : F, (v - v_mpp) * g_D_tan ≤ i_D v - i_D v_mpp` and satisfies the classic MPPT
    Incremental Conductance Law `pvLoadCurrent i_D G_sh I_ph v_mpp = v_mpp * (g_D_tan + G_sh)`:
    1. `0 < g_D_tan`, `0 < I_ph`, and `0 < pvHarvestedPower i_D G_sh I_ph v_mpp` emerge automatically;
    2. For **ALL** biases `v : F` (forward AND reverse!),
       `pvHarvestedPower i_D G_sh I_ph v ≤ pvHarvestedPower i_D G_sh I_ph v_mpp`;
    3. For **ALL** `v ≠ v_mpp` in `F`,
       `pvHarvestedPower i_D G_sh I_ph v < pvHarvestedPower i_D G_sh I_ph v_mpp`
       (unique global maximum solar power proved algebraically without calculus!). -/
theorem emergent_pv_mpp_incremental_conductance_bound
    {i_D : F → F} {G_sh I_ph v_mpp g_D_tan : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh)
    (h_vmpp_pos : (0 : F) < v_mpp)
    (h_convex_at : ∀ v : F, (v - v_mpp) * g_D_tan ≤ i_D v - i_D v_mpp)
    (h_inc_cond : pvLoadCurrent i_D G_sh I_ph v_mpp = v_mpp * (g_D_tan + G_sh)) :
    (0 : F) < g_D_tan ∧
    (0 : F) < I_ph ∧
    (0 : F) < pvHarvestedPower i_D G_sh I_ph v_mpp ∧
    (∀ v : F, pvHarvestedPower i_D G_sh I_ph v ≤ pvHarvestedPower i_D G_sh I_ph v_mpp) ∧
    (∀ v : F, v ≠ v_mpp → pvHarvestedPower i_D G_sh I_ph v < pvHarvestedPower i_D G_sh I_ph v_mpp) := by
  have h_id_pos : (0 : F) < i_D v_mpp := by
    rw [← hd.zero_bias]
    exact hd.strict_mono 0 v_mpp h_vmpp_pos
  have h_at_zero : (0 - v_mpp) * g_D_tan ≤ i_D 0 - i_D v_mpp := h_convex_at 0
  rw [m41_zero_sub, hd.zero_bias, m41_zero_sub, neg_mul] at h_at_zero
  have h_vg_ge : i_D v_mpp ≤ v_mpp * g_D_tan := by
    have hn := hyst_neg_le_neg h_at_zero
    rw [neg_neg, neg_neg] at hn
    exact hn
  have h_vg_pos : (0 : F) < v_mpp * g_D_tan := by
    cases (le_iff_lt_or_eq (i_D v_mpp) (v_mpp * g_D_tan)).mp h_vg_ge with
    | inl hlt => exact OrderedField.lt_trans h_id_pos hlt
    | inr heq =>
      rw [← heq]
      exact h_id_pos
  have hg_pos : (0 : F) < g_D_tan := m41_pos_of_mul_pos_left h_vg_pos h_vmpp_pos
  have hGtot_pos : (0 : F) < g_D_tan + G_sh := add_pos_of_pos_of_nonneg hg_pos hG
  have him_pos : (0 : F) < pvLoadCurrent i_D G_sh I_ph v_mpp := by
    rw [h_inc_cond]
    exact OrderedField.mul_pos h_vmpp_pos hGtot_pos
  have hPm_pos : (0 : F) < pvHarvestedPower i_D G_sh I_ph v_mpp :=
    OrderedField.mul_pos h_vmpp_pos him_pos
  have hIph_split :
      I_ph = pvLoadCurrent i_D G_sh I_ph v_mpp + (i_D v_mpp + G_sh * v_mpp) := by
    unfold pvLoadCurrent
    exact (sub_add_cancel I_ph (i_D v_mpp + G_sh * v_mpp)).symm
  have hIph_pos : (0 : F) < I_ph := by
    rw [hIph_split]
    exact add_pos him_pos
      (add_pos_of_pos_of_nonneg h_id_pos (mul_nonneg hG (le_of_lt h_vmpp_pos)))
  have h_strict :
      ∀ v : F, v ≠ v_mpp →
        pvHarvestedPower i_D G_sh I_ph v < pvHarvestedPower i_D G_sh I_ph v_mpp := by
    intro v hne
    cases OrderedField.lt_trichotomy v 0 with
    | inl hv_neg =>
      have h_anti := emergent_pv_load_current_strict_anti hd hG I_ph
      have hi_gt : I_ph < pvLoadCurrent i_D G_sh I_ph v := by
        have h_lt := h_anti.2 v 0 hv_neg
        rw [h_anti.1] at h_lt
        exact h_lt
      have hp_neg : pvHarvestedPower i_D G_sh I_ph v < 0 :=
        m41_mul_neg_of_neg_of_pos hv_neg (OrderedField.lt_trans hIph_pos hi_gt)
      exact OrderedField.lt_trans hp_neg hPm_pos
    | inr hrest =>
      have hv_nonneg : (0 : F) ≤ v := by
        cases hrest with
        | inl heq =>
          rw [heq]
          exact le_refl 0
        | inr hgt => exact le_of_lt hgt
      apply lt_of_sub_pos
      rw [emergent_pv_mpp_bregman_quadratic_identity i_D G_sh I_ph v_mpp g_D_tan v h_inc_cond]
      have h_dv_ne : v - v_mpp ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
      have h_quad_pos : (0 : F) < (g_D_tan + G_sh) * sq (v - v_mpp) :=
        OrderedField.mul_pos hGtot_pos (sq_pos_of_ne_zero h_dv_ne)
      have h_breg_nn : (0 : F) ≤ v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) :=
        mul_nonneg hv_nonneg (hyst_sub_nonneg_iff.mpr (h_convex_at v))
      exact add_pos_of_pos_of_nonneg h_quad_pos h_breg_nn
  have h_le :
      ∀ v : F, pvHarvestedPower i_D G_sh I_ph v ≤ pvHarvestedPower i_D G_sh I_ph v_mpp := by
    intro v
    cases OrderedField.lt_trichotomy v v_mpp with
    | inl hlt =>
      have hne : v ≠ v_mpp := fun heq => OrderedField.lt_irrefl v_mpp (heq ▸ hlt)
      exact le_of_lt (h_strict v hne)
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq]
        exact le_refl _
      | inr hgt =>
        exact le_of_lt (h_strict v (ne_of_gt hgt))
  exact ⟨hg_pos, hIph_pos, hPm_pos, h_le, h_strict⟩

/-- **Theorem 41.8 (`emergent_pv_mpp_global_uniqueness`)**:
    Any two positive operating biases `v_mpp1, v_mpp2 > 0` satisfying the Incremental Conductance
    Law with supporting convex diode tangents `g_D1, g_D2` coincide identically (`v_mpp1 = v_mpp2`). -/
theorem emergent_pv_mpp_global_uniqueness
    {i_D : F → F} {G_sh I_ph v_mpp1 v_mpp2 g_D1 g_D2 : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh)
    (hv1 : (0 : F) < v_mpp1)
    (hc1 : ∀ v : F, (v - v_mpp1) * g_D1 ≤ i_D v - i_D v_mpp1)
    (hi1 : pvLoadCurrent i_D G_sh I_ph v_mpp1 = v_mpp1 * (g_D1 + G_sh))
    (hv2 : (0 : F) < v_mpp2)
    (hc2 : ∀ v : F, (v - v_mpp2) * g_D2 ≤ i_D v - i_D v_mpp2)
    (hi2 : pvLoadCurrent i_D G_sh I_ph v_mpp2 = v_mpp2 * (g_D2 + G_sh)) :
    v_mpp1 = v_mpp2 := by
  have hm1 := (emergent_pv_mpp_incremental_conductance_bound hd hG hv1 hc1 hi1).2.2.2.2
  have hm2 := (emergent_pv_mpp_incremental_conductance_bound hd hG hv2 hc2 hi2).2.2.2.2
  cases OrderedField.lt_trichotomy v_mpp1 v_mpp2 with
  | inl hlt =>
    have hne12 : v_mpp1 ≠ v_mpp2 := fun heq => OrderedField.lt_irrefl v_mpp2 (heq ▸ hlt)
    have hne21 : v_mpp2 ≠ v_mpp1 := fun heq => hne12 heq.symm
    exact False.elim
      (OrderedField.lt_irrefl _ (OrderedField.lt_trans (hm2 v_mpp1 hne12) (hm1 v_mpp2 hne21)))
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hne21 : v_mpp2 ≠ v_mpp1 := fun heq => OrderedField.lt_irrefl v_mpp1 (heq ▸ hgt)
      have hne12 : v_mpp1 ≠ v_mpp2 := fun heq => hne21 heq.symm
      exact False.elim
        (OrderedField.lt_irrefl _ (OrderedField.lt_trans (hm1 v_mpp2 hne21) (hm2 v_mpp1 hne12)))

/-- **Theorem 41.9 (`emergent_shockley_supporting_tangent_inequality`)**:
    From `exp 0 = 1`, additive-to-multiplicative homomorphism `exp (a + b) = exp a * exp b`, and
    tangent convexity `1 + x ≤ exp x`, Shockley's p-n junction law `shockleyCurrent Is vt_inv exp`
    (`0 < Is`) obeys the global supporting tangent inequality
    `(v - v0) * shockleyTangentConductance Is vt_inv exp v0 ≤ shockleyCurrent Is vt_inv exp v - shockleyCurrent Is vt_inv exp v0`
    at every reference bias `v0 : F` and inverse thermal voltage `vt_inv : F`. -/
theorem emergent_shockley_supporting_tangent_inequality
    {Is : F} {exp : F → F}
    (hIs : (0 : F) < Is) (vt_inv : F)
    (h_zero : exp 0 = 1)
    (h_add : ∀ a b : F, exp (a + b) = exp a * exp b)
    (h_tan : ∀ x : F, 1 + x ≤ exp x)
    (v0 v : F) :
    (v - v0) * shockleyTangentConductance Is vt_inv exp v0 ≤
      shockleyCurrent Is vt_inv exp v - shockleyCurrent Is vt_inv exp v0 := by
  have hexp0_pos : (0 : F) < exp (v0 * vt_inv) := m41_exp_pos_of_hom h_zero h_add (v0 * vt_inv)
  have h_scale_pos : (0 : F) < Is * exp (v0 * vt_inv) := OrderedField.mul_pos hIs hexp0_pos
  let x : F := (v - v0) * vt_inv
  have hx_le : x ≤ exp x - 1 := by
    have ht : 1 + x ≤ exp x := h_tan x
    have hsub := hyst_add_le_add ht (le_refl (-1 : F))
    rw [add_comm 1 x, ← sub_eq_add_neg (x + 1) 1, add_sub_cancel, ← sub_eq_add_neg] at hsub
    exact hsub
  have hm := m41_mul_le_mul_of_nonneg_left hx_le (le_of_lt h_scale_pos)
  have h_lhs : (Is * exp (v0 * vt_inv)) * x = (v - v0) * shockleyTangentConductance Is vt_inv exp v0 := by
    unfold shockleyTangentConductance
    show (Is * exp (v0 * vt_inv)) * ((v - v0) * vt_inv) =
      (v - v0) * ((Is * vt_inv) * exp (v0 * vt_inv))
    calc (Is * exp (v0 * vt_inv)) * ((v - v0) * vt_inv)
      _ = (Is * (v - v0)) * (exp (v0 * vt_inv) * vt_inv) :=
          mul_mul_mul_comm Is (exp (v0 * vt_inv)) (v - v0) vt_inv
      _ = ((v - v0) * Is) * (vt_inv * exp (v0 * vt_inv)) := by
          rw [mul_comm Is (v - v0), mul_comm (exp (v0 * vt_inv)) vt_inv]
      _ = (v - v0) * (Is * (vt_inv * exp (v0 * vt_inv))) := mul_assoc (v - v0) Is _
      _ = (v - v0) * ((Is * vt_inv) * exp (v0 * vt_inv)) := by
          rw [mul_assoc Is vt_inv (exp (v0 * vt_inv))]
  have h_arg : v0 * vt_inv + x = v * vt_inv := by
    show v0 * vt_inv + (v - v0) * vt_inv = v * vt_inv
    rw [← add_mul, add_comm v0 (v - v0), sub_add_cancel]
  have h_rhs :
      (Is * exp (v0 * vt_inv)) * (exp x - 1) =
        shockleyCurrent Is vt_inv exp v - shockleyCurrent Is vt_inv exp v0 := by
    unfold shockleyCurrent
    calc (Is * exp (v0 * vt_inv)) * (exp x - 1)
      _ = Is * (exp (v0 * vt_inv) * (exp x - 1)) := mul_assoc Is _ _
      _ = Is * (exp (v0 * vt_inv) * exp x - exp (v0 * vt_inv) * 1) := by rw [mul_sub]
      _ = Is * (exp (v * vt_inv) - exp (v0 * vt_inv)) := by
          rw [← h_add (v0 * vt_inv) x, h_arg, mul_one]
      _ = Is * ((exp (v * vt_inv) - 1) - (exp (v0 * vt_inv) - 1)) := by
          have hc : (exp (v * vt_inv) - 1) - (exp (v0 * vt_inv) - 1) =
              exp (v * vt_inv) - exp (v0 * vt_inv) := by
            calc (exp (v * vt_inv) - 1) - (exp (v0 * vt_inv) - 1)
              _ = ((exp (v * vt_inv) - 1) + 1) - exp (v0 * vt_inv) :=
                  m41_sub_sub_eq_add_sub (exp (v * vt_inv) - 1) (exp (v0 * vt_inv)) 1
              _ = exp (v * vt_inv) - exp (v0 * vt_inv) := by rw [sub_add_cancel]
          rw [hc]
      _ = Is * (exp (v * vt_inv) - 1) - Is * (exp (v0 * vt_inv) - 1) := mul_sub Is _ _
  rw [h_lhs, h_rhs] at hm
  exact hm

/-- **Theorem 41.10 (`emergent_shockley_pv_mpp_global_maximum`)**:
    **Shockley Solar-Cell Global Maximum Power Point Theorem**:
    For an illuminated Shockley photovoltaic cell (`0 < Is`, `0 < vt_inv`, `0 ≤ G_sh`,
    `BoltzmannExpLaw exp`, `exp (a + b) = exp a * exp b`, `1 + x ≤ exp x`), any bias `0 < v_mpp`
    satisfying the Shockley Incremental Conductance condition
    `pvLoadCurrent (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp = v_mpp * (shockleyTangentConductance Is vt_inv exp v_mpp + G_sh)`
    achieves the **unique global maximum harvested solar power** across all `v : F`. -/
theorem emergent_shockley_pv_mpp_global_maximum
    {Is vt_inv G_sh I_ph v_mpp : F} {exp : F → F}
    (hIs : (0 : F) < Is) (hvt : (0 : F) < vt_inv) (hG : (0 : F) ≤ G_sh)
    (hexp : BoltzmannExpLaw exp)
    (h_add : ∀ a b : F, exp (a + b) = exp a * exp b)
    (h_tan : ∀ x : F, 1 + x ≤ exp x)
    (h_vmpp_pos : (0 : F) < v_mpp)
    (h_inc_cond :
      pvLoadCurrent (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp =
        v_mpp * (shockleyTangentConductance Is vt_inv exp v_mpp + G_sh)) :
    (0 : F) < I_ph ∧
    (0 : F) < pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp ∧
    (∀ v : F,
      pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v ≤
        pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp) ∧
    (∀ v : F, v ≠ v_mpp →
      pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v <
        pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp) := by
  have hd : IsDriftDiffusionDiode (shockleyCurrent Is vt_inv exp) :=
    shockley_is_drift_diffusion_diode hIs hvt hexp
  have h_conv : ∀ v : F,
      (v - v_mpp) * shockleyTangentConductance Is vt_inv exp v_mpp ≤
        shockleyCurrent Is vt_inv exp v - shockleyCurrent Is vt_inv exp v_mpp :=
    emergent_shockley_supporting_tangent_inequality hIs vt_inv hexp.exp_zero h_add h_tan v_mpp
  have h_mpp :=
    emergent_pv_mpp_incremental_conductance_bound hd hG h_vmpp_pos h_conv h_inc_cond
  exact ⟨h_mpp.2.1, h_mpp.2.2.1, h_mpp.2.2.2.1, h_mpp.2.2.2.2⟩

/-- **Theorem 41.11 (`emergent_photonic_carnot_gouy_stodola_identity`)**:
    **Exact Optoelectronic Photonic Gouy-Stodola Exergy Identity**:
    For net absorption of `dN` photons of energy `E_ph` from a solar reservoir at `T_sun ≠ 0`
    into a photovoltaic cell at `T_cell ≠ 0`, delivering electrical work `(q_e * v) * dN` and
    rejecting cell heat `Q_cell = (E_ph - q_e * v) * dN + Q_nonrad`:
    1. `T_cell * dS_opt = (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad`,
    2. `(q_e * v) * dN + T_cell * dS_opt = (((T_sun - T_cell) / T_sun) * E_ph) * dN + Q_nonrad`. -/
theorem emergent_photonic_carnot_gouy_stodola_identity
    (E_ph q_e v dN Q_nonrad T_cell T_sun : F)
    (hTcell : T_cell ≠ 0) (hTsun : T_sun ≠ 0) :
    T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun =
      (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad ∧
    (q_e * v) * dN + T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun =
      (((T_sun - T_cell) / T_sun) * E_ph) * dN + Q_nonrad := by
  have h_sun_term :
      T_cell * ((E_ph * dN) / T_sun) = ((T_cell / T_sun) * E_ph) * dN := by
    rw [div_eq_mul_inv (E_ph * dN) T_sun, div_eq_mul_inv T_cell T_sun]
    calc T_cell * ((E_ph * dN) * inv T_sun)
      _ = T_cell * (inv T_sun * (E_ph * dN)) := by rw [mul_comm (E_ph * dN) (inv T_sun)]
      _ = (T_cell * inv T_sun) * (E_ph * dN) := (mul_assoc T_cell (inv T_sun) (E_ph * dN)).symm
      _ = ((T_cell * inv T_sun) * E_ph) * dN := (mul_assoc (T_cell * inv T_sun) E_ph dN).symm
  have h_carnot_eph :
      E_ph - (T_cell / T_sun) * E_ph = ((T_sun - T_cell) / T_sun) * E_ph := by
    calc E_ph - (T_cell / T_sun) * E_ph
      _ = 1 * E_ph - (T_cell / T_sun) * E_ph := by rw [one_mul]
      _ = (T_sun / T_sun) * E_ph - (T_cell / T_sun) * E_ph := by rw [m41_div_self hTsun]
      _ = (T_sun / T_sun - T_cell / T_sun) * E_ph := (sub_mul _ _ E_ph).symm
      _ = ((T_sun - T_cell) / T_sun) * E_ph := by rw [m41_sub_div]
  have h_id1 :
      T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun =
        (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad := by
    unfold pvOptoEntropyProd pvOptoCellHeat
    calc T_cell * (((E_ph - q_e * v) * dN + Q_nonrad) / T_cell - (E_ph * dN) / T_sun)
      _ = T_cell * (((E_ph - q_e * v) * dN + Q_nonrad) / T_cell) -
            T_cell * ((E_ph * dN) / T_sun) := mul_sub T_cell _ _
      _ = ((E_ph - q_e * v) * dN + Q_nonrad) - ((T_cell / T_sun) * E_ph) * dN := by
          rw [mul_div_cancel_left _ hTcell, h_sun_term]
      _ = (((E_ph - q_e * v) * dN) - ((T_cell / T_sun) * E_ph) * dN) + Q_nonrad := by
          rw [sub_eq_add_neg, add_assoc ((E_ph - q_e * v) * dN) Q_nonrad _,
              add_comm Q_nonrad _, ← add_assoc, ← sub_eq_add_neg]
      _ = ((E_ph - q_e * v) - (T_cell / T_sun) * E_ph) * dN + Q_nonrad := by
          rw [← sub_mul]
      _ = ((E_ph - (T_cell / T_sun) * E_ph) - q_e * v) * dN + Q_nonrad := by
          have hswap : (E_ph - q_e * v) - (T_cell / T_sun) * E_ph =
              (E_ph - (T_cell / T_sun) * E_ph) - q_e * v := by
            rw [sub_eq_add_neg E_ph (q_e * v), sub_eq_add_neg _ ((T_cell / T_sun) * E_ph),
                add_assoc, add_comm (-(q_e * v)) (-((T_cell / T_sun) * E_ph)),
                ← add_assoc, ← sub_eq_add_neg E_ph, ← sub_eq_add_neg]
          rw [hswap]
      _ = (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad := by
          rw [h_carnot_eph]
  have h_id2 :
      (q_e * v) * dN + T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun =
        (((T_sun - T_cell) / T_sun) * E_ph) * dN + Q_nonrad := by
    calc (q_e * v) * dN + T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun
      _ = (q_e * v) * dN + ((((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad) := by
          rw [h_id1]
      _ = ((q_e * v) * dN + (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN) + Q_nonrad :=
          (add_assoc _ _ Q_nonrad).symm
      _ = ((q_e * v) + (((T_sun - T_cell) / T_sun) * E_ph - q_e * v)) * dN + Q_nonrad := by
          rw [← add_mul]
      _ = (((T_sun - T_cell) / T_sun) * E_ph) * dN + Q_nonrad := by
          rw [add_comm (q_e * v), sub_add_cancel]
  exact ⟨h_id1, h_id2⟩

/-- **Theorem 41.12 (`emergent_photonic_carnot_voc_bound`)**:
    **Shockley-Queisser / Ross-Landsberg Photonic Carnot Open-Circuit Voltage Bound**:
    In radiative optoelectronic exchange (`Q_nonrad = 0`, `0 < dN`) between a solar bath at
    `0 < T_sun` and a solar cell at `0 < T_cell` with photon energy `0 < E_ph` and elementary
    charge `0 < q_e`, Second-Law non-negativity `0 ≤ pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun`
    forces:
    1. **Photonic Carnot Chemical-Potential Bound**:
       `q_e * v ≤ ((T_sun - T_cell) / T_sun) * E_ph`;
    2. **Strict Sub-Bandgap Thermal Deficit at Finite Cell Temperature (`0 < T_cell`)**:
       `((T_sun - T_cell) / T_sun) * E_ph < E_ph` and hence `q_e * v < E_ph`
       (explaining why open-circuit solar voltage can NEVER reach `E_ph / q_e` at `T_cell > 0`!);
    3. **Terminal Voltage Bounds**:
       `v ≤ (((T_sun - T_cell) / T_sun) * E_ph) / q_e` and `v < E_ph / q_e`;
    4. **Reversible Radiative Carnot Saturation Biconditional**:
       `pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun = 0 ↔ q_e * v = ((T_sun - T_cell) / T_sun) * E_ph`. -/
theorem emergent_photonic_carnot_voc_bound
    {E_ph q_e v dN T_cell T_sun : F}
    (hEph : (0 : F) < E_ph) (hq : (0 : F) < q_e) (hdN : (0 : F) < dN)
    (hTcell : (0 : F) < T_cell) (hTsun : (0 : F) < T_sun)
    (h2nd : (0 : F) ≤ pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun) :
    q_e * v ≤ ((T_sun - T_cell) / T_sun) * E_ph ∧
    ((T_sun - T_cell) / T_sun) * E_ph < E_ph ∧
    q_e * v < E_ph ∧
    v ≤ (((T_sun - T_cell) / T_sun) * E_ph) / q_e ∧
    v < E_ph / q_e ∧
    (pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun = 0 ↔
      q_e * v = ((T_sun - T_cell) / T_sun) * E_ph) := by
  have h_gs :=
    (emergent_photonic_carnot_gouy_stodola_identity
      E_ph q_e v dN 0 T_cell T_sun (ne_of_gt hTcell) (ne_of_gt hTsun)).1
  rw [add_zero] at h_gs
  have h_TdS_nn : (0 : F) ≤ T_cell * pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun :=
    mul_nonneg (le_of_lt hTcell) h2nd
  rw [h_gs] at h_TdS_nn
  have h_diff_nn : (0 : F) ≤ ((T_sun - T_cell) / T_sun) * E_ph - q_e * v :=
    m41_nonneg_of_mul_nonneg_right h_TdS_nn hdN
  have h_qv_le : q_e * v ≤ ((T_sun - T_cell) / T_sun) * E_ph :=
    hyst_sub_nonneg_iff.mp h_diff_nn
  have h_carnot_lt_one : (T_sun - T_cell) / T_sun < 1 := by
    apply (m41_div_lt_iff_lt_mul hTsun).mpr
    rw [one_mul, sub_eq_add_neg]
    have hn : -T_cell < 0 := m41_neg_lt_zero_of_pos hTcell
    have hlt := OrderedField.add_lt_add_left hn T_sun
    rw [add_zero] at hlt
    exact hlt
  have h_carnot_lt_eph : ((T_sun - T_cell) / T_sun) * E_ph < E_ph := by
    have hm := mul_lt_mul_of_pos_right h_carnot_lt_one hEph
    rw [one_mul] at hm
    exact hm
  have h_qv_lt_eph : q_e * v < E_ph := by
    cases (le_iff_lt_or_eq (q_e * v) (((T_sun - T_cell) / T_sun) * E_ph)).mp h_qv_le with
    | inl hlt => exact OrderedField.lt_trans hlt h_carnot_lt_eph
    | inr heq =>
      rw [heq]
      exact h_carnot_lt_eph
  have h_v_le : v ≤ (((T_sun - T_cell) / T_sun) * E_ph) / q_e := by
    apply (m41_le_div_iff_mul_le hq).mpr
    rw [mul_comm v q_e]
    exact h_qv_le
  have h_v_lt : v < E_ph / q_e := by
    have hm := mul_lt_mul_of_pos_left h_qv_lt_eph (inv_pos hq)
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt hq), one_mul,
        mul_comm (inv q_e) E_ph, ← div_eq_mul_inv] at hm
    exact hm
  have h_sat_iff :
      pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun = 0 ↔
        q_e * v = ((T_sun - T_cell) / T_sun) * E_ph := by
    constructor
    · intro hdS0
      rw [hdS0, mul_zero] at h_gs
      have h_prod0 : (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN = 0 * dN := by
        rw [zero_mul]
        exact h_gs.symm
      have h_sub0 : ((T_sun - T_cell) / T_sun) * E_ph - q_e * v = 0 :=
        eq_of_mul_right_cancel (ne_of_gt hdN) h_prod0
      exact (sub_eq_zero_iff.mp h_sub0).symm
    · intro h_eq
      have h_TdS0 : T_cell * pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun = T_cell * 0 := by
        rw [h_gs, h_eq, sub_self, zero_mul, mul_zero]
      have h_comm : pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun * T_cell = 0 * T_cell := by
        rw [mul_comm _ T_cell, h_TdS0, mul_zero, zero_mul]
      exact eq_of_mul_right_cancel (ne_of_gt hTcell) h_comm
  exact ⟨h_qv_le, h_carnot_lt_eph, h_qv_lt_eph, h_v_le, h_v_lt, h_sat_iff⟩

/-- **Theorem 41.13 (`emergent_photonic_nonradiative_eqe_power_efficiency_bound`)**:
    **Multi-Photon Radiative + Non-Radiative External Quantum Efficiency (EQE) Carnot Bound**:
    When a solar cell at `0 < T_cell` absorbs `dN_rad + dN_nonrad` total photons (`0 < dN_rad + dN_nonrad`,
    `0 < E_ph`) from the sun at `0 < T_sun`, where `dN_rad` photons drive external electrical work
    `(q_e * v) * dN_rad` (rejecting thermalization heat `(E_ph - q_e * v) * dN_rad` to `T_cell`)
    and `dN_nonrad` photons recombine non-radiatively inside the cell (dumping full photon energy
    `E_ph * dN_nonrad` as heat to `T_cell`):
    1. Exact First-Law Optoelectronic Energy Conservation:
       `(q_e * v) * dN_rad + ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad) = E_ph * (dN_rad + dN_nonrad)`;
    2. Second-Law Total Solar Power-Conversion Efficiency Bound:
       `((q_e * v) * dN_rad) / (E_ph * (dN_rad + dN_nonrad)) ≤ (T_sun - T_cell) / T_sun`. -/
theorem emergent_photonic_nonradiative_eqe_power_efficiency_bound
    {E_ph q_e v dN_rad dN_nonrad T_cell T_sun : F}
    (hEph : (0 : F) < E_ph) (hNtot : (0 : F) < dN_rad + dN_nonrad)
    (hTcell : (0 : F) < T_cell) (hTsun : (0 : F) < T_sun)
    (h2nd :
      (0 : F) ≤
        ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad) / T_cell -
        (E_ph * (dN_rad + dN_nonrad)) / T_sun) :
    (q_e * v) * dN_rad + ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad) =
      E_ph * (dN_rad + dN_nonrad) ∧
    ((q_e * v) * dN_rad) / (E_ph * (dN_rad + dN_nonrad)) ≤ (T_sun - T_cell) / T_sun := by
  let Q_cell : F := (E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad
  let Q_sun  : F := E_ph * (dN_rad + dN_nonrad)
  let W_elec : F := (q_e * v) * dN_rad
  have h1st : W_elec + Q_cell = Q_sun := by
    show (q_e * v) * dN_rad + ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad) =
      E_ph * (dN_rad + dN_nonrad)
    calc (q_e * v) * dN_rad + ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad)
      _ = ((q_e * v) * dN_rad + (E_ph - q_e * v) * dN_rad) + E_ph * dN_nonrad :=
          (add_assoc _ _ _).symm
      _ = ((q_e * v) + (E_ph - q_e * v)) * dN_rad + E_ph * dN_nonrad := by rw [← add_mul]
      _ = E_ph * dN_rad + E_ph * dN_nonrad := by
          rw [add_comm (q_e * v) (E_ph - q_e * v), sub_add_cancel]
      _ = E_ph * (dN_rad + dN_nonrad) := (mul_add E_ph dN_rad dN_nonrad).symm
  have hQsun_pos : (0 : F) < Q_sun := OrderedField.mul_pos hEph hNtot
  have hTcell_ne : T_cell ≠ 0 := ne_of_gt hTcell
  have hTsun_ne : T_sun ≠ 0 := ne_of_gt hTsun
  have h_TdS_nn : (0 : F) ≤ T_cell * (Q_cell / T_cell - Q_sun / T_sun) :=
    mul_nonneg (le_of_lt hTcell) h2nd
  have h_exergy_id :
      T_cell * (Q_cell / T_cell - Q_sun / T_sun) =
        ((T_sun - T_cell) / T_sun) * Q_sun - W_elec := by
    have hQcell_eq : Q_cell = Q_sun - W_elec := by
      calc Q_cell
        _ = (W_elec + Q_cell) - W_elec := by
            rw [add_comm W_elec Q_cell, add_sub_cancel]
        _ = Q_sun - W_elec := by rw [h1st]
    have h_sun_ratio : T_cell * (Q_sun / T_sun) = (T_cell / T_sun) * Q_sun := by
      rw [div_eq_mul_inv Q_sun T_sun, div_eq_mul_inv T_cell T_sun,
          mul_comm Q_sun (inv T_sun), ← mul_assoc T_cell (inv T_sun) Q_sun]
    have h_carnot_q : Q_sun - (T_cell / T_sun) * Q_sun = ((T_sun - T_cell) / T_sun) * Q_sun := by
      calc Q_sun - (T_cell / T_sun) * Q_sun
        _ = 1 * Q_sun - (T_cell / T_sun) * Q_sun := by rw [one_mul]
        _ = (T_sun / T_sun) * Q_sun - (T_cell / T_sun) * Q_sun := by rw [m41_div_self hTsun_ne]
        _ = (T_sun / T_sun - T_cell / T_sun) * Q_sun := (sub_mul _ _ Q_sun).symm
        _ = ((T_sun - T_cell) / T_sun) * Q_sun := by rw [m41_sub_div]
    calc T_cell * (Q_cell / T_cell - Q_sun / T_sun)
      _ = T_cell * (Q_cell / T_cell) - T_cell * (Q_sun / T_sun) := mul_sub T_cell _ _
      _ = (Q_sun - W_elec) - (T_cell / T_sun) * Q_sun := by
          rw [mul_div_cancel_left Q_cell hTcell_ne, h_sun_ratio, hQcell_eq]
      _ = (Q_sun - (T_cell / T_sun) * Q_sun) - W_elec := by
          rw [sub_eq_add_neg Q_sun W_elec, sub_eq_add_neg _ ((T_cell / T_sun) * Q_sun),
              add_assoc, add_comm (-W_elec) (-((T_cell / T_sun) * Q_sun)),
              ← add_assoc, ← sub_eq_add_neg Q_sun, ← sub_eq_add_neg]
      _ = ((T_sun - T_cell) / T_sun) * Q_sun - W_elec := by rw [h_carnot_q]
  rw [h_exergy_id] at h_TdS_nn
  have hW_le : W_elec ≤ ((T_sun - T_cell) / T_sun) * Q_sun :=
    hyst_sub_nonneg_iff.mp h_TdS_nn
  have h_eff : W_elec / Q_sun ≤ (T_sun - T_cell) / T_sun := by
    have hm := m41_mul_le_mul_of_nonneg_right hW_le (le_of_lt (inv_pos hQsun_pos))
    rw [← div_eq_mul_inv W_elec Q_sun, mul_assoc, mul_inv_cancel (ne_of_gt hQsun_pos), mul_one] at hm
    exact hm
  exact ⟨h1st, h_eff⟩

/-- **Theorem 41.14 (`emergent_electroluminescent_led_cooling_carnot_bound`)**:
    **Dual Weinstein-Berdahl Electroluminescent LED Optical-Refrigeration Carnot Theorem**:
    For a forward-biased electroluminescent LED at cold lattice temperature `0 < T_cell` emitting
    `0 < dN_emit` net photons of energy `E_ph` absorbed by a warmer ambient radiation bath at
    `T_hot` (`T_cell < T_hot`), consuming electrical input work `W_elec` and extracting net Peltier
    optical-refrigeration heat `Q_cool = E_ph * dN_emit - W_elec` from the `T_cell` lattice:
    1. Exact LED Exergy Identity:
       `T_cell * ((E_ph * dN_emit) / T_hot - Q_cool / T_cell) = W_elec - ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit)`;
    2. Second-Law Sub-Bandgap Bias Floor:
       `((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ≤ W_elec`
       (so for unit quantum efficiency `W_elec = (q_e * v) * dN_emit`, `((T_hot - T_cell) / T_hot) * E_ph ≤ q_e * v`);
    3. Carnot Optical-Refrigeration COP Bound:
       `Q_cool * (T_hot - T_cell) ≤ W_elec * T_cell`. -/
theorem emergent_electroluminescent_led_cooling_carnot_bound
    {E_ph dN_emit W_elec T_cell T_hot : F}
    (hdN : (0 : F) < dN_emit)
    (hTcell : (0 : F) < T_cell) (hThot_gt : T_cell < T_hot)
    (h2nd : (0 : F) ≤ (E_ph * dN_emit) / T_hot - (E_ph * dN_emit - W_elec) / T_cell) :
    T_cell * ((E_ph * dN_emit) / T_hot - (E_ph * dN_emit - W_elec) / T_cell) =
      W_elec - ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ∧
    ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ≤ W_elec ∧
    (∀ q_e v : F, W_elec = (q_e * v) * dN_emit → ((T_hot - T_cell) / T_hot) * E_ph ≤ q_e * v) ∧
    (E_ph * dN_emit - W_elec) * (T_hot - T_cell) ≤ W_elec * T_cell := by
  have hThot : (0 : F) < T_hot := OrderedField.lt_trans hTcell hThot_gt
  have hTcell_ne : T_cell ≠ 0 := ne_of_gt hTcell
  have hThot_ne : T_hot ≠ 0 := ne_of_gt hThot
  have h_hot_term :
      T_cell * ((E_ph * dN_emit) / T_hot) = (T_cell / T_hot) * (E_ph * dN_emit) := by
    rw [div_eq_mul_inv (E_ph * dN_emit) T_hot, div_eq_mul_inv T_cell T_hot,
        mul_comm (E_ph * dN_emit) (inv T_hot), ← mul_assoc T_cell (inv T_hot) (E_ph * dN_emit)]
  have h_carnot_q :
      (E_ph * dN_emit) - (T_cell / T_hot) * (E_ph * dN_emit) =
        ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) := by
    calc (E_ph * dN_emit) - (T_cell / T_hot) * (E_ph * dN_emit)
      _ = 1 * (E_ph * dN_emit) - (T_cell / T_hot) * (E_ph * dN_emit) := by rw [one_mul]
      _ = (T_hot / T_hot) * (E_ph * dN_emit) - (T_cell / T_hot) * (E_ph * dN_emit) := by
          rw [m41_div_self hThot_ne]
      _ = (T_hot / T_hot - T_cell / T_hot) * (E_ph * dN_emit) := (sub_mul _ _ _).symm
      _ = ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) := by rw [m41_sub_div]
  have h_id :
      T_cell * ((E_ph * dN_emit) / T_hot - ((E_ph * dN_emit) - W_elec) / T_cell) =
        W_elec - ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) := by
    calc T_cell * ((E_ph * dN_emit) / T_hot - ((E_ph * dN_emit) - W_elec) / T_cell)
      _ = T_cell * ((E_ph * dN_emit) / T_hot) -
            T_cell * (((E_ph * dN_emit) - W_elec) / T_cell) := mul_sub T_cell _ _
      _ = (T_cell / T_hot) * (E_ph * dN_emit) - ((E_ph * dN_emit) - W_elec) := by
          rw [h_hot_term, mul_div_cancel_left ((E_ph * dN_emit) - W_elec) hTcell_ne]
      _ = ((T_cell / T_hot) * (E_ph * dN_emit) + W_elec) - (E_ph * dN_emit) :=
          m41_sub_sub_eq_add_sub _ _ _
      _ = W_elec - ((E_ph * dN_emit) - (T_cell / T_hot) * (E_ph * dN_emit)) := by
          rw [add_comm ((T_cell / T_hot) * (E_ph * dN_emit)) W_elec,
              sub_eq_add_neg (W_elec + (T_cell / T_hot) * (E_ph * dN_emit)) (E_ph * dN_emit),
              add_assoc,
              ← sub_eq_add_neg ((T_cell / T_hot) * (E_ph * dN_emit)) (E_ph * dN_emit),
              ← neg_sub (E_ph * dN_emit) ((T_cell / T_hot) * (E_ph * dN_emit)),
              ← sub_eq_add_neg]
      _ = W_elec - ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) := by rw [h_carnot_q]
  have h_TdS_nn :
      (0 : F) ≤ T_cell * ((E_ph * dN_emit) / T_hot - ((E_ph * dN_emit) - W_elec) / T_cell) :=
    mul_nonneg (le_of_lt hTcell) h2nd
  rw [h_id] at h_TdS_nn
  have hW_ge : ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ≤ W_elec :=
    hyst_sub_nonneg_iff.mp h_TdS_nn
  have h_bias :
      ∀ q_e v : F, W_elec = (q_e * v) * dN_emit → ((T_hot - T_cell) / T_hot) * E_ph ≤ q_e * v := by
    intro q_e v hW_eq
    apply hyst_sub_nonneg_iff.mp
    apply m41_nonneg_of_mul_nonneg_right (b := dN_emit) _ hdN
    rw [sub_mul, ← hW_eq, mul_assoc ((T_hot - T_cell) / T_hot) E_ph dN_emit]
    exact h_TdS_nn
  have h_cop : ((E_ph * dN_emit) - W_elec) * (T_hot - T_cell) ≤ W_elec * T_cell := by
    have hm := m41_mul_le_mul_of_nonneg_left hW_ge (le_of_lt hThot)
    have h_lhs_simp :
        T_hot * (((T_hot - T_cell) / T_hot) * (E_ph * dN_emit)) =
          (T_hot - T_cell) * (E_ph * dN_emit) := by
      rw [← mul_assoc, mul_div_cancel_left (T_hot - T_cell) hThot_ne]
    rw [h_lhs_simp] at hm
    apply hyst_sub_nonneg_iff.mp
    have h_cop_id :
        W_elec * T_cell - ((E_ph * dN_emit) - W_elec) * (T_hot - T_cell) =
          T_hot * W_elec - (T_hot - T_cell) * (E_ph * dN_emit) := by
      calc W_elec * T_cell - ((E_ph * dN_emit) - W_elec) * (T_hot - T_cell)
        _ = W_elec * T_cell -
              ((E_ph * dN_emit) * (T_hot - T_cell) - W_elec * (T_hot - T_cell)) := by
            rw [sub_mul (E_ph * dN_emit) W_elec (T_hot - T_cell)]
        _ = (W_elec * T_cell + W_elec * (T_hot - T_cell)) -
              (E_ph * dN_emit) * (T_hot - T_cell) :=
            m41_sub_sub_eq_add_sub _ _ _
        _ = W_elec * (T_cell + (T_hot - T_cell)) -
              (E_ph * dN_emit) * (T_hot - T_cell) := by
            rw [← mul_add W_elec T_cell (T_hot - T_cell)]
        _ = W_elec * T_hot - (E_ph * dN_emit) * (T_hot - T_cell) := by
            rw [add_comm T_cell (T_hot - T_cell), sub_add_cancel]
        _ = T_hot * W_elec - (T_hot - T_cell) * (E_ph * dN_emit) := by
            rw [mul_comm W_elec T_hot, mul_comm (E_ph * dN_emit) (T_hot - T_cell)]
    rw [h_cop_id]
    exact hyst_sub_nonneg_iff.mpr hm
  exact ⟨h_id, hW_ge, h_bias, h_cop⟩

end OptoelectronicPhotovoltaicAndCarnotModule

/-! ## Module 42: Emergent Memcapacitors, Meminductors, Chua-Di Ventra Four-Element Periodic Table Symmetry, & Naive vs. Thermodynamic Memory-Reactance No-Go Theorem -/

section MemcapacitorMeminductorPeriodicTableModule

variable {F : Type u} [OrderedField F]

/-! ### 42.0 Local Algebraic & Finite-Trajectory Helpers (`m42_*`) -/

/-- Local helper (`m42_two_mul`): `2 * x = x + x` over any `OrderedField F`. -/
private theorem m42_two_mul (x : F) : 2 * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

/-- Local helper (`m42_mul_two`): `x * 2 = x + x` over any `OrderedField F`. -/
private theorem m42_mul_two (x : F) : x * 2 = x + x := by
  rw [mul_comm, m42_two_mul]

/-- Local helper (`m42_two_mul_two`): `(2 : F) * 2 = 4`. -/
private theorem m42_two_mul_two : (2 : F) * 2 = 4 := by
  show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, add_mul, one_mul]

/-- Local helper (`m42_three_add_one`): `(3 : F) + 1 = 4`. -/
private theorem m42_three_add_one : (3 : F) + 1 = 4 := by
  show ((1 + 1) + 1) + 1 = (1 + 1) + (1 + 1)
  exact add_assoc (1 + 1) 1 1

/-- Local helper (`m42_one_add_three`): `(1 : F) + 3 = 4`. -/
private theorem m42_one_add_three : (1 : F) + 3 = 4 := by
  rw [add_comm, m42_three_add_one]

/-- Local helper (`m42_four_sub_one`): `(4 : F) - 1 = 3`. -/
theorem m42_four_sub_one : (4 : F) - 1 = 3 := by
  rw [← m42_three_add_one, add_sub_cancel]

/-- Local helper (`m42_diff_sq`): `(a - b) * (a + b) = sq a - sq b`. -/
private theorem m42_diff_sq (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- Local helper (`m42_sum_mul_diff`): `(a + b) * (a - b) = sq a - sq b`. -/
private theorem m42_sum_mul_diff (a b : F) : (a + b) * (a - b) = sq a - sq b := by
  rw [mul_comm, m42_diff_sq]

/-- Local helper (`m42_add_div`): `(a + b) / c = a / c + b / c`. -/
private theorem m42_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Local helper (`m42_sub_div`): `(a - b) / c = a / c - b / c`. -/
private theorem m42_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Local helper (`m42_neg_div`): `(-a) / b = -(a / b)`. -/
private theorem m42_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

/-- Local helper (`m42_div_self`): `a / a = 1` for `a ≠ 0`. -/
private theorem m42_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

/-- Local helper (`m42_div_nonneg`): `0 ≤ a / b` whenever `0 ≤ a` and `0 < b`. -/
private theorem m42_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Local helper (`m42_neg_lt_zero_of_pos`): `0 < x → -x < 0`. -/
private theorem m42_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0 := by
  have h := OrderedField.add_lt_add_left hx (-x)
  rw [neg_add_cancel, add_zero] at h
  exact h

/-- Local helper (`m42_half_div_two`): `(a / 2) / 2 = a / 4`. -/
private theorem m42_half_div_two (a : F) : (a / 2) / 2 = a / 4 := by
  apply eq_of_mul_right_cancel four_ne_zero
  rw [div_mul_cancel a four_ne_zero, ← m42_two_mul_two,
      ← mul_assoc ((a / 2) / 2) 2 2,
      div_mul_cancel (a / 2) two_ne_zero,
      div_mul_cancel a two_ne_zero]

/-- Local helper (`m42_half_mul_half`): `(a / 2) * (b / 2) = (a * b) / 4`. -/
theorem m42_half_mul_half (a b : F) : (a / 2) * (b / 2) = (a * b) / 4 := by
  apply eq_of_mul_right_cancel four_ne_zero
  rw [div_mul_cancel (a * b) four_ne_zero, ← m42_two_mul_two,
      mul_mul_mul_comm (a / 2) (b / 2) 2 2,
      div_mul_cancel a two_ne_zero,
      div_mul_cancel b two_ne_zero]

/-- Local helper (`m42_half_diff_sq`): `(sq x1 - sq x0) / 2 = ((x1 + x0) / 2) * (x1 - x0)`. -/
theorem m42_half_diff_sq (x0 x1 : F) :
    (sq x1 - sq x0) / 2 = ((x1 + x0) / 2) * (x1 - x0) := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [div_mul_cancel _ two_ne_zero,
      mul_comm ((x1 + x0) / 2) (x1 - x0),
      mul_assoc (x1 - x0) ((x1 + x0) / 2) 2,
      div_mul_cancel (x1 + x0) two_ne_zero,
      m42_diff_sq]

/-- Local helper (`m42_finSum_telescope_fwd`): forward finite-difference telescoping
    `∑_{k < K} (f (k + 1) - f k) = f K - f 0`. -/
private theorem m42_finSum_telescope_fwd : ∀ (K : Nat) (f : Nat → F),
    finSum K (fun k => f (k.val + 1) - f k.val) = f K - f 0
  | 0, f => (sub_self (f 0)).symm
  | n + 1, f => by
    show finSum n (fun k => f ((castSuccFin k).val + 1) - f (castSuccFin k).val) +
           (f ((lastFin n).val + 1) - f (lastFin n).val) = f (n + 1) - f 0
    have h_head :
        finSum n (fun k => f ((castSuccFin k).val + 1) - f (castSuccFin k).val) =
        finSum n (fun k => f (k.val + 1) - f k.val) := rfl
    rw [h_head, m42_finSum_telescope_fwd n f, add_comm]
    exact sub_add_sub_cancel (f (n + 1)) (f n) (f 0)

/-! ### 42.1 Active-Pump No-Go Theorem for Naive Stateless Memcapacitors & Meminductors -/

/-- Naive internal-energy-free electrostatic energy expression `(S * q²) / 2`. -/
def uNaiveMemC (S q : F) : F :=
  (S * sq q) / 2

/-- Midpoint terminal voltage of a naive stateless charge-controlled memcapacitor `v = S(σ) · q`:
    `v_bar = ((S₁ + S₀) / 2) · ((q₁ + q₀) / 2)`. -/
def vBarNaiveMemC (S0 S1 q0 q1 : F) : F :=
  ((S1 + S0) / 2) * ((q1 + q0) / 2)

/-- Unaccounted parametric stiffness-pumping energy discrepancy on a naive memcapacitor step:
    `ΔA_naive = ((S₁ - S₀) · (q₁² + q₀²)) / 4`. -/
def naiveMemCStepAnomaly (S0 S1 q0 q1 : F) : F :=
  ((S1 - S0) * (sq q1 + sq q0)) / 4

/-- Smooth, even, globally strictly positive polynomial elastance witness
    `S(σ) = S_base + k_S · σ²` (`S(σ) ≥ S_base > 0` for EVERY `σ : F`). -/
def naiveQuadElastance (S_base k_S sigma : F) : F :=
  S_base + k_S * sq sigma

/-- **Theorem 42.1 (`emergent_naive_memcapacitor_step_discrepancy`)**:
    Exact Algebraic First-Law Discrepancy of a Naive Stateless Memcapacitor:
    For ANY step `(q0, S0) → (q1, S1)` over `OrderedField F`:
    1. `(S1 * q1²) / 2 - (S0 * q0²) / 2 = (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) + ((S1 - S0) * (q1² + q0²)) / 4`;
    2. Subtracting electrical input work `v_bar * (q1 - q0)` leaves the exact non-conservative residual
       `((S1 * q1²) / 2 - (S0 * q0²) / 2) - v_bar * (q1 - q0) = ((S1 - S0) * (q1² + q0²)) / 4`;
    3. Under charge continuity `q1 - q0 = dt * i_bar`, step electrical work obeys
       `dt * (v_bar * i_bar) = ((S1 * q1²) / 2 - (S0 * q0²) / 2) - ((S1 - S0) * (q1² + q0²)) / 4`. -/
theorem emergent_naive_memcapacitor_step_discrepancy
    (S0 S1 q0 q1 dt i_bar : F)
    (h_charge : q1 - q0 = dt * i_bar) :
    ((S1 * sq q1) / 2 - (S0 * sq q0) / 2 =
      (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
        ((S1 - S0) * (sq q1 + sq q0)) / 4) ∧
    (((S1 * sq q1) / 2 - (S0 * sq q0) / 2) -
      vBarNaiveMemC S0 S1 q0 q1 * (q1 - q0) =
        naiveMemCStepAnomaly S0 S1 q0 q1) ∧
    (dt * (vBarNaiveMemC S0 S1 q0 q1 * i_bar) =
      (uNaiveMemC S1 q1 - uNaiveMemC S0 q0) - naiveMemCStepAnomaly S0 S1 q0 q1) := by
  have h_bilin := bilinear_midpoint_diff S0 S1 (sq q0) (sq q1)
  have h_term1 :
      (((S1 + S0) / 2) * (sq q1 - sq q0)) / 2 =
        (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) := by
    calc (((S1 + S0) / 2) * (sq q1 - sq q0)) / 2
      _ = ((S1 + S0) / 2) * ((sq q1 - sq q0) / 2) := by
          rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]
      _ = ((S1 + S0) / 2) * (((q1 + q0) / 2) * (q1 - q0)) := by
          rw [m42_half_diff_sq q0 q1]
      _ = (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) :=
          (mul_assoc _ _ _).symm
  have h_term2 :
      ((S1 - S0) * ((sq q1 + sq q0) / 2)) / 2 =
        ((S1 - S0) * (sq q1 + sq q0)) / 4 := by
    calc ((S1 - S0) * ((sq q1 + sq q0) / 2)) / 2
      _ = ((S1 - S0) * (sq q1 + sq q0)) / 2 / 2 := by
          rw [div_eq_mul_inv (sq q1 + sq q0) 2,
              ← mul_assoc (S1 - S0) (sq q1 + sq q0) (inv 2),
              ← div_eq_mul_inv ((S1 - S0) * (sq q1 + sq q0)) 2]
      _ = ((S1 - S0) * (sq q1 + sq q0)) / 4 :=
          m42_half_div_two ((S1 - S0) * (sq q1 + sq q0))
  have h_split :
      (S1 * sq q1) / 2 - (S0 * sq q0) / 2 =
        (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
          ((S1 - S0) * (sq q1 + sq q0)) / 4 := by
    calc (S1 * sq q1) / 2 - (S0 * sq q0) / 2
      _ = (S1 * sq q1 - S0 * sq q0) / 2 := (m42_sub_div _ _ 2).symm
      _ = ((((S1 + S0) / 2) * (sq q1 - sq q0)) +
           ((S1 - S0) * ((sq q1 + sq q0) / 2))) / 2 := by rw [h_bilin]
      _ = (((S1 + S0) / 2) * (sq q1 - sq q0)) / 2 +
          ((S1 - S0) * ((sq q1 + sq q0) / 2)) / 2 := m42_add_div _ _ 2
      _ = (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
          ((S1 - S0) * (sq q1 + sq q0)) / 4 := by rw [h_term1, h_term2]
  have h_anom :
      ((S1 * sq q1) / 2 - (S0 * sq q0) / 2) -
        vBarNaiveMemC S0 S1 q0 q1 * (q1 - q0) =
          naiveMemCStepAnomaly S0 S1 q0 q1 := by
    unfold vBarNaiveMemC naiveMemCStepAnomaly
    rw [h_split, add_comm, add_sub_cancel]
  have h_work :
      dt * (vBarNaiveMemC S0 S1 q0 q1 * i_bar) =
        (uNaiveMemC S1 q1 - uNaiveMemC S0 q0) - naiveMemCStepAnomaly S0 S1 q0 q1 := by
    unfold uNaiveMemC
    have h_vw : dt * (vBarNaiveMemC S0 S1 q0 q1 * i_bar) =
        vBarNaiveMemC S0 S1 q0 q1 * (q1 - q0) := by
      rw [h_charge, mul_comm dt (vBarNaiveMemC S0 S1 q0 q1 * i_bar),
          mul_assoc (vBarNaiveMemC S0 S1 q0 q1) i_bar dt, mul_comm i_bar dt]
    rw [h_vw, h_split]
    unfold vBarNaiveMemC naiveMemCStepAnomaly
    rw [add_sub_cancel]
  exact ⟨h_split, h_anom, h_work⟩

/-- **Theorem 42.2 (`emergent_naive_memcapacitor_closed_cycle_work_identity`)**:
    Over ANY `K`-step closed state cycle (`q K = q 0` and `S (sigma K) = S (sigma 0)`) of a naive
    stateless memcapacitor, stored electrostatic energy `(S · q²) / 2` cancels identically and
    cumulative electrical input work equals the NEGATIVE cumulative stiffness-charge anomaly:
    `∑_{k < K} dt_k · (v_k · i_k) = - ∑_{k < K} ((S(σ_{k+1}) - S(σ_k)) · (q_{k+1}² + q_k²)) / 4`. -/
theorem emergent_naive_memcapacitor_closed_cycle_work_identity
    {K : Nat} (S : F → F) (q sigma : Nat → F) (dt v_bar i_bar : Fin K → F)
    (h_charge : ∀ k : Fin K, q (k.val + 1) - q k.val = dt k * i_bar k)
    (h_v : ∀ k : Fin K,
      v_bar k = vBarNaiveMemC (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1)))
    (hq_closed : q K = q 0)
    (hS_closed : S (sigma K) = S (sigma 0)) :
    finSum K (fun k => dt k * (v_bar k * i_bar k)) =
      -(finSum K (fun k =>
          naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1)))) := by
  have h_step : ∀ k : Fin K,
      dt k * (v_bar k * i_bar k) =
        (uNaiveMemC (S (sigma (k.val + 1))) (q (k.val + 1)) -
         uNaiveMemC (S (sigma k.val)) (q k.val)) -
        naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1)) := by
    intro k
    rw [h_v k]
    exact (emergent_naive_memcapacitor_step_discrepancy
      (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1))
      (dt k) (i_bar k) (h_charge k)).2.2
  calc finSum K (fun k => dt k * (v_bar k * i_bar k))
    _ = finSum K (fun k =>
          (uNaiveMemC (S (sigma (k.val + 1))) (q (k.val + 1)) -
           uNaiveMemC (S (sigma k.val)) (q k.val)) -
          naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1))) :=
        finSum_congr h_step
    _ = finSum K (fun k =>
          uNaiveMemC (S (sigma (k.val + 1))) (q (k.val + 1)) -
          uNaiveMemC (S (sigma k.val)) (q k.val)) -
        finSum K (fun k =>
          naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1))) :=
        finSum_sub K _ _
    _ = (uNaiveMemC (S (sigma K)) (q K) - uNaiveMemC (S (sigma 0)) (q 0)) -
        finSum K (fun k =>
          naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1))) := by
        rw [m42_finSum_telescope_fwd K (fun n => uNaiveMemC (S (sigma n)) (q n))]
    _ = -(finSum K (fun k =>
          naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1)))) := by
        rw [hq_closed, hS_closed, sub_self, sub_eq_add_neg, zero_add]

/-- **Theorem 42.3 (`emergent_naive_memcapacitor_free_energy_violation`)**:
    **Membraneless GF5 Vortex Active-Pump No-Go Theorem for Naive Stateless Memcapacitors**:
    Consider the smooth, symmetric, globally positive charge-integral elastance law
    `S(σ) = S_base + k_S · σ²` (`0 < S_base`, `0 < k_S`) with naive stateless voltage law
    `v_bar = ((S(σ₁) + S(σ₀)) / 2) · ((q₁ + q₀) / 2)`, charge continuity `q₁ - q₀ = dt · i_bar`,
    and Chua-Di Ventra charge-integral memory kinematics `σ₁ - σ₀ = dt · ((q₁ + q₀) / 2)`.
    1. **Global Strict Elastance Positivity**: `S_base ≤ S(σ)` and `0 < S(σ)` for EVERY `σ : F`;
    2. **Exact Step Discrepancy**: `((S(σ₁) · q₁²) / 2 - (S(σ₀) · q₀²) / 2) - v_bar · (q₁ - q₀) = ((S(σ₁) - S(σ₀)) · (q₁² + q₀²)) / 4`;
    3. **Constructive 4-Step Closed `(q, σ)` Perpetual-Motion Cycle**:
       Along the exact 4-step trajectory
       `(q, σ) : (0, 0) → (2, 1) → (0, 2) → (-1, 1) → (0, 0)`
       with strictly positive time steps `dt = (1, 1, 2, 2)` and currents `i = (2, -2, -1/2, 1/2)`:
       - Every step satisfies `0 < dt_m`, `q_m - q_{m-1} = dt_m · i_m`, and `σ_m - σ_{m-1} = dt_m · ((q_m + q_{m-1}) / 2)`;
       - Both charge `q` and memory state `σ` return identically to `(0, 0)`;
       - Yet total electrical work supplied INTO the naive memcapacitor evaluates to
         `W_elec_in = -(3 * k_S) < 0` (`0 < -W_elec_in = 3 * k_S`), proving spontaneous generation of
         free electrical energy out of nothing in violation of the First and Second Laws! -/
theorem emergent_naive_memcapacitor_free_energy_violation
    {S_base k_S : F} (hS_base : (0 : F) < S_base) (hk_S : (0 : F) < k_S) :
    let S := naiveQuadElastance S_base k_S
    let q0 : F := 0
    let q1 : F := 2
    let q2 : F := 0
    let q3 : F := -(1 : F)
    let q4 : F := 0
    let s0 : F := 0
    let s1 : F := 1
    let s2 : F := 2
    let s3 : F := 1
    let s4 : F := 0
    let dt1 : F := 1
    let dt2 : F := 1
    let dt3 : F := 2
    let dt4 : F := 2
    let i1 : F := 2
    let i2 : F := -(2 : F)
    let i3 : F := -((1 : F) / 2)
    let i4 : F := (1 : F) / 2
    let v1 := vBarNaiveMemC (S s0) (S s1) q0 q1
    let v2 := vBarNaiveMemC (S s1) (S s2) q1 q2
    let v3 := vBarNaiveMemC (S s2) (S s3) q2 q3
    let v4 := vBarNaiveMemC (S s3) (S s4) q3 q4
    let W_elec_in :=
      ((dt1 * (v1 * i1) + dt2 * (v2 * i2)) + dt3 * (v3 * i3)) + dt4 * (v4 * i4)
    (∀ sigma : F, S_base ≤ S sigma ∧ (0 : F) < S sigma) ∧
    (∀ sigma0 sigma1 qa qb : F,
      ((S sigma1 * sq qb) / 2 - (S sigma0 * sq qa) / 2) -
        vBarNaiveMemC (S sigma0) (S sigma1) qa qb * (qb - qa) =
        ((S sigma1 - S sigma0) * (sq qb + sq qa)) / 4) ∧
    (((0 : F) < dt1 ∧ (0 : F) < dt2 ∧ (0 : F) < dt3 ∧ (0 : F) < dt4) ∧
     (q1 - q0 = dt1 * i1 ∧ q2 - q1 = dt2 * i2 ∧
      q3 - q2 = dt3 * i3 ∧ q4 - q3 = dt4 * i4) ∧
     (s1 - s0 = dt1 * ((q1 + q0) / 2) ∧ s2 - s1 = dt2 * ((q2 + q1) / 2) ∧
      s3 - s2 = dt3 * ((q3 + q2) / 2) ∧ s4 - s3 = dt4 * ((q4 + q3) / 2)) ∧
     (q4 = q0 ∧ s4 = s0)) ∧
    (W_elec_in = -(3 * k_S) ∧ W_elec_in < 0) := by
  intro S q0 q1 q2 q3 q4 s0 s1 s2 s3 s4 dt1 dt2 dt3 dt4 i1 i2 i3 i4 v1 v2 v3 v4 W_elec_in
  have hS_pos : ∀ sigma : F, S_base ≤ S sigma ∧ (0 : F) < S sigma := by
    intro sigma
    have h_term_nn : (0 : F) ≤ k_S * sq sigma := mul_nonneg (le_of_lt hk_S) (sq_nonneg sigma)
    have h_le : S_base ≤ S sigma := by
      apply hyst_sub_nonneg_iff.mp
      show (0 : F) ≤ (S_base + k_S * sq sigma) - S_base
      rw [add_comm S_base _, add_sub_cancel]
      exact h_term_nn
    exact ⟨h_le, add_pos_of_pos_of_nonneg hS_base h_term_nn⟩
  have h_disc : ∀ sigma0 sigma1 qa qb : F,
      ((S sigma1 * sq qb) / 2 - (S sigma0 * sq qa) / 2) -
        vBarNaiveMemC (S sigma0) (S sigma1) qa qb * (qb - qa) =
        ((S sigma1 - S sigma0) * (sq qb + sq qa)) / 4 := by
    intro sigma0 sigma1 qa qb
    exact (emergent_naive_memcapacitor_step_discrepancy
      (S sigma0) (S sigma1) qa qb 1 (qb - qa) (one_mul _).symm).2.1
  have h_dt_pos : (0 : F) < dt1 ∧ (0 : F) < dt2 ∧ (0 : F) < dt3 ∧ (0 : F) < dt4 :=
    ⟨OrderedField.zero_lt_one, OrderedField.zero_lt_one, two_pos, two_pos⟩
  have hq1 : q1 - q0 = dt1 * i1 := by
    show (2 : F) - 0 = 1 * 2
    rw [sub_zero, one_mul]
  have hq2 : q2 - q1 = dt2 * i2 := by
    show (0 : F) - 2 = 1 * (-(2 : F))
    rw [sub_eq_add_neg, zero_add, one_mul]
  have hq3 : q3 - q2 = dt3 * i3 := by
    show (-(1 : F)) - 0 = 2 * (-((1 : F) / 2))
    rw [sub_zero, mul_neg, mul_div_cancel_left 1 two_ne_zero]
  have hq4 : q4 - q3 = dt4 * i4 := by
    show (0 : F) - (-(1 : F)) = 2 * ((1 : F) / 2)
    rw [sub_eq_add_neg, zero_add, neg_neg, mul_div_cancel_left 1 two_ne_zero]
  have hs1 : s1 - s0 = dt1 * ((q1 + q0) / 2) := by
    show (1 : F) - 0 = 1 * (((2 : F) + 0) / 2)
    rw [sub_zero, one_mul, add_zero, m42_div_self two_ne_zero]
  have hs2 : s2 - s1 = dt2 * ((q2 + q1) / 2) := by
    show ((1 : F) + 1) - 1 = 1 * (((0 : F) + 2) / 2)
    rw [add_sub_cancel, one_mul, zero_add, m42_div_self two_ne_zero]
  have hs3 : s3 - s2 = dt3 * ((q3 + q2) / 2) := by
    show (1 : F) - (1 + 1) = 2 * (((-(1 : F)) + 0) / 2)
    have h12 : (1 : F) - (1 + 1) = -(1 : F) := by
      rw [← neg_sub (1 + 1) 1, add_sub_cancel]
    rw [h12, add_zero, mul_div_cancel_left (-(1 : F)) two_ne_zero]
  have hs4 : s4 - s3 = dt4 * ((q4 + q3) / 2) := by
    show (0 : F) - 1 = 2 * (((0 : F) + (-(1 : F))) / 2)
    rw [sub_eq_add_neg 0 1, zero_add, mul_div_cancel_left (-(1 : F)) two_ne_zero]
  -- Evaluate total work via step discrepancy identity + exact state telescoping
  have hw1 := (emergent_naive_memcapacitor_step_discrepancy (S s0) (S s1) q0 q1 dt1 i1 hq1).2.2
  have hw2 := (emergent_naive_memcapacitor_step_discrepancy (S s1) (S s2) q1 q2 dt2 i2 hq2).2.2
  have hw3 := (emergent_naive_memcapacitor_step_discrepancy (S s2) (S s3) q2 q3 dt3 i3 hq3).2.2
  have hw4 := (emergent_naive_memcapacitor_step_discrepancy (S s3) (S s4) q3 q4 dt4 i4 hq4).2.2
  let U0 := uNaiveMemC (S s0) q0
  let U1 := uNaiveMemC (S s1) q1
  let U2 := uNaiveMemC (S s2) q2
  let U3 := uNaiveMemC (S s3) q3
  let A1 := naiveMemCStepAnomaly (S s0) (S s1) q0 q1
  let A2 := naiveMemCStepAnomaly (S s1) (S s2) q1 q2
  let A3 := naiveMemCStepAnomaly (S s2) (S s3) q2 q3
  let A4 := naiveMemCStepAnomaly (S s3) (S s0) q3 q0
  have h_w_tele : W_elec_in = -(((A1 + A2) + A3) + A4) := by
    unfold W_elec_in
    have hw4' : dt4 * (v4 * i4) = (U0 - U3) - A4 := hw4
    rw [hw1, hw2, hw3, hw4']
    calc ((((U1 - U0) - A1) + ((U2 - U1) - A2)) + ((U3 - U2) - A3)) + ((U0 - U3) - A4)
      _ = ((((U1 - U0) + (U2 - U1)) - (A1 + A2)) + ((U3 - U2) - A3)) + ((U0 - U3) - A4) := by
          rw [sub_add_sub_comm (U1 - U0) A1 (U2 - U1) A2]
      _ = (((U2 - U0) - (A1 + A2)) + ((U3 - U2) - A3)) + ((U0 - U3) - A4) := by
          rw [add_comm (U1 - U0) (U2 - U1), sub_add_sub_cancel U2 U1 U0]
      _ = (((U2 - U0) + (U3 - U2)) - ((A1 + A2) + A3)) + ((U0 - U3) - A4) := by
          rw [sub_add_sub_comm (U2 - U0) (A1 + A2) (U3 - U2) A3]
      _ = ((U3 - U0) - ((A1 + A2) + A3)) + ((U0 - U3) - A4) := by
          rw [add_comm (U2 - U0) (U3 - U2), sub_add_sub_cancel U3 U2 U0]
      _ = ((U3 - U0) + (U0 - U3)) - (((A1 + A2) + A3) + A4) := by
          rw [sub_add_sub_comm (U3 - U0) ((A1 + A2) + A3) (U0 - U3) A4]
      _ = -(((A1 + A2) + A3) + A4) := by
          rw [sub_add_sub_cancel U3 U0 U3, sub_self, sub_eq_add_neg, zero_add]
  have h_sq0 : sq (0 : F) = 0 := mul_zero 0
  have h_sq1 : sq (1 : F) = 1 := mul_one 1
  have h_sqn1 : sq (-(1 : F)) = 1 := by
    unfold sq
    rw [neg_mul_neg, mul_one]
  have h_sq2 : sq (2 : F) = 4 := m42_two_mul_two
  have h_dS1 : S s1 - S s0 = k_S := by
    show (S_base + k_S * sq (1 : F)) - (S_base + k_S * sq (0 : F)) = k_S
    rw [h_sq1, h_sq0, mul_one, mul_zero, add_zero, add_comm S_base k_S, add_sub_cancel]
  have h_dS2 : S s2 - S s1 = 3 * k_S := by
    show (S_base + k_S * sq (2 : F)) - (S_base + k_S * sq (1 : F)) = 3 * k_S
    rw [h_sq2, h_sq1, ← sub_add_sub_comm S_base S_base (k_S * 4) (k_S * 1),
        sub_self, zero_add, ← mul_sub k_S 4 1, m42_four_sub_one, mul_comm]
  have h_dS3 : S s3 - S s2 = -(3 * k_S) := by
    show S s1 - S s2 = -(3 * k_S)
    rw [← neg_sub (S s2) (S s1), h_dS2]
  have h_dS4 : S s0 - S s3 = -k_S := by
    show S s0 - S s1 = -k_S
    rw [← neg_sub (S s1) (S s0), h_dS1]
  have hA1 : A1 = k_S := by
    show ((S s1 - S s0) * (sq (2 : F) + sq (0 : F))) / 4 = k_S
    rw [h_dS1, h_sq2, h_sq0, add_zero, mul_div_cancel_right k_S four_ne_zero]
  have hA2 : A2 = 3 * k_S := by
    show ((S s2 - S s1) * (sq (0 : F) + sq (2 : F))) / 4 = 3 * k_S
    rw [h_dS2, h_sq0, h_sq2, zero_add, mul_div_cancel_right (3 * k_S) four_ne_zero]
  have hA3 : A3 = (-(3 * k_S)) / 4 := by
    show ((S s3 - S s2) * (sq (-(1 : F)) + sq (0 : F))) / 4 = (-(3 * k_S)) / 4
    rw [h_dS3, h_sqn1, h_sq0, add_zero, mul_one]
  have hA4 : A4 = (-k_S) / 4 := by
    show ((S s0 - S s3) * (sq (0 : F) + sq (-(1 : F)))) / 4 = (-k_S) / 4
    rw [h_dS4, h_sq0, h_sqn1, zero_add, mul_one]
  have h_13_kS : k_S + 3 * k_S = 4 * k_S := by
    calc k_S + 3 * k_S
      _ = 1 * k_S + 3 * k_S := by rw [one_mul]
      _ = (1 + 3) * k_S := (add_mul 1 3 k_S).symm
      _ = 4 * k_S := by rw [m42_one_add_three]
  have hA34 : A3 + A4 = -k_S := by
    rw [hA3, hA4, ← m42_add_div, ← neg_add (3 * k_S) k_S,
        add_comm (3 * k_S) k_S, h_13_kS, m42_neg_div,
        mul_comm 4 k_S, mul_div_cancel_right k_S four_ne_zero]
  have h_Asum : ((A1 + A2) + A3) + A4 = 3 * k_S := by
    rw [add_assoc (A1 + A2) A3 A4, hA1, hA2, h_13_kS, hA34,
        ← m42_three_add_one, add_mul 3 1 k_S, one_mul,
        add_assoc (3 * k_S) k_S (-k_S), add_neg_cancel, add_zero]
  have hW_eq : W_elec_in = -(3 * k_S) := by
    rw [h_w_tele, h_Asum]
  have hW_lt : W_elec_in < 0 := by
    rw [hW_eq]
    exact m42_neg_lt_zero_of_pos (OrderedField.mul_pos three_pos hk_S)
  exact ⟨hS_pos, h_disc, ⟨h_dt_pos, ⟨hq1, hq2, hq3, hq4⟩, ⟨hs1, hs2, hs3, hs4⟩, ⟨rfl, rfl⟩⟩,
    ⟨hW_eq, hW_lt⟩⟩

/-- **Theorem 42.4 (`emergent_naive_meminductor_free_energy_violation`)**:
    Exact Magnetic Dual Active-Pump No-Go Theorem for Naive Stateless Meminductors:
    For any naive flux-controlled meminductor `i_bar = ((Γ(ρ₁) + Γ(ρ₀)) / 2) · ((Φ₁ + Φ₀) / 2)`
    with Faraday linkage `Φ₁ - Φ₀ = dt · v_bar`, time-integrated flux memory `ρ₁ - ρ₀ = dt · ((Φ₁ + Φ₀) / 2)`,
    and globally positive inverse inductance `Γ(ρ) = Γ_base + k_G · ρ²` (`0 < Γ_base`, `0 < k_G`),
    the exact 4-step closed `(Φ, ρ)` cycle `(0, 0) → (2, 1) → (0, 2) → (-1, 1) → (0, 0)` yields
    `W_mag_in = -(3 * k_G) < 0` (spontaneous active magnetic power generation out of nothing). -/
theorem emergent_naive_meminductor_free_energy_violation
    {Gamma_base k_G : F} (hG_base : (0 : F) < Gamma_base) (hk_G : (0 : F) < k_G) :
    let Gamma := naiveQuadElastance Gamma_base k_G
    let Phi0 : F := 0
    let Phi1 : F := 2
    let Phi2 : F := 0
    let Phi3 : F := -(1 : F)
    let Phi4 : F := 0
    let r0 : F := 0
    let r1 : F := 1
    let r2 : F := 2
    let r3 : F := 1
    let r4 : F := 0
    let dt1 : F := 1
    let dt2 : F := 1
    let dt3 : F := 2
    let dt4 : F := 2
    let v1 : F := 2
    let v2 : F := -(2 : F)
    let v3 : F := -((1 : F) / 2)
    let v4 : F := (1 : F) / 2
    let i1 := vBarNaiveMemC (Gamma r0) (Gamma r1) Phi0 Phi1
    let i2 := vBarNaiveMemC (Gamma r1) (Gamma r2) Phi1 Phi2
    let i3 := vBarNaiveMemC (Gamma r2) (Gamma r3) Phi2 Phi3
    let i4 := vBarNaiveMemC (Gamma r3) (Gamma r4) Phi3 Phi4
    let W_mag_in :=
      ((dt1 * (v1 * i1) + dt2 * (v2 * i2)) + dt3 * (v3 * i3)) + dt4 * (v4 * i4)
    (∀ rho : F, Gamma_base ≤ Gamma rho ∧ (0 : F) < Gamma rho) ∧
    (∀ rho0 rho1 Pa Pb : F,
      ((Gamma rho1 * sq Pb) / 2 - (Gamma rho0 * sq Pa) / 2) -
        vBarNaiveMemC (Gamma rho0) (Gamma rho1) Pa Pb * (Pb - Pa) =
        ((Gamma rho1 - Gamma rho0) * (sq Pb + sq Pa)) / 4) ∧
    (Phi4 = Phi0 ∧ r4 = r0) ∧
    (W_mag_in = -(3 * k_G) ∧ W_mag_in < 0) := by
  intro Gamma Phi0 Phi1 Phi2 Phi3 Phi4 r0 r1 r2 r3 r4 dt1 dt2 dt3 dt4 v1 v2 v3 v4 i1 i2 i3 i4 W_mag_in
  have h_dual := emergent_naive_memcapacitor_free_energy_violation hG_base hk_G
  have h_comm_W :
      W_mag_in =
        ((dt1 * (i1 * v1) + dt2 * (i2 * v2)) + dt3 * (i3 * v3)) + dt4 * (i4 * v4) := by
    unfold W_mag_in
    rw [mul_comm v1 i1, mul_comm v2 i2, mul_comm v3 i3, mul_comm v4 i4]
  rw [h_comm_W]
  exact ⟨h_dual.1, h_dual.2.1, ⟨rfl, rfl⟩, h_dual.2.2.2⟩

/-! ### 42.2 Thermodynamically Consistent Ferroelectric-Poling / Viscoelastic Memcapacitor -/

/-- Joint Helmholtz free energy of a thermodynamically consistent ferroelectric-poling /
    viscoelastic-membrane memcapacitor with terminal charge `q` and internal domain coordinate `z`:
    `U_memC(q, z) = ((S_min + ds · z²) · q²) / 2 + (k_z · z²) / 2`. -/
def uMemcapacitor (S_min ds k_z q z : F) : F :=
  ((S_min + ds * sq z) * sq q) / 2 + (k_z * sq z) / 2

/-- History-dependent effective step elastance `S_eff(z₀, z₁) = S_min + ds · ((z₁² + z₀²) / 2)`. -/
def memcapacitorElastance (S_min ds z0 z1 : F) : F :=
  S_min + ds * ((sq z1 + sq z0) / 2)

/-- Charge-modulated effective internal domain restoring stiffness
    `K_eff(q₀, q₁) = k_z + ds · ((q₁² + q₀²) / 2)`. -/
def memcapacitorDomainStiffness (k_z ds q0 q1 : F) : F :=
  k_z + ds * ((sq q1 + sq q0) / 2)

/-- Conjugate thermodynamic restoring + electrostrictive force on internal coordinate `z`:
    `f_z(q₀, q₁, z₀, z₁) = (k_z + ds · ((q₁² + q₀²) / 2)) · ((z₁ + z₀) / 2)`. -/
def memcapacitorDomainForce (k_z ds q0 q1 z0 z1 : F) : F :=
  memcapacitorDomainStiffness k_z ds q0 q1 * ((z1 + z0) / 2)

/-- Per-step internal Landau-Khalatnikov / viscoelastic domain-wall relaxation heat:
    `Q_domain = (η_z · (z₁ - z₀)²) / dt`. -/
def memcapacitorDomainDiss (eta_z dt z0 z1 : F) : F :=
  (eta_z * sq (z1 - z0)) / dt

/-- **Theorem 42.5 (`emergent_memcapacitor_free_energy_gradient_and_positivity`)**:
    Exact Joint Variational Discrete Gradient & Positivity of `uMemcapacitor`:
    For all parameters `S_min ds k_z : F` and states `(q0, z0), (q1, z1) : F`:
    1. **Exact Discrete Partial-Gradient Identity** (zero calculus assumed!):
       `uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0 = (memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2)) * (q1 - q0) + memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0)`;
    2. When `0 < S_min`, `0 ≤ ds`, `0 ≤ k_z`:
       - `uMemcapacitor S_min ds k_z 0 0 = 0`,
       - `0 ≤ uMemcapacitor S_min ds k_z q z` for all `q, z : F`,
       - `0 < uMemcapacitor S_min ds k_z q z` whenever `q ≠ 0`,
       - `S_min ≤ memcapacitorElastance S_min ds z0 z1` and `0 < memcapacitorElastance S_min ds z0 z1`. -/
theorem emergent_memcapacitor_free_energy_gradient_and_positivity
    (S_min ds k_z : F) :
    (∀ q0 q1 z0 z1 : F,
      uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0 =
        (memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2)) * (q1 - q0) +
          memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0)) ∧
    ((0 : F) < S_min → (0 : F) ≤ ds → (0 : F) ≤ k_z →
      uMemcapacitor S_min ds k_z 0 0 = 0 ∧
      (∀ q z : F, (0 : F) ≤ uMemcapacitor S_min ds k_z q z) ∧
      (∀ q z : F, q ≠ 0 → (0 : F) < uMemcapacitor S_min ds k_z q z) ∧
      (∀ z0 z1 : F,
        S_min ≤ memcapacitorElastance S_min ds z0 z1 ∧
        (0 : F) < memcapacitorElastance S_min ds z0 z1)) := by
  have h_grad : ∀ q0 q1 z0 z1 : F,
      uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0 =
        (memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2)) * (q1 - q0) +
          memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0) := by
    intro q0 q1 z0 z1
    unfold uMemcapacitor memcapacitorElastance memcapacitorDomainForce memcapacitorDomainStiffness
    have h_s_quad :
        (S_min * sq q1) / 2 - (S_min * sq q0) / 2 =
          (S_min * ((q1 + q0) / 2)) * (q1 - q0) := by
      rw [midpoint_quadratic_diff S_min q1 q0,
          mul_assoc S_min (q1 - q0) ((q1 + q0) / 2),
          mul_comm (q1 - q0) ((q1 + q0) / 2),
          ← mul_assoc S_min ((q1 + q0) / 2) (q1 - q0)]
    have h_k_quad :
        (k_z * sq z1) / 2 - (k_z * sq z0) / 2 =
          (k_z * ((z1 + z0) / 2)) * (z1 - z0) := by
      rw [midpoint_quadratic_diff k_z z1 z0,
          mul_assoc k_z (z1 - z0) ((z1 + z0) / 2),
          mul_comm (z1 - z0) ((z1 + z0) / 2),
          ← mul_assoc k_z ((z1 + z0) / 2) (z1 - z0)]
    have h_zq_bilin :
        ((ds * sq z1) * sq q1) / 2 - ((ds * sq z0) * sq q0) / 2 =
          ((ds * ((sq z1 + sq z0) / 2)) * ((q1 + q0) / 2)) * (q1 - q0) +
          ((ds * ((sq q1 + sq q0) / 2)) * ((z1 + z0) / 2)) * (z1 - z0) := by
      have h_b := bilinear_midpoint_diff (sq z0) (sq z1) (sq q0) (sq q1)
      have h_half_b :
          (sq z1 * sq q1 - sq z0 * sq q0) / 2 =
            (((sq z1 + sq z0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
            (((sq q1 + sq q0) / 2) * ((z1 + z0) / 2)) * (z1 - z0) := by
        calc (sq z1 * sq q1 - sq z0 * sq q0) / 2
          _ = (((sq z1 + sq z0) / 2) * (sq q1 - sq q0) +
               (sq z1 - sq z0) * ((sq q1 + sq q0) / 2)) / 2 := by rw [h_b]
          _ = (((sq z1 + sq z0) / 2) * (sq q1 - sq q0)) / 2 +
              ((sq z1 - sq z0) * ((sq q1 + sq q0) / 2)) / 2 := m42_add_div _ _ 2
          _ = ((sq z1 + sq z0) / 2) * ((sq q1 - sq q0) / 2) +
              ((sq q1 + sq q0) / 2) * ((sq z1 - sq z0) / 2) := by
              rw [div_eq_mul_inv (((sq z1 + sq z0) / 2) * (sq q1 - sq q0)) 2,
                  mul_assoc ((sq z1 + sq z0) / 2) (sq q1 - sq q0) (inv 2),
                  ← div_eq_mul_inv (sq q1 - sq q0) 2,
                  mul_comm (sq z1 - sq z0) ((sq q1 + sq q0) / 2),
                  div_eq_mul_inv (((sq q1 + sq q0) / 2) * (sq z1 - sq z0)) 2,
                  mul_assoc ((sq q1 + sq q0) / 2) (sq z1 - sq z0) (inv 2),
                  ← div_eq_mul_inv (sq z1 - sq z0) 2]
          _ = (((sq z1 + sq z0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
              (((sq q1 + sq q0) / 2) * ((z1 + z0) / 2)) * (z1 - z0) := by
              rw [m42_half_diff_sq q0 q1, m42_half_diff_sq z0 z1,
                  ← mul_assoc ((sq z1 + sq z0) / 2) ((q1 + q0) / 2) (q1 - q0),
                  ← mul_assoc ((sq q1 + sq q0) / 2) ((z1 + z0) / 2) (z1 - z0)]
      calc ((ds * sq z1) * sq q1) / 2 - ((ds * sq z0) * sq q0) / 2
        _ = (ds * (sq z1 * sq q1) - ds * (sq z0 * sq q0)) / 2 := by
            rw [mul_assoc ds (sq z1) (sq q1), mul_assoc ds (sq z0) (sq q0), m42_sub_div]
        _ = ds * ((sq z1 * sq q1 - sq z0 * sq q0) / 2) := by
            rw [← mul_sub ds, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]
        _ = ds * ((((sq z1 + sq z0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
                  (((sq q1 + sq q0) / 2) * ((z1 + z0) / 2)) * (z1 - z0)) := by
            rw [h_half_b]
        _ = ((ds * ((sq z1 + sq z0) / 2)) * ((q1 + q0) / 2)) * (q1 - q0) +
            ((ds * ((sq q1 + sq q0) / 2)) * ((z1 + z0) / 2)) * (z1 - z0) := by
            rw [mul_add ds,
                ← mul_assoc ds (((sq z1 + sq z0) / 2) * ((q1 + q0) / 2)) (q1 - q0),
                ← mul_assoc ds ((sq z1 + sq z0) / 2) ((q1 + q0) / 2),
                ← mul_assoc ds (((sq q1 + sq q0) / 2) * ((z1 + z0) / 2)) (z1 - z0),
                ← mul_assoc ds ((sq q1 + sq q0) / 2) ((z1 + z0) / 2)]
    have h_u1 :
        ((S_min + ds * sq z1) * sq q1) / 2 =
          (S_min * sq q1) / 2 + ((ds * sq z1) * sq q1) / 2 := by
      rw [add_mul, m42_add_div]
    have h_u0 :
        ((S_min + ds * sq z0) * sq q0) / 2 =
          (S_min * sq q0) / 2 + ((ds * sq z0) * sq q0) / 2 := by
      rw [add_mul, m42_add_div]
    rw [h_u1, h_u0,
        ← sub_add_sub_comm
            ((S_min * sq q1) / 2 + ((ds * sq z1) * sq q1) / 2)
            ((S_min * sq q0) / 2 + ((ds * sq z0) * sq q0) / 2)
            ((k_z * sq z1) / 2) ((k_z * sq z0) / 2),
        ← sub_add_sub_comm
            ((S_min * sq q1) / 2) ((S_min * sq q0) / 2)
            (((ds * sq z1) * sq q1) / 2) (((ds * sq z0) * sq q0) / 2),
        h_s_quad, h_zq_bilin, h_k_quad]
    let Aq := (S_min * ((q1 + q0) / 2)) * (q1 - q0)
    let Bq := ((ds * ((sq z1 + sq z0) / 2)) * ((q1 + q0) / 2)) * (q1 - q0)
    let Bz := ((ds * ((sq q1 + sq q0) / 2)) * ((z1 + z0) / 2)) * (z1 - z0)
    let Az := (k_z * ((z1 + z0) / 2)) * (z1 - z0)
    calc (Aq + (Bq + Bz)) + Az
      _ = (Aq + Bq) + (Az + Bz) := by
          rw [← add_assoc Aq Bq Bz, add_assoc (Aq + Bq) Bz Az, add_comm Bz Az]
      _ = ((S_min + ds * ((sq z1 + sq z0) / 2)) * ((q1 + q0) / 2)) * (q1 - q0) +
          ((k_z + ds * ((sq q1 + sq q0) / 2)) * ((z1 + z0) / 2)) * (z1 - z0) := by
          unfold Aq Bq Az Bz
          rw [← add_mul (S_min * ((q1 + q0) / 2)) _ (q1 - q0),
              ← add_mul S_min (ds * ((sq z1 + sq z0) / 2)) ((q1 + q0) / 2),
              ← add_mul (k_z * ((z1 + z0) / 2)) _ (z1 - z0),
              ← add_mul k_z (ds * ((sq q1 + sq q0) / 2)) ((z1 + z0) / 2)]
  refine ⟨h_grad, ?_⟩
  intro hS hds hkz
  have h_zero : uMemcapacitor S_min ds k_z 0 0 = 0 := by
    unfold uMemcapacitor sq
    rw [mul_zero, mul_zero, mul_zero, div_eq_mul_inv 0 2, zero_mul, add_zero]
  have h_nn : ∀ q z : F, (0 : F) ≤ uMemcapacitor S_min ds k_z q z := by
    intro q z
    unfold uMemcapacitor
    have hSz_pos : (0 : F) < S_min + ds * sq z :=
      add_pos_of_pos_of_nonneg hS (mul_nonneg hds (sq_nonneg z))
    exact add_nonneg
      (m42_div_nonneg (mul_nonneg (le_of_lt hSz_pos) (sq_nonneg q)) two_pos)
      (m42_div_nonneg (mul_nonneg hkz (sq_nonneg z)) two_pos)
  have h_pos_q : ∀ q z : F, q ≠ 0 → (0 : F) < uMemcapacitor S_min ds k_z q z := by
    intro q z hq
    unfold uMemcapacitor
    have hSz_pos : (0 : F) < S_min + ds * sq z :=
      add_pos_of_pos_of_nonneg hS (mul_nonneg hds (sq_nonneg z))
    exact add_pos_of_pos_of_nonneg
      (div_pos (OrderedField.mul_pos hSz_pos (sq_pos_of_ne_zero hq)) two_pos)
      (m42_div_nonneg (mul_nonneg hkz (sq_nonneg z)) two_pos)
  have h_elast : ∀ z0 z1 : F,
      S_min ≤ memcapacitorElastance S_min ds z0 z1 ∧
      (0 : F) < memcapacitorElastance S_min ds z0 z1 := by
    intro z0 z1
    unfold memcapacitorElastance
    have h_mod_nn : (0 : F) ≤ ds * ((sq z1 + sq z0) / 2) :=
      mul_nonneg hds (m42_div_nonneg (add_nonneg (sq_nonneg z1) (sq_nonneg z0)) two_pos)
    have h_le : S_min ≤ S_min + ds * ((sq z1 + sq z0) / 2) := by
      apply hyst_sub_nonneg_iff.mp
      rw [add_comm S_min _, add_sub_cancel]
      exact h_mod_nn
    exact ⟨h_le, add_pos_of_pos_of_nonneg hS h_mod_nn⟩
  exact ⟨h_zero, h_nn, h_pos_q, h_elast⟩

/-- **Theorem 42.6 (`emergent_thermodynamic_memcapacitor_passivity_and_pinched_hysteresis`)**:
    First- & Second-Law Compliant Ferroelectric / Viscoelastic Memcapacitor Theorem:
    Given `0 < S_min`, `0 ≤ ds`, `0 ≤ k_z`, `0 < eta_z`, `0 < dt`, charge continuity
    `q1 - q0 = dt * i_bar`, state-dependent elastance voltage law
    `v_bar = (S_min + ds * ((sq z1 + sq z0) / 2)) * ((q1 + q0) / 2)`, and overdamped
    domain-wall relaxation `eta_z * (z1 - z0) = -(dt * ((k_z + ds * ((sq q1 + sq q0) / 2)) * ((z1 + z0) / 2)))`:
    1. **Unconditional Elastance Positivity**: `S_min ≤ S_eff(z0, z1)` and `0 < S_eff(z0, z1)`;
    2. **Pinched `(0, 0)` Charge-Voltage Hysteresis**: `(q1 + q0) / 2 = 0 ↔ v_bar = 0` regardless
       of internal memory state `(z0, z1)`, while for `0 < ds` and `(q1 + q0) / 2 ≠ 0`, distinct
       internal domain amplitudes `sq z1 + sq z0 ≠ sq z1' + sq z0'` yield strictly distinct
       terminal voltages (history-dependent multi-valued pinched hysteresis);
    3. **Exact Discrete First-Law Energy Balance**:
       `(uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0) + (eta_z * sq (z1 - z0)) / dt = dt * (v_bar * i_bar)`;
    4. **Unconditional Second-Law Domain Dissipation Positivity**:
       `0 ≤ (eta_z * sq (z1 - z0)) / dt` and `(z1 ≠ z0 ↔ 0 < (eta_z * sq (z1 - z0)) / dt)`. -/
theorem emergent_thermodynamic_memcapacitor_passivity_and_pinched_hysteresis
    {S_min ds k_z eta_z dt q0 q1 z0 z1 v_bar i_bar : F}
    (hS_min : (0 : F) < S_min)
    (hds    : (0 : F) ≤ ds)
    (hk_z   : (0 : F) ≤ k_z)
    (heta_z : (0 : F) < eta_z)
    (hdt    : (0 : F) < dt)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_volt   : v_bar = memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2))
    (h_relax  : eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1)) :
    (S_min ≤ memcapacitorElastance S_min ds z0 z1 ∧
     (0 : F) < memcapacitorElastance S_min ds z0 z1) ∧
    (((q1 + q0) / 2 = 0 ↔ v_bar = 0) ∧
     (∀ z0' z1' : F, (0 : F) < ds → (q1 + q0) / 2 ≠ 0 →
       sq z1 + sq z0 ≠ sq z1' + sq z0' →
       v_bar ≠ memcapacitorElastance S_min ds z0' z1' * ((q1 + q0) / 2))) ∧
    ((uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0) +
       (eta_z * sq (z1 - z0)) / dt = dt * (v_bar * i_bar)) ∧
    ((0 : F) ≤ (eta_z * sq (z1 - z0)) / dt ∧
     (z1 ≠ z0 ↔ (0 : F) < (eta_z * sq (z1 - z0)) / dt)) := by
  have h_base := emergent_memcapacitor_free_energy_gradient_and_positivity S_min ds k_z
  have h_elast := (h_base.2 hS_min hds hk_z).2.2.2 z0 z1
  have hS_ne : memcapacitorElastance S_min ds z0 z1 ≠ 0 := ne_of_gt h_elast.2
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h_pinch : (q1 + q0) / 2 = 0 ↔ v_bar = 0 := by
    constructor
    · intro hq0
      rw [h_volt, hq0, mul_zero]
    · intro hv0
      rw [h_volt] at hv0
      apply eq_of_mul_right_cancel hS_ne
      rw [zero_mul, mul_comm ((q1 + q0) / 2) _, hv0]
  have h_branch_sep : ∀ z0' z1' : F, (0 : F) < ds → (q1 + q0) / 2 ≠ 0 →
      sq z1 + sq z0 ≠ sq z1' + sq z0' →
      v_bar ≠ memcapacitorElastance S_min ds z0' z1' * ((q1 + q0) / 2) := by
    intro z0' z1' hds_pos hq_ne hz_ne hv_eq
    rw [h_volt] at hv_eq
    have hS_eq : memcapacitorElastance S_min ds z0 z1 = memcapacitorElastance S_min ds z0' z1' :=
      eq_of_mul_right_cancel hq_ne hv_eq
    unfold memcapacitorElastance at hS_eq
    have h_ds_eq : ds * ((sq z1 + sq z0) / 2) = ds * ((sq z1' + sq z0') / 2) :=
      add_left_cancel hS_eq
    have h_half_eq : (sq z1 + sq z0) / 2 = (sq z1' + sq z0') / 2 := by
      apply eq_of_mul_right_cancel (ne_of_gt hds_pos)
      rw [mul_comm _ ds, h_ds_eq, mul_comm ds _]
    have h_sum_eq : sq z1 + sq z0 = sq z1' + sq z0' := by
      calc sq z1 + sq z0
        _ = ((sq z1 + sq z0) / 2) * 2 := (div_mul_cancel _ two_ne_zero).symm
        _ = ((sq z1' + sq z0') / 2) * 2 := by rw [h_half_eq]
        _ = sq z1' + sq z0' := div_mul_cancel _ two_ne_zero
    exact hz_ne h_sum_eq
  -- Domain-wall force work equals negative internal dissipation
  have h_force_diss :
      memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0) =
        -((eta_z * sq (z1 - z0)) / dt) := by
    apply eq_of_mul_right_cancel hdt_ne
    have h_lhs :
        (memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0)) * dt =
          -(eta_z * sq (z1 - z0)) := by
      calc (memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0)) * dt
        _ = (dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1) * (z1 - z0) := by
            rw [mul_comm _ dt, ← mul_assoc dt _ (z1 - z0)]
        _ = (-(eta_z * (z1 - z0))) * (z1 - z0) := by
            have h_neg_r : dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1 =
                -(eta_z * (z1 - z0)) := by
              rw [← neg_neg (dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1), ← h_relax]
            rw [h_neg_r]
        _ = -(eta_z * sq (z1 - z0)) := by
            unfold sq
            rw [neg_mul, mul_assoc]
    have h_rhs : (-((eta_z * sq (z1 - z0)) / dt)) * dt = -(eta_z * sq (z1 - z0)) := by
      rw [neg_mul, div_mul_cancel _ hdt_ne]
    exact h_lhs.trans h_rhs.symm
  have h_elec_work :
      (memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2)) * (q1 - q0) =
        dt * (v_bar * i_bar) := by
    rw [← h_volt, h_charge, mul_comm v_bar (dt * i_bar), mul_assoc dt i_bar v_bar,
        mul_comm i_bar v_bar]
  have h_balance :
      (uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0) +
        (eta_z * sq (z1 - z0)) / dt = dt * (v_bar * i_bar) := by
    rw [h_base.1 q0 q1 z0 z1, h_elec_work, h_force_diss, ← sub_eq_add_neg, sub_add_cancel]
  have h_diss_nn : (0 : F) ≤ (eta_z * sq (z1 - z0)) / dt :=
    m42_div_nonneg (mul_nonneg (le_of_lt heta_z) (sq_nonneg (z1 - z0))) hdt
  have h_diss_strict : z1 ≠ z0 ↔ (0 : F) < (eta_z * sq (z1 - z0)) / dt := by
    constructor
    · intro hne
      have h_dz_ne : z1 - z0 ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
      exact div_pos (OrderedField.mul_pos heta_z (sq_pos_of_ne_zero h_dz_ne)) hdt
    · intro hpos heq
      rw [heq, sub_self] at hpos
      unfold sq at hpos
      rw [mul_zero, mul_zero, div_eq_mul_inv 0 dt, zero_mul] at hpos
      exact OrderedField.lt_irrefl 0 hpos
  exact ⟨h_elast, ⟨h_pinch, h_branch_sep⟩, h_balance, ⟨h_diss_nn, h_diss_strict⟩⟩

/-- Closed-form implicit midpoint domain-wall update for a thermodynamic memcapacitor:
    `z₁ = ((2 η_z - dt · K_eff(q₀, q₁)) / (2 η_z + dt · K_eff(q₀, q₁))) · z₀`. -/
def memcapacitorImplicitDomainStep (k_z ds eta_z dt q0 q1 z0 : F) : F :=
  ((2 * eta_z - dt * memcapacitorDomainStiffness k_z ds q0 q1) /
   (2 * eta_z + dt * memcapacitorDomainStiffness k_z ds q0 q1)) * z0

/-- **Theorem 42.7 (`emergent_thermodynamic_memcapacitor_implicit_step_well_posed`)**:
    Unconditional Solvability & Uniqueness of the Implicit Domain-Wall Relaxation Step:
    For ANY `0 ≤ ds`, `0 ≤ k_z`, `0 < eta_z`, `0 < dt`, and arbitrary `(q0, q1, z0) : F`,
    the implicit denominator `2 * eta_z + dt * K_eff(q0, q1)` is strictly positive,
    `memcapacitorImplicitDomainStep` satisfies the exact relaxation equation, and it is the
    UNIQUE `z1 : F` satisfying `eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1)`. -/
theorem emergent_thermodynamic_memcapacitor_implicit_step_well_posed
    {ds k_z eta_z dt : F}
    (hds : (0 : F) ≤ ds) (hk_z : (0 : F) ≤ k_z)
    (heta_z : (0 : F) < eta_z) (hdt : (0 : F) < dt)
    (q0 q1 z0 : F) :
    let K_eff := memcapacitorDomainStiffness k_z ds q0 q1
    let z_next := memcapacitorImplicitDomainStep k_z ds eta_z dt q0 q1 z0
    ((0 : F) < 2 * eta_z + dt * K_eff) ∧
    (eta_z * (z_next - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z_next)) ∧
    (∀ z1 : F,
      eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1) →
      z1 = z_next) := by
  intro K_eff z_next
  have hK_nn : (0 : F) ≤ K_eff := by
    unfold K_eff memcapacitorDomainStiffness
    exact add_nonneg hk_z
      (mul_nonneg hds (m42_div_nonneg (add_nonneg (sq_nonneg q1) (sq_nonneg q0)) two_pos))
  have hD_pos : (0 : F) < 2 * eta_z + dt * K_eff :=
    add_pos_of_pos_of_nonneg (OrderedField.mul_pos two_pos heta_z)
      (mul_nonneg (le_of_lt hdt) hK_nn)
  have hD_ne : 2 * eta_z + dt * K_eff ≠ 0 := ne_of_gt hD_pos
  -- Linear equivalence: relaxation law ↔ (2 * eta_z + dt * K_eff) * z1 = (2 * eta_z - dt * K_eff) * z0
  have h_lin_equiv : ∀ z1 : F,
      (eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1)) ↔
      ((2 * eta_z + dt * K_eff) * z1 = (2 * eta_z - dt * K_eff) * z0) := by
    intro z1
    unfold memcapacitorDomainForce
    show (eta_z * (z1 - z0) = -(dt * (K_eff * ((z1 + z0) / 2)))) ↔
         ((2 * eta_z + dt * K_eff) * z1 = (2 * eta_z - dt * K_eff) * z0)
    have h_rhs2 : (-(dt * (K_eff * ((z1 + z0) / 2)))) * 2 = -((dt * K_eff) * (z1 + z0)) := by
      rw [neg_mul, ← mul_assoc dt K_eff ((z1 + z0) / 2),
          mul_assoc (dt * K_eff) ((z1 + z0) / 2) 2,
          div_mul_cancel (z1 + z0) two_ne_zero]
    have h_lhs2 : (eta_z * (z1 - z0)) * 2 = (2 * eta_z) * z1 - (2 * eta_z) * z0 := by
      rw [mul_comm (eta_z * (z1 - z0)) 2, ← mul_assoc 2 eta_z (z1 - z0), mul_sub]
    constructor
    · intro h_eq
      have h2 : (eta_z * (z1 - z0)) * 2 = (-(dt * (K_eff * ((z1 + z0) / 2)))) * 2 :=
        congrArg (fun x => x * 2) h_eq
      rw [h_lhs2, h_rhs2, mul_add (dt * K_eff) z1 z0, neg_add] at h2
      have h3 := congrArg (fun x => (x + (2 * eta_z) * z0) + (dt * K_eff) * z1) h2
      dsimp only at h3
      rw [sub_add_cancel ((2 * eta_z) * z1) ((2 * eta_z) * z0),
          ← add_mul (2 * eta_z) (dt * K_eff) z1] at h3
      have h_r :
          (((-((dt * K_eff) * z1) + -((dt * K_eff) * z0)) + (2 * eta_z) * z0) +
            (dt * K_eff) * z1) =
          (2 * eta_z - dt * K_eff) * z0 := by
        rw [add_comm (-((dt * K_eff) * z1)) (-((dt * K_eff) * z0)),
            add_assoc (-((dt * K_eff) * z0)) (-((dt * K_eff) * z1)) ((2 * eta_z) * z0),
            add_comm (-((dt * K_eff) * z1)) ((2 * eta_z) * z0),
            ← add_assoc (-((dt * K_eff) * z0)) ((2 * eta_z) * z0) (-((dt * K_eff) * z1)),
            add_assoc (-((dt * K_eff) * z0) + (2 * eta_z) * z0) (-((dt * K_eff) * z1)) _,
            neg_add_cancel ((dt * K_eff) * z1), add_zero,
            add_comm (-((dt * K_eff) * z0)) ((2 * eta_z) * z0),
            ← sub_eq_add_neg ((2 * eta_z) * z0) ((dt * K_eff) * z0),
            ← sub_mul (2 * eta_z) (dt * K_eff) z0]
      rw [h_r] at h3
      exact h3
    · intro h_lin
      apply eq_of_mul_right_cancel two_ne_zero
      rw [h_lhs2, h_rhs2, mul_add (dt * K_eff) z1 z0, neg_add]
      rw [add_mul (2 * eta_z) (dt * K_eff) z1, sub_mul (2 * eta_z) (dt * K_eff) z0] at h_lin
      have h_sub := congrArg (fun x => (x - (dt * K_eff) * z1) - (2 * eta_z) * z0) h_lin
      dsimp only at h_sub
      rw [add_sub_cancel ((2 * eta_z) * z1) ((dt * K_eff) * z1)] at h_sub
      have h_r2 :
          (((2 * eta_z) * z0 - (dt * K_eff) * z0) - (dt * K_eff) * z1) - (2 * eta_z) * z0 =
            -((dt * K_eff) * z1) + -((dt * K_eff) * z0) := by
        rw [sub_eq_add_neg ((2 * eta_z) * z0) ((dt * K_eff) * z0),
            sub_eq_add_neg _ ((dt * K_eff) * z1),
            sub_eq_add_neg _ ((2 * eta_z) * z0),
            add_assoc ((2 * eta_z) * z0) (-((dt * K_eff) * z0)) (-((dt * K_eff) * z1)),
            add_assoc ((2 * eta_z) * z0) _ (-((2 * eta_z) * z0)),
            add_comm (-((dt * K_eff) * z0) + -((dt * K_eff) * z1)) (-((2 * eta_z) * z0)),
            ← add_assoc ((2 * eta_z) * z0) (-((2 * eta_z) * z0)) _,
            add_neg_cancel, zero_add, add_comm]
      rw [h_r2] at h_sub
      exact h_sub
  have h_znext_sat :
      eta_z * (z_next - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z_next) := by
    apply (h_lin_equiv z_next).mpr
    unfold z_next memcapacitorImplicitDomainStep
    show (2 * eta_z + dt * K_eff) * (((2 * eta_z - dt * K_eff) / (2 * eta_z + dt * K_eff)) * z0) =
         (2 * eta_z - dt * K_eff) * z0
    rw [← mul_assoc (2 * eta_z + dt * K_eff) _ z0, mul_div_cancel_left _ hD_ne]
  have h_uniq : ∀ z1 : F,
      eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1) →
      z1 = z_next := by
    intro z1 hz1
    have h1 := (h_lin_equiv z1).mp hz1
    have h2 := (h_lin_equiv z_next).mp h_znext_sat
    apply eq_of_mul_right_cancel hD_ne
    rw [mul_comm z1 _, h1, ← h2, mul_comm _ z_next]
  exact ⟨hD_pos, h_znext_sat, h_uniq⟩

/-- **Theorem 42.8 (`emergent_thermodynamic_memcapacitor_closed_cycle_passivity`)**:
    Multi-Step Trajectory Passivity & Closed-Cycle Hysteresis Area Positivity (Zero Perpetual Motion!):
    Along ANY `K`-step trajectory `(q k, z k)` of a thermodynamic memcapacitor (`0 < S_min`,
    `0 ≤ ds`, `0 ≤ k_z`, `0 < eta_z`, `∀ k, 0 < dt k`):
    1. **Exact `K`-Step First-Law Conservation**:
       `(U_memC(q_K, z_K) - U_memC(q_0, z_0)) + ∑_{k < K} (η_z · (z_{k+1} - z_k)²) / dt_k = ∑_{k < K} dt_k · (v_k · i_k)`;
    2. **Unconditional Zero-State Passivity**:
       Starting from `(q 0 = 0, z 0 = 0)`, `0 ≤ ∑_{k < K} dt_k · (v_k · i_k)` for ALL `K` and ALL waveforms;
    3. **Closed-Cycle Hysteresis Area Positivity**:
       Over ANY closed `(q, z)` cycle (`q K = q 0`, `z K = z 0`), net electrical work equals
       cumulative internal domain-wall relaxation heat `≥ 0`, and is **strictly positive (`> 0`)**
       whenever `z (k0.val + 1) ≠ z k0.val` on at least one step `k0 : Fin K`! -/
theorem emergent_thermodynamic_memcapacitor_closed_cycle_passivity
    {K : Nat} {S_min ds k_z eta_z : F}
    (hS_min : (0 : F) < S_min) (hds : (0 : F) ≤ ds)
    (hk_z : (0 : F) ≤ k_z) (heta_z : (0 : F) < eta_z)
    (q z : Nat → F) (dt v_bar i_bar : Fin K → F)
    (hdt     : ∀ k : Fin K, (0 : F) < dt k)
    (h_chg   : ∀ k : Fin K, q (k.val + 1) - q k.val = dt k * i_bar k)
    (h_volt  : ∀ k : Fin K,
      v_bar k = memcapacitorElastance S_min ds (z k.val) (z (k.val + 1)) *
                  ((q (k.val + 1) + q k.val) / 2))
    (h_relax : ∀ k : Fin K,
      eta_z * (z (k.val + 1) - z k.val) =
        -(dt k * memcapacitorDomainForce k_z ds (q k.val) (q (k.val + 1)) (z k.val) (z (k.val + 1)))) :
    let Q_diss := fun k : Fin K => (eta_z * sq (z (k.val + 1) - z k.val)) / dt k
    let dW     := fun k : Fin K => dt k * (v_bar k * i_bar k)
    ((uMemcapacitor S_min ds k_z (q K) (z K) - uMemcapacitor S_min ds k_z (q 0) (z 0)) +
       finSum K Q_diss = finSum K dW) ∧
    (q 0 = 0 → z 0 = 0 → (0 : F) ≤ finSum K dW) ∧
    (q K = q 0 → z K = z 0 →
      finSum K dW = finSum K Q_diss ∧
      (0 : F) ≤ finSum K dW ∧
      (∀ k0 : Fin K, z (k0.val + 1) ≠ z k0.val → (0 : F) < finSum K dW)) := by
  intro Q_diss dW
  have h_step : ∀ k : Fin K,
      ((uMemcapacitor S_min ds k_z (q (k.val + 1)) (z (k.val + 1)) -
        uMemcapacitor S_min ds k_z (q k.val) (z k.val)) + Q_diss k = dW k) ∧
      ((0 : F) ≤ Q_diss k ∧ (z (k.val + 1) ≠ z k.val ↔ (0 : F) < Q_diss k)) := by
    intro k
    have hm := emergent_thermodynamic_memcapacitor_passivity_and_pinched_hysteresis
      hS_min hds hk_z heta_z (hdt k) (h_chg k) (h_volt k) (h_relax k)
    exact ⟨hm.2.2.1, hm.2.2.2⟩
  have h_traj :
      (uMemcapacitor S_min ds k_z (q K) (z K) - uMemcapacitor S_min ds k_z (q 0) (z 0)) +
        finSum K Q_diss = finSum K dW := by
    rw [← m42_finSum_telescope_fwd K (fun n => uMemcapacitor S_min ds k_z (q n) (z n)),
        ← finSum_add]
    exact finSum_congr (fun k => (h_step k).1)
  have hQ_sum_nn : (0 : F) ≤ finSum K Q_diss :=
    finSum_nonneg K Q_diss (fun k => (h_step k).2.1)
  have h_base := (emergent_memcapacitor_free_energy_gradient_and_positivity S_min ds k_z).2
    hS_min hds hk_z
  have h_zero_pass : q 0 = 0 → z 0 = 0 → (0 : F) ≤ finSum K dW := by
    intro hq0 hz0
    rw [← h_traj, hq0, hz0, h_base.1, sub_zero]
    exact add_nonneg (h_base.2.1 (q K) (z K)) hQ_sum_nn
  have h_cycle : q K = q 0 → z K = z 0 →
      finSum K dW = finSum K Q_diss ∧
      (0 : F) ≤ finSum K dW ∧
      (∀ k0 : Fin K, z (k0.val + 1) ≠ z k0.val → (0 : F) < finSum K dW) := by
    intro hqK hzK
    have h_eq : finSum K dW = finSum K Q_diss := by
      rw [← h_traj, hqK, hzK, sub_self, zero_add]
    refine ⟨h_eq, ?_, ?_⟩
    · rw [h_eq]
      exact hQ_sum_nn
    · intro k0 hk0
      rw [h_eq]
      exact finSum_pos_of_pos_at K Q_diss (fun k => (h_step k).2.1) k0
        (((h_step k0).2.2).mp hk0)
  exact ⟨h_traj, h_zero_pass, h_cycle⟩

/-! ### 42.3 Exact Dual Thermodynamically Consistent Meminductor -/

/-- Joint magnetic + domain-wall Helmholtz free energy of a thermodynamically consistent
    magnetostrictive / ferromagnetic-domain meminductor in `(Phi, z_mag)` coordinates:
    `U_memL(Φ, z_mag) = ((Γ_min + dg · z_mag²) · Φ²) / 2 + (k_zm · z_mag²) / 2`. -/
def uMeminductor (Gamma_min dg k_zm Phi z_mag : F) : F :=
  ((Gamma_min + dg * sq z_mag) * sq Phi) / 2 + (k_zm * sq z_mag) / 2

/-- History-dependent effective step inverse inductance (magnetic reluctance)
    `Γ_eff(z₀, z₁) = Γ_min + dg · ((z₁² + z₀²) / 2)`. -/
def meminductorInvInductance (Gamma_min dg z0 z1 : F) : F :=
  Gamma_min + dg * ((sq z1 + sq z0) / 2)

/-- Conjugate thermodynamic magnetic-domain restoring + magnetostrictive force:
    `f_zm(Φ₀, Φ₁, z₀, z₁) = (k_zm + dg · ((Φ₁² + Φ₀²) / 2)) · ((z₁ + z₀) / 2)`. -/
def meminductorDomainForce (k_zm dg Phi0 Phi1 z0 z1 : F) : F :=
  (k_zm + dg * ((sq Phi1 + sq Phi0) / 2)) * ((z1 + z0) / 2)

/-- **Theorem 42.9 (`emergent_thermodynamic_meminductor_passivity_and_pinched_hysteresis`)**:
    Exact Magnetic Dual First- & Second-Law Compliant Meminductor Theorem:
    Given `0 < Gamma_min`, `0 ≤ dg`, `0 ≤ k_zm`, `0 < eta_zm`, `0 < dt`,
    Faraday flux linkage `Phi1 - Phi0 = dt * v_bar`, state-dependent inverse-inductance current law
    `i_bar = (Gamma_min + dg * ((sq z1 + sq z0) / 2)) * ((Phi1 + Phi0) / 2)`, and overdamped
    magnetic-domain relaxation `eta_zm * (z1 - z0) = -(dt * ((k_zm + dg * ((sq Phi1 + sq Phi0) / 2)) * ((z1 + z0) / 2)))`:
    1. **Unconditional Inverse-Inductance Positivity**: `Gamma_min ≤ Γ_eff(z0, z1)` and `0 < Γ_eff(z0, z1)`;
    2. **Pinched `(0, 0)` Flux-Current Hysteresis**: `(Phi1 + Phi0) / 2 = 0 ↔ i_bar = 0` regardless
       of magnetic memory state `(z0, z1)`, with distinct domain states yielding distinct currents
       whenever `0 < dg` and `(Phi1 + Phi0) / 2 ≠ 0`;
    3. **Exact Discrete First-Law Energy Balance**:
       `(uMeminductor Gamma_min dg k_zm Phi1 z1 - uMeminductor Gamma_min dg k_zm Phi0 z0) + (eta_zm * sq (z1 - z0)) / dt = dt * (v_bar * i_bar)`;
    4. **Unconditional Second-Law Magnetic-Domain Dissipation Positivity**:
       `0 ≤ (eta_zm * sq (z1 - z0)) / dt` and `(z1 ≠ z0 ↔ 0 < (eta_zm * sq (z1 - z0)) / dt)`. -/
theorem emergent_thermodynamic_meminductor_passivity_and_pinched_hysteresis
    {Gamma_min dg k_zm eta_zm dt Phi0 Phi1 z0 z1 v_bar i_bar : F}
    (hG_min  : (0 : F) < Gamma_min)
    (hdg     : (0 : F) ≤ dg)
    (hk_zm   : (0 : F) ≤ k_zm)
    (heta_zm : (0 : F) < eta_zm)
    (hdt     : (0 : F) < dt)
    (h_faraday : Phi1 - Phi0 = dt * v_bar)
    (h_curr    : i_bar = meminductorInvInductance Gamma_min dg z0 z1 * ((Phi1 + Phi0) / 2))
    (h_relax   : eta_zm * (z1 - z0) = -(dt * meminductorDomainForce k_zm dg Phi0 Phi1 z0 z1)) :
    (Gamma_min ≤ meminductorInvInductance Gamma_min dg z0 z1 ∧
     (0 : F) < meminductorInvInductance Gamma_min dg z0 z1) ∧
    (((Phi1 + Phi0) / 2 = 0 ↔ i_bar = 0) ∧
     (∀ z0' z1' : F, (0 : F) < dg → (Phi1 + Phi0) / 2 ≠ 0 →
       sq z1 + sq z0 ≠ sq z1' + sq z0' →
       i_bar ≠ meminductorInvInductance Gamma_min dg z0' z1' * ((Phi1 + Phi0) / 2))) ∧
    ((uMeminductor Gamma_min dg k_zm Phi1 z1 - uMeminductor Gamma_min dg k_zm Phi0 z0) +
       (eta_zm * sq (z1 - z0)) / dt = dt * (v_bar * i_bar)) ∧
    ((0 : F) ≤ (eta_zm * sq (z1 - z0)) / dt ∧
     (z1 ≠ z0 ↔ (0 : F) < (eta_zm * sq (z1 - z0)) / dt)) := by
  have h_dual := emergent_thermodynamic_memcapacitor_passivity_and_pinched_hysteresis
    (S_min := Gamma_min) (ds := dg) (k_z := k_zm) (eta_z := eta_zm) (dt := dt)
    (q0 := Phi0) (q1 := Phi1) (z0 := z0) (z1 := z1) (v_bar := i_bar) (i_bar := v_bar)
    hG_min hdg hk_zm heta_zm hdt h_faraday h_curr h_relax
  have h_bal :
      (uMeminductor Gamma_min dg k_zm Phi1 z1 - uMeminductor Gamma_min dg k_zm Phi0 z0) +
        (eta_zm * sq (z1 - z0)) / dt = dt * (v_bar * i_bar) := by
    show (uMemcapacitor Gamma_min dg k_zm Phi1 z1 - uMemcapacitor Gamma_min dg k_zm Phi0 z0) +
           (eta_zm * sq (z1 - z0)) / dt = dt * (v_bar * i_bar)
    rw [mul_comm v_bar i_bar]
    exact h_dual.2.2.1
  exact ⟨h_dual.1, h_dual.2.1, h_bal, h_dual.2.2.2⟩

/-- **Theorem 42.10 (`emergent_thermodynamic_meminductor_closed_cycle_passivity`)**:
    Multi-Step Trajectory Passivity & Closed-Cycle `(Φ, i)` Hysteresis Area Positivity for the
    Thermodynamic Meminductor: over ANY `K`-step trajectory `(Phi k, z_mag k)`, exact discrete
    First-Law conservation holds, zero-state energy input is unconditionally non-negative, and over
    any closed `(Phi, z_mag)` cycle, net electrical work equals cumulative magnetic-domain
    relaxation heat (`> 0` whenever `z_mag (k0.val + 1) ≠ z_mag k0.val`). -/
theorem emergent_thermodynamic_meminductor_closed_cycle_passivity
    {K : Nat} {Gamma_min dg k_zm eta_zm : F}
    (hG_min : (0 : F) < Gamma_min) (hdg : (0 : F) ≤ dg)
    (hk_zm : (0 : F) ≤ k_zm) (heta_zm : (0 : F) < eta_zm)
    (Phi z_mag : Nat → F) (dt v_bar i_bar : Fin K → F)
    (hdt      : ∀ k : Fin K, (0 : F) < dt k)
    (h_far    : ∀ k : Fin K, Phi (k.val + 1) - Phi k.val = dt k * v_bar k)
    (h_curr   : ∀ k : Fin K,
      i_bar k = meminductorInvInductance Gamma_min dg (z_mag k.val) (z_mag (k.val + 1)) *
                  ((Phi (k.val + 1) + Phi k.val) / 2))
    (h_relax  : ∀ k : Fin K,
      eta_zm * (z_mag (k.val + 1) - z_mag k.val) =
        -(dt k * meminductorDomainForce k_zm dg (Phi k.val) (Phi (k.val + 1))
                   (z_mag k.val) (z_mag (k.val + 1)))) :
    let Q_diss := fun k : Fin K => (eta_zm * sq (z_mag (k.val + 1) - z_mag k.val)) / dt k
    let dW     := fun k : Fin K => dt k * (v_bar k * i_bar k)
    ((uMeminductor Gamma_min dg k_zm (Phi K) (z_mag K) -
        uMeminductor Gamma_min dg k_zm (Phi 0) (z_mag 0)) +
       finSum K Q_diss = finSum K dW) ∧
    (Phi 0 = 0 → z_mag 0 = 0 → (0 : F) ≤ finSum K dW) ∧
    (Phi K = Phi 0 → z_mag K = z_mag 0 →
      finSum K dW = finSum K Q_diss ∧
      (0 : F) ≤ finSum K dW ∧
      (∀ k0 : Fin K, z_mag (k0.val + 1) ≠ z_mag k0.val → (0 : F) < finSum K dW)) := by
  intro Q_diss dW
  have h_dual := emergent_thermodynamic_memcapacitor_closed_cycle_passivity
    (K := K) (S_min := Gamma_min) (ds := dg) (k_z := k_zm) (eta_z := eta_zm)
    hG_min hdg hk_zm heta_zm Phi z_mag dt i_bar v_bar hdt h_far h_curr h_relax
  dsimp only at h_dual
  have h_w_eq : finSum K (fun k => dt k * (i_bar k * v_bar k)) = finSum K dW :=
    finSum_congr (fun k => by unfold dW; rw [mul_comm (i_bar k) (v_bar k)])
  rw [h_w_eq] at h_dual
  exact h_dual

/-! ### 42.4 Chua-Di Ventra Complete Four-Quadrant Periodic Table & Electromagnetic Involution Symmetry -/

/-- Chua's four fundamental circuit observables `(v, i, q, Phi)` at a two-terminal branch. -/
structure ChuaPortVariables (F : Type u) where
  v   : F
  i   : F
  q   : F
  Phi : F

/-- Electromagnetic duality involution `(v ↔ i, q ↔ Phi)` on Chua's four fundamental observables. -/
def chuaDualPort (p : ChuaPortVariables F) : ChuaPortVariables F :=
  { v := p.i, i := p.v, q := p.Phi, Phi := p.q }

/-- Quadrant I (Ohmic Resistor): `v_bar = R · i_bar`. -/
def IsChuaResistorStep (R v_bar i_bar : F) : Prop :=
  v_bar = R * i_bar

/-- Quadrant I Dual (Conductance): `i_bar = G · v_bar`. -/
def IsChuaConductanceStep (G v_bar i_bar : F) : Prop :=
  i_bar = G * v_bar

/-- Quadrant II (Capacitor with capacitance `C`):
    charge continuity `q₁ - q₀ = dt · i_bar` and midpoint constitutive law `C · v_bar = (q₁ + q₀) / 2`. -/
def IsChuaCapacitorStep (C dt q0 q1 v_bar i_bar : F) : Prop :=
  q1 - q0 = dt * i_bar ∧ C * v_bar = (q1 + q0) / 2

/-- Quadrant II Dual (Inductor with inductance `L`):
    Faraday linkage `Φ₁ - Φ₀ = dt · v_bar` and midpoint constitutive law `L · i_bar = (Φ₁ + Φ₀) / 2`. -/
def IsChuaInductorStep (L dt Phi0 Phi1 v_bar i_bar : F) : Prop :=
  Phi1 - Phi0 = dt * v_bar ∧ L * i_bar = (Phi1 + Phi0) / 2

/-- Quadrant III (Chua 1971 Charge-Controlled Memristor):
    `q₁ - q₀ = dt · i_bar`, `Φ_M(q₁) - Φ_M(q₀) = dt · v_bar`, and secant law
    `M_sec(q₀, q₁) · (q₁ - q₀) = Φ_M(q₁) - Φ_M(q₀)`. -/
def IsChuaChargeMemristorStep (Phi_M : F → F) (M_sec : F → F → F)
    (dt q0 q1 v_bar i_bar : F) : Prop :=
  q1 - q0 = dt * i_bar ∧
  Phi_M q1 - Phi_M q0 = dt * v_bar ∧
  M_sec q0 q1 * (q1 - q0) = Phi_M q1 - Phi_M q0

/-- Quadrant III Dual (Chua 1971 Flux-Controlled Memductor):
    `Φ₁ - Φ₀ = dt · v_bar`, `Q_W(Φ₁) - Q_W(Φ₀) = dt · i_bar`, and secant law
    `W_sec(Φ₀, Φ₁) · (Φ₁ - Φ₀) = Q_W(Φ₁) - Q_W(Φ₀)`. -/
def IsChuaFluxMemductorStep (Q_W : F → F) (W_sec : F → F → F)
    (dt Phi0 Phi1 v_bar i_bar : F) : Prop :=
  Phi1 - Phi0 = dt * v_bar ∧
  Q_W Phi1 - Q_W Phi0 = dt * i_bar ∧
  W_sec Phi0 Phi1 * (Phi1 - Phi0) = Q_W Phi1 - Q_W Phi0

/-- Quadrant IV (Di Ventra-Pershin-Chua Thermodynamic Memcapacitor):
    charge continuity, history-dependent elastance voltage law, and internal domain relaxation. -/
def IsChuaThermoMemcapacitorStep
    (S_min ds k_z eta_z dt q0 q1 z0 z1 v_bar i_bar : F) : Prop :=
  q1 - q0 = dt * i_bar ∧
  v_bar = memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2) ∧
  eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1)

/-- Quadrant IV Dual (Di Ventra-Pershin-Chua Thermodynamic Meminductor):
    Faraday flux linkage, history-dependent inverse-inductance current law, and magnetic-domain relaxation. -/
def IsChuaThermoMeminductorStep
    (Gamma_min dg k_zm eta_zm dt Phi0 Phi1 z0 z1 v_bar i_bar : F) : Prop :=
  Phi1 - Phi0 = dt * v_bar ∧
  i_bar = meminductorInvInductance Gamma_min dg z0 z1 * ((Phi1 + Phi0) / 2) ∧
  eta_zm * (z1 - z0) = -(dt * meminductorDomainForce k_zm dg Phi0 Phi1 z0 z1)

/-- **Theorem 42.11 (`emergent_chua_four_element_duality_symmetry`)**:
    **Chua-Di Ventra Complete Four-Quadrant Periodic Table Involution & Duality Master Theorem**:
    Under the electromagnetic duality involution `(v ↔ i, q ↔ Phi, C ↔ L, R ↔ G, M ↔ W, S_memC ↔ Γ_memL)`:
    1. **Exact Port Involution & Power Invariance**:
       `chuaDualPort (chuaDualPort p) = p` and `(chuaDualPort p).v * (chuaDualPort p).i = p.v * p.i`;
    2. **Kinematic Charge-Continuity ↔ Faraday-Induction Duality**:
       `(p1.q - p0.q = dt * p_bar.i ∧ p1.Phi - p0.Phi = dt * p_bar.v) ↔ ((chuaDualPort p1).Phi - (chuaDualPort p0).Phi = dt * (chuaDualPort p_bar).v ∧ (chuaDualPort p1).q - (chuaDualPort p0).q = dt * (chuaDualPort p_bar).i)`;
    3. **Quadrant I Duality (Resistor ↔ Conductance)**:
       `IsChuaResistorStep R v i ↔ IsChuaConductanceStep R i v`, and under `R * G = 1` (`R ≠ 0`),
       `IsChuaResistorStep R v i ↔ IsChuaConductanceStep G v i` with identical Joule power `R * i² = G * v²`;
    4. **Quadrant II Duality (Capacitor ↔ Inductor)**:
       `IsChuaCapacitorStep C dt q0 q1 v i ↔ IsChuaInductorStep C dt q0 q1 i v`, with exact midpoint
       energy laws `0 < C → sq q1 / (2 * C) - sq q0 / (2 * C) = dt * (v * i)` and
       `0 < L → sq Phi1 / (2 * L) - sq Phi0 / (2 * L) = dt * (v * i)`;
    5. **Quadrant III Duality (Charge-Controlled Memristor ↔ Flux-Controlled Memductor)**:
       `IsChuaChargeMemristorStep Phi_M M_sec dt q0 q1 v i ↔ IsChuaFluxMemductorStep Phi_M M_sec dt q0 q1 i v`,
       and `0 < dt → IsChuaFluxMemductorStep Q_W W_sec dt Phi0 Phi1 v i → (i = W_sec Phi0 Phi1 * v ∧ (v = 0 → i = 0))`;
    6. **Quadrant IV Duality (Thermodynamic Memcapacitor ↔ Thermodynamic Meminductor)**:
       `IsChuaThermoMemcapacitorStep S_min ds k_z eta_z dt q0 q1 z0 z1 v i ↔ IsChuaThermoMeminductorStep S_min ds k_z eta_z dt q0 q1 z0 z1 i v`
       and `uMemcapacitor S_min ds k_z q z = uMeminductor S_min ds k_z q z`. -/
theorem emergent_chua_four_element_duality_symmetry :
    (∀ p : ChuaPortVariables F,
      chuaDualPort (chuaDualPort p) = p ∧
      (chuaDualPort p).v * (chuaDualPort p).i = p.v * p.i) ∧
    (∀ (p0 p1 p_bar : ChuaPortVariables F) (dt : F),
      (p1.q - p0.q = dt * p_bar.i ∧ p1.Phi - p0.Phi = dt * p_bar.v) ↔
      ((chuaDualPort p1).Phi - (chuaDualPort p0).Phi = dt * (chuaDualPort p_bar).v ∧
       (chuaDualPort p1).q - (chuaDualPort p0).q = dt * (chuaDualPort p_bar).i)) ∧
    ((∀ R v i : F, IsChuaResistorStep R v i ↔ IsChuaConductanceStep R i v) ∧
     (∀ R G v i : F, R * G = 1 →
       (IsChuaResistorStep R v i ↔ IsChuaConductanceStep G v i) ∧
       (IsChuaResistorStep R v i → R * sq i = G * sq v))) ∧
    ((∀ C dt q0 q1 v i : F,
        IsChuaCapacitorStep C dt q0 q1 v i ↔ IsChuaInductorStep C dt q0 q1 i v) ∧
     (∀ C dt q0 q1 v i : F, (0 : F) < C → IsChuaCapacitorStep C dt q0 q1 v i →
        sq q1 / (2 * C) - sq q0 / (2 * C) = dt * (v * i)) ∧
     (∀ L dt Phi0 Phi1 v i : F, (0 : F) < L → IsChuaInductorStep L dt Phi0 Phi1 v i →
        sq Phi1 / (2 * L) - sq Phi0 / (2 * L) = dt * (v * i))) ∧
    ((∀ (Phi_M : F → F) (M_sec : F → F → F) (dt q0 q1 v i : F),
        IsChuaChargeMemristorStep Phi_M M_sec dt q0 q1 v i ↔
        IsChuaFluxMemductorStep Phi_M M_sec dt q0 q1 i v) ∧
     (∀ (Q_W : F → F) (W_sec : F → F → F) (dt Phi0 Phi1 v i : F),
        (0 : F) < dt → IsChuaFluxMemductorStep Q_W W_sec dt Phi0 Phi1 v i →
        i = W_sec Phi0 Phi1 * v ∧ (v = 0 → i = 0))) ∧
    ((∀ S_min ds k_z eta_z dt q0 q1 z0 z1 v i : F,
        IsChuaThermoMemcapacitorStep S_min ds k_z eta_z dt q0 q1 z0 z1 v i ↔
        IsChuaThermoMeminductorStep S_min ds k_z eta_z dt q0 q1 z0 z1 i v) ∧
     (∀ S_min ds k_z q z : F,
        uMemcapacitor S_min ds k_z q z = uMeminductor S_min ds k_z q z)) := by
  have h1 : ∀ p : ChuaPortVariables F,
      chuaDualPort (chuaDualPort p) = p ∧
      (chuaDualPort p).v * (chuaDualPort p).i = p.v * p.i := by
    intro p
    cases p with
    | mk v i q Phi =>
      exact ⟨rfl, mul_comm i v⟩
  have h2 : ∀ (p0 p1 p_bar : ChuaPortVariables F) (dt : F),
      (p1.q - p0.q = dt * p_bar.i ∧ p1.Phi - p0.Phi = dt * p_bar.v) ↔
      ((chuaDualPort p1).Phi - (chuaDualPort p0).Phi = dt * (chuaDualPort p_bar).v ∧
       (chuaDualPort p1).q - (chuaDualPort p0).q = dt * (chuaDualPort p_bar).i) := by
    intro _ _ _ _
    exact Iff.rfl
  have h3_swap : ∀ R v i : F, IsChuaResistorStep R v i ↔ IsChuaConductanceStep R i v :=
    fun _ _ _ => Iff.rfl
  have h3_inv : ∀ R G v i : F, R * G = 1 →
      (IsChuaResistorStep R v i ↔ IsChuaConductanceStep G v i) ∧
      (IsChuaResistorStep R v i → R * sq i = G * sq v) := by
    intro R G v i hRG
    unfold IsChuaResistorStep IsChuaConductanceStep
    refine ⟨?_, ?_⟩
    · constructor
      · intro hv
        calc i
          _ = 1 * i := (one_mul i).symm
          _ = (G * R) * i := by rw [mul_comm G R, hRG]
          _ = G * (R * i) := mul_assoc G R i
          _ = G * v := by rw [← hv]
      · intro hi
        calc v
          _ = 1 * v := (one_mul v).symm
          _ = (R * G) * v := by rw [hRG]
          _ = R * (G * v) := mul_assoc R G v
          _ = R * i := by rw [← hi]
    · intro hv
      unfold sq
      rw [hv, mul_mul_mul_comm R i R i, ← mul_assoc G (R * R) (i * i)]
      have hGR : G * (R * R) = R := by
        rw [← mul_assoc G R R, mul_comm G R, hRG, one_mul]
      rw [hGR]
  have h4_swap : ∀ C dt q0 q1 v i : F,
      IsChuaCapacitorStep C dt q0 q1 v i ↔ IsChuaInductorStep C dt q0 q1 i v :=
    fun _ _ _ _ _ _ => Iff.rfl
  have h4_cap : ∀ C dt q0 q1 v i : F, (0 : F) < C → IsChuaCapacitorStep C dt q0 q1 v i →
      sq q1 / (2 * C) - sq q0 / (2 * C) = dt * (v * i) := by
    intro C dt q0 q1 v i hC hcap
    have h2C_ne : 2 * C ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hC)
    apply eq_of_mul_right_cancel h2C_ne
    rw [sub_mul, div_mul_cancel _ h2C_ne, div_mul_cancel _ h2C_ne, ← m42_sum_mul_diff q1 q0]
    have hq_sum : q1 + q0 = 2 * (C * v) := by
      calc q1 + q0
        _ = 2 * ((q1 + q0) / 2) := (mul_div_cancel_left (q1 + q0) two_ne_zero).symm
        _ = 2 * (C * v) := by rw [← hcap.2]
    rw [hq_sum, hcap.1]
    calc (2 * (C * v)) * (dt * i)
      _ = ((2 * C) * v) * (dt * i) := by rw [← mul_assoc 2 C v]
      _ = ((2 * C) * dt) * (v * i) := mul_mul_mul_comm (2 * C) v dt i
      _ = (dt * (v * i)) * (2 * C) := by
          rw [mul_comm (2 * C) dt, mul_assoc dt (2 * C) (v * i),
              mul_comm (2 * C) (v * i), ← mul_assoc dt (v * i) (2 * C)]
  have h4_ind : ∀ L dt Phi0 Phi1 v i : F, (0 : F) < L → IsChuaInductorStep L dt Phi0 Phi1 v i →
      sq Phi1 / (2 * L) - sq Phi0 / (2 * L) = dt * (v * i) := by
    intro L dt Phi0 Phi1 v i hL hind
    rw [mul_comm v i]
    exact h4_cap L dt Phi0 Phi1 i v hL hind
  have h5_swap : ∀ (Phi_M : F → F) (M_sec : F → F → F) (dt q0 q1 v i : F),
      IsChuaChargeMemristorStep Phi_M M_sec dt q0 q1 v i ↔
      IsChuaFluxMemductorStep Phi_M M_sec dt q0 q1 i v :=
    fun _ _ _ _ _ _ _ => Iff.rfl
  have h5_memd : ∀ (Q_W : F → F) (W_sec : F → F → F) (dt Phi0 Phi1 v i : F),
      (0 : F) < dt → IsChuaFluxMemductorStep Q_W W_sec dt Phi0 Phi1 v i →
      i = W_sec Phi0 Phi1 * v ∧ (v = 0 → i = 0) := by
    intro Q_W W_sec dt Phi0 Phi1 v i hdt hmd
    have hdt_ne : dt ≠ 0 := ne_of_gt hdt
    have hi_eq : i = W_sec Phi0 Phi1 * v := by
      apply eq_of_mul_right_cancel hdt_ne
      calc i * dt
        _ = dt * i := mul_comm i dt
        _ = Q_W Phi1 - Q_W Phi0 := hmd.2.1.symm
        _ = W_sec Phi0 Phi1 * (Phi1 - Phi0) := hmd.2.2.symm
        _ = W_sec Phi0 Phi1 * (dt * v) := by rw [hmd.1]
        _ = (W_sec Phi0 Phi1 * v) * dt := by
            rw [mul_comm dt v, ← mul_assoc (W_sec Phi0 Phi1) v dt]
    refine ⟨hi_eq, ?_⟩
    intro hv0
    rw [hi_eq, hv0, mul_zero]
  have h6_swap : ∀ S_min ds k_z eta_z dt q0 q1 z0 z1 v i : F,
      IsChuaThermoMemcapacitorStep S_min ds k_z eta_z dt q0 q1 z0 z1 v i ↔
      IsChuaThermoMeminductorStep S_min ds k_z eta_z dt q0 q1 z0 z1 i v :=
    fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
  have h6_u : ∀ S_min ds k_z q z : F,
      uMemcapacitor S_min ds k_z q z = uMeminductor S_min ds k_z q z :=
    fun _ _ _ _ _ => rfl
  exact ⟨h1, h2, ⟨h3_swap, h3_inv⟩, ⟨h4_swap, h4_cap, h4_ind⟩,
    ⟨h5_swap, h5_memd⟩, ⟨h6_swap, h6_u⟩⟩

/-- **Theorem 42.12 (`emergent_chua_periodic_table_unified_network_conservation`)**:
    **Whole-Graph Chua-Di Ventra Six-Element Network First- & Second-Law Conservation Theorem**:
    On ANY directed graph `G : CircuitGraph V E` where each edge `e : Fin E` houses a parallel
    Chua-Di Ventra composite branch (Ohmic Resistor + Capacitor + Inductor + Charge-Controlled
    Memristor + Thermodynamic Memcapacitor + Thermodynamic Meminductor + External Source `i_src e`)
    under KCL `∀ w, divergence G i_net w = 0` and conservative nodal drop `∀ e, v e = coboundary G phi e`:
    1. **Exact Whole-Network First-Law Balance**:
       `(U_total_1 - U_total_0) + Q_total_diss = finSum E (fun e => dt * (v e * i_src e))`;
    2. **Unconditional Whole-Network Second-Law Non-Negative Dissipation**: `0 ≤ Q_total_diss`;
    3. **Unforced Passive Decay**: if `∀ e, i_src e = 0`, then `U_total_1 ≤ U_total_0`! -/
theorem emergent_chua_periodic_table_unified_network_conservation
    {V E : Nat} (G : CircuitGraph V E)
    (phi : Fin V → F)
    (v i_net i_R i_C i_L i_M i_memC i_memL i_src : Fin E → F)
    (R C L M_bar S_min ds_C k_zC eta_zC Gamma_min dg_L k_zL eta_zL : Fin E → F)
    (Phi_M : Fin E → F → F) (M_sec : Fin E → F → F → F)
    (qC0 qC1 PhiL0 PhiL1 qM0 qM1 qMC0 qMC1 zC0 zC1 PhiML0 PhiML1 zL0 zL1 : Fin E → F)
    (dt : F)
    (hdt   : (0 : F) < dt)
    (h_kcl : ∀ w : Fin V, divergence G i_net w = 0)
    (h_pot : ∀ e : Fin E, v e = coboundary G phi e)
    (h_br  : ∀ e : Fin E,
      i_net e = (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e) - i_src e)
    (hR    : ∀ e : Fin E, (0 : F) ≤ R e ∧ IsChuaResistorStep (R e) (v e) (i_R e))
    (hC    : ∀ e : Fin E, (0 : F) < C e ∧ IsChuaCapacitorStep (C e) dt (qC0 e) (qC1 e) (v e) (i_C e))
    (hL    : ∀ e : Fin E, (0 : F) < L e ∧ IsChuaInductorStep (L e) dt (PhiL0 e) (PhiL1 e) (v e) (i_L e))
    (hM    : ∀ e : Fin E,
      (0 : F) ≤ M_bar e ∧ M_bar e = M_sec e (qM0 e) (qM1 e) ∧
      IsChuaChargeMemristorStep (Phi_M e) (M_sec e) dt (qM0 e) (qM1 e) (v e) (i_M e))
    (hMC   : ∀ e : Fin E,
      (0 : F) < S_min e ∧ (0 : F) ≤ ds_C e ∧ (0 : F) ≤ k_zC e ∧ (0 : F) < eta_zC e ∧
      IsChuaThermoMemcapacitorStep (S_min e) (ds_C e) (k_zC e) (eta_zC e) dt
        (qMC0 e) (qMC1 e) (zC0 e) (zC1 e) (v e) (i_memC e))
    (hML   : ∀ e : Fin E,
      (0 : F) < Gamma_min e ∧ (0 : F) ≤ dg_L e ∧ (0 : F) ≤ k_zL e ∧ (0 : F) < eta_zL e ∧
      IsChuaThermoMeminductorStep (Gamma_min e) (dg_L e) (k_zL e) (eta_zL e) dt
        (PhiML0 e) (PhiML1 e) (zL0 e) (zL1 e) (v e) (i_memL e)) :
    let uEdge0 := fun e : Fin E =>
      ((sq (qC0 e) / (2 * C e) + sq (PhiL0 e) / (2 * L e)) +
        uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC0 e) (zC0 e)) +
      uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML0 e) (zL0 e)
    let uEdge1 := fun e : Fin E =>
      ((sq (qC1 e) / (2 * C e) + sq (PhiL1 e) / (2 * L e)) +
        uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC1 e) (zC1 e)) +
      uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML1 e) (zL1 e)
    let qDissEdge := fun e : Fin E =>
      ((dt * (R e * sq (i_R e)) + dt * (M_bar e * sq (i_M e))) +
        (eta_zC e * sq (zC1 e - zC0 e)) / dt) +
      (eta_zL e * sq (zL1 e - zL0 e)) / dt
    let U_total_0 := finSum E uEdge0
    let U_total_1 := finSum E uEdge1
    let Q_total_diss := finSum E qDissEdge
    let W_src := finSum E (fun e => dt * (v e * i_src e))
    ((U_total_1 - U_total_0) + Q_total_diss = W_src) ∧
    ((0 : F) ≤ Q_total_diss) ∧
    ((∀ e : Fin E, i_src e = 0) → U_total_1 ≤ U_total_0) := by
  intro uEdge0 uEdge1 qDissEdge U_total_0 U_total_1 Q_total_diss W_src
  have h_dual := emergent_chua_four_element_duality_symmetry (F := F)
  have h_edge_bal : ∀ e : Fin E,
      (uEdge1 e - uEdge0 e) + qDissEdge e =
        dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e)) := by
    intro e
    have hwR : dt * (R e * sq (i_R e)) = dt * (v e * i_R e) := by
      unfold sq
      rw [(hR e).2, mul_assoc (R e) (i_R e) (i_R e)]
    have hwC : sq (qC1 e) / (2 * C e) - sq (qC0 e) / (2 * C e) = dt * (v e * i_C e) :=
      h_dual.2.2.2.1.2.1 (C e) dt (qC0 e) (qC1 e) (v e) (i_C e) (hC e).1 (hC e).2
    have hwL : sq (PhiL1 e) / (2 * L e) - sq (PhiL0 e) / (2 * L e) = dt * (v e * i_L e) :=
      h_dual.2.2.2.1.2.2 (L e) dt (PhiL0 e) (PhiL1 e) (v e) (i_L e) (hL e).1 (hL e).2
    have hwM : dt * (M_bar e * sq (i_M e)) = dt * (v e * i_M e) := by
      have hm_md : IsChuaFluxMemductorStep (Phi_M e) (M_sec e) dt (qM0 e) (qM1 e) (i_M e) (v e) :=
        (hM e).2.2
      have hv_ohm := (h_dual.2.2.2.2.1.2 (Phi_M e) (M_sec e) dt (qM0 e) (qM1 e) (i_M e) (v e)
        hdt hm_md).1
      unfold sq
      rw [(hM e).2.1, hv_ohm, mul_assoc]
    have hwMC :
        (uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC1 e) (zC1 e) -
         uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC0 e) (zC0 e)) +
        (eta_zC e * sq (zC1 e - zC0 e)) / dt = dt * (v e * i_memC e) :=
      (emergent_thermodynamic_memcapacitor_passivity_and_pinched_hysteresis
        (hMC e).1 (hMC e).2.1 (hMC e).2.2.1 (hMC e).2.2.2.1 hdt
        (hMC e).2.2.2.2.1 (hMC e).2.2.2.2.2.1 (hMC e).2.2.2.2.2.2).2.2.1
    have hwML :
        (uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML1 e) (zL1 e) -
         uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML0 e) (zL0 e)) +
        (eta_zL e * sq (zL1 e - zL0 e)) / dt = dt * (v e * i_memL e) :=
      (emergent_thermodynamic_meminductor_passivity_and_pinched_hysteresis
        (hML e).1 (hML e).2.1 (hML e).2.2.1 (hML e).2.2.2.1 hdt
        (hML e).2.2.2.2.1 (hML e).2.2.2.2.2.1 (hML e).2.2.2.2.2.2).2.2.1
    unfold uEdge1 uEdge0 qDissEdge
    let dUC := sq (qC1 e) / (2 * C e) - sq (qC0 e) / (2 * C e)
    let dUL := sq (PhiL1 e) / (2 * L e) - sq (PhiL0 e) / (2 * L e)
    let dUMC := uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC1 e) (zC1 e) -
                uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC0 e) (zC0 e)
    let dUML := uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML1 e) (zL1 e) -
                uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML0 e) (zL0 e)
    let qR := dt * (R e * sq (i_R e))
    let qM := dt * (M_bar e * sq (i_M e))
    let qMC := (eta_zC e * sq (zC1 e - zC0 e)) / dt
    let qML := (eta_zL e * sq (zL1 e - zL0 e)) / dt
    have h_u_diff :
        (((sq (qC1 e) / (2 * C e) + sq (PhiL1 e) / (2 * L e)) +
           uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC1 e) (zC1 e)) +
          uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML1 e) (zL1 e)) -
        (((sq (qC0 e) / (2 * C e) + sq (PhiL0 e) / (2 * L e)) +
           uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC0 e) (zC0 e)) +
          uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML0 e) (zL0 e)) =
        ((dUC + dUL) + dUMC) + dUML := by
      rw [← sub_add_sub_comm _ _ (uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML1 e) (zL1 e)) _,
          ← sub_add_sub_comm _ _ (uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC1 e) (zC1 e)) _,
          ← sub_add_sub_comm (sq (qC1 e) / (2 * C e)) _ (sq (PhiL1 e) / (2 * L e)) _]
    rw [h_u_diff]
    calc (((dUC + dUL) + dUMC) + dUML) + (((qR + qM) + qMC) + qML)
      _ = (((dUC + dUL) + (qR + qM)) + (dUMC + qMC)) + (dUML + qML) := by
          rw [add_add_add_comm ((dUC + dUL) + dUMC) dUML ((qR + qM) + qMC) qML,
              add_add_add_comm (dUC + dUL) dUMC (qR + qM) qMC]
      _ = ((((qR + dUC) + dUL) + qM) + (dUMC + qMC)) + (dUML + qML) := by
          have h4 : (dUC + dUL) + (qR + qM) = ((qR + dUC) + dUL) + qM := by
            rw [← add_assoc (dUC + dUL) qR qM,
                add_comm (dUC + dUL) qR,
                ← add_assoc qR dUC dUL]
          rw [h4]
      _ = ((((dt * (v e * i_R e) + dt * (v e * i_C e)) + dt * (v e * i_L e)) +
             dt * (v e * i_M e)) + dt * (v e * i_memC e)) + dt * (v e * i_memL e) := by
          unfold qR dUC dUL qM dUMC qMC dUML qML
          rw [hwR, hwC, hwL, hwM, hwMC, hwML]
      _ = dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e)) := by
          rw [← mul_add dt (v e * i_R e) (v e * i_C e), ← mul_add (v e) (i_R e) (i_C e),
              ← mul_add dt _ (v e * i_L e), ← mul_add (v e) _ (i_L e),
              ← mul_add dt _ (v e * i_M e), ← mul_add (v e) _ (i_M e),
              ← mul_add dt _ (v e * i_memC e), ← mul_add (v e) _ (i_memC e),
              ← mul_add dt _ (v e * i_memL e), ← mul_add (v e) _ (i_memL e)]
  -- Apply Tellegen / Discrete Green-Gauss orthogonality on G
  have h_tellegen : dot v i_net = 0 := by
    have hv_eq : dot v i_net = dot (coboundary G phi) i_net :=
      finSum_congr (fun e => by rw [h_pot e])
    rw [hv_eq, discrete_green_gauss G phi i_net]
    exact dot_zero_right phi (divergence G i_net) h_kcl
  have h_net_sum :
      finSum E (fun e =>
        dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e))) = W_src := by
    have h_diff_zero :
        finSum E (fun e =>
          dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e)) -
          dt * (v e * i_src e)) = 0 := by
      calc finSum E (fun e =>
            dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e)) -
            dt * (v e * i_src e))
        _ = finSum E (fun e => dt * (v e * i_net e)) := by
            apply finSum_congr
            intro e
            rw [← mul_sub dt, ← mul_sub (v e), ← h_br e]
        _ = dt * dot v i_net := (mul_finSum E dt (fun e => v e * i_net e)).symm
        _ = 0 := by rw [h_tellegen, mul_zero]
    rw [finSum_sub] at h_diff_zero
    exact sub_eq_zero_iff.mp h_diff_zero
  have h_global_first_law : (U_total_1 - U_total_0) + Q_total_diss = W_src := by
    unfold U_total_1 U_total_0 Q_total_diss
    rw [← finSum_sub, ← finSum_add]
    calc finSum E (fun e => (uEdge1 e - uEdge0 e) + qDissEdge e)
      _ = finSum E (fun e =>
            dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e))) :=
          finSum_congr h_edge_bal
      _ = W_src := h_net_sum
  have h_diss_nn : (0 : F) ≤ Q_total_diss := by
    apply finSum_nonneg
    intro e
    unfold qDissEdge
    have h_dt_nn : (0 : F) ≤ dt := le_of_lt hdt
    have h_qR_nn : (0 : F) ≤ dt * (R e * sq (i_R e)) :=
      mul_nonneg h_dt_nn (mul_nonneg (hR e).1 (sq_nonneg _))
    have h_qM_nn : (0 : F) ≤ dt * (M_bar e * sq (i_M e)) :=
      mul_nonneg h_dt_nn (mul_nonneg (hM e).1 (sq_nonneg _))
    have h_qMC_nn : (0 : F) ≤ (eta_zC e * sq (zC1 e - zC0 e)) / dt :=
      m42_div_nonneg (mul_nonneg (le_of_lt (hMC e).2.2.2.1) (sq_nonneg _)) hdt
    have h_qML_nn : (0 : F) ≤ (eta_zL e * sq (zL1 e - zL0 e)) / dt :=
      m42_div_nonneg (mul_nonneg (le_of_lt (hML e).2.2.2.1) (sq_nonneg _)) hdt
    exact add_nonneg (add_nonneg (add_nonneg h_qR_nn h_qM_nn) h_qMC_nn) h_qML_nn
  have h_decay : (∀ e : Fin E, i_src e = 0) → U_total_1 ≤ U_total_0 := by
    intro h_no_src
    have hW0 : W_src = 0 := by
      unfold W_src
      calc finSum E (fun e => dt * (v e * i_src e))
        _ = finSum E (fun _ => (0 : F)) :=
            finSum_congr (fun e => by rw [h_no_src e, mul_zero, mul_zero])
        _ = 0 := finSum_zero E
    have h_bal0 : (U_total_1 - U_total_0) + Q_total_diss = 0 := h_global_first_law.trans hW0
    apply hyst_sub_nonneg_iff.mp
    have h_drop : U_total_0 - U_total_1 = Q_total_diss := by
      have hn := eq_neg_of_add_eq_zero (add_comm (U_total_1 - U_total_0) Q_total_diss ▸ h_bal0)
      rw [← neg_sub U_total_1 U_total_0, hn, neg_neg]
    rw [h_drop]
    exact h_diss_nn
  exact ⟨h_global_first_law, h_diss_nn, h_decay⟩

end MemcapacitorMeminductorPeriodicTableModule

/-! ## Module 43: Emergent Oliver Heaviside (1887) Distortionless Transmission Line Theorem (`R / L = G / C`), Zero-Backscatter Wave Decoupling, Uniform Cayley Attenuation, & Pupin Inductive-Loading Improvement -/

section HeavisideDistortionlessWaveguideModule

variable {F : Type u} [OrderedField F]

/-- Forward (`+x`) Riemann electromagnetic travelling-wave state for surge impedance `Z0`:
    `w_plus = v + Z0 * i`. -/
def heavisideWavePlus (Z0 v i : F) : F :=
  v + Z0 * i

/-- Backward (`-x`) Riemann electromagnetic travelling-wave state for surge impedance `Z0`:
    `w_minus = v - Z0 * i`. -/
def heavisideWaveMinus (Z0 v i : F) : F :=
  v - Z0 * i

/-- Frequency-independent Implicit-Midpoint Cayley uniform wave attenuation factor
    over step `dt` at Heaviside damping rate `gamma = dG / dC = dR / dL`:
    `λ = (2 - dt * gamma) / (2 + dt * gamma)`. -/
def heavisideCayleyFactor (dt gamma : F) : F :=
  (2 - dt * gamma) / (2 + dt * gamma)

/-- High-frequency spatial wave attenuation functional for per-cell series resistance `dR`,
    shunt dielectric leakage conductance `dG`, and surge impedance `Z0`:
    `alpha_spatial(Z0) = dR / (2 * Z0) + (dG * Z0) / 2`. -/
def spatialWaveAtten (dR dG Z0 : F) : F :=
  dR / (2 * Z0) + (dG * Z0) / 2

/-- Pupin (1899) lossless series loading-coil inductance required to bring a
    resistance-dominated cable (`dL * dG < dR * dC`) to Oliver Heaviside's
    1887 distortionless balance (`dR * dC = (dL + L_pupin) * dG`):
    `L_pupin = (dR * dC - dL * dG) / dG`. -/
def pupinLoadingInductance (dR dG dL dC : F) : F :=
  (dR * dC - dL * dG) / dG

private theorem m43_two_mul (a : F) : (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m43_two_mul_two : (2 : F) * 2 = 4 := by
  show (2 : F) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, mul_one]
  rfl

private theorem m43_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m43_add_div (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← add_mul, ← div_eq_mul_inv]

private theorem m43_sub_div (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← sub_mul, ← div_eq_mul_inv]

private theorem m43_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]

private theorem m43_div_mul_assoc (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv a b, mul_assoc a (inv b) c, mul_comm (inv b) c,
      ← mul_assoc a c (inv b), ← div_eq_mul_inv]

private theorem m43_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m43_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m43_four_sub (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d) := by
  have h_neg_sub : b - d = -((-b) + d) := by
    rw [neg_add, neg_neg, ← sub_eq_add_neg]
  calc (a - b) - (c - d)
    _ = (a + (-b)) + ((-c) + d) := by
        rw [sub_eq_add_neg a b, sub_eq_add_neg c d, sub_eq_add_neg _ (c + (-d)),
            neg_add, neg_neg]
    _ = (a + (-c)) + ((-b) + d) := add_add_add_comm a (-b) (-c) d
    _ = (a - c) - (b - d) := by
        rw [h_neg_sub, sub_eq_add_neg (a - c) _, neg_neg, ← sub_eq_add_neg a c]

private theorem m43_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel hab
    _ = 1 * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

private theorem m43_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d,
      mul_mul_mul_comm a (inv b) c (inv d), ← m43_inv_mul hb hd, ← div_eq_mul_inv]

private theorem m43_sq_div (a b : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b :=
  m43_div_mul_div a b a b hb hb

private theorem m43_sq_mul (a b : F) : sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

private theorem m43_diff_sq (a b : F) : sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  apply Eq.symm
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m43_sum_add_diff (a b : F) : (a + b) + (a - b) = 2 * a := by
  calc (a + b) + (a - b)
    _ = (a + b) + (a + (-b)) := by rw [sub_eq_add_neg]
    _ = (a + a) + (b + (-b)) := add_add_add_comm a b a (-b)
    _ = (a + a) + 0 := by rw [add_neg_cancel]
    _ = a + a := add_zero (a + a)
    _ = 2 * a := (m43_two_mul a).symm

private theorem m43_sum_sub_diff (a b : F) : (a + b) - (a - b) = 2 * b := by
  calc (a + b) - (a - b)
    _ = (a + b) + (-(a + (-b))) := by rw [sub_eq_add_neg, sub_eq_add_neg]
    _ = (a + b) + ((-a) + b) := by rw [neg_add, neg_neg]
    _ = (a + (-a)) + (b + b) := add_add_add_comm a b (-a) b
    _ = 0 + (b + b) := by rw [add_neg_cancel]
    _ = b + b := zero_add (b + b)
    _ = 2 * b := (m43_two_mul b).symm

private theorem m43_polarization_identity (a b : F) :
    sq (a + b) - sq (a - b) = 4 * (a * b) := by
  calc sq (a + b) - sq (a - b)
    _ = ((a + b) - (a - b)) * ((a + b) + (a - b)) := m43_diff_sq (a + b) (a - b)
    _ = (2 * b) * (2 * a) := by rw [m43_sum_sub_diff, m43_sum_add_diff]
    _ = (2 * 2) * (b * a) := mul_mul_mul_comm 2 b 2 a
    _ = 4 * (a * b) := by rw [m43_two_mul_two, mul_comm b a]

private theorem m43_parallelogram_sq (a b : F) :
    sq (a + b) + sq (a - b) = 2 * (sq a + sq b) := by
  unfold sq
  calc (a + b) * (a + b) + (a - b) * (a - b)
    _ = ((a + b) * a + (a + b) * b) + ((a - b) * a + (-((a - b) * b))) := by
        rw [mul_add (a + b) a b, mul_sub (a - b) a b, sub_eq_add_neg ((a - b) * a) _]
    _ = ((a + b) * a + (a - b) * a) + ((a + b) * b - (a - b) * b) := by
        rw [add_add_add_comm, ← sub_eq_add_neg ((a + b) * b) _]
    _ = ((a + b) + (a - b)) * a + ((a + b) - (a - b)) * b := by
        rw [← add_mul, ← sub_mul]
    _ = (2 * a) * a + (2 * b) * b := by rw [m43_sum_add_diff, m43_sum_sub_diff]
    _ = 2 * (a * a) + 2 * (b * b) := by rw [mul_assoc 2 a a, mul_assoc 2 b b]
    _ = 2 * (a * a + b * b) := (mul_add 2 (a * a) (b * b)).symm

theorem m43_div_eq_div_iff {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = b * c := by
  constructor
  · intro h
    calc a * d
      _ = ((a / b) * b) * d := by rw [div_mul_cancel a hb]
      _ = (a / b) * (b * d) := mul_assoc (a / b) b d
      _ = (c / d) * (b * d) := by rw [h]
      _ = (c / d) * (d * b) := by rw [mul_comm b d]
      _ = ((c / d) * d) * b := (mul_assoc (c / d) d b).symm
      _ = c * b := by rw [div_mul_cancel c hd]
      _ = b * c := mul_comm c b
  · intro h
    have hbd : b * d ≠ 0 := mul_ne_zero hb hd
    apply eq_of_mul_right_cancel hbd
    calc (a / b) * (b * d)
      _ = ((a / b) * b) * d := (mul_assoc (a / b) b d).symm
      _ = a * d := by rw [div_mul_cancel a hb]
      _ = b * c := h
      _ = c * b := mul_comm b c
      _ = ((c / d) * d) * b := by rw [div_mul_cancel c hd]
      _ = (c / d) * (d * b) := mul_assoc (c / d) d b
      _ = (c / d) * (b * d) := by rw [mul_comm d b]

private theorem m43_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hne : x ≠ 0 := fun hx => OrderedField.lt_irrefl 0 (hx ▸ hlt)
      have hpos : (0 : F) < sq x := sq_pos_of_ne_zero hne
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

private theorem m43_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m43_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq =>
    rw [heq]
    exact hbc

private theorem m43_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq =>
    rw [← heq]
    exact hab

theorem m43_pos_le_of_sq_le {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a ≤ sq b) : a ≤ b := by
  apply hyst_sub_nonneg_iff.mp
  have hsum_pos : (0 : F) < b + a := add_pos hb ha
  have hsum_ne : b + a ≠ 0 := ne_of_gt hsum_pos
  have hid : b - a = (sq b - sq a) / (b + a) := by
    rw [m43_diff_sq b a, mul_div_cancel_right (b - a) hsum_ne]
  rw [hid]
  exact m43_div_nonneg (hyst_sub_nonneg_iff.mpr hsq) hsum_pos

private theorem m43_pos_lt_of_sq_lt {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a < sq b) : a < b := by
  apply lt_of_sub_pos
  have hsum_pos : (0 : F) < b + a := add_pos hb ha
  have hsum_ne : b + a ≠ 0 := ne_of_gt hsum_pos
  have hid : b - a = (sq b - sq a) / (b + a) := by
    rw [m43_diff_sq b a, mul_div_cancel_right (b - a) hsum_ne]
  rw [hid]
  exact div_pos (sub_pos_of_lt hsq) hsum_pos

theorem m43_pos_eq_of_sq_eq {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a = sq b) : a = b := by
  have h1 : a ≤ b := m43_pos_le_of_sq_le ha hb (by rw [hsq]; exact le_refl (sq b))
  have h2 : b ≤ a := m43_pos_le_of_sq_le hb ha (by rw [hsq]; exact le_refl (sq b))
  exact hyst_le_antisymm h1 h2

theorem m43_bilinear_plus_minus (A B X Y : F) :
    (A + B) * (X + Y) + (A - B) * (X - Y) = 2 * (A * X + B * Y) ∧
    (A - B) * (X + Y) + (A + B) * (X - Y) = 2 * (A * X - B * Y) := by
  let P := X + Y
  let M := X - Y
  have hPM_add : P + M = 2 * X := m43_sum_add_diff X Y
  have hPM_sub : P - M = 2 * Y := m43_sum_sub_diff X Y
  constructor
  · calc (A + B) * P + (A - B) * M
      _ = (A * P + B * P) + (A * M + (-B) * M) := by
          rw [add_mul, sub_eq_add_neg A B, add_mul]
      _ = (A * P + A * M) + (B * P + (-B) * M) := add_add_add_comm _ _ _ _
      _ = A * (P + M) + (B * P - B * M) := by
          rw [← mul_add A P M, neg_mul B M, ← sub_eq_add_neg (B * P) (B * M)]
      _ = A * (2 * X) + B * (2 * Y) := by rw [← mul_sub B P M, hPM_add, hPM_sub]
      _ = 2 * (A * X) + 2 * (B * Y) := by
          rw [← mul_assoc A 2 X, mul_comm A 2, mul_assoc 2 A X,
              ← mul_assoc B 2 Y, mul_comm B 2, mul_assoc 2 B Y]
      _ = 2 * (A * X + B * Y) := (mul_add 2 (A * X) (B * Y)).symm
  · calc (A - B) * P + (A + B) * M
      _ = (A * P + (-B) * P) + (A * M + B * M) := by
          rw [sub_eq_add_neg A B, add_mul, add_mul]
      _ = (A * P + A * M) + ((-B) * P + B * M) := add_add_add_comm _ _ _ _
      _ = A * (P + M) + (-(B * P - B * M)) := by
          rw [← mul_add A P M, neg_mul B P, add_comm (-(B * P)) (B * M),
              ← sub_eq_add_neg (B * M) (B * P), ← neg_sub (B * P) (B * M)]
      _ = A * (2 * X) - B * (2 * Y) := by
          rw [← sub_eq_add_neg, ← mul_sub B P M, hPM_add, hPM_sub]
      _ = 2 * (A * X) - 2 * (B * Y) := by
          rw [← mul_assoc A 2 X, mul_comm A 2, mul_assoc 2 A X,
              ← mul_assoc B 2 Y, mul_comm B 2, mul_assoc 2 B Y]
      _ = 2 * (A * X - B * Y) := (mul_sub 2 (A * X) (B * Y)).symm

theorem m43_div_sq_mul_cancel {Z0 : F} (hZ0 : Z0 ≠ 0) (dR i_bar : F) :
    (dR / sq Z0) * (Z0 * i_bar) = (dR * i_bar) / Z0 := by
  unfold sq
  rw [div_eq_mul_inv dR (Z0 * Z0), m43_inv_mul hZ0 hZ0]
  calc (dR * (inv Z0 * inv Z0)) * (Z0 * i_bar)
    _ = ((dR * inv Z0) * (inv Z0 * Z0)) * i_bar := by
        rw [← mul_assoc (dR * (inv Z0 * inv Z0)) Z0 i_bar,
            ← mul_assoc dR (inv Z0) (inv Z0),
            mul_assoc (dR * inv Z0) (inv Z0) Z0]
    _ = (dR * inv Z0) * i_bar := by rw [inv_mul_cancel hZ0, mul_one]
    _ = (dR * i_bar) / Z0 := by
        rw [← div_eq_mul_inv dR Z0, m43_div_mul_assoc]

/-- **Theorem 43.1 (`emergent_lossy_telegrapher_riemann_coupling_identity`)**:
    For a lossy Telegrapher waveguide cell `(dL, dC, dR, dG)` with characteristic surge impedance
    `0 < Z0` satisfying `dL = sq Z0 * dC` (`0 < dC`), obeying Implicit-Midpoint Faraday induction
      `dL * (i1 - i0) = dt * (dx_v - dR * i_bar)` (`i_bar = (i1 + i0) / 2`)
    and Gauss displacement-current continuity
      `dC * (v1 - v0) = dt * (dx_i - dG * v_bar)` (`v_bar = (v1 + v0) / 2`),
    the forward and backward Riemann travelling-wave states `w_plus = v + Z0 * i` and
    `w_minus = v - Z0 * i` obey the **exact coupled Riemann wave evolution equations**:
    1. `w_plus_bar = heavisideWavePlus Z0 v_bar i_bar` and `w_minus_bar = heavisideWaveMinus Z0 v_bar i_bar`,
    2. `2 * dC * (w_plus_1 - w_plus_0) = dt * (2 * (dx_i + dx_v / Z0) - ((dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar))`,
    3. `2 * dC * (w_minus_1 - w_minus_0) = dt * (2 * (dx_i - dx_v / Z0) - ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar))`. -/
theorem emergent_lossy_telegrapher_riemann_coupling_identity
    (dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i : F)
    (hZ0 : (0 : F) < Z0)
    (_hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (hv_bar : v_bar = (v1 + v0) / 2)
    (hi_bar : i_bar = (i1 + i0) / 2)
    (h_faraday : dL * (i1 - i0) = dt * (dx_v - dR * i_bar))
    (h_gauss : dC * (v1 - v0) = dt * (dx_i - dG * v_bar)) :
    let w_plus_0 := heavisideWavePlus Z0 v0 i0
    let w_plus_1 := heavisideWavePlus Z0 v1 i1
    let w_minus_0 := heavisideWaveMinus Z0 v0 i0
    let w_minus_1 := heavisideWaveMinus Z0 v1 i1
    let w_plus_bar := (w_plus_1 + w_plus_0) / 2
    let w_minus_bar := (w_minus_1 + w_minus_0) / 2
    w_plus_bar = heavisideWavePlus Z0 v_bar i_bar ∧
    w_minus_bar = heavisideWaveMinus Z0 v_bar i_bar ∧
    2 * dC * (w_plus_1 - w_plus_0) =
      dt * (2 * (dx_i + dx_v / Z0) -
        ((dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar)) ∧
    2 * dC * (w_minus_1 - w_minus_0) =
      dt * (2 * (dx_i - dx_v / Z0) -
        ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar)) := by
  intro w_plus_0 w_plus_1 w_minus_0 w_minus_1 w_plus_bar w_minus_bar
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hw_p_bar : w_plus_bar = heavisideWavePlus Z0 v_bar i_bar := by
    show ((v1 + Z0 * i1) + (v0 + Z0 * i0)) / 2 = v_bar + Z0 * i_bar
    calc ((v1 + Z0 * i1) + (v0 + Z0 * i0)) / 2
      _ = ((v1 + v0) + (Z0 * i1 + Z0 * i0)) / 2 := by rw [add_add_add_comm]
      _ = ((v1 + v0) + Z0 * (i1 + i0)) / 2 := by rw [← mul_add Z0 i1 i0]
      _ = (v1 + v0) / 2 + (Z0 * (i1 + i0)) / 2 := (m43_add_div _ _ 2).symm
      _ = v_bar + Z0 * i_bar := by
          rw [← m43_mul_div_assoc Z0 (i1 + i0) 2, ← hv_bar, ← hi_bar]
  have hw_m_bar : w_minus_bar = heavisideWaveMinus Z0 v_bar i_bar := by
    show ((v1 - Z0 * i1) + (v0 - Z0 * i0)) / 2 = v_bar - Z0 * i_bar
    calc ((v1 - Z0 * i1) + (v0 - Z0 * i0)) / 2
      _ = ((v1 + v0) - (Z0 * i1 + Z0 * i0)) / 2 := by rw [sub_add_sub_comm]
      _ = ((v1 + v0) - Z0 * (i1 + i0)) / 2 := by rw [← mul_add Z0 i1 i0]
      _ = (v1 + v0) / 2 - (Z0 * (i1 + i0)) / 2 := (m43_sub_div _ _ 2).symm
      _ = v_bar - Z0 * i_bar := by
          rw [← m43_mul_div_assoc Z0 (i1 + i0) 2, ← hv_bar, ← hi_bar]
  have h_far_scaled :
      dC * (Z0 * (i1 - i0)) = dt * (dx_v / Z0 - (dR * i_bar) / Z0) := by
    have hdCZ0 : dC * Z0 = dL / Z0 := by
      rw [hdL]
      unfold sq
      calc dC * Z0
        _ = ((dC * Z0) * Z0) / Z0 := (mul_div_cancel_right (dC * Z0) hZ0_ne).symm
        _ = ((Z0 * Z0) * dC) / Z0 := by
            rw [mul_assoc dC Z0 Z0, mul_comm dC (Z0 * Z0)]
    calc dC * (Z0 * (i1 - i0))
      _ = (dC * Z0) * (i1 - i0) := (mul_assoc dC Z0 (i1 - i0)).symm
      _ = (dL / Z0) * (i1 - i0) := by rw [hdCZ0]
      _ = (dL * (i1 - i0)) / Z0 := m43_div_mul_assoc dL Z0 (i1 - i0)
      _ = (dt * (dx_v - dR * i_bar)) / Z0 := by rw [h_faraday]
      _ = dt * ((dx_v - dR * i_bar) / Z0) := (m43_mul_div_assoc dt _ Z0).symm
      _ = dt * (dx_v / Z0 - (dR * i_bar) / Z0) := by rw [m43_sub_div]
  have h_bilin := m43_bilinear_plus_minus dG (dR / sq Z0) v_bar (Z0 * i_bar)
  have h_loss_p :
      (dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar =
        2 * (dG * v_bar + (dR * i_bar) / Z0) := by
    rw [hw_p_bar, hw_m_bar]
    unfold heavisideWavePlus heavisideWaveMinus
    rw [h_bilin.1, m43_div_sq_mul_cancel hZ0_ne dR i_bar]
  have h_loss_m :
      (dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar =
        2 * (dG * v_bar - (dR * i_bar) / Z0) := by
    rw [hw_p_bar, hw_m_bar]
    unfold heavisideWavePlus heavisideWaveMinus
    rw [h_bilin.2, m43_div_sq_mul_cancel hZ0_ne dR i_bar]
  have h_evol_p :
      2 * dC * (w_plus_1 - w_plus_0) =
        dt * (2 * (dx_i + dx_v / Z0) -
          ((dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar)) := by
    have h_diff_p : w_plus_1 - w_plus_0 = (v1 - v0) + Z0 * (i1 - i0) := by
      show (v1 + Z0 * i1) - (v0 + Z0 * i0) = (v1 - v0) + Z0 * (i1 - i0)
      rw [← sub_add_sub_comm, ← mul_sub Z0 i1 i0]
    calc 2 * dC * (w_plus_1 - w_plus_0)
      _ = 2 * (dC * ((v1 - v0) + Z0 * (i1 - i0))) := by
          rw [h_diff_p, mul_assoc 2 dC _]
      _ = 2 * (dC * (v1 - v0) + dC * (Z0 * (i1 - i0))) := by rw [mul_add dC _ _]
      _ = 2 * (dt * (dx_i - dG * v_bar) + dt * (dx_v / Z0 - (dR * i_bar) / Z0)) := by
          rw [h_gauss, h_far_scaled]
      _ = 2 * (dt * ((dx_i + dx_v / Z0) - (dG * v_bar + (dR * i_bar) / Z0))) := by
          rw [← mul_add dt _ _, sub_add_sub_comm]
      _ = dt * (2 * ((dx_i + dx_v / Z0) - (dG * v_bar + (dR * i_bar) / Z0))) := by
          rw [← mul_assoc 2 dt _, mul_comm 2 dt, mul_assoc dt 2 _]
      _ = dt * (2 * (dx_i + dx_v / Z0) - 2 * (dG * v_bar + (dR * i_bar) / Z0)) := by
          rw [mul_sub 2 _ _]
      _ = dt * (2 * (dx_i + dx_v / Z0) -
            ((dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar)) := by
          rw [h_loss_p]
  have h_evol_m :
      2 * dC * (w_minus_1 - w_minus_0) =
        dt * (2 * (dx_i - dx_v / Z0) -
          ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar)) := by
    have h_diff_m : w_minus_1 - w_minus_0 = (v1 - v0) - Z0 * (i1 - i0) := by
      show (v1 - Z0 * i1) - (v0 - Z0 * i0) = (v1 - v0) - Z0 * (i1 - i0)
      rw [m43_four_sub v1 (Z0 * i1) v0 (Z0 * i0), ← mul_sub Z0 i1 i0]
    calc 2 * dC * (w_minus_1 - w_minus_0)
      _ = 2 * (dC * ((v1 - v0) - Z0 * (i1 - i0))) := by
          rw [h_diff_m, mul_assoc 2 dC _]
      _ = 2 * (dC * (v1 - v0) - dC * (Z0 * (i1 - i0))) := by rw [mul_sub dC _ _]
      _ = 2 * (dt * (dx_i - dG * v_bar) - dt * (dx_v / Z0 - (dR * i_bar) / Z0)) := by
          rw [h_gauss, h_far_scaled]
      _ = 2 * (dt * ((dx_i - dx_v / Z0) - (dG * v_bar - (dR * i_bar) / Z0))) := by
          rw [← mul_sub dt _ _, m43_four_sub]
      _ = dt * (2 * ((dx_i - dx_v / Z0) - (dG * v_bar - (dR * i_bar) / Z0))) := by
          rw [← mul_assoc 2 dt _, mul_comm 2 dt, mul_assoc dt 2 _]
      _ = dt * (2 * (dx_i - dx_v / Z0) - 2 * (dG * v_bar - (dR * i_bar) / Z0)) := by
          rw [mul_sub 2 _ _]
      _ = dt * (2 * (dx_i - dx_v / Z0) -
            ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar)) := by
          rw [h_loss_m]
  exact ⟨hw_p_bar, hw_m_bar, h_evol_p, h_evol_m⟩

/-- **Theorem 43.2 (`emergent_heaviside_zero_backscatter_iff`)**:
    **Oliver Heaviside's 1887 Distortionless Zero-Backscatter Theorem**:
    For a lossy waveguide cell `(dL, dC, dR, dG)` with surge impedance `0 < Z0` and `0 < dC`
    satisfying `dL = sq Z0 * dC`:
    1. The forward-to-backward Riemann wave cross-scattering coefficient `dG - dR / sq Z0` vanishes
       **if and only if** Heaviside's distortionless balance `dR * dC = dL * dG` holds,
    2. `dR * dC = dL * dG` is equivalent to equal series/shunt relaxation rates `dR / dL = dG / dC`
       and to matched resistive/dielectric surge scaling `dR = sq Z0 * dG`,
    3. For any active forward wave `w_plus_bar ≠ 0`, the backscatter source term
       `(dG - dR / sq Z0) * w_plus_bar` vanishes **if and only if** `dR * dC = dL * dG`. -/
theorem emergent_heaviside_zero_backscatter_iff
    {dL dC Z0 : F}
    (dR dG : F)
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC) :
    (dG - dR / sq Z0 = 0 ↔ dR * dC = dL * dG) ∧
    (dR * dC = dL * dG ↔ dR / dL = dG / dC) ∧
    (dR * dC = dL * dG ↔ dR = sq Z0 * dG) ∧
    (∀ w_plus_bar : F, w_plus_bar ≠ 0 →
      ((dG - dR / sq Z0) * w_plus_bar = 0 ↔ dR * dC = dL * dG)) := by
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hZ0_sq_pos : (0 : F) < sq Z0 := sq_pos_of_ne_zero hZ0_ne
  have hZ0_sq_ne : sq Z0 ≠ 0 := ne_of_gt hZ0_sq_pos
  have hdC_ne : dC ≠ 0 := ne_of_gt hdC
  have hdL_pos : (0 : F) < dL := by
    rw [hdL]
    exact OrderedField.mul_pos hZ0_sq_pos hdC
  have hdL_ne : dL ≠ 0 := ne_of_gt hdL_pos
  have h_heav_iff_sq : dR * dC = dL * dG ↔ dR = sq Z0 * dG := by
    constructor
    · intro h
      apply eq_of_mul_right_cancel hdC_ne
      calc dR * dC
        _ = dL * dG := h
        _ = (sq Z0 * dC) * dG := by rw [hdL]
        _ = (sq Z0 * dG) * dC := by
            rw [mul_assoc (sq Z0) dC dG, mul_comm dC dG, ← mul_assoc (sq Z0) dG dC]
    · intro h
      calc dR * dC
        _ = (sq Z0 * dG) * dC := by rw [h]
        _ = (sq Z0 * dC) * dG := by
            rw [mul_assoc (sq Z0) dG dC, mul_comm dG dC, ← mul_assoc (sq Z0) dC dG]
        _ = dL * dG := by rw [← hdL]
  have h_cross_iff_sq : dG - dR / sq Z0 = 0 ↔ dR = sq Z0 * dG := by
    constructor
    · intro h
      have h1 : dG = dR / sq Z0 := sub_eq_zero_iff.mp h
      exact ((eq_div_iff_mul_eq hZ0_sq_ne).mp h1).symm
    · intro h
      apply sub_eq_zero_iff.mpr
      exact (eq_div_iff_mul_eq hZ0_sq_ne).mpr h.symm
  have h_cross_iff_heav : dG - dR / sq Z0 = 0 ↔ dR * dC = dL * dG := by
    constructor
    · intro h
      exact h_heav_iff_sq.mpr (h_cross_iff_sq.mp h)
    · intro h
      exact h_cross_iff_sq.mpr (h_heav_iff_sq.mp h)
  have h_heav_iff_div : dR * dC = dL * dG ↔ dR / dL = dG / dC :=
    (m43_div_eq_div_iff hdL_ne hdC_ne).symm
  have h_active :
      ∀ w_plus_bar : F, w_plus_bar ≠ 0 →
        ((dG - dR / sq Z0) * w_plus_bar = 0 ↔ dR * dC = dL * dG) := by
    intro w_plus_bar hw
    constructor
    · intro h0
      have hc0 : dG - dR / sq Z0 = 0 := by
        apply eq_of_mul_right_cancel hw
        rw [h0, zero_mul]
      exact h_cross_iff_heav.mp hc0
    · intro h_heav
      rw [h_cross_iff_heav.mpr h_heav, zero_mul]
  exact ⟨h_cross_iff_heav, h_heav_iff_div, h_heav_iff_sq, h_active⟩

/-- **Theorem 43.3 (`emergent_heaviside_dynamic_zero_wake_iff`)**:
    **Dynamic Backward-Wake Annihilation Theorem**:
    Starting from an initially pure forward state (`w_minus_0 = 0`) with forward-matched spatial
    gradient (`dx_v = Z0 * dx_i`), passive losses (`0 ≤ dR`, `0 ≤ dG`), `0 < dt`, and active
    forward wave (`w_plus_bar ≠ 0`), the Implicit-Midpoint Telegrapher step produces **zero
    reflected backward wake** (`w_minus_1 = 0`) **if and only if** Heaviside's distortionless
    condition `dR * dC = dL * dG` holds! -/
theorem emergent_heaviside_dynamic_zero_wake_iff
    (dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i : F)
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdt : (0 : F) < dt)
    (hdR : (0 : F) ≤ dR)
    (hdG : (0 : F) ≤ dG)
    (hdL : dL = sq Z0 * dC)
    (hv_bar : v_bar = (v1 + v0) / 2)
    (hi_bar : i_bar = (i1 + i0) / 2)
    (h_faraday : dL * (i1 - i0) = dt * (dx_v - dR * i_bar))
    (h_gauss : dC * (v1 - v0) = dt * (dx_i - dG * v_bar))
    (h_advect_fwd : dx_v = Z0 * dx_i)
    (h_no_init_bwd : heavisideWaveMinus Z0 v0 i0 = 0)
    (h_active_fwd : ((heavisideWavePlus Z0 v1 i1 + heavisideWavePlus Z0 v0 i0) / 2) ≠ 0) :
    heavisideWaveMinus Z0 v1 i1 = 0 ↔ dR * dC = dL * dG := by
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hZ0_sq_pos : (0 : F) < sq Z0 := sq_pos_of_ne_zero hZ0_ne
  have h_coup :=
    emergent_lossy_telegrapher_riemann_coupling_identity
      dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i
      hZ0 hdC hdL hv_bar hi_bar h_faraday h_gauss
  have h_heav_eqv := emergent_heaviside_zero_backscatter_iff dR dG hZ0 hdC hdL
  let w_plus_bar := (heavisideWavePlus Z0 v1 i1 + heavisideWavePlus Z0 v0 i0) / 2
  let w_minus_1 := heavisideWaveMinus Z0 v1 i1
  have h_adv_zero : dx_i - dx_v / Z0 = 0 := by
    rw [h_advect_fwd, mul_comm Z0 dx_i, mul_div_cancel_right dx_i hZ0_ne, sub_self]
  have h_m_eq :
      (4 * dC + dt * (dG + dR / sq Z0)) * w_minus_1 +
        (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) = 0 := by
    have hm := h_coup.2.2.2
    show (4 * dC + dt * (dG + dR / sq Z0)) * w_minus_1 +
           (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) = 0
    have hm1 :
        2 * dC * w_minus_1 =
          -(dt * ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * (w_minus_1 / 2))) := by
      have hm0 :
          2 * dC * (w_minus_1 - heavisideWaveMinus Z0 v0 i0) =
            dt * (2 * (dx_i - dx_v / Z0) -
              ((dG - dR / sq Z0) * w_plus_bar +
               (dG + dR / sq Z0) * ((w_minus_1 + heavisideWaveMinus Z0 v0 i0) / 2))) := hm
      rw [h_no_init_bwd, sub_zero, add_zero, h_adv_zero, mul_zero,
          sub_eq_add_neg 0 _, zero_add, mul_neg] at hm0
      exact hm0
    have hm2 :
        2 * (2 * dC * w_minus_1) +
          2 * (dt * ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * (w_minus_1 / 2))) = 0 := by
      rw [hm1, mul_neg, neg_add_cancel]
    have h_left : 2 * (2 * dC * w_minus_1) = (4 * dC) * w_minus_1 := by
      rw [← mul_assoc 2 (2 * dC) w_minus_1, ← mul_assoc 2 2 dC, m43_two_mul_two]
    have h_right :
        2 * (dt * ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * (w_minus_1 / 2))) =
          (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) +
          (dt * (dG + dR / sq Z0)) * w_minus_1 := by
      calc 2 * (dt * ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * (w_minus_1 / 2)))
        _ = (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * (w_minus_1 / 2)) :=
            (mul_assoc 2 dt _).symm
        _ = (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) +
            (2 * dt) * ((dG + dR / sq Z0) * (w_minus_1 / 2)) := mul_add (2 * dt) _ _
        _ = (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) +
            (dt * (dG + dR / sq Z0)) * (2 * (w_minus_1 / 2)) := by
            have h_mid :
                (2 * dt) * ((dG + dR / sq Z0) * (w_minus_1 / 2)) =
                  (dt * (dG + dR / sq Z0)) * (2 * (w_minus_1 / 2)) := by
              calc (2 * dt) * ((dG + dR / sq Z0) * (w_minus_1 / 2))
                _ = (dt * 2) * ((dG + dR / sq Z0) * (w_minus_1 / 2)) := by rw [mul_comm 2 dt]
                _ = (dt * (dG + dR / sq Z0)) * (2 * (w_minus_1 / 2)) :=
                    mul_mul_mul_comm dt 2 (dG + dR / sq Z0) (w_minus_1 / 2)
            rw [h_mid]
        _ = (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) +
            (dt * (dG + dR / sq Z0)) * w_minus_1 := by
            rw [mul_div_cancel_left w_minus_1 two_ne_zero]
    rw [h_left, h_right] at hm2
    calc (4 * dC + dt * (dG + dR / sq Z0)) * w_minus_1 +
           (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar)
      _ = ((4 * dC) * w_minus_1 + (dt * (dG + dR / sq Z0)) * w_minus_1) +
            (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) := by rw [add_mul]
      _ = (4 * dC) * w_minus_1 +
            ((2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) +
             (dt * (dG + dR / sq Z0)) * w_minus_1) := by
            rw [add_assoc, add_comm ((dt * (dG + dR / sq Z0)) * w_minus_1) _]
      _ = 0 := hm2
  have hK_pos : (0 : F) < 4 * dC + dt * (dG + dR / sq Z0) := by
    have h4dC : (0 : F) < 4 * dC := OrderedField.mul_pos four_pos hdC
    have h_sum_nn : (0 : F) ≤ dG + dR / sq Z0 :=
      add_nonneg hdG (m43_div_nonneg hdR hZ0_sq_pos)
    exact add_pos_of_pos_of_nonneg h4dC (mul_nonneg (le_of_lt hdt) h_sum_nn)
  have hK_ne : 4 * dC + dt * (dG + dR / sq Z0) ≠ 0 := ne_of_gt hK_pos
  have h2dt_ne : 2 * dt ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hdt)
  show w_minus_1 = 0 ↔ dR * dC = dL * dG
  constructor
  · intro hw1_zero
    have h_term : (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) = 0 := by
      have h0 := h_m_eq
      rw [hw1_zero, mul_zero, zero_add] at h0
      exact h0
    have h_src : (dG - dR / sq Z0) * w_plus_bar = 0 := by
      apply m43_eq_of_mul_left_cancel h2dt_ne
      rw [h_term, mul_zero]
    exact (h_heav_eqv.2.2.2 w_plus_bar h_active_fwd).mp h_src
  · intro h_heav
    have h_src : (dG - dR / sq Z0) * w_plus_bar = 0 :=
      (h_heav_eqv.2.2.2 w_plus_bar h_active_fwd).mpr h_heav
    have h_Km : (4 * dC + dt * (dG + dR / sq Z0)) * w_minus_1 = 0 := by
      have h0 := h_m_eq
      rw [h_src, mul_zero, add_zero] at h0
      exact h0
    apply m43_eq_of_mul_left_cancel hK_ne
    rw [h_Km, mul_zero]

/-- **Theorem 43.4 (`emergent_heaviside_electric_magnetic_equipartition_loss`)**:
    Under Oliver Heaviside's 1887 Distortionless Condition `dR * dC = dL * dG` (`dL = sq Z0 * dC`,
    `0 < Z0`, `0 < dC`):
    1. `dR = sq Z0 * dG` and `dR / dL = dG / dC`,
    2. For any pure forward travelling wave (`v = Z0 * i`, equivalently `w_minus = 0`), electric
       stored energy `(dC * sq v) / 2` equals magnetic stored energy `(dL * sq i) / 2` **identically**,
    3. For any pure forward midpoint wave (`v_bar = Z0 * i_bar`), series conductor Ohmic loss
       `dR * sq i_bar` equals shunt dielectric leakage loss `dG * sq v_bar` **identically**
       (exact 50% series / 50% shunt balanced dissipation). -/
theorem emergent_heaviside_electric_magnetic_equipartition_loss
    {dL dC dR dG Z0 : F}
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (h_heav : dR * dC = dL * dG) :
    dR = sq Z0 * dG ∧
    dR / dL = dG / dC ∧
    (∀ v i : F, v = Z0 * i →
      heavisideWaveMinus Z0 v i = 0 ∧
      (dC * sq v) / 2 = (dL * sq i) / 2 ∧
      (dL * sq i) / 2 + (dC * sq v) / 2 = dC * sq v) ∧
    (∀ v_bar i_bar : F, v_bar = Z0 * i_bar →
      dR * sq i_bar = dG * sq v_bar ∧
      dR * sq i_bar + dG * sq v_bar = 2 * (dG * sq v_bar)) := by
  have h_eqv := emergent_heaviside_zero_backscatter_iff dR dG hZ0 hdC hdL
  have hdR_eq : dR = sq Z0 * dG := h_eqv.2.2.1.mp h_heav
  have h_rate_eq : dR / dL = dG / dC := h_eqv.2.1.mp h_heav
  have h_energy :
      ∀ v i : F, v = Z0 * i →
        heavisideWaveMinus Z0 v i = 0 ∧
        (dC * sq v) / 2 = (dL * sq i) / 2 ∧
        (dL * sq i) / 2 + (dC * sq v) / 2 = dC * sq v := by
    intro v i hvi
    have hw_zero : heavisideWaveMinus Z0 v i = 0 := by
      unfold heavisideWaveMinus
      rw [hvi, sub_self]
    have h_em_raw : dC * sq v = dL * sq i := by
      rw [hvi, m43_sq_mul Z0 i, ← mul_assoc dC (sq Z0) (sq i),
          mul_comm dC (sq Z0), ← hdL]
    have h_em : (dC * sq v) / 2 = (dL * sq i) / 2 := by rw [h_em_raw]
    have h_tot : (dL * sq i) / 2 + (dC * sq v) / 2 = dC * sq v := by
      calc (dL * sq i) / 2 + (dC * sq v) / 2
        _ = (dC * sq v) / 2 + (dC * sq v) / 2 := by rw [← h_em]
        _ = ((dC * sq v) + (dC * sq v)) / 2 := m43_add_div _ _ 2
        _ = ((dC * sq v) * 2) / 2 := by rw [← m43_two_mul (dC * sq v), mul_comm 2 _]
        _ = dC * sq v := mul_div_cancel_right (dC * sq v) two_ne_zero
    exact ⟨hw_zero, h_em, h_tot⟩
  have h_loss :
      ∀ v_bar i_bar : F, v_bar = Z0 * i_bar →
        dR * sq i_bar = dG * sq v_bar ∧
        dR * sq i_bar + dG * sq v_bar = 2 * (dG * sq v_bar) := by
    intro v_bar i_bar hv_bar
    have h_rg : dR * sq i_bar = dG * sq v_bar := by
      calc dR * sq i_bar
        _ = (sq Z0 * dG) * sq i_bar := by rw [hdR_eq]
        _ = dG * (sq Z0 * sq i_bar) := by
            rw [mul_comm (sq Z0) dG, mul_assoc dG (sq Z0) (sq i_bar)]
        _ = dG * sq (Z0 * i_bar) := by rw [← m43_sq_mul Z0 i_bar]
        _ = dG * sq v_bar := by rw [← hv_bar]
    have h_sum : dR * sq i_bar + dG * sq v_bar = 2 * (dG * sq v_bar) := by
      rw [h_rg, ← m43_two_mul (dG * sq v_bar)]
    exact ⟨h_rg, h_sum⟩
  exact ⟨hdR_eq, h_rate_eq, h_energy, h_loss⟩

/-- **Theorem 43.5 (`emergent_heaviside_energy_dissipation_diagonalization`)**:
    **Riemann-Wave Energy & Rayleigh-Dissipation Diagonalization Theorem**:
    For any waveguide cell with `0 < Z0`, `0 < dC`, and `dL = sq Z0 * dC`:
    1. Total electromagnetic stored energy diagonalizes unconditionally into independent forward and
       backward squared wave energies:
       `(dL * sq i) / 2 + (dC * sq v) / 2 = (dC * sq w_plus) / 4 + (dC * sq w_minus) / 4`,
    2. Total series + shunt dissipation obeys the exact interference identity
       `4 * (dR * sq i_bar + dG * sq v_bar) = (dG + dR / sq Z0) * (sq w_plus_bar + sq w_minus_bar) + 2 * ((dG - dR / sq Z0) * (w_plus_bar * w_minus_bar))`,
    3. Under Heaviside's condition `dR * dC = dL * dG`, cross-wave dissipation interference vanishes
       identically: `dR * sq i_bar + dG * sq v_bar = (dG * sq w_plus_bar) / 2 + (dG * sq w_minus_bar) / 2`. -/
theorem emergent_heaviside_energy_dissipation_diagonalization
    {dL dC dR dG Z0 : F}
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (v i v_bar i_bar : F) :
    let w_plus := heavisideWavePlus Z0 v i
    let w_minus := heavisideWaveMinus Z0 v i
    let w_plus_bar := heavisideWavePlus Z0 v_bar i_bar
    let w_minus_bar := heavisideWaveMinus Z0 v_bar i_bar
    (dL * sq i) / 2 + (dC * sq v) / 2 =
      (dC * sq w_plus) / 4 + (dC * sq w_minus) / 4 ∧
    4 * (dR * sq i_bar + dG * sq v_bar) =
      (dG + dR / sq Z0) * (sq w_plus_bar + sq w_minus_bar) +
        2 * ((dG - dR / sq Z0) * (w_plus_bar * w_minus_bar)) ∧
    (dR * dC = dL * dG →
      dR * sq i_bar + dG * sq v_bar =
        (dG * sq w_plus_bar) / 2 + (dG * sq w_minus_bar) / 2) := by
  intro w_plus w_minus w_plus_bar w_minus_bar
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hZ0_sq_ne : sq Z0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hZ0_ne)
  have h_en :
      (dL * sq i) / 2 + (dC * sq v) / 2 =
        (dC * sq w_plus) / 4 + (dC * sq w_minus) / 4 := by
    apply eq_of_mul_right_cancel four_ne_zero
    have h_lhs : ((dL * sq i) / 2 + (dC * sq v) / 2) * 4 = 2 * (dC * (sq v + sq (Z0 * i))) := by
      calc ((dL * sq i) / 2 + (dC * sq v) / 2) * 4
        _ = (((dL * sq i + dC * sq v) / 2) * 2) * 2 := by
            rw [m43_add_div, ← m43_two_mul_two, ← mul_assoc _ 2 2]
        _ = (dL * sq i + dC * sq v) * 2 := by rw [div_mul_cancel _ two_ne_zero]
        _ = 2 * (dC * sq v + (sq Z0 * dC) * sq i) := by
            rw [mul_comm _ 2, hdL, add_comm (sq Z0 * dC * sq i) (dC * sq v)]
        _ = 2 * (dC * (sq v + sq (Z0 * i))) := by
            rw [mul_comm (sq Z0) dC, mul_assoc dC (sq Z0) (sq i),
                ← m43_sq_mul Z0 i, ← mul_add dC (sq v) (sq (Z0 * i))]
    have h_rhs : ((dC * sq w_plus) / 4 + (dC * sq w_minus) / 4) * 4 =
        2 * (dC * (sq v + sq (Z0 * i))) := by
      calc ((dC * sq w_plus) / 4 + (dC * sq w_minus) / 4) * 4
        _ = ((dC * (sq w_plus + sq w_minus)) / 4) * 4 := by
            rw [m43_add_div, ← mul_add dC (sq w_plus) (sq w_minus)]
        _ = dC * (sq (v + Z0 * i) + sq (v - Z0 * i)) :=
            div_mul_cancel _ four_ne_zero
        _ = dC * (2 * (sq v + sq (Z0 * i))) := by rw [m43_parallelogram_sq v (Z0 * i)]
        _ = 2 * (dC * (sq v + sq (Z0 * i))) := by
            rw [← mul_assoc dC 2 _, mul_comm dC 2, mul_assoc 2 dC _]
    exact h_lhs.trans h_rhs.symm
  have h_diss :
      4 * (dR * sq i_bar + dG * sq v_bar) =
        (dG + dR / sq Z0) * (sq w_plus_bar + sq w_minus_bar) +
          2 * ((dG - dR / sq Z0) * (w_plus_bar * w_minus_bar)) := by
    have h2v : w_plus_bar + w_minus_bar = 2 * v_bar := m43_sum_add_diff v_bar (Z0 * i_bar)
    have h2i : w_plus_bar - w_minus_bar = 2 * (Z0 * i_bar) := m43_sum_sub_diff v_bar (Z0 * i_bar)
    have h_par : sq (w_plus_bar + w_minus_bar) + sq (w_plus_bar - w_minus_bar) =
        2 * (sq w_plus_bar + sq w_minus_bar) := m43_parallelogram_sq w_plus_bar w_minus_bar
    have h_pol : sq (w_plus_bar + w_minus_bar) - sq (w_plus_bar - w_minus_bar) =
        4 * (w_plus_bar * w_minus_bar) := m43_polarization_identity w_plus_bar w_minus_bar
    have h_sum_sq :
        sq (w_plus_bar + w_minus_bar) =
          (sq w_plus_bar + sq w_minus_bar) + 2 * (w_plus_bar * w_minus_bar) := by
      apply m43_eq_of_mul_left_cancel two_ne_zero
      calc 2 * sq (w_plus_bar + w_minus_bar)
        _ = (sq (w_plus_bar + w_minus_bar) + sq (w_plus_bar - w_minus_bar)) +
              (sq (w_plus_bar + w_minus_bar) - sq (w_plus_bar - w_minus_bar)) :=
            (m43_sum_add_diff _ _).symm
        _ = 2 * (sq w_plus_bar + sq w_minus_bar) + (2 * 2) * (w_plus_bar * w_minus_bar) := by
            rw [h_par, h_pol, m43_two_mul_two]
        _ = 2 * ((sq w_plus_bar + sq w_minus_bar) + 2 * (w_plus_bar * w_minus_bar)) := by
            rw [mul_assoc 2 2 _, ← mul_add 2 _ _]
    have h_diff_sq :
        sq (w_plus_bar - w_minus_bar) =
          (sq w_plus_bar + sq w_minus_bar) - 2 * (w_plus_bar * w_minus_bar) := by
      apply m43_eq_of_mul_left_cancel two_ne_zero
      calc 2 * sq (w_plus_bar - w_minus_bar)
        _ = (sq (w_plus_bar + w_minus_bar) + sq (w_plus_bar - w_minus_bar)) -
              (sq (w_plus_bar + w_minus_bar) - sq (w_plus_bar - w_minus_bar)) :=
            (m43_sum_sub_diff _ _).symm
        _ = 2 * (sq w_plus_bar + sq w_minus_bar) - (2 * 2) * (w_plus_bar * w_minus_bar) := by
            rw [h_par, h_pol, m43_two_mul_two]
        _ = 2 * ((sq w_plus_bar + sq w_minus_bar) - 2 * (w_plus_bar * w_minus_bar)) := by
            rw [mul_assoc 2 2 _, ← mul_sub 2 _ _]
    have h4v_sq : 4 * sq v_bar = sq (w_plus_bar + w_minus_bar) := by
      rw [h2v, m43_sq_mul 2 v_bar]
      unfold sq
      rw [m43_two_mul_two]
    have h4i_sq : 4 * (dR * sq i_bar) = (dR / sq Z0) * sq (w_plus_bar - w_minus_bar) := by
      rw [h2i, m43_sq_mul 2 (Z0 * i_bar), m43_sq_mul Z0 i_bar]
      have hsq2 : sq (2 : F) = 4 := m43_two_mul_two
      rw [hsq2]
      calc 4 * (dR * sq i_bar)
        _ = dR * (4 * sq i_bar) := by
            rw [← mul_assoc 4 dR _, mul_comm 4 dR, mul_assoc dR 4 _]
        _ = ((dR / sq Z0) * sq Z0) * (4 * sq i_bar) := by
            rw [div_mul_cancel dR hZ0_sq_ne]
        _ = (dR / sq Z0) * (4 * (sq Z0 * sq i_bar)) := by
            rw [mul_assoc (dR / sq Z0) (sq Z0) _,
                ← mul_assoc (sq Z0) 4 _, mul_comm (sq Z0) 4, mul_assoc 4 (sq Z0) _]
    let S := sq w_plus_bar + sq w_minus_bar
    let P := 2 * (w_plus_bar * w_minus_bar)
    calc 4 * (dR * sq i_bar + dG * sq v_bar)
      _ = 4 * (dG * sq v_bar) + 4 * (dR * sq i_bar) := by
          rw [add_comm (dR * sq i_bar) (dG * sq v_bar), mul_add 4 _ _]
      _ = dG * (4 * sq v_bar) + (dR / sq Z0) * sq (w_plus_bar - w_minus_bar) := by
          rw [← mul_assoc 4 dG _, mul_comm 4 dG, mul_assoc dG 4 _, h4i_sq]
      _ = dG * (S + P) + (dR / sq Z0) * (S - P) := by rw [h4v_sq, h_sum_sq, h_diff_sq]
      _ = (dG * S + dG * P) + ((dR / sq Z0) * S + (-((dR / sq Z0) * P))) := by
          rw [mul_add dG S P, mul_sub (dR / sq Z0) S P, sub_eq_add_neg ((dR / sq Z0) * S) _]
      _ = (dG * S + (dR / sq Z0) * S) + (dG * P - (dR / sq Z0) * P) := by
          rw [add_add_add_comm, ← sub_eq_add_neg (dG * P) _]
      _ = (dG + dR / sq Z0) * S + (dG - dR / sq Z0) * P := by
          rw [← add_mul, ← sub_mul]
      _ = (dG + dR / sq Z0) * (sq w_plus_bar + sq w_minus_bar) +
            2 * ((dG - dR / sq Z0) * (w_plus_bar * w_minus_bar)) := by
          show (dG + dR / sq Z0) * S + (dG - dR / sq Z0) * (2 * (w_plus_bar * w_minus_bar)) = _
          rw [← mul_assoc (dG - dR / sq Z0) 2 _, mul_comm (dG - dR / sq Z0) 2,
              mul_assoc 2 (dG - dR / sq Z0) _]
  have h_heav_diag :
      dR * dC = dL * dG →
        dR * sq i_bar + dG * sq v_bar =
          (dG * sq w_plus_bar) / 2 + (dG * sq w_minus_bar) / 2 := by
    intro h_heav
    have h_eqv := emergent_heaviside_zero_backscatter_iff dR dG hZ0 hdC hdL
    have hc0 : dG - dR / sq Z0 = 0 := h_eqv.1.mpr h_heav
    have hdR_sq : dR = sq Z0 * dG := h_eqv.2.2.1.mp h_heav
    have h_sum_g : dG + dR / sq Z0 = 2 * dG := by
      rw [hdR_sq, mul_comm (sq Z0) dG, mul_div_cancel_right dG hZ0_sq_ne, ← m43_two_mul dG]
    apply m43_eq_of_mul_left_cancel four_ne_zero
    calc 4 * (dR * sq i_bar + dG * sq v_bar)
      _ = (2 * dG) * (sq w_plus_bar + sq w_minus_bar) + 2 * (0 * (w_plus_bar * w_minus_bar)) := by
          rw [h_diss, hc0, h_sum_g]
      _ = 2 * (dG * (sq w_plus_bar + sq w_minus_bar)) := by
          rw [zero_mul, mul_zero, add_zero, mul_assoc 2 dG _]
      _ = (2 * 2) * ((dG * (sq w_plus_bar + sq w_minus_bar)) / 2) := by
          rw [mul_assoc 2 2 _, mul_div_cancel_left _ two_ne_zero]
      _ = 4 * ((dG * sq w_plus_bar) / 2 + (dG * sq w_minus_bar) / 2) := by
          rw [m43_two_mul_two, m43_add_div, ← mul_add dG _ _]
  exact ⟨h_en, h_diss, h_heav_diag⟩

/-- **Theorem 43.6 (`emergent_heaviside_uniform_cayley_attenuation`)**:
    **Exact Shape-Preserving Uniform Cayley Attenuation Under Heaviside's Condition**:
    When `dR * dC = dL * dG` (`dL = sq Z0 * dC`, `0 < Z0`, `0 < dC`, `gamma := dG / dC`):
    1. Equal series and shunt relaxation rates: `dR / dL = gamma`,
    2. Complete decoupling of forward and backward Riemann wave evolution for arbitrary spatial
       differences `(dx_v, dx_i)` and arbitrary counter-propagating wave `w_minus`:
       `dC * (w_plus_1 - w_plus_0) = dt * ((dx_i + dx_v / Z0) - dG * w_plus_bar)` and
       `dC * (w_minus_1 - w_minus_0) = dt * ((dx_i - dx_v / Z0) - dG * w_minus_bar)`,
    3. In any co-moving or spatially uniform mode (`dx_i + dx_v / Z0 = 0`, in particular when
       `dx_v = 0 ∧ dx_i = 0`) with `0 < dt` and `0 ≤ dG` (`0 ≤ gamma`), `0 < 2 + dt * gamma` and
       `w_plus_1 = ((2 - dt * gamma) / (2 + dt * gamma)) * w_plus_0`,
    4. Exact Cayley unitarity defect `1 - sq λ = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma)`,
       yielding unconditional passivity `sq λ ≤ 1` (`0 ≤ dG`) and strict contraction `sq λ < 1`
       whenever `0 < dt ∧ 0 < gamma` (`0 < dG`). -/
theorem emergent_heaviside_uniform_cayley_attenuation
    (dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i : F)
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (h_heav : dR * dC = dL * dG)
    (hv_bar : v_bar = (v1 + v0) / 2)
    (hi_bar : i_bar = (i1 + i0) / 2)
    (h_faraday : dL * (i1 - i0) = dt * (dx_v - dR * i_bar))
    (h_gauss : dC * (v1 - v0) = dt * (dx_i - dG * v_bar)) :
    let gamma := dG / dC
    let lam := heavisideCayleyFactor dt gamma
    let w_plus_0 := heavisideWavePlus Z0 v0 i0
    let w_plus_1 := heavisideWavePlus Z0 v1 i1
    let w_minus_0 := heavisideWaveMinus Z0 v0 i0
    let w_minus_1 := heavisideWaveMinus Z0 v1 i1
    let w_plus_bar := (w_plus_1 + w_plus_0) / 2
    let w_minus_bar := (w_minus_1 + w_minus_0) / 2
    dR / dL = gamma ∧
    dC * (w_plus_1 - w_plus_0) = dt * ((dx_i + dx_v / Z0) - dG * w_plus_bar) ∧
    dC * (w_minus_1 - w_minus_0) = dt * ((dx_i - dx_v / Z0) - dG * w_minus_bar) ∧
    (dx_i + dx_v / Z0 = 0 → (0 : F) < dt → (0 : F) ≤ gamma →
      (0 : F) < 2 + dt * gamma ∧
      w_plus_1 = ((2 - dt * gamma) / (2 + dt * gamma)) * w_plus_0 ∧
      1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) ∧
      sq lam ≤ 1) ∧
    ((0 : F) < dt → (0 : F) < gamma → sq lam < 1) := by
  intro gamma lam w_plus_0 w_plus_1 w_minus_0 w_minus_1 w_plus_bar w_minus_bar
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hZ0_sq_ne : sq Z0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hZ0_ne)
  have hdC_ne : dC ≠ 0 := ne_of_gt hdC
  have h_eqv := emergent_heaviside_zero_backscatter_iff dR dG hZ0 hdC hdL
  have h_rate : dR / dL = gamma := h_eqv.2.1.mp h_heav
  have hc0 : dG - dR / sq Z0 = 0 := h_eqv.1.mpr h_heav
  have hdR_sq : dR = sq Z0 * dG := h_eqv.2.2.1.mp h_heav
  have h_sum_g : dG + dR / sq Z0 = 2 * dG := by
    rw [hdR_sq, mul_comm (sq Z0) dG, mul_div_cancel_right dG hZ0_sq_ne, ← m43_two_mul dG]
  have h_coup :=
    emergent_lossy_telegrapher_riemann_coupling_identity
      dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i
      hZ0 hdC hdL hv_bar hi_bar h_faraday h_gauss
  have h_dec_p : dC * (w_plus_1 - w_plus_0) = dt * ((dx_i + dx_v / Z0) - dG * w_plus_bar) := by
    apply m43_eq_of_mul_left_cancel two_ne_zero
    calc 2 * (dC * (w_plus_1 - w_plus_0))
      _ = 2 * dC * (w_plus_1 - w_plus_0) := (mul_assoc 2 dC _).symm
      _ = dt * (2 * (dx_i + dx_v / Z0) - ((2 * dG) * w_plus_bar + 0 * w_minus_bar)) := by
          have hp := h_coup.2.2.1
          rw [hc0, h_sum_g] at hp
          exact hp
      _ = dt * (2 * ((dx_i + dx_v / Z0) - dG * w_plus_bar)) := by
          rw [zero_mul, add_zero, mul_assoc 2 dG w_plus_bar, ← mul_sub 2 _ _]
      _ = 2 * (dt * ((dx_i + dx_v / Z0) - dG * w_plus_bar)) := by
          rw [← mul_assoc dt 2 _, mul_comm dt 2, mul_assoc 2 dt _]
  have h_dec_m : dC * (w_minus_1 - w_minus_0) = dt * ((dx_i - dx_v / Z0) - dG * w_minus_bar) := by
    apply m43_eq_of_mul_left_cancel two_ne_zero
    calc 2 * (dC * (w_minus_1 - w_minus_0))
      _ = 2 * dC * (w_minus_1 - w_minus_0) := (mul_assoc 2 dC _).symm
      _ = dt * (2 * (dx_i - dx_v / Z0) - (0 * w_plus_bar + (2 * dG) * w_minus_bar)) := by
          have hm := h_coup.2.2.2
          rw [hc0, h_sum_g] at hm
          exact hm
      _ = dt * (2 * ((dx_i - dx_v / Z0) - dG * w_minus_bar)) := by
          rw [zero_mul, zero_add, mul_assoc 2 dG w_minus_bar, ← mul_sub 2 _ _]
      _ = 2 * (dt * ((dx_i - dx_v / Z0) - dG * w_minus_bar)) := by
          rw [← mul_assoc dt 2 _, mul_comm dt 2, mul_assoc 2 dt _]
  have h_defect_id :
      ∀ (hdt : (0 : F) < dt) (hgam_nn : (0 : F) ≤ gamma),
        (0 : F) < 2 + dt * gamma ∧
        1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) := by
    intro hdt hgam_nn
    have h_denom_pos : (0 : F) < 2 + dt * gamma :=
      add_pos_of_pos_of_nonneg two_pos (mul_nonneg (le_of_lt hdt) hgam_nn)
    have h_denom_ne : 2 + dt * gamma ≠ 0 := ne_of_gt h_denom_pos
    have h_denom_sq_ne : sq (2 + dt * gamma) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h_denom_ne)
    have h_def : 1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) := by
      show 1 - sq ((2 - dt * gamma) / (2 + dt * gamma)) = _
      calc 1 - sq ((2 - dt * gamma) / (2 + dt * gamma))
        _ = sq (2 + dt * gamma) / sq (2 + dt * gamma) -
              sq (2 - dt * gamma) / sq (2 + dt * gamma) := by
            rw [← m43_div_self h_denom_sq_ne, m43_sq_div _ _ h_denom_ne]
        _ = (sq (2 + dt * gamma) - sq (2 - dt * gamma)) / sq (2 + dt * gamma) :=
            m43_sub_div _ _ _
        _ = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) := by
            rw [m43_polarization_identity 2 (dt * gamma)]
    exact ⟨h_denom_pos, h_def⟩
  have h_cayley :
      dx_i + dx_v / Z0 = 0 → (0 : F) < dt → (0 : F) ≤ gamma →
        (0 : F) < 2 + dt * gamma ∧
        w_plus_1 = ((2 - dt * gamma) / (2 + dt * gamma)) * w_plus_0 ∧
        1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) ∧
        sq lam ≤ 1 := by
    intro h_comov hdt hgam_nn
    have h_dd := h_defect_id hdt hgam_nn
    have h_denom_pos : (0 : F) < 2 + dt * gamma := h_dd.1
    have h_denom_ne : 2 + dt * gamma ≠ 0 := ne_of_gt h_denom_pos
    have hdG_eq : dG = dC * gamma := (mul_div_cancel_left dG hdC_ne).symm
    have h_lin : (2 + dt * gamma) * w_plus_1 = (2 - dt * gamma) * w_plus_0 := by
      have h1 : dC * (2 * (w_plus_1 - w_plus_0)) = -(dC * ((dt * gamma) * (w_plus_1 + w_plus_0))) := by
        calc dC * (2 * (w_plus_1 - w_plus_0))
          _ = 2 * (dC * (w_plus_1 - w_plus_0)) := by
              rw [← mul_assoc dC 2 _, mul_comm dC 2, mul_assoc 2 dC _]
          _ = 2 * (dt * (0 - (dC * gamma) * ((w_plus_1 + w_plus_0) / 2))) := by
              rw [h_dec_p, h_comov, hdG_eq]
          _ = -(2 * (dt * ((dC * gamma) * ((w_plus_1 + w_plus_0) / 2)))) := by
              rw [sub_eq_add_neg 0 _, zero_add, mul_neg dt _, mul_neg 2 _]
          _ = -((dC * (dt * gamma)) * (2 * ((w_plus_1 + w_plus_0) / 2))) := by
              have h_rearr :
                  2 * (dt * ((dC * gamma) * ((w_plus_1 + w_plus_0) / 2))) =
                    (dC * (dt * gamma)) * (2 * ((w_plus_1 + w_plus_0) / 2)) := by
                calc 2 * (dt * ((dC * gamma) * ((w_plus_1 + w_plus_0) / 2)))
                  _ = (dt * (dC * gamma)) * (2 * ((w_plus_1 + w_plus_0) / 2)) := by
                      rw [← mul_assoc dt (dC * gamma) _,
                          ← mul_assoc 2 (dt * (dC * gamma)) _,
                          mul_comm 2 (dt * (dC * gamma)),
                          mul_assoc (dt * (dC * gamma)) 2 _]
                  _ = (dC * (dt * gamma)) * (2 * ((w_plus_1 + w_plus_0) / 2)) := by
                      rw [← mul_assoc dt dC gamma, mul_comm dt dC, mul_assoc dC dt gamma]
              rw [h_rearr]
          _ = -(dC * ((dt * gamma) * (w_plus_1 + w_plus_0))) := by
              rw [mul_div_cancel_left _ two_ne_zero, mul_assoc dC (dt * gamma) _]
      have h2 : 2 * (w_plus_1 - w_plus_0) = -((dt * gamma) * (w_plus_1 + w_plus_0)) := by
        apply m43_eq_of_mul_left_cancel hdC_ne
        rw [h1, mul_neg]
      have h3 : 2 * (w_plus_1 - w_plus_0) + (dt * gamma) * (w_plus_1 + w_plus_0) = 0 := by
        rw [h2, neg_add_cancel]
      have h4 : (2 + dt * gamma) * w_plus_1 - (2 - dt * gamma) * w_plus_0 = 0 := by
        calc (2 + dt * gamma) * w_plus_1 - (2 - dt * gamma) * w_plus_0
          _ = (2 * w_plus_1 + (dt * gamma) * w_plus_1) +
                ((-(2 * w_plus_0)) + (dt * gamma) * w_plus_0) := by
              rw [add_mul, sub_mul, sub_eq_add_neg _ (2 * w_plus_0 - _),
                  sub_eq_add_neg (2 * w_plus_0) _, neg_add, neg_neg]
          _ = (2 * w_plus_1 - 2 * w_plus_0) +
                ((dt * gamma) * w_plus_1 + (dt * gamma) * w_plus_0) := by
              rw [add_add_add_comm, ← sub_eq_add_neg (2 * w_plus_1) (2 * w_plus_0)]
          _ = 2 * (w_plus_1 - w_plus_0) + (dt * gamma) * (w_plus_1 + w_plus_0) := by
              rw [← mul_sub 2 w_plus_1 w_plus_0, ← mul_add (dt * gamma) w_plus_1 w_plus_0]
          _ = 0 := h3
      exact sub_eq_zero_iff.mp h4
    have h_step : w_plus_1 = ((2 - dt * gamma) / (2 + dt * gamma)) * w_plus_0 := by
      apply m43_eq_of_mul_left_cancel h_denom_ne
      rw [h_lin, ← mul_assoc (2 + dt * gamma) _ w_plus_0,
          mul_div_cancel_left (2 - dt * gamma) h_denom_ne]
    have h_passive : sq lam ≤ 1 := by
      apply hyst_sub_nonneg_iff.mp
      rw [h_dd.2]
      have h_num_nn : (0 : F) ≤ 4 * (2 * (dt * gamma)) :=
        mul_nonneg (le_of_lt four_pos)
          (mul_nonneg (le_of_lt two_pos) (mul_nonneg (le_of_lt hdt) hgam_nn))
      exact m43_div_nonneg h_num_nn (sq_pos_of_ne_zero h_denom_ne)
    exact ⟨h_denom_pos, h_step, h_dd.2, h_passive⟩
  have h_strict : (0 : F) < dt → (0 : F) < gamma → sq lam < 1 := by
    intro hdt hgam_pos
    have h_dd := h_defect_id hdt (le_of_lt hgam_pos)
    apply lt_of_sub_pos
    rw [h_dd.2]
    have h_num_pos : (0 : F) < 4 * (2 * (dt * gamma)) :=
      OrderedField.mul_pos four_pos
        (OrderedField.mul_pos two_pos (OrderedField.mul_pos hdt hgam_pos))
    exact div_pos h_num_pos (sq_pos_of_ne_zero (ne_of_gt h_dd.1))
  exact ⟨h_rate, h_dec_p, h_dec_m, h_cayley, h_strict⟩

/-- **Theorem 43.7 (`emergent_heaviside_multimode_shape_preservation`)**:
    **Waveform Multi-Mode Shape & Cross-Ratio Preservation**:
    When a `K`-component pulse `(w_plus_0 : Fin K → F)` evolves under Heaviside's frequency-independent
    Cayley factor `w_plus_1 k = heavisideCayleyFactor dt gamma * w_plus_0 k`:
    1. Every pair of spectral/wavelet components `(j, k)` preserves its exact amplitude cross-ratio
       `w_plus_1 j * w_plus_0 k = w_plus_1 k * w_plus_0 j` (zero dispersion / zero waveform distortion),
    2. Total `L²` pulse energy scales uniformly by `sq (heavisideCayleyFactor dt gamma)`, strictly
       contracting whenever `0 < dt`, `0 < gamma`, and at least one mode `k0` is active (`w_plus_0 k0 ≠ 0`). -/
theorem emergent_heaviside_multimode_shape_preservation
    {K : Nat} (dt gamma : F) (w_plus_0 w_plus_1 : Fin K → F)
    (h_uniform : ∀ k : Fin K, w_plus_1 k = heavisideCayleyFactor dt gamma * w_plus_0 k) :
    let lam := heavisideCayleyFactor dt gamma
    (∀ j k : Fin K, w_plus_1 j * w_plus_0 k = w_plus_1 k * w_plus_0 j) ∧
    finSum K (fun k => sq (w_plus_1 k)) =
      sq lam * finSum K (fun k => sq (w_plus_0 k)) ∧
    ((0 : F) < dt → (0 : F) < gamma →
      ∀ k0 : Fin K, w_plus_0 k0 ≠ 0 →
        finSum K (fun k => sq (w_plus_1 k)) < finSum K (fun k => sq (w_plus_0 k))) := by
  intro lam
  have h_ratio : ∀ j k : Fin K, w_plus_1 j * w_plus_0 k = w_plus_1 k * w_plus_0 j := by
    intro j k
    rw [h_uniform j, h_uniform k]
    calc (lam * w_plus_0 j) * w_plus_0 k
      _ = lam * (w_plus_0 j * w_plus_0 k) := mul_assoc lam _ _
      _ = lam * (w_plus_0 k * w_plus_0 j) := by rw [mul_comm (w_plus_0 j) (w_plus_0 k)]
      _ = (lam * w_plus_0 k) * w_plus_0 j := (mul_assoc lam _ _).symm
  have h_l2 :
      finSum K (fun k => sq (w_plus_1 k)) =
        sq lam * finSum K (fun k => sq (w_plus_0 k)) := by
    rw [mul_finSum]
    apply finSum_congr
    intro k
    exact (congrArg sq (h_uniform k)).trans (m43_sq_mul lam (w_plus_0 k))
  have h_strict :
      (0 : F) < dt → (0 : F) < gamma →
        ∀ k0 : Fin K, w_plus_0 k0 ≠ 0 →
          finSum K (fun k => sq (w_plus_1 k)) < finSum K (fun k => sq (w_plus_0 k)) := by
    intro hdt hgam k0 hk0
    have h_denom_pos : (0 : F) < 2 + dt * gamma :=
      add_pos two_pos (OrderedField.mul_pos hdt hgam)
    have h_denom_ne : 2 + dt * gamma ≠ 0 := ne_of_gt h_denom_pos
    have h_denom_sq_ne : sq (2 + dt * gamma) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h_denom_ne)
    have h_lam_lt : sq lam < 1 := by
      apply lt_of_sub_pos
      have h_def : 1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) := by
        show 1 - sq ((2 - dt * gamma) / (2 + dt * gamma)) = _
        rw [← m43_div_self h_denom_sq_ne, m43_sq_div _ _ h_denom_ne,
            m43_sub_div, m43_polarization_identity 2 (dt * gamma)]
      rw [h_def]
      exact div_pos
        (OrderedField.mul_pos four_pos
          (OrderedField.mul_pos two_pos (OrderedField.mul_pos hdt hgam)))
        (sq_pos_of_ne_zero h_denom_ne)
    have h_sum_pos : (0 : F) < finSum K (fun k => sq (w_plus_0 k)) :=
      finSum_pos_of_pos_at K (fun k => sq (w_plus_0 k))
        (fun k => sq_nonneg (w_plus_0 k)) k0 (sq_pos_of_ne_zero hk0)
    rw [h_l2]
    calc sq lam * finSum K (fun k => sq (w_plus_0 k))
      _ < 1 * finSum K (fun k => sq (w_plus_0 k)) := mul_lt_mul_of_pos_right h_lam_lt h_sum_pos
      _ = finSum K (fun k => sq (w_plus_0 k)) := one_mul _
  exact ⟨h_ratio, h_l2, h_strict⟩

/-- **Theorem 43.8 (`emergent_heaviside_minimizes_spatial_wave_attenuation`)**:
    **Emergent Global AM-GM Minimum of Spatial Wave Attenuation at Heaviside's Condition**:
    For fixed cable losses `(0 < dR, 0 < dG)` and ANY adjustable surge impedance `0 < Z0`,
    the spatial wave attenuation constant `alpha_spatial(Z0) = dR / (2 * Z0) + (dG * Z0) / 2`
    satisfies:
    1. **Exact AM-GM Square-Completion Identity**:
       `sq (spatialWaveAtten dR dG Z0) - dR * dG = sq (dR / (2 * Z0) - (dG * Z0) / 2)`,
    2. **Universal Lower Bound**: `0 < spatialWaveAtten dR dG Z0` and
       `dR * dG ≤ sq (spatialWaveAtten dR dG Z0)`,
    3. **Unique Global Minimum iff Heaviside's Condition Holds**:
       `sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ sq Z0 = dR / dG`
       (and for `dL = sq Z0 * dC` with `0 < dC`, `sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ dR * dC = dL * dG`),
    4. **Strict Global Optimality**: If `0 < Z_opt` satisfies Heaviside's balance `sq Z_opt = dR / dG`,
       then `spatialWaveAtten dR dG Z_opt = dG * Z_opt`, `spatialWaveAtten dR dG Z_opt ≤ spatialWaveAtten dR dG Z0`,
       and `spatialWaveAtten dR dG Z_opt < spatialWaveAtten dR dG Z0` strictly whenever `Z0 ≠ Z_opt`. -/
theorem emergent_heaviside_minimizes_spatial_wave_attenuation
    {dR dG Z0 : F}
    (hdR : (0 : F) < dR)
    (hdG : (0 : F) < dG)
    (hZ0 : (0 : F) < Z0) :
    sq (spatialWaveAtten dR dG Z0) - dR * dG =
      sq (dR / (2 * Z0) - (dG * Z0) / 2) ∧
    (0 : F) < spatialWaveAtten dR dG Z0 ∧
    dR * dG ≤ sq (spatialWaveAtten dR dG Z0) ∧
    (sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ sq Z0 = dR / dG) ∧
    (∀ dL dC : F, (0 : F) < dC → dL = sq Z0 * dC →
      (sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ dR * dC = dL * dG)) ∧
    (∀ Z_opt : F, (0 : F) < Z_opt → sq Z_opt = dR / dG →
      spatialWaveAtten dR dG Z_opt = dG * Z_opt ∧
      spatialWaveAtten dR dG Z_opt ≤ spatialWaveAtten dR dG Z0 ∧
      (Z0 ≠ Z_opt → spatialWaveAtten dR dG Z_opt < spatialWaveAtten dR dG Z0)) := by
  have hZ0_ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hdG_ne : dG ≠ 0 := ne_of_gt hdG
  have h2Z0_pos : (0 : F) < 2 * Z0 := OrderedField.mul_pos two_pos hZ0
  have h2Z0_ne : 2 * Z0 ≠ 0 := ne_of_gt h2Z0_pos
  have h_amgm_id :
      ∀ Z : F, Z ≠ 0 →
        sq (spatialWaveAtten dR dG Z) - dR * dG =
          sq (dR / (2 * Z) - (dG * Z) / 2) := by
    intro Z hZ
    have h2Z : 2 * Z ≠ 0 := mul_ne_zero two_ne_zero hZ
    let a := dR / (2 * Z)
    let b := (dG * Z) / 2
    have h4ab : 4 * (a * b) = dR * dG := by
      calc 4 * (a * b)
        _ = (2 * 2) * (a * b) := by rw [← m43_two_mul_two]
        _ = (2 * a) * (2 * b) := mul_mul_mul_comm 2 2 a b
        _ = (2 * (dR / (2 * Z))) * (dG * Z) := by
            show (2 * (dR / (2 * Z))) * (2 * ((dG * Z) / 2)) = _
            rw [mul_div_cancel_left (dG * Z) two_ne_zero]
        _ = (2 * (dR / (2 * Z))) * (Z * dG) := by rw [mul_comm dG Z]
        _ = (2 * Z) * ((dR / (2 * Z)) * dG) := mul_mul_mul_comm 2 (dR / (2 * Z)) Z dG
        _ = ((2 * Z) * (dR / (2 * Z))) * dG := (mul_assoc (2 * Z) _ dG).symm
        _ = dR * dG := by rw [mul_div_cancel_left dR h2Z]
    have h_pol : sq (a + b) - sq (a - b) = dR * dG :=
      (m43_polarization_identity a b).trans h4ab
    show sq (a + b) - dR * dG = sq (a - b)
    calc sq (a + b) - dR * dG
      _ = sq (a + b) - (sq (a + b) - sq (a - b)) := by rw [← h_pol]
      _ = (sq (a + b) + (-sq (a + b))) + sq (a - b) := by
          rw [sub_eq_add_neg (sq (a + b)) _, sub_eq_add_neg (sq (a + b)) (sq (a - b)),
              neg_add, neg_neg, ← add_assoc]
      _ = sq (a - b) := by rw [add_neg_cancel, zero_add]
  have h_gap := h_amgm_id Z0 hZ0_ne
  have h_pos : (0 : F) < spatialWaveAtten dR dG Z0 :=
    add_pos (div_pos hdR h2Z0_pos) (div_pos (OrderedField.mul_pos hdG hZ0) two_pos)
  have h_lb : dR * dG ≤ sq (spatialWaveAtten dR dG Z0) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_gap]
    exact sq_nonneg _
  have h_eq_iff : sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ sq Z0 = dR / dG := by
    constructor
    · intro h_eq
      have h_sq0 : sq (dR / (2 * Z0) - (dG * Z0) / 2) = 0 := by
        rw [← h_gap, h_eq, sub_self]
      have h_ab : dR / (2 * Z0) = (dG * Z0) / 2 :=
        sub_eq_zero_iff.mp (m43_sq_eq_zero_iff.mp h_sq0)
      have h_cross : dR * 2 = (2 * Z0) * (dG * Z0) :=
        (m43_div_eq_div_iff h2Z0_ne two_ne_zero).mp h_ab
      have h_rearr : (2 * Z0) * (dG * Z0) = (dG * sq Z0) * 2 := by
        unfold sq
        calc (2 * Z0) * (dG * Z0)
          _ = (2 * dG) * (Z0 * Z0) := mul_mul_mul_comm 2 Z0 dG Z0
          _ = 2 * (dG * (Z0 * Z0)) := mul_assoc 2 dG (Z0 * Z0)
          _ = (dG * (Z0 * Z0)) * 2 := mul_comm 2 _
      rw [h_rearr] at h_cross
      have hdR_eq : dR = dG * sq Z0 := eq_of_mul_right_cancel two_ne_zero h_cross
      exact (eq_div_iff_mul_eq hdG_ne).mpr hdR_eq.symm
    · intro h_zsq
      have hdR_eq : dG * sq Z0 = dR := (eq_div_iff_mul_eq hdG_ne).mp h_zsq
      have h_cross : dR * 2 = (2 * Z0) * (dG * Z0) := by
        unfold sq at hdR_eq
        calc dR * 2
          _ = (dG * (Z0 * Z0)) * 2 := by rw [← hdR_eq]
          _ = 2 * (dG * (Z0 * Z0)) := mul_comm _ 2
          _ = (2 * dG) * (Z0 * Z0) := (mul_assoc 2 dG (Z0 * Z0)).symm
          _ = (2 * Z0) * (dG * Z0) := mul_mul_mul_comm 2 dG Z0 Z0
      have h_ab : dR / (2 * Z0) = (dG * Z0) / 2 :=
        (m43_div_eq_div_iff h2Z0_ne two_ne_zero).mpr h_cross
      apply sub_eq_zero_iff.mp
      rw [h_gap, h_ab, sub_self]
      exact m43_sq_eq_zero_iff.mpr rfl
  have h_cell_iff :
      ∀ dL dC : F, (0 : F) < dC → dL = sq Z0 * dC →
        (sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ dR * dC = dL * dG) := by
    intro dL dC hdC hdL
    have h_heav_eqv := (emergent_heaviside_zero_backscatter_iff dR dG hZ0 hdC hdL).2.2.1
    constructor
    · intro h_min
      have h_zsq : sq Z0 = dR / dG := h_eq_iff.mp h_min
      have hdR_sq : dR = sq Z0 * dG := by
        rw [mul_comm (sq Z0) dG]
        exact ((eq_div_iff_mul_eq hdG_ne).mp h_zsq).symm
      exact h_heav_eqv.mpr hdR_sq
    · intro h_heav
      have hdR_sq : dR = sq Z0 * dG := h_heav_eqv.mp h_heav
      have h_zsq : sq Z0 = dR / dG := by
        apply (eq_div_iff_mul_eq hdG_ne).mpr
        rw [mul_comm dG (sq Z0)]
        exact hdR_sq.symm
      exact h_eq_iff.mpr h_zsq
  have h_opt :
      ∀ Z_opt : F, (0 : F) < Z_opt → sq Z_opt = dR / dG →
        spatialWaveAtten dR dG Z_opt = dG * Z_opt ∧
        spatialWaveAtten dR dG Z_opt ≤ spatialWaveAtten dR dG Z0 ∧
        (Z0 ≠ Z_opt → spatialWaveAtten dR dG Z_opt < spatialWaveAtten dR dG Z0) := by
    intro Z_opt hZ_opt hZ_opt_sq
    have h2Z_opt_pos : (0 : F) < 2 * Z_opt := OrderedField.mul_pos two_pos hZ_opt
    have h2Z_opt_ne : 2 * Z_opt ≠ 0 := ne_of_gt h2Z_opt_pos
    have hdR_opt : dR = dG * sq Z_opt := ((eq_div_iff_mul_eq hdG_ne).mp hZ_opt_sq).symm
    have h_opt_val : spatialWaveAtten dR dG Z_opt = dG * Z_opt := by
      unfold spatialWaveAtten
      have h_first : dR / (2 * Z_opt) = (dG * Z_opt) / 2 := by
        apply (m43_div_eq_div_iff h2Z_opt_ne two_ne_zero).mpr
        rw [hdR_opt]
        unfold sq
        calc (dG * (Z_opt * Z_opt)) * 2
          _ = 2 * (dG * (Z_opt * Z_opt)) := mul_comm _ 2
          _ = (2 * dG) * (Z_opt * Z_opt) := (mul_assoc 2 dG _).symm
          _ = (2 * Z_opt) * (dG * Z_opt) := mul_mul_mul_comm 2 dG Z_opt Z_opt
      rw [h_first, m43_add_div, ← m43_two_mul (dG * Z_opt), mul_comm 2 (dG * Z_opt),
          mul_div_cancel_right (dG * Z_opt) two_ne_zero]
    have h_opt_pos : (0 : F) < spatialWaveAtten dR dG Z_opt := by
      rw [h_opt_val]
      exact OrderedField.mul_pos hdG hZ_opt
    have h_opt_sq : sq (spatialWaveAtten dR dG Z_opt) = dR * dG := by
      rw [h_opt_val, m43_sq_mul dG Z_opt]
      calc sq dG * sq Z_opt
        _ = (dG * dG) * sq Z_opt := rfl
        _ = dG * (dG * sq Z_opt) := mul_assoc dG dG (sq Z_opt)
        _ = dG * dR := by rw [← hdR_opt]
        _ = dR * dG := mul_comm dG dR
    have h_le : spatialWaveAtten dR dG Z_opt ≤ spatialWaveAtten dR dG Z0 := by
      apply m43_pos_le_of_sq_le h_opt_pos h_pos
      rw [h_opt_sq]
      exact h_lb
    have h_strict_ne : Z0 ≠ Z_opt → spatialWaveAtten dR dG Z_opt < spatialWaveAtten dR dG Z0 := by
      intro hne
      apply m43_pos_lt_of_sq_lt h_opt_pos h_pos
      rw [h_opt_sq]
      cases (le_iff_lt_or_eq (dR * dG) (sq (spatialWaveAtten dR dG Z0))).mp h_lb with
      | inl hlt => exact hlt
      | inr heq =>
        have hz_eq : sq Z0 = sq Z_opt := (h_eq_iff.mp heq.symm).trans hZ_opt_sq.symm
        exact False.elim (hne (m43_pos_eq_of_sq_eq hZ0 hZ_opt hz_eq))
    exact ⟨h_opt_val, h_le, h_strict_ne⟩
  exact ⟨h_gap, h_pos, h_lb, h_eq_iff, h_cell_iff, h_opt⟩

/-- **Theorem 43.9 (`emergent_pupin_inductive_loading_reduces_attenuation`)**:
    **Pupin (1899) Inductive-Loading Attenuation Reduction Theorem**:
    For a resistance-dominated copper cable (`0 < dR`, `0 < dG`, `0 < dL`, `0 < dC`, and
    `dL * dG < dR * dC`, i.e. `dG / dC < dR / dL`), adding the lossless Pupin loading coil
    `L_pupin = pupinLoadingInductance dR dG dL dC = (dR * dC - dL * dG) / dG` (`dL_new := dL + L_pupin`,
    keeping `dR, dG, dC` fixed):
    1. `0 < L_pupin` and `dL < dL_new`,
    2. Restores Oliver Heaviside's 1887 Distortionless Condition `dR * dC = dL_new * dG`
       (`dR / dL_new = dG / dC`),
    3. Strictly increases squared surge impedance: `dL / dC < dL_new / dC` with `dL_new / dC = dR / dG`,
    4. For initial surge impedance `0 < Z0_old` (`dL = sq Z0_old * dC`) and loaded surge impedance
       `0 < Z0_new` (`dL_new = sq Z0_new * dC`), initial attenuation is series-resistance dominated
       (`(dG * Z0_old) / 2 < dR / (2 * Z0_old)`), `Z0_old < Z0_new`, and Pupin inductive loading
       **strictly reduces spatial wave attenuation** (`spatialWaveAtten dR dG Z0_new < spatialWaveAtten dR dG Z0_old`)
       down to its AM-GM global minimum `sq (spatialWaveAtten dR dG Z0_new) = dR * dG`! -/
theorem emergent_pupin_inductive_loading_reduces_attenuation
    {dR dG dL dC Z0_old Z0_new : F}
    (hdR : (0 : F) < dR)
    (hdG : (0 : F) < dG)
    (_hdL : (0 : F) < dL)
    (hdC : (0 : F) < dC)
    (h_resistive : dL * dG < dR * dC)
    (hZ_old_pos : (0 : F) < Z0_old)
    (hZ_old_sq : dL = sq Z0_old * dC)
    (hZ_new_pos : (0 : F) < Z0_new)
    (hZ_new_sq : dL + pupinLoadingInductance dR dG dL dC = sq Z0_new * dC) :
    let L_pupin := pupinLoadingInductance dR dG dL dC
    let dL_new := dL + L_pupin
    (0 : F) < L_pupin ∧
    dR * dC = dL_new * dG ∧
    dR / dL_new = dG / dC ∧
    dL / dC < dL_new / dC ∧
    dL_new / dC = dR / dG ∧
    Z0_old < Z0_new ∧
    (dG * Z0_old) / 2 < dR / (2 * Z0_old) ∧
    sq (spatialWaveAtten dR dG Z0_new) = dR * dG ∧
    spatialWaveAtten dR dG Z0_new < spatialWaveAtten dR dG Z0_old := by
  intro L_pupin dL_new
  have hdG_ne : dG ≠ 0 := ne_of_gt hdG
  have hdC_ne : dC ≠ 0 := ne_of_gt hdC
  have hL_pos : (0 : F) < L_pupin :=
    div_pos (sub_pos_of_lt h_resistive) hdG
  have h_heav_new : dR * dC = dL_new * dG := by
    show dR * dC = (dL + (dR * dC - dL * dG) / dG) * dG
    calc dR * dC
      _ = (dR * dC - dL * dG) + dL * dG := (sub_add_cancel (dR * dC) (dL * dG)).symm
      _ = dL * dG + ((dR * dC - dL * dG) / dG) * dG := by
          rw [add_comm _ (dL * dG), div_mul_cancel _ hdG_ne]
      _ = (dL + (dR * dC - dL * dG) / dG) * dG := (add_mul dL _ dG).symm
  have hdL_lt : dL < dL_new := by
    apply lt_of_sub_pos
    show (0 : F) < (dL + L_pupin) - dL
    rw [add_comm dL L_pupin, add_sub_cancel]
    exact hL_pos
  have h_rate_new : dR / dL_new = dG / dC :=
    (emergent_heaviside_zero_backscatter_iff dR dG hZ_new_pos hdC hZ_new_sq).2.1.mp h_heav_new
  have h_imp_lt : dL / dC < dL_new / dC := by
    rw [div_eq_mul_inv dL dC, div_eq_mul_inv dL_new dC]
    exact mul_lt_mul_of_pos_right hdL_lt (inv_pos hdC)
  have h_imp_eq : dL_new / dC = dR / dG := by
    apply (m43_div_eq_div_iff hdC_ne hdG_ne).mpr
    calc dL_new * dG
      _ = dR * dC := h_heav_new.symm
      _ = dC * dR := mul_comm dR dC
  have h_sq_old : sq Z0_old = dL / dC := by
    rw [hZ_old_sq, mul_div_cancel_right (sq Z0_old) hdC_ne]
  have h_sq_new : sq Z0_new = dL_new / dC := by
    show sq Z0_new = (dL + pupinLoadingInductance dR dG dL dC) / dC
    rw [hZ_new_sq, mul_div_cancel_right (sq Z0_new) hdC_ne]
  have h_sq_lt : sq Z0_old < sq Z0_new := by
    rw [h_sq_old, h_sq_new]
    exact h_imp_lt
  have hZ_lt : Z0_old < Z0_new :=
    m43_pos_lt_of_sq_lt hZ_old_pos hZ_new_pos h_sq_lt
  have h_series_dom : (dG * Z0_old) / 2 < dR / (2 * Z0_old) := by
    have h_znew_rg : sq Z0_new = dR / dG := h_sq_new.trans h_imp_eq
    have h_old_lt_rg : sq Z0_old < dR / dG := by
      rw [← h_znew_rg]
      exact h_sq_lt
    have h_g_sq : dG * sq Z0_old < dR := by
      calc dG * sq Z0_old
        _ < dG * (dR / dG) := mul_lt_mul_of_pos_left h_old_lt_rg hdG
        _ = dR := mul_div_cancel_left dR hdG_ne
    have h_inv_2z : (0 : F) < inv (2 * Z0_old) :=
      inv_pos (OrderedField.mul_pos two_pos hZ_old_pos)
    calc (dG * Z0_old) / 2
      _ = (dG * sq Z0_old) * inv (2 * Z0_old) := by
          unfold sq
          rw [← div_eq_mul_inv]
          apply (m43_div_eq_div_iff two_ne_zero (ne_of_gt (OrderedField.mul_pos two_pos hZ_old_pos))).mpr
          calc (dG * Z0_old) * (2 * Z0_old)
            _ = (dG * 2) * (Z0_old * Z0_old) := mul_mul_mul_comm dG Z0_old 2 Z0_old
            _ = (2 * dG) * (Z0_old * Z0_old) := by rw [mul_comm dG 2]
            _ = 2 * (dG * (Z0_old * Z0_old)) := mul_assoc 2 dG _
      _ < dR * inv (2 * Z0_old) := mul_lt_mul_of_pos_right h_g_sq h_inv_2z
      _ = dR / (2 * Z0_old) := (div_eq_mul_inv dR (2 * Z0_old)).symm
  have h_min :=
    emergent_heaviside_minimizes_spatial_wave_attenuation
      (dR := dR) (dG := dG) hdR hdG hZ_old_pos
  have h_znew_rg : sq Z0_new = dR / dG := h_sq_new.trans h_imp_eq
  have h_new_min :=
    emergent_heaviside_minimizes_spatial_wave_attenuation
      (dR := dR) (dG := dG) hdR hdG hZ_new_pos
  have h_atten_sq_new : sq (spatialWaveAtten dR dG Z0_new) = dR * dG :=
    h_new_min.2.2.2.1.mpr h_znew_rg
  have hZ_ne : Z0_old ≠ Z0_new := fun heq => OrderedField.lt_irrefl Z0_old (heq ▸ hZ_lt)
  have h_atten_lt : spatialWaveAtten dR dG Z0_new < spatialWaveAtten dR dG Z0_old :=
    (h_min.2.2.2.2.2 Z0_new hZ_new_pos h_znew_rg).2.2 hZ_ne
  exact ⟨hL_pos, h_heav_new, h_rate_new, h_imp_lt, h_imp_eq,
         hZ_lt, h_series_dom, h_atten_sq_new, h_atten_lt⟩

/-- **Theorem 43.10 (`emergent_pupin_monotone_loading_regime_dichotomy`)**:
    **Rational (`√`-Free) Monotone Pupin Loading Dichotomy Across Under-Loaded & Over-Loaded Regimes**:
    For ANY two positive surge impedances `0 < Z1 < Z2` and losses `0 < dR`, `0 < dG` over an
    arbitrary `OrderedField F` (without assuming `dR / dG` has a square root in `F`!):
    1. **Exact Bilinear Attenuation-Difference Factorization**:
       `spatialWaveAtten dR dG Z1 - spatialWaveAtten dR dG Z2 = ((Z2 - Z1) * (dR - dG * (Z1 * Z2))) / (2 * (Z1 * Z2))`,
    2. **Under-Loaded / Critical Pupin Improvement (`sq Z2 ≤ dR / dG`)**:
       Every inductive loading increment `Z1 < Z2` up to and including Heaviside's balance strictly
       decreases spatial attenuation: `spatialWaveAtten dR dG Z2 < spatialWaveAtten dR dG Z1`,
    3. **Over-Loaded Dielectric-Leakage Penalty (`dR / dG ≤ sq Z1`)**:
       Every inductive increment `Z1 < Z2` past Heaviside's balance strictly increases spatial
       attenuation: `spatialWaveAtten dR dG Z1 < spatialWaveAtten dR dG Z2`. -/
theorem emergent_pupin_monotone_loading_regime_dichotomy
    {dR dG Z1 Z2 : F}
    (_hdR : (0 : F) < dR)
    (hdG : (0 : F) < dG)
    (hZ1 : (0 : F) < Z1)
    (hZ2 : (0 : F) < Z2) :
    spatialWaveAtten dR dG Z1 - spatialWaveAtten dR dG Z2 =
      ((Z2 - Z1) * (dR - dG * (Z1 * Z2))) / (2 * (Z1 * Z2)) ∧
    (Z1 < Z2 → sq Z2 ≤ dR / dG →
      spatialWaveAtten dR dG Z2 < spatialWaveAtten dR dG Z1) ∧
    (Z1 < Z2 → dR / dG ≤ sq Z1 →
      spatialWaveAtten dR dG Z1 < spatialWaveAtten dR dG Z2) := by
  have hdG_ne : dG ≠ 0 := ne_of_gt hdG
  have hZ12_pos : (0 : F) < Z1 * Z2 := OrderedField.mul_pos hZ1 hZ2
  have h2Z12_pos : (0 : F) < 2 * (Z1 * Z2) := OrderedField.mul_pos two_pos hZ12_pos
  have h2Z12_ne : 2 * (Z1 * Z2) ≠ 0 := ne_of_gt h2Z12_pos
  have h2Z1_ne : 2 * Z1 ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hZ1)
  have h2Z2_ne : 2 * Z2 ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hZ2)
  have h_diff_id :
      spatialWaveAtten dR dG Z1 - spatialWaveAtten dR dG Z2 =
        ((Z2 - Z1) * (dR - dG * (Z1 * Z2))) / (2 * (Z1 * Z2)) := by
    apply (eq_div_iff_mul_eq h2Z12_ne).mpr
    unfold spatialWaveAtten
    have ht1 : (2 * (Z1 * Z2)) * (dR / (2 * Z1)) = dR * Z2 := by
      calc (2 * (Z1 * Z2)) * (dR / (2 * Z1))
        _ = (Z2 * (2 * Z1)) * (dR / (2 * Z1)) := by
            rw [← mul_assoc 2 Z1 Z2, mul_comm (2 * Z1) Z2]
        _ = Z2 * ((2 * Z1) * (dR / (2 * Z1))) := mul_assoc Z2 (2 * Z1) _
        _ = Z2 * dR := by rw [mul_div_cancel_left dR h2Z1_ne]
        _ = dR * Z2 := mul_comm Z2 dR
    have ht2 : (2 * (Z1 * Z2)) * ((dG * Z1) / 2) = (dG * (Z1 * Z2)) * Z1 := by
      calc (2 * (Z1 * Z2)) * ((dG * Z1) / 2)
        _ = ((Z1 * Z2) * 2) * ((dG * Z1) / 2) := by rw [mul_comm 2 (Z1 * Z2)]
        _ = (Z1 * Z2) * (2 * ((dG * Z1) / 2)) := mul_assoc (Z1 * Z2) 2 _
        _ = (Z1 * Z2) * (dG * Z1) := by rw [mul_div_cancel_left (dG * Z1) two_ne_zero]
        _ = (dG * (Z1 * Z2)) * Z1 := by
            rw [← mul_assoc (Z1 * Z2) dG Z1, mul_comm (Z1 * Z2) dG]
    have ht3 : (2 * (Z1 * Z2)) * (dR / (2 * Z2)) = dR * Z1 := by
      calc (2 * (Z1 * Z2)) * (dR / (2 * Z2))
        _ = (Z1 * (2 * Z2)) * (dR / (2 * Z2)) := by
            rw [mul_comm Z1 Z2, ← mul_assoc 2 Z2 Z1, mul_comm (2 * Z2) Z1]
        _ = Z1 * ((2 * Z2) * (dR / (2 * Z2))) := mul_assoc Z1 (2 * Z2) _
        _ = Z1 * dR := by rw [mul_div_cancel_left dR h2Z2_ne]
        _ = dR * Z1 := mul_comm Z1 dR
    have ht4 : (2 * (Z1 * Z2)) * ((dG * Z2) / 2) = (dG * (Z1 * Z2)) * Z2 := by
      calc (2 * (Z1 * Z2)) * ((dG * Z2) / 2)
        _ = ((Z1 * Z2) * 2) * ((dG * Z2) / 2) := by rw [mul_comm 2 (Z1 * Z2)]
        _ = (Z1 * Z2) * (2 * ((dG * Z2) / 2)) := mul_assoc (Z1 * Z2) 2 _
        _ = (Z1 * Z2) * (dG * Z2) := by rw [mul_div_cancel_left (dG * Z2) two_ne_zero]
        _ = (dG * (Z1 * Z2)) * Z2 := by
            rw [← mul_assoc (Z1 * Z2) dG Z2, mul_comm (Z1 * Z2) dG]
    let M := dG * (Z1 * Z2)
    calc (2 * (Z1 * Z2)) * ((dR / (2 * Z1) + (dG * Z1) / 2) - (dR / (2 * Z2) + (dG * Z2) / 2))
      _ = (dR * Z2 + M * Z1) - (dR * Z1 + M * Z2) := by
          rw [mul_sub, mul_add, mul_add, ht1, ht2, ht3, ht4]
      _ = (dR * Z2 - dR * Z1) + (M * Z1 - M * Z2) :=
          (sub_add_sub_comm (dR * Z2) (dR * Z1) (M * Z1) (M * Z2)).symm
      _ = (dR * Z2 - dR * Z1) - (M * Z2 - M * Z1) := by
          rw [← neg_sub (M * Z2) (M * Z1), ← sub_eq_add_neg]
      _ = dR * (Z2 - Z1) - M * (Z2 - Z1) := by
          rw [← mul_sub dR Z2 Z1, ← mul_sub M Z2 Z1]
      _ = (Z2 - Z1) * (dR - M) := by
          rw [← sub_mul dR M (Z2 - Z1), mul_comm (dR - M) (Z2 - Z1)]
  have h_under :
      Z1 < Z2 → sq Z2 ≤ dR / dG →
        spatialWaveAtten dR dG Z2 < spatialWaveAtten dR dG Z1 := by
    intro hlt h_z2_le
    apply lt_of_sub_pos
    rw [h_diff_id]
    have h_prod_lt : Z1 * Z2 < dR / dG :=
      m43_lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hZ2) h_z2_le
    have h_g_lt : dG * (Z1 * Z2) < dR := by
      calc dG * (Z1 * Z2)
        _ < dG * (dR / dG) := mul_lt_mul_of_pos_left h_prod_lt hdG
        _ = dR := mul_div_cancel_left dR hdG_ne
    exact div_pos
      (OrderedField.mul_pos (sub_pos_of_lt hlt) (sub_pos_of_lt h_g_lt))
      h2Z12_pos
  have h_over :
      Z1 < Z2 → dR / dG ≤ sq Z1 →
        spatialWaveAtten dR dG Z1 < spatialWaveAtten dR dG Z2 := by
    intro hlt h_z1_ge
    apply lt_of_sub_pos
    have h_rev :
        spatialWaveAtten dR dG Z2 - spatialWaveAtten dR dG Z1 =
          ((Z2 - Z1) * (dG * (Z1 * Z2) - dR)) / (2 * (Z1 * Z2)) := by
      calc spatialWaveAtten dR dG Z2 - spatialWaveAtten dR dG Z1
        _ = -(spatialWaveAtten dR dG Z1 - spatialWaveAtten dR dG Z2) := (neg_sub _ _).symm
        _ = -(((Z2 - Z1) * (dR - dG * (Z1 * Z2))) / (2 * (Z1 * Z2))) := by rw [h_diff_id]
        _ = ((Z2 - Z1) * (-(dR - dG * (Z1 * Z2)))) / (2 * (Z1 * Z2)) := by
            rw [div_eq_mul_inv, ← neg_mul, ← mul_neg (Z2 - Z1) _, ← div_eq_mul_inv]
        _ = ((Z2 - Z1) * (dG * (Z1 * Z2) - dR)) / (2 * (Z1 * Z2)) := by rw [neg_sub]
    rw [h_rev]
    have h_prod_gt : dR / dG < Z1 * Z2 :=
      m43_lt_of_le_of_lt h_z1_ge (mul_lt_mul_of_pos_left hlt hZ1)
    have h_g_gt : dR < dG * (Z1 * Z2) := by
      calc dR
        _ = dG * (dR / dG) := (mul_div_cancel_left dR hdG_ne).symm
        _ < dG * (Z1 * Z2) := mul_lt_mul_of_pos_left h_prod_gt hdG
    exact div_pos
      (OrderedField.mul_pos (sub_pos_of_lt hlt) (sub_pos_of_lt h_g_gt))
      h2Z12_pos
  exact ⟨h_diff_id, h_under, h_over⟩

end HeavisideDistortionlessWaveguideModule


end AxiomaticCircuits
