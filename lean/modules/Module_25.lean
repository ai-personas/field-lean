/-! ## Module 25: Electromechanical Lorentz-Faraday Gyrators & Maxwell-Stress Variable-Gap MEMS Actuators (Zero Lagrangian Postulates) -/

section ElectromechanicalTransducerModule

variable {F : Type u} [OrderedField F]

/-- Elementary ring helper: `a * (1 + 1) = a + a`. -/
theorem em_mul_two (a : F) : a * (1 + 1) = a + a := by
  rw [mul_add, mul_one]

/-- Elementary ring helper: `(1 + 1) * a = a + a`. -/
theorem em_two_mul (a : F) : (1 + 1) * a = a + a := by
  rw [add_mul, one_mul]

/-- Elementary ring helper: `(a + b) - (a + c) = b - c`. -/
private theorem em_add_sub_add_left (a b c : F) : (a + b) - (a + c) = b - c := by
  apply add_right_cancel (c := a + c)
  rw [sub_add_cancel, add_comm a c, ← add_assoc (b - c) c a, sub_add_cancel, add_comm b a]

/-- Elementary ring helper: `(a + c) - (b + c) = a - b`. -/
private theorem em_add_sub_add_right (a b c : F) : (a + c) - (b + c) = a - b := by
  rw [add_comm a c, add_comm b c]
  exact em_add_sub_add_left c a b

/-- Elementary ring helper: `(a - b) - (a - c) = c - b`. -/
private theorem em_sub_sub_sub_cancel_left (a b c : F) : (a - b) - (a - c) = c - b := by
  apply add_right_cancel (c := a - c)
  rw [sub_add_cancel, add_comm (c - b) (a - c), sub_add_sub_cancel a c b]

/-- Elementary ring helper: `(a - b) * (a + b) = sq a - sq b`. -/
private theorem em_diff_sq (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- Elementary 2D discrete-Leibniz ring helper (denominator-cleared form):
    `(a₁ + a₀)(b₁ - b₀) + (a₁ - a₀)(b₁ + b₀) = (a₁ b₁ - a₀ b₀) + (a₁ b₁ - a₀ b₀)`. -/
theorem em_bilinear_double_diff (a0 a1 b0 b1 : F) :
    (a1 + a0) * (b1 - b0) + (a1 - a0) * (b1 + b0) =
      (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0) := by
  have p1 : (a1 + a0) * (b1 - b0) = (a1 * b1 - a1 * b0) + (a0 * b1 - a0 * b0) := by
    rw [add_mul, mul_sub, mul_sub]
  have p2 : (a1 - a0) * (b1 + b0) = (a1 * b0 - a0 * b0) + (a1 * b1 - a0 * b1) := by
    rw [mul_add, sub_mul, sub_mul, add_comm (a1 * b1 - a0 * b1) (a1 * b0 - a0 * b0)]
  rw [p1, p2, add_add_add_comm,
      sub_add_sub_cancel (a1 * b1) (a1 * b0) (a0 * b0),
      add_comm (a0 * b1 - a0 * b0) (a1 * b1 - a0 * b1),
      sub_add_sub_cancel (a1 * b1) (a0 * b1) (a0 * b0)]

/-- Midpoint quadratic storage difference in `(1 + 1)` denominator form:
    `(M * sq z1) / (1 + 1) - (M * sq z0) / (1 + 1) = (M * (z1 - z0)) * ((z0 + z1) / (1 + 1))`. -/
theorem em_midpoint_quadratic_diff (M z0 z1 : F) :
    (M * sq z1) / (1 + 1) - (M * sq z0) / (1 + 1) =
      (M * (z1 - z0)) * ((z0 + z1) / (1 + 1)) := by
  show (M * sq z1) / 2 - (M * sq z0) / 2 = (M * (z1 - z0)) * ((z0 + z1) / 2)
  rw [add_comm z0 z1]
  exact midpoint_quadratic_diff M z1 z0

/-- Shifted Hooke spring midpoint quadratic storage difference:
    `(k_sp * sq (x1 - x_eq)) / (1 + 1) - (k_sp * sq (x0 - x_eq)) / (1 + 1) =
     (k_sp * (x1 - x0)) * (((x0 + x1) / (1 + 1)) - x_eq)`. -/
theorem em_shifted_spring_quadratic_diff (k_sp x0 x1 x_eq : F) :
    (k_sp * sq (x1 - x_eq)) / (1 + 1) - (k_sp * sq (x0 - x_eq)) / (1 + 1) =
      (k_sp * (x1 - x0)) * (((x0 + x1) / (1 + 1)) - x_eq) := by
  rw [em_midpoint_quadratic_diff k_sp (x0 - x_eq) (x1 - x_eq)]
  have h_diff : (x1 - x_eq) - (x0 - x_eq) = x1 - x0 := by
    rw [sub_eq_add_neg (x1 - x_eq) (x0 - x_eq), neg_sub x0 x_eq]
    exact sub_add_sub_cancel x1 x_eq x0
  have h_mid : ((x0 - x_eq) + (x1 - x_eq)) / (1 + 1) = (x0 + x1) / (1 + 1) - x_eq := by
    apply eq_of_mul_right_cancel two_ne_zero
    show (((x0 - x_eq) + (x1 - x_eq)) / 2) * 2 = ((x0 + x1) / 2 - x_eq) * 2
    rw [div_mul_cancel _ two_ne_zero, sub_mul, div_mul_cancel _ two_ne_zero]
    show (x0 - x_eq) + (x1 - x_eq) = (x0 + x1) - x_eq * (1 + 1)
    rw [em_mul_two x_eq]
    exact sub_add_sub_comm x0 x_eq x1 x_eq
  rw [h_diff, h_mid]

/-! ### Part A — Lorentz–Faraday Moving-Coil Gyrator Transducer -/

/-- Stored electro-mechanical energy of a moving-coil Lorentz-Faraday transducer:
    coil magnetic energy `(L_e i²)/2` + moving-mass kinetic energy `(m_mech u²)/2` +
    Hooke suspension potential energy `(k_sp (x - x_eq)²)/2`. -/
def lorentzStoredEnergy (L_e m_mech k_sp x_eq i u x : F) : F :=
  (L_e * sq i) / (1 + 1) + (m_mech * sq u) / (1 + 1) + (k_sp * sq (x - x_eq)) / (1 + 1)

/-- **Theorem 25.1 (`lorentz_transducer_step_conservation`)**:
    From ONLY the raw Faraday + motional back-EMF midpoint induction law
      `L_e * (i1 - i0) = dt * (v_bar - R_e * i_bar - K_BL * u_bar)`,
    kinematic midpoint relation `x1 - x0 = dt * u_bar`, and Newton–Hooke–Navier midpoint law
      `m_mech * (u1 - u0) = dt * (K_BL * i_bar - k_sp * (x_bar - x_eq) - b_visc * u_bar + F_ext)`
    (with `i_bar = (i0 + i1)/(1+1)`, `u_bar = (u0 + u1)/(1+1)`, `x_bar = (x0 + x1)/(1+1)`),
    the skew-symmetric Lorentz-Faraday gyrator coupling `± dt * K_BL * i_bar * u_bar` cancels
    identically without any postulated Lagrangian or Hamiltonian, yielding exact step conservation:
      `ΔE_stored + dt * (R_e * i_bar² + b_visc * u_bar²) = dt * (v_bar * i_bar + F_ext * u_bar)`. -/
theorem lorentz_transducer_step_conservation
    (L_e R_e K_BL m_mech k_sp b_visc x_eq dt v_bar F_ext
     i0 i1 u0 u1 x0 x1 i_bar u_bar x_bar : F)
    (h_i_bar : i_bar = (i0 + i1) / (1 + 1))
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_faraday : L_e * (i1 - i0) = dt * (v_bar - R_e * i_bar - K_BL * u_bar))
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (K_BL * i_bar - k_sp * (x_bar - x_eq) - b_visc * u_bar + F_ext)) :
    ((L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1) + (k_sp * sq (x1 - x_eq)) / (1 + 1)) -
    ((L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1) + (k_sp * sq (x0 - x_eq)) / (1 + 1)) +
      dt * (R_e * sq i_bar + b_visc * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar) := by
  let dEL := (L_e * sq i1) / (1 + 1) - (L_e * sq i0) / (1 + 1)
  let dEm := (m_mech * sq u1) / (1 + 1) - (m_mech * sq u0) / (1 + 1)
  let dEk := (k_sp * sq (x1 - x_eq)) / (1 + 1) - (k_sp * sq (x0 - x_eq)) / (1 + 1)
  let P_gyr := (K_BL * i_bar) * u_bar
  have h_gyr_comm : (K_BL * u_bar) * i_bar = P_gyr := by
    unfold P_gyr
    rw [mul_assoc K_BL u_bar i_bar, mul_comm u_bar i_bar, ← mul_assoc K_BL i_bar u_bar]
  have h_elec : dEL + dt * (R_e * sq i_bar) = dt * (v_bar * i_bar - P_gyr) := by
    have h1 : dEL = dt * ((v_bar * i_bar - P_gyr) - R_e * sq i_bar) := by
      unfold dEL
      rw [em_midpoint_quadratic_diff L_e i0 i1, ← h_i_bar, h_faraday,
          mul_assoc dt ((v_bar - R_e * i_bar) - K_BL * u_bar) i_bar,
          sub_mul, sub_mul, mul_assoc R_e i_bar i_bar, h_gyr_comm]
      unfold sq
      have h_swap :
          (v_bar * i_bar - R_e * (i_bar * i_bar)) - P_gyr =
          (v_bar * i_bar - P_gyr) - R_e * (i_bar * i_bar) := by
        rw [sub_eq_add_neg (v_bar * i_bar - R_e * (i_bar * i_bar)) P_gyr,
            sub_eq_add_neg (v_bar * i_bar) (R_e * (i_bar * i_bar)),
            cetm_add_right_comm (v_bar * i_bar) (-(R_e * (i_bar * i_bar))) (-P_gyr),
            ← sub_eq_add_neg (v_bar * i_bar) P_gyr,
            ← sub_eq_add_neg (v_bar * i_bar - P_gyr) (R_e * (i_bar * i_bar))]
      rw [h_swap]
    rw [h1, mul_sub, sub_add_cancel]
  have h_spring : dEk = dt * ((k_sp * (x_bar - x_eq)) * u_bar) := by
    unfold dEk
    rw [em_shifted_spring_quadratic_diff k_sp x0 x1 x_eq, ← h_x_bar, h_kin]
    calc (k_sp * (dt * u_bar)) * (x_bar - x_eq)
      _ = ((k_sp * dt) * u_bar) * (x_bar - x_eq) := by rw [mul_assoc k_sp dt u_bar]
      _ = ((dt * k_sp) * u_bar) * (x_bar - x_eq) := by rw [mul_comm k_sp dt]
      _ = dt * ((k_sp * u_bar) * (x_bar - x_eq)) := by
          rw [mul_assoc dt k_sp u_bar, mul_assoc dt (k_sp * u_bar) (x_bar - x_eq)]
      _ = dt * ((k_sp * (x_bar - x_eq)) * u_bar) := by
          rw [mul_assoc k_sp u_bar (x_bar - x_eq), mul_comm u_bar (x_bar - x_eq),
              ← mul_assoc k_sp (x_bar - x_eq) u_bar]
  have h_mech : (dEm + dEk) + dt * (b_visc * sq u_bar) = dt * (P_gyr + F_ext * u_bar) := by
    let P_sp := (k_sp * (x_bar - x_eq)) * u_bar
    have h_m1 : dEm = dt * (((P_gyr - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) := by
      unfold dEm
      rw [em_midpoint_quadratic_diff m_mech u0 u1, ← h_u_bar, h_newton,
          mul_assoc dt (((K_BL * i_bar - k_sp * (x_bar - x_eq)) - b_visc * u_bar) + F_ext) u_bar,
          add_mul, sub_mul, sub_mul, mul_assoc b_visc u_bar u_bar]
      rfl
    have h_sum_mk : dEm + dEk = dt * ((P_gyr + F_ext * u_bar) - b_visc * sq u_bar) := by
      have h_sp_eq : dEk = dt * P_sp := h_spring
      rw [h_m1, h_sp_eq, ← mul_add]
      have h_in :
          (((P_gyr - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) + P_sp =
          (P_gyr + F_ext * u_bar) - b_visc * sq u_bar := by
        calc (((P_gyr - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) + P_sp
          _ = (((P_gyr - P_sp) - b_visc * sq u_bar) + P_sp) + F_ext * u_bar :=
              cetm_add_right_comm _ (F_ext * u_bar) P_sp
          _ = (((P_gyr - P_sp) + P_sp) - b_visc * sq u_bar) + F_ext * u_bar := by
              rw [sub_eq_add_neg (P_gyr - P_sp) (b_visc * sq u_bar),
                  cetm_add_right_comm (P_gyr - P_sp) (-(b_visc * sq u_bar)) P_sp,
                  ← sub_eq_add_neg ((P_gyr - P_sp) + P_sp) (b_visc * sq u_bar)]
          _ = (P_gyr - b_visc * sq u_bar) + F_ext * u_bar := by rw [sub_add_cancel P_gyr P_sp]
          _ = (P_gyr + F_ext * u_bar) - b_visc * sq u_bar := by
              rw [sub_eq_add_neg P_gyr (b_visc * sq u_bar),
                  cetm_add_right_comm P_gyr (-(b_visc * sq u_bar)) (F_ext * u_bar),
                  ← sub_eq_add_neg (P_gyr + F_ext * u_bar) (b_visc * sq u_bar)]
      rw [h_in]
    rw [h_sum_mk, mul_sub, sub_add_cancel]
  have h_split :
      ((L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1) + (k_sp * sq (x1 - x_eq)) / (1 + 1)) -
      ((L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1) + (k_sp * sq (x0 - x_eq)) / (1 + 1)) =
      dEL + (dEm + dEk) := by
    unfold dEL dEm dEk
    rw [← sub_add_sub_comm
          ((L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1))
          ((L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1))
          ((k_sp * sq (x1 - x_eq)) / (1 + 1))
          ((k_sp * sq (x0 - x_eq)) / (1 + 1)),
        ← sub_add_sub_comm ((L_e * sq i1) / (1 + 1)) ((L_e * sq i0) / (1 + 1))
          ((m_mech * sq u1) / (1 + 1)) ((m_mech * sq u0) / (1 + 1)),
        add_assoc]
  rw [h_split, mul_add dt (R_e * sq i_bar) (b_visc * sq u_bar),
      add_add_add_comm dEL (dEm + dEk) (dt * (R_e * sq i_bar)) (dt * (b_visc * sq u_bar)),
      h_elec, h_mech, ← mul_add,
      sub_eq_add_neg (v_bar * i_bar) P_gyr,
      add_assoc (v_bar * i_bar) (-P_gyr) (P_gyr + F_ext * u_bar),
      ← add_assoc (-P_gyr) P_gyr (F_ext * u_bar),
      neg_add_cancel P_gyr, zero_add]

/-- **Theorem 25.2 (`lorentz_transducer_passive_decay`)**:
    Under unforced / short-circuit & zero-external-load terminals (`v_bar = 0`, `F_ext = 0`)
    with passive parameters (`0 ≤ dt`, `0 ≤ R_e`, `0 ≤ b_visc`), total stored electro-mechanical
    energy of the Lorentz-Faraday moving-coil transducer at step 1 never exceeds step 0! -/
theorem lorentz_transducer_passive_decay
    (L_e R_e K_BL m_mech k_sp b_visc x_eq dt v_bar F_ext
     i0 i1 u0 u1 x0 x1 i_bar u_bar x_bar : F)
    (h_i_bar : i_bar = (i0 + i1) / (1 + 1))
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_faraday : L_e * (i1 - i0) = dt * (v_bar - R_e * i_bar - K_BL * u_bar))
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (K_BL * i_bar - k_sp * (x_bar - x_eq) - b_visc * u_bar + F_ext))
    (hv0 : v_bar = 0)
    (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt)
    (hRe : (0 : F) ≤ R_e)
    (hb : (0 : F) ≤ b_visc) :
    ((L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1) + (k_sp * sq (x1 - x_eq)) / (1 + 1)) ≤
    ((L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1) + (k_sp * sq (x0 - x_eq)) / (1 + 1)) := by
  let E1 := (L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1) + (k_sp * sq (x1 - x_eq)) / (1 + 1)
  let E0 := (L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1) + (k_sp * sq (x0 - x_eq)) / (1 + 1)
  let Q_diss := dt * (R_e * sq i_bar + b_visc * sq u_bar)
  have h_cons : (E1 - E0) + Q_diss = dt * (v_bar * i_bar + F_ext * u_bar) :=
    lorentz_transducer_step_conservation L_e R_e K_BL m_mech k_sp b_visc x_eq dt v_bar F_ext
      i0 i1 u0 u1 x0 x1 i_bar u_bar x_bar h_i_bar h_u_bar h_x_bar h_faraday h_kin h_newton
  have h_rhs0 : dt * (v_bar * i_bar + F_ext * u_bar) = 0 := by
    rw [hv0, hF0, zero_mul, zero_mul, add_zero, mul_zero]
  have h_zero : (E1 - E0) + Q_diss = 0 := h_cons.trans h_rhs0
  have h_diss_eq : Q_diss = E0 - E1 := by
    rw [eq_neg_of_add_eq_zero h_zero, neg_sub E1 E0]
  have h_diss_nn : (0 : F) ≤ Q_diss :=
    mul_nonneg hdt (add_nonneg (mul_nonneg hRe (sq_nonneg i_bar)) (mul_nonneg hb (sq_nonneg u_bar)))
  rw [h_diss_eq] at h_diss_nn
  exact hyst_sub_nonneg_iff.mp h_diss_nn

/-! ### Part B — Maxwell-Stress Electrostatic Variable-Gap MEMS Actuator -/

/-- Electrostatic parallel-plate gap field energy derived from uniform-gap Gauss field `E = q / (ε A)`
    integrated over gap volume `A · (g₀ - x)`:
    `U_MEMS(q, x) = ((g₀ - x) · q²) / (2 ε A)`. -/
def uMems (epsA g0 q x : F) : F :=
  ((g0 - x) * sq q) / ((1 + 1) * epsA)

/-- Discrete midpoint Gauss gap voltage across a variable-gap parallel-plate MEMS capacitor:
    `v̄_MEMS = ((g₀ - x̄) · q̄) / (ε A)`. -/
def vBarMems (epsA g0 q0 q1 x0 x1 : F) : F :=
  ((g0 - (x0 + x1) / (1 + 1)) * ((q0 + q1) / (1 + 1))) / epsA

/-- Discrete Maxwell-stress electrostatic plate attraction force `(1/2) ε A E² = q² / (2 ε A)`
    evaluated via quadratic charge average `(q₀² + q₁²) / (4 ε A)`:
    `F_Maxwell = (q₀² + q₁²) / (4 ε A)`. -/
def fMaxwellMems (epsA q0 q1 : F) : F :=
  (sq q0 + sq q1) / (((1 + 1) + (1 + 1)) * epsA)

/-- Prefixed field numeral constants for exact algebraic MEMS pull-in theorems:
    `3_F`, `4_F`, `8_F`, and `27_F = 3_F³`. -/
def memsThreeF : F := ((1 : F) + 1) + 1
def memsFourF : F := ((1 : F) + 1) + (1 + 1)
def memsEightF : F := (memsFourF : F) + memsFourF
def memsTwentySevenF : F := (memsThreeF : F) * (memsThreeF * memsThreeF)

/-- **Theorem 25.3 (`mems_maxwell_force_nonneg_and_pos`)**:
    For any `0 < epsA`, the discrete Maxwell-stress electrostatic force `fMaxwellMems epsA q0 q1`
    is unconditionally nonnegative (purely attractive toward closing the gap regardless of charge
    polarity `±q`!), and strictly positive whenever `q1 ≠ 0`! -/
theorem mems_maxwell_force_nonneg_and_pos {epsA : F} (q0 q1 : F) (hepsA : (0 : F) < epsA) :
    (0 : F) ≤ fMaxwellMems epsA q0 q1 ∧
    (q1 ≠ 0 → (0 : F) < fMaxwellMems epsA q0 q1) := by
  unfold fMaxwellMems
  have h_denom_pos : (0 : F) < ((1 + 1) + (1 + 1)) * epsA :=
    OrderedField.mul_pos four_pos hepsA
  constructor
  · exact cetm_div_nonneg (add_nonneg (sq_nonneg q0) (sq_nonneg q1)) h_denom_pos
  · intro hq1
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg q0) (sq_pos_of_ne_zero hq1)) h_denom_pos

/-- **Theorem 25.4 (`mems_electrostatic_bilinear_work_decomp`)**:
    From ONLY discrete charge continuity `q1 - q0 = dt * i_bar` and plate kinematics
    `x1 - x0 = dt * u_bar` (`0 < epsA`), the electrostatic gap energy increment satisfies
    the exact 2D polynomial discrete-gradient identity:
      `uMems epsA g0 q1 x1 - uMems epsA g0 q0 x0 =`
      `  dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar) - dt * (fMaxwellMems epsA q0 q1 * u_bar)`. -/
theorem mems_electrostatic_bilinear_work_decomp
    {epsA : F} (g0 dt q0 q1 x0 x1 i_bar u_bar : F)
    (hepsA : (0 : F) < epsA)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar) :
    uMems epsA g0 q1 x1 - uMems epsA g0 q0 x0 =
      dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar) - dt * (fMaxwellMems epsA q0 q1 * u_bar) := by
  let a0 := g0 - x0
  let a1 := g0 - x1
  let b0 := sq q0
  let b1 := sq q1
  let D := ((1 + 1) + (1 + 1)) * epsA
  have h2_ne : ((1 : F) + 1) ≠ 0 := two_ne_zero
  have heps_ne : epsA ≠ 0 := ne_of_gt hepsA
  have h2eps_ne : (1 + 1) * epsA ≠ 0 := mul_ne_zero h2_ne heps_ne
  have hD_ne : D ≠ 0 := ne_of_gt (OrderedField.mul_pos four_pos hepsA)
  have hD_split_2 : D = ((1 + 1) * epsA) * (1 + 1) := by
    unfold D
    calc ((1 + 1) + (1 + 1)) * epsA
      _ = (1 + 1) * epsA + (1 + 1) * epsA := add_mul (1 + 1) (1 + 1) epsA
      _ = ((1 + 1) * epsA) * (1 + 1) := (em_mul_two ((1 + 1) * epsA)).symm
  have hD_split_4 : D = epsA * ((1 + 1) * (1 + 1)) := by
    unfold D
    rw [mul_comm ((1 + 1) + (1 + 1)) epsA, em_mul_two (1 + 1)]
  apply eq_of_mul_right_cancel hD_ne
  have h_lhs :
      (uMems epsA g0 q1 x1 - uMems epsA g0 q0 x0) * D =
        (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0) := by
    unfold uMems
    rw [sub_mul]
    have h_u1 : ((a1 * b1) / ((1 + 1) * epsA)) * D = (a1 * b1) * (1 + 1) := by
      rw [hD_split_2, ← mul_assoc, div_mul_cancel (a1 * b1) h2eps_ne]
    have h_u0 : ((a0 * b0) / ((1 + 1) * epsA)) * D = (a0 * b0) * (1 + 1) := by
      rw [hD_split_2, ← mul_assoc, div_mul_cancel (a0 * b0) h2eps_ne]
    change (((a1 * b1) / ((1 + 1) * epsA)) * D - ((a0 * b0) / ((1 + 1) * epsA)) * D) =
           (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0)
    rw [h_u1, h_u0, ← sub_mul (a1 * b1) (a0 * b0) (1 + 1), em_mul_two (a1 * b1 - a0 * b0)]
  have h_vbar_D :
      vBarMems epsA g0 q0 q1 x0 x1 * D = (a1 + a0) * (q0 + q1) := by
    unfold vBarMems
    rw [hD_split_4, ← mul_assoc, div_mul_cancel _ heps_ne,
        mul_mul_mul_comm (g0 - (x0 + x1) / (1 + 1)) ((q0 + q1) / (1 + 1)) (1 + 1) (1 + 1)]
    have h_q2 : ((q0 + q1) / (1 + 1)) * (1 + 1) = q0 + q1 :=
      div_mul_cancel (q0 + q1) h2_ne
    have h_x2 : (g0 - (x0 + x1) / (1 + 1)) * (1 + 1) = a1 + a0 := by
      rw [sub_mul g0 ((x0 + x1) / (1 + 1)) (1 + 1),
          div_mul_cancel (x0 + x1) h2_ne, em_mul_two g0]
      unfold a1 a0
      rw [add_comm x0 x1]
      exact (sub_add_sub_comm g0 x1 g0 x0).symm
    rw [h_x2, h_q2]
  have h_elec_term :
      (dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar)) * D = (a1 + a0) * (b1 - b0) := by
    calc (dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar)) * D
      _ = (vBarMems epsA g0 q0 q1 x0 x1 * D) * (dt * i_bar) := by
          rw [mul_comm (vBarMems epsA g0 q0 q1 x0 x1) i_bar,
              ← mul_assoc dt i_bar (vBarMems epsA g0 q0 q1 x0 x1),
              mul_assoc (dt * i_bar) (vBarMems epsA g0 q0 q1 x0 x1) D,
              mul_comm (dt * i_bar) (vBarMems epsA g0 q0 q1 x0 x1 * D)]
      _ = ((a1 + a0) * (q0 + q1)) * (q1 - q0) := by rw [h_vbar_D, ← h_charge]
      _ = (a1 + a0) * ((q1 - q0) * (q1 + q0)) := by
          rw [mul_assoc (a1 + a0) (q0 + q1) (q1 - q0),
              mul_comm (q0 + q1) (q1 - q0), add_comm q0 q1]
      _ = (a1 + a0) * (b1 - b0) := by
          unfold b1 b0
          rw [em_diff_sq q1 q0]
  have h_fmax_D : fMaxwellMems epsA q0 q1 * D = b1 + b0 := by
    unfold fMaxwellMems
    change ((b0 + b1) / D) * D = b1 + b0
    rw [div_mul_cancel (b0 + b1) hD_ne, add_comm b0 b1]
  have h_mech_term :
      (dt * (fMaxwellMems epsA q0 q1 * u_bar)) * D = (a0 - a1) * (b1 + b0) := by
    have h_dx : x1 - x0 = a0 - a1 := by
      unfold a0 a1
      exact (em_sub_sub_sub_cancel_left g0 x0 x1).symm
    calc (dt * (fMaxwellMems epsA q0 q1 * u_bar)) * D
      _ = (dt * u_bar) * (fMaxwellMems epsA q0 q1 * D) := by
          rw [mul_comm (fMaxwellMems epsA q0 q1) u_bar,
              ← mul_assoc dt u_bar (fMaxwellMems epsA q0 q1),
              mul_assoc (dt * u_bar) (fMaxwellMems epsA q0 q1) D]
      _ = (a0 - a1) * (b1 + b0) := by rw [← h_kin, h_dx, h_fmax_D]
  have h_rhs :
      (dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar) - dt * (fMaxwellMems epsA q0 q1 * u_bar)) * D =
        (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0) := by
    rw [sub_mul, h_elec_term, h_mech_term,
        sub_eq_add_neg ((a1 + a0) * (b1 - b0)) ((a0 - a1) * (b1 + b0)),
        ← neg_mul (a0 - a1) (b1 + b0), neg_sub a0 a1]
    exact em_bilinear_double_diff a0 a1 b0 b1
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 25.5 (`mems_actuator_step_conservation`)**:
    Coupling the 2D electrostatic discrete-gradient law (`mems_electrostatic_bilinear_work_decomp`)
    with Newton–Hooke–Navier plate mechanics
      `m_mech * (u1 - u0) = dt * (fMaxwellMems epsA q0 q1 - k_sp * x_bar - b_visc * u_bar + F_ext)`
    cancels the internal Maxwell-stress electro-mechanical work `± dt * (fMaxwellMems * u_bar)`
    identically, yielding exact coupled step energy conservation:
      `ΔE_MEMS + dt * (b_visc * u_bar²) = dt * (vBarMems * i_bar + F_ext * u_bar)`. -/
theorem mems_actuator_step_conservation
    {epsA : F}
    (g0 m_mech k_sp b_visc dt F_ext q0 q1 x0 x1 u0 u1 i_bar u_bar x_bar : F)
    (hepsA : (0 : F) < epsA)
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (fMaxwellMems epsA q0 q1 - k_sp * x_bar - b_visc * u_bar + F_ext)) :
    (uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1) + (k_sp * sq x1) / (1 + 1)) -
    (uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1) + (k_sp * sq x0) / (1 + 1)) +
      dt * (b_visc * sq u_bar) =
    dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar + F_ext * u_bar) := by
  let dUe := uMems epsA g0 q1 x1 - uMems epsA g0 q0 x0
  let dEm := (m_mech * sq u1) / (1 + 1) - (m_mech * sq u0) / (1 + 1)
  let dEk := (k_sp * sq x1) / (1 + 1) - (k_sp * sq x0) / (1 + 1)
  let fMax := fMaxwellMems epsA q0 q1
  let vBar := vBarMems epsA g0 q0 q1 x0 x1
  have h_elec : dUe = dt * (vBar * i_bar) - dt * (fMax * u_bar) :=
    mems_electrostatic_bilinear_work_decomp g0 dt q0 q1 x0 x1 i_bar u_bar hepsA h_charge h_kin
  have h_spring : dEk = dt * ((k_sp * x_bar) * u_bar) := by
    unfold dEk
    rw [em_midpoint_quadratic_diff k_sp x0 x1, ← h_x_bar, h_kin]
    calc (k_sp * (dt * u_bar)) * x_bar
      _ = ((k_sp * dt) * u_bar) * x_bar := by rw [mul_assoc k_sp dt u_bar]
      _ = ((dt * k_sp) * u_bar) * x_bar := by rw [mul_comm k_sp dt]
      _ = dt * ((k_sp * u_bar) * x_bar) := by
          rw [mul_assoc dt k_sp u_bar, mul_assoc dt (k_sp * u_bar) x_bar]
      _ = dt * ((k_sp * x_bar) * u_bar) := by
          rw [mul_assoc k_sp u_bar x_bar, mul_comm u_bar x_bar, ← mul_assoc k_sp x_bar u_bar]
  have h_mech : (dEm + dEk) + dt * (b_visc * sq u_bar) = dt * (fMax * u_bar + F_ext * u_bar) := by
    let P_sp := (k_sp * x_bar) * u_bar
    have h_m1 : dEm = dt * (((fMax * u_bar - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) := by
      unfold dEm
      rw [em_midpoint_quadratic_diff m_mech u0 u1, ← h_u_bar, h_newton,
          mul_assoc dt (((fMaxwellMems epsA q0 q1 - k_sp * x_bar) - b_visc * u_bar) + F_ext) u_bar,
          add_mul, sub_mul, sub_mul, mul_assoc b_visc u_bar u_bar]
      rfl
    have h_sum_mk : dEm + dEk = dt * ((fMax * u_bar + F_ext * u_bar) - b_visc * sq u_bar) := by
      have h_sp_eq : dEk = dt * P_sp := h_spring
      rw [h_m1, h_sp_eq, ← mul_add]
      have h_in :
          (((fMax * u_bar - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) + P_sp =
          (fMax * u_bar + F_ext * u_bar) - b_visc * sq u_bar := by
        calc (((fMax * u_bar - P_sp) - b_visc * sq u_bar) + F_ext * u_bar) + P_sp
          _ = (((fMax * u_bar - P_sp) - b_visc * sq u_bar) + P_sp) + F_ext * u_bar :=
              cetm_add_right_comm _ (F_ext * u_bar) P_sp
          _ = (((fMax * u_bar - P_sp) + P_sp) - b_visc * sq u_bar) + F_ext * u_bar := by
              rw [sub_eq_add_neg (fMax * u_bar - P_sp) (b_visc * sq u_bar),
                  cetm_add_right_comm (fMax * u_bar - P_sp) (-(b_visc * sq u_bar)) P_sp,
                  ← sub_eq_add_neg ((fMax * u_bar - P_sp) + P_sp) (b_visc * sq u_bar)]
          _ = (fMax * u_bar - b_visc * sq u_bar) + F_ext * u_bar := by
              rw [sub_add_cancel (fMax * u_bar) P_sp]
          _ = (fMax * u_bar + F_ext * u_bar) - b_visc * sq u_bar := by
              rw [sub_eq_add_neg (fMax * u_bar) (b_visc * sq u_bar),
                  cetm_add_right_comm (fMax * u_bar) (-(b_visc * sq u_bar)) (F_ext * u_bar),
                  ← sub_eq_add_neg (fMax * u_bar + F_ext * u_bar) (b_visc * sq u_bar)]
      rw [h_in]
    rw [h_sum_mk, mul_sub, sub_add_cancel]
  have h_split :
      (uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1) + (k_sp * sq x1) / (1 + 1)) -
      (uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1) + (k_sp * sq x0) / (1 + 1)) =
      dUe + (dEm + dEk) := by
    unfold dUe dEm dEk
    rw [← sub_add_sub_comm
          (uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1))
          (uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1))
          ((k_sp * sq x1) / (1 + 1))
          ((k_sp * sq x0) / (1 + 1)),
        ← sub_add_sub_comm (uMems epsA g0 q1 x1) (uMems epsA g0 q0 x0)
          ((m_mech * sq u1) / (1 + 1)) ((m_mech * sq u0) / (1 + 1)),
        add_assoc]
  rw [h_split, add_assoc dUe (dEm + dEk) (dt * (b_visc * sq u_bar)),
      h_elec, h_mech, mul_add dt (fMax * u_bar) (F_ext * u_bar),
      ← add_assoc (dt * (vBar * i_bar) - dt * (fMax * u_bar)) (dt * (fMax * u_bar)) (dt * (F_ext * u_bar)),
      sub_add_cancel (dt * (vBar * i_bar)) (dt * (fMax * u_bar)),
      ← mul_add]

/-- Unforced open-circuit (`i_bar = 0`, `F_ext = 0`) passive energy decay of the variable-gap MEMS actuator. -/
theorem mems_actuator_passive_decay
    {epsA : F}
    (g0 m_mech k_sp b_visc dt F_ext q0 q1 x0 x1 u0 u1 i_bar u_bar x_bar : F)
    (hepsA : (0 : F) < epsA)
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (fMaxwellMems epsA q0 q1 - k_sp * x_bar - b_visc * u_bar + F_ext))
    (hi0 : i_bar = 0)
    (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt)
    (hb : (0 : F) ≤ b_visc) :
    (uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1) + (k_sp * sq x1) / (1 + 1)) ≤
    (uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1) + (k_sp * sq x0) / (1 + 1)) := by
  let E1 := uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1) + (k_sp * sq x1) / (1 + 1)
  let E0 := uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1) + (k_sp * sq x0) / (1 + 1)
  let Q_diss := dt * (b_visc * sq u_bar)
  have h_cons : (E1 - E0) + Q_diss = dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar + F_ext * u_bar) :=
    mems_actuator_step_conservation g0 m_mech k_sp b_visc dt F_ext q0 q1 x0 x1 u0 u1 i_bar u_bar x_bar
      hepsA h_u_bar h_x_bar h_charge h_kin h_newton
  have h_rhs0 : dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar + F_ext * u_bar) = 0 := by
    rw [hi0, hF0, mul_zero, zero_mul, add_zero, mul_zero]
  have h_zero : (E1 - E0) + Q_diss = 0 := h_cons.trans h_rhs0
  have h_diss_eq : Q_diss = E0 - E1 := by
    rw [eq_neg_of_add_eq_zero h_zero, neg_sub E1 E0]
  have h_diss_nn : (0 : F) ≤ Q_diss :=
    mul_nonneg hdt (mul_nonneg hb (sq_nonneg u_bar))
  rw [h_diss_eq] at h_diss_nn
  exact hyst_sub_nonneg_iff.mp h_diss_nn

/-- Shifted cubic expansion helper over atomic variables `(g0 d : F)`:
    `((2 g₀ - d)² · (g₀ + d)) + (d² · (3 g₀ - d)) = 4 g₀³`. -/
theorem mems_cubic_shifted_expand (g0 d : F) :
    sq ((g0 + g0) - d) * (g0 + d) + sq d * (((g0 + g0) + g0) - d) =
      memsFourF * (g0 * sq g0) := by
  have h_four_mul : ∀ y : F, memsFourF * y = (y + y) + (y + y) := by
    intro y
    unfold memsFourF
    rw [add_mul, em_two_mul y]
  have h_pair1 :
      ((g0 + g0) - d) * (g0 + d) = ((sq g0 + sq g0) + g0 * d) - sq d := by
    have h1 : ((g0 + g0) - d) * g0 = (sq g0 + sq g0) - g0 * d := by
      unfold sq
      rw [sub_mul (g0 + g0) d g0, add_mul g0 g0 g0, mul_comm d g0]
    have h2 : ((g0 + g0) - d) * d = (g0 * d + g0 * d) - sq d := by
      unfold sq
      rw [sub_mul (g0 + g0) d d, add_mul g0 g0 d]
    calc ((g0 + g0) - d) * (g0 + d)
      _ = ((g0 + g0) - d) * g0 + ((g0 + g0) - d) * d := mul_add ((g0 + g0) - d) g0 d
      _ = ((sq g0 + sq g0) - g0 * d) + ((g0 * d + g0 * d) - sq d) := by rw [h1, h2]
      _ = (((sq g0 + sq g0) + (g0 * d + g0 * d)) - g0 * d) - sq d := by
          rw [sub_add_sub_comm (sq g0 + sq g0) (g0 * d) (g0 * d + g0 * d) (sq d),
              sub_eq_add_neg ((sq g0 + sq g0) + (g0 * d + g0 * d)) (g0 * d + sq d),
              neg_add (g0 * d) (sq d),
              ← add_assoc ((sq g0 + sq g0) + (g0 * d + g0 * d)) (-(g0 * d)) (-(sq d)),
              ← sub_eq_add_neg ((sq g0 + sq g0) + (g0 * d + g0 * d)) (g0 * d),
              ← sub_eq_add_neg (((sq g0 + sq g0) + (g0 * d + g0 * d)) - g0 * d) (sq d)]
      _ = ((sq g0 + sq g0) + g0 * d) - sq d := by
          rw [← add_assoc (sq g0 + sq g0) (g0 * d) (g0 * d), add_sub_cancel]
  have hAQ : (g0 + g0) * (sq g0 + sq g0) = memsFourF * (g0 * sq g0) := by
    rw [add_mul g0 g0 (sq g0 + sq g0), mul_add g0 (sq g0) (sq g0), h_four_mul (g0 * sq g0)]
  have hAgd : (g0 + g0) * (g0 * d) = d * (sq g0 + sq g0) := by
    unfold sq
    rw [← mul_assoc (g0 + g0) g0 d, add_mul g0 g0 g0, mul_comm (g0 * g0 + g0 * g0) d]
  have hdgd : d * (g0 * d) = g0 * sq d := by
    unfold sq
    rw [← mul_assoc d g0 d, mul_comm d g0, mul_assoc g0 d d]
  have h_cancel_5 :
      ∀ (F4 Y DA DG DD : F),
        ((F4 + Y) - DA) - ((Y + DG) - DD) = F4 - ((DA + DG) - DD) := by
    intro F4 Y DA DG DD
    apply add_right_cancel (c := (Y + DG) - DD)
    rw [sub_add_cancel]
    apply Eq.symm
    calc (F4 - ((DA + DG) - DD)) + ((Y + DG) - DD)
      _ = ((F4 - ((DA + DG) - DD)) + (Y + DG)) - DD := by
          rw [sub_eq_add_neg (Y + DG) DD,
              ← add_assoc (F4 - ((DA + DG) - DD)) (Y + DG) (-DD),
              ← sub_eq_add_neg ((F4 - ((DA + DG) - DD)) + (Y + DG)) DD]
      _ = (((F4 + DD) - (DA + DG)) + (DG + Y)) - DD := by
          have h_flip : F4 - ((DA + DG) - DD) = (F4 + DD) - (DA + DG) := by
            rw [sub_eq_add_neg F4 ((DA + DG) - DD),
                sub_eq_add_neg (DA + DG) DD,
                neg_add (DA + DG) (-DD), neg_neg DD,
                add_comm (-(DA + DG)) DD,
                ← add_assoc F4 DD (-(DA + DG)),
                ← sub_eq_add_neg (F4 + DD) (DA + DG)]
          rw [h_flip, add_comm Y DG]
      _ = (((F4 + DD) - DA) + Y) - DD := by
          have h_cancel_dg : ((F4 + DD) - (DA + DG)) + DG = (F4 + DD) - DA := by
            rw [sub_eq_add_neg (F4 + DD) (DA + DG), neg_add DA DG,
                add_assoc (F4 + DD) (-DA + -DG) DG,
                add_assoc (-DA) (-DG) DG, neg_add_cancel DG, add_zero,
                ← sub_eq_add_neg (F4 + DD) DA]
          rw [← add_assoc ((F4 + DD) - (DA + DG)) DG Y, h_cancel_dg]
      _ = (((F4 + Y) + DD) - DA) - DD := by
          rw [sub_eq_add_neg (F4 + DD) DA,
              cetm_add_right_comm (F4 + DD) (-DA) Y,
              cetm_add_right_comm F4 DD Y,
              ← sub_eq_add_neg ((F4 + Y) + DD) DA]
      _ = (F4 + Y) - DA := by
          rw [sub_eq_add_neg ((F4 + Y) + DD) DA,
              sub_eq_add_neg (((F4 + Y) + DD) + (-DA)) DD,
              cetm_add_right_comm ((F4 + Y) + DD) (-DA) (-DD),
              ← sub_eq_add_neg ((F4 + Y) + DD) DD,
              add_sub_cancel (F4 + Y) DD,
              ← sub_eq_add_neg (F4 + Y) DA]
  have h_cube :
      sq ((g0 + g0) - d) * (g0 + d) =
        memsFourF * (g0 * sq g0) - sq d * (((g0 + g0) + g0) - d) := by
    calc sq ((g0 + g0) - d) * (g0 + d)
      _ = ((g0 + g0) - d) * (((g0 + g0) - d) * (g0 + d)) := by
          unfold sq
          exact mul_assoc ((g0 + g0) - d) ((g0 + g0) - d) (g0 + d)
      _ = ((g0 + g0) - d) * (((sq g0 + sq g0) + g0 * d) - sq d) := by
          rw [h_pair1]
      _ = (((g0 + g0) * (sq g0 + sq g0) + (g0 + g0) * (g0 * d)) - (g0 + g0) * sq d) -
          ((d * (sq g0 + sq g0) + d * (g0 * d)) - d * sq d) := by
          rw [sub_mul (g0 + g0) d (((sq g0 + sq g0) + g0 * d) - sq d),
              mul_sub (g0 + g0) ((sq g0 + sq g0) + g0 * d) (sq d),
              mul_sub d ((sq g0 + sq g0) + g0 * d) (sq d),
              mul_add (g0 + g0) (sq g0 + sq g0) (g0 * d),
              mul_add d (sq g0 + sq g0) (g0 * d)]
      _ = ((memsFourF * (g0 * sq g0) + d * (sq g0 + sq g0)) - (g0 + g0) * sq d) -
          ((d * (sq g0 + sq g0) + g0 * sq d) - d * sq d) := by
          rw [hAQ, hAgd, hdgd]
      _ = memsFourF * (g0 * sq g0) - (((g0 + g0) * sq d + g0 * sq d) - d * sq d) :=
          h_cancel_5 _ _ _ _ _
      _ = memsFourF * (g0 * sq g0) - sq d * (((g0 + g0) + g0) - d) := by
          rw [← add_mul (g0 + g0) g0 (sq d),
              ← sub_mul ((g0 + g0) + g0) d (sq d),
              mul_comm (((g0 + g0) + g0) - d) (sq d)]
  rw [h_cube, sub_add_cancel]

/-- **Theorem 25.6a (`mems_pull_in_cubic_factor_identity`)**:
    Exact calculus-free cubic pull-in discriminant factorization over ANY `OrderedField F`:
      `4 g₀³ - 27 (g₀ - x)² x = (3 x - g₀)² (4 g₀ - 3 x)`!
    Proved purely by ring algebra around the `1/3`-gap shift `d = 3 x - g₀` (zero calculus!). -/
theorem mems_pull_in_cubic_factor_identity (g0 x : F) :
    memsFourF * (g0 * sq g0) - memsTwentySevenF * (sq (g0 - x) * x) =
      sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x) := by
  let u := memsThreeF * x
  let d := u - g0
  have h_three_mul : ∀ y : F, memsThreeF * y = (y + y) + y := by
    intro y
    unfold memsThreeF
    rw [add_mul, em_two_mul y, one_mul]
  have h_four_mul : ∀ y : F, memsFourF * y = (y + y) + (y + y) := by
    intro y
    unfold memsFourF
    rw [add_mul, em_two_mul y]
  have h_u_eq : g0 + d = u := by
    unfold d
    rw [add_comm g0 (u - g0)]
    exact sub_add_cancel u g0
  have h_3gx : memsThreeF * (g0 - x) = (g0 + g0) - d := by
    apply add_right_cancel (c := u)
    have hL : memsThreeF * (g0 - x) + u = (g0 + g0) + g0 := by
      unfold u
      rw [mul_sub, sub_add_cancel, h_three_mul g0]
    have hR : ((g0 + g0) - d) + u = (g0 + g0) + g0 := by
      rw [← h_u_eq, add_comm g0 d, ← add_assoc ((g0 + g0) - d) d g0, sub_add_cancel]
    exact hL.trans hR.symm
  have h_4g3x : memsFourF * g0 - u = ((g0 + g0) + g0) - d := by
    apply add_right_cancel (c := u)
    have hL : (memsFourF * g0 - u) + u = (g0 + g0) + (g0 + g0) := by
      rw [sub_add_cancel, h_four_mul g0]
    have hR : (((g0 + g0) + g0) - d) + u = (g0 + g0) + (g0 + g0) := by
      rw [← h_u_eq, add_comm g0 d, ← add_assoc (((g0 + g0) + g0) - d) d g0,
          sub_add_cancel, add_assoc (g0 + g0) g0 g0]
    exact hL.trans hR.symm
  have h_27_term : memsTwentySevenF * (sq (g0 - x) * x) = sq ((g0 + g0) - d) * (g0 + d) := by
    rw [h_u_eq, ← h_3gx]
    unfold memsTwentySevenF sq u
    calc (memsThreeF * (memsThreeF * memsThreeF)) * (((g0 - x) * (g0 - x)) * x)
      _ = ((memsThreeF * memsThreeF) * ((g0 - x) * (g0 - x))) * (memsThreeF * x) := by
          rw [mul_comm memsThreeF (memsThreeF * memsThreeF),
              mul_mul_mul_comm (memsThreeF * memsThreeF) memsThreeF ((g0 - x) * (g0 - x)) x]
      _ = ((memsThreeF * (g0 - x)) * (memsThreeF * (g0 - x))) * (memsThreeF * x) := by
          rw [mul_mul_mul_comm memsThreeF memsThreeF (g0 - x) (g0 - x)]
  change memsFourF * (g0 * sq g0) - memsTwentySevenF * (sq (g0 - x) * x) =
         sq d * (memsFourF * g0 - u)
  rw [h_27_term, h_4g3x, ← mems_cubic_shifted_expand g0 d,
      add_comm (sq ((g0 + g0) - d) * (g0 + d)) (sq d * (((g0 + g0) + g0) - d)),
      add_sub_cancel]

/-- Static MEMS equilibrium voltage-displacement relation: whenever `V = ((g0 - x) * q) / epsA`
    and `sq q / ((1 + 1) * epsA) = k_sp * x` (`0 < epsA`),
    `epsA * sq V = ((1 + 1) * k_sp) * (sq (g0 - x) * x)`. -/
theorem mems_static_equilibrium_voltage_law
    {epsA g0 k_sp x q V : F}
    (hepsA : (0 : F) < epsA)
    (hV : V = ((g0 - x) * q) / epsA)
    (h_eq : sq q / ((1 + 1) * epsA) = k_sp * x) :
    epsA * sq V = ((1 + 1) * k_sp) * (sq (g0 - x) * x) := by
  have heps_ne : epsA ≠ 0 := ne_of_gt hepsA
  have h2eps_ne : (1 + 1) * epsA ≠ 0 := mul_ne_zero two_ne_zero heps_ne
  have h_eV : epsA * V = (g0 - x) * q := by
    rw [hV]
    exact mul_div_cancel_left ((g0 - x) * q) heps_ne
  have h_q2 : sq q = ((1 + 1) * epsA) * (k_sp * x) := by
    calc sq q
      _ = (sq q / ((1 + 1) * epsA)) * ((1 + 1) * epsA) := (div_mul_cancel (sq q) h2eps_ne).symm
      _ = ((1 + 1) * epsA) * (k_sp * x) := by rw [h_eq, mul_comm (k_sp * x) ((1 + 1) * epsA)]
  apply eq_of_mul_right_cancel heps_ne
  have h_lhs : (epsA * sq V) * epsA = sq (g0 - x) * sq q := by
    unfold sq
    calc (epsA * (V * V)) * epsA
      _ = (epsA * V) * (epsA * V) := by
          rw [mul_comm (epsA * (V * V)) epsA, ← mul_assoc epsA epsA (V * V),
              mul_mul_mul_comm epsA epsA V V]
      _ = ((g0 - x) * q) * ((g0 - x) * q) := by rw [h_eV]
      _ = ((g0 - x) * (g0 - x)) * (q * q) := mul_mul_mul_comm (g0 - x) q (g0 - x) q
  have h_rhs : (((1 + 1) * k_sp) * (sq (g0 - x) * x)) * epsA = sq (g0 - x) * sq q := by
    rw [h_q2]
    calc (((1 + 1) * k_sp) * (sq (g0 - x) * x)) * epsA
      _ = (sq (g0 - x) * x) * (((1 + 1) * k_sp) * epsA) :=
          mul_comm ((1 + 1) * k_sp) (sq (g0 - x) * x) ▸ mul_assoc (sq (g0 - x) * x) ((1 + 1) * k_sp) epsA
      _ = sq (g0 - x) * (x * (((1 + 1) * k_sp) * epsA)) := mul_assoc (sq (g0 - x)) x (((1 + 1) * k_sp) * epsA)
      _ = sq (g0 - x) * (((1 + 1) * epsA) * (k_sp * x)) := by
          have h_perm : x * (((1 + 1) * k_sp) * epsA) = ((1 + 1) * epsA) * (k_sp * x) := by
            rw [mul_comm ((1 + 1) * k_sp) epsA, ← mul_assoc epsA (1 + 1) k_sp,
                mul_comm epsA (1 + 1), mul_comm x (((1 + 1) * epsA) * k_sp),
                mul_assoc ((1 + 1) * epsA) k_sp x]
          rw [h_perm]
  exact h_lhs.trans h_rhs.symm

/-- Strict positivity `0 < 4 g₀ - 3 x` everywhere on the physical non-contact domain `x ≤ g₀` (`0 < g₀`),
    since `4 g₀ - 3 x = g₀ + 3 (g₀ - x)`. -/
theorem mems_four_g0_sub_three_x_pos {g0 x : F} (hx_le : x ≤ g0) (hg0 : (0 : F) < g0) :
    (0 : F) < memsFourF * g0 - memsThreeF * x := by
  have h_decomp : memsFourF * g0 - memsThreeF * x = g0 + memsThreeF * (g0 - x) := by
    have h43 : memsFourF * g0 = g0 + memsThreeF * g0 := by
      unfold memsFourF memsThreeF
      calc ((1 + 1) + (1 + 1)) * g0
        _ = (g0 + g0) + (g0 + g0) := by rw [add_mul, em_two_mul g0]
        _ = g0 + ((g0 + g0) + g0) := by
            rw [add_comm (g0 + g0) (g0 + g0), add_assoc g0 g0 (g0 + g0), add_comm g0 (g0 + g0)]
        _ = g0 + (((1 + 1) + 1) * g0) := by rw [add_mul, em_two_mul g0, one_mul]
    rw [h43, mul_sub, sub_eq_add_neg (g0 + memsThreeF * g0) (memsThreeF * x),
        add_assoc g0 (memsThreeF * g0) (-(memsThreeF * x)),
        ← sub_eq_add_neg (memsThreeF * g0) (memsThreeF * x)]
  rw [h_decomp]
  have h_gx_nn : (0 : F) ≤ g0 - x := hyst_sub_nonneg_iff.mpr hx_le
  have h3_pos : (0 : F) < memsThreeF := three_pos
  exact add_pos_of_pos_of_nonneg hg0 (mul_nonneg (le_of_lt h3_pos) h_gx_nn)

/-- **Theorem 25.6b (`mems_static_pull_in_voltage_bound`)**:
    At ANY static electromechanical equilibrium below contact (`x ≤ g₀`, `0 < g₀`, `0 < epsA`,
    `0 ≤ k_sp`) where `V = ((g₀ - x) · q) / epsA` and `sq q / (2 · epsA) = k_sp · x`, the applied
    voltage **necessarily obeys the Pull-In Threshold Inequality**:
      `27 · (epsA · V²) ≤ 8 · (k_sp · g₀³)`  (i.e. `V² ≤ 8 k_sp g₀³ / (27 ε A)`)!
    Hence **no static equilibrium exists above `V_PI` anywhere in `x ≤ g₀`**, proved purely
    algebraically with ZERO calculus axioms! -/
theorem mems_static_pull_in_voltage_bound
    {epsA g0 k_sp x q V : F}
    (hx_le : x ≤ g0)
    (hg0 : (0 : F) < g0)
    (hepsA : (0 : F) < epsA)
    (hk_sp : (0 : F) ≤ k_sp)
    (hV : V = ((g0 - x) * q) / epsA)
    (h_eq : sq q / ((1 + 1) * epsA) = k_sp * x) :
    memsTwentySevenF * (epsA * sq V) ≤ memsEightF * (k_sp * (g0 * sq g0)) := by
  have h_vlaw : epsA * sq V = ((1 + 1) * k_sp) * (sq (g0 - x) * x) :=
    mems_static_equilibrium_voltage_law hepsA hV h_eq
  have h_eight : (memsEightF : F) = ((1 : F) + 1) * memsFourF := by
    unfold memsEightF
    exact (em_two_mul (memsFourF : F)).symm
  have h_diff :
      memsEightF * (k_sp * (g0 * sq g0)) - memsTwentySevenF * (epsA * sq V) =
        ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) := by
    calc memsEightF * (k_sp * (g0 * sq g0)) - memsTwentySevenF * (epsA * sq V)
      _ = ((1 + 1) * k_sp) * (memsFourF * (g0 * sq g0)) -
          ((1 + 1) * k_sp) * (memsTwentySevenF * (sq (g0 - x) * x)) := by
          have h1 :
              memsEightF * (k_sp * (g0 * sq g0)) =
              ((1 + 1) * k_sp) * (memsFourF * (g0 * sq g0)) := by
            rw [h_eight, mul_mul_mul_comm ((1 : F) + 1) memsFourF k_sp (g0 * sq g0)]
          have h2 :
              memsTwentySevenF * (epsA * sq V) =
              ((1 + 1) * k_sp) * (memsTwentySevenF * (sq (g0 - x) * x)) := by
            rw [h_vlaw, ← mul_assoc (memsTwentySevenF : F) ((1 + 1) * k_sp) (sq (g0 - x) * x),
                mul_comm (memsTwentySevenF : F) ((1 + 1) * k_sp),
                mul_assoc ((1 + 1) * k_sp) (memsTwentySevenF : F) (sq (g0 - x) * x)]
          rw [h1, h2]
      _ = ((1 + 1) * k_sp) *
          (memsFourF * (g0 * sq g0) - memsTwentySevenF * (sq (g0 - x) * x)) :=
          (mul_sub ((1 + 1) * k_sp) _ _).symm
      _ = ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) := by
          rw [mems_pull_in_cubic_factor_identity g0 x]
  have h_2k_nn : (0 : F) ≤ (1 + 1) * k_sp :=
    mul_nonneg (le_of_lt two_pos) hk_sp
  have h_4g3x_nn : (0 : F) ≤ memsFourF * g0 - memsThreeF * x :=
    le_of_lt (mems_four_g0_sub_three_x_pos hx_le hg0)
  have h_rhs_nn :
      (0 : F) ≤ ((1 + 1) * k_sp) *
        (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) :=
    mul_nonneg h_2k_nn (mul_nonneg (sq_nonneg (memsThreeF * x - g0)) h_4g3x_nn)
  rw [← h_diff] at h_rhs_nn
  exact hyst_sub_nonneg_iff.mp h_rhs_nn

/-- **Theorem 25.6c (`mems_static_pull_in_equality_iff`)**:
    For strictly positive spring stiffness `0 < k_sp` and any equilibrium below contact (`x ≤ g₀`,
    `0 < g₀`, `0 < epsA`), equality at the pull-in voltage threshold
    `27 · (epsA · V²) = 8 · (k_sp · g₀³)` holds **if and only if** `x = g₀ / 3`! -/
theorem mems_static_pull_in_equality_iff
    {epsA g0 k_sp x q V : F}
    (hx_le : x ≤ g0)
    (hg0 : (0 : F) < g0)
    (hepsA : (0 : F) < epsA)
    (hk_sp : (0 : F) < k_sp)
    (hV : V = ((g0 - x) * q) / epsA)
    (h_eq : sq q / ((1 + 1) * epsA) = k_sp * x) :
    memsTwentySevenF * (epsA * sq V) = memsEightF * (k_sp * (g0 * sq g0)) ↔
      x = g0 / memsThreeF := by
  have h_vlaw : epsA * sq V = ((1 + 1) * k_sp) * (sq (g0 - x) * x) :=
    mems_static_equilibrium_voltage_law hepsA hV h_eq
  have h_eight : (memsEightF : F) = ((1 : F) + 1) * memsFourF := by
    unfold memsEightF
    exact (em_two_mul (memsFourF : F)).symm
  have h_diff :
      memsEightF * (k_sp * (g0 * sq g0)) - memsTwentySevenF * (epsA * sq V) =
        ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) := by
    calc memsEightF * (k_sp * (g0 * sq g0)) - memsTwentySevenF * (epsA * sq V)
      _ = ((1 + 1) * k_sp) * (memsFourF * (g0 * sq g0)) -
          ((1 + 1) * k_sp) * (memsTwentySevenF * (sq (g0 - x) * x)) := by
          have h1 :
              memsEightF * (k_sp * (g0 * sq g0)) =
              ((1 + 1) * k_sp) * (memsFourF * (g0 * sq g0)) := by
            rw [h_eight, mul_mul_mul_comm ((1 : F) + 1) memsFourF k_sp (g0 * sq g0)]
          have h2 :
              memsTwentySevenF * (epsA * sq V) =
              ((1 + 1) * k_sp) * (memsTwentySevenF * (sq (g0 - x) * x)) := by
            rw [h_vlaw, ← mul_assoc (memsTwentySevenF : F) ((1 + 1) * k_sp) (sq (g0 - x) * x),
                mul_comm (memsTwentySevenF : F) ((1 + 1) * k_sp),
                mul_assoc ((1 + 1) * k_sp) (memsTwentySevenF : F) (sq (g0 - x) * x)]
          rw [h1, h2]
      _ = ((1 + 1) * k_sp) *
          (memsFourF * (g0 * sq g0) - memsTwentySevenF * (sq (g0 - x) * x)) :=
          (mul_sub ((1 + 1) * k_sp) _ _).symm
      _ = ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) := by
          rw [mems_pull_in_cubic_factor_identity g0 x]
  have h3_ne : (memsThreeF : F) ≠ 0 := ne_of_gt (three_pos (F := F))
  have h2k_ne : ((1 + 1) * k_sp) ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hk_sp)
  have h4g3x_ne : (memsFourF * g0 - memsThreeF * x) ≠ 0 :=
    ne_of_gt (mems_four_g0_sub_three_x_pos hx_le hg0)
  constructor
  · intro h_pull_eq
    have h_zero_lhs :
        memsEightF * (k_sp * (g0 * sq g0)) - memsTwentySevenF * (epsA * sq V) = 0 :=
      sub_eq_zero_iff.mpr h_pull_eq.symm
    have h_prod0 :
        ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) = 0 :=
      h_diff.symm.trans h_zero_lhs
    have h_inner0 : sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x) = 0 := by
      apply eq_of_mul_right_cancel h2k_ne
      rw [zero_mul, mul_comm _ ((1 + 1) * k_sp)]
      exact h_prod0
    have h_sq0 : sq (memsThreeF * x - g0) = 0 := by
      apply eq_of_mul_right_cancel h4g3x_ne
      rw [zero_mul]
      exact h_inner0
    have h_d0 : memsThreeF * x - g0 = 0 := by
      cases OrderedField.lt_trichotomy (memsThreeF * x - g0) 0 with
      | inl hlt =>
        have hne : memsThreeF * x - g0 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
        have hpos := sq_pos_of_ne_zero hne
        rw [h_sq0] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hpos := sq_pos_of_ne_zero (ne_of_gt hgt)
          rw [h_sq0] at hpos
          exact False.elim (OrderedField.lt_irrefl 0 hpos)
    exact (eq_div_iff_mul_eq h3_ne).mpr (sub_eq_zero_iff.mp h_d0)
  · intro hx_third
    have h_3x : memsThreeF * x = g0 := (eq_div_iff_mul_eq h3_ne).mp hx_third
    have h_d0 : memsThreeF * x - g0 = 0 := sub_eq_zero_iff.mpr h_3x
    have h_rhs0 :
        ((1 + 1) * k_sp) *
          (sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)) = 0 := by
      unfold sq
      rw [h_d0, zero_mul, zero_mul, mul_zero]
    exact (sub_eq_zero_iff.mp (h_diff.trans h_rhs0)).symm

end ElectromechanicalTransducerModule
