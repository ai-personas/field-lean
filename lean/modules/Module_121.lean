/-! ## Module 121: Bypassing Earnshaw's Static Magnetostatic Theorem Without Active Feedback Sensors — Passive Diamagnetic 3D Traps, Gyroscopic Spin-Stabilized (`Levitron`) Windows, & Passive Halbach `Inductrack` Speed-Growing Lift-to-Drag Levitation -/

section EarnshawBypassDiamagneticLevitronAndInductrackLevitationModule

variable {F : Type u} [OrderedField F]

/-! ### Part 1: Constructive Algebraic & Rational Comparison Foundations -/

/-- Negating a strictly positive field element yields a strictly negative element. -/
private theorem m121_neg_lt_zero_of_pos {a : F} (ha : (0 : F) < a) :
    -a < 0 := by
  have h := OrderedField.add_lt_add_left ha (-a)
  rw [neg_add_cancel, add_zero] at h
  exact h

/-- The sum of two strictly negative field elements is strictly negative. -/
theorem m121_add_neg_of_neg_of_neg {a b : F} (ha : a < 0) (hb : b < 0) :
    a + b < 0 := by
  have h1 : a + b < a + 0 := OrderedField.add_lt_add_left hb a
  rw [add_zero] at h1
  exact OrderedField.lt_trans h1 ha

/-- Multiplicativity of `sq`: `(a * b)^2 = a^2 * b^2`. -/
private theorem m121_sq_mul (a b : F) :
    sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

/-- Difference of squares identity: `a^2 - b^2 = (a - b) * (a + b)`. -/
private theorem m121_sq_sub_sq (a b : F) :
    sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  apply Eq.symm
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- Cross-multiplication characterization of strict inequality between quotients with positive denominators. -/
private theorem m121_div_lt_div_iff_mul_lt_mul {a b c d : F}
    (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 : (a / b) * b < (c / d) * b := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a (ne_of_gt hb)] at h1
    have h2 : a * d < ((c / d) * b) * d := mul_lt_mul_of_pos_right h1 hd
    have hrhs : ((c / d) * b) * d = c * b := by
      calc ((c / d) * b) * d
        _ = (c / d) * (b * d) := mul_assoc (c / d) b d
        _ = (c / d) * (d * b) := by rw [mul_comm b d]
        _ = ((c / d) * d) * b := (mul_assoc (c / d) d b).symm
        _ = c * b := by rw [div_mul_cancel c (ne_of_gt hd)]
    rw [hrhs] at h2
    exact h2
  · intro h
    have h_inv_d : (0 : F) < inv d := inv_pos hd
    have h_inv_b : (0 : F) < inv b := inv_pos hb
    have h1 : (a * d) * inv d < (c * b) * inv d := mul_lt_mul_of_pos_right h h_inv_d
    have hlhs1 : (a * d) * inv d = a := by
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hd), mul_one]
    have hrhs1 : (c * b) * inv d = (c / d) * b := by
      calc (c * b) * inv d
        _ = c * (b * inv d) := mul_assoc c b (inv d)
        _ = c * (inv d * b) := by rw [mul_comm b (inv d)]
        _ = (c * inv d) * b := (mul_assoc c (inv d) b).symm
        _ = (c / d) * b := by rw [← div_eq_mul_inv]
    rw [hlhs1, hrhs1] at h1
    have h2 : a * inv b < ((c / d) * b) * inv b := mul_lt_mul_of_pos_right h1 h_inv_b
    have hrhs2 : ((c / d) * b) * inv b = c / d := by
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one]
    rw [← div_eq_mul_inv a b, hrhs2] at h2
    exact h2

/-- Cancellation of a common non-zero denominator in a ratio of two quotients:
    `(num1 / den) / (num2 / den) = num1 / num2`. -/
private theorem m121_div_div_cancel_common (num1 : F) {num2 den : F}
    (hnum2 : num2 ≠ 0) (hden : den ≠ 0) :
    (num1 / den) / (num2 / den) = num1 / num2 := by
  have h_nd_ne : num2 / den ≠ 0 := by
    intro h0
    apply hnum2
    calc num2
      _ = (num2 / den) * den := (div_mul_cancel num2 hden).symm
      _ = 0 * den := by rw [h0]
      _ = 0 := zero_mul den
  apply Eq.symm
  apply (eq_div_iff_mul_eq h_nd_ne).mpr
  calc (num2 / den) * (num1 / num2)
    _ = (num2 * inv den) * (num1 * inv num2) := by rw [div_eq_mul_inv, div_eq_mul_inv]
    _ = (num2 * inv den) * (inv num2 * num1) := by rw [mul_comm num1 (inv num2)]
    _ = (num2 * inv num2) * (inv den * num1) := mul_mul_mul_comm num2 (inv den) (inv num2) num1
    _ = 1 * (inv den * num1) := by rw [mul_inv_cancel hnum2]
    _ = inv den * num1 := one_mul _
    _ = num1 * inv den := mul_comm (inv den) num1
    _ = num1 / den := (div_eq_mul_inv num1 den).symm

/-! ### Part 2: Earnshaw's Static Harmonic Potential No-Go & Paramagnetic `|B|²` Maximum Impossibility -/

/-- 3D Laplacian trace `∂²U/∂x² + ∂²U/∂y² + ∂²U/∂z²`. -/
def m121_laplacian3D (d2U_dx2 d2U_dy2 d2U_dz2 : F) : F :=
  d2U_dx2 + d2U_dy2 + d2U_dz2

/-- Sum of squares of all 9 Jacobian components `‖∇B_x‖² + ‖∇B_y‖² + ‖∇B_z‖²` in free space. -/
def m121_gradNormSq9 (Bx_x Bx_y Bx_z By_x By_y By_z Bz_x Bz_y Bz_z : F) : F :=
  (sq Bx_x + sq Bx_y + sq Bx_z) +
  (sq By_x + sq By_y + sq By_z) +
  (sq Bz_x + sq Bz_y + sq Bz_z)

/-- In any 3D Laplace-harmonic potential (`∇²U = 0`), positive restoring stiffness along two axes
    forces strict instability (`d2U_dz2 < 0`, saddle defocusing) along the third axis. -/
theorem m121_earnshaw_two_axis_confinement_forces_third_axis_instability
    {d2U_dx2 d2U_dy2 d2U_dz2 : F}
    (h_laplace : d2U_dx2 + d2U_dy2 + d2U_dz2 = 0)
    (hx : (0 : F) < d2U_dx2) (hy : (0 : F) < d2U_dy2) :
    d2U_dz2 < 0 := by
  have hz : d2U_dz2 = -(d2U_dx2 + d2U_dy2) := eq_neg_of_add_eq_zero h_laplace
  rw [hz]
  exact m121_neg_lt_zero_of_pos (add_pos hx hy)

/-- **Flagship Theorem 1 (`invented_m121_earnshaw_harmonic_potential_no_strict_3d_local_minimum_nogo`)**:
    Earnshaw's 1842 static fixed-dipole magnetostatic impossibility theorem: any 3D potential
    satisfying Laplace's equation `d2U_dx2 + d2U_dy2 + d2U_dz2 = 0` CANNOT have all three
    principal stiffnesses strictly positive (`0 < d2U_dx2 ∧ 0 < d2U_dy2 ∧ 0 < d2U_dz2 → False`). -/
theorem invented_m121_earnshaw_harmonic_potential_no_strict_3d_local_minimum_nogo
    {d2U_dx2 d2U_dy2 d2U_dz2 : F}
    (h_laplace : d2U_dx2 + d2U_dy2 + d2U_dz2 = 0)
    (h_pos : (0 : F) < d2U_dx2 ∧ (0 : F) < d2U_dy2 ∧ (0 : F) < d2U_dz2) :
    False := by
  have hsum : (0 : F) < d2U_dx2 + d2U_dy2 + d2U_dz2 :=
    add_pos (add_pos h_pos.1 h_pos.2.1) h_pos.2.2
  rw [h_laplace] at hsum
  exact OrderedField.lt_irrefl 0 hsum

/-- Non-negativity of the 9-component magnetic field Jacobian norm squared `‖∇B_x‖² + ‖∇B_y‖² + ‖∇B_z‖² ≥ 0`. -/
theorem m121_gradNormSq9_nonneg (Bx_x Bx_y Bx_z By_x By_y By_z Bz_x Bz_y Bz_z : F) :
    (0 : F) ≤ m121_gradNormSq9 Bx_x Bx_y Bx_z By_x By_y By_z Bz_x Bz_y Bz_z := by
  unfold m121_gradNormSq9
  exact add_nonneg
    (add_nonneg
      (add_nonneg (add_nonneg (sq_nonneg Bx_x) (sq_nonneg Bx_y)) (sq_nonneg Bx_z))
      (add_nonneg (add_nonneg (sq_nonneg By_x) (sq_nonneg By_y)) (sq_nonneg By_z)))
    (add_nonneg (add_nonneg (sq_nonneg Bz_x) (sq_nonneg Bz_y)) (sq_nonneg Bz_z))

/-- **Flagship Theorem 2 (`invented_m121_paramagnetic_fixed_induced_sign_field_magnitude_maximum_impossibility_nogo`)**:
    Braunbek's subharmonic field-magnitude theorem: since `∇²(|B|²) = 2 (‖∇B_x‖² + ‖∇B_y‖² + ‖∇B_z‖²) ≥ 0`
    whenever `∇²B_x = ∇²B_y = ∇²B_z = 0`, `|B|²` is subharmonic and cannot achieve a strict 3D local
    maximum (`d2B2_dx2 < 0 ∧ d2B2_dy2 < 0 ∧ d2B2_dz2 < 0 → False`), equivalently forbidding a strict
    3D local energy minimum for any positive-susceptibility (`χ > 0`, `U_para = -c_para |B|²`, `c_para > 0`)
    paramagnetic or ferromagnetic induced-dipole body in source-free space. -/
theorem invented_m121_paramagnetic_fixed_induced_sign_field_magnitude_maximum_impossibility_nogo
    {d2B2_dx2 d2B2_dy2 d2B2_dz2 sum_grad_sq c_para : F}
    (h_subharmonic : d2B2_dx2 + d2B2_dy2 + d2B2_dz2 = (2 : F) * sum_grad_sq)
    (h_grad_nn : (0 : F) ≤ sum_grad_sq) :
    ¬ (d2B2_dx2 < 0 ∧ d2B2_dy2 < 0 ∧ d2B2_dz2 < 0) ∧
    ((0 : F) < c_para →
      ¬ ((0 : F) < -(c_para * d2B2_dx2) ∧
         (0 : F) < -(c_para * d2B2_dy2) ∧
         (0 : F) < -(c_para * d2B2_dz2))) := by
  have h_lap_nn : (0 : F) ≤ d2B2_dx2 + d2B2_dy2 + d2B2_dz2 := by
    rw [h_subharmonic]
    exact mul_nonneg (le_of_lt two_pos) h_grad_nn
  constructor
  · intro h_max
    have h_neg_sum : d2B2_dx2 + d2B2_dy2 + d2B2_dz2 < 0 :=
      m121_add_neg_of_neg_of_neg (m121_add_neg_of_neg_of_neg h_max.1 h_max.2.1) h_max.2.2
    exact (hyst_not_lt_iff_le.mpr h_lap_nn) h_neg_sum
  · intro hc h_min
    have h_pos_sum :
        (0 : F) < (-(c_para * d2B2_dx2)) + (-(c_para * d2B2_dy2)) + (-(c_para * d2B2_dz2)) :=
      add_pos (add_pos h_min.1 h_min.2.1) h_min.2.2
    have h_factor :
        (-(c_para * d2B2_dx2)) + (-(c_para * d2B2_dy2)) + (-(c_para * d2B2_dz2)) =
        -(c_para * (d2B2_dx2 + d2B2_dy2 + d2B2_dz2)) := by
      rw [← neg_add (c_para * d2B2_dx2) (c_para * d2B2_dy2),
          ← neg_add (c_para * d2B2_dx2 + c_para * d2B2_dy2) (c_para * d2B2_dz2),
          ← mul_add c_para d2B2_dx2 d2B2_dy2,
          ← mul_add c_para (d2B2_dx2 + d2B2_dy2) d2B2_dz2]
    rw [h_factor] at h_pos_sum
    have h_prod_nn : (0 : F) ≤ c_para * (d2B2_dx2 + d2B2_dy2 + d2B2_dz2) :=
      mul_nonneg (le_of_lt hc) h_lap_nn
    cases (le_iff_lt_or_eq 0 (c_para * (d2B2_dx2 + d2B2_dy2 + d2B2_dz2))).mp h_prod_nn with
    | inl h_gt =>
      have h_lt : -(c_para * (d2B2_dx2 + d2B2_dy2 + d2B2_dz2)) < 0 :=
        m121_neg_lt_zero_of_pos h_gt
      exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans h_pos_sum h_lt)
    | inr h_eq =>
      rw [← h_eq, neg_zero] at h_pos_sum
      exact OrderedField.lt_irrefl 0 h_pos_sum

/-! ### Part 3: Passive Room-Temperature Diamagnetic (`χ < 0`) 3D Quadrupole Traps & Gravity Sag -/

/-- `x`-component of a 3D solenoidal quadrupole magnetic field near a magnetic null: `B_x = g_x x`. -/
def m121_quadrupoleBx (gx x : F) : F := gx * x

/-- `y`-component of a 3D solenoidal quadrupole magnetic field near a magnetic null: `B_y = g_y y`. -/
def m121_quadrupoleBy (gy y : F) : F := gy * y

/-- `z`-component of a 3D solenoidal quadrupole magnetic field near a magnetic null:
    `B_z = -(g_x + g_y) z`, enforcing `∇·B = 0`. -/
def m121_quadrupoleBz (gx gy z : F) : F := -(gx + gy) * z

/-- Divergence `∂B_x/∂x + ∂B_y/∂y + ∂B_z/∂z = g_x + g_y - (g_x + g_y)` of the 3D quadrupole field. -/
def m121_quadrupoleDivergence (gx gy : F) : F := gx + gy - (gx + gy)

/-- Effective diamagnetic potential-energy prefactor `c_dia = (|χ| V) / (2 μ_0)` for `χ = -|χ| < 0`. -/
def m121_diamagneticCoeff (abs_chi V_vol two_mu0 : F) : F :=
  (abs_chi * V_vol) / two_mu0

/-- Diamagnetic potential energy `U_dia(x, y, z) = c_dia * (B_x² + B_y² + B_z²)` in the 3D quadrupole trap. -/
def m121_quadrupoleDiamagneticPotential (c_dia gx gy x y z : F) : F :=
  c_dia * (sq (m121_quadrupoleBx gx x) + sq (m121_quadrupoleBy gy y) + sq (m121_quadrupoleBz gx gy z))

/-- Principal axis restoring stiffness `k_axis = ∂²U_dia/∂x_i² = 2 c_dia g_axis²`. -/
def m121_diamagneticAxisStiffness (c_dia g_axis : F) : F :=
  (2 : F) * c_dia * sq g_axis

/-- Vertical 1D diamagnetic + uniform gravity potential energy:
    `U_tot(z) = c_dia * (g_z * z)² + M_mass * g_grav * z`. -/
def m121_diamagneticGravityVerticalPotential (c_dia gz M_mass g_grav z : F) : F :=
  c_dia * sq (gz * z) + M_mass * g_grav * z

/-- Gravity-shifted vertical equilibrium altitude:
    `z_eq = -(M_mass * g_grav) / (2 * c_dia * g_z²)`. -/
def m121_diamagneticGravitySagEquilibrium (c_dia gz M_mass g_grav : F) : F :=
  -(M_mass * g_grav) / ((2 : F) * c_dia * sq gz)

/-- Net vertical force `F_z(z) = -dU_tot/dz = -(2 * c_dia * g_z² * z + M_mass * g_grav)`. -/
def m121_diamagneticVerticalForce (c_dia gz M_mass g_grav z : F) : F :=
  -((2 : F) * c_dia * sq gz * z + M_mass * g_grav)

/-- Exact Maxwell solenoidal law (`∇·B = 0`) for the 3D linear quadrupole magnetic trap. -/
theorem m121_quadrupole_divergence_free (gx gy : F) :
    m121_quadrupoleDivergence gx gy = 0 :=
  sub_self (gx + gy)

/-- Any diamagnetic material (`χ_dia < 0`, e.g., pyrolytic graphite, bismuth, water, organic tissue)
    yields a strictly positive low-field-seeking energy coefficient `c_dia = ((-χ_dia) V) / (2 μ_0) > 0`. -/
theorem m121_diamagneticCoeff_pos_of_neg_susceptibility {chi_dia V_vol two_mu0 : F}
    (h_chi_neg : chi_dia < 0) (hV : (0 : F) < V_vol) (hmu : (0 : F) < two_mu0) :
    (0 : F) < m121_diamagneticCoeff (-chi_dia) V_vol two_mu0 := by
  unfold m121_diamagneticCoeff
  exact div_pos (OrderedField.mul_pos (neg_pos_of_neg h_chi_neg) hV) hmu

/-- Exact harmonic oscillator decomposition of the 3D quadrupole diamagnetic potential into its three
    principal restoring stiffnesses `(k_x, k_y, k_z) = (2 c_dia g_x², 2 c_dia g_y², 2 c_dia (g_x + g_y)²)`:
    `U_dia(x, y, z) = (k_x x² + k_y y² + k_z z²) / 2`. -/
theorem m121_quadrupoleDiamagneticPotential_stiffness_decomposition
    (c_dia gx gy x y z : F) :
    m121_quadrupoleDiamagneticPotential c_dia gx gy x y z =
      (m121_diamagneticAxisStiffness c_dia gx * sq x +
       m121_diamagneticAxisStiffness c_dia gy * sq y +
       m121_diamagneticAxisStiffness c_dia (gx + gy) * sq z) / 2 := by
  unfold m121_quadrupoleDiamagneticPotential m121_quadrupoleBx m121_quadrupoleBy
    m121_quadrupoleBz m121_diamagneticAxisStiffness
  apply eq_of_mul_right_cancel two_ne_zero
  rw [div_mul_cancel _ two_ne_zero]
  have hneg_sq : sq (-(gx + gy)) = sq (gx + gy) := by
    unfold sq
    exact neg_mul_neg (gx + gy) (gx + gy)
  rw [m121_sq_mul gx x, m121_sq_mul gy y, m121_sq_mul (-(gx + gy)) z, hneg_sq]
  calc (c_dia * (sq gx * sq x + sq gy * sq y + sq (gx + gy) * sq z)) * 2
    _ = 2 * (c_dia * (sq gx * sq x + sq gy * sq y + sq (gx + gy) * sq z)) := mul_comm _ 2
    _ = (2 * c_dia) * (sq gx * sq x + sq gy * sq y + sq (gx + gy) * sq z) :=
        (mul_assoc 2 c_dia _).symm
    _ = (2 * c_dia) * (sq gx * sq x + sq gy * sq y) +
        (2 * c_dia) * (sq (gx + gy) * sq z) := mul_add (2 * c_dia) _ _
    _ = ((2 * c_dia) * (sq gx * sq x) + (2 * c_dia) * (sq gy * sq y)) +
        (2 * c_dia) * (sq (gx + gy) * sq z) := by rw [mul_add (2 * c_dia) (sq gx * sq x) (sq gy * sq y)]
    _ = ((2 * c_dia * sq gx) * sq x + (2 * c_dia * sq gy) * sq y) +
        (2 * c_dia * sq (gx + gy)) * sq z := by
        rw [mul_assoc (2 * c_dia) (sq gx) (sq x),
            mul_assoc (2 * c_dia) (sq gy) (sq y),
            mul_assoc (2 * c_dia) (sq (gx + gy)) (sq z)]

/-- **Flagship Theorem 3 (`invented_m121_passive_diamagnetic_negative_susceptibility_strict_3d_trap_stiffness`)**:
    Braunbek's passive room-temperature diamagnetic Earnshaw bypass: for `c_dia > 0` (`χ_dia = -|χ| < 0`)
    near a solenoidal 3D quadrupole magnetic null `B(x, y, z) = (g_x x, g_y y, -(g_x + g_y) z)` with
    `g_x ≠ 0`, `g_y ≠ 0`, `g_x + g_y ≠ 0`, `U_dia(0, 0, 0) = 0`, all three principal restoring stiffnesses
    `(2 c_dia g_x², 2 c_dia g_y², 2 c_dia (g_x + g_y)²)` are strictly positive, and `0 < U_dia(x, y, z)`
    for every `(x, y, z) ≠ (0, 0, 0)` — achieving 100% passive 3D levitation with zero power and zero feedback. -/
theorem invented_m121_passive_diamagnetic_negative_susceptibility_strict_3d_trap_stiffness
    {c_dia gx gy : F}
    (hc : (0 : F) < c_dia) (hgx : gx ≠ 0) (hgy : gy ≠ 0) (hgz : gx + gy ≠ 0) :
    m121_quadrupoleDivergence gx gy = 0 ∧
    m121_quadrupoleDiamagneticPotential c_dia gx gy 0 0 0 = 0 ∧
    ((0 : F) < m121_diamagneticAxisStiffness c_dia gx ∧
     (0 : F) < m121_diamagneticAxisStiffness c_dia gy ∧
     (0 : F) < m121_diamagneticAxisStiffness c_dia (gx + gy)) ∧
    (∀ x y z : F, (x, y, z) ≠ ((0 : F), (0 : F), (0 : F)) →
      (0 : F) < m121_quadrupoleDiamagneticPotential c_dia gx gy x y z) := by
  have h2c : (0 : F) < (2 : F) * c_dia := OrderedField.mul_pos two_pos hc
  refine ⟨m121_quadrupole_divergence_free gx gy, ?_, ?_, ?_⟩
  · unfold m121_quadrupoleDiamagneticPotential m121_quadrupoleBx m121_quadrupoleBy
      m121_quadrupoleBz sq
    rw [mul_zero gx, mul_zero gy, mul_zero (-(gx + gy)), mul_zero (0 : F),
        add_zero, add_zero, mul_zero]
  · unfold m121_diamagneticAxisStiffness
    exact ⟨OrderedField.mul_pos h2c (sq_pos_of_ne_zero hgx),
           OrderedField.mul_pos h2c (sq_pos_of_ne_zero hgy),
           OrderedField.mul_pos h2c (sq_pos_of_ne_zero hgz)⟩
  · intro x y z h_ne
    unfold m121_quadrupoleDiamagneticPotential m121_quadrupoleBx m121_quadrupoleBy m121_quadrupoleBz
    have h_nn_xy : (0 : F) ≤ sq (gx * x) + sq (gy * y) :=
      add_nonneg (sq_nonneg (gx * x)) (sq_nonneg (gy * y))
    have h_nn_z : (0 : F) ≤ sq (-(gx + gy) * z) := sq_nonneg (-(gx + gy) * z)
    have h_neg_gz_ne : -(gx + gy) ≠ 0 := by
      intro h0
      exact hgz (eq_zero_of_neg_eq_zero h0)
    cases OrderedField.lt_trichotomy x 0 with
    | inl hx_lt =>
      have hx_ne : x ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hx_lt)
      have h_bx_pos : (0 : F) < sq (gx * x) := sq_pos_of_ne_zero (mul_ne_zero hgx hx_ne)
      have h_sum_pos : (0 : F) < sq (gx * x) + sq (gy * y) + sq (-(gx + gy) * z) :=
        add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h_bx_pos (sq_nonneg (gy * y))) h_nn_z
      exact OrderedField.mul_pos hc h_sum_pos
    | inr hx_rest =>
      cases hx_rest with
      | inr hx_gt =>
        have h_bx_pos : (0 : F) < sq (gx * x) :=
          sq_pos_of_ne_zero (mul_ne_zero hgx (ne_of_gt hx_gt))
        have h_sum_pos : (0 : F) < sq (gx * x) + sq (gy * y) + sq (-(gx + gy) * z) :=
          add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h_bx_pos (sq_nonneg (gy * y))) h_nn_z
        exact OrderedField.mul_pos hc h_sum_pos
      | inl hx0 =>
        cases OrderedField.lt_trichotomy y 0 with
        | inl hy_lt =>
          have hy_ne : y ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hy_lt)
          have h_by_pos : (0 : F) < sq (gy * y) := sq_pos_of_ne_zero (mul_ne_zero hgy hy_ne)
          have h_sum_pos : (0 : F) < sq (gx * x) + sq (gy * y) + sq (-(gx + gy) * z) :=
            add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg (gx * x)) h_by_pos) h_nn_z
          exact OrderedField.mul_pos hc h_sum_pos
        | inr hy_rest =>
          cases hy_rest with
          | inr hy_gt =>
            have h_by_pos : (0 : F) < sq (gy * y) :=
              sq_pos_of_ne_zero (mul_ne_zero hgy (ne_of_gt hy_gt))
            have h_sum_pos : (0 : F) < sq (gx * x) + sq (gy * y) + sq (-(gx + gy) * z) :=
              add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg (gx * x)) h_by_pos) h_nn_z
            exact OrderedField.mul_pos hc h_sum_pos
          | inl hy0 =>
            cases OrderedField.lt_trichotomy z 0 with
            | inl hz_lt =>
              have hz_ne : z ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hz_lt)
              have h_bz_pos : (0 : F) < sq (-(gx + gy) * z) :=
                sq_pos_of_ne_zero (mul_ne_zero h_neg_gz_ne hz_ne)
              exact OrderedField.mul_pos hc (add_pos_of_nonneg_of_pos h_nn_xy h_bz_pos)
            | inr hz_rest =>
              cases hz_rest with
              | inr hz_gt =>
                have h_bz_pos : (0 : F) < sq (-(gx + gy) * z) :=
                  sq_pos_of_ne_zero (mul_ne_zero h_neg_gz_ne (ne_of_gt hz_gt))
                exact OrderedField.mul_pos hc (add_pos_of_nonneg_of_pos h_nn_xy h_bz_pos)
              | inl hz0 =>
                have h_zero_triple : (x, y, z) = ((0 : F), (0 : F), (0 : F)) := by
                  rw [hx0, hy0, hz0]
                exact False.elim (h_ne h_zero_triple)

/-- At the gravity-sag equilibrium `z_eq = -(M_mass * g_grav) / (2 * c_dia * g_z²)`, vertical
    diamagnetic upward force balances weight (`F_z(z_eq) = 0`), and `z_eq < 0` under positive weight. -/
theorem m121_diamagnetic_gravity_sag_force_balance_and_sign
    {c_dia gz M_mass g_grav : F}
    (hc : (0 : F) < c_dia) (hgz : gz ≠ 0) (hM : (0 : F) < M_mass) (hg : (0 : F) < g_grav) :
    m121_diamagneticVerticalForce c_dia gz M_mass g_grav
      (m121_diamagneticGravitySagEquilibrium c_dia gz M_mass g_grav) = 0 ∧
    m121_diamagneticGravitySagEquilibrium c_dia gz M_mass g_grav < 0 := by
  have h_kz_pos : (0 : F) < (2 : F) * c_dia * sq gz :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hc) (sq_pos_of_ne_zero hgz)
  constructor
  · unfold m121_diamagneticVerticalForce m121_diamagneticGravitySagEquilibrium
    rw [mul_div_cancel_left (-(M_mass * g_grav)) (ne_of_gt h_kz_pos), neg_add_cancel, neg_zero]
  · unfold m121_diamagneticGravitySagEquilibrium
    have h_pos : (0 : F) < (M_mass * g_grav) / ((2 : F) * c_dia * sq gz) :=
      div_pos (OrderedField.mul_pos hM hg) h_kz_pos
    have h_neg_div :
        (-(M_mass * g_grav)) / ((2 : F) * c_dia * sq gz) =
        -((M_mass * g_grav) / ((2 : F) * c_dia * sq gz)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
    rw [h_neg_div]
    exact m121_neg_lt_zero_of_pos h_pos

/-- **Flagship Theorem 4 (`invented_m121_diamagnetic_gravity_sag_equilibrium_existence_and_restoring_work`)**:
    Adding uniform gravity `M_mass * g_grav * z` shifts the vertical diamagnetic trap equilibrium to
    `z_eq = -(M_mass * g_grav) / (2 * c_dia * sq gz)` and completes the square identically:
    `U_tot(z) - U_tot(z_eq) = c_dia * sq gz * sq (z - z_eq) > 0` for every `z ≠ z_eq`. -/
theorem invented_m121_diamagnetic_gravity_sag_equilibrium_existence_and_restoring_work
    {c_dia gz : F} (M_mass g_grav : F)
    (hc : (0 : F) < c_dia) (hgz : gz ≠ 0) :
    let z_eq := m121_diamagneticGravitySagEquilibrium c_dia gz M_mass g_grav
    (∀ z : F,
      m121_diamagneticGravityVerticalPotential c_dia gz M_mass g_grav z -
        m121_diamagneticGravityVerticalPotential c_dia gz M_mass g_grav z_eq =
      c_dia * sq gz * sq (z - z_eq)) ∧
    (∀ z : F, z ≠ z_eq →
      (0 : F) <
        m121_diamagneticGravityVerticalPotential c_dia gz M_mass g_grav z -
          m121_diamagneticGravityVerticalPotential c_dia gz M_mass g_grav z_eq) := by
  let K : F := c_dia * sq gz
  let W : F := M_mass * g_grav
  let z_eq : F := m121_diamagneticGravitySagEquilibrium c_dia gz M_mass g_grav
  have hK_pos : (0 : F) < K := OrderedField.mul_pos hc (sq_pos_of_ne_zero hgz)
  have h2K_pos : (0 : F) < (2 : F) * c_dia * sq gz :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hc) (sq_pos_of_ne_zero hgz)
  have h_zeq_mul : ((2 : F) * c_dia * sq gz) * z_eq = -W :=
    mul_div_cancel_left (-W) (ne_of_gt h2K_pos)
  have hW_eq : W = -(K * (z_eq + z_eq)) := by
    have h1 : -(((2 : F) * c_dia * sq gz) * z_eq) = W := by
      rw [h_zeq_mul, neg_neg]
    rw [← h1]
    have h2 : ((2 : F) * c_dia * sq gz) * z_eq = K * (z_eq + z_eq) := by
      have h_two_z : (2 : F) * z_eq = z_eq + z_eq := by
        show ((1 : F) + 1) * z_eq = z_eq + z_eq
        rw [add_mul, one_mul]
      calc ((2 : F) * c_dia * sq gz) * z_eq
        _ = ((2 : F) * K) * z_eq := by rw [mul_assoc (2 : F) c_dia (sq gz)]
        _ = ((K * 2) * z_eq) := by rw [mul_comm (2 : F) K]
        _ = K * ((2 : F) * z_eq) := mul_assoc K 2 z_eq
        _ = K * (z_eq + z_eq) := by rw [h_two_z]
    rw [h2]
  have h_ident : ∀ z : F,
      m121_diamagneticGravityVerticalPotential c_dia gz M_mass g_grav z -
        m121_diamagneticGravityVerticalPotential c_dia gz M_mass g_grav z_eq =
      K * sq (z - z_eq) := by
    intro z
    unfold m121_diamagneticGravityVerticalPotential
    rw [m121_sq_mul gz z, m121_sq_mul gz z_eq,
        ← mul_assoc c_dia (sq gz) (sq z), ← mul_assoc c_dia (sq gz) (sq z_eq)]
    show (K * sq z + W * z) - (K * sq z_eq + W * z_eq) = K * sq (z - z_eq)
    have h_split :
        (K * sq z + W * z) - (K * sq z_eq + W * z_eq) =
        K * (sq z - sq z_eq) + W * (z - z_eq) := by
      rw [← sub_add_sub_comm (K * sq z) (K * sq z_eq) (W * z) (W * z_eq),
          ← mul_sub K (sq z) (sq z_eq), ← mul_sub W z z_eq]
    rw [h_split, m121_sq_sub_sq z z_eq, hW_eq]
    have h_wterm :
        (-(K * (z_eq + z_eq))) * (z - z_eq) = -(K * ((z - z_eq) * (z_eq + z_eq))) := by
      rw [neg_mul, mul_assoc K (z_eq + z_eq) (z - z_eq), mul_comm (z_eq + z_eq) (z - z_eq)]
    have h_sub_z : (z + z_eq) - (z_eq + z_eq) = z - z_eq := by
      rw [← sub_add_sub_comm z z_eq z_eq z_eq, sub_self z_eq, add_zero]
    rw [h_wterm, ← sub_eq_add_neg, ← mul_sub K ((z - z_eq) * (z + z_eq)) ((z - z_eq) * (z_eq + z_eq)),
        ← mul_sub (z - z_eq) (z + z_eq) (z_eq + z_eq), h_sub_z]
    rfl
  refine ⟨h_ident, ?_⟩
  intro z hne
  rw [h_ident z]
  have hdz_ne : z - z_eq ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
  exact OrderedField.mul_pos hK_pos (sq_pos_of_ne_zero hdz_ne)

/-! ### Part 4: Adiabatic Spin-Stabilized `Levitron` Trap & Dual Gyroscopic Stability Window -/

/-- Adiabatic antiparallel effective potential of a spinning permanent-magnet top (`Levitron`):
    `U_eff = μ_m * |B| + M_mass * g_grav * z`. -/
def m121_levitronEffectivePotential (mu_m B_mag M_mass g_grav z : F) : F :=
  mu_m * B_mag + M_mass * g_grav * z

/-- Local second-order magnetic field magnitude expansion around an off-null focus `(0, 0, z_0)`:
    `|B|(dx, dy, dz) = B_0 + dB_dz0 * dz + c_r * (dx² + dy²) + c_z * dz²`. -/
def m121_levitronLocalFieldMag (B0 dB_dz0 cr cz dx dy dz : F) : F :=
  B0 + dB_dz0 * dz + cr * (sq dx + sq dy) + cz * sq dz

/-- Quadratic 3D restoring potential well `k_r (dx² + dy²) + k_z dz²`. -/
def m121_levitronQuadraticWell (kr kz dx dy dz : F) : F :=
  kr * (sq dx + sq dy) + kz * sq dz

/-- Dual gyroscopic squared-spin-speed stability window:
    `Omega_min_sq < sq Omega ∧ sq Omega < Omega_max_sq`. -/
def m121_inLevitronSpinSqWindow (Omega_min_sq Omega_max_sq Omega : F) : Prop :=
  Omega_min_sq < sq Omega ∧ sq Omega < Omega_max_sq

/-- Positive radial and axial curvatures `k_r > 0, k_z > 0` yield a strictly positive 3D Laplacian trace
    `2 k_r + 2 k_z > 0`, fully compatible with free-space subharmonicity of `|B|` away from zeros. -/
theorem m121_levitron_subharmonic_trace_positive {kr kz : F}
    (hkr : (0 : F) < kr) (hkz : (0 : F) < kz) :
    (0 : F) < kr + kr + kz :=
  add_pos (add_pos hkr hkr) hkz

/-- **Flagship Theorem 5 (`invented_m121_adiabatic_spin_stabilized_levitron_antiparallel_effective_potential_trap`)**:
    When a spinning permanent-magnet top maintains antiparallel adiabatic Larmor alignment
    `U_eff = μ_m * B_mag + M_mass * g_grav * z` around a vertical equilibrium `μ_m * dB_dz0 + M_mass * g_grav = 0`,
    positive curvature of `|B|` (`k_r = μ_m * c_r > 0`, `k_z = μ_m * c_z > 0`) cancels the linear
    gradient against gravity and creates a strict 3D positive-definite quadratic restoring well
    `U_eff(dx, dy, z_0 + dz) - U_eff(0, 0, z_0) = k_r * (sq dx + sq dy) + k_z * sq dz > 0`
    for every non-zero displacement `(dx, dy, dz) ≠ (0, 0, 0)`. -/
theorem invented_m121_adiabatic_spin_stabilized_levitron_antiparallel_effective_potential_trap
    {mu_m B0 dB_dz0 cr cz M_mass g_grav z0 kr kz : F}
    (h_grad_balance : mu_m * dB_dz0 + M_mass * g_grav = 0)
    (hkr_def : kr = mu_m * cr) (hkz_def : kz = mu_m * cz)
    (hkr : (0 : F) < kr) (hkz : (0 : F) < kz) :
    (∀ dx dy dz : F,
      m121_levitronEffectivePotential mu_m
        (m121_levitronLocalFieldMag B0 dB_dz0 cr cz dx dy dz) M_mass g_grav (z0 + dz) -
      m121_levitronEffectivePotential mu_m
        (m121_levitronLocalFieldMag B0 dB_dz0 cr cz 0 0 0) M_mass g_grav z0 =
      m121_levitronQuadraticWell kr kz dx dy dz) ∧
    (∀ dx dy dz : F, (dx, dy, dz) ≠ ((0 : F), (0 : F), (0 : F)) →
      (0 : F) < m121_levitronQuadraticWell kr kz dx dy dz) := by
  constructor
  · intro dx dy dz
    unfold m121_levitronEffectivePotential m121_levitronLocalFieldMag m121_levitronQuadraticWell
    have h0 : B0 + dB_dz0 * 0 + cr * (sq 0 + sq 0) + cz * sq 0 = B0 := by
      unfold sq
      rw [mul_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero]
    rw [h0]
    have hexp :
        mu_m * (B0 + dB_dz0 * dz + cr * (sq dx + sq dy) + cz * sq dz) +
          M_mass * g_grav * (z0 + dz) =
        (mu_m * B0 + M_mass * g_grav * z0) +
          ((mu_m * dB_dz0 + M_mass * g_grav) * dz +
           ((mu_m * cr) * (sq dx + sq dy) + (mu_m * cz) * sq dz)) := by
      rw [mul_add mu_m (B0 + dB_dz0 * dz + cr * (sq dx + sq dy)) (cz * sq dz),
          mul_add mu_m (B0 + dB_dz0 * dz) (cr * (sq dx + sq dy)),
          mul_add mu_m B0 (dB_dz0 * dz),
          mul_add (M_mass * g_grav) z0 dz,
          ← mul_assoc mu_m dB_dz0 dz,
          ← mul_assoc mu_m cr (sq dx + sq dy),
          ← mul_assoc mu_m cz (sq dz),
          add_mul (mu_m * dB_dz0) (M_mass * g_grav) dz]
      calc ((mu_m * B0 + (mu_m * dB_dz0) * dz) + (mu_m * cr) * (sq dx + sq dy) +
              (mu_m * cz) * sq dz) +
            (M_mass * g_grav * z0 + (M_mass * g_grav) * dz)
        _ = ((mu_m * B0 + (mu_m * dB_dz0) * dz) +
              ((mu_m * cr) * (sq dx + sq dy) + (mu_m * cz) * sq dz)) +
            (M_mass * g_grav * z0 + (M_mass * g_grav) * dz) := by
            rw [add_assoc (mu_m * B0 + (mu_m * dB_dz0) * dz)]
        _ = ((mu_m * B0 + (mu_m * dB_dz0) * dz) +
              (M_mass * g_grav * z0 + (M_mass * g_grav) * dz)) +
            (((mu_m * cr) * (sq dx + sq dy) + (mu_m * cz) * sq dz)) := by
            rw [add_assoc (mu_m * B0 + (mu_m * dB_dz0) * dz),
                add_comm ((mu_m * cr) * (sq dx + sq dy) + (mu_m * cz) * sq dz),
                ← add_assoc (mu_m * B0 + (mu_m * dB_dz0) * dz)]
        _ = ((mu_m * B0 + M_mass * g_grav * z0) +
              ((mu_m * dB_dz0) * dz + (M_mass * g_grav) * dz)) +
            ((mu_m * cr) * (sq dx + sq dy) + (mu_m * cz) * sq dz) := by
            rw [add_add_add_comm (mu_m * B0) ((mu_m * dB_dz0) * dz) (M_mass * g_grav * z0) ((M_mass * g_grav) * dz)]
        _ = (mu_m * B0 + M_mass * g_grav * z0) +
              (((mu_m * dB_dz0) * dz + (M_mass * g_grav) * dz) +
               ((mu_m * cr) * (sq dx + sq dy) + (mu_m * cz) * sq dz)) :=
            add_assoc _ _ _
    rw [hexp, h_grad_balance, zero_mul, zero_add, ← hkr_def, ← hkz_def,
        add_comm (mu_m * B0 + M_mass * g_grav * z0), add_sub_cancel]
  · intro dx dy dz h_ne
    unfold m121_levitronQuadraticWell
    have h_r_nn : (0 : F) ≤ kr * (sq dx + sq dy) :=
      mul_nonneg (le_of_lt hkr) (add_nonneg (sq_nonneg dx) (sq_nonneg dy))
    have h_z_nn : (0 : F) ≤ kz * sq dz :=
      mul_nonneg (le_of_lt hkz) (sq_nonneg dz)
    cases OrderedField.lt_trichotomy dx 0 with
    | inl hdx_lt =>
      have hdx_ne : dx ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hdx_lt)
      have hr_pos : (0 : F) < kr * (sq dx + sq dy) :=
        OrderedField.mul_pos hkr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hdx_ne) (sq_nonneg dy))
      exact add_pos_of_pos_of_nonneg hr_pos h_z_nn
    | inr hdx_rest =>
      cases hdx_rest with
      | inr hdx_gt =>
        have hr_pos : (0 : F) < kr * (sq dx + sq dy) :=
          OrderedField.mul_pos hkr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hdx_gt)) (sq_nonneg dy))
        exact add_pos_of_pos_of_nonneg hr_pos h_z_nn
      | inl hdx0 =>
        cases OrderedField.lt_trichotomy dy 0 with
        | inl hdy_lt =>
          have hdy_ne : dy ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hdy_lt)
          have hr_pos : (0 : F) < kr * (sq dx + sq dy) :=
            OrderedField.mul_pos hkr (add_pos_of_nonneg_of_pos (sq_nonneg dx) (sq_pos_of_ne_zero hdy_ne))
          exact add_pos_of_pos_of_nonneg hr_pos h_z_nn
        | inr hdy_rest =>
          cases hdy_rest with
          | inr hdy_gt =>
            have hr_pos : (0 : F) < kr * (sq dx + sq dy) :=
              OrderedField.mul_pos hkr (add_pos_of_nonneg_of_pos (sq_nonneg dx) (sq_pos_of_ne_zero (ne_of_gt hdy_gt)))
            exact add_pos_of_pos_of_nonneg hr_pos h_z_nn
          | inl hdy0 =>
            cases OrderedField.lt_trichotomy dz 0 with
            | inl hdz_lt =>
              have hdz_ne : dz ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hdz_lt)
              have hz_pos : (0 : F) < kz * sq dz :=
                OrderedField.mul_pos hkz (sq_pos_of_ne_zero hdz_ne)
              exact add_pos_of_nonneg_of_pos h_r_nn hz_pos
            | inr hdz_rest =>
              cases hdz_rest with
              | inr hdz_gt =>
                have hz_pos : (0 : F) < kz * sq dz :=
                  OrderedField.mul_pos hkz (sq_pos_of_ne_zero (ne_of_gt hdz_gt))
                exact add_pos_of_nonneg_of_pos h_r_nn hz_pos
              | inl hdz0 =>
                have h_zero_triple : (dx, dy, dz) = ((0 : F), (0 : F), (0 : F)) := by
                  rw [hdx0, hdy0, hdz0]
                exact False.elim (h_ne h_zero_triple)

/-- Constructive midpoint witness `(a + b) / 2` strictly separating any `a < b` in `OrderedField F`. -/
theorem m121_midpoint_strict_bounds {a b : F} (hab : a < b) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have h_half_pos : (0 : F) < (b - a) / 2 := div_pos (sub_pos_of_lt hab) two_pos
  have h_low_id : (a + b) / 2 - a = (b - a) / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    have ha2 : a * (2 : F) = a + a := by
      show a * ((1 : F) + 1) = a + a
      rw [mul_add, mul_one]
    rw [ha2, ← sub_add_sub_comm a a b a, sub_self, zero_add]
  have h_high_id : b - (a + b) / 2 = (b - a) / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    have hb2 : b * (2 : F) = b + b := by
      show b * ((1 : F) + 1) = b + b
      rw [mul_add, mul_one]
    rw [hb2, ← sub_add_sub_comm b a b b, sub_self, add_zero]
  constructor
  · apply lt_of_sub_pos
    rw [h_low_id]
    exact h_half_pos
  · apply lt_of_sub_pos
    rw [h_high_id]
    exact h_half_pos

/-- Strict monotonicity of `sq` on `[0, ∞)`: `0 ≤ a → a < b → sq a < sq b`. -/
private theorem m121_sq_strict_mono_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a < b) :
    sq a < sq b := by
  apply lt_of_sub_pos
  rw [m121_sq_sub_sq b a]
  have hb_pos : (0 : F) < b := by
    cases (le_iff_lt_or_eq 0 a).mp ha with
    | inl ha_pos => exact OrderedField.lt_trans ha_pos hab
    | inr ha0 =>
      rw [← ha0] at hab
      exact hab
  exact OrderedField.mul_pos (sub_pos_of_lt hab) (add_pos_of_pos_of_nonneg hb_pos ha)

/-- **Flagship Theorem 6 (`invented_m121_levitron_gyroscopic_spin_speed_lower_and_upper_stability_window`)**:
    Dual gyroscopic `Levitron` spin-speed stability theorem:
    1. Any valid spin speed `Omega` satisfying `Omega_min_sq < sq Omega ∧ sq Omega < Omega_max_sq`
       (fast enough to prevent spin-axis flip `Omega_min_sq < sq Omega`, slow enough for adiabatic Larmor
       field-line tracking `sq Omega < Omega_max_sq`) forces `Omega_min_sq < Omega_max_sq` (so the window
       collapses whenever `Omega_max_sq ≤ Omega_min_sq`) and `Omega ≠ 0` when `0 ≤ Omega_min_sq`;
    2. Whenever `0 < Omega_min_sq < Omega_max_sq`, the midpoint squared spin rate
       `Omega_sq_mid = (Omega_min_sq + Omega_max_sq) / 2` witnesses a strictly positive non-empty
       squared-frequency operating interval `0 < Omega_sq_mid ∧ Omega_min_sq < Omega_sq_mid ∧ Omega_sq_mid < Omega_max_sq`;
    3. Whenever `0 < Omega_min < Omega_max`, the explicit midpoint spin speed `Omega_mid = (Omega_min + Omega_max) / 2`
       directly satisfies the two-sided `sq Omega` window `sq Omega_min < sq Omega_mid ∧ sq Omega_mid < sq Omega_max`. -/
theorem invented_m121_levitron_gyroscopic_spin_speed_lower_and_upper_stability_window :
    (∀ {Omega_min_sq Omega_max_sq Omega : F},
      (0 : F) ≤ Omega_min_sq →
      m121_inLevitronSpinSqWindow Omega_min_sq Omega_max_sq Omega →
      Omega_min_sq < Omega_max_sq ∧ Omega ≠ 0) ∧
    (∀ {Omega_min_sq Omega_max_sq : F},
      (0 : F) < Omega_min_sq → Omega_min_sq < Omega_max_sq →
      let Omega_sq_mid := (Omega_min_sq + Omega_max_sq) / 2
      (0 : F) < Omega_sq_mid ∧ Omega_min_sq < Omega_sq_mid ∧ Omega_sq_mid < Omega_max_sq) ∧
    (∀ {Omega_min Omega_max : F},
      (0 : F) < Omega_min → Omega_min < Omega_max →
      m121_inLevitronSpinSqWindow (sq Omega_min) (sq Omega_max) ((Omega_min + Omega_max) / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Omega_min_sq Omega_max_sq Omega h_nn h_win
    constructor
    · exact OrderedField.lt_trans h_win.1 h_win.2
    · intro h0
      have h_sq0 : sq Omega = 0 := by
        unfold sq
        rw [h0, mul_zero]
      have h_pos : (0 : F) < sq Omega := by
        cases (le_iff_lt_or_eq 0 Omega_min_sq).mp h_nn with
        | inl hpos => exact OrderedField.lt_trans hpos h_win.1
        | inr heq =>
          rw [← heq] at h_win
          exact h_win.1
      rw [h_sq0] at h_pos
      exact OrderedField.lt_irrefl 0 h_pos
  · intro Omega_min_sq Omega_max_sq h_pos h_lt
    have h_mid := m121_midpoint_strict_bounds h_lt
    exact ⟨OrderedField.lt_trans h_pos h_mid.1, h_mid.1, h_mid.2⟩
  · intro Omega_min Omega_max h_pos h_lt
    unfold m121_inLevitronSpinSqWindow
    have h_mid := m121_midpoint_strict_bounds h_lt
    have h_mid_pos : (0 : F) < (Omega_min + Omega_max) / 2 :=
      OrderedField.lt_trans h_pos h_mid.1
    exact ⟨m121_sq_strict_mono_nonneg (le_of_lt h_pos) h_mid.1,
           m121_sq_strict_mono_nonneg (le_of_lt h_mid_pos) h_mid.2⟩

/-! ### Part 5: Passive Halbach `Inductrack` Speed-Growing Lift-to-Drag & High-Speed Drag Reduction -/

/-- Inductrack electromagnetic lift force `F_lift = F_0 * (w * L)² / (R² + (w * L)²)`. -/
def m121_inductrackLift (F_0 R w L : F) : F :=
  (F_0 * sq (w * L)) / (sq R + sq (w * L))

/-- Inductrack electromagnetic drag force `F_drag = F_0 * (R * (w * L)) / (R² + (w * L)²)`. -/
def m121_inductrackDrag (F_0 R w L : F) : F :=
  (F_0 * (R * (w * L))) / (sq R + sq (w * L))

/-- Inductrack high-speed superconducting-limit asymptotic lift `F_0 = (k * Φ_rms²) / L`. -/
def m121_inductrackAsymptoticLift (k Phi_rms L : F) : F :=
  (k * sq Phi_rms) / L

/-- Inductrack inductive crossover speed `v_c = R / (k * L)` where `F_lift = F_drag = F_0 / 2`. -/
def m121_inductrackTransitionSpeed (R k L : F) : F :=
  R / (k * L)

/-- Resistive in-phase RMS track loop current phasor component `I_re = ((w * Φ_rms) * R) / (R² + (w * L)²)`. -/
def m121_inductrackInPhaseCurrent (Phi_rms R w L : F) : F :=
  ((w * Phi_rms) * R) / (sq R + sq (w * L))

/-- Inductive quadrature RMS track loop current phasor component `I_im = -(((w * Φ_rms) * (w * L)) / (R² + (w * L)²))`. -/
def m121_inductrackQuadCurrent (Phi_rms R w L : F) : F :=
  -(((w * Phi_rms) * (w * L)) / (sq R + sq (w * L)))

/-- Exact asymptotic lift deficit: `F_0 - F_lift = (F_0 * R²) / (R² + (w * L)²)`. -/
theorem m121_inductrack_lift_asymptotic_deficit_identity
    (F_0 : F) {R w L : F} (hZ : sq R + sq (w * L) ≠ 0) :
    F_0 - m121_inductrackLift F_0 R w L = (F_0 * sq R) / (sq R + sq (w * L)) := by
  unfold m121_inductrackLift
  apply eq_of_mul_right_cancel hZ
  rw [sub_mul, div_mul_cancel _ hZ, div_mul_cancel _ hZ,
      mul_add F_0 (sq R) (sq (w * L)), add_sub_cancel]

/-- **Flagship Theorem 7 (`invented_m121_inductrack_passive_lr_loop_lift_and_drag_lorentz_decomposition`)**:
    Moving a spatial-wavenumber-`k` (`ω = k v`) Halbach permanent-magnet array at speed `v > 0` over
    an unpowered passive shorted `L-R` track loop (`R > 0`, `L > 0`, `F_0 > 0`) induces current
    resolving into strictly positive electromagnetic lift `0 < F_lift < F_0` and strictly positive
    electromagnetic drag `0 < F_drag`. -/
theorem invented_m121_inductrack_passive_lr_loop_lift_and_drag_lorentz_decomposition
    {F_0 k v R L : F}
    (hF0 : (0 : F) < F_0) (hk : (0 : F) < k) (hv : (0 : F) < v)
    (hR : (0 : F) < R) (hL : (0 : F) < L) :
    let w := k * v
    (0 : F) < m121_inductrackLift F_0 R w L ∧
    m121_inductrackLift F_0 R w L < F_0 ∧
    (0 : F) < m121_inductrackDrag F_0 R w L := by
  let w : F := k * v
  have hw : (0 : F) < w := OrderedField.mul_pos hk hv
  have hwL : (0 : F) < w * L := OrderedField.mul_pos hw hL
  have hR_sq : (0 : F) < sq R := sq_pos_of_ne_zero (ne_of_gt hR)
  have hwL_sq : (0 : F) < sq (w * L) := sq_pos_of_ne_zero (ne_of_gt hwL)
  have hZ : (0 : F) < sq R + sq (w * L) := add_pos hR_sq hwL_sq
  refine ⟨?_, ?_, ?_⟩
  · unfold m121_inductrackLift
    exact div_pos (OrderedField.mul_pos hF0 hwL_sq) hZ
  · apply lt_of_sub_pos
    rw [m121_inductrack_lift_asymptotic_deficit_identity F_0 (ne_of_gt hZ)]
    exact div_pos (OrderedField.mul_pos hF0 hR_sq) hZ
  · unfold m121_inductrackDrag
    exact div_pos (OrderedField.mul_pos hF0 (OrderedField.mul_pos hR hwL)) hZ

/-- **Flagship Theorem 8 (`invented_m121_inductrack_lift_to_drag_ratio_unbounded_linear_velocity_growth`)**:
    In an Inductrack passive Halbach EDS track (`F_0 > 0, k > 0, R > 0, L > 0`), the lift-to-drag ratio
    satisfies `F_lift / F_drag = ((k * L) / R) * v` for all `v > 0` — growing strictly monotonically
    and linearly without bound as vehicle speed `v` increases, and exceeding `1` (`F_drag < F_lift`)
    for every speed above the transition threshold `v_c = R / (k * L)`. -/
theorem invented_m121_inductrack_lift_to_drag_ratio_unbounded_linear_velocity_growth
    {F_0 k R L : F}
    (hF0 : (0 : F) < F_0) (hk : (0 : F) < k) (hR : (0 : F) < R) (hL : (0 : F) < L) :
    (∀ {v : F}, (0 : F) < v →
      m121_inductrackLift F_0 R (k * v) L / m121_inductrackDrag F_0 R (k * v) L =
        ((k * L) / R) * v) ∧
    (∀ {v1 v2 : F}, (0 : F) < v1 → v1 < v2 →
      m121_inductrackLift F_0 R (k * v1) L / m121_inductrackDrag F_0 R (k * v1) L <
        m121_inductrackLift F_0 R (k * v2) L / m121_inductrackDrag F_0 R (k * v2) L) ∧
    (∀ {v : F}, m121_inductrackTransitionSpeed R k L < v →
      (1 : F) < m121_inductrackLift F_0 R (k * v) L / m121_inductrackDrag F_0 R (k * v) L ∧
      m121_inductrackDrag F_0 R (k * v) L < m121_inductrackLift F_0 R (k * v) L) := by
  have hkL : (0 : F) < k * L := OrderedField.mul_pos hk hL
  have h_slope_pos : (0 : F) < (k * L) / R := div_pos hkL hR
  have h_ratio : ∀ {v : F}, (0 : F) < v →
      m121_inductrackLift F_0 R (k * v) L / m121_inductrackDrag F_0 R (k * v) L =
        ((k * L) / R) * v := by
    intro v hv
    unfold m121_inductrackLift m121_inductrackDrag
    let w : F := k * v
    have hwL : (0 : F) < w * L := OrderedField.mul_pos (OrderedField.mul_pos hk hv) hL
    have hZ : (0 : F) < sq R + sq (w * L) :=
      add_pos (sq_pos_of_ne_zero (ne_of_gt hR)) (sq_pos_of_ne_zero (ne_of_gt hwL))
    have h_drag_num : (0 : F) < F_0 * (R * (w * L)) :=
      OrderedField.mul_pos hF0 (OrderedField.mul_pos hR hwL)
    rw [m121_div_div_cancel_common (F_0 * sq (w * L)) (ne_of_gt h_drag_num) (ne_of_gt hZ)]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h_drag_num)).mpr
    have h_R_cancel : R * (((k * L) / R) * v) = w * L := by
      calc R * (((k * L) / R) * v)
        _ = (R * ((k * L) / R)) * v := (mul_assoc R ((k * L) / R) v).symm
        _ = (k * L) * v := by rw [mul_div_cancel_left (k * L) (ne_of_gt hR)]
        _ = (L * k) * v := by rw [mul_comm k L]
        _ = L * (k * v) := mul_assoc L k v
        _ = (k * v) * L := mul_comm L (k * v)
    calc (F_0 * (R * (w * L))) * (((k * L) / R) * v)
      _ = F_0 * ((R * (w * L)) * (((k * L) / R) * v)) := mul_assoc F_0 _ _
      _ = F_0 * (((w * L) * R) * (((k * L) / R) * v)) := by rw [mul_comm R (w * L)]
      _ = F_0 * ((w * L) * (R * (((k * L) / R) * v))) := by rw [mul_assoc (w * L) R _]
      _ = F_0 * ((w * L) * (w * L)) := by rw [h_R_cancel]
      _ = F_0 * sq (w * L) := rfl
  refine ⟨h_ratio, ?_, ?_⟩
  · intro v1 v2 hv1 hlt
    have hv2 : (0 : F) < v2 := OrderedField.lt_trans hv1 hlt
    rw [h_ratio hv1, h_ratio hv2]
    exact mul_lt_mul_of_pos_left hlt h_slope_pos
  · intro v hv_gt
    unfold m121_inductrackTransitionSpeed at hv_gt
    have hvc_pos : (0 : F) < R / (k * L) := div_pos hR hkL
    have hv : (0 : F) < v := OrderedField.lt_trans hvc_pos hv_gt
    have h_prod_one : ((k * L) / R) * (R / (k * L)) = 1 := by
      calc ((k * L) / R) * (R / (k * L))
        _ = (((k * L) * inv R) * (R * inv (k * L))) := by rw [div_eq_mul_inv, div_eq_mul_inv]
        _ = ((k * L) * inv R) * (inv (k * L) * R) := by rw [mul_comm R (inv (k * L))]
        _ = ((k * L) * inv (k * L)) * (inv R * R) := mul_mul_mul_comm (k * L) (inv R) (inv (k * L)) R
        _ = 1 * 1 := by rw [mul_inv_cancel (ne_of_gt hkL), inv_mul_cancel (ne_of_gt hR)]
        _ = 1 := mul_one 1
    have h_gt_one : (1 : F) < ((k * L) / R) * v := by
      rw [← h_prod_one]
      exact mul_lt_mul_of_pos_left hv_gt h_slope_pos
    rw [h_ratio hv]
    constructor
    · exact h_gt_one
    · have h_decomp :=
        invented_m121_inductrack_passive_lr_loop_lift_and_drag_lorentz_decomposition hF0 hk hv hR hL
      have h_drag_pos : (0 : F) < m121_inductrackDrag F_0 R (k * v) L := h_decomp.2.2
      rw [← h_ratio hv] at h_gt_one
      have h_mul := mul_lt_mul_of_pos_right h_gt_one h_drag_pos
      rw [one_mul, div_mul_cancel _ (ne_of_gt h_drag_pos)] at h_mul
      exact h_mul

/-- Global upper bound on Inductrack electromagnetic drag: `F_drag ≤ F_0 / 2` across all speeds,
    attaining its maximum `F_0 / 2` precisely at the inductive crossover `w * L = R`. -/
theorem m121_inductrack_peak_drag_bounded_by_half_asymptotic_lift
    {F_0 R w L : F}
    (hF0 : (0 : F) < F_0) (hR : (0 : F) < R) (hw : (0 : F) < w) (hL : (0 : F) < L) :
    m121_inductrackDrag F_0 R w L ≤ F_0 / 2 := by
  unfold m121_inductrackDrag
  let X : F := w * L
  have hX : (0 : F) < X := OrderedField.mul_pos hw hL
  have hZ : (0 : F) < sq R + sq X :=
    add_pos (sq_pos_of_ne_zero (ne_of_gt hR)) (sq_pos_of_ne_zero (ne_of_gt hX))
  have h2Z : (0 : F) < (2 : F) * (sq R + sq X) := OrderedField.mul_pos two_pos hZ
  apply hyst_sub_nonneg_iff.mp
  have h_scaled :
      ((F_0 / 2 - (F_0 * (R * X)) / (sq R + sq X)) * ((2 : F) * (sq R + sq X))) =
      F_0 * sq (R - X) := by
    have h_t1 : (F_0 / 2) * ((2 : F) * (sq R + sq X)) = F_0 * (sq R + sq X) := by
      rw [← mul_assoc (F_0 / 2) 2 (sq R + sq X), div_mul_cancel F_0 two_ne_zero]
    have h_t2 :
        ((F_0 * (R * X)) / (sq R + sq X)) * ((2 : F) * (sq R + sq X)) =
        F_0 * (R * X + R * X) := by
      have h2_rx : (R * X) * (2 : F) = R * X + R * X := by
        show (R * X) * ((1 : F) + 1) = R * X + R * X
        rw [mul_add, mul_one]
      calc ((F_0 * (R * X)) / (sq R + sq X)) * ((2 : F) * (sq R + sq X))
        _ = ((F_0 * (R * X)) / (sq R + sq X)) * ((sq R + sq X) * 2) := by
            rw [mul_comm (2 : F) (sq R + sq X)]
        _ = (((F_0 * (R * X)) / (sq R + sq X)) * (sq R + sq X)) * 2 :=
            (mul_assoc _ (sq R + sq X) 2).symm
        _ = (F_0 * (R * X)) * 2 := by rw [div_mul_cancel _ (ne_of_gt hZ)]
        _ = F_0 * ((R * X) * 2) := mul_assoc F_0 (R * X) 2
        _ = F_0 * (R * X + R * X) := by rw [h2_rx]
    have h_sq_diff : (sq R + sq X) - (R * X + R * X) = sq (R - X) := by
      unfold sq
      calc (R * R + X * X) - (R * X + R * X)
        _ = (R * R - R * X) + (X * X - R * X) :=
            (sub_add_sub_comm (R * R) (R * X) (X * X) (R * X)).symm
        _ = (R * R - X * R) + (X * X - R * X) := by rw [mul_comm R X]
        _ = (R - X) * R + (R - X) * (-X) := by
            rw [← sub_mul R X R, mul_neg (R - X) X, sub_mul R X X, neg_sub (R * X) (X * X)]
        _ = (R - X) * (R - X) := by rw [← mul_add (R - X) R (-X), ← sub_eq_add_neg R X]
    rw [sub_mul, h_t1, h_t2, ← mul_sub F_0 (sq R + sq X) (R * X + R * X), h_sq_diff]
  have h_nn_scaled :
      (0 : F) ≤ (F_0 / 2 - (F_0 * (R * X)) / (sq R + sq X)) * ((2 : F) * (sq R + sq X)) := by
    rw [h_scaled]
    exact mul_nonneg (le_of_lt hF0) (sq_nonneg (R - X))
  have h_unscale := mul_nonneg h_nn_scaled (le_of_lt (inv_pos h2Z))
  rw [mul_assoc, mul_inv_cancel (ne_of_gt h2Z), mul_one] at h_unscale
  exact h_unscale

/-- **Flagship Theorem 9 (`invented_m121_inductrack_counterintuitive_high_speed_drag_reduction_paradox`)**:
    Inductrack high-speed drag-reduction paradox: for any two speeds above the inductive crossover
    threshold `R / (k * L) < v1 < v2` (`ω L > R`), **electromagnetic drag `F_drag(v)` strictly DECREASES
    as vehicle speed increases (`F_drag(v2) < F_drag(v1)`)**, while **electromagnetic lift `F_lift(v)`
    simultaneously strictly INCREASES (`F_lift(v1) < F_lift(v2) < F_0`)** toward the zero-loss
    superconducting asymptote `F_0`. -/
theorem invented_m121_inductrack_counterintuitive_high_speed_drag_reduction_paradox
    {F_0 k R L v1 v2 : F}
    (hF0 : (0 : F) < F_0) (hk : (0 : F) < k) (hR : (0 : F) < R) (hL : (0 : F) < L)
    (hv1_above_vc : R / (k * L) < v1) (hv12 : v1 < v2) :
    m121_inductrackDrag F_0 R (k * v2) L < m121_inductrackDrag F_0 R (k * v1) L ∧
    m121_inductrackLift F_0 R (k * v1) L < m121_inductrackLift F_0 R (k * v2) L ∧
    m121_inductrackLift F_0 R (k * v2) L < F_0 := by
  have hkL : (0 : F) < k * L := OrderedField.mul_pos hk hL
  have hv1 : (0 : F) < v1 := OrderedField.lt_trans (div_pos hR hkL) hv1_above_vc
  have hv2 : (0 : F) < v2 := OrderedField.lt_trans hv1 hv12
  let x1 : F := (k * v1) * L
  let x2 : F := (k * v2) * L
  have hx1_eq : (k * L) * v1 = x1 := by
    calc (k * L) * v1
      _ = (L * k) * v1 := by rw [mul_comm k L]
      _ = L * (k * v1) := mul_assoc L k v1
      _ = (k * v1) * L := mul_comm L (k * v1)
  have hR_lt_x1 : R < x1 := by
    have hm := mul_lt_mul_of_pos_left hv1_above_vc hkL
    rw [mul_div_cancel_left R (ne_of_gt hkL), hx1_eq] at hm
    exact hm
  have hx1_lt_x2 : x1 < x2 :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hv12 hk) hL
  have hx1_pos : (0 : F) < x1 := OrderedField.lt_trans hR hR_lt_x1
  have hx2_pos : (0 : F) < x2 := OrderedField.lt_trans hx1_pos hx1_lt_x2
  have hR_sq_pos : (0 : F) < sq R := sq_pos_of_ne_zero (ne_of_gt hR)
  have hZ1 : (0 : F) < sq R + sq x1 := add_pos hR_sq_pos (sq_pos_of_ne_zero (ne_of_gt hx1_pos))
  have hZ2 : (0 : F) < sq R + sq x2 := add_pos hR_sq_pos (sq_pos_of_ne_zero (ne_of_gt hx2_pos))
  refine ⟨?_, ?_, ?_⟩
  · unfold m121_inductrackDrag
    apply (m121_div_lt_div_iff_mul_lt_mul hZ2 hZ1).mpr
    have hF0R : (0 : F) < F_0 * R := OrderedField.mul_pos hF0 hR
    have h_core : x2 * (sq R + sq x1) < x1 * (sq R + sq x2) := by
      apply lt_of_sub_pos
      have h_factor :
          x1 * (sq R + sq x2) - x2 * (sq R + sq x1) =
          (x1 * x2 - sq R) * (x2 - x1) := by
        unfold sq
        calc x1 * (R * R + x2 * x2) - x2 * (R * R + x1 * x1)
          _ = (x1 * (R * R) + x1 * (x2 * x2)) - (x2 * (R * R) + x2 * (x1 * x1)) := by
              rw [mul_add, mul_add]
          _ = (x1 * (x2 * x2) + x1 * (R * R)) - (x2 * (x1 * x1) + x2 * (R * R)) := by
              rw [add_comm (x1 * (R * R)) (x1 * (x2 * x2)),
                  add_comm (x2 * (R * R)) (x2 * (x1 * x1))]
          _ = (x1 * (x2 * x2) - x2 * (x1 * x1)) + (x1 * (R * R) - x2 * (R * R)) :=
              (sub_add_sub_comm _ _ _ _).symm
          _ = ((x1 * x2) * x2 - (x1 * x2) * x1) + (x1 - x2) * (R * R) := by
              rw [← mul_assoc x1 x2 x2, ← mul_assoc x2 x1 x1, mul_comm x2 x1,
                  ← sub_mul x1 x2 (R * R)]
          _ = (x1 * x2) * (x2 - x1) - (R * R) * (x2 - x1) := by
              rw [← mul_sub (x1 * x2) x2 x1, ← neg_sub x2 x1, neg_mul,
                  mul_comm (x2 - x1) (R * R), ← sub_eq_add_neg]
          _ = (x1 * x2 - R * R) * (x2 - x1) := (sub_mul (x1 * x2) (R * R) (x2 - x1)).symm
      rw [h_factor]
      have h_sqR_lt_x1x2 : sq R < x1 * x2 := by
        unfold sq
        exact OrderedField.lt_trans
          (mul_lt_mul_of_pos_right hR_lt_x1 hR)
          (mul_lt_mul_of_pos_left (OrderedField.lt_trans hR_lt_x1 hx1_lt_x2) hx1_pos)
      exact OrderedField.mul_pos (sub_pos_of_lt h_sqR_lt_x1x2) (sub_pos_of_lt hx1_lt_x2)
    have h_scaled := mul_lt_mul_of_pos_left h_core hF0R
    have hl : (F_0 * R) * (x2 * (sq R + sq x1)) = (F_0 * (R * x2)) * (sq R + sq x1) := by
      rw [← mul_assoc (F_0 * R) x2 (sq R + sq x1), mul_assoc F_0 R x2]
    have hr : (F_0 * R) * (x1 * (sq R + sq x2)) = (F_0 * (R * x1)) * (sq R + sq x2) := by
      rw [← mul_assoc (F_0 * R) x1 (sq R + sq x2), mul_assoc F_0 R x1]
    rw [hl, hr] at h_scaled
    exact h_scaled
  · unfold m121_inductrackLift
    apply (m121_div_lt_div_iff_mul_lt_mul hZ1 hZ2).mpr
    have h_core : sq x1 * (sq R + sq x2) < sq x2 * (sq R + sq x1) := by
      apply lt_of_sub_pos
      have h_factor :
          sq x2 * (sq R + sq x1) - sq x1 * (sq R + sq x2) =
          (sq x2 - sq x1) * sq R := by
        rw [mul_add (sq x2) (sq R) (sq x1), mul_add (sq x1) (sq R) (sq x2),
            mul_comm (sq x1) (sq x2), ← sub_add_sub_comm, sub_self, add_zero, ← sub_mul]
      rw [h_factor]
      exact OrderedField.mul_pos
        (sub_pos_of_lt (m121_sq_strict_mono_nonneg (le_of_lt hx1_pos) hx1_lt_x2))
        hR_sq_pos
    have h_scaled := mul_lt_mul_of_pos_left h_core hF0
    rw [← mul_assoc F_0 (sq x1) (sq R + sq x2), ← mul_assoc F_0 (sq x2) (sq R + sq x1)] at h_scaled
    exact h_scaled
  · exact (invented_m121_inductrack_passive_lr_loop_lift_and_drag_lorentz_decomposition hF0 hk hv2 hR hL).2.1

/-- Phasor RMS current squared identity (`I_rms² = I_re² + I_im² = (w Φ_rms)² / (R² + (w L)²)`),
    requiring zero square-root extraction over `OrderedField F`. -/
theorem m121_inductrack_phasor_rms_current_sq_identity
    (Phi_rms w L : F) {R : F} (hZ : sq R + sq (w * L) ≠ 0) :
    sq (m121_inductrackInPhaseCurrent Phi_rms R w L) +
      sq (m121_inductrackQuadCurrent Phi_rms R w L) =
    sq (w * Phi_rms) / (sq R + sq (w * L)) := by
  unfold m121_inductrackInPhaseCurrent m121_inductrackQuadCurrent
  let E : F := w * Phi_rms
  let X : F := w * L
  let Z2 : F := sq R + sq X
  have hZ_sq_ne : Z2 * Z2 ≠ 0 := mul_ne_zero hZ hZ
  apply eq_of_mul_right_cancel hZ_sq_ne
  have h_neg_sq : sq (-((E * X) / Z2)) = sq ((E * X) / Z2) := by
    unfold sq
    exact neg_mul_neg _ _
  rw [h_neg_sq, add_mul]
  have h_q1 : sq ((E * R) / Z2) * (Z2 * Z2) = sq E * sq R := by
    unfold sq
    calc (((E * R) / Z2) * ((E * R) / Z2)) * (Z2 * Z2)
      _ = (((E * R) / Z2) * Z2) * (((E * R) / Z2) * Z2) := mul_mul_mul_comm _ _ Z2 Z2
      _ = (E * R) * (E * R) := by rw [div_mul_cancel _ hZ]
      _ = (E * E) * (R * R) := mul_mul_mul_comm E R E R
  have h_q2 : sq ((E * X) / Z2) * (Z2 * Z2) = sq E * sq X := by
    unfold sq
    calc (((E * X) / Z2) * ((E * X) / Z2)) * (Z2 * Z2)
      _ = (((E * X) / Z2) * Z2) * (((E * X) / Z2) * Z2) := mul_mul_mul_comm _ _ Z2 Z2
      _ = (E * X) * (E * X) := by rw [div_mul_cancel _ hZ]
      _ = (E * E) * (X * X) := mul_mul_mul_comm E X E X
  have h_rhs : (sq E / Z2) * (Z2 * Z2) = sq E * Z2 := by
    rw [← mul_assoc (sq E / Z2) Z2 Z2, div_mul_cancel (sq E) hZ]
  rw [h_q1, h_q2, ← mul_add (sq E) (sq R) (sq X), h_rhs]

/-- **Flagship Theorem 10 (`invented_m121_inductrack_first_law_mechanical_drag_power_equals_track_joule_heat`)**:
    First-Law electromechanical energy conservation for Inductrack levitation: with
    `F_0 = (k * Φ_rms²) / L` (`L ≠ 0`, `R² + (k v L)² ≠ 0`), mechanical drag power `P_mech = v * F_drag`
    equals passive track Joule heating `(I_re² + I_im²) * R` (and `I_rms² * R` for any `I_rms` satisfying
    `I_rms² = (k v Φ_rms)² / (R² + (k v L)²)`), while steady cruising lift (`vz = 0`) consumes
    `0 * F_lift = 0` net mechanical power. -/
theorem invented_m121_inductrack_first_law_mechanical_drag_power_equals_track_joule_heat
    (k v Phi_rms R : F) {L : F}
    (hL : L ≠ 0) (hZ : sq R + sq ((k * v) * L) ≠ 0) :
    let F_0 := m121_inductrackAsymptoticLift k Phi_rms L
    let F_lift := m121_inductrackLift F_0 R (k * v) L
    let F_drag := m121_inductrackDrag F_0 R (k * v) L
    let I_re := m121_inductrackInPhaseCurrent Phi_rms R (k * v) L
    let I_im := m121_inductrackQuadCurrent Phi_rms R (k * v) L
    v * F_drag = (sq I_re + sq I_im) * R ∧
    (0 : F) * F_lift = 0 ∧
    (∀ I_rms : F,
      sq I_rms = sq ((k * v) * Phi_rms) / (sq R + sq ((k * v) * L)) →
      v * F_drag + (0 : F) * F_lift = sq I_rms * R) := by
  let w : F := k * v
  let Z2 : F := sq R + sq (w * L)
  have h_power :
      v * m121_inductrackDrag (m121_inductrackAsymptoticLift k Phi_rms L) R w L =
      (sq (w * Phi_rms) / Z2) * R := by
    unfold m121_inductrackDrag m121_inductrackAsymptoticLift
    have h_num_L :
        ((k * sq Phi_rms) / L) * (R * (w * L)) = (k * sq Phi_rms) * (R * w) := by
      calc ((k * sq Phi_rms) / L) * (R * (w * L))
        _ = ((k * sq Phi_rms) / L) * ((R * w) * L) := by rw [mul_assoc R w L]
        _ = ((k * sq Phi_rms) / L) * (L * (R * w)) := by rw [mul_comm (R * w) L]
        _ = (((k * sq Phi_rms) / L) * L) * (R * w) := (mul_assoc _ L (R * w)).symm
        _ = (k * sq Phi_rms) * (R * w) := by rw [div_mul_cancel _ hL]
    have h_v_num :
        v * ((k * sq Phi_rms) * (R * w)) = sq (w * Phi_rms) * R := by
      calc v * ((k * sq Phi_rms) * (R * w))
        _ = (v * (k * sq Phi_rms)) * (R * w) := (mul_assoc v (k * sq Phi_rms) (R * w)).symm
        _ = ((v * k) * sq Phi_rms) * (R * w) := by rw [← mul_assoc v k (sq Phi_rms)]
        _ = (w * sq Phi_rms) * (w * R) := by rw [mul_comm v k, mul_comm R w]
        _ = ((w * sq Phi_rms) * w) * R := (mul_assoc (w * sq Phi_rms) w R).symm
        _ = ((w * w) * sq Phi_rms) * R := by
            rw [mul_assoc w (sq Phi_rms) w, mul_comm (sq Phi_rms) w, ← mul_assoc w w (sq Phi_rms)]
        _ = (sq w * sq Phi_rms) * R := rfl
        _ = sq (w * Phi_rms) * R := by rw [← m121_sq_mul w Phi_rms]
    rw [h_num_L, div_eq_mul_inv, ← mul_assoc v ((k * sq Phi_rms) * (R * w)) (inv Z2),
        h_v_num, mul_assoc (sq (w * Phi_rms)) R (inv Z2), mul_comm R (inv Z2),
        ← mul_assoc (sq (w * Phi_rms)) (inv Z2) R, ← div_eq_mul_inv (sq (w * Phi_rms)) Z2]
  refine ⟨?_, zero_mul _, ?_⟩
  · rw [m121_inductrack_phasor_rms_current_sq_identity Phi_rms w L hZ]
    exact h_power
  · intro I_rms hI
    rw [zero_mul, add_zero, h_power, ← hI]

/-! ### Part 6: Figure-Eight Null-Flux EDS Track Coil & Universal Rational Witness -/

/-- Induced EMF amplitude `V_emf(z) = w * (g_nf * (z - z_0))` in a figure-eight null-flux coil. -/
def m121_nullFluxEmf (g_nf w z z0 : F) : F :=
  w * (g_nf * (z - z0))

/-- Electrodynamic drag force `F_drag_nf(z)` of a figure-eight null-flux coil around symmetry plane `z_0`. -/
def m121_nullFluxDrag (g_nf R k v L z z0 : F) : F :=
  (((k * sq g_nf) * (R * ((k * v) * L))) / (sq R + sq ((k * v) * L))) * sq (z - z0)

/-- Vertical electrodynamic restoring stiffness `K_nf = ((g_nf² / L) * (w * L)²) / (R² + (w * L)²)`
    of a figure-eight null-flux coil. -/
def m121_nullFluxStiffness (g_nf R w L : F) : F :=
  ((sq g_nf / L) * sq (w * L)) / (sq R + sq (w * L))

/-- Vertical restoring lift force `F_lift_nf(dz) = -K_nf * dz` opposing vertical offset `dz = z - z_0`. -/
def m121_nullFluxRestoringForce (g_nf R w L dz : F) : F :=
  -(m121_nullFluxStiffness g_nf R w L * dz)

/-- **Flagship Theorem 11 (`invented_m121_electrodynamic_null_flux_figure_eight_coil_zero_equilibrium_drag`)**:
    Powell-Danby figure-eight null-flux electrodynamic suspension theorem: at the magnetic symmetry
    plane `z = z_0`, both induced EMF and electromagnetic drag vanish identically (`V_emf(z_0) = 0`,
    `F_drag(z_0) = 0`), while any vertical displacement `dz ≠ 0` experiences a linear restoring lift
    force `F_restore(dz) = -K_nf * dz` with strictly positive vertical stiffness `0 < K_nf` and strictly
    restoring mechanical work (`dz * F_restore(dz) < 0`, equivalently `0 < K_nf * sq dz`). -/
theorem invented_m121_electrodynamic_null_flux_figure_eight_coil_zero_equilibrium_drag
    {g_nf R k v L : F} (z0 : F)
    (hgnf : g_nf ≠ 0) (hR : (0 : F) < R) (hk : (0 : F) < k)
    (hv : (0 : F) < v) (hL : (0 : F) < L) :
    let w := k * v
    m121_nullFluxEmf g_nf w z0 z0 = 0 ∧
    m121_nullFluxDrag g_nf R k v L z0 z0 = 0 ∧
    (0 : F) < m121_nullFluxStiffness g_nf R w L ∧
    (∀ dz : F,
      m121_nullFluxRestoringForce g_nf R w L dz =
        -(m121_nullFluxStiffness g_nf R w L) * dz) ∧
    (∀ dz : F, dz ≠ 0 →
      (0 : F) < m121_nullFluxStiffness g_nf R w L * sq dz) := by
  let w : F := k * v
  have hwL : (0 : F) < w * L := OrderedField.mul_pos (OrderedField.mul_pos hk hv) hL
  have hZ : (0 : F) < sq R + sq (w * L) :=
    add_pos (sq_pos_of_ne_zero (ne_of_gt hR)) (sq_pos_of_ne_zero (ne_of_gt hwL))
  have hK_pos : (0 : F) < m121_nullFluxStiffness g_nf R w L := by
    unfold m121_nullFluxStiffness
    exact div_pos
      (OrderedField.mul_pos (div_pos (sq_pos_of_ne_zero hgnf) hL) (sq_pos_of_ne_zero (ne_of_gt hwL)))
      hZ
  refine ⟨?_, ?_, hK_pos, ?_, ?_⟩
  · unfold m121_nullFluxEmf
    rw [sub_self, mul_zero, mul_zero]
  · unfold m121_nullFluxDrag
    unfold sq
    rw [sub_self, mul_zero, mul_zero]
  · intro dz
    unfold m121_nullFluxRestoringForce
    exact (neg_mul (m121_nullFluxStiffness g_nf R w L) dz).symm
  · intro dz hdz
    exact OrderedField.mul_pos hK_pos (sq_pos_of_ne_zero hdz)

/-- **Flagship Theorem 12 (`invented_m121_concrete_earnshaw_bypass_diamagnetic_and_inductrack_rational_witness`)**:
    Universal rational witness valid over ANY `OrderedField F`:
    1. Solenoidal 3D quadrupole diamagnetic trap (`c_dia = 1, g_x = 1, g_y = 1`, `B = (x, y, -2 z)`)
       is strictly positive at `(1, 1, 1)` (`U_dia(1, 1, 1) = 4 + 2 > 0`) and for all `(x, y, z) ≠ (0, 0, 0)`;
    2. Inductrack at inductive reactance `ω L = 4 R` achieves lift-to-drag ratio `F_lift / F_drag = 4 > 1`;
    3. Inductrack high-speed drag strictly decreases between `ω L = 2 R` and `ω L = 4 R`
       (`F_drag(4 R) < F_drag(2 R)`) while lift strictly increases (`F_lift(2 R) < F_lift(4 R) < F_0`). -/
theorem invented_m121_concrete_earnshaw_bypass_diamagnetic_and_inductrack_rational_witness
    {F_0 R : F} (hF0 : (0 : F) < F_0) (hR : (0 : F) < R) :
    m121_quadrupoleDiamagneticPotential 1 1 1 1 1 1 = (4 : F) + 2 ∧
    (0 : F) < m121_quadrupoleDiamagneticPotential 1 1 1 1 1 1 ∧
    (∀ x y z : F, (x, y, z) ≠ ((0 : F), (0 : F), (0 : F)) →
      (0 : F) < m121_quadrupoleDiamagneticPotential 1 1 1 x y z) ∧
    (m121_inductrackLift F_0 R ((4 : F) * R) 1 /
       m121_inductrackDrag F_0 R ((4 : F) * R) 1 = (4 : F)) ∧
    ((1 : F) < (4 : F)) ∧
    (m121_inductrackDrag F_0 R ((4 : F) * R) 1 <
       m121_inductrackDrag F_0 R ((2 : F) * R) 1) ∧
    (m121_inductrackLift F_0 R ((2 : F) * R) 1 <
       m121_inductrackLift F_0 R ((4 : F) * R) 1) := by
  have h1_pos : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt h1_pos
  have h_one_lt_two : (1 : F) < (2 : F) := by
    have h := OrderedField.add_lt_add_left h1_pos (1 : F)
    rw [add_zero] at h
    exact h
  have h_two_lt_four : (2 : F) < (4 : F) := by
    have h := OrderedField.add_lt_add_left (two_pos (F := F)) (2 : F)
    rw [add_zero] at h
    exact h
  have h_one_lt_four : (1 : F) < (4 : F) := OrderedField.lt_trans h_one_lt_two h_two_lt_four
  have h_quad_val : m121_quadrupoleDiamagneticPotential 1 1 1 1 1 1 = (4 : F) + 2 := by
    unfold m121_quadrupoleDiamagneticPotential m121_quadrupoleBx m121_quadrupoleBy m121_quadrupoleBz
    have h11 : (1 : F) + 1 = (2 : F) := rfl
    rw [one_mul, mul_one, mul_one, h11]
    unfold sq
    rw [neg_mul_neg, mul_one]
    have h22 : (2 : F) * 2 = (4 : F) := by
      show ((1 : F) + 1) * 2 = 4
      rw [add_mul, one_mul]
      rfl
    rw [h22, h11, add_comm (2 : F) 4]
  have h_quad_pos : (0 : F) < m121_quadrupoleDiamagneticPotential 1 1 1 1 1 1 := by
    rw [h_quad_val]
    exact add_pos four_pos two_pos
  have h_dia :=
    invented_m121_passive_diamagnetic_negative_susceptibility_strict_3d_trap_stiffness
      h1_pos h1_ne h1_ne two_ne_zero
  have h_ratio_gen :=
    (invented_m121_inductrack_lift_to_drag_ratio_unbounded_linear_velocity_growth
      hF0 h1_pos hR h1_pos).1 (OrderedField.mul_pos four_pos hR)
  have h_ratio_4 :
      m121_inductrackLift F_0 R ((4 : F) * R) 1 /
        m121_inductrackDrag F_0 R ((4 : F) * R) 1 = (4 : F) := by
    rw [one_mul ((4 : F) * R), one_mul (1 : F)] at h_ratio_gen
    rw [h_ratio_gen]
    calc ((1 : F) / R) * ((4 : F) * R)
      _ = ((1 : F) / R) * (R * 4) := by rw [mul_comm (4 : F) R]
      _ = (((1 : F) / R) * R) * 4 := (mul_assoc ((1 : F) / R) R 4).symm
      _ = 1 * 4 := by rw [div_mul_cancel 1 (ne_of_gt hR)]
      _ = (4 : F) := one_mul 4
  have h_vc_lt_2R : R / ((1 : F) * 1) < (2 : F) * R := by
    have h_R_div_1 : R / ((1 : F) * 1) = R := by
      calc R / ((1 : F) * 1)
        _ = R / 1 := by rw [mul_one]
        _ = (R * 1) / 1 := by rw [mul_one R]
        _ = R := mul_div_cancel_right R h1_ne
    rw [h_R_div_1]
    calc R
      _ = (1 : F) * R := (one_mul R).symm
      _ < (2 : F) * R := mul_lt_mul_of_pos_right h_one_lt_two hR
  have h_2R_lt_4R : (2 : F) * R < (4 : F) * R :=
    mul_lt_mul_of_pos_right h_two_lt_four hR
  have h_paradox :=
    invented_m121_inductrack_counterintuitive_high_speed_drag_reduction_paradox
      hF0 h1_pos hR h1_pos h_vc_lt_2R h_2R_lt_4R
  have h_drag_dec :
      m121_inductrackDrag F_0 R ((4 : F) * R) 1 <
        m121_inductrackDrag F_0 R ((2 : F) * R) 1 := by
    have hd := h_paradox.1
    rw [one_mul ((4 : F) * R), one_mul ((2 : F) * R)] at hd
    exact hd
  have h_lift_inc :
      m121_inductrackLift F_0 R ((2 : F) * R) 1 <
        m121_inductrackLift F_0 R ((4 : F) * R) 1 := by
    have hl := h_paradox.2.1
    rw [one_mul ((2 : F) * R), one_mul ((4 : F) * R)] at hl
    exact hl
  exact ⟨h_quad_val, h_quad_pos, h_dia.2.2.2, h_ratio_4, h_one_lt_four, h_drag_dec, h_lift_inc⟩

end EarnshawBypassDiamagneticLevitronAndInductrackLevitationModule
