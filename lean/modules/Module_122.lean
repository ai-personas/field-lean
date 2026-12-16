/-! ## Module 122: One-Sided Mallinson-Halbach 4x Force Arrays Without Back-Iron, Asymmetric Flux Routers, & Switchable Zero-Power Industrial Magnetic Workholding Clamps -/

section OneSidedHalbachFluxConcentrationAndSwitchableMagneticClampModule

variable {F : Type u} [OrderedField F]

/-- Planar 2D magnetic flux-density vector `(B_x, B_z)` in Cartesian or face-oriented coordinates. -/
structure M122FieldVec2D (F : Type u) where
  bx : F
  bz : F

/-- Constant `5 = 4 + 1` over any `OrderedField F`. -/
def m122_five : F := (4 : F) + 1

/-- Constant `8 = 4 + 4` over any `OrderedField F`. -/
def m122_eight : F := (4 : F) + 4

/-- Identically zero 2D magnetic flux-density vector `(0, 0)`. -/
def m122_vecZero : M122FieldVec2D F :=
  { bx := 0, bz := 0 }

/-- Vector superposition of two 2D magnetic fields `B_1 + B_2`. -/
def m122_vecAdd (u v : M122FieldVec2D F) : M122FieldVec2D F :=
  { bx := u.bx + v.bx, bz := u.bz + v.bz }

/-- Vector negation (`180°` spatial dipole reversal) `-B`. -/
def m122_vecNeg (u : M122FieldVec2D F) : M122FieldVec2D F :=
  { bx := -u.bx, bz := -u.bz }

/-- Scalar multiplication `c · B` of a 2D magnetic field vector. -/
def m122_vecScale (c : F) (u : M122FieldVec2D F) : M122FieldVec2D F :=
  { bx := c * u.bx, bz := c * u.bz }

/-- Squared Euclidean magnetic flux-density magnitude `|B|^2 = B_x^2 + B_z^2`. -/
def m122_fieldNormSq (B : M122FieldVec2D F) : F :=
  sq B.bx + sq B.bz

/-- Combined exterior squared-field energy proxy across top (`+z`) and bottom (`-z`) half-spaces. -/
def m122_twoSidedFieldNormSqSum (B_top B_bot : M122FieldVec2D F) : F :=
  m122_fieldNormSq B_top + m122_fieldNormSq B_bot

/-- Local Maxwell magnetic traction / energy density `|B|^2 / (2 μ_0)`. -/
def m122_maxwellTractionDensity (mu_0 : F) (B : M122FieldVec2D F) : F :=
  m122_fieldNormSq B / (2 * mu_0)

/-- Normal magnetization (`M_z`) harmonic sheet field contribution `(b_n s, b_n c)`. -/
def m122_normalSheetField (b_n c s : F) : M122FieldVec2D F :=
  { bx := b_n * s, bz := b_n * c }

/-- `90°`-phase-shifted tangential magnetization (`M_x`) contribution on the working (`+z`) face. -/
def m122_tangentialSheetTopField (b_t c s : F) : M122FieldVec2D F :=
  { bx := b_t * s, bz := b_t * c }

/-- `90°`-phase-shifted tangential magnetization (`M_x`) contribution on the back (`-z`) face,
    exhibiting odd `∂/∂z` parity reversal `(-b_t s, -b_t c)` across the magnet sheet. -/
def m122_tangentialSheetBotField (b_t c s : F) : M122FieldVec2D F :=
  { bx := -(b_t * s), bz := -(b_t * c) }

/-- Superposed Mallinson-Halbach planar sheet vector field on the working (`+z`) face. -/
def m122_halbachTopField (b_n b_t c s : F) : M122FieldVec2D F :=
  m122_vecAdd (m122_normalSheetField b_n c s) (m122_tangentialSheetTopField b_t c s)

/-- Superposed Mallinson-Halbach planar sheet vector field on the non-working back (`-z`) face. -/
def m122_halbachBotField (b_n b_t c s : F) : M122FieldVec2D F :=
  m122_vecAdd (m122_normalSheetField b_n c s) (m122_tangentialSheetBotField b_t c s)

/-- Ideal `k = 1` Halbach dipole permanent-magnet ring: uniform interior bore field `B_int`,
    zero exterior stray field `B_ext = (0, 0)`, and zero electrical excitation power `P_elec = 0`. -/
structure M122HalbachDipoleRing (F : Type u) [OrderedField F] where
  B_int  : M122FieldVec2D F
  B_ext  : M122FieldVec2D F
  P_elec : F

/-- Constructive `k = 1` Halbach dipole permanent-magnet ring with `B_ext = 0` and `P_elec = 0`. -/
def m122_mkIdealHalbachDipoleRing (B_bore : M122FieldVec2D F) : M122HalbachDipoleRing F :=
  { B_int := B_bore, B_ext := m122_vecZero, P_elec := 0 }

/-- Linear magnetostatic superposition of two concentric Halbach dipole cylinders. -/
def m122_superposeHalbachDipoleRings
    (R1 R2 : M122HalbachDipoleRing F) : M122HalbachDipoleRing F :=
  { B_int  := m122_vecAdd R1.B_int R2.B_int
    B_ext  := m122_vecAdd R1.B_ext R2.B_ext
    P_elec := R1.P_elec + R2.P_elec }

/-- Discrete spatial quadrature integral of rotor magnetic pressure harmonic against stator
    permeance angular derivative `∂Λ/∂θ`, determining net cogging torque at `0` RPM. -/
def m122_coggingTorqueQuadratureSum
    (N : Nat) (rotorProfile statorPermeanceDeriv : Fin N → F) : F :=
  finSum N (fun k => rotorProfile k * statorPermeanceDeriv k)

/-- Fundamental working-face field amplitude `(2 / π) B_ideal` of a conventional 2-segment (`180°`)
    alternating N-S permanent-magnet block array of identical magnet thickness and volume. -/
def m122_nsTwoSegFundamental (pi_val B_ideal : F) : F :=
  (2 / pi_val) * B_ideal

/-- Normal-segment (`±z`) fundamental Fourier contribution `((2 sin(π/4)) / π) B_ideal`
    of a 4-segment (`90°`-step) discrete Halbach array. -/
def m122_halbachFourSegNormalContrib (s_pi4 pi_val B_ideal : F) : F :=
  ((2 * s_pi4) / pi_val) * B_ideal

/-- Tangential-segment (`±x`) fundamental Fourier contribution `((2 sin(π/4)) / π) B_ideal`
    of a 4-segment (`90°`-step) discrete Halbach array. -/
def m122_halbachFourSegTangentialContrib (s_pi4 pi_val B_ideal : F) : F :=
  ((2 * s_pi4) / pi_val) * B_ideal

/-- Superposed working-face fundamental amplitude `((4 sin(π/4)) / π) B_ideal = (sin(π/4)/(π/4)) B_ideal`
    of a 4-segment (`90°`-step) discrete Halbach array. -/
def m122_halbachFourSegWorkingFundamental (s_pi4 pi_val B_ideal : F) : F :=
  m122_halbachFourSegNormalContrib s_pi4 pi_val B_ideal +
    m122_halbachFourSegTangentialContrib s_pi4 pi_val B_ideal

/-- Superposed back-face fundamental amplitude of a 4-segment (`90°`-step) discrete Halbach array. -/
def m122_halbachFourSegBackFundamental (s_pi4 pi_val B_ideal : F) : F :=
  m122_halbachFourSegNormalContrib s_pi4 pi_val B_ideal -
    m122_halbachFourSegTangentialContrib s_pi4 pi_val B_ideal

/-- Total Maxwell normal pull / clamping force `F = Φ_gap^2 / (2 μ_0 A)` across pole area `A`. -/
def m122_maxwellGapPullForce (Phi_gap mu_0 A : F) : F :=
  sq Phi_gap / (2 * mu_0 * A)

/-- Two-magnet mechanical permanent-magnet workholding clamp state (`Φ_1` fixed, `Φ_2` rotatable). -/
structure M122SwitchableMagneticClamp (F : Type u) [OrderedField F] where
  Phi_1  : F
  Phi_2  : F
  mu_0   : F
  A_gap  : F
  P_elec : F

/-- Net magnetomotive source flux `Φ_1 + Φ_2` presented to the external workpiece pole shoes. -/
def m122_clampNetSourceFlux (Phi_1 Phi_2 : F) : F :=
  Phi_1 + Phi_2

/-- Parallel reluctance-bridge flux divider routing net source flux `Φ_1 + Φ_2` between internal
    pole separator bridge reluctance `R_shunt` and external workpiece airgap reluctance `R_gap`. -/
def m122_clampReluctanceDividerGapFlux (R_shunt R_gap Phi_1 Phi_2 : F) : F :=
  (R_shunt / (R_shunt + R_gap)) * m122_clampNetSourceFlux Phi_1 Phi_2

/-- Cumulative mechanical load-holding impulse `J_hold = F_hold · T_hold` over holding duration `T_hold`. -/
def m122_clampHoldingImpulse (F_hold T_hold : F) : F :=
  F_hold * T_hold

/-- Cumulative electrical holding energy drained by a zero-power permanent-magnet clamp (`0 · T_hold`). -/
def m122_clampHoldElectricalEnergy (T_hold : F) : F :=
  (0 : F) * T_hold

theorem m122_three_ne_zero : (3 : F) ≠ 0 :=
  ne_of_gt three_pos

theorem m122_five_pos : (0 : F) < m122_five :=
  add_pos four_pos OrderedField.zero_lt_one

theorem m122_five_ne_zero : (m122_five : F) ≠ 0 :=
  ne_of_gt m122_five_pos

theorem m122_sq_mul (a b : F) : sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

theorem m122_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hb)).mpr
  calc sq b * sq (a / b)
    _ = (b * (a / b)) * (b * (a / b)) := mul_mul_mul_comm b b (a / b) (a / b)
    _ = a * a := by rw [mul_div_cancel_left a hb]
    _ = sq a := rfl

theorem m122_sq_neg (a : F) : sq (-a) = sq a :=
  neg_mul_neg a a

theorem m122_sq_two_mul (a : F) : sq (2 * a) = 4 * sq a := by
  have h22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * 2 = 2 + 2
    rw [add_mul, one_mul]
  rw [m122_sq_mul, ← h22]
  rfl

/-- Unit-circle quadrature scaling lemma: if `c^2 + s^2 = 1`, then `|(k s, k c)|^2 = k^2`. -/
theorem m122_scaled_quadrature_norm_sq {c s : F} (h_unit : sq c + sq s = 1) (k : F) :
    m122_fieldNormSq { bx := k * s, bz := k * c } = sq k := by
  unfold m122_fieldNormSq
  calc sq (k * s) + sq (k * c)
    _ = sq k * sq s + sq k * sq c := by rw [m122_sq_mul, m122_sq_mul]
    _ = sq k * (sq s + sq c) := (mul_add (sq k) (sq s) (sq c)).symm
    _ = sq k * (sq c + sq s) := by rw [add_comm (sq s) (sq c)]
    _ = sq k * 1 := by rw [h_unit]
    _ = sq k := mul_one (sq k)

theorem m122_field_norm_sq_nonneg (B : M122FieldVec2D F) :
    (0 : F) ≤ m122_fieldNormSq B :=
  add_nonneg (sq_nonneg B.bx) (sq_nonneg B.bz)

theorem m122_field_norm_sq_eq_zero_iff (B : M122FieldVec2D F) :
    m122_fieldNormSq B = 0 ↔ B = m122_vecZero := by
  constructor
  · intro h0
    have hbx : B.bx = 0 := by
      cases OrderedField.lt_trichotomy B.bx 0 with
      | inl hlt =>
        have hne : B.bx ≠ 0 := fun he => OrderedField.lt_irrefl 0 (he ▸ hlt)
        have hp : (0 : F) < m122_fieldNormSq B :=
          add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg B.bz)
        rw [h0] at hp
        exact False.elim (OrderedField.lt_irrefl 0 hp)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hp : (0 : F) < m122_fieldNormSq B :=
            add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hgt)) (sq_nonneg B.bz)
          rw [h0] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
    have hbz : B.bz = 0 := by
      cases OrderedField.lt_trichotomy B.bz 0 with
      | inl hlt =>
        have hne : B.bz ≠ 0 := fun he => OrderedField.lt_irrefl 0 (he ▸ hlt)
        have hp : (0 : F) < m122_fieldNormSq B :=
          add_pos_of_nonneg_of_pos (sq_nonneg B.bx) (sq_pos_of_ne_zero hne)
        rw [h0] at hp
        exact False.elim (OrderedField.lt_irrefl 0 hp)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hp : (0 : F) < m122_fieldNormSq B :=
            add_pos_of_nonneg_of_pos (sq_nonneg B.bx) (sq_pos_of_ne_zero (ne_of_gt hgt))
          rw [h0] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
    cases B with
    | mk bx bz =>
      unfold m122_vecZero
      dsimp only at hbx hbz
      rw [hbx, hbz]
  · intro hB
    rw [hB]
    unfold m122_fieldNormSq m122_vecZero sq
    dsimp only
    rw [mul_zero, add_zero]

/-- In unreflected global `(x, z)` Cartesian coordinates, normal back-face field `(-b_0 s, +b_0 c)`
    and tangential back-face field `(+b_0 s, -b_0 c)` likewise cancel identically to `(0, 0)`. -/
theorem m122_global_cartesian_halbach_back_cancellation (b_0 c s : F) :
    m122_vecAdd { bx := -(b_0 * s), bz := b_0 * c }
                { bx := b_0 * s, bz := -(b_0 * c) } = m122_vecZero := by
  unfold m122_vecAdd m122_vecZero
  dsimp only
  rw [neg_add_cancel, add_neg_cancel]

/-- **Two-Sided Halbach Parallelogram Energy Orthogonality**:
    Across both half-spaces (`+z` and `-z`), cross terms between normal (`b_n`) and `90°`-shifted
    tangential (`b_t`) sheet magnetizations cancel identically:
    `|B_top|^2 + |B_bot|^2 = 2 b_n^2 + 2 b_t^2`. -/
theorem m122_halbach_parallelogram_energy_orthogonality
    {c s : F} (h_unit : sq c + sq s = 1) (b_n b_t : F) :
    m122_twoSidedFieldNormSqSum
      (m122_halbachTopField b_n b_t c s)
      (m122_halbachBotField b_n b_t c s) = 2 * sq b_n + 2 * sq b_t := by
  have h_top : m122_halbachTopField b_n b_t c s =
      { bx := (b_n + b_t) * s, bz := (b_n + b_t) * c } := by
    unfold m122_halbachTopField m122_vecAdd m122_normalSheetField m122_tangentialSheetTopField
    dsimp only
    rw [← add_mul, ← add_mul]
  have h_bot : m122_halbachBotField b_n b_t c s =
      { bx := (b_n - b_t) * s, bz := (b_n - b_t) * c } := by
    unfold m122_halbachBotField m122_vecAdd m122_normalSheetField m122_tangentialSheetBotField
    dsimp only
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_mul, ← sub_mul]
  unfold m122_twoSidedFieldNormSqSum
  rw [h_top, h_bot, m122_scaled_quadrature_norm_sq h_unit (b_n + b_t),
      m122_scaled_quadrature_norm_sq h_unit (b_n - b_t)]
  have h2x : ∀ x : F, 2 * x = x + x := fun x => by
    show ((1 : F) + 1) * x = x + x
    rw [add_mul, one_mul]
  have h_para : sq (b_n + b_t) + sq (b_n - b_t) = 2 * sq b_n + 2 * sq b_t := by
    unfold sq
    have h_sum1 : (b_n + b_t) + (b_n - b_t) = 2 * b_n := by
      rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, ← h2x]
    have h_sum2 : (b_n + b_t) - (b_n - b_t) = 2 * b_t := by
      rw [sub_eq_add_neg (b_n + b_t) (b_n - b_t), neg_sub, sub_eq_add_neg b_t b_n,
          add_comm b_t (-b_n), add_add_add_comm, add_neg_cancel, zero_add, ← h2x]
    calc (b_n + b_t) * (b_n + b_t) + (b_n - b_t) * (b_n - b_t)
      _ = ((b_n + b_t) * b_n + (b_n + b_t) * b_t) +
          ((b_n - b_t) * b_n - (b_n - b_t) * b_t) := by
          rw [mul_add, mul_sub]
      _ = ((b_n + b_t) * b_n + (b_n - b_t) * b_n) +
          ((b_n + b_t) * b_t - (b_n - b_t) * b_t) := by
          rw [sub_eq_add_neg ((b_n - b_t) * b_n), add_add_add_comm, ← sub_eq_add_neg]
      _ = ((b_n + b_t) + (b_n - b_t)) * b_n +
          ((b_n + b_t) - (b_n - b_t)) * b_t := by
          rw [← add_mul, ← sub_mul]
      _ = (2 * b_n) * b_n + (2 * b_t) * b_t := by rw [h_sum1, h_sum2]
      _ = 2 * (b_n * b_n) + 2 * (b_t * b_t) := by rw [mul_assoc, mul_assoc]
  exact h_para

/-- Symmetric counter-rotation `(θ, -θ)` of two equal-strength Halbach dipole rings cancels
    transverse flux identically and steers bore flux linearly along the primary axis within `[0, 4 b_r^2]`. -/
theorem m122_counter_rotated_halbach_rings_linear_axis_steering
    {c_th s_th : F} (h_unit : sq c_th + sq s_th = 1) (b_r : F) :
    m122_vecAdd { bx := b_r * c_th, bz := b_r * s_th }
                { bx := b_r * c_th, bz := -(b_r * s_th) } =
      { bx := (2 * b_r) * c_th, bz := 0 } ∧
    m122_fieldNormSq
      (m122_vecAdd { bx := b_r * c_th, bz := b_r * s_th }
                  { bx := b_r * c_th, bz := -(b_r * s_th) }) ≤ 4 * sq b_r := by
  have h2 : b_r * c_th + b_r * c_th = (2 * b_r) * c_th := by
    have h2b : (2 : F) * b_r = b_r + b_r := by
      show ((1 : F) + 1) * b_r = b_r + b_r
      rw [add_mul, one_mul]
    rw [h2b, add_mul]
  have h_vec :
      m122_vecAdd { bx := b_r * c_th, bz := b_r * s_th }
                  { bx := b_r * c_th, bz := -(b_r * s_th) } =
        { bx := (2 * b_r) * c_th, bz := 0 } := by
    unfold m122_vecAdd
    dsimp only
    rw [h2, add_neg_cancel]
  refine ⟨h_vec, ?_⟩
  rw [h_vec]
  unfold m122_fieldNormSq
  dsimp only
  have h0 : sq (0 : F) = 0 := mul_zero 0
  rw [h0, add_zero, m122_sq_mul, m122_sq_two_mul]
  apply hyst_sub_nonneg_iff.mp
  have h_diff : 4 * sq b_r - (4 * sq b_r) * sq c_th = (4 * sq b_r) * sq s_th := by
    calc 4 * sq b_r - (4 * sq b_r) * sq c_th
      _ = (4 * sq b_r) * 1 - (4 * sq b_r) * sq c_th := by rw [mul_one]
      _ = (4 * sq b_r) * (1 - sq c_th) := (mul_sub (4 * sq b_r) 1 (sq c_th)).symm
      _ = (4 * sq b_r) * ((sq c_th + sq s_th) - sq c_th) := by rw [h_unit]
      _ = (4 * sq b_r) * sq s_th := by
          rw [add_comm (sq c_th) (sq s_th), add_sub_cancel]
  rw [h_diff]
  exact mul_nonneg (mul_nonneg (le_of_lt four_pos) (sq_nonneg b_r)) (sq_nonneg s_th)

/-- Four-quadrant (`90°`-spaced) spatial quadrature cancellation of sinusoidal Halbach second-harmonic
    field-squared ripple `(c^2 - s^2)`. -/
theorem m122_four_quadrant_halbach_ripple_sum_zero (c s : F) :
    ((sq c - sq s) + (sq (-s) - sq c)) + ((sq (-c) - sq (-s)) + (sq s - sq (-c))) = 0 := by
  rw [m122_sq_neg, m122_sq_neg]
  rw [add_comm (sq c - sq s) (sq s - sq c), sub_add_sub_cancel (sq s) (sq c) (sq s), sub_self]
  exact add_zero 0

/-- Equivalence between flux-density pressure formulation `(B_gap^2 · A) / (2 μ_0)` and total-flux
    reluctance pull-force formulation `Φ_gap^2 / (2 μ_0 A)` when `B_gap = Φ_gap / A`. -/
theorem m122_maxwell_pull_force_flux_area_identity
    {Phi_gap B_gap mu_0 A : F}
    (h_mu : (0 : F) < mu_0) (h_A : (0 : F) < A) (h_B : B_gap = Phi_gap / A) :
    (sq B_gap * A) / (2 * mu_0) = m122_maxwellGapPullForce Phi_gap mu_0 A := by
  have hA_ne : A ≠ 0 := ne_of_gt h_A
  have h2mu_ne : 2 * mu_0 ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt h_mu)
  have h_denom_ne : 2 * mu_0 * A ≠ 0 := mul_ne_zero h2mu_ne hA_ne
  unfold m122_maxwellGapPullForce
  apply (eq_div_iff_mul_eq h_denom_ne).mpr
  rw [h_B, m122_sq_div hA_ne]
  calc (2 * mu_0 * A) * (((sq Phi_gap / sq A) * A) / (2 * mu_0))
    _ = A * ((2 * mu_0) * (((sq Phi_gap / sq A) * A) / (2 * mu_0))) := by
        rw [mul_comm (2 * mu_0) A, mul_assoc]
    _ = A * ((sq Phi_gap / sq A) * A) := by
        rw [mul_div_cancel_left _ h2mu_ne]
    _ = (sq Phi_gap / sq A) * (A * A) := by
        rw [mul_comm A ((sq Phi_gap / sq A) * A), mul_assoc]
    _ = sq Phi_gap := div_mul_cancel (sq Phi_gap) (mul_ne_zero hA_ne hA_ne)

/-- Strict order reversal of multiplicative inverses on `(0, ∞)`: `0 < a < b → b⁻¹ < a⁻¹`. -/
theorem m122_inv_lt_inv_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    inv b < inv a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have hiab : (0 : F) < inv a * inv b := OrderedField.mul_pos (inv_pos ha) (inv_pos hb)
  have hm : a * (inv a * inv b) < b * (inv a * inv b) := mul_lt_mul_of_pos_right hab hiab
  have h_lhs : a * (inv a * inv b) = inv b := by
    rw [← mul_assoc, mul_inv_cancel (ne_of_gt ha), one_mul]
  have h_rhs : b * (inv a * inv b) = inv a := by
    rw [mul_comm (inv a) (inv b), ← mul_assoc, mul_inv_cancel (ne_of_gt hb), one_mul]
  rw [h_lhs, h_rhs] at hm
  exact hm

/-- Constructive (choice-free, decidability-free) strict upper bound `x < x^2 + 1` and `0 < x^2 + 1`
    valid in every `OrderedField F` via `2 ((x^2 + 1) - x) = x^2 + (x - 1)^2 + 1 > 0`. -/
theorem m122_lt_sq_add_one (x : F) :
    x < sq x + 1 ∧ (0 : F) < sq x + 1 := by
  have h_pos : (0 : F) < sq x + 1 :=
    add_pos_of_nonneg_of_pos (sq_nonneg x) OrderedField.zero_lt_one
  refine ⟨?_, h_pos⟩
  apply lt_of_sub_pos
  have h_sq_sub : sq (x - 1) = (sq x - x) + (1 - x) := by
    unfold sq
    calc (x - 1) * (x - 1)
      _ = (x - 1) * x - (x - 1) * 1 := mul_sub (x - 1) x 1
      _ = (x * x - x) - (x - 1) := by rw [sub_mul, one_mul, mul_one]
      _ = (x * x - x) + (-(x - 1)) := sub_eq_add_neg _ _
      _ = (x * x - x) + (1 - x) := by rw [neg_sub]
  have h_rearr : (sq x - x) + 1 = (sq x + 1) - x := by
    rw [sub_eq_add_neg (sq x) x, add_assoc, add_comm (-x) 1, ← add_assoc, ← sub_eq_add_neg]
  have h_double : (sq x + sq (x - 1)) + 1 = 2 * ((sq x + 1) - x) := by
    have h2y : ∀ y : F, y + y = 2 * y := fun y => by
      show y + y = ((1 : F) + 1) * y
      rw [add_mul, one_mul]
    calc (sq x + sq (x - 1)) + 1
      _ = (sq x + ((sq x - x) + (1 - x))) + 1 := by rw [h_sq_sub]
      _ = ((sq x + (1 - x)) + (sq x - x)) + 1 := by
          rw [add_comm (sq x - x) (1 - x), ← add_assoc (sq x) (1 - x) (sq x - x)]
      _ = (sq x + (1 - x)) + ((sq x - x) + 1) := add_assoc _ _ 1
      _ = ((sq x + 1) - x) + ((sq x + 1) - x) := by
          rw [h_rearr, sub_eq_add_neg 1 x, ← add_assoc (sq x) 1 (-x), ← sub_eq_add_neg]
      _ = 2 * ((sq x + 1) - x) := h2y _
  have h_sum_pos : (0 : F) < (sq x + sq (x - 1)) + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg x) (sq_nonneg (x - 1))) OrderedField.zero_lt_one
  rw [h_double] at h_sum_pos
  have hm : (0 : F) < inv 2 * (2 * ((sq x + 1) - x)) :=
    OrderedField.mul_pos (inv_pos two_pos) h_sum_pos
  rw [← mul_assoc, inv_mul_cancel two_ne_zero, one_mul] at hm
  exact hm

/-- Exact rational `(3/5, 4/5)` Pythagorean unit-circle quadrature over any `OrderedField F`. -/
theorem m122_pythagorean_three_four_five_unit_quadrature :
    sq ((3 : F) / m122_five) + sq ((4 : F) / m122_five) = 1 := by
  rw [m122_sq_div m122_five_ne_zero, m122_sq_div m122_five_ne_zero]
  rw [div_eq_mul_inv (sq 3), div_eq_mul_inv (sq 4), ← add_mul]
  have h22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * 2 = 2 + 2
    rw [add_mul, one_mul]
  have h_sq3 : sq (3 : F) = 4 + (4 + 1) := by
    show ((2 : F) + 1) * (2 + 1) = 4 + (4 + 1)
    rw [mul_add, mul_one, add_mul, one_mul, h22, add_assoc 4 2 (2 + 1), ← add_assoc 2 2 1]
    rfl
  have h_sq5 : sq m122_five = sq (4 : F) + (4 + (4 + 1)) := by
    unfold m122_five sq
    rw [mul_add (4 + 1) 4 1, mul_one, add_mul 4 1 4, one_mul, add_assoc (4 * 4) 4 (4 + 1)]
  have h_num : sq (3 : F) + sq (4 : F) = sq m122_five := by
    rw [h_sq3, add_comm (4 + (4 + 1)) (sq 4), h_sq5]
  rw [h_num]
  exact mul_inv_cancel (mul_ne_zero m122_five_ne_zero m122_five_ne_zero)

/-- **Flagship Theorem 1 (`invented_m122_uniaxial_magnetization_sheet_symmetric_two_sided_flux_leakage_nogo`)**:
    A purely uniaxial normal-magnetized planar magnet sheet (`b_t = 0`, `b_n ≠ 0`) under unit-circle
    spatial quadrature `c^2 + s^2 = 1`:
    1. Produces identical squared field magnitudes on top and bottom faces (`|B_top|^2 = |B_bot|^2 = b_n^2`),
    2. Wastes exactly `50%` (`1 / 2`) of its total two-sided exterior magnetic field energy on the
       non-working back face (`2 |B_bot|^2 = |B_top|^2 + |B_bot|^2` and ratio `= 1 / 2`), and
    3. Satisfies an ironless one-sided no-go law: without tangential magnetization or back-iron,
       forcing `B_bot = (0, 0)` forces `B_top = (0, 0)` (and contradicts `b_n ≠ 0`). -/
theorem invented_m122_uniaxial_magnetization_sheet_symmetric_two_sided_flux_leakage_nogo
    {b_n c s : F} (h_unit : sq c + sq s = 1) :
    m122_fieldNormSq (m122_halbachTopField b_n 0 c s) = sq b_n ∧
    m122_fieldNormSq (m122_halbachBotField b_n 0 c s) = sq b_n ∧
    m122_fieldNormSq (m122_halbachTopField b_n 0 c s) =
      m122_fieldNormSq (m122_halbachBotField b_n 0 c s) ∧
    2 * m122_fieldNormSq (m122_halbachBotField b_n 0 c s) =
      m122_twoSidedFieldNormSqSum
        (m122_halbachTopField b_n 0 c s) (m122_halbachBotField b_n 0 c s) ∧
    (b_n ≠ 0 →
      m122_fieldNormSq (m122_halbachBotField b_n 0 c s) /
        m122_twoSidedFieldNormSqSum
          (m122_halbachTopField b_n 0 c s) (m122_halbachBotField b_n 0 c s) = (1 : F) / 2) ∧
    (m122_halbachBotField b_n 0 c s = m122_vecZero →
      m122_halbachTopField b_n 0 c s = m122_vecZero ∧ b_n = 0) := by
  have h_eq_top : m122_halbachTopField b_n 0 c s = { bx := b_n * s, bz := b_n * c } := by
    unfold m122_halbachTopField m122_vecAdd m122_normalSheetField m122_tangentialSheetTopField
    dsimp only
    rw [zero_mul, zero_mul, add_zero, add_zero]
  have h_eq_bot : m122_halbachBotField b_n 0 c s = { bx := b_n * s, bz := b_n * c } := by
    unfold m122_halbachBotField m122_vecAdd m122_normalSheetField m122_tangentialSheetBotField
    dsimp only
    rw [zero_mul, zero_mul, neg_zero, add_zero, add_zero]
  have hn_top : m122_fieldNormSq (m122_halbachTopField b_n 0 c s) = sq b_n := by
    rw [h_eq_top]
    exact m122_scaled_quadrature_norm_sq h_unit b_n
  have hn_bot : m122_fieldNormSq (m122_halbachBotField b_n 0 c s) = sq b_n := by
    rw [h_eq_bot]
    exact m122_scaled_quadrature_norm_sq h_unit b_n
  have h2_sum :
      2 * m122_fieldNormSq (m122_halbachBotField b_n 0 c s) =
        m122_twoSidedFieldNormSqSum
          (m122_halbachTopField b_n 0 c s) (m122_halbachBotField b_n 0 c s) := by
    unfold m122_twoSidedFieldNormSqSum
    rw [hn_top, hn_bot]
    show ((1 : F) + 1) * sq b_n = sq b_n + sq b_n
    rw [add_mul, one_mul]
  refine ⟨hn_top, hn_bot, hn_top.trans hn_bot.symm, h2_sum, ?_, ?_⟩
  · intro hbn
    have hsq_ne : sq b_n ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hbn)
    have htot_ne :
        m122_twoSidedFieldNormSqSum
          (m122_halbachTopField b_n 0 c s) (m122_halbachBotField b_n 0 c s) ≠ 0 := by
      rw [← h2_sum, hn_bot]
      exact mul_ne_zero two_ne_zero hsq_ne
    apply Eq.symm
    apply (eq_div_iff_mul_eq htot_ne).mpr
    rw [← h2_sum, hn_bot]
    calc (2 * sq b_n) * ((1 : F) / 2)
      _ = sq b_n * (2 * ((1 : F) / 2)) := by
          rw [mul_comm 2 (sq b_n), mul_assoc]
      _ = sq b_n * 1 := by rw [mul_div_cancel_left 1 two_ne_zero]
      _ = sq b_n := mul_one (sq b_n)
  · intro h_bot_zero
    have h_top_zero : m122_halbachTopField b_n 0 c s = m122_vecZero := by
      rw [h_eq_top, ← h_eq_bot]
      exact h_bot_zero
    have h_sq0 : sq b_n = 0 := by
      rw [← hn_bot]
      exact (m122_field_norm_sq_eq_zero_iff _).mpr h_bot_zero
    have h_bn0 : b_n = 0 := by
      cases OrderedField.lt_trichotomy b_n 0 with
      | inl hlt =>
        have hne : b_n ≠ 0 := fun he => OrderedField.lt_irrefl 0 (he ▸ hlt)
        have hp := sq_pos_of_ne_zero hne
        rw [h_sq0] at hp
        exact False.elim (OrderedField.lt_irrefl 0 hp)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hp := sq_pos_of_ne_zero (ne_of_gt hgt)
          rw [h_sq0] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
    exact ⟨h_top_zero, h_bn0⟩

/-- **Flagship Theorem 2 (`invented_m122_mallinson_halbach_quadrature_superposition_exact_one_sided_flux_cancellation`)**:
    Superposing normal magnetization contribution `(b_0 s, b_0 c)` with `90°`-phase-shifted tangential
    contribution `(+b_0 s, +b_0 c)` on the working (`+z`) face and `(-b_0 s, -b_0 c)` on the back (`-z`)
    face yields exact vector field doubling `(2 b_0 s, 2 b_0 c)` on the working face and identically
    zero vector field `(0, 0)` on the back face without a single gram of back-iron. -/
theorem invented_m122_mallinson_halbach_quadrature_superposition_exact_one_sided_flux_cancellation
    (b_0 c s : F) :
    m122_halbachTopField b_0 b_0 c s = { bx := (2 * b_0) * s, bz := (2 * b_0) * c } ∧
    m122_halbachTopField b_0 b_0 c s = m122_vecScale 2 (m122_normalSheetField b_0 c s) ∧
    m122_halbachBotField b_0 b_0 c s = m122_vecZero := by
  have h2b : b_0 + b_0 = 2 * b_0 := by
    show b_0 + b_0 = ((1 : F) + 1) * b_0
    rw [add_mul, one_mul]
  have h_top1 : m122_halbachTopField b_0 b_0 c s =
      { bx := (2 * b_0) * s, bz := (2 * b_0) * c } := by
    unfold m122_halbachTopField m122_vecAdd m122_normalSheetField m122_tangentialSheetTopField
    dsimp only
    rw [← add_mul, ← add_mul, h2b]
  have h_top2 : m122_halbachTopField b_0 b_0 c s =
      m122_vecScale 2 (m122_normalSheetField b_0 c s) := by
    rw [h_top1]
    unfold m122_vecScale m122_normalSheetField
    dsimp only
    rw [mul_assoc, mul_assoc]
  have h_bot : m122_halbachBotField b_0 b_0 c s = m122_vecZero := by
    unfold m122_halbachBotField m122_vecAdd m122_normalSheetField
      m122_tangentialSheetBotField m122_vecZero
    dsimp only
    rw [add_neg_cancel, add_neg_cancel]
  exact ⟨h_top1, h_top2, h_bot⟩

/-- **Flagship Theorem 3 (`invented_m122_halbach_fourfold_working_force_density_and_energy_redirection`)**:
    Under unit-circle spatial quadrature `c^2 + s^2 = 1` and permeability `μ_0 > 0`:
    1. Total two-sided exterior magnetic field energy `|B_top|^2 + |B_bot|^2` equals `4 b_0^2 = 2 (2 b_0^2)`
       (doubled relative to one uniaxial component `2 b_0^2`),
    2. `100%` of that energy is concentrated on the working face (`|B_top|^2 = 4 b_0^2`, `|B_bot|^2 = 0`),
    3. Working-face Maxwell magnetic traction force density `|B_top|^2 / (2 μ_0)` is multiplied by an
       exact factor of `4` (`(2 b_0)^2 = 4 b_0^2`) relative to a uniaxial sheet while back-face traction is `0`. -/
theorem invented_m122_halbach_fourfold_working_force_density_and_energy_redirection
    {b_0 c s mu_0 : F} (h_unit : sq c + sq s = 1) (h_mu : (0 : F) < mu_0) :
    m122_fieldNormSq (m122_halbachTopField b_0 b_0 c s) = 4 * sq b_0 ∧
    m122_fieldNormSq (m122_halbachBotField b_0 b_0 c s) = 0 ∧
    m122_twoSidedFieldNormSqSum
      (m122_halbachTopField b_0 b_0 c s) (m122_halbachBotField b_0 b_0 c s) =
      2 * m122_twoSidedFieldNormSqSum
        (m122_halbachTopField b_0 0 c s) (m122_halbachBotField b_0 0 c s) ∧
    m122_maxwellTractionDensity mu_0 (m122_halbachTopField b_0 b_0 c s) =
      4 * m122_maxwellTractionDensity mu_0 (m122_halbachTopField b_0 0 c s) ∧
    m122_maxwellTractionDensity mu_0 (m122_halbachBotField b_0 b_0 c s) = 0 := by
  have _ := h_mu
  have h_sup :=
    invented_m122_mallinson_halbach_quadrature_superposition_exact_one_sided_flux_cancellation b_0 c s
  have h_uni :=
    invented_m122_uniaxial_magnetization_sheet_symmetric_two_sided_flux_leakage_nogo
      (b_n := b_0) h_unit
  have h_top_sq : m122_fieldNormSq (m122_halbachTopField b_0 b_0 c s) = 4 * sq b_0 := by
    rw [h_sup.1, m122_scaled_quadrature_norm_sq h_unit (2 * b_0), m122_sq_two_mul]
  have h_bot_sq : m122_fieldNormSq (m122_halbachBotField b_0 b_0 c s) = 0 := by
    rw [h_sup.2.2]
    exact (m122_field_norm_sq_eq_zero_iff m122_vecZero).mpr rfl
  have h_tot :
      m122_twoSidedFieldNormSqSum
        (m122_halbachTopField b_0 b_0 c s) (m122_halbachBotField b_0 b_0 c s) =
      2 * m122_twoSidedFieldNormSqSum
        (m122_halbachTopField b_0 0 c s) (m122_halbachBotField b_0 0 c s) := by
    unfold m122_twoSidedFieldNormSqSum
    rw [h_top_sq, h_bot_sq, add_zero, h_uni.1, h_uni.2.1]
    have h22 : (2 : F) * 2 = 4 := by
      show ((1 : F) + 1) * 2 = 2 + 2
      rw [add_mul, one_mul]
    have h2x : sq b_0 + sq b_0 = 2 * sq b_0 := by
      show sq b_0 + sq b_0 = ((1 : F) + 1) * sq b_0
      rw [add_mul, one_mul]
    rw [h2x, ← mul_assoc, h22]
  have h_trac_top :
      m122_maxwellTractionDensity mu_0 (m122_halbachTopField b_0 b_0 c s) =
        4 * m122_maxwellTractionDensity mu_0 (m122_halbachTopField b_0 0 c s) := by
    unfold m122_maxwellTractionDensity
    rw [h_top_sq, h_uni.1, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  have h_trac_bot :
      m122_maxwellTractionDensity mu_0 (m122_halbachBotField b_0 b_0 c s) = 0 := by
    unfold m122_maxwellTractionDensity
    rw [h_bot_sq, div_eq_mul_inv, zero_mul]
  exact ⟨h_top_sq, h_bot_sq, h_tot, h_trac_top, h_trac_bot⟩

/-- **Flagship Theorem 4 (`invented_m122_reverse_chirality_halbach_flips_active_face_from_top_to_bottom`)**:
    Reversing spatial magnetization rotation chirality (`M_x ↦ -M_x`, i.e., `b_t = -b_0` with `b_n = b_0`)
    under `c^2 + s^2 = 1` swaps the `100%` silent face and the `2×`-field (`4×`-force) active face:
    `B_top = (0, 0)` while `B_bot = (2 b_0 s, 2 b_0 c)` with `|B_bot|^2 = 4 b_0^2`. -/
theorem invented_m122_reverse_chirality_halbach_flips_active_face_from_top_to_bottom
    {b_0 c s : F} (h_unit : sq c + sq s = 1) :
    m122_halbachTopField b_0 (-b_0) c s = m122_vecZero ∧
    m122_fieldNormSq (m122_halbachTopField b_0 (-b_0) c s) = 0 ∧
    m122_halbachBotField b_0 (-b_0) c s = { bx := (2 * b_0) * s, bz := (2 * b_0) * c } ∧
    m122_fieldNormSq (m122_halbachBotField b_0 (-b_0) c s) = 4 * sq b_0 ∧
    m122_twoSidedFieldNormSqSum
      (m122_halbachTopField b_0 (-b_0) c s) (m122_halbachBotField b_0 (-b_0) c s) =
    m122_twoSidedFieldNormSqSum
      (m122_halbachTopField b_0 b_0 c s) (m122_halbachBotField b_0 b_0 c s) := by
  have h_top : m122_halbachTopField b_0 (-b_0) c s = m122_vecZero := by
    unfold m122_halbachTopField m122_vecAdd m122_normalSheetField
      m122_tangentialSheetTopField m122_vecZero
    dsimp only
    rw [neg_mul, neg_mul, add_neg_cancel, add_neg_cancel]
  have h_top_sq : m122_fieldNormSq (m122_halbachTopField b_0 (-b_0) c s) = 0 := by
    rw [h_top]
    exact (m122_field_norm_sq_eq_zero_iff m122_vecZero).mpr rfl
  have h2b : b_0 + b_0 = 2 * b_0 := by
    show b_0 + b_0 = ((1 : F) + 1) * b_0
    rw [add_mul, one_mul]
  have h_bot : m122_halbachBotField b_0 (-b_0) c s =
      { bx := (2 * b_0) * s, bz := (2 * b_0) * c } := by
    unfold m122_halbachBotField m122_vecAdd m122_normalSheetField m122_tangentialSheetBotField
    dsimp only
    rw [neg_mul, neg_mul, neg_neg, neg_neg, ← add_mul, ← add_mul, h2b]
  have h_bot_sq : m122_fieldNormSq (m122_halbachBotField b_0 (-b_0) c s) = 4 * sq b_0 := by
    rw [h_bot, m122_scaled_quadrature_norm_sq h_unit (2 * b_0), m122_sq_two_mul]
  have h_inv :
      m122_twoSidedFieldNormSqSum
        (m122_halbachTopField b_0 (-b_0) c s) (m122_halbachBotField b_0 (-b_0) c s) =
      m122_twoSidedFieldNormSqSum
        (m122_halbachTopField b_0 b_0 c s) (m122_halbachBotField b_0 b_0 c s) := by
    rw [m122_halbach_parallelogram_energy_orthogonality h_unit b_0 (-b_0),
        m122_halbach_parallelogram_energy_orthogonality h_unit b_0 b_0,
        m122_sq_neg]
  exact ⟨h_top, h_top_sq, h_bot, h_bot_sq, h_inv⟩

/-- **Flagship Theorem 5 (`invented_m122_halbach_dipole_cylinder_uniform_interior_field_zero_exterior_leakage`)**:
    Two concentric counter-rotatable `k = 1` Halbach dipole permanent-magnet cylinders with uniform
    interior bore fields `B_1` and `B_2` superpose to:
    1. Continuously steerable interior bore field `B_1 + B_2`,
    2. Identically zero exterior stray magnetic field `(0, 0)` and `0 W` electrical power at all angles,
    3. Exact `(0, 0)` interior field cancellation in antiparallel alignment (`B_2 = -B_1`), and
    4. Exact `2 B_1` (`4×` energy density) interior field doubling in parallel alignment (`B_2 = B_1`). -/
theorem invented_m122_halbach_dipole_cylinder_uniform_interior_field_zero_exterior_leakage
    (B_1 B_2 : M122FieldVec2D F) :
    let R1 := m122_mkIdealHalbachDipoleRing B_1
    let R2 := m122_mkIdealHalbachDipoleRing B_2
    let R_tot := m122_superposeHalbachDipoleRings R1 R2
    R_tot.B_int = m122_vecAdd B_1 B_2 ∧
    R_tot.B_ext = m122_vecZero ∧
    R_tot.P_elec = 0 ∧
    (m122_superposeHalbachDipoleRings R1 (m122_mkIdealHalbachDipoleRing (m122_vecNeg B_1))).B_int =
      m122_vecZero ∧
    (m122_superposeHalbachDipoleRings R1 R1).B_int = m122_vecScale 2 B_1 ∧
    m122_fieldNormSq (m122_superposeHalbachDipoleRings R1 R1).B_int = 4 * m122_fieldNormSq B_1 := by
  have h2x : ∀ x : F, x + x = 2 * x := fun x => by
    show x + x = ((1 : F) + 1) * x
    rw [add_mul, one_mul]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold m122_superposeHalbachDipoleRings m122_mkIdealHalbachDipoleRing
      m122_vecAdd m122_vecZero
    dsimp only
    rw [add_zero]
  · unfold m122_superposeHalbachDipoleRings m122_mkIdealHalbachDipoleRing
    dsimp only
    exact add_zero 0
  · unfold m122_superposeHalbachDipoleRings m122_mkIdealHalbachDipoleRing
      m122_vecAdd m122_vecNeg m122_vecZero
    dsimp only
    rw [add_neg_cancel, add_neg_cancel]
  · unfold m122_superposeHalbachDipoleRings m122_mkIdealHalbachDipoleRing
      m122_vecAdd m122_vecScale
    dsimp only
    rw [h2x, h2x]
  · unfold m122_superposeHalbachDipoleRings m122_mkIdealHalbachDipoleRing
      m122_vecAdd m122_fieldNormSq
    dsimp only
    rw [h2x, h2x, m122_sq_two_mul, m122_sq_two_mul, ← mul_add]

/-- **Flagship Theorem 6 (`invented_m122_ideal_sinusoidal_halbach_rotor_zero_cogging_torque_orthogonality`)**:
    Zero-cogging-torque orthogonality of an ideal sinusoidal / slotless Halbach permanent-magnet rotor:
    1. Against any slotless / ironless stator (`∂Λ/∂θ = 0` at every quadrature node), net cogging torque
       vanishes identically (`0`) at every rotor position even at `0` RPM, and
    2. Against any mismatched slotted-stator permeance harmonic derivative whose half-period / antipodal
       quadrature nodes `(g_k, -g_k)` oscillate orthogonally across symmetric Halbach pole pairs `p_k`
       (or odd rotor harmonic `(h_k, -h_k)` against symmetric permeance `s_k`), the quadrature cogging
       sum cancels identically to `0`. -/
theorem invented_m122_ideal_sinusoidal_halbach_rotor_zero_cogging_torque_orthogonality
    (N : Nat) (rotorProfile : Fin N → F)
    (statorSlotless : Fin N → F)
    (h_slotless : ∀ k : Fin N, statorSlotless k = 0)
    (p g h s : Fin N → F) :
    m122_coggingTorqueQuadratureSum N rotorProfile statorSlotless = 0 ∧
    (m122_coggingTorqueQuadratureSum N p g +
      m122_coggingTorqueQuadratureSum N p (fun k => -(g k))) = 0 ∧
    (m122_coggingTorqueQuadratureSum N h s +
      m122_coggingTorqueQuadratureSum N (fun k => -(h k)) s) = 0 := by
  unfold m122_coggingTorqueQuadratureSum
  have h1 : finSum N (fun k => rotorProfile k * statorSlotless k) = 0 := by
    calc finSum N (fun k => rotorProfile k * statorSlotless k)
      _ = finSum N (fun _ => (0 : F)) :=
          finSum_congr (fun k => by rw [h_slotless k, mul_zero])
      _ = 0 := finSum_zero N
  have h2 :
      finSum N (fun k => p k * g k) + finSum N (fun k => p k * (-(g k))) = 0 := by
    rw [← finSum_add]
    calc finSum N (fun k => p k * g k + p k * (-(g k)))
      _ = finSum N (fun _ => (0 : F)) :=
          finSum_congr (fun k => by rw [← mul_add, add_neg_cancel, mul_zero])
      _ = 0 := finSum_zero N
  have h3 :
      finSum N (fun k => h k * s k) + finSum N (fun k => (-(h k)) * s k) = 0 := by
    rw [← finSum_add]
    calc finSum N (fun k => h k * s k + (-(h k)) * s k)
      _ = finSum N (fun _ => (0 : F)) :=
          finSum_congr (fun k => by rw [← add_mul, add_neg_cancel, zero_mul])
      _ = 0 := finSum_zero N
  exact ⟨h1, h2, h3⟩

/-- **Flagship Theorem 7 (`invented_m122_discrete_four_segment_90deg_halbach_fundamental_gain_bound`)**:
    Discrete 4-segment (`90°`-step) practical industrial Halbach array fundamental gain:
    1. Working-face fundamental equals `((4 sin(π/4)) / π) B_ideal` while back-face fundamental vanishes (`0`),
    2. Since `1 / 2 < sin(π/4) < π / 4` (and `π > 0`, `B_ideal > 0`), the 4-segment Halbach fundamental
       strictly exceeds the conventional 2-segment alternating N-S array `(2 / π) B_ideal` of identical
       magnet volume while remaining strictly bounded by the continuous ideal sheet `B_ideal`, and
    3. At the exact `45°` geometric identity `2 sin^2(π/4) = 1`, squared working fundamental (and thus
       fundamental Maxwell force density) is **exactly `2×`** that of the conventional N-S block array
       (`B_4seg^2 = 2 B_NS^2 = (8 / π^2) B_ideal^2`). -/
theorem invented_m122_discrete_four_segment_90deg_halbach_fundamental_gain_bound
    {s_pi4 pi_val B_ideal : F}
    (h_pi : (0 : F) < pi_val)
    (h_B : (0 : F) < B_ideal)
    (h_s_low : (1 : F) / 2 < s_pi4)
    (h_s_high : s_pi4 < pi_val / 4) :
    m122_halbachFourSegWorkingFundamental s_pi4 pi_val B_ideal =
      ((4 * s_pi4) / pi_val) * B_ideal ∧
    m122_halbachFourSegBackFundamental s_pi4 pi_val B_ideal = 0 ∧
    m122_nsTwoSegFundamental pi_val B_ideal <
      m122_halbachFourSegWorkingFundamental s_pi4 pi_val B_ideal ∧
    m122_halbachFourSegWorkingFundamental s_pi4 pi_val B_ideal < B_ideal ∧
    (2 * sq s_pi4 = 1 →
      sq (m122_halbachFourSegWorkingFundamental s_pi4 pi_val B_ideal) =
        2 * sq (m122_nsTwoSegFundamental pi_val B_ideal) ∧
      sq (m122_halbachFourSegWorkingFundamental s_pi4 pi_val B_ideal) =
        (m122_eight / sq pi_val) * sq B_ideal) := by
  have h_pi_ne : pi_val ≠ 0 := ne_of_gt h_pi
  have h22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * 2 = 2 + 2
    rw [add_mul, one_mul]
  have h_work :
      m122_halbachFourSegWorkingFundamental s_pi4 pi_val B_ideal =
        ((4 * s_pi4) / pi_val) * B_ideal := by
    unfold m122_halbachFourSegWorkingFundamental
      m122_halbachFourSegNormalContrib m122_halbachFourSegTangentialContrib
    rw [← add_mul, div_eq_mul_inv (2 * s_pi4), ← add_mul]
    have h4s : 2 * s_pi4 + 2 * s_pi4 = 4 * s_pi4 := by
      have h2x : (2 * s_pi4) + (2 * s_pi4) = 2 * (2 * s_pi4) := by
        show (2 * s_pi4) + (2 * s_pi4) = ((1 : F) + 1) * (2 * s_pi4)
        rw [add_mul, one_mul]
      rw [h2x, ← mul_assoc, h22]
    rw [h4s, ← div_eq_mul_inv]
  have h_back : m122_halbachFourSegBackFundamental s_pi4 pi_val B_ideal = 0 := by
    unfold m122_halbachFourSegBackFundamental
      m122_halbachFourSegNormalContrib m122_halbachFourSegTangentialContrib
    exact sub_self _
  have h_gt_ns :
      m122_nsTwoSegFundamental pi_val B_ideal <
        m122_halbachFourSegWorkingFundamental s_pi4 pi_val B_ideal := by
    rw [h_work]
    unfold m122_nsTwoSegFundamental
    apply mul_lt_mul_of_pos_right _ h_B
    rw [div_eq_mul_inv 2, div_eq_mul_inv (4 * s_pi4)]
    apply mul_lt_mul_of_pos_right _ (inv_pos h_pi)
    have hm : 4 * ((1 : F) / 2) < 4 * s_pi4 := mul_lt_mul_of_pos_left h_s_low four_pos
    have h4_half : (4 : F) * ((1 : F) / 2) = 2 := by
      rw [← h22, mul_assoc, mul_div_cancel_left 1 two_ne_zero, mul_one]
    rw [h4_half] at hm
    exact hm
  have h_lt_ideal :
      m122_halbachFourSegWorkingFundamental s_pi4 pi_val B_ideal < B_ideal := by
    rw [h_work]
    have h4s_lt : 4 * s_pi4 < pi_val := by
      have hm : 4 * s_pi4 < 4 * (pi_val / 4) := mul_lt_mul_of_pos_left h_s_high four_pos
      rw [mul_div_cancel_left pi_val four_ne_zero] at hm
      exact hm
    have h_ratio_lt : (4 * s_pi4) / pi_val < 1 := by
      have hm : (4 * s_pi4) * inv pi_val < pi_val * inv pi_val :=
        mul_lt_mul_of_pos_right h4s_lt (inv_pos h_pi)
      rw [mul_inv_cancel h_pi_ne, ← div_eq_mul_inv] at hm
      exact hm
    have h_mul := mul_lt_mul_of_pos_right h_ratio_lt h_B
    rw [one_mul] at h_mul
    exact h_mul
  refine ⟨h_work, h_back, h_gt_ns, h_lt_ideal, ?_⟩
  intro h_sq45
  rw [h_work]
  unfold m122_nsTwoSegFundamental
  rw [m122_sq_mul, m122_sq_mul, m122_sq_div h_pi_ne, m122_sq_div h_pi_ne]
  have h_sq4s : sq (4 * s_pi4) = m122_eight := by
    rw [m122_sq_mul]
    have h16 : sq (4 : F) = m122_eight * 2 := by
      unfold sq m122_eight
      calc (4 : F) * 4
        _ = 4 * (2 + 2) := rfl
        _ = 4 * 2 + 4 * 2 := mul_add 4 2 2
        _ = (4 + 4) * 2 := (add_mul 4 4 2).symm
    rw [h16, mul_assoc, h_sq45, mul_one]
  have h_eight_eq : m122_eight = 2 * sq (2 : F) := by
    unfold m122_eight sq
    rw [h22]
    show (4 : F) + 4 = ((1 : F) + 1) * 4
    rw [add_mul, one_mul]
  rw [h_sq4s]
  refine ⟨?_, rfl⟩
  rw [h_eight_eq, div_eq_mul_inv (2 * sq 2), mul_assoc 2 (sq 2) (inv (sq pi_val)),
      ← div_eq_mul_inv (sq 2), mul_assoc]

/-- **Flagship Theorem 8 (`invented_m122_flux_concentrator_tapered_pole_shoe_flux_density_amplification`)**:
    Tapered soft-iron flux-concentrator pole shoe (`0 < A_gap < A_mag`, `0 < μ_0`):
    1. Under flux conservation `B_mag A_mag = B_gap A_gap + Φ_leak` with leakage below the taper margin
       `Φ_leak < B_mag (A_mag - A_gap)` (in particular for zero leakage `Φ_leak = 0` when `B_mag > 0`),
       gap flux density is strictly amplified (`B_mag < B_gap`), and
    2. For any nonzero delivered working-gap flux `Φ_gap ≠ 0`, Maxwell pull force scales inversely
       with pole area (`F_conc = (A_mag / A_gap) F_unconc`) so `F_unconcentrated < F_concentrated`. -/
theorem invented_m122_flux_concentrator_tapered_pole_shoe_flux_density_amplification
    {B_mag B_gap A_mag A_gap Phi_leak Phi_gap mu_0 : F}
    (h_mu : (0 : F) < mu_0)
    (h_Agap_pos : (0 : F) < A_gap)
    (h_taper : A_gap < A_mag)
    (h_flux_cons : B_mag * A_mag = B_gap * A_gap + Phi_leak)
    (h_leak_margin : Phi_leak < B_mag * (A_mag - A_gap))
    (h_Phi_ne : Phi_gap ≠ 0) :
    B_mag < B_gap ∧
    m122_maxwellGapPullForce Phi_gap mu_0 A_gap =
      (A_mag / A_gap) * m122_maxwellGapPullForce Phi_gap mu_0 A_mag ∧
    m122_maxwellGapPullForce Phi_gap mu_0 A_mag <
      m122_maxwellGapPullForce Phi_gap mu_0 A_gap := by
  have h_Amag_pos : (0 : F) < A_mag := OrderedField.lt_trans h_Agap_pos h_taper
  have h_B_amp : B_mag < B_gap := by
    have h_prod : B_mag * A_gap < B_gap * A_gap := by
      apply lt_of_sub_pos
      have h_sub_id : B_gap * A_gap - B_mag * A_gap = B_mag * (A_mag - A_gap) - Phi_leak := by
        have h_bg : B_gap * A_gap = B_mag * A_mag - Phi_leak := by
          rw [h_flux_cons, add_sub_cancel]
        rw [h_bg, mul_sub]
        rw [sub_eq_add_neg (B_mag * A_mag) Phi_leak, sub_eq_add_neg _ (B_mag * A_gap),
            add_assoc, add_comm (-Phi_leak) (-(B_mag * A_gap)), ← add_assoc,
            ← sub_eq_add_neg, ← sub_eq_add_neg]
      rw [h_sub_id]
      exact sub_pos_of_lt h_leak_margin
    have hm := mul_lt_mul_of_pos_right h_prod (inv_pos h_Agap_pos)
    rw [mul_assoc, mul_inv_cancel (ne_of_gt h_Agap_pos), mul_one,
        mul_assoc, mul_inv_cancel (ne_of_gt h_Agap_pos), mul_one] at hm
    exact hm
  have h2mu_pos : (0 : F) < 2 * mu_0 := OrderedField.mul_pos two_pos h_mu
  have h2mu_ne : 2 * mu_0 ≠ 0 := ne_of_gt h2mu_pos
  have hAgap_ne : A_gap ≠ 0 := ne_of_gt h_Agap_pos
  have hAmag_ne : A_mag ≠ 0 := ne_of_gt h_Amag_pos
  have h_ratio :
      m122_maxwellGapPullForce Phi_gap mu_0 A_gap =
        (A_mag / A_gap) * m122_maxwellGapPullForce Phi_gap mu_0 A_mag := by
    unfold m122_maxwellGapPullForce
    apply Eq.symm
    apply (eq_div_iff_mul_eq (mul_ne_zero h2mu_ne hAgap_ne)).mpr
    calc (2 * mu_0 * A_gap) * ((A_mag / A_gap) * (sq Phi_gap / (2 * mu_0 * A_mag)))
      _ = (2 * mu_0) * ((A_gap * (A_mag / A_gap)) * (sq Phi_gap / (2 * mu_0 * A_mag))) := by
          rw [mul_assoc (2 * mu_0) A_gap _, ← mul_assoc A_gap (A_mag / A_gap) _]
      _ = (2 * mu_0 * A_mag) * (sq Phi_gap / (2 * mu_0 * A_mag)) := by
          rw [mul_div_cancel_left A_mag hAgap_ne, ← mul_assoc]
      _ = sq Phi_gap := mul_div_cancel_left (sq Phi_gap) (mul_ne_zero h2mu_ne hAmag_ne)
  have h_force_lt :
      m122_maxwellGapPullForce Phi_gap mu_0 A_mag <
        m122_maxwellGapPullForce Phi_gap mu_0 A_gap := by
    unfold m122_maxwellGapPullForce
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_lt_mul_of_pos_left _ (sq_pos_of_ne_zero h_Phi_ne)
    apply m122_inv_lt_inv_of_pos (OrderedField.mul_pos h2mu_pos h_Agap_pos)
    exact mul_lt_mul_of_pos_left h_taper h2mu_pos
  exact ⟨h_B_amp, h_ratio, h_force_lt⟩

/-- **Flagship Theorem 9 (`invented_m122_switchable_permanent_magnet_workholding_clamp_on_off_reluctance_routing`)**:
    Two-rotor mechanical permanent-magnet industrial lifting & workholding clamp (`Φ_1 = Φ_m`, `Φ_2 = ±Φ_m`):
    1. In the `ON` parallel state (`Φ_2 = Φ_m ≠ 0`), net source flux is `2 Φ_m`, clamping force across
       a closed steel-plate interface (`R_gap = 0`, `R_shunt > 0`) is
       `F_ON = (2 Φ_m)^2 / (2 μ_0 A_gap) = (4 Φ_m^2) / (2 μ_0 A_gap) > 0`, and electrical power is `0 W`;
    2. Rotating one magnet `180°` (`Φ_2 = -Φ_m`) routes all flux internally through the pole bridge so
       net source flux `Φ_net = 0`, airgap flux `Φ_gap = 0` across ANY reluctance network `R_shunt + R_gap > 0`,
       and clamping force `F_OFF = 0` identically for effortless workpiece release. -/
theorem invented_m122_switchable_permanent_magnet_workholding_clamp_on_off_reluctance_routing
    {Phi_m mu_0 A_gap R_shunt R_gap : F}
    (h_Phi : Phi_m ≠ 0)
    (h_mu : (0 : F) < mu_0)
    (h_A : (0 : F) < A_gap)
    (h_shunt : (0 : F) < R_shunt)
    (h_rel_sum : (0 : F) < R_shunt + R_gap) :
    let clamp_ON : M122SwitchableMagneticClamp F :=
      { Phi_1 := Phi_m, Phi_2 := Phi_m, mu_0 := mu_0, A_gap := A_gap, P_elec := 0 }
    let clamp_OFF : M122SwitchableMagneticClamp F :=
      { Phi_1 := Phi_m, Phi_2 := -Phi_m, mu_0 := mu_0, A_gap := A_gap, P_elec := 0 }
    m122_clampNetSourceFlux clamp_ON.Phi_1 clamp_ON.Phi_2 = 2 * Phi_m ∧
    m122_clampReluctanceDividerGapFlux R_shunt 0 clamp_ON.Phi_1 clamp_ON.Phi_2 = 2 * Phi_m ∧
    m122_maxwellGapPullForce
      (m122_clampNetSourceFlux clamp_ON.Phi_1 clamp_ON.Phi_2) mu_0 A_gap =
      (4 * sq Phi_m) / (2 * mu_0 * A_gap) ∧
    (0 : F) < m122_maxwellGapPullForce
      (m122_clampNetSourceFlux clamp_ON.Phi_1 clamp_ON.Phi_2) mu_0 A_gap ∧
    clamp_ON.P_elec = 0 ∧
    m122_clampNetSourceFlux clamp_OFF.Phi_1 clamp_OFF.Phi_2 = 0 ∧
    m122_clampReluctanceDividerGapFlux R_shunt R_gap clamp_OFF.Phi_1 clamp_OFF.Phi_2 = 0 ∧
    m122_maxwellGapPullForce
      (m122_clampNetSourceFlux clamp_OFF.Phi_1 clamp_OFF.Phi_2) mu_0 A_gap = 0 ∧
    clamp_OFF.P_elec = 0 := by
  have _ := h_rel_sum
  have h_net_on : m122_clampNetSourceFlux Phi_m Phi_m = 2 * Phi_m := by
    unfold m122_clampNetSourceFlux
    show Phi_m + Phi_m = ((1 : F) + 1) * Phi_m
    rw [add_mul, one_mul]
  have h_div_on : m122_clampReluctanceDividerGapFlux R_shunt 0 Phi_m Phi_m = 2 * Phi_m := by
    unfold m122_clampReluctanceDividerGapFlux
    rw [add_zero, div_eq_mul_inv, mul_inv_cancel (ne_of_gt h_shunt), one_mul, h_net_on]
  have h_force_on_eq :
      m122_maxwellGapPullForce (m122_clampNetSourceFlux Phi_m Phi_m) mu_0 A_gap =
        (4 * sq Phi_m) / (2 * mu_0 * A_gap) := by
    unfold m122_maxwellGapPullForce
    rw [h_net_on, m122_sq_two_mul]
  have h_force_on_pos :
      (0 : F) < m122_maxwellGapPullForce (m122_clampNetSourceFlux Phi_m Phi_m) mu_0 A_gap := by
    rw [h_force_on_eq]
    exact div_pos
      (OrderedField.mul_pos four_pos (sq_pos_of_ne_zero h_Phi))
      (OrderedField.mul_pos (OrderedField.mul_pos two_pos h_mu) h_A)
  have h_net_off : m122_clampNetSourceFlux Phi_m (-Phi_m) = 0 := by
    unfold m122_clampNetSourceFlux
    exact add_neg_cancel Phi_m
  have h_div_off :
      m122_clampReluctanceDividerGapFlux R_shunt R_gap Phi_m (-Phi_m) = 0 := by
    unfold m122_clampReluctanceDividerGapFlux
    rw [h_net_off, mul_zero]
  have h_force_off :
      m122_maxwellGapPullForce (m122_clampNetSourceFlux Phi_m (-Phi_m)) mu_0 A_gap = 0 := by
    unfold m122_maxwellGapPullForce
    rw [h_net_off]
    unfold sq
    rw [mul_zero, div_eq_mul_inv, zero_mul]
  exact ⟨h_net_on, h_div_on, h_force_on_eq, h_force_on_pos, rfl,
         h_net_off, h_div_off, h_force_off, rfl⟩

/-- **Flagship Theorem 10 (`invented_m122_switchable_clamp_finite_actuation_work_vs_unbounded_holding_impulse`)**:
    Switching a permanent-magnet clamp requires bounded one-time mechanical lever work `W_switch`, yet:
    1. Delivers strictly positive load-holding impulse `F_ON · T_hold > 0` for every `T_hold > 0` with
       identically `0` cumulative electrical battery drain (`m122_clampHoldElectricalEnergy T_hold = 0`), and
    2. Exceeds ANY arbitrarily large target holding impulse `J_target` at constructive positive holding
       duration `T_hold = (J_target^2 + 1) / F_ON > 0` while total expended energy stays fixed at `W_switch`
       (whereas an equivalent DC electromagnet of coil power `P_coil > 0` drains `P_coil · T_hold > E_batt`
       exceeding any finite battery capacity `E_batt`). -/
theorem invented_m122_switchable_clamp_finite_actuation_work_vs_unbounded_holding_impulse
    {F_ON W_switch P_coil : F}
    (h_F : (0 : F) < F_ON)
    (h_Pcoil : (0 : F) < P_coil)
    (J_target E_batt : F) :
    (∀ T_hold : F, (0 : F) < T_hold →
      (0 : F) < m122_clampHoldingImpulse F_ON T_hold ∧
      m122_clampHoldElectricalEnergy T_hold = 0 ∧
      W_switch + m122_clampHoldElectricalEnergy T_hold = W_switch) ∧
    (let T_witness := (sq J_target + 1) / F_ON
     (0 : F) < T_witness ∧
     J_target < m122_clampHoldingImpulse F_ON T_witness ∧
     m122_clampHoldElectricalEnergy T_witness = 0) ∧
    (let T_drain := (sq E_batt + 1) / P_coil
     (0 : F) < T_drain ∧
     E_batt < P_coil * T_drain ∧
     m122_clampHoldElectricalEnergy T_drain = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T_hold hT
    unfold m122_clampHoldingImpulse m122_clampHoldElectricalEnergy
    have h0 : (0 : F) * T_hold = 0 := zero_mul T_hold
    refine ⟨OrderedField.mul_pos h_F hT, h0, ?_⟩
    rw [h0, add_zero]
  · dsimp only
    have hJ := m122_lt_sq_add_one J_target
    have hT_pos : (0 : F) < (sq J_target + 1) / F_ON := div_pos hJ.2 h_F
    unfold m122_clampHoldingImpulse m122_clampHoldElectricalEnergy
    rw [mul_div_cancel_left (sq J_target + 1) (ne_of_gt h_F), zero_mul]
    exact ⟨hT_pos, hJ.1, rfl⟩
  · dsimp only
    have hE := m122_lt_sq_add_one E_batt
    have hTd_pos : (0 : F) < (sq E_batt + 1) / P_coil := div_pos hE.2 h_Pcoil
    unfold m122_clampHoldElectricalEnergy
    rw [mul_div_cancel_left (sq E_batt + 1) (ne_of_gt h_Pcoil), zero_mul]
    exact ⟨hTd_pos, hE.1, rfl⟩

/-- **Flagship Theorem 11 (`invented_m122_imperfect_halbach_amplitude_mismatch_back_leakage_quadratic_suppression`)**:
    Second-order manufacturing robustness of one-sided Halbach arrays: if tangential and normal
    magnetizations differ by tolerance `δ` (`b_t = b_0 + δ`, `b_n = b_0 - δ`) under `c^2 + s^2 = 1`:
    1. Working-face squared field density remains invariant at `4 b_0^2`,
    2. Back-face stray squared field density is suppressed quadratically to `4 δ^2`, and
    3. For `b_0 ≠ 0`, the back-to-working leakage energy/force ratio is `(δ / b_0)^2` (second-order small!). -/
theorem invented_m122_imperfect_halbach_amplitude_mismatch_back_leakage_quadratic_suppression
    {b_0 delta c s : F} (h_unit : sq c + sq s = 1) :
    m122_fieldNormSq (m122_halbachTopField (b_0 - delta) (b_0 + delta) c s) = 4 * sq b_0 ∧
    m122_fieldNormSq (m122_halbachBotField (b_0 - delta) (b_0 + delta) c s) = 4 * sq delta ∧
    (b_0 ≠ 0 →
      m122_fieldNormSq (m122_halbachBotField (b_0 - delta) (b_0 + delta) c s) /
        m122_fieldNormSq (m122_halbachTopField (b_0 - delta) (b_0 + delta) c s) =
      sq (delta / b_0)) := by
  have h2x : ∀ x : F, x + x = 2 * x := fun x => by
    show x + x = ((1 : F) + 1) * x
    rw [add_mul, one_mul]
  have h_sum : (b_0 - delta) + (b_0 + delta) = 2 * b_0 := by
    rw [sub_eq_add_neg, add_add_add_comm, neg_add_cancel, add_zero, h2x]
  have h_diff : (b_0 - delta) - (b_0 + delta) = -(2 * delta) := by
    rw [sub_eq_add_neg (b_0 - delta) (b_0 + delta), sub_eq_add_neg b_0 delta,
        neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← neg_add, h2x]
  have h_top_vec :
      m122_halbachTopField (b_0 - delta) (b_0 + delta) c s =
        { bx := (2 * b_0) * s, bz := (2 * b_0) * c } := by
    unfold m122_halbachTopField m122_vecAdd m122_normalSheetField m122_tangentialSheetTopField
    dsimp only
    rw [← add_mul, ← add_mul, h_sum]
  have h_bot_vec :
      m122_halbachBotField (b_0 - delta) (b_0 + delta) c s =
        { bx := (-(2 * delta)) * s, bz := (-(2 * delta)) * c } := by
    unfold m122_halbachBotField m122_vecAdd m122_normalSheetField m122_tangentialSheetBotField
    dsimp only
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_mul, ← sub_mul, h_diff]
  have h_top_sq :
      m122_fieldNormSq (m122_halbachTopField (b_0 - delta) (b_0 + delta) c s) = 4 * sq b_0 := by
    rw [h_top_vec, m122_scaled_quadrature_norm_sq h_unit (2 * b_0), m122_sq_two_mul]
  have h_bot_sq :
      m122_fieldNormSq (m122_halbachBotField (b_0 - delta) (b_0 + delta) c s) = 4 * sq delta := by
    rw [h_bot_vec, m122_scaled_quadrature_norm_sq h_unit (-(2 * delta)),
        m122_sq_neg, m122_sq_two_mul]
  refine ⟨h_top_sq, h_bot_sq, ?_⟩
  intro hb0
  rw [h_bot_sq, h_top_sq, m122_sq_div hb0]
  have h_sqb_ne : sq b_0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hb0)
  apply Eq.symm
  apply (eq_div_iff_mul_eq (mul_ne_zero four_ne_zero h_sqb_ne)).mpr
  calc (4 * sq b_0) * (sq delta / sq b_0)
    _ = 4 * (sq b_0 * (sq delta / sq b_0)) := mul_assoc 4 (sq b_0) _
    _ = 4 * sq delta := by rw [mul_div_cancel_left (sq delta) h_sqb_ne]

/-- **Flagship Theorem 12 (`invented_m122_concrete_halbach_fourfold_force_and_switchable_clamp_rational_witness`)**:
    Concrete rational witness valid over EVERY `OrderedField F`:
    1. At `(c, s) = (3/5, 4/5)`, `b_0 = 1`, `μ_0 = 1`, Mallinson-Halbach superposition achieves
       `(0, 0)` back-face field and `4×` working-face Maxwell traction density (`2` vs. `1/2` uniaxial),
    2. Tapered pole-shoe concentration from `A_mag = 3` to `A_gap = A_mag / 3 = 1` multiplies pull force
       by an exact factor of `3` (`F_conc = 3 F_unconc = 1/2`), and
    3. Switching a 2-rotor permanent-magnet clamp (`Φ_m = 1`, `μ_0 = 1`, `A_gap = 1`) transitions
       clamping pull force cleanly between `F_ON = 2 > 0` and `F_OFF = 0` at `0 W` electrical power. -/
theorem invented_m122_concrete_halbach_fourfold_force_and_switchable_clamp_rational_witness :
    let c_w : F := (3 : F) / m122_five
    let s_w : F := (4 : F) / m122_five
    sq c_w + sq s_w = 1 ∧
    m122_halbachBotField 1 1 c_w s_w = m122_vecZero ∧
    m122_maxwellTractionDensity 1 (m122_halbachTopField 1 1 c_w s_w) =
      4 * m122_maxwellTractionDensity 1 (m122_halbachTopField 1 0 c_w s_w) ∧
    m122_maxwellTractionDensity 1 (m122_halbachTopField 1 1 c_w s_w) = 2 ∧
    m122_maxwellGapPullForce (1 : F) 1 ((3 : F) / 3) =
      3 * m122_maxwellGapPullForce (1 : F) 1 3 ∧
    m122_maxwellGapPullForce (m122_clampNetSourceFlux (1 : F) 1) 1 1 = 2 ∧
    (0 : F) < m122_maxwellGapPullForce (m122_clampNetSourceFlux (1 : F) 1) 1 1 ∧
    m122_maxwellGapPullForce (m122_clampNetSourceFlux (1 : F) (-1)) 1 1 = 0 := by
  dsimp only
  have h_unit := m122_pythagorean_three_four_five_unit_quadrature (F := F)
  have h_sup :=
    invented_m122_mallinson_halbach_quadrature_superposition_exact_one_sided_flux_cancellation
      (1 : F) ((3 : F) / m122_five) ((4 : F) / m122_five)
  have h_one_pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h_four :=
    invented_m122_halbach_fourfold_working_force_density_and_energy_redirection
      (b_0 := (1 : F)) h_unit h_one_pos
  have h22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * 2 = 2 + 2
    rw [add_mul, one_mul]
  have h_trac_val :
      m122_maxwellTractionDensity 1
        (m122_halbachTopField 1 1 ((3 : F) / m122_five) ((4 : F) / m122_five)) = 2 := by
    unfold m122_maxwellTractionDensity
    rw [h_four.1]
    unfold sq
    rw [mul_one, mul_one, mul_one, ← h22, mul_div_cancel_right 2 two_ne_zero]
  have h_3div3 : (3 : F) / 3 = 1 := by
    rw [div_eq_mul_inv]
    exact mul_inv_cancel m122_three_ne_zero
  have h13 : (1 : F) < 3 := by
    apply lt_of_sub_pos
    show (0 : F) < ((2 : F) + 1) - 1
    rw [add_sub_cancel]
    exact two_pos
  have h_pole_3x :
      m122_maxwellGapPullForce (1 : F) 1 ((3 : F) / 3) =
        3 * m122_maxwellGapPullForce (1 : F) 1 3 := by
    have h_amp :=
      invented_m122_flux_concentrator_tapered_pole_shoe_flux_density_amplification
        (B_mag := 1) (B_gap := 3) (A_mag := 3) (A_gap := (3 : F) / 3)
        (Phi_leak := 0) (Phi_gap := 1) (mu_0 := 1)
        h_one_pos
        (by rw [h_3div3]; exact h_one_pos)
        (by rw [h_3div3]; exact h13)
        (by rw [h_3div3, one_mul, mul_one, add_zero])
        (by rw [h_3div3, one_mul]; exact sub_pos_of_lt h13)
        (ne_of_gt h_one_pos)
    rw [h_amp.2.1, h_3div3, div_eq_mul_inv 3 1]
    have h_inv1 : inv (1 : F) = 1 := by
      calc inv (1 : F)
        _ = (1 : F) * inv 1 := (one_mul (inv 1)).symm
        _ = 1 := mul_inv_cancel (ne_of_gt h_one_pos)
    rw [h_inv1, mul_one]
  have h_clamp_on :
      m122_maxwellGapPullForce (m122_clampNetSourceFlux (1 : F) 1) 1 1 = 2 := by
    unfold m122_maxwellGapPullForce m122_clampNetSourceFlux sq
    show ((2 : F) * 2) / (2 * 1 * 1) = 2
    rw [mul_one, mul_one, mul_div_cancel_right 2 two_ne_zero]
  have h_clamp_off :
      m122_maxwellGapPullForce (m122_clampNetSourceFlux (1 : F) (-1)) 1 1 = 0 := by
    unfold m122_maxwellGapPullForce m122_clampNetSourceFlux sq
    rw [add_neg_cancel, mul_zero, div_eq_mul_inv, zero_mul]
  refine ⟨h_unit, h_sup.2.2, h_four.2.2.2.1, h_trac_val, h_pole_3x, h_clamp_on, ?_, h_clamp_off⟩
  rw [h_clamp_on]
  exact two_pos

end OneSidedHalbachFluxConcentrationAndSwitchableMagneticClampModule
