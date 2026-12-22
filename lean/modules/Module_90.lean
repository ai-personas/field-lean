/-! ## Module 90: Shattering "Zero Spatial Environmental Temperature Gradient (`∇T_env = 0`) Means Zero Thermoelectric or Pyroelectric Power" via Phase-Change Thermal-Inertia Breathing Engines & Olsen Pyroelectric Cycles (`Init`-Only, Zero `Classical.choice`) -/

section ThermalBreathingPhaseChangeDiurnalAmbientTemperatureSwingGeneratorModule

variable {F : Type u} [OrderedField F]

/-! ### Part I: Constructive Ordered-Field & Cross-Multiplication Helpers (`m90_...`) -/

/-- Constructive doubling identity `2 * x = x + x`. -/
private theorem m90_two_mul (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x; rw [add_mul, one_mul]

/-- Right-multiplication numerator grouping `(a / b) * c = (a * c) / b`. -/
private theorem m90_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc a (inv b) c, mul_comm (inv b) c, ← mul_assoc a c (inv b)]

/-- Nonnegative numerator divided by strictly positive denominator is nonnegative. -/
private theorem m90_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]; exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Nonnegative left-multiplication preserves weak inequality `a ≤ b → c * a ≤ c * b`. -/
private theorem m90_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp; rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

/-- Exact cleared-denominator identity `((c / d) - (a / b)) * (b * d) = c * b - a * d`. -/
theorem m90_frac_diff_mul_denoms {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    ((c / d) - (a / b)) * (b * d) = c * b - a * d := by
  calc ((c / d) - (a / b)) * (b * d)
    _ = (c / d) * (b * d) - (a / b) * (b * d) := sub_mul (c / d) (a / b) (b * d)
    _ = ((c / d) * d) * b - ((a / b) * b) * d := by
        rw [mul_comm b d, ← mul_assoc (c / d) d b, mul_comm d b, ← mul_assoc (a / b) b d]
    _ = c * b - a * d := by rw [div_mul_cancel c hd, div_mul_cancel a hb]

/-- Strict cross-multiplication comparison `a * d < c * b → a / b < c / d` for `b, d > 0`. -/
theorem m90_cross_mul_lt_div {a b c d : F}
    (hb : (0 : F) < b) (hd : (0 : F) < d) (h : a * d < c * b) :
    a / b < c / d := by
  have hbd_pos : (0 : F) < b * d := OrderedField.mul_pos hb hd
  apply lt_of_sub_pos
  have hid : (c / d) - (a / b) = (c * b - a * d) / (b * d) := by
    calc (c / d) - (a / b)
      _ = (((c / d) - (a / b)) * (b * d)) / (b * d) :=
          (mul_div_cancel_right ((c / d) - (a / b)) (ne_of_gt hbd_pos)).symm
      _ = (c * b - a * d) / (b * d) := by
          rw [m90_frac_diff_mul_denoms (ne_of_gt hb) (ne_of_gt hd)]
  rw [hid]; exact div_pos (sub_pos_of_lt h) hbd_pos

/-- Weak cross-multiplication comparison `a * d ≤ c * b → a / b ≤ c / d` for `b, d > 0`. -/
theorem m90_cross_mul_le_div {a b c d : F}
    (hb : (0 : F) < b) (hd : (0 : F) < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  have hbd_pos : (0 : F) < b * d := OrderedField.mul_pos hb hd
  apply hyst_sub_nonneg_iff.mp
  have hid : (c / d) - (a / b) = (c * b - a * d) / (b * d) := by
    calc (c / d) - (a / b)
      _ = (((c / d) - (a / b)) * (b * d)) / (b * d) :=
          (mul_div_cancel_right ((c / d) - (a / b)) (ne_of_gt hbd_pos)).symm
      _ = (c * b - a * d) / (b * d) := by
          rw [m90_frac_diff_mul_denoms (ne_of_gt hb) (ne_of_gt hd)]
  rw [hid]; exact m90_div_nonneg (hyst_sub_nonneg_iff.mpr h) hbd_pos

/-- Zero-divisor-free square vanishing equivalence `sq x = 0 ↔ x = 0`. -/
private theorem m90_sq_eq_zero_iff (x : F) : sq x = 0 ↔ x = 0 := by
  constructor
  · intro hsq
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hpos : (0 : F) < sq x := sq_pos_of_ne_zero (fun heq => ne_of_gt hlt heq.symm)
      rw [hsq] at hpos; exact False.elim (OrderedField.lt_irrefl 0 hpos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hpos : (0 : F) < sq x := sq_pos_of_ne_zero (ne_of_gt hgt)
        rw [hsq] at hpos; exact False.elim (OrderedField.lt_irrefl 0 hpos)
  · intro hx; unfold sq; rw [hx, mul_zero]

/-! ### Part II: 6-Face Spatially Isothermal Enclosure (`∇T_env = 0`) & Static / Zero-Mass No-Go -/

/-- Exterior boundary temperatures on all 6 faces (`+x, -x, +y, -y, +z, -z`) of a 3D harvester box. -/
structure m90_SixFaceBoundaryTemps (F : Type u) where
  T_px : F
  T_nx : F
  T_py : F
  T_ny : F
  T_pz : F
  T_nz : F

/-- Operational predicate certifying a **spatially uniform ambient environment (`∇T_env = 0`)**: all 6 exterior faces sit at the
    identical scalar ambient air temperature `T_env`. -/
def m90_is_spatially_uniform_six_face_ambient
    (b : m90_SixFaceBoundaryTemps F) (T_env : F) : Prop :=
  b.T_px = T_env ∧ b.T_nx = T_env ∧ b.T_py = T_env ∧
  b.T_ny = T_env ∧ b.T_pz = T_env ∧ b.T_nz = T_env

/-- Canonical 6-face spatially uniform boundary state at scalar air temperature `T_env`. -/
def m90_uniform_six_face_ambient (T_env : F) : m90_SixFaceBoundaryTemps F :=
  { T_px := T_env, T_nx := T_env, T_py := T_env, T_ny := T_env, T_pz := T_env, T_nz := T_env }

/-- Thermoelectric shell thermal conductances across all 6 faces (`+x, -x, +y, -y, +z, -z`). -/
structure m90_SixFaceShellConductances (F : Type u) where
  K_px : F
  K_nx : F
  K_py : F
  K_ny : F
  K_pz : F
  K_nz : F

/-- Total lumped 6-face shell thermal conductance `K_shell = K_+x + K_-x + K_+y + K_-y + K_+z + K_-z`. -/
def m90_total_six_face_conductance (sh : m90_SixFaceShellConductances F) : F :=
  (((((sh.K_px + sh.K_nx) + sh.K_py) + sh.K_ny) + sh.K_pz) + sh.K_nz)

/-- Total Fourier heat-rate inflow across all 6 faces into an interior isothermal core at `T_core`. -/
def m90_six_face_fourier_inflow
    (sh : m90_SixFaceShellConductances F) (b : m90_SixFaceBoundaryTemps F) (T_core : F) : F :=
  (((((sh.K_px * (b.T_px - T_core) + sh.K_nx * (b.T_nx - T_core)) +
      sh.K_py * (b.T_py - T_core)) + sh.K_ny * (b.T_ny - T_core)) +
    sh.K_pz * (b.T_pz - T_core)) + sh.K_nz * (b.T_nz - T_core))

/-- Arithmetic midpoint `(x₁ + x₀) / 2` over `[t₀, t₁]`. -/
def m90_midpoint (x0 x1 : F) : F := (x1 + x0) / 2

/-- Seebeck open-circuit voltage `V_oc = α_S · ΔT_shell`. -/
def m90_seebeck_open_circuit_emf (alpha_S dT_shell : F) : F := alpha_S * dT_shell

/-- Matched-load thermoelectric generator DC electrical power `P_harv = (α_S · ΔT_shell)² / (4 · R_int)`. -/
def m90_matched_teg_power (alpha_S R_int dT_shell : F) : F :=
  sq (m90_seebeck_open_circuit_emf alpha_S dT_shell) / (4 * R_int)

/-- Discrete Crank–Nicolson midpoint thermal-breathing energy balance for an internal core `C_th` surrounded on all 6 faces by total
    thermoelectric shell conductance `K_shell` over step `dt`: `C_th · (T_core_1 - T_core_0) = dt · (K_shell · (T_env_mid -
    T_core_mid))`. -/
def m90_midpoint_thermal_breathing_balance
    (C_th dt K_shell T_env_0 T_env_1 T_core_0 T_core_1 : F) : Prop :=
  C_th * (T_core_1 - T_core_0) =
    dt * (K_shell * (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1))

/-- Every face-to-face spatial environmental temperature difference (`Δ_x T_env`, `Δ_y T_env`, `Δ_z T_env`) vanishes identically when
    all 6 faces sit in a uniform ambient `T_env`. -/
theorem m90_six_face_zero_spatial_env_gradient
    (b : m90_SixFaceBoundaryTemps F) (T_env : F)
    (h_unif : m90_is_spatially_uniform_six_face_ambient b T_env) :
    b.T_px - b.T_nx = 0 ∧ b.T_py - b.T_ny = 0 ∧ b.T_pz - b.T_nz = 0 := by
  rcases h_unif with ⟨hpx, hnx, hpy, hny, hpz, hnz⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hpx, hnx, sub_self]
  · rw [hpy, hny, sub_self]
  · rw [hpz, hnz, sub_self]

/-- On all 6 faces in a spatially uniform ambient `T_env`, the 6-face Fourier inflow collapses identically to
    `m90_total_six_face_conductance sh * (T_env - T_core)`. -/
theorem m90_six_face_fourier_collapse
    (sh : m90_SixFaceShellConductances F) (b : m90_SixFaceBoundaryTemps F) (T_env T_core : F)
    (h_unif : m90_is_spatially_uniform_six_face_ambient b T_env) :
    m90_six_face_fourier_inflow sh b T_core =
      m90_total_six_face_conductance sh * (T_env - T_core) := by
  rcases h_unif with ⟨hpx, hnx, hpy, hny, hpz, hnz⟩
  unfold m90_six_face_fourier_inflow m90_total_six_face_conductance
  rw [hpx, hnx, hpy, hny, hpz, hnz, ← add_mul sh.K_px sh.K_nx (T_env - T_core),
      ← add_mul (sh.K_px + sh.K_nx) sh.K_py (T_env - T_core),
      ← add_mul ((sh.K_px + sh.K_nx) + sh.K_py) sh.K_ny (T_env - T_core),
      ← add_mul (((sh.K_px + sh.K_nx) + sh.K_py) + sh.K_ny) sh.K_pz (T_env - T_core),
      ← add_mul ((((sh.K_px + sh.K_nx) + sh.K_py) + sh.K_ny) + sh.K_pz) sh.K_nz (T_env - T_core)]

/-- Strict positivity of 6-face shell conductance when each face conductance is strictly positive. -/
theorem m90_six_face_conductance_pos
    (sh : m90_SixFaceShellConductances F)
    (hpx : (0 : F) < sh.K_px) (hnx : (0 : F) < sh.K_nx)
    (hpy : (0 : F) < sh.K_py) (hny : (0 : F) < sh.K_ny)
    (hpz : (0 : F) < sh.K_pz) (hnz : (0 : F) < sh.K_nz) :
    (0 : F) < m90_total_six_face_conductance sh := by
  unfold m90_total_six_face_conductance
  exact add_pos (add_pos (add_pos (add_pos (add_pos hpx hnx) hpy) hny) hpz) hnz

/-- **Flagship Theorem 1 (`invented_m90_static_isothermal_or_zero_thermal_mass_zero_power_nogo`)**: **The True Domain of the Zero-Power
    Folklore No-Go**: 1. **Static Spatially-and-Temporally Isothermal Branch**: When ambient temperature is both spatially uniform AND
    constant in time (`T_env_1 = T_env_0 = T_core_0`, with `C_th > 0`, `dt > 0`, `K_shell > 0`), midpoint thermal balance forces
    `T_core_1 = T_env_0`, vanishing shell temperature drop `T_env_mid - T_core_mid = 0`, zero thermoelectric power
    `m90_matched_teg_power alpha_S R_int dT_mid = 0`, and zero pyroelectric charge swing `p_pyro * (T_core_1 - T_core_0) = 0`. 2.
    **Zero Internal Thermal Mass Branch (`C_th = 0`)**: Even under arbitrary temporal ambient swings `(T_env_0, T_env_1)`, if internal
    thermal capacity vanishes (`C_th = 0`, with `dt > 0`, `K_shell > 0`), the core equilibrates instantaneously (`T_env_mid -
    T_core_mid = 0`) and harvested thermoelectric power is identically `0`! -/
theorem invented_m90_static_isothermal_or_zero_thermal_mass_zero_power_nogo
    (C_th dt K_shell T_env_0 T_env_1 T_core_0 T_core_1 alpha_S R_int p_pyro : F)
    (hdt : (0 : F) < dt) (hK : (0 : F) < K_shell) :
    ((0 : F) < C_th →
      T_core_0 = T_env_0 →
      T_env_1 = T_env_0 →
      m90_midpoint_thermal_breathing_balance C_th dt K_shell T_env_0 T_env_1 T_core_0 T_core_1 →
      T_core_1 = T_env_0 ∧
      m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 = 0 ∧
      m90_matched_teg_power alpha_S R_int
        (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1) = 0 ∧
      p_pyro * (T_core_1 - T_core_0) = 0) ∧
    (C_th = 0 →
      m90_midpoint_thermal_breathing_balance C_th dt K_shell T_env_0 T_env_1 T_core_0 T_core_1 →
      m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 = 0 ∧
      m90_matched_teg_power alpha_S R_int
        (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1) = 0) := by
  have h_pow0 : m90_matched_teg_power alpha_S R_int 0 = 0 := by
    unfold m90_matched_teg_power m90_seebeck_open_circuit_emf sq
    rw [mul_zero, mul_zero, div_eq_mul_inv, zero_mul]
  constructor
  · intro hC h_init h_static h_bal
    unfold m90_midpoint_thermal_breathing_balance m90_midpoint at h_bal
    rw [h_init, h_static] at h_bal
    have h_mid_diff : ((T_env_0 + T_env_0) / 2 - (T_core_1 + T_env_0) / 2) =
        -(T_core_1 - T_env_0) / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
          div_mul_cancel _ two_ne_zero, neg_sub, sub_eq_add_neg (T_env_0 + T_env_0) (T_core_1 + T_env_0),
          neg_add, add_add_add_comm T_env_0 T_env_0 (-T_core_1) (-T_env_0),
          add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [h_mid_diff] at h_bal
    have h_lin : (2 * C_th + dt * K_shell) * (T_core_1 - T_env_0) = 0 := by
      have h2 := congrArg (fun z => z * (2 : F)) h_bal
      dsimp at h2
      have h_lhs2 : (C_th * (T_core_1 - T_env_0)) * 2 = (2 * C_th) * (T_core_1 - T_env_0) := by
        rw [mul_comm _ 2, ← mul_assoc 2 C_th (T_core_1 - T_env_0)]
      have h_rhs2 : (dt * (K_shell * (-(T_core_1 - T_env_0) / 2))) * 2 =
          -((dt * K_shell) * (T_core_1 - T_env_0)) := by
        rw [← mul_assoc dt K_shell _, mul_assoc (dt * K_shell) _ 2, div_mul_cancel _ two_ne_zero, mul_neg]
      rw [h_lhs2, h_rhs2] at h2
      calc (2 * C_th + dt * K_shell) * (T_core_1 - T_env_0)
        _ = (2 * C_th) * (T_core_1 - T_env_0) + (dt * K_shell) * (T_core_1 - T_env_0) :=
            add_mul (2 * C_th) (dt * K_shell) (T_core_1 - T_env_0)
        _ = -((dt * K_shell) * (T_core_1 - T_env_0)) + (dt * K_shell) * (T_core_1 - T_env_0) := by
            rw [h2]
        _ = 0 := neg_add_cancel _
    have hD_pos : (0 : F) < 2 * C_th + dt * K_shell :=
      add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hK)
    have h_diff_zero : T_core_1 - T_env_0 = 0 := by
      have h1 := congrArg (fun z => inv (2 * C_th + dt * K_shell) * z) h_lin
      dsimp at h1
      rw [← mul_assoc, inv_mul_cancel (ne_of_gt hD_pos), one_mul, mul_zero] at h1
      exact h1
    have hT1 : T_core_1 = T_env_0 := sub_eq_zero_iff.mp h_diff_zero
    have h_drop0 : m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 = 0 := by
      rw [h_init, h_static, hT1, sub_self]
    refine ⟨hT1, h_drop0, ?_, ?_⟩
    · rw [h_drop0]; exact h_pow0
    · rw [h_init, hT1, sub_self, mul_zero]
  · intro hC0 h_bal
    unfold m90_midpoint_thermal_breathing_balance at h_bal
    rw [hC0, zero_mul, ← mul_assoc dt K_shell _] at h_bal
    have hdtK_ne : dt * K_shell ≠ 0 := ne_of_gt (OrderedField.mul_pos hdt hK)
    have h_drop0 : m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 = 0 := by
      have h1 := congrArg (fun z => inv (dt * K_shell) * z) h_bal.symm
      dsimp at h1
      rw [← mul_assoc, inv_mul_cancel hdtK_ne, one_mul, mul_zero] at h1
      exact h1
    refine ⟨h_drop0, ?_⟩
    rw [h_drop0]; exact h_pow0

/-! ### Part III: Temporal-to-Spatial Thermal-Lag Gradient Creation on All 6 Faces -/

/-- Dimensionless midpoint thermal-inertia lag retention factor `C_th / (2 · C_th + dt · K_shell)`. -/
def m90_thermal_lag_factor (C_th dt K_shell : F) : F :=
  C_th / (2 * C_th + dt * K_shell)

/-- Dimensionless step core-response tracking factor `(dt · K_shell) / (2 · C_th + dt · K_shell)`. -/
def m90_core_tracking_factor (C_th dt K_shell : F) : F :=
  (dt * K_shell) / (2 * C_th + dt * K_shell)

/-- Thermal-lag factor satisfies `0 < C_th / (2 * C_th + dt * K_shell) < 1 / 2`. -/
theorem m90_thermal_lag_factor_bounds {C_th dt K_shell : F}
    (hC : (0 : F) < C_th) (hdt : (0 : F) < dt) (hK : (0 : F) < K_shell) :
    (0 : F) < m90_thermal_lag_factor C_th dt K_shell ∧
    m90_thermal_lag_factor C_th dt K_shell < (1 : F) / 2 := by
  unfold m90_thermal_lag_factor
  have hdtK : (0 : F) < dt * K_shell := OrderedField.mul_pos hdt hK
  have hD : (0 : F) < 2 * C_th + dt * K_shell := add_pos (OrderedField.mul_pos two_pos hC) hdtK
  refine ⟨div_pos hC hD, ?_⟩
  apply m90_cross_mul_lt_div hD two_pos
  rw [one_mul, mul_comm C_th 2]
  have hadd := OrderedField.add_lt_add_left hdtK (2 * C_th)
  rw [add_zero] at hadd
  exact hadd

/-- From common initial thermal equilibrium `T_core_0 = T_env_0`, the midpoint spatial shell drop equals half the endpoint spatial
    shell drop: `T_env_mid - T_core_mid = (T_env_1 - T_core_1) / 2`. -/
theorem m90_midpoint_drop_from_common_init
    {T_env_0 T_env_1 T_core_0 T_core_1 : F} (h_init : T_core_0 = T_env_0) :
    m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 =
      (T_env_1 - T_core_1) / 2 := by
  unfold m90_midpoint
  apply eq_of_mul_right_cancel two_ne_zero
  rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, h_init,
      sub_eq_add_neg (T_env_1 + T_env_0) (T_core_1 + T_env_0),
      neg_add, add_add_add_comm T_env_1 T_env_0 (-T_core_1) (-T_env_0),
      add_neg_cancel, add_zero, ← sub_eq_add_neg]

/-- Exact closed-form Crank–Nicolson solution for midpoint shell drop, endpoint shell drop, and core temperature excursion starting
    from initial thermal equilibrium `T_core_0 = T_env_0`. -/
theorem m90_thermal_lag_closed_forms
    {C_th dt K_shell T_env_0 T_env_1 T_core_0 T_core_1 : F}
    (hD_ne : 2 * C_th + dt * K_shell ≠ 0)
    (h_init : T_core_0 = T_env_0)
    (h_bal : m90_midpoint_thermal_breathing_balance
      C_th dt K_shell T_env_0 T_env_1 T_core_0 T_core_1) :
    m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 =
      m90_thermal_lag_factor C_th dt K_shell * (T_env_1 - T_env_0) ∧
    T_env_1 - T_core_1 =
      ((2 * C_th) / (2 * C_th + dt * K_shell)) * (T_env_1 - T_env_0) ∧
    T_core_1 - T_core_0 =
      m90_core_tracking_factor C_th dt K_shell * (T_env_1 - T_env_0) := by
  have h_mid := m90_midpoint_drop_from_common_init (T_env_1 := T_env_1) (T_core_1 := T_core_1) h_init
  unfold m90_midpoint_thermal_breathing_balance at h_bal
  rw [h_mid] at h_bal
  have h_decomp : T_core_1 - T_core_0 = (T_env_1 - T_env_0) - (T_env_1 - T_core_1) := by
    rw [h_init, sub_eq_add_neg (T_env_1 - T_env_0) (T_env_1 - T_core_1),
        neg_sub, add_comm (T_env_1 - T_env_0) (T_core_1 - T_env_1), sub_add_sub_cancel T_core_1 T_env_1 T_env_0]
  have h_end_eq : (2 * C_th + dt * K_shell) * (T_env_1 - T_core_1) =
      (2 * C_th) * (T_env_1 - T_env_0) := by
    have h2 := congrArg (fun z => z * (2 : F)) h_bal
    dsimp at h2
    have h_lhs : (C_th * (T_core_1 - T_core_0)) * 2 =
        (2 * C_th) * (T_env_1 - T_env_0) - (2 * C_th) * (T_env_1 - T_core_1) := by
      rw [h_decomp, mul_comm (C_th * _) 2, ← mul_assoc 2 C_th _, mul_sub]
    have h_rhs : (dt * (K_shell * ((T_env_1 - T_core_1) / 2))) * 2 =
        (dt * K_shell) * (T_env_1 - T_core_1) := by
      rw [← mul_assoc dt K_shell _, mul_assoc (dt * K_shell) _ 2, div_mul_cancel _ two_ne_zero]
    rw [h_lhs, h_rhs] at h2
    calc (2 * C_th + dt * K_shell) * (T_env_1 - T_core_1)
      _ = (dt * K_shell) * (T_env_1 - T_core_1) + (2 * C_th) * (T_env_1 - T_core_1) := by
          rw [add_comm (2 * C_th) (dt * K_shell), add_mul]
      _ = ((2 * C_th) * (T_env_1 - T_env_0) - (2 * C_th) * (T_env_1 - T_core_1)) +
          (2 * C_th) * (T_env_1 - T_core_1) := by rw [← h2]
      _ = (2 * C_th) * (T_env_1 - T_env_0) := sub_add_cancel _ _
  have h_end_form : T_env_1 - T_core_1 =
      ((2 * C_th) / (2 * C_th + dt * K_shell)) * (T_env_1 - T_env_0) := by
    rw [m90_div_mul_eq_mul_div]; exact (eq_div_iff_mul_eq hD_ne).mpr h_end_eq
  have h_mid_eq : (2 * C_th + dt * K_shell) *
      (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1) =
      C_th * (T_env_1 - T_env_0) := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [h_mid, mul_assoc (2 * C_th + dt * K_shell) _ 2, div_mul_cancel _ two_ne_zero,
        h_end_eq, mul_comm (C_th * (T_env_1 - T_env_0)) 2, ← mul_assoc 2 C_th _]
  have h_mid_form : m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 =
      m90_thermal_lag_factor C_th dt K_shell * (T_env_1 - T_env_0) := by
    unfold m90_thermal_lag_factor
    rw [m90_div_mul_eq_mul_div]; exact (eq_div_iff_mul_eq hD_ne).mpr h_mid_eq
  have h_core_eq : (2 * C_th + dt * K_shell) * (T_core_1 - T_core_0) =
      (dt * K_shell) * (T_env_1 - T_env_0) := by
    rw [h_decomp, mul_sub, h_end_eq, add_mul (2 * C_th) (dt * K_shell) (T_env_1 - T_env_0),
        add_comm ((2 * C_th) * (T_env_1 - T_env_0)) _, add_sub_cancel]
  have h_core_form : T_core_1 - T_core_0 =
      m90_core_tracking_factor C_th dt K_shell * (T_env_1 - T_env_0) := by
    unfold m90_core_tracking_factor
    rw [m90_div_mul_eq_mul_div]; exact (eq_div_iff_mul_eq hD_ne).mpr h_core_eq
  exact ⟨h_mid_form, h_end_form, h_core_form⟩

/-- **Flagship Theorem 2 (`invented_m90_temporal_to_spatial_thermal_lag_gradient_creation`)**: **Shattering the `∇T_env = 0` Folklore
    via 6-Face Thermal-Inertia Breathing**: Surround an internal thermal-mass / phase-change core (`C_th > 0`, initial equilibrium
    `T_core_0 = T_env_0`) on **ALL 6 faces** by a spatially uniform ambient environment (`∇T_env = 0` on all 3 spatial axes at both
    `t_0` and `t_1`) whose scalar air temperature changes over `dt > 0` across total shell conductance `K_shell > 0`: 1. Exact spatial
    temperature drop across the thermoelectric shell: `T_env_mid - T_core_mid = (C_th / (2 * C_th + dt * K_shell)) * (T_env_1 -
    T_env_0)` and `T_env_1 - T_core_1 = ((2 * C_th) / (2 * C_th + dt * K_shell)) * (T_env_1 - T_env_0)`. 2. On ambient warming
    (`T_env_0 < T_env_1`): `0 < T_env_mid - T_core_mid` and `0 < P_harv`. 3. On ambient cooling (`T_env_1 < T_env_0`): `T_env_mid -
    T_core_mid < 0` and `0 < P_harv`. 4. For EVERY non-stationary swing `T_env_1 ≠ T_env_0`, `dT_mid ≠ 0` and `0 < P_harv`! -/
theorem invented_m90_temporal_to_spatial_thermal_lag_gradient_creation
    (sh : m90_SixFaceShellConductances F)
    (b0 b1 : m90_SixFaceBoundaryTemps F)
    (C_th dt T_env_0 T_env_1 T_core_0 T_core_1 alpha_S R_int : F)
    (h_unif0 : m90_is_spatially_uniform_six_face_ambient b0 T_env_0)
    (h_unif1 : m90_is_spatially_uniform_six_face_ambient b1 T_env_1)
    (hC : (0 : F) < C_th) (hdt : (0 : F) < dt)
    (hK : (0 : F) < m90_total_six_face_conductance sh)
    (halpha : alpha_S ≠ 0) (hR : (0 : F) < R_int)
    (h_init : T_core_0 = T_env_0)
    (h_bal : m90_midpoint_thermal_breathing_balance
      C_th dt (m90_total_six_face_conductance sh) T_env_0 T_env_1 T_core_0 T_core_1) :
    (b0.T_px - b0.T_nx = 0 ∧ b1.T_px - b1.T_nx = 0) ∧
    (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 =
      m90_thermal_lag_factor C_th dt (m90_total_six_face_conductance sh) * (T_env_1 - T_env_0)) ∧
    (T_env_1 - T_core_1 =
      ((2 * C_th) / (2 * C_th + dt * m90_total_six_face_conductance sh)) * (T_env_1 - T_env_0)) ∧
    (T_env_0 < T_env_1 →
      (0 : F) < m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 ∧
      (0 : F) < m90_matched_teg_power alpha_S R_int
        (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1)) ∧
    (T_env_1 < T_env_0 →
      m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 < 0 ∧
      (0 : F) < m90_matched_teg_power alpha_S R_int
        (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1)) ∧
    (T_env_1 ≠ T_env_0 →
      m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 ≠ 0 ∧
      (0 : F) < m90_matched_teg_power alpha_S R_int
        (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1)) := by
  have h_grad0 := m90_six_face_zero_spatial_env_gradient b0 T_env_0 h_unif0
  have h_grad1 := m90_six_face_zero_spatial_env_gradient b1 T_env_1 h_unif1
  have hD_pos : (0 : F) < 2 * C_th + dt * m90_total_six_face_conductance sh :=
    add_pos (OrderedField.mul_pos two_pos hC) (OrderedField.mul_pos hdt hK)
  have h_forms := m90_thermal_lag_closed_forms (ne_of_gt hD_pos) h_init h_bal
  have h_lag_pos := (m90_thermal_lag_factor_bounds hC hdt hK).1
  have h4R_pos : (0 : F) < 4 * R_int := OrderedField.mul_pos four_pos hR
  have h_pow_of_ne : ∀ dT : F, dT ≠ 0 → (0 : F) < m90_matched_teg_power alpha_S R_int dT := by
    intro dT hdT; unfold m90_matched_teg_power m90_seebeck_open_circuit_emf
    exact div_pos (sq_pos_of_ne_zero (mul_ne_zero halpha hdT)) h4R_pos
  refine ⟨⟨h_grad0.1, h_grad1.1⟩, h_forms.1, h_forms.2.1, ?_, ?_, ?_⟩
  · intro h_warm
    have hdT_pos : (0 : F) < m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 := by
      rw [h_forms.1]; exact OrderedField.mul_pos h_lag_pos (sub_pos_of_lt h_warm)
    exact ⟨hdT_pos, h_pow_of_ne _ (ne_of_gt hdT_pos)⟩
  · intro h_cool
    have hdT_neg : m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 < 0 := by
      have h_pos_neg : (0 : F) <
          -(m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1) := by
        rw [h_forms.1, ← mul_neg, neg_sub]
        exact OrderedField.mul_pos h_lag_pos (sub_pos_of_lt h_cool)
      have h1 := OrderedField.add_lt_add_left h_pos_neg
        (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1)
      rw [add_zero, add_neg_cancel] at h1; exact h1
    exact ⟨hdT_neg, h_pow_of_ne _ (fun heq => ne_of_gt hdT_neg heq.symm)⟩
  · intro h_ne
    have hdT_ne : m90_midpoint T_env_0 T_env_1 - m90_midpoint T_core_0 T_core_1 ≠ 0 := by
      rw [h_forms.1]
      exact mul_ne_zero (ne_of_gt h_lag_pos) (fun hz => h_ne (sub_eq_zero_iff.mp hz))
    exact ⟨hdT_ne, h_pow_of_ne _ hdT_ne⟩

/-! ### Part IV: Phase-Change Material (PCM) Latent-Heat Amplification -/

/-- Effective thermal capacity of a Phase-Change Material (`PCM`) core inside its solid–liquid melting/freezing window `dT_melt > 0`
    with total latent enthalpy of fusion `L_latent > 0`: `C_pcm = C_sens + L_latent / dT_melt`. -/
def m90_pcm_effective_capacity (C_sens L_latent dT_melt : F) : F :=
  C_sens + L_latent / dT_melt

/-- Positive latent heat of fusion strictly boosts effective thermal capacity above `C_sens`. -/
theorem m90_pcm_capacity_gt_sensible {C_sens L_latent dT_melt : F}
    (hL : (0 : F) < L_latent) (hdT : (0 : F) < dT_melt) :
    C_sens < m90_pcm_effective_capacity C_sens L_latent dT_melt := by
  unfold m90_pcm_effective_capacity; apply lt_of_sub_pos
  rw [add_comm C_sens (L_latent / dT_melt), add_sub_cancel]; exact div_pos hL hdT

/-- Strict monotonicity of the thermal-lag retention factor `C / (2 * C + dt * K)` in `C > 0`. -/
theorem m90_thermal_lag_factor_strict_mono {C1 C2 dt K_shell : F}
    (hC1 : (0 : F) < C1) (hC12 : C1 < C2)
    (hdt : (0 : F) < dt) (hK : (0 : F) < K_shell) :
    m90_thermal_lag_factor C1 dt K_shell < m90_thermal_lag_factor C2 dt K_shell := by
  unfold m90_thermal_lag_factor
  have hC2 : (0 : F) < C2 := OrderedField.lt_trans hC1 hC12
  have hD1 : (0 : F) < 2 * C1 + dt * K_shell :=
    add_pos (OrderedField.mul_pos two_pos hC1) (OrderedField.mul_pos hdt hK)
  have hD2 : (0 : F) < 2 * C2 + dt * K_shell :=
    add_pos (OrderedField.mul_pos two_pos hC2) (OrderedField.mul_pos hdt hK)
  apply m90_cross_mul_lt_div hD1 hD2
  rw [mul_add C1 (2 * C2) (dt * K_shell), mul_add C2 (2 * C1) (dt * K_shell)]
  have h_lead : C1 * (2 * C2) = C2 * (2 * C1) := by
    rw [← mul_assoc C1 2 C2, mul_comm C1 2, mul_assoc 2 C1 C2,
        mul_comm C1 C2, ← mul_assoc 2 C2 C1, mul_comm 2 C2, mul_assoc C2 2 C1]
  rw [h_lead]
  exact OrderedField.add_lt_add_left
    (mul_lt_mul_of_pos_right hC12 (OrderedField.mul_pos hdt hK)) (C2 * (2 * C1))

/-- Strict monotonicity of squares on the positive ray: `0 < a → a < b → sq a < sq b`. -/
private theorem m90_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    sq a < sq b := by
  unfold sq
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  exact OrderedField.lt_trans (mul_lt_mul_of_pos_left hab ha) (mul_lt_mul_of_pos_right hab hb)

/-- **Flagship Theorem 3 (`invented_m90_phase_change_latent_heat_amplifies_harvested_breathing_energy`)**: Replacing a sensible-heat
    core `C_sens > 0` with a high-effective-capacity Phase-Change Material core `C_pcm = m90_pcm_effective_capacity C_sens L_latent
    dT_melt` (`L_latent > 0`, `dT_melt > 0`): 1. Strictly increases effective thermal capacity (`C_sens < C_pcm`). 2. Strictly
    increases `C_sens / (2 * C_sens + dt * K_shell) < C_pcm / (2 * C_pcm + dt * K_shell)`. 3. Strictly increases harvested
    thermoelectric power and step electrical energy (`dt * P_sens < dt * P_pcm`) for **every** non-zero diurnal ambient swing `T_env_1
    ≠ T_env_0` (warming or cooling)! -/
theorem invented_m90_phase_change_latent_heat_amplifies_harvested_breathing_energy
    (C_sens L_latent dT_melt dt K_shell T_env_0 T_env_1
     T_sens_0 T_sens_1 T_pcm_0 T_pcm_1 alpha_S R_int : F)
    (hCs : (0 : F) < C_sens) (hL : (0 : F) < L_latent) (hdTm : (0 : F) < dT_melt)
    (hdt : (0 : F) < dt) (hK : (0 : F) < K_shell)
    (halpha : alpha_S ≠ 0) (hR : (0 : F) < R_int)
    (h_swing : T_env_1 ≠ T_env_0)
    (h_init_s : T_sens_0 = T_env_0) (h_init_p : T_pcm_0 = T_env_0)
    (h_bal_s : m90_midpoint_thermal_breathing_balance
      C_sens dt K_shell T_env_0 T_env_1 T_sens_0 T_sens_1)
    (h_bal_p : m90_midpoint_thermal_breathing_balance
      (m90_pcm_effective_capacity C_sens L_latent dT_melt)
      dt K_shell T_env_0 T_env_1 T_pcm_0 T_pcm_1) :
    let C_pcm := m90_pcm_effective_capacity C_sens L_latent dT_melt
    let dT_s := m90_midpoint T_env_0 T_env_1 - m90_midpoint T_sens_0 T_sens_1
    let dT_p := m90_midpoint T_env_0 T_env_1 - m90_midpoint T_pcm_0 T_pcm_1
    C_sens < C_pcm ∧
    m90_thermal_lag_factor C_sens dt K_shell < m90_thermal_lag_factor C_pcm dt K_shell ∧
    m90_matched_teg_power alpha_S R_int dT_s < m90_matched_teg_power alpha_S R_int dT_p ∧
    dt * m90_matched_teg_power alpha_S R_int dT_s <
      dt * m90_matched_teg_power alpha_S R_int dT_p := by
  dsimp
  have hCp_gt := m90_pcm_capacity_gt_sensible (C_sens := C_sens) hL hdTm
  have hCp_pos : (0 : F) < m90_pcm_effective_capacity C_sens L_latent dT_melt :=
    OrderedField.lt_trans hCs hCp_gt
  have h_lag_lt := m90_thermal_lag_factor_strict_mono hCs hCp_gt hdt hK
  have hDs : (0 : F) < 2 * C_sens + dt * K_shell :=
    add_pos (OrderedField.mul_pos two_pos hCs) (OrderedField.mul_pos hdt hK)
  have hDp : (0 : F) < 2 * m90_pcm_effective_capacity C_sens L_latent dT_melt + dt * K_shell :=
    add_pos (OrderedField.mul_pos two_pos hCp_pos) (OrderedField.mul_pos hdt hK)
  have h_form_s := (m90_thermal_lag_closed_forms (ne_of_gt hDs) h_init_s h_bal_s).1
  have h_form_p := (m90_thermal_lag_closed_forms (ne_of_gt hDp) h_init_p h_bal_p).1
  have h_sq_lag := m90_sq_lt_sq_of_pos (m90_thermal_lag_factor_bounds hCs hdt hK).1 h_lag_lt
  have h_sq_prod : ∀ a b c : F, sq (a * (b * c)) = sq b * (sq a * sq c) := by
    intro a b c; unfold sq
    calc (a * (b * c)) * (a * (b * c))
      _ = (a * a) * ((b * b) * (c * c)) := by
          rw [mul_mul_mul_comm a (b * c) a (b * c), mul_mul_mul_comm b c b c]
      _ = (b * b) * ((a * a) * (c * c)) := by
          rw [← mul_assoc (a * a) (b * b) (c * c), mul_comm (a * a) (b * b), mul_assoc (b * b) (a * a) (c * c)]
  have h_coeff_pos : (0 : F) < sq alpha_S * sq (T_env_1 - T_env_0) :=
    OrderedField.mul_pos (sq_pos_of_ne_zero halpha)
      (sq_pos_of_ne_zero (fun hz => h_swing (sub_eq_zero_iff.mp hz)))
  have h_num_lt :
      sq (alpha_S * (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_sens_0 T_sens_1)) <
      sq (alpha_S * (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_pcm_0 T_pcm_1)) := by
    rw [h_form_s, h_form_p, h_sq_prod alpha_S (m90_thermal_lag_factor C_sens dt K_shell) (T_env_1 - T_env_0),
        h_sq_prod alpha_S
          (m90_thermal_lag_factor (m90_pcm_effective_capacity C_sens L_latent dT_melt) dt K_shell)
          (T_env_1 - T_env_0)]
    exact mul_lt_mul_of_pos_right h_sq_lag h_coeff_pos
  have h_pow_lt :
      m90_matched_teg_power alpha_S R_int
        (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_sens_0 T_sens_1) <
      m90_matched_teg_power alpha_S R_int
        (m90_midpoint T_env_0 T_env_1 - m90_midpoint T_pcm_0 T_pcm_1) := by
    unfold m90_matched_teg_power m90_seebeck_open_circuit_emf
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right h_num_lt (inv_pos (OrderedField.mul_pos four_pos hR))
  exact ⟨hCp_gt, h_lag_lt, h_pow_lt, mul_lt_mul_of_pos_left h_pow_lt hdt⟩

/-! ### Part V: Optimal Shell Thermal Conductance Matching Diurnal Frequency (`K_shell = ω · C_th`) -/

/-- Periodic / harmonic steady-state squared shell temperature drop amplitude: `|ΔT_shell|² = (w_C² / (w_C² + K_shell²)) · (ΔT_env)²`
    where `w_C = ω_diurnal · C_th`. -/
def m90_harmonic_shell_drop_sq (w_C K_shell dT_env : F) : F :=
  (sq w_C / (sq w_C + sq K_shell)) * sq dT_env

/-- Available thermoelectric breathing power proxy `K_shell · |ΔT_shell|²`: `P_proxy(w_C, K_shell, ΔT_env) = ((K_shell · w_C²) / (w_C²
    + K_shell²)) · (ΔT_env)²`. -/
def m90_harmonic_breathing_power_proxy (w_C K_shell dT_env : F) : F :=
  ((K_shell * sq w_C) / (sq w_C + sq K_shell)) * sq dT_env

/-- Completion-of-the-square identity `sq (a - b) + 2 * (a * b) = sq a + sq b`. -/
theorem m90_sq_sub_add_two_mul (a b : F) :
    sq (a - b) + 2 * (a * b) = sq a + sq b := by
  unfold sq
  rw [m90_two_mul (a * b), mul_sub (a - b) a b, sub_eq_add_neg, ← neg_mul (a - b) b, neg_sub a b,
      add_add_add_comm ((a - b) * a) ((b - a) * b) (a * b) (a * b),
      sub_mul a b a, mul_comm b a, sub_add_cancel (a * a) (a * b),
      sub_mul b a b, sub_add_cancel (b * b) (a * b)]

/-- Exact completion-of-the-square shortfall identity for diurnal conductance matching: `(w_C / 2) * sq dT_env -
    m90_harmonic_breathing_power_proxy w_C K_shell dT_env = ((w_C * sq (w_C - K_shell)) / (2 * (sq w_C + sq K_shell))) * sq dT_env`. -/
theorem m90_harmonic_breathing_shortfall_identity
    {w_C K_shell dT_env : F} (hwC : (0 : F) < w_C) :
    (w_C / 2) * sq dT_env - m90_harmonic_breathing_power_proxy w_C K_shell dT_env =
      ((w_C * sq (w_C - K_shell)) / (2 * (sq w_C + sq K_shell))) * sq dT_env := by
  unfold m90_harmonic_breathing_power_proxy
  rw [← sub_mul (w_C / 2) ((K_shell * sq w_C) / (sq w_C + sq K_shell)) (sq dT_env)]
  apply congrArg (fun z => z * sq dT_env)
  have hS_ne : sq w_C + sq K_shell ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hwC)) (sq_nonneg K_shell))
  have h2S_ne : 2 * (sq w_C + sq K_shell) ≠ 0 := mul_ne_zero two_ne_zero hS_ne
  apply eq_of_mul_right_cancel h2S_ne
  rw [div_mul_cancel _ h2S_ne, sub_mul]
  have h_t1 : (w_C / 2) * (2 * (sq w_C + sq K_shell)) = w_C * (sq w_C + sq K_shell) := by
    rw [← mul_assoc (w_C / 2) 2 _, div_mul_cancel w_C two_ne_zero]
  have h_t2 : ((K_shell * sq w_C) / (sq w_C + sq K_shell)) * (2 * (sq w_C + sq K_shell)) =
      w_C * (2 * (w_C * K_shell)) := by
    rw [mul_comm (2 : F) (sq w_C + sq K_shell),
        ← mul_assoc ((K_shell * sq w_C) / (sq w_C + sq K_shell)) (sq w_C + sq K_shell) 2,
        div_mul_cancel _ hS_ne]
    unfold sq
    rw [mul_comm K_shell (w_C * w_C), mul_assoc w_C w_C K_shell,
        mul_assoc w_C (w_C * K_shell) 2, mul_comm (w_C * K_shell) 2]
  have h_sq_diff : (sq w_C + sq K_shell) - 2 * (w_C * K_shell) = sq (w_C - K_shell) := by
    rw [← m90_sq_sub_add_two_mul w_C K_shell, add_sub_cancel]
  rw [h_t1, h_t2, ← mul_sub, h_sq_diff]

/-- **Flagship Theorem 4 (`invented_m90_optimal_shell_thermal_conductance_matching_diurnal_frequency`)**: **Optimal Shell Thermal
    Conductance Matching Diurnal Frequency (`K_shell = ω_diurnal · C_th`)**: For periodic diurnal ambient swings `(dT_env, w_diurnal >
    0)` with core capacity `C_th > 0` and thermal susceptance `w_C = w_diurnal * C_th > 0`: 1. **Exact Attainment at Impedance Match**:
    `K_shell = w_C` achieves `(w_C / 2) * sq dT_env`. 2. **Universal Global Upper Bound**: For every `K_shell : F`, `P_proxy ≤ (w_C /
    2) * sq dT_env`. 3. **Strict Uniqueness**: Whenever `dT_env ≠ 0` and `K_shell ≠ w_C`, `P_proxy < (w_C / 2) * sq dT_env`! -/
theorem invented_m90_optimal_shell_thermal_conductance_matching_diurnal_frequency
    (w_diurnal C_th K_shell dT_env : F)
    (hw : (0 : F) < w_diurnal) (hC : (0 : F) < C_th) :
    let w_C := w_diurnal * C_th
    m90_harmonic_breathing_power_proxy w_C w_C dT_env = (w_C / 2) * sq dT_env ∧
    m90_harmonic_breathing_power_proxy w_C K_shell dT_env ≤ (w_C / 2) * sq dT_env ∧
    (dT_env ≠ 0 → K_shell ≠ w_C →
      m90_harmonic_breathing_power_proxy w_C K_shell dT_env < (w_C / 2) * sq dT_env) := by
  dsimp
  have hwC : (0 : F) < w_diurnal * C_th := OrderedField.mul_pos hw hC
  have h2S_pos : (0 : F) < 2 * (sq (w_diurnal * C_th) + sq K_shell) :=
    OrderedField.mul_pos two_pos
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hwC)) (sq_nonneg K_shell))
  refine ⟨?_, ?_, ?_⟩
  · have hid := m90_harmonic_breathing_shortfall_identity
      (K_shell := w_diurnal * C_th) (dT_env := dT_env) hwC
    rw [sub_self, (m90_sq_eq_zero_iff 0).mpr rfl, mul_zero, div_eq_mul_inv (0 : F) _, zero_mul, zero_mul] at hid
    exact (sub_eq_zero_iff.mp hid).symm
  · apply hyst_sub_nonneg_iff.mp
    rw [m90_harmonic_breathing_shortfall_identity hwC]
    exact mul_nonneg
      (m90_div_nonneg (mul_nonneg (le_of_lt hwC) (sq_nonneg _)) h2S_pos) (sq_nonneg dT_env)
  · intro hdT hKne
    apply lt_of_sub_pos
    rw [m90_harmonic_breathing_shortfall_identity hwC]
    have h_diff_ne : w_diurnal * C_th - K_shell ≠ 0 :=
      fun hz => hKne (sub_eq_zero_iff.mp hz).symm
    exact OrderedField.mul_pos
      (div_pos (OrderedField.mul_pos hwC (sq_pos_of_ne_zero h_diff_ne)) h2S_pos)
      (sq_pos_of_ne_zero hdT)

/-! ### Part VI: Full-Bridge Bipolar Seebeck Rectification (Morning Warming + Evening Cooling) -/

/-- Polarity-independent synchronous full-bridge rectified Seebeck DC power `G_load · (α_S · ΔT_shell)²`. -/
def m90_full_bridge_rectified_power (G_load alpha_S dT_shell : F) : F :=
  G_load * sq (alpha_S * dT_shell)

/-- Unrectified linear Seebeck current cancels identically to `0` across symmetric day/night swings! -/
theorem m90_unrectified_bipolar_current_cancels (G_load alpha_S dT_shell : F) :
    G_load * (alpha_S * dT_shell) + G_load * (alpha_S * (-dT_shell)) = 0 := by
  rw [mul_neg alpha_S dT_shell, mul_neg G_load (alpha_S * dT_shell), add_neg_cancel]

/-- Exact polarity-reversal invariance of full-bridge Seebeck rectification: `P(-ΔT) = P(ΔT)`. -/
theorem m90_full_bridge_polarity_invariance (G_load alpha_S dT_shell : F) :
    m90_full_bridge_rectified_power G_load alpha_S (-dT_shell) =
      m90_full_bridge_rectified_power G_load alpha_S dT_shell := by
  unfold m90_full_bridge_rectified_power sq; rw [mul_neg alpha_S dT_shell, neg_mul_neg]

/-- **Flagship Theorem 5 (`invented_m90_full_bridge_bipolar_seebeck_rectification_day_and_night`)**: **Full-Bridge Bipolar Seebeck
    Rectification Across Morning Warming & Evening Cooling**: For `G_load > 0` and `alpha_S ≠ 0`, both morning warming (`dT_day > 0`)
    AND evening cooling (`dT_night < 0`) yield `0 < sq (alpha_S * dT)` and strictly positive battery charging energy, strictly
    outperforming half-wave daytime-only harvesting and **doubling** harvested energy under symmetric diurnal swings while unrectified
    direct connection cancels to `0`! -/
theorem invented_m90_full_bridge_bipolar_seebeck_rectification_day_and_night
    (G_load alpha_S dT_day dT_night dt_day dt_night : F)
    (hG : (0 : F) < G_load) (halpha : alpha_S ≠ 0)
    (h_day_warm : (0 : F) < dT_day) (h_night_cool : dT_night < 0)
    (hdt_d : (0 : F) < dt_day) (hdt_n : (0 : F) < dt_night) :
    ((0 : F) < sq (alpha_S * dT_day) ∧ (0 : F) < sq (alpha_S * dT_night)) ∧
    ((0 : F) < dt_day * m90_full_bridge_rectified_power G_load alpha_S dT_day ∧
     (0 : F) < dt_night * m90_full_bridge_rectified_power G_load alpha_S dT_night) ∧
    (dt_day * m90_full_bridge_rectified_power G_load alpha_S dT_day <
      dt_day * m90_full_bridge_rectified_power G_load alpha_S dT_day +
      dt_night * m90_full_bridge_rectified_power G_load alpha_S dT_night) ∧
    (dT_night = -dT_day → dt_night = dt_day →
      (dt_day * (G_load * (alpha_S * dT_day)) +
       dt_night * (G_load * (alpha_S * dT_night)) = 0) ∧
      (dt_day * m90_full_bridge_rectified_power G_load alpha_S dT_day +
       dt_night * m90_full_bridge_rectified_power G_load alpha_S dT_night =
        2 * (dt_day * m90_full_bridge_rectified_power G_load alpha_S dT_day))) := by
  have h_sq_day : (0 : F) < sq (alpha_S * dT_day) :=
    sq_pos_of_ne_zero (mul_ne_zero halpha (ne_of_gt h_day_warm))
  have h_sq_night : (0 : F) < sq (alpha_S * dT_night) :=
    sq_pos_of_ne_zero (mul_ne_zero halpha (fun heq => ne_of_gt h_night_cool heq.symm))
  have hE_day : (0 : F) < dt_day * m90_full_bridge_rectified_power G_load alpha_S dT_day :=
    OrderedField.mul_pos hdt_d (OrderedField.mul_pos hG h_sq_day)
  have hE_night : (0 : F) < dt_night * m90_full_bridge_rectified_power G_load alpha_S dT_night :=
    OrderedField.mul_pos hdt_n (OrderedField.mul_pos hG h_sq_night)
  have h_gt_half :
      dt_day * m90_full_bridge_rectified_power G_load alpha_S dT_day <
      dt_day * m90_full_bridge_rectified_power G_load alpha_S dT_day +
      dt_night * m90_full_bridge_rectified_power G_load alpha_S dT_night := by
    have h1 := OrderedField.add_lt_add_left hE_night
      (dt_day * m90_full_bridge_rectified_power G_load alpha_S dT_day)
    rw [add_zero] at h1; exact h1
  refine ⟨⟨h_sq_day, h_sq_night⟩, ⟨hE_day, hE_night⟩, h_gt_half, ?_⟩
  intro hdT_sym hdt_sym; rw [hdT_sym, hdt_sym]
  refine ⟨?_, ?_⟩
  · rw [← mul_add, m90_unrectified_bipolar_current_cancels, mul_zero]
  · rw [m90_full_bridge_polarity_invariance, ← m90_two_mul]

/-! ### Part VII: Pyroelectric Olsen–Ericsson Dielectric Cycle Power Generation -/

/-- Ferroelectric pyroelectric capacitor parameter bundle across `(T_low, T_high)` and `(V_low, V_high)`. -/
structure m90_PyroelectricOlsenDevice (F : Type u) where
  A_elec : F
  P_s_low : F
  P_s_high : F
  C_low : F
  C_high : F

/-- Total electrode charge `Q(T, V) = A_elec · P_s(T) + C_pyro(T) · V` at a ferroelectric state. -/
def m90_pyro_charge (A_elec P_s C_pyro V : F) : F := A_elec * P_s + C_pyro * V

/-- Effective midpoint pyroelectric charge swing across the 4-step `(V_low, V_high)` Olsen cycle: `ΔQ_pyro = A_elec · (P_s_low -
    P_s_high) + (C_low - C_high) · ((V_high + V_low) / 2)`. -/
def m90_olsen_delta_q_pyro (dev : m90_PyroelectricOlsenDevice F) (V_low V_high : F) : F :=
  dev.A_elec * (dev.P_s_low - dev.P_s_high) +
    (dev.C_low - dev.C_high) * m90_midpoint V_low V_high

/-- Net electrical work extracted by the external bias rails `(V_low, V_high)` over the 4-step Olsen cycle `A(T_low, V_low) → B(T_low,
    V_high) → C(T_high, V_high) → D(T_high, V_low) → A`. -/
def m90_olsen_four_step_extracted_work
    (dev : m90_PyroelectricOlsenDevice F) (V_low V_high : F) : F :=
  -(((m90_midpoint V_low V_high *
        (m90_pyro_charge dev.A_elec dev.P_s_low dev.C_low V_high -
         m90_pyro_charge dev.A_elec dev.P_s_low dev.C_low V_low) +
      V_high *
        (m90_pyro_charge dev.A_elec dev.P_s_high dev.C_high V_high -
         m90_pyro_charge dev.A_elec dev.P_s_low dev.C_low V_high)) +
     m90_midpoint V_low V_high *
       (m90_pyro_charge dev.A_elec dev.P_s_high dev.C_high V_low -
        m90_pyro_charge dev.A_elec dev.P_s_high dev.C_high V_high)) +
    V_low *
      (m90_pyro_charge dev.A_elec dev.P_s_low dev.C_low V_low -
       m90_pyro_charge dev.A_elec dev.P_s_high dev.C_high V_low))

/-- Exact closed-cycle charge neutrality across all 4 steps of the Olsen cycle. -/
theorem m90_olsen_cycle_charge_neutrality (Q_A Q_B Q_C Q_D : F) :
    (((Q_B - Q_A) + (Q_C - Q_B)) + (Q_D - Q_C)) + (Q_A - Q_D) = 0 := by
  rw [add_comm (Q_B - Q_A) (Q_C - Q_B), sub_add_sub_cancel Q_C Q_B Q_A,
      add_comm (Q_C - Q_A) (Q_D - Q_C), sub_add_sub_cancel Q_D Q_C Q_A,
      add_comm (Q_D - Q_A) (Q_A - Q_D), sub_add_sub_cancel Q_A Q_D Q_A, sub_self]

/-- Exact 4-step Olsen `(V_low, V_high)` cycle area theorem: `m90_olsen_four_step_extracted_work dev V_low V_high = (V_high - V_low) *
    m90_olsen_delta_q_pyro dev V_low V_high`. -/
theorem m90_olsen_four_step_work_area_identity
    (dev : m90_PyroelectricOlsenDevice F) (V_low V_high : F) :
    m90_olsen_four_step_extracted_work dev V_low V_high =
      (V_high - V_low) * m90_olsen_delta_q_pyro dev V_low V_high := by
  unfold m90_olsen_four_step_extracted_work m90_olsen_delta_q_pyro m90_pyro_charge m90_midpoint
  have h_BA : (dev.A_elec * dev.P_s_low + dev.C_low * V_high) -
      (dev.A_elec * dev.P_s_low + dev.C_low * V_low) = dev.C_low * (V_high - V_low) := by
    rw [sub_eq_add_neg, neg_add, add_add_add_comm (dev.A_elec * dev.P_s_low) (dev.C_low * V_high)
          (-(dev.A_elec * dev.P_s_low)) (-(dev.C_low * V_low)),
        add_neg_cancel, zero_add, ← sub_eq_add_neg, ← mul_sub]
  have h_DC : (dev.A_elec * dev.P_s_high + dev.C_high * V_low) -
      (dev.A_elec * dev.P_s_high + dev.C_high * V_high) = -(dev.C_high * (V_high - V_low)) := by
    rw [sub_eq_add_neg, neg_add, add_add_add_comm (dev.A_elec * dev.P_s_high) (dev.C_high * V_low)
          (-(dev.A_elec * dev.P_s_high)) (-(dev.C_high * V_high)),
        add_neg_cancel, zero_add, ← sub_eq_add_neg, ← mul_sub, ← mul_neg, neg_sub V_high V_low]
  have h_CB : (dev.A_elec * dev.P_s_high + dev.C_high * V_high) -
      (dev.A_elec * dev.P_s_low + dev.C_low * V_high) =
      -(dev.A_elec * (dev.P_s_low - dev.P_s_high) + (dev.C_low - dev.C_high) * V_high) := by
    rw [← neg_sub (dev.A_elec * dev.P_s_low + dev.C_low * V_high)
          (dev.A_elec * dev.P_s_high + dev.C_high * V_high),
        ← sub_add_sub_comm (dev.A_elec * dev.P_s_low) (dev.A_elec * dev.P_s_high)
          (dev.C_low * V_high) (dev.C_high * V_high),
        ← mul_sub dev.A_elec, ← sub_mul dev.C_low dev.C_high V_high]
  have h_AD : (dev.A_elec * dev.P_s_low + dev.C_low * V_low) -
      (dev.A_elec * dev.P_s_high + dev.C_high * V_low) =
      dev.A_elec * (dev.P_s_low - dev.P_s_high) + (dev.C_low - dev.C_high) * V_low := by
    rw [← sub_add_sub_comm (dev.A_elec * dev.P_s_low) (dev.A_elec * dev.P_s_high)
          (dev.C_low * V_low) (dev.C_high * V_low), ← mul_sub dev.A_elec, ← sub_mul dev.C_low dev.C_high V_low]
  rw [h_BA, h_DC, h_CB, h_AD]
  let dQs := dev.A_elec * (dev.P_s_low - dev.P_s_high)
  let dC := dev.C_low - dev.C_high
  show -(((((V_high + V_low) / 2) * (dev.C_low * (V_high - V_low)) +
           V_high * (-(dQs + dC * V_high))) +
          ((V_high + V_low) / 2) * (-(dev.C_high * (V_high - V_low)))) +
         V_low * (dQs + dC * V_low)) =
       (V_high - V_low) * (dQs + dC * ((V_high + V_low) / 2))
  apply eq_of_mul_right_cancel two_ne_zero
  have h_iso :
      (((V_high + V_low) / 2) * (dev.C_low * (V_high - V_low)) +
       ((V_high + V_low) / 2) * (-(dev.C_high * (V_high - V_low)))) * 2 =
      dC * ((V_high + V_low) * (V_high - V_low)) := by
    rw [← mul_add ((V_high + V_low) / 2), ← sub_eq_add_neg, ← sub_mul dev.C_low dev.C_high (V_high - V_low),
        mul_comm ((V_high + V_low) / 2) (dC * (V_high - V_low)),
        mul_assoc (dC * (V_high - V_low)) ((V_high + V_low) / 2) 2, div_mul_cancel (V_high + V_low) two_ne_zero,
        mul_assoc dC (V_high - V_low) (V_high + V_low), mul_comm (V_high - V_low) (V_high + V_low)]
  have h_diff_sq : (V_high + V_low) * (V_high - V_low) = V_high * V_high - V_low * V_low := by
    calc (V_high + V_low) * (V_high - V_low)
      _ = (V_high * V_high + V_low * V_high) - (V_high * V_low + V_low * V_low) := by
          rw [mul_sub _ V_high V_low, add_mul, add_mul]
      _ = V_high * V_high - V_low * V_low := by
          rw [mul_comm V_low V_high, add_comm (V_high * V_low) (V_low * V_low), sub_eq_add_neg, neg_add,
              add_add_add_comm (V_high * V_high) (V_high * V_low)
                (-(V_low * V_low)) (-(V_high * V_low)), add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have h_lhs :
      (-(((((V_high + V_low) / 2) * (dev.C_low * (V_high - V_low)) +
           V_high * (-(dQs + dC * V_high))) +
          ((V_high + V_low) / 2) * (-(dev.C_high * (V_high - V_low)))) +
         V_low * (dQs + dC * V_low))) * 2 =
      (V_high - V_low) * (dQs * 2) + dC * (V_high * V_high - V_low * V_low) := by
    rw [neg_mul, add_assoc (((V_high + V_low) / 2) * (dev.C_low * (V_high - V_low)))
          (V_high * (-(dQs + dC * V_high))) _, add_comm (V_high * (-(dQs + dC * V_high))) _,
        ← add_assoc (((V_high + V_low) / 2) * (dev.C_low * (V_high - V_low))) _ _,
        add_assoc _ (V_high * (-(dQs + dC * V_high))) (V_low * (dQs + dC * V_low)),
        add_mul _ _ 2, h_iso, h_diff_sq, neg_add]
    have h_rail :
        -((V_high * (-(dQs + dC * V_high)) + V_low * (dQs + dC * V_low)) * 2) =
        (V_high - V_low) * (dQs * 2) +
          (dC * (V_high * V_high - V_low * V_low) + dC * (V_high * V_high - V_low * V_low)) := by
      rw [mul_neg V_high (dQs + dC * V_high),
          add_comm (-(V_high * (dQs + dC * V_high))) (V_low * (dQs + dC * V_low)),
          ← sub_eq_add_neg, ← neg_mul _ 2, neg_sub,
          mul_add V_high dQs (dC * V_high), mul_add V_low dQs (dC * V_low),
          ← sub_add_sub_comm (V_high * dQs) (V_low * dQs)
              (V_high * (dC * V_high)) (V_low * (dC * V_low)), ← sub_mul V_high V_low dQs,
          mul_comm V_high (dC * V_high), mul_assoc dC V_high V_high,
          mul_comm V_low (dC * V_low), mul_assoc dC V_low V_low, ← mul_sub dC (V_high * V_high) (V_low * V_low),
          add_mul _ _ 2, mul_assoc (V_high - V_low) dQs 2,
          mul_comm (dC * (V_high * V_high - V_low * V_low)) 2, m90_two_mul]
    rw [h_rail, add_comm (-(dC * (V_high * V_high - V_low * V_low))) _,
        ← add_assoc ((V_high - V_low) * (dQs * 2)) _ _,
        add_assoc ((V_high - V_low) * (dQs * 2) + dC * (V_high * V_high - V_low * V_low))
          (dC * (V_high * V_high - V_low * V_low))
          (-(dC * (V_high * V_high - V_low * V_low))), add_neg_cancel, add_zero]
  have h_rhs :
      ((V_high - V_low) * (dQs + dC * ((V_high + V_low) / 2))) * 2 =
      (V_high - V_low) * (dQs * 2) + dC * (V_high * V_high - V_low * V_low) := by
    rw [mul_add (V_high - V_low) dQs _, add_mul _ _ 2, mul_assoc (V_high - V_low) dQs 2,
        mul_assoc (V_high - V_low) (dC * ((V_high + V_low) / 2)) 2,
        mul_assoc dC ((V_high + V_low) / 2) 2, div_mul_cancel (V_high + V_low) two_ne_zero,
        ← mul_assoc (V_high - V_low) dC (V_high + V_low), mul_comm (V_high - V_low) dC,
        mul_assoc dC (V_high - V_low) (V_high + V_low), mul_comm (V_high - V_low) (V_high + V_low), h_diff_sq]
  exact h_lhs.trans h_rhs.symm

/-- **Flagship Theorem 6 (`invented_m90_pyroelectric_olsen_ericsson_dielectric_cycle_power_generation`)**: **Ferroelectric Pyroelectric
    Olsen–Ericsson Dielectric Cycle Power Generation**: For a ferroelectric pyroelectric capacitor (`A_elec > 0`) cycled in temperature
    between `T_low` and `T_high` (`P_s_high < P_s_low`, `C_high ≤ C_low`) and in bias voltage between `0 ≤ V_low < V_high`,
    closed-cycle charge vanishes (`= 0`) and 4-step net extracted electrical work satisfies `W_olsen = (V_high - V_low) * ΔQ_pyro > 0`
    strictly! -/
theorem invented_m90_pyroelectric_olsen_ericsson_dielectric_cycle_power_generation
    (dev : m90_PyroelectricOlsenDevice F) (V_low V_high : F)
    (hA : (0 : F) < dev.A_elec) (hPs : dev.P_s_high < dev.P_s_low)
    (hC : dev.C_high ≤ dev.C_low) (hV_nn : (0 : F) ≤ V_low) (hV_lt : V_low < V_high) :
    let Q_A := m90_pyro_charge dev.A_elec dev.P_s_low dev.C_low V_low
    let Q_B := m90_pyro_charge dev.A_elec dev.P_s_low dev.C_low V_high
    let Q_C := m90_pyro_charge dev.A_elec dev.P_s_high dev.C_high V_high
    let Q_D := m90_pyro_charge dev.A_elec dev.P_s_high dev.C_high V_low
    ((((Q_B - Q_A) + (Q_C - Q_B)) + (Q_D - Q_C)) + (Q_A - Q_D) = 0) ∧
    (m90_olsen_four_step_extracted_work dev V_low V_high =
      (V_high - V_low) * m90_olsen_delta_q_pyro dev V_low V_high) ∧
    ((0 : F) < m90_olsen_delta_q_pyro dev V_low V_high) ∧
    ((0 : F) < m90_olsen_four_step_extracted_work dev V_low V_high) := by
  dsimp
  have h_neut := m90_olsen_cycle_charge_neutrality
    (m90_pyro_charge dev.A_elec dev.P_s_low dev.C_low V_low)
    (m90_pyro_charge dev.A_elec dev.P_s_low dev.C_low V_high)
    (m90_pyro_charge dev.A_elec dev.P_s_high dev.C_high V_high)
    (m90_pyro_charge dev.A_elec dev.P_s_high dev.C_high V_low)
  have h_area := m90_olsen_four_step_work_area_identity dev V_low V_high
  have hV_high_pos : (0 : F) < V_high := by
    cases (le_iff_lt_or_eq 0 V_low).mp hV_nn with
    | inl hpos => exact OrderedField.lt_trans hpos hV_lt
    | inr heq => rw [← heq] at hV_lt; exact hV_lt
  have hV_mid_pos : (0 : F) < m90_midpoint V_low V_high :=
    div_pos (add_pos_of_pos_of_nonneg hV_high_pos hV_nn) two_pos
  have hdQ_pos : (0 : F) < m90_olsen_delta_q_pyro dev V_low V_high :=
    add_pos_of_pos_of_nonneg
      (OrderedField.mul_pos hA (sub_pos_of_lt hPs))
      (mul_nonneg (hyst_sub_nonneg_iff.mpr hC) (le_of_lt hV_mid_pos))
  have hW_pos : (0 : F) < m90_olsen_four_step_extracted_work dev V_low V_high := by
    rw [h_area]; exact OrderedField.mul_pos (sub_pos_of_lt hV_lt) hdQ_pos
  exact ⟨h_neut, h_area, hdQ_pos, hW_pos⟩

/-! ### Part VIII: Calorimetric First-Law Balance & Clausius Second-Law Temporal Carnot Limit -/

/-- Total periodic cycle universe entropy production for a thermal-breathing engine. -/
def m90_cycle_universe_entropy
    (C_th T_init T_final T_ln Q_in Q_out T_warm T_cool : F) : F :=
  dSDeviceStep C_th T_init T_final T_ln + (Q_out / T_cool - Q_in / T_warm)

/-- Local Fourier heat-conduction step entropy production across `(T_hot, T_cold)` (`0 < T_cold ≤ T_hot`) is nonnegative (`0 ≤ Q /
    T_cold - Q / T_hot`). -/
theorem m90_fourier_conduction_entropy_nonneg
    {Q T_hot T_cold : F}
    (hQ : (0 : F) ≤ Q) (hTc : (0 : F) < T_cold) (hTh : T_cold ≤ T_hot) :
    (0 : F) ≤ Q / T_cold - Q / T_hot := by
  have hTh_pos : (0 : F) < T_hot := by
    cases (le_iff_lt_or_eq T_cold T_hot).mp hTh with
    | inl hlt => exact OrderedField.lt_trans hTc hlt
    | inr heq => rw [← heq]; exact hTc
  apply hyst_sub_nonneg_iff.mpr
  apply m90_cross_mul_le_div hTh_pos hTc
  exact m90_mul_le_mul_of_nonneg_left hTh hQ

/-- Exact Gouy–Stodola Temporal Diurnal Carnot Lost-Work Identity: `Q_in * ((T_warm - T_cool) / T_warm) - W_elec = T_cool * (Q_out /
    T_cool - Q_in / T_warm)`. -/
theorem m90_temporal_carnot_gouy_stodola_identity
    {Q_in Q_out W_elec T_warm T_cool : F}
    (hTw : T_warm ≠ 0) (hTc : T_cool ≠ 0) (h_first_law : W_elec = Q_in - Q_out) :
    Q_in * ((T_warm - T_cool) / T_warm) - W_elec =
      T_cool * (Q_out / T_cool - Q_in / T_warm) := by
  apply eq_of_mul_right_cancel hTw
  have h_lhs : (Q_in * ((T_warm - T_cool) / T_warm) - W_elec) * T_warm =
      Q_out * T_warm - Q_in * T_cool := by
    rw [h_first_law, sub_mul, mul_assoc Q_in _ T_warm, div_mul_cancel _ hTw,
        mul_sub Q_in T_warm T_cool, sub_mul Q_in Q_out T_warm, sub_eq_add_neg (Q_in * T_warm - Q_in * T_cool) _,
        sub_eq_add_neg (Q_in * T_warm) (Q_in * T_cool),
        sub_eq_add_neg (Q_in * T_warm) (Q_out * T_warm), neg_add, neg_neg,
        add_add_add_comm (Q_in * T_warm) (-(Q_in * T_cool)) (-(Q_in * T_warm)) (Q_out * T_warm),
        add_neg_cancel, zero_add, add_comm (-(Q_in * T_cool)) (Q_out * T_warm), ← sub_eq_add_neg]
  have h_rhs : (T_cool * (Q_out / T_cool - Q_in / T_warm)) * T_warm =
      Q_out * T_warm - Q_in * T_cool := by
    rw [mul_sub T_cool (Q_out / T_cool) (Q_in / T_warm), mul_div_cancel_left Q_out hTc, sub_mul,
        mul_assoc T_cool (Q_in / T_warm) T_warm, div_mul_cancel Q_in hTw, mul_comm T_cool Q_in]
  exact h_lhs.trans h_rhs.symm

/-- **Flagship Theorem 7 (`invented_m90_thermal_breathing_first_law_calorimetric_energy_balance`)**: **Exact First-Law Calorimetric
    Energy Balance (Single-Step, Multi-Step Trajectory, & Periodic Cycle)**: Coupling internal PCM calorimetric thermal storage
    `uThermal C_th T_core T_ref`, 6-face Fourier heat inflow `Q_env_in = dt * (K_shell * (T_env_mid - T_core_mid))`, and generated
    electrical work `W_elec` (`C_th * (T_1 - T_0) = Q_env_in - W_elec`), proves exact reference-invariant single-step, `K`-step
    trajectory, and periodic-cycle energy conservation! -/
theorem invented_m90_thermal_breathing_first_law_calorimetric_energy_balance
    (C_th T_ref dt K_shell T_0 T_1 T_env_mid T_core_mid W_elec : F)
    (K : Nat) (T_traj W_traj Q_env_traj : Nat → F)
    (h_step_1 : C_th * (T_1 - T_0) = dt * (K_shell * (T_env_mid - T_core_mid)) - W_elec)
    (h_traj : ∀ k : Nat, C_th * (T_traj (k + 1) - T_traj k) = Q_env_traj k - W_traj k) :
    ((uThermal C_th T_1 T_ref - uThermal C_th T_0 T_ref) + W_elec =
      dt * (K_shell * (T_env_mid - T_core_mid))) ∧
    ((uThermal C_th (T_traj K) T_ref - uThermal C_th (T_traj 0) T_ref) +
      cumTrajectorySum W_traj K = cumTrajectorySum Q_env_traj K) ∧
    (T_traj K = T_traj 0 → cumTrajectorySum W_traj K = cumTrajectorySum Q_env_traj K) := by
  have h1 : (uThermal C_th T_1 T_ref - uThermal C_th T_0 T_ref) + W_elec =
      dt * (K_shell * (T_env_mid - T_core_mid)) := by
    rw [uThermal_diff, h_step_1, sub_add_cancel]
  have h_k : ∀ k : Nat, (uThermal C_th (T_traj (k + 1)) T_ref - uThermal C_th (T_traj k) T_ref) + W_traj k =
        Q_env_traj k := by
    intro k; rw [uThermal_diff, h_traj k, sub_add_cancel]
  have h2 := simulator_trajectory_conservation K
    (fun k => uThermal C_th (T_traj k) T_ref) W_traj Q_env_traj h_k
  dsimp at h2
  refine ⟨h1, h2, ?_⟩
  intro h_per; rw [h_per, sub_self, zero_add] at h2; exact h2

/-- **Flagship Theorem 8 (`invented_m90_thermal_breathing_clausius_second_law_entropy_positivity`)**: **Clausius Second-Law Positivity
    & The Temporal Diurnal Carnot Efficiency Limit**: Across a complete periodic ambient cycle (`T_core_final = T_core_init`, `0 <
    T_cool < T_warm`) with `W_elec_cycle = Q_in - Q_out` and `Q_in / T_warm ≤ Q_out / T_cool`, proves `ΔS_core_cycle = 0`, `0 ≤
    ΔS_univ_cycle`, and `W_elec_cycle ≤ Q_in * ((T_warm - T_cool) / T_warm)`! -/
theorem invented_m90_thermal_breathing_clausius_second_law_entropy_positivity
    (C_th T_core_init T_core_final T_ln Q_in Q_out W_elec_cycle T_warm T_cool : F)
    (h_periodic : T_core_final = T_core_init)
    (hTc_pos : (0 : F) < T_cool) (h_swing : T_cool < T_warm)
    (h_first_law : W_elec_cycle = Q_in - Q_out)
    (h_clausius : Q_in / T_warm ≤ Q_out / T_cool) :
    dSDeviceStep C_th T_core_init T_core_final T_ln = 0 ∧
    (0 : F) ≤ m90_cycle_universe_entropy
      C_th T_core_init T_core_final T_ln Q_in Q_out T_warm T_cool ∧
    W_elec_cycle ≤ Q_in * ((T_warm - T_cool) / T_warm) ∧
    ((0 : F) < (T_warm - T_cool) / T_warm ∧ (T_warm - T_cool) / T_warm < 1) := by
  have hTw_pos : (0 : F) < T_warm := OrderedField.lt_trans hTc_pos h_swing
  have h_dS_core : dSDeviceStep C_th T_core_init T_core_final T_ln = 0 := by
    unfold dSDeviceStep; rw [h_periodic, sub_self, mul_zero, div_eq_mul_inv, zero_mul]
  have h_dS_nn : (0 : F) ≤ Q_out / T_cool - Q_in / T_warm := hyst_sub_nonneg_iff.mpr h_clausius
  have h_univ_nn : (0 : F) ≤ m90_cycle_universe_entropy
      C_th T_core_init T_core_final T_ln Q_in Q_out T_warm T_cool := by
    unfold m90_cycle_universe_entropy; rw [h_dS_core, zero_add]; exact h_dS_nn
  have h_carnot : W_elec_cycle ≤ Q_in * ((T_warm - T_cool) / T_warm) := by
    apply hyst_sub_nonneg_iff.mp
    rw [m90_temporal_carnot_gouy_stodola_identity (ne_of_gt hTw_pos) (ne_of_gt hTc_pos) h_first_law]
    exact mul_nonneg (le_of_lt hTc_pos) h_dS_nn
  have h_eff_lt_one : (T_warm - T_cool) / T_warm < 1 := by
    apply lt_of_sub_pos
    have hid : (1 : F) - (T_warm - T_cool) / T_warm = T_cool / T_warm := by
      apply eq_of_mul_right_cancel (ne_of_gt hTw_pos)
      rw [sub_mul, one_mul, div_mul_cancel _ (ne_of_gt hTw_pos), div_mul_cancel _ (ne_of_gt hTw_pos),
          sub_eq_add_neg T_warm (T_warm - T_cool), neg_sub, add_comm T_warm (T_cool - T_warm), sub_add_cancel]
    rw [hid]; exact div_pos hTc_pos hTw_pos
  exact ⟨h_dS_core, h_univ_nn, h_carnot, ⟨div_pos (sub_pos_of_lt h_swing) hTw_pos, h_eff_lt_one⟩⟩

/-! ### Part IX: Multi-Shell Cascaded Thermal Resonator Delay Ladder -/

/-- Total rectified electrical power harvested across an `N`-shell concentric thermal delay ladder. -/
def m90_multi_shell_ladder_power
    (N : Nat) (G_load alpha_S : Fin N → F) (T_rad : Nat → F) : F :=
  finSum N (fun k =>
    m90_full_bridge_rectified_power (G_load k) (alpha_S k) (T_rad k.val - T_rad (k.val + 1)))

/-- Core-tracking step response factor `Β = (dt · K) / (2 · C + dt · K)` lies strictly in `(0, 1)`. -/
theorem m90_core_tracking_factor_in_unit_interval {C_th dt K_shell : F}
    (hC : (0 : F) < C_th) (hdt : (0 : F) < dt) (hK : (0 : F) < K_shell) :
    (0 : F) < m90_core_tracking_factor C_th dt K_shell ∧
    m90_core_tracking_factor C_th dt K_shell < 1 := by
  unfold m90_core_tracking_factor
  have hdtK : (0 : F) < dt * K_shell := OrderedField.mul_pos hdt hK
  have hD : (0 : F) < 2 * C_th + dt * K_shell := add_pos (OrderedField.mul_pos two_pos hC) hdtK
  refine ⟨div_pos hdtK hD, ?_⟩
  apply lt_of_sub_pos
  have hid : (1 : F) - (dt * K_shell) / (2 * C_th + dt * K_shell) =
      (2 * C_th) / (2 * C_th + dt * K_shell) := by
    apply eq_of_mul_right_cancel (ne_of_gt hD)
    rw [sub_mul, one_mul, div_mul_cancel _ (ne_of_gt hD), div_mul_cancel _ (ne_of_gt hD), add_sub_cancel]
  rw [hid]; exact div_pos (OrderedField.mul_pos two_pos hC) hD

/-- **Flagship Theorem 9 (`invented_m90_multi_shell_cascaded_thermal_resonator_ladder`)**: **Concentric `N`-Shell Thermal Delay Ladder
    & Two-Stage Multi-Timescale Cascade**: Proves exact radial temperature-drop and series Seebeck EMF telescoping across `N` nested
    shells, strictly positive multi-shell rectified power whenever any shell `k0` sustains a non-zero lag, and strict `(0, 1)` tracking
    attenuation + non-zero deep-core cascaded lag! -/
theorem invented_m90_multi_shell_cascaded_thermal_resonator_ladder
    (N : Nat) (G_load alpha_S : Fin N → F) (T_rad : Nat → F) (alpha_0 : F)
    (C_1 K_1 C_2 K_2 dt T_env_0 T_env_1 : F)
    (hG_nn : ∀ k : Fin N, (0 : F) ≤ G_load k)
    (hC1 : (0 : F) < C_1) (hK1 : (0 : F) < K_1)
    (hC2 : (0 : F) < C_2) (hK2 : (0 : F) < K_2) (hdt : (0 : F) < dt) :
    (finSum N (fun k => T_rad k.val - T_rad (k.val + 1)) = T_rad 0 - T_rad N) ∧
    (finSum N (fun k => alpha_0 * (T_rad k.val - T_rad (k.val + 1))) =
      alpha_0 * (T_rad 0 - T_rad N)) ∧
    (∀ k0 : Fin N, (0 : F) < G_load k0 → alpha_S k0 ≠ 0 → T_rad k0.val ≠ T_rad (k0.val + 1) →
      (0 : F) < m90_multi_shell_ladder_power N G_load alpha_S T_rad) ∧
    ((0 : F) < m90_core_tracking_factor C_1 dt K_1 ∧
     m90_core_tracking_factor C_1 dt K_1 < 1 ∧
     (T_env_1 ≠ T_env_0 →
      (m90_core_tracking_factor C_1 dt K_1 * m90_thermal_lag_factor C_2 dt K_2) *
        (T_env_1 - T_env_0) ≠ 0)) := by
  have h_tele := yee2d_finSum_telescope N T_rad
  have h_series : finSum N (fun k => alpha_0 * (T_rad k.val - T_rad (k.val + 1))) =
      alpha_0 * (T_rad 0 - T_rad N) := by rw [← mul_finSum N alpha_0, h_tele]
  have h_beta1 := m90_core_tracking_factor_in_unit_interval hC1 hdt hK1
  have h_lam2 := (m90_thermal_lag_factor_bounds hC2 hdt hK2).1
  refine ⟨h_tele, h_series, ?_, ⟨h_beta1.1, h_beta1.2, ?_⟩⟩
  · intro k0 hGk0 ha_k0 hdT_ne
    unfold m90_multi_shell_ladder_power
    apply finSum_pos_of_pos_at N _ ?_ k0 ?_
    · intro k; unfold m90_full_bridge_rectified_power; exact mul_nonneg (hG_nn k) (sq_nonneg _)
    · unfold m90_full_bridge_rectified_power
      exact OrderedField.mul_pos hGk0
        (sq_pos_of_ne_zero (mul_ne_zero ha_k0 (fun hz => hdT_ne (sub_eq_zero_iff.mp hz))))
  · intro h_swing
    exact mul_ne_zero (ne_of_gt (OrderedField.mul_pos h_beta1.1 h_lam2))
      (fun hz => h_swing (sub_eq_zero_iff.mp hz))

/-! ### Part X: Industrial Duty-Cycle Machine Vibration + Thermal-Breathing Hybrid Harvester -/

/-- Piezoelectric / electromagnetic vibration harvester power `P_vib = c_piezo · v_vib²`. -/
def m90_vibration_harvester_power (c_piezo v_vib : F) : F := c_piezo * sq v_vib

/-- Combined industrial hybrid DC-bus power summing rectified thermal breathing + machine vibration. -/
def m90_hybrid_thermal_vibration_power
    (G_teg alpha_S dT_shell c_piezo v_vib : F) : F :=
  m90_full_bridge_rectified_power G_teg alpha_S dT_shell +
    m90_vibration_harvester_power c_piezo v_vib

/-- **Flagship Theorem 10 (`invented_m90_industrial_duty_cycle_machine_vibration_plus_thermal_hybrid`)**: **Industrial Duty-Cycle
    Machine Vibration + Thermal-Breathing Hybrid Harvester**: Proves strict additive synergy over both single-modality harvesters
    during machine-ON warmup, continuous positive thermal-inertia power during machine-OFF cooldown (`v_vib = 0`), and strict
    full-duty-cycle harvested energy dominance over vibration-only harvesters! -/
theorem invented_m90_industrial_duty_cycle_machine_vibration_plus_thermal_hybrid
    (G_teg alpha_S dT_warmup dT_cooldown c_piezo v_vib_on dt_on dt_off : F)
    (hG : (0 : F) < G_teg) (halpha : alpha_S ≠ 0) (hc : (0 : F) < c_piezo)
    (hdT_on : dT_warmup ≠ 0) (hv_on : v_vib_on ≠ 0) (hdT_off : dT_cooldown ≠ 0)
    (hdt_on : (0 : F) < dt_on) (hdt_off : (0 : F) < dt_off) :
    (m90_vibration_harvester_power c_piezo v_vib_on <
      m90_hybrid_thermal_vibration_power G_teg alpha_S dT_warmup c_piezo v_vib_on) ∧
    (m90_full_bridge_rectified_power G_teg alpha_S dT_warmup <
      m90_hybrid_thermal_vibration_power G_teg alpha_S dT_warmup c_piezo v_vib_on) ∧
    (m90_vibration_harvester_power c_piezo 0 = 0 ∧
     (0 : F) < m90_hybrid_thermal_vibration_power G_teg alpha_S dT_cooldown c_piezo 0) ∧
    (dt_on * m90_vibration_harvester_power c_piezo v_vib_on <
      dt_on * m90_hybrid_thermal_vibration_power G_teg alpha_S dT_warmup c_piezo v_vib_on +
      dt_off * m90_hybrid_thermal_vibration_power G_teg alpha_S dT_cooldown c_piezo 0) := by
  have hP_th_on : (0 : F) < m90_full_bridge_rectified_power G_teg alpha_S dT_warmup :=
    OrderedField.mul_pos hG (sq_pos_of_ne_zero (mul_ne_zero halpha hdT_on))
  have hP_vib_on : (0 : F) < m90_vibration_harvester_power c_piezo v_vib_on :=
    OrderedField.mul_pos hc (sq_pos_of_ne_zero hv_on)
  have hP_th_off : (0 : F) < m90_full_bridge_rectified_power G_teg alpha_S dT_cooldown :=
    OrderedField.mul_pos hG (sq_pos_of_ne_zero (mul_ne_zero halpha hdT_off))
  have hP_vib_zero : m90_vibration_harvester_power c_piezo 0 = 0 := by
    unfold m90_vibration_harvester_power sq; rw [mul_zero, mul_zero]
  have h_gt_vib : m90_vibration_harvester_power c_piezo v_vib_on <
      m90_hybrid_thermal_vibration_power G_teg alpha_S dT_warmup c_piezo v_vib_on := by
    unfold m90_hybrid_thermal_vibration_power
    have h1 := OrderedField.add_lt_add_left hP_th_on (m90_vibration_harvester_power c_piezo v_vib_on)
    rw [add_zero, add_comm] at h1; exact h1
  have h_gt_th : m90_full_bridge_rectified_power G_teg alpha_S dT_warmup <
      m90_hybrid_thermal_vibration_power G_teg alpha_S dT_warmup c_piezo v_vib_on := by
    unfold m90_hybrid_thermal_vibration_power
    have h1 := OrderedField.add_lt_add_left hP_vib_on
      (m90_full_bridge_rectified_power G_teg alpha_S dT_warmup)
    rw [add_zero] at h1; exact h1
  have h_off_pos : (0 : F) < m90_hybrid_thermal_vibration_power G_teg alpha_S dT_cooldown c_piezo 0 := by
    unfold m90_hybrid_thermal_vibration_power; rw [hP_vib_zero, add_zero]; exact hP_th_off
  have h_off_e : (0 : F) <
      dt_off * m90_hybrid_thermal_vibration_power G_teg alpha_S dT_cooldown c_piezo 0 :=
    OrderedField.mul_pos hdt_off h_off_pos
  have h_cycle_gain :
      dt_on * m90_vibration_harvester_power c_piezo v_vib_on <
      dt_on * m90_hybrid_thermal_vibration_power G_teg alpha_S dT_warmup c_piezo v_vib_on +
      dt_off * m90_hybrid_thermal_vibration_power G_teg alpha_S dT_cooldown c_piezo 0 := by
    have h_add := OrderedField.add_lt_add_left h_off_e
      (dt_on * m90_hybrid_thermal_vibration_power G_teg alpha_S dT_warmup c_piezo v_vib_on)
    rw [add_zero] at h_add
    exact OrderedField.lt_trans (mul_lt_mul_of_pos_left h_gt_vib hdt_on) h_add
  exact ⟨h_gt_vib, h_gt_th, ⟨hP_vib_zero, h_off_pos⟩, h_cycle_gain⟩

/-! ### Part XI: Multi-Day IoT Battery Net-Positive Energy Autonomy -/

/-- Canonical embedding of `Nat` day counters into any `OrderedField F`. -/
def m90_nat_to_field : Nat → F
  | 0 => 0
  | d + 1 => m90_nat_to_field d + 1

/-- Nonnegativity of `m90_nat_to_field D` for every `D : Nat`. -/
theorem m90_nat_to_field_nonneg : ∀ D : Nat, (0 : F) ≤ m90_nat_to_field D
  | 0 => le_refl 0
  | d + 1 => add_nonneg (m90_nat_to_field_nonneg d) (le_of_lt OrderedField.zero_lt_one)

/-- **Flagship Theorem 11 (`invented_m90_multi_day_iot_battery_net_positive_energy_autonomy`)**: **Multi-Day IoT Battery /
    Supercapacitor Perpetual Energy Autonomy**: Whenever daily harvested thermal-breathing energy satisfies `E_load d ≤ E_sleep_day <
    W_harv_day ≤ W_harv d`, proves exact `D`-day telescoping ledger conservation, strict day-over-day battery growth, linear surplus
    accumulation, and perpetual brownout immunity (`E_min_cutoff ≤ E_bat D`)! -/
theorem invented_m90_multi_day_iot_battery_net_positive_energy_autonomy
    (E_bat W_harv E_load : Nat → F) (W_harv_day E_sleep_day E_min_cutoff : F)
    (h_ledger : ∀ d : Nat, (E_bat (d + 1) - E_bat d) + E_load d = W_harv d)
    (h_harv_floor : ∀ d : Nat, W_harv_day ≤ W_harv d)
    (h_load_ceil : ∀ d : Nat, E_load d ≤ E_sleep_day)
    (h_autonomy : E_sleep_day < W_harv_day)
    (h_init_safe : E_min_cutoff ≤ E_bat 0) :
    (∀ D : Nat, E_bat D - E_bat 0 = cumTrajectorySum W_harv D - cumTrajectorySum E_load D) ∧
    (∀ d : Nat, E_bat d < E_bat (d + 1)) ∧
    (∀ D : Nat, E_bat 0 + m90_nat_to_field D * (W_harv_day - E_sleep_day) ≤ E_bat D ∧
      E_min_cutoff ≤ E_bat D) := by
  have h_margin_pos : (0 : F) < W_harv_day - E_sleep_day := sub_pos_of_lt h_autonomy
  have h_step_margin : ∀ d : Nat, W_harv_day - E_sleep_day ≤ E_bat (d + 1) - E_bat d := by
    intro d
    have h_eq : E_bat (d + 1) - E_bat d = W_harv d - E_load d := by
      rw [← h_ledger d, add_sub_cancel]
    rw [h_eq, sub_eq_add_neg W_harv_day E_sleep_day, sub_eq_add_neg (W_harv d) (E_load d)]
    exact hyst_add_le_add (h_harv_floor d) (hyst_neg_le_neg (h_load_ceil d))
  refine ⟨?_, ?_, ?_⟩
  · intro D
    have h_traj := simulator_trajectory_conservation D E_bat E_load W_harv h_ledger
    rw [← h_traj, add_sub_cancel]
  · intro d
    apply lt_of_sub_pos
    cases (le_iff_lt_or_eq (W_harv_day - E_sleep_day) (E_bat (d + 1) - E_bat d)).mp
      (h_step_margin d) with
    | inl hlt => exact OrderedField.lt_trans h_margin_pos hlt
    | inr heq => rw [← heq]; exact h_margin_pos
  · intro D
    have h_grow : E_bat 0 + m90_nat_to_field D * (W_harv_day - E_sleep_day) ≤ E_bat D := by
      induction D with
      | zero =>
        show E_bat 0 + 0 * (W_harv_day - E_sleep_day) ≤ E_bat 0
        rw [zero_mul, add_zero]; exact le_refl (E_bat 0)
      | succ d ih =>
        show E_bat 0 + (m90_nat_to_field d + 1) * (W_harv_day - E_sleep_day) ≤ E_bat (d + 1)
        rw [add_mul, one_mul, ← add_assoc]
        have h1 := hyst_add_le_add ih (h_step_margin d)
        rw [add_comm (E_bat d) (E_bat (d + 1) - E_bat d), sub_add_cancel] at h1; exact h1
    have h_e0_le : E_bat 0 ≤ E_bat 0 + m90_nat_to_field D * (W_harv_day - E_sleep_day) := by
      apply hyst_sub_nonneg_iff.mp; rw [add_comm (E_bat 0) _, add_sub_cancel]
      exact mul_nonneg (m90_nat_to_field_nonneg D) (le_of_lt h_margin_pos)
    exact ⟨h_grow, hyst_le_trans h_init_safe (hyst_le_trans h_e0_le h_grow)⟩

/-! ### Part XII: Concrete Desert `20 K` Diurnal PCM Sensor Beacon Rational Witness -/

/-- Exact rational constant `10` in any `OrderedField F`. -/
def m90_ten : F := ((4 : F) + 4) + 2

/-- Exact desert diurnal ambient swing `ΔT_desert = 20 K` (`2 * 10`). -/
def m90_desert_swing_20k : F := (2 : F) * m90_ten

/-- Desert nighttime uniform ambient temperature `T_cool = 290 K` (`29 * 10`, `17 °C`). -/
def m90_desert_T_cool_290k : F := ((3 : F) * m90_ten - 1) * m90_ten

/-- Desert daytime uniform ambient temperature `T_warm = 310 K` (`290 + 20`, `37 °C`). -/
def m90_desert_T_warm_310k : F := m90_desert_T_cool_290k + m90_desert_swing_20k

/-- Symmetric 6-face desert thermoelectric enclosure (`1 / 3` W/K per face, `K_shell = 2` W/K). -/
def m90_desert_six_face_shell : m90_SixFaceShellConductances F :=
  { K_px := (1 : F) / 3, K_nx := (1 : F) / 3,
    K_py := (1 : F) / 3, K_ny := (1 : F) / 3,
    K_pz := (1 : F) / 3, K_nz := (1 : F) / 3 }

/-- **Flagship Theorem 12 (`invented_m90_concrete_desert_20k_diurnal_pcm_sensor_beacon_witness`)**: **Constructive Rational Desert `20
    K` Diurnal PCM Sensor Beacon Witness (`290 K ↔ 310 K`)**: Inside `m90_desert_six_face_shell` (`∇T_env = 0` on all 6 faces, `K_shell
    = 2` W/K, `dt = 3` h, Bi₂Te₃ array `alpha_S = 2 / 25` V/K, `R_int = 1` Ω, paraffin PCM core `C_pcm = 5` vs `C_sens = 1`, BLE sensor
    daily load `E_sleep_day = 1 / 8` Wh), proves zero spatial environmental gradient, `2.5×` PCM spatial-drop amplification (`25 / 4` K
    vs `5 / 2` K), continuous `1 / 16` W rectified power day and night, `3×` sensor autonomy margin (`3 / 8 > 1 / 8`), and strict
    Temporal Diurnal Carnot compliance (`W_cycle = 3 / 8 < Q_in * (2 / 31) = 75 / 31`)! -/
theorem invented_m90_concrete_desert_20k_diurnal_pcm_sensor_beacon_witness :
    let sh      := m90_desert_six_face_shell (F := F)
    let b_night := m90_uniform_six_face_ambient (m90_desert_T_cool_290k (F := F))
    let b_day   := m90_uniform_six_face_ambient (m90_desert_T_warm_310k (F := F))
    let C_pcm   := m90_pcm_effective_capacity (1 : F) 4 1
    let dt      := (3 : F)
    let K_shell := m90_total_six_face_conductance sh
    let dT_sens := m90_thermal_lag_factor (1 : F) dt K_shell *
                     (m90_desert_T_warm_310k - m90_desert_T_cool_290k)
    let dT_pcm  := m90_thermal_lag_factor C_pcm dt K_shell *
                     (m90_desert_T_warm_310k - m90_desert_T_cool_290k)
    let alpha_S := (2 : F) / (C_pcm * C_pcm)
    let P_day   := m90_matched_teg_power alpha_S 1 dT_pcm
    let P_night := m90_matched_teg_power alpha_S 1 (-dT_pcm)
    let W_cycle := dt * P_day + dt * P_night
    let E_sleep := (1 : F) / (4 + 4)
    let Q_in    := dt * (K_shell * dT_pcm)
    (b_night.T_px - b_night.T_nx = 0 ∧ b_day.T_px - b_day.T_nx = 0 ∧
     m90_desert_T_warm_310k - m90_desert_T_cool_290k = m90_desert_swing_20k (F := F)) ∧
    (K_shell = 2 ∧ C_pcm = 4 + 1 ∧
     dT_sens = (4 + 1 : F) / 2 ∧ dT_pcm = ((4 + 1 : F) * (4 + 1)) / 4 ∧
     dT_sens < dT_pcm) ∧
    (P_day = (1 : F) / (4 * 4) ∧ P_night = (1 : F) / (4 * 4) ∧
     W_cycle = (3 : F) / (4 + 4) ∧ E_sleep < W_cycle) ∧
    ((m90_desert_T_warm_310k - m90_desert_T_cool_290k) / m90_desert_T_warm_310k =
      (2 : F) / ((3 : F) * m90_ten + 1) ∧
     W_cycle < Q_in * ((m90_desert_T_warm_310k - m90_desert_T_cool_290k) / m90_desert_T_warm_310k)) := by
  dsimp
  have h1_pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt h1_pos
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt three_pos
  have h5_pos : (0 : F) < (4 : F) + 1 := add_pos four_pos h1_pos
  have h5_ne : (4 : F) + 1 ≠ 0 := ne_of_gt h5_pos
  have h8_pos : (0 : F) < (4 : F) + 4 := add_pos four_pos four_pos
  have h8_ne : (4 : F) + 4 ≠ 0 := ne_of_gt h8_pos
  have h10_pos : (0 : F) < m90_ten (F := F) := add_pos h8_pos two_pos
  have h10_ne : m90_ten (F := F) ≠ 0 := ne_of_gt h10_pos
  have h16_ne : (4 : F) * 4 ≠ 0 := ne_of_gt (OrderedField.mul_pos four_pos four_pos)
  have h25_ne : ((4 : F) + 1) * (4 + 1) ≠ 0 := mul_ne_zero h5_ne h5_ne
  have h31_pos : (0 : F) < (3 : F) * m90_ten + 1 :=
    add_pos (OrderedField.mul_pos three_pos h10_pos) h1_pos
  have h31_ne : (3 : F) * m90_ten + 1 ≠ 0 := ne_of_gt h31_pos
  have h22 : (2 : F) * 2 = 4 := by rw [m90_two_mul 2]; rfl
  have h32 : (3 : F) * 2 = 4 + 2 := by
    show ((2 : F) + 1) * 2 = 4 + 2; rw [add_mul, one_mul, h22]
  have h10_2x5 : m90_ten (F := F) = (2 : F) * (4 + 1) := by
    unfold m90_ten; rw [m90_two_mul ((4 : F) + 1), add_add_add_comm 4 1 4 1]; rfl
  have h20_eq : m90_desert_swing_20k (F := F) = (4 : F) * (4 + 1) := by
    unfold m90_desert_swing_20k; rw [h10_2x5, ← mul_assoc (2 : F) 2 (4 + 1), h22]
  have h_swing_eq :
      m90_desert_T_warm_310k (F := F) - m90_desert_T_cool_290k = m90_desert_swing_20k := by
    unfold m90_desert_T_warm_310k
    rw [add_comm m90_desert_T_cool_290k m90_desert_swing_20k, add_sub_cancel]
  have hK_eq : m90_total_six_face_conductance (m90_desert_six_face_shell (F := F)) = 2 := by
    unfold m90_total_six_face_conductance m90_desert_six_face_shell; dsimp
    have h3third : (((1 : F) / 3 + (1 : F) / 3) + (1 : F) / 3) = 1 := by
      apply eq_of_mul_right_cancel h3_ne
      rw [add_mul, add_mul, div_mul_cancel _ h3_ne, one_mul]; rfl
    rw [add_assoc ((((1 : F) / 3 + (1 : F) / 3) + (1 : F) / 3) + (1 : F) / 3) _ _,
        add_assoc (((1 : F) / 3 + (1 : F) / 3) + (1 : F) / 3) _ _,
        ← add_assoc ((1 : F) / 3) ((1 : F) / 3) ((1 : F) / 3), h3third]; rfl
  have hCp_eq : m90_pcm_effective_capacity (1 : F) 4 1 = 4 + 1 := by
    unfold m90_pcm_effective_capacity
    have h41 : (4 : F) / 1 = 4 := by
      apply eq_of_mul_right_cancel h1_ne; rw [div_mul_cancel _ h1_ne, mul_one]
    rw [h41, add_comm (1 : F) 4]
  have hdT_sens_eq :
      m90_thermal_lag_factor (1 : F) 3
        (m90_total_six_face_conductance (m90_desert_six_face_shell (F := F))) *
      (m90_desert_T_warm_310k - m90_desert_T_cool_290k) = (4 + 1 : F) / 2 := by
    rw [hK_eq, h_swing_eq, h20_eq]; unfold m90_thermal_lag_factor
    have h_den : (2 : F) * 1 + 3 * 2 = (4 : F) * 2 := by
      rw [mul_one, h32, add_comm (2 : F) (4 + 2), add_assoc (4 : F) 2 2, mul_comm (4 : F) 2, m90_two_mul 4]; rfl
    rw [h_den, m90_div_mul_eq_mul_div, one_mul]
    apply eq_of_mul_right_cancel (mul_ne_zero four_ne_zero two_ne_zero)
    rw [div_mul_cancel _ (mul_ne_zero four_ne_zero two_ne_zero),
        mul_comm (4 : F) 2, ← mul_assoc ((4 + 1 : F) / 2) 2 4,
        div_mul_cancel _ two_ne_zero, mul_comm (4 + 1 : F) 4]
  have hdT_pcm_eq :
      m90_thermal_lag_factor (m90_pcm_effective_capacity (1 : F) 4 1) 3
        (m90_total_six_face_conductance (m90_desert_six_face_shell (F := F))) *
      (m90_desert_T_warm_310k - m90_desert_T_cool_290k) =
      ((4 + 1 : F) * (4 + 1)) / 4 := by
    rw [hCp_eq, hK_eq, h_swing_eq, h20_eq]; unfold m90_thermal_lag_factor
    have h_den16 : (2 : F) * (4 + 1) + 3 * 2 = (4 : F) * 4 := by
      rw [← h10_2x5, h32]; unfold m90_ten
      have h44 : (4 : F) * 4 = (4 + 4) + (4 + 4) := by
        show ((2 : F) + 2) * 4 = (4 + 4) + (4 + 4); rw [add_mul, m90_two_mul 4]
      rw [h44, add_assoc ((4 : F) + 4) 2 (4 + 2),
          ← add_assoc (2 : F) 4 2, add_comm (2 : F) 4, add_assoc (4 : F) 2 2]; rfl
    rw [h_den16, m90_div_mul_eq_mul_div]
    apply eq_of_mul_right_cancel h16_ne
    rw [div_mul_cancel _ h16_ne, ← mul_assoc (((4 + 1 : F) * (4 + 1)) / 4) 4 4,
        div_mul_cancel _ four_ne_zero, mul_comm (4 : F) (4 + 1), mul_assoc (4 + 1 : F) (4 + 1) 4]
  have hdT_lt : (4 + 1 : F) / 2 < ((4 + 1 : F) * (4 + 1)) / 4 := by
    apply m90_cross_mul_lt_div two_pos four_pos
    rw [mul_assoc (4 + 1 : F) (4 + 1) 2]
    apply mul_lt_mul_of_pos_left _ h5_pos
    rw [mul_comm (4 + 1 : F) 2, ← h10_2x5]; unfold m90_ten
    have h1 := OrderedField.add_lt_add_left (add_pos four_pos two_pos) (4 : F)
    rw [add_zero, ← add_assoc (4 : F) 4 2] at h1; exact h1
  have h_voc_half :
      ((2 : F) / ((m90_pcm_effective_capacity (1 : F) 4 1) *
                  (m90_pcm_effective_capacity (1 : F) 4 1))) *
      (((4 + 1 : F) * (4 + 1)) / 4) = (1 : F) / 2 := by
    rw [hCp_eq]; apply eq_of_mul_right_cancel four_ne_zero
    rw [mul_assoc _ _ 4, div_mul_cancel _ four_ne_zero, div_mul_cancel _ h25_ne]
    have h_r : ((1 : F) / 2) * 4 = 2 := by
      rw [← h22, ← mul_assoc ((1 : F) / 2) 2 2, div_mul_cancel _ two_ne_zero, one_mul]
    exact h_r.symm
  have hP_day_eq :
      m90_matched_teg_power
        ((2 : F) / ((m90_pcm_effective_capacity (1 : F) 4 1) *
                    (m90_pcm_effective_capacity (1 : F) 4 1))) 1
        (m90_thermal_lag_factor (m90_pcm_effective_capacity (1 : F) 4 1) 3
          (m90_total_six_face_conductance (m90_desert_six_face_shell (F := F))) *
         (m90_desert_T_warm_310k - m90_desert_T_cool_290k)) = (1 : F) / (4 * 4) := by
    rw [hdT_pcm_eq]; unfold m90_matched_teg_power m90_seebeck_open_circuit_emf
    rw [h_voc_half, mul_one]; apply eq_of_mul_right_cancel h16_ne
    rw [div_mul_cancel _ h16_ne, ← mul_assoc (sq ((1 : F) / 2) / 4) 4 4, div_mul_cancel _ four_ne_zero]
    unfold sq; rw [← h22, mul_mul_mul_comm ((1 : F) / 2) ((1 : F) / 2) 2 2,
        div_mul_cancel _ two_ne_zero, mul_one]
  have hP_night_eq :
      m90_matched_teg_power
        ((2 : F) / ((m90_pcm_effective_capacity (1 : F) 4 1) *
                    (m90_pcm_effective_capacity (1 : F) 4 1))) 1
        (-(m90_thermal_lag_factor (m90_pcm_effective_capacity (1 : F) 4 1) 3
          (m90_total_six_face_conductance (m90_desert_six_face_shell (F := F))) *
         (m90_desert_T_warm_310k - m90_desert_T_cool_290k))) = (1 : F) / (4 * 4) := by
    have h_sym : ∀ a R x : F, m90_matched_teg_power a R (-x) = m90_matched_teg_power a R x := by
      intro a R x; unfold m90_matched_teg_power m90_seebeck_open_circuit_emf sq
      rw [mul_neg, neg_mul_neg]
    rw [h_sym, hP_day_eq]
  have hW_eq :
      (3 : F) * ((1 : F) / (4 * 4)) + (3 : F) * ((1 : F) / (4 * 4)) = (3 : F) / (4 + 4) := by
    rw [← m90_two_mul ((3 : F) * ((1 : F) / (4 * 4)))]
    apply eq_of_mul_right_cancel h16_ne
    have h16_82 : (4 : F) * 4 = (4 + 4) * 2 := by
      rw [add_mul (4 : F) 4 2, mul_comm (4 : F) 2, m90_two_mul 4]
      show ((2 : F) + 2) * 4 = (4 + 4) + (4 + 4); rw [add_mul, m90_two_mul 4]
    rw [mul_comm (2 : F) ((3 : F) * _), mul_assoc (3 : F) ((1 : F) / (4 * 4)) 2,
        mul_assoc (3 : F) _ (4 * 4), mul_comm (((1 : F) / (4 * 4)) * 2) (4 * 4),
        ← mul_assoc (4 * 4) ((1 : F) / (4 * 4)) 2, mul_div_cancel_left 1 h16_ne, one_mul,
        h16_82, ← mul_assoc ((3 : F) / (4 + 4)) (4 + 4) 2, div_mul_cancel _ h8_ne]
  have h_auto : (1 : F) / (4 + 4) < (3 : F) / (4 + 4) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    apply mul_lt_mul_of_pos_right _ (inv_pos h8_pos)
    have h1 := OrderedField.add_lt_add_left two_pos (1 : F)
    rw [add_zero, add_comm (1 : F) 2] at h1; exact h1
  have h_Twarm_fact : m90_desert_T_warm_310k (F := F) = ((3 : F) * m90_ten + 1) * m90_ten := by
    unfold m90_desert_T_warm_310k m90_desert_T_cool_290k m90_desert_swing_20k
    rw [← add_mul ((3 : F) * m90_ten - 1) 2 m90_ten]
    apply congrArg (fun z => z * m90_ten)
    rw [sub_eq_add_neg ((3 : F) * m90_ten) 1, show (2 : F) = 1 + 1 from rfl,
        add_assoc ((3 : F) * m90_ten) (-1) (1 + 1), ← add_assoc (-1 : F) 1 1, neg_add_cancel, zero_add]
  have h_carnot_eff :
      (m90_desert_T_warm_310k (F := F) - m90_desert_T_cool_290k) / m90_desert_T_warm_310k =
      (2 : F) / ((3 : F) * m90_ten + 1) := by
    rw [h_swing_eq, h_Twarm_fact]; unfold m90_desert_swing_20k
    apply eq_of_mul_right_cancel (mul_ne_zero h31_ne h10_ne)
    rw [div_mul_cancel _ (mul_ne_zero h31_ne h10_ne),
        ← mul_assoc ((2 : F) / ((3 : F) * m90_ten + 1)) _ m90_ten, div_mul_cancel _ h31_ne]
  have h_carnot_lt :
      (3 : F) / (4 + 4) <
      ((3 : F) * ((2 : F) * (((4 + 1 : F) * (4 + 1)) / 4))) *
        ((2 : F) / ((3 : F) * m90_ten + 1)) := by
    have h_qin_carnot :
        ((3 : F) * ((2 : F) * (((4 + 1 : F) * (4 + 1)) / 4))) *
          ((2 : F) / ((3 : F) * m90_ten + 1)) =
        ((3 : F) * ((4 + 1) * (4 + 1))) / ((3 : F) * m90_ten + 1) := by
      have h_2_div4_2 :
          ((2 : F) * (((4 + 1 : F) * (4 + 1)) / 4)) * 2 = (4 + 1 : F) * (4 + 1) := by
        rw [mul_comm (2 : F) _, mul_assoc _ (2 : F) 2, h22, div_mul_cancel _ four_ne_zero]
      rw [div_eq_mul_inv (2 : F) ((3 : F) * m90_ten + 1),
          ← mul_assoc ((3 : F) * _) (2 : F) _, mul_assoc (3 : F) _ 2, h_2_div4_2, ← div_eq_mul_inv]
    rw [h_qin_carnot]
    apply m90_cross_mul_lt_div h8_pos h31_pos
    rw [mul_assoc (3 : F) ((4 + 1) * (4 + 1)) (4 + 4)]
    apply mul_lt_mul_of_pos_left _ three_pos
    have h2_lt_5 : (2 : F) < 4 + 1 := by
      have h1 := OrderedField.add_lt_add_left three_pos (2 : F)
      rw [add_zero, show (2 : F) + 3 = 4 + 1 from (add_assoc (2 : F) 2 1).symm] at h1; exact h1
    have h10_lt_25 : m90_ten (F := F) < (4 + 1) * (4 + 1) := by
      rw [h10_2x5]; exact mul_lt_mul_of_pos_right h2_lt_5 h5_pos
    have h1_lt_25 : (1 : F) < (4 + 1) * (4 + 1) := by
      have h1_lt_10 : (1 : F) < m90_ten := by
        unfold m90_ten
        have h0 := OrderedField.add_lt_add_left (add_pos h8_pos h1_pos) (1 : F)
        rw [add_zero, add_comm (1 : F) ((4 + 4) + 1), add_assoc (4 + 4 : F) 1 1] at h0; exact h0
      exact OrderedField.lt_trans h1_lt_10 h10_lt_25
    have h31_lt_100 : (3 : F) * m90_ten + 1 < (4 : F) * ((4 + 1) * (4 + 1)) := by
      have h30_75 : (3 : F) * m90_ten + 1 < (3 : F) * ((4 + 1) * (4 + 1)) + 1 := by
        rw [add_comm ((3 : F) * m90_ten) 1, add_comm ((3 : F) * ((4 + 1) * (4 + 1))) 1]
        exact OrderedField.add_lt_add_left (mul_lt_mul_of_pos_left h10_lt_25 three_pos) 1
      have h4_31 : (4 : F) = 3 + 1 := (add_assoc ((1 : F) + 1) 1 1).symm
      have h4_25 : (4 : F) * ((4 + 1) * (4 + 1)) =
          (3 : F) * ((4 + 1) * (4 + 1)) + ((4 + 1) * (4 + 1)) := by
        calc (4 : F) * ((4 + 1) * (4 + 1))
          _ = ((3 : F) + 1) * ((4 + 1) * (4 + 1)) :=
              congrArg (fun z => z * ((4 + 1) * (4 + 1))) h4_31
          _ = (3 : F) * ((4 + 1) * (4 + 1)) + ((4 + 1) * (4 + 1)) := by rw [add_mul, one_mul]
      have h76_100 : (3 : F) * ((4 + 1) * (4 + 1)) + 1 < (4 : F) * ((4 + 1) * (4 + 1)) := by
        rw [h4_25]; exact OrderedField.add_lt_add_left h1_lt_25 ((3 : F) * ((4 + 1) * (4 + 1)))
      exact OrderedField.lt_trans h30_75 h76_100
    have h100_lt_200 : (4 : F) * ((4 + 1) * (4 + 1)) < ((4 + 1) * (4 + 1)) * (4 + 4) := by
      rw [mul_comm ((4 + 1 : F) * (4 + 1)) (4 + 4)]
      apply mul_lt_mul_of_pos_right _ (OrderedField.mul_pos h5_pos h5_pos)
      have h0 := OrderedField.add_lt_add_left four_pos (4 : F); rw [add_zero] at h0; exact h0
    exact OrderedField.lt_trans h31_lt_100 h100_lt_200
  have hdT_lt_full :
      m90_thermal_lag_factor (1 : F) 3
        (m90_total_six_face_conductance (m90_desert_six_face_shell (F := F))) *
      (m90_desert_T_warm_310k - m90_desert_T_cool_290k) <
      m90_thermal_lag_factor (m90_pcm_effective_capacity (1 : F) 4 1) 3
        (m90_total_six_face_conductance (m90_desert_six_face_shell (F := F))) *
      (m90_desert_T_warm_310k - m90_desert_T_cool_290k) := by
    rw [hdT_sens_eq, hdT_pcm_eq]; exact hdT_lt
  refine ⟨⟨sub_self _, sub_self _, h_swing_eq⟩, ⟨hK_eq, hCp_eq, hdT_sens_eq, hdT_pcm_eq, hdT_lt_full⟩,
          ⟨hP_day_eq, hP_night_eq, ?_, ?_⟩, ⟨h_carnot_eff, ?_⟩⟩
  · rw [hP_day_eq, hP_night_eq]; exact hW_eq
  · rw [hP_day_eq, hP_night_eq, hW_eq]; exact h_auto
  · rw [hP_day_eq, hP_night_eq, hW_eq, hdT_pcm_eq, hK_eq, h_carnot_eff]; exact h_carnot_lt

end ThermalBreathingPhaseChangeDiurnalAmbientTemperatureSwingGeneratorModule
