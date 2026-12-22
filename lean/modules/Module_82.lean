/-! ## Module 82: Spacetime-Modulated Travelling-Wave Metamaterials — Synthetic Relativistic Fresnel Drag, DC-to-AC Cherenkov Shock Radiation Without Moving Charges, & Relativistic Moving-Mirror Doppler Pulse Compression (`Init`-Only, Zero `Classical.choice`) -/

section SpacetimeSuperluminalPhaseMetamaterialAndCherenkovWakeCircuitModule

variable {F : Type u} [OrderedField F]

/-! ### Part I: Constructive Ordered-Field Algebra & Relativistic Rational Kinematics -/

/-- Exact field constant `9 = 4 + 4 + 1` in any `OrderedField F` (zero unprefixed `OfNat` instances). -/
def m82_nine (F : Type u) [OrderedField F] : F :=
  (4 : F) + 4 + 1

/-- Natural-number exponentiation `x^K` over `OrderedField F` for `K`-mirror Doppler cascades. -/
def m82_pow {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | k + 1 => x * m82_pow x k

private theorem m82_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem m82_two_mul_two : (2 : F) * 2 = 4 := by
  rw [m82_two_mul 2]
  rfl

private theorem m82_three_ne_zero : (3 : F) ≠ 0 :=
  ne_of_gt three_pos

theorem m82_nine_pos : (0 : F) < m82_nine F :=
  add_pos (add_pos four_pos four_pos) OrderedField.zero_lt_one

theorem m82_three_mul_three : (3 : F) * 3 = m82_nine F := by
  unfold m82_nine
  calc (3 : F) * 3
    _ = (2 + 1) * (2 + 1) := rfl
    _ = (2 + 1) * 2 + (2 + 1) * 1 := mul_add (2 + 1) 2 1
    _ = (2 * 2 + 1 * 2) + (2 + 1) := by rw [add_mul 2 1 2, mul_one (2 + 1)]
    _ = (4 + 2) + (2 + 1) := by rw [m82_two_mul_two, one_mul]
    _ = ((4 + 2) + 2) + 1 := (add_assoc (4 + 2) 2 1).symm
    _ = (4 + (2 + 2)) + 1 := by rw [add_assoc 4 2 2]
    _ = 4 + 4 + 1 := rfl

private theorem m82_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m82_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m82_eq_zero_or_eq_zero_of_mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases OrderedField.lt_trichotomy a 0 with
  | inl hlt =>
    have hna : a ≠ 0 := fun ha => OrderedField.lt_irrefl 0 (ha ▸ hlt)
    apply Or.inr
    apply m82_eq_of_mul_left_cancel hna
    rw [h, mul_zero]
  | inr hrest =>
    cases hrest with
    | inl ha0 => exact Or.inl ha0
    | inr hgt =>
      have hna : a ≠ 0 := ne_of_gt hgt
      apply Or.inr
      apply m82_eq_of_mul_left_cancel hna
      rw [h, mul_zero]

private theorem m82_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m82_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m82_sq_eq_zero_iff (x : F) : sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases m82_eq_zero_or_eq_zero_of_mul_eq_zero h with
    | inl hx => exact hx
    | inr hx => exact hx
  · intro hx
    unfold sq
    rw [hx, mul_zero]

private theorem m82_diff_of_squares (a b : F) : sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  calc a * a - b * b
    _ = (a * a - b * a) + (b * a - b * b) :=
        (sub_add_sub_cancel (a * a) (b * a) (b * b)).symm
    _ = (a * a - b * a) + (a * b - b * b) := by rw [mul_comm b a]
    _ = (a - b) * a + (a - b) * b := by rw [← sub_mul a b a, ← sub_mul a b b]
    _ = (a - b) * (a + b) := (mul_add (a - b) a b).symm

private theorem m82_sq_add_sub_sq_sub (a b : F) :
    sq (a + b) - sq (a - b) = 4 * (a * b) := by
  rw [m82_diff_of_squares (a + b) (a - b)]
  have h1 : (a + b) - (a - b) = 2 * b := by
    calc (a + b) - (a - b)
      _ = (a + b) + (b - a) := by rw [sub_eq_add_neg (a + b) (a - b), neg_sub]
      _ = (a + (-a)) + (b + b) := by
          rw [sub_eq_add_neg b a, add_comm b (-a), add_add_add_comm]
      _ = 2 * b := by rw [add_neg_cancel, zero_add, m82_two_mul]
  have h2 : (a + b) + (a - b) = 2 * a := by
    calc (a + b) + (a - b)
      _ = (a + a) + (b + (-b)) := by rw [sub_eq_add_neg a b, add_add_add_comm]
      _ = 2 * a := by rw [add_neg_cancel, add_zero, m82_two_mul]
  rw [h1, h2, mul_mul_mul_comm 2 b 2 a, m82_two_mul_two, mul_comm b a]

private theorem m82_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    sq a < sq b := by
  apply lt_of_sub_pos
  rw [m82_diff_of_squares]
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  exact OrderedField.mul_pos (sub_pos_of_lt hab) (add_pos hb ha)

theorem m82_div_eq_iff {a b c : F} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h
    rw [← h, div_mul_cancel a hb]
  · intro h
    rw [h, mul_div_cancel_right c hb]

private theorem m82_div_eq_div_iff {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 : ((a / b) * b) * d = ((c / d) * b) * d := by rw [h]
    rw [div_mul_cancel a hb, mul_assoc (c / d) b d, mul_comm b d,
        ← mul_assoc (c / d) d b, div_mul_cancel c hd] at h1
    exact h1
  · intro h
    apply eq_of_mul_right_cancel hb
    apply eq_of_mul_right_cancel hd
    rw [div_mul_cancel a hb, h,
        mul_assoc (c / d) b d, mul_comm b d,
        ← mul_assoc (c / d) d b, div_mul_cancel c hd]

private theorem m82_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have hsb : sq b ≠ 0 := mul_ne_zero hb hb
  apply Eq.symm
  apply (m82_div_eq_iff hsb).mpr
  symm
  calc sq (a / b) * sq b
    _ = ((a / b) * b) * ((a / b) * b) := mul_mul_mul_comm (a / b) (a / b) b b
    _ = sq a := by rw [div_mul_cancel a hb]; rfl

private theorem m82_div_add_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply Eq.symm
  apply (m82_div_eq_iff hbd).mpr
  symm
  calc (a / b + c / d) * (b * d)
    _ = (a / b) * (b * d) + (c / d) * (b * d) := add_mul _ _ (b * d)
    _ = ((a / b) * b) * d + ((c / d) * d) * b := by
        rw [← mul_assoc (a / b) b d, mul_comm b d, ← mul_assoc (c / d) d b]
    _ = a * d + c * b := by rw [div_mul_cancel a hb, div_mul_cancel c hd]

private theorem m82_div_sub_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply Eq.symm
  apply (m82_div_eq_iff hbd).mpr
  symm
  calc (a / b - c / d) * (b * d)
    _ = (a / b) * (b * d) - (c / d) * (b * d) := sub_mul _ _ (b * d)
    _ = ((a / b) * b) * d - ((c / d) * d) * b := by
        rw [← mul_assoc (a / b) b d, mul_comm b d, ← mul_assoc (c / d) d b]
    _ = a * d - c * b := by rw [div_mul_cancel a hb, div_mul_cancel c hd]

private theorem m82_div_mul_div_comm (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply Eq.symm
  apply (m82_div_eq_iff hbd).mpr
  symm
  calc ((a / b) * (c / d)) * (b * d)
    _ = ((a / b) * b) * ((c / d) * d) := mul_mul_mul_comm (a / b) (c / d) b d
    _ = a * c := by rw [div_mul_cancel a hb, div_mul_cancel c hd]

private theorem m82_div_div_eq_mul_div (a b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hcd : c / d ≠ 0 := by
    intro hz
    have hc0 : c = 0 := by
      have h1 := (m82_div_eq_iff hd).mp hz
      rw [zero_mul] at h1
      exact h1
    exact hc hc0
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  apply (m82_div_eq_iff hcd).mpr
  rw [m82_div_mul_div_comm (a * d) (b * c) c d hbc hd]
  symm
  apply (m82_div_eq_div_iff (mul_ne_zero hbc hd) hb).mpr
  rw [mul_assoc (a * d) c b, mul_assoc a d (c * b),
      mul_comm c b, mul_comm d (b * c)]

private theorem m82_div_lt_iff_of_pos {a b c : F} (hb : (0 : F) < b) :
    a / b < c ↔ a < c * b := by
  have hbn : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a hbn] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [← div_eq_mul_inv a b, mul_assoc c b (inv b), mul_inv_cancel hbn, mul_one] at h1
    exact h1

private theorem m82_lt_div_iff_of_pos {a b c : F} (hb : (0 : F) < b) :
    c < a / b ↔ c * b < a := by
  have hbn : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a hbn] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [← div_eq_mul_inv a b, mul_assoc c b (inv b), mul_inv_cancel hbn, mul_one] at h1
    exact h1

private theorem m82_div_lt_one_of_pos_of_lt {a b : F} (hb : (0 : F) < b) (hab : a < b) :
    a / b < 1 := by
  apply (m82_div_lt_iff_of_pos hb).mpr
  rw [one_mul]
  exact hab

theorem m82_one_lt_div_of_pos_of_lt {a b : F} (hb : (0 : F) < b) (hba : b < a) :
    (1 : F) < a / b := by
  apply (m82_lt_div_iff_of_pos hb).mpr
  rw [one_mul]
  exact hba

/-! ### Part II: Stationary Waveguide Symmetry & Synthetic Relativistic Fresnel Drag -/

/-- Stationary unmodulated vs. spacetime-dragged ring waveguide parameters. -/
structure m82_SpacetimeDragWaveguide (F : Type u) where
  c_0 : F
  alpha_drag : F
  L_ring : F

/-- Unmodulated 1D lossless `LC` wave dispersion residual `w^2 - c_0^2 k^2`. -/
def m82_stationary_dispersion_residual (c_0 w k : F) : F :=
  sq w - sq c_0 * sq k

/-- Spacetime-modulated synthetic-Fresnel-drag dispersion residual `(w - alpha_drag * k)^2 - c_0^2 k^2`. -/
def m82_fresnel_drag_dispersion_residual (c_0 alpha_drag w k : F) : F :=
  sq (w - alpha_drag * k) - sq c_0 * sq k

/-- Co-propagating synthetic-Fresnel-dragged wave velocity `v_+ = c_0 + alpha_drag`. -/
def m82_fresnel_coprop_speed (c_0 alpha_drag : F) : F :=
  c_0 + alpha_drag

/-- Counter-propagating synthetic-Fresnel-dragged speed magnitude `v_- = c_0 - alpha_drag`. -/
def m82_fresnel_counterprop_speed (c_0 alpha_drag : F) : F :=
  c_0 - alpha_drag

/-- Non-rotating synthetic Sagnac round-trip time splitting `L_ring / v_- - L_ring / v_+`. -/
def m82_sagnac_time_splitting (L_ring c_0 alpha_drag : F) : F :=
  L_ring / m82_fresnel_counterprop_speed c_0 alpha_drag -
    L_ring / m82_fresnel_coprop_speed c_0 alpha_drag

theorem m82_stationary_dispersion_factorization (c_0 w k : F) :
    m82_stationary_dispersion_residual c_0 w k = (w - c_0 * k) * (w + c_0 * k) := by
  unfold m82_stationary_dispersion_residual
  rw [← m82_sq_mul c_0 k]
  exact m82_diff_of_squares w (c_0 * k)

/-- **Flagship Theorem 82.1 (`invented_m82_stationary_homogeneous_line_symmetric_wave_speeds_and_no_dc_radiation_nogo`)**:
    In any stationary unmodulated `LC` wave dispersion `sq w - sq c_0 * sq k = 0` (`c_0 > 0`):
    1. Forward phase velocity `+c_0` (`w = c_0 * k`) and backward phase velocity `-c_0` (`w = (-c_0) * k`)
       satisfy the dispersion identically and have **identical squared magnitudes**
       (`sq c_0 = sq (-c_0)` and `sq c_0 - sq (-c_0) = 0`, zero Fresnel drag), with every solution
       satisfying `w = c_0 * k ∨ w = (-c_0) * k`, AND
    2. Any stationary DC source (`w = 0`) forces `k = 0` (`sq (0 : F) - sq c_0 * sq k = 0 ↔ k = 0`),
       **forbidding finite-wavelength (`k ≠ 0`) travelling-wave radiation from a static DC bias**! -/
theorem invented_m82_stationary_homogeneous_line_symmetric_wave_speeds_and_no_dc_radiation_nogo
    {c_0 : F} (hc : (0 : F) < c_0) (w k : F) :
    (m82_stationary_dispersion_residual c_0 (c_0 * k) k = 0 ∧
     m82_stationary_dispersion_residual c_0 ((-c_0) * k) k = 0 ∧
     sq c_0 = sq (-c_0) ∧
     sq c_0 - sq (-c_0) = 0 ∧
     (m82_stationary_dispersion_residual c_0 w k = 0 → w = c_0 * k ∨ w = (-c_0) * k)) ∧
    ((sq (0 : F) - sq c_0 * sq k = 0 ↔ k = 0) ∧
     (k ≠ 0 → m82_stationary_dispersion_residual c_0 0 k ≠ 0)) := by
  have hc_ne : c_0 ≠ 0 := ne_of_gt hc
  have hsc_ne : sq c_0 ≠ 0 := mul_ne_zero hc_ne hc_ne
  have h_fwd : m82_stationary_dispersion_residual c_0 (c_0 * k) k = 0 := by
    rw [m82_stationary_dispersion_factorization, sub_self, zero_mul]
  have h_bwd : m82_stationary_dispersion_residual c_0 ((-c_0) * k) k = 0 := by
    rw [m82_stationary_dispersion_factorization, neg_mul, neg_add_cancel, mul_zero]
  have h_sq_symm : sq c_0 = sq (-c_0) := (m82_sq_neg c_0).symm
  have h_zero_drag : sq c_0 - sq (-c_0) = 0 := by
    rw [← h_sq_symm, sub_self]
  have h_modes :
      m82_stationary_dispersion_residual c_0 w k = 0 → w = c_0 * k ∨ w = (-c_0) * k := by
    intro hres
    rw [m82_stationary_dispersion_factorization] at hres
    cases m82_eq_zero_or_eq_zero_of_mul_eq_zero hres with
    | inl h1 => exact Or.inl (sub_eq_zero_iff.mp h1)
    | inr h2 =>
      apply Or.inr
      have h3 : c_0 * k + w = 0 := by rw [add_comm]; exact h2
      rw [eq_neg_of_add_eq_zero h3, ← neg_mul]
  have h_dc_iff : sq (0 : F) - sq c_0 * sq k = 0 ↔ k = 0 := by
    have hsq0 : sq (0 : F) = 0 := (m82_sq_eq_zero_iff 0).mpr rfl
    constructor
    · intro hdc
      rw [hsq0, sub_eq_add_neg, zero_add] at hdc
      have hprod : sq c_0 * sq k = 0 := eq_zero_of_neg_eq_zero hdc
      cases m82_eq_zero_or_eq_zero_of_mul_eq_zero hprod with
      | inl hc0 => exact False.elim (hsc_ne hc0)
      | inr hk0 => exact (m82_sq_eq_zero_iff k).mp hk0
    · intro hk0
      rw [hsq0, hk0, (m82_sq_eq_zero_iff 0).mpr rfl, mul_zero, sub_self]
  have h_no_rad : k ≠ 0 → m82_stationary_dispersion_residual c_0 0 k ≠ 0 := by
    intro hkne hres0
    unfold m82_stationary_dispersion_residual at hres0
    exact hkne (h_dc_iff.mp hres0)
  exact ⟨⟨h_fwd, h_bwd, h_sq_symm, h_zero_drag, h_modes⟩, ⟨h_dc_iff, h_no_rad⟩⟩

theorem m82_fresnel_drag_dispersion_solutions (c_0 alpha_drag k : F) :
    m82_fresnel_drag_dispersion_residual c_0 alpha_drag
      (m82_fresnel_coprop_speed c_0 alpha_drag * k) k = 0 ∧
    m82_fresnel_drag_dispersion_residual c_0 alpha_drag
      ((-(m82_fresnel_counterprop_speed c_0 alpha_drag)) * k) k = 0 := by
  unfold m82_fresnel_drag_dispersion_residual m82_fresnel_coprop_speed m82_fresnel_counterprop_speed
  constructor
  · have h1 : (c_0 + alpha_drag) * k - alpha_drag * k = c_0 * k := by
      rw [add_mul, add_sub_cancel]
    rw [h1, m82_sq_mul, sub_self]
  · have h2 : -(c_0 - alpha_drag) * k - alpha_drag * k = -(c_0 * k) := by
      rw [neg_sub, sub_mul, sub_eq_add_neg (alpha_drag * k - c_0 * k) (alpha_drag * k),
          sub_eq_add_neg (alpha_drag * k) (c_0 * k),
          add_comm (alpha_drag * k) (-(c_0 * k)),
          add_assoc (-(c_0 * k)) (alpha_drag * k) (-(alpha_drag * k)),
          add_neg_cancel, add_zero]
    rw [h2, m82_sq_neg, m82_sq_mul, sub_self]

theorem m82_sagnac_roundtrip_mean_time
    {L_ring c_0 alpha_drag : F}
    (ha_lt : alpha_drag < c_0) (ha_gt : -c_0 < alpha_drag) :
    L_ring / m82_fresnel_counterprop_speed c_0 alpha_drag +
      L_ring / m82_fresnel_coprop_speed c_0 alpha_drag =
      ((2 * L_ring) * c_0) / (sq c_0 - sq alpha_drag) := by
  unfold m82_fresnel_counterprop_speed m82_fresnel_coprop_speed
  have h_minus_pos : (0 : F) < c_0 - alpha_drag := sub_pos_of_lt ha_lt
  have h_plus_pos : (0 : F) < c_0 + alpha_drag := by
    have h1 := OrderedField.add_lt_add_left ha_gt c_0
    rw [add_neg_cancel] at h1
    exact h1
  have hm_ne : c_0 - alpha_drag ≠ 0 := ne_of_gt h_minus_pos
  have hp_ne : c_0 + alpha_drag ≠ 0 := ne_of_gt h_plus_pos
  rw [m82_div_add_div hm_ne hp_ne, ← m82_diff_of_squares c_0 alpha_drag]
  have h_num : L_ring * (c_0 + alpha_drag) + L_ring * (c_0 - alpha_drag) = (2 * L_ring) * c_0 := by
    calc L_ring * (c_0 + alpha_drag) + L_ring * (c_0 - alpha_drag)
      _ = L_ring * ((c_0 + alpha_drag) + (c_0 - alpha_drag)) := (mul_add L_ring _ _).symm
      _ = L_ring * ((c_0 + c_0) + (alpha_drag + (-alpha_drag))) := by
          rw [sub_eq_add_neg c_0 alpha_drag, add_add_add_comm]
      _ = L_ring * (2 * c_0) := by rw [add_neg_cancel, add_zero, ← m82_two_mul c_0]
      _ = (2 * L_ring) * c_0 := by
          rw [← mul_assoc L_ring 2 c_0, mul_comm L_ring 2]
  rw [h_num]

/-- **Flagship Theorem 82.2 (`invented_m82_synthetic_fresnel_drag_without_moving_matter`)**:
    Sweeping a magneto-electric / spacetime coupling modulation `alpha_drag` (`0 < alpha_drag < c_0`)
    along a completely stationary silicon/PCB transmission line induces the tilted dispersion
    `(w - alpha_drag * k)^2 = sq c_0 * sq k`:
    1. Co-propagating speed `v_plus = c_0 + alpha_drag` and counter-propagating speed
       `v_minus = c_0 - alpha_drag` both satisfy the tilted dispersion yet have **strictly unequal
       squared magnitudes**:
       `sq v_plus - sq v_minus = (4 * c_0) * alpha_drag ≠ 0` (`sq v_minus < sq v_plus`) — realizing
       **Fizeau–Fresnel relativistic medium drag without moving a single atom of matter**, AND
    2. A closed stationary Sagnac ring of perimeter `L_ring > 0` acquires exact non-reciprocal
       round-trip time splitting
       `Δt_Sagnac = L_ring / v_minus - L_ring / v_plus = ((2 * L_ring) * alpha_drag) / (sq c_0 - sq alpha_drag) > 0`
       **without rotating the chip**! -/
theorem invented_m82_synthetic_fresnel_drag_without_moving_matter
    {c_0 alpha_drag L_ring : F}
    (hc : (0 : F) < c_0) (ha_pos : (0 : F) < alpha_drag)
    (ha_sub : alpha_drag < c_0) (hL : (0 : F) < L_ring)
    (k : F) :
    let v_plus := m82_fresnel_coprop_speed c_0 alpha_drag
    let v_minus := m82_fresnel_counterprop_speed c_0 alpha_drag
    (m82_fresnel_drag_dispersion_residual c_0 alpha_drag (v_plus * k) k = 0 ∧
     m82_fresnel_drag_dispersion_residual c_0 alpha_drag ((-v_minus) * k) k = 0 ∧
     sq v_plus - sq v_minus = (4 * c_0) * alpha_drag ∧
     (4 * c_0) * alpha_drag ≠ 0 ∧
     sq v_minus < sq v_plus) ∧
    (m82_sagnac_time_splitting L_ring c_0 alpha_drag =
       ((2 * L_ring) * alpha_drag) / (sq c_0 - sq alpha_drag) ∧
     (0 : F) < m82_sagnac_time_splitting L_ring c_0 alpha_drag) := by
  dsimp only
  have h_sols := m82_fresnel_drag_dispersion_solutions c_0 alpha_drag k
  have h_diff_sq :
      sq (m82_fresnel_coprop_speed c_0 alpha_drag) -
        sq (m82_fresnel_counterprop_speed c_0 alpha_drag) =
        (4 * c_0) * alpha_drag := by
    unfold m82_fresnel_coprop_speed m82_fresnel_counterprop_speed
    rw [m82_sq_add_sub_sq_sub c_0 alpha_drag, mul_assoc 4 c_0 alpha_drag]
  have h_drag_pos : (0 : F) < (4 * c_0) * alpha_drag :=
    OrderedField.mul_pos (OrderedField.mul_pos four_pos hc) ha_pos
  have h_drag_ne : (4 * c_0) * alpha_drag ≠ 0 := ne_of_gt h_drag_pos
  have h_sq_lt :
      sq (m82_fresnel_counterprop_speed c_0 alpha_drag) <
        sq (m82_fresnel_coprop_speed c_0 alpha_drag) := by
    apply lt_of_sub_pos
    rw [h_diff_sq]
    exact h_drag_pos
  have h_vm_pos : (0 : F) < c_0 - alpha_drag := sub_pos_of_lt ha_sub
  have h_vp_pos : (0 : F) < c_0 + alpha_drag := add_pos hc ha_pos
  have h_vm_ne : c_0 - alpha_drag ≠ 0 := ne_of_gt h_vm_pos
  have h_vp_ne : c_0 + alpha_drag ≠ 0 := ne_of_gt h_vp_pos
  have h_sagnac_eq :
      m82_sagnac_time_splitting L_ring c_0 alpha_drag =
        ((2 * L_ring) * alpha_drag) / (sq c_0 - sq alpha_drag) := by
    unfold m82_sagnac_time_splitting m82_fresnel_counterprop_speed m82_fresnel_coprop_speed
    rw [m82_div_sub_div h_vm_ne h_vp_ne, ← m82_diff_of_squares c_0 alpha_drag]
    have h_num : L_ring * (c_0 + alpha_drag) - L_ring * (c_0 - alpha_drag) =
        (2 * L_ring) * alpha_drag := by
      calc L_ring * (c_0 + alpha_drag) - L_ring * (c_0 - alpha_drag)
        _ = L_ring * ((c_0 + alpha_drag) - (c_0 - alpha_drag)) := (mul_sub L_ring _ _).symm
        _ = L_ring * ((c_0 + (-c_0)) + (alpha_drag + alpha_drag)) := by
            rw [sub_eq_add_neg (c_0 + alpha_drag) (c_0 - alpha_drag),
                neg_sub c_0 alpha_drag, sub_eq_add_neg alpha_drag c_0,
                add_comm alpha_drag (-c_0), add_add_add_comm]
        _ = L_ring * (2 * alpha_drag) := by rw [add_neg_cancel, zero_add, ← m82_two_mul alpha_drag]
        _ = (2 * L_ring) * alpha_drag := by rw [← mul_assoc L_ring 2 alpha_drag, mul_comm L_ring 2]
    rw [h_num]
  have h_sagnac_pos : (0 : F) < m82_sagnac_time_splitting L_ring c_0 alpha_drag := by
    rw [h_sagnac_eq]
    have h_num_pos : (0 : F) < (2 * L_ring) * alpha_drag :=
      OrderedField.mul_pos (OrderedField.mul_pos two_pos hL) ha_pos
    have h_den_pos : (0 : F) < sq c_0 - sq alpha_drag :=
      sub_pos_of_lt (m82_sq_lt_sq_of_pos ha_pos ha_sub)
    exact div_pos h_num_pos h_den_pos
  exact ⟨⟨h_sols.1, h_sols.2, h_diff_sq, h_drag_ne, h_sq_lt⟩, ⟨h_sagnac_eq, h_sagnac_pos⟩⟩

/-! ### Part III: Superluminal Phase-Modulated Varactor Sweeps & DC-to-AC Cherenkov Shock Cones -/

/-- Kinematic phase-matched AC angular frequency `w = v_mod * k_x` generated by a DC tap swept at `v_mod`. -/
def m82_cherenkov_phase_match_freq (v_mod k_x : F) : F :=
  v_mod * k_x

/-- Transverse radiating wavevector squared `k_y^2 = ((v_mod^2 - c_0^2) / c_0^2) * k_x^2`. -/
def m82_cherenkov_transverse_ky_sq (c_0 v_mod k_x : F) : F :=
  ((sq v_mod - sq c_0) / sq c_0) * sq k_x

/-- Squared cosine of the circuit Cherenkov / Mach shock radiation angle `cos^2 theta_C = c_0^2 / v_mod^2`. -/
def m82_cherenkov_cos_sq (c_0 v_mod : F) : F :=
  sq c_0 / sq v_mod

/-- Squared sine of the circuit Cherenkov / Mach shock radiation angle `sin^2 theta_C = 1 - c_0^2 / v_mod^2`. -/
def m82_cherenkov_sin_sq (c_0 v_mod : F) : F :=
  1 - m82_cherenkov_cos_sq c_0 v_mod

theorem m82_cherenkov_2d_dispersion_balance
    {c_0 : F} (hc : (0 : F) < c_0) (v_mod k_x : F) :
    sq (m82_cherenkov_phase_match_freq v_mod k_x) =
      sq c_0 * (sq k_x + m82_cherenkov_transverse_ky_sq c_0 v_mod k_x) := by
  unfold m82_cherenkov_phase_match_freq m82_cherenkov_transverse_ky_sq
  have hc_ne : c_0 ≠ 0 := ne_of_gt hc
  have hsc_ne : sq c_0 ≠ 0 := mul_ne_zero hc_ne hc_ne
  rw [m82_sq_mul, mul_add, ← mul_assoc (sq c_0) ((sq v_mod - sq c_0) / sq c_0) (sq k_x),
      mul_div_cancel_left _ hsc_ne, ← add_mul (sq c_0) (sq v_mod - sq c_0) (sq k_x),
      add_comm (sq c_0) (sq v_mod - sq c_0), sub_add_cancel]

theorem m82_cherenkov_cos_sq_plus_sin_sq (c_0 v_mod : F) :
    m82_cherenkov_cos_sq c_0 v_mod + m82_cherenkov_sin_sq c_0 v_mod = 1 := by
  unfold m82_cherenkov_sin_sq
  rw [add_comm, sub_add_cancel]

theorem m82_cherenkov_sin_sq_closed_form {c_0 v_mod : F} (hv : v_mod ≠ 0) :
    m82_cherenkov_sin_sq c_0 v_mod = (sq v_mod - sq c_0) / sq v_mod := by
  unfold m82_cherenkov_sin_sq m82_cherenkov_cos_sq
  have hsv : sq v_mod ≠ 0 := mul_ne_zero hv hv
  apply Eq.symm
  apply (m82_div_eq_iff hsv).mpr
  rw [sub_mul, one_mul, div_mul_cancel (sq c_0) hsv]

/-- **Flagship Theorem 82.3 (`invented_m82_superluminal_modulation_cherenkov_mach_cone_from_static_dc_bias`)**:
    Sweep a localized varactor/coupling tap `x_tap = v_mod * t` biased solely by a **0-Hz static DC
    voltage** across a stationary 2D circuit wave mesh (`c_0 > 0`):
    1. **Subluminal Evanescent No-Go (`0 < v_mod < c_0`)**: Kinematic phase matching `w = v_mod * k_x`
       with 2D dispersion `sq w = sq c_0 * (sq k_x + sq k_y)` admits **NO real radiating mode** —
       every real pair `(k_x, k_y)` satisfying both equations is forced to `k_x = 0 ∧ k_y = 0 ∧ w = 0`!
    2. **Superluminal Cherenkov Shock Cone (`c_0 < v_mod`)**: Because `sq c_0 < sq v_mod`, for EVERY
       `k_x ≠ 0` the transverse wavevector squared `sq_ky = ((sq v_mod - sq c_0) / sq c_0) * sq k_x`
       is **strictly positive (`0 < sq_ky`)**, generates non-zero AC frequency `w = v_mod * k_x ≠ 0`
       satisfying 2D dispersion `sq w = sq c_0 * (sq k_x + sq_ky)`, and opens the exact **Cherenkov
       shock cone angle**
       `sq k_x / (sq k_x + sq_ky) = sq c_0 / sq v_mod < 1` with
       `sin^2 theta_C = 1 - sq c_0 / sq v_mod > 0` — **converting static DC directly into coherent AC
       travelling waves without a single moving electron**! -/
theorem invented_m82_superluminal_modulation_cherenkov_mach_cone_from_static_dc_bias
    {c_0 : F} (hc : (0 : F) < c_0) :
    (∀ {v_mod w k_x k_y : F},
      (0 : F) < v_mod → v_mod < c_0 →
      w = v_mod * k_x →
      sq w = sq c_0 * (sq k_x + sq k_y) →
      k_x = 0 ∧ k_y = 0 ∧ w = 0) ∧
    (∀ {v_mod k_x : F},
      c_0 < v_mod → k_x ≠ 0 →
      let w := m82_cherenkov_phase_match_freq v_mod k_x
      let sq_ky := m82_cherenkov_transverse_ky_sq c_0 v_mod k_x
      sq c_0 < sq v_mod ∧
      w ≠ 0 ∧
      (0 : F) < sq_ky ∧
      sq w = sq c_0 * (sq k_x + sq_ky) ∧
      sq k_x / (sq k_x + sq_ky) = m82_cherenkov_cos_sq c_0 v_mod ∧
      (0 : F) < m82_cherenkov_cos_sq c_0 v_mod ∧
      m82_cherenkov_cos_sq c_0 v_mod < 1 ∧
      (0 : F) < m82_cherenkov_sin_sq c_0 v_mod) := by
  have hc_ne : c_0 ≠ 0 := ne_of_gt hc
  have hsc_pos : (0 : F) < sq c_0 := sq_pos_of_ne_zero hc_ne
  have hsc_ne : sq c_0 ≠ 0 := ne_of_gt hsc_pos
  constructor
  · intro v_mod w k_x k_y hv_pos hv_sub hw hdisp
    have hv_sq_lt : sq v_mod < sq c_0 := m82_sq_lt_sq_of_pos hv_pos hv_sub
    have h_diff_pos : (0 : F) < sq c_0 - sq v_mod := sub_pos_of_lt hv_sq_lt
    have h_sum_zero : (sq c_0 - sq v_mod) * sq k_x + sq c_0 * sq k_y = 0 := by
      rw [sub_mul]
      calc (sq c_0 * sq k_x - sq v_mod * sq k_x) + sq c_0 * sq k_y
        _ = (sq c_0 * sq k_x + sq c_0 * sq k_y) - sq (v_mod * k_x) := by
            rw [m82_sq_mul, sub_eq_add_neg (sq c_0 * sq k_x) _,
                add_assoc (sq c_0 * sq k_x) _ (sq c_0 * sq k_y),
                add_comm (-(sq v_mod * sq k_x)) (sq c_0 * sq k_y),
                ← add_assoc, ← sub_eq_add_neg]
        _ = sq c_0 * (sq k_x + sq k_y) - sq (v_mod * k_x) := by rw [← mul_add]
        _ = sq w - sq w := by rw [← hdisp, ← hw]
        _ = 0 := sub_self (sq w)
    have hkx_zero : k_x = 0 := by
      cases OrderedField.lt_trichotomy k_x 0 with
      | inl hlt =>
        have hkx_ne : k_x ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
        have h_lhs_pos : (0 : F) < (sq c_0 - sq v_mod) * sq k_x + sq c_0 * sq k_y :=
          add_pos_of_pos_of_nonneg
            (OrderedField.mul_pos h_diff_pos (sq_pos_of_ne_zero hkx_ne))
            (mul_nonneg (le_of_lt hsc_pos) (sq_nonneg k_y))
        rw [h_sum_zero] at h_lhs_pos
        exact False.elim (OrderedField.lt_irrefl 0 h_lhs_pos)
      | inr hrest =>
        cases hrest with
        | inl h0 => exact h0
        | inr hgt =>
          have hkx_ne : k_x ≠ 0 := ne_of_gt hgt
          have h_lhs_pos : (0 : F) < (sq c_0 - sq v_mod) * sq k_x + sq c_0 * sq k_y :=
            add_pos_of_pos_of_nonneg
              (OrderedField.mul_pos h_diff_pos (sq_pos_of_ne_zero hkx_ne))
              (mul_nonneg (le_of_lt hsc_pos) (sq_nonneg k_y))
          rw [h_sum_zero] at h_lhs_pos
          exact False.elim (OrderedField.lt_irrefl 0 h_lhs_pos)
    have hw_zero : w = 0 := by rw [hw, hkx_zero, mul_zero]
    have hky_zero : k_y = 0 := by
      rw [hw_zero, hkx_zero, (m82_sq_eq_zero_iff 0).mpr rfl, zero_add] at hdisp
      cases m82_eq_zero_or_eq_zero_of_mul_eq_zero hdisp.symm with
      | inl hsc0 => exact False.elim (hsc_ne hsc0)
      | inr hky2 => exact (m82_sq_eq_zero_iff k_y).mp hky2
    exact ⟨hkx_zero, hky_zero, hw_zero⟩
  · intro v_mod k_x hv_sup hkx_ne
    dsimp only
    have hv_pos : (0 : F) < v_mod := OrderedField.lt_trans hc hv_sup
    have hv_ne : v_mod ≠ 0 := ne_of_gt hv_pos
    have hsv_pos : (0 : F) < sq v_mod := sq_pos_of_ne_zero hv_ne
    have hsv_ne : sq v_mod ≠ 0 := ne_of_gt hsv_pos
    have h_sq_lt : sq c_0 < sq v_mod := m82_sq_lt_sq_of_pos hc hv_sup
    have hw_ne : m82_cherenkov_phase_match_freq v_mod k_x ≠ 0 :=
      mul_ne_zero hv_ne hkx_ne
    have hskx_pos : (0 : F) < sq k_x := sq_pos_of_ne_zero hkx_ne
    have h_ky_pos : (0 : F) < m82_cherenkov_transverse_ky_sq c_0 v_mod k_x := by
      unfold m82_cherenkov_transverse_ky_sq
      exact OrderedField.mul_pos (div_pos (sub_pos_of_lt h_sq_lt) hsc_pos) hskx_pos
    have h_bal := m82_cherenkov_2d_dispersion_balance hc v_mod k_x
    have h_ktot_pos : (0 : F) < sq k_x + m82_cherenkov_transverse_ky_sq c_0 v_mod k_x :=
      add_pos hskx_pos h_ky_pos
    have h_ktot_ne : sq k_x + m82_cherenkov_transverse_ky_sq c_0 v_mod k_x ≠ 0 :=
      ne_of_gt h_ktot_pos
    have h_angle :
        sq k_x / (sq k_x + m82_cherenkov_transverse_ky_sq c_0 v_mod k_x) =
          m82_cherenkov_cos_sq c_0 v_mod := by
      unfold m82_cherenkov_cos_sq
      apply (m82_div_eq_div_iff h_ktot_ne hsv_ne).mpr
      have h_ktot_eq :
          sq c_0 * (sq k_x + m82_cherenkov_transverse_ky_sq c_0 v_mod k_x) =
            sq v_mod * sq k_x := by
        rw [← h_bal]
        unfold m82_cherenkov_phase_match_freq
        exact m82_sq_mul v_mod k_x
      rw [mul_comm (sq k_x) (sq v_mod), ← h_ktot_eq]
    have h_cos_pos : (0 : F) < m82_cherenkov_cos_sq c_0 v_mod :=
      div_pos hsc_pos hsv_pos
    have h_cos_lt : m82_cherenkov_cos_sq c_0 v_mod < 1 :=
      m82_div_lt_one_of_pos_of_lt hsv_pos h_sq_lt
    have h_sin_pos : (0 : F) < m82_cherenkov_sin_sq c_0 v_mod := by
      unfold m82_cherenkov_sin_sq
      exact sub_pos_of_lt h_cos_lt
    exact ⟨h_sq_lt, hw_ne, h_ky_pos, h_bal, h_angle, h_cos_pos, h_cos_lt, h_sin_pos⟩

/-! ### Part IV: Relativistic Moving-Impedance Mirror, Double-Doppler Upconversion, Quadratic Power Compression, Receding Cooling & `K`-Mirror Cascades -/

/-- Relativistic Double-Doppler factor `D = (c_0 + v_mod) / (c_0 - v_mod)`. -/
def m82_doppler_factor (c_0 v_mod : F) : F :=
  (c_0 + v_mod) / (c_0 - v_mod)

/-- Reflected wave angular frequency `w_refl = D * w_inc` off a spacetime-modulated boundary. -/
def m82_moving_mirror_refl_freq (c_0 v_mod w_inc : F) : F :=
  m82_doppler_factor c_0 v_mod * w_inc

/-- Compressed reflected pulse duration `T_refl = ((c_0 - v_mod) / (c_0 + v_mod)) * T_inc`. -/
def m82_moving_mirror_refl_duration (c_0 v_mod T_inc : F) : F :=
  ((c_0 - v_mod) / (c_0 + v_mod)) * T_inc

/-- External parametric varactor pump work `W_mod_pump = ((2 * v_mod) / (c_0 - v_mod)) * E_inc`. -/
def m82_moving_mirror_pump_work (c_0 v_mod E_inc : F) : F :=
  ((2 * v_mod) / (c_0 - v_mod)) * E_inc

theorem m82_doppler_factor_gt_one_of_approaching {c_0 v_mod : F}
    (hv_pos : (0 : F) < v_mod) (hv_sub : v_mod < c_0) :
    (1 : F) < m82_doppler_factor c_0 v_mod := by
  unfold m82_doppler_factor
  apply m82_one_lt_div_of_pos_of_lt (sub_pos_of_lt hv_sub)
  apply lt_of_sub_pos
  have h_sub : (c_0 + v_mod) - (c_0 - v_mod) = 2 * v_mod := by
    calc (c_0 + v_mod) - (c_0 - v_mod)
      _ = (c_0 + (-c_0)) + (v_mod + v_mod) := by
          rw [sub_eq_add_neg (c_0 + v_mod) (c_0 - v_mod),
              neg_sub c_0 v_mod, sub_eq_add_neg v_mod c_0,
              add_comm v_mod (-c_0), add_add_add_comm]
      _ = 2 * v_mod := by rw [add_neg_cancel, zero_add, m82_two_mul]
  rw [h_sub]
  exact OrderedField.mul_pos two_pos hv_pos

theorem m82_doppler_factor_lt_one_of_receding {c_0 v_mod : F}
    (hv_gt : -c_0 < v_mod) (hv_neg : v_mod < 0) :
    (0 : F) < m82_doppler_factor c_0 v_mod ∧ m82_doppler_factor c_0 v_mod < 1 := by
  have h_sum_pos : (0 : F) < c_0 + v_mod := by
    have h1 := OrderedField.add_lt_add_left hv_gt c_0
    rw [add_neg_cancel] at h1
    exact h1
  have h_nv_pos : (0 : F) < -v_mod := neg_pos_of_neg hv_neg
  have hc_pos : (0 : F) < c_0 := by
    have h2 : (0 : F) < (c_0 + v_mod) + (-v_mod) := add_pos h_sum_pos h_nv_pos
    rw [add_assoc, add_neg_cancel, add_zero] at h2
    exact h2
  have h_diff_pos : (0 : F) < c_0 - v_mod := by
    rw [sub_eq_add_neg]
    exact add_pos hc_pos h_nv_pos
  unfold m82_doppler_factor
  refine ⟨div_pos h_sum_pos h_diff_pos, ?_⟩
  apply m82_div_lt_one_of_pos_of_lt h_diff_pos
  apply lt_of_sub_pos
  have h_sub : (c_0 - v_mod) - (c_0 + v_mod) = 2 * (-v_mod) := by
    calc (c_0 - v_mod) - (c_0 + v_mod)
      _ = (c_0 + (-c_0)) + ((-v_mod) + (-v_mod)) := by
          rw [sub_eq_add_neg (c_0 - v_mod) (c_0 + v_mod),
              sub_eq_add_neg c_0 v_mod, neg_add c_0 v_mod, add_add_add_comm]
      _ = 2 * (-v_mod) := by rw [add_neg_cancel, zero_add, m82_two_mul]
  rw [h_sub]
  exact OrderedField.mul_pos two_pos h_nv_pos

theorem m82_doppler_factor_inv {c_0 v_mod : F}
    (h_sum : c_0 + v_mod ≠ 0) (h_diff : c_0 - v_mod ≠ 0) :
    m82_doppler_factor c_0 v_mod * ((c_0 - v_mod) / (c_0 + v_mod)) = 1 := by
  unfold m82_doppler_factor
  rw [m82_div_mul_div_comm _ _ _ _ h_diff h_sum]
  apply (m82_div_eq_iff (mul_ne_zero h_diff h_sum)).mpr
  rw [one_mul, mul_comm (c_0 + v_mod) (c_0 - v_mod)]

theorem m82_doppler_velocity_threshold_in_subluminal_band {c_0 M : F}
    (hc : (0 : F) < c_0) (hM : (1 : F) < M) :
    (0 : F) < c_0 * ((M - 1) / (M + 1)) ∧ c_0 * ((M - 1) / (M + 1)) < c_0 := by
  have hM_pos : (0 : F) < M := OrderedField.lt_trans OrderedField.zero_lt_one hM
  have h_num_pos : (0 : F) < M - 1 := sub_pos_of_lt hM
  have h_den_pos : (0 : F) < M + 1 := add_pos hM_pos OrderedField.zero_lt_one
  have h_rat_pos : (0 : F) < (M - 1) / (M + 1) := div_pos h_num_pos h_den_pos
  have h_rat_lt1 : (M - 1) / (M + 1) < 1 := by
    apply m82_div_lt_one_of_pos_of_lt h_den_pos
    apply lt_of_sub_pos
    have h2 : (M + 1) - (M - 1) = 2 := by
      calc (M + 1) - (M - 1)
        _ = (M + (-M)) + (1 + 1) := by
            rw [sub_eq_add_neg (M + 1) (M - 1), neg_sub M 1,
                sub_eq_add_neg 1 M, add_comm (1 : F) (-M), add_add_add_comm]
        _ = 2 := by rw [add_neg_cancel, zero_add]; rfl
    rw [h2]
    exact two_pos
  refine ⟨OrderedField.mul_pos hc h_rat_pos, ?_⟩
  have h1 := mul_lt_mul_of_pos_left h_rat_lt1 hc
  rw [mul_one] at h1
  exact h1

/-- **Flagship Theorem 82.4 (`invented_m82_relativistic_moving_impedance_mirror_doppler_frequency_multiplication`)**:
    Reflect an incident wave `(w_inc > 0, k_inc = w_inc / c_0)` off an approaching spacetime-modulated
    impedance boundary moving at `0 < v_mod < c_0` (`c_0 > 0`) under co-moving phase continuity
    `w_inc + v_mod * k_inc = w_refl - v_mod * k_refl` with `k_refl = w_refl / c_0`:
    1. Exact **Double-Doppler Up-Conversion**:
       `w_refl = ((c_0 + v_mod) / (c_0 - v_mod)) * w_inc` and `w_inc < w_refl`,
    2. For **ANY arbitrarily large frequency-multiplication factor `M > 1`**,
       `M < w_refl / w_inc` holds **if and only if** `c_0 * ((M - 1) / (M + 1)) < v_mod`
       (and this threshold always lies strictly inside the causal subluminal interval `(0, c_0)`)! -/
theorem invented_m82_relativistic_moving_impedance_mirror_doppler_frequency_multiplication
    {c_0 v_mod w_inc w_refl : F}
    (hc : (0 : F) < c_0) (hv_pos : (0 : F) < v_mod) (hv_sub : v_mod < c_0)
    (hw_inc : (0 : F) < w_inc)
    (h_phase_cont : w_inc + v_mod * (w_inc / c_0) = w_refl - v_mod * (w_refl / c_0)) :
    (w_refl = ((c_0 + v_mod) / (c_0 - v_mod)) * w_inc ∧
     w_inc < w_refl) ∧
    (∀ {M : F}, (1 : F) < M →
      ((0 : F) < c_0 * ((M - 1) / (M + 1)) ∧ c_0 * ((M - 1) / (M + 1)) < c_0) ∧
      (M < w_refl / w_inc ↔ c_0 * ((M - 1) / (M + 1)) < v_mod)) := by
  have hc_ne : c_0 ≠ 0 := ne_of_gt hc
  have h_diff_pos : (0 : F) < c_0 - v_mod := sub_pos_of_lt hv_sub
  have h_diff_ne : c_0 - v_mod ≠ 0 := ne_of_gt h_diff_pos
  have hw_ne : w_inc ≠ 0 := ne_of_gt hw_inc
  have h_lin : (c_0 + v_mod) * w_inc = (c_0 - v_mod) * w_refl := by
    have h1 : (w_inc + v_mod * (w_inc / c_0)) * c_0 = (w_refl - v_mod * (w_refl / c_0)) * c_0 := by
      rw [h_phase_cont]
    have h_lhs : (w_inc + v_mod * (w_inc / c_0)) * c_0 = (c_0 + v_mod) * w_inc := by
      calc (w_inc + v_mod * (w_inc / c_0)) * c_0
        _ = w_inc * c_0 + (v_mod * (w_inc / c_0)) * c_0 := add_mul _ _ c_0
        _ = c_0 * w_inc + v_mod * w_inc := by
            rw [mul_comm w_inc c_0, mul_assoc v_mod (w_inc / c_0) c_0, div_mul_cancel w_inc hc_ne]
        _ = (c_0 + v_mod) * w_inc := (add_mul c_0 v_mod w_inc).symm
    have h_rhs : (w_refl - v_mod * (w_refl / c_0)) * c_0 = (c_0 - v_mod) * w_refl := by
      calc (w_refl - v_mod * (w_refl / c_0)) * c_0
        _ = w_refl * c_0 - (v_mod * (w_refl / c_0)) * c_0 := sub_mul _ _ c_0
        _ = c_0 * w_refl - v_mod * w_refl := by
            rw [mul_comm w_refl c_0, mul_assoc v_mod (w_refl / c_0) c_0, div_mul_cancel w_refl hc_ne]
        _ = (c_0 - v_mod) * w_refl := (sub_mul c_0 v_mod w_refl).symm
    rw [h_lhs, h_rhs] at h1
    exact h1
  have h_wrefl_eq : w_refl = ((c_0 + v_mod) / (c_0 - v_mod)) * w_inc := by
    apply m82_eq_of_mul_left_cancel h_diff_ne
    rw [← h_lin, ← mul_assoc (c_0 - v_mod) _ w_inc, mul_div_cancel_left (c_0 + v_mod) h_diff_ne]
  have h_D_gt1 : (1 : F) < (c_0 + v_mod) / (c_0 - v_mod) :=
    m82_doppler_factor_gt_one_of_approaching hv_pos hv_sub
  have h_up : w_inc < w_refl := by
    rw [h_wrefl_eq]
    have h1 := mul_lt_mul_of_pos_right h_D_gt1 hw_inc
    rw [one_mul] at h1
    exact h1
  refine ⟨⟨h_wrefl_eq, h_up⟩, ?_⟩
  intro M hM
  have h_band := m82_doppler_velocity_threshold_in_subluminal_band hc hM
  refine ⟨h_band, ?_⟩
  have h_ratio : w_refl / w_inc = (c_0 + v_mod) / (c_0 - v_mod) := by
    rw [h_wrefl_eq, mul_div_cancel_right _ hw_ne]
  rw [h_ratio]
  have hM_pos : (0 : F) < M := OrderedField.lt_trans OrderedField.zero_lt_one hM
  have hMp1_pos : (0 : F) < M + 1 := add_pos hM_pos OrderedField.zero_lt_one
  have hMp1_ne : M + 1 ≠ 0 := ne_of_gt hMp1_pos
  have h_alg :
      (c_0 + v_mod) - M * (c_0 - v_mod) =
        (M + 1) * v_mod - c_0 * (M - 1) := by
    calc (c_0 + v_mod) - M * (c_0 - v_mod)
      _ = (c_0 + v_mod) - (M * c_0 - M * v_mod) := by rw [mul_sub]
      _ = (v_mod + M * v_mod) + (c_0 - M * c_0) := by
          rw [sub_eq_add_neg (c_0 + v_mod) (M * c_0 - M * v_mod),
              neg_sub (M * c_0) (M * v_mod), sub_eq_add_neg (M * v_mod) (M * c_0),
              add_comm c_0 v_mod, add_add_add_comm, ← sub_eq_add_neg c_0 (M * c_0)]
      _ = (M + 1) * v_mod - c_0 * (M - 1) := by
          have hv1 : v_mod + M * v_mod = (M + 1) * v_mod := by
            rw [add_mul, one_mul, add_comm]
          have hc1 : c_0 - M * c_0 = -(c_0 * (M - 1)) := by
            rw [mul_sub, mul_one, mul_comm M c_0, neg_sub]
          rw [hv1, hc1, ← sub_eq_add_neg]
  have h_thr_rewrite :
      c_0 * ((M - 1) / (M + 1)) = (c_0 * (M - 1)) / (M + 1) := by
    apply Eq.symm
    apply (m82_div_eq_iff hMp1_ne).mpr
    rw [mul_assoc c_0 ((M - 1) / (M + 1)) (M + 1), div_mul_cancel (M - 1) hMp1_ne]
  rw [h_thr_rewrite]
  constructor
  · intro h_gtM
    have h1 : M * (c_0 - v_mod) < c_0 + v_mod := (m82_lt_div_iff_of_pos h_diff_pos).mp h_gtM
    have h2 : (0 : F) < (c_0 + v_mod) - M * (c_0 - v_mod) := sub_pos_of_lt h1
    rw [h_alg] at h2
    have h3 : c_0 * (M - 1) < (M + 1) * v_mod := lt_of_sub_pos h2
    apply (m82_div_lt_iff_of_pos hMp1_pos).mpr
    rw [mul_comm v_mod (M + 1)]
    exact h3
  · intro h_vgt
    have h1 : c_0 * (M - 1) < v_mod * (M + 1) := (m82_div_lt_iff_of_pos hMp1_pos).mp h_vgt
    rw [mul_comm v_mod (M + 1)] at h1
    have h2 : (0 : F) < (M + 1) * v_mod - c_0 * (M - 1) := sub_pos_of_lt h1
    rw [← h_alg] at h2
    exact (m82_lt_div_iff_of_pos h_diff_pos).mpr (lt_of_sub_pos h2)

/-- **Flagship Theorem 82.5 (`invented_m82_moving_mirror_wave_action_conservation_and_quadratic_power_compression`)**:
    Under relativistic wave-action (adiabatic photon-number) invariance `E_refl / w_refl = E_inc / w_inc`
    (`E_inc > 0, w_inc > 0, T_inc > 0`), Double-Doppler frequency `w_refl = ((c_0 + v_mod) / (c_0 - v_mod)) * w_inc`
    (`0 < v_mod < c_0`), and pulse duration compression `T_refl = ((c_0 - v_mod) / (c_0 + v_mod)) * T_inc`:
    1. Pulse duration strictly compresses (`0 < T_refl < T_inc`), reflected pulse energy strictly exceeds
       incident energy (`E_refl = ((c_0 + v_mod) / (c_0 - v_mod)) * E_inc > E_inc`), and exact parametric
       modulation pump work `W_mod_pump = E_refl - E_inc = ((2 * v_mod) / (c_0 - v_mod)) * E_inc > 0`
       satisfies the **First Law of Thermodynamics** (`E_inc + W_mod_pump = E_refl`), AND
    2. **Peak Instantaneous Pulse Power `P_refl = E_refl / T_refl` scales QUADRATICALLY**:
       `E_refl / T_refl = sq ((c_0 + v_mod) / (c_0 - v_mod)) * (E_inc / T_inc)` with
       `E_inc / T_inc < E_refl / T_refl`! -/
theorem invented_m82_moving_mirror_wave_action_conservation_and_quadratic_power_compression
    {c_0 v_mod w_inc w_refl E_inc E_refl T_inc T_refl : F}
    (hv_pos : (0 : F) < v_mod) (hv_sub : v_mod < c_0)
    (hw_inc : (0 : F) < w_inc) (hE_inc : (0 : F) < E_inc) (hT_inc : (0 : F) < T_inc)
    (hw_refl : w_refl = ((c_0 + v_mod) / (c_0 - v_mod)) * w_inc)
    (h_action : E_refl / w_refl = E_inc / w_inc)
    (hT_refl : T_refl = ((c_0 - v_mod) / (c_0 + v_mod)) * T_inc) :
    ((0 : F) < T_refl ∧ T_refl < T_inc ∧
     E_refl = ((c_0 + v_mod) / (c_0 - v_mod)) * E_inc ∧
     E_inc < E_refl ∧
     E_refl - E_inc = m82_moving_mirror_pump_work c_0 v_mod E_inc ∧
     (0 : F) < m82_moving_mirror_pump_work c_0 v_mod E_inc ∧
     E_inc + m82_moving_mirror_pump_work c_0 v_mod E_inc = E_refl) ∧
    (E_refl / T_refl = sq ((c_0 + v_mod) / (c_0 - v_mod)) * (E_inc / T_inc) ∧
     E_inc / T_inc < E_refl / T_refl) := by
  have hc_pos : (0 : F) < c_0 := OrderedField.lt_trans hv_pos hv_sub
  have h_sum_pos : (0 : F) < c_0 + v_mod := add_pos hc_pos hv_pos
  have h_diff_pos : (0 : F) < c_0 - v_mod := sub_pos_of_lt hv_sub
  have h_sum_ne : c_0 + v_mod ≠ 0 := ne_of_gt h_sum_pos
  have h_diff_ne : c_0 - v_mod ≠ 0 := ne_of_gt h_diff_pos
  have hw_inc_ne : w_inc ≠ 0 := ne_of_gt hw_inc
  have hT_inc_ne : T_inc ≠ 0 := ne_of_gt hT_inc
  have hD_pos : (0 : F) < (c_0 + v_mod) / (c_0 - v_mod) := div_pos h_sum_pos h_diff_pos
  have hD_gt1 : (1 : F) < (c_0 + v_mod) / (c_0 - v_mod) :=
    m82_doppler_factor_gt_one_of_approaching hv_pos hv_sub
  have hw_refl_pos : (0 : F) < w_refl := by
    rw [hw_refl]
    exact OrderedField.mul_pos hD_pos hw_inc
  have hw_refl_ne : w_refl ≠ 0 := ne_of_gt hw_refl_pos
  have hT_pos : (0 : F) < T_refl := by
    rw [hT_refl]
    exact OrderedField.mul_pos (div_pos h_diff_pos h_sum_pos) hT_inc
  have h_invD_lt1 : (c_0 - v_mod) / (c_0 + v_mod) < 1 := by
    apply m82_div_lt_one_of_pos_of_lt h_sum_pos
    apply lt_of_sub_pos
    have h_sub : (c_0 + v_mod) - (c_0 - v_mod) = 2 * v_mod := by
      calc (c_0 + v_mod) - (c_0 - v_mod)
        _ = (c_0 + (-c_0)) + (v_mod + v_mod) := by
            rw [sub_eq_add_neg (c_0 + v_mod) (c_0 - v_mod),
                neg_sub c_0 v_mod, sub_eq_add_neg v_mod c_0,
                add_comm v_mod (-c_0), add_add_add_comm]
        _ = 2 * v_mod := by rw [add_neg_cancel, zero_add, m82_two_mul]
    rw [h_sub]
    exact OrderedField.mul_pos two_pos hv_pos
  have hT_lt : T_refl < T_inc := by
    rw [hT_refl]
    have h1 := mul_lt_mul_of_pos_right h_invD_lt1 hT_inc
    rw [one_mul] at h1
    exact h1
  have hE_eq : E_refl = ((c_0 + v_mod) / (c_0 - v_mod)) * E_inc := by
    have h_cross : E_refl * w_inc = E_inc * w_refl :=
      (m82_div_eq_div_iff hw_refl_ne hw_inc_ne).mp h_action
    apply eq_of_mul_right_cancel hw_inc_ne
    rw [h_cross, hw_refl, ← mul_assoc E_inc _ w_inc, mul_comm E_inc _]
  have hE_gt : E_inc < E_refl := by
    rw [hE_eq]
    have h1 := mul_lt_mul_of_pos_right hD_gt1 hE_inc
    rw [one_mul] at h1
    exact h1
  have h_pump_eq : E_refl - E_inc = m82_moving_mirror_pump_work c_0 v_mod E_inc := by
    unfold m82_moving_mirror_pump_work
    rw [hE_eq]
    have h_dsub : (c_0 + v_mod) / (c_0 - v_mod) - 1 = (2 * v_mod) / (c_0 - v_mod) := by
      apply Eq.symm
      apply (m82_div_eq_iff h_diff_ne).mpr
      rw [sub_mul, div_mul_cancel _ h_diff_ne, one_mul]
      symm
      calc (c_0 + v_mod) - (c_0 - v_mod)
        _ = (c_0 + (-c_0)) + (v_mod + v_mod) := by
            rw [sub_eq_add_neg (c_0 + v_mod) (c_0 - v_mod),
                neg_sub c_0 v_mod, sub_eq_add_neg v_mod c_0,
                add_comm v_mod (-c_0), add_add_add_comm]
        _ = 2 * v_mod := by rw [add_neg_cancel, zero_add, m82_two_mul]
    calc ((c_0 + v_mod) / (c_0 - v_mod)) * E_inc - E_inc
      _ = ((c_0 + v_mod) / (c_0 - v_mod) - 1) * E_inc := by rw [sub_mul, one_mul]
      _ = ((2 * v_mod) / (c_0 - v_mod)) * E_inc := by rw [h_dsub]
  have h_pump_pos : (0 : F) < m82_moving_mirror_pump_work c_0 v_mod E_inc := by
    rw [← h_pump_eq]
    exact sub_pos_of_lt hE_gt
  have h_first_law : E_inc + m82_moving_mirror_pump_work c_0 v_mod E_inc = E_refl := by
    rw [← h_pump_eq, add_comm, sub_add_cancel]
  have h_power_eq :
      E_refl / T_refl = sq ((c_0 + v_mod) / (c_0 - v_mod)) * (E_inc / T_inc) := by
    rw [hE_eq, hT_refl]
    have h_num_div : ((c_0 + v_mod) / (c_0 - v_mod)) * E_inc =
        ((c_0 + v_mod) * E_inc) / (c_0 - v_mod) := by
      rw [div_eq_mul_inv (c_0 + v_mod) (c_0 - v_mod),
          div_eq_mul_inv ((c_0 + v_mod) * E_inc) (c_0 - v_mod),
          mul_assoc (c_0 + v_mod) _ E_inc,
          mul_comm (inv (c_0 - v_mod)) E_inc,
          ← mul_assoc (c_0 + v_mod) E_inc _]
    have h_den_div : ((c_0 - v_mod) / (c_0 + v_mod)) * T_inc =
        ((c_0 - v_mod) * T_inc) / (c_0 + v_mod) := by
      rw [div_eq_mul_inv (c_0 - v_mod) (c_0 + v_mod),
          div_eq_mul_inv ((c_0 - v_mod) * T_inc) (c_0 + v_mod),
          mul_assoc (c_0 - v_mod) _ T_inc,
          mul_comm (inv (c_0 + v_mod)) T_inc,
          ← mul_assoc (c_0 - v_mod) T_inc _]
    rw [h_num_div, h_den_div,
        m82_div_div_eq_mul_div ((c_0 + v_mod) * E_inc) (c_0 - v_mod)
          ((c_0 - v_mod) * T_inc) (c_0 + v_mod)
          h_diff_ne (mul_ne_zero h_diff_ne hT_inc_ne) h_sum_ne,
        m82_sq_div _ _ h_diff_ne,
        m82_div_mul_div_comm (sq (c_0 + v_mod)) (sq (c_0 - v_mod)) E_inc T_inc
          (mul_ne_zero h_diff_ne h_diff_ne) hT_inc_ne]
    have h_n : ((c_0 + v_mod) * E_inc) * (c_0 + v_mod) = sq (c_0 + v_mod) * E_inc := by
      unfold sq
      rw [mul_assoc (c_0 + v_mod) E_inc (c_0 + v_mod),
          mul_comm E_inc (c_0 + v_mod),
          ← mul_assoc (c_0 + v_mod) (c_0 + v_mod) E_inc]
    have h_d : (c_0 - v_mod) * ((c_0 - v_mod) * T_inc) = sq (c_0 - v_mod) * T_inc := by
      unfold sq
      exact (mul_assoc (c_0 - v_mod) (c_0 - v_mod) T_inc).symm
    rw [h_n, h_d]
  have h_power_gt : E_inc / T_inc < E_refl / T_refl := by
    rw [h_power_eq]
    have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h_sqD_gt1 : (1 : F) < sq ((c_0 + v_mod) / (c_0 - v_mod)) := by
      have h1 := m82_sq_lt_sq_of_pos h01 hD_gt1
      have hsq1 : sq (1 : F) = 1 := mul_one 1
      rw [hsq1] at h1
      exact h1
    have hP_pos : (0 : F) < E_inc / T_inc := div_pos hE_inc hT_inc
    have h2 := mul_lt_mul_of_pos_right h_sqD_gt1 hP_pos
    rw [one_mul] at h2
    exact h2
  exact ⟨⟨hT_pos, hT_lt, hE_eq, hE_gt, h_pump_eq, h_pump_pos, h_first_law⟩,
         ⟨h_power_eq, h_power_gt⟩⟩

/-- **Flagship Theorem 82.9 (`invented_m82_receding_mirror_doppler_redshift_cooling`)**:
    Reflecting an incident wave (`w_inc > 0, E_inc > 0, T_inc > 0`) off a **receding spacetime
    boundary** (`-c_0 < v_mod < 0`):
    1. Redshifts (down-converts) wave frequency (`0 < w_refl < w_inc`),
    2. Extracts wave energy back into the varactor modulation rail (`0 < E_refl < E_inc`) with
       strictly positive harvested energy
       `E_inc - E_refl = (((-2) * v_mod) / (c_0 - v_mod)) * E_inc > 0`, AND
    3. Stretches pulse duration (`T_inc < T_refl`) and **cools peak pulse power quadratically**:
       `E_refl / T_refl = sq ((c_0 + v_mod) / (c_0 - v_mod)) * (E_inc / T_inc) < E_inc / T_inc`! -/
theorem invented_m82_receding_mirror_doppler_redshift_cooling
    {c_0 v_mod w_inc E_inc T_inc : F}
    (hv_gt : -c_0 < v_mod) (hv_neg : v_mod < 0)
    (hw_inc : (0 : F) < w_inc) (hE_inc : (0 : F) < E_inc) (hT_inc : (0 : F) < T_inc) :
    let D := m82_doppler_factor c_0 v_mod
    let w_refl := D * w_inc
    let E_refl := D * E_inc
    let T_refl := m82_moving_mirror_refl_duration c_0 v_mod T_inc
    (0 : F) < w_refl ∧ w_refl < w_inc ∧
    (0 : F) < E_refl ∧ E_refl < E_inc ∧
    E_inc - E_refl = (((-2) * v_mod) / (c_0 - v_mod)) * E_inc ∧
    (0 : F) < E_inc - E_refl ∧
    T_inc < T_refl ∧
    E_refl / T_refl = sq D * (E_inc / T_inc) ∧
    (0 : F) < E_refl / T_refl ∧
    E_refl / T_refl < E_inc / T_inc := by
  dsimp only
  have hD_bounds := m82_doppler_factor_lt_one_of_receding hv_gt hv_neg
  have hD_pos := hD_bounds.1
  have hD_lt1 := hD_bounds.2
  have h_sum_pos : (0 : F) < c_0 + v_mod := by
    have h1 := OrderedField.add_lt_add_left hv_gt c_0
    rw [add_neg_cancel] at h1
    exact h1
  have h_nv_pos : (0 : F) < -v_mod := neg_pos_of_neg hv_neg
  have hc_pos : (0 : F) < c_0 := by
    have h2 : (0 : F) < (c_0 + v_mod) + (-v_mod) := add_pos h_sum_pos h_nv_pos
    rw [add_assoc, add_neg_cancel, add_zero] at h2
    exact h2
  have h_diff_pos : (0 : F) < c_0 - v_mod := by
    rw [sub_eq_add_neg]
    exact add_pos hc_pos h_nv_pos
  have h_sum_ne : c_0 + v_mod ≠ 0 := ne_of_gt h_sum_pos
  have h_diff_ne : c_0 - v_mod ≠ 0 := ne_of_gt h_diff_pos
  have hT_inc_ne : T_inc ≠ 0 := ne_of_gt hT_inc
  have hw_pos : (0 : F) < m82_doppler_factor c_0 v_mod * w_inc :=
    OrderedField.mul_pos hD_pos hw_inc
  have hw_lt : m82_doppler_factor c_0 v_mod * w_inc < w_inc := by
    have h1 := mul_lt_mul_of_pos_right hD_lt1 hw_inc
    rw [one_mul] at h1
    exact h1
  have hE_pos : (0 : F) < m82_doppler_factor c_0 v_mod * E_inc :=
    OrderedField.mul_pos hD_pos hE_inc
  have hE_lt : m82_doppler_factor c_0 v_mod * E_inc < E_inc := by
    have h1 := mul_lt_mul_of_pos_right hD_lt1 hE_inc
    rw [one_mul] at h1
    exact h1
  have h_extract :
      E_inc - m82_doppler_factor c_0 v_mod * E_inc =
        (((-2) * v_mod) / (c_0 - v_mod)) * E_inc := by
    unfold m82_doppler_factor
    have h_1sub : 1 - (c_0 + v_mod) / (c_0 - v_mod) = ((-2) * v_mod) / (c_0 - v_mod) := by
      apply Eq.symm
      apply (m82_div_eq_iff h_diff_ne).mpr
      rw [sub_mul, one_mul, div_mul_cancel _ h_diff_ne]
      symm
      calc (c_0 - v_mod) - (c_0 + v_mod)
        _ = (c_0 + (-c_0)) + ((-v_mod) + (-v_mod)) := by
            rw [sub_eq_add_neg (c_0 - v_mod) (c_0 + v_mod),
                sub_eq_add_neg c_0 v_mod, neg_add c_0 v_mod, add_add_add_comm]
        _ = 2 * (-v_mod) := by rw [add_neg_cancel, zero_add, m82_two_mul]
        _ = (-2) * v_mod := by rw [mul_neg, neg_mul]
    calc E_inc - ((c_0 + v_mod) / (c_0 - v_mod)) * E_inc
      _ = (1 - (c_0 + v_mod) / (c_0 - v_mod)) * E_inc := by rw [sub_mul, one_mul]
      _ = (((-2) * v_mod) / (c_0 - v_mod)) * E_inc := by rw [h_1sub]
  have h_extract_pos : (0 : F) < E_inc - m82_doppler_factor c_0 v_mod * E_inc :=
    sub_pos_of_lt hE_lt
  have hT_gt : T_inc < m82_moving_mirror_refl_duration c_0 v_mod T_inc := by
    unfold m82_moving_mirror_refl_duration
    have h_gt1 : (1 : F) < (c_0 - v_mod) / (c_0 + v_mod) := by
      apply m82_one_lt_div_of_pos_of_lt h_sum_pos
      apply lt_of_sub_pos
      have h_sub : (c_0 - v_mod) - (c_0 + v_mod) = 2 * (-v_mod) := by
        calc (c_0 - v_mod) - (c_0 + v_mod)
          _ = (c_0 + (-c_0)) + ((-v_mod) + (-v_mod)) := by
              rw [sub_eq_add_neg (c_0 - v_mod) (c_0 + v_mod),
                  sub_eq_add_neg c_0 v_mod, neg_add c_0 v_mod, add_add_add_comm]
          _ = 2 * (-v_mod) := by rw [add_neg_cancel, zero_add, m82_two_mul]
      rw [h_sub]
      exact OrderedField.mul_pos two_pos h_nv_pos
    have h1 := mul_lt_mul_of_pos_right h_gt1 hT_inc
    rw [one_mul] at h1
    exact h1
  have h_power_eq :
      (m82_doppler_factor c_0 v_mod * E_inc) /
        m82_moving_mirror_refl_duration c_0 v_mod T_inc =
        sq (m82_doppler_factor c_0 v_mod) * (E_inc / T_inc) := by
    unfold m82_doppler_factor m82_moving_mirror_refl_duration
    have h_num_div : ((c_0 + v_mod) / (c_0 - v_mod)) * E_inc =
        ((c_0 + v_mod) * E_inc) / (c_0 - v_mod) := by
      rw [div_eq_mul_inv (c_0 + v_mod) (c_0 - v_mod),
          div_eq_mul_inv ((c_0 + v_mod) * E_inc) (c_0 - v_mod),
          mul_assoc (c_0 + v_mod) _ E_inc,
          mul_comm (inv (c_0 - v_mod)) E_inc,
          ← mul_assoc (c_0 + v_mod) E_inc _]
    have h_den_div : ((c_0 - v_mod) / (c_0 + v_mod)) * T_inc =
        ((c_0 - v_mod) * T_inc) / (c_0 + v_mod) := by
      rw [div_eq_mul_inv (c_0 - v_mod) (c_0 + v_mod),
          div_eq_mul_inv ((c_0 - v_mod) * T_inc) (c_0 + v_mod),
          mul_assoc (c_0 - v_mod) _ T_inc,
          mul_comm (inv (c_0 + v_mod)) T_inc,
          ← mul_assoc (c_0 - v_mod) T_inc _]
    rw [h_num_div, h_den_div,
        m82_div_div_eq_mul_div ((c_0 + v_mod) * E_inc) (c_0 - v_mod)
          ((c_0 - v_mod) * T_inc) (c_0 + v_mod)
          h_diff_ne (mul_ne_zero h_diff_ne hT_inc_ne) h_sum_ne,
        m82_sq_div _ _ h_diff_ne,
        m82_div_mul_div_comm (sq (c_0 + v_mod)) (sq (c_0 - v_mod)) E_inc T_inc
          (mul_ne_zero h_diff_ne h_diff_ne) hT_inc_ne]
    have h_n : ((c_0 + v_mod) * E_inc) * (c_0 + v_mod) = sq (c_0 + v_mod) * E_inc := by
      unfold sq
      rw [mul_assoc (c_0 + v_mod) E_inc (c_0 + v_mod),
          mul_comm E_inc (c_0 + v_mod),
          ← mul_assoc (c_0 + v_mod) (c_0 + v_mod) E_inc]
    have h_d : (c_0 - v_mod) * ((c_0 - v_mod) * T_inc) = sq (c_0 - v_mod) * T_inc := by
      unfold sq
      exact (mul_assoc (c_0 - v_mod) (c_0 - v_mod) T_inc).symm
    rw [h_n, h_d]
  have hP_inc_pos : (0 : F) < E_inc / T_inc := div_pos hE_inc hT_inc
  have hsqD_pos : (0 : F) < sq (m82_doppler_factor c_0 v_mod) :=
    sq_pos_of_ne_zero (ne_of_gt hD_pos)
  have h_power_pos :
      (0 : F) < (m82_doppler_factor c_0 v_mod * E_inc) /
        m82_moving_mirror_refl_duration c_0 v_mod T_inc := by
    rw [h_power_eq]
    exact OrderedField.mul_pos hsqD_pos hP_inc_pos
  have h_power_lt :
      (m82_doppler_factor c_0 v_mod * E_inc) /
        m82_moving_mirror_refl_duration c_0 v_mod T_inc < E_inc / T_inc := by
    rw [h_power_eq]
    have h_sq_lt1 : sq (m82_doppler_factor c_0 v_mod) < 1 := by
      have h1 := m82_sq_lt_sq_of_pos hD_pos hD_lt1
      have hsq1 : sq (1 : F) = 1 := mul_one 1
      rw [hsq1] at h1
      exact h1
    have h2 := mul_lt_mul_of_pos_right h_sq_lt1 hP_inc_pos
    rw [one_mul] at h2
    exact h2
  exact ⟨hw_pos, hw_lt, hE_pos, hE_lt, h_extract, h_extract_pos, hT_gt,
         h_power_eq, h_power_pos, h_power_lt⟩

theorem m82_pow_pos {x : F} (hx : (0 : F) < x) : ∀ K : Nat, (0 : F) < m82_pow x K
  | 0 => OrderedField.zero_lt_one
  | k + 1 => OrderedField.mul_pos hx (m82_pow_pos hx k)

theorem m82_pow_strict_step {x : F} (hx : (1 : F) < x) (K : Nat) :
    m82_pow x K < m82_pow x (K + 1) := by
  have hx_pos : (0 : F) < x := OrderedField.lt_trans OrderedField.zero_lt_one hx
  have hp_pos : (0 : F) < m82_pow x K := m82_pow_pos hx_pos K
  show m82_pow x K < x * m82_pow x K
  have h1 := mul_lt_mul_of_pos_right hx hp_pos
  rw [one_mul] at h1
  exact h1

theorem m82_pow_two_mul_eq_sq (x : F) : ∀ K : Nat, m82_pow x (2 * K) = sq (m82_pow x K)
  | 0 => by
    show (1 : F) = (1 : F) * 1
    exact (mul_one 1).symm
  | k + 1 => by
    show x * (x * m82_pow x (2 * k)) = (x * m82_pow x k) * (x * m82_pow x k)
    rw [m82_pow_two_mul_eq_sq x k]
    unfold sq
    rw [mul_mul_mul_comm x (m82_pow x k) x (m82_pow x k), mul_assoc x x _]

theorem m82_pow_inv_cancel {x : F} (hx : x ≠ 0) :
    ∀ K : Nat, m82_pow x K * m82_pow (inv x) K = 1
  | 0 => mul_one 1
  | k + 1 => by
    show (x * m82_pow x k) * (inv x * m82_pow (inv x) k) = 1
    rw [mul_mul_mul_comm x (m82_pow x k) (inv x) (m82_pow (inv x) k),
        mul_inv_cancel hx, one_mul, m82_pow_inv_cancel hx k]

/-- **Flagship Theorem 82.10 (`invented_m82_cascaded_m_mirror_exponential_doppler_upconversion`)**:
    Across a synchronous `K`-stage moving-boundary Doppler cascade (`0 < v_mod < c_0`,
    `D = (c_0 + v_mod) / (c_0 - v_mod) > 1`, `w_0 > 0, E_0 > 0, T_0 > 0`) obeying per-stage
    Double-Doppler upconversion `w (k + 1) = D * w k`, `E (k + 1) = D * E k`, and
    `T (k + 1) = inv D * T k`:
    1. Frequency and pulse energy scale exponentially as `w K = D^K * w_0` and `E K = D^K * E_0`
       with strict stage-by-stage growth `w K < w (K + 1)`, AND
    2. **Peak pulse power `P K = E K / T K` scales exponentially at DOUBLE the exponent**:
       `E K / T K = D^(2 * K) * (E_0 / T_0) = sq (D^K) * (E_0 / T_0)` with strict growth
       `E K / T K < E (K + 1) / T (K + 1)`! -/
theorem invented_m82_cascaded_m_mirror_exponential_doppler_upconversion
    {c_0 v_mod w_0 E_0 T_0 : F}
    (hv_pos : (0 : F) < v_mod) (hv_sub : v_mod < c_0)
    (hw0 : (0 : F) < w_0) (hE0 : (0 : F) < E_0) (hT0 : (0 : F) < T_0)
    (w E T : Nat → F)
    (hw_init : w 0 = w_0) (hE_init : E 0 = E_0) (hT_init : T 0 = T_0)
    (hw_step : ∀ k : Nat, w (k + 1) = m82_doppler_factor c_0 v_mod * w k)
    (hE_step : ∀ k : Nat, E (k + 1) = m82_doppler_factor c_0 v_mod * E k)
    (hT_step : ∀ k : Nat, T (k + 1) = inv (m82_doppler_factor c_0 v_mod) * T k) :
    let D := m82_doppler_factor c_0 v_mod
    (1 : F) < D ∧
    ∀ K : Nat,
      w K = m82_pow D K * w_0 ∧
      w K < w (K + 1) ∧
      E K = m82_pow D K * E_0 ∧
      T K = m82_pow (inv D) K * T_0 ∧
      E K / T K = m82_pow D (2 * K) * (E_0 / T_0) ∧
      E K / T K = sq (m82_pow D K) * (E_0 / T_0) ∧
      E K / T K < E (K + 1) / T (K + 1) := by
  dsimp only
  have hD_gt1 : (1 : F) < m82_doppler_factor c_0 v_mod :=
    m82_doppler_factor_gt_one_of_approaching hv_pos hv_sub
  have hD_pos : (0 : F) < m82_doppler_factor c_0 v_mod :=
    OrderedField.lt_trans OrderedField.zero_lt_one hD_gt1
  have hD_ne : m82_doppler_factor c_0 v_mod ≠ 0 := ne_of_gt hD_pos
  have hT0_ne : T_0 ≠ 0 := ne_of_gt hT0
  have hw_closed : ∀ K : Nat, w K = m82_pow (m82_doppler_factor c_0 v_mod) K * w_0 := by
    intro K
    induction K with
    | zero =>
      show w 0 = (1 : F) * w_0
      rw [hw_init, one_mul]
    | succ k ih =>
      rw [hw_step k, ih]
      exact (mul_assoc (m82_doppler_factor c_0 v_mod) _ w_0).symm
  have hE_closed : ∀ K : Nat, E K = m82_pow (m82_doppler_factor c_0 v_mod) K * E_0 := by
    intro K
    induction K with
    | zero =>
      show E 0 = (1 : F) * E_0
      rw [hE_init, one_mul]
    | succ k ih =>
      rw [hE_step k, ih]
      exact (mul_assoc (m82_doppler_factor c_0 v_mod) _ E_0).symm
  have hT_closed : ∀ K : Nat, T K = m82_pow (inv (m82_doppler_factor c_0 v_mod)) K * T_0 := by
    intro K
    induction K with
    | zero =>
      show T 0 = (1 : F) * T_0
      rw [hT_init, one_mul]
    | succ k ih =>
      rw [hT_step k, ih]
      exact (mul_assoc (inv (m82_doppler_factor c_0 v_mod)) _ T_0).symm
  have hP_closed :
      ∀ K : Nat, E K / T K = sq (m82_pow (m82_doppler_factor c_0 v_mod) K) * (E_0 / T_0) := by
    intro K
    rw [hE_closed K, hT_closed K]
    have h_inv_pos : (0 : F) < m82_pow (inv (m82_doppler_factor c_0 v_mod)) K :=
      m82_pow_pos (inv_pos hD_pos) K
    have h_den_ne : m82_pow (inv (m82_doppler_factor c_0 v_mod)) K * T_0 ≠ 0 :=
      mul_ne_zero (ne_of_gt h_inv_pos) hT0_ne
    apply (m82_div_eq_iff h_den_ne).mpr
    unfold sq
    calc m82_pow (m82_doppler_factor c_0 v_mod) K * E_0
      _ = (m82_pow (m82_doppler_factor c_0 v_mod) K *
            (m82_pow (m82_doppler_factor c_0 v_mod) K *
              m82_pow (inv (m82_doppler_factor c_0 v_mod)) K)) *
            ((E_0 / T_0) * T_0) := by
          rw [m82_pow_inv_cancel hD_ne K, mul_one, div_mul_cancel E_0 hT0_ne]
      _ = ((m82_pow (m82_doppler_factor c_0 v_mod) K *
              m82_pow (m82_doppler_factor c_0 v_mod) K) * (E_0 / T_0)) *
            (m82_pow (inv (m82_doppler_factor c_0 v_mod)) K * T_0) := by
          rw [← mul_assoc (m82_pow (m82_doppler_factor c_0 v_mod) K)
                (m82_pow (m82_doppler_factor c_0 v_mod) K)
                (m82_pow (inv (m82_doppler_factor c_0 v_mod)) K),
              mul_mul_mul_comm _ _ (E_0 / T_0) T_0]
  refine ⟨hD_gt1, ?_⟩
  intro K
  have hw_lt : w K < w (K + 1) := by
    rw [hw_closed K, hw_closed (K + 1)]
    exact mul_lt_mul_of_pos_right (m82_pow_strict_step hD_gt1 K) hw0
  have hP_2k :
      E K / T K = m82_pow (m82_doppler_factor c_0 v_mod) (2 * K) * (E_0 / T_0) := by
    rw [m82_pow_two_mul_eq_sq, hP_closed K]
  have hP_lt : E K / T K < E (K + 1) / T (K + 1) := by
    rw [hP_closed K, hP_closed (K + 1)]
    have h_sq_lt :
        sq (m82_pow (m82_doppler_factor c_0 v_mod) K) <
          sq (m82_pow (m82_doppler_factor c_0 v_mod) (K + 1)) :=
      m82_sq_lt_sq_of_pos (m82_pow_pos hD_pos K) (m82_pow_strict_step hD_gt1 K)
    exact mul_lt_mul_of_pos_right h_sq_lt (div_pos hE0 hT0)
  exact ⟨hw_closed K, hw_lt, hE_closed K, hT_closed K, hP_2k, hP_closed K, hP_lt⟩

/-! ### Part V: Einstein Causal Light-Cone Preservation Under Arbitrarily Superluminal Phase Sweeps -/

/-- Discrete spatial wave state `(v_n, i_n)` across cells `n : Nat` of a 1D varactor-modulated chain. -/
structure m82_CausalWaveChainState (F : Type u) where
  v : Nat → F
  i : Nat → F

/-- Single causal time step of a spacetime-modulated varactor telegrapher chain where local capacitance
    `C_curr n → C_next n` is clocked locally at each cell `n` by an arbitrarily fast pre-programmed
    phase schedule (even `v_mod >> c_0` or `v_mod = ∞` uniform temporal switching, zero spatial feedforward!). -/
def m82_varactor_wave_step (dt L_0 : F) (C_curr C_next : Nat → F)
    (st : m82_CausalWaveChainState F) : m82_CausalWaveChainState F where
  v := fun n =>
    match n with
    | 0 => (C_curr 0 / C_next 0) * st.v 0 - (dt / C_next 0) * st.i 0
    | k + 1 =>
        (C_curr (k + 1) / C_next (k + 1)) * st.v (k + 1) -
          (dt / C_next (k + 1)) * (st.i (k + 1) - st.i k)
  i := fun n =>
    st.i n - (dt / L_0) * (st.v (n + 1) - st.v n)

/-- Multi-step trajectory of the spacetime-modulated varactor wave chain under arbitrary schedule `C_sched t n`. -/
def m82_varactor_wave_traj (dt L_0 : F) (C_sched : Nat → Nat → F)
    (init : m82_CausalWaveChainState F) : Nat → m82_CausalWaveChainState F
  | 0 => init
  | t + 1 =>
      m82_varactor_wave_step dt L_0 (C_sched t) (C_sched (t + 1))
        (m82_varactor_wave_traj dt L_0 C_sched init t)

theorem m82_varactor_wave_step_zero_outside_stencil
    (dt L_0 : F) (C_curr C_next : Nat → F) (st : m82_CausalWaveChainState F) (k : Nat)
    (h_prev : st.v k = 0 ∧ st.i k = 0)
    (h_curr : st.v (k + 1) = 0 ∧ st.i (k + 1) = 0)
    (h_next : st.v (k + 2) = 0 ∧ st.i (k + 2) = 0) :
    (m82_varactor_wave_step dt L_0 C_curr C_next st).v (k + 1) = 0 ∧
    (m82_varactor_wave_step dt L_0 C_curr C_next st).i (k + 1) = 0 := by
  unfold m82_varactor_wave_step
  dsimp only
  constructor
  · rw [h_curr.1, h_curr.2, h_prev.2, mul_zero, sub_self, mul_zero, sub_self]
  · rw [h_curr.2, h_next.1, h_curr.1, sub_self, mul_zero, sub_self]

/-- **Flagship Theorem 82.6 (`invented_m82_causal_light_cone_strict_preservation_under_superluminal_phase_sweep`)**:
    Resolution of the apparent Einstein causality paradox for superluminal (`v_mod >> c_0`) and
    infinite-phase-speed (`v_mod = ∞`) spacetime metamaterials:
    On any discrete causal wave chain where varactor modulation `C_sched t n` is driven locally at
    each cell `n` without spatial feedforward, ANY impulse injected at cell `0` at `t = 0`
    (`init.v n = 0 ∧ init.i n = 0` for all `0 < n`) has **identically ZERO voltage and current
    support (`v_n(t) = 0 ∧ i_n(t) = 0`) outside the causal light cone `t < n` for ALL `t : Nat`** —
    both for the explicit varactor-modulated telegrapher chain `m82_varactor_wave_traj` AND for any
    general local nearest-neighbor spacetime operator! -/
theorem invented_m82_causal_light_cone_strict_preservation_under_superluminal_phase_sweep
    (dt L_0 : F) (C_sched : Nat → Nat → F) (init : m82_CausalWaveChainState F)
    (h_localized_impulse : ∀ n : Nat, 0 < n → init.v n = 0 ∧ init.i n = 0) :
    (∀ t n : Nat, t < n →
      (m82_varactor_wave_traj dt L_0 C_sched init t).v n = 0 ∧
      (m82_varactor_wave_traj dt L_0 C_sched init t).i n = 0) ∧
    (∀ (stepOp : Nat → m82_CausalWaveChainState F → m82_CausalWaveChainState F),
      (∀ (t k : Nat) (st : m82_CausalWaveChainState F),
        (st.v k = 0 ∧ st.i k = 0) →
        (st.v (k + 1) = 0 ∧ st.i (k + 1) = 0) →
        (st.v (k + 2) = 0 ∧ st.i (k + 2) = 0) →
        (stepOp t st).v (k + 1) = 0 ∧ (stepOp t st).i (k + 1) = 0) →
      ∀ (traj : Nat → m82_CausalWaveChainState F),
        traj 0 = init →
        (∀ t : Nat, traj (t + 1) = stepOp t (traj t)) →
        ∀ t n : Nat, t < n → (traj t).v n = 0 ∧ (traj t).i n = 0) := by
  have h_general :
      ∀ (stepOp : Nat → m82_CausalWaveChainState F → m82_CausalWaveChainState F),
        (∀ (t k : Nat) (st : m82_CausalWaveChainState F),
          (st.v k = 0 ∧ st.i k = 0) →
          (st.v (k + 1) = 0 ∧ st.i (k + 1) = 0) →
          (st.v (k + 2) = 0 ∧ st.i (k + 2) = 0) →
          (stepOp t st).v (k + 1) = 0 ∧ (stepOp t st).i (k + 1) = 0) →
        ∀ (traj : Nat → m82_CausalWaveChainState F),
          traj 0 = init →
          (∀ t : Nat, traj (t + 1) = stepOp t (traj t)) →
          ∀ t n : Nat, t < n → (traj t).v n = 0 ∧ (traj t).i n = 0 := by
    intro stepOp h_local traj h_t0 h_tstep t
    induction t with
    | zero =>
      intro n hn
      rw [h_t0]
      exact h_localized_impulse n hn
    | succ m ih =>
      intro n h_lt
      cases n with
      | zero => cases h_lt
      | succ k =>
        have hk0 : m < k := pred_le_pred h_lt
        have hk1 : m < k + 1 := Nat.le.step hk0
        have hk2 : m < k + 2 := Nat.le.step hk1
        rw [h_tstep m]
        exact h_local m k (traj m) (ih k hk0) (ih (k + 1) hk1) (ih (k + 2) hk2)
  refine ⟨?_, h_general⟩
  exact h_general
    (fun t st => m82_varactor_wave_step dt L_0 (C_sched t) (C_sched (t + 1)) st)
    (fun t k st hp hc hn =>
      m82_varactor_wave_step_zero_outside_stencil dt L_0 (C_sched t) (C_sched (t + 1)) st k hp hc hn)
    (m82_varactor_wave_traj dt L_0 C_sched init)
    rfl
    (fun _ => rfl)

/-! ### Part VI: Pure Time-Crystal Temporal Interface (`v_mod → ∞`), Time-Reversed Wave Echo & Luminal Unidirectional Amplification -/

/-- Charge-conserving post-jump capacitor voltage `v_after = (C_1 / C_2) * v_0` across a uniform temporal switch. -/
def m82_temporal_post_voltage (C_1 C_2 v_0 : F) : F :=
  (C_1 / C_2) * v_0

/-- Forward transmitted wave component `v_+^(2) = (v_after + Z_2 * i_after) / 2` after a temporal interface. -/
def m82_temporal_fresnel_fwd (C_1 C_2 Z_1 Z_2 v_0 : F) : F :=
  (m82_temporal_post_voltage C_1 C_2 v_0 + Z_2 * (v_0 / Z_1)) / 2

/-- Time-reversed backward wave component `v_-^(2) = (v_after - Z_2 * i_after) / 2` generated instantaneously at a temporal interface. -/
def m82_temporal_fresnel_bwd (C_1 C_2 Z_1 Z_2 v_0 : F) : F :=
  (m82_temporal_post_voltage C_1 C_2 v_0 - Z_2 * (v_0 / Z_1)) / 2

/-- Total cell electromagnetic energy `(C * v^2) / 2 + (L_0 * i^2) / 2`. -/
def m82_temporal_cell_energy (C L_0 v i : F) : F :=
  (C * sq v) / 2 + (L_0 * sq i) / 2

theorem m82_temporal_wave_decomposition_reconstruction
    (C_1 C_2 Z_1 Z_2 v_0 : F) (hZ2 : Z_2 ≠ 0) :
    m82_temporal_fresnel_fwd C_1 C_2 Z_1 Z_2 v_0 +
      m82_temporal_fresnel_bwd C_1 C_2 Z_1 Z_2 v_0 =
      m82_temporal_post_voltage C_1 C_2 v_0 ∧
    (m82_temporal_fresnel_fwd C_1 C_2 Z_1 Z_2 v_0 -
      m82_temporal_fresnel_bwd C_1 C_2 Z_1 Z_2 v_0) / Z_2 = v_0 / Z_1 := by
  unfold m82_temporal_fresnel_fwd m82_temporal_fresnel_bwd
  constructor
  · apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    calc (m82_temporal_post_voltage C_1 C_2 v_0 + Z_2 * (v_0 / Z_1)) +
          (m82_temporal_post_voltage C_1 C_2 v_0 - Z_2 * (v_0 / Z_1))
      _ = (m82_temporal_post_voltage C_1 C_2 v_0 + m82_temporal_post_voltage C_1 C_2 v_0) +
          (Z_2 * (v_0 / Z_1) + (-(Z_2 * (v_0 / Z_1)))) := by
          rw [sub_eq_add_neg _ (Z_2 * (v_0 / Z_1)), add_add_add_comm]
      _ = m82_temporal_post_voltage C_1 C_2 v_0 * 2 := by
          rw [add_neg_cancel, add_zero, mul_comm _ (2 : F), m82_two_mul]
  · apply (m82_div_eq_iff hZ2).mpr
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    calc (m82_temporal_post_voltage C_1 C_2 v_0 + Z_2 * (v_0 / Z_1)) -
          (m82_temporal_post_voltage C_1 C_2 v_0 - Z_2 * (v_0 / Z_1))
      _ = (m82_temporal_post_voltage C_1 C_2 v_0 + (-(m82_temporal_post_voltage C_1 C_2 v_0))) +
          (Z_2 * (v_0 / Z_1) + Z_2 * (v_0 / Z_1)) := by
          rw [sub_eq_add_neg (m82_temporal_post_voltage C_1 C_2 v_0 + Z_2 * (v_0 / Z_1)) _,
              neg_sub, sub_eq_add_neg (Z_2 * (v_0 / Z_1)) _,
              add_comm (Z_2 * (v_0 / Z_1)) _, add_add_add_comm]
      _ = ((v_0 / Z_1) * Z_2) * 2 := by
          rw [add_neg_cancel, zero_add, mul_comm (v_0 / Z_1) Z_2,
              mul_comm _ (2 : F), m82_two_mul]

theorem m82_temporal_fresnel_closed_forms
    (C_1 C_2 Z_1 Z_2 v_0 : F) (hC2 : C_2 ≠ 0) (hZ1 : Z_1 ≠ 0) :
    m82_temporal_fresnel_fwd C_1 C_2 Z_1 Z_2 v_0 =
      ((C_1 * Z_1 + C_2 * Z_2) / ((2 * C_2) * Z_1)) * v_0 ∧
    m82_temporal_fresnel_bwd C_1 C_2 Z_1 Z_2 v_0 =
      ((C_1 * Z_1 - C_2 * Z_2) / ((2 * C_2) * Z_1)) * v_0 := by
  unfold m82_temporal_fresnel_fwd m82_temporal_fresnel_bwd m82_temporal_post_voltage
  have hden : (2 * C_2) * Z_1 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hC2) hZ1
  have h_zterm : Z_2 * (v_0 / Z_1) = (Z_2 / Z_1) * v_0 := by
    apply eq_of_mul_right_cancel hZ1
    rw [mul_assoc Z_2 (v_0 / Z_1) Z_1, div_mul_cancel v_0 hZ1,
        mul_assoc (Z_2 / Z_1) v_0 Z_1, mul_comm v_0 Z_1,
        ← mul_assoc (Z_2 / Z_1) Z_1 v_0, div_mul_cancel Z_2 hZ1]
  constructor
  · rw [h_zterm, ← add_mul (C_1 / C_2) (Z_2 / Z_1) v_0, m82_div_add_div hC2 hZ1]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero]
    apply eq_of_mul_right_cancel (mul_ne_zero hC2 hZ1)
    rw [mul_assoc _ v_0 (C_2 * Z_1), mul_comm v_0 (C_2 * Z_1),
        ← mul_assoc _ (C_2 * Z_1) v_0, div_mul_cancel _ (mul_ne_zero hC2 hZ1)]
    have h_rhs :
        ((((C_1 * Z_1 + C_2 * Z_2) / ((2 * C_2) * Z_1)) * v_0) * 2) * (C_2 * Z_1) =
          (C_1 * Z_1 + C_2 * Z_2) * v_0 := by
      calc ((((C_1 * Z_1 + C_2 * Z_2) / ((2 * C_2) * Z_1)) * v_0) * 2) * (C_2 * Z_1)
        _ = (((C_1 * Z_1 + C_2 * Z_2) / ((2 * C_2) * Z_1)) * ((2 * C_2) * Z_1)) * v_0 := by
            rw [mul_assoc _ v_0 2, mul_comm v_0 2, ← mul_assoc _ 2 v_0,
                mul_assoc _ v_0 (C_2 * Z_1), mul_comm v_0 (C_2 * Z_1),
                ← mul_assoc _ (C_2 * Z_1) v_0,
                mul_assoc ((C_1 * Z_1 + C_2 * Z_2) / ((2 * C_2) * Z_1)) 2 (C_2 * Z_1),
                ← mul_assoc 2 C_2 Z_1]
        _ = (C_1 * Z_1 + C_2 * Z_2) * v_0 := by rw [div_mul_cancel _ hden]
    rw [h_rhs, mul_comm Z_2 C_2]
  · rw [h_zterm, ← sub_mul (C_1 / C_2) (Z_2 / Z_1) v_0, m82_div_sub_div hC2 hZ1]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero]
    apply eq_of_mul_right_cancel (mul_ne_zero hC2 hZ1)
    rw [mul_assoc _ v_0 (C_2 * Z_1), mul_comm v_0 (C_2 * Z_1),
        ← mul_assoc _ (C_2 * Z_1) v_0, div_mul_cancel _ (mul_ne_zero hC2 hZ1)]
    have h_rhs :
        ((((C_1 * Z_1 - C_2 * Z_2) / ((2 * C_2) * Z_1)) * v_0) * 2) * (C_2 * Z_1) =
          (C_1 * Z_1 - C_2 * Z_2) * v_0 := by
      calc ((((C_1 * Z_1 - C_2 * Z_2) / ((2 * C_2) * Z_1)) * v_0) * 2) * (C_2 * Z_1)
        _ = (((C_1 * Z_1 - C_2 * Z_2) / ((2 * C_2) * Z_1)) * ((2 * C_2) * Z_1)) * v_0 := by
            rw [mul_assoc _ v_0 2, mul_comm v_0 2, ← mul_assoc _ 2 v_0,
                mul_assoc _ v_0 (C_2 * Z_1), mul_comm v_0 (C_2 * Z_1),
                ← mul_assoc _ (C_2 * Z_1) v_0,
                mul_assoc ((C_1 * Z_1 - C_2 * Z_2) / ((2 * C_2) * Z_1)) 2 (C_2 * Z_1),
                ← mul_assoc 2 C_2 Z_1]
        _ = (C_1 * Z_1 - C_2 * Z_2) * v_0 := by rw [div_mul_cancel _ hden]
    rw [h_rhs, mul_comm Z_2 C_2]

/-- **Flagship Theorem 82.7 (`invented_m82_pure_time_interface_temporal_fresnel_time_reversed_wave`)**:
    At `v_mod → ∞` (an instantaneous uniform **Time-Crystal / Temporal Interface** jumping capacitance
    across the entire transmission line from `C_1 > 0` to `C_2 > 0` while conserving charge
    `q = C_1 * v_0 = C_2 * v_after` and magnetic flux / inductor current `i_after = i_0 = v_0 / Z_1`):
    Decomposing `(v_after, i_after)` onto post-jump characteristic impedance `Z_2 > 0` via
    `v_plus_2 = (v_after + Z_2 * i_after) / 2` and `v_minus_2 = (v_after - Z_2 * i_after) / 2`:
    1. For every non-trivial incident wave `v_0 ≠ 0`, a **spontaneous Time-Reversed Backward Wave
       `v_minus_2 ≠ 0` emerges everywhere in space if and only if `C_1 * Z_1 ≠ C_2 * Z_2`** (and for a
       constant-`L_0` line where `C_1 * sq Z_1 = C_2 * sq Z_2 = L_0`, this holds iff `Z_1 ≠ Z_2`), AND
    2. Total cell electromagnetic energy obeys the exact **First-Law Temporal Pump Jump**:
       `E_after - E_before = ((C_1 - C_2) / (2 * C_2)) * (C_1 * sq v_0)`! -/
theorem invented_m82_pure_time_interface_temporal_fresnel_time_reversed_wave
    {C_1 C_2 Z_1 Z_2 L_0 v_0 : F}
    (hC2 : (0 : F) < C_2) (hZ1 : (0 : F) < Z_1) (hZ2 : (0 : F) < Z_2)
    (hv0 : v_0 ≠ 0) :
    let v_after := m82_temporal_post_voltage C_1 C_2 v_0
    let i_0 := v_0 / Z_1
    let v_plus_2 := m82_temporal_fresnel_fwd C_1 C_2 Z_1 Z_2 v_0
    let v_minus_2 := m82_temporal_fresnel_bwd C_1 C_2 Z_1 Z_2 v_0
    (C_2 * v_after = C_1 * v_0 ∧
     v_plus_2 + v_minus_2 = v_after ∧
     (v_minus_2 ≠ 0 ↔ C_1 * Z_1 ≠ C_2 * Z_2) ∧
     (C_1 * sq Z_1 = C_2 * sq Z_2 → (C_1 * Z_1 ≠ C_2 * Z_2 ↔ Z_1 ≠ Z_2))) ∧
    (m82_temporal_cell_energy C_2 L_0 v_after i_0 -
       m82_temporal_cell_energy C_1 L_0 v_0 i_0 =
       ((C_1 - C_2) / (2 * C_2)) * (C_1 * sq v_0)) := by
  dsimp only
  have hC2_ne : C_2 ≠ 0 := ne_of_gt hC2
  have hsC2_ne : sq C_2 ≠ 0 := mul_ne_zero hC2_ne hC2_ne
  have hZ1_ne : Z_1 ≠ 0 := ne_of_gt hZ1
  have hZ2_ne : Z_2 ≠ 0 := ne_of_gt hZ2
  have h_charge : C_2 * m82_temporal_post_voltage C_1 C_2 v_0 = C_1 * v_0 := by
    unfold m82_temporal_post_voltage
    rw [← mul_assoc C_2 (C_1 / C_2) v_0, mul_div_cancel_left C_1 hC2_ne]
  have h_recon := (m82_temporal_wave_decomposition_reconstruction C_1 C_2 Z_1 Z_2 v_0 hZ2_ne).1
  have h_closed := (m82_temporal_fresnel_closed_forms C_1 C_2 Z_1 Z_2 v_0 hC2_ne hZ1_ne).2
  have hden_ne : (2 * C_2) * Z_1 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hC2_ne) hZ1_ne
  have h_bwd_iff :
      m82_temporal_fresnel_bwd C_1 C_2 Z_1 Z_2 v_0 ≠ 0 ↔ C_1 * Z_1 ≠ C_2 * Z_2 := by
    rw [h_closed]
    constructor
    · intro hne heq
      apply hne
      rw [heq, sub_self]
      have h0div : (0 : F) / ((2 * C_2) * Z_1) = 0 := by
        rw [div_eq_mul_inv, zero_mul]
      rw [h0div, zero_mul]
    · intro hdiff_ne hz
      cases m82_eq_zero_or_eq_zero_of_mul_eq_zero hz with
      | inr hv0_z => exact hv0 hv0_z
      | inl hrat_z =>
        have hnum_z : C_1 * Z_1 - C_2 * Z_2 = 0 := by
          have h1 := (m82_div_eq_iff hden_ne).mp hrat_z
          rw [zero_mul] at h1
          exact h1
        exact hdiff_ne (sub_eq_zero_iff.mp hnum_z)
  have h_const_L :
      C_1 * sq Z_1 = C_2 * sq Z_2 → (C_1 * Z_1 ≠ C_2 * Z_2 ↔ Z_1 ≠ Z_2) := by
    intro hL
    constructor
    · intro hcz hZeq
      apply hcz
      have hCeq : C_1 = C_2 := by
        rw [hZeq] at hL
        exact eq_of_mul_right_cancel (mul_ne_zero hZ2_ne hZ2_ne) hL
      rw [hCeq, hZeq]
    · intro hZne hczeq
      apply hZne
      have h1 : (C_1 * Z_1) * Z_1 = (C_2 * Z_2) * Z_2 := by
        unfold sq at hL
        rw [mul_assoc C_1 Z_1 Z_1, mul_assoc C_2 Z_2 Z_2]
        exact hL
      rw [hczeq] at h1
      exact m82_eq_of_mul_left_cancel (mul_ne_zero hC2_ne hZ2_ne) h1
  have h_energy :
      m82_temporal_cell_energy C_2 L_0 (m82_temporal_post_voltage C_1 C_2 v_0) (v_0 / Z_1) -
        m82_temporal_cell_energy C_1 L_0 v_0 (v_0 / Z_1) =
        ((C_1 - C_2) / (2 * C_2)) * (C_1 * sq v_0) := by
    unfold m82_temporal_cell_energy m82_temporal_post_voltage
    have h_cancel_mag :
        ((C_2 * sq ((C_1 / C_2) * v_0)) / 2 + (L_0 * sq (v_0 / Z_1)) / 2) -
          ((C_1 * sq v_0) / 2 + (L_0 * sq (v_0 / Z_1)) / 2) =
          (C_2 * sq ((C_1 / C_2) * v_0)) / 2 - (C_1 * sq v_0) / 2 := by
      calc ((C_2 * sq ((C_1 / C_2) * v_0)) / 2 + (L_0 * sq (v_0 / Z_1)) / 2) -
            ((C_1 * sq v_0) / 2 + (L_0 * sq (v_0 / Z_1)) / 2)
        _ = ((C_2 * sq ((C_1 / C_2) * v_0)) / 2 - (C_1 * sq v_0) / 2) +
            ((L_0 * sq (v_0 / Z_1)) / 2 - (L_0 * sq (v_0 / Z_1)) / 2) := by
            rw [sub_add_sub_comm]
        _ = (C_2 * sq ((C_1 / C_2) * v_0)) / 2 - (C_1 * sq v_0) / 2 := by
            rw [sub_self, add_zero]
    rw [h_cancel_mag]
    have h_c2_term : C_2 * sq ((C_1 / C_2) * v_0) = (C_1 / C_2) * (C_1 * sq v_0) := by
      rw [m82_sq_mul, m82_sq_div C_1 C_2 hC2_ne]
      apply eq_of_mul_right_cancel hC2_ne
      calc (C_2 * ((sq C_1 / sq C_2) * sq v_0)) * C_2
        _ = ((sq C_1 / sq C_2) * sq C_2) * sq v_0 := by
            rw [← mul_assoc C_2 _ (sq v_0), mul_comm C_2 (sq C_1 / sq C_2),
                mul_assoc ((sq C_1 / sq C_2) * C_2) (sq v_0) C_2,
                mul_comm (sq v_0) C_2,
                ← mul_assoc ((sq C_1 / sq C_2) * C_2) C_2 (sq v_0),
                mul_assoc (sq C_1 / sq C_2) C_2 C_2]
            rfl
        _ = sq C_1 * sq v_0 := by rw [div_mul_cancel _ hsC2_ne]
        _ = (((C_1 / C_2) * C_2) * C_1) * sq v_0 := by
            rw [div_mul_cancel C_1 hC2_ne]; rfl
        _ = ((C_1 / C_2) * (C_1 * sq v_0)) * C_2 := by
            rw [mul_assoc (C_1 / C_2) C_2 C_1, mul_comm C_2 C_1,
                ← mul_assoc (C_1 / C_2) C_1 C_2,
                mul_assoc ((C_1 / C_2) * C_1) C_2 (sq v_0),
                mul_comm C_2 (sq v_0),
                ← mul_assoc ((C_1 / C_2) * C_1) (sq v_0) C_2,
                mul_assoc (C_1 / C_2) C_1 (sq v_0)]
    rw [h_c2_term]
    apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero hC2_ne)
    have h_lhs :
        (((C_1 / C_2) * (C_1 * sq v_0)) / 2 - (C_1 * sq v_0) / 2) * (2 * C_2) =
          (C_1 - C_2) * (C_1 * sq v_0) := by
      calc (((C_1 / C_2) * (C_1 * sq v_0)) / 2 - (C_1 * sq v_0) / 2) * (2 * C_2)
        _ = ((((C_1 / C_2) * (C_1 * sq v_0)) / 2 - (C_1 * sq v_0) / 2) * 2) * C_2 :=
            (mul_assoc _ 2 C_2).symm
        _ = ((C_1 / C_2) * (C_1 * sq v_0) - (C_1 * sq v_0)) * C_2 := by
            rw [sub_mul _ _ 2, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
        _ = (((C_1 / C_2) * C_2) - C_2) * (C_1 * sq v_0) := by
            rw [sub_mul _ _ C_2, mul_comm (C_1 / C_2) (C_1 * sq v_0),
                mul_assoc (C_1 * sq v_0) (C_1 / C_2) C_2,
                mul_comm (C_1 * sq v_0) ((C_1 / C_2) * C_2),
                mul_comm (C_1 * sq v_0) C_2, ← sub_mul]
        _ = (C_1 - C_2) * (C_1 * sq v_0) := by rw [div_mul_cancel C_1 hC2_ne]
    have h_rhs :
        (((C_1 - C_2) / (2 * C_2)) * (C_1 * sq v_0)) * (2 * C_2) =
          (C_1 - C_2) * (C_1 * sq v_0) := by
      rw [mul_comm ((C_1 - C_2) / (2 * C_2)) (C_1 * sq v_0),
          mul_assoc (C_1 * sq v_0) _ (2 * C_2),
          div_mul_cancel _ (mul_ne_zero two_ne_zero hC2_ne), mul_comm]
    exact h_lhs.trans h_rhs.symm
  exact ⟨⟨h_charge, h_recon, h_bwd_iff, h_const_L⟩, h_energy⟩

/-- **Flagship Theorem 82.8 (`invented_m82_luminal_spacetime_metamaterial_unidirectional_amplification`)**:
    In a **Luminal Spacetime Metamaterial** (`v_mod = c_0 > 0`) with local phase-speed profile
    `v_ph(delta) = c_0 * (1 + delta)` in the co-moving frame `xi = x - c_0 * t`:
    1. **Unidirectional Horizon Asymmetry**: Forward waves have co-moving relative velocity
       `v_rel_fwd(delta) = v_ph(delta) - c_0 = c_0 * delta` which **vanishes (`= 0`) at the synthetic
       luminal trapping horizon `delta = 0`**, whereas counter-propagating backward waves have
       co-moving speed magnitude `v_rel_bwd(delta) = v_ph(delta) + c_0 = c_0 * (2 + delta) > c_0 > 0`
       for all `delta > -1` (never trapped!), AND
    2. **Co-Moving Wave-Packet Compression & Super-Linear Energy-Density Amplification**: As a forward
       packet compresses from `delta_1` toward the luminal horizon `0 < delta_2 < delta_1`, conserved
       co-moving frequency `Omega = v_rel_fwd * k` and conserved co-moving wave-action flux
       `v_rel_fwd * (u_E / w_lab)` force wavenumber compression `k_2 = (delta_1 / delta_2) * k_1 > k_1`,
       lab-frame frequency amplification `w_2 > w_1`, and **super-linear energy-density concentration**
       `u_2 = ((delta_1 / delta_2) * (w_2 / w_1)) * u_1 > (delta_1 / delta_2) * u_1 > u_1`! -/
theorem invented_m82_luminal_spacetime_metamaterial_unidirectional_amplification
    {c_0 delta delta_1 delta_2 k_1 u_1 : F}
    (hc : (0 : F) < c_0)
    (h_bwd_band : -(1 : F) < delta)
    (hd2_pos : (0 : F) < delta_2) (hd_compress : delta_2 < delta_1)
    (hk1 : (0 : F) < k_1) (hu1 : (0 : F) < u_1) :
    let v_ph (d : F) := c_0 * (1 + d)
    let v_rel_fwd (d : F) := v_ph d - c_0
    let v_rel_bwd (d : F) := v_ph d + c_0
    let k_2 := (delta_1 / delta_2) * k_1
    let w_1 := v_ph delta_1 * k_1
    let w_2 := v_ph delta_2 * k_2
    let u_2 := ((delta_1 / delta_2) * (w_2 / w_1)) * u_1
    (v_rel_fwd 0 = 0 ∧
     v_rel_bwd 0 = 2 * c_0 ∧
     c_0 < v_rel_bwd delta) ∧
    (v_rel_fwd delta_1 * k_1 = v_rel_fwd delta_2 * k_2 ∧
     k_1 < k_2 ∧
     w_1 < w_2 ∧
     (delta_1 / delta_2) * u_1 < u_2 ∧
     u_1 < u_2) := by
  dsimp only
  have hd1_pos : (0 : F) < delta_1 := OrderedField.lt_trans hd2_pos hd_compress
  have hd2_ne : delta_2 ≠ 0 := ne_of_gt hd2_pos
  have h_fwd_zero : c_0 * (1 + 0) - c_0 = 0 := by
    rw [add_zero, mul_one, sub_self]
  have h_bwd_zero : c_0 * (1 + 0) + c_0 = 2 * c_0 := by
    rw [add_zero, mul_one, m82_two_mul]
  have h_bwd_untrapped : c_0 < c_0 * (1 + delta) + c_0 := by
    have h1 : (0 : F) < 1 + delta := by
      have h := OrderedField.add_lt_add_left h_bwd_band 1
      rw [add_neg_cancel] at h
      exact h
    have h2 : (0 : F) < c_0 * (1 + delta) := OrderedField.mul_pos hc h1
    have h3 := OrderedField.add_lt_add_left h2 c_0
    rw [add_zero, add_comm c_0 _] at h3
    exact h3
  have h_rel_id : ∀ d : F, c_0 * (1 + d) - c_0 = c_0 * d := by
    intro d
    rw [mul_add, mul_one, add_comm c_0 (c_0 * d), add_sub_cancel]
  have h_omega_cons :
      (c_0 * (1 + delta_1) - c_0) * k_1 =
        (c_0 * (1 + delta_2) - c_0) * ((delta_1 / delta_2) * k_1) := by
    rw [h_rel_id delta_1, h_rel_id delta_2,
        ← mul_assoc (c_0 * delta_2) (delta_1 / delta_2) k_1,
        mul_assoc c_0 delta_2 (delta_1 / delta_2),
        mul_div_cancel_left delta_1 hd2_ne]
  have h_rat_gt1 : (1 : F) < delta_1 / delta_2 :=
    m82_one_lt_div_of_pos_of_lt hd2_pos hd_compress
  have hk_lt : k_1 < (delta_1 / delta_2) * k_1 := by
    have h1 := mul_lt_mul_of_pos_right h_rat_gt1 hk1
    rw [one_mul] at h1
    exact h1
  have h_w_diff :
      (c_0 * (1 + delta_2)) * ((delta_1 / delta_2) * k_1) -
        (c_0 * (1 + delta_1)) * k_1 =
        c_0 * (((delta_1 / delta_2) - 1) * k_1) := by
    have h_w2 :
        (c_0 * (1 + delta_2)) * ((delta_1 / delta_2) * k_1) =
          c_0 * ((delta_1 / delta_2 + delta_1) * k_1) := by
      calc (c_0 * (1 + delta_2)) * ((delta_1 / delta_2) * k_1)
        _ = c_0 * (((1 + delta_2) * (delta_1 / delta_2)) * k_1) := by
            rw [mul_assoc c_0 (1 + delta_2) _, mul_assoc (1 + delta_2) (delta_1 / delta_2) k_1]
        _ = c_0 * ((delta_1 / delta_2 + delta_1) * k_1) := by
            rw [add_mul 1 delta_2 (delta_1 / delta_2), one_mul,
                mul_div_cancel_left delta_1 hd2_ne]
    rw [h_w2, mul_assoc c_0 (1 + delta_1) k_1, ← mul_sub c_0 _ _, ← sub_mul]
    have h_sub_d : (delta_1 / delta_2 + delta_1) - (1 + delta_1) = delta_1 / delta_2 - 1 := by
      calc (delta_1 / delta_2 + delta_1) - (1 + delta_1)
        _ = (delta_1 / delta_2 - 1) + (delta_1 - delta_1) := by
            rw [sub_eq_add_neg (delta_1 / delta_2 + delta_1) _,
                neg_add 1 delta_1, add_add_add_comm,
                ← sub_eq_add_neg (delta_1 / delta_2) 1,
                ← sub_eq_add_neg delta_1 delta_1]
        _ = delta_1 / delta_2 - 1 := by rw [sub_self, add_zero]
    rw [h_sub_d]
  have hw_lt :
      (c_0 * (1 + delta_1)) * k_1 <
        (c_0 * (1 + delta_2)) * ((delta_1 / delta_2) * k_1) := by
    apply lt_of_sub_pos
    rw [h_w_diff]
    exact OrderedField.mul_pos hc (OrderedField.mul_pos (sub_pos_of_lt h_rat_gt1) hk1)
  have hw1_pos : (0 : F) < (c_0 * (1 + delta_1)) * k_1 :=
    OrderedField.mul_pos
      (OrderedField.mul_pos hc (add_pos OrderedField.zero_lt_one hd1_pos)) hk1
  have h_wrat_gt1 :
      (1 : F) < ((c_0 * (1 + delta_2)) * ((delta_1 / delta_2) * k_1)) /
        ((c_0 * (1 + delta_1)) * k_1) :=
    m82_one_lt_div_of_pos_of_lt hw1_pos hw_lt
  have h_prod_gt :
      delta_1 / delta_2 <
        (delta_1 / delta_2) *
          (((c_0 * (1 + delta_2)) * ((delta_1 / delta_2) * k_1)) /
            ((c_0 * (1 + delta_1)) * k_1)) := by
    have h1 := mul_lt_mul_of_pos_left h_wrat_gt1 (div_pos hd1_pos hd2_pos)
    rw [mul_one] at h1
    exact h1
  have hu_super :
      (delta_1 / delta_2) * u_1 <
        ((delta_1 / delta_2) *
          (((c_0 * (1 + delta_2)) * ((delta_1 / delta_2) * k_1)) /
            ((c_0 * (1 + delta_1)) * k_1))) * u_1 :=
    mul_lt_mul_of_pos_right h_prod_gt hu1
  have hu_gt_u1 :
      u_1 <
        ((delta_1 / delta_2) *
          (((c_0 * (1 + delta_2)) * ((delta_1 / delta_2) * k_1)) /
            ((c_0 * (1 + delta_1)) * k_1))) * u_1 := by
    have h_u1_lt_du : u_1 < (delta_1 / delta_2) * u_1 := by
      have h1 := mul_lt_mul_of_pos_right h_rat_gt1 hu1
      rw [one_mul] at h1
      exact h1
    exact OrderedField.lt_trans h_u1_lt_du hu_super
  exact ⟨⟨h_fwd_zero, h_bwd_zero, h_bwd_untrapped⟩,
         ⟨h_omega_cons, hk_lt, hw_lt, hu_super, hu_gt_u1⟩⟩

/-! ### Part VII: Lossy Spacetime Waveguide Clausius Second-Law Compliance & Concrete Mach-2 / `9×` Doppler Witness -/

/-- Total discrete Joule heat dissipated over step `dt` across an `N`-cell damped spacetime waveguide. -/
def m82_waveguide_step_joule_heat (N : Nat) (dt : F) (G R v_mid i_mid : Fin N → F) : F :=
  dt * finSum N (fun n => G n * sq (v_mid n) + R n * sq (i_mid n))

theorem m82_waveguide_step_joule_heat_nonneg
    {N : Nat} {dt : F} {G R : Fin N → F}
    (hdt : (0 : F) < dt)
    (hG : ∀ n : Fin N, (0 : F) ≤ G n)
    (hR : ∀ n : Fin N, (0 : F) ≤ R n)
    (v_mid i_mid : Fin N → F) :
    (0 : F) ≤ m82_waveguide_step_joule_heat N dt G R v_mid i_mid := by
  unfold m82_waveguide_step_joule_heat
  apply mul_nonneg (le_of_lt hdt)
  apply finSum_nonneg
  intro n
  exact add_nonneg
    (mul_nonneg (hG n) (sq_nonneg (v_mid n)))
    (mul_nonneg (hR n) (sq_nonneg (i_mid n)))

/-- **Flagship Theorem 82.11 (`invented_m82_spacetime_line_lossy_clausius_second_law_compliance`)**:
    Across any `N`-cell damped spacetime-modulated waveguide (`dt > 0`, `G n ≥ 0`, `R n ≥ 0`)
    coupled to a thermal environment at `T_amb > 0` and logarithmic-mean device temperature `T_ln > 0`:
    1. Isothermal Clausius entropy production `Q_joule / T_amb` is **unconditionally non-negative (`≥ 0`)**,
       and **strictly positive (`> 0`)** whenever any lossy shunt cell `n0` (`G n0 > 0`) carries non-zero
       midpoint wave voltage `v_mid n0 ≠ 0`, AND
    2. Under non-isothermal electro-thermal evolution
       `C_th * (T1 - T0) = Q_joule - dt * (G_th * (T_ln - T_amb))` (`G_th ≥ 0`), total universe
       entropy production `dSUniverseStep` decomposes into **two manifestly non-negative physical
       irreversibilities** (Joule heating + Fourier heat conduction) and satisfies `0 ≤ dSUniverseStep`! -/
theorem invented_m82_spacetime_line_lossy_clausius_second_law_compliance
    {N : Nat} {dt T_amb T_ln C_th T0 T1 G_th : F}
    {G R v_mid i_mid : Fin N → F}
    (hdt : (0 : F) < dt) (hTamb : (0 : F) < T_amb) (hTln : (0 : F) < T_ln)
    (hGth : (0 : F) ≤ G_th)
    (hG : ∀ n : Fin N, (0 : F) ≤ G n)
    (hR : ∀ n : Fin N, (0 : F) ≤ R n)
    (h_thermal_evol :
      C_th * (T1 - T0) =
        m82_waveguide_step_joule_heat N dt G R v_mid i_mid -
          dt * (G_th * (T_ln - T_amb))) :
    let Q_joule := m82_waveguide_step_joule_heat N dt G R v_mid i_mid
    ((0 : F) ≤ Q_joule / T_amb ∧
     (∀ n0 : Fin N, (0 : F) < G n0 → v_mid n0 ≠ 0 → (0 : F) < Q_joule / T_amb)) ∧
    (dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb =
       Q_joule / T_ln + ((dt * G_th) * sq (T_ln - T_amb)) / (T_ln * T_amb) ∧
     (0 : F) ≤ dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb) := by
  dsimp only
  have hQ_nn : (0 : F) ≤ m82_waveguide_step_joule_heat N dt G R v_mid i_mid :=
    m82_waveguide_step_joule_heat_nonneg hdt hG hR v_mid i_mid
  have hTamb_ne : T_amb ≠ 0 := ne_of_gt hTamb
  have hTln_ne : T_ln ≠ 0 := ne_of_gt hTln
  have h_iso_nn : (0 : F) ≤ m82_waveguide_step_joule_heat N dt G R v_mid i_mid / T_amb := by
    rw [div_eq_mul_inv]
    exact mul_nonneg hQ_nn (le_of_lt (inv_pos hTamb))
  have h_iso_pos :
      ∀ n0 : Fin N, (0 : F) < G n0 → v_mid n0 ≠ 0 →
        (0 : F) < m82_waveguide_step_joule_heat N dt G R v_mid i_mid / T_amb := by
    intro n0 hGn0 hvn0
    apply div_pos _ hTamb
    unfold m82_waveguide_step_joule_heat
    apply OrderedField.mul_pos hdt
    apply finSum_pos_of_pos_at N _ _ n0
    · exact add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos hGn0 (sq_pos_of_ne_zero hvn0))
        (mul_nonneg (hR n0) (sq_nonneg (i_mid n0)))
    · intro n
      exact add_nonneg
        (mul_nonneg (hG n) (sq_nonneg (v_mid n)))
        (mul_nonneg (hR n) (sq_nonneg (i_mid n)))
  have h_univ_decomp :
      dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb =
        m82_waveguide_step_joule_heat N dt G R v_mid i_mid / T_ln +
          ((dt * G_th) * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
    unfold dSUniverseStep dSDeviceStep
    rw [h_thermal_evol, m82_sub_div,
        sub_eq_add_neg (m82_waveguide_step_joule_heat N dt G R v_mid i_mid / T_ln) _,
        add_assoc (m82_waveguide_step_joule_heat N dt G R v_mid i_mid / T_ln) _ _,
        add_comm (-((dt * (G_th * (T_ln - T_amb))) / T_ln)) _,
        ← sub_eq_add_neg]
    apply congrArg (fun z => m82_waveguide_step_joule_heat N dt G R v_mid i_mid / T_ln + z)
    rw [m82_div_sub_div hTamb_ne hTln_ne, mul_comm T_amb T_ln,
        ← mul_sub (dt * (G_th * (T_ln - T_amb))) T_ln T_amb,
        ← mul_assoc dt G_th (T_ln - T_amb),
        mul_assoc (dt * G_th) (T_ln - T_amb) (T_ln - T_amb)]
    rfl
  have h_univ_nn : (0 : F) ≤ dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb := by
    rw [h_univ_decomp]
    have ht1 : (0 : F) ≤ m82_waveguide_step_joule_heat N dt G R v_mid i_mid / T_ln := by
      rw [div_eq_mul_inv]
      exact mul_nonneg hQ_nn (le_of_lt (inv_pos hTln))
    have ht2 : (0 : F) ≤ ((dt * G_th) * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (le_of_lt hdt) hGth) (sq_nonneg (T_ln - T_amb)))
        (le_of_lt (inv_pos (OrderedField.mul_pos hTln hTamb)))
    exact add_nonneg ht1 ht2
  exact ⟨⟨h_iso_nn, h_iso_pos⟩, ⟨h_univ_decomp, h_univ_nn⟩⟩

/-- **Flagship Theorem 82.12 (`invented_m82_concrete_mach2_cherenkov_and_half_lightspeed_9x_doppler_power_witness`)**:
    Concrete rational hardware design witness over any `OrderedField F` (`c_0 > 0`):
    1. **`Mach 2` Superluminal DC-to-AC Varactor Sweep (`v_mod = 2 * c_0`, `k_x ≠ 0`)**:
       - `c_0 < 2 * c_0`, transverse wavevector squared `sq_ky = 3 * sq k_x > 0`,
       - Exact Cherenkov shock cone `cos^2 theta_C = 1 / 4` (`60°` Mach shock cone radiated directly
         from a 0-Hz DC bias!) and `sin^2 theta_C = 3 / 4`;
    2. **Half-Lightspeed Approaching Impedance Mirror (`v_mod = c_0 / 2`, `T_inc > 0`)**:
       - `0 < c_0 / 2 < c_0` with Double-Doppler factor `D = 3`,
       - **`3 ×` frequency multiplication** (`w_refl = 3 * w_inc`),
       - **`1 / 3` pulse duration compression** (`T_refl = (1 / 3) * T_inc`), AND
       - **`9 ×` (`3 * 3 = m82_nine F`) peak pulse power compression**
         (`(3 * E_inc) / ((1 / 3) * T_inc) = ((3 : F) * 3) * (E_inc / T_inc) = m82_nine F * (E_inc / T_inc)`)! -/
theorem invented_m82_concrete_mach2_cherenkov_and_half_lightspeed_9x_doppler_power_witness
    {c_0 k_x w_inc E_inc T_inc : F}
    (hc : (0 : F) < c_0) (hkx : k_x ≠ 0) (hT : (0 : F) < T_inc) :
    (c_0 < 2 * c_0 ∧
     m82_cherenkov_transverse_ky_sq c_0 (2 * c_0) k_x = 3 * sq k_x ∧
     m82_cherenkov_cos_sq c_0 (2 * c_0) = (1 : F) / 4 ∧
     sq k_x / (sq k_x + m82_cherenkov_transverse_ky_sq c_0 (2 * c_0) k_x) = (1 : F) / 4 ∧
     m82_cherenkov_sin_sq c_0 (2 * c_0) = (3 : F) / 4) ∧
    ((0 : F) < c_0 / 2 ∧
     c_0 / 2 < c_0 ∧
     m82_doppler_factor c_0 (c_0 / 2) = 3 ∧
     m82_moving_mirror_refl_freq c_0 (c_0 / 2) w_inc = 3 * w_inc ∧
     m82_moving_mirror_refl_duration c_0 (c_0 / 2) T_inc = ((1 : F) / 3) * T_inc ∧
     (3 * E_inc) / (((1 : F) / 3) * T_inc) = ((3 : F) * 3) * (E_inc / T_inc) ∧
     (3 * E_inc) / (((1 : F) / 3) * T_inc) = m82_nine F * (E_inc / T_inc)) := by
  have hc_ne : c_0 ≠ 0 := ne_of_gt hc
  have hsc_ne : sq c_0 ≠ 0 := mul_ne_zero hc_ne hc_ne
  have hT_ne : T_inc ≠ 0 := ne_of_gt hT
  have h31 : (3 : F) + 1 = 4 := add_assoc (2 : F) 1 1
  have h_mach2_gt : c_0 < 2 * c_0 := by
    rw [m82_two_mul]
    have h1 := OrderedField.add_lt_add_left hc c_0
    rw [add_zero] at h1
    exact h1
  have h_sq_2c : sq (2 * c_0) = 4 * sq c_0 := by
    rw [m82_sq_mul]
    have hsq2 : sq (2 : F) = 4 := m82_two_mul_two
    rw [hsq2]
  have h_4sub1 : (4 : F) - 1 = 3 := by
    rw [← h31, add_sub_cancel]
  have h_ky_mach2 : m82_cherenkov_transverse_ky_sq c_0 (2 * c_0) k_x = 3 * sq k_x := by
    unfold m82_cherenkov_transverse_ky_sq
    rw [h_sq_2c]
    have h_diff : 4 * sq c_0 - sq c_0 = 3 * sq c_0 := by
      calc 4 * sq c_0 - sq c_0
        _ = (4 - 1) * sq c_0 := by rw [sub_mul, one_mul]
        _ = 3 * sq c_0 := by rw [h_4sub1]
    rw [h_diff, mul_div_cancel_right 3 hsc_ne]
  have h_cos_mach2 : m82_cherenkov_cos_sq c_0 (2 * c_0) = (1 : F) / 4 := by
    unfold m82_cherenkov_cos_sq
    rw [h_sq_2c]
    apply (m82_div_eq_div_iff (mul_ne_zero four_ne_zero hsc_ne) four_ne_zero).mpr
    rw [one_mul, mul_comm (sq c_0) 4]
  have h_cone_mach2 :
      sq k_x / (sq k_x + m82_cherenkov_transverse_ky_sq c_0 (2 * c_0) k_x) = (1 : F) / 4 := by
    rw [h_ky_mach2]
    have h_ktot : sq k_x + 3 * sq k_x = 4 * sq k_x := by
      calc sq k_x + 3 * sq k_x
        _ = (3 + 1) * sq k_x := by rw [add_mul, one_mul, add_comm]
        _ = 4 * sq k_x := by rw [h31]
    rw [h_ktot]
    have hskx_ne : sq k_x ≠ 0 := mul_ne_zero hkx hkx
    apply (m82_div_eq_div_iff (mul_ne_zero four_ne_zero hskx_ne) four_ne_zero).mpr
    rw [one_mul, mul_comm (sq k_x) 4]
  have h_sin_mach2 : m82_cherenkov_sin_sq c_0 (2 * c_0) = (3 : F) / 4 := by
    unfold m82_cherenkov_sin_sq
    rw [h_cos_mach2]
    apply Eq.symm
    apply (m82_div_eq_iff four_ne_zero).mpr
    rw [sub_mul, one_mul, div_mul_cancel 1 four_ne_zero, h_4sub1]
  have h_half_pos : (0 : F) < c_0 / 2 := div_pos hc two_pos
  have h_half_ne : c_0 / 2 ≠ 0 := ne_of_gt h_half_pos
  have h_2half : 2 * (c_0 / 2) = c_0 := mul_div_cancel_left c_0 two_ne_zero
  have h_half_lt : c_0 / 2 < c_0 := by
    apply (m82_div_lt_iff_of_pos two_pos).mpr
    rw [mul_comm c_0 2]
    exact h_mach2_gt
  have h_sub_half : c_0 - c_0 / 2 = c_0 / 2 := by
    calc c_0 - c_0 / 2
      _ = (c_0 / 2 + c_0 / 2) - c_0 / 2 := by
          rw [← m82_two_mul (c_0 / 2), h_2half]
      _ = c_0 / 2 := add_sub_cancel _ _
  have h_add_half : c_0 + c_0 / 2 = 3 * (c_0 / 2) := by
    calc c_0 + c_0 / 2
      _ = 2 * (c_0 / 2) + 1 * (c_0 / 2) := by rw [h_2half, one_mul]
      _ = (2 + 1) * (c_0 / 2) := (add_mul 2 1 (c_0 / 2)).symm
      _ = 3 * (c_0 / 2) := rfl
  have h_D3 : m82_doppler_factor c_0 (c_0 / 2) = 3 := by
    unfold m82_doppler_factor
    rw [h_add_half, h_sub_half, mul_div_cancel_right 3 h_half_ne]
  have h_freq3 : m82_moving_mirror_refl_freq c_0 (c_0 / 2) w_inc = 3 * w_inc := by
    unfold m82_moving_mirror_refl_freq
    rw [h_D3]
  have h_dur3 : m82_moving_mirror_refl_duration c_0 (c_0 / 2) T_inc = ((1 : F) / 3) * T_inc := by
    unfold m82_moving_mirror_refl_duration
    rw [h_sub_half, h_add_half]
    apply congrArg (fun z => z * T_inc)
    apply (m82_div_eq_div_iff (mul_ne_zero m82_three_ne_zero h_half_ne) m82_three_ne_zero).mpr
    rw [one_mul, mul_comm (c_0 / 2) 3]
  have h_1div3_ne : (1 : F) / 3 ≠ 0 :=
    ne_of_gt (div_pos OrderedField.zero_lt_one three_pos)
  have h_pow9_33 :
      (3 * E_inc) / (((1 : F) / 3) * T_inc) = ((3 : F) * 3) * (E_inc / T_inc) := by
    apply (m82_div_eq_iff (mul_ne_zero h_1div3_ne hT_ne)).mpr
    calc 3 * E_inc
      _ = (3 * (3 * ((1 : F) / 3))) * ((E_inc / T_inc) * T_inc) := by
          rw [mul_div_cancel_left 1 m82_three_ne_zero, mul_one,
              div_mul_cancel E_inc hT_ne]
      _ = (((3 : F) * 3) * (E_inc / T_inc)) * (((1 : F) / 3) * T_inc) := by
          rw [← mul_assoc (3 : F) 3 ((1 : F) / 3),
              mul_mul_mul_comm ((3 : F) * 3) ((1 : F) / 3) (E_inc / T_inc) T_inc]
  have h_pow9 :
      (3 * E_inc) / (((1 : F) / 3) * T_inc) = m82_nine F * (E_inc / T_inc) := by
    rw [h_pow9_33, m82_three_mul_three]
  exact ⟨⟨h_mach2_gt, h_ky_mach2, h_cos_mach2, h_cone_mach2, h_sin_mach2⟩,
         ⟨h_half_pos, h_half_lt, h_D3, h_freq3, h_dur3, h_pow9_33, h_pow9⟩⟩

end SpacetimeSuperluminalPhaseMetamaterialAndCherenkovWakeCircuitModule
