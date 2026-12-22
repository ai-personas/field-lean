/-! ## Module 76: Simulating Relativistic Black-Hole Hawking Event Horizons, Dynamical Casimir Twin-Photon Creation, & Sub-Vacuum `SU(1, 1)` Quadrature Squeezing on Superconducting `SQUID` Lines (`Init`-Only, Zero `Classical.choice`) -/

section AnalogHawkingHorizonAndDynamicalCasimirParametricAmplifierModule

variable {F : Type u} [OrderedField F]

/-! ### Part I: Ordered-Field Algebraic, Elliptic/Hyperbolic Bilinear & Power Infrastructure -/

/-- Recursive natural-number exponentiation `x^K` over any `OrderedField F`. -/
def m76_pow (x : F) : Nat → F
  | 0 => 1
  | k + 1 => m76_pow x k * x

/-- Prefixed rational numeral `5 = 4 + 1` avoiding global `OfNat` instance collisions. -/
def m76_five : F := (4 : F) + 1

/-- Prefixed rational numeral `9 = 3 * 3` for `9×` (`9.54 dB`) sub-vacuum squeezing witnesses. -/
def m76_nine : F := (3 : F) * 3

/-- Prefixed rational numeral `16 = 4 * 4`. -/
def m76_sixteen : F := (4 : F) * 4

/-- Prefixed rational numeral `25 = 5 * 5`. -/
def m76_twentyfive : F := m76_five * m76_five

/-- Prefixed rational numeral `32 = 2 * 16` for `32/9` Dynamical Casimir twin-photon energy units. -/
def m76_thirtytwo : F := (2 : F) * m76_sixteen

private theorem m76_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem m76_three_ne_zero : (3 : F) ≠ 0 :=
  ne_of_gt three_pos

theorem m76_nine_pos : (0 : F) < (m76_nine : F) :=
  OrderedField.mul_pos three_pos three_pos

theorem m76_nine_ne_zero : (m76_nine : F) ≠ 0 :=
  ne_of_gt m76_nine_pos

private theorem m76_sq_one : sq (1 : F) = 1 :=
  one_mul 1

private theorem m76_sq_zero : sq (0 : F) = 0 :=
  mul_zero 0

private theorem m76_sq_neg (x : F) : sq (-x) = sq x :=
  neg_mul_neg x x

private theorem m76_sq_mul (a b : F) : sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

private theorem m76_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have hsqb : sq b ≠ 0 := mul_ne_zero hb hb
  apply eq_of_mul_right_cancel hsqb
  calc sq (a / b) * sq b
    _ = sq ((a / b) * b) := (m76_sq_mul (a / b) b).symm
    _ = sq a := by rw [div_mul_cancel a hb]
    _ = (sq a / sq b) * sq b := (div_mul_cancel (sq a) hsqb).symm

private theorem m76_diff_of_squares (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (sq a - a * b) + (a * b - sq b) := by unfold sq; rw [mul_comm b a]
    _ = sq a - sq b := sub_add_sub_cancel (sq a) (a * b) (sq b)

private theorem m76_sub_add_add_cancel (x z y : F) : (x - y) + (z + y) = x + z := by
  calc (x - y) + (z + y)
    _ = (x - y) + (y + z) := by rw [add_comm z y]
    _ = ((x - y) + y) + z := (add_assoc (x - y) y z).symm
    _ = x + z := by rw [sub_add_cancel]

private theorem m76_add_sub_add_cancel_right (x z y : F) : (x + y) - (z + y) = x - z := by
  calc (x + y) - (z + y)
    _ = (x + y) + ((-z) + (-y)) := by rw [sub_eq_add_neg, neg_add]
    _ = (x + (-z)) + (y + (-y)) := add_add_add_comm x y (-z) (-y)
    _ = (x - z) + 0 := by rw [← sub_eq_add_neg, add_neg_cancel]
    _ = x - z := add_zero (x - z)

theorem m76_sub_sub_sub_swap (x z w y : F) : (x - z) - (w - y) = (x + y) - (z + w) := by
  calc (x - z) - (w - y)
    _ = (x - z) + (-(w - y)) := sub_eq_add_neg (x - z) (w - y)
    _ = (x - z) + (y - w) := by rw [neg_sub]
    _ = (x + y) - (z + w) := sub_add_sub_comm x z y w

private theorem m76_sq_add_expand (a b : F) : sq (a + b) = (sq a + sq b) + (2 : F) * (a * b) := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (b * b + a * b) := by rw [mul_comm b a, add_comm (a * b) (b * b)]
    _ = (a * a + b * b) + (a * b + a * b) := add_add_add_comm (a * a) (a * b) (b * b) (a * b)
    _ = (a * a + b * b) + (2 : F) * (a * b) := by rw [← m76_two_mul (a * b)]

private theorem m76_sq_sub_expand (a b : F) : sq (a - b) = (sq a + sq b) - (2 : F) * (a * b) := by
  calc sq (a - b)
    _ = sq (a + (-b)) := by rw [sub_eq_add_neg]
    _ = (sq a + sq (-b)) + (2 : F) * (a * (-b)) := m76_sq_add_expand a (-b)
    _ = (sq a + sq b) + (-((2 : F) * (a * b))) := by rw [m76_sq_neg, mul_neg, mul_neg]
    _ = (sq a + sq b) - (2 : F) * (a * b) := (sub_eq_add_neg (sq a + sq b) ((2 : F) * (a * b))).symm

/-- **Elliptic Rotation / Beam-Splitter Bilinear Identity**:
    `sq (c * a - s * b) + sq (s * a + c * b) = (sq c + sq s) * (sq a + sq b)`. -/
private theorem m76_elliptic_bilinear_sum_sq (c s a b : F) :
    sq (c * a - s * b) + sq (s * a + c * b) = (sq c + sq s) * (sq a + sq b) := by
  have h1 : (c * a) * (s * b) = (c * s) * (a * b) := mul_mul_mul_comm c a s b
  have h2 : (s * a) * (c * b) = (c * s) * (a * b) := by
    rw [mul_mul_mul_comm s a c b, mul_comm s c]
  calc sq (c * a - s * b) + sq (s * a + c * b)
    _ = ((sq (c * a) + sq (s * b)) - (2 : F) * ((c * a) * (s * b))) +
        ((sq (s * a) + sq (c * b)) + (2 : F) * ((s * a) * (c * b))) := by
          rw [m76_sq_sub_expand, m76_sq_add_expand]
    _ = ((sq c * sq a + sq s * sq b) - (2 : F) * ((c * s) * (a * b))) +
        ((sq s * sq a + sq c * sq b) + (2 : F) * ((c * s) * (a * b))) := by
          rw [m76_sq_mul, m76_sq_mul, m76_sq_mul, m76_sq_mul, h1, h2]
    _ = (sq c * sq a + sq s * sq b) + (sq s * sq a + sq c * sq b) :=
          m76_sub_add_add_cancel _ _ _
    _ = (sq c * sq a + sq s * sq a) + (sq s * sq b + sq c * sq b) :=
          add_add_add_comm _ _ _ _
    _ = (sq c + sq s) * sq a + (sq c + sq s) * sq b := by
          rw [add_comm (sq s * sq b) (sq c * sq b), ← add_mul, ← add_mul]
    _ = (sq c + sq s) * (sq a + sq b) := (mul_add (sq c + sq s) (sq a) (sq b)).symm

/-- **Hyperbolic Lorentz / Bogoliubov Bilinear Difference-of-Squares Identity**:
    `sq (u * a + v * b) - sq (u * b + v * a) = (sq u - sq v) * (sq a - sq b)`. -/
private theorem m76_hyperbolic_bilinear_diff_sq (u v a b : F) :
    sq (u * a + v * b) - sq (u * b + v * a) = (sq u - sq v) * (sq a - sq b) := by
  have h1 : (u * a) * (v * b) = (u * v) * (a * b) := mul_mul_mul_comm u a v b
  have h2 : (u * b) * (v * a) = (u * v) * (a * b) := by
    rw [mul_mul_mul_comm u b v a, mul_comm b a]
  calc sq (u * a + v * b) - sq (u * b + v * a)
    _ = ((sq (u * a) + sq (v * b)) + (2 : F) * ((u * a) * (v * b))) -
        ((sq (u * b) + sq (v * a)) + (2 : F) * ((u * b) * (v * a))) := by
          rw [m76_sq_add_expand, m76_sq_add_expand]
    _ = ((sq u * sq a + sq v * sq b) + (2 : F) * ((u * v) * (a * b))) -
        ((sq u * sq b + sq v * sq a) + (2 : F) * ((u * v) * (a * b))) := by
          rw [m76_sq_mul, m76_sq_mul, m76_sq_mul, m76_sq_mul, h1, h2]
    _ = (sq u * sq a + sq v * sq b) - (sq u * sq b + sq v * sq a) :=
          m76_add_sub_add_cancel_right _ _ _
    _ = (sq u * sq a + sq v * sq b) - (sq v * sq a + sq u * sq b) := by
          rw [add_comm (sq u * sq b) (sq v * sq a)]
    _ = (sq u * sq a - sq v * sq a) - (sq u * sq b - sq v * sq b) :=
          (m76_sub_sub_sub_swap (sq u * sq a) (sq v * sq a) (sq u * sq b) (sq v * sq b)).symm
    _ = (sq u - sq v) * sq a - (sq u - sq v) * sq b := by rw [← sub_mul, ← sub_mul]
    _ = (sq u - sq v) * (sq a - sq b) := (mul_sub (sq u - sq v) (sq a) (sq b)).symm

/-! ### Part II: Order, Positivity & Exponentiation Helpers -/

private theorem m76_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m76_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem m76_sub_neg_of_lt {a b : F} (h : a < b) : a - b < 0 := by
  have h1 := OrderedField.add_lt_add_left h (-b)
  rw [add_comm (-b) a, ← sub_eq_add_neg, neg_add_cancel] at h1
  exact h1

private theorem m76_lt_of_sq_lt_sq_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a < sq b) : a < b := by
  have hdiff : (0 : F) < (b - a) * (b + a) := by
    rw [m76_diff_of_squares]
    exact sub_pos_of_lt hsq
  have hsum : (0 : F) < b + a := add_pos hb ha
  have hprod : (0 : F) < ((b - a) * (b + a)) * inv (b + a) :=
    OrderedField.mul_pos hdiff (inv_pos hsum)
  rw [mul_assoc, mul_inv_cancel (ne_of_gt hsum), mul_one] at hprod
  exact lt_of_sub_pos hprod

theorem m76_pow_one : ∀ K : Nat, m76_pow (1 : F) K = 1
  | 0 => rfl
  | k + 1 => by
    show m76_pow (1 : F) k * 1 = 1
    rw [mul_one, m76_pow_one k]

theorem m76_pow_pos {x : F} (hx : (0 : F) < x) : ∀ K : Nat, (0 : F) < m76_pow x K
  | 0 => OrderedField.zero_lt_one
  | k + 1 => OrderedField.mul_pos (m76_pow_pos hx k) hx

theorem m76_pow_mul_distrib (a b : F) : ∀ K : Nat,
    m76_pow (a * b) K = m76_pow a K * m76_pow b K
  | 0 => (one_mul (1 : F)).symm
  | k + 1 => by
    show m76_pow (a * b) k * (a * b) = (m76_pow a k * a) * (m76_pow b k * b)
    rw [m76_pow_mul_distrib a b k]
    exact mul_mul_mul_comm (m76_pow a k) (m76_pow b k) a b

theorem m76_sq_pow_eq_pow_two_mul (x : F) : ∀ K : Nat,
    sq (m76_pow x K) = m76_pow x (2 * K)
  | 0 => m76_sq_one
  | k + 1 => by
    calc sq (m76_pow x (k + 1))
      _ = sq (m76_pow x k * x) := rfl
      _ = sq (m76_pow x k) * sq x := m76_sq_mul (m76_pow x k) x
      _ = m76_pow x (2 * k) * (x * x) := by rw [m76_sq_pow_eq_pow_two_mul x k]; rfl
      _ = (m76_pow x (2 * k) * x) * x := (mul_assoc (m76_pow x (2 * k)) x x).symm
      _ = m76_pow x (2 * (k + 1)) := rfl

/-! ### Part III: Passive Static 2-Mode Scattering No-Go & SQUID Analog Black-Hole Event Horizon -/

/-- Passive static unitary 2-mode microwave beam-splitter (`SO(2)` directional coupler)
    with real transmission/reflection amplitudes `(c, s)` obeying `c^2 + s^2 = 1`. -/
structure m76_PassiveSplitter (F : Type u) [OrderedField F] where
  c : F
  s : F
  unitary : sq c + sq s = 1

/-- Output mode `a_out = c * a_in - s * b_in` of a passive static 2-mode splitter. -/
def m76_passive_out_a (S : m76_PassiveSplitter F) (a_in b_in : F) : F :=
  S.c * a_in - S.s * b_in

/-- Output mode `b_out = s * a_in + c * b_in` of a passive static 2-mode splitter. -/
def m76_passive_out_b (S : m76_PassiveSplitter F) (a_in b_in : F) : F :=
  S.s * a_in + S.c * b_in

/-- Total 2-mode quadratic wave occupation / energy `a^2 + b^2`. -/
def m76_two_mode_energy (a b : F) : F :=
  sq a + sq b

/-- `SO(2)` composition of two passive 2-mode splitters preserves `c_comp^2 + s_comp^2 = 1`. -/
theorem m76_passive_splitter_comp_unitary (S1 S2 : m76_PassiveSplitter F) :
    sq (S1.c * S2.c - S1.s * S2.s) + sq (S1.s * S2.c + S1.c * S2.s) = 1 := by
  rw [m76_elliptic_bilinear_sum_sq, S1.unitary, S2.unitary, one_mul]

/-- Uncorrelated zero-point vacuum fluctuations (`E_vac` per mode) pass through any passive
    static unitary splitter completely unchanged (`c^2 * E_vac + s^2 * E_vac = E_vac`). -/
theorem m76_passive_splitter_vacuum_mode_invariance (S : m76_PassiveSplitter F) (E_vac : F) :
    sq S.c * E_vac + sq S.s * E_vac = E_vac ∧
    sq S.s * E_vac + sq S.c * E_vac = E_vac := by
  have h1 : sq S.c * E_vac + sq S.s * E_vac = E_vac := by
    rw [← add_mul, S.unitary, one_mul]
  have h2 : sq S.s * E_vac + sq S.c * E_vac = E_vac := by
    rw [add_comm (sq S.s * E_vac) (sq S.c * E_vac), h1]
  exact ⟨h1, h2⟩

/-- **Flagship Theorem 1 (`invented_m76_static_passive_scattering_no_photon_creation_nogo`)**:
    For ANY passive static unitary 2-mode splitter `a_out = c * a_in - s * b_in`,
    `b_out = s * a_in + c * b_in` (`sq c + sq s = 1`):
    1. Total 2-mode wave occupation/energy is strictly conserved (`sq a_out + sq b_out = sq a_in + sq b_in`),
    2. Zero classical input `(0, 0)` yields strictly zero output energy,
    3. Uncorrelated ground-state zero-point vacuum inputs (`E_vac` per mode) experience **ZERO**
       spontaneous photon creation (`(sq c * E_vac + sq s * E_vac) - E_vac = 0`)! -/
theorem invented_m76_static_passive_scattering_no_photon_creation_nogo
    (S : m76_PassiveSplitter F) (a_in b_in E_vac : F) :
    sq (m76_passive_out_a S a_in b_in) + sq (m76_passive_out_b S a_in b_in) =
      sq a_in + sq b_in ∧
    sq (m76_passive_out_a S 0 0) + sq (m76_passive_out_b S 0 0) = 0 ∧
    (sq S.c * E_vac + sq S.s * E_vac) - E_vac = 0 := by
  have h_cons : sq (m76_passive_out_a S a_in b_in) + sq (m76_passive_out_b S a_in b_in) =
      sq a_in + sq b_in := by
    unfold m76_passive_out_a m76_passive_out_b
    rw [m76_elliptic_bilinear_sum_sq, S.unitary, one_mul]
  have h_zero : sq (m76_passive_out_a S 0 0) + sq (m76_passive_out_b S 0 0) = 0 := by
    unfold m76_passive_out_a m76_passive_out_b
    rw [m76_elliptic_bilinear_sum_sq, S.unitary, one_mul, m76_sq_zero, add_zero]
  have h_vac : (sq S.c * E_vac + sq S.s * E_vac) - E_vac = 0 := by
    rw [(m76_passive_splitter_vacuum_mode_invariance S E_vac).1, sub_self]
  exact ⟨h_cons, h_zero, h_vac⟩

/-- Flux-biased superconducting `SQUID` array transmission-line profile carrying a moving
    flux-bias pulse at speed `v_h > 0` across an **Analog Black-Hole Event Horizon**:
    - Exterior region (`x > x_H`): low SQUID inductance, superluminal local phase speed `c_ext > v_h`,
    - Horizon point (`x = x_H`): exact critical matching `c_horizon = v_h`,
    - Interior region (`x < x_H`): high flux-biased SQUID inductance, subluminal `0 < c_int < v_h`. -/
structure m76_SquidHorizonProfile (F : Type u) [OrderedField F] where
  v_h : F
  c_ext : F
  c_int : F
  c_horizon : F
  dx_H : F
  hbar_coeff : F
  hv_pos : (0 : F) < v_h
  hc_int_pos : (0 : F) < c_int
  h_subluminal_int : c_int < v_h
  h_superluminal_ext : v_h < c_ext
  h_horizon_match : c_horizon = v_h
  hdx_pos : (0 : F) < dx_H
  hhbar_pos : (0 : F) < hbar_coeff

/-- Co-moving right-propagating wave velocity `v_rel = c_local - v_h` in the moving pulse frame. -/
def m76_comoving_wave_speed (c_local v_h : F) : F :=
  c_local - v_h

/-- Discrete centered surface-gravity gradient `kappa_H = (c_ext - c_int) / (2 * dx_H)` across `x_H ± dx_H`. -/
def m76_surface_gravity (P : m76_SquidHorizonProfile F) : F :=
  (P.c_ext - P.c_int) / ((2 : F) * P.dx_H)

/-- Analog Hawking temperature energy scale `k_B T_H = (ℏ / 2π) * kappa_H = hbar_coeff * kappa_H`. -/
def m76_hawking_temperature_energy (P : m76_SquidHorizonProfile F) : F :=
  P.hbar_coeff * m76_surface_gravity P

/-- Circuit-to-metric bridge on a superconducting `SQUID` transmission line (`c^2 = 1 / (L_J(Φ) * C_0)`):
    increasing local Josephson inductance (`0 < L_ext < L_int`, `0 < C_0`) strictly lowers the
    local microwave phase speed (`c_int < c_ext`). -/
theorem m76_squid_inductance_modulation_wave_speed_inversion
    {L_ext L_int C_0 c_ext c_int : F}
    (hL_ext : (0 : F) < L_ext) (hL_lt : L_ext < L_int) (hC : (0 : F) < C_0)
    (hc_ext : (0 : F) < c_ext) (hc_int : (0 : F) < c_int)
    (h_disp_ext : sq c_ext * (L_ext * C_0) = 1)
    (h_disp_int : sq c_int * (L_int * C_0) = 1) :
    c_int < c_ext := by
  have hLC_lt : L_ext * C_0 < L_int * C_0 := mul_lt_mul_of_pos_right hL_lt hC
  have hsq_int_pos : (0 : F) < sq c_int := sq_pos_of_ne_zero (ne_of_gt hc_int)
  have h_prod_lt : sq c_int * (L_ext * C_0) < sq c_ext * (L_ext * C_0) := by
    calc sq c_int * (L_ext * C_0)
      _ < sq c_int * (L_int * C_0) := mul_lt_mul_of_pos_left hLC_lt hsq_int_pos
      _ = 1 := h_disp_int
      _ = sq c_ext * (L_ext * C_0) := h_disp_ext.symm
  have hLC_pos : (0 : F) < L_ext * C_0 := OrderedField.mul_pos hL_ext hC
  have hsq_lt : sq c_int < sq c_ext := by
    have hm := mul_lt_mul_of_pos_right h_prod_lt (inv_pos hLC_pos)
    rw [mul_assoc (sq c_int) (L_ext * C_0) (inv (L_ext * C_0)),
        mul_assoc (sq c_ext) (L_ext * C_0) (inv (L_ext * C_0)),
        mul_inv_cancel (ne_of_gt hLC_pos), mul_one, mul_one] at hm
    exact hm
  exact m76_lt_of_sq_lt_sq_pos hc_int hc_ext hsq_lt

/-- Right at the analog event horizon `c_line(x_H) = v_h`, co-moving right-going waves freeze (`v_rel = 0`). -/
theorem m76_squid_horizon_standstill_zero_velocity (P : m76_SquidHorizonProfile F) :
    m76_comoving_wave_speed P.c_horizon P.v_h = 0 := by
  unfold m76_comoving_wave_speed
  rw [P.h_horizon_match, sub_self]

/-- Strict wave-speed drop across the analog event horizon (`0 < c_ext - c_int`). -/
theorem m76_squid_horizon_velocity_jump_pos (P : m76_SquidHorizonProfile F) :
    (0 : F) < P.c_ext - P.c_int :=
  sub_pos_of_lt (OrderedField.lt_trans P.h_subluminal_int P.h_superluminal_ext)

/-- **Flagship Theorem 2 (`invented_m76_squid_transmission_line_analog_black_hole_event_horizon`)**:
    On a flux-biased `SQUID` transmission line where a bias pulse moves at speed `v_h > 0` while
    `c_line(x)` crosses from exterior `c_ext > v_h` to interior `0 < c_int < v_h` through
    `c_horizon = v_h`:
    1. Co-moving right-going interior waves have strictly negative co-moving velocity
       `c_int - v_h < 0` (trapped inside the horizon), horizon waves freeze (`c_horizon - v_h = 0`),
       and exterior waves escape freely (`0 < c_ext - v_h`),
    2. Discrete surface gravity `kappa_H = (c_ext - c_int) / (2 * dx_H) > 0` and analog Hawking
       temperature scale `k_B T_Hawking = hbar_coeff * kappa_H > 0` are strictly positive! -/
theorem invented_m76_squid_transmission_line_analog_black_hole_event_horizon
    (P : m76_SquidHorizonProfile F) :
    m76_comoving_wave_speed P.c_int P.v_h < 0 ∧
    m76_comoving_wave_speed P.c_horizon P.v_h = 0 ∧
    (0 : F) < m76_comoving_wave_speed P.c_ext P.v_h ∧
    (0 : F) < m76_surface_gravity P ∧
    (0 : F) < m76_hawking_temperature_energy P := by
  have h_int : m76_comoving_wave_speed P.c_int P.v_h < 0 :=
    m76_sub_neg_of_lt P.h_subluminal_int
  have h_hor : m76_comoving_wave_speed P.c_horizon P.v_h = 0 :=
    m76_squid_horizon_standstill_zero_velocity P
  have h_ext : (0 : F) < m76_comoving_wave_speed P.c_ext P.v_h :=
    sub_pos_of_lt P.h_superluminal_ext
  have h_denom : (0 : F) < (2 : F) * P.dx_H :=
    OrderedField.mul_pos two_pos P.hdx_pos
  have h_kappa : (0 : F) < m76_surface_gravity P :=
    div_pos (m76_squid_horizon_velocity_jump_pos P) h_denom
  have h_temp : (0 : F) < m76_hawking_temperature_energy P :=
    OrderedField.mul_pos P.hhbar_pos h_kappa
  exact ⟨h_int, h_hor, h_ext, h_kappa, h_temp⟩

/-! ### Part IV: `SU(1, 1)` Bogoliubov Symplectic Group, Dynamical Casimir Twin Photons & Manley–Rowe -/

/-- Two-mode `SU(1, 1)` Bogoliubov transformation `(u, v)` governing Dynamical Casimir boundary
    modulation, Josephson Parametric Amplifiers (`JPA`), and analog Hawking pair creation,
    preserving canonical bosonic commutation relations via `u^2 - v^2 = 1`. -/
structure m76_BogoliubovSU11 (F : Type u) [OrderedField F] where
  u : F
  v : F
  symplectic : sq u - sq v = 1

theorem m76_bogoliubov_ext {A B : m76_BogoliubovSU11 F} (hu : A.u = B.u) (hv : A.v = B.v) :
    A = B := by
  cases A with
  | mk au av _ =>
    cases B with
    | mk bu bv _ =>
      cases hu
      cases hv
      rfl

/-- Identity element `(1, 0)` of the real `SU(1, 1)` Bogoliubov group. -/
def m76_bogoliubov_id : m76_BogoliubovSU11 F :=
  ⟨1, 0, by rw [m76_sq_one, m76_sq_zero, sub_zero]⟩

theorem m76_bogoliubov_comp_symplectic (B1 B2 : m76_BogoliubovSU11 F) :
    sq (B1.u * B2.u + B1.v * B2.v) - sq (B1.u * B2.v + B1.v * B2.u) = 1 := by
  rw [m76_hyperbolic_bilinear_diff_sq, B1.symplectic, B2.symplectic, one_mul]

/-- Exact `SU(1, 1)` group multiplication `(u1, v1) ∘ (u2, v2) = (u1*u2 + v1*v2, u1*v2 + v1*u2)`. -/
def m76_bogoliubov_comp (B1 B2 : m76_BogoliubovSU11 F) : m76_BogoliubovSU11 F :=
  ⟨B1.u * B2.u + B1.v * B2.v, B1.u * B2.v + B1.v * B2.u, m76_bogoliubov_comp_symplectic B1 B2⟩

theorem m76_bogoliubov_inv_symplectic (B : m76_BogoliubovSU11 F) :
    sq B.u - sq (-B.v) = 1 := by
  rw [m76_sq_neg, B.symplectic]

/-- Exact `SU(1, 1)` inverse Bogoliubov transformation `(u, -v)` (anti-squeezing pump phase `π`). -/
def m76_bogoliubov_inv (B : m76_BogoliubovSU11 F) : m76_BogoliubovSU11 F :=
  ⟨B.u, -B.v, m76_bogoliubov_inv_symplectic B⟩

/-- Signal / outgoing Hawking mode Bogoliubov output `a_out = u * a_in + v * b_in`. -/
def m76_bogo_out_a (B : m76_BogoliubovSU11 F) (a_in b_in : F) : F :=
  B.u * a_in + B.v * b_in

/-- Idler / trapped interior Hawking partner mode Bogoliubov output `b_out = v * a_in + u * b_in`. -/
def m76_bogo_out_b (B : m76_BogoliubovSU11 F) (a_in b_in : F) : F :=
  B.v * a_in + B.u * b_in

/-- Reversing the pump phase `(u, -v)` exactly un-squeezes `(a_out, b_out)` back to `(a_in, b_in)`. -/
theorem m76_bogoliubov_action_left_inverse (B : m76_BogoliubovSU11 F) (a_in b_in : F) :
    m76_bogo_out_a (m76_bogoliubov_inv B) (m76_bogo_out_a B a_in b_in) (m76_bogo_out_b B a_in b_in) = a_in ∧
    m76_bogo_out_b (m76_bogoliubov_inv B) (m76_bogo_out_a B a_in b_in) (m76_bogo_out_b B a_in b_in) = b_in := by
  unfold m76_bogo_out_a m76_bogo_out_b m76_bogoliubov_inv
  have ha : B.u * (B.u * a_in + B.v * b_in) + (-B.v) * (B.v * a_in + B.u * b_in) = a_in := by
    calc B.u * (B.u * a_in + B.v * b_in) + (-B.v) * (B.v * a_in + B.u * b_in)
      _ = (sq B.u * a_in + (B.u * B.v) * b_in) + (-(sq B.v * a_in + (B.v * B.u) * b_in)) := by
            unfold sq
            rw [neg_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      _ = (sq B.u * a_in + (B.u * B.v) * b_in) - (sq B.v * a_in + (B.u * B.v) * b_in) := by
            rw [mul_comm B.v B.u, ← sub_eq_add_neg]
      _ = sq B.u * a_in - sq B.v * a_in := m76_add_sub_add_cancel_right _ _ _
      _ = (sq B.u - sq B.v) * a_in := (sub_mul (sq B.u) (sq B.v) a_in).symm
      _ = a_in := by rw [B.symplectic, one_mul]
  have hb : (-B.v) * (B.u * a_in + B.v * b_in) + B.u * (B.v * a_in + B.u * b_in) = b_in := by
    calc (-B.v) * (B.u * a_in + B.v * b_in) + B.u * (B.v * a_in + B.u * b_in)
      _ = B.u * (B.v * a_in + B.u * b_in) + (-B.v) * (B.u * a_in + B.v * b_in) := add_comm _ _
      _ = ((B.u * B.v) * a_in + sq B.u * b_in) - ((B.v * B.u) * a_in + sq B.v * b_in) := by
            unfold sq
            rw [neg_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
                ← sub_eq_add_neg]
      _ = (sq B.u * b_in + (B.u * B.v) * a_in) - (sq B.v * b_in + (B.u * B.v) * a_in) := by
            rw [mul_comm B.v B.u, add_comm ((B.u * B.v) * a_in) (sq B.u * b_in),
                add_comm ((B.u * B.v) * a_in) (sq B.v * b_in)]
      _ = sq B.u * b_in - sq B.v * b_in := m76_add_sub_add_cancel_right _ _ _
      _ = (sq B.u - sq B.v) * b_in := (sub_mul (sq B.u) (sq B.v) b_in).symm
      _ = b_in := by rw [B.symplectic, one_mul]
  exact ⟨ha, hb⟩

theorem m76_bogoliubov_sq_u_eq_one_add_sq_v (B : m76_BogoliubovSU11 F) :
    sq B.u = 1 + sq B.v := by
  calc sq B.u
    _ = (sq B.u - sq B.v) + sq B.v := (sub_add_cancel (sq B.u) (sq B.v)).symm
    _ = 1 + sq B.v := by rw [B.symplectic]

theorem m76_bogoliubov_gain_gt_one_of_v_ne_zero (B : m76_BogoliubovSU11 F) (hv : B.v ≠ 0) :
    (1 : F) < sq B.u := by
  apply lt_of_sub_pos
  rw [m76_bogoliubov_sq_u_eq_one_add_sq_v B, add_comm (1 : F) (sq B.v), add_sub_cancel]
  exact sq_pos_of_ne_zero hv

theorem m76_bogoliubov_u_gt_one_of_pos (B : m76_BogoliubovSU11 F)
    (hu : (0 : F) < B.u) (hv : (0 : F) < B.v) :
    (1 : F) < B.u := by
  have hsq : sq (1 : F) < sq B.u := by
    rw [m76_sq_one]
    exact m76_bogoliubov_gain_gt_one_of_v_ne_zero B (ne_of_gt hv)
  exact m76_lt_of_sq_lt_sq_pos OrderedField.zero_lt_one hu hsq

/-- **Flagship Theorem 3 (`invented_m76_su11_bogoliubov_symplectic_group_closure_and_inverse`)**:
    For the 2-mode Dynamical Casimir / `JPA` Bogoliubov group `m76_BogoliubovSU11 F` (`sq u - sq v = 1`):
    1. Exact `SU(1, 1)` group multiplication closure: `(u1*u2 + v1*v2, u1*v2 + v1*u2)` satisfies
       `sq u_comp - sq v_comp = 1`,
    2. Exact two-sided inverse `(u, -v)` satisfies `sq u - sq (-v) = 1`, `(u, -v) ∘ (u, v) = (1, 0)`,
       and `(u, v) ∘ (u, -v) = (1, 0)`,
    3. Unconditional Bogoliubov gain bound `(1 : F) ≤ sq u`! -/
theorem invented_m76_su11_bogoliubov_symplectic_group_closure_and_inverse
    (B B1 B2 : m76_BogoliubovSU11 F) :
    sq (m76_bogoliubov_comp B1 B2).u - sq (m76_bogoliubov_comp B1 B2).v = 1 ∧
    sq (m76_bogoliubov_inv B).u - sq (m76_bogoliubov_inv B).v = 1 ∧
    m76_bogoliubov_comp (m76_bogoliubov_inv B) B = m76_bogoliubov_id ∧
    m76_bogoliubov_comp B (m76_bogoliubov_inv B) = m76_bogoliubov_id ∧
    (1 : F) ≤ sq B.u := by
  have h_left : m76_bogoliubov_comp (m76_bogoliubov_inv B) B = m76_bogoliubov_id := by
    apply m76_bogoliubov_ext
    · show B.u * B.u + (-B.v) * B.v = 1
      rw [neg_mul, ← sub_eq_add_neg]
      exact B.symplectic
    · show B.u * B.v + (-B.v) * B.u = 0
      rw [neg_mul, mul_comm B.v B.u, add_neg_cancel]
  have h_right : m76_bogoliubov_comp B (m76_bogoliubov_inv B) = m76_bogoliubov_id := by
    apply m76_bogoliubov_ext
    · show B.u * B.u + B.v * (-B.v) = 1
      rw [mul_neg, ← sub_eq_add_neg]
      exact B.symplectic
    · show B.u * (-B.v) + B.v * B.u = 0
      rw [mul_neg, mul_comm B.v B.u, neg_add_cancel]
  have h_ge : (1 : F) ≤ sq B.u := by
    apply hyst_sub_nonneg_iff.mp
    rw [m76_bogoliubov_sq_u_eq_one_add_sq_v B, add_comm (1 : F) (sq B.v), add_sub_cancel]
    exact sq_nonneg B.v
  exact ⟨(m76_bogoliubov_comp B1 B2).symplectic,
         (m76_bogoliubov_inv B).symplectic,
         h_left, h_right, h_ge⟩

/-- Ground-state quantum zero-point vacuum energy `E_vac = hbar_w / 2` per harmonic mode. -/
def m76_vacuum_zero_point_energy (hbar_w : F) : F :=
  hbar_w / 2

/-- Output mean energy per mode `(u^2 + v^2) * (hbar_w / 2)` driven from uncorrelated vacuum inputs. -/
def m76_casimir_mode_output_energy (B : m76_BogoliubovSU11 F) (hbar_w : F) : F :=
  (sq B.u + sq B.v) * m76_vacuum_zero_point_energy hbar_w

/-- Created real Dynamical Casimir / Hawking microwave photon count `2 * v^2` across the twin pair
    (equivalently `2 * v^2` half-quantum zero-point units per mode). -/
def m76_created_twin_photon_total (B : m76_BogoliubovSU11 F) : F :=
  (2 : F) * sq B.v

/-- **Flagship Theorem 4 (`invented_m76_dynamical_casimir_spontaneous_twin_photon_creation_from_vacuum`)**:
    Under active Bogoliubov squeezing (`sq u - sq v = 1`, `v ≠ 0`) acting on ground-state zero-point
    vacuum fluctuations (`E_vac = hbar_w / 2 > 0` per uncorrelated mode):
    1. Output mean energy per mode satisfies
       `(sq u + sq v) * (hbar_w / 2) = (1 + 2 * sq v) * (hbar_w / 2) = hbar_w / 2 + sq v * hbar_w`,
    2. Strict vacuum photon creation holds: `(0 : F) < 2 * sq v` and
       `hbar_w / 2 < (sq u + sq v) * (hbar_w / 2)`! -/
theorem invented_m76_dynamical_casimir_spontaneous_twin_photon_creation_from_vacuum
    (B : m76_BogoliubovSU11 F) {hbar_w : F} (hv : B.v ≠ 0) (hw : (0 : F) < hbar_w) :
    m76_casimir_mode_output_energy B hbar_w = (1 + (2 : F) * sq B.v) * (hbar_w / 2) ∧
    (1 + (2 : F) * sq B.v) * (hbar_w / 2) = hbar_w / 2 + sq B.v * hbar_w ∧
    (0 : F) < m76_created_twin_photon_total B ∧
    hbar_w / 2 < m76_casimir_mode_output_energy B hbar_w := by
  have h_sum_sq : sq B.u + sq B.v = 1 + (2 : F) * sq B.v := by
    rw [m76_bogoliubov_sq_u_eq_one_add_sq_v B, add_assoc, ← m76_two_mul (sq B.v)]
  have h_eq1 : m76_casimir_mode_output_energy B hbar_w =
      (1 + (2 : F) * sq B.v) * (hbar_w / 2) := by
    unfold m76_casimir_mode_output_energy m76_vacuum_zero_point_energy
    rw [h_sum_sq]
  have h_eq2 : (1 + (2 : F) * sq B.v) * (hbar_w / 2) = hbar_w / 2 + sq B.v * hbar_w := by
    calc (1 + (2 : F) * sq B.v) * (hbar_w / 2)
      _ = (1 : F) * (hbar_w / 2) + ((2 : F) * sq B.v) * (hbar_w / 2) := add_mul _ _ _
      _ = hbar_w / 2 + sq B.v * ((2 : F) * (hbar_w / 2)) := by
            rw [one_mul, mul_comm (2 : F) (sq B.v), mul_assoc]
      _ = hbar_w / 2 + sq B.v * hbar_w := by rw [mul_div_cancel_left hbar_w two_ne_zero]
  have h_sqv_pos : (0 : F) < sq B.v := sq_pos_of_ne_zero hv
  have h_twin_pos : (0 : F) < m76_created_twin_photon_total B :=
    OrderedField.mul_pos two_pos h_sqv_pos
  have h_gt_vac : hbar_w / 2 < m76_casimir_mode_output_energy B hbar_w := by
    apply lt_of_sub_pos
    rw [h_eq1, h_eq2, add_comm (hbar_w / 2) (sq B.v * hbar_w), add_sub_cancel]
    exact OrderedField.mul_pos h_sqv_pos hw
  exact ⟨h_eq1, h_eq2, h_twin_pos, h_gt_vac⟩

/-- Manley–Rowe mode-occupation difference invariant `N_a - N_b = a^2 - b^2`. -/
def m76_manley_rowe_diff (a b : F) : F :=
  sq a - sq b

/-- **Flagship Theorem 5 (`invented_m76_manley_rowe_twin_photon_difference_number_conservation`)**:
    From `sq u - sq v = 1` alone, for **EVERY** arbitrary classical or quantum-quadrature input
    state `(a_in, b_in)`:
    1. Exact Manley–Rowe difference conservation: `sq a_out - sq b_out = sq a_in - sq b_in`,
    2. Exact `1 : 1` twin creation/annihilation parity: `sq a_out - sq a_in = sq b_out - sq b_in`,
    3. Balanced-input symmetry: `sq a_in = sq b_in → sq a_out = sq b_out`! -/
theorem invented_m76_manley_rowe_twin_photon_difference_number_conservation
    (B : m76_BogoliubovSU11 F) (a_in b_in : F) :
    sq (m76_bogo_out_a B a_in b_in) - sq (m76_bogo_out_b B a_in b_in) = sq a_in - sq b_in ∧
    sq (m76_bogo_out_a B a_in b_in) - sq a_in = sq (m76_bogo_out_b B a_in b_in) - sq b_in ∧
    (sq a_in = sq b_in → sq (m76_bogo_out_a B a_in b_in) = sq (m76_bogo_out_b B a_in b_in)) := by
  have h_mr : sq (m76_bogo_out_a B a_in b_in) - sq (m76_bogo_out_b B a_in b_in) =
      sq a_in - sq b_in := by
    unfold m76_bogo_out_a m76_bogo_out_b
    rw [add_comm (B.v * a_in) (B.u * b_in), m76_hyperbolic_bilinear_diff_sq,
        B.symplectic, one_mul]
  have h_pair : sq (m76_bogo_out_a B a_in b_in) - sq a_in =
      sq (m76_bogo_out_b B a_in b_in) - sq b_in := by
    apply sub_eq_zero_iff.mp
    rw [m76_sub_sub_sub_swap, add_comm (sq a_in) (sq (m76_bogo_out_b B a_in b_in)),
        ← m76_sub_sub_sub_swap, h_mr, sub_self]
  have h_bal : sq a_in = sq b_in →
      sq (m76_bogo_out_a B a_in b_in) = sq (m76_bogo_out_b B a_in b_in) := by
    intro h_eq
    apply sub_eq_zero_iff.mp
    rw [h_mr, h_eq, sub_self]
  exact ⟨h_mr, h_pair, h_bal⟩

/-! ### Part V: Two-Mode EPR Sub-Vacuum Squeezing, Pump First Law, Caves Limit & Hawking Entanglement -/

/-- Collective EPR difference quadrature `X_minus = a - b`. -/
def m76_epr_diff_quad (a b : F) : F :=
  a - b

/-- Collective EPR sum quadrature `X_plus = a + b`. -/
def m76_epr_sum_quad (a b : F) : F :=
  a + b

/-- Output variance `(u - v)^2 * Var_vac` of the squeezed collective EPR difference quadrature `X_minus`
    normalized to input two-mode collective vacuum noise `Var_vac`. -/
def m76_squeezed_diff_variance (B : m76_BogoliubovSU11 F) (Var_vac : F) : F :=
  sq (B.u - B.v) * Var_vac

/-- Output variance `(u + v)^2 * Var_vac` of the anti-squeezed collective EPR sum quadrature `X_plus`
    normalized to input two-mode collective vacuum noise `Var_vac`. -/
def m76_antisqueezed_sum_variance (B : m76_BogoliubovSU11 F) (Var_vac : F) : F :=
  sq (B.u + B.v) * Var_vac

/-- Collective EPR quadratures `X_minus` and `X_plus` diagonalize the 2-mode Bogoliubov map into
    decoupled real squeeze/anti-squeeze eigenmodes `(u - v)` and `(u + v)`. -/
theorem m76_epr_quadrature_eigenmode_decoupling (B : m76_BogoliubovSU11 F) (a_in b_in : F) :
    m76_epr_diff_quad (m76_bogo_out_a B a_in b_in) (m76_bogo_out_b B a_in b_in) =
      (B.u - B.v) * m76_epr_diff_quad a_in b_in ∧
    m76_epr_sum_quad (m76_bogo_out_a B a_in b_in) (m76_bogo_out_b B a_in b_in) =
      (B.u + B.v) * m76_epr_sum_quad a_in b_in := by
  unfold m76_epr_diff_quad m76_epr_sum_quad m76_bogo_out_a m76_bogo_out_b
  have h_minus : (B.u * a_in + B.v * b_in) - (B.v * a_in + B.u * b_in) =
      (B.u - B.v) * (a_in - b_in) := by
    calc (B.u * a_in + B.v * b_in) - (B.v * a_in + B.u * b_in)
      _ = (B.u * a_in - B.v * a_in) - (B.u * b_in - B.v * b_in) :=
            (m76_sub_sub_sub_swap (B.u * a_in) (B.v * a_in) (B.u * b_in) (B.v * b_in)).symm
      _ = (B.u - B.v) * a_in - (B.u - B.v) * b_in := by rw [← sub_mul, ← sub_mul]
      _ = (B.u - B.v) * (a_in - b_in) := (mul_sub (B.u - B.v) a_in b_in).symm
  have h_plus : (B.u * a_in + B.v * b_in) + (B.v * a_in + B.u * b_in) =
      (B.u + B.v) * (a_in + b_in) := by
    calc (B.u * a_in + B.v * b_in) + (B.v * a_in + B.u * b_in)
      _ = (B.u * a_in + B.v * a_in) + (B.v * b_in + B.u * b_in) := add_add_add_comm _ _ _ _
      _ = (B.u + B.v) * a_in + (B.u + B.v) * b_in := by
            rw [add_comm (B.v * b_in) (B.u * b_in), ← add_mul, ← add_mul]
      _ = (B.u + B.v) * (a_in + b_in) := (mul_add (B.u + B.v) a_in b_in).symm
  exact ⟨h_minus, h_plus⟩

/-- Symplectic reciprocity `(u - v) * (u + v) = 1` of the conjugate EPR squeeze eigenvalues. -/
theorem m76_bogoliubov_squeeze_factor_recip (B : m76_BogoliubovSU11 F) :
    (B.u - B.v) * (B.u + B.v) = 1 := by
  rw [m76_diff_of_squares, B.symplectic]

/-- For `u > 0, v > 0`, `1 < u + v`, `u - v = 1 / (u + v)`, and `0 < u - v < 1`. -/
theorem m76_bogoliubov_squeeze_factor_bounds (B : m76_BogoliubovSU11 F)
    (hu : (0 : F) < B.u) (hv : (0 : F) < B.v) :
    (1 : F) < B.u + B.v ∧
    B.u - B.v = (1 : F) / (B.u + B.v) ∧
    (0 : F) < B.u - B.v ∧
    B.u - B.v < 1 := by
  have hu_gt1 : (1 : F) < B.u := m76_bogoliubov_u_gt_one_of_pos B hu hv
  have h_upv_gt1 : (1 : F) < B.u + B.v := by
    have h1 : B.u + 0 < B.u + B.v := OrderedField.add_lt_add_left hv B.u
    rw [add_zero] at h1
    exact OrderedField.lt_trans hu_gt1 h1
  have h_upv_pos : (0 : F) < B.u + B.v :=
    OrderedField.lt_trans OrderedField.zero_lt_one h_upv_gt1
  have h_recip_eq : B.u - B.v = (1 : F) / (B.u + B.v) := by
    apply (eq_div_iff_mul_eq (ne_of_gt h_upv_pos)).mpr
    rw [mul_comm]
    exact m76_bogoliubov_squeeze_factor_recip B
  have h_umv_pos : (0 : F) < B.u - B.v := by
    rw [h_recip_eq]
    exact div_pos OrderedField.zero_lt_one h_upv_pos
  have h_umv_lt1 : B.u - B.v < 1 := by
    have hm := mul_lt_mul_of_pos_left h_upv_gt1 h_umv_pos
    rw [mul_one, m76_bogoliubov_squeeze_factor_recip B] at hm
    exact hm
  exact ⟨h_upv_gt1, h_recip_eq, h_umv_pos, h_umv_lt1⟩

/-- **Flagship Theorem 6 (`invented_m76_two_mode_epr_quadrature_squeezing_below_vacuum_floor`)**:
    For collective EPR quadratures `X_minus = a_out - b_out` and `X_plus = a_out + b_out` under
    active Bogoliubov squeezing (`sq u - sq v = 1`, `0 < u`, `0 < v`, `0 < Var_vac`):
    1. Exact eigenmode decoupling: `X_minus = (u - v) * (a_in - b_in)` and
       `X_plus = (u + v) * (a_in + b_in)`,
    2. Strict sub-unity contraction: `1 < u + v`, `u - v = 1 / (u + v)`, `0 < u - v < 1`, so
       squeezed variance **`Var(X_minus) = sq (u - v) * Var_vac < Var_vac` drops STRICTLY BELOW
       the standard vacuum quantum noise floor**,
    3. **Exact Heisenberg Minimum-Uncertainty Product Invariance**:
       `Var(X_minus) * Var(X_plus) = sq ((u - v) * (u + v)) * sq Var_vac = sq Var_vac`! -/
theorem invented_m76_two_mode_epr_quadrature_squeezing_below_vacuum_floor
    (B : m76_BogoliubovSU11 F) (a_in b_in : F) {Var_vac : F}
    (hu : (0 : F) < B.u) (hv : (0 : F) < B.v) (hvac : (0 : F) < Var_vac) :
    m76_epr_diff_quad (m76_bogo_out_a B a_in b_in) (m76_bogo_out_b B a_in b_in) =
      (B.u - B.v) * m76_epr_diff_quad a_in b_in ∧
    m76_epr_sum_quad (m76_bogo_out_a B a_in b_in) (m76_bogo_out_b B a_in b_in) =
      (B.u + B.v) * m76_epr_sum_quad a_in b_in ∧
    B.u - B.v = (1 : F) / (B.u + B.v) ∧
    (0 : F) < B.u - B.v ∧
    B.u - B.v < 1 ∧
    m76_squeezed_diff_variance B Var_vac < Var_vac ∧
    m76_squeezed_diff_variance B Var_vac * m76_antisqueezed_sum_variance B Var_vac =
      sq ((B.u - B.v) * (B.u + B.v)) * sq Var_vac ∧
    m76_squeezed_diff_variance B Var_vac * m76_antisqueezed_sum_variance B Var_vac =
      sq Var_vac := by
  have h_dec := m76_epr_quadrature_eigenmode_decoupling B a_in b_in
  have h_bds := m76_bogoliubov_squeeze_factor_bounds B hu hv
  have h_sq_lt1 : sq (B.u - B.v) < 1 := by
    have h1 : (B.u - B.v) * (B.u - B.v) < (B.u - B.v) * 1 :=
      mul_lt_mul_of_pos_left h_bds.2.2.2 h_bds.2.2.1
    rw [mul_one] at h1
    exact OrderedField.lt_trans h1 h_bds.2.2.2
  have h_sub_vac : m76_squeezed_diff_variance B Var_vac < Var_vac := by
    unfold m76_squeezed_diff_variance
    have hm := mul_lt_mul_of_pos_right h_sq_lt1 hvac
    rw [one_mul] at hm
    exact hm
  have h_heis_form :
      m76_squeezed_diff_variance B Var_vac * m76_antisqueezed_sum_variance B Var_vac =
        sq ((B.u - B.v) * (B.u + B.v)) * sq Var_vac := by
    unfold m76_squeezed_diff_variance m76_antisqueezed_sum_variance
    calc (sq (B.u - B.v) * Var_vac) * (sq (B.u + B.v) * Var_vac)
      _ = (sq (B.u - B.v) * sq (B.u + B.v)) * (Var_vac * Var_vac) :=
            mul_mul_mul_comm _ _ _ _
      _ = sq ((B.u - B.v) * (B.u + B.v)) * sq Var_vac := by
            rw [← m76_sq_mul]; rfl
  have h_heis_inv :
      m76_squeezed_diff_variance B Var_vac * m76_antisqueezed_sum_variance B Var_vac =
        sq Var_vac := by
    rw [h_heis_form, m76_bogoliubov_squeeze_factor_recip B, m76_sq_one, one_mul]
  exact ⟨h_dec.1, h_dec.2, h_bds.2.1, h_bds.2.2.1, h_bds.2.2.2, h_sub_vac, h_heis_form, h_heis_inv⟩

/-- Total initial 2-mode zero-point vacuum energy `2 * (hbar_w / 2)`. -/
def m76_total_two_mode_vacuum_energy (hbar_w : F) : F :=
  (2 : F) * m76_vacuum_zero_point_energy hbar_w

/-- Total output 2-mode microwave energy `2 * ((u^2 + v^2) * (hbar_w / 2))` after parametric pumping. -/
def m76_total_two_mode_output_energy (B : m76_BogoliubovSU11 F) (hbar_w : F) : F :=
  (2 : F) * m76_casimir_mode_output_energy B hbar_w

/-- Net created 2-mode Dynamical Casimir / Hawking photon energy `ΔE_photons = (2 * v^2) * hbar_w`. -/
def m76_casimir_excess_photon_energy (B : m76_BogoliubovSU11 F) (hbar_w : F) : F :=
  ((2 : F) * sq B.v) * hbar_w

/-- **Flagship Theorem 7 (`invented_m76_parametric_boundary_pump_first_law_energy_accounting`)**:
    Exact First-Law thermodynamics of Dynamical Casimir / analog Hawking radiation over a cyclic
    boundary `SQUID` modulation cycle (`U_squid_final = U_squid_init`):
    1. Net created 2-mode microwave photon energy equals `ΔE_photons = (2 * sq v) * hbar_w`,
    2. Whenever `v ≠ 0` and `0 < hbar_w`, `(0 : F) < ΔE_photons`,
    3. Under global First-Law balance `(E_out + U_squid_final) - (E_in + U_squid_init) = W_pump`,
       `100%` of the created photon energy is supplied by external flux/mechanical pump work
       (`W_pump = (2 * sq v) * hbar_w`),
    4. Unpumped static-boundary no-go: `W_pump = 0 → B.v = 0` (zero free energy from vacuum)! -/
theorem invented_m76_parametric_boundary_pump_first_law_energy_accounting
    (B : m76_BogoliubovSU11 F) {hbar_w U_squid_init U_squid_final W_pump : F}
    (hw : (0 : F) < hbar_w)
    (h_cyclic : U_squid_final = U_squid_init)
    (h_first_law :
      (m76_total_two_mode_output_energy B hbar_w + U_squid_final) -
      (m76_total_two_mode_vacuum_energy hbar_w + U_squid_init) = W_pump) :
    m76_total_two_mode_output_energy B hbar_w - m76_total_two_mode_vacuum_energy hbar_w =
      m76_casimir_excess_photon_energy B hbar_w ∧
    W_pump = m76_casimir_excess_photon_energy B hbar_w ∧
    (B.v ≠ 0 → (0 : F) < W_pump) ∧
    (W_pump = 0 → B.v = 0) := by
  have h_in : m76_total_two_mode_vacuum_energy hbar_w = hbar_w :=
    mul_div_cancel_left hbar_w two_ne_zero
  have h_out : m76_total_two_mode_output_energy B hbar_w = (1 + (2 : F) * sq B.v) * hbar_w := by
    unfold m76_total_two_mode_output_energy m76_casimir_mode_output_energy
      m76_vacuum_zero_point_energy
    have h_sum_sq : sq B.u + sq B.v = 1 + (2 : F) * sq B.v := by
      rw [m76_bogoliubov_sq_u_eq_one_add_sq_v B, add_assoc, ← m76_two_mul (sq B.v)]
    calc (2 : F) * ((sq B.u + sq B.v) * (hbar_w / 2))
      _ = (sq B.u + sq B.v) * ((2 : F) * (hbar_w / 2)) := by
            rw [← mul_assoc, mul_comm (2 : F) (sq B.u + sq B.v), mul_assoc]
      _ = (1 + (2 : F) * sq B.v) * hbar_w := by
            rw [h_sum_sq, mul_div_cancel_left hbar_w two_ne_zero]
  have h_diff : m76_total_two_mode_output_energy B hbar_w -
      m76_total_two_mode_vacuum_energy hbar_w = m76_casimir_excess_photon_energy B hbar_w := by
    unfold m76_casimir_excess_photon_energy
    rw [h_out, h_in, add_mul, one_mul, add_comm hbar_w (((2 : F) * sq B.v) * hbar_w), add_sub_cancel]
  have h_work : W_pump = m76_casimir_excess_photon_energy B hbar_w := by
    rw [← h_first_law, h_cyclic, m76_add_sub_add_cancel_right, h_diff]
  have h_pos : B.v ≠ 0 → (0 : F) < W_pump := by
    intro hv
    rw [h_work]
    exact OrderedField.mul_pos (OrderedField.mul_pos two_pos (sq_pos_of_ne_zero hv)) hw
  have h_nogo : W_pump = 0 → B.v = 0 := by
    intro hw0
    cases OrderedField.lt_trichotomy B.v 0 with
    | inl hlt =>
      have hne : B.v ≠ 0 := fun heq => OrderedField.lt_irrefl 0 (heq ▸ hlt)
      have hp := h_pos hne
      rw [hw0] at hp
      exact False.elim (OrderedField.lt_irrefl 0 hp)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hp := h_pos (ne_of_gt hgt)
        rw [hw0] at hp
        exact False.elim (OrderedField.lt_irrefl 0 hp)
  exact ⟨h_diff, h_work, h_pos, h_nogo⟩

/-- Phase-insensitive power gain `G = u^2` of a non-degenerate 2-mode `JPA`. -/
def m76_jpa_gain (B : m76_BogoliubovSU11 F) : F :=
  sq B.u

/-- Single-mode phase-insensitive output quadrature variance `u^2 * Var_sig + v^2 * Var_idler`. -/
def m76_phase_insensitive_out_var (B : m76_BogoliubovSU11 F) (Var_sig Var_idler : F) : F :=
  sq B.u * Var_sig + sq B.v * Var_idler

/-- Caves idler-port added quantum noise `(G - 1) * Var_idler`. -/
def m76_caves_added_noise (B : m76_BogoliubovSU11 F) (Var_idler : F) : F :=
  (m76_jpa_gain B - 1) * Var_idler

/-- **Flagship Theorem 8 (`invented_m76_caves_quantum_noise_limit_phase_insensitive_amplifier`)**:
    Caves's fundamental Quantum Noise Limit for linear superconducting amplifiers (`sq u - sq v = 1`):
    1. Phase-insensitive output variance equals `G * Var_sig + (G - 1) * Var_idler` (`G = sq u`),
    2. Whenever `1 < G` and the idler obeys the quantum vacuum floor `0 < Var_vac ≤ Var_idler`,
       added noise is strictly positive and bounded below by `(G - 1) * Var_vac > 0`:
       `G * Var_sig + (G - 1) * Var_vac ≤ m76_phase_insensitive_out_var B Var_sig Var_idler`,
    3. By contrast, phase-sensitive collective EPR quadrature squeezing (`Var(X_minus)`) mixes
       ZERO orthogonal excess noise (`m76_squeezed_diff_variance B Var_vac - sq (u - v) * Var_vac = 0`)! -/
theorem invented_m76_caves_quantum_noise_limit_phase_insensitive_amplifier
    (B : m76_BogoliubovSU11 F) (Var_sig : F) {Var_idler Var_vac : F}
    (hG : (1 : F) < m76_jpa_gain B) (hvac : (0 : F) < Var_vac)
    (hidler : Var_vac ≤ Var_idler) :
    m76_phase_insensitive_out_var B Var_sig Var_idler =
      m76_jpa_gain B * Var_sig + (m76_jpa_gain B - 1) * Var_idler ∧
    (0 : F) < (m76_jpa_gain B - 1) * Var_vac ∧
    (m76_jpa_gain B - 1) * Var_vac ≤ m76_caves_added_noise B Var_idler ∧
    m76_jpa_gain B * Var_sig + (m76_jpa_gain B - 1) * Var_vac ≤
      m76_phase_insensitive_out_var B Var_sig Var_idler ∧
    m76_squeezed_diff_variance B Var_vac - sq (B.u - B.v) * Var_vac = 0 := by
  have h_sqv : sq B.v = m76_jpa_gain B - 1 := by
    unfold m76_jpa_gain
    rw [m76_bogoliubov_sq_u_eq_one_add_sq_v B, add_comm (1 : F) (sq B.v), add_sub_cancel]
  have h_form : m76_phase_insensitive_out_var B Var_sig Var_idler =
      m76_jpa_gain B * Var_sig + (m76_jpa_gain B - 1) * Var_idler := by
    unfold m76_phase_insensitive_out_var m76_jpa_gain
    rw [h_sqv]; rfl
  have hGm1_pos : (0 : F) < m76_jpa_gain B - 1 := sub_pos_of_lt hG
  have h_min_pos : (0 : F) < (m76_jpa_gain B - 1) * Var_vac :=
    OrderedField.mul_pos hGm1_pos hvac
  have h_added_ge : (m76_jpa_gain B - 1) * Var_vac ≤ m76_caves_added_noise B Var_idler :=
    m76_mul_le_mul_of_nonneg_left hidler (le_of_lt hGm1_pos)
  have h_out_ge : m76_jpa_gain B * Var_sig + (m76_jpa_gain B - 1) * Var_vac ≤
      m76_phase_insensitive_out_var B Var_sig Var_idler := by
    rw [h_form]
    exact hyst_add_le_add (le_refl (m76_jpa_gain B * Var_sig)) h_added_ge
  have h_ps_zero : m76_squeezed_diff_variance B Var_vac - sq (B.u - B.v) * Var_vac = 0 :=
    sub_self (sq (B.u - B.v) * Var_vac)
  exact ⟨h_form, h_min_pos, h_added_ge, h_out_ge, h_ps_zero⟩

/-- Excess mean occupation / fluctuation `n_excess = v^2 * Var_vac` in each Hawking / partner mode. -/
def m76_hawking_excess_occ (B : m76_BogoliubovSU11 F) (Var_vac : F) : F :=
  sq B.v * Var_vac

/-- Anomalous pair cross-correlation `C_cross = (u * v) * Var_vac` between outgoing Hawking mode `a_out`
    and trapped interior partner mode `b_out`. -/
def m76_hawking_partner_cross_corr (B : m76_BogoliubovSU11 F) (Var_vac : F) : F :=
  (B.u * B.v) * Var_vac

/-- **Flagship Theorem 9 (`invented_m76_hawking_partner_entanglement_cauchy_schwarz_violation_witness`)**:
    Algebraic non-separability / two-mode squeezing entanglement witness between outgoing Hawking
    radiation `a_out` and its trapped interior partner `b_out` (`sq u - sq v = 1`, `v ≠ 0`, `0 < Var_vac`):
    1. Normalized anomalous pair correlation strictly violates classical Cauchy–Schwarz:
       `sq (sq v) < sq (u * v)` with exact quantum excess `sq (u * v) - sq (sq v) = sq v > 0`,
    2. Scaled cross-correlation `C_cross = (u * v) * Var_vac` strictly violates the separable
       bound `n_a * n_b ≤ sq C_cross`:
       `m76_hawking_excess_occ B Var_vac * m76_hawking_excess_occ B Var_vac < sq (m76_hawking_partner_cross_corr B Var_vac)`
       with exact entanglement gap `sq C_cross - n_a * n_b = sq v * sq Var_vac > 0`! -/
theorem invented_m76_hawking_partner_entanglement_cauchy_schwarz_violation_witness
    (B : m76_BogoliubovSU11 F) {Var_vac : F} (hv : B.v ≠ 0) (hvac : (0 : F) < Var_vac) :
    sq (B.u * B.v) - sq (sq B.v) = sq B.v ∧
    sq (sq B.v) < sq (B.u * B.v) ∧
    sq (m76_hawking_partner_cross_corr B Var_vac) -
      m76_hawking_excess_occ B Var_vac * m76_hawking_excess_occ B Var_vac =
        sq B.v * sq Var_vac ∧
    m76_hawking_excess_occ B Var_vac * m76_hawking_excess_occ B Var_vac <
      sq (m76_hawking_partner_cross_corr B Var_vac) := by
  have h_norm_gap : sq (B.u * B.v) - sq (sq B.v) = sq B.v := by
    calc sq (B.u * B.v) - sq (sq B.v)
      _ = sq B.u * sq B.v - sq (sq B.v) := by rw [m76_sq_mul]
      _ = ((1 + sq B.v) * sq B.v) - (sq B.v * sq B.v) := by
            rw [m76_bogoliubov_sq_u_eq_one_add_sq_v B]; rfl
      _ = (sq B.v + sq B.v * sq B.v) - (sq B.v * sq B.v) := by rw [add_mul, one_mul]
      _ = sq B.v := add_sub_cancel (sq B.v) (sq B.v * sq B.v)
  have h_sqv_pos : (0 : F) < sq B.v := sq_pos_of_ne_zero hv
  have h_norm_lt : sq (sq B.v) < sq (B.u * B.v) := by
    apply lt_of_sub_pos
    rw [h_norm_gap]
    exact h_sqv_pos
  have h_scaled_gap :
      sq (m76_hawking_partner_cross_corr B Var_vac) -
        m76_hawking_excess_occ B Var_vac * m76_hawking_excess_occ B Var_vac =
          sq B.v * sq Var_vac := by
    unfold m76_hawking_partner_cross_corr m76_hawking_excess_occ
    calc sq ((B.u * B.v) * Var_vac) - (sq B.v * Var_vac) * (sq B.v * Var_vac)
      _ = sq (B.u * B.v) * sq Var_vac - sq (sq B.v) * sq Var_vac := by
            rw [m76_sq_mul, mul_mul_mul_comm (sq B.v) Var_vac (sq B.v) Var_vac]; rfl
      _ = (sq (B.u * B.v) - sq (sq B.v)) * sq Var_vac := (sub_mul _ _ _).symm
      _ = sq B.v * sq Var_vac := by rw [h_norm_gap]
  have h_scaled_lt :
      m76_hawking_excess_occ B Var_vac * m76_hawking_excess_occ B Var_vac <
        sq (m76_hawking_partner_cross_corr B Var_vac) := by
    apply lt_of_sub_pos
    rw [h_scaled_gap]
    exact OrderedField.mul_pos h_sqv_pos (sq_pos_of_ne_zero (ne_of_gt hvac))
  exact ⟨h_norm_gap, h_norm_lt, h_scaled_gap, h_scaled_lt⟩

/-! ### Part VI: Multi-Stage `K`-Cascade Squeezing, Lossy Waveguide Clausius Degradation & `5/3` Witness -/

/-- `K`-stage cascaded `SU(1, 1)` `SQUID` parametric amplifier chain `(u, v)^K`. -/
def m76_cascade_bogoliubov (B : m76_BogoliubovSU11 F) : Nat → m76_BogoliubovSU11 F
  | 0 => m76_bogoliubov_id
  | k + 1 => m76_bogoliubov_comp (m76_cascade_bogoliubov B k) B

/-- Exact exponential scaling of the conjugate EPR eigenvalues across `K` cascaded `SU(1, 1)` stages:
    `u_K - v_K = (u - v)^K` and `u_K + v_K = (u + v)^K`. -/
theorem m76_cascade_epr_eigenvalues (B : m76_BogoliubovSU11 F) :
    ∀ K : Nat,
      (m76_cascade_bogoliubov B K).u - (m76_cascade_bogoliubov B K).v = m76_pow (B.u - B.v) K ∧
      (m76_cascade_bogoliubov B K).u + (m76_cascade_bogoliubov B K).v = m76_pow (B.u + B.v) K
  | 0 => ⟨sub_zero (1 : F), add_zero (1 : F)⟩
  | k + 1 => by
    have ih := m76_cascade_epr_eigenvalues B k
    let Bk := m76_cascade_bogoliubov B k
    have h_minus : (Bk.u * B.u + Bk.v * B.v) - (Bk.u * B.v + Bk.v * B.u) =
        m76_pow (B.u - B.v) k * (B.u - B.v) := by
      calc (Bk.u * B.u + Bk.v * B.v) - (Bk.u * B.v + Bk.v * B.u)
        _ = (Bk.u * B.u - Bk.u * B.v) - (Bk.v * B.u - Bk.v * B.v) :=
              (m76_sub_sub_sub_swap (Bk.u * B.u) (Bk.u * B.v) (Bk.v * B.u) (Bk.v * B.v)).symm
        _ = Bk.u * (B.u - B.v) - Bk.v * (B.u - B.v) := by rw [← mul_sub, ← mul_sub]
        _ = (Bk.u - Bk.v) * (B.u - B.v) := (sub_mul Bk.u Bk.v (B.u - B.v)).symm
        _ = m76_pow (B.u - B.v) k * (B.u - B.v) := by rw [ih.1]
    have h_plus : (Bk.u * B.u + Bk.v * B.v) + (Bk.u * B.v + Bk.v * B.u) =
        m76_pow (B.u + B.v) k * (B.u + B.v) := by
      calc (Bk.u * B.u + Bk.v * B.v) + (Bk.u * B.v + Bk.v * B.u)
        _ = (Bk.u * B.u + Bk.u * B.v) + (Bk.v * B.v + Bk.v * B.u) := add_add_add_comm _ _ _ _
        _ = Bk.u * (B.u + B.v) + Bk.v * (B.u + B.v) := by
              rw [add_comm (Bk.v * B.v) (Bk.v * B.u), ← mul_add, ← mul_add]
        _ = (Bk.u + Bk.v) * (B.u + B.v) := (add_mul Bk.u Bk.v (B.u + B.v)).symm
        _ = m76_pow (B.u + B.v) k * (B.u + B.v) := by rw [ih.2]
    exact ⟨h_minus, h_plus⟩

/-- **Flagship Theorem 10 (`invented_m76_cascaded_k_stage_squid_parametric_exponential_squeezing`)**:
    Across `K : Nat` cascaded `SQUID` Bogoliubov stages `(u, v)` (`0 < u`, `0 < v`, `0 < Var_vac`):
    1. Squeezed variance contracts geometrically as `Var(X_minus^(K)) = ((u - v)^(2K)) * Var_vac`,
    2. Anti-squeezed variance expands reciprocally as `Var(X_plus^(K)) = ((u + v)^(2K)) * Var_vac`,
    3. Every added stage strictly compresses quantum noise further:
       `Var(X_minus^(K + 1)) < Var(X_minus^(K))`,
    4. Exact `K`-stage Heisenberg minimum-uncertainty product invariance holds for all `K`:
       `Var(X_minus^(K)) * Var(X_plus^(K)) = sq Var_vac`! -/
theorem invented_m76_cascaded_k_stage_squid_parametric_exponential_squeezing
    (B : m76_BogoliubovSU11 F) (K : Nat) {Var_vac : F}
    (hu : (0 : F) < B.u) (hv : (0 : F) < B.v) (hvac : (0 : F) < Var_vac) :
    m76_squeezed_diff_variance (m76_cascade_bogoliubov B K) Var_vac =
      m76_pow (B.u - B.v) (2 * K) * Var_vac ∧
    m76_antisqueezed_sum_variance (m76_cascade_bogoliubov B K) Var_vac =
      m76_pow (B.u + B.v) (2 * K) * Var_vac ∧
    m76_squeezed_diff_variance (m76_cascade_bogoliubov B (K + 1)) Var_vac <
      m76_squeezed_diff_variance (m76_cascade_bogoliubov B K) Var_vac ∧
    m76_squeezed_diff_variance (m76_cascade_bogoliubov B K) Var_vac *
      m76_antisqueezed_sum_variance (m76_cascade_bogoliubov B K) Var_vac = sq Var_vac := by
  have h_eig := m76_cascade_epr_eigenvalues B K
  have h_sqz : m76_squeezed_diff_variance (m76_cascade_bogoliubov B K) Var_vac =
      m76_pow (B.u - B.v) (2 * K) * Var_vac := by
    unfold m76_squeezed_diff_variance
    rw [h_eig.1, m76_sq_pow_eq_pow_two_mul]
  have h_anti : m76_antisqueezed_sum_variance (m76_cascade_bogoliubov B K) Var_vac =
      m76_pow (B.u + B.v) (2 * K) * Var_vac := by
    unfold m76_antisqueezed_sum_variance
    rw [h_eig.2, m76_sq_pow_eq_pow_two_mul]
  have h_bds := m76_bogoliubov_squeeze_factor_bounds B hu hv
  have h_sq_lt1 : sq (B.u - B.v) < 1 := by
    have h1 : (B.u - B.v) * (B.u - B.v) < (B.u - B.v) * 1 :=
      mul_lt_mul_of_pos_left h_bds.2.2.2 h_bds.2.2.1
    rw [mul_one] at h1
    exact OrderedField.lt_trans h1 h_bds.2.2.2
  have h_step_lt :
      m76_squeezed_diff_variance (m76_cascade_bogoliubov B (K + 1)) Var_vac <
        m76_squeezed_diff_variance (m76_cascade_bogoliubov B K) Var_vac := by
    have h_eig_next := (m76_cascade_epr_eigenvalues B (K + 1)).1
    unfold m76_squeezed_diff_variance
    rw [h_eig_next, h_eig.1]
    show sq (m76_pow (B.u - B.v) K * (B.u - B.v)) * Var_vac <
         sq (m76_pow (B.u - B.v) K) * Var_vac
    rw [m76_sq_mul, mul_assoc]
    have h_pow_pos : (0 : F) < sq (m76_pow (B.u - B.v) K) :=
      sq_pos_of_ne_zero (ne_of_gt (m76_pow_pos h_bds.2.2.1 K))
    have h_tail : sq (B.u - B.v) * Var_vac < Var_vac := by
      have hm := mul_lt_mul_of_pos_right h_sq_lt1 hvac
      rw [one_mul] at hm
      exact hm
    exact mul_lt_mul_of_pos_left h_tail h_pow_pos
  have h_heis :
      m76_squeezed_diff_variance (m76_cascade_bogoliubov B K) Var_vac *
        m76_antisqueezed_sum_variance (m76_cascade_bogoliubov B K) Var_vac = sq Var_vac := by
    rw [h_sqz, h_anti, mul_mul_mul_comm, ← m76_pow_mul_distrib,
        m76_bogoliubov_squeeze_factor_recip B, m76_pow_one (2 * K), one_mul]
    rfl
  exact ⟨h_sqz, h_anti, h_step_lt, h_heis⟩

/-- Transmitted quadrature variance `tau^2 * (s_sq * Var_vac) + rho^2 * Var_bath` after mixing a
    squeezed state (`s_sq * Var_vac`) across a lossy waveguide splitter `L = (tau, rho)`. -/
def m76_lossy_channel_out_var (L : m76_PassiveSplitter F) (s_sq Var_vac Var_bath : F) : F :=
  sq L.c * (s_sq * Var_vac) + sq L.s * Var_bath

/-- Environment-port scattered variance `rho^2 * (s_sq * Var_vac) + tau^2 * Var_bath`. -/
def m76_lossy_radiated_bath_var (L : m76_PassiveSplitter F) (s_sq Var_vac Var_bath : F) : F :=
  sq L.s * (s_sq * Var_vac) + sq L.c * Var_bath

/-- **Flagship Theorem 11 (`invented_m76_lossy_waveguide_squeezing_degradation_and_clausius_positivity`)**:
    Mixing a sub-vacuum squeezed mode (`s_sq < 1`, `0 < Var_vac`) across a lossy waveguide
    beam-splitter `L = (tau, rho)` (`sq tau + sq rho = 1`, `rho ≠ 0`) coupled to a thermal bath
    `Var_vac ≤ Var_bath` at temperature `0 < T_bath`:
    1. Strict noise degradation: `s_sq * Var_vac < m76_lossy_channel_out_var L s_sq Var_vac Var_bath`,
    2. Exact residual sub-vacuum squeezing margin & threshold:
       `Var_vac - Var_out = sq tau * ((1 - s_sq) * Var_vac) - sq rho * (Var_bath - Var_vac)`, so
       `Var_out < Var_vac ↔ sq rho * (Var_bath - Var_vac) < sq tau * ((1 - s_sq) * Var_vac)`
       (and at a quantum-limited cold bath `Var_bath = Var_vac`, sub-vacuum squeezing `Var_out < Var_vac`
       survives EVERY non-zero transmission `tau ≠ 0`!),
    3. Total signal + bath variance conservation across the loss splitter AND Second-Law Clausius
       entropy positivity `0 ≤ (dt * (G_loss * sq v_line)) / T_bath`! -/
theorem invented_m76_lossy_waveguide_squeezing_degradation_and_clausius_positivity
    (L : m76_PassiveSplitter F) {s_sq Var_vac Var_bath dt G_loss T_bath : F} (v_line : F)
    (hs_lt1 : s_sq < 1) (hrho : L.s ≠ 0) (hvac : (0 : F) < Var_vac)
    (hbath : Var_vac ≤ Var_bath) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_loss)
    (hT : (0 : F) < T_bath) :
    s_sq * Var_vac < m76_lossy_channel_out_var L s_sq Var_vac Var_bath ∧
    Var_vac - m76_lossy_channel_out_var L s_sq Var_vac Var_bath =
      sq L.c * ((1 - s_sq) * Var_vac) - sq L.s * (Var_bath - Var_vac) ∧
    (m76_lossy_channel_out_var L s_sq Var_vac Var_bath < Var_vac ↔
      sq L.s * (Var_bath - Var_vac) < sq L.c * ((1 - s_sq) * Var_vac)) ∧
    (Var_bath = Var_vac → L.c ≠ 0 →
      m76_lossy_channel_out_var L s_sq Var_vac Var_bath < Var_vac) ∧
    m76_lossy_channel_out_var L s_sq Var_vac Var_bath +
      m76_lossy_radiated_bath_var L s_sq Var_vac Var_bath = s_sq * Var_vac + Var_bath ∧
    (0 : F) ≤ (dt * (G_loss * sq v_line)) / T_bath := by
  have h_degrade_gap :
      m76_lossy_channel_out_var L s_sq Var_vac Var_bath - s_sq * Var_vac =
        sq L.s * (Var_bath - s_sq * Var_vac) := by
    unfold m76_lossy_channel_out_var
    calc (sq L.c * (s_sq * Var_vac) + sq L.s * Var_bath) - s_sq * Var_vac
      _ = (sq L.c * (s_sq * Var_vac) + sq L.s * Var_bath) -
          (sq L.c + sq L.s) * (s_sq * Var_vac) := by rw [L.unitary, one_mul]
      _ = (sq L.s * Var_bath + sq L.c * (s_sq * Var_vac)) -
          (sq L.s * (s_sq * Var_vac) + sq L.c * (s_sq * Var_vac)) := by
            rw [add_mul, add_comm (sq L.c * (s_sq * Var_vac)) (sq L.s * Var_bath),
                add_comm (sq L.c * (s_sq * Var_vac)) (sq L.s * (s_sq * Var_vac))]
      _ = sq L.s * Var_bath - sq L.s * (s_sq * Var_vac) :=
            m76_add_sub_add_cancel_right _ _ _
      _ = sq L.s * (Var_bath - s_sq * Var_vac) := (mul_sub (sq L.s) Var_bath (s_sq * Var_vac)).symm
  have h_svar_lt_bath : s_sq * Var_vac < Var_bath := by
    have h1 : s_sq * Var_vac < 1 * Var_vac := mul_lt_mul_of_pos_right hs_lt1 hvac
    rw [one_mul] at h1
    cases (le_iff_lt_or_eq Var_vac Var_bath).mp hbath with
    | inl hlt => exact OrderedField.lt_trans h1 hlt
    | inr heq => rw [← heq]; exact h1
  have h_degrade : s_sq * Var_vac < m76_lossy_channel_out_var L s_sq Var_vac Var_bath := by
    apply lt_of_sub_pos
    rw [h_degrade_gap]
    exact OrderedField.mul_pos (sq_pos_of_ne_zero hrho) (sub_pos_of_lt h_svar_lt_bath)
  have h_margin :
      Var_vac - m76_lossy_channel_out_var L s_sq Var_vac Var_bath =
        sq L.c * ((1 - s_sq) * Var_vac) - sq L.s * (Var_bath - Var_vac) := by
    unfold m76_lossy_channel_out_var
    calc Var_vac - (sq L.c * (s_sq * Var_vac) + sq L.s * Var_bath)
      _ = (sq L.c * Var_vac + sq L.s * Var_vac) -
          (sq L.c * (s_sq * Var_vac) + sq L.s * Var_bath) := by
            rw [← add_mul, L.unitary, one_mul]
      _ = (sq L.c * Var_vac - sq L.c * (s_sq * Var_vac)) -
          (sq L.s * Var_bath - sq L.s * Var_vac) :=
            (m76_sub_sub_sub_swap _ _ _ _).symm
      _ = sq L.c * ((1 - s_sq) * Var_vac) - sq L.s * (Var_bath - Var_vac) := by
            rw [← mul_sub, ← mul_sub, sub_mul, one_mul]
  have h_thresh :
      m76_lossy_channel_out_var L s_sq Var_vac Var_bath < Var_vac ↔
        sq L.s * (Var_bath - Var_vac) < sq L.c * ((1 - s_sq) * Var_vac) := by
    constructor
    · intro hlt
      have hp := sub_pos_of_lt hlt
      rw [h_margin] at hp
      exact lt_of_sub_pos hp
    · intro hlt
      have hp := sub_pos_of_lt hlt
      rw [← h_margin] at hp
      exact lt_of_sub_pos hp
  have h_cold :
      Var_bath = Var_vac → L.c ≠ 0 →
        m76_lossy_channel_out_var L s_sq Var_vac Var_bath < Var_vac := by
    intro h_eq htau
    apply h_thresh.mpr
    rw [h_eq, sub_self, mul_zero]
    exact OrderedField.mul_pos (sq_pos_of_ne_zero htau)
      (OrderedField.mul_pos (sub_pos_of_lt hs_lt1) hvac)
  have h_sum_cons :
      m76_lossy_channel_out_var L s_sq Var_vac Var_bath +
        m76_lossy_radiated_bath_var L s_sq Var_vac Var_bath = s_sq * Var_vac + Var_bath := by
    unfold m76_lossy_channel_out_var m76_lossy_radiated_bath_var
    calc (sq L.c * (s_sq * Var_vac) + sq L.s * Var_bath) +
         (sq L.s * (s_sq * Var_vac) + sq L.c * Var_bath)
      _ = (sq L.c * (s_sq * Var_vac) + sq L.s * (s_sq * Var_vac)) +
          (sq L.s * Var_bath + sq L.c * Var_bath) := add_add_add_comm _ _ _ _
      _ = (sq L.c + sq L.s) * (s_sq * Var_vac) + (sq L.c + sq L.s) * Var_bath := by
            rw [add_comm (sq L.s * Var_bath) (sq L.c * Var_bath), ← add_mul, ← add_mul]
      _ = s_sq * Var_vac + Var_bath := by rw [L.unitary, one_mul, one_mul]
  have h_clausius : (0 : F) ≤ (dt * (G_loss * sq v_line)) / T_bath :=
    m76_div_nonneg (mul_nonneg hdt (mul_nonneg hG (sq_nonneg v_line))) hT
  exact ⟨h_degrade, h_margin, h_thresh, h_cold, h_sum_cons, h_clausius⟩

/-- Exact rational arithmetic verification `(5/3) - (4/3) = 1/3`, `(5/3) + (4/3) = 3`,
    and `(5/3)^2 - (4/3)^2 = 1` over any `OrderedField F`. -/
theorem m76_pythagorean_5_3_symplectic_lemma :
    (m76_five : F) / 3 - (4 : F) / 3 = (1 : F) / 3 ∧
    (m76_five : F) / 3 + (4 : F) / 3 = 3 ∧
    sq ((m76_five : F) / 3) - sq ((4 : F) / 3) = 1 := by
  have h_diff : (m76_five : F) / 3 - (4 : F) / 3 = (1 : F) / 3 := by
    unfold m76_five
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, add_comm (4 : F) 1, add_sub_cancel,
        ← div_eq_mul_inv]
  have h_nine_sum : (m76_five : F) + 4 = (3 : F) * 3 := by
    have h4 : (4 : F) = (3 : F) + 1 := by
      show ((1 : F) + 1) + (1 + 1) = (((1 : F) + 1) + 1) + 1
      rw [← add_assoc ((1 : F) + 1) 1 1]
    have h5 : (m76_five : F) = (3 : F) + 2 := by
      unfold m76_five
      rw [h4, add_assoc]
      rfl
    calc (m76_five : F) + 4
      _ = ((3 : F) + 2) + ((3 : F) + 1) := by rw [h5, h4]
      _ = ((3 : F) + 3) + ((2 : F) + 1) := add_add_add_comm 3 2 3 1
      _ = (3 : F) * 2 + (3 : F) * 1 := by rw [mul_comm (3 : F) 2, m76_two_mul 3, mul_one]; rfl
      _ = (3 : F) * ((2 : F) + 1) := (mul_add 3 2 1).symm
      _ = (3 : F) * 3 := rfl
  have h_sum : (m76_five : F) / 3 + (4 : F) / 3 = 3 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, h_nine_sum, ← div_eq_mul_inv,
        mul_div_cancel_right 3 m76_three_ne_zero]
  have h_symp : sq ((m76_five : F) / 3) - sq ((4 : F) / 3) = 1 := by
    rw [← m76_diff_of_squares, h_diff, h_sum, div_mul_cancel 1 m76_three_ne_zero]
  exact ⟨h_diff, h_sum, h_symp⟩

/-- Concrete rational Pythagorean `SU(1, 1)` Bogoliubov element `(u = 5/3, v = 4/3)`. -/
def m76_pythagorean_5_3_bogo : m76_BogoliubovSU11 F :=
  ⟨(m76_five : F) / 3, (4 : F) / 3, m76_pythagorean_5_3_symplectic_lemma.2.2⟩

/-- **Flagship Theorem 12 (`invented_m76_concrete_pythagorean_5_over_3_bogoliubov_9db_squeezing_witness`)**:
    Concrete rational `SU(1, 1)` Bogoliubov witness `B_5_3 = (u = 5/3, v = 4/3)`:
    1. Exact symplectic membership `sq (5/3) - sq (4/3) = 1` with `u - v = 1/3` and `u + v = 3`,
    2. Exact **`9×` (`9.54 dB`) sub-vacuum quadrature variance compression**:
       `Var(X_minus) = (1 / 9) * Var_vac`, `9 * Var(X_minus) = Var_vac`, and `Var(X_minus) < Var_vac`
       for `0 < Var_vac`,
    3. Conjugate anti-squeezed variance `Var(X_plus) = 9 * Var_vac` preserving exact Heisenberg
       minimum uncertainty `Var(X_minus) * Var(X_plus) = sq Var_vac`,
    4. Exact **`32/9` created Dynamical Casimir / Hawking twin-photon units**:
       `2 * sq v = 32 / 9` and excess 2-mode photon energy `ΔE_photons = (32 / 9) * hbar_w`! -/
theorem invented_m76_concrete_pythagorean_5_over_3_bogoliubov_9db_squeezing_witness
    {Var_vac hbar_w : F} (hvac : (0 : F) < Var_vac) (hw : (0 : F) < hbar_w) :
    sq (m76_pythagorean_5_3_bogo (F := F)).u - sq (m76_pythagorean_5_3_bogo (F := F)).v = 1 ∧
    (m76_pythagorean_5_3_bogo (F := F)).u - (m76_pythagorean_5_3_bogo (F := F)).v = (1 : F) / 3 ∧
    (m76_pythagorean_5_3_bogo (F := F)).u + (m76_pythagorean_5_3_bogo (F := F)).v = 3 ∧
    m76_squeezed_diff_variance (m76_pythagorean_5_3_bogo (F := F)) Var_vac =
      ((1 : F) / m76_nine) * Var_vac ∧
    m76_nine * m76_squeezed_diff_variance (m76_pythagorean_5_3_bogo (F := F)) Var_vac = Var_vac ∧
    m76_squeezed_diff_variance (m76_pythagorean_5_3_bogo (F := F)) Var_vac < Var_vac ∧
    m76_antisqueezed_sum_variance (m76_pythagorean_5_3_bogo (F := F)) Var_vac = m76_nine * Var_vac ∧
    m76_squeezed_diff_variance (m76_pythagorean_5_3_bogo (F := F)) Var_vac *
      m76_antisqueezed_sum_variance (m76_pythagorean_5_3_bogo (F := F)) Var_vac = sq Var_vac ∧
    m76_created_twin_photon_total (m76_pythagorean_5_3_bogo (F := F)) = m76_thirtytwo / m76_nine ∧
    m76_casimir_excess_photon_energy (m76_pythagorean_5_3_bogo (F := F)) hbar_w =
      (m76_thirtytwo / m76_nine) * hbar_w ∧
    (0 : F) < m76_casimir_excess_photon_energy (m76_pythagorean_5_3_bogo (F := F)) hbar_w := by
  let B53 : m76_BogoliubovSU11 F := m76_pythagorean_5_3_bogo (F := F)
  have h_lem := m76_pythagorean_5_3_symplectic_lemma (F := F)
  have h_sqz_eq : m76_squeezed_diff_variance B53 Var_vac = ((1 : F) / m76_nine) * Var_vac := by
    unfold m76_squeezed_diff_variance
    show sq ((m76_five : F) / 3 - (4 : F) / 3) * Var_vac = ((1 : F) / m76_nine) * Var_vac
    rw [h_lem.1, m76_sq_div 1 3 m76_three_ne_zero, m76_sq_one]
    rfl
  have h_nine_mul : m76_nine * m76_squeezed_diff_variance B53 Var_vac = Var_vac := by
    rw [h_sqz_eq, ← mul_assoc, mul_div_cancel_left 1 m76_nine_ne_zero, one_mul]
  have h_five_pos : (0 : F) < (m76_five : F) := add_pos four_pos OrderedField.zero_lt_one
  have hu_pos : (0 : F) < B53.u := div_pos h_five_pos three_pos
  have hv_pos : (0 : F) < B53.v := div_pos four_pos three_pos
  have h_sub_vac : m76_squeezed_diff_variance B53 Var_vac < Var_vac :=
    (invented_m76_two_mode_epr_quadrature_squeezing_below_vacuum_floor
      B53 0 0 hu_pos hv_pos hvac).2.2.2.2.2.1
  have h_anti_eq : m76_antisqueezed_sum_variance B53 Var_vac = m76_nine * Var_vac := by
    unfold m76_antisqueezed_sum_variance
    show sq ((m76_five : F) / 3 + (4 : F) / 3) * Var_vac = m76_nine * Var_vac
    rw [h_lem.2.1]
    rfl
  have h_heis :
      m76_squeezed_diff_variance B53 Var_vac *
        m76_antisqueezed_sum_variance B53 Var_vac = sq Var_vac :=
    (invented_m76_two_mode_epr_quadrature_squeezing_below_vacuum_floor
      B53 0 0 hu_pos hv_pos hvac).2.2.2.2.2.2.2
  have h_twin : m76_created_twin_photon_total B53 = (m76_thirtytwo : F) / m76_nine := by
    unfold m76_created_twin_photon_total
    show (2 : F) * sq ((4 : F) / 3) = (m76_thirtytwo : F) / m76_nine
    rw [m76_sq_div 4 3 m76_three_ne_zero, div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
    rfl
  have h_energy : m76_casimir_excess_photon_energy B53 hbar_w =
      ((m76_thirtytwo : F) / m76_nine) * hbar_w := by
    unfold m76_casimir_excess_photon_energy
    show m76_created_twin_photon_total B53 * hbar_w =
         ((m76_thirtytwo : F) / m76_nine) * hbar_w
    rw [h_twin]
  have h_energy_pos : (0 : F) < m76_casimir_excess_photon_energy B53 hbar_w := by
    rw [h_energy]
    have h32_pos : (0 : F) < (m76_thirtytwo : F) :=
      OrderedField.mul_pos two_pos (OrderedField.mul_pos four_pos four_pos)
    exact OrderedField.mul_pos (div_pos h32_pos m76_nine_pos) hw
  exact ⟨B53.symplectic, h_lem.1, h_lem.2.1, h_sqz_eq, h_nine_mul,
         h_sub_vac, h_anti_eq, h_heis, h_twin, h_energy, h_energy_pos⟩

end AnalogHawkingHorizonAndDynamicalCasimirParametricAmplifierModule
