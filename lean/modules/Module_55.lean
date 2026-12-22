/-! ## Module 55: Modal `(CM, DM)` Cross-Admittance Asymmetry Neutralizer & Saturation-Free Active-Sense Hybrid Common-Mode Choke -/

section CommonModeDifferentialModeExactBalunAndEMICancellerModule

variable {F : Type u} [OrderedField F]

/-! ### Part 1: Foundational Rational Field Helpers for Modal `(CM, DM)` Synthesis -/

private theorem m55_mul_two (a : F) : a * 2 = a + a := by
  show a * (1 + 1) = a + a
  rw [mul_add, mul_one]

private theorem m55_two_mul (a : F) : 2 * a = a + a := by
  rw [mul_comm, m55_mul_two]

private theorem m55_two_mul_two : (2 : F) * 2 = 4 := by
  show (2 : F) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, mul_one]
  rfl

private theorem m55_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m55_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m55_zero_div (c : F) : (0 : F) / c = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m55_neg_div (a c : F) : (-a) / c = -(a / c) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private theorem m55_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]

private theorem m55_div_mul_eq_mul_div (a b c : F) : (a / c) * b = (a * b) / c := by
  rw [div_eq_mul_inv, mul_assoc, mul_comm (inv c) b, ← mul_assoc, ← div_eq_mul_inv]

private theorem m55_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m55_div_div (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  apply eq_of_mul_right_cancel hbc
  calc ((a / b) / c) * (b * c)
    _ = ((a / b) / c) * (c * b) := by rw [mul_comm b c]
    _ = (((a / b) / c) * c) * b := (mul_assoc _ c b).symm
    _ = (a / b) * b := by rw [div_mul_cancel _ hc]
    _ = a := div_mul_cancel a hb
    _ = (a / (b * c)) * (b * c) := (div_mul_cancel a hbc).symm

private theorem m55_div_two_div_two (a : F) : (a / 2) / 2 = a / 4 := by
  rw [m55_div_div a two_ne_zero two_ne_zero, m55_two_mul_two]

private theorem m55_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m55_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m55_pos_of_mul_pos_right {a b : F} (hab : (0 : F) < a * b) (hb : (0 : F) < b) :
    (0 : F) < a := by
  have hm : (0 : F) < (a * b) * inv b := OrderedField.mul_pos hab (inv_pos hb)
  rw [mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one] at hm
  exact hm

private theorem m55_pos_of_mul_pos_left {a b : F} (hab : (0 : F) < a * b) (ha : (0 : F) < a) :
    (0 : F) < b := by
  rw [mul_comm] at hab
  exact m55_pos_of_mul_pos_right hab ha

private theorem m55_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m55_half_add_half (a : F) : a / 2 + a / 2 = a := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [add_mul, div_mul_cancel a two_ne_zero, m55_mul_two]

theorem m55_add_sub_add_cancel (x y : F) : (x + y) + (x - y) = x * 2 := by
  calc (x + y) + (x - y)
    _ = (x + y) + (x + (-y)) := by rw [sub_eq_add_neg]
    _ = (x + x) + (y + (-y)) := add_add_add_comm x y x (-y)
    _ = (x + x) + 0 := by rw [add_neg_cancel]
    _ = x + x := add_zero (x + x)
    _ = x * 2 := (m55_mul_two x).symm

theorem m55_add_sub_sub_cancel (x y : F) : (x + y) - (x - y) = y * 2 := by
  calc (x + y) - (x - y)
    _ = (x + y) + (y - x) := by rw [sub_eq_add_neg (x + y) (x - y), neg_sub]
    _ = (y + x) + (y + (-x)) := by rw [add_comm x y, sub_eq_add_neg y x]
    _ = (y + y) + (x + (-x)) := add_add_add_comm y x y (-x)
    _ = (y + y) + 0 := by rw [add_neg_cancel]
    _ = y + y := add_zero (y + y)
    _ = y * 2 := (m55_mul_two y).symm

private theorem m55_sub_sub_sub_comm (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a + (-b)) + ((-c) + d) := by
        rw [sub_eq_add_neg (a - b) (c - d), neg_sub c d, sub_eq_add_neg a b,
            sub_eq_add_neg d c, add_comm d (-c)]
    _ = (a + (-c)) + ((-b) + d) := add_add_add_comm a (-b) (-c) d
    _ = (a - c) - (b - d) := by
        rw [add_comm (-b) d, ← sub_eq_add_neg a c, ← sub_eq_add_neg d b,
            ← neg_sub b d, ← sub_eq_add_neg (a - c) (b - d)]

private theorem m55_add_sub_add_right (a b w : F) : (a + w) - (b + w) = a - b := by
  rw [← sub_add_sub_comm, sub_self, add_zero]

private theorem m55_sub_sub_sub_right (a b w : F) : (a - w) - (b - w) = a - b := by
  rw [m55_sub_sub_sub_comm, sub_self, sub_zero]

/-- Constructive zero/nonzero decidability from `[DecidableRel (<)]` (zero `Classical.choice`). -/
theorem m55_eq_zero_or_ne_zero [DecidableRel (fun a b : F => a < b)] (x : F) :
    x = 0 ∨ x ≠ 0 := by
  by_cases h1 : x < 0
  · exact Or.inr (fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ h1))
  · by_cases h2 : (0 : F) < x
    · exact Or.inr (ne_of_gt h2)
    · cases OrderedField.lt_trichotomy x 0 with
      | inl hlt => exact False.elim (h1 hlt)
      | inr hrest =>
        cases hrest with
        | inl heq => exact Or.inl heq
        | inr hgt => exact False.elim (h2 hgt)

/-- Exact bilinear polarization identity over any `OrderedField F`:
    `(a + b)(c + d) + (a - b)(c - d) = 2(ac + bd)`. -/
theorem m55_polarization_sum (a b c d : F) :
    (a + b) * (c + d) + (a - b) * (c - d) = (a * c + b * d) * 2 := by
  have p1 : (a + b) * (c + d) = (a * c + b * d) + (a * d + b * c) := by
    calc (a + b) * (c + d)
      _ = (a * c + a * d) + (b * c + b * d) := by rw [add_mul, mul_add, mul_add]
      _ = (a * c + a * d) + (b * d + b * c) := by rw [add_comm (b * c) (b * d)]
      _ = (a * c + b * d) + (a * d + b * c) := add_add_add_comm (a * c) (a * d) (b * d) (b * c)
  have p2 : (a - b) * (c - d) = (a * c + b * d) - (a * d + b * c) := by
    calc (a - b) * (c - d)
      _ = (a + (-b)) * (c + (-d)) := by rw [sub_eq_add_neg a b, sub_eq_add_neg c d]
      _ = (a * c + a * (-d)) + ((-b) * c + (-b) * (-d)) := by rw [add_mul, mul_add, mul_add]
      _ = (a * c + (-(a * d))) + ((-(b * c)) + b * d) := by rw [mul_neg, neg_mul, neg_mul_neg]
      _ = (a * c + (-(a * d))) + (b * d + (-(b * c))) := by rw [add_comm (-(b * c)) (b * d)]
      _ = (a * c + b * d) + ((-(a * d)) + (-(b * c))) := add_add_add_comm _ _ _ _
      _ = (a * c + b * d) - (a * d + b * c) := by rw [← neg_add, ← sub_eq_add_neg]
  rw [p1, p2]
  exact m55_add_sub_add_cancel (a * c + b * d) (a * d + b * c)

/-- Cross-sign bilinear polarization identity:
    `(a + b)(c - d) + (a - b)(c + d) = 2(ac - bd)`. -/
theorem m55_polarization_diff (a b c d : F) :
    (a + b) * (c - d) + (a - b) * (c + d) = (a * c - b * d) * 2 := by
  have h := m55_polarization_sum a b c (-d)
  have h1 : c + (-d) = c - d := (sub_eq_add_neg c d).symm
  have h2 : c - (-d) = c + d := by rw [sub_eq_add_neg c (-d), neg_neg]
  have h3 : a * c + b * (-d) = a * c - b * d := by rw [mul_neg, ← sub_eq_add_neg]
  rw [h1, h2, h3] at h
  exact h

/-- Quadratic parallelogram identity: `(a + b)^2 + (a - b)^2 = 2(a^2 + b^2)`. -/
theorem m55_parallelogram_sq (a b : F) :
    sq (a + b) + sq (a - b) = (sq a + sq b) * 2 :=
  m55_polarization_sum a b a b

/-- Difference of shifted squares: `(a + b)^2 - (a - b)^2 = 4ab`. -/
private theorem m55_sq_add_sub_sq_sub (a b : F) :
    sq (a + b) - sq (a - b) = 4 * (a * b) := by
  unfold sq
  have p1 : (a + b) * (a + b) = (a * a + b * b) + (a * b + b * a) := by
    calc (a + b) * (a + b)
      _ = (a * a + a * b) + (b * a + b * b) := by rw [add_mul, mul_add, mul_add]
      _ = (a * a + a * b) + (b * b + b * a) := by rw [add_comm (b * a) (b * b)]
      _ = (a * a + b * b) + (a * b + b * a) := add_add_add_comm _ _ _ _
  have p2 : (a - b) * (a - b) = (a * a + b * b) - (a * b + b * a) := by
    calc (a - b) * (a - b)
      _ = (a + (-b)) * (a + (-b)) := by rw [sub_eq_add_neg]
      _ = (a * a + a * (-b)) + ((-b) * a + (-b) * (-b)) := by rw [add_mul, mul_add, mul_add]
      _ = (a * a + (-(a * b))) + ((-(b * a)) + b * b) := by rw [mul_neg, neg_mul, neg_mul_neg]
      _ = (a * a + (-(a * b))) + (b * b + (-(b * a))) := by rw [add_comm (-(b * a)) (b * b)]
      _ = (a * a + b * b) + ((-(a * b)) + (-(b * a))) := add_add_add_comm _ _ _ _
      _ = (a * a + b * b) - (a * b + b * a) := by rw [← neg_add, ← sub_eq_add_neg]
  rw [p1, p2, m55_add_sub_sub_cancel, mul_comm b a, ← m55_mul_two (a * b),
      mul_assoc (a * b) 2 2, m55_two_mul_two, mul_comm (a * b) 4]

/-! ### Part 2: Rational Common-Mode / Differential-Mode (`CM`/`DM`) Bijection & Power Orthogonality -/

/-- Rational Common-Mode voltage: `v_cm = (v_p + v_n) / 2`. -/
def m55_v_cm (v_p v_n : F) : F := (v_p + v_n) / 2

/-- Rational Differential-Mode voltage: `v_dm = v_p - v_n`. -/
def m55_v_dm (v_p v_n : F) : F := v_p - v_n

/-- Rational Common-Mode total return current: `i_cm = i_p + i_n`. -/
def m55_i_cm (i_p i_n : F) : F := i_p + i_n

/-- Rational Differential-Mode circulating loop current: `i_dm = (i_p - i_n) / 2`. -/
def m55_i_dm (i_p i_n : F) : F := (i_p - i_n) / 2

/-- Inverse voltage reconstruction on `+` conductor: `v_p = v_cm + v_dm / 2`. -/
def m55_vp_from_modal (v_cm v_dm : F) : F := v_cm + v_dm / 2

/-- Inverse voltage reconstruction on `-` conductor: `v_n = v_cm - v_dm / 2`. -/
def m55_vn_from_modal (v_cm v_dm : F) : F := v_cm - v_dm / 2

/-- Inverse current reconstruction on `+` conductor: `i_p = i_cm / 2 + i_dm`. -/
def m55_ip_from_modal (i_cm i_dm : F) : F := i_cm / 2 + i_dm

/-- Inverse current reconstruction on `-` conductor: `i_n = i_cm / 2 - i_dm`. -/
def m55_in_from_modal (i_cm i_dm : F) : F := i_cm / 2 - i_dm

theorem m55_vp_reconstruct (v_p v_n : F) :
    m55_vp_from_modal (m55_v_cm v_p v_n) (m55_v_dm v_p v_n) = v_p := by
  unfold m55_vp_from_modal m55_v_cm m55_v_dm
  apply eq_of_mul_right_cancel two_ne_zero
  rw [add_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
  exact m55_add_sub_add_cancel v_p v_n

theorem m55_vn_reconstruct (v_p v_n : F) :
    m55_vn_from_modal (m55_v_cm v_p v_n) (m55_v_dm v_p v_n) = v_n := by
  unfold m55_vn_from_modal m55_v_cm m55_v_dm
  apply eq_of_mul_right_cancel two_ne_zero
  rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
  exact m55_add_sub_sub_cancel v_p v_n

theorem m55_ip_reconstruct (i_p i_n : F) :
    m55_ip_from_modal (m55_i_cm i_p i_n) (m55_i_dm i_p i_n) = i_p := by
  unfold m55_ip_from_modal m55_i_cm m55_i_dm
  exact m55_vp_reconstruct i_p i_n

theorem m55_in_reconstruct (i_p i_n : F) :
    m55_in_from_modal (m55_i_cm i_p i_n) (m55_i_dm i_p i_n) = i_n := by
  unfold m55_in_from_modal m55_i_cm m55_i_dm
  exact m55_vn_reconstruct i_p i_n

theorem m55_v_cm_roundtrip (v_cm v_dm : F) :
    m55_v_cm (m55_vp_from_modal v_cm v_dm) (m55_vn_from_modal v_cm v_dm) = v_cm := by
  unfold m55_v_cm m55_vp_from_modal m55_vn_from_modal
  rw [m55_add_sub_add_cancel v_cm (v_dm / 2), mul_div_cancel_right v_cm two_ne_zero]

theorem m55_v_dm_roundtrip (v_cm v_dm : F) :
    m55_v_dm (m55_vp_from_modal v_cm v_dm) (m55_vn_from_modal v_cm v_dm) = v_dm := by
  unfold m55_v_dm m55_vp_from_modal m55_vn_from_modal
  rw [m55_add_sub_sub_cancel v_cm (v_dm / 2), div_mul_cancel v_dm two_ne_zero]

theorem m55_i_cm_roundtrip (i_cm i_dm : F) :
    m55_i_cm (m55_ip_from_modal i_cm i_dm) (m55_in_from_modal i_cm i_dm) = i_cm := by
  unfold m55_i_cm m55_ip_from_modal m55_in_from_modal
  rw [m55_add_sub_add_cancel (i_cm / 2) i_dm, div_mul_cancel i_cm two_ne_zero]

theorem m55_i_dm_roundtrip (i_cm i_dm : F) :
    m55_i_dm (m55_ip_from_modal i_cm i_dm) (m55_in_from_modal i_cm i_dm) = i_dm := by
  unfold m55_i_dm m55_ip_from_modal m55_in_from_modal
  rw [m55_add_sub_sub_cancel (i_cm / 2) i_dm, mul_div_cancel_right i_dm two_ne_zero]

theorem m55_cmdm_power_orthogonality (v_p v_n i_p i_n : F) :
    v_p * i_p + v_n * i_n =
      m55_v_cm v_p v_n * m55_i_cm i_p i_n + m55_v_dm v_p v_n * m55_i_dm i_p i_n := by
  unfold m55_v_cm m55_v_dm m55_i_cm m55_i_dm
  apply eq_of_mul_right_cancel two_ne_zero
  have h_rhs :
      (((v_p + v_n) / 2) * (i_p + i_n) + (v_p - v_n) * ((i_p - i_n) / 2)) * 2 =
        (v_p + v_n) * (i_p + i_n) + (v_p - v_n) * (i_p - i_n) := by
    rw [add_mul, m55_div_mul_eq_mul_div (v_p + v_n) (i_p + i_n) 2,
        div_mul_cancel _ two_ne_zero,
        mul_assoc (v_p - v_n) ((i_p - i_n) / 2) 2,
        div_mul_cancel _ two_ne_zero]
  rw [h_rhs, m55_polarization_sum]

/-- **Flagship Theorem 1 (`invented_cmdm_bijection_and_power_orthogonality`)**:
    Over any `OrderedField F` (zero `sqrt 2`, zero transcendental constants), the rational
    Common-Mode / Differential-Mode transform `(v_cm, v_dm) = ((v_p + v_n)/2, v_p - v_n)` and
    `(i_cm, i_dm) = (i_p + i_n, (i_p - i_n)/2)` is an exact two-sided bijection between physical
    conductor coordinates and modal coordinates AND satisfies exact instantaneous power orthogonality
    `v_p * i_p + v_n * i_n = v_cm * i_cm + v_dm * i_dm` with zero cross-mode power! -/
theorem invented_cmdm_bijection_and_power_orthogonality
    (v_p v_n i_p i_n v_cm_in v_dm_in i_cm_in i_dm_in : F) :
    (m55_vp_from_modal (m55_v_cm v_p v_n) (m55_v_dm v_p v_n) = v_p ∧
     m55_vn_from_modal (m55_v_cm v_p v_n) (m55_v_dm v_p v_n) = v_n) ∧
    (m55_ip_from_modal (m55_i_cm i_p i_n) (m55_i_dm i_p i_n) = i_p ∧
     m55_in_from_modal (m55_i_cm i_p i_n) (m55_i_dm i_p i_n) = i_n) ∧
    (m55_v_cm (m55_vp_from_modal v_cm_in v_dm_in) (m55_vn_from_modal v_cm_in v_dm_in) = v_cm_in ∧
     m55_v_dm (m55_vp_from_modal v_cm_in v_dm_in) (m55_vn_from_modal v_cm_in v_dm_in) = v_dm_in) ∧
    (m55_i_cm (m55_ip_from_modal i_cm_in i_dm_in) (m55_in_from_modal i_cm_in i_dm_in) = i_cm_in ∧
     m55_i_dm (m55_ip_from_modal i_cm_in i_dm_in) (m55_in_from_modal i_cm_in i_dm_in) = i_dm_in) ∧
    (v_p * i_p + v_n * i_n =
      m55_v_cm v_p v_n * m55_i_cm i_p i_n + m55_v_dm v_p v_n * m55_i_dm i_p i_n) :=
  ⟨⟨m55_vp_reconstruct v_p v_n, m55_vn_reconstruct v_p v_n⟩,
   ⟨m55_ip_reconstruct i_p i_n, m55_in_reconstruct i_p i_n⟩,
   ⟨m55_v_cm_roundtrip v_cm_in v_dm_in, m55_v_dm_roundtrip v_cm_in v_dm_in⟩,
   ⟨m55_i_cm_roundtrip i_cm_in i_dm_in, m55_i_dm_roundtrip i_cm_in i_dm_in⟩,
   m55_cmdm_power_orthogonality v_p v_n i_p i_n⟩

/-- **Flagship Theorem 2 (`invented_m55_cmdm_discrete_step_work_orthogonality`)**:
    Across any discrete implicit-midpoint time step `dt` from `(v_p0, v_n0)` to `(v_p1, v_n1)`,
    midpoint averaging commutes identically with the `(CM, DM)` transform and total two-wire step
    work decomposes orthogonally into pure CM step work plus pure DM step work. -/
theorem invented_m55_cmdm_discrete_step_work_orthogonality
    (dt v_p0 v_p1 v_n0 v_n1 i_p_mid i_n_mid : F) :
    let v_p_mid := (v_p1 + v_p0) / 2
    let v_n_mid := (v_n1 + v_n0) / 2
    let v_cm_mid := (m55_v_cm v_p1 v_n1 + m55_v_cm v_p0 v_n0) / 2
    let v_dm_mid := (m55_v_dm v_p1 v_n1 + m55_v_dm v_p0 v_n0) / 2
    m55_v_cm v_p_mid v_n_mid = v_cm_mid ∧
    m55_v_dm v_p_mid v_n_mid = v_dm_mid ∧
    dt * (v_p_mid * i_p_mid + v_n_mid * i_n_mid) =
      dt * (v_cm_mid * m55_i_cm i_p_mid i_n_mid) +
      dt * (v_dm_mid * m55_i_dm i_p_mid i_n_mid) := by
  have h_cm :
      m55_v_cm ((v_p1 + v_p0) / 2) ((v_n1 + v_n0) / 2) =
        (m55_v_cm v_p1 v_n1 + m55_v_cm v_p0 v_n0) / 2 := by
    unfold m55_v_cm
    rw [← m55_add_div (v_p1 + v_p0) (v_n1 + v_n0) 2,
        ← m55_add_div (v_p1 + v_n1) (v_p0 + v_n0) 2,
        add_add_add_comm v_p1 v_p0 v_n1 v_n0]
  have h_dm :
      m55_v_dm ((v_p1 + v_p0) / 2) ((v_n1 + v_n0) / 2) =
        (m55_v_dm v_p1 v_n1 + m55_v_dm v_p0 v_n0) / 2 := by
    unfold m55_v_dm
    rw [← m55_sub_div (v_p1 + v_p0) (v_n1 + v_n0) 2, sub_add_sub_comm v_p1 v_n1 v_p0 v_n0]
  refine ⟨h_cm, h_dm, ?_⟩
  rw [m55_cmdm_power_orthogonality ((v_p1 + v_p0) / 2) ((v_n1 + v_n0) / 2) i_p_mid i_n_mid,
      h_cm, h_dm, mul_add]

/-! ### Part 3: Parasitic Trace Asymmetry `CM ↔ DM` Mode-Conversion Crosstalk Laws -/

/-- Realistic two-conductor differential trace / cable segment with potentially asymmetric
    line-to-ground shunt parasitics `(G_p, C_p)` vs. `(G_n, C_n)` and series impedance
    parasitics `(R_p, L_p)` vs. `(R_n, L_n)` (e.g. PCB routing skew, connector pad skew,
    or inverter busbar asymmetry). -/
structure m55_AsymmetricDiffPair (F : Type u) [OrderedField F] where
  G_p : F
  G_n : F
  C_p : F
  C_n : F
  R_p : F
  R_n : F
  L_p : F
  L_n : F

/-- Discrete implicit-midpoint shunt current on `+` conductor over step `dt`. -/
def m55_pair_shunt_ip (pair : m55_AsymmetricDiffPair F) (dt v_p0 v_p1 : F) : F :=
  pair.G_p * ((v_p1 + v_p0) / 2) + pair.C_p * ((v_p1 - v_p0) / dt)

/-- Discrete implicit-midpoint shunt current on `-` conductor over step `dt`. -/
def m55_pair_shunt_in (pair : m55_AsymmetricDiffPair F) (dt v_n0 v_n1 : F) : F :=
  pair.G_n * ((v_n1 + v_n0) / 2) + pair.C_n * ((v_n1 - v_n0) / dt)

/-- Induced Differential-Mode shunt current `i_dm = (i_shunt_p - i_shunt_n) / 2`. -/
def m55_pair_shunt_i_dm (pair : m55_AsymmetricDiffPair F) (dt v_p0 v_p1 v_n0 v_n1 : F) : F :=
  m55_i_dm (m55_pair_shunt_ip pair dt v_p0 v_p1) (m55_pair_shunt_in pair dt v_n0 v_n1)

/-- Induced Common-Mode shunt current `i_cm = i_shunt_p + i_shunt_n`. -/
def m55_pair_shunt_i_cm (pair : m55_AsymmetricDiffPair F) (dt v_p0 v_p1 v_n0 v_n1 : F) : F :=
  m55_i_cm (m55_pair_shunt_ip pair dt v_p0 v_p1) (m55_pair_shunt_in pair dt v_n0 v_n1)

/-- Discrete implicit-midpoint series voltage drop on `+` conductor over step `dt`. -/
def m55_pair_series_vp (pair : m55_AsymmetricDiffPair F) (dt i_p0 i_p1 : F) : F :=
  pair.R_p * ((i_p1 + i_p0) / 2) + pair.L_p * ((i_p1 - i_p0) / dt)

/-- Discrete implicit-midpoint series voltage drop on `-` conductor over step `dt`. -/
def m55_pair_series_vn (pair : m55_AsymmetricDiffPair F) (dt i_n0 i_n1 : F) : F :=
  pair.R_n * ((i_n1 + i_n0) / 2) + pair.L_n * ((i_n1 - i_n0) / dt)

/-- Induced Differential-Mode series voltage drop `v_dm = v_series_p - v_series_n`. -/
def m55_pair_series_v_dm (pair : m55_AsymmetricDiffPair F) (dt i_p0 i_p1 i_n0 i_n1 : F) : F :=
  m55_v_dm (m55_pair_series_vp pair dt i_p0 i_p1) (m55_pair_series_vn pair dt i_n0 i_n1)

/-- Exact bilinear identity decomposing `(A_p * x_p - A_n * x_n) / 2` into `(CM, DM)` coordinates:
    `(A_p * x_p - A_n * x_n) / 2 = ((A_p - A_n) / 2) * v_cm(x) + ((A_p + A_n) / 4) * v_dm(x)`. -/
theorem m55_modal_asymmetry_diff_decomp (A_p A_n x_p x_n : F) :
    (A_p * x_p - A_n * x_n) / 2 =
      ((A_p - A_n) / 2) * m55_v_cm x_p x_n + ((A_p + A_n) / 4) * m55_v_dm x_p x_n := by
  unfold m55_v_cm m55_v_dm
  apply eq_of_mul_right_cancel four_ne_zero
  have h_lhs : ((A_p * x_p - A_n * x_n) / 2) * 4 = (A_p * x_p - A_n * x_n) * 2 := by
    rw [← m55_two_mul_two, ← mul_assoc, div_mul_cancel _ two_ne_zero]
  have h_rhs :
      (((A_p - A_n) / 2) * ((x_p + x_n) / 2) + ((A_p + A_n) / 4) * (x_p - x_n)) * 4 =
        (A_p - A_n) * (x_p + x_n) + (A_p + A_n) * (x_p - x_n) := by
    rw [add_mul]
    have t1 : (((A_p - A_n) / 2) * ((x_p + x_n) / 2)) * 4 = (A_p - A_n) * (x_p + x_n) := by
      rw [← m55_two_mul_two,
          mul_mul_mul_comm ((A_p - A_n) / 2) ((x_p + x_n) / 2) 2 2,
          div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    have t2 : (((A_p + A_n) / 4) * (x_p - x_n)) * 4 = (A_p + A_n) * (x_p - x_n) := by
      rw [m55_div_mul_eq_mul_div (A_p + A_n) (x_p - x_n) 4, div_mul_cancel _ four_ne_zero]
    rw [t1, t2]
  rw [h_lhs, h_rhs, add_comm ((A_p - A_n) * (x_p + x_n)) ((A_p + A_n) * (x_p - x_n)),
      m55_polarization_diff]

/-- Exact modal formula for Differential-Mode shunt current on an asymmetric pair under
    arbitrary mixed `(CM, DM)` voltage transition `(v_p0, v_n0) → (v_p1, v_n1)`. -/
theorem m55_pair_shunt_i_dm_modal_law (pair : m55_AsymmetricDiffPair F)
    (dt v_p0 v_p1 v_n0 v_n1 : F) :
    let v_cm0 := m55_v_cm v_p0 v_n0
    let v_cm1 := m55_v_cm v_p1 v_n1
    let v_dm0 := m55_v_dm v_p0 v_n0
    let v_dm1 := m55_v_dm v_p1 v_n1
    m55_pair_shunt_i_dm pair dt v_p0 v_p1 v_n0 v_n1 =
      ((pair.G_p - pair.G_n) / 2) * ((v_cm1 + v_cm0) / 2) +
      ((pair.G_p + pair.G_n) / 4) * ((v_dm1 + v_dm0) / 2) +
      (((pair.C_p - pair.C_n) / 2) * ((v_cm1 - v_cm0) / dt) +
       ((pair.C_p + pair.C_n) / 4) * ((v_dm1 - v_dm0) / dt)) := by
  unfold m55_pair_shunt_i_dm m55_i_dm m55_pair_shunt_ip m55_pair_shunt_in
  rw [← sub_add_sub_comm, m55_add_div,
      m55_modal_asymmetry_diff_decomp pair.G_p pair.G_n ((v_p1 + v_p0) / 2) ((v_n1 + v_n0) / 2),
      m55_modal_asymmetry_diff_decomp pair.C_p pair.C_n ((v_p1 - v_p0) / dt) ((v_n1 - v_n0) / dt)]
  have hm_cm :
      m55_v_cm ((v_p1 + v_p0) / 2) ((v_n1 + v_n0) / 2) =
        (m55_v_cm v_p1 v_n1 + m55_v_cm v_p0 v_n0) / 2 :=
    (invented_m55_cmdm_discrete_step_work_orthogonality 0 v_p0 v_p1 v_n0 v_n1 0 0).1
  have hm_dm :
      m55_v_dm ((v_p1 + v_p0) / 2) ((v_n1 + v_n0) / 2) =
        (m55_v_dm v_p1 v_n1 + m55_v_dm v_p0 v_n0) / 2 :=
    (invented_m55_cmdm_discrete_step_work_orthogonality 0 v_p0 v_p1 v_n0 v_n1 0 0).2.1
  have hs_cm :
      m55_v_cm ((v_p1 - v_p0) / dt) ((v_n1 - v_n0) / dt) =
        (m55_v_cm v_p1 v_n1 - m55_v_cm v_p0 v_n0) / dt := by
    unfold m55_v_cm
    rw [← m55_add_div (v_p1 - v_p0) (v_n1 - v_n0) dt, sub_add_sub_comm v_p1 v_p0 v_n1 v_n0,
        ← m55_sub_div (v_p1 + v_n1) (v_p0 + v_n0) 2]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, m55_div_mul_eq_mul_div _ 2 dt,
        div_mul_cancel _ two_ne_zero]
  have hs_dm :
      m55_v_dm ((v_p1 - v_p0) / dt) ((v_n1 - v_n0) / dt) =
        (m55_v_dm v_p1 v_n1 - m55_v_dm v_p0 v_n0) / dt := by
    unfold m55_v_dm
    rw [← m55_sub_div (v_p1 - v_p0) (v_n1 - v_n0) dt, m55_sub_sub_sub_comm]
  rw [hm_cm, hm_dm, hs_cm, hs_dm]

/-- Pure Common-Mode surge (`v_p0 = v_n0 = v_cm0`, `v_p1 = v_n1 = v_cm1`, so `v_dm0 = 0, v_dm1 = 0`)
    specialized Differential-Mode crosstalk current formula. -/
theorem m55_pure_cm_shunt_i_dm (pair : m55_AsymmetricDiffPair F) (dt v_cm0 v_cm1 : F) :
    m55_pair_shunt_i_dm pair dt v_cm0 v_cm1 v_cm0 v_cm1 =
      ((pair.G_p - pair.G_n) / 2) * ((v_cm1 + v_cm0) / 2) +
      ((pair.C_p - pair.C_n) / 2) * ((v_cm1 - v_cm0) / dt) := by
  have h := m55_pair_shunt_i_dm_modal_law pair dt v_cm0 v_cm1 v_cm0 v_cm1
  have hcm0 : m55_v_cm v_cm0 v_cm0 = v_cm0 := by
    unfold m55_v_cm
    rw [← m55_mul_two v_cm0, mul_div_cancel_right v_cm0 two_ne_zero]
  have hcm1 : m55_v_cm v_cm1 v_cm1 = v_cm1 := by
    unfold m55_v_cm
    rw [← m55_mul_two v_cm1, mul_div_cancel_right v_cm1 two_ne_zero]
  have hdm0 : m55_v_dm v_cm0 v_cm0 = 0 := sub_self v_cm0
  have hdm1 : m55_v_dm v_cm1 v_cm1 = 0 := sub_self v_cm1
  dsimp only at h
  rw [hcm0, hcm1, hdm0, hdm1, add_zero, sub_self, m55_zero_div, m55_zero_div,
      mul_zero, mul_zero, add_zero, add_zero] at h
  exact h

/-- **Flagship Theorem 3 (`invented_trace_asymmetry_cm_to_dm_crosstalk_iff`)**:
    **Parasitic Shunt Asymmetry `CM → DM` Crosstalk Law**:
    On a realistic PCB/cable differential pair `(G_p, C_p)` vs. `(G_n, C_n)` over any discrete
    step `dt > 0`, a pure Common-Mode noise surge (`v_p = v_n = v_cm`, so `v_dm = 0` identically)
    injects nonzero corrupting Differential-Mode current `i_dm ≠ 0` (for some non-trivial pure-CM
    excitation with `(v_cm1 + v_cm0)/2 ≠ 0` or `v_cm1 - v_cm0 ≠ 0`) **if and only if**
    `G_p - G_n ≠ 0` or `C_p - C_n ≠ 0`! -/
theorem invented_trace_asymmetry_cm_to_dm_crosstalk_iff
    [DecidableRel (fun a b : F => a < b)]
    (pair : m55_AsymmetricDiffPair F) {dt : F} (hdt : (0 : F) < dt) :
    (∃ v_cm0 v_cm1 : F,
      m55_v_dm v_cm0 v_cm0 = 0 ∧ m55_v_dm v_cm1 v_cm1 = 0 ∧
      ((v_cm1 + v_cm0) / 2 ≠ 0 ∨ v_cm1 - v_cm0 ≠ 0) ∧
      m55_pair_shunt_i_dm pair dt v_cm0 v_cm1 v_cm0 v_cm1 ≠ 0) ↔
    (pair.G_p - pair.G_n ≠ 0 ∨ pair.C_p - pair.C_n ≠ 0) := by
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  constructor
  · intro ⟨v0, v1, _, _, _, h_idm_ne⟩
    rw [m55_pure_cm_shunt_i_dm] at h_idm_ne
    cases m55_eq_zero_or_ne_zero (pair.G_p - pair.G_n) with
    | inr hG_ne => exact Or.inl hG_ne
    | inl hG_eq =>
      cases m55_eq_zero_or_ne_zero (pair.C_p - pair.C_n) with
      | inr hC_ne => exact Or.inr hC_ne
      | inl hC_eq =>
        rw [hG_eq, hC_eq, m55_zero_div, zero_mul, zero_mul, zero_add] at h_idm_ne
        exact False.elim (h_idm_ne rfl)
  · intro h_mis
    cases h_mis with
    | inl hG_ne =>
      refine ⟨1, 1, sub_self 1, sub_self 1, ?_, ?_⟩
      · have h_mid1 : ((1 : F) + 1) / 2 = 1 := m55_div_self two_ne_zero
        rw [h_mid1]
        exact Or.inl h1_ne
      · rw [m55_pure_cm_shunt_i_dm]
        have h_mid1 : ((1 : F) + 1) / 2 = 1 := m55_div_self two_ne_zero
        rw [h_mid1, sub_self (1 : F), m55_zero_div, mul_zero, add_zero, mul_one]
        intro h_half_zero
        apply hG_ne
        calc pair.G_p - pair.G_n
          _ = ((pair.G_p - pair.G_n) / 2) * 2 := (div_mul_cancel _ two_ne_zero).symm
          _ = 0 := by rw [h_half_zero, zero_mul]
    | inr hC_ne =>
      refine ⟨-1, 1, sub_self (-1), sub_self 1, ?_, ?_⟩
      · have h_diff : (1 : F) - (-1) = 2 := by rw [sub_eq_add_neg, neg_neg]; rfl
        rw [h_diff]
        exact Or.inr two_ne_zero
      · rw [m55_pure_cm_shunt_i_dm]
        have h_mid0 : ((1 : F) + (-1)) / 2 = 0 := by rw [add_neg_cancel, m55_zero_div]
        have h_diff : (1 : F) - (-1) = 2 := by rw [sub_eq_add_neg, neg_neg]; rfl
        rw [h_mid0, mul_zero, zero_add, h_diff]
        intro h_term_zero
        apply hC_ne
        have h_prod : (((pair.C_p - pair.C_n) / 2) * (2 / dt)) * dt = pair.C_p - pair.C_n := by
          rw [mul_assoc, div_mul_cancel 2 hdt_ne, div_mul_cancel _ two_ne_zero]
        rw [← h_prod, h_term_zero, zero_mul]

/-- **Flagship Theorem 4 (`invented_m55_series_asymmetry_cm_to_dm_voltage_crosstalk_iff`)**:
    **Dual Series Impedance Asymmetry `CM → DM` Voltage Crosstalk Law**:
    On a differential pair with series resistances/inductances `(R_p, L_p)` vs. `(R_n, L_n)` over
    `dt > 0`, a pure Common-Mode current surge (`i_p = i_n = i_cm / 2`, so `i_dm = 0` identically)
    induces nonzero corrupting Differential-Mode series voltage drop `v_series_dm ≠ 0` **if and only if**
    `R_p - R_n ≠ 0` or `L_p - L_n ≠ 0`! -/
theorem invented_m55_series_asymmetry_cm_to_dm_voltage_crosstalk_iff
    [DecidableRel (fun a b : F => a < b)]
    (pair : m55_AsymmetricDiffPair F) {dt : F} (hdt : (0 : F) < dt) :
    (∀ i_cm0 i_cm1 : F,
      m55_pair_series_v_dm pair dt (i_cm0 / 2) (i_cm1 / 2) (i_cm0 / 2) (i_cm1 / 2) =
        ((pair.R_p - pair.R_n) / 2) * ((i_cm1 + i_cm0) / 2) +
        ((pair.L_p - pair.L_n) / 2) * ((i_cm1 - i_cm0) / dt)) ∧
    ((∃ i_cm0 i_cm1 : F,
        m55_i_dm (i_cm0 / 2) (i_cm0 / 2) = 0 ∧ m55_i_dm (i_cm1 / 2) (i_cm1 / 2) = 0 ∧
        ((i_cm1 + i_cm0) / 2 ≠ 0 ∨ i_cm1 - i_cm0 ≠ 0) ∧
        m55_pair_series_v_dm pair dt (i_cm0 / 2) (i_cm1 / 2) (i_cm0 / 2) (i_cm1 / 2) ≠ 0) ↔
      (pair.R_p - pair.R_n ≠ 0 ∨ pair.L_p - pair.L_n ≠ 0)) := by
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  have h_law : ∀ i_cm0 i_cm1 : F,
      m55_pair_series_v_dm pair dt (i_cm0 / 2) (i_cm1 / 2) (i_cm0 / 2) (i_cm1 / 2) =
        ((pair.R_p - pair.R_n) / 2) * ((i_cm1 + i_cm0) / 2) +
        ((pair.L_p - pair.L_n) / 2) * ((i_cm1 - i_cm0) / dt) := by
    intro i_cm0 i_cm1
    unfold m55_pair_series_v_dm m55_v_dm m55_pair_series_vp m55_pair_series_vn
    rw [← sub_add_sub_comm, ← sub_mul pair.R_p pair.R_n _, ← sub_mul pair.L_p pair.L_n _,
        ← m55_add_div i_cm1 i_cm0 2, ← m55_sub_div i_cm1 i_cm0 2]
    have hR :
        (pair.R_p - pair.R_n) * (((i_cm1 + i_cm0) / 2) / 2) =
          ((pair.R_p - pair.R_n) / 2) * ((i_cm1 + i_cm0) / 2) := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [mul_assoc, div_mul_cancel _ two_ne_zero,
          mul_comm ((pair.R_p - pair.R_n) / 2) _, mul_assoc, div_mul_cancel _ two_ne_zero, mul_comm]
    have hL :
        (pair.L_p - pair.L_n) * (((i_cm1 - i_cm0) / 2) / dt) =
          ((pair.L_p - pair.L_n) / 2) * ((i_cm1 - i_cm0) / dt) := by
      apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero hdt_ne)
      calc ((pair.L_p - pair.L_n) * (((i_cm1 - i_cm0) / 2) / dt)) * (2 * dt)
        _ = (pair.L_p - pair.L_n) * (((((i_cm1 - i_cm0) / 2) / dt) * dt) * 2) := by
            rw [mul_comm 2 dt, ← mul_assoc _ dt 2, mul_assoc (pair.L_p - pair.L_n) _ dt,
                mul_assoc (pair.L_p - pair.L_n) _ 2]
        _ = (pair.L_p - pair.L_n) * (i_cm1 - i_cm0) := by
            rw [div_mul_cancel _ hdt_ne, div_mul_cancel _ two_ne_zero]
        _ = (((pair.L_p - pair.L_n) / 2) * 2) * (((i_cm1 - i_cm0) / dt) * dt) := by
            rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ hdt_ne]
        _ = (((pair.L_p - pair.L_n) / 2) * ((i_cm1 - i_cm0) / dt)) * (2 * dt) :=
            (mul_mul_mul_comm _ _ 2 dt).symm
    rw [hR, hL]
  refine ⟨h_law, ?_⟩
  constructor
  · intro ⟨i0, i1, _, _, _, h_vdm_ne⟩
    rw [h_law] at h_vdm_ne
    cases m55_eq_zero_or_ne_zero (pair.R_p - pair.R_n) with
    | inr hR_ne => exact Or.inl hR_ne
    | inl hR_eq =>
      cases m55_eq_zero_or_ne_zero (pair.L_p - pair.L_n) with
      | inr hL_ne => exact Or.inr hL_ne
      | inl hL_eq =>
        rw [hR_eq, hL_eq, m55_zero_div, zero_mul, zero_mul, zero_add] at h_vdm_ne
        exact False.elim (h_vdm_ne rfl)
  · intro h_mis
    have hidm_zero : ∀ x : F, m55_i_dm (x / 2) (x / 2) = 0 := by
      intro x
      unfold m55_i_dm
      rw [sub_self, m55_zero_div]
    cases h_mis with
    | inl hR_ne =>
      refine ⟨1, 1, hidm_zero 1, hidm_zero 1, ?_, ?_⟩
      · have h_mid1 : ((1 : F) + 1) / 2 = 1 := m55_div_self two_ne_zero
        rw [h_mid1]
        exact Or.inl h1_ne
      · rw [h_law]
        have h_mid1 : ((1 : F) + 1) / 2 = 1 := m55_div_self two_ne_zero
        rw [h_mid1, sub_self (1 : F), m55_zero_div, mul_zero, add_zero, mul_one]
        intro h_half_zero
        apply hR_ne
        calc pair.R_p - pair.R_n
          _ = ((pair.R_p - pair.R_n) / 2) * 2 := (div_mul_cancel _ two_ne_zero).symm
          _ = 0 := by rw [h_half_zero, zero_mul]
    | inr hL_ne =>
      refine ⟨-1, 1, hidm_zero (-1), hidm_zero 1, ?_, ?_⟩
      · have h_diff : (1 : F) - (-1) = 2 := by rw [sub_eq_add_neg, neg_neg]; rfl
        rw [h_diff]
        exact Or.inr two_ne_zero
      · rw [h_law]
        have h_mid0 : ((1 : F) + (-1)) / 2 = 0 := by rw [add_neg_cancel, m55_zero_div]
        have h_diff : (1 : F) - (-1) = 2 := by rw [sub_eq_add_neg, neg_neg]; rfl
        rw [h_mid0, mul_zero, zero_add, h_diff]
        intro h_term_zero
        apply hL_ne
        have h_prod : (((pair.L_p - pair.L_n) / 2) * (2 / dt)) * dt = pair.L_p - pair.L_n := by
          rw [mul_assoc, div_mul_cancel 2 hdt_ne, div_mul_cancel _ two_ne_zero]
        rw [← h_prod, h_term_zero, zero_mul]

/-! ### Part 4: Invented Circuit 1 — Passive Cross-Coupled 1:1:`k` Balun / Lattice & Trim Neutralizer -/

/-- **Invented Circuit 1 (`m55_PassiveLatticeNeutralizer`)**:
    Compact 100%-passive cross-coupled center-tapped 1:1:`k` balun / lattice + `R-C` trim bridge:
    - A 1:1 center-tapped winding across `(v_p, v_n)` establishes the exact lossless Common-Mode
      center tap `v_ct = (v_p + v_n) / 2 = v_cm` and core half-differential EMF `e = v_dm / 2`.
    - Two auxiliary tap ratios `k_G` and `k_C` synthesize auxiliary node potentials
      `v_aux_G = v_cm + (k_G / 2) * v_dm` and `v_aux_C = v_cm + (k_C / 2) * v_dm`, terminated to
      ground in passive conductance `G_x ≥ 0` and passive capacitance `C_x ≥ 0`.
    - Setting `|k_G| = |k_C| = 1` specializes to the minimum-loading one-sided shunt `R-C` trim
      (`v_aux ∈ {v_p, v_n}`, `C_x = |C_p - C_n|`, zero excess capacitance on the heavier trace!),
      while fractional tap `0 < k_tap < 1` reduces added Differential-Mode insertion capacitance
      even further to `(k_tap / 4) * |C_p - C_n|`. -/
structure m55_PassiveLatticeNeutralizer (F : Type u) [OrderedField F] where
  k_G : F
  k_C : F
  G_x : F
  C_x : F

/-- Auxiliary tap potential `v_aux(k) = v_cm + (k / 2) * v_dm` synthesized by a 1:1:`k`
    center-tapped balun winding (`v_p - v_ct = e`, `v_ct - v_n = e`, `v_aux - v_ct = k * e`). -/
def m55_balun_v_aux (k v_p v_n : F) : F :=
  m55_v_cm v_p v_n + (k / 2) * m55_v_dm v_p v_n

/-- First-principles 3-winding center-tapped balun Ampere-Turns (`i_1 + i_2 + k * i_3 = 0`)
    and KCL (`i_1 + i_3 - i_2 = 0`, `i_3 + i_x = 0`) solution for `+` line port current:
    `i_p_bal = ((1 + k) / 2) * i_x`. -/
def m55_balun_port_ip (k i_x : F) : F := ((1 + k) / 2) * i_x

/-- First-principles 3-winding center-tapped balun `-` line port current:
    `i_n_bal = ((1 - k) / 2) * i_x`. -/
def m55_balun_port_in (k i_x : F) : F := ((1 - k) / 2) * i_x

/-- Verification that `(i_1 = i_p_bal, i_2 = -i_n_bal, i_3 = -i_x)` satisfies exact lossless
    3-winding core zero-MMF Ampere-turns, center-tap KCL, and exact Tellegen zero-core-power
    `v_p * i_p_bal + v_n * i_n_bal = v_aux * i_x`. -/
theorem m55_balun_kcl_mmf_and_tellegen (k v_p v_n i_x : F) :
    let i_1 := m55_balun_port_ip k i_x
    let i_2 := -(m55_balun_port_in k i_x)
    let i_3 := -i_x
    (i_1 + i_2 + k * i_3 = 0) ∧
    (i_1 + i_3 - i_2 = 0) ∧
    (m55_i_cm (m55_balun_port_ip k i_x) (m55_balun_port_in k i_x) = i_x) ∧
    (m55_i_dm (m55_balun_port_ip k i_x) (m55_balun_port_in k i_x) = (k / 2) * i_x) ∧
    (v_p * m55_balun_port_ip k i_x + v_n * m55_balun_port_in k i_x =
      m55_balun_v_aux k v_p v_n * i_x) := by
  have h_icm : m55_i_cm (m55_balun_port_ip k i_x) (m55_balun_port_in k i_x) = i_x := by
    unfold m55_i_cm m55_balun_port_ip m55_balun_port_in
    rw [← add_mul, ← m55_add_div (1 + k) (1 - k) 2, m55_add_sub_add_cancel 1 k,
        mul_div_cancel_right 1 two_ne_zero, one_mul]
  have h_idm : m55_i_dm (m55_balun_port_ip k i_x) (m55_balun_port_in k i_x) = (k / 2) * i_x := by
    unfold m55_i_dm m55_balun_port_ip m55_balun_port_in
    rw [← sub_mul, ← m55_sub_div (1 + k) (1 - k) 2, m55_add_sub_sub_cancel 1 k,
        mul_div_cancel_right k two_ne_zero, ← m55_div_mul_eq_mul_div k i_x 2]
  have h_mmf :
      m55_balun_port_ip k i_x + (-(m55_balun_port_in k i_x)) + k * (-i_x) = 0 := by
    rw [← sub_eq_add_neg (m55_balun_port_ip k i_x) (m55_balun_port_in k i_x)]
    have h_diff : m55_balun_port_ip k i_x - m55_balun_port_in k i_x = k * i_x := by
      calc m55_balun_port_ip k i_x - m55_balun_port_in k i_x
        _ = m55_i_dm (m55_balun_port_ip k i_x) (m55_balun_port_in k i_x) * 2 :=
            (div_mul_cancel _ two_ne_zero).symm
        _ = ((k / 2) * i_x) * 2 := by rw [h_idm]
        _ = ((k / 2) * 2) * i_x := by rw [mul_assoc, mul_comm i_x 2, ← mul_assoc]
        _ = k * i_x := by rw [div_mul_cancel k two_ne_zero]
    rw [h_diff, mul_neg, add_neg_cancel]
  have h_kcl :
      m55_balun_port_ip k i_x + (-i_x) - (-(m55_balun_port_in k i_x)) = 0 := by
    rw [sub_eq_add_neg _ (-(m55_balun_port_in k i_x)), neg_neg,
        add_assoc, add_comm (-i_x) (m55_balun_port_in k i_x), ← add_assoc]
    show m55_i_cm (m55_balun_port_ip k i_x) (m55_balun_port_in k i_x) + (-i_x) = 0
    rw [h_icm, add_neg_cancel]
  have h_pwr :
      v_p * m55_balun_port_ip k i_x + v_n * m55_balun_port_in k i_x =
        m55_balun_v_aux k v_p v_n * i_x := by
    rw [m55_cmdm_power_orthogonality, h_icm, h_idm]
    unfold m55_balun_v_aux
    rw [add_mul, ← mul_assoc (m55_v_dm v_p v_n) (k / 2) i_x,
        mul_comm (m55_v_dm v_p v_n) (k / 2)]
  exact ⟨h_mmf, h_kcl, h_icm, h_idm, h_pwr⟩

/-- Discrete midpoint auxiliary currents `i_xG` and `i_xC` of `m55_PassiveLatticeNeutralizer`. -/
def m55_neutralizer_ixG (nt : m55_PassiveLatticeNeutralizer F) (v_p0 v_p1 v_n0 v_n1 : F) : F :=
  nt.G_x * ((m55_balun_v_aux nt.k_G v_p1 v_n1 + m55_balun_v_aux nt.k_G v_p0 v_n0) / 2)

def m55_neutralizer_ixC (nt : m55_PassiveLatticeNeutralizer F) (dt v_p0 v_p1 v_n0 v_n1 : F) : F :=
  nt.C_x * ((m55_balun_v_aux nt.k_C v_p1 v_n1 - m55_balun_v_aux nt.k_C v_p0 v_n0) / dt)

/-- Total `+` and `-` conductor currents drawn by the Asymmetric Pair + Passive Lattice Neutralizer. -/
def m55_compensated_ip (pair : m55_AsymmetricDiffPair F) (nt : m55_PassiveLatticeNeutralizer F)
    (dt v_p0 v_p1 v_n0 v_n1 : F) : F :=
  m55_pair_shunt_ip pair dt v_p0 v_p1 +
  m55_balun_port_ip nt.k_G (m55_neutralizer_ixG nt v_p0 v_p1 v_n0 v_n1) +
  m55_balun_port_ip nt.k_C (m55_neutralizer_ixC nt dt v_p0 v_p1 v_n0 v_n1)

def m55_compensated_in (pair : m55_AsymmetricDiffPair F) (nt : m55_PassiveLatticeNeutralizer F)
    (dt v_p0 v_p1 v_n0 v_n1 : F) : F :=
  m55_pair_shunt_in pair dt v_n0 v_n1 +
  m55_balun_port_in nt.k_G (m55_neutralizer_ixG nt v_p0 v_p1 v_n0 v_n1) +
  m55_balun_port_in nt.k_C (m55_neutralizer_ixC nt dt v_p0 v_p1 v_n0 v_n1)

/-- Total electrostatic energy stored in the compensated pair + neutralizer capacitor `C_x`. -/
def m55_compensated_energy (pair : m55_AsymmetricDiffPair F)
    (nt : m55_PassiveLatticeNeutralizer F) (v_p v_n : F) : F :=
  (pair.C_p * sq v_p) / 2 + (pair.C_n * sq v_n) / 2 +
  (nt.C_x * sq (m55_balun_v_aux nt.k_C v_p v_n)) / 2

/-- Total Joule heat dissipated over discrete step `dt` in `(G_p, G_n, G_x)`. -/
def m55_compensated_qdiss (pair : m55_AsymmetricDiffPair F)
    (nt : m55_PassiveLatticeNeutralizer F) (dt v_p0 v_p1 v_n0 v_n1 : F) : F :=
  dt * (pair.G_p * sq ((v_p1 + v_p0) / 2) +
        pair.G_n * sq ((v_n1 + v_n0) / 2) +
        nt.G_x * sq ((m55_balun_v_aux nt.k_G v_p1 v_n1 + m55_balun_v_aux nt.k_G v_p0 v_n0) / 2))

/-- Synthesize the exact passive neutralizer for any asymmetric pair `(G_p, G_n, C_p, C_n)` and
    any chosen positive tap magnitude `k_tap > 0` (`k_tap = 1` gives standard 1:1 balun / one-sided
    minimum shunt trim; `0 < k_tap < 1` gives sub-shunt fractional-tap DM loading!). -/
def m55_synthesize_neutralizer [DecidableRel (fun a b : F => a < b)]
    (pair : m55_AsymmetricDiffPair F) (k_tap : F) : m55_PassiveLatticeNeutralizer F where
  k_G := if pair.G_p < pair.G_n then k_tap else -k_tap
  k_C := if pair.C_p < pair.C_n then k_tap else -k_tap
  G_x := absF (pair.G_p - pair.G_n) / k_tap
  C_x := absF (pair.C_p - pair.C_n) / k_tap

/-- Exact signed cancellation key lemma: `(A_p - A_n) + k_sel * (|A_p - A_n| / k_tap) = 0`
    for all `A_p, A_n` and `k_tap > 0`! -/
theorem m55_signed_tap_cancel [DecidableRel (fun a b : F => a < b)]
    (A_p A_n : F) {k_tap : F} (hk : (0 : F) < k_tap) :
    let k_sel := if A_p < A_n then k_tap else -k_tap
    let X_val := absF (A_p - A_n) / k_tap
    (A_p - A_n) + k_sel * X_val = 0 := by
  have hk_ne : k_tap ≠ 0 := ne_of_gt hk
  by_cases hlt : A_p < A_n
  · show (A_p - A_n) + (if A_p < A_n then k_tap else -k_tap) * (absF (A_p - A_n) / k_tap) = 0
    rw [if_pos hlt, mul_div_cancel_left _ hk_ne]
    have hneg : A_p - A_n ≤ 0 := by
      have hpos : (0 : F) < A_n - A_p := sub_pos_of_lt hlt
      have hnn : (0 : F) ≤ -(A_p - A_n) := by rw [neg_sub]; exact le_of_lt hpos
      exact nonpos_of_neg_nonneg hnn
    rw [absF_of_nonpos hneg, add_neg_cancel]
  · show (A_p - A_n) + (if A_p < A_n then k_tap else -k_tap) * (absF (A_p - A_n) / k_tap) = 0
    rw [if_neg hlt, neg_mul, mul_div_cancel_left _ hk_ne]
    have hle : A_n ≤ A_p := hyst_not_lt_iff_le.mp hlt
    have hnn : (0 : F) ≤ A_p - A_n := hyst_sub_nonneg_iff.mpr hle
    rw [absF_of_nonneg hnn, add_neg_cancel]

/-- **Flagship Theorem 5 (`invented_passive_lattice_neutralizer_exact_zero_mode_conversion`)**:
    **Invented Circuit 1 — Passive Cross-Coupled 1:1:`k` Balun / Lattice Neutralizer Synthesis**:
    For ANY asymmetric differential pair (`0 ≤ G_p, G_n, C_p, C_n`) and ANY positive tap ratio
    `k_tap > 0` (including `k_tap = 1` one-sided trim and `0 < k_tap < 1` fractional balun tap),
    `nt := m55_synthesize_neutralizer pair k_tap` uses 100%-passive elements (`0 ≤ nt.G_x`,
    `0 ≤ nt.C_x`), eliminates `CM ↔ DM` cross-admittance so Differential-Mode current under ANY
    pure Common-Mode noise surge `(v_cm0, v_cm1)` vanishes **identically** (`i_dm = 0` across ALL
    waveforms and ALL `dt > 0`!), and satisfies exact discrete First-Law passivity
    `(E_1 - E_0) + Q_diss = W_port` with `0 ≤ E_stored` and `0 ≤ Q_diss`! -/
theorem invented_passive_lattice_neutralizer_exact_zero_mode_conversion
    [DecidableRel (fun a b : F => a < b)]
    (pair : m55_AsymmetricDiffPair F)
    (hGp : (0 : F) ≤ pair.G_p) (hGn : (0 : F) ≤ pair.G_n)
    (hCp : (0 : F) ≤ pair.C_p) (hCn : (0 : F) ≤ pair.C_n)
    {k_tap dt : F} (hk : (0 : F) < k_tap) (hdt : (0 : F) < dt) :
    let nt := m55_synthesize_neutralizer pair k_tap
    (0 : F) ≤ nt.G_x ∧ (0 : F) ≤ nt.C_x ∧
    (∀ v_cm0 v_cm1 : F,
      m55_i_dm (m55_compensated_ip pair nt dt v_cm0 v_cm1 v_cm0 v_cm1)
               (m55_compensated_in pair nt dt v_cm0 v_cm1 v_cm0 v_cm1) = 0) ∧
    (∀ v_p0 v_p1 v_n0 v_n1 : F,
      (0 : F) ≤ m55_compensated_energy pair nt v_p1 v_n1 ∧
      (0 : F) ≤ m55_compensated_qdiss pair nt dt v_p0 v_p1 v_n0 v_n1 ∧
      (m55_compensated_energy pair nt v_p1 v_n1 - m55_compensated_energy pair nt v_p0 v_n0) +
        m55_compensated_qdiss pair nt dt v_p0 v_p1 v_n0 v_n1 =
      dt * (((v_p1 + v_p0) / 2) * m55_compensated_ip pair nt dt v_p0 v_p1 v_n0 v_n1 +
            ((v_n1 + v_n0) / 2) * m55_compensated_in pair nt dt v_p0 v_p1 v_n0 v_n1)) := by
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  let nt := m55_synthesize_neutralizer pair k_tap
  have hGx_nn : (0 : F) ≤ nt.G_x := m55_div_nonneg (absF_nonneg _) hk
  have hCx_nn : (0 : F) ≤ nt.C_x := m55_div_nonneg (absF_nonneg _) hk
  have h_idm_add : ∀ a1 a2 a3 b1 b2 b3 : F,
      m55_i_dm (a1 + a2 + a3) (b1 + b2 + b3) =
        m55_i_dm a1 b1 + m55_i_dm a2 b2 + m55_i_dm a3 b3 := by
    intro a1 a2 a3 b1 b2 b3
    unfold m55_i_dm
    rw [← m55_add_div, ← m55_add_div, ← sub_add_sub_comm (a1 + a2) (b1 + b2) a3 b3,
        ← sub_add_sub_comm a1 b1 a2 b2]
  have h_zero_cm : ∀ v_cm0 v_cm1 : F,
      m55_i_dm (m55_compensated_ip pair nt dt v_cm0 v_cm1 v_cm0 v_cm1)
               (m55_compensated_in pair nt dt v_cm0 v_cm1 v_cm0 v_cm1) = 0 := by
    intro v_cm0 v_cm1
    unfold m55_compensated_ip m55_compensated_in
    rw [h_idm_add]
    show m55_pair_shunt_i_dm pair dt v_cm0 v_cm1 v_cm0 v_cm1 +
         m55_i_dm (m55_balun_port_ip nt.k_G (m55_neutralizer_ixG nt v_cm0 v_cm1 v_cm0 v_cm1))
                  (m55_balun_port_in nt.k_G (m55_neutralizer_ixG nt v_cm0 v_cm1 v_cm0 v_cm1)) +
         m55_i_dm (m55_balun_port_ip nt.k_C (m55_neutralizer_ixC nt dt v_cm0 v_cm1 v_cm0 v_cm1))
                  (m55_balun_port_in nt.k_C (m55_neutralizer_ixC nt dt v_cm0 v_cm1 v_cm0 v_cm1)) = 0
    rw [m55_pure_cm_shunt_i_dm,
        (m55_balun_kcl_mmf_and_tellegen nt.k_G 0 0 _).2.2.2.1,
        (m55_balun_kcl_mmf_and_tellegen nt.k_C 0 0 _).2.2.2.1]
    have hvaux : ∀ k v : F, m55_balun_v_aux k v v = v := by
      intro k v
      unfold m55_balun_v_aux m55_v_cm m55_v_dm
      rw [sub_self, mul_zero, add_zero, ← m55_mul_two v, mul_div_cancel_right v two_ne_zero]
    unfold m55_neutralizer_ixG m55_neutralizer_ixC
    rw [hvaux nt.k_G v_cm1, hvaux nt.k_G v_cm0, hvaux nt.k_C v_cm1, hvaux nt.k_C v_cm0,
        ← mul_assoc (nt.k_G / 2) nt.G_x _, ← mul_assoc (nt.k_C / 2) nt.C_x _,
        add_assoc (((pair.G_p - pair.G_n) / 2) * _) (((pair.C_p - pair.C_n) / 2) * _) _,
        add_comm (((pair.C_p - pair.C_n) / 2) * _) (((nt.k_G / 2) * nt.G_x) * _),
        ← add_assoc (((pair.G_p - pair.G_n) / 2) * _) (((nt.k_G / 2) * nt.G_x) * _) _,
        add_assoc,
        ← add_mul ((pair.G_p - pair.G_n) / 2) ((nt.k_G / 2) * nt.G_x) _,
        ← add_mul ((pair.C_p - pair.C_n) / 2) ((nt.k_C / 2) * nt.C_x) _]
    have hcG : (pair.G_p - pair.G_n) / 2 + (nt.k_G / 2) * nt.G_x = 0 := by
      rw [m55_div_mul_eq_mul_div nt.k_G nt.G_x 2, ← m55_add_div]
      have h0 : (pair.G_p - pair.G_n) + nt.k_G * nt.G_x = 0 :=
        m55_signed_tap_cancel pair.G_p pair.G_n hk
      rw [h0, m55_zero_div]
    have hcC : (pair.C_p - pair.C_n) / 2 + (nt.k_C / 2) * nt.C_x = 0 := by
      rw [m55_div_mul_eq_mul_div nt.k_C nt.C_x 2, ← m55_add_div]
      have h0 : (pair.C_p - pair.C_n) + nt.k_C * nt.C_x = 0 :=
        m55_signed_tap_cancel pair.C_p pair.C_n hk
      rw [h0, m55_zero_div]
    rw [hcG, hcC, zero_mul, zero_mul, add_zero]
  refine ⟨hGx_nn, hCx_nn, h_zero_cm, ?_⟩
  intro v_p0 v_p1 v_n0 v_n1
  have hE_nn : (0 : F) ≤ m55_compensated_energy pair nt v_p1 v_n1 := by
    unfold m55_compensated_energy
    exact add_nonneg
      (add_nonneg (m55_div_nonneg (mul_nonneg hCp (sq_nonneg _)) two_pos)
                  (m55_div_nonneg (mul_nonneg hCn (sq_nonneg _)) two_pos))
      (m55_div_nonneg (mul_nonneg hCx_nn (sq_nonneg _)) two_pos)
  have hQ_nn : (0 : F) ≤ m55_compensated_qdiss pair nt dt v_p0 v_p1 v_n0 v_n1 := by
    unfold m55_compensated_qdiss
    exact mul_nonneg (le_of_lt hdt)
      (add_nonneg
        (add_nonneg (mul_nonneg hGp (sq_nonneg _)) (mul_nonneg hGn (sq_nonneg _)))
        (mul_nonneg hGx_nn (sq_nonneg _)))
  refine ⟨hE_nn, hQ_nn, ?_⟩
  have hvaux_mid : ∀ k : F,
      m55_balun_v_aux k ((v_p1 + v_p0) / 2) ((v_n1 + v_n0) / 2) =
        (m55_balun_v_aux k v_p1 v_n1 + m55_balun_v_aux k v_p0 v_n0) / 2 := by
    intro k
    unfold m55_balun_v_aux
    rw [(invented_m55_cmdm_discrete_step_work_orthogonality 0 v_p0 v_p1 v_n0 v_n1 0 0).1,
        (invented_m55_cmdm_discrete_step_work_orthogonality 0 v_p0 v_p1 v_n0 v_n1 0 0).2.1]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, add_mul, div_mul_cancel _ two_ne_zero,
        mul_assoc (k / 2) _ 2, div_mul_cancel _ two_ne_zero, mul_add (k / 2),
        add_add_add_comm]
  have h_port_expand :
      ((v_p1 + v_p0) / 2) * m55_compensated_ip pair nt dt v_p0 v_p1 v_n0 v_n1 +
      ((v_n1 + v_n0) / 2) * m55_compensated_in pair nt dt v_p0 v_p1 v_n0 v_n1 =
      (((v_p1 + v_p0) / 2) * m55_pair_shunt_ip pair dt v_p0 v_p1 +
       ((v_n1 + v_n0) / 2) * m55_pair_shunt_in pair dt v_n0 v_n1) +
      (((m55_balun_v_aux nt.k_G v_p1 v_n1 + m55_balun_v_aux nt.k_G v_p0 v_n0) / 2) *
         m55_neutralizer_ixG nt v_p0 v_p1 v_n0 v_n1) +
      (((m55_balun_v_aux nt.k_C v_p1 v_n1 + m55_balun_v_aux nt.k_C v_p0 v_n0) / 2) *
         m55_neutralizer_ixC nt dt v_p0 v_p1 v_n0 v_n1) := by
    unfold m55_compensated_ip m55_compensated_in
    rw [mul_add ((v_p1 + v_p0) / 2), mul_add ((v_p1 + v_p0) / 2),
        mul_add ((v_n1 + v_n0) / 2), mul_add ((v_n1 + v_n0) / 2),
        add_add_add_comm, add_add_add_comm (_ * m55_pair_shunt_ip _ _ _ _) _ _ _,
        (m55_balun_kcl_mmf_and_tellegen nt.k_G ((v_p1 + v_p0) / 2) ((v_n1 + v_n0) / 2) _).2.2.2.2,
        (m55_balun_kcl_mmf_and_tellegen nt.k_C ((v_p1 + v_p0) / 2) ((v_n1 + v_n0) / 2) _).2.2.2.2,
        hvaux_mid nt.k_G, hvaux_mid nt.k_C]
  have h_rc_branch : ∀ (G C x0 x1 : F),
      dt * (((x1 + x0) / 2) * (G * ((x1 + x0) / 2) + C * ((x1 - x0) / dt))) =
        ((C * sq x1) / 2 - (C * sq x0) / 2) + dt * (G * sq ((x1 + x0) / 2)) := by
    intro G C x0 x1
    have h_res : ((x1 + x0) / 2) * (G * ((x1 + x0) / 2)) = G * sq ((x1 + x0) / 2) := by
      unfold sq
      rw [← mul_assoc, mul_comm _ G, mul_assoc]
    have h_cap : dt * (((x1 + x0) / 2) * (C * ((x1 - x0) / dt))) =
        (C * sq x1) / 2 - (C * sq x0) / 2 := by
      rw [midpoint_quadratic_diff C x1 x0]
      calc dt * (((x1 + x0) / 2) * (C * ((x1 - x0) / dt)))
        _ = (((x1 + x0) / 2) * C) * (dt * ((x1 - x0) / dt)) := by
            rw [← mul_assoc dt, mul_comm dt ((x1 + x0) / 2),
                mul_assoc ((x1 + x0) / 2) dt (C * ((x1 - x0) / dt)),
                ← mul_assoc dt C ((x1 - x0) / dt), mul_comm dt C,
                mul_assoc C dt ((x1 - x0) / dt), ← mul_assoc ((x1 + x0) / 2) C _]
        _ = (((x1 + x0) / 2) * C) * (x1 - x0) := by rw [mul_div_cancel_left _ hdt_ne]
        _ = C * (x1 - x0) * ((x1 + x0) / 2) := by
            rw [mul_comm ((x1 + x0) / 2) C, mul_assoc C ((x1 + x0) / 2) (x1 - x0),
                mul_comm ((x1 + x0) / 2) (x1 - x0), ← mul_assoc]
    rw [mul_add ((x1 + x0) / 2), mul_add dt, h_res, h_cap, add_comm]
  have h_p_work := h_rc_branch pair.G_p pair.C_p v_p0 v_p1
  have h_n_work := h_rc_branch pair.G_n pair.C_n v_n0 v_n1
  have h_xG_work :
      dt * (((m55_balun_v_aux nt.k_G v_p1 v_n1 + m55_balun_v_aux nt.k_G v_p0 v_n0) / 2) *
             m55_neutralizer_ixG nt v_p0 v_p1 v_n0 v_n1) =
        dt * (nt.G_x * sq ((m55_balun_v_aux nt.k_G v_p1 v_n1 + m55_balun_v_aux nt.k_G v_p0 v_n0) / 2)) := by
    unfold m55_neutralizer_ixG sq
    rw [← mul_assoc ((m55_balun_v_aux nt.k_G v_p1 v_n1 + m55_balun_v_aux nt.k_G v_p0 v_n0) / 2) nt.G_x _,
        mul_comm _ nt.G_x, mul_assoc nt.G_x]
  have h_xC_work :
      dt * (((m55_balun_v_aux nt.k_C v_p1 v_n1 + m55_balun_v_aux nt.k_C v_p0 v_n0) / 2) *
             m55_neutralizer_ixC nt dt v_p0 v_p1 v_n0 v_n1) =
        (nt.C_x * sq (m55_balun_v_aux nt.k_C v_p1 v_n1)) / 2 -
        (nt.C_x * sq (m55_balun_v_aux nt.k_C v_p0 v_n0)) / 2 := by
    have hc := h_rc_branch 0 nt.C_x (m55_balun_v_aux nt.k_C v_p0 v_n0) (m55_balun_v_aux nt.k_C v_p1 v_n1)
    rw [zero_mul, zero_add, zero_mul, mul_zero, add_zero] at hc
    exact hc
  rw [h_port_expand, mul_add dt, mul_add dt, mul_add dt]
  unfold m55_pair_shunt_ip m55_pair_shunt_in
  rw [h_p_work, h_n_work, h_xG_work, h_xC_work]
  unfold m55_compensated_energy m55_compensated_qdiss
  show ((pair.C_p * sq v_p1) / 2 + (pair.C_n * sq v_n1) / 2 +
          (nt.C_x * sq (m55_balun_v_aux nt.k_C v_p1 v_n1)) / 2 -
        ((pair.C_p * sq v_p0) / 2 + (pair.C_n * sq v_n0) / 2 +
          (nt.C_x * sq (m55_balun_v_aux nt.k_C v_p0 v_n0)) / 2)) +
       dt * (pair.G_p * sq ((v_p1 + v_p0) / 2) + pair.G_n * sq ((v_n1 + v_n0) / 2) +
             nt.G_x * sq ((m55_balun_v_aux nt.k_G v_p1 v_n1 + m55_balun_v_aux nt.k_G v_p0 v_n0) / 2)) = _
  rw [← sub_add_sub_comm ((pair.C_p * sq v_p1) / 2 + (pair.C_n * sq v_n1) / 2)
                         ((pair.C_p * sq v_p0) / 2 + (pair.C_n * sq v_n0) / 2),
      ← sub_add_sub_comm ((pair.C_p * sq v_p1) / 2) ((pair.C_p * sq v_p0) / 2),
      mul_add dt, mul_add dt,
      add_add_add_comm (_ + _) _ (_ + _) _,
      add_add_add_comm ((pair.C_p * sq v_p1) / 2 - (pair.C_p * sq v_p0) / 2)
                       ((pair.C_n * sq v_n1) / 2 - (pair.C_n * sq v_n0) / 2),
      add_comm ((nt.C_x * sq (m55_balun_v_aux nt.k_C v_p1 v_n1)) / 2 -
                (nt.C_x * sq (m55_balun_v_aux nt.k_C v_p0 v_n0)) / 2)
               (dt * (nt.G_x * _)),
      ← add_assoc]

/-! ### Part 5: Minimum Shunt Trim Capacitance & Sub-Shunt Fractional-Tap Balun Optimality -/

/-- Direct transformerless one-sided passive trim capacitances (`k_tap = 1` realization):
    `C_trim_p = max(0, C_n - C_p)` on `+` trace and `C_trim_n = max(0, C_p - C_n)` on `-` trace. -/
def m55_min_trim_cp [DecidableRel (fun a b : F => a < b)] (C_p C_n : F) : F :=
  maxF 0 (C_n - C_p)

def m55_min_trim_cn [DecidableRel (fun a b : F => a < b)] (C_p C_n : F) : F :=
  maxF 0 (C_p - C_n)

/-- **Flagship Theorem 6 (`invented_m55_minimum_shunt_trim_capacitance_optimality`)**:
    **Exact Minimum Added Direct-Shunt Trim Capacitance Theorem**:
    1. The asymmetric one-sided passive trim `(C_trim_p, C_trim_n) = (max(0, C_n - C_p), max(0, C_p - C_n))`
       satisfies `0 ≤ C_trim_p`, `0 ≤ C_trim_n`, exact zero capacitive asymmetry
       `(C_p + C_trim_p) - (C_n + C_trim_n) = 0`, **zero excess loading on the heavier line**
       (`C_trim_p = 0 ∨ C_trim_n = 0`), and total added capacitance
       `C_trim_p + C_trim_n = |C_p - C_n|`!
    2. **Global Optimality**: Every passive non-negative direct shunt trim `(0 ≤ C_add_p, 0 ≤ C_add_n)`
       that neutralizes capacitive mode conversion (`(C_p + C_add_p) - (C_n + C_add_n) = 0`) obeys
       the universal lower bound `|C_p - C_n| ≤ C_add_p + C_add_n`! -/
theorem invented_m55_minimum_shunt_trim_capacitance_optimality
    [DecidableRel (fun a b : F => a < b)] (C_p C_n : F) :
    let c_tp := m55_min_trim_cp C_p C_n
    let c_tn := m55_min_trim_cn C_p C_n
    (0 : F) ≤ c_tp ∧ (0 : F) ≤ c_tn ∧
    (c_tp = 0 ∨ c_tn = 0) ∧
    (C_p + c_tp) - (C_n + c_tn) = 0 ∧
    c_tp + c_tn = absF (C_p - C_n) ∧
    (∀ C_add_p C_add_n : F,
      (0 : F) ≤ C_add_p → (0 : F) ≤ C_add_n →
      (C_p + C_add_p) - (C_n + C_add_n) = 0 →
      absF (C_p - C_n) ≤ C_add_p + C_add_n) := by
  have h_tp_nn : (0 : F) ≤ m55_min_trim_cp C_p C_n := hyst_le_maxF_left 0 (C_n - C_p)
  have h_tn_nn : (0 : F) ≤ m55_min_trim_cn C_p C_n := hyst_le_maxF_left 0 (C_p - C_n)
  have h_cases :
      (m55_min_trim_cp C_p C_n = 0 ∨ m55_min_trim_cn C_p C_n = 0) ∧
      (C_p + m55_min_trim_cp C_p C_n) - (C_n + m55_min_trim_cn C_p C_n) = 0 ∧
      m55_min_trim_cp C_p C_n + m55_min_trim_cn C_p C_n = absF (C_p - C_n) := by
    unfold m55_min_trim_cp m55_min_trim_cn maxF
    by_cases h1 : (0 : F) < C_n - C_p
    · rw [if_pos h1]
      have h_not2 : ¬ ((0 : F) < C_p - C_n) := by
        apply hyst_not_lt_iff_le.mpr
        have hnn : (0 : F) ≤ -(C_p - C_n) := by rw [neg_sub]; exact le_of_lt h1
        exact nonpos_of_neg_nonneg hnn
      rw [if_neg h_not2]
      have h_eq_cn : C_p + (C_n - C_p) = C_n := by rw [add_comm C_p _, sub_add_cancel]
      have h_abs : absF (C_p - C_n) = C_n - C_p := by
        rw [absF_symm_sub, absF_of_nonneg (le_of_lt h1)]
      exact ⟨Or.inr rfl, by rw [h_eq_cn, add_zero, sub_self], by rw [add_zero, h_abs]⟩
    · rw [if_neg h1]
      have h_nn : (0 : F) ≤ C_p - C_n := by
        have h_np : C_n - C_p ≤ 0 := hyst_not_lt_iff_le.mp h1
        have hn := hyst_neg_le_neg h_np
        rw [neg_zero, neg_sub] at hn
        exact hn
      have h_max2 : (if (0 : F) < C_p - C_n then C_p - C_n else 0) = C_p - C_n := by
        by_cases h2 : (0 : F) < C_p - C_n
        · rw [if_pos h2]
        · rw [if_neg h2]
          exact (hyst_le_antisymm (hyst_not_lt_iff_le.mp h2) h_nn).symm
      rw [h_max2]
      have h_eq_cp : C_n + (C_p - C_n) = C_p := by rw [add_comm C_n _, sub_add_cancel]
      exact ⟨Or.inl rfl, by rw [add_zero, h_eq_cp, sub_self],
             by rw [zero_add, absF_of_nonneg h_nn]⟩
  refine ⟨h_tp_nn, h_tn_nn, h_cases.1, h_cases.2.1, h_cases.2.2, ?_⟩
  intro C_add_p C_add_n hp_nn hn_nn h_bal
  have h_diff_eq : C_p - C_n = C_add_n - C_add_p := by
    have h1 : (C_add_p - C_add_n) + (C_p - C_n) = 0 := by
      rw [add_comm, sub_add_sub_comm]
      exact h_bal
    have h2 := eq_neg_of_add_eq_zero h1
    rw [neg_sub] at h2
    exact h2
  rw [h_diff_eq]
  apply (absF_le_iff (C_add_n - C_add_p) (C_add_p + C_add_n)).mpr
  constructor
  · rw [neg_add, sub_eq_add_neg C_add_n C_add_p, add_comm C_add_n (-C_add_p)]
    have h_neg_le : -C_add_n ≤ C_add_n :=
      hyst_le_trans (by have h := hyst_neg_le_neg hn_nn; rw [neg_zero] at h; exact h) hn_nn
    exact hyst_add_le_add (le_refl (-C_add_p)) h_neg_le
  · rw [sub_eq_add_neg, add_comm C_add_p C_add_n]
    have h_neg_le : -C_add_p ≤ C_add_p :=
      hyst_le_trans (by have h := hyst_neg_le_neg hp_nn; rw [neg_zero] at h; exact h) hp_nn
    exact hyst_add_le_add (le_refl C_add_n) h_neg_le

/-- **Flagship Theorem 7 (`invented_m55_balun_tap_sub_shunt_dm_loading_and_rank1_passivity`)**:
    **Rank-1 Modal Cauchy-Schwarz Saturation & Sub-Shunt Differential-Mode Loading Theorem**:
    1. Any 1:1:`k` center-tapped balun branch `C_x` adds modal capacitances
       `(dC_cm = C_x, dC_cross = (k / 2) * C_x, dC_dm = (sq k / 4) * C_x)` satisfying exact
       **Rank-1 Cauchy-Schwarz Passivity Boundary Saturation** `dC_cm * dC_dm = sq dC_cross`!
    2. For asymmetric trace mismatch `C_p ≠ C_n`, choosing fractional tap `0 < k_tap < 1` on
       `m55_synthesize_neutralizer pair k_tap` neutralizes `CM → DM` conversion while adding
       Differential-Mode insertion capacitance `dC_dm = (k_tap / 4) * |C_p - C_n|`, which is
       **strictly smaller** than the `|C_p - C_n| / 4` Differential-Mode penalty of ANY
       transformerless direct-shunt trim! -/
theorem invented_m55_balun_tap_sub_shunt_dm_loading_and_rank1_passivity
    [DecidableRel (fun a b : F => a < b)]
    (pair : m55_AsymmetricDiffPair F) (hC_ne : pair.C_p - pair.C_n ≠ 0)
    {k_tap : F} (hk_pos : (0 : F) < k_tap) (hk_lt1 : k_tap < 1) :
    let nt := m55_synthesize_neutralizer pair k_tap
    let dC_cm := nt.C_x
    let dC_cross := (nt.k_C / 2) * nt.C_x
    let dC_dm := (sq nt.k_C / 4) * nt.C_x
    (dC_cm * dC_dm = sq dC_cross) ∧
    (dC_dm = (k_tap / 4) * absF (pair.C_p - pair.C_n)) ∧
    (dC_dm < absF (pair.C_p - pair.C_n) / 4) := by
  have hk_ne : k_tap ≠ 0 := ne_of_gt hk_pos
  let nt := m55_synthesize_neutralizer pair k_tap
  have h_rank1 : nt.C_x * ((sq nt.k_C / 4) * nt.C_x) = sq ((nt.k_C / 2) * nt.C_x) := by
    unfold sq
    apply eq_of_mul_right_cancel four_ne_zero
    have hL : (nt.C_x * (((nt.k_C * nt.k_C) / 4) * nt.C_x)) * 4 =
        (nt.k_C * nt.k_C) * (nt.C_x * nt.C_x) := by
      rw [← mul_assoc nt.C_x, mul_comm nt.C_x ((nt.k_C * nt.k_C) / 4),
          mul_assoc ((nt.k_C * nt.k_C) / 4) nt.C_x nt.C_x,
          m55_div_mul_eq_mul_div (nt.k_C * nt.k_C) (nt.C_x * nt.C_x) 4,
          div_mul_cancel _ four_ne_zero]
    have hR : (((nt.k_C / 2) * nt.C_x) * ((nt.k_C / 2) * nt.C_x)) * 4 =
        (nt.k_C * nt.k_C) * (nt.C_x * nt.C_x) := by
      rw [← m55_two_mul_two,
          mul_mul_mul_comm ((nt.k_C / 2) * nt.C_x) ((nt.k_C / 2) * nt.C_x) 2 2,
          m55_div_mul_eq_mul_div nt.k_C nt.C_x 2, div_mul_cancel _ two_ne_zero,
          mul_mul_mul_comm nt.k_C nt.C_x nt.k_C nt.C_x]
    exact hL.trans hR.symm
  have h_sq_kC : sq nt.k_C = sq k_tap := by
    show sq (if pair.C_p < pair.C_n then k_tap else -k_tap) = sq k_tap
    by_cases hlt : pair.C_p < pair.C_n
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      unfold sq
      exact neg_mul_neg k_tap k_tap
  have h_dC_dm : (sq nt.k_C / 4) * nt.C_x = (k_tap / 4) * absF (pair.C_p - pair.C_n) := by
    rw [h_sq_kC]
    show (sq k_tap / 4) * (absF (pair.C_p - pair.C_n) / k_tap) =
      (k_tap / 4) * absF (pair.C_p - pair.C_n)
    unfold sq
    apply eq_of_mul_right_cancel (mul_ne_zero four_ne_zero hk_ne)
    calc ((k_tap * k_tap) / 4 * (absF (pair.C_p - pair.C_n) / k_tap)) * (4 * k_tap)
      _ = (((k_tap * k_tap) / 4) * 4) * ((absF (pair.C_p - pair.C_n) / k_tap) * k_tap) :=
          mul_mul_mul_comm _ _ 4 k_tap
      _ = (k_tap * k_tap) * absF (pair.C_p - pair.C_n) := by
          rw [div_mul_cancel _ four_ne_zero, div_mul_cancel _ hk_ne]
      _ = ((k_tap / 4) * 4) * (absF (pair.C_p - pair.C_n) * k_tap) := by
          rw [div_mul_cancel _ four_ne_zero, mul_assoc k_tap k_tap _,
              mul_comm k_tap (absF (pair.C_p - pair.C_n))]
      _ = ((k_tap / 4) * absF (pair.C_p - pair.C_n)) * (4 * k_tap) :=
          (mul_mul_mul_comm _ _ 4 k_tap).symm
  have h_strict : (sq nt.k_C / 4) * nt.C_x < absF (pair.C_p - pair.C_n) / 4 := by
    rw [h_dC_dm]
    have h_abs_pos : (0 : F) < absF (pair.C_p - pair.C_n) := absF_pos_of_ne_zero hC_ne
    have h_k4_lt : k_tap / 4 < (1 : F) / 4 := by
      rw [div_eq_mul_inv k_tap 4, div_eq_mul_inv 1 4]
      exact mul_lt_mul_of_pos_right hk_lt1 (inv_pos four_pos)
    have h_mul := mul_lt_mul_of_pos_right h_k4_lt h_abs_pos
    rw [div_eq_mul_inv 1 4, one_mul, mul_comm (inv 4) _, ← div_eq_mul_inv] at h_mul
    exact h_mul
  exact ⟨h_rank1, h_dC_dm, h_strict⟩

/-! ### Part 6: Invented Circuit 2 — DC-Saturation-Free Active-Sense Hybrid Common-Mode Choke -/

/-- **Invented Circuit 2 (`m55_HybridActiveCMChoke`)**:
    High-current DC-saturation-free Hybrid Active-Sense Common-Mode Choke for SiC/GaN EV motor
    inverters, OBCs, and server power supplies:
    - Bifilar main power windings (`+` and `-`, `N_turns` each) wound on a miniature magnetic core
      with per-winding magnetizing inductance `L_m > 0` (`M = L_m`) and small leakage inductance
      `L_lk > 0` (`L_self = L_m + L_lk`).
    - Auxiliary 1:1 core-flux sense winding detects pure core magnetizing EMF
      `v_sense_cm = L_m * (di_p / dt + di_n / dt) = L_m * (di_cm / dt)`.
    - Active voltage-feedback amplifier of gain `A_cm` generates `v_inj = - A_cm * v_sense_cm`
      and injects `-v_inj` symmetrically in series with both lines, multiplying magnetizing
      Common-Mode blocking inductance by `(1 + A_cm)` while remaining completely invisible to
      Differential-Mode load currents! -/
structure m55_HybridActiveCMChoke (F : Type u) [OrderedField F] where
  L_m     : F
  L_lk    : F
  N_turns : F
  A_cm    : F

/-- Self-inductance of each bifilar main winding: `L_self = L_m + L_lk`. -/
def m55_choke_L_self (choke : m55_HybridActiveCMChoke F) : F :=
  choke.L_m + choke.L_lk

/-- Mutual inductance between the two bifilar main windings: `M = L_m`. -/
def m55_choke_M (choke : m55_HybridActiveCMChoke F) : F :=
  choke.L_m

/-- Net magnetic core Magnetomotive Force (Ampere-turns): `MMF_core = N * i_p + N * i_n`. -/
def m55_choke_core_mmf (choke : m55_HybridActiveCMChoke F) (i_p i_n : F) : F :=
  choke.N_turns * i_p + choke.N_turns * i_n

/-- Auxiliary 1:1 core-flux sense winding open-circuit voltage over discrete step `dt`:
    `v_sense_cm = L_m * ((i_p1 - i_p0) / dt) + L_m * ((i_n1 - i_n0) / dt)`. -/
def m55_choke_v_sense_cm (choke : m55_HybridActiveCMChoke F) (dt i_p0 i_p1 i_n0 i_n1 : F) : F :=
  choke.L_m * ((i_p1 - i_p0) / dt) + choke.L_m * ((i_n1 - i_n0) / dt)

/-- Active feedback amplifier output voltage: `v_inj = - (A_cm * v_sense_cm)`. -/
def m55_choke_v_inj (choke : m55_HybridActiveCMChoke F) (dt i_p0 i_p1 i_n0 i_n1 : F) : F :=
  -(choke.A_cm * m55_choke_v_sense_cm choke dt i_p0 i_p1 i_n0 i_n1)

/-- Terminal voltage drop across `+` power winding of the Hybrid Active CM Choke:
    `v_p = L_self * (di_p / dt) + M * (di_n / dt) - v_inj`. -/
def m55_choke_vp (choke : m55_HybridActiveCMChoke F) (dt i_p0 i_p1 i_n0 i_n1 : F) : F :=
  (m55_choke_L_self choke * ((i_p1 - i_p0) / dt) + m55_choke_M choke * ((i_n1 - i_n0) / dt)) -
  m55_choke_v_inj choke dt i_p0 i_p1 i_n0 i_n1

/-- Terminal voltage drop across `-` power winding of the Hybrid Active CM Choke:
    `v_n = M * (di_p / dt) + L_self * (di_n / dt) - v_inj`. -/
def m55_choke_vn (choke : m55_HybridActiveCMChoke F) (dt i_p0 i_p1 i_n0 i_n1 : F) : F :=
  (m55_choke_M choke * ((i_p1 - i_p0) / dt) + m55_choke_L_self choke * ((i_n1 - i_n0) / dt)) -
  m55_choke_v_inj choke dt i_p0 i_p1 i_n0 i_n1

/-- Synthesized effective Differential-Mode inductance: `L_dm_eff = 2 * L_lk` (gain-independent!). -/
def m55_choke_L_dm_eff (choke : m55_HybridActiveCMChoke F) : F :=
  2 * choke.L_lk

/-- Synthesized effective Common-Mode inductance:
    `L_cm_eff = ((1 + A_cm) * (2 * L_m) + L_lk) / 2`. -/
def m55_choke_L_cm_eff (choke : m55_HybridActiveCMChoke F) : F :=
  ((1 + choke.A_cm) * (2 * choke.L_m) + choke.L_lk) / 2

/-- Closed-loop effective modal stored energy functional of the Hybrid Active CM Choke. -/
def m55_choke_effective_energy (choke : m55_HybridActiveCMChoke F) (i_p i_n : F) : F :=
  (m55_choke_L_cm_eff choke * sq (m55_i_cm i_p i_n)) / 2 +
  (m55_choke_L_dm_eff choke * sq (m55_i_dm i_p i_n)) / 2

/-- **Flagship Theorem 8 (`invented_hybrid_active_cm_choke_inductance_multiplication_and_zero_dm_loading`)**:
    **Invented Circuit 2 — DC-Saturation-Free Active-Sense Hybrid Common-Mode Choke Synthesis**:
    From raw coupled-winding Faraday laws (`L_self = L_m + L_lk`, `M = L_m`) and active sense-inject
    feedback (`v_inj = - A_cm * v_sense_cm`) ALONE:
    1. **Exact Differential-Mode Flux Cancellation & Zero DC Core Saturation**:
       `MMF_core = N_turns * (i_p + i_n)`, which vanishes **identically** (`MMF_core = 0`) under
       arbitrarily large DC or AC Differential-Mode load current (`i_p = I_dm, i_n = -I_dm`)!
    2. **Exact Differential-Mode Decoupling & Zero DM Inductance Penalty**:
       `v_dm = (2 * L_lk) * (di_dm / dt)` (`L_dm_eff = 2 * L_lk`), completely independent of both
       magnetizing inductance `L_m` and active feedback gain `A_cm`!
    3. **Exact `(1 + A_cm)×` Active Common-Mode Inductance Multiplication**:
       `v_cm = (((1 + A_cm) * (2 * L_m) + L_lk) / 2) * (di_cm / dt)` (`L_cm_eff`), multiplying
       magnetizing Common-Mode blocking impedance by `(1 + A_cm)` with **zero** cross-mode coupling! -/
theorem invented_hybrid_active_cm_choke_inductance_multiplication_and_zero_dm_loading
    (choke : m55_HybridActiveCMChoke F) (dt i_p0 i_p1 i_n0 i_n1 I_dm : F) :
    let v_p := m55_choke_vp choke dt i_p0 i_p1 i_n0 i_n1
    let v_n := m55_choke_vn choke dt i_p0 i_p1 i_n0 i_n1
    let di_cm := m55_i_cm i_p1 i_n1 - m55_i_cm i_p0 i_n0
    let di_dm := m55_i_dm i_p1 i_n1 - m55_i_dm i_p0 i_n0
    (m55_choke_core_mmf choke i_p1 i_n1 = choke.N_turns * (i_p1 + i_n1)) ∧
    (m55_choke_core_mmf choke I_dm (-I_dm) = 0) ∧
    (m55_v_dm v_p v_n = m55_choke_L_dm_eff choke * (di_dm / dt)) ∧
    (m55_v_cm v_p v_n = m55_choke_L_cm_eff choke * (di_cm / dt)) := by
  have h_mmf : m55_choke_core_mmf choke i_p1 i_n1 = choke.N_turns * (i_p1 + i_n1) := by
    unfold m55_choke_core_mmf
    exact (mul_add choke.N_turns i_p1 i_n1).symm
  have h_mmf_dm : m55_choke_core_mmf choke I_dm (-I_dm) = 0 := by
    unfold m55_choke_core_mmf
    rw [← mul_add, add_neg_cancel, mul_zero]
  let dp := (i_p1 - i_p0) / dt
  let dn := (i_n1 - i_n0) / dt
  have h_dp_add_dn : dp + dn = (m55_i_cm i_p1 i_n1 - m55_i_cm i_p0 i_n0) / dt := by
    show (i_p1 - i_p0) / dt + (i_n1 - i_n0) / dt = ((i_p1 + i_n1) - (i_p0 + i_n0)) / dt
    rw [← m55_add_div, sub_add_sub_comm]
  have h_dp_sub_dn : dp - dn = (2 * (m55_i_dm i_p1 i_n1 - m55_i_dm i_p0 i_n0)) / dt := by
    show (i_p1 - i_p0) / dt - (i_n1 - i_n0) / dt =
      (2 * ((i_p1 - i_n1) / 2 - (i_p0 - i_n0) / 2)) / dt
    rw [← m55_sub_div (i_p1 - i_p0) (i_n1 - i_n0) dt,
        ← m55_sub_div (i_p1 - i_n1) (i_p0 - i_n0) 2,
        mul_div_cancel_left _ two_ne_zero, m55_sub_sub_sub_comm]
  have h_vdm :
      m55_v_dm (m55_choke_vp choke dt i_p0 i_p1 i_n0 i_n1)
               (m55_choke_vn choke dt i_p0 i_p1 i_n0 i_n1) =
        m55_choke_L_dm_eff choke * ((m55_i_dm i_p1 i_n1 - m55_i_dm i_p0 i_n0) / dt) := by
    unfold m55_v_dm m55_choke_vp m55_choke_vn m55_choke_L_self m55_choke_M m55_choke_L_dm_eff
    show ((choke.L_m + choke.L_lk) * dp + choke.L_m * dn - m55_choke_v_inj choke dt i_p0 i_p1 i_n0 i_n1) -
         (choke.L_m * dp + (choke.L_m + choke.L_lk) * dn - m55_choke_v_inj choke dt i_p0 i_p1 i_n0 i_n1) =
         (2 * choke.L_lk) * ((m55_i_dm i_p1 i_n1 - m55_i_dm i_p0 i_n0) / dt)
    rw [m55_sub_sub_sub_right,
        add_mul choke.L_m choke.L_lk dp, add_mul choke.L_m choke.L_lk dn,
        add_comm (choke.L_m * dp) (choke.L_lk * dp),
        add_assoc (choke.L_lk * dp) (choke.L_m * dp) (choke.L_m * dn),
        ← mul_add choke.L_m dp dn,
        ← add_assoc (choke.L_m * dp) (choke.L_m * dn) (choke.L_lk * dn),
        ← mul_add choke.L_m dp dn,
        add_comm (choke.L_m * (dp + dn)) (choke.L_lk * dn),
        m55_add_sub_add_right, ← mul_sub choke.L_lk dp dn, h_dp_sub_dn,
        ← m55_mul_div_assoc choke.L_lk, ← mul_assoc choke.L_lk 2 _,
        mul_comm choke.L_lk 2, m55_mul_div_assoc (2 * choke.L_lk)]
  have h_vcm :
      m55_v_cm (m55_choke_vp choke dt i_p0 i_p1 i_n0 i_n1)
               (m55_choke_vn choke dt i_p0 i_p1 i_n0 i_n1) =
        m55_choke_L_cm_eff choke * ((m55_i_cm i_p1 i_n1 - m55_i_cm i_p0 i_n0) / dt) := by
    unfold m55_v_cm m55_choke_vp m55_choke_vn m55_choke_L_self m55_choke_M
    unfold m55_choke_v_inj m55_choke_v_sense_cm m55_choke_L_cm_eff
    show (((choke.L_m + choke.L_lk) * dp + choke.L_m * dn - (-(choke.A_cm * (choke.L_m * dp + choke.L_m * dn)))) +
          (choke.L_m * dp + (choke.L_m + choke.L_lk) * dn - (-(choke.A_cm * (choke.L_m * dp + choke.L_m * dn))))) / 2 =
         (((1 + choke.A_cm) * (2 * choke.L_m) + choke.L_lk) / 2) *
           ((m55_i_cm i_p1 i_n1 - m55_i_cm i_p0 i_n0) / dt)
    rw [sub_eq_add_neg _ (-(choke.A_cm * _)), neg_neg,
        sub_eq_add_neg _ (-(choke.A_cm * _)), neg_neg,
        ← mul_add choke.L_m dp dn]
    have h_sum_wind :
        ((choke.L_m + choke.L_lk) * dp + choke.L_m * dn) +
        (choke.L_m * dp + (choke.L_m + choke.L_lk) * dn) =
        ((2 * choke.L_m) + choke.L_lk) * (dp + dn) := by
      rw [add_add_add_comm, ← add_mul (choke.L_m + choke.L_lk) choke.L_m dp,
          ← add_mul choke.L_m (choke.L_m + choke.L_lk) dn,
          add_comm (choke.L_m + choke.L_lk) choke.L_m,
          ← add_assoc choke.L_m choke.L_m choke.L_lk, ← m55_two_mul choke.L_m,
          ← mul_add ((2 * choke.L_m) + choke.L_lk) dp dn]
    have h_inj_two :
        choke.A_cm * (choke.L_m * (dp + dn)) + choke.A_cm * (choke.L_m * (dp + dn)) =
          (choke.A_cm * (2 * choke.L_m)) * (dp + dn) := by
      rw [← m55_two_mul (choke.A_cm * (choke.L_m * (dp + dn))),
          ← mul_assoc 2 choke.A_cm _, mul_comm 2 choke.A_cm,
          mul_assoc choke.A_cm 2 (choke.L_m * (dp + dn)),
          ← mul_assoc 2 choke.L_m (dp + dn), ← mul_assoc choke.A_cm (2 * choke.L_m) (dp + dn)]
    have h_coeff :
        choke.L_lk + ((2 * choke.L_m) + choke.A_cm * (2 * choke.L_m)) =
          (1 + choke.A_cm) * (2 * choke.L_m) + choke.L_lk := by
      rw [add_mul 1 choke.A_cm (2 * choke.L_m), one_mul, add_comm choke.L_lk _]
    rw [add_add_add_comm _ (choke.A_cm * _) _ (choke.A_cm * _),
        h_sum_wind, h_inj_two, ← add_mul,
        add_comm (2 * choke.L_m) choke.L_lk,
        add_assoc choke.L_lk (2 * choke.L_m) (choke.A_cm * (2 * choke.L_m)),
        h_coeff, h_dp_add_dn, m55_div_mul_eq_mul_div]
  exact ⟨h_mmf, h_mmf_dm, h_vdm, h_vcm⟩

/-! ### Part 7: Core Miniaturization Law, Closed-Loop Passivity & Stability Range `A_cm > -1`, and Complete Front-End Synthesis -/

/-- **Flagship Theorem 9 (`invented_m55_hybrid_active_cm_choke_core_reduction_and_passivity_iff`)**:
    **Exact `(1 + A_cm)×` Core Miniaturization, Closed-Loop Midpoint Energy Balance & Stability Range `A_cm > -1`**:
    1. **Core Volume / Inductance Reduction Law**: For any target passive core `L_m_target` and active
       gain `-1 < A_cm`, a miniaturized core `L_m_mini = L_m_target / (1 + A_cm)` with feedback gain
       `A_cm` synthesizes the **exact same** `L_cm_eff` as a `(1 + A_cm)×` larger passive core (`A_cm = 0`)!
    2. **Closed-Loop Discrete Midpoint Energy Identity**: Over any step `dt > 0`, exact two-wire port
       work equals `m55_choke_effective_energy choke i_p1 i_n1 - m55_choke_effective_energy choke i_p0 i_n0`.
    3. **Exact Closed-Loop Passivity & Unforced `L^2` Contraction Stability Range (`-1 < A_cm` iff)**:
       Given `0 < L_m`, `0 < R_cm`, and `0 < dt`, the closed-loop magnetizing energy barrier
       `(((1 + A_cm) * L_m) * sq i_cm) / 2` is strictly positive for all `i_cm ≠ 0` — AND the
       unforced discrete midpoint Common-Mode RL loop
       `(2 * ((1 + A_cm) * L_m) + dt * R_cm) * i_cm1 = (2 * ((1 + A_cm) * L_m) - dt * R_cm) * i_cm0`
       is nonsingular and strictly `L^2`-contractive (`sq i_cm1 < sq i_cm0` for every `i_cm0 ≠ 0`) —
       **if and only if `-1 < A_cm`**! -/
theorem invented_m55_hybrid_active_cm_choke_core_reduction_and_passivity_iff
    (choke : m55_HybridActiveCMChoke F) (L_m_target R_cm dt : F)
    (hLm : (0 : F) < choke.L_m) (hRcm : (0 : F) < R_cm) (hdt : (0 : F) < dt) :
    ((-1 : F) < choke.A_cm →
      m55_choke_L_cm_eff { L_m := L_m_target / (1 + choke.A_cm), L_lk := choke.L_lk,
                           N_turns := choke.N_turns, A_cm := choke.A_cm } =
      m55_choke_L_cm_eff { L_m := L_m_target, L_lk := choke.L_lk,
                           N_turns := choke.N_turns, A_cm := 0 }) ∧
    (∀ i_p0 i_p1 i_n0 i_n1 : F,
      dt * (m55_choke_vp choke dt i_p0 i_p1 i_n0 i_n1 * ((i_p1 + i_p0) / 2) +
            m55_choke_vn choke dt i_p0 i_p1 i_n0 i_n1 * ((i_n1 + i_n0) / 2)) =
        m55_choke_effective_energy choke i_p1 i_n1 -
        m55_choke_effective_energy choke i_p0 i_n0) ∧
    (((∀ i_cm : F, i_cm ≠ 0 → (0 : F) < (((1 + choke.A_cm) * choke.L_m) * sq i_cm) / 2) ↔
        (-1 : F) < choke.A_cm) ∧
     ((2 * ((1 + choke.A_cm) * choke.L_m) + dt * R_cm ≠ 0 ∧
       ∀ i_cm0 i_cm1 : F,
         (2 * ((1 + choke.A_cm) * choke.L_m) + dt * R_cm) * i_cm1 =
           (2 * ((1 + choke.A_cm) * choke.L_m) - dt * R_cm) * i_cm0 →
         i_cm0 ≠ 0 → sq i_cm1 < sq i_cm0) ↔
        (-1 : F) < choke.A_cm)) := by
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h1_pos_iff : (0 : F) < 1 + choke.A_cm ↔ (-1 : F) < choke.A_cm := by
    have h_eq : 1 + choke.A_cm = choke.A_cm - (-1) := by
      rw [sub_eq_add_neg, neg_neg, add_comm]
    rw [h_eq]
    exact ⟨lt_of_sub_pos, sub_pos_of_lt⟩
  have h_mini : (-1 : F) < choke.A_cm →
      m55_choke_L_cm_eff { L_m := L_m_target / (1 + choke.A_cm), L_lk := choke.L_lk,
                           N_turns := choke.N_turns, A_cm := choke.A_cm } =
      m55_choke_L_cm_eff { L_m := L_m_target, L_lk := choke.L_lk,
                           N_turns := choke.N_turns, A_cm := 0 } := by
    intro hA
    have h1A_ne : 1 + choke.A_cm ≠ 0 := ne_of_gt (h1_pos_iff.mpr hA)
    unfold m55_choke_L_cm_eff
    dsimp only
    rw [add_zero, one_mul, mul_comm 2 (L_m_target / (1 + choke.A_cm)),
        m55_div_mul_eq_mul_div L_m_target 2 (1 + choke.A_cm),
        mul_div_cancel_left _ h1A_ne, mul_comm L_m_target 2]
  have h_energy : ∀ i_p0 i_p1 i_n0 i_n1 : F,
      dt * (m55_choke_vp choke dt i_p0 i_p1 i_n0 i_n1 * ((i_p1 + i_p0) / 2) +
            m55_choke_vn choke dt i_p0 i_p1 i_n0 i_n1 * ((i_n1 + i_n0) / 2)) =
        m55_choke_effective_energy choke i_p1 i_n1 -
        m55_choke_effective_energy choke i_p0 i_n0 := by
    intro i_p0 i_p1 i_n0 i_n1
    have h_ch := invented_hybrid_active_cm_choke_inductance_multiplication_and_zero_dm_loading
      choke dt i_p0 i_p1 i_n0 i_n1 0
    have h_icm_mid :
        m55_i_cm ((i_p1 + i_p0) / 2) ((i_n1 + i_n0) / 2) =
          (m55_i_cm i_p1 i_n1 + m55_i_cm i_p0 i_n0) / 2 := by
      unfold m55_i_cm
      rw [← m55_add_div, add_add_add_comm]
    have h_idm_mid_exact :
        m55_i_dm ((i_p1 + i_p0) / 2) ((i_n1 + i_n0) / 2) =
          (m55_i_dm i_p1 i_n1 + m55_i_dm i_p0 i_n0) / 2 := by
      unfold m55_i_dm
      rw [← m55_sub_div (i_p1 + i_p0) (i_n1 + i_n0) 2,
          ← m55_add_div (i_p1 - i_n1) (i_p0 - i_n0) 2,
          sub_add_sub_comm]
    have h_ind_step : ∀ (L x0 x1 : F),
        dt * ((L * ((x1 - x0) / dt)) * ((x1 + x0) / 2)) =
          (L * sq x1) / 2 - (L * sq x0) / 2 := by
      intro L x0 x1
      rw [midpoint_quadratic_diff L x1 x0]
      calc dt * ((L * ((x1 - x0) / dt)) * ((x1 + x0) / 2))
        _ = (L * (dt * ((x1 - x0) / dt))) * ((x1 + x0) / 2) := by
            rw [← mul_assoc dt, ← mul_assoc dt L ((x1 - x0) / dt),
                mul_comm dt L, mul_assoc L dt ((x1 - x0) / dt)]
        _ = L * (x1 - x0) * ((x1 + x0) / 2) := by rw [mul_div_cancel_left _ hdt_ne]
    rw [m55_cmdm_power_orthogonality, h_ch.2.2.2, h_ch.2.2.1, h_icm_mid, h_idm_mid_exact,
        mul_add dt,
        h_ind_step (m55_choke_L_cm_eff choke) (m55_i_cm i_p0 i_n0) (m55_i_cm i_p1 i_n1),
        h_ind_step (m55_choke_L_dm_eff choke) (m55_i_dm i_p0 i_n0) (m55_i_dm i_p1 i_n1),
        sub_add_sub_comm]
    rfl
  have h_passivity_iff :
      (∀ i_cm : F, i_cm ≠ 0 → (0 : F) < (((1 + choke.A_cm) * choke.L_m) * sq i_cm) / 2) ↔
        (-1 : F) < choke.A_cm := by
    constructor
    · intro h_pos
      have h1 := h_pos 1 (ne_of_gt OrderedField.zero_lt_one)
      unfold sq at h1
      rw [mul_one, mul_one, div_eq_mul_inv] at h1
      have h2 : (0 : F) < (1 + choke.A_cm) * choke.L_m :=
        m55_pos_of_mul_pos_right h1 (inv_pos two_pos)
      exact h1_pos_iff.mp (m55_pos_of_mul_pos_right h2 hLm)
    · intro hA i_cm hicm
      have h1A : (0 : F) < 1 + choke.A_cm := h1_pos_iff.mpr hA
      exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos h1A hLm) (sq_pos_of_ne_zero hicm)) two_pos
  have h_contract_iff :
      (2 * ((1 + choke.A_cm) * choke.L_m) + dt * R_cm ≠ 0 ∧
       ∀ i_cm0 i_cm1 : F,
         (2 * ((1 + choke.A_cm) * choke.L_m) + dt * R_cm) * i_cm1 =
           (2 * ((1 + choke.A_cm) * choke.L_m) - dt * R_cm) * i_cm0 →
         i_cm0 ≠ 0 → sq i_cm1 < sq i_cm0) ↔
        (-1 : F) < choke.A_cm := by
    let a := 2 * ((1 + choke.A_cm) * choke.L_m)
    let b := dt * R_cm
    have hb_pos : (0 : F) < b := OrderedField.mul_pos hdt hRcm
    constructor
    · intro ⟨hab_ne, h_contr⟩
      have h_sq_lt : sq (a - b) < sq (a + b) :=
        h_contr (a + b) (a - b) (mul_comm (a + b) (a - b)) hab_ne
      have h_diff_pos : (0 : F) < sq (a + b) - sq (a - b) := sub_pos_of_lt h_sq_lt
      rw [m55_sq_add_sub_sq_sub a b] at h_diff_pos
      have hab_pos : (0 : F) < a * b := m55_pos_of_mul_pos_left h_diff_pos four_pos
      have ha_pos : (0 : F) < a := m55_pos_of_mul_pos_right hab_pos hb_pos
      have hLmag_pos : (0 : F) < (1 + choke.A_cm) * choke.L_m :=
        m55_pos_of_mul_pos_left ha_pos two_pos
      exact h1_pos_iff.mp (m55_pos_of_mul_pos_right hLmag_pos hLm)
    · intro hA
      have ha_pos : (0 : F) < a :=
        OrderedField.mul_pos two_pos (OrderedField.mul_pos (h1_pos_iff.mpr hA) hLm)
      have hab_pos : (0 : F) < a + b := add_pos ha_pos hb_pos
      refine ⟨ne_of_gt hab_pos, ?_⟩
      intro i_cm0 i_cm1 h_step hicm0
      have h_4ab : (0 : F) < 4 * (a * b) :=
        OrderedField.mul_pos four_pos (OrderedField.mul_pos ha_pos hb_pos)
      rw [← m55_sq_add_sub_sq_sub a b] at h_4ab
      have h_sq_ab : sq (a - b) < sq (a + b) := lt_of_sub_pos h_4ab
      have h_scaled := mul_lt_mul_of_pos_right h_sq_ab (sq_pos_of_ne_zero hicm0)
      have h_eq_sq : sq (a + b) * sq i_cm1 = sq (a - b) * sq i_cm0 := by
        rw [← m55_sq_mul (a + b) i_cm1, ← m55_sq_mul (a - b) i_cm0, h_step]
      rw [← h_eq_sq] at h_scaled
      have h_sq_pos : (0 : F) < sq (a + b) := sq_pos_of_ne_zero (ne_of_gt hab_pos)
      have h_inv := mul_lt_mul_of_pos_left h_scaled (inv_pos h_sq_pos)
      rw [← mul_assoc, inv_mul_cancel (ne_of_gt h_sq_pos), one_mul,
          ← mul_assoc, inv_mul_cancel (ne_of_gt h_sq_pos), one_mul] at h_inv
      exact h_inv
  exact ⟨h_mini, h_energy, h_passivity_iff, h_contract_iff⟩

/-- **Flagship Theorem 10 (`invented_m55_complete_emc_front_end_zero_dm_corruption_and_trajectory_conservation`)**:
    **Complete High-Speed / EV Inverter EMC Front-End Synthesis Theorem**:
    Cascading the Passive Cross-Coupled 1:1:`k` Balun Neutralizer (`nt := m55_synthesize_neutralizer pair k_tap`)
    with the DC-Saturation-Free Hybrid Active-Sense Common-Mode Choke (`choke`):
    1. **Zero `CM → DM` Shunt & Series Corruption + Zero DC Core Saturation**: Under ANY pure Common-Mode
       voltage surge `(v_cm0, v_cm1)` and ANY superimposed constant DC differential load current `I_DC`
       (`i_p = i_cm / 2 + I_DC`, `i_n = i_cm / 2 - I_DC`), neutralized shunt `i_dm = 0`, choke `v_dm = 0`,
       and DC differential current contributes **zero** core MMF (`MMF_core = N_turns * i_cm`)!
    2. **Strict Active Common-Mode Surge Slew Suppression**: For `0 < L_m`, `0 < L_lk`, `0 < A_cm`, and
       Common-Mode surge voltage `0 < V_cm_surge`, active feedback strictly reduces Common-Mode current
       slew rate `V_cm_surge / L_cm_eff(A_cm) < V_cm_surge / L_cm_eff(0)`!
    3. **Exact `K`-Step Variable-`dt` Global Trajectory First-Law Conservation**: Across any `K : Nat`
       discrete steps satisfying step balance `(U (k + 1) - U k) + dQ k = dW k` with non-negative step
       dissipation `0 ≤ dQ k`, `(U K - U 0) + cumTrajectorySum dQ K = cumTrajectorySum dW K` and
       `0 ≤ cumTrajectorySum dQ K`! -/
theorem invented_m55_complete_emc_front_end_zero_dm_corruption_and_trajectory_conservation
    [DecidableRel (fun a b : F => a < b)]
    (pair : m55_AsymmetricDiffPair F) (choke : m55_HybridActiveCMChoke F)
    (hGp : (0 : F) ≤ pair.G_p) (hGn : (0 : F) ≤ pair.G_n)
    (hCp : (0 : F) ≤ pair.C_p) (hCn : (0 : F) ≤ pair.C_n)
    (hLm : (0 : F) < choke.L_m) (hLlk : (0 : F) < choke.L_lk) (hAcm : (0 : F) < choke.A_cm)
    {k_tap dt V_cm_surge : F} (hk : (0 : F) < k_tap) (hdt : (0 : F) < dt)
    (hVsurge : (0 : F) < V_cm_surge)
    (v_cm0 v_cm1 i_cm0 i_cm1 I_DC : F)
    (K : Nat) (U dQ dW : Nat → F)
    (h_step : ∀ k : Nat, (U (k + 1) - U k) + dQ k = dW k)
    (h_dQ_nn : ∀ k : Nat, (0 : F) ≤ dQ k) :
    let nt := m55_synthesize_neutralizer pair k_tap
    let choke_passive : m55_HybridActiveCMChoke F :=
      { L_m := choke.L_m, L_lk := choke.L_lk, N_turns := choke.N_turns, A_cm := 0 }
    let ip0 := m55_ip_from_modal i_cm0 I_DC
    let in0 := m55_in_from_modal i_cm0 I_DC
    let ip1 := m55_ip_from_modal i_cm1 I_DC
    let in1 := m55_in_from_modal i_cm1 I_DC
    (m55_i_dm (m55_compensated_ip pair nt dt v_cm0 v_cm1 v_cm0 v_cm1)
              (m55_compensated_in pair nt dt v_cm0 v_cm1 v_cm0 v_cm1) = 0) ∧
    (m55_choke_core_mmf choke ip1 in1 = choke.N_turns * i_cm1) ∧
    (m55_v_dm (m55_choke_vp choke dt ip0 ip1 in0 in1)
              (m55_choke_vn choke dt ip0 ip1 in0 in1) = 0) ∧
    (V_cm_surge / m55_choke_L_cm_eff choke < V_cm_surge / m55_choke_L_cm_eff choke_passive) ∧
    ((U K - U 0) + cumTrajectorySum dQ K = cumTrajectorySum dW K ∧
     (0 : F) ≤ cumTrajectorySum dQ K) := by
  let nt := m55_synthesize_neutralizer pair k_tap
  let choke_passive : m55_HybridActiveCMChoke F :=
    { L_m := choke.L_m, L_lk := choke.L_lk, N_turns := choke.N_turns, A_cm := 0 }
  have h_nt := invented_passive_lattice_neutralizer_exact_zero_mode_conversion
    pair hGp hGn hCp hCn hk hdt
  have h_ch := invented_hybrid_active_cm_choke_inductance_multiplication_and_zero_dm_loading
    choke dt (m55_ip_from_modal i_cm0 I_DC) (m55_ip_from_modal i_cm1 I_DC)
             (m55_in_from_modal i_cm0 I_DC) (m55_in_from_modal i_cm1 I_DC) I_DC
  have h_mmf_dc :
      m55_choke_core_mmf choke (m55_ip_from_modal i_cm1 I_DC) (m55_in_from_modal i_cm1 I_DC) =
        choke.N_turns * i_cm1 := by
    rw [h_ch.1]
    show choke.N_turns * m55_i_cm (m55_ip_from_modal i_cm1 I_DC) (m55_in_from_modal i_cm1 I_DC) =
      choke.N_turns * i_cm1
    rw [m55_i_cm_roundtrip]
  have h_vdm_dc :
      m55_v_dm (m55_choke_vp choke dt (m55_ip_from_modal i_cm0 I_DC) (m55_ip_from_modal i_cm1 I_DC)
                                      (m55_in_from_modal i_cm0 I_DC) (m55_in_from_modal i_cm1 I_DC))
               (m55_choke_vn choke dt (m55_ip_from_modal i_cm0 I_DC) (m55_ip_from_modal i_cm1 I_DC)
                                      (m55_in_from_modal i_cm0 I_DC) (m55_in_from_modal i_cm1 I_DC)) = 0 := by
    rw [h_ch.2.2.1, m55_i_dm_roundtrip, m55_i_dm_roundtrip, sub_self, m55_zero_div, mul_zero]
  have h_slew :
      V_cm_surge / m55_choke_L_cm_eff choke < V_cm_surge / m55_choke_L_cm_eff choke_passive := by
    have hL0_pos : (0 : F) < m55_choke_L_cm_eff choke_passive := by
      unfold m55_choke_L_cm_eff
      dsimp only
      rw [add_zero, one_mul]
      exact div_pos (add_pos (OrderedField.mul_pos two_pos hLm) hLlk) two_pos
    have h_diff_L :
        m55_choke_L_cm_eff choke - m55_choke_L_cm_eff choke_passive =
          choke.A_cm * choke.L_m := by
      unfold m55_choke_L_cm_eff
      dsimp only
      rw [add_zero, one_mul, ← m55_sub_div, m55_add_sub_add_right,
          add_mul 1 choke.A_cm (2 * choke.L_m), one_mul,
          add_comm (2 * choke.L_m) _, add_sub_cancel,
          ← mul_assoc choke.A_cm 2 choke.L_m, mul_comm choke.A_cm 2,
          mul_assoc 2 choke.A_cm choke.L_m, mul_comm 2 (choke.A_cm * choke.L_m),
          mul_div_cancel_right _ two_ne_zero]
    have hL_gt : m55_choke_L_cm_eff choke_passive < m55_choke_L_cm_eff choke := by
      apply lt_of_sub_pos
      rw [h_diff_L]
      exact OrderedField.mul_pos hAcm hLm
    have hLA_pos : (0 : F) < m55_choke_L_cm_eff choke := OrderedField.lt_trans hL0_pos hL_gt
    have h_inv_diff :
        inv (m55_choke_L_cm_eff choke_passive) - inv (m55_choke_L_cm_eff choke) =
          (m55_choke_L_cm_eff choke - m55_choke_L_cm_eff choke_passive) *
            (inv (m55_choke_L_cm_eff choke) * inv (m55_choke_L_cm_eff choke_passive)) := by
      rw [sub_mul, ← mul_assoc (m55_choke_L_cm_eff choke),
          mul_inv_cancel (ne_of_gt hLA_pos), one_mul,
          mul_comm (inv (m55_choke_L_cm_eff choke)) (inv (m55_choke_L_cm_eff choke_passive)),
          ← mul_assoc (m55_choke_L_cm_eff choke_passive),
          mul_inv_cancel (ne_of_gt hL0_pos), one_mul]
    have h_inv_lt : inv (m55_choke_L_cm_eff choke) < inv (m55_choke_L_cm_eff choke_passive) := by
      apply lt_of_sub_pos
      rw [h_inv_diff]
      exact OrderedField.mul_pos (sub_pos_of_lt hL_gt)
        (OrderedField.mul_pos (inv_pos hLA_pos) (inv_pos hL0_pos))
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left h_inv_lt hVsurge
  have h_cum_nn : ∀ n : Nat, (0 : F) ≤ cumTrajectorySum dQ n := by
    intro n
    induction n with
    | zero => exact le_refl 0
    | succ m ih => exact add_nonneg ih (h_dQ_nn m)
  exact ⟨h_nt.2.2.1 v_cm0 v_cm1, h_mmf_dc, h_vdm_dc, h_slew,
         ⟨simulator_trajectory_conservation K U dQ dW h_step, h_cum_nn K⟩⟩



/-! ### 55.x Multi-Carrier Zobel Gamma-Section, `SL(2, K)` ABCD & Clarke Drift-Invariance Lemmas -/

structure M55NoFAbcd (K : Type u) where
  A : K
  B : K
  C : K
  D : K

def m55_nof_abcdMul {K : Type u} [NonOrderedField K]
    (m1 m2 : M55NoFAbcd K) : M55NoFAbcd K :=
  ⟨m1.A * m2.A + m1.B * m2.C, m1.A * m2.B + m1.B * m2.D,
   m1.C * m2.A + m1.D * m2.C, m1.C * m2.B + m1.D * m2.D⟩

def m55_nof_abcdDet {K : Type u} [NonOrderedField K]
    (m : M55NoFAbcd K) : K :=
  m.A * m.D - m.B * m.C

def m55_nof_abcdSeries {K : Type u} [NonOrderedField K] (Z : K) : M55NoFAbcd K :=
  ⟨NonOrderedField.one, Z, NonOrderedField.zero, NonOrderedField.one⟩

def m55_nof_abcdShunt {K : Type u} [NonOrderedField K] (Y : K) : M55NoFAbcd K :=
  ⟨NonOrderedField.one, NonOrderedField.zero, Y, NonOrderedField.one⟩

private theorem m55_nof_neg_add {K : Type u} [NonOrderedField K]
    (x z : K) : -(x + z) = (-x) + (-z) := by
  symm
  apply NonOrderedField.eq_neg_of_add_eq_zero
  calc (x + z) + ((-x) + (-z))
    _ = (x + (z + (-z))) + (-x) := by
      rw [NonOrderedField.add_comm (-x) (-z), ← NonOrderedField.add_assoc,
          NonOrderedField.add_assoc x z (-z)]
    _ = (x + NonOrderedField.zero) + (-x) := by rw [NonOrderedField.add_neg_cancel]
    _ = x + (-x) := by rw [NonOrderedField.add_zero]
    _ = 0 := NonOrderedField.add_neg_cancel x

private theorem m55_nof_add_sub_add_left {K : Type u} [NonOrderedField K]
    (x y z : K) : ((x + y) - (x + z)) = y - z := by
  rw [NonOrderedField.sub_eq_add_neg, m55_nof_neg_add x z,
      NonOrderedField.add_comm x y,
      NonOrderedField.add_assoc y x ((-x) + (-z)),
      ← NonOrderedField.add_assoc x (-x) (-z),
      NonOrderedField.add_neg_cancel, NonOrderedField.zero_add,
      ← NonOrderedField.sub_eq_add_neg]

private theorem m55_nof_mul_sub {K : Type u} [NonOrderedField K]
    (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.left_distrib,
      NonOrderedField.mul_neg, ← NonOrderedField.sub_eq_add_neg]

private theorem m55_nof_sub_mul {K : Type u} [NonOrderedField K]
    (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [NonOrderedField.mul_comm (a - b) c, m55_nof_mul_sub,
      NonOrderedField.mul_comm c a, NonOrderedField.mul_comm c b]

private theorem m55_nof_det_pair_rearrange {K : Type u} [NonOrderedField K]
    (p q r s : K) : (p + q) - (r + s) = (p - r) - (s - q) := by
  rw [NonOrderedField.sub_eq_add_neg (p + q) (r + s), m55_nof_neg_add r s,
      NonOrderedField.sub_eq_add_neg p r,
      NonOrderedField.sub_eq_add_neg (p + -r) (s - q),
      NonOrderedField.sub_eq_add_neg s q,
      m55_nof_neg_add s (-q),
      NonOrderedField.neg_neg q]
  calc (p + q) + (-r + -s)
    _ = p + (q + (-r + -s)) := NonOrderedField.add_assoc p q (-r + -s)
    _ = p + ((-r + -s) + q) := by rw [NonOrderedField.add_comm q (-r + -s)]
    _ = p + (-r + (-s + q)) := by rw [NonOrderedField.add_assoc (-r) (-s) q]
    _ = (p + -r) + (-s + q) := (NonOrderedField.add_assoc p (-r) (-s + q)).symm

/-- 1. **Series/Shunt `SL(2, K)` ABCD 2-Port Cascade Determinant Law (`NonOrderedField K`)**. -/
theorem m55_nof_abcd_series_shunt_sl2_det {K : Type u} [NonOrderedField K]
    (m1 m2 : M55NoFAbcd K) (Z Y : K) :
    m55_nof_abcdDet (m55_nof_abcdSeries Z) = NonOrderedField.one ∧
    m55_nof_abcdDet (m55_nof_abcdShunt Y) = NonOrderedField.one ∧
    m55_nof_abcdDet (m55_nof_abcdMul m1 m2) = m55_nof_abcdDet m1 * m55_nof_abcdDet m2 := by
  have hS : m55_nof_abcdDet (m55_nof_abcdSeries Z) = NonOrderedField.one := by
    show NonOrderedField.one * NonOrderedField.one - Z * 0 = NonOrderedField.one
    rw [NonOrderedField.one_mul, NonOrderedField.mul_zero,
        NonOrderedField.sub_eq_add_neg, NonOrderedField.neg_zero]
    exact NonOrderedField.add_zero _
  have hP : m55_nof_abcdDet (m55_nof_abcdShunt Y) = NonOrderedField.one := by
    show NonOrderedField.one * NonOrderedField.one - 0 * Y = NonOrderedField.one
    rw [NonOrderedField.one_mul, NonOrderedField.zero_mul,
        NonOrderedField.sub_eq_add_neg, NonOrderedField.neg_zero]
    exact NonOrderedField.add_zero _
  have hM : m55_nof_abcdDet (m55_nof_abcdMul m1 m2) = m55_nof_abcdDet m1 * m55_nof_abcdDet m2 := by
    unfold m55_nof_abcdDet m55_nof_abcdMul
    have hL1 : (m1.A * m2.A + m1.B * m2.C) * (m1.C * m2.B + m1.D * m2.D) =
        ((m1.A * m1.C) * (m2.A * m2.B) + (m1.B * m1.D) * (m2.C * m2.D)) +
        ((m1.A * m1.D) * (m2.A * m2.D) + (m1.B * m1.C) * (m2.B * m2.C)) := by
      rw [NonOrderedField.right_distrib, NonOrderedField.left_distrib, NonOrderedField.left_distrib,
          NonOrderedField.mul_mul_mul_comm m1.A m2.A m1.C m2.B,
          NonOrderedField.mul_mul_mul_comm m1.A m2.A m1.D m2.D,
          NonOrderedField.mul_mul_mul_comm m1.B m2.C m1.C m2.B,
          NonOrderedField.mul_mul_mul_comm m1.B m2.C m1.D m2.D,
          NonOrderedField.mul_comm m2.C m2.B]
      calc ((m1.A * m1.C) * (m2.A * m2.B) + (m1.A * m1.D) * (m2.A * m2.D)) +
           ((m1.B * m1.C) * (m2.B * m2.C) + (m1.B * m1.D) * (m2.C * m2.D))
        _ = (m1.A * m1.C) * (m2.A * m2.B) + ((m1.A * m1.D) * (m2.A * m2.D) +
            ((m1.B * m1.C) * (m2.B * m2.C) + (m1.B * m1.D) * (m2.C * m2.D))) :=
            NonOrderedField.add_assoc _ _ _
        _ = (m1.A * m1.C) * (m2.A * m2.B) + (((m1.B * m1.D) * (m2.C * m2.D) +
            (m1.B * m1.C) * (m2.B * m2.C)) + (m1.A * m1.D) * (m2.A * m2.D)) := by
            rw [NonOrderedField.add_comm ((m1.A * m1.D) * (m2.A * m2.D)) _,
                NonOrderedField.add_comm ((m1.B * m1.C) * (m2.B * m2.C)) _]
        _ = (m1.A * m1.C) * (m2.A * m2.B) + ((m1.B * m1.D) * (m2.C * m2.D) +
            ((m1.A * m1.D) * (m2.A * m2.D) + (m1.B * m1.C) * (m2.B * m2.C))) := by
            rw [NonOrderedField.add_assoc,
                NonOrderedField.add_comm ((m1.B * m1.C) * (m2.B * m2.C)) _]
        _ = ((m1.A * m1.C) * (m2.A * m2.B) + (m1.B * m1.D) * (m2.C * m2.D)) +
            ((m1.A * m1.D) * (m2.A * m2.D) + (m1.B * m1.C) * (m2.B * m2.C)) :=
            (NonOrderedField.add_assoc _ _ _).symm
    have hL2 : (m1.A * m2.B + m1.B * m2.D) * (m1.C * m2.A + m1.D * m2.C) =
        ((m1.A * m1.C) * (m2.A * m2.B) + (m1.B * m1.D) * (m2.C * m2.D)) +
        ((m1.A * m1.D) * (m2.B * m2.C) + (m1.B * m1.C) * (m2.A * m2.D)) := by
      rw [NonOrderedField.right_distrib, NonOrderedField.left_distrib, NonOrderedField.left_distrib,
          NonOrderedField.mul_mul_mul_comm m1.A m2.B m1.C m2.A,
          NonOrderedField.mul_mul_mul_comm m1.A m2.B m1.D m2.C,
          NonOrderedField.mul_mul_mul_comm m1.B m2.D m1.C m2.A,
          NonOrderedField.mul_mul_mul_comm m1.B m2.D m1.D m2.C,
          NonOrderedField.mul_comm m2.B m2.A, NonOrderedField.mul_comm m2.D m2.A,
          NonOrderedField.mul_comm m2.D m2.C]
      calc ((m1.A * m1.C) * (m2.A * m2.B) + (m1.A * m1.D) * (m2.B * m2.C)) +
           ((m1.B * m1.C) * (m2.A * m2.D) + (m1.B * m1.D) * (m2.C * m2.D))
        _ = (m1.A * m1.C) * (m2.A * m2.B) + ((m1.A * m1.D) * (m2.B * m2.C) +
            ((m1.B * m1.C) * (m2.A * m2.D) + (m1.B * m1.D) * (m2.C * m2.D))) :=
            NonOrderedField.add_assoc _ _ _
        _ = (m1.A * m1.C) * (m2.A * m2.B) + (((m1.B * m1.D) * (m2.C * m2.D) +
            (m1.B * m1.C) * (m2.A * m2.D)) + (m1.A * m1.D) * (m2.B * m2.C)) := by
            rw [NonOrderedField.add_comm ((m1.A * m1.D) * (m2.B * m2.C)) _,
                NonOrderedField.add_comm ((m1.B * m1.C) * (m2.A * m2.D)) _]
        _ = (m1.A * m1.C) * (m2.A * m2.B) + ((m1.B * m1.D) * (m2.C * m2.D) +
            ((m1.A * m1.D) * (m2.B * m2.C) + (m1.B * m1.C) * (m2.A * m2.D))) := by
            rw [NonOrderedField.add_assoc,
                NonOrderedField.add_comm ((m1.B * m1.C) * (m2.A * m2.D)) _]
        _ = ((m1.A * m1.C) * (m2.A * m2.B) + (m1.B * m1.D) * (m2.C * m2.D)) +
            ((m1.A * m1.D) * (m2.B * m2.C) + (m1.B * m1.C) * (m2.A * m2.D)) :=
            (NonOrderedField.add_assoc _ _ _).symm
    rw [hL1, hL2, m55_nof_add_sub_add_left,
        m55_nof_sub_mul, m55_nof_mul_sub, m55_nof_mul_sub]
    exact m55_nof_det_pair_rearrange _ _ _ _
  exact ⟨hS, hP, hM⟩

/-- 2. **Zobel Gamma-Section Unit Determinant & Reflection Zero (`NonOrderedField K`)**. -/
theorem m55_nof_zobel_gamma_section_unit_det {K : Type u} [NonOrderedField K]
    (Z Y R : K) (hZ : Z * Y = NonOrderedField.one) (hmatch : Z = R) :
    let gamma := m55_nof_abcdMul (m55_nof_abcdSeries Z) (m55_nof_abcdShunt Y)
    m55_nof_abcdDet gamma = NonOrderedField.one ∧
    gamma.A = NonOrderedField.one + NonOrderedField.one ∧
    gamma.B = R ∧
    gamma.C = Y ∧
    gamma.D = NonOrderedField.one := by
  intro gamma
  have hS := m55_nof_abcd_series_shunt_sl2_det (m55_nof_abcdSeries Z) (m55_nof_abcdShunt Y) Z Y
  have hdet : m55_nof_abcdDet gamma = NonOrderedField.one := by
    rw [hS.2.2, hS.1, hS.2.1, NonOrderedField.one_mul]
  have hA : gamma.A = NonOrderedField.one + NonOrderedField.one := by
    show NonOrderedField.one * NonOrderedField.one + Z * Y =
         NonOrderedField.one + NonOrderedField.one
    rw [NonOrderedField.one_mul, hZ]
  have hB : gamma.B = R := by
    show NonOrderedField.one * (0 : K) + Z * NonOrderedField.one = R
    rw [NonOrderedField.mul_zero, NonOrderedField.mul_one, hmatch]
    exact NonOrderedField.zero_add _
  have hC : gamma.C = Y := by
    show (0 : K) * NonOrderedField.one + NonOrderedField.one * Y = Y
    rw [NonOrderedField.zero_mul, NonOrderedField.one_mul]
    exact NonOrderedField.zero_add _
  have hD : gamma.D = NonOrderedField.one := by
    show (0 : K) * (0 : K) + NonOrderedField.one * NonOrderedField.one =
         NonOrderedField.one
    rw [NonOrderedField.zero_mul, NonOrderedField.one_mul]
    exact NonOrderedField.zero_add _
  exact ⟨hdet, hA, hB, hC, hD⟩

def m55_nof_clarkeZero {K : Type u} [NonOrderedField K] (inv3 xa xb xc : K) : K :=
  ((xa + xb) + xc) * inv3

def m55_nof_clarkeAlpha {K : Type u} [NonOrderedField K] (inv3 xa xb xc : K) : K :=
  (((NonOrderedField.one + NonOrderedField.one) * xa - xb) - xc) * inv3

/-- 3. **Clarke Common-Mode Stock-Ratio Drift Invariance (`NonOrderedField K`)**. -/
theorem m55_nof_clarke_common_mode_drift_invariance {K : Type u} [NonOrderedField K]
    (inv3 α xa xb xc : K)
    (h3 : ((NonOrderedField.one + NonOrderedField.one) + NonOrderedField.one) * inv3 =
          NonOrderedField.one)
    (hα : α ≠ 0) :
    (m55_nof_clarkeZero inv3 (α * xa) (α * xb) (α * xc)) / α = m55_nof_clarkeZero inv3 xa xb xc ∧
    (m55_nof_clarkeAlpha inv3 (α * xa) (α * xb) (α * xc)) / α = m55_nof_clarkeAlpha inv3 xa xb xc ∧
    m55_nof_clarkeZero inv3 xa xb xc + m55_nof_clarkeAlpha inv3 xa xb xc = xa := by
  have h_zero : m55_nof_clarkeZero inv3 (α * xa) (α * xb) (α * xc) =
      α * m55_nof_clarkeZero inv3 xa xb xc := by
    unfold m55_nof_clarkeZero
    rw [← NonOrderedField.left_distrib α xa xb,
        ← NonOrderedField.left_distrib α (xa + xb) xc,
        NonOrderedField.mul_assoc α ((xa + xb) + xc) inv3]
  have h_alpha : m55_nof_clarkeAlpha inv3 (α * xa) (α * xb) (α * xc) =
      α * m55_nof_clarkeAlpha inv3 xa xb xc := by
    unfold m55_nof_clarkeAlpha
    have h2 : (NonOrderedField.one + NonOrderedField.one) * (α * xa) =
        α * ((NonOrderedField.one + NonOrderedField.one) * xa) := by
      rw [← NonOrderedField.mul_assoc (NonOrderedField.one + NonOrderedField.one) α xa,
          NonOrderedField.mul_comm (NonOrderedField.one + NonOrderedField.one) α,
          NonOrderedField.mul_assoc α (NonOrderedField.one + NonOrderedField.one) xa]
    rw [h2, ← m55_nof_mul_sub α ((NonOrderedField.one + NonOrderedField.one) * xa) xb,
        ← m55_nof_mul_sub α (((NonOrderedField.one + NonOrderedField.one) * xa) - xb) xc,
        NonOrderedField.mul_assoc α _ inv3]
  have h_div_cancel : ∀ x : K, (α * x) / α = x := fun x => by
    apply NonOrderedField.eq_of_mul_left_cancel hα
    rw [NonOrderedField.mul_div_cancel_left (α * x) hα]
  have h_rec : m55_nof_clarkeZero inv3 xa xb xc + m55_nof_clarkeAlpha inv3 xa xb xc = xa := by
    unfold m55_nof_clarkeZero m55_nof_clarkeAlpha
    rw [← NonOrderedField.right_distrib]
    have hsub1 : ∀ p q r : K, p + (q - r) = (p + q) - r := fun p q r => by
      rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.sub_eq_add_neg,
          ← NonOrderedField.add_assoc]
    have hcancel : ∀ p q : K, (p + q) - q = p := fun p q => by
      rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.add_assoc,
          NonOrderedField.add_neg_cancel, NonOrderedField.add_zero]
    have hsum : ((xa + xb) + xc) + (((NonOrderedField.one + NonOrderedField.one) * xa - xb) - xc) =
        ((NonOrderedField.one + NonOrderedField.one) + NonOrderedField.one) * xa := by
      rw [hsub1, hsub1,
          NonOrderedField.add_assoc (xa + xb) xc ((NonOrderedField.one + NonOrderedField.one) * xa),
          NonOrderedField.add_comm xc ((NonOrderedField.one + NonOrderedField.one) * xa),
          ← NonOrderedField.add_assoc (xa + xb) ((NonOrderedField.one + NonOrderedField.one) * xa) xc]
      calc (xa + xb + (NonOrderedField.one + NonOrderedField.one) * xa) + xc - xb - xc
        _ = xa + xb + (NonOrderedField.one + NonOrderedField.one) * xa - xb := by
          rw [NonOrderedField.sub_eq_add_neg, NonOrderedField.sub_eq_add_neg,
              NonOrderedField.add_assoc, NonOrderedField.add_comm (-xb) (-xc),
              ← NonOrderedField.add_assoc,
              NonOrderedField.add_assoc (xa + xb + (NonOrderedField.one + NonOrderedField.one) * xa) xc (-xc),
              NonOrderedField.add_neg_cancel, NonOrderedField.add_zero,
              ← NonOrderedField.sub_eq_add_neg]
        _ = (xa + (NonOrderedField.one + NonOrderedField.one) * xa) + xb - xb := by
          rw [NonOrderedField.add_assoc xa xb ((NonOrderedField.one + NonOrderedField.one) * xa),
              NonOrderedField.add_comm xb ((NonOrderedField.one + NonOrderedField.one) * xa),
              ← NonOrderedField.add_assoc xa ((NonOrderedField.one + NonOrderedField.one) * xa) xb]
        _ = xa + (NonOrderedField.one + NonOrderedField.one) * xa := hcancel _ _
        _ = (NonOrderedField.one + NonOrderedField.one) * xa + NonOrderedField.one * xa := by
          rw [NonOrderedField.add_comm, NonOrderedField.one_mul]
        _ = ((NonOrderedField.one + NonOrderedField.one) + NonOrderedField.one) * xa :=
          (NonOrderedField.right_distrib _ _ _).symm
    rw [hsum,
        NonOrderedField.mul_comm ((NonOrderedField.one + NonOrderedField.one) + NonOrderedField.one) xa,
        NonOrderedField.mul_assoc xa ((NonOrderedField.one + NonOrderedField.one) + NonOrderedField.one) inv3,
        h3, NonOrderedField.mul_one]
  exact ⟨by rw [h_zero]; exact h_div_cancel _, by rw [h_alpha]; exact h_div_cancel _, h_rec⟩

/-- 4. **Concrete `GF5` Witness for Zobel Gamma-Section Unit Determinant & Cascade**. -/
theorem m55_gf5_zobel_gamma_cascade_witness :
    let g := m55_nof_abcdMul (m55_nof_abcdSeries (2 : GF5)) (m55_nof_abcdShunt (3 : GF5))
    m55_nof_abcdDet g = NonOrderedField.one ∧
    m55_nof_abcdDet (m55_nof_abcdMul g g) = NonOrderedField.one ∧
    g.A = (2 : GF5) := by
  have hZ : (2 : GF5) * (3 : GF5) = NonOrderedField.one := rfl
  have hg := m55_nof_zobel_gamma_section_unit_det (2 : GF5) (3 : GF5) (2 : GF5) hZ rfl
  have hmul := (m55_nof_abcd_series_shunt_sl2_det
      (m55_nof_abcdMul (m55_nof_abcdSeries (2 : GF5)) (m55_nof_abcdShunt (3 : GF5)))
      (m55_nof_abcdMul (m55_nof_abcdSeries (2 : GF5)) (m55_nof_abcdShunt (3 : GF5)))
      (2 : GF5) (3 : GF5)).2.2
  have h11 : (NonOrderedField.one : GF5) + NonOrderedField.one = (2 : GF5) := rfl
  exact ⟨hg.1, by rw [hmul, hg.1, NonOrderedField.one_mul], hg.2.1.trans h11⟩

/-- 5. **`ComplexExt F` Zobel Gamma `SL(2)` & Clarke Drift-Invariance Carrier Lifting**. -/
theorem m55_complex_zobel_gamma_sl2_and_clarke_drift {F : Type u} [OrderedField F]
    (Z Y α xa xb xc : ComplexExt F) (hZ : Z * Y = NonOrderedField.one) (hα : α ≠ 0)
    (inv3 : ComplexExt F)
    (h3 : ((NonOrderedField.one + NonOrderedField.one) + NonOrderedField.one) * inv3 =
          NonOrderedField.one) :
    let g := m55_nof_abcdMul (m55_nof_abcdSeries Z) (m55_nof_abcdShunt Y)
    m55_nof_abcdDet g = NonOrderedField.one ∧
    (m55_nof_clarkeZero inv3 (α * xa) (α * xb) (α * xc)) / α = m55_nof_clarkeZero inv3 xa xb xc ∧
    (m55_nof_clarkeAlpha inv3 (α * xa) (α * xb) (α * xc)) / α = m55_nof_clarkeAlpha inv3 xa xb xc := by
  have hz := m55_nof_zobel_gamma_section_unit_det Z Y Z hZ rfl
  have hc := m55_nof_clarke_common_mode_drift_invariance inv3 α xa xb xc h3 hα
  exact ⟨hz.1, hc.1, hc.2.1⟩

#print axioms m55_nof_abcd_series_shunt_sl2_det
#print axioms m55_nof_zobel_gamma_section_unit_det
#print axioms m55_nof_clarke_common_mode_drift_invariance
#print axioms m55_gf5_zobel_gamma_cascade_witness
#print axioms m55_complex_zobel_gamma_sl2_and_clarke_drift

end CommonModeDifferentialModeExactBalunAndEMICancellerModule
