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
    **Out-of-the-Blue Quarter-Wave Impedance Inversion & Reflection Annihilation**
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
    **Out-of-the-Blue Electromagnetic Cavity Radiation Pressure Force**:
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
