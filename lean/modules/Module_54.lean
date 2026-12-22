/-! ## Module 54: Duty-Cycle-Invariant Zero-Ripple Coupled-Inductor Converter Steering Network (`DualInductorRippleCancellationZeroEMIConverterModule`) -/

section DualInductorRippleCancellationZeroEMIConverterModule

variable {F : Type u} [OrderedField F]

/-!
### 54.1 Field & Algebraic Helpers (`m54_...`)
Self-contained `OrderedField` algebra helpers for 2-winding and 3-winding shared-reluctance
magnetic cores, Cramer inversion, positive-definite quadratic forms, and implicit-midpoint work.
-/

private theorem m54_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0 := by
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

theorem m54_nonneg_add_eq_zero_left {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) : a = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inr heq => exact heq.symm
  | inl hpos =>
    have hsum : (0 : F) < a + b := add_pos_of_pos_of_nonneg hpos hb
    rw [hab] at hsum
    exact False.elim (OrderedField.lt_irrefl 0 hsum)

theorem m54_nonneg_add_eq_zero_right {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) : b = 0 := by
  rw [add_comm] at hab
  exact m54_nonneg_add_eq_zero_left hb ha hab

private theorem m54_eq_zero_of_mul_pos_left {c x : F}
    (hc : (0 : F) < c) (hx : c * x = 0) : x = 0 := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  apply eq_of_mul_right_cancel hc_ne
  rw [mul_comm x c, hx, zero_mul]

theorem m54_div_pos_eq_zero {a b : F}
    (hb : (0 : F) < b) (h : a / b = 0) : a = 0 := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  calc a
    _ = (a / b) * b := (div_mul_cancel a hb_ne).symm
    _ = 0 * b := by rw [h]
    _ = 0 := zero_mul b

private theorem m54_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m54_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m54_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m54_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m54_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv b) c, ← mul_assoc]

private theorem m54_sq_add (a b : F) :
    sq (a + b) = sq a + (2 * (a * b) + sq b) := by
  unfold sq
  have h2 : (2 : F) * (a * b) = a * b + a * b := by
    show (1 + 1) * (a * b) = a * b + a * b
    rw [add_mul, one_mul]
  calc (a + b) * (a + b)
    _ = a * (a + b) + b * (a + b) := add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [mul_add, mul_add]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = a * a + (a * b + (a * b + b * b)) := add_assoc (a * a) (a * b) (a * b + b * b)
    _ = a * a + ((a * b + a * b) + b * b) := by rw [← add_assoc (a * b) (a * b) (b * b)]
    _ = a * a + (2 * (a * b) + b * b) := by rw [← h2]

private theorem m54_sq_zero : sq (0 : F) = 0 := by
  unfold sq
  exact mul_zero 0

theorem m54_two_mul_half (x : F) : (2 * x) / 2 = x := by
  rw [mul_comm 2 x]
  exact mul_div_cancel_right x two_ne_zero

/-!
### 54.2 Physical Two-Winding Shared-Core + External Trim-Inductor Model (`m54_CoupledRippleCore`)
Derived directly from Ampère's magnetic circuit MMF `ℱ = N₁ i₁ + N₂ i₂` across core reluctance
`R_mag > 0` plus physically distinct primary/secondary leakage or external trim inductances
`L_lk1 > 0`, `L_lk2 > 0`.
-/

/-- Physical parameters of a two-winding shared-reluctance core with external/leakage trim inductances. -/
structure m54_CoupledRippleCore (F : Type u) [OrderedField F] where
  R_mag : F
  N1    : F
  N2    : F
  L_lk1 : F
  L_lk2 : F

/-- Primary self-inductance `L₁ = N₁² / R_mag + L_lk1`. -/
def m54_L1 (c : m54_CoupledRippleCore F) : F :=
  sq c.N1 / c.R_mag + c.L_lk1

/-- Secondary self-inductance `L₂ = N₂² / R_mag + L_lk2`. -/
def m54_L2 (c : m54_CoupledRippleCore F) : F :=
  sq c.N2 / c.R_mag + c.L_lk2

/-- Mutual inductance `M = (N₁ N₂) / R_mag`. -/
def m54_M (c : m54_CoupledRippleCore F) : F :=
  (c.N1 * c.N2) / c.R_mag

/-- Two-winding inductance determinant `det_L = L₁ L₂ - M²`. -/
def m54_det2 (L1 L2 M : F) : F :=
  L1 * L2 - sq M

/-- Stored magnetic energy of a general symmetric two-winding inductor `(L₁, L₂, M)`:
    `E_mag(i₁, i₂) = (L₁ i₁² + 2 M i₁ i₂ + L₂ i₂²) / 2`. -/
def m54_energy2 (L1 L2 M i1 i2 : F) : F :=
  (L1 * sq i1 + (2 * (M * (i1 * i2)) + L2 * sq i2)) / 2

/-- Stored magnetic energy of the physical reluctance + leakage two-winding core. -/
def m54_coupledEnergy2 (c : m54_CoupledRippleCore F) (i1 i2 : F) : F :=
  m54_energy2 (m54_L1 c) (m54_L2 c) (m54_M c) i1 i2

theorem m54_det2_reluctance_identity (c : m54_CoupledRippleCore F)
    (hR : c.R_mag ≠ 0) :
    m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) =
      (sq c.N1 * c.L_lk2 + sq c.N2 * c.L_lk1) / c.R_mag + c.L_lk1 * c.L_lk2 := by
  unfold m54_det2 m54_L1 m54_L2 m54_M
  have h_core_cancel :
      (sq c.N1 / c.R_mag) * (sq c.N2 / c.R_mag) = sq ((c.N1 * c.N2) / c.R_mag) := by
    unfold sq
    have hR2 : c.R_mag * c.R_mag ≠ 0 := mul_ne_zero hR hR
    apply eq_of_mul_right_cancel hR2
    have h_l :
        ((c.N1 * c.N1 / c.R_mag) * (c.N2 * c.N2 / c.R_mag)) * (c.R_mag * c.R_mag) =
          ((c.N1 * c.N1 / c.R_mag) * c.R_mag) * ((c.N2 * c.N2 / c.R_mag) * c.R_mag) :=
      mul_mul_mul_comm _ _ c.R_mag c.R_mag
    have h_r :
        (((c.N1 * c.N2) / c.R_mag) * ((c.N1 * c.N2) / c.R_mag)) * (c.R_mag * c.R_mag) =
          (((c.N1 * c.N2) / c.R_mag) * c.R_mag) * (((c.N1 * c.N2) / c.R_mag) * c.R_mag) :=
      mul_mul_mul_comm _ _ c.R_mag c.R_mag
    rw [h_l, h_r,
        div_mul_cancel (c.N1 * c.N1) hR,
        div_mul_cancel (c.N2 * c.N2) hR,
        div_mul_cancel (c.N1 * c.N2) hR,
        mul_mul_mul_comm c.N1 c.N2 c.N1 c.N2]
  have h_prod :
      (sq c.N1 / c.R_mag + c.L_lk1) * (sq c.N2 / c.R_mag + c.L_lk2) =
        sq ((c.N1 * c.N2) / c.R_mag) +
          ((sq c.N1 * c.L_lk2 + sq c.N2 * c.L_lk1) / c.R_mag + c.L_lk1 * c.L_lk2) := by
    calc (sq c.N1 / c.R_mag + c.L_lk1) * (sq c.N2 / c.R_mag + c.L_lk2)
      _ = ((sq c.N1 / c.R_mag) * (sq c.N2 / c.R_mag) + (sq c.N1 / c.R_mag) * c.L_lk2) +
            (c.L_lk1 * (sq c.N2 / c.R_mag) + c.L_lk1 * c.L_lk2) := by
          rw [add_mul, mul_add, mul_add]
      _ = (sq ((c.N1 * c.N2) / c.R_mag) + (sq c.N1 * c.L_lk2) / c.R_mag) +
            ((sq c.N2 * c.L_lk1) / c.R_mag + c.L_lk1 * c.L_lk2) := by
          rw [h_core_cancel, m54_div_mul_eq_mul_div,
              mul_comm c.L_lk1 (sq c.N2 / c.R_mag), m54_div_mul_eq_mul_div]
      _ = sq ((c.N1 * c.N2) / c.R_mag) +
            (((sq c.N1 * c.L_lk2) / c.R_mag + (sq c.N2 * c.L_lk1) / c.R_mag) +
              c.L_lk1 * c.L_lk2) := by
          rw [add_assoc (sq ((c.N1 * c.N2) / c.R_mag)),
              ← add_assoc ((sq c.N1 * c.L_lk2) / c.R_mag)]
      _ = sq ((c.N1 * c.N2) / c.R_mag) +
            ((sq c.N1 * c.L_lk2 + sq c.N2 * c.L_lk1) / c.R_mag + c.L_lk1 * c.L_lk2) := by
          rw [← m54_add_div]
  rw [h_prod, add_comm (sq ((c.N1 * c.N2) / c.R_mag)), add_sub_cancel]

theorem m54_coupledEnergy2_mmf_decomposition (c : m54_CoupledRippleCore F)
    (i1 i2 : F) :
    m54_coupledEnergy2 c i1 i2 =
      (sq (c.N1 * i1 + c.N2 * i2) / c.R_mag + (c.L_lk1 * sq i1 + c.L_lk2 * sq i2)) / 2 := by
  unfold m54_coupledEnergy2 m54_energy2 m54_L1 m54_L2 m54_M
  have h_sq_n1 : (sq c.N1 / c.R_mag) * sq i1 = sq (c.N1 * i1) / c.R_mag := by
    rw [m54_div_mul_eq_mul_div]
    unfold sq
    rw [mul_mul_mul_comm c.N1 c.N1 i1 i1]
  have h_sq_n2 : (sq c.N2 / c.R_mag) * sq i2 = sq (c.N2 * i2) / c.R_mag := by
    rw [m54_div_mul_eq_mul_div]
    unfold sq
    rw [mul_mul_mul_comm c.N2 c.N2 i2 i2]
  have h_mut :
      2 * (((c.N1 * c.N2) / c.R_mag) * (i1 * i2)) =
        (2 * ((c.N1 * i1) * (c.N2 * i2))) / c.R_mag := by
    rw [m54_div_mul_eq_mul_div, mul_comm 2 _, m54_div_mul_eq_mul_div, mul_comm _ 2,
        mul_mul_mul_comm c.N1 c.N2 i1 i2]
  have h_num :
      (sq c.N1 / c.R_mag + c.L_lk1) * sq i1 +
        (2 * (((c.N1 * c.N2) / c.R_mag) * (i1 * i2)) + (sq c.N2 / c.R_mag + c.L_lk2) * sq i2) =
      sq (c.N1 * i1 + c.N2 * i2) / c.R_mag + (c.L_lk1 * sq i1 + c.L_lk2 * sq i2) := by
    rw [add_mul (sq c.N1 / c.R_mag) c.L_lk1 (sq i1),
        add_mul (sq c.N2 / c.R_mag) c.L_lk2 (sq i2),
        h_sq_n1, h_sq_n2, h_mut,
        ← add_assoc (2 * ((c.N1 * i1) * (c.N2 * i2)) / c.R_mag),
        ← m54_add_div (2 * ((c.N1 * i1) * (c.N2 * i2))) (sq (c.N2 * i2)) c.R_mag,
        add_add_add_comm (sq (c.N1 * i1) / c.R_mag) (c.L_lk1 * sq i1),
        ← m54_add_div (sq (c.N1 * i1)) _ c.R_mag,
        ← m54_sq_add (c.N1 * i1) (c.N2 * i2)]
  rw [h_num]

/-- **Flagship Theorem 1 (`invented_coupled_core_positive_definite_from_reluctance`)**:
    From physical core reluctance `R_mag > 0`, winding turns `(N₁, N₂)` (`N₁ ≠ 0`, `N₂ > 0`),
    and positive leakage/trim inductances `L_lk1 > 0`, `L_lk2 > 0` alone (zero energy postulates!),
    primary inductance `L₁ > 0`, secondary inductance `L₂ > 0`, magnetic determinant
    `det_L = L₁ L₂ - M² > 0`, stored magnetic energy `E_mag(i₁, i₂) ≥ 0`, and
    `E_mag(i₁, i₂) = 0 ↔ i₁ = 0 ∧ i₂ = 0`. -/
theorem invented_coupled_core_positive_definite_from_reluctance
    (c : m54_CoupledRippleCore F)
    (hR : (0 : F) < c.R_mag)
    (_hN1 : c.N1 ≠ 0)
    (_hN2 : (0 : F) < c.N2)
    (hlk1 : (0 : F) < c.L_lk1)
    (hlk2 : (0 : F) < c.L_lk2) :
    (0 : F) < m54_L1 c ∧
    (0 : F) < m54_L2 c ∧
    (0 : F) < m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) ∧
    (∀ i1 i2 : F, (0 : F) ≤ m54_coupledEnergy2 c i1 i2) ∧
    (∀ i1 i2 : F, m54_coupledEnergy2 c i1 i2 = 0 ↔ (i1 = 0 ∧ i2 = 0)) ∧
    (0 : F) < sq c.N1 / c.R_mag ∧
    (0 : F) < sq c.N2 / c.R_mag := by
  have hR_ne : c.R_mag ≠ 0 := ne_of_gt hR
  have hL1_pos : (0 : F) < m54_L1 c := by
    unfold m54_L1
    exact add_pos_of_nonneg_of_pos (m54_div_nonneg (sq_nonneg c.N1) hR) hlk1
  have hL2_pos : (0 : F) < m54_L2 c := by
    unfold m54_L2
    exact add_pos_of_nonneg_of_pos (m54_div_nonneg (sq_nonneg c.N2) hR) hlk2
  have hdet_pos : (0 : F) < m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) := by
    rw [m54_det2_reluctance_identity c hR_ne]
    have h_num_nn : (0 : F) ≤ sq c.N1 * c.L_lk2 + sq c.N2 * c.L_lk1 :=
      add_nonneg
        (mul_nonneg (sq_nonneg c.N1) (le_of_lt hlk2))
        (mul_nonneg (sq_nonneg c.N2) (le_of_lt hlk1))
    exact add_pos_of_nonneg_of_pos
      (m54_div_nonneg h_num_nn hR)
      (OrderedField.mul_pos hlk1 hlk2)
  have hE_nn : ∀ i1 i2 : F, (0 : F) ≤ m54_coupledEnergy2 c i1 i2 := by
    intro i1 i2
    rw [m54_coupledEnergy2_mmf_decomposition c i1 i2]
    have h_mmf_nn : (0 : F) ≤ sq (c.N1 * i1 + c.N2 * i2) / c.R_mag :=
      m54_div_nonneg (sq_nonneg _) hR
    have h_lk_nn : (0 : F) ≤ c.L_lk1 * sq i1 + c.L_lk2 * sq i2 :=
      add_nonneg
        (mul_nonneg (le_of_lt hlk1) (sq_nonneg i1))
        (mul_nonneg (le_of_lt hlk2) (sq_nonneg i2))
    exact m54_div_nonneg (add_nonneg h_mmf_nn h_lk_nn) two_pos
  have hE_zero_iff : ∀ i1 i2 : F, m54_coupledEnergy2 c i1 i2 = 0 ↔ (i1 = 0 ∧ i2 = 0) := by
    intro i1 i2
    rw [m54_coupledEnergy2_mmf_decomposition c i1 i2]
    constructor
    · intro h0
      have h_num0 :
          sq (c.N1 * i1 + c.N2 * i2) / c.R_mag + (c.L_lk1 * sq i1 + c.L_lk2 * sq i2) = 0 :=
        m54_div_pos_eq_zero two_pos h0
      have h_mmf_nn : (0 : F) ≤ sq (c.N1 * i1 + c.N2 * i2) / c.R_mag :=
        m54_div_nonneg (sq_nonneg _) hR
      have h_lk1_nn : (0 : F) ≤ c.L_lk1 * sq i1 :=
        mul_nonneg (le_of_lt hlk1) (sq_nonneg i1)
      have h_lk2_nn : (0 : F) ≤ c.L_lk2 * sq i2 :=
        mul_nonneg (le_of_lt hlk2) (sq_nonneg i2)
      have h_lk_zero : c.L_lk1 * sq i1 + c.L_lk2 * sq i2 = 0 :=
        m54_nonneg_add_eq_zero_right h_mmf_nn (add_nonneg h_lk1_nn h_lk2_nn) h_num0
      have h_i1_sq0 : sq i1 = 0 :=
        m54_eq_zero_of_mul_pos_left hlk1
          (m54_nonneg_add_eq_zero_left h_lk1_nn h_lk2_nn h_lk_zero)
      have h_i2_sq0 : sq i2 = 0 :=
        m54_eq_zero_of_mul_pos_left hlk2
          (m54_nonneg_add_eq_zero_right h_lk1_nn h_lk2_nn h_lk_zero)
      exact ⟨m54_eq_zero_of_sq_eq_zero h_i1_sq0, m54_eq_zero_of_sq_eq_zero h_i2_sq0⟩
    · intro hpair
      rw [hpair.1, hpair.2, mul_zero, mul_zero, add_zero, m54_sq_zero,
          mul_zero, mul_zero, add_zero, div_eq_mul_inv 0 c.R_mag, zero_mul,
          add_zero, div_eq_mul_inv 0 2, zero_mul]
  exact ⟨hL1_pos, hL2_pos, hdet_pos, hE_nn, hE_zero_iff, div_pos (sq_pos_of_ne_zero _hN1) hR, div_pos (sq_pos_of_ne_zero (ne_of_gt _hN2)) hR⟩

/-!
### 54.3 Exact Waveform- and Duty-Cycle-Invariant Coupled-Inductor Zero-Ripple Steering
In Ćuk, SEPIC, Zeta, and interleaved coupled-inductor DC-DC stages, both windings share the
AC switching volt-second excitation `dt · v_sw` across every PWM sub-interval:
`L₁ Δi₁ + M Δi₂ = dt · v_sw` and `M Δi₁ + L₂ Δi₂ = dt · v_sw`.
-/

/-- Coupled two-winding Faraday volt-second equations under common AC switching voltage `v_sw`. -/
def m54_CoupledRippleEqs (L1 L2 M dt v_sw di1 di2 : F) : Prop :=
  L1 * di1 + M * di2 = dt * v_sw ∧
  M * di1 + L2 * di2 = dt * v_sw

/-- Closed-form primary current ripple `Δi₁ = dt · ((L₂ - M) / (L₁ L₂ - M²)) · v_sw`. -/
def m54_ripple1 (L1 L2 M dt v_sw : F) : F :=
  dt * ((L2 - M) / m54_det2 L1 L2 M) * v_sw

/-- Closed-form secondary current ripple `Δi₂ = dt · ((L₁ - M) / (L₁ L₂ - M²)) · v_sw`. -/
def m54_ripple2 (L1 L2 M dt v_sw : F) : F :=
  dt * ((L1 - M) / m54_det2 L1 L2 M) * v_sw

/-- **Flagship Theorem 2 (`invented_coupled_converter_unique_ripple_solution`)**:
    For any non-singular coupled inductor (`det_L = L₁ L₂ - M² ≠ 0`), a ripple pair `(Δi₁, Δi₂)`
    satisfies the coupled switching volt-second laws `L₁ Δi₁ + M Δi₂ = dt · v_sw` and
    `M Δi₁ + L₂ Δi₂ = dt · v_sw` **if and only if**
    `Δi₁ = dt · ((L₂ - M) / (L₁ L₂ - M²)) · v_sw` and
    `Δi₂ = dt · ((L₁ - M) / (L₁ L₂ - M²)) · v_sw`. -/
theorem invented_coupled_converter_unique_ripple_solution
    {L1 L2 M dt v_sw di1 di2 : F}
    (hdet : m54_det2 L1 L2 M ≠ 0) :
    m54_CoupledRippleEqs L1 L2 M dt v_sw di1 di2 ↔
      (di1 = m54_ripple1 L1 L2 M dt v_sw ∧ di2 = m54_ripple2 L1 L2 M dt v_sw) := by
  unfold m54_CoupledRippleEqs m54_ripple1 m54_ripple2
  constructor
  · intro heq
    have h1 := heq.1
    have h2 := heq.2
    have h_cramer1 : m54_det2 L1 L2 M * di1 = (L2 - M) * (dt * v_sw) := by
      unfold m54_det2 sq
      have h_add_sub (x y z : F) : x - z = (x + y) - (z + y) := by
        rw [sub_eq_add_neg (x + y) (z + y), neg_add,
            add_assoc x y ((-z) + (-y)),
            add_comm (-z) (-y), ← add_assoc y (-y) (-z),
            add_neg_cancel y, zero_add, ← sub_eq_add_neg]
      calc (L1 * L2 - M * M) * di1
        _ = (L1 * L2) * di1 - (M * M) * di1 := sub_mul (L1 * L2) (M * M) di1
        _ = L2 * (L1 * di1) - M * (M * di1) := by
            rw [mul_comm L1 L2, mul_assoc L2 L1 di1, mul_assoc M M di1]
        _ = (L2 * (L1 * di1) + L2 * (M * di2)) - (M * (M * di1) + L2 * (M * di2)) :=
            h_add_sub (L2 * (L1 * di1)) (L2 * (M * di2)) (M * (M * di1))
        _ = L2 * (L1 * di1 + M * di2) - M * (M * di1 + L2 * di2) := by
            have h_swap : L2 * (M * di2) = M * (L2 * di2) := by
              rw [← mul_assoc L2 M di2, mul_comm L2 M, mul_assoc M L2 di2]
            rw [← mul_add L2 (L1 * di1) (M * di2), h_swap, ← mul_add M (M * di1) (L2 * di2)]
        _ = L2 * (dt * v_sw) - M * (dt * v_sw) := by rw [h1, h2]
        _ = (L2 - M) * (dt * v_sw) := (sub_mul L2 M (dt * v_sw)).symm
    have h_cramer2 : m54_det2 L1 L2 M * di2 = (L1 - M) * (dt * v_sw) := by
      unfold m54_det2 sq
      have h_add_sub (x y z : F) : x - z = (y + x) - (y + z) := by
        rw [add_comm y x, add_comm y z,
            sub_eq_add_neg (x + y) (z + y), neg_add,
            add_assoc x y ((-z) + (-y)),
            add_comm (-z) (-y), ← add_assoc y (-y) (-z),
            add_neg_cancel y, zero_add, ← sub_eq_add_neg]
      calc (L1 * L2 - M * M) * di2
        _ = (L1 * L2) * di2 - (M * M) * di2 := sub_mul (L1 * L2) (M * M) di2
        _ = L1 * (L2 * di2) - M * (M * di2) := by
            rw [mul_assoc L1 L2 di2, mul_assoc M M di2]
        _ = (L1 * (M * di1) + L1 * (L2 * di2)) - (L1 * (M * di1) + M * (M * di2)) :=
            h_add_sub (L1 * (L2 * di2)) (L1 * (M * di1)) (M * (M * di2))
        _ = L1 * (M * di1 + L2 * di2) - M * (L1 * di1 + M * di2) := by
            have h_swap : L1 * (M * di1) = M * (L1 * di1) := by
              rw [← mul_assoc L1 M di1, mul_comm L1 M, mul_assoc M L1 di1]
            rw [← mul_add L1 (M * di1) (L2 * di2), h_swap, ← mul_add M (L1 * di1) (M * di2)]
        _ = L1 * (dt * v_sw) - M * (dt * v_sw) := by rw [h1, h2]
        _ = (L1 - M) * (dt * v_sw) := (sub_mul L1 M (dt * v_sw)).symm
    have h_di1 : di1 = dt * ((L2 - M) / m54_det2 L1 L2 M) * v_sw := by
      have h_div : di1 = ((L2 - M) * (dt * v_sw)) / m54_det2 L1 L2 M :=
        (eq_div_iff_mul_eq hdet).mpr h_cramer1
      rw [h_div]
      calc ((L2 - M) * (dt * v_sw)) / m54_det2 L1 L2 M
        _ = ((L2 - M) / m54_det2 L1 L2 M) * (dt * v_sw) :=
            (m54_div_mul_eq_mul_div (L2 - M) (m54_det2 L1 L2 M) (dt * v_sw)).symm
        _ = (dt * ((L2 - M) / m54_det2 L1 L2 M)) * v_sw := by
            rw [← mul_assoc, mul_comm ((L2 - M) / m54_det2 L1 L2 M) dt]
    have h_di2 : di2 = dt * ((L1 - M) / m54_det2 L1 L2 M) * v_sw := by
      have h_div : di2 = ((L1 - M) * (dt * v_sw)) / m54_det2 L1 L2 M :=
        (eq_div_iff_mul_eq hdet).mpr h_cramer2
      rw [h_div]
      calc ((L1 - M) * (dt * v_sw)) / m54_det2 L1 L2 M
        _ = ((L1 - M) / m54_det2 L1 L2 M) * (dt * v_sw) :=
            (m54_div_mul_eq_mul_div (L1 - M) (m54_det2 L1 L2 M) (dt * v_sw)).symm
        _ = (dt * ((L1 - M) / m54_det2 L1 L2 M)) * v_sw := by
            rw [← mul_assoc, mul_comm ((L1 - M) / m54_det2 L1 L2 M) dt]
    exact ⟨h_di1, h_di2⟩
  · intro hsol
    rw [hsol.1, hsol.2]
    have h_num1 : L1 * (L2 - M) + M * (L1 - M) = m54_det2 L1 L2 M := by
      unfold m54_det2 sq
      calc L1 * (L2 - M) + M * (L1 - M)
        _ = (L1 * L2 - L1 * M) + (M * L1 - M * M) := by rw [mul_sub, mul_sub]
        _ = (L1 * L2 - L1 * M) + (L1 * M - M * M) := by rw [mul_comm M L1]
        _ = L1 * L2 - M * M := sub_add_sub_cancel (L1 * L2) (L1 * M) (M * M)
    have h_num2 : M * (L2 - M) + L2 * (L1 - M) = m54_det2 L1 L2 M := by
      unfold m54_det2 sq
      calc M * (L2 - M) + L2 * (L1 - M)
        _ = L2 * (L1 - M) + M * (L2 - M) := add_comm _ _
        _ = (L2 * L1 - L2 * M) + (M * L2 - M * M) := by rw [mul_sub, mul_sub]
        _ = (L1 * L2 - L2 * M) + (L2 * M - M * M) := by rw [mul_comm L2 L1, mul_comm M L2]
        _ = L1 * L2 - M * M := sub_add_sub_cancel (L1 * L2) (L2 * M) (M * M)
    have h_factor (a b : F) :
        a * (dt * ((L2 - M) / m54_det2 L1 L2 M) * v_sw) +
          b * (dt * ((L1 - M) / m54_det2 L1 L2 M) * v_sw) =
          ((a * (L2 - M) + b * (L1 - M)) / m54_det2 L1 L2 M) * (dt * v_sw) := by
      have ha :
          a * (dt * ((L2 - M) / m54_det2 L1 L2 M) * v_sw) =
            ((a * (L2 - M)) / m54_det2 L1 L2 M) * (dt * v_sw) := by
        calc a * (dt * ((L2 - M) / m54_det2 L1 L2 M) * v_sw)
          _ = a * (((L2 - M) / m54_det2 L1 L2 M) * (dt * v_sw)) := by
              rw [mul_comm dt _, mul_assoc _ dt v_sw]
          _ = (a * ((L2 - M) / m54_det2 L1 L2 M)) * (dt * v_sw) :=
              (mul_assoc a _ (dt * v_sw)).symm
          _ = ((a * (L2 - M)) / m54_det2 L1 L2 M) * (dt * v_sw) := by
              rw [← m54_mul_div_assoc]
      have hb :
          b * (dt * ((L1 - M) / m54_det2 L1 L2 M) * v_sw) =
            ((b * (L1 - M)) / m54_det2 L1 L2 M) * (dt * v_sw) := by
        calc b * (dt * ((L1 - M) / m54_det2 L1 L2 M) * v_sw)
          _ = b * (((L1 - M) / m54_det2 L1 L2 M) * (dt * v_sw)) := by
              rw [mul_comm dt _, mul_assoc _ dt v_sw]
          _ = (b * ((L1 - M) / m54_det2 L1 L2 M)) * (dt * v_sw) :=
              (mul_assoc b _ (dt * v_sw)).symm
          _ = ((b * (L1 - M)) / m54_det2 L1 L2 M) * (dt * v_sw) := by
              rw [← m54_mul_div_assoc]
      rw [ha, hb, ← add_mul, ← m54_add_div]
    constructor
    · rw [h_factor L1 M, h_num1, div_eq_mul_inv (m54_det2 L1 L2 M) (m54_det2 L1 L2 M),
          mul_inv_cancel hdet, one_mul]
    · rw [h_factor M L2, h_num2, div_eq_mul_inv (m54_det2 L1 L2 M) (m54_det2 L1 L2 M),
          mul_inv_cancel hdet, one_mul]

/-- **Flagship Theorem 3 (`invented_duty_invariant_zero_output_ripple_iff`)**:
    **Exact Waveform-, Duty-Cycle-, Frequency-, and Load-Invariant Zero-Output-Ripple Theorem**:
    For any non-singular coupled inductor (`det_L = L₁ L₂ - M² ≠ 0`) and ANY non-zero step `dt ≠ 0`
    and ANY non-zero switching voltage `v_sw ≠ 0` (independent of PWM duty cycle `D`, switching
    frequency, or load current!), output current ripple `Δi₂` vanishes (`Δi₂ = 0`) **if and only if**
    `L₁ = M`! Moreover, at the zero-output-ripple balance `L₁ = M`, the primary effective inductance
    collapses algebraically from `(L₁ L₂ - M²) / (L₂ - M)` to `M`, giving `Δi₁ = (dt / M) · v_sw`. -/
theorem invented_duty_invariant_zero_output_ripple_iff
    {L1 L2 M dt v_sw : F}
    (hdet : m54_det2 L1 L2 M ≠ 0)
    (hdt : dt ≠ 0)
    (hv : v_sw ≠ 0) :
    (m54_ripple2 L1 L2 M dt v_sw = 0 ↔ L1 = M) ∧
    (L1 = M → m54_ripple1 L1 L2 M dt v_sw = (dt / M) * v_sw) := by
  constructor
  · unfold m54_ripple2
    constructor
    · intro h0
      have h1 : dt * ((L1 - M) / m54_det2 L1 L2 M) = 0 := by
        apply eq_of_mul_right_cancel hv
        rw [h0, zero_mul]
      have h2 : (L1 - M) / m54_det2 L1 L2 M = 0 := by
        apply eq_of_mul_right_cancel hdt
        rw [mul_comm _ dt, h1, zero_mul]
      have h3 : L1 - M = 0 := by
        calc L1 - M
          _ = ((L1 - M) / m54_det2 L1 L2 M) * m54_det2 L1 L2 M :=
              (div_mul_cancel (L1 - M) hdet).symm
          _ = 0 * m54_det2 L1 L2 M := by rw [h2]
          _ = 0 := zero_mul _
      exact sub_eq_zero_iff.mp h3
    · intro hLM
      rw [hLM, sub_self, div_eq_mul_inv 0 _, zero_mul, mul_zero, zero_mul]
  · intro hLM
    have hdet_M : m54_det2 M L2 M = M * (L2 - M) := by
      unfold m54_det2 sq
      exact (mul_sub M L2 M).symm
    have hdet_at_M : m54_det2 M L2 M ≠ 0 := by
      rw [hLM] at hdet
      exact hdet
    have hdet_M_ne : M * (L2 - M) ≠ 0 := by
      rw [← hdet_M]
      exact hdet_at_M
    have hM_ne : M ≠ 0 := by
      intro hM0
      apply hdet_M_ne
      rw [hM0, zero_mul]
    have h_ratio : (L2 - M) / (M * (L2 - M)) = inv M := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq hdet_M_ne).mpr
      calc (M * (L2 - M)) * inv M
        _ = (M * inv M) * (L2 - M) := by
            rw [mul_assoc M (L2 - M) (inv M), mul_comm (L2 - M) (inv M), ← mul_assoc]
        _ = 1 * (L2 - M) := by rw [mul_inv_cancel hM_ne]
        _ = L2 - M := one_mul (L2 - M)
    unfold m54_ripple1
    rw [hLM, hdet_M, h_ratio, ← div_eq_mul_inv dt M]

/-- **Flagship Theorem 4 (`invented_reluctance_trim_zero_output_ripple_synthesis`)**:
    **Closed-Form Physical Turns & External Trim-Inductor Synthesis Theorem**:
    On a physical reluctance core (`R_mag > 0`, `0 < N₁ < N₂`, `L_lk2 > 0`), the zero-output-ripple
    condition `L₁ = M` holds **if and only if** the primary external trim/leakage inductance is set to
    `L_lk1 = (N₁ · (N₂ - N₁)) / R_mag`.
    When synthesized at this exact value under `0 < N₁ < N₂`, `L_lk1 > 0` is strictly passive/realizable,
    `M > 0`, `det_L = M · (L₂ - M) > 0`, and for every `(dt, v_sw)` the unique coupled ripple
    response is `Δi₂ = 0` and `Δi₁ = (dt / M) · v_sw`! -/
theorem invented_reluctance_trim_zero_output_ripple_synthesis
    (c : m54_CoupledRippleCore F)
    (hR : (0 : F) < c.R_mag)
    (hN1 : (0 : F) < c.N1)
    (hN12 : c.N1 < c.N2)
    (hlk2 : (0 : F) < c.L_lk2) :
    (m54_L1 c = m54_M c ↔ c.L_lk1 = (c.N1 * (c.N2 - c.N1)) / c.R_mag) ∧
    (0 : F) < (c.N1 * (c.N2 - c.N1)) / c.R_mag ∧
    (c.L_lk1 = (c.N1 * (c.N2 - c.N1)) / c.R_mag →
      (0 : F) < m54_M c ∧
      (0 : F) < m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) ∧
      (∀ dt v_sw : F,
        m54_CoupledRippleEqs (m54_L1 c) (m54_L2 c) (m54_M c) dt v_sw
          ((dt / m54_M c) * v_sw) 0)) := by
  have hN2 : (0 : F) < c.N2 := OrderedField.lt_trans hN1 hN12
  have hdiff_pos : (0 : F) < c.N2 - c.N1 := sub_pos_of_lt hN12
  have htrim_pos : (0 : F) < (c.N1 * (c.N2 - c.N1)) / c.R_mag :=
    div_pos (OrderedField.mul_pos hN1 hdiff_pos) hR
  have h_diff_M_L1 :
      (c.N1 * (c.N2 - c.N1)) / c.R_mag = m54_M c - sq c.N1 / c.R_mag := by
    unfold m54_M sq
    rw [mul_sub c.N1 c.N2 c.N1, m54_sub_div]
  have h_iff : m54_L1 c = m54_M c ↔ c.L_lk1 = (c.N1 * (c.N2 - c.N1)) / c.R_mag := by
    unfold m54_L1
    rw [h_diff_M_L1]
    constructor
    · intro h
      calc c.L_lk1
        _ = (sq c.N1 / c.R_mag + c.L_lk1) - sq c.N1 / c.R_mag := by
            rw [add_comm (sq c.N1 / c.R_mag) c.L_lk1, add_sub_cancel]
        _ = m54_M c - sq c.N1 / c.R_mag := by rw [h]
    · intro h
      rw [h, add_comm (sq c.N1 / c.R_mag), sub_add_cancel]
  refine ⟨h_iff, htrim_pos, ?_⟩
  intro h_tuned
  have hL1_eq_M : m54_L1 c = m54_M c := h_iff.mpr h_tuned
  have hM_pos : (0 : F) < m54_M c := by
    unfold m54_M
    exact div_pos (OrderedField.mul_pos hN1 hN2) hR
  have hM_ne : m54_M c ≠ 0 := ne_of_gt hM_pos
  have hlk1_pos : (0 : F) < c.L_lk1 := by
    rw [h_tuned]
    exact htrim_pos
  have h_pd :=
    invented_coupled_core_positive_definite_from_reluctance c hR (ne_of_gt hN1) hN2 hlk1_pos hlk2
  have hdet_pos : (0 : F) < m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) := h_pd.2.2.1
  refine ⟨hM_pos, hdet_pos, ?_⟩
  intro dt v_sw
  unfold m54_CoupledRippleEqs
  rw [hL1_eq_M]
  have h_cancel : m54_M c * ((dt / m54_M c) * v_sw) = dt * v_sw := by
    rw [← mul_assoc (m54_M c) (dt / m54_M c) v_sw, mul_div_cancel_left dt hM_ne]
  constructor
  · rw [mul_zero, add_zero, h_cancel]
  · rw [mul_zero, add_zero, h_cancel]

/-- **Flagship Theorem 5 (`invented_dual_zero_input_emi_ripple_synthesis`)**:
    **Port-Dual Zero-Input-EMI Ripple Synthesis (`Δi₁ = 0 ↔ L₂ = M`)**:
    When `0 < N₂ < N₁`, `R_mag > 0`, and `L_lk1 > 0`, input current ripple `Δi₁` vanishes identically
    for all `dt ≠ 0`, `v_sw ≠ 0` **if and only if** `L₂ = M`, which holds **if and only if** secondary
    trim inductance is set to `L_lk2 = (N₂ · (N₁ - N₂)) / R_mag > 0`, yielding `det_L > 0` and
    steering all switching ripple into port 2 (`Δi₁ = 0`, `Δi₂ = (dt / M) · v_sw`). -/
theorem invented_dual_zero_input_emi_ripple_synthesis
    (c : m54_CoupledRippleCore F)
    (hR : (0 : F) < c.R_mag)
    (hN2 : (0 : F) < c.N2)
    (hN21 : c.N2 < c.N1)
    (hlk1 : (0 : F) < c.L_lk1) :
    (m54_L2 c = m54_M c ↔ c.L_lk2 = (c.N2 * (c.N1 - c.N2)) / c.R_mag) ∧
    (0 : F) < (c.N2 * (c.N1 - c.N2)) / c.R_mag ∧
    (∀ dt v_sw : F, m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) ≠ 0 → dt ≠ 0 → v_sw ≠ 0 →
      (m54_ripple1 (m54_L1 c) (m54_L2 c) (m54_M c) dt v_sw = 0 ↔ m54_L2 c = m54_M c)) ∧
    (c.L_lk2 = (c.N2 * (c.N1 - c.N2)) / c.R_mag →
      (0 : F) < m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) ∧
      (∀ dt v_sw : F,
        m54_CoupledRippleEqs (m54_L1 c) (m54_L2 c) (m54_M c) dt v_sw
          0 ((dt / m54_M c) * v_sw))) := by
  have hN1 : (0 : F) < c.N1 := OrderedField.lt_trans hN2 hN21
  have htrim_pos : (0 : F) < (c.N2 * (c.N1 - c.N2)) / c.R_mag :=
    div_pos (OrderedField.mul_pos hN2 (sub_pos_of_lt hN21)) hR
  have h_diff_M_L2 :
      (c.N2 * (c.N1 - c.N2)) / c.R_mag = m54_M c - sq c.N2 / c.R_mag := by
    unfold m54_M sq
    rw [mul_sub c.N2 c.N1 c.N2, mul_comm c.N2 c.N1, m54_sub_div]
  have h_iff : m54_L2 c = m54_M c ↔ c.L_lk2 = (c.N2 * (c.N1 - c.N2)) / c.R_mag := by
    unfold m54_L2
    rw [h_diff_M_L2]
    constructor
    · intro h
      calc c.L_lk2
        _ = (sq c.N2 / c.R_mag + c.L_lk2) - sq c.N2 / c.R_mag := by
            rw [add_comm (sq c.N2 / c.R_mag) c.L_lk2, add_sub_cancel]
        _ = m54_M c - sq c.N2 / c.R_mag := by rw [h]
    · intro h
      rw [h, add_comm (sq c.N2 / c.R_mag), sub_add_cancel]
  have h_r1_iff :
      ∀ dt v_sw : F, m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) ≠ 0 → dt ≠ 0 → v_sw ≠ 0 →
        (m54_ripple1 (m54_L1 c) (m54_L2 c) (m54_M c) dt v_sw = 0 ↔ m54_L2 c = m54_M c) := by
    intro dt v_sw hdet hdt hv
    have hdet_swap : m54_det2 (m54_L2 c) (m54_L1 c) (m54_M c) =
        m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) := by
      unfold m54_det2
      rw [mul_comm (m54_L2 c) (m54_L1 c)]
    have h_eq : m54_ripple1 (m54_L1 c) (m54_L2 c) (m54_M c) dt v_sw =
        m54_ripple2 (m54_L2 c) (m54_L1 c) (m54_M c) dt v_sw := by
      unfold m54_ripple1 m54_ripple2
      rw [hdet_swap]
    rw [h_eq]
    have hdet2 : m54_det2 (m54_L2 c) (m54_L1 c) (m54_M c) ≠ 0 := by
      rw [hdet_swap]
      exact hdet
    exact (invented_duty_invariant_zero_output_ripple_iff hdet2 hdt hv).1
  refine ⟨h_iff, htrim_pos, h_r1_iff, ?_⟩
  intro h_tuned
  have hL2_eq_M : m54_L2 c = m54_M c := h_iff.mpr h_tuned
  have hM_pos : (0 : F) < m54_M c := div_pos (OrderedField.mul_pos hN1 hN2) hR
  have hM_ne : m54_M c ≠ 0 := ne_of_gt hM_pos
  have hlk2_pos : (0 : F) < c.L_lk2 := by
    rw [h_tuned]
    exact htrim_pos
  have hdet_pos : (0 : F) < m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) :=
    (invented_coupled_core_positive_definite_from_reluctance c hR (ne_of_gt hN1) hN2 hlk1 hlk2_pos).2.2.1
  refine ⟨hdet_pos, ?_⟩
  intro dt v_sw
  unfold m54_CoupledRippleEqs
  rw [hL2_eq_M]
  have h_cancel : m54_M c * ((dt / m54_M c) * v_sw) = dt * v_sw := by
    rw [← mul_assoc (m54_M c) (dt / m54_M c) v_sw, mul_div_cancel_left dt hM_ne]
  constructor
  · rw [mul_zero, zero_add, h_cancel]
  · rw [mul_zero, zero_add, h_cancel]

/-!
### 54.4 Impossibility of Simultaneous Dual-Port Zero Ripple on Any Two-Winding Core
-/

/-- **Flagship Theorem 6 (`invented_two_winding_dual_zero_ripple_impossibility`)**:
    1. **Faraday Impossibility**: For ANY two-winding parameters `(L₁, L₂, M)` under non-zero switching
       volt-seconds (`dt ≠ 0`, `v_sw ≠ 0`), simultaneous zero input ripple AND zero output ripple
       (`Δi₁ = 0 ∧ Δi₂ = 0`) violates Faraday's law (`0 = dt · v_sw ≠ 0`)!
    2. **Magnetic Singularity Impossibility**: Enforcing both steering balances `L₁ = M` and `L₂ = M`
       collapses `det_L = L₁ L₂ - M² = 0`, which is impossible on any physically realizable
       positive-leakage reluctance core (`R_mag > 0`, `L_lk1 > 0`, `L_lk2 > 0`). -/
theorem invented_two_winding_dual_zero_ripple_impossibility :
    (∀ L1 L2 M dt v_sw : F, dt ≠ 0 → v_sw ≠ 0 →
      ¬ m54_CoupledRippleEqs L1 L2 M dt v_sw 0 0) ∧
    (∀ L1 L2 M : F, L1 = M → L2 = M → m54_det2 L1 L2 M = 0) ∧
    (∀ c : m54_CoupledRippleCore F,
      (0 : F) < c.R_mag → (0 : F) < c.L_lk1 → (0 : F) < c.L_lk2 →
      ¬ (m54_L1 c = m54_M c ∧ m54_L2 c = m54_M c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L1 L2 M dt v_sw hdt hv h00
    have h1 := h00.1
    rw [mul_zero, mul_zero, add_zero] at h1
    exact mul_ne_zero hdt hv h1.symm
  · intro L1 L2 M h1 h2
    unfold m54_det2 sq
    rw [h1, h2, sub_self]
  · intro c hR hlk1 hlk2 hboth
    have hdet0 : m54_det2 (m54_L1 c) (m54_L2 c) (m54_M c) = 0 := by
      unfold m54_det2 sq
      rw [hboth.1, hboth.2, sub_self]
    rw [m54_det2_reluctance_identity c (ne_of_gt hR)] at hdet0
    have h_num_nn : (0 : F) ≤ sq c.N1 * c.L_lk2 + sq c.N2 * c.L_lk1 :=
      add_nonneg
        (mul_nonneg (sq_nonneg c.N1) (le_of_lt hlk2))
        (mul_nonneg (sq_nonneg c.N2) (le_of_lt hlk1))
    have hdet_pos :
        (0 : F) < (sq c.N1 * c.L_lk2 + sq c.N2 * c.L_lk1) / c.R_mag + c.L_lk1 * c.L_lk2 :=
      add_pos_of_nonneg_of_pos
        (m54_div_nonneg h_num_nn hR)
        (OrderedField.mul_pos hlk1 hlk2)
    rw [hdet0] at hdet_pos
    exact OrderedField.lt_irrefl 0 hdet_pos

/-!
### 54.5 Invented Three-Winding Auxiliary-Tank Integrated Core (`m54_ThreeWindingCore`)
To overcome the 2-winding impossibility theorem while keeping 100% passive positive-definite
magnetics, we introduce a **third auxiliary AC ripple-steering tank winding** (`N₃`, leakage/trim
`L_lk3`, closed on an internal small AC film capacitor `C_tank`) on the **same** magnetic core `R_mag`!
-/

/-- Physical parameters of a three-winding shared-reluctance core with separate port/tank leakages:
    - Winding 1 (`N1`, `L_lk1`): Input port choke winding (zero conducted-EMI input ripple target),
    - Winding 2 (`N2`, `L_lk2`): Output port choke winding (zero output current ripple target),
    - Winding 3 (`N3`, `L_lk3`): Internal auxiliary AC ripple-steering tank winding. -/
structure m54_ThreeWindingCore (F : Type u) [OrderedField F] where
  R_mag : F
  N1    : F
  N2    : F
  N3    : F
  L_lk1 : F
  L_lk2 : F
  L_lk3 : F

def m54_L11 (c : m54_ThreeWindingCore F) : F := sq c.N1 / c.R_mag + c.L_lk1
def m54_L22 (c : m54_ThreeWindingCore F) : F := sq c.N2 / c.R_mag + c.L_lk2
def m54_L33 (c : m54_ThreeWindingCore F) : F := sq c.N3 / c.R_mag + c.L_lk3
def m54_L12 (c : m54_ThreeWindingCore F) : F := (c.N1 * c.N2) / c.R_mag
def m54_L13 (c : m54_ThreeWindingCore F) : F := (c.N1 * c.N3) / c.R_mag
def m54_L23 (c : m54_ThreeWindingCore F) : F := (c.N2 * c.N3) / c.R_mag

/-- Symmetric `3×3` inductance determinant:
    `det_L₃ = L₁₁(L₂₂ L₃₃ - L₂₃²) - L₁₂(L₁₂ L₃₃ - L₁₃ L₂₃) + L₁₃(L₁₂ L₂₃ - L₂₂ L₁₃)`. -/
def m54_det3 (c : m54_ThreeWindingCore F) : F :=
  m54_L11 c * (m54_L22 c * m54_L33 c - sq (m54_L23 c)) -
  m54_L12 c * (m54_L12 c * m54_L33 c - m54_L13 c * m54_L23 c) +
  m54_L13 c * (m54_L12 c * m54_L23 c - m54_L22 c * m54_L13 c)

/-- Stored magnetic energy of a general symmetric three-winding inductor `(L₁₁, L₂₂, L₃₃, L₁₂, L₁₃, L₂₃)`:
    `E_mag₃ = (L₁₁ i₁² + L₂₂ i₂² + L₃₃ i₃²) / 2 + (L₁₂ i₁ i₂ + L₁₃ i₁ i₃ + L₂₃ i₂ i₃)`. -/
def m54_energy3 (L11 L22 L33 L12 L13 L23 i1 i2 i3 : F) : F :=
  (L11 * sq i1) / 2 + (L22 * sq i2) / 2 + (L33 * sq i3) / 2 +
    (L12 * (i1 * i2) + L13 * (i1 * i3) + L23 * (i2 * i3))

/-- Stored magnetic energy of the physical 3-winding shared-reluctance + leakage core. -/
def m54_coupledEnergy3 (c : m54_ThreeWindingCore F) (i1 i2 i3 : F) : F :=
  m54_energy3 (m54_L11 c) (m54_L22 c) (m54_L33 c)
    (m54_L12 c) (m54_L13 c) (m54_L23 c) i1 i2 i3

/-- Three-winding Faraday flux-linkage increment equations under port volt-seconds `(dPsi1, dPsi2, dPsi3)`. -/
def m54_ThreeWindingFluxEqs (c : m54_ThreeWindingCore F)
    (dPsi1 dPsi2 dPsi3 di1 di2 di3 : F) : Prop :=
  m54_L11 c * di1 + m54_L12 c * di2 + m54_L13 c * di3 = dPsi1 ∧
  m54_L12 c * di1 + m54_L22 c * di2 + m54_L23 c * di3 = dPsi2 ∧
  m54_L13 c * di1 + m54_L23 c * di2 + m54_L33 c * di3 = dPsi3

theorem m54_threeWindingFluxEqs_at_zero_ports (c : m54_ThreeWindingCore F)
    (dPsi1 dPsi2 dPsi3 di3 : F) :
    m54_ThreeWindingFluxEqs c dPsi1 dPsi2 dPsi3 0 0 di3 ↔
      (m54_L13 c * di3 = dPsi1 ∧ m54_L23 c * di3 = dPsi2 ∧ m54_L33 c * di3 = dPsi3) := by
  unfold m54_ThreeWindingFluxEqs
  rw [mul_zero (m54_L11 c), mul_zero (m54_L12 c), mul_zero (m54_L22 c),
      mul_zero (m54_L13 c), mul_zero (m54_L23 c),
      add_zero (0 : F),
      zero_add (m54_L13 c * di3),
      zero_add (m54_L23 c * di3),
      zero_add (m54_L33 c * di3)]

theorem m54_sq_add3 (a b d : F) :
    sq (a + b + d) =
      (sq a + sq b + sq d) + 2 * (a * b + a * d + b * d) := by
  rw [m54_sq_add (a + b) d, m54_sq_add a b]
  calc (sq a + (2 * (a * b) + sq b)) + (2 * ((a + b) * d) + sq d)
    _ = ((sq a + sq b) + 2 * (a * b)) + (2 * (a * d + b * d) + sq d) := by
        rw [add_comm (2 * (a * b)) (sq b), ← add_assoc (sq a) (sq b), add_mul a b d]
    _ = ((sq a + sq b) + 2 * (a * b)) + (sq d + (2 * (a * d) + 2 * (b * d))) := by
        rw [mul_add 2 (a * d) (b * d), add_comm _ (sq d)]
    _ = ((sq a + sq b) + sq d) + (2 * (a * b) + (2 * (a * d) + 2 * (b * d))) :=
        add_add_add_comm _ _ _ _
    _ = (sq a + sq b + sq d) + 2 * (a * b + a * d + b * d) := by
        rw [← mul_add 2 (a * d) (b * d), ← mul_add 2 (a * b) (a * d + b * d),
            ← add_assoc (a * b) (a * d) (b * d)]

theorem m54_coupledEnergy3_mmf_decomposition (c : m54_ThreeWindingCore F)
    (hR : c.R_mag ≠ 0) (i1 i2 i3 : F) :
    m54_coupledEnergy3 c i1 i2 i3 =
      sq (c.N1 * i1 + c.N2 * i2 + c.N3 * i3) / (2 * c.R_mag) +
        ((c.L_lk1 * sq i1) / 2 + (c.L_lk2 * sq i2) / 2 + (c.L_lk3 * sq i3) / 2) := by
  unfold m54_coupledEnergy3 m54_energy3 m54_L11 m54_L22 m54_L33 m54_L12 m54_L13 m54_L23
  have h2R : ∀ x : F, (x / c.R_mag) / 2 = (x / 2) / c.R_mag := by
    intro x
    rw [div_eq_mul_inv (x / c.R_mag) 2, div_eq_mul_inv x c.R_mag,
        mul_assoc x (inv c.R_mag) (inv 2), mul_comm (inv c.R_mag) (inv 2),
        ← mul_assoc x (inv 2) (inv c.R_mag), ← div_eq_mul_inv x 2, ← div_eq_mul_inv _ c.R_mag]
  have h_diag (N L_lk i : F) :
      ((sq N / c.R_mag + L_lk) * sq i) / 2 =
        (sq (N * i) / 2) / c.R_mag + (L_lk * sq i) / 2 := by
    rw [add_mul, m54_add_div, m54_div_mul_eq_mul_div, h2R]
    unfold sq
    rw [mul_mul_mul_comm N N i i]
  have h_cross (Na Nb ia ib : F) :
      ((Na * Nb) / c.R_mag) * (ia * ib) = ((Na * ia) * (Nb * ib)) / c.R_mag := by
    rw [m54_div_mul_eq_mul_div, mul_mul_mul_comm Na Nb ia ib]
  have h_mmf_half :
      sq (c.N1 * i1 + c.N2 * i2 + c.N3 * i3) / (2 * c.R_mag) =
        ((sq (c.N1 * i1) / 2) / c.R_mag + (sq (c.N2 * i2) / 2) / c.R_mag +
          (sq (c.N3 * i3) / 2) / c.R_mag) +
        (((c.N1 * i1) * (c.N2 * i2)) / c.R_mag + ((c.N1 * i1) * (c.N3 * i3)) / c.R_mag +
          ((c.N2 * i2) * (c.N3 * i3)) / c.R_mag) := by
    have h_div_2R :
        sq (c.N1 * i1 + c.N2 * i2 + c.N3 * i3) / (2 * c.R_mag) =
          (sq (c.N1 * i1 + c.N2 * i2 + c.N3 * i3) / 2) / c.R_mag := by
      have h_inv_2R : inv (2 * c.R_mag) = inv 2 * inv c.R_mag := by
        have h2R_ne : (2 : F) * c.R_mag ≠ 0 := mul_ne_zero two_ne_zero hR
        apply eq_of_mul_right_cancel h2R_ne
        calc inv (2 * c.R_mag) * (2 * c.R_mag)
          _ = 1 := inv_mul_cancel h2R_ne
          _ = (inv 2 * 2) * (inv c.R_mag * c.R_mag) := by
              rw [inv_mul_cancel two_ne_zero, inv_mul_cancel hR, one_mul]
          _ = (inv 2 * inv c.R_mag) * (2 * c.R_mag) :=
              mul_mul_mul_comm (inv 2) 2 (inv c.R_mag) c.R_mag
      rw [div_eq_mul_inv _ (2 * c.R_mag), h_inv_2R,
          ← mul_assoc _ (inv 2) (inv c.R_mag),
          ← div_eq_mul_inv _ 2, ← div_eq_mul_inv _ c.R_mag]
    rw [h_div_2R, m54_sq_add3 (c.N1 * i1) (c.N2 * i2) (c.N3 * i3),
        m54_add_div _ _ 2, m54_two_mul_half,
        m54_add_div _ _ c.R_mag,
        m54_add_div (sq (c.N1 * i1) + sq (c.N2 * i2)) (sq (c.N3 * i3)) 2,
        m54_add_div (sq (c.N1 * i1)) (sq (c.N2 * i2)) 2,
        m54_add_div _ (sq (c.N3 * i3) / 2) c.R_mag,
        m54_add_div (sq (c.N1 * i1) / 2) (sq (c.N2 * i2) / 2) c.R_mag,
        m54_add_div _ ((c.N2 * i2) * (c.N3 * i3)) c.R_mag,
        m54_add_div ((c.N1 * i1) * (c.N2 * i2)) ((c.N1 * i1) * (c.N3 * i3)) c.R_mag]
  rw [h_diag c.N1 c.L_lk1 i1, h_diag c.N2 c.L_lk2 i2, h_diag c.N3 c.L_lk3 i3,
      h_cross c.N1 c.N2 i1 i2, h_cross c.N1 c.N3 i1 i3, h_cross c.N2 c.N3 i2 i3,
      h_mmf_half,
      add_add_add_comm ((sq (c.N1 * i1) / 2) / c.R_mag) ((c.L_lk1 * sq i1) / 2)
        ((sq (c.N2 * i2) / 2) / c.R_mag) ((c.L_lk2 * sq i2) / 2),
      add_add_add_comm
        ((sq (c.N1 * i1) / 2) / c.R_mag + (sq (c.N2 * i2) / 2) / c.R_mag)
        ((c.L_lk1 * sq i1) / 2 + (c.L_lk2 * sq i2) / 2)
        ((sq (c.N3 * i3) / 2) / c.R_mag) ((c.L_lk3 * sq i3) / 2),
      add_assoc
        ((sq (c.N1 * i1) / 2) / c.R_mag + (sq (c.N2 * i2) / 2) / c.R_mag +
          (sq (c.N3 * i3) / 2) / c.R_mag),
      add_comm
        ((c.L_lk1 * sq i1) / 2 + (c.L_lk2 * sq i2) / 2 + (c.L_lk3 * sq i3) / 2),
      ← add_assoc]

theorem m54_energy3_quadratic_form (c : m54_ThreeWindingCore F) (d1 d2 d3 : F) :
    (d1 * (m54_L11 c * d1 + m54_L12 c * d2 + m54_L13 c * d3) +
     d2 * (m54_L12 c * d1 + m54_L22 c * d2 + m54_L23 c * d3) +
     d3 * (m54_L13 c * d1 + m54_L23 c * d2 + m54_L33 c * d3)) / 2 =
    m54_coupledEnergy3 c d1 d2 d3 := by
  unfold m54_coupledEnergy3 m54_energy3 sq
  apply eq_of_mul_right_cancel two_ne_zero
  rw [div_mul_cancel _ two_ne_zero]
  have h_rhs2 :
      ((m54_L11 c * (d1 * d1)) / 2 + (m54_L22 c * (d2 * d2)) / 2 +
        (m54_L33 c * (d3 * d3)) / 2 +
        (m54_L12 c * (d1 * d2) + m54_L13 c * (d1 * d3) + m54_L23 c * (d2 * d3))) * 2 =
      (m54_L11 c * (d1 * d1) + m54_L22 c * (d2 * d2) + m54_L33 c * (d3 * d3)) +
        ((m54_L12 c * (d1 * d2) + m54_L13 c * (d1 * d3) + m54_L23 c * (d2 * d3)) +
         (m54_L12 c * (d1 * d2) + m54_L13 c * (d1 * d3) + m54_L23 c * (d2 * d3))) := by
    have h_two (x : F) : x * 2 = x + x := by
      show x * (1 + 1) = x + x
      rw [mul_add, mul_one]
    rw [add_mul _ _ 2, add_mul _ ((m54_L33 c * (d3 * d3)) / 2) 2,
        add_mul ((m54_L11 c * (d1 * d1)) / 2) ((m54_L22 c * (d2 * d2)) / 2) 2,
        div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
        h_two (m54_L12 c * (d1 * d2) + m54_L13 c * (d1 * d3) + m54_L23 c * (d2 * d3))]
  rw [h_rhs2]
  have ht (x L y : F) : x * (L * y) = L * (x * y) := by
    rw [← mul_assoc x L y, mul_comm x L, mul_assoc L x y]
  have ht_sym (x L y : F) : x * (L * y) = L * (y * x) := by
    rw [ht x L y, mul_comm x y]
  rw [mul_add d1 (m54_L11 c * d1 + m54_L12 c * d2) (m54_L13 c * d3),
      mul_add d1 (m54_L11 c * d1) (m54_L12 c * d2),
      mul_add d2 (m54_L12 c * d1 + m54_L22 c * d2) (m54_L23 c * d3),
      mul_add d2 (m54_L12 c * d1) (m54_L22 c * d2),
      mul_add d3 (m54_L13 c * d1 + m54_L23 c * d2) (m54_L33 c * d3),
      mul_add d3 (m54_L13 c * d1) (m54_L23 c * d2),
      ht d1 (m54_L11 c) d1, ht d1 (m54_L12 c) d2, ht d1 (m54_L13 c) d3,
      ht_sym d2 (m54_L12 c) d1, ht d2 (m54_L22 c) d2, ht d2 (m54_L23 c) d3,
      ht_sym d3 (m54_L13 c) d1, ht_sym d3 (m54_L23 c) d2, ht d3 (m54_L33 c) d3]
  let a11 := m54_L11 c * (d1 * d1)
  let a22 := m54_L22 c * (d2 * d2)
  let a33 := m54_L33 c * (d3 * d3)
  let a12 := m54_L12 c * (d1 * d2)
  let a13 := m54_L13 c * (d1 * d3)
  let a23 := m54_L23 c * (d2 * d3)
  show ((a11 + a12 + a13) + (a12 + a22 + a23)) + (a13 + a23 + a33) =
    (a11 + a22 + a33) + ((a12 + a13 + a23) + (a12 + a13 + a23))
  have h12 : (a11 + a12 + a13) + (a12 + a22 + a23) =
      (a11 + a22) + ((a12 + a13) + (a12 + a23)) := by
    calc (a11 + a12 + a13) + (a12 + a22 + a23)
      _ = (a11 + (a12 + a13)) + (a22 + (a12 + a23)) := by
          rw [add_assoc a11 a12 a13, add_comm a12 a22, add_assoc a22 a12 a23]
      _ = (a11 + a22) + ((a12 + a13) + (a12 + a23)) := add_add_add_comm _ _ _ _
  have h_mid : ((a12 + a13) + (a12 + a23)) + (a13 + a23) =
      (a12 + a13 + a23) + (a12 + a13 + a23) := by
    calc ((a12 + a13) + (a12 + a23)) + (a13 + a23)
      _ = (a12 + a13) + ((a12 + a23) + (a13 + a23)) := add_assoc _ _ _
      _ = (a12 + a13) + ((a12 + a13) + (a23 + a23)) := by
          rw [add_add_add_comm a12 a23 a13 a23]
      _ = ((a12 + a13) + (a12 + a13)) + (a23 + a23) := (add_assoc _ _ _).symm
      _ = ((a12 + a13) + a23) + ((a12 + a13) + a23) :=
          add_add_add_comm (a12 + a13) (a12 + a13) a23 a23
  rw [h12, add_comm (a13 + a23) a33,
      add_add_add_comm (a11 + a22) ((a12 + a13) + (a12 + a23)) a33 (a13 + a23),
      h_mid]

theorem m54_det3_reluctance_identity (c : m54_ThreeWindingCore F)
    (hR : c.R_mag ≠ 0) :
    m54_det3 c =
      (sq c.N1 * (c.L_lk2 * c.L_lk3) +
       sq c.N2 * (c.L_lk1 * c.L_lk3) +
       sq c.N3 * (c.L_lk1 * c.L_lk2)) / c.R_mag +
      c.L_lk1 * (c.L_lk2 * c.L_lk3) := by
  let c23 : m54_CoupledRippleCore F :=
    { R_mag := c.R_mag, N1 := c.N2, N2 := c.N3, L_lk1 := c.L_lk2, L_lk2 := c.L_lk3 }
  have h_cof11 :
      m54_L22 c * m54_L33 c - sq (m54_L23 c) =
        (sq c.N2 * c.L_lk3 + sq c.N3 * c.L_lk2) / c.R_mag + c.L_lk2 * c.L_lk3 :=
    m54_det2_reluctance_identity c23 hR
  have h_cross_cancel (A B D : F) :
      ((A * B) / c.R_mag) * (sq D / c.R_mag) =
        ((A * D) / c.R_mag) * ((B * D) / c.R_mag) := by
    unfold sq
    have hR2 : c.R_mag * c.R_mag ≠ 0 := mul_ne_zero hR hR
    apply eq_of_mul_right_cancel hR2
    rw [mul_mul_mul_comm ((A * B) / c.R_mag) ((D * D) / c.R_mag) c.R_mag c.R_mag,
        mul_mul_mul_comm ((A * D) / c.R_mag) ((B * D) / c.R_mag) c.R_mag c.R_mag,
        div_mul_cancel (A * B) hR, div_mul_cancel (D * D) hR,
        div_mul_cancel (A * D) hR, div_mul_cancel (B * D) hR,
        mul_mul_mul_comm A D B D]
  have h_cof12 :
      m54_L12 c * m54_L33 c - m54_L13 c * m54_L23 c = m54_L12 c * c.L_lk3 := by
    unfold m54_L12 m54_L33 m54_L13 m54_L23
    rw [mul_add ((c.N1 * c.N2) / c.R_mag) (sq c.N3 / c.R_mag) c.L_lk3,
        h_cross_cancel c.N1 c.N2 c.N3,
        add_comm (((c.N1 * c.N3) / c.R_mag) * ((c.N2 * c.N3) / c.R_mag)),
        add_sub_cancel]
  have h_cof13 :
      m54_L12 c * m54_L23 c - m54_L22 c * m54_L13 c = -(m54_L13 c * c.L_lk2) := by
    unfold m54_L12 m54_L23 m54_L22 m54_L13
    have h_comm22 :
        (sq c.N2 / c.R_mag + c.L_lk2) * ((c.N1 * c.N3) / c.R_mag) =
          ((c.N1 * c.N2) / c.R_mag) * ((c.N2 * c.N3) / c.R_mag) +
          ((c.N1 * c.N3) / c.R_mag) * c.L_lk2 := by
      rw [add_mul, mul_comm (sq c.N2 / c.R_mag) ((c.N1 * c.N3) / c.R_mag),
          h_cross_cancel c.N1 c.N3 c.N2,
          mul_comm c.N3 c.N2,
          mul_comm c.L_lk2 ((c.N1 * c.N3) / c.R_mag)]
    rw [h_comm22, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have h_sq_cancel :
      (sq c.N1 / c.R_mag) * ((sq c.N2 * c.L_lk3 + sq c.N3 * c.L_lk2) / c.R_mag) =
        m54_L12 c * (m54_L12 c * c.L_lk3) + m54_L13 c * (m54_L13 c * c.L_lk2) := by
    unfold m54_L12 m54_L13 sq
    have hR2 : c.R_mag * c.R_mag ≠ 0 := mul_ne_zero hR hR
    apply eq_of_mul_right_cancel hR2
    rw [mul_mul_mul_comm ((c.N1 * c.N1) / c.R_mag) _ c.R_mag c.R_mag,
        div_mul_cancel (c.N1 * c.N1) hR,
        div_mul_cancel (c.N2 * c.N2 * c.L_lk3 + c.N3 * c.N3 * c.L_lk2) hR,
        add_mul]
    have hp (X L : F) :
        (((c.N1 * X) / c.R_mag) * (((c.N1 * X) / c.R_mag) * L)) * (c.R_mag * c.R_mag) =
          (c.N1 * c.N1) * (X * X * L) := by
      calc (((c.N1 * X) / c.R_mag) * (((c.N1 * X) / c.R_mag) * L)) * (c.R_mag * c.R_mag)
        _ = ((((c.N1 * X) / c.R_mag) * ((c.N1 * X) / c.R_mag)) * L) * (c.R_mag * c.R_mag) := by
            rw [← mul_assoc ((c.N1 * X) / c.R_mag) ((c.N1 * X) / c.R_mag) L]
        _ = ((((c.N1 * X) / c.R_mag) * ((c.N1 * X) / c.R_mag)) * (c.R_mag * c.R_mag)) * L := by
            rw [mul_assoc _ L (c.R_mag * c.R_mag), mul_comm L (c.R_mag * c.R_mag), ← mul_assoc]
        _ = ((((c.N1 * X) / c.R_mag) * c.R_mag) * (((c.N1 * X) / c.R_mag) * c.R_mag)) * L := by
            rw [mul_mul_mul_comm _ _ c.R_mag c.R_mag]
        _ = ((c.N1 * X) * (c.N1 * X)) * L := by rw [div_mul_cancel (c.N1 * X) hR]
        _ = ((c.N1 * c.N1) * (X * X)) * L := by rw [mul_mul_mul_comm c.N1 X c.N1 X]
        _ = (c.N1 * c.N1) * (X * X * L) := mul_assoc (c.N1 * c.N1) (X * X) L
    rw [hp c.N2 c.L_lk3, hp c.N3 c.L_lk2, ← mul_add (c.N1 * c.N1)]
  unfold m54_det3
  rw [h_cof11, h_cof12, h_cof13, mul_neg, ← sub_eq_add_neg]
  unfold m54_L11
  rw [add_mul (sq c.N1 / c.R_mag) c.L_lk1 _,
      mul_add (sq c.N1 / c.R_mag) _ (c.L_lk2 * c.L_lk3),
      mul_add c.L_lk1 _ (c.L_lk2 * c.L_lk3),
      h_sq_cancel]
  let t12 := m54_L12 c * (m54_L12 c * c.L_lk3)
  let t13 := m54_L13 c * (m54_L13 c * c.L_lk2)
  let r1 := (sq c.N1 / c.R_mag) * (c.L_lk2 * c.L_lk3)
  let r2 := c.L_lk1 * ((sq c.N2 * c.L_lk3 + sq c.N3 * c.L_lk2) / c.R_mag)
  let r3 := c.L_lk1 * (c.L_lk2 * c.L_lk3)
  have h_sub_cancel : (((t12 + t13) + r1) + (r2 + r3)) - t12 - t13 = (r1 + r2) + r3 := by
    calc (((t12 + t13) + r1) + (r2 + r3)) - t12 - t13
      _ = ((t12 + t13) + ((r1 + r2) + r3)) - (t12 + t13) := by
          rw [sub_eq_add_neg _ t12, sub_eq_add_neg _ t13, add_assoc _ (-t12) (-t13),
              ← neg_add t12 t13, ← sub_eq_add_neg,
              add_assoc (t12 + t13) r1 (r2 + r3), add_assoc r1 r2 r3]
      _ = (r1 + r2) + r3 := by
          rw [add_comm (t12 + t13) ((r1 + r2) + r3), add_sub_cancel]
  rw [h_sub_cancel]
  have hr1 : r1 = (sq c.N1 * (c.L_lk2 * c.L_lk3)) / c.R_mag :=
    m54_div_mul_eq_mul_div (sq c.N1) c.R_mag (c.L_lk2 * c.L_lk3)
  have hr2 : r2 = (sq c.N2 * (c.L_lk1 * c.L_lk3) + sq c.N3 * (c.L_lk1 * c.L_lk2)) / c.R_mag := by
    unfold r2
    rw [← m54_mul_div_assoc, mul_add c.L_lk1 (sq c.N2 * c.L_lk3) (sq c.N3 * c.L_lk2),
        ← mul_assoc c.L_lk1 (sq c.N2) c.L_lk3, mul_comm c.L_lk1 (sq c.N2),
        mul_assoc (sq c.N2) c.L_lk1 c.L_lk3,
        ← mul_assoc c.L_lk1 (sq c.N3) c.L_lk2, mul_comm c.L_lk1 (sq c.N3),
        mul_assoc (sq c.N3) c.L_lk1 c.L_lk2]
  rw [hr1, hr2, ← m54_add_div,
      ← add_assoc (sq c.N1 * (c.L_lk2 * c.L_lk3)) (sq c.N2 * (c.L_lk1 * c.L_lk3))
        (sq c.N3 * (c.L_lk1 * c.L_lk2))]

/-- **Flagship Theorem 7 (`invented_three_winding_tank_core_positive_definite`)**:
    For ANY 3-winding shared reluctance core with `R_mag > 0` and positive separate leakages
    `L_lk1 > 0`, `L_lk2 > 0`, `L_lk3 > 0`:
    1. Magnetic energy `E_mag₃(i₁, i₂, i₃) ≥ 0` and `E_mag₃(i₁, i₂, i₃) = 0 ↔ i₁ = 0 ∧ i₂ = 0 ∧ i₃ = 0`,
    2. The `3×3` inductance determinant `det_L₃ > 0` is strictly positive,
    3. Every solution `(Δi₁, Δi₂, Δi₃)` of the `3×3` Faraday system `m54_ThreeWindingFluxEqs` is **unique**! -/
theorem invented_three_winding_tank_core_positive_definite
    (c : m54_ThreeWindingCore F)
    (hR : (0 : F) < c.R_mag)
    (hlk1 : (0 : F) < c.L_lk1)
    (hlk2 : (0 : F) < c.L_lk2)
    (hlk3 : (0 : F) < c.L_lk3) :
    (∀ i1 i2 i3 : F, (0 : F) ≤ m54_coupledEnergy3 c i1 i2 i3) ∧
    (∀ i1 i2 i3 : F, m54_coupledEnergy3 c i1 i2 i3 = 0 ↔ (i1 = 0 ∧ i2 = 0 ∧ i3 = 0)) ∧
    (0 : F) < m54_det3 c ∧
    (∀ dPsi1 dPsi2 dPsi3 a1 a2 a3 b1 b2 b3 : F,
      m54_ThreeWindingFluxEqs c dPsi1 dPsi2 dPsi3 a1 a2 a3 →
      m54_ThreeWindingFluxEqs c dPsi1 dPsi2 dPsi3 b1 b2 b3 →
      (a1 = b1 ∧ a2 = b2 ∧ a3 = b3)) := by
  have hR_ne : c.R_mag ≠ 0 := ne_of_gt hR
  have h2R_pos : (0 : F) < 2 * c.R_mag := OrderedField.mul_pos two_pos hR
  have hE_nn : ∀ i1 i2 i3 : F, (0 : F) ≤ m54_coupledEnergy3 c i1 i2 i3 := by
    intro i1 i2 i3
    rw [m54_coupledEnergy3_mmf_decomposition c hR_ne i1 i2 i3]
    have h_mmf : (0 : F) ≤ sq (c.N1 * i1 + c.N2 * i2 + c.N3 * i3) / (2 * c.R_mag) :=
      m54_div_nonneg (sq_nonneg _) h2R_pos
    have h1 : (0 : F) ≤ (c.L_lk1 * sq i1) / 2 :=
      m54_div_nonneg (mul_nonneg (le_of_lt hlk1) (sq_nonneg i1)) two_pos
    have h2 : (0 : F) ≤ (c.L_lk2 * sq i2) / 2 :=
      m54_div_nonneg (mul_nonneg (le_of_lt hlk2) (sq_nonneg i2)) two_pos
    have h3 : (0 : F) ≤ (c.L_lk3 * sq i3) / 2 :=
      m54_div_nonneg (mul_nonneg (le_of_lt hlk3) (sq_nonneg i3)) two_pos
    exact add_nonneg h_mmf (add_nonneg (add_nonneg h1 h2) h3)
  have hE_zero : ∀ i1 i2 i3 : F,
      m54_coupledEnergy3 c i1 i2 i3 = 0 ↔ (i1 = 0 ∧ i2 = 0 ∧ i3 = 0) := by
    intro i1 i2 i3
    rw [m54_coupledEnergy3_mmf_decomposition c hR_ne i1 i2 i3]
    constructor
    · intro h0
      have h_mmf : (0 : F) ≤ sq (c.N1 * i1 + c.N2 * i2 + c.N3 * i3) / (2 * c.R_mag) :=
        m54_div_nonneg (sq_nonneg _) h2R_pos
      have h1 : (0 : F) ≤ (c.L_lk1 * sq i1) / 2 :=
        m54_div_nonneg (mul_nonneg (le_of_lt hlk1) (sq_nonneg i1)) two_pos
      have h2 : (0 : F) ≤ (c.L_lk2 * sq i2) / 2 :=
        m54_div_nonneg (mul_nonneg (le_of_lt hlk2) (sq_nonneg i2)) two_pos
      have h3 : (0 : F) ≤ (c.L_lk3 * sq i3) / 2 :=
        m54_div_nonneg (mul_nonneg (le_of_lt hlk3) (sq_nonneg i3)) two_pos
      have h_lk_all : (c.L_lk1 * sq i1) / 2 + (c.L_lk2 * sq i2) / 2 + (c.L_lk3 * sq i3) / 2 = 0 :=
        m54_nonneg_add_eq_zero_right h_mmf (add_nonneg (add_nonneg h1 h2) h3) h0
      have h_lk12 : (c.L_lk1 * sq i1) / 2 + (c.L_lk2 * sq i2) / 2 = 0 :=
        m54_nonneg_add_eq_zero_left (add_nonneg h1 h2) h3 h_lk_all
      have hi3 : i3 = 0 :=
        m54_eq_zero_of_sq_eq_zero
          (m54_eq_zero_of_mul_pos_left hlk3
            (m54_div_pos_eq_zero two_pos
              (m54_nonneg_add_eq_zero_right (add_nonneg h1 h2) h3 h_lk_all)))
      have hi1 : i1 = 0 :=
        m54_eq_zero_of_sq_eq_zero
          (m54_eq_zero_of_mul_pos_left hlk1
            (m54_div_pos_eq_zero two_pos (m54_nonneg_add_eq_zero_left h1 h2 h_lk12)))
      have hi2 : i2 = 0 :=
        m54_eq_zero_of_sq_eq_zero
          (m54_eq_zero_of_mul_pos_left hlk2
            (m54_div_pos_eq_zero two_pos (m54_nonneg_add_eq_zero_right h1 h2 h_lk12)))
      exact ⟨hi1, hi2, hi3⟩
    · intro hz
      rw [hz.1, hz.2.1, hz.2.2,
          mul_zero, mul_zero, mul_zero, add_zero, add_zero, m54_sq_zero,
          mul_zero, mul_zero, mul_zero,
          div_eq_mul_inv 0 _, zero_mul,
          div_eq_mul_inv 0 2, zero_mul, add_zero, add_zero, add_zero]
  have hdet_pos : (0 : F) < m54_det3 c := by
    rw [m54_det3_reluctance_identity c hR_ne]
    have h23 : (0 : F) < c.L_lk2 * c.L_lk3 := OrderedField.mul_pos hlk2 hlk3
    have h13 : (0 : F) < c.L_lk1 * c.L_lk3 := OrderedField.mul_pos hlk1 hlk3
    have h12 : (0 : F) < c.L_lk1 * c.L_lk2 := OrderedField.mul_pos hlk1 hlk2
    have h_num_nn :
        (0 : F) ≤ sq c.N1 * (c.L_lk2 * c.L_lk3) +
          sq c.N2 * (c.L_lk1 * c.L_lk3) +
          sq c.N3 * (c.L_lk1 * c.L_lk2) :=
      add_nonneg
        (add_nonneg
          (mul_nonneg (sq_nonneg c.N1) (le_of_lt h23))
          (mul_nonneg (sq_nonneg c.N2) (le_of_lt h13)))
        (mul_nonneg (sq_nonneg c.N3) (le_of_lt h12))
    exact add_pos_of_nonneg_of_pos
      (m54_div_nonneg h_num_nn hR)
      (OrderedField.mul_pos hlk1 h23)
  have h_uniq :
      ∀ dPsi1 dPsi2 dPsi3 a1 a2 a3 b1 b2 b3 : F,
        m54_ThreeWindingFluxEqs c dPsi1 dPsi2 dPsi3 a1 a2 a3 →
        m54_ThreeWindingFluxEqs c dPsi1 dPsi2 dPsi3 b1 b2 b3 →
        (a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
    intro dPsi1 dPsi2 dPsi3 a1 a2 a3 b1 b2 b3 ha hb
    let d1 := a1 - b1
    let d2 := a2 - b2
    let d3 := a3 - b3
    have h_lin (L1 L2 L3 rhs : F)
        (h_a : L1 * a1 + L2 * a2 + L3 * a3 = rhs)
        (h_b : L1 * b1 + L2 * b2 + L3 * b3 = rhs) :
        L1 * d1 + L2 * d2 + L3 * d3 = 0 := by
      unfold d1 d2 d3
      rw [mul_sub, mul_sub, mul_sub,
          sub_add_sub_comm (L1 * a1) (L1 * b1) (L2 * a2) (L2 * b2),
          sub_add_sub_comm (L1 * a1 + L2 * a2) (L1 * b1 + L2 * b2) (L3 * a3) (L3 * b3),
          h_a, h_b, sub_self]
    have hd1 : m54_L11 c * d1 + m54_L12 c * d2 + m54_L13 c * d3 = 0 := h_lin _ _ _ _ ha.1 hb.1
    have hd2 : m54_L12 c * d1 + m54_L22 c * d2 + m54_L23 c * d3 = 0 := h_lin _ _ _ _ ha.2.1 hb.2.1
    have hd3 : m54_L13 c * d1 + m54_L23 c * d2 + m54_L33 c * d3 = 0 := h_lin _ _ _ _ ha.2.2 hb.2.2
    have hE0 : m54_coupledEnergy3 c d1 d2 d3 = 0 := by
      rw [← m54_energy3_quadratic_form c d1 d2 d3, hd1, hd2, hd3,
          mul_zero, mul_zero, mul_zero, add_zero, add_zero, div_eq_mul_inv 0 2, zero_mul]
    have hdz := (hE_zero d1 d2 d3).mp hE0
    exact ⟨sub_eq_zero_iff.mp hdz.1, sub_eq_zero_iff.mp hdz.2.1, sub_eq_zero_iff.mp hdz.2.2⟩
  exact ⟨hE_nn, hE_zero, hdet_pos, h_uniq⟩

/-!
### 54.6 Breakthrough Three-Winding Simultaneous Zero-Input-AND-Zero-Output-Ripple Synthesis
-/

/-- **Flagship Theorem 8 (`invented_three_winding_simultaneous_dual_port_zero_ripple`)**:
    **Simultaneous Zero-Input-AND-Zero-Output-Ripple Integrated Three-Winding Converter Theorem**:
    1. **Necessary & Sufficient Physical Steering Synthesis**: On a 3-winding shared core (`R_mag > 0`,
       `N₃ ≠ 0`) under common switching excitation `(dt · v_sw, dt · v_sw, dt · v_sw)` with `dt ≠ 0`,
       `v_sw ≠ 0`, there exists an auxiliary tank ripple `Δi₃` achieving **simultaneous zero input
       ripple `Δi₁ = 0` AND zero output ripple `Δi₂ = 0`** **if and only if**
       `N₁ ≠ 0 ∧ N₁ = N₂ ∧ L_lk3 = (N₃ · (N₁ - N₃)) / R_mag`!
    2. **Strict Positive-Definite Realizability & Unique Solution**: Choosing `0 < N₃ < N₁`, `N₂ = N₁`,
       arbitrary positive port leakages `L_lk1 > 0`, `L_lk2 > 0`, and tank trim inductance
       `L_lk3 = (N₃ · (N₁ - N₃)) / R_mag > 0` yields `L₁₃ = L₂₃ = L₃₃ = (N₁ N₃) / R_mag > 0`,
       strict positive-definiteness (`det_L₃ > 0`), and for **EVERY** `(dt, v_sw)` the **unique**
       Faraday solution is `Δi₁ = 0`, `Δi₂ = 0`, and `Δi₃ = (dt / L₁₃) · v_sw`! -/
theorem invented_three_winding_simultaneous_dual_port_zero_ripple
    (c : m54_ThreeWindingCore F)
    (hR : (0 : F) < c.R_mag)
    (hN3_ne : c.N3 ≠ 0) :
    (∀ dt v_sw : F, dt ≠ 0 → v_sw ≠ 0 →
      ((∃ di3 : F, m54_ThreeWindingFluxEqs c (dt * v_sw) (dt * v_sw) (dt * v_sw) 0 0 di3) ↔
        (c.N1 ≠ 0 ∧ c.N1 = c.N2 ∧ c.L_lk3 = (c.N3 * (c.N1 - c.N3)) / c.R_mag))) ∧
    ((0 : F) < c.N3 → c.N3 < c.N1 → c.N2 = c.N1 →
      (0 : F) < c.L_lk1 → (0 : F) < c.L_lk2 →
      c.L_lk3 = (c.N3 * (c.N1 - c.N3)) / c.R_mag →
        (0 : F) < c.L_lk3 ∧
        (0 : F) < m54_det3 c ∧
        (∀ dt v_sw di1 di2 di3 : F,
          m54_ThreeWindingFluxEqs c (dt * v_sw) (dt * v_sw) (dt * v_sw) di1 di2 di3 ↔
            (di1 = 0 ∧ di2 = 0 ∧ di3 = (dt / m54_L13 c) * v_sw))) := by
  have hR_ne : c.R_mag ≠ 0 := ne_of_gt hR
  have h_lk3_iff :
      m54_L33 c = m54_L13 c ↔ c.L_lk3 = (c.N3 * (c.N1 - c.N3)) / c.R_mag := by
    unfold m54_L33 m54_L13
    have h_diff : (c.N3 * (c.N1 - c.N3)) / c.R_mag =
        (c.N1 * c.N3) / c.R_mag - sq c.N3 / c.R_mag := by
      unfold sq
      rw [mul_sub c.N3 c.N1 c.N3, mul_comm c.N3 c.N1, m54_sub_div]
    rw [h_diff]
    constructor
    · intro h
      calc c.L_lk3
        _ = (sq c.N3 / c.R_mag + c.L_lk3) - sq c.N3 / c.R_mag := by
            rw [add_comm (sq c.N3 / c.R_mag) c.L_lk3, add_sub_cancel]
        _ = (c.N1 * c.N3) / c.R_mag - sq c.N3 / c.R_mag := by rw [h]
    · intro h
      rw [h, add_comm (sq c.N3 / c.R_mag), sub_add_cancel]
  constructor
  · intro dt v_sw hdt hv
    have h_rhs_ne : dt * v_sw ≠ 0 := mul_ne_zero hdt hv
    constructor
    · intro hex
      cases hex with
      | intro di3 hflux =>
        have hz := (m54_threeWindingFluxEqs_at_zero_ports c (dt * v_sw) (dt * v_sw) (dt * v_sw) di3).mp hflux
        have h1 := hz.1
        have h2 := hz.2.1
        have h3 := hz.2.2
        have hdi3_ne : di3 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at h1
          exact h_rhs_ne h1.symm
        have hN1_ne : c.N1 ≠ 0 := by
          intro hN1_0
          unfold m54_L13 at h1
          rw [hN1_0, zero_mul, div_eq_mul_inv 0 c.R_mag, zero_mul, zero_mul] at h1
          exact h_rhs_ne h1.symm
        have hL12_eq : m54_L13 c = m54_L23 c :=
          eq_of_mul_right_cancel hdi3_ne (h1.trans h2.symm)
        have hL31_eq : m54_L33 c = m54_L13 c :=
          eq_of_mul_right_cancel hdi3_ne (h3.trans h1.symm)
        have hN12 : c.N1 = c.N2 := by
          unfold m54_L13 m54_L23 at hL12_eq
          have h_mul : c.N1 * c.N3 = c.N2 * c.N3 := by
            calc c.N1 * c.N3
              _ = ((c.N1 * c.N3) / c.R_mag) * c.R_mag :=
                  (div_mul_cancel (c.N1 * c.N3) hR_ne).symm
              _ = ((c.N2 * c.N3) / c.R_mag) * c.R_mag := by rw [hL12_eq]
              _ = c.N2 * c.N3 := div_mul_cancel (c.N2 * c.N3) hR_ne
          exact eq_of_mul_right_cancel hN3_ne h_mul
        exact ⟨hN1_ne, hN12, h_lk3_iff.mp hL31_eq⟩
    · intro hcond
      have hN1_ne := hcond.1
      have hL23_eq : m54_L23 c = m54_L13 c := by
        unfold m54_L23 m54_L13
        rw [hcond.2.1]
      have hL33_eq : m54_L33 c = m54_L13 c := h_lk3_iff.mpr hcond.2.2
      refine ⟨(dt / m54_L13 c) * v_sw, ?_⟩
      have hL13_ne : m54_L13 c ≠ 0 := by
        unfold m54_L13
        rw [div_eq_mul_inv]
        exact mul_ne_zero (mul_ne_zero hN1_ne hN3_ne) (ne_of_gt (inv_pos hR))
      have h_cancel : m54_L13 c * ((dt / m54_L13 c) * v_sw) = dt * v_sw := by
        rw [← mul_assoc (m54_L13 c) (dt / m54_L13 c) v_sw,
            mul_div_cancel_left dt hL13_ne]
      apply (m54_threeWindingFluxEqs_at_zero_ports c (dt * v_sw) (dt * v_sw) (dt * v_sw) _).mpr
      rw [hL23_eq, hL33_eq, h_cancel]
      exact ⟨rfl, rfl, rfl⟩
  · intro hN3_pos hN31 hN21 hlk1 hlk2 hlk3_eq
    have hN1_pos : (0 : F) < c.N1 := OrderedField.lt_trans hN3_pos hN31
    have hlk3_pos : (0 : F) < c.L_lk3 := by
      rw [hlk3_eq]
      exact div_pos (OrderedField.mul_pos hN3_pos (sub_pos_of_lt hN31)) hR
    have h_pd := invented_three_winding_tank_core_positive_definite c hR hlk1 hlk2 hlk3_pos
    have hdet_pos : (0 : F) < m54_det3 c := h_pd.2.2.1
    have hL13_pos : (0 : F) < m54_L13 c := by
      unfold m54_L13
      exact div_pos (OrderedField.mul_pos hN1_pos hN3_pos) hR
    have hL13_ne : m54_L13 c ≠ 0 := ne_of_gt hL13_pos
    have hL23_eq : m54_L23 c = m54_L13 c := by
      unfold m54_L23 m54_L13
      rw [hN21]
    have hL33_eq : m54_L33 c = m54_L13 c := h_lk3_iff.mpr hlk3_eq
    refine ⟨hlk3_pos, hdet_pos, ?_⟩
    intro dt v_sw di1 di2 di3
    have h_witness :
        m54_ThreeWindingFluxEqs c (dt * v_sw) (dt * v_sw) (dt * v_sw)
          0 0 ((dt / m54_L13 c) * v_sw) := by
      have h_cancel : m54_L13 c * ((dt / m54_L13 c) * v_sw) = dt * v_sw := by
        rw [← mul_assoc (m54_L13 c) (dt / m54_L13 c) v_sw,
            mul_div_cancel_left dt hL13_ne]
      apply (m54_threeWindingFluxEqs_at_zero_ports c (dt * v_sw) (dt * v_sw) (dt * v_sw) _).mpr
      rw [hL23_eq, hL33_eq, h_cancel]
      exact ⟨rfl, rfl, rfl⟩
    constructor
    · intro hsol
      exact h_pd.2.2.2 (dt * v_sw) (dt * v_sw) (dt * v_sw)
        di1 di2 di3 0 0 ((dt / m54_L13 c) * v_sw) hsol h_witness
    · intro heq
      rw [heq.1, heq.2.1, heq.2.2]
      exact h_witness

/-- **Flagship Theorem 9 (`invented_isolated_arbitrary_ratio_three_winding_zero_ripple`)**:
    **Generalized Isolated Arbitrary-Turns-Ratio (`N₁ : N₂`) Three-Winding Dual-Zero-Ripple Theorem**:
    In an isolated Ćuk, SEPIC, or flyback-integrated converter with **arbitrary** step-up or step-down
    isolation turns ratio `N₁ : N₂` (`0 < N₁`, `0 < N₂` — no `N₁ = N₂` restriction!), primary port 1
    sees switching excitation `v_sw`, transformer-scaled secondary port 2 sees `(N₂ / N₁) · v_sw`, and
    primary-referred auxiliary tank winding 3 (`0 < N₃ < N₁`) sees `v_sw`.
    Tuning **only** the single auxiliary trim inductor `L_lk3 = (N₃ · (N₁ - N₃)) / R_mag > 0`
    (for **ANY** positive leakages `L_lk1 > 0`, `L_lk2 > 0` and **ANY** `N₂ > 0`) guarantees a strictly
    positive-definite core (`det_L₃ > 0`) whose **unique** Faraday solution is `Δi₁ = 0`, `Δi₂ = 0`,
    and `Δi₃ = (dt / L₁₃) · v_sw`! -/
theorem invented_isolated_arbitrary_ratio_three_winding_zero_ripple
    (c : m54_ThreeWindingCore F)
    (hR : (0 : F) < c.R_mag)
    (hN3_pos : (0 : F) < c.N3)
    (hN31 : c.N3 < c.N1)
    (_hN2_pos : (0 : F) < c.N2)
    (hlk1 : (0 : F) < c.L_lk1)
    (hlk2 : (0 : F) < c.L_lk2)
    (hlk3_eq : c.L_lk3 = (c.N3 * (c.N1 - c.N3)) / c.R_mag) :
    (0 : F) < c.L_lk3 ∧
    (0 : F) < m54_det3 c ∧
    (∀ dt v_sw di1 di2 di3 : F,
      m54_ThreeWindingFluxEqs c
        (dt * v_sw) (dt * ((c.N2 / c.N1) * v_sw)) (dt * v_sw)
        di1 di2 di3 ↔
      (di1 = 0 ∧ di2 = 0 ∧ di3 = (dt / m54_L13 c) * v_sw)) ∧
    (0 : F) < c.N2 / c.N1 := by
  have hN1_pos : (0 : F) < c.N1 := OrderedField.lt_trans hN3_pos hN31
  have hN1_ne : c.N1 ≠ 0 := ne_of_gt hN1_pos
  have hlk3_pos : (0 : F) < c.L_lk3 := by
    rw [hlk3_eq]
    exact div_pos (OrderedField.mul_pos hN3_pos (sub_pos_of_lt hN31)) hR
  have h_pd := invented_three_winding_tank_core_positive_definite c hR hlk1 hlk2 hlk3_pos
  have hL13_pos : (0 : F) < m54_L13 c := by
    unfold m54_L13
    exact div_pos (OrderedField.mul_pos hN1_pos hN3_pos) hR
  have hL13_ne : m54_L13 c ≠ 0 := ne_of_gt hL13_pos
  have hL33_eq : m54_L33 c = m54_L13 c := by
    unfold m54_L33 m54_L13 sq
    rw [hlk3_eq, mul_sub c.N3 c.N1 c.N3, mul_comm c.N3 c.N1, m54_sub_div,
        add_comm ((c.N3 * c.N3) / c.R_mag), sub_add_cancel]
  have hL23_scale : m54_L23 c = (c.N2 / c.N1) * m54_L13 c := by
    unfold m54_L23 m54_L13
    have h_num : (c.N2 / c.N1) * (c.N1 * c.N3) = c.N2 * c.N3 := by
      rw [← mul_assoc (c.N2 / c.N1) c.N1 c.N3, div_mul_cancel c.N2 hN1_ne]
    rw [← m54_mul_div_assoc (c.N2 / c.N1) (c.N1 * c.N3) c.R_mag, h_num]
  refine ⟨hlk3_pos, h_pd.2.2.1, ?_, div_pos _hN2_pos (OrderedField.lt_trans hN3_pos hN31)⟩
  intro dt v_sw di1 di2 di3
  have h_witness :
      m54_ThreeWindingFluxEqs c
        (dt * v_sw) (dt * ((c.N2 / c.N1) * v_sw)) (dt * v_sw)
        0 0 ((dt / m54_L13 c) * v_sw) := by
    have h_cancel1 : m54_L13 c * ((dt / m54_L13 c) * v_sw) = dt * v_sw := by
      rw [← mul_assoc (m54_L13 c) (dt / m54_L13 c) v_sw,
          mul_div_cancel_left dt hL13_ne]
    have h_cancel2 :
        m54_L23 c * ((dt / m54_L13 c) * v_sw) = dt * ((c.N2 / c.N1) * v_sw) := by
      calc m54_L23 c * ((dt / m54_L13 c) * v_sw)
        _ = ((c.N2 / c.N1) * m54_L13 c) * ((dt / m54_L13 c) * v_sw) := by rw [hL23_scale]
        _ = (c.N2 / c.N1) * (m54_L13 c * ((dt / m54_L13 c) * v_sw)) := mul_assoc _ _ _
        _ = (c.N2 / c.N1) * (dt * v_sw) := by rw [h_cancel1]
        _ = dt * ((c.N2 / c.N1) * v_sw) := by
            rw [← mul_assoc (c.N2 / c.N1) dt v_sw, mul_comm (c.N2 / c.N1) dt, mul_assoc]
    apply (m54_threeWindingFluxEqs_at_zero_ports c
      (dt * v_sw) (dt * ((c.N2 / c.N1) * v_sw)) (dt * v_sw) _).mpr
    rw [hL33_eq, h_cancel1, h_cancel2]
    exact ⟨rfl, rfl, rfl⟩
  constructor
  · intro hsol
    exact h_pd.2.2.2
      (dt * v_sw) (dt * ((c.N2 / c.N1) * v_sw)) (dt * v_sw)
      di1 di2 di3 0 0 ((dt / m54_L13 c) * v_sw) hsol h_witness
  · intro heq
    rw [heq.1, heq.2.1, heq.2.2]
    exact h_witness

/-!
### 54.7 Multi-Step Arbitrary PWM Duty-Cycle Trajectory DC Invariance & Implicit-Midpoint Energy Conservation
-/

/-- **Flagship Theorem 10 (`invented_pwm_on_off_arbitrary_duty_zero_port_ripple_trajectory`)**:
    **Exact Multi-Step Arbitrary PWM Duty-Cycle, Variable-Frequency & Load-Transient DC Invariance**:
    Across ANY `K`-step switching sequence `dt : Nat → F`, `v_sw : Nat → F` (covering arbitrary ON/OFF
    PWM duty cycles `D_k`, variable switching frequencies, dead-time intervals, and large-signal
    volt-second transients where `dt_on · V_in + dt_off · (-V_out) ≠ 0`), any trajectory `(i₁, i₂, i₃)`
    governed by the tuned 3-winding Faraday dynamics holds input and output port currents **identically
    constant at their pure DC values** (`i₁ K = i₁ 0` and `i₂ K = i₂ 0`), while the auxiliary tank
    accumulates the exact volt-second trajectory `i₃ K - i₃ 0 = cumTrajectorySum (fun k => (dt k / L₁₃) · v_sw k) K`! -/
theorem invented_pwm_on_off_arbitrary_duty_zero_port_ripple_trajectory
    (c : m54_ThreeWindingCore F)
    (hR : (0 : F) < c.R_mag)
    (hN3_pos : (0 : F) < c.N3)
    (hN31 : c.N3 < c.N1)
    (hN21 : c.N2 = c.N1)
    (hlk1 : (0 : F) < c.L_lk1)
    (hlk2 : (0 : F) < c.L_lk2)
    (hlk3_eq : c.L_lk3 = (c.N3 * (c.N1 - c.N3)) / c.R_mag)
    (dt v_sw i1 i2 i3 : Nat → F)
    (h_dyn : ∀ k : Nat,
      m54_ThreeWindingFluxEqs c
        (dt k * v_sw k) (dt k * v_sw k) (dt k * v_sw k)
        (i1 (k + 1) - i1 k) (i2 (k + 1) - i2 k) (i3 (k + 1) - i3 k)) :
    ∀ K : Nat,
      i1 K = i1 0 ∧
      i2 K = i2 0 ∧
      i3 K - i3 0 = cumTrajectorySum (fun k => (dt k / m54_L13 c) * v_sw k) K := by
  have hN3_ne : c.N3 ≠ 0 := ne_of_gt hN3_pos
  have h_core :=
    (invented_three_winding_simultaneous_dual_port_zero_ripple c hR hN3_ne).2
      hN3_pos hN31 hN21 hlk1 hlk2 hlk3_eq
  intro K
  induction K with
  | zero =>
    show i1 0 = i1 0 ∧ i2 0 = i2 0 ∧ i3 0 - i3 0 = 0
    exact ⟨rfl, rfl, sub_self (i3 0)⟩
  | succ k ih =>
    have h_step := (h_core.2.2 (dt k) (v_sw k)
      (i1 (k + 1) - i1 k) (i2 (k + 1) - i2 k) (i3 (k + 1) - i3 k)).mp (h_dyn k)
    have hi1_next : i1 (k + 1) = i1 0 :=
      (sub_eq_zero_iff.mp h_step.1).trans ih.1
    have hi2_next : i2 (k + 1) = i2 0 :=
      (sub_eq_zero_iff.mp h_step.2.1).trans ih.2.1
    have hi3_next :
        i3 (k + 1) - i3 0 =
          cumTrajectorySum (fun j => (dt j / m54_L13 c) * v_sw j) (k + 1) := by
      show i3 (k + 1) - i3 0 =
        cumTrajectorySum (fun j => (dt j / m54_L13 c) * v_sw j) k +
          (dt k / m54_L13 c) * v_sw k
      calc i3 (k + 1) - i3 0
        _ = (i3 (k + 1) - i3 k) + (i3 k - i3 0) :=
            (sub_add_sub_cancel (i3 (k + 1)) (i3 k) (i3 0)).symm
        _ = (i3 k - i3 0) + (i3 (k + 1) - i3 k) := add_comm _ _
        _ = cumTrajectorySum (fun j => (dt j / m54_L13 c) * v_sw j) k +
              (dt k / m54_L13 c) * v_sw k := by
            rw [ih.2.2, h_step.2.2]
    exact ⟨hi1_next, hi2_next, hi3_next⟩

/-- Auxiliary AC ripple-tank film capacitor stored dielectric energy `E_cap(v_tank) = (C_tank · v_tank²) / 2`. -/
def m54_tankCapEnergy (C_tank v_tank : F) : F :=
  (C_tank * sq v_tank) / 2

/-- Input and output port filter-capacitor AC ripple ESR Joule heating over step `dt`:
    `Q_esr_ports = dt · (R_esr1 · Δi₁² + R_esr2 · Δi₂²)`. -/
def m54_portCapEsrLoss (dt R_esr1 R_esr2 di1 di2 : F) : F :=
  dt * (R_esr1 * sq di1 + R_esr2 * sq di2)

/-- Exact general symmetric 3-winding implicit-midpoint magnetic energy increment identity
    (derived purely from `midpoint_quadratic_diff` and `bilinear_midpoint_diff`, zero energy axioms!). -/
theorem m54_energy3_midpoint_diff
    (L11 L22 L33 L12 L13 L23 i1_0 i2_0 i3_0 i1_1 i2_1 i3_1 : F) :
    m54_energy3 L11 L22 L33 L12 L13 L23 i1_1 i2_1 i3_1 -
      m54_energy3 L11 L22 L33 L12 L13 L23 i1_0 i2_0 i3_0 =
    (L11 * (i1_1 - i1_0) + L12 * (i2_1 - i2_0) + L13 * (i3_1 - i3_0)) * ((i1_1 + i1_0) / 2) +
    (L12 * (i1_1 - i1_0) + L22 * (i2_1 - i2_0) + L23 * (i3_1 - i3_0)) * ((i2_1 + i2_0) / 2) +
    (L13 * (i1_1 - i1_0) + L23 * (i2_1 - i2_0) + L33 * (i3_1 - i3_0)) * ((i3_1 + i3_0) / 2) := by
  unfold m54_energy3
  let di1 := i1_1 - i1_0
  let di2 := i2_1 - i2_0
  let di3 := i3_1 - i3_0
  let m1 := (i1_1 + i1_0) / 2
  let m2 := (i2_1 + i2_0) / 2
  let m3 := (i3_1 + i3_0) / 2
  have h_split :
      (((L11 * sq i1_1) / 2 + (L22 * sq i2_1) / 2 + (L33 * sq i3_1) / 2) +
        (L12 * (i1_1 * i2_1) + L13 * (i1_1 * i3_1) + L23 * (i2_1 * i3_1))) -
      (((L11 * sq i1_0) / 2 + (L22 * sq i2_0) / 2 + (L33 * sq i3_0) / 2) +
        (L12 * (i1_0 * i2_0) + L13 * (i1_0 * i3_0) + L23 * (i2_0 * i3_0))) =
      (((L11 * sq i1_1) / 2 - (L11 * sq i1_0) / 2) +
       ((L22 * sq i2_1) / 2 - (L22 * sq i2_0) / 2) +
       ((L33 * sq i3_1) / 2 - (L33 * sq i3_0) / 2)) +
      ((L12 * (i1_1 * i2_1) - L12 * (i1_0 * i2_0)) +
       (L13 * (i1_1 * i3_1) - L13 * (i1_0 * i3_0)) +
       (L23 * (i2_1 * i3_1) - L23 * (i2_0 * i3_0))) := by
    apply Eq.symm
    rw [sub_add_sub_comm
          ((L11 * sq i1_1) / 2) ((L11 * sq i1_0) / 2)
          ((L22 * sq i2_1) / 2) ((L22 * sq i2_0) / 2),
        sub_add_sub_comm
          ((L11 * sq i1_1) / 2 + (L22 * sq i2_1) / 2)
          ((L11 * sq i1_0) / 2 + (L22 * sq i2_0) / 2)
          ((L33 * sq i3_1) / 2) ((L33 * sq i3_0) / 2),
        sub_add_sub_comm
          (L12 * (i1_1 * i2_1)) (L12 * (i1_0 * i2_0))
          (L13 * (i1_1 * i3_1)) (L13 * (i1_0 * i3_0)),
        sub_add_sub_comm
          (L12 * (i1_1 * i2_1) + L13 * (i1_1 * i3_1))
          (L12 * (i1_0 * i2_0) + L13 * (i1_0 * i3_0))
          (L23 * (i2_1 * i3_1)) (L23 * (i2_0 * i3_0)),
        sub_add_sub_comm]
  rw [h_split,
      midpoint_quadratic_diff L11 i1_1 i1_0,
      midpoint_quadratic_diff L22 i2_1 i2_0,
      midpoint_quadratic_diff L33 i3_1 i3_0]
  have h_mut (M a0 a1 b0 b1 : F) :
      M * (a1 * b1) - M * (a0 * b0) =
        (M * (b1 - b0)) * ((a1 + a0) / 2) + (M * (a1 - a0)) * ((b1 + b0) / 2) := by
    rw [← mul_sub M (a1 * b1) (a0 * b0),
        bilinear_midpoint_diff a0 a1 b0 b1,
        mul_add,
        mul_comm ((a1 + a0) / 2) (b1 - b0),
        ← mul_assoc M (b1 - b0) ((a1 + a0) / 2),
        ← mul_assoc M (a1 - a0) ((b1 + b0) / 2)]
  rw [h_mut L12 i1_0 i1_1 i2_0 i2_1,
      h_mut L13 i1_0 i1_1 i3_0 i3_1,
      h_mut L23 i2_0 i2_1 i3_0 i3_1]
  show ((L11 * di1 * m1 + L22 * di2 * m2) + L33 * di3 * m3) +
      (((L12 * di2 * m1 + L12 * di1 * m2) + (L13 * di3 * m1 + L13 * di1 * m3)) +
       (L23 * di3 * m2 + L23 * di2 * m3)) =
    (L11 * di1 + L12 * di2 + L13 * di3) * m1 +
    (L12 * di1 + L22 * di2 + L23 * di3) * m2 +
    (L13 * di1 + L23 * di2 + L33 * di3) * m3
  rw [add_mul (L11 * di1 + L12 * di2) (L13 * di3) m1,
      add_mul (L11 * di1) (L12 * di2) m1,
      add_mul (L12 * di1 + L22 * di2) (L23 * di3) m2,
      add_mul (L12 * di1) (L22 * di2) m2,
      add_mul (L13 * di1 + L23 * di2) (L33 * di3) m3,
      add_mul (L13 * di1) (L23 * di2) m3]
  let p11 := L11 * di1 * m1
  let p12 := L12 * di2 * m1
  let p13 := L13 * di3 * m1
  let p21 := L12 * di1 * m2
  let p22 := L22 * di2 * m2
  let p23 := L23 * di3 * m2
  let p31 := L13 * di1 * m3
  let p32 := L23 * di2 * m3
  let p33 := L33 * di3 * m3
  show ((p11 + p22) + p33) + (((p12 + p21) + (p13 + p31)) + (p23 + p32)) =
    ((p11 + p12 + p13) + (p21 + p22 + p23)) + (p31 + p32 + p33)
  have h_cross_group :
      ((p12 + p21) + (p13 + p31)) + (p23 + p32) =
        ((p12 + p13) + (p21 + p23)) + (p31 + p32) := by
    calc ((p12 + p21) + (p13 + p31)) + (p23 + p32)
      _ = ((p12 + p13) + (p21 + p31)) + (p23 + p32) := by
          rw [add_add_add_comm p12 p21 p13 p31]
      _ = (p12 + p13) + ((p21 + p31) + (p23 + p32)) := add_assoc _ _ _
      _ = (p12 + p13) + ((p21 + p23) + (p31 + p32)) := by
          rw [add_add_add_comm p21 p31 p23 p32]
      _ = ((p12 + p13) + (p21 + p23)) + (p31 + p32) := (add_assoc _ _ _).symm
  have h12_merge :
      (p11 + p22) + ((p12 + p13) + (p21 + p23)) =
        (p11 + p12 + p13) + (p21 + p22 + p23) := by
    calc (p11 + p22) + ((p12 + p13) + (p21 + p23))
      _ = (p11 + (p12 + p13)) + (p22 + (p21 + p23)) :=
          add_add_add_comm p11 p22 (p12 + p13) (p21 + p23)
      _ = (p11 + p12 + p13) + (p21 + p22 + p23) := by
          rw [← add_assoc p11 p12 p13, ← add_assoc p22 p21 p23, add_comm p22 p21]
  have h3_merge : p33 + (p31 + p32) = p31 + p32 + p33 := by
    rw [add_comm p33 (p31 + p32)]
  rw [h_cross_group,
      add_add_add_comm (p11 + p22) p33 ((p12 + p13) + (p21 + p23)) (p31 + p32),
      h12_merge, h3_merge]

/-- **Flagship Theorem 11 (`invented_three_winding_zero_ripple_energy_conservation_and_zero_esr_loss`)**:
    **Exact Multi-Winding + Auxiliary-Tank-Capacitor Implicit-Midpoint Energy Conservation & Zero Port-Capacitor ESR Heating**:
    1. **Exact First-Law Energy Balance (Zero Energy Postulates!)**: When the 3-winding core `(i₁, i₂, i₃)`
       is coupled to an internal AC ripple-tank film capacitor `C_tank` (`C_tank · (v_tank₁ - v_tank₀) = dt · i₃_mid`,
       with net tank-port excitation `v₃_sw - v_tank_mid`), the total stored magnetic + tank-capacitor energy increment
       equals exact external switching port work:
       `(E_mag₃(i_1) + E_cap(v_tank₁)) - (E_mag₃(i_0) + E_cap(v_tank₀)) = dt · (v₁ · i₁_mid + v₂ · i₂_mid + v₃_sw · i₃_mid)`!
    2. **Identical Zero Input & Output Filter-Capacitor ESR Ripple Loss**: Under the tuned 3-winding
       steering synthesis (`0 < N₃ < N₁`, `N₂ = N₁`, `L_lk3 = (N₃ (N₁ - N₃)) / R_mag`), when all three
       windings share switching AC volt-seconds `v_sw`, input AND output capacitor AC ripple ESR losses
       `m54_portCapEsrLoss dt R_esr1 R_esr2 Δi₁ Δi₂` drop **identically to `0`**, whereas any unsteered
       ripple (`Δi₁ ≠ 0` with `R_esr1 > 0`, `R_esr2 ≥ 0`, `dt > 0`) incurs strictly positive ESR heat `0 < Q_esr`! -/
theorem invented_three_winding_zero_ripple_energy_conservation_and_zero_esr_loss
    (c : m54_ThreeWindingCore F)
    (C_tank dt v1 v2 v3_sw R_esr1 R_esr2 : F)
    (i1_0 i2_0 i3_0 i1_1 i2_1 i3_1 v_tank0 v_tank1 : F)
    (h_faraday :
      m54_ThreeWindingFluxEqs c
        (dt * v1) (dt * v2) (dt * (v3_sw - (v_tank1 + v_tank0) / 2))
        (i1_1 - i1_0) (i2_1 - i2_0) (i3_1 - i3_0))
    (h_cap : C_tank * (v_tank1 - v_tank0) = dt * ((i3_1 + i3_0) / 2)) :
    ((m54_coupledEnergy3 c i1_1 i2_1 i3_1 + m54_tankCapEnergy C_tank v_tank1) -
     (m54_coupledEnergy3 c i1_0 i2_0 i3_0 + m54_tankCapEnergy C_tank v_tank0) =
      dt * (v1 * ((i1_1 + i1_0) / 2) +
            v2 * ((i2_1 + i2_0) / 2) +
            v3_sw * ((i3_1 + i3_0) / 2))) ∧
    ((i1_1 - i1_0 = 0 ∧ i2_1 - i2_0 = 0) →
      m54_portCapEsrLoss dt R_esr1 R_esr2 (i1_1 - i1_0) (i2_1 - i2_0) = 0) ∧
    ((0 : F) < dt → (0 : F) < R_esr1 → (0 : F) ≤ R_esr2 → i1_1 - i1_0 ≠ 0 →
      (0 : F) < m54_portCapEsrLoss dt R_esr1 R_esr2 (i1_1 - i1_0) (i2_1 - i2_0)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold m54_coupledEnergy3 m54_tankCapEnergy
    rw [← sub_add_sub_comm
          (m54_energy3 (m54_L11 c) (m54_L22 c) (m54_L33 c) (m54_L12 c) (m54_L13 c) (m54_L23 c) i1_1 i2_1 i3_1)
          (m54_energy3 (m54_L11 c) (m54_L22 c) (m54_L33 c) (m54_L12 c) (m54_L13 c) (m54_L23 c) i1_0 i2_0 i3_0)
          ((C_tank * sq v_tank1) / 2) ((C_tank * sq v_tank0) / 2),
        m54_energy3_midpoint_diff,
        midpoint_quadratic_diff C_tank v_tank1 v_tank0,
        h_faraday.1, h_faraday.2.1, h_faraday.2.2, h_cap]
    let m1 := (i1_1 + i1_0) / 2
    let m2 := (i2_1 + i2_0) / 2
    let m3 := (i3_1 + i3_0) / 2
    let vm := (v_tank1 + v_tank0) / 2
    show ((dt * v1) * m1 + (dt * v2) * m2 + (dt * (v3_sw - vm)) * m3) + (dt * m3) * vm =
      dt * (v1 * m1 + v2 * m2 + v3_sw * m3)
    have h_tank_cancel :
        (dt * (v3_sw - vm)) * m3 + (dt * m3) * vm = dt * (v3_sw * m3) := by
      calc (dt * (v3_sw - vm)) * m3 + (dt * m3) * vm
        _ = dt * ((v3_sw - vm) * m3) + dt * (vm * m3) := by
            rw [mul_assoc dt (v3_sw - vm) m3, mul_assoc dt m3 vm, mul_comm m3 vm]
        _ = dt * ((v3_sw - vm) * m3 + vm * m3) := (mul_add dt _ _).symm
        _ = dt * (((v3_sw - vm) + vm) * m3) := by rw [← add_mul (v3_sw - vm) vm m3]
        _ = dt * (v3_sw * m3) := by rw [sub_add_cancel v3_sw vm]
    rw [add_assoc ((dt * v1) * m1 + (dt * v2) * m2), h_tank_cancel,
        mul_assoc dt v1 m1, mul_assoc dt v2 m2,
        ← mul_add dt (v1 * m1) (v2 * m2),
        ← mul_add dt (v1 * m1 + v2 * m2) (v3_sw * m3)]
  · intro h_zero
    unfold m54_portCapEsrLoss
    rw [h_zero.1, h_zero.2, m54_sq_zero, mul_zero, mul_zero, add_zero, mul_zero]
  · intro hdt hR1 hR2 hdi1_ne
    unfold m54_portCapEsrLoss
    have h1_pos : (0 : F) < R_esr1 * sq (i1_1 - i1_0) :=
      OrderedField.mul_pos hR1 (sq_pos_of_ne_zero hdi1_ne)
    have h2_nn : (0 : F) ≤ R_esr2 * sq (i2_1 - i2_0) :=
      mul_nonneg hR2 (sq_nonneg (i2_1 - i2_0))
    exact OrderedField.mul_pos hdt (add_pos_of_pos_of_nonneg h1_pos h2_nn)

/-- **Flagship Theorem 12 (`invented_three_winding_multi_step_trajectory_conservation`)**:
    **`K`-Step Variable-`dt` Coupled Three-Winding + Auxiliary-Tank Trajectory Energy Conservation**:
    Across any `K`-step variable-timestep switching trajectory `(i₁, i₂, i₃, v_tank)` with winding
    midpoint Joule losses `dJ k` and external switching work `dW k`, cumulative stored magnetic +
    auxiliary-tank dielectric energy plus cumulative Joule dissipation equals cumulative external
    switching work identically (zero numerical energy drift across arbitrary `K : Nat` steps!). -/
theorem invented_three_winding_multi_step_trajectory_conservation
    (c : m54_ThreeWindingCore F)
    (C_tank : F)
    (K : Nat)
    (i1 i2 i3 v_tank dJ dW : Nat → F)
    (h_step : ∀ k : Nat,
      ((m54_coupledEnergy3 c (i1 (k + 1)) (i2 (k + 1)) (i3 (k + 1)) +
          m54_tankCapEnergy C_tank (v_tank (k + 1))) -
       (m54_coupledEnergy3 c (i1 k) (i2 k) (i3 k) +
          m54_tankCapEnergy C_tank (v_tank k))) + dJ k = dW k) :
    ((m54_coupledEnergy3 c (i1 K) (i2 K) (i3 K) + m54_tankCapEnergy C_tank (v_tank K)) -
     (m54_coupledEnergy3 c (i1 0) (i2 0) (i3 0) + m54_tankCapEnergy C_tank (v_tank 0))) +
      cumTrajectorySum dJ K =
      cumTrajectorySum dW K :=
  simulator_trajectory_conservation K
    (fun k => m54_coupledEnergy3 c (i1 k) (i2 k) (i3 k) + m54_tankCapEnergy C_tank (v_tank k))
    dJ dW h_step

end DualInductorRippleCancellationZeroEMIConverterModule
