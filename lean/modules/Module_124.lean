/-! ## Module 124: Slobodan Ćuk's Exact `0.0 A` Zero-Ripple Current Steering in Coupled Inductors (`k = √(L_1/L_2) < 1`) & Integrated Three-Winding Dual-Zero-Ripple Power Magnetics (`Init`-Only, Zero `Classical.choice`) -/

section CukZeroRippleCoupledInductorSteeringAndIntegratedMagneticsModule

variable {F : Type u} [OrderedField F]

/-! ### Section 124.1: Constructive Field Algebra Helpers & Uncoupled / Unit-Coupled No-Go Theorems -/

/-- Nonzero witness `(1 : F) ≠ 0` in any `OrderedField F`. -/
private theorem m124_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one

/-- Nonzero witness `(3 : F) ≠ 0` in any `OrderedField F`. -/
private theorem m124_three_ne_zero : (3 : F) ≠ 0 :=
  ne_of_gt three_pos

/-- Doubling by left multiplication: `(2 : F) * x = x + x`. -/
private theorem m124_two_mul (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

/-- Zero numerator division identity: `(0 : F) / a = 0`. -/
private theorem m124_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

/-- Negation pulls through division numerator: `(-a) / b = -(a / b)`. -/
private theorem m124_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

/-- Proper positive fraction bound: `0 < a` and `a < b` imply `a / b < 1`. -/
theorem m124_div_lt_one_of_pos_of_lt {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    a / b < 1 := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have hinv : (0 : F) < inv b := inv_pos hb
  have hlt : a * inv b < b * inv b := mul_lt_mul_of_pos_right hab hinv
  rw [← div_eq_mul_inv a b, mul_inv_cancel (ne_of_gt hb)] at hlt
  exact hlt

/-- Binomial square expansion over `OrderedField F`:
    `sq (a + b) = (sq a + 2 * (a * b)) + sq b`. -/
private theorem m124_sq_add_expand (a b : F) :
    sq (a + b) = (sq a + 2 * (a * b)) + sq b := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = ((a * a + a * b) + a * b) + b * b := (add_assoc (a * a + a * b) (a * b) (b * b)).symm
    _ = (a * a + (a * b + a * b)) + b * b := by rw [add_assoc (a * a) (a * b) (a * b)]
    _ = (a * a + 2 * (a * b)) + b * b := by rw [← m124_two_mul (a * b)]

/-- Peak-to-peak current ripple increment `Δi = (v_sw * dt) / L` across an uncoupled inductor `L`
    subjected to constant PWM switching voltage `v_sw` over sub-interval `dt`. -/
def m124_uncoupledInductorRipple (L v_sw dt : F) : F :=
  (v_sw * dt) / L

/-- **Flagship Theorem 124.1 (`invented_m124_uncoupled_finite_inductor_nonzero_pwm_ripple_impossibility_nogo`)**:
    Any finite uncoupled inductor `0 < L` subjected to non-zero PWM switching voltage `v_sw ≠ 0`
    over a positive switching sub-interval `0 < dt` MUST exhibit strictly non-zero current ripple
    `Δi = (v_sw * dt) / L ≠ 0` (`Δi = 0 → False`), and Faraday's flux-linkage increment law
    `L * di = v_sw * dt` admits no zero-ripple solution `di = 0`. -/
theorem invented_m124_uncoupled_finite_inductor_nonzero_pwm_ripple_impossibility_nogo
    {L v_sw dt : F} (hL : (0 : F) < L) (hv : v_sw ≠ 0) (hdt : (0 : F) < dt) :
    m124_uncoupledInductorRipple L v_sw dt ≠ 0 ∧
    (m124_uncoupledInductorRipple L v_sw dt = 0 → False) ∧
    (∀ di : F, L * di = v_sw * dt → di = 0 → False) := by
  have hvolt_sec_ne : v_sw * dt ≠ 0 := mul_ne_zero hv (ne_of_gt hdt)
  have hinvL_ne : inv L ≠ 0 := ne_of_gt (inv_pos hL)
  have hrip_ne : m124_uncoupledInductorRipple L v_sw dt ≠ 0 := by
    unfold m124_uncoupledInductorRipple
    rw [div_eq_mul_inv]
    exact mul_ne_zero hvolt_sec_ne hinvL_ne
  refine ⟨hrip_ne, fun h0 => hrip_ne h0, ?_⟩
  intro di hfar hdi0
  rw [hdi0, mul_zero] at hfar
  exact hvolt_sec_ne hfar.symm

/-- Two-winding reciprocal coupled-inductor parameter record `(L_1, L_2, M)`. -/
structure M124CoupledInductor2W (F : Type u) where
  L1 : F
  L2 : F
  M  : F

/-- Inductance matrix determinant `det(L) = L_1 * L_2 - M^2`. -/
def m124_det2W (P : M124CoupledInductor2W F) : F :=
  P.L1 * P.L2 - sq P.M

/-- Squared magnetic coupling coefficient `k^2 = M^2 / (L_1 * L_2)`. -/
def m124_couplingSq2W (P : M124CoupledInductor2W F) : F :=
  sq P.M / (P.L1 * P.L2)

/-- Twice the stored magnetic energy quadratic form `i^T L i = L_1 i_1^2 + 2 M i_1 i_2 + L_2 i_2^2`. -/
def m124_quadForm2W (P : M124CoupledInductor2W F) (i1 i2 : F) : F :=
  (P.L1 * sq i1 + 2 * (P.M * (i1 * i2))) + P.L2 * sq i2

/-- Coupled two-winding Faraday constitutive equations:
    `L_1 * di_1 + M * di_2 = v_1` and `M * di_1 + L_2 * di_2 = v_2`. -/
def m124_satisfiesFaraday2W (P : M124CoupledInductor2W F) (v1 v2 di1 di2 : F) : Prop :=
  P.L1 * di1 + P.M * di2 = v1 ∧ P.M * di1 + P.L2 * di2 = v2

/-- Primary short-circuit leakage inductance `L_sc1 = L_1 - M^2 / L_2 = det(L) / L_2`. -/
def m124_shortCircuitInductance1 (P : M124CoupledInductor2W F) : F :=
  P.L1 - sq P.M / P.L2

/-- **Flagship Theorem 124.2 (`invented_m124_tight_unit_coupling_equal_turns_short_circuit_degeneracy_nogo`)**:
    If two coupled windings have tight unit coupling and equal turns `L_1 = L_2 = M > 0`
    (`det = 0`, `k^2 = 1`, `n = 1`), the inductance matrix is singular:
    (1) `det(L) = 0`, `k^2 = 1`, and the differential-mode current `(1, -1)` has zero magnetic energy,
    (2) Under equal switching voltage `v_1 = v_2 = v_sw`, `(di_1, di_2)` is NOT uniquely determined:
        for every circulating differential slew `δ ≠ 0`, `(di_1 + δ, di_2 - δ)` satisfies the exact
        same Faraday equations with `di_1 + δ ≠ di_1` and `di_2 - δ ≠ di_2`, and
    (3) Any slightest voltage mismatch `v_1 ≠ v_2` causes outright inconsistency (`False`),
    proving why controlled physical leakage (`0 < k^2 < 1`, `det > 0`) is essential! -/
theorem invented_m124_tight_unit_coupling_equal_turns_short_circuit_degeneracy_nogo
    (P : M124CoupledInductor2W F) (hL1 : (0 : F) < P.L1)
    (hL2_eq : P.L2 = P.L1) (hM_eq : P.M = P.L1) :
    m124_det2W P = 0 ∧
    m124_couplingSq2W P = 1 ∧
    m124_quadForm2W P 1 (-(1 : F)) = 0 ∧
    (∀ v_sw di1 di2 δ : F, δ ≠ 0 →
      m124_satisfiesFaraday2W P v_sw v_sw di1 di2 →
      m124_satisfiesFaraday2W P v_sw v_sw (di1 + δ) (di2 - δ) ∧
      di1 + δ ≠ di1 ∧ di2 - δ ≠ di2) ∧
    (∀ v1 v2 di1 di2 : F, v1 ≠ v2 → m124_satisfiesFaraday2W P v1 v2 di1 di2 → False) := by
  have hL1_ne : P.L1 ≠ 0 := ne_of_gt hL1
  have hsq_ne : sq P.L1 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hL1_ne)
  have hdet : m124_det2W P = 0 := by
    unfold m124_det2W sq
    rw [hL2_eq, hM_eq, sub_self]
  have hk : m124_couplingSq2W P = 1 := by
    unfold m124_couplingSq2W
    rw [hL2_eq, hM_eq]
    show sq P.L1 / sq P.L1 = 1
    rw [div_eq_mul_inv, mul_inv_cancel hsq_ne]
  have hquad : m124_quadForm2W P 1 (-(1 : F)) = 0 := by
    unfold m124_quadForm2W sq
    rw [hL2_eq, hM_eq, one_mul, mul_one, neg_mul_neg, one_mul, mul_one,
        mul_neg, mul_one, m124_two_mul (-P.L1),
        ← add_assoc P.L1 (-P.L1) (-P.L1), add_neg_cancel, zero_add, neg_add_cancel]
  refine ⟨hdet, hk, hquad, ?_, ?_⟩
  · intro v_sw di1 di2 δ hδ hfar
    have hshift : P.L1 * (di1 + δ) + P.L1 * (di2 - δ) = P.L1 * di1 + P.L1 * di2 := by
      calc P.L1 * (di1 + δ) + P.L1 * (di2 - δ)
        _ = (P.L1 * di1 + P.L1 * δ) + (P.L1 * di2 - P.L1 * δ) := by rw [mul_add, mul_sub]
        _ = P.L1 * di1 + (P.L1 * δ + (P.L1 * di2 - P.L1 * δ)) := add_assoc _ _ _
        _ = P.L1 * di1 + ((P.L1 * di2 - P.L1 * δ) + P.L1 * δ) := by
            rw [add_comm (P.L1 * δ) (P.L1 * di2 - P.L1 * δ)]
        _ = P.L1 * di1 + P.L1 * di2 := by rw [sub_add_cancel]
    have hf1 : P.L1 * (di1 + δ) + P.M * (di2 - δ) = v_sw := by
      have hbase := hfar.1
      rw [hM_eq] at hbase ⊢
      rw [hshift, hbase]
    have hf2 : P.M * (di1 + δ) + P.L2 * (di2 - δ) = v_sw := by
      have hbase := hfar.2
      rw [hM_eq, hL2_eq] at hbase ⊢
      rw [hshift, hbase]
    have hne1 : di1 + δ ≠ di1 := by
      intro heq
      have h0 : δ = 0 := add_left_cancel (a := di1) (heq.trans (add_zero di1).symm)
      exact hδ h0
    have hne2 : di2 - δ ≠ di2 := by
      intro heq
      rw [sub_eq_add_neg] at heq
      have h0 : -δ = 0 := add_left_cancel (a := di2) (heq.trans (add_zero di2).symm)
      exact hδ (eq_zero_of_neg_eq_zero h0)
    exact ⟨⟨hf1, hf2⟩, hne1, hne2⟩
  · intro v1 v2 di1 di2 hvne hfar
    have h1 := hfar.1
    have h2 := hfar.2
    rw [hM_eq] at h1
    rw [hM_eq, hL2_eq] at h2
    exact hvne (h1.symm.trans h2)

/-! ### Section 124.2: Positive-Definite Coupled Inductors, Cramer Uniqueness, & Slobodan Ćuk's Exact `0.0 A` Zero-Ripple Current Steering -/

/-- Exact completing-the-square identity for a 2-winding inductance quadratic form:
    `L_1 * (L_1 i_1^2 + 2 M i_1 i_2 + L_2 i_2^2) = (L_1 i_1 + M i_2)^2 + (L_1 L_2 - M^2) i_2^2`. -/
theorem m124_quadForm2W_completing_square (P : M124CoupledInductor2W F) (i1 i2 : F) :
    P.L1 * m124_quadForm2W P i1 i2 =
      sq (P.L1 * i1 + P.M * i2) + m124_det2W P * sq i2 := by
  unfold m124_quadForm2W m124_det2W
  have ht1 : P.L1 * (P.L1 * sq i1) = sq (P.L1 * i1) := by
    unfold sq
    rw [← mul_assoc P.L1 P.L1 (i1 * i1)]
    exact mul_mul_mul_comm P.L1 P.L1 i1 i1
  have ht2 : P.L1 * (2 * (P.M * (i1 * i2))) = 2 * ((P.L1 * i1) * (P.M * i2)) := by
    calc P.L1 * (2 * (P.M * (i1 * i2)))
      _ = (P.L1 * 2) * (P.M * (i1 * i2)) := (mul_assoc P.L1 2 _).symm
      _ = (2 * P.L1) * (P.M * (i1 * i2)) := by rw [mul_comm P.L1 2]
      _ = 2 * (P.L1 * (P.M * (i1 * i2))) := mul_assoc 2 P.L1 _
      _ = 2 * ((P.L1 * P.M) * (i1 * i2)) := by rw [← mul_assoc P.L1 P.M (i1 * i2)]
      _ = 2 * ((P.L1 * i1) * (P.M * i2)) := by rw [mul_mul_mul_comm P.L1 P.M i1 i2]
  have ht3 : sq (P.M * i2) = sq P.M * sq i2 := by
    unfold sq
    exact mul_mul_mul_comm P.M i2 P.M i2
  calc P.L1 * ((P.L1 * sq i1 + 2 * (P.M * (i1 * i2))) + P.L2 * sq i2)
    _ = (P.L1 * (P.L1 * sq i1) + P.L1 * (2 * (P.M * (i1 * i2)))) + P.L1 * (P.L2 * sq i2) := by
        rw [mul_add, mul_add]
    _ = (sq (P.L1 * i1) + 2 * ((P.L1 * i1) * (P.M * i2))) + (P.L1 * P.L2) * sq i2 := by
        rw [ht1, ht2, ← mul_assoc P.L1 P.L2 (sq i2)]
    _ = (sq (P.L1 * i1) + 2 * ((P.L1 * i1) * (P.M * i2))) +
          (((P.L1 * P.L2) * sq i2 - sq P.M * sq i2) + sq P.M * sq i2) := by
        rw [sub_add_cancel]
    _ = (sq (P.L1 * i1) + 2 * ((P.L1 * i1) * (P.M * i2))) +
          (sq P.M * sq i2 + ((P.L1 * P.L2) * sq i2 - sq P.M * sq i2)) := by
        rw [add_comm ((P.L1 * P.L2) * sq i2 - sq P.M * sq i2) (sq P.M * sq i2)]
    _ = ((sq (P.L1 * i1) + 2 * ((P.L1 * i1) * (P.M * i2))) + sq (P.M * i2)) +
          ((P.L1 * P.L2) * sq i2 - sq P.M * sq i2) := by
        rw [← ht3, ← add_assoc]
    _ = sq (P.L1 * i1 + P.M * i2) + (P.L1 * P.L2 - sq P.M) * sq i2 := by
        rw [← m124_sq_add_expand (P.L1 * i1) (P.M * i2), ← sub_mul]

/-- Sylvester strict positive-definiteness of a 2-winding coupled inductor:
    `0 < L_1` and `0 < L_1 * L_2 - M^2` guarantee `0 < i^T L i` for every nonzero `(i_1, i_2)`. -/
theorem m124_quadForm2W_pos_of_det_pos (P : M124CoupledInductor2W F)
    (hL1 : (0 : F) < P.L1) (hdet : (0 : F) < m124_det2W P)
    {i1 i2 : F} (hne : i1 ≠ 0 ∨ i2 ≠ 0) :
    (0 : F) < m124_quadForm2W P i1 i2 := by
  have h_scaled : (0 : F) < P.L1 * m124_quadForm2W P i1 i2 := by
    rw [m124_quadForm2W_completing_square]
    cases OrderedField.lt_trichotomy i2 0 with
    | inl hi2_lt =>
      have hi2_ne : i2 ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hi2_lt)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (OrderedField.mul_pos hdet (sq_pos_of_ne_zero hi2_ne))
    | inr hrest =>
      cases hrest with
      | inr hi2_gt =>
        exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (OrderedField.mul_pos hdet (sq_pos_of_ne_zero (ne_of_gt hi2_gt)))
      | inl hi2_eq =>
        have hi1_ne : i1 ≠ 0 := by
          cases hne with
          | inl h1 => exact h1
          | inr h2 => exact False.elim (h2 hi2_eq)
        have hterm_ne : P.L1 * i1 + P.M * i2 ≠ 0 := by
          rw [hi2_eq, mul_zero, add_zero]
          exact mul_ne_zero (ne_of_gt hL1) hi1_ne
        exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hterm_ne)
          (mul_nonneg (le_of_lt hdet) (sq_nonneg i2))
  have hinv : (0 : F) < inv P.L1 := inv_pos hL1
  have hres := OrderedField.mul_pos hinv h_scaled
  rw [← mul_assoc (inv P.L1) P.L1 _, inv_mul_cancel (ne_of_gt hL1), one_mul] at hres
  exact hres

/-- Sub-unity magnetic coupling bound `k^2 = M^2 / (L_1 * L_2) < 1` for every strictly
    positive-definite passive 2-winding coupled inductor (`0 < L_1`, `0 < L_2`, `0 < det(L)`). -/
theorem m124_couplingSq2W_lt_one_of_det_pos (P : M124CoupledInductor2W F)
    (hL1 : (0 : F) < P.L1) (hL2 : (0 : F) < P.L2) (hdet : (0 : F) < m124_det2W P) :
    m124_couplingSq2W P < 1 := by
  unfold m124_couplingSq2W
  have hM_lt : sq P.M < P.L1 * P.L2 := lt_of_sub_pos hdet
  have hprod_pos : (0 : F) < P.L1 * P.L2 := OrderedField.mul_pos hL1 hL2
  have hinv_pos : (0 : F) < inv (P.L1 * P.L2) := inv_pos hprod_pos
  have hmul := mul_lt_mul_of_pos_right hM_lt hinv_pos
  rw [← div_eq_mul_inv (sq P.M) (P.L1 * P.L2),
      mul_inv_cancel (ne_of_gt hprod_pos)] at hmul
  exact hmul

/-- Exact Cramer existence-and-uniqueness theorem for any non-degenerate 2-winding coupled inductor
    (`det(L) = L_1 * L_2 - M^2 ≠ 0`):
    `L_1 di_1 + M di_2 = v_1 ∧ M di_1 + L_2 di_2 = v_2` holds if and only if
    `di_1 = (L_2 * v_1 - M * v_2) / det(L)` and `di_2 = (L_1 * v_2 - M * v_1) / det(L)`. -/
theorem m124_cramer2W_unique_solution (P : M124CoupledInductor2W F)
    (hdet : m124_det2W P ≠ 0) (v1 v2 di1 di2 : F) :
    m124_satisfiesFaraday2W P v1 v2 di1 di2 ↔
      (di1 = (P.L2 * v1 - P.M * v2) / m124_det2W P ∧
       di2 = (P.L1 * v2 - P.M * v1) / m124_det2W P) := by
  have h_cancel_add : ∀ a b c : F, (a + c) - (b + c) = a - b := fun a b c => by
    calc (a + c) - (b + c)
      _ = (a - b) + (c - c) := (sub_add_sub_comm a b c c).symm
      _ = a - b := by rw [sub_self, add_zero]
  constructor
  · intro hfar
    rcases hfar with ⟨h1, h2⟩
    have h_di1 : m124_det2W P * di1 = P.L2 * v1 - P.M * v2 := by
      unfold m124_det2W
      calc (P.L1 * P.L2 - sq P.M) * di1
        _ = (P.L1 * P.L2) * di1 - sq P.M * di1 := sub_mul _ _ di1
        _ = ((P.L1 * P.L2) * di1 + (P.M * P.L2) * di2) -
              (sq P.M * di1 + (P.M * P.L2) * di2) :=
            (h_cancel_add _ _ ((P.M * P.L2) * di2)).symm
        _ = (P.L2 * (P.L1 * di1) + P.L2 * (P.M * di2)) -
              (P.M * (P.M * di1) + P.M * (P.L2 * di2)) := by
            unfold sq
            rw [← mul_assoc P.L2 P.L1 di1, mul_comm P.L2 P.L1,
                ← mul_assoc P.L2 P.M di2, mul_comm P.L2 P.M,
                ← mul_assoc P.M P.M di1, ← mul_assoc P.M P.L2 di2]
        _ = P.L2 * (P.L1 * di1 + P.M * di2) - P.M * (P.M * di1 + P.L2 * di2) := by
            rw [← mul_add, ← mul_add]
        _ = P.L2 * v1 - P.M * v2 := by rw [h1, h2]
    have h_di2 : m124_det2W P * di2 = P.L1 * v2 - P.M * v1 := by
      unfold m124_det2W
      calc (P.L1 * P.L2 - sq P.M) * di2
        _ = (P.L1 * P.L2) * di2 - sq P.M * di2 := sub_mul _ _ di2
        _ = ((P.L1 * P.L2) * di2 + (P.L1 * P.M) * di1) -
              (sq P.M * di2 + (P.L1 * P.M) * di1) :=
            (h_cancel_add _ _ ((P.L1 * P.M) * di1)).symm
        _ = ((P.L1 * P.M) * di1 + (P.L1 * P.L2) * di2) -
              ((P.M * P.L1) * di1 + sq P.M * di2) := by
            rw [add_comm ((P.L1 * P.L2) * di2) ((P.L1 * P.M) * di1),
                add_comm (sq P.M * di2) ((P.L1 * P.M) * di1), mul_comm P.L1 P.M]
        _ = P.L1 * (P.M * di1 + P.L2 * di2) - P.M * (P.L1 * di1 + P.M * di2) := by
            unfold sq
            rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
        _ = P.L1 * v2 - P.M * v1 := by rw [h1, h2]
    exact ⟨(eq_div_iff_mul_eq hdet).mpr h_di1, (eq_div_iff_mul_eq hdet).mpr h_di2⟩
  · intro hsol
    rcases hsol with ⟨hdi1, hdi2⟩
    have hv1 : P.L1 * di1 + P.M * di2 = v1 := by
      apply eq_of_mul_right_cancel hdet
      rw [hdi1, hdi2]
      calc (P.L1 * ((P.L2 * v1 - P.M * v2) / m124_det2W P) +
              P.M * ((P.L1 * v2 - P.M * v1) / m124_det2W P)) * m124_det2W P
        _ = P.L1 * (((P.L2 * v1 - P.M * v2) / m124_det2W P) * m124_det2W P) +
              P.M * (((P.L1 * v2 - P.M * v1) / m124_det2W P) * m124_det2W P) := by
            rw [add_mul, mul_assoc, mul_assoc]
        _ = P.L1 * (P.L2 * v1 - P.M * v2) + P.M * (P.L1 * v2 - P.M * v1) := by
            rw [div_mul_cancel _ hdet, div_mul_cancel _ hdet]
        _ = ((P.L1 * P.L2) * v1 - (P.L1 * P.M) * v2) +
              ((P.L1 * P.M) * v2 - sq P.M * v1) := by
            unfold sq
            rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc,
                mul_comm P.M P.L1, ← mul_assoc]
        _ = (P.L1 * P.L2) * v1 - sq P.M * v1 :=
            sub_add_sub_cancel ((P.L1 * P.L2) * v1) ((P.L1 * P.M) * v2) (sq P.M * v1)
        _ = v1 * m124_det2W P := by
            unfold m124_det2W
            rw [← sub_mul, mul_comm _ v1]
    have hv2 : P.M * di1 + P.L2 * di2 = v2 := by
      apply eq_of_mul_right_cancel hdet
      rw [hdi1, hdi2]
      calc (P.M * ((P.L2 * v1 - P.M * v2) / m124_det2W P) +
              P.L2 * ((P.L1 * v2 - P.M * v1) / m124_det2W P)) * m124_det2W P
        _ = P.M * (((P.L2 * v1 - P.M * v2) / m124_det2W P) * m124_det2W P) +
              P.L2 * (((P.L1 * v2 - P.M * v1) / m124_det2W P) * m124_det2W P) := by
            rw [add_mul, mul_assoc, mul_assoc]
        _ = P.L2 * (P.L1 * v2 - P.M * v1) + P.M * (P.L2 * v1 - P.M * v2) := by
            rw [div_mul_cancel _ hdet, div_mul_cancel _ hdet, add_comm]
        _ = ((P.L1 * P.L2) * v2 - (P.M * P.L2) * v1) +
              ((P.M * P.L2) * v1 - sq P.M * v2) := by
            unfold sq
            rw [mul_sub, mul_sub, ← mul_assoc, mul_comm P.L2 P.L1,
                ← mul_assoc P.L2 P.M v1, mul_comm P.L2 P.M,
                ← mul_assoc P.M P.L2 v1, ← mul_assoc P.M P.M v2]
        _ = (P.L1 * P.L2) * v2 - sq P.M * v2 :=
            sub_add_sub_cancel ((P.L1 * P.L2) * v2) ((P.M * P.L2) * v1) (sq P.M * v2)
        _ = v2 * m124_det2W P := by
            unfold m124_det2W
            rw [← sub_mul, mul_comm _ v2]
    exact ⟨hv1, hv2⟩

/-- Equal-switching-voltage (`v_1 = v_2 = v_sw`, as in Ćuk, SEPIC, and Zeta PWM converters)
    closed-form ripple slew formulas:
    `di_1 = ((L_2 - M) * v_sw) / det(L)` and `di_2 = ((L_1 - M) * v_sw) / det(L)`. -/
theorem m124_equal_voltage_slew_formulas (P : M124CoupledInductor2W F)
    (hdet : m124_det2W P ≠ 0) (v_sw di1 di2 : F) :
    m124_satisfiesFaraday2W P v_sw v_sw di1 di2 ↔
      (di1 = ((P.L2 - P.M) * v_sw) / m124_det2W P ∧
       di2 = ((P.L1 - P.M) * v_sw) / m124_det2W P) := by
  refine Iff.trans (m124_cramer2W_unique_solution P hdet v_sw v_sw di1 di2) ?_
  rw [← sub_mul P.L2 P.M v_sw, ← sub_mul P.L1 P.M v_sw]

/-- **Flagship Theorem 124.3 (`invented_m124_cuk_coupled_inductor_exact_zero_output_ripple_steering_theorem`)**:
    **Slobodan Ćuk's Exact `0.0 A` Zero-Output-Ripple Steering Theorem**:
    For ANY passive coupled inductor `(L_1, L_2, M)` with `0 < L_1 < L_2` and `M = L_1`:
    (1) `det(L) = L_1 * (L_2 - L_1) > 0` and coupling `k^2 = L_1 / L_2 ∈ (0, 1)` is strictly sub-unity,
    (2) The `2 × 2` inductance matrix is strictly positive-definite (`0 < i^T L i` for `(i_1, i_2) ≠ (0, 0)`),
    (3) When both windings experience identical PWM switching AC voltage `v_1 = v_2 = v_sw`,
        solving `L_1 di_1 + M di_2 = v_sw` and `M di_1 + L_2 di_2 = v_sw` yields the UNIQUE solution
        `di_2 = 0` IDENTICALLY for EVERY `v_sw ∈ F` (`100%` of the AC ripple is steered out of
        output winding `2` into primary winding `1`!) with `di_1 = v_sw / L_1`, and
    (4) Necessity: for any non-degenerate coupled inductor (`det(L) ≠ 0`) under nonzero switching
        excitation `v_sw ≠ 0`, `di_2 = 0` holds if and only if `M = L_1`. -/
theorem invented_m124_cuk_coupled_inductor_exact_zero_output_ripple_steering_theorem
    (P : M124CoupledInductor2W F) (hL1 : (0 : F) < P.L1) (hL12 : P.L1 < P.L2)
    (hM : P.M = P.L1) :
    m124_det2W P = P.L1 * (P.L2 - P.L1) ∧
    (0 : F) < m124_det2W P ∧
    m124_couplingSq2W P = P.L1 / P.L2 ∧
    (0 : F) < m124_couplingSq2W P ∧
    m124_couplingSq2W P < 1 ∧
    (∀ i1 i2 : F, (i1 ≠ 0 ∨ i2 ≠ 0) → (0 : F) < m124_quadForm2W P i1 i2) ∧
    (∀ v_sw di1 di2 : F,
      m124_satisfiesFaraday2W P v_sw v_sw di1 di2 ↔ (di1 = v_sw / P.L1 ∧ di2 = 0)) ∧
    (∀ (Q : M124CoupledInductor2W F) (v_sw di1 : F),
      m124_det2W Q ≠ 0 → v_sw ≠ 0 →
      (m124_satisfiesFaraday2W Q v_sw v_sw di1 0 ↔ (Q.M = Q.L1 ∧ di1 = v_sw / Q.L1))) := by
  have hL2_pos : (0 : F) < P.L2 := OrderedField.lt_trans hL1 hL12
  have hdiff_pos : (0 : F) < P.L2 - P.L1 := sub_pos_of_lt hL12
  have hL1_ne : P.L1 ≠ 0 := ne_of_gt hL1
  have hdiff_ne : P.L2 - P.L1 ≠ 0 := ne_of_gt hdiff_pos
  have hdet_eq : m124_det2W P = P.L1 * (P.L2 - P.L1) := by
    unfold m124_det2W sq
    rw [hM, ← mul_sub]
  have hdet_pos : (0 : F) < m124_det2W P := by
    rw [hdet_eq]
    exact OrderedField.mul_pos hL1 hdiff_pos
  have hdet_ne : m124_det2W P ≠ 0 := ne_of_gt hdet_pos
  have hk_eq : m124_couplingSq2W P = P.L1 / P.L2 := by
    unfold m124_couplingSq2W sq
    rw [hM]
    apply eq_of_mul_right_cancel (mul_ne_zero hL1_ne (ne_of_gt hL2_pos))
    rw [div_mul_cancel _ (mul_ne_zero hL1_ne (ne_of_gt hL2_pos))]
    calc P.L1 * P.L1
      _ = P.L1 * ((P.L1 / P.L2) * P.L2) := by rw [div_mul_cancel P.L1 (ne_of_gt hL2_pos)]
      _ = (P.L1 / P.L2) * (P.L1 * P.L2) := by
          rw [← mul_assoc P.L1 (P.L1 / P.L2) P.L2, mul_comm P.L1 (P.L1 / P.L2), mul_assoc]
  have hk_pos : (0 : F) < m124_couplingSq2W P := by
    rw [hk_eq]
    exact div_pos hL1 hL2_pos
  refine ⟨hdet_eq, hdet_pos, hk_eq, hk_pos,
          m124_couplingSq2W_lt_one_of_det_pos P hL1 hL2_pos hdet_pos,
          fun i1 i2 hne => m124_quadForm2W_pos_of_det_pos P hL1 hdet_pos hne, ?_, ?_⟩
  · intro v_sw di1 di2
    have h_di2_zero : ((P.L1 - P.M) * v_sw) / m124_det2W P = 0 := by
      rw [hM, sub_self, zero_mul, m124_zero_div]
    have h_di1_simp : ((P.L2 - P.M) * v_sw) / m124_det2W P = v_sw / P.L1 := by
      rw [hM, hdet_eq]
      apply Eq.symm
      apply (eq_div_iff_mul_eq (mul_ne_zero hL1_ne hdiff_ne)).mpr
      calc (P.L1 * (P.L2 - P.L1)) * (v_sw / P.L1)
        _ = (P.L2 - P.L1) * (P.L1 * (v_sw / P.L1)) := by
            rw [mul_comm P.L1 (P.L2 - P.L1), mul_assoc]
        _ = (P.L2 - P.L1) * v_sw := by rw [mul_div_cancel_left v_sw hL1_ne]
    refine Iff.trans (m124_equal_voltage_slew_formulas P hdet_ne v_sw di1 di2) ?_
    rw [h_di1_simp, h_di2_zero]
  · intro Q v_sw di1 hdetQ hv_ne
    constructor
    · intro hfar
      rcases hfar with ⟨hf1, hf2⟩
      rw [mul_zero, add_zero] at hf1 hf2
      have hdi1_ne : di1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hf1
        exact hv_ne hf1.symm
      have hMQ : Q.M = Q.L1 := eq_of_mul_right_cancel hdi1_ne (hf2.trans hf1.symm)
      have hQL1_ne : Q.L1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hf1
        exact hv_ne hf1.symm
      exact ⟨hMQ, (eq_div_iff_mul_eq hQL1_ne).mpr hf1⟩
    · rintro ⟨hMQ, hdi1_eq⟩
      have hQL1_ne : Q.L1 ≠ 0 := by
        intro h0
        unfold m124_det2W sq at hdetQ
        rw [hMQ, h0, zero_mul, zero_mul, sub_self] at hdetQ
        exact hdetQ rfl
      unfold m124_satisfiesFaraday2W
      rw [mul_zero, mul_zero, add_zero, add_zero, hMQ, hdi1_eq,
          mul_div_cancel_left v_sw hQL1_ne]
      exact ⟨rfl, rfl⟩

/-- **Flagship Theorem 124.4 (`invented_m124_symmetric_dual_zero_input_ripple_steering_condition`)**:
    **Symmetric Dual Zero-Input-Ripple Steering Theorem (`0 < L_2 < L_1`, `M = L_2`)**:
    Conversely, choosing `0 < L_2 < L_1` and `M = L_2`:
    (1) `det(L) = L_2 * (L_1 - L_2) > 0`, `k^2 = L_2 / L_1 ∈ (0, 1)`, and primary short-circuit
        leakage inductance `L_sc1 = L_1 - M^2 / L_2 = L_1 - L_2 > 0`,
    (2) Steers `100%` of the AC switching ripple out of the **input** winding:
        `di_1 = 0` IDENTICALLY for EVERY `v_sw ∈ F` and `di_2 = v_sw / L_2`, eliminating conducted
        switching EMI on EV battery and solar PV input buses without bulky external EMI filters! -/
theorem invented_m124_symmetric_dual_zero_input_ripple_steering_condition
    (P : M124CoupledInductor2W F) (hL2 : (0 : F) < P.L2) (hL21 : P.L2 < P.L1)
    (hM : P.M = P.L2) :
    m124_det2W P = P.L2 * (P.L1 - P.L2) ∧
    (0 : F) < m124_det2W P ∧
    m124_shortCircuitInductance1 P = P.L1 - P.L2 ∧
    (0 : F) < m124_shortCircuitInductance1 P ∧
    m124_couplingSq2W P = P.L2 / P.L1 ∧
    m124_couplingSq2W P < 1 ∧
    (∀ i1 i2 : F, (i1 ≠ 0 ∨ i2 ≠ 0) → (0 : F) < m124_quadForm2W P i1 i2) ∧
    (∀ v_sw di1 di2 : F,
      m124_satisfiesFaraday2W P v_sw v_sw di1 di2 ↔ (di1 = 0 ∧ di2 = v_sw / P.L2)) := by
  have hL1_pos : (0 : F) < P.L1 := OrderedField.lt_trans hL2 hL21
  have hdiff_pos : (0 : F) < P.L1 - P.L2 := sub_pos_of_lt hL21
  have hdiff_ne : P.L1 - P.L2 ≠ 0 := ne_of_gt hdiff_pos
  have hL2_ne : P.L2 ≠ 0 := ne_of_gt hL2
  have hL1_ne : P.L1 ≠ 0 := ne_of_gt hL1_pos
  have hdet_eq : m124_det2W P = P.L2 * (P.L1 - P.L2) := by
    unfold m124_det2W sq
    rw [hM, mul_comm P.L1 P.L2, ← mul_sub]
  have hdet_pos : (0 : F) < m124_det2W P := by
    rw [hdet_eq]
    exact OrderedField.mul_pos hL2 hdiff_pos
  have hdet_ne : m124_det2W P ≠ 0 := ne_of_gt hdet_pos
  have hsc_eq : m124_shortCircuitInductance1 P = P.L1 - P.L2 := by
    unfold m124_shortCircuitInductance1 sq
    rw [hM, mul_div_cancel_right P.L2 hL2_ne]
  have hk_eq : m124_couplingSq2W P = P.L2 / P.L1 := by
    unfold m124_couplingSq2W sq
    rw [hM]
    apply eq_of_mul_right_cancel (mul_ne_zero hL1_ne hL2_ne)
    rw [div_mul_cancel _ (mul_ne_zero hL1_ne hL2_ne)]
    calc P.L2 * P.L2
      _ = ((P.L2 / P.L1) * P.L1) * P.L2 := by rw [div_mul_cancel P.L2 hL1_ne]
      _ = (P.L2 / P.L1) * (P.L1 * P.L2) := mul_assoc _ _ _
  refine ⟨hdet_eq, hdet_pos, hsc_eq, ?_, hk_eq,
          m124_couplingSq2W_lt_one_of_det_pos P hL1_pos hL2 hdet_pos,
          fun i1 i2 hne => m124_quadForm2W_pos_of_det_pos P hL1_pos hdet_pos hne, ?_⟩
  · rw [hsc_eq]
    exact hdiff_pos
  · intro v_sw di1 di2
    have h_di1_zero : ((P.L2 - P.M) * v_sw) / m124_det2W P = 0 := by
      rw [hM, sub_self, zero_mul, m124_zero_div]
    have h_di2_simp : ((P.L1 - P.M) * v_sw) / m124_det2W P = v_sw / P.L2 := by
      rw [hM, hdet_eq]
      apply Eq.symm
      apply (eq_div_iff_mul_eq (mul_ne_zero hL2_ne hdiff_ne)).mpr
      calc (P.L2 * (P.L1 - P.L2)) * (v_sw / P.L2)
        _ = (P.L1 - P.L2) * (P.L2 * (v_sw / P.L2)) := by
            rw [mul_comm P.L2 (P.L1 - P.L2), mul_assoc]
        _ = (P.L1 - P.L2) * v_sw := by rw [mul_div_cancel_left v_sw hL2_ne]
    refine Iff.trans (m124_equal_voltage_slew_formulas P hdet_ne v_sw di1 di2) ?_
    rw [h_di1_zero, h_di2_simp]

/-- **Flagship Theorem 124.5 (`invented_m124_two_winding_simultaneous_both_zero_ripple_impossibility_nogo`)**:
    **Two-Winding Simultaneous Dual-Zero-Ripple Impossibility No-Go Theorem**:
    In ANY 2-winding coupled inductor `(L_1, L_2, M)` driven by non-zero PWM switching voltage
    `v_1 = v_2 = v_sw ≠ 0`, `di_1 = 0` and `di_2 = 0` CANNOT hold simultaneously
    (`L_1 * 0 + M * 0 = v_sw → v_sw = 0 → False`), proving that at least a 3rd internal magnetic
    branch/winding is topologically required to zero BOTH input and output terminal ripples! -/
theorem invented_m124_two_winding_simultaneous_both_zero_ripple_impossibility_nogo
    (P : M124CoupledInductor2W F) {v_sw di1 di2 : F} (hv : v_sw ≠ 0)
    (hfar : m124_satisfiesFaraday2W P v_sw v_sw di1 di2)
    (hdi1 : di1 = 0) (hdi2 : di2 = 0) :
    False := by
  have h1 := hfar.1
  rw [hdi1, hdi2, mul_zero, mul_zero, add_zero] at h1
  exact hv h1.symm

/-! ### Section 124.3: Breakthrough Integrated Three-Winding Dual-Zero-Ripple Core (`di_1 = 0` AND `di_2 = 0`) -/

/-- Three-winding integrated magnetic core inductance matrix parameters:
    `[[L_1, M_12, M_3], [M_12, L_2, M_3], [M_3, M_3, L_3]]`
    representing input winding `1`, output winding `2`, and internal AC ripple-sink loop `3`. -/
structure M124IntegratedCore3W (F : Type u) where
  L1  : F
  L2  : F
  L3  : F
  M12 : F
  M3  : F

/-- Residual `2 × 2` Schur-complement inductance block on `(i_1, i_2)` after factoring out `L_3`:
    `[[L_1 - L_3, M_12 - L_3], [M_12 - L_3, L_2 - L_3]]`. -/
def m124_residualCore2W (C : M124IntegratedCore3W F) : M124CoupledInductor2W F :=
  ⟨C.L1 - C.L3, C.L2 - C.L3, C.M12 - C.L3⟩

/-- Twice the stored magnetic energy `3 × 3` quadratic form `i^T L i` of a 3-winding integrated core. -/
def m124_quadForm3W (C : M124IntegratedCore3W F) (i1 i2 i3 : F) : F :=
  ((C.L1 * sq i1 + C.L2 * sq i2) + C.L3 * sq i3) +
  ((2 * (C.M12 * (i1 * i2)) + 2 * (C.M3 * (i1 * i3))) + 2 * (C.M3 * (i2 * i3)))

/-- Three-winding coupled Faraday constitutive system `L * di = v`. -/
def m124_satisfiesFaraday3W (C : M124IntegratedCore3W F) (v1 v2 v3 di1 di2 di3 : F) : Prop :=
  (C.L1 * di1 + C.M12 * di2) + C.M3 * di3 = v1 ∧
  (C.M12 * di1 + C.L2 * di2) + C.M3 * di3 = v2 ∧
  (C.M3 * di1 + C.M3 * di2) + C.L3 * di3 = v3

/-- Exact Schur-complement quadratic-form decomposition of the `3 × 3` inductance matrix when `M_3 = L_3`:
    `i^T L i = L_3 * (i_1 + i_2 + i_3)^2 + (i_1, i_2)^T L_res (i_1, i_2)`. -/
theorem m124_quadForm3W_schur_decomposition (C : M124IntegratedCore3W F)
    (hM3 : C.M3 = C.L3) (i1 i2 i3 : F) :
    m124_quadForm3W C i1 i2 i3 =
      C.L3 * sq ((i1 + i2) + i3) + m124_quadForm2W (m124_residualCore2W C) i1 i2 := by
  have hcombine : ∀ A X : F, C.L3 * X + (A - C.L3) * X = A * X := fun A X => by
    rw [← add_mul, add_comm C.L3 (A - C.L3), sub_add_cancel]
  have hcombine2 :
      2 * (C.L3 * (i1 * i2)) + 2 * ((C.M12 - C.L3) * (i1 * i2)) = 2 * (C.M12 * (i1 * i2)) := by
    rw [← mul_add, hcombine C.M12 (i1 * i2)]
  have hL3_mul2 : ∀ X : F, C.L3 * (2 * X) = 2 * (C.L3 * X) := fun X => by
    rw [← mul_assoc C.L3 2 X, mul_comm C.L3 2, mul_assoc 2 C.L3 X]
  have hsq3 :
      C.L3 * sq ((i1 + i2) + i3) =
        ((C.L3 * sq i1 + C.L3 * sq i2) + C.L3 * sq i3) +
        ((2 * (C.L3 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3))) := by
    rw [m124_sq_add_expand (i1 + i2) i3, m124_sq_add_expand i1 i2, add_mul i1 i2 i3,
        mul_add 2 (i1 * i3) (i2 * i3),
        mul_add C.L3 _ (sq i3),
        mul_add C.L3 ((sq i1 + 2 * (i1 * i2)) + sq i2) (2 * (i1 * i3) + 2 * (i2 * i3)),
        mul_add C.L3 (sq i1 + 2 * (i1 * i2)) (sq i2),
        mul_add C.L3 (sq i1) (2 * (i1 * i2)),
        mul_add C.L3 (2 * (i1 * i3)) (2 * (i2 * i3)),
        hL3_mul2 (i1 * i2), hL3_mul2 (i1 * i3), hL3_mul2 (i2 * i3)]
    calc (((C.L3 * sq i1 + 2 * (C.L3 * (i1 * i2))) + C.L3 * sq i2) +
            (2 * (C.L3 * (i1 * i3)) + 2 * (C.L3 * (i2 * i3)))) + C.L3 * sq i3
      _ = (((C.L3 * sq i1 + C.L3 * sq i2) + 2 * (C.L3 * (i1 * i2))) +
            (2 * (C.L3 * (i1 * i3)) + 2 * (C.L3 * (i2 * i3)))) + C.L3 * sq i3 := by
          rw [add_assoc (C.L3 * sq i1) (2 * (C.L3 * (i1 * i2))) (C.L3 * sq i2),
              add_comm (2 * (C.L3 * (i1 * i2))) (C.L3 * sq i2),
              ← add_assoc (C.L3 * sq i1) (C.L3 * sq i2) (2 * (C.L3 * (i1 * i2)))]
      _ = ((C.L3 * sq i1 + C.L3 * sq i2) +
            ((2 * (C.L3 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3)))) +
            C.L3 * sq i3 := by
          rw [add_assoc (C.L3 * sq i1 + C.L3 * sq i2) _ _,
              ← add_assoc (2 * (C.L3 * (i1 * i2))) (2 * (C.L3 * (i1 * i3))) (2 * (C.L3 * (i2 * i3)))]
      _ = ((C.L3 * sq i1 + C.L3 * sq i2) + C.L3 * sq i3) +
            ((2 * (C.L3 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3))) := by
          rw [add_assoc (C.L3 * sq i1 + C.L3 * sq i2) _ (C.L3 * sq i3),
              add_comm ((2 * (C.L3 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3)))
                (C.L3 * sq i3),
              ← add_assoc (C.L3 * sq i1 + C.L3 * sq i2) (C.L3 * sq i3) _]
  have hres_reord :
      m124_quadForm2W (m124_residualCore2W C) i1 i2 =
        ((C.L1 - C.L3) * sq i1 + (C.L2 - C.L3) * sq i2) + 2 * ((C.M12 - C.L3) * (i1 * i2)) := by
    unfold m124_quadForm2W m124_residualCore2W
    dsimp
    rw [add_assoc ((C.L1 - C.L3) * sq i1) _ ((C.L2 - C.L3) * sq i2),
        add_comm (2 * ((C.M12 - C.L3) * (i1 * i2))) ((C.L2 - C.L3) * sq i2),
        ← add_assoc]
  have h_diag :
      ((C.L3 * sq i1 + C.L3 * sq i2) + C.L3 * sq i3) +
        ((C.L1 - C.L3) * sq i1 + (C.L2 - C.L3) * sq i2) =
        (C.L1 * sq i1 + C.L2 * sq i2) + C.L3 * sq i3 := by
    calc ((C.L3 * sq i1 + C.L3 * sq i2) + C.L3 * sq i3) +
          ((C.L1 - C.L3) * sq i1 + (C.L2 - C.L3) * sq i2)
      _ = (C.L3 * sq i1 + C.L3 * sq i2) +
            (C.L3 * sq i3 + ((C.L1 - C.L3) * sq i1 + (C.L2 - C.L3) * sq i2)) := add_assoc _ _ _
      _ = ((C.L3 * sq i1 + C.L3 * sq i2) +
            ((C.L1 - C.L3) * sq i1 + (C.L2 - C.L3) * sq i2)) + C.L3 * sq i3 := by
          rw [add_comm (C.L3 * sq i3) _, ← add_assoc]
      _ = ((C.L3 * sq i1 + (C.L1 - C.L3) * sq i1) +
            (C.L3 * sq i2 + (C.L2 - C.L3) * sq i2)) + C.L3 * sq i3 := by
          rw [add_add_add_comm]
      _ = (C.L1 * sq i1 + C.L2 * sq i2) + C.L3 * sq i3 := by
          rw [hcombine C.L1 (sq i1), hcombine C.L2 (sq i2)]
  have h_cross :
      ((2 * (C.L3 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3))) +
        2 * ((C.M12 - C.L3) * (i1 * i2)) =
        (2 * (C.M12 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3)) := by
    calc ((2 * (C.L3 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3))) +
          2 * ((C.M12 - C.L3) * (i1 * i2))
      _ = (2 * (C.L3 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) +
            (2 * ((C.M12 - C.L3) * (i1 * i2)) + 2 * (C.L3 * (i2 * i3))) := by
          rw [add_assoc, add_comm (2 * (C.L3 * (i2 * i3))) _]
      _ = ((2 * (C.L3 * (i1 * i2)) + 2 * ((C.M12 - C.L3) * (i1 * i2))) +
            2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3)) := by
          rw [← add_assoc, add_assoc (2 * (C.L3 * (i1 * i2))) _ _,
              add_comm (2 * (C.L3 * (i1 * i3))) _,
              ← add_assoc (2 * (C.L3 * (i1 * i2))) _ _]
      _ = (2 * (C.M12 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3)) := by
          rw [hcombine2]
  apply Eq.symm
  calc C.L3 * sq ((i1 + i2) + i3) + m124_quadForm2W (m124_residualCore2W C) i1 i2
    _ = (((C.L3 * sq i1 + C.L3 * sq i2) + C.L3 * sq i3) +
          ((2 * (C.L3 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3)))) +
        (((C.L1 - C.L3) * sq i1 + (C.L2 - C.L3) * sq i2) + 2 * ((C.M12 - C.L3) * (i1 * i2))) := by
        rw [hsq3, hres_reord]
    _ = (((C.L3 * sq i1 + C.L3 * sq i2) + C.L3 * sq i3) +
          ((C.L1 - C.L3) * sq i1 + (C.L2 - C.L3) * sq i2)) +
        (((2 * (C.L3 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3))) +
          2 * ((C.M12 - C.L3) * (i1 * i2))) := add_add_add_comm _ _ _ _
    _ = ((C.L1 * sq i1 + C.L2 * sq i2) + C.L3 * sq i3) +
        ((2 * (C.M12 * (i1 * i2)) + 2 * (C.L3 * (i1 * i3))) + 2 * (C.L3 * (i2 * i3))) := by
        rw [h_diag, h_cross]
    _ = m124_quadForm3W C i1 i2 i3 := by
        unfold m124_quadForm3W
        rw [hM3]

/-- Explicit `3 × 3` strict positive-definiteness (`0 < i^T L i` for every `(i_1, i_2, i_3) ≠ (0, 0, 0)`)
    of the 3-winding integrated magnetic core whenever `M_3 = L_3 > 0`, `L_3 < L_1`, and
    `(L_1 - L_3) * (L_2 - L_3) - (M_12 - L_3)^2 > 0`. -/
theorem m124_quadForm3W_pos_definite (C : M124IntegratedCore3W F)
    (hM3 : C.M3 = C.L3) (hL3 : (0 : F) < C.L3) (hL1 : C.L3 < C.L1)
    (hdet_res : (0 : F) < m124_det2W (m124_residualCore2W C))
    {i1 i2 i3 : F} (hne : i1 ≠ 0 ∨ i2 ≠ 0 ∨ i3 ≠ 0) :
    (0 : F) < m124_quadForm3W C i1 i2 i3 := by
  rw [m124_quadForm3W_schur_decomposition C hM3 i1 i2 i3]
  have hL1_res : (0 : F) < (m124_residualCore2W C).L1 := sub_pos_of_lt hL1
  have h_first_nn : (0 : F) ≤ C.L3 * sq ((i1 + i2) + i3) :=
    mul_nonneg (le_of_lt hL3) (sq_nonneg _)
  cases OrderedField.lt_trichotomy i1 0 with
  | inl hi1_lt =>
    have hi1_ne : i1 ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hi1_lt)
    exact add_pos_of_nonneg_of_pos h_first_nn
      (m124_quadForm2W_pos_of_det_pos _ hL1_res hdet_res (Or.inl hi1_ne))
  | inr hrest1 =>
    cases hrest1 with
    | inr hi1_gt =>
      exact add_pos_of_nonneg_of_pos h_first_nn
        (m124_quadForm2W_pos_of_det_pos _ hL1_res hdet_res (Or.inl (ne_of_gt hi1_gt)))
    | inl hi1_eq =>
      cases OrderedField.lt_trichotomy i2 0 with
      | inl hi2_lt =>
        have hi2_ne : i2 ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hi2_lt)
        exact add_pos_of_nonneg_of_pos h_first_nn
          (m124_quadForm2W_pos_of_det_pos _ hL1_res hdet_res (Or.inr hi2_ne))
      | inr hrest2 =>
        cases hrest2 with
        | inr hi2_gt =>
          exact add_pos_of_nonneg_of_pos h_first_nn
            (m124_quadForm2W_pos_of_det_pos _ hL1_res hdet_res (Or.inr (ne_of_gt hi2_gt)))
        | inl hi2_eq =>
          have hi3_ne : i3 ≠ 0 := by
            cases hne with
            | inl h1 => exact False.elim (h1 hi1_eq)
            | inr h23 =>
              cases h23 with
              | inl h2 => exact False.elim (h2 hi2_eq)
              | inr h3 => exact h3
          have h_res_zero : m124_quadForm2W (m124_residualCore2W C) i1 i2 = 0 := by
            unfold m124_quadForm2W sq
            rw [hi1_eq, hi2_eq, mul_zero, mul_zero, mul_zero, mul_zero, mul_zero,
                add_zero, add_zero]
          rw [h_res_zero, add_zero, hi1_eq, hi2_eq, add_zero, zero_add]
          exact OrderedField.mul_pos hL3 (sq_pos_of_ne_zero hi3_ne)

/-- **Flagship Theorem 124.6 (`invented_m124_three_winding_integrated_cuk_simultaneous_zero_input_and_zero_output_ripple`)**:
    **Breakthrough 3-Winding Integrated-Magnetics Dual-Zero-Ripple Theorem**:
    On a 3-branch integrated magnetic core with `3 × 3` inductance matrix
    `[[L_1, M_12, M_3], [M_12, L_2, M_3], [M_3, M_3, L_3]]` satisfying `M_3 = L_3`,
    `0 < L_3 < L_1`, `0 < L_3 < L_2`, and `sq (M_12 - L_3) < (L_1 - L_3) * (L_2 - L_3)`:
    (1) The `3 × 3` inductance matrix is strictly positive-definite (`0 < i^T L i` for every
        nonzero current vector `(i_1, i_2, i_3) ≠ (0, 0, 0)`), and
    (2) Under equal PWM AC switching voltage `(v_sw, v_sw, v_sw)`, the UNIQUE solution of `L * di = v`
        for EVERY `v_sw ∈ F` is `(di_1, di_2, di_3) = (0, 0, v_sw / L_3)`:
        **BOTH external input ripple `di_1 = 0` AND external output ripple `di_2 = 0` vanish
        identically at every instant**, steering `100%` of the switching ripple into internal
        auxiliary winding `3`! -/
theorem invented_m124_three_winding_integrated_cuk_simultaneous_zero_input_and_zero_output_ripple
    (C : M124IntegratedCore3W F) (hM3 : C.M3 = C.L3)
    (hL3 : (0 : F) < C.L3) (hL1 : C.L3 < C.L1) (hL2 : C.L3 < C.L2)
    (hblock : sq (C.M12 - C.L3) < (C.L1 - C.L3) * (C.L2 - C.L3)) :
    (0 : F) < C.L2 - C.L3 ∧
    (0 : F) < m124_det2W (m124_residualCore2W C) ∧
    (∀ i1 i2 i3 : F, (i1 ≠ 0 ∨ i2 ≠ 0 ∨ i3 ≠ 0) → (0 : F) < m124_quadForm3W C i1 i2 i3) ∧
    (∀ v_sw di1 di2 di3 : F,
      m124_satisfiesFaraday3W C v_sw v_sw v_sw di1 di2 di3 ↔
        (di1 = 0 ∧ di2 = 0 ∧ di3 = v_sw / C.L3)) := by
  have hL2_sub : (0 : F) < C.L2 - C.L3 := sub_pos_of_lt hL2
  have hdet_res : (0 : F) < m124_det2W (m124_residualCore2W C) := sub_pos_of_lt hblock
  have hdet_res_ne : m124_det2W (m124_residualCore2W C) ≠ 0 := ne_of_gt hdet_res
  have hL3_ne : C.L3 ≠ 0 := ne_of_gt hL3
  refine ⟨hL2_sub, hdet_res,
          fun i1 i2 i3 hne => m124_quadForm3W_pos_definite C hM3 hL3 hL1 hdet_res hne, ?_⟩
  intro v_sw di1 di2 di3
  constructor
  · intro hfar
    rcases hfar with ⟨hf1, hf2, hf3⟩
    rw [hM3] at hf1 hf2 hf3
    have h_cancel_tail : ∀ a b c : F, (a + c) - (b + c) = a - b := fun a b c => by
      calc (a + c) - (b + c)
        _ = (a - b) + (c - c) := (sub_add_sub_comm a b c c).symm
        _ = a - b := by rw [sub_self, add_zero]
    have hr1 : (C.L1 - C.L3) * di1 + (C.M12 - C.L3) * di2 = 0 := by
      have hdiff : ((C.L1 * di1 + C.M12 * di2) + C.L3 * di3) -
                     ((C.L3 * di1 + C.L3 * di2) + C.L3 * di3) = v_sw - v_sw := by
        rw [hf1, hf3]
      rw [h_cancel_tail, sub_self, ← sub_add_sub_comm, ← sub_mul, ← sub_mul] at hdiff
      exact hdiff
    have hr2 : (C.M12 - C.L3) * di1 + (C.L2 - C.L3) * di2 = 0 := by
      have hdiff : ((C.M12 * di1 + C.L2 * di2) + C.L3 * di3) -
                     ((C.L3 * di1 + C.L3 * di2) + C.L3 * di3) = v_sw - v_sw := by
        rw [hf2, hf3]
      rw [h_cancel_tail, sub_self, ← sub_add_sub_comm, ← sub_mul, ← sub_mul] at hdiff
      exact hdiff
    have hres_far : m124_satisfiesFaraday2W (m124_residualCore2W C) 0 0 di1 di2 := ⟨hr1, hr2⟩
    have hcramer := (m124_equal_voltage_slew_formulas (m124_residualCore2W C) hdet_res_ne 0 di1 di2).mp hres_far
    rcases hcramer with ⟨hdi1, hdi2⟩
    rw [mul_zero, m124_zero_div] at hdi1 hdi2
    rw [hdi1, hdi2, mul_zero, add_zero, zero_add] at hf3
    exact ⟨hdi1, hdi2, (eq_div_iff_mul_eq hL3_ne).mpr hf3⟩
  · rintro ⟨hdi1, hdi2, hdi3⟩
    unfold m124_satisfiesFaraday3W
    refine ⟨?_, ?_, ?_⟩
    · rw [hM3, hdi1, hdi2, hdi3, mul_zero, mul_zero, add_zero, zero_add,
          mul_div_cancel_left v_sw hL3_ne]
    · rw [hM3, hdi1, hdi2, hdi3, mul_zero, mul_zero, add_zero, zero_add,
          mul_div_cancel_left v_sw hL3_ne]
    · rw [hM3, hdi1, hdi2, hdi3, mul_zero, add_zero, zero_add,
          mul_div_cancel_left v_sw hL3_ne]

/-! ### Section 124.4: Cantilever Air-Gap Turns-Ratio Matching (`k * n = 1`), Manufacturing Mismatch Sensitivity, & ESR Thermal Elimination -/

/-- Cantilever coupled-inductor physical design parameters: base winding inductance `L_base > 0`,
    effective turns ratio `n > 1`, and physical magnetic coupling factor `k_cpl`. -/
structure M124CantileverParams (F : Type u) where
  L_base : F
  n      : F
  k_cpl  : F

/-- Input-ripple-null cantilever model (`L_1 = n^2 * L_2`, `L_2 = L_base`, `M = (k_cpl * n) * L_2`). -/
def m124_cantileverTo2WInputNull (K : M124CantileverParams F) : M124CoupledInductor2W F :=
  ⟨sq K.n * K.L_base, K.L_base, (K.k_cpl * K.n) * K.L_base⟩

/-- Output-ripple-null cantilever model (`L_1 = L_base`, `L_2 = n^2 * L_1`, `M = (k_cpl * n) * L_1`). -/
def m124_cantileverTo2WOutputNull (K : M124CantileverParams F) : M124CoupledInductor2W F :=
  ⟨K.L_base, sq K.n * K.L_base, (K.k_cpl * K.n) * K.L_base⟩

/-- **Flagship Theorem 124.7 (`invented_m124_cantilever_transformer_leakage_turns_ratio_exact_matching_law`)**:
    **Cantilever Transformer Leakage & Turns-Ratio Exact Matching Law (`k_cpl * n = 1`)**:
    For `0 < L_base` and turns ratio `1 < n`:
    (1) Under `L_1 = sq n * L_2` and `M = (k_cpl * n) * L_2` (`L_2 = L_base`), the exact Ćuk
        matching condition `M = L_2` holds IF AND ONLY IF `k_cpl * n = 1` (equivalently
        `k_cpl = 1 / n`), and symmetrically under `L_2 = sq n * L_1` (`L_1 = L_base`), `M = L_1`
        holds IF AND ONLY IF `k_cpl * n = 1`,
    (2) At `k_cpl = 1 / n` with `1 < n`, `0 < k_cpl` and `k_cpl < 1` strictly (achieved industrially
        by setting the core air-gap reluctance ratio without external trimmers!), and
    (3) The squared coupling coefficient equals `sq k_cpl` identically. -/
theorem invented_m124_cantilever_transformer_leakage_turns_ratio_exact_matching_law
    (K : M124CantileverParams F) (hL : (0 : F) < K.L_base) (hn : (1 : F) < K.n) :
    let P_in := m124_cantileverTo2WInputNull K
    let P_out := m124_cantileverTo2WOutputNull K
    (P_in.M = P_in.L2 ↔ K.k_cpl * K.n = 1) ∧
    (P_out.M = P_out.L1 ↔ K.k_cpl * K.n = 1) ∧
    (K.k_cpl * K.n = 1 ↔ K.k_cpl = (1 : F) / K.n) ∧
    ((0 : F) < (1 : F) / K.n ∧ (1 : F) / K.n < 1) ∧
    m124_couplingSq2W P_in = sq K.k_cpl := by
  have hL_ne : K.L_base ≠ 0 := ne_of_gt hL
  have hn_pos : (0 : F) < K.n := OrderedField.lt_trans OrderedField.zero_lt_one hn
  have hn_ne : K.n ≠ 0 := ne_of_gt hn_pos
  have h_match : (K.k_cpl * K.n) * K.L_base = K.L_base ↔ K.k_cpl * K.n = 1 := by
    constructor
    · intro h
      apply eq_of_mul_right_cancel hL_ne
      rw [h, one_mul]
    · intro h
      rw [h, one_mul]
  have h_inv_iff : K.k_cpl * K.n = 1 ↔ K.k_cpl = (1 : F) / K.n := by
    constructor
    · intro h
      apply (eq_div_iff_mul_eq hn_ne).mpr
      rw [mul_comm, h]
    · intro h
      rw [h, div_mul_cancel 1 hn_ne]
  have h_cpl_sq : m124_couplingSq2W (m124_cantileverTo2WInputNull K) = sq K.k_cpl := by
    unfold m124_couplingSq2W m124_cantileverTo2WInputNull
    dsimp
    have hsqn_ne : sq K.n ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hn_ne)
    have hdenom_ne : (sq K.n * K.L_base) * K.L_base ≠ 0 :=
      mul_ne_zero (mul_ne_zero hsqn_ne hL_ne) hL_ne
    apply Eq.symm
    apply (eq_div_iff_mul_eq hdenom_ne).mpr
    unfold sq
    calc (((K.n * K.n) * K.L_base) * K.L_base) * (K.k_cpl * K.k_cpl)
      _ = (K.k_cpl * K.k_cpl) * ((K.n * K.n) * (K.L_base * K.L_base)) := by
          rw [mul_comm _ (K.k_cpl * K.k_cpl), mul_assoc (K.n * K.n) K.L_base K.L_base]
      _ = ((K.k_cpl * K.k_cpl) * (K.n * K.n)) * (K.L_base * K.L_base) := (mul_assoc _ _ _).symm
      _ = ((K.k_cpl * K.n) * (K.k_cpl * K.n)) * (K.L_base * K.L_base) := by
          rw [mul_mul_mul_comm K.k_cpl K.k_cpl K.n K.n]
      _ = ((K.k_cpl * K.n) * K.L_base) * ((K.k_cpl * K.n) * K.L_base) :=
          mul_mul_mul_comm (K.k_cpl * K.n) (K.k_cpl * K.n) K.L_base K.L_base
  exact ⟨h_match, h_match, h_inv_iff,
         ⟨div_pos OrderedField.zero_lt_one hn_pos,
          m124_div_lt_one_of_pos_of_lt OrderedField.zero_lt_one hn⟩,
         h_cpl_sq⟩

/-- Absolute value is an even function: `absF (-a) = absF a` (proved purely via `lt_trichotomy`,
    zero `Classical.choice`). -/
theorem m124_absF_neg [DecidableRel (fun a b : F => a < b)] (a : F) :
    absF (-a) = absF a := by
  cases OrderedField.lt_trichotomy a 0 with
  | inl hlt =>
    rw [absF_of_nonneg (le_of_lt (neg_pos_of_neg hlt)), absF_of_nonpos (le_of_lt hlt)]
  | inr hrest =>
    cases hrest with
    | inl heq => rw [heq, neg_zero]
    | inr hgt =>
      have h_na_le : -a ≤ 0 := by
        apply nonpos_of_neg_nonneg
        rw [neg_neg]
        exact le_of_lt hgt
      rw [absF_of_nonpos h_na_le, neg_neg, absF_of_nonneg (le_of_lt hgt)]

/-- Multiplicativity of `absF`: `absF (a * b) = absF a * absF b` (proved purely via `lt_trichotomy`,
    zero `Classical.choice`). -/
theorem m124_absF_mul [DecidableRel (fun a b : F => a < b)] (a b : F) :
    absF (a * b) = absF a * absF b := by
  have habs0 : absF (0 : F) = 0 := absF_of_nonneg (le_refl 0)
  cases OrderedField.lt_trichotomy a 0 with
  | inl ha_lt =>
    have hna_pos : (0 : F) < -a := neg_pos_of_neg ha_lt
    rw [absF_of_nonpos (le_of_lt ha_lt)]
    cases OrderedField.lt_trichotomy b 0 with
    | inl hb_lt =>
      have hnb_pos : (0 : F) < -b := neg_pos_of_neg hb_lt
      have hab_pos : (0 : F) < a * b := by
        rw [← neg_mul_neg a b]
        exact OrderedField.mul_pos hna_pos hnb_pos
      rw [absF_of_nonpos (le_of_lt hb_lt), absF_of_nonneg (le_of_lt hab_pos), neg_mul_neg]
    | inr hrest_b =>
      cases hrest_b with
      | inl hb0 => rw [hb0, mul_zero, habs0, mul_zero]
      | inr hb_gt =>
        have hnab_pos : (0 : F) < -(a * b) := by
          rw [← neg_mul a b]
          exact OrderedField.mul_pos hna_pos hb_gt
        rw [absF_of_nonneg (le_of_lt hb_gt),
            absF_of_nonpos (nonpos_of_neg_nonneg (le_of_lt hnab_pos)), neg_mul]
  | inr hrest_a =>
    cases hrest_a with
    | inl ha0 => rw [ha0, zero_mul, habs0, zero_mul]
    | inr ha_gt =>
      rw [absF_of_nonneg (le_of_lt ha_gt)]
      cases OrderedField.lt_trichotomy b 0 with
      | inl hb_lt =>
        have hnb_pos : (0 : F) < -b := neg_pos_of_neg hb_lt
        have hnab_pos : (0 : F) < -(a * b) := by
          rw [← mul_neg a b]
          exact OrderedField.mul_pos ha_gt hnb_pos
        rw [absF_of_nonpos (le_of_lt hb_lt),
            absF_of_nonpos (nonpos_of_neg_nonneg (le_of_lt hnab_pos)), mul_neg]
      | inr hrest_b =>
        cases hrest_b with
        | inl hb0 => rw [hb0, mul_zero, habs0, mul_zero]
        | inr hb_gt =>
          rw [absF_of_nonneg (le_of_lt hb_gt),
              absF_of_nonneg (le_of_lt (OrderedField.mul_pos ha_gt hb_gt))]

/-- **Flagship Theorem 124.8 (`invented_m124_zero_ripple_mismatch_sensitivity_linear_residual_bound`)**:
    **Manufacturing Mismatch Linear Residual Sensitivity & Phase-Inversion Law**:
    When air-gap / manufacturing tolerance perturbs mutual inductance around the zero-ripple null
    (`M = L_1 + δM` for output ripple `di_2`, or `M = L_2 + δM` for input ripple `di_1`) with
    `0 < det(L)`:
    (1) Exact residual ripple formula: `di_2 = -(δM / det(L)) * v_sw` (and symmetrically
        `di_1 = -(δM / det(L)) * v_sw` when `M = L_2 + δM`),
    (2) Exact linear magnitude proportionality: `absF di_2 = (absF δM / det(L)) * absF v_sw`, and
    (3) Waveform phase reversal across `δM = 0` under `0 < v_sw`:
        under-coupled (`δM < 0`) gives in-phase positive ripple `0 < di_2`, exact matching
        (`δM = 0`) gives `di_2 = 0`, and over-coupled (`0 < δM`) inverts ripple phase (`di_2 < 0`)! -/
theorem invented_m124_zero_ripple_mismatch_sensitivity_linear_residual_bound
    [DecidableRel (fun a b : F => a < b)]
    (P : M124CoupledInductor2W F) (hdet_pos : (0 : F) < m124_det2W P)
    (δM v_sw di1 di2 : F) (hpert : P.M = P.L1 + δM)
    (hfar : m124_satisfiesFaraday2W P v_sw v_sw di1 di2) :
    di2 = -((δM / m124_det2W P) * v_sw) ∧
    absF di2 = (absF δM / m124_det2W P) * absF v_sw ∧
    ((0 : F) < v_sw →
      ((δM < 0 → (0 : F) < di2) ∧
       (δM = 0 → di2 = 0) ∧
       ((0 : F) < δM → di2 < 0))) := by
  have hdet_ne : m124_det2W P ≠ 0 := ne_of_gt hdet_pos
  have hsol := (m124_equal_voltage_slew_formulas P hdet_ne v_sw di1 di2).mp hfar
  have h_sub_pert : P.L1 - (P.L1 + δM) = -δM := by
    rw [sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have hdi2_eq : di2 = -((δM / m124_det2W P) * v_sw) := by
    rw [hsol.2, hpert, h_sub_pert]
    calc ((-δM) * v_sw) / m124_det2W P
      _ = (-(δM * v_sw)) / m124_det2W P := by rw [neg_mul]
      _ = -((δM * v_sw) / m124_det2W P) := m124_neg_div (δM * v_sw) (m124_det2W P)
      _ = -((δM / m124_det2W P) * v_sw) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc δM (inv (m124_det2W P)) v_sw,
              mul_comm (inv (m124_det2W P)) v_sw, ← mul_assoc]
  have habs_eq : absF di2 = (absF δM / m124_det2W P) * absF v_sw := by
    rw [hdi2_eq, m124_absF_neg, m124_absF_mul, div_eq_mul_inv, m124_absF_mul,
        absF_of_nonneg (le_of_lt (inv_pos hdet_pos)), ← div_eq_mul_inv]
  refine ⟨hdi2_eq, habs_eq, ?_⟩
  intro hv_pos
  refine ⟨?_, ?_, ?_⟩
  · intro hδ_lt
    rw [hdi2_eq]
    have hpos_negδ : (0 : F) < -δM := neg_pos_of_neg hδ_lt
    have hpos_prod : (0 : F) < ((-δM) / m124_det2W P) * v_sw :=
      OrderedField.mul_pos (div_pos hpos_negδ hdet_pos) hv_pos
    rw [m124_neg_div, neg_mul] at hpos_prod
    exact hpos_prod
  · intro hδ0
    rw [hdi2_eq, hδ0, m124_zero_div, zero_mul, neg_zero]
  · intro hδ_gt
    rw [hdi2_eq]
    have hpos : (0 : F) < (δM / m124_det2W P) * v_sw :=
      OrderedField.mul_pos (div_pos hδ_gt hdet_pos) hv_pos
    have hlt := OrderedField.add_lt_add_left hpos (-((δM / m124_det2W P) * v_sw))
    rw [add_zero, neg_add_cancel] at hlt
    exact hlt

/-- Instantaneous capacitor Equivalent Series Resistance (ESR) Joule dissipation `p_esr = R_esr * i_C^2`. -/
def m124_esrJoulePower (R_esr i_C : F) : F :=
  R_esr * sq i_C

/-- **Flagship Theorem 124.9 (`invented_m124_zero_ripple_eliminates_capacitor_esr_joule_heating`)**:
    **Zero-Ripple Elimination of Output-Capacitor ESR Joule Heating & Thermal Rise**:
    In a continuous-conduction Ćuk output stage where KCL at the output node gives
    `i_2 = I_load + i_C` (so output capacitor current equals AC winding ripple `i_C = i_2 - I_load`):
    (1) Under any non-zero AC winding ripple `i_L2_ac ≠ 0` and `0 < R_esr`, capacitor ESR dissipates
        strictly positive Joule power `0 < m124_esrJoulePower R_esr i_L2_ac`,
    (2) Under Ćuk zero-output-ripple steering (`0 < L_1 < L_2`, `M = L_1`), `di_2 = 0` keeps
        `i_2_next = I_load` (`i_C = 0`), reducing capacitor ESR Joule loss `R_esr * sq i_C` to
        **identically `0`** (zero adiabatic calorimetric heating `T_1 = T_0` for `0 < C_th`), while
        delivering full DC load power `V_out * I_load` to the load! -/
theorem invented_m124_zero_ripple_eliminates_capacitor_esr_joule_heating
    (P : M124CoupledInductor2W F) (hL1 : (0 : F) < P.L1) (hL12 : P.L1 < P.L2) (hM : P.M = P.L1)
    {R_esr C_th : F} (hR : (0 : F) < R_esr) (hCth : (0 : F) < C_th) :
    (∀ i_L2_ac : F, i_L2_ac ≠ 0 → (0 : F) < m124_esrJoulePower R_esr i_L2_ac) ∧
    (∀ (v_sw di1 di2 I_load V_out dt T0 T1 : F),
      m124_satisfiesFaraday2W P v_sw v_sw di1 di2 →
      C_th * (T1 - T0) = dt * m124_esrJoulePower R_esr ((I_load + di2) - I_load) →
      (I_load + di2) - I_load = 0 ∧
      m124_esrJoulePower R_esr ((I_load + di2) - I_load) = 0 ∧
      T1 = T0 ∧
      V_out * (I_load + di2) = V_out * I_load) := by
  have hcuk := invented_m124_cuk_coupled_inductor_exact_zero_output_ripple_steering_theorem
    P hL1 hL12 hM
  refine ⟨?_, ?_⟩
  · intro i_ac hne
    unfold m124_esrJoulePower
    exact OrderedField.mul_pos hR (sq_pos_of_ne_zero hne)
  · intro v_sw di1 di2 I_load V_out dt T0 T1 hfar htherm
    have hdi2 : di2 = 0 := ((hcuk.2.2.2.2.2.2.1 v_sw di1 di2).mp hfar).2
    have hiC : (I_load + di2) - I_load = 0 := by
      rw [hdi2, add_zero, sub_self]
    have hesr : m124_esrJoulePower R_esr ((I_load + di2) - I_load) = 0 := by
      unfold m124_esrJoulePower sq
      rw [hiC, mul_zero, mul_zero]
    have hT : T1 = T0 := by
      rw [hesr, mul_zero] at htherm
      have hdiff0 : T1 - T0 = 0 := by
        apply eq_of_mul_right_cancel (ne_of_gt hCth)
        rw [mul_comm, htherm, zero_mul]
      exact sub_eq_zero_iff.mp hdiff0
    have hpwr : V_out * (I_load + di2) = V_out * I_load := by
      rw [hdi2, add_zero]
    exact ⟨hiC, hesr, hT, hpwr⟩

/-! ### Section 124.5: Exact Midpoint Magnetic Poynting Power Balance & Tapped-Autotransformer Buck Ripple-Null Cell -/

/-- Stored magnetic energy of a 2-winding coupled inductor:
    `U_mag(i_1, i_2) = (L_1 i_1^2) / 2 + M i_1 i_2 + (L_2 i_2^2) / 2`. -/
def m124_magEnergy2W (P : M124CoupledInductor2W F) (i1 i2 : F) : F :=
  ((P.L1 * sq i1) / 2 + P.M * (i1 * i2)) + (P.L2 * sq i2) / 2

/-- Equivalence between `m124_magEnergy2W` and `(1/2) * (i^T L i)`. -/
theorem m124_magEnergy2W_eq_half_quadForm2W (P : M124CoupledInductor2W F) (i1 i2 : F) :
    m124_magEnergy2W P i1 i2 = m124_quadForm2W P i1 i2 / 2 := by
  unfold m124_magEnergy2W m124_quadForm2W
  apply eq_of_mul_right_cancel two_ne_zero
  rw [div_mul_cancel _ two_ne_zero, add_mul, add_mul,
      div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
      mul_comm (P.M * (i1 * i2)) 2]

/-- **Flagship Theorem 124.10 (`invented_m124_coupled_inductor_stored_energy_exact_poynting_power_balance`)**:
    **Discrete-Midpoint Coupled-Inductor Magnetic Energy Conservation & Transformer-Action Paradox Resolution**:
    (1) Over ANY state transition `(i_{1,0}, i_{2,0}) → (i_{1,1}, i_{2,1})` governed by discrete
        Faraday flux increments `v1_dt = L_1 * (i_{1,1} - i_{1,0}) + M * (i_{2,1} - i_{2,0})` and
        `v2_dt = M * (i_{1,1} - i_{1,0}) + L_2 * (i_{2,1} - i_{2,0})`, the exact stored magnetic
        energy increment equals instantaneous midpoint port electrical work with ZERO truncation drift:
        `U_mag(i_{1,1}, i_{2,1}) - U_mag(i_{1,0}, i_{2,0}) = v1_dt * i_{1,mid} + v2_dt * i_{2,mid}`,
    (2) Under Ćuk zero-output-ripple operation (`M = L_1`, `i_{2,1} = i_{2,0} = I_load`, `di_2 = 0`,
        `v1_dt = v2_dt = v_sw_dt`), secondary self-inductance storage `(L_2 i_2^2)/2` is completely
        stationary (`ΔU_{L2} = 0`), yet port `2` exchanges exact non-zero electrical work
        `v2_dt * i_{2,mid} = v_sw_dt * I_load` purely through mutual-inductance transformer action
        `M * di_1 = L_1 * di_1 = v_sw_dt`! -/
theorem invented_m124_coupled_inductor_stored_energy_exact_poynting_power_balance
    (P : M124CoupledInductor2W F) (i1_0 i1_1 i2_0 i2_1 v1_dt v2_dt : F)
    (hfar : m124_satisfiesFaraday2W P v1_dt v2_dt (i1_1 - i1_0) (i2_1 - i2_0)) :
    let i1_mid := (i1_1 + i1_0) / 2
    let i2_mid := (i2_1 + i2_0) / 2
    m124_magEnergy2W P i1_1 i2_1 - m124_magEnergy2W P i1_0 i2_0 =
      v1_dt * i1_mid + v2_dt * i2_mid ∧
    (∀ I_load v_sw_dt : F,
      P.M = P.L1 → v1_dt = v_sw_dt → v2_dt = v_sw_dt →
      i2_0 = I_load → i2_1 = I_load →
      (P.L2 * sq i2_1) / 2 - (P.L2 * sq i2_0) / 2 = 0 ∧
      P.M * (i1_1 - i1_0) = v_sw_dt ∧
      v2_dt * ((i2_1 + i2_0) / 2) = v_sw_dt * I_load) := by
  rcases hfar with ⟨hf1, hf2⟩
  have h_energy :
      m124_magEnergy2W P i1_1 i2_1 - m124_magEnergy2W P i1_0 i2_0 =
        v1_dt * ((i1_1 + i1_0) / 2) + v2_dt * ((i2_1 + i2_0) / 2) := by
    unfold m124_magEnergy2W
    have h_split :
        (((P.L1 * sq i1_1) / 2 + P.M * (i1_1 * i2_1)) + (P.L2 * sq i2_1) / 2) -
          (((P.L1 * sq i1_0) / 2 + P.M * (i1_0 * i2_0)) + (P.L2 * sq i2_0) / 2) =
        (((P.L1 * sq i1_1) / 2 - (P.L1 * sq i1_0) / 2) +
          (P.M * (i1_1 * i2_1) - P.M * (i1_0 * i2_0))) +
          ((P.L2 * sq i2_1) / 2 - (P.L2 * sq i2_0) / 2) := by
      rw [← sub_add_sub_comm ((P.L1 * sq i1_1) / 2 + P.M * (i1_1 * i2_1))
            ((P.L1 * sq i1_0) / 2 + P.M * (i1_0 * i2_0))
            ((P.L2 * sq i2_1) / 2) ((P.L2 * sq i2_0) / 2),
          ← sub_add_sub_comm ((P.L1 * sq i1_1) / 2) ((P.L1 * sq i1_0) / 2)
            (P.M * (i1_1 * i2_1)) (P.M * (i1_0 * i2_0))]
    rw [h_split,
        midpoint_quadratic_diff P.L1 i1_1 i1_0,
        midpoint_quadratic_diff P.L2 i2_1 i2_0,
        ← mul_sub P.M (i1_1 * i2_1) (i1_0 * i2_0),
        bilinear_midpoint_diff i1_0 i1_1 i2_0 i2_1,
        mul_add P.M (((i1_1 + i1_0) / 2) * (i2_1 - i2_0))
          ((i1_1 - i1_0) * ((i2_1 + i2_0) / 2))]
    have hm1 : P.M * (((i1_1 + i1_0) / 2) * (i2_1 - i2_0)) =
                 (P.M * (i2_1 - i2_0)) * ((i1_1 + i1_0) / 2) := by
      rw [mul_comm ((i1_1 + i1_0) / 2) (i2_1 - i2_0), ← mul_assoc]
    have hm2 : P.M * ((i1_1 - i1_0) * ((i2_1 + i2_0) / 2)) =
                 (P.M * (i1_1 - i1_0)) * ((i2_1 + i2_0) / 2) := (mul_assoc _ _ _).symm
    rw [hm1, hm2, ← add_assoc,
        ← add_mul (P.L1 * (i1_1 - i1_0)) (P.M * (i2_1 - i2_0)) ((i1_1 + i1_0) / 2),
        add_assoc, ← add_mul (P.M * (i1_1 - i1_0)) (P.L2 * (i2_1 - i2_0)) ((i2_1 + i2_0) / 2),
        hf1, hf2]
  refine ⟨h_energy, ?_⟩
  intro I_load v_sw_dt _ _ hv2 hi20 hi21
  have hL2_zero : (P.L2 * sq i2_1) / 2 - (P.L2 * sq i2_0) / 2 = 0 := by
    rw [hi20, hi21, sub_self]
  have hM_act : P.M * (i1_1 - i1_0) = v_sw_dt := by
    have h2 := hf2
    rw [hi20, hi21, sub_self, mul_zero, add_zero, hv2] at h2
    exact h2
  have hmid_load : (i2_1 + i2_0) / 2 = I_load := by
    rw [hi20, hi21, ← m124_two_mul I_load, mul_comm 2 I_load,
        mul_div_cancel_right I_load two_ne_zero]
  have hport2 : v2_dt * ((i2_1 + i2_0) / 2) = v_sw_dt * I_load := by
    rw [hv2, hmid_load]
  exact ⟨hL2_zero, hM_act, hport2⟩

/-- Closed-form summed output-node current slew `di_out = di_1 + di_2` for a two-branch coupled
    inductor / tapped-autotransformer ripple-cancellation cell feeding a common output node. -/
theorem m124_summed_branch_ripple_formula (P : M124CoupledInductor2W F)
    (hdet : m124_det2W P ≠ 0) (v1 v2 di1 di2 : F)
    (hfar : m124_satisfiesFaraday2W P v1 v2 di1 di2) :
    di1 + di2 = ((P.L2 - P.M) * v1 + (P.L1 - P.M) * v2) / m124_det2W P := by
  have hc := (m124_cramer2W_unique_solution P hdet v1 v2 di1 di2).mp hfar
  rw [hc.1, hc.2, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
  have hnum : (P.L2 * v1 - P.M * v2) + (P.L1 * v2 - P.M * v1) =
                (P.L2 - P.M) * v1 + (P.L1 - P.M) * v2 := by
    calc (P.L2 * v1 - P.M * v2) + (P.L1 * v2 - P.M * v1)
      _ = (P.L2 * v1 + (-(P.M * v2))) + ((-(P.M * v1)) + P.L1 * v2) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (P.L1 * v2) (-(P.M * v1))]
      _ = (P.L2 * v1 + (-(P.M * v1))) + ((-(P.M * v2)) + P.L1 * v2) :=
          add_add_add_comm _ _ _ _
      _ = (P.L2 * v1 - P.M * v1) + (P.L1 * v2 - P.M * v2) := by
          rw [add_comm (-(P.M * v2)) (P.L1 * v2), ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (P.L2 - P.M) * v1 + (P.L1 - P.M) * v2 := by rw [← sub_mul, ← sub_mul]
  rw [hnum]

/-- Target output-ripple-null duty ratio `D_null = (L_2 - M) / ((L_1 - M) + (L_2 - M))` of a
    tapped-autotransformer / auxiliary-capacitor buck ripple-cancellation cell. -/
def m124_tappedBuckNullDuty (P : M124CoupledInductor2W F) : F :=
  (P.L2 - P.M) / ((P.L1 - P.M) + (P.L2 - P.M))

/-- **Flagship Theorem 124.11 (`invented_m124_tapped_autotransformer_buck_ripple_null_duty_condition`)**:
    **Tapped-Autotransformer / Auxiliary-Capacitor Buck Exact Ripple-Null Duty-Cycle Theorem**:
    In a coupled/tapped-inductor buck ripple-cancellation cell (`0 < det(L)`, `M < L_1`, `M < L_2`)
    with input rail `V_in ≠ 0` and steady-state step-down voltage `V_out = D * V_in` where main
    branch `1` sees ON-state voltage `v_1 = V_in - V_out` and auxiliary DC-blocking capacitor
    coupled branch `2` sees `v_2 = -V_out`, both feeding the output node (`di_out = di_1 + di_2`):
    (1) Strict interior duty bound: `0 < m124_tappedBuckNullDuty P` and `m124_tappedBuckNullDuty P < 1`,
    (2) Exact ripple-null characterization: total output terminal ripple `di_1 + di_2 = 0` vanishes
        IF AND ONLY IF conversion duty ratio `D = m124_tappedBuckNullDuty P` (reducing to `D = 1 / 2`
        for symmetric windings `L_1 = L_2`), and
    (3) Synthesis for ANY target conversion ratio `0 < D_target < 1` and leakage budget `0 < L_lk`:
        setting `L_1 = M + (1 - D_target) * L_lk` and `L_2 = M + D_target * L_lk` places the exact
        `0.0 A` output terminal ripple null directly at `D_null = D_target`! -/
theorem invented_m124_tapped_autotransformer_buck_ripple_null_duty_condition
    (P : M124CoupledInductor2W F) (hdet : m124_det2W P ≠ 0)
    (hML1 : P.M < P.L1) (hML2 : P.M < P.L2) :
    (0 : F) < m124_tappedBuckNullDuty P ∧
    m124_tappedBuckNullDuty P < 1 ∧
    (∀ (V_in D di1 di2 : F), V_in ≠ 0 →
      m124_satisfiesFaraday2W P (V_in - D * V_in) (-(D * V_in)) di1 di2 →
      (di1 + di2 = 0 ↔ D = m124_tappedBuckNullDuty P)) ∧
    (∀ (M_core D_target L_lk : F), (0 : F) < L_lk →
      m124_tappedBuckNullDuty ⟨M_core + ((1 : F) - D_target) * L_lk,
                               M_core + D_target * L_lk, M_core⟩ = D_target) := by
  have hd1 : (0 : F) < P.L1 - P.M := sub_pos_of_lt hML1
  have hd2 : (0 : F) < P.L2 - P.M := sub_pos_of_lt hML2
  have hsum_pos : (0 : F) < (P.L1 - P.M) + (P.L2 - P.M) := add_pos hd1 hd2
  have hsum_ne : (P.L1 - P.M) + (P.L2 - P.M) ≠ 0 := ne_of_gt hsum_pos
  have hlt_sum : P.L2 - P.M < (P.L1 - P.M) + (P.L2 - P.M) := by
    have h1 := OrderedField.add_lt_add_left hd1 (P.L2 - P.M)
    rw [add_zero, add_comm (P.L2 - P.M) (P.L1 - P.M)] at h1
    exact h1
  refine ⟨div_pos hd2 hsum_pos, m124_div_lt_one_of_pos_of_lt hd2 hlt_sum, ?_, ?_⟩
  · intro V_in D di1 di2 hVin hfar
    have hsum_rip := m124_summed_branch_ripple_formula P hdet
      (V_in - D * V_in) (-(D * V_in)) di1 di2 hfar
    have hnum_factor :
        (P.L2 - P.M) * (V_in - D * V_in) + (P.L1 - P.M) * (-(D * V_in)) =
          ((P.L2 - P.M) - ((P.L1 - P.M) + (P.L2 - P.M)) * D) * V_in := by
      calc (P.L2 - P.M) * (V_in - D * V_in) + (P.L1 - P.M) * (-(D * V_in))
        _ = ((P.L2 - P.M) * V_in - (P.L2 - P.M) * (D * V_in)) -
              (P.L1 - P.M) * (D * V_in) := by
            rw [mul_sub, mul_neg, ← sub_eq_add_neg]
        _ = (P.L2 - P.M) * V_in -
              ((P.L1 - P.M) * (D * V_in) + (P.L2 - P.M) * (D * V_in)) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc,
                ← neg_add ((P.L2 - P.M) * (D * V_in)) ((P.L1 - P.M) * (D * V_in)),
                add_comm ((P.L2 - P.M) * (D * V_in)) ((P.L1 - P.M) * (D * V_in)),
                ← sub_eq_add_neg]
        _ = (P.L2 - P.M) * V_in - (((P.L1 - P.M) + (P.L2 - P.M)) * D) * V_in := by
            rw [← add_mul, ← mul_assoc]
        _ = ((P.L2 - P.M) - ((P.L1 - P.M) + (P.L2 - P.M)) * D) * V_in :=
            (sub_mul _ _ V_in).symm
    rw [hsum_rip, hnum_factor]
    unfold m124_tappedBuckNullDuty
    constructor
    · intro hzero
      have hprod0 : ((P.L2 - P.M) - ((P.L1 - P.M) + (P.L2 - P.M)) * D) * V_in = 0 := by
        calc ((P.L2 - P.M) - ((P.L1 - P.M) + (P.L2 - P.M)) * D) * V_in
          _ = ((((P.L2 - P.M) - ((P.L1 - P.M) + (P.L2 - P.M)) * D) * V_in) / m124_det2W P) *
                m124_det2W P := (div_mul_cancel _ hdet).symm
          _ = 0 := by rw [hzero, zero_mul]
      have hlin0 : (P.L2 - P.M) - ((P.L1 - P.M) + (P.L2 - P.M)) * D = 0 := by
        apply eq_of_mul_right_cancel hVin
        rw [hprod0, zero_mul]
      have heq_mul : ((P.L1 - P.M) + (P.L2 - P.M)) * D = P.L2 - P.M :=
        (sub_eq_zero_iff.mp hlin0).symm
      exact (eq_div_iff_mul_eq hsum_ne).mpr heq_mul
    · intro hD
      rw [hD, mul_div_cancel_left _ hsum_ne, sub_self, zero_mul, m124_zero_div]
  · intro M_core D_target L_lk hLlk
    unfold m124_tappedBuckNullDuty
    dsimp
    have h_add_sub : ∀ a b : F, (a + b) - a = b := fun a b => by
      rw [add_comm a b, add_sub_cancel]
    rw [h_add_sub M_core (((1 : F) - D_target) * L_lk),
        h_add_sub M_core (D_target * L_lk),
        ← add_mul ((1 : F) - D_target) D_target L_lk,
        sub_add_cancel 1 D_target, one_mul,
        mul_div_cancel_right D_target (ne_of_gt hLlk)]

/-! ### Section 124.6: Concrete Rational 2-Winding & 3-Winding Zero-Ripple Witnesses -/

/-- **Flagship Theorem 124.12 (`invented_m124_concrete_two_and_three_winding_zero_ripple_rational_witness`)**:
    **Concrete Rational 2-Winding & 3-Winding Zero-Ripple Witnesses over ANY `OrderedField F`**:
    (1) **2-winding zero-output-ripple witness** `P_out = (L_1 = 1, L_2 = 4, M = 1)`:
        `det = 3 > 0`, `k^2 = sq (1 / 2) = 1 / 4 < 1` (`k = 1 / 2 < 1`), strictly positive-definite,
        giving unique solution `(di_1, di_2) = (v_sw, 0)` for every `v_sw ∈ F`,
    (2) **2-winding zero-input-ripple witness** `P_in = (L_1 = 4, L_2 = 1, M = 1)`:
        `det = 3 > 0`, `L_sc1 = 3 > 0`, `k^2 = sq (1 / 2) = 1 / 4 < 1` (`k = 1 / 2 < 1`), strictly
        positive-definite, giving unique solution `(di_1, di_2) = (0, v_sw)` for every `v_sw ∈ F`, and
    (3) **3-winding integrated dual-zero-ripple witness**
        `C_dual = (L_1 = 3, L_2 = 3, L_3 = 1, M_12 = 1, M_3 = 1)`:
        residual Schur determinant `(3 - 1)(3 - 1) - (1 - 1)^2 = 4 > 0`, strictly positive-definite
        `3 × 3` matrix, giving unique solution **`(di_1, di_2, di_3) = (0, 0, v_sw)`** for every
        `v_sw ∈ F` (simultaneous `0.0 A` input ripple AND `0.0 A` output ripple)! -/
theorem invented_m124_concrete_two_and_three_winding_zero_ripple_rational_witness :
    let P_out : M124CoupledInductor2W F := ⟨1, 4, 1⟩
    let P_in  : M124CoupledInductor2W F := ⟨4, 1, 1⟩
    let C_dual : M124IntegratedCore3W F := ⟨3, 3, 1, 1, 1⟩
    m124_det2W P_out = 3 ∧
    m124_couplingSq2W P_out = sq ((1 : F) / 2) ∧
    (∀ v_sw di1 di2 : F,
      m124_satisfiesFaraday2W P_out v_sw v_sw di1 di2 ↔ (di1 = v_sw ∧ di2 = 0)) ∧
    m124_det2W P_in = 3 ∧
    m124_shortCircuitInductance1 P_in = 3 ∧
    m124_couplingSq2W P_in = sq ((1 : F) / 2) ∧
    (∀ v_sw di1 di2 : F,
      m124_satisfiesFaraday2W P_in v_sw v_sw di1 di2 ↔ (di1 = 0 ∧ di2 = v_sw)) ∧
    m124_det2W (m124_residualCore2W C_dual) = 4 ∧
    (∀ i1 i2 i3 : F, (i1 ≠ 0 ∨ i2 ≠ 0 ∨ i3 ≠ 0) → (0 : F) < m124_quadForm3W C_dual i1 i2 i3) ∧
    (∀ v_sw di1 di2 di3 : F,
      m124_satisfiesFaraday3W C_dual v_sw v_sw v_sw di1 di2 di3 ↔
        (di1 = 0 ∧ di2 = 0 ∧ di3 = v_sw)) := by
  have h4_sub_1 : (4 : F) - 1 = 3 := by
    show ((2 : F) + (1 + 1)) - 1 = (2 : F) + 1
    rw [← add_assoc (2 : F) 1 1, add_sub_cancel]
  have h3_sub_1 : (3 : F) - 1 = 2 := by
    show ((2 : F) + 1) - 1 = 2
    exact add_sub_cancel 2 1
  have h2_mul_2 : (2 : F) * 2 = 4 := by
    show (2 : F) * (1 + 1) = 2 + 2
    rw [mul_add, mul_one]
  have h1_lt_4 : (1 : F) < 4 := by
    apply lt_of_sub_pos
    rw [h4_sub_1]
    exact three_pos
  have h1_lt_3 : (1 : F) < 3 := by
    apply lt_of_sub_pos
    rw [h3_sub_1]
    exact two_pos
  have h_div_one : ∀ x : F, x / (1 : F) = x := fun x => by
    apply Eq.symm
    apply (eq_div_iff_mul_eq m124_one_ne_zero).mpr
    exact one_mul x
  have hsq1 : sq (1 : F) = 1 := one_mul 1
  have h_quarter : (1 : F) / 4 = sq ((1 : F) / 2) := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq four_ne_zero).mpr
    unfold sq
    calc (4 : F) * (((1 : F) / 2) * ((1 : F) / 2))
      _ = ((2 : F) * 2) * (((1 : F) / 2) * ((1 : F) / 2)) := by rw [← h2_mul_2]
      _ = ((2 : F) * ((1 : F) / 2)) * ((2 : F) * ((1 : F) / 2)) :=
          mul_mul_mul_comm 2 2 ((1 : F) / 2) ((1 : F) / 2)
      _ = 1 := by rw [mul_div_cancel_left 1 two_ne_zero, one_mul]
  have hdet_out : m124_det2W (⟨1, 4, 1⟩ : M124CoupledInductor2W F) = 3 := by
    unfold m124_det2W
    dsimp
    rw [one_mul, hsq1, h4_sub_1]
  have hk_out : m124_couplingSq2W (⟨1, 4, 1⟩ : M124CoupledInductor2W F) = sq ((1 : F) / 2) := by
    unfold m124_couplingSq2W
    dsimp
    rw [hsq1, one_mul, h_quarter]
  have hdet_in : m124_det2W (⟨4, 1, 1⟩ : M124CoupledInductor2W F) = 3 := by
    unfold m124_det2W
    dsimp
    rw [mul_one, hsq1, h4_sub_1]
  have hsc_in : m124_shortCircuitInductance1 (⟨4, 1, 1⟩ : M124CoupledInductor2W F) = 3 := by
    unfold m124_shortCircuitInductance1
    dsimp
    rw [hsq1, h_div_one, h4_sub_1]
  have hk_in : m124_couplingSq2W (⟨4, 1, 1⟩ : M124CoupledInductor2W F) = sq ((1 : F) / 2) := by
    unfold m124_couplingSq2W
    dsimp
    rw [hsq1, mul_one, h_quarter]
  have hcuk_out := invented_m124_cuk_coupled_inductor_exact_zero_output_ripple_steering_theorem
    (⟨1, 4, 1⟩ : M124CoupledInductor2W F) OrderedField.zero_lt_one h1_lt_4 rfl
  have hcuk_in := invented_m124_symmetric_dual_zero_input_ripple_steering_condition
    (⟨4, 1, 1⟩ : M124CoupledInductor2W F) OrderedField.zero_lt_one h1_lt_4 rfl
  have hdet_res3 : m124_det2W (m124_residualCore2W (⟨3, 3, 1, 1, 1⟩ : M124IntegratedCore3W F)) = 4 := by
    unfold m124_det2W m124_residualCore2W sq
    dsimp
    rw [h3_sub_1, sub_self, mul_zero, sub_zero, h2_mul_2]
  have hblock3 : sq ((1 : F) - 1) < ((3 : F) - 1) * ((3 : F) - 1) := by
    unfold sq
    rw [sub_self, mul_zero, h3_sub_1, h2_mul_2]
    exact four_pos
  have hcuk3 := invented_m124_three_winding_integrated_cuk_simultaneous_zero_input_and_zero_output_ripple
    (⟨3, 3, 1, 1, 1⟩ : M124IntegratedCore3W F) rfl OrderedField.zero_lt_one h1_lt_3 h1_lt_3 hblock3
  refine ⟨hdet_out, hk_out, ?_, hdet_in, hsc_in, hk_in, ?_, hdet_res3, hcuk3.2.2.1, ?_⟩
  · intro v_sw di1 di2
    refine Iff.trans (hcuk_out.2.2.2.2.2.2.1 v_sw di1 di2) ?_
    dsimp
    rw [h_div_one v_sw]
  · intro v_sw di1 di2
    refine Iff.trans (hcuk_in.2.2.2.2.2.2.2 v_sw di1 di2) ?_
    dsimp
    rw [h_div_one v_sw]
  · intro v_sw di1 di2 di3
    refine Iff.trans (hcuk3.2.2.2 v_sw di1 di2 di3) ?_
    dsimp
    rw [h_div_one v_sw]

end CukZeroRippleCoupledInductorSteeringAndIntegratedMagneticsModule
