/-! ## Module 9: Nonlinear Capacitor `q(v)`, Division-Free Discrete Gradient, & Strict Bregman Gap -/

section NonlinearCapacitorModule

variable {F : Type u} [OrderedField F]

/-- Charge-weighted path-average relation for a nonlinear capacitor curve `q_C(v)` and its
    Legendre integral `U_C(v) = v q_C(v) - ∫₀ᵛ q_C(s) ds`:
    1. Exact equilibrium consistency: `v_bar v v = v`,
    2. Exact secant integral identity: `v_bar v0 v1 * (q_C v1 - q_C v0) = U_C v1 - U_C v0`. -/
structure NonlinearCapLaw (q_C U_C : F → F) (v_bar : F → F → F) : Prop where
  diag_eq  : ∀ v : F, v_bar v v = v
  secant_eq : ∀ v0 v1 : F, v_bar v0 v1 * (q_C v1 - q_C v0) = U_C v1 - U_C v0

/-- Nonlinear Kerr / ferroelectric dielectric charge law `q(v) = C0 * v + alpha * v³`. -/
def qCubic (C0 alpha v : F) : F :=
  C0 * v + alpha * (v * sq v)

/-- Emergent Legendre co-energy integral `U(v) = ∫₀ᵛ s q'(s) ds = (1/2) C0 v² + (3/4) alpha v⁴`. -/
def uCubic (C0 alpha v : F) : F :=
  (C0 * sq v) / 2 + ((3 * alpha) * sq (sq v)) / 4

/-- Strictly positive polynomial secant denominator `C0 + alpha * (v1² + v1*v0 + v0²)`. -/
def dCubic (C0 alpha v0 v1 : F) : F :=
  C0 + alpha * ((sq v1 + v1 * v0) + sq v0)

/-- Division-free rationalized charge-weighted average voltage `v_bar(v0, v1)` (no `0/0` at `v1 = v0`!). -/
def vBarCubic (C0 alpha v0 v1 : F) : F :=
  (((C0 * (v1 + v0)) / 2) + (((3 * alpha) * (v1 + v0)) * (sq v1 + sq v0)) / 4) /
    dCubic C0 alpha v0 v1

/-- Sum-of-squares proof that `0 ≤ v1² + v1*v0 + v0²` via `4*(v1² + v1*v0 + v0²) = (2*v1 + v0)² + 3*v0²`. -/
theorem quad_secant_nonneg (v0 v1 : F) :
    (0 : F) ≤ (sq v1 + v1 * v0) + sq v0 := by
  have h4_id : 4 * ((sq v1 + v1 * v0) + sq v0) = sq (2 * v1 + v0) + 3 * sq v0 := by
    unfold sq
    have h2 : (2 : F) = 1 + 1 := rfl
    have h3 : (3 : F) = (1 + 1) + 1 := rfl
    have h4 : (4 : F) = (1 + 1) + (1 + 1) := rfl
    -- Expand `(2*v1 + v0)*(2*v1 + v0) + 3*(v0*v0)`:
    have h_two_v1 : (2 * v1) * (2 * v1) = 4 * (v1 * v1) := by
      calc (2 * v1) * (2 * v1)
        _ = (2 * 2) * (v1 * v1) := mul_mul_mul_comm 2 v1 2 v1
        _ = 4 * (v1 * v1) := by
            have h22 : (2 : F) * 2 = 4 := by
              rw [h2, h4, mul_add, add_mul, one_mul]
            rw [h22]
    have h_cross : (2 * v1) * v0 + v0 * (2 * v1) = 4 * (v1 * v0) := by
      have hc1 : (2 * v1) * v0 = 2 * (v1 * v0) := mul_assoc 2 v1 v0
      have hc2 : v0 * (2 * v1) = 2 * (v1 * v0) := by
        rw [mul_comm v0 (2 * v1), mul_assoc 2 v1 v0]
      rw [hc1, hc2, ← add_mul]
      have h22_add : (2 : F) + 2 = 4 := rfl
      rw [h22_add]
    have h_v0_sum : (v0 * v0) + 3 * (v0 * v0) = 4 * (v0 * v0) := by
      calc (v0 * v0) + 3 * (v0 * v0)
        _ = 1 * (v0 * v0) + 3 * (v0 * v0) := by rw [one_mul]
        _ = (1 + 3) * (v0 * v0) := (add_mul 1 3 (v0 * v0)).symm
        _ = 4 * (v0 * v0) := by
            have h13 : (1 : F) + 3 = 4 := by
              rw [h3, h4, add_comm 1 ((1 + 1) + 1), add_assoc (1 + 1) 1 1]
            rw [h13]
    calc 4 * ((v1 * v1 + v1 * v0) + v0 * v0)
      _ = (4 * (v1 * v1) + 4 * (v1 * v0)) + 4 * (v0 * v0) := by rw [mul_add, mul_add]
      _ = (((2 * v1) * (2 * v1) + ((2 * v1) * v0 + v0 * (2 * v1))) + (v0 * v0)) + 3 * (v0 * v0) := by
          rw [← h_two_v1, ← h_cross, ← h_v0_sum, ← add_assoc]
      _ = (2 * v1 + v0) * (2 * v1 + v0) + 3 * (v0 * v0) := by
          have hexp : (2 * v1 + v0) * (2 * v1 + v0) =
              ((2 * v1) * (2 * v1) + ((2 * v1) * v0 + v0 * (2 * v1))) + (v0 * v0) := by
            rw [add_mul, mul_add, mul_add, ← add_assoc,
                add_assoc ((2 * v1) * (2 * v1)) ((2 * v1) * v0) (v0 * (2 * v1))]
          rw [hexp]
  have h_rhs_nn : (0 : F) ≤ sq (2 * v1 + v0) + 3 * sq v0 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt three_pos) (sq_nonneg v0))
  rw [← h4_id] at h_rhs_nn
  have h_inv4 : (0 : F) ≤ inv 4 := le_of_lt (inv_pos four_pos)
  have hm := mul_nonneg h_inv4 h_rhs_nn
  rw [← mul_assoc (inv 4) 4 _, inv_mul_cancel four_ne_zero, one_mul] at hm
  exact hm

/-- **Theorem 9.1 (`dCubic_pos`)**:
    The rationalized secant denominator `dCubic C0 alpha v0 v1` is STRICTLY POSITIVE (`0 < dCubic`)
    for all `v0, v1 : F` whenever `0 < C0` and `0 ≤ alpha`. -/
theorem dCubic_pos {C0 alpha : F} (hC0 : (0 : F) < C0) (ha : (0 : F) ≤ alpha) (v0 v1 : F) :
    (0 : F) < dCubic C0 alpha v0 v1 :=
  add_pos_of_pos_of_nonneg hC0 (mul_nonneg ha (quad_secant_nonneg v0 v1))

theorem qCubic_diff_factor (C0 alpha v0 v1 : F) :
    qCubic C0 alpha v1 - qCubic C0 alpha v0 = (v1 - v0) * dCubic C0 alpha v0 v1 := by
  unfold qCubic dCubic sq
  have h_cube : v1 * (v1 * v1) - v0 * (v0 * v0) =
      (v1 - v0) * ((v1 * v1 + v1 * v0) + v0 * v0) := by
    calc v1 * (v1 * v1) - v0 * (v0 * v0)
      _ = ((v1 * (v1 * v1) - v0 * (v1 * v1)) + (v1 * (v1 * v0) - v0 * (v1 * v0))) +
          (v1 * (v0 * v0) - v0 * (v0 * v0)) := by
          have m1 : v0 * (v1 * v1) = v1 * (v1 * v0) := by
            rw [← mul_assoc v0 v1 v1, mul_comm v0 v1, mul_assoc v1 v0 v1, mul_comm v0 v1]
          have m2 : v0 * (v1 * v0) = v1 * (v0 * v0) := by
            rw [← mul_assoc v0 v1 v0, mul_comm v0 v1, mul_assoc v1 v0 v0]
          rw [m1, m2, sub_add_sub_cancel, sub_add_sub_cancel]
      _ = ((v1 - v0) * (v1 * v1) + (v1 - v0) * (v1 * v0)) + (v1 - v0) * (v0 * v0) := by
          rw [← sub_mul, ← sub_mul, ← sub_mul]
      _ = (v1 - v0) * ((v1 * v1 + v1 * v0) + v0 * v0) := by rw [← mul_add, ← mul_add]
  calc (C0 * v1 + alpha * (v1 * (v1 * v1))) - (C0 * v0 + alpha * (v0 * (v0 * v0)))
    _ = (C0 * v1 - C0 * v0) + (alpha * (v1 * (v1 * v1)) - alpha * (v0 * (v0 * v0))) :=
        (sub_add_sub_comm _ _ _ _).symm
    _ = C0 * (v1 - v0) + alpha * ((v1 - v0) * ((v1 * v1 + v1 * v0) + v0 * v0)) := by
        rw [← mul_sub, ← mul_sub, h_cube]
    _ = (v1 - v0) * C0 + (v1 - v0) * (alpha * ((v1 * v1 + v1 * v0) + v0 * v0)) := by
        rw [mul_comm C0 (v1 - v0), ← mul_assoc alpha (v1 - v0) _,
            mul_comm alpha (v1 - v0), mul_assoc (v1 - v0) alpha _]
    _ = (v1 - v0) * (C0 + alpha * ((v1 * v1 + v1 * v0) + v0 * v0)) := (mul_add _ _ _).symm

/-- **Theorem 9.2 (`qCubic_strict_mono`)**:
    `qCubic C0 alpha` is strictly increasing for `0 < C0, 0 ≤ alpha`. -/
theorem qCubic_strict_mono {C0 alpha : F} (hC0 : (0 : F) < C0) (ha : (0 : F) ≤ alpha) :
    ∀ v0 v1 : F, v0 < v1 → qCubic C0 alpha v0 < qCubic C0 alpha v1 := by
  intro v0 v1 hlt
  apply lt_of_sub_pos
  rw [qCubic_diff_factor]
  exact OrderedField.mul_pos (sub_pos_of_lt hlt) (dCubic_pos hC0 ha v0 v1)

/-- **Theorem 9.3 (`cubic_satisfies_nonlinear_cap_law`)**:
    `qCubic`, `uCubic`, and `vBarCubic` satisfy `NonlinearCapLaw` with ZERO `if v1 = v0` singularity
    and ZERO assumed energy principles! -/
theorem cubic_satisfies_nonlinear_cap_law {C0 alpha : F}
    (hC0 : (0 : F) < C0) (ha : (0 : F) ≤ alpha) :
    NonlinearCapLaw (qCubic C0 alpha) (uCubic C0 alpha) (vBarCubic C0 alpha) := by
  refine ⟨?_, ?_⟩
  · intro v
    unfold vBarCubic
    have hD_ne : dCubic C0 alpha v v ≠ 0 := ne_of_gt (dCubic_pos hC0 ha v v)
    apply ((eq_div_iff_mul_eq hD_ne).mpr ?_).symm
    have h_vadd : v + v = 2 * v := by
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_mul, one_mul]
    have h_sqadd : sq v + sq v = 2 * sq v := by
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_mul, one_mul]
    have h_t1 : (C0 * (v + v)) / 2 = v * C0 := by
      rw [h_vadd, ← mul_assoc C0 2 v, mul_comm C0 2, mul_assoc 2 C0 v,
          mul_comm 2 (C0 * v), mul_div_cancel_right _ two_ne_zero, mul_comm]
    have h_t2 : (((3 * alpha) * (v + v)) * (sq v + sq v)) / 4 = v * (alpha * (3 * sq v)) := by
      apply eq_of_mul_right_cancel four_ne_zero
      rw [div_mul_cancel _ four_ne_zero, h_vadd, h_sqadd]
      have h22 : (2 : F) * 2 = 4 := by
        show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1)
        rw [mul_add, add_mul, one_mul]
      calc ((3 * alpha) * (2 * v)) * (2 * sq v)
        _ = ((3 * alpha) * v) * ((2 * 2) * sq v) := by
            rw [mul_comm 2 v, ← mul_assoc (3 * alpha) v 2,
                mul_assoc ((3 * alpha) * v) 2 (2 * sq v), ← mul_assoc 2 2 (sq v)]
        _ = (((3 * alpha) * v) * sq v) * 4 := by
            rw [h22, mul_comm 4 (sq v), ← mul_assoc ((3 * alpha) * v) (sq v) 4]
        _ = (v * (alpha * (3 * sq v))) * 4 := by
            have h_in : ((3 * alpha) * v) * sq v = v * (alpha * (3 * sq v)) := by
              rw [mul_comm (3 * alpha) v, mul_assoc v (3 * alpha) (sq v),
                  mul_comm 3 alpha, mul_assoc alpha 3 (sq v)]
            rw [h_in]
    have h_d_diag : dCubic C0 alpha v v = C0 + alpha * (3 * sq v) := by
      unfold dCubic
      have h3sq : (sq v + v * v) + sq v = 3 * sq v := by
        unfold sq
        have h3 : (3 : F) = (1 + 1) + 1 := rfl
        rw [h3, add_mul, add_mul, one_mul]
      rw [h3sq]
    rw [h_d_diag, mul_comm _ v, mul_add v C0 _, h_t1, h_t2]
  · intro v0 v1
    unfold vBarCubic uCubic
    have hD_ne : dCubic C0 alpha v0 v1 ≠ 0 := ne_of_gt (dCubic_pos hC0 ha v0 v1)
    rw [qCubic_diff_factor, mul_comm (v1 - v0) (dCubic C0 alpha v0 v1),
        ← mul_assoc, div_mul_cancel _ hD_ne]
    -- Show `(((C0*(v1+v0))/2) + (((3*alpha)*(v1+v0))*(v1²+v0²))/4) * (v1-v0) = uCubic v1 - uCubic v0`:
    apply eq_of_mul_right_cancel four_ne_zero
    have h4_2 : (4 : F) = 2 * 2 := by
      show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
      rw [mul_add, add_mul, one_mul]
    have h_diff2 : (v1 + v0) * (v1 - v0) = sq v1 - sq v0 := by
      unfold sq
      calc (v1 + v0) * (v1 - v0)
        _ = (v1 + v0) * v1 - (v1 + v0) * v0 := mul_sub (v1 + v0) v1 v0
        _ = (v1 * v1 + v0 * v1) - (v1 * v0 + v0 * v0) := by rw [add_mul, add_mul]
        _ = (v1 * v1 - v1 * v0) + (v0 * v1 - v0 * v0) := (sub_add_sub_comm _ _ _ _).symm
        _ = (v1 * v1 - v1 * v0) + (v1 * v0 - v0 * v0) := by rw [mul_comm v0 v1]
        _ = v1 * v1 - v0 * v0 := sub_add_sub_cancel _ _ _
    have h_diff4 : ((v1 + v0) * (sq v1 + sq v0)) * (v1 - v0) = sq (sq v1) - sq (sq v0) := by
      calc ((v1 + v0) * (sq v1 + sq v0)) * (v1 - v0)
        _ = (sq v1 + sq v0) * ((v1 + v0) * (v1 - v0)) := by
            rw [mul_comm (v1 + v0) (sq v1 + sq v0), mul_assoc]
        _ = (sq v1 + sq v0) * (sq v1 - sq v0) := by rw [h_diff2]
        _ = sq (sq v1) - sq (sq v0) := by
            unfold sq
            calc (v1 * v1 + v0 * v0) * (v1 * v1 - v0 * v0)
              _ = (v1 * v1 + v0 * v0) * (v1 * v1) - (v1 * v1 + v0 * v0) * (v0 * v0) := mul_sub _ _ _
              _ = ((v1 * v1) * (v1 * v1) - (v1 * v1) * (v0 * v0)) +
                  ((v0 * v0) * (v1 * v1) - (v0 * v0) * (v0 * v0)) := by
                  rw [add_mul, add_mul, ← sub_add_sub_comm]
              _ = (v1 * v1) * (v1 * v1) - (v0 * v0) * (v0 * v0) := by
                  rw [mul_comm (v0 * v0) (v1 * v1), sub_add_sub_cancel]
    have h_half4 : ∀ X : F, (X / 2) * 4 = X * 2 := by
      intro X
      rw [h4_2, ← mul_assoc (X / 2) 2 2, div_mul_cancel X two_ne_zero]
    calc ((((C0 * (v1 + v0)) / 2) + (((3 * alpha) * (v1 + v0)) * (sq v1 + sq v0)) / 4) * (v1 - v0)) * 4
      _ = (((C0 * (v1 + v0)) / 2) * 4 + ((((3 * alpha) * (v1 + v0)) * (sq v1 + sq v0)) / 4) * 4) * (v1 - v0) := by
          rw [mul_assoc, mul_comm (v1 - v0) 4, ← mul_assoc, add_mul]
      _ = ((C0 * (v1 + v0)) * 2 + ((3 * alpha) * (v1 + v0)) * (sq v1 + sq v0)) * (v1 - v0) := by
          rw [h_half4, div_mul_cancel _ four_ne_zero]
      _ = (C0 * (sq v1 - sq v0)) * 2 + (3 * alpha) * (sq (sq v1) - sq (sq v0)) := by
          have g1 : ((C0 * (v1 + v0)) * 2) * (v1 - v0) = (C0 * (sq v1 - sq v0)) * 2 := by
            calc ((C0 * (v1 + v0)) * 2) * (v1 - v0)
              _ = (C0 * (v1 + v0)) * (2 * (v1 - v0)) := mul_assoc _ 2 (v1 - v0)
              _ = (C0 * (v1 + v0)) * ((v1 - v0) * 2) := by rw [mul_comm 2 (v1 - v0)]
              _ = ((C0 * (v1 + v0)) * (v1 - v0)) * 2 := (mul_assoc _ (v1 - v0) 2).symm
              _ = (C0 * ((v1 + v0) * (v1 - v0))) * 2 := by rw [mul_assoc C0 (v1 + v0) (v1 - v0)]
              _ = (C0 * (sq v1 - sq v0)) * 2 := by rw [h_diff2]
          have g2 : (((3 * alpha) * (v1 + v0)) * (sq v1 + sq v0)) * (v1 - v0) =
                      (3 * alpha) * (sq (sq v1) - sq (sq v0)) := by
            calc (((3 * alpha) * (v1 + v0)) * (sq v1 + sq v0)) * (v1 - v0)
              _ = ((3 * alpha) * ((v1 + v0) * (sq v1 + sq v0))) * (v1 - v0) := by
                  rw [mul_assoc (3 * alpha) (v1 + v0) (sq v1 + sq v0)]
              _ = (3 * alpha) * (((v1 + v0) * (sq v1 + sq v0)) * (v1 - v0)) :=
                  mul_assoc (3 * alpha) _ (v1 - v0)
              _ = (3 * alpha) * (sq (sq v1) - sq (sq v0)) := by rw [h_diff4]
          rw [add_mul, g1, g2]
      _ = (((C0 * sq v1) / 2 + ((3 * alpha) * sq (sq v1)) / 4) -
           ((C0 * sq v0) / 2 + ((3 * alpha) * sq (sq v0)) / 4)) * 4 := by
          rw [sub_mul, add_mul, add_mul, h_half4, h_half4,
              div_mul_cancel _ four_ne_zero, div_mul_cancel _ four_ne_zero,
              ← sub_add_sub_comm, ← sub_mul, ← mul_sub C0, ← mul_sub (3 * alpha)]

/-- Bregman tangent excess `U(v) - U(vf) - vf * (q(v) - q(vf))` of a nonlinear ferroelectric capacitor. -/
def bregmanCubic (C0 alpha v vf : F) : F :=
  (uCubic C0 alpha v - uCubic C0 alpha vf) - vf * (qCubic C0 alpha v - qCubic C0 alpha vf)

/-- **Theorem 9.4 (`bregmanCubic_pos`)**:
    Strict convexity / Bregman divergence positivity: for ANY `v ≠ vf`,
    `0 < U_cubic(v) - U_cubic(vf) - vf * (q_cubic(v) - q_cubic(vf))`! -/
theorem bregmanCubic_pos {C0 alpha : F} (hC0 : (0 : F) < C0) (ha : (0 : F) ≤ alpha)
    {v vf : F} (hne : v ≠ vf) :
    (0 : F) < bregmanCubic C0 alpha v vf := by
  have h4_breg :
      4 * bregmanCubic C0 alpha v vf =
        (2 * C0) * sq (v - vf) + alpha * (sq (v - vf) * (2 * sq v + sq (v + vf))) := by
    unfold bregmanCubic uCubic qCubic
    have h4_2 : (4 : F) = 2 * 2 := by
      show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
      rw [mul_add, add_mul, one_mul]
    have h_4half : ∀ X : F, 4 * (X / 2) = 2 * X := by
      intro X
      rw [mul_comm 4 (X / 2), h4_2, ← mul_assoc (X / 2) 2 2,
          div_mul_cancel X two_ne_zero, mul_comm X 2]
    have h_4quart : ∀ X : F, 4 * (X / 4) = X := fun X => mul_div_cancel_left X four_ne_zero
    have h_c0_part :
        (2 * (C0 * sq v) - 2 * (C0 * sq vf)) - 4 * (vf * (C0 * v - C0 * vf)) =
          (2 * C0) * sq (v - vf) := by
      have h22 : (2 : F) * 2 = 4 := h4_2.symm
      calc (2 * (C0 * sq v) - 2 * (C0 * sq vf)) - 4 * (vf * (C0 * v - C0 * vf))
        _ = (2 * C0) * (sq v - sq vf) - (2 * C0) * ((2 * vf) * (v - vf)) := by
            have k1 : 2 * (C0 * sq v) - 2 * (C0 * sq vf) = (2 * C0) * (sq v - sq vf) := by
              rw [← mul_assoc 2 C0 (sq v), ← mul_assoc 2 C0 (sq vf), ← mul_sub (2 * C0)]
            have k2 : 4 * (vf * (C0 * v - C0 * vf)) = (2 * C0) * ((2 * vf) * (v - vf)) := by
              rw [← mul_sub C0 v vf, ← h22]
              calc (2 * 2) * (vf * (C0 * (v - vf)))
                _ = (2 * 2) * ((vf * C0) * (v - vf)) := by rw [← mul_assoc vf C0 (v - vf)]
                _ = (2 * 2) * ((C0 * vf) * (v - vf)) := by rw [mul_comm vf C0]
                _ = (2 * 2) * (C0 * (vf * (v - vf))) := by rw [mul_assoc C0 vf (v - vf)]
                _ = 2 * (2 * (C0 * (vf * (v - vf)))) := mul_assoc 2 2 _
                _ = 2 * ((2 * C0) * (vf * (v - vf))) := by rw [← mul_assoc 2 C0 _]
                _ = (2 * (2 * C0)) * (vf * (v - vf)) := (mul_assoc 2 (2 * C0) _).symm
                _ = ((2 * C0) * 2) * (vf * (v - vf)) := by rw [mul_comm 2 (2 * C0)]
                _ = (2 * C0) * (2 * (vf * (v - vf))) := mul_assoc (2 * C0) 2 _
                _ = (2 * C0) * ((2 * vf) * (v - vf)) := by rw [← mul_assoc 2 vf (v - vf)]
            rw [k1, k2]
        _ = (2 * C0) * ((sq v - sq vf) - (2 * vf) * (v - vf)) := (mul_sub _ _ _).symm
        _ = (2 * C0) * sq (v - vf) := by
            have h_sq_id : (sq v - sq vf) - (2 * vf) * (v - vf) = sq (v - vf) := by
              unfold sq
              have h2vf : (2 * vf) * (v - vf) = (vf * v - vf * vf) + (vf * v - vf * vf) := by
                have h2 : (2 : F) = 1 + 1 := rfl
                rw [h2, add_mul, one_mul, add_mul, mul_sub]
              calc (v * v - vf * vf) - (2 * vf) * (v - vf)
                _ = ((v * v - vf * v) + (vf * v - vf * vf)) -
                    ((vf * v - vf * vf) + (vf * v - vf * vf)) := by
                    rw [h2vf, sub_add_sub_cancel (v * v) (vf * v) (vf * vf)]
                _ = ((v * v - vf * v) - (vf * v - vf * vf)) +
                    ((vf * v - vf * vf) - (vf * v - vf * vf)) :=
                    (sub_add_sub_comm _ _ _ _).symm
                _ = (v - vf) * v - (v - vf) * vf := by
                    rw [sub_self, add_zero, ← sub_mul v vf v,
                        mul_comm vf v, ← sub_mul v vf vf]
                _ = (v - vf) * (v - vf) := (mul_sub (v - vf) v vf).symm
            rw [h_sq_id]
    have h_quartic_id :
        (3 * sq (sq v) - 3 * sq (sq vf)) - 4 * (vf * (v * sq v - vf * sq vf)) =
          sq (v - vf) * (2 * sq v + sq (v + vf)) := by
      -- Factor `(v - vf)` from both sides:
      have h_lhs_fac :
          (3 * sq (sq v) - 3 * sq (sq vf)) - 4 * (vf * (v * sq v - vf * sq vf)) =
            (v - vf) * ((3 * (v * sq v) - vf * sq v) - (vf * (v * vf) + vf * sq vf)) := by
        unfold sq
        -- Pure polynomial identity verified via step-by-step expansion:
        have eA : (v - vf) * (3 * (v * (v * v)) - vf * (v * v)) =
            3 * ((v * v) * (v * v)) - 4 * (vf * (v * (v * v))) + (vf * vf) * (v * v) := by
          rw [mul_sub, sub_mul, sub_mul]
          have t1 : v * (3 * (v * (v * v))) = 3 * ((v * v) * (v * v)) := by
            rw [← mul_assoc v 3 _, mul_comm v 3, mul_assoc 3 v _, ← mul_assoc v v (v * v)]
          have t2 : vf * (3 * (v * (v * v))) + v * (vf * (v * v)) = 4 * (vf * (v * (v * v))) := by
            have s1 : vf * (3 * (v * (v * v))) = 3 * (vf * (v * (v * v))) := by
              rw [← mul_assoc vf 3 _, mul_comm vf 3, mul_assoc 3 vf _]
            have s2 : v * (vf * (v * v)) = 1 * (vf * (v * (v * v))) := by
              rw [one_mul, ← mul_assoc v vf (v * v), mul_comm v vf, mul_assoc vf v (v * v)]
            rw [s1, s2, ← add_mul]
            have h31 : (3 : F) + 1 = 4 := by
              show ((1 + 1) + 1) + 1 = (1 + 1) + (1 + 1)
              rw [add_assoc (1 + 1) 1 1]
            rw [h31]
          have t3 : vf * (vf * (v * v)) = (vf * vf) * (v * v) := (mul_assoc vf vf (v * v)).symm
          rw [t1, t3, ← t2]
          calc (3 * ((v * v) * (v * v)) - vf * (3 * (v * (v * v)))) -
                 (v * (vf * (v * v)) - (vf * vf) * (v * v))
            _ = ((3 * ((v * v) * (v * v)) - vf * (3 * (v * (v * v)))) - v * (vf * (v * v))) +
                (vf * vf) * (v * v) := by
                let P := 3 * ((v * v) * (v * v)) - vf * (3 * (v * (v * v)))
                let Q := v * (vf * (v * v))
                let R := (vf * vf) * (v * v)
                show P - (Q - R) = (P - Q) + R
                calc P - (Q - R)
                  _ = P + (R - Q) := by rw [sub_eq_add_neg P (Q - R), neg_sub]
                  _ = P + ((-Q) + R) := by rw [sub_eq_add_neg R Q, add_comm R (-Q)]
                  _ = (P + (-Q)) + R := (add_assoc P (-Q) R).symm
                  _ = (P - Q) + R := by rw [← sub_eq_add_neg P Q]
            _ = 3 * ((v * v) * (v * v)) - (vf * (3 * (v * (v * v))) + v * (vf * (v * v))) +
                (vf * vf) * (v * v) := by
                rw [sub_eq_add_neg (3 * _) (vf * _), sub_eq_add_neg _ (v * _),
                    add_assoc (3 * _) (-(vf * _)) (-(v * _)), ← neg_add, ← sub_eq_add_neg]
        have eB : (v - vf) * (vf * (v * vf) + vf * (vf * vf)) =
            (vf * vf) * (v * v) - (vf * vf) * (vf * vf) := by
          rw [mul_add, sub_mul, sub_mul]
          have u1 : v * (vf * (v * vf)) = (vf * vf) * (v * v) := by
            calc v * (vf * (v * vf))
              _ = (v * vf) * (v * vf) := (mul_assoc v vf (v * vf)).symm
              _ = (v * v) * (vf * vf) := mul_mul_mul_comm v vf v vf
              _ = (vf * vf) * (v * v) := mul_comm _ _
          have u2 : vf * (vf * (v * vf)) = v * (vf * (vf * vf)) := by
            calc vf * (vf * (v * vf))
              _ = (vf * vf) * (v * vf) := (mul_assoc vf vf (v * vf)).symm
              _ = ((vf * vf) * v) * vf := (mul_assoc (vf * vf) v vf).symm
              _ = (v * (vf * vf)) * vf := by rw [mul_comm (vf * vf) v]
              _ = v * ((vf * vf) * vf) := mul_assoc v (vf * vf) vf
              _ = v * (vf * (vf * vf)) := by rw [mul_assoc vf vf vf]
          have u3 : vf * (vf * (vf * vf)) = (vf * vf) * (vf * vf) := (mul_assoc vf vf (vf * vf)).symm
          rw [u1, u2, u3, sub_add_sub_cancel]
        have eC :
            (3 * ((v * v) * (v * v)) - 3 * ((vf * vf) * (vf * vf))) -
              4 * (vf * (v * (v * v) - vf * (vf * vf))) =
              (3 * ((v * v) * (v * v)) - 4 * (vf * (v * (v * v))) + (vf * vf) * (v * v)) -
              ((vf * vf) * (v * v) - (vf * vf) * (vf * vf)) := by
          have w1 : 4 * (vf * (v * (v * v) - vf * (vf * vf))) =
              4 * (vf * (v * (v * v))) - 4 * ((vf * vf) * (vf * vf)) := by
            rw [mul_sub vf, mul_sub 4, mul_assoc vf vf (vf * vf)]
          have w2 : (3 * ((v * v) * (v * v)) - 3 * ((vf * vf) * (vf * vf))) -
              (4 * (vf * (v * (v * v))) - 4 * ((vf * vf) * (vf * vf))) =
              (3 * ((v * v) * (v * v)) - 4 * (vf * (v * (v * v)))) + ((vf * vf) * (vf * vf)) := by
            let X4 := 3 * ((v * v) * (v * v))
            let Y4 := (vf * vf) * (vf * vf)
            let Z4 := 4 * (vf * (v * (v * v)))
            have h_vf4 : 4 * Y4 - 3 * Y4 = Y4 := by
              calc 4 * Y4 - 3 * Y4
                _ = (4 - 3) * Y4 := (sub_mul 4 3 Y4).symm
                _ = 1 * Y4 := by
                    have h43 : (4 : F) - 3 = 1 := by
                      show ((1 + 1) + (1 + 1)) - ((1 + 1) + 1) = 1
                      rw [← add_assoc (1 + 1) 1 1, add_comm ((1 + 1) + 1) 1,
                          add_sub_cancel 1 ((1 + 1) + 1)]
                    rw [h43]
                _ = Y4 := one_mul Y4
            show (X4 - 3 * Y4) - (Z4 - 4 * Y4) = (X4 - Z4) + Y4
            calc (X4 - 3 * Y4) - (Z4 - 4 * Y4)
              _ = (X4 + (-(3 * Y4))) + (4 * Y4 + (-Z4)) := by
                  rw [sub_eq_add_neg (X4 - 3 * Y4), neg_sub,
                      sub_eq_add_neg X4 (3 * Y4), sub_eq_add_neg (4 * Y4) Z4]
              _ = (X4 + (-Z4)) + (4 * Y4 + (-(3 * Y4))) := by
                  rw [add_comm (4 * Y4) (-Z4),
                      add_add_add_comm X4 (-(3 * Y4)) (-Z4) (4 * Y4),
                      add_comm (-(3 * Y4)) (4 * Y4)]
              _ = (X4 - Z4) + (4 * Y4 - 3 * Y4) := by
                  rw [← sub_eq_add_neg X4 Z4, ← sub_eq_add_neg (4 * Y4) (3 * Y4)]
              _ = (X4 - Z4) + Y4 := by rw [h_vf4]
          have w3 :
              (3 * ((v * v) * (v * v)) - 4 * (vf * (v * (v * v))) + (vf * vf) * (v * v)) -
                ((vf * vf) * (v * v) - (vf * vf) * (vf * vf)) =
                (3 * ((v * v) * (v * v)) - 4 * (vf * (v * (v * v)))) + ((vf * vf) * (vf * vf)) := by
            let X := 3 * ((v * v) * (v * v)) - 4 * (vf * (v * (v * v)))
            let Y := (vf * vf) * (v * v)
            let Z := (vf * vf) * (vf * vf)
            show (X + Y) - (Y - Z) = X + Z
            calc (X + Y) - (Y - Z)
              _ = (X + Y) + (Z - Y) := by rw [sub_eq_add_neg (X + Y), neg_sub]
              _ = (X + Z) + (Y - Y) := by
                  rw [sub_eq_add_neg Z Y, add_add_add_comm X Y Z (-Y), ← sub_eq_add_neg Y Y]
              _ = X + Z := by rw [sub_self, add_zero]
          rw [w1, w2, w3]
        rw [mul_sub (v - vf), eA, eB, ← eC]
      have h_rhs_fac :
          (v - vf) * (2 * (v * v) + (v + vf) * (v + vf)) =
            (3 * (v * sq v) - vf * sq v) - (vf * (v * vf) + vf * sq vf) := by
        unfold sq
        have h_sum_sq : 2 * (v * v) + (v + vf) * (v + vf) =
            (3 * (v * v) + 2 * (v * vf)) + vf * vf := by
          have hexp : (v + vf) * (v + vf) = (v * v + 2 * (v * vf)) + vf * vf := by
            calc (v + vf) * (v + vf)
              _ = (v * v + v * vf) + (v * vf + vf * vf) := by
                  rw [add_mul, mul_add, mul_add, mul_comm vf v]
              _ = ((v * v + v * vf) + v * vf) + vf * vf := (add_assoc _ (v * vf) (vf * vf)).symm
              _ = (v * v + (v * vf + v * vf)) + vf * vf := by rw [add_assoc (v * v) (v * vf) (v * vf)]
              _ = (v * v + 2 * (v * vf)) + vf * vf := by
                  have h2 : (2 : F) = 1 + 1 := rfl
                  rw [h2, add_mul, one_mul]
          have h21 : 2 * (v * v) + v * v = 3 * (v * v) := by
            calc 2 * (v * v) + v * v
              _ = 2 * (v * v) + 1 * (v * v) := by rw [one_mul]
              _ = 3 * (v * v) := by
                  rw [← add_mul]
                  rfl
          rw [hexp, ← add_assoc (2 * (v * v)) (v * v + _) (vf * vf),
              ← add_assoc (2 * (v * v)) (v * v) (2 * (v * vf)), h21]
        rw [h_sum_sq, mul_add, mul_add, sub_mul, sub_mul, sub_mul]
        -- Simplify `(3*v³ - 3*vf*v²) + (2*v²*vf - 2*vf²*v) + (v*vf² - vf³)`:
        have p1 : v * (3 * (v * v)) = 3 * (v * (v * v)) := by
          rw [← mul_assoc v 3 _, mul_comm v 3, mul_assoc 3 v _]
        have p2 : vf * (3 * (v * v)) = 2 * (v * (v * vf)) + vf * (v * v) := by
          have h321 : (3 : F) = 2 + 1 := rfl
          calc vf * (3 * (v * v))
            _ = (3 * vf) * (v * v) := by rw [← mul_assoc, mul_comm vf 3]
            _ = (2 * vf + 1 * vf) * (v * v) := by rw [h321, add_mul]
            _ = 2 * (vf * (v * v)) + vf * (v * v) := by rw [add_mul, one_mul, mul_assoc 2 vf _]
            _ = 2 * (v * (v * vf)) + vf * (v * v) := by
                have hv : vf * (v * v) = v * (v * vf) := by
                  rw [← mul_assoc vf v v, mul_comm vf v, mul_assoc v vf v, mul_comm vf v]
                rw [hv]
        have p3 : v * (2 * (v * vf)) = 2 * (v * (v * vf)) := by
          rw [← mul_assoc v 2 _, mul_comm v 2, mul_assoc 2 v _]
        have p4 : vf * (2 * (v * vf)) = v * (vf * vf) + vf * (v * vf) := by
          have h211 : (2 : F) = 1 + 1 := rfl
          rw [← mul_assoc vf 2 _, mul_comm vf 2, h211, add_mul, one_mul, add_mul,
              ← mul_assoc vf v vf, mul_comm vf v, mul_assoc v vf vf]
        rw [p1, p2, p3, p4]
        let A := 3 * (v * (v * v))
        let B := 2 * (v * (v * vf))
        let C := vf * (v * v)
        let D := v * (vf * vf)
        let E := vf * (v * vf)
        let G := vf * (vf * vf)
        show ((A - (B + C)) + (B - (D + E))) + (D - G) = (A - C) - (E + G)
        have sA : (A - (B + C)) + (B - (D + E)) = (A - C) - (D + E) := by
          calc (A - (B + C)) + (B - (D + E))
            _ = ((A - C) - B) + (B - (D + E)) := by
                have h_sub_sum : A - (B + C) = (A - C) - B := by
                  rw [add_comm B C, sub_eq_add_neg A (C + B), neg_add,
                      ← add_assoc A (-C) (-B), ← sub_eq_add_neg A C, ← sub_eq_add_neg]
                rw [h_sub_sum]
            _ = (A - C) - (D + E) := sub_add_sub_cancel (A - C) B (D + E)
        rw [sA]
        have sB : ((A - C) - (D + E)) + (D - G) = (A - C) - (E + G) := by
          calc ((A - C) - (D + E)) + (D - G)
            _ = (((A - C) - E) - D) + (D - G) := by
                have h_sub_sum : (A - C) - (D + E) = ((A - C) - E) - D := by
                  rw [add_comm D E, sub_eq_add_neg (A - C) (E + D), neg_add,
                      ← add_assoc (A - C) (-E) (-D), ← sub_eq_add_neg (A - C) E, ← sub_eq_add_neg]
                rw [h_sub_sum]
            _ = ((A - C) - E) - G := sub_add_sub_cancel ((A - C) - E) D G
            _ = (A - C) - (E + G) := by
                rw [sub_eq_add_neg ((A - C) - E) G, sub_eq_add_neg (A - C) E,
                    add_assoc (A - C) (-E) (-G), ← neg_add, ← sub_eq_add_neg]
        exact sB
      rw [h_lhs_fac, ← h_rhs_fac]
      unfold sq
      rw [mul_assoc (v - vf) (v - vf) _]
    -- Combine `C0` and `alpha` blocks in `4 * bregmanCubic`:
    have h_split :
        4 * (((C0 * sq v) / 2 + ((3 * alpha) * sq (sq v)) / 4 -
             ((C0 * sq vf) / 2 + ((3 * alpha) * sq (sq vf)) / 4)) -
             vf * ((C0 * v + alpha * (v * sq v)) - (C0 * vf + alpha * (vf * sq vf)))) =
        ((2 * (C0 * sq v) - 2 * (C0 * sq vf)) - 4 * (vf * (C0 * v - C0 * vf))) +
        alpha * ((3 * sq (sq v) - 3 * sq (sq vf)) - 4 * (vf * (v * sq v - vf * sq vf))) := by
      rw [mul_sub 4, ← sub_add_sub_comm ((C0 * sq v) / 2) _ _ _, mul_add 4,
          mul_sub 4, mul_sub 4, h_4half, h_4half, h_4quart, h_4quart,
          ← sub_add_sub_comm (C0 * v) _ _ _, mul_add vf, mul_add 4,
          ← sub_add_sub_comm (2 * (C0 * sq v) - 2 * (C0 * sq vf))]
      have ha_pull :
          ((3 * alpha) * sq (sq v) - (3 * alpha) * sq (sq vf)) -
            4 * (vf * (alpha * (v * sq v) - alpha * (vf * sq vf))) =
            alpha * ((3 * sq (sq v) - 3 * sq (sq vf)) - 4 * (vf * (v * sq v - vf * sq vf))) := by
        rw [mul_comm 3 alpha, mul_assoc alpha 3 (sq (sq v)),
            mul_assoc alpha 3 (sq (sq vf)), ← mul_sub alpha,
            ← mul_sub alpha (v * sq v) (vf * sq vf),
            ← mul_assoc vf alpha _, mul_comm vf alpha, mul_assoc alpha vf _,
            ← mul_assoc 4 alpha _, mul_comm 4 alpha, mul_assoc alpha 4 _,
            ← mul_sub alpha]
      rw [ha_pull]
    rw [h_split, h_c0_part, h_quartic_id]
  have h_vne : v - vf ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
  have h_t1 : (0 : F) < (2 * C0) * sq (v - vf) :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hC0) (sq_pos_of_ne_zero h_vne)
  have h_t2 : (0 : F) ≤ alpha * (sq (v - vf) * (2 * sq v + sq (v + vf))) :=
    mul_nonneg ha
      (mul_nonneg (sq_nonneg _)
        (add_nonneg (mul_nonneg (le_of_lt two_pos) (sq_nonneg v)) (sq_nonneg (v + vf))))
  have h4_pos : (0 : F) < 4 * bregmanCubic C0 alpha v vf := by
    rw [h4_breg]
    exact add_pos_of_pos_of_nonneg h_t1 h_t2
  have hm := OrderedField.mul_pos (inv_pos four_pos) h4_pos
  rw [← mul_assoc (inv 4) 4 _, inv_mul_cancel four_ne_zero, one_mul] at hm
  exact hm

/-- **Theorem 9.5 (`nonlinear_two_cap_bregman_gap_pos`)**:
    For TWO nonlinear ferroelectric capacitors `(C1, alpha1)` and `(C2, alpha2)` conserving total
    charge `q1(v1_0) + q2(v2_0) = q1(vf) + q2(vf)` at any equalized voltage `vf`, if `v1_0 ≠ vf`,
    then `(U1(v1_0) + U2(v2_0)) - (U1(vf) + U2(vf)) > 0` strictly! Thus nonlinear voltage
    equalization with `L = 0, R = 0, Q_diss = 0` is mathematically impossible! -/
theorem nonlinear_two_cap_bregman_gap_pos
    {C1 a1 C2 a2 v1_0 v2_0 vf : F}
    (hC1 : (0 : F) < C1) (ha1 : (0 : F) ≤ a1)
    (hC2 : (0 : F) < C2) (ha2 : (0 : F) ≤ a2)
    (h_charge : qCubic C1 a1 v1_0 + qCubic C2 a2 v2_0 = qCubic C1 a1 vf + qCubic C2 a2 vf)
    (h_neq : v1_0 ≠ vf) :
    (0 : F) < (uCubic C1 a1 v1_0 + uCubic C2 a2 v2_0) - (uCubic C1 a1 vf + uCubic C2 a2 vf) := by
  have h_qdiff_zero :
      (qCubic C1 a1 v1_0 - qCubic C1 a1 vf) + (qCubic C2 a2 v2_0 - qCubic C2 a2 vf) = 0 := by
    rw [sub_add_sub_comm, h_charge, sub_self]
  have h_sum_breg :
      (uCubic C1 a1 v1_0 + uCubic C2 a2 v2_0) - (uCubic C1 a1 vf + uCubic C2 a2 vf) =
        bregmanCubic C1 a1 v1_0 vf + bregmanCubic C2 a2 v2_0 vf := by
    unfold bregmanCubic
    let DU1 := uCubic C1 a1 v1_0 - uCubic C1 a1 vf
    let DU2 := uCubic C2 a2 v2_0 - uCubic C2 a2 vf
    let DQ1 := qCubic C1 a1 v1_0 - qCubic C1 a1 vf
    let DQ2 := qCubic C2 a2 v2_0 - qCubic C2 a2 vf
    show (uCubic C1 a1 v1_0 + uCubic C2 a2 v2_0) - (uCubic C1 a1 vf + uCubic C2 a2 vf) =
         (DU1 - vf * DQ1) + (DU2 - vf * DQ2)
    calc (uCubic C1 a1 v1_0 + uCubic C2 a2 v2_0) - (uCubic C1 a1 vf + uCubic C2 a2 vf)
      _ = (DU1 + DU2) - 0 := by rw [sub_zero, ← sub_add_sub_comm]
      _ = (DU1 + DU2) - vf * (DQ1 + DQ2) := by rw [h_qdiff_zero, mul_zero]
      _ = (DU1 + DU2) - (vf * DQ1 + vf * DQ2) := by rw [mul_add vf DQ1 DQ2]
      _ = (DU1 - vf * DQ1) + (DU2 - vf * DQ2) := (sub_add_sub_comm DU1 (vf * DQ1) DU2 (vf * DQ2)).symm
  have hb1 : (0 : F) < bregmanCubic C1 a1 v1_0 vf := bregmanCubic_pos hC1 ha1 h_neq
  have hb2 : (0 : F) ≤ bregmanCubic C2 a2 v2_0 vf := by
    cases OrderedField.lt_trichotomy v2_0 vf with
    | inl hlt =>
      have hne2 : v2_0 ≠ vf := fun h => OrderedField.lt_irrefl vf (h ▸ hlt)
      exact le_of_lt (bregmanCubic_pos hC2 ha2 hne2)
    | inr hrest =>
      cases hrest with
      | inl heq =>
        unfold bregmanCubic
        rw [heq, sub_self, sub_self, mul_zero, sub_zero]
        exact le_refl 0
      | inr hgt =>
        exact le_of_lt (bregmanCubic_pos hC2 ha2 (ne_of_gt hgt))
  rw [h_sum_breg]
  exact add_pos_of_pos_of_nonneg hb1 hb2

end NonlinearCapacitorModule
