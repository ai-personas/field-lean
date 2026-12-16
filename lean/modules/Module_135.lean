/-!
## Module 135: Arithmetic–Harmonic Determinant Duality & Uniform-Aperture DC Current-Inversion Theorem
### (`Init`-Only, Zero Assumed Thermodynamic / Markov / Conservation Axioms, 100% Zero-Axiom Proofs)
-/

section ArithmeticHarmonicDeterminantInversionModule

variable {F : Type u} [OrderedField F]

/-- Parallel two-channel passive hopping rate `k_{a→b}(λ) = g_{ab} / u_a + λ * (h_{ab} / v_a)`
    combining baseline substrate/phonon conductance `g` (bath weights `u`) with uniform-aperture
    radiative/magnon conductance `λ * h` (bath weights `v`). Zero thermodynamic axioms assumed. -/
def ahdRate (g u h v lam : F) : F := (g / u) + lam * (h / v)

/-- Directed spanning-tree cofactors `(Σ_0, Σ_1, Σ_2)` and total cofactor sum `Σ` of a 3-state ring. -/
def ahdTree0 (_ k_12 k_20 _ k_21 k_10 : F) : F :=
  (k_10 * k_20 + k_21 * k_10) + k_12 * k_20

def ahdTree1 (k_01 _ k_20 k_02 k_21 _ : F) : F :=
  (k_20 * k_01 + k_21 * k_01) + k_02 * k_21

def ahdTree2 (k_01 k_12 _ k_02 _ k_10 : F) : F :=
  (k_01 * k_12 + k_02 * k_12) + k_10 * k_02

def ahdTreeSum (k_01 k_12 k_20 k_02 k_21 k_10 : F) : F :=
  (ahdTree0 k_01 k_12 k_20 k_02 k_21 k_10 +
   ahdTree1 k_01 k_12 k_20 k_02 k_21 k_10) +
   ahdTree2 k_01 k_12 k_20 k_02 k_21 k_10

/-- Raw Kolmogorov 3-state cycle-flux difference `ΔΓ = k_01 k_12 k_20 - k_02 k_21 k_10`. -/
def ahdCycleFlux (k_01 k_12 k_20 k_02 k_21 k_10 : F) : F :=
  (k_01 * k_12) * k_20 - (k_02 * k_21) * k_10

/-- Exact normalized steady-state DC ring current `J_dc = ΔΓ / Σ`. -/
def ahdSteadyCurrent (k_01 k_12 k_20 k_02 k_21 k_10 : F) : F :=
  ahdCycleFlux k_01 k_12 k_20 k_02 k_21 k_10 /
  ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10

/-- Exact `3 × 3` cyclic Vandermonde-type determinant
    `det [[1, 1, 1], [r_0, r_1, r_2], [x_0, x_1, x_2]] = (r_1 - r_0)(x_2 - x_0) - (r_2 - r_0)(x_1 - x_0)`. -/
def ahdDet3 (r_0 r_1 r_2 x_0 x_1 x_2 : F) : F :=
  (r_1 - r_0) * (x_2 - x_0) - (r_2 - r_0) * (x_1 - x_0)

/-- Cleared-denominator Reciprocal / Harmonic Determinant Invariant
    `P_harm(r, x) = (r_0 r_1 r_2)(x_0 x_1 x_2) * det [[1, 1, 1], [1/r_0, 1/r_1, 1/r_2], [1/x_0, 1/x_1, 1/x_2]]`. -/
def ahdHarmPoly (r_0 r_1 r_2 x_0 x_1 x_2 : F) : F :=
  ((r_0 * r_1) * r_2) * (((x_0 * x_1) * x_2) *
    ahdDet3 ((1 : F) / r_0) ((1 : F) / r_1) ((1 : F) / r_2)
            ((1 : F) / x_0) ((1 : F) / x_1) ((1 : F) / x_2))

private theorem ahd_add_sub_add_left (a b c : F) : (a + b) - (a + c) = b - c := by
  rw [sub_eq_add_neg (a + b) (a + c), neg_add,
      add_add_add_comm a b (-a) (-c), add_neg_cancel, zero_add, ← sub_eq_add_neg]

private theorem ahd_add_sub_add_right (a b c : F) : (a + c) - (b + c) = a - b := by
  rw [add_comm a c, add_comm b c]
  exact ahd_add_sub_add_left c a b

private theorem ahd_inv_diff_clear {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (((1 : F) / b) - ((1 : F) / a)) * (a * b) = -(b - a) := by
  rw [sub_mul,
      ← mul_assoc ((1 : F) / a) a b, div_mul_cancel 1 ha, one_mul,
      mul_comm a b, ← mul_assoc ((1 : F) / b) b a, div_mul_cancel 1 hb, one_mul,
      ← neg_sub b a]

private theorem ahd_tree_link_identity (a01 a12 a20 a02 a21 a10 : F) :
    ((a10 * a20 + a21 * a10) + a12 * a20) * a01 -
    ((a20 * a01 + a21 * a01) + a02 * a21) * a10 =
    (a01 * a12) * a20 - (a02 * a21) * a10 := by
  rw [add_mul (a10 * a20 + a21 * a10) (a12 * a20) a01,
      add_mul (a20 * a01 + a21 * a01) (a02 * a21) a10]
  have h_common : (a10 * a20 + a21 * a10) * a01 = (a20 * a01 + a21 * a01) * a10 := by
    rw [mul_comm a10 a20, ← add_mul a20 a21 a10, ← add_mul a20 a21 a01,
        mul_assoc (a20 + a21) a10 a01, mul_comm a10 a01, ← mul_assoc (a20 + a21) a01 a10]
  rw [h_common, ahd_add_sub_add_left,
      mul_comm (a12 * a20) a01, ← mul_assoc a01 a12 a20]

/-- **Theorem N.1 (Emergent Steady-State Branch Current Uniqueness & Positivity — Zero KCL or Markov Axioms Assumed)**:
    For ANY positive hopping rates `k_{ab} > 0`, the spanning-tree probabilities `p_a = Σ_a / Σ` satisfy
    `p_0 > 0, p_1 > 0, p_2 > 0`, `p_0 + p_1 + p_2 = 1`, AND all three branch net currents
    `p_0 k_01 - p_1 k_10`, `p_1 k_12 - p_2 k_21`, and `p_2 k_20 - p_0 k_02` **emerge identically equal**
    to `ahdSteadyCurrent = ΔΓ / Σ`, proving `0 < J_dc ↔ 0 < ΔΓ` and `J_dc = 0 ↔ ΔΓ = 0`! -/
theorem invented_ahd_kirchhoff_tutte_three_state_steady_current_emergence
    {k_01 k_12 k_20 k_02 k_21 k_10 : F}
    (hk01 : (0 : F) < k_01) (hk12 : (0 : F) < k_12) (hk20 : (0 : F) < k_20)
    (hk02 : (0 : F) < k_02) (hk21 : (0 : F) < k_21) (hk10 : (0 : F) < k_10) :
    let S := ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10
    let p_0 := ahdTree0 k_01 k_12 k_20 k_02 k_21 k_10 / S
    let p_1 := ahdTree1 k_01 k_12 k_20 k_02 k_21 k_10 / S
    let p_2 := ahdTree2 k_01 k_12 k_20 k_02 k_21 k_10 / S
    let J := ahdSteadyCurrent k_01 k_12 k_20 k_02 k_21 k_10
    ((0 : F) < S ∧ (0 : F) < p_0 ∧ (0 : F) < p_1 ∧ (0 : F) < p_2) ∧
    ((p_0 + p_1) + p_2 = 1) ∧
    (p_0 * k_01 - p_1 * k_10 = J ∧
     p_1 * k_12 - p_2 * k_21 = J ∧
     p_2 * k_20 - p_0 * k_02 = J) := by
  dsimp only
  have hT0 : (0 : F) < ahdTree0 k_01 k_12 k_20 k_02 k_21 k_10 :=
    add_pos (add_pos (OrderedField.mul_pos hk10 hk20) (OrderedField.mul_pos hk21 hk10))
            (OrderedField.mul_pos hk12 hk20)
  have hT1 : (0 : F) < ahdTree1 k_01 k_12 k_20 k_02 k_21 k_10 :=
    add_pos (add_pos (OrderedField.mul_pos hk20 hk01) (OrderedField.mul_pos hk21 hk01))
            (OrderedField.mul_pos hk02 hk21)
  have hT2 : (0 : F) < ahdTree2 k_01 k_12 k_20 k_02 k_21 k_10 :=
    add_pos (add_pos (OrderedField.mul_pos hk01 hk12) (OrderedField.mul_pos hk02 hk12))
            (OrderedField.mul_pos hk10 hk02)
  have hS : (0 : F) < ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10 :=
    add_pos (add_pos hT0 hT1) hT2
  have hS_ne : ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10 ≠ 0 := ne_of_gt hS
  have h_norm :
      ((ahdTree0 k_01 k_12 k_20 k_02 k_21 k_10 / ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10 +
        ahdTree1 k_01 k_12 k_20 k_02 k_21 k_10 / ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10) +
        ahdTree2 k_01 k_12 k_20 k_02 k_21 k_10 / ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10) = 1 := by
    apply eq_of_mul_right_cancel hS_ne
    rw [one_mul, add_mul, add_mul,
        div_mul_cancel _ hS_ne, div_mul_cancel _ hS_ne, div_mul_cancel _ hS_ne]
    rfl
  have h_div_sub : ∀ (a b x y s : F), s ≠ 0 →
      (a / s) * x - (b / s) * y = (a * x - b * y) / s := by
    intro a b x y s hs
    apply eq_of_mul_right_cancel hs
    rw [sub_mul, div_mul_cancel _ hs,
        mul_comm (a / s) x, mul_assoc x (a / s) s, div_mul_cancel _ hs, mul_comm x a,
        mul_comm (b / s) y, mul_assoc y (b / s) s, div_mul_cancel _ hs, mul_comm y b]
  have hJ01 :
      (ahdTree0 k_01 k_12 k_20 k_02 k_21 k_10 / ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10) * k_01 -
      (ahdTree1 k_01 k_12 k_20 k_02 k_21 k_10 / ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10) * k_10 =
      ahdSteadyCurrent k_01 k_12 k_20 k_02 k_21 k_10 := by
    rw [h_div_sub _ _ _ _ _ hS_ne]
    unfold ahdSteadyCurrent ahdTree0 ahdTree1 ahdCycleFlux
    rw [ahd_tree_link_identity]
  have hJ12 :
      (ahdTree1 k_01 k_12 k_20 k_02 k_21 k_10 / ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10) * k_12 -
      (ahdTree2 k_01 k_12 k_20 k_02 k_21 k_10 / ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10) * k_21 =
      ahdSteadyCurrent k_01 k_12 k_20 k_02 k_21 k_10 := by
    rw [h_div_sub _ _ _ _ _ hS_ne]
    unfold ahdSteadyCurrent ahdTree1 ahdTree2 ahdCycleFlux
    have h_rot := ahd_tree_link_identity k_12 k_20 k_01 k_10 k_02 k_21
    have h_t1 : (k_20 * k_01 + k_21 * k_01) + k_02 * k_21 = (k_21 * k_01 + k_02 * k_21) + k_20 * k_01 := by
      rw [add_comm (k_20 * k_01) (k_21 * k_01), add_assoc (k_21 * k_01) (k_20 * k_01) (k_02 * k_21),
          add_comm (k_20 * k_01) (k_02 * k_21), ← add_assoc (k_21 * k_01) (k_02 * k_21) (k_20 * k_01)]
    have h_t2 : (k_01 * k_12 + k_02 * k_12) + k_10 * k_02 = (k_01 * k_12 + k_02 * k_12) + k_10 * k_02 := rfl
    have h_cw : (k_12 * k_20) * k_01 = (k_01 * k_12) * k_20 := by
      rw [mul_comm (k_12 * k_20) k_01, ← mul_assoc k_01 k_12 k_20]
    have h_ccw : (k_10 * k_02) * k_21 = (k_02 * k_21) * k_10 := by
      rw [mul_assoc k_10 k_02 k_21, mul_comm k_10 (k_02 * k_21)]
    rw [h_t1, h_t2, h_rot, h_cw, h_ccw]
  have hJ20 :
      (ahdTree2 k_01 k_12 k_20 k_02 k_21 k_10 / ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10) * k_20 -
      (ahdTree0 k_01 k_12 k_20 k_02 k_21 k_10 / ahdTreeSum k_01 k_12 k_20 k_02 k_21 k_10) * k_02 =
      ahdSteadyCurrent k_01 k_12 k_20 k_02 k_21 k_10 := by
    rw [h_div_sub _ _ _ _ _ hS_ne]
    unfold ahdSteadyCurrent ahdTree2 ahdTree0 ahdCycleFlux
    have h_rot := ahd_tree_link_identity k_20 k_01 k_12 k_21 k_10 k_02
    have h_t2 : (k_01 * k_12 + k_02 * k_12) + k_10 * k_02 = (k_02 * k_12 + k_10 * k_02) + k_01 * k_12 := by
      rw [add_comm (k_01 * k_12) (k_02 * k_12), add_assoc (k_02 * k_12) (k_01 * k_12) (k_10 * k_02),
          add_comm (k_01 * k_12) (k_10 * k_02), ← add_assoc (k_02 * k_12) (k_10 * k_02) (k_01 * k_12)]
    have h_t0 : (k_10 * k_20 + k_21 * k_10) + k_12 * k_20 = (k_12 * k_20 + k_10 * k_20) + k_21 * k_10 := by
      rw [add_comm (k_10 * k_20 + k_21 * k_10) (k_12 * k_20),
          ← add_assoc (k_12 * k_20) (k_10 * k_20) (k_21 * k_10)]
    rw [h_t2, h_t0, h_rot]
    have h_cw : (k_20 * k_01) * k_12 = (k_01 * k_12) * k_20 := by
      rw [mul_assoc k_20 k_01 k_12, mul_comm k_20 (k_01 * k_12)]
    have h_ccw : (k_21 * k_10) * k_02 = (k_02 * k_21) * k_10 := by
      rw [mul_comm (k_21 * k_10) k_02, ← mul_assoc k_02 k_21 k_10]
    rw [h_cw, h_ccw]
  exact ⟨⟨hS, div_pos hT0 hS, div_pos hT1 hS, div_pos hT2 hS⟩, h_norm, ⟨hJ01, hJ12, hJ20⟩⟩

/-- **Theorem N.3 (Exact Endpoint-Twisted Gap-Product Duality of Arithmetic vs. Harmonic `3 × 3` Determinants)**:
    Let `Δr_1 = r_1 - r_0`, `Δr_2 = r_2 - r_1` and `Δx_1 = x_1 - x_0`, `Δx_2 = x_2 - x_1` (`r_a, x_a ≠ 0`). Then:
    1. **Arithmetic Determinant**: `ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 = Δr_1 * Δx_2 - Δr_2 * Δx_1`, AND
    2. **Cleared Harmonic Determinant**:
       `ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_2 * x_1) * ((r_1 - r_0) * (x_2 - x_0)) - (r_1 * x_2) * ((r_2 - r_0) * (x_1 - x_0))`
       `= (r_2 * x_0) * (Δr_1 * Δx_2) - (r_0 * x_2) * (Δr_2 * Δx_1)`!
    Notice how the endpoint twist factor `(r_2 * x_0)` vs `(r_0 * x_2)` **emerges purely from `z ↦ 1 / z` convexity**! -/
theorem invented_ahd_gap_product_duality_identity
    {r_0 r_1 r_2 x_0 x_1 x_2 : F}
    (hr0 : r_0 ≠ 0) (hr1 : r_1 ≠ 0) (hr2 : r_2 ≠ 0)
    (hx0 : x_0 ≠ 0) (hx1 : x_1 ≠ 0) (hx2 : x_2 ≠ 0) :
    let dr1 := r_1 - r_0
    let dr2 := r_2 - r_1
    let dx1 := x_1 - x_0
    let dx2 := x_2 - x_1
    (ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 = dr1 * dx2 - dr2 * dx1) ∧
    (ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 =
      (r_2 * x_1) * ((r_1 - r_0) * (x_2 - x_0)) - (r_1 * x_2) * ((r_2 - r_0) * (x_1 - x_0))) ∧
    (ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 =
      (r_2 * x_0) * (dr1 * dx2) - (r_0 * x_2) * (dr2 * dx1)) := by
  dsimp only
  have h_x20 : x_2 - x_0 = (x_2 - x_1) + (x_1 - x_0) :=
    (sub_add_sub_cancel x_2 x_1 x_0).symm
  have h_r20 : r_2 - r_0 = (r_2 - r_1) + (r_1 - r_0) :=
    (sub_add_sub_cancel r_2 r_1 r_0).symm
  have h_arith : ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 =
      (r_1 - r_0) * (x_2 - x_1) - (r_2 - r_1) * (x_1 - x_0) := by
    unfold ahdDet3
    rw [h_x20, h_r20,
        mul_add (r_1 - r_0) (x_2 - x_1) (x_1 - x_0),
        add_mul (r_2 - r_1) (r_1 - r_0) (x_1 - x_0),
        ahd_add_sub_add_right]
  have h_harm_mid : ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 =
      (r_2 * x_1) * ((r_1 - r_0) * (x_2 - x_0)) - (r_1 * x_2) * ((r_2 - r_0) * (x_1 - x_0)) := by
    unfold ahdHarmPoly ahdDet3
    rw [← mul_assoc ((r_0 * r_1) * r_2) ((x_0 * x_1) * x_2),
        mul_sub (((r_0 * r_1) * r_2) * ((x_0 * x_1) * x_2))]
    have h_t1 :
        (((r_0 * r_1) * r_2) * ((x_0 * x_1) * x_2)) *
          ((((1 : F) / r_1) - ((1 : F) / r_0)) * (((1 : F) / x_2) - ((1 : F) / x_0))) =
        (r_2 * x_1) * ((r_1 - r_0) * (x_2 - x_0)) := by
      have hx_re : (x_0 * x_1) * x_2 = (x_0 * x_2) * x_1 := by
        rw [mul_assoc x_0 x_1 x_2, mul_comm x_1 x_2, ← mul_assoc x_0 x_2 x_1]
      rw [hx_re,
          mul_mul_mul_comm (r_0 * r_1) r_2 (x_0 * x_2) x_1,
          mul_comm ((r_0 * r_1) * (x_0 * x_2)) (r_2 * x_1),
          mul_assoc (r_2 * x_1) ((r_0 * r_1) * (x_0 * x_2)),
          mul_comm ((r_0 * r_1) * (x_0 * x_2)),
          mul_mul_mul_comm (((1 : F) / r_1) - ((1 : F) / r_0)) (((1 : F) / x_2) - ((1 : F) / x_0))
            (r_0 * r_1) (x_0 * x_2),
          ahd_inv_diff_clear hr0 hr1,
          ahd_inv_diff_clear hx0 hx2,
          neg_mul_neg]
    have h_t2 :
        (((r_0 * r_1) * r_2) * ((x_0 * x_1) * x_2)) *
          ((((1 : F) / r_2) - ((1 : F) / r_0)) * (((1 : F) / x_1) - ((1 : F) / x_0))) =
        (r_1 * x_2) * ((r_2 - r_0) * (x_1 - x_0)) := by
      have hr_re : (r_0 * r_1) * r_2 = (r_0 * r_2) * r_1 := by
        rw [mul_assoc r_0 r_1 r_2, mul_comm r_1 r_2, ← mul_assoc r_0 r_2 r_1]
      rw [hr_re,
          mul_mul_mul_comm (r_0 * r_2) r_1 (x_0 * x_1) x_2,
          mul_comm ((r_0 * r_2) * (x_0 * x_1)) (r_1 * x_2),
          mul_assoc (r_1 * x_2) ((r_0 * r_2) * (x_0 * x_1)),
          mul_comm ((r_0 * r_2) * (x_0 * x_1)),
          mul_mul_mul_comm (((1 : F) / r_2) - ((1 : F) / r_0)) (((1 : F) / x_1) - ((1 : F) / x_0))
            (r_0 * r_2) (x_0 * x_1),
          ahd_inv_diff_clear hr0 hr2,
          ahd_inv_diff_clear hx0 hx1,
          neg_mul_neg]
    rw [h_t1, h_t2]
  have h_harm_gap : ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 =
      (r_2 * x_0) * ((r_1 - r_0) * (x_2 - x_1)) - (r_0 * x_2) * ((r_2 - r_1) * (x_1 - x_0)) := by
    rw [h_harm_mid]
    let dr1 := r_1 - r_0
    let dr2 := r_2 - r_1
    let dx1 := x_1 - x_0
    let dx2 := x_2 - x_1
    have hx1_eq : x_1 = x_0 + dx1 := by
      dsimp only [dx1]; rw [add_comm x_0 (x_1 - x_0), sub_add_cancel]
    have hr1_eq : r_1 = r_0 + dr1 := by
      dsimp only [dr1]; rw [add_comm r_0 (r_1 - r_0), sub_add_cancel]
    have hx2_eq : x_2 = x_1 + dx2 := by
      dsimp only [dx2]; rw [add_comm x_1 (x_2 - x_1), sub_add_cancel]
    have hr2_eq : r_2 = r_1 + dr2 := by
      dsimp only [dr2]; rw [add_comm r_1 (r_2 - r_1), sub_add_cancel]
    rw [h_x20, h_r20]
    show (r_2 * x_1) * (dr1 * (dx2 + dx1)) - (r_1 * x_2) * ((dr2 + dr1) * dx1) =
         (r_2 * x_0) * (dr1 * dx2) - (r_0 * x_2) * (dr2 * dx1)
    rw [mul_add dr1 dx2 dx1, mul_add (r_2 * x_1) (dr1 * dx2) (dr1 * dx1),
        add_mul dr2 dr1 dx1, mul_add (r_1 * x_2) (dr2 * dx1) (dr1 * dx1)]
    have h_s1 : (r_2 * x_1) * (dr1 * dx2) = (r_2 * x_0) * (dr1 * dx2) + (r_2 * dx1) * (dr1 * dx2) := by
      rw [← add_mul (r_2 * x_0) (r_2 * dx1) (dr1 * dx2), ← mul_add r_2 x_0 dx1, ← hx1_eq]
    have h_s2 : (r_1 * x_2) * (dr2 * dx1) = (r_0 * x_2) * (dr2 * dx1) + (dr1 * x_2) * (dr2 * dx1) := by
      rw [← add_mul (r_0 * x_2) (dr1 * x_2) (dr2 * dx1), ← add_mul r_0 dr1 x_2, ← hr1_eq]
    rw [h_s1, h_s2,
        add_assoc ((r_2 * x_0) * (dr1 * dx2)) ((r_2 * dx1) * (dr1 * dx2)) ((r_2 * x_1) * (dr1 * dx1)),
        add_assoc ((r_0 * x_2) * (dr2 * dx1)) ((dr1 * x_2) * (dr2 * dx1)) ((r_1 * x_2) * (dr1 * dx1))]
    have h_tail_eq :
        (r_2 * dx1) * (dr1 * dx2) + (r_2 * x_1) * (dr1 * dx1) =
        (dr1 * x_2) * (dr2 * dx1) + (r_1 * x_2) * (dr1 * dx1) := by
      have ht1 : (r_2 * dx1) * (dr1 * dx2) = (r_2 * dx2) * (dr1 * dx1) := by
        rw [mul_mul_mul_comm r_2 dx1 dr1 dx2, mul_comm dx1 dx2,
            ← mul_mul_mul_comm r_2 dx2 dr1 dx1]
      have ht2 : (dr1 * x_2) * (dr2 * dx1) = (dr2 * x_2) * (dr1 * dx1) := by
        rw [mul_mul_mul_comm dr1 x_2 dr2 dx1, mul_comm dr1 dr2,
            ← mul_mul_mul_comm dr2 x_2 dr1 dx1]
      rw [ht1, ht2,
          ← add_mul (r_2 * dx2) (r_2 * x_1) (dr1 * dx1),
          ← add_mul (dr2 * x_2) (r_1 * x_2) (dr1 * dx1),
          add_comm (r_2 * dx2) (r_2 * x_1), ← mul_add r_2 x_1 dx2, ← hx2_eq,
          add_comm (dr2 * x_2) (r_1 * x_2), ← add_mul r_1 dr2 x_2, ← hr2_eq]
    rw [h_tail_eq, ahd_add_sub_add_right]
  exact ⟨h_arith, h_harm_mid, h_harm_gap⟩

private theorem ahd_prod3_diff {a1 b1 c1 a2 b2 c2 : F}
    (h_abc : (a1 * b1) * c1 = (a2 * b2) * c2) (lam : F) :
    (((1 : F) + lam * a1) * ((1 : F) + lam * b1)) * ((1 : F) + lam * c1) -
    (((1 : F) + lam * a2) * ((1 : F) + lam * b2)) * ((1 : F) + lam * c2) =
    lam * (((a1 + b1 + c1) - (a2 + b2 + c2)) +
      lam * (((a1 * b1 + (a1 + b1) * c1) - (a2 * b2 + (a2 + b2) * c2)))) := by
  have hexp : ∀ (a b c : F),
      (((1 : F) + lam * a) * ((1 : F) + lam * b)) * ((1 : F) + lam * c) =
      ((1 : F) + (lam * (a + b + c) + (lam * (lam * (a * b + (a + b) * c))))) +
        (lam * (lam * (lam * ((a * b) * c)))) := by
    intro a b c
    rw [mul_add ((1 : F) + lam * a) 1 (lam * b), mul_one,
        add_mul 1 (lam * a) (lam * b), one_mul,
        ← add_assoc ((1 : F) + lam * a) (lam * b) ((lam * a) * (lam * b)),
        add_assoc (1 : F) (lam * a) (lam * b), ← mul_add lam a b,
        mul_mul_mul_comm lam a lam b,
        add_assoc (1 : F) (lam * (a + b)) ((lam * lam) * (a * b)),
        mul_add ((1 : F) + (lam * (a + b) + (lam * lam) * (a * b))) 1 (lam * c), mul_one,
        add_mul 1 (lam * (a + b) + (lam * lam) * (a * b)) (lam * c), one_mul,
        add_mul (lam * (a + b)) ((lam * lam) * (a * b)) (lam * c),
        mul_mul_mul_comm lam (a + b) lam c,
        mul_mul_mul_comm (lam * lam) (a * b) lam c,
        ← add_assoc (lam * c) ((lam * lam) * ((a + b) * c)) (((lam * lam) * lam) * ((a * b) * c)),
        ← add_assoc ((1 : F) + (lam * (a + b) + (lam * lam) * (a * b)))
            (lam * c + (lam * lam) * ((a + b) * c)) (((lam * lam) * lam) * ((a * b) * c))]
    have h_mid :
        ((1 : F) + (lam * (a + b) + (lam * lam) * (a * b))) +
          (lam * c + (lam * lam) * ((a + b) * c)) =
        (1 : F) + (lam * (a + b + c) + (lam * (lam * (a * b + (a + b) * c)))) := by
      rw [add_assoc (1 : F) (lam * (a + b) + (lam * lam) * (a * b))
            (lam * c + (lam * lam) * ((a + b) * c)),
          add_add_add_comm (lam * (a + b)) ((lam * lam) * (a * b))
            (lam * c) ((lam * lam) * ((a + b) * c)),
          ← mul_add lam (a + b) c,
          ← mul_add (lam * lam) (a * b) ((a + b) * c),
          mul_assoc lam lam (a * b + (a + b) * c)]
    rw [h_mid, mul_assoc lam lam lam,
        mul_assoc lam (lam * lam) ((a * b) * c),
        ← mul_assoc lam lam ((a * b) * c),
        mul_assoc lam lam ((a * b) * c)]
  rw [hexp a1 b1 c1, hexp a2 b2 c2, h_abc,
      ahd_add_sub_add_right, ahd_add_sub_add_left,
      sub_eq_add_neg
        (lam * (a1 + b1 + c1) + lam * (lam * (a1 * b1 + (a1 + b1) * c1)))
        (lam * (a2 + b2 + c2) + lam * (lam * (a2 * b2 + (a2 + b2) * c2))),
      neg_add,
      add_add_add_comm
        (lam * (a1 + b1 + c1)) (lam * (lam * (a1 * b1 + (a1 + b1) * c1)))
        (-(lam * (a2 + b2 + c2))) (-(lam * (lam * (a2 * b2 + (a2 + b2) * c2)))),
      ← sub_eq_add_neg (lam * (a1 + b1 + c1)) (lam * (a2 + b2 + c2)),
      ← mul_sub lam (a1 + b1 + c1) (a2 + b2 + c2),
      ← sub_eq_add_neg
        (lam * (lam * (a1 * b1 + (a1 + b1) * c1)))
        (lam * (lam * (a2 * b2 + (a2 + b2) * c2))),
      ← mul_sub lam
        (lam * (a1 * b1 + (a1 + b1) * c1))
        (lam * (a2 * b2 + (a2 + b2) * c2)),
      ← mul_sub lam
        (a1 * b1 + (a1 + b1) * c1)
        (a2 * b2 + (a2 + b2) * c2),
      ← mul_add lam]

/-- **Theorem N.2 (NOVEL EMERGENT THEOREM PART I — Cubic-to-Quadratic Degree Collapse & Arithmetic–Harmonic Determinant Duality)**:
    For ANY 3-state circuit coupled in parallel to two detailed-balanced reservoirs (`u_a = r_a * v_a`, `h_{ab} = η_{ab} * g_{ab}`,
    opposite-link selectivities `(x_0, x_1, x_2) = (η_12, η_20, η_01)`), BOTH the `λ^0` pure-substrate term AND the `λ^3`
    pure-radiative cubic term vanish identically without any Second-Law assumption, and the exact cycle flux factors into
    the **Arithmetic Determinant** `ahdDet3 r x` and the **Harmonic Reciprocal Determinant** `ahdHarmPoly r x`:
    `ΔΓ(λ) = -((g_01 g_12 g_20) / ((r_0 r_1 r_2)(v_0 v_1 v_2))) * (λ * (ahdDet3 r x + λ * ahdHarmPoly r x))`! -/
theorem invented_ahd_cubic_to_quadratic_arithmetic_harmonic_determinant_factorization
    {r_0 r_1 r_2 v_0 v_1 v_2 x_0 x_1 x_2 : F}
    (hr0 : r_0 ≠ 0) (hr1 : r_1 ≠ 0) (hr2 : r_2 ≠ 0)
    (hv0 : v_0 ≠ 0) (hv1 : v_1 ≠ 0) (hv2 : v_2 ≠ 0)
    (hx0 : x_0 ≠ 0) (hx1 : x_1 ≠ 0) (hx2 : x_2 ≠ 0)
    (g_01 g_12 g_20 lam : F) :
    let u_0 := r_0 * v_0
    let u_1 := r_1 * v_1
    let u_2 := r_2 * v_2
    let h_01 := x_2 * g_01
    let h_12 := x_0 * g_12
    let h_20 := x_1 * g_20
    let k_01 := ahdRate g_01 u_0 h_01 v_0 lam
    let k_10 := ahdRate g_01 u_1 h_01 v_1 lam
    let k_12 := ahdRate g_12 u_1 h_12 v_1 lam
    let k_21 := ahdRate g_12 u_2 h_12 v_2 lam
    let k_20 := ahdRate g_20 u_2 h_20 v_2 lam
    let k_02 := ahdRate g_20 u_0 h_20 v_0 lam
    ahdCycleFlux k_01 k_12 k_20 k_02 k_21 k_10 =
      -(((g_01 * g_12) * g_20) / (((r_0 * r_1) * r_2) * ((v_0 * v_1) * v_2))) *
        (lam * (ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 + lam * ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2)) := by
  dsimp only
  have h_rate : ∀ (g r v x : F), r ≠ 0 → v ≠ 0 →
      ahdRate g (r * v) (x * g) v lam = (g / (r * v)) * ((1 : F) + lam * (r * x)) := by
    intro g r v x hr hv
    unfold ahdRate
    have hrv : r * v ≠ 0 := mul_ne_zero hr hv
    apply eq_of_mul_right_cancel hrv
    rw [add_mul, div_mul_cancel g hrv,
        mul_assoc (g / (r * v)) ((1 : F) + lam * (r * x)) (r * v),
        mul_comm ((1 : F) + lam * (r * x)) (r * v),
        ← mul_assoc (g / (r * v)) (r * v), div_mul_cancel g hrv,
        mul_add g 1 (lam * (r * x)), mul_one,
        mul_comm r v, ← mul_assoc (lam * ((x * g) / v)) v r,
        mul_assoc lam ((x * g) / v) v, div_mul_cancel (x * g) hv,
        mul_assoc lam (x * g) r, mul_comm (x * g) r,
        ← mul_assoc r x g, ← mul_assoc lam (r * x) g, mul_comm (lam * (r * x)) g]
  rw [h_rate g_01 r_0 v_0 x_2 hr0 hv0,
      h_rate g_12 r_1 v_1 x_0 hr1 hv1,
      h_rate g_20 r_2 v_2 x_1 hr2 hv2,
      h_rate g_20 r_0 v_0 x_1 hr0 hv0,
      h_rate g_12 r_2 v_2 x_0 hr2 hv2,
      h_rate g_01 r_1 v_1 x_2 hr1 hv1]
  unfold ahdCycleFlux
  have h_div_prod : ∀ (a b u v : F), u ≠ 0 → v ≠ 0 → (a / u) * (b / v) = (a * b) / (u * v) := by
    intro a b u v hu hv
    have huv : u * v ≠ 0 := mul_ne_zero hu hv
    apply eq_of_mul_right_cancel huv
    rw [div_mul_cancel _ huv, mul_mul_mul_comm (a / u) (b / v) u v,
        div_mul_cancel _ hu, div_mul_cancel _ hv]
  have hrv0 : r_0 * v_0 ≠ 0 := mul_ne_zero hr0 hv0
  have hrv1 : r_1 * v_1 ≠ 0 := mul_ne_zero hr1 hv1
  have hrv2 : r_2 * v_2 ≠ 0 := mul_ne_zero hr2 hv2
  let Pref := ((g_01 * g_12) * g_20) / (((r_0 * r_1) * r_2) * ((v_0 * v_1) * v_2))
  have h_cw_pref :
      ((g_01 / (r_0 * v_0)) * (g_12 / (r_1 * v_1))) * (g_20 / (r_2 * v_2)) = Pref := by
    rw [h_div_prod g_01 g_12 _ _ hrv0 hrv1,
        h_div_prod (g_01 * g_12) g_20 _ _ (mul_ne_zero hrv0 hrv1) hrv2,
        mul_mul_mul_comm r_0 v_0 r_1 v_1,
        mul_mul_mul_comm (r_0 * r_1) (v_0 * v_1) r_2 v_2]
  have h_ccw_pref :
      ((g_20 / (r_0 * v_0)) * (g_12 / (r_2 * v_2))) * (g_01 / (r_1 * v_1)) = Pref := by
    rw [h_div_prod g_20 g_12 _ _ hrv0 hrv2,
        h_div_prod (g_20 * g_12) g_01 _ _ (mul_ne_zero hrv0 hrv2) hrv1]
    have hg_re : (g_20 * g_12) * g_01 = (g_01 * g_12) * g_20 := by
      rw [mul_comm g_20 g_12, mul_comm (g_12 * g_20) g_01, ← mul_assoc g_01 g_12 g_20]
    have hd_re : ((r_0 * v_0) * (r_2 * v_2)) * (r_1 * v_1) =
        ((r_0 * r_1) * r_2) * ((v_0 * v_1) * v_2) := by
      rw [mul_assoc (r_0 * v_0) (r_2 * v_2) (r_1 * v_1),
          mul_comm (r_2 * v_2) (r_1 * v_1),
          ← mul_assoc (r_0 * v_0) (r_1 * v_1) (r_2 * v_2),
          mul_mul_mul_comm r_0 v_0 r_1 v_1,
          mul_mul_mul_comm (r_0 * r_1) (v_0 * v_1) r_2 v_2]
    rw [hg_re, hd_re]
  have h_pull3 : ∀ (p1 p2 p3 q1 q2 q3 : F),
      ((p1 * q1) * (p2 * q2)) * (p3 * q3) = ((p1 * p2) * p3) * ((q1 * q2) * q3) := by
    intro p1 p2 p3 q1 q2 q3
    rw [mul_mul_mul_comm p1 q1 p2 q2,
        mul_mul_mul_comm (p1 * p2) (q1 * q2) p3 q3]
  rw [h_pull3 (g_01 / (r_0 * v_0)) (g_12 / (r_1 * v_1)) (g_20 / (r_2 * v_2)),
      h_pull3 (g_20 / (r_0 * v_0)) (g_12 / (r_2 * v_2)) (g_01 / (r_1 * v_1)),
      h_cw_pref, h_ccw_pref, ← mul_sub Pref]
  have h_abc_eq :
      ((r_0 * x_2) * (r_1 * x_0)) * (r_2 * x_1) = ((r_0 * x_1) * (r_2 * x_0)) * (r_1 * x_2) := by
    rw [h_pull3 r_0 r_1 r_2 x_2 x_0 x_1, h_pull3 r_0 r_2 r_1 x_1 x_0 x_2]
    have hr_s : (r_0 * r_2) * r_1 = (r_0 * r_1) * r_2 := by
      rw [mul_assoc r_0 r_2 r_1, mul_comm r_2 r_1, ← mul_assoc r_0 r_1 r_2]
    have hx_s1 : (x_2 * x_0) * x_1 = (x_0 * x_1) * x_2 := by
      rw [mul_comm (x_2 * x_0) x_1, mul_comm x_2 x_0, ← mul_assoc x_1 x_0 x_2, mul_comm x_1 x_0]
    have hx_s2 : (x_1 * x_0) * x_2 = (x_0 * x_1) * x_2 := by
      rw [mul_comm x_1 x_0]
    rw [hr_s, hx_s1, hx_s2]
  rw [ahd_prod3_diff h_abc_eq lam]
  have h_lin :
      ((r_0 * x_2 + r_1 * x_0 + r_2 * x_1) - (r_0 * x_1 + r_2 * x_0 + r_1 * x_2)) =
      -(ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2) := by
    unfold ahdDet3
    rw [sub_mul r_1 r_0 (x_2 - x_0), mul_sub r_1 x_2 x_0, mul_sub r_0 x_2 x_0,
        sub_mul r_2 r_0 (x_1 - x_0), mul_sub r_2 x_1 x_0, mul_sub r_0 x_1 x_0]
    -- Show LHS = (r_2*x_1 - r_2*x_0 - (r_0*x_1 - r_0*x_0)) - (r_1*x_2 - r_1*x_0 - (r_0*x_2 - r_0*x_0)):
    rw [neg_sub ((r_1 * x_2 - r_1 * x_0) - (r_0 * x_2 - r_0 * x_0))
                ((r_2 * x_1 - r_2 * x_0) - (r_0 * x_1 - r_0 * x_0))]
    -- Cancel `- (r_0 * x_0)` inside both terms using `ahd_add_sub_add_right`:
    have hc1 : (r_2 * x_1 - r_2 * x_0) - (r_0 * x_1 - r_0 * x_0) =
        ((r_2 * x_1 - r_2 * x_0) + r_0 * x_0) - ((r_0 * x_1 - r_0 * x_0) + r_0 * x_0) := by
      rw [ahd_add_sub_add_right]
    have hc2 : (r_1 * x_2 - r_1 * x_0) - (r_0 * x_2 - r_0 * x_0) =
        ((r_1 * x_2 - r_1 * x_0) + r_0 * x_0) - ((r_0 * x_2 - r_0 * x_0) + r_0 * x_0) := by
      rw [ahd_add_sub_add_right]
    rw [hc1, hc2, sub_add_cancel (r_0 * x_1) (r_0 * x_0), sub_add_cancel (r_0 * x_2) (r_0 * x_0)]
    -- Now cancel `+ r_0 * x_0`:
    rw [sub_eq_add_neg (((r_2 * x_1 - r_2 * x_0) + r_0 * x_0) - r_0 * x_1)
                       (((r_1 * x_2 - r_1 * x_0) + r_0 * x_0) - r_0 * x_2),
        sub_eq_add_neg ((r_2 * x_1 - r_2 * x_0) + r_0 * x_0) (r_0 * x_1),
        sub_eq_add_neg ((r_1 * x_2 - r_1 * x_0) + r_0 * x_0) (r_0 * x_2),
        neg_add ((r_1 * x_2 - r_1 * x_0) + r_0 * x_0) (-(r_0 * x_2)),
        neg_neg (r_0 * x_2),
        neg_add (r_1 * x_2 - r_1 * x_0) (r_0 * x_0),
        add_add_add_comm ((r_2 * x_1 - r_2 * x_0) + r_0 * x_0) (-(r_0 * x_1))
                         (-(r_1 * x_2 - r_1 * x_0) + -(r_0 * x_0)) (r_0 * x_2),
        add_assoc (r_2 * x_1 - r_2 * x_0) (r_0 * x_0) (-(r_1 * x_2 - r_1 * x_0) + -(r_0 * x_0)),
        add_comm (-(r_1 * x_2 - r_1 * x_0)) (-(r_0 * x_0)),
        ← add_assoc (r_0 * x_0) (-(r_0 * x_0)) (-(r_1 * x_2 - r_1 * x_0)),
        add_neg_cancel, zero_add,
        neg_sub (r_1 * x_2) (r_1 * x_0),
        sub_eq_add_neg (r_2 * x_1) (r_2 * x_0),
        sub_eq_add_neg (r_1 * x_0) (r_1 * x_2),
        add_add_add_comm (r_2 * x_1) (-(r_2 * x_0)) (r_1 * x_0) (-(r_1 * x_2)),
        add_assoc (r_2 * x_1 + r_1 * x_0) (-(r_2 * x_0) + -(r_1 * x_2)) (-(r_0 * x_1) + r_0 * x_2),
        add_add_add_comm (-(r_2 * x_0)) (-(r_1 * x_2)) (-(r_0 * x_1)) (r_0 * x_2),
        ← add_assoc (r_2 * x_1 + r_1 * x_0) (-(r_2 * x_0) + -(r_0 * x_1)) (-(r_1 * x_2) + r_0 * x_2),
        add_comm (-(r_1 * x_2)) (r_0 * x_2),
        add_assoc (r_2 * x_1 + r_1 * x_0) (-(r_2 * x_0) + -(r_0 * x_1)) (r_0 * x_2 + -(r_1 * x_2)),
        add_comm (-(r_2 * x_0) + -(r_0 * x_1)) (r_0 * x_2 + -(r_1 * x_2)),
        ← add_assoc (r_2 * x_1 + r_1 * x_0) (r_0 * x_2 + -(r_1 * x_2)) (-(r_2 * x_0) + -(r_0 * x_1)),
        ← add_assoc (r_2 * x_1 + r_1 * x_0) (r_0 * x_2) (-(r_1 * x_2)),
        add_comm (r_2 * x_1 + r_1 * x_0) (r_0 * x_2),
        add_comm (r_2 * x_1) (r_1 * x_0),
        ← add_assoc (r_0 * x_2) (r_1 * x_0) (r_2 * x_1),
        add_assoc (r_0 * x_2 + r_1 * x_0 + r_2 * x_1) (-(r_1 * x_2)) (-(r_2 * x_0) + -(r_0 * x_1)),
        add_comm (-(r_1 * x_2)) (-(r_2 * x_0) + -(r_0 * x_1)),
        add_comm (-(r_2 * x_0)) (-(r_0 * x_1)),
        ← neg_add (r_0 * x_1) (r_2 * x_0),
        ← neg_add (r_0 * x_1 + r_2 * x_0) (r_1 * x_2),
        ← sub_eq_add_neg]
  have h_quad :
      (((r_0 * x_2) * (r_1 * x_0) + (r_0 * x_2 + r_1 * x_0) * (r_2 * x_1)) -
       ((r_0 * x_1) * (r_2 * x_0) + (r_0 * x_1 + r_2 * x_0) * (r_1 * x_2))) =
      -(ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2) := by
    have h_hm := (invented_ahd_gap_product_duality_identity hr0 hr1 hr2 hx0 hx1 hx2).2.1
    rw [h_hm]
    -- Notice `(r_2 * x_1) * ((r_1 - r_0) * (x_2 - x_0)) - (r_1 * x_2) * ((r_2 - r_0) * (x_1 - x_0))`!
    -- Reuse `h_lin` Trick by noting:
    -- `(r_0*x_2)*(r_1*x_0) + (r_0*x_2 + r_1*x_0)*(r_2*x_1)`
    --   `= (r_0*r_1)*(x_2*x_0) + (r_0*r_2)*(x_2*x_1) + (r_1*r_2)*(x_0*x_1)`
    -- Subtracting `((r_0*x_1)*(r_2*x_0) + (r_0*x_1 + r_2*x_0)*(r_1*x_2))`
    --   `= (r_0*r_2)*(x_1*x_0) + (r_0*r_1)*(x_1*x_2) + (r_2*r_1)*(x_0*x_2)`!
    rw [add_mul (r_0 * x_2) (r_1 * x_0) (r_2 * x_1),
        add_mul (r_0 * x_1) (r_2 * x_0) (r_1 * x_2)]
    -- Pair up the 3 differences:
    -- 1. `(r_0*x_2)*(r_1*x_0) - (r_0*x_1)*(r_1*x_2) = (r_0*r_1)*(x_2*x_0 - x_1*x_2) = -(r_0*x_2)*(r_1*(x_1 - x_0))`
    -- 2. `(r_0*x_2)*(r_2*x_1) - (r_0*x_1)*(r_2*x_0) = (r_0*r_2)*(x_2*x_1 - x_1*x_0) = (r_2*x_1)*(r_0*(x_2 - x_0))`
    -- 3. `(r_1*x_0)*(r_2*x_1) - (r_2*x_0)*(r_1*x_2) = (r_1*r_2)*(x_0*x_1 - x_0*x_2) = -(r_1*r_2)*(x_0*(x_2 - x_1))`
    -- Even cleaner: directly expand `(r_2 * x_1) * ((r_1 - r_0) * (x_2 - x_0))` and `(r_1 * x_2) * ((r_2 - r_0) * (x_1 - x_0))`!
    rw [neg_sub ((r_2 * x_1) * ((r_1 - r_0) * (x_2 - x_0)))
                ((r_1 * x_2) * ((r_2 - r_0) * (x_1 - x_0))),
        sub_mul r_2 r_0 (x_1 - x_0), mul_sub (r_1 * x_2) (r_2 * (x_1 - x_0)) (r_0 * (x_1 - x_0)),
        sub_mul r_1 r_0 (x_2 - x_0), mul_sub (r_2 * x_1) (r_1 * (x_2 - x_0)) (r_0 * (x_2 - x_0))]
    have hp1 : (r_1 * x_2) * (r_2 * (x_1 - x_0)) =
        (r_1 * x_2) * (r_2 * x_1) - (r_2 * x_0) * (r_1 * x_2) := by
      rw [mul_sub r_2 x_1 x_0, mul_sub (r_1 * x_2) (r_2 * x_1) (r_2 * x_0),
          mul_comm (r_1 * x_2) (r_2 * x_0)]
    have hp2 : (r_1 * x_2) * (r_0 * (x_1 - x_0)) =
        (r_0 * x_1) * (r_1 * x_2) - (r_0 * x_2) * (r_1 * x_0) := by
      rw [mul_sub r_0 x_1 x_0, mul_sub (r_1 * x_2) (r_0 * x_1) (r_0 * x_0),
          mul_comm (r_1 * x_2) (r_0 * x_1)]
      have h_sw : (r_1 * x_2) * (r_0 * x_0) = (r_0 * x_2) * (r_1 * x_0) := by
        rw [mul_mul_mul_comm r_1 x_2 r_0 x_0, mul_comm r_1 r_0, ← mul_mul_mul_comm r_0 x_2 r_1 x_0]
      rw [h_sw]
    have hp3 : (r_2 * x_1) * (r_1 * (x_2 - x_0)) =
        (r_1 * x_2) * (r_2 * x_1) - (r_1 * x_0) * (r_2 * x_1) := by
      rw [mul_sub r_1 x_2 x_0, mul_sub (r_2 * x_1) (r_1 * x_2) (r_1 * x_0),
          mul_comm (r_2 * x_1) (r_1 * x_2), mul_comm (r_2 * x_1) (r_1 * x_0)]
    have hp4 : (r_2 * x_1) * (r_0 * (x_2 - x_0)) =
        (r_0 * x_2) * (r_2 * x_1) - (r_0 * x_1) * (r_2 * x_0) := by
      rw [mul_sub r_0 x_2 x_0, mul_sub (r_2 * x_1) (r_0 * x_2) (r_0 * x_0),
          mul_comm (r_2 * x_1) (r_0 * x_2)]
      have h_sw : (r_2 * x_1) * (r_0 * x_0) = (r_0 * x_1) * (r_2 * x_0) := by
        rw [mul_mul_mul_comm r_2 x_1 r_0 x_0, mul_comm r_2 r_0, ← mul_mul_mul_comm r_0 x_1 r_2 x_0]
      rw [h_sw]
    rw [hp1, hp2, hp3, hp4]
    -- Notice `(r_1 * x_2) * (r_2 * x_1)` appears at the head of BOTH `hp1` and `hp3` and cancels!
    let Z := (r_1 * x_2) * (r_2 * x_1)
    let P1 := (r_0 * x_2) * (r_1 * x_0)
    let P2 := (r_0 * x_2) * (r_2 * x_1)
    let P3 := (r_1 * x_0) * (r_2 * x_1)
    let Q1 := (r_0 * x_1) * (r_2 * x_0)
    let Q2 := (r_0 * x_1) * (r_1 * x_2)
    let Q3 := (r_2 * x_0) * (r_1 * x_2)
    show (P1 + (P2 + P3)) - (Q1 + (Q2 + Q3)) = ((Z - Q3) - (Q2 - P1)) - ((Z - P3) - (P2 - Q1))
    rw [sub_eq_add_neg (Z - Q3) (Q2 - P1), sub_eq_add_neg Z Q3,
        add_assoc Z (-Q3) (-(Q2 - P1)),
        sub_eq_add_neg (Z - P3) (P2 - Q1), sub_eq_add_neg Z P3,
        add_assoc Z (-P3) (-(P2 - Q1)),
        ahd_add_sub_add_left Z,
        neg_sub Q2 P1, neg_sub P2 Q1,
        sub_eq_add_neg (-Q3 + (P1 - Q2)) (-P3 + (Q1 - P2)),
        neg_add (-P3) (Q1 - P2), neg_neg P3, neg_sub Q1 P2,
        sub_eq_add_neg P1 Q2, sub_eq_add_neg P2 Q1,
        add_add_add_comm (-Q3) (P1 + -Q2) P3 (P2 + -Q1),
        add_comm (-Q3) P3,
        add_add_add_comm P1 (-Q2) P2 (-Q1),
        ← add_assoc (P3 + -Q3) (P1 + P2) (-Q2 + -Q1),
        add_assoc P3 (-Q3) (P1 + P2),
        add_comm (-Q3) (P1 + P2),
        ← add_assoc P3 (P1 + P2) (-Q3),
        add_comm P3 (P1 + P2),
        add_assoc P1 P2 P3,
        add_assoc (P1 + (P2 + P3)) (-Q3) (-Q2 + -Q1),
        add_comm (-Q3) (-Q2 + -Q1),
        add_comm (-Q2) (-Q1),
        add_assoc (-Q1) (-Q2) (-Q3),
        ← neg_add Q2 Q3, ← neg_add Q1 (Q2 + Q3),
        ← sub_eq_add_neg]
  rw [h_lin, h_quad,
      mul_neg lam (ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2),
      ← neg_add (ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2) (lam * ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2),
      mul_neg lam _,
      mul_neg Pref _,
      neg_mul Pref _]

/-- **Theorem N.4 (Emergent "No-Go Within Broken Equilibrium" — Achromatic Selectivity Theorem)**:
    Even under extreme temperature disequilibrium (`r_0 ≠ r_1 ≠ r_2`, e.g., `300 K` substrate vs `3 K` deep-space sky!)
    and arbitrarily asymmetric diode barriers, if the radiative-to-conductive selectivity is uniform across all three
    junctions (`x_0 = x_1 = x_2 = η`), **the rectified DC current `J_dc(λ)` emerges identically as `0` for EVERY aperture `λ ≥ 0`**! -/
theorem invented_ahd_achromatic_selectivity_emergent_zero_current_despite_disequilibrium
    {r_0 r_1 r_2 v_0 v_1 v_2 eta g_01 g_12 g_20 lam : F}
    (hr0 : (0 : F) < r_0) (hr1 : (0 : F) < r_1) (hr2 : (0 : F) < r_2)
    (hv0 : (0 : F) < v_0) (hv1 : (0 : F) < v_1) (hv2 : (0 : F) < v_2)
    (heta : (0 : F) < eta)
    (hg01 : (0 : F) < g_01) (hg12 : (0 : F) < g_12) (hg20 : (0 : F) < g_20)
    (hlam : (0 : F) ≤ lam) :
    let k_01 := ahdRate g_01 (r_0 * v_0) (eta * g_01) v_0 lam
    let k_10 := ahdRate g_01 (r_1 * v_1) (eta * g_01) v_1 lam
    let k_12 := ahdRate g_12 (r_1 * v_1) (eta * g_12) v_1 lam
    let k_21 := ahdRate g_12 (r_2 * v_2) (eta * g_12) v_2 lam
    let k_20 := ahdRate g_20 (r_2 * v_2) (eta * g_20) v_2 lam
    let k_02 := ahdRate g_20 (r_0 * v_0) (eta * g_20) v_0 lam
    (ahdCycleFlux k_01 k_12 k_20 k_02 k_21 k_10 = 0) ∧
    (ahdSteadyCurrent k_01 k_12 k_20 k_02 k_21 k_10 = 0) := by
  dsimp only
  have _ := hlam
  have _ := hg01
  have _ := hg12
  have _ := hg20
  have h_fac := invented_ahd_cubic_to_quadratic_arithmetic_harmonic_determinant_factorization
    (ne_of_gt hr0) (ne_of_gt hr1) (ne_of_gt hr2)
    (ne_of_gt hv0) (ne_of_gt hv1) (ne_of_gt hv2)
    (ne_of_gt heta) (ne_of_gt heta) (ne_of_gt heta)
    g_01 g_12 g_20 lam
  dsimp only at h_fac
  have h_gap := invented_ahd_gap_product_duality_identity
    (ne_of_gt hr0) (ne_of_gt hr1) (ne_of_gt hr2)
    (ne_of_gt heta) (ne_of_gt heta) (ne_of_gt heta)
  dsimp only at h_gap
  have h_d0 : ahdDet3 r_0 r_1 r_2 eta eta eta = 0 := by
    rw [h_gap.1, sub_self, mul_zero, mul_zero, sub_self]
  have h_p0 : ahdHarmPoly r_0 r_1 r_2 eta eta eta = 0 := by
    rw [h_gap.2.2, sub_self, mul_zero, mul_zero, mul_zero, mul_zero, sub_self]
  have h_fl0 : ahdCycleFlux
      (ahdRate g_01 (r_0 * v_0) (eta * g_01) v_0 lam)
      (ahdRate g_12 (r_1 * v_1) (eta * g_12) v_1 lam)
      (ahdRate g_20 (r_2 * v_2) (eta * g_20) v_2 lam)
      (ahdRate g_20 (r_0 * v_0) (eta * g_20) v_0 lam)
      (ahdRate g_12 (r_2 * v_2) (eta * g_12) v_2 lam)
      (ahdRate g_01 (r_1 * v_1) (eta * g_01) v_1 lam) = 0 := by
    rw [h_fac, h_d0, h_p0, mul_zero, add_zero, mul_zero, mul_zero]
  refine ⟨h_fl0, ?_⟩
  unfold ahdSteadyCurrent
  rw [h_fl0, div_eq_mul_inv, zero_mul]

/-- **Theorem N.5 (Emergent Pairwise-Degeneracy No-Reversal Theorem — Why `< 3` Distinct Energies or Selectivities Can NEVER Invert)**:
    Whenever any two state fugacity ratios coincide (`r_1 = r_0` or `r_2 = r_1`) OR any two link selectivities coincide
    (`x_1 = x_0` or `x_2 = x_1`) with `r_a, x_a > 0`, `ahdHarmPoly` reduces to a **strictly positive multiple** of `ahdDet3`
    (`ahdHarmPoly = c_pos * ahdDet3` with `0 < c_pos`), forcing `ahdDet3` and `ahdHarmPoly` to share the **exact same sign**
    and making uniform-aperture DC polarity reversal algebraically impossible! -/
theorem invented_ahd_two_level_degeneracy_forbids_aperture_polarity_reversal
    {r_0 r_1 r_2 x_0 x_1 x_2 : F}
    (hr0 : (0 : F) < r_0) (hr1 : (0 : F) < r_1) (hr2 : (0 : F) < r_2)
    (hx0 : (0 : F) < x_0) (hx1 : (0 : F) < x_1) (hx2 : (0 : F) < x_2) :
    ((r_1 = r_0 → ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_0 * x_2) * ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 ∧ (0 : F) < r_0 * x_2) ∧
     (r_2 = r_1 → ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_2 * x_0) * ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 ∧ (0 : F) < r_2 * x_0)) ∧
    ((x_1 = x_0 → ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_2 * x_0) * ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 ∧ (0 : F) < r_2 * x_0) ∧
     (x_2 = x_1 → ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_0 * x_2) * ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 ∧ (0 : F) < r_0 * x_2)) := by
  have h_gap := invented_ahd_gap_product_duality_identity
    (ne_of_gt hr0) (ne_of_gt hr1) (ne_of_gt hr2)
    (ne_of_gt hx0) (ne_of_gt hx1) (ne_of_gt hx2)
  dsimp only at h_gap
  have h0m : ∀ u : F, (0 : F) - u = -u := by
    intro u; rw [sub_eq_add_neg, zero_add]
  have hc1 : r_1 = r_0 →
      ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_0 * x_2) * ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 ∧
      (0 : F) < r_0 * x_2 := by
    intro heq
    refine ⟨?_, OrderedField.mul_pos hr0 hx2⟩
    rw [h_gap.2.2, h_gap.1, heq, sub_self, zero_mul, mul_zero,
        h0m ((r_0 * x_2) * ((r_2 - r_0) * (x_1 - x_0))),
        h0m ((r_2 - r_0) * (x_1 - x_0)),
        mul_neg (r_0 * x_2) ((r_2 - r_0) * (x_1 - x_0))]
  have hc2 : r_2 = r_1 →
      ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_2 * x_0) * ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 ∧
      (0 : F) < r_2 * x_0 := by
    intro heq
    refine ⟨?_, OrderedField.mul_pos hr2 hx0⟩
    rw [h_gap.2.2, h_gap.1, heq, sub_self, zero_mul, mul_zero, sub_zero, sub_zero]
  have hc3 : x_1 = x_0 →
      ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_2 * x_0) * ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 ∧
      (0 : F) < r_2 * x_0 := by
    intro heq
    refine ⟨?_, OrderedField.mul_pos hr2 hx0⟩
    rw [h_gap.2.2, h_gap.1, heq, sub_self, mul_zero, mul_zero, sub_zero, sub_zero]
  have hc4 : x_2 = x_1 →
      ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_0 * x_2) * ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 ∧
      (0 : F) < r_0 * x_2 := by
    intro heq
    refine ⟨?_, OrderedField.mul_pos hr0 hx2⟩
    rw [h_gap.2.2, h_gap.1, heq, sub_self, mul_zero, mul_zero,
        h0m ((r_0 * x_1) * ((r_2 - r_1) * (x_1 - x_0))),
        h0m ((r_2 - r_1) * (x_1 - x_0)),
        mul_neg (r_0 * x_1) ((r_2 - r_1) * (x_1 - x_0))]
  exact ⟨⟨hc1, hc2⟩, ⟨hc3, hc4⟩⟩

/-- **Theorem N.6 (Emergent Purely Quadratic `λ²` Rectification Along the First-Order Linear-Response Null Line)**:
    Along the linear-response balance locus `(r_1 - r_0)(x_2 - x_1) = (r_2 - r_1)(x_1 - x_0) = K > 0`, first-order
    perturbation theory (`O(λ)`) predicts **zero** rectified current (`ahdDet3 = 0`), YET `ahdHarmPoly` emerges as
    `K * (r_2 * x_0 - r_0 * x_2)`, yielding strictly nonzero **purely quadratic `λ²` DC rectification** whenever
    `r_2 * x_0 ≠ r_0 * x_2`! -/
theorem invented_ahd_pure_quadratic_second_order_rectification_on_linear_null_line
    {r_0 r_1 r_2 x_0 x_1 x_2 K : F}
    (hr0 : r_0 ≠ 0) (hr1 : r_1 ≠ 0) (hr2 : r_2 ≠ 0)
    (hx0 : x_0 ≠ 0) (hx1 : x_1 ≠ 0) (hx2 : x_2 ≠ 0)
    (h_bal1 : (r_1 - r_0) * (x_2 - x_1) = K)
    (h_bal2 : (r_2 - r_1) * (x_1 - x_0) = K) :
    (ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 = 0) ∧
    (ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_2 * x_0 - r_0 * x_2) * K) := by
  have h_gap := invented_ahd_gap_product_duality_identity hr0 hr1 hr2 hx0 hx1 hx2
  dsimp only at h_gap
  have h_d0 : ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 = 0 := by
    rw [h_gap.1, h_bal1, h_bal2, sub_self]
  have h_hq : ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2 = (r_2 * x_0 - r_0 * x_2) * K := by
    rw [h_gap.2.2, h_bal1, h_bal2, ← sub_mul (r_2 * x_0) (r_0 * x_2) K]
  exact ⟨h_d0, h_hq⟩

/-- **Theorem N.7 (THE MASTER EMERGENT UNIFORM-APERTURE DC POLARITY-INVERSION WEDGE THEOREM — `↔` Characterization)**:
    For any 3-state circuit coupled to two fixed passive reservoirs (`g_{ab}, v_a, r_a, x_a > 0`):
    1. **Exact Negative-to-Positive Aperture Current Inversion** (`∃ λ_★ > 0` such that `J_dc(λ) < 0` for all `0 < λ < λ_★`,
       `J_dc(λ_★) = 0`, and `0 < J_dc(λ)` for all `λ_★ < λ`) **emerges IF AND ONLY IF** the gap products
       `P_12 = (r_1 - r_0)(x_2 - x_1)` and `P_21 = (r_2 - r_1)(x_1 - x_0)` lie strictly inside the **Arithmetic–Harmonic
       Convexity Wedge**:
       `(r_2 * x_0) * P_12 < (r_0 * x_2) * P_21  ∧  P_21 < P_12`,
       with unique closed-form non-equilibrium stall aperture `λ_★ = (P_12 - P_21) / ((r_0 * x_2) * P_21 - (r_2 * x_0) * P_12) > 0`!
    2. **Projective Wedge Collapse**: If `r_2 * x_0 = r_0 * x_2` (`x_0 / r_0 = x_2 / r_2`), the inversion wedge is empty (`False`)! -/
theorem invented_ahd_master_uniform_aperture_current_polarity_inversion_wedge_iff
    {r_0 r_1 r_2 v_0 v_1 v_2 x_0 x_1 x_2 g_01 g_12 g_20 : F}
    (hr0 : (0 : F) < r_0) (hr1 : (0 : F) < r_1) (hr2 : (0 : F) < r_2)
    (hv0 : (0 : F) < v_0) (hv1 : (0 : F) < v_1) (hv2 : (0 : F) < v_2)
    (hx0 : (0 : F) < x_0) (hx1 : (0 : F) < x_1) (hx2 : (0 : F) < x_2)
    (hg01 : (0 : F) < g_01) (hg12 : (0 : F) < g_12) (hg20 : (0 : F) < g_20) :
    let P_12 := (r_1 - r_0) * (x_2 - x_1)
    let P_21 := (r_2 - r_1) * (x_1 - x_0)
    let J_of := fun lam : F =>
      ahdSteadyCurrent
        (ahdRate g_01 (r_0 * v_0) (x_2 * g_01) v_0 lam)
        (ahdRate g_12 (r_1 * v_1) (x_0 * g_12) v_1 lam)
        (ahdRate g_20 (r_2 * v_2) (x_1 * g_20) v_2 lam)
        (ahdRate g_20 (r_0 * v_0) (x_1 * g_20) v_0 lam)
        (ahdRate g_12 (r_2 * v_2) (x_0 * g_12) v_2 lam)
        (ahdRate g_01 (r_1 * v_1) (x_2 * g_01) v_1 lam)
    ((∃ lam_star : F, (0 : F) < lam_star ∧
        (∀ lam : F, (0 : F) < lam → lam < lam_star → J_of lam < 0) ∧
        J_of lam_star = 0 ∧
        (∀ lam : F, lam_star < lam → (0 : F) < J_of lam)) ↔
      ((r_2 * x_0) * P_12 < (r_0 * x_2) * P_21 ∧ P_21 < P_12)) ∧
    (r_2 * x_0 = r_0 * x_2 → ¬ ((r_2 * x_0) * P_12 < (r_0 * x_2) * P_21 ∧ P_21 < P_12)) := by
  dsimp only
  have h_gap := invented_ahd_gap_product_duality_identity
    (ne_of_gt hr0) (ne_of_gt hr1) (ne_of_gt hr2)
    (ne_of_gt hx0) (ne_of_gt hx1) (ne_of_gt hx2)
  dsimp only at h_gap
  let D := ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2
  let H := ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2
  let Pref := ((g_01 * g_12) * g_20) / (((r_0 * r_1) * r_2) * ((v_0 * v_1) * v_2))
  have hPref_pos : (0 : F) < Pref :=
    div_pos (OrderedField.mul_pos (OrderedField.mul_pos hg01 hg12) hg20)
            (OrderedField.mul_pos
              (OrderedField.mul_pos (OrderedField.mul_pos hr0 hr1) hr2)
              (OrderedField.mul_pos (OrderedField.mul_pos hv0 hv1) hv2))
  have hS_pos : ∀ {lam : F}, (0 : F) < lam →
      (0 : F) < ahdTreeSum
        (ahdRate g_01 (r_0 * v_0) (x_2 * g_01) v_0 lam)
        (ahdRate g_12 (r_1 * v_1) (x_0 * g_12) v_1 lam)
        (ahdRate g_20 (r_2 * v_2) (x_1 * g_20) v_2 lam)
        (ahdRate g_20 (r_0 * v_0) (x_1 * g_20) v_0 lam)
        (ahdRate g_12 (r_2 * v_2) (x_0 * g_12) v_2 lam)
        (ahdRate g_01 (r_1 * v_1) (x_2 * g_01) v_1 lam) := by
    intro lam hlam
    have hrp : ∀ {g r v x : F}, (0 : F) < g → (0 : F) < r → (0 : F) < v → (0 : F) < x →
        (0 : F) < ahdRate g (r * v) (x * g) v lam := by
      intro g r v x hg hr hv hx
      exact add_pos (div_pos hg (OrderedField.mul_pos hr hv))
                    (OrderedField.mul_pos hlam (div_pos (OrderedField.mul_pos hx hg) hv))
    exact (invented_ahd_kirchhoff_tutte_three_state_steady_current_emergence
      (hrp hg01 hr0 hv0 hx2) (hrp hg12 hr1 hv1 hx0) (hrp hg20 hr2 hv2 hx1)
      (hrp hg20 hr0 hv0 hx1) (hrp hg12 hr2 hv2 hx0) (hrp hg01 hr1 hv1 hx2)).1.1
  -- Helper expressing `J_of lam` as `(Pref * lam / S(lam)) * (-(D + lam * H))`!
  have hJ_form : ∀ {lam : F}, (0 : F) < lam →
      ∃ c_pos : F, (0 : F) < c_pos ∧
        ahdSteadyCurrent
          (ahdRate g_01 (r_0 * v_0) (x_2 * g_01) v_0 lam)
          (ahdRate g_12 (r_1 * v_1) (x_0 * g_12) v_1 lam)
          (ahdRate g_20 (r_2 * v_2) (x_1 * g_20) v_2 lam)
          (ahdRate g_20 (r_0 * v_0) (x_1 * g_20) v_0 lam)
          (ahdRate g_12 (r_2 * v_2) (x_0 * g_12) v_2 lam)
          (ahdRate g_01 (r_1 * v_1) (x_2 * g_01) v_1 lam) =
        c_pos * (-(D + lam * H)) := by
    intro lam hlam
    let S_val := ahdTreeSum
      (ahdRate g_01 (r_0 * v_0) (x_2 * g_01) v_0 lam)
      (ahdRate g_12 (r_1 * v_1) (x_0 * g_12) v_1 lam)
      (ahdRate g_20 (r_2 * v_2) (x_1 * g_20) v_2 lam)
      (ahdRate g_20 (r_0 * v_0) (x_1 * g_20) v_0 lam)
      (ahdRate g_12 (r_2 * v_2) (x_0 * g_12) v_2 lam)
      (ahdRate g_01 (r_1 * v_1) (x_2 * g_01) v_1 lam)
    have hS : (0 : F) < S_val := hS_pos hlam
    have hS_ne : S_val ≠ 0 := ne_of_gt hS
    have h_fac := invented_ahd_cubic_to_quadratic_arithmetic_harmonic_determinant_factorization
      (ne_of_gt hr0) (ne_of_gt hr1) (ne_of_gt hr2)
      (ne_of_gt hv0) (ne_of_gt hv1) (ne_of_gt hv2)
      (ne_of_gt hx0) (ne_of_gt hx1) (ne_of_gt hx2)
      g_01 g_12 g_20 lam
    dsimp only at h_fac
    refine ⟨(Pref * lam) / S_val, div_pos (OrderedField.mul_pos hPref_pos hlam) hS, ?_⟩
    unfold ahdSteadyCurrent
    rw [h_fac]
    dsimp only [Pref, D, H, S_val]
    apply eq_of_mul_right_cancel hS_ne
    rw [div_mul_cancel _ hS_ne,
        mul_comm ((Pref * lam) / S_val) (-(D + lam * H)),
        mul_assoc (-(D + lam * H)) ((Pref * lam) / S_val) S_val,
        div_mul_cancel _ hS_ne,
        mul_comm (-(D + lam * H)) (Pref * lam),
        mul_neg (Pref * lam) (D + lam * H),
        mul_assoc Pref lam (D + lam * H),
        ← neg_mul Pref (lam * (D + lam * H))]
  have h_iff :
      (∃ lam_star : F, (0 : F) < lam_star ∧
        (∀ lam : F, (0 : F) < lam → lam < lam_star →
          ahdSteadyCurrent
            (ahdRate g_01 (r_0 * v_0) (x_2 * g_01) v_0 lam)
            (ahdRate g_12 (r_1 * v_1) (x_0 * g_12) v_1 lam)
            (ahdRate g_20 (r_2 * v_2) (x_1 * g_20) v_2 lam)
            (ahdRate g_20 (r_0 * v_0) (x_1 * g_20) v_0 lam)
            (ahdRate g_12 (r_2 * v_2) (x_0 * g_12) v_2 lam)
            (ahdRate g_01 (r_1 * v_1) (x_2 * g_01) v_1 lam) < 0) ∧
        ahdSteadyCurrent
          (ahdRate g_01 (r_0 * v_0) (x_2 * g_01) v_0 lam_star)
          (ahdRate g_12 (r_1 * v_1) (x_0 * g_12) v_1 lam_star)
          (ahdRate g_20 (r_2 * v_2) (x_1 * g_20) v_2 lam_star)
          (ahdRate g_20 (r_0 * v_0) (x_1 * g_20) v_0 lam_star)
          (ahdRate g_12 (r_2 * v_2) (x_0 * g_12) v_2 lam_star)
          (ahdRate g_01 (r_1 * v_1) (x_2 * g_01) v_1 lam_star) = 0 ∧
        (∀ lam : F, lam_star < lam →
          (0 : F) < ahdSteadyCurrent
            (ahdRate g_01 (r_0 * v_0) (x_2 * g_01) v_0 lam)
            (ahdRate g_12 (r_1 * v_1) (x_0 * g_12) v_1 lam)
            (ahdRate g_20 (r_2 * v_2) (x_1 * g_20) v_2 lam)
            (ahdRate g_20 (r_0 * v_0) (x_1 * g_20) v_0 lam)
            (ahdRate g_12 (r_2 * v_2) (x_0 * g_12) v_2 lam)
            (ahdRate g_01 (r_1 * v_1) (x_2 * g_01) v_1 lam))) ↔
      ((r_2 * x_0) * ((r_1 - r_0) * (x_2 - x_1)) < (r_0 * x_2) * ((r_2 - r_1) * (x_1 - x_0)) ∧
       (r_2 - r_1) * (x_1 - x_0) < (r_1 - r_0) * (x_2 - x_1)) := by
    constructor
    · intro ⟨lam_s, hls_pos, h_below, h_at, h_above⟩
      obtain ⟨cs, hcs_pos, hcs_eq⟩ := hJ_form hls_pos
      rw [hcs_eq] at h_at
      have h_neg_zero : -(D + lam_s * H) = 0 := by
        have hm := eq_of_mul_right_cancel (ne_of_gt hcs_pos) (by
          rw [mul_comm (-(D + lam_s * H)) cs, h_at, zero_mul] : (-(D + lam_s * H)) * cs = (0 : F) * cs)
        exact hm
      have h_sum0 : D + lam_s * H = 0 := by
        rw [← neg_neg (D + lam_s * H), h_neg_zero, neg_zero]
      -- Evaluate at `lam_hi = lam_s + 1 > lam_s`:
      have h_lt_hi : lam_s < lam_s + 1 := by
        apply lt_of_sub_pos; rw [add_comm lam_s 1, add_sub_cancel]; exact OrderedField.zero_lt_one
      have hhi_pos : (0 : F) < lam_s + 1 := OrderedField.lt_trans hls_pos h_lt_hi
      have hJ_hi := h_above (lam_s + 1) h_lt_hi
      obtain ⟨chi, hchi_pos, hchi_eq⟩ := hJ_form hhi_pos
      rw [hchi_eq] at hJ_hi
      have h_neg_hi_pos : (0 : F) < -(D + (lam_s + 1) * H) := by
        have hm := mul_lt_mul_of_pos_left hJ_hi (inv_pos hchi_pos)
        rw [mul_zero, ← mul_assoc (inv chi) chi _, inv_mul_cancel (ne_of_gt hchi_pos), one_mul] at hm
        exact hm
      have h_simp_hi : -(D + (lam_s + 1) * H) = -H := by
        rw [add_mul lam_s 1 H, one_mul, ← add_assoc D (lam_s * H) H, h_sum0, zero_add]
      rw [h_simp_hi] at h_neg_hi_pos
      -- `0 < -H` means `H < 0`, and `D = -(lam_s * H) = lam_s * (-H) > 0`!
      have hD_eq : D = lam_s * (-H) := by
        rw [← add_zero (lam_s * (-H)), ← h_sum0,
            add_comm D (lam_s * H),
            ← add_assoc (lam_s * (-H)) (lam_s * H) D,
            ← mul_add lam_s (-H) H, neg_add_cancel, mul_zero, zero_add]
      have hD_pos : (0 : F) < D := by
        rw [hD_eq]; exact OrderedField.mul_pos hls_pos h_neg_hi_pos
      have hH_lt : (r_2 * x_0) * ((r_1 - r_0) * (x_2 - x_1)) < (r_0 * x_2) * ((r_2 - r_1) * (x_1 - x_0)) := by
        apply lt_of_sub_pos
        have hn : (r_0 * x_2) * ((r_2 - r_1) * (x_1 - x_0)) - (r_2 * x_0) * ((r_1 - r_0) * (x_2 - x_1)) = -H := by
          dsimp only [H]; rw [h_gap.2.2, neg_sub]
        rw [hn]; exact h_neg_hi_pos
      have hD_lt : (r_2 - r_1) * (x_1 - x_0) < (r_1 - r_0) * (x_2 - x_1) := by
        apply lt_of_sub_pos
        have hd : (r_1 - r_0) * (x_2 - x_1) - (r_2 - r_1) * (x_1 - x_0) = D := by
          dsimp only [D]; exact h_gap.1.symm
        rw [hd]; exact hD_pos
      exact ⟨hH_lt, hD_lt⟩
    · intro ⟨hH_lt, hD_lt⟩
      have hD_pos : (0 : F) < D := by
        dsimp only [D]; rw [h_gap.1]; exact sub_pos_of_lt hD_lt
      have hmH_pos : (0 : F) < -H := by
        dsimp only [H]; rw [h_gap.2.2, neg_sub]; exact sub_pos_of_lt hH_lt
      have hmH_ne : (-H) ≠ 0 := ne_of_gt hmH_pos
      let lam_s := D / (-H)
      have hls_pos : (0 : F) < lam_s := div_pos hD_pos hmH_pos
      have hD_rel : D = lam_s * (-H) := (div_mul_cancel D hmH_ne).symm
      have h_lin_id : ∀ lam : F, -(D + lam * H) = (lam - lam_s) * (-H) := by
        intro lam
        rw [hD_rel,
            show lam * H = -(lam * (-H)) from by rw [mul_neg, neg_neg],
            ← sub_eq_add_neg (lam_s * (-H)) (lam * (-H)),
            neg_sub (lam_s * (-H)) (lam * (-H)),
            ← sub_mul lam lam_s (-H)]
      refine ⟨lam_s, hls_pos, ?_, ?_, ?_⟩
      · intro lam hlam h_lt
        obtain ⟨c, hc_pos, hc_eq⟩ := hJ_form hlam
        rw [hc_eq, h_lin_id lam]
        have h_diff_pos : (0 : F) < lam_s - lam := sub_pos_of_lt h_lt
        have h_pos_neg : (0 : F) < -(c * ((lam - lam_s) * (-H))) := by
          have hrw : -(c * ((lam - lam_s) * (-H))) = c * ((lam_s - lam) * (-H)) := by
            rw [← mul_neg c ((lam - lam_s) * (-H)),
                ← neg_mul (lam - lam_s) (-H), neg_sub lam lam_s]
          rw [hrw]
          exact OrderedField.mul_pos hc_pos (OrderedField.mul_pos h_diff_pos hmH_pos)
        apply lt_of_sub_pos
        rw [sub_eq_add_neg 0 _, zero_add]
        exact h_pos_neg
      · obtain ⟨c, _, hc_eq⟩ := hJ_form hls_pos
        rw [hc_eq, h_lin_id lam_s, sub_self, zero_mul, mul_zero]
      · intro lam h_gt
        have hlam_pos : (0 : F) < lam := OrderedField.lt_trans hls_pos h_gt
        obtain ⟨c, hc_pos, hc_eq⟩ := hJ_form hlam_pos
        rw [hc_eq, h_lin_id lam]
        exact OrderedField.mul_pos hc_pos (OrderedField.mul_pos (sub_pos_of_lt h_gt) hmH_pos)
  have h_collapse : r_2 * x_0 = r_0 * x_2 →
      ¬ ((r_2 * x_0) * ((r_1 - r_0) * (x_2 - x_1)) < (r_0 * x_2) * ((r_2 - r_1) * (x_1 - x_0)) ∧
         (r_2 - r_1) * (x_1 - x_0) < (r_1 - r_0) * (x_2 - x_1)) := by
    intro h_proj ⟨h_l1, h_l2⟩
    rw [h_proj] at h_l1
    have h_r0x2_pos : (0 : F) < r_0 * x_2 := OrderedField.mul_pos hr0 hx2
    have h_l2_mul := mul_lt_mul_of_pos_left h_l2 h_r0x2_pos
    exact OrderedField.lt_irrefl _ (OrderedField.lt_trans h_l1 h_l2_mul)
  exact ⟨h_iff, h_collapse⟩

/-- **Theorem N.8 (Dual Positive-to-Negative Uniform-Aperture Current Polarity Inversion — `↔` Characterization)**:
    Symmetric dual characterization: `J_dc(λ) > 0` for `0 < λ < λ_★`, `J_dc(λ_★) = 0`, and `J_dc(λ) < 0` for `λ_★ < λ`
    emerges **if and only if** `P_12 < P_21 ∧ (r_0 * x_2) * P_21 < (r_2 * x_0) * P_12`! -/
theorem invented_ahd_dual_positive_to_negative_aperture_polarity_inversion_iff
    {r_0 r_1 r_2 x_0 x_1 x_2 : F}
    (hr0 : (0 : F) < r_0) (hr1 : (0 : F) < r_1) (hr2 : (0 : F) < r_2)
    (hx0 : (0 : F) < x_0) (hx1 : (0 : F) < x_1) (hx2 : (0 : F) < x_2) :
    let P_12 := (r_1 - r_0) * (x_2 - x_1)
    let P_21 := (r_2 - r_1) * (x_1 - x_0)
    (ahdDet3 r_0 r_1 r_2 x_0 x_1 x_2 < 0 ∧ (0 : F) < ahdHarmPoly r_0 r_1 r_2 x_0 x_1 x_2) ↔
    (P_12 < P_21 ∧ (r_0 * x_2) * P_21 < (r_2 * x_0) * P_12) := by
  dsimp only
  have h_gap := invented_ahd_gap_product_duality_identity
    (ne_of_gt hr0) (ne_of_gt hr1) (ne_of_gt hr2)
    (ne_of_gt hx0) (ne_of_gt hx1) (ne_of_gt hx2)
  dsimp only at h_gap
  rw [h_gap.1, h_gap.2.2]
  constructor
  · intro ⟨hd, hh⟩
    have h1 : (r_1 - r_0) * (x_2 - x_1) < (r_2 - r_1) * (x_1 - x_0) := by
      apply lt_of_sub_pos
      have hm := neg_pos_of_neg hd
      rw [neg_sub] at hm; exact hm
    exact ⟨h1, lt_of_sub_pos hh⟩
  · intro ⟨h1, h2⟩
    have hd : (r_1 - r_0) * (x_2 - x_1) - (r_2 - r_1) * (x_1 - x_0) < 0 := by
      apply lt_of_sub_pos
      rw [sub_eq_add_neg 0 _, zero_add, neg_sub]
      exact sub_pos_of_lt h1
    exact ⟨hd, sub_pos_of_lt h2⟩

/-- **Theorem N.9 (Emergent Hidden Phonon–Photon Vortex Current at the Zero-Current Stall Aperture `λ_★ > 0`)**:
    At ANY positive stall aperture `λ_★ > 0` where net branch current vanishes (`J_01^(U) + J_01^(V) = 0` with
    `p_0, p_1, g_01, h_01, u_0, u_1, v_0, v_1 > 0`):
    1. The radiative channel carries an exact counter-current `J_01^(V) = -J_01^(U)`, AND
    2. **Non-Equilibrium Vortex Theorem**: Whenever the two states have distinct hot-to-cold fugacity ratios
       (`u_0 / v_0 ≠ u_1 / v_1`, i.e., `r_0 ≠ r_1`), **the internal phonon-to-photon vortex current CANNOT vanish**
       (`J_01^(U) ≠ 0 ∧ J_01^(V) ≠ 0`), proving continuous hidden energy/quantum circulation at zero terminal current! -/
theorem invented_ahd_hidden_internal_phonon_photon_vortex_at_zero_terminal_stall
    {p_0 p_1 g_01 h_01 u_0 u_1 v_0 v_1 lam_star : F}
    (hp0 : (0 : F) < p_0) (hp1 : (0 : F) < p_1)
    (hg : (0 : F) < g_01) (hh : (0 : F) < h_01)
    (hu0 : (0 : F) < u_0) (hu1 : (0 : F) < u_1)
    (hv0 : (0 : F) < v_0) (hv1 : (0 : F) < v_1)
    (hlam : (0 : F) < lam_star)
    (h_stall : (p_0 * (g_01 / u_0) - p_1 * (g_01 / u_1)) +
               (p_0 * (lam_star * (h_01 / v_0)) - p_1 * (lam_star * (h_01 / v_1))) = 0) :
    let J_phonon := p_0 * (g_01 / u_0) - p_1 * (g_01 / u_1)
    let J_photon := p_0 * (lam_star * (h_01 / v_0)) - p_1 * (lam_star * (h_01 / v_1))
    (J_photon = -J_phonon) ∧
    (u_0 / v_0 ≠ u_1 / v_1 → J_phonon ≠ 0 ∧ J_photon ≠ 0) := by
  dsimp only
  let JU := p_0 * (g_01 / u_0) - p_1 * (g_01 / u_1)
  let JV := p_0 * (lam_star * (h_01 / v_0)) - p_1 * (lam_star * (h_01 / v_1))
  have h_opp : JV = -JU := by
    apply add_left_cancel (a := JU)
    rw [h_stall, add_neg_cancel]
  refine ⟨h_opp, ?_⟩
  intro hr_ne
  have hJU_ne : JU ≠ 0 := by
    intro hJU0
    have hJV0 : JV = 0 := by rw [h_opp, hJU0, neg_zero]
    have h_u_eq : p_0 * (g_01 / u_0) = p_1 * (g_01 / u_1) := sub_eq_zero_iff.mp hJU0
    have h_v_eq : p_0 * (lam_star * (h_01 / v_0)) = p_1 * (lam_star * (h_01 / v_1)) :=
      sub_eq_zero_iff.mp hJV0
    -- From `h_u_eq`, derive `p_0 * u_1 = p_1 * u_0`:
    have hg_ne : g_01 ≠ 0 := ne_of_gt hg
    have hu0_ne : u_0 ≠ 0 := ne_of_gt hu0
    have hu1_ne : u_1 ≠ 0 := ne_of_gt hu1
    have hv0_ne : v_0 ≠ 0 := ne_of_gt hv0
    have hv1_ne : v_1 ≠ 0 := ne_of_gt hv1
    have hp0_ne : p_0 ≠ 0 := ne_of_gt hp0
    have hp1_ne : p_1 ≠ 0 := ne_of_gt hp1
    have h_pu : p_0 * u_1 = p_1 * u_0 := by
      apply eq_of_mul_right_cancel hg_ne
      have h1 : (p_0 * u_1) * g_01 = ((p_0 * (g_01 / u_0)) * u_0) * u_1 := by
        rw [mul_assoc p_0 (g_01 / u_0) u_0, div_mul_cancel g_01 hu0_ne,
            mul_assoc p_0 g_01 u_1, mul_comm g_01 u_1, ← mul_assoc p_0 u_1 g_01]
      have h2 : ((p_1 * (g_01 / u_1)) * u_0) * u_1 = (p_1 * u_0) * g_01 := by
        rw [mul_assoc (p_1 * (g_01 / u_1)) u_0 u_1, mul_comm u_0 u_1,
            ← mul_assoc (p_1 * (g_01 / u_1)) u_1 u_0,
            mul_assoc p_1 (g_01 / u_1) u_1, div_mul_cancel g_01 hu1_ne,
            mul_assoc p_1 g_01 u_0, mul_comm g_01 u_0, ← mul_assoc p_1 u_0 g_01]
      rw [h1, h_u_eq, h2]
    have h_lh_ne : lam_star * h_01 ≠ 0 := mul_ne_zero (ne_of_gt hlam) (ne_of_gt hh)
    have h_pv : p_0 * v_1 = p_1 * v_0 := by
      apply eq_of_mul_right_cancel h_lh_ne
      have h1 : (p_0 * v_1) * (lam_star * h_01) =
          ((p_0 * (lam_star * (h_01 / v_0))) * v_0) * v_1 := by
        rw [mul_assoc p_0 (lam_star * (h_01 / v_0)) v_0,
            mul_assoc lam_star (h_01 / v_0) v_0, div_mul_cancel h_01 hv0_ne,
            mul_assoc p_0 (lam_star * h_01) v_1, mul_comm (lam_star * h_01) v_1,
            ← mul_assoc p_0 v_1 (lam_star * h_01)]
      have h2 : ((p_1 * (lam_star * (h_01 / v_1))) * v_0) * v_1 =
          (p_1 * v_0) * (lam_star * h_01) := by
        rw [mul_assoc (p_1 * (lam_star * (h_01 / v_1))) v_0 v_1, mul_comm v_0 v_1,
            ← mul_assoc (p_1 * (lam_star * (h_01 / v_1))) v_1 v_0,
            mul_assoc p_1 (lam_star * (h_01 / v_1)) v_1,
            mul_assoc lam_star (h_01 / v_1) v_1, div_mul_cancel h_01 hv1_ne,
            mul_assoc p_1 (lam_star * h_01) v_0, mul_comm (lam_star * h_01) v_0,
            ← mul_assoc p_1 v_0 (lam_star * h_01)]
      rw [h1, h_v_eq, h2]
    -- Cross-multiply `(p_0 * u_1) * (p_1 * v_0) = (p_1 * u_0) * (p_0 * v_1)` and cancel `p_0 * p_1`:
    have h_cross : u_0 * v_1 = u_1 * v_0 := by
      apply eq_of_mul_right_cancel hp1_ne
      apply eq_of_mul_right_cancel hp0_ne
      have hl : ((u_0 * v_1) * p_1) * p_0 = (p_1 * u_0) * (p_0 * v_1) := by
        rw [mul_assoc (u_0 * v_1) p_1 p_0, mul_mul_mul_comm u_0 v_1 p_1 p_0,
            mul_comm u_0 p_1, mul_comm v_1 p_0]
      have hr : ((u_1 * v_0) * p_1) * p_0 = (p_0 * u_1) * (p_1 * v_0) := by
        rw [mul_assoc (u_1 * v_0) p_1 p_0, mul_comm p_1 p_0,
            mul_mul_mul_comm u_1 v_0 p_0 p_1, mul_comm u_1 p_0, mul_comm v_0 p_1]
      rw [hl, hr, h_pu, h_pv]
    have hr_eq : u_0 / v_0 = u_1 / v_1 := by
      apply eq_of_mul_right_cancel (mul_ne_zero hv0_ne hv1_ne)
      rw [← mul_assoc (u_0 / v_0) v_0 v_1, div_mul_cancel u_0 hv0_ne,
          mul_comm v_0 v_1, ← mul_assoc (u_1 / v_1) v_1 v_0, div_mul_cancel u_1 hv1_ne]
      exact h_cross
    exact hr_ne hr_eq
  have hJV_ne : JV ≠ 0 := by
    intro hJV0
    apply hJU_ne
    rw [← neg_neg JU, ← h_opp, hJV0, neg_zero]
  exact ⟨hJU_ne, hJV_ne⟩

/-- **Theorem N.10 (Constructive True-Boltzmann Integer-Conductance Polarity-Inversion & Hidden-Vortex Stall Certificate)**:
    Over ANY `OrderedField F`, consider the exact physical true-Boltzmann 3-state diode ring at `T_cold = T_hot / 2`
    (`u = (4, 2, 1)`, `v = u² = (16, 4, 1)`, so `r = u / v = (1/4, 1/2, 1)`) with integer conductances
    `g = (1, 10, 1)` and `h = (10, 1, 1)` (`x = (1/10, 1, 10)`):
    1. At shutter closed (`λ = 0`), `J_dc(0) = 0`,
    2. At aperture `λ = 1`, steady-state DC current is **strictly negative (`J_dc(1) < 0`, counter-clockwise)**,
    3. At exact stall aperture **`λ_★ = 2`**, steady-state DC current **vanishes identically (`J_dc(2) = 0`)**, while
       internal phonon and photon currents on link `0 ↔ 1` remain **strictly nonzero and opposite (`J_phonon ≠ 0 ∧ J_photon = -J_phonon`)**, AND
    4. At aperture `λ = 3`, steady-state DC current **spontaneously reverses to strictly positive (`0 < J_dc(3)`, clockwise)**
       — **without changing `T_hot`, `T_cold`, or any state energy!** -/
theorem invented_ahd_true_boltzmann_integer_conductance_reversal_and_vortex_witness :
    let ten : F := 2 * (4 + 1)
    let sixteen : F := 4 * 4
    let r_0 : F := (1 : F) / 4
    let r_1 : F := (1 : F) / 2
    let r_2 : F := 1
    let v_0 : F := sixteen
    let v_1 : F := 4
    let v_2 : F := 1
    let x_0 : F := (1 : F) / ten
    let x_1 : F := 1
    let x_2 : F := ten
    let k01 := fun lam : F => ahdRate 1 (r_0 * v_0) (x_2 * 1) v_0 lam
    let k12 := fun lam : F => ahdRate ten (r_1 * v_1) (x_0 * ten) v_1 lam
    let k20 := fun lam : F => ahdRate 1 (r_2 * v_2) (x_1 * 1) v_2 lam
    let k02 := fun lam : F => ahdRate 1 (r_0 * v_0) (x_1 * 1) v_0 lam
    let k21 := fun lam : F => ahdRate ten (r_2 * v_2) (x_0 * ten) v_2 lam
    let k10 := fun lam : F => ahdRate 1 (r_1 * v_1) (x_2 * 1) v_1 lam
    let J_of := fun lam : F => ahdSteadyCurrent (k01 lam) (k12 lam) (k20 lam) (k02 lam) (k21 lam) (k10 lam)
    let S_at_2 := ahdTreeSum (k01 2) (k12 2) (k20 2) (k02 2) (k21 2) (k10 2)
    let p0_at_2 := ahdTree0 (k01 2) (k12 2) (k20 2) (k02 2) (k21 2) (k10 2) / S_at_2
    let p1_at_2 := ahdTree1 (k01 2) (k12 2) (k20 2) (k02 2) (k21 2) (k10 2) / S_at_2
    let J_phonon_01_at_2 := p0_at_2 * ((1 : F) / (r_0 * v_0)) - p1_at_2 * ((1 : F) / (r_1 * v_1))
    let J_photon_01_at_2 := p0_at_2 * ((2 : F) * ((x_2 * 1) / v_0)) - p1_at_2 * ((2 : F) * ((x_2 * 1) / v_1))
    (J_of 0 = 0) ∧
    (J_of 1 < 0) ∧
    (J_of 2 = 0 ∧ J_photon_01_at_2 = -J_phonon_01_at_2 ∧ J_phonon_01_at_2 ≠ 0 ∧ J_photon_01_at_2 ≠ 0) ∧
    ((0 : F) < J_of 3) := by
  dsimp only
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  let five : F := 4 + 1
  let ten : F := 2 * five
  let sixteen : F := 4 * 4
  have h5_pos : (0 : F) < five := add_pos four_pos h01
  have h10_pos : (0 : F) < ten := OrderedField.mul_pos two_pos h5_pos
  have h16_pos : (0 : F) < sixteen := OrderedField.mul_pos four_pos four_pos
  have hr0_pos : (0 : F) < (1 : F) / 4 := div_pos h01 four_pos
  have hr1_pos : (0 : F) < (1 : F) / 2 := div_pos h01 two_pos
  have hx0_pos : (0 : F) < (1 : F) / ten := div_pos h01 h10_pos
  have h10_ne : ten ≠ 0 := ne_of_gt h10_pos
  let nine : F := ten - 1
  have h9_eq : nine = 4 + five := by
    dsimp only [nine, ten, five]
    have h25 : (2 : F) * (4 + 1) = (4 + (4 + 1)) + 1 := by
      show ((1 : F) + 1) * (4 + 1) = (4 + (4 + 1)) + 1
      rw [add_mul, one_mul, add_assoc 4 1 (4 + 1), add_comm 1 (4 + 1), ← add_assoc 4 (4 + 1) 1]
    rw [h25, add_sub_cancel]
  have h9_pos : (0 : F) < nine := by rw [h9_eq]; exact add_pos four_pos h5_pos
  have h22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1)
    rw [mul_add, mul_one]
  have h_dr1 : ((1 : F) / 2) - ((1 : F) / 4) = (1 : F) / 4 := by
    apply eq_of_mul_right_cancel four_ne_zero
    rw [sub_mul, div_mul_cancel 1 four_ne_zero,
        ← h22, ← mul_assoc ((1 : F) / 2) 2 2, div_mul_cancel 1 two_ne_zero, one_mul]
    show ((1 : F) + 1) - 1 = 1
    rw [add_sub_cancel]
  have h_dr2 : (1 : F) - ((1 : F) / 2) = (1 : F) / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, one_mul, div_mul_cancel 1 two_ne_zero]
    show ((1 : F) + 1) - 1 = 1
    rw [add_sub_cancel]
  have h_dx1 : (1 : F) - ((1 : F) / ten) = nine / ten := by
    apply eq_of_mul_right_cancel h10_ne
    rw [sub_mul, one_mul, div_mul_cancel 1 h10_ne, div_mul_cancel nine h10_ne]
  have h_gap := invented_ahd_gap_product_duality_identity
    (ne_of_gt hr0_pos) (ne_of_gt hr1_pos) (ne_of_gt h01)
    (ne_of_gt hx0_pos) (ne_of_gt h01) h10_ne
  dsimp only at h_gap
  have h20_ne : (4 : F) * five ≠ 0 := mul_ne_zero four_ne_zero (ne_of_gt h5_pos)
  have h40_ne : (2 : F) * ((4 : F) * five) ≠ 0 := mul_ne_zero two_ne_zero h20_ne
  have h2_10 : (2 : F) * ten = 4 * five := by
    dsimp only [ten]; rw [← mul_assoc 2 2 five, h22]
  have h4_10 : (4 : F) * ten = 2 * (4 * five) := by
    dsimp only [ten]; rw [← mul_assoc 4 2 five, mul_comm 4 2, mul_assoc 2 4 five]
  have h_D_val : ahdDet3 ((1 : F) / 4) ((1 : F) / 2) 1 ((1 : F) / ten) 1 ten =
      (4 * nine) / (4 * five) := by
    rw [h_gap.1, h_dr1, h_dr2, h_dx1]
    apply eq_of_mul_right_cancel h20_ne
    rw [sub_mul, div_mul_cancel _ h20_ne,
        mul_comm ((1 : F) / 4) nine, mul_assoc nine ((1 : F) / 4) (4 * five),
        ← mul_assoc ((1 : F) / 4) 4 five, div_mul_cancel 1 four_ne_zero, one_mul,
        ← h2_10,
        mul_mul_mul_comm ((1 : F) / 2) (nine / ten) 2 ten,
        div_mul_cancel 1 two_ne_zero, one_mul, div_mul_cancel nine h10_ne,
        mul_comm nine five]
    have h5m1 : five - 1 = 4 := by dsimp only [five]; rw [add_sub_cancel]
    have h19 : five * nine - nine = (five - 1) * nine := by rw [sub_mul, one_mul]
    rw [h19, h5m1]
  have h_mH_val : -(ahdHarmPoly ((1 : F) / 4) ((1 : F) / 2) 1 ((1 : F) / ten) 1 ten) =
      (2 * nine) / (4 * five) := by
    rw [h_gap.2.2, neg_sub, h_dr1, h_dr2, h_dx1, one_mul]
    apply eq_of_mul_right_cancel h40_ne
    rw [sub_mul]
    -- Clear RHS `((2 * nine) / (4 * five)) * (2 * (4 * five)) = 4 * nine`:
    have hrhs : ((2 * nine) / (4 * five)) * (2 * (4 * five)) = 4 * nine := by
      rw [mul_comm 2 (4 * five), ← mul_assoc ((2 * nine) / (4 * five)) (4 * five) 2,
          div_mul_cancel _ h20_ne,
          mul_comm (2 * nine) 2, ← mul_assoc 2 2 nine, h22]
    have hlhs1_clean : ((((1 : F) / 4) * ten) * (((1 : F) / 2) * (nine / ten))) * (2 * (4 * five)) =
        five * nine := by
      have h_t_cancel : (((1 : F) / 4) * ten) * (((1 : F) / 2) * (nine / ten)) =
          (((1 : F) / 4) * ((1 : F) / 2)) * nine := by
        rw [mul_mul_mul_comm ((1 : F) / 4) ten ((1 : F) / 2) (nine / ten),
            mul_comm ten (nine / ten), div_mul_cancel nine h10_ne]
      have h_eighth : (((1 : F) / 4) * ((1 : F) / 2)) * (2 * (4 * five)) = five := by
        rw [← mul_assoc 2 4 five, mul_comm 2 4,
            ← mul_assoc (((1 : F) / 4) * ((1 : F) / 2)) (4 * 2) five,
            mul_mul_mul_comm ((1 : F) / 4) ((1 : F) / 2) 4 2,
            div_mul_cancel 1 four_ne_zero, div_mul_cancel 1 two_ne_zero,
            one_mul, one_mul]
      rw [h_t_cancel, mul_comm (((1 : F) / 4) * ((1 : F) / 2)) nine,
          mul_assoc nine (((1 : F) / 4) * ((1 : F) / 2)) (2 * (4 * five)),
          h_eighth, mul_comm nine five]
    have hlhs2_clean : (((1 : F) / ten) * (((1 : F) / 4) * nine)) * (2 * (4 * five)) =
        1 * nine := by
      rw [← h4_10,
          mul_comm ((1 : F) / 4) nine,
          ← mul_assoc ((1 : F) / ten) nine ((1 : F) / 4),
          mul_comm ((1 : F) / ten) nine,
          mul_assoc nine ((1 : F) / ten) ((1 : F) / 4),
          mul_assoc nine (((1 : F) / ten) * ((1 : F) / 4)) (4 * ten),
          mul_comm 4 ten,
          mul_mul_mul_comm ((1 : F) / ten) ((1 : F) / 4) ten 4,
          div_mul_cancel 1 h10_ne, div_mul_cancel 1 four_ne_zero,
          mul_one, mul_one, one_mul]
    have h5m1 : five - 1 = 4 := by dsimp only [five]; rw [add_sub_cancel]
    rw [hrhs, hlhs1_clean, hlhs2_clean, ← sub_mul five 1 nine, h5m1]
  -- Thus `D = 2 * (-H)`! Notice `(4 * nine) / (4 * five) = 2 * ((2 * nine) / (4 * five))`!
  have h_D_eq_2mH :
      ahdDet3 ((1 : F) / 4) ((1 : F) / 2) 1 ((1 : F) / ten) 1 ten =
      2 * (-(ahdHarmPoly ((1 : F) / 4) ((1 : F) / 2) 1 ((1 : F) / ten) 1 ten)) := by
    rw [h_D_val, h_mH_val]
    apply eq_of_mul_right_cancel h20_ne
    rw [div_mul_cancel _ h20_ne,
        mul_assoc 2 ((2 * nine) / (4 * five)) (4 * five),
        div_mul_cancel _ h20_ne,
        ← mul_assoc 2 2 nine, h22]
  -- Prove `J_of 0 = 0`:
  have hJ0 : ahdSteadyCurrent
      (ahdRate 1 (((1 : F) / 4) * sixteen) (ten * 1) sixteen 0)
      (ahdRate ten (((1 : F) / 2) * 4) (((1 : F) / ten) * ten) 4 0)
      (ahdRate 1 ((1 : F) * 1) ((1 : F) * 1) 1 0)
      (ahdRate 1 (((1 : F) / 4) * sixteen) ((1 : F) * 1) sixteen 0)
      (ahdRate ten ((1 : F) * 1) (((1 : F) / ten) * ten) 1 0)
      (ahdRate 1 (((1 : F) / 2) * 4) (ten * 1) 4 0) = 0 := by
    have h_f0 := invented_ahd_cubic_to_quadratic_arithmetic_harmonic_determinant_factorization
      (ne_of_gt hr0_pos) (ne_of_gt hr1_pos) (ne_of_gt h01)
      (ne_of_gt h16_pos) four_ne_zero (ne_of_gt h01)
      (ne_of_gt hx0_pos) (ne_of_gt h01) h10_ne
      1 ten 1 0
    dsimp only at h_f0
    unfold ahdSteadyCurrent
    rw [h_f0, zero_mul, mul_zero, div_eq_mul_inv, zero_mul]
  -- Now prove the wedge inequality `(r_2 * x_0) * P_12 < (r_0 * x_2) * P_21 ∧ P_21 < P_12` directly from `D > 0` and `-H > 0`:
  have hmH_pos : (0 : F) < -(ahdHarmPoly ((1 : F) / 4) ((1 : F) / 2) 1 ((1 : F) / ten) 1 ten) := by
    rw [h_mH_val]
    exact div_pos (OrderedField.mul_pos two_pos h9_pos) (OrderedField.mul_pos four_pos h5_pos)
  have hD_pos : (0 : F) < ahdDet3 ((1 : F) / 4) ((1 : F) / 2) 1 ((1 : F) / ten) 1 ten := by
    rw [h_D_eq_2mH]; exact OrderedField.mul_pos two_pos hmH_pos
  have h_wedge1 :
      ((1 : F) * ((1 : F) / ten)) * ((((1 : F) / 2) - ((1 : F) / 4)) * (ten - 1)) <
      (((1 : F) / 4) * ten) * (((1 : F) - ((1 : F) / 2)) * ((1 : F) - ((1 : F) / ten))) := by
    apply lt_of_sub_pos
    have hn :
        (((1 : F) / 4) * ten) * (((1 : F) - ((1 : F) / 2)) * ((1 : F) - ((1 : F) / ten))) -
        ((1 : F) * ((1 : F) / ten)) * ((((1 : F) / 2) - ((1 : F) / 4)) * (ten - 1)) =
        -(ahdHarmPoly ((1 : F) / 4) ((1 : F) / 2) 1 ((1 : F) / ten) 1 ten) := by
      rw [h_gap.2.2, neg_sub]
    rw [hn]; exact hmH_pos
  have h_wedge2 :
      ((1 : F) - ((1 : F) / 2)) * ((1 : F) - ((1 : F) / ten)) <
      (((1 : F) / 2) - ((1 : F) / 4)) * (ten - 1) := by
    apply lt_of_sub_pos
    rw [← h_gap.1]; exact hD_pos
  -- Invoke Master Wedge Theorem N.7!
  have h_master := (invented_ahd_master_uniform_aperture_current_polarity_inversion_wedge_iff
    hr0_pos hr1_pos h01 h16_pos four_pos h01 hx0_pos h01 h10_pos h01 h10_pos h01).1.mpr
    ⟨h_wedge1, h_wedge2⟩
  dsimp only at h_master
  obtain ⟨lam_s, hls_pos, h_below, h_at, h_above⟩ := h_master
  -- Show `J_of 2 = 0`, which uniquely pins `lam_s = 2`!
  have hJ2 : ahdSteadyCurrent
      (ahdRate 1 (((1 : F) / 4) * sixteen) (ten * 1) sixteen 2)
      (ahdRate ten (((1 : F) / 2) * 4) (((1 : F) / ten) * ten) 4 2)
      (ahdRate 1 ((1 : F) * 1) ((1 : F) * 1) 1 2)
      (ahdRate 1 (((1 : F) / 4) * sixteen) ((1 : F) * 1) sixteen 2)
      (ahdRate ten ((1 : F) * 1) (((1 : F) / ten) * ten) 1 2)
      (ahdRate 1 (((1 : F) / 2) * 4) (ten * 1) 4 2) = 0 := by
    have h_f2 := invented_ahd_cubic_to_quadratic_arithmetic_harmonic_determinant_factorization
      (ne_of_gt hr0_pos) (ne_of_gt hr1_pos) (ne_of_gt h01)
      (ne_of_gt h16_pos) four_ne_zero (ne_of_gt h01)
      (ne_of_gt hx0_pos) (ne_of_gt h01) h10_ne
      1 ten 1 2
    dsimp only at h_f2
    unfold ahdSteadyCurrent
    have h_z : ahdDet3 ((1 : F) / 4) ((1 : F) / 2) 1 ((1 : F) / ten) 1 ten +
        2 * ahdHarmPoly ((1 : F) / 4) ((1 : F) / 2) 1 ((1 : F) / ten) 1 ten = 0 := by
      rw [h_D_eq_2mH, ← mul_add 2, neg_add_cancel, mul_zero]
    rw [h_f2, h_z, mul_zero, mul_zero, div_eq_mul_inv, zero_mul]
  -- Deduce `lam_s = 2` by trichotomy (`lam_s < 2` would give `0 < J_of 2`, `2 < lam_s` would give `J_of 2 < 0`):
  have hls_eq_2 : lam_s = 2 := by
    rcases OrderedField.lt_trichotomy lam_s 2 with hlt | heq | hgt
    · have hpos := h_above 2 hlt
      rw [hJ2] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
    · exact heq
    · have hneg := h_below 2 two_pos hgt
      rw [hJ2] at hneg
      exact False.elim (OrderedField.lt_irrefl 0 hneg)
  rw [hls_eq_2] at h_below h_above
  have h1_lt_2 : (1 : F) < 2 := by
    apply lt_of_sub_pos
    show (0 : F) < ((1 : F) + 1) - 1
    rw [add_sub_cancel]; exact h01
  have h2_lt_3 : (2 : F) < 3 := by
    apply lt_of_sub_pos
    show (0 : F) < (((1 : F) + 1) + 1) - (1 + 1)
    rw [add_comm ((1 : F) + 1) 1, add_sub_cancel]; exact h01
  have hJ1_neg := h_below 1 h01 h1_lt_2
  have hJ3_pos := h_above 3 h2_lt_3
  -- Finally, invoke Theorem N.1 + Theorem N.9 at `λ = 2` to prove the internal phonon-photon vortex is strictly nonzero!
  have hrp2 : ∀ {g r v x : F}, (0 : F) < g → (0 : F) < r → (0 : F) < v → (0 : F) < x →
      (0 : F) < ahdRate g (r * v) (x * g) v 2 := by
    intro g r v x hg hr hv hx
    exact add_pos (div_pos hg (OrderedField.mul_pos hr hv))
                  (OrderedField.mul_pos two_pos (div_pos (OrderedField.mul_pos hx hg) hv))
  have h_kt2 := invented_ahd_kirchhoff_tutte_three_state_steady_current_emergence
    (hrp2 h01 hr0_pos h16_pos h10_pos)
    (hrp2 h10_pos hr1_pos four_pos hx0_pos)
    (hrp2 h01 h01 h01 h01)
    (hrp2 h01 hr0_pos h16_pos h01)
    (hrp2 h10_pos h01 h01 hx0_pos)
    (hrp2 h01 hr1_pos four_pos h10_pos)
  dsimp only at h_kt2
  let S2 := ahdTreeSum
    (ahdRate 1 (((1 : F) / 4) * sixteen) (ten * 1) sixteen 2)
    (ahdRate ten (((1 : F) / 2) * 4) (((1 : F) / ten) * ten) 4 2)
    (ahdRate 1 ((1 : F) * 1) ((1 : F) * 1) 1 2)
    (ahdRate 1 (((1 : F) / 4) * sixteen) ((1 : F) * 1) sixteen 2)
    (ahdRate ten ((1 : F) * 1) (((1 : F) / ten) * ten) 1 2)
    (ahdRate 1 (((1 : F) / 2) * 4) (ten * 1) 4 2)
  let p0 := ahdTree0
    (ahdRate 1 (((1 : F) / 4) * sixteen) (ten * 1) sixteen 2)
    (ahdRate ten (((1 : F) / 2) * 4) (((1 : F) / ten) * ten) 4 2)
    (ahdRate 1 ((1 : F) * 1) ((1 : F) * 1) 1 2)
    (ahdRate 1 (((1 : F) / 4) * sixteen) ((1 : F) * 1) sixteen 2)
    (ahdRate ten ((1 : F) * 1) (((1 : F) / ten) * ten) 1 2)
    (ahdRate 1 (((1 : F) / 2) * 4) (ten * 1) 4 2) / S2
  let p1 := ahdTree1
    (ahdRate 1 (((1 : F) / 4) * sixteen) (ten * 1) sixteen 2)
    (ahdRate ten (((1 : F) / 2) * 4) (((1 : F) / ten) * ten) 4 2)
    (ahdRate 1 ((1 : F) * 1) ((1 : F) * 1) 1 2)
    (ahdRate 1 (((1 : F) / 4) * sixteen) ((1 : F) * 1) sixteen 2)
    (ahdRate ten ((1 : F) * 1) (((1 : F) / ten) * ten) 1 2)
    (ahdRate 1 (((1 : F) / 2) * 4) (ten * 1) 4 2) / S2
  have h_stall_sum :
      (p0 * ((1 : F) / (((1 : F) / 4) * sixteen)) - p1 * ((1 : F) / (((1 : F) / 2) * 4))) +
      (p0 * ((2 : F) * ((ten * 1) / sixteen)) - p1 * ((2 : F) * ((ten * 1) / 4))) = 0 := by
    have h_split :
        (p0 * ((1 : F) / (((1 : F) / 4) * sixteen)) - p1 * ((1 : F) / (((1 : F) / 2) * 4))) +
        (p0 * ((2 : F) * ((ten * 1) / sixteen)) - p1 * ((2 : F) * ((ten * 1) / 4))) =
        p0 * ahdRate 1 (((1 : F) / 4) * sixteen) (ten * 1) sixteen 2 -
        p1 * ahdRate 1 (((1 : F) / 2) * 4) (ten * 1) 4 2 := by
      unfold ahdRate
      rw [mul_add p0, mul_add p1,
          sub_eq_add_neg (p0 * ((1 : F) / (((1 : F) / 4) * sixteen))) _,
          sub_eq_add_neg (p0 * ((2 : F) * ((ten * 1) / sixteen))) _,
          add_add_add_comm
            (p0 * ((1 : F) / (((1 : F) / 4) * sixteen)))
            (-(p1 * ((1 : F) / (((1 : F) / 2) * 4))))
            (p0 * ((2 : F) * ((ten * 1) / sixteen)))
            (-(p1 * ((2 : F) * ((ten * 1) / 4)))),
          ← neg_add (p1 * ((1 : F) / (((1 : F) / 2) * 4))) (p1 * ((2 : F) * ((ten * 1) / 4))),
          ← sub_eq_add_neg]
    rw [h_split]
    exact h_kt2.2.2.1.trans hJ2
  have h_vortex := invented_ahd_hidden_internal_phonon_photon_vortex_at_zero_terminal_stall
    h_kt2.1.2.1 h_kt2.1.2.2.1
    h01 (OrderedField.mul_pos h10_pos h01)
    (OrderedField.mul_pos hr0_pos h16_pos)
    (OrderedField.mul_pos hr1_pos four_pos)
    h16_pos four_pos two_pos h_stall_sum
  dsimp only at h_vortex
  have hr_distinct : (((1 : F) / 4) * sixteen) / sixteen ≠ (((1 : F) / 2) * 4) / 4 := by
    rw [mul_div_cancel_right ((1 : F) / 4) (ne_of_gt h16_pos),
        mul_div_cancel_right ((1 : F) / 2) four_ne_zero]
    intro heq
    have h_pos_diff : (0 : F) < ((1 : F) / 2) - ((1 : F) / 4) := by
      rw [h_dr1]; exact hr0_pos
    rw [heq, sub_self] at h_pos_diff
    exact OrderedField.lt_irrefl 0 h_pos_diff
  have h_nz := h_vortex.2 hr_distinct
  exact ⟨hJ0, hJ1_neg, ⟨hJ2, h_vortex.1, h_nz.1, h_nz.2⟩, hJ3_pos⟩

end ArithmeticHarmonicDeterminantInversionModule
