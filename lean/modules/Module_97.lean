/-! ## Module 97: Electrical Braess & Cohen–Horowitz Topological Paradoxes (Cutting a Wire Drops Voltage Loss & Boosts Target Current!), Wheatstone Bridge Cross-Ratio Nullity, & Kelvin 4-Wire Topological Lead Cancellation (`Init`-Only, Zero `Classical.choice`) -/

section CohenBraessElectricalTopologicalParadoxAndWheatstoneNullityModule

variable {F : Type u} [OrderedField F]

/-! ### Part I: Ordered-Field Rational & Monotonicity Infrastructure (`m97_...`) -/

/-- Cancellation of a shared interior summand across differences: `(x + y) - (y + z) = x - z`. -/
theorem m97_add_sub_add_cancel (x y z : F) : (x + y) - (y + z) = x - z := by
  rw [add_comm y z, ← sub_add_sub_comm x z y y, sub_self, add_zero]

/-- Non-negativity of a quotient `a / b` when `0 ≤ a` and `0 < b`. -/
theorem m97_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]; exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Common-denominator subtraction of fractions: `a / b - c / d = (a * d - c * b) / (b * d)`. -/
theorem m97_div_sub_div {a c b d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply eq_of_mul_right_cancel hbd
  calc (a / b - c / d) * (b * d)
    _ = ((a / b) * b) * d - ((c / d) * d) * b := by
        rw [sub_mul, ← mul_assoc (a / b) b d, mul_comm b d, ← mul_assoc (c / d) d b]
    _ = a * d - c * b := by rw [div_mul_cancel a hb, div_mul_cancel c hd]
    _ = ((a * d - c * b) / (b * d)) * (b * d) := (div_mul_cancel _ hbd).symm

/-- Strict division monotonicity in the numerator for positive denominator `0 < c`. -/
theorem m97_div_lt_div_right {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a / c < b / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c]; exact mul_lt_mul_of_pos_right hab (inv_pos hc)

/-- Equivalence `a < b / c ↔ a * c < b` for positive denominator `0 < c`. -/
theorem m97_lt_div_iff_mul_lt {a b c : F} (hc : (0 : F) < c) : a < b / c ↔ a * c < b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b hc_ne] at hm
    exact hm
  · have hd := m97_div_lt_div_right h hc
    rw [mul_div_cancel_right a hc_ne] at hd
    exact hd

/-- Equivalence `a / b < c ↔ a < c * b` for positive denominator `0 < b`. -/
theorem m97_div_lt_iff_lt_mul {a b c : F} (hb : (0 : F) < b) : a / b < c ↔ a < c * b := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a hb_ne] at hm
    exact hm
  · have hd := m97_div_lt_div_right h hb
    rw [mul_div_cancel_right c hb_ne] at hd
    exact hd

/-- Strict reciprocal-denominator reversal: for `0 < a` and `0 < b1 < b2`, `a / b2 < a / b1`. -/
theorem m97_div_lt_div_of_pos_of_lt_denom {a b1 b2 : F}
    (ha : (0 : F) < a) (hb1 : (0 : F) < b1) (h12 : b1 < b2) : a / b2 < a / b1 := by
  have hb2 : (0 : F) < b2 := OrderedField.lt_trans hb1 h12
  apply lt_of_sub_pos
  rw [m97_div_sub_div (ne_of_gt hb1) (ne_of_gt hb2), ← mul_sub a b2 b1]
  exact div_pos (OrderedField.mul_pos ha (sub_pos_of_lt h12)) (OrderedField.mul_pos hb1 hb2)

/-- Weak reciprocal-denominator reversal: for `0 ≤ a` and `0 < b1 ≤ b2`, `a / b2 ≤ a / b1`. -/
theorem m97_div_le_div_of_nonneg_of_le_denom {a b1 b2 : F}
    (ha : (0 : F) ≤ a) (hb1 : (0 : F) < b1) (h12 : b1 ≤ b2) : a / b2 ≤ a / b1 := by
  have hb2 : (0 : F) < b2 := by
    cases (le_iff_lt_or_eq b1 b2).mp h12 with
    | inl hlt => exact OrderedField.lt_trans hb1 hlt
    | inr heq => rw [← heq]; exact hb1
  apply hyst_sub_nonneg_iff.mp
  rw [m97_div_sub_div (ne_of_gt hb1) (ne_of_gt hb2), ← mul_sub a b2 b1]
  exact m97_div_nonneg (mul_nonneg ha (hyst_sub_nonneg_iff.mpr h12)) (OrderedField.mul_pos hb1 hb2)

/-! ### Part II: 5-Branch Wheatstone Diamond Nodal Solution, Schur Complement, & Rayleigh Baseline -/

/-- General 5-branch Wheatstone bridge diamond (`G_1..G_4` outer arms, `G_m` central bridge `A ↔ B`). -/
structure m97_WheatstoneBridge (F : Type u) where
  G_1 : F
  G_2 : F
  G_3 : F
  G_4 : F
  G_m : F

/-- Symmetric skew Wheatstone bridge (`G_1 = G_4 = G_a`, `G_2 = G_3 = G_b`, central bridge `G_m`). -/
def m97_symWheatstoneBridge (G_a G_b G_m : F) : m97_WheatstoneBridge F :=
  { G_1 := G_a, G_2 := G_b, G_3 := G_b, G_4 := G_a, G_m := G_m }

/-- Exact `2 × 2` KCL nodal determinant `det_W = (G_1 + G_2 + G_m)(G_3 + G_4 + G_m) - G_m²`. -/
def m97_wheatstoneDet (w : m97_WheatstoneBridge F) : F :=
  (w.G_1 + w.G_2 + w.G_m) * (w.G_3 + w.G_4 + w.G_m) - sq w.G_m

/-- Exact Node-A potential solved from 2-node KCL under terminal drive `V_in`. -/
def m97_wheatstoneNodeA (w : m97_WheatstoneBridge F) (V_in : F) : F :=
  ((w.G_1 * (w.G_3 + w.G_4) + w.G_m * (w.G_1 + w.G_3)) * V_in) / m97_wheatstoneDet w

/-- Exact Node-B potential solved from 2-node KCL under terminal drive `V_in`. -/
def m97_wheatstoneNodeB (w : m97_WheatstoneBridge F) (V_in : F) : F :=
  ((w.G_3 * (w.G_1 + w.G_2) + w.G_m * (w.G_1 + w.G_3)) * V_in) / m97_wheatstoneDet w

/-- Central bridge current `i_m = G_m * (v_A - v_B)` flowing from Node `A` to Node `B`. -/
def m97_wheatstoneBridgeCurrent (w : m97_WheatstoneBridge F) (V_in : F) : F :=
  w.G_m * (m97_wheatstoneNodeA w V_in - m97_wheatstoneNodeB w V_in)

/-- Open-bridge (`G_m = 0`) driving-point conductance `(G_1 G_2)/(G_1+G_2) + (G_3 G_4)/(G_3+G_4)`. -/
def m97_wheatstoneOpenConductance (w : m97_WheatstoneBridge F) : F :=
  (w.G_1 * w.G_2) / (w.G_1 + w.G_2) + (w.G_3 * w.G_4) / (w.G_3 + w.G_4)

/-- Total 2-terminal input current `I_in = G_1 * (V_in - v_A) + G_3 * (V_in - v_B)`. -/
def m97_wheatstoneInputCurrent (w : m97_WheatstoneBridge F) (V_in : F) : F :=
  w.G_1 * (V_in - m97_wheatstoneNodeA w V_in) + w.G_3 * (V_in - m97_wheatstoneNodeB w V_in)

/-- Exact 2-terminal driving-point conductance `G_eq(G_m)` at unit terminal test potential. -/
def m97_wheatstoneDrivingConductance (w : m97_WheatstoneBridge F) : F := m97_wheatstoneInputCurrent w 1
/-- Positive-term polynomial expansion of `m97_wheatstoneDet w` cancelling `-G_m²`. -/
theorem m97_wheatstone_det_expansion (w : m97_WheatstoneBridge F) :
    m97_wheatstoneDet w =
      (w.G_1 + w.G_2) * (w.G_3 + w.G_4) + w.G_m * ((w.G_1 + w.G_2) + (w.G_3 + w.G_4)) := by
  unfold m97_wheatstoneDet sq
  let sL := w.G_1 + w.G_2
  let sR := w.G_3 + w.G_4
  calc (sL + w.G_m) * (sR + w.G_m) - w.G_m * w.G_m
    _ = ((sL * sR + (w.G_m * sR + sL * w.G_m)) + w.G_m * w.G_m) - w.G_m * w.G_m := by
        rw [mul_add (sL + w.G_m) sR w.G_m, add_mul sL w.G_m sR, add_mul sL w.G_m w.G_m,
            ← add_assoc (sL * sR + w.G_m * sR) (sL * w.G_m) (w.G_m * w.G_m),
            add_assoc (sL * sR) (w.G_m * sR) (sL * w.G_m)]
    _ = sL * sR + w.G_m * (sL + sR) := by
        rw [add_sub_cancel, mul_comm sL w.G_m, add_comm (w.G_m * sR) (w.G_m * sL), ← mul_add]

/-- Strict positivity of `m97_wheatstoneDet w` for `G_1..G_4 > 0` and `0 ≤ G_m`. -/
theorem m97_wheatstone_det_pos (w : m97_WheatstoneBridge F)
    (h1 : (0 : F) < w.G_1) (h2 : (0 : F) < w.G_2)
    (h3 : (0 : F) < w.G_3) (h4 : (0 : F) < w.G_4) (hm : (0 : F) ≤ w.G_m) :
    (0 : F) < m97_wheatstoneDet w := by
  rw [m97_wheatstone_det_expansion]
  have hsL : (0 : F) < w.G_1 + w.G_2 := add_pos h1 h2
  have hsR : (0 : F) < w.G_3 + w.G_4 := add_pos h3 h4
  exact add_pos_of_pos_of_nonneg (OrderedField.mul_pos hsL hsR) (mul_nonneg hm (le_of_lt (add_pos hsL hsR)))

/-- Exact verification of the `2 × 2` interior-node KCL equations at Nodes `A` and `B`. -/
theorem m97_wheatstone_nodal_kcl_exact (w : m97_WheatstoneBridge F) (V_in : F)
    (hdet : m97_wheatstoneDet w ≠ 0) :
    ((w.G_1 + w.G_2 + w.G_m) * m97_wheatstoneNodeA w V_in -
      w.G_m * m97_wheatstoneNodeB w V_in = w.G_1 * V_in) ∧
    (-(w.G_m * m97_wheatstoneNodeA w V_in) +
      (w.G_3 + w.G_4 + w.G_m) * m97_wheatstoneNodeB w V_in = w.G_3 * V_in) := by
  let a11 := w.G_1 + w.G_2 + w.G_m
  let a22 := w.G_3 + w.G_4 + w.G_m
  let D := m97_wheatstoneDet w
  have h_numA : (w.G_1 * (w.G_3 + w.G_4) + w.G_m * (w.G_1 + w.G_3)) * V_in =
      (w.G_1 * V_in) * a22 + w.G_m * (w.G_3 * V_in) := by
    calc (w.G_1 * (w.G_3 + w.G_4) + w.G_m * (w.G_1 + w.G_3)) * V_in
      _ = ((w.G_1 * (w.G_3 + w.G_4) + w.G_1 * w.G_m) + w.G_m * w.G_3) * V_in := by
          rw [mul_add w.G_m w.G_1 w.G_3, mul_comm w.G_m w.G_1, ← add_assoc]
      _ = (w.G_1 * V_in) * a22 + w.G_m * (w.G_3 * V_in) := by
          rw [← mul_add w.G_1 (w.G_3 + w.G_4) w.G_m, add_mul, mul_assoc w.G_1 a22 V_in,
              mul_comm a22 V_in, ← mul_assoc w.G_1 V_in a22, mul_assoc w.G_m w.G_3 V_in]
  have h_numB : (w.G_3 * (w.G_1 + w.G_2) + w.G_m * (w.G_1 + w.G_3)) * V_in =
      a11 * (w.G_3 * V_in) + w.G_m * (w.G_1 * V_in) := by
    calc (w.G_3 * (w.G_1 + w.G_2) + w.G_m * (w.G_1 + w.G_3)) * V_in
      _ = ((w.G_3 * (w.G_1 + w.G_2) + w.G_3 * w.G_m) + w.G_m * w.G_1) * V_in := by
          rw [mul_add w.G_m w.G_1 w.G_3, add_comm (w.G_m * w.G_1) (w.G_m * w.G_3), mul_comm w.G_m w.G_3, ← add_assoc]
      _ = a11 * (w.G_3 * V_in) + w.G_m * (w.G_1 * V_in) := by
          rw [← mul_add w.G_3 (w.G_1 + w.G_2) w.G_m, mul_comm w.G_3 a11, add_mul,
              mul_assoc a11 w.G_3 V_in, mul_assoc w.G_m w.G_1 V_in]
  constructor
  · apply eq_of_mul_right_cancel hdet
    unfold m97_wheatstoneNodeA m97_wheatstoneNodeB
    rw [sub_mul, mul_assoc a11 _ D, div_mul_cancel _ hdet, mul_assoc w.G_m _ D, div_mul_cancel _ hdet, h_numA, h_numB]
    let b1 := w.G_1 * V_in; let b2 := w.G_3 * V_in
    show a11 * (b1 * a22 + w.G_m * b2) - w.G_m * (a11 * b2 + w.G_m * b1) = b1 * (a11 * a22 - sq w.G_m)
    unfold sq
    calc a11 * (b1 * a22 + w.G_m * b2) - w.G_m * (a11 * b2 + w.G_m * b1)
      _ = (b1 * (a11 * a22) + (a11 * w.G_m) * b2) - ((a11 * w.G_m) * b2 + b1 * (w.G_m * w.G_m)) := by
          rw [mul_add a11, mul_add w.G_m, ← mul_assoc a11 b1 a22, mul_comm a11 b1,
              mul_assoc b1 a11 a22, ← mul_assoc a11 w.G_m b2, ← mul_assoc w.G_m a11 b2,
              mul_comm w.G_m a11, ← mul_assoc w.G_m w.G_m b1, mul_comm (w.G_m * w.G_m) b1]
      _ = b1 * (a11 * a22 - w.G_m * w.G_m) := by rw [m97_add_sub_add_cancel, ← mul_sub]
  · apply eq_of_mul_right_cancel hdet
    unfold m97_wheatstoneNodeA m97_wheatstoneNodeB
    rw [add_comm (-(w.G_m * _)) _, ← sub_eq_add_neg, sub_mul, mul_assoc a22 _ D,
        div_mul_cancel _ hdet, mul_assoc w.G_m _ D, div_mul_cancel _ hdet, h_numA, h_numB]
    let b1 := w.G_1 * V_in; let b2 := w.G_3 * V_in
    show a22 * (a11 * b2 + w.G_m * b1) - w.G_m * (b1 * a22 + w.G_m * b2) = b2 * (a11 * a22 - sq w.G_m)
    unfold sq
    calc a22 * (a11 * b2 + w.G_m * b1) - w.G_m * (b1 * a22 + w.G_m * b2)
      _ = (b2 * (a11 * a22) + (w.G_m * b1) * a22) - ((w.G_m * b1) * a22 + b2 * (w.G_m * w.G_m)) := by
          rw [mul_add a22, mul_add w.G_m, ← mul_assoc a22 a11 b2, mul_comm a22 a11,
              mul_comm (a11 * a22) b2, mul_comm a22 (w.G_m * b1), ← mul_assoc w.G_m b1 a22,
              ← mul_assoc w.G_m w.G_m b2, mul_comm (w.G_m * w.G_m) b2]
      _ = b2 * (a11 * a22 - w.G_m * w.G_m) := by rw [m97_add_sub_add_cancel, ← mul_sub]

/-- Exact closed-form Wheatstone bridge voltage `v_A - v_B` and detector current `i_m`. -/
theorem m97_wheatstone_bridge_voltage_and_current_exact
    (w : m97_WheatstoneBridge F) (V_in : F) (hdet : m97_wheatstoneDet w ≠ 0) :
    (m97_wheatstoneNodeA w V_in - m97_wheatstoneNodeB w V_in =
      ((w.G_1 * w.G_4 - w.G_2 * w.G_3) * V_in) / m97_wheatstoneDet w) ∧
    (m97_wheatstoneBridgeCurrent w V_in =
      (w.G_m * ((w.G_1 * w.G_4 - w.G_2 * w.G_3) * V_in)) / m97_wheatstoneDet w) := by
  have h_diff_coeff : (w.G_1 * (w.G_3 + w.G_4) + w.G_m * (w.G_1 + w.G_3)) -
      (w.G_3 * (w.G_1 + w.G_2) + w.G_m * (w.G_1 + w.G_3)) = w.G_1 * w.G_4 - w.G_2 * w.G_3 := by
    rw [add_comm (w.G_3 * (w.G_1 + w.G_2)) (w.G_m * (w.G_1 + w.G_3)), m97_add_sub_add_cancel,
        mul_add w.G_1, mul_add w.G_3, mul_comm w.G_3 w.G_1, mul_comm w.G_3 w.G_2,
        add_comm (w.G_1 * w.G_3) (w.G_1 * w.G_4), m97_add_sub_add_cancel]
  have hv : m97_wheatstoneNodeA w V_in - m97_wheatstoneNodeB w V_in =
      ((w.G_1 * w.G_4 - w.G_2 * w.G_3) * V_in) / m97_wheatstoneDet w := by
    apply eq_of_mul_right_cancel hdet
    unfold m97_wheatstoneNodeA m97_wheatstoneNodeB
    rw [sub_mul, div_mul_cancel _ hdet, div_mul_cancel _ hdet, ← sub_mul, h_diff_coeff, div_mul_cancel _ hdet]
  refine ⟨hv, ?_⟩
  unfold m97_wheatstoneBridgeCurrent
  rw [hv, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]

/-- Exact **Schur-Complement Driving-Point Conductance Decomposition** for ANY 5-branch Wheatstone
    diamond: `G_eq(G_m) = G_eq(0) + (G_m * sq (G_1 * G_4 - G_2 * G_3)) / (det_W * (G_1+G_2)(G_3+G_4))`. -/
theorem m97_wheatstone_schur_conductance_increment (w : m97_WheatstoneBridge F)
    (h1 : (0 : F) < w.G_1) (h2 : (0 : F) < w.G_2)
    (h3 : (0 : F) < w.G_3) (h4 : (0 : F) < w.G_4) (hm : (0 : F) ≤ w.G_m) :
    (∀ V_in : F, m97_wheatstoneInputCurrent w V_in = m97_wheatstoneDrivingConductance w * V_in) ∧
    (m97_wheatstoneDrivingConductance w = m97_wheatstoneOpenConductance w +
      (w.G_m * sq (w.G_1 * w.G_4 - w.G_2 * w.G_3)) /
        (m97_wheatstoneDet w * ((w.G_1 + w.G_2) * (w.G_3 + w.G_4)))) := by
  have hdet_pos : (0 : F) < m97_wheatstoneDet w := m97_wheatstone_det_pos w h1 h2 h3 h4 hm
  have hdet : m97_wheatstoneDet w ≠ 0 := ne_of_gt hdet_pos
  have hsL_ne : w.G_1 + w.G_2 ≠ 0 := ne_of_gt (add_pos h1 h2)
  have hsR_ne : w.G_3 + w.G_4 ≠ 0 := ne_of_gt (add_pos h3 h4)
  have h_input_decomp : ∀ V_in : F, m97_wheatstoneInputCurrent w V_in =
      m97_wheatstoneOpenConductance w * V_in +
        ((w.G_1 * w.G_4 - w.G_2 * w.G_3) / ((w.G_1 + w.G_2) * (w.G_3 + w.G_4))) *
          m97_wheatstoneBridgeCurrent w V_in := by
    intro V_in
    have hkcl := m97_wheatstone_nodal_kcl_exact w V_in hdet
    let vA := m97_wheatstoneNodeA w V_in; let vB := m97_wheatstoneNodeB w V_in
    let im := m97_wheatstoneBridgeCurrent w V_in
    have hkA : (w.G_1 + w.G_2) * vA + im = w.G_1 * V_in := by
      unfold im m97_wheatstoneBridgeCurrent
      rw [mul_sub w.G_m vA vB, sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg, ← add_mul (w.G_1 + w.G_2) w.G_m vA]
      exact hkcl.1
    have hkB : (w.G_3 + w.G_4) * vB - im = w.G_3 * V_in := by
      unfold im m97_wheatstoneBridgeCurrent
      rw [mul_sub w.G_m vA vB, sub_eq_add_neg ((w.G_3 + w.G_4) * vB), neg_sub,
          sub_eq_add_neg (w.G_m * vB) (w.G_m * vA), add_comm (w.G_m * vB) (-(w.G_m * vA)),
          ← add_assoc, add_comm ((w.G_3 + w.G_4) * vB) (-(w.G_m * vA)), add_assoc,
          ← add_mul (w.G_3 + w.G_4) w.G_m vB]
      exact hkcl.2
    have hdA : (w.G_1 + w.G_2) * (V_in - vA) = w.G_2 * V_in + im := by
      apply add_right_cancel (c := (w.G_1 + w.G_2) * vA - im)
      calc (w.G_1 + w.G_2) * (V_in - vA) + ((w.G_1 + w.G_2) * vA - im)
        _ = (w.G_2 * V_in + ((w.G_1 + w.G_2) * vA + im)) - im := by
            rw [mul_sub, sub_eq_add_neg ((w.G_1 + w.G_2) * vA) im, ← add_assoc, sub_add_cancel,
                ← sub_eq_add_neg, add_mul, add_comm (w.G_1 * V_in) (w.G_2 * V_in), ← hkA]
        _ = (w.G_2 * V_in + im) + ((w.G_1 + w.G_2) * vA - im) := by
            rw [add_comm ((w.G_1 + w.G_2) * vA) im, ← add_assoc (w.G_2 * V_in) im _,
                sub_eq_add_neg, add_assoc (w.G_2 * V_in + im) _ (-im), ← sub_eq_add_neg]
    have hdB : (w.G_3 + w.G_4) * (V_in - vB) = w.G_4 * V_in - im := by
      apply add_right_cancel (c := (w.G_3 + w.G_4) * vB)
      calc (w.G_3 + w.G_4) * (V_in - vB) + (w.G_3 + w.G_4) * vB
        _ = ((w.G_3 + w.G_4) * vB - im) + w.G_4 * V_in := by
            rw [mul_sub, sub_add_cancel, add_mul, ← hkB]
        _ = (w.G_4 * V_in - im) + (w.G_3 + w.G_4) * vB := by
            rw [sub_eq_add_neg, add_comm ((w.G_3 + w.G_4) * vB) (-im),
                add_assoc (-im) ((w.G_3 + w.G_4) * vB) (w.G_4 * V_in),
                add_comm ((w.G_3 + w.G_4) * vB) (w.G_4 * V_in),
                ← add_assoc (-im) (w.G_4 * V_in) _, add_comm (-im) (w.G_4 * V_in), ← sub_eq_add_neg]
    have h_arm1 : w.G_1 * (V_in - vA) =
        ((w.G_1 * w.G_2) / (w.G_1 + w.G_2)) * V_in + (w.G_1 / (w.G_1 + w.G_2)) * im := by
      apply eq_of_mul_right_cancel hsL_ne
      rw [mul_assoc w.G_1 (V_in - vA) _, mul_comm (V_in - vA) (w.G_1 + w.G_2), hdA,
          mul_add, ← mul_assoc w.G_1 w.G_2 V_in, add_mul,
          mul_assoc ((w.G_1 * w.G_2) / (w.G_1 + w.G_2)) V_in _, mul_comm V_in (w.G_1 + w.G_2),
          ← mul_assoc ((w.G_1 * w.G_2) / (w.G_1 + w.G_2)) (w.G_1 + w.G_2) V_in, div_mul_cancel _ hsL_ne,
          mul_assoc (w.G_1 / (w.G_1 + w.G_2)) im _, mul_comm im (w.G_1 + w.G_2),
          ← mul_assoc (w.G_1 / (w.G_1 + w.G_2)) (w.G_1 + w.G_2) im, div_mul_cancel _ hsL_ne]
    have h_arm3 : w.G_3 * (V_in - vB) =
        ((w.G_3 * w.G_4) / (w.G_3 + w.G_4)) * V_in - (w.G_3 / (w.G_3 + w.G_4)) * im := by
      apply eq_of_mul_right_cancel hsR_ne
      rw [mul_assoc w.G_3 (V_in - vB) _, mul_comm (V_in - vB) (w.G_3 + w.G_4), hdB,
          mul_sub, ← mul_assoc w.G_3 w.G_4 V_in, sub_mul,
          mul_assoc ((w.G_3 * w.G_4) / (w.G_3 + w.G_4)) V_in _, mul_comm V_in (w.G_3 + w.G_4),
          ← mul_assoc ((w.G_3 * w.G_4) / (w.G_3 + w.G_4)) (w.G_3 + w.G_4) V_in, div_mul_cancel _ hsR_ne,
          mul_assoc (w.G_3 / (w.G_3 + w.G_4)) im _, mul_comm im (w.G_3 + w.G_4),
          ← mul_assoc (w.G_3 / (w.G_3 + w.G_4)) (w.G_3 + w.G_4) im, div_mul_cancel _ hsR_ne]
    have h_div_diff : w.G_1 / (w.G_1 + w.G_2) - w.G_3 / (w.G_3 + w.G_4) =
        (w.G_1 * w.G_4 - w.G_2 * w.G_3) / ((w.G_1 + w.G_2) * (w.G_3 + w.G_4)) := by
      rw [m97_div_sub_div hsL_ne hsR_ne, mul_add w.G_1, mul_add w.G_3, mul_comm w.G_3 w.G_1, mul_comm w.G_3 w.G_2,
          add_comm (w.G_1 * w.G_3) (w.G_1 * w.G_4), m97_add_sub_add_cancel]
    unfold m97_wheatstoneInputCurrent m97_wheatstoneOpenConductance
    show w.G_1 * (V_in - vA) + w.G_3 * (V_in - vB) =
      ((w.G_1 * w.G_2) / (w.G_1 + w.G_2) + (w.G_3 * w.G_4) / (w.G_3 + w.G_4)) * V_in +
        ((w.G_1 * w.G_4 - w.G_2 * w.G_3) / ((w.G_1 + w.G_2) * (w.G_3 + w.G_4))) * im
    rw [h_arm1, h_arm3, sub_eq_add_neg (((w.G_3 * w.G_4) / (w.G_3 + w.G_4)) * V_in),
        add_add_add_comm, ← add_mul, ← neg_mul, ← add_mul, ← sub_eq_add_neg, h_div_diff]
  let cr := w.G_1 * w.G_4 - w.G_2 * w.G_3; let d0 := (w.G_1 + w.G_2) * (w.G_3 + w.G_4)
  have hden : m97_wheatstoneDet w * d0 ≠ 0 := mul_ne_zero hdet (mul_ne_zero hsL_ne hsR_ne)
  have h_v : ∀ V_in : F, (cr / d0) * ((w.G_m * (cr * V_in)) / m97_wheatstoneDet w) =
      ((w.G_m * sq cr) / (m97_wheatstoneDet w * d0)) * V_in := by
    intro V_in
    apply eq_of_mul_right_cancel hden
    calc ((cr / d0) * ((w.G_m * (cr * V_in)) / m97_wheatstoneDet w)) * (m97_wheatstoneDet w * d0)
      _ = ((cr / d0) * d0) * (((w.G_m * (cr * V_in)) / m97_wheatstoneDet w) * m97_wheatstoneDet w) := by
          rw [mul_comm (m97_wheatstoneDet w) d0, mul_mul_mul_comm (cr / d0) _ d0 _]
      _ = (w.G_m * sq cr) * V_in := by
          unfold sq
          rw [div_mul_cancel _ (mul_ne_zero hsL_ne hsR_ne), div_mul_cancel _ hdet,
              ← mul_assoc w.G_m cr V_in, ← mul_assoc cr (w.G_m * cr) V_in,
              ← mul_assoc cr w.G_m cr, mul_comm cr w.G_m, mul_assoc w.G_m cr cr]
      _ = (((w.G_m * sq cr) / (m97_wheatstoneDet w * d0)) * V_in) * (m97_wheatstoneDet w * d0) := by
          rw [mul_assoc _ V_in _, mul_comm V_in (m97_wheatstoneDet w * d0),
              ← mul_assoc _ (m97_wheatstoneDet w * d0) V_in, div_mul_cancel _ hden]
  have h_geq : m97_wheatstoneDrivingConductance w =
      m97_wheatstoneOpenConductance w + (w.G_m * sq cr) / (m97_wheatstoneDet w * d0) := by
    unfold m97_wheatstoneDrivingConductance
    rw [h_input_decomp 1, mul_one, (m97_wheatstone_bridge_voltage_and_current_exact w 1 hdet).2, h_v 1, mul_one]
  refine ⟨?_, h_geq⟩
  intro V_in
  rw [h_input_decomp V_in, h_geq,
      add_mul (m97_wheatstoneOpenConductance w) ((w.G_m * sq cr) / (m97_wheatstoneDet w * d0)) V_in,
      (m97_wheatstone_bridge_voltage_and_current_exact w V_in hdet).2, h_v V_in]

/-- **Flagship 1 (`invented_m97_rayleigh_two_terminal_linear_bridge_monotonicity_baseline`)**:
    On a symmetric 4-node linear Wheatstone bridge (`G_1 = G_4 = G_a > 0`, `G_2 = G_3 = G_b > 0`,
    `G_m ≥ 0`), driving-point conductance obeys `G_eq(0) ≤ G_eq(G_m)` (`R_eq(G_m) ≤ R_eq(0)`):
    in a purely linear 2-terminal resistor network, cutting a wire NEVER drops 2-terminal resistance! -/
theorem invented_m97_rayleigh_two_terminal_linear_bridge_monotonicity_baseline
    {G_a G_b G_m : F} (ha : (0 : F) < G_a) (hb : (0 : F) < G_b) (hm : (0 : F) ≤ G_m) :
    let w_m := m97_symWheatstoneBridge G_a G_b G_m
    let w_0 := m97_symWheatstoneBridge G_a G_b 0
    (0 : F) < m97_wheatstoneDrivingConductance w_0 ∧
    m97_wheatstoneDrivingConductance w_0 ≤ m97_wheatstoneDrivingConductance w_m ∧
    ((1 : F) / m97_wheatstoneDrivingConductance w_m ≤ (1 : F) / m97_wheatstoneDrivingConductance w_0) ∧
    ((0 : F) < G_m → G_a ≠ G_b →
      m97_wheatstoneDrivingConductance w_0 < m97_wheatstoneDrivingConductance w_m ∧
      (1 : F) / m97_wheatstoneDrivingConductance w_m < (1 : F) / m97_wheatstoneDrivingConductance w_0) := by
  dsimp only
  let w_m := m97_symWheatstoneBridge G_a G_b G_m; let w_0 := m97_symWheatstoneBridge G_a G_b 0
  have h_schur_m := (m97_wheatstone_schur_conductance_increment w_m ha hb hb ha hm).2
  have h_schur_0 := (m97_wheatstone_schur_conductance_increment w_0 ha hb hb ha (le_refl 0)).2
  have h_open_eq : m97_wheatstoneOpenConductance w_m = m97_wheatstoneOpenConductance w_0 := rfl
  have h_g0_eq : m97_wheatstoneDrivingConductance w_0 = m97_wheatstoneOpenConductance w_0 := by
    rw [h_schur_0]
    show m97_wheatstoneOpenConductance w_0 +
      ((0 : F) * sq (G_a * G_a - G_b * G_b)) / (m97_wheatstoneDet w_0 * ((G_a + G_b) * (G_b + G_a))) =
      m97_wheatstoneOpenConductance w_0
    rw [zero_mul, div_eq_mul_inv, zero_mul, add_zero]
  have h_g0_pos : (0 : F) < m97_wheatstoneDrivingConductance w_0 := by
    rw [h_g0_eq]; unfold m97_wheatstoneOpenConductance
    exact add_pos (div_pos (OrderedField.mul_pos ha hb) (add_pos ha hb))
      (div_pos (OrderedField.mul_pos hb ha) (add_pos hb ha))
  have hdet_pos : (0 : F) < m97_wheatstoneDet w_m := m97_wheatstone_det_pos w_m ha hb hb ha hm
  have hd0_pos : (0 : F) < (G_a + G_b) * (G_b + G_a) := OrderedField.mul_pos (add_pos ha hb) (add_pos hb ha)
  have h_le : m97_wheatstoneDrivingConductance w_0 ≤ m97_wheatstoneDrivingConductance w_m := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_schur_m, h_open_eq, h_g0_eq, add_comm (m97_wheatstoneOpenConductance w_0) _, add_sub_cancel]
    exact m97_div_nonneg (mul_nonneg hm (sq_nonneg _)) (OrderedField.mul_pos hdet_pos hd0_pos)
  refine ⟨h_g0_pos, h_le,
    m97_div_le_div_of_nonneg_of_le_denom (le_of_lt OrderedField.zero_lt_one) h_g0_pos h_le, ?_⟩
  intro hGm_pos hne
  have h_diff_sq_ne : G_a * G_a - G_b * G_b ≠ 0 := by
    have h_fac : G_a * G_a - G_b * G_b = (G_a - G_b) * (G_a + G_b) := by
      calc G_a * G_a - G_b * G_b
        _ = (G_a * G_a - G_b * G_a) + (G_b * G_a - G_b * G_b) :=
            (sub_add_sub_cancel (G_a * G_a) (G_b * G_a) (G_b * G_b)).symm
        _ = (G_a - G_b) * (G_a + G_b) := by
            rw [← sub_mul G_a G_b G_a, mul_comm G_b G_a, ← sub_mul G_a G_b G_b, ← mul_add]
    rw [h_fac]
    exact mul_ne_zero (fun hz => hne (sub_eq_zero_iff.mp hz)) (ne_of_gt (add_pos ha hb))
  have h_lt : m97_wheatstoneDrivingConductance w_0 < m97_wheatstoneDrivingConductance w_m := by
    apply lt_of_sub_pos
    rw [h_schur_m, h_open_eq, h_g0_eq, add_comm (m97_wheatstoneOpenConductance w_0) _, add_sub_cancel]
    exact div_pos (OrderedField.mul_pos hGm_pos (sq_pos_of_ne_zero h_diff_sq_ne))
      (OrderedField.mul_pos hdet_pos hd0_pos)
  exact ⟨h_lt, m97_div_lt_div_of_pos_of_lt_denom OrderedField.zero_lt_one h_g0_pos h_lt⟩

/-- **Flagship 2 (`invented_m97_wheatstone_bridge_exact_cross_product_nullity_iff`)**:
    For ANY 5-branch Wheatstone diamond `(G_1..G_4 > 0, G_m > 0)` driven by `V_in ≠ 0`:
    `0 < det_W`, `(v_A, v_B)` solves exact 2-node KCL, `i_m = 0 ↔ G_1 * G_4 = G_2 * G_3`, AND at
    balance `G_1 * G_4 = G_2 * G_3`, `G_eq(G_m) = G_eq(0)` (`100%` independent of `G_m`)! -/
theorem invented_m97_wheatstone_bridge_exact_cross_product_nullity_iff
    (w : m97_WheatstoneBridge F) {V_in : F}
    (h1 : (0 : F) < w.G_1) (h2 : (0 : F) < w.G_2) (h3 : (0 : F) < w.G_3) (h4 : (0 : F) < w.G_4)
    (hm : (0 : F) < w.G_m) (hV : V_in ≠ 0) :
    (0 : F) < m97_wheatstoneDet w ∧ ((w.G_1 + w.G_2 + w.G_m) * m97_wheatstoneNodeA w V_in -
      w.G_m * m97_wheatstoneNodeB w V_in = w.G_1 * V_in) ∧
    (-(w.G_m * m97_wheatstoneNodeA w V_in) +
      (w.G_3 + w.G_4 + w.G_m) * m97_wheatstoneNodeB w V_in = w.G_3 * V_in) ∧
    (m97_wheatstoneBridgeCurrent w V_in = 0 ↔ w.G_1 * w.G_4 = w.G_2 * w.G_3) ∧ (w.G_1 * w.G_4 = w.G_2 * w.G_3 →
      m97_wheatstoneDrivingConductance w = m97_wheatstoneOpenConductance w ∧
      m97_wheatstoneInputCurrent w V_in = m97_wheatstoneOpenConductance w * V_in) := by
  have hdet_pos : (0 : F) < m97_wheatstoneDet w := m97_wheatstone_det_pos w h1 h2 h3 h4 (le_of_lt hm)
  have hdet : m97_wheatstoneDet w ≠ 0 := ne_of_gt hdet_pos
  have hkcl := m97_wheatstone_nodal_kcl_exact w V_in hdet
  have him := (m97_wheatstone_bridge_voltage_and_current_exact w V_in hdet).2
  have h_iff : m97_wheatstoneBridgeCurrent w V_in = 0 ↔ w.G_1 * w.G_4 = w.G_2 * w.G_3 := by
    rw [him]
    constructor
    · intro hz
      have hnum : w.G_m * ((w.G_1 * w.G_4 - w.G_2 * w.G_3) * V_in) = 0 := by
        calc w.G_m * ((w.G_1 * w.G_4 - w.G_2 * w.G_3) * V_in)
          _ = ((w.G_m * ((w.G_1 * w.G_4 - w.G_2 * w.G_3) * V_in)) / m97_wheatstoneDet w) *
                m97_wheatstoneDet w := (div_mul_cancel _ hdet).symm
          _ = 0 := by rw [hz, zero_mul]
      have hcrV : (w.G_1 * w.G_4 - w.G_2 * w.G_3) * V_in = 0 := by
        apply eq_of_mul_right_cancel (ne_of_gt hm)
        rw [mul_comm _ w.G_m, hnum, zero_mul]
      have hcr : w.G_1 * w.G_4 - w.G_2 * w.G_3 = 0 := by
        apply eq_of_mul_right_cancel hV
        rw [hcrV, zero_mul]
      exact sub_eq_zero_iff.mp hcr
    · intro hbal
      rw [sub_eq_zero_iff.mpr hbal, zero_mul, mul_zero, div_eq_mul_inv, zero_mul]
  have h_inv : w.G_1 * w.G_4 = w.G_2 * w.G_3 →
      m97_wheatstoneDrivingConductance w = m97_wheatstoneOpenConductance w ∧
      m97_wheatstoneInputCurrent w V_in = m97_wheatstoneOpenConductance w * V_in := by
    intro hbal
    have hschur := m97_wheatstone_schur_conductance_increment w h1 h2 h3 h4 (le_of_lt hm)
    have hgeq : m97_wheatstoneDrivingConductance w = m97_wheatstoneOpenConductance w := by
      rw [hschur.2, sub_eq_zero_iff.mpr hbal]; unfold sq
      rw [mul_zero, mul_zero, div_eq_mul_inv, zero_mul, add_zero]
    exact ⟨hgeq, (hschur.1 V_in).trans (by rw [hgeq])⟩
  exact ⟨hdet_pos, hkcl.1, hkcl.2, h_iff, h_inv⟩

/-! ### Part III: The Nonlinear Electrical Zener/Diode Bridge Cohen–Horowitz / Braess Paradox -/

/-- Complete 4-node (`Top, A, B, Bottom=0`), 5-branch operating state of the electrical Braess diamond. -/
structure m97_BraessBridgeState (F : Type u) where
  v_Top : F
  v_A   : F
  v_B   : F
  i_TL  : F
  i_BL  : F
  i_TR  : F
  i_BR  : F
  i_m   : F

/-- Exact KCL+KVL equilibrium with the central bridge wire **CUT (`i_m = 0`)**. -/
def m97_braessCutState (R V_z I_tot : F) : m97_BraessBridgeState F :=
  { v_Top := V_z + (R * I_tot) / 2, v_A := V_z, v_B := (R * I_tot) / 2,
    i_TL := I_tot / 2, i_BL := I_tot / 2, i_TR := I_tot / 2, i_BR := I_tot / 2, i_m := 0 }

/-- Exact KCL+KVL equilibrium with the lossless central wire **CONNECTED (`v_A = v_B`)**. -/
def m97_braessBridgedState (R V_z I_tot : F) : m97_BraessBridgeState F :=
  { v_Top := 2 * V_z, v_A := V_z, v_B := V_z,
    i_TL := V_z / R, i_BL := I_tot - V_z / R,
    i_TR := I_tot - V_z / R, i_BR := V_z / R, i_m := 2 * (V_z / R) - I_tot }

/-- Total electrical power dissipated across all 5 branches of a `m97_BraessBridgeState`. -/
def m97_braessTotalBranchPower (s : m97_BraessBridgeState F) : F :=
  ((s.v_Top - s.v_A) * s.i_TL + s.v_A * s.i_BL) +
  ((s.v_Top - s.v_B) * s.i_TR + s.v_B * s.i_BR) + (s.v_A - s.v_B) * s.i_m

/-- Exact KCL, KVL, Ohm/Zener clamping, open-gap forward bias `v_B < v_A`, and Tellegen balance
    for the **cut-wire** equilibrium. -/
theorem m97_braess_cut_equilibrium_kcl_kvl_exact {R V_z I_tot : F}
    (hI : (0 : F) < I_tot) (h_low : (R * I_tot) / 2 < V_z) :
    let sc := m97_braessCutState R V_z I_tot
    (0 : F) < sc.i_TL ∧ (0 : F) < sc.i_BL ∧ (0 : F) < sc.i_TR ∧ (0 : F) < sc.i_BR ∧
    sc.i_m = 0 ∧ (sc.i_TL + sc.i_TR = I_tot) ∧
    (sc.i_TL = sc.i_BL + sc.i_m) ∧ (sc.i_TR + sc.i_m = sc.i_BR) ∧
    (sc.v_Top - sc.v_A = R * sc.i_TL) ∧ (sc.v_A = V_z) ∧ (sc.v_Top - sc.v_B = V_z) ∧ (sc.v_B = R * sc.i_BR) ∧
    (sc.v_B < sc.v_A) ∧ (m97_braessTotalBranchPower sc = sc.v_Top * I_tot) := by
  dsimp only
  let sc := m97_braessCutState R V_z I_tot
  have hI2 : (0 : F) < I_tot / 2 := div_pos hI two_pos
  have h_sum_half : I_tot / 2 + I_tot / 2 = I_tot := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel _ two_ne_zero]
    show I_tot + I_tot = I_tot * (1 + 1); rw [mul_add, mul_one]
  have h_r_half : (R * I_tot) / 2 = R * (I_tot / 2) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  have h_vTL : (V_z + (R * I_tot) / 2) - V_z = R * (I_tot / 2) := by
    rw [add_comm V_z _, add_sub_cancel, h_r_half]
  have h_vTR : (V_z + (R * I_tot) / 2) - (R * I_tot) / 2 = V_z := add_sub_cancel V_z _
  have h_pow : m97_braessTotalBranchPower sc = (V_z + (R * I_tot) / 2) * I_tot := by
    unfold m97_braessTotalBranchPower sc m97_braessCutState; dsimp only
    rw [mul_zero, add_zero, h_vTL, ← h_r_half, h_vTR, add_comm (((R * I_tot) / 2) * (I_tot / 2)) (V_z * (I_tot / 2)),
        ← add_mul V_z ((R * I_tot) / 2) (I_tot / 2), ← mul_add, h_sum_half]
  exact ⟨hI2, hI2, hI2, hI2, rfl, h_sum_half, (add_zero _).symm, add_zero _,
         h_vTL, rfl, h_vTR, h_r_half, h_low, h_pow⟩

/-- Strict positivity of **all 5 branch currents** (`i_TL, i_BL, i_TR, i_BR, i_m > 0`) in the
    bridged equilibrium across `(R * I_tot) / 2 < V_z < R * I_tot`. -/
theorem m97_braess_bridged_all_five_currents_strictly_pos {R V_z I_tot : F}
    (hR : (0 : F) < R) (hI : (0 : F) < I_tot) (h_low : (R * I_tot) / 2 < V_z) (h_high : V_z < R * I_tot) :
    let sb := m97_braessBridgedState R V_z I_tot
    (0 : F) < sb.i_TL ∧ (0 : F) < sb.i_BL ∧ (0 : F) < sb.i_TR ∧ (0 : F) < sb.i_BR ∧ (0 : F) < sb.i_m := by
  dsimp only
  have hRI2_pos : (0 : F) < (R * I_tot) / 2 := div_pos (OrderedField.mul_pos hR hI) two_pos
  have hi_R : (0 : F) < V_z / R := div_pos (OrderedField.lt_trans hRI2_pos h_low) hR
  have h_vz_lt_I : V_z / R < I_tot := by
    apply (m97_div_lt_iff_lt_mul hR).mpr
    rw [mul_comm I_tot R]
    exact h_high
  have hi_Z : (0 : F) < I_tot - V_z / R := sub_pos_of_lt h_vz_lt_I
  have h_I_lt_2vz : I_tot < 2 * (V_z / R) := by
    have hm := mul_lt_mul_of_pos_left h_low two_pos
    rw [mul_comm 2 ((R * I_tot) / 2), div_mul_cancel _ two_ne_zero] at hm
    have hd := m97_div_lt_div_right hm hR
    rw [mul_comm R I_tot, mul_div_cancel_right I_tot (ne_of_gt hR),
        div_eq_mul_inv (2 * V_z) R, mul_assoc 2 V_z (inv R), ← div_eq_mul_inv V_z R] at hd
    exact hd
  exact ⟨hi_R, hi_Z, hi_Z, hi_R, sub_pos_of_lt h_I_lt_2vz⟩

/-- Exact KCL, KVL, Ohm/Zener clamping, zero wire power `(v_A - v_B) * i_m = 0`, and Tellegen
    power balance `P_bridged = (2 * V_z) * I_tot` for the **bridged** equilibrium. -/
theorem m97_braess_bridged_equilibrium_kcl_kvl_exact {R V_z I_tot : F} (hR : (0 : F) < R) :
    let sb := m97_braessBridgedState R V_z I_tot
    (sb.i_TL + sb.i_TR = I_tot) ∧ (sb.i_TL = sb.i_BL + sb.i_m) ∧
    (sb.i_TR + sb.i_m = sb.i_BR) ∧ (sb.i_BL + sb.i_BR = I_tot) ∧
    (sb.v_A = sb.v_B) ∧ (sb.v_Top - sb.v_A = R * sb.i_TL) ∧
    (sb.v_A = V_z) ∧ (sb.v_Top - sb.v_B = V_z) ∧ (sb.v_B = R * sb.i_BR) ∧
    ((sb.v_A - sb.v_B) * sb.i_m = 0) ∧ (m97_braessTotalBranchPower sb = sb.v_Top * I_tot) := by
  dsimp only
  let sb := m97_braessBridgedState R V_z I_tot
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have h_top : V_z / R + (I_tot - V_z / R) = I_tot := by rw [add_comm (V_z / R) _, sub_add_cancel]
  have h_2vz_sub : 2 * V_z - V_z = V_z := by
    show (1 + 1) * V_z - V_z = V_z; rw [add_mul, one_mul, add_sub_cancel]
  have h_node : (I_tot - V_z / R) + (2 * (V_z / R) - I_tot) = V_z / R := by
    have h2 : 2 * (V_z / R) = V_z / R + V_z / R := by
      show (1 + 1) * (V_z / R) = V_z / R + V_z / R; rw [add_mul, one_mul]
    rw [h2, sub_add_sub_comm, add_comm I_tot _, add_comm (V_z / R) I_tot, m97_add_sub_add_cancel, add_sub_cancel]
  have h_ohm : V_z = R * (V_z / R) := (mul_div_cancel_left V_z hR_ne).symm
  have h_wire_p : (V_z - V_z) * (2 * (V_z / R) - I_tot) = 0 := by rw [sub_self, zero_mul]
  have h_pow : m97_braessTotalBranchPower sb = (2 * V_z) * I_tot := by
    unfold m97_braessTotalBranchPower sb m97_braessBridgedState; dsimp only
    rw [h_wire_p, add_zero, h_2vz_sub, ← mul_add V_z (V_z / R) (I_tot - V_z / R), h_top,
        ← mul_add V_z (I_tot - V_z / R) (V_z / R), sub_add_cancel]
    show V_z * I_tot + V_z * I_tot = (1 + 1) * V_z * I_tot
    rw [add_mul 1 1 V_z, one_mul, add_mul]
  exact ⟨h_top, h_node.symm, h_node, sub_add_cancel I_tot (V_z / R), rfl,
         h_2vz_sub.trans h_ohm, rfl, h_2vz_sub, h_ohm, h_wire_p, h_pow⟩

/-- **Uniqueness of Bridged Active-Clamping Terminal Drop**: `v_A = V_z`, `v_Top - v_B = V_z`,
    and `v_A = v_B` uniquely force `v_Top = 2 * V_z`. -/
theorem m97_braess_bridged_active_clamping_uniqueness {v_Top v_A v_B V_z : F}
    (h_BL : v_A = V_z) (h_TR : v_Top - v_B = V_z) (h_wire : v_A = v_B) : v_Top = 2 * V_z := by
  have hvB : v_B = V_z := h_wire.symm.trans h_BL
  calc v_Top = (v_Top - v_B) + v_B := (sub_add_cancel v_Top v_B).symm
    _ = 2 * V_z := by
        rw [h_TR, hvB]; show V_z + V_z = (1 + 1) * V_z; rw [add_mul, one_mul]

/-- **Flagship 3 (`invented_m97_nonlinear_zener_diode_bridge_braess_paradox_cutting_wire_saves_power`)**:
    **The Nonlinear Electrical Cohen–Horowitz / Braess Topological Paradox**:
    Whenever `(R * I_tot) / 2 < V_z < R * I_tot` (`R, I_tot > 0`), all 5 branch currents are strictly
    positive in the bridged equilibrium, every KCL & KVL law holds in both states, and **cutting the
    zero-resistance conducting wire strictly reduces terminal voltage drop (`V_cut < V_bridged`)
    AND strictly reduces total network dissipated power (`P_cut < P_bridged`)**! -/
theorem invented_m97_nonlinear_zener_diode_bridge_braess_paradox_cutting_wire_saves_power
    {R V_z I_tot : F} (hR : (0 : F) < R) (hI : (0 : F) < I_tot)
    (h_low : (R * I_tot) / 2 < V_z) (h_high : V_z < R * I_tot) :
    let sc := m97_braessCutState R V_z I_tot
    let sb := m97_braessBridgedState R V_z I_tot
    ((0 : F) < sb.i_TL ∧ (0 : F) < sb.i_BL ∧ (0 : F) < sb.i_TR ∧
      (0 : F) < sb.i_BR ∧ (0 : F) < sb.i_m) ∧
    (sb.i_TL + sb.i_TR = I_tot ∧ sb.i_TL = sb.i_BL + sb.i_m ∧ sb.i_TR + sb.i_m = sb.i_BR ∧
      sb.v_A = sb.v_B ∧ sb.v_Top - sb.v_A = R * sb.i_TL ∧ sb.v_A = V_z ∧
      sb.v_Top - sb.v_B = V_z ∧ sb.v_B = R * sb.i_BR) ∧
    (sc.i_m = 0 ∧ sc.i_TL + sc.i_TR = I_tot ∧ sc.v_Top - sc.v_A = R * sc.i_TL ∧
      sc.v_A = V_z ∧ sc.v_Top - sc.v_B = V_z ∧ sc.v_B = R * sc.i_BR) ∧
    (sb.v_Top - sc.v_Top = V_z - (R * I_tot) / 2) ∧ (sc.v_Top < sb.v_Top) ∧
    (m97_braessTotalBranchPower sb - m97_braessTotalBranchPower sc = (V_z - (R * I_tot) / 2) * I_tot) ∧
    (m97_braessTotalBranchPower sc < m97_braessTotalBranchPower sb) := by
  dsimp only
  let sc := m97_braessCutState R V_z I_tot; let sb := m97_braessBridgedState R V_z I_tot
  have hpos := m97_braess_bridged_all_five_currents_strictly_pos hR hI h_low h_high
  have hbr := m97_braess_bridged_equilibrium_kcl_kvl_exact (V_z := V_z) (I_tot := I_tot) hR
  have hcut := m97_braess_cut_equilibrium_kcl_kvl_exact (R := R) hI h_low
  have hv_diff : sb.v_Top - sc.v_Top = V_z - (R * I_tot) / 2 := by
    show 2 * V_z - (V_z + (R * I_tot) / 2) = V_z - (R * I_tot) / 2
    have h2 : 2 * V_z = V_z + V_z := by show (1 + 1) * V_z = V_z + V_z; rw [add_mul, one_mul]
    rw [h2, m97_add_sub_add_cancel]
  have hv_lt : sc.v_Top < sb.v_Top := by
    apply lt_of_sub_pos; rw [hv_diff]; exact sub_pos_of_lt h_low
  have hp_diff : m97_braessTotalBranchPower sb - m97_braessTotalBranchPower sc =
      (V_z - (R * I_tot) / 2) * I_tot := by
    rw [hbr.2.2.2.2.2.2.2.2.2.2, hcut.2.2.2.2.2.2.2.2.2.2.2.2.2, ← sub_mul, hv_diff]
  have hp_lt : m97_braessTotalBranchPower sc < m97_braessTotalBranchPower sb := by
    apply lt_of_sub_pos; rw [hp_diff]; exact OrderedField.mul_pos (sub_pos_of_lt h_low) hI
  exact ⟨hpos, ⟨hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2.2.1, hbr.2.2.2.2.2.1,
          hbr.2.2.2.2.2.2.1, hbr.2.2.2.2.2.2.2.1, hbr.2.2.2.2.2.2.2.2.1⟩,
         ⟨hcut.2.2.2.2.1, hcut.2.2.2.2.2.1, hcut.2.2.2.2.2.2.2.2.1,
          hcut.2.2.2.2.2.2.2.2.2.1, hcut.2.2.2.2.2.2.2.2.2.2.1, hcut.2.2.2.2.2.2.2.2.2.2.2.1⟩,
         hv_diff, hv_lt, hp_diff, hp_lt⟩

/-- **Flagship 4 (`invented_m97_braess_maximum_fractional_voltage_and_power_penalty_bound`)**:
    Across `(R * I_tot) / 2 < V_z < R * I_tot`, `P_bridged / P_cut = V_bridged / V_cut`,
    `1 < V_bridged / V_cut < 4 / 3`, and `0 < (V_bridged - V_cut) / V_bridged < 1 / 4` (`25%` max savings)! -/
theorem invented_m97_braess_maximum_fractional_voltage_and_power_penalty_bound
    {R V_z I_tot : F} (hR : (0 : F) < R) (hI : (0 : F) < I_tot)
    (h_low : (R * I_tot) / 2 < V_z) (h_high : V_z < R * I_tot) :
    let V_cut := (m97_braessCutState R V_z I_tot).v_Top
    let V_br  := (m97_braessBridgedState R V_z I_tot).v_Top
    let P_cut := m97_braessTotalBranchPower (m97_braessCutState R V_z I_tot)
    let P_br  := m97_braessTotalBranchPower (m97_braessBridgedState R V_z I_tot)
    (P_br / P_cut = V_br / V_cut) ∧ ((1 : F) < V_br / V_cut) ∧ (V_br / V_cut < (4 : F) / 3) ∧
    ((0 : F) < (V_br - V_cut) / V_br) ∧ ((V_br - V_cut) / V_br < (1 : F) / 4) := by
  dsimp only
  let sc := m97_braessCutState R V_z I_tot; let sb := m97_braessBridgedState R V_z I_tot
  have hRI2_pos : (0 : F) < (R * I_tot) / 2 := div_pos (OrderedField.mul_pos hR hI) two_pos
  have hVz_pos : (0 : F) < V_z := OrderedField.lt_trans hRI2_pos h_low
  have hVcut_pos : (0 : F) < sc.v_Top := add_pos hVz_pos hRI2_pos
  have hVbr_pos : (0 : F) < sb.v_Top := OrderedField.mul_pos two_pos hVz_pos
  have hpar := invented_m97_nonlinear_zener_diode_bridge_braess_paradox_cutting_wire_saves_power
    hR hI h_low h_high
  have hcut_p := (m97_braess_cut_equilibrium_kcl_kvl_exact (R := R) hI h_low).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hbr_p := (m97_braess_bridged_equilibrium_kcl_kvl_exact (V_z := V_z) (I_tot := I_tot) hR).2.2.2.2.2.2.2.2.2.2
  have hVcut_ne : sc.v_Top ≠ 0 := ne_of_gt hVcut_pos
  have hPcut_ne : m97_braessTotalBranchPower sc ≠ 0 := by
    rw [hcut_p]; exact mul_ne_zero hVcut_ne (ne_of_gt hI)
  have h_ratio_eq : m97_braessTotalBranchPower sb / m97_braessTotalBranchPower sc = sb.v_Top / sc.v_Top := by
    apply eq_of_mul_right_cancel hPcut_ne
    rw [div_mul_cancel _ hPcut_ne, hbr_p, hcut_p,
        ← mul_assoc (sb.v_Top / sc.v_Top) sc.v_Top I_tot, div_mul_cancel _ hVcut_ne]
  have h_gt1 : (1 : F) < sb.v_Top / sc.v_Top := by
    apply (m97_lt_div_iff_mul_lt hVcut_pos).mpr; rw [one_mul]; exact hpar.2.2.2.2.1
  have h4_eq : (4 : F) = 2 * 2 := by
    calc (4 : F) = 1 * (1 + 1) + 1 * (1 + 1) := by rw [one_mul]; rfl
      _ = (1 + 1) * (1 + 1) := (add_mul 1 1 (1 + 1)).symm
  have h_lt43 : sb.v_Top / sc.v_Top < (4 : F) / 3 := by
    apply lt_of_sub_pos
    rw [m97_div_sub_div (ne_of_gt three_pos) hVcut_ne]
    have h_num : (4 : F) * sc.v_Top - sb.v_Top * 3 = 2 * (R * I_tot - V_z) := by
      show (4 : F) * (V_z + (R * I_tot) / 2) - (2 * V_z) * 3 = 2 * (R * I_tot - V_z)
      have h4_half : (4 : F) * ((R * I_tot) / 2) = 2 * (R * I_tot) := by
        rw [h4_eq, mul_assoc 2 2 _, mul_comm 2 ((R * I_tot) / 2), div_mul_cancel _ two_ne_zero]
      have h23 : (2 * V_z) * 3 = (4 : F) * V_z + 2 * V_z := by
        show (2 * V_z) * (2 + 1) = (4 : F) * V_z + 2 * V_z
        rw [mul_add (2 * V_z) 2 1, mul_one, mul_comm (2 * V_z) 2, ← mul_assoc 2 2 V_z, ← h4_eq]
      rw [mul_add 4 V_z _, h4_half, h23, add_comm (4 * V_z) (2 * (R * I_tot)), m97_add_sub_add_cancel, ← mul_sub]
    rw [h_num]
    exact div_pos (OrderedField.mul_pos two_pos (sub_pos_of_lt h_high)) (OrderedField.mul_pos three_pos hVcut_pos)
  have h_sav_pos : (0 : F) < (sb.v_Top - sc.v_Top) / sb.v_Top := div_pos (sub_pos_of_lt hpar.2.2.2.2.1) hVbr_pos
  have h_sav_lt14 : (sb.v_Top - sc.v_Top) / sb.v_Top < (1 : F) / 4 := by
    apply lt_of_sub_pos
    rw [m97_div_sub_div four_ne_zero (ne_of_gt hVbr_pos)]
    have h_num : (1 : F) * sb.v_Top - (sb.v_Top - sc.v_Top) * 4 = 2 * (R * I_tot - V_z) := by
      rw [one_mul, hpar.2.2.2.1]
      show 2 * V_z - (V_z - (R * I_tot) / 2) * 4 = 2 * (R * I_tot - V_z)
      have h_half4 : ((R * I_tot) / 2) * 4 = 2 * (R * I_tot) := by
        rw [h4_eq, ← mul_assoc _ 2 2, div_mul_cancel _ two_ne_zero, mul_comm _ 2]
      have h4_split : V_z * (4 : F) = 2 * V_z + 2 * V_z := by
        show V_z * (2 + 2) = 2 * V_z + 2 * V_z; rw [mul_add, mul_comm V_z 2]
      rw [sub_mul V_z _ 4, h_half4, h4_split, sub_eq_add_neg (2 * V_z) _, neg_sub,
          add_comm (2 * V_z) (2 * (R * I_tot) - (2 * V_z + 2 * V_z)),
          sub_eq_add_neg (2 * (R * I_tot)) _, neg_add,
          add_assoc (2 * (R * I_tot)) (-(2 * V_z) + -(2 * V_z)) (2 * V_z),
          add_assoc (-(2 * V_z)) (-(2 * V_z)) (2 * V_z),
          neg_add_cancel, add_zero, ← sub_eq_add_neg, ← mul_sub]
    rw [h_num]
    exact div_pos (OrderedField.mul_pos two_pos (sub_pos_of_lt h_high)) (OrderedField.mul_pos four_pos hVbr_pos)
  exact ⟨h_ratio_eq, h_gt1, h_lt43, h_sav_pos, h_sav_lt14⟩

/-! ### Part IV: Purely Linear Passive 3-Port & Skew-Bridge Transfer-Current Braess Paradox -/

/-- Interior tap potential `v_A` of a purely linear passive resistive divider/shunt network. -/
def m97_linearDividerTapVoltage (V_s R_s R_target G_base G_new : F) : F :=
  (R_target * V_s) / (R_s + R_target + (R_s * R_target) * (G_base + G_new))

/-- Current `I_target` delivered to downstream target load resistor `R_target`. -/
def m97_linearDividerTargetCurrent (V_s R_s R_target G_base G_new : F) : F :=
  V_s / (R_s + R_target + (R_s * R_target) * (G_base + G_new))

/-- Electrical power `P_target = R_target * I_target²` delivered to target load `R_target`. -/
def m97_linearDividerTargetPower (V_s R_s R_target G_base G_new : F) : F :=
  R_target * sq (m97_linearDividerTargetCurrent V_s R_s R_target G_base G_new)

/-- Total source current `I_source = (V_s - v_A) / R_s` leaving the driving source `V_s`. -/
def m97_linearDividerSourceCurrent (V_s R_s R_target G_base G_new : F) : F :=
  (V_s - m97_linearDividerTapVoltage V_s R_s R_target G_base G_new) / R_s

/-- Exact KCL & Ohm verification at Node `A` of the purely linear 3-port divider/shunt network. -/
theorem m97_linear_divider_kcl_exact {V_s R_s R_target G_base G_new : F}
    (hRs : (0 : F) < R_s) (hRt : (0 : F) < R_target) (hGb : (0 : F) ≤ G_base) (hGn : (0 : F) ≤ G_new) :
    let vA := m97_linearDividerTapVoltage V_s R_s R_target G_base G_new
    let It := m97_linearDividerTargetCurrent V_s R_s R_target G_base G_new
    let Is := m97_linearDividerSourceCurrent V_s R_s R_target G_base G_new
    (vA = R_target * It) ∧ (Is = (G_base + G_new) * vA + It) := by
  dsimp only
  let D := R_s + R_target + (R_s * R_target) * (G_base + G_new)
  have hD_ne : D ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (add_pos hRs hRt)
    (mul_nonneg (le_of_lt (OrderedField.mul_pos hRs hRt)) (add_nonneg hGb hGn)))
  have hRs_ne : R_s ≠ 0 := ne_of_gt hRs
  have h_ohm : m97_linearDividerTapVoltage V_s R_s R_target G_base G_new =
      R_target * m97_linearDividerTargetCurrent V_s R_s R_target G_base G_new := by
    unfold m97_linearDividerTapVoltage m97_linearDividerTargetCurrent
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  refine ⟨h_ohm, ?_⟩
  apply eq_of_mul_right_cancel hRs_ne
  unfold m97_linearDividerSourceCurrent; rw [div_mul_cancel _ hRs_ne]
  apply eq_of_mul_right_cancel hD_ne
  unfold m97_linearDividerTapVoltage m97_linearDividerTargetCurrent
  change (V_s - (R_target * V_s) / D) * D =
    (((G_base + G_new) * ((R_target * V_s) / D) + V_s / D) * R_s) * D
  calc (V_s - (R_target * V_s) / D) * D
    _ = V_s * (R_s + (R_s * R_target) * (G_base + G_new)) := by
        rw [sub_mul, div_mul_cancel _ hD_ne]; dsimp only [D]
        rw [add_comm R_s R_target, add_assoc R_target R_s _, mul_add V_s R_target _,
            mul_comm V_s R_target, add_comm (R_target * V_s) _, add_sub_cancel]
    _ = ((G_base + G_new) * (R_target * V_s) + V_s) * R_s := by
        rw [mul_add V_s R_s _, add_comm (V_s * R_s) _, add_mul _ V_s R_s, mul_comm (R_s * R_target) (G_base + G_new),
            ← mul_assoc V_s (G_base + G_new) (R_s * R_target), mul_comm V_s (G_base + G_new),
            mul_assoc (G_base + G_new) V_s (R_s * R_target), mul_comm R_s R_target,
            ← mul_assoc V_s R_target R_s, mul_comm V_s R_target,
            ← mul_assoc (G_base + G_new) (R_target * V_s) R_s]
    _ = (((G_base + G_new) * ((R_target * V_s) / D) + V_s / D) * R_s) * D := by
        rw [mul_assoc _ R_s D, mul_comm R_s D, ← mul_assoc _ D R_s, add_mul _ _ D,
            mul_assoc (G_base + G_new) _ D, div_mul_cancel _ hD_ne, div_mul_cancel _ hD_ne]

/-- Skew 5-branch linear Wheatstone bridge transfer-current drop (`G_1 * G_4 < G_2 * G_3`):
    inserting `G_m > 0` boosts total source current while dropping target arm-4 current! -/
theorem m97_wheatstone_skew_bridge_target_arm_current_drop
    {G_1 G_2 G_3 G_4 G_m V_in : F}
    (h1 : (0 : F) < G_1) (h2 : (0 : F) < G_2) (h3 : (0 : F) < G_3) (h4 : (0 : F) < G_4)
    (hm : (0 : F) < G_m) (hV : (0 : F) < V_in) (h_skew : G_1 * G_4 < G_2 * G_3) :
    let w_m : m97_WheatstoneBridge F := { G_1 := G_1, G_2 := G_2, G_3 := G_3, G_4 := G_4, G_m := G_m }
    let w_0 : m97_WheatstoneBridge F := { G_1 := G_1, G_2 := G_2, G_3 := G_3, G_4 := G_4, G_m := 0 }
    (m97_wheatstoneInputCurrent w_0 V_in < m97_wheatstoneInputCurrent w_m V_in) ∧
    (G_4 * m97_wheatstoneNodeB w_m V_in < G_4 * m97_wheatstoneNodeB w_0 V_in) := by
  dsimp only
  let w_m : m97_WheatstoneBridge F := { G_1 := G_1, G_2 := G_2, G_3 := G_3, G_4 := G_4, G_m := G_m }
  let w_0 : m97_WheatstoneBridge F := { G_1 := G_1, G_2 := G_2, G_3 := G_3, G_4 := G_4, G_m := 0 }
  have hsm := m97_wheatstone_schur_conductance_increment w_m h1 h2 h3 h4 (le_of_lt hm)
  have hs0 := m97_wheatstone_schur_conductance_increment w_0 h1 h2 h3 h4 (le_refl 0)
  have h_g0 : m97_wheatstoneDrivingConductance w_0 = m97_wheatstoneOpenConductance w_m := by
    rw [hs0.2]
    show m97_wheatstoneOpenConductance w_m +
      ((0 : F) * sq (G_1 * G_4 - G_2 * G_3)) / (m97_wheatstoneDet w_0 * ((G_1 + G_2) * (G_3 + G_4))) =
      m97_wheatstoneOpenConductance w_m
    rw [zero_mul, div_eq_mul_inv, zero_mul, add_zero]
  have hcr_ne : G_1 * G_4 - G_2 * G_3 ≠ 0 := fun hz => OrderedField.lt_irrefl _ ((sub_eq_zero_iff.mp hz) ▸ h_skew)
  have hdet_m : (0 : F) < m97_wheatstoneDet w_m := m97_wheatstone_det_pos w_m h1 h2 h3 h4 (le_of_lt hm)
  have h_g_lt : m97_wheatstoneDrivingConductance w_0 < m97_wheatstoneDrivingConductance w_m := by
    apply lt_of_sub_pos
    rw [hsm.2, h_g0, add_comm (m97_wheatstoneOpenConductance w_m) _, add_sub_cancel]
    exact div_pos (OrderedField.mul_pos hm (sq_pos_of_ne_zero hcr_ne))
      (OrderedField.mul_pos hdet_m (OrderedField.mul_pos (add_pos h1 h2) (add_pos h3 h4)))
  have h_in_lt : m97_wheatstoneInputCurrent w_0 V_in < m97_wheatstoneInputCurrent w_m V_in := by
    rw [hs0.1 V_in, hsm.1 V_in]; exact mul_lt_mul_of_pos_right h_g_lt hV
  refine ⟨h_in_lt, mul_lt_mul_of_pos_left ?_ h4⟩
  have hdet_0 : (0 : F) < m97_wheatstoneDet w_0 := m97_wheatstone_det_pos w_0 h1 h2 h3 h4 (le_refl 0)
  have hkcl_m := (m97_wheatstone_nodal_kcl_exact w_m V_in (ne_of_gt hdet_m)).2
  have hkcl_0 := (m97_wheatstone_nodal_kcl_exact w_0 V_in (ne_of_gt hdet_0)).2
  have hsR_pos : (0 : F) < G_3 + G_4 := add_pos h3 h4
  have hvB_0 : (G_3 + G_4) * m97_wheatstoneNodeB w_0 V_in = G_3 * V_in := by
    have h0 := hkcl_0
    change -((0 : F) * m97_wheatstoneNodeA w_0 V_in) +
      (G_3 + G_4 + 0) * m97_wheatstoneNodeB w_0 V_in = G_3 * V_in at h0
    rw [zero_mul, neg_zero, zero_add, add_zero] at h0
    exact h0
  have hkB_m : (G_3 + G_4) * m97_wheatstoneNodeB w_m V_in -
      m97_wheatstoneBridgeCurrent w_m V_in = G_3 * V_in := by
    unfold m97_wheatstoneBridgeCurrent
    rw [mul_sub G_m, sub_eq_add_neg ((G_3 + G_4) * _), neg_sub, sub_eq_add_neg (G_m * m97_wheatstoneNodeB w_m V_in),
        add_comm (G_m * m97_wheatstoneNodeB w_m V_in) _, ← add_assoc,
        add_comm ((G_3 + G_4) * _) (-(G_m * _)), add_assoc, ← add_mul (G_3 + G_4) G_m _]
    exact hkcl_m
  have hvB_m : (G_3 + G_4) * m97_wheatstoneNodeB w_m V_in =
      G_3 * V_in + m97_wheatstoneBridgeCurrent w_m V_in := by
    rw [← hkB_m, sub_add_cancel]
  have him_eq := (m97_wheatstone_bridge_voltage_and_current_exact w_m V_in (ne_of_gt hdet_m)).2
  have h_neg_im_pos : (0 : F) < -(m97_wheatstoneBridgeCurrent w_m V_in) := by
    rw [him_eq]
    change (0 : F) < -((G_m * ((G_1 * G_4 - G_2 * G_3) * V_in)) / m97_wheatstoneDet w_m)
    have h_neg_div : -((G_m * ((G_1 * G_4 - G_2 * G_3) * V_in)) / m97_wheatstoneDet w_m) =
        (G_m * ((G_2 * G_3 - G_1 * G_4) * V_in)) / m97_wheatstoneDet w_m := by
      apply eq_of_mul_right_cancel (ne_of_gt hdet_m)
      rw [neg_mul, div_mul_cancel _ (ne_of_gt hdet_m), div_mul_cancel _ (ne_of_gt hdet_m),
          ← neg_sub (G_1 * G_4) (G_2 * G_3), neg_mul, mul_neg]
    rw [h_neg_div]
    exact div_pos (OrderedField.mul_pos hm (OrderedField.mul_pos (sub_pos_of_lt h_skew) hV)) hdet_m
  have h_mul_lt : (G_3 + G_4) * m97_wheatstoneNodeB w_m V_in <
      (G_3 + G_4) * m97_wheatstoneNodeB w_0 V_in := by
    apply lt_of_sub_pos
    rw [hvB_0, hvB_m, sub_eq_add_neg (G_3 * V_in), neg_add, ← add_assoc, add_neg_cancel, zero_add]
    exact h_neg_im_pos
  have hd := m97_div_lt_div_right h_mul_lt hsR_pos
  rw [mul_comm (G_3 + G_4) (m97_wheatstoneNodeB w_m V_in), mul_div_cancel_right _ (ne_of_gt hsR_pos),
      mul_comm (G_3 + G_4) (m97_wheatstoneNodeB w_0 V_in),
      mul_div_cancel_right _ (ne_of_gt hsR_pos)] at hd
  exact hd

/-- **Flagship 5 (`invented_m97_purely_linear_transfer_current_braess_paradox`)**:
    **Purely Linear Passive 3-Port Transfer-Current Braess Paradox (Zero Diodes!)**:
    Adding positive conductance `G_new > 0` in a `100%` linear positive resistor network
    strictly INCREASES total source current (`Is_0 < Is_1`), yet strictly DECREASES target
    current (`It_1 < It_0`) and target load power (`Pt_1 < Pt_0`)! -/
theorem invented_m97_purely_linear_transfer_current_braess_paradox
    {V_s R_s R_target G_base G_new : F}
    (hVs : (0 : F) < V_s) (hRs : (0 : F) < R_s) (hRt : (0 : F) < R_target)
    (hGb : (0 : F) ≤ G_base) (hGn : (0 : F) < G_new) :
    let It_0 := m97_linearDividerTargetCurrent V_s R_s R_target G_base 0
    let It_1 := m97_linearDividerTargetCurrent V_s R_s R_target G_base G_new
    let Pt_0 := m97_linearDividerTargetPower V_s R_s R_target G_base 0
    let Pt_1 := m97_linearDividerTargetPower V_s R_s R_target G_base G_new
    let Is_0 := m97_linearDividerSourceCurrent V_s R_s R_target G_base 0
    let Is_1 := m97_linearDividerSourceCurrent V_s R_s R_target G_base G_new
    (Is_1 = (G_base + G_new) * m97_linearDividerTapVoltage V_s R_s R_target G_base G_new + It_1) ∧
    (Is_0 < Is_1) ∧ (It_1 < It_0) ∧ (Pt_1 < Pt_0) := by
  dsimp only
  have hkcl1 := m97_linear_divider_kcl_exact (V_s := V_s) hRs hRt hGb (le_of_lt hGn)
  have hkcl0 := m97_linear_divider_kcl_exact (V_s := V_s) hRs hRt hGb (le_refl 0)
  let D0 := R_s + R_target + (R_s * R_target) * (G_base + 0)
  let D1 := R_s + R_target + (R_s * R_target) * (G_base + G_new)
  have hD0_pos : (0 : F) < D0 := add_pos_of_pos_of_nonneg (add_pos hRs hRt)
    (mul_nonneg (le_of_lt (OrderedField.mul_pos hRs hRt)) (add_nonneg hGb (le_refl 0)))
  have hD_lt : D0 < D1 := by
    apply lt_of_sub_pos
    have h_sub : D1 - D0 = (R_s * R_target) * G_new := by
      dsimp only [D1, D0]
      rw [add_comm (R_s + R_target) ((R_s * R_target) * (G_base + G_new)),
          m97_add_sub_add_cancel, ← mul_sub, add_zero, add_comm G_base G_new, add_sub_cancel]
    rw [h_sub]; exact OrderedField.mul_pos (OrderedField.mul_pos hRs hRt) hGn
  have hIt_lt : m97_linearDividerTargetCurrent V_s R_s R_target G_base G_new <
      m97_linearDividerTargetCurrent V_s R_s R_target G_base 0 :=
    m97_div_lt_div_of_pos_of_lt_denom hVs hD0_pos hD_lt
  have hIt1_pos : (0 : F) < m97_linearDividerTargetCurrent V_s R_s R_target G_base G_new :=
    div_pos hVs (OrderedField.lt_trans hD0_pos hD_lt)
  have hIt0_pos : (0 : F) < m97_linearDividerTargetCurrent V_s R_s R_target G_base 0 :=
    OrderedField.lt_trans hIt1_pos hIt_lt
  have hPt_lt : m97_linearDividerTargetPower V_s R_s R_target G_base G_new <
      m97_linearDividerTargetPower V_s R_s R_target G_base 0 := by
    unfold m97_linearDividerTargetPower sq
    exact mul_lt_mul_of_pos_left (OrderedField.lt_trans (mul_lt_mul_of_pos_right hIt_lt hIt1_pos)
        (mul_lt_mul_of_pos_left hIt_lt hIt0_pos)) hRt
  have hIs_lt : m97_linearDividerSourceCurrent V_s R_s R_target G_base 0 <
      m97_linearDividerSourceCurrent V_s R_s R_target G_base G_new := by
    unfold m97_linearDividerSourceCurrent
    refine m97_div_lt_div_right ?_ hRs
    rw [hkcl0.1, hkcl1.1]; apply lt_of_sub_pos
    rw [sub_eq_add_neg (V_s - _) (V_s - _), neg_sub, add_comm (V_s - _) _, sub_add_sub_cancel _ V_s _]
    exact sub_pos_of_lt (mul_lt_mul_of_pos_left hIt_lt hRt)
  exact ⟨hkcl1.2, hIs_lt, hIt_lt, hPt_lt⟩

/-! ### Part V: Kelvin 4-Wire Sense Topology & Van der Pauw 4-Probe Sheet Reciprocity -/

/-- 4-terminal Kelvin (`Force+/Force-, Sense+/Sense-`) graph around `R_dut`. -/
structure m97_KelvinFourWireNetwork (F : Type u) where
  R_dut : F
  R_f1  : F
  R_f2  : F
  R_s1  : F
  R_s2  : F

/-- 2-wire terminal voltage drop across `Force+` and `Force-` when `i_sense = 0`. -/
def m97_kelvinTwoWireVoltage (k : m97_KelvinFourWireNetwork F) (I_force : F) : F :=
  k.R_f1 * I_force + k.R_dut * I_force + k.R_f2 * I_force

/-- 4-wire `Sense+ / Sense-` voltmeter voltage drop given `I_force` and `i_sense`. -/
def m97_kelvinSenseVoltage (k : m97_KelvinFourWireNetwork F) (I_force i_sense : F) : F :=
  k.R_dut * (I_force - i_sense) - (k.R_s1 + k.R_s2) * i_sense

/-- Exact sense-loop current drawn by a finite-impedance voltmeter `R_vm`. -/
def m97_kelvinFiniteVmCurrent (k : m97_KelvinFourWireNetwork F) (R_vm I_force : F) : F :=
  (k.R_dut * I_force) / (k.R_dut + k.R_s1 + k.R_s2 + R_vm)

/-- 2-wire measurement strictly overestimates `R_dut` by parasitic lead error `R_f1 + R_f2 > 0`. -/
theorem m97_kelvin_two_wire_positive_lead_error (k : m97_KelvinFourWireNetwork F)
    {I_force : F} (hI : I_force ≠ 0) (hf_pos : (0 : F) < k.R_f1 + k.R_f2) :
    (m97_kelvinTwoWireVoltage k I_force / I_force = k.R_dut + (k.R_f1 + k.R_f2)) ∧
    (k.R_dut < m97_kelvinTwoWireVoltage k I_force / I_force) := by
  have h_eq : m97_kelvinTwoWireVoltage k I_force / I_force = k.R_dut + (k.R_f1 + k.R_f2) := by
    unfold m97_kelvinTwoWireVoltage
    rw [add_comm (k.R_f1 * I_force) (k.R_dut * I_force),
        add_assoc (k.R_dut * I_force) (k.R_f1 * I_force) (k.R_f2 * I_force),
        ← add_mul k.R_f1 k.R_f2 I_force, ← add_mul k.R_dut _ I_force, mul_div_cancel_right _ hI]
  refine ⟨h_eq, ?_⟩
  apply lt_of_sub_pos; rw [h_eq, add_comm k.R_dut _, add_sub_cancel]; exact hf_pos

/-- Exact KVL balance of the sense loop under finite voltmeter impedance `R_vm`. -/
theorem m97_kelvin_finite_voltmeter_kvl_balance (k : m97_KelvinFourWireNetwork F)
    {R_vm : F} (I_force : F)
    (hdut : (0 : F) < k.R_dut) (hs1 : (0 : F) ≤ k.R_s1) (hs2 : (0 : F) ≤ k.R_s2) (hvm : (0 : F) < R_vm) :
    let i_s := m97_kelvinFiniteVmCurrent k R_vm I_force
    m97_kelvinSenseVoltage k I_force i_s = R_vm * i_s := by
  dsimp only
  let D := k.R_dut + k.R_s1 + k.R_s2 + R_vm
  have hD_ne : D ≠ 0 := ne_of_gt (add_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hdut hs1) hs2) hvm)
  apply eq_of_mul_right_cancel hD_ne
  unfold m97_kelvinSenseVoltage m97_kelvinFiniteVmCurrent
  change (k.R_dut * (I_force - (k.R_dut * I_force) / D) -
    (k.R_s1 + k.R_s2) * ((k.R_dut * I_force) / D)) * D = (R_vm * ((k.R_dut * I_force) / D)) * D
  rw [mul_assoc R_vm ((k.R_dut * I_force) / D) D, div_mul_cancel _ hD_ne,
      sub_mul, mul_assoc (k.R_s1 + k.R_s2) ((k.R_dut * I_force) / D) D, div_mul_cancel _ hD_ne,
      mul_sub k.R_dut I_force ((k.R_dut * I_force) / D), sub_mul,
      mul_assoc k.R_dut ((k.R_dut * I_force) / D) D, div_mul_cancel _ hD_ne,
      mul_comm (k.R_dut * I_force) D]
  have hD_split : D = (R_vm + (k.R_s1 + k.R_s2)) + k.R_dut := by
    dsimp only [D]
    rw [add_assoc k.R_dut k.R_s1 k.R_s2, add_comm (k.R_dut + (k.R_s1 + k.R_s2)) R_vm,
        ← add_assoc R_vm k.R_dut (k.R_s1 + k.R_s2),
        add_assoc R_vm (k.R_s1 + k.R_s2) k.R_dut, add_comm (k.R_s1 + k.R_s2) k.R_dut,
        ← add_assoc R_vm k.R_dut (k.R_s1 + k.R_s2)]
  rw [hD_split, add_mul (R_vm + (k.R_s1 + k.R_s2)) k.R_dut (k.R_dut * I_force),
      add_sub_cancel, add_mul R_vm (k.R_s1 + k.R_s2) (k.R_dut * I_force), add_sub_cancel]

/-- **Flagship 6 (`invented_m97_kelvin_four_wire_sense_topology_exact_lead_resistance_cancellation`)**:
    1. Infinite-impedance voltmeter (`i_sense = 0`): `V_sense / I_force = R_dut` (`0` lead error);
    2. 2-wire topology suffers strictly positive error `R_f1 + R_f2 > 0`; AND
    3. Finite voltmeter impedance `R_vm > 0`: `R_meas = (R_dut * R_vm) / (R_dut + R_s1 + R_s2 + R_vm)`. -/
theorem invented_m97_kelvin_four_wire_sense_topology_exact_lead_resistance_cancellation
    (k : m97_KelvinFourWireNetwork F) {I_force R_vm : F}
    (hdut : (0 : F) < k.R_dut) (hs1 : (0 : F) ≤ k.R_s1) (hs2 : (0 : F) ≤ k.R_s2)
    (hI : I_force ≠ 0) (hvm : (0 : F) < R_vm) :
    (m97_kelvinSenseVoltage k I_force 0 / I_force = k.R_dut) ∧ ((0 : F) < k.R_f1 + k.R_f2 →
      m97_kelvinTwoWireVoltage k I_force / I_force - k.R_dut = k.R_f1 + k.R_f2 ∧
      k.R_dut < m97_kelvinTwoWireVoltage k I_force / I_force) ∧
    (let i_s := m97_kelvinFiniteVmCurrent k R_vm I_force
     m97_kelvinSenseVoltage k I_force i_s = R_vm * i_s ∧
     m97_kelvinSenseVoltage k I_force i_s / I_force =
       (k.R_dut * R_vm) / (k.R_dut + k.R_s1 + k.R_s2 + R_vm)) := by
  have h_ideal : m97_kelvinSenseVoltage k I_force 0 / I_force = k.R_dut := by
    unfold m97_kelvinSenseVoltage; rw [sub_zero, mul_zero, sub_zero, mul_div_cancel_right _ hI]
  have h_2w : (0 : F) < k.R_f1 + k.R_f2 →
      m97_kelvinTwoWireVoltage k I_force / I_force - k.R_dut = k.R_f1 + k.R_f2 ∧
      k.R_dut < m97_kelvinTwoWireVoltage k I_force / I_force := by
    intro hf_pos
    have h2 := m97_kelvin_two_wire_positive_lead_error k hI hf_pos
    refine ⟨?_, h2.2⟩; rw [h2.1, add_comm k.R_dut _, add_sub_cancel]
  refine ⟨h_ideal, h_2w, ?_⟩
  dsimp only
  have hkvl := m97_kelvin_finite_voltmeter_kvl_balance k I_force hdut hs1 hs2 hvm
  refine ⟨hkvl, ?_⟩
  rw [hkvl]; unfold m97_kelvinFiniteVmCurrent
  let D := k.R_dut + k.R_s1 + k.R_s2 + R_vm
  have hD_ne : D ≠ 0 := ne_of_gt (add_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hdut hs1) hs2) hvm)
  apply eq_of_mul_right_cancel (mul_ne_zero hI hD_ne)
  calc ((R_vm * ((k.R_dut * I_force) / D)) / I_force) * (I_force * D)
    _ = R_vm * (((k.R_dut * I_force) / D) * D) := by
        rw [← mul_assoc _ I_force D, div_mul_cancel _ hI, mul_assoc]
    _ = ((k.R_dut * R_vm) / D) * (I_force * D) := by
        rw [div_mul_cancel _ hD_ne, ← mul_assoc R_vm k.R_dut I_force, mul_comm R_vm k.R_dut,
            mul_comm I_force D, ← mul_assoc ((k.R_dut * R_vm) / D) D I_force, div_mul_cancel _ hD_ne]

/-- 4-boundary-contact conductive sheet represented by its `4 × 4` Green/transimpedance coupling. -/
structure m97_FourProbeSheet (F : Type u) where
  Z : Fin 4 → Fin 4 → F

/-- Cyclic contact-index shift `(0 → 1 → 2 → 3 → 0)` around the 4-probe sheet perimeter. -/
def m97_cyclicNextProbe (p : Fin 4) : Fin 4 :=
  if p.val = 0 then ⟨1, by decide⟩
  else if p.val = 1 then ⟨2, by decide⟩
  else if p.val = 2 then ⟨3, by decide⟩
  else ⟨0, by decide⟩

/-- 4-probe potential difference `V_{c,d} = v_c - v_d` induced by current `I_drive` (`a → b`). -/
def m97_fourProbeInducedVoltage (s : m97_FourProbeSheet F) (a b c d : Fin 4) (I_drive : F) : F :=
  ((s.Z c a - s.Z c b) - (s.Z d a - s.Z d b)) * I_drive

/-- 4-probe Van der Pauw transfer resistance `R_{ab,cd} = V_{cd} / I_{ab}`. -/
def m97_vanDerPauwTransferR (s : m97_FourProbeSheet F) (a b c d : Fin 4) : F :=
  (s.Z c a - s.Z c b) - (s.Z d a - s.Z d b)

/-- **General 4-Probe Current–Voltage Reciprocity** (`V_{cd} / I_{ab} = V_{ab} / I_{cd}`). -/
theorem m97_van_der_pauw_general_reciprocity (s : m97_FourProbeSheet F)
    (h_sym : ∀ p q : Fin 4, s.Z p q = s.Z q p)
    (a b c d : Fin 4) {I_ab I_cd : F} (hI_ab : I_ab ≠ 0) (hI_cd : I_cd ≠ 0) :
    (m97_vanDerPauwTransferR s a b c d = m97_vanDerPauwTransferR s c d a b) ∧
    (m97_fourProbeInducedVoltage s a b c d I_ab / I_ab =
      m97_fourProbeInducedVoltage s c d a b I_cd / I_cd) := by
  have h_rec : m97_vanDerPauwTransferR s a b c d = m97_vanDerPauwTransferR s c d a b := by
    unfold m97_vanDerPauwTransferR
    rw [h_sym c a, h_sym c b, h_sym d a, h_sym d b, sub_eq_add_neg (s.Z a c - s.Z b c), neg_sub,
        sub_eq_add_neg (s.Z a c), sub_eq_add_neg (s.Z b d),
        add_comm (s.Z b d) (-(s.Z a d)), add_add_add_comm,
        ← sub_eq_add_neg (s.Z a c), add_comm (-(s.Z b c)) (s.Z b d),
        ← sub_eq_add_neg (s.Z b d), ← neg_sub (s.Z b c) (s.Z b d), ← sub_eq_add_neg]
  refine ⟨h_rec, ?_⟩
  unfold m97_fourProbeInducedVoltage
  rw [mul_div_cancel_right _ hI_ab, mul_div_cancel_right _ hI_cd]
  exact h_rec

/-- Symmetric Van der Pauw exponential-sum collapse (`x_vert = x_horiz ∧ x_vert + x_horiz = 1 → x = 1/2`). -/
theorem m97_van_der_pauw_symmetric_exp_half_collapse {x_vert x_horiz : F}
    (h_eq : x_vert = x_horiz) (h_vdp_law : x_vert + x_horiz = 1) :
    x_vert = (1 : F) / 2 ∧ x_horiz = (1 : F) / 2 := by
  have hx : x_vert = (1 : F) / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero]
    calc x_vert * 2 = x_vert * (1 + 1) := rfl
      _ = x_vert + x_horiz := by rw [mul_add, mul_one, ← h_eq]
      _ = 1 := h_vdp_law
  exact ⟨hx, h_eq.symm.trans hx⟩

/-- **Flagship 7 (`invented_m97_van_der_pauw_symmetric_four_probe_sheet_resistance_topology`)**:
    Proves exact reciprocity `V_{CD} / I_{AB} = V_{AB} / I_{CD}`, cyclic contact-permutation
    invariance `R_{AB,CD} = R_{BC,DA} = R_{CD,AB} = R_{DA,BC}`, and symmetric sheet collapse! -/
theorem invented_m97_van_der_pauw_symmetric_four_probe_sheet_resistance_topology
    (s : m97_FourProbeSheet F) (h_rec_Z : ∀ p q : Fin 4, s.Z p q = s.Z q p)
    (h_cyc_Z : ∀ p q : Fin 4, s.Z (m97_cyclicNextProbe p) (m97_cyclicNextProbe q) = s.Z p q)
    {I_AB I_CD : F} (hI_AB : I_AB ≠ 0) (hI_CD : I_CD ≠ 0) :
    let pA : Fin 4 := ⟨0, by decide⟩; let pB : Fin 4 := ⟨1, by decide⟩
    let pC : Fin 4 := ⟨2, by decide⟩; let pD : Fin 4 := ⟨3, by decide⟩
    (m97_fourProbeInducedVoltage s pA pB pC pD I_AB / I_AB =
      m97_fourProbeInducedVoltage s pC pD pA pB I_CD / I_CD) ∧
    (m97_vanDerPauwTransferR s pB pC pD pA = m97_vanDerPauwTransferR s pA pB pC pD) ∧
    (m97_vanDerPauwTransferR s pC pD pA pB = m97_vanDerPauwTransferR s pA pB pC pD) ∧
    (m97_vanDerPauwTransferR s pD pA pB pC = m97_vanDerPauwTransferR s pA pB pC pD) ∧ (∀ exp_neg_pi_over_Rs : F → F,
      exp_neg_pi_over_Rs (m97_vanDerPauwTransferR s pA pB pC pD) +
        exp_neg_pi_over_Rs (m97_vanDerPauwTransferR s pB pC pD pA) = 1 →
      exp_neg_pi_over_Rs (m97_vanDerPauwTransferR s pA pB pC pD) = (1 : F) / 2) := by
  dsimp only
  let pA : Fin 4 := ⟨0, by decide⟩; let pB : Fin 4 := ⟨1, by decide⟩
  let pC : Fin 4 := ⟨2, by decide⟩; let pD : Fin 4 := ⟨3, by decide⟩
  have h_step : ∀ a b c d : Fin 4,
      m97_vanDerPauwTransferR s (m97_cyclicNextProbe a) (m97_cyclicNextProbe b)
        (m97_cyclicNextProbe c) (m97_cyclicNextProbe d) = m97_vanDerPauwTransferR s a b c d := by
    intro a b c d; unfold m97_vanDerPauwTransferR
    rw [h_cyc_Z c a, h_cyc_Z c b, h_cyc_Z d a, h_cyc_Z d b]
  have hsA : m97_cyclicNextProbe pA = pB := rfl
  have hsB : m97_cyclicNextProbe pB = pC := rfl
  have hsC : m97_cyclicNextProbe pC = pD := rfl
  have hsD : m97_cyclicNextProbe pD = pA := rfl
  have h_rot1 : m97_vanDerPauwTransferR s pB pC pD pA = m97_vanDerPauwTransferR s pA pB pC pD := by
    rw [← hsA, ← hsB, ← hsC, ← hsD]; exact h_step pA pB pC pD
  have h_rot2 : m97_vanDerPauwTransferR s pC pD pA pB = m97_vanDerPauwTransferR s pA pB pC pD := by
    have h := h_step pB pC pD pA
    rw [hsB, hsC, hsD, hsA] at h
    exact h.trans h_rot1
  have h_rot3 : m97_vanDerPauwTransferR s pD pA pB pC = m97_vanDerPauwTransferR s pA pB pC pD := by
    have h := h_step pC pD pA pB
    rw [hsC, hsD, hsA, hsB] at h
    exact h.trans h_rot2
  refine ⟨(m97_van_der_pauw_general_reciprocity s h_rec_Z pA pB pC pD hI_AB hI_CD).2,
          h_rot1, h_rot2, h_rot3, ?_⟩
  intro exp_fn h_sum
  exact (m97_van_der_pauw_symmetric_exp_half_collapse (congrArg exp_fn h_rot1.symm) h_sum).1

/-! ### Part VI: NASA Anderson Current-Loop Linearization & Blumlein All-Pass Symmetric Lattice -/

/-- Normalized differential voltage `ΔV / V_in` of a single-active-arm quarter-bridge. -/
def m97_quarterBridgeNormOutput (R_0 dR : F) : F := (R_0 + dR) / (2 * R_0 + dR) - (1 : F) / 2
/-- Dual-subtractor output `V_out = V_sensor_kelvin - V_ref_kelvin` of the Anderson Current Loop. -/
def m97_andersonLoopOutput (I_ref R_0 dR : F) : F := ((R_0 + dR) * I_ref) - (R_0 * I_ref)
/-- Exact closed-form compression law `ΔV / V_in = dR / (4 R_0 + 2 dR)` and quadratic distortion error. -/
theorem m97_quarter_bridge_nonlinear_compression_error {R_0 dR : F}
    (hR0 : (0 : F) < R_0) (h_arm : (0 : F) < 2 * R_0 + dR) :
    (m97_quarterBridgeNormOutput R_0 dR = dR / (4 * R_0 + 2 * dR)) ∧
    (dR / (4 * R_0) - m97_quarterBridgeNormOutput R_0 dR =
      sq dR / ((2 * R_0) * (4 * R_0 + 2 * dR))) ∧
    (dR ≠ 0 → m97_quarterBridgeNormOutput R_0 dR < dR / (4 * R_0)) := by
  have harm_ne : 2 * R_0 + dR ≠ 0 := ne_of_gt h_arm
  have h22 : (2 : F) * 2 = 4 := by
    calc (2 : F) * 2 = 1 * 2 + 1 * 2 := add_mul 1 1 2
      _ = 4 := by rw [one_mul]; rfl
  have h_denom_2 : (2 * R_0 + dR) * 2 = 4 * R_0 + 2 * dR := by
    rw [add_mul (2 * R_0) dR 2, mul_comm (2 * R_0) 2, ← mul_assoc 2 2 R_0, h22, mul_comm dR 2]
  have h_closed : m97_quarterBridgeNormOutput R_0 dR = dR / (4 * R_0 + 2 * dR) := by
    unfold m97_quarterBridgeNormOutput
    rw [m97_div_sub_div harm_ne two_ne_zero, h_denom_2, one_mul]
    have h2dR : dR * 2 = dR + dR := by show dR * (1 + 1) = dR + dR; rw [mul_add, mul_one]
    rw [add_mul R_0 dR 2, mul_comm R_0 2, h2dR, add_comm (2 * R_0) (dR + dR), m97_add_sub_add_cancel, add_sub_cancel]
  have h4R0_ne : 4 * R_0 ≠ 0 := ne_of_gt (OrderedField.mul_pos four_pos hR0)
  have h42_pos : (0 : F) < 4 * R_0 + 2 * dR := by
    rw [← h_denom_2]; exact OrderedField.mul_pos h_arm two_pos
  have h42_ne : 4 * R_0 + 2 * dR ≠ 0 := ne_of_gt h42_pos
  have h2R0_ne : 2 * R_0 ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hR0)
  have h_err : dR / (4 * R_0) - m97_quarterBridgeNormOutput R_0 dR =
      sq dR / ((2 * R_0) * (4 * R_0 + 2 * dR)) := by
    rw [h_closed, m97_div_sub_div h4R0_ne h42_ne]
    have h_num : dR * (4 * R_0 + 2 * dR) - dR * (4 * R_0) = 2 * sq dR := by
      unfold sq
      rw [mul_add dR (4 * R_0) (2 * dR), add_comm (dR * (4 * R_0)) _, add_sub_cancel,
          ← mul_assoc dR 2 dR, mul_comm dR 2, mul_assoc 2 dR dR]
    have h4_22 : (4 * R_0) * (4 * R_0 + 2 * dR) = 2 * ((2 * R_0) * (4 * R_0 + 2 * dR)) := by
      rw [← h22, mul_assoc 2 2 R_0, mul_assoc 2 (2 * R_0) _]
    rw [h_num, h4_22]
    have hden2 : (2 * R_0) * (4 * R_0 + 2 * dR) ≠ 0 := mul_ne_zero h2R0_ne h42_ne
    apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero hden2)
    rw [div_mul_cancel _ (mul_ne_zero two_ne_zero hden2), mul_comm 2 ((2 * R_0) * (4 * R_0 + 2 * dR)),
        ← mul_assoc (sq dR / _) _ 2, div_mul_cancel _ hden2, mul_comm (sq dR) 2]
  refine ⟨h_closed, h_err, fun hdR_ne => ?_⟩
  apply lt_of_sub_pos; rw [h_err]
  exact div_pos (sq_pos_of_ne_zero hdR_ne) (OrderedField.mul_pos (OrderedField.mul_pos two_pos hR0) h42_pos)

/-- **Flagship 8 (`invented_m97_anderson_loop_current_source_wheatstone_linearization_topology`)**:
    Whereas standard voltage-driven quarter-bridges suffer `ΔV / V_in = ΔR / (4 R_0 + 2 ΔR)`
    compression, the dual **Anderson Current-Loop Topology** delivers **100% EXACT LINEAR output
    `V_out = I_ref * ΔR` for arbitrarily large `ΔR`**! -/
theorem invented_m97_anderson_loop_current_source_wheatstone_linearization_topology
    {R_0 dR I_ref : F} (hR0 : (0 : F) < R_0) (h_arm : (0 : F) < 2 * R_0 + dR) :
    (m97_quarterBridgeNormOutput R_0 dR = dR / (4 * R_0 + 2 * dR)) ∧
    (dR ≠ 0 → m97_quarterBridgeNormOutput R_0 dR < dR / (4 * R_0)) ∧
    (m97_andersonLoopOutput I_ref R_0 dR = I_ref * dR) ∧ (∀ dR2 c : F,
      m97_andersonLoopOutput I_ref R_0 (dR + dR2) =
        m97_andersonLoopOutput I_ref R_0 dR + m97_andersonLoopOutput I_ref R_0 dR2 ∧
      m97_andersonLoopOutput I_ref R_0 (c * dR) = c * m97_andersonLoopOutput I_ref R_0 dR) := by
  have hqb := m97_quarter_bridge_nonlinear_compression_error hR0 h_arm
  have h_lin : ∀ x : F, m97_andersonLoopOutput I_ref R_0 x = I_ref * x := by
    intro x; unfold m97_andersonLoopOutput
    rw [add_mul R_0 x I_ref, add_comm (R_0 * I_ref) (x * I_ref), add_sub_cancel, mul_comm]
  refine ⟨hqb.1, hqb.2.2, h_lin dR, fun dR2 c => ⟨?_, ?_⟩⟩
  · rw [h_lin (dR + dR2), h_lin dR, h_lin dR2, mul_add]
  · rw [h_lin (c * dR), h_lin dR, ← mul_assoc I_ref c dR, mul_comm I_ref c, mul_assoc]

/-- Positive output terminal potential `v_P` (`Out+`) of a Blumlein symmetric lattice (`Z_a Z_b = R_0²`). -/
def m97_blumleinNodeP (R_0 Z_a V_in : F) : F := (R_0 * V_in) / (R_0 + Z_a)
/-- Negative output terminal potential `v_N` (`Out-`) of a Blumlein symmetric lattice (`Z_a Z_b = R_0²`). -/
def m97_blumleinNodeN (R_0 Z_a V_in : F) : F := (Z_a * V_in) / (R_0 + Z_a)
/-- Total input port current `I_in = (V_in - v_P) / Z_a + (V_in - v_N) / Z_b` entering `In+`. -/
def m97_blumleinInputCurrent (R_0 Z_a Z_b V_in : F) : F :=
  (V_in - m97_blumleinNodeP R_0 Z_a V_in) / Z_a + (V_in - m97_blumleinNodeN R_0 Z_a V_in) / Z_b

/-- Exact 2-node KCL verification at `Out+` and `Out-` for the Blumlein symmetric lattice. -/
theorem m97_blumlein_lattice_nodal_kcl_exact {R_0 Z_a Z_b : F} (V_in : F)
    (hR0 : R_0 ≠ 0) (hZa : Z_a ≠ 0) (hZb : Z_b ≠ 0) (hsum : R_0 + Z_a ≠ 0) (h_dual : Z_a * Z_b = sq R_0) :
    let vP := m97_blumleinNodeP R_0 Z_a V_in; let vN := m97_blumleinNodeN R_0 Z_a V_in
    ((V_in - vP) / Z_a = vP / Z_b + (vP - vN) / R_0) ∧ ((V_in - vN) / Z_b + (vP - vN) / R_0 = vN / Z_a) ∧
    (m97_blumleinInputCurrent R_0 Z_a Z_b V_in = V_in / R_0) := by
  dsimp only
  let vP := m97_blumleinNodeP R_0 Z_a V_in; let vN := m97_blumleinNodeN R_0 Z_a V_in
  have h_in_sub_vP : V_in - vP = vN := by
    apply eq_of_mul_right_cancel hsum; unfold vP vN m97_blumleinNodeP m97_blumleinNodeN
    rw [sub_mul, div_mul_cancel _ hsum, div_mul_cancel _ hsum, mul_add V_in R_0 Z_a,
        mul_comm V_in R_0, mul_comm V_in Z_a, add_comm (R_0 * V_in) (Z_a * V_in), add_sub_cancel]
  have h_in_sub_vN : V_in - vN = vP := by
    apply eq_of_mul_right_cancel hsum; unfold vP vN m97_blumleinNodeP m97_blumleinNodeN
    rw [sub_mul, div_mul_cancel _ hsum, div_mul_cancel _ hsum,
        mul_add V_in R_0 Z_a, mul_comm V_in R_0, mul_comm V_in Z_a, add_sub_cancel]
  have h_vN_over_Za : vN / Z_a = V_in / (R_0 + Z_a) := by
    apply eq_of_mul_right_cancel (mul_ne_zero hZa hsum); unfold vN m97_blumleinNodeN
    calc (((Z_a * V_in) / (R_0 + Z_a)) / Z_a) * (Z_a * (R_0 + Z_a))
      _ = Z_a * V_in := by rw [← mul_assoc _ Z_a _, div_mul_cancel _ hZa, div_mul_cancel _ hsum]
      _ = (V_in / (R_0 + Z_a)) * (Z_a * (R_0 + Z_a)) := by
          rw [mul_comm Z_a (R_0 + Z_a), ← mul_assoc (V_in / (R_0 + Z_a)) _ Z_a,
              div_mul_cancel _ hsum, mul_comm V_in Z_a]
  have hden : R_0 * (R_0 + Z_a) ≠ 0 := mul_ne_zero hR0 hsum
  have h_vP_over_Zb : vP / Z_b = (Z_a * V_in) / (R_0 * (R_0 + Z_a)) := by
    apply eq_of_mul_right_cancel (mul_ne_zero hZb hden); unfold vP m97_blumleinNodeP
    calc (((R_0 * V_in) / (R_0 + Z_a)) / Z_b) * (Z_b * (R_0 * (R_0 + Z_a)))
      _ = (((R_0 * V_in) / (R_0 + Z_a)) * (R_0 + Z_a)) * R_0 := by
          rw [← mul_assoc _ Z_b _, mul_comm R_0 (R_0 + Z_a), div_mul_cancel _ hZb, ← mul_assoc]
      _ = (sq R_0) * V_in := by
          unfold sq; rw [div_mul_cancel _ hsum, mul_comm (R_0 * V_in) R_0, mul_assoc]
      _ = ((Z_a * V_in) / (R_0 * (R_0 + Z_a))) * (Z_b * (R_0 * (R_0 + Z_a))) := by
          rw [← h_dual, mul_assoc Z_a Z_b V_in, mul_comm Z_b V_in, ← mul_assoc, mul_comm Z_b (R_0 * (R_0 + Z_a)),
              ← mul_assoc ((Z_a * V_in) / _) (R_0 * (R_0 + Z_a)) Z_b, div_mul_cancel _ hden]
  have h_load : (vP - vN) / R_0 = ((R_0 - Z_a) * V_in) / (R_0 * (R_0 + Z_a)) := by
    apply eq_of_mul_right_cancel hden
    rw [div_mul_cancel _ hden, ← mul_assoc ((vP - vN) / R_0) R_0 (R_0 + Z_a), div_mul_cancel _ hR0]
    unfold vP vN m97_blumleinNodeP m97_blumleinNodeN
    rw [sub_mul, div_mul_cancel _ hsum, div_mul_cancel _ hsum, sub_mul]
  have h_sum_out : (Z_a * V_in) / (R_0 * (R_0 + Z_a)) + ((R_0 - Z_a) * V_in) / (R_0 * (R_0 + Z_a)) =
      V_in / (R_0 + Z_a) := by
    apply eq_of_mul_right_cancel hden
    rw [add_mul, div_mul_cancel _ hden, div_mul_cancel _ hden, ← add_mul, add_comm Z_a (R_0 - Z_a),
        sub_add_cancel, mul_comm R_0 (R_0 + Z_a), ← mul_assoc (V_in / (R_0 + Z_a)) _ R_0,
        div_mul_cancel _ hsum, mul_comm V_in R_0]
  refine ⟨by rw [h_in_sub_vP, h_vN_over_Za, h_vP_over_Zb, h_load, h_sum_out],
          by rw [h_in_sub_vN, h_vP_over_Zb, h_load, h_vN_over_Za, h_sum_out], ?_⟩
  unfold m97_blumleinInputCurrent
  change (V_in - vP) / Z_a + (V_in - vN) / Z_b = V_in / R_0
  rw [h_in_sub_vP, h_vN_over_Za, h_in_sub_vN, h_vP_over_Zb]
  apply eq_of_mul_right_cancel hden
  rw [add_mul, mul_comm R_0 (R_0 + Z_a), ← mul_assoc (V_in / (R_0 + Z_a)) _ R_0,
      div_mul_cancel _ hsum, mul_comm (R_0 + Z_a) R_0, div_mul_cancel _ hden,
      mul_comm V_in R_0, ← add_mul R_0 Z_a V_in, ← mul_assoc (V_in / R_0) R_0 _,
      div_mul_cancel _ hR0, mul_comm V_in (R_0 + Z_a)]

/-- Purely reactive AC all-pass unit-magnitude identity `|R_0 - j X_a|² / |R_0 + j X_a|² = 1`. -/
theorem m97_blumlein_reactive_phasor_unit_magnitude {R_0 : F} (X_a : F) (hR0 : R_0 ≠ 0) :
    (sq R_0 + sq (-X_a)) / (sq R_0 + sq X_a) = 1 := by
  have h_sq_neg : sq (-X_a) = sq X_a := neg_mul_neg X_a X_a
  have hden_pos : (0 : F) < sq R_0 + sq X_a := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hR0) (sq_nonneg X_a)
  rw [h_sq_neg, div_eq_mul_inv]; exact mul_inv_cancel (ne_of_gt hden_pos)

/-- **Flagship 9 (`invented_m97_blumlein_symmetric_lattice_allpass_constant_impedance_topology`)**:
    When `Z_a * Z_b = sq R_0`, driving-point impedance equals `Z_in = R_0` identically regardless
    of `Z_a`, while voltage transfer ratio equals `(R_0 - Z_a) / (R_0 + Z_a)` (unit magnitude
    across all purely reactive `Z_a = j X_a`)! -/
theorem invented_m97_blumlein_symmetric_lattice_allpass_constant_impedance_topology
    {R_0 Z_a Z_b V_in : F}
    (hR0 : R_0 ≠ 0) (hZa : Z_a ≠ 0) (hZb : Z_b ≠ 0)
    (hsum : R_0 + Z_a ≠ 0) (hV : V_in ≠ 0) (h_dual : Z_a * Z_b = sq R_0) :
    let vP := m97_blumleinNodeP R_0 Z_a V_in; let vN := m97_blumleinNodeN R_0 Z_a V_in
    let I_in := m97_blumleinInputCurrent R_0 Z_a Z_b V_in
    ((V_in - vP) / Z_a = vP / Z_b + (vP - vN) / R_0) ∧ ((V_in - vN) / Z_b + (vP - vN) / R_0 = vN / Z_a) ∧
    (V_in / I_in = R_0) ∧ ((vP - vN) / V_in = (R_0 - Z_a) / (R_0 + Z_a)) ∧
    (∀ X_a : F, (sq R_0 + sq (-X_a)) / (sq R_0 + sq X_a) = 1) := by
  dsimp only
  have hkcl := m97_blumlein_lattice_nodal_kcl_exact V_in hR0 hZa hZb hsum h_dual
  have h_zin : V_in / m97_blumleinInputCurrent R_0 Z_a Z_b V_in = R_0 := by
    rw [hkcl.2.2]
    have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
    have hinv_ne : inv R_0 ≠ 0 := fun hz => h1_ne (by rw [← mul_inv_cancel hR0, hz, mul_zero])
    have hI_ne : V_in / R_0 ≠ 0 := by rw [div_eq_mul_inv]; exact mul_ne_zero hV hinv_ne
    apply eq_of_mul_right_cancel hI_ne
    rw [div_mul_cancel _ hI_ne, mul_comm R_0 (V_in / R_0), div_mul_cancel _ hR0]
  have h_tf : (m97_blumleinNodeP R_0 Z_a V_in - m97_blumleinNodeN R_0 Z_a V_in) / V_in =
      (R_0 - Z_a) / (R_0 + Z_a) := by
    apply eq_of_mul_right_cancel (mul_ne_zero hV hsum); unfold m97_blumleinNodeP m97_blumleinNodeN
    calc (((R_0 * V_in) / (R_0 + Z_a) - (Z_a * V_in) / (R_0 + Z_a)) / V_in) * (V_in * (R_0 + Z_a))
      _ = (R_0 - Z_a) * V_in := by
          rw [← mul_assoc _ V_in _, div_mul_cancel _ hV, sub_mul,
              div_mul_cancel _ hsum, div_mul_cancel _ hsum, ← sub_mul]
      _ = ((R_0 - Z_a) / (R_0 + Z_a)) * (V_in * (R_0 + Z_a)) := by
          rw [mul_comm V_in (R_0 + Z_a), ← mul_assoc _ (R_0 + Z_a) V_in, div_mul_cancel _ hsum]
  exact ⟨hkcl.1, hkcl.2.1, h_zin, h_tf, fun X_a => m97_blumlein_reactive_phasor_unit_magnitude X_a hR0⟩

/-! ### Part VII: Carey Foster & Maxwell–Wien AC/DC Bridge Duality, Bridged-T Synthesis, & Witness -/

/-- Minimal zero-axiom complex AC impedance / admittance phasor `re + j im` over `OrderedField F`. -/
structure m97_ComplexPhasor (F : Type u) where
  re : F
  im : F

/-- Complex multiplication `(a + j b) * (c + j d) = (a c - b d) + j (a d + b c)`. -/
def m97_cMul (z w : m97_ComplexPhasor F) : m97_ComplexPhasor F :=
  { re := z.re * w.re - z.im * w.im, im := z.re * w.im + z.im * w.re }

/-- Purely resistive AC impedance phasor `R + j 0`. -/
def m97_cReal (R : F) : m97_ComplexPhasor F := { re := R, im := 0 }
/-- Unknown series `R_x + j ω L_x` inductive coil impedance in Arm 2 of the Maxwell–Wien bridge. -/
def m97_maxwellUnknownCoilZ (R_x L_x omega : F) : m97_ComplexPhasor F := { re := R_x, im := omega * L_x }

/-- Opposite Arm-3 parallel `R_s || C_s` standard reference admittance `(1 / R_s) + j ω C_s`. -/
def m97_maxwellStandardRCAdmittance (R_s C_s omega : F) : m97_ComplexPhasor F :=
  { re := (1 : F) / R_s, im := omega * C_s }

/-- **Carey Foster DC Slide-Wire Swap Topological Cancellation**:
    Swapping `R_x ↔ R_s` cancels ratio arms `R_1, R_2` and wire length `L_wire`, giving `R_x - R_s = ρ(x_2 - x_1)`. -/
theorem m97_carey_foster_swap_eliminates_ratio_arms_and_wire_length
    {R_1 R_2 R_x R_s rho L_wire x_1 x_2 : F}
    (hR2 : R_2 ≠ 0) (hD1 : R_s + rho * (L_wire - x_1) ≠ 0)
    (hD2 : R_x + rho * (L_wire - x_2) ≠ 0) (hSum : R_x + R_s + rho * L_wire ≠ 0)
    (h_bal1 : R_1 / R_2 = (R_x + rho * x_1) / (R_s + rho * (L_wire - x_1)))
    (h_bal2 : R_1 / R_2 = (R_s + rho * x_2) / (R_x + rho * (L_wire - x_2))) :
    R_x - R_s = rho * (x_2 - x_1) := by
  let _ := hR2
  let D1 := R_s + rho * (L_wire - x_1); let D2 := R_x + rho * (L_wire - x_2)
  let S := R_x + R_s + rho * L_wire
  have h_s1 : (R_1 / R_2) + 1 = S / D1 := by
    rw [h_bal1]; apply eq_of_mul_right_cancel hD1
    rw [add_mul, div_mul_cancel _ hD1, one_mul, div_mul_cancel _ hD1]; dsimp only [D1, S]
    rw [mul_sub rho L_wire x_1, add_comm R_s (rho * L_wire - rho * x_1),
        ← add_assoc (R_x + rho * x_1) (rho * L_wire - rho * x_1) R_s,
        add_assoc R_x (rho * x_1) (rho * L_wire - rho * x_1),
        add_comm (rho * x_1) (rho * L_wire - rho * x_1), sub_add_cancel,
        add_comm (R_x + rho * L_wire) R_s, ← add_assoc R_s R_x _, add_comm R_s R_x]
  have h_s2 : (R_1 / R_2) + 1 = S / D2 := by
    rw [h_bal2]; apply eq_of_mul_right_cancel hD2
    rw [add_mul, div_mul_cancel _ hD2, one_mul, div_mul_cancel _ hD2]; dsimp only [D2, S]
    rw [mul_sub rho L_wire x_2, add_comm R_x (rho * L_wire - rho * x_2),
        ← add_assoc (R_s + rho * x_2) (rho * L_wire - rho * x_2) R_x,
        add_assoc R_s (rho * x_2) (rho * L_wire - rho * x_2),
        add_comm (rho * x_2) (rho * L_wire - rho * x_2), sub_add_cancel,
        add_comm (R_s + rho * L_wire) R_x, ← add_assoc R_x R_s _]
  have h_sd : S / D1 = S / D2 := h_s1.symm.trans h_s2
  have h_d_eq : D1 = D2 := by
    have h_mul : S * D2 = S * D1 := by
      calc S * D2 = ((S / D1) * D1) * D2 := by rw [div_mul_cancel S hD1]
        _ = ((S / D2) * D2) * D1 := by rw [h_sd, mul_assoc (S / D2) D1 D2, mul_comm D1 D2, ← mul_assoc]
        _ = S * D1 := by rw [div_mul_cancel S hD2]
    apply eq_of_mul_right_cancel hSum; rw [mul_comm D1 S, mul_comm D2 S]; exact h_mul.symm
  dsimp only [D1, D2] at h_d_eq
  rw [mul_sub rho L_wire x_1, mul_sub rho L_wire x_2] at h_d_eq
  apply add_right_cancel (c := R_s + (rho * L_wire - rho * x_2))
  calc (R_x - R_s) + (R_s + (rho * L_wire - rho * x_2))
    _ = R_s + (rho * L_wire - rho * x_1) := by
        rw [← add_assoc (R_x - R_s) R_s _, sub_add_cancel, h_d_eq]
    _ = rho * (x_2 - x_1) + (R_s + (rho * L_wire - rho * x_2)) := by
        rw [mul_sub rho x_2 x_1, add_comm R_s (rho * L_wire - rho * x_2),
            ← add_assoc (rho * x_2 - rho * x_1) (rho * L_wire - rho * x_2) R_s,
            add_comm (rho * x_2 - rho * x_1) (rho * L_wire - rho * x_2),
            sub_add_sub_cancel (rho * L_wire) (rho * x_2) (rho * x_1), add_comm _ R_s]

/-- **Flagship 10 (`invented_m97_carey_foster_and_maxwell_wien_ac_dc_topological_bridge_duality`)**:
    Proves frequency-independent Maxwell–Wien balance `R_1 * R_4 = L_x / C_s` and
    `R_x = (R_1 * R_4) / R_s` across ALL frequencies `ω`, paired with Carey Foster DC swap duality! -/
theorem invented_m97_carey_foster_and_maxwell_wien_ac_dc_topological_bridge_duality
    {R_1 R_4 R_x L_x R_s C_s omega : F}
    (hCs : (0 : F) < C_s) (hRs : (0 : F) < R_s) (homega : omega ≠ 0) :
    let lhs := m97_maxwellUnknownCoilZ R_x L_x omega
    let rhs := m97_cMul (m97_cMul (m97_cReal R_1) (m97_cReal R_4))
                 (m97_maxwellStandardRCAdmittance R_s C_s omega)
    ((lhs = rhs) ↔ (R_x = (R_1 * R_4) / R_s ∧ R_1 * R_4 = L_x / C_s)) ∧
    ((R_x = (R_1 * R_4) / R_s ∧ R_1 * R_4 = L_x / C_s) →
      ∀ w_any : F,
        m97_maxwellUnknownCoilZ R_x L_x w_any =
          m97_cMul (m97_cMul (m97_cReal R_1) (m97_cReal R_4))
            (m97_maxwellStandardRCAdmittance R_s C_s w_any)) ∧
    (∀ R_2 rho L_wire x_1 x_2 : F,
      R_2 ≠ 0 → R_s + rho * (L_wire - x_1) ≠ 0 →
      R_x + rho * (L_wire - x_2) ≠ 0 → R_x + R_s + rho * L_wire ≠ 0 →
      R_1 / R_2 = (R_x + rho * x_1) / (R_s + rho * (L_wire - x_1)) →
      R_1 / R_2 = (R_s + rho * x_2) / (R_x + rho * (L_wire - x_2)) →
      R_x - R_s = rho * (x_2 - x_1)) := by
  dsimp only
  let _ := hRs; have hCs_ne : C_s ≠ 0 := ne_of_gt hCs
  have h_rhs_eval : ∀ w : F,
      m97_cMul (m97_cMul (m97_cReal R_1) (m97_cReal R_4))
        (m97_maxwellStandardRCAdmittance R_s C_s w) =
      { re := (R_1 * R_4) / R_s, im := (R_1 * R_4) * (w * C_s) } := by
    intro w; unfold m97_cMul m97_cReal m97_maxwellStandardRCAdmittance; dsimp only
    have hre : (R_1 * R_4 - 0 * 0) * ((1 : F) / R_s) - (R_1 * 0 + 0 * R_4) * (w * C_s) =
        (R_1 * R_4) / R_s := by
      rw [mul_zero (0 : F), sub_zero, mul_zero R_1, zero_mul R_4, add_zero, zero_mul, sub_zero,
          div_eq_mul_inv (1 : F) R_s, one_mul, ← div_eq_mul_inv]
    have him : (R_1 * R_4 - 0 * 0) * (w * C_s) + (R_1 * 0 + 0 * R_4) * ((1 : F) / R_s) =
        (R_1 * R_4) * (w * C_s) := by
      rw [mul_zero (0 : F), sub_zero, mul_zero R_1, zero_mul R_4, add_zero, zero_mul, add_zero]
    rw [hre, him]
  have h_iff : (m97_maxwellUnknownCoilZ R_x L_x omega =
      m97_cMul (m97_cMul (m97_cReal R_1) (m97_cReal R_4))
        (m97_maxwellStandardRCAdmittance R_s C_s omega)) ↔
      (R_x = (R_1 * R_4) / R_s ∧ R_1 * R_4 = L_x / C_s) := by
    rw [h_rhs_eval omega]; unfold m97_maxwellUnknownCoilZ
    constructor
    · intro heq
      have hre : R_x = (R_1 * R_4) / R_s := congrArg m97_ComplexPhasor.re heq
      have him : omega * L_x = (R_1 * R_4) * (omega * C_s) := congrArg m97_ComplexPhasor.im heq
      have hL : L_x = (R_1 * R_4) * C_s := by
        apply eq_of_mul_right_cancel homega
        calc L_x * omega = omega * L_x := mul_comm L_x omega
          _ = (R_1 * R_4) * (omega * C_s) := him
          _ = ((R_1 * R_4) * C_s) * omega := by
              rw [mul_comm omega C_s, ← mul_assoc (R_1 * R_4) C_s omega]
      exact ⟨hre, by rw [hL, mul_div_cancel_right _ hCs_ne]⟩
    · intro hbal
      have hL : L_x = (R_1 * R_4) * C_s := by
        calc L_x = (L_x / C_s) * C_s := (div_mul_cancel L_x hCs_ne).symm
          _ = (R_1 * R_4) * C_s := by rw [← hbal.2]
      rw [hbal.1, hL, ← mul_assoc omega (R_1 * R_4) C_s, mul_comm omega (R_1 * R_4), mul_assoc]
  have h_all_w : (R_x = (R_1 * R_4) / R_s ∧ R_1 * R_4 = L_x / C_s) → ∀ w_any : F,
      m97_maxwellUnknownCoilZ R_x L_x w_any =
        m97_cMul (m97_cMul (m97_cReal R_1) (m97_cReal R_4))
          (m97_maxwellStandardRCAdmittance R_s C_s w_any) := by
    intro hbal w_any; rw [h_rhs_eval w_any]; unfold m97_maxwellUnknownCoilZ
    have hL : L_x = (R_1 * R_4) * C_s := by
      calc L_x = (L_x / C_s) * C_s := (div_mul_cancel L_x hCs_ne).symm
        _ = (R_1 * R_4) * C_s := by rw [← hbal.2]
    rw [hbal.1, hL, ← mul_assoc w_any (R_1 * R_4) C_s, mul_comm w_any (R_1 * R_4), mul_assoc]
  exact ⟨h_iff, h_all_w, fun _ _ _ _ _ hR2 hD1 hD2 hS hb1 hb2 =>
    m97_carey_foster_swap_eliminates_ratio_arms_and_wire_length hR2 hD1 hD2 hS hb1 hb2⟩

/-- Shunt arm resistance `R_sh = R_0 / (K - 1)` of a matched Bridged-T attenuator (`K > 1`). -/
def m97_bridgedTShunt (R_0 K : F) : F := R_0 / (K - 1)
/-- Bridge bypass resistance `R_br = R_0 * (K - 1)` of a matched Bridged-T attenuator (`K > 1`). -/
def m97_bridgedTBridge (R_0 K : F) : F := R_0 * (K - 1)
/-- Exact 2-node KCL & Wheatstone-null right-T-arm verification of the Bridged-T attenuator. -/
theorem m97_bridged_t_right_arm_null_current_kcl {R_0 K : F} (V_in : F)
    (hR0 : (0 : F) < R_0) (hK : (1 : F) < K) :
    let R_sh := m97_bridgedTShunt R_0 K; let R_br := m97_bridgedTBridge R_0 K
    let v_M  := V_in / K; let V_out := V_in / K
    (R_sh * R_br = sq R_0) ∧ ((v_M - V_out) / R_0 = 0) ∧ ((V_in - v_M) / R_0 = v_M / R_sh + (v_M - V_out) / R_0) ∧
    ((v_M - V_out) / R_0 + (V_in - V_out) / R_br = V_out / R_0) ∧
    ((V_in - v_M) / R_0 + (V_in - V_out) / R_br = V_in / R_0) := by
  dsimp only
  have hR0_ne : R_0 ≠ 0 := ne_of_gt hR0
  have hKm1_pos : (0 : F) < K - 1 := sub_pos_of_lt hK
  have hKm1_ne : K - 1 ≠ 0 := ne_of_gt hKm1_pos
  have hK_ne : K ≠ 0 := ne_of_gt (OrderedField.lt_trans OrderedField.zero_lt_one hK)
  have h_dual : m97_bridgedTShunt R_0 K * m97_bridgedTBridge R_0 K = sq R_0 := by
    unfold m97_bridgedTShunt m97_bridgedTBridge sq
    rw [mul_comm R_0 (K - 1), ← mul_assoc (R_0 / (K - 1)) (K - 1) R_0, div_mul_cancel _ hKm1_ne]
  have h_null : (V_in / K - V_in / K) / R_0 = 0 := by rw [sub_self, div_eq_mul_inv, zero_mul]
  have h_vin_sub : V_in - V_in / K = ((K - 1) * V_in) / K := by
    apply eq_of_mul_right_cancel hK_ne
    rw [sub_mul, div_mul_cancel _ hK_ne, div_mul_cancel _ hK_ne, sub_mul K 1 V_in, one_mul, mul_comm V_in K]
  have h_kcl_M : (V_in - V_in / K) / R_0 =
      (V_in / K) / m97_bridgedTShunt R_0 K + (V_in / K - V_in / K) / R_0 := by
    rw [h_null, add_zero, h_vin_sub]; unfold m97_bridgedTShunt
    have hRsh_ne : R_0 / (K - 1) ≠ 0 := ne_of_gt (div_pos hR0 hKm1_pos)
    apply eq_of_mul_right_cancel (mul_ne_zero hR0_ne hRsh_ne)
    calc ((((K - 1) * V_in) / K) / R_0) * (R_0 * (R_0 / (K - 1)))
      _ = (((K - 1) * V_in) / K) * (R_0 / (K - 1)) := by
          rw [← mul_assoc _ R_0 _, div_mul_cancel _ hR0_ne]
      _ = (V_in / K) * R_0 := by
          apply eq_of_mul_right_cancel (mul_ne_zero hK_ne hKm1_ne)
          calc ((((K - 1) * V_in) / K) * (R_0 / (K - 1))) * (K * (K - 1))
            _ = ((K - 1) * V_in) * R_0 := by
                rw [mul_mul_mul_comm _ _ K (K - 1), div_mul_cancel _ hK_ne, div_mul_cancel _ hKm1_ne]
            _ = ((V_in / K) * R_0) * (K * (K - 1)) := by
                rw [mul_mul_mul_comm (V_in / K) R_0 K (K - 1), div_mul_cancel _ hK_ne,
                    mul_comm R_0 (K - 1), ← mul_assoc V_in (K - 1) R_0, mul_comm V_in (K - 1)]
      _ = ((V_in / K) / (R_0 / (K - 1))) * (R_0 * (R_0 / (K - 1))) := by
          rw [mul_comm R_0 (R_0 / (K - 1)), ← mul_assoc _ (R_0 / (K - 1)) R_0, div_mul_cancel _ hRsh_ne]
  have h_br_curr : (V_in - V_in / K) / m97_bridgedTBridge R_0 K = (V_in / K) / R_0 := by
    rw [h_vin_sub]; unfold m97_bridgedTBridge
    have hRbr_ne : R_0 * (K - 1) ≠ 0 := mul_ne_zero hR0_ne hKm1_ne
    apply eq_of_mul_right_cancel hRbr_ne
    rw [div_mul_cancel _ hRbr_ne, ← mul_assoc ((V_in / K) / R_0) R_0 (K - 1), div_mul_cancel _ hR0_ne]
    apply eq_of_mul_right_cancel hK_ne
    rw [div_mul_cancel _ hK_ne, mul_comm (V_in / K) (K - 1), mul_assoc (K - 1) (V_in / K) K, div_mul_cancel _ hK_ne]
  have h_in_curr : (V_in - V_in / K) / R_0 + (V_in - V_in / K) / m97_bridgedTBridge R_0 K = V_in / R_0 := by
    rw [h_br_curr]; apply eq_of_mul_right_cancel hR0_ne
    rw [add_mul, div_mul_cancel _ hR0_ne, div_mul_cancel _ hR0_ne, sub_add_cancel, div_mul_cancel _ hR0_ne]
  exact ⟨h_dual, h_null, h_kcl_M, by rw [h_null, zero_add, h_br_curr], h_in_curr⟩

/-- **Flagship 11 (`invented_m97_bridged_t_attenuator_exact_matched_topology_synthesis`)**:
    With `R_sh = R_0 / (K - 1)`, `R_br = R_0 * (K - 1)`, and two fixed `R_0` arms (`K > 1`),
    achieves exact input match `Z_in = R_0` AND exact attenuation `V_out / V_in = 1 / K`! -/
theorem invented_m97_bridged_t_attenuator_exact_matched_topology_synthesis
    {R_0 K V_in : F} (hR0 : (0 : F) < R_0) (hK : (1 : F) < K) (hV : V_in ≠ 0) :
    let R_sh := m97_bridgedTShunt R_0 K; let R_br := m97_bridgedTBridge R_0 K
    let v_M  := V_in / K; let V_out := V_in / K
    let I_in := (V_in - v_M) / R_0 + (V_in - V_out) / R_br
    ((0 : F) < R_sh ∧ (0 : F) < R_br ∧ R_sh * R_br = sq R_0) ∧
    ((V_in - v_M) / R_0 = v_M / R_sh + (v_M - V_out) / R_0) ∧
    ((v_M - V_out) / R_0 + (V_in - V_out) / R_br = V_out / R_0) ∧
    (V_in / I_in = R_0) ∧ (V_out / V_in = (1 : F) / K) := by
  dsimp only
  have hKm1 : (0 : F) < K - 1 := sub_pos_of_lt hK
  have hK_ne : K ≠ 0 := ne_of_gt (OrderedField.lt_trans OrderedField.zero_lt_one hK)
  have hR0_ne : R_0 ≠ 0 := ne_of_gt hR0
  have hkcl := m97_bridged_t_right_arm_null_current_kcl V_in hR0 hK
  have h_zin : V_in / ((V_in - V_in / K) / R_0 + (V_in - V_in / K) / m97_bridgedTBridge R_0 K) = R_0 := by
    rw [hkcl.2.2.2.2]
    have hI_ne : V_in / R_0 ≠ 0 := by
      rw [div_eq_mul_inv]; exact mul_ne_zero hV (ne_of_gt (inv_pos hR0))
    apply eq_of_mul_right_cancel hI_ne
    rw [div_mul_cancel _ hI_ne, mul_comm R_0 (V_in / R_0), div_mul_cancel _ hR0_ne]
  have h_att : (V_in / K) / V_in = (1 : F) / K := by
    apply eq_of_mul_right_cancel (mul_ne_zero hV hK_ne)
    calc ((V_in / K) / V_in) * (V_in * K)
      _ = V_in := by rw [← mul_assoc _ V_in K, div_mul_cancel _ hV, div_mul_cancel _ hK_ne]
      _ = ((1 : F) / K) * (V_in * K) := by
          rw [mul_comm V_in K, ← mul_assoc ((1 : F) / K) K V_in, div_mul_cancel _ hK_ne, one_mul]
  exact ⟨⟨div_pos hR0 hKm1, OrderedField.mul_pos hR0 hKm1, hkcl.1⟩, hkcl.2.2.1, hkcl.2.2.2.1, h_zin, h_att⟩

/-- **Flagship 12 (`invented_m97_concrete_braess_paradox_and_wheatstone_rational_witness`)**:
    Concrete rational witness (`R = 1, I_tot = 2, V_z = 3/2 → V_bridged = 3 > 5/2 = V_cut`,
    balanced asymmetric Wheatstone `1 * 4 = 2 * 2`, Maxwell–Wien `2 * 3 = 3 / (1/2)`, Bridged-T `K = 2`). -/
theorem invented_m97_concrete_braess_paradox_and_wheatstone_rational_witness :
    let sc := m97_braessCutState (1 : F) ((3 : F) / 2) 2
    let sb := m97_braessBridgedState (1 : F) ((3 : F) / 2) 2
    let w_bal : m97_WheatstoneBridge F := { G_1 := 1, G_2 := 2, G_3 := 2, G_4 := 4, G_m := 3 }
    (sb.v_Top = 3 ∧ sb.i_m = 1 ∧ sc.v_Top = (4 + 1 : F) / 2 ∧ sc.v_Top < sb.v_Top ∧
      m97_braessTotalBranchPower sb = 4 + 2 ∧ m97_braessTotalBranchPower sc = 4 + 1 ∧
      m97_braessTotalBranchPower sc < m97_braessTotalBranchPower sb) ∧
    (m97_wheatstoneBridgeCurrent w_bal 1 = 0 ∧
      m97_wheatstoneDrivingConductance w_bal = m97_wheatstoneOpenConductance w_bal) ∧
    ((2 : F) * 3 = (3 : F) / ((1 : F) / 2)) ∧
    (m97_bridgedTShunt (1 : F) 2 = 1 ∧ m97_bridgedTBridge (1 : F) 2 = 1) := by
  dsimp only
  let sc := m97_braessCutState (1 : F) ((3 : F) / 2) 2
  let sb := m97_braessBridgedState (1 : F) ((3 : F) / 2) 2
  have h1_pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt h1_pos
  have h_12_half : ((1 : F) * 2) / 2 = 1 := by rw [one_mul, div_eq_mul_inv]; exact mul_inv_cancel two_ne_zero
  have h_low : ((1 : F) * 2) / 2 < (3 : F) / 2 := by
    rw [h_12_half]; apply lt_of_sub_pos
    have h_diff : (3 : F) / 2 - 1 = (1 : F) / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [sub_mul, div_mul_cancel _ two_ne_zero, one_mul, div_mul_cancel _ two_ne_zero]
      show ((2 : F) + 1) - 2 = 1; rw [add_comm (2 : F) 1, add_sub_cancel]
    rw [h_diff]; exact div_pos h1_pos two_pos
  have h_high : (3 : F) / 2 < (1 : F) * 2 := by
    rw [one_mul]; apply lt_of_sub_pos
    have h_diff : (2 : F) - (3 : F) / 2 = (1 : F) / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
      have h22 : (2 : F) * 2 = 3 + 1 := by
        calc (2 : F) * 2 = 1 * 2 + 1 * 2 := add_mul 1 1 2
          _ = (2 + 1) + 1 := by rw [one_mul]; exact (add_assoc (2 : F) 1 1).symm
      rw [h22, add_comm (3 : F) 1, add_sub_cancel]
    rw [h_diff]; exact div_pos h1_pos two_pos
  have hpar := invented_m97_nonlinear_zener_diode_bridge_braess_paradox_cutting_wire_saves_power
    h1_pos two_pos h_low h_high
  have hv_br : sb.v_Top = 3 := mul_div_cancel_left (3 : F) two_ne_zero
  have him_br : sb.i_m = 1 := by
    show 2 * (((3 : F) / 2) / 1) - 2 = 1
    have hd1 : ((3 : F) / 2) / 1 = (3 : F) / 2 := by
      apply eq_of_mul_right_cancel h1_ne; rw [div_mul_cancel _ h1_ne, mul_one]
    rw [hd1, mul_div_cancel_left (3 : F) two_ne_zero]
    show ((2 : F) + 1) - 2 = 1; rw [add_comm (2 : F) 1, add_sub_cancel]
  have hv_cut : sc.v_Top = (4 + 1 : F) / 2 := by
    show (3 : F) / 2 + ((1 : F) * 2) / 2 = (4 + 1 : F) / 2
    rw [one_mul]; apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    show ((2 : F) + 1) + 2 = (2 + 2) + 1
    rw [add_comm (2 : F) 1, add_assoc (1 : F) 2 2, add_comm (1 : F) (2 + 2)]
  have hp_br : m97_braessTotalBranchPower sb = 4 + 2 := by
    have hbr_p := (m97_braess_bridged_equilibrium_kcl_kvl_exact
      (V_z := (3 : F) / 2) (I_tot := 2) h1_pos).2.2.2.2.2.2.2.2.2.2
    rw [hbr_p, hv_br]
    calc (3 : F) * 2 = 3 * (1 + 1) := rfl
      _ = ((2 : F) + 1) + (1 + 2) := by
          rw [mul_add, mul_one]; have h12 : (1 : F) + 2 = 3 := add_comm (1 : F) 2; rw [h12]; rfl
      _ = 4 + 2 := by
          have h11 : (1 : F) + 1 = 2 := rfl
          rw [add_assoc (2 : F) 1 (1 + 2), ← add_assoc (1 : F) 1 2, h11, ← add_assoc (2 : F) 2 2]; rfl
  have hp_cut : m97_braessTotalBranchPower sc = 4 + 1 := by
    have hcut_p := (m97_braess_cut_equilibrium_kcl_kvl_exact
      (R := 1) two_pos h_low).2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hcut_p, hv_cut, div_mul_cancel _ two_ne_zero]
  let w_bal : m97_WheatstoneBridge F := { G_1 := 1, G_2 := 2, G_3 := 2, G_4 := 4, G_m := 3 }
  have hw := invented_m97_wheatstone_bridge_exact_cross_product_nullity_iff
    w_bal h1_pos two_pos two_pos four_pos three_pos h1_ne
  have h_14_22 : (1 : F) * 4 = 2 * 2 := by
    rw [one_mul]; calc (4 : F) = 1 * 2 + 1 * 2 := by rw [one_mul]; rfl
      _ = (1 + 1) * 2 := (add_mul 1 1 2).symm
  have h_mw : (2 : F) * 3 = (3 : F) / ((1 : F) / 2) := by
    have h_half_ne : (1 : F) / 2 ≠ 0 := ne_of_gt (div_pos h1_pos two_pos)
    apply eq_of_mul_right_cancel h_half_ne
    rw [div_mul_cancel _ h_half_ne, mul_comm (2 : F) 3,
        mul_assoc (3 : F) 2 ((1 : F) / 2), mul_comm (2 : F) ((1 : F) / 2),
        div_mul_cancel _ two_ne_zero, mul_one]
  have h_2m1 : (2 : F) - 1 = 1 := add_sub_cancel (1 : F) 1
  have h_bt_sh : m97_bridgedTShunt (1 : F) 2 = 1 := by
    unfold m97_bridgedTShunt
    rw [h_2m1, div_eq_mul_inv, one_mul, ← one_mul (inv (1 : F)), mul_inv_cancel h1_ne]
  have h_bt_br : m97_bridgedTBridge (1 : F) 2 = 1 := by unfold m97_bridgedTBridge; rw [h_2m1, mul_one]
  exact ⟨⟨hv_br, him_br, hv_cut, hpar.2.2.2.2.1, hp_br, hp_cut, hpar.2.2.2.2.2.2⟩,
         ⟨hw.2.2.2.1.mpr h_14_22, (hw.2.2.2.2 h_14_22).1⟩, h_mw, ⟨h_bt_sh, h_bt_br⟩⟩

end CohenBraessElectricalTopologicalParadoxAndWheatstoneNullityModule

