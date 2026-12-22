/-! ## Module 110: Full 4-Node `0–π` Protected Superconducting Qubit Graph Normal-Mode Decoupling (`θ, φ, ζ, Σ`), Dual-Channel Exponential Protection, & Disorder Schrieffer–Wolff Bounds (`Init`-Only, Zero `Classical.choice`) -/

section ZeroPiFourNodeGraphNormalModeAndDualExponentialProtectionModule

variable {F : Type u} [OrderedField F]

/-! ### Section 110.1: Constructive Ordered-Field Algebraic & Quadratic Primitives -/

/-- Strict order transitivity across a weak-then-strict inequality `a ≤ b < c`. -/
private theorem m110_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq =>
    rw [heq]
    exact hbc

/-- Doubling identity `(2 : F) * x = x + x` over any `OrderedField F`. -/
private theorem m110_two_mul (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

/-- Multiplicative inversion of a non-zero product: `inv (a * b) = inv a * inv b`. -/
private theorem m110_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel hab
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb, mul_one]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

/-- Iterated division identity `(a / b) / c = a / (b * c)` for non-zero denominators. -/
private theorem m110_div_div_eq_div_mul (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, m110_inv_mul hb hc]

/-- Distributivity of division over addition: `(a + b) / c = a / c + b / c`. -/
private theorem m110_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

/-- Distributivity of division over subtraction: `(a - b) / c = a / c - b / c`. -/
private theorem m110_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

/-- Division inside squares: `sq (a / b) = sq a / sq b` for `b ≠ 0`. -/
private theorem m110_sq_div (a : F) {b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  rw [div_eq_mul_inv, div_eq_mul_inv, m110_inv_mul hb hb]
  exact mul_mul_mul_comm a (inv b) a (inv b)

/-- Parity invariance of the square: `sq (-a) = sq a`. -/
private theorem m110_sq_neg (a : F) : sq (-a) = sq a :=
  neg_mul_neg a a

/-- Symmetry of squared differences: `sq (a - b) = sq (b - a)`. -/
private theorem m110_sq_sub_comm (a b : F) : sq (a - b) = sq (b - a) := by
  rw [← neg_sub b a, m110_sq_neg]

/-- Binomial square expansion for a sum: `sq (a + b) = (sq a + sq b) + 2 * (a * b)`. -/
private theorem m110_sq_add (a b : F) : sq (a + b) = (sq a + sq b) + 2 * (a * b) := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + b * b) + (b * a + a * b) := by
        rw [add_comm (a * b) (b * b), add_add_add_comm]
    _ = (a * a + b * b) + (a * b + a * b) := by rw [mul_comm b a]
    _ = (a * a + b * b) + 2 * (a * b) := by rw [← m110_two_mul (a * b)]

/-- Binomial square expansion for a difference: `sq (a - b) = (sq a + sq b) - 2 * (a * b)`. -/
private theorem m110_sq_sub (a b : F) : sq (a - b) = (sq a + sq b) - 2 * (a * b) := by
  rw [sub_eq_add_neg, m110_sq_add, m110_sq_neg, mul_neg, mul_neg, ← sub_eq_add_neg]

/-- Midpoint-difference reconstruction of the first coordinate: `((a + b) / 2) + ((a - b) / 2) = a`. -/
theorem m110_half_sum_add_half_diff (a b : F) : ((a + b) / 2) + ((a - b) / 2) = a := by
  apply eq_of_mul_right_cancel two_ne_zero
  calc (((a + b) / 2) + ((a - b) / 2)) * 2
    _ = ((a + b) / 2) * 2 + ((a - b) / 2) * 2 := add_mul _ _ 2
    _ = (a + b) + (a - b) := by rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    _ = (a + a) + (b + (-b)) := by rw [sub_eq_add_neg a b, add_add_add_comm]
    _ = a + a := by rw [add_neg_cancel, add_zero]
    _ = 2 * a := (m110_two_mul a).symm
    _ = a * 2 := mul_comm 2 a

/-- Midpoint-difference reconstruction of the second coordinate: `((a + b) / 2) - ((a - b) / 2) = b`. -/
theorem m110_half_sum_sub_half_diff (a b : F) : ((a + b) / 2) - ((a - b) / 2) = b := by
  apply eq_of_mul_right_cancel two_ne_zero
  calc (((a + b) / 2) - ((a - b) / 2)) * 2
    _ = ((a + b) / 2) * 2 - ((a - b) / 2) * 2 := sub_mul _ _ 2
    _ = (a + b) - (a - b) := by rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    _ = (a + (-a)) + (b + b) := by
        rw [sub_eq_add_neg (a + b) (a - b), sub_eq_add_neg a b, neg_add, neg_neg, add_add_add_comm]
    _ = b + b := by rw [add_neg_cancel, zero_add]
    _ = 2 * b := (m110_two_mul b).symm
    _ = b * 2 := mul_comm 2 b

/-- Two-variable parallelogram identity: `sq (a + b) + sq (a - b) = 2 * (sq a + sq b)`. -/
private theorem m110_parallelogram_sq_identity (a b : F) :
    sq (a + b) + sq (a - b) = 2 * (sq a + sq b) := by
  rw [m110_sq_add, m110_sq_sub]
  calc ((sq a + sq b) + 2 * (a * b)) + ((sq a + sq b) - 2 * (a * b))
    _ = ((sq a + sq b) + (sq a + sq b)) + (2 * (a * b) + (-(2 * (a * b)))) := by
        rw [sub_eq_add_neg (sq a + sq b) (2 * (a * b)), add_add_add_comm]
    _ = (sq a + sq b) + (sq a + sq b) := by rw [add_neg_cancel, add_zero]
    _ = 2 * (sq a + sq b) := (m110_two_mul (sq a + sq b)).symm

/-- Normalized 2-mode Hadamard norm identity:
    `sq ((a + b) / 2) + sq ((a - b) / 2) = (sq a + sq b) / 2`. -/
theorem m110_half_hadamard_sq_identity (a b : F) :
    sq ((a + b) / 2) + sq ((a - b) / 2) = (sq a + sq b) / 2 := by
  have h22 : (2 : F) * 2 = 4 := m110_two_mul 2
  have h4 : sq (2 : F) = 4 := h22
  have h4ne : (4 : F) ≠ 0 := four_ne_zero
  rw [m110_sq_div (a + b) two_ne_zero, m110_sq_div (a - b) two_ne_zero, h4,
      ← m110_add_div, m110_parallelogram_sq_identity]
  apply eq_of_mul_right_cancel h4ne
  rw [div_mul_cancel _ h4ne]
  exact (calc ((sq a + sq b) / 2) * 4
    _ = ((sq a + sq b) / 2) * (2 * 2) := by rw [h22]
    _ = (((sq a + sq b) / 2) * 2) * 2 := (mul_assoc _ 2 2).symm
    _ = (sq a + sq b) * 2 := by rw [div_mul_cancel _ two_ne_zero]
    _ = 2 * (sq a + sq b) := mul_comm _ 2).symm

/-! ### Section 110.2: Single-Mode 1-DOF Conjugate Uncertainty No-Go Theorem -/

/-- **Theorem 110.1 (`invented_m110_single_mode_conjugate_uncertainty_t1_vs_t2_conflict_nogo`)**:
    For any single-mode 1-DOF superconducting circuit whose conjugate phase and charge
    uncertainties `(dphi, dn)` satisfy `0 < dphi`, `0 < dn`, and the Robertson–Schrödinger
    uncertainty bound `1 / 2 ≤ dphi * dn`, suppressing phase fluctuations below `eps > 0`
    (`dphi < eps`, required for phase-localized `T_1` protection) forces conjugate charge
    fluctuations above `1 / (2 * eps) < dn`, and symmetrically suppressing charge fluctuations
    `dn < eps` forces `1 / (2 * eps) < dphi`. Consequently, no single-mode 1-DOF circuit can
    simultaneously localize `dphi < eps` and `dn ≤ 1 / (2 * eps)`. -/
theorem invented_m110_single_mode_conjugate_uncertainty_t1_vs_t2_conflict_nogo
    {dphi dn eps : F}
    (hdphi : (0 : F) < dphi)
    (hdn : (0 : F) < dn)
    (h_unc : (1 : F) / 2 ≤ dphi * dn)
    (heps : (0 : F) < eps) :
    (dphi < eps → (1 : F) / (2 * eps) < dn) ∧
    (dn < eps → (1 : F) / (2 * eps) < dphi) ∧
    ¬ (dphi < eps ∧ dn ≤ (1 : F) / (2 * eps)) := by
  have heps_ne : eps ≠ 0 := ne_of_gt heps
  have h_half_div : ((1 : F) / 2) / eps = (1 : F) / (2 * eps) :=
    m110_div_div_eq_div_mul 1 two_ne_zero heps_ne
  have h_left : dphi < eps → (1 : F) / (2 * eps) < dn := by
    intro h_loc
    have h1 : dphi * dn < eps * dn := mul_lt_mul_of_pos_right h_loc hdn
    have h2 : (1 : F) / 2 < eps * dn := m110_lt_of_le_of_lt h_unc h1
    have h3 : ((1 : F) / 2) * inv eps < (eps * dn) * inv eps :=
      mul_lt_mul_of_pos_right h2 (inv_pos heps)
    rw [← div_eq_mul_inv ((1 : F) / 2) eps, h_half_div] at h3
    have h_rhs : (eps * dn) * inv eps = dn := by
      rw [mul_comm eps dn, mul_assoc, mul_inv_cancel heps_ne, mul_one]
    rw [h_rhs] at h3
    exact h3
  have h_right : dn < eps → (1 : F) / (2 * eps) < dphi := by
    intro h_loc
    have h1 : dphi * dn < dphi * eps := mul_lt_mul_of_pos_left h_loc hdphi
    have h2 : (1 : F) / 2 < dphi * eps := m110_lt_of_le_of_lt h_unc h1
    have h3 : ((1 : F) / 2) * inv eps < (dphi * eps) * inv eps :=
      mul_lt_mul_of_pos_right h2 (inv_pos heps)
    rw [← div_eq_mul_inv ((1 : F) / 2) eps, h_half_div] at h3
    have h_rhs : (dphi * eps) * inv eps = dphi := by
      rw [mul_assoc, mul_inv_cancel heps_ne, mul_one]
    rw [h_rhs] at h3
    exact h3
  refine ⟨h_left, h_right, ?_⟩
  intro h_both
  have h_gt : (1 : F) / (2 * eps) < dn := h_left h_both.1
  have h_irrefl : dn < dn := m110_lt_of_le_of_lt h_both.2 h_gt
  exact OrderedField.lt_irrefl dn h_irrefl

/-! ### Section 110.3: Brooks–Kitaev–Preskill 4-Node `0–π` Normal-Mode Transform -/

/-- Node flux (or node phase-velocity) vector `(phi_1, phi_2, phi_3, phi_4)` on the 4-node
    `0–π` superconducting bridge circuit. -/
structure m110_NodeCoords (F : Type u) where
  phi_1 : F
  phi_2 : F
  phi_3 : F
  phi_4 : F

/-- Normal-mode coordinate quadruple `(Sigma, theta, varphi, zeta)` of the 4-node `0–π` qubit:
    - `Sigma`: floating center-of-mass gauge mode,
    - `theta`: heavy `2π`-periodic logical localization mode,
    - `varphi`: light inductively confined fluxon-delocalization mode,
    - `zeta`: gapped harmonic spectator mode. -/
structure m110_NormalModes (F : Type u) where
  Sigma  : F
  theta  : F
  varphi : F
  zeta   : F

/-- Forward Brooks–Kitaev–Preskill normal-mode transformation `(phi_1..phi_4) ↦ (Sigma, theta, varphi, zeta)`. -/
def m110_toNormalModes (p : m110_NodeCoords F) : m110_NormalModes F where
  Sigma  := ((p.phi_1 + p.phi_2) + (p.phi_3 + p.phi_4)) / 2
  theta  := ((p.phi_1 - p.phi_2) + (p.phi_4 - p.phi_3)) / 2
  varphi := ((p.phi_1 + p.phi_2) - (p.phi_3 + p.phi_4)) / 2
  zeta   := ((p.phi_1 - p.phi_2) - (p.phi_4 - p.phi_3)) / 2

/-- Inverse orthogonal transformation `(Sigma, theta, varphi, zeta) ↦ (phi_1..phi_4)`. -/
def m110_fromNormalModes (m : m110_NormalModes F) : m110_NodeCoords F where
  phi_1 := ((m.Sigma + m.varphi) + (m.theta + m.zeta)) / 2
  phi_2 := ((m.Sigma + m.varphi) - (m.theta + m.zeta)) / 2
  phi_3 := ((m.Sigma - m.varphi) - (m.theta - m.zeta)) / 2
  phi_4 := ((m.Sigma - m.varphi) + (m.theta - m.zeta)) / 2

/-- **Theorem 110.2 (`invented_m110_four_node_zero_pi_hadamard_normal_mode_orthogonal_bijection`)**:
    The Brooks–Kitaev–Preskill 4-node `0–π` normal-mode map `(phi_1, phi_2, phi_3, phi_4) ↔ (Sigma, theta, varphi, zeta)`
    is an exact Euclidean-norm-preserving orthogonal bijection:
    1. `sq Sigma + sq theta + sq varphi + sq zeta = sq phi_1 + sq phi_2 + sq phi_3 + sq phi_4`,
    2. `m110_fromNormalModes (m110_toNormalModes p) = p`,
    3. `m110_toNormalModes (m110_fromNormalModes m) = m`. -/
theorem invented_m110_four_node_zero_pi_hadamard_normal_mode_orthogonal_bijection :
    (∀ p : m110_NodeCoords F,
      let m := m110_toNormalModes p
      ((sq m.Sigma + sq m.theta) + sq m.varphi) + sq m.zeta =
      ((sq p.phi_1 + sq p.phi_2) + sq p.phi_3) + sq p.phi_4) ∧
    (∀ p : m110_NodeCoords F, m110_fromNormalModes (m110_toNormalModes p) = p) ∧
    (∀ m : m110_NormalModes F, m110_toNormalModes (m110_fromNormalModes m) = m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    dsimp [m110_toNormalModes]
    have h_sv :
        sq (((p.phi_1 + p.phi_2) + (p.phi_3 + p.phi_4)) / 2) +
        sq (((p.phi_1 + p.phi_2) - (p.phi_3 + p.phi_4)) / 2) =
        (sq (p.phi_1 + p.phi_2) + sq (p.phi_3 + p.phi_4)) / 2 :=
      m110_half_hadamard_sq_identity (p.phi_1 + p.phi_2) (p.phi_3 + p.phi_4)
    have h_tz :
        sq (((p.phi_1 - p.phi_2) + (p.phi_4 - p.phi_3)) / 2) +
        sq (((p.phi_1 - p.phi_2) - (p.phi_4 - p.phi_3)) / 2) =
        (sq (p.phi_1 - p.phi_2) + sq (p.phi_4 - p.phi_3)) / 2 :=
      m110_half_hadamard_sq_identity (p.phi_1 - p.phi_2) (p.phi_4 - p.phi_3)
    have h_rearr :
        ((sq (((p.phi_1 + p.phi_2) + (p.phi_3 + p.phi_4)) / 2) +
          sq (((p.phi_1 - p.phi_2) + (p.phi_4 - p.phi_3)) / 2)) +
          sq (((p.phi_1 + p.phi_2) - (p.phi_3 + p.phi_4)) / 2)) +
          sq (((p.phi_1 - p.phi_2) - (p.phi_4 - p.phi_3)) / 2) =
        (sq (((p.phi_1 + p.phi_2) + (p.phi_3 + p.phi_4)) / 2) +
         sq (((p.phi_1 + p.phi_2) - (p.phi_3 + p.phi_4)) / 2)) +
        (sq (((p.phi_1 - p.phi_2) + (p.phi_4 - p.phi_3)) / 2) +
         sq (((p.phi_1 - p.phi_2) - (p.phi_4 - p.phi_3)) / 2)) := by
      rw [add_assoc (sq (((p.phi_1 + p.phi_2) + (p.phi_3 + p.phi_4)) / 2) +
                     sq (((p.phi_1 - p.phi_2) + (p.phi_4 - p.phi_3)) / 2)),
          add_add_add_comm]
    rw [h_rearr, h_sv, h_tz, ← m110_add_div, m110_sq_sub_comm p.phi_4 p.phi_3,
        add_add_add_comm (sq (p.phi_1 + p.phi_2)) (sq (p.phi_3 + p.phi_4))
                         (sq (p.phi_1 - p.phi_2)) (sq (p.phi_3 - p.phi_4)),
        m110_parallelogram_sq_identity p.phi_1 p.phi_2,
        m110_parallelogram_sq_identity p.phi_3 p.phi_4,
        ← mul_add 2 (sq p.phi_1 + sq p.phi_2) (sq p.phi_3 + sq p.phi_4),
        mul_comm 2 _, mul_div_cancel_right _ two_ne_zero,
        ← add_assoc (sq p.phi_1 + sq p.phi_2) (sq p.phi_3) (sq p.phi_4)]
  · intro p
    cases p with
    | mk p1 p2 p3 p4 =>
      unfold m110_toNormalModes m110_fromNormalModes
      dsimp
      have hu : (((p1 + p2) + (p3 + p4)) / 2) + (((p1 + p2) - (p3 + p4)) / 2) = p1 + p2 :=
        m110_half_sum_add_half_diff (p1 + p2) (p3 + p4)
      have hv : (((p1 + p2) + (p3 + p4)) / 2) - (((p1 + p2) - (p3 + p4)) / 2) = p3 + p4 :=
        m110_half_sum_sub_half_diff (p1 + p2) (p3 + p4)
      have hw : (((p1 - p2) + (p4 - p3)) / 2) + (((p1 - p2) - (p4 - p3)) / 2) = p1 - p2 :=
        m110_half_sum_add_half_diff (p1 - p2) (p4 - p3)
      have hz : (((p1 - p2) + (p4 - p3)) / 2) - (((p1 - p2) - (p4 - p3)) / 2) = p4 - p3 :=
        m110_half_sum_sub_half_diff (p1 - p2) (p4 - p3)
      have h1 : ((p1 + p2) + (p1 - p2)) / 2 = p1 := by
        rw [m110_add_div]
        exact m110_half_sum_add_half_diff p1 p2
      have h2 : ((p1 + p2) - (p1 - p2)) / 2 = p2 := by
        rw [m110_sub_div]
        exact m110_half_sum_sub_half_diff p1 p2
      have h3 : ((p3 + p4) - (p4 - p3)) / 2 = p3 := by
        rw [add_comm p3 p4, m110_sub_div]
        exact m110_half_sum_sub_half_diff p4 p3
      have h4 : ((p3 + p4) + (p4 - p3)) / 2 = p4 := by
        rw [add_comm p3 p4, m110_add_div]
        exact m110_half_sum_add_half_diff p4 p3
      rw [hu, hv, hw, hz, h1, h2, h3, h4]
  · intro m
    cases m with
    | mk S T P Z =>
      unfold m110_fromNormalModes m110_toNormalModes
      dsimp
      have hp12 :
          (((S + P) + (T + Z)) / 2) + (((S + P) - (T + Z)) / 2) = S + P :=
        m110_half_sum_add_half_diff (S + P) (T + Z)
      have hm12 :
          (((S + P) + (T + Z)) / 2) - (((S + P) - (T + Z)) / 2) = T + Z :=
        m110_half_sum_sub_half_diff (S + P) (T + Z)
      have hp34 :
          ((((S - P) - (T - Z)) / 2) + (((S - P) + (T - Z)) / 2)) = S - P := by
        rw [add_comm (((S - P) - (T - Z)) / 2) (((S - P) + (T - Z)) / 2)]
        exact m110_half_sum_add_half_diff (S - P) (T - Z)
      have hm43 :
          ((((S - P) + (T - Z)) / 2) - (((S - P) - (T - Z)) / 2)) = T - Z :=
        m110_half_sum_sub_half_diff (S - P) (T - Z)
      have hS : ((S + P) + (S - P)) / 2 = S := by
        rw [m110_add_div]
        exact m110_half_sum_add_half_diff S P
      have hP : ((S + P) - (S - P)) / 2 = P := by
        rw [m110_sub_div]
        exact m110_half_sum_sub_half_diff S P
      have hT : ((T + Z) + (T - Z)) / 2 = T := by
        rw [m110_add_div]
        exact m110_half_sum_add_half_diff T Z
      have hZ : ((T + Z) - (T - Z)) / 2 = Z := by
        rw [m110_sub_div]
        exact m110_half_sum_sub_half_diff T Z
      rw [hp12, hp34, hm12, hm43, hS, hT, hP, hZ]

/-! ### Section 110.4: Exact Branch-Difference Normal-Mode Projections Across All 6 Bridge Edges -/

/-- Exact branch phase differences across the two horizontal capacitor arms `(1, 2)` and `(3, 4)`:
    `phi_1 - phi_2 = theta + zeta` and `phi_3 - phi_4 = zeta - theta` (zero `Sigma`, zero `varphi`). -/
theorem m110_horizontal_capacitor_branch_diffs (p : m110_NodeCoords F) :
    let m := m110_toNormalModes p
    p.phi_1 - p.phi_2 = m.theta + m.zeta ∧
    p.phi_3 - p.phi_4 = m.zeta - m.theta := by
  dsimp [m110_toNormalModes]
  have h12 :
      (((p.phi_1 - p.phi_2) + (p.phi_4 - p.phi_3)) / 2) +
      (((p.phi_1 - p.phi_2) - (p.phi_4 - p.phi_3)) / 2) = p.phi_1 - p.phi_2 :=
    m110_half_sum_add_half_diff (p.phi_1 - p.phi_2) (p.phi_4 - p.phi_3)
  have h43 :
      (((p.phi_1 - p.phi_2) + (p.phi_4 - p.phi_3)) / 2) -
      (((p.phi_1 - p.phi_2) - (p.phi_4 - p.phi_3)) / 2) = p.phi_4 - p.phi_3 :=
    m110_half_sum_sub_half_diff (p.phi_1 - p.phi_2) (p.phi_4 - p.phi_3)
  refine ⟨h12.symm, ?_⟩
  calc p.phi_3 - p.phi_4
    _ = -(p.phi_4 - p.phi_3) := (neg_sub p.phi_4 p.phi_3).symm
    _ = -((((p.phi_1 - p.phi_2) + (p.phi_4 - p.phi_3)) / 2) -
          (((p.phi_1 - p.phi_2) - (p.phi_4 - p.phi_3)) / 2)) := congrArg Neg.neg h43.symm
    _ = (((p.phi_1 - p.phi_2) - (p.phi_4 - p.phi_3)) / 2) -
        (((p.phi_1 - p.phi_2) + (p.phi_4 - p.phi_3)) / 2) := neg_sub _ _

/-- Exact branch phase differences across the two vertical superinductor arms `(1, 4)` and `(2, 3)`:
    `phi_1 - phi_4 = varphi + zeta` and `phi_2 - phi_3 = varphi - zeta` (zero `Sigma`, zero `theta`). -/
theorem m110_vertical_inductor_branch_diffs (p : m110_NodeCoords F) :
    let m := m110_toNormalModes p
    p.phi_1 - p.phi_4 = m.varphi + m.zeta ∧
    p.phi_2 - p.phi_3 = m.varphi - m.zeta := by
  dsimp only
  have h_inv :=
    (invented_m110_four_node_zero_pi_hadamard_normal_mode_orthogonal_bijection (F := F)).2.1 p
  let m := m110_toNormalModes p
  have hp1 : p.phi_1 = ((m.Sigma + m.varphi) + (m.theta + m.zeta)) / 2 :=
    (congrArg m110_NodeCoords.phi_1 h_inv).symm
  have hp2 : p.phi_2 = ((m.Sigma + m.varphi) - (m.theta + m.zeta)) / 2 :=
    (congrArg m110_NodeCoords.phi_2 h_inv).symm
  have hp3 : p.phi_3 = ((m.Sigma - m.varphi) - (m.theta - m.zeta)) / 2 :=
    (congrArg m110_NodeCoords.phi_3 h_inv).symm
  have hp4 : p.phi_4 = ((m.Sigma - m.varphi) + (m.theta - m.zeta)) / 2 :=
    (congrArg m110_NodeCoords.phi_4 h_inv).symm
  have ha : (m.Sigma + m.varphi) - (m.Sigma - m.varphi) = m.varphi + m.varphi := by
    rw [sub_eq_add_neg (m.Sigma + m.varphi), sub_eq_add_neg m.Sigma m.varphi,
        neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add]
  have hb : (m.theta + m.zeta) - (m.theta - m.zeta) = m.zeta + m.zeta := by
    rw [sub_eq_add_neg (m.theta + m.zeta), sub_eq_add_neg m.theta m.zeta,
        neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add]
  have h_sub_sub : ∀ A B C D : F, (A - B) - (C - D) = (A - C) - (B - D) := by
    intro A B C D
    rw [sub_eq_add_neg (A - B), sub_eq_add_neg A B, neg_sub C D, sub_eq_add_neg D C,
        add_comm D (-C), add_add_add_comm A (-B) (-C) D, ← sub_eq_add_neg A C,
        add_comm (-B) D, ← sub_eq_add_neg D B, ← neg_sub B D, ← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [hp1, hp4]
    have h_alg :
        ((m.Sigma + m.varphi) + (m.theta + m.zeta)) -
        ((m.Sigma - m.varphi) + (m.theta - m.zeta)) =
        2 * (m.varphi + m.zeta) := by
      calc ((m.Sigma + m.varphi) + (m.theta + m.zeta)) -
           ((m.Sigma - m.varphi) + (m.theta - m.zeta))
        _ = ((m.Sigma + m.varphi) - (m.Sigma - m.varphi)) +
            ((m.theta + m.zeta) - (m.theta - m.zeta)) := by
            rw [sub_eq_add_neg ((m.Sigma + m.varphi) + (m.theta + m.zeta)),
                neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = (m.varphi + m.varphi) + (m.zeta + m.zeta) := by rw [ha, hb]
        _ = (m.varphi + m.zeta) + (m.varphi + m.zeta) := add_add_add_comm _ _ _ _
        _ = 2 * (m.varphi + m.zeta) := (m110_two_mul (m.varphi + m.zeta)).symm
    rw [← m110_sub_div, h_alg, mul_comm 2 _, mul_div_cancel_right _ two_ne_zero]
  · rw [hp2, hp3]
    have h_alg :
        ((m.Sigma + m.varphi) - (m.theta + m.zeta)) -
        ((m.Sigma - m.varphi) - (m.theta - m.zeta)) =
        2 * (m.varphi - m.zeta) := by
      calc ((m.Sigma + m.varphi) - (m.theta + m.zeta)) -
           ((m.Sigma - m.varphi) - (m.theta - m.zeta))
        _ = ((m.Sigma + m.varphi) - (m.Sigma - m.varphi)) -
            ((m.theta + m.zeta) - (m.theta - m.zeta)) := h_sub_sub _ _ _ _
        _ = (m.varphi + m.varphi) - (m.zeta + m.zeta) := by rw [ha, hb]
        _ = (m.varphi - m.zeta) + (m.varphi - m.zeta) := (sub_add_sub_comm _ _ _ _).symm
        _ = 2 * (m.varphi - m.zeta) := (m110_two_mul (m.varphi - m.zeta)).symm
    rw [← m110_sub_div, h_alg, mul_comm 2 _, mul_div_cancel_right _ two_ne_zero]

/-- Exact branch phase differences across the two diagonal Josephson junction arms `(1, 3)` and `(2, 4)`:
    `phi_1 - phi_3 = theta + varphi` and `phi_2 - phi_4 = varphi - theta` (zero `Sigma`, zero `zeta`). -/
theorem m110_diagonal_josephson_branch_diffs (p : m110_NodeCoords F) :
    let m := m110_toNormalModes p
    p.phi_1 - p.phi_3 = m.theta + m.varphi ∧
    p.phi_2 - p.phi_4 = m.varphi - m.theta := by
  dsimp only
  have h_horiz := m110_horizontal_capacitor_branch_diffs p
  have h_vert := m110_vertical_inductor_branch_diffs p
  dsimp only at h_horiz h_vert
  let m := m110_toNormalModes p
  refine ⟨?_, ?_⟩
  · calc p.phi_1 - p.phi_3
      _ = (p.phi_1 - p.phi_4) - (p.phi_3 - p.phi_4) := by
          rw [sub_eq_add_neg (p.phi_1 - p.phi_4), neg_sub, sub_add_sub_cancel]
      _ = (m.varphi + m.zeta) - (m.zeta - m.theta) := by rw [h_vert.1, h_horiz.2]
      _ = m.theta + m.varphi := by
          rw [sub_eq_add_neg (m.varphi + m.zeta), neg_sub m.zeta m.theta,
              sub_eq_add_neg m.theta m.zeta, add_add_add_comm m.varphi m.zeta m.theta (-m.zeta),
              add_neg_cancel, add_zero, add_comm m.varphi m.theta]
  · calc p.phi_2 - p.phi_4
      _ = (p.phi_2 - p.phi_3) + (p.phi_3 - p.phi_4) :=
          (sub_add_sub_cancel p.phi_2 p.phi_3 p.phi_4).symm
      _ = (m.varphi - m.zeta) + (m.zeta - m.theta) := by rw [h_vert.2, h_horiz.2]
      _ = m.varphi - m.theta := sub_add_sub_cancel m.varphi m.zeta m.theta

/-! ### Section 110.5: Exact Capacitive, Inductive, and Josephson Normal-Mode Decoupling -/

/-- Full 4-branch symmetric capacitive kinetic energy across horizontal capacitors `C` on
    `(1, 2), (3, 4)` and diagonal Josephson junction capacitances `C_J` on `(1, 3), (2, 4)`. -/
def m110_symCapKinetic (C C_J : F) (dp : m110_NodeCoords F) : F :=
  (C / 2) * (sq (dp.phi_1 - dp.phi_2) + sq (dp.phi_3 - dp.phi_4)) +
  (C_J / 2) * (sq (dp.phi_1 - dp.phi_3) + sq (dp.phi_2 - dp.phi_4))

/-- **Theorem 110.3 (`invented_m110_symmetric_zero_pi_capacitance_quadratic_form_exact_diagonalization`)**:
    On the symmetric 4-node `0–π` bridge circuit with horizontal capacitances `C` on `(1, 2), (3, 4)`
    and diagonal junction capacitances `C_J` on `(1, 3), (2, 4)`, the 4-branch capacitive kinetic
    energy diagonalizes identically with zero cross-terms and zero `dSigma` dependence to
    `((C + C_J) * sq dtheta + C_J * sq dvarphi) + C * sq dzeta`. -/
theorem invented_m110_symmetric_zero_pi_capacitance_quadratic_form_exact_diagonalization
    (C C_J : F) (dp : m110_NodeCoords F) :
    let dm := m110_toNormalModes dp
    m110_symCapKinetic C C_J dp =
      ((C + C_J) * sq dm.theta + C_J * sq dm.varphi) + C * sq dm.zeta := by
  dsimp only [m110_symCapKinetic]
  have hh := m110_horizontal_capacitor_branch_diffs dp
  have hd := m110_diagonal_josephson_branch_diffs dp
  dsimp only at hh hd
  let dm := m110_toNormalModes dp
  rw [hh.1, hh.2, hd.1, hd.2,
      m110_sq_sub_comm dm.zeta dm.theta,
      m110_sq_sub_comm dm.varphi dm.theta,
      m110_parallelogram_sq_identity dm.theta dm.zeta,
      m110_parallelogram_sq_identity dm.theta dm.varphi]
  have hC : (C / 2) * (2 * (sq dm.theta + sq dm.zeta)) = C * (sq dm.theta + sq dm.zeta) := by
    rw [← mul_assoc (C / 2) 2 _, div_mul_cancel C two_ne_zero]
  have hCJ : (C_J / 2) * (2 * (sq dm.theta + sq dm.varphi)) = C_J * (sq dm.theta + sq dm.varphi) := by
    rw [← mul_assoc (C_J / 2) 2 _, div_mul_cancel C_J two_ne_zero]
  rw [hC, hCJ, mul_add C, mul_add C_J]
  calc (C * sq dm.theta + C * sq dm.zeta) + (C_J * sq dm.theta + C_J * sq dm.varphi)
    _ = (C * sq dm.theta + C_J * sq dm.theta) + (C * sq dm.zeta + C_J * sq dm.varphi) :=
        add_add_add_comm _ _ _ _
    _ = (C + C_J) * sq dm.theta + (C_J * sq dm.varphi + C * sq dm.zeta) := by
        rw [← add_mul C C_J (sq dm.theta), add_comm (C * sq dm.zeta) (C_J * sq dm.varphi)]
    _ = ((C + C_J) * sq dm.theta + C_J * sq dm.varphi) + C * sq dm.zeta :=
        (add_assoc _ _ _).symm

/-- Symmetric 2-branch superinductive potential energy across vertical arms `(1, 4)` and `(2, 3)`. -/
def m110_symIndPotential (E_L : F) (p : m110_NodeCoords F) : F :=
  (E_L / 2) * (sq (p.phi_1 - p.phi_4) + sq (p.phi_2 - p.phi_3))

/-- **Theorem 110.4 (`invented_m110_symmetric_zero_pi_inductance_quadratic_form_exact_diagonalization`)**:
    With superinductors of inductive energy scale `E_L` across vertical edges `(1, 4)` and `(2, 3)`,
    the inductive potential energy `(E_L / 2) * (sq (phi_1 - phi_4) + sq (phi_2 - phi_3))`
    diagonalizes identically to `E_L * sq varphi + E_L * sq zeta`, with zero `Sigma`-dependence,
    zero `theta`-confinement (preserving `2π`-periodicity of `theta`), and zero `varphi * zeta` cross-term. -/
theorem invented_m110_symmetric_zero_pi_inductance_quadratic_form_exact_diagonalization
    (E_L : F) (p : m110_NodeCoords F) :
    let m := m110_toNormalModes p
    m110_symIndPotential E_L p = E_L * sq m.varphi + E_L * sq m.zeta := by
  dsimp only [m110_symIndPotential]
  have hv := m110_vertical_inductor_branch_diffs p
  dsimp only at hv
  let m := m110_toNormalModes p
  rw [hv.1, hv.2, m110_parallelogram_sq_identity m.varphi m.zeta,
      ← mul_assoc (E_L / 2) 2 _, div_mul_cancel E_L two_ne_zero, mul_add]

/-- Operational trigonometric cosine-addition and even-parity axioms over `OrderedField F`. -/
structure m110_CosSinAdditionLaw (cos sin : F → F) : Prop where
  cos_even : ∀ x : F, cos (-x) = cos x
  cos_add  : ∀ a b : F, cos (a + b) = cos a * cos b - sin a * sin b
  cos_sub  : ∀ a b : F, cos (a - b) = cos a * cos b + sin a * sin b

/-- Diagonal 2-junction Josephson potential energy `- E_J * (cos(phi_1 - phi_3) + cos(phi_2 - phi_4))`. -/
def m110_josephsonPotential (E_J : F) (cos : F → F) (p : m110_NodeCoords F) : F :=
  -(E_J * (cos (p.phi_1 - p.phi_3) + cos (p.phi_2 - p.phi_4)))

/-- **Theorem 110.5 (`invented_m110_josephson_diagonal_arms_decouple_completely_from_harmonic_zeta_mode`)**:
    Across the diagonal Josephson arms `(1, 3)` and `(2, 4)`, the branch phase differences satisfy
    `phi_1 - phi_3 = theta + varphi` and `phi_2 - phi_4 = varphi - theta`, carrying zero dependence
    on `Sigma` and zero dependence on `zeta`. Under `m110_CosSinAdditionLaw`,
    `cos(theta + varphi) + cos(varphi - theta) = 2 * (cos theta * cos varphi)`, so the non-linear
    Josephson potential reduces to `-(2 * E_J * (cos theta * cos varphi))` and is strictly invariant
    under arbitrary variations of the harmonic `zeta` and gauge `Sigma` coordinates. -/
theorem invented_m110_josephson_diagonal_arms_decouple_completely_from_harmonic_zeta_mode
    (E_J : F) {cos sin : F → F} (htrig : m110_CosSinAdditionLaw cos sin)
    (p : m110_NodeCoords F) :
    let m := m110_toNormalModes p
    (p.phi_1 - p.phi_3 = m.theta + m.varphi) ∧
    (p.phi_2 - p.phi_4 = m.varphi - m.theta) ∧
    (cos (m.theta + m.varphi) + cos (m.varphi - m.theta) =
      2 * (cos m.theta * cos m.varphi)) ∧
    (m110_josephsonPotential E_J cos p =
      -(2 * E_J * (cos m.theta * cos m.varphi))) ∧
    (∀ Sigma' zeta' : F,
      m110_josephsonPotential E_J cos
        (m110_fromNormalModes ⟨Sigma', m.theta, m.varphi, zeta'⟩) =
      m110_josephsonPotential E_J cos p) := by
  dsimp only
  have hd := m110_diagonal_josephson_branch_diffs p
  dsimp only at hd
  let m := m110_toNormalModes p
  have h_cos_sum : ∀ a b : F, cos (a + b) + cos (b - a) = 2 * (cos a * cos b) := by
    intro a b
    have h_even_sub : cos (b - a) = cos (a - b) := by
      rw [← neg_sub a b, htrig.cos_even]
    rw [h_even_sub, htrig.cos_add, htrig.cos_sub]
    calc (cos a * cos b - sin a * sin b) + (cos a * cos b + sin a * sin b)
      _ = (cos a * cos b + cos a * cos b) + (-(sin a * sin b) + sin a * sin b) := by
          rw [sub_eq_add_neg (cos a * cos b) (sin a * sin b), add_add_add_comm]
      _ = cos a * cos b + cos a * cos b := by rw [neg_add_cancel, add_zero]
      _ = 2 * (cos a * cos b) := (m110_two_mul (cos a * cos b)).symm
  have h_pot : ∀ q : m110_NodeCoords F,
      m110_josephsonPotential E_J cos q =
        -(2 * E_J * (cos (m110_toNormalModes q).theta * cos (m110_toNormalModes q).varphi)) := by
    intro q
    have hdq := m110_diagonal_josephson_branch_diffs q
    dsimp only at hdq
    unfold m110_josephsonPotential
    rw [hdq.1, hdq.2, h_cos_sum, ← mul_assoc E_J 2 _, mul_comm E_J 2]
  refine ⟨hd.1, hd.2, h_cos_sum m.theta m.varphi, h_pot p, ?_⟩
  intro Sigma' zeta'
  let m' : m110_NormalModes F := ⟨Sigma', m.theta, m.varphi, zeta'⟩
  have h_bij :=
    (invented_m110_four_node_zero_pi_hadamard_normal_mode_orthogonal_bijection (F := F)).2.2 m'
  rw [h_pot (m110_fromNormalModes m'), h_bij, h_pot p]

/-- **Theorem 110.6 (`invented_m110_heavy_theta_vs_light_varphi_anisotropic_mass_ratio_hierarchy`)**:
    In the Kitaev–Brooks–Preskill `0–π` regime `0 < C_J < C`, the effective `theta` capacitance
    `C + C_J` strictly exceeds the effective `varphi` capacitance `C_J`, and their mass anisotropy
    ratio decomposes identically as `(C + C_J) / C_J = 1 + C / C_J` with strict lower bound
    `2 < (C + C_J) / C_J`. -/
theorem invented_m110_heavy_theta_vs_light_varphi_anisotropic_mass_ratio_hierarchy
    {C C_J : F} (hCJ : (0 : F) < C_J) (hC_gt : C_J < C) :
    C_J < C + C_J ∧
    (C + C_J) / C_J = 1 + C / C_J ∧
    (2 : F) < (C + C_J) / C_J := by
  have hC_pos : (0 : F) < C := OrderedField.lt_trans hCJ hC_gt
  have hCJ_ne : C_J ≠ 0 := ne_of_gt hCJ
  have h_mass_lt : C_J < C + C_J := by
    have h1 := OrderedField.add_lt_add_left hC_pos C_J
    rw [add_zero, add_comm C_J C] at h1
    exact h1
  have h_ratio_eq : (C + C_J) / C_J = 1 + C / C_J := by
    rw [m110_add_div, div_eq_mul_inv C_J C_J, mul_inv_cancel hCJ_ne, add_comm]
  have h_gt_one : (1 : F) < C / C_J := by
    have hm := mul_lt_mul_of_pos_right hC_gt (inv_pos hCJ)
    rw [mul_inv_cancel hCJ_ne, ← div_eq_mul_inv C C_J] at hm
    exact hm
  have h_gt_two : (2 : F) < (C + C_J) / C_J := by
    rw [h_ratio_eq]
    exact OrderedField.add_lt_add_left h_gt_one 1
  exact ⟨h_mass_lt, h_ratio_eq, h_gt_two⟩

/-! ### Section 110.6: Fabrication Component Disorder & Schrieffer–Wolff `O(δ²)` Suppression -/

/-- Exact asymmetric 2-branch quadratic decomposition:
    `(A_1 / 2) * sq (u + v) + (A_2 / 2) * sq (u - v) = ((A_1 + A_2) / 2) * (sq u + sq v) + (A_1 - A_2) * u * v`. -/
theorem m110_asymmetric_pair_quadratic_decomposition (A_1 A_2 u v : F) :
    (A_1 / 2) * sq (u + v) + (A_2 / 2) * sq (u - v) =
      ((A_1 + A_2) / 2) * (sq u + sq v) + (A_1 - A_2) * u * v := by
  apply eq_of_mul_right_cancel two_ne_zero
  have h_lhs :
      ((A_1 / 2) * sq (u + v) + (A_2 / 2) * sq (u - v)) * 2 =
      A_1 * sq (u + v) + A_2 * sq (u - v) := by
    rw [add_mul,
        mul_assoc (A_1 / 2) _ 2, mul_comm (sq (u + v)) 2, ← mul_assoc (A_1 / 2) 2 _,
        div_mul_cancel A_1 two_ne_zero,
        mul_assoc (A_2 / 2) _ 2, mul_comm (sq (u - v)) 2, ← mul_assoc (A_2 / 2) 2 _,
        div_mul_cancel A_2 two_ne_zero]
  have h_rhs :
      (((A_1 + A_2) / 2) * (sq u + sq v) + (A_1 - A_2) * u * v) * 2 =
      A_1 * sq (u + v) + A_2 * sq (u - v) := by
    rw [add_mul,
        mul_assoc ((A_1 + A_2) / 2) _ 2, mul_comm (sq u + sq v) 2,
        ← mul_assoc ((A_1 + A_2) / 2) 2 _, div_mul_cancel (A_1 + A_2) two_ne_zero]
    have h_cross : ((A_1 - A_2) * u * v) * 2 = (A_1 - A_2) * (2 * (u * v)) := by
      calc ((A_1 - A_2) * u * v) * 2
        _ = (A_1 - A_2) * ((u * v) * 2) := by rw [mul_assoc (A_1 - A_2) u v, mul_assoc]
        _ = (A_1 - A_2) * (2 * (u * v)) := by rw [mul_comm (u * v) 2]
    rw [h_cross, add_mul A_1 A_2 (sq u + sq v), sub_mul A_1 A_2 (2 * (u * v)),
        sub_eq_add_neg (A_1 * (2 * (u * v))) (A_2 * (2 * (u * v))),
        add_add_add_comm, ← mul_add A_1, ← sub_eq_add_neg, ← mul_sub A_2,
        ← m110_sq_add, ← m110_sq_sub]
  exact h_lhs.trans h_rhs.symm

/-- Disordered 4-branch capacitive kinetic energy with unequal horizontal capacitors `C_1, C_2`. -/
def m110_asymCapKinetic (C_1 C_2 C_J : F) (dp : m110_NodeCoords F) : F :=
  ((C_1 / 2) * sq (dp.phi_1 - dp.phi_2) + (C_2 / 2) * sq (dp.phi_3 - dp.phi_4)) +
  (C_J / 2) * (sq (dp.phi_1 - dp.phi_3) + sq (dp.phi_2 - dp.phi_4))

/-- Disordered 2-branch inductive potential energy with unequal vertical superinductors `E_L1, E_L2`. -/
def m110_asymIndPotential (E_L1 E_L2 : F) (p : m110_NodeCoords F) : F :=
  (E_L1 / 2) * sq (p.phi_1 - p.phi_4) + (E_L2 / 2) * sq (p.phi_2 - p.phi_3)

/-- **Theorem 110.7 (`invented_m110_component_asymmetry_exact_bilinear_zeta_cross_coupling`)**:
    Under component fabrication disorder `C_1, C_2` (`C_bar = (C_1 + C_2) / 2`, `dC = C_1 - C_2`)
    and `E_L1, E_L2` (`E_Lbar = (E_L1 + E_L2) / 2`, `dE_L = E_L1 - E_L2`), the disordered
    capacitive kinetic energy and superinductive potential energy equal their symmetric diagonal
    forms at `(C_bar, E_Lbar)` plus the exact bilinear spectator cross-couplings
    `dC * dtheta * dzeta` and `dE_L * varphi * zeta`. -/
theorem invented_m110_component_asymmetry_exact_bilinear_zeta_cross_coupling
    (C_1 C_2 C_J E_L1 E_L2 : F) (dp p : m110_NodeCoords F) :
    let dm := m110_toNormalModes dp
    let m := m110_toNormalModes p
    let C_bar := (C_1 + C_2) / 2
    let dC := C_1 - C_2
    let E_Lbar := (E_L1 + E_L2) / 2
    let dE_L := E_L1 - E_L2
    (m110_asymCapKinetic C_1 C_2 C_J dp =
      (((C_bar + C_J) * sq dm.theta + C_J * sq dm.varphi) + C_bar * sq dm.zeta) +
      dC * dm.theta * dm.zeta) ∧
    (m110_asymIndPotential E_L1 E_L2 p =
      (E_Lbar * sq m.varphi + E_Lbar * sq m.zeta) + dE_L * m.varphi * m.zeta) := by
  dsimp only
  have hh := m110_horizontal_capacitor_branch_diffs dp
  have hd := m110_diagonal_josephson_branch_diffs dp
  have hv := m110_vertical_inductor_branch_diffs p
  dsimp only at hh hd hv
  let dm := m110_toNormalModes dp
  let m := m110_toNormalModes p
  refine ⟨?_, ?_⟩
  · unfold m110_asymCapKinetic
    rw [hh.1, hh.2, m110_sq_sub_comm dm.zeta dm.theta,
        m110_asymmetric_pair_quadratic_decomposition C_1 C_2 dm.theta dm.zeta,
        hd.1, hd.2, m110_sq_sub_comm dm.varphi dm.theta,
        m110_parallelogram_sq_identity dm.theta dm.varphi,
        ← mul_assoc (C_J / 2) 2 _, div_mul_cancel C_J two_ne_zero]
    let C_bar := (C_1 + C_2) / 2
    let dC := C_1 - C_2
    rw [mul_add C_bar, mul_add C_J]
    calc ((C_bar * sq dm.theta + C_bar * sq dm.zeta) + dC * dm.theta * dm.zeta) +
         (C_J * sq dm.theta + C_J * sq dm.varphi)
      _ = ((C_bar * sq dm.theta + C_bar * sq dm.zeta) +
           (C_J * sq dm.theta + C_J * sq dm.varphi)) + dC * dm.theta * dm.zeta := by
          rw [add_assoc (C_bar * sq dm.theta + C_bar * sq dm.zeta),
              add_comm (dC * dm.theta * dm.zeta) (C_J * sq dm.theta + C_J * sq dm.varphi),
              ← add_assoc]
      _ = (((C_bar + C_J) * sq dm.theta + C_J * sq dm.varphi) + C_bar * sq dm.zeta) +
          dC * dm.theta * dm.zeta := by
          have h_inner :
              (C_bar * sq dm.theta + C_bar * sq dm.zeta) +
              (C_J * sq dm.theta + C_J * sq dm.varphi) =
              ((C_bar + C_J) * sq dm.theta + C_J * sq dm.varphi) + C_bar * sq dm.zeta := by
            calc (C_bar * sq dm.theta + C_bar * sq dm.zeta) +
                 (C_J * sq dm.theta + C_J * sq dm.varphi)
              _ = (C_bar * sq dm.theta + C_J * sq dm.theta) +
                  (C_bar * sq dm.zeta + C_J * sq dm.varphi) := add_add_add_comm _ _ _ _
              _ = (C_bar + C_J) * sq dm.theta + (C_J * sq dm.varphi + C_bar * sq dm.zeta) := by
                  rw [← add_mul C_bar C_J (sq dm.theta),
                      add_comm (C_bar * sq dm.zeta) (C_J * sq dm.varphi)]
              _ = ((C_bar + C_J) * sq dm.theta + C_J * sq dm.varphi) + C_bar * sq dm.zeta :=
                  (add_assoc _ _ _).symm
          rw [h_inner]
  · unfold m110_asymIndPotential
    rw [hv.1, hv.2, m110_asymmetric_pair_quadratic_decomposition E_L1 E_L2 m.varphi m.zeta,
        mul_add ((E_L1 + E_L2) / 2)]

/-- Disordered `zeta`-sector inductive potential `E_Lbar * sq zeta + dE_L * varphi * zeta`. -/
def m110_zetaModePotential (E_Lbar dE_L varphi zeta : F) : F :=
  E_Lbar * sq zeta + dE_L * varphi * zeta

/-- Adiabatic minimum `zeta_min = -(dE_L / (2 * E_Lbar)) * varphi` of the gapped `zeta` mode. -/
def m110_zetaAdiabaticMin (E_Lbar dE_L varphi : F) : F :=
  -(dE_L / (2 * E_Lbar)) * varphi

/-- Effective Schrieffer–Wolff renormalized `varphi` inductive energy `E_Lbar - sq dE_L / (4 * E_Lbar)`. -/
def m110_renormalizedInductance (E_Lbar dE_L : F) : F :=
  E_Lbar - sq dE_L / (4 * E_Lbar)

/-- Exact completion-of-the-square identity for eliminating the gapped `zeta` mode. -/
theorem m110_complete_square_zeta {E_Lbar : F} (hE : E_Lbar ≠ 0) (dE_L varphi zeta : F) :
    m110_zetaModePotential E_Lbar dE_L varphi zeta =
      E_Lbar * sq (zeta - m110_zetaAdiabaticMin E_Lbar dE_L varphi) -
      (sq dE_L / (4 * E_Lbar)) * sq varphi := by
  unfold m110_zetaModePotential m110_zetaAdiabaticMin
  have h22 : (2 : F) * 2 = 4 := m110_two_mul 2
  have h2E : 2 * E_Lbar ≠ 0 := mul_ne_zero two_ne_zero hE
  have h4E : 4 * E_Lbar ≠ 0 := mul_ne_zero four_ne_zero hE
  let s := (dE_L / (2 * E_Lbar)) * varphi
  have h_sub_neg : zeta - (-(dE_L / (2 * E_Lbar)) * varphi) = zeta + s := by
    rw [neg_mul, sub_eq_add_neg, neg_neg]
  have h_2Es : (2 * E_Lbar) * s = dE_L * varphi := by
    calc (2 * E_Lbar) * ((dE_L / (2 * E_Lbar)) * varphi)
      _ = ((2 * E_Lbar) * (dE_L / (2 * E_Lbar))) * varphi := (mul_assoc _ _ _).symm
      _ = dE_L * varphi := by rw [mul_div_cancel_left dE_L h2E]
  have h_lin : E_Lbar * (2 * (zeta * s)) = dE_L * varphi * zeta := by
    calc E_Lbar * (2 * (zeta * s))
      _ = ((E_Lbar * 2) * s) * zeta := by
          rw [mul_comm zeta s, ← mul_assoc 2 s zeta, ← mul_assoc E_Lbar (2 * s) zeta,
              ← mul_assoc E_Lbar 2 s]
      _ = ((2 * E_Lbar) * s) * zeta := by rw [mul_comm E_Lbar 2]
      _ = dE_L * varphi * zeta := by rw [h_2Es]
  have h_quad : E_Lbar * sq s = (sq dE_L / (4 * E_Lbar)) * sq varphi := by
    apply eq_of_mul_right_cancel h4E
    have h_4EE : E_Lbar * (4 * E_Lbar) = sq (2 * E_Lbar) := by
      calc E_Lbar * (4 * E_Lbar)
        _ = 4 * (E_Lbar * E_Lbar) := by
            rw [← mul_assoc E_Lbar 4 E_Lbar, mul_comm E_Lbar 4, mul_assoc]
        _ = (2 * 2) * (E_Lbar * E_Lbar) := by rw [h22]
        _ = (2 * E_Lbar) * (2 * E_Lbar) := mul_mul_mul_comm 2 2 E_Lbar E_Lbar
    calc (E_Lbar * sq s) * (4 * E_Lbar)
      _ = (E_Lbar * (4 * E_Lbar)) * sq s := by
          rw [mul_assoc E_Lbar (sq s) (4 * E_Lbar), mul_comm (sq s) (4 * E_Lbar), ← mul_assoc]
      _ = sq ((2 * E_Lbar) * s) := by
          rw [h_4EE]
          unfold sq
          exact mul_mul_mul_comm (2 * E_Lbar) (2 * E_Lbar) s s
      _ = sq dE_L * sq varphi := by
          rw [h_2Es]
          exact mul_mul_mul_comm dE_L varphi dE_L varphi
      _ = ((sq dE_L / (4 * E_Lbar)) * (4 * E_Lbar)) * sq varphi := by
          rw [div_mul_cancel _ h4E]
      _ = ((sq dE_L / (4 * E_Lbar)) * sq varphi) * (4 * E_Lbar) := by
          rw [mul_assoc (sq dE_L / (4 * E_Lbar)) (4 * E_Lbar) (sq varphi),
              mul_comm (4 * E_Lbar) (sq varphi), ← mul_assoc]
  rw [h_sub_neg, m110_sq_add, mul_add E_Lbar, mul_add E_Lbar, h_lin, h_quad,
      add_comm (E_Lbar * sq zeta) _, add_assoc, add_comm ((sq dE_L / (4 * E_Lbar)) * sq varphi) _,
      ← add_assoc, add_sub_cancel, add_comm]

/-- Exact harmonic-mean reduction of the renormalized inductance for physical branches `E_L1, E_L2`:
    `E_Lbar - sq dE_L / (4 * E_Lbar) = (2 * (E_L1 * E_L2)) / (E_L1 + E_L2)`. -/
theorem m110_harmonic_mean_inductance_identity {E_L1 E_L2 : F} (hsum : E_L1 + E_L2 ≠ 0) :
    m110_renormalizedInductance ((E_L1 + E_L2) / 2) (E_L1 - E_L2) =
      (2 * (E_L1 * E_L2)) / (E_L1 + E_L2) := by
  unfold m110_renormalizedInductance
  have h22 : (2 : F) * 2 = 4 := m110_two_mul 2
  have h4half : 4 * ((E_L1 + E_L2) / 2) = 2 * (E_L1 + E_L2) := by
    calc 4 * ((E_L1 + E_L2) / 2)
      _ = (2 * 2) * ((E_L1 + E_L2) / 2) := by rw [h22]
      _ = 2 * (2 * ((E_L1 + E_L2) / 2)) := mul_assoc 2 2 _
      _ = 2 * (E_L1 + E_L2) := by rw [mul_div_cancel_left _ two_ne_zero]
  have h_denom : 2 * (E_L1 + E_L2) ≠ 0 := mul_ne_zero two_ne_zero hsum
  rw [h4half]
  apply eq_of_mul_right_cancel h_denom
  have h_lhs :
      (((E_L1 + E_L2) / 2) - sq (E_L1 - E_L2) / (2 * (E_L1 + E_L2))) * (2 * (E_L1 + E_L2)) =
      sq (E_L1 + E_L2) - sq (E_L1 - E_L2) := by
    rw [sub_mul, div_mul_cancel _ h_denom]
    have h_first : ((E_L1 + E_L2) / 2) * (2 * (E_L1 + E_L2)) = sq (E_L1 + E_L2) := by
      rw [← mul_assoc ((E_L1 + E_L2) / 2) 2 _, div_mul_cancel _ two_ne_zero]
      rfl
    rw [h_first]
  have h_diff4 : sq (E_L1 + E_L2) - sq (E_L1 - E_L2) = 4 * (E_L1 * E_L2) := by
    rw [m110_sq_add, m110_sq_sub]
    calc ((sq E_L1 + sq E_L2) + 2 * (E_L1 * E_L2)) - ((sq E_L1 + sq E_L2) - 2 * (E_L1 * E_L2))
      _ = 2 * (E_L1 * E_L2) + 2 * (E_L1 * E_L2) := by
          rw [sub_eq_add_neg ((sq E_L1 + sq E_L2) + 2 * (E_L1 * E_L2)),
              sub_eq_add_neg (sq E_L1 + sq E_L2), neg_add, neg_neg,
              add_add_add_comm, add_neg_cancel, zero_add]
      _ = 2 * (2 * (E_L1 * E_L2)) := (m110_two_mul _).symm
      _ = 4 * (E_L1 * E_L2) := by rw [← mul_assoc 2 2 _, h22]
  have h_rhs :
      ((2 * (E_L1 * E_L2)) / (E_L1 + E_L2)) * (2 * (E_L1 + E_L2)) = 4 * (E_L1 * E_L2) := by
    calc ((2 * (E_L1 * E_L2)) / (E_L1 + E_L2)) * (2 * (E_L1 + E_L2))
      _ = (((2 * (E_L1 * E_L2)) / (E_L1 + E_L2)) * (E_L1 + E_L2)) * 2 := by
          rw [mul_comm 2 (E_L1 + E_L2), ← mul_assoc]
      _ = (2 * (E_L1 * E_L2)) * 2 := by rw [div_mul_cancel _ hsum]
      _ = 4 * (E_L1 * E_L2) := by
          rw [mul_comm (2 * (E_L1 * E_L2)) 2, ← mul_assoc 2 2 _, h22]
  exact (h_lhs.trans h_diff4).trans h_rhs.symm

/-- **Theorem 110.8 (`invented_m110_schrieffer_wolff_second_order_suppression_of_linear_disorder`)**:
    Adiabatic Schrieffer–Wolff elimination of the gapped harmonic `zeta`-mode (`E_Lbar > 0`) at its
    exact minimum `zeta_min = -(dE_L / (2 * E_Lbar)) * varphi` yields:
    1. Exact variational reduction of the effective `varphi` potential from `E_Lbar * sq varphi`
       to `(E_Lbar - sq dE_L / (4 * E_Lbar)) * sq varphi` (attained at `zeta = zeta_min` and
       lower-bounding `E_Lbar * sq varphi + E_zeta(zeta)` for all `zeta`),
    2. Exact even-parity quadratic `O(dE_L^2)` immunity (`E_L_eff(-dE_L) = E_L_eff(dE_L)` — zero
       first-order linear shift in `dE_L`),
    3. Strict positive inductive stability `0 < E_Lbar - sq dE_L / (4 * E_Lbar)` whenever
       `-(2 * E_Lbar) < dE_L ∧ dE_L < 2 * E_Lbar` (i.e. `|dE_L| < 2 * E_Lbar`, satisfied
       automatically whenever `E_L1 > 0 ∧ E_L2 > 0`). -/
theorem invented_m110_schrieffer_wolff_second_order_suppression_of_linear_disorder
    {E_Lbar : F} (hE : (0 : F) < E_Lbar) (dE_L varphi : F) :
    let zeta_min := m110_zetaAdiabaticMin E_Lbar dE_L varphi
    (E_Lbar * sq varphi + m110_zetaModePotential E_Lbar dE_L varphi zeta_min =
      m110_renormalizedInductance E_Lbar dE_L * sq varphi) ∧
    (∀ zeta : F,
      m110_renormalizedInductance E_Lbar dE_L * sq varphi ≤
      E_Lbar * sq varphi + m110_zetaModePotential E_Lbar dE_L varphi zeta) ∧
    (m110_renormalizedInductance E_Lbar (-dE_L) =
      m110_renormalizedInductance E_Lbar dE_L) ∧
    ((-(2 * E_Lbar) < dE_L ∧ dE_L < 2 * E_Lbar) →
      (0 : F) < m110_renormalizedInductance E_Lbar dE_L) := by
  dsimp only
  have h22 : (2 : F) * 2 = 4 := m110_two_mul 2
  have hE_ne : E_Lbar ≠ 0 := ne_of_gt hE
  let zeta_min := m110_zetaAdiabaticMin E_Lbar dE_L varphi
  have h_at_min :
      E_Lbar * sq varphi + m110_zetaModePotential E_Lbar dE_L varphi zeta_min =
      m110_renormalizedInductance E_Lbar dE_L * sq varphi := by
    rw [m110_complete_square_zeta hE_ne dE_L varphi zeta_min, sub_self]
    have hsq0 : sq (0 : F) = 0 := mul_zero 0
    rw [hsq0, mul_zero, sub_eq_add_neg 0 _, zero_add, ← sub_eq_add_neg,
        ← sub_mul E_Lbar _ (sq varphi)]
    rfl
  have h_var_bound : ∀ zeta : F,
      m110_renormalizedInductance E_Lbar dE_L * sq varphi ≤
      E_Lbar * sq varphi + m110_zetaModePotential E_Lbar dE_L varphi zeta := by
    intro zeta
    apply hyst_sub_nonneg_iff.mp
    rw [m110_complete_square_zeta hE_ne dE_L varphi zeta]
    unfold m110_renormalizedInductance
    have h_diff :
        (E_Lbar * sq varphi +
          (E_Lbar * sq (zeta - zeta_min) - (sq dE_L / (4 * E_Lbar)) * sq varphi)) -
        ((E_Lbar - sq dE_L / (4 * E_Lbar)) * sq varphi) =
        E_Lbar * sq (zeta - zeta_min) := by
      rw [sub_mul E_Lbar _ (sq varphi),
          sub_eq_add_neg (E_Lbar * sq (zeta - zeta_min)) _,
          ← add_assoc (E_Lbar * sq varphi) (E_Lbar * sq (zeta - zeta_min)) _,
          add_comm (E_Lbar * sq varphi) (E_Lbar * sq (zeta - zeta_min)),
          add_assoc (E_Lbar * sq (zeta - zeta_min)),
          ← sub_eq_add_neg (E_Lbar * sq varphi),
          sub_eq_add_neg (E_Lbar * sq (zeta - zeta_min) + _) _,
          add_assoc, add_neg_cancel, add_zero]
    rw [h_diff]
    exact mul_nonneg (le_of_lt hE) (sq_nonneg _)
  have h_even :
      m110_renormalizedInductance E_Lbar (-dE_L) =
      m110_renormalizedInductance E_Lbar dE_L := by
    unfold m110_renormalizedInductance
    rw [m110_sq_neg]
  have h_stab :
      (-(2 * E_Lbar) < dE_L ∧ dE_L < 2 * E_Lbar) →
      (0 : F) < m110_renormalizedInductance E_Lbar dE_L := by
    intro h_bnd
    unfold m110_renormalizedInductance
    have h1 : (0 : F) < 2 * E_Lbar - dE_L := sub_pos_of_lt h_bnd.2
    have h2 : (0 : F) < 2 * E_Lbar + dE_L := by
      have ha := OrderedField.add_lt_add_left h_bnd.1 (2 * E_Lbar)
      rw [add_neg_cancel] at ha
      exact ha
    have h_prod : (0 : F) < (2 * E_Lbar - dE_L) * (2 * E_Lbar + dE_L) :=
      OrderedField.mul_pos h1 h2
    have h_diff_sq :
        (2 * E_Lbar - dE_L) * (2 * E_Lbar + dE_L) = (4 * E_Lbar) * E_Lbar - sq dE_L := by
      unfold sq
      calc (2 * E_Lbar - dE_L) * (2 * E_Lbar + dE_L)
        _ = (2 * E_Lbar - dE_L) * (2 * E_Lbar) + (2 * E_Lbar - dE_L) * dE_L :=
            mul_add _ _ _
        _ = ((2 * E_Lbar) * (2 * E_Lbar) - dE_L * (2 * E_Lbar)) +
            ((2 * E_Lbar) * dE_L - dE_L * dE_L) := by rw [sub_mul, sub_mul]
        _ = (2 * E_Lbar) * (2 * E_Lbar) - dE_L * dE_L := by
            rw [mul_comm dE_L (2 * E_Lbar)]
            exact sub_add_sub_cancel _ _ _
        _ = (4 * E_Lbar) * E_Lbar - dE_L * dE_L := by
            rw [mul_mul_mul_comm 2 E_Lbar 2 E_Lbar, h22, mul_assoc 4 E_Lbar E_Lbar]
    rw [h_diff_sq] at h_prod
    have h4E_pos : (0 : F) < 4 * E_Lbar := OrderedField.mul_pos four_pos hE
    have h4E_ne : 4 * E_Lbar ≠ 0 := ne_of_gt h4E_pos
    have h_div : (0 : F) < ((4 * E_Lbar) * E_Lbar - sq dE_L) / (4 * E_Lbar) :=
      div_pos h_prod h4E_pos
    rw [m110_sub_div, mul_comm (4 * E_Lbar) E_Lbar, mul_div_cancel_right E_Lbar h4E_ne] at h_div
    exact h_div
  exact ⟨h_at_min, h_var_bound, h_even, h_stab⟩

/-! ### Section 110.7: Disjoint `θ` Exponential `T_1` Protection & Multi-Valley `φ` `T_2` Protection -/

/-- Recursive natural-number exponential barrier decay factor `r^k` over `OrderedField F`. -/
def m110_pow (r : F) : Nat → F
  | 0 => 1
  | k + 1 => r * m110_pow r k

/-- Strict positivity of `r^k` for `0 < r`. -/
theorem m110_pow_pos {r : F} (hr : (0 : F) < r) : ∀ k : Nat, (0 : F) < m110_pow r k
  | 0 => OrderedField.zero_lt_one
  | k + 1 => OrderedField.mul_pos hr (m110_pow_pos hr k)

/-- Majority-valley rational wavefunction amplitude `(1 - sq t) / (1 + sq t)`. -/
def m110_thetaBulkAmp (t : F) : F :=
  (1 - sq t) / (1 + sq t)

/-- Barrier-tail rational wavefunction amplitude `(2 * t) / (1 + sq t)`. -/
def m110_thetaTailAmp (t : F) : F :=
  (2 * t) / (1 + sq t)

/-- Exact Pythagorean unit `L^2` normalization `sq (bulk t) + sq (tail t) = 1` over any `OrderedField F`. -/
theorem m110_pythagorean_wavefunction_unit_norm (t : F) :
    sq (m110_thetaBulkAmp t) + sq (m110_thetaTailAmp t) = 1 := by
  unfold m110_thetaBulkAmp m110_thetaTailAmp
  have h_denom_pos : (0 : F) < 1 + sq t :=
    add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg t)
  have h_denom_ne : 1 + sq t ≠ 0 := ne_of_gt h_denom_pos
  have h_sq_denom_ne : sq (1 + sq t) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h_denom_ne)
  rw [m110_sq_div _ h_denom_ne, m110_sq_div _ h_denom_ne, ← m110_add_div]
  apply eq_of_mul_right_cancel h_sq_denom_ne
  rw [div_mul_cancel _ h_sq_denom_ne, one_mul,
      m110_sq_sub 1 (sq t), m110_sq_add 1 (sq t), one_mul]
  have h4t : sq (2 * t) = 2 * sq t + 2 * sq t := by
    calc sq (2 * t)
      _ = (2 * 2) * sq t := mul_mul_mul_comm 2 t 2 t
      _ = (2 + 2) * sq t := by rw [m110_two_mul 2]
      _ = 2 * sq t + 2 * sq t := add_mul 2 2 (sq t)
  rw [h4t, ← add_assoc ((sq (1 : F) + sq (sq t)) - 2 * sq t) (2 * sq t) (2 * sq t),
      sub_add_cancel]

/-- **Theorem 110.9 (`invented_m110_disjoint_theta_wavefunction_exponential_t1_matrix_element_bound`)**:
    For logical states `psi_0 = (bulk(r^k), tail(r^k))` (localized at `theta = 0`) and
    `psi_1 = (-tail(r^k), bulk(r^k))` (localized at `theta = π`) separated by a `k`-cell
    supercapacitive barrier with exponential decay factor `0 < r < 1`:
    1. Both logical wavefunctions maintain exact unit normalization (`sq psi_0.1 + sq psi_0.2 = 1`
       and `sq psi_1.1 + sq psi_1.2 = 1`) and exact orthogonality (`psi_0 · psi_1 = 0`),
    2. The barrier tail factor strictly decays exponentially with cell count: `0 < r^(k+1) < r^k`,
    3. The local valley relaxation tail amplitude `tail(r^k)` satisfies `0 < tail(r^k) < 2 * r^k`. -/
theorem invented_m110_disjoint_theta_wavefunction_exponential_t1_matrix_element_bound
    {r : F} (hr0 : (0 : F) < r) (hr1 : r < 1) (k : Nat) :
    let rk := m110_pow r k
    (sq (m110_thetaBulkAmp rk) + sq (m110_thetaTailAmp rk) = 1) ∧
    (sq (-(m110_thetaTailAmp rk)) + sq (m110_thetaBulkAmp rk) = 1) ∧
    (m110_thetaBulkAmp rk * (-(m110_thetaTailAmp rk)) +
      m110_thetaTailAmp rk * m110_thetaBulkAmp rk = 0) ∧
    ((0 : F) < m110_pow r (k + 1) ∧ m110_pow r (k + 1) < m110_pow r k) ∧
    ((0 : F) < m110_thetaTailAmp rk ∧ m110_thetaTailAmp rk < 2 * rk) := by
  dsimp only
  let rk := m110_pow r k
  have hrk_pos : (0 : F) < rk := m110_pow_pos hr0 k
  have hrk1_pos : (0 : F) < m110_pow r (k + 1) := m110_pow_pos hr0 (k + 1)
  have h_norm0 : sq (m110_thetaBulkAmp rk) + sq (m110_thetaTailAmp rk) = 1 :=
    m110_pythagorean_wavefunction_unit_norm rk
  have h_norm1 : sq (-(m110_thetaTailAmp rk)) + sq (m110_thetaBulkAmp rk) = 1 := by
    rw [m110_sq_neg, add_comm]
    exact h_norm0
  have h_orth :
      m110_thetaBulkAmp rk * (-(m110_thetaTailAmp rk)) +
      m110_thetaTailAmp rk * m110_thetaBulkAmp rk = 0 := by
    rw [mul_neg, mul_comm (m110_thetaTailAmp rk) (m110_thetaBulkAmp rk), neg_add_cancel]
  have h_exp_decay : m110_pow r (k + 1) < m110_pow r k := by
    show r * rk < rk
    have hm := mul_lt_mul_of_pos_right hr1 hrk_pos
    rw [one_mul] at hm
    exact hm
  have h_denom_gt_one : (1 : F) < 1 + sq rk := by
    have hsq_pos : (0 : F) < sq rk := sq_pos_of_ne_zero (ne_of_gt hrk_pos)
    have ha := OrderedField.add_lt_add_left hsq_pos 1
    rw [add_zero] at ha
    exact ha
  have h_denom_pos : (0 : F) < 1 + sq rk :=
    OrderedField.lt_trans OrderedField.zero_lt_one h_denom_gt_one
  have h_2rk_pos : (0 : F) < 2 * rk := OrderedField.mul_pos two_pos hrk_pos
  have h_tail_pos : (0 : F) < m110_thetaTailAmp rk :=
    div_pos h_2rk_pos h_denom_pos
  have h_tail_lt : m110_thetaTailAmp rk < 2 * rk := by
    unfold m110_thetaTailAmp
    have h_mul := mul_lt_mul_of_pos_left h_denom_gt_one h_2rk_pos
    rw [mul_one] at h_mul
    have h_div := mul_lt_mul_of_pos_right h_mul (inv_pos h_denom_pos)
    rw [← div_eq_mul_inv (2 * rk) (1 + sq rk),
        mul_assoc (2 * rk) (1 + sq rk) _, mul_inv_cancel (ne_of_gt h_denom_pos), mul_one] at h_div
    exact h_div
  exact ⟨h_norm0, h_norm1, h_orth, ⟨hrk1_pos, h_exp_decay⟩, ⟨h_tail_pos, h_tail_lt⟩⟩

/-- Strict antitonicity of multiplicative inversion on positive elements: `0 < a < b → inv b < inv a`. -/
private theorem m110_inv_strict_anti {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    inv b < inv a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have h_prod_inv : (0 : F) < inv a * inv b := OrderedField.mul_pos (inv_pos ha) (inv_pos hb)
  have hm := mul_lt_mul_of_pos_right hab h_prod_inv
  have h_lhs : a * (inv a * inv b) = inv b := by
    rw [← mul_assoc, mul_inv_cancel ha_ne, one_mul]
  have h_rhs : b * (inv a * inv b) = inv a := by
    rw [mul_comm (inv a) (inv b), ← mul_assoc, mul_inv_cancel hb_ne, one_mul]
  rw [h_lhs, h_rhs] at hm
  exact hm

/-- **Theorem 110.10 (`invented_m110_delocalized_varphi_multi_well_charge_and_flux_dephasing_suppression`)**:
    When the `0–π` logical states delocalize uniformly with weight `1 / M` across `m` fluxon
    valleys (`0 < M`), any localized single-valley energy defect `dE > 0` at valley `v_0 : Fin m`
    produces a diluted logical energy shift `finSum m (fun v => (1 / M) * (if v_0 = v then dE else 0)) = dE / M`,
    and increasing the delocalization valley count `0 < M_1 < M_2` strictly suppresses dephasing
    sensitivity (`0 < dE / M_2` and `dE / M_2 < dE / M_1`). -/
theorem invented_m110_delocalized_varphi_multi_well_charge_and_flux_dephasing_suppression
    {dE M_1 M_2 : F} (hdE : (0 : F) < dE) (hM1 : (0 : F) < M_1) (hM12 : M_1 < M_2) :
    ((0 : F) < dE / M_2) ∧
    (dE / M_2 < dE / M_1) ∧
    (∀ (m : Nat) (v_0 : Fin m) (M : F), M ≠ 0 →
      finSum m (fun v => ((1 : F) / M) * (if v_0 = v then dE else 0)) = dE / M) := by
  have hM2 : (0 : F) < M_2 := OrderedField.lt_trans hM1 hM12
  have h_pos : (0 : F) < dE / M_2 := div_pos hdE hM2
  have h_inv_lt : inv M_2 < inv M_1 := m110_inv_strict_anti hM1 hM12
  have h_div_lt : dE / M_2 < dE / M_1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left h_inv_lt hdE
  refine ⟨h_pos, h_div_lt, ?_⟩
  intro m v_0 M _
  rw [← mul_finSum m ((1 : F) / M) (fun v => if v_0 = v then dE else 0),
      finSum_ite_eq m v_0 (fun _ => dE)]
  rw [div_eq_mul_inv 1 M, one_mul, mul_comm (inv M) dE, ← div_eq_mul_inv]

/-! ### Section 110.8: Two-Tone Raman Ancilla-Activated Logical Gates & Rational Witness -/

/-- Effective two-tone stimulated Raman Rabi frequency `Omega_eff = (Omega_1 * Omega_2) / (2 * Delta)`. -/
def m110_ramanEffectiveRabi (Omega_1 Omega_2 Delta : F) : F :=
  (Omega_1 * Omega_2) / (2 * Delta)

/-- Exact adiabatic ancilla-elimination identity showing how eliminating a detuned plasmon/ancilla
    amplitude `a_e` at detuning `Delta ≠ 0` generates the bilinear logical Raman coupling
    `m110_ramanEffectiveRabi Omega_1 Omega_2 Delta * (c_0 * c_1)`. -/
theorem m110_raman_ancilla_elimination_identity
    {Delta : F} (hDelta : Delta ≠ 0) (Omega_1 Omega_2 c_0 c_1 a_e : F) :
    Delta * sq a_e - (Omega_1 * c_0 + Omega_2 * c_1) * a_e =
      Delta * sq (a_e - (Omega_1 * c_0 + Omega_2 * c_1) / (2 * Delta)) -
      (((sq (Omega_1 * c_0) + sq (Omega_2 * c_1)) / (4 * Delta)) +
        m110_ramanEffectiveRabi Omega_1 Omega_2 Delta * (c_0 * c_1)) := by
  have h22 : (2 : F) * 2 = 4 := m110_two_mul 2
  have h_neg :
      Delta * sq a_e - (Omega_1 * c_0 + Omega_2 * c_1) * a_e =
      m110_zetaModePotential Delta (-(Omega_1 * c_0 + Omega_2 * c_1)) 1 a_e := by
    unfold m110_zetaModePotential
    rw [mul_one, neg_mul, ← sub_eq_add_neg]
  have h_cs := m110_complete_square_zeta hDelta (-(Omega_1 * c_0 + Omega_2 * c_1)) 1 a_e
  unfold m110_zetaAdiabaticMin at h_cs
  have h_min_simp :
      -(-(Omega_1 * c_0 + Omega_2 * c_1) / (2 * Delta)) * 1 =
      (Omega_1 * c_0 + Omega_2 * c_1) / (2 * Delta) := by
    rw [mul_one, div_eq_mul_inv (-(Omega_1 * c_0 + Omega_2 * c_1)), neg_mul, neg_neg,
        ← div_eq_mul_inv]
  have h_sq1 : sq (1 : F) = 1 := mul_one 1
  rw [h_neg, h_cs, h_min_simp, m110_sq_neg, h_sq1, mul_one]
  have h_shift :
      sq (Omega_1 * c_0 + Omega_2 * c_1) / (4 * Delta) =
      ((sq (Omega_1 * c_0) + sq (Omega_2 * c_1)) / (4 * Delta)) +
      m110_ramanEffectiveRabi Omega_1 Omega_2 Delta * (c_0 * c_1) := by
    rw [m110_sq_add, m110_add_div]
    have h_cross :
        (2 * ((Omega_1 * c_0) * (Omega_2 * c_1))) / (4 * Delta) =
        m110_ramanEffectiveRabi Omega_1 Omega_2 Delta * (c_0 * c_1) := by
      unfold m110_ramanEffectiveRabi
      have h4D : 4 * Delta ≠ 0 := mul_ne_zero four_ne_zero hDelta
      have h2D : 2 * Delta ≠ 0 := mul_ne_zero two_ne_zero hDelta
      apply eq_of_mul_right_cancel h4D
      rw [div_mul_cancel _ h4D]
      have h4_eq : 4 * Delta = (2 * Delta) * 2 := by
        rw [mul_comm (2 * Delta) 2, ← mul_assoc 2 2 Delta, h22]
      calc 2 * ((Omega_1 * c_0) * (Omega_2 * c_1))
        _ = 2 * ((Omega_1 * Omega_2) * (c_0 * c_1)) := by
            rw [mul_mul_mul_comm Omega_1 c_0 Omega_2 c_1]
        _ = 2 * ((((Omega_1 * Omega_2) / (2 * Delta)) * (2 * Delta)) * (c_0 * c_1)) := by
            rw [div_mul_cancel _ h2D]
        _ = (((Omega_1 * Omega_2) / (2 * Delta)) * (c_0 * c_1)) * ((2 * Delta) * 2) := by
            rw [mul_assoc ((Omega_1 * Omega_2) / (2 * Delta)) (2 * Delta) (c_0 * c_1),
                mul_comm (2 * Delta) (c_0 * c_1),
                ← mul_assoc ((Omega_1 * Omega_2) / (2 * Delta)) (c_0 * c_1) (2 * Delta),
                mul_comm 2 _, mul_assoc]
        _ = (((Omega_1 * Omega_2) / (2 * Delta)) * (c_0 * c_1)) * (4 * Delta) := by
            rw [← h4_eq]
    rw [h_cross]
  rw [h_shift]

/-- **Theorem 110.11 (`invented_m110_raman_ancilla_activated_logical_gate_bypasses_static_barrier`)**:
    Driving a two-tone stimulated Raman process via a high-lying ancilla level at detuning `Delta > 0`
    activates a strictly positive logical Rabi coupling `Omega_eff = (Omega_1 * Omega_2) / (2 * Delta) > 0`
    during active two-tone illumination (`Omega_1 > 0`, `Omega_2 > 0`), while `Omega_eff` vanishes
    identically (`= 0`) whenever both pump tones are turned off (`Omega_1 = 0 ∧ Omega_2 = 0`), as well
    as whenever either individual pump tone is zero. -/
theorem invented_m110_raman_ancilla_activated_logical_gate_bypasses_static_barrier
    {Delta : F} (hDelta : (0 : F) < Delta) :
    (∀ {Omega_1 Omega_2 : F}, (0 : F) < Omega_1 → (0 : F) < Omega_2 →
      (0 : F) < m110_ramanEffectiveRabi Omega_1 Omega_2 Delta) ∧
    (∀ {Omega_1 Omega_2 : F}, (Omega_1 = 0 ∧ Omega_2 = 0) →
      m110_ramanEffectiveRabi Omega_1 Omega_2 Delta = 0) ∧
    (∀ Omega : F,
      m110_ramanEffectiveRabi 0 Omega Delta = 0 ∧
      m110_ramanEffectiveRabi Omega 0 Delta = 0) := by
  have h2Delta : (0 : F) < 2 * Delta := OrderedField.mul_pos two_pos hDelta
  refine ⟨?_, ?_, ?_⟩
  · intro Omega_1 Omega_2 h1 h2
    unfold m110_ramanEffectiveRabi
    exact div_pos (OrderedField.mul_pos h1 h2) h2Delta
  · intro Omega_1 Omega_2 h0
    unfold m110_ramanEffectiveRabi
    rw [h0.1, zero_mul, div_eq_mul_inv, zero_mul]
  · intro Omega
    unfold m110_ramanEffectiveRabi
    refine ⟨?_, ?_⟩
    · rw [zero_mul, div_eq_mul_inv, zero_mul]
    · rw [mul_zero, div_eq_mul_inv, zero_mul]

/-- Constructive rational constant `5` over `OrderedField F`. -/
def m110_five (F : Type u) [OrderedField F] : F := (4 : F) + 1

/-- Constructive rational constant `10` over `OrderedField F`. -/
def m110_ten (F : Type u) [OrderedField F] : F := (2 : F) * m110_five F

/-- Constructive rational constant `20` over `OrderedField F`. -/
def m110_twenty (F : Type u) [OrderedField F] : F := (4 : F) * m110_five F

/-- Constructive rational constant `100` over `OrderedField F`. -/
def m110_hundred (F : Type u) [OrderedField F] : F := m110_ten F * m110_ten F

/-- Constructive rational constant `101` over `OrderedField F`. -/
def m110_hundred_one (F : Type u) [OrderedField F] : F := (1 : F) + m110_hundred F

/-- Constructive rational constant `1600 = 4 * 20^2` over `OrderedField F`. -/
def m110_sixteen_hundred (F : Type u) [OrderedField F] : F := (4 : F) * sq (m110_twenty F)

/-- **Theorem 110.12 (`invented_m110_concrete_four_node_zero_pi_rational_witness`)**:
    Constructive rational design witness over any `OrderedField F` simultaneously verifying:
    1. Exact 4-node orthogonal normal-mode bijection and Parseval norm identity on
       `p_0 = (4, 2, 0, 2)` (`(Sigma, theta, varphi, zeta) = (4, 2, 2, 0)`),
    2. `C / C_J = 100` capacitance ratio yielding `101×` (`m110_hundred_one F`) heavy-`theta` vs.
       light-`varphi` mass anisotropy (`2 < (C + C_J) / C_J`),
    3. `5%` (`1 / 20`) inductor tolerance Schrieffer–Wolff second-order suppression
       `sq (1 / 20) / (4 * 1) = 1 / 1600` with strict positive renormalized inductance,
    4. Exact vanishing of capacitive and inductive `zeta` cross-terms at component symmetry. -/
theorem invented_m110_concrete_four_node_zero_pi_rational_witness :
    let p_0 : m110_NodeCoords F := ⟨4, 2, 0, 2⟩
    let C : F := m110_hundred F
    let C_J : F := 1
    let E_Lbar : F := 1
    let dE_L : F := (1 : F) / m110_twenty F
    (m110_toNormalModes p_0 = ⟨4, 2, 2, 0⟩ ∧
      m110_fromNormalModes (m110_toNormalModes p_0) = p_0) ∧
    (C / C_J = m110_hundred F ∧
      (C + C_J) / C_J = m110_hundred_one F ∧
      (2 : F) < (C + C_J) / C_J) ∧
    (sq dE_L / (4 * E_Lbar) = (1 : F) / m110_sixteen_hundred F ∧
      (0 : F) < m110_renormalizedInductance E_Lbar dE_L) ∧
    (∀ dp p : m110_NodeCoords F,
      m110_asymCapKinetic C C C_J dp = m110_symCapKinetic C C_J dp ∧
      m110_asymIndPotential E_Lbar E_Lbar p = m110_symIndPotential E_Lbar p) := by
  dsimp only
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h2_pos : (0 : F) < 2 := two_pos
  have h4_pos : (0 : F) < 4 := four_pos
  have h5_pos : (0 : F) < m110_five F := add_pos h4_pos h01
  have h10_pos : (0 : F) < m110_ten F := OrderedField.mul_pos h2_pos h5_pos
  have h20_pos : (0 : F) < m110_twenty F := OrderedField.mul_pos h4_pos h5_pos
  have h20_ne : m110_twenty F ≠ 0 := ne_of_gt h20_pos
  have h_sq20_ne : sq (m110_twenty F) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h20_ne)
  have h5_gt_1 : (1 : F) < m110_five F := by
    unfold m110_five
    have ha := OrderedField.add_lt_add_left h4_pos (1 : F)
    rw [add_zero, add_comm (1 : F) (4 : F)] at ha
    exact ha
  have h1_lt_2 : (1 : F) < 2 := by
    have ha := OrderedField.add_lt_add_left h01 (1 : F)
    rw [add_zero] at ha
    exact ha
  have h100_gt_1 : (1 : F) < m110_hundred F := by
    have h10_gt_2 : (2 : F) < m110_ten F := by
      unfold m110_ten
      have hm := mul_lt_mul_of_pos_left h5_gt_1 h2_pos
      rw [mul_one] at hm
      exact hm
    have h10_gt_1 : (1 : F) < m110_ten F := OrderedField.lt_trans h1_lt_2 h10_gt_2
    unfold m110_hundred
    have hm1 := mul_lt_mul_of_pos_right h10_gt_1 h10_pos
    rw [one_mul] at hm1
    exact OrderedField.lt_trans h10_gt_1 hm1
  have h_bij_p0 :
      m110_toNormalModes (⟨(4 : F), 2, 0, 2⟩ : m110_NodeCoords F) = ⟨4, 2, 2, 0⟩ ∧
      m110_fromNormalModes (m110_toNormalModes (⟨(4 : F), 2, 0, 2⟩ : m110_NodeCoords F)) =
        ⟨4, 2, 0, 2⟩ := by
    refine ⟨?_,
      (invented_m110_four_node_zero_pi_hadamard_normal_mode_orthogonal_bijection (F := F)).2.1 _⟩
    unfold m110_toNormalModes
    have h4m2 : (4 : F) - 2 = 2 := add_sub_cancel (2 : F) 2
    have h2m0 : (2 : F) - 0 = 2 := sub_zero (2 : F)
    have h0p2 : (0 : F) + 2 = 2 := zero_add (2 : F)
    have h4_eq_22 : (4 : F) = (2 : F) * 2 := (m110_two_mul (2 : F)).symm
    have h_S : (((4 : F) + 2) + ((0 : F) + 2)) / 2 = 4 := by
      rw [h0p2, add_assoc (4 : F) 2 2]
      have h44 : (4 : F) + ((2 : F) + 2) = (4 : F) * 2 := by
        show (4 : F) + 4 = 4 * 2
        rw [mul_comm (4 : F) 2, m110_two_mul (4 : F)]
      rw [h44, mul_div_cancel_right (4 : F) two_ne_zero]
    have h_T : (((4 : F) - 2) + ((2 : F) - 0)) / 2 = 2 := by
      rw [h4m2, h2m0, ← m110_two_mul (2 : F), mul_div_cancel_right (2 : F) two_ne_zero]
    have h_P : (((4 : F) + 2) - ((0 : F) + 2)) / 2 = 2 := by
      rw [h0p2, add_sub_cancel (4 : F) 2, h4_eq_22, mul_div_cancel_right (2 : F) two_ne_zero]
    have h_Z : (((4 : F) - 2) - ((2 : F) - 0)) / 2 = 0 := by
      rw [h4m2, h2m0, sub_self, div_eq_mul_inv, zero_mul]
    rw [h_S, h_T, h_P, h_Z]
  have h_mass :
      m110_hundred F / (1 : F) = m110_hundred F ∧
      (m110_hundred F + 1) / (1 : F) = m110_hundred_one F ∧
      (2 : F) < (m110_hundred F + 1) / (1 : F) := by
    have h_aniso :=
      invented_m110_heavy_theta_vs_light_varphi_anisotropic_mass_ratio_hierarchy h01 h100_gt_1
    have h_div1 : ∀ x : F, x / (1 : F) = x := by
      intro x
      have h1_ne : (1 : F) ≠ 0 := ne_of_gt h01
      calc x / (1 : F)
        _ = (x * 1) / (1 : F) := by rw [mul_one]
        _ = x := mul_div_cancel_right x h1_ne
    refine ⟨h_div1 (m110_hundred F), ?_, h_aniso.2.2⟩
    rw [h_aniso.2.1, h_div1 (m110_hundred F)]
    rfl
  have h_sw :
      sq ((1 : F) / m110_twenty F) / (4 * (1 : F)) = (1 : F) / m110_sixteen_hundred F ∧
      (0 : F) < m110_renormalizedInductance (1 : F) ((1 : F) / m110_twenty F) := by
    have h_frac :
        sq ((1 : F) / m110_twenty F) / (4 * (1 : F)) = (1 : F) / m110_sixteen_hundred F := by
      rw [mul_one (4 : F), m110_sq_div (1 : F) h20_ne]
      have hsq1 : sq (1 : F) = 1 := mul_one (1 : F)
      rw [hsq1, m110_div_div_eq_div_mul (1 : F) h_sq20_ne four_ne_zero,
          mul_comm (sq (m110_twenty F)) (4 : F)]
      rfl
    have h_sw_main :=
      (invented_m110_schrieffer_wolff_second_order_suppression_of_linear_disorder
        h01 ((1 : F) / m110_twenty F) (1 : F)).2.2.2
    have h_d_pos : (0 : F) < (1 : F) / m110_twenty F := div_pos h01 h20_pos
    have h_low : -(2 * (1 : F)) < (1 : F) / m110_twenty F := by
      have h_2pos : (0 : F) < 2 * (1 : F) := OrderedField.mul_pos h2_pos h01
      have h_neg2 : -(2 * (1 : F)) < 0 := by
        have ha := OrderedField.add_lt_add_left h_2pos (-(2 * (1 : F)))
        rw [add_zero, neg_add_cancel] at ha
        exact ha
      exact OrderedField.lt_trans h_neg2 h_d_pos
    have h_up : (1 : F) / m110_twenty F < 2 * (1 : F) := by
      have h20_gt_4 : (4 : F) < m110_twenty F := by
        unfold m110_twenty
        have hm := mul_lt_mul_of_pos_left h5_gt_1 h4_pos
        rw [mul_one] at hm
        exact hm
      have h2_lt_4 : (2 : F) < 4 := by
        have ha := OrderedField.add_lt_add_left h2_pos (2 : F)
        rw [add_zero] at ha
        exact ha
      have h1_lt_20 : (1 : F) < m110_twenty F :=
        OrderedField.lt_trans (OrderedField.lt_trans h1_lt_2 h2_lt_4) h20_gt_4
      have h_lt_1 : (1 : F) / m110_twenty F < 1 := by
        have hm := mul_lt_mul_of_pos_right h1_lt_20 (inv_pos h20_pos)
        rw [one_mul, mul_inv_cancel h20_ne] at hm
        rw [div_eq_mul_inv, one_mul]
        exact hm
      have h1_lt_21 : (1 : F) < 2 * (1 : F) := by
        rw [mul_one]
        exact h1_lt_2
      exact OrderedField.lt_trans h_lt_1 h1_lt_21
    exact ⟨h_frac, h_sw_main ⟨h_low, h_up⟩⟩
  refine ⟨h_bij_p0, h_mass, h_sw, ?_⟩
  intro dp p
  refine ⟨?_, ?_⟩
  · unfold m110_asymCapKinetic m110_symCapKinetic
    rw [← mul_add (m110_hundred F / 2)]
  · unfold m110_asymIndPotential m110_symIndPotential
    rw [← mul_add ((1 : F) / 2)]

end ZeroPiFourNodeGraphNormalModeAndDualExponentialProtectionModule
