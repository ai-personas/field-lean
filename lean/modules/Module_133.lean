/-! ## Module 133: Universal Dissipative-Continuum Bound States (`BIC`), Ohmic Zeno Inverse-Dissipation Resurrection, Quasi-BIC Fano-EIT `δ⁻²` Divergence, & Causal Negative-Group-Delay (`τ_g < 0`) Pulse-Peak Time-Advance -/

section DissipativeContinuumZenoBicFanoCausalTimeAdvanceModule

variable {F : Type u} [OrderedField F]

/-! ### Section 133.1: Constructive Algebraic Field, Inequality, & Two-Mode Lagrange Identities -/

/-- Doubling identity `(2 : F) * x = x + x` over `OrderedField F`. -/
private theorem m133_two_mul (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

/-- Four-term difference rearrangement `(a - b) - (c - d) = (a - c) - (b - d)`. -/
private theorem m133_sub_sub_sub_comm (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d) := by
  rw [sub_eq_add_neg (a - b) (c - d), neg_sub,
      sub_eq_add_neg a b, sub_eq_add_neg d c, add_comm d (-c),
      add_add_add_comm, ← sub_eq_add_neg a c,
      add_comm (-b) d, ← sub_eq_add_neg d b, ← neg_sub b d, ← sub_eq_add_neg]

/-- Right-addition strict monotonicity `a < b → a + c < b + c`. -/
private theorem m133_add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

/-- Simultaneous strict addition monotonicity `a < b → c < d → a + c < b + d`. -/
private theorem m133_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  OrderedField.lt_trans (m133_add_lt_add_right hab c) (OrderedField.add_lt_add_left hcd b)

/-- Equivalence `(0 : F) < b - a ↔ a < b` over `OrderedField F`. -/
private theorem m133_sub_pos_iff_lt {a b : F} : (0 : F) < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left h a
    rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 : (-a) + a < (-a) + b := OrderedField.add_lt_add_left h (-a)
    rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
    exact h1

/-- Difference-of-squares factorization `a^2 - b^2 = (a - b) * (a + b)` over `OrderedField F`. -/
private theorem m133_sq_sub_sq (a b : F) : sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  rw [mul_add, sub_mul, sub_mul, mul_comm b a]
  rw [sub_eq_add_neg (a * a) (a * b), sub_eq_add_neg (a * b) (b * b),
      add_assoc (a * a) (-(a * b)) (a * b + -(b * b)),
      ← add_assoc (-(a * b)) (a * b) (-(b * b)),
      neg_add_cancel, zero_add, ← sub_eq_add_neg]

/-- Product monotonicity for strictly positive operands:
    `0 < a → a < b → 0 < c → c < d → a * c < b * d`. -/
theorem m133_mul_lt_mul_of_pos {a b c d : F}
    (ha : (0 : F) < a) (hab : a < b) (hc : (0 : F) < c) (hcd : c < d) :
    a * c < b * d := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have h1 : (0 : F) < (b - a) * c :=
    OrderedField.mul_pos (m133_sub_pos_iff_lt.mpr hab) hc
  rw [sub_mul] at h1
  have h_ac_bc : a * c < b * c := m133_sub_pos_iff_lt.mp h1
  have h2 : (0 : F) < b * (d - c) :=
    OrderedField.mul_pos hb (m133_sub_pos_iff_lt.mpr hcd)
  rw [mul_sub] at h2
  have h_bc_bd : b * c < b * d := m133_sub_pos_iff_lt.mp h2
  exact OrderedField.lt_trans h_ac_bc h_bc_bd

/-- Reciprocal strict order reversal for positive denominators:
    `0 < d1 → d1 < d2 → 0 < num → num / d2 < num / d1`. -/
private theorem m133_div_lt_div_of_pos_denom {num d1 d2 : F}
    (hd1 : (0 : F) < d1) (h12 : d1 < d2) (hnum : (0 : F) < num) :
    num / d2 < num / d1 := by
  have hd2 : (0 : F) < d2 := OrderedField.lt_trans hd1 h12
  have hd1_ne : d1 ≠ 0 := ne_of_gt hd1
  have hd2_ne : d2 ≠ 0 := ne_of_gt hd2
  apply m133_sub_pos_iff_lt.mp
  have h_diff : num / d1 - num / d2 = (num * (d2 - d1)) / (d1 * d2) := by
    have hd12_ne : d1 * d2 ≠ 0 := mul_ne_zero hd1_ne hd2_ne
    apply eq_of_mul_right_cancel hd12_ne
    rw [div_mul_cancel _ hd12_ne, sub_mul]
    have t1 : (num / d1) * (d1 * d2) = num * d2 := by
      rw [← mul_assoc, div_mul_cancel _ hd1_ne]
    have t2 : (num / d2) * (d1 * d2) = num * d1 := by
      rw [mul_comm d1 d2, ← mul_assoc, div_mul_cancel _ hd2_ne]
    rw [t1, t2, ← mul_sub]
  rw [h_diff]
  exact div_pos (OrderedField.mul_pos hnum (m133_sub_pos_iff_lt.mpr h12))
                (OrderedField.mul_pos hd1 hd2)

/-- **Weighted Two-Branch Lagrange Orthogonal Decomposition Identity**:
    For arbitrary weights `w1, w2 : F` and branch states `x1, x2 : F`,
    `(w1 + w2) * (w1 * x1^2 + w2 * x2^2) = (w1 * w2) * (x1 + x2)^2 + (w1 * x1 - w2 * x2)^2`. -/
theorem m133_weighted_lagrange_two_branch_identity (w1 w2 x1 x2 : F) :
    (w1 + w2) * (w1 * sq x1 + w2 * sq x2) =
      (w1 * w2) * sq (x1 + x2) + sq (w1 * x1 - w2 * x2) := by
  unfold sq
  have hw21 : w2 * (w1 * (x1 * x1)) = w1 * (w2 * (x1 * x1)) := by
    rw [← mul_assoc w2 w1, mul_comm w2 w1, mul_assoc w1 w2]
  have lhs_exp :
      (w1 + w2) * (w1 * (x1 * x1) + w2 * (x2 * x2)) =
        (w1 * (w1 * (x1 * x1)) + w2 * (w2 * (x2 * x2))) +
        (w1 * (w2 * (x1 * x1)) + w1 * (w2 * (x2 * x2))) := by
    rw [add_mul, mul_add, mul_add, hw21]
    -- `(w1*(w1*x1^2) + w1*(w2*x2^2)) + (w1*(w2*x1^2) + w2*(w2*x2^2))`
    rw [add_comm (w1 * (w2 * (x1 * x1))) (w2 * (w2 * (x2 * x2))),
        add_add_add_comm,
        add_comm (w1 * (w2 * (x2 * x2))) (w1 * (w2 * (x1 * x1)))]
  have sq_sum :
      (w1 * w2) * ((x1 + x2) * (x1 + x2)) =
        (w1 * (w2 * (x1 * x1)) + w1 * (w2 * (x2 * x2))) +
        ((w1 * w2) * (x1 * x2) + (w1 * w2) * (x2 * x1)) := by
    rw [mul_add (x1 + x2) x1 x2, add_mul x1 x2 x1, add_mul x1 x2 x2,
        mul_add (w1 * w2), mul_add (w1 * w2), mul_add (w1 * w2),
        mul_assoc w1 w2 (x1 * x1), mul_assoc w1 w2 (x2 * x2),
        add_comm ((w1 * w2) * (x1 * x2)) (w1 * (w2 * (x2 * x2))),
        add_add_add_comm,
        add_comm ((w1 * w2) * (x2 * x1)) ((w1 * w2) * (x1 * x2))]
  have sq_diff :
      (w1 * x1 - w2 * x2) * (w1 * x1 - w2 * x2) =
        (w1 * (w1 * (x1 * x1)) + w2 * (w2 * (x2 * x2))) -
        ((w1 * w2) * (x1 * x2) + (w1 * w2) * (x2 * x1)) := by
    rw [mul_sub (w1 * x1 - w2 * x2), sub_mul, sub_mul]
    have t11 : (w1 * x1) * (w1 * x1) = w1 * (w1 * (x1 * x1)) := by
      rw [mul_mul_mul_comm, mul_assoc]
    have t22 : (w2 * x2) * (w2 * x2) = w2 * (w2 * (x2 * x2)) := by
      rw [mul_mul_mul_comm, mul_assoc]
    have t12 : (w1 * x1) * (w2 * x2) = (w1 * w2) * (x1 * x2) :=
      mul_mul_mul_comm w1 x1 w2 x2
    have t21 : (w2 * x2) * (w1 * x1) = (w1 * w2) * (x2 * x1) := by
      rw [mul_mul_mul_comm w2 x2 w1 x1, mul_comm w2 w1]
    rw [t11, t22, t12, t21]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
        add_comm (-((w1 * w2) * (x1 * x2))) (w2 * (w2 * (x2 * x2))),
        add_add_add_comm,
        add_comm (-((w1 * w2) * (x2 * x1))) (-((w1 * w2) * (x1 * x2))),
        ← neg_add, ← sub_eq_add_neg]
  rw [lhs_exp, sq_sum, sq_diff]
  let A := w1 * (w2 * (x1 * x1)) + w1 * (w2 * (x2 * x2))
  let B := (w1 * w2) * (x1 * x2) + (w1 * w2) * (x2 * x1)
  let C := w1 * (w1 * (x1 * x1)) + w2 * (w2 * (x2 * x2))
  show C + A = (A + B) + (C - B)
  calc C + A
    _ = A + C := add_comm C A
    _ = A + ((C - B) + B) := by rw [sub_add_cancel C B]
    _ = (A + B) + (C - B) := by
        rw [add_comm (C - B) B, ← add_assoc A B (C - B)]

/-! ### Section 133.2: Pillar I — Single-Resonator Decay No-Go vs. Friedrich–Wintgen BIC & Nonlinear Load-Cloaked Immortal Energy Trapping -/

/-- Stored electromagnetic energy of a single passive `LC` branch `(L, C)`:
    `E_LC(q, i) = (L * i^2) / 2 + q^2 / (2 * C)`. -/
def m133_branchEnergy (L C q i : F) : F :=
  (L * sq i) / 2 + sq q / (2 * C)

/-- Total stored electromagnetic energy of a 2-branch `LC` network `(L1, C1)` and `(L2, C2)`. -/
def m133_twoBranchTotalEnergy (L1 C1 L2 C2 q1 i1 q2 i2 : F) : F :=
  m133_branchEnergy L1 C1 q1 i1 + m133_branchEnergy L2 C2 q2 i2

/-- Radiative / dissipative **Bright-Mode Energy** coupled to the shared port sum variables
    `(q1 + q2, i1 + i2)`:
    `E_bright = (L1 * L2 * (i1 + i2)^2) / (2 * (L1 + L2)) + (q1 + q2)^2 / (2 * (C1 + C2))`. -/
def m133_brightModeEnergy (L1 C1 L2 C2 q1 i1 q2 i2 : F) : F :=
  ((L1 * L2) * sq (i1 + i2)) / (2 * (L1 + L2)) + sq (q1 + q2) / (2 * (C1 + C2))

/-- Radiationless **Friedrich–Wintgen Bound-State-in-the-Continuum (`BIC`) Energy** stored in the
    flux-weighted antisymmetric cohomology coordinates `(L1 q1 - L2 q2, L1 i1 - L2 i2)`:
    `E_BIC = (L1 i1 - L2 i2)^2 / (2 * (L1 + L2)) + (L1 q1 - L2 q2)^2 / (2 * L1 * C1 * (L1 + L2))`. -/
def m133_bicModeEnergy (L1 C1 L2 q1 i1 q2 i2 : F) : F :=
  sq (L1 * i1 - L2 * i2) / (2 * (L1 + L2)) +
    sq (L1 * q1 - L2 * q2) / (2 * (L1 * C1) * (L1 + L2))

/-- **Theorem 133.1 (`invented_m133_single_resonator_open_port_mandatory_dissipation_nogo`)**:
    **Single-Resonator Open-Port Mandatory Dissipation No-Go Theorem**:
    For any single passive `LC` resonator (`L > 0, C > 0`) terminated directly across an open
    resistive port `R_c > 0`, every implicit-midpoint discrete-gradient step (`dt > 0`) forces
    `E_1 - E_0 = -dt * R_c * i_mid^2 ≤ 0`, and strictly `E_1 < E_0` whenever current flows
    (`i_mid ≠ 0`). -/
theorem invented_m133_single_resonator_open_port_mandatory_dissipation_nogo
    {L C R_c dt q0 q1 i0 i1 : F}
    (hC : (0 : F) < C) (hRc : (0 : F) < R_c) (hdt : (0 : F) < dt)
    (hq_step : q1 - q0 = dt * ((i1 + i0) / 2))
    (hi_step : L * (i1 - i0) + dt * (((q1 + q0) / 2) / C) = -(dt * (R_c * ((i1 + i0) / 2)))) :
    m133_branchEnergy L C q1 i1 - m133_branchEnergy L C q0 i0 =
      -(dt * (R_c * sq ((i1 + i0) / 2))) ∧
    (((i1 + i0) / 2 ≠ 0) → m133_branchEnergy L C q1 i1 < m133_branchEnergy L C q0 i0) := by
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have h2C_ne : (2 : F) * C ≠ 0 := mul_ne_zero two_ne_zero hC_ne
  unfold m133_branchEnergy
  have hL_diff :
      (L * sq i1) / 2 - (L * sq i0) / 2 = (L * (i1 - i0)) * ((i1 + i0) / 2) :=
    midpoint_quadratic_diff L i1 i0
  have hC_diff :
      sq q1 / (2 * C) - sq q0 / (2 * C) = (((q1 + q0) / 2) / C) * (q1 - q0) := by
    apply eq_of_mul_right_cancel h2C_ne
    rw [sub_mul, div_mul_cancel _ h2C_ne, div_mul_cancel _ h2C_ne]
    have m1 := midpoint_quadratic_diff (1 : F) q1 q0
    rw [one_mul, one_mul, one_mul] at m1
    have m2 : sq q1 - sq q0 = (q1 - q0) * ((q1 + q0) / 2) * 2 := by
      calc sq q1 - sq q0
        _ = (sq q1 / 2 - sq q0 / 2) * 2 := by
            rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
        _ = (q1 - q0) * ((q1 + q0) / 2) * 2 := by rw [m1]
    rw [m2]
    calc (q1 - q0) * ((q1 + q0) / 2) * 2
      _ = (((q1 + q0) / 2) / C * C) * (q1 - q0) * 2 := by
          rw [div_mul_cancel _ hC_ne, mul_comm (q1 - q0) ((q1 + q0) / 2)]
      _ = (((q1 + q0) / 2) / C) * (q1 - q0) * (2 * C) := by
          rw [mul_assoc (((q1 + q0) / 2) / C) C (q1 - q0),
              mul_comm C (q1 - q0),
              ← mul_assoc (((q1 + q0) / 2) / C) (q1 - q0) C,
              mul_assoc _ C 2, mul_comm C 2]
  have h_bal :
      ((L * sq i1) / 2 + sq q1 / (2 * C)) - ((L * sq i0) / 2 + sq q0 / (2 * C)) =
        -(dt * (R_c * sq ((i1 + i0) / 2))) := by
    rw [← sub_add_sub_comm, hL_diff, hC_diff, hq_step]
    have hc_re : (((q1 + q0) / 2) / C) * (dt * ((i1 + i0) / 2)) =
        (dt * (((q1 + q0) / 2) / C)) * ((i1 + i0) / 2) := by
      rw [← mul_assoc, mul_comm (((q1 + q0) / 2) / C) dt]
    rw [hc_re, ← add_mul, hi_step, neg_mul]
    unfold sq
    rw [mul_assoc dt (R_c * ((i1 + i0) / 2)) ((i1 + i0) / 2),
        mul_assoc R_c ((i1 + i0) / 2) ((i1 + i0) / 2)]
  refine ⟨h_bal, ?_⟩
  intro hi_ne
  apply m133_sub_pos_iff_lt.mp
  have h_flip :
      ((L * sq i0) / 2 + sq q0 / (2 * C)) - ((L * sq i1) / 2 + sq q1 / (2 * C)) =
        dt * (R_c * sq ((i1 + i0) / 2)) := by
    rw [← neg_sub ((L * sq i1) / 2 + sq q1 / (2 * C)), h_bal, neg_neg]
  rw [h_flip]
  exact OrderedField.mul_pos hdt (OrderedField.mul_pos hRc (sq_pos_of_ne_zero hi_ne))

/-- **Theorem 133.2 (`invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition`)**:
    **Exact Pythagorean Bright / BIC Orthogonal Energy Splitting Theorem**:
    For ANY two asymmetric passive `LC` branches `(L1, C1)` and `(L2, C2)` (`L1, C1, L2, C2 > 0`)
    satisfying the **Friedrich–Wintgen Resonance Coalescence Law** `L1 * C1 = L2 * C2`, total
    electromagnetic energy decomposes identically into non-negative Bright and BIC mode energies:
    `E_tot(q1, i1, q2, i2) = E_bright(q1, i1, q2, i2) + E_BIC(q1, i1, q2, i2)`. -/
theorem invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition
    {L1 C1 L2 C2 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2) (q1 i1 q2 i2 : F) :
    m133_twoBranchTotalEnergy L1 C1 L2 C2 q1 i1 q2 i2 =
      m133_brightModeEnergy L1 C1 L2 C2 q1 i1 q2 i2 +
      m133_bicModeEnergy L1 C1 L2 q1 i1 q2 i2 := by
  have hL1_ne : L1 ≠ 0 := ne_of_gt hL1
  have hC1_ne : C1 ≠ 0 := ne_of_gt hC1
  have hL2_ne : L2 ≠ 0 := ne_of_gt hL2
  have hC2_ne : C2 ≠ 0 := ne_of_gt hC2
  have hL12_ne : L1 + L2 ≠ 0 := ne_of_gt (add_pos hL1 hL2)
  have hC12_ne : C1 + C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h2L12_ne : (2 : F) * (L1 + L2) ≠ 0 := mul_ne_zero two_ne_zero hL12_ne
  unfold m133_twoBranchTotalEnergy m133_branchEnergy m133_brightModeEnergy m133_bicModeEnergy
  have h_mag :
      (L1 * sq i1) / 2 + (L2 * sq i2) / 2 =
        ((L1 * L2) * sq (i1 + i2)) / (2 * (L1 + L2)) +
        sq (L1 * i1 - L2 * i2) / (2 * (L1 + L2)) := by
    apply eq_of_mul_right_cancel h2L12_ne
    rw [add_mul ((L1 * sq i1) / 2) ((L2 * sq i2) / 2),
        add_mul (((L1 * L2) * sq (i1 + i2)) / (2 * (L1 + L2)))
                (sq (L1 * i1 - L2 * i2) / (2 * (L1 + L2))),
        div_mul_cancel _ h2L12_ne, div_mul_cancel _ h2L12_ne]
    have t1 : ((L1 * sq i1) / 2) * (2 * (L1 + L2)) = (L1 * sq i1) * (L1 + L2) := by
      rw [← mul_assoc, div_mul_cancel _ two_ne_zero]
    have t2 : ((L2 * sq i2) / 2) * (2 * (L1 + L2)) = (L2 * sq i2) * (L1 + L2) := by
      rw [← mul_assoc, div_mul_cancel _ two_ne_zero]
    rw [t1, t2, ← add_mul, mul_comm _ (L1 + L2)]
    exact m133_weighted_lagrange_two_branch_identity L1 L2 i1 i2
  have h_cap :
      sq q1 / (2 * C1) + sq q2 / (2 * C2) =
        sq (q1 + q2) / (2 * (C1 + C2)) +
        sq (L1 * q1 - L2 * q2) / (2 * (L1 * C1) * (L1 + L2)) := by
    have h2C1_ne : (2 : F) * C1 ≠ 0 := mul_ne_zero two_ne_zero hC1_ne
    have h2C2_ne : (2 : F) * C2 ≠ 0 := mul_ne_zero two_ne_zero hC2_ne
    have h2C12_ne : (2 : F) * (C1 + C2) ≠ 0 := mul_ne_zero two_ne_zero hC12_ne
    have h2LC12_ne : (2 : F) * (L1 * C1) * (L1 + L2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hL1_ne hC1_ne)) hL12_ne
    have h_CL : (C1 + C2) * L2 = (L1 + L2) * C1 := by
      rw [add_mul, add_mul, mul_comm C2 L2, ← h_res, mul_comm C1 L2, add_comm (L2 * C1) (L1 * C1)]
    have hD_ne : ((2 : F) * (C1 + C2)) * (C1 * C2) ≠ 0 :=
      mul_ne_zero h2C12_ne (mul_ne_zero hC1_ne hC2_ne)
    apply eq_of_mul_right_cancel hD_ne
    have lhs1 :
        (sq q1 / (2 * C1)) * (((2 : F) * (C1 + C2)) * (C1 * C2)) =
          (C1 + C2) * (C2 * sq q1) := by
      have h_perm : ((2 : F) * (C1 + C2)) * (C1 * C2) = (2 * C1) * ((C1 + C2) * C2) := by
        rw [mul_assoc (2 : F) (C1 + C2) (C1 * C2),
            ← mul_assoc (C1 + C2) C1 C2,
            mul_comm (C1 + C2) C1, mul_assoc C1 (C1 + C2) C2,
            ← mul_assoc (2 : F) C1 ((C1 + C2) * C2)]
      rw [h_perm, ← mul_assoc, div_mul_cancel _ h2C1_ne,
          mul_comm (sq q1) ((C1 + C2) * C2), mul_assoc (C1 + C2) C2 (sq q1)]
    have lhs2 :
        (sq q2 / (2 * C2)) * (((2 : F) * (C1 + C2)) * (C1 * C2)) =
          (C1 + C2) * (C1 * sq q2) := by
      have h_perm : ((2 : F) * (C1 + C2)) * (C1 * C2) = (2 * C2) * ((C1 + C2) * C1) := by
        rw [mul_assoc (2 : F) (C1 + C2) (C1 * C2),
            mul_comm C1 C2, ← mul_assoc (C1 + C2) C2 C1,
            mul_comm (C1 + C2) C2, mul_assoc C2 (C1 + C2) C1,
            ← mul_assoc (2 : F) C2 ((C1 + C2) * C1)]
      rw [h_perm, ← mul_assoc, div_mul_cancel _ h2C2_ne,
          mul_comm (sq q2) ((C1 + C2) * C1), mul_assoc (C1 + C2) C1 (sq q2)]
    have rhs1 :
        (sq (q1 + q2) / (2 * (C1 + C2))) * (((2 : F) * (C1 + C2)) * (C1 * C2)) =
          (C1 * C2) * sq (q1 + q2) := by
      rw [← mul_assoc, div_mul_cancel _ h2C12_ne, mul_comm]
    have rhs2 :
        (sq (L1 * q1 - L2 * q2) / (2 * (L1 * C1) * (L1 + L2))) *
          (((2 : F) * (C1 + C2)) * (C1 * C2)) =
          sq (C2 * q1 - C1 * q2) := by
      have h_scale : L2 * (C2 * q1 - C1 * q2) = C1 * (L1 * q1 - L2 * q2) := by
        rw [mul_sub, mul_sub, ← mul_assoc L2 C2 q1, ← h_res,
            mul_comm L1 C1, mul_assoc C1 L1 q1,
            ← mul_assoc L2 C1 q2, mul_comm L2 C1, mul_assoc C1 L2 q2]
      have h_sq_scale :
          sq L2 * sq (C2 * q1 - C1 * q2) = sq C1 * sq (L1 * q1 - L2 * q2) := by
        unfold sq
        calc (L2 * L2) * ((C2 * q1 - C1 * q2) * (C2 * q1 - C1 * q2))
          _ = (L2 * (C2 * q1 - C1 * q2)) * (L2 * (C2 * q1 - C1 * q2)) :=
              mul_mul_mul_comm L2 L2 _ _
          _ = (C1 * (L1 * q1 - L2 * q2)) * (C1 * (L1 * q1 - L2 * q2)) := by rw [h_scale]
          _ = (C1 * C1) * ((L1 * q1 - L2 * q2) * (L1 * q1 - L2 * q2)) :=
              mul_mul_mul_comm C1 _ C1 _
      have h_denom_match :
          (((2 : F) * (C1 + C2)) * (C1 * C2)) * sq L2 =
            (2 * (L1 * C1) * (L1 + L2)) * sq C1 := by
        unfold sq
        have h_c2l2 : (C1 * C2) * (L2 * L2) = (C1 * (L1 * C1)) * L2 := by
          rw [mul_assoc C1 C2 (L2 * L2), ← mul_assoc C2 L2 L2, mul_comm C2 L2,
              ← h_res, mul_assoc C1 (L1 * C1) L2]
        calc (((2 : F) * (C1 + C2)) * (C1 * C2)) * (L2 * L2)
          _ = ((2 : F) * (C1 + C2)) * ((C1 * C2) * (L2 * L2)) := mul_assoc _ _ _
          _ = ((2 : F) * (C1 + C2)) * ((C1 * (L1 * C1)) * L2) := by rw [h_c2l2]
          _ = (2 : F) * (((C1 + C2) * L2) * (C1 * (L1 * C1))) := by
              rw [mul_assoc (2 : F) (C1 + C2),
                  mul_comm (C1 * (L1 * C1)) L2, ← mul_assoc (C1 + C2) L2 (C1 * (L1 * C1))]
          _ = (2 : F) * (((L1 + L2) * C1) * (C1 * (L1 * C1))) := by rw [h_CL]
          _ = (2 * (L1 * C1) * (L1 + L2)) * (C1 * C1) := by
              rw [mul_comm C1 (L1 * C1), ← mul_assoc ((L1 + L2) * C1) (L1 * C1) C1,
                  mul_assoc (L1 + L2) C1 (L1 * C1), mul_comm C1 (L1 * C1),
                  ← mul_assoc (L1 + L2) (L1 * C1) C1, mul_comm (L1 + L2) (L1 * C1),
                  mul_assoc ((L1 * C1) * (L1 + L2)) C1 C1,
                  ← mul_assoc (2 : F) ((L1 * C1) * (L1 + L2)) (C1 * C1),
                  ← mul_assoc (2 : F) (L1 * C1) (L1 + L2)]
      have hsqL2_ne : sq L2 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hL2_ne)
      apply eq_of_mul_right_cancel hsqL2_ne
      rw [mul_assoc, h_denom_match, ← mul_assoc, div_mul_cancel _ h2LC12_ne,
          mul_comm (sq (L1 * q1 - L2 * q2)) (sq C1), ← h_sq_scale, mul_comm]
    rw [add_mul (sq q1 / (2 * C1)) (sq q2 / (2 * C2)),
        add_mul (sq (q1 + q2) / (2 * (C1 + C2)))
                (sq (L1 * q1 - L2 * q2) / (2 * (L1 * C1) * (L1 + L2))),
        lhs1, lhs2, rhs1, rhs2, ← mul_add (C1 + C2)]
    have h_direct := m133_weighted_lagrange_two_branch_identity C2 C1 q1 q2
    rw [add_comm C2 C1, mul_comm C2 C1] at h_direct
    exact h_direct
  rw [add_add_add_comm ((L1 * sq i1) / 2) (sq q1 / (2 * C1)) ((L2 * sq i2) / 2) (sq q2 / (2 * C2)),
      h_mag, h_cap, add_add_add_comm]

/-- **Theorem 133.3 (`invented_m133_antisymmetric_bic_subspace_zero_port_current_and_voltage`)**:
    On the antisymmetric Friedrich–Wintgen BIC manifold (`q1 + q2 = 0` and `i1 + i2 = 0`),
    shared port current `i1 + i2`, Ohmic port voltage `R_c * (i1 + i2)`, and bright-mode energy
    `E_bright` all vanish identically (`= 0`), so `100%` of circuit energy resides in `E_BIC`! -/
theorem invented_m133_antisymmetric_bic_subspace_zero_port_current_and_voltage
    {L1 C1 L2 C2 R_c q1 i1 q2 i2 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2) (hq_anti : q1 + q2 = 0) (hi_anti : i1 + i2 = 0) :
    R_c * (i1 + i2) = 0 ∧
    m133_brightModeEnergy L1 C1 L2 C2 q1 i1 q2 i2 = 0 ∧
    m133_twoBranchTotalEnergy L1 C1 L2 C2 q1 i1 q2 i2 =
      m133_bicModeEnergy L1 C1 L2 q1 i1 q2 i2 := by
  have hv0 : R_c * (i1 + i2) = 0 := by rw [hi_anti, mul_zero]
  have hbr0 : m133_brightModeEnergy L1 C1 L2 C2 q1 i1 q2 i2 = 0 := by
    unfold m133_brightModeEnergy sq
    rw [hi_anti, hq_anti, mul_zero, mul_zero, div_eq_mul_inv 0, zero_mul,
        div_eq_mul_inv 0, zero_mul, add_zero]
  have h_split :=
    invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition
      hL1 hC1 hL2 hC2 h_res q1 i1 q2 i2
  rw [hbr0, zero_add] at h_split
  exact ⟨hv0, hbr0, h_split⟩

/-- **Theorem 133.4 (`invented_m133_asymmetric_bic_capacitor_voltage_magnification_law`)**:
    On the BIC manifold (`q2 = -q1`) of an asymmetric resonator pair (`L1 * C1 = L2 * C2`),
    the branch capacitor voltages `v_C1 = q1 / C1` and `v_C2 = q2 / C2` oscillate strictly
    out-of-phase with exact impedance-asymmetry magnification `L2 * v_C1 + L1 * v_C2 = 0`
    (`v_C1 = -(L1 / L2) * v_C2`). -/
theorem invented_m133_asymmetric_bic_capacitor_voltage_magnification_law
    {L1 C1 L2 C2 q1 q2 : F}
    (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2) (hq_bic : q2 = -q1) :
    L2 * (q1 / C1) + L1 * (q2 / C2) = 0 ∧
    q1 / C1 = -((L1 / L2) * (q2 / C2)) := by
  have hC1_ne : C1 ≠ 0 := ne_of_gt hC1
  have hL2_ne : L2 ≠ 0 := ne_of_gt hL2
  have hC2_ne : C2 ≠ 0 := ne_of_gt hC2
  have hC12_ne : C1 * C2 ≠ 0 := mul_ne_zero hC1_ne hC2_ne
  have h_sum : L2 * (q1 / C1) + L1 * (q2 / C2) = 0 := by
    apply eq_of_mul_right_cancel hC12_ne
    rw [zero_mul, add_mul]
    have t1 : (L2 * (q1 / C1)) * (C1 * C2) = (L2 * C2) * q1 := by
      rw [mul_assoc L2 (q1 / C1) (C1 * C2), ← mul_assoc (q1 / C1) C1 C2,
          div_mul_cancel _ hC1_ne, mul_comm q1 C2, ← mul_assoc L2 C2 q1]
    have t2 : (L1 * (q2 / C2)) * (C1 * C2) = -((L1 * C1) * q1) := by
      rw [mul_comm C1 C2, mul_assoc L1 (q2 / C2) (C2 * C1), ← mul_assoc (q2 / C2) C2 C1,
          div_mul_cancel _ hC2_ne, hq_bic, neg_mul, mul_neg,
          mul_comm q1 C1, ← mul_assoc L1 C1 q1]
    rw [t1, t2, ← h_res, add_neg_cancel]
  have h_rat : q1 / C1 = -((L1 / L2) * (q2 / C2)) := by
    apply eq_of_mul_right_cancel hL2_ne
    have lhs_m : (q1 / C1) * L2 = L2 * (q1 / C1) := mul_comm _ L2
    have rhs_m : (-((L1 / L2) * (q2 / C2))) * L2 = -(L1 * (q2 / C2)) := by
      rw [neg_mul, mul_comm ((L1 / L2) * (q2 / C2)) L2,
          ← mul_assoc L2 (L1 / L2) (q2 / C2), mul_comm L2 (L1 / L2),
          div_mul_cancel _ hL2_ne]
    rw [lhs_m, rhs_m]
    exact eq_neg_of_add_eq_zero (by rw [add_comm]; exact h_sum)
  exact ⟨h_sum, h_rat⟩

/-- **Theorem 133.5 (`invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance`)**:
    **THE NONLINEAR LOAD-CLOAKED BIC IMMORTAL CONSERVATION THEOREM**:
    Let two parallel passive `LC` arms `(L1, C1)` and `(L2, C2)` (`L1, C1, L2, C2 > 0`) satisfy
    `L1 * C1 = L2 * C2`, and share **ANY** port voltage `v_port : F` whatsoever across a common
    nonlinear, resistive, Shockley-diode-clipping, memristive, or time-varying 1-port load.
    Then implicit-midpoint discrete-gradient evolution conserves `E_BIC` with ZERO DRIFT:
    `E_BIC(q1_1, i1_1, q2_1, i2_1) = E_BIC(q1_0, i1_0, q2_0, i2_0)`. -/
theorem invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance
    {L1 C1 L2 C2 dt v_port q1_0 q1_1 i1_0 i1_1 q2_0 q2_1 i2_0 i2_1 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2)
    (hq1 : q1_1 - q1_0 = dt * ((i1_1 + i1_0) / 2))
    (hq2 : q2_1 - q2_0 = dt * ((i2_1 + i2_0) / 2))
    (hi1 : L1 * (i1_1 - i1_0) + dt * (((q1_1 + q1_0) / 2) / C1) = -(dt * v_port))
    (hi2 : L2 * (i2_1 - i2_0) + dt * (((q2_1 + q2_0) / 2) / C2) = -(dt * v_port)) :
    m133_bicModeEnergy L1 C1 L2 q1_1 i1_1 q2_1 i2_1 =
      m133_bicModeEnergy L1 C1 L2 q1_0 i1_0 q2_0 i2_0 := by
  have hL1_ne : L1 ≠ 0 := ne_of_gt hL1
  have hC1_ne : C1 ≠ 0 := ne_of_gt hC1
  have hC2_ne : C2 ≠ 0 := ne_of_gt hC2
  have hLC_ne : L1 * C1 ≠ 0 := mul_ne_zero hL1_ne hC1_ne
  have hL12_ne : L1 + L2 ≠ 0 := ne_of_gt (add_pos hL1 hL2)
  have h2L12_ne : (2 : F) * (L1 + L2) ≠ 0 := mul_ne_zero two_ne_zero hL12_ne
  have h2LC12_ne : (2 : F) * (L1 * C1) * (L1 + L2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hLC_ne) hL12_ne
  let Psi0 := L1 * q1_0 - L2 * q2_0
  let Psi1 := L1 * q1_1 - L2 * q2_1
  let Pi0 := L1 * i1_0 - L2 * i2_0
  let Pi1 := L1 * i1_1 - L2 * i2_1
  have hPsi_step : Psi1 - Psi0 = dt * ((Pi1 + Pi0) / 2) := by
    have h_lhs : Psi1 - Psi0 = L1 * (q1_1 - q1_0) - L2 * (q2_1 - q2_0) := by
      show (L1 * q1_1 - L2 * q2_1) - (L1 * q1_0 - L2 * q2_0) = _
      rw [m133_sub_sub_sub_comm, ← mul_sub, ← mul_sub]
    have h_pi_mid : L1 * ((i1_1 + i1_0) / 2) - L2 * ((i2_1 + i2_0) / 2) = (Pi1 + Pi0) / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [div_mul_cancel _ two_ne_zero, sub_mul,
          mul_assoc L1 _ 2, div_mul_cancel _ two_ne_zero,
          mul_assoc L2 _ 2, div_mul_cancel _ two_ne_zero,
          mul_add, mul_add]
      show (L1 * i1_1 + L1 * i1_0) - (L2 * i2_1 + L2 * i2_0) =
        (L1 * i1_1 - L2 * i2_1) + (L1 * i1_0 - L2 * i2_0)
      rw [sub_eq_add_neg (L1 * i1_1 + L1 * i1_0), neg_add, add_add_add_comm,
          ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [h_lhs, hq1, hq2, ← mul_assoc L1 dt, mul_comm L1 dt, mul_assoc dt L1,
        ← mul_assoc L2 dt, mul_comm L2 dt, mul_assoc dt L2, ← mul_sub, h_pi_mid]
  have h_sub_vport :
      (L1 * (i1_1 - i1_0) + dt * (((q1_1 + q1_0) / 2) / C1)) -
      (L2 * (i2_1 - i2_0) + dt * (((q2_1 + q2_0) / 2) / C2)) = 0 := by
    rw [hi1, hi2, sub_self]
  have h_cap_match :
      ((q1_1 + q1_0) / 2) / C1 - ((q2_1 + q2_0) / 2) / C2 =
        ((Psi1 + Psi0) / 2) / (L1 * C1) := by
    have h_d_ne : (L1 * C1) * C2 ≠ 0 := mul_ne_zero hLC_ne hC2_ne
    apply eq_of_mul_right_cancel h_d_ne
    rw [sub_mul]
    have t1 : (((q1_1 + q1_0) / 2) / C1) * ((L1 * C1) * C2) =
        (L1 * ((q1_1 + q1_0) / 2)) * C2 := by
      rw [mul_comm L1 C1, mul_assoc C1 L1 C2, ← mul_assoc (((q1_1 + q1_0) / 2) / C1) C1 (L1 * C2),
          div_mul_cancel _ hC1_ne, ← mul_assoc ((q1_1 + q1_0) / 2) L1 C2,
          mul_comm ((q1_1 + q1_0) / 2) L1]
    have t2 : (((q2_1 + q2_0) / 2) / C2) * ((L1 * C1) * C2) =
        (L2 * ((q2_1 + q2_0) / 2)) * C2 := by
      rw [mul_comm (L1 * C1) C2, ← mul_assoc (((q2_1 + q2_0) / 2) / C2) C2 (L1 * C1),
          div_mul_cancel _ hC2_ne, h_res,
          ← mul_assoc ((q2_1 + q2_0) / 2) L2 C2, mul_comm ((q2_1 + q2_0) / 2) L2]
    have t3 : (((Psi1 + Psi0) / 2) / (L1 * C1)) * ((L1 * C1) * C2) =
        ((Psi1 + Psi0) / 2) * C2 := by
      rw [← mul_assoc, div_mul_cancel _ hLC_ne]
    rw [t1, t2, t3, ← sub_mul]
    have h_psi_mid : L1 * ((q1_1 + q1_0) / 2) - L2 * ((q2_1 + q2_0) / 2) = (Psi1 + Psi0) / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [div_mul_cancel _ two_ne_zero, sub_mul,
          mul_assoc L1 _ 2, div_mul_cancel _ two_ne_zero,
          mul_assoc L2 _ 2, div_mul_cancel _ two_ne_zero, mul_add, mul_add]
      show (L1 * q1_1 + L1 * q1_0) - (L2 * q2_1 + L2 * q2_0) =
        (L1 * q1_1 - L2 * q2_1) + (L1 * q1_0 - L2 * q2_0)
      rw [sub_eq_add_neg (L1 * q1_1 + L1 * q1_0), neg_add, add_add_add_comm,
          ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [h_psi_mid]
  have hPi_step : (Pi1 - Pi0) + dt * (((Psi1 + Psi0) / 2) / (L1 * C1)) = 0 := by
    have h_pi_diff : L1 * (i1_1 - i1_0) - L2 * (i2_1 - i2_0) = Pi1 - Pi0 := by
      rw [mul_sub, mul_sub]
      exact m133_sub_sub_sub_comm (L1 * i1_1) (L1 * i1_0) (L2 * i2_1) (L2 * i2_0)
    rw [← sub_add_sub_comm, h_pi_diff, ← mul_sub dt, h_cap_match] at h_sub_vport
    exact h_sub_vport
  apply sub_eq_zero_iff.mp
  unfold m133_bicModeEnergy
  show (sq Pi1 / (2 * (L1 + L2)) + sq Psi1 / (2 * (L1 * C1) * (L1 + L2))) -
       (sq Pi0 / (2 * (L1 + L2)) + sq Psi0 / (2 * (L1 * C1) * (L1 + L2))) = 0
  rw [← sub_add_sub_comm]
  apply eq_of_mul_right_cancel h2L12_ne
  rw [zero_mul, add_mul, sub_mul, sub_mul,
      div_mul_cancel _ h2L12_ne, div_mul_cancel _ h2L12_ne]
  have h_psi_div :
      (sq Psi1 / (2 * (L1 * C1) * (L1 + L2))) * (2 * (L1 + L2)) -
      (sq Psi0 / (2 * (L1 * C1) * (L1 + L2))) * (2 * (L1 + L2)) =
        (sq Psi1 - sq Psi0) / (L1 * C1) := by
    have p1 : (sq Psi1 / (2 * (L1 * C1) * (L1 + L2))) * (2 * (L1 + L2)) = sq Psi1 / (L1 * C1) := by
      apply eq_of_mul_right_cancel hLC_ne
      rw [div_mul_cancel _ hLC_ne, mul_assoc,
          mul_comm (2 * (L1 + L2)) (L1 * C1),
          ← mul_assoc (L1 * C1) 2 (L1 + L2), mul_comm (L1 * C1) 2,
          div_mul_cancel _ h2LC12_ne]
    have p0 : (sq Psi0 / (2 * (L1 * C1) * (L1 + L2))) * (2 * (L1 + L2)) = sq Psi0 / (L1 * C1) := by
      apply eq_of_mul_right_cancel hLC_ne
      rw [div_mul_cancel _ hLC_ne, mul_assoc,
          mul_comm (2 * (L1 + L2)) (L1 * C1),
          ← mul_assoc (L1 * C1) 2 (L1 + L2), mul_comm (L1 * C1) 2,
          div_mul_cancel _ h2LC12_ne]
    rw [p1, p0]
    apply eq_of_mul_right_cancel hLC_ne
    rw [sub_mul, div_mul_cancel _ hLC_ne, div_mul_cancel _ hLC_ne, div_mul_cancel _ hLC_ne]
  rw [h_psi_div]
  have mPi : sq Pi1 - sq Pi0 = (2 : F) * ((Pi1 - Pi0) * ((Pi1 + Pi0) / 2)) := by
    have h1 := midpoint_quadratic_diff (1 : F) Pi1 Pi0
    rw [one_mul, one_mul, one_mul] at h1
    have h2 : (sq Pi1 / 2 - sq Pi0 / 2) * 2 = ((Pi1 - Pi0) * ((Pi1 + Pi0) / 2)) * 2 := by
      rw [h1]
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
        mul_comm _ (2 : F)] at h2
    exact h2
  have mPsi : (sq Psi1 - sq Psi0) / (L1 * C1) =
      (2 : F) * ((((Psi1 + Psi0) / 2) / (L1 * C1)) * (Psi1 - Psi0)) := by
    have h1 := midpoint_quadratic_diff (1 : F) Psi1 Psi0
    rw [one_mul, one_mul, one_mul] at h1
    have h2 : sq Psi1 - sq Psi0 = ((Psi1 - Psi0) * ((Psi1 + Psi0) / 2)) * 2 := by
      calc sq Psi1 - sq Psi0
        _ = (sq Psi1 / 2) * 2 - (sq Psi0 / 2) * 2 := by
            rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
        _ = (sq Psi1 / 2 - sq Psi0 / 2) * 2 := (sub_mul _ _ 2).symm
        _ = ((Psi1 - Psi0) * ((Psi1 + Psi0) / 2)) * 2 := by rw [h1]
    rw [h2]
    apply eq_of_mul_right_cancel hLC_ne
    rw [div_mul_cancel _ hLC_ne,
        mul_comm ((Psi1 - Psi0) * ((Psi1 + Psi0) / 2)) 2,
        mul_assoc (2 : F) (((Psi1 + Psi0) / 2) / (L1 * C1) * (Psi1 - Psi0)) (L1 * C1),
        mul_comm (((Psi1 + Psi0) / 2) / (L1 * C1)) (Psi1 - Psi0),
        mul_assoc (Psi1 - Psi0) (((Psi1 + Psi0) / 2) / (L1 * C1)) (L1 * C1),
        div_mul_cancel _ hLC_ne]
  rw [mPi, mPsi, hPsi_step, ← mul_add (2 : F)]
  have h_re :
      (((Psi1 + Psi0) / 2) / (L1 * C1)) * (dt * ((Pi1 + Pi0) / 2)) =
        (dt * (((Psi1 + Psi0) / 2) / (L1 * C1))) * ((Pi1 + Pi0) / 2) := by
    rw [← mul_assoc, mul_comm (((Psi1 + Psi0) / 2) / (L1 * C1)) dt]
  rw [h_re, ← add_mul, hPi_step, zero_mul, mul_zero]

/-- **Theorem 133.6 (`invented_m133_nonlinear_load_multistep_bic_immortality`)**:
    Across ANY `N`-step discrete-gradient trajectory (`N : Nat`) connected to an arbitrary
    time-varying nonlinear dissipative load sequence `v_port : Nat → F`, `E_BIC` remains
    `100%` invariant (`E_BIC(N) = E_BIC(0)`) and total circuit energy never drops below the
    immortal BIC floor `E_BIC(0) ≤ E_tot(N)`! -/
theorem invented_m133_nonlinear_load_multistep_bic_immortality
    {L1 C1 L2 C2 dt : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2)
    (q1 i1 q2 i2 v_port : Nat → F)
    (hq1 : ∀ k, q1 (k + 1) - q1 k = dt * ((i1 (k + 1) + i1 k) / 2))
    (hq2 : ∀ k, q2 (k + 1) - q2 k = dt * ((i2 (k + 1) + i2 k) / 2))
    (hi1 : ∀ k, L1 * (i1 (k + 1) - i1 k) + dt * (((q1 (k + 1) + q1 k) / 2) / C1) = -(dt * v_port k))
    (hi2 : ∀ k, L2 * (i2 (k + 1) - i2 k) + dt * (((q2 (k + 1) + q2 k) / 2) / C2) = -(dt * v_port k)) :
    ∀ N : Nat,
      m133_bicModeEnergy L1 C1 L2 (q1 N) (i1 N) (q2 N) (i2 N) =
        m133_bicModeEnergy L1 C1 L2 (q1 0) (i1 0) (q2 0) (i2 0) ∧
      m133_bicModeEnergy L1 C1 L2 (q1 0) (i1 0) (q2 0) (i2 0) ≤
        m133_twoBranchTotalEnergy L1 C1 L2 C2 (q1 N) (i1 N) (q2 N) (i2 N) := by
  have h_inv : ∀ N : Nat,
      m133_bicModeEnergy L1 C1 L2 (q1 N) (i1 N) (q2 N) (i2 N) =
        m133_bicModeEnergy L1 C1 L2 (q1 0) (i1 0) (q2 0) (i2 0) := by
    intro N
    induction N with
    | zero => rfl
    | succ k ih =>
        have hstep :=
          invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance
            hL1 hC1 hL2 hC2 h_res (hq1 k) (hq2 k) (hi1 k) (hi2 k)
        exact hstep.trans ih
  intro N
  have hN := h_inv N
  refine ⟨hN, ?_⟩
  have h_split :=
    invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition
      hL1 hC1 hL2 hC2 h_res (q1 N) (i1 N) (q2 N) (i2 N)
  have h_br_nonneg : (0 : F) ≤ m133_brightModeEnergy L1 C1 L2 C2 (q1 N) (i1 N) (q2 N) (i2 N) := by
    unfold m133_brightModeEnergy
    have h1_nonneg : (0 : F) ≤ ((L1 * L2) * sq (i1 N + i2 N)) / (2 * (L1 + L2)) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt (OrderedField.mul_pos hL1 hL2)) (sq_nonneg _))
        (le_of_lt (inv_pos (OrderedField.mul_pos two_pos (add_pos hL1 hL2))))
    have h2_nonneg : (0 : F) ≤ sq (q1 N + q2 N) / (2 * (C1 + C2)) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (sq_nonneg _)
        (le_of_lt (inv_pos (OrderedField.mul_pos two_pos (add_pos hC1 hC2))))
    exact add_nonneg h1_nonneg h2_nonneg
  rw [h_split, hN]
  rcases (le_iff_lt_or_eq (0 : F) (m133_brightModeEnergy L1 C1 L2 C2 (q1 N) (i1 N) (q2 N) (i2 N))).mp h_br_nonneg with hlt | heq
  · apply le_of_lt
    have h_pos := OrderedField.add_lt_add_left hlt (m133_bicModeEnergy L1 C1 L2 (q1 0) (i1 0) (q2 0) (i2 0))
    rw [add_zero, add_comm (m133_bicModeEnergy L1 C1 L2 (q1 0) (i1 0) (q2 0) (i2 0))] at h_pos
    exact h_pos
  · rw [← heq, zero_add]
    exact le_refl _

/-- **Theorem 133.7 (`invented_m133_single_arm_discharge_exact_trapped_energy_fraction_and_heat_ceiling`)**:
    **Single-Arm Excitation Immortal Trapped-Energy Fraction Law**:
    Charging Capacitor 1 to `V0` (`q1(0) = C1 * V0`, initial energy `E0 = C1 * V0^2 / 2`) while
    Arm 2 starts uncharged (`q2(0) = 0, i1(0) = 0, i2(0) = 0`) permanently locks the exact fraction
      `E_BIC(0) = (L1 / (L1 + L2)) * E0 = (C2 / (C1 + C2)) * E0`
    into the immortal BIC oscillation, while restricting bright-mode dissipatable energy to
      `E_bright(0) = (L2 / (L1 + L2)) * E0`. -/
theorem invented_m133_single_arm_discharge_exact_trapped_energy_fraction_and_heat_ceiling
    {L1 C1 L2 C2 V0 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2) :
    let E0 := (C1 * sq V0) / 2
    m133_bicModeEnergy L1 C1 L2 (C1 * V0) 0 0 0 = (L1 / (L1 + L2)) * E0 ∧
    m133_bicModeEnergy L1 C1 L2 (C1 * V0) 0 0 0 = (C2 / (C1 + C2)) * E0 ∧
    m133_brightModeEnergy L1 C1 L2 C2 (C1 * V0) 0 0 0 = (L2 / (L1 + L2)) * E0 := by
  have hL1_ne : L1 ≠ 0 := ne_of_gt hL1
  have hC1_ne : C1 ≠ 0 := ne_of_gt hC1
  have hL12_ne : L1 + L2 ≠ 0 := ne_of_gt (add_pos hL1 hL2)
  have hC12_ne : C1 + C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h2LC12_ne : (2 : F) * (L1 * C1) * (L1 + L2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hL1_ne hC1_ne)) hL12_ne
  have h_CL : (C1 + C2) * L1 = (L1 + L2) * C2 := by
    rw [add_mul, add_mul, mul_comm C1 L1, h_res, mul_comm C2 L1, mul_comm L2 C2,
        add_comm (C2 * L2) (L1 * C2)]
  have h_bic_L :
      m133_bicModeEnergy L1 C1 L2 (C1 * V0) 0 0 0 = (L1 / (L1 + L2)) * ((C1 * sq V0) / 2) := by
    unfold m133_bicModeEnergy
    have h_i0 : sq (L1 * 0 - L2 * 0) / (2 * (L1 + L2)) = 0 := by
      unfold sq
      rw [mul_zero, mul_zero, sub_self, mul_zero, div_eq_mul_inv, zero_mul]
    rw [h_i0, zero_add, mul_zero, sub_zero]
    apply eq_of_mul_right_cancel h2LC12_ne
    rw [div_mul_cancel _ h2LC12_ne]
    have lhs_sq : sq (L1 * (C1 * V0)) = (L1 * C1) * ((L1 * C1) * sq V0) := by
      unfold sq
      rw [← mul_assoc L1 C1 V0, mul_mul_mul_comm (L1 * C1) V0 (L1 * C1) V0, mul_assoc (L1 * C1)]
    have h_perm_rhs :
        (2 : F) * (L1 * C1) * (L1 + L2) = ((L1 + L2) * 2) * (L1 * C1) := by
      rw [mul_comm ((2 : F) * (L1 * C1)) (L1 + L2),
          mul_comm (2 : F) (L1 * C1),
          ← mul_assoc (L1 + L2) (L1 * C1) 2,
          mul_assoc (L1 + L2) (L1 * C1) 2,
          mul_comm (L1 * C1) 2,
          ← mul_assoc (L1 + L2) 2 (L1 * C1)]
    have rhs_m :
        ((L1 / (L1 + L2)) * ((C1 * sq V0) / 2)) * (2 * (L1 * C1) * (L1 + L2)) =
          (L1 * C1) * ((L1 * C1) * sq V0) := by
      rw [h_perm_rhs,
          ← mul_assoc ((L1 / (L1 + L2)) * ((C1 * sq V0) / 2)) ((L1 + L2) * 2) (L1 * C1),
          mul_mul_mul_comm (L1 / (L1 + L2)) ((C1 * sq V0) / 2) (L1 + L2) 2,
          div_mul_cancel _ hL12_ne, div_mul_cancel _ two_ne_zero,
          mul_comm _ (L1 * C1), ← mul_assoc L1 C1 (sq V0)]
    rw [lhs_sq, rhs_m]
  have h_ratio_eq : L1 / (L1 + L2) = C2 / (C1 + C2) := by
    apply eq_of_mul_right_cancel (mul_ne_zero hL12_ne hC12_ne)
    have p1 : (L1 / (L1 + L2)) * ((L1 + L2) * (C1 + C2)) = (C1 + C2) * L1 := by
      rw [← mul_assoc, div_mul_cancel _ hL12_ne, mul_comm]
    have p2 : (C2 / (C1 + C2)) * ((L1 + L2) * (C1 + C2)) = (L1 + L2) * C2 := by
      rw [mul_comm (L1 + L2) (C1 + C2), ← mul_assoc, div_mul_cancel _ hC12_ne, mul_comm]
    rw [p1, p2, h_CL]
  have h_bic_C :
      m133_bicModeEnergy L1 C1 L2 (C1 * V0) 0 0 0 = (C2 / (C1 + C2)) * ((C1 * sq V0) / 2) := by
    rw [h_bic_L, h_ratio_eq]
  have h_br :
      m133_brightModeEnergy L1 C1 L2 C2 (C1 * V0) 0 0 0 = (L2 / (L1 + L2)) * ((C1 * sq V0) / 2) := by
    have h_tot : m133_twoBranchTotalEnergy L1 C1 L2 C2 (C1 * V0) 0 0 0 = (C1 * sq V0) / 2 := by
      unfold m133_twoBranchTotalEnergy m133_branchEnergy
      have z1 : (L1 * sq 0) / 2 = 0 := by unfold sq; rw [mul_zero, mul_zero, div_eq_mul_inv, zero_mul]
      have z2 : (L2 * sq 0) / 2 = 0 := by unfold sq; rw [mul_zero, mul_zero, div_eq_mul_inv, zero_mul]
      have z3 : sq 0 / (2 * C2) = 0 := by unfold sq; rw [mul_zero, div_eq_mul_inv, zero_mul]
      rw [z1, z2, z3, zero_add, add_zero, add_zero]
      have h2C1_ne : (2 : F) * C1 ≠ 0 := mul_ne_zero two_ne_zero hC1_ne
      apply eq_of_mul_right_cancel h2C1_ne
      rw [div_mul_cancel _ h2C1_ne]
      unfold sq
      calc (C1 * V0) * (C1 * V0)
        _ = (C1 * (V0 * V0)) * C1 := by
            rw [mul_mul_mul_comm C1 V0 C1 V0, mul_comm (C1 * C1) (V0 * V0),
                ← mul_assoc (V0 * V0) C1 C1, mul_comm (V0 * V0) C1]
        _ = (((C1 * (V0 * V0)) / 2) * 2) * C1 := by rw [div_mul_cancel _ two_ne_zero]
        _ = ((C1 * (V0 * V0)) / 2) * (2 * C1) := mul_assoc _ 2 C1
    have h_split :=
      invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition
        hL1 hC1 hL2 hC2 h_res (C1 * V0) 0 0 0
    rw [h_tot, h_bic_L] at h_split
    have h_unit : (L2 / (L1 + L2)) * ((C1 * sq V0) / 2) + (L1 / (L1 + L2)) * ((C1 * sq V0) / 2) =
        (C1 * sq V0) / 2 := by
      rw [← add_mul]
      have h_one : L2 / (L1 + L2) + L1 / (L1 + L2) = 1 := by
        apply eq_of_mul_right_cancel hL12_ne
        rw [add_mul, div_mul_cancel _ hL12_ne, div_mul_cancel _ hL12_ne, one_mul, add_comm L2 L1]
      rw [h_one, one_mul]
    apply add_right_cancel (c := (L1 / (L1 + L2)) * ((C1 * sq V0) / 2))
    exact h_split.symm.trans h_unit.symm
  exact ⟨h_bic_L, h_bic_C, h_br⟩

/-- **Theorem 133.8 (`invented_m133_two_branch_total_step_energy_dissipation_identity`)**:
    Full First-Law Discrete-Gradient Step Balance: across any shared port voltage `v_port`,
    total 2-branch energy step equals bright-mode energy step and equals `-dt * v_port * (i1_mid + i2_mid)`
    identically (`100%` of port work drains exclusively from `E_bright`, `0%` from `E_BIC`). -/
theorem invented_m133_two_branch_total_step_energy_dissipation_identity
    {L1 C1 L2 C2 dt v_port q1_0 q1_1 i1_0 i1_1 q2_0 q2_1 i2_0 i2_1 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2)
    (hq1 : q1_1 - q1_0 = dt * ((i1_1 + i1_0) / 2))
    (hq2 : q2_1 - q2_0 = dt * ((i2_1 + i2_0) / 2))
    (hi1 : L1 * (i1_1 - i1_0) + dt * (((q1_1 + q1_0) / 2) / C1) = -(dt * v_port))
    (hi2 : L2 * (i2_1 - i2_0) + dt * (((q2_1 + q2_0) / 2) / C2) = -(dt * v_port)) :
    m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_1 i1_1 q2_1 i2_1 -
      m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_0 i1_0 q2_0 i2_0 =
    m133_brightModeEnergy L1 C1 L2 C2 q1_1 i1_1 q2_1 i2_1 -
      m133_brightModeEnergy L1 C1 L2 C2 q1_0 i1_0 q2_0 i2_0 ∧
    m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_1 i1_1 q2_1 i2_1 -
      m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_0 i1_0 q2_0 i2_0 =
      -(dt * v_port * (((i1_1 + i1_0) / 2) + ((i2_1 + i2_0) / 2))) := by
  have h_sp1 :=
    invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition
      hL1 hC1 hL2 hC2 h_res q1_1 i1_1 q2_1 i2_1
  have h_sp0 :=
    invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition
      hL1 hC1 hL2 hC2 h_res q1_0 i1_0 q2_0 i2_0
  have h_bic_eq :=
    invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance
      hL1 hC1 hL2 hC2 h_res hq1 hq2 hi1 hi2
  have h_eq_br :
      m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_1 i1_1 q2_1 i2_1 -
        m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_0 i1_0 q2_0 i2_0 =
      m133_brightModeEnergy L1 C1 L2 C2 q1_1 i1_1 q2_1 i2_1 -
        m133_brightModeEnergy L1 C1 L2 C2 q1_0 i1_0 q2_0 i2_0 := by
    rw [h_sp1, h_sp0, ← sub_add_sub_comm, h_bic_eq, sub_self, add_zero]
  have hC1_ne : C1 ≠ 0 := ne_of_gt hC1
  have hC2_ne : C2 ≠ 0 := ne_of_gt hC2
  have h2C1_ne : (2 : F) * C1 ≠ 0 := mul_ne_zero two_ne_zero hC1_ne
  have h2C2_ne : (2 : F) * C2 ≠ 0 := mul_ne_zero two_ne_zero hC2_ne
  have b1 :
      m133_branchEnergy L1 C1 q1_1 i1_1 - m133_branchEnergy L1 C1 q1_0 i1_0 =
        -(dt * v_port) * ((i1_1 + i1_0) / 2) := by
    unfold m133_branchEnergy
    rw [← sub_add_sub_comm, midpoint_quadratic_diff L1 i1_1 i1_0]
    have hc1 : sq q1_1 / (2 * C1) - sq q1_0 / (2 * C1) =
        (dt * (((q1_1 + q1_0) / 2) / C1)) * ((i1_1 + i1_0) / 2) := by
      apply eq_of_mul_right_cancel h2C1_ne
      rw [sub_mul, div_mul_cancel _ h2C1_ne, div_mul_cancel _ h2C1_ne]
      have m1 := midpoint_quadratic_diff (1 : F) q1_1 q1_0
      rw [one_mul, one_mul, one_mul] at m1
      have m2 : sq q1_1 - sq q1_0 = (q1_1 - q1_0) * ((q1_1 + q1_0) / 2) * 2 := by
        calc sq q1_1 - sq q1_0
          _ = (sq q1_1 / 2 - sq q1_0 / 2) * 2 := by
              rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
          _ = (q1_1 - q1_0) * ((q1_1 + q1_0) / 2) * 2 := by rw [m1]
      rw [m2, hq1]
      calc (dt * ((i1_1 + i1_0) / 2)) * ((q1_1 + q1_0) / 2) * 2
        _ = (dt * (((q1_1 + q1_0) / 2) / C1) * C1) * ((i1_1 + i1_0) / 2) * 2 := by
            rw [mul_assoc dt (((q1_1 + q1_0) / 2) / C1) C1, div_mul_cancel _ hC1_ne,
                mul_assoc dt ((i1_1 + i1_0) / 2) ((q1_1 + q1_0) / 2),
                mul_comm ((i1_1 + i1_0) / 2) ((q1_1 + q1_0) / 2),
                ← mul_assoc dt ((q1_1 + q1_0) / 2) ((i1_1 + i1_0) / 2)]
        _ = (dt * (((q1_1 + q1_0) / 2) / C1)) * ((i1_1 + i1_0) / 2) * (2 * C1) := by
            rw [mul_assoc (dt * (((q1_1 + q1_0) / 2) / C1)) C1 ((i1_1 + i1_0) / 2),
                mul_comm C1 ((i1_1 + i1_0) / 2),
                ← mul_assoc (dt * (((q1_1 + q1_0) / 2) / C1)) ((i1_1 + i1_0) / 2) C1,
                mul_assoc _ C1 2, mul_comm C1 2]
    rw [hc1, ← add_mul, hi1]
  have b2 :
      m133_branchEnergy L2 C2 q2_1 i2_1 - m133_branchEnergy L2 C2 q2_0 i2_0 =
        -(dt * v_port) * ((i2_1 + i2_0) / 2) := by
    unfold m133_branchEnergy
    rw [← sub_add_sub_comm, midpoint_quadratic_diff L2 i2_1 i2_0]
    have hc2 : sq q2_1 / (2 * C2) - sq q2_0 / (2 * C2) =
        (dt * (((q2_1 + q2_0) / 2) / C2)) * ((i2_1 + i2_0) / 2) := by
      apply eq_of_mul_right_cancel h2C2_ne
      rw [sub_mul, div_mul_cancel _ h2C2_ne, div_mul_cancel _ h2C2_ne]
      have m1 := midpoint_quadratic_diff (1 : F) q2_1 q2_0
      rw [one_mul, one_mul, one_mul] at m1
      have m2 : sq q2_1 - sq q2_0 = (q2_1 - q2_0) * ((q2_1 + q2_0) / 2) * 2 := by
        calc sq q2_1 - sq q2_0
          _ = (sq q2_1 / 2 - sq q2_0 / 2) * 2 := by
              rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
          _ = (q2_1 - q2_0) * ((q2_1 + q2_0) / 2) * 2 := by rw [m1]
      rw [m2, hq2]
      calc (dt * ((i2_1 + i2_0) / 2)) * ((q2_1 + q2_0) / 2) * 2
        _ = (dt * (((q2_1 + q2_0) / 2) / C2) * C2) * ((i2_1 + i2_0) / 2) * 2 := by
            rw [mul_assoc dt (((q2_1 + q2_0) / 2) / C2) C2, div_mul_cancel _ hC2_ne,
                mul_assoc dt ((i2_1 + i2_0) / 2) ((q2_1 + q2_0) / 2),
                mul_comm ((i2_1 + i2_0) / 2) ((q2_1 + q2_0) / 2),
                ← mul_assoc dt ((q2_1 + q2_0) / 2) ((i2_1 + i2_0) / 2)]
        _ = (dt * (((q2_1 + q2_0) / 2) / C2)) * ((i2_1 + i2_0) / 2) * (2 * C2) := by
            rw [mul_assoc (dt * (((q2_1 + q2_0) / 2) / C2)) C2 ((i2_1 + i2_0) / 2),
                mul_comm C2 ((i2_1 + i2_0) / 2),
                ← mul_assoc (dt * (((q2_1 + q2_0) / 2) / C2)) ((i2_1 + i2_0) / 2) C2,
                mul_assoc _ C2 2, mul_comm C2 2]
    rw [hc2, ← add_mul, hi2]
  have h_tot_diss :
      m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_1 i1_1 q2_1 i2_1 -
        m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_0 i1_0 q2_0 i2_0 =
        -(dt * v_port * (((i1_1 + i1_0) / 2) + ((i2_1 + i2_0) / 2))) := by
    unfold m133_twoBranchTotalEnergy
    rw [← sub_add_sub_comm, b1, b2, ← mul_add, neg_mul]
  exact ⟨h_eq_br, h_tot_diss⟩

/-! ### Section 133.3: Pillar II — The Ohmic Zeno Effect, Anti-`PT` Exceptional Point & Inverse-Dissipation Resurrection Paradox -/

/-- Anti-`PT` / Ohmic Zeno secular discriminant `D(R_c) = R_c^2 - R_EP^2`. -/
def m133_zenoSecularDiscriminant (R_c R_EP : F) : F :=
  sq R_c - sq R_EP

/-- Underdamped broken-Zeno uniform eigenmode damping rate `Γ_under(R_c) = R_c / (2 * L)`. -/
def m133_underdampedDecayRate (L R_c : F) : F :=
  R_c / (2 * L)

/-- Overdamped Ohmic Zeno dark-eigenmode rationalized decay rate:
    `Γ_dark(L, R_EP, R_c, s) = R_EP^2 / (2 * L * (R_c + s))` where `s^2 = R_c^2 - R_EP^2`. -/
def m133_zenoDarkDecayRate (L R_EP R_c s : F) : F :=
  sq R_EP / (2 * L * (R_c + s))

/-- Overdamped Ohmic Zeno dark-eigenmode quality factor `Q_dark = ω0 / (2 * Γ_dark)`. -/
def m133_zenoDarkQualityFactor (ω0 L R_EP R_c s : F) : F :=
  (ω0 * L * (R_c + s)) / sq R_EP

/-- **Theorem 133.9 (`invented_m133_anti_pt_exceptional_point_discriminant_trichotomy`)**:
    **Anti-`PT` Exceptional-Point Bifurcation Trichotomy**:
    For threshold resistance `R_EP > 0` and coupling resistance `R_c > 0`:
    1. Below `R_EP` (`R_c < R_EP`), `D(R_c) < 0` (frequency-split underdamped phase);
    2. At `R_c = R_EP`, `D(R_EP) = 0` (exact Anti-`PT` Exceptional Point frequency coalescence);
    3. Above `R_EP` (`R_EP < R_c`), `D(R_c) > 0` (frequency-locked Ohmic Zeno phase). -/
theorem invented_m133_anti_pt_exceptional_point_discriminant_trichotomy
    {R_EP : F} (hEP : (0 : F) < R_EP) :
    (∀ R_c : F, (0 : F) < R_c → R_c < R_EP → m133_zenoSecularDiscriminant R_c R_EP < 0) ∧
    m133_zenoSecularDiscriminant R_EP R_EP = 0 ∧
    (∀ R_c : F, R_EP < R_c → (0 : F) < m133_zenoSecularDiscriminant R_c R_EP) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R_c hRc hlt
    unfold m133_zenoSecularDiscriminant
    apply m133_sub_pos_iff_lt.mp
    have h0 : (0 : F) - (sq R_c - sq R_EP) = sq R_EP - sq R_c := by
      rw [sub_eq_add_neg 0, zero_add, neg_sub]
    rw [h0, m133_sq_sub_sq R_EP R_c]
    exact OrderedField.mul_pos (m133_sub_pos_iff_lt.mpr hlt) (add_pos hEP hRc)
  · unfold m133_zenoSecularDiscriminant
    exact sub_self (sq R_EP)
  · intro R_c hgt
    unfold m133_zenoSecularDiscriminant
    rw [m133_sq_sub_sq R_c R_EP]
    exact OrderedField.mul_pos (m133_sub_pos_iff_lt.mpr hgt)
      (add_pos (OrderedField.lt_trans hEP hgt) hEP)

/-- **Theorem 133.10 (`invented_m133_underdamped_regime_damping_increases_with_resistance`)**:
    In the conventional underdamped regime (`R_c1 < R_c2`), increasing shared resistance strictly
    INCREASES mode damping `Γ_under(R_c1) < Γ_under(R_c2)`. -/
theorem invented_m133_underdamped_regime_damping_increases_with_resistance
    {L R_c1 R_c2 : F} (hL : (0 : F) < L) (h12 : R_c1 < R_c2) :
    m133_underdampedDecayRate L R_c1 < m133_underdampedDecayRate L R_c2 := by
  unfold m133_underdampedDecayRate
  apply m133_sub_pos_iff_lt.mp
  have h2L : (0 : F) < 2 * L := OrderedField.mul_pos two_pos hL
  have h2L_ne : (2 : F) * L ≠ 0 := ne_of_gt h2L
  have h_diff : R_c2 / (2 * L) - R_c1 / (2 * L) = (R_c2 - R_c1) / (2 * L) := by
    apply eq_of_mul_right_cancel h2L_ne
    rw [sub_mul, div_mul_cancel _ h2L_ne, div_mul_cancel _ h2L_ne, div_mul_cancel _ h2L_ne]
  rw [h_diff]
  exact div_pos (m133_sub_pos_iff_lt.mpr h12) h2L

/-- **Theorem 133.11 (`invented_m133_ohmic_zeno_rationalized_dark_decay_rate_identity`)**:
    Above the Exceptional Point (`s^2 = R_c^2 - R_EP^2`), the Anti-`PT` dark-mode decay rate
    `(R_c - s) / (2 * L)` equals the strictly positive rationalized expression
    `R_EP^2 / (2 * L * (R_c + s))`, while bright + dark decay rates sum to `R_c / L`. -/
theorem invented_m133_ohmic_zeno_rationalized_dark_decay_rate_identity
    {L R_EP R_c s : F}
    (hL : (0 : F) < L) (hEP : (0 : F) < R_EP) (hRc : (0 : F) < R_c) (hs : (0 : F) < s)
    (h_rad : sq s = sq R_c - sq R_EP) :
    (R_c - s) / (2 * L) = m133_zenoDarkDecayRate L R_EP R_c s ∧
    (0 : F) < m133_zenoDarkDecayRate L R_EP R_c s ∧
    ((R_c + s) / (2 * L)) + ((R_c - s) / (2 * L)) = R_c / L := by
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have h2L : (0 : F) < 2 * L := OrderedField.mul_pos two_pos hL
  have h2L_ne : (2 : F) * L ≠ 0 := ne_of_gt h2L
  have hRcs : (0 : F) < R_c + s := add_pos hRc hs
  have hRcs_ne : R_c + s ≠ 0 := ne_of_gt hRcs
  have h_denom_ne : (2 : F) * L * (R_c + s) ≠ 0 := mul_ne_zero h2L_ne hRcs_ne
  have h_eq : (R_c - s) / (2 * L) = m133_zenoDarkDecayRate L R_EP R_c s := by
    unfold m133_zenoDarkDecayRate
    apply eq_of_mul_right_cancel h_denom_ne
    rw [div_mul_cancel _ h_denom_ne,
        ← mul_assoc ((R_c - s) / (2 * L)) (2 * L) (R_c + s),
        div_mul_cancel _ h2L_ne,
        ← m133_sq_sub_sq R_c s, h_rad, sub_eq_add_neg (sq R_c), neg_sub,
        add_comm (sq R_c) (sq R_EP - sq R_c), sub_add_cancel]
  have h_pos : (0 : F) < m133_zenoDarkDecayRate L R_EP R_c s := by
    unfold m133_zenoDarkDecayRate
    exact div_pos (sq_pos_of_ne_zero (ne_of_gt hEP)) (OrderedField.mul_pos h2L hRcs)
  have h_trace : ((R_c + s) / (2 * L)) + ((R_c - s) / (2 * L)) = R_c / L := by
    apply eq_of_mul_right_cancel h2L_ne
    rw [add_mul, div_mul_cancel _ h2L_ne, div_mul_cancel _ h2L_ne]
    have h_sum : (R_c + s) + (R_c - s) = (2 : F) * R_c := by
      rw [sub_eq_add_neg R_c s, add_add_add_comm, add_neg_cancel, add_zero, m133_two_mul]
    rw [h_sum, mul_comm (2 : F) L, ← mul_assoc (R_c / L) L 2,
        div_mul_cancel _ hL_ne, mul_comm R_c 2]
  exact ⟨h_eq, h_pos, h_trace⟩

/-- **Theorem 133.12 (`invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity`)**:
    **THE OHMIC ZENO INVERSE-DISSIPATION PARADOX THEOREM**:
    For ANY two shared coupling resistances `R_EP < R_c1 < R_c2` above the Anti-`PT` Exceptional
    Point (`s1^2 = R_c1^2 - R_EP^2`, `s2^2 = R_c2^2 - R_EP^2`, `s1, s2 > 0`),
    **INCREASING the Ohmic resistance from `R_c1` to `R_c2` STRICTLY DECREASES the dark-mode
    decay rate (`Γ_dark(R_c2) < Γ_dark(R_c1)`) AND STRICTLY INCREASES `Q_dark`!** -/
theorem invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity
    {ω0 L R_EP R_c1 R_c2 s1 s2 : F}
    (hω0 : (0 : F) < ω0) (hL : (0 : F) < L) (hEP : (0 : F) < R_EP)
    (hEP1 : R_EP < R_c1) (h12 : R_c1 < R_c2)
    (hs1 : (0 : F) < s1) (hs2 : (0 : F) < s2)
    (hrad1 : sq s1 = sq R_c1 - sq R_EP) (hrad2 : sq s2 = sq R_c2 - sq R_EP) :
    m133_zenoDarkDecayRate L R_EP R_c2 s2 < m133_zenoDarkDecayRate L R_EP R_c1 s1 ∧
    m133_zenoDarkQualityFactor ω0 L R_EP R_c1 s1 < m133_zenoDarkQualityFactor ω0 L R_EP R_c2 s2 := by
  have hRc1 : (0 : F) < R_c1 := OrderedField.lt_trans hEP hEP1
  have hRc2 : (0 : F) < R_c2 := OrderedField.lt_trans hRc1 h12
  have hs12 : s1 < s2 := by
    apply m133_sub_pos_iff_lt.mp
    have h_sq_diff : (s2 - s1) * (s2 + s1) = (R_c2 - R_c1) * (R_c2 + R_c1) := by
      rw [← m133_sq_sub_sq s2 s1, ← m133_sq_sub_sq R_c2 R_c1, hrad2, hrad1]
      exact sub_add_sub_cancel (sq R_c2) (sq R_EP) (sq R_c1) |> fun h => by
        rw [sub_eq_add_neg (sq R_c2 - sq R_EP), neg_sub, h]
    have h_prod_pos : (0 : F) < (s2 - s1) * (s2 + s1) := by
      rw [h_sq_diff]
      exact OrderedField.mul_pos (m133_sub_pos_iff_lt.mpr h12) (add_pos hRc2 hRc1)
    have h_sum_s_pos : (0 : F) < s2 + s1 := add_pos hs2 hs1
    have h_sum_ne : s2 + s1 ≠ 0 := ne_of_gt h_sum_s_pos
    have h_quot : s2 - s1 = ((s2 - s1) * (s2 + s1)) / (s2 + s1) :=
      (mul_div_cancel_right (s2 - s1) h_sum_ne).symm
    rw [h_quot]
    exact div_pos h_prod_pos h_sum_s_pos
  have h_sum_lt : R_c1 + s1 < R_c2 + s2 := m133_add_lt_add h12 hs12
  have h2L : (0 : F) < 2 * L := OrderedField.mul_pos two_pos hL
  have hd1_pos : (0 : F) < 2 * L * (R_c1 + s1) :=
    OrderedField.mul_pos h2L (add_pos hRc1 hs1)
  have hd_lt : 2 * L * (R_c1 + s1) < 2 * L * (R_c2 + s2) := by
    apply m133_sub_pos_iff_lt.mp
    rw [← mul_sub]
    exact OrderedField.mul_pos h2L (m133_sub_pos_iff_lt.mpr h_sum_lt)
  have h_decay_lt :
      m133_zenoDarkDecayRate L R_EP R_c2 s2 < m133_zenoDarkDecayRate L R_EP R_c1 s1 := by
    unfold m133_zenoDarkDecayRate
    exact m133_div_lt_div_of_pos_denom hd1_pos hd_lt (sq_pos_of_ne_zero (ne_of_gt hEP))
  have h_q_lt :
      m133_zenoDarkQualityFactor ω0 L R_EP R_c1 s1 < m133_zenoDarkQualityFactor ω0 L R_EP R_c2 s2 := by
    unfold m133_zenoDarkQualityFactor
    apply m133_sub_pos_iff_lt.mp
    have hEP_sq : (0 : F) < sq R_EP := sq_pos_of_ne_zero (ne_of_gt hEP)
    have hEP_sq_ne : sq R_EP ≠ 0 := ne_of_gt hEP_sq
    have h_qdiff :
        (ω0 * L * (R_c2 + s2)) / sq R_EP - (ω0 * L * (R_c1 + s1)) / sq R_EP =
          ((ω0 * L) * ((R_c2 + s2) - (R_c1 + s1))) / sq R_EP := by
      apply eq_of_mul_right_cancel hEP_sq_ne
      rw [sub_mul, div_mul_cancel _ hEP_sq_ne, div_mul_cancel _ hEP_sq_ne,
          div_mul_cancel _ hEP_sq_ne, mul_sub]
    rw [h_qdiff]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hω0 hL)
      (m133_sub_pos_iff_lt.mpr h_sum_lt)) hEP_sq
  exact ⟨h_decay_lt, h_q_lt⟩

/-- **Theorem 133.13 (`invented_m133_ohmic_zeno_asymptotic_series_loop_frequency_locking`)**:
    In the strong Ohmic Zeno limit (`i1 + i2 = 0`), two detuned tanks with distinct bare squared
    frequencies `ω1^2 = 1/(L1 * C1) < ω2^2 = 1/(L2 * C2)` synchronize to a single merged
    series-loop squared eigenfrequency `ω_Zeno^2 = (C1 + C2) / ((L1 + L2) * (C1 * C2))` lying
    strictly between `ω1^2` and `ω2^2`! -/
theorem invented_m133_ohmic_zeno_asymptotic_series_loop_frequency_locking
    {L1 C1 L2 C2 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_detuned : 1 / (L1 * C1) < 1 / (L2 * C2)) :
    1 / (L1 * C1) < (C1 + C2) / ((L1 + L2) * (C1 * C2)) ∧
    (C1 + C2) / ((L1 + L2) * (C1 * C2)) < 1 / (L2 * C2) := by
  have hLC1 : (0 : F) < L1 * C1 := OrderedField.mul_pos hL1 hC1
  have hLC2 : (0 : F) < L2 * C2 := OrderedField.mul_pos hL2 hC2
  have hL12 : (0 : F) < L1 + L2 := add_pos hL1 hL2
  have hC12 : (0 : F) < C1 * C2 := OrderedField.mul_pos hC1 hC2
  have hLC1_ne : L1 * C1 ≠ 0 := ne_of_gt hLC1
  have hLC2_ne : L2 * C2 ≠ 0 := ne_of_gt hLC2
  have hD : (0 : F) < (L1 + L2) * (C1 * C2) := OrderedField.mul_pos hL12 hC12
  have hD_ne : (L1 + L2) * (C1 * C2) ≠ 0 := ne_of_gt hD
  have h_LC_diff : (0 : F) < L1 * C1 - L2 * C2 := by
    have h_pos := m133_sub_pos_iff_lt.mpr h_detuned
    have h_id : 1 / (L2 * C2) - 1 / (L1 * C1) = (L1 * C1 - L2 * C2) / ((L2 * C2) * (L1 * C1)) := by
      have hp_ne : (L2 * C2) * (L1 * C1) ≠ 0 := mul_ne_zero hLC2_ne hLC1_ne
      apply eq_of_mul_right_cancel hp_ne
      rw [div_mul_cancel _ hp_ne, sub_mul,
          ← mul_assoc (1 / (L2 * C2)) (L2 * C2) (L1 * C1), div_mul_cancel _ hLC2_ne, one_mul,
          mul_comm (L2 * C2) (L1 * C1), ← mul_assoc (1 / (L1 * C1)) (L1 * C1) (L2 * C2),
          div_mul_cancel _ hLC1_ne, one_mul]
    rw [h_id] at h_pos
    have h_mul := OrderedField.mul_pos h_pos (OrderedField.mul_pos hLC2 hLC1)
    rw [div_mul_cancel _ (mul_ne_zero hLC2_ne hLC1_ne)] at h_mul
    exact h_mul
  refine ⟨?_, ?_⟩
  · apply m133_sub_pos_iff_lt.mp
    have h_diff1 :
        (C1 + C2) / ((L1 + L2) * (C1 * C2)) - 1 / (L1 * C1) =
          (C1 * (L1 * C1 - L2 * C2)) / ((L1 * C1) * ((L1 + L2) * (C1 * C2))) := by
      have hp_ne : (L1 * C1) * ((L1 + L2) * (C1 * C2)) ≠ 0 := mul_ne_zero hLC1_ne hD_ne
      apply eq_of_mul_right_cancel hp_ne
      rw [div_mul_cancel _ hp_ne, sub_mul,
          mul_comm (L1 * C1) ((L1 + L2) * (C1 * C2)),
          ← mul_assoc ((C1 + C2) / ((L1 + L2) * (C1 * C2))) ((L1 + L2) * (C1 * C2)) (L1 * C1),
          div_mul_cancel _ hD_ne,
          mul_comm ((L1 + L2) * (C1 * C2)) (L1 * C1),
          ← mul_assoc (1 / (L1 * C1)) (L1 * C1) ((L1 + L2) * (C1 * C2)),
          div_mul_cancel _ hLC1_ne, one_mul]
      rw [add_mul C1 C2 (L1 * C1), add_mul L1 L2 (C1 * C2)]
      have t_mid : C2 * (L1 * C1) = L1 * (C1 * C2) := by
        rw [← mul_assoc C2 L1 C1, mul_comm C2 L1, mul_assoc L1 C2 C1, mul_comm C2 C1]
      have t_end : L2 * (C1 * C2) = C1 * (L2 * C2) := by
        rw [← mul_assoc L2 C1 C2, mul_comm L2 C1, mul_assoc C1 L2 C2]
      rw [t_mid, t_end, mul_sub C1 (L1 * C1) (L2 * C2)]
      calc (C1 * (L1 * C1) + L1 * (C1 * C2)) - (L1 * (C1 * C2) + C1 * (L2 * C2))
        _ = ((C1 * (L1 * C1) + L1 * (C1 * C2)) - L1 * (C1 * C2)) - C1 * (L2 * C2) := by
            rw [sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = C1 * (L1 * C1) - C1 * (L2 * C2) := by rw [add_sub_cancel]
    rw [h_diff1]
    exact div_pos (OrderedField.mul_pos hC1 h_LC_diff) (OrderedField.mul_pos hLC1 hD)
  · apply m133_sub_pos_iff_lt.mp
    have h_diff2 :
        1 / (L2 * C2) - (C1 + C2) / ((L1 + L2) * (C1 * C2)) =
          (C2 * (L1 * C1 - L2 * C2)) / ((L2 * C2) * ((L1 + L2) * (C1 * C2))) := by
      have hp_ne : (L2 * C2) * ((L1 + L2) * (C1 * C2)) ≠ 0 := mul_ne_zero hLC2_ne hD_ne
      apply eq_of_mul_right_cancel hp_ne
      rw [div_mul_cancel _ hp_ne, sub_mul,
          ← mul_assoc (1 / (L2 * C2)) (L2 * C2) ((L1 + L2) * (C1 * C2)),
          div_mul_cancel _ hLC2_ne, one_mul,
          mul_comm (L2 * C2) ((L1 + L2) * (C1 * C2)),
          ← mul_assoc ((C1 + C2) / ((L1 + L2) * (C1 * C2))) ((L1 + L2) * (C1 * C2)) (L2 * C2),
          div_mul_cancel _ hD_ne]
      rw [add_mul L1 L2 (C1 * C2), add_mul C1 C2 (L2 * C2)]
      have t_1 : L1 * (C1 * C2) = C2 * (L1 * C1) := by
        rw [← mul_assoc L1 C1 C2, mul_comm (L1 * C1) C2]
      have t_2 : L2 * (C1 * C2) = C1 * (L2 * C2) := by
        rw [← mul_assoc L2 C1 C2, mul_comm L2 C1, mul_assoc C1 L2 C2]
      rw [t_1, t_2, mul_sub C2 (L1 * C1) (L2 * C2),
          add_comm (C1 * (L2 * C2)) (C2 * (L2 * C2)),
          add_comm (C2 * (L1 * C1)) (C1 * (L2 * C2))]
      calc (C1 * (L2 * C2) + C2 * (L1 * C1)) - (C2 * (L2 * C2) + C1 * (L2 * C2))
        _ = ((C2 * (L1 * C1) + C1 * (L2 * C2)) - C1 * (L2 * C2)) - C2 * (L2 * C2) := by
            rw [add_comm (C1 * (L2 * C2)) (C2 * (L1 * C1)),
                add_comm (C2 * (L2 * C2)) (C1 * (L2 * C2)),
                sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = C2 * (L1 * C1) - C2 * (L2 * C2) := by rw [add_sub_cancel]
    rw [h_diff2]
    exact div_pos (OrderedField.mul_pos hC2 h_LC_diff) (OrderedField.mul_pos hLC2 hD)

/-- **Theorem 133.14 (`invented_m133_ohmic_zeno_clamped_port_power_one_over_rc_suppression`)**:
    For any non-zero clamped Zeno port voltage `v_port ≠ 0`, Ohmic power loss
    `P_diss(R_c) = v_port^2 / R_c` strictly decreases as `R_c` increases (`0 < R_c1 < R_c2`). -/
theorem invented_m133_ohmic_zeno_clamped_port_power_one_over_rc_suppression
    {v_port R_c1 R_c2 : F}
    (hv : v_port ≠ 0) (hRc1 : (0 : F) < R_c1) (h12 : R_c1 < R_c2) :
    sq v_port / R_c2 < sq v_port / R_c1 :=
  m133_div_lt_div_of_pos_denom hRc1 h12 (sq_pos_of_ne_zero hv)

/-! ### Section 133.4: Pillar III — Quasi-BIC Fano-EIT Scattering Transparency, Exact BIC Invisibility & Inverse-Square `Q ∝ δ⁻²` Divergence -/

/-- Power reflection coefficient `|S_11|^2` of a lossless shunt susceptance `B_sh` across a
    matched `2`-port transmission bus of port conductance `G0 > 0`. -/
def m133_shuntReflectionPower (G0 B_sh : F) : F :=
  sq B_sh / (4 * sq G0 + sq B_sh)

/-- Power transmission coefficient `|S_21|^2` of a lossless shunt susceptance `B_sh` across a
    matched `2`-port transmission bus of port conductance `G0 > 0`. -/
def m133_shuntTransmissionPower (G0 B_sh : F) : F :=
  (4 * sq G0) / (4 * sq G0 + sq B_sh)

/-- Quasi-BIC Fano-EIT quality factor `Q_Fano(ω0, Γ0, δ) = ω0 / (Γ0 * δ^2)`. -/
def m133_quasiBicQualityFactor (ω0 Γ0 δ : F) : F :=
  ω0 / (Γ0 * sq δ)

/-- **Theorem 133.15 (`invented_m133_two_port_shunt_admittance_unitary_power_conservation`)**:
    For any matched `2`-port bus (`G0 > 0`) loaded by arbitrary lossless shunt susceptance `B_sh`,
    scattering power unitarity `|S_11|^2 + |S_21|^2 = 1` holds identically! -/
theorem invented_m133_two_port_shunt_admittance_unitary_power_conservation
    {G0 : F} (hG0 : (0 : F) < G0) (B_sh : F) :
    m133_shuntReflectionPower G0 B_sh + m133_shuntTransmissionPower G0 B_sh = 1 := by
  unfold m133_shuntReflectionPower m133_shuntTransmissionPower
  have hD_pos : (0 : F) < 4 * sq G0 + sq B_sh :=
    add_pos_of_pos_of_nonneg
      (OrderedField.mul_pos four_pos (sq_pos_of_ne_zero (ne_of_gt hG0)))
      (sq_nonneg B_sh)
  have hD_ne : (4 : F) * sq G0 + sq B_sh ≠ 0 := ne_of_gt hD_pos
  apply eq_of_mul_right_cancel hD_ne
  rw [add_mul, div_mul_cancel _ hD_ne, div_mul_cancel _ hD_ne, one_mul, add_comm]

/-- **Theorem 133.16 (`invented_m133_exact_bic_two_port_scattering_invisibility_reduction`)**:
    At exact resonance coalescence (`X2 = (L2 / L1) * X1`, `δ = 0`), two parallel shunt reactances
    collapse identically to a single effective bright susceptance
    `-1/X1 + (-1/X2) = -((L1 + L2) / L2) / X1`, rendering the antisymmetric BIC eigenmode `100%`
    invisible to `2`-port NanoVNA `S_11` and `S_21` measurements! -/
theorem invented_m133_exact_bic_two_port_scattering_invisibility_reduction
    {L1 L2 X1 : F}
    (hL1 : (0 : F) < L1) (hL2 : (0 : F) < L2) (hX1 : X1 ≠ 0) :
    let X2 := (L2 / L1) * X1
    (-(1 / X1)) + (-(1 / X2)) = -(((L1 + L2) / L2) / X1) := by
  have hL1_ne : L1 ≠ 0 := ne_of_gt hL1
  have hL2_ne : L2 ≠ 0 := ne_of_gt hL2
  have hL21_ne : L2 / L1 ≠ 0 := ne_of_gt (div_pos hL2 hL1)
  have hX2_ne : (L2 / L1) * X1 ≠ 0 := mul_ne_zero hL21_ne hX1
  show (-(1 / X1)) + (-(1 / ((L2 / L1) * X1))) = -(((L1 + L2) / L2) / X1)
  rw [← neg_add]
  have hD_ne : (L2 * X1) ≠ 0 := mul_ne_zero hL2_ne hX1
  have h_pos_eq : (1 / X1) + (1 / ((L2 / L1) * X1)) = ((L1 + L2) / L2) / X1 := by
    apply eq_of_mul_right_cancel hD_ne
    rw [add_mul]
    have t1 : (1 / X1) * (L2 * X1) = L2 := by
      rw [mul_comm L2 X1, ← mul_assoc, div_mul_cancel _ hX1, one_mul]
    have t2 : (1 / ((L2 / L1) * X1)) * (L2 * X1) = L1 := by
      apply eq_of_mul_right_cancel hL21_ne
      have p : ((1 / ((L2 / L1) * X1)) * (L2 * X1)) * (L2 / L1) = L2 := by
        calc ((1 / ((L2 / L1) * X1)) * (L2 * X1)) * (L2 / L1)
          _ = ((1 / ((L2 / L1) * X1)) * ((L2 / L1) * X1)) * L2 := by
              rw [mul_assoc (1 / ((L2 / L1) * X1)) (L2 * X1) (L2 / L1),
                  mul_comm (L2 * X1) (L2 / L1),
                  ← mul_assoc (L2 / L1) L2 X1, mul_comm (L2 / L1) L2,
                  mul_assoc L2 (L2 / L1) X1, mul_comm L2 ((L2 / L1) * X1),
                  ← mul_assoc (1 / ((L2 / L1) * X1)) ((L2 / L1) * X1) L2]
          _ = L2 := by rw [div_mul_cancel _ hX2_ne, one_mul]
      rw [p, mul_comm L1 (L2 / L1), div_mul_cancel _ hL1_ne]
    have t3 : (((L1 + L2) / L2) / X1) * (L2 * X1) = L1 + L2 := by
      rw [mul_comm L2 X1, ← mul_assoc, div_mul_cancel _ hX1, div_mul_cancel _ hL2_ne]
    rw [t1, t2, t3, add_comm L2 L1]
  rw [h_pos_eq]

/-- **Theorem 133.17 (`invented_m133_quasi_bic_fano_eit_zero_to_unity_transmission_swing`)**:
    **Fano-EIT `0 → 1` Full-Contrast Transparency Theorem**:
    Between two detuned series-LC shunt traps (`X1(ω), X2(ω)`), at the Fano-EIT antisymmetric
    reactance cancellation frequency `X1 + X2 = 0` (`X1 ≠ 0`), total shunt susceptance
    `B_sh = -1/X1 - 1/X2` vanishes identically (`B_sh = 0`), yielding **exact `100%` unity
    transmission (`|S_21|^2 = 1`) and zero reflection (`|S_11|^2 = 0`)**! -/
theorem invented_m133_quasi_bic_fano_eit_zero_to_unity_transmission_swing
    {G0 X1 X2 : F}
    (hG0 : (0 : F) < G0) (hX1 : X1 ≠ 0) (h_cancel : X1 + X2 = 0) :
    let B_sh := (-(1 / X1)) + (-(1 / X2))
    B_sh = 0 ∧
    m133_shuntTransmissionPower G0 B_sh = 1 ∧
    m133_shuntReflectionPower G0 B_sh = 0 := by
  have hX2_eq : X2 = -X1 := eq_neg_of_add_eq_zero h_cancel
  have hB0 : (-(1 / X1)) + (-(1 / X2)) = 0 := by
    rw [hX2_eq]
    have h_inv_neg : 1 / (-X1) = -(1 / X1) := by
      have h_nx_ne : -X1 ≠ 0 := by
        intro h0
        exact hX1 (eq_zero_of_neg_eq_zero h0)
      apply eq_of_mul_right_cancel h_nx_ne
      rw [div_mul_cancel _ h_nx_ne, neg_mul_neg, div_mul_cancel _ hX1]
    rw [h_inv_neg, neg_neg, neg_add_cancel]
  have h4G_ne : (4 : F) * sq G0 ≠ 0 :=
    ne_of_gt (OrderedField.mul_pos four_pos (sq_pos_of_ne_zero (ne_of_gt hG0)))
  have hS21 : m133_shuntTransmissionPower G0 ((-(1 / X1)) + (-(1 / X2))) = 1 := by
    rw [hB0]
    unfold m133_shuntTransmissionPower sq
    rw [mul_zero, add_zero]
    unfold sq at h4G_ne
    apply eq_of_mul_right_cancel h4G_ne
    rw [div_mul_cancel _ h4G_ne, one_mul]
  have hS11 : m133_shuntReflectionPower G0 ((-(1 / X1)) + (-(1 / X2))) = 0 := by
    rw [hB0]
    unfold m133_shuntReflectionPower sq
    rw [mul_zero, div_eq_mul_inv, zero_mul]
  exact ⟨hB0, hS21, hS11⟩

/-- **Theorem 133.18 (`invented_m133_quasi_bic_inverse_square_q_divergence_and_quadruple_halving_law`)**:
    **Quasi-BIC Inverse-Square `Q ∝ δ⁻²` Divergence & Exact `4×` Halving Theorem**:
    For symmetry-breaking parameters `0 < δ1 < δ2` (`ω0, Γ0 > 0`), `Q_Fano(δ2) < Q_Fano(δ1)`,
    and halving asymmetry `δ ↦ δ / 2` (`δ ≠ 0`) multiplies the quality factor by **exactly `4`**:
    `Q_Fano(ω0, Γ0, δ / 2) = 4 * Q_Fano(ω0, Γ0, δ)`! -/
theorem invented_m133_quasi_bic_inverse_square_q_divergence_and_quadruple_halving_law
    {ω0 Γ0 δ1 δ2 δ : F}
    (hω0 : (0 : F) < ω0) (hΓ0 : (0 : F) < Γ0)
    (hδ1 : (0 : F) < δ1) (h12 : δ1 < δ2) (hδ_ne : δ ≠ 0) :
    m133_quasiBicQualityFactor ω0 Γ0 δ2 < m133_quasiBicQualityFactor ω0 Γ0 δ1 ∧
    m133_quasiBicQualityFactor ω0 Γ0 (δ / 2) = 4 * m133_quasiBicQualityFactor ω0 Γ0 δ := by
  unfold m133_quasiBicQualityFactor
  have h_sq_lt : sq δ1 < sq δ2 := m133_mul_lt_mul_of_pos hδ1 h12 hδ1 h12
  have hd1_pos : (0 : F) < Γ0 * sq δ1 :=
    OrderedField.mul_pos hΓ0 (sq_pos_of_ne_zero (ne_of_gt hδ1))
  have hd_lt : Γ0 * sq δ1 < Γ0 * sq δ2 := by
    apply m133_sub_pos_iff_lt.mp
    rw [← mul_sub]
    exact OrderedField.mul_pos hΓ0 (m133_sub_pos_iff_lt.mpr h_sq_lt)
  have h_mono := m133_div_lt_div_of_pos_denom hd1_pos hd_lt hω0
  have hΓδ_ne : Γ0 * sq δ ≠ 0 :=
    mul_ne_zero (ne_of_gt hΓ0) (ne_of_gt (sq_pos_of_ne_zero hδ_ne))
  have h4_ne : (4 : F) ≠ 0 := ne_of_gt four_pos
  have h_22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * 2 = (1 + 1) + (1 + 1)
    rw [add_mul, one_mul]
    rfl
  have h_sq_half : sq (δ / 2) = sq δ / 4 := by
    apply eq_of_mul_right_cancel h4_ne
    rw [div_mul_cancel _ h4_ne, ← h_22]
    unfold sq
    rw [mul_mul_mul_comm (δ / 2) (δ / 2) 2 2, div_mul_cancel _ two_ne_zero]
  have h_quad : ω0 / (Γ0 * sq (δ / 2)) = 4 * (ω0 / (Γ0 * sq δ)) := by
    rw [h_sq_half]
    have hd_half_ne : Γ0 * (sq δ / 4) ≠ 0 :=
      mul_ne_zero (ne_of_gt hΓ0) (ne_of_gt (div_pos (sq_pos_of_ne_zero hδ_ne) four_pos))
    apply eq_of_mul_right_cancel hd_half_ne
    rw [div_mul_cancel _ hd_half_ne]
    have h_cancel4 : (4 : F) * (Γ0 * (sq δ / 4)) = Γ0 * sq δ := by
      rw [mul_comm (4 : F) (Γ0 * (sq δ / 4)),
          mul_assoc Γ0 (sq δ / 4) 4, div_mul_cancel _ h4_ne]
    rw [mul_assoc (4 : F) (ω0 / (Γ0 * sq δ)) (Γ0 * (sq δ / 4)),
        mul_comm (ω0 / (Γ0 * sq δ)) (Γ0 * (sq δ / 4)),
        ← mul_assoc (4 : F) (Γ0 * (sq δ / 4)) (ω0 / (Γ0 * sq δ)),
        h_cancel4, mul_comm (Γ0 * sq δ), div_mul_cancel _ hΓδ_ne]
  exact ⟨h_mono, h_quad⟩

/-! ### Section 133.5: Pillar IV — Causal Negative-Group-Delay (`τ_g < 0`) Pulse-Peak Advancement, Step-Front Causality, Passive Gain-Advance No-Go & Active Op-Amp Restoration -/

/-- Recursive causal discrete-time MNA filter state `x_{k+1} = α x_k + β u_k` starting from rest `x_0 = 0`. -/
def m133_causalState (α β : F) (u : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => α * m133_causalState α β u k + β * u k

/-- Causal discrete-time filter output `y_k = γ x_k + η u_k` (including negative-group-delay lead filters!). -/
def m133_causalOutput (α β γ η : F) (u : Nat → F) (k : Nat) : F :=
  γ * m133_causalState α β u k + η * u k

/-- **Theorem 133.19 (`invented_m133_discrete_causal_step_front_zero_precursor_theorem`)**:
    **Strict Step-Front / Einstein Zero-Precursor Causality Theorem**:
    For ANY discrete causal MNA filter (even one exhibiting arbitrarily large negative group delay
    `τ_g < 0` on smooth envelopes!), if the input signal front has not yet arrived (`u k = 0` for
    all `k < K0`), then both internal state and output voltage vanish identically (`x k = 0` and
    `y k = 0`) for all `k < K0`! -/
theorem invented_m133_discrete_causal_step_front_zero_precursor_theorem
    (α β γ η : F) (u : Nat → F) (K0 : Nat)
    (h_silent : ∀ k : Nat, k < K0 → u k = 0) :
    ∀ k : Nat, k < K0 →
      m133_causalState α β u k = 0 ∧ m133_causalOutput α β γ η u k = 0 := by
  have h_state : ∀ k : Nat, k ≤ K0 → m133_causalState α β u k = 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        have hm_lt : m < K0 := hm
        have hm_le : m ≤ K0 := le_of_succ_le hm
        unfold m133_causalState
        rw [ih hm_le, h_silent m hm_lt, mul_zero, mul_zero, add_zero]
  intro k hk_lt
  have hk_le : k ≤ K0 := le_of_succ_le hk_lt
  have hx0 := h_state k hk_le
  refine ⟨hx0, ?_⟩
  unfold m133_causalOutput
  rw [hx0, h_silent k hk_lt, mul_zero, mul_zero, add_zero]

/-- Low-frequency DC gain `H_pas(0) = R2 / (R1 + R2)` of a passive RC lead-lag network
    (series `R1 || C1`, shunt `R2`). -/
def m133_passiveLeadDcGain (R1 R2 : F) : F :=
  R2 / (R1 + R2)

/-- Low-frequency group delay `τ_g,pas(0) = τ_p - τ_z` of the passive RC lead-lag network, where
    `τ_z = R1 * C1` and `τ_p = (R1 * R2 / (R1 + R2)) * C1`. -/
def m133_passiveLeadGroupDelay (R1 R2 C1 : F) : F :=
  ((R1 * R2) / (R1 + R2)) * C1 - R1 * C1

/-- **Theorem 133.20 (`invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo`)**:
    **THE PASSIVE NEGATIVE-GROUP-DELAY GAIN-ADVANCE NO-GO THEOREM**:
    In any passive RC lead-lag divider (`R1, R2, C1 > 0`, `τ_p = (R1 * R2 / (R1 + R2)) * C1`):
    1. Low-frequency group delay is **strictly negative**: `τ_g,pas(0) = -(R1^2 * C1) / (R1 + R2) < 0`;
    2. Passband DC gain is **strictly attenuated**: `0 < H_0 < 1` (unity gain is impossible!);
    3. They satisfy the exact **Universal Passive Gain-Advance Product Identity**:
       `H_0 * (-τ_g,pas(0)) = τ_p * (1 - H_0)`. -/
theorem invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo
    {R1 R2 C1 : F}
    (hR1 : (0 : F) < R1) (hR2 : (0 : F) < R2) (hC1 : (0 : F) < C1) :
    let H0 := m133_passiveLeadDcGain R1 R2
    let τg := m133_passiveLeadGroupDelay R1 R2 C1
    let τp := ((R1 * R2) / (R1 + R2)) * C1
    τg = -((sq R1 * C1) / (R1 + R2)) ∧
    τg < 0 ∧
    ((0 : F) < H0 ∧ H0 < 1) ∧
    H0 * (-τg) = τp * (1 - H0) := by
  have hR12 : (0 : F) < R1 + R2 := add_pos hR1 hR2
  have hR12_ne : R1 + R2 ≠ 0 := ne_of_gt hR12
  have h_tg_eq :
      m133_passiveLeadGroupDelay R1 R2 C1 = -((sq R1 * C1) / (R1 + R2)) := by
    unfold m133_passiveLeadGroupDelay
    apply eq_of_mul_right_cancel hR12_ne
    rw [sub_mul, neg_mul, div_mul_cancel _ hR12_ne]
    have t1 : (((R1 * R2) / (R1 + R2)) * C1) * (R1 + R2) = (R1 * R2) * C1 := by
      rw [mul_assoc ((R1 * R2) / (R1 + R2)) C1 (R1 + R2),
          mul_comm C1 (R1 + R2),
          ← mul_assoc ((R1 * R2) / (R1 + R2)) (R1 + R2) C1,
          div_mul_cancel _ hR12_ne]
    have t2 : (R1 * C1) * (R1 + R2) = (sq R1 * C1) + ((R1 * R2) * C1) := by
      unfold sq
      rw [mul_comm R1 C1, mul_assoc C1 R1 (R1 + R2), mul_add R1 R1 R2,
          mul_add C1 (R1 * R1) (R1 * R2),
          mul_comm C1 (R1 * R1), mul_comm C1 (R1 * R2)]
    rw [t1, t2, sub_eq_add_neg ((R1 * R2) * C1), neg_add,
        add_comm (-(sq R1 * C1)) (-((R1 * R2) * C1)),
        ← add_assoc ((R1 * R2) * C1) (-((R1 * R2) * C1)),
        add_neg_cancel, zero_add]
  have h_tg_neg : m133_passiveLeadGroupDelay R1 R2 C1 < 0 := by
    rw [h_tg_eq]
    apply m133_sub_pos_iff_lt.mp
    rw [sub_eq_add_neg 0, zero_add, neg_neg]
    exact div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hR1)) hC1) hR12
  have h_H0_pos : (0 : F) < m133_passiveLeadDcGain R1 R2 :=
    div_pos hR2 hR12
  have h_H0_lt1 : m133_passiveLeadDcGain R1 R2 < 1 := by
    unfold m133_passiveLeadDcGain
    apply m133_sub_pos_iff_lt.mp
    have h1_sub : 1 - R2 / (R1 + R2) = R1 / (R1 + R2) := by
      apply eq_of_mul_right_cancel hR12_ne
      rw [sub_mul, one_mul, div_mul_cancel _ hR12_ne, div_mul_cancel _ hR12_ne, add_sub_cancel]
    rw [h1_sub]
    exact div_pos hR1 hR12
  have h_tradeoff :
      m133_passiveLeadDcGain R1 R2 * (-m133_passiveLeadGroupDelay R1 R2 C1) =
        (((R1 * R2) / (R1 + R2)) * C1) * (1 - m133_passiveLeadDcGain R1 R2) := by
    rw [h_tg_eq, neg_neg]
    unfold m133_passiveLeadDcGain
    have h1_sub : 1 - R2 / (R1 + R2) = R1 / (R1 + R2) := by
      apply eq_of_mul_right_cancel hR12_ne
      rw [sub_mul, one_mul, div_mul_cancel _ hR12_ne, div_mul_cancel _ hR12_ne, add_sub_cancel]
    rw [h1_sub]
    have hD2_ne : (R1 + R2) * (R1 + R2) ≠ 0 := mul_ne_zero hR12_ne hR12_ne
    apply eq_of_mul_right_cancel hD2_ne
    have lhs_m :
        ((R2 / (R1 + R2)) * ((sq R1 * C1) / (R1 + R2))) * ((R1 + R2) * (R1 + R2)) =
          R2 * (sq R1 * C1) := by
      rw [mul_mul_mul_comm (R2 / (R1 + R2)) ((sq R1 * C1) / (R1 + R2)) (R1 + R2) (R1 + R2),
          div_mul_cancel _ hR12_ne, div_mul_cancel _ hR12_ne]
    have rhs_m :
        ((((R1 * R2) / (R1 + R2)) * C1) * (R1 / (R1 + R2))) * ((R1 + R2) * (R1 + R2)) =
          R2 * (sq R1 * C1) := by
      rw [mul_mul_mul_comm (((R1 * R2) / (R1 + R2)) * C1) (R1 / (R1 + R2)) (R1 + R2) (R1 + R2),
          div_mul_cancel _ hR12_ne,
          mul_assoc ((R1 * R2) / (R1 + R2)) C1 (R1 + R2),
          mul_comm C1 (R1 + R2),
          ← mul_assoc ((R1 * R2) / (R1 + R2)) (R1 + R2) C1,
          div_mul_cancel _ hR12_ne]
      unfold sq
      rw [mul_comm R1 R2, mul_assoc R2 R1 C1, mul_assoc R2 (R1 * C1) R1,
          mul_comm (R1 * C1) R1, ← mul_assoc R1 R1 C1]
    rw [lhs_m, rhs_m]
  exact ⟨h_tg_eq, h_tg_neg, ⟨h_H0_pos, h_H0_lt1⟩, h_tradeoff⟩

/-- DC passband gain of the active non-inverting op-amp NGD stage `H(s) = (1 + s*(Rf+Rg)*Cg)/(1 + s*Rg*Cg)`. -/
def m133_activeOpAmpNgdDcGain : F := 1

/-- Low-frequency group delay `τ_g,act(0) = τ_p - τ_z = Rg*Cg - (Rf + Rg)*Cg` of a single active
    non-inverting op-amp NGD stage (`TL072` hardware topology). -/
def m133_activeOpAmpNgdStageGroupDelay (Rf Rg Cg : F) : F :=
  Rg * Cg - (Rf + Rg) * Cg

/-- `N`-stage cascaded active op-amp DC gain (`1^N = 1`) and total group delay (`∑ τ_g`). -/
def m133_activeCascadedGain : Nat → F
  | 0 => 1
  | k + 1 => m133_activeCascadedGain k * m133_activeOpAmpNgdDcGain

def m133_activeCascadedGroupDelay (Rf Rg Cg : F) (N : Nat) : F :=
  finSum N (fun _ => m133_activeOpAmpNgdStageGroupDelay Rf Rg Cg)

/-- **Theorem 133.21 (`invented_m133_active_opamp_unity_gain_negative_group_delay_theorem`)**:
    **Shattering the Passive Gain-Advance Barrier via Active Nullor/Op-Amp Feedback**:
    In a non-inverting op-amp impedance-ratio stage (`Rf, Rg, Cg > 0`):
    1. Single-stage group delay equals `-Rf * Cg < 0` independently of `Rg`, at exact unity DC gain `1`;
    2. Cascading `N + 1` buffered stages preserves **exact unity passband gain `H_{N+1}(0) = 1`**
       while achieving strictly negative additive group delay `τ_{g,N+1}(0) < 0`! -/
theorem invented_m133_active_opamp_unity_gain_negative_group_delay_theorem
    {Rf Rg Cg : F}
    (hRf : (0 : F) < Rf) (hCg : (0 : F) < Cg) (N : Nat) :
    m133_activeOpAmpNgdStageGroupDelay Rf Rg Cg = -(Rf * Cg) ∧
    m133_activeOpAmpNgdStageGroupDelay Rf Rg Cg < 0 ∧
    m133_activeCascadedGain (F := F) (N + 1) = 1 ∧
    m133_activeCascadedGroupDelay Rf Rg Cg (N + 1) < 0 := by
  have h_stage : m133_activeOpAmpNgdStageGroupDelay Rf Rg Cg = -(Rf * Cg) := by
    unfold m133_activeOpAmpNgdStageGroupDelay
    rw [add_mul, sub_eq_add_neg (Rg * Cg), neg_add,
        add_comm (-(Rf * Cg)) (-(Rg * Cg)),
        ← add_assoc (Rg * Cg) (-(Rg * Cg)), add_neg_cancel, zero_add]
  have h_neg : m133_activeOpAmpNgdStageGroupDelay Rf Rg Cg < 0 := by
    rw [h_stage]
    apply m133_sub_pos_iff_lt.mp
    rw [sub_eq_add_neg 0, zero_add, neg_neg]
    exact OrderedField.mul_pos hRf hCg
  have h_gain : ∀ m : Nat, m133_activeCascadedGain (F := F) m = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
        unfold m133_activeCascadedGain m133_activeOpAmpNgdDcGain
        rw [ih, mul_one]
  have h_casc_neg : ∀ m : Nat, m133_activeCascadedGroupDelay Rf Rg Cg (m + 1) < 0 := by
    intro m
    induction m with
    | zero =>
        show (0 : F) + m133_activeOpAmpNgdStageGroupDelay Rf Rg Cg < 0
        rw [zero_add]
        exact h_neg
    | succ k ih =>
        show m133_activeCascadedGroupDelay Rf Rg Cg (k + 1) +
             m133_activeOpAmpNgdStageGroupDelay Rf Rg Cg < 0
        apply m133_sub_pos_iff_lt.mp
        rw [sub_eq_add_neg 0, zero_add, neg_add]
        exact add_pos (neg_pos_of_neg ih) (neg_pos_of_neg h_neg)
  exact ⟨h_stage, h_neg, h_gain (N + 1), h_casc_neg N⟩

/-- Smooth quadratic/Gaussian-crest input pulse `v_in(t) = V_pk - κ * (t - t_pk)^2` (`κ > 0`)
    and its exact causal predictor output `v_out(t) = v_in(t) + τ_a * v_in'(t)`. -/
def m133_parabolicPulseIn (V_pk κ t_pk t : F) : F :=
  V_pk - κ * sq (t - t_pk)

def m133_parabolicPulseOut (V_pk κ t_pk τ_a t : F) : F :=
  m133_parabolicPulseIn V_pk κ t_pk t + τ_a * (-(2 * κ * (t - t_pk)))

/-- **Theorem 133.22 (`invented_m133_smooth_parabolic_pulse_peak_time_advancement_identity`)**:
    **Exact Time-Domain Pulse-Peak Advancement Theorem**:
    Passing the smooth pulse crest `v_in(t) = V_pk - κ (t - t_pk)^2` (`κ > 0`) through a
    unity-gain negative-group-delay stage (`τ_a > 0`) yields the exact shifted parabola
      `v_out(t) = (V_pk + κ * τ_a^2) - κ * (t - (t_pk - τ_a))^2`,
    which attains its **unique global maximum strictly EARLIER in time** at
    `t_out_pk = t_pk - τ_a < t_pk`! -/
theorem invented_m133_smooth_parabolic_pulse_peak_time_advancement_identity
    {V_pk κ t_pk τ_a : F}
    (hκ : (0 : F) < κ) (hτ : (0 : F) < τ_a) :
    let t_adv := t_pk - τ_a
    t_adv < t_pk ∧
    (∀ t : F, m133_parabolicPulseOut V_pk κ t_pk τ_a t =
      (V_pk + κ * sq τ_a) - κ * sq (t - t_adv)) ∧
    (∀ t : F, t ≠ t_adv →
      m133_parabolicPulseOut V_pk κ t_pk τ_a t <
        m133_parabolicPulseOut V_pk κ t_pk τ_a t_adv) := by
  have h_earlier : t_pk - τ_a < t_pk := by
    apply m133_sub_pos_iff_lt.mp
    rw [sub_eq_add_neg t_pk (t_pk - τ_a), neg_sub, add_comm t_pk (τ_a - t_pk), sub_add_cancel]
    exact hτ
  have h_form : ∀ t : F,
      m133_parabolicPulseOut V_pk κ t_pk τ_a t =
        (V_pk + κ * sq τ_a) - κ * sq (t - (t_pk - τ_a)) := by
    intro t
    unfold m133_parabolicPulseOut m133_parabolicPulseIn
    let d := t - t_pk
    have h_shift : t - (t_pk - τ_a) = d + τ_a := by
      show t - (t_pk - τ_a) = (t - t_pk) + τ_a
      rw [sub_eq_add_neg t (t_pk - τ_a), neg_sub, sub_eq_add_neg τ_a t_pk,
          add_comm τ_a (-t_pk), ← add_assoc t (-t_pk) τ_a, ← sub_eq_add_neg t t_pk]
    rw [h_shift]
    have h_sq_exp : sq (d + τ_a) = (sq d + (2 : F) * (d * τ_a)) + sq τ_a := by
      unfold sq
      rw [mul_add (d + τ_a) d τ_a, add_mul d τ_a d, add_mul d τ_a τ_a,
          mul_comm τ_a d, m133_two_mul (d * τ_a),
          add_assoc (d * d) (d * τ_a) (d * τ_a + τ_a * τ_a),
          ← add_assoc (d * τ_a) (d * τ_a) (τ_a * τ_a),
          ← add_assoc (d * d) (d * τ_a + d * τ_a) (τ_a * τ_a)]
    show V_pk - κ * sq d + τ_a * -(2 * κ * d) = (V_pk + κ * sq τ_a) - κ * sq (d + τ_a)
    rw [h_sq_exp, mul_add κ (sq d + (2 : F) * (d * τ_a)) (sq τ_a), mul_add κ (sq d)]
    have h_mid : τ_a * (-(2 * κ * d)) = -(κ * ((2 : F) * (d * τ_a))) := by
      rw [mul_neg]
      have p : τ_a * (2 * κ * d) = κ * ((2 : F) * (d * τ_a)) := by
        rw [mul_comm (2 : F) κ, mul_assoc κ 2 d, mul_comm τ_a (κ * (2 * d)),
            mul_assoc κ (2 * d) τ_a, mul_assoc (2 : F) d τ_a]
      rw [p]
    rw [h_mid]
    rw [sub_eq_add_neg (V_pk + κ * sq τ_a),
        neg_add (κ * sq d + κ * ((2 : F) * (d * τ_a))) (κ * sq τ_a),
        add_add_add_comm V_pk (κ * sq τ_a) _ (-(κ * sq τ_a)),
        add_neg_cancel, add_zero, neg_add,
        sub_eq_add_neg V_pk (κ * sq d), add_assoc]
  refine ⟨h_earlier, h_form, ?_⟩
  intro t ht_ne
  rw [h_form t, h_form (t_pk - τ_a), sub_self]
  have h_z : κ * sq 0 = 0 := by unfold sq; rw [mul_zero, mul_zero]
  rw [h_z, sub_zero]
  apply m133_sub_pos_iff_lt.mp
  rw [sub_eq_add_neg (V_pk + κ * sq τ_a) ((V_pk + κ * sq τ_a) - κ * sq (t - (t_pk - τ_a))),
      neg_sub, add_comm (V_pk + κ * sq τ_a), sub_add_cancel]
  exact OrderedField.mul_pos hκ (sq_pos_of_ne_zero (fun h0 => ht_ne (sub_eq_zero_iff.mp h0)))

/-- **Theorem 133.23 (`invented_m133_active_ngd_opamp_power_rail_first_law_conservation`)**:
    **Active Op-Amp Negative-Group-Delay Power-Rail First-Law Conservation**:
    Total DC power-supply rail input equals load delivery plus feedback Ohmic heat
    `(Rf + Rg) * i_f^2` plus capacitor charging power `v_Cg * i_f` plus internal quiescent heat! -/
theorem invented_m133_active_ngd_opamp_power_rail_first_law_conservation
    {V_CC I_CC V_EE I_EE v_out i_op_out i_load i_f Rf Rg v_Cg P_int : F}
    (h_kcl : i_op_out = i_load + i_f)
    (h_kvl : v_out = (Rf + Rg) * i_f + v_Cg)
    (h_rail : P_int = (V_CC * I_CC + V_EE * I_EE) - v_out * i_op_out) :
    V_CC * I_CC + V_EE * I_EE =
      (v_out * i_load + ((Rf + Rg) * sq i_f + v_Cg * i_f)) + P_int := by
  have h_tot : V_CC * I_CC + V_EE * I_EE = v_out * i_op_out + P_int := by
    rw [h_rail, add_comm (v_out * i_op_out), sub_add_cancel]
  rw [h_tot, h_kcl, mul_add v_out i_load i_f]
  have h_fb : v_out * i_f = (Rf + Rg) * sq i_f + v_Cg * i_f := by
    rw [h_kvl, add_mul]
    unfold sq
    rw [mul_assoc (Rf + Rg) i_f i_f]
  rw [← h_fb]

/-! ### Section 133.6: Symmetry Corollaries, Grand Unified Synthesis & Constructive Workbench Master Witness -/

/-- **Theorem 133.24 (`invented_m133_equal_arm_symmetric_bic_fifty_fifty_trapping_corollary`)**:
    Symmetric `1:1` limit (`L1 = L, L2 = L, C1 = C, C2 = C`) of Theorem 133.7: discharging one
    arm of an identical `LC` pair across ANY resistive or nonlinear diode load traps **exactly
    `1/2` (`50%`)** of initial energy in an immortal AC BIC oscillation. -/
theorem invented_m133_equal_arm_symmetric_bic_fifty_fifty_trapping_corollary
    {L C V0 : F} (hL : (0 : F) < L) (hC : (0 : F) < C) :
    m133_bicModeEnergy L C L (C * V0) 0 0 0 = ((1 : F) / 2) * ((C * sq V0) / 2) ∧
    m133_brightModeEnergy L C L C (C * V0) 0 0 0 = ((1 : F) / 2) * ((C * sq V0) / 2) := by
  have h_gen :=
    invented_m133_single_arm_discharge_exact_trapped_energy_fraction_and_heat_ceiling
      hL hC hL hC (rfl : L * C = L * C) (V0 := V0)
  have h2L_ne : L + L ≠ 0 := ne_of_gt (add_pos hL hL)
  have h_half : L / (L + L) = (1 : F) / 2 := by
    apply eq_of_mul_right_cancel (mul_ne_zero h2L_ne two_ne_zero)
    have p1 : (L / (L + L)) * ((L + L) * 2) = L * 2 := by
      rw [← mul_assoc, div_mul_cancel _ h2L_ne]
    have p2 : ((1 : F) / 2) * ((L + L) * 2) = L + L := by
      rw [mul_comm (L + L) 2, ← mul_assoc, div_mul_cancel _ two_ne_zero, one_mul]
    rw [p1, p2, mul_comm L 2, m133_two_mul]
  rcases h_gen with ⟨h1, _, h3⟩
  rw [h_half] at h1 h3
  exact ⟨h1, h3⟩

/-- **Theorem 133.25 (`invented_m133_arbitrary_asymmetry_bic_trapping_approaches_hundred_percent`)**:
    For impedance-asymmetry ratio `L1 = K * L2` (`K > 0, L2 > 0`), the trapped immortal BIC
    energy fraction equals `K / (K + 1)`, which strictly increases with `K` (`0 < K1 < K2 →
    K1 / (K1 + 1) < K2 / (K2 + 1)`), approaching `100%` lossless protection across open loads! -/
theorem invented_m133_arbitrary_asymmetry_bic_trapping_approaches_hundred_percent
    {L2 K1 K2 : F}
    (hL2 : (0 : F) < L2) (hK1 : (0 : F) < K1) (h12 : K1 < K2) :
    ((K1 * L2) / (K1 * L2 + L2) = K1 / (K1 + 1)) ∧
    (K1 / (K1 + 1) < K2 / (K2 + 1)) := by
  have hL2_ne : L2 ≠ 0 := ne_of_gt hL2
  have hK1_1 : (0 : F) < K1 + 1 := add_pos hK1 OrderedField.zero_lt_one
  have hK2 : (0 : F) < K2 := OrderedField.lt_trans hK1 h12
  have hK2_1 : (0 : F) < K2 + 1 := add_pos hK2 OrderedField.zero_lt_one
  have hK1_1_ne : K1 + 1 ≠ 0 := ne_of_gt hK1_1
  have hK2_1_ne : K2 + 1 ≠ 0 := ne_of_gt hK2_1
  have h_scale : (K1 * L2) / (K1 * L2 + L2) = K1 / (K1 + 1) := by
    have hd_eq : K1 * L2 + L2 = (K1 + 1) * L2 := by rw [add_mul, one_mul]
    rw [hd_eq]
    have hd_ne : (K1 + 1) * L2 ≠ 0 := mul_ne_zero hK1_1_ne hL2_ne
    apply eq_of_mul_right_cancel hd_ne
    rw [div_mul_cancel _ hd_ne, ← mul_assoc (K1 / (K1 + 1)) (K1 + 1) L2,
        div_mul_cancel _ hK1_1_ne]
  have h_mono : K1 / (K1 + 1) < K2 / (K2 + 1) := by
    apply m133_sub_pos_iff_lt.mp
    have h_diff : K2 / (K2 + 1) - K1 / (K1 + 1) = (K2 - K1) / ((K2 + 1) * (K1 + 1)) := by
      have hp_ne : (K2 + 1) * (K1 + 1) ≠ 0 := mul_ne_zero hK2_1_ne hK1_1_ne
      apply eq_of_mul_right_cancel hp_ne
      rw [div_mul_cancel _ hp_ne, sub_mul,
          ← mul_assoc (K2 / (K2 + 1)) (K2 + 1) (K1 + 1), div_mul_cancel _ hK2_1_ne,
          mul_comm (K2 + 1) (K1 + 1),
          ← mul_assoc (K1 / (K1 + 1)) (K1 + 1) (K2 + 1), div_mul_cancel _ hK1_1_ne,
          mul_add K2 K1 1, mul_one, mul_add K1 K2 1, mul_one, mul_comm K1 K2,
          sub_eq_add_neg (K2 * K1 + K2), neg_add,
          add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [h_diff]
    exact div_pos (m133_sub_pos_iff_lt.mpr h12) (OrderedField.mul_pos hK2_1 hK1_1)
  exact ⟨h_scale, h_mono⟩

/-- **Theorem 133.26 (`invented_m133_dissipative_continuum_zeno_bic_fano_time_advance_grand_unification`)**:
    **THE MODULE 133 GRAND UNIFIED DISSIPATIVE-CONTINUUM, OHMIC ZENO, FANO-EIT, & CAUSAL TIME-ADVANCE MASTER THEOREM**! -/
theorem invented_m133_dissipative_continuum_zeno_bic_fano_time_advance_grand_unification
    {L1 C1 L2 C2 dt v_port q1_0 q1_1 i1_0 i1_1 q2_0 q2_1 i2_0 i2_1 V0 : F}
    {ω0 L R_EP R_c1 R_c2 s1 s2 : F}
    {G0 X1 X2 Γ0 δ1 δ2 δ : F}
    {R1 R2 C_pas Rf Rg Cg V_pk κ t_pk τ_a : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2)
    (hq1 : q1_1 - q1_0 = dt * ((i1_1 + i1_0) / 2))
    (hq2 : q2_1 - q2_0 = dt * ((i2_1 + i2_0) / 2))
    (hi1 : L1 * (i1_1 - i1_0) + dt * (((q1_1 + q1_0) / 2) / C1) = -(dt * v_port))
    (hi2 : L2 * (i2_1 - i2_0) + dt * (((q2_1 + q2_0) / 2) / C2) = -(dt * v_port))
    (hω0 : (0 : F) < ω0) (hL : (0 : F) < L) (hEP : (0 : F) < R_EP)
    (hEP1 : R_EP < R_c1) (hRc12 : R_c1 < R_c2)
    (hs1 : (0 : F) < s1) (hs2 : (0 : F) < s2)
    (hrad1 : sq s1 = sq R_c1 - sq R_EP) (hrad2 : sq s2 = sq R_c2 - sq R_EP)
    (hG0 : (0 : F) < G0) (hX1 : X1 ≠ 0) (hX_cancel : X1 + X2 = 0)
    (hΓ0 : (0 : F) < Γ0) (hδ1 : (0 : F) < δ1) (hδ12 : δ1 < δ2) (hδ_ne : δ ≠ 0)
    (hR1 : (0 : F) < R1) (hR2 : (0 : F) < R2) (hCpas : (0 : F) < C_pas)
    (hRf : (0 : F) < Rf) (hCg : (0 : F) < Cg)
    (hκ : (0 : F) < κ) (hτa : (0 : F) < τ_a) :
    (m133_bicModeEnergy L1 C1 L2 q1_1 i1_1 q2_1 i2_1 =
       m133_bicModeEnergy L1 C1 L2 q1_0 i1_0 q2_0 i2_0 ∧
     m133_bicModeEnergy L1 C1 L2 (C1 * V0) 0 0 0 = (L1 / (L1 + L2)) * ((C1 * sq V0) / 2)) ∧
    (m133_zenoDarkDecayRate L R_EP R_c2 s2 < m133_zenoDarkDecayRate L R_EP R_c1 s1 ∧
     m133_zenoDarkQualityFactor ω0 L R_EP R_c1 s1 < m133_zenoDarkQualityFactor ω0 L R_EP R_c2 s2) ∧
    (m133_shuntTransmissionPower G0 ((-(1 / X1)) + (-(1 / X2))) = 1 ∧
     m133_quasiBicQualityFactor ω0 Γ0 (δ / 2) = 4 * m133_quasiBicQualityFactor ω0 Γ0 δ) ∧
    (m133_passiveLeadGroupDelay R1 R2 C_pas < 0 ∧
     m133_passiveLeadDcGain R1 R2 < 1 ∧
     m133_activeCascadedGain (F := F) 2 = 1 ∧
     m133_activeCascadedGroupDelay Rf Rg Cg 2 < 0 ∧
     t_pk - τ_a < t_pk) := by
  have p1_inv :=
    invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance
      hL1 hC1 hL2 hC2 h_res hq1 hq2 hi1 hi2
  have p1_trap :=
    (invented_m133_single_arm_discharge_exact_trapped_energy_fraction_and_heat_ceiling
      hL1 hC1 hL2 hC2 h_res (V0 := V0)).1
  have p2_zeno :=
    invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity
      hω0 hL hEP hEP1 hRc12 hs1 hs2 hrad1 hrad2
  have p3_eit :=
    (invented_m133_quasi_bic_fano_eit_zero_to_unity_transmission_swing hG0 hX1 hX_cancel).2.1
  have p3_q :=
    (invented_m133_quasi_bic_inverse_square_q_divergence_and_quadruple_halving_law
      hω0 hΓ0 hδ1 hδ12 hδ_ne).2
  have p4_pas :=
    invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo hR1 hR2 hCpas
  have p4_act :=
    invented_m133_active_opamp_unity_gain_negative_group_delay_theorem (Rg := Rg) hRf hCg 1
  have p4_peak :=
    (invented_m133_smooth_parabolic_pulse_peak_time_advancement_identity
      (V_pk := V_pk) (t_pk := t_pk) hκ hτa).1
  exact ⟨⟨p1_inv, p1_trap⟩, p2_zeno, ⟨p3_eit, p3_q⟩,
         ⟨p4_pas.2.1, p4_pas.2.2.1.2, p4_act.2.2.1, p4_act.2.2.2, p4_peak⟩⟩

/-- **Theorem 133.27 (`invented_m133_constructive_workbench_9to1_bic_zeno_fano_and_ngd_rational_witness`)**:
    **Constructive Zero-Hypothesis Hardware Workbench Witness over Arbitrary `OrderedField F`**:
    1. **9:1 Asymmetric BIC Workbench (`L1 = 9, C1 = 1, L2 = 1, C2 = 9, V0 = 10`)**: traps exact
       `9/10` (`90%`) in `E_BIC` while limiting nonlinear diode/resistor heat to `1/10` (`10%`);
    2. **Exact Rational Pythagorean-Triple Ohmic Zeno Witness (`R_EP = 12, R_c1 = 13 [s1 = 5], R_c2 = 15 [s2 = 9]`)**:
       increasing resistance from `13 Ω → 15 Ω` strictly reduces dark decay rate (`Γ_dark(15) < Γ_dark(13)`);
    3. **Fano-EIT Quadruple-`Q` Halving (`δ = 1/10 → 1/20`)**: multiplies `Q_Fano` by `4`;
    4. **Passive `1/6` Gain vs. Active `2`-Stage Unity-Gain Negative Group Delay**: passive DC gain `< 1`
       while active `2`-stage DC gain `= 1` with group delay `< 0`! -/
theorem invented_m133_constructive_workbench_9to1_bic_zeno_fano_and_ngd_rational_witness :
    let n9 : F := 4 + 4 + 1
    let n10 : F := 4 + 4 + 2
    let n12 : F := 4 + 4 + 4
    let n13 : F := (4 + 4 + 4) + 1
    let n15 : F := (4 + 4 + 4) + 3
    let n5 : F := 4 + 1
    (m133_bicModeEnergy n9 1 1 (1 * n10) 0 0 0 = (n9 / (n9 + 1)) * ((1 * sq n10) / 2) ∧
     m133_brightModeEnergy n9 1 1 n9 (1 * n10) 0 0 0 = (1 / (n9 + 1)) * ((1 * sq n10) / 2)) ∧
    (m133_zenoDarkDecayRate 1 n12 n15 n9 < m133_zenoDarkDecayRate 1 n12 n13 n5) ∧
    (m133_quasiBicQualityFactor 1 1 ((1 / n10) / 2) = 4 * m133_quasiBicQualityFactor 1 1 (1 / n10)) ∧
    (m133_passiveLeadGroupDelay n10 2 1 < 0 ∧
     m133_passiveLeadDcGain n10 2 < 1 ∧
     m133_activeCascadedGain (F := F) 2 = 1 ∧
     m133_activeCascadedGroupDelay n10 2 1 2 < 0) := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h5 : (0 : F) < 4 + 1 := add_pos four_pos h01
  have h8 : (0 : F) < 4 + 4 := add_pos four_pos four_pos
  have h9 : (0 : F) < 4 + 4 + 1 := add_pos h8 h01
  have h10 : (0 : F) < 4 + 4 + 2 := add_pos h8 two_pos
  have h12 : (0 : F) < 4 + 4 + 4 := add_pos h8 four_pos
  have h_res9 : ((4 : F) + 4 + 1) * 1 = 1 * (4 + 4 + 1) := by rw [mul_one, one_mul]
  have h_bic :=
    invented_m133_single_arm_discharge_exact_trapped_energy_fraction_and_heat_ceiling
      h9 h01 h01 h9 h_res9 (V0 := (4 : F) + 4 + 2)
  have h12_lt_13 : ((4 : F) + 4 + 4) < ((4 + 4 + 4) + 1) := by
    have p := OrderedField.add_lt_add_left h01 ((4 : F) + 4 + 4)
    rw [add_zero] at p; exact p
  have h13_lt_15 : (((4 : F) + 4 + 4) + 1) < (((4 + 4 + 4) + 3)) := by
    have h1_lt_3 : (1 : F) < 3 := by
      have p := OrderedField.add_lt_add_left (two_pos (F := F)) (1 : F)
      rw [add_zero, add_comm (1 : F) 2] at p
      exact p
    exact OrderedField.add_lt_add_left h1_lt_3 ((4 : F) + 4 + 4)
  -- Define `n4 = 4` and prove `sq (4 + 1) = sq ((4 + 4 + 4) + 1) - sq (4 + 4 + 4)` (`25 = 169 - 144`):
  have h_pyth1 : sq ((4 : F) + 1) = sq (((4 : F) + 4 + 4) + 1) - sq ((4 : F) + 4 + 4) := by
    rw [m133_sq_sub_sq (((4 : F) + 4 + 4) + 1) ((4 : F) + 4 + 4)]
    have d1 : (((4 : F) + 4 + 4) + 1) - ((4 : F) + 4 + 4) = 1 := by
      rw [add_comm ((4 : F) + 4 + 4) 1, add_sub_cancel]
    rw [d1, one_mul]
    unfold sq
    have h44 : (4 : F) * 4 = ((4 + 4) + 4) + 4 := by
      show ((2 : F) + 2) * 4 = ((4 + 4) + 4) + 4
      rw [add_mul, m133_two_mul 4, ← add_assoc (4 + 4) 4 4]
    rw [add_mul (4 : F) 1 (4 + 1), mul_add (4 : F) 4 1, one_mul, mul_one, h44]
    -- LHS: `((((4 + 4) + 4) + 4) + 4) + (4 + 1)`
    -- RHS: `(((4 + 4 + 4) + 1) + (4 + 4 + 4))`
    calc (((((4 : F) + 4) + 4) + 4) + 4) + (4 + 1)
      _ = (((((4 : F) + 4) + 4) + 4) + (4 + 4)) + 1 := by
          rw [← add_assoc (((((4 : F) + 4) + 4) + 4) + 4) 4 1,
              add_assoc ((((4 : F) + 4) + 4) + 4) 4 4]
      _ = (((4 : F) + 4 + 4) + (4 + 4 + 4)) + 1 := by
          rw [add_assoc (((4 : F) + 4) + 4) 4 (4 + 4),
              add_comm (4 : F) (4 + 4)]
      _ = ((4 : F) + 4 + 4) + ((4 + 4 + 4) + 1) :=
          add_assoc ((4 : F) + 4 + 4) (4 + 4 + 4) 1
      _ = (((4 : F) + 4 + 4) + 1) + (4 + 4 + 4) :=
          add_comm ((4 : F) + 4 + 4) ((4 + 4 + 4) + 1)
  -- Prove `sq (4 + 4 + 1) = sq ((4 + 4 + 4) + 3) - sq (4 + 4 + 4)` (`81 = 3 * 27`):
  have h_pyth2 : sq ((4 : F) + 4 + 1) = sq (((4 : F) + 4 + 4) + 3) - sq ((4 : F) + 4 + 4) := by
    rw [m133_sq_sub_sq (((4 : F) + 4 + 4) + 3) ((4 : F) + 4 + 4)]
    have d3 : (((4 : F) + 4 + 4) + 3) - ((4 : F) + 4 + 4) = 3 := by
      rw [add_comm ((4 : F) + 4 + 4) 3, add_sub_cancel]
    rw [d3]
    have h33 : (3 : F) * 3 = 4 + 4 + 1 := by
      show ((2 : F) + 1) * (2 + 1) = (2 + 2) + (2 + 2) + 1
      rw [add_mul, one_mul, mul_add (2 : F) 2 1, mul_one, m133_two_mul 2]
      rw [add_assoc ((2 : F) + 2) 2 (2 + 1), ← add_assoc (2 : F) 2 1,
          ← add_assoc ((2 : F) + 2) (2 + 2) 1]
    have h3_9 : (3 : F) * (4 + 4 + 1) = (((4 : F) + 4 + 4) + 3) + (4 + 4 + 4) := by
      show ((2 : F) + 1) * (4 + 4 + 1) = (((4 : F) + 4 + 4) + 3) + (4 + 4 + 4)
      rw [add_mul, one_mul, m133_two_mul (4 + 4 + 1)]
      have h111 : (1 : F) + 1 + 1 = 3 := rfl
      have p1 : ((4 : F) + 4 + 1) + (4 + 4 + 1) = ((4 + 4) + (4 + 4)) + (1 + 1) :=
        add_add_add_comm (4 + 4) 1 (4 + 4) 1
      rw [p1, add_add_add_comm ((4 + 4) + (4 + 4)) (1 + 1) (4 + 4) 1, h111]
      have p6 : (((4 : F) + 4) + (4 + 4)) + (4 + 4) = (4 + 4 + 4) + (4 + 4 + 4) := by
        calc (((4 : F) + 4) + (4 + 4)) + (4 + 4)
          _ = (((4 : F) + 4) + 4) + (4 + (4 + 4)) := by
              rw [← add_assoc ((4 : F) + 4) 4 4,
                  add_assoc (((4 : F) + 4) + 4) 4 (4 + 4)]
          _ = (4 + 4 + 4) + (4 + 4 + 4) := by
              rw [← add_assoc (4 : F) 4 4]
      rw [p6]
      exact (add_assoc ((4 : F) + 4 + 4) (4 + 4 + 4) 3).trans
            (add_comm ((4 : F) + 4 + 4) ((4 + 4 + 4) + 3))
    unfold sq
    rw [← h3_9, ← mul_assoc (3 : F) 3 (4 + 4 + 1), h33]
  have h_zeno :=
    (invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity
      h01 h01 h12 h12_lt_13 h13_lt_15 h5 h9 h_pyth1 h_pyth2).1
  have h_d10_pos : (0 : F) < 1 / (4 + 4 + 2) := div_pos h01 h10
  have h_d10_lt : (1 : F) / (4 + 4 + 2) < 1 := by
    have h1_lt_10 : (1 : F) < 4 + 4 + 2 := by
      have p := OrderedField.add_lt_add_left h9 (1 : F)
      rw [add_zero] at p
      have eq10 : (1 : F) + (4 + 4 + 1) = 4 + 4 + 2 := by
        rw [add_comm (1 : F) (4 + 4 + 1), add_assoc (4 + 4) 1 1]
        rfl
      rw [← eq10]; exact p
    have p := m133_div_lt_div_of_pos_denom h01 h1_lt_10 h01
    have h11 : (1 : F) / 1 = 1 := by
      apply eq_of_mul_right_cancel (ne_of_gt h01)
      rw [div_mul_cancel _ (ne_of_gt h01), one_mul]
    rw [h11] at p; exact p
  have h_fano :=
    (invented_m133_quasi_bic_inverse_square_q_divergence_and_quadruple_halving_law
      h01 h01 h_d10_pos h_d10_lt (ne_of_gt h_d10_pos)).2
  have h_pas :=
    invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo h10 two_pos h01
  have h_act :=
    invented_m133_active_opamp_unity_gain_negative_group_delay_theorem (Rg := (2 : F)) h10 h01 1
  exact ⟨⟨h_bic.1, h_bic.2.2⟩, h_zeno, h_fano,
         ⟨h_pas.2.1, h_pas.2.2.1.2, h_act.2.2.1, h_act.2.2.2⟩⟩

end DissipativeContinuumZenoBicFanoCausalTimeAdvanceModule
