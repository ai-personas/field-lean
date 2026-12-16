/-!
================================================================================
MODULE M151: EMERGENT PARALLEL-BUSBAR PROXIMITY-COUPLED HIGH-di/dt BACKWARD
CURRENT REVERSAL (M > L2), EXCESS AC EDDY LOSS & EXACT MIDPOINT TRACE
TRANSPOSITION CURE
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(coupled RL Ohm-Faraday branch equations and local nodal KCL) over an arbitrary
`OrderedField F` (`Init`-only, zero external imports, zero custom axioms, zero
`propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M151ParallelBusbarCurrentReversalTranspositionModule

/-- Two parallel magnetically coupled busbars / power PCB traces `(R1, L1)` and `(R2, L2)`
    sharing mutual inductance `M`. -/
structure m151_CoupledBusbarPair (F : Type u) where
  R1 : F
  R2 : F
  L1 : F
  L2 : F
  M  : F

/-- Magnetic positive-definiteness determinant `L1 * L2 - M^2`. -/
def m151_detL {F : Type u} [OrderedField F] (B : m151_CoupledBusbarPair F) : F :=
  B.L1 * B.L2 - sq B.M

/-- Differential circulating loop inductance `L_loop = (L1 + L2) - 2 * M`. -/
def m151_loopL {F : Type u} [OrderedField F] (B : m151_CoupledBusbarPair F) : F :=
  (B.L1 + B.L2) - 2 * B.M

/-- Doubled two-branch stored magnetic energy `2 * E_mag = (L1 * i1^2 + 2 * M * i1 * i2) + L2 * i2^2`. -/
def m151_twoMagEnergy {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (i1 i2 : F) : F :=
  (B.L1 * sq i1 + 2 * (B.M * (i1 * i2))) + B.L2 * sq i2

/-- DC steady-state branch-1 current `(R2 * Itot) / (R1 + R2)`. -/
def m151_i1DC {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (Itot : F) : F :=
  (B.R2 * Itot) / (B.R1 + B.R2)

/-- DC steady-state branch-2 current `(R1 * Itot) / (R1 + R2)`. -/
def m151_i2DC {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (Itot : F) : F :=
  (B.R1 * Itot) / (B.R1 + B.R2)

/-- High-`di/dt` inductive-limit branch-1 current `((L2 - M) * Itot) / L_loop`. -/
def m151_i1HF {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (Itot : F) : F :=
  ((B.L2 - B.M) * Itot) / m151_loopL B

/-- High-`di/dt` inductive-limit branch-2 current `((L1 - M) * Itot) / L_loop`. -/
def m151_i2HF {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (Itot : F) : F :=
  ((B.L1 - B.M) * Itot) / m151_loopL B

/-- Coupled RL time-constant mismatch `R1 * (L2 - M) - R2 * (L1 - M)`. -/
def m151_timeConstMismatch {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) : F :=
  B.R1 * (B.L2 - B.M) - B.R2 * (B.L1 - B.M)

/-- Squared circulating-loop impedance `(R1 + R2)^2 + (w * L_loop)^2` at angular frequency `w`. -/
def m151_loopImpedanceSq {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (w : F) : F :=
  sq (B.R1 + B.R2) + sq (w * m151_loopL B)

/-- Sinusoidal steady-state branch-1 in-phase (real) phasor current component at frequency `w`. -/
def m151_i1PhasorRe {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (Itot w : F) : F :=
  ((B.R2 * (B.R1 + B.R2) + sq w * ((B.L2 - B.M) * m151_loopL B)) * Itot) /
    m151_loopImpedanceSq B w

/-- Sinusoidal steady-state branch-1 quadrature (imaginary) phasor current component at frequency `w`. -/
def m151_i1PhasorIm {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (Itot w : F) : F :=
  ((w * m151_timeConstMismatch B) * Itot) / m151_loopImpedanceSq B w

/-- Sinusoidal steady-state branch-2 in-phase (real) phasor current component at frequency `w`. -/
def m151_i2PhasorRe {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (Itot w : F) : F :=
  ((B.R1 * (B.R1 + B.R2) + sq w * ((B.L1 - B.M) * m151_loopL B)) * Itot) /
    m151_loopImpedanceSq B w

/-- Sinusoidal steady-state branch-2 quadrature (imaginary) phasor current component at frequency `w`. -/
def m151_i2PhasorIm {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (Itot w : F) : F :=
  -(m151_i1PhasorIm B Itot w)

/-- Minimum / DC parallel copper dissipation `((R1 * R2) * Itot^2) / (R1 + R2)` (for RMS phasor `Itot`). -/
def m151_dcCopperLoss {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (Itot : F) : F :=
  ((B.R1 * B.R2) * sq Itot) / (B.R1 + B.R2)

/-- Total sinusoidal AC copper dissipation `R1 * (i1_re^2 + i1_im^2) + R2 * (i2_re^2 + i2_im^2)`. -/
def m151_acCopperLoss {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) (i1_re i1_im i2_re i2_im : F) : F :=
  B.R1 * (sq i1_re + sq i1_im) + B.R2 * (sq i2_re + sq i2_im)

/-- 180-degree midpoint trace transposition: each physical conductor occupies geometric slot 1
    for half the length (`R1/2, L1/2, M/2`) and geometric slot 2 for the remaining half (`R2/2, L2/2, M/2`). -/
def m151_midpointTranspose {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) : m151_CoupledBusbarPair F :=
  { R1 := B.R1 / 2 + B.R2 / 2
    R2 := B.R2 / 2 + B.R1 / 2
    L1 := B.L1 / 2 + B.L2 / 2
    L2 := B.L2 / 2 + B.L1 / 2
    M  := B.M / 2 + B.M / 2 }

/-- Constructive natural-number embedding into `OrderedField F` (zero `OfNat` instances). -/
def m151_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m151_natF k + 1

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m151_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m151_natF (a + b) : F) = m151_natF a + m151_natF b
  | 0 => by
      have h0 : (m151_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m151_natF (a + Nat.succ b) : F) = m151_natF (a + b) + 1 := rfl
      have hsb : (m151_natF (Nat.succ b) : F) = m151_natF b + 1 := rfl
      rw [hs, hsb, m151_natF_add a b, add_assoc]

private theorem m151_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m151_natF (a * b) : F) = m151_natF a * m151_natF b
  | 0 => by
      have h0 : (m151_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m151_natF (a * Nat.succ b) : F) = m151_natF (a * b + a) := rfl
      have hsb : (m151_natF (Nat.succ b) : F) = m151_natF b + 1 := rfl
      rw [hm, m151_natF_add (a * b) a, m151_natF_mul a b, hsb, mul_add, mul_one]

private theorem m151_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m151_natF (Nat.succ k)
  | 0 => by
      have h1 : (m151_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m151_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m151_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m151_mul_div_cancel_left_num {F : Type u} [OrderedField F]
    {k : F} (x : F) (hk : k ≠ 0) : (k * x) / k = x := by
  rw [mul_comm k x]
  exact mul_div_cancel_right x hk

private theorem m151_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m151_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m151_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b :=
  m151_div_mul_div a a hb hb

private theorem m151_sq_neg {F : Type u} [OrderedField F] (x : F) :
    sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m151_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  have h2 : (2 : F) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]

private theorem m151_dual_lagrange_squares {F : Type u} [OrderedField F]
    (R1 R2 a b : F) :
    (R1 + R2) * (R1 * sq a + R2 * sq b) =
      (R1 * R2) * sq (a + b) + sq (R1 * a - R2 * b) := by
  unfold sq
  have hLHS : (R1 + R2) * (R1 * (a * a) + R2 * (b * b)) =
      ((R1 * R1) * (a * a) + (R2 * R2) * (b * b)) +
      ((R1 * R2) * (a * a) + (R1 * R2) * (b * b)) := by
    rw [add_mul, mul_add, mul_add]
    have h1 : R1 * (R1 * (a * a)) = (R1 * R1) * (a * a) := (mul_assoc R1 R1 (a * a)).symm
    have h2 : R1 * (R2 * (b * b)) = (R1 * R2) * (b * b) := (mul_assoc R1 R2 (b * b)).symm
    have h3 : R2 * (R1 * (a * a)) = (R1 * R2) * (a * a) := by
      rw [← mul_assoc R2 R1 (a * a), mul_comm R2 R1]
    have h4 : R2 * (R2 * (b * b)) = (R2 * R2) * (b * b) := (mul_assoc R2 R2 (b * b)).symm
    rw [h1, h2, h3, h4]
    rw [add_comm ((R1 * R2) * (a * a)) ((R2 * R2) * (b * b))]
    rw [add_add_add_comm]
    rw [add_comm ((R1 * R2) * (b * b)) ((R1 * R2) * (a * a))]

  have hSumSq : (R1 * R2) * ((a + b) * (a + b)) =
      ((R1 * R2) * (a * a) + (R1 * R2) * (b * b)) +
      ((R1 * R2) * (a * b) + (R1 * R2) * (a * b)) := by
    rw [add_mul a b (a + b), mul_add a a b, mul_add b a b, mul_comm b a]
    rw [add_comm (a * b) (b * b), add_add_add_comm (a * a) (a * b) (b * b) (a * b)]
    rw [mul_add (R1 * R2) _ _, mul_add (R1 * R2) (a * a) (b * b), mul_add (R1 * R2) (a * b) (a * b)]

  have hDiffSq : (R1 * a - R2 * b) * (R1 * a - R2 * b) =
      ((R1 * R1) * (a * a) + (R2 * R2) * (b * b)) -
      ((R1 * R2) * (a * b) + (R1 * R2) * (a * b)) := by
    rw [sub_mul, mul_sub, mul_sub]
    have hA : (R1 * a) * (R1 * a) = (R1 * R1) * (a * a) := mul_mul_mul_comm R1 a R1 a
    have hB : (R2 * b) * (R2 * b) = (R2 * R2) * (b * b) := mul_mul_mul_comm R2 b R2 b
    have hAB : (R1 * a) * (R2 * b) = (R1 * R2) * (a * b) := mul_mul_mul_comm R1 a R2 b
    have hBA : (R2 * b) * (R1 * a) = (R1 * R2) * (a * b) := by
      rw [mul_mul_mul_comm R2 b R1 a, mul_comm R2 R1, mul_comm b a]
    rw [hA, hB, hAB, hBA]
    rw [sub_eq_add_neg (_ - _) _, sub_eq_add_neg ((R1 * R1) * (a * a)) _, sub_eq_add_neg _ ((R2 * R2) * (b * b))]
    rw [neg_add, neg_neg]
    rw [add_assoc ((R1 * R1) * (a * a)) _ _]
    rw [← add_assoc (-((R1 * R2) * (a * b))) (-((R1 * R2) * (a * b))) ((R2 * R2) * (b * b))]
    rw [add_comm (-((R1 * R2) * (a * b)) + -((R1 * R2) * (a * b))) ((R2 * R2) * (b * b))]
    rw [← add_assoc ((R1 * R1) * (a * a)) ((R2 * R2) * (b * b)) _]
    rw [← neg_add, ← sub_eq_add_neg]

  rw [hLHS, hSumSq, hDiffSq]
  have hCancelMid : ∀ (U V W : F), (U + W) + (V - W) = V + U := by
    intro U V W
    calc
      (U + W) + (V - W) = U + (W + (V - W)) := add_assoc U W (V - W)
      _ = U + ((V - W) + W) := by rw [add_comm W (V - W)]
      _ = U + V := by rw [sub_add_cancel]
      _ = V + U := add_comm U V
  rw [hCancelMid]

-- ============================================================================
-- THEOREM 1: TWO-BRANCH STORED MAGNETIC ENERGY STRICT POSITIVE DEFINITENESS
-- ============================================================================
/-- **Theorem 1 (`m151_two_branch_magnetic_energy_strict_pos_def`)**:
    Exact completing-the-square factorization of two-branch stored magnetic energy:
    `L1 * ((L1 * i1^2 + 2 * M * i1 * i2) + L2 * i2^2) = (L1 * i1 + M * i2)^2 + (L1 * L2 - M^2) * i2^2`.
    Consequently, whenever `L1 > 0` and `L1 * L2 - M^2 > 0`, `m151_twoMagEnergy B i1 i2 ≥ 0`
    for all `(i1, i2)` and is strictly positive (`> 0`) whenever `i1 ≠ 0 ∨ i2 ≠ 0`
    (even in the proximity-reversal regime `M > L2`!). -/
theorem m151_two_branch_magnetic_energy_strict_pos_def {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F)
    (hL1  : (0 : F) < B.L1)
    (hDet : (0 : F) < B.L1 * B.L2 - sq B.M) :
    (∀ i1 i2 : F,
      B.L1 * m151_twoMagEnergy B i1 i2 =
        sq (B.L1 * i1 + B.M * i2) + (B.L1 * B.L2 - sq B.M) * sq i2) ∧
    (∀ i1 i2 : F, (0 : F) ≤ m151_twoMagEnergy B i1 i2) ∧
    (∀ i1 i2 : F, (i1 ≠ 0 ∨ i2 ≠ 0) → (0 : F) < m151_twoMagEnergy B i1 i2) := by
  have hComplete : ∀ i1 i2 : F,
      B.L1 * m151_twoMagEnergy B i1 i2 =
        sq (B.L1 * i1 + B.M * i2) + (B.L1 * B.L2 - sq B.M) * sq i2 := by
    intro i1 i2
    unfold m151_twoMagEnergy sq
    rw [mul_add B.L1 _ (B.L2 * (i2 * i2)), mul_add B.L1 (B.L1 * (i1 * i1)) _]
    have hSqSum : (B.L1 * i1 + B.M * i2) * (B.L1 * i1 + B.M * i2) =
        (B.L1 * (B.L1 * (i1 * i1)) + B.L1 * (2 * (B.M * (i1 * i2)))) + (B.M * B.M) * (i2 * i2) := by
      rw [add_mul, mul_add, mul_add]
      have hA : (B.L1 * i1) * (B.L1 * i1) = B.L1 * (B.L1 * (i1 * i1)) := by
        rw [mul_mul_mul_comm B.L1 i1 B.L1 i1, mul_assoc B.L1 B.L1 (i1 * i1)]
      have hB : (B.M * i2) * (B.M * i2) = (B.M * B.M) * (i2 * i2) :=
        mul_mul_mul_comm B.M i2 B.M i2
      have hCross1 : (B.L1 * i1) * (B.M * i2) = B.L1 * (B.M * (i1 * i2)) := by
        rw [mul_mul_mul_comm B.L1 i1 B.M i2, mul_assoc B.L1 B.M (i1 * i2)]
      have hCross2 : (B.M * i2) * (B.L1 * i1) = B.L1 * (B.M * (i1 * i2)) := by
        rw [mul_mul_mul_comm B.M i2 B.L1 i1, mul_comm B.M B.L1, mul_comm i2 i1]
        rw [mul_assoc B.L1 B.M (i1 * i2)]
      rw [hA, hB, hCross1, hCross2]
      rw [add_assoc (B.L1 * (B.L1 * (i1 * i1))) (B.L1 * (B.M * (i1 * i2))) _]
      rw [← add_assoc (B.L1 * (B.M * (i1 * i2))) (B.L1 * (B.M * (i1 * i2))) _]
      rw [← mul_add B.L1 (B.M * (i1 * i2)) (B.M * (i1 * i2))]
      rw [← m151_two_mul (B.M * (i1 * i2)), ← add_assoc]
    rw [hSqSum, sub_mul (B.L1 * B.L2) (B.M * B.M) (i2 * i2)]
    rw [mul_assoc B.L1 B.L2 (i2 * i2)]
    have hCancelMid : ∀ (U W V : F), (U + W) + (V - W) = U + V := by
      intro U W V
      calc
        (U + W) + (V - W) = U + (W + (V - W)) := add_assoc U W (V - W)
        _ = U + ((V - W) + W) := by rw [add_comm W (V - W)]
        _ = U + V := by rw [sub_add_cancel]
    rw [hCancelMid]

  have hL1Ne : B.L1 ≠ 0 := ne_of_gt hL1
  have hInvL1Pos : (0 : F) < inv B.L1 := inv_pos hL1

  have hNonneg : ∀ i1 i2 : F, (0 : F) ≤ m151_twoMagEnergy B i1 i2 := by
    intro i1 i2
    have hScaledNN : (0 : F) ≤ B.L1 * m151_twoMagEnergy B i1 i2 := by
      rw [hComplete i1 i2]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hDet) (sq_nonneg i2))
    have hUnscale : m151_twoMagEnergy B i1 i2 = inv B.L1 * (B.L1 * m151_twoMagEnergy B i1 i2) := by
      rw [← mul_assoc (inv B.L1) B.L1 _, inv_mul_cancel hL1Ne, one_mul]
    rw [hUnscale]
    exact mul_nonneg (le_of_lt hInvL1Pos) hScaledNN

  have hStrict : ∀ i1 i2 : F, (i1 ≠ 0 ∨ i2 ≠ 0) → (0 : F) < m151_twoMagEnergy B i1 i2 := by
    intro i1 i2 hNe
    have hScaledPos : (0 : F) < B.L1 * m151_twoMagEnergy B i1 i2 := by
      rw [hComplete i1 i2]
      cases hNe with
      | inr hi2 =>
        exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (OrderedField.mul_pos hDet (sq_pos_of_ne_zero hi2))
      | inl hi1 =>
        cases OrderedField.lt_trichotomy i2 0 with
        | inl hlt =>
          have hi2 : i2 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (OrderedField.mul_pos hDet (sq_pos_of_ne_zero hi2))
        | inr hrest =>
          cases hrest with
          | inr hgt =>
            exact add_pos_of_nonneg_of_pos (sq_nonneg _)
              (OrderedField.mul_pos hDet (sq_pos_of_ne_zero (ne_of_gt hgt)))
          | inl heq0 =>
            rw [heq0, mul_zero, add_zero]
            exact add_pos_of_pos_of_nonneg
              (sq_pos_of_ne_zero (mul_ne_zero hL1Ne hi1))
              (mul_nonneg (le_of_lt hDet) (sq_nonneg 0))
    have hUnscale : m151_twoMagEnergy B i1 i2 = inv B.L1 * (B.L1 * m151_twoMagEnergy B i1 i2) := by
      rw [← mul_assoc (inv B.L1) B.L1 _, inv_mul_cancel hL1Ne, one_mul]
    rw [hUnscale]
    exact OrderedField.mul_pos hInvL1Pos hScaledPos

  exact ⟨hComplete, hNonneg, hStrict⟩

-- ============================================================================
-- THEOREM 2: POSITIVE-DEFINITE COUPLED LOOP INDUCTANCE POSITIVITY
-- ============================================================================
/-- **Theorem 2 (`m151_positive_definite_coupled_loop_inductance_pos`)**:
    Exact differential loop inductance identity:
    `L1 * ((L1 + L2) - 2 * M) = (L1 * L2 - M^2) + (L1 - M)^2`.
    Hence `L1 > 0` and `L1 * L2 - M^2 > 0` force `L_loop = (L1 + L2) - 2 * M > 0`
    and `L2 > 0`. -/
theorem m151_positive_definite_coupled_loop_inductance_pos {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F)
    (hL1  : (0 : F) < B.L1)
    (hDet : (0 : F) < B.L1 * B.L2 - sq B.M) :
    B.L1 * ((B.L1 + B.L2) - 2 * B.M) = (B.L1 * B.L2 - sq B.M) + sq (B.L1 - B.M) ∧
    (0 : F) < m151_loopL B ∧
    m151_loopL B ≠ 0 ∧
    (0 : F) < B.L2 := by
  have hId : B.L1 * ((B.L1 + B.L2) - 2 * B.M) =
      (B.L1 * B.L2 - sq B.M) + sq (B.L1 - B.M) := by
    have hInst := (m151_two_branch_magnetic_energy_strict_pos_def B hL1 hDet).1 1 (-1)
    have hEnergy1 : m151_twoMagEnergy B 1 (-1) = (B.L1 + B.L2) - 2 * B.M := by
      unfold m151_twoMagEnergy sq
      rw [mul_one, mul_one B.L1, neg_mul_neg 1 1, mul_one, mul_one B.L2]
      rw [one_mul (-1), mul_neg B.M 1, mul_one, mul_neg 2 B.M]
      rw [add_assoc (B.L1) (-(2 * B.M)) B.L2, add_comm (-(2 * B.M)) B.L2]
      rw [← add_assoc B.L1 B.L2 (-(2 * B.M)), ← sub_eq_add_neg]
    have hLin1 : B.L1 * 1 + B.M * (-1) = B.L1 - B.M := by
      rw [mul_one, mul_neg B.M 1, mul_one, ← sub_eq_add_neg]
    have hSqNeg1 : sq (-1 : F) = 1 := by
      rw [m151_sq_neg 1]
      exact mul_one 1
    rw [hEnergy1, hLin1, hSqNeg1, mul_one] at hInst
    rw [hInst, add_comm]

  have hL1Ne : B.L1 ≠ 0 := ne_of_gt hL1
  have hLoopPos : (0 : F) < m151_loopL B := by
    unfold m151_loopL
    have hScaled : (0 : F) < B.L1 * ((B.L1 + B.L2) - 2 * B.M) := by
      rw [hId]
      exact add_pos_of_pos_of_nonneg hDet (sq_nonneg (B.L1 - B.M))
    have hUnscale : (B.L1 + B.L2) - 2 * B.M = inv B.L1 * (B.L1 * ((B.L1 + B.L2) - 2 * B.M)) := by
      rw [← mul_assoc (inv B.L1) B.L1 _, inv_mul_cancel hL1Ne, one_mul]
    rw [hUnscale]
    exact OrderedField.mul_pos (inv_pos hL1) hScaled

  have hL2Pos : (0 : F) < B.L2 := by
    have hL1L2Pos : (0 : F) < B.L1 * B.L2 := by
      have hSplit : B.L1 * B.L2 = (B.L1 * B.L2 - sq B.M) + sq B.M :=
        (sub_add_cancel (B.L1 * B.L2) (sq B.M)).symm
      rw [hSplit]
      exact add_pos_of_pos_of_nonneg hDet (sq_nonneg B.M)
    have hUnscale : B.L2 = inv B.L1 * (B.L1 * B.L2) := by
      rw [← mul_assoc (inv B.L1) B.L1 B.L2, inv_mul_cancel hL1Ne, one_mul]
    rw [hUnscale]
    exact OrderedField.mul_pos (inv_pos hL1) hL1L2Pos

  exact ⟨hId, hLoopPos, ne_of_gt hLoopPos, hL2Pos⟩

-- ============================================================================
-- THEOREM 3: DC CONDUCTANCE SPLIT VS HIGH-di/dt INDUCTIVE CURRENT SPLIT
-- ============================================================================
/-- **Theorem 3 (`m151_dc_conductance_split_vs_high_didt_inductive_split`)**:
    1. From raw parallel DC Ohm's law (`v_dc = R1 * i1_dc`, `v_dc = R2 * i2_dc`) and KCL
       (`i1_dc + i2_dc = Itot`) with `R1 + R2 ≠ 0`, currents divide by inverse resistance:
       `i1_dc = (R2 * Itot) / (R1 + R2)` and `i2_dc = (R1 * Itot) / (R1 + R2)`.
    2. From raw parallel high-`di/dt` Faraday flux-linkage balance (`Phi = L1 * i1_hf + M * i2_hf`,
       `Phi = M * i1_hf + L2 * i2_hf`) and KCL (`i1_hf + i2_hf = Itot`) with `L_loop ≠ 0`,
       currents divide by proximity-coupled differential inductance:
       `i1_hf = ((L2 - M) * Itot) / L_loop`, `i2_hf = ((L1 - M) * Itot) / L_loop`, and
       `Phi = ((L1 * L2 - M^2) * Itot) / L_loop`. -/
theorem m151_dc_conductance_split_vs_high_didt_inductive_split {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F)
    {Itot v_dc i1_dc i2_dc Phi i1_hf i2_hf : F}
    (hDC1    : v_dc = B.R1 * i1_dc)
    (hDC2    : v_dc = B.R2 * i2_dc)
    (hKCL_dc : i1_dc + i2_dc = Itot)
    (hRsum   : B.R1 + B.R2 ≠ 0)
    (hHF1    : Phi = B.L1 * i1_hf + B.M * i2_hf)
    (hHF2    : Phi = B.M * i1_hf + B.L2 * i2_hf)
    (hKCL_hf : i1_hf + i2_hf = Itot)
    (hLoop   : m151_loopL B ≠ 0) :
    i1_dc = m151_i1DC B Itot ∧
    i2_dc = m151_i2DC B Itot ∧
    i1_hf = m151_i1HF B Itot ∧
    i2_hf = m151_i2HF B Itot ∧
    Phi   = ((B.L1 * B.L2 - sq B.M) * Itot) / m151_loopL B := by
  -- 1. DC Conductance Split
  have hi2_from_dc : i2_dc = Itot - i1_dc := by
    calc
      i2_dc = (i1_dc + i2_dc) - i1_dc := by
        rw [add_comm i1_dc i2_dc, add_sub_cancel]
      _ = Itot - i1_dc := by rw [hKCL_dc]
  have hEqDC : B.R1 * i1_dc = B.R2 * (Itot - i1_dc) := by
    rw [← hi2_from_dc, ← hDC1, hDC2]
  have hSolveDC1 : (B.R1 + B.R2) * i1_dc = B.R2 * Itot := by
    rw [add_mul, hEqDC, mul_sub B.R2 Itot i1_dc, sub_add_cancel]
  have hi1_dc_eq : i1_dc = m151_i1DC B Itot :=
    (eq_div_iff_mul_eq hRsum).mpr hSolveDC1
  have hi2_dc_eq : i2_dc = m151_i2DC B Itot := by
    unfold m151_i2DC
    rw [hi2_from_dc, hi1_dc_eq]
    unfold m151_i1DC
    apply (eq_div_iff_mul_eq hRsum).mpr
    rw [mul_sub, mul_div_cancel_left _ hRsum, add_mul B.R1 B.R2 Itot, add_sub_cancel]

  -- 2. High-di/dt Flux-Linkage Inductive Split
  have hi2_from_hf : i2_hf = Itot - i1_hf := by
    calc
      i2_hf = (i1_hf + i2_hf) - i1_hf := by
        rw [add_comm i1_hf i2_hf, add_sub_cancel]
      _ = Itot - i1_hf := by rw [hKCL_hf]
  have hLoopDiff : (B.L1 * i1_hf + B.M * i2_hf) - (B.M * i1_hf + B.L2 * i2_hf) = 0 := by
    rw [← hHF1, ← hHF2, sub_self]
  have hLoopRearr : (B.L1 * i1_hf + B.M * i2_hf) - (B.M * i1_hf + B.L2 * i2_hf) =
      (B.L1 - B.M) * i1_hf - (B.L2 - B.M) * i2_hf := by
    rw [sub_eq_add_neg (B.L1 * i1_hf + B.M * i2_hf) _, neg_add]
    rw [add_add_add_comm (B.L1 * i1_hf) (B.M * i2_hf) (-(B.M * i1_hf)) (-(B.L2 * i2_hf))]
    rw [← sub_eq_add_neg (B.L1 * i1_hf) (B.M * i1_hf), ← sub_mul B.L1 B.M i1_hf]
    rw [← sub_eq_add_neg (B.M * i2_hf) (B.L2 * i2_hf), ← sub_mul B.M B.L2 i2_hf]
    rw [← neg_sub B.L2 B.M, neg_mul (B.L2 - B.M) i2_hf, ← sub_eq_add_neg]
  rw [hLoopRearr] at hLoopDiff
  have hEqHF : (B.L1 - B.M) * i1_hf = (B.L2 - B.M) * (Itot - i1_hf) := by
    rw [← hi2_from_hf]
    exact sub_eq_zero_iff.mp hLoopDiff

  have hLoopSum : (B.L1 - B.M) + (B.L2 - B.M) = m151_loopL B := by
    unfold m151_loopL
    rw [sub_add_sub_comm B.L1 B.M B.L2 B.M, m151_two_mul B.M]

  have hSolveHF1 : m151_loopL B * i1_hf = (B.L2 - B.M) * Itot := by
    rw [← hLoopSum, add_mul, hEqHF, mul_sub (B.L2 - B.M) Itot i1_hf, sub_add_cancel]

  have hi1_hf_eq : i1_hf = m151_i1HF B Itot :=
    (eq_div_iff_mul_eq hLoop).mpr hSolveHF1

  have hi2_hf_eq : i2_hf = m151_i2HF B Itot := by
    unfold m151_i2HF
    rw [hi2_from_hf, hi1_hf_eq]
    unfold m151_i1HF
    apply (eq_div_iff_mul_eq hLoop).mpr
    rw [mul_sub, mul_div_cancel_left _ hLoop, ← hLoopSum, add_mul, add_sub_cancel]

  have hPhi_eq : Phi = ((B.L1 * B.L2 - sq B.M) * Itot) / m151_loopL B := by
    rw [hHF1, hi1_hf_eq, hi2_hf_eq]
    unfold m151_i1HF m151_i2HF
    rw [m151_mul_div_assoc B.L1 _ _, m151_mul_div_assoc B.M _ _]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
    rw [← mul_assoc B.L1 (B.L2 - B.M) Itot, ← mul_assoc B.M (B.L1 - B.M) Itot, ← add_mul]
    have hDetId : B.L1 * (B.L2 - B.M) + B.M * (B.L1 - B.M) = B.L1 * B.L2 - sq B.M := by
      unfold sq
      rw [mul_sub B.L1 B.L2 B.M, mul_sub B.M B.L1 B.M, mul_comm B.M B.L1]
      rw [sub_add_sub_cancel (B.L1 * B.L2) (B.L1 * B.M) (B.M * B.M)]
    rw [hDetId]

  exact ⟨hi1_dc_eq, hi2_dc_eq, hi1_hf_eq, hi2_hf_eq, hPhi_eq⟩

-- ============================================================================
-- THEOREM 4: EMERGENT PROXIMITY BACKWARD CURRENT REVERSAL & >100% HOGGING IFF
-- ============================================================================
/-- **Theorem 4 (`m151_emergent_proximity_backward_current_reversal_iff`)**:
    On any passive positive-definite coupled busbar pair (`L1 > 0`, `L1 * L2 - M^2 > 0`)
    driven by positive total current `Itot > 0`:
    1. Outer busbar 1 reverses backward (`m151_i1HF B Itot < 0`) IF AND ONLY IF `L2 < M`!
    2. Inner busbar 2 hogs strictly MORE than 100% of total supply current
       (`Itot < m151_i2HF B Itot`) IF AND ONLY IF `L2 < M`!
    3. Whenever `L2 < M`, `M < L1` automatically (`L2 < M < L1`). -/
theorem m151_emergent_proximity_backward_current_reversal_iff {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F)
    {Itot : F}
    (hL1   : (0 : F) < B.L1)
    (hDet  : (0 : F) < B.L1 * B.L2 - sq B.M)
    (hItot : (0 : F) < Itot) :
    (B.L2 < B.M ↔ m151_i1HF B Itot < 0) ∧
    (B.L2 < B.M ↔ Itot < m151_i2HF B Itot) ∧
    (B.L2 < B.M → B.M < B.L1) := by
  have hLoopSuite := m151_positive_definite_coupled_loop_inductance_pos B hL1 hDet
  have hLoopPos := hLoopSuite.2.1
  have hLoopNe  := hLoopSuite.2.2.1
  have hL2Pos   := hLoopSuite.2.2.2

  have hNegI1 : -(m151_i1HF B Itot) = ((B.M - B.L2) * Itot) / m151_loopL B := by
    unfold m151_i1HF
    rw [div_eq_mul_inv, div_eq_mul_inv, ← neg_mul ((B.L2 - B.M) * Itot) (inv (m151_loopL B))]
    rw [← neg_mul (B.L2 - B.M) Itot, neg_sub B.L2 B.M]

  have hExcessI2 : m151_i2HF B Itot - Itot = ((B.M - B.L2) * Itot) / m151_loopL B := by
    unfold m151_i2HF
    apply (eq_div_iff_mul_eq hLoopNe).mpr
    rw [mul_sub, mul_div_cancel_left _ hLoopNe]
    have hLoopSplit : m151_loopL B = (B.L1 - B.M) - (B.M - B.L2) := by
      unfold m151_loopL
      rw [m151_two_mul B.M, sub_eq_add_neg (B.L1 + B.L2) (B.M + B.M), neg_add]
      rw [add_add_add_comm B.L1 B.L2 (-B.M) (-B.M)]
      rw [← sub_eq_add_neg B.L1 B.M, ← sub_eq_add_neg B.L2 B.M, ← neg_sub B.M B.L2, ← sub_eq_add_neg]
    rw [hLoopSplit, sub_mul (B.L1 - B.M) (B.M - B.L2) Itot]
    rw [sub_eq_add_neg ((B.L1 - B.M) * Itot) _, neg_sub, sub_eq_add_neg ((B.M - B.L2) * Itot) _]
    rw [add_comm ((B.M - B.L2) * Itot) _, ← add_assoc, add_neg_cancel, zero_add]

  have hIff1 : B.L2 < B.M ↔ m151_i1HF B Itot < 0 := by
    constructor
    · intro hLt
      have hNegPos : (0 : F) < -(m151_i1HF B Itot) := by
        rw [hNegI1]
        exact div_pos (OrderedField.mul_pos (sub_pos_of_lt hLt) hItot) hLoopPos
      have hStep := OrderedField.add_lt_add_left hNegPos (m151_i1HF B Itot)
      rw [add_zero, add_neg_cancel] at hStep
      exact hStep
    · intro hNeg
      have hNegPos : (0 : F) < -(m151_i1HF B Itot) := neg_pos_of_neg hNeg
      rw [hNegI1] at hNegPos
      have hMul1 := mul_lt_mul_of_pos_right hNegPos hLoopPos
      rw [zero_mul, div_mul_cancel _ hLoopNe] at hMul1
      have hMul2 := mul_lt_mul_of_pos_right hMul1 (inv_pos hItot)
      rw [zero_mul, mul_assoc (B.M - B.L2) Itot (inv Itot), mul_inv_cancel (ne_of_gt hItot), mul_one] at hMul2
      exact lt_of_sub_pos hMul2

  have hIff2 : B.L2 < B.M ↔ Itot < m151_i2HF B Itot := by
    constructor
    · intro hLt
      apply lt_of_sub_pos
      rw [hExcessI2]
      exact div_pos (OrderedField.mul_pos (sub_pos_of_lt hLt) hItot) hLoopPos
    · intro hGt
      have hDiffPos : (0 : F) < m151_i2HF B Itot - Itot := sub_pos_of_lt hGt
      rw [hExcessI2] at hDiffPos
      have hMul1 := mul_lt_mul_of_pos_right hDiffPos hLoopPos
      rw [zero_mul, div_mul_cancel _ hLoopNe] at hMul1
      have hMul2 := mul_lt_mul_of_pos_right hMul1 (inv_pos hItot)
      rw [zero_mul, mul_assoc (B.M - B.L2) Itot (inv Itot), mul_inv_cancel (ne_of_gt hItot), mul_one] at hMul2
      exact lt_of_sub_pos hMul2

  have hMltL1 : B.L2 < B.M → B.M < B.L1 := by
    intro hLt
    have hMPos : (0 : F) < B.M := OrderedField.lt_trans hL2Pos hLt
    have hMsqLtL1L2 : B.M * B.M < B.L1 * B.L2 := lt_of_sub_pos hDet
    have hL1L2LtL1M : B.L1 * B.L2 < B.L1 * B.M := mul_lt_mul_of_pos_left hLt hL1
    have hMsqLtL1M : B.M * B.M < B.L1 * B.M := OrderedField.lt_trans hMsqLtL1L2 hL1L2LtL1M
    have hCancelM := mul_lt_mul_of_pos_right hMsqLtL1M (inv_pos hMPos)
    rw [mul_assoc B.M B.M (inv B.M), mul_assoc B.L1 B.M (inv B.M)] at hCancelM
    rw [mul_inv_cancel (ne_of_gt hMPos), mul_one, mul_one] at hCancelM
    exact hCancelM

  exact ⟨hIff1, hIff2, hMltL1⟩

-- ============================================================================
-- THEOREM 5: SYMMETRIC SELF-INDUCTANCE FORBIDS BACKWARD CURRENT REVERSAL
-- ============================================================================
/-- **Theorem 5 (`m151_symmetric_self_inductance_forbids_backward_current`)**:
    If two coupled parallel busbars have equal self-inductance (`L1 = L2`) with `L1 > 0`
    and `L1 * L2 - M^2 > 0`, then `M < L2` strictly, and for every `Itot > 0` both high-`di/dt`
    currents split equally (`i1_HF = Itot / 2 > 0` and `i2_HF = Itot / 2 > 0`) — proving
    that proximity backward current reversal requires self-inductance asymmetry (`L1 ≠ L2`). -/
theorem m151_symmetric_self_inductance_forbids_backward_current {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F)
    {Itot : F}
    (hSym  : B.L1 = B.L2)
    (hL1   : (0 : F) < B.L1)
    (hDet  : (0 : F) < B.L1 * B.L2 - sq B.M)
    (hItot : (0 : F) < Itot) :
    B.M < B.L2 ∧
    m151_i1HF B Itot = Itot / 2 ∧
    m151_i2HF B Itot = Itot / 2 ∧
    (0 : F) < m151_i1HF B Itot := by
  have hL2Pos : (0 : F) < B.L2 := by
    rw [← hSym]
    exact hL1
  have hDiffSq : (B.L2 - B.M) * (B.L2 + B.M) = B.L1 * B.L2 - sq B.M := by
    rw [hSym]
    unfold sq
    calc
      (B.L2 - B.M) * (B.L2 + B.M)
        = (B.L2 - B.M) * B.L2 + (B.L2 - B.M) * B.M := mul_add (B.L2 - B.M) B.L2 B.M
      _ = (B.L2 * B.L2 - B.M * B.L2) + (B.L2 * B.M - B.M * B.M) := by rw [sub_mul, sub_mul]
      _ = (B.L2 * B.L2 - B.L2 * B.M) + (B.L2 * B.M - B.M * B.M) := by rw [mul_comm B.M B.L2]
      _ = B.L2 * B.L2 - B.M * B.M := sub_add_sub_cancel _ _ _
  have hMltL2 : B.M < B.L2 := by
    cases OrderedField.lt_trichotomy B.M B.L2 with
    | inl hlt => exact hlt
    | inr hrest =>
      have hL2leM : B.L2 ≤ B.M := by
        cases hrest with
        | inl heq =>
          rw [heq]
          exact le_refl B.L2
        | inr hgt => exact le_of_lt hgt
      have hMPos : (0 : F) < B.M := by
        cases (le_iff_lt_or_eq B.L2 B.M).mp hL2leM with
        | inl hlt => exact OrderedField.lt_trans hL2Pos hlt
        | inr heq =>
          rw [← heq]
          exact hL2Pos
      have hSumPos : (0 : F) < B.L2 + B.M := add_pos hL2Pos hMPos
      have hSubNN : (0 : F) ≤ B.M - B.L2 := hyst_sub_nonneg_iff.mpr hL2leM
      have hProdNN : (0 : F) ≤ (B.M - B.L2) * (B.L2 + B.M) :=
        mul_nonneg hSubNN (le_of_lt hSumPos)
      have hNegEq : -((B.L2 - B.M) * (B.L2 + B.M)) = (B.M - B.L2) * (B.L2 + B.M) := by
        rw [← neg_mul (B.L2 - B.M) (B.L2 + B.M), neg_sub]
      rw [← hNegEq, hDiffSq] at hProdNN
      have hNonpos := nonpos_of_neg_nonneg hProdNN
      exact False.elim ((hyst_not_lt_iff_le.mpr hNonpos) hDet)

  have hSubPos : (0 : F) < B.L2 - B.M := sub_pos_of_lt hMltL2
  have hSubNe : B.L2 - B.M ≠ 0 := ne_of_gt hSubPos
  have hLoopSym : m151_loopL B = 2 * (B.L2 - B.M) := by
    unfold m151_loopL
    rw [hSym, ← m151_two_mul B.L2, ← mul_sub 2 B.L2 B.M]

  have hi1 : m151_i1HF B Itot = Itot / 2 := by
    unfold m151_i1HF
    rw [hLoopSym]
    apply m151_div_eq_of_mul_eq (mul_ne_zero two_ne_zero hSubNe)
    calc
      (2 * (B.L2 - B.M)) * (Itot / 2)
        = (B.L2 - B.M) * (2 * (Itot / 2)) := by
            rw [mul_comm 2 (B.L2 - B.M), mul_assoc (B.L2 - B.M) 2 (Itot / 2)]
      _ = (B.L2 - B.M) * Itot := by rw [mul_div_cancel_left Itot two_ne_zero]

  have hi2 : m151_i2HF B Itot = Itot / 2 := by
    unfold m151_i2HF
    rw [hSym, ← hi1]
    rfl

  have hi1Pos : (0 : F) < m151_i1HF B Itot := by
    rw [hi1]
    exact div_pos hItot two_pos

  exact ⟨hMltL2, hi1, hi2, hi1Pos⟩

-- ============================================================================
-- THEOREM 6: EMERGENT SINUSOIDAL PHASOR SOLUTION FROM RAW BRANCH KCL
-- ============================================================================
/-- **Theorem 6 (`m151_emergent_sinusoidal_phasor_branch_currents`)**:
    From raw coupled RL sinusoidal phasor Ohm-Faraday equations at frequency `w`
    (`v_re = R1*i1_re - w*(L1*i1_im + M*i2_im)`, `v_im = R1*i1_im + w*(L1*i1_re + M*i2_re)`,
     `v_re = R2*i2_re - w*(M*i1_im + L2*i2_im)`, `v_im = R2*i2_im + w*(M*i1_re + L2*i2_re)`)
    and local parallel KCL (`i1_re + i2_re = Itot`, `i1_im + i2_im = 0`) with
    `(R1 + R2)^2 + (w * L_loop)^2 ≠ 0`, the four phasor components equal
    `(m151_i1PhasorRe, m151_i1PhasorIm, m151_i2PhasorRe, m151_i2PhasorIm)` uniquely. -/
theorem m151_emergent_sinusoidal_phasor_branch_currents {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F)
    {Itot w v_re v_im i1_re i1_im i2_re i2_im : F}
    (hV1_re : v_re = B.R1 * i1_re - w * (B.L1 * i1_im + B.M * i2_im))
    (hV1_im : v_im = B.R1 * i1_im + w * (B.L1 * i1_re + B.M * i2_re))
    (hV2_re : v_re = B.R2 * i2_re - w * (B.M * i1_im + B.L2 * i2_im))
    (hV2_im : v_im = B.R2 * i2_im + w * (B.M * i1_re + B.L2 * i2_re))
    (hKCL_re : i1_re + i2_re = Itot)
    (hKCL_im : i1_im + i2_im = 0)
    (hZ2Ne   : m151_loopImpedanceSq B w ≠ 0) :
    i1_re = m151_i1PhasorRe B Itot w ∧
    i1_im = m151_i1PhasorIm B Itot w ∧
    i2_re = m151_i2PhasorRe B Itot w ∧
    i2_im = m151_i2PhasorIm B Itot w := by
  have hi2_re_sub : i2_re = Itot - i1_re := by
    calc
      i2_re = (i1_re + i2_re) - i1_re := by rw [add_comm i1_re i2_re, add_sub_cancel]
      _ = Itot - i1_re := by rw [hKCL_re]
  have hi2_im_neg : i2_im = -i1_im := eq_neg_of_add_eq_zero hKCL_im

  have hLoopSum : (B.L1 - B.M) + (B.L2 - B.M) = m151_loopL B := by
    unfold m151_loopL
    rw [sub_add_sub_comm B.L1 B.M B.L2 B.M, m151_two_mul B.M]

  -- Real loop balance: (R1 + R2) * i1_re - (w * L_loop) * i1_im = R2 * Itot
  have hLoopRe : (B.R1 + B.R2) * i1_re - (w * m151_loopL B) * i1_im = B.R2 * Itot := by
    have hEqRe : B.R1 * i1_re - w * (B.L1 * i1_im + B.M * (-i1_im)) =
        B.R2 * (Itot - i1_re) - w * (B.M * i1_im + B.L2 * (-i1_im)) := by
      rw [← hi2_im_neg, ← hi2_re_sub, ← hV1_re, hV2_re]
    have hL1 : B.L1 * i1_im + B.M * (-i1_im) = (B.L1 - B.M) * i1_im := by
      rw [mul_neg B.M i1_im, ← sub_eq_add_neg, ← sub_mul]
    have hL2 : B.M * i1_im + B.L2 * (-i1_im) = -((B.L2 - B.M) * i1_im) := by
      rw [mul_neg B.L2 i1_im, ← sub_eq_add_neg, ← sub_mul, ← neg_sub B.L2 B.M, neg_mul]
    rw [hL1, hL2, mul_neg w _, sub_eq_add_neg (B.R2 * (Itot - i1_re)) _, neg_neg] at hEqRe
    have hZero : (B.R1 * i1_re - w * ((B.L1 - B.M) * i1_im)) -
        (B.R2 * (Itot - i1_re) + w * ((B.L2 - B.M) * i1_im)) = 0 :=
      sub_eq_zero_iff.mpr hEqRe
    have hRearr : (B.R1 * i1_re - w * ((B.L1 - B.M) * i1_im)) -
        (B.R2 * (Itot - i1_re) + w * ((B.L2 - B.M) * i1_im)) =
        ((B.R1 + B.R2) * i1_re - (w * m151_loopL B) * i1_im) - B.R2 * Itot := by
      rw [mul_sub B.R2 Itot i1_re]
      rw [← mul_assoc w (B.L1 - B.M) i1_im, ← mul_assoc w (B.L2 - B.M) i1_im]
      rw [sub_eq_add_neg (B.R1 * i1_re - _) _, neg_add]
      rw [sub_eq_add_neg (B.R1 * i1_re) _, sub_eq_add_neg (B.R2 * Itot) (B.R2 * i1_re)]
      rw [neg_add, neg_neg]
      rw [add_add_add_comm (B.R1 * i1_re) (-((w * (B.L1 - B.M)) * i1_im))
            (-(B.R2 * Itot) + B.R2 * i1_re) (-((w * (B.L2 - B.M)) * i1_im))]
      rw [add_comm (-(B.R2 * Itot)) (B.R2 * i1_re)]
      rw [← add_assoc (B.R1 * i1_re) (B.R2 * i1_re) (-(B.R2 * Itot)), ← add_mul B.R1 B.R2 i1_re]
      rw [← neg_add ((w * (B.L1 - B.M)) * i1_im) ((w * (B.L2 - B.M)) * i1_im)]
      rw [← add_mul (w * (B.L1 - B.M)) (w * (B.L2 - B.M)) i1_im]
      rw [← mul_add w (B.L1 - B.M) (B.L2 - B.M), hLoopSum]
      rw [add_assoc ((B.R1 + B.R2) * i1_re) (-(B.R2 * Itot)) (-((w * m151_loopL B) * i1_im))]
      rw [add_comm (-(B.R2 * Itot)) (-((w * m151_loopL B) * i1_im))]
      rw [← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [hRearr] at hZero
    exact sub_eq_zero_iff.mp hZero

  -- Imag loop balance: (w * L_loop) * i1_re + (R1 + R2) * i1_im = (w * (L2 - M)) * Itot
  have hLoopIm : (w * m151_loopL B) * i1_re + (B.R1 + B.R2) * i1_im = (w * (B.L2 - B.M)) * Itot := by
    have hEqIm : B.R1 * i1_im + w * (B.L1 * i1_re + B.M * (Itot - i1_re)) =
        B.R2 * (-i1_im) + w * (B.M * i1_re + B.L2 * (Itot - i1_re)) := by
      rw [← hi2_im_neg, ← hi2_re_sub, ← hV1_im, hV2_im]
    have hM1 : B.L1 * i1_re + B.M * (Itot - i1_re) = (B.L1 - B.M) * i1_re + B.M * Itot := by
      rw [mul_sub B.M Itot i1_re, add_comm (B.L1 * i1_re) (B.M * Itot - B.M * i1_re), sub_eq_add_neg]
      rw [add_assoc (B.M * Itot) (-(B.M * i1_re)) (B.L1 * i1_re)]
      rw [add_comm (-(B.M * i1_re)) (B.L1 * i1_re), ← sub_eq_add_neg (B.L1 * i1_re) (B.M * i1_re)]
      rw [← sub_mul B.L1 B.M i1_re, add_comm (B.M * Itot) _]
    have hM2 : B.M * i1_re + B.L2 * (Itot - i1_re) = B.L2 * Itot - (B.L2 - B.M) * i1_re := by
      rw [mul_sub B.L2 Itot i1_re, sub_eq_add_neg (B.L2 * Itot) (B.L2 * i1_re)]
      rw [add_comm (B.M * i1_re) _, add_assoc (B.L2 * Itot) (-(B.L2 * i1_re)) (B.M * i1_re)]
      rw [add_comm (-(B.L2 * i1_re)) (B.M * i1_re), ← sub_eq_add_neg (B.M * i1_re) (B.L2 * i1_re)]
      rw [← sub_mul B.M B.L2 i1_re, ← neg_sub B.L2 B.M, neg_mul, ← sub_eq_add_neg]
    rw [hM1, hM2, mul_neg B.R2 i1_im, mul_add w _ (B.M * Itot), mul_sub w (B.L2 * Itot) _] at hEqIm
    have hZero : (B.R1 * i1_im + (w * ((B.L1 - B.M) * i1_re) + w * (B.M * Itot))) -
        (-(B.R2 * i1_im) + (w * (B.L2 * Itot) - w * ((B.L2 - B.M) * i1_re))) = 0 :=
      sub_eq_zero_iff.mpr hEqIm
    have hRearr : (B.R1 * i1_im + (w * ((B.L1 - B.M) * i1_re) + w * (B.M * Itot))) -
        (-(B.R2 * i1_im) + (w * (B.L2 * Itot) - w * ((B.L2 - B.M) * i1_re))) =
        ((w * m151_loopL B) * i1_re + (B.R1 + B.R2) * i1_im) - (w * (B.L2 - B.M)) * Itot := by
      rw [sub_eq_add_neg _ (-(B.R2 * i1_im) + _), neg_add, neg_neg, neg_sub]
      rw [sub_eq_add_neg (w * ((B.L2 - B.M) * i1_re)) (w * (B.L2 * Itot))]
      rw [add_add_add_comm (B.R1 * i1_im) (w * ((B.L1 - B.M) * i1_re) + w * (B.M * Itot))
            (B.R2 * i1_im) (w * ((B.L2 - B.M) * i1_re) + -(w * (B.L2 * Itot)))]
      rw [← add_mul B.R1 B.R2 i1_im]
      rw [add_add_add_comm (w * ((B.L1 - B.M) * i1_re)) (w * (B.M * Itot))
            (w * ((B.L2 - B.M) * i1_re)) (-(w * (B.L2 * Itot)))]
      rw [← mul_assoc w (B.L1 - B.M) i1_re, ← mul_assoc w (B.L2 - B.M) i1_re]
      rw [← add_mul (w * (B.L1 - B.M)) (w * (B.L2 - B.M)) i1_re]
      rw [← mul_add w (B.L1 - B.M) (B.L2 - B.M), hLoopSum]
      rw [← sub_eq_add_neg (w * (B.M * Itot)) (w * (B.L2 * Itot)), ← mul_sub w (B.M * Itot) (B.L2 * Itot)]
      rw [← sub_mul B.M B.L2 Itot, ← neg_sub B.L2 B.M, neg_mul (B.L2 - B.M) Itot]
      rw [mul_neg w ((B.L2 - B.M) * Itot), ← mul_assoc w (B.L2 - B.M) Itot]
      rw [← add_assoc ((B.R1 + B.R2) * i1_im) ((w * m151_loopL B) * i1_re) _]
      rw [add_comm ((B.R1 + B.R2) * i1_im) ((w * m151_loopL B) * i1_re), ← sub_eq_add_neg]
    rw [hRearr] at hZero
    exact sub_eq_zero_iff.mp hZero

  -- Eliminate i1_im to get i1_re
  have hSolveRe : m151_loopImpedanceSq B w * i1_re =
      (B.R2 * (B.R1 + B.R2) + sq w * ((B.L2 - B.M) * m151_loopL B)) * Itot := by
    have hComb : (B.R1 + B.R2) * ((B.R1 + B.R2) * i1_re - (w * m151_loopL B) * i1_im) +
        (w * m151_loopL B) * ((w * m151_loopL B) * i1_re + (B.R1 + B.R2) * i1_im) =
        (B.R1 + B.R2) * (B.R2 * Itot) + (w * m151_loopL B) * ((w * (B.L2 - B.M)) * Itot) := by
      rw [hLoopRe, hLoopIm]
    have hLHS : (B.R1 + B.R2) * ((B.R1 + B.R2) * i1_re - (w * m151_loopL B) * i1_im) +
        (w * m151_loopL B) * ((w * m151_loopL B) * i1_re + (B.R1 + B.R2) * i1_im) =
        m151_loopImpedanceSq B w * i1_re := by
      unfold m151_loopImpedanceSq sq
      rw [mul_sub, mul_add]
      rw [← mul_assoc (B.R1 + B.R2) (B.R1 + B.R2) i1_re]
      rw [← mul_assoc (w * m151_loopL B) (w * m151_loopL B) i1_re]
      rw [← mul_assoc (B.R1 + B.R2) (w * m151_loopL B) i1_im]
      rw [← mul_assoc (w * m151_loopL B) (B.R1 + B.R2) i1_im]
      rw [mul_comm (w * m151_loopL B) (B.R1 + B.R2)]
      have hCancelMid : ∀ (A C B0 : F), (A - C) + (B0 + C) = A + B0 := by
        intro A C B0
        rw [add_comm B0 C, ← add_assoc (A - C) C B0, sub_add_cancel]
      rw [hCancelMid, ← add_mul]
    have hRHS : (B.R1 + B.R2) * (B.R2 * Itot) + (w * m151_loopL B) * ((w * (B.L2 - B.M)) * Itot) =
        (B.R2 * (B.R1 + B.R2) + sq w * ((B.L2 - B.M) * m151_loopL B)) * Itot := by
      unfold sq
      rw [← mul_assoc (B.R1 + B.R2) B.R2 Itot, mul_comm (B.R1 + B.R2) B.R2]
      rw [← mul_assoc (w * m151_loopL B) (w * (B.L2 - B.M)) Itot]
      rw [mul_mul_mul_comm w (m151_loopL B) w (B.L2 - B.M), mul_comm (m151_loopL B) (B.L2 - B.M)]
      rw [← add_mul]
    rw [hLHS, hRHS] at hComb
    exact hComb

  -- Eliminate i1_re to get i1_im
  have hSolveIm : m151_loopImpedanceSq B w * i1_im =
      (w * m151_timeConstMismatch B) * Itot := by
    have hComb : (B.R1 + B.R2) * ((w * m151_loopL B) * i1_re + (B.R1 + B.R2) * i1_im) -
        (w * m151_loopL B) * ((B.R1 + B.R2) * i1_re - (w * m151_loopL B) * i1_im) =
        (B.R1 + B.R2) * ((w * (B.L2 - B.M)) * Itot) - (w * m151_loopL B) * (B.R2 * Itot) := by
      rw [hLoopRe, hLoopIm]
    have hLHS : (B.R1 + B.R2) * ((w * m151_loopL B) * i1_re + (B.R1 + B.R2) * i1_im) -
        (w * m151_loopL B) * ((B.R1 + B.R2) * i1_re - (w * m151_loopL B) * i1_im) =
        m151_loopImpedanceSq B w * i1_im := by
      unfold m151_loopImpedanceSq sq
      rw [mul_add, mul_sub]
      rw [← mul_assoc (B.R1 + B.R2) (w * m151_loopL B) i1_re]
      rw [← mul_assoc (w * m151_loopL B) (B.R1 + B.R2) i1_re]
      rw [mul_comm (w * m151_loopL B) (B.R1 + B.R2)]
      rw [← mul_assoc (B.R1 + B.R2) (B.R1 + B.R2) i1_im]
      rw [← mul_assoc (w * m151_loopL B) (w * m151_loopL B) i1_im]
      have hCancelL : ∀ (C A B0 : F), (C + A) - (C - B0) = A + B0 := by
        intro C A B0
        rw [sub_eq_add_neg (C + A) (C - B0), sub_eq_add_neg C B0, neg_add, neg_neg]
        rw [add_add_add_comm C A (-C) B0, add_neg_cancel, zero_add]
      rw [hCancelL, ← add_mul]
    have hRHS : (B.R1 + B.R2) * ((w * (B.L2 - B.M)) * Itot) - (w * m151_loopL B) * (B.R2 * Itot) =
        (w * m151_timeConstMismatch B) * Itot := by
      rw [← mul_assoc (B.R1 + B.R2) (w * (B.L2 - B.M)) Itot]
      rw [← mul_assoc (w * m151_loopL B) B.R2 Itot, ← sub_mul]
      have hCoeff : (B.R1 + B.R2) * (w * (B.L2 - B.M)) - (w * m151_loopL B) * B.R2 =
          w * m151_timeConstMismatch B := by
        rw [← mul_assoc (B.R1 + B.R2) w (B.L2 - B.M), mul_comm (B.R1 + B.R2) w]
        rw [mul_assoc w (B.R1 + B.R2) (B.L2 - B.M), mul_assoc w (m151_loopL B) B.R2]
        rw [← mul_sub w _ _]
        unfold m151_timeConstMismatch
        rw [← hLoopSum, add_mul B.R1 B.R2 (B.L2 - B.M), add_mul (B.L1 - B.M) (B.L2 - B.M) B.R2]
        rw [mul_comm (B.L1 - B.M) B.R2, mul_comm (B.L2 - B.M) B.R2]
        have hCancelR : ∀ (X Z Y : F), (X + Z) - (Y + Z) = X - Y := by
          intro X Z Y
          rw [sub_eq_add_neg (X + Z) (Y + Z), neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
        rw [hCancelR]
      rw [hCoeff]
    rw [hLHS, hRHS] at hComb
    exact hComb

  have hi1_re_eq : i1_re = m151_i1PhasorRe B Itot w :=
    (eq_div_iff_mul_eq hZ2Ne).mpr hSolveRe
  have hi1_im_eq : i1_im = m151_i1PhasorIm B Itot w :=
    (eq_div_iff_mul_eq hZ2Ne).mpr hSolveIm

  have hi2_re_eq : i2_re = m151_i2PhasorRe B Itot w := by
    unfold m151_i2PhasorRe
    rw [hi2_re_sub, hi1_re_eq]
    unfold m151_i1PhasorRe
    apply (eq_div_iff_mul_eq hZ2Ne).mpr
    rw [mul_sub, mul_div_cancel_left _ hZ2Ne, ← sub_mul]
    have hZSub : m151_loopImpedanceSq B w -
        (B.R2 * (B.R1 + B.R2) + sq w * ((B.L2 - B.M) * m151_loopL B)) =
        B.R1 * (B.R1 + B.R2) + sq w * ((B.L1 - B.M) * m151_loopL B) := by
      unfold m151_loopImpedanceSq sq
      have hW : (w * m151_loopL B) * (w * m151_loopL B) =
          (w * w) * (((B.L1 - B.M) + (B.L2 - B.M)) * m151_loopL B) := by
        rw [hLoopSum, mul_mul_mul_comm w (m151_loopL B) w (m151_loopL B)]
      rw [hW, add_mul B.R1 B.R2 (B.R1 + B.R2), add_mul (B.L1 - B.M) (B.L2 - B.M) (m151_loopL B)]
      rw [mul_add (w * w) _ _]
      rw [add_add_add_comm (B.R1 * (B.R1 + B.R2)) (B.R2 * (B.R1 + B.R2)) _ _]
      rw [add_sub_cancel]
    rw [hZSub]

  have hi2_im_eq : i2_im = m151_i2PhasorIm B Itot w := by
    unfold m151_i2PhasorIm
    rw [hi2_im_neg, hi1_im_eq]

  exact ⟨hi1_re_eq, hi1_im_eq, hi2_re_eq, hi2_im_eq⟩

-- ============================================================================
-- THEOREM 7: SINUSOIDAL EXCESS AC COPPER LOSS LAGRANGE IDENTITY
-- ============================================================================
/-- **Theorem 7 (`m151_sinusoidal_excess_ac_copper_loss_lagrange_identity`)**:
    Exact closed-form proximity circulating excess AC copper dissipation over DC copper loss
    at angular frequency `w`:
    `P_AC - P_DC = ((Itot^2 * w^2) * (R1 * (L2 - M) - R2 * (L1 - M))^2) / ((R1 + R2) * ((R1 + R2)^2 + (w * L_loop)^2)) ≥ 0`. -/
theorem m151_sinusoidal_excess_ac_copper_loss_lagrange_identity {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F)
    (Itot w : F)
    (hR1 : (0 : F) < B.R1)
    (hR2 : (0 : F) < B.R2) :
    let i1_re := m151_i1PhasorRe B Itot w
    let i1_im := m151_i1PhasorIm B Itot w
    let i2_re := m151_i2PhasorRe B Itot w
    let i2_im := m151_i2PhasorIm B Itot w
    m151_acCopperLoss B i1_re i1_im i2_re i2_im - m151_dcCopperLoss B Itot =
      ((sq Itot * sq w) * sq (B.R1 * (B.L2 - B.M) - B.R2 * (B.L1 - B.M))) /
        ((B.R1 + B.R2) * (sq (B.R1 + B.R2) + sq (w * m151_loopL B))) ∧
    (0 : F) ≤ m151_acCopperLoss B i1_re i1_im i2_re i2_im - m151_dcCopperLoss B Itot := by
  intro i1_re i1_im i2_re i2_im
  have hRsumPos : (0 : F) < B.R1 + B.R2 := add_pos hR1 hR2
  have hRsumNe  : B.R1 + B.R2 ≠ 0 := ne_of_gt hRsumPos
  have hZ2Pos   : (0 : F) < m151_loopImpedanceSq B w := by
    unfold m151_loopImpedanceSq
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hRsumNe) (sq_nonneg _)
  have hZ2Ne    : m151_loopImpedanceSq B w ≠ 0 := ne_of_gt hZ2Pos

  have hLoopSum : (B.L1 - B.M) + (B.L2 - B.M) = m151_loopL B := by
    unfold m151_loopL
    rw [sub_add_sub_comm B.L1 B.M B.L2 B.M, m151_two_mul B.M]

  have hSumRe : i1_re + i2_re = Itot := by
    show m151_i1PhasorRe B Itot w + m151_i2PhasorRe B Itot w = Itot
    unfold m151_i1PhasorRe m151_i2PhasorRe
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv, ← add_mul _ _ Itot]
    have hZ : (B.R2 * (B.R1 + B.R2) + sq w * ((B.L2 - B.M) * m151_loopL B)) +
        (B.R1 * (B.R1 + B.R2) + sq w * ((B.L1 - B.M) * m151_loopL B)) =
        m151_loopImpedanceSq B w := by
      unfold m151_loopImpedanceSq sq
      rw [add_add_add_comm, ← add_mul B.R2 B.R1 (B.R1 + B.R2), add_comm B.R2 B.R1]
      rw [← mul_add (w * w) _ _, ← add_mul (B.L2 - B.M) (B.L1 - B.M) (m151_loopL B)]
      rw [add_comm (B.L2 - B.M) (B.L1 - B.M), hLoopSum]
      rw [mul_mul_mul_comm w (m151_loopL B) w (m151_loopL B)]
    rw [hZ]
    exact m151_mul_div_cancel_left_num Itot hZ2Ne

  have hWeightedDiffRe : B.R1 * i1_re - B.R2 * i2_re =
      (((sq w * m151_loopL B) * m151_timeConstMismatch B) * Itot) /
        m151_loopImpedanceSq B w := by
    show B.R1 * m151_i1PhasorRe B Itot w - B.R2 * m151_i2PhasorRe B Itot w = _
    unfold m151_i1PhasorRe m151_i2PhasorRe
    rw [m151_mul_div_assoc B.R1 _ _, m151_mul_div_assoc B.R2 _ _]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
    rw [← mul_assoc B.R1 _ Itot, ← mul_assoc B.R2 _ Itot, ← sub_mul]
    have hCoeff : B.R1 * (B.R2 * (B.R1 + B.R2) + sq w * ((B.L2 - B.M) * m151_loopL B)) -
        B.R2 * (B.R1 * (B.R1 + B.R2) + sq w * ((B.L1 - B.M) * m151_loopL B)) =
        (sq w * m151_loopL B) * m151_timeConstMismatch B := by
      rw [mul_add B.R1 (B.R2 * (B.R1 + B.R2)) _, mul_add B.R2 (B.R1 * (B.R1 + B.R2)) _]
      have hSame : B.R2 * (B.R1 * (B.R1 + B.R2)) = B.R1 * (B.R2 * (B.R1 + B.R2)) := by
        rw [← mul_assoc B.R2 B.R1 _, mul_comm B.R2 B.R1, mul_assoc]
      rw [hSame]
      have hCancelL : ∀ (Z X Y : F), (Z + X) - (Z + Y) = X - Y := by
        intro Z X Y
        rw [sub_eq_add_neg (Z + X) (Z + Y), neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
      rw [hCancelL]
      have h1 : B.R1 * (sq w * ((B.L2 - B.M) * m151_loopL B)) =
          (sq w * m151_loopL B) * (B.R1 * (B.L2 - B.M)) := by
        rw [mul_comm (B.L2 - B.M) (m151_loopL B), ← mul_assoc (sq w) (m151_loopL B) (B.L2 - B.M)]
        rw [← mul_assoc B.R1 (sq w * m151_loopL B) (B.L2 - B.M)]
        rw [mul_comm B.R1 (sq w * m151_loopL B), mul_assoc]
      have h2 : B.R2 * (sq w * ((B.L1 - B.M) * m151_loopL B)) =
          (sq w * m151_loopL B) * (B.R2 * (B.L1 - B.M)) := by
        rw [mul_comm (B.L1 - B.M) (m151_loopL B), ← mul_assoc (sq w) (m151_loopL B) (B.L1 - B.M)]
        rw [← mul_assoc B.R2 (sq w * m151_loopL B) (B.L1 - B.M)]
        rw [mul_comm B.R2 (sq w * m151_loopL B), mul_assoc]
      rw [h1, h2, ← mul_sub]
      rfl
    rw [hCoeff]

  have hScaledLoss : (B.R1 + B.R2) * (m151_acCopperLoss B i1_re i1_im i2_re i2_im - m151_dcCopperLoss B Itot) =
      sq (B.R1 * i1_re - B.R2 * i2_re) + sq (B.R1 + B.R2) * sq i1_im := by
    unfold m151_acCopperLoss m151_dcCopperLoss
    rw [mul_sub, mul_div_cancel_left _ hRsumNe]
    have hSplitAC : B.R1 * (sq i1_re + sq i1_im) + B.R2 * (sq i2_re + sq i2_im) =
        (B.R1 * sq i1_re + B.R2 * sq i2_re) + (B.R1 + B.R2) * sq i1_im := by
      have hi2Sq : sq i2_im = sq i1_im := m151_sq_neg i1_im
      rw [hi2Sq, mul_add B.R1 _ _, mul_add B.R2 _ _, add_add_add_comm, ← add_mul B.R1 B.R2 (sq i1_im)]
    rw [hSplitAC, mul_add (B.R1 + B.R2) _ _]
    rw [m151_dual_lagrange_squares B.R1 B.R2 i1_re i2_re, hSumRe]
    have hSubL : ∀ (Z X Y : F), ((Z + X) + Y) - Z = X + Y := by
      intro Z X Y
      rw [add_comm Z X, add_assoc X Z Y, add_comm Z Y, ← add_assoc X Y Z, add_sub_cancel]
    rw [hSubL, ← mul_assoc (B.R1 + B.R2) (B.R1 + B.R2) (sq i1_im)]
    rfl

  have hNumCombine : sq (B.R1 * i1_re - B.R2 * i2_re) + sq (B.R1 + B.R2) * sq i1_im =
      ((sq Itot * sq w) * sq (m151_timeConstMismatch B)) / m151_loopImpedanceSq B w := by
    have hi1_im_def : i1_im = ((w * m151_timeConstMismatch B) * Itot) / m151_loopImpedanceSq B w := rfl
    rw [hWeightedDiffRe, hi1_im_def]
    rw [m151_sq_div _ hZ2Ne, m151_sq_div _ hZ2Ne, m151_mul_div_assoc (sq (B.R1 + B.R2)) _ _]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
    have hCommonFactor :
        sq (((sq w * m151_loopL B) * m151_timeConstMismatch B) * Itot) +
        sq (B.R1 + B.R2) * sq ((w * m151_timeConstMismatch B) * Itot) =
        m151_loopImpedanceSq B w * ((sq Itot * sq w) * sq (m151_timeConstMismatch B)) := by
      have hSqMul : ∀ (x y : F), sq (x * y) = sq x * sq y := by
        intro x y
        unfold sq
        exact mul_mul_mul_comm x y x y
      rw [hSqMul ((sq w * m151_loopL B) * m151_timeConstMismatch B) Itot]
      rw [hSqMul (sq w * m151_loopL B) (m151_timeConstMismatch B)]
      rw [hSqMul (w * m151_timeConstMismatch B) Itot]
      rw [hSqMul w (m151_timeConstMismatch B)]
      have hW4 : sq (sq w * m151_loopL B) = sq (w * m151_loopL B) * sq w := by
        rw [hSqMul (sq w) (m151_loopL B), hSqMul w (m151_loopL B)]
        unfold sq
        rw [mul_assoc (w * w) (w * w) _, mul_comm (w * w) (m151_loopL B * m151_loopL B)]
        rw [← mul_assoc (w * w) (m151_loopL B * m151_loopL B) (w * w), mul_comm (w * w) (m151_loopL B * m151_loopL B)]
      rw [hW4]
      have hT1 : ((sq (w * m151_loopL B) * sq w) * sq (m151_timeConstMismatch B)) * sq Itot =
          sq (w * m151_loopL B) * ((sq Itot * sq w) * sq (m151_timeConstMismatch B)) := by
        rw [mul_assoc (sq (w * m151_loopL B)) (sq w) (sq (m151_timeConstMismatch B))]
        rw [mul_assoc (sq (w * m151_loopL B)) _ (sq Itot)]
        rw [mul_comm (sq w * sq (m151_timeConstMismatch B)) (sq Itot)]
        rw [← mul_assoc (sq Itot) (sq w) (sq (m151_timeConstMismatch B))]
      have hT2 : sq (B.R1 + B.R2) * ((sq w * sq (m151_timeConstMismatch B)) * sq Itot) =
          sq (B.R1 + B.R2) * ((sq Itot * sq w) * sq (m151_timeConstMismatch B)) := by
        rw [mul_comm (sq w * sq (m151_timeConstMismatch B)) (sq Itot)]
        rw [← mul_assoc (sq Itot) (sq w) (sq (m151_timeConstMismatch B))]
      rw [hT1, hT2, ← add_mul, add_comm (sq (w * m151_loopL B)) (sq (B.R1 + B.R2))]
      rfl
    rw [hCommonFactor]
    unfold sq
    apply m151_div_eq_of_mul_eq (mul_ne_zero hZ2Ne hZ2Ne)
    calc
      (m151_loopImpedanceSq B w * m151_loopImpedanceSq B w) *
        ((((Itot * Itot) * (w * w)) * (m151_timeConstMismatch B * m151_timeConstMismatch B)) /
          m151_loopImpedanceSq B w)
        = m151_loopImpedanceSq B w *
            (m151_loopImpedanceSq B w *
              ((((Itot * Itot) * (w * w)) * (m151_timeConstMismatch B * m151_timeConstMismatch B)) /
                m151_loopImpedanceSq B w)) := mul_assoc _ _ _
      _ = m151_loopImpedanceSq B w *
            (((Itot * Itot) * (w * w)) * (m151_timeConstMismatch B * m151_timeConstMismatch B)) := by
            rw [mul_div_cancel_left _ hZ2Ne]

  have hMain : m151_acCopperLoss B i1_re i1_im i2_re i2_im - m151_dcCopperLoss B Itot =
      ((sq Itot * sq w) * sq (B.R1 * (B.L2 - B.M) - B.R2 * (B.L1 - B.M))) /
        ((B.R1 + B.R2) * (sq (B.R1 + B.R2) + sq (w * m151_loopL B))) := by
    apply (eq_div_iff_mul_eq (mul_ne_zero hRsumNe hZ2Ne)).mpr
    calc
      ((B.R1 + B.R2) * (sq (B.R1 + B.R2) + sq (w * m151_loopL B))) *
        (m151_acCopperLoss B i1_re i1_im i2_re i2_im - m151_dcCopperLoss B Itot)
        = (sq (B.R1 + B.R2) + sq (w * m151_loopL B)) *
            ((B.R1 + B.R2) * (m151_acCopperLoss B i1_re i1_im i2_re i2_im - m151_dcCopperLoss B Itot)) := by
            rw [mul_comm (B.R1 + B.R2) _, mul_assoc]
      _ = m151_loopImpedanceSq B w *
            (((sq Itot * sq w) * sq (m151_timeConstMismatch B)) / m151_loopImpedanceSq B w) := by
            rw [hScaledLoss, hNumCombine]
            rfl
      _ = (sq Itot * sq w) * sq (B.R1 * (B.L2 - B.M) - B.R2 * (B.L1 - B.M)) :=
            mul_div_cancel_left _ hZ2Ne

  have hNN : (0 : F) ≤ m151_acCopperLoss B i1_re i1_im i2_re i2_im - m151_dcCopperLoss B Itot := by
    rw [hMain, div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg Itot) (sq_nonneg w)) (sq_nonneg _))
      (le_of_lt (inv_pos (OrderedField.mul_pos hRsumPos hZ2Pos)))

  exact ⟨hMain, hNN⟩

-- ============================================================================
-- THEOREM 8: TIME-CONSTANT-MATCHED ASYMMETRIC BUSBAR ZERO EXCESS AC LOSS
-- ============================================================================
/-- **Theorem 8 (`m151_time_constant_matched_asymmetric_busbar_zero_excess_ac_loss`)**:
    For asymmetric coupled busbars (`R1, R2 > 0`) satisfying the coupled RL time-constant
    matching condition `R1 * (L2 - M) = R2 * (L1 - M)`, quadrature circulating current vanishes
    (`i1_im = 0, i2_im = 0`), excess AC proximity copper loss vanishes across ALL frequencies `w`
    (`P_AC = P_DC`), and DC and high-`di/dt` current splits coincide (`i1_DC = i1_HF`). -/
theorem m151_time_constant_matched_asymmetric_busbar_zero_excess_ac_loss {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F)
    (Itot w : F)
    (hR1    : (0 : F) < B.R1)
    (hR2    : (0 : F) < B.R2)
    (hLoop  : m151_loopL B ≠ 0)
    (hMatch : B.R1 * (B.L2 - B.M) = B.R2 * (B.L1 - B.M)) :
    m151_i1PhasorIm B Itot w = 0 ∧
    m151_i2PhasorIm B Itot w = 0 ∧
    m151_acCopperLoss B (m151_i1PhasorRe B Itot w) (m151_i1PhasorIm B Itot w)
      (m151_i2PhasorRe B Itot w) (m151_i2PhasorIm B Itot w) - m151_dcCopperLoss B Itot = 0 ∧
    m151_i1DC B Itot = m151_i1HF B Itot := by
  have hMismatch0 : m151_timeConstMismatch B = 0 := by
    unfold m151_timeConstMismatch
    exact sub_eq_zero_iff.mpr hMatch

  have hi1Im0 : m151_i1PhasorIm B Itot w = 0 := by
    unfold m151_i1PhasorIm
    rw [hMismatch0, mul_zero, zero_mul, div_eq_mul_inv, zero_mul]

  have hi2Im0 : m151_i2PhasorIm B Itot w = 0 := by
    unfold m151_i2PhasorIm
    rw [hi1Im0, neg_zero]

  have hLoss0 : m151_acCopperLoss B (m151_i1PhasorRe B Itot w) (m151_i1PhasorIm B Itot w)
      (m151_i2PhasorRe B Itot w) (m151_i2PhasorIm B Itot w) - m151_dcCopperLoss B Itot = 0 := by
    have hId := (m151_sinusoidal_excess_ac_copper_loss_lagrange_identity B Itot w hR1 hR2).1
    rw [hId]
    have hSub0 : B.R1 * (B.L2 - B.M) - B.R2 * (B.L1 - B.M) = 0 := hMismatch0
    rw [hSub0]
    unfold sq
    rw [mul_zero, mul_zero, div_eq_mul_inv, zero_mul]

  have hRsumNe : B.R1 + B.R2 ≠ 0 := ne_of_gt (add_pos hR1 hR2)
  have hSplitEq : m151_i1DC B Itot = m151_i1HF B Itot := by
    unfold m151_i1DC m151_i1HF
    apply m151_div_eq_of_mul_eq hRsumNe
    apply eq_of_mul_right_cancel hLoop
    calc
      ((B.R1 + B.R2) * (((B.L2 - B.M) * Itot) / m151_loopL B)) * m151_loopL B
        = (B.R1 + B.R2) * ((((B.L2 - B.M) * Itot) / m151_loopL B) * m151_loopL B) :=
            mul_assoc _ _ _
      _ = ((B.R1 + B.R2) * (B.L2 - B.M)) * Itot := by
            rw [div_mul_cancel _ hLoop, ← mul_assoc]
      _ = (B.R2 * m151_loopL B) * Itot := by
            have hCross : (B.R1 + B.R2) * (B.L2 - B.M) = B.R2 * m151_loopL B := by
              rw [add_mul, hMatch, ← mul_add B.R2 (B.L1 - B.M) (B.L2 - B.M)]
              unfold m151_loopL
              rw [sub_add_sub_comm B.L1 B.M B.L2 B.M, m151_two_mul B.M]
            rw [hCross]
      _ = (B.R2 * Itot) * m151_loopL B := by
            rw [mul_assoc B.R2 (m151_loopL B) Itot, mul_comm (m151_loopL B) Itot, ← mul_assoc]

  exact ⟨hi1Im0, hi2Im0, hLoss0, hSplitEq⟩

-- ============================================================================
-- THEOREM 9: PROXIMITY REVERSAL (M > L2) FORBIDS ANY PASSIVE RESISTIVE CURE
-- ============================================================================
/-- **Theorem 9 (`m151_backward_reversal_forbids_passive_resistive_tapering_cure`)**:
    In the proximity backward-reversal regime (`L2 < M`, `L1 > 0`, `L1 * L2 - M^2 > 0`),
    NO choice of positive passive branch resistances (`R1 > 0, R2 > 0`) can ever match
    coupled RL time constants (`R1 * (L2 - M) < R2 * (L1 - M)`), forcing strictly positive
    excess AC copper loss (`P_AC - P_DC > 0`) at every non-zero frequency `w ≠ 0` and
    `Itot ≠ 0` — proving topological trace transposition is strictly required! -/
theorem m151_backward_reversal_forbids_passive_resistive_tapering_cure {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F)
    {Itot w : F}
    (hR1   : (0 : F) < B.R1)
    (hR2   : (0 : F) < B.R2)
    (hL1   : (0 : F) < B.L1)
    (hDet  : (0 : F) < B.L1 * B.L2 - sq B.M)
    (hRev  : B.L2 < B.M)
    (hItot : Itot ≠ 0)
    (hw    : w ≠ 0) :
    B.R1 * (B.L2 - B.M) < B.R2 * (B.L1 - B.M) ∧
    (0 : F) < m151_acCopperLoss B (m151_i1PhasorRe B Itot w) (m151_i1PhasorIm B Itot w)
      (m151_i2PhasorRe B Itot w) (m151_i2PhasorIm B Itot w) - m151_dcCopperLoss B Itot := by
  have hMltL1 : B.M < B.L1 :=
    (m151_emergent_proximity_backward_current_reversal_iff B hL1 hDet OrderedField.zero_lt_one).2.2 hRev
  have hRHS_pos : (0 : F) < B.R2 * (B.L1 - B.M) :=
    OrderedField.mul_pos hR2 (sub_pos_of_lt hMltL1)
  have hLHS_neg : B.R1 * (B.L2 - B.M) < 0 := by
    have hPos : (0 : F) < B.R1 * (B.M - B.L2) :=
      OrderedField.mul_pos hR1 (sub_pos_of_lt hRev)
    have hNegEq : -(B.R1 * (B.L2 - B.M)) = B.R1 * (B.M - B.L2) := by
      rw [← mul_neg B.R1 (B.L2 - B.M), neg_sub]
    rw [← hNegEq] at hPos
    have hStep := OrderedField.add_lt_add_left hPos (B.R1 * (B.L2 - B.M))
    rw [add_zero, add_neg_cancel] at hStep
    exact hStep
  have hStrictLt : B.R1 * (B.L2 - B.M) < B.R2 * (B.L1 - B.M) :=
    OrderedField.lt_trans hLHS_neg hRHS_pos
  have hMismatchNe : B.R1 * (B.L2 - B.M) - B.R2 * (B.L1 - B.M) ≠ 0 := by
    intro h0
    have hEq := sub_eq_zero_iff.mp h0
    rw [hEq] at hStrictLt
    exact OrderedField.lt_irrefl _ hStrictLt

  have hRsumPos : (0 : F) < B.R1 + B.R2 := add_pos hR1 hR2
  have hZ2Pos : (0 : F) < sq (B.R1 + B.R2) + sq (w * m151_loopL B) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hRsumPos)) (sq_nonneg _)
  have hLossId := (m151_sinusoidal_excess_ac_copper_loss_lagrange_identity B Itot w hR1 hR2).1
  have hLossPos : (0 : F) < m151_acCopperLoss B (m151_i1PhasorRe B Itot w)
      (m151_i1PhasorIm B Itot w) (m151_i2PhasorRe B Itot w) (m151_i2PhasorIm B Itot w) -
      m151_dcCopperLoss B Itot := by
    rw [hLossId]
    exact div_pos
      (OrderedField.mul_pos
        (OrderedField.mul_pos (sq_pos_of_ne_zero hItot) (sq_pos_of_ne_zero hw))
        (sq_pos_of_ne_zero hMismatchNe))
      (OrderedField.mul_pos hRsumPos hZ2Pos)

  exact ⟨hStrictLt, hLossPos⟩

-- ============================================================================
-- THEOREM 10: TRANSPOSITION PRESERVES LOOP INDUCTANCE & BOOSTS DETERMINANT
-- ============================================================================
/-- **Theorem 10 (`m151_transposition_preserves_differential_loop_inductance`)**:
    180-degree midpoint trace transposition (`B_tr = m151_midpointTranspose B`)
    1. Preserves differential circulating loop inductance identically: `m151_loopL B_tr = m151_loopL B`.
    2. Symmetrizes self-inductances (`B_tr.L1 = B_tr.L2`) and resistances (`B_tr.R1 = B_tr.R2`).
    3. Increases the magnetic positive-definiteness determinant by `((L1 - L2) / 2)^2 ≥ 0`:
       `m151_detL B_tr - m151_detL B = sq ((B.L1 - B.L2) / 2)`, guaranteeing `m151_detL B_tr > 0`
       whenever `m151_detL B > 0`. -/
theorem m151_transposition_preserves_differential_loop_inductance {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F) :
    let B_tr := m151_midpointTranspose B
    B_tr.R1 = B_tr.R2 ∧
    B_tr.L1 = B_tr.L2 ∧
    B_tr.M  = B.M ∧
    m151_loopL B_tr = m151_loopL B ∧
    m151_detL B_tr - m151_detL B = sq ((B.L1 - B.L2) / 2) ∧
    ((0 : F) < m151_detL B → (0 : F) < m151_detL B_tr) := by
  intro B_tr
  have hHalfAdd : ∀ x : F, x / 2 + x / 2 = x := by
    intro x
    rw [div_eq_mul_inv, ← add_mul x x (inv 2), ← m151_two_mul x, ← div_eq_mul_inv]
    exact m151_mul_div_cancel_left_num x two_ne_zero

  have hRsym : B_tr.R1 = B_tr.R2 := add_comm (B.R1 / 2) (B.R2 / 2)
  have hLsym : B_tr.L1 = B_tr.L2 := add_comm (B.L1 / 2) (B.L2 / 2)
  have hMeq  : B_tr.M = B.M := hHalfAdd B.M

  have hLsum : B_tr.L1 + B_tr.L2 = B.L1 + B.L2 := by
    show (B.L1 / 2 + B.L2 / 2) + (B.L2 / 2 + B.L1 / 2) = B.L1 + B.L2
    rw [add_comm (B.L2 / 2) (B.L1 / 2), add_add_add_comm, hHalfAdd B.L1, hHalfAdd B.L2]

  have hLoopEq : m151_loopL B_tr = m151_loopL B := by
    unfold m151_loopL
    rw [hLsum, hMeq]

  have hDetGain : m151_detL B_tr - m151_detL B = sq ((B.L1 - B.L2) / 2) := by
    unfold m151_detL
    rw [← hLsym, hMeq]
    have hCancelM : (B_tr.L1 * B_tr.L1 - sq B.M) - (B.L1 * B.L2 - sq B.M) =
        sq B_tr.L1 - B.L1 * B.L2 := by
      unfold sq
      rw [sub_eq_add_neg (B_tr.L1 * B_tr.L1 - B.M * B.M) _, sub_eq_add_neg (B_tr.L1 * B_tr.L1) (B.M * B.M)]
      rw [sub_eq_add_neg (B.L1 * B.L2) (B.M * B.M), neg_add, neg_neg]
      rw [add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    rw [hCancelM]
    let x := (B.L1 + B.L2) / 2
    let y := (B.L1 - B.L2) / 2
    have hxEq : B_tr.L1 = x := by
      show B.L1 / 2 + B.L2 / 2 = (B.L1 + B.L2) / 2
      rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
    rw [hxEq]
    have hDiffSqXY : (x - y) * (x + y) = sq x - sq y := by
      unfold sq
      calc
        (x - y) * (x + y) = (x - y) * x + (x - y) * y := mul_add (x - y) x y
        _ = (x * x - y * x) + (x * y - y * y) := by rw [sub_mul, sub_mul]
        _ = (x * x - x * y) + (x * y - y * y) := by rw [mul_comm y x]
        _ = x * x - y * y := sub_add_sub_cancel _ _ _
    have hxSubY : x - y = B.L2 := by
      show (B.L1 + B.L2) / 2 - (B.L1 - B.L2) / 2 = B.L2
      rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
      have hSub2 : (B.L1 + B.L2) - (B.L1 - B.L2) = 2 * B.L2 := by
        rw [sub_eq_add_neg (B.L1 + B.L2) (B.L1 - B.L2), sub_eq_add_neg B.L1 B.L2, neg_add, neg_neg]
        rw [add_add_add_comm B.L1 B.L2 (-B.L1) B.L2, add_neg_cancel, zero_add, m151_two_mul]
      rw [hSub2]
      exact m151_mul_div_cancel_left_num B.L2 two_ne_zero
    have hxAddY : x + y = B.L1 := by
      show (B.L1 + B.L2) / 2 + (B.L1 - B.L2) / 2 = B.L1
      rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
      have hAdd2 : (B.L1 + B.L2) + (B.L1 - B.L2) = 2 * B.L1 := by
        rw [sub_eq_add_neg B.L1 B.L2, add_add_add_comm B.L1 B.L2 B.L1 (-B.L2)]
        rw [add_neg_cancel, add_zero, m151_two_mul]
      rw [hAdd2]
      exact m151_mul_div_cancel_left_num B.L1 two_ne_zero
    rw [hxSubY, hxAddY, mul_comm B.L2 B.L1] at hDiffSqXY
    calc
      sq x - B.L1 * B.L2 = sq x - (sq x - sq y) := by rw [hDiffSqXY]
      _ = sq y := by
          rw [sub_eq_add_neg (sq x) (sq x - sq y), sub_eq_add_neg (sq x) (sq y), neg_add, neg_neg]
          rw [← add_assoc (sq x) (-(sq x)) (sq y), add_neg_cancel, zero_add]

  have hDetPres : (0 : F) < m151_detL B → (0 : F) < m151_detL B_tr := by
    intro hPos
    have hSplit : m151_detL B_tr = m151_detL B + sq ((B.L1 - B.L2) / 2) := by
      rw [← hDetGain, add_comm (m151_detL B) _, sub_add_cancel]
    rw [hSplit]
    exact add_pos_of_pos_of_nonneg hPos (sq_nonneg _)

  exact ⟨hRsym, hLsym, hMeq, hLoopEq, hDetGain, hDetPres⟩

-- ============================================================================
-- THEOREM 11: EXACT MIDPOINT TRACE TRANSPOSITION CURE (ALL-FREQUENCY 50/50)
-- ============================================================================
/-- **Theorem 11 (`m151_exact_midpoint_trace_transposition_zero_circulating_current`)**:
    On any passive positive-definite coupled busbar pair (`R1, R2, L1 > 0`, `L1 * L2 - M^2 > 0`),
    180-degree midpoint trace transposition (`B_tr = m151_midpointTranspose B`) restores exact
    `Itot / 2` current sharing at DC, at high-`di/dt` (eliminating backward current reversal
    even when `M > L2`!), and across ALL sinusoidal frequencies `w`, while reducing quadrature
    circulating current and excess AC proximity copper loss identically to ZERO! -/
theorem m151_exact_midpoint_trace_transposition_zero_circulating_current {F : Type u} [OrderedField F]
    (B : m151_CoupledBusbarPair F)
    (Itot w : F)
    (hR1  : (0 : F) < B.R1)
    (hR2  : (0 : F) < B.R2)
    (hL1  : (0 : F) < B.L1)
    (hDet : (0 : F) < B.L1 * B.L2 - sq B.M) :
    let B_tr := m151_midpointTranspose B
    m151_i1DC B_tr Itot = Itot / 2 ∧
    m151_i2DC B_tr Itot = Itot / 2 ∧
    m151_i1HF B_tr Itot = Itot / 2 ∧
    m151_i2HF B_tr Itot = Itot / 2 ∧
    m151_i1PhasorRe B_tr Itot w = Itot / 2 ∧
    m151_i2PhasorRe B_tr Itot w = Itot / 2 ∧
    m151_i1PhasorIm B_tr Itot w = 0 ∧
    m151_i2PhasorIm B_tr Itot w = 0 ∧
    m151_acCopperLoss B_tr (m151_i1PhasorRe B_tr Itot w) (m151_i1PhasorIm B_tr Itot w)
      (m151_i2PhasorRe B_tr Itot w) (m151_i2PhasorIm B_tr Itot w) -
      m151_dcCopperLoss B_tr Itot = 0 := by
  intro B_tr
  have hSuite := m151_positive_definite_coupled_loop_inductance_pos B hL1 hDet
  have hLoopNe := hSuite.2.2.1
  have hL2Pos  := hSuite.2.2.2

  have hTrSuite := m151_transposition_preserves_differential_loop_inductance B
  have hRsym : B_tr.R1 = B_tr.R2 := hTrSuite.1
  have hLsym : B_tr.L1 = B_tr.L2 := hTrSuite.2.1
  have hLoopTrNe : m151_loopL B_tr ≠ 0 := by
    rw [hTrSuite.2.2.2.1]
    exact hLoopNe

  have hR1trPos : (0 : F) < B_tr.R1 :=
    add_pos (div_pos hR1 two_pos) (div_pos hR2 two_pos)
  have hR2trPos : (0 : F) < B_tr.R2 := by
    rw [← hRsym]
    exact hR1trPos
  have hR1trNe : B_tr.R1 ≠ 0 := ne_of_gt hR1trPos

  have hMatchTr : B_tr.R1 * (B_tr.L2 - B_tr.M) = B_tr.R2 * (B_tr.L1 - B_tr.M) := by
    rw [hRsym, hLsym]

  have hTC := m151_time_constant_matched_asymmetric_busbar_zero_excess_ac_loss
    B_tr Itot w hR1trPos hR2trPos hLoopTrNe hMatchTr

  have hi1DC : m151_i1DC B_tr Itot = Itot / 2 := by
    unfold m151_i1DC
    rw [← hRsym, ← m151_two_mul B_tr.R1]
    apply m151_div_eq_of_mul_eq (mul_ne_zero two_ne_zero hR1trNe)
    calc
      (2 * B_tr.R1) * (Itot / 2)
        = B_tr.R1 * (2 * (Itot / 2)) := by
            rw [mul_comm 2 B_tr.R1, mul_assoc B_tr.R1 2 (Itot / 2)]
      _ = B_tr.R1 * Itot := by rw [mul_div_cancel_left Itot two_ne_zero]

  have hi2DC : m151_i2DC B_tr Itot = Itot / 2 := by
    rw [← hi1DC]
    unfold m151_i2DC m151_i1DC
    rw [hRsym]

  have hi1HF : m151_i1HF B_tr Itot = Itot / 2 := by
    rw [← hTC.2.2.2, hi1DC]

  have hi2HF : m151_i2HF B_tr Itot = Itot / 2 := by
    unfold m151_i2HF
    rw [hLsym]
    exact hi1HF

  have hZ2Pos : (0 : F) < m151_loopImpedanceSq B_tr w := by
    unfold m151_loopImpedanceSq
    exact add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero (ne_of_gt (add_pos hR1trPos hR2trPos)))
      (sq_nonneg _)
  have hZ2Ne : m151_loopImpedanceSq B_tr w ≠ 0 := ne_of_gt hZ2Pos

  have hReSym : m151_i1PhasorRe B_tr Itot w = m151_i2PhasorRe B_tr Itot w := by
    unfold m151_i1PhasorRe m151_i2PhasorRe
    rw [hRsym, hLsym]

  have hReHalf : m151_i1PhasorRe B_tr Itot w = Itot / 2 := by
    have hLoopSumTr : (B_tr.L1 - B_tr.M) + (B_tr.L2 - B_tr.M) = m151_loopL B_tr := by
      unfold m151_loopL
      rw [sub_add_sub_comm B_tr.L1 B_tr.M B_tr.L2 B_tr.M, m151_two_mul B_tr.M]
    have hDouble : 2 * m151_i1PhasorRe B_tr Itot w = Itot := by
      rw [m151_two_mul, hReSym]
      rw [← hReSym]
      -- sum i1_re + i2_re = Itot
      have hSum : m151_i1PhasorRe B_tr Itot w + m151_i2PhasorRe B_tr Itot w = Itot := by
        unfold m151_i1PhasorRe m151_i2PhasorRe
        rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv, ← add_mul _ _ Itot]
        have hZ : (B_tr.R2 * (B_tr.R1 + B_tr.R2) + sq w * ((B_tr.L2 - B_tr.M) * m151_loopL B_tr)) +
            (B_tr.R1 * (B_tr.R1 + B_tr.R2) + sq w * ((B_tr.L1 - B_tr.M) * m151_loopL B_tr)) =
            m151_loopImpedanceSq B_tr w := by
          unfold m151_loopImpedanceSq sq
          rw [add_add_add_comm, ← add_mul B_tr.R2 B_tr.R1 (B_tr.R1 + B_tr.R2), add_comm B_tr.R2 B_tr.R1]
          rw [← mul_add (w * w) _ _, ← add_mul (B_tr.L2 - B_tr.M) (B_tr.L1 - B_tr.M) (m151_loopL B_tr)]
          rw [add_comm (B_tr.L2 - B_tr.M) (B_tr.L1 - B_tr.M), hLoopSumTr]
          rw [mul_mul_mul_comm w (m151_loopL B_tr) w (m151_loopL B_tr)]
        rw [hZ]
        exact m151_mul_div_cancel_left_num Itot hZ2Ne
      rw [← hReSym] at hSum
      exact hSum
    exact (eq_div_iff_mul_eq two_ne_zero).mpr hDouble

  have hReHalf2 : m151_i2PhasorRe B_tr Itot w = Itot / 2 := by
    rw [← hReSym, hReHalf]

  have _ := hL2Pos
  exact ⟨hi1DC, hi2DC, hi1HF, hi2HF, hReHalf, hReHalf2, hTC.1, hTC.2.1, hTC.2.2.1⟩

-- ============================================================================
-- THEOREM 12: GaN VRM PARALLEL BUSBAR RATIONAL HARDWARE MASTER WITNESS
-- ============================================================================
/-- **Theorem 12 (`m151_gan_vrm_parallel_busbar_rational_master_witness`)**:
    Over ANY `OrderedField F`, the passive positive-definite coupled busbar pair
    `L1 = 9, L2 = 4, M = 5` (`R1 = 10, R2 = 10`) driven by `Itot = 3`:
    1. Satisfies strict magnetic positive-definiteness `L1 * L2 - M^2 = 11 > 0`
       and `L_loop = 3 > 0`, with proximity inequality `L2 = 4 < 5 = M`.
    2. Exhibits exact high-`di/dt` backward current reversal `i1_HF = -1 < 0` in busbar 1
       and `133.3%` overcurrent hogging `i2_HF = 4 > 3 = Itot` in busbar 2!
    3. Suffers strictly positive excess AC proximity copper loss at `w = 2`, whereas
       180-degree midpoint trace transposition restores `i1_HF = 3/2, i2_HF = 3/2`
       and `0` excess AC loss across ALL frequencies `w : F`! -/
theorem m151_gan_vrm_parallel_busbar_rational_master_witness {F : Type u} [OrderedField F] :
    let B : m151_CoupledBusbarPair F :=
      { R1 := m151_natF 10
        R2 := m151_natF 10
        L1 := m151_natF 9
        L2 := m151_natF 4
        M  := m151_natF 5 }
    let Itot : F := m151_natF 3
    let B_tr := m151_midpointTranspose B
    B.L1 * B.L2 - sq B.M = m151_natF 11 ∧
    (0 : F) < B.L1 * B.L2 - sq B.M ∧
    m151_loopL B = m151_natF 3 ∧
    B.L2 < B.M ∧
    m151_i1HF B Itot = -(1 : F) ∧
    m151_i2HF B Itot = m151_natF 4 ∧
    m151_i1HF B Itot < 0 ∧
    Itot < m151_i2HF B Itot ∧
    (0 : F) < m151_acCopperLoss B (m151_i1PhasorRe B Itot 2) (m151_i1PhasorIm B Itot 2)
      (m151_i2PhasorRe B Itot 2) (m151_i2PhasorIm B Itot 2) - m151_dcCopperLoss B Itot ∧
    m151_i1HF B_tr Itot = Itot / 2 ∧
    m151_i2HF B_tr Itot = Itot / 2 ∧
    (∀ w : F,
      m151_acCopperLoss B_tr (m151_i1PhasorRe B_tr Itot w) (m151_i1PhasorIm B_tr Itot w)
        (m151_i2PhasorRe B_tr Itot w) (m151_i2PhasorIm B_tr Itot w) -
        m151_dcCopperLoss B_tr Itot = 0) := by
  let B : m151_CoupledBusbarPair F :=
    { R1 := m151_natF 10
      R2 := m151_natF 10
      L1 := m151_natF 9
      L2 := m151_natF 4
      M  := m151_natF 5 }
  let Itot : F := m151_natF 3
  let B_tr := m151_midpointTranspose B

  have hR1Pos   : (0 : F) < B.R1 := m151_natF_succ_pos 9
  have hR2Pos   : (0 : F) < B.R2 := m151_natF_succ_pos 9
  have hL1Pos   : (0 : F) < B.L1 := m151_natF_succ_pos 8
  have hItotPos : (0 : F) < Itot := m151_natF_succ_pos 2
  have h3Ne     : m151_natF 3 ≠ (0 : F) := ne_of_gt hItotPos

  have hNat1 : (m151_natF 1 : F) = 1 := by
    show (0 : F) + 1 = 1
    exact zero_add 1

  have hNat2 : (m151_natF 2 : F) = 2 := by
    show ((0 : F) + 1) + 1 = 1 + 1
    rw [zero_add]

  have hDet11 : B.L1 * B.L2 - sq B.M = m151_natF 11 := by
    show m151_natF 9 * m151_natF 4 - m151_natF 5 * m151_natF 5 = m151_natF 11
    rw [← m151_natF_mul 9 4, ← m151_natF_mul 5 5]
    have h36 : (m151_natF (9 * 4) : F) = m151_natF 25 + m151_natF 11 := m151_natF_add 25 11
    rw [h36, add_comm (m151_natF 25) (m151_natF 11), add_sub_cancel]

  have hDetPos : (0 : F) < B.L1 * B.L2 - sq B.M := by
    rw [hDet11]
    exact m151_natF_succ_pos 10

  have hLoop3 : m151_loopL B = m151_natF 3 := by
    show (m151_natF 9 + m151_natF 4) - 2 * m151_natF 5 = m151_natF 3
    rw [← hNat2, ← m151_natF_add 9 4, ← m151_natF_mul 2 5]
    have h13 : (m151_natF (9 + 4) : F) = m151_natF 10 + m151_natF 3 := m151_natF_add 10 3
    rw [h13, add_comm (m151_natF 10) (m151_natF 3), add_sub_cancel]

  have hL2LtM : B.L2 < B.M := by
    apply lt_of_sub_pos
    show (0 : F) < m151_natF 5 - m151_natF 4
    have h5 : (m151_natF 5 : F) = m151_natF 4 + m151_natF 1 := m151_natF_add 4 1
    rw [h5, add_comm (m151_natF 4) (m151_natF 1), add_sub_cancel]
    exact m151_natF_succ_pos 0

  have hi1_val : m151_i1HF B Itot = -(1 : F) := by
    unfold m151_i1HF
    rw [hLoop3]
    show ((m151_natF 4 - m151_natF 5) * m151_natF 3) / m151_natF 3 = -1
    have h4sub5 : (m151_natF 4 : F) - m151_natF 5 = -(1 : F) := by
      have h5 : (m151_natF 5 : F) = m151_natF 4 + 1 := rfl
      rw [h5, sub_eq_add_neg (m151_natF 4) (m151_natF 4 + 1), neg_add]
      rw [← add_assoc (m151_natF 4) (-(m151_natF 4)) (-1), add_neg_cancel, zero_add]
    rw [h4sub5]
    exact mul_div_cancel_right (-1) h3Ne

  have hi2_val : m151_i2HF B Itot = m151_natF 4 := by
    unfold m151_i2HF
    rw [hLoop3]
    show ((m151_natF 9 - m151_natF 5) * m151_natF 3) / m151_natF 3 = m151_natF 4
    have h9sub5 : (m151_natF 9 : F) - m151_natF 5 = m151_natF 4 := by
      have h9 : (m151_natF 9 : F) = m151_natF 5 + m151_natF 4 := m151_natF_add 5 4
      rw [h9, add_comm (m151_natF 5) (m151_natF 4), add_sub_cancel]
    rw [h9sub5]
    exact mul_div_cancel_right (m151_natF 4) h3Ne

  have hRevSuite := m151_emergent_proximity_backward_current_reversal_iff B hL1Pos hDetPos hItotPos
  have hi1_neg : m151_i1HF B Itot < 0 := hRevSuite.1.mp hL2LtM
  have hi2_gt  : Itot < m151_i2HF B Itot := hRevSuite.2.1.mp hL2LtM

  have hExcessPos : (0 : F) < m151_acCopperLoss B (m151_i1PhasorRe B Itot 2)
      (m151_i1PhasorIm B Itot 2) (m151_i2PhasorRe B Itot 2) (m151_i2PhasorIm B Itot 2) -
      m151_dcCopperLoss B Itot :=
    (m151_backward_reversal_forbids_passive_resistive_tapering_cure B
      hR1Pos hR2Pos hL1Pos hDetPos hL2LtM h3Ne two_ne_zero).2

  have hTr0 := m151_exact_midpoint_trace_transposition_zero_circulating_current
    B Itot 0 hR1Pos hR2Pos hL1Pos hDetPos
  have hTrAllW : ∀ w : F,
      m151_acCopperLoss B_tr (m151_i1PhasorRe B_tr Itot w) (m151_i1PhasorIm B_tr Itot w)
        (m151_i2PhasorRe B_tr Itot w) (m151_i2PhasorIm B_tr Itot w) -
        m151_dcCopperLoss B_tr Itot = 0 :=
    fun w => (m151_exact_midpoint_trace_transposition_zero_circulating_current
      B Itot w hR1Pos hR2Pos hL1Pos hDetPos).2.2.2.2.2.2.2.2

  have _ := hNat1
  exact ⟨hDet11, hDetPos, hLoop3, hL2LtM, hi1_val, hi2_val, hi1_neg, hi2_gt,
    hExcessPos, hTr0.2.2.1, hTr0.2.2.2.1, hTrAllW⟩

end M151ParallelBusbarCurrentReversalTranspositionModule
