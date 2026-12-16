/-!
================================================================================
MODULE M156: BREAKING SYMPLECTIC LIOUVILLE DETERMINANT CONSERVATION
(`det(ABCD) = 1`), PASSIVE SCATTERING POWER UNITARITY (`|S11|^2 + |S21|^2 = 1`),
LORENTZ RECIPROCITY, & ELECTROMAGNETIC ACTION-REACTION MOMENTUM CONSERVATION
================================================================================
Constructed strictly bottom-up from elementary algebraic building blocks
(`OrderedField F`, `sq`, `cumTrajectorySum`, raw 2-port nodal KCL equations,
and discrete dynamical impulse-momentum updates) in Stock Lean 4.15.0
(`Init`-only, zero external imports, zero `simp`, zero `funext`, zero `propext`,
zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`, zero custom `axiom`,
zero new `OfNat` instances, and zero postulated conservation or No-Go decrees).

Physical & Mathematical Discoveries Formalized:
1. Universal Admittance-to-ABCD Transfer & Determinant Identity:
   From raw 2-port nodal KCL (`I_1 = Y_11 V_1 + Y_12 V_2`, `I_2 = Y_21 V_1 + Y_22 V_2`)
   with `Y_21 ≠ 0`, proves constructively that `(V_1, I_1) = (A V_2 - B I_2, C V_2 - D I_2)`
   and `m156_abcdDet A B C D = A * D - B * C = Y_12 / Y_21`, scaling the symplectic
   phase-space 2-form by `det(ABCD) = Y_12 / Y_21`.
2. Exact Symplectic Liouville Phase-Space Conservation-Breaking Dichotomy (`iff`):
   `det(ABCD) = 1 ↔ Y_12 = Y_21`. A Tellegen Gyrator (`Y_11 = Y_22 = 0`, `Y_12 = g`,
   `Y_21 = -g`, `g ≠ 0`) is 100% instantaneously lossless (`V_1 I_1 + V_2 I_2 = 0`)
   yet strictly anti-symplectic (`det(ABCD) = -1 ≠ 1`, orientation-reversing!), while
   a Hybrid Resistor-Transconductance / Gyrator-Bridge (`Y_12 = -G + g_m`,
   `Y_21 = -G - g_m`) yields `det(ABCD) = (G - g_m) / (G + g_m)`, achieving all four
   non-symplectic phase-space regimes: `< 0`, `= 0` (singular unilateral collapse
   at `g_m = G`), `(0, 1)` (contraction), and `> 1` (expansion).
3. `K`-Stage Non-Reciprocal Cascade Exponential Determinant Divergence:
   Proves physical KCL cascade matrix multiplication, exact `2x2` determinant
   multiplicativity `det(T_1 * T_2) = det(T_1) * det(T_2)`, inductive exponential
   scaling `det(T^K) = lambda^K`, and even/odd gyrator cascade parity restoration.
4. Breaking Scattering Power Unitarity & Lorentz Reciprocity:
   Constructs port power waves (`a_p`, `b_p`) at reference conductance `G_0 > 0`,
   proves exact port wave-power balance `V_1 I_1 + V_2 I_2 = G_0 ((a_1^2 + a_2^2) - (b_1^2 + b_2^2))`,
   derives `S_11, S_12, S_21, S_22` from raw nodal KCL (`S_12 = S_21 ↔ Y_12 = Y_21`),
   and proves that at the unilateral active transconductance match (`Y_11 = Y_22 = G_0`,
   `Y_12 = 0`, `Y_21 = -g_m`), `S_11 = S_22 = S_12 = 0` and `S_21 = g_m / (2 G_0)`,
   breaking both passive unitarity (`|S_11|^2 + |S_21|^2 > 1` for `g_m > 2 G_0`,
   `|S_22|^2 + |S_12|^2 = 0 < 1`) and Lorentz reciprocity (`S_21 ≠ S_12`).
5. Breaking Action-Reaction Canonical Momentum Conservation in Non-Reciprocal Dimers:
   Proves single-step total momentum anomaly `(p_1' + p_2') - (p_1 + p_2) = dt (k_12 - k_21) (x_2 - x_1)`
   (vanishing iff `k_12 = k_21`), `K`-step monotonic momentum generation from rest,
   and an exact self-consistent coupled `(x, p)` anti-reciprocal self-propelling
   soliton (`k_21 = -k_12`) exhibiting constant unidirectional center-of-mass acceleration.
6. Rational Benchtop Master Witness (`m156_nonreciprocal_symplectic_momentum_breaking_master_witness`).
================================================================================
-/

section M156SymplecticDetUnitarityAndMomentumBreakingModule

-- ============================================================================
-- SECTION 1: CONSTRUCTIVE ARITHMETIC, 2-PORT ABCD, SCATTERING, & DIMER OBJECTS
-- ============================================================================

def m156_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m156_natF k + 1

def m156_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ n => x * m156_powF x n

/-- Determinant of scalar transmission parameters `(A, B, C, D)`: `A * D - B * C`. -/
def m156_abcdDet {F : Type u} [OrderedField F] (A B C D : F) : F :=
  A * D - B * C

/-- Admittance-to-ABCD parameter `A = -Y_22 / Y_21`. -/
def m156_yToA {F : Type u} [OrderedField F] (Y21 Y22 : F) : F :=
  (-Y22) / Y21

/-- Admittance-to-ABCD parameter `B = -1 / Y_21`. -/
def m156_yToB {F : Type u} [OrderedField F] (Y21 : F) : F :=
  (-(1 : F)) / Y21

/-- Admittance-to-ABCD parameter `C = -(Y_11 * Y_22 - Y_12 * Y_21) / Y_21`. -/
def m156_yToC {F : Type u} [OrderedField F] (Y11 Y12 Y21 Y22 : F) : F :=
  (-(Y11 * Y22 - Y12 * Y21)) / Y21

/-- Admittance-to-ABCD parameter `D = -Y_11 / Y_21`. -/
def m156_yToD {F : Type u} [OrderedField F] (Y11 Y21 : F) : F :=
  (-Y11) / Y21

/-- Symplectic 2-form `V_a * J_b - J_a * V_b` measuring oriented 2D phase-space area
    spanned by two port voltage-current state vectors `(V_a, J_a)` and `(V_b, J_b)`. -/
def m156_symplecticForm {F : Type u} [OrderedField F] (Va Ja Vb Jb : F) : F :=
  Va * Jb - Ja * Vb

/-- `2x2` ABCD transmission matrix `(A, B; C, D)` mapping `(V_out, -I_out)` to `(V_in, I_in)`. -/
structure m156_ABCD2x2 (F : Type u) where
  A : F
  B : F
  C : F
  D : F

/-- Determinant of a `2x2` ABCD matrix `T`. -/
def m156_matDet {F : Type u} [OrderedField F] (T : m156_ABCD2x2 F) : F :=
  m156_abcdDet T.A T.B T.C T.D

/-- Identity `2x2` ABCD matrix `(1, 0; 0, 1)`. -/
def m156_abcdId {F : Type u} [OrderedField F] : m156_ABCD2x2 F :=
  { A := 1, B := 0, C := 0, D := 1 }

/-- `2x2` ABCD matrix multiplication representing series 2-port cascade interconnection. -/
def m156_abcdMul {F : Type u} [OrderedField F] (T1 T2 : m156_ABCD2x2 F) : m156_ABCD2x2 F :=
  { A := T1.A * T2.A + T1.B * T2.C
    B := T1.A * T2.B + T1.B * T2.D
    C := T1.C * T2.A + T1.D * T2.C
    D := T1.C * T2.B + T1.D * T2.D }

/-- `K`-stage cascaded ABCD matrix power `T^K`. -/
def m156_abcdPow {F : Type u} [OrderedField F] (T : m156_ABCD2x2 F) : Nat → m156_ABCD2x2 F
  | 0 => m156_abcdId
  | Nat.succ k => m156_abcdMul T (m156_abcdPow T k)

/-- ABCD matrix constructed directly from 2-port admittance parameters `(Y_11, Y_12, Y_21, Y_22)`. -/
def m156_yToABCD {F : Type u} [OrderedField F] (Y11 Y12 Y21 Y22 : F) : m156_ABCD2x2 F :=
  { A := m156_yToA Y21 Y22
    B := m156_yToB Y21
    C := m156_yToC Y11 Y12 Y21 Y22
    D := m156_yToD Y11 Y21 }

/-- Incident port voltage-wave amplitude at reference conductance `G_0`:
    `a = (G_0 * V + I) / (2 * G_0)`. -/
def m156_incWave {F : Type u} [OrderedField F] (G0 V I : F) : F :=
  (G0 * V + I) / (2 * G0)

/-- Reflected port voltage-wave amplitude at reference conductance `G_0`:
    `b = (G_0 * V - I) / (2 * G_0)`. -/
def m156_refWave {F : Type u} [OrderedField F] (G0 V I : F) : F :=
  (G0 * V - I) / (2 * G0)

/-- Scattering conversion denominator `Delta = (G_0 + Y_11) * (G_0 + Y_22) - Y_12 * Y_21`. -/
def m156_yScatDenom {F : Type u} [OrderedField F] (G0 Y11 Y12 Y21 Y22 : F) : F :=
  (G0 + Y11) * (G0 + Y22) - Y12 * Y21

/-- Scattering parameter `S_11` derived from 2-port admittances at reference `G_0`. -/
def m156_yToS11 {F : Type u} [OrderedField F] (G0 Y11 Y12 Y21 Y22 : F) : F :=
  ((G0 - Y11) * (G0 + Y22) + Y12 * Y21) / m156_yScatDenom G0 Y11 Y12 Y21 Y22

/-- Scattering parameter `S_12` derived from 2-port admittances at reference `G_0`. -/
def m156_yToS12 {F : Type u} [OrderedField F] (G0 Y11 Y12 Y21 Y22 : F) : F :=
  (-(2 * G0 * Y12)) / m156_yScatDenom G0 Y11 Y12 Y21 Y22

/-- Scattering parameter `S_21` derived from 2-port admittances at reference `G_0`. -/
def m156_yToS21 {F : Type u} [OrderedField F] (G0 Y11 Y12 Y21 Y22 : F) : F :=
  (-(2 * G0 * Y21)) / m156_yScatDenom G0 Y11 Y12 Y21 Y22

/-- Scattering parameter `S_22` derived from 2-port admittances at reference `G_0`. -/
def m156_yToS22 {F : Type u} [OrderedField F] (G0 Y11 Y12 Y21 Y22 : F) : F :=
  ((G0 + Y11) * (G0 - Y22) + Y12 * Y21) / m156_yScatDenom G0 Y11 Y12 Y21 Y22

/-- Coupled discrete dynamical state `(x1, x2, p1, p2)` of a 2-node electromechanical /
    topolectrical resonator dimer. -/
structure m156_DimerState (F : Type u) where
  x1 : F
  x2 : F
  p1 : F
  p2 : F

/-- Semi-implicit Euler step of a general non-reciprocal coupled dimer with nodal inertia `M`,
    time step `dt`, and directional coupling constants `(k12, k21)`. -/
def m156_dimerStep {F : Type u} [OrderedField F]
    (dt M k12 k21 : F) (s : m156_DimerState F) : m156_DimerState F :=
  let p1_next := s.p1 + dt * k12 * (s.x2 - s.x1)
  let p2_next := s.p2 + dt * k21 * (s.x1 - s.x2)
  { x1 := s.x1 + (dt / M) * p1_next
    x2 := s.x2 + (dt / M) * p2_next
    p1 := p1_next
    p2 := p2_next }

/-- `K`-step iterated trajectory of the coupled non-reciprocal dimer from initial state `s0`. -/
def m156_dimerTraj {F : Type u} [OrderedField F]
    (dt M k12 k21 : F) (s0 : m156_DimerState F) : Nat → m156_DimerState F
  | 0 => s0
  | Nat.succ n => m156_dimerStep dt M k12 k21 (m156_dimerTraj dt M k12 k21 s0 n)

-- ============================================================================
-- SECTION 2: PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (0 AXIOMS)
-- ============================================================================

private theorem m156_zero_lt_one {F : Type u} [OrderedField F] : (0 : F) < 1 :=
  OrderedField.zero_lt_one

private theorem m156_ne_of_lt {F : Type u} [OrderedField F] {a b : F} (h : a < b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact OrderedField.lt_irrefl b h

private theorem m156_neg_ne_zero {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h0
  exact ha (eq_zero_of_neg_eq_zero h0)

private theorem m156_neg_one_lt_zero {F : Type u} [OrderedField F] : (-(1 : F)) < 0 := by
  have h := OrderedField.add_lt_add_left m156_zero_lt_one (-(1 : F))
  rw [add_zero, neg_add_cancel] at h
  exact h

private theorem m156_neg_one_ne_one {F : Type u} [OrderedField F] : (-(1 : F)) ≠ 1 :=
  m156_ne_of_lt (OrderedField.lt_trans m156_neg_one_lt_zero m156_zero_lt_one)

private theorem m156_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m156_natF (a + b) : F) = m156_natF a + m156_natF b
  | 0 => by
      show (m156_natF a : F) = m156_natF a + 0
      rw [add_zero]
  | Nat.succ b => by
      show (m156_natF (a + b) + 1 : F) = m156_natF a + (m156_natF b + 1)
      rw [m156_natF_add a b, add_assoc]

private theorem m156_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m156_natF (a * b) : F) = m156_natF a * m156_natF b
  | 0 => by
      show (0 : F) = m156_natF a * 0
      rw [mul_zero]
  | Nat.succ b => by
      have hm : (m156_natF (a * Nat.succ b) : F) = m156_natF (a * b + a) := rfl
      have hsb : (m156_natF (Nat.succ b) : F) = m156_natF b + 1 := rfl
      rw [hm, m156_natF_add (a * b) a, m156_natF_mul a b, hsb, mul_add, mul_one]

private theorem m156_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m156_natF (Nat.succ k)
  | 0 => by
      show (0 : F) < 0 + 1
      rw [zero_add]
      exact m156_zero_lt_one
  | Nat.succ k =>
      add_pos (m156_natF_succ_pos k) m156_zero_lt_one

private theorem m156_natF_lt_of_add {F : Type u} [OrderedField F]
    (a k b : Nat) (h : a + Nat.succ k = b) :
    (m156_natF a : F) < m156_natF b := by
  rw [← h, m156_natF_add a (Nat.succ k)]
  have hPos : (0 : F) < m156_natF (Nat.succ k) := m156_natF_succ_pos k
  have hm := OrderedField.add_lt_add_left hPos (m156_natF a)
  rw [add_zero] at hm
  exact hm

private theorem m156_natF_one {F : Type u} [OrderedField F] :
    (m156_natF 1 : F) = 1 :=
  zero_add (1 : F)

private theorem m156_natF_two {F : Type u} [OrderedField F] :
    (m156_natF 2 : F) = 2 := by
  show ((0 : F) + 1) + 1 = 1 + 1
  rw [zero_add]

private theorem m156_natF_three {F : Type u} [OrderedField F] :
    (m156_natF 3 : F) = 3 := by
  show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1
  rw [zero_add]

private theorem m156_natF_four {F : Type u} [OrderedField F] :
    (m156_natF 4 : F) = 4 := by
  have h22 : (2 : Nat) + 2 = 4 := rfl
  rw [← h22, m156_natF_add 2 2, m156_natF_two]
  rfl

private theorem m156_zero_div {F : Type u} [OrderedField F] (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m156_div_one {F : Type u} [OrderedField F] (a : F) : a / 1 = a := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (ne_of_gt m156_zero_lt_one)).mpr
  exact one_mul a

private theorem m156_div_self {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m156_neg_div_self {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    (-a) / a = -(1 : F) := by
  rw [div_eq_mul_inv, neg_mul, mul_inv_cancel ha]

private theorem m156_div_neg_eq_neg_div {F : Type u} [OrderedField F]
    {a b : F} (hb : b ≠ 0) :
    a / (-b) = (-a) / b := by
  have hnb : -b ≠ 0 := m156_neg_ne_zero hb
  apply Eq.symm
  apply (eq_div_iff_mul_eq hnb).mpr
  calc (-b) * ((-a) / b)
    _ = -(b * ((-a) / b)) := neg_mul b ((-a) / b)
    _ = -(-a) := by rw [mul_div_cancel_left (-a) hb]
    _ = a := neg_neg a

private theorem m156_neg_div_neg {F : Type u} [OrderedField F]
    {a b : F} (hb : b ≠ 0) :
    (-a) / (-b) = a / b := by
  rw [m156_div_neg_eq_neg_div hb, neg_neg]

private theorem m156_neg_mul_neg_one {F : Type u} [OrderedField F] (x : F) :
    (-(1 : F)) * (-x) = x := by
  rw [neg_mul_neg, one_mul]

private theorem m156_sub_sub_self_left {F : Type u} [OrderedField F] (a b : F) :
    a - (a - b) = b := by
  calc a - (a - b)
    _ = a + (-(a + (-b))) := by rw [sub_eq_add_neg a (a - b), sub_eq_add_neg a b]
    _ = a + ((-a) + b) := by rw [neg_add, neg_neg]
    _ = (a + (-a)) + b := (add_assoc a (-a) b).symm
    _ = b := by rw [add_neg_cancel, zero_add]

private theorem m156_add_sub_add_left {F : Type u} [OrderedField F] (a x y : F) :
    (a + x) - (a + y) = x - y := by
  calc (a + x) - (a + y)
    _ = (a + x) + ((-a) + (-y)) := by rw [sub_eq_add_neg, neg_add]
    _ = (a + (-a)) + (x + (-y)) := add_add_add_comm a x (-a) (-y)
    _ = x - y := by rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]

private theorem m156_add_sub_add_right {F : Type u} [OrderedField F] (x y c : F) :
    (x + c) - (y + c) = x - y := by
  rw [add_comm x c, add_comm y c]
  exact m156_add_sub_add_left c x y

private theorem m156_sub_pair_rearrange {F : Type u} [OrderedField F] (P1 P2 Q1 Q2 : F) :
    (P1 + P2) - (Q1 + Q2) = (P1 - Q1) - (Q2 - P2) := by
  calc (P1 + P2) - (Q1 + Q2)
    _ = (P1 + P2) + ((-Q1) + (-Q2)) := by rw [sub_eq_add_neg, neg_add]
    _ = (P1 + (-Q1)) + ((-Q2) + P2) := by
        rw [add_add_add_comm P1 P2 (-Q1) (-Q2), add_comm P2 (-Q2)]
    _ = (P1 - Q1) + (-(Q2 + (-P2))) := by
        rw [← sub_eq_add_neg P1 Q1, neg_add Q2 (-P2), neg_neg P2]
    _ = (P1 - Q1) - (Q2 - P2) := by
        rw [← sub_eq_add_neg Q2 P2, ← sub_eq_add_neg (P1 - Q1) (Q2 - P2)]

private theorem m156_neg_of_neg_mul_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : a < 0) (hb : (0 : F) < b) : a * b < 0 := by
  have hna : (0 : F) < -a := neg_pos_of_neg ha
  have hm : (0 : F) < (-a) * b := OrderedField.mul_pos hna hb
  rw [neg_mul] at hm
  have hadd := OrderedField.add_lt_add_left hm (a * b)
  rw [add_zero, add_neg_cancel] at hadd
  exact hadd

private theorem m156_div_neg_of_neg_of_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : a < 0) (hb : (0 : F) < b) : a / b < 0 := by
  rw [div_eq_mul_inv]
  exact m156_neg_of_neg_mul_pos ha (inv_pos hb)

private theorem m156_div_lt_one_of_lt {F : Type u} [OrderedField F]
    {a b : F} (hb : (0 : F) < b) (hab : a < b) : a / b < 1 := by
  have hne : b ≠ 0 := ne_of_gt hb
  have hm : a * inv b < b * inv b := mul_lt_mul_of_pos_right hab (inv_pos hb)
  rw [← div_eq_mul_inv a b, mul_inv_cancel hne] at hm
  exact hm

private theorem m156_one_lt_div_of_lt {F : Type u} [OrderedField F]
    {a b : F} (hb : (0 : F) < b) (hba : b < a) : (1 : F) < a / b := by
  have hne : b ≠ 0 := ne_of_gt hb
  have hm : b * inv b < a * inv b := mul_lt_mul_of_pos_right hba (inv_pos hb)
  rw [mul_inv_cancel hne, ← div_eq_mul_inv a b] at hm
  exact hm

private theorem m156_one_lt_sq_of_one_lt {F : Type u} [OrderedField F]
    {x : F} (hx : (1 : F) < x) : (1 : F) < sq x := by
  unfold sq
  have hx_pos : (0 : F) < x := OrderedField.lt_trans m156_zero_lt_one hx
  have h1 : (1 : F) * x < x * x := mul_lt_mul_of_pos_right hx hx_pos
  rw [one_mul] at h1
  exact OrderedField.lt_trans hx h1

private theorem m156_powF_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) : ∀ (n : Nat), (0 : F) < m156_powF x n
  | 0 => m156_zero_lt_one
  | Nat.succ n => OrderedField.mul_pos hx (m156_powF_pos hx n)

private theorem m156_powF_gt_one_succ {F : Type u} [OrderedField F]
    {x : F} (hx : (1 : F) < x) : ∀ (m : Nat), (1 : F) < m156_powF x (Nat.succ m)
  | 0 => by
      show (1 : F) < x * 1
      rw [mul_one]
      exact hx
  | Nat.succ m => by
      show (1 : F) < x * m156_powF x (Nat.succ m)
      have ih : (1 : F) < m156_powF x (Nat.succ m) := m156_powF_gt_one_succ hx m
      have hx_pos : (0 : F) < x := OrderedField.lt_trans m156_zero_lt_one hx
      have hm : x * 1 < x * m156_powF x (Nat.succ m) := mul_lt_mul_of_pos_left ih hx_pos
      rw [mul_one] at hm
      exact OrderedField.lt_trans hx hm

private theorem m156_powF_lt_one_succ {F : Type u} [OrderedField F]
    {x : F} (hx0 : (0 : F) < x) (hx1 : x < 1) :
    ∀ (m : Nat), m156_powF x (Nat.succ m) < 1
  | 0 => by
      show x * 1 < 1
      rw [mul_one]
      exact hx1
  | Nat.succ m => by
      show x * m156_powF x (Nat.succ m) < 1
      have ih : m156_powF x (Nat.succ m) < 1 := m156_powF_lt_one_succ hx0 hx1 m
      have hm : x * m156_powF x (Nat.succ m) < x * 1 := mul_lt_mul_of_pos_left ih hx0
      rw [mul_one] at hm
      exact OrderedField.lt_trans hm hx1

/-- Universal `2x2` Cramer elimination helper:
    from `p * x + q * y = u` and `r * x + s * y = v`, eliminates `y` to yield
    `(p * s - q * r) * x = s * u - q * v`. -/
private theorem m156_cramer2x2_first {F : Type u} [OrderedField F]
    (p q r s x y u v : F)
    (h1 : p * x + q * y = u)
    (h2 : r * x + s * y = v) :
    (p * s - q * r) * x = s * u - q * v := by
  calc (p * s - q * r) * x
    _ = (p * s) * x - (q * r) * x := sub_mul (p * s) (q * r) x
    _ = (s * (p * x) + s * (q * y)) - (q * (r * x) + s * (q * y)) := by
        have hp : (p * s) * x = s * (p * x) := by
          rw [mul_comm p s, mul_assoc]
        have hq : (q * r) * x = q * (r * x) := mul_assoc q r x
        rw [hp, hq, ← m156_add_sub_add_right (s * (p * x)) (q * (r * x)) (s * (q * y))]
    _ = s * (p * x + q * y) - q * (r * x + s * y) := by
        have h_swap : s * (q * y) = q * (s * y) := by
          rw [← mul_assoc s q y, mul_comm s q, mul_assoc q s y]
        rw [← mul_add s (p * x) (q * y), h_swap, ← mul_add q (r * x) (s * y)]
    _ = s * u - q * v := by rw [h1, h2]

/-- Single-port reflected wave Cramer reduction from raw 2-port nodal KCL. -/
private theorem m156_port_reflected_from_kcl {F : Type u} [OrderedField F]
    {G0 Y11 Y12 Y21 Y22 V1 V2 I1 I2 : F}
    (hG0 : G0 ≠ 0)
    (hDelta : m156_yScatDenom G0 Y11 Y12 Y21 Y22 ≠ 0)
    (hI1 : I1 = Y11 * V1 + Y12 * V2)
    (hI2 : I2 = Y21 * V1 + Y22 * V2) :
    m156_refWave G0 V1 I1 =
      (((G0 - Y11) * (G0 + Y22) + Y12 * Y21) / m156_yScatDenom G0 Y11 Y12 Y21 Y22) *
        m156_incWave G0 V1 I1 +
      ((-(2 * G0 * Y12)) / m156_yScatDenom G0 Y11 Y12 Y21 Y22) *
        m156_incWave G0 V2 I2 := by
  let a1 := m156_incWave G0 V1 I1
  let b1 := m156_refWave G0 V1 I1
  let a2 := m156_incWave G0 V2 I2
  let Delta := m156_yScatDenom G0 Y11 Y12 Y21 Y22
  have h2G0 : 2 * G0 ≠ 0 := mul_ne_zero two_ne_zero hG0
  have ha1_2G0 : a1 * (2 * G0) = G0 * V1 + I1 := div_mul_cancel (G0 * V1 + I1) h2G0
  have hb1_2G0 : b1 * (2 * G0) = G0 * V1 - I1 := div_mul_cancel (G0 * V1 - I1) h2G0
  have ha2_2G0 : a2 * (2 * G0) = G0 * V2 + I2 := div_mul_cancel (G0 * V2 + I2) h2G0
  have hab_V1 : a1 + b1 = V1 := by
    apply eq_of_mul_right_cancel h2G0
    calc (a1 + b1) * (2 * G0)
      _ = a1 * (2 * G0) + b1 * (2 * G0) := add_mul a1 b1 (2 * G0)
      _ = (G0 * V1 + I1) + (G0 * V1 - I1) := by rw [ha1_2G0, hb1_2G0]
      _ = (G0 * V1 + G0 * V1) + (I1 - I1) := by
          rw [sub_eq_add_neg (G0 * V1) I1, add_add_add_comm, ← sub_eq_add_neg]
      _ = V1 * (2 * G0) := by
          rw [sub_self, add_zero]
          show G0 * V1 + G0 * V1 = V1 * ((1 + 1) * G0)
          rw [add_mul (1 : F) 1 G0, one_mul, mul_add V1 G0 G0, mul_comm V1 G0]
  have hb1_eq : b1 = V1 - a1 := by
    rw [← hab_V1, add_comm a1 b1, add_sub_cancel]
  have h_eq1 : (G0 + Y11) * V1 + Y12 * V2 = a1 * (2 * G0) := by
    rw [ha1_2G0, hI1, ← add_assoc (G0 * V1) (Y11 * V1) (Y12 * V2), ← add_mul G0 Y11 V1]
  have h_eq2 : Y21 * V1 + (G0 + Y22) * V2 = a2 * (2 * G0) := by
    rw [ha2_2G0, hI2, add_comm (Y21 * V1) (Y22 * V2),
        ← add_assoc (G0 * V2) (Y22 * V2) (Y21 * V1), ← add_mul G0 Y22 V2,
        add_comm ((G0 + Y22) * V2) (Y21 * V1)]
  have h_cramer : Delta * V1 = (G0 + Y22) * (a1 * (2 * G0)) - Y12 * (a2 * (2 * G0)) :=
    m156_cramer2x2_first (G0 + Y11) Y12 Y21 (G0 + Y22) V1 V2 (a1 * (2 * G0)) (a2 * (2 * G0))
      h_eq1 h_eq2
  have h_2G0_sub : 2 * G0 - (G0 + Y11) = G0 - Y11 := by
    show (1 + 1) * G0 - (G0 + Y11) = G0 - Y11
    rw [add_mul (1 : F) 1 G0, one_mul]
    exact m156_add_sub_add_left G0 G0 Y11
  apply eq_of_mul_right_cancel hDelta
  have h_lhs : b1 * Delta =
      ((G0 - Y11) * (G0 + Y22) + Y12 * Y21) * a1 + (-(2 * G0 * Y12)) * a2 := by
    calc b1 * Delta
      _ = Delta * (V1 - a1) := by rw [mul_comm b1 Delta, hb1_eq]
      _ = Delta * V1 - Delta * a1 := mul_sub Delta V1 a1
      _ = ((G0 + Y22) * (a1 * (2 * G0)) - Y12 * (a2 * (2 * G0))) -
            ((G0 + Y11) * (G0 + Y22) - Y12 * Y21) * a1 := by
          rw [h_cramer]
          rfl
      _ = (((2 * G0) * (G0 + Y22)) * a1 + (-(2 * G0 * Y12)) * a2) -
            (((G0 + Y11) * (G0 + Y22)) * a1 - (Y12 * Y21) * a1) := by
          have ht1 : (G0 + Y22) * (a1 * (2 * G0)) = ((2 * G0) * (G0 + Y22)) * a1 := by
            rw [mul_comm a1 (2 * G0), ← mul_assoc (G0 + Y22) (2 * G0) a1,
                mul_comm (G0 + Y22) (2 * G0)]
          have ht2 : -(Y12 * (a2 * (2 * G0))) = (-(2 * G0 * Y12)) * a2 := by
            rw [mul_comm a2 (2 * G0), ← mul_assoc Y12 (2 * G0) a2,
                mul_comm Y12 (2 * G0), ← neg_mul (2 * G0 * Y12) a2]
          rw [sub_eq_add_neg ((G0 + Y22) * (a1 * (2 * G0))) (Y12 * (a2 * (2 * G0))),
              ht1, ht2, sub_mul ((G0 + Y11) * (G0 + Y22)) (Y12 * Y21) a1]
      _ = ((((2 * G0) * (G0 + Y22)) * a1 - ((G0 + Y11) * (G0 + Y22)) * a1) +
            (Y12 * Y21) * a1) + (-(2 * G0 * Y12)) * a2 := by
          let X := ((2 * G0) * (G0 + Y22)) * a1
          let Y := (-(2 * G0 * Y12)) * a2
          let Z := ((G0 + Y11) * (G0 + Y22)) * a1
          let W := (Y12 * Y21) * a1
          show (X + Y) - (Z - W) = ((X - Z) + W) + Y
          calc (X + Y) - (Z - W)
            _ = (X + Y) + ((-Z) + W) := by
                rw [sub_eq_add_neg (X + Y) (Z - W), sub_eq_add_neg Z W, neg_add, neg_neg]
            _ = (Y + X) + ((-Z) + W) := by rw [add_comm X Y]
            _ = Y + (X + ((-Z) + W)) := add_assoc Y X ((-Z) + W)
            _ = (X + ((-Z) + W)) + Y := add_comm Y _
            _ = ((X - Z) + W) + Y := by rw [← add_assoc X (-Z) W, ← sub_eq_add_neg X Z]
      _ = ((G0 - Y11) * (G0 + Y22) + Y12 * Y21) * a1 + (-(2 * G0 * Y12)) * a2 := by
          rw [← sub_mul ((2 * G0) * (G0 + Y22)) ((G0 + Y11) * (G0 + Y22)) a1,
              ← sub_mul (2 * G0) (G0 + Y11) (G0 + Y22), h_2G0_sub,
              ← add_mul ((G0 - Y11) * (G0 + Y22)) (Y12 * Y21) a1]
  have h_rhs :
      ((((G0 - Y11) * (G0 + Y22) + Y12 * Y21) / Delta) * a1 +
        ((-(2 * G0 * Y12)) / Delta) * a2) * Delta =
      ((G0 - Y11) * (G0 + Y22) + Y12 * Y21) * a1 + (-(2 * G0 * Y12)) * a2 := by
    let N11 := (G0 - Y11) * (G0 + Y22) + Y12 * Y21
    let N12 := -(2 * G0 * Y12)
    show ((N11 / Delta) * a1 + (N12 / Delta) * a2) * Delta = N11 * a1 + N12 * a2
    calc ((N11 / Delta) * a1 + (N12 / Delta) * a2) * Delta
      _ = ((N11 / Delta) * a1) * Delta + ((N12 / Delta) * a2) * Delta :=
          add_mul _ _ Delta
      _ = ((N11 / Delta) * Delta) * a1 + ((N12 / Delta) * Delta) * a2 := by
          rw [mul_assoc (N11 / Delta) a1 Delta, mul_comm a1 Delta,
              ← mul_assoc (N11 / Delta) Delta a1,
              mul_assoc (N12 / Delta) a2 Delta, mul_comm a2 Delta,
              ← mul_assoc (N12 / Delta) Delta a2]
      _ = N11 * a1 + N12 * a2 := by
          rw [div_mul_cancel N11 hDelta, div_mul_cancel N12 hDelta]
  exact h_lhs.trans h_rhs.symm

-- ============================================================================
-- SECTION 3: PUBLIC THEOREMS (16 ZERO-AXIOM DISCOVERIES + BENCHTOP WITNESS)
-- ============================================================================

/-- **Theorem 1 (`m156_admittance_to_abcd_kcl_and_det_identity`)**:
    **Universal Admittance-to-ABCD Transfer & Determinant Identity**:
    From raw 2-port nodal KCL (`I_1 = Y_11 V_1 + Y_12 V_2`, `I_2 = Y_21 V_1 + Y_22 V_2`)
    with `Y_21 ≠ 0`, the transfer parameters `A = -Y_22 / Y_21`, `B = -1 / Y_21`,
    `C = -(Y_11 * Y_22 - Y_12 * Y_21) / Y_21`, `D = -Y_11 / Y_21` satisfy:
    (1) `V_1 = A * V_2 - B * I_2`,
    (2) `I_1 = C * V_2 - D * I_2`, and
    (3) `m156_abcdDet A B C D = A * D - B * C = Y_12 / Y_21`! -/
theorem m156_admittance_to_abcd_kcl_and_det_identity {F : Type u} [OrderedField F]
    {Y11 Y12 Y21 Y22 V1 V2 I1 I2 : F}
    (hY21 : Y21 ≠ 0)
    (h_kcl1 : I1 = Y11 * V1 + Y12 * V2)
    (h_kcl2 : I2 = Y21 * V1 + Y22 * V2) :
    let A := m156_yToA Y21 Y22
    let B := m156_yToB Y21
    let C := m156_yToC Y11 Y12 Y21 Y22
    let D := m156_yToD Y11 Y21
    V1 = A * V2 - B * I2 ∧
    I1 = C * V2 - D * I2 ∧
    m156_abcdDet A B C D = Y12 / Y21 := by
  let A := m156_yToA Y21 Y22
  let B := m156_yToB Y21
  let C := m156_yToC Y11 Y12 Y21 Y22
  let D := m156_yToD Y11 Y21
  have hAY : A * Y21 = -Y22 := div_mul_cancel (-Y22) hY21
  have hBY : B * Y21 = -(1 : F) := div_mul_cancel (-(1 : F)) hY21
  have hCY : C * Y21 = -(Y11 * Y22 - Y12 * Y21) :=
    div_mul_cancel (-(Y11 * Y22 - Y12 * Y21)) hY21
  have hDY : D * Y21 = -Y11 := div_mul_cancel (-Y11) hY21
  have hY21V1 : Y21 * V1 = I2 - Y22 * V2 := by
    rw [h_kcl2, add_sub_cancel]
  have hV1 : V1 = A * V2 - B * I2 := by
    apply eq_of_mul_right_cancel hY21
    calc V1 * Y21
      _ = Y21 * V1 := mul_comm V1 Y21
      _ = I2 - Y22 * V2 := hY21V1
      _ = (-Y22) * V2 - (-(1 : F)) * I2 := by
          rw [neg_mul Y22 V2, neg_mul (1 : F) I2, one_mul,
              sub_eq_add_neg (-(Y22 * V2)) (-(I2)), neg_neg,
              add_comm (-(Y22 * V2)) I2, ← sub_eq_add_neg]
      _ = (A * Y21) * V2 - (B * Y21) * I2 := by rw [hAY, hBY]
      _ = (A * V2) * Y21 - (B * I2) * Y21 := by
          rw [mul_assoc A Y21 V2, mul_comm Y21 V2, ← mul_assoc A V2 Y21,
              mul_assoc B Y21 I2, mul_comm Y21 I2, ← mul_assoc B I2 Y21]
      _ = (A * V2 - B * I2) * Y21 := (sub_mul (A * V2) (B * I2) Y21).symm
  have hI1 : I1 = C * V2 - D * I2 := by
    apply eq_of_mul_right_cancel hY21
    calc I1 * Y21
      _ = (Y11 * V1 + Y12 * V2) * Y21 := by rw [h_kcl1]
      _ = Y11 * (Y21 * V1) + (Y12 * Y21) * V2 := by
          rw [add_mul, mul_assoc Y11 V1 Y21, mul_comm V1 Y21,
              mul_assoc Y12 V2 Y21, mul_comm V2 Y21, ← mul_assoc Y12 Y21 V2]
      _ = Y11 * (I2 - Y22 * V2) + (Y12 * Y21) * V2 := by rw [hY21V1]
      _ = (Y11 * I2 - (Y11 * Y22) * V2) + (Y12 * Y21) * V2 := by
          rw [mul_sub, ← mul_assoc Y11 Y22 V2]
      _ = (-(Y11 * Y22 - Y12 * Y21)) * V2 - (-Y11) * I2 := by
          rw [neg_sub (Y11 * Y22) (Y12 * Y21), sub_mul (Y12 * Y21) (Y11 * Y22) V2,
              neg_mul Y11 I2, sub_eq_add_neg ((Y12 * Y21) * V2 - (Y11 * Y22) * V2) (-(Y11 * I2)),
              neg_neg, add_comm ((Y12 * Y21) * V2 - (Y11 * Y22) * V2) (Y11 * I2),
              sub_eq_add_neg (Y11 * I2) ((Y11 * Y22) * V2),
              sub_eq_add_neg ((Y12 * Y21) * V2) ((Y11 * Y22) * V2),
              add_comm ((Y12 * Y21) * V2) (-((Y11 * Y22) * V2)),
              ← add_assoc (Y11 * I2) (-((Y11 * Y22) * V2)) ((Y12 * Y21) * V2)]
      _ = (C * Y21) * V2 - (D * Y21) * I2 := by rw [hCY, hDY]
      _ = (C * V2) * Y21 - (D * I2) * Y21 := by
          rw [mul_assoc C Y21 V2, mul_comm Y21 V2, ← mul_assoc C V2 Y21,
              mul_assoc D Y21 I2, mul_comm Y21 I2, ← mul_assoc D I2 Y21]
      _ = (C * V2 - D * I2) * Y21 := (sub_mul (C * V2) (D * I2) Y21).symm
  have hDet : m156_abcdDet A B C D = Y12 / Y21 := by
    have hY21_sq : Y21 * Y21 ≠ 0 := mul_ne_zero hY21 hY21
    apply eq_of_mul_right_cancel hY21_sq
    unfold m156_abcdDet
    calc (A * D - B * C) * (Y21 * Y21)
      _ = (A * D) * (Y21 * Y21) - (B * C) * (Y21 * Y21) :=
          sub_mul (A * D) (B * C) (Y21 * Y21)
      _ = (A * Y21) * (D * Y21) - (B * Y21) * (C * Y21) := by
          rw [mul_mul_mul_comm A D Y21 Y21, mul_mul_mul_comm B C Y21 Y21]
      _ = (-Y22) * (-Y11) - (-(1 : F)) * (-(Y11 * Y22 - Y12 * Y21)) := by
          rw [hAY, hDY, hBY, hCY]
      _ = Y11 * Y22 - (Y11 * Y22 - Y12 * Y21) := by
          rw [neg_mul_neg Y22 Y11, mul_comm Y22 Y11, m156_neg_mul_neg_one]
      _ = Y12 * Y21 := m156_sub_sub_self_left (Y11 * Y22) (Y12 * Y21)
      _ = ((Y12 / Y21) * Y21) * Y21 := by rw [div_mul_cancel Y12 hY21]
      _ = (Y12 / Y21) * (Y21 * Y21) := mul_assoc (Y12 / Y21) Y21 Y21
  exact ⟨hV1, hI1, hDet⟩

/-- **Theorem 2 (`m156_abcd_symplectic_form_scaling`)**:
    **Symplectic Liouville Phase-Space 2-Form Scaling Identity**:
    For any two 2-port trajectories `(V1_a, I1_a, V2_a, I2_a)` and `(V1_b, I1_b, V2_b, I2_b)`
    obeying the ABCD transfer equations (`V_1 = A V_2 - B I_2`, `I_1 = C V_2 - D I_2`, with
    outgoing port-2 current `J_2 = -I_2`), the oriented symplectic phase-space area scales
    by `m156_abcdDet A B C D = A * D - B * C`:
    `m156_symplecticForm V1_a I1_a V1_b I1_b = m156_abcdDet A B C D * m156_symplecticForm V2_a (-I2_a) V2_b (-I2_b)`. -/
theorem m156_abcd_symplectic_form_scaling {F : Type u} [OrderedField F]
    {A B C D V1a I1a V2a I2a V1b I1b V2b I2b : F}
    (hV1a : V1a = A * V2a - B * I2a) (hI1a : I1a = C * V2a - D * I2a)
    (hV1b : V1b = A * V2b - B * I2b) (hI1b : I1b = C * V2b - D * I2b) :
    m156_symplecticForm V1a I1a V1b I1b =
      m156_abcdDet A B C D * m156_symplecticForm V2a (-I2a) V2b (-I2b) := by
  let J2a := -I2a
  let J2b := -I2b
  have hVa : V1a = A * V2a + B * J2a := by
    rw [hV1a, sub_eq_add_neg, ← mul_neg B I2a]
  have hIa : I1a = C * V2a + D * J2a := by
    rw [hI1a, sub_eq_add_neg, ← mul_neg D I2a]
  have hVb : V1b = A * V2b + B * J2b := by
    rw [hV1b, sub_eq_add_neg, ← mul_neg B I2b]
  have hIb : I1b = C * V2b + D * J2b := by
    rw [hI1b, sub_eq_add_neg, ← mul_neg D I2b]
  unfold m156_symplecticForm m156_abcdDet
  rw [hVa, hIa, hVb, hIb]
  let U := (A * C) * (V2a * V2b)
  let W := (B * D) * (J2a * J2b)
  let P1 := (A * D) * (V2a * J2b)
  let P2 := (B * C) * (J2a * V2b)
  let Q1 := (A * D) * (J2a * V2b)
  let Q2 := (B * C) * (V2a * J2b)
  have h_left :
      (A * V2a + B * J2a) * (C * V2b + D * J2b) = (U + W) + (P1 + P2) := by
    calc (A * V2a + B * J2a) * (C * V2b + D * J2b)
      _ = ((A * V2a) * (C * V2b) + (A * V2a) * (D * J2b)) +
            ((B * J2a) * (C * V2b) + (B * J2a) * (D * J2b)) := by
          rw [add_mul, mul_add (A * V2a), mul_add (B * J2a)]
      _ = (U + P1) + (P2 + W) := by
          rw [mul_mul_mul_comm A V2a C V2b, mul_mul_mul_comm A V2a D J2b,
              mul_mul_mul_comm B J2a C V2b, mul_mul_mul_comm B J2a D J2b]
      _ = (U + W) + (P1 + P2) := by
          rw [add_comm P2 W, add_add_add_comm U P1 W P2]
  have h_right :
      (C * V2a + D * J2a) * (A * V2b + B * J2b) = (U + W) + (Q1 + Q2) := by
    calc (C * V2a + D * J2a) * (A * V2b + B * J2b)
      _ = ((C * V2a) * (A * V2b) + (C * V2a) * (B * J2b)) +
            ((D * J2a) * (A * V2b) + (D * J2a) * (B * J2b)) := by
          rw [add_mul, mul_add (C * V2a), mul_add (D * J2a)]
      _ = (U + Q2) + (Q1 + W) := by
          rw [mul_mul_mul_comm C V2a A V2b, mul_comm C A,
              mul_mul_mul_comm C V2a B J2b, mul_comm C B,
              mul_mul_mul_comm D J2a A V2b, mul_comm D A,
              mul_mul_mul_comm D J2a B J2b, mul_comm D B]
      _ = (U + W) + (Q1 + Q2) := by
          rw [add_comm Q1 W, add_add_add_comm U Q2 W Q1, add_comm Q2 Q1]
  calc (A * V2a + B * J2a) * (C * V2b + D * J2b) -
         (C * V2a + D * J2a) * (A * V2b + B * J2b)
    _ = ((U + W) + (P1 + P2)) - ((U + W) + (Q1 + Q2)) := by rw [h_left, h_right]
    _ = (P1 + P2) - (Q1 + Q2) := m156_add_sub_add_left (U + W) (P1 + P2) (Q1 + Q2)
    _ = (P1 - Q1) - (Q2 - P2) := m156_sub_pair_rearrange P1 P2 Q1 Q2
    _ = (A * D) * (V2a * J2b - J2a * V2b) - (B * C) * (V2a * J2b - J2a * V2b) := by
        rw [← mul_sub (A * D) (V2a * J2b) (J2a * V2b),
            ← mul_sub (B * C) (V2a * J2b) (J2a * V2b)]
    _ = (A * D - B * C) * (V2a * J2b - J2a * V2b) :=
        (sub_mul (A * D) (B * C) (V2a * J2b - J2a * V2b)).symm

/-- **Theorem 3 (`m156_symplectic_liouville_reciprocity_iff`)**:
    **Exact Symplectic Liouville Phase-Space Conservation-Breaking Dichotomy (`iff`)**:
    For any 2-port with `Y_21 ≠ 0`, Liouville symplectic determinant conservation
    `det(ABCD) = 1` holds **if and only if** Rayleigh-Lorentz reciprocity `Y_12 = Y_21` holds! -/
theorem m156_symplectic_liouville_reciprocity_iff {F : Type u} [OrderedField F]
    {Y11 Y12 Y21 Y22 : F} (hY21 : Y21 ≠ 0) :
    m156_abcdDet (m156_yToA Y21 Y22) (m156_yToB Y21)
      (m156_yToC Y11 Y12 Y21 Y22) (m156_yToD Y11 Y21) = 1 ↔
    Y12 = Y21 := by
  have hDet :
      m156_abcdDet (m156_yToA Y21 Y22) (m156_yToB Y21)
        (m156_yToC Y11 Y12 Y21 Y22) (m156_yToD Y11 Y21) = Y12 / Y21 :=
    (m156_admittance_to_abcd_kcl_and_det_identity
      (V1 := 0) (V2 := 0) (I1 := Y11 * 0 + Y12 * 0) (I2 := Y21 * 0 + Y22 * 0)
      hY21 rfl rfl).2.2
  rw [hDet]
  constructor
  · intro h_eq1
    calc Y12
      _ = (Y12 / Y21) * Y21 := (div_mul_cancel Y12 hY21).symm
      _ = (1 : F) * Y21 := by rw [h_eq1]
      _ = Y21 := one_mul Y21
  · intro h_rec
    rw [h_rec]
    exact m156_div_self hY21

/-- **Theorem 4 (`m156_tellegen_gyrator_antisymplectic_lossless`)**:
    **Tellegen Gyrator Exact Anti-Symplectic Orientation Reversal & 100% Losslessness**:
    For a Tellegen Gyrator (`Y_11 = 0, Y_22 = 0, Y_12 = g, Y_21 = -g`, `g ≠ 0`):
    (1) `Y_21 = -g ≠ 0`, `A = 0`, `B = 1 / g`, `C = g`, `D = 0`,
    (2) `m156_abcdDet A B C D = -1` and `m156_abcdDet A B C D ≠ 1` (strictly breaking
        symplectic determinant `+1` by reversing phase-space orientation!),
    (3) Yet for ALL port voltages and KCL currents (`I_1 = 0 * V_1 + g * V_2`,
        `I_2 = (-g) * V_1 + 0 * V_2`), instantaneous total port power vanishes
        identically: `V_1 * I_1 + V_2 * I_2 = 0`! -/
theorem m156_tellegen_gyrator_antisymplectic_lossless {F : Type u} [OrderedField F]
    {g : F} (hg : g ≠ 0) :
    let Y11 : F := 0
    let Y12 : F := g
    let Y21 : F := -g
    let Y22 : F := 0
    let A := m156_yToA Y21 Y22
    let B := m156_yToB Y21
    let C := m156_yToC Y11 Y12 Y21 Y22
    let D := m156_yToD Y11 Y21
    Y21 ≠ 0 ∧
    A = 0 ∧ B = (1 : F) / g ∧ C = g ∧ D = 0 ∧
    m156_abcdDet A B C D = -(1 : F) ∧
    m156_abcdDet A B C D ≠ 1 ∧
    (∀ V1 V2 I1 I2 : F,
      I1 = Y11 * V1 + Y12 * V2 →
      I2 = Y21 * V1 + Y22 * V2 →
      V1 * I1 + V2 * I2 = 0) := by
  let Y11 : F := 0
  let Y12 : F := g
  let Y21 : F := -g
  let Y22 : F := 0
  let A := m156_yToA Y21 Y22
  let B := m156_yToB Y21
  let C := m156_yToC Y11 Y12 Y21 Y22
  let D := m156_yToD Y11 Y21
  have hY21 : Y21 ≠ 0 := m156_neg_ne_zero hg
  have hA : A = 0 := by
    unfold A m156_yToA
    show (-(0 : F)) / (-g) = 0
    rw [neg_zero, m156_zero_div]
  have hB : B = (1 : F) / g := by
    unfold B m156_yToB
    exact m156_neg_div_neg hg
  have hC : C = g := by
    unfold C m156_yToC
    show (-((0 : F) * 0 - g * (-g))) / (-g) = g
    rw [zero_mul, sub_eq_add_neg (0 : F) (g * (-g)), zero_add, neg_neg]
    exact mul_div_cancel_right g hY21
  have hD : D = 0 := by
    unfold D m156_yToD
    show (-(0 : F)) / (-g) = 0
    rw [neg_zero, m156_zero_div]
  have hDet : m156_abcdDet A B C D = -(1 : F) := by
    have hId := (m156_admittance_to_abcd_kcl_and_det_identity
      (Y11 := Y11) (Y12 := Y12) (Y21 := Y21) (Y22 := Y22)
      (V1 := 0) (V2 := 0) (I1 := Y11 * 0 + Y12 * 0) (I2 := Y21 * 0 + Y22 * 0)
      hY21 rfl rfl).2.2
    rw [hId]
    show g / (-g) = -(1 : F)
    rw [m156_div_neg_eq_neg_div hg]
    exact m156_neg_div_self hg
  have hDetNe1 : m156_abcdDet A B C D ≠ 1 := by
    rw [hDet]
    exact m156_neg_one_ne_one
  have hLossless : ∀ V1 V2 I1 I2 : F,
      I1 = Y11 * V1 + Y12 * V2 →
      I2 = Y21 * V1 + Y22 * V2 →
      V1 * I1 + V2 * I2 = 0 := by
    intro V1 V2 I1 I2 h1 h2
    rw [h1, h2]
    show V1 * ((0 : F) * V1 + g * V2) + V2 * ((-g) * V1 + (0 : F) * V2) = 0
    rw [zero_mul, zero_add, zero_mul, add_zero, neg_mul g V1, mul_neg V2 (g * V1)]
    have h_comm : V2 * (g * V1) = V1 * (g * V2) := by
      rw [← mul_assoc V2 g V1, mul_comm V2 g, mul_assoc g V2 V1,
          mul_comm V2 V1, ← mul_assoc g V1 V2, mul_comm g V1, mul_assoc V1 g V2]
    rw [h_comm, add_neg_cancel]
  exact ⟨hY21, hA, hB, hC, hD, hDet, hDetNe1, hLossless⟩

/-- **Theorem 5 (`m156_hybrid_bridge_abcd_det_formula`)**:
    **Hybrid Resistor-Transconductance / Gyrator-Bridge Transfer Determinant Formula**:
    For a resistive bridge `G` asymmetrically shunted by active transconductance / gyrator
    coupling `g_m` (`Y_12 = -G + g_m`, `Y_21 = -G - g_m` with `G + g_m ≠ 0`),
    `Y_21 ≠ 0` and `det(ABCD) = (G - g_m) / (G + g_m)`. -/
theorem m156_hybrid_bridge_abcd_det_formula {F : Type u} [OrderedField F]
    (Y11 Y22 G gm : F) (h_sum : G + gm ≠ 0) :
    let Y12 := -G + gm
    let Y21 := -G - gm
    Y21 ≠ 0 ∧
    m156_abcdDet (m156_yToA Y21 Y22) (m156_yToB Y21)
      (m156_yToC Y11 Y12 Y21 Y22) (m156_yToD Y11 Y21) = (G - gm) / (G + gm) := by
  let Y12 := -G + gm
  let Y21 := -G - gm
  have hY21_eq : Y21 = -(G + gm) := by
    unfold Y21
    rw [sub_eq_add_neg (-G) gm, ← neg_add G gm]
  have hY12_eq : Y12 = -(G - gm) := by
    calc -G + gm
      _ = (-G) + (-(-gm)) := by rw [neg_neg gm]
      _ = -(G + (-gm)) := (neg_add G (-gm)).symm
      _ = -(G - gm) := by rw [← sub_eq_add_neg G gm]
  have hY21_ne : Y21 ≠ 0 := by
    rw [hY21_eq]
    exact m156_neg_ne_zero h_sum
  have hId := (m156_admittance_to_abcd_kcl_and_det_identity
    (Y11 := Y11) (Y12 := Y12) (Y21 := Y21) (Y22 := Y22)
    (V1 := 0) (V2 := 0) (I1 := Y11 * 0 + Y12 * 0) (I2 := Y21 * 0 + Y22 * 0)
    hY21_ne rfl rfl).2.2
  have hRatio : Y12 / Y21 = (G - gm) / (G + gm) := by
    rw [hY12_eq, hY21_eq]
    exact m156_neg_div_neg h_sum
  exact ⟨hY21_ne, hId.trans hRatio⟩

/-- **Theorem 6 (`m156_hybrid_bridge_four_phase_space_regimes`)**:
    **Complete Four-Regime Non-Symplectic Liouville Phase-Space Classification**:
    For the Hybrid Resistor-Transconductance 2-Port (`Y_12 = -G + g_m`, `Y_21 = -G - g_m`)
    with passive bridge conductance `0 < G`:
    (1) **Orientation Reversal (`det < 0`)** when `G < g_m`,
    (2) **Singular Unilateral Phase-Space Collapse (`det = 0`)** at `g_m = G` (`Y_12 = 0`, `Y_21 = -2 G ≠ 0`),
    (3) **Strict Phase-Space Contraction (`0 < det < 1`)** when `0 < g_m < G`,
    (4) **Strict Phase-Space Expansion (`1 < det`)** when `0 < G + g_m` and `g_m < 0`! -/
theorem m156_hybrid_bridge_four_phase_space_regimes {F : Type u} [OrderedField F]
    (Y11 Y22 G : F) (hG : (0 : F) < G) :
    -- (1) Orientation reversal: G < gm → det < 0
    (∀ gm : F, G < gm →
      m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)) < 0) ∧
    -- (2) Singular unilateral collapse at gm = G: det = 0
    (m156_abcdDet (m156_yToA (-G - G) Y22) (m156_yToB (-G - G))
      (m156_yToC Y11 (-G + G) (-G - G) Y22) (m156_yToD Y11 (-G - G)) = 0) ∧
    -- (3) Strict phase-space contraction: 0 < gm < G → 0 < det ∧ det < 1
    (∀ gm : F, (0 : F) < gm → gm < G →
      (0 : F) < m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)) ∧
      m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)) < 1) ∧
    -- (4) Strict phase-space expansion: 0 < G + gm ∧ gm < 0 → 1 < det
    (∀ gm : F, (0 : F) < G + gm → gm < 0 →
      (1 : F) < m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm))) := by
  have h1 : ∀ gm : F, G < gm →
      m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)) < 0 := by
    intro gm hG_lt_gm
    have hgm_pos : (0 : F) < gm := OrderedField.lt_trans hG hG_lt_gm
    have hsum_pos : (0 : F) < G + gm := add_pos hG hgm_pos
    have hform := (m156_hybrid_bridge_abcd_det_formula Y11 Y22 G gm (ne_of_gt hsum_pos)).2
    rw [hform]
    have hdiff_neg : G - gm < 0 := by
      have hsub_pos : (0 : F) < gm - G := sub_pos_of_lt hG_lt_gm
      have hadd := OrderedField.add_lt_add_left hsub_pos (G - gm)
      rw [add_zero, ← neg_sub G gm, add_neg_cancel] at hadd
      exact hadd
    exact m156_div_neg_of_neg_of_pos hdiff_neg hsum_pos
  have h2 :
      m156_abcdDet (m156_yToA (-G - G) Y22) (m156_yToB (-G - G))
        (m156_yToC Y11 (-G + G) (-G - G) Y22) (m156_yToD Y11 (-G - G)) = 0 := by
    have hGG_pos : (0 : F) < G + G := add_pos hG hG
    have hform := (m156_hybrid_bridge_abcd_det_formula Y11 Y22 G G (ne_of_gt hGG_pos)).2
    rw [hform, sub_self, m156_zero_div]
  have h3 : ∀ gm : F, (0 : F) < gm → gm < G →
      (0 : F) < m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)) ∧
      m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)) < 1 := by
    intro gm hgm_pos hgm_lt_G
    have hsum_pos : (0 : F) < G + gm := add_pos hG hgm_pos
    have hform := (m156_hybrid_bridge_abcd_det_formula Y11 Y22 G gm (ne_of_gt hsum_pos)).2
    rw [hform]
    have hdiff_pos : (0 : F) < G - gm := sub_pos_of_lt hgm_lt_G
    have h_lt_sum : G - gm < G + gm := by
      have h2gm : (0 : F) < gm + gm := add_pos hgm_pos hgm_pos
      have hm := OrderedField.add_lt_add_left h2gm (G - gm)
      rw [add_zero, ← add_assoc (G - gm) gm gm, sub_add_cancel] at hm
      exact hm
    exact ⟨div_pos hdiff_pos hsum_pos, m156_div_lt_one_of_lt hsum_pos h_lt_sum⟩
  have h4 : ∀ gm : F, (0 : F) < G + gm → gm < 0 →
      (1 : F) < m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)) := by
    intro gm hsum_pos hgm_neg
    have hform := (m156_hybrid_bridge_abcd_det_formula Y11 Y22 G gm (ne_of_gt hsum_pos)).2
    rw [hform]
    have hngm_pos : (0 : F) < -gm := neg_pos_of_neg hgm_neg
    have h2ngm : (0 : F) < (-gm) + (-gm) := add_pos hngm_pos hngm_pos
    have h_sum_lt_diff : G + gm < G - gm := by
      have hm := OrderedField.add_lt_add_left h2ngm (G + gm)
      rw [add_zero, ← add_assoc (G + gm) (-gm) (-gm), add_assoc G gm (-gm),
          add_neg_cancel, add_zero, ← sub_eq_add_neg G gm] at hm
      exact hm
    exact m156_one_lt_div_of_lt hsum_pos h_sum_lt_diff
  exact ⟨h1, h2, h3, h4⟩

/-- **Theorem 7 (`m156_abcd_cascade_composition_and_mul_det`)**:
    **`2x2` ABCD Cascade KCL Composition & Determinant Multiplicativity**:
    (1) Connecting Stage 1 (`T_1`) to Stage 2 (`T_2`) under KCL (`I_2 + I_2' = 0`)
        yields end-to-end ABCD transfer with `T_1 * T_2 = m156_abcdMul T_1 T_2`,
    (2) For ALL `T_1, T_2 : m156_ABCD2x2 F`,
        `m156_matDet (m156_abcdMul T_1 T_2) = m156_matDet T_1 * m156_matDet T_2`! -/
theorem m156_abcd_cascade_composition_and_mul_det {F : Type u} [OrderedField F]
    (T1 T2 : m156_ABCD2x2 F) :
    (∀ V1 I1 V2 I2 I2_next V3 I3 : F,
      V1 = T1.A * V2 - T1.B * I2 →
      I1 = T1.C * V2 - T1.D * I2 →
      I2 + I2_next = 0 →
      V2 = T2.A * V3 - T2.B * I3 →
      I2_next = T2.C * V3 - T2.D * I3 →
      V1 = (m156_abcdMul T1 T2).A * V3 - (m156_abcdMul T1 T2).B * I3 ∧
      I1 = (m156_abcdMul T1 T2).C * V3 - (m156_abcdMul T1 T2).D * I3) ∧
    m156_matDet (m156_abcdMul T1 T2) = m156_matDet T1 * m156_matDet T2 := by
  have h_comp : ∀ V1 I1 V2 I2 I2_next V3 I3 : F,
      V1 = T1.A * V2 - T1.B * I2 →
      I1 = T1.C * V2 - T1.D * I2 →
      I2 + I2_next = 0 →
      V2 = T2.A * V3 - T2.B * I3 →
      I2_next = T2.C * V3 - T2.D * I3 →
      V1 = (m156_abcdMul T1 T2).A * V3 - (m156_abcdMul T1 T2).B * I3 ∧
      I1 = (m156_abcdMul T1 T2).C * V3 - (m156_abcdMul T1 T2).D * I3 := by
    intro V1 I1 V2 I2 I2_next V3 I3 hV1 hI1 hKCL hV2 hI2n
    have h_negI2 : -I2 = I2_next := (eq_neg_of_add_eq_zero hKCL).symm
    have hV1_out : V1 = (m156_abcdMul T1 T2).A * V3 - (m156_abcdMul T1 T2).B * I3 := by
      unfold m156_abcdMul
      calc V1
        _ = T1.A * V2 + T1.B * (-I2) := by
            rw [hV1, sub_eq_add_neg, ← mul_neg T1.B I2]
        _ = T1.A * (T2.A * V3 - T2.B * I3) + T1.B * (T2.C * V3 - T2.D * I3) := by
            rw [h_negI2, hV2, hI2n]
        _ = ((T1.A * T2.A) * V3 - (T1.A * T2.B) * I3) +
              ((T1.B * T2.C) * V3 - (T1.B * T2.D) * I3) := by
            rw [mul_sub, mul_sub, ← mul_assoc T1.A T2.A V3, ← mul_assoc T1.A T2.B I3,
                ← mul_assoc T1.B T2.C V3, ← mul_assoc T1.B T2.D I3]
        _ = (T1.A * T2.A + T1.B * T2.C) * V3 - (T1.A * T2.B + T1.B * T2.D) * I3 := by
            rw [sub_add_sub_comm, ← add_mul (T1.A * T2.A) (T1.B * T2.C) V3,
                ← add_mul (T1.A * T2.B) (T1.B * T2.D) I3]
    have hI1_out : I1 = (m156_abcdMul T1 T2).C * V3 - (m156_abcdMul T1 T2).D * I3 := by
      unfold m156_abcdMul
      calc I1
        _ = T1.C * V2 + T1.D * (-I2) := by
            rw [hI1, sub_eq_add_neg, ← mul_neg T1.D I2]
        _ = T1.C * (T2.A * V3 - T2.B * I3) + T1.D * (T2.C * V3 - T2.D * I3) := by
            rw [h_negI2, hV2, hI2n]
        _ = ((T1.C * T2.A) * V3 - (T1.C * T2.B) * I3) +
              ((T1.D * T2.C) * V3 - (T1.D * T2.D) * I3) := by
            rw [mul_sub, mul_sub, ← mul_assoc T1.C T2.A V3, ← mul_assoc T1.C T2.B I3,
                ← mul_assoc T1.D T2.C V3, ← mul_assoc T1.D T2.D I3]
        _ = (T1.C * T2.A + T1.D * T2.C) * V3 - (T1.C * T2.B + T1.D * T2.D) * I3 := by
            rw [sub_add_sub_comm, ← add_mul (T1.C * T2.A) (T1.D * T2.C) V3,
                ← add_mul (T1.C * T2.B) (T1.D * T2.D) I3]
    exact ⟨hV1_out, hI1_out⟩
  have h_det : m156_matDet (m156_abcdMul T1 T2) = m156_matDet T1 * m156_matDet T2 := by
    let a1 := T1.A
    let b1 := T1.B
    let c1 := T1.C
    let d1 := T1.D
    let a2 := T2.A
    let b2 := T2.B
    let c2 := T2.C
    let d2 := T2.D
    let U := (a1 * c1) * (a2 * b2)
    let V := (b1 * d1) * (c2 * d2)
    let P1 := (a1 * d1) * (a2 * d2)
    let P2 := (b1 * c1) * (b2 * c2)
    let Q1 := (a1 * d1) * (b2 * c2)
    let Q2 := (b1 * c1) * (a2 * d2)
    have hL : (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) = (U + V) + (P1 + P2) := by
      calc (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2)
        _ = ((a1 * a2) * (c1 * b2) + (a1 * a2) * (d1 * d2)) +
              ((b1 * c2) * (c1 * b2) + (b1 * c2) * (d1 * d2)) := by
            rw [add_mul, mul_add (a1 * a2), mul_add (b1 * c2)]
        _ = (U + P1) + (P2 + V) := by
            rw [mul_mul_mul_comm a1 a2 c1 b2, mul_mul_mul_comm a1 a2 d1 d2,
                mul_mul_mul_comm b1 c2 c1 b2, mul_comm c2 b2,
                mul_mul_mul_comm b1 c2 d1 d2]
        _ = (U + V) + (P1 + P2) := by
            rw [add_comm P2 V, add_add_add_comm U P1 V P2]
    have hR : (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2) = (U + V) + (Q1 + Q2) := by
      calc (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2)
        _ = ((a1 * b2) * (c1 * a2) + (a1 * b2) * (d1 * c2)) +
              ((b1 * d2) * (c1 * a2) + (b1 * d2) * (d1 * c2)) := by
            rw [add_mul, mul_add (a1 * b2), mul_add (b1 * d2)]
        _ = (U + Q1) + (Q2 + V) := by
            rw [mul_mul_mul_comm a1 b2 c1 a2, mul_comm b2 a2,
                mul_mul_mul_comm a1 b2 d1 c2,
                mul_mul_mul_comm b1 d2 c1 a2, mul_comm d2 a2,
                mul_mul_mul_comm b1 d2 d1 c2, mul_comm d2 c2]
        _ = (U + V) + (Q1 + Q2) := by
            rw [add_comm Q2 V, add_add_add_comm U Q1 V Q2]
    show (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) -
           (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2) =
         (a1 * d1 - b1 * c1) * (a2 * d2 - b2 * c2)
    calc (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) -
           (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2)
      _ = ((U + V) + (P1 + P2)) - ((U + V) + (Q1 + Q2)) := by rw [hL, hR]
      _ = (P1 + P2) - (Q1 + Q2) := m156_add_sub_add_left (U + V) (P1 + P2) (Q1 + Q2)
      _ = (P1 - Q1) - (Q2 - P2) := m156_sub_pair_rearrange P1 P2 Q1 Q2
      _ = (a1 * d1) * (a2 * d2 - b2 * c2) - (b1 * c1) * (a2 * d2 - b2 * c2) := by
          rw [← mul_sub (a1 * d1) (a2 * d2) (b2 * c2),
              ← mul_sub (b1 * c1) (a2 * d2) (b2 * c2)]
      _ = (a1 * d1 - b1 * c1) * (a2 * d2 - b2 * c2) :=
          (sub_mul (a1 * d1) (b1 * c1) (a2 * d2 - b2 * c2)).symm
  exact ⟨h_comp, h_det⟩

/-- **Theorem 8 (`m156_k_stage_cascade_exponential_det_divergence`)**:
    **`K`-Stage Non-Reciprocal Cascade Exponential Determinant Divergence**:
    For a `K`-stage non-reciprocal 2-port cascade `T^K = m156_abcdPow T K` with
    per-stage determinant `m156_matDet T = lam`:
    (1) `∀ K : Nat, m156_matDet (m156_abcdPow T K) = m156_powF lam K`,
    (2) When `1 < lam`, `1 < det(T^(m+1))` and `det(T^m) < det(T^(m+1))` (strictly
        monotonic exponential phase-space volume expansion!),
    (3) When `0 < lam < 1`, `0 < det(T^(m+1)) < 1` and `det(T^(m+1)) < det(T^m)`
        (strictly monotonic exponential phase-space volume contraction!). -/
theorem m156_k_stage_cascade_exponential_det_divergence {F : Type u} [OrderedField F]
    (T : m156_ABCD2x2 F) (lam : F) (h_lam : m156_matDet T = lam) :
    (∀ K : Nat, m156_matDet (m156_abcdPow T K) = m156_powF lam K) ∧
    ((1 : F) < lam → ∀ m : Nat,
      (1 : F) < m156_matDet (m156_abcdPow T (Nat.succ m)) ∧
      m156_matDet (m156_abcdPow T m) < m156_matDet (m156_abcdPow T (Nat.succ m))) ∧
    ((0 : F) < lam → lam < 1 → ∀ m : Nat,
      (0 : F) < m156_matDet (m156_abcdPow T (Nat.succ m)) ∧
      m156_matDet (m156_abcdPow T (Nat.succ m)) < 1 ∧
      m156_matDet (m156_abcdPow T (Nat.succ m)) < m156_matDet (m156_abcdPow T m)) := by
  have h_pow : ∀ K : Nat, m156_matDet (m156_abcdPow T K) = m156_powF lam K := by
    intro K
    induction K with
    | zero =>
      show (1 : F) * 1 - (0 : F) * 0 = 1
      rw [mul_one, mul_zero, sub_zero]
    | succ k ih =>
      show m156_matDet (m156_abcdMul T (m156_abcdPow T k)) = lam * m156_powF lam k
      rw [(m156_abcd_cascade_composition_and_mul_det T (m156_abcdPow T k)).2, h_lam, ih]
  have h_exp : (1 : F) < lam → ∀ m : Nat,
      (1 : F) < m156_matDet (m156_abcdPow T (Nat.succ m)) ∧
      m156_matDet (m156_abcdPow T m) < m156_matDet (m156_abcdPow T (Nat.succ m)) := by
    intro h1 m
    rw [h_pow m, h_pow (Nat.succ m)]
    have h_pos : (0 : F) < m156_powF lam m :=
      m156_powF_pos (OrderedField.lt_trans m156_zero_lt_one h1) m
    have h_step : m156_powF lam m < lam * m156_powF lam m := by
      have hm := mul_lt_mul_of_pos_right h1 h_pos
      rw [one_mul] at hm
      exact hm
    exact ⟨m156_powF_gt_one_succ h1 m, h_step⟩
  have h_con : (0 : F) < lam → lam < 1 → ∀ m : Nat,
      (0 : F) < m156_matDet (m156_abcdPow T (Nat.succ m)) ∧
      m156_matDet (m156_abcdPow T (Nat.succ m)) < 1 ∧
      m156_matDet (m156_abcdPow T (Nat.succ m)) < m156_matDet (m156_abcdPow T m) := by
    intro h0 h1 m
    rw [h_pow m, h_pow (Nat.succ m)]
    have h_pos_m : (0 : F) < m156_powF lam m := m156_powF_pos h0 m
    have h_step : lam * m156_powF lam m < m156_powF lam m := by
      have hm := mul_lt_mul_of_pos_right h1 h_pos_m
      rw [one_mul] at hm
      exact hm
    exact ⟨m156_powF_pos h0 (Nat.succ m), m156_powF_lt_one_succ h0 h1 m, h_step⟩
  exact ⟨h_pow, h_exp, h_con⟩

/-- **Theorem 9 (`m156_gyrator_cascade_parity_restoration`)**:
    **Cascaded Anti-Symplectic Gyrator Parity Law (`(-1)^(2k) = +1`, `(-1)^(2k+1) = -1`)**:
    For any anti-symplectic 2-port stage `T` with `m156_matDet T = -1` (such as a lossless
    Tellegen gyrator):
    (1) Even-length cascades (`2 * k` gyrators, e.g. a gyrator-pair transformer!)
        restore exact symplectic Liouville determinant `+1`,
    (2) Odd-length cascades (`2 * k + 1` gyrators) remain strictly anti-symplectic (`-1`). -/
theorem m156_gyrator_cascade_parity_restoration {F : Type u} [OrderedField F]
    (T : m156_ABCD2x2 F) (h_anti : m156_matDet T = -(1 : F)) :
    (∀ k : Nat, m156_matDet (m156_abcdPow T (2 * k)) = 1) ∧
    (∀ k : Nat, m156_matDet (m156_abcdPow T (2 * k + 1)) = -(1 : F)) := by
  have h_pow := (m156_k_stage_cascade_exponential_det_divergence T (-(1 : F)) h_anti).1
  have h_even_pow : ∀ k : Nat, m156_powF (-(1 : F)) (2 * k) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h_idx : 2 * Nat.succ k = Nat.succ (Nat.succ (2 * k)) := rfl
      rw [h_idx]
      show (-(1 : F)) * ((-(1 : F)) * m156_powF (-(1 : F)) (2 * k)) = 1
      rw [ih, mul_one, neg_mul_neg, one_mul]
  have h_even : ∀ k : Nat, m156_matDet (m156_abcdPow T (2 * k)) = 1 := by
    intro k
    rw [h_pow (2 * k), h_even_pow k]
  have h_odd : ∀ k : Nat, m156_matDet (m156_abcdPow T (2 * k + 1)) = -(1 : F) := by
    intro k
    rw [h_pow (2 * k + 1)]
    show (-(1 : F)) * m156_powF (-(1 : F)) (2 * k) = -(1 : F)
    rw [h_even_pow k, mul_one]
  exact ⟨h_even, h_odd⟩

/-- **Theorem 10 (`m156_port_wave_power_and_passive_unitarity_law`)**:
    **Exact 2-Port Wave-Power Balance & Passive Unitarity vs Active Power-Gain Dichotomy**:
    For reference conductance `0 < G_0` and waves `a_p = m156_incWave G_0 V_p I_p`,
    `b_p = m156_refWave G_0 V_p I_p`:
    (1) Total instantaneous 2-port absorbed electrical power obeys the exact quadratic
        wave balance (zero square roots required!):
        `V_1 * I_1 + V_2 * I_2 = G_0 * ((sq a_1 + sq a_2) - (sq b_1 + sq b_2))`,
    (2) Under port-1 excitation with matched port-2 termination (`a_2 = 0`, `a_1 ≠ 0`,
        `b_1 = S_11 * a_1`, `b_2 = S_21 * a_1`):
        - `V_1 * I_1 + V_2 * I_2 = G_0 * sq a_1 * (1 - (sq S_11 + sq S_21))`,
        - Passive losslessness (`V_1 * I_1 + V_2 * I_2 = 0`) holds **iff** `sq S_11 + sq S_21 = 1`,
        - Active unitarity breaking (`1 < sq S_11 + sq S_21`) holds **iff** `V_1 * I_1 + V_2 * I_2 < 0`
          (strictly net RF/signal power delivered by the 2-port into external loads!). -/
theorem m156_port_wave_power_and_passive_unitarity_law {F : Type u} [OrderedField F]
    {G0 : F} (hG0 : (0 : F) < G0) :
    (∀ V1 I1 V2 I2 : F,
      V1 * I1 + V2 * I2 =
        G0 * ((sq (m156_incWave G0 V1 I1) + sq (m156_incWave G0 V2 I2)) -
              (sq (m156_refWave G0 V1 I1) + sq (m156_refWave G0 V2 I2)))) ∧
    (∀ V1 I1 V2 I2 S11 S21 : F,
      m156_incWave G0 V1 I1 ≠ 0 →
      m156_incWave G0 V2 I2 = 0 →
      m156_refWave G0 V1 I1 = S11 * m156_incWave G0 V1 I1 →
      m156_refWave G0 V2 I2 = S21 * m156_incWave G0 V1 I1 →
      V1 * I1 + V2 * I2 = G0 * sq (m156_incWave G0 V1 I1) * (1 - (sq S11 + sq S21)) ∧
      (V1 * I1 + V2 * I2 = 0 ↔ sq S11 + sq S21 = 1) ∧
      ((1 : F) < sq S11 + sq S21 ↔ V1 * I1 + V2 * I2 < 0)) := by
  have hG0_ne : G0 ≠ 0 := ne_of_gt hG0
  have h2G0_ne : 2 * G0 ≠ 0 := mul_ne_zero two_ne_zero hG0_ne
  have h_single : ∀ V I : F,
      V * I = G0 * (sq (m156_incWave G0 V I) - sq (m156_refWave G0 V I)) := by
    intro V I
    let a := m156_incWave G0 V I
    let b := m156_refWave G0 V I
    have ha : a * (2 * G0) = G0 * V + I := div_mul_cancel (G0 * V + I) h2G0_ne
    have hb : b * (2 * G0) = G0 * V - I := div_mul_cancel (G0 * V - I) h2G0_ne
    have h_sum : a + b = V := by
      apply eq_of_mul_right_cancel h2G0_ne
      calc (a + b) * (2 * G0)
        _ = (G0 * V + I) + (G0 * V - I) := by rw [add_mul, ha, hb]
        _ = (G0 * V + G0 * V) + (I - I) := by
            rw [sub_eq_add_neg (G0 * V) I, add_add_add_comm, ← sub_eq_add_neg]
        _ = V * (2 * G0) := by
            rw [sub_self, add_zero]
            show G0 * V + G0 * V = V * ((1 + 1) * G0)
            rw [add_mul (1 : F) 1 G0, one_mul, mul_add V G0 G0, mul_comm V G0]
    have h_diff : G0 * (a - b) = I := by
      apply eq_of_mul_right_cancel two_ne_zero
      calc (G0 * (a - b)) * 2
        _ = (a - b) * (2 * G0) := by
            rw [mul_comm G0 (a - b), mul_assoc (a - b) G0 2, mul_comm G0 2]
        _ = (G0 * V + I) - (G0 * V - I) := by rw [sub_mul, ha, hb]
        _ = I * 2 := by
            rw [sub_eq_add_neg (G0 * V) I, m156_add_sub_add_left (G0 * V) I (-I),
                sub_eq_add_neg I (-I), neg_neg]
            show I + I = I * (1 + 1)
            rw [mul_add, mul_one]
    have h_diff_sq : (a - b) * (a + b) = sq a - sq b := by
      unfold sq
      calc (a - b) * (a + b)
        _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
        _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
        _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
        _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)
    calc V * I
      _ = I * V := mul_comm V I
      _ = (G0 * (a - b)) * (a + b) := by rw [← h_diff, ← h_sum]
      _ = G0 * ((a - b) * (a + b)) := mul_assoc G0 (a - b) (a + b)
      _ = G0 * (sq a - sq b) := by rw [h_diff_sq]
  have h_two : ∀ V1 I1 V2 I2 : F,
      V1 * I1 + V2 * I2 =
        G0 * ((sq (m156_incWave G0 V1 I1) + sq (m156_incWave G0 V2 I2)) -
              (sq (m156_refWave G0 V1 I1) + sq (m156_refWave G0 V2 I2))) := by
    intro V1 I1 V2 I2
    rw [h_single V1 I1, h_single V2 I2, ← mul_add, sub_add_sub_comm]
  constructor
  · exact h_two
  · intro V1 I1 V2 I2 S11 S21 ha1_ne ha2_0 hb1 hb2
    let a1 := m156_incWave G0 V1 I1
    have hP_pos : (0 : F) < G0 * sq a1 :=
      OrderedField.mul_pos hG0 (sq_pos_of_ne_zero ha1_ne)
    have hP_ne : G0 * sq a1 ≠ 0 := ne_of_gt hP_pos
    have h_sq_prod : ∀ s : F, sq (s * a1) = sq s * sq a1 := by
      intro s
      unfold sq
      exact mul_mul_mul_comm s a1 s a1
    have h_pow_id : V1 * I1 + V2 * I2 = G0 * sq a1 * (1 - (sq S11 + sq S21)) := by
      rw [h_two V1 I1 V2 I2, ha2_0, hb1, hb2]
      have hsq0 : sq (0 : F) = 0 := mul_zero (0 : F)
      rw [hsq0, add_zero, h_sq_prod S11, h_sq_prod S21, ← add_mul (sq S11) (sq S21) (sq a1)]
      calc G0 * (sq a1 - (sq S11 + sq S21) * sq a1)
        _ = G0 * ((1 - (sq S11 + sq S21)) * sq a1) := by
            rw [sub_mul (1 : F) (sq S11 + sq S21) (sq a1), one_mul]
        _ = G0 * (sq a1 * (1 - (sq S11 + sq S21))) := by
            rw [mul_comm (1 - (sq S11 + sq S21)) (sq a1)]
        _ = G0 * sq a1 * (1 - (sq S11 + sq S21)) :=
            (mul_assoc G0 (sq a1) (1 - (sq S11 + sq S21))).symm
    have h_unit_iff : V1 * I1 + V2 * I2 = 0 ↔ sq S11 + sq S21 = 1 := by
      rw [h_pow_id]
      constructor
      · intro h0
        have h_diff0 : (1 : F) - (sq S11 + sq S21) = 0 := by
          apply eq_of_mul_right_cancel hP_ne
          rw [mul_comm (1 - (sq S11 + sq S21)) (G0 * sq a1), h0, zero_mul]
        exact (sub_eq_zero_iff.mp h_diff0).symm
      · intro h1
        rw [h1, sub_self, mul_zero]
    have h_gain_iff : (1 : F) < sq S11 + sq S21 ↔ V1 * I1 + V2 * I2 < 0 := by
      rw [h_pow_id]
      constructor
      · intro h_gt1
        have h_neg : (1 : F) - (sq S11 + sq S21) < 0 := by
          have hp : (0 : F) < (sq S11 + sq S21) - 1 := sub_pos_of_lt h_gt1
          have hm := OrderedField.add_lt_add_left hp (1 - (sq S11 + sq S21))
          rw [add_zero, ← neg_sub (1 : F) (sq S11 + sq S21), add_neg_cancel] at hm
          exact hm
        rw [mul_comm (G0 * sq a1)]
        exact m156_neg_of_neg_mul_pos h_neg hP_pos
      · intro h_pow_neg
        have h_pos_neg : (0 : F) < -((G0 * sq a1) * (1 - (sq S11 + sq S21))) :=
          neg_pos_of_neg h_pow_neg
        rw [← mul_neg (G0 * sq a1) (1 - (sq S11 + sq S21)),
            neg_sub (1 : F) (sq S11 + sq S21)] at h_pos_neg
        have h_inv_pos : (0 : F) < inv (G0 * sq a1) := inv_pos hP_pos
        have hm : (0 : F) < inv (G0 * sq a1) * ((G0 * sq a1) * ((sq S11 + sq S21) - 1)) :=
          OrderedField.mul_pos h_inv_pos h_pos_neg
        rw [← mul_assoc (inv (G0 * sq a1)) (G0 * sq a1) ((sq S11 + sq S21) - 1),
            inv_mul_cancel hP_ne, one_mul] at hm
        exact lt_of_sub_pos hm
    exact ⟨h_pow_id, h_unit_iff, h_gain_iff⟩

/-- **Theorem 11 (`m156_kcl_to_scattering_matrix_and_reciprocity_iff`)**:
    **Constructive KCL-to-Scattering Conversion & Scattering Reciprocity Dichotomy**:
    From raw 2-port nodal KCL (`I_1 = Y_11 V_1 + Y_12 V_2`, `I_2 = Y_21 V_1 + Y_22 V_2`)
    with reference conductance `G_0 ≠ 0` and non-singular conversion denominator
    `Delta = m156_yScatDenom G_0 Y_11 Y_12 Y_21 Y_22 ≠ 0`:
    (1) `b_1 = S_11 * a_1 + S_12 * a_2`,
    (2) `b_2 = S_21 * a_1 + S_22 * a_2`, and
    (3) Scattering reciprocity holds **if and only if** admittance reciprocity holds:
        `S_12 = S_21 ↔ Y_12 = Y_21`! -/
theorem m156_kcl_to_scattering_matrix_and_reciprocity_iff {F : Type u} [OrderedField F]
    {G0 Y11 Y12 Y21 Y22 : F}
    (hG0 : G0 ≠ 0)
    (hDelta : m156_yScatDenom G0 Y11 Y12 Y21 Y22 ≠ 0) :
    (∀ V1 V2 I1 I2 : F,
      I1 = Y11 * V1 + Y12 * V2 →
      I2 = Y21 * V1 + Y22 * V2 →
      m156_refWave G0 V1 I1 =
        m156_yToS11 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V1 I1 +
        m156_yToS12 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V2 I2 ∧
      m156_refWave G0 V2 I2 =
        m156_yToS21 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V1 I1 +
        m156_yToS22 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V2 I2) ∧
    (m156_yToS12 G0 Y11 Y12 Y21 Y22 = m156_yToS21 G0 Y11 Y12 Y21 Y22 ↔ Y12 = Y21) := by
  have h_waves : ∀ V1 V2 I1 I2 : F,
      I1 = Y11 * V1 + Y12 * V2 →
      I2 = Y21 * V1 + Y22 * V2 →
      m156_refWave G0 V1 I1 =
        m156_yToS11 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V1 I1 +
        m156_yToS12 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V2 I2 ∧
      m156_refWave G0 V2 I2 =
        m156_yToS21 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V1 I1 +
        m156_yToS22 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V2 I2 := by
    intro V1 V2 I1 I2 hI1 hI2
    have hb1 : m156_refWave G0 V1 I1 =
        m156_yToS11 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V1 I1 +
        m156_yToS12 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V2 I2 :=
      m156_port_reflected_from_kcl hG0 hDelta hI1 hI2
    have hDelta_swap_eq :
        m156_yScatDenom G0 Y22 Y21 Y12 Y11 = m156_yScatDenom G0 Y11 Y12 Y21 Y22 := by
      unfold m156_yScatDenom
      rw [mul_comm (G0 + Y22) (G0 + Y11), mul_comm Y21 Y12]
    have hDelta_swap : m156_yScatDenom G0 Y22 Y21 Y12 Y11 ≠ 0 := by
      rw [hDelta_swap_eq]
      exact hDelta
    have hI2_swap : I2 = Y22 * V2 + Y21 * V1 := by
      rw [hI2, add_comm]
    have hI1_swap : I1 = Y12 * V2 + Y11 * V1 := by
      rw [hI1, add_comm]
    have hb2_raw := m156_port_reflected_from_kcl hG0 hDelta_swap hI2_swap hI1_swap
    have hb2 : m156_refWave G0 V2 I2 =
        m156_yToS21 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V1 I1 +
        m156_yToS22 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V2 I2 := by
      rw [hb2_raw, hDelta_swap_eq, add_comm]
      have hS22_eq :
          ((G0 - Y22) * (G0 + Y11) + Y21 * Y12) / m156_yScatDenom G0 Y11 Y12 Y21 Y22 =
          m156_yToS22 G0 Y11 Y12 Y21 Y22 := by
        unfold m156_yToS22
        rw [mul_comm (G0 - Y22) (G0 + Y11), mul_comm Y21 Y12]
      rw [hS22_eq]
      rfl
    exact ⟨hb1, hb2⟩
  have h_rec_iff :
      m156_yToS12 G0 Y11 Y12 Y21 Y22 = m156_yToS21 G0 Y11 Y12 Y21 Y22 ↔ Y12 = Y21 := by
    unfold m156_yToS12 m156_yToS21
    constructor
    · intro hS
      have h_num : -(2 * G0 * Y12) = -(2 * G0 * Y21) := by
        calc -(2 * G0 * Y12)
          _ = ((-(2 * G0 * Y12)) / m156_yScatDenom G0 Y11 Y12 Y21 Y22) *
                m156_yScatDenom G0 Y11 Y12 Y21 Y22 :=
              (div_mul_cancel (-(2 * G0 * Y12)) hDelta).symm
          _ = ((-(2 * G0 * Y21)) / m156_yScatDenom G0 Y11 Y12 Y21 Y22) *
                m156_yScatDenom G0 Y11 Y12 Y21 Y22 := by rw [hS]
          _ = -(2 * G0 * Y21) := div_mul_cancel (-(2 * G0 * Y21)) hDelta
      have h_pos_num : 2 * G0 * Y12 = 2 * G0 * Y21 := by
        calc 2 * G0 * Y12
          _ = -(-(2 * G0 * Y12)) := (neg_neg (2 * G0 * Y12)).symm
          _ = -(-(2 * G0 * Y21)) := by rw [h_num]
          _ = 2 * G0 * Y21 := neg_neg (2 * G0 * Y21)
      have h2G0 : 2 * G0 ≠ 0 := mul_ne_zero two_ne_zero hG0
      apply eq_of_mul_right_cancel h2G0
      rw [mul_comm Y12 (2 * G0), h_pos_num, mul_comm (2 * G0) Y21]
    · intro hY
      rw [hY]
  exact ⟨h_waves, h_rec_iff⟩

/-- **Theorem 12 (`m156_unilateral_transconductance_unitarity_and_reciprocity_breaking`)**:
    **Simultaneous Breaking of Scattering Power Unitarity & Lorentz Reciprocity**:
    At the unilateral active transconductance match (`Y_11 = G_0, Y_22 = G_0, Y_12 = 0, Y_21 = -g_m`)
    with `0 < G_0`:
    (1) `Delta = sq (2 * G_0) > 0`, `S_11 = 0`, `S_12 = 0`, `S_21 = g_m / (2 * G_0)`, `S_22 = 0`,
    (2) Reverse port-2 scattering power sum strictly violates unitarity downward:
        `sq S_22 + sq S_12 = 0` and `0 < 1`,
    (3) For `2 * G_0 < g_m`, forward port-1 scattering power sum strictly exceeds passive
        unitarity (`sq S_11 + sq S_21 = sq (g_m / (2 * G_0)) > 1`), Lorentz reciprocity is
        broken (`S_21 ≠ S_12`), and net active power is injected (`V_1 * I_1 + V_2 * I_2 < 0`
        for every `a_1 ≠ 0` with matched load `a_2 = 0`)! -/
theorem m156_unilateral_transconductance_unitarity_and_reciprocity_breaking
    {F : Type u} [OrderedField F]
    {G0 : F} (hG0 : (0 : F) < G0) (gm : F) :
    let Y11 := G0
    let Y12 : F := 0
    let Y21 := -gm
    let Y22 := G0
    let S11 := m156_yToS11 G0 Y11 Y12 Y21 Y22
    let S12 := m156_yToS12 G0 Y11 Y12 Y21 Y22
    let S21 := m156_yToS21 G0 Y11 Y12 Y21 Y22
    let S22 := m156_yToS22 G0 Y11 Y12 Y21 Y22
    m156_yScatDenom G0 Y11 Y12 Y21 Y22 = sq (2 * G0) ∧
    (0 : F) < m156_yScatDenom G0 Y11 Y12 Y21 Y22 ∧
    S11 = 0 ∧ S12 = 0 ∧ S21 = gm / (2 * G0) ∧ S22 = 0 ∧
    sq S22 + sq S12 = 0 ∧
    (2 * G0 < gm →
      sq S11 + sq S21 = sq (gm / (2 * G0)) ∧
      (1 : F) < sq S11 + sq S21 ∧
      S21 ≠ S12 ∧
      (∀ V1 V2 I1 I2 : F,
        I1 = Y11 * V1 + Y12 * V2 →
        I2 = Y21 * V1 + Y22 * V2 →
        m156_incWave G0 V1 I1 ≠ 0 →
        m156_incWave G0 V2 I2 = 0 →
        V1 * I1 + V2 * I2 < 0)) := by
  let Y11 := G0
  let Y12 : F := 0
  let Y21 := -gm
  let Y22 := G0
  let S11 := m156_yToS11 G0 Y11 Y12 Y21 Y22
  let S12 := m156_yToS12 G0 Y11 Y12 Y21 Y22
  let S21 := m156_yToS21 G0 Y11 Y12 Y21 Y22
  let S22 := m156_yToS22 G0 Y11 Y12 Y21 Y22
  have hG0_ne : G0 ≠ 0 := ne_of_gt hG0
  have h2G0_pos : (0 : F) < 2 * G0 := OrderedField.mul_pos two_pos hG0
  have h2G0_ne : 2 * G0 ≠ 0 := ne_of_gt h2G0_pos
  have hGG : G0 + G0 = 2 * G0 := by
    show G0 + G0 = (1 + 1) * G0
    rw [add_mul, one_mul]
  have hDelta_eq : m156_yScatDenom G0 Y11 Y12 Y21 Y22 = sq (2 * G0) := by
    unfold m156_yScatDenom sq
    show (G0 + G0) * (G0 + G0) - (0 : F) * (-gm) = (2 * G0) * (2 * G0)
    rw [hGG, zero_mul, sub_zero]
  have hDelta_pos : (0 : F) < m156_yScatDenom G0 Y11 Y12 Y21 Y22 := by
    rw [hDelta_eq]
    exact sq_pos_of_ne_zero h2G0_ne
  have hDelta_ne : m156_yScatDenom G0 Y11 Y12 Y21 Y22 ≠ 0 := ne_of_gt hDelta_pos
  have hS11 : S11 = 0 := by
    unfold S11 m156_yToS11
    show ((G0 - G0) * (G0 + G0) + (0 : F) * (-gm)) / m156_yScatDenom G0 Y11 Y12 Y21 Y22 = 0
    rw [sub_self, zero_mul, zero_mul, add_zero, m156_zero_div]
  have hS12 : S12 = 0 := by
    unfold S12 m156_yToS12
    show (-(2 * G0 * (0 : F))) / m156_yScatDenom G0 Y11 Y12 Y21 Y22 = 0
    rw [mul_zero, neg_zero, m156_zero_div]
  have hS22 : S22 = 0 := by
    unfold S22 m156_yToS22
    show ((G0 + G0) * (G0 - G0) + (0 : F) * (-gm)) / m156_yScatDenom G0 Y11 Y12 Y21 Y22 = 0
    rw [sub_self, mul_zero, zero_mul, add_zero, m156_zero_div]
  have hS21 : S21 = gm / (2 * G0) := by
    unfold S21 m156_yToS21
    rw [hDelta_eq]
    unfold sq
    apply Eq.symm
    apply (eq_div_iff_mul_eq (mul_ne_zero h2G0_ne h2G0_ne)).mpr
    calc ((2 * G0) * (2 * G0)) * (gm / (2 * G0))
      _ = (2 * G0) * ((2 * G0) * (gm / (2 * G0))) := mul_assoc (2 * G0) (2 * G0) (gm / (2 * G0))
      _ = (2 * G0) * gm := by rw [mul_div_cancel_left gm h2G0_ne]
      _ = -(2 * G0 * (-gm)) := by rw [mul_neg (2 * G0) gm, neg_neg]
  have h_rev_zero : sq S22 + sq S12 = 0 := by
    rw [hS22, hS12]
    unfold sq
    rw [mul_zero, add_zero]
  have h_gain_block :
      2 * G0 < gm →
      sq S11 + sq S21 = sq (gm / (2 * G0)) ∧
      (1 : F) < sq S11 + sq S21 ∧
      S21 ≠ S12 ∧
      (∀ V1 V2 I1 I2 : F,
        I1 = Y11 * V1 + Y12 * V2 →
        I2 = Y21 * V1 + Y22 * V2 →
        m156_incWave G0 V1 I1 ≠ 0 →
        m156_incWave G0 V2 I2 = 0 →
        V1 * I1 + V2 * I2 < 0) := by
    intro h_gt
    have h_fwd_eq : sq S11 + sq S21 = sq (gm / (2 * G0)) := by
      rw [hS11, hS21]
      show (0 : F) * 0 + sq (gm / (2 * G0)) = sq (gm / (2 * G0))
      rw [mul_zero, zero_add]
    have h_s21_gt1 : (1 : F) < gm / (2 * G0) := m156_one_lt_div_of_lt h2G0_pos h_gt
    have h_fwd_gt1 : (1 : F) < sq S11 + sq S21 := by
      rw [h_fwd_eq]
      exact m156_one_lt_sq_of_one_lt h_s21_gt1
    have h_nonrec : S21 ≠ S12 := by
      rw [hS21, hS12]
      exact ne_of_gt (OrderedField.lt_trans m156_zero_lt_one h_s21_gt1)
    have h_active_pow : ∀ V1 V2 I1 I2 : F,
        I1 = Y11 * V1 + Y12 * V2 →
        I2 = Y21 * V1 + Y22 * V2 →
        m156_incWave G0 V1 I1 ≠ 0 →
        m156_incWave G0 V2 I2 = 0 →
        V1 * I1 + V2 * I2 < 0 := by
      intro V1 V2 I1 I2 hI1 hI2 ha1 ha2
      have h_scat := (m156_kcl_to_scattering_matrix_and_reciprocity_iff hG0_ne hDelta_ne).1
        V1 V2 I1 I2 hI1 hI2
      have hb1 : m156_refWave G0 V1 I1 = S11 * m156_incWave G0 V1 I1 := by
        rw [h_scat.1, ha2, mul_zero, add_zero]
      have hb2 : m156_refWave G0 V2 I2 = S21 * m156_incWave G0 V1 I1 := by
        rw [h_scat.2, ha2, mul_zero, add_zero]
      have h_law := (m156_port_wave_power_and_passive_unitarity_law hG0).2
        V1 I1 V2 I2 S11 S21 ha1 ha2 hb1 hb2
      exact h_law.2.2.mp h_fwd_gt1
    exact ⟨h_fwd_eq, h_fwd_gt1, h_nonrec, h_active_pow⟩
  exact ⟨hDelta_eq, hDelta_pos, hS11, hS12, hS21, hS22, h_rev_zero, h_gain_block⟩

/-- **Theorem 13 (`m156_dimer_momentum_step_anomaly_and_newton3_iff`)**:
    **Non-Reciprocal Coupled Circuit Dimer Canonical Momentum Anomaly & Newton's 3rd Law (`iff`)**:
    For a 2-node discrete dynamical dimer (`p_1' - p_1 = dt * k_12 * (x_2 - x_1)`,
    `p_2' - p_2 = dt * k_21 * (x_1 - x_2)`):
    (1) Total canonical momentum step change equals:
        `(p_1' + p_2') - (p_1 + p_2) = dt * (k_12 - k_21) * (x_2 - x_1)`,
    (2) For `dt ≠ 0` and non-zero relative displacement `x_2 ≠ x_1`, total canonical
        momentum is conserved (`(p_1' + p_2') - (p_1 + p_2) = 0`) **if and only if**
        pairwise coupling is reciprocal (`k_12 = k_21`, Newton's 3rd Law!). -/
theorem m156_dimer_momentum_step_anomaly_and_newton3_iff {F : Type u} [OrderedField F]
    {p1 p1_next p2 p2_next x1 x2 dt k12 k21 : F}
    (hp1 : p1_next - p1 = dt * k12 * (x2 - x1))
    (hp2 : p2_next - p2 = dt * k21 * (x1 - x2)) :
    (p1_next + p2_next) - (p1 + p2) = dt * (k12 - k21) * (x2 - x1) ∧
    (dt ≠ 0 → x2 ≠ x1 → ((p1_next + p2_next) - (p1 + p2) = 0 ↔ k12 = k21)) := by
  have h_anom : (p1_next + p2_next) - (p1 + p2) = dt * (k12 - k21) * (x2 - x1) := by
    calc (p1_next + p2_next) - (p1 + p2)
      _ = (p1_next - p1) + (p2_next - p2) :=
          (sub_add_sub_comm p1_next p1 p2_next p2).symm
      _ = dt * k12 * (x2 - x1) + dt * k21 * (x1 - x2) := by rw [hp1, hp2]
      _ = (dt * k12) * (x2 - x1) - (dt * k21) * (x2 - x1) := by
          rw [← neg_sub x2 x1, mul_neg (dt * k21) (x2 - x1), ← sub_eq_add_neg]
      _ = (dt * k12 - dt * k21) * (x2 - x1) := (sub_mul (dt * k12) (dt * k21) (x2 - x1)).symm
      _ = dt * (k12 - k21) * (x2 - x1) := by rw [← mul_sub dt k12 k21]
  have h_iff : dt ≠ 0 → x2 ≠ x1 → ((p1_next + p2_next) - (p1 + p2) = 0 ↔ k12 = k21) := by
    intro hdt hx
    rw [h_anom]
    have hdx : x2 - x1 ≠ 0 := by
      intro h0
      exact hx (sub_eq_zero_iff.mp h0)
    constructor
    · intro h0
      have h1 : dt * (k12 - k21) = 0 := by
        apply eq_of_mul_right_cancel hdx
        rw [h0, zero_mul]
      have h2 : k12 - k21 = 0 := by
        apply eq_of_mul_right_cancel hdt
        rw [mul_comm (k12 - k21) dt, h1, zero_mul]
      exact sub_eq_zero_iff.mp h2
    · intro hk
      rw [hk, sub_self, mul_zero, zero_mul]
  exact ⟨h_anom, h_iff⟩

/-- **Theorem 14 (`m156_dimer_multistep_momentum_generation`)**:
    **`K`-Step Non-Reciprocal Dimer Telescoping Momentum Accumulation from Zero Momentum**:
    For any `K`-step discrete dimer trajectory `p_1, p_2, x_1, x_2 : Nat → F` obeying
    `p_1 (n+1) - p_1 n = dt * k_12 * (x_2 n - x_1 n)` and
    `p_2 (n+1) - p_2 n = dt * k_21 * (x_1 n - x_2 n)`:
    (1) `(p_1 K + p_2 K) - (p_1 0 + p_2 0) = cumTrajectorySum (fun n => dt * (k_12 - k_21) * (x_2 n - x_1 n)) K`,
    (2) Starting from zero total momentum (`p_1 0 + p_2 0 = 0`), whenever `0 < dt`,
        `k_21 < k_12`, and `∀ n, 0 < x_2 n - x_1 n`, total canonical momentum is strictly
        positive and strictly increasing across every step `K = m + 1`! -/
theorem m156_dimer_multistep_momentum_generation {F : Type u} [OrderedField F]
    (p1 p2 x1 x2 : Nat → F) (dt k12 k21 : F)
    (h_step1 : ∀ n : Nat, p1 (n + 1) - p1 n = dt * k12 * (x2 n - x1 n))
    (h_step2 : ∀ n : Nat, p2 (n + 1) - p2 n = dt * k21 * (x1 n - x2 n)) :
    (∀ K : Nat,
      (p1 K + p2 K) - (p1 0 + p2 0) =
        cumTrajectorySum (fun n => dt * (k12 - k21) * (x2 n - x1 n)) K) ∧
    (p1 0 + p2 0 = 0 → (0 : F) < dt → k21 < k12 → (∀ n : Nat, (0 : F) < x2 n - x1 n) →
      ∀ m : Nat,
        (0 : F) < p1 (Nat.succ m) + p2 (Nat.succ m) ∧
        p1 m + p2 m < p1 (Nat.succ m) + p2 (Nat.succ m)) := by
  let P : Nat → F := fun n => p1 n + p2 n
  let dW : Nat → F := fun n => dt * (k12 - k21) * (x2 n - x1 n)
  have hP_step : ∀ n : Nat, (P (n + 1) - P n) + 0 = dW n := by
    intro n
    rw [add_zero]
    exact (m156_dimer_momentum_step_anomaly_and_newton3_iff (h_step1 n) (h_step2 n)).1
  have h_zero_sum : ∀ K : Nat, cumTrajectorySum (fun _ => (0 : F)) K = 0 := by
    intro K
    induction K with
    | zero => rfl
    | succ k ih =>
      show cumTrajectorySum (fun _ => (0 : F)) k + 0 = 0
      rw [ih, add_zero]
  have h_tele : ∀ K : Nat, (p1 K + p2 K) - (p1 0 + p2 0) = cumTrajectorySum dW K := by
    intro K
    have h_sim := simulator_trajectory_conservation K P (fun _ => (0 : F)) dW hP_step
    rw [h_zero_sum K, add_zero] at h_sim
    exact h_sim
  have h_mono :
      p1 0 + p2 0 = 0 → (0 : F) < dt → k21 < k12 → (∀ n : Nat, (0 : F) < x2 n - x1 n) →
      ∀ m : Nat,
        (0 : F) < p1 (Nat.succ m) + p2 (Nat.succ m) ∧
        p1 m + p2 m < p1 (Nat.succ m) + p2 (Nat.succ m) := by
    intro hP0 hdt hk hdx m
    have hdW_pos : ∀ n : Nat, (0 : F) < dW n := by
      intro n
      exact OrderedField.mul_pos (OrderedField.mul_pos hdt (sub_pos_of_lt hk)) (hdx n)
    have h_cum_pos : ∀ j : Nat, (0 : F) < cumTrajectorySum dW (Nat.succ j) := by
      intro j
      induction j with
      | zero =>
        show (0 : F) < 0 + dW 0
        rw [zero_add]
        exact hdW_pos 0
      | succ j ih =>
        show (0 : F) < cumTrajectorySum dW (Nat.succ j) + dW (Nat.succ j)
        exact add_pos ih (hdW_pos (Nat.succ j))
    have hP_eq : ∀ K : Nat, p1 K + p2 K = cumTrajectorySum dW K := by
      intro K
      have ht := h_tele K
      rw [hP0, sub_zero] at ht
      exact ht
    have h_pos_succ : (0 : F) < p1 (Nat.succ m) + p2 (Nat.succ m) := by
      rw [hP_eq (Nat.succ m)]
      exact h_cum_pos m
    have h_lt_step : p1 m + p2 m < p1 (Nat.succ m) + p2 (Nat.succ m) := by
      rw [hP_eq m, hP_eq (Nat.succ m)]
      show cumTrajectorySum dW m < cumTrajectorySum dW m + dW m
      have hm := OrderedField.add_lt_add_left (hdW_pos m) (cumTrajectorySum dW m)
      rw [add_zero] at hm
      exact hm
    exact ⟨h_pos_succ, h_lt_step⟩
  exact ⟨h_tele, h_mono⟩

/-- **Theorem 15 (`m156_antireciprocal_dimer_exact_self_propelling_soliton`)**:
    **Exact Coupled `(x, p)` Self-Propelling Soliton Solution for Anti-Reciprocal Dimers**:
    For the full coupled semi-implicit Euler dynamics `m156_dimerTraj dt M k (-k) s0`
    of an anti-reciprocal active op-amp follower dimer (`k_12 = k`, `k_21 = -k`, equal
    nodal inertia `0 < M`) starting from COMPLETE REST (`s0.p1 = 0`, `s0.p2 = 0`) with
    initial separation `dx0 = s0.x2 - s0.x1`:
    (1) Internal separation self-locks dynamically (`x_2 K - x_1 K = dx0` for all `K`
        — proved directly from the coupled position-momentum updates!),
    (2) Individual and total canonical momenta grow linearly from `0`:
        `p_1 K + p_2 K = m156_natF K * (2 * (dt * k * dx0))`,
    (3) Center-of-mass velocity `v_cm K = (p_1 K + p_2 K) / (2 * M)` equals
        `m156_natF K * ((dt * k * dx0) / M)`, producing constant positive center-of-mass
        acceleration `v_cm (K + 1) - v_cm K = (dt * k * dx0) / M > 0` whenever
        `0 < dt`, `0 < k`, and `0 < dx0`! -/
theorem m156_antireciprocal_dimer_exact_self_propelling_soliton
    {F : Type u} [OrderedField F]
    {dt M k : F} (s0 : m156_DimerState F)
    (hM : (0 : F) < M) (hp1_0 : s0.p1 = 0) (hp2_0 : s0.p2 = 0) :
    let dx0 := s0.x2 - s0.x1
    let traj := m156_dimerTraj dt M k (-k) s0
    let v_cm : Nat → F := fun K => ((traj K).p1 + (traj K).p2) / (2 * M)
    (∀ K : Nat,
      (traj K).x2 - (traj K).x1 = dx0 ∧
      (traj K).p1 = m156_natF K * (dt * k * dx0) ∧
      (traj K).p2 = m156_natF K * (dt * k * dx0) ∧
      (traj K).p1 + (traj K).p2 = m156_natF K * (2 * (dt * k * dx0)) ∧
      v_cm K = m156_natF K * ((dt * k * dx0) / M)) ∧
    ((0 : F) < dt → (0 : F) < k → (0 : F) < dx0 → ∀ K : Nat,
      v_cm (K + 1) - v_cm K = (dt * k * dx0) / M ∧
      (0 : F) < v_cm (K + 1) - v_cm K) := by
  let dx0 := s0.x2 - s0.x1
  let traj := m156_dimerTraj dt M k (-k) s0
  let v_cm : Nat → F := fun K => ((traj K).p1 + (traj K).p2) / (2 * M)
  let dp := dt * k * dx0
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have h2M_ne : 2 * M ≠ 0 := mul_ne_zero two_ne_zero hM_ne
  have h_core : ∀ K : Nat,
      (traj K).x2 - (traj K).x1 = dx0 ∧
      (traj K).p1 = m156_natF K * dp ∧
      (traj K).p2 = m156_natF K * dp := by
    intro K
    induction K with
    | zero =>
      have h0p1 : (traj 0).p1 = (0 : F) * dp := by
        show s0.p1 = (0 : F) * dp
        rw [hp1_0, zero_mul]
      have h0p2 : (traj 0).p2 = (0 : F) * dp := by
        show s0.p2 = (0 : F) * dp
        rw [hp2_0, zero_mul]
      exact ⟨rfl, h0p1, h0p2⟩
    | succ n ih =>
      have h_p1_next : (traj (Nat.succ n)).p1 = m156_natF (Nat.succ n) * dp := by
        show (traj n).p1 + dt * k * ((traj n).x2 - (traj n).x1) =
             (m156_natF n + 1) * dp
        rw [ih.2.1, ih.1, add_mul (m156_natF n) (1 : F) dp, one_mul]
      have h_p2_next : (traj (Nat.succ n)).p2 = m156_natF (Nat.succ n) * dp := by
        show (traj n).p2 + dt * (-k) * ((traj n).x1 - (traj n).x2) =
             (m156_natF n + 1) * dp
        have h_flip : dt * (-k) * ((traj n).x1 - (traj n).x2) =
            dt * k * ((traj n).x2 - (traj n).x1) := by
          rw [mul_neg dt k, ← neg_sub (traj n).x2 (traj n).x1, neg_mul_neg]
        rw [h_flip, ih.2.2, ih.1, add_mul (m156_natF n) (1 : F) dp, one_mul]
      have h_p_eq : (traj (Nat.succ n)).p2 = (traj (Nat.succ n)).p1 :=
        h_p2_next.trans h_p1_next.symm
      have h_dx_next : (traj (Nat.succ n)).x2 - (traj (Nat.succ n)).x1 = dx0 := by
        show ((traj n).x2 + (dt / M) * (traj (Nat.succ n)).p2) -
             ((traj n).x1 + (dt / M) * (traj (Nat.succ n)).p1) = dx0
        rw [h_p_eq, m156_add_sub_add_right (traj n).x2 (traj n).x1
              ((dt / M) * (traj (Nat.succ n)).p1), ih.1]
      exact ⟨h_dx_next, h_p1_next, h_p2_next⟩
  have h_all : ∀ K : Nat,
      (traj K).x2 - (traj K).x1 = dx0 ∧
      (traj K).p1 = m156_natF K * dp ∧
      (traj K).p2 = m156_natF K * dp ∧
      (traj K).p1 + (traj K).p2 = m156_natF K * (2 * dp) ∧
      v_cm K = m156_natF K * (dp / M) := by
    intro K
    have hc := h_core K
    have h_ptot : (traj K).p1 + (traj K).p2 = m156_natF K * (2 * dp) := by
      rw [hc.2.1, hc.2.2]
      calc m156_natF K * dp + m156_natF K * dp
        _ = m156_natF K * (dp + dp) := (mul_add (m156_natF K) dp dp).symm
        _ = m156_natF K * (2 * dp) := by
            have h2dp : dp + dp = 2 * dp := by
              show dp + dp = (1 + 1) * dp
              rw [add_mul, one_mul]
            rw [h2dp]
    have h_vcm : v_cm K = m156_natF K * (dp / M) := by
      unfold v_cm
      rw [h_ptot]
      apply Eq.symm
      apply (eq_div_iff_mul_eq h2M_ne).mpr
      calc (2 * M) * (m156_natF K * (dp / M))
        _ = m156_natF K * (2 * (M * (dp / M))) := by
            rw [mul_comm (2 * M) (m156_natF K * (dp / M)),
                mul_assoc (m156_natF K) (dp / M) (2 * M),
                mul_comm (dp / M) (2 * M),
                mul_assoc (2 : F) M (dp / M)]
        _ = m156_natF K * (2 * dp) := by rw [mul_div_cancel_left dp hM_ne]
    exact ⟨hc.1, hc.2.1, hc.2.2, h_ptot, h_vcm⟩
  have h_accel :
      (0 : F) < dt → (0 : F) < k → (0 : F) < dx0 → ∀ K : Nat,
      v_cm (K + 1) - v_cm K = dp / M ∧
      (0 : F) < v_cm (K + 1) - v_cm K := by
    intro hdt hk hdx0 K
    have hv_next := (h_all (K + 1)).2.2.2.2
    have hv_curr := (h_all K).2.2.2.2
    have h_diff : v_cm (K + 1) - v_cm K = dp / M := by
      rw [hv_next, hv_curr]
      show (m156_natF K + 1) * (dp / M) - m156_natF K * (dp / M) = dp / M
      rw [add_mul (m156_natF K) (1 : F) (dp / M), one_mul,
          add_comm (m156_natF K * (dp / M)) (dp / M), add_sub_cancel]
    have h_acc_pos : (0 : F) < v_cm (K + 1) - v_cm K := by
      rw [h_diff]
      exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hdt hk) hdx0) hM
    exact ⟨h_diff, h_acc_pos⟩
  exact ⟨h_all, h_accel⟩

/-- **Theorem 16 (`m156_nonreciprocal_symplectic_momentum_breaking_master_witness`)**:
    **Comprehensive Rational Benchtop Master Witness over Arbitrary `OrderedField F`**:
    Simultaneously certifies with concrete rational parameters:
    (1) **Lossless Anti-Symplectic Tellegen Gyrator (`g = 2`)**:
        `det(ABCD) = -1 ≠ 1` while `∀ V_1 V_2, V_1 * I_1 + V_2 * I_2 = 0` (100% lossless!),
    (2) **Singular Unilateral Phase-Space Isolator (`G = 1, g_m = 1`)**:
        `det(ABCD) = 0`,
    (3) **Active Unilateral Matched Transconductance Amplifier (`G_0 = 1, g_m = 4`)**:
        `S_11 = 0`, `S_12 = 0`, `S_21 = 2`, `S_22 = 0`, forward power sum
        `sq S_11 + sq S_21 = 4 > 1`, reverse power sum `sq S_22 + sq S_12 = 0 < 1`,
    (4) **`3`-Stage Non-Reciprocal Cascade (`G = 2, g_m = -1`, per-stage `det = 3`)**:
        `det(T^3) = m156_natF 27` and `1 < m156_natF 27`,
    (5) **Self-Propelling Anti-Reciprocal Dimer (`dt = 1, M = 1, k = 2, dx0 = 1`)**:
        Starting from zero initial momentum (`p_1(0) = p_2(0) = 0`), after `3` steps
        total momentum reaches `p_1(3) + p_2(3) = m156_natF 12 > 0` and center-of-mass
        velocity reaches `v_cm(3) = m156_natF 6 > 0`! -/
theorem m156_nonreciprocal_symplectic_momentum_breaking_master_witness
    {F : Type u} [OrderedField F] :
    let T_gyr := m156_yToABCD (0 : F) (2 : F) (-(2 : F)) (0 : F)
    let T_iso := m156_yToABCD (1 : F) (-(1 : F) + 1) (-(1 : F) - 1) (1 : F)
    let T_exp := m156_yToABCD (2 : F) (-(2 : F) + (-(1 : F))) (-(2 : F) - (-(1 : F))) (2 : F)
    let S11_amp := m156_yToS11 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
    let S12_amp := m156_yToS12 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
    let S21_amp := m156_yToS21 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
    let S22_amp := m156_yToS22 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
    let s0_dimer : m156_DimerState F := { x1 := 0, x2 := 1, p1 := 0, p2 := 0 }
    let s3_dimer := m156_dimerTraj (1 : F) (1 : F) (2 : F) (-(2 : F)) s0_dimer 3
    -- (1) Lossless Tellegen gyrator: det = -1 ≠ 1 & V1*I1 + V2*I2 = 0
    m156_matDet T_gyr = -(1 : F) ∧
    m156_matDet T_gyr ≠ 1 ∧
    (∀ V1 V2 : F, V1 * ((0 : F) * V1 + (2 : F) * V2) + V2 * ((-(2 : F)) * V1 + (0 : F) * V2) = 0) ∧
    -- (2) Unilateral isolator: det = 0
    m156_matDet T_iso = 0 ∧
    -- (3) Active unilateral amplifier: S21 = 2, S12 = 0, |S11|^2 + |S21|^2 = 4 > 1, |S22|^2 + |S12|^2 = 0 < 1
    S11_amp = 0 ∧ S12_amp = 0 ∧ S21_amp = 2 ∧ S22_amp = 0 ∧
    sq S11_amp + sq S21_amp = 4 ∧ (1 : F) < 4 ∧
    sq S22_amp + sq S12_amp = 0 ∧ (0 : F) < 1 ∧
    -- (4) 3-stage non-reciprocal cascade: det(T^3) = 27 > 1
    m156_matDet (m156_abcdPow T_exp 3) = m156_natF 27 ∧
    (1 : F) < m156_natF 27 ∧
    -- (5) Self-propelling dimer from rest: p1(0)+p2(0) = 0, p1(3)+p2(3) = 12 > 0, v_cm(3) = 6 > 0
    s0_dimer.p1 + s0_dimer.p2 = 0 ∧
    s3_dimer.p1 + s3_dimer.p2 = m156_natF 12 ∧
    (0 : F) < m156_natF 12 ∧
    (s3_dimer.p1 + s3_dimer.p2) / (2 * (1 : F)) = m156_natF 6 ∧
    (0 : F) < m156_natF 6 := by
  let T_gyr := m156_yToABCD (0 : F) (2 : F) (-(2 : F)) (0 : F)
  let T_iso := m156_yToABCD (1 : F) (-(1 : F) + 1) (-(1 : F) - 1) (1 : F)
  let T_exp := m156_yToABCD (2 : F) (-(2 : F) + (-(1 : F))) (-(2 : F) - (-(1 : F))) (2 : F)
  let S11_amp := m156_yToS11 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
  let S12_amp := m156_yToS12 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
  let S21_amp := m156_yToS21 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
  let S22_amp := m156_yToS22 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
  let s0_dimer : m156_DimerState F := { x1 := 0, x2 := 1, p1 := 0, p2 := 0 }
  let s3_dimer := m156_dimerTraj (1 : F) (1 : F) (2 : F) (-(2 : F)) s0_dimer 3
  -- (1) Lossless Tellegen gyrator
  have h_gyr := m156_tellegen_gyrator_antisymplectic_lossless (g := (2 : F)) two_ne_zero
  have h_gyr_det : m156_matDet T_gyr = -(1 : F) := h_gyr.2.2.2.2.2.1
  have h_gyr_ne1 : m156_matDet T_gyr ≠ 1 := h_gyr.2.2.2.2.2.2.1
  have h_gyr_loss : ∀ V1 V2 : F,
      V1 * ((0 : F) * V1 + (2 : F) * V2) + V2 * ((-(2 : F)) * V1 + (0 : F) * V2) = 0 := by
    intro V1 V2
    exact h_gyr.2.2.2.2.2.2.2 V1 V2
      ((0 : F) * V1 + (2 : F) * V2) ((-(2 : F)) * V1 + (0 : F) * V2) rfl rfl
  -- (2) Unilateral isolator
  have h_iso_det : m156_matDet T_iso = 0 :=
    (m156_hybrid_bridge_four_phase_space_regimes (1 : F) (1 : F) (1 : F) m156_zero_lt_one).2.1
  -- (3) Active unilateral amplifier (G0 = 1, gm = 4)
  have h_amp := m156_unilateral_transconductance_unitarity_and_reciprocity_breaking
    (G0 := (1 : F)) m156_zero_lt_one (4 : F)
  have hS11_0 : S11_amp = 0 := h_amp.2.2.1
  have hS12_0 : S12_amp = 0 := h_amp.2.2.2.1
  have hS21_raw : S21_amp = (4 : F) / (2 * (1 : F)) := h_amp.2.2.2.2.1
  have hS22_0 : S22_amp = 0 := h_amp.2.2.2.2.2.1
  have h22_eq_4 : (2 : F) * 2 = 4 := by
    rw [← m156_natF_two, ← m156_natF_mul 2 2]
    exact m156_natF_four
  have hS21_2 : S21_amp = 2 := by
    rw [hS21_raw, mul_one]
    apply Eq.symm
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    exact h22_eq_4
  have h_fwd_4 : sq S11_amp + sq S21_amp = 4 := by
    rw [hS11_0, hS21_2]
    unfold sq
    rw [mul_zero, zero_add]
    exact h22_eq_4
  have h_1_lt_4 : (1 : F) < 4 := by
    rw [← m156_natF_one, ← m156_natF_four]
    exact m156_natF_lt_of_add 1 2 4 rfl
  -- (4) 3-stage non-reciprocal cascade (G = 2, gm = -1 => det = 3, det(T^3) = 27)
  have h_2_sub_1 : (2 : F) + (-(1 : F)) = 1 := by
    show ((1 : F) + 1) + (-(1 : F)) = 1
    rw [add_assoc, add_neg_cancel, add_zero]
  have h_2_sub_1_ne : (2 : F) + (-(1 : F)) ≠ 0 := by
    rw [h_2_sub_1]
    exact ne_of_gt m156_zero_lt_one
  have h_exp_stage : m156_matDet T_exp = 3 := by
    have hf := (m156_hybrid_bridge_abcd_det_formula (2 : F) (2 : F) (2 : F) (-(1 : F)) h_2_sub_1_ne).2
    unfold T_exp m156_matDet m156_yToABCD
    rw [hf, h_2_sub_1, sub_eq_add_neg (2 : F) (-(1 : F)), neg_neg, m156_div_one]
    rfl
  have h_exp_3 : m156_matDet (m156_abcdPow T_exp 3) = m156_natF 27 := by
    rw [(m156_k_stage_cascade_exponential_det_divergence T_exp (3 : F) h_exp_stage).1 3]
    show (3 : F) * ((3 : F) * ((3 : F) * 1)) = m156_natF 27
    rw [mul_one, ← m156_natF_three, ← m156_natF_mul 3 3, ← m156_natF_mul 3 9]
  have h_1_lt_27 : (1 : F) < m156_natF 27 := by
    rw [← m156_natF_one]
    exact m156_natF_lt_of_add 1 25 27 rfl
  -- (5) Self-propelling anti-reciprocal dimer (dt = 1, M = 1, k = 2, dx0 = 1, K = 3)
  have h_p0 : s0_dimer.p1 + s0_dimer.p2 = 0 := add_zero (0 : F)
  have h_sol := (m156_antireciprocal_dimer_exact_self_propelling_soliton
    (dt := (1 : F)) (M := (1 : F)) (k := (2 : F)) s0_dimer
    m156_zero_lt_one rfl rfl).1 3
  have h_dp_eq_2 : (1 : F) * (2 : F) * ((1 : F) - 0) = 2 := by
    rw [sub_zero, one_mul, mul_one]
  have h_p3_12 : s3_dimer.p1 + s3_dimer.p2 = m156_natF 12 := by
    have hp3_raw : s3_dimer.p1 + s3_dimer.p2 =
        m156_natF 3 * (2 * ((1 : F) * 2 * ((1 : F) - 0))) := h_sol.2.2.2.1
    rw [hp3_raw, h_dp_eq_2, h22_eq_4, ← m156_natF_four, ← m156_natF_mul 3 4]
  have h_12_pos : (0 : F) < m156_natF 12 := m156_natF_succ_pos 11
  have h_v3_6 : (s3_dimer.p1 + s3_dimer.p2) / (2 * (1 : F)) = m156_natF 6 := by
    have hv3_raw : (s3_dimer.p1 + s3_dimer.p2) / (2 * (1 : F)) =
        m156_natF 3 * (((1 : F) * 2 * ((1 : F) - 0)) / 1) := h_sol.2.2.2.2
    rw [hv3_raw, h_dp_eq_2, m156_div_one, ← m156_natF_two, ← m156_natF_mul 3 2]
  have h_6_pos : (0 : F) < m156_natF 6 := m156_natF_succ_pos 5
  exact ⟨h_gyr_det, h_gyr_ne1, h_gyr_loss, h_iso_det,
         hS11_0, hS12_0, hS21_2, hS22_0,
         h_fwd_4, h_1_lt_4, h_amp.2.2.2.2.2.2.1, m156_zero_lt_one,
         h_exp_3, h_1_lt_27,
         h_p0, h_p3_12, h_12_pos, h_v3_6, h_6_pos⟩

end M156SymplecticDetUnitarityAndMomentumBreakingModule
