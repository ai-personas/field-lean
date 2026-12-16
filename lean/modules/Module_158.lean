/-!
================================================================================
MODULE M158: BREAKING ONSAGER DETAILED-BALANCE CONSERVATION, ZERO-VORTEX
EQUILIBRIUM CONSERVATION, & GROUNDED-RC OVERDAMPED MONOTONICITY VIA
SKEW-SYMMETRIC HALL / RIGHI-LEDUC GYRATOR COUPLING
================================================================================
Constructed strictly bottom-up from elementary `OrderedField F` building blocks
in Stock Lean 4.15.0 (`Init`-only, zero external imports, zero `simp`, zero
`funext`, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero
`sorryAx`, zero custom `axiom`, zero new `OfNat` instances, and zero postulated
thermodynamic or No-Go decrees).

Physical & Mathematical Discoveries Formalized:
1. Zero-Dissipation 3-Node Skew-Symmetric Hall / Righi-Leduc Ring Orthogonality:
   exact charge/heat sum conservation (`I_1 + I_2 + I_3 = 0`), identically zero
   skew Joule/Fourier power (`x^T Ω x = 0`), and `ω`-invariant passive ring
   dissipation `g * ((v_1 - v_2)^2 + (v_2 - v_3)^2 + (v_3 - v_1)^2) ≥ 0`.
2. Landauer-Buttiker Chiral Edge Decomposition & Zero-Vortex Equilibrium Breaking:
   at uniform isothermal/equipotential equilibrium `v_1 = v_2 = v_3 = V_0 ≠ 0`,
   all nodal divergences and total dissipation vanish, yet persistent loop
   magnetization vortex circulation equals `6 * ω * V_0 ≠ 0` iff `ω ≠ 0`.
3. Exact 3-Node Righi-Leduc Thermal-Hall Steady State & Onsager Breaking:
   unique closed-form solution under hot/cold bath coupling `(V_H > V_C, g_b > 0)`,
   proving `v_2 - v_3 = (2 * g_b * ω * (V_H - V_C)) / ((g_b + 3 g)^2 + 3 ω^2)`
   (`v_2 = v_3 ↔ ω = 0`), Onsager-Casimir magnetic-reversal symmetry (`ω ↦ -ω`
   swaps `v_2 ↔ v_3`), and ideal matched 3-port chiral circulator routing
   (`g = 0, ω = g_b → T_21 = 1/2, T_12 = 0`, 100% available power routed to Port 2).
4. Breaking Grounded-Capacitor Overdamped Monotonicity & Positivity Conservation:
   for two grounded unit capacitors (`C_1 = C_2 = 1` referenced to `0 V` ground,
   zero inductors, zero floating series capacitors!) coupled by passive shunt `g ≥ 0`
   and lossless Hall gyrator `ω` under Crank-Nicolson midpoint stepping:
   - Exact passive energy decay `ΔE = -(4 α) * (m_1^2 + m_2^2) ≤ 0` (`= 0` at `α = 0`),
   - Instantaneous Step-1 below-ground negativity `v_2' < 0 ↔ 0 < β` from `(V_0, 0)`,
   - Driven-node Step-1 sign flip `v_1' < 0 ↔ 1 < α^2 + β^2`,
   - Strictly dissipative (`α = 1, β = 2`) non-monotonic underdamped rebound
     `(V_0, 0) → (-V_0/2, -V_0/2) → (0, +V_0/2)` with decaying energy `E → E/2 → E/4`,
   - Lossless (`α = 0, β = 1`) exact 4-step harmonic oscillator periodicity.
5. Spectral Characteristic Discriminant Breakdown (`Δ = (g_1 - g_2)^2 + 4 g_12^2 - 4 ω^2`,
   collapsing to `-4 ω^2 < 0` in the isotropic ring with zero real eigenvalues over `F`)
   and Rational Benchtop Master Witness (`m158_hall_righi_leduc_onsager_monotonicity_breaking_master_witness`).
================================================================================
-/

section M158OddThermalHallOnsagerAndMonotonicityBreakingModule

-- ============================================================================
-- SECTION 1: CONSTRUCTIVE DEFINITIONS & BUILDING BLOCKS (`m158_`)
-- ============================================================================

def m158_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m158_natF k + 1

/-- Skew-symmetric Hall / Righi-Leduc current leaving Node 1: `ω * (v_2 - v_3)`. -/
def m158_skewCurrent1 {F : Type u} [OrderedField F] (omega v2 v3 : F) : F :=
  omega * (v2 - v3)

/-- Skew-symmetric Hall / Righi-Leduc current leaving Node 2: `ω * (v_3 - v_1)`. -/
def m158_skewCurrent2 {F : Type u} [OrderedField F] (omega v3 v1 : F) : F :=
  omega * (v3 - v1)

/-- Skew-symmetric Hall / Righi-Leduc current leaving Node 3: `ω * (v_1 - v_2)`. -/
def m158_skewCurrent3 {F : Type u} [OrderedField F] (omega v1 v2 : F) : F :=
  omega * (v1 - v2)

/-- Total cyclic Hall-RC / Righi-Leduc ring current leaving Node 1:
    `g * (2 * v_1 - v_2 - v_3) + ω * (v_2 - v_3)`. -/
def m158_ringCurrent1 {F : Type u} [OrderedField F] (g omega v1 v2 v3 : F) : F :=
  g * ((2 * v1 - v2) - v3) + omega * (v2 - v3)

/-- Total cyclic Hall-RC / Righi-Leduc ring current leaving Node 2:
    `g * (2 * v_2 - v_3 - v_1) + ω * (v_3 - v_1)`. -/
def m158_ringCurrent2 {F : Type u} [OrderedField F] (g omega v1 v2 v3 : F) : F :=
  g * ((2 * v2 - v3) - v1) + omega * (v3 - v1)

/-- Total cyclic Hall-RC / Righi-Leduc ring current leaving Node 3:
    `g * (2 * v_3 - v_1 - v_2) + ω * (v_1 - v_2)`. -/
def m158_ringCurrent3 {F : Type u} [OrderedField F] (g omega v1 v2 v3 : F) : F :=
  g * ((2 * v3 - v1) - v2) + omega * (v1 - v2)

/-- Directed Landauer-Buttiker chiral edge current from node `i` to `j` (`i → j`):
    clockwise conductance `g + ω` minus counter-clockwise conductance `g - ω`. -/
def m158_chiralEdgeCurrent {F : Type u} [OrderedField F] (g omega vi vj : F) : F :=
  (g + omega) * vi - (g - omega) * vj

/-- Determinant denominator of the bath-coupled 3-node Righi-Leduc Hall network:
    `D = (g_b + 3 g)^2 + 3 ω^2`. -/
def m158_righiLeducDenom {F : Type u} [OrderedField F] (g_b g omega : F) : F :=
  sq (g_b + m158_natF 3 * g) + m158_natF 3 * sq omega

/-- Closed-form steady-state potential/temperature at hot-coupled Node 1. -/
def m158_steadyV1 {F : Type u} [OrderedField F] (g_b g omega V_H V_C : F) : F :=
  V_C + (((g_b + m158_natF 3 * g) * (g_b + g) + sq omega) * (V_H - V_C)) /
          m158_righiLeducDenom g_b g omega

/-- Closed-form steady-state potential/temperature at cold-coupled transverse Node 2. -/
def m158_steadyV2 {F : Type u} [OrderedField F] (g_b g omega V_H V_C : F) : F :=
  V_C + (((g * (g_b + m158_natF 3 * g) + sq omega) + g_b * omega) * (V_H - V_C)) /
          m158_righiLeducDenom g_b g omega

/-- Closed-form steady-state potential/temperature at cold-coupled transverse Node 3. -/
def m158_steadyV3 {F : Type u} [OrderedField F] (g_b g omega V_H V_C : F) : F :=
  V_C + (((g * (g_b + m158_natF 3 * g) + sq omega) - g_b * omega) * (V_H - V_C)) /
          m158_righiLeducDenom g_b g omega

/-- 3-port matched forward voltage/temperature transfer gain `T_21` (`Port 1 → Port 2`). -/
def m158_portTransfer21 {F : Type u} [OrderedField F] (g_b g omega : F) : F :=
  ((g * (g_b + m158_natF 3 * g) + sq omega) + g_b * omega) /
    m158_righiLeducDenom g_b g omega

/-- 3-port matched reverse voltage/temperature transfer gain `T_12` (`Port 2 → Port 1`,
    equal by cyclic symmetry to counter-clockwise transfer `T_31`). -/
def m158_portTransfer12 {F : Type u} [OrderedField F] (g_b g omega : F) : F :=
  ((g * (g_b + m158_natF 3 * g) + sq omega) - g_b * omega) /
    m158_righiLeducDenom g_b g omega

/-- 2-node grounded Hall-RC capacitor voltage state `(v_1, v_2)` referenced to `0 V` ground. -/
structure m158_HallRC2State (F : Type u) where
  v1 : F
  v2 : F

/-- Crank-Nicolson midpoint denominator `sq (1 + α) + sq β` for grounded 2-node Hall-RC. -/
def m158_hallRCDenom {F : Type u} [OrderedField F] (alpha beta : F) : F :=
  sq (1 + alpha) + sq beta

/-- Exact Crank-Nicolson / discrete-gradient midpoint step for two grounded unit capacitors
    (`C_1 = 1, C_2 = 1`) with dimensionless shunt damping `α = dt * g / 2` and Hall coupling
    `β = dt * ω / 2`. -/
def m158_hallRCStep {F : Type u} [OrderedField F]
    (alpha beta : F) (s : m158_HallRC2State F) : m158_HallRC2State F :=
  { v1 := (((1 - sq alpha) - sq beta) * s.v1 + (2 * beta) * s.v2) / m158_hallRCDenom alpha beta
    v2 := ((-(2 * beta)) * s.v1 + ((1 - sq alpha) - sq beta) * s.v2) / m158_hallRCDenom alpha beta }

/-- Multi-step grounded 2-capacitor Hall-RC trajectory starting from initial state `s0`. -/
def m158_hallRCTraj {F : Type u} [OrderedField F]
    (alpha beta : F) (s0 : m158_HallRC2State F) : Nat → m158_HallRC2State F
  | 0 => s0
  | Nat.succ k => m158_hallRCStep alpha beta (m158_hallRCTraj alpha beta s0 k)

/-- Electrostatic stored energy proxy `sq v_1 + sq v_2` (`= 2 * E_cap` for `C_1 = C_2 = 1`). -/
def m158_hallRCEnergy2 {F : Type u} [OrderedField F] (s : m158_HallRC2State F) : F :=
  sq s.v1 + sq s.v2

/-- Quadratic characteristic discriminant `tr(M)^2 - 4 det(M)` of the general 2-node
    grounded Hall-RC relaxation matrix `M = [[-g_1, g_12 + ω], [g_12 - ω, -g_2]]`. -/
def m158_spectralDiscriminant {F : Type u} [OrderedField F]
    (g1 g2 g12 omega : F) : F :=
  sq (-(g1 + g2)) - 4 * (g1 * g2 - (g12 + omega) * (g12 - omega))

/-- Full quadratic characteristic polynomial `λ^2 + (g_1 + g_2) λ + (g_1 g_2 - g_12^2 + ω^2)`
    of the 2-node grounded Hall-RC relaxation generator. -/
def m158_charPolyGeneral {F : Type u} [OrderedField F]
    (g1 g2 g12 omega lam : F) : F :=
  (sq lam + (g1 + g2) * lam) + ((g1 * g2 - sq g12) + sq omega)

/-- Isotropic (`g_1 = g_2 = g, g_12 = 0`) characteristic polynomial `(λ + g)^2 + ω^2`. -/
def m158_charPolyIsotropic {F : Type u} [OrderedField F]
    (g omega lam : F) : F :=
  sq (lam + g) + sq omega

-- ============================================================================
-- SECTION 2: PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (0 AXIOMS)
-- ============================================================================

private theorem m158_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m158_two_times_two {F : Type u} [OrderedField F] :
    (2 : F) * 2 = 4 := by
  show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [add_mul, one_mul]

private theorem m158_three_eq {F : Type u} [OrderedField F] :
    (m158_natF 3 : F) = (2 : F) + 1 := by
  show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1
  rw [zero_add]

private theorem m158_three_mul {F : Type u} [OrderedField F] (x : F) :
    (m158_natF 3 : F) * x = (x + x) + x := by
  rw [m158_three_eq, add_mul, m158_two_mul, one_mul]

private theorem m158_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m158_natF (a + b) : F) = m158_natF a + m158_natF b
  | 0 => by
      show (m158_natF a : F) = m158_natF a + 0
      rw [add_zero]
  | Nat.succ b => by
      show (m158_natF (a + b) + 1 : F) = m158_natF a + (m158_natF b + 1)
      rw [m158_natF_add a b, add_assoc]

private theorem m158_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m158_natF (a * b) : F) = m158_natF a * m158_natF b
  | 0 => by
      show (0 : F) = m158_natF a * 0
      rw [mul_zero]
  | Nat.succ b => by
      have hm : (m158_natF (a * Nat.succ b) : F) = m158_natF (a * b + a) := rfl
      have hsb : (m158_natF (Nat.succ b) : F) = m158_natF b + 1 := rfl
      rw [hm, m158_natF_add (a * b) a, m158_natF_mul a b, hsb, mul_add, mul_one]

private theorem m158_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m158_natF (Nat.succ k)
  | 0 => by
      show (0 : F) < 0 + 1
      rw [zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m158_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m158_natF_one {F : Type u} [OrderedField F] :
    (m158_natF 1 : F) = 1 :=
  zero_add 1

private theorem m158_natF_two {F : Type u} [OrderedField F] :
    (m158_natF 2 : F) = 2 := by
  show ((0 : F) + 1) + 1 = 1 + 1
  rw [zero_add]

private theorem m158_natF_four {F : Type u} [OrderedField F] :
    (m158_natF 4 : F) = 4 := by
  have h : (2 : Nat) + 2 = 4 := rfl
  rw [← h, m158_natF_add 2 2, m158_natF_two]
  rfl

private theorem m158_three_pos {F : Type u} [OrderedField F] :
    (0 : F) < m158_natF 3 :=
  m158_natF_succ_pos 2

private theorem m158_neg_lt_zero_iff {F : Type u} [OrderedField F] (x : F) :
    -x < (0 : F) ↔ (0 : F) < x := by
  constructor
  · intro h
    have h1 := OrderedField.add_lt_add_left h x
    rw [add_neg_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := OrderedField.add_lt_add_left h (-x)
    rw [add_zero, neg_add_cancel] at h1
    exact h1

private theorem m158_lt_zero_of_pos_mul_neg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : b < 0) : a * b < 0 := by
  have hnb : (0 : F) < -b := neg_pos_of_neg hb
  have hm : (0 : F) < a * (-b) := OrderedField.mul_pos ha hnb
  rw [mul_neg] at hm
  have h1 := OrderedField.add_lt_add_left hm (a * b)
  rw [add_zero, add_neg_cancel] at h1
  exact h1

private theorem m158_lt_zero_of_neg_mul_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : a < 0) (hb : (0 : F) < b) : a * b < 0 := by
  rw [mul_comm]
  exact m158_lt_zero_of_pos_mul_neg hb ha

private theorem m158_div_lt_zero_iff_of_pos {F : Type u} [OrderedField F]
    {a b : F} (hb : (0 : F) < b) : a / b < 0 ↔ a < 0 := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a (ne_of_gt hb), zero_mul] at hm
    exact hm
  · intro ha
    rw [div_eq_mul_inv]
    exact m158_lt_zero_of_neg_mul_pos ha (inv_pos hb)

private theorem m158_mul_pos_right_lt_zero_iff {F : Type u} [OrderedField F]
    {a V0 : F} (hV0 : (0 : F) < V0) : a * V0 < 0 ↔ a < 0 := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hV0)
    rw [← div_eq_mul_inv (a * V0) V0, mul_div_cancel_right a (ne_of_gt hV0), zero_mul] at hm
    exact hm
  · intro ha
    exact m158_lt_zero_of_neg_mul_pos ha hV0

private theorem m158_sq_neg {F : Type u} [OrderedField F] (x : F) :
    sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m158_sq_sub_sq {F : Type u} [OrderedField F] (a b : F) :
    (a + b) * (a - b) = sq a - sq b := by
  unfold sq
  calc (a + b) * (a - b)
    _ = (a + b) * a - (a + b) * b := mul_sub (a + b) a b
    _ = (a * a + b * a) - (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) - (a * b + b * b) := by rw [mul_comm b a]
    _ = ((a * a + a * b) - a * b) - b * b := by
        rw [sub_eq_add_neg (a * a + a * b) (a * b + b * b), neg_add,
            ← add_assoc (a * a + a * b) (-(a * b)) (-(b * b)),
            ← sub_eq_add_neg (a * a + a * b) (a * b),
            ← sub_eq_add_neg ((a * a + a * b) - a * b) (b * b)]
    _ = a * a - b * b := by rw [add_sub_cancel]

private theorem m158_sq_add_expand {F : Type u} [OrderedField F] (a b : F) :
    sq (a + b) = (sq a + 2 * (a * b)) + sq b := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a * a + b * a) + (a * b + b * b) := by rw [mul_add, add_mul, add_mul]
    _ = (a * a + (a * b + a * b)) + b * b := by
        rw [mul_comm b a, ← add_assoc (a * a + a * b) (a * b) (b * b),
            add_assoc (a * a) (a * b) (a * b)]
    _ = (a * a + 2 * (a * b)) + b * b := by rw [← m158_two_mul (a * b)]

private theorem m158_sq_add_eq_sq_sub_plus_four {F : Type u} [OrderedField F] (a b : F) :
    sq (a + b) = sq (a - b) + 4 * (a * b) := by
  have h_diff : sq (a + b) - sq (a - b) = 4 * (a * b) := by
    rw [← m158_sq_sub_sq (a + b) (a - b)]
    have h_p : (a + b) + (a - b) = 2 * a := by
      rw [sub_eq_add_neg a b, add_add_add_comm a b a (-b), add_neg_cancel, add_zero, ← m158_two_mul]
    have h_m : (a + b) - (a - b) = 2 * b := by
      rw [sub_eq_add_neg (a + b) (a - b), sub_eq_add_neg a b, neg_add, neg_neg,
          add_add_add_comm a b (-a) b, add_neg_cancel, zero_add, ← m158_two_mul]
    rw [h_p, h_m, mul_mul_mul_comm 2 a 2 b, m158_two_times_two]
  calc sq (a + b)
    _ = (sq (a + b) - sq (a - b)) + sq (a - b) := (sub_add_cancel _ _).symm
    _ = sq (a - b) + 4 * (a * b) := by rw [h_diff, add_comm]

private theorem m158_righi_denom_pos {F : Type u} [OrderedField F]
    {g_b g : F} (hgb : (0 : F) < g_b) (hg : (0 : F) ≤ g) (omega : F) :
    (0 : F) < m158_righiLeducDenom g_b g omega := by
  unfold m158_righiLeducDenom
  have h3g : (0 : F) ≤ m158_natF 3 * g := mul_nonneg (le_of_lt m158_three_pos) hg
  have hA_pos : (0 : F) < g_b + m158_natF 3 * g := add_pos_of_pos_of_nonneg hgb h3g
  have hsqA : (0 : F) < sq (g_b + m158_natF 3 * g) := sq_pos_of_ne_zero (ne_of_gt hA_pos)
  have h3w : (0 : F) ≤ m158_natF 3 * sq omega :=
    mul_nonneg (le_of_lt m158_three_pos) (sq_nonneg omega)
  exact add_pos_of_pos_of_nonneg hsqA h3w

private theorem m158_hall_rc_denom_pos {F : Type u} [OrderedField F]
    {alpha : F} (ha : (0 : F) ≤ alpha) (beta : F) :
    (0 : F) < m158_hallRCDenom alpha beta := by
  unfold m158_hallRCDenom
  have h1a : (0 : F) < 1 + alpha := add_pos_of_pos_of_nonneg OrderedField.zero_lt_one ha
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt h1a)) (sq_nonneg beta)

private theorem m158_cyclic_ring_diff {F : Type u} [OrderedField F] (a b c : F) :
    (2 * a - b) - c = (a - b) + (a - c) := by
  rw [m158_two_mul a,
      sub_eq_add_neg (a + a) b,
      sub_eq_add_neg ((a + a) + (-b)) c,
      sub_eq_add_neg a b,
      sub_eq_add_neg a c,
      add_assoc (a + a) (-b) (-c),
      add_add_add_comm a a (-b) (-c)]

private theorem m158_solve_2x2_orth {F : Type u} [OrderedField F]
    {a b r1 r2 x y : F}
    (hD : sq a + sq b ≠ 0) :
    (a * x - b * y = r1 ∧ b * x + a * y = r2) ↔
    (x = (a * r1 + b * r2) / (sq a + sq b) ∧
     y = (a * r2 - b * r1) / (sq a + sq b)) := by
  constructor
  · intro h
    have hx : (sq a + sq b) * x = a * r1 + b * r2 := by
      unfold sq
      calc (a * a + b * b) * x
        _ = a * (a * x) + b * (b * x) := by rw [add_mul, mul_assoc, mul_assoc]
        _ = (a * (a * x) - a * (b * y)) + (b * (b * x) + b * (a * y)) := by
            have hmid : a * (b * y) = b * (a * y) := by
              rw [← mul_assoc a b y, mul_comm a b, mul_assoc b a y]
            rw [hmid, sub_eq_add_neg (a * (a * x)) (b * (a * y)),
                add_comm (b * (b * x)) (b * (a * y)),
                add_assoc (a * (a * x)) (-(b * (a * y))) (b * (a * y) + b * (b * x)),
                ← add_assoc (-(b * (a * y))) (b * (a * y)) (b * (b * x)),
                neg_add_cancel, zero_add]
        _ = a * (a * x - b * y) + b * (b * x + a * y) := by rw [← mul_sub, ← mul_add]
        _ = a * r1 + b * r2 := by rw [h.1, h.2]
    have hy : (sq a + sq b) * y = a * r2 - b * r1 := by
      unfold sq
      calc (a * a + b * b) * y
        _ = a * (a * y) + b * (b * y) := by rw [add_mul, mul_assoc, mul_assoc]
        _ = (b * (a * x) + a * (a * y)) - (b * (a * x) - b * (b * y)) := by
            rw [sub_eq_add_neg (b * (a * x) + a * (a * y)) _,
                sub_eq_add_neg (b * (a * x)) (b * (b * y)),
                neg_add, neg_neg,
                add_comm (b * (a * x)) (a * (a * y)),
                add_assoc (a * (a * y)) (b * (a * x)) (-(b * (a * x)) + b * (b * y)),
                ← add_assoc (b * (a * x)) (-(b * (a * x))) (b * (b * y)),
                add_neg_cancel, zero_add]
        _ = a * (b * x + a * y) - b * (a * x - b * y) := by
            have hmid : b * (a * x) = a * (b * x) := by
              rw [← mul_assoc b a x, mul_comm b a, mul_assoc a b x]
            rw [← mul_sub, hmid, ← mul_add]
        _ = a * r2 - b * r1 := by rw [h.1, h.2]
    exact ⟨(eq_div_iff_mul_eq hD).mpr hx, (eq_div_iff_mul_eq hD).mpr hy⟩
  · intro h
    rw [h.1, h.2]
    have h1 : a * ((a * r1 + b * r2) / (sq a + sq b)) -
              b * ((a * r2 - b * r1) / (sq a + sq b)) = r1 := by
      apply eq_of_mul_right_cancel hD
      calc (a * ((a * r1 + b * r2) / (sq a + sq b)) -
            b * ((a * r2 - b * r1) / (sq a + sq b))) * (sq a + sq b)
        _ = a * (((a * r1 + b * r2) / (sq a + sq b)) * (sq a + sq b)) -
            b * (((a * r2 - b * r1) / (sq a + sq b)) * (sq a + sq b)) := by
            rw [sub_mul, mul_assoc, mul_assoc]
        _ = a * (a * r1 + b * r2) - b * (a * r2 - b * r1) := by
            rw [div_mul_cancel _ hD, div_mul_cancel _ hD]
        _ = r1 * (sq a + sq b) := by
            unfold sq
            rw [mul_add, mul_sub, ← mul_assoc a a r1, ← mul_assoc a b r2,
                ← mul_assoc b a r2, ← mul_assoc b b r1, mul_comm b a]
            calc (a * a * r1 + a * b * r2) - (a * b * r2 - b * b * r1)
              _ = ((a * a * r1 + a * b * r2) - a * b * r2) + b * b * r1 := by
                  rw [sub_eq_add_neg (a * a * r1 + a * b * r2) _,
                      sub_eq_add_neg (a * b * r2) (b * b * r1),
                      neg_add, neg_neg,
                      ← add_assoc (a * a * r1 + a * b * r2) (-(a * b * r2)) (b * b * r1),
                      ← sub_eq_add_neg (a * a * r1 + a * b * r2) (a * b * r2)]
              _ = a * a * r1 + b * b * r1 := by rw [add_sub_cancel]
              _ = r1 * (a * a + b * b) := by rw [← add_mul, mul_comm _ r1]
    have h2 : b * ((a * r1 + b * r2) / (sq a + sq b)) +
              a * ((a * r2 - b * r1) / (sq a + sq b)) = r2 := by
      apply eq_of_mul_right_cancel hD
      calc (b * ((a * r1 + b * r2) / (sq a + sq b)) +
            a * ((a * r2 - b * r1) / (sq a + sq b))) * (sq a + sq b)
        _ = b * (((a * r1 + b * r2) / (sq a + sq b)) * (sq a + sq b)) +
            a * (((a * r2 - b * r1) / (sq a + sq b)) * (sq a + sq b)) := by
            rw [add_mul, mul_assoc, mul_assoc]
        _ = b * (a * r1 + b * r2) + a * (a * r2 - b * r1) := by
            rw [div_mul_cancel _ hD, div_mul_cancel _ hD]
        _ = r2 * (sq a + sq b) := by
            unfold sq
            rw [mul_add, mul_sub, ← mul_assoc b a r1, ← mul_assoc b b r2,
                ← mul_assoc a a r2, ← mul_assoc a b r1, mul_comm b a]
            calc (a * b * r1 + b * b * r2) + (a * a * r2 - a * b * r1)
              _ = ((a * a * r2 - a * b * r1) + a * b * r1) + b * b * r2 := by
                  rw [add_comm (a * b * r1) (b * b * r2),
                      add_comm (b * b * r2 + a * b * r1) (a * a * r2 - a * b * r1),
                      ← add_assoc (a * a * r2 - a * b * r1) (b * b * r2) (a * b * r1),
                      add_assoc (a * a * r2 - a * b * r1) (b * b * r2) (a * b * r1),
                      add_comm (b * b * r2) (a * b * r1),
                      ← add_assoc (a * a * r2 - a * b * r1) (a * b * r1) (b * b * r2)]
              _ = a * a * r2 + b * b * r2 := by rw [sub_add_cancel]
              _ = r2 * (a * a + b * b) := by rw [← add_mul, mul_comm _ r2]
    exact ⟨h1, h2⟩

-- ============================================================================
-- SECTION 3: PUBLIC DISCOVERY THEOREMS (16 ZERO-AXIOM THEOREMS)
-- ============================================================================

/-- **Theorem 1 (`m158_hall_ring_charge_conservation_and_skew_orthogonality`)**:
    **Zero-Dissipation Skew-Symmetric Hall / Righi-Leduc 3-Node Ring Orthogonality**:
    For any 3-node potentials `(v1, v2, v3)`, symmetric conductance `g`, and skew-symmetric
    Hall / Righi-Leduc coupling `omega`:
    (1) Skew currents conserve total charge/heat (`I_skew1 + I_skew2 + I_skew3 = 0`),
    (2) Full ring currents conserve total charge/heat (`I_1 + I_2 + I_3 = 0`),
    (3) Skew Joule/Fourier power vanishes identically (`v1 * I_skew1 + v2 * I_skew2 + v3 * I_skew3 = 0`). -/
theorem m158_hall_ring_charge_conservation_and_skew_orthogonality
    {F : Type u} [OrderedField F] (g omega v1 v2 v3 : F) :
    (m158_skewCurrent1 omega v2 v3 + m158_skewCurrent2 omega v3 v1) +
      m158_skewCurrent3 omega v1 v2 = 0 ∧
    (m158_ringCurrent1 g omega v1 v2 v3 + m158_ringCurrent2 g omega v1 v2 v3) +
      m158_ringCurrent3 g omega v1 v2 v3 = 0 ∧
    (v1 * m158_skewCurrent1 omega v2 v3 + v2 * m158_skewCurrent2 omega v3 v1) +
      v3 * m158_skewCurrent3 omega v1 v2 = 0 := by
  have h_skew_sum :
      (m158_skewCurrent1 omega v2 v3 + m158_skewCurrent2 omega v3 v1) +
        m158_skewCurrent3 omega v1 v2 = 0 := by
    unfold m158_skewCurrent1 m158_skewCurrent2 m158_skewCurrent3
    rw [← mul_add, ← mul_add, sub_add_sub_cancel v2 v3 v1,
        add_comm (v2 - v1) (v1 - v2), sub_add_sub_cancel v1 v2 v1, sub_self, mul_zero]
  have h_sym_sum :
      (g * ((2 * v1 - v2) - v3) + g * ((2 * v2 - v3) - v1)) +
        g * ((2 * v3 - v1) - v2) = 0 := by
    rw [← mul_add, ← mul_add,
        m158_cyclic_ring_diff v1 v2 v3,
        m158_cyclic_ring_diff v2 v3 v1,
        m158_cyclic_ring_diff v3 v1 v2]
    have h_pair12 : (v1 - v2) + (v2 - v1) = 0 := by
      rw [sub_add_sub_cancel v1 v2 v1, sub_self]
    have h_pair23 : (v2 - v3) + (v3 - v2) = 0 := by
      rw [sub_add_sub_cancel v2 v3 v2, sub_self]
    have h_pair13 : (v1 - v3) + (v3 - v1) = 0 := by
      rw [sub_add_sub_cancel v1 v3 v1, sub_self]
    have h_z : (((v1 - v2) + (v1 - v3)) + ((v2 - v3) + (v2 - v1))) +
               ((v3 - v1) + (v3 - v2)) = 0 := by
      calc (((v1 - v2) + (v1 - v3)) + ((v2 - v3) + (v2 - v1))) + ((v3 - v1) + (v3 - v2))
        _ = (((v1 - v2) + (v2 - v1)) + ((v1 - v3) + (v2 - v3))) + ((v3 - v1) + (v3 - v2)) := by
            rw [add_comm (v2 - v3) (v2 - v1), add_add_add_comm (v1 - v2) (v1 - v3) (v2 - v1) (v2 - v3)]
        _ = ((v1 - v3) + (v3 - v1)) + ((v2 - v3) + (v3 - v2)) := by
            rw [h_pair12, zero_add, add_add_add_comm (v1 - v3) (v2 - v3) (v3 - v1) (v3 - v2)]
        _ = 0 := by rw [h_pair13, h_pair23, add_zero]
    rw [h_z, mul_zero]
  have h_tot_sum :
      (m158_ringCurrent1 g omega v1 v2 v3 + m158_ringCurrent2 g omega v1 v2 v3) +
        m158_ringCurrent3 g omega v1 v2 v3 = 0 := by
    unfold m158_ringCurrent1 m158_ringCurrent2 m158_ringCurrent3
    calc ((g * ((2 * v1 - v2) - v3) + omega * (v2 - v3)) +
          (g * ((2 * v2 - v3) - v1) + omega * (v3 - v1))) +
          (g * ((2 * v3 - v1) - v2) + omega * (v1 - v2))
      _ = ((g * ((2 * v1 - v2) - v3) + g * ((2 * v2 - v3) - v1)) +
            g * ((2 * v3 - v1) - v2)) +
          ((m158_skewCurrent1 omega v2 v3 + m158_skewCurrent2 omega v3 v1) +
            m158_skewCurrent3 omega v1 v2) := by
          unfold m158_skewCurrent1 m158_skewCurrent2 m158_skewCurrent3
          rw [add_add_add_comm (g * ((2 * v1 - v2) - v3)) (omega * (v2 - v3))
                               (g * ((2 * v2 - v3) - v1)) (omega * (v3 - v1)),
              add_add_add_comm]
      _ = 0 := by rw [h_sym_sum, h_skew_sum, add_zero]
  have h_skew_pow :
      (v1 * m158_skewCurrent1 omega v2 v3 + v2 * m158_skewCurrent2 omega v3 v1) +
        v3 * m158_skewCurrent3 omega v1 v2 = 0 := by
    unfold m158_skewCurrent1 m158_skewCurrent2 m158_skewCurrent3
    have h_pull : ∀ x a b : F, x * (omega * (a - b)) = omega * (x * a - x * b) := by
      intro x a b
      rw [← mul_assoc x omega (a - b), mul_comm x omega, mul_assoc omega x (a - b), mul_sub]
    rw [h_pull v1 v2 v3, h_pull v2 v3 v1, h_pull v3 v1 v2, ← mul_add, ← mul_add]
    have h_cyc : ((v1 * v2 - v1 * v3) + (v2 * v3 - v2 * v1)) + (v3 * v1 - v3 * v2) = 0 := by
      rw [mul_comm v2 v1, mul_comm v3 v1, mul_comm v3 v2,
          add_comm (v1 * v2 - v1 * v3) (v2 * v3 - v1 * v2),
          sub_add_sub_cancel (v2 * v3) (v1 * v2) (v1 * v3),
          sub_add_sub_cancel (v2 * v3) (v1 * v3) (v2 * v3),
          sub_self]
    rw [h_cyc, mul_zero]
  exact ⟨h_skew_sum, h_tot_sum, h_skew_pow⟩

/-- **Theorem 2 (`m158_hall_ring_dissipation_omega_invariance_and_passivity`)**:
    **`ω`-Invariant Ring Dissipation & Unconditional 3-Node Passivity**:
    Total 3-node Joule/Fourier dissipation `(v1 * I1 + v2 * I2) + v3 * I3` equals
    `g * ((sq (v1 - v2) + sq (v2 - v3)) + sq (v3 - v1))` identically (independent of `ω`!)
    and is strictly non-negative (`≥ 0`) for all `0 ≤ g` and arbitrary `ω : F`. -/
theorem m158_hall_ring_dissipation_omega_invariance_and_passivity
    {F : Type u} [OrderedField F] (g omega v1 v2 v3 : F) :
    (v1 * m158_ringCurrent1 g omega v1 v2 v3 +
     v2 * m158_ringCurrent2 g omega v1 v2 v3) +
     v3 * m158_ringCurrent3 g omega v1 v2 v3 =
      g * ((sq (v1 - v2) + sq (v2 - v3)) + sq (v3 - v1)) ∧
    ((0 : F) ≤ g →
      (0 : F) ≤ (v1 * m158_ringCurrent1 g omega v1 v2 v3 +
                 v2 * m158_ringCurrent2 g omega v1 v2 v3) +
                 v3 * m158_ringCurrent3 g omega v1 v2 v3) := by
  have h_skew0 := (m158_hall_ring_charge_conservation_and_skew_orthogonality g omega v1 v2 v3).2.2
  have h_diss :
      (v1 * m158_ringCurrent1 g omega v1 v2 v3 +
       v2 * m158_ringCurrent2 g omega v1 v2 v3) +
       v3 * m158_ringCurrent3 g omega v1 v2 v3 =
        g * ((sq (v1 - v2) + sq (v2 - v3)) + sq (v3 - v1)) := by
    unfold m158_ringCurrent1 m158_ringCurrent2 m158_ringCurrent3
    rw [mul_add v1, mul_add v2, mul_add v3,
        add_add_add_comm (v1 * (g * ((2 * v1 - v2) - v3))) (v1 * (omega * (v2 - v3)))
                         (v2 * (g * ((2 * v2 - v3) - v1))) (v2 * (omega * (v3 - v1))),
        add_add_add_comm]
    unfold m158_skewCurrent1 m158_skewCurrent2 m158_skewCurrent3 at h_skew0
    rw [h_skew0, add_zero]
    have h_pull_g : ∀ x y : F, x * (g * y) = g * (x * y) := by
      intro x y
      rw [← mul_assoc x g y, mul_comm x g, mul_assoc g x y]
    rw [h_pull_g v1, h_pull_g v2, h_pull_g v3, ← mul_add, ← mul_add,
        m158_cyclic_ring_diff v1 v2 v3,
        m158_cyclic_ring_diff v2 v3 v1,
        m158_cyclic_ring_diff v3 v1 v2]
    have h_quad :
        (v1 * ((v1 - v2) + (v1 - v3)) + v2 * ((v2 - v3) + (v2 - v1))) +
          v3 * ((v3 - v1) + (v3 - v2)) =
        (sq (v1 - v2) + sq (v2 - v3)) + sq (v3 - v1) := by
      unfold sq
      have hp : ∀ a b : F, a * (a - b) + b * (b - a) = (a - b) * (a - b) := by
        intro a b
        calc a * (a - b) + b * (b - a)
          _ = a * (a - b) + b * (-(a - b)) := by rw [← neg_sub a b]
          _ = a * (a - b) - b * (a - b) := by rw [mul_neg, ← sub_eq_add_neg]
          _ = (a - b) * (a - b) := (sub_mul a b (a - b)).symm
      calc (v1 * ((v1 - v2) + (v1 - v3)) + v2 * ((v2 - v3) + (v2 - v1))) +
             v3 * ((v3 - v1) + (v3 - v2))
        _ = ((v1 * (v1 - v2) + v1 * (v1 - v3)) + (v2 * (v2 - v1) + v2 * (v2 - v3))) +
              (v3 * (v3 - v1) + v3 * (v3 - v2)) := by
            rw [mul_add, mul_add, mul_add, add_comm (v2 * (v2 - v3)) (v2 * (v2 - v1))]
        _ = ((v1 * (v1 - v2) + v2 * (v2 - v1)) + (v1 * (v1 - v3) + v2 * (v2 - v3))) +
              (v3 * (v3 - v1) + v3 * (v3 - v2)) := by
            rw [add_add_add_comm (v1 * (v1 - v2)) (v1 * (v1 - v3))
                                 (v2 * (v2 - v1)) (v2 * (v2 - v3))]
        _ = (v1 - v2) * (v1 - v2) +
              ((v3 * (v3 - v1) + v1 * (v1 - v3)) + (v2 * (v2 - v3) + v3 * (v3 - v2))) := by
            rw [hp v1 v2,
                add_assoc ((v1 - v2) * (v1 - v2)) _ _,
                add_add_add_comm (v1 * (v1 - v3)) (v2 * (v2 - v3))
                                 (v3 * (v3 - v1)) (v3 * (v3 - v2)),
                add_comm (v1 * (v1 - v3)) (v3 * (v3 - v1))]
        _ = ((v1 - v2) * (v1 - v2) + (v2 - v3) * (v2 - v3)) + (v3 - v1) * (v3 - v1) := by
            rw [hp v3 v1, hp v2 v3,
                add_comm ((v3 - v1) * (v3 - v1)) ((v2 - v3) * (v2 - v3)),
                ← add_assoc ((v1 - v2) * (v1 - v2)) ((v2 - v3) * (v2 - v3)) _]
    rw [h_quad]
  refine ⟨h_diss, ?_⟩
  intro hg
  rw [h_diss]
  exact mul_nonneg hg
    (add_nonneg (add_nonneg (sq_nonneg (v1 - v2)) (sq_nonneg (v2 - v3))) (sq_nonneg (v3 - v1)))

/-- **Theorem 3 (`m158_chiral_edge_decomposition_and_equilibrium_vortex_breaking`)**:
    **Landauer-Buttiker Chiral Edge Decomposition & Breaking of Zero-Vortex Equilibrium**:
    Decomposing the 3-node ring into directed chiral edge currents `J_ij = (g + ω) v_i - (g - ω) v_j`:
    (1) Nodal outflow minus inflow reproduces the exact Hall-Righi-Leduc nodal currents (`I_1, I_2, I_3`),
    (2) Cyclic loop circulation equals `J_12 + J_23 + J_31 = 2 * ω * ((v_1 + v_2) + v_3)`,
    (3) At uniform isothermal/equipotential equilibrium `v_1 = v_2 = v_3 = V_0` (`V_0 ≠ 0`),
        all nodal currents vanish (`I_1 = I_2 = I_3 = 0`, zero entropy production!), YET
        zero-vortex detailed balance breaks (`J_12 + J_23 + J_31 ≠ 0 ↔ ω ≠ 0`). -/
theorem m158_chiral_edge_decomposition_and_equilibrium_vortex_breaking
    {F : Type u} [OrderedField F] (g omega v1 v2 v3 : F) :
    let J12 := m158_chiralEdgeCurrent g omega v1 v2
    let J23 := m158_chiralEdgeCurrent g omega v2 v3
    let J31 := m158_chiralEdgeCurrent g omega v3 v1
    (J12 - J31 = m158_ringCurrent1 g omega v1 v2 v3 ∧
     J23 - J12 = m158_ringCurrent2 g omega v1 v2 v3 ∧
     J31 - J23 = m158_ringCurrent3 g omega v1 v2 v3) ∧
    (J12 + J23) + J31 = (2 * omega) * ((v1 + v2) + v3) ∧
    (∀ V0 : F, V0 ≠ 0 →
      m158_ringCurrent1 g omega V0 V0 V0 = 0 ∧
      ((m158_chiralEdgeCurrent g omega V0 V0 + m158_chiralEdgeCurrent g omega V0 V0) +
         m158_chiralEdgeCurrent g omega V0 V0 ≠ 0 ↔ omega ≠ 0)) := by
  have h_node : ∀ a b c : F,
      m158_chiralEdgeCurrent g omega a b - m158_chiralEdgeCurrent g omega c a =
        g * ((2 * a - b) - c) + omega * (b - c) := by
    intro a b c
    unfold m158_chiralEdgeCurrent
    have h_edge : ∀ x y : F, (g + omega) * x - (g - omega) * y = g * (x - y) + omega * (x + y) := by
      intro x y
      rw [add_mul g omega x, sub_mul g omega y,
          sub_eq_add_neg (g * x + omega * x) (g * y - omega * y),
          sub_eq_add_neg (g * y) (omega * y), neg_add, neg_neg,
          add_add_add_comm (g * x) (omega * x) (-(g * y)) (omega * y),
          ← sub_eq_add_neg (g * x) (g * y), ← mul_sub, ← mul_add]
    rw [h_edge a b, h_edge c a,
        sub_eq_add_neg (g * (a - b) + omega * (a + b)) (g * (c - a) + omega * (c + a)),
        neg_add,
        add_add_add_comm (g * (a - b)) (omega * (a + b)) (-(g * (c - a))) (-(omega * (c + a))),
        ← sub_eq_add_neg (g * (a - b)) (g * (c - a)),
        ← sub_eq_add_neg (omega * (a + b)) (omega * (c + a)),
        ← mul_sub, ← mul_sub]
    have hg_arg : (a - b) - (c - a) = (2 * a - b) - c := by
      rw [m158_cyclic_ring_diff a b c, sub_eq_add_neg (a - b) (c - a), neg_sub c a]
    have hw_arg : (a + b) - (c + a) = b - c := by
      rw [add_comm c a, sub_eq_add_neg (a + b) (a + c), neg_add,
          add_add_add_comm a b (-a) (-c), add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hg_arg, hw_arg]
  have h_vort : ∀ a b c : F,
      (m158_chiralEdgeCurrent g omega a b + m158_chiralEdgeCurrent g omega b c) +
        m158_chiralEdgeCurrent g omega c a = (2 * omega) * ((a + b) + c) := by
    intro a b c
    unfold m158_chiralEdgeCurrent
    rw [sub_add_sub_comm ((g + omega) * a) ((g - omega) * b)
                         ((g + omega) * b) ((g - omega) * c),
        sub_add_sub_comm _ _ ((g + omega) * c) ((g - omega) * a),
        ← mul_add (g + omega) a b, ← mul_add (g + omega) (a + b) c,
        ← mul_add (g - omega) b c, ← mul_add (g - omega) (b + c) a]
    have h_perm : (b + c) + a = (a + b) + c := by
      rw [add_comm (b + c) a, add_assoc a b c]
    rw [h_perm, ← sub_mul (g + omega) (g - omega) ((a + b) + c)]
    have h_gw : (g + omega) - (g - omega) = 2 * omega := by
      rw [sub_eq_add_neg (g + omega) (g - omega), sub_eq_add_neg g omega,
          neg_add, neg_neg, add_add_add_comm g omega (-g) omega,
          add_neg_cancel, zero_add, ← m158_two_mul]
    rw [h_gw]
  refine ⟨⟨h_node v1 v2 v3, h_node v2 v3 v1, h_node v3 v1 v2⟩, h_vort v1 v2 v3, ?_⟩
  intro V0 hV0
  have h_eq0 : m158_ringCurrent1 g omega V0 V0 V0 = 0 := by
    unfold m158_ringCurrent1
    rw [m158_cyclic_ring_diff V0 V0 V0, sub_self, add_zero, mul_zero, mul_zero, add_zero]
  refine ⟨h_eq0, ?_⟩
  have h_vort0 :
      (m158_chiralEdgeCurrent g omega V0 V0 + m158_chiralEdgeCurrent g omega V0 V0) +
        m158_chiralEdgeCurrent g omega V0 V0 = (2 * (m158_natF 3 * V0)) * omega := by
    rw [h_vort V0 V0 V0, ← m158_three_mul V0, mul_comm (2 * omega) (m158_natF 3 * V0),
        ← mul_assoc (m158_natF 3 * V0) 2 omega, mul_comm (m158_natF 3 * V0) 2]
  rw [h_vort0]
  have h_coeff_ne : 2 * (m158_natF 3 * V0) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (ne_of_gt m158_three_pos) hV0)
  constructor
  · intro hne hw0
    apply hne
    rw [hw0, mul_zero]
  · intro hw_ne
    exact mul_ne_zero h_coeff_ne hw_ne

/-- **Theorem 4 (`m158_righi_leduc_three_node_steady_state_solution`)**:
    **Exact Unique Closed-Form 3-Node Righi-Leduc Steady-State Solution**:
    When Node 1 is coupled to hot bath `V_H` (`g_b > 0`) and Nodes 2 & 3 are coupled
    symmetrically to cold bath `V_C` (`g_b > 0`, ring conductance `g ≥ 0`, Hall coupling `ω`),
    `0 < m158_righiLeducDenom g_b g omega`, and `(v1, v2, v3)` satisfies the 3-node KCL/Fourier
    steady-state balance equations **if and only if** `v_k = m158_steadyVk g_b g omega V_H V_C`. -/
theorem m158_righi_leduc_three_node_steady_state_solution
    {F : Type u} [OrderedField F] {g_b g : F}
    (hgb : (0 : F) < g_b) (hg : (0 : F) ≤ g) (omega V_H V_C v1 v2 v3 : F) :
    (0 : F) < m158_righiLeducDenom g_b g omega ∧
    ((g_b * (v1 - V_H) + m158_ringCurrent1 g omega v1 v2 v3 = 0 ∧
      g_b * (v2 - V_C) + m158_ringCurrent2 g omega v1 v2 v3 = 0 ∧
      g_b * (v3 - V_C) + m158_ringCurrent3 g omega v1 v2 v3 = 0) ↔
     (v1 = m158_steadyV1 g_b g omega V_H V_C ∧
      v2 = m158_steadyV2 g_b g omega V_H V_C ∧
      v3 = m158_steadyV3 g_b g omega V_H V_C)) := by
  have hD_pos := m158_righi_denom_pos hgb hg omega
  have hD_ne : m158_righiLeducDenom g_b g omega ≠ 0 := ne_of_gt hD_pos
  have hgb_ne : g_b ≠ 0 := ne_of_gt hgb
  refine ⟨hD_pos, ?_⟩
  let u1 := v1 - V_C
  let u2 := v2 - V_C
  let u3 := v3 - V_C
  let dV := V_H - V_C
  let A := g_b + m158_natF 3 * g
  let D := m158_righiLeducDenom g_b g omega
  let R1 := g_b * (v1 - V_H) + m158_ringCurrent1 g omega v1 v2 v3
  let R2 := g_b * (v2 - V_C) + m158_ringCurrent2 g omega v1 v2 v3
  let R3 := g_b * (v3 - V_C) + m158_ringCurrent3 g omega v1 v2 v3
  have h_sum_R : (R1 + R2) + R3 = g_b * (((u1 + u2) + u3) - dV) := by
    have hI0 := (m158_hall_ring_charge_conservation_and_skew_orthogonality g omega v1 v2 v3).2.1
    show ((g_b * (v1 - V_H) + m158_ringCurrent1 g omega v1 v2 v3) +
          (g_b * (v2 - V_C) + m158_ringCurrent2 g omega v1 v2 v3)) +
          (g_b * (v3 - V_C) + m158_ringCurrent3 g omega v1 v2 v3) =
         g_b * ((((v1 - V_C) + (v2 - V_C)) + (v3 - V_C)) - (V_H - V_C))
    rw [add_add_add_comm (g_b * (v1 - V_H)) _ (g_b * (v2 - V_C)) _,
        add_add_add_comm, hI0, add_zero, ← mul_add, ← mul_add]
    have hv1H : v1 - V_H = (v1 - V_C) - (V_H - V_C) := by
      rw [sub_eq_add_neg (v1 - V_C) (V_H - V_C), neg_sub V_H V_C, sub_add_sub_cancel]
    rw [hv1H, sub_eq_add_neg (v1 - V_C) (V_H - V_C),
        add_assoc (v1 - V_C) (-(V_H - V_C)) (v2 - V_C),
        add_comm (-(V_H - V_C)) (v2 - V_C),
        ← add_assoc (v1 - V_C) (v2 - V_C) (-(V_H - V_C)),
        add_assoc ((v1 - V_C) + (v2 - V_C)) (-(V_H - V_C)) (v3 - V_C),
        add_comm (-(V_H - V_C)) (v3 - V_C),
        ← add_assoc ((v1 - V_C) + (v2 - V_C)) (v3 - V_C) (-(V_H - V_C)),
        ← sub_eq_add_neg]
  have h_R1_mode : R1 = (A * u1 + omega * (u2 - u3)) - (g * ((u1 + u2) + u3) + g_b * dV) := by
    show g_b * (v1 - V_H) + (g * ((2 * v1 - v2) - v3) + omega * (v2 - v3)) =
         ((g_b + m158_natF 3 * g) * (v1 - V_C) + omega * ((v2 - V_C) - (v3 - V_C))) -
         (g * (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C)) + g_b * (V_H - V_C))
    have hd23 : (v2 - V_C) - (v3 - V_C) = v2 - v3 := by
      rw [sub_eq_add_neg (v2 - V_C) (v3 - V_C), neg_sub, sub_add_sub_cancel]
    have hv1H : g_b * (v1 - V_H) = g_b * (v1 - V_C) - g_b * (V_H - V_C) := by
      rw [← mul_sub, sub_eq_add_neg (v1 - V_C) (V_H - V_C), neg_sub, sub_add_sub_cancel]
    have hg_term :
        g * ((2 * v1 - v2) - v3) =
          (m158_natF 3 * g) * (v1 - V_C) - g * (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C)) := by
      rw [mul_comm (m158_natF 3) g, mul_assoc g (m158_natF 3) (v1 - V_C), ← mul_sub]
      have h_lin :
          (2 * v1 - v2) - v3 =
            m158_natF 3 * (v1 - V_C) - (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C)) := by
        rw [m158_three_mul (v1 - V_C), m158_cyclic_ring_diff v1 v2 v3]
        have h12 : (v1 - V_C) - (v2 - V_C) = v1 - v2 := by
          rw [sub_eq_add_neg (v1 - V_C) (v2 - V_C), neg_sub, sub_add_sub_cancel]
        have h13 : (v1 - V_C) - (v3 - V_C) = v1 - v3 := by
          rw [sub_eq_add_neg (v1 - V_C) (v3 - V_C), neg_sub, sub_add_sub_cancel]
        rw [sub_eq_add_neg (((v1 - V_C) + (v1 - V_C)) + (v1 - V_C)) _,
            neg_add, neg_add,
            add_add_add_comm ((v1 - V_C) + (v1 - V_C)) (v1 - V_C)
                             (-(v1 - V_C) + -(v2 - V_C)) (-(v3 - V_C)),
            add_add_add_comm (v1 - V_C) (v1 - V_C) (-(v1 - V_C)) (-(v2 - V_C)),
            add_neg_cancel, zero_add,
            ← sub_eq_add_neg (v1 - V_C) (v2 - V_C),
            ← sub_eq_add_neg (v1 - V_C) (v3 - V_C), h12, h13]
      rw [h_lin]
    rw [hd23, hv1H, hg_term, add_mul g_b (m158_natF 3 * g) (v1 - V_C)]
    let X1 := g_b * (v1 - V_C)
    let Y1 := g_b * (V_H - V_C)
    let X2 := (m158_natF 3 * g) * (v1 - V_C)
    let Y2 := g * (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C))
    let W := omega * (v2 - v3)
    show (X1 - Y1) + ((X2 - Y2) + W) = ((X1 + X2) + W) - (Y2 + Y1)
    rw [← add_assoc (X1 - Y1) (X2 - Y2) W, sub_add_sub_comm X1 Y1 X2 Y2,
        add_comm Y1 Y2, sub_eq_add_neg (X1 + X2) (Y2 + Y1),
        add_assoc (X1 + X2) (-(Y2 + Y1)) W, add_comm (-(Y2 + Y1)) W,
        ← add_assoc (X1 + X2) W (-(Y2 + Y1)), ← sub_eq_add_neg]
  have h_diff23_mode :
      R2 - R3 = (A * (u2 - u3) - (m158_natF 3 * omega) * u1) + omega * ((u1 + u2) + u3) := by
    show (g_b * (v2 - V_C) + (g * ((2 * v2 - v3) - v1) + omega * (v3 - v1))) -
         (g_b * (v3 - V_C) + (g * ((2 * v3 - v1) - v2) + omega * (v1 - v2))) =
         ((g_b + m158_natF 3 * g) * ((v2 - V_C) - (v3 - V_C)) -
           (m158_natF 3 * omega) * (v1 - V_C)) +
         omega * (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C))
    have hd23 : (v2 - V_C) - (v3 - V_C) = v2 - v3 := by
      rw [sub_eq_add_neg (v2 - V_C) (v3 - V_C), neg_sub, sub_add_sub_cancel]
    have hgb_d : g_b * (v2 - V_C) - g_b * (v3 - V_C) = g_b * (v2 - v3) := by
      rw [← mul_sub, hd23]
    have hg_d :
        g * ((2 * v2 - v3) - v1) - g * ((2 * v3 - v1) - v2) =
          (m158_natF 3 * g) * (v2 - v3) := by
      rw [← mul_sub, mul_comm (m158_natF 3) g, mul_assoc g (m158_natF 3) (v2 - v3)]
      have h_lin23 : ((2 * v2 - v3) - v1) - ((2 * v3 - v1) - v2) = m158_natF 3 * (v2 - v3) := by
        rw [m158_cyclic_ring_diff v2 v3 v1, m158_cyclic_ring_diff v3 v1 v2,
            m158_three_mul (v2 - v3)]
        have h_c1 : (v2 - v1) - (v3 - v1) = v2 - v3 := by
          rw [sub_eq_add_neg (v2 - v1) (v3 - v1), neg_sub v3 v1,
              sub_add_sub_cancel v2 v1 v3]
        calc ((v2 - v3) + (v2 - v1)) - ((v3 - v1) + (v3 - v2))
          _ = ((v2 - v3) - (v3 - v2)) + ((v2 - v1) - (v3 - v1)) := by
              rw [sub_eq_add_neg ((v2 - v3) + (v2 - v1)) _, neg_add,
                  add_comm (-(v3 - v1)) (-(v3 - v2)),
                  add_add_add_comm (v2 - v3) (v2 - v1) (-(v3 - v2)) (-(v3 - v1)),
                  ← sub_eq_add_neg (v2 - v3) (v3 - v2),
                  ← sub_eq_add_neg (v2 - v1) (v3 - v1)]
          _ = ((v2 - v3) + (v2 - v3)) + (v2 - v3) := by
              rw [h_c1, sub_eq_add_neg (v2 - v3) (v3 - v2), neg_sub v3 v2]
      rw [h_lin23]
    have hw_d :
        omega * (v3 - v1) - omega * (v1 - v2) =
          omega * (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C)) -
            (m158_natF 3 * omega) * (v1 - V_C) := by
      rw [← mul_sub, mul_comm (m158_natF 3) omega, mul_assoc omega (m158_natF 3) (v1 - V_C),
          ← mul_sub]
      have h_linw :
          (v3 - v1) - (v1 - v2) =
            (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C)) - m158_natF 3 * (v1 - V_C) := by
        rw [m158_three_mul (v1 - V_C),
            sub_eq_add_neg (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C)) _,
            neg_add, neg_add,
            add_add_add_comm ((v1 - V_C) + (v2 - V_C)) (v3 - V_C)
                             (-(v1 - V_C) + -(v1 - V_C)) (-(v1 - V_C)),
            add_add_add_comm (v1 - V_C) (v2 - V_C) (-(v1 - V_C)) (-(v1 - V_C)),
            add_neg_cancel, zero_add,
            ← sub_eq_add_neg (v2 - V_C) (v1 - V_C),
            ← sub_eq_add_neg (v3 - V_C) (v1 - V_C)]
        have h21 : (v2 - V_C) - (v1 - V_C) = -(v1 - v2) := by
          rw [sub_eq_add_neg (v2 - V_C) (v1 - V_C), neg_sub v1 V_C,
              sub_add_sub_cancel v2 V_C v1, ← neg_sub v1 v2]
        have h31 : (v3 - V_C) - (v1 - V_C) = v3 - v1 := by
          rw [sub_eq_add_neg (v3 - V_C) (v1 - V_C), neg_sub v1 V_C, sub_add_sub_cancel]
        rw [h21, h31, add_comm (-(v1 - v2)) (v3 - v1), ← sub_eq_add_neg]
      rw [h_linw]
    rw [hd23, add_mul g_b (m158_natF 3 * g) (v2 - v3)]
    let B1 := g_b * (v2 - V_C)
    let C1 := g_b * (v3 - V_C)
    let B2 := g * ((2 * v2 - v3) - v1)
    let C2 := g * ((2 * v3 - v1) - v2)
    let B3 := omega * (v3 - v1)
    let C3 := omega * (v1 - v2)
    calc (B1 + (B2 + B3)) - (C1 + (C2 + C3))
      _ = ((B1 - C1) + (B2 - C2)) + (B3 - C3) := by
          rw [← add_assoc B1 B2 B3, ← add_assoc C1 C2 C3,
              sub_eq_add_neg ((B1 + B2) + B3) ((C1 + C2) + C3),
              neg_add (C1 + C2) C3, neg_add C1 C2,
              add_add_add_comm (B1 + B2) B3 (-(C1) + -(C2)) (-(C3)),
              add_add_add_comm B1 B2 (-(C1)) (-(C2)),
              ← sub_eq_add_neg B1 C1, ← sub_eq_add_neg B2 C2, ← sub_eq_add_neg B3 C3]
      _ = ((g_b * (v2 - v3) + (m158_natF 3 * g) * (v2 - v3)) -
            (m158_natF 3 * omega) * (v1 - V_C)) +
          omega * (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C)) := by
          rw [hgb_d, hg_d, hw_d,
              sub_eq_add_neg (omega * (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C))) _,
              add_comm (omega * (((v1 - V_C) + (v2 - V_C)) + (v3 - V_C))) _,
              ← add_assoc, ← sub_eq_add_neg]
  let N1 := (A * (g_b + g) + sq omega) * dV
  let N2 := ((g * A + sq omega) + g_b * omega) * dV
  let N3 := ((g * A + sq omega) - g_b * omega) * dV
  have hA_split : A = (g_b + g) + (2 * g) := by
    show g_b + m158_natF 3 * g = (g_b + g) + (2 * g)
    rw [m158_three_eq, add_mul, one_mul, add_comm (2 * g) g, ← add_assoc g_b g (2 * g)]
  have hA_2gb : A + 2 * g_b = m158_natF 3 * (g_b + g) := by
    show (g_b + m158_natF 3 * g) + 2 * g_b = m158_natF 3 * (g_b + g)
    rw [add_comm g_b (m158_natF 3 * g), add_assoc (m158_natF 3 * g) g_b (2 * g_b),
        m158_two_mul g_b, ← add_assoc g_b g_b g_b, ← m158_three_mul g_b,
        add_comm (m158_natF 3 * g) (m158_natF 3 * g_b),
        ← mul_add (m158_natF 3) g_b g]
  have h_N_sum : (N1 + N2) + N3 = D * dV := by
    rw [← add_mul, ← add_mul]
    have h_inner :
        ((A * (g_b + g) + sq omega) + ((g * A + sq omega) + g_b * omega)) +
          ((g * A + sq omega) - g_b * omega) = D := by
      have h23 :
          ((g * A + sq omega) + g_b * omega) + ((g * A + sq omega) - g_b * omega) =
            (2 * g) * A + 2 * sq omega := by
        rw [sub_eq_add_neg (g * A + sq omega) (g_b * omega),
            add_add_add_comm (g * A + sq omega) (g_b * omega) (g * A + sq omega) (-(g_b * omega)),
            add_neg_cancel, add_zero,
            add_add_add_comm (g * A) (sq omega) (g * A) (sq omega),
            ← add_mul g g A, ← m158_two_mul g, ← m158_two_mul (sq omega)]
      rw [add_assoc (A * (g_b + g) + sq omega), h23,
          add_add_add_comm (A * (g_b + g)) (sq omega) ((2 * g) * A) (2 * sq omega),
          mul_comm (2 * g) A, ← mul_add A (g_b + g) (2 * g), ← hA_split]
      show A * A + (sq omega + 2 * sq omega) = sq A + m158_natF 3 * sq omega
      unfold sq
      rw [m158_three_eq, add_mul (2 : F) 1 (omega * omega), one_mul,
          add_comm (2 * (omega * omega)) (omega * omega)]
    rw [h_inner]
  have h_N_diff : N2 - N3 = ((2 * g_b) * omega) * dV := by
    rw [← sub_mul]
    have h_in :
        ((g * A + sq omega) + g_b * omega) - ((g * A + sq omega) - g_b * omega) =
          (2 * g_b) * omega := by
      rw [sub_eq_add_neg ((g * A + sq omega) + g_b * omega) _,
          sub_eq_add_neg (g * A + sq omega) (g_b * omega),
          neg_add, neg_neg,
          add_add_add_comm (g * A + sq omega) (g_b * omega) (-(g * A + sq omega)) (g_b * omega),
          add_neg_cancel, zero_add, ← m158_two_mul (g_b * omega), ← mul_assoc 2 g_b omega]
    rw [h_in]
  have h_N_eq1 : A * N1 + omega * (((2 * g_b) * omega) * dV) = ((g_b + g) * dV) * D := by
    show A * ((A * (g_b + g) + omega * omega) * dV) + omega * (((2 * g_b) * omega) * dV) =
         ((g_b + g) * dV) * (A * A + m158_natF 3 * (omega * omega))
    calc A * ((A * (g_b + g) + omega * omega) * dV) + omega * (((2 * g_b) * omega) * dV)
      _ = (A * (A * (g_b + g)) + (A + 2 * g_b) * (omega * omega)) * dV := by
          rw [← mul_assoc A _ dV, ← mul_assoc omega _ dV, ← add_mul,
              mul_add A (A * (g_b + g)) (omega * omega),
              mul_comm omega ((2 * g_b) * omega), mul_assoc (2 * g_b) omega omega,
              add_assoc (A * (A * (g_b + g))) (A * (omega * omega)) _,
              ← add_mul A (2 * g_b) (omega * omega)]
      _ = ((A * A) * (g_b + g) + (m158_natF 3 * (omega * omega)) * (g_b + g)) * dV := by
          rw [← mul_assoc A A (g_b + g), hA_2gb,
              mul_comm (m158_natF 3 * (g_b + g)) (omega * omega),
              ← mul_assoc (omega * omega) (m158_natF 3) (g_b + g),
              mul_comm (omega * omega) (m158_natF 3)]
      _ = ((g_b + g) * dV) * (A * A + m158_natF 3 * (omega * omega)) := by
          rw [← add_mul (A * A) (m158_natF 3 * (omega * omega)) (g_b + g),
              mul_assoc _ (g_b + g) dV, mul_comm (A * A + m158_natF 3 * (omega * omega)) _]
  have h_N_eq2 :
      A * (((2 * g_b) * omega) * dV) - (m158_natF 3 * omega) * N1 = (-(omega * dV)) * D := by
    have h3gb_sub : m158_natF 3 * (g_b + g) - 2 * g_b = A := by
      rw [← hA_2gb, add_sub_cancel]
    show A * (((2 * g_b) * omega) * dV) - (m158_natF 3 * omega) * ((A * (g_b + g) + omega * omega) * dV) =
         (-(omega * dV)) * (A * A + m158_natF 3 * (omega * omega))
    calc A * (((2 * g_b) * omega) * dV) - (m158_natF 3 * omega) * ((A * (g_b + g) + omega * omega) * dV)
      _ = -(((m158_natF 3 * omega) * (A * (g_b + g) + omega * omega) - A * ((2 * g_b) * omega)) * dV) := by
          rw [← mul_assoc A _ dV, ← mul_assoc (m158_natF 3 * omega) _ dV,
              ← sub_mul, ← neg_mul, neg_sub]
      _ = -((omega * ((m158_natF 3 * (g_b + g) - 2 * g_b) * A + m158_natF 3 * (omega * omega))) * dV) := by
          have h_in2 :
              (m158_natF 3 * omega) * (A * (g_b + g) + omega * omega) - A * ((2 * g_b) * omega) =
                omega * ((m158_natF 3 * (g_b + g) - 2 * g_b) * A + m158_natF 3 * (omega * omega)) := by
            rw [mul_comm (m158_natF 3) omega, mul_assoc omega (m158_natF 3) _,
                mul_comm (2 * g_b) omega, ← mul_assoc A omega (2 * g_b),
                mul_comm A omega, mul_assoc omega A (2 * g_b), ← mul_sub,
                mul_add (m158_natF 3) (A * (g_b + g)) (omega * omega),
                ← mul_assoc (m158_natF 3) A (g_b + g), mul_comm (m158_natF 3) A,
                mul_assoc A (m158_natF 3) (g_b + g), mul_comm A (m158_natF 3 * (g_b + g)),
                mul_comm A (2 * g_b),
                add_comm ((m158_natF 3 * (g_b + g)) * A) (m158_natF 3 * (omega * omega)),
                sub_eq_add_neg (m158_natF 3 * (omega * omega) + (m158_natF 3 * (g_b + g)) * A) _,
                add_assoc (m158_natF 3 * (omega * omega)),
                ← sub_eq_add_neg ((m158_natF 3 * (g_b + g)) * A) ((2 * g_b) * A),
                ← sub_mul (m158_natF 3 * (g_b + g)) (2 * g_b) A,
                add_comm (m158_natF 3 * (omega * omega)) _]
          rw [h_in2]
      _ = (-(omega * dV)) * (A * A + m158_natF 3 * (omega * omega)) := by
          rw [h3gb_sub, neg_mul, mul_assoc omega _ dV,
              mul_comm (A * A + m158_natF 3 * (omega * omega)) dV,
              ← mul_assoc omega dV _]
  constructor
  · intro hKCL
    have hR1 : R1 = 0 := hKCL.1
    have hR2 : R2 = 0 := hKCL.2.1
    have hR3 : R3 = 0 := hKCL.2.2
    have hS0 : (R1 + R2) + R3 = 0 := by rw [hR1, hR2, hR3, add_zero, add_zero]
    rw [h_sum_R] at hS0
    have h_sum_u : (u1 + u2) + u3 = dV := by
      apply sub_eq_zero_iff.mp
      apply eq_of_mul_right_cancel hgb_ne
      rw [mul_comm _ g_b, hS0, zero_mul]
    have h_eq1 : A * u1 + omega * (u2 - u3) = (g_b + g) * dV := by
      have h1 := hR1
      rw [h_R1_mode, h_sum_u, add_comm (g * dV) (g_b * dV), ← add_mul g_b g dV] at h1
      exact sub_eq_zero_iff.mp h1
    have h_eq2 : A * (u2 - u3) - (m158_natF 3 * omega) * u1 = -(omega * dV) := by
      have h23 : R2 - R3 = 0 := by rw [hR2, hR3, sub_self]
      rw [h_diff23_mode, h_sum_u] at h23
      exact eq_neg_of_add_eq_zero (add_comm _ (omega * dV) ▸ h23)
    have hDu1 : D * u1 = N1 := by
      have hcomb : A * (A * u1 + omega * (u2 - u3)) -
                   omega * (A * (u2 - u3) - (m158_natF 3 * omega) * u1) = D * u1 := by
        have hD_def : D = A * A + m158_natF 3 * (omega * omega) := rfl
        rw [hD_def, mul_add A (A * u1) (omega * (u2 - u3)),
            mul_sub omega (A * (u2 - u3)) ((m158_natF 3 * omega) * u1),
            ← mul_assoc A A u1, ← mul_assoc A omega (u2 - u3),
            ← mul_assoc omega A (u2 - u3), mul_comm omega A,
            ← mul_assoc omega (m158_natF 3 * omega) u1]
        have hw3 : omega * (m158_natF 3 * omega) = m158_natF 3 * (omega * omega) := by
          rw [← mul_assoc omega (m158_natF 3) omega, mul_comm omega (m158_natF 3), mul_assoc]
        rw [hw3, sub_eq_add_neg (A * A * u1 + A * omega * (u2 - u3)) _,
            sub_eq_add_neg (A * omega * (u2 - u3)) (m158_natF 3 * (omega * omega) * u1),
            neg_add, neg_neg,
            ← add_assoc (A * A * u1 + A * omega * (u2 - u3)) (-(A * omega * (u2 - u3))) _,
            ← sub_eq_add_neg (A * A * u1 + A * omega * (u2 - u3)) (A * omega * (u2 - u3)),
            add_sub_cancel, ← add_mul]
      rw [← hcomb, h_eq1, h_eq2, mul_neg omega (omega * dV),
          sub_eq_add_neg (A * ((g_b + g) * dV)) (-(omega * (omega * dV))), neg_neg,
          ← mul_assoc A (g_b + g) dV, ← mul_assoc omega omega dV, ← add_mul]
      rfl
    have hu1 : u1 = N1 / D := (eq_div_iff_mul_eq hD_ne).mpr hDu1
    have hDd : D * (u2 - u3) = ((2 * g_b) * omega) * dV := by
      have hcomb2 : A * (A * (u2 - u3) - (m158_natF 3 * omega) * u1) +
                    (m158_natF 3 * omega) * (A * u1 + omega * (u2 - u3)) = D * (u2 - u3) := by
        have hD_def : D = A * A + m158_natF 3 * (omega * omega) := rfl
        rw [hD_def, mul_sub A (A * (u2 - u3)) ((m158_natF 3 * omega) * u1),
            mul_add (m158_natF 3 * omega) (A * u1) (omega * (u2 - u3)),
            ← mul_assoc A A (u2 - u3), ← mul_assoc A (m158_natF 3 * omega) u1,
            ← mul_assoc (m158_natF 3 * omega) A u1, mul_comm (m158_natF 3 * omega) A,
            ← mul_assoc (m158_natF 3 * omega) omega (u2 - u3),
            mul_assoc (m158_natF 3) omega omega,
            ← add_assoc (A * A * (u2 - u3) - (A * (m158_natF 3 * omega)) * u1) _ _,
            sub_add_cancel, ← add_mul]
      rw [← hcomb2, h_eq2, h_eq1]
      calc A * (-(omega * dV)) + (m158_natF 3 * omega) * ((g_b + g) * dV)
        _ = ((m158_natF 3 * (g_b + g) - A) * omega) * dV := by
            rw [mul_neg, add_comm (-(A * (omega * dV))) _, ← sub_eq_add_neg,
                ← mul_assoc A omega dV, ← mul_assoc (m158_natF 3 * omega) (g_b + g) dV,
                ← sub_mul, mul_comm (m158_natF 3) omega,
                mul_assoc omega (m158_natF 3) (g_b + g), mul_comm omega (m158_natF 3 * (g_b + g)),
                ← sub_mul (m158_natF 3 * (g_b + g)) A omega]
        _ = ((2 * g_b) * omega) * dV := by
            have h3_sub_A : m158_natF 3 * (g_b + g) - A = 2 * g_b := by
              rw [← hA_2gb, add_comm A (2 * g_b), add_sub_cancel]
            rw [h3_sub_A]
    have hd_val : u2 - u3 = (((2 * g_b) * omega) * dV) / D :=
      (eq_div_iff_mul_eq hD_ne).mpr hDd
    have h_u2_plus_u3 : u2 + u3 = (N2 + N3) / D := by
      apply (eq_div_iff_mul_eq hD_ne).mpr
      have h1 : u2 + u3 = dV - u1 := by
        rw [← h_sum_u, add_comm u1 u2, add_assoc u2 u1 u3, add_comm u1 u3,
            ← add_assoc u2 u3 u1, add_sub_cancel]
      rw [h1, hu1, mul_sub, mul_div_cancel_left N1 hD_ne]
      calc D * dV - N1
        _ = ((N1 + (N2 + N3)) - N1) := by rw [← add_assoc N1 N2 N3, h_N_sum]
        _ = N2 + N3 := by rw [add_comm N1 (N2 + N3), add_sub_cancel]
    have hu2 : u2 = N2 / D := by
      apply eq_of_mul_right_cancel two_ne_zero
      have h2u2 : u2 * 2 = (u2 + u3) + (u2 - u3) := by
        rw [mul_comm u2 2, m158_two_mul u2, sub_eq_add_neg u2 u3,
            add_add_add_comm u2 u3 u2 (-u3), add_neg_cancel, add_zero]
      have h2N2 : (N2 / D) * 2 = (N2 + N3) / D + (((2 * g_b) * omega) * dV) / D := by
        rw [← h_N_diff]
        apply eq_of_mul_right_cancel hD_ne
        rw [mul_assoc (N2 / D) 2 D, mul_comm (2 : F) D, ← mul_assoc (N2 / D) D 2,
            div_mul_cancel N2 hD_ne, add_mul, div_mul_cancel _ hD_ne, div_mul_cancel _ hD_ne,
            mul_comm N2 2, m158_two_mul N2, sub_eq_add_neg N2 N3,
            add_add_add_comm N2 N3 N2 (-N3), add_neg_cancel, add_zero]
      rw [h2u2, h2N2, h_u2_plus_u3, hd_val]
    have hu3 : u3 = N3 / D := by
      have hu3_sub : u3 = (u2 + u3) - u2 := by
        rw [add_comm u2 u3, add_sub_cancel]
      rw [hu3_sub, h_u2_plus_u3, hu2]
      apply (eq_div_iff_mul_eq hD_ne).mpr
      rw [mul_sub, mul_div_cancel_left (N2 + N3) hD_ne, mul_div_cancel_left N2 hD_ne,
          add_comm N2 N3, add_sub_cancel]
    have hu1_raw : v1 - V_C = N1 / D := hu1
    have hu2_raw : v2 - V_C = N2 / D := hu2
    have hu3_raw : v3 - V_C = N3 / D := hu3
    have hv1 : v1 = V_C + N1 / D := by
      calc v1
        _ = (v1 - V_C) + V_C := (sub_add_cancel v1 V_C).symm
        _ = V_C + N1 / D := by rw [hu1_raw, add_comm]
    have hv2 : v2 = V_C + N2 / D := by
      calc v2
        _ = (v2 - V_C) + V_C := (sub_add_cancel v2 V_C).symm
        _ = V_C + N2 / D := by rw [hu2_raw, add_comm]
    have hv3 : v3 = V_C + N3 / D := by
      calc v3
        _ = (v3 - V_C) + V_C := (sub_add_cancel v3 V_C).symm
        _ = V_C + N3 / D := by rw [hu3_raw, add_comm]
    exact ⟨hv1, hv2, hv3⟩
  · intro hSol
    have hu1 : u1 = N1 / D := by
      show v1 - V_C = N1 / D
      rw [hSol.1]
      unfold m158_steadyV1
      rw [add_comm V_C _, add_sub_cancel]
    have hu2 : u2 = N2 / D := by
      show v2 - V_C = N2 / D
      rw [hSol.2.1]
      unfold m158_steadyV2
      rw [add_comm V_C _, add_sub_cancel]
    have hu3 : u3 = N3 / D := by
      show v3 - V_C = N3 / D
      rw [hSol.2.2]
      unfold m158_steadyV3
      rw [add_comm V_C _, add_sub_cancel]
    have h_sum_u : (u1 + u2) + u3 = dV := by
      apply eq_of_mul_right_cancel hD_ne
      rw [hu1, hu2, hu3, add_mul, add_mul,
          div_mul_cancel N1 hD_ne, div_mul_cancel N2 hD_ne, div_mul_cancel N3 hD_ne,
          h_N_sum, mul_comm D dV]
    have h_diff_u : u2 - u3 = (((2 * g_b) * omega) * dV) / D := by
      apply (eq_div_iff_mul_eq hD_ne).mpr
      rw [hu2, hu3, mul_sub, mul_div_cancel_left N2 hD_ne, mul_div_cancel_left N3 hD_ne, h_N_diff]
    have hR1_0 : R1 = 0 := by
      rw [h_R1_mode, h_sum_u, add_comm (g * dV) (g_b * dV), ← add_mul g_b g dV,
          hu1, h_diff_u]
      apply sub_eq_zero_iff.mpr
      apply eq_of_mul_right_cancel hD_ne
      rw [add_mul, mul_assoc A (N1 / D) D, mul_assoc omega _ D,
          div_mul_cancel N1 hD_ne, div_mul_cancel _ hD_ne]
      exact h_N_eq1
    have hRsum_0 : (R1 + R2) + R3 = 0 := by
      rw [h_sum_R, h_sum_u, sub_self, mul_zero]
    have hR23_sum : R2 + R3 = 0 := by
      rw [hR1_0, zero_add] at hRsum_0
      exact hRsum_0
    have hR23_diff : R2 - R3 = 0 := by
      rw [h_diff23_mode, h_sum_u, hu1, h_diff_u]
      have h_lhs :
          A * ((((2 * g_b) * omega) * dV) / D) - (m158_natF 3 * omega) * (N1 / D) =
            -(omega * dV) := by
        apply eq_of_mul_right_cancel hD_ne
        rw [sub_mul, mul_assoc A _ D, mul_assoc (m158_natF 3 * omega) _ D,
            div_mul_cancel _ hD_ne, div_mul_cancel N1 hD_ne]
        exact h_N_eq2
      rw [h_lhs, neg_add_cancel]
    have hR2_0 : R2 = 0 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [zero_mul, mul_comm R2 2, m158_two_mul R2]
      calc R2 + R2
        _ = (R2 + R3) + (R2 - R3) := by
            rw [sub_eq_add_neg R2 R3, add_add_add_comm R2 R3 R2 (-R3), add_neg_cancel, add_zero]
        _ = 0 := by rw [hR23_sum, hR23_diff, add_zero]
    have hR3_0 : R3 = 0 := by
      rw [hR2_0, zero_add] at hR23_sum
      exact hR23_sum
    exact ⟨hR1_0, hR2_0, hR3_0⟩

/-- **Theorem 5 (`m158_onsager_transverse_symmetry_iff_zero_hall`)**:
    **Breaking Onsager Transverse Equilibrium (Exact Righi-Leduc Thermal-Hall Dichotomy)**:
    For `0 < g_b`, `0 ≤ g`, and `V_C < V_H`:
    (1) Exact transverse voltage/temperature split:
        `v_2 - v_3 = (((2 * g_b) * omega) * (V_H - V_C)) / m158_righiLeducDenom g_b g omega`,
    (2) Onsager transverse equilibrium (`v_2 = v_3`) holds **if and only if** `omega = 0`,
    (3) Strict chiral sign flip: `(0 < omega → v_3 < v_2) ∧ (omega < 0 → v_2 < v_3)`. -/
theorem m158_onsager_transverse_symmetry_iff_zero_hall
    {F : Type u} [OrderedField F] {g_b g V_H V_C : F}
    (hgb : (0 : F) < g_b) (hg : (0 : F) ≤ g) (hVH : V_C < V_H) (omega : F) :
    let v2 := m158_steadyV2 g_b g omega V_H V_C
    let v3 := m158_steadyV3 g_b g omega V_H V_C
    v2 - v3 = (((2 * g_b) * omega) * (V_H - V_C)) / m158_righiLeducDenom g_b g omega ∧
    (v2 = v3 ↔ omega = 0) ∧
    ((0 : F) < omega → v3 < v2) ∧
    (omega < 0 → v2 < v3) := by
  have hD_pos := m158_righi_denom_pos hgb hg omega
  have hD_ne : m158_righiLeducDenom g_b g omega ≠ 0 := ne_of_gt hD_pos
  have hdV_pos : (0 : F) < V_H - V_C := sub_pos_of_lt hVH
  have h_diff :
      m158_steadyV2 g_b g omega V_H V_C - m158_steadyV3 g_b g omega V_H V_C =
        (((2 * g_b) * omega) * (V_H - V_C)) / m158_righiLeducDenom g_b g omega := by
    unfold m158_steadyV2 m158_steadyV3
    let D := m158_righiLeducDenom g_b g omega
    let B := g * (g_b + m158_natF 3 * g) + sq omega
    let W := g_b * omega
    let dV := V_H - V_C
    show (V_C + ((B + W) * dV) / D) - (V_C + ((B - W) * dV) / D) =
         (((2 * g_b) * omega) * dV) / D
    have hVC : (V_C + ((B + W) * dV) / D) - (V_C + ((B - W) * dV) / D) =
               ((B + W) * dV) / D - ((B - W) * dV) / D := by
      rw [sub_eq_add_neg (V_C + ((B + W) * dV) / D) _, neg_add,
          add_add_add_comm V_C _ (-V_C) _, add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hVC]
    apply (eq_div_iff_mul_eq hD_ne).mpr
    rw [mul_sub, mul_div_cancel_left _ hD_ne, mul_div_cancel_left _ hD_ne, ← sub_mul]
    have hBW : (B + W) - (B - W) = (2 * g_b) * omega := by
      rw [sub_eq_add_neg (B + W) (B - W), sub_eq_add_neg B W, neg_add, neg_neg,
          add_add_add_comm B W (-B) W, add_neg_cancel, zero_add,
          ← m158_two_mul W, ← mul_assoc 2 g_b omega]
    rw [hBW]
  have h_iff : m158_steadyV2 g_b g omega V_H V_C = m158_steadyV3 g_b g omega V_H V_C ↔ omega = 0 := by
    constructor
    · intro heq
      have h0 : (((2 * g_b) * omega) * (V_H - V_C)) / m158_righiLeducDenom g_b g omega = 0 := by
        rw [← h_diff]
        exact sub_eq_zero_iff.mpr heq
      have h_num0 : (((2 * g_b) * omega) * (V_H - V_C)) = 0 := by
        calc (((2 * g_b) * omega) * (V_H - V_C))
          _ = ((((2 * g_b) * omega) * (V_H - V_C)) / m158_righiLeducDenom g_b g omega) *
                m158_righiLeducDenom g_b g omega := (div_mul_cancel _ hD_ne).symm
          _ = 0 := by rw [h0, zero_mul]
      have h_2gbw : (2 * g_b) * omega = 0 := by
        apply eq_of_mul_right_cancel (ne_of_gt hdV_pos)
        rw [h_num0, zero_mul]
      apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero (ne_of_gt hgb))
      rw [mul_comm omega (2 * g_b), h_2gbw, zero_mul]
    · intro hw0
      apply sub_eq_zero_iff.mp
      rw [h_diff, hw0, mul_zero, zero_mul, div_eq_mul_inv, zero_mul]
  have h_pos_w : (0 : F) < omega →
      m158_steadyV3 g_b g omega V_H V_C < m158_steadyV2 g_b g omega V_H V_C := by
    intro hw
    apply lt_of_sub_pos
    rw [h_diff]
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hgb) hw) hdV_pos)
      hD_pos
  have h_neg_w : omega < 0 →
      m158_steadyV2 g_b g omega V_H V_C < m158_steadyV3 g_b g omega V_H V_C := by
    intro hw
    apply lt_of_sub_pos
    rw [← neg_sub (m158_steadyV2 g_b g omega V_H V_C) (m158_steadyV3 g_b g omega V_H V_C), h_diff]
    apply neg_pos_of_neg
    apply (m158_div_lt_zero_iff_of_pos hD_pos).mpr
    exact m158_lt_zero_of_neg_mul_pos
      (m158_lt_zero_of_pos_mul_neg (OrderedField.mul_pos two_pos hgb) hw)
      hdV_pos
  exact ⟨h_diff, h_iff, h_pos_w, h_neg_w⟩

/-- **Theorem 6 (`m158_onsager_casimir_magnetic_reversal_reciprocity`)**:
    **Onsager-Casimir Magnetic-Field Reversal Symmetry (`ω ↦ -ω`)**:
    Reversing the magnetic field / Hall chirality `ω ↦ -ω` preserves the denominator and
    hot-port longitudinal potential `v_1(-ω) = v_1(ω)` while swapping the two transverse
    cold-port potentials (`v_2(-ω) = v_3(ω)` and `v_3(-ω) = v_2(ω)`). -/
theorem m158_onsager_casimir_magnetic_reversal_reciprocity
    {F : Type u} [OrderedField F] (g_b g omega V_H V_C : F) :
    m158_righiLeducDenom g_b g (-omega) = m158_righiLeducDenom g_b g omega ∧
    m158_steadyV1 g_b g (-omega) V_H V_C = m158_steadyV1 g_b g omega V_H V_C ∧
    m158_steadyV2 g_b g (-omega) V_H V_C = m158_steadyV3 g_b g omega V_H V_C ∧
    m158_steadyV3 g_b g (-omega) V_H V_C = m158_steadyV2 g_b g omega V_H V_C := by
  have hD : m158_righiLeducDenom g_b g (-omega) = m158_righiLeducDenom g_b g omega := by
    unfold m158_righiLeducDenom
    rw [m158_sq_neg]
  have hv1 : m158_steadyV1 g_b g (-omega) V_H V_C = m158_steadyV1 g_b g omega V_H V_C := by
    unfold m158_steadyV1
    rw [hD, m158_sq_neg]
  have hv2 : m158_steadyV2 g_b g (-omega) V_H V_C = m158_steadyV3 g_b g omega V_H V_C := by
    unfold m158_steadyV2 m158_steadyV3
    rw [hD, m158_sq_neg, mul_neg g_b omega, ← sub_eq_add_neg]
  have hv3 : m158_steadyV3 g_b g (-omega) V_H V_C = m158_steadyV2 g_b g omega V_H V_C := by
    unfold m158_steadyV2 m158_steadyV3
    rw [hD, m158_sq_neg, mul_neg g_b omega, sub_eq_add_neg _ (-(g_b * omega)), neg_neg]
  exact ⟨hD, hv1, hv2, hv3⟩

/-- **Theorem 7 (`m158_three_port_chiral_circulator_nonreciprocal_routing`)**:
    **3-Port Chiral Circulator Non-Reciprocity (`T_21 ≠ T_12`) & Ideal Matched Isolation**:
    (1) `T_21 - T_12 = (2 * g_b * ω) / D`, so `T_21 = T_12 ↔ ω = 0` for `0 < g_b, 0 ≤ g`;
    (2) At the ideal matched circulator operating point (`g = 0, ω = g_b > 0`),
        `T_21 = 1 / 2`, `T_12 = 0` (100% reverse & Port-3 isolation!), input Port 1 is
        impedance-matched (`v_1 = V_in / 2`), and 100% of maximum available source power
        `(g_b * sq V_in) / 4` is delivered to Port 2 (`g_b * sq v_2`) while Port 3 receives `0`! -/
theorem m158_three_port_chiral_circulator_nonreciprocal_routing
    {F : Type u} [OrderedField F] {g_b g : F}
    (hgb : (0 : F) < g_b) (hg : (0 : F) ≤ g) (omega V_in : F) :
    m158_portTransfer21 g_b g omega - m158_portTransfer12 g_b g omega =
      ((2 * g_b) * omega) / m158_righiLeducDenom g_b g omega ∧
    (m158_portTransfer21 g_b g omega = m158_portTransfer12 g_b g omega ↔ omega = 0) ∧
    (m158_portTransfer21 g_b 0 g_b = (1 : F) / 2 ∧
     m158_portTransfer12 g_b 0 g_b = 0 ∧
     m158_steadyV1 g_b 0 g_b V_in 0 = V_in / 2 ∧
     m158_steadyV2 g_b 0 g_b V_in 0 = V_in / 2 ∧
     m158_steadyV3 g_b 0 g_b V_in 0 = 0 ∧
     g_b * sq (m158_steadyV2 g_b 0 g_b V_in 0) = (g_b * sq V_in) / 4 ∧
     g_b * sq (m158_steadyV3 g_b 0 g_b V_in 0) = 0) := by
  have hD_pos := m158_righi_denom_pos hgb hg omega
  have hD_ne : m158_righiLeducDenom g_b g omega ≠ 0 := ne_of_gt hD_pos
  have h_diff :
      m158_portTransfer21 g_b g omega - m158_portTransfer12 g_b g omega =
        ((2 * g_b) * omega) / m158_righiLeducDenom g_b g omega := by
    unfold m158_portTransfer21 m158_portTransfer12
    apply (eq_div_iff_mul_eq hD_ne).mpr
    rw [mul_sub, mul_div_cancel_left _ hD_ne, mul_div_cancel_left _ hD_ne]
    let B := g * (g_b + m158_natF 3 * g) + sq omega
    let W := g_b * omega
    show (B + W) - (B - W) = (2 * g_b) * omega
    rw [sub_eq_add_neg (B + W) (B - W), sub_eq_add_neg B W, neg_add, neg_neg,
        add_add_add_comm B W (-B) W, add_neg_cancel, zero_add,
        ← m158_two_mul W, ← mul_assoc 2 g_b omega]
  have h_iff :
      m158_portTransfer21 g_b g omega = m158_portTransfer12 g_b g omega ↔ omega = 0 := by
    constructor
    · intro heq
      have h0 : ((2 * g_b) * omega) / m158_righiLeducDenom g_b g omega = 0 := by
        rw [← h_diff]
        exact sub_eq_zero_iff.mpr heq
      have h_num0 : (2 * g_b) * omega = 0 := by
        calc (2 * g_b) * omega
          _ = (((2 * g_b) * omega) / m158_righiLeducDenom g_b g omega) *
                m158_righiLeducDenom g_b g omega := (div_mul_cancel _ hD_ne).symm
          _ = 0 := by rw [h0, zero_mul]
      apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero (ne_of_gt hgb))
      rw [mul_comm omega (2 * g_b), h_num0, zero_mul]
    · intro hw0
      apply sub_eq_zero_iff.mp
      rw [h_diff, hw0, mul_zero, div_eq_mul_inv, zero_mul]
  have hsq_gb_pos : (0 : F) < sq g_b := sq_pos_of_ne_zero (ne_of_gt hgb)
  have hD_circ : m158_righiLeducDenom g_b 0 g_b = 4 * sq g_b := by
    unfold m158_righiLeducDenom
    rw [mul_zero, add_zero, m158_three_eq, add_mul (2 : F) 1 (sq g_b), one_mul,
        add_comm (sq g_b) (2 * sq g_b + sq g_b), add_assoc (2 * sq g_b) (sq g_b) (sq g_b),
        ← m158_two_mul (sq g_b), ← add_mul (2 : F) 2 (sq g_b)]
    rfl
  have h4sq_ne : (4 : F) * sq g_b ≠ 0 := mul_ne_zero four_ne_zero (ne_of_gt hsq_gb_pos)
  have hT21_half : m158_portTransfer21 g_b 0 g_b = (1 : F) / 2 := by
    unfold m158_portTransfer21
    rw [hD_circ, zero_mul, zero_add]
    show (sq g_b + sq g_b) / (4 * sq g_b) = (1 : F) / 2
    apply Eq.symm
    apply (eq_div_iff_mul_eq h4sq_ne).mpr
    rw [← m158_two_mul (sq g_b), ← m158_two_times_two,
        mul_assoc (2 : F) 2 (sq g_b),
        mul_assoc (2 : F) (2 * sq g_b) ((1 : F) / 2),
        mul_comm (2 * sq g_b) ((1 : F) / 2),
        ← mul_assoc (2 : F) ((1 : F) / 2) (2 * sq g_b),
        mul_div_cancel_left (1 : F) two_ne_zero, one_mul]
  have hT12_zero : m158_portTransfer12 g_b 0 g_b = 0 := by
    unfold m158_portTransfer12
    rw [zero_mul, zero_add]
    show (sq g_b - sq g_b) / m158_righiLeducDenom g_b 0 g_b = 0
    rw [sub_self, div_eq_mul_inv, zero_mul]
  have hv1_half : m158_steadyV1 g_b 0 g_b V_in 0 = V_in / 2 := by
    unfold m158_steadyV1
    rw [zero_add, sub_zero, hD_circ, mul_zero, add_zero]
    show ((sq g_b + sq g_b) * V_in) / (4 * sq g_b) = V_in / 2
    apply Eq.symm
    apply (eq_div_iff_mul_eq h4sq_ne).mpr
    rw [← m158_two_mul (sq g_b), ← m158_two_times_two, mul_assoc (2 : F) 2 (sq g_b),
        mul_assoc (2 : F) (2 * sq g_b) (V_in / 2),
        mul_comm (2 * sq g_b) (V_in / 2),
        ← mul_assoc (2 : F) (V_in / 2) (2 * sq g_b),
        mul_div_cancel_left V_in two_ne_zero, mul_comm V_in (2 * sq g_b)]
  have hv2_half : m158_steadyV2 g_b 0 g_b V_in 0 = V_in / 2 := by
    unfold m158_steadyV2
    rw [zero_add, sub_zero, hD_circ, zero_mul, zero_add]
    show ((sq g_b + sq g_b) * V_in) / (4 * sq g_b) = V_in / 2
    apply Eq.symm
    apply (eq_div_iff_mul_eq h4sq_ne).mpr
    rw [← m158_two_mul (sq g_b), ← m158_two_times_two, mul_assoc (2 : F) 2 (sq g_b),
        mul_assoc (2 : F) (2 * sq g_b) (V_in / 2),
        mul_comm (2 * sq g_b) (V_in / 2),
        ← mul_assoc (2 : F) (V_in / 2) (2 * sq g_b),
        mul_div_cancel_left V_in two_ne_zero, mul_comm V_in (2 * sq g_b)]
  have hv3_zero : m158_steadyV3 g_b 0 g_b V_in 0 = 0 := by
    unfold m158_steadyV3
    rw [zero_add, sub_zero, zero_mul, zero_add]
    show ((sq g_b - sq g_b) * V_in) / m158_righiLeducDenom g_b 0 g_b = 0
    rw [sub_self, zero_mul, div_eq_mul_inv, zero_mul]
  have hP2 : g_b * sq (m158_steadyV2 g_b 0 g_b V_in 0) = (g_b * sq V_in) / 4 := by
    rw [hv2_half]
    apply (eq_div_iff_mul_eq four_ne_zero).mpr
    unfold sq
    calc (4 : F) * (g_b * ((V_in / 2) * (V_in / 2)))
      _ = g_b * (((V_in / 2) * 2) * ((V_in / 2) * 2)) := by
          rw [← m158_two_times_two, ← mul_assoc (2 * 2) g_b _, mul_comm (2 * 2) g_b,
              mul_assoc g_b (2 * 2) _, mul_mul_mul_comm (2 : F) 2 (V_in / 2) (V_in / 2),
              mul_comm (2 : F) (V_in / 2)]
      _ = g_b * (V_in * V_in) := by rw [div_mul_cancel V_in two_ne_zero]
  have hP3 : g_b * sq (m158_steadyV3 g_b 0 g_b V_in 0) = 0 := by
    rw [hv3_zero]
    unfold sq
    rw [mul_zero, mul_zero]
  exact ⟨h_diff, h_iff, ⟨hT21_half, hT12_zero, hv1_half, hv2_half, hv3_zero, hP2, hP3⟩⟩

/-- **Theorem 8 (`m158_grounded_hall_rc_midpoint_step_unique_solution`)**:
    **Exact Crank-Nicolson Midpoint Step for 2-Node Grounded Hall-RC**:
    For `0 ≤ alpha` and arbitrary `beta`, `0 < m158_hallRCDenom alpha beta`, and `(v1', v2')`
    satisfies the discrete-gradient midpoint KCL equations
    `(v1' - v1) = -(2 * alpha) * ((v1' + v1) / 2) + (2 * beta) * ((v2' + v2) / 2)` and
    `(v2' - v2) = -(2 * alpha) * ((v2' + v2) / 2) - (2 * beta) * ((v1' + v1) / 2)`
    **if and only if** `v1' = (m158_hallRCStep alpha beta ⟨v1, v2⟩).v1` and
    `v2' = (m158_hallRCStep alpha beta ⟨v1, v2⟩).v2`. -/
theorem m158_grounded_hall_rc_midpoint_step_unique_solution
    {F : Type u} [OrderedField F] {alpha : F}
    (ha : (0 : F) ≤ alpha) (beta v1 v2 v1' v2' : F) :
    (0 : F) < m158_hallRCDenom alpha beta ∧
    (((v1' - v1 = (-(2 * alpha)) * ((v1' + v1) / 2) + (2 * beta) * ((v2' + v2) / 2)) ∧
      (v2' - v2 = (-(2 * alpha)) * ((v2' + v2) / 2) - (2 * beta) * ((v1' + v1) / 2))) ↔
     (v1' = (m158_hallRCStep alpha beta { v1 := v1, v2 := v2 }).v1 ∧
      v2' = (m158_hallRCStep alpha beta { v1 := v1, v2 := v2 }).v2)) := by
  have hD_pos := m158_hall_rc_denom_pos ha beta
  have hD_ne : sq (1 + alpha) + sq beta ≠ 0 := ne_of_gt hD_pos
  refine ⟨hD_pos, ?_⟩
  have h_half : ∀ k x : F, (2 * k) * (x / 2) = k * x := by
    intro k x
    rw [mul_comm (2 : F) k, mul_assoc k 2 (x / 2), mul_div_cancel_left x two_ne_zero]
  have h_eq1_iff :
      (v1' - v1 = (-(2 * alpha)) * ((v1' + v1) / 2) + (2 * beta) * ((v2' + v2) / 2)) ↔
      ((1 + alpha) * v1' - beta * v2' = (1 - alpha) * v1 + beta * v2) := by
    rw [neg_mul (2 * alpha) ((v1' + v1) / 2), h_half alpha (v1' + v1), h_half beta (v2' + v2)]
    have h_diff_id :
        ((1 + alpha) * v1' - beta * v2') - ((1 - alpha) * v1 + beta * v2) =
          (v1' - v1) - ((-(alpha * (v1' + v1))) + beta * (v2' + v2)) := by
      calc ((1 + alpha) * v1' - beta * v2') - ((1 - alpha) * v1 + beta * v2)
        _ = ((1 + alpha) * v1' - (1 - alpha) * v1) - (beta * v2' + beta * v2) := by
            rw [sub_eq_add_neg ((1 + alpha) * v1' - beta * v2') _,
                sub_eq_add_neg ((1 + alpha) * v1') (beta * v2'),
                neg_add ((1 - alpha) * v1) (beta * v2),
                add_add_add_comm ((1 + alpha) * v1') (-(beta * v2'))
                                 (-((1 - alpha) * v1)) (-(beta * v2)),
                ← neg_add (beta * v2') (beta * v2),
                ← sub_eq_add_neg ((1 + alpha) * v1') ((1 - alpha) * v1),
                ← sub_eq_add_neg]
        _ = ((v1' - v1) + (alpha * v1' + alpha * v1)) - (beta * v2' + beta * v2) := by
            have h_part : (1 + alpha) * v1' - (1 - alpha) * v1 =
                          (v1' - v1) + (alpha * v1' + alpha * v1) := by
              rw [add_mul (1 : F) alpha v1', sub_mul (1 : F) alpha v1, one_mul, one_mul,
                  sub_eq_add_neg (v1' + alpha * v1') (v1 - alpha * v1),
                  sub_eq_add_neg v1 (alpha * v1), neg_add, neg_neg,
                  add_add_add_comm v1' (alpha * v1') (-v1) (alpha * v1),
                  ← sub_eq_add_neg v1' v1]
            rw [h_part]
        _ = (v1' - v1) - ((-(alpha * (v1' + v1))) + beta * (v2' + v2)) := by
            rw [← mul_add alpha v1' v1, ← mul_add beta v2' v2,
                sub_eq_add_neg ((v1' - v1) + alpha * (v1' + v1)) (beta * (v2' + v2)),
                add_assoc (v1' - v1) (alpha * (v1' + v1)) (-(beta * (v2' + v2))),
                ← neg_neg (alpha * (v1' + v1)),
                neg_neg (-(alpha * (v1' + v1))),
                ← neg_add (-(alpha * (v1' + v1))) (beta * (v2' + v2)),
                ← sub_eq_add_neg]
    constructor
    · intro h
      have h0 := sub_eq_zero_iff.mpr h
      rw [← h_diff_id] at h0
      exact sub_eq_zero_iff.mp h0
    · intro h
      have h0 := sub_eq_zero_iff.mpr h
      rw [h_diff_id] at h0
      exact sub_eq_zero_iff.mp h0
  have h_eq2_iff :
      (v2' - v2 = (-(2 * alpha)) * ((v2' + v2) / 2) - (2 * beta) * ((v1' + v1) / 2)) ↔
      (beta * v1' + (1 + alpha) * v2' = (-beta) * v1 + (1 - alpha) * v2) := by
    rw [neg_mul (2 * alpha) ((v2' + v2) / 2), h_half alpha (v2' + v2), h_half beta (v1' + v1)]
    have h_diff_id2 :
        (beta * v1' + (1 + alpha) * v2') - ((-beta) * v1 + (1 - alpha) * v2) =
          (v2' - v2) - ((-(alpha * (v2' + v2))) - beta * (v1' + v1)) := by
      calc (beta * v1' + (1 + alpha) * v2') - ((-beta) * v1 + (1 - alpha) * v2)
        _ = ((1 + alpha) * v2' - (1 - alpha) * v2) + (beta * v1' - (-beta) * v1) := by
            rw [sub_eq_add_neg (beta * v1' + (1 + alpha) * v2') _,
                neg_add ((-beta) * v1) ((1 - alpha) * v2),
                add_comm (beta * v1') ((1 + alpha) * v2'),
                add_comm (-((-beta) * v1)) (-((1 - alpha) * v2)),
                add_add_add_comm ((1 + alpha) * v2') (beta * v1')
                                 (-((1 - alpha) * v2)) (-((-beta) * v1)),
                ← sub_eq_add_neg, ← sub_eq_add_neg]
        _ = ((v2' - v2) + alpha * (v2' + v2)) + beta * (v1' + v1) := by
            have h_part2 : (1 + alpha) * v2' - (1 - alpha) * v2 =
                           (v2' - v2) + alpha * (v2' + v2) := by
              rw [add_mul (1 : F) alpha v2', sub_mul (1 : F) alpha v2, one_mul, one_mul,
                  sub_eq_add_neg (v2' + alpha * v2') (v2 - alpha * v2),
                  sub_eq_add_neg v2 (alpha * v2), neg_add, neg_neg,
                  add_add_add_comm v2' (alpha * v2') (-v2) (alpha * v2),
                  ← sub_eq_add_neg v2' v2, ← mul_add alpha v2' v2]
            have h_partb : beta * v1' - (-beta) * v1 = beta * (v1' + v1) := by
              rw [neg_mul beta v1, sub_eq_add_neg (beta * v1') (-(beta * v1)),
                  neg_neg, ← mul_add beta v1' v1]
            rw [h_part2, h_partb]
        _ = (v2' - v2) - ((-(alpha * (v2' + v2))) - beta * (v1' + v1)) := by
            rw [sub_eq_add_neg (-(alpha * (v2' + v2))) (beta * (v1' + v1)),
                sub_eq_add_neg (v2' - v2) _,
                neg_add, neg_neg, neg_neg,
                ← add_assoc (v2' - v2) (alpha * (v2' + v2)) (beta * (v1' + v1))]
    constructor
    · intro h
      have h0 := sub_eq_zero_iff.mpr h
      rw [← h_diff_id2] at h0
      exact sub_eq_zero_iff.mp h0
    · intro h
      have h0 := sub_eq_zero_iff.mpr h
      rw [h_diff_id2] at h0
      exact sub_eq_zero_iff.mp h0
  have h_num1 :
      (1 + alpha) * ((1 - alpha) * v1 + beta * v2) +
        beta * ((-beta) * v1 + (1 - alpha) * v2) =
      ((1 - sq alpha) - sq beta) * v1 + (2 * beta) * v2 := by
    rw [mul_add, mul_add,
        ← mul_assoc (1 + alpha) (1 - alpha) v1, m158_sq_sub_sq 1 alpha,
        ← mul_assoc (1 + alpha) beta v2, ← mul_assoc beta (-beta) v1,
        mul_neg beta beta, neg_mul (beta * beta) v1,
        ← mul_assoc beta (1 - alpha) v2, mul_comm beta (1 - alpha),
        add_add_add_comm _ _ (-( (beta * beta) * v1)) _,
        ← sub_eq_add_neg _ ((beta * beta) * v1), ← sub_mul,
        ← add_mul ((1 + alpha) * beta) ((1 - alpha) * beta) v2,
        ← add_mul (1 + alpha) (1 - alpha) beta]
    have h11 : (1 + alpha) + (1 - alpha) = 2 := by
      rw [sub_eq_add_neg (1 : F) alpha, add_add_add_comm 1 alpha 1 (-alpha),
          add_neg_cancel, add_zero]
      rfl
    have hsq1 : sq (1 : F) = 1 := one_mul 1
    rw [h11, hsq1]
    rfl
  have h_num2 :
      (1 + alpha) * ((-beta) * v1 + (1 - alpha) * v2) -
        beta * ((1 - alpha) * v1 + beta * v2) =
      (-(2 * beta)) * v1 + ((1 - sq alpha) - sq beta) * v2 := by
    rw [mul_add, mul_add,
        ← mul_assoc (1 + alpha) (-beta) v1, mul_neg (1 + alpha) beta,
        ← mul_assoc (1 + alpha) (1 - alpha) v2, m158_sq_sub_sq 1 alpha,
        ← mul_assoc beta (1 - alpha) v1, mul_comm beta (1 - alpha),
        ← mul_assoc beta beta v2,
        sub_eq_add_neg _ (((1 - alpha) * beta) * v1 + (beta * beta) * v2),
        neg_add,
        add_add_add_comm (-( (1 + alpha) * beta) * v1) _ (-(((1 - alpha) * beta) * v1)) _,
        neg_mul ((1 + alpha) * beta) v1,
        ← neg_add (((1 + alpha) * beta) * v1) (((1 - alpha) * beta) * v1),
        ← add_mul ((1 + alpha) * beta) ((1 - alpha) * beta) v1,
        ← add_mul (1 + alpha) (1 - alpha) beta,
        ← neg_mul (((1 + alpha) + (1 - alpha)) * beta) v1,
        ← sub_eq_add_neg _ ((beta * beta) * v2), ← sub_mul]
    have h11 : (1 + alpha) + (1 - alpha) = 2 := by
      rw [sub_eq_add_neg (1 : F) alpha, add_add_add_comm 1 alpha 1 (-alpha),
          add_neg_cancel, add_zero]
      rfl
    have hsq1 : sq (1 : F) = 1 := one_mul 1
    rw [h11, hsq1]
    rfl
  have h_orth := m158_solve_2x2_orth (x := v1') (y := v2')
    (r1 := (1 - alpha) * v1 + beta * v2) (r2 := (-beta) * v1 + (1 - alpha) * v2) hD_ne
  constructor
  · intro h_lhs
    have h_lin : (1 + alpha) * v1' - beta * v2' = (1 - alpha) * v1 + beta * v2 ∧
                 beta * v1' + (1 + alpha) * v2' = (-beta) * v1 + (1 - alpha) * v2 :=
      ⟨h_eq1_iff.mp h_lhs.1, h_eq2_iff.mp h_lhs.2⟩
    have h_sol := h_orth.mp h_lin
    unfold m158_hallRCStep m158_hallRCDenom
    rw [← h_num1, ← h_num2]
    exact h_sol
  · intro h_rhs
    unfold m158_hallRCStep m158_hallRCDenom at h_rhs
    rw [← h_num1, ← h_num2] at h_rhs
    have h_lin := h_orth.mpr h_rhs
    exact ⟨h_eq1_iff.mpr h_lin.1, h_eq2_iff.mpr h_lin.2⟩

/-- **Theorem 9 (`m158_grounded_hall_rc_exact_energy_passivity`)**:
    **Exact Midpoint Electrostatic Energy Passivity & Symplectic Lossless Conservation**:
    Across ANY step `s' = m158_hallRCStep alpha beta s` (`0 ≤ alpha`):
    (1) `(sq s'.v1 + sq s'.v2) - (sq s.v1 + sq s.v2) = -(4 * alpha) * (sq ((s'.v1 + s.v1) / 2) + sq ((s'.v2 + s.v2) / 2))`,
    (2) `m158_hallRCEnergy2 s' ≤ m158_hallRCEnergy2 s` (100% passive for arbitrary `beta`),
    (3) When `alpha = 0` (`g = 0`), `m158_hallRCEnergy2 s' = m158_hallRCEnergy2 s`! -/
theorem m158_grounded_hall_rc_exact_energy_passivity
    {F : Type u} [OrderedField F] {alpha : F}
    (ha : (0 : F) ≤ alpha) (beta : F) (s : m158_HallRC2State F) :
    let s' := m158_hallRCStep alpha beta s
    m158_hallRCEnergy2 s' - m158_hallRCEnergy2 s =
      (-(4 * alpha)) * (sq ((s'.v1 + s.v1) / 2) + sq ((s'.v2 + s.v2) / 2)) ∧
    m158_hallRCEnergy2 s' ≤ m158_hallRCEnergy2 s ∧
    (alpha = 0 → m158_hallRCEnergy2 s' = m158_hallRCEnergy2 s) := by
  let s' := m158_hallRCStep alpha beta s
  have h_mid := ((m158_grounded_hall_rc_midpoint_step_unique_solution
    ha beta s.v1 s.v2 s'.v1 s'.v2).2).mpr ⟨rfl, rfl⟩
  let m1 := (s'.v1 + s.v1) / 2
  let m2 := (s'.v2 + s.v2) / 2
  have h_sq_diff : ∀ a b : F, sq a - sq b = (2 * ((a + b) / 2)) * (a - b) := by
    intro a b
    rw [mul_comm (2 : F) ((a + b) / 2), div_mul_cancel (a + b) two_ne_zero]
    exact (m158_sq_sub_sq a b).symm
  have h_ebal :
      m158_hallRCEnergy2 s' - m158_hallRCEnergy2 s =
        (-(4 * alpha)) * (sq m1 + sq m2) := by
    unfold m158_hallRCEnergy2
    calc (sq s'.v1 + sq s'.v2) - (sq s.v1 + sq s.v2)
      _ = (sq s'.v1 - sq s.v1) + (sq s'.v2 - sq s.v2) := by
          rw [sub_add_sub_comm (sq s'.v1) (sq s.v1) (sq s'.v2) (sq s.v2)]
      _ = (2 * m1) * (s'.v1 - s.v1) + (2 * m2) * (s'.v2 - s.v2) := by
          rw [h_sq_diff s'.v1 s.v1, h_sq_diff s'.v2 s.v2]
      _ = (2 * m1) * ((-(2 * alpha)) * m1 + (2 * beta) * m2) +
          (2 * m2) * ((-(2 * alpha)) * m2 - (2 * beta) * m1) := by
          rw [h_mid.1, h_mid.2]
      _ = (-(4 * alpha)) * (sq m1 + sq m2) := by
          have hp1 : (2 * m1) * ((-(2 * alpha)) * m1) = (-(4 * alpha)) * sq m1 := by
            unfold sq
            rw [neg_mul (2 * alpha) m1, mul_neg (2 * m1) ((2 * alpha) * m1),
                neg_mul (4 * alpha) (m1 * m1),
                mul_mul_mul_comm 2 m1 (2 * alpha) m1, ← mul_assoc 2 2 alpha, m158_two_times_two]
          have hp2 : (2 * m2) * ((-(2 * alpha)) * m2) = (-(4 * alpha)) * sq m2 := by
            unfold sq
            rw [neg_mul (2 * alpha) m2, mul_neg (2 * m2) ((2 * alpha) * m2),
                neg_mul (4 * alpha) (m2 * m2),
                mul_mul_mul_comm 2 m2 (2 * alpha) m2, ← mul_assoc 2 2 alpha, m158_two_times_two]
          have hcross : (2 * m1) * ((2 * beta) * m2) = (2 * m2) * ((2 * beta) * m1) := by
            rw [mul_mul_mul_comm 2 m1 (2 * beta) m2, mul_mul_mul_comm 2 m2 (2 * beta) m1,
                mul_comm m1 m2]
          rw [mul_add (2 * m1), mul_sub (2 * m2), hp1, hp2, hcross,
              sub_eq_add_neg (((-(4 * alpha)) * sq m2)) _,
              add_add_add_comm (((-(4 * alpha)) * sq m1)) _ (((-(4 * alpha)) * sq m2)) _,
              add_neg_cancel, add_zero, ← mul_add]
  have h_le : m158_hallRCEnergy2 s' ≤ m158_hallRCEnergy2 s := by
    apply hyst_sub_nonneg_iff.mp
    rw [← neg_sub (m158_hallRCEnergy2 s') (m158_hallRCEnergy2 s), h_ebal,
        neg_mul (4 * alpha), neg_neg]
    exact mul_nonneg (mul_nonneg (le_of_lt four_pos) ha)
      (add_nonneg (sq_nonneg m1) (sq_nonneg m2))
  refine ⟨h_ebal, h_le, ?_⟩
  intro ha0
  apply sub_eq_zero_iff.mp
  rw [h_ebal, ha0, mul_zero, neg_zero, zero_mul]

/-- **Theorem 10 (`m158_grounded_hall_rc_breaks_positivity_and_monotonicity_iff`)**:
    **Necessary & Sufficient Grounded-Capacitor Positivity & Sign-Flip Breaking**:
    Starting from strictly non-negative grounded capacitor voltages `(v_1, v_2) = (V_0, 0)`
    (`0 < V_0`, both capacitors referenced directly to `0 V` ground, `0 ≤ alpha`, ZERO inductors!):
    (1) `v_1' = (((1 - sq alpha) - sq beta) / (sq (1 + alpha) + sq beta)) * V_0` and
        `v_2' = ((-(2 * beta)) / (sq (1 + alpha) + sq beta)) * V_0`;
    (2) **Grounded Node-2 Below-Ground Negativity**: `v_2' < 0 ↔ (0 : F) < beta`
        (and `v_2' ≠ 0 ↔ beta ≠ 0`);
    (3) **Driven Grounded Node-1 Sign Flip**: `v_1' < 0 ↔ (1 : F) < sq alpha + sq beta`! -/
theorem m158_grounded_hall_rc_breaks_positivity_and_monotonicity_iff
    {F : Type u} [OrderedField F] {alpha V0 : F}
    (ha : (0 : F) ≤ alpha) (hV0 : (0 : F) < V0) (beta : F) :
    let s' := m158_hallRCStep alpha beta { v1 := V0, v2 := 0 }
    let D := sq (1 + alpha) + sq beta
    s'.v1 = (((1 - sq alpha) - sq beta) / D) * V0 ∧
    s'.v2 = ((-(2 * beta)) / D) * V0 ∧
    (s'.v2 < 0 ↔ (0 : F) < beta) ∧
    (s'.v2 ≠ 0 ↔ beta ≠ 0) ∧
    (s'.v1 < 0 ↔ (1 : F) < sq alpha + sq beta) := by
  let s' := m158_hallRCStep alpha beta { v1 := V0, v2 := 0 }
  let D := sq (1 + alpha) + sq beta
  have hD_pos : (0 : F) < D := m158_hall_rc_denom_pos ha beta
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hv1 : s'.v1 = (((1 - sq alpha) - sq beta) / D) * V0 := by
    show ((((1 - sq alpha) - sq beta) * V0 + (2 * beta) * 0) / D) =
         (((1 - sq alpha) - sq beta) / D) * V0
    rw [mul_zero, add_zero, div_eq_mul_inv, div_eq_mul_inv,
        mul_assoc ((1 - sq alpha) - sq beta) V0 (inv D),
        mul_comm V0 (inv D), ← mul_assoc]
  have hv2 : s'.v2 = ((-(2 * beta)) / D) * V0 := by
    show (((-(2 * beta)) * V0 + ((1 - sq alpha) - sq beta) * 0) / D) =
         ((-(2 * beta)) / D) * V0
    rw [mul_zero, add_zero, div_eq_mul_inv, div_eq_mul_inv,
        mul_assoc (-(2 * beta)) V0 (inv D),
        mul_comm V0 (inv D), ← mul_assoc]
  have hv2_lt : s'.v2 < 0 ↔ (0 : F) < beta := by
    rw [hv2]
    have h_step1 := m158_mul_pos_right_lt_zero_iff (a := (-(2 * beta)) / D) hV0
    have h_step2 := m158_div_lt_zero_iff_of_pos (a := -(2 * beta)) hD_pos
    have h_step3 := m158_neg_lt_zero_iff (2 * beta)
    have h_step4 : (0 : F) < 2 * beta ↔ (0 : F) < beta := by
      constructor
      · intro h2b
        have hm := mul_lt_mul_of_pos_left h2b (inv_pos two_pos)
        rw [mul_zero, ← mul_assoc (inv 2) 2 beta, inv_mul_cancel two_ne_zero, one_mul] at hm
        exact hm
      · intro hb
        exact OrderedField.mul_pos two_pos hb
    exact h_step1.trans (h_step2.trans (h_step3.trans h_step4))
  have hv2_ne : s'.v2 ≠ 0 ↔ beta ≠ 0 := by
    rw [hv2]
    constructor
    · intro hne hb0
      apply hne
      rw [hb0, mul_zero, neg_zero, div_eq_mul_inv, zero_mul, zero_mul]
    · intro hb_ne
      have hn_ne : -(2 * beta) ≠ 0 := by
        intro h0
        exact mul_ne_zero two_ne_zero hb_ne (eq_zero_of_neg_eq_zero h0)
      have hdiv_ne : (-(2 * beta)) / D ≠ 0 := by
        intro h0
        apply hn_ne
        calc -(2 * beta)
          _ = ((-(2 * beta)) / D) * D := (div_mul_cancel _ hD_ne).symm
          _ = 0 := by rw [h0, zero_mul]
      exact mul_ne_zero hdiv_ne (ne_of_gt hV0)
  have hv1_lt : s'.v1 < 0 ↔ (1 : F) < sq alpha + sq beta := by
    rw [hv1]
    have h_sub_rewrite : (1 - sq alpha) - sq beta = 1 - (sq alpha + sq beta) := by
      rw [sub_eq_add_neg (1 - sq alpha) (sq beta), sub_eq_add_neg 1 (sq alpha),
          add_assoc 1 (-(sq alpha)) (-(sq beta)), ← neg_add, ← sub_eq_add_neg]
    rw [h_sub_rewrite]
    have h_s1 := m158_mul_pos_right_lt_zero_iff (a := (1 - (sq alpha + sq beta)) / D) hV0
    have h_s2 := m158_div_lt_zero_iff_of_pos (a := 1 - (sq alpha + sq beta)) hD_pos
    have h_s3 : (1 : F) - (sq alpha + sq beta) < 0 ↔ (1 : F) < sq alpha + sq beta := by
      constructor
      · intro hneg
        have hpos := neg_pos_of_neg hneg
        rw [neg_sub] at hpos
        exact lt_of_sub_pos hpos
      · intro hgt
        have hpos := sub_pos_of_lt hgt
        have h1 := OrderedField.add_lt_add_left hpos (1 - (sq alpha + sq beta))
        rw [add_zero, sub_add_sub_cancel, sub_self] at h1
        exact h1
    exact h_s1.trans (h_s2.trans h_s3)
  exact ⟨hv1, hv2, hv2_lt, hv2_ne, hv1_lt⟩

/-- **Theorem 11 (`m158_dissipative_grounded_hall_rc_underdamped_rebound_oscillation`)**:
    **Strictly Dissipative (`α = 1 > 0, β = 2`) Underdamped Rebound Oscillation**:
    Even when shunt dissipation is strictly positive (`α = 1`), starting from `(V_0, 0)` (`V_0 > 0`):
    - Step 1 drops BOTH grounded nodes strictly negative: `v_1^{(1)} = -V_0 / 2 < 0`, `v_2^{(1)} = -V_0 / 2 < 0`,
    - Step 2 rebounds non-monotonically: `v_1^{(2)} = 0 > v_1^{(1)}` and `v_2^{(2)} = +V_0 / 2 > 0 > v_2^{(1)}`,
    - WHILE electrostatic energy strictly decays at every step:
      `E^{(2)} = sq V_0 / 4 < E^{(1)} = sq V_0 / 2 < E^{(0)} = sq V_0`! -/
theorem m158_dissipative_grounded_hall_rc_underdamped_rebound_oscillation
    {F : Type u} [OrderedField F] {V0 : F} (hV0 : (0 : F) < V0) :
    let s0 : m158_HallRC2State F := { v1 := V0, v2 := 0 }
    let s1 := m158_hallRCTraj 1 2 s0 1
    let s2 := m158_hallRCTraj 1 2 s0 2
    s1.v1 = -(V0 / 2) ∧ s1.v2 = -(V0 / 2) ∧
    s2.v1 = 0 ∧ s2.v2 = V0 / 2 ∧
    s1.v1 < 0 ∧ s1.v1 < s2.v1 ∧
    s1.v2 < 0 ∧ (0 : F) < s2.v2 ∧
    m158_hallRCEnergy2 s1 = sq V0 / 2 ∧
    m158_hallRCEnergy2 s2 = sq V0 / 4 ∧
    m158_hallRCEnergy2 s2 < m158_hallRCEnergy2 s1 ∧
    m158_hallRCEnergy2 s1 < m158_hallRCEnergy2 s0 := by
  let s0 : m158_HallRC2State F := { v1 := V0, v2 := 0 }
  let s1 := m158_hallRCTraj 1 2 s0 1
  let s2 := m158_hallRCTraj 1 2 s0 2
  have hD8 : m158_hallRCDenom (1 : F) 2 = 4 * 2 := by
    unfold m158_hallRCDenom sq
    have h11 : (1 : F) + 1 = 2 := rfl
    rw [h11, m158_two_times_two, ← m158_two_mul 4, mul_comm (2 : F) 4]
  have h8_ne : (4 : F) * 2 ≠ 0 := mul_ne_zero four_ne_zero two_ne_zero
  have hc_m4 : ((1 : F) - sq 1) - sq (2 : F) = -(4 : F) := by
    unfold sq
    rw [mul_one, sub_self, m158_two_times_two, sub_eq_add_neg 0 4, zero_add]
  have hs1_v1 : s1.v1 = -(V0 / 2) := by
    show ((((1 : F) - sq 1) - sq (2 : F)) * V0 + (2 * 2) * 0) / m158_hallRCDenom 1 2 = -(V0 / 2)
    rw [hc_m4, hD8, mul_zero, add_zero]
    apply Eq.symm
    apply (eq_div_iff_mul_eq h8_ne).mpr
    rw [mul_neg (4 * 2) (V0 / 2), mul_assoc (4 : F) 2 (V0 / 2),
        mul_div_cancel_left V0 two_ne_zero, neg_mul 4 V0]
  have hs1_v2 : s1.v2 = -(V0 / 2) := by
    show ((-(2 * (2 : F))) * V0 + (((1 : F) - sq 1) - sq 2) * 0) / m158_hallRCDenom 1 2 = -(V0 / 2)
    rw [m158_two_times_two, hD8, mul_zero, add_zero]
    apply Eq.symm
    apply (eq_div_iff_mul_eq h8_ne).mpr
    rw [mul_neg (4 * 2) (V0 / 2), mul_assoc (4 : F) 2 (V0 / 2),
        mul_div_cancel_left V0 two_ne_zero, neg_mul 4 V0]
  have hs2_v1 : s2.v1 = 0 := by
    show ((((1 : F) - sq 1) - sq (2 : F)) * s1.v1 + (2 * 2) * s1.v2) / m158_hallRCDenom 1 2 = 0
    rw [hc_m4, m158_two_times_two, hs1_v1, hs1_v2, neg_mul_neg 4 (V0 / 2), mul_neg 4 (V0 / 2),
        ← sub_eq_add_neg, sub_self, div_eq_mul_inv, zero_mul]
  have hs2_v2 : s2.v2 = V0 / 2 := by
    show ((-(2 * (2 : F))) * s1.v1 + (((1 : F) - sq 1) - sq 2) * s1.v2) / m158_hallRCDenom 1 2 = V0 / 2
    rw [m158_two_times_two, hc_m4, hD8, hs1_v1, hs1_v2, neg_mul_neg 4 (V0 / 2)]
    apply Eq.symm
    apply (eq_div_iff_mul_eq h8_ne).mpr
    rw [← m158_two_mul (4 * (V0 / 2)), mul_comm (2 : F) (4 * (V0 / 2)),
        mul_assoc (4 : F) 2 (V0 / 2), mul_comm (2 : F) (V0 / 2),
        ← mul_assoc (4 : F) (V0 / 2) 2]
  have h_half_pos : (0 : F) < V0 / 2 := div_pos hV0 two_pos
  have h_nhalf_neg : -(V0 / 2) < 0 := (m158_neg_lt_zero_iff (V0 / 2)).mpr h_half_pos
  have hs1_v1_neg : s1.v1 < 0 := by rw [hs1_v1]; exact h_nhalf_neg
  have hs1_lt_s2_v1 : s1.v1 < s2.v1 := by rw [hs2_v1]; exact hs1_v1_neg
  have hs1_v2_neg : s1.v2 < 0 := by rw [hs1_v2]; exact h_nhalf_neg
  have hs2_v2_pos : (0 : F) < s2.v2 := by rw [hs2_v2]; exact h_half_pos
  have h_sq_half : sq (V0 / 2) = sq V0 / 4 := by
    apply (eq_div_iff_mul_eq four_ne_zero).mpr
    unfold sq
    rw [← m158_two_times_two, mul_mul_mul_comm 2 2 (V0 / 2) (V0 / 2), mul_div_cancel_left V0 two_ne_zero]
  have hE1 : m158_hallRCEnergy2 s1 = sq V0 / 2 := by
    unfold m158_hallRCEnergy2
    rw [hs1_v1, hs1_v2, m158_sq_neg, h_sq_half]
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    rw [← m158_two_mul (sq V0 / 4), ← mul_assoc (2 : F) 2 (sq V0 / 4),
        m158_two_times_two, mul_div_cancel_left (sq V0) four_ne_zero]
  have hE2 : m158_hallRCEnergy2 s2 = sq V0 / 4 := by
    unfold m158_hallRCEnergy2
    rw [hs2_v1, hs2_v2, h_sq_half]
    have hsq0 : sq (0 : F) = 0 := mul_zero 0
    rw [hsq0, zero_add]
  have hE0 : m158_hallRCEnergy2 s0 = sq V0 := by
    unfold m158_hallRCEnergy2
    have hsq0 : sq (0 : F) = 0 := mul_zero 0
    show sq V0 + sq 0 = sq V0
    rw [hsq0, add_zero]
  have h_sqV0_pos : (0 : F) < sq V0 := sq_pos_of_ne_zero (ne_of_gt hV0)
  have hE2_lt_E1 : m158_hallRCEnergy2 s2 < m158_hallRCEnergy2 s1 := by
    rw [hE2, hE1]
    apply lt_of_sub_pos
    have h_diff : sq V0 / 2 - sq V0 / 4 = sq V0 / 4 := by
      apply (eq_div_iff_mul_eq four_ne_zero).mpr
      rw [mul_sub, mul_div_cancel_left (sq V0) four_ne_zero, ← m158_two_times_two,
          mul_assoc (2 : F) 2 (sq V0 / 2), mul_div_cancel_left (sq V0) two_ne_zero,
          m158_two_mul (sq V0), add_sub_cancel]
    rw [h_diff]
    exact div_pos h_sqV0_pos four_pos
  have hE1_lt_E0 : m158_hallRCEnergy2 s1 < m158_hallRCEnergy2 s0 := by
    rw [hE1, hE0]
    apply lt_of_sub_pos
    have h_diff : sq V0 - sq V0 / 2 = sq V0 / 2 := by
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      rw [mul_sub, mul_div_cancel_left (sq V0) two_ne_zero,
          m158_two_mul (sq V0), add_sub_cancel]
    rw [h_diff]
    exact div_pos h_sqV0_pos two_pos
  exact ⟨hs1_v1, hs1_v2, hs2_v1, hs2_v2, hs1_v1_neg, hs1_lt_s2_v1,
         hs1_v2_neg, hs2_v2_pos, hE1, hE2, hE2_lt_E1, hE1_lt_E0⟩

/-- **Theorem 12 (`m158_lossless_grounded_gyrator_four_step_harmonic_periodicity`)**:
    **Exact 4-Step Inductorless Harmonic Oscillator Periodicity (`α = 0, β = 1`)**:
    For two grounded capacitors coupled solely by a lossless Hall gyrator at quarter-period
    step `β = 1` (`α = 0`), the trajectory rotates `(v_1, v_2) ↦ (v_2, -v_1)` on every step
    and returns identically to `(v_1, v_2)` after 4 steps! -/
theorem m158_lossless_grounded_gyrator_four_step_harmonic_periodicity
    {F : Type u} [OrderedField F] (s0 : m158_HallRC2State F) :
    m158_hallRCStep 0 1 s0 = { v1 := s0.v2, v2 := -s0.v1 } ∧
    m158_hallRCTraj 0 1 s0 2 = { v1 := -s0.v1, v2 := -s0.v2 } ∧
    m158_hallRCTraj 0 1 s0 3 = { v1 := -s0.v2, v2 := s0.v1 } ∧
    m158_hallRCTraj 0 1 s0 4 = s0 := by
  have h_rot : ∀ u : m158_HallRC2State F,
      m158_hallRCStep 0 1 u = { v1 := u.v2, v2 := -u.v1 } := by
    intro u
    unfold m158_hallRCStep m158_hallRCDenom
    have hD2 : sq ((1 : F) + 0) + sq 1 = 2 := by
      unfold sq
      rw [add_zero, one_mul]
      rfl
    have hc0 : ((1 : F) - sq 0) - sq 1 = 0 := by
      unfold sq
      rw [mul_zero, sub_zero, one_mul, sub_self]
    rw [hD2, hc0, zero_mul, zero_add, mul_one, zero_mul, add_zero,
        mul_comm (2 : F) u.v2, mul_div_cancel_right u.v2 two_ne_zero]
    have h_neg_div : ((-(2 : F)) * u.v1) / 2 = -u.v1 := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      rw [mul_neg (2 : F) u.v1, neg_mul 2 u.v1]
    rw [h_neg_div]
  have h1 : m158_hallRCTraj 0 1 s0 1 = { v1 := s0.v2, v2 := -s0.v1 } := h_rot s0
  have h2 : m158_hallRCTraj 0 1 s0 2 = { v1 := -s0.v1, v2 := -s0.v2 } := by
    show m158_hallRCStep 0 1 (m158_hallRCTraj 0 1 s0 1) = { v1 := -s0.v1, v2 := -s0.v2 }
    rw [h1, h_rot]
  have h3 : m158_hallRCTraj 0 1 s0 3 = { v1 := -s0.v2, v2 := s0.v1 } := by
    show m158_hallRCStep 0 1 (m158_hallRCTraj 0 1 s0 2) = { v1 := -s0.v2, v2 := s0.v1 }
    rw [h2, h_rot, neg_neg]
  have h4 : m158_hallRCTraj 0 1 s0 4 = s0 := by
    show m158_hallRCStep 0 1 (m158_hallRCTraj 0 1 s0 3) = s0
    rw [h3, h_rot, neg_neg]
  exact ⟨h_rot s0, h2, h3, h4⟩

/-- **Theorem 13 (`m158_hall_rc_spectral_discriminant_dichotomy`)**:
    **Spectral Characteristic Discriminant Decomposition & Negative-Discriminant Dichotomy**:
    For the 2-node grounded Hall-RC relaxation matrix `M = [[-g_1, g_12 + ω], [g_12 - ω, -g_2]]`:
    (1) `m158_spectralDiscriminant g1 g2 g12 omega = (sq (g1 - g2) + 4 * sq g12) - 4 * sq omega`,
    (2) When `ω = 0` (Onsager symmetry), `0 ≤ m158_spectralDiscriminant g1 g2 g12 0` always,
    (3) In the isotropic Hall-RC case (`g1 = g, g2 = g, g12 = 0`),
        `m158_spectralDiscriminant g g 0 omega = -(4 * sq omega)`, which is `< 0 ↔ omega ≠ 0`! -/
theorem m158_hall_rc_spectral_discriminant_dichotomy
    {F : Type u} [OrderedField F] (g1 g2 g12 g omega : F) :
    m158_spectralDiscriminant g1 g2 g12 omega =
      (sq (g1 - g2) + 4 * sq g12) - 4 * sq omega ∧
    (0 : F) ≤ m158_spectralDiscriminant g1 g2 g12 0 ∧
    m158_spectralDiscriminant g g 0 omega = -(4 * sq omega) ∧
    (m158_spectralDiscriminant g g 0 omega < 0 ↔ omega ≠ 0) := by
  have h_decomp : ∀ a b c w : F,
      m158_spectralDiscriminant a b c w =
        (sq (a - b) + 4 * sq c) - 4 * sq w := by
    intro a b c w
    unfold m158_spectralDiscriminant
    rw [m158_sq_neg, m158_sq_sub_sq c w,
        m158_sq_add_eq_sq_sub_plus_four a b,
        mul_sub (4 : F) (a * b) (sq c - sq w),
        mul_sub (4 : F) (sq c) (sq w),
        sub_eq_add_neg (sq (a - b) + 4 * (a * b)) _,
        sub_eq_add_neg (4 * (a * b)) (4 * sq c - 4 * sq w),
        neg_add (4 * (a * b)) (-(4 * sq c - 4 * sq w)),
        neg_neg,
        add_assoc (sq (a - b)) (4 * (a * b)) (-(4 * (a * b)) + (4 * sq c - 4 * sq w)),
        ← add_assoc (4 * (a * b)) (-(4 * (a * b))) _,
        add_neg_cancel, zero_add,
        sub_eq_add_neg (4 * sq c) (4 * sq w),
        ← add_assoc (sq (a - b)) (4 * sq c) (-(4 * sq w)),
        ← sub_eq_add_neg]
  have hsq0 : sq (0 : F) = 0 := mul_zero 0
  have h_sym_nn : (0 : F) ≤ m158_spectralDiscriminant g1 g2 g12 0 := by
    rw [h_decomp g1 g2 g12 0, hsq0, mul_zero, sub_zero]
    exact add_nonneg (sq_nonneg (g1 - g2)) (mul_nonneg (le_of_lt four_pos) (sq_nonneg g12))
  have h_iso : m158_spectralDiscriminant g g 0 omega = -(4 * sq omega) := by
    rw [h_decomp g g 0 omega, sub_self, hsq0, mul_zero, add_zero,
        sub_eq_add_neg 0 (4 * sq omega), zero_add]
  have h_iso_iff : m158_spectralDiscriminant g g 0 omega < 0 ↔ omega ≠ 0 := by
    rw [h_iso]
    have h_s1 := m158_neg_lt_zero_iff (4 * sq omega)
    have h_s2 : (0 : F) < 4 * sq omega ↔ omega ≠ 0 := by
      constructor
      · intro hpos hw0
        have h0 : (4 : F) * sq omega = 0 := by
          unfold sq
          rw [hw0, mul_zero, mul_zero]
        rw [h0] at hpos
        exact OrderedField.lt_irrefl 0 hpos
      · intro hw_ne
        exact OrderedField.mul_pos four_pos (sq_pos_of_ne_zero hw_ne)
    exact h_s1.trans h_s2
  exact ⟨h_decomp g1 g2 g12 omega, h_sym_nn, h_iso, h_iso_iff⟩

/-- **Theorem 14 (`m158_isotropic_hall_rc_no_real_eigenvalue`)**:
    **Absence of Real Overdamped Eigenvalues in Isotropic Hall-RC (`ω ≠ 0`)**:
    For `P(λ) = sq (λ + g) + sq ω`, when `ω = 0` the overdamped real mode `λ = -g` satisfies
    `P(-g) = 0`, whereas for ANY `ω ≠ 0`, `0 < P(λ)` (hence `P(λ) ≠ 0`) for ALL `λ : F`! -/
theorem m158_isotropic_hall_rc_no_real_eigenvalue
    {F : Type u} [OrderedField F] (g omega : F) :
    m158_charPolyIsotropic g 0 (-g) = 0 ∧
    (omega ≠ 0 → ∀ lam : F,
      (0 : F) < m158_charPolyIsotropic g omega lam ∧
      m158_charPolyIsotropic g omega lam ≠ 0) := by
  have h_root0 : m158_charPolyIsotropic g 0 (-g) = 0 := by
    unfold m158_charPolyIsotropic sq
    rw [neg_add_cancel, mul_zero, add_zero]
  refine ⟨h_root0, ?_⟩
  intro hw_ne lam
  unfold m158_charPolyIsotropic
  have h_pos : (0 : F) < sq (lam + g) + sq omega :=
    add_pos_of_nonneg_of_pos (sq_nonneg (lam + g)) (sq_pos_of_ne_zero hw_ne)
  exact ⟨h_pos, ne_of_gt h_pos⟩

/-- **Theorem 15 (`m158_general_hall_threshold_breaks_real_eigenvalues`)**:
    **General Anisotropic Hall Threshold Breaking Real Eigenvalues over `OrderedField F`**:
    For arbitrary grounded conductances `g_1, g_2` and symmetric coupling `g_12`:
    (1) Completing the square gives `4 * P(λ) = sq (2 * λ + (g_1 + g_2)) - Δ_spec` identically,
    (2) Whenever `sq (g_1 - g_2) + 4 * sq g_12 < 4 * sq ω`, `Δ_spec < 0` AND
        `0 < m158_charPolyGeneral g1 g2 g12 omega lam` (so `P(λ) ≠ 0`) for ALL `λ : F`! -/
theorem m158_general_hall_threshold_breaks_real_eigenvalues
    {F : Type u} [OrderedField F] (g1 g2 g12 omega : F) :
    (∀ lam : F,
      4 * m158_charPolyGeneral g1 g2 g12 omega lam =
        sq (2 * lam + (g1 + g2)) - m158_spectralDiscriminant g1 g2 g12 omega) ∧
    (sq (g1 - g2) + 4 * sq g12 < 4 * sq omega →
      m158_spectralDiscriminant g1 g2 g12 omega < 0 ∧
      ∀ lam : F, (0 : F) < m158_charPolyGeneral g1 g2 g12 omega lam) := by
  have h_decomp := (m158_hall_rc_spectral_discriminant_dichotomy g1 g2 g12 g1 omega).1
  have h_comp_sq : ∀ lam : F,
      4 * m158_charPolyGeneral g1 g2 g12 omega lam =
        sq (2 * lam + (g1 + g2)) - m158_spectralDiscriminant g1 g2 g12 omega := by
    intro lam
    rw [h_decomp, m158_sq_add_expand (2 * lam) (g1 + g2),
        m158_sq_add_eq_sq_sub_plus_four g1 g2]
    have h_sq2 : sq (2 * lam) = 4 * sq lam := by
      unfold sq
      rw [mul_mul_mul_comm 2 lam 2 lam, m158_two_times_two]
    have h_mid : 2 * ((2 * lam) * (g1 + g2)) = 4 * ((g1 + g2) * lam) := by
      rw [mul_comm (2 * lam) (g1 + g2),
          ← mul_assoc (g1 + g2) 2 lam, mul_comm (g1 + g2) 2,
          mul_assoc (2 : F) (g1 + g2) lam,
          ← mul_assoc (2 : F) 2 ((g1 + g2) * lam), m158_two_times_two]
    rw [h_sq2, h_mid]
    unfold m158_charPolyGeneral
    rw [mul_add (4 : F) (sq lam + (g1 + g2) * lam) ((g1 * g2 - sq g12) + sq omega),
        mul_add (4 : F) (sq lam) ((g1 + g2) * lam),
        mul_add (4 : F) (g1 * g2 - sq g12) (sq omega),
        mul_sub (4 : F) (g1 * g2) (sq g12)]
    let X := 4 * sq lam + 4 * ((g1 + g2) * lam)
    let Y := sq (g1 - g2)
    let A1 := 4 * (g1 * g2)
    let A2 := 4 * sq g12
    let A3 := 4 * sq omega
    show (X + ((A1 - A2) + A3)) = (X + (Y + A1)) - ((Y + A2) - A3)
    rw [sub_eq_add_neg (Y + A2) A3,
        sub_eq_add_neg (X + (Y + A1)) ((Y + A2) + (-A3)),
        neg_add (Y + A2) (-A3), neg_neg, neg_add Y A2,
        add_assoc X (Y + A1) ((-Y + -A2) + A3),
        ← add_assoc (Y + A1) (-Y + -A2) A3,
        add_add_add_comm Y A1 (-Y) (-A2),
        add_neg_cancel, zero_add, ← sub_eq_add_neg A1 A2]
  refine ⟨h_comp_sq, ?_⟩
  intro h_lt
  have h_disc_neg : m158_spectralDiscriminant g1 g2 g12 omega < 0 := by
    rw [h_decomp]
    have h_pos := sub_pos_of_lt h_lt
    have h1 := OrderedField.add_lt_add_left h_pos ((sq (g1 - g2) + 4 * sq g12) - 4 * sq omega)
    rw [add_zero, sub_add_sub_cancel, sub_self] at h1
    exact h1
  refine ⟨h_disc_neg, ?_⟩
  intro lam
  have h4P_pos : (0 : F) < 4 * m158_charPolyGeneral g1 g2 g12 omega lam := by
    rw [h_comp_sq lam, sub_eq_add_neg]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (neg_pos_of_neg h_disc_neg)
  have hm := mul_lt_mul_of_pos_left h4P_pos (inv_pos four_pos)
  rw [mul_zero, ← mul_assoc (inv 4) 4 _, inv_mul_cancel four_ne_zero, one_mul] at hm
  exact hm

/-- **Theorem 16 (`m158_hall_righi_leduc_onsager_monotonicity_breaking_master_witness`)**:
    **Comprehensive Rational Benchtop Master Witness over Arbitrary `OrderedField F`**:
    Simultaneously certifies with exact rational numbers:
    (1) **3-Node Righi-Leduc Thermal-Hall Steady State (`g_b = 1, g = 1, ω = 1, V_H = 19, V_C = 0`)**:
        `v_1 = 9, v_2 = 6, v_3 = 4`, transverse Hall split `v_2 - v_3 = 2 > 0` (breaking Onsager `v_2 = v_3`),
        ring dissipation `v_1 I_1 + v_2 I_2 + v_3 I_3 = 38 > 0`, and zero skew power `= 0`;
    (2) **Ideal Matched 3-Port Chiral Circulator (`g_b = 2, g = 0, ω = 2, V_in = 4`)**:
        `T_21 = 1 / 2`, `T_12 = 0` (`T_12 < T_21`), port potentials `(v_1, v_2, v_3) = (2, 2, 0)`,
        routing `8 W` (100% available source power) to Port 2 and `0 W` to isolated Port 3;
    (3) **Lossless Pythagorean Grounded Hall-C Sign Inversion (`α = 0, β = 2, V_0 = 5`)**:
        From grounded `(5, 0)`, Step 1 reaches `(-3, -4)` (BOTH grounded capacitors `< 0`!)
        with exact symplectic energy conservation `(-3)^2 + (-4)^2 = 25 = 5^2`;
    (4) **Dissipative Grounded Hall-RC Underdamped Oscillation (`α = 1, β = 2, V_0 = 8`)**:
        From `(8, 0)`, Step 1 drops to `(-4, -4)` (`< 0`) and Step 2 rebounds to `(0, +4)` (`> 0`),
        while energy decays `64 → 32 → 16`, with negative spectral discriminant `Δ = -16 < 0`! -/
theorem m158_hall_righi_leduc_onsager_monotonicity_breaking_master_witness
    {F : Type u} [OrderedField F] :
    -- (1) Righi-Leduc steady state: (19, 0) -> (9, 6, 4), split = 2 > 0, dissipation = 38
    m158_steadyV1 (1 : F) 1 1 (m158_natF 19) 0 = m158_natF 9 ∧
    m158_steadyV2 (1 : F) 1 1 (m158_natF 19) 0 = m158_natF 6 ∧
    m158_steadyV3 (1 : F) 1 1 (m158_natF 19) 0 = m158_natF 4 ∧
    m158_steadyV2 (1 : F) 1 1 (m158_natF 19) 0 - m158_steadyV3 (1 : F) 1 1 (m158_natF 19) 0 = (2 : F) ∧
    ((m158_natF 9 : F) * m158_ringCurrent1 1 1 (m158_natF 9) (m158_natF 6) (m158_natF 4) +
     (m158_natF 6 : F) * m158_ringCurrent2 1 1 (m158_natF 9) (m158_natF 6) (m158_natF 4)) +
     (m158_natF 4 : F) * m158_ringCurrent3 1 1 (m158_natF 9) (m158_natF 6) (m158_natF 4) =
      m158_natF 38 ∧
    -- (2) Ideal 3-port circulator: T_21 = 1/2, T_12 = 0, (v1, v2, v3) = (2, 2, 0)
    m158_portTransfer21 (2 : F) 0 2 = (1 : F) / 2 ∧
    m158_portTransfer12 (2 : F) 0 2 = (0 : F) ∧
    m158_steadyV2 (2 : F) 0 2 4 0 = (2 : F) ∧
    m158_steadyV3 (2 : F) 0 2 4 0 = (0 : F) ∧
    -- (3) Lossless Pythagorean grounded Hall-C step: (5, 0) -> (-3, -4), energy = 25
    (m158_hallRCStep (0 : F) 2 { v1 := m158_natF 5, v2 := 0 }).v1 = -(m158_natF 3 : F) ∧
    (m158_hallRCStep (0 : F) 2 { v1 := m158_natF 5, v2 := 0 }).v2 = -(4 : F) ∧
    (-(m158_natF 3 : F)) < 0 ∧ (-(4 : F)) < 0 ∧
    m158_hallRCEnergy2 (m158_hallRCStep (0 : F) 2 { v1 := m158_natF 5, v2 := 0 }) = m158_natF 25 ∧
    -- (4) Dissipative grounded Hall-RC oscillation: (8, 0) -> (-4, -4) -> (0, +4), Δ = -16 < 0
    (m158_hallRCTraj (1 : F) 2 { v1 := m158_natF 8, v2 := 0 } 1).v2 = -(4 : F) ∧
    (m158_hallRCTraj (1 : F) 2 { v1 := m158_natF 8, v2 := 0 } 2).v2 = (4 : F) ∧
    m158_spectralDiscriminant (1 : F) 1 0 2 = -(m158_natF 16 : F) ∧
    m158_spectralDiscriminant (1 : F) 1 0 2 < 0 := by
  have hD19 : m158_righiLeducDenom (1 : F) 1 1 = m158_natF 19 := by
    unfold m158_righiLeducDenom sq
    rw [mul_one, mul_one, mul_one, ← m158_natF_one]
    have h13 : (m158_natF 1 : F) + m158_natF 3 = m158_natF 4 := (m158_natF_add 1 3).symm
    rw [h13, ← m158_natF_mul 4 4, ← m158_natF_add 16 3]
  have h19_ne : (m158_natF 19 : F) ≠ 0 := ne_of_gt (m158_natF_succ_pos 18)
  have hv1_9 : m158_steadyV1 (1 : F) 1 1 (m158_natF 19) 0 = m158_natF 9 := by
    unfold m158_steadyV1
    rw [zero_add, sub_zero, hD19]
    have hnum9 : (((1 : F) + m158_natF 3 * 1) * ((1 : F) + 1) + sq 1) = m158_natF 9 := by
      unfold sq
      have h11_2 : (1 : F) + 1 = m158_natF 2 := m158_natF_two.symm
      rw [mul_one, one_mul, h11_2, ← m158_natF_one,
          ← m158_natF_add 1 3, ← m158_natF_mul 4 2, ← m158_natF_add 8 1]
    rw [hnum9, mul_div_cancel_right (m158_natF 9) h19_ne]
  have hv2_6 : m158_steadyV2 (1 : F) 1 1 (m158_natF 19) 0 = m158_natF 6 := by
    unfold m158_steadyV2
    rw [zero_add, sub_zero, hD19]
    have hnum6 : (((1 : F) * (1 + m158_natF 3 * 1) + sq (1 : F)) + 1 * 1) = m158_natF 6 := by
      unfold sq
      rw [one_mul, mul_one, one_mul, ← m158_natF_one,
          ← m158_natF_add 1 3, ← m158_natF_add 4 1, ← m158_natF_add 5 1]
    rw [hnum6, mul_div_cancel_right (m158_natF 6) h19_ne]
  have hv3_4 : m158_steadyV3 (1 : F) 1 1 (m158_natF 19) 0 = m158_natF 4 := by
    unfold m158_steadyV3
    rw [zero_add, sub_zero, hD19]
    have hnum4 : (((1 : F) * (1 + m158_natF 3 * 1) + sq (1 : F)) - 1 * 1) = m158_natF 4 := by
      unfold sq
      rw [one_mul, mul_one, one_mul, add_sub_cancel, ← m158_natF_one, ← m158_natF_add 1 3]
    rw [hnum4, mul_div_cancel_right (m158_natF 4) h19_ne]
  have hv23_2 :
      m158_steadyV2 (1 : F) 1 1 (m158_natF 19) 0 - m158_steadyV3 (1 : F) 1 1 (m158_natF 19) 0 = (2 : F) := by
    rw [hv2_6, hv3_4]
    have h6 : (m158_natF 6 : F) = m158_natF 4 + m158_natF 2 := m158_natF_add 4 2
    rw [h6, add_comm (m158_natF 4) (m158_natF 2), add_sub_cancel, m158_natF_two]
  have h_diss_38 :
      ((m158_natF 9 : F) * m158_ringCurrent1 1 1 (m158_natF 9) (m158_natF 6) (m158_natF 4) +
       (m158_natF 6 : F) * m158_ringCurrent2 1 1 (m158_natF 9) (m158_natF 6) (m158_natF 4)) +
       (m158_natF 4 : F) * m158_ringCurrent3 1 1 (m158_natF 9) (m158_natF 6) (m158_natF 4) =
        m158_natF 38 := by
    rw [(m158_hall_ring_dissipation_omega_invariance_and_passivity
          (1 : F) 1 (m158_natF 9) (m158_natF 6) (m158_natF 4)).1, one_mul]
    have h96 : (m158_natF 9 : F) - m158_natF 6 = m158_natF 3 := by
      have h : (m158_natF 9 : F) = m158_natF 3 + m158_natF 6 := m158_natF_add 3 6
      rw [h, add_sub_cancel]
    have h64 : (m158_natF 6 : F) - m158_natF 4 = m158_natF 2 := by
      have h : (m158_natF 6 : F) = m158_natF 2 + m158_natF 4 := m158_natF_add 2 4
      rw [h, add_sub_cancel]
    have h49 : sq ((m158_natF 4 : F) - m158_natF 9) = sq (m158_natF 5) := by
      have h94 : (m158_natF 9 : F) - m158_natF 4 = m158_natF 5 := by
        have h : (m158_natF 9 : F) = m158_natF 5 + m158_natF 4 := m158_natF_add 5 4
        rw [h, add_sub_cancel]
      rw [← m158_sq_neg (m158_natF 4 - m158_natF 9), neg_sub, h94]
    rw [h49, h96, h64]
    unfold sq
    rw [← m158_natF_mul 3 3, ← m158_natF_mul 2 2, ← m158_natF_mul 5 5,
        ← m158_natF_add 9 4, ← m158_natF_add 13 25]
  have h_circ := (m158_three_port_chiral_circulator_nonreciprocal_routing
    (two_pos (F := F)) (le_refl (0 : F)) (2 : F) (4 : F)).2.2
  have h_4_div_2 : (4 : F) / 2 = 2 := by
    rw [← m158_two_times_two, mul_div_cancel_right 2 two_ne_zero]
  have h_circ_v2 : m158_steadyV2 (2 : F) 0 2 4 0 = (2 : F) := h_circ.2.2.2.1.trans h_4_div_2
  have hD5 : m158_hallRCDenom (0 : F) 2 = m158_natF 5 := by
    unfold m158_hallRCDenom sq
    rw [add_zero, one_mul, m158_two_times_two, ← m158_natF_one, ← m158_natF_four,
        ← m158_natF_add 1 4]
  have h5_ne : (m158_natF 5 : F) ≠ 0 := ne_of_gt (m158_natF_succ_pos 4)
  have hc_m3 : ((1 : F) - sq 0) - sq (2 : F) = -(m158_natF 3 : F) := by
    unfold sq
    rw [mul_zero, sub_zero, m158_two_times_two, ← m158_natF_one, ← m158_natF_four]
    have h4_split : (m158_natF 4 : F) = m158_natF 1 + m158_natF 3 := m158_natF_add 1 3
    rw [h4_split, ← neg_sub (m158_natF 1 + m158_natF 3) (m158_natF 1),
        add_comm (m158_natF 1) (m158_natF 3), add_sub_cancel]
  have h_pyth_v1 :
      (m158_hallRCStep (0 : F) 2 { v1 := m158_natF 5, v2 := 0 }).v1 = -(m158_natF 3 : F) := by
    show ((((1 : F) - sq 0) - sq (2 : F)) * m158_natF 5 + (2 * 2) * 0) / m158_hallRCDenom 0 2 =
         -(m158_natF 3 : F)
    rw [hc_m3, hD5, mul_zero, add_zero, mul_div_cancel_right (-(m158_natF 3 : F)) h5_ne]
  have h_pyth_v2 :
      (m158_hallRCStep (0 : F) 2 { v1 := m158_natF 5, v2 := 0 }).v2 = -(4 : F) := by
    show ((-(2 * (2 : F))) * m158_natF 5 + (((1 : F) - sq 0) - sq 2) * 0) / m158_hallRCDenom 0 2 =
         -(4 : F)
    rw [m158_two_times_two, hD5, mul_zero, add_zero, mul_div_cancel_right (-(4 : F)) h5_ne]
  have h_m3_neg : (-(m158_natF 3 : F)) < 0 :=
    (m158_neg_lt_zero_iff (m158_natF 3 : F)).mpr m158_three_pos
  have h_m4_neg : (-(4 : F)) < 0 :=
    (m158_neg_lt_zero_iff (4 : F)).mpr four_pos
  have h_pyth_E :
      m158_hallRCEnergy2 (m158_hallRCStep (0 : F) 2 { v1 := m158_natF 5, v2 := 0 }) = m158_natF 25 := by
    rw [(m158_grounded_hall_rc_exact_energy_passivity (le_refl (0 : F)) 2
          { v1 := m158_natF 5, v2 := 0 }).2.2 rfl]
    unfold m158_hallRCEnergy2 sq
    show (m158_natF 5 : F) * m158_natF 5 + (0 : F) * 0 = m158_natF 25
    rw [mul_zero, add_zero, ← m158_natF_mul 5 5]
  have h8_pos : (0 : F) < m158_natF 8 := m158_natF_succ_pos 7
  have h_reb := m158_dissipative_grounded_hall_rc_underdamped_rebound_oscillation h8_pos
  have h_8_div_2 : (m158_natF 8 : F) / 2 = 4 := by
    have h8_42 : (m158_natF 8 : F) = 4 * 2 := by
      rw [← m158_natF_four, ← m158_natF_two, ← m158_natF_mul 4 2]
    rw [h8_42, mul_div_cancel_right 4 two_ne_zero]
  have h_reb_s1 : (m158_hallRCTraj (1 : F) 2 { v1 := m158_natF 8, v2 := 0 } 1).v2 = -(4 : F) := by
    rw [h_reb.2.1, h_8_div_2]
  have h_reb_s2 : (m158_hallRCTraj (1 : F) 2 { v1 := m158_natF 8, v2 := 0 } 2).v2 = (4 : F) :=
    h_reb.2.2.2.1.trans h_8_div_2
  have h_disc_m16 : m158_spectralDiscriminant (1 : F) 1 0 2 = -(m158_natF 16 : F) := by
    rw [(m158_hall_rc_spectral_discriminant_dichotomy (1 : F) 1 0 1 2).2.2.1]
    unfold sq
    rw [m158_two_times_two, ← m158_natF_four, ← m158_natF_mul 4 4]
  have h_disc_neg : m158_spectralDiscriminant (1 : F) 1 0 2 < 0 :=
    ((m158_hall_rc_spectral_discriminant_dichotomy (1 : F) 1 0 1 2).2.2.2).mpr two_ne_zero
  exact ⟨hv1_9, hv2_6, hv3_4, hv23_2, h_diss_38,
         h_circ.1, h_circ.2.1, h_circ_v2, h_circ.2.2.2.2.1,
         h_pyth_v1, h_pyth_v2, h_m3_neg, h_m4_neg, h_pyth_E,
         h_reb_s1, h_reb_s2, h_disc_m16, h_disc_neg⟩

end M158OddThermalHallOnsagerAndMonotonicityBreakingModule
