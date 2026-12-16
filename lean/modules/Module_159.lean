/-!
================================================================================
MODULE M159: UNIVERSAL ENERGY & SYMPLECTIC AREA CONSERVATION-BREAKING THEOREMS
OF FORWARD EULER, BACKWARD EULER, & SPICE TRAPEZOIDAL (`method=trap`)
INTEGRATORS ON LINEAR & CUBIC/QUARTIC NONLINEAR CIRCUITS VS. EXACT ITOH-ABE
DISCRETE-GRADIENT RESTORATION
================================================================================
Constructed strictly bottom-up from elementary algebraic updates over an
arbitrary `OrderedField F` (`Init`-only, zero external imports, zero `simp`,
zero `funext`, zero `decide`, zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero `sorryAx`, zero custom `axiom`, zero new `OfNat`
instances, and zero postulated conservation or No-Go decrees).
================================================================================
-/

section M159NumericalIntegratorConservationBreakingAndDGCureModule

def m159_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m159_natF k + 1

def m159_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ n => x * m159_powF x n

/-- Phase-space state `(q, psi)` of a reactive LC circuit (`q` = capacitor charge,
    `psi` = inductor magnetic flux linkage). -/
structure m159_PhasePoint (F : Type u) where
  q   : F
  psi : F

/-- Twice the stored electromagnetic energy of a linear LC oscillator:
    `2E(q, ψ) = q² / C + ψ² / L`. -/
def m159_twiceLCEnergy {F : Type u} [OrderedField F]
    (L C : F) (s : m159_PhasePoint F) : F :=
  sq s.q / C + sq s.psi / L

/-- Canonical 2D phase-space symplectic wedge 2-form `ω(u, w) = u_q w_ψ - u_ψ w_q`. -/
def m159_symplecticForm {F : Type u} [OrderedField F]
    (u w : m159_PhasePoint F) : F :=
  u.q * w.psi - u.psi * w.q

/-- Dimensionless squared Courant step parameter `α = dt² / (L · C)` for Euler schemes. -/
def m159_eulerCourantSq {F : Type u} [OrderedField F] (L C dt : F) : F :=
  sq dt / (L * C)

/-- Dimensionless squared half-step parameter `β = dt² / (4 · (L · C))` for Trapezoidal. -/
def m159_trapCourantSq {F : Type u} [OrderedField F] (L C dt : F) : F :=
  sq dt / (4 * (L * C))

/-- Explicit Forward Euler step on a lossless LC tank (`R = 0`):
    `q₁ = q₀ + (dt / L) ψ₀`, `ψ₁ = ψ₀ - (dt / C) q₀`. -/
def m159_forwardEulerStep {F : Type u} [OrderedField F]
    (L C dt : F) (s : m159_PhasePoint F) : m159_PhasePoint F :=
  { q := s.q + (dt / L) * s.psi,
    psi := s.psi - (dt / C) * s.q }

/-- `K`-step iterated Forward Euler trajectory `(q_K, ψ_K)`. -/
def m159_forwardEulerTraj {F : Type u} [OrderedField F]
    (L C dt : F) (s0 : m159_PhasePoint F) : Nat → m159_PhasePoint F
  | 0 => s0
  | Nat.succ k => m159_forwardEulerStep L C dt (m159_forwardEulerTraj L C dt s0 k)

/-- Forward Euler Jacobian determinant `det(J_FE) = 1 + dt² / (L · C)`. -/
def m159_forwardEulerDet {F : Type u} [OrderedField F] (L C dt : F) : F :=
  1 + m159_eulerCourantSq L C dt

/-- Explicit Backward Euler resolved step on a lossless LC tank (`R = 0`), solving
    `q₁ - q₀ = (dt / L) ψ₁` and `ψ₁ - ψ₀ = -(dt / C) q₁`. -/
def m159_backwardEulerStep {F : Type u} [OrderedField F]
    (L C dt : F) (s : m159_PhasePoint F) : m159_PhasePoint F :=
  { q := (s.q + (dt / L) * s.psi) / (1 + m159_eulerCourantSq L C dt),
    psi := (s.psi - (dt / C) * s.q) / (1 + m159_eulerCourantSq L C dt) }

/-- `K`-step iterated Backward Euler trajectory `(q_K, ψ_K)`. -/
def m159_backwardEulerTraj {F : Type u} [OrderedField F]
    (L C dt : F) (s0 : m159_PhasePoint F) : Nat → m159_PhasePoint F
  | 0 => s0
  | Nat.succ k => m159_backwardEulerStep L C dt (m159_backwardEulerTraj L C dt s0 k)

/-- Backward Euler Jacobian determinant `det(J_BE) = 1 / (1 + dt² / (L · C))`. -/
def m159_backwardEulerDet {F : Type u} [OrderedField F] (L C dt : F) : F :=
  (1 : F) / (1 + m159_eulerCourantSq L C dt)

/-- Explicit Cayley-resolved SPICE Trapezoidal (`method=trap`) step on a linear lossless
    LC tank, solving `q₁ - q₀ = (dt / (2 L)) (ψ₀ + ψ₁)` and `ψ₁ - ψ₀ = -(dt / (2 C)) (q₀ + q₁)`. -/
def m159_trapezoidalLinearStep {F : Type u} [OrderedField F]
    (L C dt : F) (s : m159_PhasePoint F) : m159_PhasePoint F :=
  let beta := m159_trapCourantSq L C dt
  { q := ((1 - beta) * s.q + (dt / L) * s.psi) / (1 + beta),
    psi := ((1 - beta) * s.psi - (dt / C) * s.q) / (1 + beta) }

/-- SPICE Trapezoidal linear Jacobian determinant:
    `det(J_trap) = ((1 - β)² + dt² / (L C)) / (1 + β)²`. -/
def m159_trapezoidalLinearDet {F : Type u} [OrderedField F] (L C dt : F) : F :=
  let beta := m159_trapCourantSq L C dt
  (sq (1 - beta) + m159_eulerCourantSq L C dt) / sq (1 + beta)

/-- Quadratic linear-capacitor stored energy `U₂(q) = (a / 2) q²`. -/
def m159_quadEnergy {F : Type u} [OrderedField F] (a q : F) : F :=
  (a / 2) * sq q

/-- Asymmetric cubic varactor / depletion capacitor stored energy
    `U₃(q) = (a / 2) q² + (g / 3) q³` (`v₃(q) = a q + g q²`). -/
def m159_cubicEnergy {F : Type u} [OrderedField F] (a g q : F) : F :=
  (a / 2) * sq q + (g / 3) * (q * sq q)

def m159_cubicVoltage {F : Type u} [OrderedField F] (a g q : F) : F :=
  a * q + g * sq q

def m159_cubicTrapVoltage {F : Type u} [OrderedField F] (a g q0 q1 : F) : F :=
  (m159_cubicVoltage a g q0 + m159_cubicVoltage a g q1) / 2

def m159_cubicTrapWork {F : Type u} [OrderedField F] (a g q0 q1 : F) : F :=
  m159_cubicTrapVoltage a g q0 q1 * (q1 - q0)

def m159_cubicDGVoltage {F : Type u} [OrderedField F] (a g q0 q1 : F) : F :=
  a * ((q0 + q1) / 2) + (g / 3) * ((sq q0 + q0 * q1) + sq q1)

def m159_cubicDGWork {F : Type u} [OrderedField F] (a g q0 q1 : F) : F :=
  m159_cubicDGVoltage a g q0 q1 * (q1 - q0)

/-- Lossless quartic Class-II MLCC ferroelectric capacitor (or saturating inductor)
    stored energy `U(q) = (a / 2) q² + (b / 4) (q²)²`. -/
def m159_quarticEnergy {F : Type u} [OrderedField F] (a b q : F) : F :=
  (a / 2) * sq q + (b / 4) * sq (sq q)

/-- Exact derivative constitutive voltage `v(q) = U'(q) = a q + b (q · q²)`. -/
def m159_quarticVoltage {F : Type u} [OrderedField F] (a b q : F) : F :=
  a * q + b * (q * sq q)

/-- SPICE `method=trap` endpoint-averaged voltage `v_trap(q₀, q₁) = (v(q₀) + v(q₁)) / 2`. -/
def m159_quarticTrapVoltage {F : Type u} [OrderedField F] (a b q0 q1 : F) : F :=
  (m159_quarticVoltage a b q0 + m159_quarticVoltage a b q1) / 2

/-- SPICE `method=trap` single-step electrical input work `W_trap(q₀, q₁) = v_trap(q₀, q₁)(q₁ - q₀)`. -/
def m159_quarticTrapWork {F : Type u} [OrderedField F] (a b q0 q1 : F) : F :=
  m159_quarticTrapVoltage a b q0 q1 * (q1 - q0)

/-- SPICE `method=trap` closed 3-step cycle input work around `0 → q_A → q_B → 0`. -/
def m159_quarticTrapCycle3Work {F : Type u} [OrderedField F] (a b qA qB : F) : F :=
  (m159_quarticTrapWork a b 0 qA + m159_quarticTrapWork a b qA qB) +
    m159_quarticTrapWork a b qB 0

/-- Cumulative SPICE `method=trap` work across `K` repetitions of `0 → q_A → q_B → 0`. -/
def m159_repeatedTrapCycleWork {F : Type u} [OrderedField F]
    (a b qA qB : F) : Nat → F
  | 0 => 0
  | Nat.succ k => m159_repeatedTrapCycleWork a b qA qB k + m159_quarticTrapCycle3Work a b qA qB

/-- Itoh-Abe / Gonzalez Discrete-Gradient constitutive voltage:
    `v_DG(q₀, q₁) = a ((q₀ + q₁) / 2) + (b / 4) ((q₀² + q₁²)(q₀ + q₁))`. -/
def m159_quarticDGVoltage {F : Type u} [OrderedField F] (a b q0 q1 : F) : F :=
  a * ((q0 + q1) / 2) + (b / 4) * ((sq q0 + sq q1) * (q0 + q1))

/-- Itoh-Abe Discrete-Gradient single-step input work `W_DG(q₀, q₁) = v_DG(q₀, q₁)(q₁ - q₀)`. -/
def m159_quarticDGWork {F : Type u} [OrderedField F] (a b q0 q1 : F) : F :=
  m159_quarticDGVoltage a b q0 q1 * (q1 - q0)

/-- Itoh-Abe Discrete-Gradient closed 3-step cycle work around `0 → q_A → q_B → 0`. -/
def m159_quarticDGCycle3Work {F : Type u} [OrderedField F] (a b qA qB : F) : F :=
  (m159_quarticDGWork a b 0 qA + m159_quarticDGWork a b qA qB) +
    m159_quarticDGWork a b qB 0

/-- Total nonlinear Hamiltonian energy of a coupled quartic ferroelectric LC tank:
    `H_NL(q, ψ) = U(q) + ψ² / (2 L)`. -/
def m159_nonlinearLCHamiltonian {F : Type u} [OrderedField F]
    (a b L : F) (s : m159_PhasePoint F) : F :=
  m159_quarticEnergy a b s.q + sq s.psi / (2 * L)

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (0 AXIOMS)
-- ============================================================================

private theorem m159_zero_lt_one {F : Type u} [OrderedField F] : (0 : F) < (1 : F) :=
  OrderedField.zero_lt_one

private theorem m159_three_ne_zero {F : Type u} [OrderedField F] : (3 : F) ≠ 0 :=
  ne_of_gt three_pos

private theorem m159_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m159_natF (a + b) : F) = m159_natF a + m159_natF b
  | 0 => by
      have h0 : (m159_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m159_natF (a + Nat.succ b) : F) = m159_natF (a + b) + 1 := rfl
      have hsb : (m159_natF (Nat.succ b) : F) = m159_natF b + 1 := rfl
      rw [hs, hsb, m159_natF_add a b, add_assoc]

private theorem m159_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m159_natF (a * b) : F) = m159_natF a * m159_natF b
  | 0 => by
      have h0 : (m159_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m159_natF (a * Nat.succ b) : F) = m159_natF (a * b + a) := rfl
      have hsb : (m159_natF (Nat.succ b) : F) = m159_natF b + 1 := rfl
      rw [hm, m159_natF_add (a * b) a, m159_natF_mul a b, hsb, mul_add, mul_one]

private theorem m159_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m159_natF (Nat.succ k)
  | 0 => by
      have h1 : (m159_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact m159_zero_lt_one
  | Nat.succ k =>
      add_pos (m159_natF_succ_pos k) m159_zero_lt_one

private theorem m159_div_self_one {F : Type u} [OrderedField F]
    {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m159_div_eq_iff {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) : a / b = c ↔ a = b * c := by
  constructor
  · intro h
    rw [← h, mul_div_cancel_left a hb]
  · intro h
    apply Eq.symm
    exact (eq_div_iff_mul_eq hb).mpr h.symm

private theorem m159_div_eq_div_iff {F : Type u} [OrderedField F]
    {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  have hL : (a / b) * (b * d) = a * d := by
    calc (a / b) * (b * d)
      _ = ((a / b) * b) * d := (mul_assoc (a / b) b d).symm
      _ = a * d := by rw [div_mul_cancel a hb]
  have hR : (c / d) * (b * d) = c * b := by
    calc (c / d) * (b * d)
      _ = (c / d) * (d * b) := by rw [mul_comm b d]
      _ = ((c / d) * d) * b := (mul_assoc (c / d) d b).symm
      _ = c * b := by rw [div_mul_cancel c hd]
  constructor
  · intro h
    rw [← hL, ← hR, h]
  · intro h
    apply eq_of_mul_right_cancel (mul_ne_zero hb hd)
    rw [hL, hR]
    exact h

private theorem m159_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m159_add_div_same {F : Type u} [OrderedField F]
    (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← add_mul, ← div_eq_mul_inv]

private theorem m159_sub_div_same {F : Type u} [OrderedField F]
    (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← sub_mul, ← div_eq_mul_inv]

private theorem m159_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m159_div_mul_div a a hb hb

private theorem m159_sq_add {F : Type u} [OrderedField F] (x y : F) :
    sq (x + y) = (sq x + 2 * (x * y)) + sq y := by
  unfold sq
  have h2 : (2 : F) * (x * y) = x * y + x * y := by
    show ((1 : F) + 1) * (x * y) = x * y + x * y
    rw [add_mul, one_mul]
  calc (x + y) * (x + y)
    _ = x * (x + y) + y * (x + y) := add_mul x y (x + y)
    _ = (x * x + x * y) + (y * x + y * y) := by rw [mul_add, mul_add]
    _ = (x * x + x * y) + (x * y + y * y) := by rw [mul_comm y x]
    _ = ((x * x + x * y) + x * y) + y * y := (add_assoc (x * x + x * y) (x * y) (y * y)).symm
    _ = (x * x + (x * y + x * y)) + y * y := by rw [add_assoc (x * x) (x * y) (x * y)]
    _ = (x * x + 2 * (x * y)) + y * y := by rw [← h2]

private theorem m159_sq_sub {F : Type u} [OrderedField F] (x y : F) :
    sq (x - y) = (sq x - 2 * (x * y)) + sq y := by
  rw [sub_eq_add_neg x y, m159_sq_add x (-y)]
  have hny : sq (-y) = sq y := by
    unfold sq
    exact neg_mul_neg y y
  rw [mul_neg x y, mul_neg 2 (x * y), ← sub_eq_add_neg (sq x) (2 * (x * y)), hny]

private theorem m159_diff_sq {F : Type u} [OrderedField F] (x y : F) :
    (x - y) * (x + y) = sq x - sq y := by
  unfold sq
  calc (x - y) * (x + y)
    _ = (x - y) * x + (x - y) * y := mul_add (x - y) x y
    _ = (x * x - y * x) + (x * y - y * y) := by rw [sub_mul, sub_mul]
    _ = (x * x - x * y) + (x * y - y * y) := by rw [mul_comm y x]
    _ = x * x - y * y := sub_add_sub_cancel (x * x) (x * y) (y * y)

private theorem m159_linear_midpoint_work {F : Type u} [OrderedField F]
    (a q0 q1 : F) :
    a * (((q0 + q1) / 2) * (q1 - q0)) = (a / 2) * sq q1 - (a / 2) * sq q0 := by
  rw [← mul_sub (a / 2) (sq q1) (sq q0), ← m159_diff_sq q1 q0, add_comm q0 q1,
      div_eq_mul_inv (q1 + q0) 2, mul_assoc (q1 + q0) (inv 2) (q1 - q0),
      mul_comm (inv 2) (q1 - q0), ← mul_assoc (q1 + q0) (q1 - q0) (inv 2),
      mul_comm (q1 + q0) (q1 - q0), ← mul_assoc a ((q1 - q0) * (q1 + q0)) (inv 2),
      mul_assoc a ((q1 - q0) * (q1 + q0)) (inv 2),
      mul_comm ((q1 - q0) * (q1 + q0)) (inv 2),
      ← mul_assoc a (inv 2) ((q1 - q0) * (q1 + q0)), ← div_eq_mul_inv a 2]

private theorem m159_diff_cube {F : Type u} [OrderedField F] (x y : F) :
    ((sq y + y * x) + sq x) * (x - y) = x * sq x - y * sq y := by
  unfold sq
  have h1 : (y * y + y * x) * (x - y) = (y * x) * x - y * (y * y) := by
    calc (y * y + y * x) * (x - y)
      _ = (y * y + y * x) * x - (y * y + y * x) * y := mul_sub _ x y
      _ = ((y * y) * x + (y * x) * x) - ((y * y) * y + (y * x) * y) := by
          rw [add_mul, add_mul]
      _ = ((y * x) * x + (y * y) * x) - ((y * x) * y + (y * y) * y) := by
          rw [add_comm ((y * y) * x) ((y * x) * x), add_comm ((y * y) * y) ((y * x) * y)]
      _ = ((y * x) * x + (y * y) * x) - ((y * y) * x + y * (y * y)) := by
          rw [mul_assoc y x y, mul_comm x y, ← mul_assoc y y x, mul_assoc y y y]
      _ = (((y * x) * x + (y * y) * x) - (y * y) * x) - y * (y * y) := by
          rw [sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (y * x) * x - y * (y * y) := by rw [add_sub_cancel]
  have h2 : (x * x) * (x - y) = x * (x * x) - (y * x) * x := by
    calc (x * x) * (x - y)
      _ = (x * x) * x - (x * x) * y := mul_sub (x * x) x y
      _ = x * (x * x) - (y * x) * x := by
          rw [mul_assoc x x x, mul_comm (x * x) y, ← mul_assoc y x x]
  calc ((y * y + y * x) + x * x) * (x - y)
    _ = (x * x) * (x - y) + (y * y + y * x) * (x - y) := by
        rw [add_mul, add_comm]
    _ = (x * (x * x) - (y * x) * x) + ((y * x) * x - y * (y * y)) := by rw [h1, h2]
    _ = x * (x * x) - y * (y * y) := sub_add_sub_cancel _ _ _

private theorem m159_diff_fourth {F : Type u} [OrderedField F] (x y : F) :
    ((sq y + sq x) * (y + x)) * (x - y) = sq (sq x) - sq (sq y) := by
  calc ((sq y + sq x) * (y + x)) * (x - y)
    _ = (sq x + sq y) * ((x - y) * (x + y)) := by
        rw [add_comm (sq y) (sq x), add_comm y x, mul_assoc (sq x + sq y) (x + y) (x - y),
            mul_comm (x + y) (x - y)]
    _ = (sq x - sq y) * (sq x + sq y) := by rw [m159_diff_sq x y, mul_comm]
    _ = sq (sq x) - sq (sq y) := m159_diff_sq (sq x) (sq y)

private theorem m159_cubic_sum_midpoint_defect {F : Type u} [OrderedField F] (q0 q1 : F) :
    (sq q0 + sq q1) * (q0 + q1) + sq (q1 - q0) * (q1 + q0) =
      2 * (q0 * sq q0 + q1 * sq q1) := by
  have hSumSq : (sq q0 + sq q1) + sq (q1 - q0) = 2 * ((sq q0 - q0 * q1) + sq q1) := by
    rw [m159_sq_sub q1 q0, mul_comm q1 q0]
    have hTwoX : ∀ (u : F), u + u = 2 * u := by
      intro u
      show u + u = ((1 : F) + 1) * u
      rw [add_mul, one_mul]
    calc (sq q0 + sq q1) + ((sq q1 - 2 * (q0 * q1)) + sq q0)
      _ = ((sq q0 + sq q0) - 2 * (q0 * q1)) + (sq q1 + sq q1) := by
          rw [sub_eq_add_neg (sq q1) (2 * (q0 * q1)),
              add_comm (sq q1 + -(2 * (q0 * q1))) (sq q0),
              add_add_add_comm (sq q0) (sq q1) (sq q0) (sq q1 + -(2 * (q0 * q1))),
              ← add_assoc (sq q1) (sq q1) (-(2 * (q0 * q1))),
              add_comm (sq q1 + sq q1) (-(2 * (q0 * q1))),
              ← add_assoc (sq q0 + sq q0) (-(2 * (q0 * q1))) (sq q1 + sq q1),
              ← sub_eq_add_neg (sq q0 + sq q0) (2 * (q0 * q1))]
      _ = (2 * sq q0 - 2 * (q0 * q1)) + 2 * sq q1 := by rw [hTwoX (sq q0), hTwoX (sq q1)]
      _ = 2 * ((sq q0 - q0 * q1) + sq q1) := by rw [← mul_sub, ← mul_add]
  have hSumCube : ((sq q0 - q0 * q1) + sq q1) * (q0 + q1) = q0 * sq q0 + q1 * sq q1 := by
    unfold sq
    have p1 : ((q0 * q0 - q0 * q1) + q1 * q1) * q0 =
        (q0 * (q0 * q0) - (q0 * q0) * q1) + (q0 * q1) * q1 := by
      rw [add_mul, sub_mul, mul_comm (q0 * q0) q0,
          mul_assoc q0 q1 q0, mul_comm q1 q0, ← mul_assoc q0 q0 q1,
          mul_comm (q1 * q1) q0, ← mul_assoc q0 q1 q1]
    have p2 : ((q0 * q0 - q0 * q1) + q1 * q1) * q1 =
        ((q0 * q0) * q1 - (q0 * q1) * q1) + q1 * (q1 * q1) := by
      rw [add_mul, sub_mul, mul_comm (q1 * q1) q1]
    rw [mul_add, p1, p2,
        add_add_add_comm (q0 * (q0 * q0) - (q0 * q0) * q1) ((q0 * q1) * q1)
          ((q0 * q0) * q1 - (q0 * q1) * q1) (q1 * (q1 * q1)),
        sub_add_sub_cancel (q0 * (q0 * q0)) ((q0 * q0) * q1) ((q0 * q1) * q1),
        sub_eq_add_neg (q0 * (q0 * q0)) ((q0 * q1) * q1),
        add_assoc (q0 * (q0 * q0)) (-((q0 * q1) * q1)) (((q0 * q1) * q1) + q1 * (q1 * q1)),
        ← add_assoc (-((q0 * q1) * q1)) ((q0 * q1) * q1) (q1 * (q1 * q1)),
        neg_add_cancel, zero_add]
  rw [add_comm q0 q1, ← add_mul, hSumSq, mul_assoc 2 _ (q1 + q0), add_comm q1 q0, hSumCube]

private theorem m159_four_eq_two_mul_two {F : Type u} [OrderedField F] :
    (4 : F) = 2 * 2 := by
  show ((1 : F) + 1) + (1 + 1) = (1 + 1) * (1 + 1)
  rw [mul_add, mul_one]

private theorem m159_six_eq_two_mul_three {F : Type u} [OrderedField F] :
    (m159_natF 6 : F) = 2 * 3 := by
  have h1 : (m159_natF 1 : F) = 1 := zero_add 1
  have h2 : (m159_natF 2 : F) = 2 := by
    have h : (m159_natF 2 : F) = m159_natF 1 + 1 := rfl
    rw [h, h1]
    rfl
  have h3 : (m159_natF 3 : F) = 3 := by
    have h : (m159_natF 3 : F) = m159_natF 2 + 1 := rfl
    rw [h, h2]
    rfl
  rw [← h2, ← h3, ← m159_natF_mul 2 3]

private theorem m159_bernoulli_pow {F : Type u} [OrderedField F]
    {alpha : F} (h_pos : (0 : F) < alpha) :
    ∀ K : Nat, 1 + m159_natF K * alpha ≤ m159_powF (1 + alpha) K
  | 0 => by
      have h0 : (m159_natF 0 : F) = 0 := rfl
      show 1 + m159_natF 0 * alpha ≤ 1
      rw [h0, zero_mul, add_zero]
      exact le_refl 1
  | Nat.succ k => by
      have ih := m159_bernoulli_pow h_pos k
      have h1a_pos : (0 : F) < 1 + alpha := add_pos m159_zero_lt_one h_pos
      have hm : (1 + alpha) * (1 + m159_natF k * alpha) ≤
          (1 + alpha) * m159_powF (1 + alpha) k := by
        apply hyst_sub_nonneg_iff.mp
        rw [← mul_sub]
        exact mul_nonneg (le_of_lt h1a_pos) (hyst_sub_nonneg_iff.mpr ih)
      have hExpand : (1 + alpha) * (1 + m159_natF k * alpha) =
          (1 + m159_natF (Nat.succ k) * alpha) + m159_natF k * sq alpha := by
        have hSucc : (m159_natF (Nat.succ k) : F) * alpha = m159_natF k * alpha + alpha := by
          have hs : (m159_natF (Nat.succ k) : F) = m159_natF k + 1 := rfl
          rw [hs, add_mul, one_mul]
        unfold sq
        rw [add_mul 1 alpha _, one_mul, mul_add alpha 1 (m159_natF k * alpha), mul_one,
            ← mul_assoc alpha (m159_natF k) alpha, mul_comm alpha (m159_natF k),
            mul_assoc (m159_natF k) alpha alpha,
            ← add_assoc (1 + m159_natF k * alpha) alpha (m159_natF k * (alpha * alpha)),
            add_assoc (1 : F) (m159_natF k * alpha) alpha, ← hSucc]
      have hNatNN : ∀ n : Nat, (0 : F) ≤ m159_natF n := by
        intro n
        cases n with
        | zero =>
          have h0 : (m159_natF 0 : F) = 0 := rfl
          rw [h0]
          exact le_refl 0
        | succ m => exact le_of_lt (m159_natF_succ_pos m)
      have hRemNN : (0 : F) ≤ m159_natF k * sq alpha :=
        mul_nonneg (hNatNN k) (sq_nonneg alpha)
      have hLow : 1 + m159_natF (Nat.succ k) * alpha ≤
          (1 + alpha) * (1 + m159_natF k * alpha) := by
        rw [hExpand]
        apply hyst_sub_nonneg_iff.mp
        rw [add_comm (1 + m159_natF (Nat.succ k) * alpha) (m159_natF k * sq alpha),
            add_sub_cancel]
        exact hRemNN
      exact hyst_le_trans hLow hm

private theorem m159_cubic_dg_work_eq {F : Type u} [OrderedField F]
    (a g q0 q1 : F) :
    m159_cubicDGWork a g q0 q1 = m159_cubicEnergy a g q1 - m159_cubicEnergy a g q0 := by
  unfold m159_cubicDGWork m159_cubicDGVoltage m159_cubicEnergy
  rw [add_mul, mul_assoc a ((q0 + q1) / 2) (q1 - q0),
      mul_assoc (g / 3) ((sq q0 + q0 * q1) + sq q1) (q1 - q0),
      m159_diff_cube q1 q0, m159_linear_midpoint_work a q0 q1,
      mul_sub (g / 3) (q1 * sq q1) (q0 * sq q0), sub_add_sub_comm]

private theorem m159_cubic_step_anomaly_eq {F : Type u} [OrderedField F]
    (a g q0 q1 : F) :
    (m159_cubicEnergy a g q1 - m159_cubicEnergy a g q0) - m159_cubicTrapWork a g q0 q1 =
      -((g / m159_natF 6) * ((q1 - q0) * sq (q1 - q0))) := by
  have h6ne : (m159_natF 6 : F) ≠ 0 := ne_of_gt (m159_natF_succ_pos 5)
  have hVdiff : m159_cubicTrapVoltage a g q0 q1 - m159_cubicDGVoltage a g q0 q1 =
      (g / m159_natF 6) * sq (q1 - q0) := by
    unfold m159_cubicTrapVoltage m159_cubicVoltage m159_cubicDGVoltage
    have hSplitTrap : ((a * q0 + g * sq q0) + (a * q1 + g * sq q1)) / 2 =
        a * ((q0 + q1) / 2) + (g / 2) * (sq q0 + sq q1) := by
      rw [add_add_add_comm (a * q0) (g * sq q0) (a * q1) (g * sq q1),
          ← mul_add a q0 q1, ← mul_add g (sq q0) (sq q1), ← m159_add_div_same,
          div_eq_mul_inv (a * (q0 + q1)) 2, mul_assoc a (q0 + q1) (inv 2),
          ← div_eq_mul_inv (q0 + q1) 2,
          div_eq_mul_inv (g * (sq q0 + sq q1)) 2, mul_assoc g (sq q0 + sq q1) (inv 2),
          mul_comm (sq q0 + sq q1) (inv 2), ← mul_assoc g (inv 2) (sq q0 + sq q1),
          ← div_eq_mul_inv g 2]
    have hCancelA : (a * ((q0 + q1) / 2) + (g / 2) * (sq q0 + sq q1)) -
        (a * ((q0 + q1) / 2) + (g / 3) * ((sq q0 + q0 * q1) + sq q1)) =
        (g / 2) * (sq q0 + sq q1) - (g / 3) * ((sq q0 + q0 * q1) + sq q1) := by
      rw [add_comm (a * ((q0 + q1) / 2)) ((g / 2) * (sq q0 + sq q1)),
          add_comm (a * ((q0 + q1) / 2)) ((g / 3) * ((sq q0 + q0 * q1) + sq q1)),
          sub_eq_add_neg, neg_add,
          add_add_add_comm ((g / 2) * (sq q0 + sq q1)) (a * ((q0 + q1) / 2))
            (-((g / 3) * ((sq q0 + q0 * q1) + sq q1))) (-(a * ((q0 + q1) / 2))),
          add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [hSplitTrap, hCancelA]
    apply eq_of_mul_right_cancel h6ne
    have hR : ((g / m159_natF 6) * sq (q1 - q0)) * m159_natF 6 = g * sq (q1 - q0) := by
      rw [mul_comm ((g / m159_natF 6) * sq (q1 - q0)) (m159_natF 6),
          ← mul_assoc (m159_natF 6) (g / m159_natF 6) (sq (q1 - q0)),
          mul_div_cancel_left g h6ne]
    have hL1 : ((g / 2) * (sq q0 + sq q1)) * m159_natF 6 = g * (3 * (sq q0 + sq q1)) := by
      rw [m159_six_eq_two_mul_three,
          mul_comm ((g / 2) * (sq q0 + sq q1)) (2 * 3),
          mul_assoc 2 3 ((g / 2) * (sq q0 + sq q1)),
          mul_comm 3 ((g / 2) * (sq q0 + sq q1)),
          ← mul_assoc 2 ((g / 2) * (sq q0 + sq q1)) 3,
          ← mul_assoc 2 (g / 2) (sq q0 + sq q1), mul_div_cancel_left g two_ne_zero,
          mul_comm (g * (sq q0 + sq q1)) 3, ← mul_assoc 3 g (sq q0 + sq q1),
          mul_comm 3 g, mul_assoc g 3 (sq q0 + sq q1)]
    have hL2 : ((g / 3) * ((sq q0 + q0 * q1) + sq q1)) * m159_natF 6 =
        g * (2 * ((sq q0 + q0 * q1) + sq q1)) := by
      rw [m159_six_eq_two_mul_three, mul_comm (2 : F) 3,
          mul_comm ((g / 3) * ((sq q0 + q0 * q1) + sq q1)) (3 * 2),
          mul_assoc 3 2 ((g / 3) * ((sq q0 + q0 * q1) + sq q1)),
          mul_comm 2 ((g / 3) * ((sq q0 + q0 * q1) + sq q1)),
          ← mul_assoc 3 ((g / 3) * ((sq q0 + q0 * q1) + sq q1)) 2,
          ← mul_assoc 3 (g / 3) ((sq q0 + q0 * q1) + sq q1),
          mul_div_cancel_left g m159_three_ne_zero,
          mul_comm (g * ((sq q0 + q0 * q1) + sq q1)) 2,
          ← mul_assoc 2 g _, mul_comm 2 g, mul_assoc g 2 _]
    rw [sub_mul, hR, hL1, hL2, ← mul_sub]
    apply congrArg (fun z => g * z)
    rw [m159_sq_sub q1 q0, mul_comm q1 q0]
    have h3x : ∀ u : F, 3 * u = (2 * u) + u := by
      intro u
      show ((2 : F) + 1) * u = (2 * u) + u
      rw [add_mul, one_mul]
    rw [mul_add 3 (sq q0) (sq q1), h3x (sq q0), h3x (sq q1),
        mul_add 2 (sq q0 + q0 * q1) (sq q1), mul_add 2 (sq q0) (q0 * q1),
        add_add_add_comm (2 * sq q0) (sq q0) (2 * sq q1) (sq q1),
        add_comm (2 * sq q0 + 2 * sq q1) (sq q0 + sq q1),
        sub_eq_add_neg, neg_add, neg_add,
        add_assoc (-(2 * sq q0)) (-(2 * (q0 * q1))) (-(2 * sq q1)),
        add_comm (-(2 * (q0 * q1))) (-(2 * sq q1)),
        ← add_assoc (-(2 * sq q0)) (-(2 * sq q1)) (-(2 * (q0 * q1))),
        ← neg_add (2 * sq q0) (2 * sq q1),
        add_assoc (sq q0 + sq q1) (2 * sq q0 + 2 * sq q1) _,
        ← add_assoc (2 * sq q0 + 2 * sq q1) (-(2 * sq q0 + 2 * sq q1)) (-(2 * (q0 * q1))),
        add_neg_cancel, zero_add, add_comm (sq q0) (sq q1),
        add_assoc (sq q1) (sq q0) (-(2 * (q0 * q1))),
        add_comm (sq q0) (-(2 * (q0 * q1))),
        ← add_assoc (sq q1) (-(2 * (q0 * q1))) (sq q0), ← sub_eq_add_neg]
  rw [← m159_cubic_dg_work_eq a g q0 q1]
  unfold m159_cubicDGWork m159_cubicTrapWork
  rw [← sub_mul, ← neg_sub (m159_cubicTrapVoltage a g q0 q1) (m159_cubicDGVoltage a g q0 q1),
      hVdiff, neg_mul, mul_assoc (g / m159_natF 6) (sq (q1 - q0)) (q1 - q0),
      mul_comm (sq (q1 - q0)) (q1 - q0)]

-- ============================================================================
-- THEOREM 1: FORWARD EULER UNIVERSAL SINGLE-STEP ENERGY CREATION & AREA GROWTH
-- ============================================================================
/-- On a lossless LC oscillator (`L > 0, C > 0, R = 0`), explicit Forward Euler creates
    artificial stored electromagnetic energy at every step (`2E₁ - 2E₀ = (dt²/(L C)) · 2E₀ > 0`)
    and inflates phase-space symplectic 2-form area by `det(J_FE) = 1 + dt²/(L C) > 1`. -/
theorem m159_forward_euler_single_step_energy_creation {F : Type u} [OrderedField F]
    {L C : F} (hL : (0 : F) < L) (hC : (0 : F) < C) (dt : F) (s0 : m159_PhasePoint F) :
    let s1 := m159_forwardEulerStep L C dt s0
    let alpha := m159_eulerCourantSq L C dt
    m159_twiceLCEnergy L C s1 = (1 + alpha) * m159_twiceLCEnergy L C s0 ∧
    m159_twiceLCEnergy L C s1 - m159_twiceLCEnergy L C s0 =
      alpha * m159_twiceLCEnergy L C s0 ∧
    ((0 : F) < dt → (0 : F) < m159_twiceLCEnergy L C s0 →
      m159_twiceLCEnergy L C s0 < m159_twiceLCEnergy L C s1 ∧
      (1 : F) < m159_forwardEulerDet L C dt) ∧
    (∀ u w : m159_PhasePoint F,
      m159_symplecticForm (m159_forwardEulerStep L C dt u)
        (m159_forwardEulerStep L C dt w) =
        m159_forwardEulerDet L C dt * m159_symplecticForm u w) := by
  intro s1 alpha
  have hLne : L ≠ 0 := ne_of_gt hL
  have hCne : C ≠ 0 := ne_of_gt hC
  have hLCne : L * C ≠ 0 := mul_ne_zero hLne hCne
  have hCross1 : (2 * (s0.q * ((dt / L) * s0.psi))) / C =
      ((2 * dt) * (s0.q * s0.psi)) / (L * C) := by
    apply (m159_div_eq_div_iff hCne hLCne).mpr
    calc (2 * (s0.q * ((dt / L) * s0.psi))) * (L * C)
      _ = ((L * (dt / L)) * (2 * (s0.q * s0.psi))) * C := by
          rw [← mul_assoc (2 * (s0.q * ((dt / L) * s0.psi))) L C,
              mul_comm (2 * (s0.q * ((dt / L) * s0.psi))) L,
              mul_comm (dt / L) s0.psi, ← mul_assoc s0.q s0.psi (dt / L),
              mul_comm (s0.q * s0.psi) (dt / L),
              ← mul_assoc 2 (dt / L) (s0.q * s0.psi), mul_comm 2 (dt / L),
              mul_assoc (dt / L) 2 (s0.q * s0.psi), ← mul_assoc L (dt / L) _]
      _ = ((2 * dt) * (s0.q * s0.psi)) * C := by
          rw [mul_div_cancel_left dt hLne, ← mul_assoc dt 2 _, mul_comm dt 2]
  have hCross2 : (2 * (s0.psi * ((dt / C) * s0.q))) / L =
      ((2 * dt) * (s0.q * s0.psi)) / (L * C) := by
    apply (m159_div_eq_div_iff hLne hLCne).mpr
    calc (2 * (s0.psi * ((dt / C) * s0.q))) * (L * C)
      _ = ((C * (dt / C)) * (2 * (s0.q * s0.psi))) * L := by
          rw [mul_comm L C, ← mul_assoc (2 * (s0.psi * ((dt / C) * s0.q))) C L,
              mul_comm (2 * (s0.psi * ((dt / C) * s0.q))) C,
              mul_comm s0.psi ((dt / C) * s0.q),
              mul_assoc (dt / C) s0.q s0.psi,
              ← mul_assoc 2 (dt / C) (s0.q * s0.psi), mul_comm 2 (dt / C),
              mul_assoc (dt / C) 2 (s0.q * s0.psi), ← mul_assoc C (dt / C) _]
      _ = ((2 * dt) * (s0.q * s0.psi)) * L := by
          rw [mul_div_cancel_left dt hCne, ← mul_assoc dt 2 _, mul_comm dt 2]
  have hQuad1 : sq ((dt / L) * s0.psi) / C = alpha * (sq s0.psi / L) := by
    unfold alpha m159_eulerCourantSq
    rw [m159_div_mul_div (sq dt) (sq s0.psi) hLCne hLne]
    apply (m159_div_eq_div_iff hCne (mul_ne_zero hLCne hLne)).mpr
    unfold sq
    calc (((dt / L) * s0.psi) * ((dt / L) * s0.psi)) * ((L * C) * L)
      _ = (((L * (dt / L)) * (L * (dt / L))) * (s0.psi * s0.psi)) * C := by
          rw [mul_comm L C, mul_assoc C L L,
              ← mul_assoc (((dt / L) * s0.psi) * ((dt / L) * s0.psi)) C (L * L),
              mul_comm (((dt / L) * s0.psi) * ((dt / L) * s0.psi)) C,
              mul_assoc C (((dt / L) * s0.psi) * ((dt / L) * s0.psi)) (L * L),
              mul_comm C _,
              mul_mul_mul_comm (dt / L) s0.psi (dt / L) s0.psi,
              mul_comm ((dt / L) * (dt / L)) (s0.psi * s0.psi),
              mul_assoc (s0.psi * s0.psi) ((dt / L) * (dt / L)) (L * L),
              mul_comm (s0.psi * s0.psi) _,
              mul_mul_mul_comm (dt / L) (dt / L) L L,
              mul_comm (dt / L) L]
      _ = ((dt * dt) * (s0.psi * s0.psi)) * C := by rw [mul_div_cancel_left dt hLne]
  have hQuad2 : sq ((dt / C) * s0.q) / L = alpha * (sq s0.q / C) := by
    unfold alpha m159_eulerCourantSq
    rw [m159_div_mul_div (sq dt) (sq s0.q) hLCne hCne]
    apply (m159_div_eq_div_iff hLne (mul_ne_zero hLCne hCne)).mpr
    unfold sq
    calc (((dt / C) * s0.q) * ((dt / C) * s0.q)) * ((L * C) * C)
      _ = (((C * (dt / C)) * (C * (dt / C))) * (s0.q * s0.q)) * L := by
          rw [mul_assoc L C C,
              ← mul_assoc (((dt / C) * s0.q) * ((dt / C) * s0.q)) L (C * C),
              mul_comm (((dt / C) * s0.q) * ((dt / C) * s0.q)) L,
              mul_assoc L (((dt / C) * s0.q) * ((dt / C) * s0.q)) (C * C),
              mul_comm L _,
              mul_mul_mul_comm (dt / C) s0.q (dt / C) s0.q,
              mul_comm ((dt / C) * (dt / C)) (s0.q * s0.q),
              mul_assoc (s0.q * s0.q) ((dt / C) * (dt / C)) (C * C),
              mul_comm (s0.q * s0.q) _,
              mul_mul_mul_comm (dt / C) (dt / C) C C,
              mul_comm (dt / C) C]
      _ = ((dt * dt) * (s0.q * s0.q)) * L := by rw [mul_div_cancel_left dt hCne]
  have hEnergyEq : m159_twiceLCEnergy L C s1 = (1 + alpha) * m159_twiceLCEnergy L C s0 := by
    unfold m159_twiceLCEnergy s1 m159_forwardEulerStep
    show sq (s0.q + (dt / L) * s0.psi) / C + sq (s0.psi - (dt / C) * s0.q) / L =
      (1 + alpha) * (sq s0.q / C + sq s0.psi / L)
    rw [m159_sq_add s0.q ((dt / L) * s0.psi), m159_sq_sub s0.psi ((dt / C) * s0.q),
        ← m159_add_div_same (sq s0.q + 2 * (s0.q * ((dt / L) * s0.psi)))
            (sq ((dt / L) * s0.psi)) C,
        ← m159_add_div_same (sq s0.psi - 2 * (s0.psi * ((dt / C) * s0.q)))
            (sq ((dt / C) * s0.q)) L,
        ← m159_add_div_same (sq s0.q) (2 * (s0.q * ((dt / L) * s0.psi))) C,
        ← m159_sub_div_same (sq s0.psi) (2 * (s0.psi * ((dt / C) * s0.q))) L,
        hCross1, hCross2, hQuad1, hQuad2]
    let Eq0 := sq s0.q / C
    let Ep0 := sq s0.psi / L
    let X := ((2 * dt) * (s0.q * s0.psi)) / (L * C)
    show ((Eq0 + X) + alpha * Ep0) + ((Ep0 - X) + alpha * Eq0) = (1 + alpha) * (Eq0 + Ep0)
    calc ((Eq0 + X) + alpha * Ep0) + ((Ep0 - X) + alpha * Eq0)
      _ = ((Eq0 + X) + (Ep0 - X)) + (alpha * Ep0 + alpha * Eq0) :=
          add_add_add_comm (Eq0 + X) (alpha * Ep0) (Ep0 - X) (alpha * Eq0)
      _ = (Eq0 + Ep0) + alpha * (Eq0 + Ep0) := by
          rw [sub_eq_add_neg Ep0 X, add_add_add_comm Eq0 X Ep0 (-X),
              add_neg_cancel, add_zero, add_comm (alpha * Ep0) (alpha * Eq0), ← mul_add]
      _ = (1 + alpha) * (Eq0 + Ep0) := by rw [add_mul, one_mul]
  have hDiff : m159_twiceLCEnergy L C s1 - m159_twiceLCEnergy L C s0 =
      alpha * m159_twiceLCEnergy L C s0 := by
    rw [hEnergyEq, add_mul, one_mul, add_comm (m159_twiceLCEnergy L C s0) _, add_sub_cancel]
  have hStrict : (0 : F) < dt → (0 : F) < m159_twiceLCEnergy L C s0 →
      m159_twiceLCEnergy L C s0 < m159_twiceLCEnergy L C s1 ∧
      (1 : F) < m159_forwardEulerDet L C dt := by
    intro hdt hE0
    have hAlphaPos : (0 : F) < alpha :=
      div_pos (sq_pos_of_ne_zero (ne_of_gt hdt)) (OrderedField.mul_pos hL hC)
    have hEinc : m159_twiceLCEnergy L C s0 < m159_twiceLCEnergy L C s1 := by
      apply lt_of_sub_pos
      rw [hDiff]
      exact OrderedField.mul_pos hAlphaPos hE0
    have hDetGt1 : (1 : F) < m159_forwardEulerDet L C dt := by
      unfold m159_forwardEulerDet
      apply lt_of_sub_pos
      show (0 : F) < (1 + alpha) - 1
      rw [add_comm (1 : F) alpha, add_sub_cancel]
      exact hAlphaPos
    exact ⟨hEinc, hDetGt1⟩
  have hSymp : ∀ u w : m159_PhasePoint F,
      m159_symplecticForm (m159_forwardEulerStep L C dt u)
        (m159_forwardEulerStep L C dt w) =
        m159_forwardEulerDet L C dt * m159_symplecticForm u w := by
    intro u w
    unfold m159_symplecticForm m159_forwardEulerStep m159_forwardEulerDet m159_eulerCourantSq
    have hDtProd : (dt / L) * (dt / C) = sq dt / (L * C) := by
      unfold sq
      exact m159_div_mul_div dt dt hLne hCne
    show (u.q + (dt / L) * u.psi) * (w.psi - (dt / C) * w.q) -
        (u.psi - (dt / C) * u.q) * (w.q + (dt / L) * w.psi) =
      (1 + sq dt / (L * C)) * (u.q * w.psi - u.psi * w.q)
    let a := dt / L
    let c := dt / C
    have p1 : (u.q + a * u.psi) * (w.psi - c * w.q) =
        (u.q * w.psi + (a * u.psi) * w.psi) - (c * (u.q * w.q) + (a * c) * (u.psi * w.q)) := by
      rw [mul_sub, add_mul, add_mul,
          ← mul_assoc u.q c w.q, mul_comm u.q c, mul_assoc c u.q w.q,
          mul_mul_mul_comm a u.psi c w.q]
    have p2 : (u.psi - c * u.q) * (w.q + a * w.psi) =
        (u.psi * w.q + (a * u.psi) * w.psi) - (c * (u.q * w.q) + (a * c) * (u.q * w.psi)) := by
      rw [mul_add, sub_mul, sub_mul,
          ← mul_assoc u.psi a w.psi, mul_comm u.psi a,
          mul_assoc c u.q w.q, mul_mul_mul_comm c u.q a w.psi, mul_comm c a,
          sub_add_sub_comm]
    have hCancelMid : ∀ (x y m : F), (x + m) - (y + m) = x - y := by
      intro x y m
      rw [sub_eq_add_neg, neg_add, add_add_add_comm x m (-y) (-m),
          add_neg_cancel, add_zero, ← sub_eq_add_neg]
    have hSubFlip : ∀ (p q r s : F), (p - q) - (r - s) = (p + s) - (r + q) := by
      intro p q r s
      rw [sub_eq_add_neg (p - q) (r - s), neg_sub r s, sub_eq_add_neg p q,
          sub_eq_add_neg s r, add_add_add_comm p (-q) s (-r),
          ← neg_add q r, add_comm q r, ← sub_eq_add_neg]
    rw [p1, p2, hSubFlip,
        add_comm (c * (u.q * w.q)) ((a * c) * (u.psi * w.q)),
        ← add_assoc (u.psi * w.q + (a * u.psi) * w.psi) ((a * c) * (u.psi * w.q)) (c * (u.q * w.q)),
        add_assoc (u.q * w.psi) ((a * u.psi) * w.psi) (c * (u.q * w.q) + (a * c) * (u.q * w.psi)),
        ← add_assoc ((a * u.psi) * w.psi) (c * (u.q * w.q)) ((a * c) * (u.q * w.psi)),
        add_comm (((a * u.psi) * w.psi) + c * (u.q * w.q)) ((a * c) * (u.q * w.psi)),
        ← add_assoc (u.q * w.psi) ((a * c) * (u.q * w.psi)) _,
        add_comm (u.psi * w.q) ((a * u.psi) * w.psi),
        add_assoc ((a * u.psi) * w.psi) (u.psi * w.q) ((a * c) * (u.psi * w.q)),
        add_comm ((a * u.psi) * w.psi) (u.psi * w.q + (a * c) * (u.psi * w.q)),
        add_assoc (u.psi * w.q + (a * c) * (u.psi * w.q)) ((a * u.psi) * w.psi) (c * (u.q * w.q)),
        hCancelMid,
        add_mul 1 (sq dt / (L * C)) _, one_mul, mul_sub, sub_add_sub_comm, hDtProd]
  exact ⟨hEnergyEq, hDiff, hStrict, hSymp⟩

-- ============================================================================
-- THEOREM 2: FORWARD EULER `K`-STEP EXPONENTIAL EXPLOSION & BERNOULLI LOWER BOUND
-- ============================================================================
/-- After `K` steps of Forward Euler on a lossless LC tank (`L > 0, C > 0`), stored
    twice-energy grows geometrically as `(1 + dt²/(L C))^K · 2E₀` and satisfies the
    unbounded linear Bernoulli floor `(1 + K · dt²/(L C)) · 2E₀ ≤ 2E_K`. -/
theorem m159_forward_euler_multistep_exponential_explosion {F : Type u} [OrderedField F]
    {L C : F} (hL : (0 : F) < L) (hC : (0 : F) < C) (dt : F)
    (s0 : m159_PhasePoint F) (K : Nat) :
    let alpha := m159_eulerCourantSq L C dt
    m159_twiceLCEnergy L C (m159_forwardEulerTraj L C dt s0 K) =
      m159_powF (1 + alpha) K * m159_twiceLCEnergy L C s0 ∧
    ((0 : F) < dt → (0 : F) ≤ m159_twiceLCEnergy L C s0 →
      (1 + m159_natF K * alpha) * m159_twiceLCEnergy L C s0 ≤
        m159_twiceLCEnergy L C (m159_forwardEulerTraj L C dt s0 K)) := by
  intro alpha
  have hPow : ∀ n : Nat,
      m159_twiceLCEnergy L C (m159_forwardEulerTraj L C dt s0 n) =
        m159_powF (1 + alpha) n * m159_twiceLCEnergy L C s0 := by
    intro n
    induction n with
    | zero =>
      show m159_twiceLCEnergy L C s0 = 1 * m159_twiceLCEnergy L C s0
      exact (one_mul _).symm
    | succ k ih =>
      have hStep := (m159_forward_euler_single_step_energy_creation hL hC dt
        (m159_forwardEulerTraj L C dt s0 k)).1
      show m159_twiceLCEnergy L C
          (m159_forwardEulerStep L C dt (m159_forwardEulerTraj L C dt s0 k)) =
        ((1 + alpha) * m159_powF (1 + alpha) k) * m159_twiceLCEnergy L C s0
      rw [hStep, ih, ← mul_assoc]
  have hFloor : (0 : F) < dt → (0 : F) ≤ m159_twiceLCEnergy L C s0 →
      (1 + m159_natF K * alpha) * m159_twiceLCEnergy L C s0 ≤
        m159_twiceLCEnergy L C (m159_forwardEulerTraj L C dt s0 K) := by
    intro hdt hE0nn
    rw [hPow K]
    have hAlphaPos : (0 : F) < alpha :=
      div_pos (sq_pos_of_ne_zero (ne_of_gt hdt)) (OrderedField.mul_pos hL hC)
    have hBern := m159_bernoulli_pow hAlphaPos K
    apply hyst_sub_nonneg_iff.mp
    rw [← sub_mul]
    exact mul_nonneg (hyst_sub_nonneg_iff.mpr hBern) hE0nn
  exact ⟨hPow K, hFloor⟩

-- ============================================================================
-- THEOREM 3: BACKWARD EULER IMPLICIT SOLVER & ARTIFICIAL ENERGY DESTRUCTION
-- ============================================================================
/-- Implicit Backward Euler (`q₁ - q₀ = (dt/L) ψ₁`, `ψ₁ - ψ₀ = -(dt/C) q₁`) on a lossless
    LC oscillator (`L > 0, C > 0, R = 0`) is uniquely solved by `m159_backwardEulerStep`,
    destroys stored energy at every step (`2E₁ - 2E₀ = -(α / (1 + α)) · 2E₀ < 0`), and
    contracts phase-space symplectic area by `det(J_BE) = 1 / (1 + α) < 1`. -/
theorem m159_backward_euler_implicit_solver_and_energy_destruction
    {F : Type u} [OrderedField F] {L C : F}
    (hL : (0 : F) < L) (hC : (0 : F) < C) (dt : F) (s0 : m159_PhasePoint F) :
    let s1 := m159_backwardEulerStep L C dt s0
    let alpha := m159_eulerCourantSq L C dt
    (s1.q - s0.q = (dt / L) * s1.psi ∧ s1.psi - s0.psi = -((dt / C) * s1.q)) ∧
    m159_twiceLCEnergy L C s1 = m159_twiceLCEnergy L C s0 / (1 + alpha) ∧
    m159_twiceLCEnergy L C s1 - m159_twiceLCEnergy L C s0 =
      -((alpha / (1 + alpha)) * m159_twiceLCEnergy L C s0) ∧
    ((0 : F) < dt → (0 : F) < m159_twiceLCEnergy L C s0 →
      m159_twiceLCEnergy L C s1 < m159_twiceLCEnergy L C s0 ∧
      m159_backwardEulerDet L C dt < 1) ∧
    (∀ u w : m159_PhasePoint F,
      m159_symplecticForm (m159_backwardEulerStep L C dt u)
        (m159_backwardEulerStep L C dt w) =
        m159_backwardEulerDet L C dt * m159_symplecticForm u w) := by
  intro s1 alpha
  have hLne : L ≠ 0 := ne_of_gt hL
  have hCne : C ≠ 0 := ne_of_gt hC
  have hAlphaNN : (0 : F) ≤ alpha := by
    unfold alpha m159_eulerCourantSq
    rw [div_eq_mul_inv]
    exact mul_nonneg (sq_nonneg dt) (le_of_lt (inv_pos (OrderedField.mul_pos hL hC)))
  have hDenPos : (0 : F) < 1 + alpha := add_pos_of_pos_of_nonneg m159_zero_lt_one hAlphaNN
  have hDenNe : 1 + alpha ≠ 0 := ne_of_gt hDenPos
  have hDtProd : (dt / L) * (dt / C) = alpha := by
    unfold alpha m159_eulerCourantSq sq
    exact m159_div_mul_div dt dt hLne hCne
  have hImpQ : s1.q - s0.q = (dt / L) * s1.psi := by
    apply eq_of_mul_right_cancel hDenNe
    show ((s0.q + (dt / L) * s0.psi) / (1 + alpha) - s0.q) * (1 + alpha) =
      ((dt / L) * ((s0.psi - (dt / C) * s0.q) / (1 + alpha))) * (1 + alpha)
    rw [sub_mul, div_mul_cancel _ hDenNe, mul_assoc (dt / L) _ (1 + alpha),
        div_mul_cancel _ hDenNe, mul_add s0.q 1 alpha, mul_one,
        mul_sub (dt / L) s0.psi ((dt / C) * s0.q),
        ← mul_assoc (dt / L) (dt / C) s0.q, hDtProd, mul_comm alpha s0.q,
        sub_eq_add_neg (s0.q + (dt / L) * s0.psi) (s0.q + s0.q * alpha),
        neg_add, add_add_add_comm s0.q ((dt / L) * s0.psi) (-s0.q) (-(s0.q * alpha)),
        add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have hImpPsi : s1.psi - s0.psi = -((dt / C) * s1.q) := by
    apply eq_of_mul_right_cancel hDenNe
    show ((s0.psi - (dt / C) * s0.q) / (1 + alpha) - s0.psi) * (1 + alpha) =
      (-((dt / C) * ((s0.q + (dt / L) * s0.psi) / (1 + alpha)))) * (1 + alpha)
    rw [sub_mul, div_mul_cancel _ hDenNe, neg_mul, mul_assoc (dt / C) _ (1 + alpha),
        div_mul_cancel _ hDenNe, mul_add s0.psi 1 alpha, mul_one,
        mul_add (dt / C) s0.q ((dt / L) * s0.psi),
        ← mul_assoc (dt / C) (dt / L) s0.psi, mul_comm (dt / C) (dt / L), hDtProd,
        mul_comm alpha s0.psi, neg_add,
        sub_eq_add_neg (s0.psi - (dt / C) * s0.q) (s0.psi + s0.psi * alpha),
        sub_eq_add_neg s0.psi ((dt / C) * s0.q),
        neg_add s0.psi (s0.psi * alpha),
        add_add_add_comm s0.psi (-((dt / C) * s0.q)) (-s0.psi) (-(s0.psi * alpha)),
        add_neg_cancel, zero_add]
  have hFEStep := m159_forward_euler_single_step_energy_creation hL hC dt s0
  have hScaleDiv : ∀ (z d k : F), d ≠ 0 → k ≠ 0 → sq (z / d) / k = (sq z / k) / sq d := by
    intro z d k hd hk
    rw [m159_sq_div z hd]
    apply (m159_div_eq_iff hk).mpr
    apply Eq.symm
    calc k * ((sq z / k) / sq d)
      _ = (k * (sq z / k)) / sq d := by
          rw [div_eq_mul_inv (sq z / k) (sq d), ← mul_assoc k (sq z / k) _, ← div_eq_mul_inv]
      _ = sq z / sq d := by rw [mul_div_cancel_left (sq z) hk]
  have hEnergyEq : m159_twiceLCEnergy L C s1 = m159_twiceLCEnergy L C s0 / (1 + alpha) := by
    have h1 : m159_twiceLCEnergy L C s1 =
        m159_twiceLCEnergy L C (m159_forwardEulerStep L C dt s0) / sq (1 + alpha) := by
      unfold m159_twiceLCEnergy s1 m159_backwardEulerStep m159_forwardEulerStep
      show sq ((s0.q + (dt / L) * s0.psi) / (1 + alpha)) / C +
          sq ((s0.psi - (dt / C) * s0.q) / (1 + alpha)) / L =
        (sq (s0.q + (dt / L) * s0.psi) / C + sq (s0.psi - (dt / C) * s0.q) / L) / sq (1 + alpha)
      rw [hScaleDiv _ (1 + alpha) C hDenNe hCne, hScaleDiv _ (1 + alpha) L hDenNe hLne,
          m159_add_div_same]
    rw [h1, hFEStep.1]
    unfold sq
    apply (m159_div_eq_div_iff (mul_ne_zero hDenNe hDenNe) hDenNe).mpr
    calc ((1 + alpha) * m159_twiceLCEnergy L C s0) * (1 + alpha)
      _ = (m159_twiceLCEnergy L C s0 * (1 + alpha)) * (1 + alpha) := by
          rw [mul_comm (1 + alpha) (m159_twiceLCEnergy L C s0)]
      _ = m159_twiceLCEnergy L C s0 * ((1 + alpha) * (1 + alpha)) :=
          mul_assoc (m159_twiceLCEnergy L C s0) (1 + alpha) (1 + alpha)
  have hDiff : m159_twiceLCEnergy L C s1 - m159_twiceLCEnergy L C s0 =
      -((alpha / (1 + alpha)) * m159_twiceLCEnergy L C s0) := by
    rw [hEnergyEq]
    apply eq_of_mul_right_cancel hDenNe
    rw [sub_mul, div_mul_cancel _ hDenNe, neg_mul,
        mul_comm (alpha / (1 + alpha)) (m159_twiceLCEnergy L C s0),
        mul_assoc (m159_twiceLCEnergy L C s0) (alpha / (1 + alpha)) (1 + alpha),
        div_mul_cancel _ hDenNe, mul_add (m159_twiceLCEnergy L C s0) 1 alpha, mul_one,
        sub_eq_add_neg (m159_twiceLCEnergy L C s0)
          (m159_twiceLCEnergy L C s0 + m159_twiceLCEnergy L C s0 * alpha),
        neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have hStrict : (0 : F) < dt → (0 : F) < m159_twiceLCEnergy L C s0 →
      m159_twiceLCEnergy L C s1 < m159_twiceLCEnergy L C s0 ∧
      m159_backwardEulerDet L C dt < 1 := by
    intro hdt hE0
    have hAlphaPos : (0 : F) < alpha :=
      div_pos (sq_pos_of_ne_zero (ne_of_gt hdt)) (OrderedField.mul_pos hL hC)
    have hEdec : m159_twiceLCEnergy L C s1 < m159_twiceLCEnergy L C s0 := by
      apply lt_of_sub_pos
      rw [← neg_sub (m159_twiceLCEnergy L C s1) (m159_twiceLCEnergy L C s0), hDiff, neg_neg]
      exact OrderedField.mul_pos (div_pos hAlphaPos hDenPos) hE0
    have hDetLt1 : m159_backwardEulerDet L C dt < 1 := by
      unfold m159_backwardEulerDet
      apply lt_of_sub_pos
      have hSub : (1 : F) - (1 : F) / (1 + alpha) = alpha / (1 + alpha) := by
        calc (1 : F) - (1 : F) / (1 + alpha)
          _ = (1 + alpha) / (1 + alpha) - (1 : F) / (1 + alpha) := by
              rw [m159_div_self_one hDenNe]
          _ = ((1 + alpha) - 1) / (1 + alpha) := m159_sub_div_same (1 + alpha) 1 (1 + alpha)
          _ = alpha / (1 + alpha) := by rw [add_comm (1 : F) alpha, add_sub_cancel]
      rw [hSub]
      exact div_pos hAlphaPos hDenPos
    exact ⟨hEdec, hDetLt1⟩
  have hSymp : ∀ u w : m159_PhasePoint F,
      m159_symplecticForm (m159_backwardEulerStep L C dt u)
        (m159_backwardEulerStep L C dt w) =
        m159_backwardEulerDet L C dt * m159_symplecticForm u w := by
    intro u w
    have hFESymp := hFEStep.2.2.2 u w
    unfold m159_symplecticForm m159_backwardEulerStep m159_backwardEulerDet
    show ((u.q + (dt / L) * u.psi) / (1 + alpha)) * ((w.psi - (dt / C) * w.q) / (1 + alpha)) -
        ((u.psi - (dt / C) * u.q) / (1 + alpha)) * ((w.q + (dt / L) * w.psi) / (1 + alpha)) =
      ((1 : F) / (1 + alpha)) * (u.q * w.psi - u.psi * w.q)
    rw [m159_div_mul_div _ _ hDenNe hDenNe, m159_div_mul_div _ _ hDenNe hDenNe,
        m159_sub_div_same]
    show m159_symplecticForm (m159_forwardEulerStep L C dt u)
        (m159_forwardEulerStep L C dt w) / ((1 + alpha) * (1 + alpha)) =
      ((1 : F) / (1 + alpha)) * m159_symplecticForm u w
    rw [hFESymp]
    unfold m159_forwardEulerDet
    apply (m159_div_eq_iff (mul_ne_zero hDenNe hDenNe)).mpr
    apply Eq.symm
    calc ((1 + alpha) * (1 + alpha)) * (((1 : F) / (1 + alpha)) * m159_symplecticForm u w)
      _ = (1 + alpha) * (((1 + alpha) * ((1 : F) / (1 + alpha))) * m159_symplecticForm u w) := by
          rw [mul_assoc (1 + alpha) (1 + alpha) _, ← mul_assoc (1 + alpha) ((1 : F) / (1 + alpha)) _]
      _ = (1 + alpha) * m159_symplecticForm u w := by
          rw [mul_div_cancel_left 1 hDenNe, one_mul]
  exact ⟨⟨hImpQ, hImpPsi⟩, hEnergyEq, hDiff, hStrict, hSymp⟩

-- ============================================================================
-- THEOREM 4: BACKWARD EULER `K`-STEP ARTIFICIAL PHANTOM ENERGY DECAY
-- ============================================================================
/-- Over `K` steps of Backward Euler on a lossless (`R = 0`) LC oscillator, stored
    electromagnetic energy decays geometrically as `(1 / (1 + dt²/(L C)))^K · 2E₀`. -/
theorem m159_backward_euler_multistep_phantom_damping {F : Type u} [OrderedField F]
    {L C : F} (hL : (0 : F) < L) (hC : (0 : F) < C) (dt : F)
    (s0 : m159_PhasePoint F) (K : Nat) :
    m159_twiceLCEnergy L C (m159_backwardEulerTraj L C dt s0 K) =
      m159_powF (m159_backwardEulerDet L C dt) K * m159_twiceLCEnergy L C s0 := by
  induction K with
  | zero =>
    show m159_twiceLCEnergy L C s0 = 1 * m159_twiceLCEnergy L C s0
    exact (one_mul _).symm
  | succ k ih =>
    have hStep := (m159_backward_euler_implicit_solver_and_energy_destruction hL hC dt
      (m159_backwardEulerTraj L C dt s0 k)).2.1
    show m159_twiceLCEnergy L C
        (m159_backwardEulerStep L C dt (m159_backwardEulerTraj L C dt s0 k)) =
      (m159_backwardEulerDet L C dt * m159_powF (m159_backwardEulerDet L C dt) k) *
        m159_twiceLCEnergy L C s0
    rw [hStep, ih]
    unfold m159_backwardEulerDet
    rw [div_eq_mul_inv (m159_powF _ k * m159_twiceLCEnergy L C s0) _,
        mul_comm (m159_powF _ k * m159_twiceLCEnergy L C s0) (inv _),
        ← mul_assoc (inv _) (m159_powF _ k) (m159_twiceLCEnergy L C s0),
        ← one_mul (inv _), ← div_eq_mul_inv]

-- ============================================================================
-- THEOREM 5: SPICE TRAPEZOIDAL (`method=trap`) LINEAR LC EXACT CONSERVATION
-- ============================================================================
/-- On a **linear** lossless LC oscillator (`L > 0, C > 0`), SPICE Trapezoidal (`method=trap`)
    uniquely solves the implicit midpoint equations via `m159_trapezoidalLinearStep`,
    conserves linear electromagnetic energy (`2E₁ = 2E₀`), preserves symplectic determinant
    (`det(J_trap) = 1`), and exactly integrates quadratic branch energy `U₂(q) = (a/2) q²`. -/
theorem m159_trapezoidal_linear_lc_exact_energy_and_symplectic_conservation
    {F : Type u} [OrderedField F] {L C : F}
    (hL : (0 : F) < L) (hC : (0 : F) < C) (dt a q0 q1 : F) (s0 : m159_PhasePoint F) :
    let s1 := m159_trapezoidalLinearStep L C dt s0
    (s1.q - s0.q = (dt / (2 * L)) * (s0.psi + s1.psi) ∧
      s1.psi - s0.psi = -((dt / (2 * C)) * (s0.q + s1.q))) ∧
    m159_twiceLCEnergy L C s1 = m159_twiceLCEnergy L C s0 ∧
    m159_trapezoidalLinearDet L C dt = 1 ∧
    ((a * q0 + a * q1) / 2) * (q1 - q0) = m159_quadEnergy a q1 - m159_quadEnergy a q0 := by
  intro s1
  have hLne : L ≠ 0 := ne_of_gt hL
  have hCne : C ≠ 0 := ne_of_gt hC
  have h2Lne : 2 * L ≠ 0 := mul_ne_zero two_ne_zero hLne
  have h2Cne : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hCne
  let beta := m159_trapCourantSq L C dt
  have hBetaNN : (0 : F) ≤ beta := by
    unfold beta m159_trapCourantSq
    rw [div_eq_mul_inv]
    exact mul_nonneg (sq_nonneg dt)
      (le_of_lt (inv_pos (OrderedField.mul_pos four_pos (OrderedField.mul_pos hL hC))))
  have hDenPos : (0 : F) < 1 + beta := add_pos_of_pos_of_nonneg m159_zero_lt_one hBetaNN
  have hDenNe : 1 + beta ≠ 0 := ne_of_gt hDenPos
  have hHalfProd : (dt / (2 * L)) * (dt / (2 * C)) = beta := by
    unfold beta m159_trapCourantSq sq
    rw [m159_div_mul_div dt dt h2Lne h2Cne]
    have hDen4 : (2 * L) * (2 * C) = 4 * (L * C) := by
      rw [mul_mul_mul_comm 2 L 2 C, ← m159_four_eq_two_mul_two]
    rw [hDen4]
  have hHalf2L : (dt / (2 * L)) * 2 = dt / L := by
    apply (eq_div_iff_mul_eq hLne).mpr
    calc L * ((dt / (2 * L)) * 2)
      _ = (2 * L) * (dt / (2 * L)) := by
          rw [mul_comm (dt / (2 * L)) 2, ← mul_assoc L 2 _, mul_comm L 2]
      _ = dt := mul_div_cancel_left dt h2Lne
  have hHalf2C : (dt / (2 * C)) * 2 = dt / C := by
    apply (eq_div_iff_mul_eq hCne).mpr
    calc C * ((dt / (2 * C)) * 2)
      _ = (2 * C) * (dt / (2 * C)) := by
          rw [mul_comm (dt / (2 * C)) 2, ← mul_assoc C 2 _, mul_comm C 2]
      _ = dt := mul_div_cancel_left dt h2Cne
  have hImpQ : s1.q - s0.q = (dt / (2 * L)) * (s0.psi + s1.psi) := by
    apply eq_of_mul_right_cancel hDenNe
    show (((1 - beta) * s0.q + (dt / L) * s0.psi) / (1 + beta) - s0.q) * (1 + beta) =
      ((dt / (2 * L)) * (s0.psi + ((1 - beta) * s0.psi - (dt / C) * s0.q) / (1 + beta))) *
        (1 + beta)
    rw [sub_mul, div_mul_cancel _ hDenNe,
        mul_assoc (dt / (2 * L)) _ (1 + beta), add_mul s0.psi _ (1 + beta),
        div_mul_cancel _ hDenNe, mul_add s0.q 1 beta, mul_one,
        mul_add s0.psi 1 beta, mul_one, sub_mul 1 beta s0.q, one_mul,
        sub_mul 1 beta s0.psi, one_mul]
    have hPsiSum : (s0.psi + s0.psi * beta) + ((s0.psi - beta * s0.psi) - (dt / C) * s0.q) =
        2 * s0.psi - (dt / C) * s0.q := by
      have hTwoP : s0.psi + s0.psi = 2 * s0.psi := by
        show s0.psi + s0.psi = ((1 : F) + 1) * s0.psi
        rw [add_mul, one_mul]
      rw [mul_comm s0.psi beta, sub_eq_add_neg (s0.psi - beta * s0.psi) ((dt / C) * s0.q),
          ← add_assoc (s0.psi + beta * s0.psi) (s0.psi - beta * s0.psi) _,
          sub_eq_add_neg s0.psi (beta * s0.psi),
          add_add_add_comm s0.psi (beta * s0.psi) s0.psi (-(beta * s0.psi)),
          add_neg_cancel, add_zero, hTwoP, ← sub_eq_add_neg]
    rw [hPsiSum, mul_sub (dt / (2 * L)) (2 * s0.psi) ((dt / C) * s0.q),
        ← mul_assoc (dt / (2 * L)) 2 s0.psi, hHalf2L,
        ← hHalf2C, mul_comm (dt / (2 * C)) 2, mul_assoc 2 (dt / (2 * C)) s0.q,
        ← mul_assoc (dt / (2 * L)) 2 _, mul_comm (dt / (2 * L)) 2,
        mul_assoc 2 (dt / (2 * L)) ((dt / (2 * C)) * s0.q),
        ← mul_assoc (dt / (2 * L)) (dt / (2 * C)) s0.q, hHalfProd]
    have hTwoB : 2 * (beta * s0.q) = beta * s0.q + beta * s0.q := by
      show ((1 : F) + 1) * (beta * s0.q) = beta * s0.q + beta * s0.q
      rw [add_mul, one_mul]
    rw [hTwoB, mul_comm s0.q beta,
        sub_eq_add_neg ((s0.q - beta * s0.q) + (dt / L) * s0.psi) (s0.q + beta * s0.q),
        sub_eq_add_neg s0.q (beta * s0.q), neg_add s0.q (beta * s0.q),
        add_assoc (s0.q + -(beta * s0.q)) ((dt / L) * s0.psi) (-s0.q + -(beta * s0.q)),
        add_comm ((dt / L) * s0.psi) (-s0.q + -(beta * s0.q)),
        ← add_assoc (s0.q + -(beta * s0.q)) (-s0.q + -(beta * s0.q)) ((dt / L) * s0.psi),
        add_add_add_comm s0.q (-(beta * s0.q)) (-s0.q) (-(beta * s0.q)),
        add_neg_cancel, zero_add, ← neg_add (beta * s0.q) (beta * s0.q),
        add_comm (-(beta * s0.q + beta * s0.q)) ((dt / L) * s0.psi), ← sub_eq_add_neg]
  have hImpPsi : s1.psi - s0.psi = -((dt / (2 * C)) * (s0.q + s1.q)) := by
    apply eq_of_mul_right_cancel hDenNe
    show (((1 - beta) * s0.psi - (dt / C) * s0.q) / (1 + beta) - s0.psi) * (1 + beta) =
      (-((dt / (2 * C)) * (s0.q + ((1 - beta) * s0.q + (dt / L) * s0.psi) / (1 + beta)))) *
        (1 + beta)
    rw [sub_mul, div_mul_cancel _ hDenNe, neg_mul,
        mul_assoc (dt / (2 * C)) _ (1 + beta), add_mul s0.q _ (1 + beta),
        div_mul_cancel _ hDenNe, mul_add s0.psi 1 beta, mul_one,
        mul_add s0.q 1 beta, mul_one, sub_mul 1 beta s0.psi, one_mul,
        sub_mul 1 beta s0.q, one_mul]
    have hQSum : (s0.q + s0.q * beta) + ((s0.q - beta * s0.q) + (dt / L) * s0.psi) =
        2 * s0.q + (dt / L) * s0.psi := by
      have hTwoQ : s0.q + s0.q = 2 * s0.q := by
        show s0.q + s0.q = ((1 : F) + 1) * s0.q
        rw [add_mul, one_mul]
      rw [mul_comm s0.q beta, ← add_assoc (s0.q + beta * s0.q) (s0.q - beta * s0.q) _,
          sub_eq_add_neg s0.q (beta * s0.q),
          add_add_add_comm s0.q (beta * s0.q) s0.q (-(beta * s0.q)),
          add_neg_cancel, add_zero, hTwoQ]
    rw [hQSum, mul_add (dt / (2 * C)) (2 * s0.q) ((dt / L) * s0.psi),
        ← mul_assoc (dt / (2 * C)) 2 s0.q, hHalf2C,
        ← hHalf2L, mul_comm (dt / (2 * L)) 2, mul_assoc 2 (dt / (2 * L)) s0.psi,
        ← mul_assoc (dt / (2 * C)) 2 _, mul_comm (dt / (2 * C)) 2,
        mul_assoc 2 (dt / (2 * C)) ((dt / (2 * L)) * s0.psi),
        ← mul_assoc (dt / (2 * C)) (dt / (2 * L)) s0.psi,
        mul_comm (dt / (2 * C)) (dt / (2 * L)), hHalfProd]
    have hTwoBP : 2 * (beta * s0.psi) = beta * s0.psi + beta * s0.psi := by
      show ((1 : F) + 1) * (beta * s0.psi) = beta * s0.psi + beta * s0.psi
      rw [add_mul, one_mul]
    rw [hTwoBP, mul_comm s0.psi beta, neg_add,
        sub_eq_add_neg ((s0.psi - beta * s0.psi) - (dt / C) * s0.q) (s0.psi + beta * s0.psi),
        sub_eq_add_neg (s0.psi - beta * s0.psi) ((dt / C) * s0.q),
        sub_eq_add_neg s0.psi (beta * s0.psi), neg_add s0.psi (beta * s0.psi),
        add_assoc (s0.psi + -(beta * s0.psi)) (-((dt / C) * s0.q)) (-s0.psi + -(beta * s0.psi)),
        add_comm (-((dt / C) * s0.q)) (-s0.psi + -(beta * s0.psi)),
        ← add_assoc (s0.psi + -(beta * s0.psi)) (-s0.psi + -(beta * s0.psi)) (-((dt / C) * s0.q)),
        add_add_add_comm s0.psi (-(beta * s0.psi)) (-s0.psi) (-(beta * s0.psi)),
        add_neg_cancel, zero_add, ← neg_add (beta * s0.psi) (beta * s0.psi),
        add_comm (-(beta * s0.psi + beta * s0.psi)) (-((dt / C) * s0.q))]
  have hEnergyCons : m159_twiceLCEnergy L C s1 = m159_twiceLCEnergy L C s0 := by
    apply sub_eq_zero_iff.mp
    unfold m159_twiceLCEnergy
    rw [← sub_add_sub_comm (sq s1.q / C) (sq s0.q / C) (sq s1.psi / L) (sq s0.psi / L),
        m159_sub_div_same (sq s1.q) (sq s0.q) C, m159_sub_div_same (sq s1.psi) (sq s0.psi) L,
        ← m159_diff_sq s1.q s0.q, ← m159_diff_sq s1.psi s0.psi,
        hImpQ, hImpPsi, add_comm s0.psi s1.psi, add_comm s0.q s1.q]
    have hTerm1 : (((dt / (2 * L)) * (s1.psi + s0.psi)) * (s1.q + s0.q)) / C =
        (dt * ((s1.q + s0.q) * (s1.psi + s0.psi))) / ((2 * L) * C) := by
      apply (m159_div_eq_div_iff hCne (mul_ne_zero h2Lne hCne)).mpr
      calc (((dt / (2 * L)) * (s1.psi + s0.psi)) * (s1.q + s0.q)) * ((2 * L) * C)
        _ = (((2 * L) * (dt / (2 * L))) * ((s1.q + s0.q) * (s1.psi + s0.psi))) * C := by
            rw [← mul_assoc _ (2 * L) C,
                mul_comm (((dt / (2 * L)) * (s1.psi + s0.psi)) * (s1.q + s0.q)) (2 * L),
                mul_comm ((dt / (2 * L)) * (s1.psi + s0.psi)) (s1.q + s0.q),
                ← mul_assoc (s1.q + s0.q) (dt / (2 * L)) (s1.psi + s0.psi),
                mul_comm (s1.q + s0.q) (dt / (2 * L)),
                mul_assoc (dt / (2 * L)) (s1.q + s0.q) (s1.psi + s0.psi),
                ← mul_assoc (2 * L) (dt / (2 * L)) _]
        _ = (dt * ((s1.q + s0.q) * (s1.psi + s0.psi))) * C := by
            rw [mul_div_cancel_left dt h2Lne]
    have hTerm2 : ((-((dt / (2 * C)) * (s1.q + s0.q))) * (s1.psi + s0.psi)) / L =
        -((dt * ((s1.q + s0.q) * (s1.psi + s0.psi))) / ((2 * L) * C)) := by
      rw [neg_mul, div_eq_mul_inv (-(((dt / (2 * C)) * (s1.q + s0.q)) * (s1.psi + s0.psi))) L,
          neg_mul, ← div_eq_mul_inv]
      apply congrArg Neg.neg
      apply (m159_div_eq_div_iff hLne (mul_ne_zero h2Lne hCne)).mpr
      calc (((dt / (2 * C)) * (s1.q + s0.q)) * (s1.psi + s0.psi)) * ((2 * L) * C)
        _ = (((2 * C) * (dt / (2 * C))) * ((s1.q + s0.q) * (s1.psi + s0.psi))) * L := by
            rw [mul_assoc 2 L C, mul_comm L C, ← mul_assoc 2 C L,
                ← mul_assoc _ (2 * C) L,
                mul_comm (((dt / (2 * C)) * (s1.q + s0.q)) * (s1.psi + s0.psi)) (2 * C),
                mul_assoc (dt / (2 * C)) (s1.q + s0.q) (s1.psi + s0.psi),
                ← mul_assoc (2 * C) (dt / (2 * C)) _]
        _ = (dt * ((s1.q + s0.q) * (s1.psi + s0.psi))) * L := by
            rw [mul_div_cancel_left dt h2Cne]
    rw [hTerm1, hTerm2, add_neg_cancel]
  have hDetOne : m159_trapezoidalLinearDet L C dt = 1 := by
    unfold m159_trapezoidalLinearDet
    have hEuler4Beta : m159_eulerCourantSq L C dt = 4 * beta := by
      unfold beta m159_trapCourantSq m159_eulerCourantSq
      apply (m159_div_eq_iff (mul_ne_zero hLne hCne)).mpr
      apply Eq.symm
      calc (L * C) * (4 * (sq dt / (4 * (L * C))))
        _ = (4 * (L * C)) * (sq dt / (4 * (L * C))) := by
            rw [← mul_assoc (L * C) 4 _, mul_comm (L * C) 4]
        _ = sq dt := mul_div_cancel_left (sq dt)
            (mul_ne_zero four_ne_zero (mul_ne_zero hLne hCne))
    have h4b : (4 : F) * beta = 2 * beta + 2 * beta := by
      show ((2 : F) + 2) * beta = 2 * beta + 2 * beta
      exact add_mul 2 2 beta
    have hNumEqDen : sq (1 - beta) + 4 * beta = sq (1 + beta) := by
      rw [m159_sq_sub 1 beta, m159_sq_add 1 beta, one_mul, h4b,
          add_comm ((sq 1 - 2 * beta) + sq beta) (2 * beta + 2 * beta),
          ← add_assoc (2 * beta + 2 * beta) (sq 1 - 2 * beta) (sq beta),
          add_assoc (2 * beta) (2 * beta) (sq 1 - 2 * beta),
          add_comm (2 * beta) (sq 1 - 2 * beta), sub_add_cancel, add_comm (2 * beta) (sq 1)]
    show (sq (1 - beta) + m159_eulerCourantSq L C dt) / sq (1 + beta) = 1
    rw [hEuler4Beta, hNumEqDen]
    exact m159_div_self_one (mul_ne_zero hDenNe hDenNe)
  have hQuadWork : ((a * q0 + a * q1) / 2) * (q1 - q0) =
      m159_quadEnergy a q1 - m159_quadEnergy a q0 := by
    unfold m159_quadEnergy
    rw [← m159_linear_midpoint_work a q0 q1, ← mul_add a q0 q1,
        div_eq_mul_inv (a * (q0 + q1)) 2, mul_assoc a (q0 + q1) (inv 2),
        ← div_eq_mul_inv (q0 + q1) 2, mul_assoc a ((q0 + q1) / 2) (q1 - q0)]
  exact ⟨⟨hImpQ, hImpPsi⟩, hEnergyCons, hDetOne, hQuadWork⟩

-- ============================================================================
-- THEOREM 6: CUBIC VARACTOR TRAPEZOIDAL ENERGY BREAKING & ITOH-ABE CURE
-- ============================================================================
/-- On an asymmetric cubic varactor / depletion capacitor `U₃(q) = (a/2) q² + (g/3) q³`
    (`v₃(q) = a q + g q²`), SPICE Trapezoidal breaks energy conservation on EVERY step
    `q₁ ≠ q₀` by `-(g / 6) (q₁ - q₀)³` (iff `g ≠ 0`), extracts `(g / 2) q_A q_B (q_A - q_B)`
    around `0 → q_A → q_B → 0`, and is restored identically to `0` anomaly by Itoh-Abe `v_DG,3`. -/
theorem m159_trapezoidal_cubic_varactor_energy_breaking_and_dg_cure
    {F : Type u} [OrderedField F] (a g q0 q1 qA qB : F) :
    (m159_cubicDGVoltage a g q0 q0 = m159_cubicVoltage a g q0 ∧
      m159_cubicDGWork a g q0 q1 = m159_cubicEnergy a g q1 - m159_cubicEnergy a g q0) ∧
    ((m159_cubicEnergy a g q1 - m159_cubicEnergy a g q0) - m159_cubicTrapWork a g q0 q1 =
      -((g / m159_natF 6) * ((q1 - q0) * sq (q1 - q0)))) ∧
    (q1 ≠ q0 → (m159_cubicEnergy a g q1 - m159_cubicEnergy a g q0 =
      m159_cubicTrapWork a g q0 q1 ↔ g = 0)) ∧
    ((m159_cubicTrapWork a g 0 qA + m159_cubicTrapWork a g qA qB) +
      m159_cubicTrapWork a g qB 0 = (g / 2) * ((qA * qB) * (qA - qB))) := by
  have h6ne : (m159_natF 6 : F) ≠ 0 := ne_of_gt (m159_natF_succ_pos 5)
  have hDGCons : m159_cubicDGVoltage a g q0 q0 = m159_cubicVoltage a g q0 := by
    unfold m159_cubicDGVoltage m159_cubicVoltage
    have hqq2 : (q0 + q0) / 2 = q0 := by
      have h2q : q0 + q0 = q0 * 2 := by
        show q0 + q0 = q0 * ((1 : F) + 1)
        rw [mul_add, mul_one]
      rw [h2q, mul_div_cancel_right q0 two_ne_zero]
    have h3sq : (sq q0 + q0 * q0) + sq q0 = 3 * sq q0 := by
      unfold sq
      show (q0 * q0 + q0 * q0) + q0 * q0 = (((1 : F) + 1) + 1) * (q0 * q0)
      rw [add_mul, add_mul, one_mul]
    rw [hqq2, h3sq, ← mul_assoc (g / 3) 3 (sq q0), div_mul_cancel g m159_three_ne_zero]
  have hDGWork := m159_cubic_dg_work_eq a g q0 q1
  have hAnomaly := m159_cubic_step_anomaly_eq a g q0 q1
  have hIff : q1 ≠ q0 →
      (m159_cubicEnergy a g q1 - m159_cubicEnergy a g q0 =
        m159_cubicTrapWork a g q0 q1 ↔ g = 0) := by
    intro hne
    have hDiffNe : q1 - q0 ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
    have hCubeNe : (q1 - q0) * sq (q1 - q0) ≠ 0 :=
      mul_ne_zero hDiffNe (ne_of_gt (sq_pos_of_ne_zero hDiffNe))
    constructor
    · intro hEq
      have hZ : (m159_cubicEnergy a g q1 - m159_cubicEnergy a g q0) -
          m159_cubicTrapWork a g q0 q1 = 0 := sub_eq_zero_iff.mpr hEq
      rw [hAnomaly] at hZ
      have hProd0 : (g / m159_natF 6) * ((q1 - q0) * sq (q1 - q0)) = 0 :=
        eq_zero_of_neg_eq_zero hZ
      have hg6 : g / m159_natF 6 = 0 := by
        calc g / m159_natF 6
          _ = ((g / m159_natF 6) * ((q1 - q0) * sq (q1 - q0))) /
                ((q1 - q0) * sq (q1 - q0)) :=
              (mul_div_cancel_right _ hCubeNe).symm
          _ = 0 := by rw [hProd0, div_eq_mul_inv, zero_mul]
      calc g
        _ = (g / m159_natF 6) * m159_natF 6 := (div_mul_cancel g h6ne).symm
        _ = 0 := by rw [hg6, zero_mul]
    · intro hg0
      apply sub_eq_zero_iff.mp
      rw [hAnomaly, hg0, div_eq_mul_inv, zero_mul, zero_mul, neg_zero]
  have hCycle3 : (m159_cubicTrapWork a g 0 qA + m159_cubicTrapWork a g qA qB) +
      m159_cubicTrapWork a g qB 0 = (g / 2) * ((qA * qB) * (qA - qB)) := by
    have hStepW : ∀ x y : F,
        m159_cubicTrapWork a g x y =
          (m159_cubicEnergy a g y - m159_cubicEnergy a g x) +
            (g / m159_natF 6) * ((y - x) * sq (y - x)) := by
      intro x y
      have hNeg := congrArg Neg.neg (m159_cubic_step_anomaly_eq a g x y)
      rw [neg_sub, neg_neg] at hNeg
      calc m159_cubicTrapWork a g x y
        _ = (m159_cubicTrapWork a g x y - (m159_cubicEnergy a g y - m159_cubicEnergy a g x)) +
              (m159_cubicEnergy a g y - m159_cubicEnergy a g x) :=
            (sub_add_cancel _ _).symm
        _ = (m159_cubicEnergy a g y - m159_cubicEnergy a g x) +
              (g / m159_natF 6) * ((y - x) * sq (y - x)) := by
            rw [hNeg, add_comm]
    rw [hStepW 0 qA, hStepW qA qB, hStepW qB 0,
        add_add_add_comm (m159_cubicEnergy a g qA - m159_cubicEnergy a g 0) _
          (m159_cubicEnergy a g qB - m159_cubicEnergy a g qA) _,
        add_comm (m159_cubicEnergy a g qA - m159_cubicEnergy a g 0)
          (m159_cubicEnergy a g qB - m159_cubicEnergy a g qA),
        sub_add_sub_cancel,
        add_add_add_comm (m159_cubicEnergy a g qB - m159_cubicEnergy a g 0) _
          (m159_cubicEnergy a g 0 - m159_cubicEnergy a g qB) _,
        add_comm (m159_cubicEnergy a g qB - m159_cubicEnergy a g 0)
          (m159_cubicEnergy a g 0 - m159_cubicEnergy a g qB),
        sub_add_sub_cancel, sub_self, zero_add,
        ← mul_add (g / m159_natF 6), ← mul_add (g / m159_natF 6)]
    have hCubeId : ((qA - 0) * sq (qA - 0) + (qB - qA) * sq (qB - qA)) +
        (0 - qB) * sq (0 - qB) = 3 * ((qA * qB) * (qA - qB)) := by
      rw [sub_zero, sub_eq_add_neg 0 qB, zero_add]
      have hNegB : (-qB) * sq (-qB) = -(qB * sq qB) := by
        unfold sq
        rw [neg_mul_neg, neg_mul]
      rw [hNegB, add_comm (qA * sq qA) ((qB - qA) * sq (qB - qA)),
          add_assoc ((qB - qA) * sq (qB - qA)) (qA * sq qA) (-(qB * sq qB)),
          ← sub_eq_add_neg (qA * sq qA) (qB * sq qB),
          ← neg_sub (qB * sq qB) (qA * sq qA), ← m159_diff_cube qB qA,
          mul_comm ((sq qA + qA * qB) + sq qB) (qB - qA),
          ← sub_eq_add_neg, ← mul_sub (qB - qA) (sq (qB - qA)) ((sq qA + qA * qB) + sq qB)]
      have hIn : sq (qB - qA) - ((sq qA + qA * qB) + sq qB) = -(3 * (qA * qB)) := by
        rw [m159_sq_sub qB qA, mul_comm qB qA,
            add_comm (sq qA + qA * qB) (sq qB),
            ← add_assoc (sq qB) (sq qA) (qA * qB),
            add_comm (sq qB + sq qA) (qA * qB),
            add_comm (sq qB - 2 * (qA * qB)) (sq qA),
            sub_eq_add_neg (sq qB) (2 * (qA * qB)),
            ← add_assoc (sq qA) (sq qB) (-(2 * (qA * qB))),
            add_comm (sq qA) (sq qB),
            sub_eq_add_neg ((sq qB + sq qA) + -(2 * (qA * qB))) ((qA * qB) + (sq qB + sq qA)),
            neg_add (qA * qB) (sq qB + sq qA),
            add_comm (-(qA * qB)) (-(sq qB + sq qA)),
            add_add_add_comm (sq qB + sq qA) (-(2 * (qA * qB))) (-(sq qB + sq qA)) (-(qA * qB)),
            add_neg_cancel, zero_add, ← neg_add]
        have h2p1 : 2 * (qA * qB) + qA * qB = 3 * (qA * qB) := by
          show (2 : F) * (qA * qB) + qA * qB = ((2 : F) + 1) * (qA * qB)
          rw [add_mul, one_mul]
        rw [h2p1]
      rw [hIn, mul_neg, ← neg_mul (qB - qA) (3 * (qA * qB)), neg_sub qB qA,
          mul_comm (qA - qB) (3 * (qA * qB)), mul_assoc 3 (qA * qB) (qA - qB)]
    rw [hCubeId, ← mul_assoc (g / m159_natF 6) 3 _]
    have hg6_3 : (g / m159_natF 6) * 3 = g / 2 := by
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      calc 2 * ((g / m159_natF 6) * 3)
        _ = (2 * 3) * (g / m159_natF 6) := by
            rw [mul_comm (g / m159_natF 6) 3, ← mul_assoc 2 3 _]
        _ = g := by rw [← m159_six_eq_two_mul_three, mul_div_cancel_left g h6ne]
    rw [hg6_3]
  exact ⟨⟨hDGCons, hDGWork⟩, hAnomaly, hIff, hCycle3⟩

-- ============================================================================
-- THEOREM 7: ITOH-ABE DISCRETE-GRADIENT CONSISTENCY & EXACT QUARTIC WORK LAW
-- ============================================================================
/-- The Itoh-Abe / Gonzalez Discrete-Gradient constitutive law
    `v_DG(q₀, q₁) = a ((q₀ + q₁)/2) + (b/4) ((q₀² + q₁²)(q₀ + q₁))` satisfies:
    1. Exact continuum zero-step consistency `v_DG(q, q) = v(q)`,
    2. Exact time-reversal symmetry `v_DG(q₀, q₁) = v_DG(q₁, q₀)`,
    3. **Exact Discrete Chain Rule**: `v_DG(q₀, q₁)(q₁ - q₀) = U(q₁) - U(q₀)` identically
       for all `a, b, q₀, q₁ ∈ F` (zero numerical energy anomaly!). -/
theorem m159_itoh_abe_discrete_gradient_consistency_and_exact_work
    {F : Type u} [OrderedField F] (a b q0 q1 : F) :
    m159_quarticDGVoltage a b q0 q0 = m159_quarticVoltage a b q0 ∧
    m159_quarticDGVoltage a b q0 q1 = m159_quarticDGVoltage a b q1 q0 ∧
    m159_quarticDGWork a b q0 q1 = m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0 := by
  have hCons : m159_quarticDGVoltage a b q0 q0 = m159_quarticVoltage a b q0 := by
    unfold m159_quarticDGVoltage m159_quarticVoltage
    have h2 : ∀ u : F, u + u = u * 2 := by
      intro u
      show u + u = u * ((1 : F) + 1)
      rw [mul_add, mul_one]
    rw [h2 q0, mul_div_cancel_right q0 two_ne_zero, h2 (sq q0),
        mul_mul_mul_comm (sq q0) 2 q0 2, ← m159_four_eq_two_mul_two,
        mul_comm (sq q0) q0, mul_comm (q0 * sq q0) 4,
        ← mul_assoc (b / 4) 4 (q0 * sq q0), div_mul_cancel b four_ne_zero]
  have hSymm : m159_quarticDGVoltage a b q0 q1 = m159_quarticDGVoltage a b q1 q0 := by
    unfold m159_quarticDGVoltage
    rw [add_comm q0 q1, add_comm (sq q0) (sq q1)]
  have hWork : m159_quarticDGWork a b q0 q1 =
      m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0 := by
    unfold m159_quarticDGWork m159_quarticDGVoltage m159_quarticEnergy
    rw [add_mul, mul_assoc a ((q0 + q1) / 2) (q1 - q0),
        mul_assoc (b / 4) ((sq q0 + sq q1) * (q0 + q1)) (q1 - q0),
        m159_diff_fourth q1 q0, m159_linear_midpoint_work a q0 q1,
        mul_sub (b / 4) (sq (sq q1)) (sq (sq q0)), sub_add_sub_comm]
  exact ⟨hCons, hSymm, hWork⟩

-- ============================================================================
-- THEOREM 8: MICROSCOPIC CURVATURE DEFECT (`v_trap - v_DG`) CHARACTERIZATION
-- ============================================================================
/-- The voltage error between SPICE Trapezoidal (`method=trap`) and Itoh-Abe Discrete
    Gradient on a quartic ferroelectric capacitor factors identically as:
    `v_trap(q₀, q₁) - v_DG(q₀, q₁) = (b / 4) · (q₁ - q₀)² · (q₁ + q₀)`. -/
theorem m159_itoh_abe_vs_trapezoidal_defect_characterization
    {F : Type u} [OrderedField F] (a b q0 q1 : F) :
    m159_quarticTrapVoltage a b q0 q1 - m159_quarticDGVoltage a b q0 q1 =
      (b / 4) * (sq (q1 - q0) * (q1 + q0)) := by
  unfold m159_quarticTrapVoltage m159_quarticVoltage m159_quarticDGVoltage
  have hSplitTrap : ((a * q0 + b * (q0 * sq q0)) + (a * q1 + b * (q1 * sq q1))) / 2 =
      a * ((q0 + q1) / 2) + (b / 2) * (q0 * sq q0 + q1 * sq q1) := by
    rw [add_add_add_comm (a * q0) (b * (q0 * sq q0)) (a * q1) (b * (q1 * sq q1)),
        ← mul_add a q0 q1, ← mul_add b (q0 * sq q0) (q1 * sq q1), ← m159_add_div_same,
        div_eq_mul_inv (a * (q0 + q1)) 2, mul_assoc a (q0 + q1) (inv 2),
        ← div_eq_mul_inv (q0 + q1) 2,
        div_eq_mul_inv (b * (q0 * sq q0 + q1 * sq q1)) 2,
        mul_assoc b (q0 * sq q0 + q1 * sq q1) (inv 2),
        mul_comm (q0 * sq q0 + q1 * sq q1) (inv 2),
        ← mul_assoc b (inv 2) (q0 * sq q0 + q1 * sq q1), ← div_eq_mul_inv b 2]
  have hCancelA : (a * ((q0 + q1) / 2) + (b / 2) * (q0 * sq q0 + q1 * sq q1)) -
      (a * ((q0 + q1) / 2) + (b / 4) * ((sq q0 + sq q1) * (q0 + q1))) =
      (b / 2) * (q0 * sq q0 + q1 * sq q1) - (b / 4) * ((sq q0 + sq q1) * (q0 + q1)) := by
    rw [add_comm (a * ((q0 + q1) / 2)) ((b / 2) * (q0 * sq q0 + q1 * sq q1)),
        add_comm (a * ((q0 + q1) / 2)) ((b / 4) * ((sq q0 + sq q1) * (q0 + q1))),
        sub_eq_add_neg, neg_add,
        add_add_add_comm ((b / 2) * (q0 * sq q0 + q1 * sq q1)) (a * ((q0 + q1) / 2))
          (-((b / 4) * ((sq q0 + sq q1) * (q0 + q1)))) (-(a * ((q0 + q1) / 2))),
        add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have hb2_eq : (b / 2) = (b / 4) * 2 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    calc 2 * ((b / 4) * 2)
      _ = (2 * 2) * (b / 4) := by rw [mul_comm (b / 4) 2, ← mul_assoc 2 2 (b / 4)]
      _ = b := by rw [← m159_four_eq_two_mul_two, mul_div_cancel_left b four_ne_zero]
  rw [hSplitTrap, hCancelA, hb2_eq, mul_assoc (b / 4) 2 (q0 * sq q0 + q1 * sq q1),
      ← m159_cubic_sum_midpoint_defect q0 q1, ← mul_sub (b / 4),
      add_comm ((sq q0 + sq q1) * (q0 + q1)) (sq (q1 - q0) * (q1 + q0)), add_sub_cancel]

-- ============================================================================
-- THEOREM 9: SPICE TRAPEZOIDAL QUARTIC CAPACITOR ENERGY-BREAKING IDENTITY
-- ============================================================================
/-- **THE BOMBSHELL SINGLE-STEP THEOREM**:
    On any lossless quartic Class-II MLCC ferroelectric capacitor or saturating inductor
    `U(q) = (a/2) q² + (b/4) q⁴` with exact constitutive derivative `v(q) = a q + b q³`,
    SPICE Trapezoidal (`method=trap`) violates single-step energy conservation by the
    exact universal polynomial factorization:
    `(U(q₁) - U(q₀)) - W_trap(q₀, q₁) = -(b / 4) · ((q₁ - q₀) · (q₁ - q₀)²) · (q₁ + q₀)`. -/
theorem m159_trapezoidal_quartic_capacitor_energy_conservation_breaking_identity
    {F : Type u} [OrderedField F] (a b q0 q1 : F) :
    (m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0) -
      m159_quarticTrapWork a b q0 q1 =
      -((b / 4) * ((q1 - q0) * sq (q1 - q0)) * (q1 + q0)) := by
  have hDG := (m159_itoh_abe_discrete_gradient_consistency_and_exact_work a b q0 q1).2.2
  have hDef := m159_itoh_abe_vs_trapezoidal_defect_characterization a b q0 q1
  rw [← hDG]
  unfold m159_quarticDGWork m159_quarticTrapWork
  rw [← sub_mul, ← neg_sub (m159_quarticTrapVoltage a b q0 q1) (m159_quarticDGVoltage a b q0 q1),
      hDef, neg_mul]
  apply congrArg Neg.neg
  calc ((b / 4) * (sq (q1 - q0) * (q1 + q0))) * (q1 - q0)
    _ = (b / 4) * ((sq (q1 - q0) * (q1 + q0)) * (q1 - q0)) := mul_assoc _ _ _
    _ = (b / 4) * (((q1 - q0) * sq (q1 - q0)) * (q1 + q0)) := by
        rw [mul_comm (sq (q1 - q0) * (q1 + q0)) (q1 - q0),
            ← mul_assoc (q1 - q0) (sq (q1 - q0)) (q1 + q0)]
    _ = ((b / 4) * ((q1 - q0) * sq (q1 - q0))) * (q1 + q0) :=
        (mul_assoc (b / 4) _ (q1 + q0)).symm

-- ============================================================================
-- THEOREM 10: BIDIRECTIONAL QUARTIC CONSERVATION-BREAKING `iff` (`b = 0`)
-- ============================================================================
/-- Whenever `q₁ ≠ q₀` and `q₁ + q₀ ≠ 0` (any asymmetric transition), SPICE Trapezoidal
    conserves stored quartic energy (`U(q₁) - U(q₀) = W_trap(q₀, q₁)`) **if and only if**
    the quartic nonlinearity vanishes (`b = 0`)! -/
theorem m159_trapezoidal_quartic_conservation_iff_linear
    {F : Type u} [OrderedField F] (a b q0 q1 : F)
    (h_step_nz : q1 ≠ q0) (h_asym : q1 + q0 ≠ 0) :
    (m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0 =
      m159_quarticTrapWork a b q0 q1 ↔ b = 0) ∧
    (m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0 ≠
      m159_quarticTrapWork a b q0 q1 ↔ b ≠ 0) := by
  have hId := m159_trapezoidal_quartic_capacitor_energy_conservation_breaking_identity a b q0 q1
  have hDiffNe : q1 - q0 ≠ 0 := fun h0 => h_step_nz (sub_eq_zero_iff.mp h0)
  have hCubeNe : (q1 - q0) * sq (q1 - q0) ≠ 0 :=
    mul_ne_zero hDiffNe (ne_of_gt (sq_pos_of_ne_zero hDiffNe))
  have hFactorNe : ((q1 - q0) * sq (q1 - q0)) * (q1 + q0) ≠ 0 :=
    mul_ne_zero hCubeNe h_asym
  have hEqIff : m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0 =
      m159_quarticTrapWork a b q0 q1 ↔ b = 0 := by
    constructor
    · intro hEq
      have hZ : (m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0) -
          m159_quarticTrapWork a b q0 q1 = 0 := sub_eq_zero_iff.mpr hEq
      rw [hId] at hZ
      have hProd0 : ((b / 4) * ((q1 - q0) * sq (q1 - q0))) * (q1 + q0) = 0 :=
        eq_zero_of_neg_eq_zero hZ
      rw [mul_assoc (b / 4) _ (q1 + q0)] at hProd0
      have hb4 : b / 4 = 0 := by
        calc b / 4
          _ = ((b / 4) * (((q1 - q0) * sq (q1 - q0)) * (q1 + q0))) /
                (((q1 - q0) * sq (q1 - q0)) * (q1 + q0)) :=
              (mul_div_cancel_right _ hFactorNe).symm
          _ = 0 := by rw [hProd0, div_eq_mul_inv, zero_mul]
      calc b
        _ = (b / 4) * 4 := (div_mul_cancel b four_ne_zero).symm
        _ = 0 := by rw [hb4, zero_mul]
    · intro hb0
      apply sub_eq_zero_iff.mp
      rw [hId, hb0, div_eq_mul_inv, zero_mul, zero_mul, zero_mul, neg_zero]
  have hNeIff : m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0 ≠
      m159_quarticTrapWork a b q0 q1 ↔ b ≠ 0 := by
    constructor
    · intro hNe hb0
      exact hNe (hEqIff.mpr hb0)
    · intro hbNe hEq
      exact hbNe (hEqIff.mp hEq)
  exact ⟨hEqIff, hNeIff⟩

-- ============================================================================
-- THEOREM 11: SPICE `method=trap` CLOSED-CYCLE PERPETUAL-MOTION THEOREM
-- ============================================================================
/-- Around ANY 3-step closed asymmetric charge cycle `0 → q_A → q_B → 0` on a strictly
    conservative lossless quartic capacitor (`U_final = U(0) = 0 = U_initial`), SPICE
    Trapezoidal (`method=trap`) requires net electrical input work
    `W_cycle_trap(0 → q_A → q_B → 0) = (b / 2) · q_A · q_B · (q_A - q_B) · (q_A + q_B)`.
    Hence whenever `b > 0` and `0 < q_A < q_B`, **`W_cycle_trap < 0`** — SPICE `method=trap`
    spontaneously generates phantom free energy out of a conservative potential `U(q)`! -/
theorem m159_spice_trapezoidal_closed_three_step_cycle_energy_extraction
    {F : Type u} [OrderedField F] (a b qA qB : F) :
    m159_quarticEnergy a b 0 = 0 ∧
    m159_quarticTrapCycle3Work a b qA qB =
      (b / 2) * (((qA * qB) * (qA - qB)) * (qA + qB)) ∧
    ((0 : F) < b → (0 : F) < qA → qA < qB →
      m159_quarticTrapCycle3Work a b qA qB < 0) := by
  have hU0 : m159_quarticEnergy a b 0 = 0 := by
    unfold m159_quarticEnergy sq
    rw [mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
  have hStepW : ∀ x y : F,
      m159_quarticTrapWork a b x y =
        (m159_quarticEnergy a b y - m159_quarticEnergy a b x) +
          (b / 4) * (((y - x) * sq (y - x)) * (y + x)) := by
    intro x y
    have hNeg := congrArg Neg.neg
      (m159_trapezoidal_quartic_capacitor_energy_conservation_breaking_identity a b x y)
    rw [neg_sub, neg_neg, mul_assoc (b / 4) _ (y + x)] at hNeg
    calc m159_quarticTrapWork a b x y
      _ = (m159_quarticTrapWork a b x y - (m159_quarticEnergy a b y - m159_quarticEnergy a b x)) +
            (m159_quarticEnergy a b y - m159_quarticEnergy a b x) :=
          (sub_add_cancel _ _).symm
      _ = (m159_quarticEnergy a b y - m159_quarticEnergy a b x) +
            (b / 4) * (((y - x) * sq (y - x)) * (y + x)) := by
          rw [hNeg, add_comm]
  have hCycle : m159_quarticTrapCycle3Work a b qA qB =
      (b / 2) * (((qA * qB) * (qA - qB)) * (qA + qB)) := by
    unfold m159_quarticTrapCycle3Work
    rw [hStepW 0 qA, hStepW qA qB, hStepW qB 0,
        add_add_add_comm (m159_quarticEnergy a b qA - m159_quarticEnergy a b 0) _
          (m159_quarticEnergy a b qB - m159_quarticEnergy a b qA) _,
        add_comm (m159_quarticEnergy a b qA - m159_quarticEnergy a b 0)
          (m159_quarticEnergy a b qB - m159_quarticEnergy a b qA),
        sub_add_sub_cancel,
        add_add_add_comm (m159_quarticEnergy a b qB - m159_quarticEnergy a b 0) _
          (m159_quarticEnergy a b 0 - m159_quarticEnergy a b qB) _,
        add_comm (m159_quarticEnergy a b qB - m159_quarticEnergy a b 0)
          (m159_quarticEnergy a b 0 - m159_quarticEnergy a b qB),
        sub_add_sub_cancel, sub_self, zero_add,
        ← mul_add (b / 4), ← mul_add (b / 4)]
    have hQuartId :
        (((qA - 0) * sq (qA - 0)) * (qA + 0) +
          ((qB - qA) * sq (qB - qA)) * (qB + qA)) +
          ((0 - qB) * sq (0 - qB)) * (0 + qB) =
        2 * (((qA * qB) * (qA - qB)) * (qA + qB)) := by
      rw [sub_zero, add_zero, zero_add, sub_eq_add_neg 0 qB, zero_add]
      have hTermA : (qA * sq qA) * qA = sq (sq qA) := by
        unfold sq
        rw [mul_assoc qA (qA * qA) qA, mul_comm (qA * qA) qA, ← mul_assoc qA qA (qA * qA)]
      have hTermB : ((-qB) * sq (-qB)) * qB = -(sq (sq qB)) := by
        unfold sq
        rw [neg_mul_neg, neg_mul, neg_mul,
            mul_assoc qB (qB * qB) qB, mul_comm (qB * qB) qB, ← mul_assoc qB qB (qB * qB)]
      rw [hTermA, hTermB,
          add_comm (sq (sq qA)) (((qB - qA) * sq (qB - qA)) * (qB + qA)),
          add_assoc (((qB - qA) * sq (qB - qA)) * (qB + qA)) (sq (sq qA)) (-(sq (sq qB))),
          ← sub_eq_add_neg (sq (sq qA)) (sq (sq qB)),
          ← neg_sub (sq (sq qB)) (sq (sq qA)), ← m159_diff_fourth qB qA]
      have hFactor1 : ((qB - qA) * sq (qB - qA)) * (qB + qA) =
          ((qB - qA) * (qB + qA)) * sq (qB - qA) := by
        rw [mul_assoc (qB - qA) (sq (qB - qA)) (qB + qA),
            mul_comm (sq (qB - qA)) (qB + qA),
            ← mul_assoc (qB - qA) (qB + qA) (sq (qB - qA))]
      have hFactor2 : ((sq qA + sq qB) * (qA + qB)) * (qB - qA) =
          ((qB - qA) * (qB + qA)) * (sq qA + sq qB) := by
        rw [add_comm qA qB, mul_comm ((sq qA + sq qB) * (qB + qA)) (qB - qA),
            mul_comm (sq qA + sq qB) (qB + qA),
            ← mul_assoc (qB - qA) (qB + qA) (sq qA + sq qB)]
      rw [hFactor1, hFactor2, ← sub_eq_add_neg,
          ← mul_sub ((qB - qA) * (qB + qA)) (sq (qB - qA)) (sq qA + sq qB)]
      have hIn : sq (qB - qA) - (sq qA + sq qB) = -(2 * (qA * qB)) := by
        rw [m159_sq_sub qB qA, mul_comm qB qA,
            add_comm (sq qB - 2 * (qA * qB)) (sq qA),
            sub_eq_add_neg (sq qB) (2 * (qA * qB)),
            ← add_assoc (sq qA) (sq qB) (-(2 * (qA * qB))),
            sub_eq_add_neg ((sq qA + sq qB) + -(2 * (qA * qB))) (sq qA + sq qB),
            add_comm (sq qA + sq qB) (-(2 * (qA * qB))),
            add_assoc (-(2 * (qA * qB))) (sq qA + sq qB) (-(sq qA + sq qB)),
            add_neg_cancel, add_zero]
      rw [hIn, mul_neg, ← neg_mul ((qB - qA) * (qB + qA)) (2 * (qA * qB)),
          ← neg_mul (qB - qA) (qB + qA), neg_sub qB qA, add_comm qB qA,
          mul_comm ((qA - qB) * (qA + qB)) (2 * (qA * qB)),
          mul_assoc 2 (qA * qB) ((qA - qB) * (qA + qB)),
          ← mul_assoc (qA * qB) (qA - qB) (qA + qB)]
    rw [hQuartId, ← mul_assoc (b / 4) 2 _]
    have hb4_2 : (b / 4) * 2 = b / 2 := by
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      calc 2 * ((b / 4) * 2)
        _ = (2 * 2) * (b / 4) := by rw [mul_comm (b / 4) 2, ← mul_assoc 2 2 (b / 4)]
        _ = b := by rw [← m159_four_eq_two_mul_two, mul_div_cancel_left b four_ne_zero]
    rw [hb4_2]
  have hNegWork : (0 : F) < b → (0 : F) < qA → qA < qB →
      m159_quarticTrapCycle3Work a b qA qB < 0 := by
    intro hb hqA hAB
    have hqB : (0 : F) < qB := OrderedField.lt_trans hqA hAB
    have hPos1 : (0 : F) < b / 2 := div_pos hb two_pos
    have hPos2 : (0 : F) < qA * qB := OrderedField.mul_pos hqA hqB
    have hPos3 : (0 : F) < qB - qA := sub_pos_of_lt hAB
    have hPos4 : (0 : F) < qA + qB := add_pos hqA hqB
    have hNegProdPos : (0 : F) < -(m159_quarticTrapCycle3Work a b qA qB) := by
      rw [hCycle]
      have hRewrite : -((b / 2) * (((qA * qB) * (qA - qB)) * (qA + qB))) =
          (b / 2) * (((qA * qB) * (qB - qA)) * (qA + qB)) := by
        rw [← neg_sub qB qA, mul_neg (qA * qB) (qB - qA),
            neg_mul ((qA * qB) * (qB - qA)) (qA + qB),
            mul_neg (b / 2) _, neg_neg]
      rw [hRewrite]
      exact OrderedField.mul_pos hPos1
        (OrderedField.mul_pos (OrderedField.mul_pos hPos2 hPos3) hPos4)
    have hm := OrderedField.add_lt_add_left hNegProdPos (m159_quarticTrapCycle3Work a b qA qB)
    rw [add_zero, add_neg_cancel] at hm
    exact hm
  exact ⟨hU0, hCycle, hNegWork⟩

-- ============================================================================
-- THEOREM 12: UNBOUNDED `K`-CYCLE SPICE `method=trap` PERPETUAL MOTION
-- ============================================================================
/-- Repeating the closed 3-step cycle `0 → q_A → q_B → 0` for `K` periods accumulates
    total SPICE Trapezoidal work `K · W_cycle_trap`, strictly decreasing without bound
    (`W_cum(K + 1) < W_cum(K) < 0`) while true stored energy returns to `U(0) = 0`! -/
theorem m159_spice_trapezoidal_repeated_cycle_unbounded_perpetual_motion
    {F : Type u} [OrderedField F] (a b qA qB : F) :
    (∀ K : Nat, m159_repeatedTrapCycleWork a b qA qB K =
      m159_natF K * m159_quarticTrapCycle3Work a b qA qB) ∧
    ((0 : F) < b → (0 : F) < qA → qA < qB → ∀ k : Nat,
      m159_repeatedTrapCycleWork a b qA qB (Nat.succ k) < 0 ∧
      m159_repeatedTrapCycleWork a b qA qB (Nat.succ k) <
        m159_repeatedTrapCycleWork a b qA qB k) := by
  have hLin : ∀ K : Nat, m159_repeatedTrapCycleWork a b qA qB K =
      m159_natF K * m159_quarticTrapCycle3Work a b qA qB := by
    intro K
    induction K with
    | zero =>
      have h0 : (m159_natF 0 : F) = 0 := rfl
      show (0 : F) = m159_natF 0 * m159_quarticTrapCycle3Work a b qA qB
      rw [h0, zero_mul]
    | succ k ih =>
      have hs : (m159_natF (Nat.succ k) : F) = m159_natF k + 1 := rfl
      show m159_repeatedTrapCycleWork a b qA qB k + m159_quarticTrapCycle3Work a b qA qB =
        m159_natF (Nat.succ k) * m159_quarticTrapCycle3Work a b qA qB
      rw [ih, hs, add_mul, one_mul]
  have hMono : (0 : F) < b → (0 : F) < qA → qA < qB → ∀ k : Nat,
      m159_repeatedTrapCycleWork a b qA qB (Nat.succ k) < 0 ∧
      m159_repeatedTrapCycleWork a b qA qB (Nat.succ k) <
        m159_repeatedTrapCycleWork a b qA qB k := by
    intro hb hqA hAB k
    have hWneg := (m159_spice_trapezoidal_closed_three_step_cycle_energy_extraction
      a b qA qB).2.2 hb hqA hAB
    have hWpos : (0 : F) < -(m159_quarticTrapCycle3Work a b qA qB) := neg_pos_of_neg hWneg
    have hSuccNeg : m159_repeatedTrapCycleWork a b qA qB (Nat.succ k) < 0 := by
      rw [hLin (Nat.succ k)]
      have hProdPos : (0 : F) < m159_natF (Nat.succ k) * (-(m159_quarticTrapCycle3Work a b qA qB)) :=
        OrderedField.mul_pos (m159_natF_succ_pos k) hWpos
      rw [mul_neg] at hProdPos
      have hm := OrderedField.add_lt_add_left hProdPos
        (m159_natF (Nat.succ k) * m159_quarticTrapCycle3Work a b qA qB)
      rw [add_zero, add_neg_cancel] at hm
      exact hm
    have hStepDec : m159_repeatedTrapCycleWork a b qA qB (Nat.succ k) <
        m159_repeatedTrapCycleWork a b qA qB k := by
      show m159_repeatedTrapCycleWork a b qA qB k + m159_quarticTrapCycle3Work a b qA qB <
        m159_repeatedTrapCycleWork a b qA qB k
      have hm := OrderedField.add_lt_add_left hWneg (m159_repeatedTrapCycleWork a b qA qB k)
      rw [add_zero] at hm
      exact hm
    exact ⟨hSuccNeg, hStepDec⟩
  exact ⟨hLin, hMono⟩

-- ============================================================================
-- THEOREM 13: ITOH-ABE DISCRETE GRADIENT ZERO WORK ON EVERY CLOSED `N`-CYCLE
-- ============================================================================
/-- Over ANY `N`-step discrete trajectory `q : Nat → F`, cumulative Itoh-Abe Discrete-Gradient
    work equals `U(q(N)) - U(q(0))` identically; hence around EVERY closed cycle (`q(N) = q(0)`),
    including the asymmetric 3-step cycle `0 → q_A → q_B → 0`, cumulative work is `0`! -/
theorem m159_itoh_abe_arbitrary_closed_cycle_zero_work
    {F : Type u} [OrderedField F] (a b qA qB : F) (N : Nat) (q : Nat → F) :
    cumTrajectorySum (fun k => m159_quarticDGWork a b (q k) (q (k + 1))) N =
      m159_quarticEnergy a b (q N) - m159_quarticEnergy a b (q 0) ∧
    (q N = q 0 →
      cumTrajectorySum (fun k => m159_quarticDGWork a b (q k) (q (k + 1))) N = 0) ∧
    m159_quarticDGCycle3Work a b qA qB = 0 := by
  have hStep : ∀ k : Nat,
      (m159_quarticEnergy a b (q (k + 1)) - m159_quarticEnergy a b (q k)) + 0 =
        m159_quarticDGWork a b (q k) (q (k + 1)) := by
    intro k
    rw [add_zero]
    exact ((m159_itoh_abe_discrete_gradient_consistency_and_exact_work
      a b (q k) (q (k + 1))).2.2).symm
  have hTraj := simulator_trajectory_conservation N
    (fun k => m159_quarticEnergy a b (q k))
    (fun _ => (0 : F))
    (fun k => m159_quarticDGWork a b (q k) (q (k + 1)))
    hStep
  have hZeroSum : ∀ m : Nat, cumTrajectorySum (fun _ => (0 : F)) m = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      show cumTrajectorySum (fun _ => (0 : F)) k + 0 = 0
      rw [ih, add_zero]
  rw [hZeroSum N, add_zero] at hTraj
  have hTrajSymm : cumTrajectorySum (fun k => m159_quarticDGWork a b (q k) (q (k + 1))) N =
      m159_quarticEnergy a b (q N) - m159_quarticEnergy a b (q 0) := hTraj.symm
  have hClosed : q N = q 0 →
      cumTrajectorySum (fun k => m159_quarticDGWork a b (q k) (q (k + 1))) N = 0 := by
    intro hq
    rw [hTrajSymm, hq, sub_self]
  have hCyc3 : m159_quarticDGCycle3Work a b qA qB = 0 := by
    unfold m159_quarticDGCycle3Work
    rw [(m159_itoh_abe_discrete_gradient_consistency_and_exact_work a b 0 qA).2.2,
        (m159_itoh_abe_discrete_gradient_consistency_and_exact_work a b qA qB).2.2,
        (m159_itoh_abe_discrete_gradient_consistency_and_exact_work a b qB 0).2.2,
        add_comm (m159_quarticEnergy a b qA - m159_quarticEnergy a b 0)
          (m159_quarticEnergy a b qB - m159_quarticEnergy a b qA),
        sub_add_sub_cancel,
        add_comm (m159_quarticEnergy a b qB - m159_quarticEnergy a b 0)
          (m159_quarticEnergy a b 0 - m159_quarticEnergy a b qB),
        sub_add_sub_cancel, sub_self]
  exact ⟨hTrajSymm, hClosed, hCyc3⟩

-- ============================================================================
-- THEOREM 14: COUPLED NONLINEAR LC TANK — TRAPEZOIDAL BREAKING VS DG CURE
-- ============================================================================
/-- In an autonomous lossless quartic ferroelectric LC oscillator with midpoint inductor
    flux update `q₁ - q₀ = dt · ((ψ₀ + ψ₁) / (2 L))` and `ψ₁ - ψ₀ = -dt · v_num`:
    - Under SPICE Trapezoidal (`v_num = v_trap(q₀, q₁)`), total Hamiltonian energy
      `H_NL(q, ψ) = U(q) + ψ²/(2 L)` is BROKEN by `-(b/4)(q₁ - q₀)³(q₁ + q₀)`,
    - Under Itoh-Abe Discrete Gradient (`v_num = v_DG(q₀, q₁)`), total Hamiltonian energy
      is **100% conserved** (`H_NL(s₁) = H_NL(s₀)`)! -/
theorem m159_coupled_nonlinear_lc_tank_trapezoidal_breaking_vs_dg_conservation
    {F : Type u} [OrderedField F] (L dt a b : F)
    (s0 s1_trap s1_dg : m159_PhasePoint F)
    (hq_trap : s1_trap.q - s0.q = dt * ((s0.psi + s1_trap.psi) / (2 * L)))
    (hp_trap : s1_trap.psi - s0.psi = -(dt * m159_quarticTrapVoltage a b s0.q s1_trap.q))
    (hq_dg   : s1_dg.q - s0.q = dt * ((s0.psi + s1_dg.psi) / (2 * L)))
    (hp_dg   : s1_dg.psi - s0.psi = -(dt * m159_quarticDGVoltage a b s0.q s1_dg.q)) :
    (m159_nonlinearLCHamiltonian a b L s1_trap - m159_nonlinearLCHamiltonian a b L s0 =
      -((b / 4) * ((s1_trap.q - s0.q) * sq (s1_trap.q - s0.q)) * (s1_trap.q + s0.q))) ∧
    (m159_nonlinearLCHamiltonian a b L s1_dg = m159_nonlinearLCHamiltonian a b L s0) := by
  have hIndDiff : ∀ (u1 u0 : m159_PhasePoint F) (v_num : F),
      u1.q - u0.q = dt * ((u0.psi + u1.psi) / (2 * L)) →
      u1.psi - u0.psi = -(dt * v_num) →
      sq u1.psi / (2 * L) - sq u0.psi / (2 * L) = -(v_num * (u1.q - u0.q)) := by
    intro u1 u0 v_num hq hp
    rw [m159_sub_div_same (sq u1.psi) (sq u0.psi) (2 * L), ← m159_diff_sq u1.psi u0.psi,
        add_comm u1.psi u0.psi, hp, neg_mul]
    have hSplit : ((dt * v_num) * (u0.psi + u1.psi)) / (2 * L) =
        v_num * (dt * ((u0.psi + u1.psi) / (2 * L))) := by
      rw [div_eq_mul_inv ((dt * v_num) * (u0.psi + u1.psi)) (2 * L),
          mul_comm dt v_num, mul_assoc v_num dt (u0.psi + u1.psi),
          mul_assoc v_num (dt * (u0.psi + u1.psi)) (inv (2 * L)),
          mul_assoc dt (u0.psi + u1.psi) (inv (2 * L)),
          ← div_eq_mul_inv (u0.psi + u1.psi) (2 * L)]
    rw [div_eq_mul_inv (-((dt * v_num) * (u0.psi + u1.psi))) (2 * L),
        neg_mul, ← div_eq_mul_inv, hSplit, ← hq]
  have hTrapH : m159_nonlinearLCHamiltonian a b L s1_trap -
      m159_nonlinearLCHamiltonian a b L s0 =
      -((b / 4) * ((s1_trap.q - s0.q) * sq (s1_trap.q - s0.q)) * (s1_trap.q + s0.q)) := by
    unfold m159_nonlinearLCHamiltonian
    rw [← sub_add_sub_comm,
        hIndDiff s1_trap s0 (m159_quarticTrapVoltage a b s0.q s1_trap.q) hq_trap hp_trap,
        ← sub_eq_add_neg]
    exact m159_trapezoidal_quartic_capacitor_energy_conservation_breaking_identity
      a b s0.q s1_trap.q
  have hDGH : m159_nonlinearLCHamiltonian a b L s1_dg =
      m159_nonlinearLCHamiltonian a b L s0 := by
    apply sub_eq_zero_iff.mp
    unfold m159_nonlinearLCHamiltonian
    rw [← sub_add_sub_comm,
        hIndDiff s1_dg s0 (m159_quarticDGVoltage a b s0.q s1_dg.q) hq_dg hp_dg,
        ← sub_eq_add_neg]
    show (m159_quarticEnergy a b s1_dg.q - m159_quarticEnergy a b s0.q) -
        m159_quarticDGWork a b s0.q s1_dg.q = 0
    rw [(m159_itoh_abe_discrete_gradient_consistency_and_exact_work a b s0.q s1_dg.q).2.2,
        sub_self]
  exact ⟨hTrapH, hDGH⟩

-- ============================================================================
-- THEOREM 15: DAMPED NONLINEAR RLC ITOH-ABE UNCONDITIONAL DISCRETE PASSIVITY
-- ============================================================================
/-- Adding a series resistor `R ≥ 0` to a nonlinear quartic ferroelectric LC loop integrated
    with Itoh-Abe Discrete Gradient (`q₁ - q₀ = dt · i_bar`,
    `ψ₁ - ψ₀ = -dt · (v_DG(q₀, q₁) + R · i_bar)`, `i_bar = (ψ₀ + ψ₁) / (2 L)`) yields exact
    dissipative balance `H_NL(s₁) - H_NL(s₀) = -dt · R · i_bar² ≤ 0` for EVERY step size `dt > 0`. -/
theorem m159_damped_nonlinear_rlc_itoh_abe_strict_passivity
    {F : Type u} [OrderedField F] {dt R : F}
    (L : F) (hdt : (0 : F) < dt) (hR : (0 : F) ≤ R) (a b : F)
    (s0 s1 : m159_PhasePoint F)
    (hq : s1.q - s0.q = dt * ((s0.psi + s1.psi) / (2 * L)))
    (hp : s1.psi - s0.psi =
      -(dt * (m159_quarticDGVoltage a b s0.q s1.q + R * ((s0.psi + s1.psi) / (2 * L))))) :
    let i_bar := (s0.psi + s1.psi) / (2 * L)
    m159_nonlinearLCHamiltonian a b L s1 - m159_nonlinearLCHamiltonian a b L s0 =
      -(dt * (R * sq i_bar)) ∧
    m159_nonlinearLCHamiltonian a b L s1 ≤ m159_nonlinearLCHamiltonian a b L s0 := by
  intro i_bar
  have hInd : sq s1.psi / (2 * L) - sq s0.psi / (2 * L) =
      -(m159_quarticDGWork a b s0.q s1.q + dt * (R * sq i_bar)) := by
    rw [m159_sub_div_same (sq s1.psi) (sq s0.psi) (2 * L), ← m159_diff_sq s1.psi s0.psi,
        add_comm s1.psi s0.psi, hp, neg_mul,
        div_eq_mul_inv (-((dt * (m159_quarticDGVoltage a b s0.q s1.q + R * i_bar)) * (s0.psi + s1.psi)))
          (2 * L),
        neg_mul, ← div_eq_mul_inv]
    apply congrArg Neg.neg
    calc ((dt * (m159_quarticDGVoltage a b s0.q s1.q + R * i_bar)) * (s0.psi + s1.psi)) / (2 * L)
      _ = (dt * (m159_quarticDGVoltage a b s0.q s1.q + R * i_bar)) * i_bar := by
          unfold i_bar
          rw [div_eq_mul_inv _ (2 * L), mul_assoc, ← div_eq_mul_inv (s0.psi + s1.psi) (2 * L)]
      _ = m159_quarticDGVoltage a b s0.q s1.q * (dt * i_bar) + dt * (R * sq i_bar) := by
          unfold sq
          rw [mul_add dt _ (R * i_bar), add_mul,
              mul_comm dt (m159_quarticDGVoltage a b s0.q s1.q),
              mul_assoc (m159_quarticDGVoltage a b s0.q s1.q) dt i_bar,
              mul_assoc dt (R * i_bar) i_bar, mul_assoc R i_bar i_bar]
      _ = m159_quarticDGWork a b s0.q s1.q + dt * (R * sq i_bar) := by
          unfold m159_quarticDGWork i_bar
          rw [← hq]
  have hBal : m159_nonlinearLCHamiltonian a b L s1 - m159_nonlinearLCHamiltonian a b L s0 =
      -(dt * (R * sq i_bar)) := by
    unfold m159_nonlinearLCHamiltonian
    rw [← sub_add_sub_comm, hInd,
        (m159_itoh_abe_discrete_gradient_consistency_and_exact_work a b s0.q s1.q).2.2,
        neg_add, ← add_assoc, add_neg_cancel, zero_add]
  have hPass : m159_nonlinearLCHamiltonian a b L s1 ≤ m159_nonlinearLCHamiltonian a b L s0 := by
    apply hyst_sub_nonneg_iff.mp
    rw [← neg_sub (m159_nonlinearLCHamiltonian a b L s1) (m159_nonlinearLCHamiltonian a b L s0),
        hBal, neg_neg]
    exact mul_nonneg (le_of_lt hdt) (mul_nonneg hR (sq_nonneg i_bar))
  exact ⟨hBal, hPass⟩

-- ============================================================================
-- THEOREM 16: RATIONAL MASTER WITNESS (FE, BE, TRAP `-3 J` CYCLE & `0 J` DG CURE)
-- ============================================================================
/-- **Rational Master Witness** over an arbitrary `OrderedField F` (`L = 1, C = 1, dt = 1,
    s₀ = (1, 0), 2E₀ = 1`, quartic `a = 1, b = 1`, cubic `a = 1, g = 1` on `0 → 1 → 2 → 0`):
    1. **Forward Euler (`R = 0`)**: `s₁ = (1, -1)`, `2E₁ = 2 > 1 = 2E₀`, `det(J_FE) = 2 > 1`, `2E₃ = 8`,
    2. **Backward Euler (`R = 0`)**: `s₁ = (1/2, -1/2)`, `2E₁ = 1/2 < 1 = 2E₀`, `det(J_BE) = 1/2 < 1`,
    3. **Linear Trapezoidal (`R = 0`)**: `s₁ = (3/5, -4/5)`, `2E₁ = 1 = 2E₀`, `det(J_trap) = 1`,
    4. **Quartic SPICE `method=trap` (`0 → 1 → 2 → 0`)**: `W(0→1) = 1`, `W(1→2) = 6`,
       `W(2→0) = -10`, closed-cycle perpetual-motion work **`W_cycle = -3 < 0`**, 4-cycle
       cumulative work `W_cum(4) = -12 < 0` while `U(0) = 0`,
    5. **Cubic SPICE `method=trap` (`0 → 1 → 2 → 0`)**: `W_cycle,3 = -1 < 0`,
    6. **Itoh-Abe Discrete Gradient (`0 → 1 → 2 → 0`)**: `W_DG(0→1) = 3/4`,
       `W_DG(1→2) = 21/4`, `W_DG(2→0) = -6`, closed-cycle work **`W_cycle,DG = 0`**! -/
theorem m159_spice_integrator_conservation_breaking_master_witness
    {F : Type u} [OrderedField F] :
    let s0 : m159_PhasePoint F := { q := 1, psi := 0 }
    let s1_fe := m159_forwardEulerStep (1 : F) 1 1 s0
    let s1_be := m159_backwardEulerStep (1 : F) 1 1 s0
    let s1_tr := m159_trapezoidalLinearStep (1 : F) 1 1 s0
    -- (1) Forward Euler creation
    (m159_twiceLCEnergy (1 : F) 1 s0 = 1 ∧
      m159_twiceLCEnergy (1 : F) 1 s1_fe = 2 ∧
      m159_twiceLCEnergy (1 : F) 1 s0 < m159_twiceLCEnergy (1 : F) 1 s1_fe ∧
      m159_forwardEulerDet (1 : F) 1 1 = 2 ∧
      m159_twiceLCEnergy (1 : F) 1 (m159_forwardEulerTraj (1 : F) 1 1 s0 3) = m159_natF 8) ∧
    -- (2) Backward Euler destruction
    (m159_twiceLCEnergy (1 : F) 1 s1_be = (1 : F) / 2 ∧
      m159_twiceLCEnergy (1 : F) 1 s1_be - m159_twiceLCEnergy (1 : F) 1 s0 = -((1 : F) / 2) ∧
      m159_twiceLCEnergy (1 : F) 1 s1_be < m159_twiceLCEnergy (1 : F) 1 s0 ∧
      m159_backwardEulerDet (1 : F) 1 1 = (1 : F) / 2) ∧
    -- (3) Linear Trapezoidal Pythagorean `(3/5, -4/5)` exact conservation
    (s1_tr.q = (3 : F) / m159_natF 5 ∧
      s1_tr.psi = -((4 : F) / m159_natF 5) ∧
      m159_twiceLCEnergy (1 : F) 1 s1_tr = 1 ∧
      m159_trapezoidalLinearDet (1 : F) 1 1 = 1) ∧
    -- (4) Nonlinear Quartic SPICE `method=trap` `-3 J` closed-cycle perpetual-motion anomaly
    (m159_quarticTrapWork (1 : F) 1 0 1 = 1 ∧
      m159_quarticTrapWork (1 : F) 1 1 2 = m159_natF 6 ∧
      m159_quarticTrapWork (1 : F) 1 2 0 = -(m159_natF 10) ∧
      m159_quarticTrapCycle3Work (1 : F) 1 1 2 = -(3 : F) ∧
      m159_quarticTrapCycle3Work (1 : F) 1 1 2 < 0 ∧
      m159_repeatedTrapCycleWork (1 : F) 1 1 2 4 = -(m159_natF 12) ∧
      m159_quarticEnergy (1 : F) 1 0 = 0) ∧
    -- (5) Nonlinear Cubic SPICE `method=trap` `-1 J` closed-cycle anomaly
    ((m159_cubicTrapWork (1 : F) 1 0 1 + m159_cubicTrapWork (1 : F) 1 1 2) +
      m159_cubicTrapWork (1 : F) 1 2 0 = -(1 : F)) ∧
    -- (6) Itoh-Abe Discrete-Gradient exact `0 J` restoration
    (m159_quarticDGWork (1 : F) 1 0 1 = (3 : F) / 4 ∧
      m159_quarticDGWork (1 : F) 1 1 2 = m159_natF 21 / 4 ∧
      m159_quarticDGWork (1 : F) 1 2 0 = -(m159_natF 6) ∧
      m159_quarticDGCycle3Work (1 : F) 1 1 2 = 0) := by
  intro s0 s1_fe s1_be s1_tr
  have h1_nat : (m159_natF 1 : F) = 1 := zero_add 1
  have h2_nat : (m159_natF 2 : F) = 2 := by
    have h : (m159_natF 2 : F) = m159_natF 1 + 1 := rfl
    rw [h, h1_nat]
    rfl
  have h3_nat : (m159_natF 3 : F) = 3 := by
    have h : (m159_natF 3 : F) = m159_natF 2 + 1 := rfl
    rw [h, h2_nat]
    rfl
  have h4_nat : (m159_natF 4 : F) = 4 := by
    have h : (m159_natF 4 : F) = m159_natF 3 + 1 := rfl
    rw [h, h3_nat]
    exact add_assoc ((1 : F) + 1) 1 1
  have hOneNe : (1 : F) ≠ 0 := ne_of_gt m159_zero_lt_one
  have hDiv1 : ∀ z : F, z / (1 : F) = z := by
    intro z
    calc z / (1 : F)
      _ = (z * 1) / 1 := by rw [mul_one]
      _ = z := mul_div_cancel_right z hOneNe
  have hAlpha1 : m159_eulerCourantSq (1 : F) 1 1 = 1 := by
    unfold m159_eulerCourantSq sq
    rw [mul_one, hDiv1]
  have hE0 : m159_twiceLCEnergy (1 : F) 1 s0 = 1 := by
    unfold m159_twiceLCEnergy sq
    show (1 * 1) / (1 : F) + (0 * 0) / 1 = 1
    rw [mul_one, mul_zero, hDiv1, hDiv1, add_zero]
  -- (1) Forward Euler
  have hFE := m159_forward_euler_single_step_energy_creation
    m159_zero_lt_one m159_zero_lt_one 1 s0
  have hE0pos : (0 : F) < m159_twiceLCEnergy (1 : F) 1 s0 := by
    rw [hE0]
    exact m159_zero_lt_one
  have hE1_fe : m159_twiceLCEnergy (1 : F) 1 s1_fe = 2 := by
    show m159_twiceLCEnergy 1 1 (m159_forwardEulerStep 1 1 1 s0) = 2
    rw [hFE.1, hAlpha1, hE0, mul_one]
    rfl
  have hDet_fe : m159_forwardEulerDet (1 : F) 1 1 = 2 := by
    unfold m159_forwardEulerDet
    rw [hAlpha1]
    rfl
  have hFE3 : m159_twiceLCEnergy (1 : F) 1 (m159_forwardEulerTraj 1 1 1 s0 3) = m159_natF 8 := by
    rw [(m159_forward_euler_multistep_exponential_explosion
      m159_zero_lt_one m159_zero_lt_one 1 s0 3).1,
      hAlpha1, hE0, mul_one]
    show (2 : F) * (2 * (2 * 1)) = m159_natF 8
    rw [mul_one, ← h2_nat, ← m159_natF_mul 2 2, ← m159_natF_mul 2 4]
  -- (2) Backward Euler
  have hBE := m159_backward_euler_implicit_solver_and_energy_destruction
    m159_zero_lt_one m159_zero_lt_one 1 s0
  have h1p1 : (1 : F) + 1 = 2 := rfl
  have hE1_be : m159_twiceLCEnergy (1 : F) 1 s1_be = (1 : F) / 2 := by
    show m159_twiceLCEnergy 1 1 (m159_backwardEulerStep 1 1 1 s0) = (1 : F) / 2
    rw [hBE.2.1, hAlpha1, hE0, h1p1]
  have hDiff_be : m159_twiceLCEnergy (1 : F) 1 s1_be - m159_twiceLCEnergy 1 1 s0 =
      -((1 : F) / 2) := by
    show m159_twiceLCEnergy 1 1 (m159_backwardEulerStep 1 1 1 s0) -
        m159_twiceLCEnergy 1 1 s0 = -((1 : F) / 2)
    rw [hBE.2.2.1, hAlpha1, hE0, mul_one, h1p1]
  have hDet_be : m159_backwardEulerDet (1 : F) 1 1 = (1 : F) / 2 := by
    unfold m159_backwardEulerDet
    rw [hAlpha1, h1p1]
  -- (3) Linear Trapezoidal `(3/5, -4/5)`
  have hTrap := m159_trapezoidal_linear_lc_exact_energy_and_symplectic_conservation
    m159_zero_lt_one m159_zero_lt_one 1 1 0 1 s0
  have hBeta1 : m159_trapCourantSq (1 : F) 1 1 = (1 : F) / 4 := by
    unfold m159_trapCourantSq sq
    rw [mul_one, mul_one]
  have h5pos : (0 : F) < m159_natF 5 := m159_natF_succ_pos 4
  have h5ne : (m159_natF 5 : F) ≠ 0 := ne_of_gt h5pos
  have h4div4 : (4 : F) / 4 = 1 := m159_div_self_one four_ne_zero
  have h1mBeta : (1 : F) - (1 : F) / 4 = (3 : F) / 4 := by
    calc (1 : F) - (1 : F) / 4
      _ = (4 : F) / 4 - (1 : F) / 4 := by rw [h4div4]
      _ = ((4 : F) - 1) / 4 := m159_sub_div_same 4 1 4
      _ = (3 : F) / 4 := by
          have h4eq : (4 : F) = 3 + 1 := by
            rw [← h4_nat, ← h3_nat, ← h1_nat, ← m159_natF_add 3 1]
          rw [h4eq, add_sub_cancel]
  have h1pBeta : (1 : F) + (1 : F) / 4 = m159_natF 5 / 4 := by
    calc (1 : F) + (1 : F) / 4
      _ = (4 : F) / 4 + (1 : F) / 4 := by rw [h4div4]
      _ = ((4 : F) + 1) / 4 := m159_add_div_same 4 1 4
      _ = m159_natF 5 / 4 := by rw [← h4_nat, ← h1_nat, ← m159_natF_add 4 1]
  have hTrQ : s1_tr.q = (3 : F) / m159_natF 5 := by
    show (((1 - m159_trapCourantSq 1 1 1) * 1 + ((1 : F) / 1) * 0) /
        (1 + m159_trapCourantSq 1 1 1)) = (3 : F) / m159_natF 5
    rw [hBeta1, mul_one, mul_zero, add_zero, h1mBeta, h1pBeta]
    apply (m159_div_eq_iff (ne_of_gt (div_pos h5pos four_pos))).mpr
    rw [m159_div_mul_div (m159_natF 5) 3 four_ne_zero h5ne]
    apply (m159_div_eq_div_iff four_ne_zero (mul_ne_zero four_ne_zero h5ne)).mpr
    calc (3 : F) * (4 * m159_natF 5)
      _ = 4 * (3 * m159_natF 5) := by
          rw [← mul_assoc (3 : F) 4 (m159_natF 5), mul_comm (3 : F) 4, mul_assoc]
      _ = (m159_natF 5 * 3) * 4 := by
          rw [mul_comm (3 : F) (m159_natF 5), mul_comm (4 : F) (m159_natF 5 * 3)]
  have hTrPsi : s1_tr.psi = -((4 : F) / m159_natF 5) := by
    show (((1 - m159_trapCourantSq 1 1 1) * 0 - ((1 : F) / 1) * 1) /
        (1 + m159_trapCourantSq 1 1 1)) = -((4 : F) / m159_natF 5)
    rw [hBeta1, mul_zero, hDiv1, mul_one, sub_eq_add_neg 0 1, zero_add, h1pBeta]
    apply (m159_div_eq_iff (ne_of_gt (div_pos h5pos four_pos))).mpr
    rw [mul_neg, m159_div_mul_div (m159_natF 5) 4 four_ne_zero h5ne,
        mul_comm (4 : F) (m159_natF 5),
        m159_div_self_one (mul_ne_zero h5ne four_ne_zero)]
  have hE1_tr : m159_twiceLCEnergy (1 : F) 1 s1_tr = 1 :=
    hTrap.2.1.trans hE0
  -- (4) Quartic SPICE `method=trap` on `0 -> 1 -> 2 -> 0` (`a = 1, b = 1`)
  have hV0 : m159_quarticVoltage (1 : F) 1 0 = 0 := by
    unfold m159_quarticVoltage sq
    rw [mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
  have hV1 : m159_quarticVoltage (1 : F) 1 1 = 2 := by
    unfold m159_quarticVoltage sq
    rw [mul_one, mul_one, mul_one]
    rfl
  have hV2 : m159_quarticVoltage (1 : F) 1 2 = m159_natF 10 := by
    unfold m159_quarticVoltage sq
    rw [one_mul, one_mul, ← h2_nat, ← m159_natF_mul 2 2, ← m159_natF_mul 2 4,
        ← m159_natF_add 2 8]
  have h2m1 : (2 : F) - 1 = 1 := by
    show ((1 : F) + 1) - 1 = 1
    exact add_sub_cancel 1 1
  have hW_01 : m159_quarticTrapWork (1 : F) 1 0 1 = 1 := by
    unfold m159_quarticTrapWork m159_quarticTrapVoltage
    rw [hV0, hV1, zero_add, sub_zero, mul_one]
    exact m159_div_self_one two_ne_zero
  have hW_12 : m159_quarticTrapWork (1 : F) 1 1 2 = m159_natF 6 := by
    unfold m159_quarticTrapWork m159_quarticTrapVoltage
    rw [hV1, hV2, h2m1, mul_one]
    apply (m159_div_eq_iff two_ne_zero).mpr
    rw [← h2_nat, ← m159_natF_add 2 10, ← m159_natF_mul 2 6]
  have hW_20 : m159_quarticTrapWork (1 : F) 1 2 0 = -(m159_natF 10) := by
    unfold m159_quarticTrapWork m159_quarticTrapVoltage
    rw [hV2, hV0, add_zero, sub_eq_add_neg 0 2, zero_add, mul_neg,
        div_mul_cancel _ two_ne_zero]
  have hQCycle := m159_spice_trapezoidal_closed_three_step_cycle_energy_extraction
    (1 : F) 1 1 2
  have h1lt2 : (1 : F) < 2 := by
    apply lt_of_sub_pos
    rw [h2m1]
    exact m159_zero_lt_one
  have h1m2 : (1 : F) - 2 = -(1 : F) := by
    rw [← neg_sub (2 : F) 1, h2m1]
  have h1p2 : (1 : F) + 2 = 3 := by
    rw [← h1_nat, ← h2_nat, ← m159_natF_add 1 2, h3_nat]
  have hQCycleVal : m159_quarticTrapCycle3Work (1 : F) 1 1 2 = -(3 : F) := by
    rw [hQCycle.2.1, one_mul, h1m2, h1p2, mul_neg, mul_one, neg_mul, mul_neg,
        ← mul_assoc ((1 : F) / 2) 2 3, div_mul_cancel 1 two_ne_zero, one_mul]
  have hQCycleNeg : m159_quarticTrapCycle3Work (1 : F) 1 1 2 < 0 :=
    hQCycle.2.2 m159_zero_lt_one m159_zero_lt_one h1lt2
  have hRep4 : m159_repeatedTrapCycleWork (1 : F) 1 1 2 4 = -(m159_natF 12) := by
    rw [(m159_spice_trapezoidal_repeated_cycle_unbounded_perpetual_motion (1 : F) 1 1 2).1 4,
        hQCycleVal, mul_neg, ← h3_nat, ← m159_natF_mul 4 3]
  -- (5) Cubic SPICE `method=trap` on `0 -> 1 -> 2 -> 0` (`a = 1, g = 1 -> -1`)
  have hCubCycle : (m159_cubicTrapWork (1 : F) 1 0 1 + m159_cubicTrapWork 1 1 1 2) +
      m159_cubicTrapWork 1 1 2 0 = -(1 : F) := by
    rw [(m159_trapezoidal_cubic_varactor_energy_breaking_and_dg_cure (1 : F) 1 0 1 1 2).2.2.2,
        one_mul, h1m2, mul_neg, mul_one, mul_neg, div_mul_cancel 1 two_ne_zero]
  -- (6) Itoh-Abe Discrete Gradient on `0 -> 1 -> 2 -> 0` (`a = 1, b = 1`)
  have hU_1 : m159_quarticEnergy (1 : F) 1 1 = (3 : F) / 4 := by
    unfold m159_quarticEnergy sq
    rw [mul_one, mul_one, mul_one, mul_one]
    have hHalf : (1 : F) / 2 = (2 : F) / 4 := by
      apply (m159_div_eq_div_iff two_ne_zero four_ne_zero).mpr
      rw [one_mul, mul_comm (2 : F) 2, ← m159_four_eq_two_mul_two]
    rw [hHalf, m159_add_div_same 2 1 4, ← h2_nat, ← h1_nat, ← m159_natF_add 2 1, h3_nat]
  have hU_2 : m159_quarticEnergy (1 : F) 1 2 = m159_natF 6 := by
    have h2x2 : (2 : F) * 2 = 4 := m159_four_eq_two_mul_two.symm
    unfold m159_quarticEnergy sq
    rw [← mul_assoc ((1 : F) / 2) 2 2, div_mul_cancel 1 two_ne_zero, one_mul,
        h2x2, ← mul_assoc ((1 : F) / 4) 4 4, div_mul_cancel 1 four_ne_zero, one_mul,
        ← h2_nat, ← h4_nat, ← m159_natF_add 2 4]
  have hDG_01 : m159_quarticDGWork (1 : F) 1 0 1 = (3 : F) / 4 := by
    rw [(m159_itoh_abe_discrete_gradient_consistency_and_exact_work (1 : F) 1 0 1).2.2,
        hQCycle.1, sub_zero, hU_1]
  have hDG_12 : m159_quarticDGWork (1 : F) 1 1 2 = m159_natF 21 / 4 := by
    rw [(m159_itoh_abe_discrete_gradient_consistency_and_exact_work (1 : F) 1 1 2).2.2,
        hU_2, hU_1]
    have h6eq : (m159_natF 6 : F) = m159_natF 24 / 4 := by
      apply Eq.symm
      apply (m159_div_eq_iff four_ne_zero).mpr
      rw [← h4_nat, ← m159_natF_mul 4 6]
    have h24m3 : (m159_natF 24 : F) - 3 = m159_natF 21 := by
      have h24 : (m159_natF 24 : F) = m159_natF 21 + 3 := by
        rw [← h3_nat, ← m159_natF_add 21 3]
      rw [h24, add_sub_cancel]
    rw [h6eq, m159_sub_div_same (m159_natF 24) 3 4, h24m3]
  have hDG_20 : m159_quarticDGWork (1 : F) 1 2 0 = -(m159_natF 6) := by
    rw [(m159_itoh_abe_discrete_gradient_consistency_and_exact_work (1 : F) 1 2 0).2.2,
        hQCycle.1, hU_2, sub_eq_add_neg, zero_add]
  have hDG_cyc : m159_quarticDGCycle3Work (1 : F) 1 1 2 = 0 :=
    (m159_itoh_abe_arbitrary_closed_cycle_zero_work (1 : F) 1 1 2 0 (fun _ => 0)).2.2
  exact ⟨⟨hE0, hE1_fe, (hFE.2.2.1 m159_zero_lt_one hE0pos).1, hDet_fe, hFE3⟩,
    ⟨hE1_be, hDiff_be, (hBE.2.2.2.1 m159_zero_lt_one hE0pos).1, hDet_be⟩,
    ⟨hTrQ, hTrPsi, hE1_tr, hTrap.2.2.1⟩,
    ⟨hW_01, hW_12, hW_20, hQCycleVal, hQCycleNeg, hRep4, hQCycle.1⟩,
    hCubCycle,
    ⟨hDG_01, hDG_12, hDG_20, hDG_cyc⟩⟩

end M159NumericalIntegratorConservationBreakingAndDGCureModule
